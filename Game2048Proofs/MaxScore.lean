import Game2048.Game

/-!
The best any 4×4 game can do, even if you pick every new tile: the biggest
tile is 131072 and the score is at most 3,932,160. If a 4 never spawns, the
biggest tile is 65536 and the score is at most 1,835,012.

The key fact: if `n` tiles are at least `2 ^ q`, then `n + q ≤ 18` (or 17 if
a 4 never spawned). Making a tile of `2 ^ (q + 1)` takes two tiles of `2 ^ q`,
which were already counted, so merges can't push the counts past that line.
New tiles can't either, since the board only has 16 cells.
-/

namespace Game2048

/-- The tiles on a board, skipping empty cells. -/
def tiles (b : Board) : List Nat := b.flatten.filter (· != 0)

/-- How many tiles are at least `2 ^ q`. -/
def atLeast (q : Nat) (t : List Nat) : Nat := t.countP (fun v => 2 ^ q ≤ v)

/-- Points a tile scored if it was built from 2s: 0 for a 2, 4 for a 4, 16 for an 8. -/
def worth (v : Nat) : Nat := (Nat.log2 v - 1) * v

def totalWorth (t : List Nat) : Nat := (t.map worth).sum

def IsTile (v : Nat) : Prop := ∃ p, 1 ≤ p ∧ v = 2 ^ p

/-- Tiles are powers of two, and `n` tiles of at least `2 ^ q` means `n + q ≤ cap`. -/
def Fits (cap : Nat) (t : List Nat) : Prop :=
  (∀ v ∈ t, IsTile v) ∧ ∀ q, 1 ≤ q → atLeast q t = 0 ∨ atLeast q t + q ≤ cap

/-! ### Counting tiles -/

theorem atLeast_cons (q v : Nat) (t : List Nat) :
    atLeast q (v :: t) = atLeast q t + if 2 ^ q ≤ v then 1 else 0 := by
  simp [atLeast, List.countP_cons]

theorem atLeast_perm {t t' : List Nat} (h : t.Perm t') (q : Nat) :
    atLeast q t = atLeast q t' :=
  h.countP_eq _

theorem atLeast_anti {q q' : Nat} (h : q ≤ q') (t : List Nat) : atLeast q' t ≤ atLeast q t := by
  induction t with
  | nil => simp [atLeast]
  | cons v t ih =>
    rw [atLeast_cons, atLeast_cons]
    have : 2 ^ q ≤ 2 ^ q' := Nat.pow_le_pow_right (by decide) h
    split <;> split <;> omega

theorem atLeast_le_length (q : Nat) (t : List Nat) : atLeast q t ≤ t.length :=
  List.countP_le_length

theorem atLeast_zero {q : Nat} {t : List Nat} (h : ∀ v ∈ t, v < 2 ^ q) : atLeast q t = 0 :=
  List.countP_eq_zero.2 fun v hv => by simpa using h v hv

theorem totalWorth_perm {t t' : List Nat} (h : t.Perm t') : totalWorth t = totalWorth t' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [totalWorth, List.map_cons, List.sum_cons] at *; omega
  | swap x y l => simp only [totalWorth, List.map_cons, List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem Fits.perm {cap : Nat} {t t' : List Nat} (h : t.Perm t') (hf : Fits cap t) : Fits cap t' :=
  ⟨fun v hv => hf.1 v (h.mem_iff.2 hv), fun q hq => by rw [← atLeast_perm h]; exact hf.2 q hq⟩

theorem Fits.mono {c c' : Nat} {t : List Nat} (h : c ≤ c') (hf : Fits c t) : Fits c' t :=
  ⟨hf.1, fun q hq => (hf.2 q hq).imp id (fun h' => by omega)⟩

theorem worth_two_pow (p : Nat) : worth (2 ^ p) = (p - 1) * 2 ^ p := by
  simp [worth, Nat.log2_two_pow]

/-- Merging two equal tiles keeps the counts in line, and scores what the new tile adds. -/
theorem fits_merge {cap a : Nat} {t : List Nat} (hf : Fits cap (a :: a :: t)) :
    Fits cap ((a + a) :: t) ∧ totalWorth ((a + a) :: t) = totalWorth (a :: a :: t) + (a + a) := by
  obtain ⟨p, hp, rfl⟩ := hf.1 a (by simp)
  have h2 : 2 ^ p + 2 ^ p = 2 ^ (p + 1) := by rw [Nat.pow_succ]; omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨p + 1, by omega, h2⟩
    · exact hf.1 v (by simp [hv])
  · intro q hq
    have old := hf.2 q hq
    rw [atLeast_cons, atLeast_cons] at old
    rw [atLeast_cons, h2]
    by_cases hqp : q ≤ p
    · have h1 : 2 ^ q ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hqp
      have h1' : 2 ^ q ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [h1, h1', ite_true] at old ⊢
      omega
    · by_cases hq1 : q = p + 1
      · subst hq1
        have oldp := hf.2 p hp
        rw [atLeast_cons, atLeast_cons] at oldp
        have hm := atLeast_anti (show p ≤ p + 1 by omega) t
        have hle : 2 ^ p ≤ 2 ^ p := Nat.le_refl _
        have hlt : ¬ 2 ^ (p + 1) ≤ 2 ^ p := by
          rw [Nat.pow_le_pow_iff_right (by decide)]; omega
        simp only [hle, hlt, ite_true, ite_false, Nat.le_refl] at oldp old ⊢
        omega
      · have hlt : ¬ 2 ^ q ≤ 2 ^ (p + 1) := by
          rw [Nat.pow_le_pow_iff_right (by decide)]; omega
        have hlt' : ¬ 2 ^ q ≤ 2 ^ p := by
          rw [Nat.pow_le_pow_iff_right (by decide)]; omega
        simp only [hlt, hlt', ite_false] at old ⊢
        omega
  · simp only [totalWorth, List.map_cons, List.sum_cons]
    rw [h2, worth_two_pow, worth_two_pow, Nat.pow_succ]
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.mul_two, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega

/-- Adding a 2 needs a free cell, so at most 15 tiles before it. -/
theorem fits_spawn2 {cap : Nat} {t : List Nat} (hc : 17 ≤ cap) (hf : Fits cap t)
    (hl : t.length ≤ 15) : Fits cap (2 :: t) := by
  refine ⟨?_, fun q hq => ?_⟩
  · intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨1, by omega, rfl⟩
    · exact hf.1 v hv
  · rw [atLeast_cons]
    have hlen := atLeast_le_length q t
    by_cases h1 : q = 1
    · subst h1; simp; omega
    · have : ¬ 2 ^ q ≤ 2 := by
        rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.pow_le_pow_iff_right (by decide)]; omega
      simp only [this, ite_false, Nat.add_zero]
      exact hf.2 q hq

theorem fits_spawn4 {cap : Nat} {t : List Nat} (hc : cap ≤ 18) (hf : Fits cap t)
    (hl : t.length ≤ 15) : Fits 18 (4 :: t) := by
  refine ⟨?_, fun q hq => ?_⟩
  · intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨2, by omega, rfl⟩
    · exact hf.1 v hv
  · rw [atLeast_cons]
    have hlen := atLeast_le_length q t
    by_cases h2 : q ≤ 2
    · have : 2 ^ q ≤ 4 := by
        rw [show (4 : Nat) = 2 ^ 2 from rfl]; exact Nat.pow_le_pow_right (by decide) h2
      simp only [this, ite_true]
      omega
    · have : ¬ 2 ^ q ≤ 4 := by
        rw [show (4 : Nat) = 2 ^ 2 from rfl, Nat.pow_le_pow_iff_right (by decide)]; omega
      simp only [this, ite_false, Nat.add_zero]
      have := hf.2 q hq
      omega

/-! ### Moves only merge pairs of equal tiles -/

/-- `l'` is `l` with some pairs of equal tiles merged, scoring `n`. -/
inductive Merges : List Nat → List Nat → Nat → Prop
  | nil : Merges [] [] 0
  | keep {l l' : List Nat} {n : Nat} (a : Nat) : Merges l l' n → Merges (a :: l) (a :: l') n
  | merge {l l' : List Nat} {n : Nat} (a : Nat) :
      Merges l l' n → Merges (a :: a :: l) ((a + a) :: l') (n + (a + a))
  | perm {l₁ l₂ l₁' l₂' : List Nat} {n : Nat} :
      l₁.Perm l₁' → l₂.Perm l₂' → Merges l₁' l₂' n → Merges l₁ l₂ n

theorem Merges.append {a a' b b' : List Nat} {n m : Nat} (h1 : Merges a a' n)
    (h2 : Merges b b' m) : Merges (a ++ b) (a' ++ b') (n + m) := by
  induction h1 with
  | nil => simpa using h2
  | keep x _ ih => simpa using Merges.keep x ih
  | merge x _ ih =>
    have h := Merges.merge x ih
    rw [Nat.add_right_comm] at h
    simpa using h
  | perm h h' _ ih => exact Merges.perm (h.append_right _) (h'.append_right _) ih

theorem Merges.fits {cap : Nat} {l l' : List Nat} {n : Nat} (h : Merges l l' n) :
    ∀ ctx, Fits cap (ctx ++ l) →
      Fits cap (ctx ++ l') ∧ totalWorth (ctx ++ l') = totalWorth (ctx ++ l) + n := by
  induction h with
  | nil => intro ctx hf; exact ⟨hf, rfl⟩
  | keep a _ ih =>
    intro ctx hf
    have := ih (ctx ++ [a]) (by simpa using hf)
    simpa using this
  | @merge l l' n a _ ih =>
    intro ctx hf
    have hp1 : (ctx ++ a :: a :: l).Perm (a :: a :: (ctx ++ l)) :=
      List.perm_middle.trans (List.perm_middle.cons a)
    obtain ⟨hf2, hw⟩ := fits_merge (hf.perm hp1)
    have hp2 : ((a + a) :: (ctx ++ l)).Perm ((ctx ++ [a + a]) ++ l) := by
      simpa using List.perm_middle.symm
    obtain ⟨hf3, hw3⟩ := ih (ctx ++ [a + a]) (hf2.perm hp2)
    simp only [List.append_assoc, List.singleton_append] at hf3 hw3
    refine ⟨hf3, ?_⟩
    have e1 := totalWorth_perm hp1
    have e2 := totalWorth_perm hp2
    simp only [List.append_assoc, List.singleton_append] at e2
    omega
  | perm h h' _ ih =>
    intro ctx hf
    obtain ⟨hf2, hw⟩ := ih ctx (hf.perm (h.append_left ctx))
    refine ⟨hf2.perm (h'.append_left ctx).symm, ?_⟩
    rw [totalWorth_perm (h.append_left ctx), totalWorth_perm (h'.append_left ctx)]
    exact hw

theorem mergeTiles_merges : ∀ l : List Nat, Merges l (mergeTiles l).1 (mergeTiles l).2
  | a :: b :: rest => by
    unfold mergeTiles
    split
    · rename_i hab
      have hab : a = b := by simpa using hab
      subst hab
      have ih := mergeTiles_merges rest
      revert ih
      rcases mergeTiles rest with ⟨m, pts⟩
      intro ih
      simpa [Nat.add_assoc] using Merges.merge a ih
    · have ih := mergeTiles_merges (b :: rest)
      revert ih
      rcases mergeTiles (b :: rest) with ⟨m, pts⟩
      intro ih
      exact Merges.keep a ih
  | [a] => by simp only [mergeTiles]; exact Merges.keep a Merges.nil
  | [] => by simp only [mergeTiles]; exact Merges.nil

theorem mergeTiles_ne_zero : ∀ l : List Nat, (∀ x ∈ l, x ≠ 0) → ∀ x ∈ (mergeTiles l).1, x ≠ 0
  | a :: b :: rest, h => by
    unfold mergeTiles
    split
    · have ih := mergeTiles_ne_zero rest (fun x hx => h x (by simp [hx]))
      revert ih
      rcases mergeTiles rest with ⟨m, pts⟩
      intro ih x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have := h a (by simp); omega
      · exact ih x hx
    · have ih := mergeTiles_ne_zero (b :: rest) (fun x hx => h x (by simp_all))
      revert ih
      rcases mergeTiles (b :: rest) with ⟨m, pts⟩
      intro ih x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h x (by simp)
      · exact ih x hx
  | [a], h => by simp only [mergeTiles]; exact h
  | [], h => by simp only [mergeTiles]; exact h

theorem mergeTiles_length : ∀ l : List Nat, (mergeTiles l).1.length ≤ l.length
  | a :: b :: rest => by
    unfold mergeTiles
    split
    · have ih := mergeTiles_length rest
      revert ih
      rcases mergeTiles rest with ⟨m, pts⟩
      intro ih
      simp only [List.length_cons] at ih ⊢
      omega
    · have ih := mergeTiles_length (b :: rest)
      revert ih
      rcases mergeTiles (b :: rest) with ⟨m, pts⟩
      intro ih
      simp only [List.length_cons] at ih ⊢
      omega
  | [_] => by simp [mergeTiles]
  | [] => by simp [mergeTiles]

theorem slideRow_merges (row : Row) :
    Merges (row.filter (· != 0)) ((slideRow row).1.filter (· != 0)) (slideRow row).2 := by
  unfold slideRow
  have hnz : ∀ x ∈ row.filter (· != 0), x ≠ 0 := by
    intro x hx; simpa using (List.mem_filter.1 hx).2
  have hm := mergeTiles_merges (row.filter (· != 0))
  have hz := mergeTiles_ne_zero _ hnz
  revert hm hz
  rcases mergeTiles (row.filter (· != 0)) with ⟨m, pts⟩
  intro hm hz
  have : m.filter (· != 0) = m := List.filter_eq_self.2 (fun x hx => by simpa using hz x hx)
  simpa [List.filter_append, this, List.filter_replicate] using hm

theorem slideRow_length (row : Row) (h : row.length = 4) : (slideRow row).1.length = 4 := by
  unfold slideRow
  have hl := mergeTiles_length (row.filter (· != 0))
  have hf := List.length_filter_le (· != 0) row
  revert hl
  rcases mergeTiles (row.filter (· != 0)) with ⟨m, pts⟩
  intro hl
  simp only [List.length_append, List.length_replicate, size] at hl ⊢
  omega

theorem slideRowIn_merges (r : Bool) (row : Row) :
    Merges (row.filter (· != 0)) ((slideRowIn r row).1.filter (· != 0)) (slideRowIn r row).2 := by
  cases r
  · exact slideRow_merges row
  · have hm := slideRow_merges row.reverse
    simp only [slideRowIn, ite_true]
    revert hm
    rcases slideRow row.reverse with ⟨slid, pts⟩
    intro hm
    exact Merges.perm ((List.reverse_perm row).symm.filter _)
      ((List.reverse_perm slid).filter _) hm

theorem slideRowIn_length (r : Bool) (row : Row) (h : row.length = 4) :
    (slideRowIn r row).1.length = 4 := by
  cases r
  · exact slideRow_length row h
  · have hl := slideRow_length row.reverse (by simpa using h)
    simp only [slideRowIn, ite_true]
    revert hl
    rcases slideRow row.reverse with ⟨slid, pts⟩
    intro hl
    simpa using hl

theorem tiles_cons (row : Row) (b : Board) :
    tiles (row :: b) = row.filter (· != 0) ++ tiles b := by
  simp [tiles, List.filter_append]

theorem foldl_add (l : List Nat) (acc : Nat) : l.foldl (· + ·) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih => simp only [List.foldl, ih, List.sum_cons]; omega

theorem slideRows_merges (r : Bool) (b : Board) :
    Merges (tiles b) (tiles (slideRows r b).1) (slideRows r b).2 := by
  simp only [slideRows, foldl_add, Nat.zero_add]
  induction b with
  | nil => exact Merges.nil
  | cons row b ih =>
    simp only [List.map_cons, List.sum_cons, tiles_cons]
    exact (slideRowIn_merges r row).append ih

/-! ### Board shape -/

/-- 4 rows of 4 cells. -/
def Shape (b : Board) : Prop := b.length = 4 ∧ ∀ row ∈ b, row.length = 4

theorem slideRows_shape (r : Bool) {b : Board} (hb : Shape b) : Shape (slideRows r b).1 := by
  refine ⟨by simp [slideRows, hb.1], ?_⟩
  intro row hrow
  simp only [slideRows, List.map_map, List.mem_map, Function.comp] at hrow
  obtain ⟨row0, h0, rfl⟩ := hrow
  exact slideRowIn_length r row0 (hb.2 row0 h0)

theorem transpose_shape {b : Board} (hb : b.length = 4) : Shape (transpose b) := by
  refine ⟨by simp [transpose, size], ?_⟩
  intro row hrow
  simp only [transpose, List.mem_map] at hrow
  obtain ⟨c, _, rfl⟩ := hrow
  simp [hb]

theorem list_four {α : Type} {l : List α} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
  all_goals first | exact ⟨_, _, _, _, rfl⟩ | simp at h

theorem shape_four {b : Board} (hb : Shape b) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15,
      b = [[a0, a1, a2, a3], [a4, a5, a6, a7], [a8, a9, a10, a11], [a12, a13, a14, a15]] := by
  obtain ⟨r0, r1, r2, r3, rfl⟩ := list_four hb.1
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list_four (hb.2 r0 (by simp))
  obtain ⟨a4, a5, a6, a7, rfl⟩ := list_four (hb.2 r1 (by simp))
  obtain ⟨a8, a9, a10, a11, rfl⟩ := list_four (hb.2 r2 (by simp))
  obtain ⟨a12, a13, a14, a15, rfl⟩ := list_four (hb.2 r3 (by simp))
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem transpose_tiles {b : Board} (hb : Shape b) : (tiles (transpose b)).Perm (tiles b) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, rfl⟩ :=
    shape_four hb
  have ht : transpose [[a0, a1, a2, a3], [a4, a5, a6, a7], [a8, a9, a10, a11],
      [a12, a13, a14, a15]] =
      [[a0, a4, a8, a12], [a1, a5, a9, a13], [a2, a6, a10, a14], [a3, a7, a11, a15]] := rfl
  rw [ht]
  apply List.Perm.filter
  apply List.perm_iff_count.2
  intro x
  simp only [List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append,
    List.append_nil, List.count_cons, List.count_nil]
  omega

theorem tiles_length {b : Board} (hb : Shape b) : (tiles b).length ≤ 16 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, rfl⟩ :=
    shape_four hb
  exact List.length_filter_le _ _

theorem move_merges {b : Board} (hb : Shape b) (d : Dir) :
    Merges (tiles b) (tiles (move b d).1) (move b d).2 ∧ Shape (move b d).1 := by
  cases d with
  | left => exact ⟨slideRows_merges false b, slideRows_shape false hb⟩
  | right => exact ⟨slideRows_merges true b, slideRows_shape true hb⟩
  | up =>
    have hm := slideRows_merges false (transpose b)
    have hs := slideRows_shape false (transpose_shape hb.1)
    simp only [move]
    revert hm hs
    rcases slideRows false (transpose b) with ⟨t, pts⟩
    intro hm hs
    exact ⟨Merges.perm (transpose_tiles hb).symm (transpose_tiles hs) hm, transpose_shape hs.1⟩
  | down =>
    have hm := slideRows_merges true (transpose b)
    have hs := slideRows_shape true (transpose_shape hb.1)
    simp only [move]
    revert hm hs
    rcases slideRows true (transpose b) with ⟨t, pts⟩
    intro hm hs
    exact ⟨Merges.perm (transpose_tiles hb).symm (transpose_tiles hs) hm, transpose_shape hs.1⟩

/-! ### New tiles -/

theorem filter_set {l : List Nat} {i v : Nat} (hi : i < l.length) (h0 : l.getD i 0 = 0)
    (hv : v ≠ 0) : ((l.set i v).filter (· != 0)).Perm (v :: l.filter (· != 0)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at h0
      subst h0
      simp [hv]
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getD_cons_succ] at hi h0
      simp only [List.set_cons_succ, List.filter_cons]
      by_cases hx : x = 0
      · simpa [hx] using ih hi h0
      · simpa [hx] using ((ih hi h0).cons x).trans (List.Perm.swap v x _)

theorem tiles_set {b : Board} {r v : Nat} {row' : Row} (hr : r < b.length)
    (h : (row'.filter (· != 0)).Perm (v :: (b.getD r []).filter (· != 0))) :
    (tiles (b.set r row')).Perm (v :: tiles b) := by
  induction b generalizing r with
  | nil => simp at hr
  | cons row b ih =>
    cases r with
    | zero =>
      simp only [List.getD_cons_zero] at h
      simp only [List.set_cons_zero, tiles_cons]
      exact h.append_right _
    | succ r =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getD_cons_succ] at hr h
      simp only [List.set_cons_succ, tiles_cons]
      exact ((ih hr h).append_left _).trans List.perm_middle

theorem setCell_spec {b : Board} (hb : Shape b) {r c v : Nat} (hr : r < 4) (hc : c < 4)
    (h0 : getCell b r c = 0) (hv : v ≠ 0) :
    (tiles (setCell b r c v)).Perm (v :: tiles b) ∧ Shape (setCell b r c v) := by
  have hrb : r < b.length := by rw [hb.1]; exact hr
  have hmem : b.getD r [] ∈ b := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrb, Option.getD_some]
    exact List.getElem_mem hrb
  have hlen : (b.getD r []).length = 4 := hb.2 _ hmem
  refine ⟨tiles_set hrb (filter_set (by omega) h0 hv), ?_, ?_⟩
  · simp [setCell, hb.1]
  · intro row hrow
    simp only [setCell] at hrow
    rcases List.mem_or_eq_of_mem_set hrow with h | rfl
    · exact hb.2 row h
    · simpa using hlen

/-! ### Every game -/

/--
Boards, scores and number of 4s spawned that any game can reach, with any
mix of moves and new tiles. This includes every real game.
-/
inductive Reachable : Board → Nat → Nat → Prop
  | empty : Reachable emptyBoard 0 0
  | move {b : Board} {s f : Nat} (d : Dir) :
      Reachable b s f → Reachable (move b d).1 (s + (move b d).2) f
  | spawn {b : Board} {s f r c v : Nat} : Reachable b s f → r < 4 → c < 4 →
      getCell b r c = 0 → v = 2 ∨ v = 4 → Reachable (setCell b r c v) s (if v = 4 then f + 1 else f)

def cap (fours : Nat) : Nat := if fours = 0 then 17 else 18

theorem Reachable.inv {b : Board} {s f : Nat} (h : Reachable b s f) :
    Shape b ∧ Fits (cap f) (tiles b) ∧ s + 4 * f = totalWorth (tiles b) := by
  induction h with
  | empty =>
    refine ⟨⟨rfl, by simp [emptyBoard, size]⟩, ⟨by simp [tiles, emptyBoard, size], ?_⟩, ?_⟩
    · intro q _; left; simp [tiles, emptyBoard, size, atLeast]
    · simp [tiles, emptyBoard, size, totalWorth]
  | move d _ ih =>
    obtain ⟨hb, hf, hs⟩ := ih
    obtain ⟨hm, hb'⟩ := move_merges hb d
    obtain ⟨hf', hw⟩ := hm.fits [] (by simpa using hf)
    simp only [List.nil_append] at hf' hw
    exact ⟨hb', hf', by omega⟩
  | @spawn b s f r c v _ hr hc h0 hv ih =>
    obtain ⟨hb, hf, hs⟩ := ih
    have hv0 : v ≠ 0 := by omega
    obtain ⟨hp, hb'⟩ := setCell_spec hb hr hc h0 hv0
    have hl : (tiles b).length ≤ 15 := by
      have := tiles_length hb'; rw [hp.length_eq] at this; simp at this; omega
    refine ⟨hb', ?_, ?_⟩
    · apply Fits.perm hp.symm
      rcases hv with rfl | rfl
      · simp only [show (2 : Nat) ≠ 4 by decide, ite_false]
        exact fits_spawn2 (by unfold cap; split <;> omega) hf hl
      · simp only [ite_true, cap, Nat.add_one_ne_zero, ite_false]
        exact fits_spawn4 (by unfold cap; split <;> omega) hf hl
    · rw [totalWorth_perm hp]
      rcases hv with rfl | rfl
      · simp [totalWorth, worth] at hs ⊢; omega
      · simp [totalWorth, worth] at hs ⊢; omega

/-! ### The limits -/

theorem atLeast_pos {q v : Nat} {t : List Nat} (hv : v ∈ t) (hq : 2 ^ q ≤ v) :
    0 < atLeast q t :=
  List.countP_pos_iff.2 ⟨v, hv, by simpa using hq⟩

theorem Fits.le {cap : Nat} {t : List Nat} (hf : Fits cap t) {v : Nat} (hv : v ∈ t) :
    v ≤ 2 ^ (cap - 1) := by
  obtain ⟨p, hp, rfl⟩ := hf.1 v hv
  have hpos := atLeast_pos (q := p) hv (Nat.le_refl _)
  rcases hf.2 p hp with h | h
  · omega
  · exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The most `totalWorth` can be with tiles that fit under `cap`. -/
def bound : Nat → Nat
  | 0 => 0
  | c + 1 => bound c + (c - 1) * 2 ^ c

theorem exists_max : ∀ {t : List Nat}, t ≠ [] → ∃ m rest, t.Perm (m :: rest) ∧ ∀ v ∈ rest, v ≤ m
  | [x], _ => ⟨x, [], List.Perm.refl _, by simp⟩
  | x :: y :: t, _ => by
    obtain ⟨m, rest, hp, hle⟩ := exists_max (t := y :: t) (by simp)
    by_cases hxm : x ≤ m
    · refine ⟨m, x :: rest, (hp.cons x).trans (List.Perm.swap m x rest), ?_⟩
      intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hxm
      · exact hle v hv
    · refine ⟨x, y :: t, List.Perm.refl _, ?_⟩
      intro v hv
      have := hp.mem_iff.1 hv
      simp only [List.mem_cons] at this
      rcases this with rfl | hv'
      · omega
      · have := hle v hv'; omega

theorem Fits.totalWorth_le : ∀ (cap : Nat) (t : List Nat), Fits cap t → totalWorth t ≤ bound cap
  | 0, t, hf => by
    cases t with
    | nil => simp [totalWorth, bound]
    | cons v t =>
      exfalso
      obtain ⟨p, hp, rfl⟩ := hf.1 v (by simp)
      have hpos := atLeast_pos (q := 1) (t := 2 ^ p :: t) (by simp)
        (Nat.pow_le_pow_right (by decide) hp : 2 ^ 1 ≤ 2 ^ p)
      rcases hf.2 1 (by omega) with h | h <;> omega
  | c + 1, t, hf => by
    by_cases ht : t = []
    · subst ht; simp [totalWorth]
    obtain ⟨m, rest, hp, hle⟩ := exists_max ht
    have hf' := hf.perm hp
    obtain ⟨p, hp1, rfl⟩ := hf'.1 m (by simp)
    have hpc : p ≤ c := by
      have hpos := atLeast_pos (q := p) (t := 2 ^ p :: rest) (by simp) (Nat.le_refl (2 ^ p))
      rcases hf'.2 p hp1 with h | h <;> omega
    have hrest : Fits c rest := by
      refine ⟨fun v hv => hf'.1 v (by simp [hv]), fun q hq => ?_⟩
      have h := hf'.2 q hq
      rw [atLeast_cons] at h
      by_cases hqp : q ≤ p
      · have : 2 ^ q ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hqp
        simp only [this, ite_true] at h
        omega
      · left
        apply atLeast_zero
        intro v hv
        have h1 := hle v hv
        have h2 : 2 ^ p < 2 ^ q := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
    have ih := Fits.totalWorth_le c rest hrest
    rw [totalWorth_perm hp]
    simp only [totalWorth, List.map_cons, List.sum_cons] at ih ⊢
    rw [worth_two_pow]
    have : (p - 1) * 2 ^ p ≤ (c - 1) * 2 ^ c :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hpc)
    simp only [bound]
    omega

theorem bound_18 : bound 18 = 3932164 := by decide
theorem bound_17 : bound 17 = 1835012 := by decide

/-- No game can make a tile bigger than 131072. -/
theorem max_tile {b : Board} {s f : Nat} (h : Reachable b s f) : ∀ v ∈ tiles b, v ≤ 131072 := by
  intro v hv
  obtain ⟨_, hf, _⟩ := h.inv
  have := (hf.mono (show cap f ≤ 18 by unfold cap; split <;> omega)).le hv
  simpa using this

/-- Without a 4, no game can make a tile bigger than 65536. -/
theorem max_tile_twos {b : Board} {s : Nat} (h : Reachable b s 0) :
    ∀ v ∈ tiles b, v ≤ 65536 := by
  intro v hv
  obtain ⟨_, hf, _⟩ := h.inv
  simpa [cap] using hf.le hv

/-- No game can score more than 3,932,160. -/
theorem max_score {b : Board} {s f : Nat} (h : Reachable b s f) : s ≤ 3932160 := by
  obtain ⟨_, hf, hs⟩ := h.inv
  have := Fits.totalWorth_le _ _ hf
  unfold cap at this
  split at this
  · rw [bound_17] at this; omega
  · rw [bound_18] at this; omega

/-- Without a 4, no game can score more than 1,835,012. -/
theorem max_score_twos {b : Board} {s : Nat} (h : Reachable b s 0) : s ≤ 1835012 := by
  obtain ⟨_, hf, hs⟩ := h.inv
  have := Fits.totalWorth_le _ _ hf
  simp only [cap, ite_true, bound_17] at this
  omega

/-! ### The real game -/

/-- Games started with `Game.new` and played with moves and undos. -/
inductive Played : Game → Prop
  | new (gen : StdGen) (best : Nat) : Played (Game.new gen best)
  | play {g g' : Game} {d : Dir} : Played g → g.play d = some g' → Played g'
  | undo {g g' : Game} : Played g → g.undo = some g' → Played g'

theorem mem_emptyCells {b : Board} {r c : Nat} (h : (r, c) ∈ emptyCells b) :
    r < 4 ∧ c < 4 ∧ getCell b r c = 0 := by
  simp only [emptyCells, List.mem_flatMap, List.mem_filterMap, List.mem_range, size] at h
  obtain ⟨r', hr, c', hc, h⟩ := h
  split at h
  · rename_i h0
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hr, hc, by simpa using h0⟩
  · contradiction

theorem addRandomTile_reachable {b : Board} {s f : Nat} (h : Reachable b s f) (gen : StdGen) :
    ∃ f', Reachable (addRandomTile b gen).1 s f' := by
  unfold addRandomTile
  cases hcells : emptyCells b with
  | nil => exact ⟨f, h⟩
  | cons x xs =>
    simp only
    generalize (randNat gen 0 ((x :: xs).length - 1)) = p1
    obtain ⟨i, gen1⟩ := p1
    generalize (randNat gen1 0 9) = p2
    obtain ⟨roll, gen2⟩ := p2
    have hpos : 0 < (x :: xs).length := by simp
    have hmem : (x :: xs).getD (i % (x :: xs).length) (0, 0) ∈ x :: xs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.mod_lt _ hpos),
        Option.getD_some]
      exact List.getElem_mem _
    generalize (x :: xs).getD (i % (x :: xs).length) (0, 0) = cell at hmem
    obtain ⟨r, c⟩ := cell
    rw [← hcells] at hmem
    obtain ⟨hr, hc, h0⟩ := mem_emptyCells hmem
    exact ⟨_, Reachable.spawn h hr hc h0 (by split <;> simp)⟩

/-- A played game's board and score, and the ones undo would go back to, are all reachable. -/
theorem Played.reachable {g : Game} (h : Played g) :
    (∃ f, Reachable g.board g.score f) ∧
      ∀ b s m, g.saved = some (b, s, m) → ∃ f, Reachable b s f := by
  induction h with
  | new gen best =>
    refine ⟨?_, by simp [Game.new]⟩
    simp only [Game.new]
    obtain ⟨f1, h1⟩ := addRandomTile_reachable Reachable.empty gen
    obtain ⟨f2, h2⟩ := addRandomTile_reachable h1 (addRandomTile emptyBoard gen).2
    exact ⟨f2, h2⟩
  | @play g g' d _ hp ih =>
    unfold Game.play at hp
    split at hp
    rename_i moved points hmove
    split at hp
    · contradiction
    · obtain ⟨⟨f, hf⟩, _⟩ := ih
      have hm := Reachable.move d hf
      rw [hmove] at hm
      split at hp
      rename_i b gen hadd
      cases hp
      refine ⟨?_, ?_⟩
      · have := addRandomTile_reachable hm g.gen
        rw [hadd] at this
        exact this
      · intro b s m hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        exact ⟨f, hf⟩
  | @undo g g' _ hu ih =>
    unfold Game.undo at hu
    cases hs : g.saved with
    | none => simp [hs] at hu
    | some x =>
      obtain ⟨b, s, m⟩ := x
      simp only [hs, Option.map_some, Option.some.injEq] at hu
      subst hu
      exact ⟨ih.2 b s m hs, by simp⟩

/-- No real game, with any moves, undos and luck, scores more than 3,932,160. -/
theorem Played.max_score {g : Game} (h : Played g) : g.score ≤ 3932160 := by
  obtain ⟨⟨f, hf⟩, _⟩ := h.reachable
  exact Game2048.max_score hf

/-- No real game makes a tile bigger than 131072. -/
theorem Played.max_tile {g : Game} (h : Played g) : ∀ v ∈ tiles g.board, v ≤ 131072 := by
  obtain ⟨⟨f, hf⟩, _⟩ := h.reachable
  exact Game2048.max_tile hf

end Game2048
