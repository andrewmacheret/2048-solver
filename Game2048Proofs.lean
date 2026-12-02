import Game2048.Solver
import Game2048Proofs.MaxScore

/-!
Proofs that the solver plays fair: it only makes real moves and uses the
one-level undo, and each solver turn counts as exactly one move.

How well it plays (reaching 131072) is not proved here. That depends on the
search, and is checked by `lake exe scenarios` and `lake exe bench`.
-/

namespace Game2048

/-- `b` can be reached from `a` using only moves and undos. -/
inductive Legal : Game → Game → Prop
  | refl (g : Game) : Legal g g
  | play {a b c : Game} {d : Dir} : Legal a b → b.play d = some c → Legal a c
  | undo {a b c : Game} : Legal a b → b.undo = some c → Legal a c

theorem Legal.trans {a b c : Game} (h1 : Legal a b) (h2 : Legal b c) : Legal a c := by
  induction h2 with
  | refl => exact h1
  | play _ hp ih => exact Legal.play ih hp
  | undo _ hu ih => exact Legal.undo ih hu

/-- After a move, undo goes back to the game from before it. -/
theorem Game.play_saved {g g' : Game} {d : Dir} (h : g.play d = some g') :
    g'.saved = some (g.board, g.score, g.moves) ∧ g'.moves = g.moves + 1 := by
  unfold Game.play at h
  split at h
  split at h
  · contradiction
  · split at h
    cases h
    exact ⟨rfl, rfl⟩

/-- Undo then move again, the way the solver rerolls a new tile. -/
theorem undo_play {g g' : Game} {d : Dir} (h : (g.undo >>= (·.play d)) = some g') :
    ∃ u, g.undo = some u ∧ u.play d = some g' := by
  cases hu : g.undo with
  | none => simp [hu] at h
  | some u => exact ⟨u, rfl, by simpa [hu] using h⟩

theorem rerollUntil_legal (t : Board) (d : Dir) :
    ∀ fuel g n, Legal g (rerollUntil t d fuel g n).1 := by
  intro fuel
  induction fuel with
  | zero => intro g n; exact Legal.refl g
  | succ fuel ih =>
    intro g n
    unfold rerollUntil
    split
    · exact Legal.refl g
    · split
      · rename_i g' h
        obtain ⟨u, hu, hp⟩ := undo_play h
        exact Legal.trans (Legal.play (Legal.undo (Legal.refl g) hu) hp) (ih g' (n + 1))
      · exact Legal.refl g

/-- Rerolling keeps the undo pointing at the same earlier game. -/
theorem rerollUntil_saved (t : Board) (d : Dir) (before : Board × Nat × Nat) :
    ∀ fuel g n, g.saved = some before → g.moves = before.2.2 + 1 →
      (rerollUntil t d fuel g n).1.saved = some before ∧
      (rerollUntil t d fuel g n).1.moves = before.2.2 + 1 := by
  intro fuel
  induction fuel with
  | zero => intro g n hs hm; exact ⟨hs, hm⟩
  | succ fuel ih =>
    intro g n hs hm
    unfold rerollUntil
    split
    · exact ⟨hs, hm⟩
    · split
      · rename_i g' h
        obtain ⟨u, hu, hp⟩ := undo_play h
        have hu' : u.board = before.1 ∧ u.score = before.2.1 ∧ u.moves = before.2.2 := by
          simp only [Game.undo, hs, Option.map_some, Option.some.injEq] at hu
          subst hu
          exact ⟨rfl, rfl, rfl⟩
        obtain ⟨hs', hm'⟩ := Game.play_saved hp
        rw [hu'.1, hu'.2.1, hu'.2.2] at hs'
        rw [hu'.2.2] at hm'
        exact ih g' (n + 1) hs' hm'
      · exact ⟨hs, hm⟩

/-- A solver turn is a move, then rerolls of that same move. -/
theorem Solver.step_spec {s s' : Solver} {g g' : Game} {n : Nat}
    (h : s.step g = some (g', s', n)) :
    ∃ d played t fuel, g.play d = some played ∧ g' = (rerollUntil t d fuel played 0).1 := by
  unfold Solver.step at h
  generalize s.nextPlan g = plan at h
  cases plan with
  | nil => simp [playPlan] at h
  | cons t rest =>
    cases hp : g.play t.1 with
    | none => simp [playPlan, playTurn, hp] at h
    | some played =>
      simp only [playPlan, playTurn, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨t.1, played, _, _, hp, h.1.symm⟩

/-- Every game the solver produces can be reached with moves and undos. -/
theorem Solver.step_legal {s s' : Solver} {g g' : Game} {n : Nat}
    (h : s.step g = some (g', s', n)) : Legal g g' := by
  obtain ⟨d, played, t, fuel, hp, rfl⟩ := Solver.step_spec h
  exact Legal.trans (Legal.play (Legal.refl g) hp) (rerollUntil_legal _ _ _ _ _)

/--
A solver turn is one move in the end, however many rerolls it took. Undo
still goes back to the game from before the turn.
-/
theorem Solver.step_one_move {s s' : Solver} {g g' : Game} {n : Nat}
    (h : s.step g = some (g', s', n)) :
    g'.saved = some (g.board, g.score, g.moves) ∧ g'.moves = g.moves + 1 := by
  obtain ⟨d, played, t, fuel, hp, rfl⟩ := Solver.step_spec h
  obtain ⟨hs, hm⟩ := Game.play_saved hp
  exact rerollUntil_saved _ _ (g.board, g.score, g.moves) _ _ _ hs hm

/-- Merging never makes or loses tile value. -/
theorem mergeTiles_sum : ∀ l : List Nat, (mergeTiles l).1.sum = l.sum
  | a :: b :: rest => by
    unfold mergeTiles
    split
    · rename_i hab
      have := mergeTiles_sum rest
      simp only [beq_iff_eq] at hab
      simp [List.sum_cons, this, hab]
      omega
    · have := mergeTiles_sum (b :: rest)
      simp [List.sum_cons, this]
  | [a] => by simp [mergeTiles]
  | [] => by simp [mergeTiles]

theorem sum_filter_ne_zero : ∀ l : List Nat, (l.filter (· != 0)).sum = l.sum
  | [] => rfl
  | a :: rest => by
    have := sum_filter_ne_zero rest
    by_cases ha : a = 0 <;> simp [ha, this]

/-- Sliding a row keeps its total. -/
theorem slideRow_sum (row : Row) : (slideRow row).1.sum = row.sum := by
  simp [slideRow, List.sum_append, mergeTiles_sum, sum_filter_ne_zero]

end Game2048
