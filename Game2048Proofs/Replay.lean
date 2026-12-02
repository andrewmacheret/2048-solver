import Game2048Proofs.MaxScore

/-!
Checks a recorded game turn by turn. `ReplayGame.lean` uses this on a full
solver game to prove its final board and score are reachable.
-/

namespace Game2048

/-- A move, then the new tile's row, column and value. -/
abbrev PlayedTurn := Dir × Nat × Nat × Nat

/-- One character per turn, starting at U+0100: move * 32 + cell * 2, plus 1 if the new tile is a 4. -/
def decodeTurn (ch : Char) : PlayedTurn :=
  let n := ch.toNat - 256
  let d := match n / 32 with
    | 0 => Dir.up
    | 1 => .down
    | 2 => .left
    | _ => .right
  let cell := n % 32 / 2
  (d, cell / 4, cell % 4, if n % 2 == 1 then 4 else 2)

def encodeTurn : PlayedTurn → Char
  | (d, r, c, v) =>
    let dn := match d with
      | .up => 0
      | .down => 1
      | .left => 2
      | .right => 3
    Char.ofNat (256 + dn * 32 + (r * 4 + c) * 2 + (if v == 4 then 1 else 0))

/-- Play the turns, checking each is legal: the move changes the board and the new tile is a 2 or 4 in an empty cell. -/
def runTurns : Board → Nat → Nat → List PlayedTurn → Option (Board × Nat × Nat)
  | b, s, f, [] => some (b, s, f)
  | b, s, f, (d, r, c, v) :: rest =>
    if (move b d).1 != b && r < 4 && c < 4 && getCell (move b d).1 r c == 0
        && (v == 2 || v == 4) then
      runTurns (setCell (move b d).1 r c v) (s + (move b d).2) (if v = 4 then f + 1 else f) rest
    else none

theorem runTurns_sound : ∀ (ts : List PlayedTurn) {b : Board} {s f : Nat} {b' : Board}
    {s' f' : Nat}, Reachable b s f → runTurns b s f ts = some (b', s', f') → Reachable b' s' f'
  | [], _, _, _, _, _, _, h, hr => by
    simp only [runTurns, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    exact h
  | (d, r, c, v) :: rest, _, _, _, _, _, _, h, hr => by
    simp only [runTurns] at hr
    split at hr
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq,
        Bool.or_eq_true] at hc
      obtain ⟨⟨⟨⟨_, hr4⟩, hc4⟩, h0⟩, hv⟩ := hc
      exact runTurns_sound rest (Reachable.spawn (Reachable.move d h) hr4 hc4 h0 hv) hr
    · contradiction

end Game2048
