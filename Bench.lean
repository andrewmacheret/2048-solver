import Game2048

/-!
Plays games with the solver, no UI.
Usage: lake exe bench [games] [stop at tile, 0 = play until stuck] [boards to show at the end] [first seed]
-/

open Game2048

structure Result where
  game : Game
  undos : Nat
  /-- Latest boards first. -/
  history : List Board
  deriving Nonempty

partial def playOut (target keep : Nat) (s : Solver) (g : Game) (undos : Nat)
    (history : List Board) : Result :=
  if target != 0 && maxTile g.board >= target then
    { game := g, undos, history }
  else
    match s.step g with
    | some (g', s', n) => playOut target keep s' g' (undos + n) ((g'.board :: history).take keep)
    | none => { game := g, undos, history }

def showBoard (b : Board) : String :=
  "\n".intercalate (b.map fun row => " ".intercalate (row.map fun v =>
    let s := if v == 0 then "." else toString v
    "".pushn ' ' (6 - s.length) ++ s))

def main (args : List String) : IO Unit := do
  let games := (args.getD 0 "10").toNat!
  let target := (args.getD 1 "0").toNat!
  let keep := (args.getD 2 "0").toNat!
  let firstSeed := (args.getD 3 "0").toNat!
  let mut tiles : List Nat := []
  for seed in (List.range games).map (· + firstSeed) do
    let start ← IO.monoMsNow
    let r := playOut target keep {} (Game.new (mkStdGen seed)) 0 []
    let elapsed := (← IO.monoMsNow) - start
    let tile := maxTile r.game.board
    tiles := tile :: tiles
    IO.println s!"seed {seed}: max tile {tile}, score {r.game.score}, {r.game.moves} moves, {r.undos} undos, {elapsed} ms"
    for b in r.history.reverse do
      IO.println s!"{showBoard b}\n"
  let counts := (tiles.eraseDups.mergeSort (· ≤ ·)).map fun t => s!"{t} x{tiles.count t}"
  IO.println s!"max tiles: {", ".intercalate counts}"
