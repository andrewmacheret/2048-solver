import Game2048

/-!
Starts the solver from fixed boards and checks what happens.
Usage: lake exe scenarios [name] [boards to show]

A trapped corner is the failure behind the solver's best games: the top row is
full and the tile under the top-right is bigger than it. The top-right can only
grow by merging with the tile under it, so the whole top row is stuck.
-/

open Game2048

def cornerTrapped (b : Board) : Bool :=
  (b.getD 0 []).all (· != 0) && getCell b 1 3 > getCell b 0 3

/--
Passes if it reaches `goal` within `turns`, or for scenarios without a goal,
if the corner is never trapped.
-/
structure Scenario where
  name : String
  board : Board
  turns : Nat
  goal : Option (Board → Bool) := none

structure Outcome where
  game : Game
  turnsPlayed : Nat
  firstTrap : Option Nat
  trappedAtEnd : Bool
  reachedGoal : Bool
  history : List Board
  deriving Nonempty

partial def run (sc : Scenario) (keep : Nat) (s : Solver) (g : Game) (turn : Nat)
    (firstTrap : Option Nat) (history : List Board) : Outcome :=
  let trapped := cornerTrapped g.board
  let firstTrap := if trapped && firstTrap.isNone then some turn else firstTrap
  let reached := sc.goal.any (· g.board)
  let done := { game := g, turnsPlayed := turn, firstTrap, trappedAtEnd := trapped,
                reachedGoal := reached, history }
  if reached || turn >= sc.turns then done else
  match s.step g with
  | some (g', s', _) => run sc keep s' g' (turn + 1) firstTrap ((g'.board :: history).take keep)
  | none => done

/-- Boards from a full game, a few moves before its top-right corner got trapped. -/
def fullGameCascade : Board :=
  [[131072, 32768, 8192, 4096], [256, 512, 1024, 2048], [128, 64, 32, 16], [2, 0, 4, 16]]
def fullGameBeforeMerge : Board :=
  [[131072, 32768, 8192, 4096], [2, 1024, 1024, 2048], [0, 0, 8, 4], [0, 0, 0, 4]]

def scenarios : List Scenario :=
  [ { name := "cascade", board := fullGameCascade, turns := 400 }
  , { name := "before-merge", board := fullGameBeforeMerge, turns := 400 }
  , { name := "next-65536", board := fullGameCascade, turns := 40000
      goal := some fun b => (b.getD 0 []).getD 1 0 >= 65536 } ]

def showBoard (b : Board) : String :=
  "\n".intercalate (b.map fun row => " ".intercalate (row.map fun v =>
    let s := if v == 0 then "." else toString v
    "".pushn ' ' (6 - s.length) ++ s))

def main (args : List String) : IO UInt32 := do
  let only := args.head?
  let keep := (args.getD 1 "0").toNat!
  let mut failed := 0
  for sc in scenarios do
    if only.isSome && only != some sc.name then continue
    let start := { board := sc.board, gen := mkStdGen 0 : Game }
    let o := run sc keep {} start 0 none []
    for b in o.history.reverse do
      IO.println s!"{showBoard b}\n"
    let passed := if sc.goal.isSome then o.reachedGoal else o.firstTrap.isNone
    if !passed then failed := failed + 1
    let trap := match o.firstTrap with
      | some t => s!"corner first trapped at turn {t}"
      | none => "corner never trapped"
    let goal := if sc.goal.isNone then "" else if o.reachedGoal then "reached goal, " else "missed goal, "
    IO.println s!"{if passed then "PASS" else "FAIL"} {sc.name}: {goal}{trap}, {o.turnsPlayed} turns"
    IO.println (showBoard o.game.board)
    IO.println ""
  return if failed == 0 then 0 else 1
