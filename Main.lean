import Game2048

open Game2048

/-- Pause between solver moves so you can watch them. -/
def autoDelayMs : UInt32 := 5
/-- How long to wait for a key before checking Caps Lock again. -/
def idlePollMs : UInt32 := 100

structure Ui where
  game : Game
  message : String := ""
  announced2048 : Bool := false
  solver : Solver := {}

def Ui.afterMove (ui : Ui) (g : Game) : Ui :=
  if !ui.announced2048 && maxTile g.board >= 2048 then
    { ui with game := g, message := "You made 2048! Keep going.", announced2048 := true }
  else
    { ui with game := g, message := "" }

/-- Handle a key. Returns none to quit. -/
def Ui.update (ui : Ui) : Key → Option Ui
  | .eof => none
  | .other | .none => some ui
  | .arrow d =>
    match ui.game.play d with
    | some g => some (ui.afterMove g)
    | none => some ui
  | .char c =>
    if c == 'q' || c == 'Q' || c.toNat == 3 then
      none
    else if c == 'u' || c == 'U' then
      match ui.game.undo with
      | some g => some { ui with game := g, message := "Undid the last move." }
      | none => some { ui with message := "Nothing to undo." }
    else if c == 'r' || c == 'R' then
      some { game := Game.new ui.game.gen ui.game.best }
    else
      some ui

partial def loop (stdout : IO.FS.Stream) (ui : Ui) : IO Unit := do
  let auto ← capsLockOn
  stdout.putStr (render ui.game ui.message auto)
  stdout.flush
  let solving := auto && !ui.game.over
  let key ← readKey (if solving then autoDelayMs else idlePollMs)
  match key, solving with
  | .none, true =>
    match ui.solver.step ui.game with
    | some (g, solver, _) => loop stdout { ui.afterMove g with solver }
    | none => loop stdout ui
  | key, _ =>
    match ui.update key with
    | some next => loop stdout next
    | none => pure ()

def main : IO Unit := do
  let gen := mkStdGen (← IO.monoNanosNow)
  withRawTerminal do
    loop (← IO.getStdout) { game := Game.new gen }
