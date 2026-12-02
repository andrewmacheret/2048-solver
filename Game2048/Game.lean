import Game2048.Board

/-!
A game in progress. Undo goes back one move. After an undo, the next move can
be undone again, so undo is always one level deep but can be used every turn.
-/

namespace Game2048

structure Game where
  board : Board
  score : Nat := 0
  moves : Nat := 0
  best : Nat := 0
  /-- Board, score and move count from before the last move. -/
  saved : Option (Board × Nat × Nat) := none
  gen : StdGen
  deriving Nonempty

def Game.new (gen : StdGen) (best : Nat := 0) : Game :=
  let (b, gen) := addRandomTile emptyBoard gen
  let (b, gen) := addRandomTile b gen
  { board := b, best := best, gen := gen }

/-- Play a move. Returns none if the move doesn't change the board. -/
def Game.play (g : Game) (d : Dir) : Option Game :=
  let (moved, points) := move g.board d
  if moved == g.board then
    none
  else
    let (b, gen) := addRandomTile moved g.gen
    let score := g.score + points
    some { g with
      board := b
      score := score
      moves := g.moves + 1
      best := max g.best score
      saved := some (g.board, g.score, g.moves)
      gen := gen }

def Game.undo (g : Game) : Option Game :=
  g.saved.map fun (b, score, moves) =>
    { g with board := b, score := score, moves := moves, saved := none }

def Game.canUndo (g : Game) : Bool := g.saved.isSome

def Game.over (g : Game) : Bool := !canMove g.board

end Game2048
