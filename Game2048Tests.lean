import Game2048

/-! Checked at build time. `lake build` fails if any `#guard` is false. -/

open Game2048

def row0 (b : Board) : Row := b.getD 0 []
def withTop (row : Row) : Board := row :: (emptyBoard.drop 1)

#guard slideRow [2, 2, 2, 2] == ([4, 4, 0, 0], 8)
#guard slideRow [2, 0, 2, 4] == ([4, 4, 0, 0], 4)
#guard slideRow [4, 4, 8, 0] == ([8, 8, 0, 0], 8)
#guard slideRow [0, 0, 0, 2] == ([2, 0, 0, 0], 0)
#guard slideRow [2, 4, 8, 16] == ([2, 4, 8, 16], 0)

-- Merges happen from the side you move toward
#guard row0 (move (withTop [2, 2, 2, 0]) .right).1 == [0, 0, 2, 4]
#guard row0 (move (withTop [2, 2, 2, 0]) .left).1 == [4, 2, 0, 0]

def column : Board := [[2, 0, 0, 0], [2, 0, 0, 0], [4, 0, 0, 0], [0, 0, 0, 0]]
#guard move column .up == ([[4, 0, 0, 0], [4, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], 4)
#guard move column .down == ([[0, 0, 0, 0], [0, 0, 0, 0], [4, 0, 0, 0], [4, 0, 0, 0]], 4)

def stuck : Board := [[2, 4, 2, 4], [4, 2, 4, 2], [2, 4, 2, 4], [4, 2, 4, 2]]
#guard !canMove stuck
#guard canMove column

def g0 : Game := Game.new (mkStdGen 42)
#guard (emptyCells g0.board).length == 14
#guard !g0.canUndo

def firstMove (g : Game) : Option Game := Dir.all.findSome? g.play

-- Undo goes back one move, and only one
#guard match firstMove g0 with
  | some g1 => g1.undo.map (·.board) == some g0.board && (g1.undo.bind Game.undo).isNone
  | none => false

-- After an undo, the next move can be undone again
#guard match firstMove g0 >>= Game.undo >>= firstMove >>= Game.undo with
  | some g => g.board == g0.board
  | none => false

#guard (Game.new (mkStdGen 7)).board.all (·.length == 4)

-- The solver's compact board moves exactly like the game's board
def sample : Board := [[2, 2, 4, 8], [0, 4, 4, 4], [16, 0, 16, 2], [2, 2, 2, 2]]
#guard Grid.toBoard (Grid.ofBoard sample) == sample
#guard Dir.all.all fun d => Grid.toBoard ((Grid.ofBoard sample).move d) == (move sample d).1
#guard Dir.all.all fun d => Grid.toBoard ((Grid.ofBoard column).move d) == (move column d).1
#guard (Grid.ofBoard stuck).stuck
#guard !(Grid.ofBoard sample).stuck

-- Snake digits are biggest when tiles get smaller along the snake
def inOrder : Board := [[64, 32, 16, 8], [0, 0, 2, 4], [0, 0, 0, 0], [0, 0, 0, 0]]
def outOfOrder : Board := [[64, 32, 16, 4], [0, 0, 2, 8], [0, 0, 0, 0], [0, 0, 0, 0]]
#guard snakeDigits (Grid.ofBoard inOrder) > snakeDigits (Grid.ofBoard outOfOrder)
