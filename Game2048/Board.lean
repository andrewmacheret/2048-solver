/-!
2048 board logic. A board is 4 rows of 4 tile values, with 0 for an empty cell.
-/

namespace Game2048

abbrev Row := List Nat
abbrev Board := List Row

inductive Dir where
  | up | down | left | right
  deriving BEq, Repr, Inhabited

def Dir.all : List Dir := [.up, .down, .left, .right]

def size : Nat := 4

def emptyBoard : Board := List.replicate size (List.replicate size 0)

/-- Merge equal neighbors, front to back. Returns the tiles and the points scored. -/
def mergeTiles : List Nat → List Nat × Nat
  | a :: b :: rest =>
    if a == b then
      let (merged, points) := mergeTiles rest
      ((a + b) :: merged, points + a + b)
    else
      let (merged, points) := mergeTiles (b :: rest)
      (a :: merged, points)
  | tiles => (tiles, 0)

/-- Slide a row toward its first cell. -/
def slideRow (row : Row) : Row × Nat :=
  let (merged, points) := mergeTiles (row.filter (· != 0))
  (merged ++ List.replicate (size - merged.length) 0, points)

def slideRowIn (reversed : Bool) (row : Row) : Row × Nat :=
  if reversed then
    let (slid, points) := slideRow row.reverse
    (slid.reverse, points)
  else
    slideRow row

def slideRows (reversed : Bool) (b : Board) : Board × Nat :=
  let results := b.map (slideRowIn reversed)
  (results.map Prod.fst, (results.map Prod.snd).foldl (· + ·) 0)

def transpose (b : Board) : Board :=
  (List.range size).map fun c => b.map fun row => row.getD c 0

/-- The board after a move (before the new tile) and the points scored. -/
def move (b : Board) : Dir → Board × Nat
  | .left => slideRows false b
  | .right => slideRows true b
  | .up =>
    let (t, points) := slideRows false (transpose b)
    (transpose t, points)
  | .down =>
    let (t, points) := slideRows true (transpose b)
    (transpose t, points)

def getCell (b : Board) (r c : Nat) : Nat :=
  (b.getD r []).getD c 0

def setCell (b : Board) (r c v : Nat) : Board :=
  b.set r ((b.getD r []).set c v)

def emptyCells (b : Board) : List (Nat × Nat) :=
  (List.range size).flatMap fun r =>
    (List.range size).filterMap fun c =>
      if getCell b r c == 0 then some (r, c) else none

/-- Put a 2 (90% of the time) or a 4 in a random empty cell. -/
def addRandomTile (b : Board) (gen : StdGen) : Board × StdGen :=
  match emptyCells b with
  | [] => (b, gen)
  | cells =>
    let (i, gen) := randNat gen 0 (cells.length - 1)
    let (roll, gen) := randNat gen 0 9
    let (r, c) := cells.getD (i % cells.length) (0, 0)
    (setCell b r c (if roll == 0 then 4 else 2), gen)

def canMove (b : Board) : Bool :=
  Dir.all.any fun d => (move b d).1 != b

def maxTile (b : Board) : Nat :=
  b.foldl (fun m row => row.foldl max m) 0

end Game2048
