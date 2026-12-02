import Game2048.Game

/-!
Snake solver.

The biggest tile sits in the top-left corner and the rest follow a zigzag
path that gets smaller: the top row left to right, the next row right to
left, and so on. Read along that path, the tile powers work like the digits
of a binary counter, and every new 2 adds one to it.

Undo makes the new tile rerollable: the solver undoes and replays a move
until the game puts the tile it wants where it wants it. So the solver gets
to pick every new tile, and a plan of many turns plays out exactly.

It plans with a beam search: many turns ahead, keeping the boards that read
biggest along the snake. New tiles are 2s (more points than 4s), unless only
a 4 keeps the game going.
-/

namespace Game2048

/-- Solver board: 16 tile powers row by row (0 = empty, 1 = 2, 2 = 4, ...). -/
abbrev Grid := ByteArray

def Grid.ofBoard (b : Board) : Grid :=
  ByteArray.mk <| b.flatten.toArray.map fun v => (Nat.log2 v).toUInt8

def Grid.toBoard (g : Grid) : Board :=
  (List.range size).map fun r => (List.range size).map fun c =>
    let p := g[4 * r + c]!
    if p == 0 then 0 else 2 ^ p.toNat

def Grid.same (a b : Grid) : Bool := a.data == b.data

/-- Cell indexes for each line, starting from the side tiles move toward. -/
def lineCells : Dir → List (List Nat)
  | .left => [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15]]
  | .right => [[3, 2, 1, 0], [7, 6, 5, 4], [11, 10, 9, 8], [15, 14, 13, 12]]
  | .up => [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15]]
  | .down => [[12, 8, 4, 0], [13, 9, 5, 1], [14, 10, 6, 2], [15, 11, 7, 3]]

def slidePowers (line : List UInt8) : List UInt8 :=
  let rec merge : List UInt8 → List UInt8
    | a :: rest@(b :: rest') => if a == b then (a + 1) :: merge rest' else a :: merge rest
    | tiles => tiles
  let merged := merge (line.filter (· != 0))
  merged ++ List.replicate (size - merged.length) 0

def Grid.move (g : Grid) (d : Dir) : Grid :=
  (lineCells d).foldl (fun out cells =>
    let slid := slidePowers (cells.map fun i => g[i]!)
    (cells.zip slid).foldl (fun out (i, p) => out.set! i p) out) g

def Grid.empties (g : Grid) : List Nat :=
  (List.range 16).filter fun i => g[i]! == 0

/-- No empty cell and no equal neighbors, so no move is left. -/
def Grid.stuck (g : Grid) : Bool :=
  (List.range 16).all fun i =>
    let p := g[i]!
    p != 0
      && (i % 4 == 3 || p != g[i + 1]!)
      && (i >= 12 || p != g[i + 4]!)

/--
The top row is full and the tile under its right end is bigger. That
top-right tile can only grow by merging with the one under it, so the whole
top row is stuck for good.
-/
def Grid.cornerTrapped (g : Grid) : Bool :=
  (List.range 4).all (fun i => g[i]! != 0) && g[7]! > g[3]!

/-- Cell indexes along the snake, from the top-left corner. -/
def snakeOrder : List Nat := [0, 1, 2, 3, 7, 6, 5, 4, 8, 9, 10, 11, 15, 14, 13, 12]

/--
The tile powers read along the snake as digits, so the corner counts most.
Different boards always get different numbers.
-/
def snakeDigits (g : Grid) : Nat :=
  snakeOrder.foldl (fun acc i => acc * 32 + g[i]!.toNat) 0

/--
Moves that can't pull the corner tile out: left and up, plus right once the
top row is full. Down only when nothing else moves.
-/
def Grid.safeMoves (g : Grid) : List Dir :=
  let topFull := (List.range 4).all fun i => g[i]! != 0
  let safe := [Dir.left, .up] ++ (if topFull then [Dir.right] else [])
  if safe.any (fun d => !(g.move d).same g) then safe else [.left, .up, .right, .down]

/-- A move, then the cell (row * 4 + column) and power (1 = 2, 2 = 4) of the new tile. -/
abbrev Turn := Dir × Nat × UInt8

/-- Every turn the solver can pick, with the board after it. -/
def Grid.turns (g : Grid) (powers : List UInt8) : List (Turn × Grid) :=
  g.safeMoves.flatMap fun d =>
    let moved := g.move d
    if moved.same g then [] else
    moved.empties.flatMap fun i => powers.map fun p => ((d, i, p), moved.set! i p)

structure Node where
  grid : Grid
  fours : Nat
  /-- Turns from the start, latest first. -/
  turns : List Turn

/--
Rank for the beam, higher is better: fewer 4s first, since 2s score more,
then the snake digits. Boards at the same depth have the same tile total,
and for a given total the digits are biggest when the snake is in order.
-/
def Node.rank (n : Node) : Nat := ((64 - n.fours) <<< 80) + snakeDigits n.grid

def beamWidth : Nat := 64
def planTurns : Nat := 16
/-- Turns to play from each plan before planning again. -/
def commitTurns : Nat := 8

/-- One more turn for every board in the beam, keeping the best `beamWidth`. -/
def beamStep (powers : List UInt8) (nodes : Array Node) : Array Node :=
  let children := nodes.foldl (fun acc n =>
    (n.grid.turns powers).foldl (fun acc (turn, next) =>
      if next.stuck || next.cornerTrapped then acc else
      acc.push ⟨next, n.fours + (if turn.2.2 == 2 then 1 else 0), turn :: n.turns⟩) acc) #[]
  let ranked := (children.map fun n => (n.rank, n)).qsort (fun a b => a.1 > b.1)
  -- Equal ranks are the same board reached two ways, so keep one
  let kept := ranked.foldl (fun (acc : Array (Nat × Node)) n =>
    if acc.size >= beamWidth then acc
    else match acc.back? with
      | some last => if last.1 == n.1 then acc else acc.push n
      | none => acc.push n) #[]
  kept.map Prod.snd

/-- Turns along the best line found, as far as the beam survives. -/
def beamPlan (powers : List UInt8) (g : Grid) : List Turn := Id.run do
  let mut nodes : Array Node := #[⟨g, 0, []⟩]
  for _ in List.range planTurns do
    let next := beamStep powers nodes
    if next.isEmpty then break
    nodes := next
  return (nodes[0]?.map (·.turns.reverse)).getD []

/--
Plan with 2s only, and allow 4s only if the 2s run out sooner. If every turn
ends the game, still play one, since it scores.
-/
def makePlan (g : Grid) : List Turn :=
  let twos := beamPlan [1] g
  let plan :=
    if twos.length >= planTurns then twos
    else
      let withFours := beamPlan [1, 2] g
      if withFours.length > twos.length then withFours else twos
  if plan.isEmpty then ((g.turns [1]).head?.map fun (turn, _) => [turn]).getD []
  else plan.take commitTurns

/-- Undo and replay `d` until the board is `target`, at most `fuel` times. -/
def rerollUntil (target : Board) (d : Dir) : Nat → Game → Nat → Game × Nat
  | 0, g, n => (g, n)
  | fuel + 1, g, n =>
    if g.board == target then (g, n)
    else match g.undo >>= (·.play d) with
      | some g' => rerollUntil target d fuel g' (n + 1)
      | none => (g, n)

def maxRerolls : Nat := 100000

structure Solver where
  /-- Turns left from the last plan, and the board they start from. -/
  plan : List Turn := []
  start : Board := []

/-- The board a turn should leave behind. -/
def turnTarget (b : Board) (t : Turn) : Board :=
  Grid.toBoard (((Grid.ofBoard b).move t.1).set! t.2.1 t.2.2)

/-- Play `d`, then reroll until the board is `target`. Also returns the undo count. -/
def playTurn (g : Game) (d : Dir) (target : Board) : Option (Game × Nat) :=
  (g.play d).map fun played => rerollUntil target d maxRerolls played 0

/-- The rest of the last plan if the board went as planned, else a new plan. -/
def Solver.nextPlan (s : Solver) (g : Game) : List Turn :=
  if s.start == g.board && !s.plan.isEmpty then s.plan else makePlan (Grid.ofBoard g.board)

def playPlan (g : Game) : List Turn → Option (Game × Solver × Nat)
  | [] => none
  | t :: rest =>
    (playTurn g t.1 (turnTarget g.board t)).map fun (g', n) =>
      (g', { plan := rest, start := turnTarget g.board t }, n)

/--
Play one solver turn. Returns the game, the solver for the next turn and how
many undos it took, or none when no move is left.
-/
def Solver.step (s : Solver) (g : Game) : Option (Game × Solver × Nat) :=
  playPlan g (s.nextPlan g)

end Game2048
