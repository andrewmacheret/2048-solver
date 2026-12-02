import Game2048.Game

/-!
Terminal input and drawing, using `stty` for raw mode and ANSI escape codes.
-/

namespace Game2048

inductive Key where
  | arrow (d : Dir)
  | char (c : Char)
  | other
  /-- Nothing was pressed in time. -/
  | none
  | eof

/-- Whether Caps Lock is on (macOS only, always false elsewhere). See `c/terminal.c`. -/
@[extern "game2048_caps_lock_on"]
opaque capsLockOn : BaseIO Bool

@[extern "game2048_read_byte"]
opaque readByteRaw (timeoutMs : UInt32) : BaseIO UInt32

def runShell (cmd : String) : IO String := do
  let out ← IO.Process.output { cmd := "sh", args := #["-c", cmd] }
  if out.exitCode != 0 then
    throw <| IO.userError s!"`{cmd}` failed: {out.stderr}"
  return out.stdout.trimAscii.toString

/-- Run `action` with the terminal in raw mode on the alternate screen, then put it back. -/
def withRawTerminal (action : IO α) : IO α := do
  let saved ← runShell "stty -g < /dev/tty"
  discard <| runShell "stty raw -echo < /dev/tty"
  let stdout ← IO.getStdout
  stdout.putStr "\x1b[?1049h\x1b[?25l"
  stdout.flush
  try
    action
  finally
    stdout.putStr "\x1b[?25h\x1b[?1049l"
    stdout.flush
    discard <| runShell s!"stty '{saved}' < /dev/tty"

inductive ByteResult where
  | byte (b : Nat)
  | timeout
  | eof

def readByte (timeoutMs : UInt32) : BaseIO ByteResult := do
  let r ← readByteRaw timeoutMs
  return if r == 0xFFFFFFFF then .timeout
    else if r == 0xFFFFFFFE then .eof
    else .byte r.toNat

/--
Read one key press, waiting at most `timeoutMs`. Arrow keys arrive as
ESC [ A..D (or ESC O A..D), and the rest of the sequence comes right away.
-/
def readKey (timeoutMs : UInt32) : BaseIO Key := do
  match ← readByte timeoutMs with
  | .timeout => return .none
  | .eof => return .eof
  | .byte b =>
    if b != 27 then
      return .char (Char.ofNat b)
    let .byte b1 ← readByte 50 | return .other
    if b1 != 91 && b1 != 79 then
      return .other
    let .byte b2 ← readByte 50 | return .other
    return match b2 with
      | 65 => .arrow .up
      | 66 => .arrow .down
      | 67 => .arrow .right
      | 68 => .arrow .left
      | _ => .other

def cellWidth : Nat := 6
def boardWidth : Nat := size * (cellWidth + 1) + 1

def spaces (n : Nat) : String := "".pushn ' ' n

def center (s : String) (width : Nat) : String :=
  let pad := width - s.length
  spaces (pad / 2) ++ s ++ spaces (pad - pad / 2)

/-- Put `left` and `right` at the two ends of a line as wide as the board. -/
def spread (left right : String) : String :=
  left ++ spaces (boardWidth - left.length - right.length) ++ right

def tileColor (v : Nat) : String :=
  let colors := #["37", "33", "32", "36", "34", "35", "31"]
  let power := Nat.log2 v
  let color := colors[(power - 1) % colors.size]!
  if power >= 7 then s!"1;{color}" else color

def tileText (v : Nat) : String :=
  if v == 0 then spaces cellWidth
  else s!"\x1b[{tileColor v}m{center (toString v) cellWidth}\x1b[0m"

def borderLine : String :=
  "+" ++ String.join (List.replicate size (("".pushn '-' cellWidth) ++ "+"))

def blankLine : String :=
  "|" ++ String.join (List.replicate size (spaces cellWidth ++ "|"))

def rowLines (row : Row) : List String :=
  let middle := "|" ++ String.join (row.map fun v => tileText v ++ "|")
  [borderLine, blankLine, middle, blankLine]

def dim (s : String) : String := s!"\x1b[2m{s}\x1b[0m"

def render (g : Game) (message : String) (auto : Bool) : String :=
  let status :=
    if g.over then "Game over. u undoes, r starts over."
    else if auto then "\x1b[7;1m AUTOSOLVE \x1b[0m"
    else ""
  let undo := if g.canUndo then "u undo" else dim "u undo"
  let lines :=
    [ spread "2048" s!"Score: {g.score}"
    , spread s!"Moves: {g.moves}" s!"Best: {g.best}"
    , "" ]
    ++ g.board.flatMap rowLines
    ++ [ borderLine
       , status
       , message
       , s!"Arrows move  {undo}  r new  q quit"
       , "Caps Lock on = autosolve" ]
  -- Raw mode needs \r\n, and \x1b[K clears what the last frame left on each line
  "\x1b[H" ++ String.join (lines.map fun line => s!" {line}\x1b[K\r\n") ++ "\x1b[J"

end Game2048
