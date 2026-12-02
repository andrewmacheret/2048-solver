# 2048-solver

[![Build](https://github.com/andrewmacheret/2048-solver/actions/workflows/build.yml/badge.svg)](https://github.com/andrewmacheret/2048-solver/actions/workflows/build.yml) [![License](https://img.shields.io/badge/license-MIT-lightgray.svg)](https://github.com/andrewmacheret/2048-solver/blob/main/LICENSE.md)

2048 in the terminal, written in Lean 4, with a solver that plays to a 131072 tile and Lean proofs about the game and the solver.

![A finished solver game with a 131072 tile and 3,932,100 points](docs/screenshot.png)

## Play

Install Lean with [elan](https://github.com/leanprover/elan) (`brew install elan-init` on a Mac), then:

```
lake build
lake exe game2048
```

| Key | Does |
|---|---|
| Arrow keys | Move |
| `u` | Undo the last move (one level, but you can repeat it) |
| `r` | Restart |
| `q` | Quit |
| Hold Caps Lock | Let the solver play (macOS only, since it reads Caps Lock through CoreGraphics) |

## The solver

The game has one level of undo, and undoing then replaying the same move gives a new random tile. So the solver can keep rerolling until the tile it wants shows up, which means it picks every new tile.

It snakes the tiles down from the top-left corner. Each turn it runs a beam search (64 boards wide, 16 turns ahead), ranking boards by fewest 4s first and then by how well they snake. It plays 8 turns of the best plan, then plans again. It drops any board where the top row is full and can never move again.

From seed 0 it plays 131,052 turns and ends with a 131072 tile and 3,932,100 points:

```
131072  65536  32768  16384
  1024   2048   4096   8192
   512    256    128     64
     8     16     32      2
```

`lake exe bench` plays games with the solver and no UI, and `lake exe scenarios` runs it from hand-made boards that used to trip it up.

## Proofs

`lake build` checks all of these. They use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **The solver plays fair** (`Game2048Proofs.lean`). Every solver step is a series of real moves and undos, and it makes exactly one move.
- **The best possible score** (`Game2048Proofs/MaxScore.lean`). No game can make a tile bigger than 131072 or score more than 3,932,160. If a 4 never spawns, the score can't go over 1,835,012.
- **The solver's game** (`Game2048Replay.lean`). Lean's kernel replays the seed-0 game turn by turn and checks each move and new tile. So the best possible score is somewhere from 3,932,100 to 3,932,160. The gap is the 15 fours that spawned.

The replay is generated. `lake exe cert record <file>` records the solver's seed-0 game (the recording is in `Game2048Replay/turns.txt`), and `lake exe cert emit Game2048Replay/turns.txt 10 12` writes it as 13,106 ten-turn chunks spread across 12 files, so Lake checks them in parallel. It takes about 2 minutes on 12 cores. Bigger chunks are much slower, since 1,000 turns in one chunk takes about 15 minutes.
