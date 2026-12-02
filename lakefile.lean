import Lake
open Lake DSL System

package game2048

input_file terminalSource where
  path := "c" / "terminal.c"
  text := true

target terminalObject pkg : FilePath := do
  let src ← terminalSource.fetch
  buildO (pkg.buildDir / "c" / "terminal.o") src #[] #["-O2", "-fPIC"]

lean_lib Game2048 where
  moreLinkObjs := #[terminalObject]

/-- `#guard` checks that run when this builds. -/
@[default_target]
lean_lib Game2048Tests

/-- Proofs that the solver plays by the rules, checked when this builds. -/
@[default_target]
lean_lib Game2048Proofs

@[default_target]
lean_exe game2048 where
  root := `Main

@[default_target]
lean_exe bench where
  root := `Bench

@[default_target]
lean_exe scenarios where
  root := `Scenarios

/-- A full solver game checked turn by turn. Written by `lake exe cert`. -/
@[default_target]
lean_lib Game2048Replay where
  globs := #[.andSubmodules `Game2048Replay]

lean_exe cert where
  root := `Cert
