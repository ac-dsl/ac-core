/-
Print, for each declaration name given on standard input (one per line), the module that defines
it and its source range: `name<TAB>module<TAB>startLine<TAB>startCol<TAB>endLine<TAB>endCol`.
The arguments are the modules to import (default `AC`). Used by `scripts/literate.py` to splice
declarations verbatim into the documentation.
-/
import Lean
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := if args.isEmpty then [`AC] else args.map String.toName
  let env ← importModules (mods.map ({ module := · })).toArray {}
  let stdin ← IO.getStdin
  let mut line ← stdin.getLine
  while line != "" do
    let n := line.trimAscii.toString
    line ← stdin.getLine
    if n.isEmpty then continue
    let name := n.toName
    let some idx := env.getModuleIdxFor? name
      | IO.println s!"{n}\tMISSING"
    let mod := env.header.moduleNames[idx.toNat]!
    match declRangeExt.find? env name with
    | some r =>
      IO.println s!"{n}\t{mod}\t{r.range.pos.line}\t{r.range.pos.column}\t{r.range.endPos.line}\t{r.range.endPos.column}"
    | none => IO.println s!"{n}\tNORANGE"
