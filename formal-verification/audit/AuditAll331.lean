import FV001
import FV002
import FV003
import FV004
import FV005
import FV006
import Lean
open Lean Elab Command Meta
run_cmd liftCoreM do
  let env ← getEnv
  let mut lines : Array String := #[]
  for (nm, ci) in env.constants.toList do
    if ci.isTheorem && !nm.isInternal then
      let pre := [`FV001, `FV002, `FV003, `FV004, `FV005, `FV006].find? (fun p => p.isPrefixOf nm)
      match pre with
      | none => pure ()
      | some p =>
        let axs ← collectAxioms nm
        let axl := axs.toList.map (·.toString) |>.toArray |>.qsort (· < ·)
        let modn := match env.getModuleIdxFor? nm with
          | some i => env.header.moduleNames[i.toNat]!.toString
          | none => "?"
        lines := lines.push s!"{p}\t{modn}\t{nm}\t{ci.type.hash}\t{String.intercalate "," axl.toList}"
  let sorted := lines.qsort (· < ·)
  IO.FS.writeFile "axiom_audit_regenerated.tsv" (String.intercalate "\n" sorted.toList ++ "\n")
  logInfo m!"written {sorted.size}"
