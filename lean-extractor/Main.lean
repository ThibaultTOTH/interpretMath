import Lean
import LeanExtractor.Exporter

open Lean

def main (args : List String) : IO UInt32 := do
  let outPath := args.getD 0 "extracted_proof_dag.json"
  let targetStr := args.getD 1 "Nat.add_comm"
  let targetName := targetStr.toName

  IO.println s!"[LeanExtractor] Initializing Lean 4 environment for target: {targetName}..."
  
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {} 0
  
  let coreContext : Core.Context := { fileName := "Main.lean", fileMap := FileMap.ofString "" }
  let coreState : Core.State := { env := env }
  
  -- Extract transitive closure to prevent memory bloat
  let metaM := extractDAGFromEnv env targetName (transitiveOnly := true)
  let (dag, _) ← metaM.toIO coreContext coreState
  
  let json := toJson dag
  IO.FS.writeFile outPath json.pretty
  IO.println s!"[LeanExtractor] Extracted {dag.nodes.length} declarations in the cone of '{targetName}' to '{outPath}'!"
  return 0
