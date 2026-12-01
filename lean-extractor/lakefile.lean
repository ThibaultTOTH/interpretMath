import Lake
open Lake DSL

package «lean-extractor» where
  version := v!"0.2.0"

lean_lib «LeanExtractor» where

@[default_target]
lean_exe «lean-extractor» where
  root := `Main
  supportInterpreter := true

-- Mathlib4 requirement block (can be resolved with `lake update`)
-- require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.16.0"
