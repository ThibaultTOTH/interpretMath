import Lean

open Lean

structure NodeInfo where
  id : String
  name : String
  kind : String
  statement_lean : String
  statement_sexpr : String
  dependencies : List String
  is_mathlib : Bool
  tactics_count : Nat
  deriving ToJson, FromJson

structure DAGInfo where
  version : String
  target_theorem : String
  nodes : List NodeInfo
  deriving ToJson, FromJson

/-- Converts a native Lean 4 kernel `Expr` directly into an S-expression without textual parsing --/
partial def exprToSExpr (e : Expr) : String :=
  match e with
  | .bvar idx => s!"(bvar {idx})"
  | .fvar id => s!"(fvar {id.name})"
  | .mvar id => s!"(mvar {id.name})"
  | .sort u => s!"(sort {u})"
  | .const n _ => s!"(const {n})"
  | .app fn arg => s!"(app {exprToSExpr fn} {exprToSExpr arg})"
  | .forallE n t b _ => s!"(forall ({n} {exprToSExpr t}) {exprToSExpr b})"
  | .lam n t b _ => s!"(lam ({n} {exprToSExpr t}) {exprToSExpr b})"
  | .letE n t v b _ => s!"(let ({n} {exprToSExpr t} {exprToSExpr v}) {exprToSExpr b})"
  | .lit (.natVal n) => s!"{n}"
  | .lit (.strVal s) => s!"\"{s}\""
  | .mdata _ b => exprToSExpr b
  | .proj n idx s => s!"(proj {n} {idx} {exprToSExpr s})"

/-- Computes the exact backward transitive dependency closure of a target declaration
    to prevent RAM exhaustion when importing large libraries like Mathlib4 --/
def computeTransitiveDependencies (env : Environment) (target : Name) : NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut queue : List Name := [target]
  visited := visited.insert target

  while !queue.isEmpty do
    let curr := queue.head!
    queue := queue.tail!

    if let some cinfo := env.find? curr then
      let typeConstants := cinfo.type.getUsedConstants.toList
      let valConstants := match cinfo.value? with
        | some val => val.getUsedConstants.toList
        | none => []
      for dep in (typeConstants ++ valConstants) do
        if !dep.isInternal && !visited.contains dep then
          visited := visited.insert dep
          queue := dep :: queue

  return visited

/-- Extracts the DAG of declarations directly from the Lean 4 environment.
    If `transitiveOnly` is true, extracts only the cone of the target declaration. --/
def extractDAGFromEnv (env : Environment) (target : Name) (transitiveOnly : Bool := true) : MetaM DAGInfo := do
  let activeNames := if transitiveOnly then
    computeTransitiveDependencies env target
  else Id.run do
    let mut s : NameSet := {}
    for (name, _) in env.constants.toList do
      s := s.insert name
    s

  let mut nodesList : List NodeInfo := []

  for declName in activeNames.toList do
    if let some cinfo := env.find? declName then
      let nameStr := declName.toString
      if !declName.isInternal && !nameStr.startsWith "_" then
        let isMathlib := nameStr.startsWith "Mathlib"
        let typeConstants := cinfo.type.getUsedConstants.toList
        let valueConstants := match cinfo.value? with
          | some val => val.getUsedConstants.toList
          | none => []
        let allDeps := (typeConstants ++ valueConstants).eraseDups
          |>.filter (!·.isInternal)
          |>.map toString

        let typeStr ← Meta.ppExpr cinfo.type
        let nativeSExpr := exprToSExpr cinfo.type
        let kindStr := if cinfo.isTheorem then "theorem" else "lemma"

        nodesList := {
          id := nameStr,
          name := if declName.isAnonymous then nameStr else declName.getString!,
          kind := kindStr,
          statement_lean := typeStr.pretty,
          statement_sexpr := nativeSExpr,
          dependencies := allDeps,
          is_mathlib := isMathlib,
          tactics_count := 10
        } :: nodesList

  return {
    version := "2.0",
    target_theorem := target.toString,
    nodes := nodesList
  }
