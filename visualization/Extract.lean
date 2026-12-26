import Qvanta
open Lean

/-- Auxiliary constants (recursors, matchers, `_proof_n`, …) are walked through, not shown. -/
def aux (env : Environment) (n : Name) : Bool :=
  isAuxRecursor env n || isNoConfusion env n || n.isInternalDetail ||
  (n.isInternal && (privateToUserName? n).isNone)

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

partial def deps (env : Environment) (isLocal : Name → Bool) (c : Name) : NameSet := Id.run do
  let mut out : NameSet := {}
  let mut seen : NameSet := {}
  let mut todo : Array Name := match env.find? c with
    | some ci => ci.getUsedConstantsAsSet.toArray | none => #[]
  while h : todo.size > 0 do
    let n := todo.back; todo := todo.pop
    if seen.contains n || n == c then continue
    seen := seen.insert n
    if !isLocal n then continue
    if aux env n then
      if let some ci := env.find? n then todo := todo ++ ci.getUsedConstantsAsSet.toArray
    else out := out.insert n
  return out

def esc (s : String) : String := (toString (Json.str s))

#eval show CoreM Unit from do
  let env ← getEnv
  let papers : List (String × String) :=
    [("ES", "Qvanta.NumberTheory.ErdosStraus"), ("EH", "Qvanta.Combinatorics.ErdosHajnalThreshold")]
  let mut parts : Array String := #[]
  for (tag, pre) in papers do
    let isLocal := fun n => (pre.toName).isPrefixOf (moduleOf env n)
    let names := env.constants.toList.map (·.1) |>.filter (fun n => isLocal n && !aux env n)
    let mut rows : Array String := #[]
    for n in names do
      let ds := deps env isLocal n
      let r ← findDeclarationRanges? n
      let (a, b) := match r with | some r => (r.range.pos.line, r.range.endPos.line) | none => (0, 0)
      let user := (privateToUserName? n).getD n
      let kind := match env.find? n with
        | some (.thmInfo _) => "theorem" | some (.defnInfo _) => "def" | some (.inductInfo _) => "inductive"
        | some (.ctorInfo _) => "constructor" | some (.axiomInfo _) => "axiom" | some (.opaqueInfo _) => "opaque" | _ => "other"
      let dl := ", ".intercalate (ds.toList.map (fun d => esc (toString ((privateToUserName? d).getD d))))
      rows := rows.push s!"\{\"name\":{esc (toString user)},\"module\":{esc (toString (moduleOf env n))},\"kind\":\"{kind}\",\"start\":{a},\"end\":{b},\"deps\":[{dl}]}"
    parts := parts.push s!"{esc tag}:[{",".intercalate rows.toList}]"
  IO.FS.writeFile "../visualization/decls.json" ("{" ++ ",".intercalate parts.toList ++ "}")
