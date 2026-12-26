import Qvanta
open Lean

/-!
Writes `visualization/decls.json`: for each paper, every declaration of its Lean
modules with its source range, kind, axioms, the paper's declarations it uses and
the first Mathlib declarations it uses. Auxiliary constants (recursors, matchers,
`_proof_n`, …) are walked through, not shown. The walk stops at Mathlib: the
internal prerequisites of Mathlib declarations are not followed. Lean core is omitted.
Run from `lean/` with `lake env lean ../visualization/Extract.lean`.
-/

def aux (env : Environment) (n : Name) : Bool :=
  isAuxRecursor env n || isNoConfusion env n || n.isInternalDetail ||
  (n.isInternal && (privateToUserName? n).isNone)

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.header.mainModule

def isMathlib (env : Environment) (n : Name) : Bool := (`Mathlib).isPrefixOf (moduleOf env n)

/-- The paper's declarations and the Mathlib declarations that `c` uses directly. -/
def deps (env : Environment) (isLocal : Name → Bool) (c : Name) : NameSet × NameSet := Id.run do
  let mut out : NameSet := {}
  let mut math : NameSet := {}
  let mut seen : NameSet := {}
  let mut todo : Array Name := match env.find? c with
    | some ci => ci.getUsedConstantsAsSet.toArray | none => #[]
  while h : todo.size > 0 do
    let n := todo.back; todo := todo.pop
    if seen.contains n || n == c then continue
    seen := seen.insert n
    if isLocal n then
      if aux env n then
        if let some ci := env.find? n then todo := todo ++ ci.getUsedConstantsAsSet.toArray
      else out := out.insert n
    else if isMathlib env n && !aux env n then math := math.insert n
  return (out, math)

def esc (s : String) : String := toString (Json.str s)
def nm (n : Name) : String := esc (toString ((privateToUserName? n).getD n))

def kindOf (env : Environment) (n : Name) : String :=
  match env.find? n with
  | some (.thmInfo _) => "theorem" | some (.defnInfo _) => "def"
  | some (.inductInfo _) => "inductive" | some (.ctorInfo _) => "constructor"
  | some (.axiomInfo _) => "axiom" | some (.opaqueInfo _) => "opaque"
  | some (.recInfo _) => "recursor" | some (.quotInfo _) => "quotient" | none => "other"

def range (n : Name) : CoreM (Nat × Nat) := do
  match ← findDeclarationRanges? n with
  | some r => return (r.range.pos.line, r.range.endPos.line)
  | none => return (0, 0)

#eval show CoreM Unit from do
  let env ← getEnv
  let papers : List (String × String) :=
    [("ES", "Qvanta.NumberTheory.ErdosStraus"), ("EH", "Qvanta.Combinatorics.ErdosHajnalThreshold")]
  let mut parts : Array String := #[]
  for (tag, pre) in papers do
    let isLocal := fun n => (pre.toName).isPrefixOf (moduleOf env n)
    let names := env.constants.toList.map (·.1) |>.filter (fun n => isLocal n && !aux env n)
    let mut rows : Array String := #[]
    let mut roots : NameSet := {}
    for n in names do
      let (ds, ms) := deps env isLocal n
      roots := ms.foldl (·.insert ·) roots
      let (a, b) ← range n
      let axs ← collectAxioms n
      rows := rows.push s!"\{\"name\":{nm n},\"module\":{esc (toString (moduleOf env n))},\"kind\":\"{kindOf env n}\",\"start\":{a},\"end\":{b},\"deps\":[{",".intercalate (ds.toList.map nm)}],\"mathlib\":[{",".intercalate (ms.toList.map nm)}],\"axioms\":[{",".intercalate (axs.toList.map (esc ∘ toString))}]}"
    let mut mrows : Array String := #[]
    for n in roots.toList do
      let (a, b) ← range n
      mrows := mrows.push s!"\{\"name\":{nm n},\"module\":{esc (toString (moduleOf env n))},\"kind\":\"{kindOf env n}\",\"start\":{a},\"end\":{b}}"
    parts := parts.push s!"{esc tag}:\{\"decls\":[{",".intercalate rows.toList}],\"roots\":[{",".intercalate mrows.toList}]}"
  IO.FS.writeFile "../visualization/decls.json" ("{" ++ ",".intercalate parts.toList ++ "}")
