import Lean.Data.Json
import Resolution.Checker

/-! Boundary code for untrusted JSON. The semantic theorem starts at CNF and Certificate. -/
namespace Resolution.Wire
open Lean

abbrev Decode := Except String

private def fields (j : Json) (keys : List String) : Decode Unit := do
  let obj ← j.getObj?
  unless obj.size == keys.length && keys.all (fun k => obj.contains k) do
    throw s!"expected exactly the fields {keys}"

private def name (j : Json) : Decode String := do
  let s ← j.getStr?
  if s.isEmpty then throw "empty symbol" else return s

private def many (f : Json → Decode α) (j : Json) : Decode (List α) := do
  (← j.getArr?).toList.mapM f

/-- Bare natural = variable, string = constant, object = non-nullary application. -/
def term : Nat → Json → Decode Term
  | _, .str s => do return .app (← name (.str s)) []
  | _, .num n => do return .var (← Json.getNat? (.num n))
  | 0, _ => .error "term nesting limit exceeded"
  | d + 1, j => do
    fields j ["fn", "args"]
    let xs ← many (term d) (← j.getObjVal? "args")
    if xs.isEmpty then throw "use a string for a constant"
    return .app (← name (← j.getObjVal? "fn")) xs

private def literal (j : Json) : Decode Literal := do
  fields j ["pos", "pred", "args"]
  return ⟨← (← j.getObjVal? "pos").getBool?, ← name (← j.getObjVal? "pred"),
    ← many (term 128) (← j.getObjVal? "args")⟩

private def bindPair (j : Json) : Decode (Nat × Term) := do
  let #[x, t] ← j.getArr? | throw "expected a [variable, term] pair"
  return (← x.getNat?, ← term 128 t)

private def step (j : Json) : Decode Step := do
  fields j ["id", "left", "right", "leftIdx", "rightIdx", "bindings", "result"]
  let nat := fun k => j.getObjVal? k >>= Json.getNat?
  return ⟨← nat "id", ← nat "left", ← nat "right", ← nat "leftIdx", ← nat "rightIdx",
    ← many bindPair (← j.getObjVal? "bindings"), ← many literal (← j.getObjVal? "result")⟩

def input (s : String) : Decode CNF := do
  let j ← Json.parse s
  fields j ["clauses"]
  many (many literal) (← j.getObjVal? "clauses")

def certificate (s : String) : Decode Certificate := do
  let j ← Json.parse s
  fields j ["steps", "finalId"]
  return ⟨← many step (← j.getObjVal? "steps"), ← (← j.getObjVal? "finalId").getNat?⟩

end Resolution.Wire
