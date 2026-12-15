import Tests.Controls
import Resolution.Wire
import Examples.John
import Examples.Dependent

/-! Check the boundary between the on-disk samples and the kernel-checked declarations. -/
open Resolution Examples

private def compareFile [DecidableEq α] (path : String)
    (decode : String → Except String α) (expected : α) : IO Unit := do
  match decode (← IO.FS.readFile path) with
  | .error msg => throw (IO.userError s!"{path}: {msg}")
  | .ok value =>
    if value = expected then IO.println s!"PASS decoded = declared: {path}"
    else throw (IO.userError s!"fixture mismatch: {path}")

def main : IO Unit := do
  let input := fun path => compareFile path Wire.input
  let trace := fun path => compareFile path Wire.certificate
  input "Examples/data/scrooge.cnf.json" Scrooge.input
  trace "Examples/data/scrooge.trace.json" Scrooge.ordinary
  trace "Examples/data/scrooge-linear.trace.json" Scrooge.linear
  trace "Tests/data/wrong-substitution.trace.json" Tests.badBinding
  trace "Tests/data/wrong-result.trace.json" Tests.badResult
  input "Tests/data/ancestor.cnf.json" Tests.ancestorInput
  trace "Tests/data/ancestor.trace.json" Tests.ancestorTrace
  input "Examples/data/john.cnf.json" John.input
  trace "Examples/data/john.trace.json" John.trace
  input "Examples/data/dependent.cnf.json" Dependent.input
  trace "Examples/data/dependent.trace.json" Dependent.trace
