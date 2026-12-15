import Resolution.Linear
import Resolution.Wire

open Resolution

private def report (reason : Reason) : String :=
  match reason with
  | .badId => "bad-id"
  | .badParent => "bad-parent"
  | .repeatedBinding => "repeated-binding"
  | .badIndex => "bad-index"
  | .notComplementary => "not-complementary"
  | .wrongResult => "wrong-result"
  | .badFinalId => "bad-final-id"
  | .notEmpty => "not-empty"
  | .wrongCenter => "wrong-center"
  | .nonInputSide => "non-input-side"
  | .notLast => "not-last"

private def inputError (msg : String) : IO UInt32 := do
  IO.eprintln s!"INPUT_ERROR {msg}"
  return 2

def main (args : List String) : IO UInt32 := do
  let ["--mode", mode, cnfPath, tracePath] := args
    | return ← inputError "usage: check-cert --mode resolution|linear-input-last CNF TRACE"
  let checker ← match mode with
    | "resolution" => pure verify
    | "linear-input-last" => pure verifyLinear
    | _ => return ← inputError "unknown mode"
  try
    let db ← match Wire.input (← IO.FS.readFile cnfPath) with
      | .ok db => pure db
      | .error msg => return ← inputError s!"CNF: {msg}"
    let cert ← match Wire.certificate (← IO.FS.readFile tracePath) with
      | .ok cert => pure cert
      | .error msg => return ← inputError s!"certificate: {msg}"
    match checker db cert with
    | .ok () =>
      IO.println s!"ACCEPT mode={mode} clauses={db.length} steps={cert.steps.length} final={cert.finalId}"
      return 0
    | .error e =>
      IO.println s!"REJECT mode={mode} id={e.id} reason={report e.reason}"
      return 1
  catch err => inputError err.toString
