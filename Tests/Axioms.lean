import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Examples.John
import Examples.Dependent
import Examples.Direct
import Tests.Controls

#check Resolution.check_sound
#check Resolution.checkLinear_sound
#check Resolution.checkLinear_iff

#print axioms Resolution.leftVar_inj
#print axioms Resolution.rightVar_inj
#print axioms Resolution.apart
#print axioms Resolution.eval_subst
#print axioms Resolution.holds_subst
#print axioms Resolution.subst_sound
#print axioms Resolution.rename_sound
#print axioms Resolution.instance_sound
#print axioms Resolution.pick_sound
#print axioms Resolution.resolve
#print axioms Resolution.resolve_sound
#print axioms Resolution.replay
#print axioms Resolution.replay_sound
#print axioms Resolution.check
#print axioms Resolution.check_sound
#print axioms Resolution.guardLinear_iff
#print axioms Resolution.checkLinear
#print axioms Resolution.checkLinear_iff
#print axioms Resolution.checkLinear_sound
#print axioms Examples.Scrooge.ordinary_accepted
#print axioms Examples.Scrooge.linear_accepted
#print axioms Examples.Scrooge.ordinary_not_linear
#print axioms Examples.Scrooge.unsat
#print axioms Examples.Scrooge.unsat_linear
#print axioms Examples.John.accepted
#print axioms Examples.John.unsat
#print axioms Examples.Dependent.accepted
#print axioms Examples.Dependent.unsat
#print axioms Examples.Dependent.witness_varies
#print axioms Examples.Direct.scrooge
#print axioms Examples.Direct.unifiable_not_tautological
#print axioms Tests.binding_rejected
#print axioms Tests.result_rejected
#print axioms Tests.order_rejected
#print axioms Tests.ancestor_ordinary
#print axioms Tests.ancestor_rejected
#print axioms Tests.strict_filter

-- A transitive, machine-enforced allowlist in addition to the readable output.
open Lean in
run_cmd do
  let targets : List Name := [
    ``Resolution.leftVar_inj,
    ``Resolution.rightVar_inj,
    ``Resolution.apart,
    ``Resolution.eval_subst,
    ``Resolution.holds_subst,
    ``Resolution.subst_sound,
    ``Resolution.rename_sound,
    ``Resolution.instance_sound,
    ``Resolution.pick_sound,
    ``Resolution.resolve,
    ``Resolution.resolve_sound,
    ``Resolution.replay,
    ``Resolution.replay_sound,
    ``Resolution.check,
    ``Resolution.check_sound,
    ``Resolution.guardLinear_iff,
    ``Resolution.checkLinear,
    ``Resolution.checkLinear_iff,
    ``Resolution.checkLinear_sound,
    ``Examples.Scrooge.ordinary_accepted,
    ``Examples.Scrooge.linear_accepted,
    ``Examples.Scrooge.ordinary_not_linear,
    ``Examples.Scrooge.unsat,
    ``Examples.Scrooge.unsat_linear,
    ``Examples.John.accepted,
    ``Examples.John.unsat,
    ``Examples.Dependent.accepted,
    ``Examples.Dependent.unsat,
    ``Examples.Dependent.witness_varies,
    ``Examples.Direct.scrooge,
    ``Examples.Direct.unifiable_not_tautological,
    ``Tests.binding_rejected,
    ``Tests.result_rejected,
    ``Tests.order_rejected,
    ``Tests.ancestor_ordinary,
    ``Tests.ancestor_rejected,
    ``Tests.strict_filter]
  for decl in targets do
    for ax in ← collectAxioms decl do
      unless [``propext, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {decl}"
  logInfo m!"PASS transitive dependencies within allowlist ({targets.length} declarations)"
