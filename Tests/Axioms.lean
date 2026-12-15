import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Examples.John
import Examples.Dependent
import Examples.Direct
import Tests.Correspondence
import Tests.Adequacy

#check Resolution.check_sound
#check Resolution.checkLinear_sound
#check Resolution.checkLinear_iff
#check Resolution.Encodes.accepted_iff
#check Resolution.LinearDerivation.ofAccepted
#check Resolution.LinearDerivation.encode_accepted
#check Resolution.accepted_iff_aligned
#check Resolution.linear_refutation_iff
#check Resolution.LinearDerivation.unsat
#check Resolution.canonicalize_idempotent
#check Resolution.same_derivation_iff
#check Resolution.rename_encoding
#check Resolution.accepted_iff_prescribed
#check Resolution.resolve_length
#check Tests.Adequacy.weakened_consequence
#check Tests.Adequacy.weakened_impossible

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

#print axioms Resolution.inputAt
#print axioms Resolution.ApartNames
#print axioms Resolution.Inference.Rule
#print axioms Resolution.LinearDerivation
#print axioms Resolution.LinearRefutation
#print axioms Resolution.subst_ren
#print axioms Resolution.instance_transport
#print axioms Resolution.tabulate_keys
#print axioms Resolution.tabulate_nodup
#print axioms Resolution.tabulate_lookup
#print axioms Resolution.Inference.unpair_left
#print axioms Resolution.Inference.unpair_right
#print axioms Resolution.Inference.Represents
#print axioms Resolution.Inference.bindings_represent
#print axioms Resolution.Inference.Represents.instances
#print axioms Resolution.pick_decompose
#print axioms Resolution.pick_at
#print axioms Resolution.pick_last_iff
#print axioms Resolution.resolve_iff_rule
#print axioms Resolution.Bridge.check_iff_run
#print axioms Resolution.Bridge.run_nil
#print axioms Resolution.Bridge.run_cons
#print axioms Resolution.Certificate.extract
#print axioms Resolution.Alignment
#print axioms Resolution.Encodes
#print axioms Resolution.Alignment.length_eq
#print axioms Resolution.LinearDerivation.encode
#print axioms Resolution.LinearDerivation.encode_represents
#print axioms Resolution.Alignment.run_iff
#print axioms Resolution.extract_represents
#print axioms Resolution.Encodes.accepted_iff
#print axioms Resolution.LinearDerivation.ofAccepted
#print axioms Resolution.LinearDerivation.encode_accepted
#print axioms Resolution.LinearDerivation.unsat
#print axioms Resolution.accepted_iff_aligned
#print axioms Resolution.linear_refutation_iff
#print axioms Resolution.canonicalize
#print axioms Resolution.Encodes.canonical
#print axioms Resolution.Encodes.transfer
#print axioms Resolution.canonicalize_accepted
#print axioms Resolution.canonicalize_idempotent
#print axioms Resolution.same_derivation_iff
#print axioms Tests.Correspondence.scrooge_extract
#print axioms Tests.Correspondence.scrooge_encode
#print axioms Tests.Correspondence.john_extract
#print axioms Tests.Correspondence.john_encode
#print axioms Tests.Correspondence.collapsed_rejected
#print axioms Tests.Correspondence.not_last_has_no_aligned_derivation
#print axioms Tests.Correspondence.ancestor_has_no_aligned_derivation
#print axioms Tests.Correspondence.functional_refutes
#print axioms Tests.Correspondence.functional_encoding
#print axioms Tests.Correspondence.functional_linear
#print axioms Tests.Correspondence.empty_root
#print axioms Tests.Correspondence.zero_steps
#print axioms Tests.Correspondence.padded_accepted
#print axioms Tests.Correspondence.padded_shared
#print axioms Tests.Correspondence.different_pivot_images
#print axioms Tests.Correspondence.omitted_identity
#print axioms Tests.Correspondence.unchecked_repair
#print axioms Tests.Correspondence.distinct_empty_addresses

#print axioms Resolution.Inference.renamed_left
#print axioms Resolution.Inference.renamed_right
#print axioms Resolution.Inference.Represents.renamed
#print axioms Resolution.Prescribed
#print axioms Resolution.DerivationData.renamed
#print axioms Resolution.Alignment.renamed
#print axioms Resolution.Encodes.renamed
#print axioms Resolution.rename_encoding
#print axioms Resolution.accepted_iff_prescribed
#print axioms Tests.Correspondence.prescribed_bindings
#print axioms Tests.Correspondence.prescribed_scrooge
#print axioms Tests.Correspondence.prescribed_image

#print axioms Resolution.resolve_length
#print axioms Tests.Adequacy.exact_step
#print axioms Tests.Adequacy.weakened_consequence
#print axioms Tests.Adequacy.weakened_impossible
#print axioms Tests.Adequacy.weakened_rejected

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
    ``Tests.strict_filter,
    ``Resolution.inputAt,
    ``Resolution.ApartNames,
    ``Resolution.Inference.Rule,
    ``Resolution.LinearDerivation,
    ``Resolution.LinearRefutation,
    ``Resolution.subst_ren,
    ``Resolution.instance_transport,
    ``Resolution.tabulate_keys,
    ``Resolution.tabulate_nodup,
    ``Resolution.tabulate_lookup,
    ``Resolution.Inference.unpair_left,
    ``Resolution.Inference.unpair_right,
    ``Resolution.Inference.Represents,
    ``Resolution.Inference.bindings_represent,
    ``Resolution.Inference.Represents.instances,
    ``Resolution.pick_decompose,
    ``Resolution.pick_at,
    ``Resolution.pick_last_iff,
    ``Resolution.resolve_iff_rule,
    ``Resolution.Bridge.check_iff_run,
    ``Resolution.Bridge.run_nil,
    ``Resolution.Bridge.run_cons,
    ``Resolution.Certificate.extract,
    ``Resolution.Alignment,
    ``Resolution.Encodes,
    ``Resolution.Alignment.length_eq,
    ``Resolution.LinearDerivation.encode,
    ``Resolution.LinearDerivation.encode_represents,
    ``Resolution.Alignment.run_iff,
    ``Resolution.extract_represents,
    ``Resolution.Encodes.accepted_iff,
    ``Resolution.LinearDerivation.ofAccepted,
    ``Resolution.LinearDerivation.encode_accepted,
    ``Resolution.LinearDerivation.unsat,
    ``Resolution.accepted_iff_aligned,
    ``Resolution.linear_refutation_iff,
    ``Resolution.canonicalize,
    ``Resolution.Encodes.canonical,
    ``Resolution.Encodes.transfer,
    ``Resolution.canonicalize_accepted,
    ``Resolution.canonicalize_idempotent,
    ``Resolution.same_derivation_iff,
    ``Tests.Correspondence.scrooge_extract,
    ``Tests.Correspondence.scrooge_encode,
    ``Tests.Correspondence.john_extract,
    ``Tests.Correspondence.john_encode,
    ``Tests.Correspondence.collapsed_rejected,
    ``Tests.Correspondence.not_last_has_no_aligned_derivation,
    ``Tests.Correspondence.ancestor_has_no_aligned_derivation,
    ``Tests.Correspondence.functional_refutes,
    ``Tests.Correspondence.functional_encoding,
    ``Tests.Correspondence.functional_linear,
    ``Tests.Correspondence.empty_root,
    ``Tests.Correspondence.zero_steps,
    ``Tests.Correspondence.padded_accepted,
    ``Tests.Correspondence.padded_shared,
    ``Tests.Correspondence.different_pivot_images,
    ``Tests.Correspondence.omitted_identity,
    ``Tests.Correspondence.unchecked_repair,
    ``Tests.Correspondence.distinct_empty_addresses,
    ``Resolution.Inference.renamed_left,
    ``Resolution.Inference.renamed_right,
    ``Resolution.Inference.Represents.renamed,
    ``Resolution.Prescribed,
    ``Resolution.DerivationData.renamed,
    ``Resolution.Alignment.renamed,
    ``Resolution.Encodes.renamed,
    ``Resolution.rename_encoding,
    ``Resolution.accepted_iff_prescribed,
    ``Tests.Correspondence.prescribed_bindings,
    ``Tests.Correspondence.prescribed_scrooge,
    ``Tests.Correspondence.prescribed_image,
    ``Resolution.resolve_length,
    ``Tests.Adequacy.exact_step,
    ``Tests.Adequacy.weakened_consequence,
    ``Tests.Adequacy.weakened_impossible,
    ``Tests.Adequacy.weakened_rejected]
  for decl in targets do
    for ax in ← collectAxioms decl do
      unless [``propext, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {decl}"
  logInfo m!"PASS transitive dependencies within allowlist ({targets.length} declarations)"
