import Resolution.Encoding
import Resolution.Rule
import Resolution.Run

/-! A trace-by-trace correspondence and a constructive existence equivalence.
    The independent derivations live in Resolution.Derivation. -/
namespace Resolution

open Bridge

private theorem next_iff {input : CNF} {a b : Clause} {w : Inference} {ws}
    (side : inputAt input w.side = some b) :
    LinearDerivation input a (w :: ws) ↔ w.Rule a b ∧ LinearDerivation input w.result ws := by
  constructor
  · intro h
    cases h with
    | next hside rule tail =>
      obtain rfl := Option.some.inj (hside.symm.trans side)
      exact ⟨rule, tail⟩
  · rintro ⟨rule, rest⟩
    exact .next side rule rest

/-- Under the address and substitution invariant, replay exactly reflects
    the mathematical inference rules, at any valid prefix of the database. -/
theorem Alignment.run_iff {input db : CNF} {n i a ws ss f}
    (h : Alignment input n i a ws ss f) (hn : n = db.length)
    (ext : Extends input db) (ha : entry db i = some a) :
    Run input db i a ss f ↔ LinearDerivation input a ws := by
  induction h generalizing db with
  | nil =>
    rw [run_nil ha]
    constructor
    · rintro ⟨_, rfl⟩
      exact .done
    · intro h
      cases h
      exact ⟨rfl, rfl⟩
  | @cons n i a b w ws s ss f side hid left right last pivot subst result _ ih =>
    have step := resolve_iff_rule (s := s) subst pivot last
    have tail := ih (db := db ++ [w.result]) (by simp [hn]) (ext.push _) (by
      rw [hn]; exact entry_push db _)
    rw [run_cons ext ha, next_iff side]
    constructor
    · rintro ⟨_, _, _, _, ⟨b', hb, ok⟩, rest⟩
      rw [right, side] at hb
      obtain rfl := Option.some.inj hb
      rw [result] at ok
      rw [hid, result] at rest
      exact ⟨step.mp ok, tail.mp rest⟩
    · rintro ⟨rule, rest⟩
      refine ⟨hid.trans hn, left, last, subst.unique, ⟨b, right ▸ side, ?_⟩, ?_⟩
      · rw [result]; exact step.mpr rule
      · rw [hid, result]; exact tail.mpr rest

private theorem align_of_run {input db : CNF} {i a ss f} (ext : Extends input db)
    (ha : entry db i = some a) (h : Run input db i a ss f) :
    Alignment input db.length i a (ss.map Step.asInference) ss f := by
  induction ss generalizing db i a with
  | nil =>
    obtain ⟨rfl, _⟩ := (run_nil ha).mp h
    exact .nil
  | cons s ss ih =>
    obtain ⟨hid, left, last, unique, ⟨b, hb, _⟩, rest⟩ := (run_cons ext ha).mp h
    have t := ih (ext.push s.result) (by rw [hid]; exact entry_push db _) rest
    refine .cons hb hid left rfl last rfl ⟨unique, fun _ _ => rfl, fun _ _ => rfl⟩ rfl ?_
    simpa [hid, Step.asInference] using t

theorem extract_represents {input : CNF} {c : Certificate}
    (h : checkLinear input c = true) : Encodes input c.extract c := by
  obtain ⟨i, a, ha, run⟩ := (check_iff_run input c.steps c.finalId).mp h
  have align := align_of_run (extends_self input) ((entry_eq _ _).trans ha) run
  have root : c.extract.start = i := align.start_eq
  unfold Encodes
  rw [root]
  exact ⟨a, ha, align⟩

/-- Exact correspondence for each aligned certificate, not just for
    certificates produced by the canonical encoder. -/
theorem Encodes.accepted_iff {input : CNF} {d : DerivationData} {c : Certificate}
    (h : Encodes input d c) :
    checkLinear input c = true ↔ LinearRefutation input d := by
  obtain ⟨a, ha, align⟩ := h
  have equiv := align.run_iff rfl (extends_self _) ((entry_eq _ _).trans ha)
  constructor
  · intro ok
    obtain ⟨i, a', ha', run⟩ := (check_iff_run input c.steps c.finalId).mp ok
    have other := align_of_run (extends_self input) ((entry_eq _ _).trans ha') run
    obtain rfl := other.start_eq.symm.trans align.start_eq
    obtain rfl := Option.some.inj (ha'.symm.trans ha)
    exact ⟨_, ha, equiv.mp run⟩
  · rintro ⟨a', ha', deriv⟩
    obtain rfl := Option.some.inj (ha'.symm.trans ha)
    exact (check_iff_run input c.steps c.finalId).mpr ⟨_, _, ha, equiv.mpr deriv⟩

namespace LinearDerivation

theorem ofAccepted {input : CNF} {c : Certificate}
    (h : checkLinear input c = true) : LinearRefutation input c.extract :=
  (extract_represents h).accepted_iff.mp h

theorem encode_accepted {input : CNF} {d : DerivationData} (h : LinearRefutation input d) :
    checkLinear input (encode input d) = true :=
  (encode_represents h).accepted_iff.mpr h

theorem unsat {input : CNF} {d : DerivationData} (h : LinearRefutation input d) :
    Unsat.{u} input :=
  checkLinear_sound (encode_accepted h)

end LinearDerivation

theorem accepted_iff_aligned (input : CNF) (c : Certificate) :
    checkLinear input c = true ↔
      ∃ d, LinearRefutation input d ∧ Encodes input d c := by
  constructor
  · intro ok
    exact ⟨c.extract, LinearDerivation.ofAccepted ok, extract_represents ok⟩
  · rintro ⟨d, refutes, rel⟩
    exact rel.accepted_iff.mpr refutes

/-- Existence in the specified calculus only. No completeness claim for
    first-order logic or for a search procedure is made here. -/
theorem linear_refutation_iff (input : CNF) :
    (∃ d, LinearRefutation input d) ↔ ∃ c, checkLinear input c = true := by
  constructor
  · rintro ⟨d, h⟩
    exact ⟨LinearDerivation.encode input d, LinearDerivation.encode_accepted h⟩
  · rintro ⟨c, h⟩
    exact ⟨c.extract, LinearDerivation.ofAccepted h⟩

end Resolution
