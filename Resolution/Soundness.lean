import Resolution.Semantics
import Resolution.Checker

namespace Resolution

universe u
variable {D : Type u} (M : Model D)

theorem resolve_sound {a b d : Clause} {s : Step}
    (ha : Valid M a) (hb : Valid M b) (h : resolve a b s = .ok d) :
    Valid M d := by
  unfold resolve at h
  split at h
  · rename_i l xs r ys hl hr
    split at h
    · rename_i heq
      injection h with hd
      subst d
      intro v
      have h₁ := pick_sound M v hl (instance_sound M _ _ ha v)
      have h₂ := pick_sound M v hr (instance_sound M _ _ hb v)
      rcases h₁ with hp | ⟨k, hk, ht⟩
      · rcases h₂ with hq | ⟨k, hk, ht⟩
        · exact False.elim (flip_conflict M v r (heq ▸ hp) hq)
        · exact ⟨k, List.mem_append.mpr (.inr hk), ht⟩
      · exact ⟨k, List.mem_append.mpr (.inl hk), ht⟩
    · contradiction
  all_goals contradiction

theorem replay_sound {db : CNF} {last : Nat} {ss : List Step}
    (h : replay db last ss = .ok ()) (hm : Models M db) (hne : Nonempty D) :
    False := by
  induction ss generalizing db with
  | nil =>
    simp only [replay] at h
    split at h
    · rename_i he
      obtain ⟨x⟩ := hne
      have hn := hm [] (entry_mem he) (fun _ => x)
      simp [Satisfies] at hn
    · contradiction
  | cons s ss ih =>
    simp only [replay] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · rename_i a b ha hb
      split at h
      · contradiction
      · rename_i c hr
        split at h
        · apply ih h
          intro e he
          rcases List.mem_append.mp he with hi | hi
          · exact hm e hi
          · have hec := List.mem_singleton.mp hi
            subst e
            exact resolve_sound M (hm a (entry_mem ha)) (hm b (entry_mem hb)) hr
        · contradiction
    all_goals contradiction

/-- No model on any nonempty carrier in the chosen universe satisfies the input. -/
theorem check_sound {input : CNF} {cert : Certificate}
    (h : check input cert = true) : Unsat.{u} input := by
  intro A hne N hm
  unfold check verify at h
  split at h
  · cases hr : replay input cert.finalId cert.steps with
    | ok x => exact replay_sound N hr hm hne
    | error e => simp [hr, Except.isOk, Except.toBool] at h
  · contradiction

end Resolution
