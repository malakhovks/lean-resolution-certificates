import Std

/-! Direct logical controls. This module imports no certificate code. -/
namespace Examples.Direct

theorem scrooge {D : Type u} (s t r : D)
    (child reindeer red weird clown : D → Prop) (loves : D → D → Prop)
    (h₁ : ∀ x, child x → loves x t)
    (h₂ : ∀ x, loves x t → ∀ y, reindeer y → loves x y)
    (h₃ : reindeer r ∧ red r)
    (h₄ : ∀ x, red x → weird x ∨ clown x)
    (h₅ : ¬ ∃ x, reindeer x ∧ clown x)
    (h₆ : ∀ x, weird x → ¬ loves s x) : ¬ child s := by
  intro hc
  rcases h₄ r h₃.2 with hw | hk
  · exact h₆ r hw (h₂ s (h₁ s hc) r h₃.1)
  · exact h₅ ⟨r, h₃.1, hk⟩

theorem unifiable_not_tautological :
    ¬ (∀ x y : Bool, x = true ∨ ¬ y = true) := by
  intro h
  rcases h false true with h₁ | h₂
  · contradiction
  · exact h₂ rfl

end Examples.Direct
