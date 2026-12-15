import Resolution.Rule
import Examples.Dependent

/-!
Comparison case from Z. Chihani, D. Miller and F. Renaud,
"Foundational Proof Certificates in First-Order Logic", CADE 2013, §5,
https://doi.org/10.1007/978-3-642-38574-2_11 (author PDF p. 13).
This is a test of our binary rule, independent of any linear restriction.
It does not run or formalize the other authors' checker.
-/

namespace Tests.Adequacy
open Resolution Examples Examples.Dependent

def a : Clause := [pos "p" [v 0], pos "r" [f (v 0)]]
def b : Clause := [neg "p" [f (v 0)], pos "q" [v 0]]

def residual : Clause := [pos "r" [f (f (f (v 0)))], pos "q" [f (v 0)]]
def weakened : Clause := residual ++ [pos "s" [f (v 0)]]

-- Keys 0 and 1 belong to different parents. Images are inserted once.
def step : Step :=
  ⟨2, 0, 1, 0, 0, [(0, f (f (v 0))), (1, f (v 0))], residual⟩

theorem exact_step : resolve a b step = .ok residual := by rfl

theorem weakened_consequence {D : Type u} (M : Model D)
    (ha : Valid M a) (hb : Valid M b) : Valid M weakened := by
  intro v
  obtain ⟨l, hl, h⟩ := resolve_sound M ha hb exact_step v
  exact ⟨l, List.mem_append.mpr (.inl hl), h⟩

/-- No pivot selection or alternative substitution could produce this
    weakened consequence in one binary step on these same two parents. -/
theorem weakened_impossible (s : Step) : resolve a b s ≠ .ok weakened := by
  intro ok
  have wrong : 4 = 5 := resolve_length ok
  contradiction

theorem weakened_rejected :
    verify [a, b] ⟨[{step with result := weakened}], 2⟩ = .error ⟨2, .wrongResult⟩ := by rfl

end Tests.Adequacy
