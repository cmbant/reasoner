module

public import FormalResearch.ModularBootstrap.Mixtures.Source

/-!
# Bessel-series coefficients of the Cardy weight of a shift source

For `src : ShiftSource` (weight `w`, shift measure `λ`) and `a, t ∈ ℝ`:

`V_a(t) = (2π t)^{w-1} ∑_k b_k(t) U_k(a)`, `b_k(t) = (4π² t)^k / (k! (k+w-1)!)`,
`U_k(a) = ∫ (a - r)^k dλ(r)` (`ShiftSource.coefU`),

since `K_α(t) = (2π t)^{w-1} ∑_k b_k(t) α^k`. The series identity and the coefficientwise comparison
`d U'_k ≤ U_k ≤ D U'_k ⟹ d V' ≤ V ≤ D V'` on `t ≥ 0` (the "coefficientwise in `V(t)/t^{w-1}`, hence pointwise"
comparison of Proposition PM-S0) are proved for a signed measure in `Mixtures/DominatedFloorSeries`
(`lamCardyV_eq_tsum`, `lamCardyV_lower_of_coefU`, `lamCardyV_upper_of_coefU`); `ShiftSource.src_lamCoefU` relates
the two.
-/

@[expose] public section

open Finset Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap.Crossing

/-- `b_k(t) = (4π² t)^k / (k! (k+w-1)!)`. -/
noncomputable def besselCoeff (w : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  (4 * π ^ 2 * t) ^ k / ((k.factorial : ℝ) * ((k + w - 1).factorial : ℝ))

lemma kernelKTerm_eq (w : ℕ) (α t : ℝ) (k : ℕ) :
    kernelKTerm w α t k = besselCoeff w t k * α ^ k := by
  unfold kernelKTerm besselCoeff
  rw [show 4 * π ^ 2 * α * t = (4 * π ^ 2 * t) * α by ring, mul_pow]
  ring

lemma besselCoeff_nonneg (w : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ besselCoeff w t k := by
  unfold besselCoeff; positivity

namespace ShiftSource

variable (src : ShiftSource)

/-- `U_k(a) = ∫ (a - r)^k dλ(r)`. -/
noncomputable def coefU (a : ℝ) (k : ℕ) : ℝ :=
  FiveTerm.CtuWeightMeasure.sInt src.μp src.μn fun r => (a - r) ^ k

end ShiftSource

end FormalResearch.ModularBootstrap.Mixtures
