module

public import FormalResearch.ModularBootstrap.Mixtures.Source

/-!
# Bessel-series coefficients of the Cardy weight of an atomic shift source

For `src : ShiftSource` (weight `w`, atoms `coef_j δ_{shift_j}`) and `a, t ∈ ℝ`:

`V_a(t) = (2π t)^{w-1} ∑_k b_k(t) U_k(a)`, `b_k(t) = (4π² t)^k / (k! (k+w-1)!)`,
`U_k(a) = ∑_j coef_j (a - shift_j)^k` (`ShiftSource.coefU`),

since `K_α(t) = (2π t)^{w-1} ∑_k b_k(t) α^k`. Hence coefficientwise bounds `d U'_k ≤ U_k ≤ D U'_k` for two
sources of the same weight give `d V' ≤ V ≤ D V'` on `t ≥ 0` (`lower_of_coefU`, `upper_of_coefU`), the
"coefficientwise in `V(t)/t^{w-1}`, hence pointwise" comparison of Proposition PM-S0.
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

/-- `U_k(a) = ∑_j coef_j (a - shift_j)^k`. -/
noncomputable def coefU (a : ℝ) (k : ℕ) : ℝ := ∑ j, src.coef j * (a - src.shift j) ^ k

lemma coefU_series_eq (a t : ℝ) :
    (fun k => besselCoeff src.w t k * src.coefU a k) =
      fun k => ∑ j, src.coef j * kernelKTerm src.w (a - src.shift j) t k := by
  ext k
  unfold coefU
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kernelKTerm_eq]; ring

lemma summable_coefU_series (a t : ℝ) : Summable fun k => besselCoeff src.w t k * src.coefU a k := by
  rw [coefU_series_eq]
  exact summable_sum fun j _ => (summable_kernelKTerm _ _ _).mul_left _

/-- The Bessel series of the Cardy weight. -/
theorem cardyV_eq_tsum (a t : ℝ) :
    src.cardyV a t =
      (2 * π * t) ^ (src.w - 1) * ∑' k, besselCoeff src.w t k * src.coefU a k := by
  rw [coefU_series_eq, Summable.tsum_finsetSum (fun j _ => (summable_kernelKTerm _ _ _).mul_left _)]
  unfold cardyV kernelK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tsum_mul_left]; ring

/-- Coefficientwise lower comparison gives the pointwise one on `t ≥ 0`. -/
theorem lower_of_coefU {src' : ShiftSource} (hw : src'.w = src.w) {a t : ℝ} (ht : 0 ≤ t) {d : ℝ}
    (h : ∀ k, d * src'.coefU a k ≤ src.coefU a k) : d * src'.cardyV a t ≤ src.cardyV a t := by
  rw [cardyV_eq_tsum src', cardyV_eq_tsum src, hw]
  have hC : 0 ≤ (2 * π * t) ^ (src.w - 1) := by positivity
  have e : ∑' k, besselCoeff src.w t k * (d * src'.coefU a k) =
      d * ∑' k, besselCoeff src.w t k * src'.coefU a k := by
    rw [← tsum_mul_left]; exact tsum_congr fun k => by ring
  have hs : Summable fun k => besselCoeff src.w t k * (d * src'.coefU a k) := by
    have := (summable_coefU_series src' a t).mul_left d
    rw [hw] at this
    exact this.congr fun k => by ring
  have hle : ∑' k, besselCoeff src.w t k * (d * src'.coefU a k) ≤
      ∑' k, besselCoeff src.w t k * src.coefU a k :=
    hs.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (h k) (besselCoeff_nonneg _ ht k))
      (summable_coefU_series src a t)
  calc d * ((2 * π * t) ^ (src.w - 1) * ∑' k, besselCoeff src.w t k * src'.coefU a k)
      = (2 * π * t) ^ (src.w - 1) * (d * ∑' k, besselCoeff src.w t k * src'.coefU a k) := by ring
    _ ≤ _ := by rw [← e]; exact mul_le_mul_of_nonneg_left hle hC

/-- Coefficientwise upper comparison gives the pointwise one on `t ≥ 0`. -/
theorem upper_of_coefU {src' : ShiftSource} (hw : src'.w = src.w) {a t : ℝ} (ht : 0 ≤ t) {D : ℝ}
    (h : ∀ k, src.coefU a k ≤ D * src'.coefU a k) : src.cardyV a t ≤ D * src'.cardyV a t := by
  rw [cardyV_eq_tsum src', cardyV_eq_tsum src, hw]
  have hC : 0 ≤ (2 * π * t) ^ (src.w - 1) := by positivity
  have e : ∑' k, besselCoeff src.w t k * (D * src'.coefU a k) =
      D * ∑' k, besselCoeff src.w t k * src'.coefU a k := by
    rw [← tsum_mul_left]; exact tsum_congr fun k => by ring
  have hs : Summable fun k => besselCoeff src.w t k * (D * src'.coefU a k) := by
    have := (summable_coefU_series src' a t).mul_left D
    rw [hw] at this
    exact this.congr fun k => by ring
  have hle : ∑' k, besselCoeff src.w t k * src.coefU a k ≤
      ∑' k, besselCoeff src.w t k * (D * src'.coefU a k) :=
    (summable_coefU_series src a t).tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left (h k) (besselCoeff_nonneg _ ht k)) hs
  calc (2 * π * t) ^ (src.w - 1) * ∑' k, besselCoeff src.w t k * src.coefU a k
      ≤ (2 * π * t) ^ (src.w - 1) * ∑' k, besselCoeff src.w t k * (D * src'.coefU a k) :=
        mul_le_mul_of_nonneg_left hle hC
    _ = _ := by rw [e]; ring

lemma coefU_eq_mul_U (a : ℝ) (ha : 0 < a) (k : ℕ) :
    src.coefU a k = a ^ k * ∑ j, src.coef j * (1 - src.shift j / a) ^ k := by
  unfold coefU
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : a - src.shift j = a * (1 - src.shift j / a) := by field_simp
  rw [this, mul_pow]; ring

end ShiftSource

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ShiftSource.cardyV_eq_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShiftSource.cardyV_eq_tsum

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ShiftSource.lower_of_coefU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShiftSource.lower_of_coefU

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ShiftSource.upper_of_coefU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShiftSource.upper_of_coefU

end FormalResearch.ModularBootstrap.Mixtures
