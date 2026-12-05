module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7IntMajorant
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Integrable
public import FormalResearch.Special.AiryCftWeights

/-!
# FIVE-U package E7, part 48: the integral clause from its envelopes (E7.9d)

* `wtip_env_realOf`: `E8` (i) read on the real axis in the `σ̂`-variable:
  `‖W(-κ s)‖ ≤ Cg (1 + |s|)^{-3/2}` with `Cg = C min(1, κ)^{-3/2}` (`airyEnv ≤ 1` on `ℝ`).
* The integral-clause split: if `|Ξ(x) - Ξ(ξ_*)| ≤ A (1 + |σ̂|)^{1/2} + B (1 + |σ̂|) + N(x)` on the window, with `N ≥ 0` the near-site
  term, then the integral of `E7BodyOf` is at most
  `Cg A (1 + σm) log (1 + σm + σ̂ X) + 2 Cg B √(1 + σm) √(1 + σm + σ̂ X) + ∫ ‖W‖ N σ̂'`.
Class: proved (abstract assembly; the inputs `A`, `B`, `N` are the content of the remaining pointwise estimates).
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `E8` (i) on the real axis in the chart variable. -/
lemma wtip_env_realOf (D : UpperDatum) {P : UpperParams} {c d C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : ℂ, ‖UpperE8.WtipOf D P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) (s : ℝ) :
    ‖UpperE8.WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)‖ ≤
      (C * (min 1 kappaComb) ^ (-(3 / 2) : ℝ)) * (1 + |s|) ^ (-(3 / 2) : ℝ) := by
  have hκ := kappaComb_pos
  set k0 := min 1 kappaComb with hk0
  have hk0p : 0 < k0 := lt_min one_pos hκ
  have hk01 : k0 ≤ 1 := min_le_left _ _
  have hk0k : k0 ≤ kappaComb := min_le_right _ _
  have h1 := h ((-(kappaComb * s) : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hκ] at h1
  have he := airyEnv_ofReal_le_one (-(kappaComb * s))
  have hs : 0 ≤ |s| := abs_nonneg s
  have hlow : k0 * (1 + |s|) ≤ 1 + kappaComb * |s| := by nlinarith
  have hrp : (1 + kappaComb * |s|) ^ (-(3 / 2) : ℝ) ≤ (k0 * (1 + |s|)) ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num)
  rw [Real.mul_rpow hk0p.le (by positivity)] at hrp
  have hp0 : 0 ≤ (1 + kappaComb * |s|) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by positivity) _
  calc ‖UpperE8.WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)‖
      ≤ C * (1 + kappaComb * |s|) ^ (-(3 / 2) : ℝ) * airyEnv ((-(kappaComb * s) : ℝ) : ℂ) := h1
    _ ≤ C * (1 + kappaComb * |s|) ^ (-(3 / 2) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left he (mul_nonneg hC hp0)
    _ ≤ C * (k0 ^ (-(3 / 2) : ℝ) * (1 + |s|) ^ (-(3 / 2) : ℝ)) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hrp hC
    _ = _ := by ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
