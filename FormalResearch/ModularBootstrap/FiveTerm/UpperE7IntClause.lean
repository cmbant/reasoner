module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7IntMajorant
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Integrable
public import FormalResearch.Special.AiryCftWeights

/-!
# FIVE-U package E7, part 48: the integral clause from its envelopes (E7.9d)

* `wtip_env_real`: `E8` (i) read on the real axis in the `σ̂`-variable:
  `‖W(-κ s)‖ ≤ Cg (1 + |s|)^{-3/2}` with `Cg = C min(1, κ)^{-3/2}` (`airyEnv ≤ 1` on `ℝ`).
* `integral_clause_split`: if `|Ξ(x) - Ξ(ξ_*)| ≤ A (1 + |σ̂|)^{1/2} + B (1 + |σ̂|) + N(x)` on the window, with `N ≥ 0` the near-site
  term, then the integral of `E7Body` is at most
  `Cg A (1 + σm) log (1 + σm + σ̂ X) + 2 Cg B √(1 + σm) √(1 + σm + σ̂ X) + ∫ ‖W‖ N σ̂'`.
Class: proved (abstract assembly; the inputs `A`, `B`, `N` are the content of the remaining pointwise estimates).
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special

/-- `E8` (i) on the real axis in the chart variable. -/
lemma wtip_env_real {P : UpperParams} {c d C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : ℂ, ‖Wtip P c d u‖ ≤ C * (1 + ‖u‖) ^ (-(3 / 2) : ℝ) * airyEnv u) (s : ℝ) :
    ‖Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)‖ ≤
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
  calc ‖Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)‖
      ≤ C * (1 + kappaComb * |s|) ^ (-(3 / 2) : ℝ) * airyEnv ((-(kappaComb * s) : ℝ) : ℂ) := h1
    _ ≤ C * (1 + kappaComb * |s|) ^ (-(3 / 2) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left he (mul_nonneg hC hp0)
    _ ≤ C * (k0 ^ (-(3 / 2) : ℝ) * (1 + |s|) ^ (-(3 / 2) : ℝ)) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hrp hC
    _ = _ := by ring

/-- **The integral clause with a near-site term.** -/
theorem integral_clause_split {lo X : ℝ} (hlo : lo ≤ X) {σ σ' Wf Df Nf : ℝ → ℝ} {σm Cg A B : ℝ}
    (hσm : 0 ≤ σm) (hCg : 0 ≤ Cg) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hσ : ∀ x ∈ Icc lo X, HasDerivAt σ (σ' x) x) (hσ'c : ContinuousOn σ' (Icc lo X))
    (hσ'0 : ∀ x ∈ Icc lo X, 0 ≤ σ' x) (hlow : ∀ x ∈ Icc lo X, -σm ≤ σ x)
    (hWc : ContinuousOn Wf (Icc lo X))
    (hW0 : ∀ x ∈ Icc lo X, 0 ≤ Wf x) (hWb : ∀ x ∈ Icc lo X, Wf x ≤ Cg * (1 + |σ x|) ^ (-(3 / 2) : ℝ))
    (hDb : ∀ x ∈ Icc lo X, Df x ≤ (A * (1 + |σ x|) ^ (1 / 2 : ℝ) + B * (1 + |σ x|)) + Nf x)
    (hg : IntervalIntegrable (fun x => Wf x * Df x * σ' x) volume lo X)
    (hN : IntervalIntegrable (fun x => Wf x * Nf x * σ' x) volume lo X) :
    ∫ x in lo..X, Wf x * Df x * σ' x ≤
      (Cg * A * (1 + σm) * Real.log (1 + σm + σ X) + 2 * (Cg * B * √(1 + σm)) * √(1 + σm + σ X)) +
        ∫ x in lo..X, Wf x * Nf x * σ' x := by
  set Phi : ℝ → ℝ := fun x => A * (1 + |σ x|) ^ (1 / 2 : ℝ) + B * (1 + |σ x|) with hPhi
  have hσc : ContinuousOn σ (Icc lo X) := fun x hx => (hσ x hx).continuousAt.continuousWithinAt
  have hPc : ContinuousOn Phi (Icc lo X) := by
    have h1 : ContinuousOn (fun x => 1 + |σ x|) (Icc lo X) := continuousOn_const.add hσc.abs
    refine (continuousOn_const.mul (h1.rpow_const fun x _ => Or.inr (by norm_num))).add
      (continuousOn_const.mul h1)
  have hgP : IntervalIntegrable (fun x => Wf x * Phi x * σ' x) volume lo X :=
    (((hWc.mul hPc).mul hσ'c)).intervalIntegrable_of_Icc hlo
  have hmain := integral_clause_abstract hlo (σ := σ) (σ' := σ') (Wf := Wf) (Df := Phi) (σm := σm) (Cg := Cg) (A := A)
    (B := B) hσm hCg hA hB hσ hσ'c hσ'0 hlow hW0 hWb
    (fun x hx => by
      have h1 : 0 ≤ Phi x := by
        have h2 : 0 ≤ (1 + |σ x|) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
        simp only [hPhi]; positivity
      exact h1)
    (fun x hx => le_rfl) hgP
  have hle : ∫ x in lo..X, Wf x * Df x * σ' x ≤
      ∫ x in lo..X, (Wf x * Phi x * σ' x + Wf x * Nf x * σ' x) := by
    refine intervalIntegral.integral_mono_on hlo hg (hgP.add hN) fun x hx => ?_
    have h1 := hDb x hx
    have h2 : Df x ≤ Phi x + Nf x := h1
    have h3 : 0 ≤ Wf x * σ' x := mul_nonneg (hW0 x hx) (hσ'0 x hx)
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  rw [intervalIntegral.integral_add hgP hN] at hle
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.integral_clause_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_clause_split

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.wtip_env_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_env_real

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
