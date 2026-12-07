module

public import FormalResearch.ModularBootstrap.Mixtures.JetsRegSmooth
public import FormalResearch.ModularBootstrap.Mixtures.JetsRegDetuningBridge

/-!
# `ctu:common-functional` (3), the regularisation clause, as one statement

`constant_term_universality.tex`, Lemma ctu.2a (3): for `ε ∈ (0, 1/2)`, `F_ε = m_ε F_*` with `F_* = (1+z²)/G`,
`G = G_outer^{(w,A)}` (`GoutWA w A`):

* `F_ε ∈ H_adm(Ω)`, `F_ε'(0) = -g₁ - ε/2`, `0 ≤ 𝒥_{w,A}[F_ε] - α_tip g₁ ≤ 25 α_C ε²` (`comb_regularisation_WA`);
* `F_ε` agrees near `z = 1` with a holomorphic zero-free function (`fEps_smooth_at_one`);
* the detuning is `|F_ε(iy) + K F_ε(e^{-iψ})| = D_ε(y) |F_ε(iy)|` (`detuning_fEps`) with
  `1 < D_ε ≤ 1 + √2 < cosh(π/2)`, `D_ε - 1 ≤ R_ε ≤ 12 (D_ε - 1)` and
  `(1/2) y^{5/2}(ε+y)^{-1/2} ≤ R_ε ≤ 8 y^{5/2}(ε+y)^{-1/2}` uniformly in `y ∈ (0,1)`, `ε`, `(w,A)`
  (the paper's `max{1, ·}` in `D_ε` is redundant since the ratio exceeds `1`).

Clause (1)'s class statement (the admissible `H = G F` form one class for all `(w, A)`) is not part of this file: it needs the
paper's two-sided `|1+z²|^{-1}(log)^{w-1/2}` bounds of `G` at `±i`.  Class: proved.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real
open FormalResearch.ModularBootstrap.FiveTerm

namespace FormalResearch.ModularBootstrap.Mixtures

/-- `1 + √2 < cosh(π/2)`. -/
lemma one_add_sqrt_two_lt_cosh : 1 + √2 < Real.cosh (π / 2) := by
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  set x : ℝ := π / 2 with hx
  have hx1 : (1.57 : ℝ) ≤ x := by rw [hx]; linarith
  have hS := Real.sum_le_exp_of_nonneg (show 0 ≤ x by linarith) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hS
  norm_num at hS
  have hs : (4.7 : ℝ) ≤ Real.exp x := by
    refine le_trans ?_ hS
    nlinarith only [hx1, mul_nonneg (by linarith : (0 : ℝ) ≤ x) (by linarith : (0 : ℝ) ≤ x),
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.57) hx1 2, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.57) hx1 3,
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.57) hx1 4]
  rw [Real.cosh_eq, Real.exp_neg]
  have hsq : √2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set s := Real.exp x
  have hinv : s⁻¹ ≥ 0 := by positivity
  have h1 : 4.7 + (4.7 : ℝ)⁻¹ ≤ s + s⁻¹ := by
    have hs0 : 0 < s := by linarith
    have : (s - 4.7) * (1 - (s * 4.7)⁻¹) ≥ 0 := by
      apply mul_nonneg (by linarith)
      rw [sub_nonneg, inv_le_one_iff₀]; right; nlinarith
    have e : (s - 4.7) * (1 - (s * 4.7)⁻¹) = s + s⁻¹ - (4.7 + (4.7 : ℝ)⁻¹) := by
      field_simp; ring
    linarith
  have h2 : (4.7 : ℝ)⁻¹ > 0.212 := by norm_num
  linarith

/-- **`ctu:common-functional` (3)**, for `w ≥ 1`, `JetAmplitude A`, `ε ∈ (0, 1/2)`, `F_ε = m_ε F_*`. -/
theorem ctu_common_regularisation (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (HAdm (fun z => mEps ε z * fStar (GoutWA w A) z) (-g1OutWA w hw hA - ε / 2) ∧
      alphaTip * g1OutWA w hw hA ≤
        combJ (WslitWA w A) (KedgeW w) (fun z => mEps ε z * fStar (GoutWA w A) z) ∧
      combJ (WslitWA w A) (KedgeW w) (fun z => mEps ε z * fStar (GoutWA w A) z) ≤
        alphaTip * g1OutWA w hw hA + 25 * alphaC * ε ^ 2) ∧
    (∃ (Fe : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ Fe (ball (1 : ℂ) ρ) ∧
      (∀ z ∈ ball (1 : ℂ) ρ, Fe z ≠ 0) ∧
      ∀ z ∈ closure halfDisc \ singPts, ‖z - 1‖ < ρ → mEps ε z * fStar (GoutWA w A) z = Fe z) ∧
    ∀ y : ℝ, y ∈ Ioo (0 : ℝ) 1 →
      ‖mEps ε (Complex.I * (y : ℂ)) * fStar (GoutWA w A) (Complex.I * (y : ℂ)) +
          KedgeW w y * (mEps ε (starRingEnd ℂ (wPt y)) * fStar (GoutWA w A) (starRingEnd ℂ (wPt y)))‖ =
        detEps ε y * ‖mEps ε (Complex.I * (y : ℂ)) * fStar (GoutWA w A) (Complex.I * (y : ℂ))‖ ∧
      1 < detEps ε y ∧ detEps ε y ≤ 1 + √2 ∧ 1 + √2 < Real.cosh (π / 2) ∧
      detEps ε y ≤ 1 + rEps ε y ∧ rEps ε y / 12 ≤ detEps ε y - 1 ∧
      (1 / 2 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)) ≤ rEps ε y ∧
        rEps ε y ≤ 8 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ))) ∧
      (1 / 24 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ)) ≤ detEps ε y - 1 ∧
        detEps ε y - 1 ≤ 8 * (y ^ (5 / 2 : ℝ) * (ε + y) ^ (-1 / 2 : ℝ))) := by
  refine ⟨comb_regularisation_WA w hw hA hε0 (by linarith), fEps_smooth_at_one w hA hε0 (by linarith),
    fun y hy => ?_⟩
  obtain ⟨d1, d2, d3, -⟩ := detEps_bounds hy.1 hy.2 hε0 hε1
  obtain ⟨-, d2', d3', d4'⟩ := detEps_sub_one_bounds hy.1 hy.2 hε0 hε1
  exact ⟨detuning_fEps (goutWA_outerDatum_g1OutWA w hw hA) hy, d1, d2', one_add_sqrt_two_lt_cosh, d2, d3,
    rEps_bounds hy.1 hy.2 hε0 hε1, d3', d4'⟩

end FormalResearch.ModularBootstrap.Mixtures

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ctu_common_regularisation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.ctu_common_regularisation
