/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatProfileSqrt
public import FormalResearch.SignUncertainty.FctHhatQuad

/-!
# The even `c`-independent factor `cosh⁻²(πz/2) √(z/((6/π²) m'(z)))` of `A` on a complex disc (`fct:ce-band`)

`hhatEvenExt z = (cosh(πz/2)²)⁻¹ · F(z)^{1/2}` with `F(z) = 1/((6/π²)(π/2)² compEllD(πz/2))` (principal square root), the holomorphic extension of
`τ ↦ sechSq τ * hhatSqrtProfile τ` ("the last square root has its positive value at zero and a holomorphic extension on a fixed small disc").
`hhatEvenExt_data`: there are `r ∈ (0, 1/8]`, `M ≥ 0` with `hhatEvenExt` holomorphic near `closedBall 0 r`, equal to the real profile on `|τ| ≤ r`, and
`‖hhatEvenExt z - 1‖ ≤ M‖z‖²` on `closedBall 0 r` (evenness gives `f'(0) = 0`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctCompD FormalResearch.CohnElkies

/-- `compEllD` is real on the real points of `ball 0 (1/2)`. -/
lemma compEllD_ofReal_real {x : ℝ} (hx : |x| < 1 / 2) : (compEllD (x : ℂ)).im = 0 := by
  have hpos : ∀ y : ℝ, 0 < y → y < 1 / 2 → (compEllD (y : ℂ)).im = 0 := by
    intro y hy0 hy1
    rw [compEllD_eq_div (Complex.ofReal_ne_zero.mpr hy0.ne'), deriv_ellC_ofReal hy0 hy1, ← Complex.ofReal_div]
    simp
  rcases lt_trichotomy x 0 with h | h | h
  · have hmem : ((-x : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 2) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact hx
    have := compEllD_even hmem
    rw [Complex.ofReal_neg, neg_neg] at this
    rw [this, ← Complex.ofReal_neg]
    exact hpos (-x) (by linarith) (by have := abs_lt.mp hx; linarith)
  · subst h
    have hc : ContinuousAt compEllD (0 : ℂ) :=
      (differentiableOn_compEllD.continuousOn).continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
    have h1 : Tendsto (fun y : ℝ => (compEllD (y : ℂ)).im) (𝓝[>] (0 : ℝ)) (𝓝 ((compEllD ((0 : ℝ) : ℂ)).im)) :=
      (Complex.continuous_im.continuousAt.tendsto.comp
        (hc.tendsto.comp (by simpa using Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))))).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun y : ℝ => (compEllD (y : ℂ)).im) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy using (hpos y hy.1 hy.2).symm
    exact tendsto_nhds_unique h1 h2
  · exact hpos x h (by have := abs_lt.mp hx; linarith)

/-- The holomorphic square-root profile `F(z)^{1/2}`. -/
noncomputable def hhatFz (z : ℂ) : ℂ := 1 / (((6 / π ^ 2 * (π / 2) ^ 2 : ℝ) : ℂ) * compEllD (π * z / 2))

/-- `(cosh(πz/2)²)⁻¹ · F(z)^{1/2}`. -/
noncomputable def hhatEvenExt (z : ℂ) : ℂ :=
  (Complex.cosh (π * z / 2) ^ 2)⁻¹ * (hhatFz z) ^ (1 / 2 : ℂ)

lemma hhatEvenExt_real {τ : ℝ} (hτ : |τ| < 1 / 4) :
    hhatEvenExt (τ : ℂ) = (((Real.cosh (π * τ / 2) ^ 2)⁻¹ * hhatSqrtProfile τ : ℝ) : ℂ) := by
  have hball : |π * τ / 2| < 1 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, show |(2 : ℝ)| = 2 by norm_num]
    nlinarith [Real.pi_lt_four, abs_nonneg τ]
  have him := compEllD_ofReal_real hball
  have hre : compEllD (((π * τ / 2 : ℝ)) : ℂ) = (((compEllD (((π * τ / 2 : ℝ)) : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using him)
  have hmD : 0 < mD τ := mD_pos_of_mem hτ
  have hF : hhatFz (τ : ℂ) = ((1 / (6 / π ^ 2 * mD τ) : ℝ) : ℂ) := by
    unfold hhatFz
    have : (π * (τ : ℂ) / 2) = ((π * τ / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, hre]
    unfold mD
    push_cast
    ring
  have hFpos : 0 ≤ 1 / (6 / π ^ 2 * mD τ) := by positivity
  unfold hhatEvenExt
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hF, hhalf, ← Complex.ofReal_cpow hFpos, hhatSqrtProfile_eq_mD hτ]
  have hc : Complex.cosh (π * (τ : ℂ) / 2) = ((Real.cosh (π * τ / 2) : ℝ) : ℂ) := by
    rw [show (π : ℂ) * τ / 2 = ((π * τ / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cosh]
  rw [hc]
  push_cast
  rw [Real.sqrt_eq_rpow]

lemma compEllD_zero_val : compEllD 0 = (2 / 3 : ℂ) := by
  have him := compEllD_ofReal_real (x := 0) (by norm_num)
  have hre : compEllD ((0 : ℝ) : ℂ) = (((compEllD ((0 : ℝ) : ℂ)).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him)
  have hm := mD_zero
  unfold mD at hm
  simp only [mul_zero, zero_div, Complex.ofReal_zero] at hm
  have h2 : (compEllD 0).re = 2 / 3 := by
    have hpi : (π / 2) ^ 2 ≠ 0 := by positivity
    have : (π / 2) ^ 2 * (compEllD 0).re = (π / 2) ^ 2 * (2 / 3) := by rw [hm]; ring
    exact mul_left_cancel₀ hpi this
  simp only [Complex.ofReal_zero] at hre
  rw [hre, h2]; push_cast; ring

lemma cosh_ne_zero_of_small {w : ℂ} (hw : ‖w‖ < π / 2) : Complex.cosh w ≠ 0 := by
  intro h
  rw [← Complex.cos_mul_I, Complex.cos_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have h1 : ‖w * Complex.I‖ = ‖w‖ := by simp
  have h2 : ‖((2 * (k : ℂ) + 1) * π / 2)‖ = |2 * (k : ℝ) + 1| * π / 2 := by
    have : ((2 * (k : ℂ) + 1) * π / 2) = (((2 * (k : ℝ) + 1) * π / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos Real.pi_pos]; norm_num
  have h3 : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
    have : (2 * k + 1 : ℤ) ≠ 0 := by omega
    have h4 : (1 : ℤ) ≤ |2 * k + 1| := Int.one_le_abs this
    have h5 : ((1 : ℤ) : ℝ) ≤ ((|2 * k + 1| : ℤ) : ℝ) := by exact_mod_cast h4
    simpa using h5
  have : ‖w‖ = |2 * (k : ℝ) + 1| * π / 2 := by rw [← h1, hk, h2]
  nlinarith [Real.pi_pos]

/-- The data of the holomorphic extension `hhatEvenExt` of the even factor of `A`. -/
theorem hhatEvenExt_data :
    ∃ r M : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧ 0 ≤ M ∧ (∃ r' : ℝ, r < r' ∧ DifferentiableOn ℂ hhatEvenExt (ball (0 : ℂ) r')) ∧
      (∀ τ : ℝ, |τ| ≤ r → hhatEvenExt (τ : ℂ) = (((sechSq τ * hhatSqrtProfile τ : ℝ)) : ℂ)) ∧
      ∀ z ∈ closedBall (0 : ℂ) r, ‖hhatEvenExt z - 1‖ ≤ M * ‖z‖ ^ 2 := by
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have hmemball : ∀ z : ℂ, ‖z‖ < 1 / 4 → π * z / 2 ∈ Metric.ball (0 : ℂ) (1 / 2) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]
    nlinarith [Real.pi_lt_four, norm_nonneg z]
  set G : ℂ → ℂ := fun z => ((6 / π ^ 2 * (π / 2) ^ 2 : ℝ) : ℂ) * compEllD (π * z / 2) with hG
  have hGd : DifferentiableOn ℂ G (ball (0 : ℂ) (1 / 4)) := by
    refine (differentiableOn_const _).mul ?_
    refine differentiableOn_compEllD.comp ?_ (fun z hz => hmemball z (by simpa using hz))
    exact ((differentiableOn_const _).mul differentiableOn_id).div_const 2
  have hG0 : G 0 = 1 := by
    simp only [hG, mul_zero, zero_div, compEllD_zero_val]
    have : (6 / π ^ 2 * (π / 2) ^ 2 : ℝ) = 3 / 2 := by field_simp; ring
    rw [this]; push_cast; norm_num
  have hGc : ContinuousAt G 0 := hGd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.mp hGc (1 / 2) (by norm_num)
  set δ' : ℝ := min δ (1 / 4) with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ (by norm_num)
  have hGre : ∀ z : ℂ, ‖z‖ < δ' → 1 / 2 < (G z).re := by
    intro z hz
    have h1 := hδG (show dist z 0 < δ by simpa using lt_of_lt_of_le hz (min_le_left _ _))
    rw [dist_eq_norm, hG0] at h1
    have h2 := Complex.abs_re_le_norm (G z - 1)
    rw [Complex.sub_re, Complex.one_re] at h2
    have := (abs_le.mp (h2.trans h1.le)).1
    have h3 : |(G z).re - 1| < 1 / 2 := lt_of_le_of_lt h2 h1
    have := (abs_lt.mp h3).1
    linarith
  have hGne : ∀ z : ℂ, ‖z‖ < δ' → G z ≠ 0 := fun z hz h0 => by
    have := hGre z hz; rw [h0] at this; simp at this; linarith
  have hFre : ∀ z : ℂ, ‖z‖ < δ' → 0 < (hhatFz z).re := by
    intro z hz
    have hz' : hhatFz z = (G z)⁻¹ := by unfold hhatFz; rw [one_div]
    rw [hz', Complex.inv_re]
    exact div_pos (by linarith [hGre z hz]) (Complex.normSq_pos.mpr (hGne z hz))
  have hcoshne : ∀ z : ℂ, ‖z‖ < δ' → Complex.cosh (π * z / 2) ≠ 0 := by
    intro z hz
    apply cosh_ne_zero_of_small
    have := hmemball z (lt_of_lt_of_le hz (min_le_right _ _))
    rw [mem_ball_zero_iff] at this
    linarith [Real.pi_gt_three]
  have hd : DifferentiableOn ℂ hhatEvenExt (ball (0 : ℂ) δ') := by
    intro z hz
    have hz' : ‖z‖ < δ' := by simpa using hz
    have hzG : DifferentiableAt ℂ G z :=
      (hGd z (by rw [mem_ball_zero_iff]; exact lt_of_lt_of_le hz' (min_le_right _ _))).differentiableAt
        (Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; exact lt_of_lt_of_le hz' (min_le_right _ _)))
    have hF : DifferentiableAt ℂ hhatFz z := by
      have : hhatFz = fun w => 1 / G w := by funext w; rfl
      rw [this]
      exact (differentiableAt_const _).div hzG (hGne z hz')
    have hsl : hhatFz z ∈ Complex.slitPlane := Or.inl (hFre z hz')
    have hcos : DifferentiableAt ℂ (fun w : ℂ => (Complex.cosh (π * w / 2) ^ 2)⁻¹) z := by
      have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.cosh (π * w / 2)) z :=
        (Complex.differentiable_cosh _).comp z (((differentiableAt_const _).mul differentiableAt_id).div_const 2)
      exact (h1.pow 2).inv (pow_ne_zero 2 (hcoshne z hz'))
    exact (hcos.mul (hF.cpow (differentiableAt_const _) hsl)).differentiableWithinAt
  have hev : ∀ z ∈ ball (0 : ℂ) δ', -z ∈ ball (0 : ℂ) δ' ∧ hhatEvenExt (-z) = hhatEvenExt z := by
    intro z hz
    refine ⟨by rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.mp hz, ?_⟩
    have hz' : ‖z‖ < 1 / 4 := lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (min_le_right _ _)
    unfold hhatEvenExt hhatFz
    have e1 : π * -z / 2 = -(π * z / 2) := by ring
    rw [e1, compEllD_even (hmemball z hz'), Complex.cosh_neg]
  have hd0 : deriv hhatEvenExt 0 = 0 :=
    deriv_eq_zero_of_even Metric.isOpen_ball (Metric.mem_ball_self hδ'pos) hd hev
  set r : ℝ := min (δ' / 2) (1 / 8) with hr
  have hrpos : 0 < r := lt_min (by linarith) (by norm_num)
  have hrδ : r < δ' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) δ' := closedBall_subset_ball hrδ
  have hcont2 : ContinuousOn (deriv (deriv hhatEvenExt)) (closedBall (0 : ℂ) r) := by
    have h2 : DifferentiableOn ℂ (deriv (deriv hhatEvenExt)) (ball (0 : ℂ) δ') :=
      (hd.deriv Metric.isOpen_ball).deriv Metric.isOpen_ball
    exact h2.continuousOn.mono hsub
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hcont2
  have hq := quad_of_second_bound Metric.isOpen_ball (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hrpos.le) hsub hd hd0 (M := max M0 0) (fun z hz => (hM0 z hz).trans (le_max_left _ _))
  have hF0 : hhatEvenExt 0 = 1 := by
    unfold hhatEvenExt hhatFz
    have : G 0 = 1 := hG0
    simp only [hG, mul_zero, zero_div] at this
    simp only [mul_zero, zero_div, Complex.cosh_zero]
    rw [this]; simp
  refine ⟨r, max M0 0, hrpos, (min_le_right _ _), le_max_right _ _, ⟨δ', hrδ, hd⟩, fun τ hτ => ?_, fun z hz => ?_⟩
  · have := hhatEvenExt_real (τ := τ) (by have : |τ| ≤ 1 / 8 := hτ.trans (min_le_right _ _); linarith)
    rw [this]; rfl
  · have := hq z hz
    rwa [hF0, sub_zero] at this

/-- info: 'FormalResearch.SignUncertainty.hhatEvenExt_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatEvenExt_data

end FormalResearch.SignUncertainty
