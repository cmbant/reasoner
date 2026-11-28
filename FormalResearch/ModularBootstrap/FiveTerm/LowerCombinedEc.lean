module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerRoscOrth

/-!
# Complex Airy Exponent `lowerEc` and General-Radius `calD_up` Orthogonality (`LowerCombinedEc`)

Provides the holomorphic upper-half-disc continuation needed for the Virasoro slit-phase cancellation:

* `airyUpSqrt` and `lowerEc`: smooth/holomorphic continuation of
  `(4/3) φ_c(u)^{3/2} + 2 φ_c(u)^{1/2} (u - φ_c(u))` on `closedHalfDisc R` / `openHalfDisc R`;
* `exp_lowerEc_sub_airyUpE_circle_bound`: uniform `O(R^{-1/2} c^{-2/3} ‖airyUpE‖)` difference bound
  on the semicircle `|u| = R`, `0 ≤ Im u`;
* `virasoro_D_orth_of_holo`: general-radius `calD_up` orthogonality for any real-symmetric holomorphic `F`
  (`O(R^{-3/2} ∫_0^π R ‖F‖ / airyEnv)`), covering both `R` and the CFU radius `R₂`.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology intervalIntegral
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.HalfDiscCauchy
open FormalResearch.SignUncertainty
open FormalResearch.SignUncertainty.FineOrderSigned

noncomputable section

/-! ### 1. Complex half-power `airyUpSqrt` and upper-half-plane phase `lowerEc` -/

/-- Upper-half-plane square root matching `airyUpE w = cexp ((4/3) w airyUpSqrt w)` cleanly at `0`. -/
def airyUpSqrt (w : ℂ) : ℂ :=
  if w = 0 then 0 else Complex.exp ((1 / 2 : ℂ) * airyUpL w)

lemma norm_airyUpSqrt (w : ℂ) : ‖airyUpSqrt w‖ = √‖w‖ := by
  unfold airyUpSqrt
  split_ifs with hw
  · simp [hw]
  · rw [Complex.norm_exp]
    have hre : ((1 / 2 : ℂ) * airyUpL w).re = (1 / 2 : ℝ) * Real.log ‖w‖ := by
      unfold airyUpL
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, neg_mul]
      have hlog : (Complex.log (-(I * w))).re = Real.log ‖w‖ := by
        rw [Complex.log_re, norm_neg, norm_mul, Complex.norm_I, one_mul]
      norm_num [hlog]
    rw [hre, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (norm_pos_iff.mpr hw), mul_comm]

lemma airyUpE_eq_exp_airyUpSqrt (w : ℂ) :
    airyUpE w = Complex.exp ((4 / 3 : ℂ) * w * airyUpSqrt w) := by
  unfold airyUpE airyUpSqrt
  split_ifs with hw
  · simp [hw]
  · simp only [mul_assoc]

private lemma neg_I_mul_mem_slitPlane {w : ℂ} (hw : 0 ≤ w.im) (hw0 : w ≠ 0) :
    -I * w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hre : (-I * w).re = w.im := by simp
  have him : (-I * w).im = -w.re := by simp
  rcases eq_or_lt_of_le hw with hw_eq | hw_gt
  · right
    intro h0
    apply hw0
    rw [him] at h0
    have hwre : w.re = 0 := by linarith only [h0]
    exact Complex.ext hwre hw_eq.symm
  · left; exact hre ▸ hw_gt

lemma hasDerivAt_airyUpSqrt {w : ℂ} (hw : 0 ≤ w.im) (hw0 : w ≠ 0) :
    HasDerivAt airyUpSqrt ((1 / 2 : ℂ) * w⁻¹ * airyUpSqrt w) w := by
  have hslit : -I * w ∈ Complex.slitPlane := neg_I_mul_mem_slitPlane hw hw0
  have hlog : HasDerivAt (fun z : ℂ => Complex.log (-I * z)) w⁻¹ w := by
    have hm : HasDerivAt (fun z : ℂ => -I * z) (-I * 1) w :=
      (hasDerivAt_id w).const_mul (-I)
    refine ((Complex.hasDerivAt_log hslit).comp w hm).congr_deriv ?_
    have hi : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    field_simp [hi, hw0]
  have hL : HasDerivAt airyUpL w⁻¹ w := by
    unfold airyUpL
    exact (hlog.add (hasDerivAt_const w (((π / 2 : ℝ) : ℂ) * I))).congr_deriv (add_zero _)
  have hexp : HasDerivAt (fun z : ℂ => Complex.exp ((1 / 2 : ℂ) * airyUpL z))
      (Complex.exp ((1 / 2 : ℂ) * airyUpL w) * ((1 / 2 : ℂ) * w⁻¹)) w :=
    (hL.const_mul (1 / 2 : ℂ)).cexp
  have heq : (fun z : ℂ => Complex.exp ((1 / 2 : ℂ) * airyUpL z)) =ᶠ[𝓝 w] airyUpSqrt := by
    filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
    unfold airyUpSqrt
    split_ifs with h0
    · exact (hz h0).elim
    · rfl
  refine (hexp.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have hw_if : airyUpSqrt w = Complex.exp ((1 / 2 : ℂ) * airyUpL w) := by
    unfold airyUpSqrt; split_ifs with h0; exacts [(hw0 h0).elim, rfl]
  rw [hw_if]; ring

lemma continuousAt_airyUpSqrt {w : ℂ} (hw : 0 ≤ w.im) : ContinuousAt airyUpSqrt w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [ContinuousAt, show airyUpSqrt 0 = 0 by unfold airyUpSqrt; simp,
      tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun z : ℂ => ‖airyUpSqrt z‖) = fun z : ℂ => √‖z‖ := funext norm_airyUpSqrt
    rw [hnorm]
    have hcont : Continuous (fun z : ℂ => √‖z‖) := Real.continuous_sqrt.comp continuous_norm
    simpa using hcont.tendsto 0
  · exact (hasDerivAt_airyUpSqrt hw hw0).continuousAt

lemma continuousOn_airyUpSqrt_half : ContinuousOn airyUpSqrt {w : ℂ | 0 ≤ w.im} :=
  fun _ hw => (continuousAt_airyUpSqrt hw).continuousWithinAt

lemma airyUpSqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    airyUpSqrt (x : ℂ) = ((√x : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [airyUpSqrt]
  · have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hpow := airyUp_pow_eq (u := (x : ℂ)) (by simp) hx0
    have hsq : (x : ℂ) * Complex.exp ((1 / 2 : ℂ) * airyUpL (x : ℂ)) =
        (((x ^ (3 / 2 : ℝ) : ℝ)) : ℂ) := by
      rw [hpow, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hx]
    have hsqrt : (x : ℂ) * ((√x : ℝ) : ℂ) = (((x ^ (3 / 2 : ℝ) : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.sqrt_eq_rpow]
      congr 1
      calc x * x ^ (1 / 2 : ℝ) = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := by simp
        _ = x ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hx_pos 1 (1 / 2)).symm
        _ = x ^ (3 / 2 : ℝ) := by norm_num
    have hmul : (x : ℂ) * airyUpSqrt (x : ℂ) = (x : ℂ) * ((√x : ℝ) : ℂ) := by
      unfold airyUpSqrt
      split_ifs with h0
      · exact (hx0 h0).elim
      · rw [hsq, hsqrt]
    exact mul_left_cancel₀ hx0 hmul

lemma airyUpSqrt_ofReal_neg {v : ℝ} (hv : 0 < v) :
    airyUpSqrt ((-v : ℝ) : ℂ) = ((√v : ℝ) : ℂ) * I := by
  have hv0 : ((-v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith only [hv])
  have heq : -I * ((-v : ℝ) : ℂ) = ((v : ℝ) : ℂ) * I := by push_cast; ring
  have hlog : Complex.log (-I * ((-v : ℝ) : ℂ)) =
      (Real.log v : ℂ) + ((π / 2 : ℝ) : ℂ) * I := by
    rw [heq]
    have hexp : ((v : ℝ) : ℂ) * I = Complex.exp ((Real.log v : ℂ) + ((π / 2 : ℝ) : ℂ) * I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hv, Complex.exp_mul_I]
      simp
    have him1 : -π < ((Real.log v : ℂ) + ((π / 2 : ℝ) : ℂ) * I).im := by
      simp
      linarith only [Real.pi_pos]
    have him2 : ((Real.log v : ℂ) + ((π / 2 : ℝ) : ℂ) * I).im ≤ π := by
      simp
      linarith only [Real.pi_pos]
    rw [hexp, Complex.log_exp him1 him2]
  unfold airyUpSqrt airyUpL
  split_ifs with h0
  · exact (hv0 h0).elim
  · rw [hlog]
    have harg : (1 / 2 : ℂ) * ((Real.log v : ℂ) + ((π / 2 : ℝ) : ℂ) * I + ((π / 2 : ℝ) : ℂ) * I) =
        ((1 / 2 * Real.log v : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
    rw [show (1 / 2 * Real.log v : ℝ) = Real.log v * (1 / 2) by ring,
      ← Real.rpow_def_of_pos hv, ← Real.sqrt_eq_rpow]
    simp

/-! ### 2. `lowerEc` holomorphicity, continuity, and semicircle difference bound -/

/-- Exact slit-phase exponent `(4/3) φ_c(u) airyUpSqrt(φ_c(u)) + 2 airyUpSqrt(φ_c(u)) (u - φ_c(u))`. -/
def lowerEc (phi : ℝ → ℂ → ℂ) (c : ℝ) (u : ℂ) : ℂ :=
  (4 / 3 : ℂ) * phi c u * airyUpSqrt (phi c u) +
    2 * airyUpSqrt (phi c u) * (u - phi c u)

lemma phi_im_ge_half_im {phi : ℝ → ℂ → ℂ} {c R ρ : ℝ}
    (_hR : 0 ≤ R) (hRρ : R < ρ)
    (hφ_diff : DifferentiableOn ℂ (phi c) (ball 0 ρ))
    (hφ_real : ∀ x : ℝ, |x| ≤ R → (phi c (x : ℂ)).im = 0)
    (hφ_der : ∀ z ∈ closedBall (0 : ℂ) R, ‖deriv (phi c) z - 1‖ ≤ 1 / 2) :
    ∀ u ∈ closedHalfDisc R, (1 / 2 : ℝ) * u.im ≤ (phi c u).im := by
  intro u hu
  have hu_le : ‖u‖ ≤ R := hu.1
  have hu_im : 0 ≤ u.im := hu.2
  have hure_le : |u.re| ≤ R := (Complex.abs_re_le_norm u).trans hu_le
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) u.im,
      ((u.re : ℂ) + (t : ℂ) * I) ∈ closedBall (0 : ℂ) R := fun t ht => by
    rw [mem_closedBall_zero_iff]
    have hnorm : ‖(u.re : ℂ) + (t : ℂ) * I‖ = √(u.re ^ 2 + t ^ 2) := by
      simpa using Complex.norm_add_mul_I u.re t
    have hnorm_u : ‖u‖ = √(u.re ^ 2 + u.im ^ 2) := by
      calc ‖u‖ = ‖(u.re : ℂ) + (u.im : ℂ) * I‖ := by congr 1; exact (Complex.re_add_im u).symm
        _ = √(u.re ^ 2 + u.im ^ 2) := Complex.norm_add_mul_I u.re u.im
    rw [hnorm]
    calc √(u.re ^ 2 + t ^ 2) ≤ √(u.re ^ 2 + u.im ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          have ht2 : t ^ 2 ≤ u.im ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
          linarith only [ht2]
      _ = ‖u‖ := hnorm_u.symm
      _ ≤ R := hu_le
  let g : ℝ → ℝ := fun t => (phi c ((u.re : ℂ) + (t : ℂ) * I)).im
  let g' : ℝ → ℝ := fun t => (deriv (phi c) ((u.re : ℂ) + (t : ℂ) * I)).re
  have hhd : ∀ t ∈ uIcc (0 : ℝ) u.im, HasDerivAt g (g' t) t := fun t ht => by
    rw [uIcc_of_le hu_im] at ht
    have hz_ball : (u.re : ℂ) + (t : ℂ) * I ∈ ball (0 : ℂ) ρ :=
      (closedBall_subset_ball hRρ) (hseg_mem t ht)
    have hφ_at := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt
    have hline : HasDerivAt (fun s : ℝ => (u.re : ℂ) + (s : ℂ) * I) I t := by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (u.re : ℂ)
      exact h1.congr_deriv (by simp [Complex.ofRealCLM_apply])
    have hcompC : HasDerivAt (fun s : ℝ => phi c ((u.re : ℂ) + (s : ℂ) * I))
        (deriv (phi c) ((u.re : ℂ) + (t : ℂ) * I) * I) t := by
      have h1 := (hφ_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline
      exact h1.congr_deriv (by simp [smul_eq_mul, mul_comm])
    have him : HasDerivAt g (Complex.imCLM (deriv (phi c) ((u.re : ℂ) + (t : ℂ) * I) * I)) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcompC
    refine him.congr_deriv ?_
    simp [g', Complex.imCLM_apply]
  have hg'_cont : ContinuousOn g' (uIcc (0 : ℝ) u.im) := by
    rw [uIcc_of_le hu_im]
    have hd_an : AnalyticOnNhd ℂ (deriv (phi c)) (ball 0 ρ) :=
      (hφ_diff.analyticOnNhd isOpen_ball).deriv
    refine Complex.continuous_re.comp_continuousOn (hd_an.continuousOn.comp ?_ ?_)
    · exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    · intro t ht; exact (closedBall_subset_ball hRρ) (hseg_mem t ht)
  have hftc : ∫ t in (0 : ℝ)..u.im, g' t = g u.im - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hg'_cont.intervalIntegrable
  have hg0 : g 0 = 0 := by
    dsimp [g]; simpa only [Complex.ofReal_zero, zero_mul, add_zero] using hφ_real u.re hure_le
  have hgu : g u.im = (phi c u).im := by
    dsimp [g]; rw [Complex.re_add_im]
  have hge : ∀ t ∈ Icc (0 : ℝ) u.im, (1 / 2 : ℝ) ≤ g' t := fun t ht => by
    have hbd := hφ_der ((u.re : ℂ) + (t : ℂ) * I) (hseg_mem t ht)
    have hre : 1 - (deriv (phi c) ((u.re : ℂ) + (t : ℂ) * I)).re ≤
        ‖deriv (phi c) ((u.re : ℂ) + (t : ℂ) * I) - 1‖ := by
      have h1 : |1 - g' t| ≤ ‖(1 : ℂ) - deriv (phi c) ((u.re : ℂ) + (t : ℂ) * I)‖ := by
        simpa [g'] using Complex.abs_re_le_norm ((1 : ℂ) - deriv (phi c) ((u.re : ℂ) + (t : ℂ) * I))
      rw [norm_sub_rev] at h1
      exact (le_abs_self _).trans h1
    dsimp [g'] at hre ⊢
    linarith only [hbd, hre]
  have hint_lb : ∫ t in (0 : ℝ)..u.im, (1 / 2 : ℝ) ≤ ∫ t in (0 : ℝ)..u.im, g' t :=
    intervalIntegral.integral_mono_on hu_im intervalIntegrable_const hg'_cont.intervalIntegrable hge
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm, hftc, hg0, hgu, sub_zero] at hint_lb
  exact hint_lb

lemma lowerEc_holo_cont {phi : ℝ → ℂ → ℂ} {c R ρ : ℝ}
    (hR : 0 ≤ R) (hRρ : R < ρ)
    (hφ_diff : DifferentiableOn ℂ (phi c) (ball 0 ρ))
    (hφ_real : ∀ x : ℝ, |x| ≤ R → (phi c (x : ℂ)).im = 0)
    (hφ_der : ∀ z ∈ closedBall (0 : ℂ) R, ‖deriv (phi c) z - 1‖ ≤ 1 / 2) :
    ContinuousOn (lowerEc phi c) (closedHalfDisc R) ∧
    DifferentiableOn ℂ (lowerEc phi c) (openHalfDisc R) := by
  have him_ge := phi_im_ge_half_im hR hRρ hφ_diff hφ_real hφ_der
  have hφ_cont : ContinuousOn (phi c) (closedHalfDisc R) :=
    hφ_diff.continuousOn.mono fun u hu => mem_ball_zero_iff.mpr (hu.1.trans_lt hRρ)
  have hs_cont : ContinuousOn (fun u => airyUpSqrt (phi c u)) (closedHalfDisc R) :=
    continuousOn_airyUpSqrt_half.comp hφ_cont fun u hu =>
      le_trans (by linarith only [hu.2]) (him_ge u hu)
  refine ⟨?_, ?_⟩
  · unfold lowerEc
    exact ((continuousOn_const.mul hφ_cont).mul hs_cont).add
      ((continuousOn_const.mul hs_cont).mul (continuousOn_id.sub hφ_cont))
  · intro u hu
    have hu_cl : u ∈ closedHalfDisc R := ⟨hu.1.le, hu.2.le⟩
    have hu_rho : u ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr (hu.1.trans hRρ)
    have hφ_at : DifferentiableAt ℂ (phi c) u :=
      hφ_diff.differentiableAt (isOpen_ball.mem_nhds hu_rho)
    have him_pos : 0 < (phi c u).im := lt_of_lt_of_le (by linarith only [hu.2]) (him_ge u hu_cl)
    have hne : phi c u ≠ 0 := fun h0 => by rw [h0] at him_pos; simp at him_pos
    have hs_at : DifferentiableAt ℂ airyUpSqrt (phi c u) :=
      (hasDerivAt_airyUpSqrt him_pos.le hne).differentiableAt
    have hcomp : DifferentiableAt ℂ (fun z => airyUpSqrt (phi c z)) u :=
      hs_at.comp u hφ_at
    unfold lowerEc
    exact (((differentiableAt_const _).mul hφ_at).mul hcomp).add
      (((differentiableAt_const _).mul hcomp).mul (differentiableAt_id.sub hφ_at)) |>.differentiableWithinAt

private lemma hasDerivAt_E_main {z : ℂ} (hz : 0 ≤ z.im) (hz0 : z ≠ 0) :
    HasDerivAt (fun w : ℂ => (4 / 3 : ℂ) * w * airyUpSqrt w) (2 * airyUpSqrt z) z := by
  have hs := hasDerivAt_airyUpSqrt hz hz0
  have hid := hasDerivAt_id z
  have hm := (hid.const_mul (4 / 3 : ℂ)).mul hs
  refine hm.congr_deriv ?_
  calc (4 / 3 : ℂ) * 1 * airyUpSqrt z + (4 / 3 : ℂ) * z * ((1 / 2 : ℂ) * z⁻¹ * airyUpSqrt z)
      = (4 / 3 : ℂ) * airyUpSqrt z + ((2 / 3 : ℂ) * (z * z⁻¹)) * airyUpSqrt z := by ring
    _ = 2 * airyUpSqrt z := by rw [mul_inv_cancel₀ hz0]; ring

lemma exp_lowerEc_sub_airyUpE_circle_bound {phi : ℝ → ℂ → ℂ} {c R ρ Cφ : ℝ}
    (hR4 : 4 ≤ R) (hRρ : R < ρ)
    (hφ_diff : DifferentiableOn ℂ (phi c) (ball 0 ρ))
    (hφ_real : ∀ x : ℝ, |x| ≤ R → (phi c (x : ℂ)).im = 0)
    (hφ_close : ∀ z ∈ closedBall (0 : ℂ) R, ‖phi c z - z‖ ≤ Cφ * c ^ (-(1 / 3 : ℝ)))
    (hφ_der : ∀ z ∈ closedBall (0 : ℂ) R, ‖deriv (phi c) z - 1‖ ≤ 1 / 2)
    (hstep : Cφ * c ^ (-(1 / 3 : ℝ)) ≤ R / 4)
    (hsq_bd : 4 * R ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2 ≤ 1) :
    ∀ θ ∈ Icc (0 : ℝ) π,
      ‖Complex.exp (lowerEc phi c (circleMap 0 R θ)) - airyUpE (circleMap 0 R θ)‖ ≤
        (8 * R ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2) *
          ‖airyUpE (circleMap 0 R θ)‖ := by
  have hR0 : 0 < R := by linarith only [hR4]
  have him_ge := phi_im_ge_half_im hR0.le hRρ hφ_diff hφ_real hφ_der
  intro θ hθ
  set u := circleMap 0 R θ
  set w := phi c u
  have hu_norm : ‖u‖ = R := by simp [u, abs_of_pos hR0]
  have hu_im : 0 ≤ u.im := by
    rw [circleMap_zero_im]; exact mul_nonneg hR0.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have hu_cl : u ∈ closedHalfDisc R := ⟨hu_norm.le, hu_im⟩
  have hw_im : 0 ≤ w.im := le_trans (by linarith only [hu_im]) (him_ge u hu_cl)
  have hwu : ‖w - u‖ ≤ Cφ * c ^ (-(1 / 3 : ℝ)) := hφ_close u (mem_closedBall_zero_iff.mpr hu_cl.1)
  let γ : ℝ → ℂ := fun t => (1 - (t : ℂ)) * w + (t : ℂ) * u
  have hγ_props : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (γ t).im ∧ 3 * R / 4 ≤ ‖γ t‖ := fun t ht => by
    have him : (γ t).im = (1 - t) * w.im + t * u.im := by
      dsimp [γ]; simp
    have him_nn : 0 ≤ (γ t).im := by
      rw [him]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hw_im) (mul_nonneg ht.1 hu_im)
    have hsub : γ t - u = ((1 - t : ℝ) : ℂ) * (w - u) := by dsimp [γ]; push_cast; ring
    have hnorm_sub : ‖γ t - u‖ ≤ R / 4 := by
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      calc (1 - t) * ‖w - u‖ ≤ 1 * (R / 4) :=
            mul_le_mul (by linarith only [ht.1]) (hwu.trans hstep) (norm_nonneg _) zero_le_one
        _ = R / 4 := one_mul _
    have hge : 3 * R / 4 ≤ ‖γ t‖ := by
      have htri := norm_sub_norm_le u (γ t)
      rw [norm_sub_rev, hu_norm] at htri
      linarith only [htri, hnorm_sub]
    exact ⟨him_nn, hge⟩
  have hγ_ne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 := fun t ht h0 => by
    have hge := (hγ_props t ht).2
    rw [h0, norm_zero] at hge
    linarith only [hge, hR4]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (u - w) t := fun t => by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_sub 1).mul_const w
    have h2 := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
    refine (h1.add h2).congr_deriv ?_
    simp [Complex.ofRealCLM_apply]; ring
  let E : ℂ → ℂ := fun z => (4 / 3 : ℂ) * z * airyUpSqrt z
  let E' : ℂ → ℂ := fun z => 2 * airyUpSqrt z
  let E'' : ℂ → ℂ := fun z => z⁻¹ * airyUpSqrt z
  have hE_d : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => E (γ s)) (E' (γ t) * (u - w)) t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    exact (hasDerivAt_E_main (hγ_props t ht).1 (hγ_ne t ht)).comp t (hγ_deriv t)
  have hE'_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => E' (γ τ)) (E'' (γ s) * (u - w)) s := fun s hs => by
    have hs1 := (hasDerivAt_airyUpSqrt (hγ_props s hs).1 (hγ_ne s hs)).const_mul (2 : ℂ)
    have hc : HasDerivAt (fun τ => E' (γ τ)) ((2 * ((1 / 2 : ℂ) * (γ s)⁻¹ * airyUpSqrt (γ s))) * (u - w)) s :=
      hs1.comp s (hγ_deriv s)
    refine hc.congr_deriv ?_
    dsimp [E'']; ring
  have hE''_cont : ContinuousOn (fun s => E'' (γ s) * (u - w)) (Icc 0 1) := by
    refine (((ContinuousOn.inv₀ ?_ fun s hs => hγ_ne s hs).mul ?_).mul continuousOn_const)
    · exact fun s _ => (hγ_deriv s).continuousAt.continuousWithinAt
    · exact continuousOn_airyUpSqrt_half.comp (fun s _ => (hγ_deriv s).continuousAt.continuousWithinAt)
        fun s hs => (hγ_props s hs).1
  have hE'_cont : ContinuousOn (fun t => E' (γ t) * (u - w)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.mul (continuousOn_airyUpSqrt_half.comp
      (fun t _ => (hγ_deriv t).continuousAt.continuousWithinAt) fun t ht => (hγ_props t ht).1)).mul
      continuousOn_const
  have hftc1 : ∫ t in (0 : ℝ)..1, E' (γ t) * (u - w) = E u - E w := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hE_d hE'_cont.intervalIntegrable
    have hg0 : γ 0 = w := by dsimp [γ]; simp
    have hg1 : γ 1 = u := by dsimp [γ]; simp
    simpa only [hg0, hg1] using h
  have hdiff_eq : lowerEc phi c u - (4 / 3 : ℂ) * u * airyUpSqrt u =
      ∫ t in (0 : ℝ)..1, (E' w - E' (γ t)) * (u - w) := by
    have hlhs : lowerEc phi c u - (4 / 3 : ℂ) * u * airyUpSqrt u =
        E' w * (u - w) - (E u - E w) := by
      dsimp [lowerEc, E, E', w]; ring
    have hc_int : ∫ _ in (0 : ℝ)..1, E' w * (u - w) = E' w * (u - w) := by simp
    rw [hlhs, ← hftc1, ← hc_int, ← intervalIntegral.integral_sub intervalIntegrable_const hE'_cont.intervalIntegrable]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have h_pt_diff : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖E' w - E' (γ t)‖ ≤ 4 * R ^ (-(1 / 2 : ℝ)) * ‖u - w‖ := fun t ht => by
    have hftc2 : ∫ s in (0 : ℝ)..t, E'' (γ s) * (u - w) = E' (γ t) - E' w := by
      have hh : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun τ => E' (γ τ)) (E'' (γ s) * (u - w)) s := by
        intro s hs; rw [uIcc_of_le ht.1] at hs
        exact hE'_d s ⟨hs.1, hs.2.trans ht.2⟩
      have hc : IntervalIntegrable (fun s => E'' (γ s) * (u - w)) volume 0 t :=
        (hE''_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hh hc
      have hg0 : γ 0 = w := by dsimp [γ]; simp
      simpa only [hg0] using h
    rw [norm_sub_rev, ← hftc2]
    have hc_int : IntervalIntegrable (fun s => E'' (γ s) * (u - w)) volume 0 t :=
      (hE''_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hni : ‖∫ s in (0 : ℝ)..t, E'' (γ s) * (u - w)‖ ≤
        ∫ s in (0 : ℝ)..t, ‖E'' (γ s) * (u - w)‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.1
    have hmono := intervalIntegral.integral_mono_on ht.1 hc_int.norm intervalIntegrable_const
      (fun s hs => by
        have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        have hgs := (hγ_props s hsI).2
        have hgs_pos : 0 < ‖γ s‖ := by linarith only [hgs, hR4]
        have hn : ‖E'' (γ s) * (u - w)‖ = ‖γ s‖ ^ (-(1 / 2 : ℝ)) * ‖u - w‖ := by
          dsimp [E'']
          rw [norm_mul, norm_mul, norm_inv, norm_airyUpSqrt, Real.sqrt_eq_rpow]
          have hpow : ‖γ s‖⁻¹ * ‖γ s‖ ^ (1 / 2 : ℝ) = ‖γ s‖ ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hgs_pos]; norm_num
          rw [hpow]
        rw [hn]
        have hrpow : ‖γ s‖ ^ (-(1 / 2 : ℝ)) ≤ 4 * R ^ (-(1 / 2 : ℝ)) := by
          have h1 : ‖γ s‖ ^ (-(1 / 2 : ℝ)) ≤ (3 * R / 4) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hgs (by norm_num)
          have h2 : (3 * R / 4) ^ (-(1 / 2 : ℝ)) ≤ (R / 16) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hR0]) (by norm_num)
          have h3 : (R / 16) ^ (-(1 / 2 : ℝ)) = 4 * R ^ (-(1 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow hR0.le (by positivity),
              show ((16 : ℝ)⁻¹) ^ (-(1 / 2 : ℝ)) = 4 by
                rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
                  show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by positivity)]
                norm_num]
            ring
          exact h1.trans (h2.trans_eq h3)
        exact mul_le_mul_of_nonneg_right hrpow (norm_nonneg _))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    calc ‖∫ s in (0 : ℝ)..t, E'' (γ s) * (u - w)‖
        ≤ ∫ s in (0 : ℝ)..t, ‖E'' (γ s) * (u - w)‖ := hni
      _ ≤ t * (4 * R ^ (-(1 / 2 : ℝ)) * ‖u - w‖) := hmono
      _ ≤ 1 * (4 * R ^ (-(1 / 2 : ℝ)) * ‖u - w‖) := by gcongr; exact ht.2
      _ = 4 * R ^ (-(1 / 2 : ℝ)) * ‖u - w‖ := one_mul _
  have hΔ_bd : ‖lowerEc phi c u - (4 / 3 : ℂ) * u * airyUpSqrt u‖ ≤
      4 * R ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2 := by
    rw [hdiff_eq]
    have hni : ‖∫ t in (0 : ℝ)..1, (E' w - E' (γ t)) * (u - w)‖ ≤
        ∫ t in (0 : ℝ)..1, ‖(E' w - E' (γ t)) * (u - w)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have hc_int : IntervalIntegrable (fun t => (E' w - E' (γ t)) * (u - w)) volume 0 1 := by
      have hcont : ContinuousOn (fun t => (E' w - E' (γ t)) * (u - w)) (Icc 0 1) :=
        (continuousOn_const.sub (continuousOn_const.mul (continuousOn_airyUpSqrt_half.comp
          (fun t _ => (hγ_deriv t).continuousAt.continuousWithinAt)
          fun t ht => (hγ_props t ht).1))).mul continuousOn_const
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    have huw : ‖u - w‖ ≤ Cφ * c ^ (-(1 / 3 : ℝ)) := by rwa [norm_sub_rev]
    have hmono := intervalIntegral.integral_mono_on zero_le_one hc_int.norm intervalIntegrable_const
      (fun t ht => by
        rw [norm_mul]
        calc ‖E' w - E' (γ t)‖ * ‖u - w‖
            ≤ (4 * R ^ (-(1 / 2 : ℝ)) * ‖u - w‖) * ‖u - w‖ :=
              mul_le_mul_of_nonneg_right (h_pt_diff t ht) (norm_nonneg _)
          _ = 4 * R ^ (-(1 / 2 : ℝ)) * ‖u - w‖ ^ 2 := by ring
          _ ≤ 4 * R ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2 := by gcongr)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hni.trans hmono
  have hΔ_le1 : ‖lowerEc phi c u - (4 / 3 : ℂ) * u * airyUpSqrt u‖ ≤ 1 := hΔ_bd.trans hsq_bd
  have hexp_sub : Complex.exp (lowerEc phi c u) - airyUpE u =
      airyUpE u * (Complex.exp (lowerEc phi c u - (4 / 3 : ℂ) * u * airyUpSqrt u) - 1) := by
    rw [airyUpE_eq_exp_airyUpSqrt, mul_sub, ← Complex.exp_add, mul_one]
    ring_nf
  rw [hexp_sub, norm_mul, mul_comm ‖airyUpE u‖]
  have hexp1 : ‖Complex.exp (lowerEc phi c u - (4 / 3 : ℂ) * u * airyUpSqrt u) - 1‖ ≤
      2 * ‖lowerEc phi c u - (4 / 3 : ℂ) * u * airyUpSqrt u‖ :=
    Complex.norm_exp_sub_one_le hΔ_le1
  have h2Δ : 2 * ‖lowerEc phi c u - (4 / 3 : ℂ) * u * airyUpSqrt u‖ ≤
      8 * R ^ (-(1 / 2 : ℝ)) * (Cφ * c ^ (-(1 / 3 : ℝ))) ^ 2 := by
    linarith only [hΔ_bd]
  exact mul_le_mul_of_nonneg_right (hexp1.trans h2Δ) (norm_nonneg _)

/-! ### 3. General-radius `calD_up` orthogonality and `fsK` match -/

lemma calD_up_im_add_airyUpE_im_eq_fsK (x : ℝ) :
    (calD_up (x : ℂ)).im + (airyUpE (x : ℂ)).im = fsK x := by
  rw [calD_up_im_real, airyUpE_im_real]
  unfold fsK
  split_ifs <;> ring

/-- **Paper label `cts:D-orth`** (general radius):
for any real-symmetric holomorphic `F` on `ball 0 ρ` (`1 ≤ R < ρ`),
`|∫_{-R}^R (Re F(x)) (Im calD_up(x)) dx| ≤ 11 R^{-3/2} ∫_0^π R ‖F(R e^{iθ})‖ / e(R e^{iθ}) dθ`. -/
theorem virasoro_D_orth_of_holo {F : ℂ → ℂ} {ρ R : ℝ}
    (hR1 : 1 ≤ R) (hRρ : R < ρ)
    (hF_diff : DifferentiableOn ℂ F (ball 0 ρ))
    (hF_real : ∀ x : ℝ, |x| ≤ R → (F (x : ℂ)).im = 0) :
    |∫ x in (-R)..R, (F (x : ℂ)).re * (calD_up (x : ℂ)).im| ≤
      (11 * R ^ (-(3 / 2 : ℝ))) *
        ∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ) := by
  have hR0 : 0 < R := by linarith only [hR1]
  have hK_bd : ∀ θ ∈ Icc (0 : ℝ) π,
      ‖calD_up (circleMap 0 R θ)‖ ≤ (11 * R ^ (-(3 / 2 : ℝ))) * ‖airyUpE (circleMap 0 R θ)‖ := by
    intro θ hθ
    have hu0 : circleMap 0 R θ ≠ 0 := by simp [circleMap, hR0.ne']
    have huim : 0 ≤ (circleMap 0 R θ).im := by
      rw [circleMap_zero_im]; exact mul_nonneg hR0.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    have hun : ‖circleMap 0 R θ‖ = R := by simp [norm_circleMap_zero, abs_of_pos hR0]
    rw [calD_up_eq_calD huim hu0]
    have hcb := CtAiryHplus.calD_bound (u := circleMap 0 R θ) huim hu0 (by rw [hun]; exact hR1)
    rw [hun] at hcb
    have hE : ‖airyUpE (circleMap 0 R θ)‖ = Real.exp ((4 / 3) * (circleMap 0 R θ ^ (3 / 2 : ℂ)).re) := by
      rw [airyUpE_eq_cexp huim hu0, Complex.norm_exp]; simp [Complex.mul_re]
    rwa [← hE] at hcb
  have hmain := halfDisc_im_bound (F := F) (K := calD_up) hR0 hRρ (by positivity)
    hF_diff hF_real continuousOn_calD_up differentiableOn_calD_up hK_bd
  have hcongr : ∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ)‖ * ‖airyUpE (circleMap 0 R θ)‖ =
      ∫ θ in (0 : ℝ)..π, R * ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have huim : 0 ≤ (circleMap 0 R θ).im := by
      rw [circleMap_zero_im]; exact mul_nonneg hR0.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    rw [div_eq_mul_inv, ← norm_airyUpE huim]
  rwa [hcongr] at hmain

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.virasoro_D_orth_of_holo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.virasoro_D_orth_of_holo

end

end FormalResearch.ModularBootstrap.FiveTerm
