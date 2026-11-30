/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarModelFourier

/-!
# Macroscopic band `fct:warp-asymp` (3): the model Fourier transform to relative order `y^{-2}`

`farModel_integral_close` (far band) has absolute error `y^{-3/2}`, i.e. relative `1/y`.  In the macroscopic band the endpoint piece is needed to
relative accuracy `c⁻² u⁻²`, `y = c u`, so the linear correction must cancel:
`2 s(1) - s(2) - s(0)` is minus the second difference of `s(λ) = √(π/(λ - iy))`, bounded by `(3/4) √π y^{-5/2}`
(`sqrtPiDiv_second_diff`), hence `|∫₀^∞ farModelAmp e^{iyτ} - (π²/12) e^{iπ/4} √(π/y)| ≤ (π²/16) √π y^{-5/2}`
(`farModel_integral_sharp`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real
open FormalResearch.CohnElkies

namespace FormalResearch.SignUncertainty

lemma norm_sqrtPiDiv_of_ne {z : ℂ} (hz : z ≠ 0) :
    ‖sqrtPiDiv z‖ = Real.sqrt Real.pi * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold sqrtPiDiv
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real, norm_div, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.div_rpow Real.pi_pos.le hzpos.le, ← Real.sqrt_eq_rpow,
    Real.rpow_neg hzpos.le, div_eq_mul_inv]

/-- The real-variable function `λ ↦ √(π/(λ - iy))`. -/
noncomputable def sqrtPiLam (y : ℝ) (lam : ℝ) : ℂ := sqrtPiDiv ((lam : ℂ) - Complex.I * y)

lemma hasDerivAt_sqrtPiLam {y : ℝ} (hy : y ≠ 0) (lam : ℝ) :
    HasDerivAt (sqrtPiLam y) (-(1 / 2 : ℂ) * sqrtPiLam y lam / ((lam : ℂ) - Complex.I * y)) lam := by
  have hz : ((lam : ℂ) - Complex.I * y).im ≠ 0 := by simpa using hy
  have hh : HasDerivAt (fun t : ℂ => t - Complex.I * y) 1 (lam : ℂ) := (hasDerivAt_id (lam : ℂ)).sub_const _
  have h1 : HasDerivAt (fun t : ℂ => sqrtPiDiv (t - Complex.I * y))
      (-(1 / 2 : ℂ) * sqrtPiDiv ((lam : ℂ) - Complex.I * y) / ((lam : ℂ) - Complex.I * y) * 1) (lam : ℂ) :=
    HasDerivAt.comp (lam : ℂ) (h₂ := sqrtPiDiv) (hasDerivAt_sqrtPiDiv hz) hh
  have h2 := h1.comp_ofReal
  rw [mul_one] at h2
  exact h2

/-- The derivative of `sqrtPiLam`, as a function. -/
noncomputable def sqrtPiLam' (y : ℝ) (lam : ℝ) : ℂ := -(1 / 2 : ℂ) * sqrtPiLam y lam / ((lam : ℂ) - Complex.I * y)

lemma hasDerivAt_sqrtPiLam' {y : ℝ} (hy : y ≠ 0) (lam : ℝ) :
    HasDerivAt (sqrtPiLam' y) ((3 / 4 : ℂ) * sqrtPiLam y lam / ((lam : ℂ) - Complex.I * y) ^ 2) lam := by
  have hz : ((lam : ℂ) - Complex.I * y) ≠ 0 := fun h => hy (by
    have := congrArg Complex.im h; simpa using this)
  have h1 := hasDerivAt_sqrtPiLam hy lam
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) - Complex.I * y) 1 lam := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := lam)).sub_const (Complex.I * y)
  have h3 := ((h1.const_mul (-(1 / 2 : ℂ))).div h2 hz)
  refine HasDerivAt.congr_deriv (f := sqrtPiLam' y) h3 ?_
  field_simp
  ring

lemma norm_sqrtPiLam'_le {y : ℝ} (hy : 0 < y) (lam : ℝ) (hlam : 0 ≤ lam) :
    ‖(3 / 4 : ℂ) * sqrtPiLam y lam / ((lam : ℂ) - Complex.I * y) ^ 2‖ ≤ (3 / 4) * Real.sqrt π * y ^ (-(5 / 2 : ℝ)) := by
  set z : ℂ := (lam : ℂ) - Complex.I * y with hz
  have hzy : y ≤ ‖z‖ := by
    have := Complex.abs_im_le_norm z
    simpa [hz, abs_of_pos hy] using this
  have hz0 : z ≠ 0 := fun h => by rw [h] at hzy; simp at hzy; linarith
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [norm_div, norm_mul, norm_pow]
  unfold sqrtPiLam
  rw [← hz, norm_sqrtPiDiv_of_ne hz0]
  have e : ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ 2 = ‖z‖ ^ (-(5 / 2 : ℝ)) := by
    rw [div_eq_iff (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hzpos]; norm_num
  have h34 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by simp
  rw [h34]
  calc 3 / 4 * (Real.sqrt π * ‖z‖ ^ (-(1 / 2 : ℝ))) / ‖z‖ ^ 2
      = 3 / 4 * Real.sqrt π * (‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ 2) := by ring
    _ = 3 / 4 * Real.sqrt π * ‖z‖ ^ (-(5 / 2 : ℝ)) := by rw [e]
    _ ≤ 3 / 4 * Real.sqrt π * y ^ (-(5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy hzy (by norm_num)) (by positivity)


/-- **Second difference of `λ ↦ √(π/(λ - iy))`.** -/
theorem sqrtPiLam_second_diff {y : ℝ} (hy : 0 < y) :
    ‖sqrtPiLam y 2 - 2 * sqrtPiLam y 1 + sqrtPiLam y 0‖ ≤ (3 / 4) * Real.sqrt π * y ^ (-(5 / 2 : ℝ)) := by
  set B : ℝ := (3 / 4) * Real.sqrt π * y ^ (-(5 / 2 : ℝ)) with hB
  have hy0 : y ≠ 0 := hy.ne'
  have hψ : ∀ t ∈ Icc (0 : ℝ) 2, HasDerivWithinAt (sqrtPiLam' y) _ (Icc (0 : ℝ) 2) t := fun t _ =>
    (hasDerivAt_sqrtPiLam' hy0 t).hasDerivWithinAt
  have hψb : ∀ t ∈ Icc (0 : ℝ) 2, ‖(3 / 4 : ℂ) * sqrtPiLam y t / ((t : ℂ) - Complex.I * y) ^ 2‖ ≤ B :=
    fun t ht => norm_sqrtPiLam'_le hy t ht.1
  have hψd : ∀ t ∈ Icc (0 : ℝ) 1, ‖sqrtPiLam' y (t + 1) - sqrtPiLam' y t‖ ≤ B := fun t ht => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ hψb (convex_Icc (0 : ℝ) 2)
      (x := t) (y := t + 1) ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [show t + 1 - t = 1 by ring, norm_one, mul_one] at h
    exact h
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => sqrtPiLam y (t + 1) - sqrtPiLam y t)
      (sqrtPiLam' y (t + 1) - sqrtPiLam' y t) (Icc (0 : ℝ) 1) t := fun t _ => by
    have h1 := (hasDerivAt_sqrtPiLam hy0 (t + 1)).comp_add_const t 1
    have h2 := hasDerivAt_sqrtPiLam hy0 t
    exact (h1.sub h2).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hψd (convex_Icc (0 : ℝ) 1)
    (x := 0) (y := 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  simp only [sub_zero, norm_one, mul_one] at h
  have e : sqrtPiLam y (1 + 1) - sqrtPiLam y 1 - (sqrtPiLam y (0 + 1) - sqrtPiLam y 0) =
      sqrtPiLam y 2 - 2 * sqrtPiLam y 1 + sqrtPiLam y 0 := by norm_num; ring
  rw [e] at h
  exact h

/-- **The model transform to relative order `y^{-2}`:**
`‖∫₀^∞ farModelAmp(τ) e^{iyτ} dτ - (π²/12) e^{iπ/4} √(π/y)‖ ≤ (π²/16) √π y^{-5/2}`. -/
theorem farModel_integral_sharp {y : ℝ} (hy : 0 < y) :
    ‖(∫ τ in Ioi (0 : ℝ), farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) -
        ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / y) : ℂ))‖ ≤
      (π ^ 2 / 16) * Real.sqrt π * y ^ (-(5 / 2 : ℝ)) := by
  rw [farModel_integral]
  have hs0 := sqrtPiDiv_pos hy
  have hsd := sqrtPiLam_second_diff hy
  unfold sqrtPiLam at hsd
  push_cast at hsd
  have e0 : sqrtPiDiv ((0 : ℂ) - Complex.I * y) = sqrtPiDiv (-(Complex.I * (y : ℂ))) := by congr 1; ring
  rw [e0] at hsd
  have heq : ((π ^ 2 / 12 : ℝ) : ℂ) * (2 * sqrtPiDiv (1 - Complex.I * y) - sqrtPiDiv (2 - Complex.I * y)) -
      ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / y) : ℂ)) =
      -(((π ^ 2 / 12 : ℝ) : ℂ) * (sqrtPiDiv (2 - Complex.I * y) - 2 * sqrtPiDiv (1 - Complex.I * y) +
        sqrtPiDiv (-(Complex.I * (y : ℂ))))) := by
    rw [← hs0]; ring
  rw [heq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc π ^ 2 / 12 * ‖sqrtPiDiv (2 - Complex.I * y) - 2 * sqrtPiDiv (1 - Complex.I * y) +
        sqrtPiDiv (-(Complex.I * (y : ℂ)))‖ ≤ π ^ 2 / 12 * ((3 / 4) * Real.sqrt π * y ^ (-(5 / 2 : ℝ))) := by
        gcongr
    _ = (π ^ 2 / 16) * Real.sqrt π * y ^ (-(5 / 2 : ℝ)) := by ring

/-- info: 'FormalResearch.SignUncertainty.farModel_integral_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farModel_integral_sharp


/-! ### The cubic term: `∫ t^{5/2} e^{-bt}` by three integrations by parts -/

lemma integrableOn_rpow_exp {b : ℂ} (hb : 0 < b.re) {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun t : ℝ => ((t ^ s : ℝ) : ℂ) * Complex.exp (-(b * t))) (Ioi 0) := by
  have hg := integrableOn_rpow_mul_exp_neg_mul_rpow (s := s) (p := 1) (b := b.re) hs one_pos hb
  refine hg.integrable.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact Complex.continuous_ofReal.comp_continuousOn
      (fun t ht => (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (mem_Ioi.mp ht)))).continuousWithinAt)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Complex.norm_exp]
    rw [Real.rpow_one]
    simp [Complex.mul_re]

/-- Integration by parts: `∫ t^s e^{-bt} = (s/b) ∫ t^{s-1} e^{-bt}` for `s > 0`. -/
lemma integral_rpow_exp_recur {b : ℂ} (hb : 0 < b.re) {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), ((t ^ s : ℝ) : ℂ) * Complex.exp (-(b * t)) =
      ((s : ℂ) / b) * ∫ t in Ioi (0 : ℝ), ((t ^ (s - 1) : ℝ) : ℂ) * Complex.exp (-(b * t)) := by
  have hb0 : b ≠ 0 := fun h => by rw [h] at hb; simp at hb
  set u : ℝ → ℂ := fun t => ((t ^ s : ℝ) : ℂ) with hu
  set v : ℝ → ℂ := fun t => Complex.exp (-(b * t)) with hv
  set u' : ℝ → ℂ := fun t => ((s * t ^ (s - 1) : ℝ) : ℂ) with hu'
  set v' : ℝ → ℂ := fun t => -b * Complex.exp (-(b * t)) with hv'
  have hud : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (u' x) x := fun x hx =>
    (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).ofReal_comp
  have hvd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt v (v' x) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => -(b * (t : ℂ))) (-b) x :=
      HasDerivAt.congr_deriv (f := fun t : ℝ => -(b * (t : ℂ)))
        (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul b).fun_neg) (by simp)
    have := h1.cexp
    simpa [hv, hv', mul_comm] using this
  have hi1 := integrableOn_rpow_exp hb (s := s - 1) (by linarith)
  have hi2 := integrableOn_rpow_exp hb (s := s) (by linarith)
  have hint : IntegrableOn (u' * v + u * v') (Ioi 0) := by
    have e : (u' * v + u * v') = fun t => (s : ℂ) * (((t ^ (s - 1) : ℝ) : ℂ) * Complex.exp (-(b * t))) +
        (-b) * (((t ^ s : ℝ) : ℂ) * Complex.exp (-(b * t))) := by
      funext t; simp only [Pi.add_apply, Pi.mul_apply, hu, hv, hu', hv']; push_cast; ring
    rw [e]
    exact (hi1.const_mul (s : ℂ)).add (hi2.const_mul (-b))
  have h0 : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun t : ℝ => t ^ s) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const (0 : ℝ) s (Or.inr hs.le)).tendsto
      rw [Real.zero_rpow hs.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h1
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    simp only [Pi.mul_apply, hu, hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
      Complex.norm_exp]
    have : (-(b * (t : ℂ))).re ≤ 0 := by
      have e : (-(b * (t : ℂ))).re = -(b.re * t) := by simp [Complex.mul_re]
      rw [e]; nlinarith [mul_pos hb ht0]
    calc t ^ s * Real.exp (-(b * (t : ℂ))).re ≤ t ^ s * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr this) (Real.rpow_nonneg ht0.le _)
      _ = t ^ s := mul_one _
  have h1 : Tendsto (u * v) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b.re hb
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Pi.mul_apply, hu, hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      Complex.norm_exp]
    simp [Complex.mul_re]
  have hmain := integral_Ioi_deriv_mul_eq_sub hud hvd hint h0 h1
  simp only [sub_self] at hmain
  have e : ∫ x in Ioi (0 : ℝ), (u' x * v x + u x * v' x) =
      (s : ℂ) * (∫ t in Ioi (0 : ℝ), ((t ^ (s - 1) : ℝ) : ℂ) * Complex.exp (-(b * t))) -
        b * ∫ t in Ioi (0 : ℝ), ((t ^ s : ℝ) : ℂ) * Complex.exp (-(b * t)) := by
    have : ∀ x, u' x * v x + u x * v' x = (s : ℂ) * (((x ^ (s - 1) : ℝ) : ℂ) * Complex.exp (-(b * x))) -
        b * (((x ^ s : ℝ) : ℂ) * Complex.exp (-(b * x))) := fun x => by
      simp only [hu, hv, hu', hv']; push_cast; ring
    simp_rw [this]
    have h := integral_sub (hi1.const_mul (s : ℂ)) (hi2.const_mul b)
    simp only [integral_const_mul] at h
    exact h
  have key := e.symm.trans hmain
  rw [div_mul_eq_mul_div, eq_div_iff hb0]
  have key' : (s : ℂ) * (∫ t in Ioi (0 : ℝ), ((t ^ (s - 1) : ℝ) : ℂ) * Complex.exp (-(b * t))) =
      b * ∫ t in Ioi (0 : ℝ), ((t ^ s : ℝ) : ℂ) * Complex.exp (-(b * t)) := sub_eq_zero.mp key
  rw [mul_comm, ← key']


/-- `∫ t^{5/2} e^{-bt} = (15/8) b⁻³ √(π/b)`. -/
lemma integral_rpow_five_half_exp {b : ℂ} (hb : 0 < b.re) :
    ∫ t in Ioi (0 : ℝ), ((t ^ (5 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-(b * t)) = (15 / 8 : ℂ) * (b ^ 3)⁻¹ * sqrtPiDiv b := by
  have hb0 : b ≠ 0 := fun h => by rw [h] at hb; simp at hb
  have r1 := integral_rpow_exp_recur hb (s := 5 / 2) (by norm_num)
  have r2 := integral_rpow_exp_recur hb (s := 3 / 2) (by norm_num)
  have r3 := integral_rpow_exp_recur hb (s := 1 / 2) (by norm_num)
  rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] at r1
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at r2
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num] at r3
  rw [r1, r2, r3, integral_rpow_neg_half_exp hb]
  unfold sqrtPiDiv
  push_cast
  field_simp
  ring

/-- The cubic moment of the model amplitude. -/
theorem farModel3_integral {y : ℝ} :
    ∫ τ in Ioi (0 : ℝ), ((τ ^ 3 : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) =
      ((π ^ 2 / 12 : ℝ) : ℂ) * ((15 / 8 : ℂ) * (2 * ((((1 : ℂ) - Complex.I * y) ^ 3)⁻¹ * sqrtPiDiv (1 - Complex.I * y)) -
        (((2 : ℂ) - Complex.I * y) ^ 3)⁻¹ * sqrtPiDiv (2 - Complex.I * y))) := by
  have hb1 : 0 < ((1 : ℂ) - Complex.I * y).re := by simp
  have hb2 : 0 < ((2 : ℂ) - Complex.I * y).re := by simp
  have hi1 := integrableOn_rpow_exp hb1 (s := (5 / 2 : ℝ)) (by norm_num)
  have hi2 := integrableOn_rpow_exp hb2 (s := (5 / 2 : ℝ)) (by norm_num)
  have hpt : ∀ τ ∈ Ioi (0 : ℝ), ((τ ^ 3 : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) =
      ((π ^ 2 / 12 : ℝ) : ℂ) * (2 * (((τ ^ (5 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-(((1 : ℂ) - Complex.I * y) * τ))) -
        (((τ ^ (5 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (-(((2 : ℂ) - Complex.I * y) * τ)))) := by
    intro τ hτ
    have hτ0 : 0 < τ := hτ
    unfold farModelAmp
    have e1 : Complex.exp (-(((1 : ℂ) - Complex.I * y) * τ)) =
        Complex.exp (-(τ : ℂ)) * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    have e2 : Complex.exp (-(((2 : ℂ) - Complex.I * y) * τ)) =
        Complex.exp (-(2 * (τ : ℂ))) * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    have e3 : ((τ ^ (5 / 2 : ℝ) : ℝ) : ℂ) = ((τ ^ 3 : ℝ) : ℂ) * ((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_add hτ0]; norm_num
    rw [e1, e2, e3]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_sub (hi1.const_mul 2) hi2, integral_const_mul,
    integral_rpow_five_half_exp hb1, integral_rpow_five_half_exp hb2]
  ring


/-- `λ ↦ (λ - iy)⁻³ √(π/(λ - iy))`. -/
noncomputable def f7 (y lam : ℝ) : ℂ := ((((lam : ℂ) - Complex.I * y) ^ 3)⁻¹) * sqrtPiLam y lam

lemma hasDerivAt_f7 {y : ℝ} (hy : y ≠ 0) (lam : ℝ) :
    HasDerivAt (f7 y) (-(7 / 2 : ℂ) * sqrtPiLam y lam / ((lam : ℂ) - Complex.I * y) ^ 4) lam := by
  have hz : ((lam : ℂ) - Complex.I * y) ≠ 0 := fun h => hy (by
    have := congrArg Complex.im h; simpa using this)
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) - Complex.I * y) 1 lam := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := lam)).sub_const (Complex.I * y)
  have h3 : HasDerivAt (fun t : ℝ => (((t : ℂ) - Complex.I * y) ^ 3)⁻¹)
      (-(3 * ((lam : ℂ) - Complex.I * y) ^ 2 * 1) / (((lam : ℂ) - Complex.I * y) ^ 3) ^ 2) lam := by
    have := (h2.fun_pow 3).fun_inv (pow_ne_zero 3 hz)
    simpa using this
  have h4 := h3.mul (hasDerivAt_sqrtPiLam hy lam)
  refine HasDerivAt.congr_deriv h4 ?_
  field_simp
  ring

lemma norm_f7'_le {y : ℝ} (hy : 0 < y) (lam : ℝ) (hlam : 0 ≤ lam) :
    ‖-(7 / 2 : ℂ) * sqrtPiLam y lam / ((lam : ℂ) - Complex.I * y) ^ 4‖ ≤ (7 / 2) * Real.sqrt π * y ^ (-(9 / 2 : ℝ)) := by
  set z : ℂ := (lam : ℂ) - Complex.I * y with hz
  have hzy : y ≤ ‖z‖ := by
    have := Complex.abs_im_le_norm z
    simpa [hz, abs_of_pos hy] using this
  have hz0 : z ≠ 0 := fun h => by rw [h] at hzy; simp at hzy; linarith
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [norm_div, norm_mul, norm_pow]
  unfold sqrtPiLam
  rw [← hz, norm_sqrtPiDiv_of_ne hz0]
  have e : ‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ 4 = ‖z‖ ^ (-(9 / 2 : ℝ)) := by
    rw [div_eq_iff (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hzpos]; norm_num
  have h72 : ‖(-(7 / 2 : ℂ))‖ = 7 / 2 := by simp
  rw [h72]
  calc 7 / 2 * (Real.sqrt π * ‖z‖ ^ (-(1 / 2 : ℝ))) / ‖z‖ ^ 4
      = 7 / 2 * Real.sqrt π * (‖z‖ ^ (-(1 / 2 : ℝ)) / ‖z‖ ^ 4) := by ring
    _ = 7 / 2 * Real.sqrt π * ‖z‖ ^ (-(9 / 2 : ℝ)) := by rw [e]
    _ ≤ 7 / 2 * Real.sqrt π * y ^ (-(9 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy hzy (by norm_num)) (by positivity)

lemma f7_sub_le {y : ℝ} (hy : 0 < y) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖f7 y lam - f7 y 0‖ ≤ (7 / 2) * Real.sqrt π * y ^ (-(9 / 2 : ℝ)) * lam := by
  have hd : ∀ t ∈ Icc (0 : ℝ) lam, HasDerivWithinAt (f7 y) _ (Icc (0 : ℝ) lam) t := fun t _ =>
    (hasDerivAt_f7 hy.ne' t).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd (fun t ht => norm_f7'_le hy t ht.1)
    (convex_Icc (0 : ℝ) lam) (x := 0) (y := lam) ⟨le_rfl, hlam⟩ ⟨hlam, le_rfl⟩
  simpa [Real.norm_of_nonneg hlam, mul_comm] using h


lemma farModel_integrableOn (y : ℝ) :
    IntegrableOn (fun τ : ℝ => farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) (Ioi 0) := by
  have hb1 : 0 < ((1 : ℂ) - Complex.I * y).re := by simp
  have hb2 : 0 < ((2 : ℂ) - Complex.I * y).re := by simp
  have hi1 := integrableOn_cusp_exp hb1
  have hi2 := integrableOn_cusp_exp hb2
  refine IntegrableOn.congr_fun (((hi1.const_mul 2).sub hi2).const_mul (((π ^ 2 / 12 : ℝ)) : ℂ) : IntegrableOn _ (Ioi (0 : ℝ)) volume)
    (fun τ _ => ?_) measurableSet_Ioi
  unfold farModelAmp
  have e1 : Complex.exp (-(((1 : ℂ) - Complex.I * y) * τ)) =
      Complex.exp (-(τ : ℂ)) * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  have e2 : Complex.exp (-(((2 : ℂ) - Complex.I * y) * τ)) =
      Complex.exp (-(2 * (τ : ℂ))) * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  simp only [Pi.sub_apply]
  rw [e1, e2]
  push_cast
  ring

lemma farModel3_integrableOn (y : ℝ) :
    IntegrableOn (fun τ : ℝ => ((τ ^ 3 : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) (Ioi 0) := by
  have hb1 : 0 < ((1 : ℂ) - Complex.I * y).re := by simp
  have hb2 : 0 < ((2 : ℂ) - Complex.I * y).re := by simp
  have hi1 := integrableOn_rpow_exp hb1 (s := (5 / 2 : ℝ)) (by norm_num)
  have hi2 := integrableOn_rpow_exp hb2 (s := (5 / 2 : ℝ)) (by norm_num)
  refine IntegrableOn.congr_fun (((hi1.const_mul 2).sub hi2).const_mul (((π ^ 2 / 12 : ℝ)) : ℂ) : IntegrableOn _ (Ioi (0 : ℝ)) volume)
    (fun τ hτ => ?_) measurableSet_Ioi
  have hτ0 : 0 < τ := hτ
  unfold farModelAmp
  have e1 : Complex.exp (-(((1 : ℂ) - Complex.I * y) * τ)) =
      Complex.exp (-(τ : ℂ)) * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  have e2 : Complex.exp (-(((2 : ℂ) - Complex.I * y) * τ)) =
      Complex.exp (-(2 * (τ : ℂ))) * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  have e3 : ((τ ^ (5 / 2 : ℝ) : ℝ) : ℂ) = ((τ ^ 3 : ℝ) : ℂ) * ((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_add hτ0]; norm_num
  simp only [Pi.sub_apply]
  rw [e1, e2, e3]
  push_cast
  ring

/-- The cubic-corrected model amplitude `farModelAmp(τ) (1 - i (π²/36) c τ³)`. -/
noncomputable def farModelCubicAmp (c τ : ℝ) : ℂ :=
  farModelAmp τ * (1 - Complex.I * ((π ^ 2 / 36 * c * τ ^ 3 : ℝ) : ℂ))

/-- **The cubic model transform is the corrected cusp value.** -/
theorem farModelCubic_integral_close {c y : ℝ} (hy : 0 < y) :
    ‖(∫ τ in Ioi (0 : ℝ), farModelCubicAmp c τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) -
        ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / y) : ℂ)) *
          (1 - ((5 * π ^ 2 / 96 * c * y ^ (-3 : ℝ) : ℝ) : ℂ))‖ ≤
      (π ^ 2 / 16) * Real.sqrt π * y ^ (-(5 / 2 : ℝ)) +
        |c| * ((π ^ 2 / 36) * (π ^ 2 / 12) * (15 / 8) * (14 * Real.sqrt π) * y ^ (-(9 / 2 : ℝ))) := by
  set k : ℝ := π ^ 2 / 36 * c with hk
  have hpt : ∀ τ : ℝ, farModelCubicAmp c τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) =
      farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) -
        (Complex.I * (k : ℂ)) * (((τ ^ 3 : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) :=
    fun τ => by unfold farModelCubicAmp; simp only [hk]; push_cast; ring
  have hint : (∫ τ in Ioi (0 : ℝ), farModelCubicAmp c τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) =
      (∫ τ in Ioi (0 : ℝ), farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ))) -
        (Complex.I * (k : ℂ)) * ∫ τ in Ioi (0 : ℝ), ((τ ^ 3 : ℝ) : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) := by
    simp_rw [hpt]
    have h := integral_sub (farModel_integrableOn y) ((farModel3_integrableOn y).const_mul (Complex.I * (k : ℂ)))
    simp only [integral_const_mul] at h
    exact h
  rw [hint, farModel3_integral]
  have hs0 := sqrtPiDiv_pos hy
  have h0 := farModel_integral_sharp hy
  -- the cubic term
  have hd1 := f7_sub_le hy (lam := 1) zero_le_one
  have hd2 := f7_sub_le hy (lam := 2) (by norm_num)
  unfold f7 sqrtPiLam at hd1 hd2
  have e0 : sqrtPiDiv ((0 : ℝ) - Complex.I * y : ℂ) = sqrtPiDiv (-(Complex.I * (y : ℂ))) := by congr 1; push_cast; ring
  set s0 := sqrtPiDiv (-(Complex.I * (y : ℂ))) with hs0def
  set f1 := ((((1 : ℂ) - Complex.I * y) ^ 3)⁻¹) * sqrtPiDiv (1 - Complex.I * y) with hf1
  set f2 := ((((2 : ℂ) - Complex.I * y) ^ 3)⁻¹) * sqrtPiDiv (2 - Complex.I * y) with hf2
  set f0 := (((-(Complex.I * (y : ℂ))) ^ 3)⁻¹) * s0 with hf0
  have hd1' : ‖f1 - f0‖ ≤ (7 / 2) * Real.sqrt π * y ^ (-(9 / 2 : ℝ)) := by
    have := hd1
    simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_sub, mul_one] at this
    simpa [hf1, hf0, hs0def, one_mul] using this
  have hd2' : ‖f2 - f0‖ ≤ (7 / 2) * Real.sqrt π * y ^ (-(9 / 2 : ℝ)) * 2 := by
    have := hd2
    simp only [Complex.ofReal_ofNat, Complex.ofReal_zero, zero_sub] at this
    simpa [hf2, hf0, hs0def] using this
  have hcub : ‖(2 * f1 - f2) - f0‖ ≤ 14 * Real.sqrt π * y ^ (-(9 / 2 : ℝ)) := by
    have e : (2 * f1 - f2) - f0 = 2 * (f1 - f0) - (f2 - f0) := by ring
    rw [e]
    calc ‖2 * (f1 - f0) - (f2 - f0)‖ ≤ ‖2 * (f1 - f0)‖ + ‖f2 - f0‖ := norm_sub_le _ _
      _ = 2 * ‖f1 - f0‖ + ‖f2 - f0‖ := by rw [norm_mul]; simp
      _ ≤ 2 * ((7 / 2) * Real.sqrt π * y ^ (-(9 / 2 : ℝ))) + (7 / 2) * Real.sqrt π * y ^ (-(9 / 2 : ℝ)) * 2 := by
          gcongr
      _ = 14 * Real.sqrt π * y ^ (-(9 / 2 : ℝ)) := by ring
  have hy3 : (y ^ (-3 : ℝ) : ℝ) = (y ^ 3)⁻¹ := by
    rw [Real.rpow_neg hy.le, ← Real.rpow_natCast]; norm_num
  have hf0' : f0 = -Complex.I * ((y ^ (-3 : ℝ) : ℝ) : ℂ) * s0 := by
    rw [hf0, hy3]
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  set T0 := ∫ τ in Ioi (0 : ℝ), farModelAmp τ * Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ)) with hT0
  have hmain : T0 - (Complex.I * (k : ℂ)) * (((π ^ 2 / 12 : ℝ) : ℂ) * ((15 / 8 : ℂ) * (2 * f1 - f2))) -
      ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / y) : ℂ)) *
        (1 - ((5 * π ^ 2 / 96 * c * y ^ (-3 : ℝ) : ℝ) : ℂ)) =
      (T0 - ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / y) : ℂ))) -
      (Complex.I * (k : ℂ)) * (((π ^ 2 / 12 : ℝ) : ℂ) * ((15 / 8 : ℂ) * ((2 * f1 - f2) - f0))) := by
    rw [← hs0]
    rw [show f0 = -Complex.I * ((y ^ (-3 : ℝ) : ℝ) : ℂ) * s0 from hf0']
    simp only [hk]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    first | done | ring
  rw [hmain]
  refine (norm_sub_le _ _).trans ?_
  refine add_le_add h0 ?_
  have hk' : ‖(k : ℂ)‖ = π ^ 2 / 36 * |c| := by
    rw [Complex.norm_real, hk, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π ^ 2 / 36)]
  have hpi : ‖((π ^ 2 / 12 : ℝ) : ℂ)‖ = π ^ 2 / 12 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h158 : ‖(15 / 8 : ℂ)‖ = 15 / 8 := by simp
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hk', hpi, h158]
  calc π ^ 2 / 36 * |c| * (π ^ 2 / 12 * (15 / 8 * ‖2 * f1 - f2 - f0‖)) ≤
      π ^ 2 / 36 * |c| * (π ^ 2 / 12 * (15 / 8 * (14 * Real.sqrt π * y ^ (-(9 / 2 : ℝ))))) := by gcongr
    _ = _ := by ring

/-- info: 'FormalResearch.SignUncertainty.farModelCubic_integral_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farModelCubic_integral_close

end FormalResearch.SignUncertainty
