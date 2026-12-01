module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift2

/-! # A5 step (4a-ii): the integral part of the origin shift

`Hyp.integral_part`: `∫_0^W uAmp ρ - ∫_0^{φ W} remA ρ` is `O(B + B e0 W^{1/2} + (B δ1 + (|A1|+B) δ2) W^{3/2})`.
Near region `[0,1]`: both integrals are `O(B)` by the quadratic bounds.  Far region `[1,W]`: substitute `v = φ(w)`
in the hat integral and use the pointwise bound `Hyp.far_pt`.
Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift

open UpperA5WindowAiry UpperA5WindowFinitePart UpperA5FPRho UpperDesign FormalResearch.Special

theorem rho_continuousAt {v : ℝ} (hv : 0 < v) : ContinuousAt airyWindowDensity v := by
  unfold airyWindowDensity
  exact ((Real.continuousAt_rpow_const v _ (Or.inl hv.ne')).const_mul _).add
    ((Real.continuousAt_rpow_const v _ (Or.inl hv.ne')).const_mul _)

noncomputable def Ki : ℝ := 3 * nearConst + 2 * Kp

theorem Ki_nonneg : 0 ≤ Ki := by
  have := nearConst_nonneg; have := Kp_nonneg; unfold Ki; positivity

section
variable {A e : ℝ → ℝ} {W B δ1 δ2 e0 : ℝ}

theorem Hyp.contRem (H : Hyp A e W B δ1 δ2 e0) : Continuous (remA A) :=
  (H.diffA.continuous.sub continuous_const).sub (continuous_const.mul continuous_id)

theorem Hyp.contU (H : Hyp A e W B δ1 δ2 e0) : Continuous (uAmp A e) := by
  have hc : Continuous (shiftF A e) := H.contDiff_shiftF.continuous
  exact (hc.sub continuous_const).sub (continuous_const.mul continuous_id)

theorem Hyp.integral_part (H : Hyp A e W B δ1 δ2 e0) :
    |(∫ w in (0 : ℝ)..W, uAmp A e w * airyWindowDensity w) -
        ∫ v in (0 : ℝ)..(W + e W), remA A v * airyWindowDensity v| ≤
      Ki * (B + B * e0 * W ^ (1 / 2 : ℝ) +
        (B * δ1 + (|deriv A 0| + B) * δ2) * W ^ (3 / 2 : ℝ)) := by
  have hW := H.hW
  have hB := H.hB; have he0 := H.he0; have hδ1 := H.hδ1; have hδ2 := H.hδ2
  have hW0 : 0 < W := by linarith only [hW]
  have hW1 : 1 ≤ W := by linarith only [hW]
  -- φ facts
  obtain ⟨hW_e, -, -⟩ := H.heb W ⟨hW0.le, le_rfl⟩
  obtain ⟨h1_e, -, -⟩ := H.heb 1 ⟨zero_le_one, hW1⟩
  have hWa := abs_le.mp hW_e
  have h1a := abs_le.mp h1_e
  have hφ1_lo : 3 / 4 ≤ 1 + e 1 := by linarith only [h1a.1, H.he0']
  have hφ1_hi : 1 + e 1 ≤ 5 / 4 := by linarith only [h1a.2, H.he0']
  -- monotonicity: φ 1 ≤ φ W
  have hmono : 1 + e 1 ≤ W + e W := by
    have := (convex_Icc (0 : ℝ) W).norm_image_sub_le_of_norm_deriv_le (f := e) (C := δ1)
      (fun z _ => H.diffe z) (fun z hz => by rw [Real.norm_eq_abs]; exact (H.heb z hz).2.1)
      (x := 1) (y := W) ⟨zero_le_one, hW1⟩ ⟨hW0.le, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    have h3 := abs_le.mp this
    have : |W - 1| = W - 1 := abs_of_nonneg (by linarith only [hW1])
    rw [this] at h3
    nlinarith only [h3.1, H.hδ1', hW1]
  -- near region bounds
  have hnear_u : |∫ w in (0 : ℝ)..1, uAmp A e w * airyWindowDensity w| ≤
      (2 * B + (|deriv A 0| + 2 * B) * δ2) * nearConst := by
    refine dens_quad_bound zero_le_one (by norm_num) (by positivity) H.contU.continuousOn
      fun v hv => H.near_bd hv
  have hrem_bd : ∀ v ∈ Icc (0 : ℝ) (1 + e 1), |remA A v| ≤ B * v ^ 2 := fun v hv =>
    (H.rem_bd ⟨by linarith only [hv.1], by linarith only [hv.2, hφ1_hi, hW]⟩).2
  have hnear_h : |∫ v in (0 : ℝ)..(1 + e 1), remA A v * airyWindowDensity v| ≤ B * nearConst :=
    dens_quad_bound (by linarith only [hφ1_lo]) (by linarith only [hφ1_hi]) hB H.contRem.continuousOn hrem_bd
  -- integrability
  have hint_u0 : IntervalIntegrable (fun w => uAmp A e w * airyWindowDensity w) volume 0 1 :=
    dens_quad_integrable zero_le_one H.contU.continuousOn fun v hv => H.near_bd hv
  have hcont_rho : ∀ a b : ℝ, 0 < a → ContinuousOn airyWindowDensity (uIcc a b) → True := fun _ _ _ _ => trivial
  have hρc : ∀ a b : ℝ, 0 < a → a ≤ b → ContinuousOn airyWindowDensity (Icc a b) := fun a b ha _ v hv =>
    (rho_continuousAt (ha.trans_le hv.1)).continuousWithinAt
  have hint_u1 : IntervalIntegrable (fun w => uAmp A e w * airyWindowDensity w) volume 1 W :=
    ((H.contU.continuousOn).mul (hρc 1 W zero_lt_one hW1)).intervalIntegrable_of_Icc hW1
  have hint_h0 : IntervalIntegrable (fun v => remA A v * airyWindowDensity v) volume 0 (1 + e 1) :=
    dens_quad_integrable (by linarith only [hφ1_lo]) H.contRem.continuousOn hrem_bd
  have hint_h1 : IntervalIntegrable (fun v => remA A v * airyWindowDensity v) volume (1 + e 1) (W + e W) :=
    ((H.contRem.continuousOn).mul (hρc (1 + e 1) (W + e W) (by linarith only [hφ1_lo]) hmono)).intervalIntegrable_of_Icc hmono
  -- substitution
  have hsub : ∫ x in (1 : ℝ)..W, remA A (x + e x) * airyWindowDensity (x + e x) * (1 + deriv e x) =
      ∫ v in (1 + e 1)..(W + e W), remA A v * airyWindowDensity v := by
    have := intervalIntegral.integral_comp_mul_deriv' (a := 1) (b := W) (f := fun x => x + e x)
      (f' := fun x => 1 + deriv e x) (g := fun v => remA A v * airyWindowDensity v)
      (fun x _ => (hasDerivAt_id x).add (H.diffe x).hasDerivAt)
      ((continuous_const.add H.conte').continuousOn)
      (by
        rintro v ⟨x, hx, rfl⟩
        rw [uIcc_of_le hW1] at hx
        have := abs_le.mp (H.heb x ⟨by linarith only [hx.1], hx.2⟩).1
        have hpos : 0 < x + e x := by linarith only [this.1, hx.1, H.he0']
        exact (H.contRem.continuousAt.mul (rho_continuousAt hpos)).continuousWithinAt)
    simpa using this
  have hint_c : IntervalIntegrable
      (fun x => remA A (x + e x) * airyWindowDensity (x + e x) * (1 + deriv e x)) volume 1 W := by
    refine ContinuousOn.intervalIntegrable_of_Icc hW1 ?_
    intro x hx
    have := abs_le.mp (H.heb x ⟨by linarith only [hx.1], hx.2⟩).1
    have hpos : 0 < x + e x := by linarith only [this.1, hx.1, H.he0']
    have hc1 : ContinuousAt (fun x => remA A (x + e x)) x :=
      H.contRem.continuousAt.comp (continuous_id.add H.diffe.continuous).continuousAt
    have hc2 : ContinuousAt (fun x => airyWindowDensity (x + e x)) x :=
      ContinuousAt.comp_of_eq (rho_continuousAt hpos) (continuous_id.add H.diffe.continuous).continuousAt rfl
    exact ((hc1.mul hc2).mul (continuous_const.add H.conte').continuousAt).continuousWithinAt
  -- far region
  set bnd : ℝ → ℝ := fun w => Kp * (B * e0 * w ^ (-(1 / 2) : ℝ) +
    (B * δ1 + (|deriv A 0| + B) * δ2) * w ^ (1 / 2 : ℝ)) with hbnd
  have hbnd_int : IntervalIntegrable bnd volume 1 W :=
    (((intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num)).const_mul (B * e0)).add
      ((intervalIntegral.intervalIntegrable_rpow' (r := 1 / 2) (by norm_num)).const_mul
        (B * δ1 + (|deriv A 0| + B) * δ2))).const_mul Kp
  have hfar : |∫ x in (1 : ℝ)..W, (uAmp A e x * airyWindowDensity x -
        remA A (x + e x) * airyWindowDensity (x + e x) * (1 + deriv e x))| ≤ ∫ x in (1 : ℝ)..W, bnd x := by
    refine (intervalIntegral.abs_integral_le_integral_abs hW1).trans ?_
    exact intervalIntegral.integral_mono_on hW1 (hint_u1.sub hint_c).abs hbnd_int
      fun x hx => H.far_pt hx
  have hbnd_val : ∫ x in (1 : ℝ)..W, bnd x ≤
      Kp * (B * e0 * (2 * W ^ (1 / 2 : ℝ)) + (B * δ1 + (|deriv A 0| + B) * δ2) * W ^ (3 / 2 : ℝ)) := by
    have i1 := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := W) (r := -(1 / 2)) (by norm_num))
    have i2 := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := W) (r := 1 / 2) (by norm_num))
    simp only [hbnd]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ Kp_nonneg
    have a1 := int_rpow_half hW1
    have a2 := int_rpow_threehalf hW1
    have hc : 0 ≤ B * δ1 + (|deriv A 0| + B) * δ2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left a1 (mul_nonneg hB he0), mul_le_mul_of_nonneg_left a2 hc]
  -- decomposition
  have hdec : (∫ w in (0 : ℝ)..W, uAmp A e w * airyWindowDensity w) -
      ∫ v in (0 : ℝ)..(W + e W), remA A v * airyWindowDensity v =
      ((∫ w in (0 : ℝ)..1, uAmp A e w * airyWindowDensity w) -
        ∫ v in (0 : ℝ)..(1 + e 1), remA A v * airyWindowDensity v) +
      ∫ x in (1 : ℝ)..W, (uAmp A e x * airyWindowDensity x -
        remA A (x + e x) * airyWindowDensity (x + e x) * (1 + deriv e x)) := by
    rw [intervalIntegral.integral_sub hint_u1 hint_c, hsub,
      ← integral_add_adjacent_intervals hint_u0 hint_u1,
      ← integral_add_adjacent_intervals hint_h0 hint_h1]
    ring
  rw [hdec]
  have W32 : 1 ≤ W ^ (3 / 2 : ℝ) := Real.one_le_rpow hW1 (by norm_num)
  have hnc := nearConst_nonneg
  have hKp := Kp_nonneg
  have hA1 := abs_nonneg (deriv A 0)
  have e1 : 0 ≤ B * e0 * W ^ (1 / 2 : ℝ) := by
    have := Real.rpow_nonneg hW0.le (1 / 2 : ℝ); positivity
  have e2 : 0 ≤ (B * δ1 + (|deriv A 0| + B) * δ2) * W ^ (3 / 2 : ℝ) := by positivity
  have e3 : (|deriv A 0| + 2 * B) * δ2 ≤ 2 * ((|deriv A 0| + B) * δ2 * W ^ (3 / 2 : ℝ)) := by
    have : (|deriv A 0| + B) * δ2 ≤ (|deriv A 0| + B) * δ2 * W ^ (3 / 2 : ℝ) := by
      have := mul_nonneg (add_nonneg hA1 hB) hδ2
      nlinarith only [this, W32]
    nlinarith only [this, mul_nonneg hB hδ2, mul_nonneg hA1 hδ2, mul_nonneg (add_nonneg hA1 hB) hδ2]
  have e4 : (|deriv A 0| + B) * δ2 * W ^ (3 / 2 : ℝ) ≤ (B * δ1 + (|deriv A 0| + B) * δ2) * W ^ (3 / 2 : ℝ) := by
    have := mul_nonneg hB hδ1
    nlinarith only [this, Real.rpow_nonneg hW0.le (3 / 2 : ℝ)]
  refine (abs_add_le _ _).trans ?_
  have hsub_abs := abs_sub (∫ w in (0 : ℝ)..1, uAmp A e w * airyWindowDensity w)
    (∫ v in (0 : ℝ)..(1 + e 1), remA A v * airyWindowDensity v)
  unfold Ki
  have hm1 := mul_le_mul_of_nonneg_right
    (show (2 * B + (|deriv A 0| + 2 * B) * δ2) ≤ 2 * B + 2 * ((|deriv A 0| + B) * δ2 * W ^ (3 / 2 : ℝ)) by
      linarith only [e3]) hnc
  nlinarith only [hsub_abs, hnear_u, hnear_h, hfar, hbnd_val, hm1, e1, e2, e4, hnc, hKp, hB,
    mul_nonneg hKp e1, mul_nonneg hKp e2, mul_nonneg hnc hB, mul_nonneg hnc e2]

end

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift.Hyp.integral_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hyp.integral_part

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift
