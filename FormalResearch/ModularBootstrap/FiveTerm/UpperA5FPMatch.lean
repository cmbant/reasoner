module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurent

/-! # A5 step R2 (abstract): matching a finite part against a primitive with odd-Laurent tip

Let `ρ` be the Airy density, `Π = windowAffinePrimitive A0 A1` (so `airyWindowFinitePart Au A0 A1 W = Π(W) + ∫_0^W (Au - A0 - A1 v) ρ`),
`T` a primitive on `(0, W]` with `T = H0 w^{-3/2} + H1 w^{-1/2} + O(w^{1/2})`, `Φ` a continuous density.  Suppose the pointwise defect
`m = Au ρ + k Φ w^{-1/2} - T'` satisfies `|m - c1 w^{-5/2} - c2 w^{-3/2}| ≤ ε(w)` with `ε` integrable.  Then
`|Fp(W) + ∫_0^W kΦ w^{-1/2} - T(W) + (2/3) c1 W^{-3/2} + 2 c2 W^{-1/2}| ≤ ∫_0^W ε`,
where `c1 = A0 b + (3/2) H0`, `c2 = A0 a + A1 b + (1/2) H1`, `a = 1/(2π)`, `b = (-z_1)/(2π)`.
The `s → 0` terms cancel exactly (no constant term in `T`: this is where the odd-Laurent structure enters).
Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMatch

open UpperA5WindowAiry UpperA5WindowFinitePart UpperA5FPRho FormalResearch.Special

/-- The defect function `D` whose derivative is the pointwise defect. -/
noncomputable def Dfun (Au Φ T : ℝ → ℝ) (A0 A1 H0 H1 k : ℝ) (w : ℝ) : ℝ :=
  windowAffinePrimitive A0 A1 w + (∫ v in (0 : ℝ)..w, (Au v - A0 - A1 * v) * airyWindowDensity v) +
    (∫ v in (0 : ℝ)..w, k * Φ v * v ^ (-(1 / 2) : ℝ)) - T w +
    2 / 3 * (A0 * ((-airyZero 1) / (2 * π)) + 3 / 2 * H0) * w ^ (-(3 / 2) : ℝ) +
    2 * (A0 * (1 / (2 * π)) + A1 * ((-airyZero 1) / (2 * π)) + 1 / 2 * H1) * w ^ (-(1 / 2) : ℝ)

theorem fp_matching {Au Φ T T' ε : ℝ → ℝ} {A0 A1 H0 H1 k W MT Bq : ℝ} (hW : 0 < W)
    (hAu : Continuous Au) (hΦ : Continuous Φ)
    (hAq : ∀ v ∈ Icc (0 : ℝ) 1, |Au v - A0 - A1 * v| ≤ Bq * v ^ 2)
    (hT : ∀ w ∈ Ioc 0 W, HasDerivAt T (T' w) w) (hT'c : ContinuousOn T' (Ioc 0 W))
    (hTL : ∀ w ∈ Ioc (0 : ℝ) 1, |T w - H0 * w ^ (-(3 / 2) : ℝ) - H1 * w ^ (-(1 / 2) : ℝ)| ≤ MT * w ^ (1 / 2 : ℝ))
    (hn : ∀ w ∈ Ioc 0 W, |Au w * airyWindowDensity w + k * Φ w * w ^ (-(1 / 2) : ℝ) - T' w -
        (A0 * ((-airyZero 1) / (2 * π)) + 3 / 2 * H0) * w ^ (-(5 / 2) : ℝ) -
        (A0 * (1 / (2 * π)) + A1 * ((-airyZero 1) / (2 * π)) + 1 / 2 * H1) * w ^ (-(3 / 2) : ℝ)| ≤ ε w)
    (hε : IntervalIntegrable ε volume 0 W) :
    |airyWindowFinitePart Au A0 A1 W + (∫ v in (0 : ℝ)..W, k * Φ v * v ^ (-(1 / 2) : ℝ)) - T W +
        2 / 3 * (A0 * ((-airyZero 1) / (2 * π)) + 3 / 2 * H0) * W ^ (-(3 / 2) : ℝ) +
        2 * (A0 * (1 / (2 * π)) + A1 * ((-airyZero 1) / (2 * π)) + 1 / 2 * H1) * W ^ (-(1 / 2) : ℝ)| ≤
      ∫ v in (0 : ℝ)..W, ε v := by
  have hrho_cont : ContinuousOn airyWindowDensity (Ioi 0) := fun v hv =>
    (rho_hasDerivAt (x := v) hv).continuousAt.continuousWithinAt
  have hrp : ∀ p : ℝ, ContinuousOn (fun v : ℝ => v ^ p) (Ioi 0) := fun p v hv =>
    (Real.continuousAt_rpow_const v p (Or.inl (ne_of_gt hv))).continuousWithinAt
  set F1 : ℝ → ℝ := fun v => (Au v - A0 - A1 * v) * airyWindowDensity v with hF1
  set F2 : ℝ → ℝ := fun v => k * Φ v * v ^ (-(1 / 2) : ℝ) with hF2
  have hF1c : ContinuousOn F1 (Ioi 0) :=
    (((hAu.sub continuous_const).sub (continuous_const.mul continuous_id)).continuousOn).mul hrho_cont
  have hF2c : ContinuousOn F2 (Ioi 0) :=
    ((continuous_const.mul hΦ).continuousOn).mul (hrp _)
  have hF1i : ∀ w : ℝ, 0 ≤ w → IntervalIntegrable F1 volume 0 w := by
    intro w hw
    have h1 : IntervalIntegrable F1 volume 0 (min w 1) := by
      refine dens_quad_integrable (le_min hw zero_le_one)
        ((hAu.sub continuous_const |>.sub (continuous_const.mul continuous_id)).continuousOn)
        (fun v hv => hAq v ⟨hv.1, hv.2.trans (min_le_right _ _)⟩)
    rcases le_total w 1 with h | h
    · rwa [min_eq_left h] at h1
    · rw [min_eq_right h] at h1
      refine h1.trans ?_
      exact (hF1c.mono (fun v hv => lt_of_lt_of_le one_pos (by rw [uIcc_of_le h] at hv; exact hv.1))).intervalIntegrable
  have hF2i : ∀ w : ℝ, IntervalIntegrable F2 volume 0 w := fun w =>
    (intervalIntegral.intervalIntegrable_rpow' (r := (-(1 / 2) : ℝ)) (a := 0) (b := w) (by norm_num)).continuousOn_mul
      ((continuous_const.mul hΦ).continuousOn)
  set c1 : ℝ := A0 * ((-airyZero 1) / (2 * π)) + 3 / 2 * H0 with hc1
  set c2 : ℝ := A0 * (1 / (2 * π)) + A1 * ((-airyZero 1) / (2 * π)) + 1 / 2 * H1 with hc2
  set n : ℝ → ℝ := fun w => Au w * airyWindowDensity w + k * Φ w * w ^ (-(1 / 2) : ℝ) - T' w -
    c1 * w ^ (-(5 / 2) : ℝ) - c2 * w ^ (-(3 / 2) : ℝ) with hn_def
  set D : ℝ → ℝ := Dfun Au Φ T A0 A1 H0 H1 k with hD
  have hDd : ∀ w ∈ Ioc 0 W, HasDerivAt D (n w) w := by
    intro w hw
    have hw0 : 0 < w := hw.1
    have hI1 : HasDerivAt (fun x => ∫ v in (0 : ℝ)..x, F1 v) (F1 w) w :=
      intervalIntegral.integral_hasDerivAt_right (hF1i w hw0.le)
        ((hF1c.stronglyMeasurableAtFilter isOpen_Ioi) w hw0) (hF1c.continuousAt (Ioi_mem_nhds hw0))
    have hI2 : HasDerivAt (fun x => ∫ v in (0 : ℝ)..x, F2 v) (F2 w) w :=
      intervalIntegral.integral_hasDerivAt_right (hF2i w)
        ((hF2c.stronglyMeasurableAtFilter isOpen_Ioi) w hw0) (hF2c.continuousAt (Ioi_mem_nhds hw0))
    have hp3 := (Real.hasDerivAt_rpow_const (x := w) (p := (-(3 / 2) : ℝ)) (Or.inl hw0.ne')).const_mul (2 / 3 * c1)
    have hp1 := (Real.hasDerivAt_rpow_const (x := w) (p := (-(1 / 2) : ℝ)) (Or.inl hw0.ne')).const_mul (2 * c2)
    have hall := ((((affinePrim_hasDerivAt A0 A1 hw0).add hI1).add hI2).sub (hT w hw)).add hp3 |>.add hp1
    refine (hall.congr_deriv ?_)
    simp only [hn_def, hF1, hF2, show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num,
      show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num]
    ring
  have hnc : ContinuousOn n (Ioc 0 W) := by
    have h1 : ContinuousOn (fun w => Au w * airyWindowDensity w) (Ioc 0 W) :=
      (hAu.continuousOn.mono (subset_univ _)).mul
        (hrho_cont.mono (fun v hv => hv.1))
    have h2 : ContinuousOn F2 (Ioc 0 W) := hF2c.mono (fun v hv => hv.1)
    have h3 : ContinuousOn (fun w : ℝ => w ^ (-(5 / 2) : ℝ)) (Ioc 0 W) := (hrp _).mono (fun v hv => hv.1)
    have h4 : ContinuousOn (fun w : ℝ => w ^ (-(3 / 2) : ℝ)) (Ioc 0 W) := (hrp _).mono (fun v hv => hv.1)
    exact ((h1.add h2).sub hT'c |>.sub (continuousOn_const.mul h3)).sub (continuousOn_const.mul h4)
  have hεnn : ∀ w ∈ Ioc 0 W, 0 ≤ ε w := fun w hw => (abs_nonneg _).trans (hn w hw)
  -- the increment bound
  have hinc : ∀ s ∈ Ioo 0 W, |D W - D s| ≤ ∫ v in (0 : ℝ)..W, ε v := by
    intro s hs
    have hsW : s ≤ W := hs.2.le
    have hsub : Icc s W ⊆ Ioc 0 W := fun v hv => ⟨lt_of_lt_of_le hs.1 hv.1, hv.2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := D) (f' := n) (a := s) (b := W)
      (fun x hx => hDd x (hsub (by rwa [uIcc_of_le hsW] at hx)))
      ((hnc.mono hsub).intervalIntegrable_of_Icc hsW)
    rw [← hftc]
    have h1 : ‖∫ v in s..W, n v‖ ≤ ∫ v in s..W, ε v :=
      intervalIntegral.norm_integral_le_of_norm_le hsW
        (Filter.Eventually.of_forall (fun v hv => by
          rw [Real.norm_eq_abs]; exact hn v ⟨lt_trans hs.1 hv.1, hv.2⟩))
        (hε.mono_set (by rw [uIcc_of_le hsW, uIcc_of_le hW.le]; exact Icc_subset_Icc hs.1.le le_rfl))
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    exact intervalIntegral.integral_mono_interval hs.1.le hsW le_rfl
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun v hv => hεnn v hv)) hε
  -- the limit at 0
  have hlim : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have hI1c : Tendsto (fun x => ∫ v in (0 : ℝ)..x, F1 v) (𝓝[>] 0) (𝓝 0) := by
      have hc := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1)
        (f := F1) (μ := volume) (by
          have := (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one' ℝ)).1 (hF1i 1 zero_le_one)
          simpa [uIcc_of_le (zero_le_one' ℝ)] using this)
      have h0 : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := left_mem_uIcc
      have := (hc 0 h0).tendsto
      simp only [intervalIntegral.integral_same] at this
      refine this.mono_left (nhdsWithin_le_of_mem ?_)
      rw [uIcc_of_le (zero_le_one' ℝ)]
      exact Icc_mem_nhdsGT zero_lt_one
    have hI2c : Tendsto (fun x => ∫ v in (0 : ℝ)..x, F2 v) (𝓝[>] 0) (𝓝 0) := by
      have hc := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1)
        (f := F2) (μ := volume) (by
          have := (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one' ℝ)).1 (hF2i 1)
          simpa [uIcc_of_le (zero_le_one' ℝ)] using this)
      have h0 : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := left_mem_uIcc
      have := (hc 0 h0).tendsto
      simp only [intervalIntegral.integral_same] at this
      refine this.mono_left (nhdsWithin_le_of_mem ?_)
      rw [uIcc_of_le (zero_le_one' ℝ)]
      exact Icc_mem_nhdsGT zero_lt_one
    have hsq : Tendsto (fun x : ℝ => A1 / π * √x) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => A1 / π * √x) := continuous_const.mul Real.continuous_sqrt
      have := hc.tendsto (0 : ℝ)
      simp only [Real.sqrt_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hRT : Tendsto (fun x : ℝ => T x - H0 * x ^ (-(3 / 2) : ℝ) - H1 * x ^ (-(1 / 2) : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x : ℝ => MT * x ^ (1 / 2 : ℝ)) ?_ ?_
      · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
        rw [Real.norm_eq_abs]; exact hTL x hx
      · have : Tendsto (fun x : ℝ => MT * x ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 (MT * (0 : ℝ) ^ (1 / 2 : ℝ))) :=
          ((continuous_const (y := MT)).mul (Real.continuous_rpow_const (by norm_num))).tendsto 0
        rw [Real.zero_rpow (by norm_num), mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
    have hsum := ((hsq.sub hRT).add hI1c).add hI2c
    simp only [sub_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (0 : ℝ) < x := hx
    simp only [hD, Dfun, windowAffinePrimitive, hF1, hF2]
    ring
  have hfin : Tendsto (fun x => |D W - D x|) (𝓝[>] 0) (𝓝 |D W - 0|) :=
    (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hlim)
  have hle : |D W - 0| ≤ ∫ v in (0 : ℝ)..W, ε v :=
    le_of_tendsto hfin (by filter_upwards [Ioo_mem_nhdsGT hW] with x hx using hinc x hx)
  have hDW : D W = airyWindowFinitePart Au A0 A1 W + (∫ v in (0 : ℝ)..W, k * Φ v * v ^ (-(1 / 2) : ℝ)) - T W +
        2 / 3 * (A0 * ((-airyZero 1) / (2 * π)) + 3 / 2 * H0) * W ^ (-(3 / 2) : ℝ) +
        2 * (A0 * (1 / (2 * π)) + A1 * ((-airyZero 1) / (2 * π)) + 1 / 2 * H1) * W ^ (-(1 / 2) : ℝ) := by
    simp only [hD, Dfun, airyWindowFinitePart, windowAffinePrimitive]
  rw [sub_zero, hDW] at hle
  exact hle

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMatch.fp_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fp_matching

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMatch
