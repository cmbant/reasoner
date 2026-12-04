module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10Envelope

/-!
# The unshifted geometric amplitude and its jet

The signed slit square determines the geometric factor and the derivative
of the Langer Jacobian. All branch choices have positive real arguments
at the tip.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE10

open UpperE0 UpperDesign OuterStrip FormalResearch.ModularBootstrap.Upper.Ramped

private lemma tipSlitSquareJet :
    tipSlitSquare 0 = 0 ∧ deriv tipSlitSquare 0 = (slitY : ℂ) ∧
      deriv (deriv tipSlitSquare) 0 = (2 * (slitY * slitB : ℝ) : ℂ) := by
  have hYa : AnalyticAt ℂ psiBase.Y0 0 :=
    psiBase.hY0_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self psiBase.hrY_pos))
  have hcomb : deriv tipSlitSquare =ᶠ[𝓝 (0 : ℂ)]
      fun z => psiBase.Y0 z + z * deriv psiBase.Y0 z := by
    filter_upwards [hYa.eventually_analyticAt] with z hz
    have h : HasDerivAt tipSlitSquare
        (1 * psiBase.Y0 z + z * deriv psiBase.Y0 z) z :=
      (hasDerivAt_id z).mul hz.differentiableAt.hasDerivAt
    simpa only [one_mul] using h.deriv
  have h1 : deriv tipSlitSquare 0 = (slitY : ℂ) := by
    rw [hcomb.eq_of_nhds, zero_mul, add_zero, psiBase.hY0_0]
  have h2 := hYa.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id (0 : ℂ)).mul hYa.deriv.differentiableAt.hasDerivAt)
  refine ⟨zero_mul _, h1, ?_⟩
  rw [hcomb.deriv_eq]
  change deriv (psiBase.Y0 + id * deriv psiBase.Y0) 0 = _
  rw [h2.deriv, id_eq, zero_mul, one_mul, add_zero, psiBase.hd_Y0]
  ring

/-- The linear and quadratic Jacobian data at the turning point. -/
theorem tipChartSecond :
    deriv tipChartX 0 = 1 ∧
      deriv (deriv tipChartX) 0 = ((2 * (slitB - slitY) : ℝ) : ℂ) := by
  obtain ⟨r, hr, -, hX, hX0, hx, hq⟩ := tipChart
  have hn : ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 hr
  have hXa := hX.analyticAt hn
  have hX1 : deriv tipChartX 0 = 1 := by
    have ht : |langerTau xiStar| < r := by simpa only [langerTau_xiStar, abs_zero] using hr
    simpa only [langerTau_xiStar, Complex.ofReal_zero, deriv_langerTau_xiStar, inv_one,
      Complex.ofReal_one] using (hx xiStar xiStar_pos ht).2
  refine ⟨hX1, ?_⟩
  let C : ℂ → ℂ := fun z => Complex.cosh ((π : ℂ) * tipChartX z)
  let S : ℂ → ℂ := fun z => Complex.sinh ((π : ℂ) * tipChartX z)
  let q := tipSlitSquare
  let b : ℂ := (√2 : ℝ)
  have hC0 : C 0 = b := by
    change Complex.cosh ((π : ℂ) * tipChartX 0) = b
    rw [hX0, ofReal_cosh_pi, cosh_pi_xiStar]
  have hS0 : S 0 = 1 := by
    change Complex.sinh ((π : ℂ) * tipChartX 0) = 1
    rw [hX0, ← Complex.ofReal_mul, ← Complex.ofReal_sinh, sinh_pi_mul_xiStar, Complex.ofReal_one]
  obtain ⟨hq0, hq1, hq2⟩ := tipSlitSquareJet
  change q 0 = 0 at hq0
  change deriv q 0 = (slitY : ℂ) at hq1
  change deriv (deriv q) 0 = (2 * (slitY * slitB : ℝ) : ℂ) at hq2
  have hqa : AnalyticAt ℂ q 0 :=
    analyticAt_id.mul (psiBase.hY0_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self psiBase.hrY_pos)))
  have hbn : b ≠ 0 := by
    change ((√2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hb2 : b ^ 2 = 2 := by
    change ((√2 : ℝ) : ℂ) ^ 2 = 2
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hCD : deriv C =ᶠ[𝓝 (0 : ℂ)] fun z => S z * (π : ℂ) * deriv tipChartX z := by
    filter_upwards [hXa.eventually_analyticAt] with z hz
    have h := (Complex.hasDerivAt_cosh ((π : ℂ) * tipChartX z)).comp z
      (hz.differentiableAt.hasDerivAt.const_mul (π : ℂ))
    have h' : HasDerivAt C (S z * ((π : ℂ) * deriv tipChartX z)) z := h
    rw [h'.deriv, mul_assoc]
  have hSd : HasDerivAt S (b * (π : ℂ)) 0 := by
    have h := (Complex.hasDerivAt_sinh ((π : ℂ) * tipChartX 0)).comp 0
      (hXa.differentiableAt.hasDerivAt.const_mul (π : ℂ))
    have h' : HasDerivAt S (C 0 * ((π : ℂ) * deriv tipChartX 0)) 0 := h
    rwa [hC0, hX1, mul_one] at h'
  have hC2 : deriv (deriv C) 0 = b * (π : ℂ) ^ 2 + (π : ℂ) * deriv (deriv tipChartX) 0 := by
    rw [hCD.deriv_eq]
    have h := (hSd.mul_const (π : ℂ)).mul hXa.deriv.differentiableAt.hasDerivAt
    have hd : HasDerivAt (fun z => S z * (π : ℂ) * deriv tipChartX z) _ 0 := h
    rw [hd.deriv, hX1, hS0]
    ring
  have hfrac : C =ᶠ[𝓝 (0 : ℂ)] fun z => b * (1 + q z) / (1 - q z) := by
    have hnz₁ : ∀ᶠ z : ℂ in 𝓝 0, C z + b ≠ 0 := by
      have hcb : ContinuousAt (fun z => C z + b) 0 :=
        ((analyticAt_cosh.comp (analyticAt_const.mul hXa)).add analyticAt_const).continuousAt
      have h0 : C 0 + b ≠ 0 := by
        rw [hC0, ← two_mul]
        exact mul_ne_zero (by norm_num) hbn
      exact hcb.eventually (isOpen_ne.mem_nhds h0)
    have hnz₂ : ∀ᶠ z : ℂ in 𝓝 0, 1 - q z ≠ 0 := by
      have h0 : (1 : ℂ) - q 0 ≠ 0 := by rw [hq0, sub_zero]; exact one_ne_zero
      exact (continuousAt_const.sub hqa.continuousAt).eventually (isOpen_ne.mem_nhds h0)
    filter_upwards [hn, hnz₁, hnz₂] with z hz hcb hqz
    have he : (C z - b) / (C z + b) = q z := hq z hz
    have hl := (div_eq_iff hcb).mp he
    apply (eq_div_iff hqz).mpr
    linear_combination hl
  have hCD' : deriv C =ᶠ[𝓝 (0 : ℂ)] fun z => 2 * b * deriv q z / (1 - q z) ^ 2 := by
    have hnz : ∀ᶠ z : ℂ in 𝓝 0, 1 - q z ≠ 0 := by
      have h0 : (1 : ℂ) - q 0 ≠ 0 := by rw [hq0, sub_zero]; exact one_ne_zero
      exact (continuousAt_const.sub hqa.continuousAt).eventually (isOpen_ne.mem_nhds h0)
    filter_upwards [hfrac.eventuallyEq_nhds, hqa.eventually_analyticAt, hnz] with z he ha hz
    rw [he.deriv_eq]
    have hd := ha.differentiableAt.hasDerivAt
    have h : HasDerivAt (fun z => b * (1 + q z) / (1 - q z)) _ z :=
      ((hd.const_add 1).const_mul b).div (hd.const_sub 1) hz
    rw [h.deriv]
    ring
  have hC2' : deriv (deriv C) 0 = 2 * b * ((2 * (slitY * slitB : ℝ) : ℂ) + 2 * (slitY : ℂ) ^ 2) := by
    rw [hCD'.deriv_eq]
    have hd := hqa.differentiableAt.hasDerivAt
    have hdd := hqa.deriv.differentiableAt.hasDerivAt
    have hnz : (1 - q 0) ^ 2 ≠ 0 := by rw [hq0, sub_zero, one_pow]; exact one_ne_zero
    have h : HasDerivAt (fun z => 2 * b * deriv q z / (1 - q z) ^ 2) _ 0 :=
      (hdd.const_mul (2 * b)).div ((hd.const_sub 1).pow 2) hnz
    rw [h.deriv, hq0, hq1, hq2]
    ring
  apply mul_left_cancel₀ hπ
  calc
    (π : ℂ) * deriv (deriv tipChartX) 0 =
        2 * b * ((2 * (slitY * slitB : ℝ) : ℂ) + 2 * (slitY : ℂ) ^ 2) - b * (π : ℂ) ^ 2 := by
          rw [← hC2', hC2]
          ring
    _ = (π : ℂ) * ((2 * (slitB - slitY) : ℝ) : ℂ) := by
      have hcast : (slitY : ℂ) = (π : ℂ) / (2 * b) := by unfold slitY; push_cast; rfl
      push_cast
      rw [hcast]
      field_simp [hbn]
      linear_combination -(π : ℂ) * hb2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.tipChartSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipChartSecond



private noncomputable def tipGeoBase (z : ℂ) : ℂ :=
  (1 - tipSlitSquare z) ^ 2 * (1 + 6 * tipSlitSquare z + tipSlitSquare z ^ 2) ^ (1 / 2 : ℂ) *
    Complex.exp (-(3 * tipKs z / 2)) * deriv tipChartX z

private noncomputable def tipGeoReg (δ : ℝ) (z : ℂ) : ℂ :=
  ((1 + tipSlitSquare z) / (1 + ((1 - δ) ^ 2 : ℝ) * tipSlitSquare z)) ^ (1 / 4 : ℂ)

private lemma tipGeoBaseJet :
    AnalyticAt ℂ tipGeoBase 0 ∧ tipGeoBase 0 = 1 ∧ HasDerivAt tipGeoBase (g1GeoZero : ℂ) 0 := by
  obtain ⟨rK, hrK, hK, -, hK0, hK1, -, -⟩ := tipKernel
  obtain ⟨rX, hrX, -, hX, -, -, -⟩ := tipChart
  obtain ⟨hq0, hq1, -⟩ := tipSlitSquareJet
  obtain ⟨hX1, hX2⟩ := tipChartSecond
  have hKa := hK.analyticAt (ball_mem_nhds 0 hrK)
  have hXa := (hX.analyticAt (ball_mem_nhds 0 hrX)).deriv
  have hqa : AnalyticAt ℂ tipSlitSquare 0 :=
    analyticAt_id.mul (psiBase.hY0_diff.analyticAt (ball_mem_nhds 0 psiBase.hrY_pos))
  have hpoly0 : 1 + 6 * tipSlitSquare 0 + tipSlitSquare 0 ^ 2 = 1 := by rw [hq0]; ring
  have hsp : 1 + 6 * tipSlitSquare 0 + tipSlitSquare 0 ^ 2 ∈ slitPlane := by rw [hpoly0]; exact one_mem_slitPlane
  have hpoly : AnalyticAt ℂ (fun z => 1 + 6 * tipSlitSquare z + tipSlitSquare z ^ 2) 0 :=
    (analyticAt_const.add (analyticAt_const.mul hqa)).add (hqa.pow 2)
  refine ⟨(((analyticAt_const.sub hqa).pow 2).mul (hpoly.cpow analyticAt_const hsp) |>.mul
    (((analyticAt_const.mul hKa).div_const).neg.cexp)).mul hXa, ?_, ?_⟩
  · simp only [tipGeoBase, hq0, hK0, sub_zero, one_pow, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
      Complex.one_cpow, zero_div, neg_zero, Complex.exp_zero, hX1, one_mul]
  · have hqd : HasDerivAt tipSlitSquare (slitY : ℂ) 0 := hq1 ▸ hqa.differentiableAt.hasDerivAt
    have hKd : HasDerivAt tipKs (slitB : ℂ) 0 := hK1 ▸ hKa.differentiableAt.hasDerivAt
    have hXd : HasDerivAt (deriv tipChartX) _ 0 := hX2 ▸ hXa.differentiableAt.hasDerivAt
    have hpd : HasDerivAt (fun z => 1 + 6 * tipSlitSquare z + tipSlitSquare z ^ 2) _ 0 :=
      ((hqd.const_mul 6).const_add 1).add (hqd.pow 2)
    have hd := ((((hqd.const_sub 1).pow 2).mul (hpd.cpow_const (c := (1 / 2 : ℂ)) hsp)).mul
      (((hKd.const_mul 3).div_const 2).neg.cexp)).mul hXd
    have hDd : HasDerivAt tipGeoBase _ 0 := hd
    convert hDd using 1
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, hq0, hK0, hX1, sub_zero,
      one_pow, mul_zero, add_zero, zero_div, neg_zero, exp_zero, mul_one,
      one_mul, Nat.cast_ofNat]
    norm_num
    unfold slitB slitY g1GeoZero
    push_cast
    ring

private lemma tipGeoRegAt {δ : ℝ} (hδ : 0 ≤ δ) (hδQ : δ ≤ 1 / 4) {w : ℂ} (hw : ‖w‖ < 1 / 8) :
    1 + ((1 - δ) ^ 2 : ℝ) * w ≠ 0 ∧
      ((1 + w) / (1 + ((1 - δ) ^ 2 : ℝ) * w)) ∈ slitPlane ∧
      ‖((1 + w) / (1 + ((1 - δ) ^ 2 : ℝ) * w)) ^ (1 / 4 : ℂ)‖ ≤ 2 := by
  let a : ℝ := (1 - δ) ^ 2
  let d : ℂ := 1 + (a : ℂ) * w
  have ha0 : 0 ≤ a := sq_nonneg _
  have ha1 : a ≤ 1 := by
    have h0 : 0 ≤ 1 - δ := by linarith only [hδQ]
    have h1 : 1 - δ ≤ 1 := by linarith only [hδ]
    calc a ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ h0 h1 _
      _ = 1 := one_pow _
  have ham : ‖(a : ℂ) * w‖ ≤ ‖w‖ := by
    calc
      ‖(a : ℂ) * w‖ = a * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0]
      _ ≤ ‖w‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (norm_nonneg w)
  have hd : 7 / 8 < ‖d‖ := by
    have key := norm_sub_le d ((a : ℂ) * w)
    change ‖1 + (a : ℂ) * w - (a : ℂ) * w‖ ≤ ‖d‖ + ‖(a : ℂ) * w‖ at key
    rw [add_sub_cancel_right, norm_one] at key
    linarith only [key, ham, hw]
  have hdn : d ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hd)
  let v : ℂ := (1 + w) / d
  have hV : ‖v - 1‖ < 1 / 2 := by
    have he : v - 1 = (1 - (a : ℂ)) * w / d := by
      change (1 + w) / d - 1 = _
      rw [div_sub_one hdn]
      congr 1
      change 1 + w - (1 + (a : ℂ) * w) = _
      ring
    have ha : ‖(1 : ℂ) - (a : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr ha1)]
      linarith only [ha0]
    rw [he, norm_div, norm_mul, div_lt_iff₀ (norm_pos_iff.mpr hdn)]
    have hn := mul_le_mul_of_nonneg_right ha (norm_nonneg w)
    linarith only [hn, hw, hd]
  have hsp : v ∈ slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    have h := Complex.abs_re_le_norm (v - 1)
    rw [Complex.sub_re, Complex.one_re] at h
    linarith only [(abs_le.mp h).1, hV]
  have hnorm : ‖v‖ ≤ 2 := by
    have h := norm_add_le (v - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith only [h, hV]
  refine ⟨hdn, hsp, ?_⟩
  change ‖v ^ (1 / 4 : ℂ)‖ ≤ 2
  rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
    norm_cpow_of_ne_zero (slitPlane_ne_zero hsp)]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
  calc
    ‖v‖ ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num)
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one _

/-- The unshifted geometric factor on a common disc, including its exact real
trace and the regulator correction to the linear coefficient. -/
theorem tipGeo :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∃ (G : ℂ → ℂ) (g : ℝ), DifferentiableOn ℂ G (ball 0 r) ∧ G 0 = 1 ∧
        deriv G 0 = (g : ℂ) ∧ |g - g1GeoZero| ≤ C * δ ∧
        (∀ z ∈ ball 0 r, ‖G z‖ ≤ C) ∧
        ∀ (P : CutoffParams) (c x : ℝ), delta P c = δ → 0 < x →
          |langerTau x| < r → G (langerTau x : ℂ) = (Ggeo P c x : ℂ) := by
  obtain ⟨rE, hrE, hrEY, henv⟩ := tipEnvelope
  obtain ⟨rX, hrX, -, -, -, hx, -⟩ := tipChart
  obtain ⟨rK, hrK, -, -, -, -, -, hk⟩ := tipKernel
  obtain ⟨hb, hb0, hbd⟩ := tipGeoBaseJet
  obtain ⟨hq0, hq1, -⟩ := tipSlitSquareJet
  have hqa : AnalyticAt ℂ tipSlitSquare 0 :=
    analyticAt_id.mul (psiBase.hY0_diff.analyticAt (ball_mem_nhds 0 psiBase.hrY_pos))
  have hsb : ‖tipGeoBase 0‖ < 2 := by rw [hb0, norm_one]; norm_num
  have hsq : ‖tipSlitSquare 0‖ < 1 / 8 := by rw [hq0, norm_zero]; norm_num
  obtain ⟨rA, hrA, hA⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hb.eventually_analyticAt.and (hb.continuousAt.norm.eventually (gt_mem_nhds hsb))).and
      (hqa.eventually_analyticAt.and (hqa.continuousAt.norm.eventually (gt_mem_nhds hsq))))
  let r := min (min rE rX) (min rK rA)
  let B := max 4 slitY
  have hr : 0 < r := lt_min (lt_min hrE hrX) (lt_min hrK hrA)
  have hRE : r ≤ rE := (min_le_left _ _).trans (min_le_left _ _)
  have hRX : r ≤ rX := (min_le_left _ _).trans (min_le_right _ _)
  have hRK : r ≤ rK := (min_le_right _ _).trans (min_le_left _ _)
  have hRA : r ≤ rA := (min_le_right _ _).trans (min_le_right _ _)
  have hB : 4 ≤ B := le_max_left _ _
  have hBY : slitY ≤ B := le_max_right _ _
  refine ⟨r, B, hr, by linarith only [hB], fun δ hδ hδQ => ?_⟩
  let G : ℂ → ℂ := fun z => tipGeoBase z * tipGeoReg δ z
  let a : ℝ := (1 - δ) ^ 2
  let g : ℝ := g1GeoZero + slitY * (1 - a) / 4
  have hReg0 : tipGeoReg δ 0 = 1 := by
    simp only [tipGeoReg, hq0, mul_zero, add_zero, div_one, one_cpow]
  have hG0 : G 0 = 1 := by change tipGeoBase 0 * tipGeoReg δ 0 = 1; rw [hb0, hReg0, mul_one]
  have hG' : deriv G 0 = (g : ℂ) := by
    have hd : HasDerivAt tipSlitSquare (slitY : ℂ) 0 := hq1 ▸ hqa.differentiableAt.hasDerivAt
    have hd0 : 1 + (a : ℂ) * tipSlitSquare 0 ≠ 0 := by rw [hq0, mul_zero, add_zero]; exact one_ne_zero
    have hfd : HasDerivAt (fun z => (1 + tipSlitSquare z) / (1 + (a : ℂ) * tipSlitSquare z))
        ((slitY : ℂ) * (1 - (a : ℂ))) 0 := by
      have h := (hd.const_add 1).div ((hd.const_mul (a : ℂ)).const_add 1) hd0
      convert h using 1
      rw [hq0, mul_zero, add_zero, mul_one, one_mul, one_pow, div_one]
      ring
    have hf0 : (1 + tipSlitSquare 0) / (1 + (a : ℂ) * tipSlitSquare 0) = 1 := by
      rw [hq0, mul_zero, add_zero, div_one]
    have hsp : (1 + tipSlitSquare 0) / (1 + (a : ℂ) * tipSlitSquare 0) ∈ slitPlane := by
      rw [hf0]; exact one_mem_slitPlane
    have hReg := hfd.cpow_const (c := (1 / 4 : ℂ)) hsp
    have hReg' : HasDerivAt (tipGeoReg δ) _ 0 := hReg
    rw [hf0, one_cpow, mul_one] at hReg'
    have h := (hbd.mul hReg')
    have h' : HasDerivAt G _ 0 := h
    rw [h'.deriv, hb0, hReg0, mul_one, one_mul]
    change _ = ((g1GeoZero + slitY * (1 - a) / 4 : ℝ) : ℂ)
    push_cast
    ring
  refine ⟨G, g, ?_, hG0, hG', ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨⟨hbz, -⟩, hqz, hqsmall⟩ := hA z (ball_subset_ball hRA hz)
    obtain ⟨hd, hs, -⟩ := tipGeoRegAt hδ.le hδQ.le hqsmall
    have hf : AnalyticAt ℂ (fun w => (1 + tipSlitSquare w) /
        (1 + ((1 - δ) ^ 2 : ℝ) * tipSlitSquare w)) z :=
      (analyticAt_const.add hqz).div
      (analyticAt_const.add (analyticAt_const.mul hqz)) hd
    have hR : AnalyticAt ℂ (tipGeoReg δ) z := hf.cpow analyticAt_const hs
    exact (hbz.mul hR).differentiableAt.differentiableWithinAt
  · change |g1GeoZero + slitY * (1 - a) / 4 - g1GeoZero| ≤ B * δ
    have hY : 0 < slitY := by unfold slitY; positivity
    have ha : 1 - a = δ * (2 - δ) := by change 1 - (1 - δ) ^ 2 = _; ring
    have hδ2 : 0 ≤ 2 - δ := by linarith only [hδQ]
    rw [add_sub_cancel_left, ha, abs_of_nonneg (by positivity)]
    have h2 : δ * (2 - δ) ≤ 2 * δ := by nlinarith only [sq_nonneg δ]
    have h3 := mul_le_mul_of_nonneg_left h2 hY.le
    have h4 := mul_le_mul_of_nonneg_right hBY hδ.le
    have h5 := mul_nonneg hY.le hδ.le
    linarith only [h3, h4, h5]
  · intro z hz
    obtain ⟨⟨-, hbz⟩, -, hqsmall⟩ := hA z (ball_subset_ball hRA hz)
    obtain ⟨-, -, hReg⟩ := tipGeoRegAt hδ.le hδQ.le hqsmall
    change ‖tipGeoBase z * tipGeoReg δ z‖ ≤ B
    rw [norm_mul]
    change ‖tipGeoReg δ z‖ ≤ 2 at hReg
    have hle := mul_le_mul hbz.le hReg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [hle, hB]
  · intro P c x he hxp ht
    let t := langerTau x
    let q := t * Yr t
    have htE := ht.trans_le hRE
    have htY := htE.trans_le hrEY
    have hq : tipSlitSquare (t : ℂ) = (q : ℂ) := by
      rw [tipSlitSquare, Y0_real htY, ← Complex.ofReal_mul]
    have htb : (t : ℂ) ∈ ball (0 : ℂ) r := by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have hsmall : ‖tipSlitSquare (t : ℂ)‖ < 1 / 8 :=
      (hA _ (ball_subset_ball hRA htb)).2.2
    rw [hq, Complex.norm_real, Real.norm_eq_abs] at hsmall
    have hqn := (abs_lt.mp hsmall).1
    have hq2 : 0 < 1 + 6 * q + q ^ 2 := by nlinarith only [hqn, sq_nonneg q]
    have hden : 0 < 1 + a * q := by
      have h0 : 0 ≤ 1 - δ := by linarith only [hδQ]
      have ha : a ≤ 1 := by
        have hp := pow_le_pow_left₀ h0 (show 1 - δ ≤ 1 by linarith only [hδ]) 2
        simpa only [one_pow] using hp
      have hqa := mul_le_mul_of_nonneg_left (le_abs_self (-q)) (sq_nonneg (1 - δ))
      rw [abs_neg] at hqa
      have hta := mul_le_mul_of_nonneg_right ha (abs_nonneg q)
      change (1 - δ) ^ 2 * -q ≤ (1 - δ) ^ 2 * |q| at hqa
      change 0 < 1 + (1 - δ) ^ 2 * q
      linarith only [hqa, hta, hsmall]
    have hp : 0 < (1 + q) / (1 + a * q) :=
      div_pos (by linarith only [hqn]) hden
    have hE := henv P c x (he ▸ hδ) (he ▸ hδQ) hxp htE
    change G (t : ℂ) = _
    unfold G tipGeoBase tipGeoReg
    rw [hq, (hk x hxp (ht.trans_le hRK)).1, (hx x hxp (ht.trans_le hRX)).2]
    have hpw : (1 + 6 * (q : ℂ) + (q : ℂ) ^ 2) ^ (1 / 2 : ℂ) = ((√(1 + 6 * q + q ^ 2) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hq2.le]
      push_cast
      norm_num
    have hReg :
        ((1 + (q : ℂ)) / (1 + (a : ℂ) * (q : ℂ))) ^ (1 / 4 : ℂ) =
          ((((1 + q) / (1 + a * q) : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hp.le (1 / 4)]
      push_cast
      norm_num
    rw [hpw, hReg]
    rw [he] at hE
    change tipThermalReal x * Fexact P c x =
      (1 - q) ^ 2 * √(1 + 6 * q + q ^ 2) * ((1 + q) / (1 + a * q)) ^ (1 / 4 : ℝ) at hE
    unfold Ggeo
    change _ = ((tipThermalReal x * Real.exp (-(3 * Ks x / 2)) * Fexact P c x / deriv langerTau x : ℝ) : ℂ)
    have h0 : tipThermalReal x * Real.exp (-(3 * Ks x / 2)) * Fexact P c x / deriv langerTau x =
        (tipThermalReal x * Fexact P c x) * Real.exp (-(3 * Ks x / 2)) * (deriv langerTau x)⁻¹ := by
      rw [div_eq_mul_inv]
      ring
    rw [h0, hE]
    push_cast
    ring

/-- The unshifted geometric factor on a common disc for any `D : OuterTipDatum` and
`T : TipThermalDatum D`, derived from `tipGeo` via the exact identity `GgeoOf_eq_virasoro`
(`ctu:tip-kernel` (2), paper Step 3). The holomorphic function `G`, its jet `g`, and the
uniform bound `C` are identical to the Virasoro case. -/
theorem tipGeoOf (D : OuterTipDatum) (T : TipThermalDatum D) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∃ (G : ℂ → ℂ) (g : ℝ), DifferentiableOn ℂ G (ball 0 r) ∧ G 0 = 1 ∧
        deriv G 0 = (g : ℂ) ∧ |g - g1GeoZero| ≤ C * δ ∧
        (∀ z ∈ ball 0 r, ‖G z‖ ≤ C) ∧
        ∀ (P : CutoffParams) (c x : ℝ), delta P c = δ → 0 < x →
          |langerTau x| < r → G (langerTau x : ℂ) = (GgeoOf D T P c x : ℂ) := by
  obtain ⟨rV, C, hrV, hC, hGeo⟩ := tipGeo
  obtain ⟨rD, hrD, hEq⟩ := GgeoOf_eq_virasoro D T
  refine ⟨min rV rD, C, lt_min hrV hrD, hC, fun δ hδ hδQ => ?_⟩
  obtain ⟨G, g, hGd, hG0, hG1, hg, hGb, hGr⟩ := hGeo δ hδ hδQ
  refine ⟨G, g, hGd.mono (ball_subset_ball (min_le_left _ _)), hG0, hG1, hg,
    fun z hz => hGb z (ball_subset_ball (min_le_left _ _) hz), fun P c x he hx ht => ?_⟩
  rw [(hEq P c x (he ▸ hδ) (he ▸ hδQ) hx (ht.trans_le (min_le_right _ _))).2]
  exact hGr P c x he hx (ht.trans_le (min_le_left _ _))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.tipGeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipGeo

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.tipGeoOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipGeoOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE10
