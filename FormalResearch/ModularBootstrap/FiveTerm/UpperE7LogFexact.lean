module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10Envelope

/-!
# FIVE-U package E7, part 77: `log F_even^exact` is `C¹` across `ξ_*`, with derivative bounds uniform in `δ`

`tipEnvelope` (E10): `tipThermalReal x · Fexact P c x = (1 - q)² √(1 + 6q + q²) ((1+q)/(1+(1-δ)² q))^{1/4}`, `q = τ(x) Y_r(τ(x))`, on `|τ(x)| < r`.
`tipThermalReal` is smooth and positive on `x > 0`, `τ` is smooth on `x > 0`, `Y_r = Re Y_0` is smooth on `|τ| < r_Y` (`Y_0` holomorphic).
Hence on a window `|x - ξ_*| < ρ` (absolute `ρ`, independent of `P, c`) the function `log Fexact P c` is `C¹` (this is the gluing of `F_even^exact` across
the branch point `x = ξ_*`, previously only continuity), and `|(log Fexact P c)'| ≤ M` with `M` absolute (`logFexact_c1`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE0 FormalResearch.ModularBootstrap.FiveTerm.UpperE10
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- The derivative of a `C¹` real function is continuous. -/
theorem continuousAt_deriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ 1 f x) : ContinuousAt (deriv f) x := by
  have h2 := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  have : deriv f = fun y => fderiv ℝ f y 1 := funext fun y => rfl
  rw [this]
  exact h2.clm_apply continuousAt_const

/-- `Y_r` is `C¹` on `|τ| < r_Y`. -/
theorem yr_contDiffAt {τ : ℝ} (h : |τ| < psiBase.rY) : ContDiffAt ℝ 1 Yr τ := by
  have hb : (τ : ℂ) ∈ Metric.ball (0 : ℂ) psiBase.rY := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact h
  have hA : AnalyticAt ℂ psiBase.Y0 (τ : ℂ) := psiBase.hY0_diff.analyticAt (Metric.isOpen_ball.mem_nhds hb)
  have hC : ContDiffAt ℝ 1 psiBase.Y0 (τ : ℂ) := (hA.contDiffAt (n := 1)).restrict_scalars ℝ
  have h2 : ContDiffAt ℝ 1 (fun t : ℝ => psiBase.Y0 (t : ℂ)) τ :=
    ContDiffAt.comp τ (g := psiBase.Y0) (f := fun t : ℝ => (t : ℂ)) hC (Complex.ofRealCLM.contDiff.contDiffAt)
  exact Complex.reCLM.contDiff.contDiffAt.comp τ h2

/-- The tip variable `q(x) = τ(x) Y_r(τ(x))`. -/
noncomputable def qTip (x : ℝ) : ℝ := langerTau x * Yr (langerTau x)

theorem qTip_contDiffAt {x : ℝ} (hx : 0 < x) (h : |langerTau x| < psiBase.rY) : ContDiffAt ℝ 1 qTip x := by
  have hτ : ContDiffAt ℝ 1 langerTau x := (contDiffOn_langerTau 1).contDiffAt (Ioi_mem_nhds hx)
  exact hτ.mul ((yr_contDiffAt h).comp x hτ)

theorem therm_pos' {x : ℝ} (hx : 0 < x) : 0 < tipThermalReal x := by
  have he : 0 < 1 - Real.exp (-(4 * π * x)) := by
    rw [sub_pos, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))
  have he0 : 0 < 1 - Real.exp (-(4 * π * xiStar)) := by
    rw [sub_pos, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (by have := xiStar_pos; positivity))
  unfold tipThermalReal
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hx xiStar_pos)) (pow_pos (div_pos he he0) 2)

theorem therm_contDiffAt {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 tipThermalReal x := by
  have h1 : ContDiffAt ℝ 1 (fun y : ℝ => Real.sqrt (y / xiStar)) x :=
    ContDiffAt.sqrt (contDiffAt_id.div_const _) (div_pos hx xiStar_pos).ne'
  have h2 : ContDiffAt ℝ 1 (fun y : ℝ => ((1 - Real.exp (-(4 * π * y))) / (1 - Real.exp (-(4 * π * xiStar)))) ^ 2) x := by
    fun_prop
  exact h1.mul h2

/-- The logarithm of the tip envelope as a function of `(δ, q)`. -/
noncomputable def lgTip (δ q : ℝ) : ℝ :=
  2 * Real.log (1 - q) + 1 / 2 * Real.log (1 + 6 * q + q ^ 2) +
    1 / 4 * (Real.log (1 + q) - Real.log (1 + (1 - δ) ^ 2 * q))

/-- `q`-derivative of `lgTip`. -/
noncomputable def lgTipD (δ q : ℝ) : ℝ :=
  -2 / (1 - q) + 1 / 2 * ((6 + 2 * q) / (1 + 6 * q + q ^ 2)) +
    1 / 4 * (1 / (1 + q) - (1 - δ) ^ 2 / (1 + (1 - δ) ^ 2 * q))

theorem lgTip_hasDerivAt {δ q : ℝ} (hq : |q| < 1 / 10) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    HasDerivAt (lgTip δ) (lgTipD δ q) q := by
  have hq1 := abs_lt.1 hq
  have he0 : 0 < (1 - δ) ^ 2 := by nlinarith
  have he1 : (1 - δ) ^ 2 < 1 := by nlinarith
  have h1 : 1 - q ≠ 0 := by linarith
  have h2 : 1 + 6 * q + q ^ 2 ≠ 0 := by nlinarith [sq_nonneg q]
  have h3 : 1 + q ≠ 0 := by linarith
  have h4 : 1 + (1 - δ) ^ 2 * q ≠ 0 := by nlinarith
  have a1 : HasDerivAt (fun q : ℝ => 1 - q) (-1) q := by simpa using (hasDerivAt_id q).const_sub 1
  have a2 : HasDerivAt (fun q : ℝ => 1 + 6 * q + q ^ 2) (6 + 2 * q) q := by
    have := (((hasDerivAt_id q).const_mul 6).const_add 1).add (hasDerivAt_pow 2 q)
    convert this using 1
    · funext t; simp [Pi.add_apply]
    · simp
  have a3 : HasDerivAt (fun q : ℝ => 1 + q) 1 q := by simpa using (hasDerivAt_id q).const_add 1
  have a4 : HasDerivAt (fun q : ℝ => 1 + (1 - δ) ^ 2 * q) ((1 - δ) ^ 2) q := by
    simpa using ((hasDerivAt_id q).const_mul ((1 - δ) ^ 2)).const_add 1
  have l1 := (a1.log h1).const_mul 2
  have l2 := (a2.log h2).const_mul (1 / 2)
  have l3 := ((a3.log h3).sub (a4.log h4)).const_mul (1 / 4)
  have := (l1.add l2).add l3
  unfold lgTip lgTipD
  convert this using 1
  field_simp

theorem lgTipD_bound {δ q : ℝ} (hq : |q| < 1 / 10) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) : |lgTipD δ q| ≤ 12 := by
  have hq1 := abs_lt.1 hq
  have he0 : 0 < (1 - δ) ^ 2 := by nlinarith
  have he1 : (1 - δ) ^ 2 < 1 := by nlinarith
  set e := (1 - δ) ^ 2 with he
  have hA : |-2 / (1 - q)| ≤ 3 := by
    rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 1 - q)]
    rw [div_le_iff₀ (by linarith)]; norm_num; linarith
  have hB : |(6 + 2 * q) / (1 + 6 * q + q ^ 2)| ≤ 16 := by
    have hd : 2 / 5 ≤ 1 + 6 * q + q ^ 2 := by nlinarith [sq_nonneg q]
    rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 1 + 6 * q + q ^ 2)]
    rw [div_le_iff₀ (by linarith)]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg q]
  have hC : |1 / (1 + q)| ≤ 2 := by
    rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 1 + q)]
    rw [div_le_iff₀ (by linarith)]; norm_num; linarith
  have hD : |e / (1 + e * q)| ≤ 2 := by
    have hpos : 0 < 1 + e * q := by nlinarith
    rw [abs_div, abs_of_pos he0, abs_of_pos hpos, div_le_iff₀ hpos]
    nlinarith
  unfold lgTipD
  have := abs_sub (1 / (1 + q)) (e / (1 + e * q))
  rw [abs_le] at *
  obtain ⟨a1, a2⟩ := hA; obtain ⟨b1, b2⟩ := hB; obtain ⟨c1, c2⟩ := hC; obtain ⟨d1, d2⟩ := hD
  constructor <;> nlinarith


theorem lgTip_eq {δ q : ℝ} (hq : |q| < 1 / 10) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    Real.log ((1 - q) ^ 2 * √(1 + 6 * q + q ^ 2) * ((1 + q) / (1 + (1 - δ) ^ 2 * q)) ^ (1 / 4 : ℝ)) = lgTip δ q := by
  have hq1 := abs_lt.1 hq
  have he0 : 0 < (1 - δ) ^ 2 := by nlinarith
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 + 6 * q + q ^ 2 := by nlinarith [sq_nonneg q]
  have h3 : 0 < 1 + q := by linarith
  have h4 : 0 < 1 + (1 - δ) ^ 2 * q := by nlinarith
  have hs : 0 < √(1 + 6 * q + q ^ 2) := Real.sqrt_pos.2 h2
  have hr : 0 < ((1 + q) / (1 + (1 - δ) ^ 2 * q)) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (div_pos h3 h4) _
  rw [Real.log_mul (mul_pos (pow_pos h1 2) hs).ne' hr.ne', Real.log_mul (pow_pos h1 2).ne' hs.ne', Real.log_pow,
    Real.log_sqrt h2.le, Real.log_rpow (div_pos h3 h4), Real.log_div h3.ne' h4.ne']
  unfold lgTip
  push_cast
  ring

/-- A tip thermal datum is `C¹` in a neighbourhood of `ξ_*` (from the analyticity of `thermC` at `ξ_*` and the real trace). -/
theorem therm_contDiffAtOf (D : OuterTipDatum) (T : TipThermalDatum D) :
    ∀ᶠ x in 𝓝 xiStar, ContDiffAt ℝ 1 T.thermReal x := by
  have hξ := xiStar_pos
  have h1 : ∀ᶠ z : ℂ in 𝓝 (xiStar : ℂ), AnalyticAt ℂ T.thermC z := T.hAnalytic.eventually_analyticAt
  have h2 : ∀ᶠ y : ℝ in 𝓝 xiStar, AnalyticAt ℂ T.thermC (y : ℂ) :=
    Complex.continuous_ofReal.continuousAt.eventually h1
  filter_upwards [h2, lt_mem_nhds hξ] with y hy hy0
  have hC : ContDiffAt ℝ 1 T.thermC (y : ℂ) := (hy.contDiffAt (n := 1)).restrict_scalars ℝ
  have h3 : ContDiffAt ℝ 1 (fun t : ℝ => T.thermC (t : ℂ)) y :=
    ContDiffAt.comp y (g := T.thermC) (f := fun t : ℝ => (t : ℂ)) hC (Complex.ofRealCLM.contDiff.contDiffAt)
  have h4 : ContDiffAt ℝ 1 (fun t : ℝ => (T.thermC (t : ℂ)).re) y :=
    Complex.reCLM.contDiff.contDiffAt.comp y h3
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hy0] with t ht
  rw [T.hTrace ht, Complex.ofReal_re]

/-- **`log F_even^{exact,(D)}` is `C¹` across `ξ_*`, with an absolute derivative bound**, over `D : OuterTipDatum` and
`T : TipThermalDatum D` (`FIVE-W` U9; the only weight-dependent step of `UpperE7LogFexact`, through `T.thermReal` and `tipEnvelopeOf D T`).  There are absolute `ρ, M` such that for every `P, c` with `0 < δ < 1/4`
and every `x` with `|x - ξ_*| < ρ`, `y ↦ log FexactOf D P c y` is `C¹` at `x` and `|(log FexactOf D P c)'(x)| ≤ M`. -/
theorem logFexactOf_c1 (D : OuterTipDatum) (T : TipThermalDatum D) : ∃ ρ M : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ M ∧ ∀ (P : CutoffParams) (c : ℝ), 0 < delta P c →
    delta P c < 1 / 4 → ∀ x : ℝ, |x - xiStar| < ρ →
      ContDiffAt ℝ 1 (fun y => Real.log (FexactOf D P c y)) x ∧ |deriv (fun y => Real.log (FexactOf D P c y)) x| ≤ M := by
  obtain ⟨r, hr, hrY, henv⟩ := tipEnvelopeOf D T
  have hξ := xiStar_pos
  have hτ0 : langerTau xiStar = 0 := by unfold langerTau; simp
  have hτc : ContinuousAt langerTau xiStar :=
    ((contDiffOn_langerTau 1).continuousOn).continuousAt (Ioi_mem_nhds hξ)
  have hq0 : qTip xiStar = 0 := by unfold qTip; simp [hτ0]
  have hrYp := psiBase.hrY_pos
  have hqcd : ContDiffAt ℝ 1 qTip xiStar := qTip_contDiffAt hξ (by rw [hτ0]; simpa using hrYp)
  have e6 : ∀ᶠ y in 𝓝 xiStar, ContDiffAt ℝ 1 T.thermReal y := therm_contDiffAtOf D T
  have hHcd : ContDiffAt ℝ 1 (fun y => Real.log (T.thermReal y)) xiStar :=
    (e6.self_of_nhds).log (T.hPos hξ).ne'
  set B : ℝ := |deriv qTip xiStar| + 1 with hB
  set B2 : ℝ := |deriv (fun y => Real.log (T.thermReal y)) xiStar| + 1 with hB2
  have e1 : ∀ᶠ y in 𝓝 xiStar, 0 < y := lt_mem_nhds hξ
  have e2 : ∀ᶠ y in 𝓝 xiStar, |langerTau y| < r := by
    have := hτc.eventually (Metric.ball_mem_nhds (langerTau xiStar) hr)
    filter_upwards [this] with y hy
    simpa [hτ0, Real.dist_eq] using hy
  have e3 : ∀ᶠ y in 𝓝 xiStar, |qTip y| < 1 / 10 := by
    have := hqcd.continuousAt.eventually (Metric.ball_mem_nhds (qTip xiStar) (by norm_num : (0 : ℝ) < 1 / 10))
    filter_upwards [this] with y hy
    simpa [hq0, Real.dist_eq] using hy
  have e4 : ∀ᶠ y in 𝓝 xiStar, |deriv qTip y| ≤ B := by
    have := (continuousAt_deriv_of_contDiffAt hqcd).eventually (Metric.ball_mem_nhds (deriv qTip xiStar) (by norm_num : (0 : ℝ) < 1))
    filter_upwards [this] with y hy
    rw [Real.dist_eq] at hy
    have := abs_sub_abs_le_abs_sub (deriv qTip y) (deriv qTip xiStar)
    rw [hB]; linarith
  have e5 : ∀ᶠ y in 𝓝 xiStar, |deriv (fun y => Real.log (T.thermReal y)) y| ≤ B2 := by
    have := (continuousAt_deriv_of_contDiffAt hHcd).eventually
      (Metric.ball_mem_nhds (deriv (fun y => Real.log (T.thermReal y)) xiStar) (by norm_num : (0 : ℝ) < 1))
    filter_upwards [this] with y hy
    rw [Real.dist_eq] at hy
    have := abs_sub_abs_le_abs_sub (deriv (fun y => Real.log (T.thermReal y)) y)
      (deriv (fun y => Real.log (T.thermReal y)) xiStar)
    rw [hB2]; linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and (e4.and (e5.and e6)))))
  have hBnn : 0 ≤ B := by rw [hB]; positivity
  have hB2nn : 0 ≤ B2 := by rw [hB2]; positivity
  refine ⟨min ε (xiStar / 2), 12 * B + B2, lt_min hε (by positivity), (min_le_right _ _).trans_lt (by linarith), by positivity,
    fun P c hδ0 hδ1 x hx => ?_⟩
  have hxε : dist x xiStar < ε := lt_of_lt_of_le (by rwa [Real.dist_eq]) (min_le_left _ _)
  -- the identity on the ball
  have hid : ∀ y : ℝ, dist y xiStar < ε → Real.log (FexactOf D P c y) = lgTip (delta P c) (qTip y) - Real.log (T.thermReal y) := by
    intro y hy
    obtain ⟨hy0, hyτ, hyq, -, -, -⟩ := hball hy
    have hE := henv P c y hδ0 hδ1 hy0 hyτ
    change T.thermReal y * FexactOf D P c y = (1 - qTip y) ^ 2 * √(1 + 6 * qTip y + qTip y ^ 2) *
      ((1 + qTip y) / (1 + (1 - delta P c) ^ 2 * qTip y)) ^ (1 / 4 : ℝ) at hE
    have hq1 := abs_lt.1 hyq
    have he0 : 0 < (1 - delta P c) ^ 2 := by nlinarith
    have h1 : 0 < 1 - qTip y := by linarith
    have h2 : 0 < 1 + 6 * qTip y + qTip y ^ 2 := by nlinarith [sq_nonneg (qTip y)]
    have h3 : 0 < 1 + qTip y := by linarith
    have h4 : 0 < 1 + (1 - delta P c) ^ 2 * qTip y := by nlinarith
    have hRpos : 0 < (1 - qTip y) ^ 2 * √(1 + 6 * qTip y + qTip y ^ 2) *
        ((1 + qTip y) / (1 + (1 - delta P c) ^ 2 * qTip y)) ^ (1 / 4 : ℝ) :=
      mul_pos (mul_pos (pow_pos h1 2) (Real.sqrt_pos.2 h2)) (Real.rpow_pos_of_pos (div_pos h3 h4) _)
    have hT := T.hPos hy0
    have hF : 0 < FexactOf D P c y := by
      by_contra hneg
      have : T.thermReal y * FexactOf D P c y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT.le (not_lt.1 hneg)
      linarith
    have := lgTip_eq hyq hδ0 hδ1
    rw [← hE, Real.log_mul hT.ne' hF.ne'] at this
    linarith
  have hev : (fun y => Real.log (FexactOf D P c y)) =ᶠ[𝓝 x]
      fun y => lgTip (delta P c) (qTip y) - Real.log (T.thermReal y) := by
    filter_upwards [Metric.ball_mem_nhds x (sub_pos.2 hxε)] with y hy
    refine hid y ?_
    have := dist_triangle y x xiStar
    rw [Metric.mem_ball] at hy
    linarith
  obtain ⟨hx0, hxτ, hxq, hxB, hxB2, hxT⟩ := hball hxε
  have hqx : ContDiffAt ℝ 1 qTip x := qTip_contDiffAt hx0 (hxτ.trans_le hrY)
  have hHx : ContDiffAt ℝ 1 (fun y => Real.log (T.thermReal y)) x := hxT.log (T.hPos hx0).ne'
  have hlg : ContDiffAt ℝ 1 (lgTip (delta P c)) (qTip x) := by
    have hq1 := abs_lt.1 hxq
    have he0 : 0 < (1 - delta P c) ^ 2 := by nlinarith
    have he1 : (1 - delta P c) ^ 2 < 1 := by nlinarith
    unfold lgTip
    have a1 : ContDiffAt ℝ 1 (fun q : ℝ => Real.log (1 - q)) (qTip x) :=
      (contDiffAt_const.sub contDiffAt_id).log (by simp only [id]; linarith)
    have a2 : ContDiffAt ℝ 1 (fun q : ℝ => Real.log (1 + 6 * q + q ^ 2)) (qTip x) :=
      ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add (contDiffAt_id.pow 2)).log
        (by simp only [id]; nlinarith [sq_nonneg (qTip x)])
    have a3 : ContDiffAt ℝ 1 (fun q : ℝ => Real.log (1 + q)) (qTip x) :=
      (contDiffAt_const.add contDiffAt_id).log (by simp only [id]; linarith)
    have a4 : ContDiffAt ℝ 1 (fun q : ℝ => Real.log (1 + (1 - delta P c) ^ 2 * q)) (qTip x) :=
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).log (by simp only [id]; nlinarith)
    exact (((contDiffAt_const (c := (2 : ℝ))).mul a1).add ((contDiffAt_const (c := (1 / 2 : ℝ))).mul a2)).add
      ((contDiffAt_const (c := (1 / 4 : ℝ))).mul (a3.sub a4))
  refine ⟨?_, ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact (hlg.comp x hqx).sub hHx
  · rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun y => lgTip (delta P c) (qTip y)) (lgTipD (delta P c) (qTip x) * deriv qTip x) x :=
      (lgTip_hasDerivAt hxq hδ0 hδ1).comp x (hqx.differentiableAt (by norm_num)).hasDerivAt
    have hd2 := (hHx.differentiableAt (by norm_num)).hasDerivAt
    have hdd : HasDerivAt (fun y => lgTip (delta P c) (qTip y) - Real.log (T.thermReal y))
        (lgTipD (delta P c) (qTip x) * deriv qTip x - deriv (fun y => Real.log (T.thermReal y)) x) x := hd1.sub hd2
    rw [hdd.deriv]
    have hb := lgTipD_bound hxq hδ0 hδ1
    calc |lgTipD (delta P c) (qTip x) * deriv qTip x - deriv (fun y => Real.log (T.thermReal y)) x|
        ≤ |lgTipD (delta P c) (qTip x) * deriv qTip x| + |deriv (fun y => Real.log (T.thermReal y)) x| := abs_sub _ _
      _ ≤ 12 * B + B2 := by
        rw [abs_mul]
        have := mul_le_mul hb hxB (abs_nonneg _) (by norm_num)
        linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.logFexactOf_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms logFexactOf_c1

/-- **`log F_even^exact` is `C¹` across `ξ_*`, with an absolute derivative bound.**  There are absolute `ρ, M` such that for every `P, c` with `0 < δ < 1/4`
and every `x` with `|x - ξ_*| < ρ`, `y ↦ log Fexact P c y` is `C¹` at `x` and `|(log Fexact P c)'(x)| ≤ M`
(Virasoro instance of `logFexactOf_c1`, through `virasoro_tip_window_eq`). -/
theorem logFexact_c1 : ∃ ρ M : ℝ, 0 < ρ ∧ ρ < xiStar ∧ 0 ≤ M ∧ ∀ (P : CutoffParams) (c : ℝ), 0 < delta P c →
    delta P c < 1 / 4 → ∀ x : ℝ, |x - xiStar| < ρ →
      ContDiffAt ℝ 1 (fun y => Real.log (Fexact P c y)) x ∧ |deriv (fun y => Real.log (Fexact P c y)) x| ≤ M := by
  obtain ⟨ρ1, M, hρ1, hρξ, hM, h⟩ := logFexactOf_c1 virasoroOuterTipDatum virasoroTipThermalDatum
  obtain ⟨ρ2, hρ2, hwin⟩ := virasoro_tip_window_eq
  refine ⟨min ρ1 (ρ2 / 2), M, lt_min hρ1 (half_pos hρ2), (min_le_left _ _).trans_lt hρξ, hM,
    fun P c hδ0 hδ1 x hx => ?_⟩
  obtain ⟨h1, h2⟩ := h P c hδ0 hδ1 x (lt_of_lt_of_le hx (min_le_left _ _))
  have hxρ : xiStar - ρ2 < x := by
    have := (abs_lt.1 (lt_of_lt_of_le hx (min_le_right _ _))).1
    linarith
  have hev : (fun y => Real.log (Fexact P c y)) =ᶠ[𝓝 x] fun y => Real.log (FexactOf virasoroOuterTipDatum P c y) := by
    filter_upwards [Ioi_mem_nhds hxρ] with y hy
    rw [(hwin P c y hy).2]
  exact ⟨h1.congr_of_eventuallyEq hev, by rw [hev.deriv_eq]; exact h2⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.logFexact_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms logFexact_c1

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
