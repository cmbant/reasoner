module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Final
public import FormalResearch.ModularBootstrap.FiveTerm.OuterTipGW
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3GW
public import FormalResearch.ModularBootstrap.GeneralWeight.GwHalfCubic
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubHolo

/-!
# General-weight `UpperDatum`, `C^up_sub` regularity, and full `E1` (`ctu:B0`, `ctu:Csub`, `ctu:tip-window`)

Instantiates `UpperDatum` for every fixed-weight problem `prob : FixedWeightProblem` (`w ≥ 1`,
`Q(q) = ∏_{l=1}^m (1 - q^{μ_l})`, `μ_l > 0`) from `gwOuterTipDatum prob`, `jetAmplitude_nullAmp prob`,
and the general-weight limiting edge amplitude `gwB0raw` / `gwCsubUp` of `ctu:B0`–`ctu:Csub`:

* `gw_Wslit_pos`, `gw_Wslit_bdd`: positivity on `(0, 1)` and upper bound near the tip `(0, 1/2]` for
  `WslitWA prob.w (nullAmp prob)`;
* `gwB0raw`, `gwB0`, `gwB0ev`, `gwCsubUp`: the general-weight limiting amplitude `B_0^{(w,Q)}(s; a)`,
  its even part `B_{0,ev}^{(w,Q)}(q; a)`, and the secant divided-difference coefficient
  `C^up_sub^{(w,Q)}(x)` (`ctu:B0`, `ctu:Csub`);
* `gwCsubUp_reg`: unconditional `C²` regularity and derivative bounds for `gwCsubUp prob` on
  `[ξ_* - r_0, ξ_* + r_0]`, via the smooth holomorphic ratio `gwB0Factor` against `ampB0` and the
  Cauchy-even secant integral (`UpperCsubHolo`, `UpperCsubReg`);
* `gwUpperDatum (prob : FixedWeightProblem) : UpperDatum`;
* `gw_e1 (prob : FixedWeightProblem) : UpperE1.E1Of (gwUpperDatum prob)` (full `E1` at every fixed weight);
* `gw_e2 (prob : FixedWeightProblem) : UpperE2.E2Of (gwUpperDatum prob)` (full `E2` at every fixed weight);
* Concrete exercises `probW2Q1_e1`, `probW2Q1_e2` (`w = 2, Q ≡ 1`, `c₁(δ) < 0`) and
  `probFracMu_e1`, `probFracMu_e2` (`w = 1, μ = 1/8 < 1/4`).
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real ContDiff
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.GeneralWeight
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.EvenPartParam
open FormalResearch.EvenOddSplit
open FormalResearch.SignUncertainty.CtChart

namespace FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-! ### 1. Positivity and tip upper bound for `WslitWA prob.w (nullAmp prob)` -/

private lemma xOf_le_tip_gw {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 2) : xOf y ≤ Real.arsinh 3 / π := by
  unfold xOf
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply Real.arsinh_le_arsinh.mpr
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  unfold uSlit
  have h1 : 0 < 1 - y ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hy, hy0, h1, mul_pos hy0 hy0]

private lemma xiStar_le_xOf {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : xiStar ≤ xOf y := by
  rw [← tanh_slitTau hy, xOf_tanh]
  exact xiStar_le_xT (slitTau y)

/-- Strict positivity of the general-weight slit weight on `(0, 1)` (`ctu:moduli`). -/
lemma gw_Wslit_pos (prob : FixedWeightProblem) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < WslitWA prob.w (nullAmp prob) y := by
  obtain ⟨lo, hlo, hAlo⟩ := (jetAmplitude_nullAmp prob).lower
  have hx := xOf_pos hy
  have hxi := xiStar_pos
  have hAξ : 0 < nullAmp prob xiStar := lt_of_lt_of_le hlo (hAlo xiStar le_rfl)
  have hAx : 0 < nullAmp prob (xOf y) := lt_of_lt_of_le hlo (hAlo _ (xiStar_le_xOf hy))
  have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h2 : 0 < 1 + 6 * y ^ 2 + y ^ 4 := by positivity
  unfold WslitWA
  positivity

/-- Tip upper bound on the general-weight slit weight for `0 < y ≤ 1 / 2` (`ctu:moduli`). -/
lemma gw_Wslit_bdd (prob : FixedWeightProblem) :
    ∃ MW : ℝ, 0 < MW ∧ ∀ y : ℝ, 0 < y → y ≤ 1 / 2 → WslitWA prob.w (nullAmp prob) y ≤ MW := by
  obtain ⟨lo, hlo, hAlo⟩ := (jetAmplitude_nullAmp prob).lower
  obtain ⟨hi, hAhi⟩ := (jetAmplitude_nullAmp prob).upper
  have hξ := xiStar_pos
  have hpi := Real.pi_pos
  have hAξ : 0 < nullAmp prob xiStar := lt_of_lt_of_le hlo (hAlo xiStar le_rfl)
  have hhi_pos : 0 < hi := lt_of_lt_of_le hAξ (hAhi xiStar le_rfl)
  set Xm : ℝ := Real.arsinh 3 / π with hXm
  have hXm0 : 0 < Xm := div_pos (Real.arsinh_pos_iff.mpr (by norm_num)) hpi
  have hw_exp : 0 ≤ (prob.w : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (prob.w : ℝ) := by exact_mod_cast prob.hw
    linarith
  refine ⟨(Xm / xiStar) ^ ((prob.w : ℝ) - 1 / 2) * (hi / nullAmp prob xiStar) * 2,
    by positivity, fun y hy0 hy => ?_⟩
  have hy1 : y < 1 := by linarith
  have hxp : 0 < xOf y := xOf_pos ⟨hy0, hy1⟩
  have hxle := xOf_le_tip_gw hy0 hy
  have hge : xiStar ≤ xOf y := xiStar_le_xOf ⟨hy0, hy1⟩
  have hA : (xOf y / xiStar) ^ ((prob.w : ℝ) - 1 / 2) ≤ (Xm / xiStar) ^ ((prob.w : ℝ) - 1 / 2) :=
    Real.rpow_le_rpow (div_nonneg hxp.le hξ.le) (div_le_div_of_nonneg_right hxle hξ.le) hw_exp
  have hB : nullAmp prob (xOf y) / nullAmp prob xiStar ≤ hi / nullAmp prob xiStar :=
    div_le_div_of_nonneg_right (hAhi _ hge) hAξ.le
  have hB0 : 0 ≤ nullAmp prob (xOf y) / nullAmp prob xiStar :=
    div_nonneg (lt_of_lt_of_le hlo (hAlo _ hge)).le hAξ.le
  have hD : 1 / 2 ≤ (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4) := by
    have h1 : 1 ≤ √(1 + 6 * y ^ 2 + y ^ 4) := by
      rw [Real.one_le_sqrt]; nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
    have h3 : 3 / 4 ≤ 1 - y ^ 2 := by nlinarith only [hy, hy0]
    calc (1 : ℝ) / 2 ≤ 3 / 4 * 1 := by norm_num
      _ ≤ (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4) := mul_le_mul h3 h1 (by norm_num) (by linarith)
  have hD0 : 0 < (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4) := by linarith
  unfold WslitWA
  rw [div_le_iff₀ hD0]
  have hnum : (xOf y / xiStar) ^ ((prob.w : ℝ) - 1 / 2) * (nullAmp prob (xOf y) / nullAmp prob xiStar) ≤
      (Xm / xiStar) ^ ((prob.w : ℝ) - 1 / 2) * (hi / nullAmp prob xiStar) :=
    mul_le_mul hA hB hB0 (by positivity)
  have hM0 : 0 ≤ (Xm / xiStar) ^ ((prob.w : ℝ) - 1 / 2) * (hi / nullAmp prob xiStar) := by positivity
  calc (xOf y / xiStar) ^ ((prob.w : ℝ) - 1 / 2) * (nullAmp prob (xOf y) / nullAmp prob xiStar)
      ≤ (Xm / xiStar) ^ ((prob.w : ℝ) - 1 / 2) * (hi / nullAmp prob xiStar) := hnum
    _ = ((Xm / xiStar) ^ ((prob.w : ℝ) - 1 / 2) * (hi / nullAmp prob xiStar) * 2) * (1 / 2) := by ring
    _ ≤ ((Xm / xiStar) ^ ((prob.w : ℝ) - 1 / 2) * (hi / nullAmp prob xiStar) * 2) *
          ((1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4)) :=
        mul_le_mul_of_nonneg_left hD (by positivity)

/-- Continuity of `WslitWA prob.w (nullAmp prob)` on `(0, 1)` (`ctu:moduli`). -/
lemma gw_Wslit_cont (prob : FixedWeightProblem) :
    ContinuousOn (WslitWA prob.w (nullAmp prob)) (Ioo (0 : ℝ) 1) := by
  have hx := continuousOn_xOf_Ioo
  have hnull : Continuous (nullAmp prob) := by
    have heq : nullAmp prob = fun x => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) :=
      funext (nullAmp_eq_prod prob)
    rw [heq]
    fun_prop
  unfold WslitWA
  refine ContinuousOn.div ?_ ?_ fun y hy => ?_
  · refine (ContinuousOn.rpow_const (hx.div_const _) fun y hy => Or.inl ?_).mul
        ((hnull.comp_continuousOn hx).div_const _)
    exact (div_pos (xOf_pos hy) xiStar_pos).ne'
  · exact (continuousOn_const.sub (continuousOn_pow 2)).mul
      (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
  · have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have h2 : 0 < √(1 + 6 * y ^ 2 + y ^ 4) := Real.sqrt_pos.mpr (by positivity)
    positivity

/-- Global lower bound `(1 - y²) WslitWA prob.w (nullAmp prob) y ≥ c_W > 0` on `(0, 1)` (`ctu:moduli`). -/
lemma gw_Wslit_lower (prob : FixedWeightProblem) :
    ∃ cW : ℝ, 0 < cW ∧ ∀ y ∈ Ioo (0 : ℝ) 1, cW ≤ (1 - y ^ 2) * WslitWA prob.w (nullAmp prob) y := by
  obtain ⟨lo, hlo, hAlo⟩ := (jetAmplitude_nullAmp prob).lower
  have hAξ : 0 < nullAmp prob xiStar := lt_of_lt_of_le hlo (hAlo xiStar le_rfl)
  have hξ := xiStar_pos
  have hw_exp : 0 ≤ (prob.w : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (prob.w : ℝ) := by exact_mod_cast prob.hw
    linarith
  refine ⟨(lo / nullAmp prob xiStar) / 3, by positivity, fun y hy => ?_⟩
  have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hR0 : 0 < √(1 + 6 * y ^ 2 + y ^ 4) := Real.sqrt_pos.mpr (by positivity)
  have hR3 : √(1 + 6 * y ^ 2 + y ^ 4) ≤ 3 := by
    rw [show (3 : ℝ) = √9 by norm_num]
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    exact Real.sqrt_le_sqrt (by nlinarith [hy2, sq_nonneg y, sq_nonneg (y ^ 2)])
  have hxge : xiStar ≤ xOf y := xiStar_le_xOf hy
  have hpow : 1 ≤ (xOf y / xiStar) ^ ((prob.w : ℝ) - 1 / 2) :=
    Real.one_le_rpow ((one_le_div hξ).mpr hxge) hw_exp
  have hA : lo / nullAmp prob xiStar ≤ nullAmp prob (xOf y) / nullAmp prob xiStar :=
    div_le_div_of_nonneg_right (hAlo _ hxge) hAξ.le
  have hnum : lo / nullAmp prob xiStar ≤
      (xOf y / xiStar) ^ ((prob.w : ℝ) - 1 / 2) * (nullAmp prob (xOf y) / nullAmp prob xiStar) := by
    have h0 : 0 ≤ lo / nullAmp prob xiStar := by positivity
    nlinarith
  unfold WslitWA
  rw [mul_div_assoc', mul_div_mul_left _ _ h1y.ne', div_le_div_iff₀ (by norm_num) hR0]
  have h0 : 0 ≤ lo / nullAmp prob xiStar := by positivity
  nlinarith [mul_le_mul hnum hR3 hR0.le (h0.trans hnum)]

/-! ### 2. General-weight limiting amplitude `gwB0` and secant `gwCsubUp` (`ctu:B0`, `ctu:Csub`) -/

/-- General-weight limiting edge amplitude `B_0^{(w,Q)}(s; a)` (`ctu:B0`), with the `F(v)^{w-1}`
cancellation `(F(v)/x(a))^{w-1} / (F(v)/ξ_*)^{w-1} = (ξ_*/x(a))^{w-1}` carried out explicitly. -/
noncomputable def gwB0raw (prob : FixedWeightProblem) (s a : ℂ) : ℂ :=
  let v := virV s a
  let y := yVirC v
  let F := virEdgeFC v
  let W : ℂ := (F / (xiStar : ℂ)) ^ (1 / 2 : ℂ) *
    (nullPolyExpC prob F / nullPolyExpC prob (xiStar : ℂ)) /
      ((1 - y ^ 2) * (1 + 6 * y ^ 2 + y ^ 4) ^ (1 / 2 : ℂ))
  ((xiStar : ℂ) / virXPrime a) ^ (prob.w - 1) *
    (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 * (s * F * virEdgeFC' v / y ^ 2) ^ (1 / 2 : ℂ) *
      deriv (fun σ => virV σ a) s *
      Complex.exp (Complex.I * (gwThetaOutC prob prob.hw v - s * gwPsi prob prob.hw 0 a)) / W)

/-- General-weight `B_0^{(w,Q)}(s; a)` with the removable singularity at `s = 0` filled by limit (`ctu:B0`). -/
noncomputable def gwB0 (prob : FixedWeightProblem) (s a : ℂ) : ℂ :=
  if s = 0 then limUnder (𝓝[≠] (0 : ℂ)) (fun s' => gwB0raw prob s' a) else gwB0raw prob s a

/-- Even part `B_{0,ev}^{(w,Q)}(q; a) = (B_0^{(w,Q)}(√q; a) + B_0^{(w,Q)}(-√q; a)) / 2` (`ctu:Csub`). -/
noncomputable def gwB0ev (prob : FixedWeightProblem) (q a : ℂ) : ℂ :=
  (gwB0 prob (q ^ (1 / 2 : ℂ)) a + gwB0 prob (-(q ^ (1 / 2 : ℂ))) a) / 2

/-- General-weight secant divided-difference coefficient `C^up_sub^{(w,Q)}(x)` (`ctu:Csub`, `ctu:Csub-wQ`). -/
noncomputable def gwCsubUp (prob : FixedWeightProblem) (x : ℝ) : ℝ :=
  if aOfX x = 0 then
    -2 * Real.sqrt (2 * π / (3 * x)) * (deriv (fun q : ℂ => gwB0ev prob q 0) 0).re
  else
    -2 * Real.sqrt (2 * π / (3 * x)) *
      ((gwB0ev prob 0 (aOfX x : ℂ) - gwB0ev prob (-(aOfX x : ℂ)) (aOfX x : ℂ)) / (aOfX x : ℂ)).re

/-- Jointly holomorphic ratio `gwB0Factor prob s a` such that `gwB0raw = gwB0Factor * B0raw` near `(0, 0)`. -/
noncomputable def gwB0Factor (prob : FixedWeightProblem) (s a : ℂ) : ℂ :=
  ((xiStar : ℂ) / virXPrime a) ^ (prob.w - 1) *
    (nullPolyExpC prob (xiStar : ℂ) / nullPolyExpC prob (virEdgeFC (virV s a))) *
    ((1 - Complex.exp (-(4 * π : ℂ) * virEdgeFC (virV s a))) /
      (1 - Complex.exp (-(4 * π : ℂ) * (xiStar : ℂ)))) ^ 2 *
    Complex.exp (Complex.I * ((gwThetaOutC prob prob.hw (virV s a) - virThetaOutC (virV s a)) -
      s * (gwPsi prob prob.hw 0 a - virPsi 0 a)))

/-- Smooth representative `gwAmpB0 prob s a = gwB0Factor prob s a * ampB0 s a` on a polydisc around `(0, 0)`. -/
noncomputable def gwAmpB0 (prob : FixedWeightProblem) (s a : ℂ) : ℂ :=
  gwB0Factor prob s a * ampB0 s a

/-! ### 3. Joint holomorphy of `gwAmpB0` and `C²` regularity of `gwCsubUp` -/

private lemma one_sub_exp_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    1 - Complex.exp (-(4 * π : ℂ) * z) ≠ 0 := by
  intro h0
  have h1 := congrArg norm (sub_eq_zero.mp h0).symm
  rw [Complex.norm_exp, norm_one] at h1
  have hre : (-(4 * π : ℂ) * z).re = -4 * π * z.re := by
    have : -(4 * π : ℂ) = ((-4 * π : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  rw [hre] at h1
  have hlt : Real.exp (-4 * π * z.re) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hz])
  linarith

private lemma analyticAt_virPsi_zero : AnalyticAt ℂ (virPsi 0) 0 := by
  let K : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip
  have hρ : 0 < chartParams.ρ_ψ := lt_trans chartParams.hrψ_pos chartParams.hrψ_lt
  have hspec := (chartParams.hψ_spec 0 le_rfl (by norm_num)).1
  have han : AnalyticAt ℂ (virasoroPsiEps 0) 0 :=
    hspec.analyticOnNhd isOpen_ball 0 (mem_ball_self hρ)
  have hlin : AnalyticAt ℂ (fun a : ℂ => ((K⁻¹ : ℝ) : ℂ) * a) 0 := analyticAt_const.mul analyticAt_id
  have hcomp : AnalyticAt ℂ (fun a : ℂ => ((K : ℝ) : ℂ) * virasoroPsiEps 0 (((K⁻¹ : ℝ) : ℂ) * a)) 0 :=
    analyticAt_const.mul (han.comp_of_eq hlin (by simp))
  have heq : virPsi 0 = fun a : ℂ => ((K : ℝ) : ℂ) * virasoroPsiEps 0 (((K⁻¹ : ℝ) : ℂ) * a) := by
    ext a; unfold virPsi; rw [Real.zero_rpow (by norm_num)]
  rwa [heq]

private lemma analyticAt_gwPsi_zero (prob : FixedWeightProblem) :
    AnalyticAt ℂ (gwPsi prob prob.hw 0) 0 := by
  let K : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip
  let cp := gwChartParams prob.w prob.hw (jetAmplitude_nullAmp prob)
  have hρ : 0 < cp.ρ_ψ := lt_trans cp.hrψ_pos cp.hrψ_lt
  have hspec := (cp.hψ_spec 0 le_rfl (by norm_num)).1
  have han : AnalyticAt ℂ (gwPsiEps prob.w prob.hw (jetAmplitude_nullAmp prob) 0) 0 :=
    hspec.analyticOnNhd isOpen_ball 0 (mem_ball_self hρ)
  have hlin : AnalyticAt ℂ (fun a : ℂ => ((K⁻¹ : ℝ) : ℂ) * a) 0 := analyticAt_const.mul analyticAt_id
  have hcomp : AnalyticAt ℂ (fun a : ℂ =>
      ((K : ℝ) : ℂ) * gwPsiEps prob.w prob.hw (jetAmplitude_nullAmp prob) 0 (((K⁻¹ : ℝ) : ℂ) * a)) 0 :=
    analyticAt_const.mul (han.comp_of_eq hlin (by simp))
  have heq : gwPsi prob prob.hw 0 = fun a : ℂ =>
      ((K : ℝ) : ℂ) * gwPsiEps prob.w prob.hw (jetAmplitude_nullAmp prob) 0 (((K⁻¹ : ℝ) : ℂ) * a) := by
    ext a; unfold gwPsi; rw [Real.zero_rpow (by norm_num)]
  rwa [heq]

private lemma contDiffAt_gwB0Factor (prob : FixedWeightProblem) :
    ContDiffAt ℂ 1 (fun p : ℂ × ℂ => gwB0Factor prob p.1 p.2) (0, 0) := by
  have hV_cd : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => virV p.1 p.2) (0, 0) :=
    contDiffAt_virV.of_le (by simp)
  have hF_cd : ContDiffAt ℂ 1 virEdgeFC (virV 0 0) := by
    rw [virV_zero_zero]
    exact (analyticOnNhd_virEdgeFC 0 (by simp)).contDiffAt
  have hFV_cd : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => virEdgeFC (virV p.1 p.2)) (0, 0) :=
    ContDiffAt.comp (g := virEdgeFC) (f := fun p : ℂ × ℂ => virV p.1 p.2) (0, 0) hF_cd hV_cd
  have hXp_cd : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => virXPrime p.2) (0, 0) :=
    ContDiffAt.comp (g := virXPrime) (f := fun p : ℂ × ℂ => p.2) (0, 0)
      (contDiffAt_virXPrime.of_le (by simp)) contDiffAt_snd
  have hXp_ne : virXPrime 0 ≠ 0 := by
    rw [virXPrime_zero]; exact Complex.ofReal_ne_zero.mpr xiStar_pos.ne'
  have hPow : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ((xiStar : ℂ) / virXPrime p.2) ^ (prob.w - 1)) (0, 0) :=
    (contDiffAt_const.div hXp_cd hXp_ne).pow (prob.w - 1)
  have hQ_ent : ContDiff ℂ 1 (nullPolyExpC prob) :=
    (nullPolyExpC_entire prob).contDiff
  have hQ_FV : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => nullPolyExpC prob (virEdgeFC (virV p.1 p.2))) (0, 0) :=
    hQ_ent.contDiffAt.comp (0, 0) hFV_cd
  have hQ_FV_ne : nullPolyExpC prob (virEdgeFC (virV 0 0)) ≠ 0 := by
    rw [virV_zero_zero, virEdgeFC_zero]
    exact nullPolyExpC_ne_zero prob (by simpa using xiStar_pos)
  have hQrat : ContDiffAt ℂ 1 (fun p : ℂ × ℂ =>
      nullPolyExpC prob (xiStar : ℂ) / nullPolyExpC prob (virEdgeFC (virV p.1 p.2))) (0, 0) :=
    contDiffAt_const.div hQ_FV hQ_FV_ne
  have hExp_FV : ContDiffAt ℂ 1 (fun p : ℂ × ℂ =>
      1 - Complex.exp (-(4 * π : ℂ) * virEdgeFC (virV p.1 p.2))) (0, 0) :=
    contDiffAt_const.sub (Complex.contDiff_exp.contDiffAt.comp (0, 0)
      (contDiffAt_const.mul hFV_cd))
  have hErat : ContDiffAt ℂ 1 (fun p : ℂ × ℂ =>
      ((1 - Complex.exp (-(4 * π : ℂ) * virEdgeFC (virV p.1 p.2))) /
        (1 - Complex.exp (-(4 * π : ℂ) * (xiStar : ℂ)))) ^ 2) (0, 0) :=
    (hExp_FV.div_const _).pow 2
  have hTh_gw : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => gwThetaOutC prob prob.hw (virV p.1 p.2)) (0, 0) := by
    have h1 : ContDiffAt ℂ 1 (gwThetaOutC prob prob.hw) (virV 0 0) := by
      rw [virV_zero_zero]; exact (gwThetaOutC_analyticAt prob prob.hw).contDiffAt
    exact ContDiffAt.comp (g := gwThetaOutC prob prob.hw) (f := fun p : ℂ × ℂ => virV p.1 p.2) (0, 0) h1 hV_cd
  have hTh_vir : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => virThetaOutC (virV p.1 p.2)) (0, 0) := by
    have h1 : ContDiffAt ℂ 1 virThetaOutC (virV 0 0) := by
      rw [virV_zero_zero]; exact virThetaOutC_analyticAt.contDiffAt
    exact ContDiffAt.comp (g := virThetaOutC) (f := fun p : ℂ × ℂ => virV p.1 p.2) (0, 0) h1 hV_cd
  have hPsi_gw : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => gwPsi prob prob.hw 0 p.2) (0, 0) :=
    ContDiffAt.comp (g := gwPsi prob prob.hw 0) (f := fun p : ℂ × ℂ => p.2) (0, 0)
      (analyticAt_gwPsi_zero prob).contDiffAt contDiffAt_snd
  have hPsi_vir : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => virPsi 0 p.2) (0, 0) :=
    ContDiffAt.comp (g := virPsi 0) (f := fun p : ℂ × ℂ => p.2) (0, 0)
      analyticAt_virPsi_zero.contDiffAt contDiffAt_snd
  have hPhase : ContDiffAt ℂ 1 (fun p : ℂ × ℂ =>
      Complex.exp (Complex.I * ((gwThetaOutC prob prob.hw (virV p.1 p.2) - virThetaOutC (virV p.1 p.2)) -
        p.1 * (gwPsi prob prob.hw 0 p.2 - virPsi 0 p.2)))) (0, 0) :=
    Complex.contDiff_exp.contDiffAt.comp (0, 0)
      (contDiffAt_const.mul ((hTh_gw.sub hTh_vir).sub (contDiffAt_fst.mul (hPsi_gw.sub hPsi_vir))))
  exact ((hPow.mul hQrat).mul hErat).mul hPhase

private lemma gwB0Factor_mul_B0raw (prob : FixedWeightProblem) {s a : ℂ}
    (hFre : 0 < (virEdgeFC (virV s a)).re) :
    gwB0Factor prob s a * B0raw s a = gwB0raw prob s a := by
  have hE_F_ne : 1 - Complex.exp (-(4 * π : ℂ) * virEdgeFC (virV s a)) ≠ 0 :=
    one_sub_exp_ne_zero_of_re_pos hFre
  have hE_xi_ne : 1 - Complex.exp (-(4 * π : ℂ) * (xiStar : ℂ)) ≠ 0 :=
    one_sub_exp_ne_zero_of_re_pos (by simpa using xiStar_pos)
  have hQ_F_ne : nullPolyExpC prob (virEdgeFC (virV s a)) ≠ 0 :=
    nullPolyExpC_ne_zero prob hFre
  have hQ_xi_ne : nullPolyExpC prob (xiStar : ℂ) ≠ 0 :=
    nullPolyExpC_ne_zero prob (by simpa using xiStar_pos)
  have hErat_ne : ((1 - Complex.exp (-(4 * π : ℂ) * virEdgeFC (virV s a))) /
      (1 - Complex.exp (-(4 * π : ℂ) * (xiStar : ℂ)))) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero hE_F_ne hE_xi_ne)
  have hexp :
      Complex.exp (Complex.I * ((gwThetaOutC prob prob.hw (virV s a) - virThetaOutC (virV s a)) -
        s * (gwPsi prob prob.hw 0 a - virPsi 0 a))) *
      Complex.exp (Complex.I * (virThetaOutC (virV s a) - s * virPsi 0 a)) =
      Complex.exp (Complex.I * (gwThetaOutC prob prob.hw (virV s a) - s * gwPsi prob prob.hw 0 a)) := by
    rw [← Complex.exp_add]; congr 1; ring
  unfold gwB0Factor B0raw gwB0raw
  dsimp only
  set F := virEdgeFC (virV s a)
  set y := yVirC (virV s a)
  set A := 4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 * (s * F * virEdgeFC' (virV s a) / y ^ 2) ^ (1 / 2 : ℂ) *
    deriv (fun σ => virV σ a) s
  set D := (F / (xiStar : ℂ)) ^ (1 / 2 : ℂ) / ((1 - y ^ 2) * (1 + 6 * y ^ 2 + y ^ 4) ^ (1 / 2 : ℂ))
  set E := ((1 - Complex.exp (-(4 * π : ℂ) * F)) / (1 - Complex.exp (-(4 * π : ℂ) * (xiStar : ℂ)))) ^ 2
  set Q := nullPolyExpC prob F / nullPolyExpC prob (xiStar : ℂ)
  set P := ((xiStar : ℂ) / virXPrime a) ^ (prob.w - 1)
  have hW_vir : (F / (xiStar : ℂ)) ^ (1 / 2 : ℂ) * E /
      ((1 - y ^ 2) * (1 + 6 * y ^ 2 + y ^ 4) ^ (1 / 2 : ℂ)) = D * E := by
    dsimp only [D]; ring
  have hW_gw : (F / (xiStar : ℂ)) ^ (1 / 2 : ℂ) * Q /
      ((1 - y ^ 2) * (1 + 6 * y ^ 2 + y ^ 4) ^ (1 / 2 : ℂ)) = D * Q := by
    dsimp only [D]; ring
  have hQinv : nullPolyExpC prob (xiStar : ℂ) / nullPolyExpC prob F = Q⁻¹ := by
    dsimp only [Q]; rw [inv_div]
  rw [hW_vir, hW_gw, hQinv]
  have hEcancel : E * (A * Complex.exp (Complex.I * (virThetaOutC (virV s a) - s * virPsi 0 a)) / (D * E)) =
      A * Complex.exp (Complex.I * (virThetaOutC (virV s a) - s * virPsi 0 a)) / D := by
    calc E * (A * Complex.exp (Complex.I * (virThetaOutC (virV s a) - s * virPsi 0 a)) / (D * E))
        = A * Complex.exp (Complex.I * (virThetaOutC (virV s a) - s * virPsi 0 a)) * D⁻¹ * (E * E⁻¹) := by
            rw [div_eq_mul_inv, mul_inv]; ring
      _ = A * Complex.exp (Complex.I * (virThetaOutC (virV s a) - s * virPsi 0 a)) / D := by
            rw [mul_inv_cancel₀ hErat_ne, mul_one, ← div_eq_mul_inv]
  calc P * Q⁻¹ * E *
        Complex.exp (Complex.I * ((gwThetaOutC prob prob.hw (virV s a) - virThetaOutC (virV s a)) -
          s * (gwPsi prob prob.hw 0 a - virPsi 0 a))) *
        (A * Complex.exp (Complex.I * (virThetaOutC (virV s a) - s * virPsi 0 a)) / (D * E))
      = P * Q⁻¹ *
          Complex.exp (Complex.I * ((gwThetaOutC prob prob.hw (virV s a) - virThetaOutC (virV s a)) -
            s * (gwPsi prob prob.hw 0 a - virPsi 0 a))) *
          (E * (A * Complex.exp (Complex.I * (virThetaOutC (virV s a) - s * virPsi 0 a)) / (D * E))) := by ring
    _ = P * Q⁻¹ *
          Complex.exp (Complex.I * ((gwThetaOutC prob prob.hw (virV s a) - virThetaOutC (virV s a)) -
            s * (gwPsi prob prob.hw 0 a - virPsi 0 a))) *
          (A * Complex.exp (Complex.I * (virThetaOutC (virV s a) - s * virPsi 0 a)) / D) := by rw [hEcancel]
    _ = P * (A * (Complex.exp (Complex.I * ((gwThetaOutC prob prob.hw (virV s a) - virThetaOutC (virV s a)) -
            s * (gwPsi prob prob.hw 0 a - virPsi 0 a))) *
          Complex.exp (Complex.I * (virThetaOutC (virV s a) - s * virPsi 0 a))) * (D⁻¹ * Q⁻¹)) := by
          rw [div_eq_mul_inv]; ring
    _ = P * (A * Complex.exp (Complex.I * (gwThetaOutC prob prob.hw (virV s a) - s * gwPsi prob prob.hw 0 a)) /
          (D * Q)) := by
          rw [hexp, ← mul_inv_rev, mul_comm Q D, ← div_eq_mul_inv]

/-- Joint `C¹` smoothness of `gwAmpB0 prob` and identification `gwB0 = gwAmpB0` on a polydisc. -/
private lemma gwAmpB0_smooth_and_eq (prob : FixedWeightProblem) :
    ∃ r : ℝ, 0 < r ∧
      (∀ s a : ℂ, ‖s‖ < r → ‖a‖ < r →
        ContDiffAt ℂ 1 (fun p : ℂ × ℂ => gwAmpB0 prob p.1 p.2) (s, a)) ∧
      (∀ a : ℝ, |a| < r → ∀ s : ℂ, ‖s‖ < r → gwB0 prob s (a : ℂ) = gwAmpB0 prob s (a : ℂ)) := by
  obtain ⟨r₃, _C₃, hr₃, _hC₃, h₃⟩ := ampB0_smooth
  obtain ⟨r₁, hr₁, h₁⟩ := ampB0_eq_B0raw
  have hFcd_ev : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      ContDiffAt ℂ 1 (fun q : ℂ × ℂ => gwB0Factor prob q.1 q.2) p :=
    (contDiffAt_gwB0Factor prob).eventually (by simp)
  have hFre_ev : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), 0 < (virEdgeFC (virV p.1 p.2)).re := by
    have hV_c : ContinuousAt (fun p : ℂ × ℂ => virV p.1 p.2) (0, 0) := contDiffAt_virV.continuousAt
    have hF_c : ContinuousAt virEdgeFC (virV 0 0) := by
      rw [virV_zero_zero]; exact (analyticOnNhd_virEdgeFC 0 (by simp)).continuousAt
    have hc : ContinuousAt (fun p : ℂ × ℂ => (virEdgeFC (virV p.1 p.2)).re) (0, 0) :=
      Complex.continuous_re.continuousAt.comp
        (ContinuousAt.comp (g := virEdgeFC) (f := fun p : ℂ × ℂ => virV p.1 p.2) hF_c hV_c)
    have h0 : 0 < (virEdgeFC (virV 0 0)).re := by
      rw [virV_zero_zero, virEdgeFC_zero, Complex.ofReal_re]; exact xiStar_pos
    exact hc.eventually (isOpen_Ioi.mem_nhds h0)
  obtain ⟨rF, hrF, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hFcd_ev.and hFre_ev)
  set r : ℝ := min (min r₁ r₃) rF with hrdef
  have hrpos : 0 < r := lt_min (lt_min hr₁ hr₃) hrF
  have hrr1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrr3 : r ≤ r₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hrrF : r ≤ rF := min_le_right _ _
  have hpair : ∀ {s a : ℂ}, ‖s‖ < r → ‖a‖ < r →
      ContDiffAt ℂ 1 (fun q : ℂ × ℂ => gwB0Factor prob q.1 q.2) (s, a) ∧
      0 < (virEdgeFC (virV s a)).re := by
    intro s a hs ha
    have hp : (s, a) ∈ ball ((0 : ℂ), (0 : ℂ)) rF := by
      rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨hs.trans_le hrrF, ha.trans_le hrrF⟩
    exact hball _ hp
  have hsm : ∀ s a : ℂ, ‖s‖ < r → ‖a‖ < r →
      ContDiffAt ℂ 1 (fun p : ℂ × ℂ => gwAmpB0 prob p.1 p.2) (s, a) := fun s a hs ha =>
    (hpair hs ha).1.mul (h₃ s a (hs.trans_le hrr3) (ha.trans_le hrr3)).2
  have hraw : ∀ a : ℝ, |a| < r → ∀ s : ℂ, ‖s‖ < r → s ≠ 0 →
      gwAmpB0 prob s (a : ℂ) = gwB0raw prob s (a : ℂ) := by
    intro a ha s hs hs0
    have haC : ‖(a : ℂ)‖ < r := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha
    unfold gwAmpB0
    rw [h₁ a (ha.trans_le hrr1) s (hs.trans_le hrr1) hs0]
    exact gwB0Factor_mul_B0raw prob (hpair hs haC).2
  refine ⟨r, hrpos, hsm, fun a ha s hs => ?_⟩
  have haC : ‖(a : ℂ)‖ < r := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha
  by_cases hs0 : s = 0
  · subst hs0
    have hcont : ContinuousAt (fun t : ℂ => gwAmpB0 prob t (a : ℂ)) 0 := by
      have hd := hsm 0 (a : ℂ) (by simpa using hrpos) haC
      have hi : ContinuousAt (fun t : ℂ => (t, (a : ℂ))) 0 :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact ContinuousAt.comp (g := fun p : ℂ × ℂ => gwAmpB0 prob p.1 p.2)
        (f := fun t : ℂ => (t, (a : ℂ))) (x := 0) hd.continuousAt hi
    have hlim : Tendsto (fun s' : ℂ => gwB0raw prob s' (a : ℂ)) (𝓝[≠] (0 : ℂ))
        (𝓝 (gwAmpB0 prob 0 (a : ℂ))) := by
      refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hrpos),
        self_mem_nhdsWithin] with t ht ht0
      exact hraw a ha t (mem_ball_zero_iff.mp ht) ht0
    simp only [gwB0, ↓reduceIte]
    exact hlim.limUnder_eq
  · simp only [gwB0, hs0, ↓reduceIte]
    exact (hraw a ha s hs hs0).symm

/-- Holomorphic extension of the general-weight secant function `a ↦ [-a, 0] Ev B_0^{(w,Q)}(·, a)`
(`ctu:Csub`, general-weight analogue of `UpperCsubHolo`). -/
private lemma gwCsubUp_holo (prob : FixedWeightProblem) :
    ∃ (G : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ G (ball 0 ρ) ∧
      ∀ a : ℝ, |a| < ρ → G (a : ℂ) =
        if a = 0 then deriv (fun q : ℂ => gwB0ev prob q 0) 0
        else (gwB0ev prob 0 (a : ℂ) - gwB0ev prob (-(a : ℂ)) (a : ℂ)) / (a : ℂ) := by
  obtain ⟨r₀, hr₀, hsm, hB0eq⟩ := gwAmpB0_smooth_and_eq prob
  set r : ℝ := min r₀ 1 with hr
  have hrpos : 0 < r := lt_min hr₀ one_pos
  have hrr0 : r ≤ r₀ := min_le_left _ _
  have hr1 : r ≤ 1 := min_le_right _ _
  set ρ : ℝ := r / 2 with hρ
  have hρpos : 0 < ρ := half_pos hrpos
  have hρr : ρ < r := half_lt_self hrpos
  have hρ2 : ρ ^ 2 = r ^ 2 / 4 := by rw [hρ]; ring
  have hρ2r : ρ ^ 2 ≤ r := by rw [hρ2]; nlinarith only [hr1, hrpos]
  have hnc : ∀ t : ℝ, ‖cpt ρ (t : ℂ)‖ = ρ := fun t => norm_cpt ρ hρpos.le t
  set G : ℂ → ℂ := fun a => ∫ t in (0 : ℝ)..1,
    gwAmpB0 prob (cpt ρ (t : ℂ)) a / ((cpt ρ (t : ℂ)) ^ 2 + a) with hG
  have hne : ∀ (t : ℝ) (a : ℂ), ‖a‖ < ρ ^ 2 → (cpt ρ (t : ℂ)) ^ 2 + a ≠ 0 := by
    intro t a ha h
    have h1 : ‖(cpt ρ (t : ℂ)) ^ 2‖ = ρ ^ 2 := by rw [norm_pow, hnc]
    have h2 : (cpt ρ (t : ℂ)) ^ 2 = -a := by linear_combination h
    rw [h2, norm_neg] at h1
    linarith
  have hGcd : ∀ a : ℂ, ‖a‖ < ρ ^ 2 → ContDiffAt ℂ 1 G a := by
    intro a ha
    have := contDiffAt_segInt_nat (E := ℂ) (u0 := a)
      (F := fun a τ => gwAmpB0 prob (cpt ρ τ) a / ((cpt ρ τ) ^ 2 + a)) 1 (fun t _ => by
        have hcpt : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => cpt ρ p.2) (a, (t : ℂ)) :=
          ((contDiff_cpt ρ).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _ contDiff_snd.contDiffAt
        have hm : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => (cpt ρ p.2, p.1)) (a, (t : ℂ)) :=
          hcpt.prodMk contDiff_fst.contDiffAt
        have hA : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => gwAmpB0 prob p.1 p.2) (cpt ρ (t : ℂ), a) :=
          hsm _ a (by rw [hnc t]; exact hρr.trans_le hrr0) (ha.trans_le (hρ2r.trans hrr0))
        have h1 : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => gwAmpB0 prob (cpt ρ p.2) p.1) (a, (t : ℂ)) :=
          ContDiffAt.comp (g := fun p : ℂ × ℂ => gwAmpB0 prob p.1 p.2)
            (f := fun p : ℂ × ℂ => (cpt ρ p.2, p.1)) (a, (t : ℂ)) hA hm
        have h2 : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => (cpt ρ p.2) ^ 2 + p.1) (a, (t : ℂ)) :=
          (hcpt.pow 2).add contDiff_fst.contDiffAt
        exact h1.div h2 (hne t a ha))
    simpa using this
  have hGd : DifferentiableOn ℂ G (ball 0 (ρ ^ 2)) := fun a ha =>
    ((hGcd a (mem_ball_zero_iff.mp ha)).differentiableAt (by simp)).differentiableWithinAt
  have hHd : ∀ a : ℂ, ‖a‖ < r → DifferentiableOn ℂ (fun s => gwAmpB0 prob s a) (ball 0 r) := by
    intro a ha s hs
    have hh := hsm s a ((mem_ball_zero_iff.mp hs).trans_le hrr0) (ha.trans_le hrr0)
    have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => gwAmpB0 prob p.1 p.2) (s, a) :=
      hh.differentiableAt (by simp)
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, a)) s :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => gwAmpB0 prob p.1 p.2)
      (f := fun t : ℂ => (t, a)) s hd hi).differentiableWithinAt
  have hcptc : Continuous (fun t : ℝ => cpt ρ (t : ℂ)) :=
    ((contDiff_cpt ρ).continuous).comp Complex.continuous_ofReal
  have hHc : ∀ a : ℂ, ‖a‖ < r → Continuous (fun t : ℝ => gwAmpB0 prob (cpt ρ (t : ℂ)) a) := fun a ha =>
    ContinuousOn.comp_continuous (hHd a ha).continuousOn hcptc
      (fun t => by rw [mem_ball_zero_iff, hnc]; exact hρr)
  have hne0 : ∀ t : ℝ, (cpt ρ (t : ℂ)) ^ 2 ≠ 0 := fun t => by
    have : ‖(cpt ρ (t : ℂ)) ^ 2‖ = ρ ^ 2 := by rw [norm_pow, hnc]
    intro h; rw [h] at this; simp at this; exact hρpos.ne' (by nlinarith only [this, hρpos])
  have hB0ev : ∀ a : ℝ, |a| < ρ ^ 2 → ∀ q : ℂ, ‖q‖ < ρ ^ 2 →
      gwB0ev prob q (a : ℂ) = cauchyEven ρ (fun s => gwAmpB0 prob s (a : ℂ)) q := by
    intro a ha q hq
    have ha0 : |a| < r₀ := ha.trans_le (hρ2r.trans hrr0)
    have hq0 : q ∈ ball (0 : ℂ) (r₀ ^ 2) := by
      rw [mem_ball_zero_iff]
      exact hq.trans_le (by rw [hρ2]; nlinarith only [hrr0, hrpos])
    have hw : ‖q ^ (2⁻¹ : ℂ)‖ < r₀ := mem_ball_zero_iff.mp (norm_cpow_inv_two_lt hr₀.le hq0)
    have hw' : ‖-(q ^ (2⁻¹ : ℂ))‖ < r₀ := by rwa [norm_neg]
    have haC : ‖(a : ℂ)‖ < r := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact ha.trans_le hρ2r
    have hev_eq : gwB0ev prob q (a : ℂ) = evenPart (fun s => gwAmpB0 prob s (a : ℂ)) q := by
      unfold gwB0ev evenPart evenKernel
      rw [show (1 / 2 : ℂ) = 2⁻¹ by norm_num, hB0eq a ha0 _ hw, hB0eq a ha0 _ hw']
    rw [hev_eq, cauchyEven_eq hρpos hρr (hHd a haC) hq]
  refine ⟨G, ρ ^ 2, by positivity, hGd, fun a ha => ?_⟩
  have haC : ‖(a : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact ha.trans_le hρ2r
  have haC2 : ‖(a : ℂ)‖ < ρ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha
  have hneq : ∀ (t : ℝ) (q : ℂ), ‖q‖ < ρ ^ 2 → (cpt ρ (t : ℂ)) ^ 2 - q ≠ 0 := fun t q hq => by
    have := hne t (-q) (by rwa [norm_neg])
    rwa [← sub_eq_add_neg] at this
  have hcontq : ∀ (a : ℂ) (q : ℂ), ‖a‖ < r → ‖q‖ < ρ ^ 2 →
      Continuous (fun t : ℝ => gwAmpB0 prob (cpt ρ (t : ℂ)) a *
        ((cpt ρ (t : ℂ)) ^ 2 / ((cpt ρ (t : ℂ)) ^ 2 - q))) := fun a q ha hq =>
    (hHc a ha).mul ((hcptc.pow 2).div ((hcptc.pow 2).sub continuous_const) (fun t => hneq t q hq))
  by_cases ha0 : a = 0
  · subst ha0
    simp only [Complex.ofReal_zero, ite_true]
    set H0 : ℂ → ℂ := fun s => gwAmpB0 prob s ((0 : ℝ) : ℂ) with hH0
    set Ψ : ℂ → ℂ := fun q => ∫ t in (0 : ℝ)..1,
      gwAmpB0 prob (cpt ρ (t : ℂ)) ((0 : ℝ) : ℂ) / ((cpt ρ (t : ℂ)) ^ 2 - q) with hΨ
    have hΨc : ContinuousAt Ψ 0 := by
      have := contDiffAt_segInt_nat (E := ℂ) (u0 := 0)
        (F := fun q τ => gwAmpB0 prob (cpt ρ τ) ((0 : ℝ) : ℂ) / ((cpt ρ τ) ^ 2 - q)) 1 (fun t _ => by
          have hcpt : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => cpt ρ p.2) (0, (t : ℂ)) :=
            ((contDiff_cpt ρ).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _ contDiff_snd.contDiffAt
          have hm : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => (cpt ρ p.2, ((0 : ℝ) : ℂ))) (0, (t : ℂ)) :=
            hcpt.prodMk contDiffAt_const
          have hA : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => gwAmpB0 prob p.1 p.2) (cpt ρ (t : ℂ), ((0 : ℝ) : ℂ)) :=
            hsm _ _ (by rw [hnc t]; exact hρr.trans_le hrr0) (by simpa using hr₀)
          have h1 : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => gwAmpB0 prob (cpt ρ p.2) ((0 : ℝ) : ℂ)) (0, (t : ℂ)) :=
            ContDiffAt.comp (g := fun p : ℂ × ℂ => gwAmpB0 prob p.1 p.2)
              (f := fun p : ℂ × ℂ => (cpt ρ p.2, ((0 : ℝ) : ℂ))) (0, (t : ℂ)) hA hm
          have h2 : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => (cpt ρ p.2) ^ 2 - p.1) (0, (t : ℂ)) :=
            (hcpt.pow 2).sub contDiff_fst.contDiffAt
          exact h1.div h2 (hneq t 0 (by rw [norm_zero]; positivity)))
      exact this.continuousAt
    set Φ : ℂ → ℂ := fun q => cauchyEven ρ H0 q with hΦ
    have hr0' : ‖((0 : ℝ) : ℂ)‖ < r := by rw [Complex.norm_real]; simpa using hrpos
    have hslope : ∀ q : ℂ, q ≠ 0 → ‖q‖ < ρ ^ 2 → (q - 0)⁻¹ • (Φ q - Φ 0) = Ψ q := by
      intro q hq0 hq
      have h0 : ‖(0 : ℂ)‖ < ρ ^ 2 := by rw [norm_zero]; positivity
      have key : Φ q - Φ 0 = q * Ψ q := by
        simp only [hΦ, hΨ, cauchyEven]
        rw [← intervalIntegral.integral_sub ((hcontq _ _ hr0' hq).intervalIntegrable _ _)
          ((hcontq _ _ hr0' h0).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        have h1 := hne0 t
        have h1' : cpt ρ (t : ℂ) ≠ 0 := fun h => h1 (by rw [h]; norm_num)
        have h2 := hneq t q hq
        rw [sub_zero]
        field_simp
        ring
      rw [key, smul_eq_mul, sub_zero]
      field_simp
    have hder : HasDerivAt Φ (Ψ 0) 0 := by
      rw [hasDerivAt_iff_tendsto_slope]
      refine (hΨc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < ρ ^ 2))] with q hq1 hq2
      exact (hslope q hq1 (mem_ball_zero_iff.mp hq2)).symm
    have hev : (fun q : ℂ => gwB0ev prob q 0) =ᶠ[𝓝 0] Φ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < ρ ^ 2)] with q hq
      have := hB0ev 0 (by simpa using (by positivity : (0 : ℝ) < ρ ^ 2)) q (mem_ball_zero_iff.mp hq)
      have e : H0 = fun s => gwAmpB0 prob s 0 := by simp [hH0]
      rw [hΦ]; simp only; rw [e]; simpa using this
    rw [(hder.congr_of_eventuallyEq hev).deriv]
    simp [hG, hΨ]
  · simp only [ha0, ite_false]
    have hq0 : ‖(0 : ℂ)‖ < ρ ^ 2 := by simp; positivity
    have hqa : ‖-(a : ℂ)‖ < ρ ^ 2 := by rw [norm_neg]; exact haC2
    rw [hB0ev a ha 0 hq0, hB0ev a ha _ hqa, eq_div_iff (Complex.ofReal_ne_zero.mpr ha0)]
    unfold cauchyEven
    rw [← intervalIntegral.integral_sub ((hcontq _ _ haC hq0).intervalIntegrable _ _)
      ((hcontq _ _ haC hqa).intervalIntegrable _ _), hG, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    have h1 := hne0 t
    have h1' : cpt ρ (t : ℂ) ≠ 0 := fun h => h1 (by rw [h]; norm_num)
    have h2 := hne t a haC2
    rw [sub_zero, sub_neg_eq_add]
    field_simp
    ring

/-- **Unconditional `C²` regularity of `gwCsubUp prob`** near `ξ_*` (`ctu:Csub`, `ctu:Csub-wQ`):
for every `prob : FixedWeightProblem`, `gwCsubUp prob` is `C²` on `[ξ_* - r_0, ξ_* + r_0]` with
`|gwCsubUp prob|, |gwCsubUp' prob|, |gwCsubUp'' prob| ≤ C`. -/
theorem gwCsubUp_reg (prob : FixedWeightProblem) :
    ∃ r0 C : ℝ, 0 < r0 ∧ 0 < C ∧
      ContDiffOn ℝ 2 (gwCsubUp prob) (Icc (xiStar - r0) (xiStar + r0)) ∧
      ∀ x ∈ Icc (xiStar - r0) (xiStar + r0),
        |gwCsubUp prob x| ≤ C ∧
        |derivWithin (gwCsubUp prob) (Icc (xiStar - r0) (xiStar + r0)) x| ≤ C ∧
        |iteratedDerivWithin 2 (gwCsubUp prob) (Icc (xiStar - r0) (xiStar + r0)) x| ≤ C := by
  obtain ⟨G, ρ, hρ, hGd, hGeq⟩ := gwCsubUp_holo prob
  obtain ⟨r, κ, B, hr, hκ, hB, H⟩ := aOfX_c2
  have hξ := xiStar_pos
  set ρ' : ℝ := ρ / 2 with hρ'
  have hρ'pos : 0 < ρ' := half_pos hρ
  have hGc : ContinuousOn G (closedBall (0 : ℂ) ρ') :=
    hGd.continuousOn.mono (closedBall_subset_ball (half_lt_self hρ))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ').exists_bound_of_continuousOn hGc
  have hGb : ∀ z ∈ ball (0 : ℂ) ρ', ‖G z‖ ≤ max M 0 := fun z hz =>
    (hM z (ball_subset_closedBall hz)).trans (le_max_left _ _)
  have hGd' : DifferentiableOn ℂ G (ball 0 ρ') := hGd.mono (ball_subset_ball (half_le_self hρ.le))
  set rw : ℝ := min (min r (xiStar / 2)) (κ * (ρ' / 8)) with hrw
  have hrwpos : 0 < rw := lt_min (lt_min hr (by positivity)) (by positivity)
  have hcd : ∀ x : ℝ, |x - xiStar| < rw → ContDiffAt ℝ 2 (gwCsubUp prob) x := by
    intro x hx
    have hxr : |x - xiStar| < r := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hxξ : |x - xiStar| < xiStar / 2 := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hxκ : |x - xiStar| < κ * (ρ' / 8) := hx.trans_le (min_le_right _ _)
    have hx0 : 0 < x := by have := (abs_lt.mp hxξ).1; linarith
    obtain ⟨hcx, hk, -, -⟩ := H x hxr
    have hau : |aOfX x| < ρ' / 4 := by
      by_contra hcon
      push Not at hcon
      nlinarith only [hk, hxκ, hcon, hκ, mul_le_mul_of_nonneg_left hcon hκ.le, mul_pos hκ hρ'pos]
    obtain ⟨hcH, -, -⟩ := real_chain_bounds hρ'pos hGd' hGb hcx hau
    have hcc : ContDiffAt ℝ 2 (fun y : ℝ => -2 * Real.sqrt (2 * π / (3 * y))) x := by
      have h1 : ContDiffAt ℝ 2 (fun y : ℝ => 2 * π / (3 * y)) x :=
        contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (by positivity)
      exact contDiffAt_const.mul (h1.sqrt (by positivity))
    have hprod := hcc.mul hcH
    refine hprod.congr_of_eventuallyEq ?_
    have hmem : ball xiStar rw ∈ 𝓝 x := isOpen_ball.mem_nhds (by simpa [Real.dist_eq] using hx)
    filter_upwards [hmem] with y hy
    have hy' : |y - xiStar| < rw := by simpa [Real.dist_eq] using hy
    have hyr : |y - xiStar| < r := hy'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hyκ : |y - xiStar| < κ * (ρ' / 8) := hy'.trans_le (min_le_right _ _)
    obtain ⟨-, hky, -, -⟩ := H y hyr
    have hay : |aOfX y| < ρ := by
      by_contra hcon
      push Not at hcon
      nlinarith only [hky, hyκ, hcon, hκ, hρ'pos, hρ', mul_le_mul_of_nonneg_left hcon hκ.le,
        mul_pos hκ hρ'pos]
    have := hGeq (aOfX y) hay
    show gwCsubUp prob y = (-2 * Real.sqrt (2 * π / (3 * y))) * (G (aOfX y : ℂ)).re
    rw [this]
    unfold gwCsubUp
    split_ifs <;> rfl
  have hopen : IsOpen (ball xiStar rw) := isOpen_ball
  have hcdOn : ContDiffOn ℝ 2 (gwCsubUp prob) (ball xiStar rw) := fun x hx =>
    (hcd x (by simpa [Real.dist_eq] using hx)).contDiffWithinAt
  have hd1 : ContDiffOn ℝ 1 (deriv (gwCsubUp prob)) (ball xiStar rw) :=
    hcdOn.deriv_of_isOpen hopen (by norm_num)
  have hc0 : ContinuousOn (gwCsubUp prob) (ball xiStar rw) := hcdOn.continuousOn
  have hc1 : ContinuousOn (deriv (gwCsubUp prob)) (ball xiStar rw) := hd1.continuousOn
  have hc2 : ContinuousOn (deriv (deriv (gwCsubUp prob))) (ball xiStar rw) :=
    hd1.continuousOn_deriv_of_isOpen hopen le_rfl
  have hsub : closedBall xiStar (rw / 2) ⊆ ball xiStar rw := closedBall_subset_ball (half_lt_self hrwpos)
  have hK : IsCompact (closedBall xiStar (rw / 2)) := isCompact_closedBall _ _
  obtain ⟨B0, hB0⟩ := hK.exists_bound_of_continuousOn (hc0.mono hsub)
  obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn (hc1.mono hsub)
  obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn (hc2.mono hsub)
  set Cb : ℝ := max (max B0 B1) B2 + 1 with hCb
  have hCbpos : 0 < Cb := by
    have : 0 ≤ max (max B0 B1) B2 := by
      have h0 := (norm_nonneg _).trans (hB0 xiStar (by simp; positivity))
      exact h0.trans ((le_max_left _ _).trans (le_max_left _ _))
    linarith
  refine ⟨rw / 2, Cb, half_pos hrwpos, hCbpos, ?_, fun x hx => ?_⟩
  · intro x hx
    exact (hcd x (by
      have := hx.1; have := hx.2
      rw [abs_lt]; constructor <;> linarith)).contDiffWithinAt
  · have hxb : x ∈ closedBall xiStar (rw / 2) := by
      rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hxw : |x - xiStar| < rw := by
      have := hx.1; have := hx.2
      rw [abs_lt]; constructor <;> linarith
    have h0 : |gwCsubUp prob x| ≤ Cb := by
      have := hB0 x hxb; rw [Real.norm_eq_abs] at this
      have : B0 ≤ max (max B0 B1) B2 := (le_max_left _ _).trans (le_max_left _ _)
      linarith [hB0 x hxb, Real.norm_eq_abs (gwCsubUp prob x)]
    have h1 : |deriv (gwCsubUp prob) x| ≤ Cb := by
      have := hB1 x hxb; rw [Real.norm_eq_abs] at this
      have : B1 ≤ max (max B0 B1) B2 := (le_max_right _ _).trans (le_max_left _ _)
      linarith [hB1 x hxb, Real.norm_eq_abs (deriv (gwCsubUp prob) x)]
    have h2 : |deriv (deriv (gwCsubUp prob)) x| ≤ Cb := by
      have := hB2 x hxb; rw [Real.norm_eq_abs] at this
      have : B2 ≤ max (max B0 B1) B2 := le_max_right _ _
      linarith [hB2 x hxb, Real.norm_eq_abs (deriv (deriv (gwCsubUp prob)) x)]
    have hw := within_bounds (f := gwCsubUp prob) (I := Icc (xiStar - rw / 2) (xiStar + rw / 2))
      rfl hx (hcd x hxw) hCbpos.le h1 h2
    exact ⟨h0, hw.1, hw.2⟩

/-- Boundedness of `gwCsubUp prob` on `(ξ_*, ξ_* + r_0)` (direct corollary of `gwCsubUp_reg`). -/
lemma gwCsubUp_bdd (prob : FixedWeightProblem) :
    ∃ r0 C : ℝ, 0 < r0 ∧ 0 < C ∧ ∀ x : ℝ, xiStar < x → x < xiStar + r0 → |gwCsubUp prob x| ≤ C := by
  obtain ⟨r0, C, hr0, hC, -, hbd⟩ := gwCsubUp_reg prob
  exact ⟨r0, C, hr0, hC, fun x hx1 hx2 => (hbd x ⟨by linarith, by linarith⟩).1⟩

/-! ### 4. General-weight `UpperDatum` and full `E1` (`ctu:tip-window`) -/

/-- Closed-strip upper bound for `gwEeExt prob` (`norm_gwEeExt_strip_le`). -/
lemma gw_EeExt_strip_le (prob : FixedWeightProblem) :
    ∃ δ0 CE : ℝ, 0 < δ0 ∧ δ0 < 1 / 10 ∧ 0 < CE ∧
      ∀ δ : ℝ, 0 < δ → δ < δ0 → ∀ b : ℂ, |b.im| ≤ 1 / 2 →
        ‖gwEeExt prob δ b‖ ≤ CE * δ ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π) * |b.re|) := by
  obtain ⟨δ1, CE, hδ1, hδ1_10, _, hCE, hbound⟩ := norm_gwEeExt_strip_le prob
  refine ⟨δ1, CE, hδ1, hδ1_10, hCE, fun δ hδ0 hδlt b hb => ?_⟩
  have hη : 0 < etaDelta δ := (etaDelta_mem hδ0 (hδlt.trans (hδ1_10.trans (by norm_num)))).1
  have hEst := hbound δ hδ0 hδlt b (by linarith only [hb, hη])
  have hm : 0 ≤ min 1 (min ‖b - Complex.I / 2‖ ‖b + Complex.I / 2‖) := by positivity
  have hpow : (min 1 (min ‖b - Complex.I / 2‖ ‖b + Complex.I / 2‖) + δ) ^ (-(1 : ℝ) / 2) ≤
      δ ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hδ0 (le_add_of_nonneg_left hm) (by norm_num)
  have habs : (1 + |b.re|) ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num)
  refine hEst.trans ?_
  rw [neg_mul]
  calc _ ≤ CE * δ ^ (-(1 : ℝ) / 2) * (1 * Real.exp (-(2 * π * |b.re|))) := by gcongr
    _ = _ := by rw [one_mul]

/-- General-weight `δ`-independent smooth envelope factor
`gwAmpFix prob b = ampFix b * (R4cStrip b ^ (2 * (prob.w - 1)))⁻¹ * exp (-L_Q_Refl prob b)`
(`cts:smooth-env` (2), `ctu:smooth-env`). -/
noncomputable def gwAmpFix (prob : FixedWeightProblem) (b : ℂ) : ℂ :=
  FiveTerm.ampFix b * (R4cStrip b ^ (2 * (prob.w - 1)))⁻¹ * Complex.exp (-L_Q_Refl prob b)

lemma gwEeExt_factor (prob : FixedWeightProblem) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    {b : ℂ} (hb : b ∈ bandUpper (1 / 16)) (hlt : b.im < 1 / 2 + etaDelta δ) :
    gwEeExt prob δ b *
        Complex.exp ((gwOuterStripDatum prob).DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b) =
      (1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ)) * gwAmpFix prob b := by
  have hb8 : b ∈ bandUpper (1 / 8) := lt_trans (show |b.im - 1 / 2| < 1 / 16 from hb) (by norm_num)
  have hb_strip : b ∈ imStrip := by
    have := abs_lt.mp (show |b.im - 1 / 2| < 1 / 16 from hb)
    exact ⟨by linarith, by linarith⟩
  have hδ4 : δ < 1 / 4 := by linarith
  have hfac := virasoroUpperDatum.hEeExt_factor hδ0 hδ1 hb hlt
  change EeExt δ b * Complex.exp (DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b) =
    (1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ)) * FiveTerm.ampFix b at hfac
  have hdp := DeltaPhi_sub_eq_diff prob hδ0 hδ4 hb_strip
  unfold gwEeExt gwAmpFix
  rw [R_ext_eq_R_upper prob hb8]
  unfold R_upper
  have hexp :
      Complex.exp (-L_Q_Refl prob b + DeltaPhi_diff prob b) *
        Complex.exp ((gwOuterStripDatum prob).DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b) =
      Complex.exp (DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b) *
        Complex.exp (-L_Q_Refl prob b) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← hdp]
    congr 1
    change -L_Q_Refl prob b + (DeltaPhi δ b - (gwOuterStripDatum prob).DeltaPhi δ b) +
      ((gwOuterStripDatum prob).DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b) = _
    ring
  calc EeExt δ b * ((R4cStrip b ^ (2 * (prob.w - 1)))⁻¹ * Complex.exp (-L_Q_Refl prob b + DeltaPhi_diff prob b)) *
        Complex.exp ((gwOuterStripDatum prob).DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b)
      = EeExt δ b * (R4cStrip b ^ (2 * (prob.w - 1)))⁻¹ *
          (Complex.exp (-L_Q_Refl prob b + DeltaPhi_diff prob b) *
            Complex.exp ((gwOuterStripDatum prob).DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b)) := by ring
    _ = (EeExt δ b * Complex.exp (DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b)) *
          (R4cStrip b ^ (2 * (prob.w - 1)))⁻¹ * Complex.exp (-L_Q_Refl prob b) := by rw [hexp]; ring
    _ = (1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ)) *
          (FiveTerm.ampFix b * (R4cStrip b ^ (2 * (prob.w - 1)))⁻¹ * Complex.exp (-L_Q_Refl prob b)) := by
          rw [hfac]; ring

lemma differentiableOn_gwAmpFix (prob : FixedWeightProblem) :
    DifferentiableOn ℂ (gwAmpFix prob) (bandUpper (1 / 8)) := by
  intro b hb
  have hopen8 : IsOpen (bandUpper (1 / 8)) :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hopen4 : IsOpen (bandUpper (1 / 4)) :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hb4 : b ∈ bandUpper (1 / 4) := lt_trans (show |b.im - 1 / 2| < 1 / 8 from hb) (by norm_num)
  have h1 : DifferentiableAt ℂ FiveTerm.ampFix b :=
    FiveTerm.differentiableOn_ampFix.differentiableAt (hopen8.mem_nhds hb)
  have h2 : DifferentiableAt ℂ R4cStrip b :=
    differentiableOn_R4cStrip.differentiableAt (hopen4.mem_nhds hb4)
  have h3 : DifferentiableAt ℂ (L_Q_Refl prob) b :=
    (differentiableOn_L_Q_Refl prob).differentiableAt (hopen8.mem_nhds hb)
  unfold gwAmpFix
  exact ((h1.mul ((h2.pow (2 * (prob.w - 1))).inv (pow_ne_zero _ (R4cStrip_ne_zero hb4)))).mul
    h3.neg.cexp).differentiableWithinAt

private lemma norm_deriv_L_Q_Refl_le (prob : FixedWeightProblem) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 20 →
      ‖deriv (L_Q_Refl prob) b‖ + ‖deriv (deriv (L_Q_Refl prob)) b‖ ≤ C := by
  obtain ⟨M, hM_pos, hM⟩ := abs_re_L_Q_Refl_le prob
  set A : ℝ := 4 * (2 * M) with hA
  set R : ℝ := 1 / 100 with hR
  have hR_pos : 0 < R := by norm_num [hR]
  refine ⟨A * (4 / R) + 2 * A * (4 / R) ^ 2, by positivity, fun b hb => ?_⟩
  set g : ℂ → ℂ := fun z => L_Q_Refl prob (b + z) - L_Q_Refl prob b
  have hsub16 : ∀ z ∈ ball (0 : ℂ) R, |(b + z).im - 1 / 2| ≤ 1 / 16 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have him : |(b + z).im - 1 / 2| ≤ |b.im - 1 / 2| + |z.im| := by
      rw [Complex.add_im, show b.im + z.im - 1 / 2 = (b.im - 1 / 2) + z.im by ring]
      exact abs_add_le _ _
    have hz_im : |z.im| < 1 / 100 := (Complex.abs_im_le_norm z).trans_lt hz
    linarith
  have hsub8 : ∀ z ∈ ball (0 : ℂ) R, b + z ∈ bandUpper (1 / 8) := fun z hz =>
    lt_of_le_of_lt (hsub16 z hz) (by norm_num)
  have hgd : DifferentiableOn ℂ g (ball (0 : ℂ) R) :=
    ((differentiableOn_L_Q_Refl prob).comp (by fun_prop) fun z hz => hsub8 z hz).sub_const _
  have hmaps : Set.MapsTo g (ball (0 : ℂ) R) {w : ℂ | w.re ≤ 2 * M} := by
    intro z hz
    show (L_Q_Refl prob (b + z) - L_Q_Refl prob b).re ≤ 2 * M
    rw [Complex.sub_re]
    have h1 := (abs_le.mp (hM (b + z) (hsub16 z hz))).2
    have h2 := (abs_le.mp (hM b (hb.trans (by norm_num)))).1
    linarith
  have hA_bd : ∀ z ∈ ball (0 : ℂ) (R / 2), ‖g z‖ ≤ A := by
    intro z hz
    have hzR : z ∈ ball (0 : ℂ) R := ball_subset_ball (by norm_num) hz
    have hBC := Complex.borelCaratheodory (by linarith : 0 < 2 * M) hgd hmaps hR_pos hzR
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, norm_zero, zero_mul, zero_div, add_zero] at hBC
    rw [mem_ball_zero_iff] at hz
    have hden : R / 2 ≤ R - ‖z‖ := by linarith
    have h1 : 2 * (2 * M) * ‖z‖ / (R - ‖z‖) ≤ 2 * (2 * M) * (R / 2) / (R / 2) :=
      div_le_div₀ (by positivity) (by nlinarith) (by positivity) hden
    have h2 : 2 * (2 * M) * (R / 2) / (R / 2) ≤ A := by
      have : R / 2 ≠ 0 := by positivity
      rw [mul_div_cancel_right₀ _ this]
      linarith
    linarith
  have hc1 := Hadamard.norm_iteratedDeriv_le_ball hR_pos hgd hA_bd (z := 0) (by simp [hR]) 1
  have hc2 := Hadamard.norm_iteratedDeriv_le_ball hR_pos hgd hA_bd (z := 0) (by simp [hR]) 2
  rw [iteratedDeriv_one] at hc1
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hc2
  have hopen8 : IsOpen (bandUpper (1 / 8)) :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hb8 : b ∈ bandUpper (1 / 8) := lt_of_le_of_lt hb (by norm_num)
  have heq1 : deriv g 0 = deriv (L_Q_Refl prob) b := by
    have hdiff := (differentiableOn_L_Q_Refl prob).differentiableAt (hopen8.mem_nhds hb8)
    have h1 : HasDerivAt g (deriv (L_Q_Refl prob) b) 0 := by
      have h_add : HasDerivAt (fun z : ℂ => b + z) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add b
      simpa [g] using (hdiff.hasDerivAt.comp_of_eq (0 : ℂ) h_add (by simp)).sub_const (L_Q_Refl prob b)
    exact h1.deriv
  have heq2 : deriv (deriv g) 0 = deriv (deriv (L_Q_Refl prob)) b := by
    have hev : deriv g =ᶠ[𝓝 (0 : ℂ)] fun z => deriv (L_Q_Refl prob) (b + z) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR_pos)] with z hz
      have hdiff := (differentiableOn_L_Q_Refl prob).differentiableAt (hopen8.mem_nhds (hsub8 z hz))
      have h_add : HasDerivAt (fun w : ℂ => b + w) 1 z := (hasDerivAt_id z).const_add b
      have h1 : HasDerivAt g (deriv (L_Q_Refl prob) (b + z)) z := by
        simpa [g] using (hdiff.hasDerivAt.comp z h_add).sub_const (L_Q_Refl prob b)
      exact h1.deriv
    rw [hev.deriv_eq]
    have hdiff2 := ((differentiableOn_L_Q_Refl prob).deriv hopen8).differentiableAt (hopen8.mem_nhds hb8)
    have h_add : HasDerivAt (fun z : ℂ => b + z) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add b
    have h2 : HasDerivAt (fun z => deriv (L_Q_Refl prob) (b + z)) (deriv (deriv (L_Q_Refl prob)) b) 0 := by
      simpa [Function.comp_def] using hdiff2.hasDerivAt.comp_of_eq (0 : ℂ) h_add (by simp)
    exact h2.deriv
  rw [heq1] at hc1
  rw [heq2] at hc2
  simp only [Nat.factorial, Nat.cast_one, pow_one, mul_one] at hc1 hc2
  linarith

lemma gwAmpFix_logDeriv (prob : FixedWeightProblem) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 20 → gwAmpFix prob b ≠ 0) ∧
      (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 20 →
        ‖deriv (gwAmpFix prob) b / gwAmpFix prob b‖ ≤ C ∧
        ‖deriv (fun z => deriv (gwAmpFix prob) z / gwAmpFix prob z) b‖ ≤ C) := by
  obtain ⟨Cv, hCv, hv_ne, hv_ld⟩ := virasoro_ampFix_logDeriv
  obtain ⟨CB, hCB, hB⟩ := norm_logDeriv_R4cStrip_le
  obtain ⟨CQ, hCQ, hQ⟩ := norm_deriv_L_Q_Refl_le prob
  have hopen16 : IsOpen (bandUpper (1 / 16)) :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hopen8 : IsOpen (bandUpper (1 / 8)) :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hopen4 : IsOpen (bandUpper (1 / 4)) :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  set k : ℕ := 2 * (prob.w - 1) with hkdef
  have hne20 : ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 20 → gwAmpFix prob b ≠ 0 := fun b hb => by
    unfold gwAmpFix
    exact mul_ne_zero (mul_ne_zero (hv_ne b hb)
      (inv_ne_zero (pow_ne_zero _ (R4cStrip_ne_zero (lt_of_le_of_lt hb (by norm_num))))))
      (Complex.exp_ne_zero _)
  have hld_eq : ∀ z : ℂ, z ∈ bandUpper (1 / 16) → FiveTerm.ampFix z ≠ 0 →
      deriv (gwAmpFix prob) z / gwAmpFix prob z =
        deriv FiveTerm.ampFix z / FiveTerm.ampFix z - (k : ℂ) * logDeriv R4cStrip z -
          deriv (L_Q_Refl prob) z := by
    intro z hz hzne
    have hz8 : z ∈ bandUpper (1 / 8) := lt_trans (show |z.im - 1 / 2| < 1 / 16 from hz) (by norm_num)
    have hz4 : z ∈ bandUpper (1 / 4) := lt_trans (show |z.im - 1 / 2| < 1 / 16 from hz) (by norm_num)
    have h1 : DifferentiableAt ℂ FiveTerm.ampFix z :=
      FiveTerm.differentiableOn_ampFix.differentiableAt (hopen8.mem_nhds hz8)
    have h2 : DifferentiableAt ℂ R4cStrip z :=
      differentiableOn_R4cStrip.differentiableAt (hopen4.mem_nhds hz4)
    have hRne : R4cStrip z ≠ 0 := R4cStrip_ne_zero hz4
    have h3 : DifferentiableAt ℂ (L_Q_Refl prob) z :=
      (differentiableOn_L_Q_Refl prob).differentiableAt (hopen8.mem_nhds hz8)
    have hd_pow : HasDerivAt (fun w => (R4cStrip w ^ k)⁻¹)
        (-(k : ℂ) * deriv R4cStrip z / R4cStrip z * (R4cStrip z ^ k)⁻¹) z := by
      have hp := h2.hasDerivAt.fun_pow k
      have hi := hp.fun_inv (pow_ne_zero k hRne)
      refine hi.congr_deriv ?_
      cases k with
      | zero => simp
      | succ n =>
        rw [Nat.add_sub_cancel, pow_succ]
        have hn : R4cStrip z ^ n ≠ 0 := pow_ne_zero n hRne
        field_simp [hRne, hn]
        ring
    have hd_exp : HasDerivAt (fun w => Complex.exp (-L_Q_Refl prob w))
        (-deriv (L_Q_Refl prob) z * Complex.exp (-L_Q_Refl prob z)) z := by
      simpa [mul_comm] using h3.hasDerivAt.neg.cexp
    have hd_all := (h1.hasDerivAt.fun_mul hd_pow).fun_mul hd_exp
    have heq_fn : gwAmpFix prob = fun w =>
        FiveTerm.ampFix w * (R4cStrip w ^ k)⁻¹ * Complex.exp (-L_Q_Refl prob w) := rfl
    rw [heq_fn, hd_all.deriv, logDeriv_apply]
    have hpk : (R4cStrip z ^ k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero k hRne)
    have hex : Complex.exp (-L_Q_Refl prob z) ≠ 0 := Complex.exp_ne_zero _
    dsimp only
    generalize FiveTerm.ampFix z = F1 at hzne ⊢
    generalize (R4cStrip z ^ k)⁻¹ = Rk at hpk ⊢
    generalize Complex.exp (-L_Q_Refl prob z) = Ex at hex ⊢
    field_simp [hzne, hpk, hex, hRne]
    ring
  refine ⟨Cv + (k : ℝ) * CB + CQ, by positivity, hne20, fun b hb => ?_⟩
  have hb16 : b ∈ bandUpper (1 / 16) := lt_of_le_of_lt hb (by norm_num)
  have hb8 : b ∈ bandUpper (1 / 8) := lt_of_le_of_lt hb (by norm_num)
  have hb4 : b ∈ bandUpper (1 / 4) := lt_of_le_of_lt hb (by norm_num)
  have hvb := hv_ld b hb
  have hBb := hB b hb16
  have hQb := hQ b hb
  constructor
  · rw [hld_eq b hb16 (hv_ne b hb)]
    have h1 : ‖logDeriv R4cStrip b‖ ≤ CB := by linarith [norm_nonneg (deriv (logDeriv R4cStrip) b)]
    have h2 : ‖deriv (L_Q_Refl prob) b‖ ≤ CQ := by linarith [norm_nonneg (deriv (deriv (L_Q_Refl prob)) b)]
    have ht1 := norm_sub_le (deriv FiveTerm.ampFix b / FiveTerm.ampFix b - (k : ℂ) * logDeriv R4cStrip b)
      (deriv (L_Q_Refl prob) b)
    have ht2 := norm_sub_le (deriv FiveTerm.ampFix b / FiveTerm.ampFix b) ((k : ℂ) * logDeriv R4cStrip b)
    rw [norm_mul, Complex.norm_natCast] at ht2
    have h3 : (k : ℝ) * ‖logDeriv R4cStrip b‖ ≤ (k : ℝ) * CB :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
    linarith [hvb.1]
  · have hcont_v : ContinuousAt FiveTerm.ampFix b :=
      (FiveTerm.differentiableOn_ampFix.differentiableAt (hopen8.mem_nhds hb8)).continuousAt
    have hev : (fun z => deriv (gwAmpFix prob) z / gwAmpFix prob z) =ᶠ[𝓝 b]
        (fun z => deriv FiveTerm.ampFix z / FiveTerm.ampFix z - (k : ℂ) * logDeriv R4cStrip z -
          deriv (L_Q_Refl prob) z) := by
      filter_upwards [hopen16.mem_nhds hb16, hcont_v.eventually_ne (hv_ne b hb)] with z hz hzne
      exact hld_eq z hz hzne
    rw [hev.deriv_eq]
    have hd_v : DifferentiableAt ℂ (fun z => deriv FiveTerm.ampFix z / FiveTerm.ampFix z) b :=
      ((FiveTerm.differentiableOn_ampFix.deriv hopen8).differentiableAt (hopen8.mem_nhds hb8)).div
        (FiveTerm.differentiableOn_ampFix.differentiableAt (hopen8.mem_nhds hb8)) (hv_ne b hb)
    have hd_R : DifferentiableAt ℂ (logDeriv R4cStrip) b := by
      have heq : logDeriv R4cStrip = fun w => deriv R4cStrip w / R4cStrip w :=
        funext fun w => logDeriv_apply _ w
      rw [heq]
      exact ((differentiableOn_R4cStrip.deriv hopen4).differentiableAt (hopen4.mem_nhds hb4)).div
        (differentiableOn_R4cStrip.differentiableAt (hopen4.mem_nhds hb4)) (R4cStrip_ne_zero hb4)
    have hd_Q : DifferentiableAt ℂ (deriv (L_Q_Refl prob)) b :=
      ((differentiableOn_L_Q_Refl prob).deriv hopen8).differentiableAt (hopen8.mem_nhds hb8)
    have hd_sum := (hd_v.hasDerivAt.fun_sub (hd_R.hasDerivAt.const_mul (k : ℂ))).fun_sub hd_Q.hasDerivAt
    rw [hd_sum.deriv]
    have h1 : ‖deriv (logDeriv R4cStrip) b‖ ≤ CB := by linarith [norm_nonneg (logDeriv R4cStrip b)]
    have h2 : ‖deriv (deriv (L_Q_Refl prob)) b‖ ≤ CQ := by linarith [norm_nonneg (deriv (L_Q_Refl prob) b)]
    have ht1 := norm_sub_le (deriv (fun z => deriv FiveTerm.ampFix z / FiveTerm.ampFix z) b -
      (k : ℂ) * deriv (logDeriv R4cStrip) b) (deriv (deriv (L_Q_Refl prob)) b)
    have ht2 := norm_sub_le (deriv (fun z => deriv FiveTerm.ampFix z / FiveTerm.ampFix z) b)
      ((k : ℂ) * deriv (logDeriv R4cStrip) b)
    rw [norm_mul, Complex.norm_natCast] at ht2
    have h3 : (k : ℝ) * ‖deriv (logDeriv R4cStrip) b‖ ≤ (k : ℝ) * CB :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
    linarith [hvb.2]

lemma gwAmpFix_bound (prob : FixedWeightProblem) :
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ b ∈ bandUpper (1 / 16),
      ‖gwAmpFix prob b‖ ≤
        Cf * (1 + |b.re|) ^ (-((prob.w - 1 : ℕ) : ℝ) - 1 / 2) * Real.exp (-(2 * π * |b.re|)) := by
  obtain ⟨Cv, hCv, hv⟩ := FiveTerm.ampFix_bound
  obtain ⟨c2, _, hc2, hR4⟩ := norm_R4cStrip_bounds
  obtain ⟨MQ, hMQ, hQ⟩ := abs_re_L_Q_Refl_le prob
  set p : ℕ := prob.w - 1 with hpdef
  refine ⟨(Cv + 1) * (c2 ^ (2 * p))⁻¹ * Real.exp MQ, by positivity, fun b hb => ?_⟩
  have h1 : ‖FiveTerm.ampFix b‖ ≤ (Cv + 1) * ((1 + |b.re|) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π * |b.re|))) := by
    have hpos : 0 ≤ (1 + |b.re|) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π * |b.re|)) := by positivity
    linarith [hv b hb]
  have hR_ge : c2 * (1 + |b.re|) ^ (1 / 2 : ℝ) ≤ ‖R4cStrip b‖ := (hR4 b hb).1
  have hxpos : 0 < 1 + |b.re| := by positivity
  have hR_pow_ge : (c2 * (1 + |b.re|) ^ (1 / 2 : ℝ)) ^ (2 * p) ≤ ‖R4cStrip b‖ ^ (2 * p) :=
    pow_le_pow_left₀ (by positivity) hR_ge (2 * p)
  have hR_eq : (c2 * (1 + |b.re|) ^ (1 / 2 : ℝ)) ^ (2 * p) = c2 ^ (2 * p) * (1 + |b.re|) ^ p := by
    rw [mul_pow, ← Real.rpow_natCast ((1 + |b.re|) ^ (1 / 2 : ℝ)) (2 * p),
      ← Real.rpow_mul hxpos.le, show (1 / 2 : ℝ) * ((2 * p : ℕ) : ℝ) = (p : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hR_eq] at hR_pow_ge
  have h2 : ‖(R4cStrip b ^ (2 * p))⁻¹‖ ≤ (c2 ^ (2 * p))⁻¹ * (1 + |b.re|) ^ (-(p : ℝ)) := by
    rw [norm_inv, norm_pow, Real.rpow_neg hxpos.le, Real.rpow_natCast, ← mul_inv]
    exact inv_anti₀ (by positivity) hR_pow_ge
  have h3 : ‖Complex.exp (-L_Q_Refl prob b)‖ ≤ Real.exp MQ := by
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hQ b (le_of_lt hb))).1])
  have hpow_comb : (1 + |b.re|) ^ (-(1 : ℝ) / 2) * (1 + |b.re|) ^ (-(p : ℝ)) =
      (1 + |b.re|) ^ (-(p : ℝ) - 1 / 2) := by
    rw [← Real.rpow_add hxpos]; congr 1; ring
  unfold gwAmpFix
  rw [norm_mul, norm_mul]
  calc ‖FiveTerm.ampFix b‖ * ‖(R4cStrip b ^ (2 * p))⁻¹‖ * ‖Complex.exp (-L_Q_Refl prob b)‖
      ≤ ((Cv + 1) * ((1 + |b.re|) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * π * |b.re|)))) *
          ((c2 ^ (2 * p))⁻¹ * (1 + |b.re|) ^ (-(p : ℝ))) * Real.exp MQ := by
        gcongr
    _ = ((Cv + 1) * (c2 ^ (2 * p))⁻¹ * Real.exp MQ) *
          ((1 + |b.re|) ^ (-(1 : ℝ) / 2) * (1 + |b.re|) ^ (-(p : ℝ))) * Real.exp (-(2 * π * |b.re|)) := by ring
    _ = _ := by rw [hpow_comb]

lemma gwAmpFix_edge_eq (prob : FixedWeightProblem) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hG : (gwOuterStripDatum prob).Gout (starRingEnd ℂ (wPt y)) ≠ 0) :
    gwAmpFix prob ((vOf y : ℂ) + Complex.I / 2) =
      (1 + (starRingEnd ℂ (wPt y)) ^ 2) * (1 - starRingEnd ℂ (wPt y)) ^ (1 / 2 : ℂ) *
        (starRingEnd ℂ (wPt y)) ^ (-3 : ℤ) / (gwOuterStripDatum prob).Gout (starRingEnd ℂ (wPt y)) := by
  set b : ℂ := (vOf y : ℂ) + Complex.I / 2 with hbdef
  set ζ : ℂ := starRingEnd ℂ (wPt y) with hζdef
  have hzb : zetaD b = ζ := zetaD_edge_eq_conj_wPt hy
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  have hζ_mem : ζ ∈ closure halfDisc \ singPts := by
    have hcl := zetaD_edge_mem_closure (vOf y)
    rw [show ((vOf y : ℝ) : ℂ) + Complex.I / 2 = b from rfl, hzb] at hcl
    refine ⟨hcl.1, fun h => ?_⟩
    simp only [singPts, mem_insert_iff, mem_singleton_iff] at h
    rcases h with h | h | h
    · exact hcl.2 (by simp [h])
    · exact hcl.2 (by simp [h])
    · have him := congrArg Complex.im h
      simp only [hζdef, Complex.conj_im, Complex.one_im, im_wPt] at him
      have hpos : 0 < 2 * y / (1 + y ^ 2) := div_pos (by linarith [hy.1]) hy2
      linarith
  let γ : ℝ → ℂ := fun t => (vOf y : ℂ) + ((1 / 2 - t : ℝ) : ℂ) * Complex.I
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 b) := by
    have hc : Continuous γ := by unfold γ; fun_prop
    have h0 : γ 0 = b := by simp [γ, hbdef]; ring
    simpa [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hζ_tend : Tendsto (fun t => zetaD (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 ζ) := by
    have hb_strip : b ∈ imStrip := by simp [hbdef, imStrip]; norm_num
    have hc : ContinuousAt zetaD b :=
      (differentiableOn_zetaD_imStrip.differentiableAt (isOpen_imStrip.mem_nhds hb_strip)).continuousAt
    rw [← hzb]
    exact hc.tendsto.comp hγ_tend
  have hζ_within : Tendsto (fun t => zetaD (γ t)) (𝓝[>] (0 : ℝ)) (𝓝[closure halfDisc \ singPts] ζ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hζ_tend, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with t ht
    have hhd := zetaD_mem_halfDisc (b := γ t) (by simp [γ]; linarith [ht.2]) (by simp [γ]; linarith [ht.1])
    exact ⟨subset_closure hhd, not_mem_singPts_of_halfDisc hhd⟩
  have hL_tend : Tendsto (fun t => (gwOuterStripDatum prob).Gout (zetaD (γ t))) (𝓝[>] (0 : ℝ))
      (𝓝 ((gwOuterStripDatum prob).Gout ζ)) := by
    have hO := goutWA_outerDatum_g1OutWA prob.w prob.hw (jetAmplitude_nullAmp prob)
    exact (hO.cont ζ hζ_mem).tendsto.comp hζ_within
  have hR_tend : Tendsto (fun t => Gout (zetaD (γ t)) * R4cStrip (γ t) ^ (2 * (prob.w - 1)) *
      Complex.exp (L_Q_Refl prob (γ t))) (𝓝[>] (0 : ℝ))
      (𝓝 (Gout ζ * R4cStrip b ^ (2 * (prob.w - 1)) * Complex.exp (L_Q_Refl prob b))) := by
    have h1 : Tendsto (fun t => Gout (zetaD (γ t))) (𝓝[>] (0 : ℝ)) (𝓝 (Gout ζ)) :=
      (gout_outerDatum_g1Out.cont ζ hζ_mem).tendsto.comp hζ_within
    have hopen4 : IsOpen (bandUpper (1 / 4)) :=
      isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
    have hopen8 : IsOpen (bandUpper (1 / 8)) :=
      isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
    have h2 : Tendsto (fun t => R4cStrip (γ t) ^ (2 * (prob.w - 1))) (𝓝[>] (0 : ℝ))
        (𝓝 (R4cStrip b ^ (2 * (prob.w - 1)))) :=
      (((differentiableOn_R4cStrip.differentiableAt (hopen4.mem_nhds (by
        change |b.im - 1 / 2| < 1 / 4; simp [hbdef]))).continuousAt.tendsto).comp hγ_tend).pow _
    have h3 : Tendsto (fun t => Complex.exp (L_Q_Refl prob (γ t))) (𝓝[>] (0 : ℝ))
        (𝓝 (Complex.exp (L_Q_Refl prob b))) :=
      Complex.continuous_exp.continuousAt.tendsto.comp
        ((((differentiableOn_L_Q_Refl prob).differentiableAt (hopen8.mem_nhds (by
          change |b.im - 1 / 2| < 1 / 8; simp [hbdef]))).continuousAt.tendsto).comp hγ_tend)
    exact (h1.mul h2).mul h3
  have hev : (fun t => (gwOuterStripDatum prob).Gout (zetaD (γ t))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t => Gout (zetaD (γ t)) * R4cStrip (γ t) ^ (2 * (prob.w - 1)) * Complex.exp (L_Q_Refl prob (γ t)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with t ht
    have hbim0 : 0 < (γ t).im := by simp [γ]; linarith [ht.2]
    have hbim1 : (γ t).im < 1 / 2 := by simp [γ]; linarith [ht.1]
    have hb4 : γ t ∈ bandUpper (1 / 4) := by
      change |(γ t).im - 1 / 2| < 1 / 4; simp [γ]; rw [abs_of_pos ht.1]; linarith [ht.2]
    have hhd := zetaD_mem_halfDisc hbim0 hbim1
    change GoutWA prob.w (nullAmp prob) (zetaD (γ t)) = _
    rw [goutWA_eq_gout_mul_halfDisc prob hhd, R4cStrip_eq_R4c hb4 hbim1, L_Q_Refl_eq_lower prob hbim1.le]
  have hGeq : (gwOuterStripDatum prob).Gout ζ =
      Gout ζ * R4cStrip b ^ (2 * (prob.w - 1)) * Complex.exp (L_Q_Refl prob b) :=
    tendsto_nhds_unique (hL_tend.congr' hev) hR_tend
  have hGv_ne : Gout ζ ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hGeq; exact hG hGeq
  have hR4_ne : R4cStrip b ^ (2 * (prob.w - 1)) ≠ 0 :=
    pow_ne_zero _ (R4cStrip_ne_zero (by change |b.im - 1 / 2| < 1 / 4; simp [hbdef]))
  have hex_ne : Complex.exp (L_Q_Refl prob b) ≠ 0 := Complex.exp_ne_zero _
  unfold gwAmpFix
  change FiveTerm.ampFix b * (R4cStrip b ^ (2 * (prob.w - 1)))⁻¹ * Complex.exp (-L_Q_Refl prob b) = _
  rw [hbdef, FiveTerm.ampFix_edge_eq hy hGv_ne, ← hbdef, ← hζdef, hGeq, Complex.exp_neg]
  field_simp [hGv_ne, hR4_ne, hex_ne]

/-- **Modulus identity from a boundary limit** (`ctu:strip`): if `‖F_δ(ζ_D(b))‖ → L` as `b → x` in the upper half plane, then
`‖gwEeExt prob δ (x)‖ e^{Re ΔΦ_δ(x)} = L`.  Shared by `gwEeExt_modulus_identity` and `gwEeExt_modulus_identity_lobe`. -/
lemma gwEeExt_modulus_of_tendsto (prob : FixedWeightProblem) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    (x : ℝ) {L : ℝ}
    (hf_tend : Tendsto (fun b => ‖fDelta (gwOuterStripDatum prob).Gout δ (zetaD b)‖)
      (𝓝[upperHalf] (x : ℂ)) (𝓝 L)) :
    ‖gwEeExt prob δ (x : ℂ)‖ * Real.exp ((gwOuterStripDatum prob).DeltaPhi δ (x : ℂ)).re = L := by
  -- Continuity of `gwEeExt prob δ` at `(x : ℂ)` via `Ee δ` on `{|Im b| < 1/2}` and `R_ext prob`
  have hopen_s : IsOpen {b : ℂ | |b.im| < 1 / 2} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hopen_r : IsOpen {b : ℂ | |b.im| < 5 / 8} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hx_s : (x : ℂ) ∈ {b : ℂ | |b.im| < 1 / 2} := by simp
  have hx_r : (x : ℂ) ∈ {b : ℂ | |b.im| < 5 / 8} := by simp
  have hEe_cont : ContinuousAt (EeExt δ) (x : ℂ) := by
    have h1 : ContinuousAt (Ee δ) (x : ℂ) :=
      ((differentiableOn_Ee_symmStrip hδ0 hδ4).differentiableAt (hopen_s.mem_nhds hx_s)).continuousAt
    refine h1.congr ?_
    filter_upwards [hopen_s.mem_nhds hx_s] with b hb
    show Ee δ b = EeExt δ b
    simp only [EeExt, hb, ↓reduceIte]
  have hR_cont : ContinuousAt (R_ext prob) (x : ℂ) :=
    ((differentiableOn_R_ext prob).differentiableAt (hopen_r.mem_nhds hx_r)).continuousAt
  have hgw_cont : ContinuousAt (fun b => ‖gwEeExt prob δ b‖) (x : ℂ) :=
    (hEe_cont.mul hR_cont).norm
  have hL_tend : Tendsto (fun b => ‖gwEeExt prob δ b‖) (𝓝[upperHalf] (x : ℂ))
      (𝓝 ‖gwEeExt prob δ (x : ℂ)‖) :=
    hgw_cont.tendsto.mono_left nhdsWithin_le_nhds
  -- Upper-half-plane limit of `‖EstrippedOf (gwOuterStripDatum prob) δ b‖`
  have hnebot : NeBot (𝓝[upperHalf] (x : ℂ)) := by
    refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    exact ⟨(x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I, by simp [upperHalf]; positivity,
      by rw [dist_eq_norm]; simp; rw [abs_of_pos hε]; exact half_lt_self hε⟩
  have hev_eq : (fun b => ‖gwEeExt prob δ b‖) =ᶠ[𝓝[upperHalf] (x : ℂ)]
      fun b => ‖fDelta (gwOuterStripDatum prob).Gout δ (zetaD b)‖ *
        Real.exp (-((gwOuterStripDatum prob).DeltaPhi δ b).re) := by
    have hb_lt : ∀ᶠ b in 𝓝[upperHalf] (x : ℂ), b.im < 1 / 2 :=
      nhdsWithin_le_nhds ((Complex.continuous_im.tendsto (x : ℂ)).eventually
        (gt_mem_nhds (by simp : (x : ℂ).im < 1 / 2)))
    filter_upwards [self_mem_nhdsWithin, hb_lt] with b hb0 hb1
    rw [gwEeExt_eq_EstrippedOf prob hδ0 hδ4 hb0 hb1]
    unfold EstrippedOf
    rw [norm_mul, Complex.norm_exp, Complex.neg_re]
  have hexp_tend : Tendsto (fun b => Real.exp (-((gwOuterStripDatum prob).DeltaPhi δ b).re))
      (𝓝[upperHalf] (x : ℂ)) (𝓝 (Real.exp (-((gwOuterStripDatum prob).DeltaPhi δ (x : ℂ)).re))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_DeltaPhiOf_real (gwOuterStripDatum prob) hδ0 hδ4 x)).neg)
  have hval : ‖gwEeExt prob δ (x : ℂ)‖ = L * Real.exp (-((gwOuterStripDatum prob).DeltaPhi δ (x : ℂ)).re) :=
    tendsto_nhds_unique (hL_tend.congr' hev_eq) (hf_tend.mul hexp_tend)
  rw [hval, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Real-axis modulus identity for `gwEeExt prob` on `x ≥ ξ_*` (`ctu:strip`, `cts:smooth-env` (2)). -/
lemma gwEeExt_modulus_identity (prob : FixedWeightProblem) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {x : ℝ} (hx : xiStar ≤ x) :
    ‖gwEeExt prob δ (x : ℂ)‖ * Real.exp ((gwOuterStripDatum prob).DeltaPhi δ (x : ℂ)).re =
      ‖fDelta (gwOuterStripDatum prob).Gout δ (Complex.I * (yOfX x : ℂ))‖ := by
  have hO := goutWA_outerDatum_g1OutWA prob.w prob.hw (jetAmplitude_nullAmp prob)
  have hcont := (fDelta_hAdm hO hδ0 (by linarith)).cont
  have hev_hd : ∀ᶠ b in 𝓝[upperHalf] (x : ℂ), zetaD b ∈ closure halfDisc \ singPts := by
    have hb_lt : ∀ᶠ b in 𝓝[upperHalf] (x : ℂ), b.im < 1 / 2 :=
      nhdsWithin_le_nhds ((Complex.continuous_im.tendsto (x : ℂ)).eventually
        (gt_mem_nhds (by simp : (x : ℂ).im < 1 / 2)))
    filter_upwards [self_mem_nhdsWithin, hb_lt] with b hb0 hb1
    have hhd := zetaD_mem_halfDisc hb0 hb1
    exact ⟨subset_closure hhd, not_mem_singPts_of_halfDisc hhd⟩
  have hf_tend : Tendsto (fun b => ‖fDelta (gwOuterStripDatum prob).Gout δ (zetaD b)‖)
      (𝓝[upperHalf] (x : ℂ)) (𝓝 ‖fDelta (gwOuterStripDatum prob).Gout δ (Complex.I * (yOfX x : ℂ))‖) := by
    rcases eq_or_lt_of_le hx with rfl | hx_gt
    · have h0 : (0 : ℂ) ∈ closure halfDisc \ singPts := by
        refine ⟨mem_closure_halfDisc (by simp) (by simp), ?_⟩
        rw [mem_singPts_iff]; norm_num [Complex.ext_iff]
      have h1 := ((hcont _ h0).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_zetaD_xiStar, hev_hd⟩)).norm
      change Tendsto (fun b => ‖fDelta (GoutWA prob.w (nullAmp prob)) δ (zetaD b)‖)
        (𝓝[upperHalf] (xiStar : ℂ)) (𝓝 ‖fDelta (GoutWA prob.w (nullAmp prob)) δ (Complex.I * (yOfX xiStar : ℂ))‖)
      simpa [yOfX_xiStar] using h1
    · have hy := yOfX_mem hx_gt
      have hneg_mem : -Complex.I * (yOfX x : ℂ) ∈ closure halfDisc \ singPts := by
        refine ⟨mem_closure_halfDisc (by simp [abs_of_pos hy.1]; exact hy.2.le) (by simp), ?_⟩
        rw [mem_singPts_iff]; rintro (h | h | h)
        · have := congrArg Complex.im h; simp at this; linarith [hy.1, hy.2]
        · have := congrArg Complex.im h; simp at this; linarith [hy.1, hy.2]
        · have := congrArg Complex.re h; simp at this
      have hpos_mem : Complex.I * (yOfX x : ℂ) ∈ closure halfDisc \ singPts := by
        refine ⟨mem_closure_halfDisc (by simp [abs_of_pos hy.1]; exact hy.2.le) (by simp), ?_⟩
        rw [mem_singPts_iff]; rintro (h | h | h)
        · have := congrArg Complex.im h; simp at this; linarith [hy.1, hy.2]
        · have := congrArg Complex.im h; simp at this; linarith [hy.1, hy.2]
        · have := congrArg Complex.re h; simp at this
      have hnorm_conj : ‖fDelta (GoutWA prob.w (nullAmp prob)) δ (-Complex.I * (yOfX x : ℂ))‖ =
          ‖fDelta (GoutWA prob.w (nullAmp prob)) δ (Complex.I * (yOfX x : ℂ))‖ := by
        let γ : ℝ → ℂ := fun t => (t : ℂ) + Complex.I * (yOfX x : ℂ)
        have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (Complex.I * (yOfX x : ℂ))) := by
          have hc : Continuous γ := by unfold γ; fun_prop
          have h0 : γ 0 = Complex.I * (yOfX x : ℂ) := by simp [γ]
          simpa [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        have hγc_tend : Tendsto (fun t => starRingEnd ℂ (γ t)) (𝓝[>] (0 : ℝ))
            (𝓝 (-Complex.I * (yOfX x : ℂ))) := by
          have h1 := Complex.continuous_conj.continuousAt.tendsto.comp hγ_tend
          have heq : starRingEnd ℂ (Complex.I * (yOfX x : ℂ)) = -Complex.I * (yOfX x : ℂ) := by simp
          rw [← heq]; exact h1
        have hγ_hd : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), γ t ∈ halfDisc := by
          have hgap : 0 < Real.sqrt (1 - yOfX x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
          filter_upwards [Ioo_mem_nhdsGT hgap] with t ht
          refine ⟨?_, by simp [γ, ht.1]⟩
          have ht2 : t ^ 2 < 1 - yOfX x ^ 2 := by
            have hsq : Real.sqrt (1 - yOfX x ^ 2) ^ 2 = 1 - yOfX x ^ 2 := Real.sq_sqrt (by nlinarith [hy.1, hy.2])
            nlinarith [ht.1, ht.2, hgap]
          rw [Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply]
          simp [γ]; linarith
        have h1 : Tendsto (fun t => ‖fDelta (GoutWA prob.w (nullAmp prob)) δ (γ t)‖)
            (𝓝[>] (0 : ℝ)) (𝓝 ‖fDelta (GoutWA prob.w (nullAmp prob)) δ (Complex.I * (yOfX x : ℂ))‖) :=
          ((hcont _ hpos_mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hγ_tend,
            hγ_hd.mono fun t ht => ⟨subset_closure ht, not_mem_singPts_of_halfDisc ht⟩⟩)).norm
        have h2 : Tendsto (fun t => ‖fDelta (GoutWA prob.w (nullAmp prob)) δ (starRingEnd ℂ (γ t))‖)
            (𝓝[>] (0 : ℝ)) (𝓝 ‖fDelta (GoutWA prob.w (nullAmp prob)) δ (-Complex.I * (yOfX x : ℂ))‖) :=
          ((hcont _ hneg_mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hγc_tend,
            hγ_hd.mono fun t ht => by
              have htc : starRingEnd ℂ (γ t) ∈ halfDisc := ⟨by simpa using ht.1, by simpa using ht.2⟩
              exact ⟨subset_closure htc, not_mem_singPts_of_halfDisc htc⟩⟩)).norm
        have hev' : (fun t => ‖fDelta (GoutWA prob.w (nullAmp prob)) δ (starRingEnd ℂ (γ t))‖) =ᶠ[𝓝[>] (0 : ℝ)]
            fun t => ‖fDelta (GoutWA prob.w (nullAmp prob)) δ (γ t)‖ :=
          hγ_hd.mono fun t ht => by dsimp only; rw [fDelta_conj hO hδ0 (by linarith) ht, Complex.norm_conj]
        exact tendsto_nhds_unique (h2.congr' hev') h1
      change Tendsto (fun b => ‖fDelta (GoutWA prob.w (nullAmp prob)) δ (zetaD b)‖)
        (𝓝[upperHalf] (x : ℂ)) (𝓝 ‖fDelta (GoutWA prob.w (nullAmp prob)) δ (Complex.I * (yOfX x : ℂ))‖)
      rw [← hnorm_conj]
      exact ((hcont _ hneg_mem).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_zetaD_slit hx_gt, hev_hd⟩)).norm
  exact gwEeExt_modulus_of_tendsto prob hδ0 hδ4 x hf_tend

/-- Lobe modulus identity for `gwEeExt prob` on `|x| < ξ_*`, where `ζ_D(x) = zetaDReal x ∈ (0, 1)` is real
(`ctu:strip`, `cts:smooth-env` (2)); companion of `gwEeExt_modulus_identity`. -/
lemma gwEeExt_modulus_identity_lobe (prob : FixedWeightProblem) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4)
    {x : ℝ} (hx : |x| < xiStar) :
    ‖gwEeExt prob δ (x : ℂ)‖ * Real.exp ((gwOuterStripDatum prob).DeltaPhi δ (x : ℂ)).re =
      ‖fDelta (gwOuterStripDatum prob).Gout δ (zetaDReal x : ℂ)‖ := by
  have hcont := (fDelta_hAdm (goutWA_outerDatum_g1OutWA prob.w prob.hw (jetAmplitude_nullAmp prob)) hδ0
    (by linarith)).cont
  refine gwEeExt_modulus_of_tendsto prob hδ0 hδ4 x ?_
  exact ((hcont _ (UpperE7.real_mem_diff (zetaDReal_mem hx))).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_zetaD_real hx, UpperE7.hev_zetaD_mem_diff x⟩)).norm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gwEeExt_modulus_identity_lobe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gwEeExt_modulus_identity_lobe


/-- `(gwOuterTipDatum prob).Tout` agrees with `(gwToutPack ...).Tout` on their common disc
(identity theorem, parallel to `virasoroOuterTipDatum_Tout_eq`). -/
lemma gwOuterTipDatum_Tout_eq (prob : FixedWeightProblem) :
    EqOn (gwOuterTipDatum prob).Tout (gwToutPack prob.w prob.hw (jetAmplitude_nullAmp prob)).Tout
      (ball (0 : ℂ) (min (gwOuterTipDatum prob).rTout
        (gwToutPack prob.w prob.hw (jetAmplitude_nullAmp prob)).rTout)) := by
  let tp := gwToutPack prob.w prob.hw (jetAmplitude_nullAmp prob)
  set r : ℝ := min (gwOuterTipDatum prob).rTout tp.rTout
  have hr : 0 < r := lt_min (gwOuterTipDatum prob).toutPack.hrTout_pos tp.hrTout_pos
  have hf : AnalyticOnNhd ℂ (gwOuterTipDatum prob).Tout (ball 0 r) :=
    ((gwOuterTipDatum prob).toutPack.hTout_diff.mono (ball_subset_ball (min_le_left _ _))).analyticOnNhd isOpen_ball
  have hg : AnalyticOnNhd ℂ tp.Tout (ball 0 r) :=
    (tp.hTout_diff.mono (ball_subset_ball (min_le_right _ _))).analyticOnNhd isOpen_ball
  refine hf.eqOn_of_preconnected_of_frequently_eq hg (convex_ball _ _).isPreconnected (mem_ball_self hr) ?_
  have h1 : Tendsto (fun w : ℝ => (w : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa using ne_of_gt hw
  refine h1.frequently ?_
  set ym : ℝ := min (gwOuterTipDatum prob).yTout tp.yTout
  have hym : 0 < ym := lt_min (gwOuterTipDatum prob).toutPack.hyTout_pos tp.hyTout_pos
  have hrm : 0 < min (ym ^ 2) r := lt_min (sq_pos_of_pos hym) hr
  have : ∀ᶠ w : ℝ in 𝓝[>] (0 : ℝ), (gwOuterTipDatum prob).Tout (w : ℂ) = tp.Tout (w : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT hrm] with w hw
    have hw0 : 0 < w := hw.1
    have hwy : w < ym ^ 2 := hw.2.trans_le (min_le_left _ _)
    have hwr : w < r := hw.2.trans_le (min_le_right _ _)
    set y : ℝ := √w
    have hy0 : 0 < y := Real.sqrt_pos.mpr hw0
    have hy2 : y ^ 2 = w := Real.sq_sqrt hw0.le
    have hy_lt : y < ym := by
      have : y ^ 2 < ym ^ 2 := by rw [hy2]; exact hwy
      exact lt_of_pow_lt_pow_left₀ 2 hym.le this
    have ⟨hre1, hbd1⟩ := (gwOuterTipDatum prob).toutPack.hTout_real y hy0 (hy_lt.trans_le (min_le_left _ _))
    have hre2 := tp.hTout_real y hy0 (hy_lt.trans_le (min_le_right _ _))
    have hy1 : y < 1 := (hy_lt.trans_le (min_le_left _ _)).trans_le (gwOuterTipDatum prob).toutPack.hyTout_half |>.trans (by norm_num)
    have harg_eq : Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) = (gwOuterTipDatum prob).thetaOut y := by
      have hpol : GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ)) =
          (WslitWA prob.w (nullAmp prob) y : ℂ) * Complex.exp (Complex.I * ((gwOuterTipDatum prob).thetaOut y : ℂ)) :=
        (gwOuterTipDatum prob).gout_polar y ⟨hy0, hy1⟩
      rw [hpol, Complex.arg_real_mul _ (gw_Wslit_pos prob ⟨hy0, hy1⟩), mul_comm Complex.I,
        Complex.arg_exp_mul_I]
      rw [toIocMod_eq_self]
      have hpi := Real.pi_pos
      exact ⟨by linarith [(abs_lt.mp hbd1).1], by linarith [(abs_lt.mp hbd1).2]⟩
    rw [harg_eq] at hre2
    have hre_eq : ((gwOuterTipDatum prob).Tout (w : ℂ)).re = (tp.Tout (w : ℂ)).re := by
      rw [← hy2]
      exact mul_left_cancel₀ hy0.ne' (hre1.trans hre2.symm)
    have him1 : ((gwOuterTipDatum prob).Tout (w : ℂ)).im = 0 := by
      have hc := (gwOuterTipDatum prob).toutPack.hTout_conj (w : ℂ) (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0]
        exact hwr.trans_le (min_le_left _ _))
      rw [Complex.conj_ofReal] at hc
      exact Complex.conj_eq_iff_im.mp hc.symm
    have him2 : (tp.Tout (w : ℂ)).im = 0 := by
      have hc := tp.hTout_conj (w : ℂ) (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0]
        exact hwr.trans_le (min_le_right _ _))
      rw [Complex.conj_ofReal] at hc
      exact Complex.conj_eq_iff_im.mp hc.symm
    exact Complex.ext hre_eq (him1.trans him2.symm)
  exact this.frequently

/-- `(gwOuterTipDatum prob).psi0` agrees with `gwPsiEps ... 0` on a ball around `0`. -/
lemma gwOuterTipDatum_psi0_eq (prob : FixedWeightProblem) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ ball (0 : ℂ) r,
      (gwOuterTipDatum prob).psi0 a = gwPsiEps prob.w prob.hw (jetAmplitude_nullAmp prob) 0 a := by
  let tp := gwToutPack prob.w prob.hw (jetAmplitude_nullAmp prob)
  set rT : ℝ := min (gwOuterTipDatum prob).rTout tp.rTout
  have hrT : 0 < rT := lt_min (gwOuterTipDatum prob).toutPack.hrTout_pos tp.hrTout_pos
  have hY_cont : ContinuousAt psiBase.Y0 0 :=
    (psiBase.hY0_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self psiBase.hrY_pos))).continuousAt
  have hYneg_cont : ContinuousAt (fun a : ℂ => psiBase.Y0 (-a)) (0 : ℂ) := by
    have h0 : -(0 : ℂ) = 0 := neg_zero
    exact ContinuousAt.comp (g := psiBase.Y0) (f := fun a : ℂ => -a) (by rwa [h0])
      (continuous_neg.continuousAt)
  have harg_cont : ContinuousAt (fun a : ℂ => -a * psiBase.Y0 (-a)) (0 : ℂ) :=
    (continuous_neg.continuousAt).mul hYneg_cont
  have hev : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), ‖-a * psiBase.Y0 (-a)‖ < min rT (1 / 16) := by
    have ht : Tendsto (fun a : ℂ => -a * psiBase.Y0 (-a)) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa using harg_cont.tendsto
    have hpos : (0 : ℝ) < min rT (1 / 16) := lt_min hrT (by norm_num)
    exact (ht.eventually (Metric.ball_mem_nhds (0 : ℂ) hpos)).mono fun _ h =>
      by simpa [Metric.mem_ball, dist_eq_norm] using h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨r, hr, fun a ha => ?_⟩
  have hn := hball ha
  have hnrT : -a * psiBase.Y0 (-a) ∈ ball (0 : ℂ) rT :=
    mem_ball_zero_iff.mpr (hn.trans_le (min_le_left _ _))
  have hn16 : ‖-a * psiBase.Y0 (-a)‖ ≤ 1 / 16 := (hn.trans_le (min_le_right _ _)).le
  unfold OuterTipDatum.psi0 gwPsiEps
  simp only [le_refl, true_and, show (0 : ℝ) ≤ 1 / 4 by norm_num, ↓reduceIte]
  have hTM : virasoroTM 0 (-a * psiBase.Y0 (-a)) = 0 := by
    unfold virasoroTM
    simp only [le_refl, true_and, show (0 : ℝ) ≤ 1 / 4 by norm_num, ↓reduceDIte]
    have h0 := (Classical.choose_spec (virasoro_TM_exists 0 le_rfl (by norm_num))).2.2.1 _
      (mem_closedBall_zero_iff.mpr hn16)
    exact norm_le_zero_iff.mp (by simpa using h0)
  rw [hTM, add_zero, gwOuterTipDatum_Tout_eq prob hnrT]

private lemma gwAmpFix_edge_identity (prob : FixedWeightProblem) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    gwAmpFix prob ((vOf y : ℂ) + Complex.I / 2) *
        (-Complex.I * ((vOf y : ℂ) + Complex.I / 2)) ^ (prob.w - 1) *
        ((vOf y : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) *
        (1 - zetaD ((vOf y : ℂ) + Complex.I / 2)) ^ (-(1 / 2 : ℂ)) =
      ((xOf y ^ (prob.w - 1) *
          (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 * √(xOf y * (2 * y / (1 + y ^ 2))) /
            (y * WslitWA prob.w (nullAmp prob) y)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ))) := by
  set p : ℕ := prob.w - 1 with hp
  set b : ℂ := (vOf y : ℂ) + Complex.I / 2 with hbdef
  set w : ℂ := wPt y with hw
  set ζ : ℂ := starRingEnd ℂ w with hζ
  have hy0 : 0 < y := hy.1
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  have hx := xOf_pos hy
  have hW := gw_Wslit_pos prob hy
  have hκ : 0 < xOf y * (2 * y / (1 + y ^ 2)) := by positivity
  have hzb : zetaD b = ζ := zetaD_edge_eq_conj_wPt hy
  have hzw : ζ * w = 1 := by rw [hζ, mul_comm]; exact wPt_mul_conj y
  have hw0 : w ≠ 0 := fun h => by rw [h, mul_zero] at hzw; exact zero_ne_one hzw
  have hz0 : ζ ≠ 0 := fun h => by rw [h, zero_mul] at hzw; exact zero_ne_one hzw
  have hb0 : b ≠ 0 := by intro h; have := congrArg Complex.im h; simp [hbdef] at this
  have h1sub_ne : 1 - ζ ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [hζ, hw, Complex.sub_im, Complex.one_im, Complex.conj_im, im_wPt, Complex.zero_im] at this
    have : 0 < 2 * y / (1 + y ^ 2) := div_pos (by linarith) hy2
    linarith
  have hh : (1 - ζ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1sub_ne]; exact Complex.exp_ne_zero _
  have hcancel : (1 - ζ) ^ (1 / 2 : ℂ) * (1 - ζ) ^ (-(1 / 2 : ℂ)) = 1 := by
    rw [Complex.cpow_neg, mul_inv_cancel₀ hh]
  have hpolar : GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ)) =
      (WslitWA prob.w (nullAmp prob) y : ℂ) *
        Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ)) := by
    have hnorm := goutWA_modulus prob.w prob.hw (jetAmplitude_nullAmp prob) hy
    have hpol := Complex.norm_mul_exp_arg_mul_I (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ)))
    rw [hnorm, mul_comm (Complex.arg _ : ℂ) Complex.I] at hpol
    exact hpol.symm
  have hcoup : GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ)) * Mixtures.KedgeW prob.w y =
      GoutWA prob.w (nullAmp prob) ζ * w * ((2 * y ^ 2 / (1 + y ^ 2) : ℝ) : ℂ) :=
    goutWA_coupling prob.w (jetAmplitude_nullAmp prob) hy
  set c : ℂ := ((2 * y ^ 2 / (1 + y ^ 2) : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  set κ : ℝ := xOf y * (2 * y / (1 + y ^ 2)) with hκdef
  set t : ℂ := ((√κ : ℝ) : ℂ) with htdef
  have ht0 : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hκ).ne'
  have hsqrt : (κ : ℂ) ^ (1 / 2 : ℂ) = t := norm_ofReal_cpow_half_pos hκ
  set s : ℂ := b ^ (1 / 2 : ℂ) with hsdef
  have hs0 : s ≠ 0 := by rw [hsdef, Complex.cpow_def_of_ne_zero hb0]; exact Complex.exp_ne_zero _
  have hKed : Kedge y = s / t * (y : ℂ) ^ 3 * w ^ 3 := by
    unfold Kedge; rw [cpow_div_ofReal_pos b hκ, hsqrt]
  have hsl : slitVal y = (-Complex.I * b) / (xOf y : ℂ) := by
    rw [slitVal_eq hy]; congr 1; linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
  have hKW : Mixtures.KedgeW prob.w y =
      (s / t * (y : ℂ) ^ 3 * w ^ 3) * ((-Complex.I * b) ^ p / ((xOf y : ℂ) ^ p)) := by
    unfold Mixtures.KedgeW; rw [hKed, hsl, div_pow]
  have hnegIb0 : (-Complex.I * b) ^ p ≠ 0 :=
    pow_ne_zero p (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hb0)
  have hxp0 : (xOf y : ℂ) ^ p ≠ 0 := pow_ne_zero p (Complex.ofReal_ne_zero.mpr hx.ne')
  have hy0c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  set E : ℂ := Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ)) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hW0 : (WslitWA prob.w (nullAmp prob) y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW.ne'
  have hG : GoutWA prob.w (nullAmp prob) ζ =
      (WslitWA prob.w (nullAmp prob) y : ℂ) * E *
        ((s / t * (y : ℂ) ^ 3 * w ^ 3) * ((-Complex.I * b) ^ p / (xOf y : ℂ) ^ p)) / (w * c) := by
    rw [eq_div_iff (mul_ne_zero hw0 hc0), ← hKW, ← hpolar]
    linear_combination -hcoup
  have hG0 : GoutWA prob.w (nullAmp prob) ζ ≠ 0 := by
    rw [hG]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hW0 hE0)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hs0 ht0) (pow_ne_zero 3 hy0c))
        (pow_ne_zero 3 hw0)) (div_ne_zero hnegIb0 hxp0))) (mul_ne_zero hw0 hc0)
  have hζ3 : ζ ^ (-3 : ℤ) = w ^ 3 := by
    have : ζ = w⁻¹ := eq_inv_of_mul_eq_one_left hzw
    rw [this, zpow_neg, inv_zpow, inv_inv]; norm_cast
  have hkey : (1 + ζ ^ 2) * w = ((2 * (1 - y ^ 2) / (1 + y ^ 2) : ℝ) : ℂ) := by
    have h1 : (1 + ζ ^ 2) * w = w + ζ := by linear_combination ζ * hzw
    have h2 : w + ζ = ((2 * (1 - y ^ 2) / (1 + y ^ 2) : ℝ) : ℂ) := by
      rw [hζ, Complex.add_conj, hw, re_wPt]; push_cast; ring
    rw [h1, h2]
  have hA : gwAmpFix prob b = (1 + ζ ^ 2) * (1 - ζ) ^ (1 / 2 : ℂ) * ζ ^ (-3 : ℤ) / GoutWA prob.w (nullAmp prob) ζ :=
    gwAmpFix_edge_eq prob hy hG0
  have hRc : ((xOf y ^ p * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 * √(xOf y * (2 * y / (1 + y ^ 2))) /
        (y * WslitWA prob.w (nullAmp prob) y)) : ℝ) : ℂ) =
      (xOf y : ℂ) ^ p * (4 * (1 - (y : ℂ) ^ 2) / (1 + (y : ℂ) ^ 2) ^ 2 * t /
        ((y : ℂ) * (WslitWA prob.w (nullAmp prob) y : ℂ))) := by
    rw [← hκdef]; push_cast; rfl
  have hy2c : (1 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hy2.ne'
  have hc_eq : c = 2 * (y : ℂ) ^ 2 / (1 + (y : ℂ) ^ 2) := by rw [hc]; push_cast; ring
  have hkey' : (1 + ζ ^ 2) * w = 2 * (1 - (y : ℂ) ^ 2) / (1 + (y : ℂ) ^ 2) := by rw [hkey]; push_cast; ring
  rw [hA, hzb, hRc, Complex.exp_neg, ← hE, hζ3]
  set P : ℂ := (-Complex.I * b) ^ p with hPdef
  have e1 : (1 + ζ ^ 2) * (1 - ζ) ^ (1 / 2 : ℂ) * w ^ 3 / GoutWA prob.w (nullAmp prob) ζ * P * s *
      (1 - ζ) ^ (-(1 / 2 : ℂ)) =
      (1 + ζ ^ 2) * ((1 - ζ) ^ (1 / 2 : ℂ) * (1 - ζ) ^ (-(1 / 2 : ℂ))) * w ^ 3 * P * s /
        GoutWA prob.w (nullAmp prob) ζ := by ring
  rw [e1, hcancel, mul_one, hG, hc_eq]
  clear_value b w ζ c κ t s E P
  field_simp
  have hk2 : (1 + ζ ^ 2) * w * (1 + (y : ℂ) ^ 2) = 2 * (1 - (y : ℂ) ^ 2) := by
    rw [hkey']; field_simp
  linear_combination 2 * hk2

/-- Identification `ampB0OfFields prob.w (gwAmpFix prob) (gwOuterTipDatum prob) = gwAmpB0 prob`
on a polydisc around `(0, 0)` for real `a` (`ctu:B0`). -/
private lemma gwAmpB0_eq_ampB0OfFields (prob : FixedWeightProblem) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| < r → ∀ s : ℂ, ‖s‖ < r →
      ampB0OfFields prob.w (gwAmpFix prob) (gwOuterTipDatum prob) s (a : ℂ) = gwAmpB0 prob s (a : ℂ) := by
  obtain ⟨r_sm, hr_sm, hsm_gw, hB0_gw⟩ := gwAmpB0_smooth_and_eq prob
  obtain ⟨r_psi, hr_psi, hpsi_eq⟩ := gwOuterTipDatum_psi0_eq prob
  obtain ⟨r₁, δ₁, C₁, L₁, hr₁, hδ₁, -, -, -, hroot⟩ := regRoot_lip
  obtain ⟨R₂, Dmax, hR₂, -, hchart⟩ := exists_ampChart
  obtain ⟨ε₁, Ls, hε₁, -, hσlip⟩ := exists_sigmaHol_lip
  obtain ⟨ρ_v, hρ_v, hreal_v⟩ := virV_real_pos
  have hKpos : 0 < psiKtip := by unfold psiKtip; have := betaTip_pos; positivity
  -- `virXPrime ≠ 0` near `0`
  have hXp_ne : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), virXPrime a ≠ 0 := by
    have h0 : virXPrime 0 ≠ 0 := by rw [virXPrime_zero]; exact Complex.ofReal_ne_zero.mpr xiStar_pos.ne'
    exact contDiffAt_virXPrime.continuousAt.eventually_ne h0
  have hXp_cd : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), ContDiffAt ℂ 1 virXPrime a :=
    (contDiffAt_virXPrime.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).eventually (by simp)
  have hPsi_cd : ∀ᶠ a : ℂ in 𝓝 (0 : ℂ), DifferentiableAt ℂ (gwPsi prob prob.hw 0) a :=
    (analyticAt_gwPsi_zero prob).eventually_analyticAt.mono fun _ h => h.differentiableAt
  obtain ⟨r_a, hr_a, hball_a⟩ := Metric.eventually_nhds_iff_ball.mp (hXp_ne.and (hXp_cd.and hPsi_cd))
  -- `gwThetaOutC` matches `arg (GoutWA (I * y))` for real `v = virV s a > 0` small
  have hVre : Tendsto (fun p : ℂ × ℂ => (virV p.1 p.2).re) (𝓝 ((0 : ℂ), (0 : ℂ))) (𝓝 0) := by
    have h := contDiffAt_virV.continuousAt.tendsto
    rw [virV_zero_zero] at h
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp h
  have hθ_gw : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), 0 ≤ (virV p.1 p.2).re →
      gwThetaOutC prob prob.hw (((virV p.1 p.2).re : ℝ) : ℂ) =
        (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY (Upper.Saddle.edgeF (virV p.1 p.2).re) : ℂ))) : ℂ) :=
    hVre.eventually (gwThetaOutC_ofReal_nonneg prob prob.hw)
  obtain ⟨r_th, hr_th, hball_th⟩ := Metric.eventually_nhds_iff_ball.mp hθ_gw
  set r : ℝ := min (min (min r_sm (psiKtip * r_psi)) (min r₁ R₂)) (min (min ε₁ ρ_v) (min r_a r_th)) with hrdef
  have hrpos : 0 < r := lt_min (lt_min (lt_min hr_sm (mul_pos hKpos hr_psi)) (lt_min hr₁ hR₂))
    (lt_min (lt_min hε₁ hρ_v) (lt_min hr_a hr_th))
  have hr_sm' : r ≤ r_sm := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr_psi' : r ≤ psiKtip * r_psi := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr_r1' : r ≤ r₁ := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr_R2' : r ≤ R₂ := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hr_ε1' : r ≤ ε₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr_ρv' : r ≤ ρ_v := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr_ra' : r ≤ r_a := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr_rth' : r ≤ r_th := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hpsi_match : ∀ a : ℂ, ‖a‖ < r →
      (psiKtip : ℂ) * (gwOuterTipDatum prob).psi0 (a / (psiKtip : ℂ)) = gwPsi prob prob.hw 0 a := by
    intro a ha
    have hdiv : a / (psiKtip : ℂ) ∈ ball (0 : ℂ) r_psi := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hKpos, div_lt_iff₀ hKpos]
      exact (ha.trans_le hr_psi').trans_eq (mul_comm _ _)
    rw [hpsi_eq _ hdiv]
    unfold gwPsi psiKtip
    rw [Real.zero_rpow (by norm_num)]
    congr 2
    push_cast
    ring
  -- holomorphy of `smoothAmp0OfFields` on `ball (I/2) (1/32)`
  have hsm0_diff : DifferentiableOn ℂ (smoothAmp0OfFields prob.w (gwAmpFix prob)) (ball (Complex.I / 2) (1 / 32)) := by
    intro b hb
    have hb0 := im_pos_of_mem_ball' hb
    have hband : b ∈ bandUpper (1 / 8) := by
      change |b.im - 1 / 2| < 1 / 8
      have h1 : ‖b - Complex.I / 2‖ < 1 / 32 := by simpa [dist_eq_norm] using hb
      have h2 := Complex.abs_im_le_norm (b - Complex.I / 2)
      have h3 : (b - Complex.I / 2).im = b.im - 1 / 2 := by simp
      rw [h3] at h2; linarith
    have h1 : DifferentiableAt ℂ (gwAmpFix prob) b :=
      (differentiableOn_gwAmpFix prob).differentiableAt
        ((isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const).mem_nhds hband)
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (-Complex.I * w) ^ (prob.w - 1)) b :=
      ((differentiableAt_const _).mul differentiableAt_id).pow _
    have h3 : DifferentiableAt ℂ (fun w : ℂ => w ^ (1 / 2 : ℂ)) b :=
      differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inr (by linarith : b.im ≠ 0)))
    exact ((h1.mul h2).mul h3).differentiableWithinAt
  have hrefl_diff : DifferentiableOn ℂ
      (fun w : ℂ => starRingEnd ℂ (smoothAmp0OfFields prob.w (gwAmpFix prob) (starRingEnd ℂ w + Complex.I / 2)))
      (ball (0 : ℂ) (1 / 32)) := by
    intro u hu
    have hu' : ‖u‖ < 1 / 32 := mem_ball_zero_iff.mp hu
    have h1 : DifferentiableAt ℂ (smoothAmp0OfFields prob.w (gwAmpFix prob)) (starRingEnd ℂ u + Complex.I / 2) :=
      hsm0_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_of_conj_chart hu'))
    exact (differentiableAt_conj_conj
      (g := fun w => smoothAmp0OfFields prob.w (gwAmpFix prob) (w + Complex.I / 2))
      (h1.comp (starRingEnd ℂ u) (differentiableAt_id.add_const _))).differentiableWithinAt
  refine ⟨r, hrpos, fun a ha => ?_⟩
  have haC : ‖(a : ℂ)‖ < r := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha
  have hdiff_L : DifferentiableOn ℂ (fun s => ampB0OfFields prob.w (gwAmpFix prob) (gwOuterTipDatum prob) s (a : ℂ))
      (ball (0 : ℂ) r) := by
    intro s hs
    have hsn : ‖s‖ < r := mem_ball_zero_iff.mp hs
    have hp : ‖(s, (a : ℂ))‖ < R₂ := by
      rw [Prod.norm_def, max_lt_iff]; exact ⟨hsn.trans_le hr_R2', haC.trans_le hr_R2'⟩
    obtain ⟨hVn, hVcd, hDcd, -⟩ := hchart (s, (a : ℂ)) hp
    obtain ⟨-, -, -, -, -, -, hRcd, -⟩ := hroot 0 le_rfl hδ₁ s (a : ℂ) (hsn.trans_le hr_r1') (haC.trans_le hr_r1')
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, (a : ℂ))) s :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    have hdR : DifferentiableAt ℂ (fun t : ℂ => regR 0 t (a : ℂ)) s :=
      DifferentiableAt.comp (g := fun p : ℂ × ℂ => regR 0 p.1 p.2) (f := fun t => (t, (a : ℂ))) s
        (hRcd.differentiableAt (by simp)) hi
    have hdV : DifferentiableAt ℂ (fun t : ℂ => virV t (a : ℂ)) s :=
      DifferentiableAt.comp (g := fun p : ℂ × ℂ => virV p.1 p.2) (f := fun t => (t, (a : ℂ))) s
        (hVcd.differentiableAt (by simp)) hi
    have hdD : DifferentiableAt ℂ (fun t : ℂ => deriv (fun σ => virV σ (a : ℂ)) t) s :=
      DifferentiableAt.comp (g := fun p : ℂ × ℂ => deriv (fun σ => virV σ p.2) p.1) (f := fun t => (t, (a : ℂ))) s
        (hDcd.differentiableAt (by simp)) hi
    have hdRefl : DifferentiableAt ℂ
        (fun t => starRingEnd ℂ (smoothAmp0OfFields prob.w (gwAmpFix prob) (starRingEnd ℂ (virV t (a : ℂ)) + Complex.I / 2))) s :=
      DifferentiableAt.comp
        (g := fun w => starRingEnd ℂ (smoothAmp0OfFields prob.w (gwAmpFix prob) (starRingEnd ℂ w + Complex.I / 2)))
        (f := fun t => virV t (a : ℂ)) s
        (hrefl_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hVn))) hdV
    have hdExp : DifferentiableAt ℂ
        (fun t => Complex.exp (-(Complex.I * ((psiKtip : ℂ) * (gwOuterTipDatum prob).psi0 ((a : ℂ) / (psiKtip : ℂ))) * t))) s :=
      (((differentiableAt_const _).mul differentiableAt_id).neg).cexp
    exact ((((differentiableAt_const _).mul hdR).mul hdRefl).mul hdD |>.mul hdExp).differentiableWithinAt
  have hdiff_R : DifferentiableOn ℂ (fun s => gwAmpB0 prob s (a : ℂ)) (ball (0 : ℂ) r) := by
    intro s hs
    have hsn : ‖s‖ < r := mem_ball_zero_iff.mp hs
    have hcd := hsm_gw s (a : ℂ) (hsn.trans_le hr_sm') (haC.trans_le hr_sm')
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, (a : ℂ))) s :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (DifferentiableAt.comp (g := fun p : ℂ × ℂ => gwAmpB0 prob p.1 p.2)
      (f := fun t => (t, (a : ℂ))) s (hcd.differentiableAt (by simp)) hi).differentiableWithinAt
  -- real-edge identification for `0 < s < r`
  have hreal_eq : ∀ s : ℝ, 0 < s → s < r →
      ampB0OfFields prob.w (gwAmpFix prob) (gwOuterTipDatum prob) (s : ℂ) (a : ℂ) =
        gwAmpB0 prob (s : ℂ) (a : ℂ) := by
    intro s hs0 hsr
    have hsC : ‖(s : ℂ)‖ < r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; exact hsr
    have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    have hgw_raw : gwAmpB0 prob (s : ℂ) (a : ℂ) = gwB0raw prob (s : ℂ) (a : ℂ) := by
      have h1 := hB0_gw a (ha.trans_le hr_sm') (s : ℂ) (hsC.trans_le hr_sm')
      simp only [gwB0, hsne, ↓reduceIte] at h1
      exact h1.symm
    rw [hgw_raw]
    obtain ⟨v, hv, hV, -⟩ := hreal_v s a (by rw [abs_of_pos hs0]; exact hsr.trans_le hr_ρv') (ha.trans_le hr_ρv') hs0
    have hpair_th : ((s : ℂ), (a : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) r_th := by
      rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨hsC.trans_le hr_rth', haC.trans_le hr_rth'⟩
    have hθ_eq : gwThetaOutC prob prob.hw (v : ℂ) =
        (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY (Upper.Saddle.edgeF v) : ℂ))) : ℂ) := by
      have h := hball_th _ hpair_th
      have hre : (virV (s : ℂ) (a : ℂ)).re = v := by rw [hV, Complex.ofReal_re]
      rw [hre] at h
      exact h hv.le
    -- `regR 0 s a = conj((1 - ζ_D(b))^{-1/2}) * √s`
    obtain ⟨-, h2, -, -, h5, -, -⟩ := hroot 0 le_rfl hδ₁ (s : ℂ) (a : ℂ) (hsC.trans_le hr_r1') (haC.trans_le hr_r1')
    obtain ⟨hσ0, -⟩ := hσlip (a : ℂ) 0 (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha.trans_le hr_ε1')
      (by simpa using hε₁)
    have e0 : (((0 / (2 - 0) : ℝ)) : ℂ) = 0 := by simp
    rw [e0, hσ0, zero_mul, add_zero] at h5
    simp only [sub_zero, Complex.ofReal_one, one_mul] at h5
    set b : ℂ := (v : ℂ) + Complex.I / 2 with hb
    have hZ : zetaDRefl (virV (s : ℂ) (a : ℂ)) = starRingEnd ℂ (zetaD b) := by
      rw [hV]; unfold zetaDRefl; rw [Complex.conj_ofReal]
    rw [hZ] at h5
    set w : ℂ := 1 - zetaD b with hw
    have hcw : starRingEnd ℂ w = (s : ℂ) * regQ 0 (s : ℂ) (a : ℂ) := by
      rw [hw, map_sub, map_one]; exact h5
    have hqim : (regQ 0 (s : ℂ) (a : ℂ)).im < 0 := by linarith only [h2, regKappa_pos]
    have hcw_im : (starRingEnd ℂ w).im < 0 := by
      rw [hcw]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_neg_of_pos_of_neg hs0 hqim
    have hw_arg : w.arg ≠ π := by
      intro h
      have := Complex.arg_eq_pi_iff.mp h
      have him : (starRingEnd ℂ w).im = -w.im := Complex.conj_im w
      linarith [this.2]
    have hcpow : starRingEnd ℂ (w ^ (-(1 / 2 : ℂ))) = (s : ℂ) ^ (-(1 / 2 : ℂ)) * regR 0 (s : ℂ) (a : ℂ) := by
      have h12 : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
        rw [map_neg, map_div₀, map_one, map_ofNat]
      have h := Complex.cpow_conj w (-(1 / 2 : ℂ)) hw_arg
      rw [h12] at h
      rw [h, Complex.conj_conj, hcw]
      unfold regR
      have harg1 : (regQ 0 (s : ℂ) (a : ℂ)).arg < 0 := Complex.arg_neg_iff.mpr hqim
      have hargs : ((s : ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg hs0.le
      exact Complex.mul_cpow ⟨by linarith [Complex.neg_pi_lt_arg (regQ 0 (s : ℂ) (a : ℂ))], by
        rw [hargs]; linarith [Real.pi_pos]⟩ _
    have hsq : (s : ℂ) ^ (-(1 / 2 : ℂ)) * ((√s : ℝ) : ℂ) = 1 := by
      rw [Complex.cpow_neg, ← b0_ofReal_cpow_half hs0.le]
      exact inv_mul_cancel₀ (by
        rw [Complex.cpow_def_of_ne_zero hsne]; exact Complex.exp_ne_zero _)
    have hR : regR 0 (s : ℂ) (a : ℂ) = starRingEnd ℂ (w ^ (-(1 / 2 : ℂ))) * ((√s : ℝ) : ℂ) := by
      rw [hcpow, mul_assoc, mul_comm (regR 0 (s : ℂ) (a : ℂ)), ← mul_assoc, hsq, one_mul]
    -- now substitute `gwAmpFix_edge_identity` and match `gwB0raw`
    obtain ⟨hvOf, hxOf, hF'⟩ := edge_chart_real hv
    have hy := lowerY_edgeF_mem hv
    set y : ℝ := lowerY (Upper.Saddle.edgeF v) with hydef
    have hy0 := hy.1
    have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hy2 : 0 < 1 + y ^ 2 := by positivity
    have hx : 0 < Upper.Saddle.edgeF v := by have := xOf_pos hy; rwa [hxOf] at this
    have hF'pos : 0 < Upper.Saddle.edgeF' v := by rw [hF']; positivity
    have hWpos := gw_Wslit_pos prob hy
    have hid := gwAmpFix_edge_identity prob hy
    rw [hvOf, hxOf, ← hF'] at hid
    have hconj_id : starRingEnd ℂ (smoothAmp0OfFields prob.w (gwAmpFix prob) b * w ^ (-(1 / 2 : ℂ))) =
        ((Upper.Saddle.edgeF v ^ (prob.w - 1) *
            (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 * √(Upper.Saddle.edgeF v * Upper.Saddle.edgeF' v) /
              (y * WslitWA prob.w (nullAmp prob) y)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ)) := by
      unfold smoothAmp0OfFields
      rw [hb, hw, hid, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp
    unfold ampB0OfFields
    rw [hV, Complex.conj_ofReal, hR, hpsi_match (a : ℂ) haC]
    have hcomb : (1 / virXPrime (a : ℂ)) ^ (prob.w - 1) *
        (starRingEnd ℂ (w ^ (-(1 / 2 : ℂ))) * ((√s : ℝ) : ℂ)) *
        starRingEnd ℂ (smoothAmp0OfFields prob.w (gwAmpFix prob) ((v : ℂ) + Complex.I / 2)) *
        deriv (fun t => virV t (a : ℂ)) (s : ℂ) *
        Complex.exp (-(Complex.I * gwPsi prob prob.hw 0 (a : ℂ) * (s : ℂ))) =
        (1 / virXPrime (a : ℂ)) ^ (prob.w - 1) *
          starRingEnd ℂ (smoothAmp0OfFields prob.w (gwAmpFix prob) b * w ^ (-(1 / 2 : ℂ))) *
          ((√s : ℝ) : ℂ) * deriv (fun t => virV t (a : ℂ)) (s : ℂ) *
          Complex.exp (-(Complex.I * (s : ℂ) * gwPsi prob prob.hw 0 (a : ℂ))) := by
      rw [← hb, map_mul]; ring
    rw [hcomb, hconj_id]
    have hy_c : yVirC (v : ℂ) = (y : ℂ) := yVirC_ofReal_nonneg hv.le
    have hF_c : virEdgeFC (v : ℂ) = (Upper.Saddle.edgeF v : ℂ) := virEdgeFC_ofReal v
    have hF'_c : virEdgeFC' (v : ℂ) = (Upper.Saddle.edgeF' v : ℂ) := virEdgeFC'_ofReal v
    unfold gwB0raw
    simp only [hV, hy_c, hF_c, hF'_c, hθ_eq]
    have hxi : 0 < xiStar := xiStar_pos
    have hW_eq : (WslitWA prob.w (nullAmp prob) y : ℂ) =
        ((Upper.Saddle.edgeF v : ℂ) / (xiStar : ℂ)) ^ (prob.w - 1) *
          (((Upper.Saddle.edgeF v : ℂ) / (xiStar : ℂ)) ^ (1 / 2 : ℂ) *
            (nullPolyExpC prob (Upper.Saddle.edgeF v : ℂ) / nullPolyExpC prob (xiStar : ℂ)) /
              ((1 - (y : ℂ) ^ 2) * (1 + 6 * (y : ℂ) ^ 2 + (y : ℂ) ^ 4) ^ (1 / 2 : ℂ))) := by
      unfold WslitWA
      rw [hxOf]
      have hw_split : ((prob.w : ℝ) - 1 / 2) = ((prob.w - 1 : ℕ) : ℝ) + 1 / 2 := by
        have hw1 : (1 : ℕ) ≤ prob.w := prob.hw
        rw [Nat.cast_sub hw1, Nat.cast_one]; ring
      have hrpow_split : (Upper.Saddle.edgeF v / xiStar) ^ ((prob.w : ℝ) - 1 / 2) =
          (Upper.Saddle.edgeF v / xiStar) ^ (prob.w - 1) * √(Upper.Saddle.edgeF v / xiStar) := by
        rw [hw_split, Real.rpow_add (div_pos hx hxi), Real.rpow_natCast, Real.sqrt_eq_rpow]
      have e1 : ((Upper.Saddle.edgeF v : ℂ) / (xiStar : ℂ)) ^ (1 / 2 : ℂ) =
          ((√(Upper.Saddle.edgeF v / xiStar) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow (div_nonneg hx.le hxi.le), ← Real.sqrt_eq_rpow]
      have e2 : (1 + 6 * (y : ℂ) ^ 2 + (y : ℂ) ^ 4) ^ (1 / 2 : ℂ) =
          ((√(1 + 6 * y ^ 2 + y ^ 4) : ℝ) : ℂ) := by
        rw [show (1 + 6 * (y : ℂ) ^ 2 + (y : ℂ) ^ 4) = ((1 + 6 * y ^ 2 + y ^ 4 : ℝ) : ℂ) by push_cast; ring,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
      have eQ1 : nullPolyExpC prob (Upper.Saddle.edgeF v : ℂ) = (nullAmp prob (Upper.Saddle.edgeF v) : ℂ) :=
        nullPolyExpC_ofReal prob _
      have eQ2 : nullPolyExpC prob (xiStar : ℂ) = (nullAmp prob xiStar : ℂ) :=
        nullPolyExpC_ofReal prob _
      rw [hrpow_split, e1, e2, eQ1, eQ2]
      push_cast
      ring
    have hrad : ((s : ℂ) * (Upper.Saddle.edgeF v : ℂ) * (Upper.Saddle.edgeF' v : ℂ) / (y : ℂ) ^ 2) ^ (1 / 2 : ℂ) =
        ((√s * (√(Upper.Saddle.edgeF v * Upper.Saddle.edgeF' v) / y) : ℝ) : ℂ) := by
      have hpos : 0 < s * Upper.Saddle.edgeF v * Upper.Saddle.edgeF' v / y ^ 2 := by positivity
      rw [show (s : ℂ) * (Upper.Saddle.edgeF v : ℂ) * (Upper.Saddle.edgeF' v : ℂ) / (y : ℂ) ^ 2 =
            ((s * Upper.Saddle.edgeF v * Upper.Saddle.edgeF' v / y ^ 2 : ℝ) : ℂ) by push_cast; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hpos.le, ← Real.sqrt_eq_rpow]
      congr 1
      rw [show s * Upper.Saddle.edgeF v * Upper.Saddle.edgeF' v / y ^ 2 =
            s * (Upper.Saddle.edgeF v * Upper.Saddle.edgeF' v) / y ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul hs0.le, Real.sqrt_sq hy0.le]
      ring
    have hW_ne : ((Upper.Saddle.edgeF v : ℂ) / (xiStar : ℂ)) ^ (1 / 2 : ℂ) *
        (nullPolyExpC prob (Upper.Saddle.edgeF v : ℂ) / nullPolyExpC prob (xiStar : ℂ)) /
          ((1 - (y : ℂ) ^ 2) * (1 + 6 * (y : ℂ) ^ 2 + (y : ℂ) ^ 4) ^ (1 / 2 : ℂ)) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hW_eq
      exact (Complex.ofReal_ne_zero.mpr hWpos.ne') hW_eq
    have hXp_ne' : virXPrime (a : ℂ) ≠ 0 := (hball_a _ (mem_ball_zero_iff.mpr (haC.trans_le hr_ra'))).1
    have hF_ne : (Upper.Saddle.edgeF v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hxi_ne : (xiStar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxi.ne'
    have hy0c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    have hy2c : (1 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hy2.ne'
    have hexp_mul : Complex.exp (Complex.I * ((Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ) -
          (s : ℂ) * gwPsi prob prob.hw 0 (a : ℂ))) =
        Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ)) *
          Complex.exp (-(Complex.I * (s : ℂ) * gwPsi prob prob.hw 0 (a : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hrad, hexp_mul]
    push_cast
    rw [hW_eq]
    rw [one_div, inv_pow, div_pow, div_pow]
    set Wc := ((Upper.Saddle.edgeF v : ℂ) / (xiStar : ℂ)) ^ (1 / 2 : ℂ) *
        (nullPolyExpC prob (Upper.Saddle.edgeF v : ℂ) / nullPolyExpC prob (xiStar : ℂ)) /
          ((1 - (y : ℂ) ^ 2) * (1 + 6 * (y : ℂ) ^ 2 + (y : ℂ) ^ 4) ^ (1 / 2 : ℂ))
    generalize virXPrime (a : ℂ) = Xp at hXp_ne' ⊢
    generalize (Upper.Saddle.edgeF v : ℂ) = Fc at hF_ne ⊢
    generalize (xiStar : ℂ) = Xc at hxi_ne ⊢
    generalize (y : ℂ) = yc at hy0c hy2c ⊢
    generalize (√(Upper.Saddle.edgeF v * Upper.Saddle.edgeF' v) : ℂ) = R1
    generalize (√s : ℂ) = R2
    generalize deriv (fun t => virV t (a : ℂ)) (s : ℂ) = Ds
    generalize Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ)) = E1
    generalize Complex.exp (-(Complex.I * (s : ℂ) * gwPsi prob prob.hw 0 (a : ℂ))) = E2
    have hXp_p : Xp ^ (prob.w - 1) ≠ 0 := pow_ne_zero _ hXp_ne'
    have hFc_p : Fc ^ (prob.w - 1) ≠ 0 := pow_ne_zero _ hF_ne
    have hXc_p : Xc ^ (prob.w - 1) ≠ 0 := pow_ne_zero _ hxi_ne
    field_simp [hXp_p, hFc_p, hXc_p, hy0c, hy2c, hW_ne]
  -- identity theorem on `ball 0 r`
  have han : AnalyticOnNhd ℂ
      (fun s => ampB0OfFields prob.w (gwAmpFix prob) (gwOuterTipDatum prob) s (a : ℂ) - gwAmpB0 prob s (a : ℂ))
      (ball (0 : ℂ) r) := (hdiff_L.sub hdiff_R).analyticOnNhd isOpen_ball
  have hfreq : ∃ᶠ z in 𝓝[≠] ((r / 2 : ℝ) : ℂ),
      ampB0OfFields prob.w (gwAmpFix prob) (gwOuterTipDatum prob) z (a : ℂ) - gwAmpB0 prob z (a : ℂ) = 0 := by
    have hmap : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (r / 2 : ℝ)) (𝓝[≠] ((r / 2 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun h => ht (Complex.ofReal_injective h)
    refine hmap.frequently ?_
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] (r / 2 : ℝ),
        ampB0OfFields prob.w (gwAmpFix prob) (gwOuterTipDatum prob) (t : ℂ) (a : ℂ) - gwAmpB0 prob (t : ℂ) (a : ℂ) = 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith : (0 : ℝ) < r / 2) (by linarith : r / 2 < r))] with t ht
      exact sub_eq_zero.mpr (hreal_eq t ht.1 ht.2)
    exact hev.frequently
  have hz0 : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hrpos)]
    exact half_lt_self hrpos
  intro s hs
  exact sub_eq_zero.mp (han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected hz0 hfreq (mem_ball_zero_iff.mpr hs))

/-- General-weight `UpperDatum` for any `prob : FixedWeightProblem`, extending `gwOuterTipDatum prob`
with positivity/tip-boundedness of `WslitWA`, `gwCsubUp prob`, the stripped envelope `gwEeExt prob`,
and the smooth factor `gwAmpFix prob` (`ctu:B0`, `ctu:Csub`, `ctu:strip`, `ctu:smooth-env`,
`ctu:tip-window`). -/
noncomputable def gwUpperDatum (prob : FixedWeightProblem) : UpperDatum where
  toOuterTipDatum := gwOuterTipDatum prob
  hWslit_pos := fun _ hy => gw_Wslit_pos prob hy
  hWslit_bdd := gw_Wslit_bdd prob
  CsubUp := gwCsubUp prob
  hCsubUp_bdd := gwCsubUp_bdd prob
  prob := prob
  EeExt := gwEeExt prob
  hEeExt_diff := fun hδ0 hδ1 => differentiableOn_gwEeExt prob hδ0 hδ1
  hEeExt_neg := fun hδ0 hδ4 => gwEeExt_neg prob hδ0 hδ4
  hEeExt_real := fun hδ0 hδ4 => gwEeExt_real_pos prob hδ0 hδ4
  hEeExt_strip_le := gw_EeExt_strip_le prob
  ampFix := gwAmpFix prob
  hEeExt_factor := fun {_} hδ0 hδ1 {_} hb hlt => gwEeExt_factor prob hδ0 hδ1 hb hlt
  hampFix_diff := differentiableOn_gwAmpFix prob
  hampFix_logDeriv := gwAmpFix_logDeriv prob
  hampFix_bound := gwAmpFix_bound prob
  hampFix_edge_eq := fun _ hy hG => gwAmpFix_edge_eq prob hy hG
  hgout_coupling := fun _ hy => goutWA_coupling prob.w (jetAmplitude_nullAmp prob) hy
  hWslit_cont := gw_Wslit_cont prob
  hWslit_lower := gw_Wslit_lower prob
  hEeExt_modulus := fun {_} hδ0 hδ4 {_} hx => gwEeExt_modulus_identity prob hδ0 hδ4 hx
  hEeExt_modulus_lobe := fun {_} hδ0 hδ4 {_} hx => gwEeExt_modulus_identity_lobe prob hδ0 hδ4 hx
  hfDelta_cont := fun {_} hδ0 hδ4 =>
    (fDelta_hAdm (goutWA_outerDatum_g1OutWA prob.w prob.hw (jetAmplitude_nullAmp prob)) hδ0 (by linarith)).cont
  B0ev := gwB0ev prob
  hB0ev_eq := by
    obtain ⟨r1, hr1, -, hB0⟩ := gwAmpB0_smooth_and_eq prob
    obtain ⟨r2, hr2, hEq⟩ := gwAmpB0_eq_ampB0OfFields prob
    set r : ℝ := min r1 r2
    have hr : 0 < r := lt_min hr1 hr2
    refine ⟨r, hr, fun a ha q hq => ?_⟩
    have ha1 : |a| < r1 := ha.trans_le (min_le_left _ _)
    have ha2 : |a| < r2 := ha.trans_le (min_le_right _ _)
    have hqb : q ∈ ball (0 : ℂ) (r ^ 2) := mem_ball_zero_iff.mpr hq
    have hw : ‖q ^ (2⁻¹ : ℂ)‖ < r := mem_ball_zero_iff.mp (norm_cpow_inv_two_lt hr.le hqb)
    have hw' : ‖-(q ^ (2⁻¹ : ℂ))‖ < r := by rwa [norm_neg]
    unfold gwB0ev evenPart evenKernel
    rw [show (1 / 2 : ℂ) = 2⁻¹ by norm_num,
      hB0 a ha1 _ (hw.trans_le (min_le_left _ _)),
      hB0 a ha1 _ (hw'.trans_le (min_le_left _ _)),
      ← hEq a ha2 _ (hw.trans_le (min_le_right _ _)),
      ← hEq a ha2 _ (hw'.trans_le (min_le_right _ _))]
  hCsubUp_eq := fun _ => rfl
  hWslit_eq := fun y _ => by
    change WslitWA prob.w (nullAmp prob) y = _
    unfold WslitWA nullAmp
    simp only [show ∀ x : ℝ, -(4 * π * x) = -4 * π * x by intro x; ring]

lemma gwUpperDatum_prob (prob : FixedWeightProblem) :
    (gwUpperDatum prob).prob = prob := rfl

lemma gwUpperDatum_EeExt (prob : FixedWeightProblem) :
    (gwUpperDatum prob).EeExt = gwEeExt prob := rfl

lemma gwUpperDatum_toOuterTipDatum (prob : FixedWeightProblem) :
    (gwUpperDatum prob).toOuterTipDatum = gwOuterTipDatum prob := rfl

lemma gwUpperDatum_toOuterStripDatum (prob : FixedWeightProblem) :
    (gwUpperDatum prob).toOuterStripDatum = gwOuterStripDatum prob := rfl

lemma gwUpperDatum_CsubUp (prob : FixedWeightProblem) :
    (gwUpperDatum prob).CsubUp = gwCsubUp prob := rfl

lemma gwUpperDatum_B0ev (prob : FixedWeightProblem) :
    (gwUpperDatum prob).B0ev = gwB0ev prob := rfl

/-- **Full `E1` at general fixed weight** (`cts:upper-design`, `ctu:tip-window`):
`E1Of (gwUpperDatum prob)` holds unconditionally for every `prob : FixedWeightProblem`. -/
theorem gw_e1 (prob : FixedWeightProblem) : E1Of (gwUpperDatum prob) :=
  e1Of (gwUpperDatum prob)

/-- **Full `E2` at general fixed weight** (`cts:upper-design`, Lemma C11 (2), first part; `cmb:K3`; `ctu:tip-window`):
`E2Of (gwUpperDatum prob)` holds unconditionally for every `prob : FixedWeightProblem`. -/
theorem gw_e2 (prob : FixedWeightProblem) : UpperE2.E2Of (gwUpperDatum prob) :=
  UpperE2.e2Of (gwUpperDatum prob)

/-! ### 5. Concrete exercises: `w = 2, Q ≡ 1` (`c₁(δ) < 0`) and `μ = 1 / 8 < 1 / 4` -/

/-- Full `E1` at `w = 2, Q ≡ 1` (where `c₁(δ) < 0`, opposite sign from Virasoro). -/
theorem probW2Q1_e1 : E1Of (gwUpperDatum probW2Q1) := gw_e1 probW2Q1

/-- Full `E1` at `w = 1, m = 1, μ = 1 / 8 < 1 / 4` (where `gwDecayRateX = π / 4 < 1`). -/
theorem probFracMu_e1 : E1Of (gwUpperDatum probFracMu) := gw_e1 probFracMu

/-- Full `E2` at `w = 2, Q ≡ 1` (where `c₁(δ) < 0`, opposite sign from Virasoro). -/
theorem probW2Q1_e2 : UpperE2.E2Of (gwUpperDatum probW2Q1) := gw_e2 probW2Q1

/-- Full `E2` at `w = 1, m = 1, μ = 1 / 8 < 1 / 4` (where `gwDecayRateX = π / 4 < 1`). -/
theorem probFracMu_e2 : UpperE2.E2Of (gwUpperDatum probFracMu) := gw_e2 probFracMu

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gwCsubUp_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gwCsubUp_reg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gwUpperDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gwUpperDatum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.gw_e2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probW2Q1_e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_e1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probFracMu_e1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_e1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probW2Q1_e2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_e2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.probFracMu_e2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_e2

end FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
