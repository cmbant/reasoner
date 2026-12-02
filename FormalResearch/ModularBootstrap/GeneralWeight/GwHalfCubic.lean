module

public import FormalResearch.ModularBootstrap.GeneralWeight.OuterPhaseChart
public import FormalResearch.ModularBootstrap.FiveTerm.LowerKedgeHalfCubicData
public import FormalResearch.ModularBootstrap.WeightAxioms.ComplexAsymptotics
public import FormalResearch.Special.AiryAsymBiPos
public import FormalResearch.Special.AiryAsymBiNeg

/-!
# General-Weight `HalfCubicData` Instance and Coarse Half-Cubic Approximation (`cts:Kedge-signed`, Step A6.2)

Constructs the general-weight CFU amplitude and `HalfCubicData` instance for any
`prob : FixedWeightProblem` with `hw : 1 ≤ prob.w`, reusing the `(w, Q)`-independent CFU map
`virV`, `virXPrime`, `virMGeo` (`FiveTerm/LowerKedgeCfu`) and the shared `ε`-perturbation factor
`virEb` (`FiveTerm/LowerKedgeHalfCubic`), with the `(w, Q)` dependence entering solely through:
* `gwPsi prob hw n a`: rescaled general-weight fold-chart shift from `gwPsiEps` (`OuterPhaseChart`),
  satisfying `gwPsi prob hw n a - gwPsi prob hw 0 a = virPsi n a - virPsi 0 a` identically;
* `gwThetaOutC prob hw v`: complexified outer phase from `gwToutPack` (`OuterPhaseChart`);
* `gwAmpRatio prob s a`: even-in-`s` holomorphic amplitude ratio
  `(Q_*(F(V)) / Q_*(x')) * ((1 - e^{-4π x'}) / (1 - e^{-4π F(V)}))^2`, equal to `1` at `s^2 + a = 0`.

Main results:
* `gwHalfCubic prob hw : HalfCubicData`, matching `gwUhat` via `gwHalfCubic_uReal_eq_gwUhat`;
* `gwHalfCubic_CnStar_TnStar_bounds`: `CnStar n a = 1 + O(n⁻¹)` and `TnStar n a = O(n⁻¹)`;
* `gwHalfCubic_fsOpCh_approx`: `|fsOpCh (fsChain ...) u (fun w => d.B c a (lam * w)) - fsK u| ≤ C * c ^ (-2/3)`
  via `FineOrderSigned.fs_aux`.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.SignUncertainty
open FormalResearch.SignUncertainty.FineOrderSigned

noncomputable section

local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### 1. General-weight shift `gwPsi`, outer phase `gwThetaOutC`, and amplitude ratio `gwAmpRatio` -/

/-- Rescaled general-weight shift `ψ_n^{(w,Q)}(a) = 2^{2/3} β_* gwPsiEps(n^{-2}, (2^{2/3} β_*)^{-1} a)`. -/
def gwPsi (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) (n : ℝ) (a : ℂ) : ℂ :=
  (((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip : ℝ) : ℂ) *
    gwPsiEps prob.w hw (jetAmplitude_nullAmp prob) (n ^ (-2 : ℝ))
      (((((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip)⁻¹ : ℝ) : ℂ) * a)

/-- The `ε`-perturbation of the fold-chart shift is independent of `(w, Q)` for `n ≥ 2`. -/
lemma gwPsi_sub_zero (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) {n : ℝ} (hn : 2 ≤ n) (a : ℂ) :
    gwPsi prob hw n a - gwPsi prob hw 0 a = virPsi n a - virPsi 0 a := by
  have hε0 : 0 ≤ n ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hε1 : n ^ (-2 : ℝ) ≤ 1 / 4 := by
    have h1 : n ^ (-2 : ℝ) = (n ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]
    rw [h1, one_div, inv_le_inv₀ (by positivity) (by norm_num)]; nlinarith
  have h0 : (0 : ℝ) ^ (-2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  unfold gwPsi virPsi gwPsiEps virasoroPsiEps
  rw [h0]
  have hcond1 : 0 ≤ n ^ (-2 : ℝ) ∧ n ^ (-2 : ℝ) ≤ 1 / 4 := ⟨hε0, hε1⟩
  have hcond0 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 / 4 := ⟨le_rfl, by norm_num⟩
  simp only [hcond1, hcond0, and_self, ↓reduceIte]
  ring

/-- Complexified odd edge outer phase `θ_out^{(w,Q)}(y(F(v))) = yVirC(v) * Tout(yVirC(v)^2)`. -/
def gwThetaOutC (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) (v : ℂ) : ℂ :=
  yVirC v * (gwToutPack prob.w hw (jetAmplitude_nullAmp prob)).Tout (yVirC v ^ 2)

/-- Even-in-`s` holomorphic amplitude ratio converting the Virasoro `(1 - e^{-4πx})^2` factor
inside `virMGeo` into the general-weight null-vector amplitude `Q_*(x) = nullPolyExpC prob x`. -/
def gwAmpRatio (prob : FixedWeightProblem) (s a : ℂ) : ℂ :=
  (nullPolyExpC prob (virEdgeFC (virV s a)) / nullPolyExpC prob (virXPrime a)) *
    ((1 - Complex.exp (-4 * (π : ℂ) * virXPrime a)) /
      (1 - Complex.exp (-4 * (π : ℂ) * virEdgeFC (virV s a)))) ^ 2

/-- Combined saddle-normalized general-weight geometric, amplitude-ratio, and outer-phase factor
`G₀^{(w,Q)}(s, a)`, equal to `1` at `s = ±√(-a)` for small real `a < 0`. -/
def gwPhaseFactor (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) (s a : ℂ) : ℂ :=
  virMGeo s a * gwAmpRatio prob s a *
    Complex.exp (Complex.I * (gwThetaOutC prob hw (virV s a) - s * gwPsi prob hw 0 a))

private lemma gwInv_sq_le_quarter {n : ℝ} (hn : 2 ≤ n) : n ^ (-2 : ℝ) ≤ 1 / 4 := by
  have h1 : n ^ (-2 : ℝ) = (n ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]
  rw [h1, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
  nlinarith

private lemma gwNot_inv_sq_le_quarter {n : ℝ} (hn : 1 ≤ n) (h : ¬ 2 ≤ n) :
    ¬ (0 ≤ n ^ (-2 : ℝ) ∧ n ^ (-2 : ℝ) ≤ 1 / 4) := by
  intro ⟨_, hle⟩
  have h1 : n ^ (-2 : ℝ) = (n ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]
  rw [h1, one_div, inv_le_inv₀ (by positivity) (by norm_num)] at hle
  nlinarith

lemma nullPolyExpC_conj (prob : FixedWeightProblem) (b : ℂ) :
    nullPolyExpC prob (starRingEnd ℂ b) = starRingEnd ℂ (nullPolyExpC prob b) := by
  unfold nullPolyExpC
  rw [map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_sub, map_one, ← Complex.exp_conj]
  congr 2
  simp [map_mul, map_neg, Complex.conj_ofReal, map_ofNat]

lemma gwThetaOutC_neg (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) (v : ℂ) :
    gwThetaOutC prob hw (-v) = -gwThetaOutC prob hw v := by
  unfold gwThetaOutC
  rw [yVirC_neg, neg_sq]
  ring

lemma gwThetaOutC_conj (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∀ᶠ v : ℂ in 𝓝 0, gwThetaOutC prob hw (starRingEnd ℂ v) = starRingEnd ℂ (gwThetaOutC prob hw v) := by
  let tp := gwToutPack prob.w hw (jetAmplitude_nullAmp prob)
  have hcont : ContinuousAt yVirC 0 :=
    ((differentiableOn_yVirC 0 (by simp)).differentiableAt (isOpen_virStrip.mem_nhds (by simp))).continuousAt
  have hy_ball : ∀ᶠ v : ℂ in 𝓝 0, yVirC v ^ 2 ∈ ball (0 : ℂ) tp.rTout := by
    have hsq : Tendsto (fun v : ℂ => yVirC v ^ 2) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun v : ℂ => yVirC v ^ 2) 0 := hcont.pow 2
      simpa [yVirC_zero] using hc.tendsto
    exact hsq.eventually (Metric.ball_mem_nhds 0 tp.hrTout_pos)
  have hstrip : {v : ℂ | |v.im| < 1 / 2} ∈ 𝓝 (0 : ℂ) :=
    isOpen_virStrip.mem_nhds (by simp)
  filter_upwards [hstrip, hy_ball] with v hv hyb
  unfold gwThetaOutC
  rw [yVirC_conj hv, map_mul]
  congr 1
  rw [show (starRingEnd ℂ (yVirC v)) ^ 2 = starRingEnd ℂ (yVirC v ^ 2) by simp,
    tp.hTout_conj _ hyb]

lemma gwThetaOutC_analyticAt (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    AnalyticAt ℂ (gwThetaOutC prob hw) 0 := by
  let tp := gwToutPack prob.w hw (jetAmplitude_nullAmp prob)
  have hy_an : AnalyticAt ℂ yVirC 0 := analyticOnNhd_yVirC 0 (by simp)
  have hT_an : AnalyticAt ℂ tp.Tout 0 :=
    tp.hTout_diff.analyticOnNhd isOpen_ball 0 (mem_ball_self tp.hrTout_pos)
  have hsq_an : AnalyticAt ℂ (fun v : ℂ => tp.Tout (yVirC v ^ 2)) 0 :=
    hT_an.comp_of_eq (hy_an.pow 2) (by simp [yVirC_zero])
  exact hy_an.mul hsq_an

lemma gwThetaOutC_ofReal_nonneg (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∀ᶠ v : ℝ in 𝓝 (0 : ℝ), 0 ≤ v →
      gwThetaOutC prob hw (v : ℂ) =
        (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ) := by
  let tp := gwToutPack prob.w hw (jetAmplitude_nullAmp prob)
  have hcont_y : ContinuousAt (fun v : ℝ => (yVirC (v : ℂ)).re) 0 := by
    have h1 := ((differentiableOn_yVirC 0 (by simp)).differentiableAt
      (isOpen_virStrip.mem_nhds (by simp))).continuousAt.comp_of_eq
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))) Complex.ofReal_zero
    exact Complex.continuous_re.continuousAt.comp h1
  have hlt : ∀ᶠ v : ℝ in 𝓝 (0 : ℝ), (yVirC (v : ℂ)).re < tp.yTout := by
    have h0 : (yVirC ((0 : ℝ) : ℂ)).re < tp.yTout := by
      rw [Complex.ofReal_zero, yVirC_zero, Complex.zero_re]
      exact tp.hyTout_pos
    exact hcont_y.eventually (isOpen_Iio.mem_nhds h0)
  filter_upwards [hlt] with v hv_lt hv0
  rcases hv0.eq_or_lt with rfl | hv_pos
  · have hy0 : lowerY (edgeF 0) = 0 := by
      have := yVirC_ofReal_nonneg le_rfl
      rw [Complex.ofReal_zero, yVirC_zero] at this
      exact Complex.ofReal_eq_zero.mp this.symm
    unfold gwThetaOutC
    rw [Complex.ofReal_zero, yVirC_zero, zero_mul, hy0, Complex.ofReal_zero, mul_zero,
      goutWA_zero prob.w (jetAmplitude_nullAmp prob), Complex.arg_one, Complex.ofReal_zero]
  · have hy_c : yVirC (v : ℂ) = (lowerY (edgeF v) : ℂ) := yVirC_ofReal_nonneg hv0
    have hy_re : lowerY (edgeF v) = (yVirC (v : ℂ)).re := by rw [hy_c, Complex.ofReal_re]
    have hx_gt : xiStar < edgeF v := by
      rw [← edgeF_zero]; exact edgeF_strictMonoOn le_rfl hv0 hv_pos
    have hy_pos : 0 < lowerY (edgeF v) := (yOfX_mem hx_gt).1
    have hy_lt : lowerY (edgeF v) < tp.yTout := by rwa [hy_re]
    have hy2_ball : (((lowerY (edgeF v) ^ 2 : ℝ)) : ℂ) ∈ ball (0 : ℂ) tp.rTout := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsq : lowerY (edgeF v) ^ 2 < tp.yTout ^ 2 := sq_lt_sq' (by linarith) hy_lt
      linarith [tp.hy2_le, tp.hrTout_pos]
    have hTout_im : (tp.Tout (((lowerY (edgeF v) ^ 2 : ℝ)) : ℂ)).im = 0 := by
      have hc := tp.hTout_conj _ hy2_ball
      rw [Complex.conj_ofReal] at hc
      exact Complex.conj_eq_iff_im.mp hc.symm
    have hTout_c : tp.Tout (((lowerY (edgeF v) ^ 2 : ℝ)) : ℂ) =
        (((tp.Tout (((lowerY (edgeF v) ^ 2 : ℝ)) : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl hTout_im
    have hreal := tp.hTout_real (lowerY (edgeF v)) hy_pos hy_lt
    unfold gwThetaOutC
    rw [hy_c, ← Complex.ofReal_pow, hTout_c, ← Complex.ofReal_mul, hreal]

lemma gwAmpRatio_neg (prob : FixedWeightProblem) (s a : ℂ) :
    gwAmpRatio prob (-s) a = gwAmpRatio prob s a := by
  unfold gwAmpRatio
  rw [virV_neg, virEdgeFC_neg]

lemma contDiffAt_gwAmpRatio (prob : FixedWeightProblem) :
    ContDiffAt ℂ ∞' (fun p : ℂ × ℂ => gwAmpRatio prob p.1 p.2) (0, 0) := by
  have hV_cd : ContDiffAt ℂ ∞' (fun p : ℂ × ℂ => virV p.1 p.2) (0, 0) := contDiffAt_virV
  have hF_cd : ContDiffAt ℂ ∞' virEdgeFC (virV 0 0) := by
    rw [virV_zero_zero]
    exact (analyticOnNhd_virEdgeFC 0 (by simp)).contDiffAt
  have hFV_cd : ContDiffAt ℂ ∞' (fun p : ℂ × ℂ => virEdgeFC (virV p.1 p.2)) (0, 0) :=
    ContDiffAt.comp (g := virEdgeFC) (f := fun p : ℂ × ℂ => virV p.1 p.2) (0, 0) hF_cd hV_cd
  have hXp_cd : ContDiffAt ℂ ∞' (fun p : ℂ × ℂ => virXPrime p.2) (0, 0) :=
    ContDiffAt.comp (g := virXPrime) (f := fun p : ℂ × ℂ => p.2) (0, 0) contDiffAt_virXPrime contDiffAt_snd
  have hQ_ent : ContDiff ℂ ∞' (nullPolyExpC prob) :=
    (nullPolyExpC_entire prob).contDiff
  have hQ_FV : ContDiffAt ℂ ∞' (fun p : ℂ × ℂ => nullPolyExpC prob (virEdgeFC (virV p.1 p.2))) (0, 0) :=
    hQ_ent.contDiffAt.comp (0, 0) hFV_cd
  have hQ_Xp : ContDiffAt ℂ ∞' (fun p : ℂ × ℂ => nullPolyExpC prob (virXPrime p.2)) (0, 0) :=
    hQ_ent.contDiffAt.comp (0, 0) hXp_cd
  have hQ_Xp_ne : nullPolyExpC prob (virXPrime 0) ≠ 0 := by
    rw [virXPrime_zero]
    exact nullPolyExpC_ne_zero prob (by simpa using xiStar_pos)
  have hE_Xp : ContDiffAt ℂ ∞' (fun p : ℂ × ℂ => 1 - Complex.exp (-4 * (π : ℂ) * virXPrime p.2)) (0, 0) :=
    contDiffAt_const.sub (Complex.contDiff_exp.contDiffAt.comp (0, 0) (contDiffAt_const.mul hXp_cd))
  have hE_FV : ContDiffAt ℂ ∞' (fun p : ℂ × ℂ => 1 - Complex.exp (-4 * (π : ℂ) * virEdgeFC (virV p.1 p.2))) (0, 0) :=
    contDiffAt_const.sub (Complex.contDiff_exp.contDiffAt.comp (0, 0) (contDiffAt_const.mul hFV_cd))
  have hE_FV_ne : 1 - Complex.exp (-4 * (π : ℂ) * virEdgeFC (virV 0 0)) ≠ 0 := by
    rw [virV_zero_zero, virEdgeFC_zero]
    have hre : (-4 * (π : ℂ) * (xiStar : ℂ)).re = -4 * π * xiStar := by
      have : (-4 * (π : ℂ) * (xiStar : ℂ)) = ((-4 * π * xiStar : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    intro h0
    have h1 := congrArg norm (sub_eq_zero.mp h0).symm
    rw [Complex.norm_exp, norm_one, hre] at h1
    have hlt : Real.exp (-4 * π * xiStar) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, xiStar_pos])
    linarith
  unfold gwAmpRatio
  exact (hQ_FV.div hQ_Xp hQ_Xp_ne).mul ((hE_Xp.div hE_FV hE_FV_ne).pow 2)

lemma gwAmpRatio_conj (prob : FixedWeightProblem) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      gwAmpRatio prob (starRingEnd ℂ p.1) (starRingEnd ℂ p.2) =
        starRingEnd ℂ (gwAmpRatio prob p.1 p.2) := by
  have hV_im : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), |(virV p.1 p.2).im| < 1 / 2 := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => |(virV p.1 p.2).im|) (0, 0) :=
      continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp contDiffAt_virV.continuousAt)
    have h0 : |(virV 0 0).im| < 1 / 2 := by rw [virV_zero_zero]; norm_num
    exact hc.eventually (isOpen_Iio.mem_nhds h0)
  have hXp_c : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      virXPrime (starRingEnd ℂ p.2) = starRingEnd ℂ (virXPrime p.2) :=
    (continuousAt_snd : ContinuousAt (fun p : ℂ × ℂ => p.2) (0, 0)).eventually virXPrime_conj
  filter_upwards [virV_conj, hV_im, hXp_c] with p hv_c hv_im hxp_c
  unfold gwAmpRatio
  rw [hv_c, virEdgeFC_conj hv_im, hxp_c, nullPolyExpC_conj, nullPolyExpC_conj]
  simp only [map_mul, map_div₀, map_pow, map_sub, map_one, ← Complex.exp_conj, map_neg,
    Complex.conj_ofReal, map_ofNat]

lemma gwAmpRatio_saddle_one (prob : FixedWeightProblem) :
    ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), a < 0 →
      gwAmpRatio prob (√(-a) : ℂ) (a : ℂ) = 1 ∧ gwAmpRatio prob (-(√(-a) : ℂ)) (a : ℂ) = 1 := by
  have hXp_re : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), 0 < (virXPrime (a : ℂ)).re := by
    have hc : ContinuousAt (fun a : ℝ => (virXPrime (a : ℂ)).re) 0 :=
      Complex.continuous_re.continuousAt.comp
        (contDiffAt_virXPrime.continuousAt.comp_of_eq
          (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))) Complex.ofReal_zero)
    have h0 : 0 < (virXPrime ((0 : ℝ) : ℂ)).re := by
      rw [Complex.ofReal_zero, virXPrime_zero, Complex.ofReal_re]; exact xiStar_pos
    exact hc.eventually (isOpen_Ioi.mem_nhds h0)
  filter_upwards [virV_saddle_real, hXp_re] with a hsad hre ha0
  obtain ⟨_, hV_val, hedge_val, _⟩ := hsad ha0
  have hFV_eq : virEdgeFC (virV (√(-a) : ℂ) (a : ℂ)) = virXPrime (a : ℂ) := by
    rw [hV_val, hedge_val]
  have hQ_ne : nullPolyExpC prob (virXPrime (a : ℂ)) ≠ 0 := nullPolyExpC_ne_zero prob hre
  have hE_ne : 1 - Complex.exp (-4 * (π : ℂ) * virXPrime (a : ℂ)) ≠ 0 := by
    intro h0
    have h1 := congrArg norm (sub_eq_zero.mp h0).symm
    rw [Complex.norm_exp, norm_one] at h1
    have hre' : (-4 * (π : ℂ) * virXPrime (a : ℂ)).re = -4 * π * (virXPrime (a : ℂ)).re := by
      have : (-4 * (π : ℂ) : ℂ) = ((-4 * π : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [hre'] at h1
    have hlt : Real.exp (-4 * π * (virXPrime (a : ℂ)).re) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hre])
    linarith
  have hpos : gwAmpRatio prob (√(-a) : ℂ) (a : ℂ) = 1 := by
    unfold gwAmpRatio
    rw [hFV_eq, div_self hQ_ne, div_self hE_ne, one_pow, mul_one]
  refine ⟨hpos, ?_⟩
  rw [gwAmpRatio_neg, hpos]

lemma gwPsi_conj_zero (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∀ᶠ a : ℂ in 𝓝 0, gwPsi prob hw 0 (starRingEnd ℂ a) = starRingEnd ℂ (gwPsi prob hw 0 a) := by
  let K : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip
  let cp := gwChartParams prob.w hw (jetAmplitude_nullAmp prob)
  have hspec := (cp.hψ_spec 0 le_rfl (by norm_num)).2.1
  have hρψ_pos : 0 < cp.ρ_ψ := lt_trans cp.hrψ_pos cp.hrψ_lt
  have hball : {a : ℂ | (((K⁻¹ : ℝ) : ℂ) * a) ∈ ball (0 : ℂ) cp.ρ_ψ} ∈ 𝓝 (0 : ℂ) := by
    have hc : ContinuousAt (fun a : ℂ => ((K⁻¹ : ℝ) : ℂ) * a) 0 := by fun_prop
    have hct : Tendsto (fun a : ℂ => ((K⁻¹ : ℝ) : ℂ) * a) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa [mul_zero] using hc.tendsto
    exact hct.eventually (Metric.ball_mem_nhds (0 : ℂ) hρψ_pos)
  filter_upwards [hball] with a ha
  unfold gwPsi
  change ((K : ℝ) : ℂ) * gwPsiEps prob.w hw (jetAmplitude_nullAmp prob) (0 ^ (-2 : ℝ))
      (((K⁻¹ : ℝ) : ℂ) * starRingEnd ℂ a) =
    starRingEnd ℂ (((K : ℝ) : ℂ) * gwPsiEps prob.w hw (jetAmplitude_nullAmp prob) (0 ^ (-2 : ℝ))
      (((K⁻¹ : ℝ) : ℂ) * a))
  have h0_exp : (0 : ℝ) ^ (-2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  rw [h0_exp, show ((K⁻¹ : ℝ) : ℂ) * starRingEnd ℂ a = starRingEnd ℂ (((K⁻¹ : ℝ) : ℂ) * a) by
    simp only [map_mul, Complex.conj_ofReal] ]
  rw [hspec _ ha, map_mul, Complex.conj_ofReal]

lemma gwPhaseFactor_saddle_one (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), a < 0 →
      gwPhaseFactor prob hw (√(-a) : ℂ) (a : ℂ) = 1 ∧
      gwPhaseFactor prob hw (-(√(-a) : ℂ)) (a : ℂ) = 1 := by
  let cp := gwChartParams prob.w hw (jetAmplitude_nullAmp prob)
  have hta : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  have hV_real_to_0 : Tendsto (fun a : ℝ => √(max (virBetaOfA (a : ℂ)).re 0)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcr : ContinuousAt (fun a : ℝ => (virBetaOfA (a : ℂ)).re) (0 : ℝ) :=
      Complex.continuous_re.continuousAt.comp
        (contDiffAt_virBetaOfA.continuousAt.comp_of_eq
          (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))) Complex.ofReal_zero)
    have hcm : ContinuousAt (fun a : ℝ => √(max (virBetaOfA (a : ℂ)).re 0)) (0 : ℝ) :=
      Real.continuous_sqrt.continuousAt.comp (hcr.max continuousAt_const)
    simpa [virBetaOfA_zero] using hcm.tendsto
  have htau_lt : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), -a / ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) < cp.r_ψ := by
    have h0 : -(0 : ℝ) / ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) < cp.r_ψ := by simpa using cp.hrψ_pos
    have hc : ContinuousAt (fun a : ℝ => -a / ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip)) 0 := by fun_prop
    exact hc.eventually (isOpen_Iio.mem_nhds h0)
  filter_upwards [virV_saddle_real, virMGeo_saddle_one, gwAmpRatio_saddle_one prob,
    hV_real_to_0.eventually (gwThetaOutC_ofReal_nonneg prob hw),
    htau_lt, hta.eventually (gwPsi_conj_zero prob hw)] with
    a hsad hmgeo hamp hth hτ_lt hψ_c ha0
  obtain ⟨hβ_pos, hV_val, hedge_val, htau_val⟩ := hsad ha0
  obtain ⟨hm_pos, hm_neg⟩ := hmgeo ha0
  obtain ⟨ha_pos, ha_neg⟩ := hamp ha0
  have hβ_max : max (virBetaOfA (a : ℂ)).re 0 = (virBetaOfA (a : ℂ)).re := max_eq_left hβ_pos.le
  set v0 : ℝ := √(virBetaOfA (a : ℂ)).re
  have hv0_pos : 0 < v0 := Real.sqrt_pos.mpr hβ_pos
  have hth_v0 : gwThetaOutC prob hw (v0 : ℂ) =
      (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY (edgeF v0) : ℂ))) : ℂ) := by
    have hth' := hth (Real.sqrt_nonneg _)
    simp only [hβ_max] at hth'
    exact hth'
  set x' : ℝ := (virXPrime (a : ℂ)).re
  have hx'_eq : x' = edgeF v0 := by
    dsimp [x']; rw [← hedge_val, virEdgeFC_ofReal, Complex.ofReal_re]
  have hx'_gt : xiStar < x' := by
    rw [hx'_eq, ← edgeF_zero]; exact edgeF_strictMonoOn le_rfl hv0_pos.le hv0_pos
  have hτ_eq : tauPhase x' = -a / ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) := htau_val
  have hτ_lt' : tauPhase x' < cp.r_ψ := by rwa [hτ_eq]
  obtain ⟨_, hyl, hψ_ph⟩ := cp.hψ_phase 0 le_rfl (by norm_num) x' hx'_gt hτ_lt'
  have hy_val_eq : lowerYVal x' = lowerY (edgeF v0) := by rw [hx'_eq]; rfl
  rw [hy_val_eq] at hyl hψ_ph
  have hψ_0_im : (gwPsi prob hw 0 (a : ℂ)).im = 0 := by
    have hc := hψ_c; rw [Complex.conj_ofReal] at hc; exact Complex.conj_eq_iff_im.mp hc.symm
  have hψ_0_eq : gwPsi prob hw 0 (a : ℂ) = (((gwPsi prob hw 0 (a : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl hψ_0_im
  have hs0_psi_re : √(-a) * (gwPsi prob hw 0 (a : ℂ)).re =
      2 * betaTip ^ (3 / 2 : ℝ) * √(tauPhase x') *
        (gwPsiEps prob.w hw (jetAmplitude_nullAmp prob) 0 ((-(tauPhase x') : ℝ) : ℂ)).re := by
    have ha_eq : -a = ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) * tauPhase x' := by
      rw [hτ_eq]; field_simp [betaTip_pos.ne']
    have hs0_eq : √(-a) = (2 : ℝ) ^ (1 / 3 : ℝ) * √betaTip * √(tauPhase x') := by
      rw [ha_eq, Real.sqrt_mul (mul_nonneg (Real.rpow_nonneg zero_le_two _) betaTip_pos.le),
        Real.sqrt_mul (Real.rpow_nonneg zero_le_two _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul zero_le_two]
      norm_num
    have hpsi_re : (gwPsi prob hw 0 (a : ℂ)).re =
        ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) *
          (gwPsiEps prob.w hw (jetAmplitude_nullAmp prob) 0 ((-(tauPhase x') : ℝ) : ℂ)).re := by
      unfold gwPsi
      rw [Real.zero_rpow (by norm_num)]
      have harg : ((((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip)⁻¹ : ℝ) : ℂ) * (a : ℂ) =
          ((-(tauPhase x') : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hτ_eq]; congr 1; field_simp [betaTip_pos.ne']
      rw [harg, Complex.re_ofReal_mul]
    rw [hs0_eq, hpsi_re]
    have h2pow : (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) = 2 := by
      rw [← Real.rpow_add zero_lt_two]; norm_num
    have hbt : √betaTip * betaTip = betaTip ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; conv_lhs => rhs; rw [← Real.rpow_one betaTip]
      rw [← Real.rpow_add betaTip_pos]; norm_num
    calc ((2 : ℝ) ^ (1 / 3 : ℝ) * √betaTip * √(tauPhase x')) *
          (((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip) *
            (gwPsiEps prob.w hw (jetAmplitude_nullAmp prob) 0 ((-(tauPhase x') : ℝ) : ℂ)).re)
        = ((2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ)) * (√betaTip * betaTip) *
            √(tauPhase x') *
            (gwPsiEps prob.w hw (jetAmplitude_nullAmp prob) 0 ((-(tauPhase x') : ℝ) : ℂ)).re := by ring
      _ = _ := by rw [h2pow, hbt]
  have harg_1 : Complex.arg ((1 + ((0 : ℝ) : ℂ)) * (1 + (Complex.I * (lowerY (edgeF v0) : ℂ)) ^ 2) /
      (1 + (Complex.I * (lowerY (edgeF v0) : ℂ)) ^ 2 +
        ((0 : ℝ) : ℂ) * (1 + Complex.I * (lowerY (edgeF v0) : ℂ)))) = 0 := by
    have hden_ne : (1 + (Complex.I * (lowerY (edgeF v0) : ℂ)) ^ 2) ≠ 0 := by
      have hy2 : lowerY (edgeF v0) ^ 2 < 1 := by nlinarith [hyl.1, hyl.2]
      have he : 1 + (Complex.I * (lowerY (edgeF v0) : ℂ)) ^ 2 = ((1 - lowerY (edgeF v0) ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq]; push_cast; ring
      rw [he]; exact Complex.ofReal_ne_zero.mpr (by linarith)
    have he1 : (1 + ((0 : ℝ) : ℂ)) * (1 + (Complex.I * (lowerY (edgeF v0) : ℂ)) ^ 2) /
        (1 + (Complex.I * (lowerY (edgeF v0) : ℂ)) ^ 2 +
          ((0 : ℝ) : ℂ) * (1 + Complex.I * (lowerY (edgeF v0) : ℂ))) = 1 := by
      rw [Complex.ofReal_zero, add_zero, zero_mul, add_zero, one_mul, div_self hden_ne]
    rw [he1, Complex.arg_one]
  rw [harg_1, mul_zero, add_zero] at hψ_ph
  have hzero_phase : gwThetaOutC prob hw (virV (√(-a) : ℂ) (a : ℂ)) -
      (√(-a) : ℂ) * gwPsi prob hw 0 (a : ℂ) = 0 := by
    rw [hV_val, hth_v0, hψ_0_eq, ← Complex.ofReal_mul, hs0_psi_re, hψ_ph, sub_self]
  have hzero_neg : gwThetaOutC prob hw (virV (-(√(-a) : ℂ)) (a : ℂ)) -
      (-(√(-a) : ℂ)) * gwPsi prob hw 0 (a : ℂ) = 0 := by
    rw [virV_neg, gwThetaOutC_neg]
    calc -gwThetaOutC prob hw (virV (√(-a) : ℂ) (a : ℂ)) - -(√(-a) : ℂ) * gwPsi prob hw 0 (a : ℂ)
        = -(gwThetaOutC prob hw (virV (√(-a) : ℂ) (a : ℂ)) - (√(-a) : ℂ) * gwPsi prob hw 0 (a : ℂ)) := by ring
      _ = 0 := by rw [hzero_phase, neg_zero]
  constructor
  · unfold gwPhaseFactor; rw [hm_pos, ha_pos, hzero_phase, mul_zero, Complex.exp_zero]; ring
  · unfold gwPhaseFactor; rw [hm_neg, ha_neg, hzero_neg, mul_zero, Complex.exp_zero]; ring

/-! ### 2. Polydisc package `GwPolydiscPack` and `gwHalfCubic : HalfCubicData` -/

/-- Packaged polydisc bounds for `gwPhaseFactor` and `gwPsi`, nested inside `virPoly`. -/
structure GwPolydiscPack (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) where
  r_s : ℝ
  r_a : ℝ
  M_G0 : ℝ
  M_ψ' : ℝ
  hrs : 0 < r_s
  hra : 0 < r_a
  hrs_le_vir : r_s ≤ virPoly.r_s
  hra_le_vir : r_a ≤ virPoly.r_a
  hMG0 : 0 ≤ M_G0
  hMψ' : 0 ≤ M_ψ'
  h_ra_psi : r_a ≤ min ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip * (gwChartParams prob.w hw (jetAmplitude_nullAmp prob)).ρ_ψ / 2)
    ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip * (gwChartParams prob.w hw (jetAmplitude_nullAmp prob)).r_ψ / 2)
  hG_s : ∀ a ∈ ball (0 : ℂ) r_a, DifferentiableOn ℂ (fun ζ => gwPhaseFactor prob hw ζ a) (ball 0 r_s)
  hG_a : ∀ ζ ∈ ball (0 : ℂ) r_s, DifferentiableOn ℂ (gwPhaseFactor prob hw ζ) (ball 0 r_a)
  hG_bd : ∀ ζ ∈ ball (0 : ℂ) r_s, ∀ a ∈ ball (0 : ℂ) r_a, ‖gwPhaseFactor prob hw ζ a‖ ≤ M_G0
  hPsi_a : ∀ n, 1 ≤ n → DifferentiableOn ℂ (gwPsi prob hw n) (ball 0 r_a)
  hPsi_bd : ∀ n a, 1 ≤ n → a ∈ ball (0 : ℂ) r_a → ‖gwPsi prob hw n a‖ ≤ M_ψ'
  hPsi_real : ∀ n (a : ℝ), 1 ≤ n → |a| < r_a → (gwPsi prob hw n (a : ℂ)).im = 0
  hsym : ∀ n (x a : ℝ), 1 ≤ n → |x| < r_s → |a| < r_a →
    gwPhaseFactor prob hw (-(x : ℂ)) (a : ℂ) * virEb n (-(x : ℂ)) (a : ℂ) =
      starRingEnd ℂ (gwPhaseFactor prob hw (x : ℂ) (a : ℂ) * virEb n (x : ℂ) (a : ℂ))
  hsaddle : ∀ (a : ℝ), -r_a < a → a < 0 →
    gwPhaseFactor prob hw (√(-a) : ℂ) (a : ℂ) = 1 ∧
    gwPhaseFactor prob hw (-(√(-a) : ℂ)) (a : ℂ) = 1

lemma exists_gwPolydisc (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    Nonempty (GwPolydiscPack prob hw) := by
  let cp := gwChartParams prob.w hw (jetAmplitude_nullAmp prob)
  let K : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip
  have hK_pos : 0 < K := virPsi_scale_pos
  have hρψ_pos : 0 < cp.ρ_ψ := lt_trans cp.hrψ_pos cp.hrψ_lt
  -- Continuity/analyticity neighbourhoods at `(0, 0)`
  have hV_cd : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      ContDiffAt ℂ 1 (fun q : ℂ × ℂ => virV q.1 q.2) p :=
    (contDiffAt_virV.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).eventually (by simp)
  have hMG_cd : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      ContDiffAt ℂ 1 (fun q : ℂ × ℂ => virMGeo q.1 q.2) p :=
    (contDiffAt_virMGeo.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).eventually (by simp)
  have hAR_cd : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      ContDiffAt ℂ 1 (fun q : ℂ × ℂ => gwAmpRatio prob q.1 q.2) p :=
    ((contDiffAt_gwAmpRatio prob).of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).eventually (by simp)
  have hV_tend : Tendsto (fun p : ℂ × ℂ => virV p.1 p.2) (𝓝 ((0 : ℂ), (0 : ℂ))) (𝓝 (0 : ℂ)) := by
    simpa [virV_zero_zero] using contDiffAt_virV.continuousAt.tendsto
  have hT_an := hV_tend.eventually (gwThetaOutC_analyticAt prob hw).eventually_analyticAt
  have hT_conj := hV_tend.eventually (gwThetaOutC_conj prob hw)
  have hT_bd : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), ‖gwThetaOutC prob hw (virV p.1 p.2)‖ ≤ 1 := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => ‖gwThetaOutC prob hw (virV p.1 p.2)‖) (0, 0) :=
      continuous_norm.continuousAt.comp
        ((gwThetaOutC_analyticAt prob hw).continuousAt.comp_of_eq contDiffAt_virV.continuousAt virV_zero_zero)
    have h0 : ‖gwThetaOutC prob hw (virV 0 0)‖ < 1 := by
      rw [virV_zero_zero]; unfold gwThetaOutC; rw [yVirC_zero, zero_mul, norm_zero]; norm_num
    exact (hc.eventually (isOpen_Iio.mem_nhds h0)).mono fun _ h => h.le
  have hMG_bd : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), ‖virMGeo p.1 p.2‖ ≤ 2 := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => ‖virMGeo p.1 p.2‖) (0, 0) :=
      continuous_norm.continuousAt.comp contDiffAt_virMGeo.continuousAt
    have h0 : ‖virMGeo 0 0‖ < 2 := by rw [virMGeo_zero_zero, norm_one]; norm_num
    exact (hc.eventually (isOpen_Iio.mem_nhds h0)).mono fun _ h => h.le
  have hAR_bd : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), ‖gwAmpRatio prob p.1 p.2‖ ≤ 2 := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => ‖gwAmpRatio prob p.1 p.2‖) (0, 0) :=
      continuous_norm.continuousAt.comp (contDiffAt_gwAmpRatio prob).continuousAt
    have hAR0 : gwAmpRatio prob 0 0 = 1 := by
      unfold gwAmpRatio
      rw [virV_zero_zero, virEdgeFC_zero, virXPrime_zero]
      have hQne : nullPolyExpC prob (xiStar : ℂ) ≠ 0 :=
        nullPolyExpC_ne_zero prob (by simpa using xiStar_pos)
      have hEne : 1 - Complex.exp (-4 * (π : ℂ) * (xiStar : ℂ)) ≠ 0 := by
        intro h0
        have h1 := congrArg norm (sub_eq_zero.mp h0).symm
        rw [Complex.norm_exp, norm_one] at h1
        have hre : (-4 * (π : ℂ) * (xiStar : ℂ)).re = -4 * π * xiStar := by
          have : (-4 * (π : ℂ) * (xiStar : ℂ)) = ((-4 * π * xiStar : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.ofReal_re]
        rw [hre] at h1
        linarith [Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, xiStar_pos] : -4 * π * xiStar < 0)]
      rw [div_self hQne, div_self hEne, one_pow, mul_one]
    have h0 : ‖gwAmpRatio prob 0 0‖ < 2 := by rw [hAR0, norm_one]; norm_num
    exact (hc.eventually (isOpen_Iio.mem_nhds h0)).mono fun _ h => h.le
  have hV_im : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), |(virV p.1 p.2).im| < 1 / 2 := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => |(virV p.1 p.2).im|) (0, 0) :=
      continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp contDiffAt_virV.continuousAt)
    have h0 : |(virV 0 0).im| < 1 / 2 := by rw [virV_zero_zero]; norm_num
    exact hc.eventually (isOpen_Iio.mem_nhds h0)
  have hcomb := hV_cd.and (hMG_cd.and (hAR_cd.and (hT_an.and (hT_conj.and (hT_bd.and (hMG_bd.and
    (hAR_bd.and (hV_im.and (virV_conj.and (virMGeo_conj.and (gwAmpRatio_conj prob)))))))))))
  rw [nhds_prod_eq] at hcomb
  obtain ⟨s1, hs1, s2, hs2, hprod⟩ := Filter.eventually_prod_iff.mp hcomb
  obtain ⟨r1, hr1, hball1⟩ := Metric.mem_nhds_iff.mp hs1
  obtain ⟨r2, hr2, hball2⟩ := Metric.mem_nhds_iff.mp hs2
  obtain ⟨r3, hr3, hsad3⟩ := Metric.eventually_nhds_iff_ball.mp (gwPhaseFactor_saddle_one prob hw)
  set r_s : ℝ := min (min r1 1) virPoly.r_s
  set r_a : ℝ := min (min r2 r3) (min virPoly.r_a (min (K * cp.ρ_ψ / 2) (K * cp.r_ψ / 2)))
  have hrs_pos : 0 < r_s := lt_min (lt_min hr1 zero_lt_one) virPoly.hrs
  have hra_pos : 0 < r_a :=
    lt_min (lt_min hr2 hr3) (lt_min virPoly.hra (lt_min (by positivity) (by have := cp.hrψ_pos; positivity)))
  have hrs_le_vir : r_s ≤ virPoly.r_s := min_le_right _ _
  have hra_le_vir : r_a ≤ virPoly.r_a := (min_le_right _ _).trans (min_le_left _ _)
  have hra_le_psi : r_a ≤ min (K * cp.ρ_ψ / 2) (K * cp.r_ψ / 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hrs_le_1 : r_s ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hmem_pair : ∀ {ζ a : ℂ}, ζ ∈ ball 0 r_s → a ∈ ball 0 r_a → s1 ζ ∧ s2 a := fun {ζ a} hζ ha =>
    ⟨hball1 (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hζ),
     hball2 (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) ha)⟩
  have ha_in_psi : ∀ {a : ℂ}, a ∈ ball 0 r_a →
      (((K⁻¹ : ℝ) : ℂ) * a) ∈ ball (0 : ℂ) cp.ρ_ψ ∧ (((K⁻¹ : ℝ) : ℂ) * a) ∈ closedBall (0 : ℂ) cp.r_ψ := by
    intro a ha
    have han : ‖a‖ < r_a := mem_ball_zero_iff.mp ha
    have h1 : ‖a‖ < K * cp.ρ_ψ / 2 := han.trans_le (hra_le_psi.trans (min_le_left _ _))
    have h2 : ‖a‖ < K * cp.r_ψ / 2 := han.trans_le (hra_le_psi.trans (min_le_right _ _))
    have hn : ‖((K⁻¹ : ℝ) : ℂ) * a‖ = K⁻¹ * ‖a‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK_pos)]
    constructor
    · rw [mem_ball_zero_iff, hn]
      calc K⁻¹ * ‖a‖ < K⁻¹ * (K * cp.ρ_ψ / 2) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hK_pos)
        _ = cp.ρ_ψ / 2 := by field_simp [hK_pos.ne']
        _ < cp.ρ_ψ := half_lt_self hρψ_pos
    · rw [mem_closedBall_zero_iff, hn]
      calc K⁻¹ * ‖a‖ ≤ K⁻¹ * (K * cp.r_ψ / 2) := mul_le_mul_of_nonneg_left h2.le (inv_pos.mpr hK_pos).le
        _ = cp.r_ψ / 2 := by field_simp [hK_pos.ne']
        _ ≤ cp.r_ψ := half_le_self cp.hrψ_pos.le
  let M_ψ' : ℝ := K * cp.M_ψ
  have hMψ'_nn : 0 ≤ M_ψ' := mul_nonneg hK_pos.le cp.hMψ_nn
  let M_G0 : ℝ := 4 * Real.exp (1 + M_ψ')
  have hMG0_nn : 0 ≤ M_G0 := by positivity
  have hPsi0_diff : DifferentiableOn ℂ (gwPsi prob hw 0) (ball 0 r_a) := fun a ha => by
    have hspec := (cp.hψ_spec 0 le_rfl (by norm_num)).1
    have hd := hspec.differentiableAt (isOpen_ball.mem_nhds (ha_in_psi ha).1)
    unfold gwPsi; rw [Real.zero_rpow (by norm_num)]
    exact ((hd.comp a (differentiableAt_id.const_mul _)).const_mul _).differentiableWithinAt
  have hPsi0_bd : ∀ a ∈ ball (0 : ℂ) r_a, ‖gwPsi prob hw 0 a‖ ≤ M_ψ' := fun a ha => by
    have hspec := ((cp.hψ_spec 0 le_rfl (by norm_num)).2.2.1 _ (ha_in_psi ha).2).1
    unfold gwPsi; rw [Real.zero_rpow (by norm_num), norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK_pos]
    exact mul_le_mul_of_nonneg_left hspec hK_pos.le
  have hPsi_diff : ∀ n, 1 ≤ n → DifferentiableOn ℂ (gwPsi prob hw n) (ball 0 r_a) := fun n hn => by
    by_cases hn2 : 2 ≤ n
    · have hspec := (cp.hψ_spec _ (by positivity) (gwInv_sq_le_quarter hn2)).1
      intro a ha
      have hd := hspec.differentiableAt (isOpen_ball.mem_nhds (ha_in_psi ha).1)
      exact ((hd.comp a (differentiableAt_id.const_mul _)).const_mul _).differentiableWithinAt
    · have hε_gt := gwNot_inv_sq_le_quarter hn hn2
      have hzero : gwPsi prob hw n = fun _ => 0 := by
        ext a; unfold gwPsi gwPsiEps; simp only [hε_gt, ↓reduceIte, mul_zero]
      rw [hzero]; exact differentiableOn_const 0
  have hPsi_bd : ∀ n a, 1 ≤ n → a ∈ ball (0 : ℂ) r_a → ‖gwPsi prob hw n a‖ ≤ M_ψ' := fun n a hn ha => by
    by_cases hn2 : 2 ≤ n
    · have hspec := ((cp.hψ_spec _ (by positivity) (gwInv_sq_le_quarter hn2)).2.2.1 _ (ha_in_psi ha).2).1
      unfold gwPsi; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK_pos]
      exact mul_le_mul_of_nonneg_left hspec hK_pos.le
    · have hε_gt := gwNot_inv_sq_le_quarter hn hn2
      have hzero : gwPsi prob hw n a = 0 := by unfold gwPsi gwPsiEps; simp only [hε_gt, ↓reduceIte, mul_zero]
      rw [hzero, norm_zero]; exact hMψ'_nn
  have hPsi_real : ∀ n (a : ℝ), 1 ≤ n → |a| < r_a → (gwPsi prob hw n (a : ℂ)).im = 0 := fun n a hn ha => by
    have haC : (a : ℂ) ∈ ball (0 : ℂ) r_a := by simpa [mem_ball_zero_iff] using ha
    by_cases hn2 : 2 ≤ n
    · have hspec := (cp.hψ_spec _ (by positivity) (gwInv_sq_le_quarter hn2)).2.1 _ (ha_in_psi haC).1
      rw [← Complex.conj_eq_iff_im]; unfold gwPsi
      have harg_c : starRingEnd ℂ (((K⁻¹ : ℝ) : ℂ) * (a : ℂ)) = ((K⁻¹ : ℝ) : ℂ) * (a : ℂ) := by
        simp [Complex.conj_ofReal]
      rw [harg_c] at hspec
      rw [map_mul, Complex.conj_ofReal, ← hspec]
    · have hε_gt := gwNot_inv_sq_le_quarter hn hn2
      unfold gwPsi gwPsiEps; simp only [hε_gt, ↓reduceIte, mul_zero, Complex.zero_im]
  have hPsi0_real : ∀ (a : ℝ), |a| < r_a → (gwPsi prob hw 0 (a : ℂ)).im = 0 := fun a ha => by
    have haC : (a : ℂ) ∈ ball (0 : ℂ) r_a := by simpa [mem_ball_zero_iff] using ha
    have hspec := (cp.hψ_spec 0 le_rfl (by norm_num)).2.1 _ (ha_in_psi haC).1
    rw [← Complex.conj_eq_iff_im]; unfold gwPsi; rw [Real.zero_rpow (by norm_num)]
    have harg_c : starRingEnd ℂ (((K⁻¹ : ℝ) : ℂ) * (a : ℂ)) = ((K⁻¹ : ℝ) : ℂ) * (a : ℂ) := by
      simp [Complex.conj_ofReal]
    rw [harg_c] at hspec
    rw [map_mul, Complex.conj_ofReal, ← hspec]
  refine ⟨⟨r_s, r_a, M_G0, M_ψ', hrs_pos, hra_pos, hrs_le_vir, hra_le_vir, hMG0_nn, hMψ'_nn,
    hra_le_psi, ?_, ?_, ?_, hPsi_diff, hPsi_bd, hPsi_real, ?_, ?_⟩⟩
  · -- DifferentiableOn in `ζ`
    intro a ha ζ hζ
    have hp := hprod (hmem_pair hζ ha).1 (hmem_pair hζ ha).2
    have hV_d : DifferentiableAt ℂ (fun w => virV w a) ζ :=
      (hp.1.differentiableAt (by simp)).comp (g := fun q : ℂ × ℂ => virV q.1 q.2)
        (f := fun w : ℂ => (w, a)) ζ (differentiableAt_id.prodMk (differentiableAt_const a))
    have hMG_d : DifferentiableAt ℂ (fun w => virMGeo w a) ζ :=
      (hp.2.1.differentiableAt (by simp)).comp (g := fun q : ℂ × ℂ => virMGeo q.1 q.2)
        (f := fun w : ℂ => (w, a)) ζ (differentiableAt_id.prodMk (differentiableAt_const a))
    have hAR_d : DifferentiableAt ℂ (fun w => gwAmpRatio prob w a) ζ :=
      (hp.2.2.1.differentiableAt (by simp)).comp (g := fun q : ℂ × ℂ => gwAmpRatio prob q.1 q.2)
        (f := fun w : ℂ => (w, a)) ζ (differentiableAt_id.prodMk (differentiableAt_const a))
    have hTh_d : DifferentiableAt ℂ (fun w => gwThetaOutC prob hw (virV w a)) ζ :=
      hp.2.2.2.1.differentiableAt.comp (g := gwThetaOutC prob hw) ζ hV_d
    have hArg_d : DifferentiableAt ℂ (fun w => Complex.I * (gwThetaOutC prob hw (virV w a) - w * gwPsi prob hw 0 a)) ζ :=
      (hTh_d.sub (differentiableAt_id.mul_const (gwPsi prob hw 0 a))).const_mul Complex.I
    exact ((hMG_d.mul hAR_d).mul (Complex.differentiableAt_exp.comp ζ hArg_d)).differentiableWithinAt
  · -- DifferentiableOn in `a`
    intro ζ hζ a ha
    have hp := hprod (hmem_pair hζ ha).1 (hmem_pair hζ ha).2
    have hV_d : DifferentiableAt ℂ (fun w => virV ζ w) a :=
      (hp.1.differentiableAt (by simp)).comp (g := fun q : ℂ × ℂ => virV q.1 q.2)
        (f := fun w : ℂ => (ζ, w)) a ((differentiableAt_const ζ).prodMk differentiableAt_id)
    have hMG_d : DifferentiableAt ℂ (fun w => virMGeo ζ w) a :=
      (hp.2.1.differentiableAt (by simp)).comp (g := fun q : ℂ × ℂ => virMGeo q.1 q.2)
        (f := fun w : ℂ => (ζ, w)) a ((differentiableAt_const ζ).prodMk differentiableAt_id)
    have hAR_d : DifferentiableAt ℂ (fun w => gwAmpRatio prob ζ w) a :=
      (hp.2.2.1.differentiableAt (by simp)).comp (g := fun q : ℂ × ℂ => gwAmpRatio prob q.1 q.2)
        (f := fun w : ℂ => (ζ, w)) a ((differentiableAt_const ζ).prodMk differentiableAt_id)
    have hTh_d : DifferentiableAt ℂ (fun w => gwThetaOutC prob hw (virV ζ w)) a :=
      hp.2.2.2.1.differentiableAt.comp a hV_d
    have hPsi_d : DifferentiableAt ℂ (gwPsi prob hw 0) a :=
      (hPsi0_diff a ha).differentiableAt (isOpen_ball.mem_nhds ha)
    have hArg_d : DifferentiableAt ℂ (fun w => Complex.I * (gwThetaOutC prob hw (virV ζ w) - ζ * gwPsi prob hw 0 w)) a :=
      (hTh_d.sub (hPsi_d.const_mul ζ)).const_mul Complex.I
    exact ((hMG_d.mul hAR_d).mul (Complex.differentiableAt_exp.comp a hArg_d)).differentiableWithinAt
  · -- Uniform bound `M_G0`
    intro ζ hζ a ha
    have hp := hprod (hmem_pair hζ ha).1 (hmem_pair hζ ha).2
    have hζ_le : ‖ζ‖ ≤ 1 := (mem_ball_zero_iff.mp hζ).le.trans hrs_le_1
    have hre_bd : (Complex.I * (gwThetaOutC prob hw (virV ζ a) - ζ * gwPsi prob hw 0 a)).re ≤ 1 + M_ψ' := by
      calc (Complex.I * (gwThetaOutC prob hw (virV ζ a) - ζ * gwPsi prob hw 0 a)).re
          ≤ ‖Complex.I * (gwThetaOutC prob hw (virV ζ a) - ζ * gwPsi prob hw 0 a)‖ := Complex.re_le_norm _
        _ = ‖gwThetaOutC prob hw (virV ζ a) - ζ * gwPsi prob hw 0 a‖ := by rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ ‖gwThetaOutC prob hw (virV ζ a)‖ + ‖ζ‖ * ‖gwPsi prob hw 0 a‖ := by
            simpa [norm_mul] using norm_sub_le (gwThetaOutC prob hw (virV ζ a)) (ζ * gwPsi prob hw 0 a)
        _ ≤ 1 + 1 * M_ψ' := add_le_add hp.2.2.2.2.2.1
            (mul_le_mul hζ_le (hPsi0_bd a ha) (norm_nonneg _) zero_le_one)
        _ = 1 + M_ψ' := by ring
    unfold gwPhaseFactor
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have h1 : ‖virMGeo ζ a‖ * ‖gwAmpRatio prob ζ a‖ ≤ 4 := by
      calc ‖virMGeo ζ a‖ * ‖gwAmpRatio prob ζ a‖ ≤ 2 * 2 :=
            mul_le_mul hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    exact mul_le_mul h1 (Real.exp_le_exp.mpr hre_bd) (Real.exp_pos _).le (by norm_num)
  · -- Hermitian symmetry `B(-x, a) = conj(B(x, a))`
    intro n x a hn hx ha
    have hxC : (x : ℂ) ∈ ball (0 : ℂ) r_s := by simpa [mem_ball_zero_iff] using hx
    have haC : (a : ℂ) ∈ ball (0 : ℂ) r_a := by simpa [mem_ball_zero_iff] using ha
    have hp := hprod (hmem_pair hxC haC).1 (hmem_pair hxC haC).2
    have hV_im : (virV (x : ℂ) (a : ℂ)).im = 0 := by
      rw [← Complex.conj_eq_iff_im]; simpa [Complex.conj_ofReal] using hp.2.2.2.2.2.2.2.2.2.1.symm
    have hMG_im : (virMGeo (x : ℂ) (a : ℂ)).im = 0 := by
      rw [← Complex.conj_eq_iff_im]; simpa [Complex.conj_ofReal] using hp.2.2.2.2.2.2.2.2.2.2.1.symm
    have hAR_im : (gwAmpRatio prob (x : ℂ) (a : ℂ)).im = 0 := by
      rw [← Complex.conj_eq_iff_im]; simpa [Complex.conj_ofReal] using hp.2.2.2.2.2.2.2.2.2.2.2.symm
    have hTh_im : (gwThetaOutC prob hw (virV (x : ℂ) (a : ℂ))).im = 0 := by
      rw [← Complex.conj_eq_iff_im]
      have hconj := hp.2.2.2.2.1
      rw [Complex.conj_eq_iff_im.mpr hV_im] at hconj
      exact hconj.symm
    have hsym_v := virPoly.hsym x a (hx.trans_le hrs_le_vir) (ha.trans_le hra_le_vir)
    have hMG_neg : virMGeo (-(x : ℂ)) (a : ℂ) = virMGeo (x : ℂ) (a : ℂ) := hsym_v.2.2.2.1
    have hY_im : (yVirC (virV (x : ℂ) (a : ℂ))).im = 0 := hsym_v.2.2.2.2.1
    have hPsi0_im : (gwPsi prob hw 0 (a : ℂ)).im = 0 := hPsi0_real a ha
    have hG_sym : gwPhaseFactor prob hw (-(x : ℂ)) (a : ℂ) =
        starRingEnd ℂ (gwPhaseFactor prob hw (x : ℂ) (a : ℂ)) := by
      unfold gwPhaseFactor
      rw [hMG_neg, gwAmpRatio_neg, virV_neg, gwThetaOutC_neg, map_mul, map_mul, ← Complex.exp_conj]
      rw [Complex.conj_eq_iff_im.mpr hMG_im, Complex.conj_eq_iff_im.mpr hAR_im]
      congr 2
      rw [map_mul, Complex.conj_I, map_sub, map_mul, Complex.conj_ofReal,
        Complex.conj_eq_iff_im.mpr hTh_im, Complex.conj_eq_iff_im.mpr hPsi0_im]
      ring
    have hEb_sym : virEb n (-(x : ℂ)) (a : ℂ) = starRingEnd ℂ (virEb n (x : ℂ) (a : ℂ)) := by
      by_cases hn2 : 2 ≤ n
      · unfold virEb; simp only [hn2, ↓reduceIte]
        rw [map_mul, ← Complex.exp_conj, virV_neg, yVirC_neg]
        have hY_c : starRingEnd ℂ (yVirC (virV (x : ℂ) (a : ℂ))) = yVirC (virV (x : ℂ) (a : ℂ)) :=
          Complex.conj_eq_iff_im.mpr hY_im
        have hmt_sym : lowerMt (n ^ (-2 : ℝ)) (Complex.I * -yVirC (virV (x : ℂ) (a : ℂ))) ^ 2 =
            starRingEnd ℂ (lowerMt (n ^ (-2 : ℝ)) (Complex.I * yVirC (virV (x : ℂ) (a : ℂ))) ^ 2) := by
          unfold lowerMt
          rw [map_pow, map_div₀, map_mul, map_add, map_one, Complex.conj_ofReal, map_add, map_one,
            map_pow, map_mul, Complex.conj_I, hY_c, map_add, map_add, map_one, map_pow,
            map_mul, map_mul, Complex.conj_ofReal, map_add, map_one, map_mul, Complex.conj_I, hY_c]
          congr 2 <;> ring
        rw [hmt_sym]
        congr 2
        have hP0_im : (virPsi 0 (a : ℂ)).im = 0 := hsym_v.2.2.2.2.2.1
        have hPn_im : (virPsi n (a : ℂ)).im = 0 := hsym_v.2.2.2.2.2.2 n hn
        rw [map_mul, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_sub,
          Complex.conj_eq_iff_im.mpr hPn_im, Complex.conj_eq_iff_im.mpr hP0_im]
        ring
      · unfold virEb; simp [hn2]
    rw [hG_sym, hEb_sym, map_mul]
  · -- Saddle values
    intro a hlo ha0
    exact hsad3 a (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_neg ha0]
      exact (by linarith : -a < r_a).trans_le ((min_le_left _ _).trans (min_le_right _ _))) ha0

/-- Canonical polydisc package for `(prob, hw)`. -/
def gwPoly (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) : GwPolydiscPack prob hw :=
  Classical.choice (exists_gwPolydisc prob hw)

/-- Full complex CFU amplitude `B_n^{(w,Q)}(s, a) = gwPhaseFactor s a * virEb n s a`. -/
def gwB (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) (n : ℝ) (s a : ℂ) : ℂ :=
  gwPhaseFactor prob hw s a * virEb n s a

/-- Cauchy splitting radius `r₀ = (gwPoly prob hw).r_s / 2`. -/
def gwR0 (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) : ℝ :=
  (gwPoly prob hw).r_s / 2

/-- General-weight `HalfCubicData` instance via `evenCauchy` and `oddCauchy`. -/
def gwHalfCubic (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) : HalfCubicData :=
  let gp := gwPoly prob hw
  let r₀ : ℝ := gp.r_s / 2
  let r_q : ℝ := r₀ ^ 2 / 2
  let r_a' : ℝ := min gp.r_a (r₀ ^ 2 / 4)
  let s₁ : ℝ := r₀ / 2
  let M_B : ℝ := gp.M_G0 * (1 + virPoly.K_b)
  have hr₀ : 0 < r₀ := half_pos gp.hrs
  have hr₀s : r₀ < gp.r_s := half_lt_self gp.hrs
  have hBq : ∀ n, 1 ≤ n → ∀ a ∈ ball (0 : ℂ) r_a',
      DifferentiableOn ℂ (fun ζ => gwB prob hw n ζ a) (ball 0 gp.r_s) := fun n hn a ha =>
    (gp.hG_s a (ball_subset_ball (min_le_left _ _) ha)).mul
      ((virPoly.hEb_s n hn a (ball_subset_ball ((min_le_left _ _).trans gp.hra_le_vir) ha)).mono
        (ball_subset_ball gp.hrs_le_vir))
  have hBa : ∀ n, 1 ≤ n → ∀ ζ ∈ ball (0 : ℂ) gp.r_s,
      DifferentiableOn ℂ (fun a => gwB prob hw n ζ a) (ball 0 r_a') := fun n hn ζ hζ =>
    ((gp.hG_a ζ hζ).mono (ball_subset_ball (min_le_left _ _))).mul
      ((virPoly.hEb_a n hn ζ (ball_subset_ball gp.hrs_le_vir hζ)).mono
        (ball_subset_ball ((min_le_left _ _).trans gp.hra_le_vir)))
  have hB_bd : ∀ n, 1 ≤ n → ∀ ζ ∈ sphere (0 : ℂ) r₀, ∀ a ∈ ball (0 : ℂ) r_a',
      ‖gwB prob hw n ζ a‖ ≤ M_B := fun n hn ζ hζ a ha => by
    have hζs : ζ ∈ ball (0 : ℂ) gp.r_s := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ]; exact hr₀s
    have ha0 : a ∈ ball (0 : ℂ) gp.r_a := ball_subset_ball (min_le_left _ _) ha
    have h1 := gp.hG_bd ζ hζs a ha0
    have h2 : ‖virEb n ζ a‖ ≤ 1 + virPoly.K_b := by
      have hsub := virPoly.hEb_bd n ζ a hn (ball_subset_ball gp.hrs_le_vir hζs)
        (ball_subset_ball gp.hra_le_vir ha0)
      have hn1 : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
      calc ‖virEb n ζ a‖ = ‖(virEb n ζ a - 1) + 1‖ := by ring_nf
        _ ≤ ‖virEb n ζ a - 1‖ + 1 := by simpa only [norm_one] using norm_add_le (virEb n ζ a - 1) 1
        _ ≤ virPoly.K_b * n⁻¹ + 1 := by linarith
        _ ≤ virPoly.K_b * 1 + 1 := by have := virPoly.hKb; gcongr
        _ = 1 + virPoly.K_b := by ring
    unfold gwB; rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) gp.hMG0
  { r_q := r_q
    r_a := r_a'
    s₁ := s₁
    M_E := 2 * M_B
    M_O := (2 / r₀) * M_B
    M_ψ := gp.M_ψ'
    hr_q := by positivity
    hr_a := lt_min gp.hra (by positivity)
    hs₁ := half_pos hr₀
    hs₁_sq := by dsimp [s₁, r_q]; nlinarith
    hM_E := by have := gp.hMG0; have := virPoly.hKb; positivity
    hM_O := by have := gp.hMG0; have := virPoly.hKb; positivity
    hM_ψ := gp.hMψ'
    E := fun n q a => evenCauchy (gwB prob hw n) r₀ q a
    O := fun n q a => oddCauchy (gwB prob hw n) r₀ q a
    ψ := gwPsi prob hw
    hE_q := fun n a hn ha => differentiableOn_evenCauchy_q hr₀ hr₀s (hBq n hn) (hB_bd n hn) ha
    hE_a := fun n q hn hq => differentiableOn_evenCauchy_a hr₀ hr₀s (hBq n hn) (hBa n hn) (hB_bd n hn) hq
    hE_bd := fun n q a hn hq ha => evenCauchy_norm_le' hr₀ hq fun ζ hζ => hB_bd n hn ζ hζ a ha
    hE_real := fun n q a hn hq ha => evenCauchy_real_of_symm hr₀ hr₀s (hBq n hn) (hB_bd n hn)
      (fun x a' hx ha' => gp.hsym n x a' hn hx (lt_of_lt_of_le ha' (min_le_left _ _))) hq ha
    hO_q := fun n a hn ha => differentiableOn_oddCauchy_q hr₀ hr₀s (hBq n hn) (hB_bd n hn) ha
    hO_a := fun n q hn hq => differentiableOn_oddCauchy_a hr₀ hr₀s (hBq n hn) (hBa n hn) (hB_bd n hn) hq
    hO_bd := fun n q a hn hq ha => oddCauchy_norm_le hr₀ hq fun ζ hζ => hB_bd n hn ζ hζ a ha
    hO_real := fun n q a hn hq ha => oddCauchy_real_of_symm hr₀ hr₀s (hBq n hn) (hB_bd n hn)
      (fun x a' hx ha' => gp.hsym n x a' hn hx (lt_of_lt_of_le ha' (min_le_left _ _))) hq ha
    hψ_a := fun n hn => (gp.hPsi_a n hn).mono (ball_subset_ball (min_le_left _ _))
    hψ_bd := fun n a hn ha => gp.hPsi_bd n a hn (ball_subset_ball (min_le_left _ _) ha)
    hψ_real := fun n a hn ha => gp.hPsi_real n a hn (lt_of_lt_of_le ha (min_le_left _ _)) }

lemma gwHalfCubic_B_eq (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
    {n : ℝ} (hn : 1 ≤ n) {a s : ℂ} (ha : a ∈ ball (0 : ℂ) (gwHalfCubic prob hw).r_a)
    (hs : ‖s‖ < gwR0 prob hw) :
    (gwHalfCubic prob hw).B n a s = gwPhaseFactor prob hw s a * virEb n s a := by
  let gp := gwPoly prob hw
  have hr₀ : 0 < gwR0 prob hw := half_pos gp.hrs
  have hr₀s : gwR0 prob hw < gp.r_s := half_lt_self gp.hrs
  have hBq : DifferentiableOn ℂ (fun ζ => gwB prob hw n ζ a) (ball 0 gp.r_s) :=
    (gp.hG_s a (ball_subset_ball (min_le_left _ _) ha)).mul
      ((virPoly.hEb_s n hn a (ball_subset_ball ((min_le_left _ _).trans gp.hra_le_vir) ha)).mono
        (ball_subset_ball gp.hrs_le_vir))
  exact evenCauchy_add_oddCauchy hr₀ hr₀s hBq hs

/-- Exact match between `(gwHalfCubic prob hw).uReal c a` and `gwUhat prob.w hw _ c ut` when
`a = 2^{2/3} c^{-2/3} ut`. -/
lemma gwHalfCubic_uReal_eq_gwUhat (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
    {c ut : ℝ} (hc : 2 ≤ c) :
    let a : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) * ut
    (gwHalfCubic prob hw).uReal c a = gwUhat prob.w hw (jetAmplitude_nullAmp prob) c ut := by
  intro a
  have hc0 : 0 < c := by linarith
  have h2pos : (0 : ℝ) < 2 := zero_lt_two
  have hβ := betaTip_pos
  have h2eq : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add h2pos]; norm_num
  have hceq : c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hc0]; norm_num
  have hceq' : c ^ (2 / 3 : ℝ) * c⁻¹ = c ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_neg_one c, ← Real.rpow_add hc0]; congr 1; norm_num
  have harg : ((((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip)⁻¹ : ℝ) : ℂ) * (a : ℂ) =
      ((virasoroMu c * ut : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    dsimp [a, virasoroMu]
    have h2ne : (2 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h2pos _).ne'
    field_simp [h2ne, hβ.ne']
  unfold HalfCubicData.uReal HalfCubicData.aHat gwUhat fjUhat gwPsiChart virasoroLam
  rw [← Complex.ofReal_inv]
  change (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) *
      ((a : ℂ) + ((c⁻¹ : ℝ) : ℂ) * gwPsi prob hw c (a : ℂ)).re =
    ut + betaTip * c ^ (-(1 / 3 : ℝ)) *
      (gwPsiEps prob.w hw (jetAmplitude_nullAmp prob) (c ^ (-2 : ℝ)) ((virasoroMu c * ut : ℝ) : ℂ)).re
  unfold gwPsi
  rw [harg, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  calc (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) *
        (a + c⁻¹ * ((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip *
          (gwPsiEps prob.w hw (jetAmplitude_nullAmp prob) (c ^ (-2 : ℝ)) ((virasoroMu c * ut : ℝ) : ℂ)).re))
      = ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ)) * (c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) * ut +
        ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ)) * betaTip * (c ^ (2 / 3 : ℝ) * c⁻¹) *
          (gwPsiEps prob.w hw (jetAmplitude_nullAmp prob) (c ^ (-2 : ℝ)) ((virasoroMu c * ut : ℝ) : ℂ)).re := by
          dsimp [a]; ring
    _ = ut + betaTip * c ^ (-(1 / 3 : ℝ)) *
          (gwPsiEps prob.w hw (jetAmplitude_nullAmp prob) (c ^ (-2 : ℝ)) ((virasoroMu c * ut : ℝ) : ℂ)).re := by
          rw [h2eq, hceq, hceq']; ring

/-! ### 3. Saddle bounds `CnStar - 1 = O(n⁻¹)`, `TnStar = O(n⁻¹)` and coarse `fsOpCh` approximation -/

/-- At `n = ∞` (i.e. `gwPhaseFactor`), `evenCauchy (-a, a) = 1` and `oddCauchy (-a, a) = 0`
on the whole disc `ball 0 d.r_a`. -/
lemma gwPhaseFactor_even_odd_saddle (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) (gwHalfCubic prob hw).r_a) :
    evenCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-a) a = 1 ∧
    oddCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-a) a = 0 := by
  let gp := gwPoly prob hw
  let d := gwHalfCubic prob hw
  have hr₀ : 0 < gwR0 prob hw := half_pos gp.hrs
  have hr₀s : gwR0 prob hw < gp.r_s := half_lt_self gp.hrs
  have hra_le : d.r_a ≤ gp.r_a := min_le_left _ _
  have hra_q : d.r_a ≤ gwR0 prob hw ^ 2 / 4 := min_le_right _ _
  have hden_lb : ∀ {ζ z : ℂ}, ζ ∈ sphere (0 : ℂ) (gwR0 prob hw) → z ∈ ball (0 : ℂ) d.r_a →
      gwR0 prob hw ^ 2 / 2 ≤ ‖ζ ^ 2 + z‖ := fun {ζ z} hζ hz => by
    have hζn : ‖ζ‖ = gwR0 prob hw := mem_sphere_zero_iff_norm.mp hζ
    have hsq : ‖ζ ^ 2‖ = gwR0 prob hw ^ 2 := by rw [norm_pow, hζn]
    have hzn : ‖z‖ < gwR0 prob hw ^ 2 / 4 := (mem_ball_zero_iff.mp hz).trans_le hra_q
    have htri := norm_sub_norm_le (ζ ^ 2) (-z)
    rw [sub_neg_eq_add, norm_neg, hsq] at htri
    linarith [sq_pos_of_pos hr₀]
  have hden_ne : ∀ {ζ z : ℂ}, ζ ∈ sphere (0 : ℂ) (gwR0 prob hw) → z ∈ ball (0 : ℂ) d.r_a →
      ζ ^ 2 + z ≠ 0 := fun {ζ z} hζ hz =>
    norm_ne_zero_iff.mp (by linarith [sq_pos_of_pos hr₀, hden_lb hζ hz])
  have hE_diff : DifferentiableOn ℂ (fun z => evenCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-z) z) (ball 0 d.r_a) := by
    have heq : (fun z => evenCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-z) z) =
        fun z => (2 * π * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, gwR0 prob hw),
          (ζ / (ζ ^ 2 + z)) * gwPhaseFactor prob hw ζ z := by
      ext z; unfold evenCauchy; simp only [sub_neg_eq_add, smul_eq_mul]
    rw [heq]
    refine differentiableOn_circleIntegral_param hr₀ (M := (2 / gwR0 prob hw) * gp.M_G0) ?_ ?_ ?_
    · intro z hz
      have hGc : ContinuousOn (fun ζ => gwPhaseFactor prob hw ζ z) (sphere 0 (gwR0 prob hw)) :=
        (gp.hG_s z (ball_subset_ball hra_le hz)).continuousOn.mono
          (sphere_subset_closedBall.trans (closedBall_subset_ball hr₀s))
      have hkc : ContinuousOn (fun ζ : ℂ => ζ / (ζ ^ 2 + z)) (sphere 0 (gwR0 prob hw)) :=
        continuousOn_id.div ((continuousOn_id.pow 2).add continuousOn_const) fun ζ hζ => hden_ne hζ hz
      exact hkc.mul hGc
    · intro ζ hζ
      have hζs : ζ ∈ ball (0 : ℂ) gp.r_s := by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact hr₀s
      have hdiv : DifferentiableOn ℂ (fun z => ζ / (ζ ^ 2 + z)) (ball 0 d.r_a) :=
        (differentiableOn_const ζ).div ((differentiableOn_const (ζ ^ 2)).add differentiableOn_id)
          fun z hz => hden_ne hζ hz
      exact hdiv.mul ((gp.hG_a ζ hζs).mono (ball_subset_ball hra_le))
    · intro ζ hζ z hz
      have hζn : ‖ζ‖ = gwR0 prob hw := mem_sphere_zero_iff_norm.mp hζ
      have hζs : ζ ∈ ball (0 : ℂ) gp.r_s := by rw [mem_ball_zero_iff, hζn]; exact hr₀s
      have hd := hden_lb hζ hz
      have hMG := gp.hG_bd ζ hζs z (ball_subset_ball hra_le hz)
      rw [norm_mul, norm_div, hζn]
      have hdiv : gwR0 prob hw / ‖ζ ^ 2 + z‖ ≤ 2 / gwR0 prob hw := by
        rw [div_le_div_iff₀ (by linarith [sq_pos_of_pos hr₀]) hr₀]; linarith
      exact mul_le_mul hdiv hMG (norm_nonneg _) (by positivity)
  have hO_diff : DifferentiableOn ℂ (fun z => oddCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-z) z) (ball 0 d.r_a) := by
    have heq : (fun z => oddCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-z) z) =
        fun z => (2 * π * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, gwR0 prob hw),
          (-Complex.I / (ζ ^ 2 + z)) * gwPhaseFactor prob hw ζ z := by
      ext z; unfold oddCauchy; simp only [sub_neg_eq_add, smul_eq_mul]
    rw [heq]
    refine differentiableOn_circleIntegral_param hr₀ (M := (2 / gwR0 prob hw ^ 2) * gp.M_G0) ?_ ?_ ?_
    · intro z hz
      have hGc : ContinuousOn (fun ζ => gwPhaseFactor prob hw ζ z) (sphere 0 (gwR0 prob hw)) :=
        (gp.hG_s z (ball_subset_ball hra_le hz)).continuousOn.mono
          (sphere_subset_closedBall.trans (closedBall_subset_ball hr₀s))
      have hkc : ContinuousOn (fun ζ : ℂ => -Complex.I / (ζ ^ 2 + z)) (sphere 0 (gwR0 prob hw)) :=
        continuousOn_const.div ((continuousOn_id.pow 2).add continuousOn_const) fun ζ hζ => hden_ne hζ hz
      exact hkc.mul hGc
    · intro ζ hζ
      have hζs : ζ ∈ ball (0 : ℂ) gp.r_s := by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact hr₀s
      have hdiv : DifferentiableOn ℂ (fun z => -Complex.I / (ζ ^ 2 + z)) (ball 0 d.r_a) :=
        (differentiableOn_const (-Complex.I)).div ((differentiableOn_const (ζ ^ 2)).add differentiableOn_id)
          fun z hz => hden_ne hζ hz
      exact hdiv.mul ((gp.hG_a ζ hζs).mono (ball_subset_ball hra_le))
    · intro ζ hζ z hz
      have hζn : ‖ζ‖ = gwR0 prob hw := mem_sphere_zero_iff_norm.mp hζ
      have hζs : ζ ∈ ball (0 : ℂ) gp.r_s := by rw [mem_ball_zero_iff, hζn]; exact hr₀s
      have hd := hden_lb hζ hz
      have hMG := gp.hG_bd ζ hζs z (ball_subset_ball hra_le hz)
      rw [norm_mul, norm_div, norm_neg, Complex.norm_I]
      have hdiv : 1 / ‖ζ ^ 2 + z‖ ≤ 2 / gwR0 prob hw ^ 2 := by
        rw [div_le_div_iff₀ (by linarith [sq_pos_of_pos hr₀]) (sq_pos_of_pos hr₀)]; linarith
      exact mul_le_mul hdiv hMG (norm_nonneg _) (by positivity)
  -- On real `x ∈ (-d.r_a, 0)`, `s = √(-x)` has `s^2 = -x` and `‖s‖ < gwR0`
  have hreal_eq : ∀ x : ℝ, -d.r_a < x → x < 0 →
      evenCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-(x : ℂ)) (x : ℂ) = 1 ∧
      oddCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-(x : ℂ)) (x : ℂ) = 0 := by
    intro x hlo hx0
    set s : ℝ := √(-x)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : (s : ℂ) ^ 2 = -(x : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith), Complex.ofReal_neg]
    have hs_lt : ‖(s : ℂ)‖ < gwR0 prob hw := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      have h1 : -x < gwR0 prob hw ^ 2 / 4 := by linarith [hra_q]
      have h2 : s ^ 2 < gwR0 prob hw ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; linarith [sq_pos_of_pos hr₀]
      exact lt_of_pow_lt_pow_left₀ 2 hr₀.le h2
    have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) gp.r_a := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx0]
      linarith [hra_le]
    have hGs := gp.hG_s (x : ℂ) hx_ball
    have hadd := evenCauchy_add_oddCauchy hr₀ hr₀s hGs hs_lt
    have hsub := evenCauchy_sub_oddCauchy hr₀ hr₀s hGs hs_lt
    rw [hs_sq] at hadd hsub
    obtain ⟨h1, h2⟩ := gp.hsaddle x (by linarith [hra_le]) hx0
    rw [h1] at hadd
    rw [h2] at hsub
    have hE1 : evenCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-(x : ℂ)) (x : ℂ) = 1 := by
      have hsum : 2 * evenCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-(x : ℂ)) (x : ℂ) = 2 := by
        linear_combination hadd + hsub
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by simpa using hsum)
    have hO0 : oddCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-(x : ℂ)) (x : ℂ) = 0 := by
      have hdiff : 2 * (Complex.I * (s : ℂ)) *
          oddCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-(x : ℂ)) (x : ℂ) = 0 := by
        linear_combination hadd - hsub
      have hne : (2 : ℂ) * (Complex.I * (s : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne'))
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    exact ⟨hE1, hO0⟩
  -- Extend from `(-d.r_a, 0)` to `ball 0 d.r_a` by the 1D identity theorem
  set z₀ : ℂ := ((-(d.r_a / 2) : ℝ) : ℂ)
  have hz₀ : z₀ ∈ ball (0 : ℂ) d.r_a := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos d.hr_a)]
    exact half_lt_self d.hr_a
  have hfreq_E : ∃ᶠ z in 𝓝[≠] z₀,
      evenCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-z) z = (1 : ℂ) := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp hU
    set ε' : ℝ := min (δ / 2) (d.r_a / 4)
    have hε'0 : 0 < ε' := lt_min (half_pos hδ0) (by linarith [d.hr_a])
    set x : ℝ := -(d.r_a / 2) + ε'
    refine ⟨(x : ℂ), hδ ?_, (hreal_eq x (by dsimp [x]; linarith [min_le_right (δ / 2) (d.r_a / 4)])
      (by dsimp [x]; linarith [min_le_right (δ / 2) (d.r_a / 4)])).1, fun heq => ?_⟩
    · rw [mem_ball, dist_eq_norm]
      have : (x : ℂ) - z₀ = (ε' : ℂ) := by push_cast [x, z₀]; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε'0]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ0)
    · have := Complex.ofReal_injective heq
      dsimp [x] at this; linarith
  have hfreq_O : ∃ᶠ z in 𝓝[≠] z₀,
      oddCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-z) z = (0 : ℂ) := by
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp hU
    set ε' : ℝ := min (δ / 2) (d.r_a / 4)
    have hε'0 : 0 < ε' := lt_min (half_pos hδ0) (by linarith [d.hr_a])
    set x : ℝ := -(d.r_a / 2) + ε'
    refine ⟨(x : ℂ), hδ ?_, (hreal_eq x (by dsimp [x]; linarith [min_le_right (δ / 2) (d.r_a / 4)])
      (by dsimp [x]; linarith [min_le_right (δ / 2) (d.r_a / 4)])).2, fun heq => ?_⟩
    · rw [mem_ball, dist_eq_norm]
      have : (x : ℂ) - z₀ = (ε' : ℂ) := by push_cast [x, z₀]; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε'0]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ0)
    · have := Complex.ofReal_injective heq
      dsimp [x] at this; linarith
  have hEqE := (hE_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := (1 : ℂ))) (convex_ball 0 d.r_a).isPreconnected hz₀ hfreq_E
  have hEqO := (hO_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := (0 : ℂ))) (convex_ball 0 d.r_a).isPreconnected hz₀ hfreq_O
  exact ⟨hEqE ha, hEqO ha⟩

/-- `O(n⁻¹)` saddle bounds on `CnStar` and `TnStar` for `gwHalfCubic prob hw`. -/
lemma gwHalfCubic_CnStar_TnStar_bounds (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∃ C_c C_t : ℝ, 0 ≤ C_c ∧ 0 ≤ C_t ∧
      ∀ {n : ℝ}, (gwHalfCubic prob hw).n₀ ≤ n →
        ∀ a ∈ ball (0 : ℂ) (gwHalfCubic prob hw).rAShrunk,
          ‖(gwHalfCubic prob hw).CnStar n a - 1‖ ≤ C_c * n⁻¹ ∧
          ‖(gwHalfCubic prob hw).TnStar n a‖ ≤ C_t * n⁻¹ := by
  let gp := gwPoly prob hw
  let d := gwHalfCubic prob hw
  have hr₀ : 0 < gwR0 prob hw := half_pos gp.hrs
  have hr₀s : gwR0 prob hw < gp.r_s := half_lt_self gp.hrs
  -- Radius `r_lip := d.r_q / 2` satisfies `‖-a‖, ‖-aHat‖ ≤ r_lip < d.r_q`
  have hrc_lt : d.s₁ ^ 2 / 16 < d.r_q / 2 := by
    change (gwR0 prob hw / 2) ^ 2 / 16 < (gwR0 prob hw ^ 2 / 2) / 2
    nlinarith [sq_pos_of_pos hr₀]
  have hlip_pos : 0 < d.r_q / 2 := half_pos d.hr_q
  let L_E : ℝ := ((d.r_q / 2 + d.r_q) / 2 * d.M_E / ((d.r_q - d.r_q / 2) / 2) ^ 2)
  let L_O : ℝ := ((d.r_q / 2 + d.r_q) / 2 * d.M_O / ((d.r_q - d.r_q / 2) / 2) ^ 2)
  have hLE_nn : 0 ≤ L_E := by
    have h1 : 0 < d.r_q - d.r_q / 2 := by linarith [d.hr_q]
    have := d.hr_q; have := d.hM_E; dsimp [L_E]; positivity
  have hLO_nn : 0 ≤ L_O := by
    have h1 : 0 < d.r_q - d.r_q / 2 := by linarith [d.hr_q]
    have := d.hr_q; have := d.hM_O; dsimp [L_O]; positivity
  let C_c : ℝ := 2 * (gp.M_G0 * virPoly.K_b) + L_E * d.M_ψ
  let C_t : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * ((2 / gwR0 prob hw) * (gp.M_G0 * virPoly.K_b) + L_O * d.M_ψ)
  refine ⟨C_c, C_t, by have := gp.hMG0; have := virPoly.hKb; have := d.hM_ψ; dsimp [C_c]; positivity,
    by have := gp.hMG0; have := virPoly.hKb; have := d.hM_ψ; dsimp [C_t]; positivity,
    fun {n} hn a ha => ?_⟩
  have hn1 : 1 ≤ n := d.n₀_ge_one.trans hn
  have hn0 : 0 < n := by linarith
  have ha_ra : a ∈ ball (0 : ℂ) d.r_a := ball_subset_ball d.rAShrunk_lt.le ha
  have ha_gp : a ∈ ball (0 : ℂ) gp.r_a := ball_subset_ball (min_le_left _ _) ha_ra
  have hna_q : -a ∈ ball (0 : ℂ) (gwR0 prob hw ^ 2 / 2) := by
    rw [mem_ball_zero_iff, norm_neg]
    have : ‖a‖ < gwR0 prob hw ^ 2 / 4 := (mem_ball_zero_iff.mp ha_ra).trans_le (min_le_right _ _)
    linarith [sq_pos_of_pos hr₀]
  have hna_cl : -a ∈ closedBall (0 : ℂ) (d.r_q / 2) := by
    rw [mem_closedBall_zero_iff, norm_neg]
    have : ‖a‖ < d.s₁ ^ 2 / 32 := (mem_ball_zero_iff.mp ha).trans_le (min_le_right _ _)
    linarith [hrc_lt, sq_pos_of_pos d.hs₁]
  have hψ_bd : ‖d.ψ n a‖ ≤ d.M_ψ := d.hψ_bd n a hn1 ha_ra
  have hn_psi : n⁻¹ * d.M_ψ ≤ d.s₁ ^ 2 / 32 := by
    have h1 : 32 * d.M_ψ / d.s₁ ^ 2 + 1 ≤ n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have h2 : 32 * d.M_ψ / d.s₁ ^ 2 ≤ n := by linarith
    rw [div_le_iff₀ (sq_pos_of_pos d.hs₁)] at h2
    rw [inv_mul_eq_div, div_le_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 32)]
    nlinarith
  have hnahat_cl : -(d.aHat n a) ∈ closedBall (0 : ℂ) (d.r_q / 2) := by
    rw [mem_closedBall_zero_iff, norm_neg]
    unfold HalfCubicData.aHat
    have h1 : ‖a‖ < d.s₁ ^ 2 / 32 := (mem_ball_zero_iff.mp ha).trans_le (min_le_right _ _)
    have h2 : ‖((n : ℂ)⁻¹) * d.ψ n a‖ ≤ d.s₁ ^ 2 / 32 := by
      rw [← Complex.ofReal_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn0)]
      exact (mul_le_mul_of_nonneg_left hψ_bd (inv_nonneg.mpr hn0.le)).trans hn_psi
    have h3 : ‖a + ((n : ℂ)⁻¹) * d.ψ n a‖ ≤ d.s₁ ^ 2 / 16 := by
      calc ‖a + ((n : ℂ)⁻¹) * d.ψ n a‖ ≤ ‖a‖ + ‖((n : ℂ)⁻¹) * d.ψ n a‖ := norm_add_le _ _
        _ ≤ d.s₁ ^ 2 / 32 + d.s₁ ^ 2 / 32 := by linarith
        _ = d.s₁ ^ 2 / 16 := by ring
    exact h3.trans hrc_lt.le
  have hdiff_ahat : ‖-(d.aHat n a) - (-a)‖ ≤ d.M_ψ * n⁻¹ := by
    have heq : -(d.aHat n a) - (-a) = -(((n : ℂ)⁻¹) * d.ψ n a) := by
      unfold HalfCubicData.aHat; ring
    rw [heq, norm_neg, ← Complex.ofReal_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn0)]
    calc n⁻¹ * ‖d.ψ n a‖ ≤ n⁻¹ * d.M_ψ := mul_le_mul_of_nonneg_left hψ_bd (inv_nonneg.mpr hn0.le)
      _ = d.M_ψ * n⁻¹ := mul_comm _ _
  -- Bound `evenCauchy (gwB n) (-a) a - evenCauchy gwPhaseFactor (-a) a`
  have hdiff_B : ∀ ζ ∈ sphere (0 : ℂ) (gwR0 prob hw),
      ‖gwB prob hw n ζ a - gwPhaseFactor prob hw ζ a‖ ≤ gp.M_G0 * virPoly.K_b * n⁻¹ := fun ζ hζ => by
    have hζs : ζ ∈ ball (0 : ℂ) gp.r_s := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hζ]; exact hr₀s
    have hsub : gwB prob hw n ζ a - gwPhaseFactor prob hw ζ a =
        gwPhaseFactor prob hw ζ a * (virEb n ζ a - 1) := by unfold gwB; ring
    rw [hsub, norm_mul]
    have h1 := gp.hG_bd ζ hζs a ha_gp
    have h2 := virPoly.hEb_bd n ζ a hn1 (ball_subset_ball gp.hrs_le_vir hζs)
      (ball_subset_ball gp.hra_le_vir ha_gp)
    calc ‖gwPhaseFactor prob hw ζ a‖ * ‖virEb n ζ a - 1‖
        ≤ gp.M_G0 * (virPoly.K_b * n⁻¹) := mul_le_mul h1 h2 (norm_nonneg _) gp.hMG0
      _ = gp.M_G0 * virPoly.K_b * n⁻¹ := by ring
  have hcont_diff_E : ContinuousOn (fun ζ : ℂ => (ζ / (ζ ^ 2 - (-a))) • (gwB prob hw n ζ a - gwPhaseFactor prob hw ζ a))
      (sphere 0 (gwR0 prob hw)) := by
    have hGs : ContinuousOn (fun ζ => gwPhaseFactor prob hw ζ a) (sphere 0 (gwR0 prob hw)) :=
      (gp.hG_s a ha_gp).continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr₀s))
    have hEbs : ContinuousOn (fun ζ => virEb n ζ a) (sphere 0 (gwR0 prob hw)) :=
      ((virPoly.hEb_s n hn1 a (ball_subset_ball gp.hra_le_vir ha_gp)).mono
        (ball_subset_ball gp.hrs_le_vir)).continuousOn.mono
        (sphere_subset_closedBall.trans (closedBall_subset_ball hr₀s))
    have hker : ContinuousOn (fun ζ : ℂ => ζ / (ζ ^ 2 - (-a))) (sphere 0 (gwR0 prob hw)) :=
      continuousOn_id.div ((continuousOn_id.pow 2).sub continuousOn_const) fun ζ hζ => by
        have hζn : ‖ζ‖ = gwR0 prob hw := mem_sphere_zero_iff_norm.mp hζ
        have h1 : ‖ζ ^ 2‖ = gwR0 prob hw ^ 2 := by rw [norm_pow, hζn]
        have h2 : ‖-a‖ < gwR0 prob hw ^ 2 / 2 := mem_ball_zero_iff.mp hna_q
        intro h0
        have := congrArg norm (sub_eq_zero.mp h0)
        linarith [sq_pos_of_pos hr₀]
    exact hker.smul ((hGs.mul hEbs).sub hGs)
  have hsub_E_eq : d.E n (-a) a - evenCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-a) a =
      evenCauchy (fun ζ a' => gwB prob hw n ζ a' - gwPhaseFactor prob hw ζ a') (gwR0 prob hw) (-a) a := by
    change evenCauchy (gwB prob hw n) (gwR0 prob hw) (-a) a -
        evenCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-a) a = _
    unfold evenCauchy
    have hi1 : CircleIntegrable (fun ζ => (ζ / (ζ ^ 2 - (-a))) • gwB prob hw n ζ a) 0 (gwR0 prob hw) := by
      have hGs : ContinuousOn (fun ζ => gwPhaseFactor prob hw ζ a) (sphere 0 (gwR0 prob hw)) :=
        (gp.hG_s a ha_gp).continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr₀s))
      have hEbs : ContinuousOn (fun ζ => virEb n ζ a) (sphere 0 (gwR0 prob hw)) :=
        ((virPoly.hEb_s n hn1 a (ball_subset_ball gp.hra_le_vir ha_gp)).mono
          (ball_subset_ball gp.hrs_le_vir)).continuousOn.mono
          (sphere_subset_closedBall.trans (closedBall_subset_ball hr₀s))
      have hker : ContinuousOn (fun ζ : ℂ => ζ / (ζ ^ 2 - (-a))) (sphere 0 (gwR0 prob hw)) :=
        continuousOn_id.div ((continuousOn_id.pow 2).sub continuousOn_const) fun ζ hζ => by
          have hζn : ‖ζ‖ = gwR0 prob hw := mem_sphere_zero_iff_norm.mp hζ
          have h1 : ‖ζ ^ 2‖ = gwR0 prob hw ^ 2 := by rw [norm_pow, hζn]
          have h2 : ‖-a‖ < gwR0 prob hw ^ 2 / 2 := mem_ball_zero_iff.mp hna_q
          intro h0; have := congrArg norm (sub_eq_zero.mp h0); linarith [sq_pos_of_pos hr₀]
      exact (hker.smul (hGs.mul hEbs)).circleIntegrable hr₀.le
    have hi2 : CircleIntegrable (fun ζ => (ζ / (ζ ^ 2 - (-a))) • gwPhaseFactor prob hw ζ a) 0 (gwR0 prob hw) := by
      have hGs : ContinuousOn (fun ζ => gwPhaseFactor prob hw ζ a) (sphere 0 (gwR0 prob hw)) :=
        (gp.hG_s a ha_gp).continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr₀s))
      have hker : ContinuousOn (fun ζ : ℂ => ζ / (ζ ^ 2 - (-a))) (sphere 0 (gwR0 prob hw)) :=
        continuousOn_id.div ((continuousOn_id.pow 2).sub continuousOn_const) fun ζ hζ => by
          have hζn : ‖ζ‖ = gwR0 prob hw := mem_sphere_zero_iff_norm.mp hζ
          have h1 : ‖ζ ^ 2‖ = gwR0 prob hw ^ 2 := by rw [norm_pow, hζn]
          have h2 : ‖-a‖ < gwR0 prob hw ^ 2 / 2 := mem_ball_zero_iff.mp hna_q
          intro h0; have := congrArg norm (sub_eq_zero.mp h0); linarith [sq_pos_of_pos hr₀]
      exact (hker.smul hGs).circleIntegrable hr₀.le
    rw [← smul_sub, ← circleIntegral.integral_sub hi1 hi2]
    congr 1; apply circleIntegral.integral_congr hr₀.le; intro ζ _; dsimp only; rw [smul_sub]
  have hsub_O_eq : d.O n (-a) a - oddCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-a) a =
      oddCauchy (fun ζ a' => gwB prob hw n ζ a' - gwPhaseFactor prob hw ζ a') (gwR0 prob hw) (-a) a := by
    change oddCauchy (gwB prob hw n) (gwR0 prob hw) (-a) a -
        oddCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-a) a = _
    unfold oddCauchy
    have hi1 : CircleIntegrable (fun ζ => (-Complex.I / (ζ ^ 2 - (-a))) • gwB prob hw n ζ a) 0 (gwR0 prob hw) := by
      have hGs : ContinuousOn (fun ζ => gwPhaseFactor prob hw ζ a) (sphere 0 (gwR0 prob hw)) :=
        (gp.hG_s a ha_gp).continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr₀s))
      have hEbs : ContinuousOn (fun ζ => virEb n ζ a) (sphere 0 (gwR0 prob hw)) :=
        ((virPoly.hEb_s n hn1 a (ball_subset_ball gp.hra_le_vir ha_gp)).mono
          (ball_subset_ball gp.hrs_le_vir)).continuousOn.mono
          (sphere_subset_closedBall.trans (closedBall_subset_ball hr₀s))
      have hker : ContinuousOn (fun ζ : ℂ => -Complex.I / (ζ ^ 2 - (-a))) (sphere 0 (gwR0 prob hw)) :=
        continuousOn_const.div ((continuousOn_id.pow 2).sub continuousOn_const) fun ζ hζ => by
          have hζn : ‖ζ‖ = gwR0 prob hw := mem_sphere_zero_iff_norm.mp hζ
          have h1 : ‖ζ ^ 2‖ = gwR0 prob hw ^ 2 := by rw [norm_pow, hζn]
          have h2 : ‖-a‖ < gwR0 prob hw ^ 2 / 2 := mem_ball_zero_iff.mp hna_q
          intro h0; have := congrArg norm (sub_eq_zero.mp h0); linarith [sq_pos_of_pos hr₀]
      exact (hker.smul (hGs.mul hEbs)).circleIntegrable hr₀.le
    have hi2 : CircleIntegrable (fun ζ => (-Complex.I / (ζ ^ 2 - (-a))) • gwPhaseFactor prob hw ζ a) 0 (gwR0 prob hw) := by
      have hGs : ContinuousOn (fun ζ => gwPhaseFactor prob hw ζ a) (sphere 0 (gwR0 prob hw)) :=
        (gp.hG_s a ha_gp).continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr₀s))
      have hker : ContinuousOn (fun ζ : ℂ => -Complex.I / (ζ ^ 2 - (-a))) (sphere 0 (gwR0 prob hw)) :=
        continuousOn_const.div ((continuousOn_id.pow 2).sub continuousOn_const) fun ζ hζ => by
          have hζn : ‖ζ‖ = gwR0 prob hw := mem_sphere_zero_iff_norm.mp hζ
          have h1 : ‖ζ ^ 2‖ = gwR0 prob hw ^ 2 := by rw [norm_pow, hζn]
          have h2 : ‖-a‖ < gwR0 prob hw ^ 2 / 2 := mem_ball_zero_iff.mp hna_q
          intro h0; have := congrArg norm (sub_eq_zero.mp h0); linarith [sq_pos_of_pos hr₀]
      exact (hker.smul hGs).circleIntegrable hr₀.le
    rw [← smul_sub, ← circleIntegral.integral_sub hi1 hi2]
    congr 1; apply circleIntegral.integral_congr hr₀.le; intro ζ _; dsimp only; rw [smul_sub]
  obtain ⟨hE1, hO0⟩ := gwPhaseFactor_even_odd_saddle prob hw ha_ra
  have hE_na : ‖d.E n (-a) a - 1‖ ≤ 2 * (gp.M_G0 * virPoly.K_b * n⁻¹) := by
    rw [← hE1, hsub_E_eq]
    exact evenCauchy_norm_le' hr₀ hna_q hdiff_B
  have hO_na : ‖d.O n (-a) a‖ ≤ (2 / gwR0 prob hw) * (gp.M_G0 * virPoly.K_b * n⁻¹) := by
    have : d.O n (-a) a = d.O n (-a) a - oddCauchy (gwPhaseFactor prob hw) (gwR0 prob hw) (-a) a := by
      rw [hO0, sub_zero]
    rw [this, hsub_O_eq]
    exact oddCauchy_norm_le hr₀ hna_q hdiff_B
  have hE_lip : ‖d.E n (-(d.aHat n a)) a - d.E n (-a) a‖ ≤ L_E * (d.M_ψ * n⁻¹) := by
    have hl := holo_lipschitz_ball (half_pos d.hr_q).le (half_lt_self d.hr_q)
      (d.hE_q n a hn1 ha_ra) (fun q hq => d.hE_bd n q a hn1 hq ha_ra) hnahat_cl hna_cl
    exact hl.trans (mul_le_mul_of_nonneg_left hdiff_ahat hLE_nn)
  have hO_lip : ‖d.O n (-(d.aHat n a)) a - d.O n (-a) a‖ ≤ L_O * (d.M_ψ * n⁻¹) := by
    have hl := holo_lipschitz_ball (half_pos d.hr_q).le (half_lt_self d.hr_q)
      (d.hO_q n a hn1 ha_ra) (fun q hq => d.hO_bd n q a hn1 hq ha_ra) hnahat_cl hna_cl
    exact hl.trans (mul_le_mul_of_nonneg_left hdiff_ahat hLO_nn)
  constructor
  · change ‖d.E n (-(d.aHat n a)) a - 1‖ ≤ C_c * n⁻¹
    have htri : ‖d.E n (-(d.aHat n a)) a - 1‖ ≤
        ‖d.E n (-(d.aHat n a)) a - d.E n (-a) a‖ + ‖d.E n (-a) a - 1‖ := by
      calc ‖d.E n (-(d.aHat n a)) a - 1‖ = ‖(d.E n (-(d.aHat n a)) a - d.E n (-a) a) + (d.E n (-a) a - 1)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    dsimp [C_c]; linarith
  · unfold HalfCubicData.TnStar
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _)]
    have htri : ‖d.O n (-(d.aHat n a)) a‖ ≤
        ‖d.O n (-(d.aHat n a)) a - d.O n (-a) a‖ + ‖d.O n (-a) a‖ := by
      calc ‖d.O n (-(d.aHat n a)) a‖ = ‖(d.O n (-(d.aHat n a)) a - d.O n (-a) a) + d.O n (-a) a‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have hO_bd : ‖d.O n (-(d.aHat n a)) a‖ ≤
        ((2 / gwR0 prob hw) * (gp.M_G0 * virPoly.K_b) + L_O * d.M_ψ) * n⁻¹ := by
      linarith
    dsimp [C_t]
    calc (2 : ℝ) ^ (-(2 / 3 : ℝ)) * ‖d.O n (-(d.aHat n a)) a‖
        ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (((2 / gwR0 prob hw) * (gp.M_G0 * virPoly.K_b) + L_O * d.M_ψ) * n⁻¹) :=
          mul_le_mul_of_nonneg_left hO_bd (by positivity)
      _ = _ := by ring

/-- Global bound `|fsK u| ≤ C_K` on `ℝ`. -/
lemma fsK_abs_le : ∃ C_K : ℝ, 0 < C_K ∧ ∀ u : ℝ, |fsK u| ≤ C_K := by
  have hc_k : Continuous fsK := by
    unfold fsK
    have hcAi : Continuous airyAi := continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyAi x).continuousAt
    have hcAi' : Continuous airyAi' := continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyAi' x).continuousAt
    have hcBi : Continuous airyBi := continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyBi x).continuousAt
    have hcBi' : Continuous airyBiDeriv := continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyBiDeriv x).continuousAt
    exact continuous_const.mul ((hcAi'.mul hcBi).add (hcAi.mul hcBi'))
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc_k.continuousOn (s := Icc (-1 : ℝ) 1))
  set C_K : ℝ := max (max M0 12) (10 * π)
  refine ⟨C_K, by positivity, fun u => ?_⟩
  by_cases hu1 : |u| ≤ 1
  · have h1 : |fsK u| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 u (abs_le.mp hu1)
    exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
  · push Not at hu1
    rcases lt_or_gt_of_ne (show u ≠ 0 by intro h; rw [h, abs_zero] at hu1; linarith) with hun | hup
    · -- `u < -1`: use `CtAiryHplus.calD_im_real` and `CtAiryHplus.calD_bound`
      have hu_n1 : 1 ≤ ‖(u : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hu1.le
      have hne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hun.ne
      have hcb := CtAiryHplus.calD_bound (u := (u : ℂ)) (by simp) hne hu_n1
      have hre0 : ((u : ℂ) ^ (3 / 2 : ℂ)).re = 0 := by
        have hpos : 0 < -u := by linarith
        have := CtAiryHplus.cpow_three_halves_neg hpos
        rw [neg_neg] at this
        rw [this]; simp
      rw [hre0, mul_zero, Real.exp_zero, mul_one] at hcb
      have hD11 : ‖CtAiryHplus.calD (u : ℂ)‖ ≤ 11 := by
        have hpow : ‖(u : ℂ)‖ ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu_n1 (by norm_num)
        nlinarith
      have him := CtAiryHplus.calD_im_real u
      simp only [hun, ↓reduceIte] at him
      have hdiff : fsK u = (CtAiryHplus.calD (u : ℂ)).im - Real.sin (4 / 3 * (-u) ^ (3 / 2 : ℝ)) := by
        unfold fsK; linarith
      rw [hdiff]
      have h1 : |(CtAiryHplus.calD (u : ℂ)).im| ≤ 11 := (Complex.abs_im_le_norm _).trans hD11
      have h2 : |Real.sin (4 / 3 * (-u) ^ (3 / 2 : ℝ))| ≤ 1 := Real.abs_sin_le_one _
      have h3 : |(CtAiryHplus.calD (u : ℂ)).im - Real.sin (4 / 3 * (-u) ^ (3 / 2 : ℝ))| ≤ 12 := by
        have := abs_sub ((CtAiryHplus.calD (u : ℂ)).im) (Real.sin (4 / 3 * (-u) ^ (3 / 2 : ℝ)))
        linarith
      exact h3.trans ((le_max_right _ _).trans (le_max_left _ _))
    · -- `1 < u`: `Ai * Bi'`, `Ai' * Bi` are bounded by `O(1)`
      have hu1' : 1 < u := by rwa [abs_of_pos hup] at hu1
      have hpi := Real.pi_pos
      have hspi_ge1 : 1 ≤ √π := by rw [Real.le_sqrt zero_le_one hpi.le]; linarith [Real.pi_gt_three]
      set E : ℝ := Real.exp (2 / 3 * u ^ (3 / 2 : ℝ))
      have hE_pos : 0 < E := Real.exp_pos _
      have hE_inv : Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) * E = 1 := by
        dsimp [E]; rw [Real.exp_neg, inv_mul_cancel₀ hE_pos.ne']
      have hu_m74 : u ^ (-(7 / 4 : ℝ)) ≤ u ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hu1'.le (by norm_num)
      have hu_m54 : u ^ (-(5 / 4 : ℝ)) ≤ u ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hu1'.le (by norm_num)
      have hinv_spi : 1 / √π ≤ 1 := by rw [div_le_one (Real.sqrt_pos.mpr hpi)]; exact hspi_ge1
      have hBi_bd : |airyBi u| ≤ 2 * u ^ (-(1 / 4 : ℝ)) * E := by
        have h1 := abs_sub_abs_le_abs_sub (airyBi u) (1 / √π * u ^ (-(1 / 4 : ℝ)) * E)
        rw [abs_of_nonneg (by positivity : 0 ≤ 1 / √π * u ^ (-(1 / 4 : ℝ)) * E)] at h1
        have h2 : 1 / √π * u ^ (-(1 / 4 : ℝ)) * E ≤ u ^ (-(1 / 4 : ℝ)) * E := by
          calc _ ≤ 1 * u ^ (-(1 / 4 : ℝ)) * E := by gcongr
            _ = _ := by ring
        have h3 : |airyBi u - 1 / √π * u ^ (-(1 / 4 : ℝ)) * E| ≤ 4 / 5 * u ^ (-(7 / 4 : ℝ)) * E :=
          airyBi_pos_asymptotic hup
        have h4 : (4 / 5 : ℝ) * u ^ (-(7 / 4 : ℝ)) * E ≤ u ^ (-(1 / 4 : ℝ)) * E := by
          have := mul_le_mul_of_nonneg_right hu_m74 hE_pos.le
          have : 0 ≤ u ^ (-(1 / 4 : ℝ)) * E := by positivity
          linarith
        linarith
      have hBi'_bd : |airyBiDeriv u| ≤ 3 * u ^ (1 / 4 : ℝ) * E := by
        have h1 := abs_sub_abs_le_abs_sub (airyBiDeriv u) (1 / √π * u ^ (1 / 4 : ℝ) * E)
        rw [abs_of_nonneg (by positivity : 0 ≤ 1 / √π * u ^ (1 / 4 : ℝ) * E)] at h1
        have h2 : 1 / √π * u ^ (1 / 4 : ℝ) * E ≤ u ^ (1 / 4 : ℝ) * E := by
          calc _ ≤ 1 * u ^ (1 / 4 : ℝ) * E := by gcongr
            _ = _ := by ring
        have h3 : |airyBiDeriv u - 1 / √π * u ^ (1 / 4 : ℝ) * E| ≤ 7 / 4 * u ^ (-(5 / 4 : ℝ)) * E :=
          airyBiDeriv_pos_asymptotic hup
        have h4 : (7 / 4 : ℝ) * u ^ (-(5 / 4 : ℝ)) * E ≤ 2 * u ^ (1 / 4 : ℝ) * E := by
          have := mul_le_mul_of_nonneg_right hu_m54 hE_pos.le
          have : 0 ≤ u ^ (1 / 4 : ℝ) * E := by positivity
          linarith
        linarith
      have hAi_bd : |airyAi u| ≤ u ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) := by
        have h1 : 1 / (2 * √π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have h2 := airyAi_abs_le hup
        rw [show -(2 / 3 : ℝ) * u ^ (3 / 2 : ℝ) = -(2 / 3 * u ^ (3 / 2 : ℝ)) by ring] at h2
        calc |airyAi u| ≤ 1 / (2 * √π) * u ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) := h2
          _ ≤ 1 * u ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) := by gcongr
          _ = _ := by ring
      have hAi'_bd : |airyAi' u| ≤ 2 * u ^ (1 / 4 : ℝ) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) := by
        have h2 := airyAi'_abs_le hup
        rw [show -(2 / 3 : ℝ) * u ^ (3 / 2 : ℝ) = -(2 / 3 * u ^ (3 / 2 : ℝ)) by ring] at h2
        have hsqrt_le : √π ≤ 2 * π := by
          have : √π ≤ π := by rw [Real.sqrt_le_left hpi.le]; nlinarith [Real.pi_gt_three]
          linarith
        have hu_m12 : u ^ (-(1 / 2 : ℝ)) ≤ u ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hu1'.le (by norm_num)
        have hcoeff : 1 / (2 * π) * (√π * u ^ (1 / 4 : ℝ) + u ^ (-(1 / 2 : ℝ))) ≤ 2 * u ^ (1 / 4 : ℝ) := by
          have hpi2 : 0 < 2 * π := by positivity
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpi2]
          have h1 : √π * u ^ (1 / 4 : ℝ) ≤ (2 * π) * u ^ (1 / 4 : ℝ) := by gcongr
          have h2' : u ^ (-(1 / 2 : ℝ)) ≤ (2 * π) * u ^ (1 / 4 : ℝ) := by
            have : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
            calc u ^ (-(1 / 2 : ℝ)) ≤ 1 * u ^ (1 / 4 : ℝ) := by linarith
              _ ≤ (2 * π) * u ^ (1 / 4 : ℝ) := by gcongr
          linarith
        calc |airyAi' u| ≤ 1 / (2 * π) * (√π * u ^ (1 / 4 : ℝ) + u ^ (-(1 / 2 : ℝ))) *
              Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) := h2
          _ ≤ 2 * u ^ (1 / 4 : ℝ) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) := by gcongr
      have hp : u ^ (1 / 4 : ℝ) * u ^ (-(1 / 4 : ℝ)) = 1 := by rw [← Real.rpow_add hup]; norm_num
      unfold fsK; rw [abs_mul, abs_neg, abs_of_pos hpi]
      have htri : |airyAi' u * airyBi u + airyAi u * airyBiDeriv u| ≤ 7 := by
        calc |airyAi' u * airyBi u + airyAi u * airyBiDeriv u|
            ≤ |airyAi' u| * |airyBi u| + |airyAi u| * |airyBiDeriv u| := by
              simpa [abs_mul] using abs_add_le (airyAi' u * airyBi u) (airyAi u * airyBiDeriv u)
          _ ≤ (2 * u ^ (1 / 4 : ℝ) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ)))) * (2 * u ^ (-(1 / 4 : ℝ)) * E) +
              (u ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ)))) * (3 * u ^ (1 / 4 : ℝ) * E) := by gcongr
          _ = 7 * (u ^ (1 / 4 : ℝ) * u ^ (-(1 / 4 : ℝ))) * (Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) * E) := by ring
          _ = 7 := by rw [hp, hE_inv]; ring
      have hC_ge : 10 * π ≤ C_K := le_max_right _ _
      nlinarith

/-- Global bound `|fsKp u| ≤ C * (1 + |u|^{1/2})` on `ℝ`. -/
lemma fsKp_abs_le : ∃ C_Kp : ℝ, 0 < C_Kp ∧ ∀ u : ℝ, |fsKp u| ≤ C_Kp * (1 + |u| ^ (1 / 2 : ℝ)) := by
  have hc_kp : Continuous fsKp := by
    unfold fsKp
    have hcAi : Continuous airyAi := continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyAi x).continuousAt
    have hcAi' : Continuous airyAi' := continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyAi' x).continuousAt
    have hcBi : Continuous airyBi := continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyBi x).continuousAt
    have hcBi' : Continuous airyBiDeriv := continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyBiDeriv x).continuousAt
    exact continuous_const.mul ((continuous_const.mul hcAi' |>.mul hcBi').add
      ((continuous_const.mul continuous_id).mul hcAi |>.mul hcBi))
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc_kp.continuousOn (s := Icc (-1 : ℝ) 1))
  set C_Kp : ℝ := max (max M0 1) (20 * π)
  refine ⟨C_Kp, by positivity, fun u => ?_⟩
  by_cases hu1 : |u| ≤ 1
  · have hmem : u ∈ Icc (-1 : ℝ) 1 := abs_le.mp hu1
    have h1 : |fsKp u| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 u hmem
    have h2 : M0 ≤ C_Kp := (le_max_left _ _).trans (le_max_left _ _)
    have h3 : (1 : ℝ) ≤ 1 + |u| ^ (1 / 2 : ℝ) := by linarith [Real.rpow_nonneg (abs_nonneg u) (1 / 2 : ℝ)]
    have hC0 : 0 ≤ C_Kp := by positivity
    nlinarith
  · push Not at hu1
    have hpi := Real.pi_pos
    have hspi_ge1 : 1 ≤ √π := by
      rw [Real.le_sqrt zero_le_one hpi.le]; linarith [Real.pi_gt_three]
    rcases lt_or_gt_of_ne (show u ≠ 0 by intro h; rw [h, abs_zero] at hu1; linarith) with hun | hup
    · -- `u < -1`: let `y = -u > 1`
      set y : ℝ := -u
      have hy1 : 1 < y := by dsimp [y]; rw [abs_of_neg hun] at hu1; exact hu1
      have hy0 : 0 < y := by linarith
      have hu_eq : u = -y := by dsimp [y]; ring
      have hAi := airyAi_neg_asymptotic hy0
      have hBi := airyBi_neg_asymptotic hy0
      have hAi' := airyAi'_neg_asymptotic hy0
      have hBi' := airyBiDeriv_neg_asymptotic hy0
      have hy_m14 : y ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by norm_num)
      have hy_m74 : y ^ (-(7 / 4 : ℝ)) ≤ y ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hy1.le (by norm_num)
      have hy_m54 : y ^ (-(5 / 4 : ℝ)) ≤ y ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hy1.le (by norm_num)
      have hinv_spi : 1 / √π ≤ 1 := by rw [div_le_one (Real.sqrt_pos.mpr hpi)]; exact hspi_ge1
      have hAi_bd : |airyAi (-y)| ≤ 2 * y ^ (-(1 / 4 : ℝ)) := by
        have hcos : |Real.cos (2 / 3 * y ^ (3 / 2 : ℝ) - π / 4)| ≤ 1 := Real.abs_cos_le_one _
        have hterm : |1 / √π * y ^ (-(1 / 4 : ℝ)) * Real.cos (2 / 3 * y ^ (3 / 2 : ℝ) - π / 4)| ≤
            y ^ (-(1 / 4 : ℝ)) := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / √π), abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
          calc 1 / √π * y ^ (-(1 / 4 : ℝ)) * |Real.cos _| ≤ 1 * y ^ (-(1 / 4 : ℝ)) * 1 := by gcongr
            _ = y ^ (-(1 / 4 : ℝ)) := by ring
        have h3 := abs_sub_abs_le_abs_sub (airyAi (-y))
          (1 / √π * y ^ (-(1 / 4 : ℝ)) * Real.cos (2 / 3 * y ^ (3 / 2 : ℝ) - π / 4))
        linarith [Real.rpow_pos_of_pos hy0 (-(1 / 4 : ℝ))]
      have hBi_bd : |airyBi (-y)| ≤ 2 * y ^ (-(1 / 4 : ℝ)) := by
        have hsin : |Real.sin (2 / 3 * y ^ (3 / 2 : ℝ) - π / 4)| ≤ 1 := Real.abs_sin_le_one _
        have hterm : |-(1 / √π * y ^ (-(1 / 4 : ℝ)) * Real.sin (2 / 3 * y ^ (3 / 2 : ℝ) - π / 4))| ≤
            y ^ (-(1 / 4 : ℝ)) := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / √π), abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
          calc 1 / √π * y ^ (-(1 / 4 : ℝ)) * |Real.sin _| ≤ 1 * y ^ (-(1 / 4 : ℝ)) * 1 := by gcongr
            _ = y ^ (-(1 / 4 : ℝ)) := by ring
        have h3 := abs_sub_abs_le_abs_sub (airyBi (-y))
          (-(1 / √π * y ^ (-(1 / 4 : ℝ)) * Real.sin (2 / 3 * y ^ (3 / 2 : ℝ) - π / 4)))
        rw [sub_neg_eq_add] at h3
        linarith [Real.rpow_pos_of_pos hy0 (-(1 / 4 : ℝ))]
      have hAi'_bd : |airyAi' (-y)| ≤ 2 * y ^ (1 / 4 : ℝ) := by
        have hsin : |Real.sin (2 / 3 * y ^ (3 / 2 : ℝ) - π / 4)| ≤ 1 := Real.abs_sin_le_one _
        have hterm : |1 / √π * y ^ (1 / 4 : ℝ) * Real.sin (2 / 3 * y ^ (3 / 2 : ℝ) - π / 4)| ≤
            y ^ (1 / 4 : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / √π), abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
          calc 1 / √π * y ^ (1 / 4 : ℝ) * |Real.sin _| ≤ 1 * y ^ (1 / 4 : ℝ) * 1 := by gcongr
            _ = y ^ (1 / 4 : ℝ) := by ring
        have h3 := abs_sub_abs_le_abs_sub (airyAi' (-y))
          (1 / √π * y ^ (1 / 4 : ℝ) * Real.sin (2 / 3 * y ^ (3 / 2 : ℝ) - π / 4))
        linarith [Real.rpow_pos_of_pos hy0 (1 / 4 : ℝ)]
      have hBi'_bd : |airyBiDeriv (-y)| ≤ 2 * y ^ (1 / 4 : ℝ) := by
        have hcos : |Real.cos (2 / 3 * y ^ (3 / 2 : ℝ) - π / 4)| ≤ 1 := Real.abs_cos_le_one _
        have hterm : |1 / √π * y ^ (1 / 4 : ℝ) * Real.cos (2 / 3 * y ^ (3 / 2 : ℝ) - π / 4)| ≤
            y ^ (1 / 4 : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / √π), abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
          calc 1 / √π * y ^ (1 / 4 : ℝ) * |Real.cos _| ≤ 1 * y ^ (1 / 4 : ℝ) * 1 := by gcongr
            _ = y ^ (1 / 4 : ℝ) := by ring
        have h3 := abs_sub_abs_le_abs_sub (airyBiDeriv (-y))
          (1 / √π * y ^ (1 / 4 : ℝ) * Real.cos (2 / 3 * y ^ (3 / 2 : ℝ) - π / 4))
        linarith [Real.rpow_pos_of_pos hy0 (1 / 4 : ℝ)]
      have hp1 : y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) = y ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hy0]; norm_num
      have hp2 : y * (y ^ (-(1 / 4 : ℝ)) * y ^ (-(1 / 4 : ℝ))) = y ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hy0]
        conv_lhs => lhs; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy0]; norm_num
      unfold fsKp; rw [hu_eq, abs_mul, abs_neg, abs_of_pos hpi]
      have htri : |2 * airyAi' (-y) * airyBiDeriv (-y) + 2 * (-y) * airyAi (-y) * airyBi (-y)| ≤
          16 * y ^ (1 / 2 : ℝ) := by
        calc |2 * airyAi' (-y) * airyBiDeriv (-y) + 2 * (-y) * airyAi (-y) * airyBi (-y)|
            ≤ |2 * airyAi' (-y) * airyBiDeriv (-y)| + |2 * (-y) * airyAi (-y) * airyBi (-y)| := abs_add_le _ _
          _ = 2 * |airyAi' (-y)| * |airyBiDeriv (-y)| + 2 * y * |airyAi (-y)| * |airyBi (-y)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_neg, abs_of_pos hy0]
          _ ≤ 2 * (2 * y ^ (1 / 4 : ℝ)) * (2 * y ^ (1 / 4 : ℝ)) +
                2 * y * (2 * y ^ (-(1 / 4 : ℝ))) * (2 * y ^ (-(1 / 4 : ℝ))) := by gcongr
          _ = 8 * (y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ)) + 8 * (y * (y ^ (-(1 / 4 : ℝ)) * y ^ (-(1 / 4 : ℝ)))) := by ring
          _ = 16 * y ^ (1 / 2 : ℝ) := by rw [hp1, hp2]; ring
      have hC_ge : 20 * π ≤ C_Kp := le_max_right _ _
      have habs_u : |-y| = y := by rw [abs_neg, abs_of_pos hy0]
      rw [habs_u]
      calc π * |2 * airyAi' (-y) * airyBiDeriv (-y) + 2 * (-y) * airyAi (-y) * airyBi (-y)|
          ≤ π * (16 * y ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left htri hpi.le
        _ ≤ C_Kp * (1 + y ^ (1 / 2 : ℝ)) := by nlinarith [Real.rpow_pos_of_pos hy0 (1 / 2 : ℝ)]
    · -- `1 < u`
      have hu1' : 1 < u := by rwa [abs_of_pos hup] at hu1
      have hAi := airyAi_abs_le hup
      have hAi' := airyAi'_abs_le hup
      have hBi := airyBi_pos_asymptotic hup
      have hBi' := airyBiDeriv_pos_asymptotic hup
      set E : ℝ := Real.exp (2 / 3 * u ^ (3 / 2 : ℝ))
      have hE_pos : 0 < E := Real.exp_pos _
      have hE_inv : Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) * E = 1 := by
        dsimp [E]; rw [Real.exp_neg, inv_mul_cancel₀ hE_pos.ne']
      have hu_m74 : u ^ (-(7 / 4 : ℝ)) ≤ u ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hu1'.le (by norm_num)
      have hu_m54 : u ^ (-(5 / 4 : ℝ)) ≤ u ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hu1'.le (by norm_num)
      have hinv_spi : 1 / √π ≤ 1 := by rw [div_le_one (Real.sqrt_pos.mpr hpi)]; exact hspi_ge1
      have hBi_bd : |airyBi u| ≤ 2 * u ^ (-(1 / 4 : ℝ)) * E := by
        have h1 := abs_sub_abs_le_abs_sub (airyBi u) (1 / √π * u ^ (-(1 / 4 : ℝ)) * E)
        rw [abs_of_nonneg (by positivity : 0 ≤ 1 / √π * u ^ (-(1 / 4 : ℝ)) * E)] at h1
        have h2 : 1 / √π * u ^ (-(1 / 4 : ℝ)) * E ≤ u ^ (-(1 / 4 : ℝ)) * E := by
          calc _ ≤ 1 * u ^ (-(1 / 4 : ℝ)) * E := by gcongr
            _ = _ := by ring
        have h3 : (4 / 5 : ℝ) * u ^ (-(7 / 4 : ℝ)) * E ≤ u ^ (-(1 / 4 : ℝ)) * E := by
          have := mul_le_mul_of_nonneg_right hu_m74 hE_pos.le
          have : 0 ≤ u ^ (-(1 / 4 : ℝ)) * E := by positivity
          linarith
        linarith
      have hBi'_bd : |airyBiDeriv u| ≤ 3 * u ^ (1 / 4 : ℝ) * E := by
        have h1 := abs_sub_abs_le_abs_sub (airyBiDeriv u) (1 / √π * u ^ (1 / 4 : ℝ) * E)
        rw [abs_of_nonneg (by positivity : 0 ≤ 1 / √π * u ^ (1 / 4 : ℝ) * E)] at h1
        have h2 : 1 / √π * u ^ (1 / 4 : ℝ) * E ≤ u ^ (1 / 4 : ℝ) * E := by
          calc _ ≤ 1 * u ^ (1 / 4 : ℝ) * E := by gcongr
            _ = _ := by ring
        have h3 : (7 / 4 : ℝ) * u ^ (-(5 / 4 : ℝ)) * E ≤ 2 * u ^ (1 / 4 : ℝ) * E := by
          have := mul_le_mul_of_nonneg_right hu_m54 hE_pos.le
          have : 0 ≤ u ^ (1 / 4 : ℝ) * E := by positivity
          linarith
        linarith
      have hAi_bd : |airyAi u| ≤ u ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) := by
        have h1 : 1 / (2 * √π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have h2 := hAi
        rw [show -(2 / 3 : ℝ) * u ^ (3 / 2 : ℝ) = -(2 / 3 * u ^ (3 / 2 : ℝ)) by ring] at h2
        calc |airyAi u| ≤ 1 / (2 * √π) * u ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) := h2
          _ ≤ 1 * u ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) := by gcongr
          _ = _ := by ring
      have hAi'_bd : |airyAi' u| ≤ 2 * u ^ (1 / 4 : ℝ) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) := by
        have h2 := hAi'
        rw [show -(2 / 3 : ℝ) * u ^ (3 / 2 : ℝ) = -(2 / 3 * u ^ (3 / 2 : ℝ)) by ring] at h2
        have hsqrt_le : √π ≤ 2 * π := by
          have : √π ≤ π := by rw [Real.sqrt_le_left hpi.le]; nlinarith [Real.pi_gt_three]
          linarith
        have hu_m12 : u ^ (-(1 / 2 : ℝ)) ≤ u ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hu1'.le (by norm_num)
        have hcoeff : 1 / (2 * π) * (√π * u ^ (1 / 4 : ℝ) + u ^ (-(1 / 2 : ℝ))) ≤ 2 * u ^ (1 / 4 : ℝ) := by
          have hpi2 : 0 < 2 * π := by positivity
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpi2]
          have h1 : √π * u ^ (1 / 4 : ℝ) ≤ (2 * π) * u ^ (1 / 4 : ℝ) := by gcongr
          have h2' : u ^ (-(1 / 2 : ℝ)) ≤ (2 * π) * u ^ (1 / 4 : ℝ) := by
            have : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
            calc u ^ (-(1 / 2 : ℝ)) ≤ 1 * u ^ (1 / 4 : ℝ) := by linarith
              _ ≤ (2 * π) * u ^ (1 / 4 : ℝ) := by gcongr
          linarith
        calc |airyAi' u| ≤ 1 / (2 * π) * (√π * u ^ (1 / 4 : ℝ) + u ^ (-(1 / 2 : ℝ))) *
              Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) := h2
          _ ≤ 2 * u ^ (1 / 4 : ℝ) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) := by gcongr
      have hp1 : u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = u ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hup]; norm_num
      have hp2 : u * (u ^ (-(1 / 4 : ℝ)) * u ^ (-(1 / 4 : ℝ))) = u ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hup]
        conv_lhs => lhs; rw [← Real.rpow_one u]
        rw [← Real.rpow_add hup]; norm_num
      unfold fsKp; rw [abs_mul, abs_neg, abs_of_pos hpi, abs_of_pos hup]
      have htri : |2 * airyAi' u * airyBiDeriv u + 2 * u * airyAi u * airyBi u| ≤ 16 * u ^ (1 / 2 : ℝ) := by
        have h1 : |2 * airyAi' u * airyBiDeriv u| ≤ 12 * u ^ (1 / 2 : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
          calc 2 * |airyAi' u| * |airyBiDeriv u|
              ≤ 2 * (2 * u ^ (1 / 4 : ℝ) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ)))) * (3 * u ^ (1 / 4 : ℝ) * E) := by
                have hA0 : 0 ≤ 2 * u ^ (1 / 4 : ℝ) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) := by positivity
                exact mul_le_mul (mul_le_mul_of_nonneg_left hAi'_bd zero_le_two) hBi'_bd (abs_nonneg _) (by positivity)
            _ = 12 * (u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ)) * (Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) * E) := by ring
            _ = 12 * u ^ (1 / 2 : ℝ) := by rw [hp1, hE_inv]; ring
        have h2 : |2 * u * airyAi u * airyBi u| ≤ 4 * u ^ (1 / 2 : ℝ) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hup]
          calc 2 * u * |airyAi u| * |airyBi u|
              ≤ 2 * u * (u ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ)))) * (2 * u ^ (-(1 / 4 : ℝ)) * E) := by
                have h2u : 0 ≤ 2 * u := by positivity
                exact mul_le_mul (mul_le_mul_of_nonneg_left hAi_bd h2u) hBi_bd (abs_nonneg _) (by positivity)
            _ = 4 * (u * (u ^ (-(1 / 4 : ℝ)) * u ^ (-(1 / 4 : ℝ)))) * (Real.exp (-(2 / 3 * u ^ (3 / 2 : ℝ))) * E) := by ring
            _ = 4 * u ^ (1 / 2 : ℝ) := by rw [hp2, hE_inv]; ring
        linarith [abs_add_le (2 * airyAi' u * airyBiDeriv u) (2 * u * airyAi u * airyBi u)]
      have hC_ge : 20 * π ≤ C_Kp := le_max_right _ _
      calc π * |2 * airyAi' u * airyBiDeriv u + 2 * u * airyAi u * airyBi u|
          ≤ π * (16 * u ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left htri hpi.le
        _ ≤ C_Kp * (1 + u ^ (1 / 2 : ℝ)) := by nlinarith [Real.rpow_pos_of_pos hup (1 / 2 : ℝ)]

/-- **Coarse half-cubic approximation (`fsOpCh` → `fsK`)**: combining `fs_aux (gwHalfCubic prob hw)`
with `gwHalfCubic_CnStar_TnStar_bounds` gives `|fsOpCh (fsChain ...) u (d.B c a (lam * ·)) - fsK u| ≤ C * c^{-2/3}`
uniformly on `|a| < d.rAShrunk`. -/
theorem gwHalfCubic_fsOpCh_approx (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∃ C_cfu : ℝ, 0 ≤ C_cfu ∧
      ∀ {c a : ℝ}, (gwHalfCubic prob hw).n₀ ≤ c → |a| < (gwHalfCubic prob hw).rAShrunk →
        let d := gwHalfCubic prob hw
        let lam := c ^ (-(1 / 3 : ℝ))
        let R_c := d.s₁ / lam
        let R₀ := HalfCubicInternal.Rs d / lam
        let u := d.uReal c a
        ∀ (hR1 : 1 ≤ R_c) (hRR : R_c < R₀) (hUR : CtSd.kap * |u| ≤ R_c ^ 2 / 16),
          |fsOpCh (fsChain hR1 hRR hUR) u (fun w => d.B c a ((lam : ℂ) * w)) - fsK u| ≤
            C_cfu * c ^ (-(2 / 3 : ℝ)) := by
  let d := gwHalfCubic prob hw
  obtain ⟨_, _, C_rem, _, _, hCrem, haux⟩ := fs_aux d
  obtain ⟨C_c, C_t, hCc, hCt, hct⟩ := gwHalfCubic_CnStar_TnStar_bounds prob hw
  obtain ⟨M_K, hMK_pos, hMK⟩ := fsK_abs_le
  obtain ⟨C_Kp, hCKp_pos, hCKp⟩ := fsKp_abs_le
  set K_u : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (d.rAShrunk + d.M_ψ)
  have hKu_nn : 0 ≤ K_u := by have := d.rAShrunk_pos; have := d.hM_ψ; positivity
  set C_cfu : ℝ := C_rem + C_c * M_K + C_t * C_Kp * (1 + √K_u)
  refine ⟨C_cfu, by positivity, ?_⟩
  intro c a hc ha d' lam R_c R₀ u hR1 hRR hUR
  have hc1 : 1 ≤ c := d.n₀_ge_one.trans hc
  have hc0 : 0 < c := by linarith
  have ha_ball : (a : ℂ) ∈ ball (0 : ℂ) d.rAShrunk := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact ha
  have ha_ra : (a : ℂ) ∈ ball (0 : ℂ) d.r_a := ball_subset_ball d.rAShrunk_lt.le ha_ball
  obtain ⟨hCc_bd, hCt_bd⟩ := hct hc (a : ℂ) ha_ball
  have hfs := (haux c hc).2.2.2.2 a ha hR1 hRR hUR
  have hfsK_bd : |fsK u| ≤ M_K := hMK u
  have hu_bd : |u| ≤ K_u * c ^ (2 / 3 : ℝ) := by
    dsimp [u, HalfCubicData.uReal, HalfCubicData.aHat]
    rw [← Complex.ofReal_inv, abs_mul,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos hc0 _))]
    have hre : |((a : ℂ) + ((c⁻¹ : ℝ) : ℂ) * d.ψ c (a : ℂ)).re| ≤ d.rAShrunk + d.M_ψ := by
      calc |((a : ℂ) + ((c⁻¹ : ℝ) : ℂ) * d.ψ c (a : ℂ)).re|
          ≤ ‖(a : ℂ) + ((c⁻¹ : ℝ) : ℂ) * d.ψ c (a : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ ‖(a : ℂ)‖ + ‖((c⁻¹ : ℝ) : ℂ) * d.ψ c (a : ℂ)‖ := norm_add_le _ _
        _ ≤ d.rAShrunk + 1 * d.M_ψ := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hc0)]
            have h1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
            have h2 := d.hψ_bd c (a : ℂ) hc1 ha_ra
            gcongr
        _ = d.rAShrunk + d.M_ψ := by ring
    calc (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * |((a : ℂ) + ((c⁻¹ : ℝ) : ℂ) * d.ψ c (a : ℂ)).re|
        ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * (d.rAShrunk + d.M_ψ) := by gcongr
      _ = K_u * c ^ (2 / 3 : ℝ) := by dsimp [K_u]; ring
  have hu_sqrt : |u| ^ (1 / 2 : ℝ) ≤ √K_u * c ^ (1 / 3 : ℝ) := by
    calc |u| ^ (1 / 2 : ℝ) ≤ (K_u * c ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) hu_bd (by norm_num)
      _ = K_u ^ (1 / 2 : ℝ) * (c ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow hKu_nn (Real.rpow_nonneg hc0.le _)
      _ = √K_u * c ^ (1 / 3 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, ← Real.rpow_mul hc0.le]; norm_num
  have hfsKp_bd : |fsKp u| ≤ C_Kp * (1 + √K_u) * c ^ (1 / 3 : ℝ) := by
    have hc13_ge1 : (1 : ℝ) ≤ c ^ (1 / 3 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
    calc |fsKp u| ≤ C_Kp * (1 + |u| ^ (1 / 2 : ℝ)) := hCKp u
      _ ≤ C_Kp * (1 + √K_u * c ^ (1 / 3 : ℝ)) := by gcongr
      _ ≤ C_Kp * (1 * c ^ (1 / 3 : ℝ) + √K_u * c ^ (1 / 3 : ℝ)) := by gcongr; linarith
      _ = C_Kp * (1 + √K_u) * c ^ (1 / 3 : ℝ) := by ring
  have hc_m1_le : c⁻¹ ≤ c ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_neg_one c]
    exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have ht1 : |((d.CnStar c a).re - 1) * fsK u| ≤ C_c * M_K * c ^ (-(2 / 3 : ℝ)) := by
    rw [abs_mul]
    have hre : |(d.CnStar c a).re - 1| ≤ C_c * c⁻¹ := by
      have : (d.CnStar c a).re - 1 = (d.CnStar c a - 1).re := by simp
      rw [this]; exact (Complex.abs_re_le_norm _).trans hCc_bd
    calc |(d.CnStar c a).re - 1| * |fsK u| ≤ (C_c * c⁻¹) * M_K := by gcongr
      _ = C_c * M_K * c⁻¹ := by ring
      _ ≤ C_c * M_K * c ^ (-(2 / 3 : ℝ)) := by gcongr
  have ht2 : |c ^ (-(1 / 3 : ℝ)) * (d.TnStar c a).re * fsKp u| ≤
      C_t * C_Kp * (1 + √K_u) * c ^ (-(2 / 3 : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc0 _)]
    have hre : |(d.TnStar c a).re| ≤ C_t * c⁻¹ := (Complex.abs_re_le_norm _).trans hCt_bd
    have hprod : c ^ (-(1 / 3 : ℝ)) * c⁻¹ * c ^ (1 / 3 : ℝ) = c⁻¹ := by
      rw [mul_comm (c ^ (-(1 / 3 : ℝ))), mul_assoc, ← Real.rpow_add hc0]; norm_num
    calc c ^ (-(1 / 3 : ℝ)) * |(d.TnStar c a).re| * |fsKp u|
        ≤ c ^ (-(1 / 3 : ℝ)) * (C_t * c⁻¹) * (C_Kp * (1 + √K_u) * c ^ (1 / 3 : ℝ)) := by gcongr
      _ = C_t * C_Kp * (1 + √K_u) * (c ^ (-(1 / 3 : ℝ)) * c⁻¹ * c ^ (1 / 3 : ℝ)) := by ring
      _ = C_t * C_Kp * (1 + √K_u) * c⁻¹ := by rw [hprod]
      _ ≤ C_t * C_Kp * (1 + √K_u) * c ^ (-(2 / 3 : ℝ)) := by gcongr
  have hdecomp : fsOpCh (fsChain hR1 hRR hUR) u (fun w => d.B c a ((lam : ℂ) * w)) - fsK u =
      (fsOpCh (fsChain hR1 hRR hUR) u (fun w => d.B c a ((lam : ℂ) * w)) -
        ((d.CnStar c a).re * fsK u + c ^ (-(1 / 3 : ℝ)) * (d.TnStar c a).re * fsKp u)) +
      ((d.CnStar c a).re - 1) * fsK u +
      c ^ (-(1 / 3 : ℝ)) * (d.TnStar c a).re * fsKp u := by ring
  rw [hdecomp]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  dsimp [C_cfu]; linarith

end
end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gwHalfCubic_fsOpCh_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gwHalfCubic_fsOpCh_approx
