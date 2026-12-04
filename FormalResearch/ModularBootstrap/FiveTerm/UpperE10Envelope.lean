module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10Kernel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Phi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Fexact

/-!
# The exact even envelope in the FIVE-U tip chart (`cts:upper-vac`, `ctu:tip-kernel` (2))

The square-root chart makes the signed slit coordinate holomorphic.
An identity on positive real square-root parameters determines the outer
factor on the lobe, where the odd logarithm in the definition of
`FexactOf` cancels the corresponding odd factors.

Parametrised over `D : OuterTipDatum` and `T : TipThermalDatum D` (`tipOuterLobeNormOf`,
`tipEnvelopeOf`), proving the exact cancellation `T.thermReal (xOf y) / D.Wslit y = (1 - y²) √(1 + 6y² + y⁴)`
and the weight-independence identities `GgeoOf D T P c x = Ggeo P c x` globally on `x ≥ ξ_*`
(`GgeoOf_eq_virasoro_slit`) and across the tip including the lobe (`GgeoOf_eq_virasoro`).
The Virasoro declarations `tipOuterLobeNorm` and `tipEnvelope` are re-derived with their exact
original names and statements.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE10

open UpperE0 UpperDesign OuterStrip FormalResearch.ModularBootstrap.Upper.Ramped

/-- The elementary geometric amplitude in the physical frequency (Virasoro, `w = 1, Q(q) = (1 - q)²`). -/
noncomputable def tipThermal (x : ℂ) : ℂ :=
  (x / (xiStar : ℂ)) ^ (1 / 2 : ℂ) *
    ((1 - Complex.exp (-(4 * π * x))) / (1 - Complex.exp (-(4 * π * (xiStar : ℂ))))) ^ 2

/-- The corresponding real geometric amplitude (Virasoro). -/
noncomputable def tipThermalReal (x : ℝ) : ℝ :=
  √(x / xiStar) *
    ((1 - Real.exp (-(4 * π * x))) / (1 - Real.exp (-(4 * π * xiStar)))) ^ 2

lemma tipThermalTrace {x : ℝ} (hx : 0 < x) :
    tipThermal (x : ℂ) = (tipThermalReal x : ℂ) := by
  have hξ := xiStar_pos
  unfold tipThermal tipThermalReal
  rw [Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity),
    Complex.ofReal_div, Complex.ofReal_pow]
  push_cast
  ring_nf

lemma tipThermalAnalytic : AnalyticAt ℂ tipThermal (xiStar : ℂ) := by
  have hx := xiStar_pos
  have hξ : (xiStar : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hb : 0 < 1 - Real.exp (-(4 * π * xiStar)) := by
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))
  have hb' : (1 : ℂ) - Complex.exp (-(4 * π * (xiStar : ℂ))) ≠ 0 := by
    exact_mod_cast hb.ne'
  have hu : AnalyticAt ℂ (fun x : ℂ => x / (xiStar : ℂ)) (xiStar : ℂ) :=
    analyticAt_id.div_const
  have hs : (xiStar : ℂ) / (xiStar : ℂ) ∈ slitPlane := by rw [div_self hξ]; exact one_mem_slitPlane
  have he : AnalyticAt ℂ (fun x : ℂ => Complex.exp (-(4 * π * x))) (xiStar : ℂ) := by
    exact ((analyticAt_const.mul analyticAt_id).neg).cexp
  exact (hu.cpow analyticAt_const hs).mul
    (((analyticAt_const.sub he).div analyticAt_const hb').pow 2)

lemma tipThermalPos {x : ℝ} (hx : 0 < x) : 0 < tipThermalReal x := by
  have he : ∀ y : ℝ, 0 < y → 0 < 1 - Real.exp (-(4 * π * y)) := by
    intro y hy
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))
  unfold tipThermalReal
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hx xiStar_pos))
    (pow_pos (div_pos (he x hx) (he xiStar xiStar_pos)) _)

lemma tipThermalXiStar : tipThermalReal xiStar = 1 := by
  have hξ := xiStar_pos
  have he : Real.exp (-(4 * π * xiStar)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))
  simp only [tipThermalReal, div_self hξ.ne', Real.sqrt_one, div_self (sub_pos.mpr he).ne',
    one_pow, one_mul]

/-- Thermal prefactor paired with `D : OuterTipDatum` whose ratio with `D.Wslit` is the universal
slit geometry `(1 - y²) √(1 + 6y² + y⁴)` (`ctu:moduli`, `ctu:tip-kernel` (2)). -/
structure TipThermalDatum (D : OuterTipDatum) where
  /-- Holomorphic thermal prefactor near `x = ξ_*`. -/
  thermC : ℂ → ℂ
  /-- Positive real thermal prefactor on `(0, ∞)`. -/
  thermReal : ℝ → ℝ
  /-- Real trace `thermC (x : ℂ) = thermReal x` for `x > 0`. -/
  hTrace : ∀ {x : ℝ}, 0 < x → thermC (x : ℂ) = (thermReal x : ℂ)
  /-- Analyticity at `x = ξ_*`. -/
  hAnalytic : AnalyticAt ℂ thermC (xiStar : ℂ)
  /-- Positivity on `(0, ∞)`. -/
  hPos : ∀ {x : ℝ}, 0 < x → 0 < thermReal x
  /-- Normalisation `thermReal ξ_* = 1`. -/
  hXiStar : thermReal xiStar = 1
  /-- Slit cancellation (`ctu:moduli`): `D.Wslit y = thermReal (xOf y) / ((1 - y²) √(1 + 6y² + y⁴))`. -/
  hWslit : ∀ {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 →
    D.Wslit y = thermReal (xOf y) / ((1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4))

/-- Virasoro `TipThermalDatum` (`w = 1, Q(q) = (1 - q)²`). -/
noncomputable def virasoroTipThermalDatum : TipThermalDatum virasoroOuterTipDatum where
  thermC := tipThermal
  thermReal := tipThermalReal
  hTrace := tipThermalTrace
  hAnalytic := tipThermalAnalytic
  hPos := tipThermalPos
  hXiStar := tipThermalXiStar
  hWslit := fun _ => rfl

/-- General-outer `F_even^exact` over `D : OuterTipDatum` (`cts:shifted-langer`, `ctu:tip-kernel`). -/
noncomputable def FexactOf (D : OuterTipDatum) (P : CutoffParams) (c x : ℝ) : ℝ :=
  ‖fDelta D.Gout (delta P c) (zetaD (x : ℂ))‖ *
    Real.exp (-(3 * π * kTip * (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ) *
      UpperE0.psiDeltaOf D (delta P c) (langerTau x)))

/-- General-outer `G_geo` over `D : OuterTipDatum` and `T : TipThermalDatum D`
(`cts:upper-vac`, `ctu:tip-kernel` (2)). -/
noncomputable def GgeoOf (D : OuterTipDatum) (T : TipThermalDatum D) (P : CutoffParams) (c x : ℝ) : ℝ :=
  T.thermReal x * Real.exp (-(3 * Ks x / 2)) * FexactOf D P c x / deriv langerTau x

/-- On `x ≥ ξ_*`, `FexactOf virasoroOuterTipDatum` agrees identically with `Fexact`. -/
lemma FexactOf_virasoro_ge (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar ≤ x) :
    FexactOf virasoroOuterTipDatum P c x = Fexact P c x := by
  have hτ : 0 ≤ langerTau x := langerTau_nonneg hx
  have hmax : max (-(langerTau x)) 0 = 0 := max_eq_right (neg_nonpos.mpr hτ)
  unfold FexactOf Fexact
  rw [hmax, Real.zero_rpow (by norm_num)]
  simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
  rfl

/-- On `x ≥ ξ_*`, `GgeoOf virasoroOuterTipDatum virasoroTipThermalDatum` agrees identically with `Ggeo`. -/
lemma GgeoOf_virasoro_ge (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar ≤ x) :
    GgeoOf virasoroOuterTipDatum virasoroTipThermalDatum P c x = Ggeo P c x := by
  unfold GgeoOf Ggeo
  rw [FexactOf_virasoro_ge P c hx]
  rfl

/-- Exact slit-weight cancellation (`ctu:moduli`, `ctu:tip-kernel` (2)): the ratio
`T.thermReal (xOf y) / D.Wslit y` equals the universal geometric factor `(1 - y²) √(1 + 6y² + y⁴)`. -/
theorem tipThermal_div_Wslit_eq (D : OuterTipDatum) (T : TipThermalDatum D)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    T.thermReal (xOf y) / D.Wslit y = (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4) := by
  have hT : 0 < T.thermReal (xOf y) := T.hPos (xOf_pos hy)
  have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h2 : 0 < √(1 + 6 * y ^ 2 + y ^ 4) := Real.sqrt_pos.mpr (by positivity)
  rw [T.hWslit hy]
  field_simp [hT.ne', h1.ne', h2.ne']

/-- The signed square of the slit coordinate. -/
noncomputable def tipSlitSquare (t : ℂ) : ℂ := t * psiBase.Y0 t

private noncomputable def tipSlitRoot (s : ℂ) : ℂ :=
  Complex.I * s * (psiBase.Y0 (s ^ 2)) ^ (1 / 2 : ℂ)

private noncomputable def tipSlitWOf (D : OuterTipDatum) (T : TipThermalDatum D) (t : ℂ) : ℂ :=
  T.thermC (tipChartX t) /
    ((1 - tipSlitSquare t) * (1 + 6 * tipSlitSquare t + tipSlitSquare t ^ 2) ^ (1 / 2 : ℂ))

private lemma tipSlitWOfReal (D : OuterTipDatum) (T : TipThermalDatum D) {x : ℝ} {t : ℝ} (hx : 0 < x)
    (hX : tipChartX (t : ℂ) = (x : ℂ))
    (ht : |t| < psiBase.rY) (hq : 0 ≤ 1 + 6 * (t * Yr t) + (t * Yr t) ^ 2) :
    tipSlitWOf D T (t : ℂ) =
      ((T.thermReal x / ((1 - t * Yr t) * √(1 + 6 * (t * Yr t) + (t * Yr t) ^ 2)) : ℝ) : ℂ) := by
  unfold tipSlitWOf tipSlitSquare
  rw [hX, T.hTrace hx, Y0_real ht, Real.sqrt_eq_rpow, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_cpow hq]
  push_cast
  ring_nf

private lemma tipSlitRootReal {s : ℝ} (hs : |s ^ 2| < psiBase.rY) :
    tipSlitRoot (s : ℂ) = Complex.I * ((s * √(Yr (s ^ 2)) : ℝ) : ℂ) := by
  unfold tipSlitRoot
  rw [← Complex.ofReal_pow, Y0_real hs, Real.sqrt_eq_rpow,
    Complex.ofReal_mul, Complex.ofReal_cpow (Yr_pos hs).le, mul_assoc]
  norm_num

private lemma ToutOf_real (D : OuterTipDatum) {w : ℝ} (hw : |w| < D.rTout) :
    D.Tout (w : ℂ) = ((D.Tout (w : ℂ)).re : ℂ) := by
  have hmem : (w : ℂ) ∈ ball (0 : ℂ) D.rTout := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hw
  have h := D.toutPack.hTout_conj (w : ℂ) hmem
  rw [Complex.conj_ofReal] at h
  have him : (D.Tout (w : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp h.symm
  apply Complex.ext <;> simp [him]

private lemma gout_zeroOf (D : OuterTipDatum) : D.Gout 0 = 1 := by
  have h0 : (0 : ℂ) ∈ closure halfDisc := mem_closure_halfDisc (by simp) (by simp)
  have hnorm : ‖(0 : ℂ)‖ < D.ρLog := by simpa only [norm_zero] using D.hρLog_pos
  rw [D.hlogG_exp 0 h0 hnorm, D.hlogG_0, Complex.exp_zero]

private lemma WslitOf_pos (D : OuterTipDatum) (T : TipThermalDatum D) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < D.Wslit y := by
  rw [T.hWslit hy]
  have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h2 : 0 < √(1 + 6 * y ^ 2 + y ^ 4) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos (T.hPos (xOf_pos hy)) (mul_pos h1 h2)

private lemma fDelta_slit_normOf (D : OuterTipDatum) (T : TipThermalDatum D) {δ y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    ‖fDelta D.Gout δ (Complex.I * (y : ℂ))‖ =
      (1 - y ^ 2) / D.Wslit y * ((1 + y ^ 2) / (1 + (1 - δ) ^ 2 * y ^ 2)) ^ (1 / 4 : ℝ) := by
  have hW : 0 < D.Wslit y := WslitOf_pos D T hy
  have hYp : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hMp : 0 < ((1 + y ^ 2) / (1 + (1 - δ) ^ 2 * y ^ 2)) ^ (1 / 4 : ℝ) := by positivity
  have hGn : ‖D.Gout (Complex.I * (y : ℂ))‖ = D.Wslit y := by
    rw [D.gout_polar y hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW,
      Complex.norm_exp]
    simp
  have hmn : ‖mEps δ (Complex.I * (y : ℂ))‖ =
      ((1 + y ^ 2) / (1 + (1 - δ) ^ 2 * y ^ 2)) ^ (1 / 4 : ℝ) := by
    rw [mEps_slit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMp, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, Real.exp_zero, mul_one]
  have h1y : ‖(1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2‖ = 1 - y ^ 2 := by
    rw [show (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 = ((1 - y ^ 2 : ℝ) : ℂ) by
      rw [mul_pow, Complex.I_sq]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hYp]
  unfold fDelta fStar
  rw [norm_mul, norm_div, hmn, h1y, hGn]
  ring

private lemma tipOuterHolomorphicOf (D : OuterTipDatum) (T : TipThermalDatum D) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s ∈ ball (0 : ℂ) ρ, ‖tipSlitRoot s‖ < 1 / 4 ∧
        (tipSlitRoot s ∈ closure halfDisc → D.Gout (tipSlitRoot s) =
          tipSlitWOf D T (s ^ 2) * Complex.exp (tipSlitRoot s * D.Tout (tipSlitSquare (s ^ 2)))) := by
  obtain ⟨r, hr, hrY, hXd, hX0, hX, hQ⟩ := tipChart
  let Gl : ℂ → ℂ := fun z => Complex.exp (D.logG z)
  let rG : ℝ := min D.ρLog (1 / 4)
  have hrG : 0 < rG := lt_min D.hρLog_pos (by norm_num)
  have hrG4 : rG ≤ 1 / 4 := min_le_right _ _
  have hg : DifferentiableOn ℂ Gl (ball (0 : ℂ) rG) :=
    (D.hlogG_diff.mono (ball_subset_ball (min_le_left _ _))).cexp
  have hGl : ∀ z ∈ closure halfDisc, ‖z‖ < rG → D.Gout z = Gl z := fun z hc hz =>
    D.hlogG_exp z hc (hz.trans_le (min_le_left _ _))
  have hY : 0 < slitY := by unfold slitY; positivity
  have hYa : AnalyticAt ℂ psiBase.Y0 0 :=
    psiBase.hY0_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self psiBase.hrY_pos))
  have hQa : AnalyticAt ℂ tipSlitSquare 0 := analyticAt_id.mul hYa
  have hQ0 : tipSlitSquare 0 = 0 := zero_mul _
  have hXa := hXd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hWa : AnalyticAt ℂ (tipSlitWOf D T) 0 := by
    have haa : AnalyticAt ℂ (fun t => 1 + 6 * tipSlitSquare t + tipSlitSquare t ^ 2) 0 :=
      (analyticAt_const.add (analyticAt_const.mul hQa)).add (hQa.pow 2)
    have hsp : 1 + 6 * tipSlitSquare 0 + tipSlitSquare 0 ^ 2 ∈ slitPlane := by
      simp only [hQ0, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      exact one_mem_slitPlane
    refine (T.hAnalytic.comp_of_eq hXa hX0).div
      ((analyticAt_const.sub hQa).mul (haa.cpow analyticAt_const hsp)) ?_
    simp only [hQ0, sub_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
      Complex.one_cpow, mul_one]
    exact one_ne_zero
  have hza : AnalyticAt ℂ tipSlitRoot 0 := by
    have hYc := hYa.comp_of_eq (analyticAt_id.pow 2) (by norm_num : (0 : ℂ) ^ 2 = 0)
    refine (analyticAt_const.mul analyticAt_id).mul (hYc.cpow analyticAt_const ?_)
    change psiBase.Y0 ((0 : ℂ) ^ 2) ∈ slitPlane
    simp only [zero_pow (by decide : 2 ≠ 0), psiBase.hY0_0]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa only [ofReal_re] using hY))
  have hz0 : tipSlitRoot 0 = 0 := by simp only [tipSlitRoot, mul_zero, zero_mul]
  have hGa : AnalyticAt ℂ (fun s => Gl (tipSlitRoot s)) 0 :=
    (hg.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hrG))).comp_of_eq hza hz0
  have hTa : AnalyticAt ℂ D.Tout 0 :=
    D.toutPack.hTout_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self D.toutPack.hrTout_pos))
  have hqa : AnalyticAt ℂ (fun s : ℂ => tipSlitSquare (s ^ 2)) 0 :=
    hQa.comp_of_eq (analyticAt_id.pow 2) (by norm_num : (0 : ℂ) ^ 2 = 0)
  have hFa : AnalyticAt ℂ (fun s => tipSlitWOf D T (s ^ 2) *
      Complex.exp (tipSlitRoot s * D.Tout (tipSlitSquare (s ^ 2)))) 0 :=
    (hWa.comp_of_eq (analyticAt_id.pow 2) (by norm_num : (0 : ℂ) ^ 2 = 0)).mul
      (hza.mul (hTa.comp_of_eq hqa (by simpa only [zero_pow (by decide : 2 ≠ 0)] using hQ0))).cexp
  have htz : ∀ᶠ s : ℂ in 𝓝 0, s ^ 2 ∈ ball (0 : ℂ) r := by
    have hc : ContinuousAt (fun s : ℂ => s ^ 2) 0 := (continuous_id.pow 2).continuousAt
    have h0 : (0 : ℂ) ^ 2 ∈ ball (0 : ℂ) r := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using mem_ball_self (x := (0 : ℂ)) hr
    exact hc.eventually (isOpen_ball.mem_nhds h0)
  have hzsmall : ∀ᶠ s : ℂ in 𝓝 0, ‖tipSlitRoot s‖ < min rG D.yTout := by
    have h : ‖tipSlitRoot 0‖ < min rG D.yTout := by
      rw [hz0, norm_zero]
      exact lt_min hrG D.toutPack.hyTout_pos
    exact hza.continuousAt.norm.eventually (gt_mem_nhds h)
  have hfreq : ∃ᶠ s : ℂ in 𝓝[≠] (0 : ℂ),
      Gl (tipSlitRoot s) =
        tipSlitWOf D T (s ^ 2) * Complex.exp (tipSlitRoot s * D.Tout (tipSlitSquare (s ^ 2))) := by
    have htend : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using ne_of_gt hs
    refine htend.frequently ?_
    apply Filter.Eventually.frequently
    have he : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
        (s : ℂ) ^ 2 ∈ ball (0 : ℂ) r ∧ ‖tipSlitRoot (s : ℂ)‖ < min rG D.yTout :=
      ((Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually
        (htz.and hzsmall)
    filter_upwards [he, self_mem_nhdsWithin] with s hs hs0
    have hspos : 0 < s := hs0
    let t := s ^ 2
    have ht0 : 0 < t := pow_pos hspos _
    have ht : t < r := by
      change s ^ 2 < r
      simpa only [← Complex.ofReal_pow, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (pow_pos hspos 2)] using hs.1
    have htY : |t| < psiBase.rY := by rw [abs_of_pos ht0]; exact ht.trans_le hrY
    let x := xiStar + (psiBase.rC (t : ℂ)).re
    obtain ⟨hxδ, -, -, hxτ, -, -⟩ := psiBase.hY0_band t ht0 (ht.trans_le hrY)
    have hx : xiStar < x := by dsimp only [x]; linarith only [hxδ]
    have hx0 := xiStar_pos.trans hx
    have hxτ' : langerTau x = t := (langerTau_eq_tauPhase hx.le).trans hxτ
    have hxabs : |langerTau x| < r := by rwa [hxτ', abs_of_pos ht0]
    have hXC : tipChartX (t : ℂ) = (x : ℂ) := by
      rw [← hxτ']; exact (hX x hx0 hxabs).1
    have hQx := tipSlitSquareReal (hX x hx0 hxabs).1
      (hQ _ (by rw [hxτ', Complex.ofReal_pow]; exact hs.1)) (hxabs.trans_le hrY)
    have hyq : yOfX x ^ 2 = t * Yr t := by
      rw [UpperE1.yOfX_sq_eq hx.le, ← hxτ']
      exact hQx
    have hy := yOfX_mem hx
    have hyEq : s * √(Yr t) = yOfX x := by
      apply (sq_eq_sq₀ (mul_nonneg hspos.le (Real.sqrt_nonneg _)) hy.1.le).mp
      rw [mul_pow, Real.sq_sqrt (Yr_pos htY).le, hyq]
    have hz : tipSlitRoot (s : ℂ) = Complex.I * (yOfX x : ℂ) := by
      rw [tipSlitRootReal htY, hyEq]
    have hyS : yOfX x < min rG D.yTout := by
      simpa only [hz, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hy.1] using hs.2
    have hWC : tipSlitWOf D T (t : ℂ) = (D.Wslit (yOfX x) : ℂ) := by
      have hYr := Yr_pos htY
      have hp : 0 ≤ 1 + 6 * (t * Yr t) + (t * Yr t) ^ 2 := by positivity
      rw [tipSlitWOfReal D T hx0 hXC htY hp, ← hyq, T.hWslit hy, UpperE8.xOf_yOfX hx,
        show (yOfX x ^ 2) ^ 2 = yOfX x ^ 4 by ring]
    have hTout : D.Tout ((yOfX x ^ 2 : ℝ) : ℂ) =
        (((D.Tout ((yOfX x ^ 2 : ℝ) : ℂ)).re : ℝ) : ℂ) := by
      apply ToutOf_real D
      rw [abs_of_nonneg (sq_nonneg _)]
      have hsq : (yOfX x) ^ 2 < D.yTout ^ 2 :=
        pow_lt_pow_left₀ (hyS.trans_le (min_le_right _ _)) hy.1.le (by decide)
      linarith only [hsq, D.toutPack.hy2_le, D.toutPack.hrTout_pos]
    have hp := (D.toutPack.hTout_real (yOfX x) hy.1 (hyS.trans_le (min_le_right _ _))).1
    have hphase : tipSlitRoot (s : ℂ) * D.Tout (tipSlitSquare ((s : ℂ) ^ 2)) =
        Complex.I * (D.thetaOut (yOfX x) : ℂ) := by
      rw [hz, ← Complex.ofReal_pow, tipSlitSquare, Y0_real htY, ← Complex.ofReal_mul, ← hyq, hTout,
        mul_assoc, ← Complex.ofReal_mul, hp]
    rw [hphase, ← Complex.ofReal_pow, hWC, hz,
      ← hGl _ (slit_mem_diff hy).1 (by
        simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hy.1] using hyS.trans_le (min_le_left _ _)),
      D.gout_polar (yOfX x) hy]
    rfl
  obtain ⟨ρ, hρ, hEq⟩ := Metric.eventually_nhds_iff_ball.mp
    (((hGa.frequently_eq_iff_eventually_eq hFa).mp hfreq).and hzsmall)
  refine ⟨ρ, hρ, fun s hs => ?_⟩
  obtain ⟨he, hsmall⟩ := hEq s hs
  have hsmall' := hsmall.trans_le (min_le_left _ _)
  exact ⟨hsmall'.trans_le hrG4, fun hc => (hGl _ hc hsmall').trans he⟩

/-- The modulus of the outer factor below the tip, with its exact odd part, over `D : OuterTipDatum`
and `T : TipThermalDatum D` (`ctu:tip-kernel` (2)). -/
theorem tipOuterLobeNormOf (D : OuterTipDatum) (T : TipThermalDatum D) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, 0 < x → x < xiStar → |langerTau x| < r →
      let t := langerTau x
      let q := t * Yr t
      let u := zetaDReal x
      0 ≤ u ∧ u < 1 / 4 ∧ q = -u ^ 2 ∧
        ‖D.Gout (u : ℂ)‖ =
          T.thermReal x / ((1 - q) * √(1 + 6 * q + q ^ 2)) *
            Real.exp (u * (D.Tout (q : ℂ)).re) := by
  obtain ⟨ρ, hρ, hO⟩ := tipOuterHolomorphicOf D T
  obtain ⟨r, hr, hrY, -, -, hX, hQ⟩ := tipChart
  refine ⟨min r (ρ ^ 2), lt_min hr (pow_pos hρ _), fun x hx hxs ht => ?_⟩
  dsimp only
  let t := langerTau x
  let q := t * Yr t
  let u := zetaDReal x
  have ht0 : t < 0 := by
    have h := langerTau_strictMonoOn (mem_Ioi.mpr hx) (mem_Ioi.mpr xiStar_pos) hxs
    rwa [langerTau_xiStar] at h
  have ht' : |t| < r := ht.trans_le (min_le_left _ _)
  have htY := ht'.trans_le hrY
  have hz : (t : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact ht'
  have hQx := tipSlitSquareReal (hX x hx ht').1 (hQ _ hz) htY
  have hu : u = √(-q) := by
    unfold u zetaDReal
    congr 1
    change _ = -(langerTau x * Yr (langerTau x))
    rw [← hQx, ← neg_div, add_comm (√2 : ℝ), neg_sub]
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.sqrt_nonneg _
  have hqneg : q < 0 := mul_neg_of_neg_of_pos ht0 (Yr_pos htY)
  have huq : q = -u ^ 2 := by
    rw [hu, Real.sq_sqrt (neg_nonneg.mpr hqneg.le), neg_neg]
  set s : ℂ := -Complex.I * (√(-t) : ℂ) with hsdef
  have hs2 : s ^ 2 = (t : ℂ) := by
    have ht2 : ((√(-t) : ℝ) : ℂ) ^ 2 = -(t : ℂ) := by
      exact_mod_cast Real.sq_sqrt (neg_nonneg.mpr ht0.le)
    rw [hsdef, mul_pow, neg_sq, Complex.I_sq, ht2]
    ring
  have hs : s ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, hsdef, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sqrt_lt' hρ, ← abs_of_neg ht0]
    exact ht.trans_le (min_le_right _ _)
  have hroot : tipSlitRoot s = (u : ℂ) := by
    unfold tipSlitRoot
    rw [hs2, Y0_real htY, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (Yr_pos htY).le, ← Real.sqrt_eq_rpow, hu]
    rw [show Complex.I * s = (√(-t) : ℂ) by
      rw [hsdef, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]]
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (neg_nonneg.mpr ht0.le)]
    congr 2
    dsimp only [q]
    ring
  obtain ⟨hsmall, hG⟩ := hO s hs
  have hsmall' : u < 1 / 4 := by
    simpa only [hroot, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0] using hsmall
  have hcls : tipSlitRoot s ∈ closure halfDisc := by
    rw [hroot]
    apply mem_closure_halfDisc
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
      linarith only [hsmall']
    · simpa only [Complex.ofReal_re] using hu0
  have hpoly : 0 < 1 + 6 * q + q ^ 2 := by
    rw [huq]
    have hu2 : u * u ≤ (1 / 4) * (1 / 4 : ℝ) :=
      mul_le_mul hsmall'.le hsmall'.le hu0 (by norm_num)
    nlinarith only [hu2, sq_nonneg (-u ^ 2)]
  have hQpos : 0 < 1 - q := by linarith only [hqneg]
  have hWpos : 0 < T.thermReal x / ((1 - q) * √(1 + 6 * q + q ^ 2)) :=
    div_pos (T.hPos hx) (mul_pos hQpos (Real.sqrt_pos.mpr hpoly))
  have hform := hG hcls
  rw [hroot, hs2, tipSlitWOfReal D T hx (hX x hx ht').1 htY hpoly.le] at hform
  have hqC : tipSlitSquare (t : ℂ) = (q : ℂ) := by
    rw [tipSlitSquare, Y0_real htY, ← Complex.ofReal_mul]
  rw [hqC] at hform
  refine ⟨hu0, hsmall', huq, ?_⟩
  rw [hform, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWpos, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The modulus of the outer factor below the tip, with its exact odd part (Virasoro specialization,
re-derived from `tipOuterLobeNormOf virasoroOuterTipDatum virasoroTipThermalDatum`). -/
theorem tipOuterLobeNorm :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, 0 < x → x < xiStar → |langerTau x| < r →
      let t := langerTau x
      let q := t * Yr t
      let u := zetaDReal x
      0 ≤ u ∧ u < 1 / 4 ∧ q = -u ^ 2 ∧
        ‖Gout (u : ℂ)‖ =
          tipThermalReal x / ((1 - q) * √(1 + 6 * q + q ^ 2)) *
            Real.exp (u * (psiBase.Tout (q : ℂ)).re) := by
  obtain ⟨r, hr, hL⟩ := tipOuterLobeNormOf virasoroOuterTipDatum virasoroTipThermalDatum
  set rT : ℝ := min virasoroOuterTipDatum.rTout psiBase.rTout
  have hrT : 0 < rT := lt_min virasoroOuterTipDatum.toutPack.hrTout_pos psiBase.hrTout_pos
  have hYcont : ContinuousAt Yr 0 := by
    have h0 : ContinuousAt psiBase.Y0 ((0 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_zero] using (psiBase.hY0_diff.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self psiBase.hrY_pos))).continuousAt
    exact Complex.continuous_re.continuousAt.comp (h0.comp Complex.continuous_ofReal.continuousAt)
  have hqcont : ContinuousAt (fun t : ℝ => t * Yr t) 0 := continuousAt_id.mul hYcont
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t * Yr t| < rT := by
    have := hqcont.eventually (Metric.ball_mem_nhds (0 * Yr 0) hrT)
    filter_upwards [this] with t ht
    simpa only [zero_mul, Real.dist_eq, sub_zero] using ht
  obtain ⟨rQ, hrQ, hQball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨min r rQ, lt_min hr hrQ, fun x hx hxs ht => ?_⟩
  obtain ⟨hu0, hu4, hqu, hnorm⟩ := hL x hx hxs (ht.trans_le (min_le_left _ _))
  refine ⟨hu0, hu4, hqu, ?_⟩
  have hqlt : |langerTau x * Yr (langerTau x)| < rT := by
    apply hQball
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact ht.trans_le (min_le_right _ _)
  have hmem : ((langerTau x * Yr (langerTau x) : ℝ) : ℂ) ∈ ball (0 : ℂ) rT := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hqlt
  have hTout := virasoroOuterTipDatum_Tout_eq hmem
  rw [hTout] at hnorm
  exact hnorm

private lemma tipRegulatorEven {δ u : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu : |u| < 1) :
    ‖mEps δ (u : ℂ)‖ *
      Real.exp (-((Complex.log (mEps δ (u : ℂ)) -
        Complex.log (mEps δ ((-u : ℝ) : ℂ))) / 2).re) =
      ((1 - u ^ 2) / (1 - (1 - δ) ^ 2 * u ^ 2)) ^ (1 / 4 : ℝ) := by
  have hmul : |(1 - δ) * u| < 1 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hδ1)]
    exact (mul_le_mul_of_nonneg_right (show 1 - δ ≤ 1 by linarith only [hδ])
      (abs_nonneg _)).trans_lt (by simpa only [one_mul] using hu)
  have hu' := abs_lt.mp hu
  have hm' := abs_lt.mp hmul
  have hp₁ : 0 < 1 - u := by linarith only [hu'.2]
  have hp₂ : 0 < 1 + u := by linarith only [hu'.1]
  have hq₁ : 0 < 1 - (1 - δ) * u := by linarith only [hm'.2]
  have hq₂ : 0 < 1 + (1 - δ) * u := by linarith only [hm'.1]
  have hpm : (1 - u) * (1 + u) = 1 - u ^ 2 := by ring
  have hqm : (1 - (1 - δ) * u) * (1 + (1 - δ) * u) = 1 - (1 - δ) ^ 2 * u ^ 2 := by ring
  have hp : 0 < 1 - u ^ 2 := hpm ▸ mul_pos hp₁ hp₂
  have hq : 0 < 1 - (1 - δ) ^ 2 * u ^ 2 := hqm ▸ mul_pos hq₁ hq₂
  have hn : 0 < ‖mEps δ (u : ℂ)‖ := norm_pos_iff.mpr (mEps_ne_zero _ _)
  rw [← Real.exp_log hn, ← Real.exp_add, Real.rpow_def_of_pos (div_pos hp hq)]
  congr 1
  rw [← Complex.log_re, Complex.div_ofNat_re, Complex.sub_re,
    re_log_mEps hδ hδ1 hu, re_log_mEps hδ hδ1 (by rwa [abs_neg]),
    Real.log_div hp.ne' hq.ne', ← hpm, ← hqm,
    Real.log_mul hp₁.ne' hp₂.ne', Real.log_mul hq₁.ne' hq₂.ne']
  ring_nf

/-- Exact signed real trace of the envelope after multiplication by `T.thermReal`, for any
`D : OuterTipDatum` and `T : TipThermalDatum D` (`ctu:tip-kernel` (2)). The right hand side is
universal (independent of `D` and `T`). -/
theorem tipEnvelopeOf (D : OuterTipDatum) (T : TipThermalDatum D) :
    ∃ r : ℝ, 0 < r ∧ r ≤ psiBase.rY ∧
      ∀ (P : CutoffParams) (c x : ℝ), 0 < delta P c → delta P c < 1 / 4 → 0 < x →
        |langerTau x| < r →
        let q := langerTau x * Yr (langerTau x)
        T.thermReal x * FexactOf D P c x =
          (1 - q) ^ 2 * √(1 + 6 * q + q ^ 2) *
            ((1 + q) / (1 + (1 - delta P c) ^ 2 * q)) ^ (1 / 4 : ℝ) := by
  obtain ⟨rL, hrL, hL⟩ := tipOuterLobeNormOf D T
  obtain ⟨rC, hrC, hrY, -, -, hX, hQ⟩ := tipChart
  refine ⟨min rL rC, lt_min hrL hrC, (min_le_right _ _).trans hrY,
    fun P c x hδ hδQ hx ht => ?_⟩
  let δ := delta P c
  let t := langerTau x
  let q := t * Yr t
  change T.thermReal x * FexactOf D P c x =
    (1 - q) ^ 2 * √(1 + 6 * q + q ^ 2) * ((1 + q) / (1 + (1 - δ) ^ 2 * q)) ^ (1 / 4 : ℝ)
  have htC : |t| < rC := ht.trans_le (min_le_right _ _)
  have htY := htC.trans_le hrY
  rcases lt_trichotomy x xiStar with hxs | rfl | hxs
  · let u := zetaDReal x
    obtain ⟨hu0, hu4, hqu, hG⟩ := hL x hx hxs (ht.trans_le (min_le_left _ _))
    change q = -u ^ 2 at hqu
    have hu : |u| < 1 := by rw [abs_of_nonneg hu0]; linarith only [hu4]
    have ht0 : t < 0 := by
      have := langerTau_strictMonoOn (mem_Ioi.mpr hx) (mem_Ioi.mpr xiStar_pos) hxs
      rwa [langerTau_xiStar] at this
    have hy : zetaD (x : ℂ) = (u : ℂ) := UpperE7.zetaD_le hxs.le hx
    have hψ : 3 * π * kTip * √(-t) * UpperE0.psiDeltaOf D δ t = D.oddLogF δ u := by
      unfold UpperE0.psiDeltaOf
      rw [ite_eq_right ht0.not_gt, ite_eq_left ht0, xOfTauNeg_eq hx hxs rfl, hy, Complex.ofReal_re]
      have hK := kTip_pos
      have hS := Real.sqrt_pos.mpr (neg_pos.mpr ht0)
      field_simp
    have hF : FexactOf D P c x = ‖fDelta D.Gout δ (u : ℂ)‖ * Real.exp (-(D.oddLogF δ u)) := by
      unfold FexactOf
      rw [hy, max_eq_left (neg_nonneg.mpr ht0.le), ← Real.sqrt_eq_rpow]
      rw [hψ]
    have hN : ‖(1 : ℂ) + (u : ℂ) ^ 2‖ = 1 - q := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity), hqu]
      ring
    have hO := tipRegulatorEven (δ := δ) hδ.le (by linarith only [hδQ]) hu
    have hq0 : 0 < 1 - q := by rw [hqu]; nlinarith only [sq_nonneg u]
    have hp : 0 < 1 + 6 * q + q ^ 2 := by
      rw [hqu]
      have hu2 := mul_le_mul hu4.le hu4.le hu0 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      nlinarith only [hu2, sq_nonneg (-u ^ 2)]
    have hpos := T.hPos hx
    rw [hF, fDelta, fStar, norm_mul, norm_div, hN, hG]
    unfold OuterTipDatum.oddLogF
    rw [neg_sub, Real.exp_sub]
    change T.thermReal x *
      (‖mEps δ (u : ℂ)‖ * ((1 - q) /
        (T.thermReal x / ((1 - q) * √(1 + 6 * q + q ^ 2)) *
          Real.exp (u * (D.Tout (q : ℂ)).re))) *
        (Real.exp (u * (D.Tout (((-u ^ 2 : ℝ)) : ℂ)).re) /
          Real.exp (((Complex.log (mEps δ (u : ℂ)) -
            Complex.log (mEps δ ((-u : ℝ) : ℂ))) / 2).re))) = _
    rw [← hqu]
    calc
      _ = (1 - q) ^ 2 * √(1 + 6 * q + q ^ 2) *
          (‖mEps δ (u : ℂ)‖ * Real.exp
            (-((Complex.log (mEps δ (u : ℂ)) - Complex.log (mEps δ ((-u : ℝ) : ℂ))) / 2).re)) := by
          rw [Real.exp_neg]
          have hs := Real.sqrt_pos.mpr hp
          field_simp [hpos.ne', hq0.ne', hs.ne', Real.exp_ne_zero]
      _ = _ := by rw [hO, hqu]; ring_nf
  · have hz : zetaD (xiStar : ℂ) = 0 := by
      rw [UpperE7.zetaD_le le_rfl xiStar_pos, zetaDReal, cosh_pi_xiStar]
      simp only [sub_self, zero_div, Real.sqrt_zero, Complex.ofReal_zero]
    have ht0 : q = 0 := by simp only [q, t, langerTau_xiStar, zero_mul]
    rw [T.hXiStar, ht0]
    unfold FexactOf
    rw [hz, langerTau_xiStar, fDelta, fStar, mEps_zero, gout_zeroOf D]
    norm_num
  · have hz : (t : ℂ) ∈ ball (0 : ℂ) rC := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact htC
    have hQx := tipSlitSquareReal (hX x hx htC).1 (hQ _ hz) htY
    let y := yOfX x
    have hy := yOfX_mem hxs
    have hyq : y ^ 2 = q := (UpperE1.yOfX_sq_eq hxs.le).trans hQx
    have hYp : 0 < 1 - y ^ 2 := by
      have h1 := mul_lt_mul hy.2 hy.2.le hy.1 (show (0 : ℝ) ≤ 1 by norm_num)
      nlinarith only [h1]
    have hnorm' := fDelta_slit_normOf D T (δ := δ) hy
    have hFE : FexactOf D P c x = ‖fDelta D.Gout δ (Complex.I * (y : ℂ))‖ := by
      have hτ := langerTau_pos_of_gt hxs
      unfold FexactOf
      rw [UpperE7.zetaD_ge hxs.le, max_eq_right (neg_nonpos.mpr hτ.le),
        Real.zero_rpow (by norm_num)]
      simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
      rfl
    rw [hFE, hnorm', ← hyq, T.hWslit hy, UpperE8.xOf_yOfX hxs, show y ^ 4 = (y ^ 2) ^ 2 by ring]
    have hTherm := T.hPos hx
    have hSq : 0 < √(1 + 6 * y ^ 2 + (y ^ 2) ^ 2) := by positivity
    change T.thermReal x * ((1 - y ^ 2) / (T.thermReal x / ((1 - y ^ 2) * √(1 + 6 * y ^ 2 + (y ^ 2) ^ 2))) *
      ((1 + y ^ 2) / (1 + (1 - δ) ^ 2 * y ^ 2)) ^ (1 / 4 : ℝ)) =
      (1 - y ^ 2) ^ 2 * √(1 + 6 * y ^ 2 + (y ^ 2) ^ 2) *
        ((1 + y ^ 2) / (1 + (1 - δ) ^ 2 * y ^ 2)) ^ (1 / 4 : ℝ)
    field_simp [hYp.ne', hTherm.ne', hSq.ne']

/-- Exact signed real trace of the envelope (Virasoro specialization, re-derived from
`tipEnvelopeOf virasoroOuterTipDatum virasoroTipThermalDatum`). -/
theorem tipEnvelope :
    ∃ r : ℝ, 0 < r ∧ r ≤ psiBase.rY ∧
      ∀ (P : CutoffParams) (c x : ℝ), 0 < delta P c → delta P c < 1 / 4 → 0 < x →
        |langerTau x| < r →
        let q := langerTau x * Yr (langerTau x)
        tipThermalReal x * Fexact P c x =
          (1 - q) ^ 2 * √(1 + 6 * q + q ^ 2) *
            ((1 + q) / (1 + (1 - delta P c) ^ 2 * q)) ^ (1 / 4 : ℝ) := by
  obtain ⟨r, hr, hrY, hE⟩ := tipEnvelopeOf virasoroOuterTipDatum virasoroTipThermalDatum
  obtain ⟨ρ, hρ, hψ⟩ := UpperE0.psiDeltaOf_virasoro_eq_near
  refine ⟨min r ρ, lt_min hr hρ, (min_le_left _ _).trans hrY, fun P c x hδ hδQ hx ht => ?_⟩
  have hFeq : FexactOf virasoroOuterTipDatum P c x = Fexact P c x := by
    unfold FexactOf Fexact
    rw [hψ (delta P c) (langerTau x) (ht.trans_le (min_le_right _ _))]
    rfl
  rw [← hFeq]
  exact hE P c x hδ hδQ hx (ht.trans_le (min_le_left _ _))

/-- Global exact slit identity (`ctu:moduli`, `ctu:tip-kernel` (2)): for every `x ≥ ξ_*`,
`T.thermReal x * FexactOf D P c x = tipThermalReal x * Fexact P c x` and
`GgeoOf D T P c x = Ggeo P c x`. -/
theorem GgeoOf_eq_virasoro_slit (D : OuterTipDatum) (T : TipThermalDatum D)
    (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar ≤ x) :
    T.thermReal x * FexactOf D P c x = tipThermalReal x * Fexact P c x ∧
      GgeoOf D T P c x = Ggeo P c x := by
  have h1 : T.thermReal x * FexactOf D P c x = tipThermalReal x * Fexact P c x := by
    rcases hx.eq_or_lt with rfl | hxs
    · have hz : zetaD (xiStar : ℂ) = 0 := by
        rw [UpperE7.zetaD_le le_rfl xiStar_pos, zetaDReal, cosh_pi_xiStar]
        simp only [sub_self, zero_div, Real.sqrt_zero, Complex.ofReal_zero]
      rw [T.hXiStar, tipThermalXiStar]
      unfold FexactOf Fexact
      rw [hz, langerTau_xiStar, fDelta, fStar, mEps_zero, gout_zeroOf D,
        fDelta, fStar, mEps_zero, gout_zero]
      norm_num
    · have hτ : 0 < langerTau x := langerTau_pos_of_gt hxs
      have hmax : max (-(langerTau x)) 0 = 0 := max_eq_right (neg_nonpos.mpr hτ.le)
      let y := yOfX x
      have hy := yOfX_mem hxs
      have hYp : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have hSq : 0 < √(1 + 6 * y ^ 2 + y ^ 4) := Real.sqrt_pos.mpr (by positivity)
      have hFE_D : FexactOf D P c x = ‖fDelta D.Gout (delta P c) (Complex.I * (y : ℂ))‖ := by
        unfold FexactOf
        rw [UpperE7.zetaD_ge hxs.le, hmax, Real.zero_rpow (by norm_num)]
        simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
        rfl
      have hFE_V : Fexact P c x = ‖fDelta Gout (delta P c) (Complex.I * (y : ℂ))‖ := by
        unfold Fexact
        rw [UpperE7.zetaD_ge hxs.le, hmax, Real.zero_rpow (by norm_num)]
        simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
        rfl
      have hT_D : 0 < T.thermReal x := T.hPos (xiStar_pos.trans hxs)
      have hT_V : 0 < tipThermalReal x := tipThermalPos (xiStar_pos.trans hxs)
      have hnorm_D : ‖fDelta D.Gout (delta P c) (Complex.I * (y : ℂ))‖ =
          (1 - y ^ 2) / D.Wslit y * ((1 + y ^ 2) / (1 + (1 - delta P c) ^ 2 * y ^ 2)) ^ (1 / 4 : ℝ) :=
        fDelta_slit_normOf D T (δ := delta P c) hy
      have hnorm_V : ‖fDelta Gout (delta P c) (Complex.I * (y : ℂ))‖ =
          (1 - y ^ 2) / Wslit y * ((1 + y ^ 2) / (1 + (1 - delta P c) ^ 2 * y ^ 2)) ^ (1 / 4 : ℝ) :=
        fDelta_slit_normOf virasoroOuterTipDatum virasoroTipThermalDatum (δ := delta P c) hy
      have hWD : D.Wslit y = T.thermReal x / ((1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4)) := by
        simpa only [UpperE8.xOf_yOfX hxs] using T.hWslit hy
      have hWV : Wslit y = tipThermalReal x / ((1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4)) := by
        unfold Wslit tipThermalReal
        rw [UpperE8.xOf_yOfX hxs]
      rw [hFE_D, hFE_V, hnorm_D, hnorm_V, hWD, hWV]
      field_simp [hT_D.ne', hT_V.ne', hYp.ne', hSq.ne']
  refine ⟨h1, ?_⟩
  unfold GgeoOf Ggeo
  have e1 : T.thermReal x * Real.exp (-(3 * Ks x / 2)) * FexactOf D P c x =
      (T.thermReal x * FexactOf D P c x) * Real.exp (-(3 * Ks x / 2)) := by ring
  have e2 : tipThermalReal x * Real.exp (-(3 * Ks x / 2)) * Fexact P c x =
      (tipThermalReal x * Fexact P c x) * Real.exp (-(3 * Ks x / 2)) := by ring
  change (T.thermReal x * Real.exp (-(3 * Ks x / 2)) * FexactOf D P c x) / deriv langerTau x =
    (tipThermalReal x * Real.exp (-(3 * Ks x / 2)) * Fexact P c x) / deriv langerTau x
  rw [e1, e2, h1]

/-- Exact across-the-tip identity (`ctu:tip-kernel` (2), paper Step 3): on a neighbourhood
`|langerTau x| < r` of `ξ_*` (including the lobe `x < ξ_*`), `GgeoOf D T P c x = Ggeo P c x`. -/
theorem GgeoOf_eq_virasoro (D : OuterTipDatum) (T : TipThermalDatum D) :
    ∃ r : ℝ, 0 < r ∧ ∀ (P : CutoffParams) (c x : ℝ), 0 < delta P c → delta P c < 1 / 4 →
      0 < x → |langerTau x| < r →
      T.thermReal x * FexactOf D P c x = tipThermalReal x * Fexact P c x ∧
        GgeoOf D T P c x = Ggeo P c x := by
  obtain ⟨rD, hrD, -, hED⟩ := tipEnvelopeOf D T
  obtain ⟨rV, hrV, -, hEV⟩ := tipEnvelope
  refine ⟨min rD rV, lt_min hrD hrV, fun P c x hδ hδQ hx ht => ?_⟩
  have h1 : T.thermReal x * FexactOf D P c x = tipThermalReal x * Fexact P c x := by
    rw [hED P c x hδ hδQ hx (ht.trans_le (min_le_left _ _)),
      hEV P c x hδ hδQ hx (ht.trans_le (min_le_right _ _))]
  refine ⟨h1, ?_⟩
  unfold GgeoOf Ggeo
  have e1 : T.thermReal x * Real.exp (-(3 * Ks x / 2)) * FexactOf D P c x =
      (T.thermReal x * FexactOf D P c x) * Real.exp (-(3 * Ks x / 2)) := by ring
  have e2 : tipThermalReal x * Real.exp (-(3 * Ks x / 2)) * Fexact P c x =
      (tipThermalReal x * Fexact P c x) * Real.exp (-(3 * Ks x / 2)) := by ring
  change (T.thermReal x * Real.exp (-(3 * Ks x / 2)) * FexactOf D P c x) / deriv langerTau x =
    (tipThermalReal x * Real.exp (-(3 * Ks x / 2)) * Fexact P c x) / deriv langerTau x
  rw [e1, e2, h1]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.tipOuterLobeNormOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipOuterLobeNormOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.tipOuterLobeNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipOuterLobeNorm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.tipEnvelopeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipEnvelopeOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.tipEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipEnvelope

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.GgeoOf_eq_virasoro_slit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GgeoOf_eq_virasoro_slit

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.GgeoOf_eq_virasoro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GgeoOf_eq_virasoro

end FormalResearch.ModularBootstrap.FiveTerm.UpperE10
