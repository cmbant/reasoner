module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerBoasAssembly
public import FormalResearch.ModularBootstrap.FiveTerm.LowerMain
public import FormalResearch.ModularBootstrap.FiveTerm.LowerPass2Main
public import FormalResearch.ModularBootstrap.GeneralWeight.OuterPhaseChart
public import FormalResearch.ModularBootstrap.GeneralWeight.KedgeOuter
public import FormalResearch.ModularBootstrap.GeneralWeight.MesoscopicBoasGrowth

/-!
# General-Weight Unconditional `LowerBoas` (`cts:boas`, `ctl:freeze`, `ctu:five`)

Instantiates `fixedWeight_lowerBand_lower_bound` (`LowerBoasAssembly`) at general fixed weight
`(prob : FixedWeightProblem) (Q : LemmaQData prob)` using the canonical general-weight outer phase
chart (`GeneralWeight.OuterPhaseChart`), outer phase branch (`GeneralWeight.KedgeOuter`), and
uniform holomorphic strip growth bound (`GeneralWeight.MesoscopicBoasGrowth`).

* `gwBoasChartData`, `gwBoasPhaseData`, `gwBoasGrowthData`: canonical general-weight instances of
  `BoasChartData`, `BoasPhaseData`, and `BoasGrowthData`.
* `fixedWeight_lowerBoas_of_inputs`: packages `fixedWeight_lowerBand_lower_bound` directly into
  `LowerBoas prob Gout c1 phi uhat` (the `hboas` input of `fixedWeight_lowerPhase_of_inputs`).
* `fixedWeight_lowerBoas_of_c1` and `fixedWeight_lowerBoas`: **unconditional, sign-free**
  `LowerBoas prob (GoutWA prob.w (nullAmp prob)) c1 (gwPhi ...) (gwUhat ...)` for every
  `0 < c1 ≤ gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob)` (no sign hypothesis on `c0StarOf`).
* `fixedWeight_lowerPhase_of_comb`: discharges `hchart`, `hpass`, `hboas`, and `hc1_bv` of
  `fixedWeight_lowerPhase_of_inputs` simultaneously at the joint scale
  `min (gwC1 ...) (Q.bvChoice / 10)`, leaving only `hcomb` for the rest of FIVE-W step 1c.
-/

@[expose] public section

open Real Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.FixedWeightBand
open FormalResearch.ModularBootstrap.GeneralWeight
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Contour
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

noncomputable section

/-! ### 1. General-weight `BoasChartData`, `BoasPhaseData`, and `BoasGrowthData` -/

/-- Canonical general-weight instance of `BoasChartData` from `GeneralWeight.OuterPhaseChart`. -/
def gwBoasChartData (prob : FixedWeightProblem) :
    BoasChartData (Mixtures.c0StarOf prob.w prob.hw prob)
      (gamma0WA prob.w prob.hw (jetAmplitude_nullAmp prob))
      (gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob))
      (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob))
      (gwUhat prob.w prob.hw (jetAmplitude_nullAmp prob)) where
  hc1_pos := gwC1_pos prob.w prob.hw (jetAmplitude_nullAmp prob)
  hc1_bv := by
    have h1 : gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob) ≤ virasoroBVChoice / 10 :=
      min_le_left _ _
    have h2 : virasoroBVChoice ≤ virasoroBV := virasoroBVChoice_le
    linarith only [h1, h2]
  hc1_band := by
    have h1 : gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob) ≤
        √(FiveTerm.chartParams.δ_band / 10) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hnn : 0 ≤ FiveTerm.chartParams.δ_band / 10 := by
      have := FiveTerm.chartParams.hδ_band_pos; positivity
    have hsq : gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob) ^ 2 ≤
        FiveTerm.chartParams.δ_band / 10 := by
      calc gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob) ^ 2
          ≤ (√(FiveTerm.chartParams.δ_band / 10)) ^ 2 :=
            pow_le_pow_left₀ (gwC1_pos prob.w prob.hw (jetAmplitude_nullAmp prob)).le h1 2
        _ = FiveTerm.chartParams.δ_band / 10 := Real.sq_sqrt hnn
    linarith only [hsq]
  hchart := generalWeight_lowerChart_WA prob.w prob.hw (jetAmplitude_nullAmp prob)
  psiEps := gwPsiEps prob.w prob.hw (jetAmplitude_nullAmp prob)
  ρ_ψ := (gwChartParams prob.w prob.hw (jetAmplitude_nullAmp prob)).ρ_ψ
  r_ψ := (gwChartParams prob.w prob.hw (jetAmplitude_nullAmp prob)).r_ψ
  M_ψ := (gwChartParams prob.w prob.hw (jetAmplitude_nullAmp prob)).M_ψ
  hrψ_pos := (gwChartParams prob.w prob.hw (jetAmplitude_nullAmp prob)).hrψ_pos
  hrψ_lt := (gwChartParams prob.w prob.hw (jetAmplitude_nullAmp prob)).hrψ_lt
  hMψ_nn := (gwChartParams prob.w prob.hw (jetAmplitude_nullAmp prob)).hMψ_nn
  hc1_rψ := by
    let cp := gwChartParams prob.w prob.hw (jetAmplitude_nullAmp prob)
    have h1 : gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob) ≤ √(cp.r_ψ * betaTip / 16) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hnn : 0 ≤ cp.r_ψ * betaTip / 16 := by
      have := cp.hrψ_pos; have := betaTip_pos; positivity
    have hsq : gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob) ^ 2 ≤ cp.r_ψ * betaTip / 16 := by
      calc gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob) ^ 2
          ≤ (√(cp.r_ψ * betaTip / 16)) ^ 2 :=
            pow_le_pow_left₀ (gwC1_pos prob.w prob.hw (jetAmplitude_nullAmp prob)).le h1 2
        _ = cp.r_ψ * betaTip / 16 := Real.sq_sqrt hnn
    have hβ := betaTip_pos
    calc 4 * gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob) ^ 2 * betaTip⁻¹
        ≤ 4 * (cp.r_ψ * betaTip / 16) * betaTip⁻¹ := by gcongr
      _ = cp.r_ψ / 4 := by field_simp [hβ.ne']; ring
  hψ_spec := fun ε hε0 hε1 =>
    let hs := (gwChartParams prob.w prob.hw (jetAmplitude_nullAmp prob)).hψ_spec ε hε0 hε1
    ⟨hs.1, hs.2.2.1⟩
  huhat_eq := fun _ _ => rfl

/-- Canonical general-weight instance of `BoasPhaseData` for `GoutWA prob.w (nullAmp prob)` from
`GeneralWeight.KedgeOuter` (`thetaOutWAT`, `exp_I_arg_goutWA_eq_thetaOutWAT`,
`continuous_thetaOutWA_data`). -/
def gwBoasPhaseData (prob : FixedWeightProblem) :
    BoasPhaseData (GoutWA prob.w (nullAmp prob)) where
  thetaT := thetaOutWAT prob
  hexp_arg := fun {x} hx => by
    have hy_eq : lowerY x = Real.tanh (π * tauOfX x / 4) := by
      rw [lowerY_eq_yOfX, yOfX_eq hx]; rfl
    have hτ_pos : 0 < tauOfX x := by
      have hy_pos : 0 < Real.tanh (π * tauOfX x / 4) := by
        rw [← hy_eq]; exact (yOfX_mem hx).1
      rw [Real.tanh_eq_sinh_div_cosh] at hy_pos
      have hsh_pos : 0 < Real.sinh (π * tauOfX x / 4) :=
        (div_pos_iff_of_pos_right (Real.cosh_pos _)).mp hy_pos
      have harg : 0 < π * tauOfX x / 4 := Real.sinh_pos_iff.mp hsh_pos
      have hpi := Real.pi_pos
      nlinarith only [harg, hpi]
    rw [hy_eq]
    exact exp_I_arg_goutWA_eq_thetaOutWAT prob hτ_pos
  hC2 := by
    obtain ⟨C, hCpos, Θ1, Θ2, hd1, hd2, _, hbd⟩ := continuous_thetaOutWA_data prob
    refine ⟨C, hCpos, Θ1, Θ2, hd1, hd2, fun τ hτ => ?_⟩
    have h1 : (1 : ℝ) ≤ (1 + τ) ^ 2 := by nlinarith only [hτ]
    exact ⟨(hbd τ hτ).1.trans (div_le_self hCpos.le h1),
      (hbd τ hτ).2.trans (div_le_self hCpos.le h1)⟩

private lemma gwZetaMin_le_zetaMin {c : ℝ} (hc1 : 1 ≤ c) :
    gwZetaMin c ≤ zetaMin c := by
  unfold gwZetaMin zetaMin
  have hpi := Real.pi_pos
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)) (by positivity)

private lemma T_le_deltaChart_near_of_violator {c0 γ0 c1 : ℝ} {phi : ℝ → ℂ → ℂ}
    {uhat : ℝ → ℝ → ℝ} (hchart : LowerChart c0 γ0 c1 phi uhat) :
    ∃ c_v : ℝ, 10000 ≤ c_v ∧
      ∀ {c T : ℝ}, c_v ≤ c → LowerViolator phi c T →
        T ≤ virasoroDeltaChart c (-virasoroAThr) →
        T ≤ virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar) := by
  obtain ⟨c_ch, Cφ, hCφ, hch⟩ := hchart
  have hδ_pos : 0 < quantC1DeltaStar := quantC1DeltaStar_pos
  have hδ_le : quantC1DeltaStar ≤ 1 / 2 := quantC1DeltaStar_le
  have hBV := virasoroBV_pos
  have hev : ∀ᶠ c : ℝ in atTop,
      (|γ0 * airyZero 1| + Cφ) * c ^ (-(2 / 3 : ℝ)) ≤ 1 ∧
      (|c0| / cStar + 1) * c ^ (-(1 / 3 : ℝ)) ≤ quantC1DeltaStar ∧
      virasoroAThr ≤ virasoroAC c ^ 2 ∧
      max c_ch 10000 ≤ c := by
    have ht1 : Tendsto (fun c : ℝ => (|γ0 * airyZero 1| + Cφ) * c ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul _
    have ht2 : Tendsto (fun c : ℝ => (|c0| / cStar + 1) * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul _
    have ht3 : Tendsto (fun c : ℝ => 2 * virasoroBV ^ 2 * c ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop (by positivity)
    filter_upwards [ht1.eventually (Iic_mem_nhds zero_lt_one),
      ht2.eventually (Iic_mem_nhds hδ_pos),
      ht3.eventually_ge_atTop virasoroAThr,
      eventually_ge_atTop (max c_ch 10000)] with c h1 h2 h3 h4
    have hc0 : 0 ≤ c := by linarith only [(le_max_right c_ch 10000).trans h4]
    exact ⟨h1, h2, by rwa [virasoroAC_sq c hc0], h4⟩
  obtain ⟨c_v, hc_v⟩ := eventually_atTop.1 hev
  refine ⟨max c_v 10000, le_max_right _ _, fun {c T} hc hviol hT_hi => ?_⟩
  obtain ⟨hrem_le, hshift_le, hAC_thr, hmax⟩ := hc_v c ((le_max_left _ _).trans hc)
  have hc_ch : c_ch ≤ c := (le_max_left _ _).trans hmax
  have hc10000 : 10000 ≤ c := (le_max_right _ _).trans hmax
  have hc0 : 0 < c := by linarith only [hc10000]
  have hc1 : 1 ≤ c := by linarith only [hc10000]
  have ha1_neg : airyZero 1 < 0 := airyZero_neg 1
  have hthr_eq : -virasoroAThr = airyZero 1 - 1 := by
    unfold virasoroAThr; rw [abs_of_neg ha1_neg]; ring
  have hu0_mem : airyZero 1 - quantC1DeltaStar ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
    ⟨by linarith only [hthr_eq, hAC_thr, hδ_le],
     by linarith only [ha1_neg, hδ_pos, sq_nonneg (virasoroAC c)]⟩
  rcases le_or_gt T (virasoroDeltaChart c 0) with hT0 | hT0
  · have h0_mem : (0 : ℝ) ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
      ⟨by linarith only [sq_nonneg (virasoroAC c)], sq_nonneg _⟩
    have hanti := (virasoroDeltaChart_strictAnti hc0).antitoneOn hu0_mem h0_mem
      (by linarith only [ha1_neg, hδ_pos])
    exact hT0.trans hanti
  · have hu_spec := virasoroUT_between hc0 (by linarith only [hAC_thr] : -(virasoroAC c ^ 2) ≤ -virasoroAThr)
      (sq_nonneg _) (by linarith only [virasoroAThr_pos]) hT0.le hT_hi
    have hphi := (hch c hc_ch).2.2.2.2
    have hpow1 : c ^ (-1 : ℝ) ≤ c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hpow43 : c ^ (-(4 / 3 : ℝ)) ≤ c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have hm13_nn : 0 ≤ c ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hc0.le _
    have hrem : |γ0 * airyZero 1 * c ^ (-1 : ℝ)| + Cφ * c ^ (-(4 / 3 : ℝ)) ≤
        1 * c ^ (-(1 / 3 : ℝ)) := by
      calc |γ0 * airyZero 1 * c ^ (-1 : ℝ)| + Cφ * c ^ (-(4 / 3 : ℝ))
          = |γ0 * airyZero 1| * c ^ (-1 : ℝ) + Cφ * c ^ (-(4 / 3 : ℝ)) := by
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hc0.le _)]
        _ ≤ |γ0 * airyZero 1| * (c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) +
              Cφ * (c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) := by gcongr
        _ = ((|γ0 * airyZero 1| + Cφ) * c ^ (-(2 / 3 : ℝ))) * c ^ (-(1 / 3 : ℝ)) := by ring
        _ ≤ 1 * c ^ (-(1 / 3 : ℝ)) := by gcongr
    have hc0_le : c0 / cStar * c ^ (-(1 / 3 : ℝ)) ≤ |c0| / cStar * c ^ (-(1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self c0) cStar_pos.le) hm13_nn
    have hab := (abs_le.mp hphi).1
    have hγ := le_abs_self (γ0 * airyZero 1 * c ^ (-1 : ℝ))
    have hu_ge : airyZero 1 - quantC1DeltaStar ≤ virasoroUT c T := by
      have h1 : airyZero 1 - (|c0| / cStar + 1) * c ^ (-(1 / 3 : ℝ)) ≤ (phi c (airyZero 1 : ℂ)).re := by
        linarith only [hab, hγ, hrem, hc0_le]
      have h2 : (phi c (airyZero 1 : ℂ)).re ≤ virasoroUT c T := hviol.le
      linarith only [h1, h2, hshift_le]
    have hu_mem : virasoroUT c T ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
      ⟨by linarith only [hu_spec.1.1, hAC_thr], hu_spec.1.2.trans (sq_nonneg _)⟩
    have hanti := (virasoroDeltaChart_strictAnti hc0).antitoneOn hu0_mem hu_mem hu_ge
    rwa [hu_spec.2] at hanti

/-- Canonical general-weight instance of `BoasGrowthData` from `GeneralWeight.MesoscopicBoasGrowth`
(`differentiableOn_gwBoasH`, `gwBoasH_ofReal_nonneg`, `gwBoasH_growth`), sign-free for any chart
`LowerChart c0 γ0 c1 phi uhat`. -/
lemma gwBoasGrowthData (prob : FixedWeightProblem)
    {c0 γ0 c1 : ℝ} {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
    (hchart : LowerChart c0 γ0 c1 phi uhat) :
    BoasGrowthData prob phi where
  hdiff := by
    obtain ⟨c₀, _, hdiff⟩ := differentiableOn_gwBoasH prob
    exact ⟨max c₀ 10000, le_max_right _ _, fun {c'} hc' {g} hg =>
      hdiff ((le_max_left c₀ 10000).trans hc') hg⟩
  hnn := by
    obtain ⟨c_hr, _, hhr⟩ := gwBoasH_ofReal_nonneg prob
    obtain ⟨c_v, _, hv⟩ := T_le_deltaChart_near_of_violator hchart
    refine ⟨max c_hr (max c_v 10000), (le_max_right _ _).trans (le_max_right _ _),
      fun {c' T g} hc' hwf hviol hT_hi {u} hu => ?_⟩
    have hc_hr : c_hr ≤ c' := (le_max_left _ _).trans hc'
    have hc_v : c_v ≤ c' := (le_max_left _ _).trans ((le_max_right _ _).trans hc')
    have hc1 : 1 ≤ c' := by
      have := (le_max_right c_v 10000).trans ((le_max_right c_hr _).trans hc')
      linarith only [this]
    have hT_near : T ≤ virasoroDeltaChart c' (airyZero 1 - quantC1DeltaStar) :=
      hv hc_v hviol hT_hi
    have hu_gw : (1 / 4 : ℝ) * gwZetaMin c' ≤ u := by
      have := gwZetaMin_le_zetaMin hc1
      linarith only [hu, this]
    exact hhr hc_hr hwf hT_near hu_gw
  hgrowth := by
    obtain ⟨cc₀, C, hcc₀, hC_pos, hgr⟩ := gwBoasH_growth prob
    refine ⟨max cc₀ 10000, C, le_max_right _ _, hC_pos, fun {c' g} hc' hg hnz {ζ} hre him => ?_⟩
    have hcc' : cc₀ ≤ c' := (le_max_left _ _).trans hc'
    have hc1 : 1 ≤ c' := by
      have := (le_max_right cc₀ 10000).trans hc'
      linarith only [this]
    have ha_shift : prob.totalShift ≤ c' / 12 := by
      have h1 : 24 * prob.totalShift ≤ c' := ((le_max_right 10000 _).trans hcc₀).trans hcc'
      have h2 := prob.totalShift_nonneg
      linarith only [h1, h2]
    have hM_pos : 0 < prob.cardyNorm (c' / 12) g :=
      cardyNorm_pos_of_nonzero_general prob ha_shift hg hnz
    have hre_gw : (3 / 8 : ℝ) * gwZetaMin c' ≤ ζ.re := by
      have := gwZetaMin_le_zetaMin hc1
      linarith only [hre, this]
    exact hgr hcc' hg hM_pos hre_gw him

/-! ### 2. General-weight `LowerBoas` headlines (`cts:boas`, `ctl:freeze`, `ctu:five`) -/

/-- **`cts:boas` (`LowerBoas` from explicit chart, phase, and growth data)**:
discharges the `hboas` hypothesis of `fixedWeight_lowerPhase_of_inputs` at general fixed weight
`(prob : FixedWeightProblem) (Q : LemmaQData prob)` over arbitrary chart data `cd`, outer-phase
data `pd`, and strip-growth data `gd` (completely sign-free). -/
theorem fixedWeight_lowerBoas_of_inputs (prob : FixedWeightProblem) (Q : LemmaQData prob)
    {c0 γ0 c1 : ℝ} {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
    (cd : BoasChartData c0 γ0 c1 phi uhat)
    {Gout : ℂ → ℂ} (pd : BoasPhaseData Gout)
    (gd : BoasGrowthData prob phi) :
    LowerBoas prob Gout c1 phi uhat := by
  obtain ⟨cc, C, _, _, h⟩ := fixedWeight_lowerBand_lower_bound prob Q cd pd gd
  exact ⟨cc, C, h⟩

/-- **Unconditional, sign-free `cts:boas` at general fixed weight `(w, Q)` and any shrunken chart
scale `0 < c1 ≤ gwC1`**: discharges the `hboas` hypothesis of `fixedWeight_lowerPhase_of_inputs`
for `G_out = GoutWA prob.w (nullAmp prob)` and `(gwPhi, gwUhat)` with **no sign hypothesis on
`c0StarOf`** and no Virasoro-only hypotheses. -/
theorem fixedWeight_lowerBoas_of_c1 (prob : FixedWeightProblem) (Q : LemmaQData prob)
    {c1 : ℝ} (hc1_pos : 0 < c1)
    (hc1_le : c1 ≤ gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob)) :
    LowerBoas prob (GoutWA prob.w (nullAmp prob)) c1
      (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob))
      (gwUhat prob.w prob.hw (jetAmplitude_nullAmp prob)) := by
  let cd := (gwBoasChartData prob).shrink hc1_pos hc1_le
  exact fixedWeight_lowerBoas_of_inputs prob Q cd (gwBoasPhaseData prob)
    (gwBoasGrowthData prob cd.hchart)

/-- **Unconditional, sign-free `cts:boas` at general fixed weight `(w, Q)` at canonical scale
`gwC1`**: discharges `LowerBoas prob (GoutWA prob.w (nullAmp prob)) (gwC1 ...) (gwPhi ...) (gwUhat ...)`
with no sign hypothesis on `c0StarOf`. -/
theorem fixedWeight_lowerBoas (prob : FixedWeightProblem) (Q : LemmaQData prob) :
    LowerBoas prob (GoutWA prob.w (nullAmp prob))
      (gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob))
      (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob))
      (gwUhat prob.w prob.hw (jetAmplitude_nullAmp prob)) :=
  fixedWeight_lowerBoas_of_c1 prob Q (gwC1_pos prob.w prob.hw (jetAmplitude_nullAmp prob)) le_rfl

/-- Joint outer-band radius scale `min (gwC1 ...) (Q.bvChoice / 10)` simultaneously valid for
`generalWeight_lowerChart_WA`, `fixedWeight_lowerPass2_of_chart`, and `fixedWeight_lowerBoas_of_c1`. -/
def gwJointC1 (prob : FixedWeightProblem) (Q : LemmaQData prob) : ℝ :=
  min (gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob)) (Q.bvChoice / 10)

lemma gwJointC1_pos (prob : FixedWeightProblem) (Q : LemmaQData prob) :
    0 < gwJointC1 prob Q :=
  lt_min (gwC1_pos prob.w prob.hw (jetAmplitude_nullAmp prob)) (div_pos Q.bvChoice_pos (by norm_num))

/-- **FIVE-W step 1c reduction (`ctu:five`, lower half)**: at general fixed weight `(prob, Q)`
with **no sign hypothesis on `c0StarOf`**, unconditionally discharges `hc1_pos`, `hc1_bv`, `hchart`,
`hpass`, and `hboas` of `fixedWeight_lowerPhase_of_inputs` at the joint scale `gwJointC1 prob Q`,
reducing `LowerPhaseStatementSharp prob (c0StarOf ...) (gamma0WA ...) C` to the single remaining
combined-dual-identity input `hcomb`. -/
theorem fixedWeight_lowerPhase_of_comb (prob : FixedWeightProblem) (Q : LemmaQData prob)
    (hcomb : ∃ cc C : ℝ, ∀ c : ℝ, cc ≤ c → ∀ (T : ℝ) (g : ℝ → ℝ),
      prob.IsWeaklyFeasible (c / 12) T g →
      LowerViolator (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c T →
      T ≤ virasoroDeltaChart c (-virasoroAThr) →
      ∀ (N : ℕ) (R : ℝ), LowerGoodCircle N R → LowerRadiusRange (gwJointC1 prob Q) c R →
        |lowerPNodes N (lowerH prob (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c g R) +
            prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
            lowerBand prob (GoutWA prob.w (nullAmp prob))
              (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob))
              (gwUhat prob.w prob.hw (jetAmplitude_nullAmp prob)) c R g| ≤
          C * (c ^ (-1 : ℝ) * lowerEta prob (gwPhi prob.w prob.hw (jetAmplitude_nullAmp prob)) c g R +
            c ^ (-(4 / 3 : ℝ)))) :
    ∃ C : ℝ, 0 ≤ C ∧
      LowerPhaseStatementSharp prob
        (Mixtures.c0StarOf prob.w prob.hw prob)
        (gamma0WA prob.w prob.hw (jetAmplitude_nullAmp prob)) C := by
  have hc1_pos : 0 < gwJointC1 prob Q := gwJointC1_pos prob Q
  have hc1_gw : gwJointC1 prob Q ≤ gwC1 prob.w prob.hw (jetAmplitude_nullAmp prob) := min_le_left _ _
  have hc1_q : 10 * gwJointC1 prob Q ≤ Q.bvChoice := by
    have h1 : gwJointC1 prob Q ≤ Q.bvChoice / 10 := min_le_right _ _
    linarith only [h1]
  have hc1_bv : 2 * gwJointC1 prob Q ≤ virasoroBV := by
    have h1 : gwJointC1 prob Q ≤ virasoroBVChoice / 10 := hc1_gw.trans (min_le_left _ _)
    have h2 : virasoroBVChoice ≤ virasoroBV := virasoroBVChoice_le
    linarith only [hc1_pos, h1, h2]
  have hchart := lowerChart_shrink hc1_pos hc1_gw
    (generalWeight_lowerChart_WA prob.w prob.hw (jetAmplitude_nullAmp prob))
  have hpass := fixedWeight_lowerPass2_of_chart prob Q hc1_pos hc1_q hchart
  have hboas := fixedWeight_lowerBoas_of_c1 prob Q hc1_pos hc1_gw
  exact fixedWeight_lowerPhase_of_inputs prob Q hc1_pos hc1_bv hchart hcomb hpass hboas

end

end FormalResearch.ModularBootstrap.FiveTerm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_lowerBoas_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_lowerBoas_of_inputs

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_lowerBoas_of_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_lowerBoas_of_c1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_lowerBoas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_lowerBoas

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_lowerPhase_of_comb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_lowerPhase_of_comb
