module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WinFP
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPAsmCore
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinalI1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPWinGeom
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPD2Pt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPConstData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPBudget1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPBudget2

/-! # A5 step (4): `FinitePartWindow` is proved

Assembly of the chart `x(w) = G(λ w/κ)`: `chart_facts` (window geometry), `i1_site` (the `I1` bound), `core_ineq` (`I2` reduction and `fp_instance`),
`d2_point` (the pointwise `I2` defect), `F_bounds`/`Cpre_bound`/`tau_compact` (data of `Φ`), and the size lemmas `gfin_budget`, `fp_budget`.
Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinal

open UpperDesign UpperA5WinFP UpperA5WindowSiteModel UpperA5WindowPhysical UpperA5WindowCombQuad UpperA5WindowDensity UpperA5FPGfin
  UpperA5HatAssembly UpperA5FPSizes UpperA5Slit UpperA5BandMean UpperA5FPPhiCalc UpperA5FPTDecomp FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Comb FiveTerm.OuterStrip

/-- **The finite-part estimate, abstract in the tip chart** (`cts:upper-vac`, A5 step (4)): for any tip chart `ψ` with the
uniform Cauchy bounds `hψsm`, `σ̂ = (τ + c⁻¹ ψ(τ))/λ` (`hσ`), the window-chart interface `hcbd` (`WinChartBounds`), the
split-point gap `hxge`, the first-site comparison `hchi` and the slit invariance `hcwslit` of the comb weight,
`FinitePartWindowGen D σf xsf chif cwf τ0` holds.  Instances: `finitePartWindow` (Virasoro) and
`UpperA5FPFinalOf.finitePartWindowOf` (general weight). -/
theorem finitePartWindowGen (D : OuterStrip.UpperDatum) {σf : CutoffParams → ℝ → ℝ → ℝ} {xsf : CutoffParams → ℝ → ℝ}
    {chif cwf : CutoffParams → ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hσ : ∀ P c x, σf P c x = (langerTau x + c⁻¹ * ψ (delta P c) (langerTau x)) / lam c)
    (hψsm : ∃ τ0 C : ℝ, 0 < τ0 ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ContDiffOn ℝ ⊤ (ψ δ) (Ioo (-τ0) τ0) ∧
        ∀ n : ℕ, ∀ τ : ℝ, |τ| < τ0 / 2 ^ n → |iteratedDeriv n (ψ δ) τ| ≤ UpperE7.cauchyConst C τ0 n)
    (hψ0 : ∃ C0 : ℝ, 0 < C0 ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → |ψ δ 0| ≤ C0)
    (hcbd : UpperA5FPWinGeom.WinChartBounds σf xsf)
    (hxge : ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 →
      ∃ r : ℝ, 0 < r ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → xiStar + r ≤ xsf P c)
    (hchi : ∀ P0 : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
      ∀ y : ℝ, xiStar < y → |airyZero 1| + d ≤ kappaComb * σf P0 c y → chif P0 c d ≤ y)
    (hcwslit : ∀ P c x, xiStar ≤ x → cwf P c x = windowCombWeight P c x)
    (τ0 : ℝ) (h0 : 0 < τ0) : FinitePartWindowGen D σf xsf chif cwf τ0 := by
  obtain ⟨L, τ1, r0, hL, hτ1, hr0, hcore⟩ := UpperA5FPAsmCore.core_ineq_gen
  obtain ⟨G, ε, hε, hG0, hGξ, hG⟩ := UpperA5FPTipChart.tip_inverse
  obtain ⟨τe, B0, B1, B2, hτe, hB0, hB1, hB2, hchE⟩ := UpperA5FPChartE.chart_e_of_smooth hψsm
  obtain ⟨m, M2, hm, hmM⟩ := UpperA5FPConstData.tau_compact
  have hxi := xiStar_pos
  obtain ⟨KF, cF, hKF, hcF, hFb⟩ := UpperA5FPPwF.F_boundsOf D (a := xiStar / 2) (b := xiStar + 1) (by positivity) (by linarith only [hxi])
  obtain ⟨rc', hrc', hrcξ', hcb⟩ := id hcbd
  obtain ⟨τs, ν1r, rc, hτs, hν1r, hrc, hcf⟩ := UpperA5FPWinGeom.chart_facts_gen hσ hψ0 hcbd hxge τ0 τ1 h0 hτ1 hG hε hG0 hτe hchE hB0 hB1
  obtain ⟨K1, hK1, hI1site⟩ := UpperA5FPFinalI1.i1_site_gen
  have hM20 : 0 ≤ M2 := (abs_nonneg _).trans (hmM xiStar ⟨by linarith only [hxi], by linarith only [hxi]⟩).2
  refine ⟨min (min rc rc') (xiStar / 2), min (kTip / 10) ν1r, lt_min (lt_min hrc hrc') (by positivity), lt_min (div_pos kTip_pos (by norm_num)) hν1r, ?_⟩
  intro P hP rs hrs hrsr C Cm Cb hC hCm hCb
  have hν1 : P.toCutoffParams.ν0 ≤ kTip / 10 := hP.trans (min_le_left _ _)
  have hν2 : P.toCutoffParams.ν0 ≤ ν1r := hP.trans (min_le_right _ _)
  have hrsc : rs ≤ rc := hrsr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrsc' : rs ≤ rc' := hrsr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrsξ : rs ≤ xiStar / 2 := hrsr.trans (min_le_right _ _)
  obtain ⟨wr, hwr, hev⟩ := hcf P.toCutoffParams hν1 hν2 rs hrs hrsc hrsξ
  obtain ⟨Kη, cη, hKη, hd2⟩ := UpperA5FPD2Pt.d2_pointOf D P.toCutoffParams (hchi P.toCutoffParams) (C := C) (Ke := B0 * betaTip) hC (mul_nonneg hB0.le betaTip_pos.le)
  have hβ := betaTip_pos
  have hKδ := P.toCutoffParams.Kδ_pos
  set Bpre : ℝ := Cb + C * (2 + xiStar) with hBpre
  have hBpre0 : 0 ≤ Bpre := by positivity
  obtain ⟨Kb1, hKb1, hgb⟩ := UpperA5FPBudget1.gfin_budget (β := betaTip) (m := m) (F0 := KF * Bpre)
    (F1 := KF * (Bpre + C)) (M2 := M2) (Ke := B0 * betaTip) (B1 := B1) (wlo := wr) hβ hm (by positivity) (by positivity)
    hM20 (mul_nonneg hB0.le hβ.le) hB1.le hwr
  obtain ⟨Kb2, hKb2, hfb⟩ := UpperA5FPBudget2.fp_budget (a := 1 / (2 * π)) (L := L) (σ0 := 1 / betaTip + P.toCutoffParams.Kδ)
    (Kδ := P.toCutoffParams.Kδ) (Kη := Kη) (Csb := alphaC / cStar) (wlo := wr) (by positivity) hL (by positivity) hKδ.le hKη
    (by have := alphaC_pos; have := cStar_pos; positivity) hwr
  obtain ⟨KI, c0i, hKI, hI1⟩ := hI1site τ0 Cm wr B0 B1 B2 rs h0 hCm hwr hB0 hB1.le hB2.le hrs
  obtain ⟨c0s, hc0s1, hsc⟩ := UpperA5FPRange.scale_small P.toCutoffParams (L := 2 * L) (by linarith only [hL])
  have hevall : ∀ᶠ c : ℝ in atTop, (∃ (W : ℝ) (e : ℝ → ℝ), 3 ≤ W ∧ wr * c ^ (2 / 3 : ℝ) ≤ W ∧ W ≤ 7 * c ^ (2 / 3 : ℝ) ∧
          (lam c / kappaComb + delta P.toCutoffParams c) * W ≤ τ1 ∧ xsf P.toCutoffParams c ≤ xiStar + 1 ∧
          ContDiff ℝ 2 e ∧ B0 / (c * (lam c / kappaComb)) ≤ 1 / 4 ∧ B1 / c ≤ 1 / 4 ∧
          (∀ w : ℝ, |w| ≤ W → |e w| ≤ B0 / (c * (lam c / kappaComb)) ∧ |deriv e w| ≤ B1 / c ∧
            |deriv (deriv e) w| ≤ B2 * (lam c / kappaComb) / c) ∧
          (∀ w ∈ Icc (-(1 / 2) : ℝ) W, kappaComb * σf P.toCutoffParams c (G (lam c / kappaComb * w)) = w + e w) ∧
          G (lam c / kappaComb * W) = xsf P.toCutoffParams c ∧
          kappaComb * σf P.toCutoffParams c (xsf P.toCutoffParams c) = W + e W ∧
          kappaComb * σf P.toCutoffParams c (xsf P.toCutoffParams c) ≤ kappaComb * τ0 / (2 * lam c) / 8 ∧
          xiStar - rs ≤ G (lam c / kappaComb * (-(1 / 2))) ∧
          (∀ u ∈ Icc (xiStar - rs) (G (lam c / kappaComb * (-(1 / 2)))), kappaComb * σf P.toCutoffParams c u ≤ 0)) ∧
        cη ≤ c ∧ cF ≤ c ∧ c0i ≤ c ∧ c0s ≤ c ∧ 2 / r0 ≤ betaTip * c ^ (2 / 3 : ℝ) ∧ 1 / ε ≤ betaTip * c ^ (2 / 3 : ℝ) ∧
        Real.log c ≤ c ^ (1 / 3 : ℝ) ∧ 3 ≤ c := by
    filter_upwards [hev, eventually_ge_atTop cη, eventually_ge_atTop cF, eventually_ge_atTop c0i, eventually_ge_atTop c0s,
      rpow_ge (M := 2 / r0) hβ (by norm_num : (0 : ℝ) < 2 / 3), rpow_ge (M := 1 / ε) hβ (by norm_num : (0 : ℝ) < 2 / 3),
      log_le_rpow (by norm_num : (0 : ℝ) < 1 / 3), eventually_ge_atTop (3 : ℝ)] with c h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨by simpa only [] using h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hcbev := hcb rs hrs hrsc' P.toCutoffParams hν1
  obtain ⟨c0, hc0⟩ := eventually_atTop.1 (hevall.and hcbev)
  refine ⟨KI + Kb1 + Kb2, c0, by positivity, ?_⟩
  intro c hc d hd hS Cpre hCp hCpK hE4
  obtain ⟨⟨⟨W, e, hW3, hWlo, hWhi, hsWτ, hhi1, he2, he0, hB1c, heb, hV, hGW, hVhi, hRb, hlo, hzero⟩, hcη, hcF, hc0i', hc0s',
    hr0', hε', hlogt, hc3⟩, hcb'⟩ := hc0 c hc
  obtain ⟨A, g1, Mw, hMw0, hMwC, hNR, hσR, hAd, hAb, hAid, hg1, hTay⟩ := hS
  obtain ⟨hlo0, hxihi, hN2, -, hS10, hL10, hLrs, hU, hσd, hσc⟩ := hcb'
  have hc0' : 0 < c := by linarith only [hc3]
  have hc1' : 1 < c := by linarith only [hc3]
  set t : ℝ := c ^ (1 / 3 : ℝ) with ht
  have h8 : 1 ≤ t := Real.one_le_rpow (by linarith only [hc3]) (by norm_num)
  have ht0 : 0 < t := by linarith only [h8]
  have hct : c = t ^ 3 := by rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hc0'.le]; norm_num
  have hct2 : c ^ (2 / 3 : ℝ) = t ^ 2 := by rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hc0'.le]; norm_num
  have hs : lam c / kappaComb = (betaTip * t ^ 2)⁻¹ := by rw [UpperA5FPRange.lam_div_kappa hc0', hct2]
  have hs0 : 0 < lam c / kappaComb := by rw [hs]; positivity
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hl0 : 0 < lam c := by
    have := mul_pos hs0 hκ; rwa [div_mul_cancel₀ _ hκ.ne'] at this
  obtain ⟨hδ0, hδ4, hsL⟩ := hsc c hc0s'
  have hsr : lam c / kappaComb < r0 := by
    have h1 : (betaTip * t ^ 2)⁻¹ ≤ r0 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by positivity), ← hct2]
      calc (r0 / 2)⁻¹ = 2 / r0 := by field_simp
        _ ≤ _ := hr0'
    rw [hs]; linarith only [h1, hr0]
  have hsε : lam c / kappaComb ≤ ε := by
    rw [hs, ← hct2, inv_le_comm₀ (by positivity) hε]
    calc ε⁻¹ = 1 / ε := by rw [one_div]
      _ ≤ _ := hε'
  have hlohi : xiStar - rs ≤ xsf P.toCutoffParams c := by linarith only [hxihi, hrs]
  have hκσhi : kappaComb * σf P.toCutoffParams c (xsf P.toCutoffParams c) = -airyZero (Nsplit P.toCutoffParams c) := by
    have := hU
    linarith only [this]
  have hσhi : 10 ≤ kappaComb * σf P.toCutoffParams c (xsf P.toCutoffParams c) := by
    rw [hκσhi]; have := hS10; rwa [abs_of_neg (airyZero_neg _)] at this
  have hσlo : kappaComb * σf P.toCutoffParams c (xiStar - rs) ≤ -10 := by
    have := hL10
    linarith only [this]
  have hLrs' : kappaComb * rs / (8 * lam c) ≤ -(kappaComb * σf P.toCutoffParams c (xiStar - rs)) := by
    exact hLrs
  have hmem : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, xiStar - rs ≤ G (lam c / kappaComb * w) ∧
      G (lam c / kappaComb * w) ≤ xsf P.toCutoffParams c := fun w hw => by
    have hm1 : -ε < lam c / kappaComb * (-(1 / 2)) := by nlinarith only [hs0, hε, hsε]
    refine ⟨hlo.trans (UpperA5FPWinGeom.G_mono hG hm1 (by nlinarith only [hs0, hw.1])), ?_⟩
    rw [← hGW]
    exact UpperA5FPWinGeom.G_mono hG (by nlinarith only [hs0, hε, hsε, hw.1]) (by nlinarith only [hs0, hw.2])
  have hrange : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, G (lam c / kappaComb * w) ∈ Icc (xiStar / 2) (xiStar + 1) := fun w hw =>
    ⟨by linarith only [(hmem w hw).1, hrsξ], by linarith only [(hmem w hw).2, hhi1]⟩
  have hℓ1 : 1 ≤ Real.log c := one_le_log hc3
  have hcs : c * (lam c / kappaComb) = t / betaTip := by
    rw [hs]
    calc c * (betaTip * t ^ 2)⁻¹ = t ^ 3 * (betaTip * t ^ 2)⁻¹ := by rw [← hct]
      _ = t / betaTip := by field_simp
  have he0eq : B0 / (c * (lam c / kappaComb)) = B0 * betaTip / t := by
    rw [hcs]; field_simp
  have hcm13 : c ^ (-(1 / 3) : ℝ) = t⁻¹ := by rw [Real.rpow_neg hc0'.le, ht]
  have hδeq : delta P.toCutoffParams c = P.toCutoffParams.Kδ * Real.log c / t ^ 3 := by
    unfold delta
    rw [Real.rpow_neg_one, ← hct]; ring
  have hηeq : Kη * (Real.log c / c) = Kη * Real.log c / t ^ 3 := by rw [← hct]; ring
  have hsb : slitBandScale c = alphaC / cStar / t := by
    unfold slitBandScale; rw [hcm13]; ring
  have h43 : c ^ (-(4 / 3) : ℝ) = (t ^ 4)⁻¹ := by
    rw [Real.rpow_neg hc0'.le, ht, ← Real.rpow_natCast, ← Real.rpow_mul hc0'.le]; norm_num
  have hWlo2 : wr * t ^ 2 ≤ W := by rw [← hct2]; exact hWlo
  have hWhi2 : W ≤ 7 * t ^ 2 := by rw [← hct2]; exact hWhi
  have hW0 : 0 < W := by linarith only [hW3]
  have hGpos : ∀ w : ℝ, 0 < w → xiStar < G (lam c / kappaComb * w) := fun w hw => by
    have hsw := mul_pos hs0 hw
    have hge : G 0 ≤ G (lam c / kappaComb * w) :=
      UpperA5FPWinGeom.G_mono hG (by linarith only [hε]) hsw.le
    rw [hGξ] at hge
    refine lt_of_le_of_ne hge (fun h => ?_)
    have h1 := (hG (lam c / kappaComb * w) (by linarith only [hsw, hε])).2.1
    have h2 := (hG 0 (by linarith only [hε])).2.1
    rw [hGξ] at h2
    rw [← h] at h1
    linarith only [h1, h2, hsw]
  have hCder : ∀ x ∈ Icc (xiStar - rs) (xsf P.toCutoffParams c), |deriv Cpre x| ≤ C := fun x hx => (hE4 x hx).2.1
  have hCbd := UpperA5FPConstData.Cpre_bound hCp (lo := xiStar - rs) (hi := xsf P.toCutoffParams c)
    (by linarith only [hrs]) hxihi.le hCder hCpK
  have hBp : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, |Cpre (G (lam c / kappaComb * w))| ≤ Bpre := fun w hw => by
    refine (hCbd _ ⟨(hmem w hw).1, (hmem w hw).2⟩).trans ?_
    have h2 : xsf P.toCutoffParams c - (xiStar - rs) ≤ 2 + xiStar := by linarith only [hhi1, hrsξ, hxi]
    have h3 := mul_nonneg (by linarith only [hC] : (0 : ℝ) ≤ C) (sub_nonneg.2 h2)
    linarith only [h3, hBpre]
  set F : ℝ → ℝ := fun x => windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ) with hFdef
  have hFw : ∀ w ∈ Icc (-(1 / 2) : ℝ) W, |F (G (lam c / kappaComb * w))| ≤ KF * Bpre ∧
      |deriv F (G (lam c / kappaComb * w))| ≤ KF * (Bpre + C) := fun w hw => by
    have := hFb c hcF hCp (B := Bpre) (C' := C) _ (hrange w hw) (hBp w hw) ((hCder _ ⟨(hmem w hw).1, (hmem w hw).2⟩))
    exact ⟨this.2.1, this.2.2⟩
  have hδp : 0 < delta P.toCutoffParams c := hδ0
  have hmax0 : 0 ≤ max (lam c / kappaComb) (delta P.toCutoffParams c) := le_max_of_le_left hs0.le
  have hLs : L * max (lam c / kappaComb) (delta P.toCutoffParams c) ≤ 1 / 2 := by
    have := mul_nonneg (by linarith only [hL] : (0 : ℝ) ≤ L) hmax0
    linarith only [hsL, this]
  have hsW' : max (lam c / kappaComb) (delta P.toCutoffParams c) * W ≤ τ1 :=
    le_trans (mul_le_mul_of_nonneg_right (max_le (by linarith only [hδ0]) (by linarith only [hs0])) hW0.le) hsWτ
  have hD2 : ∀ w ∈ Ioc (0 : ℝ) W, |kGfin * phiOf F G (lam c / kappaComb) w * w ^ (-(1 / 2) : ℝ) -
      Tq c (yOfX (G (lam c / kappaComb * w))) (lam c / kappaComb * (deriv langerTau (G (lam c / kappaComb * w)))⁻¹)| ≤
      Kη * (Real.log c / c) * Tq c (yOfX (G (lam c / kappaComb * w)))
        (lam c / kappaComb * (deriv langerTau (G (lam c / kappaComb * w)))⁻¹) := fun w hw => by
    have hwm : w ∈ Icc (-(1 / 2) : ℝ) W := ⟨by linarith only [hw.1], hw.2⟩
    have hxI : G (lam c / kappaComb * w) ∈ Icc (xiStar - rs) (xsf P.toCutoffParams c) := ⟨(hmem w hwm).1, (hmem w hwm).2⟩
    obtain ⟨-, -, hCtip, hCband⟩ := hE4 _ hxI
    have hxg := hGpos w hw.1
    have hew := (heb w (abs_le.2 ⟨by linarith only [hw.1, hW3], hw.2⟩)).1
    have habs : |kappaComb * σf P.toCutoffParams c (G (lam c / kappaComb * w)) - w| ≤ B0 / (c * (lam c / kappaComb)) := by
      have : kappaComb * σf P.toCutoffParams c (G (lam c / kappaComb * w)) - w = e w := by rw [hV w hwm]; ring
      rw [this]; exact hew
    have hab : |windowCpreLimitOf D (G (lam c / kappaComb * w))| = 2 * Real.sqrt (2 / (3 * G (lam c / kappaComb * w))) *
        |(D.B0ev (-(aOfX (G (lam c / kappaComb * w)) : ℂ)) (aOfX (G (lam c / kappaComb * w)) : ℂ)).re| := by
      unfold windowCpreLimitOf
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (2 / (3 * G (lam c / kappaComb * w))))]
    have htip : |Cpre (G (lam c / kappaComb * w)) - windowCpreLimitOf D (G (lam c / kappaComb * w))| ≤
        C * (delta P.toCutoffParams c + c⁻¹) * |windowCpreLimitOf D (G (lam c / kappaComb * w))| := by
      rw [hab]; exact hCtip hxg.le
    exact hd2 c hcη d hd Cpre hxg (by linarith only [(hmem w hwm).2, hhi1]) hw.1 (hG _ (by have := mul_pos hs0 hw.1; linarith only [this, hε])).2.1
      (div_nonneg hB0.le (mul_pos hc0' hs0).le) (le_of_eq (by rw [he0eq, hcm13, div_eq_mul_inv])) habs htip hCband
  have hX : ∀ w ∈ Ioc (0 : ℝ) W, ∃ x ∈ Icc (xiStar - rs) (xsf P.toCutoffParams c), x = langerTauInv (lam c / kappaComb * w) ∧
      kappaComb * σf P.toCutoffParams c x = w + e w := fun w hw => by
    have hwm : w ∈ Icc (-(1 / 2) : ℝ) W := ⟨by linarith only [hw.1], hw.2⟩
    exact ⟨G (lam c / kappaComb * w), ⟨(hmem w hwm).1, (hmem w hwm).2⟩, hG0 _ (mul_pos hs0 hw.1).le, hV w hwm⟩
  have hI1c := hI1 (P := P.toCutoffParams) (G := G) (σ := σf P.toCutoffParams c) (cw := cwf P.toCutoffParams c)
    (hi := xsf P.toCutoffParams c) hc0i' hWlo hWhi hW3 he2 he0 hB1c heb hVhi hRb hσd hσc hσlo hσhi hLrs' hlohi
    hMw0 hMwC (by linarith only [hδ4]) hAd hAb (fun x hx => hAid x hx.1 hx.2) (fun x hx => hσR x hx.1 hx.2) hg1 hTay hX
  have hcwW : ∀ w ∈ Ioc (0 : ℝ) W, cwf P.toCutoffParams c (langerTauInv (lam c / kappaComb * w)) =
      windowCombWeight P.toCutoffParams c (langerTauInv (lam c / kappaComb * w)) := fun w hw => by
    apply hcwslit
    have h1 := hGpos w hw.1
    rw [hG0 _ (mul_pos hs0 hw.1).le] at h1
    exact h1.le
  have hcore' := hcore P.toCutoffParams hc0' hδp hδ4 hsr (max (lam c / kappaComb) (delta P.toCutoffParams c))
    (le_max_left _ _) (le_max_right _ _) hLs (G := G) (ε := ε) (a := ε / (lam c / kappaComb))
    (lo := xiStar - rs) (hi := xsf P.toCutoffParams c) (W := W) (F0 := KF * Bpre) (F1 := KF * (Bpre + C)) (m := m) (M2 := M2)
    (e0 := B0 / (c * (lam c / kappaComb))) (d1 := B1 / c) (E1 := KI * (Real.log c / t ^ 4)) (η := Kη * (Real.log c / c))
    (I1 := ∫ x in (xiStar - rs)..(xsf P.toCutoffParams c), cwf P.toCutoffParams c x *
      (fAiry ((-(kappaComb * σf P.toCutoffParams c x) : ℝ) : ℂ)).re * (kappaComb * deriv (σf P.toCutoffParams c) x))
    (F := F) (e := e) (σ := σf P.toCutoffParams c) (cw := cwf P.toCutoffParams c) hG hε hG0 hGξ
    (by rw [lt_div_iff₀ hs0]; linarith only [hs0, hsε])
    (le_of_eq (by field_simp))
    (UpperA5FPConstData.F_cdOf D hc0' hCp) he2 hW3 hsW' hm
    (div_nonneg hB0.le (mul_pos hc0' hs0).le) he0 (div_nonneg hB1.le hc0'.le) hB1c
    (mul_nonneg hKη (div_nonneg (by linarith only [hℓ1]) hc0'.le))
    (fun w hw => ⟨(heb w (abs_le.2 ⟨by linarith only [hw.1, hW3], hw.2⟩)).1, (heb w (abs_le.2 ⟨by linarith only [hw.1, hW3], hw.2⟩)).2.1⟩)
    hV hlo hGW hzero
    (fun w hw => (hmM _ (hrange w hw)).1) (fun w hw => (hmM _ (hrange w hw)).2)
    (fun w hw => (hFw w hw).1) (fun w hw => (hFw w hw).2) hD2
    hcwW (fun Au hAu2 hAuw => hI1c Au hAu2 hAuw)
  have hg := hgb (t := t) (W := W) (s := lam c / kappaComb) (e0 := B0 / (c * (lam c / kappaComb))) (d1 := B1 / c) h8
    (by rw [hs, one_div]) he0eq (by rw [← hct]) hW3 hWlo2 hWhi2
  have hs'le : max (lam c / kappaComb) (delta P.toCutoffParams c) ≤ (1 / betaTip + P.toCutoffParams.Kδ) / t ^ 2 := by
    refine max_le ?_ ?_
    · have e1 : (betaTip * t ^ 2)⁻¹ = (1 / betaTip) / t ^ 2 := by field_simp
      have e2 : 0 ≤ P.toCutoffParams.Kδ / t ^ 2 := by positivity
      rw [hs, e1, add_div]; linarith only [e2]
    · have h1 : P.toCutoffParams.Kδ * Real.log c / t ^ 3 ≤ P.toCutoffParams.Kδ / t ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_nonneg (mul_nonneg hKδ.le (sq_nonneg t)) (sub_nonneg.2 hlogt)
        linarith only [this]
      have h2 : P.toCutoffParams.Kδ / t ^ 2 ≤ (1 / betaTip + P.toCutoffParams.Kδ) / t ^ 2 := by
        gcongr; linarith only [one_div_pos.2 hβ]
      rw [hδeq]; exact h1.trans h2
  have hf := hfb (t := t) (ℓ := Real.log c) (W := W) (s' := max (lam c / kappaComb) (delta P.toCutoffParams c))
    (δ := delta P.toCutoffParams c) (η := Kη * (Real.log c / c)) (sb := slitBandScale c) h8 hℓ1 hlogt hmax0 hs'le hδeq hηeq hsb
    hWlo2 hWhi2 hW0
  have ht4 : 0 < t ^ 4 := by positivity
  have e1 : (KI + Kb1 + Kb2) * ((t ^ 4)⁻¹ * Real.log c) =
      KI * (Real.log c / t ^ 4) + Kb1 * Real.log c / t ^ 4 + Kb2 * Real.log c / t ^ 4 := by ring
  have e2 : Kb1 / t ^ 4 ≤ Kb1 * Real.log c / t ^ 4 := by
    gcongr; nlinarith only [hKb1, hℓ1]
  rw [h43, e1]
  linarith only [hcore', hg, hf, e2]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinal.finitePartWindowGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finitePartWindowGen

theorem finitePartWindow (τ0 a0 : ℝ) (h0 : 0 < τ0) (_h1 : 1 ≤ a0) : FinitePartWindow τ0 a0 := by
  have hsite : ∀ {rs C : ℝ} {P : UpperParams} {c d : ℝ} {C' a0' : ℝ},
      SiteModelOut τ0 a0' rs C C' P c d → FPSite τ0 rs C P.toCutoffParams c (sigmaHat P.toCutoffParams c)
        (xsplit P.toCutoffParams c) (windowCombWeight P.toCutoffParams c) := fun {rs C P c d C' a0'} hS => by
    obtain ⟨A, g1, Mw, Km, Kw, mt, Wf, hMw0, hMwC, -, -, hNR, hσR, hAd, hAb, hAid, hg1, hTay, -⟩ := hS
    exact ⟨A, g1, Mw, hMw0, hMwC, hNR, hσR, hAd, hAb, hAid, hg1, hTay⟩
  obtain ⟨rg, ν1, hrg, hν1, h⟩ := finitePartWindowGen OuterStrip.virasoroUpperDatum (σf := sigmaHat) (xsf := xsplit)
    (chif := chi1) (cwf := windowCombWeight) (ψ := psiDelta) (fun _ _ _ => rfl) UpperE7.psiDelta_smooth
    UpperE10Disc.psiDelta_zero_uniform UpperA5FPWinGeom.winChartBounds_virasoro
    (fun P hν => UpperE1.xsplit_ge P hν) (fun P0 => UpperA5Chi1Le.chi1_le_of_sigma P0) (fun _ _ _ _ => rfl) τ0 h0
  refine ⟨rg, ν1, hrg, hν1, fun P hP rs hrs hrsr C Cm Cb hC hCm hCb => ?_⟩
  obtain ⟨K, c0, hK, hh⟩ := h P hP rs hrs hrsr C Cm Cb hC hCm hCb
  refine ⟨K, c0, hK, fun c hc C' d hd hS Cpre hCp hCpK hE4 => ?_⟩
  have h2 := hh c hc d hd (hsite hS) Cpre hCp hCpK hE4
  simpa only [windowPhysicalWeightOf_virasoro] using h2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinal.finitePartWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finitePartWindow

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinal
