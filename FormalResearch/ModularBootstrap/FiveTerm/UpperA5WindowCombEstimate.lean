module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowRate
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8vi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10Final

/-! The uniform Airy-product quadrature in the C14 window (`cts:upper-vac`, `ctu:upper-transfer`). -/

@[expose] public section

open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombEstimate

open UpperDesign OuterStrip UpperE8 UpperE10 UpperA5WindowChart UpperA5HatChart
open UpperA5WindowDensity UpperA5WindowCombQuad UpperA5WindowRate
open FormalResearch.Special

/-- Bridge from Virasoro `E8` to `E8Of virasoroUpperDatum` via `wtipOf_virasoro_eventually`. -/
theorem e8Of_of_virasoro (h8 : E8) : E8Of virasoroUpperDatum := by
  obtain ⟨r0, hr0, hS⟩ := h8
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨{ R with ν0max := min R.ν0max (kTip / 10) }, lt_min hR (by positivity), fun P0 hP0 => ?_⟩
  have hok0 : R.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hRP P0 hok0
  obtain ⟨cv, -, hvir⟩ := wtipOf_virasoro_eventually P0 hν
  refine ⟨C, hC, fun P hPP hRok => ?_⟩
  obtain ⟨C', hC', hD⟩ := hP P hPP ⟨hPP ▸ hok0, hRok.2.1, hRok.2.2⟩
  refine ⟨C', hC', fun Dv hDv => ?_⟩
  obtain ⟨c0', hP1c⟩ := hD Dv hDv
  refine ⟨max c0' cv, fun c hc d hd => ?_⟩
  have h1 := hP1c c ((le_max_left _ _).trans hc) d hd
  obtain ⟨-, -, hW, hPi, hco, hσ⟩ := hvir c ((le_max_right _ _).trans hc)
  subst hPP
  dsimp only at h1 ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hW P rfl d] using c1
  · simpa only [hW P rfl d, hPi P rfl] using c2
  · simpa only [hPi P rfl] using c3
  · simpa only [hPi P rfl] using c4
  · intro n hn hn2
    have hco_n := (hco P rfl n (by have := P.two_le_n0; omega) hn2).1
    have h5 := c5 n hn hn2
    rwa [← hPi P rfl n, ← hco_n] at h5
  · simpa only [hW P rfl d] using c6
  · rw [← hσ] at c7
    simpa only [hW P rfl d, hPi P rfl] using c7

/-- Bridge from Virasoro `E8vi` to `E8viOf virasoroUpperDatum` via `wtipOf_virasoro_eventually`. -/
theorem e8viOf_of_virasoro (h8vi : E8vi) : E8viOf virasoroUpperDatum := by
  obtain ⟨r0, hr0, hS⟩ := h8vi
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrs' => ?_⟩
  obtain ⟨R, hR, hRP⟩ := hS rs hrs hrs'
  refine ⟨{ R with ν0max := min R.ν0max (kTip / 10) }, lt_min hR (by positivity), fun P0 hP0 => ?_⟩
  have hok0 : R.ok0 P0 := ⟨hP0.1.trans (min_le_left _ _), hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hRP P0 hok0
  obtain ⟨cv, -, hvir⟩ := wtipOf_virasoro_eventually P0 hν
  refine ⟨C, hC, fun P hPP hRok Dv hDv => ?_⟩
  obtain ⟨c0', hP1c⟩ := hP P hPP ⟨hPP ▸ hok0, hRok.2.1, hRok.2.2⟩ Dv hDv
  refine ⟨max c0' cv, fun c hc d hd => ?_⟩
  have h1 := hP1c c ((le_max_left _ _).trans hc) d hd
  obtain ⟨-, -, hW, -, -, -⟩ := hvir c ((le_max_right _ _).trans hc)
  simpa only [hW P hPP d] using h1

/-- Bridge from Virasoro `E10` to `E10Of virasoroOuterTipDatum virasoroTipThermalDatum` via
`virasoro_tip_window_eq` and `xsplitOf_virasoro_pos`. -/
theorem e10Of_of_virasoro (h10 : E10) :
    E10Of virasoroOuterTipDatum virasoroTipThermalDatum := by
  obtain ⟨τ0, hτ0, r0, hr0, hE⟩ := h10
  obtain ⟨ρ, hρ, hwin⟩ := UpperE7.virasoro_tip_window_eq
  refine ⟨τ0, hτ0, min r0 (ρ / 2), lt_min hr0 (half_pos hρ), fun rs hrs hrsr => ?_⟩
  have hrsρ : rs ≤ ρ / 2 := hrsr.trans (min_le_right _ _)
  obtain ⟨R, hR, hP0⟩ := hE rs hrs (hrsr.trans (min_le_left _ _))
  refine ⟨R, hR, fun P₀ hP₀ => ?_⟩
  obtain ⟨C, hC, hP⟩ := hP0 P₀ hP₀
  refine ⟨C, hC, fun P hPe hPR D_ hD_ => ?_⟩
  obtain ⟨c0, hc0⟩ := hP P hPe hPR D_ hD_
  refine ⟨max c0 1, fun c hc d hd => ?_⟩
  have hcpos : 0 < c := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hc)
  have hxsp : UpperE1.xsplitOf virasoroOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c :=
    UpperE6.xsplitOf_virasoro_pos P.toCutoffParams hcpos
  have hxeq : ∀ x : ℝ, xiStar - rs ≤ x →
      UpperE1.sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c x = sigmaHat P.toCutoffParams c x ∧
      GgeoOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c x = Ggeo P.toCutoffParams c x := by
    intro x hx
    have hxρ : xiStar - ρ < x := by linarith only [hx, hrsρ, hρ]
    obtain ⟨hτ, hF⟩ := hwin P.toCutoffParams c x hxρ
    refine ⟨?_, ?_⟩
    · unfold UpperE1.sigmaHatOf sigmaHat; rw [hτ]
    · unfold GgeoOf Ggeo; rw [hF]; rfl
  obtain ⟨hRad, hchart, A, g1, hA, hAb, hident, hg, hjet⟩ := hc0 c ((le_max_left _ _).trans hc) d hd
  refine ⟨hRad, fun x hx1 hx2 => ?_, A, g1, hA, hAb, fun x hx1 hx2 => ?_, hg, hjet⟩
  · rw [(hxeq x hx1).1]
    exact hchart x hx1 (hxsp ▸ hx2)
  · rw [(hxeq x hx1).1, (hxeq x hx1).2]
    exact hident x hx1 (hxsp ▸ hx2)

/-- The weighted Airy-product contribution after subtracting the continuous Airy profile over
`D : UpperDatum` and `T : TipThermalDatum D.toOuterTipDatum` (`cts:upper-vac`,
`ctu:upper-transfer`). -/
def C14CombDefectOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (rs C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  |(∫ x in (xiStar - rs)..(UpperE1.xsplitOf D.toOuterTipDatum P0 c),
      windowCombWeightOf D.toOuterTipDatum T P0 c x *
        ((WtipOf D P c d (windowChartUOf D.toOuterTipDatum P0 c x : ℂ)).re -
          (fAiry (windowChartUOf D.toOuterTipDatum P0 c x : ℂ)).re) *
        (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P0 c) x)) + d -
    ∑ n ∈ Finset.Icc 2 N,
      windowCombWeightOf D.toOuterTipDatum T P0 c
        (UpperE1.chiTildeOf D.toOuterTipDatum P0 c n) * Pi0Of D P c n| ≤
    C * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- The weighted Airy-product contribution after subtracting the continuous
Airy profile. -/
def C14CombDefect (rs C : ℝ) (P : UpperParams) (c d : ℝ) : Prop :=
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  |(∫ x in (xiStar - rs)..(xsplit P0 c), windowCombWeight P0 c x *
      ((Wtip P c d (windowChartU P0 c x : ℂ)).re - (fAiry (windowChartU P0 c x : ℂ)).re) *
      (kappaComb * deriv (sigmaHat P0 c) x)) + d -
    ∑ n ∈ Finset.Icc 2 N, windowCombWeight P0 c (chiTilde P0 c n) * Pi0 P c n| ≤
    C * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- The `E8Of` contour formula and `E10Of` amplitude give the uniform comb quadrature over
`(D, T)`, with the first sample removed using `E8viOf` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem window_comb_quadrature_ofOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (h8 : E8Of D) (h8vi : E8viOf D) (h10 : E10Of D.toOuterTipDatum T) :
    UniformEstBuf fun rs _ C P c d => C14CombDefectOf D T rs C P c d := by
  obtain ⟨r8, hr8, h8⟩ := h8
  obtain ⟨rv, hrv, hv⟩ := h8vi
  obtain ⟨τ0, _, ra, hra, ha⟩ := h10
  obtain ⟨rg, hrg, _, hgeo⟩ := window_chart_boundsOf D.toOuterTipDatum
  obtain ⟨Cf, hCf, hquad⟩ := comb_defect_in_xOf D T
  refine ⟨min r8 (min rv (min ra rg)), lt_min hr8 (lt_min hrv (lt_min hra hrg)), ?_⟩
  intro rs hrs hrgm
  obtain ⟨R8, hR8, h8⟩ := h8 rs hrs (hrgm.trans (min_le_left _ _))
  obtain ⟨Rv, hRv, hv⟩ := hv rs hrs (hrgm.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨Ra, hRa, ha⟩ := ha rs hrs
    (hrgm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hrsrg : rs ≤ rg :=
    hrgm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let R : ParamRange :=
    ⟨min (min R8.ν0max Rv.ν0max) (min Ra.ν0max (kTip / 10)),
      fun ν => max (max (R8.Kmin ν) (Rv.Kmin ν)) (Ra.Kmin ν),
      max (max R8.CIlin Rv.CIlin) Ra.CIlin, max (max R8.n0min Rv.n0min) Ra.n0min⟩
  refine ⟨R, lt_min (lt_min hR8 hRv) (lt_min hRa (by have := kTip_pos; positivity)), ?_⟩
  intro P0 hP0
  have hok8 : R8.ok0 P0 :=
    ⟨hP0.1.trans ((min_le_left _ _).trans (min_le_left _ _)),
      ((le_max_left _ _).trans (le_max_left _ _)).trans hP0.2⟩
  have hokv : Rv.ok0 P0 :=
    ⟨hP0.1.trans ((min_le_left _ _).trans (min_le_right _ _)),
      ((le_max_right _ _).trans (le_max_left _ _)).trans hP0.2⟩
  have hoka : Ra.ok0 P0 :=
    ⟨hP0.1.trans ((min_le_right _ _).trans (min_le_left _ _)), (le_max_right _ _).trans hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C, hC, h8⟩ := h8 P0 hok8
  obtain ⟨Cvi, hCvi, hv⟩ := hv P0 hokv
  obtain ⟨M, hM, ha⟩ := ha P0 hoka
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCvi0 : 0 ≤ Cvi := zero_le_one.trans hCvi
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  let B := M * (2 + |airyZero 1| ^ 2) + |cSmTip| + (|g1GeoZero| + M) * |airyZero 1| / kappaComb
  have hB : 0 ≤ B := by dsimp only [B]; have := kappaComb_pos; positivity
  obtain ⟨Q, hQ, hrate⟩ := window_comb_error_budget P0 hrs hC0 hCvi0 hM0 hCf hB
  refine ⟨1, le_rfl, ?_⟩
  intro P hP hPR
  have hp8 : R8.ok P := ⟨hP ▸ hok8,
    (add_le_add le_rfl ((le_max_left _ _).trans (le_max_left _ _))).trans hPR.2.1,
    ((le_max_left _ _).trans (le_max_left _ _)).trans hPR.2.2⟩
  have hpv : Rv.ok P := ⟨hP ▸ hokv,
    (add_le_add le_rfl ((le_max_right _ _).trans (le_max_left _ _))).trans hPR.2.1,
    ((le_max_right _ _).trans (le_max_left _ _)).trans hPR.2.2⟩
  have hpa : Ra.ok P := ⟨hP ▸ hoka, (add_le_add le_rfl (le_max_right _ _)).trans hPR.2.1,
    (le_max_right _ _).trans hPR.2.2⟩
  obtain ⟨C', _, h8⟩ := h8 P hP hp8
  refine ⟨Q, hQ, fun Dv hD => ?_⟩
  obtain ⟨c8, h8ev⟩ := h8 Dv hD
  obtain ⟨cv, hvev⟩ := hv P hP hpv Dv hD
  obtain ⟨ca, haev⟩ := ha P hP hpa Dv hD
  obtain ⟨cl, _, hl⟩ := UpperE1.lam_le_of_large (ε := 1) one_pos
  have hmax : ∀ᶠ c : ℝ in atTop,
      ∀ d : ℝ, |d| ≤ Dv * c ^ (-(4 / 3) : ℝ) * Real.log c → C14CombDefectOf D T rs Q P c d := by
    filter_upwards [eventually_ge_atTop c8, eventually_ge_atTop cv, eventually_ge_atTop ca,
      eventually_ge_atTop cl, eventually_ge_atTop (3 : ℝ), hgeo rs hrs hrsrg P0 hν, hrate Dv hD,
      eventually_ge_atTop ((16 * P0.Kδ) ^ 2 + 1)] with c hc8 hcv hca hcl hc3 hG hrate hδ4 d hd
    have hc : 0 < c := by linarith only [hc3]
    have hc1 : 1 ≤ c := by linarith only [hc3]
    have hNlog := one_le_log_three hc3
    have hd0 : |(0 : ℝ)| ≤ Dv * c ^ (-(4 / 3) : ℝ) * Real.log c := by
      rw [abs_zero]
      have : 0 ≤ Real.log c := Real.log_nonneg hc1
      positivity
    subst P0
    obtain ⟨henv, hvac, -, -, -, hlocal, -⟩ := h8ev c hc8 d hd
    have hvac0 := (h8ev c hc8 0 hd0).2.1
    have hfirst := hvev c hcv d hd
    obtain ⟨hRad, hchart, A, g1, hA, hAb, hident, hg, hjet⟩ := haev c hca d hd
    obtain ⟨hlo, hhi, hN, ⟨hNlo, hNhi⟩, hS, hL, hLlo, huhi, hderiv, hcont, hχ⟩ := hG
    let ρ := kappaComb * τ0 / (2 * lam c)
    let Δ := B * (lam c + c⁻¹ * Real.log c)
    have hz : |airyZero 1| < ρ := by
      have h := airyZero_anti (m := 1) (n := Nsplit P.toCutoffParams c + 1) le_rfl (by omega)
      rw [abs_of_neg (airyZero_neg 1)]
      refine lt_of_le_of_lt (neg_le_neg h) ?_
      simpa only [abs_of_neg (airyZero_neg (Nsplit P.toCutoffParams c + 1))] using hRad
    have hδ := UpperE1.delta_lt_quarter P.toCutoffParams hδ4
    have hA1 : |(A (airyZero 1 : ℂ)).re - 1| ≤ Δ :=
      first_sample_amplitude_bound hc1 hM0 (UpperE8.lam_pos' hc).le (hl c hcl)
        hNlog (hδ.le.trans (by norm_num)) hz hg hjet
    have hq := hquad P (A := A) (Δ := Δ) (C' := C') hC0 hM0 (by linarith only [hrs, hhi]) hL hN hS hRad
      huhi (fun x hx => (hderiv x hx).1) hcont hχ henv hlocal hvac hvac0 hA hAb
      (fun x hx => ⟨by simpa only [abs_neg] using hchart x hx.1 hx.2, hident x hx.1 hx.2⟩) hA1 hfirst
    exact hq.trans (hrate hN hNlo hNhi hLlo le_rfl hd)
  exact Filter.eventually_atTop.mp hmax

/-- The E8 contour formula and E10 amplitude give the uniform comb quadrature, with the first
sample removed using E8vi (Virasoro specialization, re-derived from `window_comb_quadrature_ofOf`). -/
theorem window_comb_quadrature_of (h8 : E8) (h8vi : E8vi) (h10 : E10) :
    UniformEstBuf fun rs _ C P c d => C14CombDefect rs C P c d := by
  obtain ⟨r0, hr0, hOf⟩ :=
    window_comb_quadrature_ofOf virasoroUpperDatum virasoroTipThermalDatum
      (e8Of_of_virasoro h8) (e8viOf_of_virasoro h8vi) (e10Of_of_virasoro h10)
  obtain ⟨ρ, hρ, hwin⟩ := UpperE7.virasoro_tip_window_eq
  have hkt := kTip_pos
  refine ⟨min r0 (ρ / 2), lt_min hr0 (half_pos hρ), fun rs hrs hrsr => ?_⟩
  have hrsρ : rs ≤ ρ / 2 := hrsr.trans (min_le_right _ _)
  obtain ⟨R, hR, hP0⟩ := hOf rs hrs (hrsr.trans (min_le_left _ _))
  refine ⟨{ R with ν0max := min R.ν0max (kTip / 10) }, lt_min hR (by positivity), fun P₀ hP₀ => ?_⟩
  have hok0 : R.ok0 P₀ := ⟨hP₀.1.trans (min_le_left _ _), hP₀.2⟩
  have hν : P₀.ν0 ≤ kTip / 10 := hP₀.1.trans (min_le_right _ _)
  obtain ⟨C, hC, hP⟩ := hP0 P₀ hok0
  obtain ⟨cv, -, hvir⟩ := wtipOf_virasoro_eventually P₀ hν
  refine ⟨C, hC, fun P hPP hRok => ?_⟩
  obtain ⟨C', hC', hD⟩ := hP P hPP ⟨hPP ▸ hok0, hRok.2.1, hRok.2.2⟩
  refine ⟨C', hC', fun Dv hDv => ?_⟩
  obtain ⟨c0, hc0⟩ := hD Dv hDv
  obtain ⟨rxs, hrxs, cg, -, hgap⟩ := UpperE1.xsplit_ge P₀ hν
  obtain ⟨c1m, -, hm⟩ := UpperE1.mid_point P₀ hν
  refine ⟨max (max c0 cv) (max cg (max c1m 1)), fun c hc d hd => ?_⟩
  have hc0' : c0 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcv' : cv ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcg' : cg ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hcm' : c1m ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hcpos : 0 < c := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc)))
  have hdef := hc0 c hc0' d hd
  obtain ⟨-, -, hW, hPi, -, -⟩ := hvir c hcv'
  have hxsp : UpperE1.xsplitOf virasoroOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c :=
    UpperE6.xsplitOf_virasoro_pos P.toCutoffParams hcpos
  have hctfun : UpperE1.chiTildeOf virasoroOuterTipDatum P.toCutoffParams c = chiTilde P.toCutoffParams c :=
    UpperE6.chiTildeOf_virasoro_fun P.toCutoffParams hcpos
  have hhi_gt : xiStar - rs ≤ xsplit P.toCutoffParams c := by
    have := hPP ▸ hgap c hcg'; linarith only [this, hrxs, hrs]
  have hσ_eq : ∀ y : ℝ, xiStar - ρ < y →
      UpperE1.sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c y = sigmaHat P.toCutoffParams c y :=
    fun y hy => by unfold UpperE1.sigmaHatOf sigmaHat; rw [(hwin P.toCutoffParams c y hy).1]
  have hxeq : ∀ x : ℝ, xiStar - rs ≤ x →
      windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c x =
        windowCombWeight P.toCutoffParams c x ∧
      windowChartUOf virasoroOuterTipDatum P.toCutoffParams c x = windowChartU P.toCutoffParams c x ∧
      deriv (UpperE1.sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c) x =
        deriv (sigmaHat P.toCutoffParams c) x := by
    intro x hx
    have hxρ : xiStar - ρ < x := by linarith only [hx, hrsρ, hρ]
    obtain ⟨hτ, hF⟩ := hwin P.toCutoffParams c x hxρ
    refine ⟨?_, ?_, ?_⟩
    · unfold windowCombWeightOf windowCombWeight GgeoOf Ggeo; rw [hF]; rfl
    · unfold windowChartUOf windowChartU UpperE1.sigmaHatOf sigmaHat; rw [hτ]
    · exact Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Ioi_mem_nhds hxρ) fun y hy => hσ_eq y hy)
  unfold C14CombDefectOf at hdef
  unfold C14CombDefect
  dsimp only [virasoroUpperDatum_toOuterTipDatum] at hdef ⊢
  rw [hxsp] at hdef
  have hint : (∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
        windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c x *
          ((WtipOf virasoroUpperDatum P c d (windowChartUOf virasoroOuterTipDatum P.toCutoffParams c x : ℂ)).re -
            (fAiry (windowChartUOf virasoroOuterTipDatum P.toCutoffParams c x : ℂ)).re) *
          (kappaComb * deriv (UpperE1.sigmaHatOf virasoroOuterTipDatum P.toCutoffParams c) x)) =
      ∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c),
        windowCombWeight P.toCutoffParams c x *
          ((Wtip P c d (windowChartU P.toCutoffParams c x : ℂ)).re -
            (fAiry (windowChartU P.toCutoffParams c x : ℂ)).re) *
          (kappaComb * deriv (sigmaHat P.toCutoffParams c) x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hhi_gt] at hx
    obtain ⟨hw, hu, hd'⟩ := hxeq x hx.1
    rw [hw, hu, hd', hW P hPP d]
  have hsum : (∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeightOf virasoroOuterTipDatum virasoroTipThermalDatum P.toCutoffParams c
          (UpperE1.chiTildeOf virasoroOuterTipDatum P.toCutoffParams c n) *
          Pi0Of virasoroUpperDatum P c n) =
      ∑ n ∈ Finset.Icc 2 (Nsplit P.toCutoffParams c),
        windowCombWeight P.toCutoffParams c (chiTilde P.toCutoffParams c n) * Pi0 P c n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hctfun, hPi P hPP n]
    obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
    have hge : xiStar < chiTilde P.toCutoffParams c (n : ℝ) := by
      have := (hm c hcm' n hn2 (hPP ▸ hnN)).1
      rwa [← hPP] at this
    rw [(hxeq _ (by linarith only [hge, hrs])).1]
  rwa [hint, hsum] at hdef

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombEstimate.window_comb_quadrature_ofOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_comb_quadrature_ofOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombEstimate.window_comb_quadrature_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_comb_quadrature_of

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombEstimate
