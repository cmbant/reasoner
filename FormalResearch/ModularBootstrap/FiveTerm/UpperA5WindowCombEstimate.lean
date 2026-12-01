module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowRate

/-! The uniform Airy-product quadrature in the C14 window. -/

@[expose] public section

open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombEstimate

open UpperDesign UpperE8 UpperA5WindowChart UpperA5WindowCombQuad UpperA5WindowRate
open FormalResearch.Special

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

/-- The E8 contour formula and E10 amplitude give the uniform comb
quadrature, with the first sample removed using E8vi. -/
theorem window_comb_quadrature_of (h8 : E8) (h8vi : E8vi) (h10 : E10) :
    UniformEstBuf fun rs _ C P c d => C14CombDefect rs C P c d := by
  obtain ⟨r8, hr8, h8⟩ := h8
  obtain ⟨rv, hrv, hv⟩ := h8vi
  obtain ⟨τ0, _, ra, hra, ha⟩ := h10
  obtain ⟨rg, hrg, _, hgeo⟩ := window_chart_bounds
  obtain ⟨Cf, hCf, hquad⟩ := comb_defect_in_x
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
  refine ⟨Q, hQ, fun D hD => ?_⟩
  obtain ⟨c8, h8ev⟩ := h8 D hD
  obtain ⟨cv, hvev⟩ := hv P hP hpv D hD
  obtain ⟨ca, haev⟩ := ha P hP hpa D hD
  obtain ⟨cl, _, hl⟩ := UpperE1.lam_le_of_large (ε := 1) one_pos
  have hmax : ∀ᶠ c : ℝ in atTop,
      ∀ d : ℝ, |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c → C14CombDefect rs Q P c d := by
    filter_upwards [eventually_ge_atTop c8, eventually_ge_atTop cv, eventually_ge_atTop ca,
      eventually_ge_atTop cl, eventually_ge_atTop (3 : ℝ), hgeo rs hrs hrsrg P0 hν, hrate D hD,
      eventually_ge_atTop ((16 * P0.Kδ) ^ 2 + 1)] with c hc8 hcv hca hcl hc3 hG hrate hδ4 d hd
    have hc : 0 < c := by linarith only [hc3]
    have hc1 : 1 ≤ c := by linarith only [hc3]
    have hNlog := one_le_log_three hc3
    have hd0 : |(0 : ℝ)| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c := by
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

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombEstimate.window_comb_quadrature_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_comb_quadrature_of

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombEstimate
