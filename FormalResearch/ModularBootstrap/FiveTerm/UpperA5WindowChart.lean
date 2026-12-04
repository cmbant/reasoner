module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Real
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartPsi

/-! Uniform chart facts for the signed Airy window of C14 (`cts:upper-vac`,
`ctu:upper-transfer`). The general-weight `Of` statement `window_chart_boundsOf`
lives in `UpperA5HatChart`; here the Virasoro specialization `window_chart_bounds`
is re-derived from it via `virasoro_tip_window_eq` and `chiTildeOf_virasoro_pos`. -/

@[expose] public section

open Set Filter Topology
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowChart

open UpperDesign OuterStrip UpperE1 UpperE7 UpperA5HatChart FormalResearch.Special
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- The real argument of the window product. -/
noncomputable def windowChartU (P : CutoffParams) (c x : ℝ) : ℝ := -(kappaComb * sigmaHat P c x)

/-- The left endpoint has a fixed gap in the Langer coordinate. The right
endpoint and all the middle sites are exact Airy nodes (Virasoro specialization,
re-derived from `UpperA5HatChart.window_chart_boundsOf virasoroOuterTipDatum`). -/
theorem window_chart_bounds :
    ∃ r : ℝ, 0 < r ∧ r < xiStar ∧ ∀ rs : ℝ, 0 < rs → rs ≤ r →
      ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 →
        ∀ᶠ c : ℝ in atTop,
          let lo := xiStar - rs
          let hi := xsplit P c
          let N := Nsplit P c
          let L := windowChartU P c lo
          0 < lo ∧ xiStar < hi ∧
          2 ≤ N ∧ (P.ν0 * c / 2 ≤ (N : ℝ) ∧ (N : ℝ) ≤ P.ν0 * c) ∧
          10 ≤ |airyZero N| ∧
          10 ≤ L ∧ kappaComb * rs / (8 * lam c) ≤ L ∧
          windowChartU P c hi = airyZero N ∧
          (∀ x ∈ Icc lo hi, HasDerivAt (sigmaHat P c) (deriv (sigmaHat P c) x) x ∧
            1 / (4 * lam c) ≤ deriv (sigmaHat P c) x) ∧
          ContinuousOn (deriv (sigmaHat P c)) (Icc lo hi) ∧
          (∀ n ∈ Finset.Icc 2 N, chiTilde P c n ∈ Icc lo hi ∧ windowChartU P c (chiTilde P c n) = airyZero n) := by
  obtain ⟨r, hr, hrξ, hOf⟩ := window_chart_boundsOf virasoroOuterTipDatum
  obtain ⟨ρ, hρ, hwin⟩ := UpperE7.virasoro_tip_window_eq
  refine ⟨min r (ρ / 2), lt_min hr (half_pos hρ), (min_le_left _ _).trans_lt hrξ,
    fun rs hrs hrsr P hν => ?_⟩
  have hrsr' : rs ≤ r := hrsr.trans (min_le_left _ _)
  have hrsρ : rs ≤ ρ / 2 := hrsr.trans (min_le_right _ _)
  filter_upwards [hOf rs hrs hrsr' P hν, eventually_ge_atTop (1 : ℝ)] with c hc hc1
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc1
  have hxsp : xsplitOf virasoroOuterTipDatum P c = xsplit P c := UpperE6.xsplitOf_virasoro_pos P hc0
  have hσ_eq : ∀ y : ℝ, xiStar - ρ < y →
      sigmaHatOf virasoroOuterTipDatum P c y = sigmaHat P c y := fun y hy => by
    unfold sigmaHatOf sigmaHat
    rw [(hwin P c y hy).1]
  have hU_eq : ∀ y : ℝ, xiStar - ρ < y →
      windowChartUOf virasoroOuterTipDatum P c y = windowChartU P c y := fun y hy => by
    unfold windowChartUOf windowChartU
    rw [hσ_eq y hy]
  have hev : ∀ x : ℝ, xiStar - rs ≤ x →
      sigmaHatOf virasoroOuterTipDatum P c =ᶠ[𝓝 x] sigmaHat P c := fun x hx =>
    Filter.eventually_of_mem (Ioi_mem_nhds (show xiStar - ρ < x by linarith only [hx, hrsρ, hρ]))
      fun y hy => hσ_eq y hy
  obtain ⟨hlo0, hhi, hN, hNbd, hS, hL10, hL, huhi, hderiv, hcont, hnodes⟩ := hc
  rw [hxsp] at hhi huhi hderiv hcont hnodes
  have hloρ : xiStar - ρ < xiStar - rs := by linarith only [hrsρ, hρ]
  have hhiρ : xiStar - ρ < xsplit P c := by linarith only [hhi, hρ]
  have hder_eq : ∀ x ∈ Icc (xiStar - rs) (xsplit P c),
      deriv (sigmaHatOf virasoroOuterTipDatum P c) x = deriv (sigmaHat P c) x :=
    fun x hx => (hev x hx.1).deriv_eq
  refine ⟨hlo0, hhi, hN, hNbd, hS, by rwa [hU_eq _ hloρ] at hL10, by rwa [hU_eq _ hloρ] at hL,
    by rwa [hU_eq _ hhiρ] at huhi, fun x hx => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨hd, hb⟩ := hderiv x hx
    rw [hder_eq x hx] at hd hb
    exact ⟨hd.congr_of_eventuallyEq (hev x hx.1).symm, hb⟩
  · exact hcont.congr fun x hx => (hder_eq x hx).symm
  · obtain ⟨hmem, hval⟩ := hnodes n hn
    have hct : chiTildeOf virasoroOuterTipDatum P c (n : ℝ) = chiTilde P c (n : ℝ) :=
      UpperE6.chiTildeOf_virasoro_pos P hc0 (n : ℝ)
    rw [hct] at hmem hval
    exact ⟨hmem, by rwa [hU_eq _ (lt_of_lt_of_le hloρ hmem.1)] at hval⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowChart.window_chart_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_chart_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowChart
