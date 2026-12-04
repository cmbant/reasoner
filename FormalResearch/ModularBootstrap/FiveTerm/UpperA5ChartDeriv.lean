module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelJac
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Real

/-! # A5 step (3.1d): the derivative of the chart `χ̃` on the Airy range (`cts:upper-vac`,
`ctu:upper-transfer`)

The general-weight `Of` statements `sj1Of_eq` and `chart_derivOf` live in `UpperA5HatChart`; here
the Virasoro specializations `sj1_eq` and `chart_deriv` are re-derived from them. Class: proved. -/

@[expose] public section

open Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5ChartDeriv

open UpperDesign OuterStrip UpperE1 UpperE8 UpperA5HatChart FormalResearch.Special

/-- On `[1, N_split]`, the first taper jet `sj1` simplifies to `λ s_Ai'` (Virasoro specialization,
re-derived from `UpperA5HatChart.sj1Of_eq virasoroOuterTipDatum`). -/
theorem sj1_eq (P : CutoffParams) (c : ℝ) (t1 : ℝ → ℝ) {a : ℝ} (ha : 1 ≤ a) (haN : a ≤ (Nsplit P c : ℝ)) :
    sj1 P c t1 a = lam c * airySite1 a := by
  have hc0 : 0 < c := by
    by_contra hc
    push Not at hc
    have hfl : Nsplit P c = 0 := Nat.floor_eq_zero.mpr (by nlinarith [P.ν0_pos])
    simp only [hfl, Nat.cast_zero] at haN
    linarith only [ha, haN]
  rw [← sj1Of_virasoro P hc0 (by linarith only [ha]) t1]
  exact sj1Of_eq virasoroOuterTipDatum P c t1 ha haN

/-- Virasoro chart derivative `χ̃'(a) = λ s_Ai'(a) / τ̂'(χ̃_a)` on `1 ≤ a ≤ N_split` (re-derived from
`UpperA5HatChart.chart_derivOf virasoroOuterTipDatum`). -/
theorem chart_deriv (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∃ t1 : ℝ → ℝ, (∀ x : ℝ, xiStar < x → HasDerivAt (tauHat P c) (t1 x) x) ∧
      ∀ a : ℝ, 1 ≤ a → a ≤ (Nsplit P c : ℝ) →
        xiStar < chiTilde P c a ∧ 1 / 2 ≤ t1 (chiTilde P c a) ∧
        HasDerivAt (chiTilde P c) ((t1 (chiTilde P c a))⁻¹ * (lam c * airySite1 a)) a := by
  obtain ⟨c1, hc1, hOf⟩ := chart_derivOf virasoroOuterTipDatum P hν
  refine ⟨c1, hc1, fun c hc => ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (hc1.trans hc)
  obtain ⟨t1, ht1, hmain⟩ := hOf c hc
  have hfun : chiTildeOf virasoroOuterTipDatum P c = chiTilde P c :=
    UpperE6.chiTildeOf_virasoro_fun P hc0
  refine ⟨t1, fun x hx => ?_, fun a ha haN => ?_⟩
  · refine (ht1 x hx).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => (tauHatOf_virasoro P c hy.le).symm
  · simpa only [hfun] using hmain a ha haN

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ChartDeriv.chart_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_deriv

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5ChartDeriv
