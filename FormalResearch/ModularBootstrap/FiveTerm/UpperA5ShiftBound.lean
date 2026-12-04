module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5JrawBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatChart

/-! # A5 step (3.1e): the shift `τ̂ = τ + c^{-1} Ψ_δ(τ)` against `τ` (`cts:upper-vac`,
`ctu:upper-transfer`)

The general-weight `Of` statement `shift_boundsOf` lives in `UpperA5HatChart`; here the Virasoro
specialization `shift_bounds` is re-derived from it. Class: proved. -/

@[expose] public section

open Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5ShiftBound

open UpperDesign OuterStrip UpperE1 UpperA5HatChart FormalResearch.Special
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- Virasoro uniform shift bound `|τ̂(x) - τ(x)| ≤ C_Ψ / c` and derivative ratio on `x > ξ_*`
(re-derived from `UpperA5HatChart.shift_boundsOf virasoroOuterTipDatum`). -/
theorem shift_bounds (P : CutoffParams) : ∃ CΨ M c1 : ℝ, 0 < CΨ ∧ 0 < M ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, xiStar < x →
    |tauHat P c x - langerTau x| ≤ CΨ / c ∧ DifferentiableAt ℝ langerTau x ∧
      ∀ t1 : ℝ, HasDerivAt (tauHat P c) t1 x →
        ∃ ψ' : ℝ, |ψ'| ≤ M ∧ t1 = deriv langerTau x * (1 + c⁻¹ * ψ') := by
  obtain ⟨CΨ, M, c1, hCΨ, hM, hc1, hOf⟩ := shift_boundsOf virasoroOuterTipDatum P
  refine ⟨CΨ, M, c1, hCΨ, hM, hc1, fun c hc x hx => ?_⟩
  obtain ⟨hsub, hτd, hder⟩ := hOf c hc x hx
  rw [tauHatOf_virasoro P c hx.le] at hsub
  refine ⟨hsub, hτd, fun t1 ht1 => hder t1 ?_⟩
  refine ht1.congr_of_eventuallyEq ?_
  exact Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => tauHatOf_virasoro P c hy.le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ShiftBound.shift_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shift_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5ShiftBound
