module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDvX

/-! # A5 step (3.2b): integration by parts of the `P` term in the physical variable `x`

`pterm_ibp`: with `Pt x = P(v x, τ x)` (continuous on `[lo, hi]`, differentiable off the single point `x0` with `v x0 = 0`),
`∫ u (∂_v P) v' = [u Pt] - ∫ u' Pt - ∫ u (∂_τ P) τ'`.  The three integrands are assumed interval integrable (proved in `UpperA5HatPterm` from the size bounds).
x-form of `UpperA5WindowLaplace.window_variable_pprim_ibp`, without inverting the chart.  Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPtermIbp

open UpperDesign FormalResearch.Special UpperA5WindowLaplace UpperA5HatDvX UpperA5HatPprim

theorem pterm_ibp (h : E4cAll) {lo x0 hi : ℝ} (hl : lo ≤ x0) (hh : x0 ≤ hi) {v v' τ τ' u u' : ℝ → ℝ}
    (hvc : ContinuousOn v (Icc lo hi)) (hτc : ContinuousOn τ (Icc lo hi)) (huc : ContinuousOn u (Icc lo hi))
    (hvd : ∀ x ∈ Ioo lo hi, HasDerivAt v (v' x) x) (hτd : ∀ x ∈ Ioo lo hi, HasDerivAt τ (τ' x) x)
    (hud : ∀ x ∈ Ioo lo hi, HasDerivAt u (u' x) x)
    (hτr : ∀ x ∈ Icc lo hi, 0 < τ x ∧ τ x < 1) (hv0 : ∀ x ∈ Icc lo hi, x ≠ x0 → v x ≠ 0)
    (h1 : IntervalIntegrable (fun x => u x * (windowPprimDv (v x) (τ x) * v' x)) volume lo hi)
    (h2 : IntervalIntegrable (fun x => u' x * Pprim (v x) (τ x)) volume lo hi)
    (h3 : IntervalIntegrable (fun x => u x * (deriv (fun t => Pprim (v x) t) (τ x) * τ' x)) volume lo hi) :
    (∫ x in lo..hi, u x * (windowPprimDv (v x) (τ x) * v' x)) =
      u hi * Pprim (v hi) (τ hi) - u lo * Pprim (v lo) (τ lo) -
        (∫ x in lo..hi, u' x * Pprim (v x) (τ x)) -
          ∫ x in lo..hi, u x * (deriv (fun t => Pprim (v x) t) (τ x) * τ' x) := by
  let F : ℝ → ℝ := fun x => u x * Pprim (v x) (τ x)
  let F' : ℝ → ℝ := fun x => u x * (windowPprimDv (v x) (τ x) * v' x) + u' x * Pprim (v x) (τ x) +
    u x * (deriv (fun t => Pprim (v x) t) (τ x) * τ' x)
  have hF : ContinuousOn F (Icc lo hi) := huc.mul (fun x hx =>
    continuousWithinAt_pprim_curve h (hvc x hx) (hτc x hx) (hτr x hx).1 (hτr x hx).2)
  have hFder (x : ℝ) (hx : x ∈ Ioo lo hi) (hx0 : x ≠ x0) : HasDerivAt F (F' x) x := by
    have hxI : x ∈ Icc lo hi := Ioo_subset_Icc_self hx
    refine ((hud x hx).mul (hasDerivAt_pprim_curve h (hvd x hx) (hτd x hx) (hv0 x hxI hx0)
      (hτr x hxI).1 (hτr x hxI).2)).congr_deriv ?_
    dsimp only [F']
    ring
  have hint : IntervalIntegrable F' volume lo hi := (h1.add h2).add h3
  have hab : lo ≤ hi := hl.trans hh
  have hleft : IntervalIntegrable F' volume lo x0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint).mono_set (Ioc_subset_Ioc_right hh)
  have hright : IntervalIntegrable F' volume x0 hi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint).mono_set (Ioc_subset_Ioc_left hl)
  have hL := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl
    (hF.mono (Icc_subset_Icc_right hh)) (fun x hx =>
      hFder x ⟨hx.1, hx.2.trans_le hh⟩ hx.2.ne) hleft
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh
    (hF.mono (Icc_subset_Icc_left hl)) (fun x hx =>
      hFder x ⟨hl.trans_lt hx.1, hx.2⟩ hx.1.ne') hright
  have he : (∫ x in lo..hi, F' x) = F hi - F lo := by
    rw [← integral_add_adjacent_intervals hleft hright, hL, hR]
    ring
  dsimp only [F, F'] at he
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2] at he
  linarith only [he]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPtermIbp.pterm_ibp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pterm_ibp

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPtermIbp
