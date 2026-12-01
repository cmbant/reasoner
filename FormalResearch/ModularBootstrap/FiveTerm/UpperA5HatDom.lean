module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue

/-! # A5 step (3.2b): dominated integrals through a chart

`dom_integral`: if `v` has a continuous derivative `v'` on `[lo, hi]` and `|f x| <= G(v x) v'(x)` there with `G` continuous, then
`|int_lo^hi f| <= int_{v lo}^{v hi} G` (change of variables for the dominator; no integrability of `f` is used).
`chart_mono`: `v` is strictly increasing if `v' >= m > 0`.  Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDom

theorem chart_mono {lo hi m : ℝ} {v v' : ℝ → ℝ} (hm : 0 < m)
    (hvd : ∀ x ∈ Icc lo hi, HasDerivAt v (v' x) x) (hvm : ∀ x ∈ Icc lo hi, m ≤ v' x) :
    StrictMonoOn v (Icc lo hi) := by
  have hvcont : ContinuousOn v (Icc lo hi) := fun x hx => (hvd x hx).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Icc lo hi) hvcont fun x hx => ?_
  rw [interior_Icc] at hx
  have hx' : x ∈ Icc lo hi := Ioo_subset_Icc_self hx
  rw [(hvd x hx').deriv]
  linarith only [hvm x hx', hm]

theorem dom_integral {lo hi : ℝ} (hlh : lo ≤ hi) {v v' : ℝ → ℝ}
    (hvd : ∀ x ∈ Icc lo hi, HasDerivAt v (v' x) x) (hv'c : ContinuousOn v' (Icc lo hi))
    {G : ℝ → ℝ} (hGc : Continuous G) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Icc lo hi, ‖f x‖ ≤ G (v x) * v' x) :
    ‖∫ x in lo..hi, f x‖ ≤ ∫ w in v lo..v hi, G w := by
  have hvcont : ContinuousOn v (Icc lo hi) := fun x hx => (hvd x hx).continuousAt.continuousWithinAt
  have hvd' : ∀ x ∈ uIcc lo hi, HasDerivAt v (v' x) x := by
    rw [uIcc_of_le hlh]; exact hvd
  have hv'c' : ContinuousOn v' (uIcc lo hi) := by rw [uIcc_of_le hlh]; exact hv'c
  have hint : IntervalIntegrable (fun x => G (v x) * v' x) volume lo hi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlh]
    exact (hGc.comp_continuousOn hvcont).mul hv'c
  have hcov : ∫ x in lo..hi, G (v x) * v' x = ∫ w in v lo..v hi, G w :=
    intervalIntegral.integral_comp_mul_deriv' hvd' hv'c' hGc.continuousOn
  calc ‖∫ x in lo..hi, f x‖ ≤ ∫ x in lo..hi, G (v x) * v' x :=
        intervalIntegral.norm_integral_le_of_norm_le hlh
          (Filter.Eventually.of_forall fun t ht => hf t ⟨ht.1.le, ht.2⟩) hint
    _ = ∫ w in v lo..v hi, G w := hcov

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDom.dom_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dom_integral

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDom.chart_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_mono

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDom
