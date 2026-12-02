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

/-- Two-segment dominated integral, split at the point `v = -1` (the lobe/band split of the `E4` clauses): if `|f x| <= Bl(v x) v'(x)` where `v <= -1` and
`|f x| <= Br(v x) v'(x)` where `v >= -1`, then `|int_lo^hi f| <= int_{v lo}^{-1} Bl + int_{-1}^{v hi} Br`.  Integrability of `f` is not assumed. -/
theorem seg_integral {lo hi : ℝ} (hlh : lo ≤ hi) {v v' : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hvd : ∀ x ∈ Icc lo hi, HasDerivAt v (v' x) x) (hv'c : ContinuousOn v' (Icc lo hi))
    (hvm : ∀ x ∈ Icc lo hi, m ≤ v' x) (hva : v lo ≤ -1) (hvb : -1 ≤ v hi)
    {Bl Br : ℝ → ℝ} (hBl : Continuous Bl) (hBr : Continuous Br) (hBl0 : ∀ w, 0 ≤ Bl w) (hBr0 : ∀ w, 0 ≤ Br w)
    (f : ℝ → ℝ)
    (hl : ∀ x ∈ Icc lo hi, v x ≤ -1 → ‖f x‖ ≤ Bl (v x) * v' x)
    (hr : ∀ x ∈ Icc lo hi, -1 ≤ v x → ‖f x‖ ≤ Br (v x) * v' x) :
    ‖∫ x in lo..hi, f x‖ ≤ (∫ w in (v lo)..(-1), Bl w) + ∫ w in (-1)..(v hi), Br w := by
  have hvcont : ContinuousOn v (Icc lo hi) := fun x hx => (hvd x hx).continuousAt.continuousWithinAt
  have hsm := chart_mono (lo := lo) (hi := hi) hm hvd hvm
  obtain ⟨x0, hx0, hvx0⟩ := intermediate_value_Icc hlh hvcont (show (-1 : ℝ) ∈ Icc (v lo) (v hi) from ⟨hva, hvb⟩)
  have hn1 : 0 ≤ ∫ w in (v lo)..(-1), Bl w := intervalIntegral.integral_nonneg hva (fun w _ => hBl0 w)
  have hn2 : 0 ≤ ∫ w in (-1)..(v hi), Br w := intervalIntegral.integral_nonneg hvb (fun w _ => hBr0 w)
  by_cases hint : IntervalIntegrable f volume lo hi
  swap
  · rw [intervalIntegral.integral_undef hint, norm_zero]
    linarith only [hn1, hn2]
  have hint1 := hint.mono_set (by rw [uIcc_of_le hx0.1, uIcc_of_le hlh]; exact Icc_subset_Icc le_rfl hx0.2)
  have hint2 := hint.mono_set (by rw [uIcc_of_le hx0.2, uIcc_of_le hlh]; exact Icc_subset_Icc hx0.1 le_rfl)
  rw [← integral_add_adjacent_intervals hint1 hint2]
  have hmono1 : ∀ x ∈ Icc lo x0, v x ≤ -1 := fun x hx => by
    have := hsm.monotoneOn ⟨hx.1, hx.2.trans hx0.2⟩ hx0 hx.2
    rwa [hvx0] at this
  have hmono2 : ∀ x ∈ Icc x0 hi, -1 ≤ v x := fun x hx => by
    have := hsm.monotoneOn hx0 ⟨hx0.1.trans hx.1, hx.2⟩ hx.1
    rwa [hvx0] at this
  have hs1 := dom_integral (lo := lo) (hi := x0) hx0.1 (v := v) (v' := v')
    (fun x hx => hvd x ⟨hx.1, hx.2.trans hx0.2⟩) (hv'c.mono (Icc_subset_Icc le_rfl hx0.2))
    (G := Bl) hBl f (fun x hx => hl x ⟨hx.1, hx.2.trans hx0.2⟩ (hmono1 x hx))
  have hs2 := dom_integral (lo := x0) (hi := hi) hx0.2 (v := v) (v' := v')
    (fun x hx => hvd x ⟨hx0.1.trans hx.1, hx.2⟩) (hv'c.mono (Icc_subset_Icc hx0.1 le_rfl))
    (G := Br) hBr f (fun x hx => hr x ⟨hx0.1.trans hx.1, hx.2⟩ (hmono2 x hx))
  rw [hvx0] at hs1 hs2
  exact (norm_add_le _ _).trans (add_le_add hs1 hs2)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDom.seg_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seg_integral

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDom
