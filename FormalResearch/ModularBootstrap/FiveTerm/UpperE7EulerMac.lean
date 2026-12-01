module

public import Mathlib
public import FormalResearch.Asymptotics.MidpointRule

/-!
# FIVE-U package E7, part 74: Euler-Maclaurin (midpoint) with `C¹` parameter bounds

`em_cell_C1`: for a kernel `F(x, a)` with `a`-derivatives `Fa`, `Faa` and `x`-derivative `F1`, itself with `a`-derivatives `F1a`, `F1aa`
on the cell `[j - 1/2, j + 1/2]`, the cell remainder `x ↦ F(x, j) - ∫_cell F(x, a) da` is differentiable with derivative
`F1(x, j) - ∫_cell F1(x, a) da`, and the value and derivative remainders are `≤ β/12` and `≤ β'/12` (midpoint rule applied to `F(x₀, ·)`
and `F1(x₀, ·)`).  `em_sum_C1` sums over the cells `j = m + 1, …, m + K` (`Finset.range K`, cell centres `m + 1 + i`, with
`∫` over `[m + 1/2, m + K + 1/2]`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

theorem em_cell_C1 {F Fa Faa F1 F1a F1aa : ℝ → ℝ → ℝ} {x₀ j β β' M : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x₀)
    (hF : ∀ x ∈ s, ∀ a ∈ Icc (j - 1 / 2) (j + 1 / 2), HasDerivAt (F x) (Fa x a) a)
    (hFa : ∀ a ∈ Icc (j - 1 / 2) (j + 1 / 2), HasDerivAt (Fa x₀) (Faa x₀ a) a)
    (hFaa : ∀ a ∈ Icc (j - 1 / 2) (j + 1 / 2), |Faa x₀ a| ≤ β)
    (hx : ∀ x ∈ s, ∀ a ∈ Icc (j - 1 / 2) (j + 1 / 2), HasDerivAt (fun y => F y a) (F1 x a) x)
    (hF1 : ∀ a ∈ Icc (j - 1 / 2) (j + 1 / 2), HasDerivAt (F1 x₀) (F1a x₀ a) a)
    (hF1a : ∀ a ∈ Icc (j - 1 / 2) (j + 1 / 2), HasDerivAt (F1a x₀) (F1aa x₀ a) a)
    (hF1aa : ∀ a ∈ Icc (j - 1 / 2) (j + 1 / 2), |F1aa x₀ a| ≤ β')
    (hM : ∀ x ∈ s, ∀ a ∈ Icc (j - 1 / 2) (j + 1 / 2), |F1 x a| ≤ M) :
    HasDerivAt (fun x => F x j - ∫ a in (j - 1 / 2)..(j + 1 / 2), F x a)
        (F1 x₀ j - ∫ a in (j - 1 / 2)..(j + 1 / 2), F1 x₀ a) x₀ ∧
      |F x₀ j - ∫ a in (j - 1 / 2)..(j + 1 / 2), F x₀ a| ≤ β / 12 ∧
      |F1 x₀ j - ∫ a in (j - 1 / 2)..(j + 1 / 2), F1 x₀ a| ≤ β' / 12 := by
  have hjc : j ∈ Icc (j - 1 / 2) (j + 1 / 2) := ⟨by linarith, by linarith⟩
  have hle : j - 1 / 2 ≤ j + 1 / 2 := by linarith
  have hcont : ∀ x ∈ s, ContinuousOn (F x) (Icc (j - 1 / 2) (j + 1 / 2)) := fun x hx' a ha =>
    (hF x hx' a ha).continuousAt.continuousWithinAt
  have hcont1 : ContinuousOn (F1 x₀) (Icc (j - 1 / 2) (j + 1 / 2)) := fun a ha =>
    (hF1 a ha).continuousAt.continuousWithinAt
  have hx₀ : x₀ ∈ s := mem_of_mem_nhds hs
  have hmeas : ∀ x ∈ s, AEStronglyMeasurable (F x) (volume.restrict (Ι (j - 1 / 2) (j + 1 / 2))) := by
    intro x hx'
    rw [uIoc_of_le hle]
    exact ((hcont x hx').mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hint : IntervalIntegrable (F x₀) volume (j - 1 / 2) (j + 1 / 2) :=
    (hcont x₀ hx₀).intervalIntegrable_of_Icc hle
  have hmeas1 : AEStronglyMeasurable (F1 x₀) (volume.restrict (Ι (j - 1 / 2) (j + 1 / 2))) := by
    rw [uIoc_of_le hle]
    exact (hcont1.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hD := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := j - 1 / 2)
    (b := j + 1 / 2) (F := F) (F' := F1) (x₀ := x₀) (s := s) (bound := fun _ => M) hs
    (Filter.eventually_of_mem hs fun x hx' => hmeas x hx') hint hmeas1
    (Filter.Eventually.of_forall fun a ha x hx' => hM x hx' a (by rw [uIoc_of_le hle] at ha; exact Ioc_subset_Icc_self ha))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun a ha x hx' => hx x hx' a (by rw [uIoc_of_le hle] at ha; exact Ioc_subset_Icc_self ha))).2
  refine ⟨(hx x₀ hx₀ j hjc).sub hD, ?_, ?_⟩
  · have := Asymptotics.midpoint_remainder (f := F x₀) (f1 := Fa x₀) (f2 := Faa x₀) (c := j) (B := β)
      (fun t ht => hF x₀ hx₀ t ht) hFa hFaa
    exact this
  · exact Asymptotics.midpoint_remainder (f := F1 x₀) (f1 := F1a x₀) (f2 := F1aa x₀) (c := j) (B := β')
      hF1 hF1a hF1aa

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.em_cell_C1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms em_cell_C1

/-- **Sum form.**  Cells centred at `m + i`, `i < K`, jointly the interval `[m - 1/2, m + K - 1/2]`. -/
theorem em_sum_C1 {F Fa Faa F1 F1a F1aa : ℝ → ℝ → ℝ} {x₀ m : ℝ} {K : ℕ} {β β' M : ℕ → ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x₀)
    (hF : ∀ i < K, ∀ x ∈ s, ∀ a ∈ Icc (m + i - 1 / 2) (m + i + 1 / 2), HasDerivAt (F x) (Fa x a) a)
    (hFa : ∀ i < K, ∀ a ∈ Icc (m + i - 1 / 2) (m + i + 1 / 2), HasDerivAt (Fa x₀) (Faa x₀ a) a)
    (hFaa : ∀ i < K, ∀ a ∈ Icc (m + i - 1 / 2) (m + i + 1 / 2), |Faa x₀ a| ≤ β i)
    (hx : ∀ i < K, ∀ x ∈ s, ∀ a ∈ Icc (m + i - 1 / 2) (m + i + 1 / 2), HasDerivAt (fun y => F y a) (F1 x a) x)
    (hF1 : ∀ i < K, ∀ a ∈ Icc (m + i - 1 / 2) (m + i + 1 / 2), HasDerivAt (F1 x₀) (F1a x₀ a) a)
    (hF1a : ∀ i < K, ∀ a ∈ Icc (m + i - 1 / 2) (m + i + 1 / 2), HasDerivAt (F1a x₀) (F1aa x₀ a) a)
    (hF1aa : ∀ i < K, ∀ a ∈ Icc (m + i - 1 / 2) (m + i + 1 / 2), |F1aa x₀ a| ≤ β' i)
    (hM : ∀ i < K, ∀ x ∈ s, ∀ a ∈ Icc (m + i - 1 / 2) (m + i + 1 / 2), |F1 x a| ≤ M i) :
    HasDerivAt (fun x => (∑ i ∈ Finset.range K, F x (m + i)) - ∫ a in (m - 1 / 2)..(m + K - 1 / 2), F x a)
        ((∑ i ∈ Finset.range K, F1 x₀ (m + i)) - ∫ a in (m - 1 / 2)..(m + K - 1 / 2), F1 x₀ a) x₀ ∧
      |(∑ i ∈ Finset.range K, F x₀ (m + i)) - ∫ a in (m - 1 / 2)..(m + K - 1 / 2), F x₀ a| ≤
        (∑ i ∈ Finset.range K, β i) / 12 ∧
      |(∑ i ∈ Finset.range K, F1 x₀ (m + i)) - ∫ a in (m - 1 / 2)..(m + K - 1 / 2), F1 x₀ a| ≤
        (∑ i ∈ Finset.range K, β' i) / 12 := by
  have hx₀ : x₀ ∈ s := mem_of_mem_nhds hs
  have hcell := fun i (hi : i < K) => em_cell_C1 (j := m + i) (β := β i) (β' := β' i) (M := M i) hs
    (hF i hi) (hFa i hi) (hFaa i hi) (hx i hi) (hF1 i hi) (hF1a i hi) (hF1aa i hi) (hM i hi)
  -- integrability of the cell integrands
  have hcF : ∀ x ∈ s, ∀ i < K, IntervalIntegrable (F x) volume (m + i - 1 / 2) (m + i + 1 / 2) := by
    intro x hx' i hi
    have hc : ContinuousOn (F x) (Icc (m + i - 1 / 2) (m + i + 1 / 2)) := fun a ha =>
      (hF i hi x hx' a ha).continuousAt.continuousWithinAt
    exact hc.intervalIntegrable_of_Icc (by linarith)
  have hcF1 : ∀ i < K, IntervalIntegrable (F1 x₀) volume (m + i - 1 / 2) (m + i + 1 / 2) := by
    intro i hi
    have hc : ContinuousOn (F1 x₀) (Icc (m + i - 1 / 2) (m + i + 1 / 2)) := fun a ha =>
      (hF1 i hi a ha).continuousAt.continuousWithinAt
    exact hc.intervalIntegrable_of_Icc (by linarith)
  have e : ∀ i : ℕ, m + ((i + 1 : ℕ) : ℝ) - 1 / 2 = m + i + 1 / 2 := fun i => by push_cast; ring
  have hadj : ∀ G : ℝ → ℝ, (∀ i < K, IntervalIntegrable G volume (m + i - 1 / 2) (m + i + 1 / 2)) →
      ∫ a in (m - 1 / 2)..(m + K - 1 / 2), G a =
        ∑ i ∈ Finset.range K, ∫ a in (m + i - 1 / 2)..(m + i + 1 / 2), G a := by
    intro G hG
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => m + i - 1 / 2) (μ := volume) (f := G)
      (n := K) (fun i hi => by
        have := hG i hi
        simp only [e]
        exact this)
    simp only [e, Nat.cast_zero, add_zero] at h
    rw [← h]
  have hsumD := HasDerivAt.fun_sum (u := Finset.range K) (fun i hi => (hcell i (Finset.mem_range.1 hi)).1)
  refine ⟨?_, ?_, ?_⟩
  · refine (hsumD.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hadj (F1 x₀) hcF1, ← Finset.sum_sub_distrib]
    · filter_upwards [hs] with x hx'
      rw [hadj (F x) (hcF x hx'), ← Finset.sum_sub_distrib]
  · rw [hadj (F x₀) (hcF x₀ hx₀), ← Finset.sum_sub_distrib, Finset.sum_div]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (hcell i (Finset.mem_range.1 hi)).2.1)
  · rw [hadj (F1 x₀) hcF1, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (hcell i (Finset.mem_range.1 hi)).2.2)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.em_sum_C1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms em_sum_C1

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
