module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailDetune
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailKernel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6FInt

/-!
# FIVE-U package E7, part 96: `x`-derivatives of the cell integrals and of the pair detuning (`TauTailRegOf`)

`cell_integral_deriv`: for a continuous site curve `s` on `[a, b]` and an open set `U ⊂ (0, ∞)` with `x + ρ ≤ s t` for all `x ∈ U`,
`t ∈ [a, b]` (`ρ > 0`): `x ↦ ∫_a^b realLogT x (s t) dt` has the derivative `∫_a^b realLogTx x (s t) dt` at `x ∈ U`, and the latter
is continuous at `x` (domination by `1/ρ`, `|realLogTx x y| ≤ 1/(y - x)`).
`continuousAt_pairDetD`: `pairDetD χ ε` is continuous at `x` where `x ≠ ±χ`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb

lemma abs_realLogTx_le {x y : ℝ} (hx : 0 < x) (hxy : x < y) : |realLogTx x y| ≤ 1 / (y - x) := by
  obtain ⟨C, hC, h1, -⟩ := combH_bounds
  have hs : 0 < x + y := by linarith
  have hd : 0 < y - x := sub_pos.mpr hxy
  obtain ⟨a0, a1, -⟩ := h1 _ hs
  obtain ⟨b0, b1, -⟩ := h1 _ hd
  have hle : 1 / (x + y) ≤ 1 / (y - x) := one_div_le_one_div_of_le hd (by linarith)
  rw [abs_le]
  unfold realLogTx
  simp only [one_div] at hle ⊢
  constructor <;> linarith

lemma continuousAt_realLogTx_x {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ContinuousAt (fun x' => realLogTx x' y) x := by
  have hs : 0 < x + y := by linarith
  have hd : 0 < y - x := sub_pos.mpr hxy
  have d1 : ContinuousAt (fun x' => combHDeriv (x' + y)) x :=
    ContinuousAt.comp (g := combHDeriv) (f := fun x' => x' + y) (hasDerivAt_combHDeriv hs).continuousAt (by fun_prop)
  have d2 : ContinuousAt (fun x' => combHDeriv (y - x')) x :=
    ContinuousAt.comp (g := combHDeriv) (f := fun x' => y - x') (hasDerivAt_combHDeriv hd).continuousAt (by fun_prop)
  exact d1.sub d2

lemma continuousAt_realLogTx_y {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ContinuousAt (fun t => realLogTx x t) y := (hasDerivAt_realLogTx_y hx hxy).1.continuousAt

lemma continuousAt_gSd {S z : ℝ} (hz : z ≠ 0) (hS : S ^ 2 < 1) : ContinuousAt (gSd S) z := by
  have hsh : Real.sinh z ≠ 0 := Real.sinh_ne_zero.mpr hz
  have hch : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have h1 : Real.sinh z ^ 2 + S ^ 2 ≠ 0 := by positivity
  have h2 : Real.cosh z ^ 2 - S ^ 2 ≠ 0 := by
    have := Real.one_le_cosh z
    nlinarith
  have cs : Continuous Real.sinh := Real.continuous_sinh
  have cc : Continuous Real.cosh := Real.continuous_cosh
  have h3 : Real.sinh z * (Real.sinh z ^ 2 + S ^ 2) ≠ 0 := mul_ne_zero hsh h1
  have h4 : Real.cosh z * (Real.cosh z ^ 2 - S ^ 2) ≠ 0 := mul_ne_zero hch h2
  unfold gSd
  fun_prop (disch := assumption)

lemma continuousAt_pairDetD {χ ε x : ℝ} (hε : |ε| ≤ 1 / 8) (h1 : x - χ ≠ 0) (h2 : x + χ ≠ 0) :
    ContinuousAt (pairDetD χ ε) x := by
  have hS : Real.sin (π * ε / 2) ^ 2 < 1 := by
    obtain ⟨hS1, hS2⟩ := sin_sq_le hε
    nlinarith [Real.pi_pos]
  have hpi := Real.pi_pos
  have c1 : ContinuousAt (fun x' => gSd (Real.sin (π * ε / 2)) (π * (x' - χ) / 2)) x :=
    ContinuousAt.comp (g := gSd (Real.sin (π * ε / 2))) (f := fun x' => π * (x' - χ) / 2)
      (continuousAt_gSd (by positivity) hS) (by fun_prop)
  have c2 : ContinuousAt (fun x' => gSd (Real.sin (π * ε / 2)) (π * (x' + χ) / 2)) x :=
    ContinuousAt.comp (g := gSd (Real.sin (π * ε / 2))) (f := fun x' => π * (x' + χ) / 2)
      (continuousAt_gSd (by positivity) hS) (by fun_prop)
  unfold pairDetD
  exact (c1.add c2).const_mul _

lemma cell_integral_deriv {a b ρ : ℝ} (hab : a ≤ b) {s : ℝ → ℝ} (hs : ContinuousOn s (Icc a b))
    {U : Set ℝ} (hU : IsOpen U) (hU0 : ∀ x ∈ U, 0 < x) (hρ : 0 < ρ)
    (hsep : ∀ x ∈ U, ∀ t ∈ Icc a b, x + ρ ≤ s t) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (fun x' => ∫ t in a..b, realLogT x' (s t)) (∫ t in a..b, realLogTx x (s t)) x ∧
      ContinuousAt (fun x' => ∫ t in a..b, realLogTx x' (s t)) x := by
  have hlt : ∀ x' ∈ U, ∀ t ∈ Icc a b, x' < s t := fun x' hx' t ht => by linarith [hsep x' hx' t ht]
  have hmeasF : ∀ x' ∈ U, AEStronglyMeasurable (fun t => realLogT x' (s t)) (volume.restrict (Ι a b)) := by
    intro x' hx'
    rw [uIoc_of_le hab]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine fun t ht => ?_
    have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
    have h0 : 0 < x' := hU0 x' hx'
    have hl := hlt x' hx' t ht'
    exact ((realLogT_continuousAt h0 (by linarith) (ne_of_gt hl)).comp_continuousWithinAt
      ((hs t ht').mono Ioc_subset_Icc_self))
  have hmeasF' : ∀ x' ∈ U, AEStronglyMeasurable (fun t => realLogTx x' (s t)) (volume.restrict (Ι a b)) := by
    intro x' hx'
    rw [uIoc_of_le hab]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine fun t ht => ?_
    have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
    exact (continuousAt_realLogTx_y (hU0 x' hx') (hlt x' hx' t ht')).comp_continuousWithinAt
      ((hs t ht').mono Ioc_subset_Icc_self)
  have hbd : ∀ x' ∈ U, ∀ t ∈ Ι a b, ‖realLogTx x' (s t)‖ ≤ 1 / ρ := by
    intro x' hx' t ht
    rw [uIoc_of_le hab] at ht
    have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
    rw [Real.norm_eq_abs]
    refine (abs_realLogTx_le (hU0 x' hx') (hlt x' hx' t ht')).trans ?_
    exact one_div_le_one_div_of_le hρ (by linarith [hsep x' hx' t ht'])
  have hint : IntervalIntegrable (fun _ : ℝ => 1 / ρ) volume a b := intervalIntegrable_const
  refine ⟨?_, ?_⟩
  · refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => 1 / ρ)
      (hU.mem_nhds hx) (Filter.eventually_of_mem (hU.mem_nhds hx) (fun x' hx' => hmeasF x' hx')) ?_
      (hmeasF' x hx) (Filter.Eventually.of_forall fun t ht x' hx' => hbd x' hx' t ht) hint
      (Filter.Eventually.of_forall fun t ht x' hx' => ?_)).2
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      refine fun t ht => ?_
      have h0 : 0 < x := hU0 x hx
      have hl := hlt x hx t ht
      exact (realLogT_continuousAt h0 (by linarith) (ne_of_gt hl)).comp_continuousWithinAt (hs t ht)
    · rw [uIoc_of_le hab] at ht
      exact hasDerivAt_realLogT_x (hU0 x' hx') (hlt x' hx' t (Ioc_subset_Icc_self ht))
  · refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => 1 / ρ)
      (Filter.eventually_of_mem (hU.mem_nhds hx) (fun x' hx' => hmeasF' x' hx'))
      (Filter.eventually_of_mem (hU.mem_nhds hx) (fun x' hx' => Filter.Eventually.of_forall
        fun t ht => hbd x' hx' t ht)) hint (Filter.Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hab] at ht
    exact continuousAt_realLogTx_x (hU0 x hx) (hlt x hx t (Ioc_subset_Icc_self ht))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.cell_integral_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell_integral_deriv

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.continuousAt_pairDetD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousAt_pairDetD

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
