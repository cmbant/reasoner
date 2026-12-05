module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7LogFexact
public import FormalResearch.ModularBootstrap.Stability.HbBoundaryCoord
public import FormalResearch.ModularBootstrap.Upper.Window.AiryProdPositive
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7GPairExt

/-!
# FIVE-U package E7, part 78: the Airy-zero part of `Esm2Of` is `C¹` across the zeros (removable singularities)

`airyPartK K v = 2 log Ai v - 2 log (v - a_1) - Σ_{j<K} 2 log (v - a_{j+2})` is the Airy part of `EsmKOf`.  At `v = a_m`, `1 ≤ m ≤ K+1`, both `log Ai` and `log (v - a_m)` are
junk (`0`) but their combination is `2 log |dslope Ai a_m v|`.  `airyPart_c1_zero`: for `u` `C¹` at `x0` with `u x0 = a_m` there is `G`, `C¹` at `x0`, equal to
`airyPartK K ∘ u` at every nearby point where `u` is not one of `a_1, …, a_{K+1}`.  `airyPart_c1_off` is the case of a non-zero.  Class: proved.
-/

@[expose] public section

open Set Filter Topology FormalResearch.Special FormalResearch.ModularBootstrap.Stability
  FormalResearch.ModularBootstrap.Upper.Window
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

/-- The Airy part of `EsmKOf`. -/
noncomputable def airyPartK (K : ℕ) (v : ℝ) : ℝ :=
  2 * Real.log (airyAi v) - 2 * Real.log (v - airyZero 1) - ∑ j ∈ Finset.range K, 2 * Real.log (v - airyZero (j + 2))

theorem airyPartK_eq (K : ℕ) (v : ℝ) :
    airyPartK K v = 2 * Real.log (airyAi v) - ∑ i ∈ Finset.range (K + 1), 2 * Real.log (v - airyZero (i + 1)) := by
  unfold airyPartK
  rw [Finset.sum_range_succ' (fun i => 2 * Real.log (v - airyZero (i + 1)))]
  ring

theorem airyAi'_ne_of_zero {a : ℝ} (ha : airyAi a = 0) : airyAi' a ≠ 0 := by
  rcases airyAi_airyAi'_ne_zero a with h | h
  · exact absurd ha h
  · exact h

/-- `dslope Ai a` is `C¹` at the zero `a`. -/
theorem dslope_airy_contDiffAt (a : ℝ) : ContDiffAt ℝ 1 (dslope airyAi a) a :=
  contDiffAt_dslope 1 ((contDiff_airyAi.of_le le_top).contDiffAt)

theorem airyPart_c1_zero (K m : ℕ) (hm1 : 1 ≤ m) (hmK : m ≤ K + 1) {u : ℝ → ℝ} {x0 : ℝ} (hu : ContDiffAt ℝ 1 u x0)
    (hx : u x0 = airyZero m) :
    ∃ G : ℝ → ℝ, ContDiffAt ℝ 1 G x0 ∧ ∀ᶠ y in 𝓝 x0, (∀ n : ℕ, 1 ≤ n → n ≤ K + 1 → u y ≠ airyZero n) →
      G y = airyPartK K (u y) := by
  set a := airyZero m with ha
  have hAa : airyAi a = 0 := airyAi_airyZero m
  have hdsa : dslope airyAi a a = airyAi' a := by rw [dslope_same]; exact (hasDerivAt_airyAi a).deriv
  have hne : dslope airyAi a a ≠ 0 := by rw [hdsa]; exact airyAi'_ne_of_zero hAa
  have hd : ContDiffAt ℝ 1 (dslope airyAi a) (u x0) := by rw [hx]; exact dslope_airy_contDiffAt a
  have hcomp : ContDiffAt ℝ 1 (fun y => Real.log (dslope airyAi a (u y))) x0 :=
    (hd.comp x0 hu).log (by simp only [Function.comp, hx]; exact hne)
  have hrest : ContDiffAt ℝ 1 (fun y => ∑ i ∈ (Finset.range (K + 1)).erase (m - 1), 2 * Real.log (u y - airyZero (i + 1))) x0 := by
    refine ContDiffAt.sum fun i hi => ?_
    have hi' := Finset.mem_erase.1 hi
    have hik : i + 1 ≠ m := by have := hi'.1; omega
    have hz : u x0 - airyZero (i + 1) ≠ 0 := by
      rw [hx]; exact sub_ne_zero.2 (airyZero_ne_of_ne hm1 (by omega) hik.symm)
    exact contDiffAt_const.mul ((hu.sub contDiffAt_const).log hz)
  refine ⟨fun y => 2 * Real.log (dslope airyAi a (u y)) - ∑ i ∈ (Finset.range (K + 1)).erase (m - 1), 2 * Real.log (u y - airyZero (i + 1)),
    (contDiffAt_const.mul hcomp).sub hrest, ?_⟩
  have hnz : ∀ᶠ y in 𝓝 x0, dslope airyAi a (u y) ≠ 0 := by
    have hc : ContinuousAt (fun y => dslope airyAi a (u y)) x0 := (hd.continuousAt).comp (f := u) (x := x0) hu.continuousAt
    have := hc.eventually_ne (by simp only [hx]; exact hne)
    exact this
  filter_upwards [hnz] with y hy hzero
  have huy : u y ≠ a := hzero m hm1 hmK
  have hAy : airyAi (u y) ≠ 0 := by
    intro h0
    apply hy
    rw [dslope_of_ne _ huy, slope_def_field, hAa, sub_zero, h0, zero_div]
  have hlog := log_sub_log_eq_dslope hAa huy hAy
  rw [airyPartK_eq, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : m - 1 < K + 1))]
  have hm' : m - 1 + 1 = m := by omega
  rw [hm']
  have : 2 * Real.log (dslope airyAi a (u y)) = 2 * Real.log (airyAi (u y)) - 2 * Real.log (u y - airyZero m) := by
    rw [← hlog]; ring
  rw [this]; ring

theorem airyPart_c1_off (K : ℕ) {u : ℝ → ℝ} {x0 : ℝ} (hu : ContDiffAt ℝ 1 u x0) (hA : airyAi (u x0) ≠ 0)
    (hz : ∀ n : ℕ, 1 ≤ n → n ≤ K + 1 → u x0 ≠ airyZero n) :
    ContDiffAt ℝ 1 (fun y => airyPartK K (u y)) x0 := by
  have h1 : ContDiffAt ℝ 1 (fun y => Real.log (airyAi (u y))) x0 :=
    (((contDiff_airyAi.of_le le_top).contDiffAt (n := 1)).comp x0 hu).log hA
  have h2 : ContDiffAt ℝ 1 (fun y => ∑ i ∈ Finset.range (K + 1), 2 * Real.log (u y - airyZero (i + 1))) x0 := by
    refine ContDiffAt.sum fun i hi => ?_
    exact contDiffAt_const.mul ((hu.sub contDiffAt_const).log (sub_ne_zero.2 (hz (i + 1) (by omega)
      (by have := Finset.mem_range.1 hi; omega))))
  have := ((contDiffAt_const (c := (2 : ℝ))).mul h1).sub h2
  exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => airyPartK_eq K (u y))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.airyPart_c1_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyPart_c1_zero

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.airyPart_c1_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyPart_c1_off

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
