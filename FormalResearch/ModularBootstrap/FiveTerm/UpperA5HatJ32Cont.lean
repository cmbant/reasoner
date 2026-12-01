module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPtermInt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfIntegrals

/-! # A5 step (3.2b): continuity of `J_{3/2}(v, τ)` and measurability of the comparator along the chart

`continuousAt_j32`: `(v, τ) ↦ J_{3/2}(v, τ)` is continuous at every `(v, τ)` with `τ > 0` (dominated convergence, majorant `3 s^{1/2} e^{-τ_0 s/2}`).
`comp_aesm`: `x ↦ windowJ32Main (V x) (T x)` is measurable for measurable `V`, `T`.  These give the integrability of the bounded `J_{3/2}` terms of the
remainder.  Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJ32Cont

open UpperDesign FormalResearch.Special UpperA5WindowJ32

theorem continuousAt_j32 {v0 τ0 : ℝ} (hτ0 : 0 < τ0) :
    ContinuousAt (fun p : ℝ × ℝ => J32 p.1 p.2) (v0, τ0) := by
  let F : ℝ × ℝ → ℝ → ℝ := fun p s => s ^ (1 / 2 : ℝ) * Real.exp (-(p.2 * s)) * airyAi (s - 2 ^ (2 / 3 : ℝ) * p.1)
  have hF : ∀ p : ℝ × ℝ, J32 p.1 p.2 = ∫ s in Ioi (0 : ℝ), F p s := fun p => rfl
  simp only [hF]
  have hint := integrableOn_airyLaplaceWeight (p := 1 / 2) (τ := τ0 / 2) (by norm_num) (by positivity)
  refine continuousAt_of_dominated (bound := fun s => 3 * airyLaplaceWeight (1 / 2) (τ0 / 2) s) ?_ ?_ (hint.const_mul 3) ?_
  · refine Eventually.of_forall fun p => ?_
    have : Measurable (F p) := by
      have := continuous_airyAi.measurable
      fun_prop
    exact this.aestronglyMeasurable
  · have hn : {p : ℝ × ℝ | τ0 / 2 < p.2} ∈ 𝓝 (v0, τ0) :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds (show τ0 / 2 < τ0 by linarith only [hτ0])
    filter_upwards [hn] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    change τ0 / 2 < p.2 at hp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs0.le _), abs_of_nonneg (Real.exp_pos _).le]
    have h1 : Real.exp (-(p.2 * s)) ≤ Real.exp (-(τ0 / 2 * s)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hp, hs0])
    have h2 := abs_airyAi_le_three (s - 2 ^ (2 / 3 : ℝ) * p.1)
    unfold airyLaplaceWeight
    have h3 : 0 ≤ s ^ (1 / 2 : ℝ) := Real.rpow_nonneg hs0.le _
    calc s ^ (1 / 2 : ℝ) * Real.exp (-(p.2 * s)) * |airyAi (s - 2 ^ (2 / 3 : ℝ) * p.1)|
        ≤ s ^ (1 / 2 : ℝ) * Real.exp (-(τ0 / 2 * s)) * 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) h2 (abs_nonneg _) (by positivity)
      _ = 3 * (s ^ (1 / 2 : ℝ) * Real.exp (-(τ0 / 2 * s))) := by ring
  · refine Eventually.of_forall fun s => ?_
    have := continuous_airyAi
    have hc : Continuous fun p : ℝ × ℝ => F p s := by
      show Continuous fun p : ℝ × ℝ => s ^ (1 / 2 : ℝ) * Real.exp (-(p.2 * s)) * airyAi (s - 2 ^ (2 / 3 : ℝ) * p.1)
      fun_prop
    exact hc.continuousAt

theorem j32_curve_cont {lo hi : ℝ} {V T : ℝ → ℝ} (hV : ContinuousOn V (Icc lo hi)) (hT : ContinuousOn T (Icc lo hi))
    (hT0 : ∀ x ∈ Icc lo hi, 0 < T x) : ContinuousOn (fun x => J32 (V x) (T x)) (Icc lo hi) := by
  intro x hx
  have hc := (continuousAt_j32 (v0 := V x) (hT0 x hx))
  exact hc.comp_continuousWithinAt (f := fun y => (V y, T y)) ((hV x hx).prodMk (hT x hx))

theorem j32_curve_aesm {lo hi : ℝ} {V T : ℝ → ℝ} (hV : ContinuousOn V (Icc lo hi)) (hT : ContinuousOn T (Icc lo hi))
    (hT0 : ∀ x ∈ Icc lo hi, 0 < T x) :
    AEStronglyMeasurable (fun x => J32 (V x) (T x)) (volume.restrict (Icc lo hi)) :=
  (j32_curve_cont hV hT hT0).aestronglyMeasurable measurableSet_Icc

theorem comp_aesm {V T : ℝ → ℝ} {μ : Measure ℝ} (hV : AEStronglyMeasurable V μ) (hT : AEStronglyMeasurable T μ) :
    AEStronglyMeasurable (fun x => windowJ32Main (V x) (T x)) μ := by
  have hm : Measurable (fun p : ℝ × ℝ => windowJ32Main p.1 p.2) := by
    unfold windowJ32Main
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
    fun_prop
  exact hm.comp_aemeasurable (hV.aemeasurable.prodMk hT.aemeasurable) |>.aestronglyMeasurable

theorem main_aesm {V T : ℝ → ℝ} {μ : Measure ℝ} (hV : AEStronglyMeasurable V μ) (hT : AEStronglyMeasurable T μ) :
    AEStronglyMeasurable (fun x => UpperA5WindowLaplace.windowLaplaceMain (V x) (T x)) μ := by
  have hm : Measurable (fun p : ℝ × ℝ => UpperA5WindowLaplace.windowLaplaceMain p.1 p.2) := by
    unfold UpperA5WindowLaplace.windowLaplaceMain
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
    fun_prop
  exact hm.comp_aemeasurable (hV.aemeasurable.prodMk hT.aemeasurable) |>.aestronglyMeasurable

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJ32Cont.continuousAt_j32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuousAt_j32

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJ32Cont.comp_aesm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comp_aesm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJ32Cont.main_aesm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms main_aesm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJ32Cont.j32_curve_aesm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms j32_curve_aesm

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatJ32Cont
