module

public import FormalResearch.ModularBootstrap.Mixtures.Source

/-!
# Source tests with normalised vacuum slack (leaf)

Shared definitions for the vacuum-slack chain of `wone:genlower` / `wone:ftlfw` (`lower_o1_two_edge.tex`,
Theorem W1' (1)-(2) with `(wone:slack)`), kept below `SourceLemmaQ` so that the Lemma Q data can state
its mass inequalities with slack:

* `ShiftSource.IsSlackFeasible src a T η g`: `TestClass`, `0 < M[g]`, `∫₀^∞ g V ≤ η M[g]`, `g ≥ 0` on `[T, ∞)`.
  The zero-slack class is `η = 0` (`IsWeaklyFeasible` implies it, `ShiftSource.IsWeaklyFeasible.toSlackZero`).
* `neg_mass_ge_slack_src`: `(M[g] - s)/2 ≤ ∫₀^T max(0,-g) V` when `∫₀^∞ g V ≤ s` and `g ≥ 0` on `[T,∞)`.

Moved unchanged from `Mixtures/SourceSlack` (names and statements kept).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap.Crossing

/-- A source test with normalised vacuum slack `η`: `∫₀^∞ g V ≤ η M[g]`, nonnegative on `[T, ∞)`. -/
def ShiftSource.IsSlackFeasible (src : ShiftSource) (a T η : ℝ) (g : ℝ → ℝ) : Prop :=
  TestClass src a g ∧ 0 < src.cardyNorm a g ∧
    (∫ t in Ioi (0 : ℝ), g t * src.cardyV a t) ≤ η * src.cardyNorm a g ∧ ∀ t ≥ T, 0 ≤ g t

/-- The negative part of `g V` on `[0, T]` carries at least `(M - s)/2`, when
`∫₀^∞ g V ≤ s` and `g ≥ 0` on `[T, ∞)`. -/
lemma neg_mass_ge_slack_src {src : ShiftSource} {a T s : ℝ} {g : ℝ → ℝ}
    (hg : TestClass src a g) (hT : 0 ≤ T)
    (htail : ∀ t ≥ T, 0 ≤ g t) (hs : (∫ t in Ioi (0 : ℝ), g t * src.cardyV a t) ≤ s) :
    (src.cardyNorm a g - s) / 2 ≤ ∫ t in (0 : ℝ)..T, max 0 (-g t) * src.cardyV a t := by
  have hgv_int : IntegrableOn (fun t => g t * src.cardyV a t) (Ioi 0) :=
    hg.int_cardy.norm.mono'
      (((hg.cont.mul (src.continuous_cardyV a).continuousOn).mono
        Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (Eventually.of_forall fun t => by simp [Real.norm_eq_abs])
  have hM_int : IntegrableOn (fun t => |g t| * src.cardyV a t) (Ioi 0) := hg.int_cardy
  have hgv_int_0T : IntervalIntegrable (fun t => g t * src.cardyV a t) volume 0 T :=
    ((hg.cont.mul (src.continuous_cardyV a).continuousOn).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have hM_int_0T : IntervalIntegrable (fun t => |g t| * src.cardyV a t) volume 0 T :=
    ((hg.cont.abs.mul (src.continuous_cardyV a).continuousOn).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have htail_tail : ∫ t in Ioi T, g t * src.cardyV a t =
      ∫ t in Ioi T, |g t| * src.cardyV a t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [abs_of_nonneg (htail t (mem_Ioi.mp ht).le)]
  have hsplit_g : ∫ t in Ioi (0 : ℝ), g t * src.cardyV a t =
      (∫ t in (0 : ℝ)..T, g t * src.cardyV a t) + ∫ t in Ioi T, g t * src.cardyV a t := by
    rw [intervalIntegral.integral_of_le hT, ← setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hgv_int.mono_set Ioc_subset_Ioi_self)
      (hgv_int.mono_set (Ioi_subset_Ioi hT)), Ioc_union_Ioi_eq_Ioi hT]
  have hsplit_M : src.cardyNorm a g =
      (∫ t in (0 : ℝ)..T, |g t| * src.cardyV a t) + ∫ t in Ioi T, |g t| * src.cardyV a t := by
    rw [intervalIntegral.integral_of_le hT, ← setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hM_int.mono_set Ioc_subset_Ioi_self)
      (hM_int.mono_set (Ioi_subset_Ioi hT)), Ioc_union_Ioi_eq_Ioi hT]
    rfl
  have hid_pt : ∀ t ∈ Icc (0 : ℝ) T,
      (|g t| - g t) / 2 * src.cardyV a t = max 0 (-g t) * src.cardyV a t := fun t _ => by
    rcases le_total (g t) 0 with h | h
    · rw [max_eq_right (neg_nonneg.mpr h), abs_of_nonpos h]; ring
    · rw [max_eq_left (neg_nonpos.mpr h), abs_of_nonneg h]; ring
  have hid_int : (∫ t in (0 : ℝ)..T, (|g t| * src.cardyV a t - g t * src.cardyV a t) / 2) =
      ∫ t in (0 : ℝ)..T, max 0 (-g t) * src.cardyV a t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT] at ht
    have := hid_pt t ht
    linarith
  have hid_val : (∫ t in (0 : ℝ)..T, (|g t| * src.cardyV a t - g t * src.cardyV a t) / 2) =
      ((∫ t in (0 : ℝ)..T, |g t| * src.cardyV a t) -
        ∫ t in (0 : ℝ)..T, g t * src.cardyV a t) / 2 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hM_int_0T hgv_int_0T]
  linarith

/-- Zero slack: a weakly feasible test (`g_vac ≥ 0`, i.e. `∫₀^∞ g V ≤ 0`) with `0 < M[g]` is
`IsSlackFeasible` with `η = 0`. -/
lemma ShiftSource.IsWeaklyFeasible.toSlackZero {src : ShiftSource} {a T : ℝ} {g : ℝ → ℝ}
    (hM : 0 < src.cardyNorm a g) (h : src.IsWeaklyFeasible a T g) :
    src.IsSlackFeasible a T 0 g := by
  refine ⟨h.1, hM, ?_, h.2.2.2⟩
  have hv := h.2.2.1
  unfold ShiftSource.gVac at hv
  rw [zero_mul]
  nlinarith [Real.pi_pos]

end FormalResearch.ModularBootstrap.Mixtures
