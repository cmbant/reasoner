/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.CtMorseCubic

/-!
# Macroscopic band `fct:warp-asymp` (3): properties of the saddle cutoff `saddleCut`

For a bump `χ` (`0 ≤ χ ≤ 1`, `χ = 1` on `|x| ≤ w/8`, `χ = 0` on `|x| > w/4`) and the Morse chart `X` of a phase `p` on the window
`|y - 1| ≤ w`, `w = chartW P m₁`, the cutoff `ρ = saddleCut w χ p = χ ∘ X` (on the window) satisfies:

* `ρ` is smooth on `ℝ`, `0 ≤ ρ ≤ 1`, `ρ = 0` for `|y - 1| > w/2`, `ρ = 1` for `|y - 1| ≤ w/12`;
* `|ρ^{(j)}| ≤ Kρ_j` on `win0` (`Kρ` depends only on `P, m₁, χ`).

This lets the saddle piece be split off from the half-line integral by a smooth partition of unity (left and right pieces
`(1 - ρ) 1_{y<1}`, `(1 - ρ) 1_{y>1}`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Finset
open scoped ContDiff Nat Real

namespace FormalResearch.SignUncertainty.FctSym

/-- On the chart window, `|y - 1| / 2 ≤ |X(y)| ≤ 3 |y - 1| / 2`. -/
lemma chart_abs_bounds {P : ℕ → ℝ} {p : ℝ → ℝ} {m₁ : ℝ} (hp : ContDiff ℝ ∞ p)
    (hpS : SymW win0 (fun _ => (1 : ℝ)) P p) (hm₁ : 0 < m₁) (hm : ∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁)
    (h2 : iteratedDeriv 2 p 1 = -1) {y : ℝ} (hy : y ∈ Icc (1 - chartW P m₁) (1 + chartW P m₁)) :
    |y - 1| / 2 ≤ |XcOf p y| ∧ |XcOf p y| ≤ 3 / 2 * |y - 1| := by
  set w := chartW P m₁ with hw
  have hw0 : 0 < w := chartW_pos P m₁
  obtain ⟨-, hX, -⟩ := chart_symbols hp hpS hm₁ hm
  obtain ⟨hX1, -⟩ := chart_at_one hp hpS hm₁ hm h2
  have hwsub : Icc (1 - w) (1 + w) ⊆ win0 := Icc_sub_win0 (chartW_le_quarter P m₁)
  have hd : ∀ x ∈ Icc (1 - w) (1 + w), DifferentiableAt ℝ (XcOf p) x := fun x hx =>
    hX.differentiableAt' (hwsub hx)
  have hcont : ContinuousOn (XcOf p) (Icc (1 - w) (1 + w)) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (XcOf p) (interior (Icc (1 - w) (1 + w))) := fun x hx =>
    (hd x (interior_subset hx)).differentiableWithinAt
  have hint : interior (Icc (1 - w) (1 + w)) = Ioo (1 - w) (1 + w) := interior_Icc
  have hlo : ∀ x ∈ interior (Icc (1 - w) (1 + w)), (1 / 2 : ℝ) ≤ deriv (XcOf p) x := fun x hx =>
    (chart_deriv_bounds hp hpS hm₁ hm h2 (interior_subset hx)).1
  have hhi : ∀ x ∈ interior (Icc (1 - w) (1 + w)), deriv (XcOf p) x ≤ 3 / 2 := fun x hx =>
    (chart_deriv_bounds hp hpS hm₁ hm h2 (interior_subset hx)).2
  have hconv : Convex ℝ (Icc (1 - w) (1 + w)) := convex_Icc _ _
  have h1D : (1 : ℝ) ∈ Icc (1 - w) (1 + w) := ⟨by linarith, by linarith⟩
  rcases le_total 1 y with h | h
  · have a := hconv.mul_sub_le_image_sub_of_le_deriv hcont hdiff hlo 1 h1D y hy h
    have b := hconv.image_sub_le_mul_sub_of_deriv_le hcont hdiff hhi 1 h1D y hy h
    rw [hX1] at a b
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · have a := hconv.mul_sub_le_image_sub_of_le_deriv hcont hdiff hlo y hy 1 h1D h
    have b := hconv.image_sub_le_mul_sub_of_deriv_le hcont hdiff hhi y hy 1 h1D h
    rw [hX1] at a b
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    constructor <;> linarith

/-- Global derivative bounds of a smooth function vanishing for `|x| > a`. -/
lemma bdd_iteratedDeriv_of_compact {χ : ℝ → ℝ} {a : ℝ} (hχ : ContDiff ℝ ∞ χ) (h0 : ∀ x, a < |x| → χ x = 0)
    (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |iteratedDeriv j χ x| ≤ B := by
  have hcont : Continuous (iteratedDeriv j χ) := hχ.continuous_iteratedDeriv j (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : |x| ≤ a
  · have h := hB x (Set.mem_Icc.mpr (abs_le.mp hx))
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · have hx' : a < |x| := not_le.mp hx
    have hev : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {y : ℝ | a < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hx'] with y hy using h0 y hy
    have h0' : iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) x = 0 := iteratedDeriv_const_zero
    rw [hev.iteratedDeriv_eq j, h0', abs_zero]
    exact le_max_right _ _

/-- **Properties of the saddle cutoff** (see the module docstring). -/
theorem saddleCut_props {P : ℕ → ℝ} {m₁ w : ℝ} {χ : ℝ → ℝ} (hwP : w = chartW P m₁) (hm₁ : 0 < m₁)
    (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχ0 : ∀ x, w / 4 < |x| → χ x = 0)
    (hχ1 : ∀ x, |x| ≤ w / 8 → χ x = 1) :
    ∃ Kρ : ℕ → ℝ, (∀ j, 0 ≤ Kρ j) ∧ ∀ {p : ℝ → ℝ}, ContDiff ℝ ∞ p → SymW win0 (fun _ => (1 : ℝ)) P p →
      (∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁) → iteratedDeriv 2 p 1 = -1 →
      ContDiff ℝ ∞ (saddleCut w χ p) ∧ (∀ y, 0 ≤ saddleCut w χ p y ∧ saddleCut w χ p y ≤ 1) ∧
      (∀ y, w / 2 < |y - 1| → saddleCut w χ p y = 0) ∧ (∀ y, |y - 1| ≤ w / 12 → saddleCut w χ p y = 1) ∧
      ∀ j : ℕ, ∀ y : ℝ, |iteratedDeriv j (saddleCut w χ p) y| ≤ Kρ j := by
  subst hwP
  set w := chartW P m₁ with hw
  have hw0 : 0 < w := chartW_pos P m₁
  choose Pχ hPχ0 hPχ using fun j => bdd_iteratedDeriv_of_compact hχ (a := w / 4) hχ0 j
  refine ⟨fun j => max 0 (compK 1 Pχ (fun k => ((chartKX P m₁) (k + 1))) 1 j) * (4 / 3) ^ j,
    fun j => mul_nonneg (le_max_left _ _) (by positivity), ?_⟩
  intro p hp hpS hm h2
  obtain ⟨-, hX, -⟩ := chart_symbols hp hpS hm₁ hm
  have hwsub : Icc (1 - w) (1 + w) ⊆ win0 := Icc_sub_win0 (chartW_le_quarter P m₁)
  have hVsub : Ioo (1 - w) (1 + w) ⊆ win0 := fun y hy => hwsub (Ioo_subset_Icc_self hy)
  have habs := fun {y : ℝ} (hy : y ∈ Icc (1 - w) (1 + w)) => chart_abs_bounds hp hpS hm₁ hm h2 hy
  -- vanishing outside `|y - 1| ≤ w / 2`
  have hzero : ∀ y, w / 2 < |y - 1| → saddleCut w χ p y = 0 := by
    intro y hy
    unfold saddleCut
    split_ifs with hV
    · have hVI : y ∈ Icc (1 - w) (1 + w) := Ioo_subset_Icc_self hV
      apply hχ0
      have := (habs hVI).1
      linarith
    · rfl
  have hone : ∀ y, |y - 1| ≤ w / 12 → saddleCut w χ p y = 1 := by
    intro y hy
    have hV : y ∈ Ioo (1 - w) (1 + w) := by
      rw [abs_le] at hy; constructor <;> linarith [hy.1, hy.2]
    have hsc : saddleCut w χ p y = χ (XcOf p y) := by simp [saddleCut, hV]
    rw [hsc]
    apply hχ1
    have := (habs (Ioo_subset_Icc_self hV)).2
    linarith
  -- the cutoff is `χ ∘ X` near each point of the window
  have hcompEq : ∀ y ∈ Ioo (1 - w) (1 + w), saddleCut w χ p =ᶠ[𝓝 y] fun z => χ (XcOf p z) := by
    intro y hy
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    simp [saddleCut, hz]
  have hXcdAt : ∀ y ∈ Ioo (1 - w) (1 + w), ContDiffAt ℝ ∞ (XcOf p) y := fun y hy => hX.contDiffAt' (hVsub hy)
  have hcd : ContDiff ℝ ∞ (saddleCut w χ p) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Ioo (1 - w) (1 + w)
    · exact (hχ.contDiffAt.comp y (hXcdAt y hy)).congr_of_eventuallyEq (hcompEq y hy)
    · have hy' : w / 2 < |y - 1| := by
        rw [Set.mem_Ioo, not_and_or] at hy
        rcases hy with h | h
        · rw [abs_of_nonpos (by linarith [not_lt.mp h])]; linarith [not_lt.mp h]
        · rw [abs_of_nonneg (by linarith [not_lt.mp h])]; linarith [not_lt.mp h]
      have hev : saddleCut w χ p =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {z : ℝ | w / 2 < |z - 1|} :=
          isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
        filter_upwards [hopen.mem_nhds hy'] with z hz using hzero z hz
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have h01 : ∀ y, 0 ≤ saddleCut w χ p y ∧ saddleCut w χ p y ≤ 1 := by
    intro y
    unfold saddleCut
    split_ifs
    · exact hχ01 _
    · exact ⟨le_rfl, zero_le_one⟩
  have hcomp := SymW.comp_smooth (S := Ioo (1 - w) (1 + w)) (w := fun _ => (1 : ℝ)) (f := XcOf p) (Φ := χ)
    (V := univ) (P := Pχ) (B := 1) (L := 1) (hX.mono_set hVsub) isOpen_univ hχ.contDiffOn
    (fun x _ => mem_univ _) (fun j x _ => hPχ j _) hPχ0 (fun _ _ => le_rfl) zero_le_one
    (fun x _ => by simpa using (abs_of_nonneg (hχ01 _).1).le.trans (hχ01 _).2)
  refine ⟨hcd, h01, hzero, hone, ?_⟩
  intro j y
  by_cases hV : y ∈ Ioo (1 - w) (1 + w)
  · rw [(hcompEq y hV).iteratedDeriv_eq j]
    have := hcomp.bound j y hV
    have hyw := hVsub hV
    have hy0 : 0 < y := by linarith [hyw.1]
    have hI : (y ^ j)⁻¹ ≤ (4 / 3) ^ j := by
      have : (y ^ j)⁻¹ ≤ ((3 / 4 : ℝ) ^ j)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hyw.1 j)
      calc (y ^ j)⁻¹ ≤ ((3 / 4 : ℝ) ^ j)⁻¹ := this
        _ = (4 / 3) ^ j := by rw [← inv_pow]; norm_num
    refine this.trans ?_
    have hK0 := compK_nonneg (L := (1 : ℝ)) (P := Pχ) (A := fun k => chartKX P m₁ (k + 1)) (B := 1) zero_le_one hPχ0
      (fun k => hX.K_nonneg (k + 1)) j
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_left hI hK0).trans (mul_le_mul_of_nonneg_right (le_max_right 0 _) (by positivity))
  · -- outside the window the cutoff vanishes near `y`
    have hy1 : w ≤ |y - 1| := by
      rw [Set.mem_Ioo, not_and_or] at hV
      rcases hV with h | h
      · rw [abs_of_nonpos (by linarith [not_lt.mp h])]; linarith [not_lt.mp h]
      · rw [abs_of_nonneg (by linarith [not_lt.mp h])]; linarith [not_lt.mp h]
    have hev : saddleCut w χ p =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {z : ℝ | w / 2 < |z - 1|} :=
        isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
      filter_upwards [hopen.mem_nhds (by linarith : w / 2 < |y - 1|)] with z hz using hzero z hz
    have h0' : iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) y = 0 := iteratedDeriv_const_zero
    rw [hev.iteratedDeriv_eq j, h0', abs_zero]
    exact mul_nonneg (le_max_left _ _) (by positivity)


/-- info: 'FormalResearch.SignUncertainty.FctSym.saddleCut_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddleCut_props

end FormalResearch.SignUncertainty.FctSym
