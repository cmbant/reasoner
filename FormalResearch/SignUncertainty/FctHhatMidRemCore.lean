/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctEvenDivide
public import FormalResearch.SignUncertainty.FctHhatMidCoeff

/-!
# Core divided-difference, one-step IBP, and `MidCompJet` machinery for the `ĥ` middle band

This module provides the three analytical engines for Step 3b (`HhatMidDivRemStmt h`):

1. **Newton divided differences via integral representation (`divDiff1`)**:
   `divDiff1 f a w = ∫ t in (0 : ℝ)..1, deriv f (a + t * (w - a))`.
   Satisfies `f w - f a = (w - a) * divDiff1 f a w` with uniform `C^1` and `C^2` derivative
   bounds on `Icc 0 R` requiring **no lower bound** on `a` (in particular, valid for all `S_w > 0`).
2. **One-step integration by parts (`hhatMid_divRem_one_ibp`)**:
   bounds the divided-remainder integral in the CFU variable `s ∈ (0, s_max)` by
   `C * c⁻¹ * (M₂ s_max^{3/2} + M₃ s_max^{7/2} + N₁ s_max^{1/2} + N₂ s_max^{5/2})`
   via a single IBP using `(s² - ã) e^{ic(ãs - s³/3)} = (i/c) ∂_s e^{ic(ãs - s³/3)}`, with
   vanishing boundary terms at both `0` and `s_max`.
3. **Two-scale jet closure class `MidCompJet C τ₁ U f`**:
   `C^3` functions on an open set `U` with `|f|, |f'| ≤ C`, `|f''| ≤ C / τ₁`, `|f'''| ≤ C / τ₁³`.
   Closed under constants, addition, scalar multiplication, multiplication, full self-composition
   (`MidCompJet.comp`), and even/odd lifting via `FctEvenDivide.evenLift`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-! ### 1. Parameter integrals and Newton divided differences -/

/-- First divided difference `divDiff1 f a w = ∫ t in 0..1, f'(a + t (w - a))`. -/
noncomputable def divDiff1 (f : ℝ → ℝ) (a w : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv f (a + t * (w - a))

private lemma convex_seg_mem_Ioo {lo hi a x t : ℝ} (ha : a ∈ Ioo lo hi) (hx : x ∈ Ioo lo hi)
    (ht : t ∈ Icc (0 : ℝ) 1) : a + t * (x - a) ∈ Ioo lo hi := by
  have h1 : a + t * (x - a) = (1 - t) * a + t * x := by ring
  rw [h1]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  constructor
  · have hlo1 : (1 - t) * lo ≤ (1 - t) * a := mul_le_mul_of_nonneg_left ha.1.le ht1
    have hlo2 : t * lo ≤ t * x := mul_le_mul_of_nonneg_left hx.1.le ht0
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp; exact ha.1
    · have hlt : t * lo < t * x := mul_lt_mul_of_pos_left hx.1 ht_pos
      linarith
  · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp; exact ha.2
    · have hhi1 : (1 - t) * a ≤ (1 - t) * hi := mul_le_mul_of_nonneg_left ha.2.le ht1
      have hhi2 : t * x < t * hi := mul_lt_mul_of_pos_left hx.2 ht_pos
      linarith

private lemma convex_seg_mem_Icc {lo hi a x t : ℝ} (ha : a ∈ Icc lo hi) (hx : x ∈ Icc lo hi)
    (ht : t ∈ Icc (0 : ℝ) 1) : a + t * (x - a) ∈ Icc lo hi := by
  have h1 : a + t * (x - a) = (1 - t) * a + t * x := by ring
  rw [h1]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  constructor
  · have h1 := mul_le_mul_of_nonneg_left ha.1 ht1
    have h2 := mul_le_mul_of_nonneg_left hx.1 ht0
    linarith
  · have h1 := mul_le_mul_of_nonneg_left ha.2 ht1
    have h2 := mul_le_mul_of_nonneg_left hx.2 ht0
    linarith

/-- Exact factorization `f w - f a = (w - a) * divDiff1 f a w` on an open interval `Ioo lo hi`. -/
lemma divDiff1_mul_eq {f : ℝ → ℝ} {lo hi a w : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioo lo hi)) (ha : a ∈ Ioo lo hi) (hw : w ∈ Ioo lo hi) :
    f w - f a = (w - a) * divDiff1 f a w := by
  unfold divDiff1
  have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => f (a + s * (w - a))) ((w - a) * deriv f (a + t * (w - a))) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hmem : a + t * (w - a) ∈ Ioo lo hi := convex_seg_mem_Ioo ha hw ht
    have hfd : HasDerivAt f (deriv f (a + t * (w - a))) (a + t * (w - a)) :=
      ((hf.contDiffAt (isOpen_Ioo.mem_nhds hmem)).differentiableAt (by norm_num)).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ => a + s * (w - a)) (w - a) t := by
      simpa using ((hasDerivAt_id t).mul_const (w - a)).const_add a
    exact (hfd.comp t hlin).congr_deriv (by ring)
  have hcont_df : ContinuousOn (deriv f) (Ioo lo hi) := by
    have h := hf.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn (by norm_num)
    exact h.congr fun x hx => (derivWithin_of_isOpen isOpen_Ioo hx).symm
  have hint : IntervalIntegrable (fun t : ℝ => (w - a) * deriv f (a + t * (w - a))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (hcont_df.comp (by fun_prop : Continuous fun t : ℝ => a + t * (w - a)).continuousOn
      (fun t ht => convex_seg_mem_Ioo ha hw ht))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa using hftc.symm

/-- Continuity of parameter integrals `x ↦ ∫ t in 0..1, p t * φ (a + t * (x - a))` on `Ioo lo hi`. -/
lemma continuousOn_paramIntegral {p φ : ℝ → ℝ} {lo hi a : ℝ}
    (hp : ContinuousOn p (Icc 0 1)) (hφ : ContinuousOn φ (Ioo lo hi)) (ha : a ∈ Ioo lo hi) :
    ContinuousOn (fun x : ℝ => ∫ t in (0 : ℝ)..1, p t * φ (a + t * (x - a))) (Ioo lo hi) := by
  intro w hw
  have hε_pos : 0 < min (w - lo) (hi - w) / 2 := by
    have h1 : 0 < w - lo := sub_pos.mpr hw.1
    have h2 : 0 < hi - w := sub_pos.mpr hw.2
    positivity
  set δ := min (w - lo) (hi - w) / 2
  have hδ1 : δ ≤ (w - lo) / 2 := by dsimp only [δ]; linarith [min_le_left (w - lo) (hi - w)]
  have hδ2 : δ ≤ (hi - w) / 2 := by dsimp only [δ]; linarith [min_le_right (w - lo) (hi - w)]
  have hw_lo : lo < w - δ := by linarith [hw.1, hδ1]
  have hw_hi : w + δ < hi := by linarith [hw.2, hδ2]
  -- Compact box containing all `a + t * (x - a)` for `x ∈ Icc (w - δ) (w + δ)` and `t ∈ Icc 0 1`
  set Lc := min a (w - δ)
  set Rc := max a (w + δ)
  have hsub : Icc Lc Rc ⊆ Ioo lo hi := fun y hy => by
    have h1 : lo < Lc := lt_min ha.1 hw_lo
    have h2 : Rc < hi := max_lt ha.2 hw_hi
    exact ⟨lt_of_lt_of_le h1 hy.1, lt_of_le_of_lt hy.2 h2⟩
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ.mono hsub)
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have hMp0 : 0 ≤ max Mp 0 := le_max_right _ _
  have hMφ0 : 0 ≤ max Mφ 0 := le_max_right _ _
  have hcontAt : ContinuousAt (fun x : ℝ => ∫ t in (0 : ℝ)..1, p t * φ (a + t * (x - a))) w := by
    have heq : (fun x : ℝ => ∫ t in (0 : ℝ)..1, p t * φ (a + t * (x - a))) =
        fun x : ℝ => ∫ t in Ioc (0 : ℝ) 1, p t * φ (a + t * (x - a)) := by
      ext x; exact intervalIntegral.integral_of_le zero_le_one
    rw [heq]
    refine continuousAt_of_dominated (bound := fun _ : ℝ => max Mp 0 * max Mφ 0) ?_ ?_ ?_ ?_
    · filter_upwards [isOpen_Ioo.mem_nhds (show w ∈ Ioo (w - δ) (w + δ) from ⟨by linarith, by linarith⟩)] with x hx
      have hx_mem : x ∈ Ioo lo hi := ⟨lt_trans hw_lo hx.1, lt_trans hx.2 hw_hi⟩
      have hc : ContinuousOn (fun t : ℝ => p t * φ (a + t * (x - a))) (Icc 0 1) :=
        hp.mul (hφ.comp (by fun_prop : Continuous fun t : ℝ => a + t * (x - a)).continuousOn
          (fun t ht => convex_seg_mem_Ioo ha hx_mem ht))
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [isOpen_Ioo.mem_nhds (show w ∈ Ioo (w - δ) (w + δ) from ⟨by linarith, by linarith⟩)] with x hx
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hseg : a + t * (x - a) ∈ Icc Lc Rc :=
        convex_seg_mem_Icc ⟨min_le_left _ _, le_max_left _ _⟩
          ⟨(min_le_right _ _).trans hx.1.le, hx.2.le.trans (le_max_right _ _)⟩ ht'
      rw [Real.norm_eq_abs, abs_mul]
      have b1 : |p t| ≤ max Mp 0 := by
        have h := hMp t ht'; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
      have b2 : |φ (a + t * (x - a))| ≤ max Mφ 0 := by
        have h := hMφ _ hseg; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
      exact mul_le_mul b1 b2 (abs_nonneg _) hMp0
    · exact integrableOn_const (by simp)
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hseg : a + t * (w - a) ∈ Ioo lo hi := convex_seg_mem_Ioo ha hw ht'
      have hc_lin : ContinuousAt (fun x : ℝ => a + t * (x - a)) w := by fun_prop
      have hc_comp : ContinuousAt (fun x : ℝ => φ (a + t * (x - a))) w :=
        ContinuousAt.comp (g := φ) (f := fun x : ℝ => a + t * (x - a))
          (hφ.continuousAt (isOpen_Ioo.mem_nhds hseg)) hc_lin
      exact continuousAt_const.mul hc_comp
  exact hcontAt.continuousWithinAt

/-- Differentiation under the integral sign for `x ↦ ∫ t in 0..1, p t * φ (a + t * (x - a))`. -/
lemma hasDerivAt_paramIntegral {p φ : ℝ → ℝ} {lo hi a w : ℝ}
    (hp : ContinuousOn p (Icc 0 1)) (hφ : ContDiffOn ℝ 1 φ (Ioo lo hi))
    (ha : a ∈ Ioo lo hi) (hw : w ∈ Ioo lo hi) :
    HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..1, p t * φ (a + t * (x - a)))
      (∫ t in (0 : ℝ)..1, (t * p t) * deriv φ (a + t * (w - a))) w := by
  have hδ_pos : 0 < min (w - lo) (hi - w) / 2 := by
    have h1 : 0 < w - lo := sub_pos.mpr hw.1
    have h2 : 0 < hi - w := sub_pos.mpr hw.2
    positivity
  set δ := min (w - lo) (hi - w) / 2
  have hδ1 : δ ≤ (w - lo) / 2 := by dsimp only [δ]; linarith [min_le_left (w - lo) (hi - w)]
  have hδ2 : δ ≤ (hi - w) / 2 := by dsimp only [δ]; linarith [min_le_right (w - lo) (hi - w)]
  have hw_lo : lo < w - δ := by linarith [hw.1, hδ1]
  have hw_hi : w + δ < hi := by linarith [hw.2, hδ2]
  set Lc := min a (w - δ)
  set Rc := max a (w + δ)
  have hsub : Icc Lc Rc ⊆ Ioo lo hi := fun y hy => by
    have h1 : lo < Lc := lt_min ha.1 hw_lo
    have h2 : Rc < hi := max_lt ha.2 hw_hi
    exact ⟨lt_of_lt_of_le h1 hy.1, lt_of_le_of_lt hy.2 h2⟩
  have hcont_dφ : ContinuousOn (deriv φ) (Ioo lo hi) := by
    have h := hφ.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn (by norm_num)
    exact h.congr fun x hx => (derivWithin_of_isOpen isOpen_Ioo hx).symm
  obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont_dφ.mono hsub)
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have hMp0 : 0 ≤ max Mp 0 := le_max_right _ _
  have hMd0 : 0 ≤ max Md 0 := le_max_right _ _
  have hs : Ioo (w - δ) (w + δ) ∈ 𝓝 w := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hfin := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := (0 : ℝ)) (b := 1)
    (F := fun x t => p t * φ (a + t * (x - a)))
    (F' := fun x t => (t * p t) * deriv φ (a + t * (x - a)))
    (x₀ := w) (s := Ioo (w - δ) (w + δ)) (bound := fun _ => max Mp 0 * max Md 0) hs
    (by
      filter_upwards [hs] with x hx
      have hx_mem : x ∈ Ioo lo hi := ⟨lt_trans hw_lo hx.1, lt_trans hx.2 hw_hi⟩
      rw [uIoc_of_le zero_le_one]
      have hc : ContinuousOn (fun t : ℝ => p t * φ (a + t * (x - a))) (Icc 0 1) :=
        hp.mul (hφ.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => a + t * (x - a)).continuousOn
          (fun t ht => convex_seg_mem_Ioo ha hx_mem ht))
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      have hc : ContinuousOn (fun t : ℝ => p t * φ (a + t * (w - a))) (Icc 0 1) :=
        hp.mul (hφ.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => a + t * (w - a)).continuousOn
          (fun t ht => convex_seg_mem_Ioo ha hw ht))
      exact hc.intervalIntegrable_of_Icc zero_le_one)
    (by
      rw [uIoc_of_le zero_le_one]
      have hc : ContinuousOn (fun t : ℝ => (t * p t) * deriv φ (a + t * (w - a))) (Icc 0 1) :=
        (continuous_id.continuousOn.mul hp).mul
          (hcont_dφ.comp (by fun_prop : Continuous fun t : ℝ => a + t * (w - a)).continuousOn
            (fun t ht => convex_seg_mem_Ioo ha hw ht))
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Eventually.of_forall fun t ht x hx => by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hseg : a + t * (x - a) ∈ Icc Lc Rc :=
        convex_seg_mem_Icc ⟨min_le_left _ _, le_max_left _ _⟩
          ⟨(min_le_right _ _).trans hx.1.le, hx.2.le.trans (le_max_right _ _)⟩ ht'
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht'.1]
      have b1 : |p t| ≤ max Mp 0 := by
        have h := hMp t ht'; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
      have b2 : |deriv φ (a + t * (x - a))| ≤ max Md 0 := by
        have h := hMd _ hseg; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
      calc t * |p t| * |deriv φ (a + t * (x - a))|
          ≤ 1 * max Mp 0 * max Md 0 := by gcongr; exact ht'.2
        _ = max Mp 0 * max Md 0 := by ring)
    intervalIntegrable_const
    (Eventually.of_forall fun t ht x hx => by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hx_mem : x ∈ Ioo lo hi := ⟨lt_trans hw_lo hx.1, lt_trans hx.2 hw_hi⟩
      have hseg : a + t * (x - a) ∈ Ioo lo hi := convex_seg_mem_Ioo ha hx_mem ht'
      have hφd : HasDerivAt φ (deriv φ (a + t * (x - a))) (a + t * (x - a)) :=
        ((hφ.contDiffAt (isOpen_Ioo.mem_nhds hseg)).differentiableAt (by norm_num)).hasDerivAt
      have hlin : HasDerivAt (fun y : ℝ => a + t * (y - a)) t x := by
        simpa using (((hasDerivAt_id x).sub_const a).const_mul t).const_add a
      exact ((hφd.comp x hlin).const_mul (p t)).congr_deriv (by ring))
  exact hfin.2

/-- `divDiff1 f a` is `C^1` on `Ioo lo hi` with derivative `∫ t in 0..1, t * f''(a + t(w - a))`. -/
lemma divDiff1_contDiffOn_one {f : ℝ → ℝ} {lo hi a : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo lo hi)) (ha : a ∈ Ioo lo hi) :
    ContDiffOn ℝ 1 (divDiff1 f a) (Ioo lo hi) ∧
    ∀ w ∈ Ioo lo hi, deriv (divDiff1 f a) w =
      ∫ t in (0 : ℝ)..1, t * iteratedDeriv 2 f (a + t * (w - a)) := by
  have hdf_cd : ContDiffOn ℝ 1 (deriv f) (Ioo lo hi) := by
    have h := hf.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact h
  have hd : ∀ w ∈ Ioo lo hi, HasDerivAt (divDiff1 f a)
      (∫ t in (0 : ℝ)..1, t * iteratedDeriv 2 f (a + t * (w - a))) w := fun w hw => by
    have h := hasDerivAt_paramIntegral (p := fun _ => 1) continuousOn_const hdf_cd ha hw
    have heq1 : (fun x : ℝ => ∫ t in (0 : ℝ)..1, (1 : ℝ) * deriv f (a + t * (x - a))) = divDiff1 f a := by
      ext x; unfold divDiff1; simp
    have heq2 : (∫ t in (0 : ℝ)..1, (t * 1) * deriv (deriv f) (a + t * (w - a))) =
        ∫ t in (0 : ℝ)..1, t * iteratedDeriv 2 f (a + t * (w - a)) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [mul_one, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq1, heq2] at h
    exact h
  have hd_eq : ∀ w ∈ Ioo lo hi, deriv (divDiff1 f a) w =
      ∫ t in (0 : ℝ)..1, t * iteratedDeriv 2 f (a + t * (w - a)) := fun w hw => (hd w hw).deriv
  have hd2_cont : ContinuousOn (iteratedDeriv 2 f) (Ioo lo hi) := by
    have h := hf.continuousOn_iteratedDerivWithin (by norm_num : (2 : WithTop ℕ∞) ≤ 2) isOpen_Ioo.uniqueDiffOn
    exact h.congr fun x hx => (iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
      (hf.contDiffAt (isOpen_Ioo.mem_nhds hx)) hx).symm
  have hd_cont : ContinuousOn (deriv (divDiff1 f a)) (Ioo lo hi) :=
    (continuousOn_paramIntegral continuous_id.continuousOn hd2_cont ha).congr hd_eq
  refine ⟨?_, hd_eq⟩
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1 : ℕ) by norm_num, Nat.cast_succ,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun w hw => (hd w hw).differentiableAt.differentiableWithinAt,
    by norm_num, contDiffOn_zero.mpr hd_cont⟩

/-- `divDiff1 f a` is `C^2` on `Ioo lo hi` with second derivative `∫ t in 0..1, t^2 * f'''(a + t(w - a))`. -/
lemma divDiff1_contDiffOn_two {f : ℝ → ℝ} {lo hi a : ℝ}
    (hf : ContDiffOn ℝ 3 f (Ioo lo hi)) (ha : a ∈ Ioo lo hi) :
    ContDiffOn ℝ 2 (divDiff1 f a) (Ioo lo hi) ∧
    ∀ w ∈ Ioo lo hi, iteratedDeriv 2 (divDiff1 f a) w =
      ∫ t in (0 : ℝ)..1, t ^ 2 * iteratedDeriv 3 f (a + t * (w - a)) := by
  have hf2 : ContDiffOn ℝ 2 f (Ioo lo hi) := hf.of_le (by norm_num)
  obtain ⟨h1_cd, h1_eq⟩ := divDiff1_contDiffOn_one hf2 ha
  have hf2_cd : ContDiffOn ℝ 1 (iteratedDeriv 2 f) (Ioo lo hi) := by
    have h1 : ContDiffOn ℝ 2 (deriv f) (Ioo lo hi) :=
      hf.deriv_of_isOpen isOpen_Ioo (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have h2 : ContDiffOn ℝ 1 (deriv (deriv f)) (Ioo lo hi) :=
      h1.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have heq : deriv (deriv f) = iteratedDeriv 2 f := by
      ext x; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rwa [heq] at h2
  have hd2 : ∀ w ∈ Ioo lo hi, HasDerivAt (deriv (divDiff1 f a))
      (∫ t in (0 : ℝ)..1, t ^ 2 * iteratedDeriv 3 f (a + t * (w - a))) w := fun w hw => by
    have h := hasDerivAt_paramIntegral (p := fun t => t) continuous_id.continuousOn hf2_cd ha hw
    have hev : (fun x : ℝ => ∫ t in (0 : ℝ)..1, t * iteratedDeriv 2 f (a + t * (x - a))) =ᶠ[𝓝 w]
        deriv (divDiff1 f a) := by
      filter_upwards [isOpen_Ioo.mem_nhds hw] with x hx using (h1_eq x hx).symm
    have h' := h.congr_of_eventuallyEq hev.symm
    have heq2 : (∫ t in (0 : ℝ)..1, (t * t) * deriv (iteratedDeriv 2 f) (a + t * (w - a))) =
        ∫ t in (0 : ℝ)..1, t ^ 2 * iteratedDeriv 3 f (a + t * (w - a)) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← pow_two, ← iteratedDeriv_succ]
    rwa [heq2] at h'
  have hd2_eq : ∀ w ∈ Ioo lo hi, iteratedDeriv 2 (divDiff1 f a) w =
      ∫ t in (0 : ℝ)..1, t ^ 2 * iteratedDeriv 3 f (a + t * (w - a)) := fun w hw => by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hd2 w hw).deriv
  have hf3_cont : ContinuousOn (iteratedDeriv 3 f) (Ioo lo hi) := by
    have h := hf.continuousOn_iteratedDerivWithin (by norm_num : (3 : WithTop ℕ∞) ≤ 3) isOpen_Ioo.uniqueDiffOn
    exact h.congr fun x hx => (iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
      (hf.contDiffAt (isOpen_Ioo.mem_nhds hx)) hx).symm
  have hd2_cont : ContinuousOn (deriv (deriv (divDiff1 f a))) (Ioo lo hi) := by
    have h := continuousOn_paramIntegral (p := fun t : ℝ => t ^ 2) (continuous_id.pow 2).continuousOn hf3_cont ha
    refine h.congr fun w hw => ?_
    rw [show deriv (deriv (divDiff1 f a)) w = iteratedDeriv 2 (divDiff1 f a) w from by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one], hd2_eq w hw]
  refine ⟨?_, hd2_eq⟩
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) + 1 : ℕ) by norm_num, Nat.cast_succ,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun w hw => (h1_cd.contDiffAt (isOpen_Ioo.mem_nhds hw)).differentiableAt (by norm_num) |>.differentiableWithinAt,
    by norm_num, ?_⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) + 1 : ℕ) by norm_num, Nat.cast_succ,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun w hw => (hd2 w hw).differentiableAt.differentiableWithinAt, by norm_num, contDiffOn_zero.mpr hd2_cont⟩

/-- Uniform bound on `|∫ t in 0..1, t^k * g (a + t(w - a))|` when `|g| ≤ M` on `Icc 0 R`. -/
private lemma abs_paramIntegral_pow_le {g : ℝ → ℝ} {R a w M : ℝ} (k : ℕ) (_hM : 0 ≤ M)
    (ha : a ∈ Icc (0 : ℝ) R) (hw : w ∈ Icc (0 : ℝ) R)
    (hbd : ∀ x ∈ Icc (0 : ℝ) R, |g x| ≤ M) :
    |∫ t in (0 : ℝ)..1, t ^ k * g (a + t * (w - a))| ≤ M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M)
    (f := fun t : ℝ => t ^ k * g (a + t * (w - a))) (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hseg : a + t * (w - a) ∈ Icc (0 : ℝ) R := convex_seg_mem_Icc ha hw ht'
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht'.1]
      have htk : t ^ k ≤ 1 := pow_le_one₀ ht'.1 ht'.2
      calc t ^ k * |g (a + t * (w - a))| ≤ 1 * M := mul_le_mul htk (hbd _ hseg) (abs_nonneg _) zero_le_one
        _ = M := one_mul M)
  simpa [Real.norm_eq_abs] using h

/-- Uniform bounds on `Q_odd = divDiff1 h_odd a` from `C^2` bounds on `h_odd`. -/
lemma divDiff1_bounds {h : ℝ → ℝ} {lo hi R a N1 N2 : ℝ}
    (hh : ContDiffOn ℝ 2 h (Ioo lo hi)) (hsub : Icc (0 : ℝ) R ⊆ Ioo lo hi)
    (ha : a ∈ Icc (0 : ℝ) R) (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2)
    (hb1 : ∀ x ∈ Icc (0 : ℝ) R, |deriv h x| ≤ N1)
    (hb2 : ∀ x ∈ Icc (0 : ℝ) R, |iteratedDeriv 2 h x| ≤ N2) :
    ContDiffOn ℝ 1 (divDiff1 h a) (Ioo lo hi) ∧
    (∀ w ∈ Icc (0 : ℝ) R, h w - h a = (w - a) * divDiff1 h a w) ∧
    (∀ w ∈ Icc (0 : ℝ) R, |divDiff1 h a w| ≤ N1) ∧
    (∀ w ∈ Icc (0 : ℝ) R, |deriv (divDiff1 h a) w| ≤ N2) := by
  obtain ⟨hcd, hder⟩ := divDiff1_contDiffOn_one hh (hsub ha)
  refine ⟨hcd,
    fun w hw => divDiff1_mul_eq (hh.of_le (by norm_num)) (hsub ha) (hsub hw),
    fun w hw => by
      have := abs_paramIntegral_pow_le (g := deriv h) 0 hN1 ha hw hb1
      simpa [divDiff1] using this,
    fun w hw => by
      rw [hder w (hsub hw)]
      have := abs_paramIntegral_pow_le (g := iteratedDeriv 2 h) 1 hN2 ha hw hb2
      simpa using this⟩

/-- Uniform bounds on `Q_ev = divDiff1 (divDiff1 F 0) a` from `C^3` bounds on `F`. -/
lemma divDiff2_bounds {F : ℝ → ℝ} {lo hi R a α₁ M2 M3 : ℝ}
    (hF : ContDiffOn ℝ 3 F (Ioo lo hi)) (hsub : Icc (0 : ℝ) R ⊆ Ioo lo hi)
    (hR : 0 ≤ R) (ha_pos : 0 < a) (ha_le : a ≤ R)
    (hF0 : F 0 = 1) (hFa : F a = 1 + α₁ * a)
    (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3)
    (hb2 : ∀ x ∈ Icc (0 : ℝ) R, |iteratedDeriv 2 F x| ≤ M2)
    (hb3 : ∀ x ∈ Icc (0 : ℝ) R, |iteratedDeriv 3 F x| ≤ M3) :
    let Q := divDiff1 (divDiff1 F 0) a
    ContDiffOn ℝ 1 Q (Ioo lo hi) ∧
    (∀ w ∈ Icc (0 : ℝ) R, F w - 1 - α₁ * w = w * (w - a) * Q w) ∧
    (∀ w ∈ Icc (0 : ℝ) R, |Q w| ≤ M2) ∧
    (∀ w ∈ Icc (0 : ℝ) R, |deriv Q w| ≤ M3) := by
  intro Q
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) R := ⟨le_rfl, hR⟩
  have ha_mem : a ∈ Icc (0 : ℝ) R := ⟨ha_pos.le, ha_le⟩
  obtain ⟨hg_cd, hg_d2⟩ := divDiff1_contDiffOn_two hF (hsub h0_mem)
  obtain ⟨_, hg_d1⟩ := divDiff1_contDiffOn_one (hF.of_le (by norm_num)) (hsub h0_mem)
  set g := divDiff1 F 0
  have hg_a : g a = α₁ := by
    have hmul := divDiff1_mul_eq (hF.of_le (by norm_num)) (hsub h0_mem) (hsub ha_mem)
    rw [hF0, hFa, sub_zero] at hmul
    have h1 : a * α₁ = a * g a := by linarith only [hmul]
    exact (mul_left_cancel₀ ha_pos.ne' h1).symm
  have hg_b1 : ∀ x ∈ Icc (0 : ℝ) R, |deriv g x| ≤ M2 := fun x hx => by
    rw [hg_d1 x (hsub hx)]
    simpa using abs_paramIntegral_pow_le (g := iteratedDeriv 2 F) 1 hM2 h0_mem hx hb2
  have hg_b2 : ∀ x ∈ Icc (0 : ℝ) R, |iteratedDeriv 2 g x| ≤ M3 := fun x hx => by
    rw [hg_d2 x (hsub hx)]
    exact abs_paramIntegral_pow_le (g := iteratedDeriv 3 F) 2 hM3 h0_mem hx hb3
  obtain ⟨hQ_cd, hQ_fac, hQ_b0, hQ_b1⟩ := divDiff1_bounds hg_cd hsub ha_mem hM2 hM3 hg_b1 hg_b2
  refine ⟨hQ_cd, fun w hw => ?_, hQ_b0, hQ_b1⟩
  have h1 := divDiff1_mul_eq (hF.of_le (by norm_num)) (hsub h0_mem) (hsub hw)
  rw [hF0, sub_zero] at h1
  have h2 := hQ_fac w hw
  rw [hg_a] at h2
  have h3 : F w - 1 - α₁ * w = w * (g w - α₁) := by linarith only [h1]
  rw [h3, h2]; ring

/-! ### 2. One-step IBP bound for the divided remainder in the CFU variable `s` -/

/-- **One-step IBP bound on the divided remainder** in the CFU variable `s ∈ (0, smax)`:
requires **no lower bound** on `ã > 0` (uniform over all `S_w > 0`). -/
theorem hhatMid_divRem_one_ibp {c ε₀ smax ã α₁ γ₁ B_χ R lo hi M2 M3 N1 N2 : ℝ}
    {χ F_ev h_odd : ℝ → ℝ}
    (hc : 0 < c) (hε0 : 0 < ε₀) (hcε : c * ε₀ ≤ 1)
    (hsmax : 0 < smax) (hsmax1 : smax ≤ 1)
    (hã_pos : 0 < ã) (hã_le : ã ≤ R) (hsmax2_le : smax ^ 2 ≤ R)
    (hsub : Icc (0 : ℝ) R ⊆ Ioo lo hi)
    (hBχ : 0 ≤ B_χ) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3) (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2)
    (hχ_cd : ContDiffOn ℝ 1 χ (Ioo (-(1 : ℝ)) (smax + 1)))
    (hχ_end : χ smax = 0)
    (hχ_bd : ∀ s ∈ Icc (0 : ℝ) smax, |χ s| ≤ 1)
    (hχ_d : ∀ s ∈ Ioo (0 : ℝ) smax, |deriv χ s| ≤ B_χ / s)
    (hF_cd : ContDiffOn ℝ 3 F_ev (Ioo lo hi))
    (hF0 : F_ev 0 = 1) (hFa : F_ev ã = 1 + α₁ * ã)
    (hF_b2 : ∀ w ∈ Icc (0 : ℝ) R, |iteratedDeriv 2 F_ev w| ≤ M2)
    (hF_b3 : ∀ w ∈ Icc (0 : ℝ) R, |iteratedDeriv 3 F_ev w| ≤ M3)
    (hh_cd : ContDiffOn ℝ 2 h_odd (Ioo lo hi))
    (hha : h_odd ã = γ₁)
    (hh_b1 : ∀ w ∈ Icc (0 : ℝ) R, |deriv h_odd w| ≤ N1)
    (hh_b2 : ∀ w ∈ Icc (0 : ℝ) R, |iteratedDeriv 2 h_odd w| ≤ N2) :
    ‖∫ s in Ioo (0 : ℝ) smax,
      ((χ s : ℝ) : ℂ) * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ)) *
        (((F_ev (s ^ 2) : ℝ) : ℂ) + Complex.I * ((s * h_odd (s ^ 2) : ℝ) : ℂ) -
          (1 + (α₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (γ₁ : ℂ) * (s : ℂ)))‖ ≤
      (2 * (B_χ + 4)) * c⁻¹ *
        (M2 * smax ^ (3 / 2 : ℝ) + M3 * smax ^ (7 / 2 : ℝ) +
          N1 * smax ^ (1 / 2 : ℝ) + N2 * smax ^ (5 / 2 : ℝ)) := by
  have hR0 : 0 ≤ R := le_trans (sq_nonneg smax) hsmax2_le
  obtain ⟨hQev_cd, hQev_fac, hQev_b0, hQev_b1⟩ :=
    divDiff2_bounds hF_cd hsub hR0 hã_pos hã_le hF0 hFa hM2 hM3 hF_b2 hF_b3
  obtain ⟨hQod_cd, hQod_fac, hQod_b0, hQod_b1⟩ :=
    divDiff1_bounds hh_cd hsub ⟨hã_pos.le, hã_le⟩ hN1 hN2 hh_b1 hh_b2
  set Q_ev := divDiff1 (divDiff1 F_ev 0) ã
  set Q_od := divDiff1 h_odd ã
  -- Define `A(s) = χ(s) * (ε₀ + i s)^{-1/2} * e^{-c ε₀ s²}` and `B(s) = s² Q_ev(s²) + i s Q_od(s²)`
  let A : ℝ → ℂ := fun s =>
    ((χ s : ℝ) : ℂ) * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
      Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ))
  let B : ℝ → ℂ := fun s =>
    ((s ^ 2 * Q_ev (s ^ 2) : ℝ) : ℂ) + Complex.I * ((s * Q_od (s ^ 2) : ℝ) : ℂ)
  let H : ℝ → ℂ := fun s => A s * B s
  let v : ℝ → ℂ := fun s =>
    (Complex.I / (c : ℂ)) * Complex.exp (Complex.I * ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ))
  let v' : ℝ → ℂ := fun s =>
    (((s ^ 2 - ã : ℝ) : ℂ)) * Complex.exp (Complex.I * ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ))
  -- Rewrite integrand as `H s * v' s` on `Ioo 0 smax`
  have hrew : ∀ s ∈ Ioo (0 : ℝ) smax,
      ((χ s : ℝ) : ℂ) * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ)) *
        (((F_ev (s ^ 2) : ℝ) : ℂ) + Complex.I * ((s * h_odd (s ^ 2) : ℝ) : ℂ) -
          (1 + (α₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (γ₁ : ℂ) * (s : ℂ))) =
      H s * v' s := fun s hs => by
    have hs2 : s ^ 2 ∈ Icc (0 : ℝ) R := ⟨sq_nonneg s, (pow_le_pow_left₀ hs.1.le hs.2.le 2).trans hsmax2_le⟩
    have h1 := hQev_fac (s ^ 2) hs2
    have h2 := hQod_fac (s ^ 2) hs2
    rw [hha] at h2
    have hamp : (((F_ev (s ^ 2) : ℝ) : ℂ) + Complex.I * ((s * h_odd (s ^ 2) : ℝ) : ℂ) -
          (1 + (α₁ : ℂ) * (s : ℂ) ^ 2 + Complex.I * (γ₁ : ℂ) * (s : ℂ))) =
        (((s ^ 2 - ã : ℝ) : ℂ)) * B s := by
      dsimp only [B]
      have hre : (F_ev (s ^ 2) : ℂ) - 1 - (α₁ : ℂ) * (s : ℂ) ^ 2 =
          ((s : ℂ) ^ 2 - (ã : ℂ)) * ((s : ℂ) ^ 2 * (Q_ev (s ^ 2) : ℂ)) := by
        have h1C := congrArg (fun x : ℝ => (x : ℂ)) h1
        push_cast at h1C ⊢
        linear_combination h1C
      have him : (s : ℂ) * (h_odd (s ^ 2) : ℂ) - (γ₁ : ℂ) * (s : ℂ) =
          ((s : ℂ) ^ 2 - (ã : ℂ)) * ((s : ℂ) * (Q_od (s ^ 2) : ℂ)) := by
        have h2C := congrArg (fun x : ℝ => (x : ℂ)) h2
        push_cast at h2C ⊢
        linear_combination (s : ℂ) * h2C
      push_cast
      linear_combination hre + Complex.I * him
    dsimp only [H, A, v']
    rw [hamp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hrew, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hsmax.le]
  -- Derivatives of `A`, `B`, `H`, and `v` on `Icc 0 smax`
  have hA_d : ∀ s ∈ Icc (0 : ℝ) smax, HasDerivAt A
      (((deriv χ s : ℝ) : ℂ) * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
          Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) +
        ((χ s : ℝ) : ℂ) * ((-(1 / 2 : ℂ)) * Complex.I * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ)))) *
          Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) +
        ((χ s : ℝ) : ℂ) * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
          (((-(2 * c * ε₀ * s : ℝ) : ℂ)) * Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)))) s := by
    intro s hs
    have hs_chi : s ∈ Ioo (-(1 : ℝ)) (smax + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd1 : HasDerivAt (fun t : ℝ => ((χ t : ℝ) : ℂ)) ((deriv χ s : ℝ) : ℂ) s := by
      have h := ((hχ_cd.contDiffAt (isOpen_Ioo.mem_nhds hs_chi)).differentiableAt (by norm_num)).hasDerivAt
      exact h.ofReal_comp
    have hd2 : HasDerivAt (fun t : ℝ => ((ε₀ : ℂ) + (t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))
        ((-(1 / 2 : ℂ)) * Complex.I * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ)))) s := by
      have hslit : (ε₀ : ℂ) + (s : ℂ) * Complex.I ∈ Complex.slitPlane := Or.inl (by simpa using hε0)
      have hlin : HasDerivAt (fun t : ℝ => (ε₀ : ℂ) + (t : ℂ) * Complex.I) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (ε₀ : ℂ)
      have hcp : HasDerivAt (fun t : ℝ => ((ε₀ : ℂ) + (t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))
          (Complex.I • (-(1 / 2 : ℂ) * ((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - 1))) s := by
        simpa [Function.comp_def] using
          (Complex.hasStrictDerivAt_cpow_const (c := -(1 / 2 : ℂ)) hslit).hasDerivAt.scomp s hlin
      refine hcp.congr_deriv ?_
      rw [smul_eq_mul, show (-(1 / 2 : ℂ)) - 1 = -(3 / 2 : ℂ) by norm_num]; ring
    have hd3 : HasDerivAt (fun t : ℝ => Complex.exp (((-(c * ε₀ * t ^ 2) : ℝ) : ℂ)))
        (((-(2 * c * ε₀ * s : ℝ) : ℂ)) * Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ))) s := by
      have harg : HasDerivAt (fun t : ℝ => -(c * ε₀ * t ^ 2)) (-(2 * c * ε₀ * s)) s := by
        have h := ((hasDerivAt_pow 2 s).const_mul (c * ε₀)).const_mul (-1 : ℝ)
        exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t => by ring)).congr_deriv (by ring)
      exact (harg.ofReal_comp.cexp).congr_deriv (by push_cast; ring)
    exact ((hd1.mul hd2).mul hd3).congr_deriv (by dsimp only [Pi.mul_apply]; ring)
  let A' : ℝ → ℂ := fun s =>
    ((deriv χ s : ℝ) : ℂ) * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) +
      ((χ s : ℝ) : ℂ) * ((-(1 / 2 : ℂ)) * Complex.I * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ)))) *
        Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) +
      ((χ s : ℝ) : ℂ) * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
        (((-(2 * c * ε₀ * s : ℝ) : ℂ)) * Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)))
  let B' : ℝ → ℂ := fun s =>
    ((2 * s * Q_ev (s ^ 2) + 2 * s ^ 3 * deriv Q_ev (s ^ 2) : ℝ) : ℂ) +
      Complex.I * ((Q_od (s ^ 2) + 2 * s ^ 2 * deriv Q_od (s ^ 2) : ℝ) : ℂ)
  have hB_d : ∀ s ∈ Icc (0 : ℝ) smax, HasDerivAt B (B' s) s := by
    intro s hs
    have hs2 : s ^ 2 ∈ Ioo lo hi := hsub ⟨sq_nonneg s, (pow_le_pow_left₀ hs.1 hs.2 2).trans hsmax2_le⟩
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have hq1 : HasDerivAt (fun t : ℝ => Q_ev (t ^ 2)) (deriv Q_ev (s ^ 2) * (2 * s)) s :=
      HasDerivAt.comp (h₂ := Q_ev) (h := fun t : ℝ => t ^ 2) s
        (((hQev_cd.contDiffAt (isOpen_Ioo.mem_nhds hs2)).differentiableAt (by norm_num)).hasDerivAt) hsq
    have hq2 : HasDerivAt (fun t : ℝ => Q_od (t ^ 2)) (deriv Q_od (s ^ 2) * (2 * s)) s :=
      HasDerivAt.comp (h₂ := Q_od) (h := fun t : ℝ => t ^ 2) s
        (((hQod_cd.contDiffAt (isOpen_Ioo.mem_nhds hs2)).differentiableAt (by norm_num)).hasDerivAt) hsq
    have hre : HasDerivAt (fun t : ℝ => t ^ 2 * Q_ev (t ^ 2))
        (2 * s * Q_ev (s ^ 2) + 2 * s ^ 3 * deriv Q_ev (s ^ 2)) s :=
      (hsq.mul hq1).congr_deriv (by ring)
    have him : HasDerivAt (fun t : ℝ => t * Q_od (t ^ 2))
        (Q_od (s ^ 2) + 2 * s ^ 2 * deriv Q_od (s ^ 2)) s :=
      ((hasDerivAt_id' s).mul hq2).congr_deriv (by ring)
    exact (hre.ofReal_comp.add (him.ofReal_comp.const_mul Complex.I))
  let H' : ℝ → ℂ := fun s => A' s * B s + A s * B' s
  have hH_d : ∀ s ∈ uIcc (0 : ℝ) smax, HasDerivAt H (H' s) s := fun s hs => by
    rw [uIcc_of_le hsmax.le] at hs
    exact (hA_d s hs).mul (hB_d s hs)
  have hv_d : ∀ s ∈ uIcc (0 : ℝ) smax, HasDerivAt v (v' s) s := fun s _ => by
    have hph : HasDerivAt (fun t : ℝ => c * (ã * t - t ^ 3 / 3)) (c * (ã - s ^ 2)) s := by
      have h1 := ((hasDerivAt_id s).const_mul ã).sub ((hasDerivAt_pow 3 s).div_const 3)
      exact (h1.const_mul c).congr_deriv (by ring)
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((c * (ã * t - t ^ 3 / 3) : ℝ) : ℂ)))
        ((Complex.I * ((c * (ã - s ^ 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ))) s :=
      ((hph.ofReal_comp.const_mul Complex.I).cexp).congr_deriv (by ring)
    have h := hexp.const_mul (Complex.I / (c : ℂ))
    refine h.congr_deriv ?_
    dsimp only [v']
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    push_cast
    calc Complex.I / (c : ℂ) * (Complex.I * ((c : ℂ) * ((ã : ℂ) - (s : ℂ) ^ 2)) *
            Complex.exp (Complex.I * ((c : ℂ) * ((ã : ℂ) * (s : ℂ) - (s : ℂ) ^ 3 / 3))))
        = (Complex.I * Complex.I) * ((c : ℂ) / (c : ℂ)) * ((ã : ℂ) - (s : ℂ) ^ 2) *
            Complex.exp (Complex.I * ((c : ℂ) * ((ã : ℂ) * (s : ℂ) - (s : ℂ) ^ 3 / 3))) := by ring
      _ = (-1) * 1 * ((ã : ℂ) - (s : ℂ) ^ 2) *
            Complex.exp (Complex.I * ((c : ℂ) * ((ã : ℂ) * (s : ℂ) - (s : ℂ) ^ 3 / 3))) := by
            rw [Complex.I_mul_I, div_self hcC]
      _ = ((s : ℂ) ^ 2 - (ã : ℂ)) *
            Complex.exp (Complex.I * ((c : ℂ) * ((ã : ℂ) * (s : ℂ) - (s : ℂ) ^ 3 / 3))) := by ring
  -- Continuity of `H'` and `v'` on `Icc 0 smax` (hence `IntervalIntegrable`)
  have hH'_int : IntervalIntegrable H' volume 0 smax := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hsmax.le]
    have hχ_c : ContinuousOn χ (Icc 0 smax) := hχ_cd.continuousOn.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdχ_c : ContinuousOn (deriv χ) (Icc 0 smax) := by
      have h := hχ_cd.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn (by norm_num)
      exact (h.congr fun s hs => (derivWithin_of_isOpen isOpen_Ioo hs).symm).mono
        fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcp1 : ContinuousOn (fun s : ℝ => ((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) (Icc 0 smax) :=
      ContinuousOn.cpow_const (by fun_prop) fun s _ => Or.inl (by simpa using hε0)
    have hcp3 : ContinuousOn (fun s : ℝ => ((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ))) (Icc 0 smax) :=
      ContinuousOn.cpow_const (by fun_prop) fun s _ => Or.inl (by simpa using hε0)
    have hA_c : ContinuousOn A (Icc 0 smax) :=
      ((Complex.continuous_ofReal.comp_continuousOn hχ_c).mul hcp1).mul (by fun_prop)
    have hA'_c : ContinuousOn A' (Icc 0 smax) :=
      (((Complex.continuous_ofReal.comp_continuousOn hdχ_c).mul hcp1).mul (by fun_prop)).add
        (((Complex.continuous_ofReal.comp_continuousOn hχ_c).mul (continuousOn_const.mul hcp3)).mul (by fun_prop))
        |>.add (((Complex.continuous_ofReal.comp_continuousOn hχ_c).mul hcp1).mul (by fun_prop))
    have hsq_maps : MapsTo (fun s : ℝ => s ^ 2) (Icc 0 smax) (Ioo lo hi) := fun s hs =>
      hsub ⟨sq_nonneg s, (pow_le_pow_left₀ hs.1 hs.2 2).trans hsmax2_le⟩
    have hQev_c : ContinuousOn (fun s : ℝ => Q_ev (s ^ 2)) (Icc 0 smax) :=
      hQev_cd.continuousOn.comp (continuous_id.pow 2).continuousOn hsq_maps
    have hdQev_c : ContinuousOn (fun s : ℝ => deriv Q_ev (s ^ 2)) (Icc 0 smax) := by
      have h := (hQev_cd.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn (by norm_num)).congr
        fun x hx => (derivWithin_of_isOpen isOpen_Ioo hx).symm
      exact h.comp (continuous_id.pow 2).continuousOn hsq_maps
    have hQod_c : ContinuousOn (fun s : ℝ => Q_od (s ^ 2)) (Icc 0 smax) :=
      hQod_cd.continuousOn.comp (continuous_id.pow 2).continuousOn hsq_maps
    have hdQod_c : ContinuousOn (fun s : ℝ => deriv Q_od (s ^ 2)) (Icc 0 smax) := by
      have h := (hQod_cd.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn (by norm_num)).congr
        fun x hx => (derivWithin_of_isOpen isOpen_Ioo hx).symm
      exact h.comp (continuous_id.pow 2).continuousOn hsq_maps
    have hB_c : ContinuousOn B (Icc 0 smax) :=
      (Complex.continuous_ofReal.comp_continuousOn ((continuous_id.pow 2).continuousOn.mul hQev_c)).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuous_id.continuousOn.mul hQod_c)))
    have hB'_c : ContinuousOn B' (Icc 0 smax) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (((continuousOn_const.mul continuous_id.continuousOn).mul hQev_c).add
          ((continuousOn_const.mul (continuous_id.pow 3).continuousOn).mul hdQev_c))).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (hQod_c.add ((continuousOn_const.mul (continuous_id.pow 2).continuousOn).mul hdQod_c))))
    exact (hA'_c.mul hB_c).add (hA_c.mul hB'_c)
  have hv'_int : IntervalIntegrable v' volume 0 smax :=
    (by fun_prop : Continuous v').intervalIntegrable 0 smax
  -- Apply IBP: boundary terms vanish at `0` (`B 0 = 0`) and `smax` (`A smax = 0`)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hH_d hv_d hH'_int hv'_int
  have hH0 : H 0 = 0 := by dsimp only [H, B]; simp
  have hHsmax : H smax = 0 := by dsimp only [H, A]; rw [hχ_end]; simp
  rw [hH0, hHsmax, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  rw [hibp, norm_neg, intervalIntegral.integral_of_le hsmax.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  -- Pointwise bound on `‖H' s * v s‖` for `s ∈ Ioo 0 smax`
  let dom : ℝ → ℝ := fun s =>
    c⁻¹ * (((B_χ + 9 / 2) * M2) * s ^ (1 / 2 : ℝ) +
      (2 * M3) * s ^ (5 / 2 : ℝ) +
      ((B_χ + 7 / 2) * N1) * s ^ (-(1 / 2 : ℝ)) +
      (2 * N2) * s ^ (3 / 2 : ℝ))
  have hpt : ∀ s ∈ Ioo (0 : ℝ) smax, ‖H' s * v s‖ ≤ dom s := fun s hs => by
    have hs0 : 0 < s := hs.1
    have hs_le1 : s ≤ 1 := hs.2.le.trans hsmax1
    have hs2 : s ^ 2 ∈ Icc (0 : ℝ) R := ⟨sq_nonneg s, (pow_le_pow_left₀ hs0.le hs.2.le 2).trans hsmax2_le⟩
    have hv_norm : ‖v s‖ = c⁻¹ := by
      dsimp only [v]
      rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
        show Complex.I * ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ) = ((c * (ã * s - s ^ 3 / 3) : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, one_div]
    -- Norms of `(ε₀ + i s)^{-1/2}`, `(ε₀ + i s)^{-3/2}`, and `e^{-c ε₀ s²}`
    have hnorm_ge : s ≤ ‖(ε₀ : ℂ) + (s : ℂ) * Complex.I‖ := by
      have h := Complex.abs_im_le_norm ((ε₀ : ℂ) + (s : ℂ) * Complex.I)
      simpa [abs_of_pos hs0] using h
    have hcp1_bd : ‖((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ ≤ s ^ (-(1 / 2 : ℝ)) := by
      have hne : (ε₀ : ℂ) + (s : ℂ) * Complex.I ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      rw [Complex.norm_cpow_of_ne_zero hne]
      simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.neg_im,
        Complex.div_ofNat_im, Complex.one_im, zero_div, neg_zero, mul_zero, Real.exp_zero, div_one]
      exact Real.rpow_le_rpow_of_nonpos hs0 hnorm_ge (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hcp3_bd : ‖((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ))‖ ≤ s ^ (-(3 / 2 : ℝ)) := by
      have hne : (ε₀ : ℂ) + (s : ℂ) * Complex.I ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      rw [Complex.norm_cpow_of_ne_zero hne]
      simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.re_ofNat,
        Complex.neg_im, Complex.div_ofNat_im, Complex.im_ofNat, zero_div, neg_zero, mul_zero,
        Real.exp_zero, div_one]
      exact Real.rpow_le_rpow_of_nonpos hs0 hnorm_ge (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    have hexp_bd : ‖Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ))‖ ≤ 1 := by
      rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.exp_le_one_iff]
      have : 0 ≤ c * ε₀ * s ^ 2 := by positivity
      linarith
    have hA_bd : ‖A s‖ ≤ s ^ (-(1 / 2 : ℝ)) := by
      dsimp only [A]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |χ s| * ‖((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ *
              ‖Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ))‖
          ≤ 1 * s ^ (-(1 / 2 : ℝ)) * 1 := by
            gcongr; exact hχ_bd s ⟨hs0.le, hs.2.le⟩
        _ = s ^ (-(1 / 2 : ℝ)) := by ring
    have hA'_bd : ‖A' s‖ ≤ (B_χ + 5 / 2) * s ^ (-(3 / 2 : ℝ)) := by
      dsimp only [A']
      have ht1 : ‖((deriv χ s : ℝ) : ℂ) * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
            Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ))‖ ≤ B_χ * s ^ (-(3 / 2 : ℝ)) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hsp : s⁻¹ * s ^ (-(1 / 2 : ℝ)) = s ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hs0]; norm_num
        calc |deriv χ s| * ‖((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ *
                ‖Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ))‖
            ≤ (B_χ / s) * s ^ (-(1 / 2 : ℝ)) * 1 := by gcongr; exact hχ_d s hs
          _ = B_χ * (s⁻¹ * s ^ (-(1 / 2 : ℝ))) := by ring
          _ = B_χ * s ^ (-(3 / 2 : ℝ)) := by rw [hsp]
      have ht2 : ‖((χ s : ℝ) : ℂ) * ((-(1 / 2 : ℂ)) * Complex.I * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ)))) *
            Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ))‖ ≤ (1 / 2) * s ^ (-(3 / 2 : ℝ)) := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
          norm_neg, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        calc |χ s| * ((1 / 2) * ‖((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ))‖) *
                ‖Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ))‖
            ≤ 1 * ((1 / 2) * s ^ (-(3 / 2 : ℝ))) * 1 := by
              gcongr; exact hχ_bd s ⟨hs0.le, hs.2.le⟩
          _ = (1 / 2) * s ^ (-(3 / 2 : ℝ)) := by ring
      have ht3 : ‖((χ s : ℝ) : ℂ) * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
            (((-(2 * c * ε₀ * s : ℝ) : ℂ)) * Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)))‖ ≤
            2 * s ^ (-(3 / 2 : ℝ)) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * c * ε₀ * s)]
        have h2c : 2 * c * ε₀ * s ≤ 2 * s⁻¹ := by
          have hs_inv : s ≤ s⁻¹ := by
            rw [le_inv_comm₀ hs0 hs0]
            have : s ^ 2 ≤ 1 := by nlinarith
            nlinarith [mul_inv_cancel₀ hs0.ne']
          calc 2 * c * ε₀ * s = 2 * (c * ε₀) * s := by ring
            _ ≤ 2 * 1 * s := by gcongr
            _ = 2 * s := by ring
            _ ≤ 2 * s⁻¹ := by gcongr
        have hsp : s ^ (-(1 / 2 : ℝ)) * s⁻¹ = s ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hs0]; norm_num
        calc |χ s| * ‖((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ *
                (2 * c * ε₀ * s * ‖Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ))‖)
            ≤ 1 * s ^ (-(1 / 2 : ℝ)) * ((2 * s⁻¹) * 1) := by
              gcongr; exact hχ_bd s ⟨hs0.le, hs.2.le⟩
          _ = 2 * (s ^ (-(1 / 2 : ℝ)) * s⁻¹) := by ring
          _ = 2 * s ^ (-(3 / 2 : ℝ)) := by rw [hsp]
      have htri1 := norm_add_le
        (((deriv χ s : ℝ) : ℂ) * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
            Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)) +
          ((χ s : ℝ) : ℂ) * ((-(1 / 2 : ℂ)) * Complex.I * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ)))) *
            Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)))
        (((χ s : ℝ) : ℂ) * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
          (((-(2 * c * ε₀ * s : ℝ) : ℂ)) * Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ))))
      have htri2 := norm_add_le
        (((deriv χ s : ℝ) : ℂ) * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) *
            Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)))
        (((χ s : ℝ) : ℂ) * ((-(1 / 2 : ℂ)) * Complex.I * (((ε₀ : ℂ) + (s : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ)))) *
            Complex.exp (((-(c * ε₀ * s ^ 2) : ℝ) : ℂ)))
      linarith only [htri1, htri2, ht1, ht2, ht3]
    have hB_bd : ‖B s‖ ≤ M2 * s ^ 2 + N1 * s := by
      dsimp only [B]
      calc ‖_ + _‖ ≤ ‖((s ^ 2 * Q_ev (s ^ 2) : ℝ) : ℂ)‖ + ‖Complex.I * ((s * Q_od (s ^ 2) : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = s ^ 2 * |Q_ev (s ^ 2)| + s * |Q_od (s ^ 2)| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s), abs_of_pos hs0]
        _ ≤ s ^ 2 * M2 + s * N1 := by gcongr; exact hQev_b0 _ hs2; exact hQod_b0 _ hs2
        _ = M2 * s ^ 2 + N1 * s := by ring
    have hB'_bd : ‖B' s‖ ≤ 2 * M2 * s + 2 * M3 * s ^ 3 + N1 + 2 * N2 * s ^ 2 := by
      dsimp only [B']
      have hre : ‖((2 * s * Q_ev (s ^ 2) + 2 * s ^ 3 * deriv Q_ev (s ^ 2) : ℝ) : ℂ)‖ ≤
          2 * M2 * s + 2 * M3 * s ^ 3 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have h1 : |2 * s * Q_ev (s ^ 2)| = 2 * s * |Q_ev (s ^ 2)| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * s)]
        have h2 : |2 * s ^ 3 * deriv Q_ev (s ^ 2)| = 2 * s ^ 3 * |deriv Q_ev (s ^ 2)| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * s ^ 3)]
        calc |2 * s * Q_ev (s ^ 2) + 2 * s ^ 3 * deriv Q_ev (s ^ 2)|
            ≤ |2 * s * Q_ev (s ^ 2)| + |2 * s ^ 3 * deriv Q_ev (s ^ 2)| := abs_add_le _ _
          _ = 2 * s * |Q_ev (s ^ 2)| + 2 * s ^ 3 * |deriv Q_ev (s ^ 2)| := by rw [h1, h2]
          _ ≤ 2 * s * M2 + 2 * s ^ 3 * M3 := by gcongr; exact hQev_b0 _ hs2; exact hQev_b1 _ hs2
          _ = 2 * M2 * s + 2 * M3 * s ^ 3 := by ring
      have him : ‖Complex.I * ((Q_od (s ^ 2) + 2 * s ^ 2 * deriv Q_od (s ^ 2) : ℝ) : ℂ)‖ ≤
          N1 + 2 * N2 * s ^ 2 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |Q_od (s ^ 2) + 2 * s ^ 2 * deriv Q_od (s ^ 2)|
            ≤ |Q_od (s ^ 2)| + |2 * s ^ 2 * deriv Q_od (s ^ 2)| := abs_add_le _ _
          _ = |Q_od (s ^ 2)| + 2 * s ^ 2 * |deriv Q_od (s ^ 2)| := by
              rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * s ^ 2)]
          _ ≤ N1 + 2 * s ^ 2 * N2 := by gcongr; exact hQod_b0 _ hs2; exact hQod_b1 _ hs2
          _ = N1 + 2 * N2 * s ^ 2 := by ring
      exact (norm_add_le _ _).trans (by linarith only [hre, him])
    -- Power algebraic identities
    have hp1 : s ^ (-(3 / 2 : ℝ)) * s ^ 2 = s ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs0]; norm_num
    have hp2 : s ^ (-(3 / 2 : ℝ)) * s = s ^ (-(1 / 2 : ℝ)) := by
      calc s ^ (-(3 / 2 : ℝ)) * s = s ^ (-(3 / 2 : ℝ)) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ (-(3 / 2 : ℝ) + 1) := (Real.rpow_add hs0 _ _).symm
        _ = s ^ (-(1 / 2 : ℝ)) := by norm_num
    have hp3 : s ^ (-(1 / 2 : ℝ)) * s = s ^ (1 / 2 : ℝ) := by
      calc s ^ (-(1 / 2 : ℝ)) * s = s ^ (-(1 / 2 : ℝ)) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hs0 _ _).symm
        _ = s ^ (1 / 2 : ℝ) := by norm_num
    have hp4 : s ^ (-(1 / 2 : ℝ)) * s ^ 3 = s ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast s 3, ← Real.rpow_add hs0]; norm_num
    have hp5 : s ^ (-(1 / 2 : ℝ)) * s ^ 2 = s ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs0]; norm_num
    rw [norm_mul, hv_norm]
    have hH'_bd : ‖H' s‖ ≤
        ((B_χ + 9 / 2) * M2) * s ^ (1 / 2 : ℝ) + (2 * M3) * s ^ (5 / 2 : ℝ) +
          ((B_χ + 7 / 2) * N1) * s ^ (-(1 / 2 : ℝ)) + (2 * N2) * s ^ (3 / 2 : ℝ) := by
      dsimp only [H']
      calc ‖A' s * B s + A s * B' s‖ ≤ ‖A' s‖ * ‖B s‖ + ‖A s‖ * ‖B' s‖ := by
              simpa [norm_mul] using norm_add_le (A' s * B s) (A s * B' s)
        _ ≤ ((B_χ + 5 / 2) * s ^ (-(3 / 2 : ℝ))) * (M2 * s ^ 2 + N1 * s) +
            s ^ (-(1 / 2 : ℝ)) * (2 * M2 * s + 2 * M3 * s ^ 3 + N1 + 2 * N2 * s ^ 2) := by gcongr
        _ = ((B_χ + 5 / 2) * M2) * (s ^ (-(3 / 2 : ℝ)) * s ^ 2) +
            ((B_χ + 5 / 2) * N1) * (s ^ (-(3 / 2 : ℝ)) * s) +
            (2 * M2) * (s ^ (-(1 / 2 : ℝ)) * s) +
            (2 * M3) * (s ^ (-(1 / 2 : ℝ)) * s ^ 3) +
            N1 * s ^ (-(1 / 2 : ℝ)) +
            (2 * N2) * (s ^ (-(1 / 2 : ℝ)) * s ^ 2) := by ring
        _ = _ := by rw [hp1, hp2, hp3, hp4, hp5]; ring
    dsimp only [dom]
    calc ‖H' s‖ * c⁻¹ = c⁻¹ * ‖H' s‖ := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hH'_bd (inv_nonneg.mpr hc.le)
  -- Integrate `dom` explicitly on `Ioo 0 smax`
  have hint_rpow : ∀ q : ℝ, -1 < q → IntegrableOn (fun s : ℝ => s ^ q) (Ioo 0 smax) := fun q hq =>
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := smax) hq).1).mono_set Ioo_subset_Ioc_self
  have hint_dom : IntegrableOn dom (Ioo 0 smax) := by
    dsimp only [dom]
    exact (((((hint_rpow (1 / 2) (by norm_num)).const_mul _).add
      ((hint_rpow (5 / 2) (by norm_num)).const_mul _)).add
      ((hint_rpow (-(1 / 2)) (by norm_num)).const_mul _)).add
      ((hint_rpow (3 / 2) (by norm_num)).const_mul _)).const_mul _
  have hnorm_le := norm_integral_le_of_norm_le hint_dom
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hpt))
  have hint_eval : ∀ q : ℝ, -1 < q →
      ∫ s in Ioo (0 : ℝ) smax, s ^ q = smax ^ (q + 1) / (q + 1) := fun q hq => by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsmax.le,
      integral_rpow (Or.inl hq)]
    have hq1 : 0 < q + 1 := by linarith
    rw [Real.zero_rpow hq1.ne', sub_zero]
  have hdom_val : ∫ s in Ioo (0 : ℝ) smax, dom s =
      c⁻¹ * (((B_χ + 9 / 2) * M2) * (smax ^ (3 / 2 : ℝ) / (3 / 2)) +
        (2 * M3) * (smax ^ (7 / 2 : ℝ) / (7 / 2)) +
        ((B_χ + 7 / 2) * N1) * (smax ^ (1 / 2 : ℝ) / (1 / 2)) +
        (2 * N2) * (smax ^ (5 / 2 : ℝ) / (5 / 2))) := by
    dsimp only [dom]
    rw [integral_const_mul]
    have h1 := (hint_rpow (1 / 2) (by norm_num)).const_mul ((B_χ + 9 / 2) * M2)
    have h2 := (hint_rpow (5 / 2) (by norm_num)).const_mul (2 * M3)
    have h3 := (hint_rpow (-(1 / 2)) (by norm_num)).const_mul ((B_χ + 7 / 2) * N1)
    have h4 := (hint_rpow (3 / 2) (by norm_num)).const_mul (2 * N2)
    have hs1 := MeasureTheory.integral_add (f := fun s => ((B_χ + 9 / 2) * M2) * s ^ (1 / 2 : ℝ) +
      (2 * M3) * s ^ (5 / 2 : ℝ) + ((B_χ + 7 / 2) * N1) * s ^ (-(1 / 2 : ℝ)))
      (g := fun s => (2 * N2) * s ^ (3 / 2 : ℝ)) ((h1.add h2).add h3) h4
    have hs2 := MeasureTheory.integral_add (f := fun s => ((B_χ + 9 / 2) * M2) * s ^ (1 / 2 : ℝ) +
      (2 * M3) * s ^ (5 / 2 : ℝ))
      (g := fun s => ((B_χ + 7 / 2) * N1) * s ^ (-(1 / 2 : ℝ))) (h1.add h2) h3
    have hs3 := MeasureTheory.integral_add (f := fun s => ((B_χ + 9 / 2) * M2) * s ^ (1 / 2 : ℝ))
      (g := fun s => (2 * M3) * s ^ (5 / 2 : ℝ)) h1 h2
    rw [hs1, hs2, hs3, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hint_eval (1 / 2) (by norm_num), hint_eval (5 / 2) (by norm_num),
      hint_eval (-(1 / 2)) (by norm_num), hint_eval (3 / 2) (by norm_num)]
    norm_num
  refine hnorm_le.trans ?_
  rw [hdom_val]
  have hs12 : 0 ≤ smax ^ (1 / 2 : ℝ) := Real.rpow_nonneg hsmax.le _
  have hs32 : 0 ≤ smax ^ (3 / 2 : ℝ) := Real.rpow_nonneg hsmax.le _
  have hs52 : 0 ≤ smax ^ (5 / 2 : ℝ) := Real.rpow_nonneg hsmax.le _
  have hs72 : 0 ≤ smax ^ (7 / 2 : ℝ) := Real.rpow_nonneg hsmax.le _
  have hcomb :
      ((B_χ + 9 / 2) * M2) * (smax ^ (3 / 2 : ℝ) / (3 / 2)) +
        (2 * M3) * (smax ^ (7 / 2 : ℝ) / (7 / 2)) +
        ((B_χ + 7 / 2) * N1) * (smax ^ (1 / 2 : ℝ) / (1 / 2)) +
        (2 * N2) * (smax ^ (5 / 2 : ℝ) / (5 / 2)) ≤
      (2 * (B_χ + 4)) *
        (M2 * smax ^ (3 / 2 : ℝ) + M3 * smax ^ (7 / 2 : ℝ) +
          N1 * smax ^ (1 / 2 : ℝ) + N2 * smax ^ (5 / 2 : ℝ)) := by
    have h1 : (B_χ + 9 / 2) / (3 / 2) ≤ 2 * (B_χ + 4) := by linarith
    have h2 : (2 : ℝ) / (7 / 2) ≤ 2 * (B_χ + 4) := by linarith
    have h3 : (B_χ + 7 / 2) / (1 / 2) ≤ 2 * (B_χ + 4) := by linarith
    have h4 : (2 : ℝ) / (5 / 2) ≤ 2 * (B_χ + 4) := by linarith
    nlinarith [mul_nonneg hM2 hs32, mul_nonneg hM3 hs72, mul_nonneg hN1 hs12, mul_nonneg hN2 hs52]
  calc c⁻¹ * _ ≤ c⁻¹ * ((2 * (B_χ + 4)) * _) := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hc.le)
    _ = (2 * (B_χ + 4)) * c⁻¹ * _ := by ring

/-! ### 3. Two-scale `C^3` jet closure class `MidCompJet` -/

/-- Two-scale `C^3` jet class: `C^3` on an open set `U ⊆ ℝ`, with bounds on `K ⊆ U`:
`|f| ≤ C`, `|f'| ≤ C`, `|f''| ≤ C / τ₁`, `|f'''| ≤ C / τ₁³`. -/
structure MidCompJet (C τ₁ : ℝ) (U K : Set ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 3 f U
  b0 : ∀ w ∈ K, |f w| ≤ C
  b1 : ∀ w ∈ K, |deriv f w| ≤ C
  b2 : ∀ w ∈ K, |iteratedDeriv 2 f w| ≤ C / τ₁
  b3 : ∀ w ∈ K, |iteratedDeriv 3 f w| ≤ C / τ₁ ^ 3

namespace MidCompJet

lemma mono_C {C₁ C₂ τ₁ : ℝ} {U K : Set ℝ} {f : ℝ → ℝ} (hτ : 0 < τ₁) (hC : C₁ ≤ C₂)
    (hf : MidCompJet C₁ τ₁ U K f) : MidCompJet C₂ τ₁ U K f :=
  ⟨hf.smooth,
    fun w hw => (hf.b0 w hw).trans hC,
    fun w hw => (hf.b1 w hw).trans hC,
    fun w hw => (hf.b2 w hw).trans (div_le_div_of_nonneg_right hC hτ.le),
    fun w hw => (hf.b3 w hw).trans (div_le_div_of_nonneg_right hC (by positivity))⟩

lemma mono_set {C τ₁ : ℝ} {U U' K K' : Set ℝ} {f : ℝ → ℝ}
    (hU : U' ⊆ U) (hK : K' ⊆ K) (hf : MidCompJet C τ₁ U K f) :
    MidCompJet C τ₁ U' K' f :=
  ⟨hf.smooth.mono hU,
    fun w hw => hf.b0 w (hK hw),
    fun w hw => hf.b1 w (hK hw),
    fun w hw => hf.b2 w (hK hw),
    fun w hw => hf.b3 w (hK hw)⟩

lemma congr {C τ₁ : ℝ} {U K : Set ℝ} {f g : ℝ → ℝ} (hU : IsOpen U) (hKU : K ⊆ U) (hfg : EqOn f g U)
    (hf : MidCompJet C τ₁ U K f) : MidCompJet C τ₁ U K g := by
  have hev : ∀ w ∈ U, f =ᶠ[𝓝 w] g := fun w hw => by
    filter_upwards [hU.mem_nhds hw] with x hx using hfg hx
  refine ⟨hf.smooth.congr (fun w hw => (hfg hw).symm),
    fun w hw => by rw [← hfg (hKU hw)]; exact hf.b0 w hw,
    fun w hw => by rw [← (hev w (hKU hw)).deriv_eq]; exact hf.b1 w hw,
    fun w hw => by rw [← (hev w (hKU hw)).iteratedDeriv_eq 2]; exact hf.b2 w hw,
    fun w hw => by rw [← (hev w (hKU hw)).iteratedDeriv_eq 3]; exact hf.b3 w hw⟩

lemma of_C3_unif {C τ₁ : ℝ} {U K : Set ℝ} {f : ℝ → ℝ} (hτ0 : 0 < τ₁) (hτ1 : τ₁ ≤ 1) (hC : 0 ≤ C)
    (hs : ContDiffOn ℝ 3 f U)
    (hb : ∀ k : ℕ, k ≤ 3 → ∀ w ∈ K, |iteratedDeriv k f w| ≤ C) :
    MidCompJet C τ₁ U K f := by
  have h1 : C ≤ C / τ₁ := by rw [le_div_iff₀ hτ0]; nlinarith
  have h3 : C ≤ C / τ₁ ^ 3 := by
    have hτ3 : τ₁ ^ 3 ≤ 1 := by nlinarith [sq_nonneg τ₁]
    rw [le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨hs,
    fun w hw => by simpa using hb 0 (by norm_num) w hw,
    fun w hw => by simpa [iteratedDeriv_one] using hb 1 (by norm_num) w hw,
    fun w hw => (hb 2 (by norm_num) w hw).trans h1,
    fun w hw => (hb 3 (by norm_num) w hw).trans h3⟩

lemma const {a τ₁ : ℝ} {U K : Set ℝ} (hτ0 : 0 < τ₁) :
    MidCompJet |a| τ₁ U K (fun _ => a) := by
  refine ⟨contDiffOn_const, fun _ _ => le_rfl,
    fun w _ => by simp [deriv_const],
    fun w _ => by
      have : iteratedDeriv 2 (fun _ : ℝ => a) w = 0 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ',
          show deriv (fun _ : ℝ => a) = 0 from by ext; exact deriv_const _ _, iteratedDeriv_const_zero]
      rw [this, abs_zero]; positivity,
    fun w _ => by
      have : iteratedDeriv 3 (fun _ : ℝ => a) w = 0 := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ',
          show deriv (fun _ : ℝ => a) = 0 from by ext; exact deriv_const _ _, iteratedDeriv_const_zero]
      rw [this, abs_zero]; positivity⟩

lemma id_of_sub {τ₁ : ℝ} {U K : Set ℝ} (hτ0 : 0 < τ₁) (hτ1 : τ₁ ≤ 1)
    (hK : ∀ w ∈ K, |w| ≤ 1) : MidCompJet 1 τ₁ U K (fun w => w) := by
  refine of_C3_unif hτ0 hτ1 zero_le_one contDiffOn_id fun k hk w hw => ?_
  have hd1 : deriv (fun x : ℝ => x) = fun _ => (1 : ℝ) := by ext x; exact (hasDerivAt_id' x).deriv
  have hd2 : iteratedDeriv 2 (fun x : ℝ => x) = fun _ => (0 : ℝ) := by
    ext x; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]; exact deriv_const x 1
  interval_cases k
  · simpa using hK w hw
  · rw [iteratedDeriv_one, hd1]; norm_num
  · rw [hd2]; norm_num
  · rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2, deriv_const]; norm_num

lemma add {C₁ C₂ τ₁ : ℝ} {U K : Set ℝ} {f g : ℝ → ℝ} (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : MidCompJet C₁ τ₁ U K f) (hg : MidCompJet C₂ τ₁ U K g) :
    MidCompJet (C₁ + C₂) τ₁ U K (fun w => f w + g w) := by
  refine ⟨hf.smooth.add hg.smooth,
    fun w hw => (abs_add_le _ _).trans (add_le_add (hf.b0 w hw) (hg.b0 w hw)),
    fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have hfd := (hf.smooth.contDiffAt (hU.mem_nhds (hKU hw))).differentiableAt (by norm_num)
    have hgd := (hg.smooth.contDiffAt (hU.mem_nhds (hKU hw))).differentiableAt (by norm_num)
    change |deriv (f + g) w| ≤ _
    rw [deriv_add hfd hgd]
    exact (abs_add_le _ _).trans (add_le_add (hf.b1 w hw) (hg.b1 w hw))
  · have hfa : ContDiffAt ℝ 2 f w := (hf.smooth.contDiffAt (hU.mem_nhds (hKU hw))).of_le (by norm_num)
    have hga : ContDiffAt ℝ 2 g w := (hg.smooth.contDiffAt (hU.mem_nhds (hKU hw))).of_le (by norm_num)
    change |iteratedDeriv 2 (f + g) w| ≤ _
    rw [iteratedDeriv_add hfa hga, add_div]
    exact (abs_add_le _ _).trans (add_le_add (hf.b2 w hw) (hg.b2 w hw))
  · have hfa : ContDiffAt ℝ 3 f w := hf.smooth.contDiffAt (hU.mem_nhds (hKU hw))
    have hga : ContDiffAt ℝ 3 g w := hg.smooth.contDiffAt (hU.mem_nhds (hKU hw))
    change |iteratedDeriv 3 (f + g) w| ≤ _
    rw [iteratedDeriv_add hfa hga, add_div]
    exact (abs_add_le _ _).trans (add_le_add (hf.b3 w hw) (hg.b3 w hw))

lemma smul {a C τ₁ : ℝ} {U K : Set ℝ} {f : ℝ → ℝ}
    (hf : MidCompJet C τ₁ U K f) :
    MidCompJet (|a| * C) τ₁ U K (fun w => a * f w) := by
  refine ⟨contDiffOn_const.mul hf.smooth,
    fun w hw => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf.b0 w hw) (abs_nonneg _),
    fun w hw => by
      rw [deriv_const_mul_field, abs_mul]
      exact mul_le_mul_of_nonneg_left (hf.b1 w hw) (abs_nonneg _),
    fun w hw => by
      rw [iteratedDeriv_const_mul_field, abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hf.b2 w hw) (abs_nonneg _),
    fun w hw => by
      rw [iteratedDeriv_const_mul_field, abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hf.b3 w hw) (abs_nonneg _)⟩

lemma sub {C₁ C₂ τ₁ : ℝ} {U K : Set ℝ} {f g : ℝ → ℝ} (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : MidCompJet C₁ τ₁ U K f) (hg : MidCompJet C₂ τ₁ U K g) :
    MidCompJet (C₁ + C₂) τ₁ U K (fun w => f w - g w) := by
  have hg' := hg.smul (a := -1)
  have heq : (fun w => f w + (-1) * g w) = (fun w => f w - g w) := by ext w; ring
  rw [← heq]
  simpa using hf.add hU hKU hg'

lemma mul {C₁ C₂ τ₁ : ℝ} {U K : Set ℝ} {f g : ℝ → ℝ} (hU : IsOpen U) (hKU : K ⊆ U)
    (hτ0 : 0 < τ₁) (hτ1 : τ₁ ≤ 1) (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂)
    (hf : MidCompJet C₁ τ₁ U K f) (hg : MidCompJet C₂ τ₁ U K g) :
    MidCompJet (8 * C₁ * C₂) τ₁ U K (fun w => f w * g w) := by
  have h1_le_inv : (1 : ℝ) ≤ 1 / τ₁ := by rw [le_div_iff₀ hτ0]; linarith
  have hinv_le_inv3 : 1 / τ₁ ≤ 1 / τ₁ ^ 3 := by
    have : τ₁ ^ 3 ≤ τ₁ := by nlinarith [sq_nonneg τ₁]
    exact one_div_le_one_div_of_le (by positivity) this
  refine ⟨hf.smooth.mul hg.smooth,
    fun w hw => by
      rw [abs_mul]
      calc |f w| * |g w| ≤ C₁ * C₂ := mul_le_mul (hf.b0 w hw) (hg.b0 w hw) (abs_nonneg _) hC1
        _ ≤ 8 * C₁ * C₂ := by nlinarith [mul_nonneg hC1 hC2],
    fun w hw => by
      have hfd := (hf.smooth.contDiffAt (hU.mem_nhds (hKU hw))).differentiableAt (by norm_num)
      have hgd := (hg.smooth.contDiffAt (hU.mem_nhds (hKU hw))).differentiableAt (by norm_num)
      change |deriv (f * g) w| ≤ _
      rw [deriv_mul hfd hgd]
      calc |deriv f w * g w + f w * deriv g w|
          ≤ |deriv f w| * |g w| + |f w| * |deriv g w| := by
            simpa [abs_mul] using abs_add_le (deriv f w * g w) (f w * deriv g w)
        _ ≤ C₁ * C₂ + C₁ * C₂ := add_le_add
            (mul_le_mul (hf.b1 w hw) (hg.b0 w hw) (abs_nonneg _) hC1)
            (mul_le_mul (hf.b0 w hw) (hg.b1 w hw) (abs_nonneg _) hC1)
        _ ≤ 8 * C₁ * C₂ := by nlinarith [mul_nonneg hC1 hC2],
    fun w hw => by
      have hfa : ContDiffAt ℝ 2 f w := (hf.smooth.contDiffAt (hU.mem_nhds (hKU hw))).of_le (by norm_num)
      have hga : ContDiffAt ℝ 2 g w := (hg.smooth.contDiffAt (hU.mem_nhds (hKU hw))).of_le (by norm_num)
      change |iteratedDeriv 2 (f * g) w| ≤ _
      rw [iteratedDeriv_mul hfa hga]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, one_mul,
        iteratedDeriv_zero, iteratedDeriv_one, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl]
      have h0 : |f w * iteratedDeriv 2 g w| ≤ C₁ * (C₂ / τ₁) := by
        rw [abs_mul]; exact mul_le_mul (hf.b0 w hw) (hg.b2 w hw) (abs_nonneg _) hC1
      have h1 : |2 * deriv f w * deriv g w| ≤ 2 * (C₁ * C₂) := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.b1 w hw) (hg.b1 w hw) (abs_nonneg _) hC1) (by norm_num)
      have h2 : |iteratedDeriv 2 f w * g w| ≤ (C₁ / τ₁) * C₂ := by
        rw [abs_mul]; exact mul_le_mul (hf.b2 w hw) (hg.b0 w hw) (abs_nonneg _) (by positivity)
      have hC12 : C₁ * C₂ ≤ C₁ * C₂ / τ₁ := by
        calc C₁ * C₂ = C₁ * C₂ * 1 := (mul_one _).symm
          _ ≤ C₁ * C₂ * (1 / τ₁) := mul_le_mul_of_nonneg_left h1_le_inv (mul_nonneg hC1 hC2)
          _ = C₁ * C₂ / τ₁ := by ring
      have htri : |f w * iteratedDeriv 2 g w + 2 * deriv f w * deriv g w + iteratedDeriv 2 f w * g w| ≤
          |f w * iteratedDeriv 2 g w| + |2 * deriv f w * deriv g w| + |iteratedDeriv 2 f w * g w| := by
        have t1 := abs_add_le (f w * iteratedDeriv 2 g w + 2 * deriv f w * deriv g w) (iteratedDeriv 2 f w * g w)
        have t2 := abs_add_le (f w * iteratedDeriv 2 g w) (2 * deriv f w * deriv g w)
        linarith only [t1, t2]
      have e1 : C₁ * (C₂ / τ₁) = C₁ * C₂ / τ₁ := by ring
      have e2 : (C₁ / τ₁) * C₂ = C₁ * C₂ / τ₁ := by ring
      have e3 : 8 * C₁ * C₂ / τ₁ = 8 * (C₁ * C₂ / τ₁) := by ring
      have hnn : 0 ≤ C₁ * C₂ / τ₁ := by positivity
      linarith only [htri, h0, h1, h2, hC12, e1, e2, e3, hnn],
    fun w hw => by
      have hfa : ContDiffAt ℝ 3 f w := hf.smooth.contDiffAt (hU.mem_nhds (hKU hw))
      have hga : ContDiffAt ℝ 3 g w := hg.smooth.contDiffAt (hU.mem_nhds (hKU hw))
      change |iteratedDeriv 3 (f * g) w| ≤ _
      rw [iteratedDeriv_mul hfa hga]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, one_mul,
        iteratedDeriv_zero, iteratedDeriv_one, Nat.sub_zero, Nat.sub_self,
        show (3 : ℕ).choose 2 = 3 by decide, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl]
      have h0 : |f w * iteratedDeriv 3 g w| ≤ C₁ * (C₂ / τ₁ ^ 3) := by
        rw [abs_mul]; exact mul_le_mul (hf.b0 w hw) (hg.b3 w hw) (abs_nonneg _) hC1
      have h1 : |3 * deriv f w * iteratedDeriv 2 g w| ≤ 3 * (C₁ * (C₂ / τ₁)) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.b1 w hw) (hg.b2 w hw) (abs_nonneg _) hC1) (by norm_num)
      have h2 : |3 * iteratedDeriv 2 f w * deriv g w| ≤ 3 * ((C₁ / τ₁) * C₂) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.b2 w hw) (hg.b1 w hw) (abs_nonneg _) (by positivity)) (by norm_num)
      have h3 : |iteratedDeriv 3 f w * g w| ≤ (C₁ / τ₁ ^ 3) * C₂ := by
        rw [abs_mul]; exact mul_le_mul (hf.b3 w hw) (hg.b0 w hw) (abs_nonneg _) (by positivity)
      have hC12 : C₁ * C₂ / τ₁ ≤ C₁ * C₂ / τ₁ ^ 3 := by
        calc C₁ * C₂ / τ₁ = C₁ * C₂ * (1 / τ₁) := by ring
          _ ≤ C₁ * C₂ * (1 / τ₁ ^ 3) := mul_le_mul_of_nonneg_left hinv_le_inv3 (mul_nonneg hC1 hC2)
          _ = C₁ * C₂ / τ₁ ^ 3 := by ring
      have htri : |f w * iteratedDeriv 3 g w + 3 * deriv f w * iteratedDeriv 2 g w +
            3 * iteratedDeriv 2 f w * deriv g w + iteratedDeriv 3 f w * g w| ≤
          |f w * iteratedDeriv 3 g w| + |3 * deriv f w * iteratedDeriv 2 g w| +
            |3 * iteratedDeriv 2 f w * deriv g w| + |iteratedDeriv 3 f w * g w| := by
        have t1 := abs_add_le (f w * iteratedDeriv 3 g w + 3 * deriv f w * iteratedDeriv 2 g w +
          3 * iteratedDeriv 2 f w * deriv g w) (iteratedDeriv 3 f w * g w)
        have t2 := abs_add_le (f w * iteratedDeriv 3 g w + 3 * deriv f w * iteratedDeriv 2 g w)
          (3 * iteratedDeriv 2 f w * deriv g w)
        have t3 := abs_add_le (f w * iteratedDeriv 3 g w) (3 * deriv f w * iteratedDeriv 2 g w)
        linarith only [t1, t2, t3]
      have hcomb : C₁ * (C₂ / τ₁ ^ 3) + 3 * (C₁ * (C₂ / τ₁)) + 3 * ((C₁ / τ₁) * C₂) + (C₁ / τ₁ ^ 3) * C₂ ≤
          8 * C₁ * C₂ / τ₁ ^ 3 := by
        have e1 : C₁ * (C₂ / τ₁ ^ 3) = C₁ * C₂ / τ₁ ^ 3 := by ring
        have e2 : (C₁ / τ₁ ^ 3) * C₂ = C₁ * C₂ / τ₁ ^ 3 := by ring
        have e3 : C₁ * (C₂ / τ₁) = C₁ * C₂ / τ₁ := by ring
        have e4 : (C₁ / τ₁) * C₂ = C₁ * C₂ / τ₁ := by ring
        have e5 : 8 * C₁ * C₂ / τ₁ ^ 3 = 8 * (C₁ * C₂ / τ₁ ^ 3) := by ring
        rw [e1, e2, e3, e4, e5]; linarith only [hC12]
      linarith only [htri, h0, h1, h2, h3, hcomb]⟩

/-- Full Faà di Bruno self-composition of `MidCompJet` classes:
if `f ∈ MidCompJet C_f τ₁ U K`, `G ∈ MidCompJet C_G τ₁ V L`, `f '' U ⊆ V`, and `f '' K ⊆ L`, then
`G ∘ f ∈ MidCompJet (5 * C_G * (max C_f 1) ^ 3) τ₁ U K`. -/
lemma comp {C_G C_f τ₁ : ℝ} {U K V L : Set ℝ} {G f : ℝ → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hKU : K ⊆ U)
    (hτ0 : 0 < τ₁) (hτ1 : τ₁ ≤ 1) (hCG : 0 ≤ C_G)
    (hG : MidCompJet C_G τ₁ V L G) (hf : MidCompJet C_f τ₁ U K f)
    (hmapsU : MapsTo f U V) (hmapsK : MapsTo f K L) :
    MidCompJet (5 * C_G * (max C_f 1) ^ 3) τ₁ U K (fun w => G (f w)) := by
  set Cf1 := max C_f 1
  have hCf1_ge1 : 1 ≤ Cf1 := le_max_right _ _
  have hCf_le : C_f ≤ Cf1 := le_max_left _ _
  have hCf1_2 : Cf1 ≤ Cf1 ^ 2 := by nlinarith
  have hCf1_3 : Cf1 ^ 2 ≤ Cf1 ^ 3 := by nlinarith
  have h1_inv : (1 : ℝ) ≤ 1 / τ₁ := by rw [le_div_iff₀ hτ0]; linarith
  have hinv_inv2 : 1 / τ₁ ≤ 1 / τ₁ ^ 2 := by
    have : τ₁ ^ 2 ≤ τ₁ := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) this
  have hinv2_inv3 : 1 / τ₁ ^ 2 ≤ 1 / τ₁ ^ 3 := by
    have : τ₁ ^ 3 ≤ τ₁ ^ 2 := by nlinarith [sq_nonneg τ₁]
    exact one_div_le_one_div_of_le (by positivity) this
  have hcd : ContDiffOn ℝ 3 (fun w => G (f w)) U := hG.smooth.comp hf.smooth hmapsU
  -- Explicit 1st, 2nd, 3rd derivatives on `U`
  have hd1 : ∀ w ∈ U, deriv (fun x => G (f x)) w = deriv G (f w) * deriv f w := fun w hw => by
    have hGd := (hG.smooth.contDiffAt (hV.mem_nhds (hmapsU hw))).differentiableAt (by norm_num)
    have hfd := (hf.smooth.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)
    exact (hGd.hasDerivAt.comp w hfd.hasDerivAt).deriv
  have hd2 : ∀ w ∈ U, iteratedDeriv 2 (fun x => G (f x)) w =
      iteratedDeriv 2 G (f w) * deriv f w ^ 2 + deriv G (f w) * iteratedDeriv 2 f w := fun w hw => by
    have hev : deriv (fun x => G (f x)) =ᶠ[𝓝 w] fun x => deriv G (f x) * deriv f x := by
      filter_upwards [hU.mem_nhds hw] with x hx using hd1 x hx
    have hG1 : ContDiffOn ℝ 2 (deriv G) V :=
      hG.smooth.deriv_of_isOpen hV (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have hf1 : ContDiffOn ℝ 2 (deriv f) U :=
      hf.smooth.deriv_of_isOpen hU (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have hG1d : HasDerivAt (deriv G) (iteratedDeriv 2 G (f w)) (f w) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hG1.contDiffAt (hV.mem_nhds (hmapsU hw))).differentiableAt (by norm_num)).hasDerivAt
    have hfd : HasDerivAt f (deriv f w) w :=
      ((hf.smooth.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasDerivAt
    have hf1d : HasDerivAt (deriv f) (iteratedDeriv 2 f w) w := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hf1.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasDerivAt
    have hmul : HasDerivAt (fun x => deriv G (f x) * deriv f x)
        ((iteratedDeriv 2 G (f w) * deriv f w) * deriv f w + deriv G (f w) * iteratedDeriv 2 f w) w :=
      (HasDerivAt.comp w hG1d hfd).mul hf1d
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hmul.deriv]
    ring
  have hd3 : ∀ w ∈ U, iteratedDeriv 3 (fun x => G (f x)) w =
      iteratedDeriv 3 G (f w) * deriv f w ^ 3 +
        3 * iteratedDeriv 2 G (f w) * deriv f w * iteratedDeriv 2 f w +
        deriv G (f w) * iteratedDeriv 3 f w := fun w hw => by
    have hev : iteratedDeriv 2 (fun x => G (f x)) =ᶠ[𝓝 w]
        fun x => iteratedDeriv 2 G (f x) * deriv f x ^ 2 + deriv G (f x) * iteratedDeriv 2 f x := by
      filter_upwards [hU.mem_nhds hw] with x hx using hd2 x hx
    have hG1 : ContDiffOn ℝ 2 (deriv G) V :=
      hG.smooth.deriv_of_isOpen hV (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have hG2 : ContDiffOn ℝ 1 (iteratedDeriv 2 G) V := by
      have h := hG1.deriv_of_isOpen hV (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      have heq : deriv (deriv G) = iteratedDeriv 2 G := by
        ext x; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      rwa [heq] at h
    have hf1 : ContDiffOn ℝ 2 (deriv f) U :=
      hf.smooth.deriv_of_isOpen hU (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have hf2 : ContDiffOn ℝ 1 (iteratedDeriv 2 f) U := by
      have h := hf1.deriv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      have heq : deriv (deriv f) = iteratedDeriv 2 f := by
        ext x; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      rwa [heq] at h
    have hfd : HasDerivAt f (deriv f w) w :=
      ((hf.smooth.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasDerivAt
    have hf1d : HasDerivAt (deriv f) (iteratedDeriv 2 f w) w := by
      have h := ((hf1.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasDerivAt
      rwa [show deriv (deriv f) w = iteratedDeriv 2 f w from by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]] at h
    have hf2d : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f w) w := by
      have h := ((hf2.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)).hasDerivAt
      rwa [← congrFun (iteratedDeriv_succ (n := 2) (f := f)) w] at h
    have hG1d : HasDerivAt (deriv G) (iteratedDeriv 2 G (f w)) (f w) := by
      have h := ((hG1.contDiffAt (hV.mem_nhds (hmapsU hw))).differentiableAt (by norm_num)).hasDerivAt
      rwa [show deriv (deriv G) (f w) = iteratedDeriv 2 G (f w) from by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]] at h
    have hG2d : HasDerivAt (iteratedDeriv 2 G) (iteratedDeriv 3 G (f w)) (f w) := by
      have h := ((hG2.contDiffAt (hV.mem_nhds (hmapsU hw))).differentiableAt (by norm_num)).hasDerivAt
      rwa [← congrFun (iteratedDeriv_succ (n := 2) (f := G)) (f w)] at h
    have ht1 : HasDerivAt (fun x => iteratedDeriv 2 G (f x) * deriv f x ^ 2)
        ((iteratedDeriv 3 G (f w) * deriv f w) * deriv f w ^ 2 +
          iteratedDeriv 2 G (f w) * ((2 : ℕ) * deriv f w ^ (2 - 1) * iteratedDeriv 2 f w)) w :=
      (HasDerivAt.comp w hG2d hfd).mul (hf1d.pow 2)
    have ht2 : HasDerivAt (fun x => deriv G (f x) * iteratedDeriv 2 f x)
        ((iteratedDeriv 2 G (f w) * deriv f w) * iteratedDeriv 2 f w +
          deriv G (f w) * iteratedDeriv 3 f w) w :=
      (HasDerivAt.comp w hG1d hfd).mul hf2d
    have hsum : HasDerivAt (fun x => iteratedDeriv 2 G (f x) * deriv f x ^ 2 + deriv G (f x) * iteratedDeriv 2 f x)
        (((iteratedDeriv 3 G (f w) * deriv f w) * deriv f w ^ 2 +
          iteratedDeriv 2 G (f w) * ((2 : ℕ) * deriv f w ^ (2 - 1) * iteratedDeriv 2 f w)) +
          ((iteratedDeriv 2 G (f w) * deriv f w) * iteratedDeriv 2 f w +
          deriv G (f w) * iteratedDeriv 3 f w)) w := ht1.add ht2
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hev.deriv_eq, hsum.deriv]
    norm_num; ring
  refine ⟨hcd,
    fun w hw => by
      have h0 := hG.b0 (f w) (hmapsK hw)
      have : C_G ≤ 5 * C_G * Cf1 ^ 3 := by nlinarith [pow_pos (by linarith : 0 < Cf1) 3]
      exact h0.trans this,
    fun w hw => by
      rw [hd1 w (hKU hw), abs_mul]
      calc |deriv G (f w)| * |deriv f w| ≤ C_G * Cf1 :=
            mul_le_mul (hG.b1 _ (hmapsK hw)) ((hf.b1 w hw).trans hCf_le) (abs_nonneg _) hCG
        _ ≤ 5 * C_G * Cf1 ^ 3 := by nlinarith,
    fun w hw => by
      rw [hd2 w (hKU hw)]
      have ht1 : |iteratedDeriv 2 G (f w) * deriv f w ^ 2| ≤ (C_G / τ₁) * Cf1 ^ 2 := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul (hG.b2 _ (hmapsK hw)) (pow_le_pow_left₀ (abs_nonneg _) ((hf.b1 w hw).trans hCf_le) 2)
          (sq_nonneg _) (by positivity)
      have ht2 : |deriv G (f w) * iteratedDeriv 2 f w| ≤ C_G * (Cf1 / τ₁) := by
        rw [abs_mul]
        exact mul_le_mul (hG.b1 _ (hmapsK hw)) ((hf.b2 w hw).trans (div_le_div_of_nonneg_right hCf_le hτ0.le))
          (abs_nonneg _) hCG
      calc |iteratedDeriv 2 G (f w) * deriv f w ^ 2 + deriv G (f w) * iteratedDeriv 2 f w|
          ≤ (C_G / τ₁) * Cf1 ^ 2 + C_G * (Cf1 / τ₁) := (abs_add_le _ _).trans (add_le_add ht1 ht2)
        _ = (C_G * Cf1 ^ 2 + C_G * Cf1) / τ₁ := by ring
        _ ≤ (5 * C_G * Cf1 ^ 3) / τ₁ := by
            refine div_le_div_of_nonneg_right ?_ hτ0.le
            nlinarith,
    fun w hw => by
      rw [hd3 w (hKU hw)]
      have ht1 : |iteratedDeriv 3 G (f w) * deriv f w ^ 3| ≤ (C_G / τ₁ ^ 3) * Cf1 ^ 3 := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul (hG.b3 _ (hmapsK hw)) (pow_le_pow_left₀ (abs_nonneg _) ((hf.b1 w hw).trans hCf_le) 3)
          (by positivity) (by positivity)
      have ht2 : |3 * iteratedDeriv 2 G (f w) * deriv f w * iteratedDeriv 2 f w| ≤
          3 * (C_G / τ₁) * Cf1 * (Cf1 / τ₁) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have h1 : |iteratedDeriv 2 G (f w)| * |deriv f w| ≤ (C_G / τ₁) * Cf1 :=
          mul_le_mul (hG.b2 _ (hmapsK hw)) ((hf.b1 w hw).trans hCf_le) (abs_nonneg _) (by positivity)
        have h2 := (hf.b2 w hw).trans (div_le_div_of_nonneg_right hCf_le hτ0.le)
        calc 3 * |iteratedDeriv 2 G (f w)| * |deriv f w| * |iteratedDeriv 2 f w|
            = 3 * (|iteratedDeriv 2 G (f w)| * |deriv f w|) * |iteratedDeriv 2 f w| := by ring
          _ ≤ 3 * ((C_G / τ₁) * Cf1) * (Cf1 / τ₁) := by gcongr
          _ = 3 * (C_G / τ₁) * Cf1 * (Cf1 / τ₁) := by ring
      have ht3 : |deriv G (f w) * iteratedDeriv 3 f w| ≤ C_G * (Cf1 / τ₁ ^ 3) := by
        rw [abs_mul]
        exact mul_le_mul (hG.b1 _ (hmapsK hw)) ((hf.b3 w hw).trans (div_le_div_of_nonneg_right hCf_le (by positivity)))
          (abs_nonneg _) hCG
      have hmid : 3 * (C_G / τ₁) * Cf1 * (Cf1 / τ₁) ≤ 3 * C_G * Cf1 ^ 2 / τ₁ ^ 3 := by
        calc 3 * (C_G / τ₁) * Cf1 * (Cf1 / τ₁) = (3 * C_G * Cf1 ^ 2) * (1 / τ₁ ^ 2) := by ring
          _ ≤ (3 * C_G * Cf1 ^ 2) * (1 / τ₁ ^ 3) := mul_le_mul_of_nonneg_left hinv2_inv3 (by positivity)
          _ = 3 * C_G * Cf1 ^ 2 / τ₁ ^ 3 := by ring
      have htri1 := abs_add_le
        (iteratedDeriv 3 G (f w) * deriv f w ^ 3 + 3 * iteratedDeriv 2 G (f w) * deriv f w * iteratedDeriv 2 f w)
        (deriv G (f w) * iteratedDeriv 3 f w)
      have htri2 := abs_add_le
        (iteratedDeriv 3 G (f w) * deriv f w ^ 3)
        (3 * iteratedDeriv 2 G (f w) * deriv f w * iteratedDeriv 2 f w)
      calc |iteratedDeriv 3 G (f w) * deriv f w ^ 3 +
              3 * iteratedDeriv 2 G (f w) * deriv f w * iteratedDeriv 2 f w +
              deriv G (f w) * iteratedDeriv 3 f w|
          ≤ (C_G / τ₁ ^ 3) * Cf1 ^ 3 + 3 * C_G * Cf1 ^ 2 / τ₁ ^ 3 + C_G * (Cf1 / τ₁ ^ 3) := by
            linarith only [htri1, htri2, ht1, ht2, ht3, hmid]
        _ = (C_G * Cf1 ^ 3 + 3 * C_G * Cf1 ^ 2 + C_G * Cf1) / τ₁ ^ 3 := by ring
        _ ≤ (5 * C_G * Cf1 ^ 3) / τ₁ ^ 3 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            nlinarith⟩

/-- Even lift of a globally `C^11` even function with uniform derivatives on `[-R, R]` (`1 ≤ R`)
into `MidCompJet` on `Ioo (-1) (R^2)`. -/
lemma of_evenLift_unif {R B τ₁ : ℝ} {g : ℝ → ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hτ0 : 0 < τ₁) (hτ1 : τ₁ ≤ 1)
    (hg : ContDiff ℝ 11 g)
    (hbd : ∀ k ≤ 11, ∀ y : ℝ, |y| ≤ R → |iteratedDeriv k g y| ≤ B) :
    MidCompJet (evenLiftBound 3 4 R B) τ₁ (Ioo (-1 : ℝ) (R ^ 2)) (Ioo (-1 : ℝ) (R ^ 2)) (evenLift 4 g) := by
  have hjc := evenLift_jc (M := 3) (N := 4) (by norm_num) hR hB hg hbd
  refine of_C3_unif hτ0 hτ1 (evenLiftBound_nonneg 3 4 R B (by linarith) hB) hjc.1 fun k hk w hw => ?_
  have h := hjc.2 k hk w hw
  rwa [iteratedFDerivWithin_of_isOpen k isOpen_Ioo hw, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    Real.norm_eq_abs] at h

/-- Scaled even lift for two-scale even functions (such as `v₁`):
if `h(t) = g(τ₁ * t)` has `|iteratedDeriv k h t| ≤ B * τ₁^3` for `k ≤ 11` and `|t| ≤ R` (`1 ≤ R`),
then `z ↦ evenLift 4 h (z / τ₁^2)` belongs to `MidCompJet (evenLiftBound 3 4 R B) τ₁ (Ioo (-τ₁^2) (R^2 * τ₁^2))`
and equals `g(τ)` at `z = τ^2` (for `τ ≥ 0`). -/
lemma of_evenLift_scaled {R B τ₁ : ℝ} {g : ℝ → ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hτ0 : 0 < τ₁) (hτ1 : τ₁ ≤ 1)
    (hg : ContDiff ℝ 11 g) (heven : ∀ x, g (-x) = g x)
    (hbd : ∀ k ≤ 11, ∀ t : ℝ, |t| ≤ R → |iteratedDeriv k (fun u => g (τ₁ * u)) t| ≤ B * τ₁ ^ 3) :
    let L : ℝ → ℝ := fun z => evenLift 4 (fun u => g (τ₁ * u)) (z / τ₁ ^ 2)
    MidCompJet (evenLiftBound 3 4 R B) τ₁ (Ioo (-(τ₁ ^ 2)) (R ^ 2 * τ₁ ^ 2))
      (Ioo (-(τ₁ ^ 2)) (R ^ 2 * τ₁ ^ 2)) L ∧
    ∀ τ : ℝ, L (τ ^ 2) = g τ := by
  intro L
  let h : ℝ → ℝ := fun u => g (τ₁ * u)
  have hh_cd : ContDiff ℝ 11 h := hg.comp (contDiff_const.mul contDiff_id)
  have hh_even : ∀ u, h (-u) = h u := fun u => by dsimp only [h]; rw [mul_neg, heven]
  have hjc := evenLift_jc (M := 3) (N := 4) (by norm_num) hR (by positivity : 0 ≤ B * τ₁ ^ 3) hh_cd hbd
  -- Linearity of `evenLiftBound` in `B`: `evenLiftBound 3 4 R (B * τ₁^3) = evenLiftBound 3 4 R B * τ₁^3`
  have hlin : evenLiftBound 3 4 R (B * τ₁ ^ 3) = evenLiftBound 3 4 R B * τ₁ ^ 3 := by
    unfold evenLiftBound
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hmap : ∀ l : List SqrtTerm,
        ((l.map fun t => |t.c| * R ^ (2 * t.k + 1) *
          (B * τ₁ ^ 3 + (4 : ℕ) * ((Nat.factorial (2 * 4) : ℝ) * R ^ (2 ^ 2 * 4)) * (B * τ₁ ^ 3))).sum) =
        ((l.map fun t => |t.c| * R ^ (2 * t.k + 1) *
          (B + (4 : ℕ) * ((Nat.factorial (2 * 4) : ℝ) * R ^ (2 ^ 2 * 4)) * B)).sum) * τ₁ ^ 3 := fun l => by
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hmap, hmap, hmap, hmap]; ring
  set C := evenLiftBound 3 4 R B
  have hC0 : 0 ≤ C := evenLiftBound_nonneg 3 4 R B (by linarith) hB
  have hmaps : MapsTo (fun z : ℝ => z / τ₁ ^ 2) (Ioo (-(τ₁ ^ 2)) (R ^ 2 * τ₁ ^ 2)) (Ioo (-1 : ℝ) (R ^ 2)) := by
    intro z hz
    constructor
    · rw [lt_div_iff₀ (sq_pos_of_pos hτ0)]; linarith [hz.1]
    · rw [div_lt_iff₀ (sq_pos_of_pos hτ0)]; exact hz.2
  have hL_cd : ContDiffOn ℝ 3 L (Ioo (-(τ₁ ^ 2)) (R ^ 2 * τ₁ ^ 2)) :=
    hjc.1.comp (contDiffOn_id.div_const _) hmaps
  have hiter : ∀ k : ℕ, k ≤ 3 → ∀ z ∈ Ioo (-(τ₁ ^ 2)) (R ^ 2 * τ₁ ^ 2),
      iteratedDeriv k L z = (τ₁ ^ 2)⁻¹ ^ k * iteratedDeriv k (evenLift 4 h) (z / τ₁ ^ 2) := by
    intro k hk
    induction k with
    | zero => intro z _; simp [L, h]
    | succ k ih =>
      intro z hz
      have hev : iteratedDeriv k L =ᶠ[𝓝 z]
          fun x => (τ₁ ^ 2)⁻¹ ^ k * iteratedDeriv k (evenLift 4 h) (x / τ₁ ^ 2) := by
        filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx using ih (by omega) x hx
      have hEk_cd : ContDiffAt ℝ 1 (iteratedDeriv k (evenLift 4 h)) (z / τ₁ ^ 2) := by
        have hopen := isOpen_Ioo.mem_nhds (hmaps hz)
        have h1 : ContDiffOn ℝ (3 - k : ℕ) (iteratedDeriv k (evenLift 4 h)) (Ioo (-1 : ℝ) (R ^ 2)) := by
          clear ih hev
          induction k with
          | zero => simpa using hjc.1
          | succ m ihm =>
            have hprev := ihm (by omega)
            have hstep : ContDiffOn ℝ (3 - (m + 1) : ℕ) (deriv (iteratedDeriv m (evenLift 4 h))) (Ioo (-1 : ℝ) (R ^ 2)) :=
              hprev.deriv_of_isOpen isOpen_Ioo (by norm_cast; omega)
            have heq : deriv (iteratedDeriv m (evenLift 4 h)) = iteratedDeriv (m + 1) (evenLift 4 h) := by
              ext x; rw [iteratedDeriv_succ]
            rwa [heq] at hstep
        exact (h1.contDiffAt hopen).of_le (by norm_cast; omega)
      have hd_E : HasDerivAt (iteratedDeriv k (evenLift 4 h))
          (iteratedDeriv (k + 1) (evenLift 4 h) (z / τ₁ ^ 2)) (z / τ₁ ^ 2) := by
        rw [iteratedDeriv_succ]; exact (hEk_cd.differentiableAt (by norm_num)).hasDerivAt
      have hd_div : HasDerivAt (fun x : ℝ => x / τ₁ ^ 2) (τ₁ ^ 2)⁻¹ z := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const (τ₁ ^ 2)⁻¹
      have hd_tot : HasDerivAt (fun x : ℝ => (τ₁ ^ 2)⁻¹ ^ k * iteratedDeriv k (evenLift 4 h) (x / τ₁ ^ 2))
          ((τ₁ ^ 2)⁻¹ ^ k * (iteratedDeriv (k + 1) (evenLift 4 h) (z / τ₁ ^ 2) * (τ₁ ^ 2)⁻¹)) z :=
        (HasDerivAt.comp z hd_E hd_div).const_mul ((τ₁ ^ 2)⁻¹ ^ k)
      rw [iteratedDeriv_succ, hev.deriv_eq, hd_tot.deriv, pow_succ]; ring
  have hbd_k : ∀ k : ℕ, k ≤ 3 → ∀ z ∈ Ioo (-(τ₁ ^ 2)) (R ^ 2 * τ₁ ^ 2),
      |iteratedDeriv k L z| ≤ C * τ₁ ^ 3 / (τ₁ ^ 2) ^ k := fun k hk z hz => by
    rw [hiter k hk z hz, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hτ0)), inv_pow, ← div_eq_inv_mul]
    have hb := hjc.2 k hk (z / τ₁ ^ 2) (hmaps hz)
    rw [iteratedFDerivWithin_of_isOpen k isOpen_Ioo (hmaps hz), norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Real.norm_eq_abs, hlin] at hb
    exact div_le_div_of_nonneg_right hb (by positivity)
  refine ⟨⟨hL_cd, ?_, ?_, ?_, ?_⟩, fun τ => ?_⟩
  · intro z hz
    have h0 := hbd_k 0 (by norm_num) z hz
    simp only [iteratedDeriv_zero, pow_zero, div_one] at h0
    have hτ3 : τ₁ ^ 3 ≤ 1 := by nlinarith [sq_nonneg τ₁]
    exact h0.trans (by nlinarith)
  · intro z hz
    have h1 := hbd_k 1 (by norm_num) z hz
    rw [iteratedDeriv_one, pow_one, show C * τ₁ ^ 3 / τ₁ ^ 2 = C * τ₁ by field_simp [hτ0.ne']] at h1
    exact h1.trans (by nlinarith)
  · intro z hz
    have h2 := hbd_k 2 (by norm_num) z hz
    rw [show C * τ₁ ^ 3 / (τ₁ ^ 2) ^ 2 = C / τ₁ by field_simp [hτ0.ne']] at h2
    exact h2
  · intro z hz
    have h3 := hbd_k 3 (by norm_num) z hz
    rw [show C * τ₁ ^ 3 / (τ₁ ^ 2) ^ 3 = C / τ₁ ^ 3 by field_simp [hτ0.ne']] at h3
    exact h3
  · dsimp only [L]
    have hsq : τ ^ 2 / τ₁ ^ 2 = (τ / τ₁) ^ 2 := (div_pow τ τ₁ 2).symm
    rw [hsq, evenLift_sq (by norm_num) (hh_cd.of_le (by norm_num)) hh_even]
    dsimp only [h]
    rw [mul_div_cancel₀ _ hτ0.ne']

end MidCompJet

/-- info: 'FormalResearch.SignUncertainty.hhatMid_divRem_one_ibp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hhatMid_divRem_one_ibp

end FormalResearch.SignUncertainty
