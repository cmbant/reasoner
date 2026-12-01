/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidRemMain
public import FormalResearch.SignUncertainty.FctWarpMidHQ
public import FormalResearch.SignUncertainty.FctInnerSymCal

/-!
# Middle band: weighted-jet calculus for `A = μ - M₀` and the Newton remainder (`fct:newton-rem`)

Leaf module for `fct:warp-asymp` (2), step (ii-a).  Let `WJ u₀ E q A` mean `A ∈ C⁴((0,∞))` and
`‖A^{(r)}(u)‖ ≤ E u^{1-r} max(u,u₀)^q` (`r ≤ 4`).

* `piece_wj`: a symbol piece `F ∈ 𝒮^p(B)` (global, `n = 4`, `p ≥ 1`) with `F(0) = 0` satisfies
  `WJ u₀ (2^{p-1} B) (p-1) F` for every `u₀ ≥ 1`;
* `piece_model`: for `p ≥ 2` and the two model symbols `G₂ ∈ 𝒮²(B₂)`, `G₁ ∈ 𝒮¹(B₁)`
  (`G_j(0) = 0`, `G₂(u₀) = u₀²`, `G₁(u₀) = u₀`), the remainder
  `F - (Re F(u₀)/u₀²) G₂ - i (Im F(u₀)/u₀) G₁` vanishes at `u₀` and is `WJ u₀ (2^{p-1} B (1 + 2B₂ + B₁)) (p-1)`;
  linear in the piece, so a sum of pieces adds, and `WJ.mono` brings every piece to the largest `q`;
* `midWJ_newton`: `WJ u₀ E q A`, `q ≥ 2`, `A(u₀) = 0`, `A = 0` on `[U, ∞)` give the existence of the Abel
  limit `𝒮_{-v}[A]` and `‖𝒮_{-v}[A]‖ ≤ C(q) E (u₀^{q-3} + (U+1)^{q-15/2})` (`u₀ = 2√v`),
  through `MidHQ.midHQ_jets`, `midHQ_amp` and `MidRem.mid_newton_rem` (`σ = 1/2`, `p = q - 2`).

A piece `F ∈ 𝒮^p(B)` therefore costs `B u₀^{p-4}` in the Newton remainder, independently of the other
pieces: this is the size calculus that decides which factor classes of `μ` suffice for the middle band.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctSymA

namespace FormalResearch.SignUncertainty
namespace MidWJ

/-- Weighted-jet class: `A ∈ C⁴((0,∞))` and `‖A^{(r)}(u)‖ ≤ E u^{1-r} max(u,u₀)^q`, `r ≤ 4`. -/
def WJ (u0 E q : ℝ) (A : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 4 A (Ioi 0) ∧ ∀ r : ℕ, r ≤ 4 → ∀ u : ℝ, 0 < u →
    ‖iteratedDeriv r A u‖ ≤ E * u ^ ((1 : ℝ) - r) * max u u0 ^ q

lemma WJ.add {u0 E₁ E₂ q : ℝ} {A₁ A₂ : ℝ → ℂ} (h₁ : WJ u0 E₁ q A₁) (h₂ : WJ u0 E₂ q A₂) :
    WJ u0 (E₁ + E₂) q (fun u => A₁ u + A₂ u) := by
  refine ⟨h₁.1.add h₂.1, fun r hr u hu => ?_⟩
  have hu' : Ioi (0 : ℝ) ∈ 𝓝 u := isOpen_Ioi.mem_nhds hu
  have c1 : ContDiffAt ℝ r A₁ u := (h₁.1.contDiffAt hu').of_le (by exact_mod_cast hr)
  have c2 : ContDiffAt ℝ r A₂ u := (h₂.1.contDiffAt hu').of_le (by exact_mod_cast hr)
  rw [iteratedDeriv_fun_add c1 c2]
  refine (norm_add_le _ _).trans ?_
  have := h₁.2 r hr u hu
  have := h₂.2 r hr u hu
  nlinarith only [h₁.2 r hr u hu, h₂.2 r hr u hu]

lemma WJ.const_mul {u0 E q : ℝ} {A : ℝ → ℂ} (h : WJ u0 E q A) (k : ℂ) :
    WJ u0 (‖k‖ * E) q (fun u => k * A u) := by
  refine ⟨contDiffOn_const.mul h.1, fun r hr u hu => ?_⟩
  rw [iteratedDeriv_const_mul_field, norm_mul]
  have := h.2 r hr u hu
  calc ‖k‖ * ‖iteratedDeriv r A u‖ ≤ ‖k‖ * (E * u ^ ((1 : ℝ) - r) * max u u0 ^ q) :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := by ring

lemma WJ.mono_E {u0 E E' q : ℝ} {A : ℝ → ℂ} (h : WJ u0 E q A) (hE : E ≤ E') (hu0 : 0 < u0) :
    WJ u0 E' q A := by
  refine ⟨h.1, fun r hr u hu => (h.2 r hr u hu).trans ?_⟩
  have h1 : 0 ≤ u ^ ((1 : ℝ) - r) := (Real.rpow_pos_of_pos hu _).le
  have h2 : 0 ≤ max u u0 ^ q := (Real.rpow_pos_of_pos (lt_max_of_lt_right hu0) _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE h1) h2

lemma WJ.mono_q {u0 E q q' : ℝ} {A : ℝ → ℂ} (h : WJ u0 E q A) (hu0 : 0 < u0) (hq : q ≤ q') :
    WJ u0 (E * u0 ^ (q - q')) q' A := by
  refine ⟨h.1, fun r hr u hu => (h.2 r hr u hu).trans ?_⟩
  have hm : 0 < max u u0 := lt_max_of_lt_right hu0
  have h1 : 0 ≤ u ^ ((1 : ℝ) - r) := (Real.rpow_pos_of_pos hu _).le
  have hsplit : max u u0 ^ q = max u u0 ^ q' * max u u0 ^ (q - q') := by
    rw [← Real.rpow_add hm]; congr 1; ring
  have hle : max u u0 ^ (q - q') ≤ u0 ^ (q - q') :=
    Real.rpow_le_rpow_of_nonpos hu0 (le_max_right _ _) (by linarith)
  have hE : 0 ≤ E := by
    have := h.2 0 (by norm_num) 1 one_pos
    have h3 : 0 ≤ ‖iteratedDeriv 0 A 1‖ := norm_nonneg _
    have h4 : 0 < (1 : ℝ) ^ ((1 : ℝ) - ((0 : ℕ) : ℝ)) * max 1 u0 ^ q := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg h4]
  rw [hsplit]
  have h5 : 0 ≤ max u u0 ^ q' := (Real.rpow_pos_of_pos hm _).le
  calc E * u ^ ((1 : ℝ) - r) * (max u u0 ^ q' * max u u0 ^ (q - q'))
      ≤ E * u ^ ((1 : ℝ) - r) * (max u u0 ^ q' * u0 ^ (q - q')) := by gcongr
    _ = _ := by ring

/-! ### Symbol pieces -/

lemma symCls_iter_bd {n : ℕ} {p B : ℝ} {F : ℝ → ℂ} (hF : FctSymCls n p B F) {r : ℕ} (hr : r ≤ n)
    {u : ℝ} (hu : 0 < u) : ‖iteratedDeriv r F u‖ ≤ B * (1 + u) ^ (p - r) := by
  have hu0 : u ∈ Ici (0 : ℝ) := le_of_lt hu
  have hcd : ContDiffAt ℝ r F u :=
    (hF.1.contDiffAt (Ici_mem_nhds hu)).of_le (by exact_mod_cast hr)
  have := hF.2 r hr u hu0
  rwa [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcd hu0] at this

lemma symCls_zero_bd {p B : ℝ} {F : ℝ → ℂ} (hF : FctSymCls 4 p B F) (hp : 1 ≤ p) (hF0 : F 0 = 0)
    {u : ℝ} (hu : 0 < u) : ‖F u‖ ≤ B * u * (1 + u) ^ (p - 1) := by
  have hB : 0 ≤ B := by
    have := hF.2 0 (by norm_num) 0 le_rfl
    have h0 : 0 ≤ ‖iteratedDerivWithin 0 F (Ici 0) 0‖ := norm_nonneg _
    have h1 : 0 < (1 + (0 : ℝ)) ^ (p - ((0 : ℕ) : ℝ)) := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg h1]
  have hcd1 : ContDiffOn ℝ 1 F (Ici 0) := hF.1.of_le (by norm_num)
  have hdiff : DifferentiableOn ℝ F (Ici 0) := hcd1.differentiableOn (by norm_num)
  have hcont : ContinuousOn F (Icc 0 u) := hdiff.continuousOn.mono Icc_subset_Ici_self
  have hder : ∀ x ∈ Ico (0 : ℝ) u, HasDerivWithinAt F (derivWithin F (Ici 0) x) (Ici x) x := by
    intro x hx
    have hx0 : x ∈ Ici (0 : ℝ) := hx.1
    have h1 : HasDerivWithinAt F (derivWithin F (Ici 0) x) (Ici 0) x :=
      (hdiff x hx0).hasDerivWithinAt
    exact h1.mono (fun y hy => le_trans hx.1 hy)
  have hbound : ∀ x ∈ Ico (0 : ℝ) u, ‖derivWithin F (Ici 0) x‖ ≤ B * (1 + u) ^ (p - 1) := by
    intro x hx
    have h1 := hF.2 1 (by norm_num) x hx.1
    rw [iteratedDerivWithin_one] at h1
    refine h1.trans ?_
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have : (1 + x) ^ (p - ((1 : ℕ) : ℝ)) ≤ (1 + u) ^ (p - 1) := by
      simp only [Nat.cast_one]
      exact Real.rpow_le_rpow hx1.le (by linarith [hx.2]) (by linarith)
    exact mul_le_mul_of_nonneg_left this hB
  have := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hder hbound u ⟨hu.le, le_rfl⟩
  rw [hF0, sub_zero, sub_zero] at this
  calc ‖F u‖ ≤ B * (1 + u) ^ (p - 1) * u := this
    _ = _ := by ring

lemma one_add_le_two_max {u u0 : ℝ} (_hu : 0 < u) (hu0 : 1 ≤ u0) : 1 + u ≤ 2 * max u u0 := by
  have h1 : u ≤ max u u0 := le_max_left _ _
  have h2 : u0 ≤ max u u0 := le_max_right _ _
  linarith

lemma piece_wj {p B u0 : ℝ} {F : ℝ → ℂ} (hF : FctSymCls 4 p B F) (hp : 1 ≤ p) (hF0 : F 0 = 0)
    (hu0 : 1 ≤ u0) : WJ u0 (2 ^ (p - 1) * B) (p - 1) F := by
  have hB : 0 ≤ B := by
    have := hF.2 0 (by norm_num) 0 le_rfl
    have h0 : 0 ≤ ‖iteratedDerivWithin 0 F (Ici 0) 0‖ := norm_nonneg _
    have h1 : 0 < (1 + (0 : ℝ)) ^ (p - ((0 : ℕ) : ℝ)) := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg h1]
  refine ⟨hF.1.mono Ioi_subset_Ici_self, fun r hr u hu => ?_⟩
  have hm : 0 < max u u0 := lt_max_of_lt_right (by linarith)
  have hkey : ‖iteratedDeriv r F u‖ ≤ B * u ^ ((1 : ℝ) - r) * (1 + u) ^ (p - 1) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have := symCls_zero_bd hF hp hF0 hu
      simp only [Nat.cast_zero, sub_zero, Real.rpow_one, iteratedDeriv_zero]
      linarith only [this]
    · have h1 := symCls_iter_bd hF hr hu
      refine h1.trans ?_
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
      have h1u : 0 < 1 + u := by linarith
      -- (1+u)^(p-r) ≤ u^(1-r) (1+u)^(p-1)
      have e1 : (1 + u) ^ (p - 1) = (1 + u) ^ (p - r) * (1 + u) ^ ((r : ℝ) - 1) := by
        rw [← Real.rpow_add h1u]; congr 1; ring
      have e2 : u ^ ((1 : ℝ) - r) * u ^ ((r : ℝ) - 1) = 1 := by
        rw [← Real.rpow_add hu]; simp
      have h3 : u ^ ((r : ℝ) - 1) ≤ (1 + u) ^ ((r : ℝ) - 1) :=
        Real.rpow_le_rpow hu.le (by linarith) (by linarith)
      have h4 : 0 < u ^ ((1 : ℝ) - r) := Real.rpow_pos_of_pos hu _
      have h5 : 0 < (1 + u) ^ (p - r) := Real.rpow_pos_of_pos h1u _
      have : (1 + u) ^ (p - r) ≤ u ^ ((1 : ℝ) - r) * (1 + u) ^ (p - 1) := by
        rw [e1]
        calc (1 + u) ^ (p - r) = (1 + u) ^ (p - r) * (u ^ ((1 : ℝ) - r) * u ^ ((r : ℝ) - 1)) := by
              rw [e2, mul_one]
          _ ≤ (1 + u) ^ (p - r) * (u ^ ((1 : ℝ) - r) * (1 + u) ^ ((r : ℝ) - 1)) := by gcongr
          _ = _ := by ring
      calc B * (1 + u) ^ (p - r) ≤ B * (u ^ ((1 : ℝ) - r) * (1 + u) ^ (p - 1)) :=
            mul_le_mul_of_nonneg_left this hB
        _ = _ := by ring
  refine hkey.trans ?_
  have h2 : (1 + u) ^ (p - 1) ≤ (2 * max u u0) ^ (p - 1) :=
    Real.rpow_le_rpow (by linarith) (one_add_le_two_max hu hu0) (by linarith)
  rw [Real.mul_rpow (by norm_num) hm.le] at h2
  have h3 : 0 ≤ u ^ ((1 : ℝ) - r) := (Real.rpow_pos_of_pos hu _).le
  calc B * u ^ ((1 : ℝ) - r) * (1 + u) ^ (p - 1)
      ≤ B * u ^ ((1 : ℝ) - r) * (2 ^ (p - 1) * max u u0 ^ (p - 1)) := by gcongr
    _ = _ := by ring

/-- The remainder of a piece after subtracting its quadratic model through `0` and `u₀`
(`G₂` plays `u²`, `G₁` plays `u`). -/
noncomputable def modelRem (u0 : ℝ) (F G₂ G₁ : ℝ → ℂ) (u : ℝ) : ℂ :=
  F u - (((F u0).re / u0 ^ 2 : ℝ) : ℂ) * G₂ u - Complex.I * (((F u0).im / u0 : ℝ) : ℂ) * G₁ u

lemma modelRem_u0 {u0 : ℝ} (hu0 : 0 < u0) {F G₂ G₁ : ℝ → ℂ} (h2 : G₂ u0 = ((u0 ^ 2 : ℝ) : ℂ))
    (h1 : G₁ u0 = (u0 : ℂ)) : modelRem u0 F G₂ G₁ u0 = 0 := by
  unfold modelRem
  rw [h2, h1]
  have hne : (u0 : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  have e1 : (((F u0).re / u0 ^ 2 : ℝ) : ℂ) * ((u0 ^ 2 : ℝ) : ℂ) = (((F u0).re : ℝ) : ℂ) := by
    push_cast; field_simp
  have e2 : Complex.I * (((F u0).im / u0 : ℝ) : ℂ) * (u0 : ℂ) = Complex.I * (((F u0).im : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [e1, e2]
  apply sub_eq_zero.mpr
  apply Complex.ext <;> simp

lemma piece_model {p B B₂ B₁ u0 : ℝ} {F G₂ G₁ : ℝ → ℂ} (hF : FctSymCls 4 p B F) (hp : 2 ≤ p)
    (hF0 : F 0 = 0) (hG₂ : FctSymCls 4 2 B₂ G₂) (hG₂0 : G₂ 0 = 0)
    (hG₁ : FctSymCls 4 1 B₁ G₁) (hG₁0 : G₁ 0 = 0) (hu0 : 1 ≤ u0) :
    WJ u0 (2 ^ (p - 1) * B * (1 + 2 * B₂ + B₁)) (p - 1) (modelRem u0 F G₂ G₁) := by
  have hu0p : 0 < u0 := by linarith
  have hWF := piece_wj hF (by linarith) hF0 hu0
  have hW2 := piece_wj hG₂ (by norm_num) hG₂0 hu0
  have hW1 := piece_wj hG₁ le_rfl hG₁0 hu0
  have hB : 0 ≤ B := by
    have := hF.2 0 (by norm_num) 0 le_rfl
    have h0 : 0 ≤ ‖iteratedDerivWithin 0 F (Ici 0) 0‖ := norm_nonneg _
    have h1 : 0 < (1 + (0 : ℝ)) ^ (p - ((0 : ℕ) : ℝ)) := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg h1]
  have hB2 : 0 ≤ B₂ := by
    have := hG₂.2 0 (by norm_num) 0 le_rfl
    have h0 : 0 ≤ ‖iteratedDerivWithin 0 G₂ (Ici 0) 0‖ := norm_nonneg _
    have h1 : 0 < (1 + (0 : ℝ)) ^ ((2 : ℝ) - ((0 : ℕ) : ℝ)) := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg h1]
  have hB1 : 0 ≤ B₁ := by
    have := hG₁.2 0 (by norm_num) 0 le_rfl
    have h0 : 0 ≤ ‖iteratedDerivWithin 0 G₁ (Ici 0) 0‖ := norm_nonneg _
    have h1 : 0 < (1 + (0 : ℝ)) ^ ((1 : ℝ) - ((0 : ℕ) : ℝ)) := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg h1]
  -- size of `F u0`
  have hFu0 : ‖F u0‖ ≤ 2 ^ (p - 1) * B * u0 ^ p := by
    have h := hWF.2 0 (by norm_num) u0 hu0p
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_one, max_self] at h
    refine h.trans (le_of_eq ?_)
    have : u0 * u0 ^ (p - 1) = u0 ^ p := by
      rw [← Real.rpow_one_add' hu0p.le (by linarith)]; congr 1; ring
    rw [mul_assoc, mul_assoc, mul_assoc, this]
  have hpow2 : u0 ^ (p - 2) * u0 ^ (2 - p) = 1 := by
    rw [← Real.rpow_add hu0p]; simp
  have hpow1 : u0 ^ (p - 1) * u0 ^ (1 - p) = 1 := by
    rw [← Real.rpow_add hu0p]; simp
  have hu0sq : u0 ^ 2 = u0 ^ (2 : ℝ) := (Real.rpow_two u0).symm
  -- the scalars
  set a : ℝ := (F u0).re / u0 ^ 2 with ha
  set g : ℝ := (F u0).im / u0 with hg
  have ha_bd : |a| ≤ 2 ^ (p - 1) * B * u0 ^ (p - 2) := by
    rw [ha, abs_div, abs_of_pos (by positivity : (0 : ℝ) < u0 ^ 2), div_le_iff₀ (by positivity)]
    have h1 : |(F u0).re| ≤ ‖F u0‖ := Complex.abs_re_le_norm _
    have h2 : u0 ^ (p - 2) * u0 ^ 2 = u0 ^ p := by
      rw [hu0sq, ← Real.rpow_add hu0p]; congr 1; ring
    calc |(F u0).re| ≤ 2 ^ (p - 1) * B * u0 ^ p := h1.trans hFu0
      _ = 2 ^ (p - 1) * B * u0 ^ (p - 2) * u0 ^ 2 := by rw [mul_assoc (2 ^ (p - 1) * B), h2]
  have hg_bd : |g| ≤ 2 ^ (p - 1) * B * u0 ^ (p - 1) := by
    rw [hg, abs_div, abs_of_pos hu0p, div_le_iff₀ hu0p]
    have h1 : |(F u0).im| ≤ ‖F u0‖ := Complex.abs_im_le_norm _
    have h2 : u0 ^ (p - 1) * u0 = u0 ^ p := by
      rw [← Real.rpow_add_one hu0p.ne']; congr 1; ring
    calc |(F u0).im| ≤ 2 ^ (p - 1) * B * u0 ^ p := h1.trans hFu0
      _ = 2 ^ (p - 1) * B * u0 ^ (p - 1) * u0 := by rw [mul_assoc (2 ^ (p - 1) * B), h2]
  have hq2 : (2 : ℝ) - 1 ≤ p - 1 := by linarith
  have hq1 : (1 : ℝ) - 1 ≤ p - 1 := by linarith
  -- the `G₂` term
  have hT2 := ((hW2.const_mul (-(a : ℂ))).mono_q hu0p hq2)
  have hT1 := ((hW1.const_mul (-(Complex.I * (g : ℂ)))).mono_q hu0p hq1)
  have hsum := (hWF.add hT2).add hT1
  have hfun : modelRem u0 F G₂ G₁ = fun u => F u + (-(a : ℂ)) * G₂ u + (-(Complex.I * (g : ℂ))) * G₁ u := by
    funext u; unfold modelRem; rw [← ha, ← hg]; ring
  rw [hfun]
  refine hsum.mono_E ?_ hu0p
  -- bound the constants
  have e2 : ‖-(a : ℂ)‖ * (2 ^ ((2 : ℝ) - 1) * B₂) * u0 ^ (((2 : ℝ) - 1) - (p - 1)) ≤
      2 ^ (p - 1) * B * (2 * B₂) := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have : ((2 : ℝ) - 1) - (p - 1) = 2 - p := by ring
    rw [this]
    have h2 : (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by norm_num
    rw [h2]
    calc |a| * (2 * B₂) * u0 ^ (2 - p) ≤ (2 ^ (p - 1) * B * u0 ^ (p - 2)) * (2 * B₂) * u0 ^ (2 - p) := by
          gcongr
      _ = 2 ^ (p - 1) * B * (2 * B₂) * (u0 ^ (p - 2) * u0 ^ (2 - p)) := by ring
      _ = _ := by rw [hpow2, mul_one]
  have e1 : ‖-(Complex.I * (g : ℂ))‖ * (2 ^ ((1 : ℝ) - 1) * B₁) * u0 ^ (((1 : ℝ) - 1) - (p - 1)) ≤
      2 ^ (p - 1) * B * B₁ := by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have : ((1 : ℝ) - 1) - (p - 1) = 1 - p := by ring
    rw [this]
    have h2 : (2 : ℝ) ^ ((1 : ℝ) - 1) = 1 := by norm_num
    rw [h2]
    calc |g| * (1 * B₁) * u0 ^ (1 - p) ≤ (2 ^ (p - 1) * B * u0 ^ (p - 1)) * (1 * B₁) * u0 ^ (1 - p) := by
          gcongr
      _ = 2 ^ (p - 1) * B * B₁ * (u0 ^ (p - 1) * u0 ^ (1 - p)) := by ring
      _ = _ := by rw [hpow1, mul_one]
  have hF' : 2 ^ (p - 1) * B + ‖-(a : ℂ)‖ * (2 ^ ((2 : ℝ) - 1) * B₂) * u0 ^ (((2 : ℝ) - 1) - (p - 1)) +
      ‖-(Complex.I * (g : ℂ))‖ * (2 ^ ((1 : ℝ) - 1) * B₁) * u0 ^ (((1 : ℝ) - 1) - (p - 1)) ≤
      2 ^ (p - 1) * B * (1 + 2 * B₂ + B₁) := by
    nlinarith only [e1, e2]
  exact hF'

/-! ### The Newton remainder from a weighted-jet class -/

/-- **Newton remainder from weighted jets** (`fct:newton-rem`; proved).  `C` depends only on `q`. -/
theorem midWJ_newton (q : ℝ) (hq : 2 ≤ q) (hq' : q ≠ 15 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v E U : ℝ} {A : ℝ → ℂ}, 100 ≤ v → 0 ≤ E → 2.1 * Real.sqrt v ≤ U →
      WJ (2 * Real.sqrt v) E q A → A (2 * Real.sqrt v) = 0 → (∀ u, U ≤ u → A u = 0) →
      (∃ L, FctSLimit (-v) A L) ∧
      ‖fctS (-v) A‖ ≤ C * E * ((2 * Real.sqrt v) ^ (q - 3) + (U + 1) ^ (q - 15 / 2)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := MidHQ.midHQ_jets 1 q hq
  obtain ⟨C₂, hC₂0, hC₂⟩ := MidHQ.midHQ_amp 1 (q - 2)
  obtain ⟨C₃, hC₃0, hC₃⟩ := MidRem.mid_newton_rem (q - 2) (1 - 1 / 2) (by linarith)
    (Or.inl (by norm_num)) (by intro h; apply hq'; linarith)
  refine ⟨C₃ * (C₂ * C₁), by positivity, ?_⟩
  intro v E U A hv hE hU hWJ hA0 hAU
  have hsv : 10 ≤ Real.sqrt v := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt hv
  set u0 : ℝ := 2 * Real.sqrt v with hu0def
  have hu0pos : 0 < u0 := by rw [hu0def]; linarith
  have hu0sq : u0 ^ 2 = 4 * v := by
    rw [hu0def, mul_pow, Real.sq_sqrt (by linarith)]; ring
  obtain ⟨B, hBcd, hBeq, hBbd⟩ := hC₁ hu0pos hE hWJ.1 hA0 (fun r hr u hu => hWJ.2 r hr u hu)
  have hamp := hC₂ (u0 := u0) (D := C₁ * E) (B := B) (by positivity) hBcd
    (fun r hr u hu => by
      have := hBbd r hr u hu
      calc ‖iteratedDeriv r B u‖ ≤ C₁ * E * (u ^ ((1 : ℝ) - r) * max u u0 ^ (q - 2)) := this
        _ = _ := rfl)
  have hUu0 : u0 < U := by
    have : (2.1 : ℝ) * Real.sqrt v ≤ U := hU
    rw [hu0def]; linarith
  have hHU : ∀ u : ℝ, U ≤ u → (fun u : ℝ => ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * B u) u = 0 := by
    intro u hu
    have hupos : 0 < u := by linarith
    have hA : A u = 0 := hAU u hu
    rw [hBeq u hupos] at hA
    have hne : ((u ^ 2 - u0 ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have : u ^ 2 - u0 ^ 2 ≠ 0 := by nlinarith
      exact_mod_cast this
    have hB0 : B u = 0 := by
      rcases mul_eq_zero.mp hA with h | h
      · exact absurd h hne
      · exact h
    simp [hB0]
  have hκ : ∀ u : ℝ, 0 < u → fctRho u * A u = ((u ^ 2 - 4 * v : ℝ) : ℂ) *
      (fun u : ℝ => ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * B u) u := by
    intro u hu
    rw [hBeq u hu, ← hu0sq]
    unfold fctRho
    ring
  obtain ⟨hlim, hbd⟩ := hC₃ (v := v) (D := C₂ * (C₁ * E)) (U := U) hv (by positivity) hU hamp hHU hκ
  refine ⟨hlim, ?_⟩
  have e1 : q - 2 + (1 - 1 / 2) - 3 / 2 = q - 3 := by ring
  have e2 : (1 - 1 / 2 : ℝ) + (q - 2) - 6 = q - 15 / 2 := by ring
  rw [e1, e2] at hbd
  calc ‖fctS (-v) A‖ ≤ C₃ * (C₂ * (C₁ * E)) * ((2 * Real.sqrt v) ^ (q - 3) + (U + 1) ^ (q - 15 / 2)) := hbd
    _ = _ := by ring

/-- info: 'FormalResearch.SignUncertainty.MidWJ.midWJ_newton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midWJ_newton

/-- info: 'FormalResearch.SignUncertainty.MidWJ.piece_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms piece_model

end MidWJ
end FormalResearch.SignUncertainty
