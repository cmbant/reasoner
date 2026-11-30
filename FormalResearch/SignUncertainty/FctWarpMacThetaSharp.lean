/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpOuterPhase
public import FormalResearch.SignUncertainty.FctWarpMacRBounds

/-!
# Macroscopic band `fct:warp-asymp` (3): the sharp phase-compensator bound

`thetaD_sharp`: for `|α| ≤ τ₁²`, `K₄ τ₁² ≤ 1`, `τ₁ = c^{-1/4}` small, the phase compensator `ϑ_D = fctThetaD v` of the total compensator
`v = vTotal` satisfies, for every `t > 0` and every order `k`,

`|ϑ_D^{(k)}(t)| ≤ M_k (1 + K₄) τ₁² t^{-k}`,

with `M_k` independent of `K₄, c, α`.  Inner region `t ≤ 12 τ₁`: `fct:th-inner` (all five pieces are `O(τ₁^{2-k})`, using `K₄ τ₁² ≤ 1`);
outer region `t ≥ 12 τ₁`: `fct:th-tail` (`τ₁³ t^{-1-k} ≤ τ₁² t^{-k}/12`).  The consequence `c⁻¹ |ϑ_D^{(k)}| ≤ M_k (1+K₄) τ₁⁶ t^{-k}`
is the form needed for the saddle zone (the `edgeW` bounds of `vTotal_thetaD_edge_bounds_pos` lose `τ₁²` here).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

set_option maxHeartbeats 400000 in
/-- **Sharp phase-compensator bound** (see the module docstring). -/
lemma thetaD_sharp : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ {K4 c α : ℝ}, 1 ≤ K4 → 0 < c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
    ∀ k : ℕ, ∀ t : ℝ, 0 < t →
      |iteratedDeriv k (fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))))) t| ≤
        M k * (1 + K4) * (c ^ (-(1 / 4 : ℝ))) ^ 2 * (t ^ k)⁻¹ := by
  obtain ⟨hτpos, hτ20, Cv0b, Cv0m, Cva, Cv1b, Cv1m, Cth0b, Cth0m, Ctha, Cth1b, Cth1m,
    CL0b, CL0m, CLa, CL1b, CL1m, C_tail, C_int, hCv, hCth, hCL, hCt, hmain⟩ :=
    (fct_comp_D_part1 StripKernelChoice.star).choose_spec
  refine ⟨fun k => 12 ^ k * (Cth0b k + Cth0m k + Cth1b k + Cth1m k + Ctha k) +
      C_tail k * (CL0b + CL0m + CL1b + CL1m + CLa), fun k => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hCth k
    obtain ⟨g1, g2, g3, g4, g5⟩ := hCL
    have h6 := (hCt k).1
    have e1 : 0 ≤ Cth0b k + Cth0m k + Cth1b k + Cth1m k + Ctha k := by linarith only [h1, h2, h3, h4, h5]
    have e2 : 0 ≤ CL0b + CL0m + CL1b + CL1m + CLa := by linarith only [g1, g2, g3, g4, g5]
    exact add_nonneg (mul_nonneg (by positivity) e1) (mul_nonneg h6 e2)
  intro K4 c α hK4 hc hτD hK4τ hα k t ht
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc _
  have hτ₁1 : τ₁ ≤ 1 := by linarith only [hτD, hτ20]
  have hcτ : τ₁ ^ 4 * c = 1 := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num [Real.rpow_neg_one]
    exact inv_mul_cancel₀ hc.ne'
  have hcinv : c⁻¹ = τ₁ ^ 4 := (eq_inv_of_mul_eq_one_left hcτ).symm
  have hK4nn : 0 ≤ K4 := by linarith only [hK4]
  have hmain' := hmain hK4 hc hτ₁ hτD hcτ hα
  obtain ⟨⟨hcd_b0, hcd_m0, hcd_a, hcd_b1, hcd_m1, -⟩, -, -,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcs_b0, hcs_m0, hcs_a, hcs_b1, hcs_m1, hcs_v0, hcs_v1, _⟩,
    -, -, -, -, hth_in, hth_tail, -⟩ := hmain'
  -- smoothness of the pieces
  have hcd_v0 : ContDiff ℝ (⊤ : ℕ∞) (v0 StripKernelChoice.star K4 τ₁) := hcd_b0.add (contDiff_const.mul hcd_m0)
  have hcd_v1 : ContDiff ℝ (⊤ : ℕ∞) (v1 StripKernelChoice.star K4 c τ₁) := hcd_b1.add (contDiff_const.mul hcd_m1)
  have hth_b0 := contDiff_fctThetaD hcd_b0 hcs_b0
  have hth_m0 := contDiff_fctThetaD hcd_m0 hcs_m0
  have hth_b1 := contDiff_fctThetaD hcd_b1 hcs_b1
  have hth_m1 := contDiff_fctThetaD hcd_m1 hcs_m1
  have hth_a := contDiff_fctThetaD hcd_a hcs_a
  have hth_v0 := contDiff_fctThetaD hcd_v0 hcs_v0
  have hth_v1 := contDiff_fctThetaD hcd_v1 hcs_v1
  -- linear splittings of `ϑ_D`
  have hl0 : ∀ s, fctThetaD (v0 StripKernelChoice.star K4 τ₁) s =
      fctThetaD (v0Base StripKernelChoice.star τ₁) s + K4 * fctThetaD (v0Marg τ₁) s := fun s => by
    have := fctThetaD_linear hcd_b0 hcs_b0 hcd_m0 hcs_m0 1 K4 s
    simp only [one_mul] at this
    exact this
  have hl1 : ∀ s, fctThetaD (v1 StripKernelChoice.star K4 c τ₁) s =
      fctThetaD (v1Base StripKernelChoice.star c τ₁) s + K4 * fctThetaD (v1Marg c τ₁) s := fun s => by
    have := fctThetaD_linear hcd_b1 hcs_b1 hcd_m1 hcs_m1 1 K4 s
    simp only [one_mul] at this
    exact this
  have hltot : ∀ s, fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁) s =
      fctThetaD (v0 StripKernelChoice.star K4 τ₁) s + fctThetaD (v1 StripKernelChoice.star K4 c τ₁) s +
        fctThetaD (vAlpha α τ₁) s := fun s => by
    have l0 := fctThetaD_linear hcd_v0 hcs_v0 hcd_v1 hcs_v1 1 1 s
    have l0' := fctThetaD_linear (hcd_v0.add hcd_v1) (hcs_v0.add hcs_v1) hcd_a hcs_a 1 1 s
    simp only [one_mul] at l0 l0'
    change fctThetaD (fun u => v0 StripKernelChoice.star K4 τ₁ u + v1 StripKernelChoice.star K4 c τ₁ u +
      vAlpha α τ₁ u) s = _
    rw [l0', l0]
  have hle_top : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hcdAt : ∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiffAt ℝ k f t := fun hf => hf.contDiffAt.of_le hle_top
  have hr0 : 0 < (t ^ k)⁻¹ := by positivity
  have hP0 : 0 ≤ τ₁ ^ 2 * (t ^ k)⁻¹ := by positivity
  rcases le_or_gt t (12 * τ₁) with hle | hgt
  · -- inner region
    have hfun5 : fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁) =
        ((fctThetaD (v0Base StripKernelChoice.star τ₁) + fun s => K4 * fctThetaD (v0Marg τ₁) s) +
          (fctThetaD (v1Base StripKernelChoice.star c τ₁) + fun s => K4 * fctThetaD (v1Marg c τ₁) s)) +
          fctThetaD (vAlpha α τ₁) := by
      funext s
      simp only [Pi.add_apply]
      rw [hltot s, hl0 s, hl1 s]
    obtain ⟨hb0, hm0, ha, hb1, hm1⟩ := hth_in k t (by rwa [abs_of_pos ht])
    have hmin : min (1 : ℝ) ((|t| / τ₁) ^ (11 - k)) ≤ 1 := min_le_left _ _
    have cb0 := hcdAt hth_b0
    have cm0 : ContDiffAt ℝ k (fun s => K4 * fctThetaD (v0Marg τ₁) s) t := hcdAt (contDiff_const.mul hth_m0)
    have cb1 := hcdAt hth_b1
    have cm1 : ContDiffAt ℝ k (fun s => K4 * fctThetaD (v1Marg c τ₁) s) t := hcdAt (contDiff_const.mul hth_m1)
    have ca := hcdAt hth_a
    have c0 : ContDiffAt ℝ k (fctThetaD (v0Base StripKernelChoice.star τ₁) + fun s => K4 * fctThetaD (v0Marg τ₁) s) t :=
      cb0.add cm0
    have c1 : ContDiffAt ℝ k (fctThetaD (v1Base StripKernelChoice.star c τ₁) + fun s => K4 * fctThetaD (v1Marg c τ₁) s) t :=
      cb1.add cm1
    have c01 : ContDiffAt ℝ k ((fctThetaD (v0Base StripKernelChoice.star τ₁) + fun s => K4 * fctThetaD (v0Marg τ₁) s) +
        (fctThetaD (v1Base StripKernelChoice.star c τ₁) + fun s => K4 * fctThetaD (v1Marg c τ₁) s)) t := c0.add c1
    rw [hfun5, iteratedDeriv_add c01 ca, iteratedDeriv_add c0 c1, iteratedDeriv_add cb0 cm0,
      iteratedDeriv_add cb1 cm1, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    set T : ℝ := τ₁ ^ ((2 : ℤ) - k) with hT
    have hT0 : 0 < T := zpow_pos hτ₁ _
    have h4 : τ₁ ^ ((4 : ℤ) - k) = τ₁ ^ 2 * T := by
      rw [hT, show ((4 : ℤ) - k) = (2 : ℤ) + ((2 : ℤ) - k) by ring, zpow_add₀ hτ₁.ne']
      norm_num
    have hm1' : τ₁ ^ ((-1 : ℤ) - k) = τ₁ ^ (-3 : ℤ) * T := by
      rw [hT, show ((-1 : ℤ) - k) = (-3 : ℤ) + ((2 : ℤ) - k) by ring, zpow_add₀ hτ₁.ne']
    have hm1'' : τ₁ ^ ((1 : ℤ) - k) = τ₁ ^ (-1 : ℤ) * T := by
      rw [hT, show ((1 : ℤ) - k) = (-1 : ℤ) + ((2 : ℤ) - k) by ring, zpow_add₀ hτ₁.ne']
    have hτ3 : τ₁ ^ (-3 : ℤ) = (τ₁ ^ 3)⁻¹ := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    have hτ1 : τ₁ ^ (-1 : ℤ) = τ₁⁻¹ := zpow_neg_one τ₁
    have t0 : |iteratedDeriv k (fctThetaD (v0Base StripKernelChoice.star τ₁)) t| ≤ Cth0b k * T := by
      refine hb0.trans ?_
      calc Cth0b k * T * min (1 : ℝ) ((|t| / τ₁) ^ (11 - k)) ≤ Cth0b k * T * 1 :=
            mul_le_mul_of_nonneg_left hmin (mul_nonneg (hCth k).1 hT0.le)
        _ = _ := mul_one _
    have t1 : K4 * |iteratedDeriv k (fctThetaD (v0Marg τ₁)) t| ≤ Cth0m k * T := by
      have := mul_le_mul_of_nonneg_left (hm0.trans (mul_le_of_le_one_right
        (mul_nonneg (hCth k).2.1 (zpow_nonneg hτ₁.le _)) hmin)) hK4nn
      refine this.trans ?_
      rw [h4]
      calc K4 * (Cth0m k * (τ₁ ^ 2 * T)) = Cth0m k * (K4 * τ₁ ^ 2) * T := by ring
        _ ≤ Cth0m k * 1 * T := by
            refine mul_le_mul_of_nonneg_right ?_ hT0.le
            exact mul_le_mul_of_nonneg_left hK4τ (hCth k).2.1
        _ = _ := by ring
    have t2 : |iteratedDeriv k (fctThetaD (v1Base StripKernelChoice.star c τ₁)) t| ≤ Cth1b k * T := by
      refine hb1.trans ?_
      have hmn : Cth1b k * c⁻¹ * τ₁ ^ ((-1 : ℤ) - k) * min (1 : ℝ) ((|t| / τ₁) ^ (11 - k)) ≤
          Cth1b k * c⁻¹ * τ₁ ^ ((-1 : ℤ) - k) := mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (hCth k).2.2.2.1 (inv_nonneg.mpr hc.le)) (zpow_nonneg hτ₁.le _)) hmin
      refine hmn.trans ?_
      rw [hm1', hτ3, hcinv]
      calc Cth1b k * τ₁ ^ 4 * ((τ₁ ^ 3)⁻¹ * T) = Cth1b k * τ₁ * T := by field_simp
        _ ≤ Cth1b k * 1 * T := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ₁1 (hCth k).2.2.2.1) hT0.le
        _ = _ := by ring
    have t3 : K4 * |iteratedDeriv k (fctThetaD (v1Marg c τ₁)) t| ≤ Cth1m k * T := by
      have := mul_le_mul_of_nonneg_left (hm1.trans (mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (hCth k).2.2.2.2 (inv_nonneg.mpr hc.le)) (zpow_nonneg hτ₁.le _)) hmin)) hK4nn
      refine this.trans ?_
      rw [hm1'', hτ1, hcinv]
      calc K4 * (Cth1m k * τ₁ ^ 4 * (τ₁⁻¹ * T)) = Cth1m k * (K4 * τ₁ ^ 2) * τ₁ * T := by field_simp
        _ ≤ Cth1m k * 1 * 1 * T := by
            refine mul_le_mul_of_nonneg_right ?_ hT0.le
            refine mul_le_mul ?_ hτ₁1 hτ₁.le (by have := (hCth k).2.2.2.2; positivity)
            exact mul_le_mul_of_nonneg_left hK4τ (hCth k).2.2.2.2
        _ = _ := by ring
    have t4 : |iteratedDeriv k (fctThetaD (vAlpha α τ₁)) t| ≤ Ctha k * T := by
      refine ha.trans ?_
      have hαle : |α| ≤ 1 := hα.trans (pow_le_one₀ hτ₁.le hτ₁1)
      have hmn : Ctha k * |α| * τ₁ ^ ((2 : ℤ) - k) * min (1 : ℝ) ((|t| / τ₁) ^ (11 - k)) ≤
          Ctha k * |α| * τ₁ ^ ((2 : ℤ) - k) := mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (hCth k).2.2.1 (abs_nonneg _)) (zpow_nonneg hτ₁.le _)) hmin
      refine hmn.trans ?_
      rw [← hT]
      calc Ctha k * |α| * T ≤ Ctha k * 1 * T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαle (hCth k).2.2.1) hT0.le
        _ = _ := by ring
    have a1 := abs_add_le (iteratedDeriv k (fctThetaD (v0Base StripKernelChoice.star τ₁)) t +
      K4 * iteratedDeriv k (fctThetaD (v0Marg τ₁)) t +
        (iteratedDeriv k (fctThetaD (v1Base StripKernelChoice.star c τ₁)) t +
          K4 * iteratedDeriv k (fctThetaD (v1Marg c τ₁)) t))
      (iteratedDeriv k (fctThetaD (vAlpha α τ₁)) t)
    have a2 := abs_add_le (iteratedDeriv k (fctThetaD (v0Base StripKernelChoice.star τ₁)) t +
      K4 * iteratedDeriv k (fctThetaD (v0Marg τ₁)) t)
      (iteratedDeriv k (fctThetaD (v1Base StripKernelChoice.star c τ₁)) t +
          K4 * iteratedDeriv k (fctThetaD (v1Marg c τ₁)) t)
    have a3 := abs_add_le (iteratedDeriv k (fctThetaD (v0Base StripKernelChoice.star τ₁)) t)
      (K4 * iteratedDeriv k (fctThetaD (v0Marg τ₁)) t)
    have a4 := abs_add_le (iteratedDeriv k (fctThetaD (v1Base StripKernelChoice.star c τ₁)) t)
      (K4 * iteratedDeriv k (fctThetaD (v1Marg c τ₁)) t)
    rw [abs_mul, abs_of_nonneg hK4nn] at a3 a4
    have hTle : T ≤ 12 ^ k * (τ₁ ^ 2 * (t ^ k)⁻¹) := by
      rw [hT, show ((2 : ℤ) - k) = (2 : ℤ) + (-(k : ℤ)) by ring, zpow_add₀ hτ₁.ne', zpow_neg, zpow_natCast,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      have hh : τ₁⁻¹ ≤ 12 * t⁻¹ := by
        rw [inv_le_comm₀ hτ₁ (by positivity), mul_inv, inv_inv]
        linarith only [hle]
      have h1 : (τ₁ ^ k)⁻¹ ≤ 12 ^ k * (t ^ k)⁻¹ := by
        rw [← inv_pow, ← inv_pow, ← mul_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hτ₁.le) hh k
      calc τ₁ ^ 2 * (τ₁ ^ k)⁻¹ ≤ τ₁ ^ 2 * (12 ^ k * (t ^ k)⁻¹) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = _ := by ring
    set Sth : ℝ := Cth0b k + Cth0m k + Cth1b k + Cth1m k + Ctha k with hSth
    have hSth0 : 0 ≤ Sth := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hCth k
      rw [hSth]; linarith only [h1, h2, h3, h4, h5]
    have hS : |iteratedDeriv k (fctThetaD (v0Base StripKernelChoice.star τ₁)) t +
        K4 * iteratedDeriv k (fctThetaD (v0Marg τ₁)) t +
        (iteratedDeriv k (fctThetaD (v1Base StripKernelChoice.star c τ₁)) t +
          K4 * iteratedDeriv k (fctThetaD (v1Marg c τ₁)) t) +
        iteratedDeriv k (fctThetaD (vAlpha α τ₁)) t| ≤ Sth * T := by
      rw [hSth]
      linarith only [a1, a2, a3, a4, t0, t1, t2, t3, t4]
    refine hS.trans ?_
    refine (mul_le_mul_of_nonneg_left hTle hSth0).trans ?_
    beta_reduce
    set X : ℝ := 12 ^ k * Sth with hX
    set Y : ℝ := C_tail k * (CL0b + CL0m + CL1b + CL1m + CLa) with hY
    have hX0 : 0 ≤ X := by rw [hX]; positivity
    have hY0 : 0 ≤ Y := by
      obtain ⟨g1, g2, g3, g4, g5⟩ := hCL
      rw [hY]; exact mul_nonneg (hCt k).1 (by linarith only [g1, g2, g3, g4, g5])
    have hdiff : (X + Y) * (1 + K4) * τ₁ ^ 2 * (t ^ k)⁻¹ - Sth * (12 ^ k * (τ₁ ^ 2 * (t ^ k)⁻¹)) =
        (X * K4 + Y * (1 + K4)) * (τ₁ ^ 2 * (t ^ k)⁻¹) := by rw [hX]; ring
    have : 0 ≤ (X * K4 + Y * (1 + K4)) * (τ₁ ^ 2 * (t ^ k)⁻¹) :=
      mul_nonneg (add_nonneg (mul_nonneg hX0 hK4nn) (mul_nonneg hY0 (by linarith only [hK4nn]))) hP0
    linarith only [hdiff, this]
  · -- outer region
    have hfun3 : fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁) =
        (fctThetaD (v0 StripKernelChoice.star K4 τ₁) + fctThetaD (v1 StripKernelChoice.star K4 c τ₁)) +
          fctThetaD (vAlpha α τ₁) := by
      funext s
      simp only [Pi.add_apply]
      exact hltot s
    obtain ⟨h0, h1, h2⟩ := hth_tail k t (by rw [abs_of_pos ht]; exact hgt.le)
    rw [abs_of_pos ht] at h0 h1 h2
    have c0 := hcdAt hth_v0
    have c1 := hcdAt hth_v1
    have ca := hcdAt hth_a
    have c01 : ContDiffAt ℝ k (fctThetaD (v0 StripKernelChoice.star K4 τ₁) +
        fctThetaD (v1 StripKernelChoice.star K4 c τ₁)) t := c0.add c1
    rw [hfun3, iteratedDeriv_add c01 ca, iteratedDeriv_add c0 c1]
    set Q : ℝ := (t ^ k)⁻¹ with hQ
    have hQ0 : 0 < Q := hr0
    have hw : t ^ (-(1 + (k : ℤ))) ≤ (12 * τ₁)⁻¹ * Q := by
      rw [zpow_neg, show (1 + (k : ℤ)) = ((1 + k : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_add, pow_one,
        mul_inv, hQ]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hgt.le) (inv_nonneg.mpr (by positivity))
    have hw0 : 0 ≤ t ^ (-(1 + (k : ℤ))) := zpow_nonneg ht.le _
    have hexp : Real.exp (-(π / 2) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) ht.le)
    have e3 : τ₁ ^ 3 * (12 * τ₁)⁻¹ = τ₁ ^ 2 / 12 := by field_simp
    have e4 : τ₁ ^ 4 * (12 * τ₁)⁻¹ = τ₁ ^ 3 / 12 := by field_simp
    have hαle : |α| ≤ 1 := hα.trans (pow_le_one₀ hτ₁.le hτ₁1)
    obtain ⟨g1, g2, g3, g4, g5⟩ := hCL
    have ha0 := (hCt k).1
    have b0 : |iteratedDeriv k (fctThetaD (v0 StripKernelChoice.star K4 τ₁)) t| ≤
        C_tail k * (CL0b + K4 * CL0m) * (τ₁ ^ 2 / 12) * Q := by
      refine h0.trans ?_
      have hnn : 0 ≤ C_tail k * (CL0b + K4 * CL0m) * τ₁ ^ 3 := by positivity
      calc C_tail k * (CL0b + K4 * CL0m) * τ₁ ^ 3 * t ^ (-(1 + (k : ℤ))) * Real.exp (-(π / 2) * t)
          ≤ C_tail k * (CL0b + K4 * CL0m) * τ₁ ^ 3 * t ^ (-(1 + (k : ℤ))) * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ C_tail k * (CL0b + K4 * CL0m) * τ₁ ^ 3 * ((12 * τ₁)⁻¹ * Q) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hw hnn
        _ = C_tail k * (CL0b + K4 * CL0m) * (τ₁ ^ 3 * (12 * τ₁)⁻¹) * Q := by ring
        _ = _ := by rw [e3]
    have b1 : |iteratedDeriv k (fctThetaD (v1 StripKernelChoice.star K4 c τ₁)) t| ≤
        C_tail k * (CL1b + K4 * CL1m) * (τ₁ ^ 3 / 12) * Q := by
      refine h1.trans ?_
      rw [hcinv]
      have hnn : 0 ≤ C_tail k * (CL1b + K4 * CL1m) * τ₁ ^ 4 := by positivity
      calc C_tail k * (CL1b + K4 * CL1m) * τ₁ ^ 4 * t ^ (-(1 + (k : ℤ))) * Real.exp (-(π / 2) * t)
          ≤ C_tail k * (CL1b + K4 * CL1m) * τ₁ ^ 4 * t ^ (-(1 + (k : ℤ))) * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ C_tail k * (CL1b + K4 * CL1m) * τ₁ ^ 4 * ((12 * τ₁)⁻¹ * Q) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hw hnn
        _ = C_tail k * (CL1b + K4 * CL1m) * (τ₁ ^ 4 * (12 * τ₁)⁻¹) * Q := by ring
        _ = _ := by rw [e4]
    have b2 : |iteratedDeriv k (fctThetaD (vAlpha α τ₁)) t| ≤ C_tail k * CLa * (τ₁ ^ 2 / 12) * Q := by
      refine h2.trans ?_
      have hnn : 0 ≤ C_tail k * CLa * |α| * τ₁ ^ 3 := by positivity
      calc C_tail k * CLa * |α| * τ₁ ^ 3 * t ^ (-(1 + (k : ℤ))) * Real.exp (-(π / 2) * t)
          ≤ C_tail k * CLa * |α| * τ₁ ^ 3 * t ^ (-(1 + (k : ℤ))) * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ C_tail k * CLa * |α| * τ₁ ^ 3 * ((12 * τ₁)⁻¹ * Q) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hw hnn
        _ = C_tail k * CLa * |α| * (τ₁ ^ 3 * (12 * τ₁)⁻¹) * Q := by ring
        _ = C_tail k * CLa * |α| * (τ₁ ^ 2 / 12) * Q := by rw [e3]
        _ ≤ C_tail k * CLa * 1 * (τ₁ ^ 2 / 12) * Q := by
            have : 0 ≤ C_tail k * CLa := mul_nonneg ha0 g3
            have h5 : C_tail k * CLa * |α| ≤ C_tail k * CLa * 1 := mul_le_mul_of_nonneg_left hαle this
            have h6 : 0 ≤ τ₁ ^ 2 / 12 * Q := by positivity
            nlinarith only [h5, h6]
        _ = _ := by ring
    have a1 := abs_add_le (iteratedDeriv k (fctThetaD (v0 StripKernelChoice.star K4 τ₁)) t +
      iteratedDeriv k (fctThetaD (v1 StripKernelChoice.star K4 c τ₁)) t)
      (iteratedDeriv k (fctThetaD (vAlpha α τ₁)) t)
    have a2 := abs_add_le (iteratedDeriv k (fctThetaD (v0 StripKernelChoice.star K4 τ₁)) t)
      (iteratedDeriv k (fctThetaD (v1 StripKernelChoice.star K4 c τ₁)) t)
    beta_reduce
    set SL : ℝ := CL0b + CL0m + CL1b + CL1m + CLa with hSL
    have hSL0 : 0 ≤ SL := by rw [hSL]; linarith only [g1, g2, g3, g4, g5]
    set X : ℝ := 12 ^ k * (Cth0b k + Cth0m k + Cth1b k + Cth1m k + Ctha k) with hX
    have hX0 : 0 ≤ X := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hCth k
      rw [hX]; have : 0 ≤ Cth0b k + Cth0m k + Cth1b k + Cth1m k + Ctha k := by linarith only [h1, h2, h3, h4, h5]
      positivity
    have hτ2Q : 0 ≤ τ₁ ^ 2 * Q := by positivity
    have hτ3le : τ₁ ^ 3 ≤ τ₁ ^ 2 := pow_le_pow_of_le_one hτ₁.le hτ₁1 (by norm_num)
    -- sum of the three bounds
    have key : (CL0b + K4 * CL0m) + (CL1b + K4 * CL1m) + CLa ≤ (1 + K4) * SL := by
      have hexp : (1 + K4) * SL = (CL0b + CL0m + CL1b + CL1m + CLa) +
          (K4 * CL0b + K4 * CL0m + K4 * CL1b + K4 * CL1m + K4 * CLa) := by rw [hSL]; ring
      have k1 := mul_nonneg hK4nn g1
      have k2 := mul_nonneg hK4nn g2
      have k3 := mul_nonneg hK4nn g3
      have k4 := mul_nonneg hK4nn g4
      have k5 := mul_nonneg hK4nn g5
      linarith only [hexp, k1, k2, k3, k4, k5, g1, g2, g3, g4, g5]
    have hq0 : 0 ≤ C_tail k * (τ₁ ^ 2 * Q) := mul_nonneg ha0 hτ2Q
    have h3' : C_tail k * (CL1b + K4 * CL1m) * (τ₁ ^ 3 / 12) * Q ≤
        C_tail k * (CL1b + K4 * CL1m) * (τ₁ ^ 2 / 12) * Q := by
      have hq : 0 ≤ C_tail k * (CL1b + K4 * CL1m) := mul_nonneg ha0 (by positivity)
      have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hτ3le (by norm_num : (0 : ℝ) ≤ 12)) hq
      exact mul_le_mul_of_nonneg_right this hQ0.le
    have e : C_tail k * (CL0b + K4 * CL0m) * (τ₁ ^ 2 / 12) * Q +
        C_tail k * (CL1b + K4 * CL1m) * (τ₁ ^ 2 / 12) * Q + C_tail k * CLa * (τ₁ ^ 2 / 12) * Q =
        (C_tail k * (τ₁ ^ 2 * Q)) * (((CL0b + K4 * CL0m) + (CL1b + K4 * CL1m) + CLa) / 12) := by ring
    have hsum : C_tail k * (CL0b + K4 * CL0m) * (τ₁ ^ 2 / 12) * Q +
        C_tail k * (CL1b + K4 * CL1m) * (τ₁ ^ 3 / 12) * Q + C_tail k * CLa * (τ₁ ^ 2 / 12) * Q ≤
        C_tail k * SL * (1 + K4) * τ₁ ^ 2 * Q := by
      calc _ ≤ C_tail k * (CL0b + K4 * CL0m) * (τ₁ ^ 2 / 12) * Q +
            C_tail k * (CL1b + K4 * CL1m) * (τ₁ ^ 2 / 12) * Q + C_tail k * CLa * (τ₁ ^ 2 / 12) * Q := by
            linarith only [h3']
        _ = _ := e
        _ ≤ (C_tail k * (τ₁ ^ 2 * Q)) * ((1 + K4) * SL) := by
            refine mul_le_mul_of_nonneg_left ?_ hq0
            have hn : 0 ≤ (1 + K4) * SL := mul_nonneg (by linarith only [hK4nn]) hSL0
            linarith only [key, hn]
        _ = C_tail k * SL * (1 + K4) * τ₁ ^ 2 * Q := by ring
    have hfin : C_tail k * SL * (1 + K4) * τ₁ ^ 2 * Q ≤ (X + C_tail k * SL) * (1 + K4) * τ₁ ^ 2 * Q := by
      have h0 : 0 ≤ X * ((1 + K4) * τ₁ ^ 2 * Q) := mul_nonneg hX0 (by positivity)
      have h1 : (X + C_tail k * SL) * (1 + K4) * τ₁ ^ 2 * Q =
          C_tail k * SL * (1 + K4) * τ₁ ^ 2 * Q + X * ((1 + K4) * τ₁ ^ 2 * Q) := by ring
      linarith only [h0, h1]
    linarith only [a1, a2, b0, b1, b2, hsum, hfin]

/-- info: 'FormalResearch.SignUncertainty.thetaD_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thetaD_sharp

/-- **`c⁻¹ ϑ_D` in the saddle-zone form:** `c⁻¹ |ϑ_D^{(k)}(t)| ≤ M_k (1+K₄) τ₁⁶ t^{-k}` for all `t > 0`. -/
lemma thetaD_sharp_cinv : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ {K4 c α : ℝ}, 1 ≤ K4 → 0 < c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
    ∀ k : ℕ, ∀ t : ℝ, 0 < t →
      c⁻¹ * |iteratedDeriv k (fctThetaD (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))))) t| ≤
        M k * (1 + K4) * (c ^ (-(1 / 4 : ℝ))) ^ 6 * (t ^ k)⁻¹ := by
  obtain ⟨M, hM0, hM⟩ := thetaD_sharp
  refine ⟨M, hM0, fun {K4 c α} hK4 hc hτD hK4τ hα k t ht => ?_⟩
  have h := hM hK4 hc hτD hK4τ hα k t ht
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc _
  have hcτ : τ₁ ^ 4 * c = 1 := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num [Real.rpow_neg_one]
    exact inv_mul_cancel₀ hc.ne'
  have hcinv : c⁻¹ = τ₁ ^ 4 := (eq_inv_of_mul_eq_one_left hcτ).symm
  rw [hcinv]
  calc τ₁ ^ 4 * |iteratedDeriv k (fctThetaD (vTotal StripKernelChoice.star K4 c α τ₁)) t|
      ≤ τ₁ ^ 4 * (M k * (1 + K4) * τ₁ ^ 2 * (t ^ k)⁻¹) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = M k * (1 + K4) * τ₁ ^ 6 * (t ^ k)⁻¹ := by ring

/-- info: 'FormalResearch.SignUncertainty.thetaD_sharp_cinv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thetaD_sharp_cinv

end FormalResearch.SignUncertainty
