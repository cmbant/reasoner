/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatEndDecomp
public import FormalResearch.SignUncertainty.FctHhatEndAlg

/-!
# `ĥ` macroscopic band: the pointwise endpoint expansion to relative order `τ³` (`fct:hhat-mac`)

`hhatEnd_pointwise`: for `0 < τ ≤ c^{-2/5}` (`c ≥ c₀`, `|α| ≤ τ₁²`, `τ₁ = c^{-1/4}`, `K₄τ₁² ≤ 1`), with `u = L - θ₁/c`,
`ζ = (π²/36) c τ³`, `b = b_F + b_S` (`F = Φ̂_c^{CE}(1 - iτ) = 1 + b_F τ² + O(τ³)`, `b_S = hhatBS`) and `Z = 1 - iζ - ζ²/2`:

`‖e^{i(cΦ - π/4)} ĥ-amplitude - (c⁻¹ + iτ)^{-1/2} (Z + bτ²) e^{icuτ}‖ ≤ τ^{-1/2} C ((1+K₄)τ³ + cτ⁵ + c³τ⁹ + τ/c + c^{-1/4}τ²)`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

set_option maxHeartbeats 1600000 in
/-- **Pointwise endpoint expansion for `ĥ` to relative order `τ³`.** -/
lemma hhatEnd_pointwise {M : ℝ} (hM0 : 0 ≤ M) : ∃ C c₀ : ℝ, 0 ≤ C ∧ 10000 ≤ c₀ ∧
    ∀ {K4 c L1 α L bF : ℝ}, 1 ≤ K4 → c₀ ≤ c → c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.ce).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → |bF| ≤ M →
    ∀ τ : ℝ, 0 < τ → τ ≤ c ^ (-(2 / 5 : ℝ)) →
      ‖fctPhiHatAtK StripKernelChoice.ce K4 (-1) c L1 α (1 - (τ : ℂ) * Complex.I) - (1 + ((bF * τ ^ 2 : ℝ) : ℂ))‖ ≤ M * τ ^ 3 →
      ‖Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
            hhatMacAmp K4 c L1 α τ -
          regSqrt (1 / c) τ *
            ((1 - Complex.I * ((π ^ 2 / 36 * c * τ ^ 3 : ℝ) : ℂ) - (((π ^ 2 / 36 * c * τ ^ 3) ^ 2 / 2 : ℝ) : ℂ)) +
              (((bF + hhatBS) * τ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((c * ((L - ctTheta1 (-1) / c) * τ) : ℝ) : ℂ))‖ ≤
        τ ^ (-(1 / 2 : ℝ)) * (C * ((1 + K4) * τ ^ 3 + c * τ ^ 5 + c ^ 3 * τ ^ 9 + τ / c +
          c ^ (-(1 / 4 : ℝ)) * τ ^ 2)) := by
  obtain ⟨MS, hMS0, hMS⟩ := hhatSfun_expansion
  obtain ⟨P, Q, T, cW, hP, hQ0, hT0, hcW, hW⟩ := macW_small StripKernelChoice.ce
  set bS : ℝ := hhatBS with hbS
  obtain ⟨c1, hc1, hc1'⟩ := FctSym.exists_rpow_neg_le (p := 2 / 5) (η := 1 / 9) (by norm_num) (by norm_num)
  obtain ⟨c2, hc2, hc2'⟩ := FctSym.exists_rpow_neg_le (p := 4 / 5) (η := 1 / (2 * (M + |bS| + 1))) (by norm_num) (by positivity)
  obtain ⟨c4, hc4, hc4'⟩ := FctSym.exists_rpow_neg_le (p := 8 / 5) (η := 1 / (2 * (MS + 1))) (by norm_num) (by positivity)
  set C : ℝ := 64 * M + 64 * MS + 128 * T + 3 * M * |bS| + 128 + (128 * Q + 2 * (M + |bS|)) + 64 + 128 + 128 * P with hC
  refine ⟨C, max 10000 (max c1 (max c2 (max cW c4))), by positivity, le_max_left _ _, ?_⟩
  intro K4 c L1 α L bF hK4 hc hτD hK4τ hα hbF τ hτ0 hτc hF
  have hc' := hc
  simp only [max_le_iff] at hc'
  obtain ⟨hc10, hcc1, hcc2, hcc3, hcc4⟩ := hc'
  have hc0 : 0 < c := by linarith only [hc10]
  have hc1l : 1 ≤ c := by linarith only [hc10]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hT19 : c ^ (-(2 / 5 : ℝ)) ≤ 1 / 9 := hc1' c hcc1
  have hτ19 : τ ≤ 1 / 9 := hτc.trans hT19
  have hττ₁ : τ ≤ τ₁ := hτc.trans (Real.rpow_le_rpow_of_exponent_le hc1l (by norm_num))
  have tp := fun n => tau_pow_le hc0 hτ0.le hτc n
  have hτ1 : τ ≤ 1 := by linarith only [hτ19]
  have hτ3 : τ ^ 3 ≤ c ^ (-(6 / 5 : ℝ)) := by have := tp 3; rwa [show (2 * ((3:ℕ):ℝ) / 5) = 6 / 5 by norm_num] at this
  have hτ2 : τ ^ 2 ≤ c ^ (-(4 / 5 : ℝ)) := by have := tp 2; rwa [show (2 * ((2:ℕ):ℝ) / 5) = 4 / 5 by norm_num] at this
  have hτ4 : τ ^ 4 ≤ c ^ (-(8 / 5 : ℝ)) := by have := tp 4; rwa [show (2 * ((4:ℕ):ℝ) / 5) = 8 / 5 by norm_num] at this
  have hK40 : 0 ≤ K4 := by linarith only [hK4]
  have hτ4' : τ < 1 / 4 := by linarith only [hτ19]
  have hτ2τ₁ : τ ≤ 2 * τ₁ := by linarith only [hττ₁, hτ₁0]
  have hτ8 : |τ| < 1 / 8 := by rw [abs_of_pos hτ0]; linarith only [hτ19]
  have hτ5 : τ ^ 5 ≤ c ^ (-(2 : ℝ)) := by have := tp 5; rwa [show (2 * ((5:ℕ):ℝ) / 5) = 2 by norm_num] at this
  set ζ : ℝ := π ^ 2 / 36 * c * τ ^ 3 with hζ
  have hζ0 : 0 ≤ ζ := by positivity
  have hπ : π ^ 2 / 36 ≤ 1 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
  have hζ1 : ζ ≤ 1 := by
    calc ζ = (π ^ 2 / 36) * (c * τ ^ 3) := by rw [hζ]; ring
      _ ≤ 1 * (c * τ ^ 3) := mul_le_mul_of_nonneg_right hπ (by positivity)
      _ ≤ 1 * (c * c ^ (-(6 / 5 : ℝ))) := by
          rw [one_mul, one_mul]; exact mul_le_mul_of_nonneg_left hτ3 hc0.le
      _ ≤ 1 := by
          rw [one_mul, show c * c ^ (-(6 / 5 : ℝ)) = c ^ (1 + -(6 / 5) : ℝ) by
            rw [Real.rpow_add hc0, Real.rpow_one]]
          exact Real.rpow_le_one_of_one_le_of_nonpos hc1l (by norm_num)
  have hF3 : ∀ b : ℝ, |b| ≤ M + |bS| → |b| * τ ^ 2 ≤ 1 / 2 := by
    intro b hb
    have h2 : τ ^ 2 ≤ 1 / (2 * (M + |bS| + 1)) := hτ2.trans (hc2' c hcc2)
    calc |b| * τ ^ 2 ≤ (M + |bS|) * (1 / (2 * (M + |bS| + 1))) := mul_le_mul hb h2 (by positivity) (by positivity)
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
          nlinarith only [abs_nonneg bS, hM0]
  have hbF3 := hF3 bF (by linarith only [abs_nonneg bS, hbF])
  have hbS3 := hF3 bS (by linarith only [hM0])
  have hS4 : MS * τ ^ 4 ≤ 1 / 2 := by
    have h2 : τ ^ 4 ≤ 1 / (2 * (MS + 1)) := hτ4.trans (hc4' c hcc4)
    calc MS * τ ^ 4 ≤ MS * (1 / (2 * (MS + 1))) := mul_le_mul_of_nonneg_left h2 hMS0
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
          nlinarith only [hMS0]
  set S : ℝ := K4 * τ ^ 4 + P * τ₁ * τ ^ 2 + τ / c + Q * c * τ ^ 5 + T * τ ^ 3 with hSdef
  obtain ⟨hrW, hS1⟩ : ‖Complex.exp (macW StripKernelChoice.ce K4 (-1) c α τ) - 1‖ ≤ 2 * S ∧ S ≤ 1 / 2 :=
    hW (ε := -1) hK4 (Or.inr rfl) hcc3 hτD hK4τ hα τ hτ0 hτc
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  rw [hhatEnd_decomp hK4 hc0 hτD hα hτ0 hτ4' hτ2τ₁, ← hζ]
  have hSc : ‖(((hhatSfun τ : ℝ)) : ℂ) - (1 + ((bS * τ ^ 2 : ℝ) : ℂ))‖ ≤ MS * τ ^ 4 := by
    have : (((hhatSfun τ : ℝ)) : ℂ) - (1 + ((bS * τ ^ 2 : ℝ) : ℂ)) = ((hhatSfun τ - 1 - bS * τ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hMS τ hτ8
  have hE : ‖Complex.exp (-(Complex.I * (ζ : ℂ))) - (1 - Complex.I * (ζ : ℂ) - ((ζ ^ 2 / 2 : ℝ) : ℂ))‖ ≤ ζ ^ 3 := by
    refine (exp_neg_I_expand hζ0 hζ1).trans ?_
    have : 0 ≤ ζ ^ 3 := by positivity
    nlinarith only [this]
  have key := hhat_alg (τ := τ) (ζ := ζ) (bF := bF) (bS := bS) (eF := M * τ ^ 3) (eS := MS * τ ^ 4) (ew := 2 * S)
    (F := fctPhiHatAtK StripKernelChoice.ce K4 (-1) c L1 α (1 - (τ : ℂ) * Complex.I))
    (Sc := (((hhatSfun τ : ℝ)) : ℂ)) (E := Complex.exp (-(Complex.I * (ζ : ℂ))))
    (rw := Complex.exp (macW StripKernelChoice.ce K4 (-1) c α τ) - 1) hζ0 hζ1 hbF3 hbS3 hF hSc hE hrW
    (by linarith only [hS4]) (by linarith only [hS1])
  rw [add_sub_cancel] at key
  have hex : ‖Complex.exp (Complex.I * ((c * ((L - ctTheta1 (-1) / c) * τ) : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have e : ∀ r F Sc E W eu Zb : ℂ, r * (F * Sc) * E * W * eu - r * Zb * eu = r * (F * Sc * E * W - Zb) * eu := by
    intros; ring
  rw [e, norm_mul, norm_mul, hex, mul_one]
  have hreg : ‖regSqrt (1 / c) τ‖ ≤ τ ^ (-(1 / 2 : ℝ)) := by
    have := norm_regSqrt_le_abs_rpow (lam := 1 / c) (by positivity) (τ := τ) hτ0.ne'
    rwa [abs_of_pos hτ0] at this
  have hpre : 0 ≤ τ ^ (-(1 / 2 : ℝ)) := by positivity
  -- collect
  have hτ3' : τ ^ 4 ≤ τ ^ 3 := pow_le_pow_of_le_one hτ0.le hτ1 (by norm_num)
  have hζ3 : ζ ^ 3 ≤ c ^ 3 * τ ^ 9 := by
    have hπ0 : 0 ≤ π ^ 2 / 36 := by positivity
    calc ζ ^ 3 = (π ^ 2 / 36) ^ 3 * (c ^ 3 * τ ^ 9) := by rw [hζ]; ring
      _ ≤ 1 * (c ^ 3 * τ ^ 9) := mul_le_mul_of_nonneg_right (pow_le_one₀ hπ0 hπ) (by positivity)
      _ = c ^ 3 * τ ^ 9 := one_mul _
  have hζτ : ζ * τ ^ 2 ≤ c * τ ^ 5 := by
    calc ζ * τ ^ 2 = (π ^ 2 / 36) * (c * τ ^ 5) := by rw [hζ]; ring
      _ ≤ 1 * (c * τ ^ 5) := mul_le_mul_of_nonneg_right hπ (by positivity)
      _ = c * τ ^ 5 := one_mul _
  have hbF' : |bF| ≤ M + |bS| := by linarith only [abs_nonneg bS, hbF]
  have p1 : (|bF| + |bS|) * (2 * ζ * τ ^ 2) ≤ (M + |bS|) * (2 * (c * τ ^ 5)) := by
    refine mul_le_mul (by linarith only [hbF]) (by linarith only [hζτ]) (by positivity) (by positivity)
  have p2 : |bF| * |bS| * τ ^ 4 ≤ M * |bS| * τ ^ 3 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right hbF (abs_nonneg _)) hτ3' (by positivity) (by positivity)
  have p3 : MS * τ ^ 4 ≤ MS * τ ^ 3 := mul_le_mul_of_nonneg_left hτ3' hMS0
  have p4 : K4 * τ ^ 4 ≤ K4 * τ ^ 3 := mul_le_mul_of_nonneg_left hτ3' hK40
  have hY3 := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + K4) (pow_nonneg hτ0.le 3)
  have hY5 : 0 ≤ c * τ ^ 5 := by positivity
  have hY9 : 0 ≤ c ^ 3 * τ ^ 9 := by positivity
  have hYc : 0 ≤ τ / c := by positivity
  have hY2 : 0 ≤ τ₁ * τ ^ 2 := by positivity
  have hX : 64 * (M * τ ^ 3 + MS * τ ^ 4 + ζ ^ 3 + 2 * S) + (|bF| + |bS|) * (2 * ζ * τ ^ 2) + 3 * (|bF| * |bS|) * τ ^ 4 ≤
      C * ((1 + K4) * τ ^ 3 + c * τ ^ 5 + c ^ 3 * τ ^ 9 + τ / c + τ₁ * τ ^ 2) := by
    rw [hSdef, hC]
    have hA3 : 0 ≤ 64 * M + 64 * MS + 128 * T + 3 * M * |bS| := by positivity
    have hQ' : 0 ≤ 128 * Q + 2 * (M + |bS|) := by positivity
    have h5 := mul_nonneg hA3 (pow_nonneg hτ0.le 3)
    have hP' := mul_nonneg hP (mul_nonneg hτ₁0.le (sq_nonneg τ))
    have h6 := mul_nonneg hQ0 hY5
    have h7 := mul_nonneg hM0 hY5
    have h8 := mul_nonneg (abs_nonneg bS) hY5
    have h9 := mul_nonneg hT0 (pow_nonneg hτ0.le 3)
    have h10 := mul_nonneg hMS0 (pow_nonneg hτ0.le 3)
    have h11 := mul_nonneg hK40 (pow_nonneg hτ0.le 3)
    nlinarith only [p1, p2, p3, p4, hζ3, hY3, hY5, hY9, hYc, hY2, h5, hP', h6, h7, h8, h9, h10, h11, hM0, hMS0, hT0,
      hQ0, hP, abs_nonneg bS, pow_nonneg hτ0.le 3, mul_nonneg hM0 (abs_nonneg bS), hτ3']
  exact (mul_le_mul hreg key (norm_nonneg _) hpre).trans (mul_le_mul_of_nonneg_left hX hpre)

/-- info: 'FormalResearch.SignUncertainty.hhatEnd_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatEnd_pointwise

end FormalResearch.SignUncertainty
