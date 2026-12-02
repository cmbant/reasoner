/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctDcomp
public import FormalResearch.SignUncertainty.FctCompDPart2a

/-!
# Quadratic vanishing of `D^{(kind)}_{τ₁} - 1` at `0` and `1` (`fct:comp-D`, `fct:ce-band`)

`‖D_{τ₁}(ζ) - 1‖ ≤ M ‖ζ‖²` and `≤ M ‖1-ζ‖²` on the closed strip, uniformly for large `c`: from `g_D(0) = g_D'(0) = 0`
(the first odd moment of `v` is zero, `fct_comp_D_part1`) and `‖g_D''‖ ≤ B_2` on the closed strip (`stripCompGExt_quad_bound`).
Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctMoment

/-- `‖D_{τ₁}^{(kind)}(ζ) - 1‖ ≤ M ‖ζ‖²` and `≤ M ‖1 - ζ‖²` on the closed strip (`fct:comp-D`: `g_D(0) = g_D'(0) = 0`, `‖g_D''‖ ≤ C`). -/
theorem fctDcomp_quadK (kind : StripKernelChoice) {K4 : ℝ} (hK4 : 1 ≤ K4) {alpha : ℝ → ℝ → ℝ}
    (hα : ∃ Kα c₀ : ℝ, ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c → |alpha ε c| ≤ Kα * c ^ (-(2 / 3 : ℝ))) :
    ∃ (M : ℝ) (c₀ : ℝ), ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c → ∀ ζ ∈ closedStrip,
      ‖fctDcompK kind K4 alpha ε c ζ - 1‖ ≤ M * ‖ζ‖ ^ 2 ∧ ‖fctDcompK kind K4 alpha ε c ζ - 1‖ ≤ M * ‖1 - ζ‖ ^ 2 := by
  obtain ⟨Kα, cα, hαb⟩ := hα
  obtain ⟨τ₀, hτ₀, -, Cv0b, Cv0m, Cva, Cv1b, Cv1m, Cth0b, Cth0m, Ctha, Cth1b, Cth1m, CL0b, CL0m, CLa, CL1b, CL1m,
    Ctail, Cint, -, -, -, -, hmain⟩ := fct_comp_D_part1 kind
  set B : ℕ → ℝ := fun r => |(Cv0b r + K4 * Cv0m r + Cv1b r + K4 * Cv1m r + Cva r) +
    max (Cth0b r + K4 * Cth0m r + Cth1b r + K4 * Cth1m r + Ctha r)
      (Ctail r * ((CL0b + K4 * CL0m) + (CL1b + K4 * CL1m) + CLa) * (12 : ℝ) ^ (-(1 + (r : ℤ))))| with hB
  refine ⟨Real.exp (B 0) * (B 2 / 2), max (max cα (τ₀⁻¹ ^ 4)) (max (|Kα| + 1) 1 ^ 6), fun ε c hε hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcα, hcτ⟩, hcK⟩ := hc
  have h1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ max (|Kα| + 1) 1 ^ 6 := one_le_pow₀ (le_max_right _ _)
    linarith
  have hcpos : 0 < c := by linarith
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hτ₁pos : 0 < τ₁ := Real.rpow_pos_of_pos hcpos _
  have hτ₁4 : τ₁ ^ 4 = c⁻¹ := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hcpos.le]
    norm_num [Real.rpow_neg_one]
  have hτ₁4c : τ₁ ^ 4 * c = 1 := by rw [hτ₁4]; field_simp
  have hτ₁2 : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hcpos.le]; norm_num
  have hτ₁le1 : τ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hτle : τ₁ ≤ τ₀ := by
    have h4 : τ₀⁻¹ ^ 4 ≤ c := hcτ
    have hτ₀4 : 0 < τ₀⁻¹ ^ 4 := by positivity
    have : τ₁ ^ 4 ≤ τ₀ ^ 4 := by
      rw [hτ₁4]
      have := inv_anti₀ hτ₀4 h4
      simpa [inv_pow] using this
    exact le_of_pow_le_pow_left₀ (by norm_num) hτ₀.le this
  have hαle : |alpha ε c| ≤ τ₁ ^ 2 := by
    refine (hαb ε c hε hcα).trans ?_
    have h6 : (|Kα| + 1) ≤ c ^ (1 / 6 : ℝ) := by
      have hK : (|Kα| + 1) ^ 6 ≤ c := by
        have : max (|Kα| + 1) 1 ^ 6 ≤ c := hcK
        exact le_trans (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 6) this
      have := Real.rpow_le_rpow (by positivity) hK (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this |> fun h => by
        simpa using h
    have hsplit : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 6 : ℝ)) := by
      rw [← Real.rpow_add hcpos]; norm_num
    have hinv : Kα * c ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have hpos : 0 < c ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hcpos _
      have : c ^ (-(1 / 6 : ℝ)) = (c ^ (1 / 6 : ℝ))⁻¹ := Real.rpow_neg hcpos.le _
      rw [this, ← div_eq_mul_inv, div_le_one hpos]
      linarith [le_abs_self Kα]
    rw [hτ₁2, hsplit, ← mul_assoc, mul_comm Kα, mul_assoc]
    have hp : 0 ≤ c ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos hcpos _).le
    nlinarith
  have hbound := hmain (K4 := K4) (c := c) (α := alpha ε c) (τ₁ := τ₁) hK4 hcpos hτ₁pos hτle hτ₁4c hαle
  obtain ⟨⟨-, -, -, -, -, hvcd⟩, ⟨-, -, -, -, -, hveven⟩, ⟨-, -, -, -, -, hv0⟩, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hvcs⟩,
    hmom, -, -, -, -, -, -, hglob, hnorm⟩ := hbound
  have hvcs' : HasCompactSupport (vTotal kind K4 c (alpha ε c) τ₁) := hvcs
  have hθ1 : deriv (fctThetaD (vTotal kind K4 c (alpha ε c) τ₁)) 0 = 0 := by
    have h := (hmom 0 (by norm_num)).2.2.2.2.2.2.2
    simpa [iteratedDeriv_one] using h
  have hτ1' : ∀ r : ℕ, r ≤ 2 → τ₁ ^ ((2 : ℤ) - (r : ℤ)) ≤ 1 := by
    intro r hr
    have : (2 : ℤ) - (r : ℤ) = ((2 - r : ℕ) : ℤ) := by omega
    rw [this, zpow_natCast]
    exact pow_le_one₀ hτ₁pos.le hτ₁le1
  have hbd : ∀ r : ℕ, r ≤ 2 → ∀ ζ ∈ closedStrip,
      ‖(-Complex.I) ^ r * stripCompGExt (iteratedDeriv r (vTotal kind K4 c (alpha ε c) τ₁)) ζ‖ ≤ B r := by
    intro r hr ζ hζ
    have h0 := hglob r ζ hζ
    refine h0.trans ?_
    calc _ ≤ |_| * τ₁ ^ ((2 : ℤ) - r) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |_| * 1 := mul_le_mul_of_nonneg_left (hτ1' r hr) (abs_nonneg _)
      _ = B r := by rw [mul_one]
  have hB0 : ∀ ζ ∈ closedStrip, ‖stripCompGExt (vTotal kind K4 c (alpha ε c) τ₁) ζ‖ ≤ B 0 := by
    intro ζ hζ
    have := hbd 0 (by norm_num) ζ hζ
    simpa using this
  have hB2nn : 0 ≤ B 2 := abs_nonneg _
  have hquad := stripCompGExt_quad_bound hvcd hvcs' hveven hv0 hθ1 hB2nn (hbd 2 le_rfl)
  intro ζ hζ
  have hD : fctDcompK kind K4 alpha ε c ζ = Complex.exp (stripCompGExt (vTotal kind K4 c (alpha ε c) τ₁) ζ) := rfl
  rw [hD]
  have he := norm_cexp_sub_one_le (hB0 ζ hζ)
  have hq := hquad ζ hζ
  have hpos : 0 ≤ Real.exp (B 0) := (Real.exp_pos _).le
  refine ⟨he.trans ?_, he.trans ?_⟩
  · calc _ ≤ Real.exp (B 0) * (B 2 / 2 * ‖ζ‖ ^ 2) := mul_le_mul_of_nonneg_left hq.1 hpos
      _ = _ := by ring
  · calc _ ≤ Real.exp (B 0) * (B 2 / 2 * ‖1 - ζ‖ ^ 2) := mul_le_mul_of_nonneg_left hq.2 hpos
      _ = _ := by ring

/-- info: 'FormalResearch.SignUncertainty.fctDcomp_quadK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctDcomp_quadK

end FormalResearch.SignUncertainty
