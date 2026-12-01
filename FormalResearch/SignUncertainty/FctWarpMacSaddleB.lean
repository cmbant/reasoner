/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacSaddleGen
public import FormalResearch.SignUncertainty.FctWarpMacAmpC
public import FormalResearch.SignUncertainty.FctWarpMacAmpD
public import FormalResearch.SignUncertainty.FctPhysicalBudgetConcrete

/-!
# Macroscopic band `fct:warp-asymp` (3): the saddle piece of the half-line integral (regime A)

`saddle_piece_A`: for `c^{-1/4} ≤ s ≤ s_A` (small absolute constant) and `L = R̃(s)` (`R̃ = farRt`, the effective dispersion), the saddle piece
`∫₀^∞ ρ(τ) e^{i(cΦ_L - π/4)} a(τ) dτ`, `ρ(τ) = saddleCut(τ/s)`, `a = concreteEdgeAmp`, has modulus at most
`s E(s) |1 + ζ(s)| √(2π/μ) (1 - 5/(2μ²) + K(η/L + θ_G)/μ² + K'/μ⁴ + K'' θ_W/μ)`,
`μ = c s² R̃'(s) ≥ π² c s³/16`, `η = s⁴ + (1+K₄)(τ₁⁴ + τ₁⁶/s)`, `θ_G = s² + τ₁² + c⁻¹`, `θ_W = (K_L + 1) s⁶`, `τ₁ = c^{-1/4}`.  Also exported: the cutoff `ρ`
(smooth, `ρ = 1` on `|τ - s| ≤ w₁ s`, `ρ = 0` for `|τ - s| > s/8`, `|ρ^{(j)}| ≤ Kρ_j s^{-j}`) for the partition of unity, and `π² s²/24 ≤ L ≤ π² s²/8`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

set_option maxHeartbeats 3200000 in
theorem saddle_piece_A (K4 KL θ0 : ℝ) (hK4 : 1 ≤ K4) (hKL : 0 ≤ KL) (hθ0 : 0 < θ0) :
    ∃ (sA c₀ w₁ K K' K'' : ℝ) (Kρ : ℕ → ℝ), 0 < sA ∧ sA ≤ 1 / 10 ∧ 16 ≤ c₀ ∧ 0 < w₁ ∧ 0 ≤ K ∧ 0 ≤ K' ∧ 0 ≤ K'' ∧
      (∀ j, 0 ≤ Kρ j) ∧
      ∀ {ε c α L1 s : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) → c ^ (-(1 / 4 : ℝ)) ≤ s → s ≤ sA →
        π ^ 2 * s ^ 2 / 24 ≤ farRt StripKernelChoice.star K4 ε c α s ∧ farRt StripKernelChoice.star K4 ε c α s ≤ π ^ 2 * s ^ 2 / 8 ∧
        |farRt StripKernelChoice.star K4 ε c α s - π ^ 2 * s ^ 2 / 12| ≤ θ0 * s ^ 2 ∧
        ∃ (ρ : ℝ → ℝ) (μ : ℝ), ContDiff ℝ ∞ ρ ∧ (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) ∧ (∀ τ, s / 8 < |τ - s| → ρ τ = 0) ∧
          (∀ τ, |τ - s| ≤ w₁ * s → ρ τ = 1) ∧ (∀ j : ℕ, ∀ τ : ℝ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) ∧
          μ = c * s ^ 2 * deriv (farRt StripKernelChoice.star K4 ε c α) s ∧ π ^ 2 * c * s ^ 3 / 16 ≤ μ ∧
          ‖∫ τ in Ioi (0 : ℝ), ((ρ τ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.star K4 ε c τ (L1, α) +
                (farRt StripKernelChoice.star K4 ε c α s - L1) * τ) - π / 4 : ℝ) : ℂ)) * concreteEdgeAmpK StripKernelChoice.star K4 c L1 α τ)‖ ≤
            s * ampE K4 c α s * ‖1 + zetaM c L1 s‖ * Real.sqrt (2 * π / μ) *
              (1 - 5 / (2 * μ ^ 2) +
                K * ((s ^ 4 + (1 + K4) * ((c ^ (-(1 / 4 : ℝ))) ^ 4 + (c ^ (-(1 / 4 : ℝ))) ^ 6 / s)) /
                    farRt StripKernelChoice.star K4 ε c α s + (s ^ 2 + (c ^ (-(1 / 4 : ℝ))) ^ 2 + c⁻¹)) / μ ^ 2 +
                K' / μ ^ 4 + K'' * ((KL + 1) * s ^ 6) / μ) := by
  obtain ⟨A, cA, hA0, hcA, hψ⟩ := ampPsi_dev
  obtain ⟨Az, cz, hAz0, hcz, hζ⟩ := zetaM_dev
  obtain ⟨sG, cG, w₁, K, K', K'', Kρ, hsG0, hsG1, hcG, hw₁, hK0, hK'0, hK''0, hKρ0, hgen⟩ :=
    saddle_piece_gen StripKernelChoice.star K4 θ0 hK4 hθ0 A Az hA0 hAz0
  have hτD0 : 0 < (fct_comp_D_part1 StripKernelChoice.star).choose := (fct_comp_D_part1 StripKernelChoice.star).choose_spec.1
  obtain ⟨M1, -, hM1⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ)) (η := (fct_comp_D_part1 StripKernelChoice.star).choose)
    (by norm_num) hτD0
  obtain ⟨M2, -, hM2⟩ := FctSym.exists_rpow_neg_le (p := (1 / 2 : ℝ)) (η := 1 / K4) (by norm_num)
    (by have : 0 < K4 := by linarith only [hK4]
        positivity)
  set sB : ℝ := min sG (1 / (2 * ((KL + 1) * Az 0 + 1))) with hsB
  have hAzK : 0 ≤ (KL + 1) * Az 0 := mul_nonneg (by linarith only [hKL]) (hAz0 0)
  have hsB0 : 0 < sB := lt_min hsG0 (by positivity)
  refine ⟨sB, max (max cG cA) (max cz (max M1 M2)), w₁, K, K', K'', Kρ, hsB0, (min_le_left _ _).trans hsG1,
    hcG.trans ((le_max_left _ _).trans (le_max_left _ _)), hw₁, hK0, hK'0, hK''0, hKρ0, ?_⟩
  intro ε c α L1 s hε hc hα hL1 hτs hs
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcGc, hcAc⟩, hczc, hM1c, hM2c⟩ := hc
  have hc0 : 0 < c := by linarith only [hcG, hcGc]
  have hτ₁0 : 0 < c ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hs0 : 0 < s := lt_of_lt_of_le hτ₁0 hτs
  have hsG : s ≤ sG := hs.trans (min_le_left _ _)
  have hs10 : s ≤ 1 / 10 := hsG.trans hsG1
  have hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose := hM1 c hM1c
  have hK4τ : K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 := by
    have h := hM2 c hM2c
    have hτ2 : (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [hτ2]
    have hK40 : 0 < K4 := by linarith only [hK4]
    rw [le_div_iff₀ hK40] at h
    linarith only [h]
  obtain ⟨h1, h2, h3, ρ, μ, hρcd, hρ01, hρ0, hρ1, hρd, hμ, hμl, hamp⟩ :=
    hgen hε hcGc hα (by linarith only [hτs, hs0]) hsG (L1 := L1)
  obtain ⟨hψcd, hψb⟩ := hψ hK4 hcAc hτD hK4τ hα hs0 hs10
  obtain ⟨hζcd, hζb⟩ := hζ hczc hKL hL1 hs0 hs10
  have hθW : 0 < (KL + 1) * s ^ 6 := by positivity
  have hθWA : (KL + 1) * s ^ 6 * Az 0 ≤ 1 / 2 := by
    have hs6 : s ^ 6 ≤ s := pow_le_of_le_one hs0.le (by linarith only [hs10]) (by norm_num)
    have hsB' : s ≤ 1 / (2 * ((KL + 1) * Az 0 + 1)) := hs.trans (min_le_right _ _)
    have hden : 0 < 2 * ((KL + 1) * Az 0 + 1) := by positivity
    rw [le_div_iff₀ hden] at hsB'
    calc (KL + 1) * s ^ 6 * Az 0 = ((KL + 1) * Az 0) * s ^ 6 := by ring
      _ ≤ ((KL + 1) * Az 0) * s := mul_le_mul_of_nonneg_left hs6 hAzK
      _ ≤ 1 / 2 := by nlinarith only [hsB', hAzK]
  have hζb' : ∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4),
      ‖iteratedDeriv j (zetaM c L1) t‖ ≤ (KL + 1) * s ^ 6 * Az j * (s ^ j)⁻¹ := by
    intro j t ht
    refine (hζb j t ht).trans ?_
    have h1 : KL * s ^ 6 ≤ (KL + 1) * s ^ 6 := by nlinarith only [pow_pos hs0 6]
    have h2 : 0 ≤ Az j * (s ^ j)⁻¹ := mul_nonneg (hAz0 j) (inv_nonneg.mpr (pow_pos hs0 j).le)
    calc KL * s ^ 6 * Az j * (s ^ j)⁻¹ = (KL * s ^ 6) * (Az j * (s ^ j)⁻¹) := by ring
      _ ≤ ((KL + 1) * s ^ 6) * (Az j * (s ^ j)⁻¹) := mul_le_mul_of_nonneg_right h1 h2
      _ = (KL + 1) * s ^ 6 * Az j * (s ^ j)⁻¹ := by ring
  refine ⟨h1, h2, h3, ρ, μ, hρcd, hρ01, hρ0, hρ1, hρd, hμ, hμl, ?_⟩
  have := hamp (π ^ 2 / 12) ((KL + 1) * s ^ 6) (ampPsi K4 c α) (zetaM c L1)
    (concreteEdgeAmpK StripKernelChoice.star K4 c L1 α) (by positivity) hθW hθWA hψcd hψb hζcd hζb'
    (fun t ht => edgeAmp_eq ht.1 ht.2)
  exact this

/-- info: 'FormalResearch.SignUncertainty.saddle_piece_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_piece_A

end FormalResearch.SignUncertainty
