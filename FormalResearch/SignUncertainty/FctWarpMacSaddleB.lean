/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacSaddleA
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

/-- Arithmetic: `η = s⁴ + (1+K₄)(τ₁⁴ + τ₁⁶/s) ≤ 2 ε₁ s²`. -/
lemma eta_le_aux {K4 τ₁ s ε₁ : ℝ} (hK4 : 1 ≤ K4) (hτ₁0 : 0 < τ₁) (hτs : τ₁ ≤ s) (hs10 : s ≤ 1 / 10)
    (hs2 : s ^ 2 ≤ ε₁) (hτ₁sq : 2 * (1 + K4) * τ₁ ^ 2 ≤ ε₁) :
    s ^ 4 + (1 + K4) * (τ₁ ^ 4 + τ₁ ^ 6 / s) ≤ 2 * ε₁ * s ^ 2 := by
  have hs0 : 0 < s := lt_of_lt_of_le hτ₁0 hτs
  have hτs2 : τ₁ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hτ₁0.le hτs 2
  have hτs4 : τ₁ ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ hτ₁0.le hτs 4
  have h1 : τ₁ ^ 4 ≤ τ₁ ^ 2 * s ^ 2 := by
    calc τ₁ ^ 4 = τ₁ ^ 2 * τ₁ ^ 2 := by ring
      _ ≤ τ₁ ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left hτs2 (sq_nonneg _)
  have h2 : τ₁ ^ 6 / s ≤ τ₁ ^ 2 * s ^ 2 := by
    rw [div_le_iff₀ hs0]
    have hs1 : s ≤ 1 := by linarith only [hs10]
    have hs4 : s ^ 4 ≤ s ^ 2 * s := by
      have : s ^ 2 ≤ s := by nlinarith only [hs0, hs1]
      calc s ^ 4 = s ^ 2 * s ^ 2 := by ring
        _ ≤ s ^ 2 * s := mul_le_mul_of_nonneg_left this (sq_nonneg _)
    calc τ₁ ^ 6 = τ₁ ^ 2 * τ₁ ^ 4 := by ring
      _ ≤ τ₁ ^ 2 * s ^ 4 := mul_le_mul_of_nonneg_left hτs4 (sq_nonneg _)
      _ ≤ τ₁ ^ 2 * (s ^ 2 * s) := mul_le_mul_of_nonneg_left hs4 (sq_nonneg _)
      _ = τ₁ ^ 2 * s ^ 2 * s := by ring
  have h3 : (1 + K4) * (τ₁ ^ 4 + τ₁ ^ 6 / s) ≤ (1 + K4) * (2 * τ₁ ^ 2 * s ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by linarith only [hK4])
  have h4 : s ^ 4 ≤ ε₁ * s ^ 2 := by
    calc s ^ 4 = s ^ 2 * s ^ 2 := by ring
      _ ≤ ε₁ * s ^ 2 := mul_le_mul_of_nonneg_right hs2 (sq_nonneg _)
  have h5 : (1 + K4) * (2 * τ₁ ^ 2 * s ^ 2) ≤ ε₁ * s ^ 2 := by
    have : (1 + K4) * (2 * τ₁ ^ 2 * s ^ 2) = (2 * (1 + K4) * τ₁ ^ 2) * s ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hτ₁sq (sq_nonneg _)
  linarith only [h3, h4, h5]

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
  obtain ⟨H, cH, hH0, hcH, hHdev⟩ := h_dev_tilde StripKernelChoice.star
  obtain ⟨A, cA, hA0, hcA, hψ⟩ := ampPsi_dev
  obtain ⟨Kg, hKg0, hKg⟩ := deviation_G A hA0
  obtain ⟨Az, cz, hAz0, hcz, hζ⟩ := zetaM_dev
  set Kf : ℕ → ℝ := fun j => H j + 3 * H 0 with hKf
  have hKf0 : ∀ j, 0 ≤ Kf j := fun j => by have := hH0 j; have := hH0 0; positivity
  set Dm : ℕ → ℝ := fun i => 2 * (∏ k ∈ range i, |(-(1 / 2 : ℝ)) - (k : ℝ)|) * (4 / 3) ^ i with hDm
  have hDm0 : ∀ i, 0 ≤ Dm i := fun i => by
    have : 0 ≤ ∏ k ∈ range i, |(-(1 / 2 : ℝ)) - (k : ℝ)| := Finset.prod_nonneg fun k _ => abs_nonneg _
    positivity
  set Dg : ℕ → ℝ := fun j => Dm j + Kg j with hDg
  have hDg0 : ∀ j, 0 ≤ Dg j := fun j => add_nonneg (hDm0 j) (hKg0 j)
  obtain ⟨Kw, hKw0, hW⟩ := deviation_W Az Dg hAz0 hDg0
  obtain ⟨w, χ, K, K', K'', μ₀, Λ, hw0, hK0, hK'0, hK''0, hμ₀, hΛ, hχcd, hχ01, hχ0, hχ1, hw14, ⟨Kρ, hKρ0, hρ⟩,
    hsn⟩ := saddle_normalised Kf Kg Kw hKf0 hKg0
  -- the smallness constant
  have hT0 : 0 ≤ (H 0 + 1) / θ0 := by have := hH0 0; positivity
  set S₀ : ℝ := 1 + H 0 + Kf 1 + Λ + A 0 + (KL + 1) * Az 0 + (H 0 + 1) / θ0 with hS₀
  have hS₀1 : 1 ≤ S₀ := by
    have h1 := hH0 0; have h2 := hKf0 1; have h3 := hA0 0; have h4 := hAz0 0
    have h5 : 0 ≤ (KL + 1) * Az 0 := mul_nonneg (by linarith only [hKL]) h4
    rw [hS₀]; linarith only [hT0, h1, h2, h3, h4, h5, hΛ]
  have hS₀0 : 0 < S₀ := by linarith only [hS₀1]
  set ε₁ : ℝ := 1 / (100 * S₀) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁S : ε₁ * S₀ = 1 / 100 := by rw [hε₁]; field_simp
  have hε₁1 : ε₁ ≤ 1 / 100 := by
    have : ε₁ * 1 ≤ ε₁ * S₀ := mul_le_mul_of_nonneg_left hS₀1 hε₁0.le
    linarith only [this, hε₁S]
  set sA : ℝ := Real.sqrt ε₁ with hsA
  have hsA0 : 0 < sA := Real.sqrt_pos.mpr hε₁0
  have hsA2 : sA ^ 2 = ε₁ := Real.sq_sqrt hε₁0.le
  have hsA10 : sA ≤ 1 / 10 := by
    rw [hsA, Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith⟩
  have hτD0 : 0 < (fct_comp_D_part1 StripKernelChoice.star).choose :=
    (fct_comp_D_part1 StripKernelChoice.star).choose_spec.1
  obtain ⟨M1, -, hM1⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ)) (η := (fct_comp_D_part1 StripKernelChoice.star).choose)
    (by norm_num) hτD0
  obtain ⟨M2, -, hM2⟩ := FctSym.exists_rpow_neg_le (p := (1 / 2 : ℝ)) (η := ε₁ / (2 * (1 + K4))) (by norm_num)
    (by positivity)
  have hμ₀0 : 0 < μ₀ := by linarith only [hμ₀]
  obtain ⟨M3, -, hM3⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ)) (η := π ^ 2 / (16 * μ₀)) (by norm_num)
    (by positivity)
  refine ⟨sA, max (max (max 16 cH) (max cA cz)) (max M1 (max M2 M3)), w / 12, K, K', K'', Kρ, hsA0, hsA10,
    le_trans (le_max_left _ _) (le_max_left _ _) |> fun h => le_trans (le_max_left _ _) h, by positivity, hK0, hK'0, hK''0, hKρ0, ?_⟩
  intro ε c α L1 s hε hc hα hL1 hτs hs
  have hc16 : 16 ≤ c := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hc
  have hcHc : cH ≤ c := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hc
  have hcAc : cA ≤ c := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hc
  have hczc : cz ≤ c := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hc
  have hM1c : M1 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hM2c : M2 ≤ c := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc
  have hM3c : M3 ≤ c := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hc
  have hc0 : 0 < c := by linarith only [hc16]
  have hc1 : 1 ≤ c := by linarith only [hc16]
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁4 : τ₁ ^ 4 = c⁻¹ := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]; norm_num
  have hτ₁2 : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hτD : τ₁ ≤ (fct_comp_D_part1 StripKernelChoice.star).choose := hM1 c hM1c
  have hτ₁sq : 2 * (1 + K4) * τ₁ ^ 2 ≤ ε₁ := by
    have := hM2 c hM2c
    rw [← hτ₁2] at this
    have h1K : 0 < 2 * (1 + K4) := by linarith only [hK4]
    rw [le_div_iff₀ h1K] at this
    linarith only [this]
  have hK4τ : K4 * τ₁ ^ 2 ≤ 1 := by
    have h1 : 0 ≤ τ₁ ^ 2 := sq_nonneg _
    nlinarith only [hτ₁sq, hε₁1, h1, hK4]
  have hs0 : 0 < s := lt_of_lt_of_le hτ₁0 hτs
  have hs10 : s ≤ 1 / 10 := hs.trans hsA10
  have hs2 : s ^ 2 ≤ ε₁ := by rw [← hsA2]; exact pow_le_pow_left₀ hs0.le hs 2
  have hτs2 : τ₁ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hτ₁0.le hτs 2
  have hτs4 : τ₁ ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ hτ₁0.le hτs 4
  -- the size of `η`
  set η : ℝ := s ^ 4 + (1 + K4) * (τ₁ ^ 4 + τ₁ ^ 6 / s) with hη
  have hη0 : 0 ≤ η := by positivity
  have hη_le : η ≤ 2 * ε₁ * s ^ 2 := eta_le_aux hK4 hτ₁0 hτs hs10 hs2 hτ₁sq
  -- the dispersion deviation `h = R̃ - π² t² / 12`
  obtain ⟨hh_cd, hh_b⟩ := hHdev hK4 hε hcHc hτD hK4τ hα hs0 hs10
  set h : ℝ → ℝ := fun t => farRt StripKernelChoice.star K4 ε c α t - π ^ 2 / 12 * t ^ 2 with hh
  have hh_b' : ∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4), |iteratedDeriv j h t| ≤ η * H j * (s ^ j)⁻¹ := hh_b
  set L : ℝ := farRt StripKernelChoice.star K4 ε c α s with hLdef
  have hLh : L = π ^ 2 / 12 * s ^ 2 + h s := by simp only [hh, hLdef]; ring
  have hsI : s ∈ Icc (3 * s / 4) (5 * s / 4) := ⟨by linarith, by linarith⟩
  have hhs : |h s| ≤ η * H 0 := by
    have := hh_b' 0 s hsI
    simpa using this
  have hπ : (9.6 : ℝ) ≤ π ^ 2 := by nlinarith only [Real.pi_gt_d2]
  have hHε : ε₁ * H 0 ≤ 1 / 100 := by
    have h1 : H 0 ≤ S₀ := by
      have h2 := hKf0 1; have h3 := hA0 0
      have h5 : 0 ≤ (KL + 1) * Az 0 := mul_nonneg (by linarith only [hKL]) (hAz0 0)
      rw [hS₀]; linarith only [hT0, h2, h3, h5, hΛ]
    calc ε₁ * H 0 ≤ ε₁ * S₀ := mul_le_mul_of_nonneg_left h1 hε₁0.le
      _ = 1 / 100 := hε₁S
  have hHθ : ε₁ * (H 0 + 1) ≤ θ0 / 100 := by
    have h1 : (H 0 + 1) / θ0 ≤ S₀ := by
      rw [hS₀]; linarith only [hH0 0, hKf0 1, hA0 0, hΛ, mul_nonneg (by linarith only [hKL] : (0 : ℝ) ≤ KL + 1) (hAz0 0)]
    have h2 : H 0 + 1 ≤ θ0 * S₀ := by
      have := mul_le_mul_of_nonneg_left h1 hθ0.le
      rwa [mul_div_cancel₀ _ hθ0.ne'] at this
    calc ε₁ * (H 0 + 1) ≤ ε₁ * (θ0 * S₀) := mul_le_mul_of_nonneg_left h2 hε₁0.le
      _ = θ0 * (ε₁ * S₀) := by ring
      _ = θ0 / 100 := by rw [hε₁S]; ring
  have hhs3 : |h s| ≤ θ0 * s ^ 2 := by
    calc |h s| ≤ η * H 0 := hhs
      _ ≤ (2 * ε₁ * s ^ 2) * H 0 := mul_le_mul_of_nonneg_right hη_le (hH0 0)
      _ = 2 * (ε₁ * H 0) * s ^ 2 := by ring
      _ ≤ 2 * (θ0 / 100) * s ^ 2 := by
          have h1 : ε₁ * H 0 ≤ θ0 / 100 := by nlinarith only [hHθ, hε₁0]
          have := sq_nonneg s
          nlinarith only [h1, this]
      _ ≤ θ0 * s ^ 2 := by have := sq_nonneg s; nlinarith only [this, hθ0]
  have hhs2 : |h s| ≤ s ^ 2 / 50 := by
    calc |h s| ≤ η * H 0 := hhs
      _ ≤ (2 * ε₁ * s ^ 2) * H 0 := mul_le_mul_of_nonneg_right hη_le (hH0 0)
      _ = 2 * (ε₁ * H 0) * s ^ 2 := by ring
      _ ≤ 2 * (1 / 100) * s ^ 2 := by
          have := sq_nonneg s
          nlinarith only [hHε, this]
      _ = s ^ 2 / 50 := by ring
  have hs2p : 0 < s ^ 2 := by positivity
  have hL_lo : π ^ 2 * s ^ 2 / 24 ≤ L := by
    have := (abs_le.mp hhs2).1
    rw [hLh]; nlinarith only [this, hπ, hs2p]
  have hL_hi : L ≤ π ^ 2 * s ^ 2 / 8 := by
    have := (abs_le.mp hhs2).2
    rw [hLh]; nlinarith only [this, hπ, hs2p]
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL_lo
  obtain ⟨F, hFcd, hF1, hFeq, hFb⟩ := deviation_F H hH0 hs0 hL0 hη0 hh_cd hh_b'
  set δF : ℝ := η / L with hδF
  have hδF0 : 0 ≤ δF := by positivity
  have hδF5 : δF ≤ 5 * ε₁ := by
    rw [hδF, div_le_iff₀ hL0]
    calc η ≤ 2 * ε₁ * s ^ 2 := hη_le
      _ ≤ 5 * ε₁ * (π ^ 2 * s ^ 2 / 24) := by
          have : 0 ≤ ε₁ * s ^ 2 := by positivity
          nlinarith only [hπ, this]
      _ ≤ 5 * ε₁ * L := mul_le_mul_of_nonneg_left hL_lo (by positivity)
  -- the real amplitude `G`
  have hτ₁1 : τ₁ ≤ 1 := by linarith only [hτs, hs10]
  obtain ⟨hψcd, hψb⟩ := hψ hK4 hcAc hτD hK4τ hα hs0 hs10
  set θG : ℝ := s ^ 2 + τ₁ ^ 2 + c⁻¹ with hθG
  have hθG0 : 0 ≤ θG := by positivity
  have hcinv : c⁻¹ ≤ ε₁ := by
    rw [← hτ₁4]
    have h1 : τ₁ ^ 4 ≤ τ₁ ^ 2 := by
      have : τ₁ ^ 2 ≤ 1 := by nlinarith only [hτ₁0, hτ₁1]
      calc τ₁ ^ 4 = τ₁ ^ 2 * τ₁ ^ 2 := by ring
        _ ≤ τ₁ ^ 2 * 1 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = τ₁ ^ 2 := mul_one _
    linarith only [h1, hτs2, hs2]
  have hθG_le : θG ≤ 3 * ε₁ := by rw [hθG]; linarith only [hs2, hτs2, hcinv]
  have hεA : ε₁ * A 0 ≤ 1 / 100 := by
    have h1 : A 0 ≤ S₀ := by
      have h2 := hH0 0; have h3 := hKf0 1
      have h5 : 0 ≤ (KL + 1) * Az 0 := mul_nonneg (by linarith only [hKL]) (hAz0 0)
      rw [hS₀]; linarith only [hT0, h2, h3, h5, hΛ]
    calc ε₁ * A 0 ≤ ε₁ * S₀ := mul_le_mul_of_nonneg_left h1 hε₁0.le
      _ = 1 / 100 := hε₁S
  have hθGA : θG * A 0 ≤ 1 / 2 := by
    calc θG * A 0 ≤ (3 * ε₁) * A 0 := mul_le_mul_of_nonneg_right hθG_le (hA0 0)
      _ = 3 * (ε₁ * A 0) := by ring
      _ ≤ 1 / 2 := by linarith only [hεA]
  have hθG1 : θG ≤ 1 := by linarith only [hθG_le, hε₁1]
  obtain ⟨G, hGcd, hG1, hGeq, hGdev⟩ := hKg hs0 hs10 hθG0 hθGA hψcd hψb
  -- the complex perturbation `W`
  obtain ⟨hζcd, hζb⟩ := hζ hczc hKL hL1 hs0 hs10
  set θW : ℝ := (KL + 1) * s ^ 6 with hθW
  have hθW0 : 0 < θW := by positivity
  have hζb' : ∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4),
      ‖iteratedDeriv j (zetaM c L1) t‖ ≤ θW * Az j * (s ^ j)⁻¹ := by
    intro j t ht
    refine (hζb j t ht).trans ?_
    have h1 : KL * s ^ 6 ≤ θW := by rw [hθW]; nlinarith only [pow_pos hs0 6]
    have h2 : 0 ≤ Az j * (s ^ j)⁻¹ := mul_nonneg (hAz0 j) (inv_nonneg.mpr (pow_pos hs0 j).le)
    calc KL * s ^ 6 * Az j * (s ^ j)⁻¹ = (KL * s ^ 6) * (Az j * (s ^ j)⁻¹) := by ring
      _ ≤ θW * (Az j * (s ^ j)⁻¹) := mul_le_mul_of_nonneg_right h1 h2
      _ = θW * Az j * (s ^ j)⁻¹ := by ring
  have hs6 : s ^ 6 ≤ ε₁ := by
    have hs1 : s ≤ 1 := by linarith only [hs10]
    have : s ^ 6 ≤ s ^ 2 := pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
    linarith only [this, hs2]
  have hθWA : θW * Az 0 ≤ 1 / 2 := by
    have h1 : (KL + 1) * Az 0 ≤ S₀ := by rw [hS₀]; linarith only [hT0, hH0 0, hKf0 1, hA0 0, hΛ]
    calc θW * Az 0 = s ^ 6 * ((KL + 1) * Az 0) := by rw [hθW]; ring
      _ ≤ ε₁ * S₀ := mul_le_mul hs6 h1 (mul_nonneg (by linarith only [hKL]) (hAz0 0)) hε₁0.le
      _ ≤ 1 / 2 := by linarith only [hε₁S]
  have hGb : ∀ j : ℕ, ∀ y ∈ win0, |iteratedDeriv j G y| ≤ Dg j := by
    intro j y hy
    have h1 := model_deriv_le j hy
    have h2 := hGdev j y hy
    have h3 : θG * Kg j ≤ Kg j := by
      calc θG * Kg j ≤ 1 * Kg j := mul_le_mul_of_nonneg_right hθG1 (hKg0 j)
        _ = Kg j := one_mul _
    have h4 : |iteratedDeriv j G y| ≤ |iteratedDeriv j (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) y| +
        |iteratedDeriv j G y - iteratedDeriv j (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) y| := by
      have := abs_add_le (iteratedDeriv j (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) y)
        (iteratedDeriv j G y - iteratedDeriv j (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) y)
      rw [add_sub_cancel] at this
      linarith only [this]
    show |iteratedDeriv j G y| ≤ Dm j + Kg j
    linarith only [h1, h2, h3, h4]
  obtain ⟨W, hW1, hWre, hWim, hWid⟩ := hW hs0 hs10 hθW0 hθWA hζcd hζb' hGcd hGb
  -- smallness for `saddle_normalised`
  have hFb' : ∀ j : ℕ, ∀ y ∈ win0, |iteratedDeriv j F y| ≤ δF * Kf j := hFb
  have hεΛ : ε₁ * Λ ≤ 1 / 100 := by
    have h1 : Λ ≤ S₀ := by
      have h2 := hH0 0; have h3 := hKf0 1; have h4 := hA0 0
      have h5 : 0 ≤ (KL + 1) * Az 0 := mul_nonneg (by linarith only [hKL]) (hAz0 0)
      rw [hS₀]; linarith only [hT0, h2, h3, h4, h5]
    calc ε₁ * Λ ≤ ε₁ * S₀ := mul_le_mul_of_nonneg_left h1 hε₁0.le
      _ = 1 / 100 := hε₁S
  have hεK : ε₁ * Kf 1 ≤ 1 / 100 := by
    have h1 : Kf 1 ≤ S₀ := by
      have h2 := hH0 0; have h4 := hA0 0
      have h5 : 0 ≤ (KL + 1) * Az 0 := mul_nonneg (by linarith only [hKL]) (hAz0 0)
      rw [hS₀]; linarith only [hT0, h2, h4, h5, hΛ]
    calc ε₁ * Kf 1 ≤ ε₁ * S₀ := mul_le_mul_of_nonneg_left h1 hε₁0.le
      _ = 1 / 100 := hε₁S
  have hδΛ : (δF + θG) * Λ ≤ 1 := by
    have h1 : δF + θG ≤ 8 * ε₁ := by linarith only [hδF5, hθG_le]
    calc (δF + θG) * Λ ≤ (8 * ε₁) * Λ := mul_le_mul_of_nonneg_right h1 (by linarith only [hΛ])
      _ = 8 * (ε₁ * Λ) := by ring
      _ ≤ 1 := by linarith only [hεΛ]
  have hδK : δF * Kf 1 ≤ 1 / 2 := by
    calc δF * Kf 1 ≤ (5 * ε₁) * Kf 1 := mul_le_mul_of_nonneg_right hδF5 (hKf0 1)
      _ = 5 * (ε₁ * Kf 1) := by ring
      _ ≤ 1 / 2 := by linarith only [hεK]
  have hδF1 : δF ≤ 1 := by linarith only [hδF5, hε₁1]
  -- the derivative of `F` at `1` and the size of `μ`
  have hF'1 : |deriv F 1| ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ∈ win0 := ⟨by norm_num, by norm_num⟩
    have := hFb' 1 1 h1
    rw [iteratedDeriv_one] at this
    linarith only [this, hδK]
  have hq : 3 / 2 ≤ 2 + deriv F 1 := by linarith only [(abs_le.mp hF'1).1]
  set μ : ℝ := c * s * L * (2 + deriv F 1) with hμ
  have hμlow : π ^ 2 * c * s ^ 3 / 16 ≤ μ := by
    have h1 : π ^ 2 * s ^ 2 / 24 * (3 / 2) ≤ L * (2 + deriv F 1) :=
      mul_le_mul hL_lo hq (by norm_num) hL0.le
    have h2 : 0 ≤ c * s := by positivity
    calc π ^ 2 * c * s ^ 3 / 16 = c * s * (π ^ 2 * s ^ 2 / 24 * (3 / 2)) := by ring
      _ ≤ c * s * (L * (2 + deriv F 1)) := mul_le_mul_of_nonneg_left h1 h2
      _ = μ := by rw [hμ]; ring
  have hμ₀μ : μ₀ ≤ μ := by
    have h1 : τ₁ ≤ π ^ 2 / (16 * μ₀) := hM3 c hM3c
    have h2 : μ₀ * (16 * τ₁) ≤ π ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at h1; linarith only [h1]
    have h3 : 1 ≤ c * τ₁ ^ 4 := by rw [hτ₁4]; field_simp; exact le_refl _
    have h4 : c * τ₁ ^ 3 * τ₁ = 1 := by
      have : c * τ₁ ^ 4 = 1 := by rw [hτ₁4]; field_simp
      linarith only [this, show c * τ₁ ^ 3 * τ₁ = c * τ₁ ^ 4 by ring]
    have h5 : c * τ₁ ^ 3 ≤ c * s ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ₁0.le hτs 3) hc0.le
    have h6 : μ₀ * 16 ≤ π ^ 2 * (c * τ₁ ^ 3) := by
      have h7 : μ₀ * (16 * τ₁) * (c * τ₁ ^ 3) ≤ π ^ 2 * (c * τ₁ ^ 3) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have : μ₀ * (16 * τ₁) * (c * τ₁ ^ 3) = μ₀ * 16 * (c * τ₁ ^ 3 * τ₁) := by ring
      rw [this, h4, mul_one] at h7; exact h7
    have h8 : π ^ 2 * (c * τ₁ ^ 3) ≤ π ^ 2 * (c * s ^ 3) := mul_le_mul_of_nonneg_left h5 (by positivity)
    have : μ₀ ≤ π ^ 2 * c * s ^ 3 / 16 := by linarith only [h6, h8]
    linarith only [this, hμlow]
  have hμ0 : 0 < μ := by linarith only [hμ₀μ, hμ₀0]
  -- the normalised saddle integral
  have hmain := hsn hFcd hGcd hF1 hG1 hδF0 hθG0 hθW0.le hδΛ hδK hWre hWim hW1 hFb' hGdev hμ₀μ
  obtain ⟨hρcd, hρ01, hρ0, hρ1, hρd⟩ := hρ hFcd hF1 hδF0 hδF1 hδK hFb'
  set ρ0 : ℝ → ℝ := saddleCut w χ (phaseOfF F) with hρ0def
  -- `μ = c s² R̃'(s)`
  have hRt : ∀ t : ℝ, 0 < t → farRt StripKernelChoice.star K4 ε c α t = π ^ 2 / 12 * t ^ 2 + h t := by
    intro t _; simp only [hh]; ring
  have hhd : DifferentiableAt ℝ h s := (hh_cd.contDiffAt (isOpen_Ioi.mem_nhds hs0)).differentiableAt (by simp)
  have hmu := mu_identity hs0 hL0.ne' hRt hLh hhd hFeq
  have hμeq : μ = c * s ^ 2 * deriv (farRt StripKernelChoice.star K4 ε c α) s := by
    rw [hμ]
    calc c * s * L * (2 + deriv F 1) = c * s * (L * (2 + deriv F 1)) := by ring
      _ = c * s * (s * deriv (farRt StripKernelChoice.star K4 ε c α) s) := by rw [hmu]
      _ = c * s ^ 2 * deriv (farRt StripKernelChoice.star K4 ε c α) s := by ring
  -- the phase identity
  have hΨ : ∀ t : ℝ, 0 < t → HasDerivAt (sadPhase StripKernelChoice.star K4 ε c L1 α L) (L - farRt StripKernelChoice.star K4 ε c α t) t :=
    fun t ht => sadPhase_hasDerivAt StripKernelChoice.star hK4 hc1 hτD ht
  have hphase : ∀ y ∈ win0, c * (sadPhase StripKernelChoice.star K4 ε c L1 α L (s * y) - sadPhase StripKernelChoice.star K4 ε c L1 α L s) =
      μ * phaseOfF F y := by
    intro y hy
    have h1 := phase_identity hs0 hL0.ne' hΨ hRt hLh hh_cd.continuousOn hFeq hy
    unfold phaseOfF
    have hq0 : (2 + deriv F 1) ≠ 0 := by linarith only [hq]
    rw [h1, hμ]
    field_simp
  -- the pointwise identity of the integrand on the saddle window
  set Φc : ℝ → ℝ := fun τ => concretePhiTildeK StripKernelChoice.star K4 ε c τ (L1, α) + (L - L1) * τ with hΦc
  set g : ℝ → ℂ := fun τ => Complex.exp (Complex.I * ((c * Φc τ - π / 4 : ℝ) : ℂ)) *
    concreteEdgeAmpK StripKernelChoice.star K4 c L1 α τ with hg
  have hψs : |ampPsi K4 c α s| ≤ 1 / 2 := by
    have h1 := hψb 0 s hsI
    simp only [iteratedDeriv_zero, pow_zero, inv_one, mul_one] at h1
    linarith only [h1, hθGA]
  have h1ψ : 1 / 2 ≤ 1 + ampPsi K4 c α s := by linarith only [(abs_le.mp hψs).1]
  have hEamp0 : 0 < ampE K4 c α s := by
    unfold ampE
    have : 0 < s ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hs0 _
    have h2 : 0 < 1 + ampPsi K4 c α s := by linarith only [h1ψ]
    positivity
  have hζs : ‖zetaM c L1 s‖ ≤ 1 / 2 := by
    have h1 := hζb' 0 s hsI
    simp only [iteratedDeriv_zero, pow_zero, inv_one, mul_one] at h1
    linarith only [h1, hθWA]
  have hden : (1 + zetaM c L1 s) ≠ 0 := by
    intro h0
    have : zetaM c L1 s = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at hζs
    linarith only [hζs]
  set κ : ℂ := Complex.exp (Complex.I * ((c * sadPhase StripKernelChoice.star K4 ε c L1 α L s - π / 4 : ℝ) : ℂ)) *
    ((ampE K4 c α s : ℝ) : ℂ) * (1 + zetaM c L1 s) with hκ
  have hpt : ∀ y : ℝ, ρ0 y ≠ 0 → g (s * y) = κ * ((((G y : ℝ) : ℂ) + (θW : ℂ) * W y) *
      Complex.exp (Complex.I * ((μ * phaseOfF F y : ℝ) : ℂ))) := by
    intro y hy
    have hyw : |y - 1| ≤ w / 2 := by
      by_contra hcon; exact hy (hρ0 y (not_le.mp hcon))
    have hw8 : w / 2 ≤ 1 / 8 := by linarith only [hw14]
    have hy1 := abs_le.mp (hyw.trans hw8)
    have hyw0 : y ∈ win0 := ⟨by linarith only [hy1.1], by linarith only [hy1.2]⟩
    have hy0 : 0 < y := by linarith only [hy1.1]
    have ht0 : 0 < s * y := mul_pos hs0 hy0
    have ht4 : s * y < 1 / 4 := by
      have : s * y ≤ (1 / 10) * (9 / 8) := mul_le_mul hs10 (by linarith only [hy1.2]) hy0.le (by norm_num)
      linarith only [this]
    have hedge := edgeAmp_eq (K4 := K4) (c := c) (L1 := L1) (α := α) ht0 ht4
    -- the real amplitude
    have h1ψ' : 0 < 1 + ampPsi K4 c α s := by linarith only [h1ψ]
    have hE : ampE K4 c α (s * y) = ampE K4 c α s * G y := by
      rw [hGeq y hyw0]
      unfold ampE
      rw [Real.mul_rpow hs0.le hy0.le]
      field_simp
    -- the phase
    have hreal : (c * Φc (s * y) - π / 4) + binetPhase c (s * y) =
        (c * sadPhase StripKernelChoice.star K4 ε c L1 α L s - π / 4) + μ * phaseOfF F y := by
      have h1 := hphase y hyw0
      have h2 : c * sadPhase StripKernelChoice.star K4 ε c L1 α L (s * y) = c * Φc (s * y) + binetPhase c (s * y) := by
        unfold sadPhase; simp only [hΦc]; field_simp
      linarith only [h1, h2]
    have hex : Complex.exp (Complex.I * ((c * Φc (s * y) - π / 4 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((binetPhase c (s * y) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((c * sadPhase StripKernelChoice.star K4 ε c L1 α L s - π / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((μ * phaseOfF F y : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have := congrArg (fun x : ℝ => ((x : ℝ) : ℂ)) hreal
      push_cast at this ⊢
      linear_combination Complex.I * this
    have hWy := hWid y hyw0
    have hGz : ((G y : ℝ) : ℂ) * (1 + zetaM c L1 (s * y)) =
        (1 + zetaM c L1 s) * (((G y : ℝ) : ℂ) + (θW : ℂ) * W y) := by
      rw [← hWy]
      field_simp
      ring
    show Complex.exp (Complex.I * ((c * Φc (s * y) - π / 4 : ℝ) : ℂ)) *
      concreteEdgeAmpK StripKernelChoice.star K4 c L1 α (s * y) = _
    rw [hedge, hE]
    calc Complex.exp (Complex.I * ((c * Φc (s * y) - π / 4 : ℝ) : ℂ)) *
          (((ampE K4 c α s * G y : ℝ) : ℂ) * Complex.exp (Complex.I * ((binetPhase c (s * y) : ℝ) : ℂ)) *
            (1 + zetaM c L1 (s * y)))
        = (Complex.exp (Complex.I * ((c * Φc (s * y) - π / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((binetPhase c (s * y) : ℝ) : ℂ))) *
          ((ampE K4 c α s : ℝ) : ℂ) * (((G y : ℝ) : ℂ) * (1 + zetaM c L1 (s * y))) := by push_cast; ring
      _ = _ := by rw [hex, hGz, hκ]; ring
  -- change of variables and the norm bound
  have hw8 : w / 2 ≤ 1 / 8 := by linarith only [hw14]
  have hcore := saddle_core (ρ0 := ρ0) (g := g) (κ := κ)
    (Gy := fun y => (((G y : ℝ) : ℂ) + (θW : ℂ) * W y) * Complex.exp (Complex.I * ((μ * phaseOfF F y : ℝ) : ℂ)))
    hs0 (fun y hy => hρ0 y (lt_of_le_of_lt hw8 hy)) hpt
  have habs : ∀ τ : ℝ, |τ / s - 1| = |τ - s| / s := by
    intro τ
    rw [show τ / s - 1 = (τ - s) / s by field_simp, abs_div, abs_of_pos hs0]
  have hLdev : |L - π ^ 2 * s ^ 2 / 12| ≤ θ0 * s ^ 2 := by
    have : L - π ^ 2 * s ^ 2 / 12 = h s := by rw [hLh]; ring
    rw [this]; exact hhs3
  refine ⟨hL_lo, hL_hi, hLdev, fun τ => ρ0 (τ / s), μ, ?_, fun τ => hρ01 _, ?_, ?_, ?_, hμeq, hμlow, ?_⟩
  · exact hρcd.comp (contDiff_id.div_const s)
  · intro τ hτ
    apply hρ0
    rw [habs, lt_div_iff₀ hs0]
    nlinarith only [hτ, mul_nonneg (sub_nonneg.mpr hw8) hs0.le]
  · intro τ hτ
    apply hρ1
    rw [habs, div_le_iff₀ hs0]
    linarith only [hτ]
  · intro j τ
    have hfun : (fun τ : ℝ => ρ0 (τ / s)) = fun τ => ρ0 (s⁻¹ * τ) := by funext τ; rw [div_eq_inv_mul]
    have hcl : iteratedDeriv j (fun τ : ℝ => ρ0 (τ / s)) τ = s⁻¹ ^ j * iteratedDeriv j ρ0 (s⁻¹ * τ) := by
      rw [hfun]
      have := congrFun (iteratedDeriv_comp_const_mul (n := j) (f := ρ0)
        (hρcd.of_le (WithTop.coe_le_coe.mpr le_top)) s⁻¹) τ
      simpa using this
    rw [hcl, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hs0) j), inv_pow]
    calc (s ^ j)⁻¹ * |iteratedDeriv j ρ0 (s⁻¹ * τ)| ≤ (s ^ j)⁻¹ * Kρ j :=
          mul_le_mul_of_nonneg_left (hρd j _) (inv_nonneg.mpr (pow_pos hs0 j).le)
      _ = Kρ j * (s ^ j)⁻¹ := mul_comm _ _
  · refine (le_of_eq (congrArg norm hcore)).trans ?_
    have hJ : (∫ y : ℝ, ((ρ0 y : ℝ) : ℂ) * ((((G y : ℝ) : ℂ) + (θW : ℂ) * W y) *
        Complex.exp (Complex.I * ((μ * phaseOfF F y : ℝ) : ℂ)))) =
        ∫ y : ℝ, ((saddleCut w χ (phaseOfF F) y : ℝ) : ℂ) * (((G y : ℝ) : ℂ) + (θW : ℂ) * W y) *
          Complex.exp (Complex.I * ((μ * phaseOfF F y : ℝ) : ℂ)) := by
      congr 1; funext y; simp only [hρ0def]; ring
    have hκn : ‖κ‖ = ampE K4 c α s * ‖1 + zetaM c L1 s‖ := by
      rw [hκ, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hEamp0]
      simp
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, hκn, hJ]
    have hbd : 0 ≤ s * (ampE K4 c α s * ‖1 + zetaM c L1 s‖) := by positivity
    calc s * (ampE K4 c α s * ‖1 + zetaM c L1 s‖) * ‖∫ y : ℝ, ((saddleCut w χ (phaseOfF F) y : ℝ) : ℂ) *
            (((G y : ℝ) : ℂ) + (θW : ℂ) * W y) * Complex.exp (Complex.I * ((μ * phaseOfF F y : ℝ) : ℂ))‖
        ≤ s * (ampE K4 c α s * ‖1 + zetaM c L1 s‖) * (Real.sqrt (2 * π / μ) *
            (1 - 5 / (2 * μ ^ 2) + K * (δF + θG) / μ ^ 2 + K' / μ ^ 4 + K'' * θW / μ)) :=
          mul_le_mul_of_nonneg_left hmain hbd
      _ = _ := by ring

/-- info: 'FormalResearch.SignUncertainty.saddle_piece_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_piece_A

end FormalResearch.SignUncertainty
