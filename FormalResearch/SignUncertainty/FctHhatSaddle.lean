/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatSaddleReal
public import FormalResearch.SignUncertainty.FctHhatSaddleCplx
public import FormalResearch.SignUncertainty.FctWarpMacSaddleGen

/-!
# The saddle piece of the `ĥ` macroscopic band (`fct:hhat-mac`; component (D) of `main_ce`)

`hhatMacAmp_eq`: `hhatMacAmp K4 c L₁ α t = t^{-1/2}(1 + ψ̂(t)) e^{i binetPhase(t)} (1 + ζ̂(t))` for `t > 0` (`hhatPsi`, `hhatZeta`).
`hhatSaddle`: for `c^{-1/4} ≤ s ≤ s_A` and `L = R̃(s)` (`R̃ = farRt .ce`), the saddle piece `∫₀^∞ ρ(τ) e^{i(cΦ_L - π/4)} hhatMacAmp(τ) dτ`
has modulus at most `s ‖hhatMacAmp(s)‖ √(2π/μ) (1 - 5/(2μ²) + K(η/L + θ_G)/μ² + K'/μ⁴ + K'' θ_W/μ)`, `μ = c s² R̃'(s)`, `θ_G = s² + τ₁² + c⁻¹`,
`θ_W = c⁻¹ s² + (cs)⁻¹`: the instance `E₀ = 1`, `ψ = ψ̂`, `ζ = ζ̂` of `saddle_piece_gen` (`hhatPsi_dev`, `hhatZeta_dev`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- **The `ĥ` amplitude in saddle form**: `hhatMacAmp = t^{-1/2} (1 + ψ̂) e^{i binetPhase} (1 + ζ̂)`. -/
lemma hhatMacAmp_eq (K4 c L1 α : ℝ) {t : ℝ} (ht : 0 < t) :
    hhatMacAmp K4 c L1 α t = ((1 * t ^ (-(1 / 2 : ℝ)) * (1 + hhatPsi K4 c α t) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((binetPhase c t : ℝ) : ℂ)) * (1 + hhatZeta K4 c L1 α t) := by
  have hab : t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) = 1 := by rw [← Real.rpow_add ht]; norm_num
  have hab' : ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1 := by exact_mod_cast hab
  have e1 : Complex.exp (binetDiff c (Complex.I * (t : ℂ)) +
        ((vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ))) t : ℝ) : ℂ)) =
      Complex.exp ((ampXK StripKernelChoice.ce K4 c α t : ℝ) : ℂ) * Complex.exp (Complex.I * ((binetPhase c t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    unfold ampXK binetPhase
    conv_lhs => rw [← Complex.re_add_im (binetDiff c (Complex.I * (t : ℂ)))]
    push_cast
    ring
  have e2 : ((1 + hhatPsi K4 c α t : ℝ) : ℂ) = Complex.exp ((ampXK StripKernelChoice.ce K4 c α t : ℝ) : ℂ) *
      ((hhatSech t : ℝ) : ℂ) * ((hhatSqrtProfile t : ℝ) : ℂ) := by
    unfold hhatPsi
    rw [add_sub_cancel]
    push_cast
    rfl
  unfold hhatMacAmp hhatZeta hhatRg
  rw [e1, show ((1 * t ^ (-(1 / 2 : ℝ)) * (1 + hhatPsi K4 c α t) : ℝ) : ℂ) =
    ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((1 + hhatPsi K4 c α t : ℝ) : ℂ) by push_cast; ring, e2]
  generalize Complex.exp ((ampXK StripKernelChoice.ce K4 c α t : ℝ) : ℂ) = EX at *
  generalize Complex.exp (Complex.I * ((binetPhase c t : ℝ) : ℂ)) = EB at *
  generalize ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = a at *
  generalize ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) = b at *
  simp only [hhatSech]
  linear_combination (-(EX * EB * fctPhiHatAtK StripKernelChoice.ce K4 (-1) c L1 α (1 - (t : ℂ) * Complex.I) *
    (((Real.cosh (π * t / 2) ^ 2)⁻¹ : ℝ) : ℂ) * ((hhatSqrtProfile t : ℝ) : ℂ) *
    (Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) * regSqrt (1 / c) t))) * hab'

set_option maxHeartbeats 3200000 in
/-- **The saddle piece of the `ĥ` half-line integral** (see the module docstring). -/
theorem hhatSaddle {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4) (θ0 : ℝ) (hθ0 : 0 < θ0) :
    ∃ (sA c₀ w₁ K K' K'' : ℝ) (Kρ : ℕ → ℝ), 0 < sA ∧ sA ≤ 1 / 10 ∧ 16 ≤ c₀ ∧ 0 < w₁ ∧ 0 ≤ K ∧ 0 ≤ K' ∧ 0 ≤ K'' ∧
      (∀ j, 0 ≤ Kρ j) ∧
      ∀ {c L1 α s : ℝ}, c₀ ≤ c → hhatAdm h K4 c L1 α → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        c ^ (-(1 / 4 : ℝ)) ≤ 2 * s → s ≤ sA →
        π ^ 2 * s ^ 2 / 24 ≤ farRt StripKernelChoice.ce K4 (-1) c α s ∧ farRt StripKernelChoice.ce K4 (-1) c α s ≤ π ^ 2 * s ^ 2 / 8 ∧
        |farRt StripKernelChoice.ce K4 (-1) c α s - π ^ 2 * s ^ 2 / 12| ≤ θ0 * s ^ 2 ∧
        ∃ (ρ : ℝ → ℝ) (μ : ℝ), ContDiff ℝ ∞ ρ ∧ (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) ∧ (∀ τ, s / 8 < |τ - s| → ρ τ = 0) ∧
          (∀ τ, |τ - s| ≤ w₁ * s → ρ τ = 1) ∧ (∀ j : ℕ, ∀ τ : ℝ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) ∧
          μ = c * s ^ 2 * deriv (farRt StripKernelChoice.ce K4 (-1) c α) s ∧ π ^ 2 * c * s ^ 3 / 16 ≤ μ ∧
          ‖∫ τ in Ioi (0 : ℝ), ((ρ τ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) +
                (farRt StripKernelChoice.ce K4 (-1) c α s - L1) * τ) - π / 4 : ℝ) : ℂ)) * hhatMacAmp K4 c L1 α τ)‖ ≤
            s * ‖hhatMacAmp K4 c L1 α s‖ * Real.sqrt (2 * π / μ) *
              (1 - 5 / (2 * μ ^ 2) +
                K * ((s ^ 4 + (1 + K4) * ((c ^ (-(1 / 4 : ℝ))) ^ 4 + (c ^ (-(1 / 4 : ℝ))) ^ 6 / s)) /
                    farRt StripKernelChoice.ce K4 (-1) c α s + (s ^ 2 + (c ^ (-(1 / 4 : ℝ))) ^ 2 + c⁻¹)) / μ ^ 2 +
                K' / μ ^ 4 + K'' * (c⁻¹ * s ^ 2 + (c * s)⁻¹) / μ) := by
  obtain ⟨A, cA, hA0, hcA, hψ⟩ := hhatPsi_dev
  obtain ⟨Az, cz, hAz0, hcz, hζ⟩ := hhatZeta_dev hK4 h
  obtain ⟨sG, cG, w₁, K, K', K'', Kρ, hsG0, hsG1, hcG, hw₁, hK0, hK'0, hK''0, hKρ0, hgen⟩ :=
    saddle_piece_gen StripKernelChoice.ce K4 θ0 hK4 hθ0 A Az hA0 hAz0
  have hτD0 : 0 < (fct_comp_D_part1 StripKernelChoice.ce).choose := (fct_comp_D_part1 StripKernelChoice.ce).choose_spec.1
  obtain ⟨M1, -, hM1⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ)) (η := (fct_comp_D_part1 StripKernelChoice.ce).choose)
    (by norm_num) hτD0
  obtain ⟨M2, -, hM2⟩ := FctSym.exists_rpow_neg_le (p := (1 / 2 : ℝ)) (η := 1 / K4) (by norm_num)
    (by have : 0 < K4 := by linarith only [hK4]
        positivity)
  have hη3 : 0 < min (1 / 8 : ℝ) (1 / (8 * (Az 0 + 1))) := lt_min (by norm_num) (by have := hAz0 0; positivity)
  obtain ⟨M3, -, hM3⟩ := FctSym.exists_rpow_neg_le (p := (3 / 4 : ℝ)) (η := min (1 / 8 : ℝ) (1 / (8 * (Az 0 + 1)))) (by norm_num) hη3
  refine ⟨sG, max (max cG cA) (max cz (max M1 (max M2 M3))), w₁, K, K', K'', Kρ, hsG0, hsG1,
    hcG.trans ((le_max_left _ _).trans (le_max_left _ _)), hw₁, hK0, hK'0, hK''0, hKρ0, ?_⟩
  intro c L1 α s hc hadm hα hτs hs
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcGc, hcAc⟩, hczc, hM1c, hM2c, hM3c⟩ := hc
  have hc16 : 16 ≤ c := hcG.trans hcGc
  have hc0 : 0 < c := by linarith only [hc16]
  have hc1 : 1 ≤ c := by linarith only [hc16]
  have hτ₁0 : 0 < c ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hs0 : 0 < s := by linarith only [hτ₁0, hτs]
  have hsG : s ≤ sG := hs
  have hs10 : s ≤ 1 / 10 := hsG.trans hsG1
  have hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.ce).choose := hM1 c hM1c
  have hK4τ : K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 := by
    have h := hM2 c hM2c
    have hτ2 : (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [hτ2]
    have hK40 : 0 < K4 := by linarith only [hK4]
    rw [le_div_iff₀ hK40] at h
    linarith only [h]
  -- the size of `c s` and of `θ_W`
  set q : ℝ := c ^ (-(3 / 4 : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hc0 _
  have hqle := hM3 c hM3c
  have hq4 : q ≤ 1 / 8 := hqle.trans (min_le_left _ _)
  have hqA : q ≤ 1 / (8 * (Az 0 + 1)) := hqle.trans (min_le_right _ _)
  have hcτ : c * c ^ (-(1 / 4 : ℝ)) * q = 1 := by
    rw [hq, ← Real.rpow_one_add' hc0.le (by norm_num), ← Real.rpow_add hc0]; norm_num
  have hcs : q⁻¹ ≤ 2 * (c * s) := by
    have h1 : c * c ^ (-(1 / 4 : ℝ)) ≤ c * (2 * s) := mul_le_mul_of_nonneg_left hτs hc0.le
    have h2 : c * c ^ (-(1 / 4 : ℝ)) = q⁻¹ := by
      exact eq_inv_of_mul_eq_one_left hcτ
    linarith only [h1, h2]
  have hcs4 : 4 ≤ c * s := by
    have : 8 ≤ q⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hq0]; linarith only [hq4]
    linarith only [this, hcs]
  have hcsq : (c * s)⁻¹ ≤ 2 * q := by
    have := inv_anti₀ (inv_pos.mpr hq0) hcs
    have e : (2 * (c * s))⁻¹ = 2⁻¹ * (c * s)⁻¹ := by rw [mul_inv]
    rw [e, inv_inv] at this
    linarith only [this]
  have hcq : c⁻¹ ≤ q := by
    rw [hq, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
  have hθW : 0 < c⁻¹ * s ^ 2 + (c * s)⁻¹ := by positivity
  have hθWA : (c⁻¹ * s ^ 2 + (c * s)⁻¹) * Az 0 ≤ 1 / 2 := by
    have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs0, hs10]
    have h1 : c⁻¹ * s ^ 2 ≤ q := by
      calc c⁻¹ * s ^ 2 ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hs2 (inv_nonneg.mpr hc0.le)
        _ ≤ q := by rw [mul_one]; exact hcq
    have h2 : c⁻¹ * s ^ 2 + (c * s)⁻¹ ≤ 3 * q := by linarith only [h1, hcsq]
    have hA0' := hAz0 0
    calc (c⁻¹ * s ^ 2 + (c * s)⁻¹) * Az 0 ≤ (3 * q) * Az 0 := mul_le_mul_of_nonneg_right h2 hA0'
      _ ≤ 3 * (1 / (8 * (Az 0 + 1))) * Az 0 := by
          have := mul_le_mul_of_nonneg_right hqA hA0'
          nlinarith only [this]
      _ ≤ 1 / 2 := by
          rw [show 3 * (1 / (8 * (Az 0 + 1))) * Az 0 = 3 * Az 0 / (8 * (Az 0 + 1)) by field_simp,
            div_le_iff₀ (by positivity)]
          nlinarith only [hA0']
  obtain ⟨h1, h2, h3, ρ, μ, hρcd, hρ01, hρ0, hρ1, hρd, hμ, hμl, hamp⟩ :=
    hgen (ε := -1) (L1 := L1) rfl hcGc hα hτs hs
  obtain ⟨-, rfl, rfl⟩ := hadm
  obtain ⟨hψcd, hψb⟩ := hψ hK4 hcAc hτD hK4τ hα hs0 hs10
  obtain ⟨hζcd, hζb⟩ := hζ hczc ⟨rfl, rfl, rfl⟩ hs0 hs10 hcs4
  refine ⟨h1, h2, h3, ρ, μ, hρcd, hρ01, hρ0, hρ1, hρd, hμ, hμl, ?_⟩
  have key := hamp 1 (c⁻¹ * s ^ 2 + (c * s)⁻¹) (hhatPsi K4 c (fctWarpAlphaK StripKernelChoice.ce h (-1) c))
    (hhatZeta K4 c (fctWarpL1K StripKernelChoice.ce h (-1) c) (fctWarpAlphaK StripKernelChoice.ce h (-1) c))
    (hhatMacAmp K4 c (fctWarpL1K StripKernelChoice.ce h (-1) c) (fctWarpAlphaK StripKernelChoice.ce h (-1) c))
    one_pos hθW hθWA hψcd hψb hζcd hζb (fun t ht => hhatMacAmp_eq K4 c _ _ ht.1)
  have hpos : 0 < 1 + hhatPsi K4 c (fctWarpAlphaK StripKernelChoice.ce h (-1) c) s := hhatPsi_pos _ _ _ hs0
  have hnorm : ‖hhatMacAmp K4 c (fctWarpL1K StripKernelChoice.ce h (-1) c) (fctWarpAlphaK StripKernelChoice.ce h (-1) c) s‖ =
      (1 * s ^ (-(1 / 2 : ℝ)) * (1 + hhatPsi K4 c (fctWarpAlphaK StripKernelChoice.ce h (-1) c) s)) *
        ‖1 + hhatZeta K4 c (fctWarpL1K StripKernelChoice.ce h (-1) c) (fctWarpAlphaK StripKernelChoice.ce h (-1) c) s‖ := by
    rw [hhatMacAmp_eq K4 c _ _ hs0, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by have := Real.rpow_pos_of_pos hs0 (-(1 / 2 : ℝ)); positivity), Complex.norm_exp]
    simp
  refine key.trans (le_of_eq ?_)
  rw [hnorm]
  ring

/-- info: 'FormalResearch.SignUncertainty.hhatSaddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatSaddle

end FormalResearch.SignUncertainty
