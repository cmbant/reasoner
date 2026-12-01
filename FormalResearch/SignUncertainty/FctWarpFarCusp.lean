/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarCuspGen
public import FormalResearch.SignUncertainty.FctWarpFarModelFourier

/-!
# Far band `fct:warp-asymp` (4): the abstract half-line cusp estimate

`cusp_halfline_estimate` compares a half-line phase integral `∫₀^∞ a(τ) e^{icΦ(τ)} dτ` with the explicit model
`∫₀^∞ farModelAmp(τ) e^{icuτ} dτ` (exact Fourier transform, `FctWarpFarModelFourier`), when

* `a` is a shoulder amplitude on `(0, ∞)` (`‖∂^k a‖ ≤ A edgeW^{-k} τ^{-1/2} (1+τ)^{-2}`, `k ≤ 6`);
* `Φh` is a phase on `{r < |τ|}` with `|Φh'| ≥ u'/4` and symbol bounds, equal to `Φ` on `(0, T]`;
* in the endpoint zone `τ ≤ 2r` the integrands differ by `τ^{-1/2} K_e` (cusp expansion);
* the tail `∫_{(T,∞)} ‖a‖ ≤ E_t`.

The difference is `≤ K_e · 2 (2r)^{1/2} + C_s (A (c u')^{-6} + (c u)^{-6}) r^{1/2-6} + 2 E_t`:
the endpoint zone, the two shoulder integrations by parts (`halfline_shoulder`, `n = 6`) against the cutoff
`fctChi (τ / (2r))`, and the tail where `Φh ≠ Φ`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- **The abstract half-line cusp estimate.** -/
theorem cusp_halfline_estimate {K : ℕ → ℝ} (hK : ∀ k, 0 ≤ K k) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ {c u u' r T A Ke Et : ℝ} {a : ℝ → ℂ} {Φ Φh : ℝ → ℝ},
      0 < c → 0 < u → 0 < u' → 0 < r → r ≤ 1 → 0 ≤ T → 0 ≤ A → 0 ≤ Ke →
      ContDiffOn ℝ (6 : ℕ) a (Ioi 0) →
      (∀ k ≤ 6, ∀ τ : ℝ, 0 < τ →
        ‖iteratedDeriv k a τ‖ ≤ A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) →
      ContinuousOn Φ (Ioi 0) →
      ContDiffOn ℝ ((6 + 1 : ℕ) : WithTop ℕ∞) Φh {τ : ℝ | r < |τ|} →
      (∀ τ : ℝ, r < |τ| → (1 / 4) * u' ≤ |deriv Φh τ|) →
      (∀ k, 1 ≤ k → k ≤ 6 → ∀ τ : ℝ, r < |τ| →
        |iteratedDeriv (k + 1) Φh τ| ≤ K k * edgeW τ ^ (-(k : ℤ)) * |deriv Φh τ|) →
      (∀ t : ℝ, 0 < t → t ≤ T → Φh t = Φ t) →
      (∀ τ : ℝ, 0 < τ → τ ≤ 2 * r →
        ‖a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) -
            farModelAmp τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ))‖ ≤ τ ^ (-(1 / 2 : ℝ)) * Ke) →
      ∫ τ in Ioi T, ‖a τ‖ ≤ Et →
      ‖(∫ τ in Ioi (0 : ℝ), a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ))) -
          ∫ τ in Ioi (0 : ℝ), farModelAmp τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ))‖ ≤
        Ke * (2 * (2 * r) ^ (1 / 2 : ℝ)) +
          Cs * (A * ((c * u') ^ 6)⁻¹ + ((c * u) ^ 6)⁻¹) * r ^ (1 / 2 - (6 : ℝ)) + 2 * Et := by
  obtain ⟨AG, hAG0, hG_cd, hG_bd⟩ := farModel_symbol 6
  obtain ⟨Cs, hCs0, hgen⟩ := cusp_halfline_estimate_gen (n := 6) (by norm_num) hK
  set M : ℝ := max 1 AG with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMG : AG ≤ M := le_max_right _ _
  refine ⟨Cs * M, mul_nonneg hCs0 (by linarith), ?_⟩
  intro c u u' r T A Ke Et a Φ Φh hc hu hu' hr hr1 hT hA hKe ha_cd ha_bd hΦc hΦh_cd hΦh_lb hΦh_bd hΦeq hend htail
  refine (hgen hc hu hu' hr hr1 hT hA hAG0 hKe ha_cd ha_bd hG_cd hG_bd hΦc hΦh_cd hΦh_lb hΦh_bd hΦeq hend htail).trans ?_
  have hX : 0 ≤ A * ((c * u') ^ 6)⁻¹ := mul_nonneg hA (inv_nonneg.mpr (by positivity))
  have hY : 0 ≤ ((c * u) ^ 6)⁻¹ := inv_nonneg.mpr (by positivity)
  have hR : 0 ≤ r ^ (1 / 2 - (6 : ℝ)) := Real.rpow_nonneg hr.le _
  have h1 : AG * ((c * u) ^ 6)⁻¹ ≤ M * ((c * u) ^ 6)⁻¹ := mul_le_mul_of_nonneg_right hMG hY
  have h2 : A * ((c * u') ^ 6)⁻¹ ≤ M * (A * ((c * u') ^ 6)⁻¹) := by nlinarith only [hX, hM1]
  have h3 : Cs * (A * ((c * u') ^ 6)⁻¹ + AG * ((c * u) ^ 6)⁻¹) * r ^ (1 / 2 - (6 : ℝ)) ≤
      Cs * M * (A * ((c * u') ^ 6)⁻¹ + ((c * u) ^ 6)⁻¹) * r ^ (1 / 2 - (6 : ℝ)) := by
    refine mul_le_mul_of_nonneg_right ?_ hR
    have : Cs * M * (A * ((c * u') ^ 6)⁻¹ + ((c * u) ^ 6)⁻¹) = Cs * (M * (A * ((c * u') ^ 6)⁻¹) + M * ((c * u) ^ 6)⁻¹) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (add_le_add h2 h1) hCs0
  linarith only [h3]

/-- info: 'FormalResearch.SignUncertainty.cusp_halfline_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cusp_halfline_estimate

end FormalResearch.SignUncertainty
