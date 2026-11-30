/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.CtMorseMod
public import FormalResearch.SignUncertainty.CtMorseJets

/-!
# The saddle modulus near the cubic model: `1 - 5/(2μ²)`

Source: `constant_terms_five.tex`, `fct:warp-asymp` (3), saddle zone: the uniform third-order Morse expansion
`(fct:morse-3)`--`(fct:PQ-id)` gives the real-part modulus `γ(u) + O(μ⁻⁴ + μ⁻²u)`, `γ = 1 - (5π²/96)c⁻²u⁻³`, `μ = (4√3/π) c u^{3/2}`.

For the cubic model phase `p_m = -(y-1)²(y+2)/6` and amplitude `g_m = y^{-1/2}` the jets are `b₀ = 1`, `b₂ = 5/3`, `b₄ = 205/9`
(`jetB_model_values`), so `1 + (b₂²/b₀ - b₄)/(8μ²) = 1 - 5/(2μ²)`; for a phase and an amplitude whose Taylor coefficients at the
saddle are `δ`-close to the model's the modulus is `√(2π/μ)(1 - 5/(2μ²) + O(δ μ⁻²) + O(μ⁻⁴))` (`saddle_cubic`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Nat Real

namespace FormalResearch.SignUncertainty.FctSym

/-- **The saddle modulus near the cubic model.**  Under the hypotheses of `saddle_modulus` with `g(1) = 1`, assume that the Taylor
coefficients `tc p k`, `tc g k` at the saddle are within `δ` of those of the cubic model `Pm`, `gm`.  Then for `μ ≥ 1` large enough,
`|∫ (saddleCut χ p) g e^{iμp}| ≤ √(2π/μ) (1 - 5/(2μ²) + (K δ + modK S ½ (C S) μ⁻²)/μ²)` with `S = Σ_{j ≤ 8} K_j`,
`K` depending only on the bound `M` of the coefficients. -/
theorem saddle_cubic (w : ℝ) (hw : 0 < w) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Ioo (-(w / 2)) (w / 2)) (hχ1 : ∀ᶠ x in 𝓝 (0 : ℝ), χ x = 1) (M : ℝ) :
    ∃ C K : ℝ, 0 ≤ K ∧ ∀ {P : ℕ → ℝ} {p : ℝ → ℝ} {m₁ : ℝ} {g : ℝ → ℝ} {Kg : ℕ → ℝ} {δ μ : ℝ}, w = chartW P m₁ →
      ContDiff ℝ ∞ p → SymW win0 (fun _ => (1 : ℝ)) P p → 0 < m₁ → (∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁) →
      p 1 = 0 → deriv p 1 = 0 → iteratedDeriv 2 p 1 = -1 → SymW win0 (fun _ => (1 : ℝ)) Kg g → g 1 = 1 →
      (∀ k ≤ 6, |tc p k| ≤ M ∧ |tc p k - Pm k| ≤ δ) → (∀ k ≤ 4, |tc g k| ≤ M ∧ |tc g k - gm k| ≤ δ) → δ ≤ 1 →
      1 ≤ μ →
      (∑ j ∈ Finset.range 9, chartKB P m₁ Kg j) / (8 * μ ^ 2) +
          C * (∑ j ∈ Finset.range 9, chartKB P m₁ Kg j) / μ ^ 4 ≤ 1 / 4 →
      ‖∫ y : ℝ, ((saddleCut w χ p y * g y : ℝ) : ℂ) * Complex.exp (Complex.I * ((μ * p y : ℝ) : ℂ))‖ ≤
        Real.sqrt (2 * π / μ) *
          (1 - 5 / (2 * μ ^ 2) + K * δ / μ ^ 2 +
            modK (∑ j ∈ Finset.range 9, chartKB P m₁ Kg j) (1 / 2) (C * (∑ j ∈ Finset.range 9, chartKB P m₁ Kg j)) / μ ^ 4) := by
  obtain ⟨C, hC⟩ := saddle_modulus w hw hχ hχs hχ1
  obtain ⟨K2, hK20, hK2⟩ := jetB_lipschitz 2 (by norm_num) (max M 1)
  obtain ⟨K4, hK40, hK4⟩ := jetB_lipschitz 4 (by norm_num) (max M 1)
  obtain ⟨hb0, hb2, hb4⟩ := jetB_model_values
  refine ⟨C, (K2 * (K2 + 10 / 3) + K4) / 8, by positivity, ?_⟩
  intro P p m₁ g Kg δ μ hwP hp hpS hm₁ hm h0 h1 h2 hg hg1 hPc hgc hδ hμ hsmall
  have hmain := hC hwP hp hpS hm₁ hm h0 h1 h2 hg (m₀ := 1 / 2) (by norm_num) (by rw [hg1]; norm_num) hμ (by rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]; exact hsmall)
  refine hmain.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [dop_iter_at_one hp hpS hm₁ hm h0 h1 h2 hg 4, dop_iter_at_one hp hpS hm₁ hm h0 h1 h2 hg 2, hg1]
  have hPm : ∀ k, |Pm k| ≤ 1 := fun k => by
    unfold Pm; split_ifs <;> norm_num
  have hgm : ∀ k, |gm k| ≤ 1 := fun k => by
    unfold gm; split_ifs <;> norm_num
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hPc 0 (by norm_num)).2
  have hP' : ∀ k ≤ 6, |tc p k| ≤ max M 1 ∧ |Pm k| ≤ max M 1 ∧ |tc p k - Pm k| ≤ δ := fun k hk =>
    ⟨(hPc k hk).1.trans (le_max_left _ _), (hPm k).trans (le_max_right _ _), (hPc k hk).2⟩
  have hg' : ∀ k ≤ 4, |tc g k| ≤ max M 1 ∧ |gm k| ≤ max M 1 ∧ |tc g k - gm k| ≤ δ := fun k hk =>
    ⟨(hgc k hk).1.trans (le_max_left _ _), (hgm k).trans (le_max_right _ _), (hgc k hk).2⟩
  have e2 := hK2 hP' hg'
  have e4 := hK4 hP' hg'
  rw [hb2] at e2
  rw [hb4] at e4
  set b2 := jetB (tc p) (tc g) 2
  set b4 := jetB (tc p) (tc g) 4
  have h2' := abs_le.mp e2
  have h4' := abs_le.mp e4
  have hK2δ : K2 * δ * δ ≤ K2 * δ := by nlinarith [mul_nonneg hK20 hδ0]
  have hb2sq : b2 ^ 2 ≤ 25 / 9 + K2 * (K2 + 10 / 3) * δ := by
    have : b2 ^ 2 = 25 / 9 + (b2 - 5 / 3) * (b2 - 5 / 3) + 10 / 3 * (b2 - 5 / 3) := by ring
    have hsq : (b2 - 5 / 3) * (b2 - 5 / 3) ≤ K2 * K2 * δ := by
      have h1 : |b2 - 5 / 3| ≤ K2 * δ := e2
      have : (b2 - 5 / 3) * (b2 - 5 / 3) = |b2 - 5 / 3| * |b2 - 5 / 3| := by rw [← abs_mul_abs_self]
      rw [this]
      calc |b2 - 5 / 3| * |b2 - 5 / 3| ≤ (K2 * δ) * (K2 * δ) :=
            mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
        _ = K2 * K2 * (δ * δ) := by ring
        _ ≤ K2 * K2 * δ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith
    nlinarith [h2'.2]
  have hmid : (b2 ^ 2 - b4) / 8 ≤ -5 / 2 + (K2 * (K2 + 10 / 3) + K4) / 8 * δ := by
    nlinarith [h4'.1]
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hfin : 1 - b4 / (8 * μ ^ 2) + b2 ^ 2 / (8 * 1 * μ ^ 2) ≤
      1 - 5 / (2 * μ ^ 2) + (K2 * (K2 + 10 / 3) + K4) / 8 * δ / μ ^ 2 := by
    have e : 1 - b4 / (8 * μ ^ 2) + b2 ^ 2 / (8 * 1 * μ ^ 2) = 1 + ((b2 ^ 2 - b4) / 8) / μ ^ 2 := by
      field_simp; ring
    have e' : 1 - 5 / (2 * μ ^ 2) + (K2 * (K2 + 10 / 3) + K4) / 8 * δ / μ ^ 2 =
        1 + (-5 / 2 + (K2 * (K2 + 10 / 3) + K4) / 8 * δ) / μ ^ 2 := by
      field_simp; ring
    rw [e, e']
    have := div_le_div_of_nonneg_right hmid hμ2.le
    linarith
  linarith [hfin]

/-- info: 'FormalResearch.SignUncertainty.FctSym.saddle_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_cubic

end FormalResearch.SignUncertainty.FctSym
