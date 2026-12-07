module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerDualAsymp
public import FormalResearch.ModularBootstrap.GeneralWeight.LeadingCardyHankel

/-!
# `ctu:strip` (Lemma ctu.4) as a standalone statement

Parts (1) (`GeneralWeight.generalWeight_strip_bounds`) and (2) (`FiveTerm.generalWeight_edge_hankel_two`)
of the uniform strip bound and edge asymptotic, with one common threshold `c₀` and constant `C`.
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.GeneralWeight

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuStripStatement

/-- **`ctu:strip` (Lemma ctu.4)**, for every `prob : FixedWeightProblem` (`w = prob.w`, `p = w - 1`, `Q = nullPoly`),
with `G = hankelContinuationW prob.w c g`, `M[g] = prob.cardyNorm (c/12) g`, `K_a = kernelK prob.w (c/12)`:
there are `c₀, C, κ₀ > 0` such that for `c ≥ c₀` and every `g` in `TestClass prob (c/12)` (no sign condition on `g`):
1. `∫₀^{c(ξ_*/2)²/3} |g| K_a dt ≤ C e^{-κ₀ c} M[g]`, `∫₀^∞ |g| K_a dt ≤ C M[g]`, and `sup_{|Im b| ≤ 1/2} ‖G(b)‖ ≤ C M[g]`;
2. for every `v ≥ 0`, on `E_+ = {v + i/2}`: `G(v + i/2) = edgeTwoIntegral prob c g v + O(M[g] / (c² (1+v)^{p+1/2}))`, where
   `edgeTwoIntegral` is `-(√2 π e^{iπ/4}/√b)(i/(2b))^p ∫_{ξ_*/2}^∞ g V Q(e^{-4π x})⁻¹ [1 - a₂(x)/c - 3i(4p²-1)/(32π c x b)]
   e^{-i(4π/3) c v x} (2 c x/3) dx`, `a₂ = gwOmega prob`.

The paper's inner `O(c⁻²)` in the bracket is absorbed in the outer error (the Lean form is the stronger one: the main
term has no error inside the integral).  Class: proved. -/
theorem ctu_strip (prob : FixedWeightProblem) :
    ∃ c₀ C κ₀ : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧ 0 < κ₀ ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        ((∫ t in (0 : ℝ)..(c * (xiStar / 2) ^ 2 / 3), |g t| * kernelK prob.w (c / 12) t) ≤
            C * Real.exp (-κ₀ * c) * prob.cardyNorm (c / 12) g ∧
          (∫ t in Ioi (0 : ℝ), |g t| * kernelK prob.w (c / 12) t) ≤ C * prob.cardyNorm (c / 12) g ∧
          ∀ b : ℂ, |b.im| ≤ 1 / 2 → ‖hankelContinuationW prob.w c g b‖ ≤ C * prob.cardyNorm (c / 12) g) ∧
        ∀ {v : ℝ}, 0 ≤ v →
          ‖hankelContinuationW prob.w c g ((v : ℂ) + Complex.I / 2) - edgeTwoIntegral prob c g v‖ ≤
            C * prob.cardyNorm (c / 12) g / (c ^ 2 * (1 + v) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ))) := by
  obtain ⟨c₁, C₁, κ, hc₁, hC₁, hκ, h1⟩ := generalWeight_strip_bounds prob
  obtain ⟨c₂, C₂, hc₂, hC₂, h2⟩ := generalWeight_edge_hankel_two prob
  refine ⟨max c₁ c₂, max C₁ C₂, κ, hc₁.trans (le_max_left _ _), lt_max_of_lt_left hC₁, hκ,
    fun {c} hc {g} hg => ⟨?_, fun {v} hv => ?_⟩⟩
  · obtain ⟨a, b, d⟩ := h1 ((le_max_left _ _).trans hc) hg
    have hS := prob.totalShift_nonneg
    have hcm : max 1 (24 * prob.totalShift) ≤ c := hc₁.trans ((le_max_left _ _).trans hc)
    have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans hcm
    have hM : 0 ≤ prob.cardyNorm (c / 12) g :=
      prob.cardyNorm_nonneg (by linarith only [hcS, hS]) g
    have hE := (Real.exp_pos (-κ * c)).le
    refine ⟨a.trans ?_, b.trans ?_, fun z hz => (d z hz).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hE) hM
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hM
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hM
  · have := h2 ((le_max_right _ _).trans hc) hg hv
    refine this.trans ?_
    have hS := prob.totalShift_nonneg
    have hcm : max 1 (24 * prob.totalShift) ≤ c := hc₂.trans ((le_max_right _ _).trans hc)
    have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans hcm
    have hM : 0 ≤ prob.cardyNorm (c / 12) g :=
      prob.cardyNorm_nonneg (by linarith only [hcS, hS]) g
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hM) (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuStripStatement.ctu_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctu_strip

end FormalResearch.ModularBootstrap.FiveTerm.CtuStripStatement
