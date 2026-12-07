module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuTable
public import FormalResearch.ModularBootstrap.Mixtures.CtuJetsStatement

/-!
# `ctu:piece4` (Lemma ctu.1) as a standalone statement

`constant_term_universality.tex`, Lemma ctu.1 (`ctu:piece4`): for every `μ > 0` the outer function `G_{A_μ,4}` of the
amplitude `A_μ(x) = 1 - e^{-4πμx}` (`GA4 (Aexp μ)`; normalised, bounded, zero-free, boundary modulus
`exp f_μ = A_μ(x(y))/A_μ(ξ_*)` on both lips of `z = iy` and on `z = e^{-iψ}`) has
`log = τ₁(μ) z + τ₂(μ) z² + τ₃(μ) z³ + O(z⁴)` at `z = 0`, with `τ₁ = (8/π) I₁`, `τ₃ = -(24/π) I₁ - (128/(3π)) I₃`
(`CtuTable.tau1`, `CtuTable.tau3`, `ctu:tau`) and `τ₂ = -8 ℓ_μ(0) = -8√2 μ/(e^{4μ arsinh 1} - 1)`; the values of
`τ₁, τ₃` at `μ = 1/2, 1, 2, 3` are `CtuTable.tau1_half, …, tau3_three`.  The general-`μ` expansion is
`ctu:jets` (a) (`CtuJetsStatement.ctu_jets_a`) for `A = A_μ`.  Class: proved.  The uniqueness of the outer function with
given boundary modulus is not used: the outer function is the strip transform `GA4`.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory Asymptotics
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.StripOuter

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuPiece4Statement

open CtuTable

/-- `ℓ_μ(0) = √2 μ/(e^{4μ arsinh 1} - 1)` (the paper's value of `f_μ''(0)`). -/
lemma ellAmp_Aexp_zero {μ : ℝ} (hμ : 0 < μ) :
    ellAmp (Aexp μ) 0 = √2 * μ / (Real.exp (4 * μ * Real.arsinh 1) - 1) := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hE : Real.exp (-4 * π * μ * xChart 0) = (Real.exp (4 * μ * Real.arsinh 1))⁻¹ := by
    rw [xChart_zero, arsinh_one_eq, ← Real.exp_neg]; congr 1; ring
  have hsd : shiftDensity 0 = 1 / (2 * √2 * π) := by
    unfold shiftDensity qChart; simp
    have : √(1 + 1 : ℝ) = √2 := by norm_num
    rw [this]; field_simp
  show ellAmp (fun x => 1 - Real.exp (-4 * π * μ * x)) 0 = _
  rw [ellAmp_exp, hE, hsd]
  have hex : 1 < Real.exp (4 * μ * Real.arsinh 1) := by
    rw [Real.one_lt_exp_iff]
    have := arsinh_one_pos; positivity
  have hne : Real.exp (4 * μ * Real.arsinh 1) - 1 ≠ 0 := by linarith
  have hpos : Real.exp (4 * μ * Real.arsinh 1) ≠ 0 := by positivity
  have hne' : 1 - (Real.exp (4 * μ * Real.arsinh 1))⁻¹ ≠ 0 := by
    intro h; apply hne
    field_simp at h; linarith
  field_simp
  have : (√2) ^ 2 = 2 := by simp
  nlinarith [this]

/-- **`ctu:piece4` (Lemma ctu.1)**: for every `μ > 0`, `G_μ := GA4 (Aexp μ)` (the normalised outer function with
boundary modulus `exp f_μ = (1 - e^{-4πμ x(y)})/(1 - e^{-4πμ ξ_*})` on both lips of `z = iy` and on `z = e^{-iψ}`) is
bounded and bounded away from zero, `G_μ(0) = 1`, extends holomorphically across `0` as `exp L` with
`L(z) = τ₁(μ) z - 8 ℓ_μ(0) z² + τ₃(μ) z³ + O(z⁴)`, `ℓ_μ(0) = √2 μ/(e^{4μ arsinh 1} - 1)`; and the stated values of
`τ₁, τ₃` at `μ = 1/2, 1, 2, 3` hold, with `m_1 = 8/√15 · arctan(√15/5)`, `m_3 = 8/√7 · arctan(1/√7)`
(`M14`, `M34` in `CtuTable`). -/
theorem ctu_piece4 {μ : ℝ} (hμ : 0 < μ) :
    GA4 (Aexp μ) 0 = 1 ∧
    (∃ c C : ℝ, 0 < c ∧ ∀ z ∈ closure halfDisc \ {Complex.I, -Complex.I},
      c ≤ ‖GA4 (Aexp μ) z‖ ∧ ‖GA4 (Aexp μ) z‖ ≤ C) ∧
    (∀ y : ℝ, y ∈ Ioo (0 : ℝ) 1 →
      ‖GA4 (Aexp μ) (Complex.I * (y : ℂ))‖ =
          (1 - Real.exp (-4 * π * μ * xOf y)) / (1 - Real.exp (-4 * π * μ * xiStar)) ∧
        ‖GA4 (Aexp μ) ((1 - Complex.I * (y : ℂ)) / (1 + Complex.I * (y : ℂ)))‖ =
          (1 - Real.exp (-4 * π * μ * xOf y)) / (1 - Real.exp (-4 * π * μ * xiStar))) ∧
    (∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball (0 : ℂ) ρ) ∧
      (∀ z ∈ closure halfDisc \ {Complex.I, -Complex.I}, ‖z‖ < ρ →
        GA4 (Aexp μ) z = Complex.exp (L z)) ∧ L 0 = 0 ∧
      (fun z : ℂ => L z - ((tau1 μ : ℂ) * z +
        ((-8 * (√2 * μ / (Real.exp (4 * μ * Real.arsinh 1) - 1)) : ℝ) : ℂ) * z ^ 2 +
        (tau3 μ : ℂ) * z ^ 3)) =O[𝓝 0] fun z => z ^ 4) ∧
    (tau1 (1 / 2) = 2 - 4 * √2 * xiStar ∧ tau3 (1 / 2) = 14 / 3 - 16 / (3 * π) - 4 * √2 / 3 * xiStar ∧
      tau1 1 = 2 + 4 / π - 8 * √2 * xiStar ∧ tau3 1 = 14 / 3 - 76 / (9 * π) - 8 * √2 / 3 * xiStar ∧
      tau1 2 = 2 + 4 / π + 16 * √3 / 9 - 16 * √2 * xiStar ∧
      tau3 2 = 14 / 3 - 428 / (9 * π) + 592 * √3 / 81 - 16 * √2 / 3 * xiStar ∧
      tau1 3 = 2 + 4 / π + 8 * (M14 + M34) / π - 24 * √2 * xiStar ∧
      tau3 3 = 14 / 3 - 36004 / (315 * π) + 968 * M14 / (45 * π) + 1544 * M34 / (21 * π) -
        8 * √2 * xiStar) := by
  have hA : JetAmplitude (Aexp μ) := jetAmplitude_one_sub_exp hμ
  obtain ⟨-, -, -, -, hb, -, -, -, -, hmod, -⟩ := CtuJetsStatement.ctu_jets_a hA
  refine ⟨GA4_zero hA, hb, fun y hy => ?_, ?_, tau1_half, tau3_half, tau1_one, tau3_one, tau1_two,
    tau3_two, tau1_three, tau3_three⟩
  · exact hmod y hy
  · obtain ⟨ρ', hρ', -, L', hL', -, hLG', hL0, hO'⟩ := exists_lfPoisson_extension hA
    refine ⟨ρ', hρ', L', hL', hLG', hL0, ?_⟩
    have e1 : (8 * I1Amp (Aexp μ) / π : ℝ) = tau1 μ := by unfold tau1; ring
    have e3 : (-(24 * I1Amp (Aexp μ) / π) - 128 * I3Amp (Aexp μ) / (3 * π) : ℝ) = tau3 μ := by
      unfold tau3; ring
    have e2 : (-(8 * ellAmp (Aexp μ) 0) : ℝ) = -8 * (√2 * μ / (Real.exp (4 * μ * Real.arsinh 1) - 1)) := by
      rw [ellAmp_Aexp_zero hμ]; ring
    rw [e1, e2, e3] at hO'
    exact hO'

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuPiece4Statement.ctu_piece4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctu_piece4

end FormalResearch.ModularBootstrap.FiveTerm.CtuPiece4Statement
