module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuPiece4Statement
public import FormalResearch.ModularBootstrap.Mixtures.JetsGoutTaylor
public import FormalResearch.ModularBootstrap.Mixtures.JetsEdgeModulus
public import FormalResearch.ModularBootstrap.Mixtures.JetsRegDetuningBridge

/-!
# `ctu:jets` (Lemma ctu.2), parts (a), (b), (c), as one statement

`constant_term_universality.tex`, Lemma ctu.2 for a weight `w ≥ 1` and a `JetAmplitude A`:

* (a) `CtuJetsStatement.ctu_jets_a` (the amplitude factor `G_{A,4} = exp L_f(P(z))` and its jets);
* (b) `G_outer^{(w,A)} = G_outer^{(w,1)} G_{A,4}`, boundary moduli `W_slit`, `W_edge`, `G(0) = 1`, the complex Taylor expansion
  of `log G_outer^{(w,A)}` with the closed forms of `g₁`, `g₃`, product additivity over a `FixedWeightProblem`
  (`ctu:g13`), and `c₀^*(w+1) - c₀^*(w) = ξ_*/(2√2)`;
* (c) the `σ`-quotient, the extension across `z = 0` (zero-free), and the phase-locked detuning ratio (`ctu:qy`).

The paper's `R^{(w)}` is written in Lean with `qHat` (`Ŝ(u(z))`, `cts:R-id`).  Class: proved.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory Asymptotics
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Mixtures
  FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.CtuTable
  FormalResearch.ModularBootstrap.Crossing

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuJetsFull

/-- **`ctu:jets` (Lemma ctu.2)**, parts (b) and (c) with (a), for `w ≥ 1` and `A : JetAmplitude`; `G = GoutWA w A`. -/
theorem ctu_jets (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    -- (a), `G_{A,4}`: identification with `exp L_f(P(z))`, bounds, symmetries, moduli, jets
    (∀ z ∈ halfDisc, GA4 A z = Complex.exp (lfPoisson (logAmp A) (pCoord z))) ∧
    (∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball (0 : ℂ) ρ) ∧
      (∀ z ∈ halfDisc, ‖z‖ < ρ → L z = lfPoisson (logAmp A) (pCoord z)) ∧
      (fun z : ℂ => L z - (((8 * I1Amp A / π : ℝ) : ℂ) * z + ((-(8 * ellAmp A 0) : ℝ) : ℂ) * z ^ 2 +
        ((-(24 * I1Amp A / π) - 128 * I3Amp A / (3 * π) : ℝ) : ℂ) * z ^ 3)) =O[𝓝 0] fun z => z ^ 4) ∧
    -- (b), the outer function: factorisation, normalisation, moduli
    (∀ z ∈ closure halfDisc \ singPts, GoutWA w A z = GoutWA w (fun _ => 1) z * GA4 A z) ∧
    GoutWA w A 0 = 1 ∧
    (∀ y : ℝ, y ∈ Ioo (0 : ℝ) 1 →
      ‖GoutWA w A (Complex.I * (y : ℂ))‖ = WslitWA w A y ∧
        ‖GoutWA w A (starRingEnd ℂ (wPt y))‖ =
          (√(vOf y ^ 2 + 1 / 4) / xiStar) ^ ((w : ℝ) - 1 / 2) * (A (xOf y) / A xiStar) *
            (√y * (1 + y ^ 2) ^ (3 / 2 : ℝ)) / (2 * √2 * (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4))) ∧
    -- (b), `log G = g₁ z + g₂ z² + g₃ z³ + O(z⁴)` and the closed forms
    (∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball (0 : ℂ) ρ) ∧
      (∀ z ∈ closure halfDisc, ‖z‖ < ρ → GoutWA w A z = Complex.exp (L z)) ∧ L 0 = 0 ∧
      (fun z : ℂ => L z - (((g1OutWA w hw hA : ℝ) : ℂ) * z + ((g2OutWA w hw hA : ℝ) : ℂ) * z ^ 2 +
        ((g3OutWA w hw hA : ℝ) : ℂ) * z ^ 3)) =O[𝓝 0] fun z => z ^ 4) ∧
    g1OutWA w hw hA = 2 * (w : ℝ) - 3 - 2 / π + 8 * I1Amp A / π ∧
    g3OutWA w hw hA = 7 / 3 * (2 * (w : ℝ) - 3) - 10 / (9 * π) - 24 * I1Amp A / π -
      128 * I3Amp A / (3 * π) ∧
    (alphaTip * g1OutWA (w + 1) (Nat.le_add_left 1 w) hA - alphaTip * g1OutWA w hw hA = xiStar / (2 * √2)) ∧
    -- (b), products `A = Q(e^{-4πx})` of a fixed-weight problem (`ctu:g13`)
    (∀ prob : FixedWeightProblem,
      g1OutWA prob.w prob.hw (jetAmplitude_nullAmp prob) =
          2 * (prob.w : ℝ) - 3 - 2 / π + ∑ l, tau1 (prob.μ l) ∧
        g3OutWA prob.w prob.hw (jetAmplitude_nullAmp prob) =
          7 / 3 * (2 * (prob.w : ℝ) - 3) - 10 / (9 * π) + ∑ l, tau3 (prob.μ l)) ∧
    -- (c), the `σ`-quotient and the phase-locked detuning ratio (`ctu:qy`)
    (∀ z ∈ halfDisc, GoutWA w A (sigmaHD z) / GoutWA w A z =
      (1 / (2 * (√2 : ℝ) : ℂ)) * z ^ (1 / 2 : ℂ) * (1 + z) ^ (7 / 2 : ℂ) * (1 - z) ^ (-1 / 2 : ℂ) *
        (qHat z) ^ (((2 * ((w - 1 : ℕ) : ℝ) + 1) / 2 : ℝ) : ℂ)) ∧
    (∀ y : ℝ, y ∈ Ioo (0 : ℝ) 1 →
      KedgeW w y * fStar (GoutWA w A) (starRingEnd ℂ (wPt y)) =
        (qDet y : ℂ) * fStar (GoutWA w A) (Complex.I * (y : ℂ)) ∧
      ‖fStar (GoutWA w A) (Complex.I * (y : ℂ)) +
          KedgeW w y * fStar (GoutWA w A) (starRingEnd ℂ (wPt y))‖ =
        (1 + 4 * y ^ 2 / (1 + y ^ 2) ^ 2) * ‖fStar (GoutWA w A) (Complex.I * (y : ℂ))‖) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ρ, hρ, L, hL, hLp, -, hO⟩ := CtuJetsStatement.ctu_jets_a hA
  refine ⟨fun z hz => GA4_eq_exp_lfPoisson hA hz, ⟨ρ, hρ, L, hL, hLp, hO⟩,
    fun z hz => goutWA_factor w hA hz, goutWA_zero w hA,
    fun y hy => ⟨goutWA_modulus w hw hA hy, goutWA_edge_modulus w hw hA hy⟩,
    exists_log_GoutWA_taylor hw hA, g1OutWA_eq hw hA, g3OutWA_eq hw hA, c0Star_WA_succ hw hA,
    fun prob => ⟨g1_prob prob, g3_prob prob⟩, fun z hz => goutWA_sigma_formula hw hA hz,
    fun y hy => ⟨coupling_fStar (goutWA_outerDatum_g1OutWA w hw hA) hy, fStar_detuning_WA w hw hA hy⟩⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuJetsFull.ctu_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctu_jets

end FormalResearch.ModularBootstrap.FiveTerm.CtuJetsFull
