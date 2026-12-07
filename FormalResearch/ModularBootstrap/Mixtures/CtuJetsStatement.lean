module

public import FormalResearch.ModularBootstrap.Mixtures.JetsComplexTaylor

/-!
# `ctu:jets` (a) (Lemma ctu.2) as a standalone statement

Part (a) of `constant_term_universality.tex`, Lemma ctu.2 for an amplitude `A` with the paper's hypotheses
(`JetAmplitude A`: real analytic on `[ξ_*, ∞)`, `0 < inf A ≤ sup A < ∞`, bounded derivative), with
`f = logAmp A`, `ℓ = ellAmp A`, `P = pCoord`, `L_f = lfPoisson f` and `G_{A,4} = GA4 A` (the strip transform
`exp h̄_{a_Rel A}(s(z))`).  Parts (b) and (c) are `g1OutWA_eq`, `g3OutWA_eq`, `goutWA_sigma_formula`.
Class: proved.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory Asymptotics
open scoped Real
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter

namespace FormalResearch.ModularBootstrap.Mixtures.CtuJetsStatement

/-- **`ctu:jets` (a)** (Lemma ctu.2), for every `JetAmplitude A`:

* `f' = t ℓ` (`ℓ = f'/t`), and `I₁(A) = ∫₀^∞ ℓ`, `I₃(A) = ∫₀^∞ (ℓ - ℓ(0))/t²` converge absolutely;
* `G_{A,4}(z) = exp L_f(P(z))` on `Ω`, with `Re P > 0` on `Ω`;
* `G_{A,4}` is bounded and bounded away from zero on `closure Ω ∖ {±i}`, `G_{A,4}(z̄) = conj G_{A,4}(z)`,
  `G_{A,4} ∘ σ = G_{A,4}` (`σ z = (1-z)/(1+z)`), and extends holomorphically and without zeros across `z = 0` and `z = 1`;
* the boundary modulus is `A(x(y))/A(ξ_*)` on `z = iy` and on `z = e^{-iψ} = (1 - iy)/(1 + iy)`, `0 < y < 1`;
* `L_f(P(z)) = (8 I₁/π) z - 8 ℓ(0) z² + (-24 I₁/π - 128 I₃/(3π)) z³ + O(z⁴)` as complex `z → 0`, in the sense that
  `L_f ∘ P` extends to a function `L` holomorphic on a disc about `0` with this expansion (and `G_{A,4} = exp L` there). -/
theorem ctu_jets_a {A : ℝ → ℝ} (hA : JetAmplitude A) :
    (∀ t : ℝ, HasDerivAt (logAmp A) (t * ellAmp A t) t) ∧
    IntegrableOn (ellAmp A) (Ioi 0) ∧
    IntegrableOn (fun t => (ellAmp A t - ellAmp A 0) / t ^ 2) (Ioi 0) ∧
    (∀ z ∈ halfDisc, 0 < (pCoord z).re ∧ GA4 A z = Complex.exp (lfPoisson (logAmp A) (pCoord z))) ∧
    (∃ c C : ℝ, 0 < c ∧ ∀ z ∈ closure halfDisc \ {Complex.I, -Complex.I},
      c ≤ ‖GA4 A z‖ ∧ ‖GA4 A z‖ ≤ C) ∧
    (∀ z ∈ halfDisc, GA4 A (starRingEnd ℂ z) = starRingEnd ℂ (GA4 A z)) ∧
    (∀ z ∈ halfDisc, GA4 A (sigmaHD z) = GA4 A z) ∧
    (∃ (G0 : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ G0 (ball (0 : ℂ) ρ) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, G0 z ≠ 0) ∧
      ∀ z ∈ closure halfDisc \ {Complex.I, -Complex.I}, ‖z‖ < ρ → GA4 A z = G0 z) ∧
    (∃ (G1 : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ G1 (ball (1 : ℂ) ρ) ∧
      (∀ z ∈ ball (1 : ℂ) ρ, G1 z ≠ 0) ∧
      ∀ z ∈ closure halfDisc \ {Complex.I, -Complex.I}, ‖z - 1‖ < ρ → GA4 A z = G1 z) ∧
    (∀ y : ℝ, y ∈ Ioo (0 : ℝ) 1 →
      ‖GA4 A (Complex.I * (y : ℂ))‖ = A (xOf y) / A xiStar ∧
        ‖GA4 A ((1 - Complex.I * (y : ℂ)) / (1 + Complex.I * (y : ℂ)))‖ = A (xOf y) / A xiStar) ∧
    (∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball (0 : ℂ) ρ) ∧
      (∀ z ∈ halfDisc, ‖z‖ < ρ → L z = lfPoisson (logAmp A) (pCoord z)) ∧
      (∀ z ∈ closure halfDisc \ {Complex.I, -Complex.I}, ‖z‖ < ρ → GA4 A z = Complex.exp (L z)) ∧
      (fun z : ℂ => L z - (((8 * I1Amp A / π : ℝ) : ℂ) * z + ((-(8 * ellAmp A 0) : ℝ) : ℂ) * z ^ 2 +
        ((-(24 * I1Amp A / π) - 128 * I3Amp A / (3 * π) : ℝ) : ℂ) * z ^ 3)) =O[𝓝 0] fun z => z ^ 4) := by
  refine ⟨hasDerivAt_logAmp hA, integrableOn_ellAmp hA, integrableOn_ellAmp_sub hA,
    fun z hz => ⟨re_pCoord_pos hz, GA4_eq_exp_lfPoisson hA hz⟩, GA4_bounded hA,
    fun z hz => GA4_conj hA hz, fun z hz => GA4_sigma hA hz, GA4_local_zero hA, GA4_local_one hA,
    fun y hy => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := GA4_modulus hA hy
    exact ⟨h1, by rwa [conj_wPt] at h2⟩
  · obtain ⟨ρ, hρ, -, L, hL, hLp, hLG, -, hO⟩ := exists_lfPoisson_extension hA
    exact ⟨ρ, hρ, L, hL, hLp, hLG, hO⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.CtuJetsStatement.ctu_jets_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctu_jets_a

end FormalResearch.ModularBootstrap.Mixtures.CtuJetsStatement
