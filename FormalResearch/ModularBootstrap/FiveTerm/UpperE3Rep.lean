module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Inst

/-!
# The Hankel representation as an edge integral (`E3`, `cts:SDV-upper`)

`-ĥ_0 e^{c'L} = √(2c'/(3x)) ∫_{E_+} e^{-iπ/4} A e^{c'φ_x}` when this edge integral is real (it is, by the edge reflection):
conjugation turns `conj A · e^{i c' φ_dual}` into `e^{-iπ/4}` times the conjugate of the saddle integrand.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Comb

/-- The conjugated representation integral equals `e^{-iπ/4}` times the conjugate of the edge integral. -/
lemma rep_integral_eq {δ C₃ C₄ : ℝ} (hΦ : EdgePhaseData δ C₃ C₄ edgePhi0Blaschke) (hδ : 0 ≤ δ)
    (x n : ℝ) (A : ℂ → ℂ) :
    (∫ v : ℝ, starRingEnd ℂ (A ((v : ℂ) + Complex.I / 2)) *
        Complex.exp (Complex.I * ((n * phiDual v x : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * (π / 4 : ℂ)) * starRingEnd ℂ (edgeIntegral edgePhi0Blaschke x n A) := by
  unfold edgeIntegral
  rw [← integral_conj, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [saddleIntegrand]
  rw [phiX_edge hΦ hδ x v]
  have h1 : starRingEnd ℂ (Complex.exp (-Complex.I * (π / 4 : ℂ))) = Complex.exp (Complex.I * (π / 4 : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1; simp [map_mul, map_div₀, Complex.conj_ofReal, map_ofNat]
  have h2 : starRingEnd ℂ (Complex.exp ((n : ℂ) * -(Complex.I * (phiDual v x : ℂ)))) =
      Complex.exp ((n : ℂ) * (Complex.I * (phiDual v x : ℂ))) := by
    rw [← Complex.exp_conj]; congr 1; simp [map_mul, Complex.conj_ofReal]
  rw [map_mul, map_mul, h1, h2]
  have h3 : Complex.exp (Complex.I * ((n * phiDual v x : ℝ) : ℂ)) = Complex.exp ((n : ℂ) * (Complex.I * (phiDual v x : ℂ))) := by
    congr 1; push_cast; ring
  rw [h3]
  have h4 : Complex.exp (-Complex.I * (π / 4 : ℂ)) * Complex.exp (Complex.I * (π / 4 : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (-(starRingEnd ℂ (A ((v : ℂ) + Complex.I / 2)) * Complex.exp ((n : ℂ) * (Complex.I * (phiDual v x : ℂ))))) * h4

/-- **The representation with a real edge integral**: if `R = (√(2c'/(3x)) e^{iπ/4}) ∫ conj A e^{i c' φ_dual}` and the edge integral
of `A` is the real number `r`, then `R = √(2c'/(3x)) r`. -/
lemma rep_eq_of_real {δ C₃ C₄ : ℝ} (hΦ : EdgePhaseData δ C₃ C₄ edgePhi0Blaschke) (hδ : 0 ≤ δ)
    {x n R r : ℝ} {A : ℂ → ℂ}
    (hrep : (R : ℂ) = (Real.sqrt (2 * n / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
      ∫ v : ℝ, starRingEnd ℂ (A ((v : ℂ) + Complex.I / 2)) *
        Complex.exp (Complex.I * ((n * phiDual v x : ℝ) : ℂ)))
    (hE : edgeIntegral edgePhi0Blaschke x n A = (r : ℂ)) : R = Real.sqrt (2 * n / (3 * x)) * r := by
  rw [rep_integral_eq hΦ hδ x n A, hE, Complex.conj_ofReal] at hrep
  have h4 : Complex.exp ((π : ℂ) * Complex.I / 4) * Complex.exp (-Complex.I * (π / 4 : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : (π : ℂ) * Complex.I / 4 + -Complex.I * (π / 4 : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have : (R : ℂ) = ((Real.sqrt (2 * n / (3 * x)) * r : ℝ) : ℂ) := by
    rw [hrep]; push_cast
    linear_combination ((Real.sqrt (2 * n / (3 * x)) : ℂ) * (r : ℂ)) * h4
  exact_mod_cast this

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
