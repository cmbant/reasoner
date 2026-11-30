module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Descent
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpPhase
public import FormalResearch.ModularBootstrap.Upper.Saddle.EdgePhaseZero

/-!
# The saddle phase on the edge (`E3`, `cts:SDV-upper`)

For `Φ₀ = edgePhi0Blaschke` with `EdgePhaseData`: `Φ₀(v + i/2) = -(4πi/3) ∫_0^v F` and hence
`φ_x(v + i/2) = -i · phiDual v x`, so `φ_x(-v + i/2) = conj φ_x(v + i/2)` (edge reflection of the exponential factor).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm

lemma edgePhi0Blaschke_half_I : edgePhi0Blaschke (Complex.I / 2) = 0 := by
  unfold edgePhi0Blaschke
  simp [phiZeta_half_I]

lemma edgePhi0Blaschke_edge {δ C₃ C₄ : ℝ} (hΦ : EdgePhaseData δ C₃ C₄ edgePhi0Blaschke) (hδ : 0 ≤ δ) (v : ℝ) :
    edgePhi0Blaschke ((v : ℂ) + Complex.I / 2) =
      -(4 * (π : ℂ) * Complex.I / 3) * ((∫ u in (0 : ℝ)..v, edgeF u : ℝ) : ℂ) := by
  let G : ℝ → ℂ := fun v => edgePhi0Blaschke ((v : ℂ) + Complex.I / 2) +
    (4 * (π : ℂ) * Complex.I / 3) * ((∫ u in (0 : ℝ)..v, edgeF u : ℝ) : ℂ)
  have hcontF : Continuous edgeF := continuous_iff_continuousAt.mpr fun v => (hasDerivAt_edgeF v).continuousAt
  have hG : ∀ v : ℝ, HasDerivAt G 0 v := by
    intro v
    have hΦd : HasDerivAt edgePhi0Blaschke (deriv edgePhi0Blaschke ((v : ℂ) + Complex.I / 2))
        ((v : ℂ) + Complex.I / 2) :=
      ((hΦ.holo _ (mem_edgeStrip_edge hδ v)).differentiableAt).hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => edgePhi0Blaschke ((t : ℂ) + Complex.I / 2))
        (deriv edgePhi0Blaschke ((v : ℂ) + Complex.I / 2)) v :=
      (HasDerivAt.comp_add_const (v : ℂ) (Complex.I / 2) hΦd).comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ => ∫ u in (0 : ℝ)..t, edgeF u) (edgeF v) v :=
      intervalIntegral.integral_hasDerivAt_right (hcontF.intervalIntegrable _ _)
        hcontF.aestronglyMeasurable.stronglyMeasurableAtFilter hcontF.continuousAt
    have h3 := (h2.ofReal_comp).const_mul (4 * (π : ℂ) * Complex.I / 3)
    have := h1.add h3
    refine this.congr_deriv ?_
    rw [hΦ.deriv_edge v]
    ring
  have hconst : G v = G 0 := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt)
    (fun t => (hG t).deriv) v 0
  have h0 : G 0 = 0 := by
    simp only [G, Complex.ofReal_zero, zero_add, intervalIntegral.integral_same, Complex.ofReal_zero,
      mul_zero, add_zero]
    exact edgePhi0Blaschke_half_I
  have : edgePhi0Blaschke ((v : ℂ) + Complex.I / 2) +
      (4 * (π : ℂ) * Complex.I / 3) * ((∫ u in (0 : ℝ)..v, edgeF u : ℝ) : ℂ) = 0 := by
    have := hconst.trans h0
    simpa [G] using this
  linear_combination this

/-- The saddle phase on the edge: `φ_x(v + i/2) = -i · phiDual v x`. -/
lemma phiX_edge {δ C₃ C₄ : ℝ} (hΦ : EdgePhaseData δ C₃ C₄ edgePhi0Blaschke) (hδ : 0 ≤ δ) (x v : ℝ) :
    phiX edgePhi0Blaschke x ((v : ℂ) + Complex.I / 2) = -(Complex.I * (phiDual v x : ℂ)) := by
  unfold phiX
  rw [edgePhi0Blaschke_edge hΦ hδ v]
  have hint : (∫ u in (0 : ℝ)..v, (edgeF u - x)) = (∫ u in (0 : ℝ)..v, edgeF u) - v * x := by
    rw [intervalIntegral.integral_sub]
    · simp
    · exact (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_edgeF t).continuousAt).intervalIntegrable _ _
    · exact intervalIntegrable_const
  have e : phiDual v x = 4 * π / 3 * ((∫ u in (0 : ℝ)..v, edgeF u) - v * x) := by
    unfold phiDual; rw [hint]
  rw [e]
  push_cast
  ring

lemma phiX_edge_neg {δ C₃ C₄ : ℝ} (hΦ : EdgePhaseData δ C₃ C₄ edgePhi0Blaschke) (hδ : 0 ≤ δ) (x v : ℝ) :
    phiX edgePhi0Blaschke x ((-v : ℂ) + Complex.I / 2) =
      starRingEnd ℂ (phiX edgePhi0Blaschke x ((v : ℂ) + Complex.I / 2)) := by
  have e : (-v : ℂ) + Complex.I / 2 = (((-v : ℝ)) : ℂ) + Complex.I / 2 := by push_cast; ring
  rw [e, phiX_edge hΦ hδ, phiX_edge hΦ hδ, phiDual_neg]
  simp [Complex.conj_ofReal]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
