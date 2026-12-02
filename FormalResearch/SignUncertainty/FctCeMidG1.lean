module

public import FormalResearch.SignUncertainty.FctCEG1Mid
public import FormalResearch.SignUncertainty.FctCeMidPos

/-!
# The CE `g₁` middle-band hypothesis

`FctG1MidHyp .ce` (the `g₁` input of the CE `-h_c` middle-band positivity `fct_ce_negh_mid_pos`) holds for the
CE `g₁` multiplier `ctWg1K .ce (-1)`, by the star-shaped middle-band bound `ctWg1K_ce_mid_bound`
(paper `fct:hg1-ce-mid`, in its weaker star-shaped form).
-/

@[expose] public section

open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

/-- **CE `g₁` middle-band hypothesis discharged** (`fct:hg1-ce-mid`, star-shaped form): the CE `g₁` density
`normDensity (ctWg1K .ce (-1) c) c ξ` satisfies `FctG1MidHyp .ce`, with the unscaled linear argument
`-β₁ S + β₁ θ_-'(0)/π² ς` and error `O(c^{-13/24} + c^{-1/6} L^{3/4})` from `ctWg1K_ce_mid_bound`. -/
theorem fctG1MidHyp_ce : FctG1MidHyp .ce (fun _ c ξ => normDensity (ctWg1K .ce (-1) c) c ξ) := by
  obtain ⟨c_g, C_g, hcg64, hCg0, hg1⟩ := ctWg1K_ce_mid_bound 1 le_rfl
  refine ⟨fun ε c ξ => -(ceBeta1 * hbS c ξ) + ceBeta1 * (deriv (outerTheta ε) 0 / π ^ 2) * liftEps c,
    0, C_g, c_g, le_rfl, hCg0.le, hcg64, fun {ε c ξ} hε hc hξ hS1 hL_hi => ?_⟩
  have hε' : ε = -1 := hε
  subst hε'
  have h1 := (abs_le.mp (hg1 (ε := -1) hc hξ hS1 hL_hi)).2
  have hc0 : 0 < c := by linarith only [hcg64, hc]
  have hL_nn : 0 ≤ Real.log (π ^ 2 * ξ) := by
    have he := hb_L_eq (ξ := ξ) hc0
    rw [he]
    have := liftEps_pos hc0
    positivity
  have hterm0 : 0 ≤ C_g * (c ^ (-1 : ℝ) * Real.log (π ^ 2 * ξ) ^ (-(1 / 2 : ℝ))) := by positivity
  refine ⟨by simp, ?_⟩
  dsimp only
  nlinarith only [h1, hterm0]

/-- info: 'FormalResearch.SignUncertainty.fctG1MidHyp_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fctG1MidHyp_ce

end FormalResearch.SignUncertainty
