module

public import FormalResearch.SignUncertainty.FineOrderSignedDiv

/-!
# Analytic secant interpolation in the upper CFU chart

The interpolation in the proof of C11 (2), `cts:regI-vdC`, works even when the
cubic saddle node and the squared branch node coincide. The existing Cauchy
divided differences supply the coefficients and their bounds on smaller discs.
This file concerns the interpolation step for a given holomorphic amplitude.
-/

@[expose] public section

open Complex Metric Set
open FormalResearch.SignUncertainty.FineOrderSigned

namespace FormalResearch.ModularBootstrap.FiveTerm

/-- C11 (2), `cts:regI-vdC`: the leading and secant coefficients of the even part
and the leading coefficient of the odd part, with holomorphic remainders.
The two Cauchy radii permit a second division even at a repeated node. -/
theorem upperCfu_secant
    {E O : ℂ → ℂ} {R S T : ℝ} (hR : 0 < R) (hRS : R < S) (hST : S < T)
    (hE : DifferentiableOn ℂ E (ball 0 T)) (hO : DifferentiableOn ℂ O (ball 0 T))
    {a σ : ℂ} (h₁ : -a ∈ ball (0 : ℂ) R) (h₂ : -σ ^ 2 ∈ ball (0 : ℂ) R) :
    let Qsec := divQ E S (-a) (-σ ^ 2)
    let Rev := divQ (divQ E S (-a)) R (-σ ^ 2)
    let Qodd := divQ O S (-a)
    DifferentiableOn ℂ Rev (ball 0 R) ∧ DifferentiableOn ℂ Qodd (ball 0 S) ∧
    ∀ s : ℂ, s ^ 2 ∈ ball (0 : ℂ) R →
      E (s ^ 2) + I * s * O (s ^ 2) =
        E (-a) + (s ^ 2 + a) * Qsec + (s ^ 2 + a) * (s ^ 2 + σ ^ 2) * Rev (s ^ 2) +
        I * s * O (-a) + I * s * (s ^ 2 + a) * Qodd (s ^ 2) := by
  have hsub : ball (0 : ℂ) R ⊆ ball 0 S := ball_subset_ball hRS.le
  have hS := hR.trans hRS
  have hD := differentiableOn_divQ_fst hS hST hE (hsub h₁)
  refine ⟨differentiableOn_divQ_fst hR hRS hD h₂,
    differentiableOn_divQ_fst hS hST hO (hsub h₁), ?_⟩
  intro s hs
  have he := divQ_eq hS hST hE (hsub h₁) (hsub hs)
  have hd := divQ_eq hR hRS hD h₂ hs
  have ho := divQ_eq hS hST hO (hsub h₁) (hsub hs)
  rw [sub_eq_iff_eq_add.mp he, sub_eq_iff_eq_add.mp hd, sub_eq_iff_eq_add.mp ho]
  ring

/-- C11 (2), `cts:regI-vdC`: uniform bounds for the second even difference
and the first odd difference on a smaller disc. -/
theorem upperCfu_secant_remainder_bound {E O : ℂ → ℂ} {r R S M N : ℝ}
    (hR : 0 < R) (hrR : r < R) (hRS : R < S)
    (hE : ∀ z ∈ sphere (0 : ℂ) S, ‖E z‖ ≤ M)
    (hO : ∀ z ∈ sphere (0 : ℂ) S, ‖O z‖ ≤ N)
    {a σ q : ℂ} (h₁ : ‖-a‖ ≤ r) (h₂ : ‖-σ ^ 2‖ ≤ r) (hq : ‖q‖ ≤ r) :
    ‖divQ (divQ E S (-a)) R (-σ ^ 2) q‖ ≤ R * (S * M / (S - R) ^ 2) / (R - r) ^ 2 ∧
    ‖divQ O S (-a) q‖ ≤ S * N / (S - r) ^ 2 := by
  have hS := hR.trans hRS
  refine ⟨norm_divQ_le hR hrR (fun z hz => ?_) h₂ hq,
    norm_divQ_le hS (hrR.trans hRS) hO h₁ hq⟩
  exact norm_divQ_le hS hRS hE (h₁.trans hrR.le) (mem_sphere_zero_iff_norm.mp hz).le

/-- C11 (2), `cts:regI-vdC`: the phase cross term removed from the leading and
secant coefficients. The first term on the right vanishes at both nodes. -/
theorem upperCfu_cross_term (q a â σ : ℂ) :
    q * (q + a) = (q + â) * (q + σ ^ 2) + (q + â) * (a - â - σ ^ 2) - â * (a - â) := by
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_secant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_secant

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_secant_remainder_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_secant_remainder_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_cross_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_cross_term

end FormalResearch.ModularBootstrap.FiveTerm
