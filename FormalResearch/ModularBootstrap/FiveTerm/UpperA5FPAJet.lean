module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPHypA

/-! # A5 assembly: the jet of the site-model weight `A` at `0`

From the Taylor clause `‖A u - α - β u‖ ≤ D (1 + ‖u‖²) + η` on `B(0,R)` and `0 < W < R`: `‖A 0 - α‖ ≤ D + η` and (Cauchy on the disc of radius `W`)
`‖A'(0) - β‖ ≤ (D (1 + W²) + η)/W`.  Class: proved. -/

@[expose] public section

open Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPAJet

theorem A_jet {A : ℂ → ℂ} {R D η W : ℝ} {α β : ℂ} (hA : DifferentiableOn ℂ A (ball 0 R))
    (hE : ∀ u ∈ ball (0 : ℂ) R, ‖A u - α - β * u‖ ≤ D * (1 + ‖u‖ ^ 2) + η) (hW : 0 < W) (hWR : W < R) :
    ‖A 0 - α‖ ≤ D + η ∧ ‖deriv A 0 - β‖ ≤ (D * (1 + W ^ 2) + η) / W := by
  have hR : 0 < R := hW.trans hWR
  constructor
  · have := hE 0 (mem_ball_self hR)
    simpa using this
  · set f : ℂ → ℂ := fun u => A u - α - β * u with hf
    have hfd : DifferentiableOn ℂ f (ball 0 R) :=
      ((hA.sub_const α).sub ((differentiableOn_const β).mul differentiableOn_id))
    have hsub : closedBall (0 : ℂ) W ⊆ ball (0 : ℂ) R := closedBall_subset_ball hWR
    have hdc : DiffContOnCl ℂ f (ball (0 : ℂ) W) :=
      (hfd.mono (by rw [closure_ball _ hW.ne']; exact hsub)).diffContOnCl
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ)) (R := W) (f := f) hW hdc
      (C := D * (1 + W ^ 2) + η) (fun z hz => by
        have hz' := hE z (hsub (sphere_subset_closedBall hz))
        have hn : ‖z‖ = W := by simpa using hz
        simpa [hf, hn] using hz')
    have hd0 : deriv f 0 = deriv A 0 - β := by
      have hAd : HasDerivAt A (deriv A 0) 0 :=
        (hA.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasDerivAt
      have h1 : HasDerivAt f (deriv A 0 - β * 1) 0 :=
        (hAd.sub_const α).sub ((hasDerivAt_id (0 : ℂ)).const_mul β)
      rw [h1.deriv]; ring
    rwa [hd0] at hb

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPAJet.A_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms A_jet

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPAJet
