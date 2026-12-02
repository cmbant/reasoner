/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacPhaseB
public import FormalResearch.SignUncertainty.FctWarpMacAmpE
public import FormalResearch.SignUncertainty.FctWarpMacSurgeryGen

/-!
# Macroscopic band `fct:warp-asymp` (3): phase and amplitude of the saddle integrand in normal form

* `sadPhase = Φ̃ + (L - L₁) t + B(t)/c` has derivative `L - R̃` on `t > 0` (`sadPhase_hasDerivAt`): the half-line integrand is
  `exp(i (c Φ_L - π/4)) · concreteEdgeAmp = e^{-iπ/4} e^{i c Ψ} · E · (1 + ζ)`, `Ψ = sadPhase`;
* `edgeAmp_eq`: on `0 < t < 1/4`, `concreteEdgeAmp K4 c L₁ α t = E(t) e^{iB(t)} (1 + zetaM c L₁ t)` with the real factor
  `E(t) = (π²/12) t^{-1/2} (1 + ampPsi K4 c α t)` (`ampE`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- The total phase `Ψ = Φ̃ + (L - L₁) t + B/c`. -/
noncomputable def sadPhase (kind : StripKernelChoice) (K4 ε c L1 α L t : ℝ) : ℝ :=
  concretePhiTildeK kind K4 ε c t (L1, α) + (L - L1) * t + binetPhase c t / c

/-- The real factor `E(t) = (π²/12) t^{-1/2} (1 + ψ)` of the edge amplitude. -/
noncomputable def ampE (kind : StripKernelChoice) (K4 c α t : ℝ) : ℝ :=
  π ^ 2 / 12 * t ^ (-(1 / 2 : ℝ)) * (1 + ampPsi kind K4 c α t)

lemma sadPhase_hasDerivAt (kind : StripKernelChoice) {K4 ε c L1 α L t : ℝ} (hK4 : 1 ≤ K4) (hc : 1 ≤ c)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose) (ht : 0 < t) :
    HasDerivAt (sadPhase kind K4 ε c L1 α L) (L - farRt kind K4 ε c α t) t := by
  have hc0 : 0 < c := by linarith only [hc]
  have hΦ_cd : ContDiffOn ℝ ∞ (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α)) (Ioi 0) :=
    concretePhiTilde_contDiffOnK kind hK4 hc0 hτD
  have hΦ_hd : HasDerivAt (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α))
      (deriv (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α)) t) t :=
    ((hΦ_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ => (L - L1) * t) (L - L1) t := by
    simpa using (hasDerivAt_id t).const_mul (L - L1)
  have hB : HasDerivAt (binetPhase c) (deriv (binetPhase c) t) t :=
    ((binetPhase_contDiff kind hc).differentiable (by simp) t).hasDerivAt
  have htot : HasDerivAt (sadPhase kind K4 ε c L1 α L)
      (deriv (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α)) t + (L - L1) + deriv (binetPhase c) t / c) t :=
    (hΦ_hd.add hlin).add (hB.div_const c)
  refine htot.congr_deriv ?_
  rw [concretePhiTilde_deriv_eqK kind hK4 hc0 hτD ht]
  unfold farRt farRK
  field_simp
  ring

lemma edgeAmp_eq (kind : StripKernelChoice) {K4 c L1 α t : ℝ} (ht : 0 < t) (ht4 : t < 1 / 4) :
    concreteEdgeAmpK kind K4 c L1 α t =
      ((ampE kind K4 c α t : ℝ) : ℂ) * Complex.exp (Complex.I * ((binetPhase c t : ℝ) : ℂ)) *
        (1 + zetaM c L1 t) := by
  have hG := warpAmpScal_eq_Ioc ht ht4
  have hψ : (π ^ 2 / 12) * (1 + ampPsi kind K4 c α t) = warpGK kind t * Real.exp (ampXK kind K4 c α t) := by
    unfold ampPsi
    have : (π ^ 2 / 12 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hE : ampE kind K4 c α t = t ^ (-(1 / 2 : ℝ)) * (warpGK kind t * Real.exp (ampXK kind K4 c α t)) := by
    unfold ampE; rw [← hψ]; ring
  have hbin : binetDiff c (Complex.I * (t : ℂ)) =
      (((binetDiff c (Complex.I * (t : ℂ))).re : ℝ) : ℂ) + ((binetPhase c t : ℝ) : ℂ) * Complex.I := by
    unfold binetPhase; exact (Complex.re_add_im _).symm
  have hws : warpAmpScalK kind t = t ^ (-(1 / 2 : ℝ)) * warpGK kind t := by
    rw [warpAmpScalK_eq_mul_kindRho kind ht, hG]; unfold warpGK warpG; ring
  simp only [concreteEdgeAmpK]
  unfold zetaM
  have hex : Complex.exp (binetDiff c (Complex.I * (t : ℂ)) +
        ((vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) t : ℝ) : ℂ)) =
      ((Real.exp (ampXK kind K4 c α t) : ℝ) : ℂ) * Complex.exp (Complex.I * ((binetPhase c t : ℝ) : ℂ)) := by
    rw [hbin, show (((binetDiff c (Complex.I * (t : ℂ))).re : ℝ) : ℂ) + ((binetPhase c t : ℝ) : ℂ) * Complex.I +
        ((vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) t : ℝ) : ℂ) =
        ((ampXK kind K4 c α t : ℝ) : ℂ) + Complex.I * ((binetPhase c t : ℝ) : ℂ) by
      unfold ampXK; push_cast; ring, Complex.exp_add, Complex.ofReal_exp]
  unfold warpAmpScalK at hws
  rw [hex, hws, hE]
  push_cast
  rw [mul_div_assoc]
  ring

/-- info: 'FormalResearch.SignUncertainty.edgeAmp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeAmp_eq

/-- info: 'FormalResearch.SignUncertainty.sadPhase_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sadPhase_hasDerivAt

end FormalResearch.SignUncertainty
