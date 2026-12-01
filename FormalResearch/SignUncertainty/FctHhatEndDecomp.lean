/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatEndTaylor
public import FormalResearch.SignUncertainty.FctInnerEdgeK

/-!
# `ĥ` macroscopic band: exact factorisation of the endpoint integrand (`fct:hhat-mac`)

For `0 < τ ≤ 2 τ₁`, `τ < 1/4` the integrand `e^{i(cΦ_L - π/4)} · hhatMacAmp` of the `ĥ` phase integral equals
`(c⁻¹ + iτ)^{-1/2} · F(τ) S(τ) · e^{-iζ} · e^{w(τ)} · e^{icuτ}` with `F(τ) = Φ̂_c^{CE}(1 - iτ)`, `S = hhatSfun`, `ζ = (π²/36) c τ³`,
`w = macW` (the compensator, Binet and phase-defect exponent of the `-h` endpoint factorisation `macEnd_decomp`) and `u = L - θ₁/c`.
The new input is the inner form of the compensator, `exp_vTotal_inner`: `e^{v} = r₀⁻¹ e^{-K₄τ⁴ + v₁ + ατ²}`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD
  FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- Inner form of the total compensator: `e^{v(τ)} = r₀(τ)⁻¹ e^{-K₄τ⁴ + v₁(τ) + ατ²}` on `0 < τ ≤ 2τ₁`. -/
lemma exp_vTotal_inner (kind : StripKernelChoice) {K4 c α τ : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose)
    (hα : |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2 * c ^ (-(1 / 4 : ℝ))) :
    Real.exp (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) τ) =
      (stripR0 kind τ)⁻¹ * Real.exp (-K4 * τ ^ 4 + v1 kind K4 c (c ^ (-(1 / 4 : ℝ))) τ + α * τ ^ 2) := by
  set τ₁ := c ^ (-(1 / 4 : ℝ))
  have hτ₁_pos : 0 < τ₁ := Real.rpow_pos_of_pos hc _
  have hcτ : τ₁ ^ 4 * c = 1 := by
    have : τ₁ ^ 4 = c⁻¹ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num [Real.rpow_neg_one]
    rw [this]; field_simp
  obtain ⟨hτD_pos, hτD_le, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmain⟩ :=
    (fct_comp_D_part1 kind).choose_spec
  have hb := hmain hK4 hc hτ₁_pos hτ₁ hcτ hα
  have hv_inner := (hb.2.2.2.2.2.1 τ (by rw [abs_of_pos hτ0]; exact hτ2)).2.2.2.2.2 hτ0.ne'
  have hτ20 : τ < 1 / 4 := by
    have : τ₁ ≤ 1 / 20 := hτ₁.trans hτD_le
    linarith
  have hr0_pos : 0 < stripR0 kind τ := by
    rw [← r0Smooth_eq_stripR0 (by rw [abs_of_pos hτ0]; exact hτ20)]
    exact r0Smooth_pos (by rw [abs_of_pos hτ0]; exact hτ20)
  have hsr0 : stripR0 kind τ = stripIosc kind (uctM τ) / uctIfl (uctM τ) := stripR0_eq_div hτ0
  have hveq : vTotal kind K4 c α τ₁ τ = -Real.log (stripR0 kind τ) - K4 * τ ^ 4 + v1 kind K4 c τ₁ τ + α * τ ^ 2 := by
    have h1 := hv_inner.2.2
    have h3 := hv_inner.2.1
    rw [← hsr0] at h1
    linarith only [h1, h3]
  have heq : vTotal kind K4 c α τ₁ τ =
      -Real.log (stripR0 kind τ) + (-K4 * τ ^ 4 + v1 kind K4 c τ₁ τ + α * τ ^ 2) := by
    linarith only [hveq]
  rw [heq, Real.exp_add, Real.exp_neg, Real.exp_log hr0_pos]

/-- **Exact factorisation of the `ĥ` endpoint integrand.** -/
lemma hhatEnd_decomp {K4 c L1 α L τ : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.ce).choose)
    (hα : |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2) (hτ0 : 0 < τ) (hτ4 : τ < 1 / 4) (hτ2 : τ ≤ 2 * c ^ (-(1 / 4 : ℝ))) :
    Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
        hhatMacAmp K4 c L1 α τ =
      regSqrt (1 / c) τ *
        (fctPhiHatAtK StripKernelChoice.ce K4 (-1) c L1 α (1 - (τ : ℂ) * Complex.I) * ((hhatSfun τ : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((π ^ 2 / 36 * c * τ ^ 3 : ℝ) : ℂ))) *
        Complex.exp (macW StripKernelChoice.ce K4 (-1) c α τ) *
        Complex.exp (Complex.I * ((c * ((L - ctTheta1 (-1) / c) * τ) : ℝ) : ℂ)) := by
  have hev := exp_vTotal_inner StripKernelChoice.ce hK4 hc hτ₁ hα hτ0 hτ2
  have hr0 : r0Smooth StripKernelChoice.ce τ = stripR0 StripKernelChoice.ce τ :=
    r0Smooth_eq_stripR0 (by rw [abs_of_pos hτ0]; exact hτ4)
  have hS := hhatSfun_eq hτ0 hτ4
  have hph := farEnd_phase_eqK StripKernelChoice.ce (K4 := K4) (ε := -1) (c := c) (L1 := L1) (α := α) (L := L) (τ := τ) hc
  have hfull : c * (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) + (L - L1) * τ) =
      c * ((L - ctTheta1 (-1) / c) * τ) + (-(π ^ 2 / 36 * c * τ ^ 3) + macDelta StripKernelChoice.ce K4 (-1) c α τ) := by
    have : c * (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) + (L - L1) * τ) =
        c * ((L - ctTheta1 (-1) / c) * τ) +
          (c * (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) + (L - L1) * τ) -
            c * ((L - ctTheta1 (-1) / c) * τ)) := by ring
    rw [this, hph]
    unfold macDelta
    ring
  have hexpv : Complex.exp ((vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ : ℝ) : ℂ) =
      (((r0Smooth StripKernelChoice.ce τ)⁻¹ : ℝ) : ℂ) *
        Complex.exp (((-K4 * τ ^ 4 + v1 StripKernelChoice.ce K4 c (c ^ (-(1 / 4 : ℝ))) τ + α * τ ^ 2 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_exp, hev, ← hr0, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have hA : Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((c * ((L - ctTheta1 (-1) / c) * τ) : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((π ^ 2 / 36 * c * τ ^ 3 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((macDelta StripKernelChoice.ce K4 (-1) c α τ : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) := by
    rw [hfull]
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hW : Complex.exp (macW StripKernelChoice.ce K4 (-1) c α τ) =
      Complex.exp (((-K4 * τ ^ 4 + v1 StripKernelChoice.ce K4 c (c ^ (-(1 / 4 : ℝ))) τ + α * τ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) *
          Complex.exp (Complex.I * ((macDelta StripKernelChoice.ce K4 (-1) c α τ : ℝ) : ℂ)) := by
    unfold macW
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e4 : Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  unfold hhatMacAmp
  rw [hA, hW, hS, Complex.exp_add, hexpv]
  generalize Complex.exp (Complex.I * ((c * ((L - ctTheta1 (-1) / c) * τ) : ℝ) : ℂ)) = Ep
  generalize Complex.exp (-(Complex.I * ((π ^ 2 / 36 * c * τ ^ 3 : ℝ) : ℂ))) = Ez
  generalize Complex.exp (Complex.I * ((macDelta StripKernelChoice.ce K4 (-1) c α τ : ℝ) : ℂ)) = Ed
  generalize Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) = Eb
  generalize Complex.exp (((-K4 * τ ^ 4 + v1 StripKernelChoice.ce K4 c (c ^ (-(1 / 4 : ℝ))) τ + α * τ ^ 2 : ℝ) : ℂ)) = Ew
  generalize Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) = Eq' at e4 ⊢
  generalize Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) = Eq at e4 ⊢
  simp only [Complex.ofReal_mul, Complex.ofReal_inv]
  linear_combination (Ep * Ez * Ed * Eb * Ew * fctPhiHatAtK StripKernelChoice.ce K4 (-1) c L1 α (1 - (τ : ℂ) * Complex.I) *
    ((Real.cosh (π * τ / 2) ^ 2 : ℝ) : ℂ)⁻¹ * ((hhatSqrtProfile τ : ℝ) : ℂ) * regSqrt (1 / c) τ *
    ((r0Smooth StripKernelChoice.ce τ : ℝ) : ℂ)⁻¹) * e4

/-- info: 'FormalResearch.SignUncertainty.hhatEnd_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatEnd_decomp

/-- info: 'FormalResearch.SignUncertainty.exp_vTotal_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exp_vTotal_inner

end FormalResearch.SignUncertainty
