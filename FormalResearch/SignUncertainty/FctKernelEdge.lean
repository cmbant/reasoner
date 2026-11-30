/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctKernelCE
public import FormalResearch.SignUncertainty.UctSeedEdgeKW
public import FormalResearch.SignUncertainty.FctWarpZeroK

/-!
# Kind-indexed edge core on the imaginary axis (`fct:K0A-edge`, `fct:inner-symbols` (b))

Paper I, `constant_terms_five.tex`, Section 3. For `ε = -1` and `τ > 0` the strip factor `Z^{(H_0)}_{-1}(iτ) = ζ²(1-ζ)² H_0(ζ)`
at `ζ = iτ` equals `(1-iτ)² · τ² ‖H_0(iτ)‖`, for both kernels: `H_*(iτ)` and `H_CE(iτ)` are real and negative on the imaginary
axis (`uctHstar_imag`, `uctHCE_imag`). So the edge phase is kernel-free and only the modulus
`ctAK kind τ = τ^{5/2} ‖H_0(iτ)‖ / √((6/π²) m'(τ))` depends on the kernel.

**Proved here.**
* `uctHstar_imag`, `uctHCE_imag`: the real negative values on `iτ`.
* `stripH0_imag_eq_neg_norm`: `H_0(iτ) = -‖H_0(iτ)‖` for `τ > 0`, both kernels.
* `ctZK_neg_one_imag_eq`: `ctZK kind (-1) (iτ) = τ² ‖H_0(iτ)‖ (1-iτ)²`.
* `ctAK_star`: `ctAK .star = uctAstar` on `τ > 0` (the star instance).
* `ctAK_eq_exp`: `τ² ‖H_0(iτ)‖ e^{-uR τ}/√(1+τ²) = ctAK kind τ` (the real identity behind the core).
* `ctZK_edge_core`: `(1-iτ)^{-1/2} Z^{(H_0)}_ε(iτ) e^{-h(iτ)} = e^{-iθ_ε(τ)} (1-iτ)^{5/2} ctAK kind τ`, for `kindEps kind ε`.
  The `.star` case is `seedZ_edge_core`; the `.ce` case is the same algebra with the CE modulus.

Class: proved, unconditional (exact algebra and the chart identities already in `UctSeedEdgeKW`).
-/
@[expose] public section

open Set Filter Topology
open scoped Real
open FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

/-- The kind-indexed edge modulus `A^{(H_0)}(τ) = τ^{5/2} |H_0(iτ)| / √((6/π²) m'(τ))`, `τ > 0`; the `.star` case is `uctAstar`. -/
noncomputable def ctAK (kind : StripKernelChoice) (τ : ℝ) : ℝ :=
  τ ^ (5 / 2 : ℝ) * ‖stripH0 kind (Complex.I * (τ : ℂ))‖ / Real.sqrt (6 / π ^ 2 * mPrime τ)

/-- `H_*(iτ) = -π² cosh(πτ)/sinh²(πτ)` (real, negative) for `τ > 0`. -/
lemma uctHstar_imag {τ : ℝ} (hτ : 0 < τ) :
    uctHstar (Complex.I * (τ : ℂ)) = -((π ^ 2 * Real.cosh (π * τ) / Real.sinh (π * τ) ^ 2 : ℝ) : ℂ) := by
  have hx : (π : ℂ) * (Complex.I * (τ : ℂ)) = ((π * τ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hs : Real.sinh (π * τ) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  unfold uctHstar
  rw [hx, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  have hsC : (Real.sinh (π * τ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  push_cast
  field_simp
  simp [Complex.I_sq]
  ring

/-- `H_CE(iτ) = -π² / (4 sinh²(πτ/2))` (real, negative): the existing `uctHCE_imag` at `iτ`. -/
lemma uctHCE_I_mul (τ : ℝ) :
    uctHCE (Complex.I * (τ : ℂ)) = ((-(π ^ 2 / (4 * Real.sinh (π * τ / 2) ^ 2)) : ℝ) : ℂ) := by
  rw [mul_comm]; exact uctHCE_imag τ

/-- `H_0(iτ) = -‖H_0(iτ)‖` for `τ > 0`, both kernels. -/
lemma stripH0_imag_eq_neg_norm (kind : StripKernelChoice) {τ : ℝ} (hτ : 0 < τ) :
    stripH0 kind (Complex.I * (τ : ℂ)) = -((‖stripH0 kind (Complex.I * (τ : ℂ))‖ : ℝ) : ℂ) := by
  have h : ∃ x : ℝ, 0 ≤ x ∧ stripH0 kind (Complex.I * (τ : ℂ)) = -(x : ℂ) := by
    cases kind
    · exact ⟨_, by positivity, uctHstar_imag hτ⟩
    · refine ⟨π ^ 2 / (4 * Real.sinh (π * τ / 2) ^ 2), by positivity, ?_⟩
      change uctHCE _ = _
      rw [uctHCE_I_mul]; push_cast; ring
  obtain ⟨x, hx, hval⟩ := h
  rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx]

/-- `‖H_0(iτ)‖ > 0` for `τ > 0`, both kernels. -/
lemma stripH0_norm_pos (kind : StripKernelChoice) {τ : ℝ} (hτ : 0 < τ) :
    0 < ‖stripH0 kind (Complex.I * (τ : ℂ))‖ := by
  have hs : 0 < Real.sinh (π * τ) := Real.sinh_pos_iff.mpr (by positivity)
  have hs2 : 0 < Real.sinh (π * τ / 2) := Real.sinh_pos_iff.mpr (by positivity)
  cases kind
  · rw [show stripH0 .star (Complex.I * (τ : ℂ)) = -((π ^ 2 * Real.cosh (π * τ) / Real.sinh (π * τ) ^ 2 : ℝ) : ℂ) from
      uctHstar_imag hτ, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_pos (mul_pos (by positivity) (Real.cosh_pos _)) (pow_pos hs 2)
  · rw [show stripH0 .ce (Complex.I * (τ : ℂ)) = ((-(π ^ 2 / (4 * Real.sinh (π * τ / 2) ^ 2)) : ℝ) : ℂ) from
      uctHCE_I_mul τ, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by positivity)
      (mul_pos (by norm_num) (pow_pos hs2 2)))]
    exact div_pos (by positivity) (mul_pos (by norm_num) (pow_pos hs2 2))

/-- `sin(π · iτ) ≠ 0` for `τ > 0` (used to apply `uctSeedZ_neg_one_eq`). -/
lemma sin_pi_I_mul_ne {τ : ℝ} (hτ : 0 < τ) : Complex.sin (π * (Complex.I * (τ : ℂ))) ≠ 0 := by
  have hs : 0 < Real.sinh (π * τ) := Real.sinh_pos_iff.mpr (by positivity)
  rw [show (π : ℂ) * (Complex.I * (τ : ℂ)) = ((π * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.sin_mul_I, ← Complex.ofReal_sinh]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') Complex.I_ne_zero

/-- `Z^{(H_0)}_{-1}(iτ) = τ² ‖H_0(iτ)‖ (1-iτ)²` for `τ > 0`, both kernels. -/
lemma ctZK_neg_one_imag_eq (kind : StripKernelChoice) {τ : ℝ} (hτ : 0 < τ) :
    ctZK kind (-1) (Complex.I * (τ : ℂ)) =
      ((τ ^ 2 * ‖stripH0 kind (Complex.I * (τ : ℂ))‖ : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ)) ^ 2 := by
  have hkey : ctZK kind (-1) (Complex.I * (τ : ℂ)) =
      (Complex.I * (τ : ℂ)) ^ 2 * (1 - Complex.I * (τ : ℂ)) ^ 2 * stripH0 kind (Complex.I * (τ : ℂ)) := by
    cases kind
    · exact uctSeedZ_neg_one_eq (sin_pi_I_mul_ne hτ)
    · rfl
  rw [hkey]
  conv_lhs => rw [stripH0_imag_eq_neg_norm kind hτ]
  push_cast
  linear_combination (-(((‖stripH0 kind (Complex.I * (τ : ℂ))‖ : ℝ) : ℂ)) * (τ : ℂ) ^ 2 *
    (1 - Complex.I * (τ : ℂ)) ^ 2) * Complex.I_sq

/-- The star instance: `ctAK .star = uctAstar` on `τ > 0`. -/
theorem ctAK_star {τ : ℝ} (hτ : 0 < τ) : ctAK .star τ = uctAstar τ := by
  rw [uctAstar_eq_paper hτ]
  rfl

/-- The real identity behind the core: `τ² ‖H_0(iτ)‖ e^{-uR τ}/√(1+τ²) = ctAK kind τ` for `τ > 0`. -/
lemma ctAK_eq_exp (kind : StripKernelChoice) {τ : ℝ} (hτ : 0 < τ) :
    τ ^ 2 * ‖stripH0 kind (Complex.I * (τ : ℂ))‖ * Real.exp (-uR τ) / Real.sqrt (1 + τ ^ 2) = ctAK kind τ := by
  have hE := exp_uR_mul hτ
  have hr : τ ^ (5 / 2 : ℝ) = τ ^ 2 * Real.sqrt τ := by
    rw [Real.sqrt_eq_rpow, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hτ, Real.rpow_two]
  have hq : 0 < Real.sqrt (1 + τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hm : 0 < Real.sqrt (6 / π ^ 2 * mPrime τ) := by
    rw [← hE]; have := Real.sqrt_pos.mpr hτ; have := Real.exp_pos (uR τ); positivity
  have hexp : Real.exp (-uR τ) = Real.sqrt τ * Real.sqrt (1 + τ ^ 2) / Real.sqrt (6 / π ^ 2 * mPrime τ) := by
    rw [← hE, Real.exp_neg]
    field_simp
  unfold ctAK
  rw [hr, hexp]
  field_simp

/-- **Edge core** (`fct:K0A-edge`): for `kindEps kind ε` and `τ > 0`,
`(1-iτ)^{-1/2} · Z^{(H_0)}_ε(iτ) e^{-h(iτ)} = e^{-iθ_ε(τ)} (1-iτ)^{5/2} · ctAK kind τ`.
The `.star` case is `seedZ_edge_core`; the `.ce` case is the same algebra with the CE modulus. -/
theorem ctZK_edge_core (kind : StripKernelChoice) {ε : ℝ} (hkε : kindEps kind ε) {τ : ℝ} (hτ : 0 < τ) :
    (1 - Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ)) *
        (ctZK kind ε (Complex.I * (τ : ℂ)) * Complex.exp (-outerHbar (Complex.I * (τ : ℂ)))) =
      Complex.exp (-(Complex.I * (outerTheta ε τ : ℂ))) * (1 - Complex.I * (τ : ℂ)) ^ (5 / 2 : ℂ) *
        (ctAK kind τ : ℂ) := by
  cases kind
  · have hε : ε = 1 ∨ ε = -1 := hkε
    rw [ctAK_star hτ]
    exact seedZ_edge_core hε hτ
  · have hε : ε = -1 := hkε
    subst hε
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = 1 - Complex.I * (τ : ℂ) := ⟨_, rfl⟩
    rw [← hw]
    have hw0 : w ≠ 0 := by
      intro h
      have := congrArg Complex.re (hw.symm.trans h)
      simp at this
    obtain ⟨P, hPdef⟩ : ∃ P : ℂ, P = w ^ (1 / 2 : ℂ) := ⟨_, rfl⟩
    have hP2 : P ^ 2 = w := by
      rw [hPdef]; exact FormalResearch.SignUncertainty.CtOuter.cpow_half_sq w
    have hP0 : P ≠ 0 := by
      intro h; apply hw0; rw [← hP2, h]; simp
    have e1 : w ^ (-(1 / 2 : ℂ)) = P⁻¹ := by rw [Complex.cpow_neg, ← hPdef]
    have e2 : w ^ (5 / 2 : ℂ) = w ^ 2 * P := by
      rw [show (5 / 2 : ℂ) = 2 + 1 / 2 by norm_num, Complex.cpow_add _ _ hw0, hPdef]
      congr 1
      exact_mod_cast Complex.cpow_natCast w 2
    have hwe : w = (Real.sqrt (1 + τ ^ 2) : ℂ) * Complex.exp (-(Complex.I * (Real.arctan τ : ℝ))) := by
      rw [hw]; exact one_sub_I_mul_eq
    have hat : Complex.exp (-(Complex.I * (Real.arctan τ : ℝ))) = w * (Real.sqrt (1 + τ ^ 2) : ℂ)⁻¹ := by
      have hsC : (Real.sqrt (1 + τ ^ 2) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + τ ^ 2)).ne'
      rw [hwe]; field_simp
    have hh : Complex.exp (-outerHbar (Complex.I * (τ : ℂ))) =
        Complex.exp (-(uR τ : ℂ)) * Complex.exp (-(Complex.I * (outerTheta (-1) τ : ℂ))) *
          Complex.exp (-(Complex.I * (Real.arctan τ : ℝ))) := by
      rw [outerHbar_edge, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have hZ : ctZK .ce (-1) (Complex.I * (τ : ℂ)) =
        ((τ ^ 2 * ‖stripH0 .ce (Complex.I * (τ : ℂ))‖ : ℝ) : ℂ) * w ^ 2 := by
      rw [ctZK_neg_one_imag_eq .ce hτ, hw]
    have hA : (ctAK .ce τ : ℂ) = ((τ ^ 2 * ‖stripH0 .ce (Complex.I * (τ : ℂ))‖ : ℝ) : ℂ) *
        Complex.exp (-(uR τ : ℂ)) * (Real.sqrt (1 + τ ^ 2) : ℂ)⁻¹ := by
      rw [← ctAK_eq_exp .ce hτ]
      push_cast
      ring
    rw [hZ, hh, hat, hA, e1, e2]
    rw [← hP2]
    field_simp

/-- info: 'FormalResearch.SignUncertainty.uctHstar_imag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uctHstar_imag

/-- info: 'FormalResearch.SignUncertainty.uctHCE_I_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uctHCE_I_mul

/-- info: 'FormalResearch.SignUncertainty.stripH0_imag_eq_neg_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stripH0_imag_eq_neg_norm

/-- info: 'FormalResearch.SignUncertainty.stripH0_norm_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stripH0_norm_pos

/-- info: 'FormalResearch.SignUncertainty.ctZK_neg_one_imag_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctZK_neg_one_imag_eq

/-- info: 'FormalResearch.SignUncertainty.ctAK_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctAK_star

/-- info: 'FormalResearch.SignUncertainty.ctAK_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctAK_eq_exp

/-- info: 'FormalResearch.SignUncertainty.ctZK_edge_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctZK_edge_core

end FormalResearch.SignUncertainty
