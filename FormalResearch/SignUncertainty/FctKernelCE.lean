/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctMainHankelDefs
public import FormalResearch.SignUncertainty.UctSeedZ
public import FormalResearch.SignUncertainty.UctStripSplit
public import FormalResearch.SignUncertainty.FctCompDTargets

/-!
# Kind-indexed strip kernel `H_0 ∈ {H_*, H_CE}` for the warp layer (`fct:s3-warp`, `fct:warp-asymp` (1))

Paper I, `constant_terms_five.tex`, Section 3 (`(fct:A-Psi-def)`): `A_ε = (g_tan + L₁φ_kill) D_{τ₁} H_0 / G_ε` with
`H_0 ∈ {H_*, H_CE}` and `ε = -1` when `H_0 = H_CE`.  The Lean `ctHG ε` is the `H_*` case.

**Definitions.** `ctZK kind ε ζ` is the regularised factor with `ctHGk kind ε ζ = ctZK kind ε ζ · e^{-outerHbar ζ} / (ζ^{5/2}(1-ζ)^{5/2})`:
* `.star`: `ctZK .star ε = uctSeedZ ε` (so `ctHGk .star ε = ctHG ε` by `rfl`, `ctHGk_star`);
* `.ce`: `ctZK .ce _ ζ = ζ² (1-ζ)² uctHCE ζ` (meaningful for `ε = -1` only, the paper's convention `ε = -1` when `H_0 = H_CE`;
  the `ε` argument is ignored, and `kindEps` in `FctWarpZeroK` excludes `ε = 1`).

**Proved here.**
* `uctSeedZ_neg_one_eq`: `uctSeedZ (-1) ζ = ζ² (1-ζ)² uctHstar ζ` wherever `sin(πζ) ≠ 0` (both charts, from `seedZL_eq_of_sin`).
  So for `ε = -1` the star kernel enters the factor `ζ²(1-ζ)²H_0` exactly, and `G_-` does not depend on `H_0`.
* `ctHGk_ce_mul_hstar`: `ctHGk .ce (-1) ζ · uctHstar ζ = ctHG (-1) ζ · uctHCE ζ` wherever `sin(πζ) ≠ 0`: the H_0/G_- ratio is the kernel ratio.
* `ctZK_ce_closed`: `ζ²(1-ζ)²uctHCE ζ = (1-ζ)² (sincInv (πζ/2))²` for `sin(πζ/2) ≠ 0`, the regular closed form (no pole at `ζ = 1/2`).
* `ctZK_ce_half_ne_zero`: `ctZK .ce (-1) (1/2) ≠ 0`, i.e. `H_CE/G_-` has no zero at `1/2` (paper: zero-free on `[1/8,7/8]`).

Class: all statements are proved (exact algebra and the chart identities of `UctSeedZ`); no numerical input.
-/
@[expose] public section

open Set Filter Topology
open scoped Real
open FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

/-- The regularised kernel factor `Z^{(H_0)}_ε(ζ)`: `uctSeedZ ε` for `H_*`; `ζ²(1-ζ)² H_CE` for `H_CE` (used with `ε = -1`). -/
noncomputable def ctZK : StripKernelChoice → ℝ → ℂ → ℂ
  | .star, ε, ζ => uctSeedZ ε ζ
  | .ce, _, ζ => ζ ^ 2 * (1 - ζ) ^ 2 * uctHCE ζ

/-- `H_0(ζ)/G_ε(ζ)` in the form of `ctHG`: `Z^{(H_0)}_ε(ζ) e^{-h(ζ)} / (ζ(1-ζ))^{5/2}`. The `.star` case is `ctHG`. -/
noncomputable def ctHGk (kind : StripKernelChoice) (ε : ℝ) (ζ : ℂ) : ℂ :=
  ctZK kind ε ζ * Complex.exp (-outerHbar ζ) / ((ζ : ℂ) ^ (5 / 2 : ℂ) * (1 - ζ) ^ (5 / 2 : ℂ))

/-- The star instance is the existing `ctHG` (definitional). -/
theorem ctHGk_star (ε : ℝ) (ζ : ℂ) : ctHGk .star ε ζ = ctHG ε ζ := rfl

/-- For `ε = -1` and `sin(πζ) ≠ 0`: `uctSeedZ (-1) ζ = ζ²(1-ζ)² uctHstar ζ` (both charts; `seedZL_eq_of_sin`, `sincInv`). -/
theorem uctSeedZ_neg_one_eq {ζ : ℂ} (hs : Complex.sin (π * ζ) ≠ 0) :
    uctSeedZ (-1) ζ = ζ ^ 2 * (1 - ζ) ^ 2 * uctHstar ζ := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsR : Complex.sin (π * (1 - ζ)) ≠ 0 := by
    rw [show (π : ℂ) * (1 - ζ) = π - π * ζ by ring, Complex.sin_pi_sub]
    exact hs
  have hcos : Complex.cos (π * ζ) = seedA (-1) ζ := by
    unfold seedA
    rw [ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)]
  have hH : uctHstar ζ = (π : ℂ) ^ 2 * Complex.cos (π * ζ) / Complex.sin (π * ζ) ^ 2 := rfl
  unfold uctSeedZ
  split_ifs
  · rw [seedZL_eq_of_sin hs, hH, ← hcos]
    field_simp
  · unfold seedZR
    have hζ1 : (1 - ζ) ≠ 0 := by
      intro h
      have : ζ = 1 := by linear_combination -h
      rw [this] at hsR
      simp at hsR
    have hz : (π : ℂ) * (1 - ζ) ≠ 0 := mul_ne_zero hπ hζ1
    have hsin1 : Complex.sin (π * (1 - ζ)) = Complex.sin (π * ζ) := by
      rw [show (π : ℂ) * (1 - ζ) = π - π * ζ by ring, Complex.sin_pi_sub]
    unfold seedA
    rw [sincInv_of_ne hz, hsin1, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1), hH]
    field_simp

/-- The kernel ratio on the imaginary-axis-free part: `H_CE/G_- = (H_*/G_-)·(H_CE/H_*)`, stated as `ctHGk .ce (-1) ζ · H_* = ctHG (-1) ζ · H_CE`. -/
theorem ctHGk_ce_mul_hstar {ζ : ℂ} (hs : Complex.sin (π * ζ) ≠ 0) :
    ctHGk .ce (-1) ζ * uctHstar ζ = ctHG (-1) ζ * uctHCE ζ := by
  unfold ctHGk ctHG
  simp only [ctZK]
  rw [uctSeedZ_neg_one_eq hs]
  ring

/-- The regular closed form: `ζ²(1-ζ)² H_CE(ζ) = (1-ζ)² (sincInv (πζ/2))²` wherever `sin(πζ/2) ≠ 0` (this forces `ζ ≠ 0`:
at `ζ = 0` Lean's `uctHCE` is a junk value, while the paper's limit is `1`). -/
theorem ctZK_ce_closed {ζ : ℂ} (hs : Complex.sin (π * ζ / 2) ≠ 0) :
    ζ ^ 2 * (1 - ζ) ^ 2 * uctHCE ζ = (1 - ζ) ^ 2 * sincInv (π * ζ / 2) ^ 2 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz : ζ ≠ 0 := by
    rintro rfl
    exact hs (by simp)
  unfold uctHCE
  have hz2 : (π : ℂ) * ζ / 2 ≠ 0 := div_ne_zero (mul_ne_zero hπ hz) (by norm_num)
  rw [sincInv_of_ne hz2]
  field_simp
  ring

/-- `Z^{CE}_{-1}(1/2) ≠ 0`: the CE factor has no zero at `ζ = 1/2` (where `H_*` vanishes). -/
theorem ctZK_ce_half_ne_zero : ctZK .ce (-1) (1 / 2 : ℂ) ≠ 0 := by
  unfold ctZK uctHCE
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : Complex.sin (π * (1 / 2 : ℂ) / 2) ≠ 0 := by
    rw [show (π : ℂ) * (1 / 2) / 2 = ((π / 4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))) ?_
  exact div_ne_zero (pow_ne_zero 2 hπ) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))

/-- `Z^{CE}_{-1}(1) = 0` (the CE factor vanishes at `ζ = 1`, unlike `Z_{-1}(1) = -1` for `H_*`; `H_CE(1) = π²/4` is finite). -/
theorem ctZK_ce_one : ctZK .ce (-1) 1 = 0 := by
  simp [ctZK]

/-- info: 'FormalResearch.SignUncertainty.ctHGk_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctHGk_star

/-- info: 'FormalResearch.SignUncertainty.ctZK_ce_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctZK_ce_one

/-- info: 'FormalResearch.SignUncertainty.uctSeedZ_neg_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uctSeedZ_neg_one_eq

/-- info: 'FormalResearch.SignUncertainty.ctHGk_ce_mul_hstar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctHGk_ce_mul_hstar

/-- info: 'FormalResearch.SignUncertainty.ctZK_ce_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctZK_ce_closed

/-- info: 'FormalResearch.SignUncertainty.ctZK_ce_half_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctZK_ce_half_ne_zero

end FormalResearch.SignUncertainty
