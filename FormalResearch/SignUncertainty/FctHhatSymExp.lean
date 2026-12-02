/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarAmp
public import FormalResearch.SignUncertainty.FctWarpOuterPhaseK

/-!
# Symbol bound of `exp(B_c(iτ) + v(τ))` for every kernel (`fct:comp-D` (1), `fct:ce-band`)

`expBinetV_symbol kind n`: for `c ≥ 1`, `τ₁ = c^{-1/4}` small and `|α| ≤ 2 τ₁²`,
`τ ↦ exp(B_c(iτ) + v(τ))` (`v = vTotal kind K4 c α τ₁`, the modulus part of the outer compensator `D_{τ₁}(iτ) = e^{v + iϑ_D}`)
is `C^n` on `τ > 0` and `‖∂^k ·‖ ≤ D_k e^{1/6 + B_v} edgeW^{-k}` for `k ≤ n`, with `D_k, B_v` depending only on `n` and `kind`.
This is the first factor of the amplitude symbol `warpEdgeAmp_symbol` (there for `kind = .star`), kind-generic.
Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- **`exp(B_c(iτ) + v(τ))` is an `edgeW`-symbol of order `0`**, uniformly in `c`. -/
theorem expBinetV_symbol (kind : StripKernelChoice) (n : ℕ) :
    ∃ (B : ℝ) (D : ℕ → ℝ), 0 ≤ B ∧ (∀ k, 0 ≤ D k) ∧ ∀ {K4 c α : ℝ}, 1 ≤ K4 → 1 ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
      ContDiffOn ℝ n (fun t : ℝ => Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (t : ℂ)) +
        ((vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) t : ℝ) : ℂ))) (Ioi 0) ∧
      ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
        ‖iteratedDeriv k (fun t : ℝ => Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (t : ℂ)) +
          ((vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) t : ℝ) : ℂ))) τ‖ ≤ D k * B * edgeW τ ^ (-(k : ℤ)) := by
  obtain ⟨B_v, _, C_v, _, _, _, hBv0, _, hCv0, _, _, _, hv_th⟩ := vTotal_thetaD_edge_bounds_posK kind n
  let Cf_exp : ℕ → ℝ := fun k => (n.factorial : ℝ) / 12 + C_v k
  have hCf_exp0 : ∀ k, 0 ≤ Cf_exp k := fun k => add_nonneg (by positivity) (hCv0 k)
  let B_exp : ℝ := Real.exp (1 / 6 + B_v)
  have hBexp0 : 0 ≤ B_exp := (Real.exp_pos _).le
  have hS : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hS0 : ∀ τ ∈ Ioi (0 : ℝ), τ ≠ 0 := fun τ hτ => (mem_Ioi.mp hτ).ne'
  refine ⟨B_exp, expDerivCoeff Cf_exp, hBexp0, expDerivCoeff_nonneg hCf_exp0, fun {K4 c α} hK4 hc hτD hK4τ hα => ?_⟩
  have hc0 : 0 < c := by linarith only [hc]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  obtain ⟨hv_cd, _, _, _, hv_pt⟩ := hv_th hK4 hc hτD hK4τ hα
  obtain ⟨hbin_cd, hbin_0, hbin_k⟩ := binetImag_edge_bounds n hc
  let f1_exp : ℝ → ℂ := fun t => FormalResearch.Asymptotics.binetDiff c (Complex.I * (t : ℂ))
  let f2_exp : ℝ → ℂ := fun t => ((vTotal kind K4 c α τ₁ t : ℝ) : ℂ)
  let f_exp : ℝ → ℂ := fun t => f1_exp t + f2_exp t
  have hf1_exp_cd : ContDiff ℝ ∞ f1_exp := hbin_cd.of_le le_top
  have hf2_exp_cd : ContDiff ℝ ∞ f2_exp :=
    (Complex.ofRealCLM.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp hv_cd
  have hf_exp_cd : ContDiff ℝ ∞ f_exp := hf1_exp_cd.add hf2_exp_cd
  have h_cexp_cd : ContDiffOn ℝ n (fun t => Complex.exp (f_exp t)) (Ioi 0) :=
    hf_exp_cd.cexp.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨h_cexp_cd, ?_⟩
  refine cexp_iteratedDeriv_bound (Cf := Cf_exp) hS hS0 (hf_exp_cd.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
    hBexp0 hCf_exp0 ?_ ?_
  · intro τ hτ
    have hv0 : |vTotal kind K4 c α τ₁ τ| ≤ B_v := by
      have := (hv_pt τ (mem_Ioi.mp hτ)).1
      linarith only [this, abs_nonneg (fctThetaD (vTotal kind K4 c α τ₁) τ)]
    have hre : (f_exp τ).re ≤ 1 / 6 + B_v := by
      have hr1 : (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))).re ≤ 1 / 6 :=
        (abs_le.mp ((Complex.abs_re_le_norm _).trans (hbin_0 τ))).2
      have hr3 : (f_exp τ).re = (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))).re +
          vTotal kind K4 c α τ₁ τ := by simp [f_exp, f1_exp, f2_exp]
      linarith only [hr1, hr3, (abs_le.mp hv0).2]
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hre
  · intro k hk1 hkn τ hτ
    have hτ0 : τ ≠ 0 := hS0 τ hτ
    have hcd1 : ContDiffAt ℝ k f1_exp τ := hf1_exp_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    have hcd2 : ContDiffAt ℝ k f2_exp τ := hf2_exp_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    change ‖iteratedDeriv k (f1_exp + f2_exp) τ‖ ≤ _
    rw [iteratedDeriv_add hcd1 hcd2]
    have h1 := hbin_k k hk1 hkn τ hτ0
    have h2 := ((hv_pt τ (mem_Ioi.mp hτ)).2.2.1 k hkn).1
    have h2C : ‖iteratedDeriv k f2_exp τ‖ ≤ C_v k * edgeW τ ^ (-(k : ℤ)) := by
      rw [farAmp_ofReal_iteratedDeriv_eq hS (hv_cd.contDiffOn.mono (subset_univ _)) k τ hτ,
        Complex.norm_real, Real.norm_eq_abs]
      exact h2
    calc ‖iteratedDeriv k f1_exp τ + iteratedDeriv k f2_exp τ‖
        ≤ ‖iteratedDeriv k f1_exp τ‖ + ‖iteratedDeriv k f2_exp τ‖ := norm_add_le _ _
      _ ≤ (n.factorial : ℝ) / 12 * edgeW τ ^ (-(k : ℤ)) + C_v k * edgeW τ ^ (-(k : ℤ)) := add_le_add h1 h2C
      _ = Cf_exp k * edgeW τ ^ (-(k : ℤ)) := by dsimp only [Cf_exp]; ring

/-- info: 'FormalResearch.SignUncertainty.expBinetV_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms expBinetV_symbol

end FormalResearch.SignUncertainty
