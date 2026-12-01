/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Real derivatives along a complex line of a holomorphic function (`fct:ce-band`, symbol bounds of the amplitude `A`)

For `g` holomorphic on an open `U ⊆ ℂ`, `a b : ℂ` and an open set `S ⊆ ℝ` with `a + b t ∈ U` for `t ∈ S`: the function
`t ↦ g (a + b t)` is `C^∞` on `S` and `∂_t^n g(a + b t) = b^n g^{(n)}(a + b t)`.  Used with Cauchy's estimate to turn
a bound of `g` on discs into all-order symbol bounds on the line (the factors `Φ̂_c(1 - iτ)`, `cosh⁻²(πτ/2)`, `(λ + iτ)^{-1/2}`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace FormalResearch.SignUncertainty

/-- Iterated real derivatives of `t ↦ g (a + b t)` for `g` holomorphic on an open set containing the line segment `S`. -/
lemma iteratedDeriv_line_ofReal {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) (a b : ℂ)
    {S : Set ℝ} (hS : IsOpen S) (hmem : ∀ t ∈ S, a + b * (t : ℂ) ∈ U) (n : ℕ) {τ : ℝ} (hτ : τ ∈ S) :
    iteratedDeriv n (fun t : ℝ => g (a + b * (t : ℂ))) τ = b ^ n * iteratedDeriv n g (a + b * (τ : ℂ)) := by
  have hcd_C : ContDiffOn ℂ ⊤ g U := hg.contDiffOn hU
  have hcd_k : ∀ k : ℕ, ContDiffOn ℂ ⊤ (iteratedDeriv k g) U := by
    intro k
    induction k with
    | zero => simpa using hcd_C
    | succ k ihk =>
      rw [show iteratedDeriv (k + 1) g = deriv (iteratedDeriv k g) by ext z; rw [iteratedDeriv_succ]]
      exact ihk.deriv_of_isOpen hU (by simp)
  induction n generalizing τ with
  | zero => simp
  | succ k ih =>
    have hev : iteratedDeriv k (fun t : ℝ => g (a + b * (t : ℂ))) =ᶠ[𝓝 τ]
        fun t : ℝ => b ^ k * iteratedDeriv k g (a + b * (t : ℂ)) := by
      filter_upwards [hS.mem_nhds hτ] with t ht using ih ht
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd_C : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g (a + b * (τ : ℂ))) (a + b * (τ : ℂ)) := by
      rw [iteratedDeriv_succ]
      exact (((hcd_k k).differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hmem τ hτ))).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => a + b * (t : ℂ)) b τ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul b).const_add a
    have hcomp := (hd_C.scomp τ hlin).const_mul (b ^ k)
    have hcomp_deriv : deriv (fun t : ℝ => b ^ k * iteratedDeriv k g (a + b * (t : ℂ))) τ =
        b ^ k * (b * iteratedDeriv (k + 1) g (a + b * (τ : ℂ))) := by
      simpa [Function.comp, smul_eq_mul, mul_comm] using hcomp.deriv
    rw [hcomp_deriv, pow_succ]
    ring

/-- Smoothness of `t ↦ g (a + b t)` on `S`. -/
lemma contDiffOn_line_ofReal {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) (a b : ℂ)
    {S : Set ℝ} (hmem : ∀ t ∈ S, a + b * (t : ℂ) ∈ U) : ContDiffOn ℝ ∞ (fun t : ℝ => g (a + b * (t : ℂ))) S := by
  have hBc : ContDiffOn ℂ ⊤ g U := hg.contDiffOn hU
  have hline : ContDiff ℝ ∞ (fun s : ℝ => a + b * (s : ℂ)) :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hBc' : ContDiffOn ℂ ∞ g U := hBc.of_le (by exact_mod_cast le_top)
  exact (hBc'.restrict_scalars ℝ).comp hline.contDiffOn hmem

end FormalResearch.SignUncertainty
