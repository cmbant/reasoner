/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacPhaseC

/-!
# Macroscopic band `fct:warp-asymp` (3): normalisation of the saddle phase

Abstract identities connecting the concrete saddle phase with the normalised phase `phaseOfF F` of `saddle_normalised`:

* `phase_identity`: if `Ψ' = L - R̃` on `t > 0`, `R̃ = π²t²/12 + h`, `L = R̃(s)` and `F(y) = (h(sy) - y² h(s))/L` on `[5/8, 11/8]`, then for
  `y ∈ win0`: `Ψ(sy) - Ψ(s) = s L ∫₁^y (1 - t² - F t) dt`, hence `c(Ψ(sy) - Ψ(s)) = μ · phaseOfF F y` with `μ = c s L (2 + F'(1))`;
* `mu_identity`: `L (2 + F'(1)) = s R̃'(s)`, i.e. `μ = c s² R̃'(s)`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Finset
open scoped ContDiff Nat Real

namespace FormalResearch.SignUncertainty.FctSym

/-- **Phase identity** (see the module docstring). -/
lemma phase_identity {Ψ Rt h F : ℝ → ℝ} {s L : ℝ} (hs : 0 < s) (hL0 : L ≠ 0)
    (hΨ : ∀ t, 0 < t → HasDerivAt Ψ (L - Rt t) t)
    (hRt : ∀ t, 0 < t → Rt t = π ^ 2 / 12 * t ^ 2 + h t) (hL : L = π ^ 2 / 12 * s ^ 2 + h s)
    (hh : ContinuousOn h (Ioi 0))
    (hF : ∀ y ∈ Icc (5 / 8 : ℝ) (11 / 8), F y = (h (s * y) - y ^ 2 * h s) / L) {y : ℝ} (hy : y ∈ win0) :
    Ψ (s * y) - Ψ s = s * L * ∫ t in (1 : ℝ)..y, (1 - t ^ 2 - F t) := by
  have h1 : (1 : ℝ) ∈ Icc (5 / 8 : ℝ) (11 / 8) := ⟨by norm_num, by norm_num⟩
  have hy' : y ∈ Icc (5 / 8 : ℝ) (11 / 8) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub : uIcc (1 : ℝ) y ⊆ Icc (5 / 8 : ℝ) (11 / 8) := uIcc_subset_Icc h1 hy'
  have hpos : ∀ t ∈ uIcc (1 : ℝ) y, 0 < t := fun t ht => by linarith [(hsub ht).1]
  have hder : ∀ t ∈ uIcc (1 : ℝ) y, HasDerivAt (fun t => Ψ (s * t)) (s * (L - Rt (s * t))) t := by
    intro t ht
    have h1 := (hΨ (s * t) (mul_pos hs (hpos t ht))).comp t ((hasDerivAt_id t).const_mul s)
    exact h1.congr_deriv (by ring)
  have hcont : ContinuousOn (fun t => s * (L - Rt (s * t))) (uIcc (1 : ℝ) y) := by
    have hRc : ContinuousOn (fun t => Rt (s * t)) (uIcc (1 : ℝ) y) := by
      have : ContinuousOn (fun t => π ^ 2 / 12 * (s * t) ^ 2 + h (s * t)) (uIcc (1 : ℝ) y) := by
        refine (by fun_prop : Continuous fun t : ℝ => π ^ 2 / 12 * (s * t) ^ 2).continuousOn.add ?_
        exact hh.comp (by fun_prop : Continuous fun t : ℝ => s * t).continuousOn
          (fun t ht => mem_Ioi.mpr (mul_pos hs (hpos t ht)))
      exact this.congr fun t ht => hRt _ (mul_pos hs (hpos t ht))
    exact continuousOn_const.mul (continuousOn_const.sub hRc)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable)
  simp only [mul_one] at hftc
  rw [← hftc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have hpt := hpos t ht
  have hFt := hF t (hsub ht)
  rw [hRt _ (mul_pos hs hpt), hFt]
  field_simp
  rw [hL]
  ring

/-- **`μ`-identity**: `L (2 + F'(1)) = s R̃'(s)`. -/
lemma mu_identity {Rt h F : ℝ → ℝ} {s L : ℝ} (hs : 0 < s) (hL0 : L ≠ 0)
    (hRt : ∀ t, 0 < t → Rt t = π ^ 2 / 12 * t ^ 2 + h t) (hL : L = π ^ 2 / 12 * s ^ 2 + h s)
    (hhd : DifferentiableAt ℝ h s)
    (hF : ∀ y ∈ Icc (5 / 8 : ℝ) (11 / 8), F y = (h (s * y) - y ^ 2 * h s) / L) :
    L * (2 + deriv F 1) = s * deriv Rt s := by
  have hFev : F =ᶠ[𝓝 1] fun y => (h (s * y) - y ^ 2 * h s) / L := by
    filter_upwards [Icc_mem_nhds (show (5 / 8 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 11 / 8 by norm_num)] with y hy
    exact hF y hy
  have hhs : HasDerivAt h (deriv h s) s := hhd.hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => h (s * y)) (deriv h s * s) 1 := by
    have h0 : HasDerivAt h (deriv h s) (s * (1 : ℝ)) := by simpa using hhs
    exact (h0.comp (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).const_mul s)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ => y ^ 2 * h s) (2 * h s) 1 := by
    exact ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (h s)).congr_deriv (by simp)
  have h3 : HasDerivAt (fun y : ℝ => (h (s * y) - y ^ 2 * h s) / L) ((deriv h s * s - 2 * h s) / L) 1 :=
    (h1.sub h2).div_const L
  rw [hFev.deriv_eq, h3.deriv]
  have hRev : Rt =ᶠ[𝓝 s] fun t => π ^ 2 / 12 * t ^ 2 + h t := by
    filter_upwards [Ioi_mem_nhds hs] with t ht using hRt t ht
  have h4 : HasDerivAt (fun t : ℝ => π ^ 2 / 12 * t ^ 2 + h t) (π ^ 2 / 12 * (2 * s) + deriv h s) s := by
    exact (((hasDerivAt_pow 2 s).const_mul (π ^ 2 / 12)).add hhs).congr_deriv (by simp)
  rw [hRev.deriv_eq, h4.deriv]
  field_simp
  rw [hL]
  ring

/-- **Change of variables** `τ = s y` for the half-line integral of a cutoff integrand supported near `τ = s`. -/
lemma saddle_core {ρ0 : ℝ → ℝ} {g : ℝ → ℂ} {κ : ℂ} {Gy : ℝ → ℂ} {s : ℝ} (hs : 0 < s)
    (hρ0 : ∀ y, 1 / 8 < |y - 1| → ρ0 y = 0) (hpt : ∀ y, ρ0 y ≠ 0 → g (s * y) = κ * Gy y) :
    (∫ τ in Ioi (0 : ℝ), ((ρ0 (τ / s) : ℝ) : ℂ) * g τ) = (s : ℂ) * κ * ∫ y : ℝ, ((ρ0 y : ℝ) : ℂ) * Gy y := by
  have hs0 : s ≠ 0 := hs.ne'
  set F : ℝ → ℂ := fun τ => ((ρ0 (τ / s) : ℝ) : ℂ) * g τ with hF
  have h1 : (∫ τ in Ioi (0 : ℝ), F τ) = ∫ τ : ℝ, F τ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ => ?_
    have hτ0 : τ ≤ 0 := not_lt.mp hτ
    have : ρ0 (τ / s) = 0 := by
      apply hρ0
      have : τ / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg hτ0 hs.le
      rw [abs_of_nonpos (by linarith)]; linarith
    simp [hF, this]
  have h2 := Measure.integral_comp_mul_left F s
  rw [abs_of_pos (inv_pos.mpr hs)] at h2
  have h3 : (∫ τ : ℝ, F τ) = s • ∫ y : ℝ, F (s * y) := by
    rw [h2, smul_inv_smul₀ hs0]
  have h4 : (fun y : ℝ => F (s * y)) = fun y => κ * (((ρ0 y : ℝ) : ℂ) * Gy y) := by
    funext y
    simp only [hF]
    rw [mul_div_cancel_left₀ y hs0]
    by_cases hy : ρ0 y = 0
    · simp [hy]
    · rw [hpt y hy]; ring
  rw [h1, h3, h4, integral_const_mul, Complex.real_smul]
  ring

/-- info: 'FormalResearch.SignUncertainty.FctSym.saddle_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_core

/-- info: 'FormalResearch.SignUncertainty.FctSym.phase_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phase_identity

/-- info: 'FormalResearch.SignUncertainty.FctSym.mu_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mu_identity

end FormalResearch.SignUncertainty.FctSym
