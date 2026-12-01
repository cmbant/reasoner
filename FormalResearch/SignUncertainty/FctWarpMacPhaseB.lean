/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacAmpC

/-!
# Macroscopic band `fct:warp-asymp` (3): the effective dispersion `R̃ = R - c⁻¹ B'`

The unimodular factor `e^{iB(τ)}`, `B(τ) = Im binetDiff c (iτ)`, of the edge amplitude is absorbed into the phase:
`c Φ_L + B = c Ψ`, `Ψ = Φ_L + B/c`, `Ψ' = L - R̃`, `R̃ = R - c⁻¹ B'` (`binetPhase`, `farRt`).
`h_dev_tilde`: the symbol bounds of `h_dev_bounds` for `R - π²t²/12` hold for `R̃ - π²t²/12`, with the same `η`, since
`c⁻¹ |B^{(k)}| ≤ k!/(12 c²) ≤ k! η / 12`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- The phase `B(t) = Im binetDiff c (i t)` of the Binet factor of the edge amplitude. -/
noncomputable def binetPhase (c t : ℝ) : ℝ := (binetDiff c (Complex.I * (t : ℂ))).im

/-- The effective dispersion `R̃ = R - c⁻¹ B'`, so that `Ψ' = L - R̃` for `Ψ = Φ_L + B/c`. -/
noncomputable def farRt (kind : StripKernelChoice) (K4 ε c α t : ℝ) : ℝ := farRK kind K4 ε c α t - c⁻¹ * deriv (binetPhase c) t

lemma binetPhase_contDiff (kind : StripKernelChoice) {c : ℝ} (hc : 1 ≤ c) : ContDiff ℝ ∞ (binetPhase c) := by
  obtain ⟨hcd, -, -⟩ := binetImag_sharp kind hc
  exact Complex.imCLM.contDiff.comp (hcd.of_le (by exact_mod_cast le_top))

lemma iteratedDeriv_binetPhase_le (kind : StripKernelChoice) {c : ℝ} (hc : 1 ≤ c) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    |iteratedDeriv k (binetPhase c) t| ≤ (k.factorial : ℝ) / (12 * c) := by
  obtain ⟨hcd, -, hb⟩ := binetImag_sharp kind hc
  have hcd' : ContDiffOn ℝ ∞ (fun t : ℝ => binetDiff c (Complex.I * (t : ℂ))) univ :=
    (hcd.of_le (by exact_mod_cast le_top)).contDiffOn
  have := iteratedDeriv_clm_comp isOpen_univ hcd' Complex.imCLM k t (mem_univ _)
  simp only [Complex.imCLM_apply] at this
  unfold binetPhase
  rw [this]
  exact (Complex.abs_im_le_norm _).trans (hb k hk t)

/-- **Symbol bounds of `R̃ - π²t²/12`** (same shape as `h_dev_bounds`, with `H` enlarged). -/
theorem h_dev_tilde (kind : StripKernelChoice) : ∃ (H : ℕ → ℝ) (c₀ : ℝ), (∀ j, 0 ≤ H j) ∧ 16 ≤ c₀ ∧
    ∀ {K4 ε c α s : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → 0 < s → s ≤ 1 / 10 →
      ContDiffOn ℝ ∞ (fun t => farRt kind K4 ε c α t - π ^ 2 / 12 * t ^ 2) (Ioi 0) ∧
      ∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4),
        |iteratedDeriv j (fun t => farRt kind K4 ε c α t - π ^ 2 / 12 * t ^ 2) t| ≤
          (s ^ 4 + (1 + K4) * ((c ^ (-(1 / 4 : ℝ))) ^ 4 + (c ^ (-(1 / 4 : ℝ))) ^ 6 / s)) *
            H j * (s ^ j)⁻¹ := by
  obtain ⟨H0, c₀, hH0, hc₀, hdev⟩ := h_dev_bounds kind
  refine ⟨fun j => H0 j + ((j + 1).factorial : ℝ) / 12, c₀,
    fun j => add_nonneg (hH0 j) (by positivity), hc₀, ?_⟩
  intro K4 ε c α s hK4 hε hc hτD hK4τ hα hs hs10
  obtain ⟨hcd, hb⟩ := hdev hK4 hε hc hτD hK4τ hα hs hs10
  have hc1 : 1 ≤ c := by linarith only [hc₀, hc]
  have hc0 : 0 < c := by linarith only [hc1]
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ4 : τ₁ ^ 4 = c⁻¹ := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]; norm_num
  set η : ℝ := s ^ 4 + (1 + K4) * (τ₁ ^ 4 + τ₁ ^ 6 / s) with hη
  have hη_ge : c⁻¹ ≤ η := by
    rw [hη, ← hτ4]
    have h1 : 0 ≤ s ^ 4 := by positivity
    have h2 : 0 ≤ τ₁ ^ 6 / s := by positivity
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K4) (add_nonneg (pow_nonneg hτ₁0.le 4) h2),
      pow_nonneg hτ₁0.le 4]
  have hBcd := binetPhase_contDiff kind hc1
  have hdB : ContDiff ℝ ∞ (deriv (binetPhase c)) := (contDiff_infty_iff_deriv.mp hBcd).2
  have hfun : (fun t => farRt kind K4 ε c α t - π ^ 2 / 12 * t ^ 2) =
      fun t => (farRK kind K4 ε c α t - π ^ 2 / 12 * t ^ 2) - c⁻¹ * deriv (binetPhase c) t := by
    funext t; unfold farRt; ring
  rw [hfun]
  refine ⟨hcd.sub (contDiff_const.mul hdB).contDiffOn, fun j t ht => ?_⟩
  have hs34 : 0 < 3 * s / 4 := by positivity
  have ht0 : 0 < t := by linarith [ht.1]
  have hle : (j : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have h1 : ContDiffAt ℝ j (fun t => farRK kind K4 ε c α t - π ^ 2 / 12 * t ^ 2) t :=
    (hcd.contDiffAt (isOpen_Ioi.mem_nhds ht0)).of_le hle
  have h2 : ContDiffAt ℝ j (fun t => c⁻¹ * deriv (binetPhase c) t) t :=
    (contDiff_const.mul hdB).contDiffAt.of_le hle
  rw [iteratedDeriv_fun_sub h1 h2, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ']
  have hb1 := hb j t ht
  have hb2 := iteratedDeriv_binetPhase_le kind hc1 (Nat.succ_pos j) t
  have hsj : 1 ≤ (s ^ j)⁻¹ := by
    rw [one_le_inv_iff₀]
    exact ⟨by positivity, pow_le_one₀ hs.le (by linarith)⟩
  have hfac : (0 : ℝ) ≤ ((j + 1).factorial : ℝ) / 12 := by positivity
  calc |iteratedDeriv j (fun t => farRK kind K4 ε c α t - π ^ 2 / 12 * t ^ 2) t - c⁻¹ * iteratedDeriv (j + 1) (binetPhase c) t|
      ≤ |iteratedDeriv j (fun t => farRK kind K4 ε c α t - π ^ 2 / 12 * t ^ 2) t| +
          |c⁻¹ * iteratedDeriv (j + 1) (binetPhase c) t| := abs_sub _ _
    _ ≤ η * H0 j * (s ^ j)⁻¹ + c⁻¹ * (((j + 1).factorial : ℝ) / (12 * c)) := by
        refine add_le_add hb1 ?_
        rw [abs_mul, abs_of_pos (inv_pos.mpr hc0)]
        exact mul_le_mul_of_nonneg_left hb2 (inv_pos.mpr hc0).le
    _ ≤ η * H0 j * (s ^ j)⁻¹ + η * (((j + 1).factorial : ℝ) / 12) * (s ^ j)⁻¹ := by
        refine add_le_add le_rfl ?_
        have hcc : c⁻¹ * (1 / c) ≤ η := by
          calc c⁻¹ * (1 / c) ≤ c⁻¹ * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hc0).le
                rw [div_le_one hc0]; exact hc1
            _ ≤ η := by linarith only [hη_ge]
        calc c⁻¹ * (((j + 1).factorial : ℝ) / (12 * c)) = (c⁻¹ * (1 / c)) * (((j + 1).factorial : ℝ) / 12) := by
              field_simp
          _ ≤ η * (((j + 1).factorial : ℝ) / 12) := mul_le_mul_of_nonneg_right hcc hfac
          _ = η * (((j + 1).factorial : ℝ) / 12) * 1 := (mul_one _).symm
          _ ≤ η * (((j + 1).factorial : ℝ) / 12) * (s ^ j)⁻¹ :=
              mul_le_mul_of_nonneg_left hsj (by have : 0 ≤ η := le_trans (inv_pos.mpr hc0).le hη_ge; positivity)
    _ = η * (H0 j + ((j + 1).factorial : ℝ) / 12) * (s ^ j)⁻¹ := by ring

/-- info: 'FormalResearch.SignUncertainty.h_dev_tilde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_dev_tilde

end FormalResearch.SignUncertainty
