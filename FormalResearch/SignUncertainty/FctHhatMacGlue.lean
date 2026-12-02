/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatStmtB
public import FormalResearch.SignUncertainty.FctWarpMacBId5

/-!
# `ĥ` macroscopic band: gluing regimes A and B (`fct:hhat-mac`)

`hhat_glue`: for `s_a > 0` and `c` large, `R(s_a/2) ≤ R̃(s_a)`, so every `L` is either `≤ R̃(s_a)` (regime A) or `≥ R(τ_a)` with `τ_a = s_a/2` (regime B).
`hhatIoscD_nonneg`: the datum `I_osc^{ĥ,D}(u)` is nonnegative for `u > 0`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctSym
  FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **Regime A and regime B overlap**: `R(s_a/2) ≤ R̃(s_a)` for `c` large. -/
lemma hhat_glue {K4 sa : ℝ} (hK4 : 1 ≤ K4) (hsa : 0 < sa) :
    ∃ c₀ : ℝ, 16 ≤ c₀ ∧ ∀ {c α : ℝ}, c₀ ≤ c → c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.ce).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
      farRK StripKernelChoice.ce K4 (-1) c α (sa / 2) ≤ farRt StripKernelChoice.ce K4 (-1) c α sa := by
  obtain ⟨D, hD0, hD⟩ := farR_err_sharp StripKernelChoice.ce
  set E : ℝ := D 0 * (1 + K4) * (1 + 2 / sa) with hE
  have hE0 : 0 ≤ E := by have := hD0 0; rw [hE]; positivity
  set g0 : ℝ := (sa / 2) / (1 + sa ^ 2) * (sa - sa / 2) with hg0
  have hg00 : 0 < g0 := by rw [hg0]; have : sa - sa / 2 = sa / 2 := by ring
                           rw [this]; positivity
  refine ⟨max 16 ((2 * E + 1) / g0 + 1), le_max_left _ _, ?_⟩
  intro c α hc hτD hK4t hα
  have hc' := hc
  simp only [max_le_iff] at hc'
  obtain ⟨hc16, hcE⟩ := hc'
  have hc0 : 0 < c := by linarith only [hc16]
  have hc1 : 1 ≤ c := by linarith only [hc16]
  have hτ0 : 0 < c ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hτ1 : c ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hτ4 : (c ^ (-(1 / 4 : ℝ))) ^ 4 = c⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]; norm_num
  have hτ6 : (c ^ (-(1 / 4 : ℝ))) ^ 6 ≤ c⁻¹ := by
    rw [← hτ4]; exact pow_le_pow_of_le_one hτ0.le hτ1 (by norm_num)
  have hbd : ∀ {t : ℝ}, sa / 2 ≤ t → |farRK StripKernelChoice.ce K4 (-1) c α t - uctM t| ≤ E * c⁻¹ := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
    have h0 := hD hK4 (Or.inr rfl) hc16 hτD hK4t hα 0 t ht0
    simp only [iteratedDeriv_zero, zero_add, pow_one] at h0
    refine h0.trans ?_
    have hti : t⁻¹ ≤ 2 / sa := by
      rw [inv_eq_one_div, div_le_div_iff₀ ht0 hsa]; linarith only [ht]
    have : (c ^ (-(1 / 4 : ℝ))) ^ 4 + (c ^ (-(1 / 4 : ℝ))) ^ 6 * t⁻¹ ≤ (1 + 2 / sa) * c⁻¹ := by
      have h1 : (c ^ (-(1 / 4 : ℝ))) ^ 6 * t⁻¹ ≤ c⁻¹ * (2 / sa) :=
        mul_le_mul hτ6 hti (by positivity) (by positivity)
      rw [hτ4]; nlinarith only [h1]
    have h2 := mul_le_mul_of_nonneg_left this (by have := hD0 0; positivity : 0 ≤ D 0 * (1 + K4))
    calc _ ≤ D 0 * (1 + K4) * ((c ^ (-(1 / 4 : ℝ))) ^ 4 + (c ^ (-(1 / 4 : ℝ))) ^ 6 * t⁻¹) := le_refl _
      _ ≤ D 0 * (1 + K4) * ((1 + 2 / sa) * c⁻¹) := h2
      _ = E * c⁻¹ := by rw [hE]; ring
  have h1 := (abs_le.mp (hbd (le_refl (sa / 2)))).2
  have h2 := (abs_le.mp (hbd (t := sa) (by linarith only [hsa]))).1
  have hbp : |deriv (binetPhase c) sa| ≤ 1 / (12 * c) := by
    have := iteratedDeriv_binetPhase_le StripKernelChoice.ce hc1 (k := 1) le_rfl sa
    simpa [iteratedDeriv_one] using this
  have hbp1 : c⁻¹ * deriv (binetPhase c) sa ≤ c⁻¹ := by
    have h3 : deriv (binetPhase c) sa ≤ 1 := by
      have := (le_abs_self _).trans hbp
      have h4 : 1 / (12 * c) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hc16]
      linarith only [this, h4]
    have := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hc0.le)
    linarith only [this]
  have hgap : g0 ≤ uctM sa - uctM (sa / 2) :=
    uctM_lower_slope (a := sa / 2) (b := sa) (x := sa / 2) (y := sa) (by positivity) le_rfl (by linarith only [hsa]) le_rfl
  have hEc : (2 * E + 1) * c⁻¹ ≤ g0 := by
    have : (2 * E + 1) / g0 < c := by linarith only [hcE]
    rw [div_lt_iff₀ hg00] at this
    rw [← div_eq_mul_inv, div_le_iff₀ hc0]; linarith only [this]
  unfold farRt
  nlinarith only [h1, h2, hbp1, hgap, hEc]

/-- The datum `I_osc^{ĥ,D}(u)` is nonnegative for `u > 0`. -/
lemma hhatIoscD_nonneg {K4 : ℝ} (h : FctWarpSolveStmtK StripKernelChoice.ce K4) {c u : ℝ} (hu : 0 < u) :
    0 ≤ hhatIoscD h c u := by
  have hDdef : hhatIoscD h c u = Real.exp (vTotal StripKernelChoice.ce K4 c (fctWarpAlphaK StripKernelChoice.ce h (-1) c)
      (c ^ (-(1 / 4 : ℝ))) (tau0 u)) * uctIoscH u := rfl
  rw [hDdef]
  have : 0 ≤ uctIoscH u := by
    unfold uctIoscH
    rw [uctHCE_one_add_re]
    have := uctMderiv_pos (tau0_pos hu)
    unfold uctAlphaOsc
    positivity
  positivity

end FormalResearch.SignUncertainty
