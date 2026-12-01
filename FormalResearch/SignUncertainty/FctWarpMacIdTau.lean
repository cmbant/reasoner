/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacIdLip

/-!
# Macroscopic band `fct:warp-asymp` (3): the point `τ₀(u)` next to the saddle

`m_diff_bounds`: `m0 a (b-a) ≤ m(b) - m(a) ≤ B b (b-a)` on `(0, 1/8]`; `tau_close`: if `|u - m(s)| ≤ D ≤ (3/32) m0 s²`
(`s ≤ 1/10`) then `τ₀(u) ∈ (3s/4, 5s/4)` and `|s - τ₀(u)| ≤ (4/(3 m0)) D / s`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

lemma m_diff_bounds : ∃ m0 B : ℝ, 0 < m0 ∧ 0 ≤ B ∧ ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ 1 / 8 →
    m0 * a * (b - a) ≤ uctM b - uctM a ∧ uctM b - uctM a ≤ B * b * (b - a) := by
  obtain ⟨m0, B, hm0, hmB, hpb⟩ := prof_bounds
  refine ⟨m0, B, hm0, by linarith, fun {a b} ha hab hb => ?_⟩
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  have hcont : ContinuousOn uctM (Icc a b) := fun x hx =>
    (hasDerivAt_uctM (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ uctM (Ioo a b) := fun x hx =>
    (hasDerivAt_uctM (lt_trans ha hx.1)).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope uctM h hcont hdiff
  have hξ0 : 0 < ξ := lt_trans ha hξ.1
  have hξ8 : ξ ≤ 1 / 8 := hξ.2.le.trans hb
  have hdd : deriv uctM ξ = uctMderiv ξ := (hasDerivAt_uctM hξ0).deriv
  rw [hdd, uctMderiv_eq_mul_mD hξ0 (by linarith)] at hξd
  obtain ⟨-, -, h3, h4, -⟩ := hpb (⟨hξ0, hξ8⟩ : ξ ∈ Ioc (0 : ℝ) (1 / 8))
  have hba : 0 < b - a := by linarith
  have e : uctM b - uctM a = ξ * mD ξ * (b - a) := by rw [hξd]; field_simp
  rw [e]
  constructor
  · have : m0 * a ≤ ξ * mD ξ := by nlinarith [hξ.1]
    exact mul_le_mul_of_nonneg_right this hba.le
  · have : ξ * mD ξ ≤ B * b := by nlinarith [hξ.2, hξ.1]
    exact mul_le_mul_of_nonneg_right this hba.le

lemma tau_close : ∃ m0 : ℝ, 0 < m0 ∧ ∀ {s u D : ℝ}, 0 < s → s ≤ 1 / 10 → |u - uctM s| ≤ D → D ≤ 3 / 32 * m0 * s ^ 2 →
    3 * s / 4 < tau0 u ∧ tau0 u < 5 * s / 4 ∧ |s - tau0 u| ≤ 4 / (3 * m0) * (D / s) := by
  obtain ⟨m0, B, hm0, hB, hd⟩ := m_diff_bounds
  refine ⟨m0, hm0, fun {s u D} hs hs10 hu hD => ?_⟩
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hu
  have hlo := (hd (a := 3 * s / 4) (b := s) (by positivity) (by linarith) (by linarith)).1
  have hhi := (hd (a := s) (b := 5 * s / 4) hs (by linarith) (by linarith)).1
  have hu' := abs_le.mp hu
  have hmlo : uctM (3 * s / 4) < u := by
    have : m0 * (3 * s / 4) * (s - 3 * s / 4) = 3 / 16 * m0 * s ^ 2 := by ring
    nlinarith [hD, hu'.1, this, hlo, mul_pos hm0 (pow_pos hs 2)]
  have hmhi : u < uctM (5 * s / 4) := by
    have : m0 * s * (5 * s / 4 - s) = 1 / 4 * m0 * s ^ 2 := by ring
    nlinarith [hD, hu'.2, this, hhi, mul_pos hm0 (pow_pos hs 2)]
  have hupos : 0 < u := lt_trans (uctM_pos (by positivity)) hmlo
  have hmτ : uctM (tau0 u) = u := ceEll_tau0 hupos
  have hτ0 : 0 < tau0 u := tau0_pos hupos
  have hmono := uctM_strictMonoOn
  have h1 : 3 * s / 4 < tau0 u := by
    by_contra h
    push Not at h
    have := hmono.monotoneOn hτ0 (mem_Ioi.mpr (by positivity : (0 : ℝ) < 3 * s / 4)) h
    rw [hmτ] at this; linarith
  have h2 : tau0 u < 5 * s / 4 := by
    by_contra h
    push Not at h
    have := hmono.monotoneOn (mem_Ioi.mpr (by positivity : (0 : ℝ) < 5 * s / 4)) hτ0 h
    rw [hmτ] at this; linarith
  refine ⟨h1, h2, ?_⟩
  have hτ8 : tau0 u ≤ 1 / 8 := by linarith
  have hkey : m0 * (3 * s / 4) * |s - tau0 u| ≤ D := by
    rcases le_total (tau0 u) s with h | h
    · have := (hd hτ0 h (by linarith)).1
      rw [abs_of_nonneg (by linarith : 0 ≤ s - tau0 u)]
      have h3 : m0 * (3 * s / 4) * (s - tau0 u) ≤ m0 * tau0 u * (s - tau0 u) := by
        have : 0 ≤ s - tau0 u := by linarith
        have h5 : 3 * s / 4 ≤ tau0 u := h1.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hm0.le) this
      rw [hmτ] at this
      linarith [hu'.1]
    · have := (hd hs h (by linarith)).1
      rw [abs_of_nonpos (by linarith : s - tau0 u ≤ 0), neg_sub]
      have h3 : m0 * (3 * s / 4) * (tau0 u - s) ≤ m0 * s * (tau0 u - s) := by
        have : 0 ≤ tau0 u - s := by linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hm0.le) this
      rw [hmτ] at this
      linarith [hu'.2]
  have h34 : 0 < m0 * (3 * s / 4) := by positivity
  calc |s - tau0 u| ≤ D / (m0 * (3 * s / 4)) := by rw [le_div_iff₀ h34]; linarith
    _ = 4 / (3 * m0) * (D / s) := by field_simp

end FormalResearch.SignUncertainty
