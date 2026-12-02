/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidSaddleJac
public import FormalResearch.SignUncertainty.FctInnerFactorsA

/-!
# Middle band: the kill-factor term at the saddle (`fct:warp-mid`)

Leaf module.  On the middle band, at the saddle `u₀ = 2 √v ∈ (0, U_c)`, the term
`L₁ · φ_kill-div(T(u₀))` is `O(L³)` with an absolute constant (`mid_killfactor_bound`), from the
`𝒮⁶` bound `fctInner_phiKillDivM_sym` at `r = 0`, `L₁ ≤ 8 c^{-2/3}` and `u₀² = 4 v ≲ c^{2/3} L`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctSymA FormalResearch.Special FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

theorem mid_killfactor_boundK (kind : StripKernelChoice) : ∃ C_w c₀ : ℝ, 0 ≤ C_w ∧ ∀ {K4 : ℝ}, 1 ≤ K4 →
    ∀ (h : FctWarpSolveStmtK kind K4) {Sw : ℝ}, 900 ≤ Sw → ∀ {ε c L : ℝ}, kindEps kind ε → c₀ ≤ c →
    MidBandGeomK kind h ε c L Sw →
    let α := fctWarpAlphaK kind h ε c
    let V := concreteInnerVK kind K4 ε c L α
    let v := -winUhatK kind K4 ε c α L
    let u₀ := 2 * Real.sqrt v
    ‖((fctWarpL1K kind h ε c : ℝ) : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u₀)‖
      ≤ C_w * L ^ 3 := by
  obtain ⟨C, c₁, hC0, _, hPk⟩ := fctInner_phiKillDivM_sym (pbKV_nonnegK kind)
  refine ⟨8 * C * 64 * 1728, c₁, by positivity, ?_⟩
  intro K4 hK4 h Sw hSw ε c L hε hc hg α V v u₀
  have hc0 : 0 < c := hg.hc0
  have hsad := (mid_saddle_jac_eqK kind hK4 hε h hg).1
  have hsym := hPk hc hg.hjets_V
  have h0 := hsym.2 0 (by norm_num) u₀ ⟨hsad.1.le, hsad.2.le⟩
  rw [iteratedDerivWithin_zero] at h0
  have hL1p : 0 < fctWarpL1K kind h ε c := hg.hL1_pos
  have hL1b : fctWarpL1K kind h ε c ≤ 8 * c ^ (-(2 / 3 : ℝ)) := hg.hL1_bd
  have hL1L : fctWarpL1K kind h ε c < L := hg.hL1_lt
  have hv100 : 100 ≤ v := hg.hv_lo
  have hvle := hg.hv_comp.2
  have hu0sq : u₀ ^ 2 = 4 * v := by
    show (2 * Real.sqrt v) ^ 2 = 4 * v
    rw [mul_pow, Real.sq_sqrt (by linarith only [hv100])]; norm_num
  have hu0nn : 0 ≤ u₀ := hsad.1.le
  have hu020 : 20 ≤ u₀ := by nlinarith only [hu0sq, hv100, hu0nn]
  -- rpow arithmetic
  set a : ℝ := c ^ (-(2 / 3 : ℝ)) with ha
  set w : ℝ := c ^ (2 / 3 : ℝ) with hw
  set b : ℝ := c ^ (-(4 / 3 : ℝ)) with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos hc0 _
  have hw0 : 0 < w := Real.rpow_pos_of_pos hc0 _
  have hb0 : 0 < b := Real.rpow_pos_of_pos hc0 _
  have haw : a * w = 1 := by
    rw [ha, hw, ← Real.rpow_add hc0]; norm_num
  have hbw : b = a * a := by
    rw [hb, ha, ← Real.rpow_add hc0]; norm_num
  have h2 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have h2p : (0 : ℝ) < (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
  have hLp : 0 < L := hL1p.trans hL1L
  have hwL : 0 ≤ w * L := by positivity
  have hv3 : v ≤ 3 * (w * L) := by
    have hh : 2 * (100 / 92) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * w * L
        = (2 * (100 / 92) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * (w * L) := by ring
    rw [hh] at hvle
    have : 2 * (100 / 92) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 3 := by linarith only [h2]
    have hvle' : v ≤ 2 * (100 / 92) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (w * L) := hvle
    nlinarith only [hvle', this, hwL]
  have hu2 : u₀ ^ 2 ≤ 12 * (w * L) := by linarith only [hu0sq, hv3]
  have hu6 : (1 + u₀) ^ 6 ≤ 64 * 1728 * (w * L) ^ 3 := by
    have h1 : 1 + u₀ ≤ 2 * u₀ := by linarith only [hu020]
    have h3 : (1 + u₀) ^ 6 ≤ (2 * u₀) ^ 6 := pow_le_pow_left₀ (by linarith only [hu0nn]) h1 6
    have h4 : (u₀ ^ 2) ^ 3 ≤ (12 * (w * L)) ^ 3 := pow_le_pow_left₀ (by positivity) hu2 3
    have h5 : (2 * u₀) ^ 6 = 64 * (u₀ ^ 2) ^ 3 := by ring
    have h6 : (12 * (w * L)) ^ 3 = 1728 * (w * L) ^ 3 := by ring
    nlinarith only [h3, h4, h5, h6]
  have h0' : ‖phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u₀)‖ ≤ C * b * (1 + u₀) ^ 6 := by
    have := h0
    simp only [Nat.cast_zero, sub_zero] at this
    rw [show (1 + u₀) ^ (6 : ℝ) = (1 + u₀) ^ (6 : ℕ) from by
      rw [← Real.rpow_natCast]; norm_num] at this
    exact this
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL1p.le]
  have hCb : 0 ≤ C * b := by positivity
  have hpow0 : 0 ≤ (1 + u₀) ^ 6 := by positivity
  have hstep1 : ‖phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u₀)‖
      ≤ C * b * (64 * 1728 * (w * L) ^ 3) :=
    h0'.trans (mul_le_mul_of_nonneg_left hu6 hCb)
  have hnn : 0 ≤ ‖phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u₀)‖ := norm_nonneg _
  have hstep2 : fctWarpL1K kind h ε c * ‖phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u₀)‖
      ≤ (8 * a) * (C * b * (64 * 1728 * (w * L) ^ 3)) :=
    mul_le_mul hL1b hstep1 hnn (by positivity)
  have hfin : (8 * a) * (C * b * (64 * 1728 * (w * L) ^ 3))
      = 8 * C * 64 * 1728 * L ^ 3 * ((a * w) * (a * w) * (a * w)) := by
    rw [hbw]; ring
  rw [hfin, haw] at hstep2
  linarith only [hstep2]

theorem mid_killfactor_bound : ∃ C_w c₀ : ℝ, 0 ≤ C_w ∧ ∀ {K4 : ℝ}, 1 ≤ K4 →
    ∀ (h : FctWarpSolveStmt K4) {Sw : ℝ}, 900 ≤ Sw → ∀ {ε c L : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
    MidBandGeom h ε c L Sw →
    let α := fctWarpAlpha h ε c
    let V := concreteInnerV K4 ε c L α
    let v := -winUhat K4 ε c α L
    let u₀ := 2 * Real.sqrt v
    ‖((fctWarpL1 h ε c : ℝ) : ℂ) * phiKillDivM (c ^ (-(1 / 12 : ℝ))) (fctInnerT c V u₀)‖
      ≤ C_w * L ^ 3 :=
  mid_killfactor_boundK StripKernelChoice.star

end FormalResearch.SignUncertainty
