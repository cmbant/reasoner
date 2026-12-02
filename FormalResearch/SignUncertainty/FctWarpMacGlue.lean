/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacBStmt
public import FormalResearch.SignUncertainty.FctNcBoundsK
public import FormalResearch.SignUncertainty.FctWarpMainK

/-!
# `fct:warp-asymp` (3), macroscopic band: the statement

`farR_gap`: `R(s/2) ≤ R̃(s)` for `c` large.  `fctWarpMacStmt_proved`: `FctWarpMacStmt h` for every datum `h`, by gluing the
regime A bound `macStmtA` (`L ≤ R̃(s_a)`) and the regime B bound `macStmtB` (`R(s_a/2) ≤ L ≤ ¼ log c`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Real
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
  FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctCompD

/-- `|R(t) - m(t)| ≤ E/c` for `t ≥ b`. -/
lemma farR_close (kind : StripKernelChoice) {K4 b : ℝ} (hK4 : 1 ≤ K4) (hb : 0 < b) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {ε c α t : ℝ}, Zp kind K4 ε c α → b ≤ t → |farRK kind K4 ε c α t - uctM t| ≤ E / c := by
  obtain ⟨D, hD0, hD⟩ := farR_err_sharp kind
  refine ⟨D 0 * (1 + K4) * (1 + 1 / b), by have := hD0 0; positivity, ?_⟩
  intro ε c α t hZ ht
  have hc0 : 0 < c := by linarith only [hZ.hc]
  have ht0 : 0 < t := lt_of_lt_of_le hb ht
  have h := hD hZ.hK4 hZ.hε hZ.hc hZ.hτD hZ.hK4τ hZ.hα 0 t ht0
  rw [iteratedDeriv_zero, iteratedDeriv_zero] at h
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁1 : τ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hZ.hc]) (by norm_num)
  have hc4 : τ₁ ^ 4 = c⁻¹ := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]; norm_num
  have h6 : τ₁ ^ 6 ≤ τ₁ ^ 4 := pow_le_pow_of_le_one hτ₁0.le hτ₁1 (by norm_num)
  have hsi : (t ^ (0 + 1))⁻¹ ≤ 1 / b := by
    simp only [zero_add, pow_one]; rw [one_div]; exact inv_anti₀ hb ht
  have : τ₁ ^ 4 + τ₁ ^ 6 * (t ^ (0 + 1))⁻¹ ≤ (1 + 1 / b) * c⁻¹ := by
    rw [← hc4]
    nlinarith only [mul_le_mul h6 hsi (by positivity) (by positivity), pow_pos hτ₁0 4]
  have h0 : 0 ≤ D 0 * (1 + K4) := by have := hD0 0; positivity
  have := mul_le_mul_of_nonneg_left this h0
  calc _ ≤ D 0 * (1 + K4) * (τ₁ ^ 4 + τ₁ ^ 6 * (t ^ (0 + 1))⁻¹) := h
    _ ≤ D 0 * (1 + K4) * ((1 + 1 / b) * c⁻¹) := this
    _ = _ := by field_simp

/-- `R(s/2) ≤ R̃(s)` for `c` large (`m` gains a constant between `s/2` and `s`, the errors are `O(1/c)`). -/
lemma farR_gap (kind : StripKernelChoice) {K4 sa : ℝ} (hK4 : 1 ≤ K4) (hsa : 0 < sa) :
    ∃ c₀ : ℝ, 16 ≤ c₀ ∧ ∀ {ε c α : ℝ}, Zp kind K4 ε c α → c₀ ≤ c →
      farRK kind K4 ε c α (sa / 2) ≤ farRt kind K4 ε c α sa := by
  have hs2 : 0 < sa / 2 := by positivity
  obtain ⟨E, hE0, hE⟩ := farR_close kind (K4 := K4) hK4 hs2
  have hgap := uctM_lower_slope (a := sa / 2) (b := sa) (x := sa / 2) (y := sa) hs2 le_rfl
    (by linarith only [hsa]) le_rfl
  set g : ℝ := sa / 2 / (1 + sa ^ 2) * (sa - sa / 2) with hg
  have hg0 : 0 < g := by
    have : 0 < sa - sa / 2 := by linarith only [hsa]
    rw [hg]; positivity
  refine ⟨max 16 ((2 * E + 1) / g + 1), le_max_left _ _, ?_⟩
  intro ε c α hZ hc
  have hc0 : 0 < c := by linarith only [hZ.hc]
  have hc1 : 1 ≤ c := by linarith only [hZ.hc]
  have hcg : (2 * E + 1) / g + 1 ≤ c := (le_max_right _ _).trans hc
  have hEc : (2 * E + 1) / c ≤ g := by
    rw [div_le_iff₀ hc0]
    have : (2 * E + 1) / g < c := by linarith only [hcg]
    rw [div_lt_iff₀ hg0] at this
    linarith only [this]
  have e0 := hE hZ (le_refl (sa / 2))
  have e1 := hE hZ (show sa / 2 ≤ sa by linarith only [hsa])
  have hb : |c⁻¹ * deriv (binetPhase c) sa| ≤ 1 / c := by
    have h1 := iteratedDeriv_binetPhase_le kind hc1 (k := 1) le_rfl sa
    rw [iteratedDeriv_one] at h1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc0)]
    have h2 : |deriv (binetPhase c) sa| ≤ 1 := by
      refine h1.trans ?_
      rw [Nat.factorial_one, Nat.cast_one, div_le_one (by positivity)]; linarith only [hc1]
    calc c⁻¹ * |deriv (binetPhase c) sa| ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 / c := by ring
  have hsplit : (2 * E + 1) / c = 2 * (E / c) + 1 / c := by ring
  unfold farRt
  have := (abs_le.mp e0).2
  have := (abs_le.mp e1).1
  have := (abs_le.mp hb).1
  linarith only [hgap, hEc, hsplit, this, e0, e1, hb, abs_le.mp e0, abs_le.mp e1, abs_le.mp hb]

set_option maxHeartbeats 3200000 in
/-- **`fct:warp-asymp` (3), macroscopic band** (lower-bound form), kind-indexed statement at the star kernel. -/
theorem fctWarpMacStmtK_of (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK kind K4) (hNcB : FctNcBoundsStmtK kind h) (hMain : FctWarpMainStmtK kind h) :
    FctWarpMacStmtK kind h := by
  obtain ⟨CA, cA, sa, hCA, hcA2, hsa0, hsa10, hA⟩ := macStmtAK kind hK4 h hNcB hMain
  have hsa2 : 0 < sa / 2 := by positivity
  obtain ⟨CB, cB, hCB, hcB2, hB⟩ := macStmtBK kind hK4 h hNcB hMain (τa := sa / 2) hsa2 (by linarith only [hsa10])
  obtain ⟨cg, hcg16, hgap⟩ := farR_gap kind hK4 hsa0
  obtain ⟨KL, cP, hKL0, hcP16, hP⟩ := macPre kind hK4 h hNcB hMain
  obtain ⟨cBas, hcBas16, hbasic⟩ := mac_basic kind K4 hK4 KL
  refine ⟨max CA CB, max (max cA cB) (max cg (max cP cBas)), le_max_of_le_left hCA, ?_, ?_⟩
  · exact le_max_of_le_left (le_max_of_le_left hcA2)
  intro ε c ξ hε hc hξ hL3 hL4
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcA, hcB⟩, ⟨hcg, hcP, hcBas⟩⟩ := hc
  obtain ⟨hL1b, hαb, -, -, -, -⟩ := hP hε hcP hξ
  obtain ⟨hτD, hK4t, -, -⟩ := hbasic hcBas hL1b hαb
  have hc16 : 16 ≤ c := by linarith only [hcP16, hcP]
  have hZ : Zp kind K4 ε c (fctWarpAlphaK kind h ε c) := ⟨hK4, kindEps_disj kind hε, hc16, hτD, hK4t, hαb⟩
  set L : ℝ := Real.log (π ^ 2 * ξ) with hL
  have hc0 : 0 < c := by linarith only [hc16]
  have hδ : 0 < physDelta c := uctM_pos (Real.rpow_pos_of_pos hc0 _)
  have hLpos : 0 < L := by linarith only [hL3, hδ]
  have hY : 0 ≤ c⁻¹ * uctIfl L * (c⁻¹ + c ^ (-2 : ℝ) * L ^ (-2 : ℝ)) := by
    have : 0 ≤ uctIfl L := by
      unfold uctIfl; exact mul_nonneg uctAlphaFl_pos.le (Real.rpow_nonneg hLpos.le _)
    have h2 : 0 ≤ c ^ (-2 : ℝ) * L ^ (-2 : ℝ) := mul_nonneg (Real.rpow_nonneg hc0.le _) (Real.rpow_nonneg hLpos.le _)
    positivity
  by_cases hcase : L ≤ farRt kind K4 ε c (fctWarpAlphaK kind h ε c) sa
  · have := hA hε hcA hξ hL3 hcase
    have h2 : CA * (c⁻¹ * uctIfl L * (c⁻¹ + c ^ (-2 : ℝ) * L ^ (-2 : ℝ))) ≤
        max CA CB * (c⁻¹ * uctIfl L * (c⁻¹ + c ^ (-2 : ℝ) * L ^ (-2 : ℝ))) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hY
    linarith only [this, h2]
  · push Not at hcase
    have hLa : farRK kind K4 ε c (fctWarpAlphaK kind h ε c) (sa / 2) ≤ L := (hgap hZ hcg).trans hcase.le
    have := hB hε hcB hξ hLa hL4
    have h2 : CB * (c⁻¹ * uctIfl L * (c⁻¹ + c ^ (-2 : ℝ) * L ^ (-2 : ℝ))) ≤
        max CA CB * (c⁻¹ * uctIfl L * (c⁻¹ + c ^ (-2 : ℝ) * L ^ (-2 : ℝ))) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hY
    linarith only [this, h2]

/-- The macroscopic-band statement at the star kernel. -/
theorem fctWarpMacStmtK_star {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.star K4) :
    FctWarpMacStmtK StripKernelChoice.star h :=
  fctWarpMacStmtK_of .star hK4 h (fctNcBoundsK_star hK4 h) (warpMainK_star hK4 h)

/-- **`fct:warp-asymp` (3), macroscopic band for the CE warp** (lower-bound form; `-h_c` side): `FctWarpMacStmtK .ce h`. -/
theorem fctWarpMacStmtK_ce {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4) :
    FctWarpMacStmtK StripKernelChoice.ce h :=
  fctWarpMacStmtK_of .ce hK4 h (fctNcBoundsK_ce hK4 h) (warpMainStmtK_ce hK4 h)

/-- info: 'FormalResearch.SignUncertainty.fctWarpMacStmtK_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpMacStmtK_ce

/-- **`fct:warp-asymp` (3), macroscopic band** (lower-bound form), for every datum (star case of `fctWarpMacStmtK_star`). -/
theorem fctWarpMacStmt_proved {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) : FctWarpMacStmt h := by
  obtain ⟨C, c₀, hC, hc₀, H⟩ := fctWarpMacStmtK_star hK4 h
  refine ⟨C, c₀, hC, hc₀, fun {ε c ξ} hε hc hξ hL3 hL4 => ?_⟩
  have := H hε hc hξ hL3 hL4
  rwa [fctNinvK_star (K4 := K4) h ε c, warpMainNoRightDensityK_star h ε c ξ] at this

/-- info: 'FormalResearch.SignUncertainty.fctWarpMacStmt_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctWarpMacStmt_proved

/-- info: 'FormalResearch.SignUncertainty.farR_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farR_gap

end FormalResearch.SignUncertainty
