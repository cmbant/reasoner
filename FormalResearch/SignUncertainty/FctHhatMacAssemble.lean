/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatMacGlue
public import FormalResearch.SignUncertainty.FctHhatStmtA
public import FormalResearch.SignUncertainty.FctHhatStmt

/-!
# `ĥ` macroscopic band: assembly of `FctHhatMacStmt` from regimes A and B (`fct:hhat-mac`)

Regime A (`hhatStmtA`, `¾δ_L ≤ L ≤ R̃(s_a)`) carries the explicit curvature term `c⁻¹ I_osc^{ĥ,D} |Δ_curv(τ₀(L̃))|`; regime B
(`hhatStmtB`, `L ≥ R(s_a/2)`) is already in the paper's form, and the two overlap (`hhat_glue`).
`HhatCurvAbsorb` is the paper's absorption of the curvature term into `c^{-3/2} 1_{L ≤ 144δ_L} + c^{-1/4} c^{-2} I_fl(L) +
c⁻¹ I_fl^{ĥ}(L)(c^{-2}L^{-2} + c⁻¹ e^L)`.  The paper justifies it by "`Δ_curv` vanishes for `τ̃₀ ≥ 10τ₁`", which is false:
`θ_D(τ) = ∫ (v(τ+z) - v(τ))/sinh(πz) dz` does not vanish outside `supp v`, and the proved tail is only
`|Δ_curv(τ)| ≤ C τ₁⁷ τ⁻⁴` (`stripDeltaCurv_bounds`), which gives an error `≍ c^{-11/4} L^{-5/2}` above `144δ_L`, too large for the stated terms
on `[144δ_L, c^{-3/8}]`.  So `fctHhatMac_of_curvAbsorb` is the exact reduction of `FctHhatMacStmt` to this one stated absorption.

Class: proved under the explicit hypothesis `HhatCurvAbsorb`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctSym
  FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- The paper's absorption of the curvature factor `1 + Δ_curv(τ₀(L̃))` of the saddle modulus into the error terms of `fct:hhat-mac`:
`c⁻¹ I_osc^{ĥ,D}(L̃) |Δ_curv(τ₀(L̃))| ≲ c^{-3/2} 1_{L ≤ 144δ_L} + c⁻¹ I_fl^{ĥ}(L)(c^{-2}L^{-2} + c⁻¹ e^L) + c^{-1/4} c^{-2} I_fl(L)`. -/
def HhatCurvAbsorb {K4 : ℝ} (h : FctWarpSolveStmtK StripKernelChoice.ce K4) : Prop :=
  ∃ Ca c₁ : ℝ, 0 ≤ Ca ∧ ∀ {c L : ℝ}, c₁ ≤ c → 3 / 4 * physDelta c ≤ L → L ≤ 1 / 4 * Real.log c →
    c⁻¹ * hhatIoscD h c (L - physShift (-1) c) *
        |stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.ce K4 (c ^ (-(1 / 4 : ℝ))))) (tau0 (L - physShift (-1) c))| ≤
      Ca * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ * Real.exp L) +
        c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then 1 else 0) + c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L)

/-- **`FctHhatMacStmt` from regimes A and B and the curvature absorption.** -/
theorem fctHhatMac_of_curvAbsorb {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4)
    (hab : HhatCurvAbsorb h) : FctHhatMacStmt h := by
  obtain ⟨Ca, c1, hCa0, habs⟩ := hab
  obtain ⟨CA, cA, sa, hCA0, hcA2, hsa0, hsa10, hA⟩ := hhatStmtA hK4 h
  obtain ⟨CB, cB, hCB0, hcB2, hB⟩ := hhatStmtB hK4 h (τa := sa / 2) (by positivity) (by linarith only [hsa10])
  obtain ⟨cg, hcg16, hglue⟩ := hhat_glue (K4 := K4) hK4 hsa0
  obtain ⟨KL, cP, hKL0, hcP16, hP⟩ := macPre StripKernelChoice.ce hK4 h (fctNcBoundsK_ce hK4 h) (warpMainStmtK_ce hK4 h)
  obtain ⟨cB', hcB16, hbasic⟩ := mac_basic StripKernelChoice.ce K4 hK4 KL
  refine ⟨CA * (1 + Ca) + CB, max (max (max cA cB) (max cg cP)) (max (max cB' c1) 60), by positivity,
    (le_max_right _ _).trans' (le_max_right _ _), ?_⟩
  intro c L hc h34 hL4
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcA, hcB⟩, ⟨hcg, hcP⟩⟩, ⟨hcB', hc1⟩, hc60⟩ := hc
  have hc0 : 0 < c := by linarith only [hc60]
  have hδ : 0 < physDelta c := uctM_pos (Real.rpow_pos_of_pos hc0 _)
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) h34
  obtain ⟨hL1b, hαb, -, -, -, -⟩ := hP (ε := -1) (ξ := 1) rfl hcP one_pos
  obtain ⟨hτD, hK4t, -, -⟩ := hbasic hcB' hL1b hαb
  have hg := hglue (c := c) (α := fctWarpAlphaK StripKernelChoice.ce h (-1) c) hcg hτD hK4t hαb
  have hn1 : 0 ≤ c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ * Real.exp L) := by
    have hα0 := uctAlphaHhat_pos
    unfold uctIflHhat; positivity
  have hn2 : 0 ≤ c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then (1 : ℝ) else 0) := by
    split_ifs <;> positivity
  have hn3 : 0 ≤ c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L := by
    have := ceK_pos; have := ceCs_pos
    unfold uctIfl uctAlphaFl; positivity
  rcases le_or_gt L (farRt StripKernelChoice.ce K4 (-1) c (fctWarpAlphaK StripKernelChoice.ce h (-1) c) sa) with hLa | hLb
  · have h1 := hA hcA h34 hLa
    have h2 := mul_le_mul_of_nonneg_left (habs hc1 h34 hL4) hCA0
    have hS0 : 0 ≤ c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ * Real.exp L) +
        c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then (1 : ℝ) else 0) + c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L := by
      linarith only [hn1, hn2, hn3]
    nlinarith only [h1, h2, hn1, hn2, hn3, mul_nonneg hCA0 hn2, mul_nonneg hCA0 hn3, mul_nonneg hCB0 hS0]
  · have h1 := hB hcB (hg.trans hLb.le) hL4
    have hS0 : 0 ≤ CA * (1 + Ca) * (c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then (1 : ℝ) else 0) +
        c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L) := by positivity
    nlinarith only [h1, hn1, hn2, hn3, mul_nonneg hCA0 hn1, mul_nonneg hCA0 hn2, mul_nonneg hCA0 hn3,
      mul_nonneg (mul_nonneg hCA0 hCa0) hn1, mul_nonneg (mul_nonneg hCA0 hCa0) hn2, mul_nonneg (mul_nonneg hCA0 hCa0) hn3,
      mul_nonneg hCB0 hn2, mul_nonneg hCB0 hn3]

/-- info: 'FormalResearch.SignUncertainty.fctHhatMac_of_curvAbsorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctHhatMac_of_curvAbsorb

end FormalResearch.SignUncertainty
