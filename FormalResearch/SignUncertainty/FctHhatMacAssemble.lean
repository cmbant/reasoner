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
`HhatCurvAbsorb` is the absorption of the curvature term into the paper's error terms.  `Δ_curv` does not vanish outside
`supp v` (`θ_D` is non-local), but `(fct:curv-tail)` (`|Δ_curv(τ)| ≤ C τ₁³` near 0, `≤ C τ₁⁷ τ⁻⁴` beyond `12 τ₁`) makes the error
`≲ c^{-1/4} c^{-2} I_fl(L)` on the whole band; this is proved in `FctHhatCurvAbsorb` (`hhatCurvAbsorb_ce`, `fctHhatMac_ce`).

Class: `fctHhatMac_of_curvAbsorb` is the reduction; the absorption itself is proved in `FctHhatCurvAbsorb`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctSym
  FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- The paper's absorption of the curvature factor `1 + Δ_curv(τ₀(L̃))` of the saddle modulus into the error terms of `fct:hhat-mac`:
`c⁻¹ I_osc^{ĥ,D}(L̃) |Δ_curv(τ₀(L̃))| ≲ c⁻¹ I_fl^{ĥ}(L)(c^{-2}L^{-2} + c⁻¹) + c^{-2} e^L I_osc^{ĥ,D}(L̃) + c^{-3/2} 1_{L ≤ 144δ_L} + c^{-1/4} c^{-2} I_fl(L)`. -/
def HhatCurvAbsorb {K4 : ℝ} (h : FctWarpSolveStmtK StripKernelChoice.ce K4) : Prop :=
  ∃ Ca c₁ : ℝ, 0 ≤ Ca ∧ ∀ {c L : ℝ}, c₁ ≤ c → 3 / 4 * physDelta c ≤ L → L ≤ 1 / 4 * Real.log c →
    c⁻¹ * hhatIoscD h c (L - physShift (-1) c) *
        |stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.ce K4 (c ^ (-(1 / 4 : ℝ))))) (tau0 (L - physShift (-1) c))| ≤
      Ca * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) +
        c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - physShift (-1) c) +
        c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then 1 else 0) + c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L)

/-- **`FctHhatMacStmt` from regimes A and B and the curvature absorption.** -/
theorem fctHhatMac_of_curvAbsorb {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4)
    (hab : HhatCurvAbsorb h) : FctHhatMacStmt h := by
  obtain ⟨Ca, c1, hCa0, habs⟩ := hab
  obtain ⟨CA, cA, sa, hCA0, hcA2, hsa0, hsa10, hA⟩ := hhatStmtA_sharp hK4 h
  obtain ⟨CB, cB, hCB0, hcB2, hB⟩ := hhatStmtB_sharp hK4 h (τa := sa / 2) (by positivity) (by linarith only [hsa10])
  obtain ⟨cg, hcg16, hglue⟩ := hhat_glue (K4 := K4) hK4 hsa0
  obtain ⟨KL, cP, hKL0, hcP16, hP⟩ := macPre StripKernelChoice.ce hK4 h (fctNcBoundsK_ce hK4 h) (warpMainStmtK_ce hK4 h)
  obtain ⟨cB', hcB16, hbasic⟩ := mac_basic StripKernelChoice.ce K4 hK4 KL
  obtain ⟨a₀, _, cδ, ha₀, _, hcδ1, hδb⟩ := physDelta_bounds
  obtain ⟨Kθ, hKθ⟩ := FctSym.ctTheta1_bound
  have hKθ0 : 0 ≤ Kθ := (abs_nonneg _).trans (hKθ (-1))
  obtain ⟨cu, hcu1, hcub⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2) (η := (3 / 8 * a₀) / (Kθ + 1)) (by norm_num) (by positivity)
  refine ⟨CA * (1 + Ca) + CB, max (max (max (max cA cB) (max cg cP)) (max (max cB' c1) 60)) (max cδ cu), by positivity,
    ((le_max_right _ _).trans' (le_max_right _ _)).trans (le_max_left _ _), ?_⟩
  intro c L hc h34 hL4
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hcA, hcB⟩, ⟨hcg, hcP⟩⟩, ⟨hcB', hc1⟩, hc60⟩, ⟨hcδ, hcu⟩⟩ := hc
  have hc0 : 0 < c := by linarith only [hc60]
  have hδ : 0 < physDelta c := uctM_pos (Real.rpow_pos_of_pos hc0 _)
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) h34
  have hu_pos : 0 < L - physShift (-1) c := by
    have hδ_lo : a₀ * c ^ (-(1 / 2 : ℝ)) ≤ physDelta c := (hδb c hcδ).1
    have hshift : |physShift (-1) c| ≤ (3 / 8 * a₀) * c ^ (-(1 / 2 : ℝ)) := by
      unfold physShift
      rw [abs_div, abs_of_pos hc0]
      have hsplit : c⁻¹ = c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hc0, ← Real.rpow_neg_one]; norm_num
      rw [div_eq_mul_inv, hsplit, ← mul_assoc]
      have h1 : |ctTheta1 (-1)| * c ^ (-(1 / 2 : ℝ)) ≤ 3 / 8 * a₀ := by
        calc |ctTheta1 (-1)| * c ^ (-(1 / 2 : ℝ))
            ≤ Kθ * ((3 / 8 * a₀) / (Kθ + 1)) :=
              mul_le_mul (hKθ (-1)) (hcub c hcu) (Real.rpow_pos_of_pos hc0 _).le hKθ0
          _ ≤ 3 / 8 * a₀ := by
              rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
              nlinarith
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hc0 _).le
    have hle := (abs_le.mp hshift).2
    have hpos : 0 < (3 / 8 * a₀) * c ^ (-(1 / 2 : ℝ)) := by positivity
    linarith only [h34, hδ_lo, hle, hpos]
  obtain ⟨hL1b, hαb, -, -, -, -⟩ := hP (ε := -1) (ξ := 1) rfl hcP one_pos
  obtain ⟨hτD, hK4t, -, -⟩ := hbasic hcB' hL1b hαb
  have hg := hglue (c := c) (α := fctWarpAlphaK StripKernelChoice.ce h (-1) c) hcg hτD hK4t hαb
  have hn1 : 0 ≤ c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) := by
    have hα0 := uctAlphaHhat_pos
    unfold uctIflHhat; positivity
  have hn_osc : 0 ≤ c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - physShift (-1) c) := by
    have hD0 : 0 ≤ hhatIoscD h c (L - physShift (-1) c) := by
      unfold hhatIoscD
      exact mul_nonneg (Real.exp_pos _).le (uctIoscH_nonneg hu_pos)
    positivity
  have hn2 : 0 ≤ c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then (1 : ℝ) else 0) := by
    split_ifs <;> positivity
  have hn3 : 0 ≤ c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L := by
    have := ceK_pos; have := ceCs_pos
    unfold uctIfl uctAlphaFl; positivity
  rcases le_or_gt L (farRt StripKernelChoice.ce K4 (-1) c (fctWarpAlphaK StripKernelChoice.ce h (-1) c) sa) with hLa | hLb
  · have h1 := hA hcA h34 hLa
    have h2 := mul_le_mul_of_nonneg_left (habs hc1 h34 hL4) hCA0
    have hS0 : 0 ≤ c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) +
        c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - physShift (-1) c) +
        c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then (1 : ℝ) else 0) + c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L := by
      linarith only [hn1, hn_osc, hn2, hn3]
    nlinarith only [h1, h2, hn1, hn_osc, hn2, hn3, mul_nonneg hCA0 hn_osc, mul_nonneg hCA0 hn2, mul_nonneg hCA0 hn3,
      mul_nonneg hCB0 hS0]
  · have h1 := hB hcB (hg.trans hLb.le) hL4
    have hS0 : 0 ≤ CA * (1 + Ca) * (c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c (L - physShift (-1) c) +
        c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then (1 : ℝ) else 0) +
        c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L) := by positivity
    nlinarith only [h1, hn1, hn_osc, hn2, hn3, mul_nonneg hCA0 hn1, mul_nonneg hCA0 hn_osc, mul_nonneg hCA0 hn2, mul_nonneg hCA0 hn3,
      mul_nonneg (mul_nonneg hCA0 hCa0) hn1, mul_nonneg (mul_nonneg hCA0 hCa0) hn_osc,
      mul_nonneg (mul_nonneg hCA0 hCa0) hn2, mul_nonneg (mul_nonneg hCA0 hCa0) hn3,
      mul_nonneg hCB0 hn_osc, mul_nonneg hCB0 hn2, mul_nonneg hCB0 hn3]

/-- info: 'FormalResearch.SignUncertainty.fctHhatMac_of_curvAbsorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctHhatMac_of_curvAbsorb

end FormalResearch.SignUncertainty
