/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpWinRSq
public import FormalResearch.SignUncertainty.FctInnerConcreteSetupK
public import FormalResearch.SignUncertainty.FctConcreteCfu
public import FormalResearch.SignUncertainty.FctExactIbp
public import FormalResearch.SignUncertainty.FctWarpTailBounds
public import FormalResearch.SignUncertainty.FctWarpLeftMidBand
public import FormalResearch.SignUncertainty.FctWarpSqOuter
public import FormalResearch.SignUncertainty.FctSplittingDescent
public import FormalResearch.SignUncertainty.FctWg1Win
public import FormalResearch.SignUncertainty.FctWarpAsympWinK

/-!
# Airy-window asymptotic `(fct:warp-win)` for `ctWwarp` (`fct:warp-asymp` (2), item 1)

Proves the fixed Airy window lower bound `fct_warp_win_bound` for `normDensity (ctWwarp ...)` on
`L ∈ (fctWarpL1 h ε c, Sw * c^{-2/3}]` using:
* exact zero cancellation `warpSqDensity_at_L1` (`fctWarpI = 0`) before dividing by `L - L₁`;
* continuous Airy-square divided difference `[A](û_L, û_1)` via `airySq_divided_diff_bound`;
* uniform `S.V`-based slope matching `win_uhat_slope_approx` (`fctKappa c * warpTauStar = c^{2/3}/ceCs`);
* `win_RSqIn_bounds` (`O(c^{-1/2} (L - L₁))`), `warpSqOut_mvt_bound`, `warpRightTailDensity_bound`,
  and `warpLeftTailDensity_mid_bound`.

Also provides `win_arg_g1_sub_uhat` and `win_vhat_sub_a1_of_delta_ge` for `fct:physical-positive` (i).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSymA
open FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-! ### 1. Airy-window variable and continuous Airy quotient -/

/-- The Airy-window spectral parameter `û_L = -κ_c * ã(L, α)` (`-v̂(L)` in the paper). -/
noncomputable def winUhat (K4 ε c α L : ℝ) : ℝ :=
  -fctKappa c * fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c (concreteBoxS K4 ε c)) (L, α)


lemma winUhatK_star (K4 ε c α L : ℝ) : winUhatK .star K4 ε c α L = winUhat K4 ε c α L := rfl

/-- The paper's `v̂(L) = -û_L`. -/
noncomputable def winVhat (K4 ε c α L : ℝ) : ℝ := -winUhat K4 ε c α L





lemma winAiryQuot_eq_ceG1_mul (u : ℝ) :
    ceG1 (airyZero 1) u * (airyZero 1 - u) = winAiryQuot u := by
  rcases eq_or_ne u (airyZero 1) with rfl | hne
  · simp [winAiryQuot_at_zero]
  · rw [winAiryQuot_eq_div hne]
    have hsq := ceG1_mul_sub_sq u
    have hne1 : airyZero 1 - u ≠ 0 := sub_ne_zero.mpr hne.symm
    have hsq' : (u - airyZero 1) ^ 2 = (airyZero 1 - u) ^ 2 := by ring
    rw [hsq'] at hsq
    field_simp [hne1]
    linarith [hsq]


/-! ### 2. Zero cancellation and continuous Airy-square divided difference -/

lemma warpSqDensity_at_L1 {K4 : ℝ} (h : FctWarpSolveStmt K4) {ε c : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hc : h.choose_spec.choose ≤ c) :
    warpSqDensity K4 ε c (fctWarpL1 h ε c) (fctWarpAlpha h ε c) (fctXi1 (fctWarpL1 h ε c)) = 0 :=
  warpSqDensity_at_L1K StripKernelChoice.star ((FctWarpSolveStmtK_star K4).mpr h) hε hc

lemma airySq_divided_diff_bound {M : ℝ} (hM : |airyZero 1| ≤ M) :
    ∃ C_A : ℝ, 0 ≤ C_A ∧ ∀ {u u₁ : ℝ}, |u| ≤ M → |u₁| ≤ M → u ≠ u₁ →
      |(airyAi u ^ 2 - airyAi u₁ ^ 2) / (u₁ - u) - winAiryQuot u| ≤ C_A * |u₁ - airyZero 1| :=
  airySq_divided_diff_boundK StripKernelChoice.star hM

/-! ### 3. `winUhat` slope identity and leading coefficient normalization -/


private lemma sV_sub_tauStar_le {K4 ε c : ℝ} (hvalid : concreteBoxValid K4 ε c)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ (concreteBoxS K4 ε c).Ω) {Y : ℝ} (hY : Y ∈ Yint) :
    |(concreteBoxS K4 ε c).V (q, Y) - warpTauStar| ≤ pbcV * pbC0 * c ^ (-(1 / 2 : ℝ)) :=
  sV_sub_tauStar_leK StripKernelChoice.star hvalid hq hY

/-- Core of the `û`-slope estimate: the mean value theorem for `x ↦ ã(x, α)` on `[L₁, L]` gives the slope as
`κ_c · V` at an interior point, and `V` is within `pbcV · pbC0 · c^{-1/2}` of `τ*` at that point and at `L`. -/
lemma uhat_slope_core {K4 ε c L1 L α : ℝ} (hvalid : concreteBoxValid K4 ε c) (hL1_lt : L1 < L)
    (hdom : ∀ x ∈ Icc L1 L, (x, α) ∈ concretePhaseDom pbellMin ε c) :
    ∃ Vξ : ℝ, |Vξ - warpTauStar| ≤ pbcV * pbC0 * c ^ (-(1 / 2 : ℝ)) ∧
      |(concreteBoxS K4 ε c).V ((concreteEll1 ε c L, (1 : ℝ), α),
          (concreteBoxS K4 ε c).A (concreteEll1 ε c L, (1 : ℝ), α)) - warpTauStar| ≤
        pbcV * pbC0 * c ^ (-(1 / 2 : ℝ)) ∧
      (winUhat K4 ε c α L1 - winUhat K4 ε c α L) / (L - L1) = fctKappa c * Vξ :=
  uhat_slope_coreK StripKernelChoice.star hvalid hL1_lt hdom

theorem win_uhat_slope_approx {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4)
    {Sw : ℝ} (hSw : 1 ≤ Sw) :
    ∃ (C_κ C_s c₀ : ℝ), 0 ≤ C_κ ∧ 0 ≤ C_s ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c → fctWarpL1 h ε c < L → L ≤ Sw * c ^ (-(2 / 3 : ℝ)) →
      let L1 := fctWarpL1 h ε c
      let α := fctWarpAlpha h ε c
      let κL := (1 / fctNc h ε c) * |uctCAi| * c ^ (-(5 / 6 : ℝ)) * winP0 K4 ε c L α *
        ((winUhat K4 ε c α L1 - winUhat K4 ε c α L) / (L - L1))
      |κL - ceK / ceCs| ≤ C_κ * c ^ (-(1 / 2 : ℝ)) ∧
      (3 / 4 : ℝ) * (ceK / ceCs) ≤ κL ∧ κL ≤ 2 * (ceK / ceCs) ∧
      |(winUhat K4 ε c α L1 - winUhat K4 ε c α L) - (c ^ (2 / 3 : ℝ) / ceCs) * (L - L1)| ≤
        C_s * c ^ (1 / 6 : ℝ) * (L - L1) :=
  win_uhat_slope_approxK StripKernelChoice.star hK4 ((FctWarpSolveStmtK_star K4).mpr h) hSw

/-! ### 4. Main fixed Airy window lower bound `(fct:warp-win)` -/

set_option maxHeartbeats 400000 in  -- defeq of the kind-indexed statement at `.star` (fctPhiHatK/ctWwarpK)
/-- **`fct:warp-win`** (Proposition FCT.5 (2), fixed Airy window `L ∈ (L₁, Sw c^{-2/3}]`):
for `1 ≤ K4`, `1 ≤ Sw`, `ε = ±1`, and `c ≥ c₀(K4, Sw)`,
`normDensity (ctWwarp (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h)) ε c) c (fctXi1 L)` is bounded below by
`(3 / 4) * (ceK / ceCs) * winAiryQuot (winUhat K4 ε c (fctWarpAlpha h ε c) L) - C_win * c ^ (-(4 / 3 : ℝ))`. -/
theorem fct_warp_win_bound {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) (Sw : ℝ) (hSw : 1 ≤ Sw) :
    ∃ C_win c₀ : ℝ, 0 ≤ C_win ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c → fctWarpL1 h ε c < L → L ≤ Sw * c ^ (-(2 / 3 : ℝ)) →
      (3 / 4 : ℝ) * (ceK / ceCs) * winAiryQuot (winUhat K4 ε c (fctWarpAlpha h ε c) L) -
          C_win * c ^ (-(4 / 3 : ℝ)) ≤
        normDensity (ctWwarp (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h)) ε c) c (fctXi1 L) :=
  fct_warp_win_boundK StripKernelChoice.star hK4 ((FctWarpSolveStmtK_star K4).mpr h) Sw hSw

/-- info: 'FormalResearch.SignUncertainty.fct_warp_win_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fct_warp_win_bound

end FormalResearch.SignUncertainty
