/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpWinMu
public import FormalResearch.SignUncertainty.FctWarpWinNode
public import FormalResearch.SignUncertainty.FctWarpWinWindowK

/-!
# Exact inner/outer decomposition and `winP0` bounds on the Airy window (`fct:warp-win`)

Splits `warpSqDensity K4 ε c L1 α (fctXi1 L)` on `L ∈ [fctWarpL1 h ε c, Sw * c^{-2/3}]` as
`winP0 K4 ε c L α * (airyAi û_L) ^ 2 + winRSqIn K4 ε c L1 α L + warpSqOut K4 ε c L1 α L`
and proves:
* `win_window_geom_props`: phase-domain membership, `(v̂_L - v̂_1)` two-sided `c^{2/3} (L - L_1)` bounds,
  and `|û_L| ≤ M_u`;
* `win_warpSqDensity_split`: exact inner/outer + Airy-square decomposition;
* `win_P0_bounds`: positive `c^{1/6}` bounds, exact `(ceK / ceCs)` product identity, and `C c^{1/6} (L - L1)` Lipschitz bound.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctPhiKill FormalResearch.SignUncertainty.FctSymA

namespace FormalResearch.SignUncertainty

/-! ### 1. Definitions and `fctS` linearity helpers -/

/-- Airy-square coefficient `P₀(L)` in `h_sq(L) = P₀(L) Ai(û_L)² + R_sq^in(L) + h_sq^out(L)`. -/
noncomputable def winP0 (K4 ε c L α : ℝ) : ℝ :=
  (c ^ (1 / 3 : ℝ) / π) / warpN0 c * warpNu K4 ε c L α * (2 * π ^ (3 / 2 : ℝ))

/-- Inner Abel-symbol remainder `R_sq^in(L)` in `h_sq(L)`. -/
noncomputable def winRSqIn (K4 ε c L1 α L : ℝ) : ℝ :=
  let V := concreteInnerV K4 ε c L α
  let S := concreteBoxS K4 ε c
  let û := -fctKappa c * fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) (L, α)
  ((c ^ (1 / 3 : ℝ) / π) / warpN0 c * warpNu K4 ε c L α) *
    (fctS û (extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
      winMuMix K4 ε c L1 L α u)) - fctS û (fun _ => (1 : ℂ))).re


lemma win_fctS_split3 {M û p1 p2 p3 B1 B2 B3 : ℝ}
    (hM : 0 < M) (hû : |û| ≤ M)
    (hp1 : p1 ≤ 21) (hp2 : p2 ≤ 21) (hp3 : p3 ≤ 21)
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3)
    {k1 k2 k3 : ℝ → ℂ}
    (hk1 : FctSymCls 8 p1 B1 k1) (hk2 : FctSymCls 8 p2 B2 k2) (hk3 : FctSymCls 8 p3 B3 k3) :
    fctS û (fun u => k1 u + k2 u - k3 u) = fctS û k1 + fctS û k2 - fctS û k3 := by
  have hDi := uniqueDiffOn_Ici (0 : ℝ)
  have hk1' := hk1.mono_p Set.Subset.rfl hB1 hp1
  have hk2' := hk2.mono_p Set.Subset.rfl hB2 hp2
  have hA1 := (FctSymA.fctInnerSymbolsA M 8 p1 hM (by norm_num) (by linarith)).choose_spec.2 û B1 k1 hû hB1 hk1
  have hA2 := (FctSymA.fctInnerSymbolsA M 8 p2 hM (by norm_num) (by linarith)).choose_spec.2 û B2 k2 hû hB2 hk2
  have hA3 := (FctSymA.fctInnerSymbolsA M 8 p3 hM (by norm_num) (by linarith)).choose_spec.2 û B3 k3 hû hB3 hk3
  obtain ⟨L1, hL1⟩ := hA1.1
  obtain ⟨L2, hL2⟩ := hA2.1
  obtain ⟨L3, hL3⟩ := hA3.1
  have hs1 : FctSLimit û k1 (fctS û k1) := hL1.fctS_eq ▸ hL1
  have hs2 : FctSLimit û k2 (fctS û k2) := hL2.fctS_eq ▸ hL2
  have hs3 : FctSLimit û k3 (fctS û k3) := hL3.fctS_eq ▸ hL3
  have hs12 := fctSLimit_add hB1 hB2 hk1' hk2' hs1 hs2
  have hs123 := fctSLimit_sub (add_nonneg hB1 hB2) hB3 (hk1'.add hDi hk2') hk3 hs12 hs3
  exact hs123.fctS_eq

lemma win_fctS_add {M û p1 p2 B1 B2 : ℝ}
    (hM : 0 < M) (hû : |û| ≤ M) (hp1 : p1 ≤ 21) (hp2 : p2 ≤ 21)
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) {k1 k2 : ℝ → ℂ}
    (hk1 : FctSymCls 8 p1 B1 k1) (hk2 : FctSymCls 8 p2 B2 k2) :
    fctS û (fun u => k1 u + k2 u) = fctS û k1 + fctS û k2 := by
  have hk1' := hk1.mono_p Set.Subset.rfl hB1 hp1
  have hk2' := hk2.mono_p Set.Subset.rfl hB2 hp2
  have h1 := (FctSymA.fctInnerSymbolsA M 8 p1 hM (by norm_num) (by linarith)).choose_spec.2 û B1 k1 hû hB1 hk1
  have h2 := (FctSymA.fctInnerSymbolsA M 8 p2 hM (by norm_num) (by linarith)).choose_spec.2 û B2 k2 hû hB2 hk2
  obtain ⟨L1, hL1⟩ := h1.1; obtain ⟨L2, hL2⟩ := h2.1
  have hs1 : FctSLimit û k1 (fctS û k1) := hL1.fctS_eq ▸ hL1
  have hs2 : FctSLimit û k2 (fctS û k2) := hL2.fctS_eq ▸ hL2
  exact (fctSLimit_add hB1 hB2 hk1' hk2' hs1 hs2).fctS_eq

lemma win_fctS_sub {M û p1 p2 B1 B2 : ℝ}
    (hM : 0 < M) (hû : |û| ≤ M) (hp1 : p1 ≤ 21) (hp2 : p2 ≤ 21)
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) {k1 k2 : ℝ → ℂ}
    (hk1 : FctSymCls 8 p1 B1 k1) (hk2 : FctSymCls 8 p2 B2 k2) :
    fctS û (fun u => k1 u - k2 u) = fctS û k1 - fctS û k2 := by
  have hk1' := hk1.mono_p Set.Subset.rfl hB1 hp1
  have hk2' := hk2.mono_p Set.Subset.rfl hB2 hp2
  have h1 := (FctSymA.fctInnerSymbolsA M 8 p1 hM (by norm_num) (by linarith)).choose_spec.2 û B1 k1 hû hB1 hk1
  have h2 := (FctSymA.fctInnerSymbolsA M 8 p2 hM (by norm_num) (by linarith)).choose_spec.2 û B2 k2 hû hB2 hk2
  obtain ⟨L1, hL1⟩ := h1.1; obtain ⟨L2, hL2⟩ := h2.1
  have hs1 : FctSLimit û k1 (fctS û k1) := hL1.fctS_eq ▸ hL1
  have hs2 : FctSLimit û k2 (fctS û k2) := hL2.fctS_eq ▸ hL2
  exact (fctSLimit_sub hB1 hB2 hk1' hk2' hs1 hs2).fctS_eq

/-! ### 2. Window phase-domain geometry and `û_L` slope / bounds -/

abbrev WinWindowGeom {K4 : ℝ} (h : FctWarpSolveStmt K4) (ε c L Sw M_u : ℝ) : Prop :=
  WinWindowGeomK .star h ε c L Sw M_u

lemma win_window_geom_props {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4)
    {Sw : ℝ} (hSw : 1 ≤ Sw) :
    ∃ (M_u c₀ : ℝ), 4 ≤ M_u ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c → fctWarpL1 h ε c ≤ L → L ≤ Sw * c ^ (-(2 / 3 : ℝ)) →
      WinWindowGeom h ε c L Sw M_u :=
  win_window_geom_propsK StripKernelChoice.star hK4 ((FctWarpSolveStmtK_star K4).mpr h) hSw

/-! ### 3. Exact splitting of `warpSqDensity` on `[L₁, Sw c^{-2/3}]` -/

theorem win_warpSqDensity_split {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4)
    {Sw : ℝ} (hSw : 1 ≤ Sw) :
    ∃ (M_u c₀ : ℝ), 4 ≤ M_u ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c → fctWarpL1 h ε c ≤ L → L ≤ Sw * c ^ (-(2 / 3 : ℝ)) →
      WinWindowGeom h ε c L Sw M_u ∧
      warpSqDensity K4 ε c (fctWarpL1 h ε c) (fctWarpAlpha h ε c) (fctXi1 L) =
        winP0 K4 ε c L (fctWarpAlpha h ε c) *
          (airyAi (-fctKappa c * fctAtil (concretePhiTilde K4 ε c)
            (concreteTau0 ε c (concreteBoxS K4 ε c)) (L, fctWarpAlpha h ε c))) ^ 2 +
        winRSqIn K4 ε c (fctWarpL1 h ε c) (fctWarpAlpha h ε c) L +
        warpSqOut K4 ε c (fctWarpL1 h ε c) (fctWarpAlpha h ε c) L :=
  win_warpSqDensity_splitK StripKernelChoice.star hK4 ((FctWarpSolveStmtK_star K4).mpr h) hSw

/-! ### 4. `winP0` bounds and Lipschitz estimate -/

lemma win_P0_bounds {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) {Sw : ℝ} (hSw : 1 ≤ Sw) :
    ∃ (C_P C_Pd c₀ : ℝ), 0 < C_P ∧ 0 ≤ C_Pd ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c → fctWarpL1 h ε c ≤ L → L ≤ Sw * c ^ (-(2 / 3 : ℝ)) →
      let L1 := fctWarpL1 h ε c
      let α := fctWarpAlpha h ε c
      let S := concreteBoxS K4 ε c
      let q := (concreteEll1 ε c L, (1 : ℝ), α)
      (1 / 2 : ℝ) * (1 / 2 * Real.sqrt π * ceCs ^ (5 / 2 : ℝ)) * c ^ (1 / 6 : ℝ) ≤ winP0 K4 ε c L α ∧
      winP0 K4 ε c L α ≤ C_P * c ^ (1 / 6 : ℝ) ∧
      |winP0 K4 ε c L α - winP0 K4 ε c L1 α| ≤ C_Pd * c ^ (1 / 6 : ℝ) * (L - L1) ∧
      |warpNu K4 ε c L α - warpNu K4 ε c L1 α| ≤ C_Pd * (L - L1) ∧
      |warpNu K4 ε c L α - 1| ≤ pbcV * pbC0 * c ^ (-(1 / 2 : ℝ)) ∧
      |warpNu K4 ε c L α| ≤ 2 ∧
      |(|uctCAi| * c ^ (-(5 / 6 : ℝ)) * winP0 K4 ε c L α * (fctKappa c * S.V (q, S.A q))) - ceK / ceCs| ≤
        ((2 * pbcV * pbC0 + pbcV * pbC0 / warpTauStar) * (ceK / ceCs)) * c ^ (-(1 / 2 : ℝ)) :=
  win_P0_boundsK StripKernelChoice.star hK4 ((FctWarpSolveStmtK_star K4).mpr h) hSw

/-- info: 'FormalResearch.SignUncertainty.win_warpSqDensity_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_warpSqDensity_split

/-- info: 'FormalResearch.SignUncertainty.win_P0_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_P0_bounds

end FormalResearch.SignUncertainty
