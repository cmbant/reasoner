/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctTotSplit
public import FormalResearch.SignUncertainty.FctBumpDecomp
public import FormalResearch.SignUncertainty.FctWarpAdmiss
public import FormalResearch.SignUncertainty.FctSplittingLogLog

/-!
# Linear splitting of the physical density (`fct:physical-positive`)

`phys_tot_split`: for the concrete total multiplier `ctWtot` built from `fctPhiHat`, `fctDcomp`, the physical bump
and fixed `Kfl ≥ 1`, `K₁ ≥ 0`, the density at any `ξ > 0` is, for `c ≥ c₀(K₄, K₁)` (independent of `K₀`, `K_d`),
`h_warp - K_d c^{-13/12} h_{g₁} + K₀ c^{-4/3} h_fl + h_bump`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- Linear split of `normDensity (ctWtot ...)` into warp, `g₁`, floor and physical-bump densities. -/
theorem phys_tot_split {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmt K4) {Kfl : ℝ} (hKfl : 1 ≤ Kfl) {K1 : ℝ} (hK1 : 0 ≤ K1) :
    ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {ε c ξ K0 Kd : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → 0 < ξ →
      normDensity (ctWtot (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h))
          (fun ε c K1 => physBump χ (1 / fctNc h ε c) c (physDelta c) (physShift ε c) K1 K4
            (physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c)
            (physF (physShift ε c) (physL1 (fctWarpT1 h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L))
          ε c Kfl K0 K1 Kd) c ξ =
        normDensity (ctWwarp (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h)) ε c) c ξ -
          Kd * c ^ (-(13 / 12 : ℝ)) * normDensity (ctWg1 ε c) c ξ +
          K0 * c ^ (-(4 / 3 : ℝ)) * normDensity (ctWfl Kfl ε c) c ξ +
          normDensity (ctWbump (physBump χ (1 / fctNc h ε c) c (physDelta c) (physShift ε c) K1 K4
            (physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c)
            (physF (physShift ε c) (physL1 (fctWarpT1 h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L)) ε c) c ξ := by
  obtain ⟨c_d, a₀, _, _, _, _, _, M_B0, M_BK, _, _, _, _, K_B, _, ha₀, _, _, _, _, _,
    hMB0, hMBK, _, hdec⟩ :=
    physBump_decomp hχ hK4 (fctWarpZero_of_solve h) (fctSplittingNorm_of_descent (fctDescent_uncond hK4 h))
  obtain ⟨c_T, hcT⟩ := seedT_scale_ne
  obtain ⟨C1w, cw, hwarp⟩ := fctWarpZero_of_solve h
  let hα_bd : ∃ Kα c₀ : ℝ, ∀ ε c : ℝ, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      |fctWarpAlpha h ε c| ≤ Kα * c ^ (-(2 / 3 : ℝ)) :=
    ⟨C1w, cw, fun ε c hε hc => (hwarp ε c hε hc).2⟩
  let hS : FctSplittingStmt (fctPhiHat h) := fctSplitting_uncond hK4 h
  let hfar := fctWarp_far_of_rest hK4 (fctDescent_uncond hK4 h)
  obtain ⟨c_wa, hcwa⟩ := fctWarp_admissible hK4 hα_bd hS hfar
  refine ⟨max 15000 (max c_d (max c_T c_wa)), le_max_left _ _, fun {ε c ξ K0 Kd} hε hc hξ => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc15, hcd, hcT', hcwa'⟩ := hc
  have hc0 : 0 < c := by linarith only [hc15]
  have hc1 : 1 ≤ c := by linarith only [hc15]
  have hwa_c := (hcwa ε c hε hcwa').1
  have hg1_adm : StripAdmissFullData (1 / 2) (ctWg1 ε c) :=
    ctWg1_stripAdmissFull hε hc0 (fun δ hδ0 hδ1 => hcT c hcT' δ hδ0 hδ1)
  have hfl_adm : StripAdmissFullData (1 / 2) (ctWfl Kfl ε c) :=
    ctWfl_stripAdmissFull (by linarith only [hKfl]) ε (by linarith only [hc15])
  obtain ⟨⟨_, _, _, hδ0, _, hδ1', _, _, _, _, _⟩, _, _, _, _, _, _, _, hprof⟩ := hdec K1 ε c hK1 hε hcd
  have hM_nn : 0 ≤ M_B0 + M_BK * K1 * c⁻¹ := by positivity
  have hb_adm : StripAdmissFullData (1 / 2) (ctWbump (physBump χ (1 / fctNc h ε c) c (physDelta c)
      (physShift ε c) K1 K4
      (physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c)
      (physF (physShift ε c) (physL1 (fctWarpT1 h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L)) ε c) :=
    ctWbump_stripAdmissFull ε hc0 hδ0 hδ1' le_rfl hM_nn hprof
  exact normDensity_ctWtot (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h))
    (fun ε c K1 => physBump χ (1 / fctNc h ε c) c (physDelta c) (physShift ε c) K1 K4
      (physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c)
      (physF (physShift ε c) (physL1 (fctWarpT1 h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L))
    (K0 := K0) (Kd := Kd) hc1 hξ hwa_c hg1_adm hfl_adm hb_adm

/-- info: 'FormalResearch.SignUncertainty.phys_tot_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phys_tot_split

/-- Admissibility of the total multiplier `ctWtot` (for `ctWtot_admissible`'s hypotheses proved here), for
`c ≥ c₀(K₄, K₁)` independent of `K₀`, `K_d`. -/
theorem phys_tot_adm {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmt K4) {Kfl : ℝ} (hKfl : 1 ≤ Kfl) {K1 : ℝ} (hK1 : 0 ≤ K1) :
    ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {ε c K0 Kd : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      StripAdmissData (1 / 2) (ctWtot (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h))
          (fun ε c K1 => physBump χ (1 / fctNc h ε c) c (physDelta c) (physShift ε c) K1 K4
            (physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c)
            (physF (physShift ε c) (physL1 (fctWarpT1 h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L))
          ε c Kfl K0 K1 Kd) := by
  obtain ⟨c_d, a₀, _, _, _, _, _, M_B0, M_BK, _, _, _, _, K_B, _, ha₀, _, _, _, _, _,
    hMB0, hMBK, _, hdec⟩ :=
    physBump_decomp hχ hK4 (fctWarpZero_of_solve h) (fctSplittingNorm_of_descent (fctDescent_uncond hK4 h))
  obtain ⟨c_T, hcT⟩ := seedT_scale_ne
  obtain ⟨C1w, cw, hwarp⟩ := fctWarpZero_of_solve h
  let hα_bd : ∃ Kα c₀ : ℝ, ∀ ε c : ℝ, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      |fctWarpAlpha h ε c| ≤ Kα * c ^ (-(2 / 3 : ℝ)) :=
    ⟨C1w, cw, fun ε c hε hc => (hwarp ε c hε hc).2⟩
  let hS : FctSplittingStmt (fctPhiHat h) := fctSplitting_uncond hK4 h
  let hfar := fctWarp_far_of_rest hK4 (fctDescent_uncond hK4 h)
  obtain ⟨c_wa, hcwa⟩ := fctWarp_admissible hK4 hα_bd hS hfar
  refine ⟨max 15000 (max c_d (max c_T c_wa)), le_max_left _ _, fun {ε c K0 Kd} hε hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc15, hcd, hcT', hcwa'⟩ := hc
  have hc0 : 0 < c := by linarith only [hc15]
  obtain ⟨⟨_, _, _, hδ0, _, hδ1', _, _, _, _, _⟩, _, _, _, _, _, _, _, hprof⟩ := hdec K1 ε c hK1 hε hcd
  have hM_nn : 0 ≤ M_B0 + M_BK * K1 * c⁻¹ := by positivity
  exact (ctWtot_admissible (fctPhiHat h) (fctDcomp K4 (fctWarpAlpha h))
    (fun ε c K1 => physBump χ (1 / fctNc h ε c) c (physDelta c) (physShift ε c) K1 K4
      (physOscDatum StripKernelChoice.star K4 (fctWarpT1 h) (fctWarpAlpha h) ε c)
      (physF (physShift ε c) (physL1 (fctWarpT1 h) ε c)) (fun L => tau0 L ^ 4 * uctIfl L))
    (Kfl := Kfl) (K0 := K0) (K1 := K1) (Kd := Kd) hε hc0 (hcT c hcT') (hcwa ε c hε hcwa').1
    (hcwa ε c hε hcwa').2 (ctWfl_stripAdmissFull (by linarith only [hKfl]) ε (by linarith only [hc15]))
    hδ0 hδ1' le_rfl hM_nn hprof).1.toStripAdmissData

/-- info: 'FormalResearch.SignUncertainty.phys_tot_adm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phys_tot_adm

end FormalResearch.SignUncertainty
