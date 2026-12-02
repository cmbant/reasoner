/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCeHhatLowerPos
public import FormalResearch.SignUncertainty.FctCePreEdgeSaddle
public import FormalResearch.SignUncertainty.FctCePreEdgeOrigin
public import FormalResearch.SignUncertainty.FctCeAssemblySplit

/-!
# Pre-edge positivity of `ĥ_c` (`fct:ce-preedge`) and unconditional `CeHhatPos`

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, Proposition FCT.9 (`fct:ce-preedge`)
and the `ĥ_c ≥ 0` half of Theorem FCT.10 (`fct:ce-assembly`).

Main results:
* `fct_ce_preedge_pos`: **Proposition FCT.9 (`fct:ce-preedge`)**: there exists a strictly absolute
  constant `U ≥ 1` such that for every cutoff `χ`, `K₄ ≥ 1`, warp solution
  `h : FctWarpSolveStmtK .ce K4`, and parameters `Kfl > 0`, `K0, K1, K2, K3, Kd ≥ 0`, there exists
  `c₀ ≥ 64` such that for all `c ≥ c₀`, `d ∈ [0, Kd c^{-13/12}]`, and
  `Δ ∈ [0, (c / π²) exp(-π² U c^{-2/3})]`,
  `0 < admissF c (ceWhat ...) Δ` and `admissF c (fun ζ => ceWnegh ... (1 - ζ)) Δ ≤ 0`.
* `ceHhatPos_proved`: unconditional proof of `CeHhatPos χ` (`FormalResearch.SignUncertainty.CeHhatPos`)
  for every `IsCutoff χ`, combining `fct_ce_preedge_pos` with `fct_ce_hhat_postedge_pos`.

Class: proved, unconditional.
-/

@[expose] public section

open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- **Proposition FCT.9 (`fct:ce-preedge`, pre-edge positivity of `ĥ_c`):**
there exists a strictly absolute constant `U ≥ 1` such that for every `IsCutoff χ`, `K₄ ≥ 1`,
`h : FctWarpSolveStmtK .ce K4`, `Kfl > 0`, and `K0, K1, K2, K3, Kd ≥ 0`, there exists `c₀ ≥ 64`
such that for all `c ≥ c₀`, `d ∈ [0, Kd c^{-13/12}]`, and
`0 ≤ Δ ≤ (c / π²) exp(-π² U c^{-2/3})`,
`0 < admissF c (ceWhat ...) Δ` and `admissF c (fun ζ => ceWnegh ... (1 - ζ)) Δ ≤ 0`. -/
theorem fct_ce_preedge_pos :
    ∃ U : ℝ, 1 ≤ U ∧
      ∀ {χ : ℝ → ℝ}, IsCutoff χ → ∀ {K4 : ℝ}, 1 ≤ K4 → ∀ h : FctWarpSolveStmtK .ce K4,
      ∀ {Kfl K0 K1 K2 K3 Kd : ℝ}, 0 < Kfl → 0 ≤ K0 → 0 ≤ K1 → 0 ≤ K2 → 0 ≤ K3 → 0 ≤ Kd →
      ∃ c₀ : ℝ, 64 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
        0 ≤ Δ → Δ ≤ (c / π ^ 2) * Real.exp (-(π ^ 2 * U * c ^ (-(2 / 3 : ℝ)))) →
        0 < admissF c (ceWhat h (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) Δ ∧
        admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0 := by
  obtain ⟨U, Δ₁, hU, hΔ₁, hSaddle⟩ := fct_ce_preedge_saddle_pos
  refine ⟨U, hU, fun {χ} hχ {K4} hK4 h {Kfl K0 K1 K2 K3 Kd} hKfl hK0 hK1 hK2 hK3 hKd => ?_⟩
  obtain ⟨c₁, hc₁, hS⟩ := hSaddle hχ hK4 h hKfl hK0 hK1 hK2 hK3 hKd
  obtain ⟨c₂, hc₂, hO⟩ := fct_ce_preedge_origin_pos hΔ₁ hχ hK4 h hKfl hK0 hK1 hK2 hK3 hKd
  refine ⟨max c₁ c₂, hc₁.trans (le_max_left _ _), fun {c Δ d} hc hd0 hd_hi hΔ0 hΔ_hi => ?_⟩
  rcases le_or_gt Δ Δ₁ with hΔ_le | hΔ_gt
  · exact hO ((le_max_right _ _).trans hc) hd0 hd_hi hΔ0 hΔ_le
  · exact hS ((le_max_left _ _).trans hc) hd0 hd_hi hΔ_gt.le hΔ_hi

/-- info: 'FormalResearch.SignUncertainty.fct_ce_preedge_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_preedge_pos

/-- **Unconditional proof of `CeHhatPos χ` (`ĥ_c ≥ 0` on `[0, ∞)`):**
combines pre-edge positivity (`fct_ce_preedge_pos`, Proposition FCT.9) on
`Δ ∈ [0, (c / π²) exp(-π² U c^{-2/3})]` with post-edge positivity (`fct_ce_hhat_postedge_pos`,
Proposition FCT.8 across the Airy window, middle band, transition band, and macroscopic tail)
on `Δ ≥ (c / π²) exp(-π² U c^{-2/3})`. -/
theorem ceHhatPos_proved {χ : ℝ → ℝ} (hχ : IsCutoff χ) : CeHhatPos χ := by
  obtain ⟨U, hU, hPre⟩ := fct_ce_preedge_pos
  refine ⟨1, le_rfl, fun {K4} hK4 h => ?_⟩
  obtain ⟨Kst, K1_min, K2_min, K3_min, hKst, hK1m, hK2m, hK3m, hPost⟩ :=
    fct_ce_hhat_postedge_pos hχ hK4 h hU
  refine ⟨Kst, by linarith only [hKst], fun {Kfl} hKfl => ?_⟩
  refine ⟨0, K1_min, fun {K0 K1} hK0 hK1 => ?_⟩
  refine ⟨K2_min, K3_min, hK2m.le, fun {K3} hK3 Kd hKd => ?_⟩
  have hKfl_pos : 0 < Kfl := lt_of_lt_of_le (by linarith only [hKst]) hKfl
  obtain ⟨c₁, _, hPre_c⟩ :=
    hPre hχ hK4 h hKfl_pos hK0 (hK1m.le.trans hK1) hK2m.le (hK3m.le.trans hK3) hKd.le
  obtain ⟨c₂, _, hPost_c⟩ := hPost hKfl hK0 hK1 le_rfl hK3 hKd.le
  refine ⟨max c₁ c₂, fun {c} hc d hd0 hd_hi Δ hΔ0 => ?_⟩
  rcases le_or_gt Δ ((c / π ^ 2) * Real.exp (-(π ^ 2 * U * c ^ (-(2 / 3 : ℝ))))) with hΔ_le | hΔ_gt
  · exact (hPre_c ((le_max_left _ _).trans hc) hd0 hd_hi hΔ0 hΔ_le).2
  · exact (hPost_c ((le_max_right _ _).trans hc) hd0 hd_hi hΔ_gt.le).2.2

/-- info: 'FormalResearch.SignUncertainty.ceHhatPos_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.ceHhatPos_proved

end FormalResearch.SignUncertainty
