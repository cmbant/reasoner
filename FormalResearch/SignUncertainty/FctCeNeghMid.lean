module

public import FormalResearch.SignUncertainty.FctBhatProfile
public import FormalResearch.SignUncertainty.FctCeMidG1
public import FormalResearch.SignUncertainty.FctWg1CEAdmiss
public import FormalResearch.SignUncertainty.FctWarpAdmissCEEdge
public import FormalResearch.SignUncertainty.FctHhatDQuad
public import FormalResearch.SignUncertainty.FctSplittingLogLog
public import FormalResearch.SignUncertainty.FctSplittingRest

/-!
# The Cohn--Elkies `-h_c` middle band, hypothesis-free

`fct_ce_negh_mid_pos_final`: the middle-band strict positivity of `W̃_{-h_c}` (`ceWnegh`,
`(fct:Wce-negh)`) for the concrete objects `ctWg1K .ce (-1)`, `cePhysBump`, `ceHhatBump`, with the
admissibility of the warped seed and of `g₁` proved (`ctWwarpK_ce_admissible`, `ctWg1K_ce_admissible`)
and the `g₁` middle-band input `fctG1MidHyp_ce`.  Paper: `fct:ce-band`, middle band.
-/

@[expose] public section

open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
  FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctSym.SymW

namespace FormalResearch.SignUncertainty

/-- **`-h_c` middle-band strict positivity for the concrete objects** (`fct:ce-band`, middle band; proved): for
`K₄ ≥ K₄^{(0)}` and `K_fl ≥ K_*` there are `S_w ≥ 900`, `K₀^{mid} ≥ 1` such that for `K₀ ≥ K₀^{mid}`, `K₁, K₂ ≥ 0`,
`K_d > 0` and large `c`, on `S_w c^{-2/3} ≤ log(π² Δ / c) ≤ 3 δ_L` and for every `d ∈ [0, K_d c^{-13/12}]`,
`W̃_{-h_c}` built from the warped seed, `g₁ = ctWg1K .ce (-1)`, the physical bump `cePhysBump` and the reflected bump
`ceHhatBump` has strictly positive density and `admissF`. -/
theorem fct_ce_negh_mid_pos_final {χ : ℝ → ℝ} (hχ : IsCutoff χ) :
    ∃ K4z Kst : ℝ, 1 ≤ K4z ∧ 1 ≤ Kst ∧
      ∀ {K4 : ℝ}, K4z ≤ K4 → ∀ (h : FctWarpSolveStmtK .ce K4) {Kfl : ℝ}, Kst ≤ Kfl →
      ∃ Sw K0_mid : ℝ, 900 ≤ Sw ∧ 1 ≤ K0_mid ∧
        ∀ {K0 K1 K2 K3 Kd : ℝ}, K0_mid ≤ K0 → 0 ≤ K1 → 0 ≤ K2 → 0 < Kd →
        ∃ c₀ : ℝ, 15000 ≤ c₀ ∧
          ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 < Δ →
            0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
            Sw * c ^ (-(2 / 3 : ℝ)) ≤ Real.log (π ^ 2 * Δ / c) →
            Real.log (π ^ 2 * Δ / c) ≤ 3 * physDelta c →
            0 < normDensity (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c)
              c Kfl K0 K2 d) c (Δ / c) ∧
            0 < admissF c (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c)
              c Kfl K0 K2 d) Δ := by
  obtain ⟨K4z, Kst, hK4z1, hKst1, hmain⟩ := fct_ce_negh_mid_pos_concrete_bhat hχ
  refine ⟨K4z, Kst, hK4z1, hKst1, fun {K4} hK4z h {Kfl} hKfl => ?_⟩
  have hK41 : 1 ≤ K4 := hK4z1.trans hK4z
  obtain ⟨Sw, K0_mid, hSw, hK0, hinner⟩ := hmain hK4z h hKfl
  have hD := fctDescent_uncondK .ce hK41 h
  obtain ⟨cS, hS⟩ := fctSplitting_uncondK .ce hK41 h
  obtain ⟨cF, hF⟩ := fctWarp_far_of_restK .ce hK41 hD
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve .ce h
  obtain ⟨cD, hDc⟩ := fctDcomp_compDataK .ce hK41 (alpha := fctWarpAlphaK .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  obtain ⟨MD, cQ, hDq⟩ := fctDcomp_quadK .ce hK41 (alpha := fctWarpAlphaK .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  refine ⟨Sw, K0_mid, hSw, hK0, fun {K0 K1 K2 K3 Kd} hK0' hK1 hK2 hKd => ?_⟩
  obtain ⟨c₁, hc₁, hpos⟩ := hinner hK0' hK1 hK2 hKd fctG1MidHyp_ce
  refine ⟨max c₁ (max (max cS cF) (max cD cQ)), hc₁.trans (le_max_left _ _), fun {c Δ d} hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc1, ⟨hcS, hcF⟩, hcD, hcQ⟩ := hc
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  have hc1' : 1 ≤ c := by linarith only [hc₁, hc1]
  have hadm := ctWwarpK_ce_admissible hc1' (hS (-1) c hε hcS) (hDc (-1) c hε hcD)
    ⟨MD, fun ζ hζ => (hDq (-1) c hε hcQ ζ hζ).2⟩ (hF (-1) c hε hcF)
  exact fun hΔ hd0 hd1 hlo hhi => hpos hc1 hΔ hd0 hd1 hadm (ctWg1K_ce_admissible (-1) (by linarith only [hc1'])) hlo hhi

/-- info: 'FormalResearch.SignUncertainty.fct_ce_negh_mid_pos_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fct_ce_negh_mid_pos_final

end FormalResearch.SignUncertainty
