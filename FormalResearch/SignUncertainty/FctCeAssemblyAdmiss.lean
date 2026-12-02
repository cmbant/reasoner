module

public import FormalResearch.SignUncertainty.FctCeNeghFar
public import FormalResearch.SignUncertainty.FctCeAssemblyLift

/-!
# Admissibility of the total Cohn--Elkies `-h_c` multiplier (component (E))

`ceWnegh_stripAdmiss`: the total multiplier `W̃_{-h_c}` of `(fct:Wce-negh)` (`ceWnegh`, with `g₁ = ctWg1K .ce (-1)`,
`B_{-h} = cePhysBump`, `B_ĥ = ceHhatBump`) satisfies `StripAdmissFullData (1/2)` (`uct:admiss`) for every
`K₀, K₂, K₃`, `K_fl > 0`, `K₁ ≥ 0`, large `c` and every `d`; and so does its reflection `W̃_{-h_c}(1 - ·)`.  This is the
"admissibility of the total pair" of `fct:ce-band`, assembled from the six summand facts
(`ctWwarpK_ce_admissible`, `ctWg1K_ce_admissible`, `ctWflMain_stripAdmissFull`, `ctWflRefl_stripAdmissFull`,
`bump_stripAdmissFull`, `ceHhatBump_stripAdmissFull`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
  FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **Admissibility of `W̃_{-h_c}`** (`fct:ce-band`, "Admissibility for real `c`"; proved). -/
theorem ceWnegh_stripAdmiss {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) {Kfl : ℝ} (hKfl : 0 < Kfl) {K1 : ℝ} (hK1 : 0 ≤ K1) (K0 K2 K3 : ℝ) :
    ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c → ∀ d : ℝ,
      StripAdmissFullData (1 / 2)
        (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) ∧
      StripAdmissFullData (1 / 2)
        (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d (1 - ζ)) := by
  have hwz := fctWarpZeroK_of_solve .ce h
  have hD := fctDescent_uncondK .ce hK4 h
  have hnf := fctNinvK_half_two .ce hD
  obtain ⟨c_d, a₀, _, _, _, _, _, M_B0, M_BK, _, _, _, _, K_B, _, ha₀, _, _, _, _, _,
    hMB0, hMBK, _, hdec⟩ := physBump_decompK .ce hχ hK4 (fctNinvK .ce h) hwz hnf
  obtain ⟨c_hat, _, hhat_adm⟩ := ceHhatBump_stripAdmissFull hχ hK4 h K1 K3
  obtain ⟨cS, hS⟩ := fctSplitting_uncondK .ce hK4 h
  obtain ⟨cF, hF⟩ := fctWarp_far_of_restK .ce hK4 hD
  obtain ⟨Cz, cz, hCz⟩ := hwz
  obtain ⟨cD, hDc⟩ := fctDcomp_compDataK .ce hK4 (alpha := fctWarpAlphaK .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  obtain ⟨MD, cQ, hDq⟩ := fctDcomp_quadK .ce hK4 (alpha := fctWarpAlphaK .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  refine ⟨max 15000 (max c_hat (max c_d (max cS (max cF (max cD cQ))))), le_max_left _ _, fun {c} hc d => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc15, hchat, hcd, hcS, hcF, hcD, hcQ⟩ := hc
  have hc0 : 0 < c := by linarith only [hc15]
  have hc1 : 1 ≤ c := by linarith only [hc15]
  have hc8 : 8 ≤ c := by linarith only [hc15]
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  have hw_adm := ctWwarpK_ce_admissible hc1 (hS (-1) c hε hcS) (hDc (-1) c hε hcD)
    ⟨MD, fun ζ hζ => (hDq (-1) c hε hcQ ζ hζ).2⟩ (hF (-1) c hε hcF)
  have hg_adm := ctWg1K_ce_admissible (-1) hc0
  have hflM_adm := ctWflMain_stripAdmissFull hKfl hc8
  have hflR_adm := ctWflRefl_stripAdmissFull hKfl hc8
  have hdec_c := hdec K1 (-1) c hK1 hε hcd
  obtain ⟨_, _, _, hδ0, hδ1, hδ32, _, _, _, _, _⟩ := hdec_c.1
  have hprof_m := hdec_c.2.2.2.2.2.2.2.2
  have hM_m : 0 ≤ M_B0 + M_BK * K1 * c⁻¹ := by
    have := hMB0; have := hMBK; positivity
  have hbM_adm : StripAdmissFullData (1 / 2) (bumpDW c (cePhysBump χ h c K1)) :=
    bump_stripAdmissFull (b := 3 / 2) (by norm_num) le_rfl K_B hδ0 hδ1 hδ32 hM_m hc0 hprof_m
  have hbR_adm := (hhat_adm hchat).2
  have hcongr : ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d =
      fun ζ =>
        ((((ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c ζ +
            ((-d : ℝ) : ℂ) * ctWg1K .ce (-1) c ζ) +
          ((K0 * c ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * ctWflMain Kfl c ζ) +
          ((-(K2 * c ^ (-(4 / 3 : ℝ))) : ℝ) : ℂ) * ctWflRefl Kfl c ζ) +
          bumpDW c (cePhysBump χ h c K1) ζ) +
          ((-1 : ℝ) : ℂ) * bumpDW c (ceHhatBump χ h K1 K3 c) (1 - ζ) := by
    funext ζ; unfold ceWnegh; push_cast; ring
  have htot : StripAdmissFullData (1 / 2)
      (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d) := by
    rw [hcongr]
    exact ((((hw_adm.add ((hg_adm).smul_real (-d))).add
      (hflM_adm.smul_real (K0 * c ^ (-(4 / 3 : ℝ))))).add
      (hflR_adm.smul_real (-(K2 * c ^ (-(4 / 3 : ℝ)))))).add hbM_adm).add (hbR_adm.smul_real (-1))
  refine ⟨htot, ?_⟩
  obtain ⟨_, _, _, _, hWr, _⟩ := (uct_admiss_full (c := c) (by linarith only [hc15]) (by norm_num) (by norm_num) htot).2.2
  exact hWr

/-- info: 'FormalResearch.SignUncertainty.ceWnegh_stripAdmiss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceWnegh_stripAdmiss

end FormalResearch.SignUncertainty
