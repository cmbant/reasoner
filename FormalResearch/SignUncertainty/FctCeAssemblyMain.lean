module

public import FormalResearch.SignUncertainty.CtUpper
public import FormalResearch.SignUncertainty.FctCeAssemblyAdmiss
public import FormalResearch.SignUncertainty.FctCeAssemblyBands
public import FormalResearch.SignUncertainty.FctCeAssemblyOrigin

/-!
# Assembly of `fct:main-ce` from its band, origin and `ĥ_c` inputs (component (E))

`ctUpperCEInputs_of_bands` proves `CtUpperCEInputs` (the single field `main_ce`, `fct:main-ce`) from two named
hypotheses:
* `CeNeghMacBand χ` (`FctCeAssemblyBands`): the macroscopic band of `-h_c` (proved as `fct_ce_negh_mac_pos`);
* `CeHhatOriginInputs χ` (below): the matched origin `h_c(0) = ĥ_c(0) > 0` for some `d = d(c) ∈ [0, K_d c^{-13/12}]`
  (`fct:ce-band`, "Origin matching") together with `ĥ_c ≥ 0` on `[0, ∞)` (`fct:ce-band` `ĥ_c` bands and
  `fct:ce-preedge`), for the concrete `W̃_{-h_c}` (proved by `ceOriginPart` and `ceHhatPos_proved`).

The glue proved here: the lift `ceFeasible_of_strip` (`uct:admiss`), the admissibility of the total pair
`ceWnegh_stripAdmiss`, the band cover `ceNegh_pos_of_mac` and the threshold `T = T₁ + (2K_d/β₁) c^{-3/4} ≤
Δ₅^-(c) + C c^{-3/4}` (`fct:warp-asymp` (1)).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
  FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **Origin matching and `ĥ_c ≥ 0` for the concrete pair** (`fct:ce-band` origin matching, `ĥ_c` bands, and
`fct:ce-preedge`; proved by `ceOriginPart` and `ceHhatPos_proved`).  Constants in the paper's order: after `K₄, K_fl, K₀, K₁` (from the `-h_c` side), choose
`K₂, K₃ ≥ 0` and `K_d > 0` so that for large `c` there is `d ∈ [0, K_d c^{-13/12}]` (the root `d(c)`,
`ceOrigin_unique_solve`) with `h_c(0) = ĥ_c(0) > 0` (`(W̃ 1).re = (W̃ 0).re`, `(W̃ 0).re < 0`) and
`ĥ_c = -admissF c W̃(1 - ·) ≥ 0` on `[0, ∞)`, for `W̃ = ceWnegh ..` with `g₁ = ctWg1K .ce (-1)`, `B_{-h} = cePhysBump`,
`B_ĥ = ceHhatBump`. -/
def CeHhatOriginInputs (χ : ℝ → ℝ) : Prop :=
  ∃ K4h : ℝ, 1 ≤ K4h ∧ ∀ {K4 : ℝ}, K4h ≤ K4 → ∀ h : FctWarpSolveStmtK .ce K4,
    ∃ Kflh : ℝ, 0 < Kflh ∧ ∀ {Kfl : ℝ}, Kflh ≤ Kfl → ∃ K0h K1h : ℝ, ∀ {K0 K1 : ℝ}, K0h ≤ K0 → K1h ≤ K1 →
      ∃ K2 K3 Kd : ℝ, 0 ≤ K2 ∧ 0 ≤ K3 ∧ 0 < Kd ∧ ∃ c₀ : ℝ, ∀ {c : ℝ}, c₀ ≤ c →
        ∃ d : ℝ, 0 ≤ d ∧ d ≤ Kd * c ^ (-(13 / 12 : ℝ)) ∧
          (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d 1).re =
            (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d 0).re ∧
          (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d 0).re < 0 ∧
          ∀ Δ : ℝ, 0 ≤ Δ →
            admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c)
              c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0

/-- **`fct:main-ce` from the macroscopic `-h_c` band and the origin/`ĥ_c` inputs** (proved, conditional on
`CeNeghMacBand χ` and `CeHhatOriginInputs χ`). -/
theorem ctUpperCEInputs_of_bands {χ : ℝ → ℝ} (hχ : IsCutoff χ) (hmac : CeNeghMacBand χ)
    (hhat : CeHhatOriginInputs χ) : CtUpperCEInputs := by
  refine ⟨?_⟩
  obtain ⟨K4s, hK4s, hcov⟩ := ceNegh_pos_of_mac hχ hmac
  obtain ⟨K4h, hK4h, hH⟩ := hhat
  set K4 : ℝ := max K4s K4h with hK4def
  have hK4s' : K4s ≤ K4 := le_max_left _ _
  have hK4h' : K4h ≤ K4 := le_max_right _ _
  have hK41 : 1 ≤ K4 := hK4s.trans hK4s'
  have h : FctWarpSolveStmtK .ce K4 := fctWarpSolveStmtK_ce hK41
  obtain ⟨Kfls, hKfls, hcov1⟩ := hcov hK4s' h
  obtain ⟨Kflh, hKflh, hH1⟩ := hH hK4h' h
  set Kfl : ℝ := max Kfls Kflh
  have hKfl_pos : 0 < Kfl := lt_of_lt_of_le hKfls (le_max_left _ _)
  obtain ⟨K0s, K1s, hK0s, hK1s, hcov2⟩ := hcov1 (le_max_left _ _)
  obtain ⟨K0h, K1h, hH2⟩ := hH1 (Kfl := Kfl) (le_max_right _ _)
  set K0 : ℝ := max K0s K0h
  set K1 : ℝ := max K1s K1h
  have hK1pos : 0 < K1 := lt_of_lt_of_le hK1s (le_max_left _ _)
  obtain ⟨K2, K3, Kd, hK2, hK3, hKd, c₁, hH3⟩ := hH2 (K0 := K0) (K1 := K1) (le_max_right _ _) (le_max_right _ _)
  obtain ⟨c₂, hc₂15, hpos⟩ := hcov2 (K0 := K0) (K1 := K1) (le_max_left _ _) (le_max_left _ _) hK2 hK3 hKd
  obtain ⟨c_adm, hcadm15, hadm⟩ := ceWnegh_stripAdmiss hχ hK41 h hKfl_pos hK1pos.le K0 K2 K3
  obtain ⟨CT, cT, hCz⟩ := fctWarpZeroK_of_solve .ce h
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  set Cp : ℝ := |CT| + 2 * Kd / hankelBeta1 with hCp
  refine ⟨Cp, max (max c₁ c₂) (max c_adm (max cT 1)), fun c hc => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hc1, hc2⟩, hcadm, hcT, hc1'⟩ := hc
  have hc0 : 0 < c := by linarith only [hc2, hc₂15]
  obtain ⟨d, hd0, hd1, horig, hvac, hhatpos⟩ := hH3 hc1
  set W := ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d with hW
  have hWadm := (hadm hcadm d).1
  have hT1 : |fctWarpT1K .ce h (-1) c - ctDelta5 (-1) c| ≤ CT * c⁻¹ := (hCz (-1) c hε hcT).1
  have hβ := hankelBeta1_pos
  have hgap : 0 ≤ 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) := by positivity
  have hT1pos : 0 < fctWarpT1K .ce h (-1) c := by unfold fctWarpT1K; positivity
  set T : ℝ := fctWarpT1K .ce h (-1) c + 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) with hTdef
  have hT0 : 0 ≤ T := by linarith only [hT1pos, hgap]
  have hfeas := ceFeasible_of_strip (T := T) (by linarith only [hc2, hc₂15]) hWadm hT0 horig hvac
    (fun Δ hΔ => (hpos (d := d) (Δ := Δ) hc2 hd0 hd1 hΔ).le) hhatpos
  refine ⟨⟨T, _, _, hfeas⟩, ?_⟩
  have hbdd : BddBelow {T : ℝ | ∃ h g, IsHankelCEFeasible c T h g} :=
    ⟨0, fun T' ⟨_, _, hf⟩ => hf.T_nonneg⟩
  refine (csInf_le hbdd ⟨_, _, hfeas⟩).trans ?_
  have hc1r : 1 ≤ c := by linarith only [hc1', hc₂15, hc2]
  have hinv : c⁻¹ ≤ c ^ (-(3 / 4 : ℝ)) := by
    have : c ^ (-(1 : ℝ)) ≤ c ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hc1r (by norm_num)
    simpa [Real.rpow_neg_one] using this
  have hT1' : fctWarpT1K .ce h (-1) c ≤ ctDelta5 (-1) c + |CT| * c ^ (-(3 / 4 : ℝ)) := by
    have h1 := (abs_le.mp hT1).2
    have h2 : CT * c⁻¹ ≤ |CT| * c ^ (-(3 / 4 : ℝ)) :=
      (mul_le_mul (le_abs_self CT) hinv (by positivity) (abs_nonneg CT))
    linarith only [h1, h2]
  have : Cp * c ^ (-(3 / 4 : ℝ)) = |CT| * c ^ (-(3 / 4 : ℝ)) + 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) := by
    rw [hCp]; ring
  linarith only [hT1', this]

/-- info: 'FormalResearch.SignUncertainty.ctUpperCEInputs_of_bands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctUpperCEInputs_of_bands

end FormalResearch.SignUncertainty
