module

public import FormalResearch.SignUncertainty.FctCeNeghFar
public import FormalResearch.SignUncertainty.FctCeNeghWin
public import FormalResearch.SignUncertainty.FctCeNeghMid

/-!
# Band cover for the Cohn--Elkies `-h_c` (component (E) of `fct:main-ce`)

`fct:ce-band`: `-h_c(Δ) > 0` for all `Δ ≥ T = T₁ + (2K_d/β₁) c^{-3/4}`.  The four bands of `fct:physical-positive` for
`H_CE` are the Airy window `L ≤ S_w c^{-2/3}` (`fct_ce_negh_win_pos`, needs `Δ ≥ T`), the middle band
`S_w c^{-2/3} ≤ L ≤ 3δ_L` (`fct_ce_negh_mid_pos_final`), the macroscopic band `3δ_L ≤ L ≤ ¼ log c`
(`CeNeghMacBand`, a hypothesis here; proved as `fct_ce_negh_mac_pos`, `FctCeNeghMac`), and the far band `L ≥ ¼ log c` (`fct_ce_negh_far_pos`);
`L = log(π² Δ / c)`.  The paper's transition zone `¾δ_L ≤ L ≤ 3δ_L` belongs to the `ĥ_c` side only; for `-h_c` the
middle band runs to `3δ_L` (`constant_terms_five.tex`, proof of `fct:ce-band`).

`ceNegh_pos_of_mac` fixes the constants in the paper's order `K₄ → K_fl → S_w → K₀ → K₁` and covers `[T, ∞)`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
  FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **The macroscopic band of `-h_c`** (`fct:ce-band`, "Band positivity of `-h_c`", macroscopic band
`3δ_L ≤ L ≤ ¼ log c`, the CE case of `fct:physical-positive` (iii); proved as
`fct_ce_negh_mac_pos`, `FctCeNeghMac`).  Same shape as `fct_ce_negh_far_pos`: for `K_fl` large and `K₁ ≥ K₁^{mac}` (after
`K₄`), `K₀, K₂, K₃ ≥ 0`, `K_d > 0`, large `c`, every `d ∈ [0, K_d c^{-13/12}]`, strict positivity of the normalised
density and of `admissF` of the concrete `W̃_{-h_c}`. -/
def CeNeghMacBand (χ : ℝ → ℝ) : Prop :=
  ∃ K4m Kst : ℝ, 1 ≤ K4m ∧ 1 ≤ Kst ∧
    ∀ {K4 : ℝ}, K4m ≤ K4 → ∀ (h : FctWarpSolveStmtK .ce K4) {Kfl : ℝ}, Kst ≤ Kfl →
      ∃ K1mac : ℝ, 0 < K1mac ∧ ∀ {K0 K1 K2 K3 Kd : ℝ}, 0 ≤ K0 → K1mac ≤ K1 → 0 ≤ K2 → 0 ≤ K3 → 0 < Kd →
        ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 < Δ → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
          3 * physDelta c ≤ Real.log (π ^ 2 * Δ / c) →
          Real.log (π ^ 2 * Δ / c) ≤ 1 / 4 * Real.log c →
          0 < normDensity (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c)
            c Kfl K0 K2 d) c (Δ / c) ∧
          0 < admissF c (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c)
            c Kfl K0 K2 d) Δ

/-- **Band cover of `-h_c`** (`fct:ce-band`; proved, conditional on `CeNeghMacBand`): there are `K₄* ≥ 1` and, for
`K₄ ≥ K₄*`, `K_fl*`, and, for `K_fl ≥ K_fl*`, `K₀*, K₁* > 0` such that for `K₀ ≥ K₀*`, `K₁ ≥ K₁*`, all `K₂, K₃ ≥ 0`,
`K_d > 0`, large `c`, `d ∈ [0, K_d c^{-13/12}]`, the concrete `W̃_{-h_c}` has `-h_c = admissF c W̃ > 0` on
`[T₁ + 2K_d β₁⁻¹ c^{-3/4}, ∞)`. -/
theorem ceNegh_pos_of_mac {χ : ℝ → ℝ} (hχ : IsCutoff χ) (hmac : CeNeghMacBand χ) :
    ∃ K4s : ℝ, 1 ≤ K4s ∧ ∀ {K4 : ℝ}, K4s ≤ K4 → ∀ h : FctWarpSolveStmtK .ce K4,
      ∃ Kfls : ℝ, 0 < Kfls ∧ ∀ {Kfl : ℝ}, Kfls ≤ Kfl → ∃ K0s K1s : ℝ, 0 < K0s ∧ 0 < K1s ∧
      ∀ {K0 K1 : ℝ}, K0s ≤ K0 → K1s ≤ K1 → ∀ {K2 K3 : ℝ}, 0 ≤ K2 → 0 ≤ K3 → ∀ {Kd : ℝ}, 0 < Kd →
        ∃ c₀ : ℝ, 15000 ≤ c₀ ∧ ∀ {c Δ d : ℝ}, c₀ ≤ c → 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) →
          fctWarpT1K .ce h (-1) c + 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) ≤ Δ →
          0 < admissF c (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c)
            c Kfl K0 K2 d) Δ := by
  obtain ⟨K4m, Kst_mac, hK4m, hKmac1, hmac'⟩ := hmac
  obtain ⟨K4z, Kst_m, hK4z, hKm1, hmid⟩ := fct_ce_negh_mid_pos_final hχ
  obtain ⟨Kst_w, hKw1, hwin⟩ := fct_ce_negh_win_pos hχ
  obtain ⟨Kst_f, hKf1, hfar⟩ := fct_ce_negh_far_pos hχ
  refine ⟨max K4z K4m, (hK4z.trans (le_max_left _ _)), fun {K4} hK4 h => ?_⟩
  have hK4z' : K4z ≤ K4 := (le_max_left _ _).trans hK4
  have hK4m' : K4m ≤ K4 := (le_max_right _ _).trans hK4
  have hK41 : 1 ≤ K4 := hK4z.trans hK4z'
  refine ⟨max (max Kst_m Kst_w) (max Kst_f Kst_mac), by
    have := le_max_left Kst_m Kst_w
    have := le_max_left (max Kst_m Kst_w) (max Kst_f Kst_mac)
    linarith only [hKm1, this, ‹Kst_m ≤ max Kst_m Kst_w›], fun {Kfl} hKfl => ?_⟩
  have hKfl_m : Kst_m ≤ Kfl := (le_max_left _ _).trans ((le_max_left _ _).trans hKfl)
  have hKfl_w : Kst_w ≤ Kfl := (le_max_right _ _).trans ((le_max_left _ _).trans hKfl)
  have hKfl_f : Kst_f ≤ Kfl := (le_max_left _ _).trans ((le_max_right _ _).trans hKfl)
  have hKfl_mac : Kst_mac ≤ Kfl := (le_max_right _ _).trans ((le_max_right _ _).trans hKfl)
  obtain ⟨Sw, K0_mid, hSw, hK0m, hmid'⟩ := hmid hK4z' h hKfl_m
  obtain ⟨K0_win, hK0w, hwin'⟩ := hwin hK41 h hKfl_w (Sw := Sw) (by linarith only [hSw])
  obtain ⟨K1far, hK1far, hfar'⟩ := hfar hK41 h hKfl_f
  obtain ⟨K1mac, hK1mac, hmac''⟩ := hmac' hK4m' h hKfl_mac
  refine ⟨max K0_win K0_mid, max K1far K1mac, lt_of_lt_of_le hK0w (le_max_left _ _),
    lt_of_lt_of_le hK1far (le_max_left _ _), ?_⟩
  intro K0 K1 hK0 hK1 K2 K3 hK2 hK3 Kd hKd
  have hK1pos : 0 < K1 := lt_of_lt_of_le (lt_of_lt_of_le hK1far (le_max_left _ _)) hK1
  have hK0pos : 0 < K0 := lt_of_lt_of_le (lt_of_lt_of_le hK0w (le_max_left _ _)) hK0
  obtain ⟨c_w, hcw15, hwinc⟩ := hwin' (K0 := K0) (K1 := K1) (K2 := K2) (K3 := K3) (Kd := Kd)
    ((le_max_left _ _).trans hK0) hK1pos.le hK2 hKd
  obtain ⟨c_m, hcm15, hmidc⟩ := hmid' (K0 := K0) (K1 := K1) (K2 := K2) (K3 := K3) (Kd := Kd)
    ((le_max_right _ _).trans hK0) hK1pos.le hK2 hKd
  obtain ⟨c_a, hca15, hmacc⟩ := hmac'' (K0 := K0) (K1 := K1) (K2 := K2) (K3 := K3) (Kd := Kd)
    hK0pos.le ((le_max_right _ _).trans hK1) hK2 hK3 hKd
  obtain ⟨c_f, hcf15, hfarc⟩ := hfar' (K0 := K0) (K1 := K1) (K2 := K2) (K3 := K3) (Kd := Kd)
    hK0pos.le ((le_max_left _ _).trans hK1) hK2 hK3 hKd
  refine ⟨max (max c_w c_m) (max c_a c_f), by linarith only [hcw15, le_max_left c_w c_m, le_max_left (max c_w c_m) (max c_a c_f)], ?_⟩
  intro c Δ d hc hd0 hd1 hΔ
  have hc_w : c_w ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc_m : c_m ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc_a : c_a ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc_f : c_f ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hcw15, hc_w]
  have hT1_pos : 0 < fctWarpT1K .ce h (-1) c := by unfold fctWarpT1K; positivity
  have hgap_pos : 0 < 2 * Kd / hankelBeta1 * c ^ (-(3 / 4 : ℝ)) := by
    have := hankelBeta1_pos
    positivity
  have hΔpos : 0 < Δ := by linarith only [hT1_pos, hgap_pos, hΔ]
  set L := Real.log (π ^ 2 * Δ / c) with hL
  by_cases h1 : L ≤ Sw * c ^ (-(2 / 3 : ℝ))
  · exact (hwinc hc_w hd0 hd1 hΔ h1).2
  replace h1 := not_le.mp h1
  by_cases h2 : L ≤ 3 * physDelta c
  · exact (hmidc hc_m hΔpos hd0 hd1 h1.le h2).2
  replace h2 := not_le.mp h2
  by_cases h3 : L ≤ 1 / 4 * Real.log c
  · exact (hmacc hc_a hΔpos hd0 hd1 h2.le h3).2
  replace h3 := not_le.mp h3
  exact (hfarc hc_f hΔpos hd0 hd1 h3.le).2

/-- info: 'FormalResearch.SignUncertainty.ceNegh_pos_of_mac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceNegh_pos_of_mac

end FormalResearch.SignUncertainty
