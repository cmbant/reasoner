module

public import FormalResearch.SignUncertainty.FctCeAssemblyMain

/-!
# Splitting `CeHhatOriginInputs` into the origin part and `ĥ_c ≥ 0` (component (E))

`CeHhatOriginInputs χ` (`FctCeAssemblyMain`) bundles two independent inputs of `fct:ce-band`:
* `CeOriginPart χ`: the origin matching `h_c(0) = ĥ_c(0) > 0` for some `d ∈ [0, K_d c^{-13/12}]`
  (`(W̃ 1).re = (W̃ 0).re`, `(W̃ 0).re < 0`), for every `K_2 ≥ 0` and every `K_3` above a threshold (the paper's
  "`K_3` large after `K_4, K_1`"), with `K_d` produced after `K_3` (`K_d := 2C(K_1+K_3+C(K_4))/k + 1`);
* `CeHhatPos χ`: `ĥ_c ≥ 0` on `[0, ∞)` for the choice `K_2` (the window constant `2C_U/c'_fl + 1`, which the `-h_c`
  side tolerates as any `K_2 ≥ 0`) and every large `K_3`, for every `K_d` and every `d ∈ [0, K_d c^{-13/12}]`.

`ceHhatOriginInputs_of_parts` recombines them; `ctUpperCEInputs_of_parts` is the assembly of `main_ce` from
`CeNeghMacBand χ`, `CeOriginPart χ` and `CeHhatPos χ`.  `CeHhatOriginInputs` and `ctUpperCEInputs_of_bands`
are kept unchanged.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
  FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- **Origin part of `fct:ce-band`** (open): for `K_4, K_{fl}, K_0, K_1` large, every `K_2 ≥ 0` and every `K_3 ≥ 0`
above a threshold, there are `K_d > 0` and, for large `c`, `d ∈ [0, K_d c^{-13/12}]` with `(W̃ 1).re = (W̃ 0).re` and
`(W̃ 0).re < 0` for `W̃ = ceWnegh ..`. -/
def CeOriginPart (χ : ℝ → ℝ) : Prop :=
  ∃ K4h : ℝ, 1 ≤ K4h ∧ ∀ {K4 : ℝ}, K4h ≤ K4 → ∀ h : FctWarpSolveStmtK .ce K4,
    ∃ Kflh : ℝ, 0 < Kflh ∧ ∀ {Kfl : ℝ}, Kflh ≤ Kfl → ∃ K0h K1h : ℝ, ∀ {K0 K1 : ℝ}, K0h ≤ K0 → K1h ≤ K1 →
      ∀ K2 : ℝ, 0 ≤ K2 → ∃ K3h : ℝ, ∀ {K3 : ℝ}, K3h ≤ K3 → 0 ≤ K3 →
        ∃ Kd : ℝ, 0 < Kd ∧ ∃ c₀ : ℝ, ∀ {c : ℝ}, c₀ ≤ c →
          ∃ d : ℝ, 0 ≤ d ∧ d ≤ Kd * c ^ (-(13 / 12 : ℝ)) ∧
            (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d 1).re =
              (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d 0).re ∧
            (ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c) c Kfl K0 K2 d 0).re < 0

/-- **`ĥ_c ≥ 0` on `[0, ∞)`** (`fct:ce-band` `ĥ_c` bands, `fct:ce-preedge`; open): a `K_2 ≥ 0` and a threshold for
`K_3` such that for every `K_d > 0`, large `c` and all `d ∈ [0, K_d c^{-13/12}]`,
`ĥ_c = -admissF c W̃(1 - ·) ≥ 0`. -/
def CeHhatPos (χ : ℝ → ℝ) : Prop :=
  ∃ K4h : ℝ, 1 ≤ K4h ∧ ∀ {K4 : ℝ}, K4h ≤ K4 → ∀ h : FctWarpSolveStmtK .ce K4,
    ∃ Kflh : ℝ, 0 < Kflh ∧ ∀ {Kfl : ℝ}, Kflh ≤ Kfl → ∃ K0h K1h : ℝ, ∀ {K0 K1 : ℝ}, K0h ≤ K0 → K1h ≤ K1 →
      ∃ K2 K3h : ℝ, 0 ≤ K2 ∧ ∀ {K3 : ℝ}, K3h ≤ K3 → ∀ Kd : ℝ, 0 < Kd → ∃ c₀ : ℝ, ∀ {c : ℝ}, c₀ ≤ c →
        ∀ d : ℝ, 0 ≤ d → d ≤ Kd * c ^ (-(13 / 12 : ℝ)) → ∀ Δ : ℝ, 0 ≤ Δ →
          admissF c (fun ζ => ceWnegh h (ctWg1K .ce (-1)) (cePhysBump χ h c K1) (ceHhatBump χ h K1 K3 c)
            c Kfl K0 K2 d (1 - ζ)) Δ ≤ 0

/-- **The two parts give `CeHhatOriginInputs`** (proved). -/
theorem ceHhatOriginInputs_of_parts {χ : ℝ → ℝ} (hO : CeOriginPart χ) (hP : CeHhatPos χ) :
    CeHhatOriginInputs χ := by
  obtain ⟨K4o, hK4o, hO⟩ := hO
  obtain ⟨K4p, hK4p, hP⟩ := hP
  refine ⟨max K4o K4p, le_max_of_le_left hK4o, fun {K4} hK4 h => ?_⟩
  have hK4o' : K4o ≤ K4 := (le_max_left _ _).trans hK4
  have hK4p' : K4p ≤ K4 := (le_max_right _ _).trans hK4
  obtain ⟨Kfo, hKfo, hO1⟩ := hO hK4o' h
  obtain ⟨Kfp, hKfp, hP1⟩ := hP hK4p' h
  refine ⟨max Kfo Kfp, lt_max_of_lt_left hKfo, fun {Kfl} hKfl => ?_⟩
  obtain ⟨K0o, K1o, hO2⟩ := hO1 (Kfl := Kfl) ((le_max_left _ _).trans hKfl)
  obtain ⟨K0p, K1p, hP2⟩ := hP1 (Kfl := Kfl) ((le_max_right _ _).trans hKfl)
  refine ⟨max K0o K0p, max K1o K1p, fun {K0 K1} hK0 hK1 => ?_⟩
  obtain ⟨K2, K3p, hK2, hP3⟩ := hP2 (K0 := K0) (K1 := K1) ((le_max_right _ _).trans hK0)
    ((le_max_right _ _).trans hK1)
  obtain ⟨K3o, hO3⟩ := hO2 (K0 := K0) (K1 := K1) ((le_max_left _ _).trans hK0)
    ((le_max_left _ _).trans hK1) K2 hK2
  set K3 : ℝ := max (max K3o K3p) 0 with hK3def
  have hK3o : K3o ≤ K3 := (le_max_left _ _).trans (le_max_left _ _)
  have hK3p : K3p ≤ K3 := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨Kd, hKd, c₁, hO4⟩ := hO3 (K3 := K3) hK3o (le_max_right _ _)
  obtain ⟨c₂, hP4⟩ := hP3 (K3 := K3) hK3p Kd hKd
  refine ⟨K2, K3, Kd, hK2, le_max_right _ _, hKd, max c₁ c₂, fun {c} hc => ?_⟩
  obtain ⟨d, hd0, hd1, he, hneg⟩ := hO4 (c := c) ((le_max_left _ _).trans hc)
  exact ⟨d, hd0, hd1, he, hneg, hP4 (c := c) ((le_max_right _ _).trans hc) d hd0 hd1⟩

/-- **`fct:main-ce` from the macroscopic `-h_c` band, the origin part and `ĥ_c ≥ 0`** (proved, conditional on
`CeNeghMacBand χ`, `CeOriginPart χ`, `CeHhatPos χ`). -/
theorem ctUpperCEInputs_of_parts {χ : ℝ → ℝ} (hχ : IsCutoff χ) (hmac : CeNeghMacBand χ)
    (hO : CeOriginPart χ) (hP : CeHhatPos χ) : CtUpperCEInputs :=
  ctUpperCEInputs_of_bands hχ hmac (ceHhatOriginInputs_of_parts hO hP)

/-- info: 'FormalResearch.SignUncertainty.ctUpperCEInputs_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctUpperCEInputs_of_parts

end FormalResearch.SignUncertainty
