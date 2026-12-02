/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidCoeffC
public import FormalResearch.SignUncertainty.FctWarpMidModel

/-!
# Middle band: the Bleistein coefficients `(α₁, γ₁)` and their bounds (`fct:warp-mid`)

Fits the saddle value `ρ₊ = winMuMix K₄ ε c L₁ L α (2√v)` (`v = -v̂(L)`) by the quadratic Bleistein
model `1 + α₁ ã + i γ₁ √ã = ρ₊` (`ã = fctAtil …`) and proves, for `K₄ ≥ K₄^{(sec)}` (an absolute
constant) and `c ≥ c₀(K₄)`, throughout `S_w c^{-2/3} ≤ L ≤ 3 δ_L` (`900 ≤ S_w`):

* `-2 K₄ τ₀⁴ - E₁ ≤ α₁ ã ≤ -K₄ τ₀⁴/3 + E₁`, `|α₁ ã| ≤ 1/4`, `E₁ = C₁ (c^{-2/3} L + c^{-2} L⁻¹)`;
* `|γ₁ √ã| ≤ C₁ c^{-2/3} L`;

(the paper's `|γ₁ √ã| ≤ C c⁻¹ L^{1/2}` is stronger but only the weaker bound is needed: `c⁻¹ L^{1/2} ≤
c^{-2/3} L/30` on the band).  Input to `mid_model_lower`.  The `K₄`-independence of `K₄^{(sec)}` is the
curvature cancellation `v₁ + log J` (`mid_v1_logJ_cancel`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- Kind-indexed saddle value `ρ₊ := winMuMixK kind K4 ε c L1 L α (2 √v)` with `v = -v̂(L)`. -/
noncomputable def midRhoPlusK (kind : StripKernelChoice) (K4 ε c L1 L α : ℝ) : ℂ :=
  winMuMixK kind K4 ε c L1 L α (2 * Real.sqrt (-winUhatK kind K4 ε c α L))

/-- Saddle value `ρ₊ := winMuMix K4 ε c L1 L α (2 √v)` with `v = -v̂(L)`. -/
noncomputable def midRhoPlus (K4 ε c L1 L α : ℝ) : ℂ :=
  midRhoPlusK .star K4 ε c L1 L α

/-- Kind-indexed Bleistein coefficient `α₁ := (Re ρ₊ - 1)/ã`. -/
noncomputable def midAlpha1K (kind : StripKernelChoice) (K4 ε c L1 L α : ℝ) : ℝ :=
  ((midRhoPlusK kind K4 ε c L1 L α).re - 1) /
    fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c (concreteBoxSK kind K4 ε c)) (L, α)

/-- Bleistein coefficient `α₁ := (Re ρ₊ - 1)/ã`. -/
noncomputable def midAlpha1 (K4 ε c L1 L α : ℝ) : ℝ :=
  midAlpha1K .star K4 ε c L1 L α

/-- Kind-indexed Bleistein coefficient `γ₁ := Im ρ₊ / √ã`. -/
noncomputable def midGamma1K (kind : StripKernelChoice) (K4 ε c L1 L α : ℝ) : ℝ :=
  (midRhoPlusK kind K4 ε c L1 L α).im /
    Real.sqrt (fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c (concreteBoxSK kind K4 ε c)) (L, α))

/-- Bleistein coefficient `γ₁ := Im ρ₊ / √ã`. -/
noncomputable def midGamma1 (K4 ε c L1 L α : ℝ) : ℝ :=
  midGamma1K .star K4 ε c L1 L α

/-- Kind-indexed quadratic Bleistein model
`M₀(u) = 1 + α₁ (2^{-4/3} c^{-2/3} u²) + i γ₁ (2^{-2/3} c^{-1/3} u)` (`midPoly`). -/
noncomputable def midModelFnK (kind : StripKernelChoice) (K4 ε c L1 L α : ℝ) : ℝ → ℂ :=
  midPoly ((midAlpha1K kind K4 ε c L1 L α * (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)
    (Complex.I * ((midGamma1K kind K4 ε c L1 L α * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ))

/-- Quadratic Bleistein model `M₀(u) = 1 + α₁ (2^{-4/3} c^{-2/3} u²) + i γ₁ (2^{-2/3} c^{-1/3} u)`
(`midPoly`); `M₀(2√v) = ρ₊` and `M₀(0) = 1`. -/
noncomputable def midModelFn (K4 ε c L1 L α : ℝ) : ℝ → ℂ :=
  midModelFnK .star K4 ε c L1 L α

/-- **Kind-indexed middle-band coefficient bounds** (`fct:warp-asymp` (2), `fct:warp-mid`). -/
theorem mid_bleistein_coeff_boundsK (kind : StripKernelChoice) [KernelBandFacts kind] :
    ∃ K4_sec : ℝ, 1 ≤ K4_sec ∧ ∀ {K4 : ℝ}, K4_sec ≤ K4 → ∀ (h : FctWarpSolveStmtK kind K4) {Sw : ℝ},
      900 ≤ Sw → ∃ C1 c₀ : ℝ, 0 ≤ C1 ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ}, kindEps kind ε → c₀ ≤ c →
        Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 * FctSym.physDelta c →
        MidBandGeomK kind h ε c L Sw ∧
        (let α := fctWarpAlphaK kind h ε c
         let L1 := fctWarpL1K kind h ε c
         let S := concreteBoxSK kind K4 ε c
         let τ₀ := concreteTau0 ε c S (L, α)
         let ã := fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S) (L, α)
         let α₁ := midAlpha1K kind K4 ε c L1 L α
         let γ₁ := midGamma1K kind K4 ε c L1 L α
         let E1 := C1 * (c ^ (-(2 / 3 : ℝ)) * L + c ^ (-2 : ℝ) * L⁻¹)
         0 < ã ∧
         (1 : ℂ) + ((α₁ * ã : ℝ) : ℂ) + Complex.I * ((γ₁ * Real.sqrt ã : ℝ) : ℂ) =
           midRhoPlusK kind K4 ε c L1 L α ∧
         -(2 * K4 * τ₀ ^ 4) - E1 ≤ α₁ * ã ∧ α₁ * ã ≤ -(1 / 3 * K4 * τ₀ ^ 4) + E1 ∧
         -(1 / 4 : ℝ) ≤ α₁ * ã ∧ α₁ * ã ≤ 1 / 4 ∧ 0 ≤ E1 ∧
         |γ₁ * Real.sqrt ã| ≤ C1 * (c ^ (-(2 / 3 : ℝ)) * L) ∧
         K4 * τ₀ ^ 4 ≤ 1 / 16 ∧ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) ≤ τ₀ ∧ τ₀ ≤ 2 * L ^ (1 / 2 : ℝ)) := by
  obtain ⟨A_free, hA0, hdec⟩ := mid_rho_decompK kind
  refine ⟨max 1 (16 * A_free), le_max_left _ _, fun {K4} hK4s h {Sw} hSw => ?_⟩
  have hK4 : 1 ≤ K4 := (le_max_left _ _).trans hK4s
  have hK4A : 16 * A_free ≤ K4 := (le_max_right _ _).trans hK4s
  obtain ⟨C_E, c₁, hCE0, hc₁, hcore⟩ := hdec hK4 h hSw
  refine ⟨5 * C_E, c₁, by positivity, hc₁, fun {ε c L} hε hc hLlo hLhi => ?_⟩
  obtain ⟨hg, s, z, hρ, hs, hz, hlo, hhi, hP, hE⟩ := hcore hε hc hLlo hLhi
  refine ⟨hg, ?_⟩
  dsimp only at hρ hs hz hlo hhi hP hE ⊢
  set α := fctWarpAlphaK kind h ε c with hαdef
  set L1 := fctWarpL1K kind h ε c with hL1def
  set S := concreteBoxSK kind K4 ε c with hSdef
  set τ₀ := concreteTau0 ε c S (L, α) with hτ₀def
  set ã := fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S) (L, α) with hãdef
  have hK40 : 0 ≤ K4 := by linarith only [hK4]
  have hc0 : 0 < c := hg.hc0
  have hL0 : 0 < L := lt_of_lt_of_le hg.hL1_pos hg.hL1_le
  have hã_pos : 0 < ã := by
    have h1 := hg.hb_comp.1
    have h2 : 0 < Real.sqrt ã :=
      lt_of_lt_of_le (by have := Real.rpow_pos_of_pos hL0 (1 / 2 : ℝ); positivity) h1
    exact Real.sqrt_pos.mp h2
  have hsq_pos : 0 < Real.sqrt ã := Real.sqrt_pos.mpr hã_pos
  set q : ℝ := c ^ (-(2 / 3 : ℝ)) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hc0.le _
  have hqL : 0 ≤ q * L := mul_nonneg hq0 hL0.le
  set P : ℝ := K4 * τ₀ ^ 4 with hPdef
  have hP0 : 0 ≤ P := by positivity
  have hs' : |s + P| ≤ P / 4 + C_E * (q * L) := by
    refine hs.trans ?_
    have h1 : A_free * τ₀ ^ 4 ≤ K4 / 16 * τ₀ ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith only [hK4A]) (by positivity)
    have : (A_free + K4 / 16) * τ₀ ^ 4 ≤ P / 4 := by
      rw [hPdef] at hP0 ⊢; nlinarith only [h1, hP0]
    linarith only [this]
  have hbd := mid_rho_bounds (P := P) (e₁ := C_E * (q * L)) (d := C_E * (q * L)) (s := s) (z := z)
    hP0 hP (mul_nonneg hCE0 hqL) hE (mul_nonneg hCE0 hqL) hE hs' hz
  dsimp only at hbd
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hbd
  have hρ' : midRhoPlusK kind K4 ε c L1 L α = ((Real.exp s : ℝ) : ℂ) * z := hρ
  have hα₁ : midAlpha1K kind K4 ε c L1 L α * ã = (((Real.exp s : ℝ) : ℂ) * z).re - 1 := by
    unfold midAlpha1K; rw [hρ'] at *; exact div_mul_cancel₀ _ hã_pos.ne'
  have hγ₁ : midGamma1K kind K4 ε c L1 L α * Real.sqrt ã = (((Real.exp s : ℝ) : ℂ) * z).im := by
    unfold midGamma1K; rw [hρ'] at *; exact div_mul_cancel₀ _ hsq_pos.ne'
  have hE1 : 5 * C_E * (q * L) ≤ 5 * C_E * (q * L + c ^ (-2 : ℝ) * L⁻¹) := by
    have : 0 ≤ c ^ (-2 : ℝ) * L⁻¹ := mul_nonneg (Real.rpow_nonneg hc0.le _) (inv_nonneg.mpr hL0.le)
    nlinarith only [this, hCE0]
  have hE1nn : 0 ≤ 5 * C_E * (q * L + c ^ (-2 : ℝ) * L⁻¹) := by
    have : 0 ≤ c ^ (-2 : ℝ) * L⁻¹ := mul_nonneg (Real.rpow_nonneg hc0.le _) (inv_nonneg.mpr hL0.le)
    positivity
  refine ⟨hã_pos, ?_, ?_, ?_, ?_, ?_, hE1nn, ?_, hP, hlo, hhi⟩
  · rw [hρ', hα₁, hγ₁]
    apply Complex.ext <;> simp
  · rw [hα₁]; nlinarith only [hb1, hE1]
  · rw [hα₁]; nlinarith only [hb2, hE1]
  · rw [hα₁]; exact hb3
  · rw [hα₁]; exact hb4
  · rw [hγ₁]
    refine hb5.trans ?_
    nlinarith only [mul_nonneg hCE0 hqL]

/-- **Middle-band coefficient bounds** (`fct:warp-asymp` (2), `fct:warp-mid`): see the module docstring. -/
theorem mid_bleistein_coeff_bounds :
    ∃ K4_sec : ℝ, 1 ≤ K4_sec ∧ ∀ {K4 : ℝ}, K4_sec ≤ K4 → ∀ (h : FctWarpSolveStmt K4) {Sw : ℝ},
      900 ≤ Sw → ∃ C1 c₀ : ℝ, 0 ≤ C1 ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 * FctSym.physDelta c →
        MidBandGeom h ε c L Sw ∧
        (let α := fctWarpAlpha h ε c
         let L1 := fctWarpL1 h ε c
         let S := concreteBoxS K4 ε c
         let τ₀ := concreteTau0 ε c S (L, α)
         let ã := fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c S) (L, α)
         let α₁ := midAlpha1 K4 ε c L1 L α
         let γ₁ := midGamma1 K4 ε c L1 L α
         let E1 := C1 * (c ^ (-(2 / 3 : ℝ)) * L + c ^ (-2 : ℝ) * L⁻¹)
         0 < ã ∧
         (1 : ℂ) + ((α₁ * ã : ℝ) : ℂ) + Complex.I * ((γ₁ * Real.sqrt ã : ℝ) : ℂ) =
           midRhoPlus K4 ε c L1 L α ∧
         -(2 * K4 * τ₀ ^ 4) - E1 ≤ α₁ * ã ∧ α₁ * ã ≤ -(1 / 3 * K4 * τ₀ ^ 4) + E1 ∧
         -(1 / 4 : ℝ) ≤ α₁ * ã ∧ α₁ * ã ≤ 1 / 4 ∧ 0 ≤ E1 ∧
         |γ₁ * Real.sqrt ã| ≤ C1 * (c ^ (-(2 / 3 : ℝ)) * L) ∧
         K4 * τ₀ ^ 4 ≤ 1 / 16 ∧ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) ≤ τ₀ ∧ τ₀ ≤ 2 * L ^ (1 / 2 : ℝ)) :=
  mid_bleistein_coeff_boundsK .star

/-- info: 'FormalResearch.SignUncertainty.mid_bleistein_coeff_boundsK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_bleistein_coeff_boundsK

/-- info: 'FormalResearch.SignUncertainty.mid_bleistein_coeff_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_bleistein_coeff_bounds

end FormalResearch.SignUncertainty
