/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatMacAmp
public import FormalResearch.SignUncertainty.FctHhatAmpReg
public import FormalResearch.SignUncertainty.FctSplittingConj
public import FormalResearch.SignUncertainty.FctWarpFarReduce
public import FormalResearch.SignUncertainty.HankelEdgePhase
public import FormalResearch.SignUncertainty.CtOuterTheta

/-!
# Conjugate symmetry of the `ĥ` edge integrand and the half-line reduction (`fct:ce-band`, `fct:hhat-mac`)

`hhatAmpCE_neg`: `A(-τ) = conj A(τ)` for the combined amplitude of the CE datum (`c ≥ c₀`).
`hhatPhaseInt K4 c L₁ α L`: the half-line phase integral `∫₀^∞ e^{i(cΦ_L(τ) - π/4)} hhatMacAmp(τ) dτ` of the `-h` form
(`Φ_L = Φ̃^{CE}(·; L₁, α) + (L - L₁) τ`, `concretePhiTildeK .ce K4 (-1)`), i.e. `warpPhaseIntegralAmp` with `amp = hhatMacAmp`.
`hhatWarpC_eq_phaseInt`: the full-line density is `h_norm^{ĥ,warp}(L) = c^{-1/2}/(2π) · π²/4 |C_Ai| · 2 Re J_L`, in particular real
(`J_L = hhatPhaseInt` at the CE zero pair).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- The half-line phase integral `∫₀^∞ e^{i(c Φ_L(τ) - π/4)} amp(τ) dτ` for an arbitrary amplitude and kernel `kind`
(`warpPhaseIntegralK kind` is the case `amp = concreteEdgeAmpK kind K4 c L₁ α`, `rfl`). -/
noncomputable def warpPhaseIntegralAmp (kind : StripKernelChoice) (K4 ε c L1 α L : ℝ) (amp : ℝ → ℂ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ),
    Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) * amp τ

lemma warpPhaseIntegralK_eq_amp (kind : StripKernelChoice) (K4 ε c L1 α L : ℝ) :
    warpPhaseIntegralK kind K4 ε c L1 α L =
      warpPhaseIntegralAmp kind K4 ε c L1 α L (concreteEdgeAmpK kind K4 c L1 α) := rfl

/-- The half-line phase integral of the `ĥ` side: the amplitude `hhatMacAmp`, the CE phase (`ε = -1`). -/
noncomputable def hhatPhaseInt (K4 c L1 α L : ℝ) : ℂ :=
  warpPhaseIntegralAmp .ce K4 (-1) c L1 α L (hhatMacAmp K4 c L1 α)

/-- `edgePhi L1 = concretePhiPh · L1`. -/
lemma edgePhi_eq_concretePhiPh (L1 τ : ℝ) : edgePhi L1 τ = concretePhiPh τ L1 := by
  unfold edgePhi concretePhiPh hankelEdgeM ceEll
  rw [sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 2; ext u
  by_cases hu : u = 0
  · simp [hu]
  · have hpi := Real.pi_pos
    have hpiu : π * u / 2 ≠ 0 := by positivity
    rw [← Real.log_inv, inv_div]

lemma edgePhi_eq_add (L L1 τ : ℝ) : edgePhi L τ = concretePhiPh τ L1 + (L - L1) * τ := by
  rw [← edgePhi_eq_concretePhiPh]; unfold edgePhi; ring

/-- `hhatSqrtProfile` is even. -/
lemma hhatSqrtProfile_neg (τ : ℝ) : hhatSqrtProfile (-τ) = hhatSqrtProfile τ := by
  unfold hhatSqrtProfile
  by_cases h : τ = 0
  · simp [h]
  · have : -τ ≠ 0 := neg_ne_zero.mpr h
    simp [h, this, abs_neg]

lemma sechSq_neg (τ : ℝ) : sechSq (-τ) = sechSq τ := by
  unfold sechSq
  rw [show π * -τ / 2 = -(π * τ / 2) by ring, Real.cosh_neg]

/-- **Conjugate symmetry** of the combined amplitude: `A(-τ) = conj A(τ)` (CE datum, `c ≥ c₀`). -/
theorem hhatAmpCE_neg {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ c₀ : ℝ, ∀ {c : ℝ}, c₀ ≤ c → ∀ τ : ℝ, hhatAmpCE h c (-τ) = starRingEnd ℂ (hhatAmpCE h c τ) := by
  have hD := fctDescent_uncondK .ce hK4 h
  obtain ⟨c1, hconj⟩ := fctPhiHat_conjK .ce hK4 hD
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve .ce h
  obtain ⟨B, c2, hB⟩ := fctDcomp_vdataK_zero .ce hK4 (alpha := fctWarpAlphaK .ce h)
    ⟨Cz, cz, fun ε c hε hc => (hCz ε c hε hc).2⟩
  refine ⟨max c1 c2, fun {c} hc τ => ?_⟩
  have hc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hc2 : c2 ≤ c := (le_max_right _ _).trans hc
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  obtain ⟨v, -, -, hveven, -, hDv, -⟩ := hB (-1) c hε hc2
  have hDd : ∀ t : ℝ, fctDcompAtK .ce K4 c (fctWarpAlphaK .ce h (-1) c) ((t : ℂ) * Complex.I) =
      Complex.exp ((v t : ℂ) + Complex.I * (fctThetaD v t : ℂ)) := fun t => by
    have := hDv ((t : ℂ) * Complex.I)
    simp only [fctDcompK] at this
    rw [this, stripCompGExt_left]
  have hDneg : fctDcompAtK .ce K4 c (fctWarpAlphaK .ce h (-1) c) (((-τ : ℝ) : ℂ) * Complex.I) =
      starRingEnd ℂ (fctDcompAtK .ce K4 c (fctWarpAlphaK .ce h (-1) c) ((τ : ℂ) * Complex.I)) := by
    rw [hDd, hDd, ← Complex.exp_conj, fctThetaD_odd hveven, hveven]
    congr 1
    simp [Complex.conj_ofReal]
  have hmem : (1 : ℂ) - (τ : ℂ) * Complex.I ∈ closedStrip := ⟨by simp, by simp⟩
  have hPhi := hconj (-1) c hε hc1 _ hmem
  have hPhi' : fctPhiHatAtK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c)
      (1 - ((-τ : ℝ) : ℂ) * Complex.I) =
      starRingEnd ℂ (fctPhiHatAtK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c)
        (1 - (τ : ℂ) * Complex.I)) := by
    have e : starRingEnd ℂ (1 - (τ : ℂ) * Complex.I) = 1 - ((-τ : ℝ) : ℂ) * Complex.I := by
      simp
    unfold fctPhiHatK at hPhi
    rw [← e]; exact hPhi
  have hB' : FormalResearch.Asymptotics.binetDiff c (Complex.I * ((-τ : ℝ) : ℂ)) =
      starRingEnd ℂ (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) := by
    rw [← binetDiff_conj]; congr 1; simp
  unfold hhatAmpCE hhatAmp
  rw [hDneg, hPhi', hB', hhatSqrtProfile_neg]
  have hs : (((Real.cosh (π * -τ / 2) ^ 2)⁻¹ * hhatSqrtProfile τ : ℝ) : ℂ) =
      starRingEnd ℂ (((Real.cosh (π * τ / 2) ^ 2)⁻¹ * hhatSqrtProfile τ : ℝ) : ℂ) := by
    rw [Complex.conj_ofReal, show π * -τ / 2 = -(π * τ / 2) by ring, Real.cosh_neg]
  rw [hs]
  simp only [map_mul, Complex.exp_conj]

lemma regSqrt_neg {lam : ℝ} (hlam : 0 < lam) (τ : ℝ) : regSqrt lam (-τ) = starRingEnd ℂ (regSqrt lam τ) := by
  unfold regSqrt
  have hz : ((lam : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I) = starRingEnd ℂ ((lam : ℂ) + (τ : ℂ) * Complex.I) := by
    simp
  have harg : ((lam : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I).arg ≠ π := by
    have h1 := Complex.abs_arg_le_pi_div_two_iff.mpr (show 0 ≤ ((lam : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I).re by simp [hlam.le])
    exact ne_of_lt (lt_of_le_of_lt ((le_abs_self _).trans h1) (by linarith [Real.pi_pos]))
  have := Complex.cpow_conj ((lam : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I) (-(1 / 2 : ℂ)) harg
  rw [show starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) by rw [map_neg, map_div₀, map_one, map_ofNat]] at this
  rw [this, hz, Complex.conj_conj]

/-- The edge integrand with `A·(1/c + iτ)^{-1/2}` rewritten in the `-h` form (all real `τ`). -/
lemma hhat_integrand_eq {K4 c L1 α : ℝ} (hc : 0 < c) (L τ : ℝ) :
    Complex.exp (Complex.I * ((c * edgePhi L τ - CtOuter.outerTheta (-1) τ : ℝ) : ℂ)) * hhatAmp K4 c L1 α τ *
        regSqrt (1 / c) τ =
      Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
        hhatMacAmp K4 c L1 α τ := by
  rw [mul_assoc, hhatAmp_mul_regSqrt, ← mul_assoc, ← Complex.exp_add]
  congr 2
  unfold concretePhiTildeK concretePhiLambdaK
  rw [edgePhi_eq_add L L1 τ]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp
  ring

/-- **Half-line reduction** (`fct:ce-band`): `h_norm^{ĥ,warp}(L) = c^{-1/2}/(2π) · π²/4 |C_Ai| · 2 Re J_L`, `J_L = hhatPhaseInt`
at the CE zero pair; in particular `h_norm^{ĥ,warp}(L)` is real. -/
theorem hhatWarpC_eq_phaseInt {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ c₀ : ℝ, 60 ≤ c₀ ∧ ∀ {c L : ℝ}, c₀ ≤ c →
      hhatWarpC h c L = ((c ^ (-(1 / 2 : ℝ)) / (2 * π) * (π ^ 2 / 4 * |uctCAi|) *
        (2 * (hhatPhaseInt K4 c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) L).re) : ℝ) : ℂ) := by
  obtain ⟨η, C₀, C₁, C₂, c₁, hη, hC₀, -, -, hreg⟩ := fctHhatAmpReg_ce hK4 h
  obtain ⟨c₂, hsym⟩ := hhatAmpCE_neg hK4 h
  refine ⟨max (max c₁ c₂) 60, le_max_right _ _, fun {c L} hc => ?_⟩
  have hc1 : c₁ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc2 : c₂ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc60 : (60 : ℝ) ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  obtain ⟨hcd, -, hb0, -, -⟩ := hreg c hc1
  obtain ⟨hint, -⟩ := uct_ce_band_global_bound hC₀ hη hcd.continuous hb0 hc0 L
  set F : ℝ → ℂ := fun τ => Complex.exp (Complex.I * ((c * edgePhi L τ - CtOuter.outerTheta (-1) τ : ℝ) : ℂ)) *
    hhatAmpCE h c τ * regSqrt (1 / c) τ with hF
  have h1c : 0 < 1 / c := one_div_pos.mpr hc0
  have hFneg : ∀ τ, F (-τ) = starRingEnd ℂ (F τ) := by
    intro τ
    simp only [hF]
    rw [hsym hc2 τ, regSqrt_neg h1c τ, hankelEdgePhi_odd, CtOuter.outerTheta_neg]
    simp only [map_mul, ← Complex.exp_conj]
    congr 2
    push_cast
    simp
    ring_nf
  have hJ : (∫ τ in Ioi (0 : ℝ), F τ) =
      hhatPhaseInt K4 c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) L := by
    unfold hhatPhaseInt warpPhaseIntegralAmp
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    exact hhat_integrand_eq hc0 L τ
  have hsplit : (∫ τ : ℝ, F τ) = (∫ τ in Iic (0 : ℝ), F τ) + ∫ τ in Ioi (0 : ℝ), F τ :=
    by rw [← integral_add_compl measurableSet_Iic hint, compl_Iic]
  have hneg : (∫ τ in Iic (0 : ℝ), F τ) = starRingEnd ℂ (∫ τ in Ioi (0 : ℝ), F τ) := by
    have := integral_comp_neg_Ioi (0 : ℝ) F
    rw [neg_zero] at this
    rw [← this, ← integral_conj]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ => hFneg τ
  have hfull : (∫ τ : ℝ, F τ) = ((2 * (∫ τ in Ioi (0 : ℝ), F τ).re : ℝ) : ℂ) := by
    rw [hsplit, hneg, add_comm, Complex.add_conj]
  unfold hhatWarpC uctHnormCE
  change (((c ^ (-(1 / 2 : ℝ)) / (2 * π) : ℝ) : ℂ) * ((π ^ 2 / 4 * |uctCAi| : ℝ) : ℂ)) * (∫ τ : ℝ, F τ) = _
  rw [hfull, hJ]
  push_cast
  ring

/-- info: 'FormalResearch.SignUncertainty.hhatAmpCE_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatAmpCE_neg

/-- info: 'FormalResearch.SignUncertainty.hhatWarpC_eq_phaseInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatWarpC_eq_phaseInt

end FormalResearch.SignUncertainty
