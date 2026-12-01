/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacLeftGeom
public import FormalResearch.SignUncertainty.FctWarpMacSplit
public import FormalResearch.SignUncertainty.FctWarpMacEndK
public import FormalResearch.SignUncertainty.FctWarpMacSurgeryGen
public import FormalResearch.SignUncertainty.FctWarpFarAmp
public import FormalResearch.SignUncertainty.FctWarpFarReduce

/-!
# Macroscopic band `fct:warp-asymp` (3): the left piece

`macLeft`: for the cutoff `ρL = cutL s ρ` (supported on `τ ≤ s(1 - w)`), the left piece
`∫₀^∞ ρL(τ) e^{i(cΦ_L - π/4)} a dτ` equals `(π²/12) √(π/(c u)) (1 - 5π² c (c u)^{-3}/96)` up to
`C (c u)^{-1/2} (c⁻¹ + (c u)^{-2})` (`u = L - θ₁^ε/c`, `L = R̃(s)`).

Proof: the amplitude-free geometry `macLeft_geom` (phase surgery on the transition `Λ = lamCut`, even extension) and `macEnd_cut_estimate_lam`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

set_option maxHeartbeats 3200000 in
theorem macLeft (kind : StripKernelChoice) (K4 : ℝ) (hK4 : 1 ≤ K4) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1 / 48) (Kρ : ℕ → ℝ)
    (hKρ : ∀ j, 0 ≤ Kρ j) (KL : ℝ) :
    ∃ C sB c₀ : ℝ, 0 ≤ C ∧ 0 < sB ∧ sB ≤ 1 / 10 ∧ 1048576 ≤ c₀ ∧
      ∀ {ε c L1 α s L u : ℝ} {ρ : ℝ → ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        c ^ (-(1 / 4 : ℝ)) ≤ 2 * s → s ≤ sB → L = farRt kind K4 ε c α s → 3 / 4 * physDelta c ≤ L →
        u = L - ctTheta1 ε / c →
        ContDiff ℝ ∞ ρ → (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) → (∀ τ, |τ - s| ≤ w * s → ρ τ = 1) →
        (∀ τ, s / 8 < |τ - s| → ρ τ = 0) → (∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) →
        ‖(∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
                concreteEdgeAmpK kind K4 c L1 α τ)) -
            (((π ^ 2 / 12) * Real.sqrt (π / (c * u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ)) : ℝ) : ℂ)‖ ≤
          C * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹)) := by
  obtain ⟨Kφ, hKφ0, sB, cg, hsB0, hsB1, hcg1, hgeo⟩ := macLeft_geom kind K4 hK4 w hw0 hw1 Kρ hKρ KL
  obtain ⟨A, cA, hA0, hcA16, hAmp⟩ := warpEdgeAmp_symbolK kind 81
  obtain ⟨C0, c0, hC0, hc0, hmac⟩ := macEnd_cut_estimate_lam kind hKφ0
  have hwg0 : 0 < 8 * w ^ 2 := by positivity
  have hwg1 : 8 * w ^ 2 ≤ 1 / 48 := by nlinarith only [hw0, hw1]
  set A' : ℝ := ((2 : ℝ) ^ 81 * ∑ j ∈ range (81 + 1), ((Kρ j + 1))) * A with hA'
  have hA'0 : 0 ≤ A' := by
    have : 0 ≤ ∑ j ∈ range (81 + 1), ((Kρ j + 1)) := Finset.sum_nonneg fun j _ => by linarith only [hKρ j]
    positivity
  refine ⟨C0 * (1 + K4) * (1 + A') * ((8 * w ^ 2) ^ 81)⁻¹, sB, max (max cg cA) c0,
    by positivity, hsB0, hsB1, le_trans hc0 (le_max_right _ _), ?_⟩
  intro ε c L1 α s L u ρ hε hc hL1 hα hτs hsB' hL hL3 hu hρcd hρ01 hρ1 hρ0 hρb
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcgc, hcAc⟩, hc0c⟩ := hc
  obtain ⟨hτD, hK4τ, hL1', hα2, hu2, hu1, h2r, Φh, hΦcd, hΦlb, hΦbd, hΦeq⟩ :=
    hgeo hε hcgc hL1 hα hτs hsB' hL hL3 hu hρcd hρ01 hρ1 hρ0 hρb
  have hc1 : 1048576 ≤ c := le_trans hc0 hc0c
  have hc0' : 0 < c := by linarith only [hc1]
  have hτ₁0 : 0 < c ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hc0' _
  have hs0 : 0 < s := by linarith only [hτ₁0, hτs]
  have hs34 : 0 < s * (1 - 3 * w / 4) := by
    have : 0 < 1 - 3 * w / 4 := by linarith only [hw1]
    positivity
  obtain ⟨haCd, haBd⟩ := hAmp (K4 := K4) (c := c) (L1 := L1) (α := α) hK4 hcAc hτD hK4τ hL1' hα2
  have hcutcd := cutL_contDiff hρcd hw0 hs0 hρ1
  obtain ⟨hacd, habd⟩ := shoulder_class_mul (n := 81) (f := cutL s ρ) (Bf := fun j => Kρ j + 1)
    (a := concreteEdgeAmpK kind K4 c L1 α) (A := A) hcutcd (fun k => by linarith only [hKρ k])
    (fun k _ t ht => cutL_bounds hs0 hw0 hKρ hρ01 hρ1 hρb k ht) haCd hA0 haBd
  have hcutz : ∀ τ, s * (1 - w) ≤ τ → cutL s ρ τ = 0 := by
    intro τ hτ
    unfold cutL
    by_cases hτs' : τ < s
    · have : ρ τ = 1 := hρ1 τ (by rw [abs_of_neg (by linarith only [hτs'])]; nlinarith only [hτ])
      simp [hτs', this]
    · simp [hτs']
  have hmain := hmac (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) (L := L) (u := u) (lam := 8 * w ^ 2)
    (A := A') (T := s * (1 - 3 * w / 4)) (Et := 0)
    (a := fun τ => ((cutL s ρ τ : ℝ) : ℂ) * concreteEdgeAmpK kind K4 c L1 α τ) (Φh := Φh)
    hK4 hε hc0c hτD hK4τ hL1' hα hu hu2 hu1 hwg0 (hwg1.trans (by norm_num)) hA'0 hs34.le le_rfl hacd habd
    (fun τ hτ hτr => by
      have hτs2 : τ ≤ s / 2 := by linarith only [hτr, h2r]
      have : cutL s ρ τ = 1 := by
        unfold cutL
        have hlt : τ < s := by linarith only [hτs2, hs0]
        have : ρ τ = 0 := hρ0 τ (by rw [abs_of_neg (by linarith only [hlt])]; linarith only [hτs2, hs0])
        simp [hlt, this]
      simp [this])
    hΦcd hΦlb hΦbd hΦeq
    (by
      have : ∫ τ in Ioi (s * (1 - 3 * w / 4)), ‖((cutL s ρ τ : ℝ) : ℂ) * concreteEdgeAmpK kind K4 c L1 α τ‖ = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ))]
        · simp
        · intro τ hτ
          have : cutL s ρ τ = 0 := hcutz τ (by have := mem_Ioi.mp hτ; nlinarith only [this, hs0, hw0])
          simp [this]
      exact this.le)
  -- the phase constant `e^{-iπ/4}`
  set E : ℂ := Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) with hE
  have hunit : ‖E‖ = 1 := by rw [hE, Complex.norm_exp]; simp
  set Pint : ℂ := ∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) * concreteEdgeAmpK kind K4 c L1 α τ *
    Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) with hPint
  have hJ : (∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
                concreteEdgeAmpK kind K4 c L1 α τ)) = E * Pint := by
    rw [hPint, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [show Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) =
      E * Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) by
      rw [hE, ← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  set M0 : ℂ := ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / (c * u)) : ℂ)) *
    (1 - ((5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ) : ℝ) : ℂ)) with hM0
  have hM0e : E * M0 = (((π ^ 2 / 12) * Real.sqrt (π / (c * u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ)) : ℝ) : ℂ) := by
    rw [hM0, hE, Complex.exp_neg]
    have hne : Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    push_cast
    field_simp
  rw [hJ, ← hM0e, ← mul_sub, norm_mul, hunit, one_mul]
  have h2 := hmain
  have e0 : (2 : ℝ) * 0 = 0 := by norm_num
  rw [e0, add_zero] at h2
  rw [← mul_assoc] at h2
  exact h2

/-- info: 'FormalResearch.SignUncertainty.macLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macLeft

end FormalResearch.SignUncertainty
