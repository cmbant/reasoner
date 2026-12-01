/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacLeft
public import FormalResearch.SignUncertainty.FctHhatLeftEst
public import FormalResearch.SignUncertainty.FctHhatFExp
public import FormalResearch.SignUncertainty.FctHhatMacFamily

/-!
# `ĥ` macroscopic band: the left piece (`fct:hhat-mac`)

`hhatLeft`: for the cutoff `ρL = cutL s ρ` (supported on `τ ≤ s(1 - w)`) at a saddle `s` of the CE phase (`L = R̃(s)`, `u = L - θ₁/c`), the *real part* of
the left piece `∫₀^∞ ρL(τ) e^{i(cΦ_L - π/4)} hhatMacAmp dτ` is `√π (cu)^{-1/2} e^{-u} (1 - (5π²/96) c (cu)^{-3})` up to
`C (cu)^{-1/2}(c⁻¹ + (cu)^{-2})`.  The `ĥ` analogue of `macLeft`: the same amplitude-free geometry `macLeft_geom`, with the endpoint comparison
`hhatEnd_cut_estimate_lam` (cut model, conjugate symmetry) in place of `macEnd_cut_estimate_lam`.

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
/-- **The `ĥ` left piece** (see the module docstring). -/
theorem hhatLeft {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1 / 48)
    (Kρ : ℕ → ℝ) (hKρ : ∀ j, 0 ≤ Kρ j) (KL : ℝ) :
    ∃ C sB c₀ : ℝ, 0 ≤ C ∧ 0 < sB ∧ sB ≤ 1 / 10 ∧ 1048576 ≤ c₀ ∧
      ∀ {c L1 α s L u : ℝ} {ρ : ℝ → ℝ}, hhatAdm h K4 c L1 α → c₀ ≤ c →
        |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        c ^ (-(1 / 4 : ℝ)) ≤ 2 * s → s ≤ sB → L = farRt .ce K4 (-1) c α s → 3 / 4 * physDelta c ≤ L →
        u = L - ctTheta1 (-1) / c →
        ContDiff ℝ ∞ ρ → (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) → (∀ τ, |τ - s| ≤ w * s → ρ τ = 1) →
        (∀ τ, s / 8 < |τ - s| → ρ τ = 0) → (∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) →
        |(∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
                hhatMacAmp K4 c L1 α τ)).re -
            Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ))| ≤
          C * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹)) := by
  obtain ⟨Kφ, hKφ0, sB, cg, hsB0, hsB1, hcg1, hgeo⟩ := macLeft_geom .ce K4 hK4 w hw0 hw1 Kρ hKρ KL
  obtain ⟨A, cA, hA0, hcA16, hAmp⟩ := hhatEdgeAmpFamily hK4 h 81
  obtain ⟨M, cF, hM0, hcF1, hFexp⟩ := hhatF_second_order hK4 h
  obtain ⟨C0, c0, hC0, hc0, hmac⟩ := hhatEnd_cut_estimate_lam hKφ0 hM0
  have hwg0 : 0 < 8 * w ^ 2 := by positivity
  have hwg1 : 8 * w ^ 2 ≤ 1 / 48 := by nlinarith only [hw0, hw1]
  set A' : ℝ := ((2 : ℝ) ^ 81 * ∑ j ∈ range (81 + 1), ((Kρ j + 1))) * A with hA'
  have hA'0 : 0 ≤ A' := by
    have : 0 ≤ ∑ j ∈ range (81 + 1), ((Kρ j + 1)) := Finset.sum_nonneg fun j _ => by linarith only [hKρ j]
    positivity
  refine ⟨C0 * (1 + K4) * (1 + A') * ((8 * w ^ 2) ^ 81)⁻¹, sB, max (max (max cg cA) c0) cF,
    by positivity, hsB0, hsB1, le_trans hc0 ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  intro c L1 α s L u ρ hadm hc hL1 hα hτs hsB' hL hL3 hu hρcd hρ01 hρ1 hρ0 hρb
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcgc, hcAc⟩, hc0c⟩, hcFc⟩ := hc
  obtain ⟨hτD, hK4τ, hL1', hα2, hu2, hu1, h2r, Φh, hΦcd, hΦlb, hΦbd, hΦeq⟩ :=
    hgeo (Or.inr rfl) hcgc hL1 hα hτs hsB' hL hL3 hu hρcd hρ01 hρ1 hρ0 hρb
  have hc1 : 1048576 ≤ c := le_trans hc0 hc0c
  have hc0' : 0 < c := by linarith only [hc1]
  have hτ₁0 : 0 < c ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hc0' _
  have hs0 : 0 < s := by linarith only [hτ₁0, hτs]
  have hs34 : 0 < s * (1 - 3 * w / 4) := by
    have : 0 < 1 - 3 * w / 4 := by linarith only [hw1]
    positivity
  -- the amplitude and the cutoff
  set E : ℂ := Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) with hE
  have hunit : ‖E‖ = 1 := by rw [hE, Complex.norm_exp]; simp
  obtain ⟨haCd, haBd⟩ := hAmp (K4 := K4) (c := c) (L1 := L1) (α := α) hadm hK4 hcAc hτD hK4τ hL1' hα2
  have haCd' : ContDiffOn ℝ ((81 : ℕ) : ℕ) (fun τ => E * hhatMacAmp K4 c L1 α τ) (Ioi 0) :=
    contDiffOn_const.mul haCd
  have haBd' : ∀ k ≤ 81, ∀ τ : ℝ, 0 < τ →
      ‖iteratedDeriv k (fun τ => E * hhatMacAmp K4 c L1 α τ) τ‖ ≤
        A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by
    intro k hk τ hτ
    have hcd : ContDiffAt ℝ k (hhatMacAmp K4 c L1 α) τ :=
      (haCd.contDiffAt (isOpen_Ioi.mem_nhds hτ)).of_le (by exact_mod_cast hk)
    rw [iteratedDeriv_const_mul_field E (hhatMacAmp K4 c L1 α), norm_mul, hunit, one_mul]
    exact haBd k hk τ hτ
  have hcutcd := cutL_contDiff hρcd hw0 hs0 hρ1
  obtain ⟨hacd, habd⟩ := shoulder_class_mul (n := 81) (f := cutL s ρ) (Bf := fun j => Kρ j + 1)
    (a := fun τ => E * hhatMacAmp K4 c L1 α τ) (A := A) hcutcd (fun k => by linarith only [hKρ k])
    (fun k _ t ht => cutL_bounds hs0 hw0 hKρ hρ01 hρ1 hρb k ht) haCd' hA0 haBd'
  have hcutz : ∀ τ, s * (1 - w) ≤ τ → cutL s ρ τ = 0 := by
    intro τ hτ
    unfold cutL
    by_cases hτs' : τ < s
    · have : ρ τ = 1 := hρ1 τ (by rw [abs_of_neg (by linarith only [hτs'])]; nlinarith only [hτ])
      simp [hτs', this]
    · simp [hτs']
  -- the second-order data of the edge trace
  obtain ⟨hL1eq, hαeq⟩ : L1 = fctWarpL1K .ce h (-1) c ∧ α = fctWarpAlphaK .ce h (-1) c := hadm.2
  obtain ⟨bF, hbF, hFb⟩ := hFexp hcFc
  have hc25 : c ^ (-(2 / 5 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hc1]) (by norm_num)
  have hF : ∀ τ : ℝ, 0 < τ → τ ≤ c ^ (-(2 / 5 : ℝ)) →
      ‖fctPhiHatAtK .ce K4 (-1) c L1 α (1 - (τ : ℂ) * Complex.I) - (1 + ((bF * τ ^ 2 : ℝ) : ℂ))‖ ≤ M * τ ^ 3 := by
    intro τ hτ0 hτc
    have := hFb τ (by rw [abs_of_pos hτ0]; exact hτc.trans hc25)
    rw [abs_of_pos hτ0] at this
    rw [hL1eq, hαeq]
    exact this
  have hmain := hmac (K4 := K4) (c := c) (L1 := L1) (α := α) (L := L) (u := u) (lam := 8 * w ^ 2)
    (A := A') (T := s * (1 - 3 * w / 4)) (Et := 0)
    (a := fun τ => ((cutL s ρ τ : ℝ) : ℂ) * (E * hhatMacAmp K4 c L1 α τ)) (Φh := Φh) (bF := bF)
    hK4 hc0c hτD hK4τ hα hbF hu hu2 hu1 hwg0 (hwg1.trans (by norm_num)) hA'0 hs34.le le_rfl hF hacd habd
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
      have : ∫ τ in Ioi (s * (1 - 3 * w / 4)), ‖((cutL s ρ τ : ℝ) : ℂ) * (E * hhatMacAmp K4 c L1 α τ)‖ = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ))]
        · simp
        · intro τ hτ
          have : cutL s ρ τ = 0 := hcutz τ (by have := mem_Ioi.mp hτ; nlinarith only [this, hs0, hw0])
          simp [this]
      exact this.le)
  have hJ : (∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
                hhatMacAmp K4 c L1 α τ)) =
      ∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) * (E * hhatMacAmp K4 c L1 α τ) *
        Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [show Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) =
      E * Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) by
      rw [hE, ← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  rw [hJ]
  have h2 := hmain
  rw [mul_zero, add_zero] at h2
  exact h2.trans (le_of_eq (by ring))

/-- info: 'FormalResearch.SignUncertainty.hhatLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatLeft

end FormalResearch.SignUncertainty
