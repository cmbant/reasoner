/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctSplittingWarpK
public import FormalResearch.SignUncertainty.FctSplittingConj

/-!
# Real symmetry of `F_±`, `Φ^warp_c`, `Φ̂_c`, for the kernel `kind`

Kind-generic forms (`[KernelBandFacts kind]`) of the star lemmas of `FctSplittingConj`; the star lemmas are unchanged.  Class: proved.
-/
@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty
/-- **`F_±` are real-symmetric**: `fctCauchy σ ζ̄ = conj (fctCauchy σ ζ)` for `0 ≤ σ < 1` (substitution `y ↦ -y`; `F(σ - iy) = conj F(σ + iy)`). -/
lemma fctCauchy_conjK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 ε c L1 α σ : ℝ}
    (hD : ∀ ζ ∈ closedStrip, fctDcompAtK kind K4 c α (starRingEnd ℂ ζ) = starRingEnd ℂ (fctDcompAtK kind K4 c α ζ))
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (ζ : ℂ) :
    fctCauchyK kind K4 ε c L1 α σ (starRingEnd ℂ ζ) = starRingEnd ℂ (fctCauchyK kind K4 ε c L1 α σ ζ) := by
  unfold fctCauchyK
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  rw [← integral_conj, ← integral_neg_eq_self (fun y : ℝ => fctCauchyIntegrandK kind K4 ε c L1 α σ (starRingEnd ℂ ζ) y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hl : (σ : ℂ) + ((-y : ℝ) : ℂ) * Complex.I = starRingEnd ℂ ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    simp [map_add, map_mul]
  simp only [fctCauchyIntegrandK]
  have hF := fctFintK_conj kind (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) hD (fun ζ hζ => KernelBandFacts.conj ε hζ) (ζ := (σ : ℂ) + (y : ℂ) * Complex.I)
    (by simpa using hσ0) (by simpa using hσ1)
  rw [hl, hF, fctKsp_conj]
  simp only [map_div₀, map_mul, map_sub]


/-- **`Φ^warp_c` is real-symmetric** on `{Re ζ ≥ 0}`. -/
lemma fctPhiWarp_conjK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 ε c L1 α : ℝ}
    (hD : ∀ ζ ∈ closedStrip, fctDcompAtK kind K4 c α (starRingEnd ℂ ζ) = starRingEnd ℂ (fctDcompAtK kind K4 c α ζ))
    {ζ : ℂ} (h0 : 0 ≤ ζ.re) :
    fctPhiWarpK kind K4 ε c L1 α (starRingEnd ℂ ζ) = starRingEnd ℂ (fctPhiWarpK kind K4 ε c L1 α ζ) := by
  unfold fctPhiWarpK
  simp only [Complex.conj_re]
  split_ifs with h
  · have hF := fctFintK_conj kind (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) hD (fun ζ hζ => KernelBandFacts.conj ε hζ) h0 (by linarith)
    have hF' : fctPhiCK kind K4 ε c L1 α (starRingEnd ℂ ζ) = starRingEnd ℂ (fctPhiCK kind K4 ε c L1 α ζ) := by
      rw [fctPhiC_eqK kind, fctPhiC_eqK kind, map_add, map_one, hF]
    rw [map_sub, hF', fctCauchy_conjK kind hD (by norm_num) (by norm_num)]
  · rw [map_sub, map_one, fctCauchy_conjK kind hD (by norm_num) (by norm_num)]

/-- **`Φ̂_c` is real-symmetric** on `{Re ζ ≥ 0}` (`N_c = Φ^warp_c(1)` and `β_c = Φ^warp_c'(1)/N_c` are real). -/
theorem fctPhiHatAt_conjK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 ε c L1 α B : ℝ} (hc : 0 < c) (hDh : DifferentiableOn ℂ (fctDcompAtK kind K4 c α) strip)
    (hDc : ContinuousOn (fctDcompAtK kind K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAtK kind K4 c α ζ‖ ≤ B)
    (hF : ∀ σ y : ℝ, 3 / 8 ≤ σ → σ ≤ 7 / 16 → ‖fctFintK kind K4 ε c L1 α ((σ : ℂ) + y * Complex.I)‖ ≤ B)
    (hD : ∀ ζ ∈ closedStrip, fctDcompAtK kind K4 c α (starRingEnd ℂ ζ) = starRingEnd ℂ (fctDcompAtK kind K4 c α ζ))
    {ζ : ℂ} (h0 : 0 ≤ ζ.re) :
    fctPhiHatAtK kind K4 ε c L1 α (starRingEnd ℂ ζ) = starRingEnd ℂ (fctPhiHatAtK kind K4 ε c L1 α ζ) := by
  have hNc : starRingEnd ℂ (fctNcCK kind K4 ε c L1 α) = fctNcCK kind K4 ε c L1 α := by
    unfold fctNcCK
    have := fctPhiWarp_conjK kind (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) hD (ζ := 1) (by simp)
    simpa using this.symm
  have hreal : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 1 → (fctPhiWarpK kind K4 ε c L1 α x).im = 0 := by
    intro x hx1 hx2
    have := fctPhiWarp_conjK kind (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) hD (ζ := (x : ℂ)) (by simp; linarith)
    rw [Complex.conj_ofReal] at this
    exact Complex.conj_eq_iff_im.mp this.symm
  have hdiff : DifferentiableAt ℂ (fctPhiWarpK kind K4 ε c L1 α) 1 :=
    (fctPhiWarp_differentiableOnK kind hc hDh hDc hDb hF).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
  have hβ : starRingEnd ℂ (fctBetaCK kind K4 ε c L1 α) = fctBetaCK kind K4 ε c L1 α := by
    unfold fctBetaCK
    rw [map_div₀, hNc, deriv_conj_of_real_on hdiff hreal]
  unfold fctPhiHatAtK
  rw [map_add, map_mul, map_div₀, hNc, hβ, fctPhiWarp_conjK kind hD h0]
  congr 2
  unfold fctQ1
  simp only [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat]


/-- **`fct:splitting` (2), real symmetry** (from the descent bound): for `ε = ±1`, `c ≥ c₀`, `Φ̂_c(ζ̄) = conj Φ̂_c(ζ)` on `S̄` (the `conj` clause of `SplittingData`). -/
theorem fctPhiHat_conjK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4) {h : FctWarpSolveStmtK kind K4} (hD : FctDescentStmtP kind K4 (fctWarpL1K kind h) (fctWarpAlphaK kind h)) :
    ∃ c₀ : ℝ, ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c → ∀ ζ ∈ closedStrip,
      fctPhiHatK kind h ε c (starRingEnd ℂ ζ) = starRingEnd ℂ (fctPhiHatK kind h ε c ζ) := by
  obtain ⟨c₀, B, hB⟩ := fctSplitting_setupK kind hK4 hD
  refine ⟨c₀, fun ε c hε hc ζ hζ => ?_⟩
  obtain ⟨hc0, hDh, hDc, hDb, hF, hDconj⟩ := hB ε c hε hc
  exact fctPhiHatAt_conjK kind hc0 hDh hDc hDb hF hDconj hζ.1

/-- info: 'FormalResearch.SignUncertainty.fctPhiHat_conjK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctPhiHat_conjK



end FormalResearch.SignUncertainty
