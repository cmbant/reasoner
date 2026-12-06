/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctSplittingEdgeDeriv
public import FormalResearch.SignUncertainty.FctHhatQuad

/-!
# `Φ̂_c = 1 + O(|ζ - 1|²)` near the right edge (`fct:ce-band`, "Band and Airy-window positivity of `ĥ_c`")

For `Re ζ > 7/16`, `Φ̂_c(ζ) = N_c⁻¹ (1 - C_{3/8}(ζ)) + β_c q₁(ζ)` is holomorphic (Cauchy transform and `q₁`), `Φ̂_c(1) = 1`,
`Φ̂_c'(1) = 0` (`β_c = Φ^warp_c'(1)/N_c`, `q₁(1) = 0`, `q₁'(1) = -1`), and `‖Φ̂_c''‖ ≤ M` on `3/4 ≤ Re ζ ≤ 2` (`fctCauchy_line_deriv_boundsK`
at every `σζ ∈ [3/4, 2]`, `fctQ1_deriv_bounds`).  Hence `‖Φ̂_c(1 + w) - 1‖ ≤ M ‖w‖²` for `‖w‖ ≤ 1/4`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real

open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD
namespace FormalResearch.SignUncertainty

lemma hasDerivAt_fctQ1_one : HasDerivAt fctQ1 (-1) 1 := by
  have hne : ((1 : ℂ) + 1) ≠ 0 := by norm_num
  have hn : HasDerivAt (fun z : ℂ => 16 * z ^ 3 * (1 - z)) (-16) 1 := by
    have h1 : HasDerivAt (fun z : ℂ => 16 * z ^ 3) (16 * (3 * (1 : ℂ) ^ 2)) 1 := by
      simpa using ((hasDerivAt_pow 3 (1 : ℂ)).const_mul 16)
    have h2 : HasDerivAt (fun z : ℂ => 1 - z) (-1) 1 := by simpa using (hasDerivAt_id (1 : ℂ)).const_sub 1
    have := h1.mul h2
    convert this using 1
    norm_num
  have hd : HasDerivAt (fun z : ℂ => (z + 1) ^ 4) (4 * ((1 : ℂ) + 1) ^ 3) 1 := by
    have := ((hasDerivAt_id (1 : ℂ)).add_const (1 : ℂ)).pow 4
    convert this using 1
    · ext z; simp
    · simp
  have := hn.div hd (pow_ne_zero 4 hne)
  unfold fctQ1
  convert this using 1
  norm_num

lemma fctQ1_one : fctQ1 1 = 0 := by unfold fctQ1; norm_num

theorem fctPhiHat_band_taylorK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4)
    {h : FctWarpSolveStmtK kind K4} (hD : FctDescentStmtP kind K4 (fctWarpL1K kind h) (fctWarpAlphaK kind h)) :
    ∃ M c₀ : ℝ, 0 ≤ M ∧ ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c →
      DifferentiableOn ℂ (fctPhiHatK kind h ε c) {z : ℂ | 7 / 16 < z.re} ∧ fctPhiHatK kind h ε c 1 = 1 ∧
      deriv (fctPhiHatK kind h ε c) 1 = 0 ∧
      (∀ w : ℂ, ‖w‖ ≤ 1 / 4 → ‖fctPhiHatK kind h ε c (1 + w) - 1‖ ≤ M * c⁻¹ * ‖w‖ ^ 2) ∧
      ∀ s : ℝ, ‖fctPhiHatK kind h ε c (1 - (s : ℂ) * Complex.I) - 1‖ ≤ M * c⁻¹ * s ^ 2 := by
  have hD' := hD
  obtain ⟨Cd, cd, hDd⟩ := hD'
  obtain ⟨c0s, B0, hSetup⟩ := fctSplitting_setupK kind hK4 hD
  obtain ⟨Kβ, c0b, hKβ, hNb⟩ := fct_Nc_beta_boundsK kind hK4 hD
  obtain ⟨K0, K1, K2, hK0, hK1, hK2, hCau⟩ := fctCauchy_line_deriv_bounds_unifK kind
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * K2 * (|Cd| / Real.log 2) + 4000 * Kβ, max (max c0s c0b) (max cd 1), by positivity, fun ε c hε hc => ?_⟩
  have hc0s' : c0s ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc0b' : c0b ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcd' : cd ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc1' : 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  obtain ⟨hcpos, _, hDc, _, hF, _⟩ := hSetup ε c hε hc0s'
  obtain ⟨hNc_inv, hβ_c, hβ_ub, hNlb⟩ := hNb ε c hε hc0b'
  set B : ℝ := |Cd| / Real.log 2 * c⁻¹ with hBdef
  have hB : 0 ≤ B := by positivity
  have hF38 : ∀ y : ℝ, ‖fctFintK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) (((3 / 8 : ℝ) : ℂ) + y * Complex.I)‖ ≤ B := by
    intro y
    refine (hDd ε c hε hcd' (3 / 8) y (by norm_num) (by norm_num)).trans ?_
    have hl : Real.log 2 ≤ Real.log (2 + |y|) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg y])
    have hcinv : 0 ≤ c⁻¹ := inv_nonneg.mpr hcpos.le
    rw [hBdef, div_mul_eq_mul_div, div_le_div_iff₀ (Real.log_pos (by linarith [abs_nonneg y])) hlog2]
    have h1 : Cd * c⁻¹ ≤ |Cd| * c⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self _) hcinv
    have h2 : 0 ≤ |Cd| * c⁻¹ := by positivity
    nlinarith [mul_le_mul h1 hl hlog2.le h2]
  set L1 := fctWarpL1K kind h ε c
  set α := fctWarpAlphaK kind h ε c
  set Nc := fctNcCK kind K4 ε c L1 α with hNc
  set β := fctBetaCK kind K4 ε c L1 α with hβ
  have hU : IsOpen {z : ℂ | 7 / 16 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hC_hol : DifferentiableOn ℂ (fctCauchyK kind K4 ε c L1 α (3 / 8)) {z : ℂ | 7 / 16 < z.re} :=
    fctCauchy_differentiableOnK kind hcpos hDc le_rfl (by norm_num) hF38 hU fun w hw => by
      have hw' : 7 / 16 < w.re := hw
      exact ⟨by linarith, by linarith⟩
  have hQ_hol : DifferentiableOn ℂ fctQ1 {z : ℂ | 7 / 16 < z.re} :=
    fctQ1_differentiableOn_rhp.mono fun z hz => by
      have hz' : 7 / 16 < z.re := hz
      change -1 / 2 < z.re
      linarith
  have hC_hol' : DifferentiableOn ℂ (deriv (fctCauchyK kind K4 ε c L1 α (3 / 8))) {z : ℂ | 7 / 16 < z.re} := hC_hol.deriv hU
  have hQ_hol' : DifferentiableOn ℂ (deriv fctQ1) {z : ℂ | 7 / 16 < z.re} := hQ_hol.deriv hU
  set C := fctCauchyK kind K4 ε c L1 α (3 / 8) with hCdef
  set Ψ : ℂ → ℂ := fun ζ => Nc⁻¹ - Nc⁻¹ * C ζ + β * fctQ1 ζ with hΨ
  have hΦΨ : ∀ ζ ∈ {z : ℂ | 7 / 16 < z.re}, fctPhiHatK kind h ε c ζ = Ψ ζ := fun ζ hζ => by
    have hnot : ¬ (ζ.re < 7 / 16) := by have : 7 / 16 < ζ.re := hζ; linarith
    show fctPhiHatAtK kind K4 ε c L1 α ζ = _
    unfold fctPhiHatAtK fctPhiWarpK
    simp only [hnot, ite_false]
    ring
  have hΨd : DifferentiableOn ℂ Ψ {z : ℂ | 7 / 16 < z.re} :=
    (differentiableOn_const _).sub ((differentiableOn_const _).mul hC_hol) |>.add ((differentiableOn_const _).mul hQ_hol)
  have hΦd : DifferentiableOn ℂ (fctPhiHatK kind h ε c) {z : ℂ | 7 / 16 < z.re} := hΨd.congr hΦΨ
  have hev : ∀ ζ ∈ {z : ℂ | 7 / 16 < z.re}, fctPhiHatK kind h ε c =ᶠ[𝓝 ζ] Ψ := fun ζ hζ => by
    filter_upwards [hU.mem_nhds hζ] with z hz using hΦΨ z hz
  have hΨ1 : ∀ ζ ∈ {z : ℂ | 7 / 16 < z.re}, deriv Ψ ζ = -(Nc⁻¹ * deriv C ζ) + β * deriv fctQ1 ζ := fun ζ hζ => by
    have h1 := (hC_hol.differentiableAt (hU.mem_nhds hζ)).hasDerivAt
    have h2 := (hQ_hol.differentiableAt (hU.mem_nhds hζ)).hasDerivAt
    exact (((hasDerivAt_const ζ Nc⁻¹).sub (h1.const_mul Nc⁻¹)).add (h2.const_mul β)).deriv.trans (by ring)
  have hΨ2 : ∀ ζ ∈ {z : ℂ | 7 / 16 < z.re}, deriv (deriv Ψ) ζ = -(Nc⁻¹ * deriv (deriv C) ζ) + β * deriv (deriv fctQ1) ζ := fun ζ hζ => by
    have heq : deriv Ψ =ᶠ[𝓝 ζ] fun z => -(Nc⁻¹ * deriv C z) + β * deriv fctQ1 z := by
      filter_upwards [hU.mem_nhds hζ] with z hz using hΨ1 z hz
    rw [heq.deriv_eq]
    have h1 := (hC_hol'.differentiableAt (hU.mem_nhds hζ)).hasDerivAt
    have h2 := (hQ_hol'.differentiableAt (hU.mem_nhds hζ)).hasDerivAt
    exact (((h1.const_mul Nc⁻¹).neg).add (h2.const_mul β)).deriv
  have hN0 : Nc ≠ 0 := by intro h0; rw [h0, norm_zero] at hNlb; linarith
  have hone : (1 : ℂ) ∈ {z : ℂ | 7 / 16 < z.re} := by change (7 / 16 : ℝ) < (1 : ℂ).re; simp; norm_num
  have hΦ1 : fctPhiHatK kind h ε c 1 = 1 := fctPhiHatAtK_one kind hN0
  have hW_eq : fctPhiWarpK kind K4 ε c L1 α =ᶠ[𝓝 (1 : ℂ)] fun z => 1 - C z := by
    filter_upwards [hU.mem_nhds hone] with z hz
    unfold fctPhiWarpK
    have hnot : ¬ (z.re < 7 / 16) := by have : 7 / 16 < z.re := hz; linarith
    simp only [hnot, ite_false, hCdef]
  have hdW1 : deriv (fctPhiWarpK kind K4 ε c L1 α) 1 = -deriv C 1 := by
    rw [hW_eq.deriv_eq, deriv_const_sub]
  have hΦ'1 : deriv (fctPhiHatK kind h ε c) 1 = 0 := by
    rw [(hev 1 hone).deriv_eq, hΨ1 1 hone, hasDerivAt_fctQ1_one.deriv]
    have hβ' : β = -deriv C 1 / Nc := by rw [hβ]; unfold fctBetaCK; rw [← hNc]; rw [hdW1]
    rw [hβ']
    field_simp
    ring
  have hsec : ∀ ζ : ℂ, 3 / 4 ≤ ζ.re → ζ.re ≤ 2 →
      ‖deriv (deriv (fctPhiHatK kind h ε c)) ζ‖ ≤ (2 * K2 * (|Cd| / Real.log 2) + 4000 * Kβ) * c⁻¹ := by
    intro ζ h1 h2
    have hζU : ζ ∈ {z : ℂ | 7 / 16 < z.re} := by change 7 / 16 < ζ.re; linarith
    have heq : deriv (fctPhiHatK kind h ε c) =ᶠ[𝓝 ζ] deriv Ψ := by
      filter_upwards [hU.mem_nhds hζU] with z hz using (hev z hz).deriv_eq
    rw [heq.deriv_eq, hΨ2 ζ hζU]
    have hC2 := (hCau (σ := 3 / 8) (σζ := ζ.re) le_rfl (by norm_num) (by linarith) (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_of_nonneg (by linarith)]; linarith)) K4 ε c L1 α B hcpos hDc hB hF38 ζ.im
    dsimp only at hC2
    rw [Complex.re_add_im] at hC2
    have hQ2 := (fctQ1_deriv_bounds (ζ := ζ) (by linarith)).2.2
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul]
    calc ‖Nc⁻¹‖ * ‖deriv (deriv C) ζ‖ + ‖β‖ * ‖deriv (deriv fctQ1) ζ‖
        ≤ 2 * (K2 * B) + (Kβ * c⁻¹) * 4000 :=
          add_le_add (mul_le_mul hNc_inv hC2.2.2 (norm_nonneg _) (by positivity))
            (mul_le_mul hβ_c hQ2 (norm_nonneg _) (by positivity))
      _ = (2 * K2 * (|Cd| / Real.log 2) + 4000 * Kβ) * c⁻¹ := by rw [hBdef]; ring
  have hsub : closedBall (1 : ℂ) (1 / 4) ⊆ {z : ℂ | 7 / 16 < z.re} := fun z hz => by
    have h1 : ‖z - 1‖ ≤ 1 / 4 := by simpa [dist_eq_norm] using mem_closedBall.mp hz
    have h2 := Complex.abs_re_le_norm (z - 1)
    have h3 := (abs_le.mp (h2.trans h1)).1
    change 7 / 16 < z.re
    simp only [Complex.sub_re, Complex.one_re] at h3
    linarith
  refine ⟨hΦd, hΦ1, hΦ'1, fun w hw => ?_, fun s => ?_⟩
  · have hq := quad_of_second_bound hU (convex_closedBall (1 : ℂ) (1 / 4)) (mem_closedBall_self (by norm_num)) hsub hΦd
      hΦ'1 (M := (2 * K2 * (|Cd| / Real.log 2) + 4000 * Kβ) * c⁻¹) (fun z hz => by
        have h1 : ‖z - 1‖ ≤ 1 / 4 := by simpa [dist_eq_norm] using mem_closedBall.mp hz
        have h2 := Complex.abs_re_le_norm (z - 1)
        have h3 := abs_le.mp (h2.trans h1)
        simp only [Complex.sub_re, Complex.one_re] at h3
        exact hsec z (by linarith [h3.1]) (by linarith [h3.2])) (1 + w) (by simpa [dist_eq_norm] using hw)
    rw [hΦ1, add_sub_cancel_left] at hq
    exact hq
  · have hlsub : {z : ℂ | z.re = 1} ⊆ {z : ℂ | 7 / 16 < z.re} := fun z hz => by
      have : z.re = 1 := hz
      change 7 / 16 < z.re; rw [this]; norm_num
    have hlconv : Convex ℝ {z : ℂ | z.re = 1} := by
      intro x hx y hy a b _ _ hab
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
      rw [hx, hy]; linarith only [hab]
    have hq := quad_of_second_bound hU hlconv (show (1 : ℂ) ∈ {z : ℂ | z.re = 1} by simp) hlsub hΦd hΦ'1
      (M := (2 * K2 * (|Cd| / Real.log 2) + 4000 * Kβ) * c⁻¹) (fun z hz => by
        have : z.re = 1 := hz
        exact hsec z (by linarith only [this]) (by linarith only [this])) (1 - (s : ℂ) * Complex.I)
      (by simp)
    rw [hΦ1] at hq
    have e : (1 : ℂ) - (s : ℂ) * Complex.I - 1 = -((s : ℂ) * Complex.I) := by ring
    rw [e, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs] at hq
    exact hq

/-- info: 'FormalResearch.SignUncertainty.fctPhiHat_band_taylorK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctPhiHat_band_taylorK
end FormalResearch.SignUncertainty
