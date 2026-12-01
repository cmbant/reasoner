/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctSplittingEdgeDeriv
public import FormalResearch.SignUncertainty.FctCauchyEdgeDerivK
public import FormalResearch.SignUncertainty.FctSplittingWarpK

/-!
# `N_c`, `β_c` bounds and the right-edge derivative bounds of `Φ̂_c`, for the kernel `kind`

Kind-generic forms (`[KernelBandFacts kind]`) of the star lemmas of `FctSplittingEdgeDeriv`; the star lemmas are unchanged.  Class: proved.
-/
@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty
lemma fct_Nc_beta_boundsK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4) {h : FctWarpSolveStmtK kind K4} (hD : FctDescentStmtP kind K4 (fctWarpL1K kind h) (fctWarpAlphaK kind h)) :
    ∃ Kβ c₀ : ℝ, 0 ≤ Kβ ∧ ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c →
      ‖(fctNcCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c))⁻¹‖ ≤ 2 ∧
      ‖fctBetaCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c)‖ ≤ Kβ * c⁻¹ ∧
      ‖fctBetaCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c)‖ ≤ Kβ := by
  obtain ⟨C, c₀, hC⟩ := hD
  obtain ⟨Cz, cz, hz⟩ := fctWarpZeroK_of_solve kind h
  have hα : ∃ Kα c₀ : ℝ, ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c → |fctWarpAlphaK kind h ε c| ≤ Kα * c ^ (-(2 / 3 : ℝ)) :=
    ⟨Cz, cz, fun ε c hε hc => (hz ε c hε hc).2⟩
  obtain ⟨cD, hcD⟩ := fctDcomp_compDataK kind hK4 hα
  obtain ⟨K0, K1, _, hK0, hK1, _, hCau⟩ :=
    fctCauchy_line_deriv_boundsK kind (σ := 3 / 8) (σζ := 1) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set C' : ℝ := |C| / Real.log 2 with hC'
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC'0 : 0 ≤ C' := by positivity
  set c_cut : ℝ := max (max c₀ cD) (max 1 (2 * K0 * C' + 1))
  refine ⟨2 * K1 * C', c_cut, by positivity, fun ε c hε hc => ?_⟩
  have hc0' : c₀ ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hcD' : cD ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc1 : 1 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcbig : 2 * K0 * C' + 1 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hcpos : 0 < c := by linarith
  have hDD := hcD ε c hε hcD'
  have hB : ∀ y : ℝ, ‖fctFintK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c)
      (((3 / 8 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C' * c⁻¹ := by
    intro y
    refine (hC ε c hε hc0' (3 / 8) y (by norm_num) (by norm_num)).trans ?_
    have hl : Real.log 2 ≤ Real.log (2 + |y|) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg y])
    calc C * c⁻¹ / Real.log (2 + |y|) ≤ |C| * c⁻¹ / Real.log (2 + |y|) := by
          gcongr
          · exact (Real.log_pos (by linarith [abs_nonneg y])).le
          · exact le_abs_self C
      _ ≤ |C| * c⁻¹ / Real.log 2 := by gcongr
      _ = _ := by rw [hC']; ring
  have hline := hCau K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) (C' * c⁻¹) hcpos hDD.cont (by positivity) hB 0
  simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, abs_zero, mul_one] at hline
  have hNc_sub : ‖fctNcCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) - 1‖ ≤ K0 * (C' * c⁻¹) := by
    unfold fctNcCK fctPhiWarpK
    have hnot : ¬ ((1 : ℂ).re < 7 / 16) := by norm_num
    simp only [hnot, ite_false, show (1 - fctCauchyK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) (3 / 8) 1) - 1 =
      -fctCauchyK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) (3 / 8) 1 by ring, norm_neg]
    exact hline.1
  have hhalf : K0 * (C' * c⁻¹) ≤ 1 / 2 := by
    have : 2 * K0 * C' ≤ c := by linarith
    calc K0 * (C' * c⁻¹) = (2 * K0 * C') / (2 * c) := by ring
      _ ≤ c / (2 * c) := by gcongr
      _ = 1 / 2 := by field_simp
  have hNc_lb : 1 / 2 ≤ ‖fctNcCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (1 - fctNcCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c))
    have h1 : ‖1 - fctNcCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c)‖ ≤ 1 / 2 := by
      rw [norm_sub_rev]; exact hNc_sub.trans hhalf
    have e : (1 : ℂ) - (1 - fctNcCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c)) =
        fctNcCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) := by ring
    rw [e, norm_one] at htri
    linarith
  have hNc_inv : ‖(fctNcCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c))⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hNc_lb)
  have hW_eq : fctPhiWarpK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) =ᶠ[𝓝 (1 : ℂ)]
      fun z => 1 - fctCauchyK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) (3 / 8) z := by
    have hopen : IsOpen {z : ℂ | 7 / 16 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1mem : (1 : ℂ) ∈ {z : ℂ | 7 / 16 < z.re} := by change (7 / 16 : ℝ) < (1 : ℂ).re; simp; norm_num
    filter_upwards [hopen.mem_nhds h1mem] with z hz
    unfold fctPhiWarpK
    have hnot : ¬ (z.re < 7 / 16) := by have : 7 / 16 < z.re := hz; linarith
    simp only [hnot, ite_false]
  have hdW1 : deriv (fctPhiWarpK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c)) 1 =
      -deriv (fctCauchyK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) (3 / 8)) 1 := by
    rw [hW_eq.deriv_eq, deriv_const_sub]
  have hβ_bd : ‖fctBetaCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c)‖ ≤ (2 * K1 * C') * c⁻¹ := by
    unfold fctBetaCK
    rw [div_eq_mul_inv, norm_mul, hdW1, norm_neg]
    calc ‖deriv (fctCauchyK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) (3 / 8)) 1‖ *
          ‖(fctNcCK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c))⁻¹‖
        ≤ (K1 * (C' * c⁻¹)) * 2 := mul_le_mul hline.2.1 hNc_inv (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hc1_inv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  refine ⟨hNc_inv, hβ_bd, hβ_bd.trans (mul_le_of_le_one_right (by positivity) hc1_inv)⟩

/-- **`fct:splitting` (2), `(fct:Eminus-edge)` (`right_deriv` of `SplittingRest`)**: for large `c` and `ε = ±1`,
`τ ↦ Φ̂_c(1 - iτ)` has uniformly bounded first and second derivatives on `ℝ`. -/
theorem fctPhiHat_right_derivK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4) {h : FctWarpSolveStmtK kind K4} (hD : FctDescentStmtP kind K4 (fctWarpL1K kind h) (fctWarpAlphaK kind h)) :
    ∃ c₀ : ℝ, ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ,
        ‖deriv (fun t : ℝ => fctPhiHatK kind h ε c (1 - (t : ℂ) * Complex.I)) τ‖ ≤ M ∧
        ‖deriv (deriv (fun t : ℝ => fctPhiHatK kind h ε c (1 - (t : ℂ) * Complex.I))) τ‖ ≤ M := by
  obtain ⟨c0s, B, hSetup⟩ := fctSplitting_setupK kind hK4 hD
  obtain ⟨Kβ, c0b, hKβ, hNb⟩ := fct_Nc_beta_boundsK kind hK4 hD
  obtain ⟨_, K1, K2, _, hK1, hK2, hCau⟩ :=
    fctCauchy_line_deriv_boundsK kind (σ := 3 / 8) (σζ := 1) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max c0s c0b, fun ε c hε hc => ?_⟩
  obtain ⟨hcpos, _, hDc, _, hF, _⟩ := hSetup ε c hε ((le_max_left _ _).trans hc)
  obtain ⟨hNc_inv, _, hβ_ub⟩ := hNb ε c hε ((le_max_right _ _).trans hc)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hF (3 / 8) 0 le_rfl (by norm_num))
  have hF38 : ∀ y : ℝ, ‖fctFintK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) (((3 / 8 : ℝ) : ℂ) + y * Complex.I)‖ ≤ B :=
    fun y => hF (3 / 8) y le_rfl (by norm_num)
  set L1 := fctWarpL1K kind h ε c
  set α := fctWarpAlphaK kind h ε c
  set Nc := fctNcCK kind K4 ε c L1 α
  set β := fctBetaCK kind K4 ε c L1 α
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
  have hmem : ∀ t : ℝ, (1 : ℂ) + (t : ℂ) * (-Complex.I) ∈ {z : ℂ | 7 / 16 < z.re} := fun t => by
    change (7 / 16 : ℝ) < ((1 : ℂ) + (t : ℂ) * (-Complex.I)).re
    simp; norm_num
  have hfn_eq : ∀ t : ℝ, fctPhiHatK kind h ε c (1 - (t : ℂ) * Complex.I) =
      Nc⁻¹ - Nc⁻¹ * fctCauchyK kind K4 ε c L1 α (3 / 8) ((1 : ℂ) + (t : ℂ) * (-Complex.I)) +
        β * fctQ1 ((1 : ℂ) + (t : ℂ) * (-Complex.I)) := fun t => by
    show fctPhiHatAtK kind K4 ε c L1 α (1 - (t : ℂ) * Complex.I) = _
    unfold fctPhiHatAtK fctPhiWarpK
    have hnot : ¬ ((1 - (t : ℂ) * Complex.I).re < 7 / 16) := by simp; norm_num
    simp only [hnot, ite_false]
    rw [show (1 : ℂ) + (t : ℂ) * (-Complex.I) = 1 - (t : ℂ) * Complex.I by ring]
    ring
  refine ⟨2 * max K1 K2 * B + 4000 * Kβ, by positivity, fun τ => ?_⟩
  obtain ⟨hC_cd, hC_d1, hC_d2⟩ := trace_deriv_line hU hC_hol 1 (-Complex.I) (by simp) hmem τ
  obtain ⟨hQ_cd, hQ_d1, hQ_d2⟩ := trace_deriv_line hU hQ_hol 1 (-Complex.I) (by simp) hmem τ
  have hCau_bd := hCau K4 ε c L1 α B hcpos hDc hB hF38 (-τ)
  dsimp only at hCau_bd
  have hw0 : ((1 : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I = (1 : ℂ) + (τ : ℂ) * (-Complex.I) := by
    push_cast; ring
  rw [hw0] at hCau_bd
  have hQ_bd := fctQ1_deriv_bounds (ζ := (1 : ℂ) + (τ : ℂ) * (-Complex.I)) (by simp)
  have hd_f1 : ∀ t : ℝ, deriv (fun s : ℝ => fctPhiHatK kind h ε c (1 - (s : ℂ) * Complex.I)) t =
      -(Nc⁻¹ * deriv (fun s : ℝ => fctCauchyK kind K4 ε c L1 α (3 / 8) ((1 : ℂ) + (s : ℂ) * (-Complex.I))) t) +
        β * deriv (fun s : ℝ => fctQ1 ((1 : ℂ) + (s : ℂ) * (-Complex.I))) t := fun t => by
    rw [show (fun s : ℝ => fctPhiHatK kind h ε c (1 - (s : ℂ) * Complex.I)) = fun s : ℝ =>
        Nc⁻¹ - Nc⁻¹ * fctCauchyK kind K4 ε c L1 α (3 / 8) ((1 : ℂ) + (s : ℂ) * (-Complex.I)) +
          β * fctQ1 ((1 : ℂ) + (s : ℂ) * (-Complex.I)) from funext hfn_eq]
    have h1 : DifferentiableAt ℝ (fun s : ℝ => fctCauchyK kind K4 ε c L1 α (3 / 8) ((1 : ℂ) + (s : ℂ) * (-Complex.I))) t :=
      (hC_cd.differentiable (by norm_num)) t
    have h2 : DifferentiableAt ℝ (fun s : ℝ => fctQ1 ((1 : ℂ) + (s : ℂ) * (-Complex.I))) t :=
      (hQ_cd.differentiable (by norm_num)) t
    have ha := ((hasDerivAt_const t Nc⁻¹).sub ((h1.hasDerivAt).const_mul Nc⁻¹)).add ((h2.hasDerivAt).const_mul β)
    refine ha.deriv.trans ?_
    ring
  have hd_f2 : deriv (deriv (fun s : ℝ => fctPhiHatK kind h ε c (1 - (s : ℂ) * Complex.I))) τ =
      -(Nc⁻¹ * deriv (deriv (fun s : ℝ => fctCauchyK kind K4 ε c L1 α (3 / 8) ((1 : ℂ) + (s : ℂ) * (-Complex.I)))) τ) +
        β * deriv (deriv (fun s : ℝ => fctQ1 ((1 : ℂ) + (s : ℂ) * (-Complex.I)))) τ := by
    rw [show deriv (fun s : ℝ => fctPhiHatK kind h ε c (1 - (s : ℂ) * Complex.I)) = fun t =>
        -(Nc⁻¹ * deriv (fun s : ℝ => fctCauchyK kind K4 ε c L1 α (3 / 8) ((1 : ℂ) + (s : ℂ) * (-Complex.I))) t) +
          β * deriv (fun s : ℝ => fctQ1 ((1 : ℂ) + (s : ℂ) * (-Complex.I))) t from funext hd_f1]
    have hC1 : ContDiff ℝ 1 (deriv (fun s : ℝ => fctCauchyK kind K4 ε c L1 α (3 / 8) ((1 : ℂ) + (s : ℂ) * (-Complex.I)))) :=
      hC_cd.iterate_deriv' 1 1
    have hQ1 : ContDiff ℝ 1 (deriv (fun s : ℝ => fctQ1 ((1 : ℂ) + (s : ℂ) * (-Complex.I)))) :=
      hQ_cd.iterate_deriv' 1 1
    have h1 : DifferentiableAt ℝ
        (deriv (fun s : ℝ => fctCauchyK kind K4 ε c L1 α (3 / 8) ((1 : ℂ) + (s : ℂ) * (-Complex.I)))) τ :=
      (hC1.differentiable one_ne_zero) τ
    have h2 : DifferentiableAt ℝ (deriv (fun s : ℝ => fctQ1 ((1 : ℂ) + (s : ℂ) * (-Complex.I)))) τ :=
      (hQ1.differentiable one_ne_zero) τ
    exact (((h1.hasDerivAt.const_mul Nc⁻¹).neg).add (h2.hasDerivAt.const_mul β)).deriv
  refine ⟨?_, ?_⟩
  · rw [hd_f1 τ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, hC_d1, hQ_d1]
    calc ‖Nc⁻¹‖ * ‖deriv (fctCauchyK kind K4 ε c L1 α (3 / 8)) _‖ + ‖β‖ * ‖deriv fctQ1 _‖
        ≤ 2 * (K1 * B) + Kβ * 4000 :=
          add_le_add (mul_le_mul hNc_inv hCau_bd.2.1 (norm_nonneg _) (by positivity))
            (mul_le_mul hβ_ub hQ_bd.2.1 (norm_nonneg _) (by positivity))
      _ ≤ 2 * max K1 K2 * B + 4000 * Kβ := by
          have : K1 ≤ max K1 K2 := le_max_left _ _
          nlinarith
  · rw [hd_f2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, hC_d2, hQ_d2]
    calc ‖Nc⁻¹‖ * ‖deriv (deriv (fctCauchyK kind K4 ε c L1 α (3 / 8))) _‖ + ‖β‖ * ‖deriv (deriv fctQ1) _‖
        ≤ 2 * (K2 * B) + Kβ * 4000 :=
          add_le_add (mul_le_mul hNc_inv hCau_bd.2.2 (norm_nonneg _) (by positivity))
            (mul_le_mul hβ_ub hQ_bd.2.2 (norm_nonneg _) (by positivity))
      _ ≤ 2 * max K1 K2 * B + 4000 * Kβ := by
          have : K2 ≤ max K1 K2 := le_max_right _ _
          nlinarith

/-- info: 'FormalResearch.SignUncertainty.fctPhiHat_right_derivK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctPhiHat_right_derivK

end FormalResearch.SignUncertainty
