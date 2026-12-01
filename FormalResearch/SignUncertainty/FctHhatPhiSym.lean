/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctSplittingEdgeDeriv
public import Mathlib.Analysis.Complex.Liouville
public import FormalResearch.SignUncertainty.FctHhatLine

/-!
# All-order edge-derivative bounds of `Φ̂_c^{CE}` (`fct:splitting` (2), `(fct:Eminus-edge)`; `fct:ce-band`)

`fctPhiHat_strip_boundK`: on the strip `3/4 ≤ Re ζ ≤ 2`, `Φ̂_c = N_c⁻¹ (1 - C_{3/8}) + β_c q₁` is holomorphic and
`‖Φ̂_c(ζ)‖ ≤ M (1 + |Im ζ|)` (Cauchy-transform bound `fctCauchy_line_deriv_boundsK` at order `0`, `N_c⁻¹ ≤ 2`, `β_c ≤ K_β`, `q₁` bounded),
uniformly in `c ≥ c₀`.  `fctPhiHat_edge_symbolK`: Cauchy's estimate on the discs of radius `1/8` about `1 - iτ` gives, for **every**
order `n`, `‖∂_τ^n [Φ̂_c(1 - iτ)]‖ ≤ n! 8^n M (2 + |τ|)` (the line bound grows linearly, which is harmless against the factor
`cosh⁻²(πτ/2)` of the combined amplitude).  This replaces the `C²` envelope `fctPhiHat_edge_env2K` where all orders are needed
(the symbol bound of `fct:edge-ibp` (2)).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD
namespace FormalResearch.SignUncertainty

/-- **Strip bound for `Φ̂_c`**: holomorphic on `Re ζ > 7/16` and `‖Φ̂_c(ζ)‖ ≤ M (1 + |Im ζ|)` on `3/4 ≤ Re ζ ≤ 2`, uniformly in `c ≥ c₀`. -/
theorem fctPhiHat_strip_boundK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4)
    {h : FctWarpSolveStmtK kind K4} (hD : FctDescentStmtP kind K4 (fctWarpL1K kind h) (fctWarpAlphaK kind h)) :
    ∃ M c₀ : ℝ, 0 ≤ M ∧ ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c →
      DifferentiableOn ℂ (fctPhiHatK kind h ε c) {z : ℂ | 7 / 16 < z.re} ∧
      ∀ ζ : ℂ, 3 / 4 ≤ ζ.re → ζ.re ≤ 2 → ‖fctPhiHatK kind h ε c ζ‖ ≤ M * (1 + |ζ.im|) := by
  obtain ⟨c0s, B, hSetup⟩ := fctSplitting_setupK kind hK4 hD
  obtain ⟨Kβ, c0b, hKβ, hNb⟩ := fct_Nc_beta_boundsK kind hK4 hD
  obtain ⟨K0, K1, K2, hK0, hK1, hK2, hCau⟩ := fctCauchy_line_deriv_bounds_unifK kind
  refine ⟨2 + 2 * K0 * |B| + 4000 * Kβ, max c0s c0b, by positivity, fun ε c hε hc => ?_⟩
  obtain ⟨hcpos, _, hDc, _, hF, _⟩ := hSetup ε c hε ((le_max_left _ _).trans hc)
  obtain ⟨hNc_inv, _, hβ_ub, hNlb⟩ := hNb ε c hε ((le_max_right _ _).trans hc)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hF (3 / 8) 0 le_rfl (by norm_num))
  have hF38 : ∀ y : ℝ, ‖fctFintK kind K4 ε c (fctWarpL1K kind h ε c) (fctWarpAlphaK kind h ε c) (((3 / 8 : ℝ) : ℂ) + y * Complex.I)‖ ≤ B :=
    fun y => hF (3 / 8) y le_rfl (by norm_num)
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
  set C := fctCauchyK kind K4 ε c L1 α (3 / 8) with hCdef
  have hΦΨ : ∀ ζ ∈ {z : ℂ | 7 / 16 < z.re}, fctPhiHatK kind h ε c ζ = Nc⁻¹ - Nc⁻¹ * C ζ + β * fctQ1 ζ := fun ζ hζ => by
    have hnot : ¬ (ζ.re < 7 / 16) := by have : 7 / 16 < ζ.re := hζ; linarith
    show fctPhiHatAtK kind K4 ε c L1 α ζ = _
    unfold fctPhiHatAtK fctPhiWarpK
    simp only [hnot, ite_false]
    ring
  have hΨd : DifferentiableOn ℂ (fun ζ => Nc⁻¹ - Nc⁻¹ * C ζ + β * fctQ1 ζ) {z : ℂ | 7 / 16 < z.re} :=
    (differentiableOn_const _).sub ((differentiableOn_const _).mul hC_hol) |>.add ((differentiableOn_const _).mul hQ_hol)
  refine ⟨hΨd.congr hΦΨ, fun ζ h1 h2 => ?_⟩
  have hζU : ζ ∈ {z : ℂ | 7 / 16 < z.re} := by change 7 / 16 < ζ.re; linarith
  rw [hΦΨ ζ hζU]
  have hC0 := (hCau (σ := 3 / 8) (σζ := ζ.re) le_rfl (by norm_num) (by linarith)
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_of_nonneg (by linarith)]; linarith))
    K4 ε c L1 α B hcpos hDc hB hF38 ζ.im
  dsimp only at hC0
  rw [Complex.re_add_im] at hC0
  have hQ0 := (fctQ1_deriv_bounds (ζ := ζ) (by linarith)).1
  have hBa : B ≤ |B| := le_abs_self B
  have hNinv : ‖Nc⁻¹‖ ≤ 2 := hNc_inv
  have hCn : ‖C ζ‖ ≤ K0 * B * (1 + |ζ.im|) := hC0.1
  have hy : 0 ≤ 1 + |ζ.im| := by positivity
  calc ‖Nc⁻¹ - Nc⁻¹ * C ζ + β * fctQ1 ζ‖ ≤ ‖Nc⁻¹‖ + ‖Nc⁻¹‖ * ‖C ζ‖ + ‖β‖ * ‖fctQ1 ζ‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by rw [norm_mul])) (by rw [norm_mul]))
    _ ≤ 2 + 2 * (K0 * B * (1 + |ζ.im|)) + Kβ * 4000 := by
        refine add_le_add (add_le_add hNinv (mul_le_mul hNinv hCn (norm_nonneg _) (by norm_num)))
          (mul_le_mul hβ_ub hQ0 (norm_nonneg _) hKβ)
    _ ≤ (2 + 2 * K0 * |B| + 4000 * Kβ) * (1 + |ζ.im|) := by
        have h1 : 2 * (K0 * B * (1 + |ζ.im|)) ≤ 2 * K0 * |B| * (1 + |ζ.im|) := by
          have := mul_le_mul_of_nonneg_left hBa (by positivity : (0 : ℝ) ≤ 2 * K0)
          nlinarith only [mul_le_mul_of_nonneg_right this hy]
        have h2 : (2 : ℝ) ≤ 2 * (1 + |ζ.im|) := by nlinarith only [abs_nonneg ζ.im]
        have h3 : Kβ * 4000 ≤ 4000 * Kβ * (1 + |ζ.im|) := by nlinarith only [mul_nonneg hKβ (abs_nonneg ζ.im)]
        nlinarith only [h1, h2, h3]

/-- **All-order edge-derivative bound of `Φ̂_c^{(kind)}(1 - iτ)`** (`(fct:Eminus-edge)`, linear envelope): for `c ≥ c₀` the trace
`τ ↦ Φ̂_c(1 - iτ)` is `C^∞` and `‖∂_τ^n Φ̂_c(1 - iτ)‖ ≤ n! 8^n M (2 + |τ|)` for every `n`, uniformly in `c`. -/
theorem fctPhiHat_edge_symbolK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4)
    {h : FctWarpSolveStmtK kind K4} (hD : FctDescentStmtP kind K4 (fctWarpL1K kind h) (fctWarpAlphaK kind h)) :
    ∃ M c₀ : ℝ, 0 ≤ M ∧ ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c →
      ContDiff ℝ ∞ (fun t : ℝ => fctPhiHatK kind h ε c (1 - (t : ℂ) * Complex.I)) ∧
      ∀ (n : ℕ) (τ : ℝ), ‖iteratedDeriv n (fun t : ℝ => fctPhiHatK kind h ε c (1 - (t : ℂ) * Complex.I)) τ‖ ≤
        n.factorial * 8 ^ n * M * (2 + |τ|) := by
  obtain ⟨M, c₀, hM, hb⟩ := fctPhiHat_strip_boundK kind hK4 hD
  refine ⟨M, c₀, hM, fun ε c hε hc => ?_⟩
  obtain ⟨hhol, hbd⟩ := hb ε c hε hc
  have hU : IsOpen {z : ℂ | 7 / 16 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : ∀ t : ℝ, (1 : ℂ) + (-Complex.I) * (t : ℂ) ∈ {z : ℂ | 7 / 16 < z.re} := fun t => by
    show (7 / 16 : ℝ) < ((1 : ℂ) + (-Complex.I) * (t : ℂ)).re
    simp; norm_num
  have hline : ∀ t : ℝ, (fun s : ℝ => fctPhiHatK kind h ε c (1 - (s : ℂ) * Complex.I)) t =
      (fun s : ℝ => fctPhiHatK kind h ε c ((1 : ℂ) + (-Complex.I) * (s : ℂ))) t := fun t => by
    simp only; congr 1; ring
  have hfun : (fun s : ℝ => fctPhiHatK kind h ε c (1 - (s : ℂ) * Complex.I)) =
      fun s : ℝ => fctPhiHatK kind h ε c ((1 : ℂ) + (-Complex.I) * (s : ℂ)) := funext hline
  rw [hfun]
  refine ⟨contDiffOn_univ.mp (contDiffOn_line_ofReal hU hhol _ _ (S := univ) (fun t _ => hmem t)), fun n τ => ?_⟩
  rw [iteratedDeriv_line_ofReal hU hhol _ _ isOpen_univ (fun t _ => hmem t) n (mem_univ τ), norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  set z0 : ℂ := (1 : ℂ) + (-Complex.I) * (τ : ℂ) with hz0
  have hclosed : closedBall z0 (1 / 8) ⊆ {z : ℂ | 7 / 16 < z.re} := fun z hz => by
    have h1 : ‖z - z0‖ ≤ 1 / 8 := by simpa [dist_eq_norm] using mem_closedBall.mp hz
    have h2 := (abs_le.mp ((Complex.abs_re_le_norm (z - z0)).trans h1)).1
    have h3 : z0.re = 1 := by simp [hz0]
    have h4 : (z - z0).re = z.re - 1 := by simp [h3]
    change 7 / 16 < z.re
    linarith
  have hball : DiffContOnCl ℂ (fctPhiHatK kind h ε c) (ball z0 (1 / 8)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z0 (by norm_num)]
    exact hhol.mono hclosed
  have hC : ∀ z ∈ sphere z0 (1 / 8), ‖fctPhiHatK kind h ε c z‖ ≤ M * (2 + |τ|) := fun z hz => by
    have h1 : ‖z - z0‖ = 1 / 8 := by simpa [dist_eq_norm] using mem_sphere.mp hz
    have h2 := abs_le.mp ((Complex.abs_re_le_norm (z - z0)).trans h1.le)
    have h2' := abs_le.mp ((Complex.abs_im_le_norm (z - z0)).trans h1.le)
    have h3 : z0.re = 1 := by simp [hz0]
    have h3' : z0.im = -τ := by simp [hz0]
    have h4 : (z - z0).re = z.re - 1 := by simp [h3]
    have h4' : (z - z0).im = z.im + τ := by simp [h3']
    have hz1 : 3 / 4 ≤ z.re := by linarith
    have hz2 : z.re ≤ 2 := by linarith
    have hb1 := hbd z hz1 hz2
    have him : |z.im| ≤ |τ| + 1 / 8 := by
      rw [abs_le]
      constructor <;> cases abs_cases τ <;> linarith
    calc ‖fctPhiHatK kind h ε c z‖ ≤ M * (1 + |z.im|) := hb1
      _ ≤ M * (2 + |τ|) := mul_le_mul_of_nonneg_left (by linarith) hM
  have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num : (0 : ℝ) < 1 / 8) hball hC
  refine hcau.trans (le_of_eq ?_)
  rw [div_pow, one_pow]
  field_simp

/-- info: 'FormalResearch.SignUncertainty.fctPhiHat_edge_symbolK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fctPhiHat_edge_symbolK

end FormalResearch.SignUncertainty
