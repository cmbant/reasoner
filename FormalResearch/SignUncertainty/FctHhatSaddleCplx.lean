/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatSaddleRg
public import FormalResearch.SignUncertainty.FctHhatMacFamily
public import FormalResearch.SignUncertainty.FctHhatPhiBand
public import FormalResearch.SignUncertainty.FctHhatLine

/-!
# The `ĥ` amplitude near the saddle: the complex part (`fct:ce-band`, `fct:hhat-mac`)

`hhatZeta K4 c L₁ α t = Φ̂_c^{CE}(1 - it) · e^{iπ/4} t^{1/2} (c⁻¹ + it)^{-1/2} - 1` is the complex relative deviation of `hhatMacAmp` from the real
factor (`hhatMacAmp = t^{-1/2}(1 + ψ̂) e^{i binetPhase}(1 + ζ̂)`, see `FctHhatSaddle`).  `hhatZeta_dev` is the analogue of `zetaM_dev`: on the
saddle window `[3s/4, 5s/4]` (`0 < s ≤ 1/10`, `c s ≥ 4`) `‖ζ̂^{(j)}‖ ≤ (c⁻¹ s² + (cs)⁻¹) A_j s^{-j}`.  It is the Cauchy estimate on the circle of
radius `s/4` for the holomorphic extension `z ↦ Φ̂(1 - iz) hhatRgC c z - 1`, from `Φ̂_c(1 + w) - 1 = O(c⁻¹ |w|²)` (`fctPhiHat_band_taylorK`) and
`hhatRgC c z - 1 = O(1/(c|z|))` (`hhatRgC_sub_one`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Real ContDiff
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The complex relative deviation `ζ̂` of `hhatMacAmp` (see the module docstring). -/
noncomputable def hhatZeta (K4 c L1 α t : ℝ) : ℂ :=
  fctPhiHatAtK StripKernelChoice.ce K4 (-1) c L1 α (1 - (t : ℂ) * Complex.I) * hhatRg c t - 1

/-- The holomorphic extension of `hhatZeta`. -/
noncomputable def hhatZetaC (K4 c L1 α : ℝ) (z : ℂ) : ℂ :=
  fctPhiHatAtK StripKernelChoice.ce K4 (-1) c L1 α (1 - z * Complex.I) * hhatRgC c z - 1

lemma hhatZetaC_ofReal (K4 c L1 α : ℝ) {t : ℝ} (ht : 0 < t) :
    hhatZetaC K4 c L1 α (t : ℂ) = hhatZeta K4 c L1 α t := by
  unfold hhatZetaC hhatZeta
  rw [hhatRgC_ofReal c ht]

set_option maxHeartbeats 1600000 in
/-- **Symbol bounds of the complex relative amplitude deviation of `ĥ` on the saddle window** (see the module docstring). -/
theorem hhatZeta_dev {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4) :
    ∃ (A : ℕ → ℝ) (c₀ : ℝ), (∀ j, 0 ≤ A j) ∧ 16 ≤ c₀ ∧
      ∀ {c L1 α s : ℝ}, c₀ ≤ c → hhatAdm h K4 c L1 α → 0 < s → s ≤ 1 / 10 → 4 ≤ c * s →
        ContDiffOn ℝ ∞ (hhatZeta K4 c L1 α) (Ioo 0 (1 / 4)) ∧
        ∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4),
          ‖iteratedDeriv j (hhatZeta K4 c L1 α) t‖ ≤ (c⁻¹ * s ^ 2 + (c * s)⁻¹) * A j * (s ^ j)⁻¹ := by
  have hD := fctDescent_uncondK StripKernelChoice.ce hK4 h
  obtain ⟨M, cΦ, hM, hΦ⟩ := fctPhiHat_band_taylorK StripKernelChoice.ce hK4 hD
  refine ⟨fun j => (j.factorial : ℝ) * 4 ^ j * (4 * M + 3), max 16 cΦ, fun j => by positivity, le_max_left _ _, ?_⟩
  intro c L1 α s hc hadm hs hs10 hcs
  obtain ⟨-, rfl, rfl⟩ := hadm
  have hc16 : 16 ≤ c := (le_max_left _ _).trans hc
  have hcΦ : cΦ ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc16]
  obtain ⟨hhol, hΦ1, -, hq, -⟩ := hΦ (-1) c rfl hcΦ
  set Φ : ℂ → ℂ := fctPhiHatK StripKernelChoice.ce h (-1) c with hΦdef
  have hΦeq : ∀ z : ℂ, fctPhiHatAtK StripKernelChoice.ce K4 (-1) c (fctWarpL1K StripKernelChoice.ce h (-1) c)
      (fctWarpAlphaK StripKernelChoice.ce h (-1) c) z = Φ z := fun z => rfl
  set g : ℂ → ℂ := fun z => Φ (1 - z * Complex.I) * hhatRgC c z - 1 with hg
  set U : Set ℂ := {z : ℂ | 0 < z.re ∧ -(9 / 16) < z.im} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hmapsto : ∀ z ∈ U, (1 : ℂ) - z * Complex.I ∈ {w : ℂ | 7 / 16 < w.re} := fun z hz => by
    show (7 / 16 : ℝ) < ((1 : ℂ) - z * Complex.I).re
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero]
    linarith only [hz.2]
  have hgU : DifferentiableOn ℂ g U := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ => Φ (1 - z * Complex.I)) U :=
      hhol.comp (by fun_prop) hmapsto
    have h2 : DifferentiableOn ℂ (hhatRgC c) U := (hhatRgC_differentiableOn c).mono (fun z hz => hz.1)
    exact (h1.mul h2).sub (differentiableOn_const _)
  have hline : ∀ t : ℝ, 0 < t → hhatZeta K4 c (fctWarpL1K StripKernelChoice.ce h (-1) c) (fctWarpAlphaK StripKernelChoice.ce h (-1) c) t =
      g ((0 : ℂ) + 1 * (t : ℂ)) := fun t ht => by
    simp only [hg, zero_add, one_mul, hhatZeta]
    rw [← hhatRgC_ofReal c ht]; rfl
  refine ⟨?_, fun j t ht => ?_⟩
  · have := contDiffOn_line_ofReal hUo hgU 0 1 (S := Ioo (0 : ℝ) (1 / 4)) (fun t ht => by
      show 0 < ((0 : ℂ) + 1 * (t : ℂ)).re ∧ -(9 / 16) < ((0 : ℂ) + 1 * (t : ℂ)).im
      simp only [zero_add, one_mul, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨ht.1, by norm_num⟩)
    exact this.congr fun t ht => hline t ht.1
  · have hs4 : 0 < s / 4 := by positivity
    have ht0 : 0 < t := by linarith only [ht.1, hs]
    have hts : s / 2 ≤ t - s / 4 := by linarith only [ht.1]
    have hderiv : iteratedDeriv j (hhatZeta K4 c (fctWarpL1K StripKernelChoice.ce h (-1) c) (fctWarpAlphaK StripKernelChoice.ce h (-1) c)) t =
        iteratedDeriv j (fun τ : ℝ => g ((0 : ℂ) + 1 * (τ : ℂ))) t := by
      refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
      filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (0 : ℝ) from ht0)] with τ hτ using hline τ hτ
    rw [hderiv, iteratedDeriv_line_ofReal hUo hgU 0 1 isOpen_Ioi
      (fun τ hτ => ⟨by simpa using (show 0 < τ from hτ), by simp⟩) j (show t ∈ Ioi (0 : ℝ) from ht0)]
    simp only [one_pow, one_mul, norm_one, zero_add, one_mul]
    have hsub : closedBall (t : ℂ) (s / 4) ⊆ U := fun z hz => by
      have h1 : ‖z - t‖ ≤ s / 4 := by simpa [dist_eq_norm] using mem_closedBall.mp hz
      have h2 := abs_le.mp ((Complex.abs_re_le_norm (z - t)).trans h1)
      have h3 := abs_le.mp ((Complex.abs_im_le_norm (z - t)).trans h1)
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at h2 h3
      exact ⟨by linarith only [h2.1, hts, hs], by linarith only [h3.1, hs10]⟩
    have hball : DiffContOnCl ℂ g (ball (t : ℂ) (s / 4)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball (t : ℂ) hs4.ne']
      exact hgU.mono hsub
    set θ : ℝ := c⁻¹ * s ^ 2 + (c * s)⁻¹ with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have hC : ∀ z ∈ sphere (t : ℂ) (s / 4), ‖g z‖ ≤ (4 * M + 3) * θ := fun z hz => by
      have h1 : ‖z - t‖ = s / 4 := by simpa [dist_eq_norm] using mem_sphere.mp hz
      have h2 := abs_le.mp ((Complex.abs_re_le_norm (z - t)).trans h1.le)
      simp only [Complex.sub_re, Complex.ofReal_re] at h2
      have hzre : 0 < z.re := by linarith only [h2.1, hts, hs]
      have hzlo : s / 2 ≤ ‖z‖ := by
        have : ‖(t : ℂ)‖ - ‖z - t‖ ≤ ‖z‖ := by
          have := norm_sub_norm_le (t : ℂ) (t - z)
          rw [norm_sub_rev] at this
          simpa [sub_sub_cancel] using this
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, h1] at this
        linarith only [this, hts, ht.1]
      have hzhi : ‖z‖ ≤ 3 * s / 2 := by
        have : ‖z‖ ≤ ‖(t : ℂ)‖ + ‖z - t‖ := by
          have := norm_add_le (t : ℂ) (z - t)
          simpa using this
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, h1] at this
        linarith only [this, ht.2]
      have hcz : 2 ≤ c * ‖z‖ := by nlinarith only [hzlo, hcs, hc0]
      have hR := hhatRgC_sub_one hc0 hzre hcz
      have hRb : ‖hhatRgC c z‖ ≤ 1 + 3 / (2 * (c * ‖z‖)) := by
        calc ‖hhatRgC c z‖ = ‖(hhatRgC c z - 1) + 1‖ := by ring_nf
          _ ≤ ‖hhatRgC c z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 3 / (2 * (c * ‖z‖)) + 1 := by rw [norm_one]; linarith only [hR]
          _ = _ := by ring
      have hw : ‖-(z * Complex.I)‖ ≤ 1 / 4 := by
        rw [norm_neg, norm_mul, Complex.norm_I, mul_one]; linarith only [hzhi, hs10]
      have hΦq := hq (-(z * Complex.I)) hw
      have e : (1 : ℂ) - z * Complex.I = 1 + -(z * Complex.I) := by ring
      rw [norm_neg, norm_mul, Complex.norm_I, mul_one] at hΦq
      have hΦ' : ‖Φ (1 - z * Complex.I) - 1‖ ≤ M * c⁻¹ * ‖z‖ ^ 2 := by rw [e]; exact hΦq
      have hzpos : 0 < ‖z‖ := by linarith only [hzlo, hs]
      have hden : 3 / (2 * (c * ‖z‖)) ≤ 3 / (c * s) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hzlo, hc0]
      have hden4 : 3 / (c * s) ≤ 3 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hcs]
      have hgz : g z = (Φ (1 - z * Complex.I) - 1) * hhatRgC c z + (hhatRgC c z - 1) := by simp only [hg]; ring
      rw [hgz]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have hz2 : ‖z‖ ^ 2 ≤ (3 * s / 2) ^ 2 := pow_le_pow_left₀ hzpos.le hzhi 2
      have hMc : 0 ≤ M * c⁻¹ := by positivity
      have h5 : ‖Φ (1 - z * Complex.I) - 1‖ * ‖hhatRgC c z‖ ≤ (M * c⁻¹ * (3 * s / 2) ^ 2) * (7 / 4) := by
        refine mul_le_mul (hΦ'.trans (mul_le_mul_of_nonneg_left hz2 hMc)) ?_ (norm_nonneg _) (by positivity)
        linarith only [hRb, hden, hden4]
      have h6 : ‖hhatRgC c z - 1‖ ≤ 3 * (c * s)⁻¹ := by
        exact hR.trans (hden.trans (le_of_eq (by rw [div_eq_mul_inv])))
      have hθe : (4 * M + 3) * θ = (4 * M + 3) * (c⁻¹ * s ^ 2) + (4 * M + 3) * (c * s)⁻¹ := by rw [hθ]; ring
      have hMs : 0 ≤ M * (c⁻¹ * s ^ 2) := by positivity
      have hcs0 : 0 ≤ (c * s)⁻¹ := by positivity
      have e1 : (M * c⁻¹ * (3 * s / 2) ^ 2) * (7 / 4) = (63 / 16) * (M * (c⁻¹ * s ^ 2)) := by ring
      have h7 : 0 ≤ c⁻¹ * s ^ 2 := by positivity
      nlinarith only [h5, h6, hθe, e1, hMs, hcs0, mul_nonneg hM hcs0, h7]
    have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hs4 hball hC
    refine hcau.trans (le_of_eq ?_)
    rw [div_pow]
    have hsj : 0 < s ^ j := pow_pos hs j
    field_simp

/-- info: 'FormalResearch.SignUncertainty.hhatZeta_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatZeta_dev

end FormalResearch.SignUncertainty
