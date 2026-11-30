/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacAmpG
public import FormalResearch.SignUncertainty.FctWarpMacSaddleInt
public import FormalResearch.SignUncertainty.FctWarpMacCutProps

/-!
# Macroscopic band `fct:warp-asymp` (3): the normalised saddle integral (cubic regime)

`saddle_normalised` combines `phaseOfF_props`, `ampG_props` and `saddle_cubic`: for the normalised phase `p = phaseOfF F` (deviation `F`
of the dispersion from the quadratic model, `F(1) = 0`, `|F^{(j)}| ≤ δ_F K_j` on `win0`) and the normalised amplitude `G`
(`G(1) = 1`, `|G^{(j)} - (y^{-1/2})^{(j)}| ≤ δ_G K'_j` on `win0`), with `δ = δ_F + δ_G` small:

`|∫ (saddleCut w χ p) (G + om W) e^{iμ p}| ≤ √(2π/μ) (1 - 5/(2μ²) + K δ/μ² + K'/μ⁴ + K'' om/μ)`  for `μ ≥ μ₀`,

where `om W` is a complex perturbation of the real amplitude (`W(1) = 0`, real and imaginary parts symbols on `win0`): it has no
first-order main term, only the first-order Morse remainder.  This is how the small phase of the edge amplitude
(`Im binetDiff`, `arg(1 - L₁ φ_kill/m)`) is absorbed without changing the saddle.

with `w, χ, K, K', μ₀` depending only on the sequences `K, K'` (not on `F, G, μ`).  This is the saddle-zone input of
`fct:warp-asymp` (3): `μ = (4√3/π) c u^{3/2}` gives the paper's `γ(u) = 1 - 5π²c⁻²u⁻³/96` for the saddle modulus (`fct:PQ-id`), with the
error `δ μ⁻² ≲ c⁻² u⁻²` from `δ = O(u)`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Finset
open scoped ContDiff Nat Real

namespace FormalResearch.SignUncertainty.FctSym

/-- **The normalised saddle integral** (see the module docstring). -/
theorem saddle_normalised (Kf Kg Kw : ℕ → ℝ) (hKf : ∀ j, 0 ≤ Kf j) (hKg : ∀ j, 0 ≤ Kg j) :
    ∃ (w : ℝ) (χ : ℝ → ℝ) (K K' K'' μ₀ Λ : ℝ), 0 < w ∧ 0 ≤ K ∧ 0 ≤ K' ∧ 0 ≤ K'' ∧ 1 ≤ μ₀ ∧ 1 ≤ Λ ∧
      ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, w / 4 < |x| → χ x = 0) ∧ (∀ x, |x| ≤ w / 8 → χ x = 1) ∧
      w ≤ 1 / 4 ∧
      (∃ Kρ : ℕ → ℝ, (∀ j, 0 ≤ Kρ j) ∧ ∀ {F : ℝ → ℝ} {δ : ℝ}, ContDiff ℝ ∞ F → F 1 = 0 → 0 ≤ δ → δ ≤ 1 →
        δ * Kf 1 ≤ 1 / 2 → (∀ j : ℕ, ∀ y ∈ win0, |iteratedDeriv j F y| ≤ δ * Kf j) →
        ContDiff ℝ ∞ (saddleCut w χ (phaseOfF F)) ∧
        (∀ y, 0 ≤ saddleCut w χ (phaseOfF F) y ∧ saddleCut w χ (phaseOfF F) y ≤ 1) ∧
        (∀ y, w / 2 < |y - 1| → saddleCut w χ (phaseOfF F) y = 0) ∧
        (∀ y, |y - 1| ≤ w / 12 → saddleCut w χ (phaseOfF F) y = 1) ∧
        ∀ j : ℕ, ∀ y ∈ win0, |iteratedDeriv j (saddleCut w χ (phaseOfF F)) y| ≤ Kρ j) ∧
      ∀ {F G : ℝ → ℝ} {W : ℝ → ℂ} {δF δG om μ : ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → F 1 = 0 → G 1 = 1 →
        0 ≤ δF → 0 ≤ δG → 0 ≤ om → (δF + δG) * Λ ≤ 1 → δF * Kf 1 ≤ 1 / 2 →
        SymW win0 (fun _ => (1 : ℝ)) Kw (fun y => (W y).re) → SymW win0 (fun _ => (1 : ℝ)) Kw (fun y => (W y).im) →
        W 1 = 0 →
        (∀ j : ℕ, ∀ y ∈ win0, |iteratedDeriv j F y| ≤ δF * Kf j) →
        (∀ j : ℕ, ∀ y ∈ win0,
          |iteratedDeriv j G y - iteratedDeriv j (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) y| ≤ δG * Kg j) →
        μ₀ ≤ μ →
        ‖∫ y : ℝ, ((saddleCut w χ (phaseOfF F) y : ℝ) : ℂ) * (((G y : ℝ) : ℂ) + (om : ℂ) * W y) *
            Complex.exp (Complex.I * ((μ * phaseOfF F y : ℝ) : ℂ))‖ ≤
          Real.sqrt (2 * π / μ) *
            (1 - 5 / (2 * μ ^ 2) + K * (δF + δG) / μ ^ 2 + K' / μ ^ 4 + K'' * om / μ) := by
  obtain ⟨P, Kc, hP0, hKc0, hPF⟩ := phaseOfF_props Kf hKf
  obtain ⟨Kg', Kcg, hKg'0, hKcg0, hGF⟩ := ampG_props Kg hKg
  set m₁ : ℝ := 2 / 5 with hm₁
  have hm₁0 : 0 < m₁ := by norm_num
  set w : ℝ := chartW P m₁ with hw
  have hw0 : 0 < w := chartW_pos P m₁
  let bump : ContDiffBump (0 : ℝ) := ⟨w / 8, w / 4, by positivity, by linarith⟩
  set χ : ℝ → ℝ := fun x => bump x with hχ
  have hχcd : ContDiff ℝ ∞ χ := bump.contDiff
  have hχs : tsupport χ ⊆ Ioo (-(w / 2)) (w / 2) := by
    show tsupport (fun x => bump x) ⊆ _
    rw [show (fun x => bump x) = ⇑bump from rfl, bump.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
    have h4 : |x| ≤ w / 4 := hx
    rw [abs_le] at h4
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have hχ1 : ∀ᶠ x in 𝓝 (0 : ℝ), χ x = 1 := by
    have hmem : Metric.closedBall (0 : ℝ) (w / 8) ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds _ (by positivity)
    filter_upwards [hmem] with x hx
    exact bump.one_of_mem_closedBall hx
  set M : ℝ := 1 + Kc + Kcg with hM
  obtain ⟨C, K, hK0, hsc⟩ := saddle_cubic w hw0 hχcd hχs hχ1 M
  obtain ⟨C1, hC1⟩ := saddle_expansion w hw0 hχcd hχs hχ1 (r := 1) le_rfl
  set S : ℝ := ∑ j ∈ Finset.range 9, chartKB P m₁ Kg' j with hS
  set μ₀ : ℝ := 1 + 8 * |S| + 8 * |C * S| with hμ₀
  set K' : ℝ := max 0 (modK S (1 / 2) (C * S)) with hK'
  have hμ₀1 : 1 ≤ μ₀ := by rw [hμ₀]; have := abs_nonneg S; have := abs_nonneg (C * S); linarith
  set K'' : ℝ := 2 * |C1| * |∑ j ∈ Finset.range 3, chartKB P m₁ Kw j| with hK''
  have hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => ⟨bump.nonneg, bump.le_one⟩
  have hχ0 : ∀ x, w / 4 < |x| → χ x = 0 := by
    intro x hx
    apply bump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero]
    show w / 4 ≤ |x|
    exact hx.le
  have hχ1' : ∀ x, |x| ≤ w / 8 → χ x = 1 := by
    intro x hx
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hx
  obtain ⟨Kρ, hKρ0, hKρ⟩ := saddleCut_props (P := P) (m₁ := m₁) (w := w) (χ := χ) hw hm₁0 hχcd hχ01 hχ0 hχ1'
  refine ⟨w, χ, K * (Kc + Kcg), K', K'', μ₀, 1 + Kc + Kcg, hw0, mul_nonneg hK0 (add_nonneg hKc0 hKcg0),
    le_max_left _ _, by positivity, hμ₀1, by linarith [hKc0, hKcg0], hχcd, hχ01, hχ0, hχ1',
    chartW_le_quarter P m₁, ⟨Kρ, hKρ0, ?_⟩, ?_⟩
  · intro F δ hF hF1 hδ0 hδ1 hδK hFb
    obtain ⟨hp_cd, hpS, hp2, -, -, hd2, -⟩ := hPF hF hF1 hδ0 hδ1 hδK hFb
    exact hKρ hp_cd hpS (fun z hz => by rw [hm₁]; exact hp2 z hz) hd2
  intro F G W δF δG om μ hF hG hF1 hG1 hδF hδG hom hδΛ hδK hWre hWim hW1 hFb hGb hμ
  have hΛ1 : 1 ≤ 1 + Kc + Kcg := by linarith [hKc0, hKcg0]
  have hsum1 : δF + δG ≤ 1 := by
    have : (δF + δG) ≤ (δF + δG) * (1 + Kc + Kcg) := le_mul_of_one_le_right (by linarith) hΛ1
    linarith only [this, hδΛ]
  obtain ⟨hp_cd, hpS, hp2, hp1, hdp1, hd2, hTc⟩ := hPF hF hF1 hδF (by linarith) hδK hFb
  obtain ⟨hGS, hGtc⟩ := hGF hG hG1 hδG (by linarith) hGb
  have hμ1 : 1 ≤ μ := le_trans hμ₀1 hμ
  set δ' : ℝ := (δF + δG) * (Kc + Kcg) with hδ'
  have hδ'1 : δ' ≤ 1 := by
    rw [hδ']
    have : (δF + δG) * (Kc + Kcg) ≤ (δF + δG) * (1 + Kc + Kcg) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith only [this, hδΛ]
  -- the smallness hypothesis
  have hsmall : S / (8 * μ ^ 2) + C * S / μ ^ 4 ≤ 1 / 4 := by
    have hμ0 : 0 < μ := by linarith
    have h2 : μ ≤ μ ^ 2 := by nlinarith
    have h4 : μ ≤ μ ^ 4 := by nlinarith [pow_le_pow_right₀ hμ1 (show 1 ≤ 4 by norm_num)]
    have hSμ : |S| / μ ≤ 1 / 8 := by
      rw [div_le_iff₀ hμ0]
      have := abs_nonneg (C * S)
      nlinarith only [hμ, hμ₀, this]
    have hCSμ : |C * S| / μ ≤ 1 / 8 := by
      rw [div_le_iff₀ hμ0]
      have := abs_nonneg S
      nlinarith only [hμ, hμ₀, this]
    have a1 : S / (8 * μ ^ 2) ≤ |S| / μ / 8 := by
      calc S / (8 * μ ^ 2) ≤ |S| / (8 * μ ^ 2) := div_le_div_of_nonneg_right (le_abs_self S) (by positivity)
        _ ≤ |S| / (8 * μ) := div_le_div_of_nonneg_left (abs_nonneg S) (by positivity) (by nlinarith)
        _ = |S| / μ / 8 := by field_simp
    have a2 : C * S / μ ^ 4 ≤ |C * S| / μ := by
      calc C * S / μ ^ 4 ≤ |C * S| / μ ^ 4 := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C * S| / μ := div_le_div_of_nonneg_left (abs_nonneg _) hμ0 h4
    linarith only [a1, a2, hSμ, hCSμ]
  have hmain := hsc (P := P) (p := phaseOfF F) (m₁ := m₁) (g := G) (Kg := Kg') (δ := δ') (μ := μ) rfl hp_cd hpS hm₁0
    (fun z hz => by rw [hm₁]; exact hp2 z hz) hp1 hdp1 hd2 hGS hG1
    (fun k hk => by
      obtain ⟨h1, h2⟩ := hTc k hk
      refine ⟨by rw [hM]; linarith only [h1, hKcg0], h2.trans ?_⟩
      rw [hδ']; nlinarith only [mul_nonneg hδF hKc0, mul_nonneg hδG hKc0, mul_nonneg hδF hKcg0, mul_nonneg hδG hKcg0])
    (fun k hk => by
      obtain ⟨h1, h2⟩ := hGtc k hk
      refine ⟨by rw [hM]; linarith only [h1, hKc0], h2.trans ?_⟩
      rw [hδ']; nlinarith only [mul_nonneg hδF hKc0, mul_nonneg hδG hKc0, mul_nonneg hδF hKcg0, mul_nonneg hδG hKcg0])
    hδ'1 hμ1 hsmall
  -- the complex perturbation
  set ρ : ℝ → ℝ := saddleCut w χ (phaseOfF F) with hρ
  set E : ℝ → ℂ := fun y => Complex.exp (Complex.I * ((μ * phaseOfF F y : ℝ) : ℂ)) with hE
  have hwsub : Icc (1 - w) (1 + w) ⊆ win0 := Icc_sub_win0 (chartW_le_quarter P m₁)
  have hint : ∀ g : ℝ → ℂ, ContinuousOn g (Icc (1 - w) (1 + w)) →
      Integrable fun y : ℝ => ((ρ y : ℝ) : ℂ) * g y * E y := fun g hg =>
    saddle_integrable w hw0 hχcd hχs (μ := μ) rfl hp_cd hpS hm₁0 (fun z hz => by rw [hm₁]; exact hp2 z hz) hg
  have hcontOf : ∀ g : ℝ → ℝ, SymW win0 (fun _ => (1 : ℝ)) Kw g → ContinuousOn (fun y => ((g y : ℝ) : ℂ)) (Icc (1 - w) (1 + w)) := by
    intro g hg
    obtain ⟨U, hU, hSU, hgU⟩ := hg.smooth
    exact Complex.continuous_ofReal.comp_continuousOn (hgU.continuousOn.mono (fun y hy => hSU (hwsub hy)))
  have hGcont : ContinuousOn (fun y => ((G y : ℝ) : ℂ)) (Icc (1 - w) (1 + w)) :=
    (Complex.continuous_ofReal.comp hG.continuous).continuousOn
  have hWre_c := hcontOf _ hWre
  have hWim_c := hcontOf _ hWim
  have hWc : ContinuousOn W (Icc (1 - w) (1 + w)) := by
    have : W = fun y => (((W y).re : ℝ) : ℂ) + (((W y).im : ℝ) : ℂ) * Complex.I := by
      funext y; exact (Complex.re_add_im (W y)).symm
    rw [this]
    exact hWre_c.add (hWim_c.mul continuousOn_const)
  have hiG := hint _ hGcont
  have hiRe := hint _ hWre_c
  have hiIm := hint _ hWim_c
  have hsplit : (∫ y : ℝ, ((ρ y : ℝ) : ℂ) * (((G y : ℝ) : ℂ) + (om : ℂ) * W y) * E y) =
      (∫ y : ℝ, ((ρ y * G y : ℝ) : ℂ) * E y) +
        (om : ℂ) * ((∫ y : ℝ, ((ρ y * (W y).re : ℝ) : ℂ) * E y) +
          Complex.I * ∫ y : ℝ, ((ρ y * (W y).im : ℝ) : ℂ) * E y) := by
    have e1 : ∀ y, ((ρ y : ℝ) : ℂ) * (((G y : ℝ) : ℂ) + (om : ℂ) * W y) * E y =
        ((ρ y * G y : ℝ) : ℂ) * E y + (om : ℂ) * (((ρ y * (W y).re : ℝ) : ℂ) * E y +
          Complex.I * (((ρ y * (W y).im : ℝ) : ℂ) * E y)) := by
      intro y
      have hW : W y = (((W y).re : ℝ) : ℂ) + (((W y).im : ℝ) : ℂ) * Complex.I := (Complex.re_add_im (W y)).symm
      conv_lhs => rw [hW]
      push_cast; ring
    simp_rw [e1]
    have i1 : Integrable fun y : ℝ => ((ρ y * G y : ℝ) : ℂ) * E y := by
      refine hiG.congr (Eventually.of_forall fun y => ?_); simp only [] ; push_cast; ring
    have i2 : Integrable fun y : ℝ => ((ρ y * (W y).re : ℝ) : ℂ) * E y := by
      refine hiRe.congr (Eventually.of_forall fun y => ?_); simp only []; push_cast; ring
    have i3 : Integrable fun y : ℝ => ((ρ y * (W y).im : ℝ) : ℂ) * E y := by
      refine hiIm.congr (Eventually.of_forall fun y => ?_); simp only []; push_cast; ring
    have i3' : Integrable fun y : ℝ => Complex.I * (((ρ y * (W y).im : ℝ) : ℂ) * E y) := i3.const_mul Complex.I
    have iP : Integrable fun y : ℝ => (om : ℂ) * (((ρ y * (W y).re : ℝ) : ℂ) * E y +
        Complex.I * (((ρ y * (W y).im : ℝ) : ℂ) * E y)) := (i2.add i3').const_mul (om : ℂ)
    rw [integral_add i1 iP, integral_const_mul, integral_add i2 i3', integral_const_mul]
  have hμ0 : 0 < μ := by linarith only [hμ1]
  -- the first-order remainder of a symbol vanishing at `1`
  have hpart : ∀ g : ℝ → ℝ, SymW win0 (fun _ => (1 : ℝ)) Kw g → g 1 = 0 →
      ‖∫ y : ℝ, ((ρ y * g y : ℝ) : ℂ) * E y‖ ≤
        Real.sqrt (2 * π / μ) * (|C1| * |∑ j ∈ Finset.range 3, chartKB P m₁ Kw j| / μ) := by
    intro g hg hg1
    obtain ⟨R, hR1, hR2⟩ := hC1 (P := P) (p := phaseOfF F) (m₁ := m₁) (g := g) (Kg := Kw) rfl hp_cd hpS hm₁0
      (fun z hz => by rw [hm₁]; exact hp2 z hz) hp1 hdp1 hd2 hg (μ := μ) hμ1
    have h0 : (∑ m ∈ Finset.range 1,
        ((((Dop (deriv (XcOf (phaseOfF F))))^[2 * m] (fun y => g y / deriv (XcOf (phaseOfF F)) y)) 1 : ℝ) : ℂ) /
          (m ! : ℂ) * (-Complex.I / (2 * μ)) ^ m) = 0 := by
      simp [hg1]
    have hE1 : (∫ y : ℝ, ((ρ y * g y : ℝ) : ℂ) * E y) =
        Complex.exp (-((π : ℂ) / 4) * Complex.I) * ((Real.sqrt (2 * π / μ) : ℝ) : ℂ) * R := by
      rw [show (∫ y : ℝ, ((ρ y * g y : ℝ) : ℂ) * E y) = _ from hR1, h0, zero_add]
    rw [hE1, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hexp : ‖Complex.exp (-((π : ℂ) / 4) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [hexp, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine hR2.trans ?_
    rw [pow_one]
    refine div_le_div_of_nonneg_right ?_ hμ0.le
    calc C1 * ∑ j ∈ Finset.range 3, chartKB P m₁ Kw j ≤ |C1 * ∑ j ∈ Finset.range 3, chartKB P m₁ Kw j| :=
          le_abs_self _
      _ = |C1| * |∑ j ∈ Finset.range 3, chartKB P m₁ Kw j| := abs_mul _ _
  have hre1 : (W 1).re = 0 := by rw [hW1]; simp
  have him1 : (W 1).im = 0 := by rw [hW1]; simp
  have hbre := hpart _ hWre hre1
  have hbim := hpart _ hWim him1
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hnorm_pert : ‖(om : ℂ) * ((∫ y : ℝ, ((ρ y * (W y).re : ℝ) : ℂ) * E y) +
        Complex.I * ∫ y : ℝ, ((ρ y * (W y).im : ℝ) : ℂ) * E y)‖ ≤
      om * (2 * (Real.sqrt (2 * π / μ) * (|C1| * |∑ j ∈ Finset.range 3, chartKB P m₁ Kw j| / μ))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hom]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hom
    rw [norm_mul, Complex.norm_I, one_mul]
    linarith only [hbre, hbim]
  have hμ4 : 0 ≤ μ ^ 4 := by positivity
  have hmk : modK S (1 / 2) (C * S) / μ ^ 4 ≤ K' / μ ^ 4 :=
    div_le_div_of_nonneg_right (le_max_right _ _) hμ4
  have hK1 : K * δ' / μ ^ 2 = K * (Kc + Kcg) * (δF + δG) / μ ^ 2 := by rw [hδ']; ring
  have hmainG : ‖∫ y : ℝ, ((ρ y * G y : ℝ) : ℂ) * E y‖ ≤ Real.sqrt (2 * π / μ) *
      (1 - 5 / (2 * μ ^ 2) + K * (Kc + Kcg) * (δF + δG) / μ ^ 2 + K' / μ ^ 4) := by
    refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [← hK1]; linarith only [hmk]
  refine (add_le_add hmainG hnorm_pert).trans (le_of_eq ?_)
  rw [hK'']
  field_simp

/-- info: 'FormalResearch.SignUncertainty.FctSym.saddle_normalised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_normalised

end FormalResearch.SignUncertainty.FctSym
