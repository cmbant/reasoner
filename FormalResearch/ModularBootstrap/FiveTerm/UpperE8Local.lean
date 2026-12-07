module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Defect
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Shell

/-!
# FIVE-U package E8, part 17: `E8 (iv)` reduced to an angular integral on the good circle

`wtip_local_of_circle`: for the tapered product `W = Wtip P c d` (entire), `f_* = fAiry`, a circle `|u| = R` carrying the zeros
`a_1, …, a_N` with the Hermite-Biehler ratio bounds `‖R_±‖ e ≤ 30 √π` on the respective half circles, and `A` holomorphic on `|u| < R'`, `R' > R`, with `|A| ≤ M` on `|u| = R`,

`‖∫_{-R}^R A (W - f_*) - ∑_{k ≤ N} A(a_k) W(a_k)/Ai'(a_k)²‖ ≤ (R/2) · 30 √π M · (I_+ + I_-)`

where `I_+`, `I_-` bound the angular integrals of `G(θ) = ‖W - f_*‖(R e^{iθ}) / e(R e^{iθ})` over `[0, π]`, `[π, 2π]`.
Ingredients: `airy_defect_ball_int`, `fAiry` is entire and vanishes at every Airy zero (`fAiry_differentiable`, `fAiry_at_zero`).
The remaining estimate of `E8 (iv)` is `I_± ≤ C R^{-3/2} N^{-1} log (2N)` on the good circle of `good_circle_N`.  Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology intervalIntegral
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Window

/-- `f_*(u) = Ai(u)²/(a_1 - u)` is entire (the simple pole at `a_1` is cancelled by the double zero of `Ai²`). -/
theorem fAiry_differentiable : Differentiable ℂ fAiry := by
  have hAi1 : airyAiC (airyZero 1 : ℂ) = 0 := by rw [airyAiC_ofReal, airyAi_airyZero]; simp
  have hd : Differentiable ℂ (dslope airyAiC (airyZero 1 : ℂ)) := by
    have := (differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ (airyZero 1 : ℂ)))).mpr
      differentiable_airyAiC.differentiableOn
    exact differentiableOn_univ.mp (by simpa using this)
  have hfun : fAiry = fun u => -(u - (airyZero 1 : ℂ)) * (dslope airyAiC (airyZero 1 : ℂ) u) ^ 2 := by
    funext u
    unfold fAiry
    by_cases hu : u = (airyZero 1 : ℂ)
    · rw [hu, hAi1]; simp
    · have hne : u - (airyZero 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hu
      have hne' : (airyZero 1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
      rw [dslope_of_ne _ hu, slope_def_field, hAi1, sub_zero]
      field_simp
      ring
  rw [hfun]
  fun_prop

/-- `f_*` vanishes at every Airy zero. -/
lemma fAiry_at_zero (n : ℕ) : fAiry (airyZero n : ℂ) = 0 := by
  unfold fAiry
  rw [airyAiC_ofReal, airyAi_airyZero]; simp

/-- **Generic `E8 (iv)` reduced to the circle integral**, for any entire function `W : ℂ → ℂ`. -/
theorem wtip_local_of_circle_gen {W : ℂ → ℂ} (hWd : Differentiable ℂ W) {N : ℕ} {R R' : ℝ}
    (hD : CftCircleData airyAiC (fun n => (airyZero n : ℂ)) (Finset.Icc 1 N) R) (hRR : R < R')
    (hRp : ∀ u : ℂ, ‖u‖ = R → 0 ≤ u.im → ‖(airyBiC u - I * airyAiC u) / airyAiC u‖ * airyEnv u ≤ 30 * √π)
    (hRm : ∀ u : ℂ, ‖u‖ = R → u.im ≤ 0 → ‖(airyBiC u + I * airyAiC u) / airyAiC u‖ * airyEnv u ≤ 30 * √π)
    {A : ℂ → ℂ} (hA : DifferentiableOn ℂ A (ball (0 : ℂ) R')) {M : ℝ} (hAM : ∀ u : ℂ, ‖u‖ = R → ‖A u‖ ≤ M)
    {I₁ I₂ : ℝ}
    (hg1 : IntervalIntegrable (fun θ : ℝ => ‖W (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ /
      airyEnv (circleMap 0 R θ)) volume 0 π)
    (hg2 : IntervalIntegrable (fun θ : ℝ => ‖W (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ /
      airyEnv (circleMap 0 R θ)) volume π (2 * π))
    (hI1 : ∫ θ in (0 : ℝ)..π, ‖W (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ /
      airyEnv (circleMap 0 R θ) ≤ I₁)
    (hI2 : ∫ θ in π..(2 * π), ‖W (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ /
      airyEnv (circleMap 0 R θ) ≤ I₂) :
    ‖(∫ u : ℝ in (-R)..R, A (u : ℂ) * (W (u : ℂ) - fAiry (u : ℂ))) -
        ∑ k ∈ Finset.Icc 1 N, A (airyZero k : ℂ) * ((W (airyZero k : ℂ)) / (airyAi' (airyZero k) ^ 2 : ℝ))‖ ≤
      R / 2 * (30 * √π * M * (I₁ + I₂)) := by
  have hR := hD.radius_pos
  have hf : DifferentiableOn ℂ (fun u => A u * (W u - fAiry u)) (ball (0 : ℂ) R') :=
    hA.mul ((hWd.sub fAiry_differentiable).differentiableOn)
  have hwn : ∀ θ : ℝ, ‖circleMap 0 R θ‖ = R := fun θ => by rw [norm_circleMap_zero, abs_of_pos hR]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hAM (R : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]))
  have hsqrt : 0 ≤ 30 * √π * M := by positivity
  have hG0 : ∀ θ : ℝ, 0 ≤ ‖W (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ) :=
    fun θ => div_nonneg (norm_nonneg _) (airyEnv_pos _).le
  have key : ∀ (θ : ℝ) (Ra : ℂ), ‖Ra‖ * airyEnv (circleMap 0 R θ) ≤ 30 * √π →
      ‖A (circleMap 0 R θ) * (W (circleMap 0 R θ) - fAiry (circleMap 0 R θ)) * Ra‖ ≤
        30 * √π * M * (‖W (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)) := by
    intro θ Ra hRa
    have he := airyEnv_pos (circleMap 0 R θ)
    set X := ‖W (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ with hX
    have hAn := hAM _ (hwn θ)
    rw [norm_mul, norm_mul, ← hX]
    have h1 : ‖Ra‖ ≤ 30 * √π / airyEnv (circleMap 0 R θ) := by rw [le_div_iff₀ he]; exact hRa
    calc ‖A (circleMap 0 R θ)‖ * X * ‖Ra‖ ≤ M * X * (30 * √π / airyEnv (circleMap 0 R θ)) := by
          gcongr
      _ = 30 * √π * M * (X / airyEnv (circleMap 0 R θ)) := by ring
  have hp : ∫ θ in (0 : ℝ)..π, ‖(fun u => A u * (W u - fAiry u)) (circleMap 0 R θ) *
        ((airyBiC (circleMap 0 R θ) - I * airyAiC (circleMap 0 R θ)) / airyAiC (circleMap 0 R θ))‖ ≤
      30 * √π * M * I₁ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hI1 hsqrt)
    rw [← intervalIntegral.integral_const_mul]
    by_cases hi : IntervalIntegrable (fun θ : ℝ => ‖(fun u => A u * (W u - fAiry u)) (circleMap 0 R θ) *
        ((airyBiC (circleMap 0 R θ) - I * airyAiC (circleMap 0 R θ)) / airyAiC (circleMap 0 R θ))‖) volume 0 π
    · refine intervalIntegral.integral_mono_on Real.pi_pos.le hi (hg1.const_mul _) fun θ hθ => ?_
      have him : 0 ≤ (circleMap 0 R θ).im := by
        rw [cftDef_im_circleMap]; exact mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
      exact key θ _ (hRp _ (hwn θ) him)
    · rw [intervalIntegral.integral_undef hi]
      exact intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ => mul_nonneg hsqrt (hG0 θ)
  have hm : ∫ θ in π..(2 * π), ‖(fun u => A u * (W u - fAiry u)) (circleMap 0 R θ) *
        ((airyBiC (circleMap 0 R θ) + I * airyAiC (circleMap 0 R θ)) / airyAiC (circleMap 0 R θ))‖ ≤
      30 * √π * M * I₂ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hI2 hsqrt)
    rw [← intervalIntegral.integral_const_mul]
    by_cases hi : IntervalIntegrable (fun θ : ℝ => ‖(fun u => A u * (W u - fAiry u)) (circleMap 0 R θ) *
        ((airyBiC (circleMap 0 R θ) + I * airyAiC (circleMap 0 R θ)) / airyAiC (circleMap 0 R θ))‖) volume π (2 * π)
    · refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hi (hg2.const_mul _) fun θ hθ => ?_
      have him : (circleMap 0 R θ).im ≤ 0 := by
        rw [cftDef_im_circleMap]
        have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - π) (by linarith [hθ.1]) (by linarith [hθ.2])
        rw [Real.sin_sub_pi] at h1
        nlinarith
      exact key θ _ (hRm _ (hwn θ) him)
    · rw [intervalIntegral.integral_undef hi]
      exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => mul_nonneg hsqrt (hG0 θ)
  have h := airy_defect_ball_int hD hRR hf hp hm
  rw [norm_sub_rev]
  have hsum : ∑ n ∈ Finset.Icc 1 N, (fun u => A u * (W u - fAiry u)) (airyZero n : ℂ) /
        (deriv airyAiC (airyZero n : ℂ)) ^ 2 =
      ∑ k ∈ Finset.Icc 1 N, A (airyZero k : ℂ) * ((W (airyZero k : ℂ)) / (airyAi' (airyZero k) ^ 2 : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [fAiry_at_zero, sub_zero, deriv_airyAiC_ofReal]
    push_cast
    ring
  rw [hsum] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- **`E8 (iv)` reduced to the circle integral over `D : UpperDatum`.** -/
theorem wtip_local_of_circleOf (D : OuterStrip.UpperDatum) (P : UpperParams) (c d : ℝ) {N : ℕ} {R R' : ℝ}
    (hD : CftCircleData airyAiC (fun n => (airyZero n : ℂ)) (Finset.Icc 1 N) R) (hRR : R < R')
    (hRp : ∀ u : ℂ, ‖u‖ = R → 0 ≤ u.im → ‖(airyBiC u - I * airyAiC u) / airyAiC u‖ * airyEnv u ≤ 30 * √π)
    (hRm : ∀ u : ℂ, ‖u‖ = R → u.im ≤ 0 → ‖(airyBiC u + I * airyAiC u) / airyAiC u‖ * airyEnv u ≤ 30 * √π)
    {A : ℂ → ℂ} (hA : DifferentiableOn ℂ A (ball (0 : ℂ) R')) {M : ℝ} (hAM : ∀ u : ℂ, ‖u‖ = R → ‖A u‖ ≤ M)
    {I₁ I₂ : ℝ}
    (hg1 : IntervalIntegrable (fun θ : ℝ => ‖WtipOf D P c d (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ /
      airyEnv (circleMap 0 R θ)) volume 0 π)
    (hg2 : IntervalIntegrable (fun θ : ℝ => ‖WtipOf D P c d (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ /
      airyEnv (circleMap 0 R θ)) volume π (2 * π))
    (hI1 : ∫ θ in (0 : ℝ)..π, ‖WtipOf D P c d (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ /
      airyEnv (circleMap 0 R θ) ≤ I₁)
    (hI2 : ∫ θ in π..(2 * π), ‖WtipOf D P c d (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ /
      airyEnv (circleMap 0 R θ) ≤ I₂) :
    ‖(∫ u : ℝ in (-R)..R, A (u : ℂ) * (WtipOf D P c d (u : ℂ) - fAiry (u : ℂ))) -
        ∑ k ∈ Finset.Icc 1 N, A (airyZero k : ℂ) * ((WtipOf D P c d (airyZero k : ℂ)) / (airyAi' (airyZero k) ^ 2 : ℝ))‖ ≤
      R / 2 * (30 * √π * M * (I₁ + I₂)) :=
  wtip_local_of_circle_gen
    (airyWindowProd_differentiable 1 le_rfl (airyZero 1 - d) _ _ (wtip_tail_hypOf D P c))
    hD hRR hRp hRm hA hAM hg1 hg2 hI1 hI2

/-- **`E8 (iv)` reduced to the circle integral.** -/
theorem wtip_local_of_circle (P : UpperParams) (c d : ℝ) {N : ℕ} {R R' : ℝ}
    (hD : CftCircleData airyAiC (fun n => (airyZero n : ℂ)) (Finset.Icc 1 N) R) (hRR : R < R')
    (hRp : ∀ u : ℂ, ‖u‖ = R → 0 ≤ u.im → ‖(airyBiC u - I * airyAiC u) / airyAiC u‖ * airyEnv u ≤ 30 * √π)
    (hRm : ∀ u : ℂ, ‖u‖ = R → u.im ≤ 0 → ‖(airyBiC u + I * airyAiC u) / airyAiC u‖ * airyEnv u ≤ 30 * √π)
    {A : ℂ → ℂ} (hA : DifferentiableOn ℂ A (ball (0 : ℂ) R')) {M : ℝ} (hAM : ∀ u : ℂ, ‖u‖ = R → ‖A u‖ ≤ M)
    {I₁ I₂ : ℝ}
    (hg1 : IntervalIntegrable (fun θ : ℝ => ‖Wtip P c d (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ /
      airyEnv (circleMap 0 R θ)) volume 0 π)
    (hg2 : IntervalIntegrable (fun θ : ℝ => ‖Wtip P c d (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ /
      airyEnv (circleMap 0 R θ)) volume π (2 * π))
    (hI1 : ∫ θ in (0 : ℝ)..π, ‖Wtip P c d (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ /
      airyEnv (circleMap 0 R θ) ≤ I₁)
    (hI2 : ∫ θ in π..(2 * π), ‖Wtip P c d (circleMap 0 R θ) - fAiry (circleMap 0 R θ)‖ /
      airyEnv (circleMap 0 R θ) ≤ I₂) :
    ‖(∫ u : ℝ in (-R)..R, A (u : ℂ) * (Wtip P c d (u : ℂ) - fAiry (u : ℂ))) -
        ∑ k ∈ Finset.Icc 1 N, A (airyZero k : ℂ) * ((Wtip P c d (airyZero k : ℂ)) / (airyAi' (airyZero k) ^ 2 : ℝ))‖ ≤
      R / 2 * (30 * √π * M * (I₁ + I₂)) :=
  wtip_local_of_circle_gen
    (airyWindowProd_differentiable 1 le_rfl (airyZero 1 - d) _ _ (wtip_tail_hyp P c))
    hD hRR hRp hRm hA hAM hg1 hg2 hI1 hI2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.wtip_local_of_circleOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_local_of_circleOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.wtip_local_of_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wtip_local_of_circle

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
