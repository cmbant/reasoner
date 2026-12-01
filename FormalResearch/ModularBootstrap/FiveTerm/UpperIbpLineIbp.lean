module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpFullLine
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# S7: the horizontal-line integration by parts (generic)

C11 (2), `cts:regI-vdC`, remainders.  **Proved**, generic.  With `E(s) = e^{iλ(â s + s³/3)}` (`cubE`), `E' = iλ(s² + â)E`, and an amplitude `H`
holomorphic near the rectangle `[-s₁,s₁] × [h,d]`:

`∫_{-s₁}^{s₁} (s²+â) H E (x + id) dx = (iλ)⁻¹ ([H E]_{-s₁+id}^{s₁+id} - ∫ H' E (x+id) dx)`  (`line_ibp`),

and the Cauchy deformation of the last integral to `Im s = h` plus the two vertical sides gives the bound `line_ibp_bound`
(`‖H‖, ‖H'‖ ≤ K` on the rectangle, `|E(x+iy)| = exp(-λ y (â + x² - y²/3))`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-- The cubic phase `e^{iλ(â s + s³/3)}`. -/
def cubE (lam ah : ℝ) (s : ℂ) : ℂ := Complex.exp (Complex.I * (lam : ℂ) * ((ah : ℂ) * s + s ^ 3 / 3))

lemma hasDerivAt_cubE (lam ah : ℝ) (s : ℂ) :
    HasDerivAt (cubE lam ah) (Complex.I * (lam : ℂ) * (s ^ 2 + (ah : ℂ)) * cubE lam ah s) s := by
  have h1 : HasDerivAt (fun s : ℂ => (ah : ℂ) * s + s ^ 3 / 3) ((ah : ℂ) + s ^ 2) s := by
    have := ((hasDerivAt_id s).const_mul (ah : ℂ)).add ((hasDerivAt_pow 3 s).div_const 3)
    refine this.congr_deriv ?_
    simp
  have h2 := (h1.const_mul (Complex.I * (lam : ℂ))).cexp
  unfold cubE
  convert h2 using 1
  ring

lemma norm_cubE_line (lam ah x y : ℝ) :
    ‖cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I)‖ = Real.exp (-(lam * (y * (ah + x ^ 2 - y ^ 2 / 3)))) :=
  norm_exp_cubic_line lam ah y x

lemma continuous_cubE (lam ah : ℝ) : Continuous (cubE lam ah) := by unfold cubE; fun_prop

/-- **One integration by parts on a horizontal line.**  Class: proved. -/
theorem line_ibp {lam ah s₁ y : ℝ} (hlam : 0 < lam) {H H₁ : ℂ → ℂ}
    (hH : ∀ x ∈ Icc (-s₁) s₁, HasDerivAt H (H₁ ((x : ℂ) + (y : ℂ) * Complex.I)) ((x : ℂ) + (y : ℂ) * Complex.I))
    (hH₁ : ContinuousOn (fun x : ℝ => H₁ ((x : ℂ) + (y : ℂ) * Complex.I)) (Icc (-s₁) s₁))
    (hs : -s₁ ≤ s₁) :
    ∫ x in (-s₁)..s₁, (((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (ah : ℂ)) * H ((x : ℂ) + (y : ℂ) * Complex.I) *
        cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I) =
      (Complex.I * (lam : ℂ))⁻¹ *
        ((H ((s₁ : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((s₁ : ℂ) + (y : ℂ) * Complex.I) -
            H ((-s₁ : ℝ) + (y : ℂ) * Complex.I) * cubE lam ah (((-s₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          ∫ x in (-s₁)..s₁, H₁ ((x : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  have hlamC : (Complex.I * (lam : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hlam.ne')
  have hF : ∀ x ∈ uIcc (-s₁) s₁, HasDerivAt (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * Complex.I) *
      cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I))
      (H₁ ((x : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I) +
        Complex.I * (lam : ℂ) * ((((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (ah : ℂ)) *
          H ((x : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I))) x := by
    intro x hx
    rw [uIcc_of_le hs] at hx
    have h1 : HasDerivAt (fun w : ℂ => H (w + (y : ℂ) * Complex.I)) (H₁ ((x : ℂ) + (y : ℂ) * Complex.I)) (x : ℂ) := by
      exact HasDerivAt.comp_add_const (x : ℂ) ((y : ℂ) * Complex.I) (hH x hx)
    have h2 : HasDerivAt (fun w : ℂ => cubE lam ah (w + (y : ℂ) * Complex.I))
        (Complex.I * (lam : ℂ) * (((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (ah : ℂ)) *
          cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I)) (x : ℂ) := by
      exact HasDerivAt.comp_add_const (x : ℂ) ((y : ℂ) * Complex.I) (hasDerivAt_cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I))
    have := (h1.mul h2).comp_ofReal
    refine this.congr_deriv ?_
    ring
  have hc : ContinuousOn (fun x : ℝ => H₁ ((x : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I) +
        Complex.I * (lam : ℂ) * ((((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (ah : ℂ)) *
          H ((x : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I))) (Icc (-s₁) s₁) := by
    have hHc : ContinuousOn (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * Complex.I)) (Icc (-s₁) s₁) := fun x hx =>
      ((hH x hx).continuousAt.comp (x := (x : ℝ)) (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I).continuousAt).continuousWithinAt
    have hEc : Continuous fun x : ℝ => cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I) :=
      (continuous_cubE lam ah).comp (by fun_prop)
    refine (hH₁.mul hEc.continuousOn).add (continuousOn_const.mul ?_)
    exact ((by fun_prop : Continuous fun x : ℝ => (((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (ah : ℂ))).continuousOn.mul hHc).mul hEc.continuousOn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable_of_Icc hs)
  have hi1 : IntervalIntegrable (fun x : ℝ => H₁ ((x : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I))
      volume (-s₁) s₁ := by
    refine (hH₁.mul ((continuous_cubE lam ah).comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I)).continuousOn).intervalIntegrable_of_Icc hs
  have hi2 : IntervalIntegrable (fun x : ℝ => Complex.I * (lam : ℂ) * ((((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (ah : ℂ)) *
          H ((x : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I))) volume (-s₁) s₁ := by
    have hHc : ContinuousOn (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * Complex.I)) (Icc (-s₁) s₁) := fun x hx =>
      ((hH x hx).continuousAt.comp (x := (x : ℝ)) (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I).continuousAt).continuousWithinAt
    have hEc : Continuous fun x : ℝ => cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I) :=
      (continuous_cubE lam ah).comp (by fun_prop)
    refine (continuousOn_const.mul ?_).intervalIntegrable_of_Icc hs
    exact ((by fun_prop : Continuous fun x : ℝ => (((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (ah : ℂ))).continuousOn.mul hHc).mul hEc.continuousOn
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hFTC
  have e1 : (Complex.I * (lam : ℂ)) * ∫ x in (-s₁)..s₁, (((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 + (ah : ℂ)) *
      H ((x : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I) =
      (H ((s₁ : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((s₁ : ℂ) + (y : ℂ) * Complex.I) -
            H ((-s₁ : ℝ) + (y : ℂ) * Complex.I) * cubE lam ah (((-s₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          ∫ x in (-s₁)..s₁, H₁ ((x : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I) := by
    linear_combination hFTC
  rw [← e1, ← mul_assoc, inv_mul_cancel₀ hlamC, one_mul]

/-- **Rectangle shift.**  Class: proved (Cauchy on `[-s₁,s₁] × [h,d]`). -/
theorem rect_shift {f : ℂ → ℂ} {s₁ h d : ℝ} (hs : -s₁ ≤ s₁) (hhd : h ≤ d)
    (hf : DifferentiableOn ℂ f (Icc (-s₁) s₁ ×ℂ Icc h d)) :
    ∫ x : ℝ in (-s₁)..s₁, f ((x : ℂ) + (d : ℂ) * Complex.I) =
      (∫ x : ℝ in (-s₁)..s₁, f ((x : ℂ) + (h : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in h..d, f ((s₁ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in h..d, f (((-s₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
  have hf' : DifferentiableOn ℂ f (uIcc (((-s₁ : ℝ) : ℂ) + (h : ℂ) * Complex.I).re (((s₁ : ℝ) : ℂ) + (d : ℂ) * Complex.I).re ×ℂ
      uIcc (((-s₁ : ℝ) : ℂ) + (h : ℂ) * Complex.I).im (((s₁ : ℝ) : ℂ) + (d : ℂ) * Complex.I).im) := by
    simpa [uIcc_of_le hs, uIcc_of_le hhd] using hf
  have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (((-s₁ : ℝ) : ℂ) + (h : ℂ) * Complex.I)
    (((s₁ : ℝ) : ℂ) + (d : ℂ) * Complex.I) hf'
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add, smul_eq_mul] at hh
  linear_combination -hh

/-- **The horizontal-line bound.**  Class: proved.  `H` holomorphic on an open `U ⊇ [-s₁,s₁] × [h,d]`, `‖H‖, ‖H'‖ ≤ K` there,
`μ ≤ y(â + s₁² - y²/3)` for `y ∈ [h,d]`:
`‖∫_{Im s = d} (s²+â) H E‖ ≤ λ⁻¹ K (4 e^{-λμ} + 2(d-h) e^{-λμ} + e^{-λ h(â - h²/3)} √(π/(λh)))`-ish (exact form below). -/
theorem line_ibp_bound {lam ah s₁ h d K μ : ℝ} (hlam : 0 < lam) (hs₁ : 0 < s₁) (hh : 0 < h) (hhd : h ≤ d)
    {H : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHd : DifferentiableOn ℂ H U)
    (hRU : Icc (-s₁) s₁ ×ℂ Icc h d ⊆ U)
    (hK₀ : ∀ s ∈ Icc (-s₁) s₁ ×ℂ Icc h d, ‖H s‖ ≤ K)
    (hK₁ : ∀ s ∈ Icc (-s₁) s₁ ×ℂ Icc h d, ‖deriv H s‖ ≤ K)
    (hμ : ∀ y ∈ Icc h d, μ ≤ y * (ah + s₁ ^ 2 - y ^ 2 / 3)) :
    ‖∫ x in (-s₁)..s₁, (((x : ℂ) + (d : ℂ) * Complex.I) ^ 2 + (ah : ℂ)) * H ((x : ℂ) + (d : ℂ) * Complex.I) *
        cubE lam ah ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤
      lam⁻¹ * (K * Real.exp (-(lam * μ)) * (2 + 2 * (d - h)) +
        K * Real.exp (-(lam * (h * (ah - h ^ 2 / 3)))) * Real.sqrt (π / (lam * h))) := by
  have hs : -s₁ ≤ s₁ := by linarith only [hs₁]
  have hK : 0 ≤ K := by
    have := hK₀ ((0 : ℝ) + (h : ℂ) * Complex.I) ⟨by simp [hs₁.le], by simp [hhd]⟩
    exact (norm_nonneg _).trans this
  have hline : ∀ y : ℝ, y ∈ Icc h d → ∀ x ∈ Icc (-s₁) s₁, ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Icc (-s₁) s₁ ×ℂ Icc h d := by
    intro y hy x hx
    exact ⟨by simpa using hx, by simpa using hy⟩
  have hdiff : ∀ s ∈ U, HasDerivAt H (deriv H s) s := fun s hs => (hHd.differentiableAt (hU.mem_nhds hs)).hasDerivAt
  have hDc : ContinuousOn (deriv H) U := (hHd.deriv hU).continuousOn
  have hlineCont : ∀ y : ℝ, Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I := fun y => by fun_prop
  have hmaps : ∀ y ∈ Icc h d, MapsTo (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (Icc (-s₁) s₁) U := fun y hy x hx =>
    hRU (hline y hy x hx)
  have hdy : d ∈ Icc h d := ⟨hhd, le_rfl⟩
  -- step 1: IBP on the top line
  have hI := line_ibp (lam := lam) (ah := ah) (s₁ := s₁) (y := d) hlam (H := H) (H₁ := deriv H)
    (fun x hx => hdiff _ (hmaps d hdy hx))
    (hDc.comp (hlineCont d).continuousOn (hmaps d hdy)) hs
  -- step 2: shift the integral of `H' E`
  have hfd : DifferentiableOn ℂ (fun s => deriv H s * cubE lam ah s) (Icc (-s₁) s₁ ×ℂ Icc h d) := by
    refine DifferentiableOn.mul ((hHd.deriv hU).mono hRU) ?_
    exact (Differentiable.differentiableOn (fun s => (hasDerivAt_cubE lam ah s).differentiableAt))
  have hJ := rect_shift (f := fun s => deriv H s * cubE lam ah s) hs hhd hfd
  -- norms
  have hnE : ∀ x y : ℝ, ‖cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I)‖ = Real.exp (-(lam * (y * (ah + x ^ 2 - y ^ 2 / 3)))) :=
    fun x y => norm_cubE_line lam ah x y
  have hvert : ∀ x : ℝ, x ∈ Icc (-s₁) s₁ → (x = s₁ ∨ x = -s₁) → ∀ y ∈ Icc h d,
      ‖deriv H ((x : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ K * Real.exp (-(lam * μ)) := by
    intro x hx hx' y hy
    rw [norm_mul, hnE]
    have hx2 : x ^ 2 = s₁ ^ 2 := by rcases hx' with rfl | rfl <;> ring
    refine mul_le_mul (hK₁ _ (hline y hy x hx)) ?_ (Real.exp_pos _).le hK
    refine Real.exp_le_exp.mpr ?_
    rw [hx2]
    have := hμ y hy
    nlinarith only [this, hlam]
  have hv1 : ‖∫ y : ℝ in h..d, deriv H ((s₁ : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((s₁ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      K * Real.exp (-(lam * μ)) * (d - h) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := h) (b := d)
      (f := fun y : ℝ => deriv H ((s₁ : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((s₁ : ℂ) + (y : ℂ) * Complex.I))
      (C := K * Real.exp (-(lam * μ))) (fun y hy => by
        rw [uIoc_of_le hhd] at hy
        exact hvert s₁ ⟨hs, le_rfl⟩ (Or.inl rfl) y ⟨hy.1.le, hy.2⟩)
    rwa [abs_of_nonneg (by linarith only [hhd])] at this
  have hv2 : ‖∫ y : ℝ in h..d, deriv H (((-s₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah (((-s₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      K * Real.exp (-(lam * μ)) * (d - h) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := h) (b := d)
      (f := fun y : ℝ => deriv H (((-s₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah (((-s₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      (C := K * Real.exp (-(lam * μ))) (fun y hy => by
        rw [uIoc_of_le hhd] at hy
        exact hvert (-s₁) ⟨le_rfl, hs⟩ (Or.inr rfl) y ⟨hy.1.le, hy.2⟩)
    rwa [abs_of_nonneg (by linarith only [hhd])] at this
  -- the Gaussian line
  have hhk : h ∈ Icc h d := ⟨le_rfl, hhd⟩
  have hGauss : ‖∫ x : ℝ in (-s₁)..s₁, deriv H ((x : ℂ) + (h : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤
      K * Real.exp (-(lam * (h * (ah - h ^ 2 / 3)))) * Real.sqrt (π / (lam * h)) := by
    have hlh : 0 < lam * h := mul_pos hlam hh
    refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
    set c : ℝ := K * Real.exp (-(lam * (h * (ah - h ^ 2 / 3)))) with hc
    have hpt : ∀ x ∈ Icc (-s₁) s₁, ‖deriv H ((x : ℂ) + (h : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤
        c * Real.exp (-(lam * h) * x ^ 2) := by
      intro x hx
      rw [norm_mul, hnE, hc]
      have e : Real.exp (-(lam * (h * (ah + x ^ 2 - h ^ 2 / 3)))) =
          Real.exp (-(lam * (h * (ah - h ^ 2 / 3)))) * Real.exp (-(lam * h) * x ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e]
      calc ‖deriv H ((x : ℂ) + (h : ℂ) * Complex.I)‖ *
            (Real.exp (-(lam * (h * (ah - h ^ 2 / 3)))) * Real.exp (-(lam * h) * x ^ 2))
          ≤ K * (Real.exp (-(lam * (h * (ah - h ^ 2 / 3)))) * Real.exp (-(lam * h) * x ^ 2)) :=
            mul_le_mul_of_nonneg_right (hK₁ _ (hline h hhk x hx)) (by positivity)
        _ = _ := by ring
    have hcontf : ContinuousOn (fun x : ℝ => ‖deriv H ((x : ℂ) + (h : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (h : ℂ) * Complex.I)‖)
        (Icc (-s₁) s₁) :=
      ((hDc.comp (hlineCont h).continuousOn (hmaps h hhk)).mul
        ((continuous_cubE lam ah).comp (hlineCont h)).continuousOn).norm
    have hgc : Continuous fun x : ℝ => c * Real.exp (-(lam * h) * x ^ 2) := by fun_prop
    calc ∫ x : ℝ in (-s₁)..s₁, ‖deriv H ((x : ℂ) + (h : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (h : ℂ) * Complex.I)‖
        ≤ ∫ x : ℝ in (-s₁)..s₁, c * Real.exp (-(lam * h) * x ^ 2) :=
          intervalIntegral.integral_mono_on hs (hcontf.intervalIntegrable_of_Icc hs)
            (hgc.intervalIntegrable _ _) hpt
      _ = c * ∫ x : ℝ in (-s₁)..s₁, Real.exp (-(lam * h) * x ^ 2) := intervalIntegral.integral_const_mul _ _
      _ ≤ c * ∫ x : ℝ, Real.exp (-(lam * h) * x ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [intervalIntegral.integral_of_le hs]
          exact setIntegral_le_integral (integrable_exp_neg_mul_sq hlh) (Eventually.of_forall fun x => (Real.exp_pos _).le)
      _ = c * Real.sqrt (π / (lam * h)) := by rw [integral_gaussian]
  -- assembly
  have hnorm_inv : ‖(Complex.I * (lam : ℂ))⁻¹‖ = lam⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  have hEtop : ∀ x : ℝ, (x = s₁ ∨ x = -s₁) → ‖H ((x : ℂ) + (d : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤
      K * Real.exp (-(lam * μ)) := by
    intro x hx'
    have hx : x ∈ Icc (-s₁) s₁ := by rcases hx' with rfl | rfl <;> exact ⟨by linarith only [hs₁], by linarith only [hs₁]⟩
    rw [norm_mul, hnE]
    have hx2 : x ^ 2 = s₁ ^ 2 := by rcases hx' with rfl | rfl <;> ring
    refine mul_le_mul (hK₀ _ (hline d hdy x hx)) ?_ (Real.exp_pos _).le hK
    refine Real.exp_le_exp.mpr ?_
    rw [hx2]
    have := hμ d hdy
    nlinarith only [this, hlam]
  rw [hI, norm_mul, hnorm_inv]
  have hJn : ‖∫ x : ℝ in (-s₁)..s₁, deriv H ((x : ℂ) + (d : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤
      K * Real.exp (-(lam * (h * (ah - h ^ 2 / 3)))) * Real.sqrt (π / (lam * h)) + 2 * (K * Real.exp (-(lam * μ)) * (d - h)) := by
    rw [hJ]
    refine (norm_sub_le _ _).trans ?_
    have h2 : ‖Complex.I * ∫ y : ℝ in h..d, deriv H (((-s₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        cubE lam ah (((-s₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ K * Real.exp (-(lam * μ)) * (d - h) := by
      rw [norm_mul, Complex.norm_I, one_mul]; exact hv2
    refine (add_le_add (norm_add_le _ _) h2).trans ?_
    have h1 : ‖Complex.I * ∫ y : ℝ in h..d, deriv H ((s₁ : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((s₁ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        K * Real.exp (-(lam * μ)) * (d - h) := by rw [norm_mul, Complex.norm_I, one_mul]; exact hv1
    linarith only [hGauss, h1, hv2]
  have hfin : ‖(H ((s₁ : ℂ) + (d : ℂ) * Complex.I) * cubE lam ah ((s₁ : ℂ) + (d : ℂ) * Complex.I) -
            H ((-s₁ : ℝ) + (d : ℂ) * Complex.I) * cubE lam ah (((-s₁ : ℝ) : ℂ) + (d : ℂ) * Complex.I)) -
          ∫ x in (-s₁)..s₁, deriv H ((x : ℂ) + (d : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤
      K * Real.exp (-(lam * μ)) * (2 + 2 * (d - h)) +
        K * Real.exp (-(lam * (h * (ah - h ^ 2 / 3)))) * Real.sqrt (π / (lam * h)) := by
    refine (norm_sub_le _ _).trans ?_
    have a1 := (norm_sub_le _ _).trans (add_le_add (hEtop s₁ (Or.inl rfl)) (hEtop (-s₁) (Or.inr rfl)))
    have a2 := hJn
    nlinarith only [a1, a2]
  exact mul_le_mul_of_nonneg_left hfin (inv_nonneg.mpr hlam.le)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.line_ibp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms line_ibp_bound

end

end FormalResearch.ModularBootstrap.FiveTerm
