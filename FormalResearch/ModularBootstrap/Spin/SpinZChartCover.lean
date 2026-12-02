module

public import FormalResearch.ModularBootstrap.Spin.SpinZChartSlit

/-!
# SPIN-Z: `zeta_{b_t}` covers the right half-plane, fibres, derivative (`isl:H0`)

For `A = sinh^2(pi b_t)`, `bt > 0`, on `Omega = slitStrip bt`:

* `zetaB_surj`: every `zeta` with `Re zeta > 0` is `zeta_{b_t}(b)` for some `b in Omega`
  (fourth quadrant: `psiB`; upper half by real symmetry; the real axis from the explicit
  inverses on the real segment `0 < zeta < sqrt A` and on the imaginary axis `zeta >= sqrt A`);
* `zetaB_fiber`: `zeta(b_1) = zeta(b_2)` for `b_1, b_2 in Omega` iff `b_2 = +-b_1`;
* `zetaB_differentiableOn`, `zetaB_deriv_ne_zero_of_ne`: `zeta` is holomorphic on `Omega`, with
  nonvanishing derivative away from the branch point `b = 0` (`zeta(0) = sqrt A`).
-/

@[expose] public section

open Real Complex Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

lemma abs_lt_of_sinh_sq_lt {bt x : ℝ} (hbt : 0 < bt) (h : Real.sinh (π * x) ^ 2 < aOfBt bt) :
    |x| < bt := by
  by_contra hcon
  have hle := not_lt.mp hcon
  unfold aOfBt at h
  have hab : π * bt ≤ |π * x| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; exact mul_le_mul_of_nonneg_left hle Real.pi_pos.le
  have hc : Real.cosh (π * bt) ≤ Real.cosh (π * x) := by
    rw [Real.cosh_le_cosh, abs_of_pos (by positivity : 0 < π * bt)]; exact hab
  have h1 := Real.cosh_pos (π * bt)
  have e1 := Real.cosh_sq (π * x)
  have e2 := Real.cosh_sq (π * bt)
  nlinarith

/-- The real segment `0 < xi < sqrt A` is covered by real `b` with `|b| < b_t`. -/
lemma zetaB_surj_small {bt : ℝ} (hbt : 0 < bt) {ξ : ℝ} (hξ : 0 < ξ) (hξA : ξ ^ 2 < aOfBt bt) :
    ∃ b ∈ slitStrip bt, zetaB (aOfBt bt) b = (ξ : ℂ) := by
  have hA := aOfBt_pos hbt
  set A := aOfBt bt with hAdef
  set S : ℝ := (A - ξ ^ 2) / (1 + ξ ^ 2) with hS
  have h1 : 0 < 1 + ξ ^ 2 := by positivity
  have hS0 : 0 ≤ S := div_nonneg (by linarith) h1.le
  set x : ℝ := Real.arsinh (√S) / π with hx
  have hsx : Real.sinh (π * x) = √S := by
    rw [hx, mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]
  have hsx2 : Real.sinh (π * x) ^ 2 = S := by rw [hsx]; exact Real.sq_sqrt hS0
  have hSA : S < A := by
    rw [hS, div_lt_iff₀ h1]; nlinarith [sq_nonneg ξ]
  have hxlt : |x| < bt := abs_lt_of_sinh_sq_lt hbt (by rw [hsx2]; exact hSA)
  refine ⟨(x : ℂ), ⟨by simp, ?_⟩, ?_⟩
  · simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, not_le]; exact hxlt
  · rw [zetaB_real (by rw [hsx2]; exact hSA.le)]
    congr 1
    rw [hsx2]
    have hc : Real.cosh (π * x) = √(1 + S) := by
      rw [hx, mul_div_cancel₀ _ Real.pi_ne_zero, Real.cosh_arsinh, Real.sq_sqrt hS0]
    rw [hc, ← Real.sqrt_div (by linarith)]
    have : (A - S) / (1 + S) = ξ ^ 2 := by
      rw [hS]; field_simp; ring
    rw [this, Real.sqrt_sq hξ.le]

/-- The ray `zeta >= sqrt A` is covered by `b = i y`, `0 <= y < 1/2`. -/
lemma zetaB_surj_large {bt : ℝ} (hbt : 0 < bt) {ξ : ℝ} (hξ : 0 < ξ) (hξA : aOfBt bt ≤ ξ ^ 2) :
    ∃ b ∈ slitStrip bt, zetaB (aOfBt bt) b = (ξ : ℂ) := by
  have hA := aOfBt_pos hbt
  set A := aOfBt bt with hAdef
  set S : ℝ := (ξ ^ 2 - A) / (1 + ξ ^ 2) with hS
  have h1 : 0 < 1 + ξ ^ 2 := by positivity
  have hS0 : 0 ≤ S := div_nonneg (by linarith) h1.le
  have hS1 : S < 1 := by rw [hS, div_lt_one h1]; linarith
  have hr0 : 0 ≤ √S := Real.sqrt_nonneg _
  have hr1 : √S < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hS0 hS1
  set y : ℝ := Real.arcsin (√S) / π with hy
  have hsy : Real.sin (π * y) = √S := by
    rw [hy, mul_div_cancel₀ _ Real.pi_ne_zero]
    exact Real.sin_arcsin (by linarith) hr1.le
  have hcy : Real.cos (π * y) = √(1 - S) := by
    rw [hy, mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arcsin, Real.sq_sqrt hS0]
  have hy0 : 0 ≤ y := div_nonneg (Real.arcsin_nonneg.mpr hr0) Real.pi_pos.le
  have hylt : y < 1 / 2 := by
    rw [hy, div_lt_iff₀ Real.pi_pos]
    have := Real.arcsin_lt_pi_div_two.mpr hr1
    linarith
  refine ⟨(y : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
      mul_one, mul_zero, add_zero]
    rw [abs_of_nonneg hy0]; exact hylt
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, sub_zero, mul_one, abs_zero, not_and, not_le]
    intro _; exact hbt
  · rw [zetaB_imag_axis hA.le]
    congr 1
    rw [hsy, hcy, Real.sq_sqrt hS0, ← Real.sqrt_div (by linarith)]
    have : (A + S) / (1 - S) = ξ ^ 2 := by
      have h2 : 1 - S = (1 + A) / (1 + ξ ^ 2) := by rw [hS]; field_simp; ring
      have h3 : A + S = ξ ^ 2 * (1 + A) / (1 + ξ ^ 2) := by rw [hS]; field_simp; ring
      rw [h2, h3]; field_simp
    rw [this, Real.sqrt_sq hξ.le]

lemma slitStrip_of_quarter {bt : ℝ} {b : ℂ} (hb : b ∈ quarterStrip) : b ∈ slitStrip bt := by
  obtain ⟨h0, h1, h2⟩ := hb
  refine ⟨by rw [abs_of_pos h1]; exact h2, ?_⟩
  intro h; linarith [h.1]

/-- **Surjectivity**: `zeta_{b_t}` maps `Omega_{b_t}` onto the right half-plane. -/
theorem zetaB_surj {bt : ℝ} (hbt : 0 < bt) {ζ : ℂ} (hζ : 0 < ζ.re) :
    ∃ b ∈ slitStrip bt, zetaB (aOfBt bt) b = ζ := by
  have hA := aOfBt_pos hbt
  rcases lt_trichotomy ζ.im 0 with him | him | him
  · exact ⟨psiB (aOfBt bt) ζ, slitStrip_of_quarter (bt := bt) (psiB_mem_quarterStrip hA ⟨hζ, him⟩),
      zetaB_psiB hA ⟨hζ, him⟩⟩
  · have hζ' : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    rcases lt_or_ge (ζ.re ^ 2) (aOfBt bt) with h | h
    · obtain ⟨b, hb, hbz⟩ := zetaB_surj_small hbt hζ h
      exact ⟨b, hb, by rw [hbz, ← hζ']⟩
    · obtain ⟨b, hb, hbz⟩ := zetaB_surj_large hbt hζ h
      exact ⟨b, hb, by rw [hbz, ← hζ']⟩
  · have hq : starRingEnd ℂ ζ ∈ fourthQuadrant := ⟨by simpa using hζ, by simpa using him⟩
    have hb := slitStrip_of_quarter (bt := bt) (psiB_mem_quarterStrip hA hq)
    refine ⟨starRingEnd ℂ (psiB (aOfBt bt) (starRingEnd ℂ ζ)), slitStrip_conj hb, ?_⟩
    rw [zetaB_conj (sub_sinh_sq_mem_slitPlane hbt hb), zetaB_psiB hA hq]
    simp


lemma one_add_sq_ne_zero_of_re_pos {ζ : ℂ} (hζ : 0 < ζ.re) : 1 + ζ ^ 2 ≠ 0 := by
  intro e
  have h : (ζ - Complex.I) * (ζ + Complex.I) = 0 := by
    have : (ζ - Complex.I) * (ζ + Complex.I) = ζ ^ 2 + 1 := by ring_nf; rw [Complex.I_sq]; ring
    rw [this]; linear_combination e
  rcases mul_eq_zero.mp h with h0 | h0
  · have := congrArg Complex.re h0; simp at this; linarith
  · have := congrArg Complex.re h0; simp at this; linarith

/-- **Fibres of `zeta_{b_t}` on `Omega_{b_t}`** (`isl:H0`): `zeta(b_1) = zeta(b_2)` iff `b_2 = +-b_1`. -/
theorem zetaB_fiber {bt : ℝ} (hbt : 0 < bt) {b₁ b₂ : ℂ} (h₁ : b₁ ∈ slitStrip bt)
    (h₂ : b₂ ∈ slitStrip bt) (h : zetaB (aOfBt bt) b₁ = zetaB (aOfBt bt) b₂) :
    b₂ = b₁ ∨ b₂ = -b₁ := by
  set A := aOfBt bt with hAdef
  set ζ := zetaB A b₁ with hζdef
  have hζ : 0 < ζ.re := zetaB_re_pos hbt h₁
  have hc1 := cosh_re_pos h₁.1
  have hc2 := cosh_re_pos h₂.1
  have key : ∀ b : ℂ, b ∈ slitStrip bt → zetaB A b = ζ →
      ζ ^ 2 * (1 + Complex.sinh (π * b) ^ 2) = (A : ℂ) - Complex.sinh (π * b) ^ 2 := by
    intro b hb hbζ
    have := zetaB_mul_cosh (A := A) (cosh_ne_zero hb.1)
    rw [hbζ] at this
    have h2 := congrArg (· ^ 2) this
    simp only [mul_pow, csqrt_sq] at h2
    rw [← h2, cosh_sq_eq]
  have e1 := key b₁ h₁ rfl
  have e2 := key b₂ h₂ h.symm
  have hws : Complex.sinh (π * b₁) ^ 2 = Complex.sinh (π * b₂) ^ 2 := by
    have : (1 + ζ ^ 2) * (Complex.sinh (π * b₁) ^ 2 - Complex.sinh (π * b₂) ^ 2) = 0 := by
      linear_combination e1 - e2
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 (one_add_sq_ne_zero_of_re_pos hζ)
    · exact sub_eq_zero.mp h0
  have hcs : Complex.cosh (π * b₁) ^ 2 = Complex.cosh (π * b₂) ^ 2 := by
    rw [cosh_sq_eq, cosh_sq_eq, hws]
  have hc := eq_of_sq_eq_of_re_pos hc1 hc2 hcs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hws with hw | hw
  · left
    have hexp : Complex.exp (π * b₂) = Complex.exp (π * b₁) := by
      rw [← Complex.cosh_add_sinh, ← Complex.cosh_add_sinh, ← hw, hc]
    exact eq_of_exp_pi_eq h₂.1 h₁.1 hexp
  · right
    have hexp : Complex.exp (π * b₂) = Complex.exp (π * (-b₁)) := by
      rw [mul_neg, ← Complex.cosh_sub_sinh, ← Complex.cosh_add_sinh, hw, hc]; ring
    exact eq_of_exp_pi_eq h₂.1 (by simpa using h₁.1) hexp


lemma sinh_pi_eq_zero {b : ℂ} (hb : |b.im| < 1 / 2) (h : Complex.sinh (π * b) = 0) : b = 0 := by
  obtain ⟨e1, e2, -, -⟩ := sinh_re_im b
  have hr : (Complex.sinh (π * b)).re = 0 := by rw [h]; simp
  have hi : (Complex.sinh (π * b)).im = 0 := by rw [h]; simp
  rw [e1] at hr
  rw [e2] at hi
  have hcos := cos_pi_pos_of_abs hb
  have hx : Real.sinh (π * b.re) = 0 := by
    rcases mul_eq_zero.mp hr with h' | h'
    · exact h'
    · exact absurd h' hcos.ne'
  have hx0 : b.re = 0 := by
    have := Real.sinh_eq_zero.mp hx
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' Real.pi_ne_zero
    · exact h'
  have hsin : Real.sin (π * b.im) = 0 := by
    rcases mul_eq_zero.mp hi with h' | h'
    · exact absurd h' (Real.cosh_pos _).ne'
    · exact h'
  have hy0 : b.im = 0 := by
    have := abs_lt.mp hb
    have h3 : π * b.im = 0 := by
      apply (Real.sin_eq_zero_iff_of_lt_of_lt ?_ ?_).mp hsin
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    rcases mul_eq_zero.mp h3 with h' | h'
    · exact absurd h' Real.pi_ne_zero
    · exact h'
  exact Complex.ext (by simpa using hx0) (by simpa using hy0)

theorem zetaB_differentiableAt_slit {bt : ℝ} (hbt : 0 < bt) {b : ℂ} (hb : b ∈ slitStrip bt) :
    DifferentiableAt ℂ (zetaB (aOfBt bt)) b := by
  have hz := sub_sinh_sq_mem_slitPlane hbt hb
  unfold zetaB
  exact (csqrt_differentiableAt (f := fun b => ((aOfBt bt : ℝ) : ℂ) - Complex.sinh (π * b) ^ 2)
    (by fun_prop) hz).div (by fun_prop) (cosh_ne_zero hb.1)

theorem zetaB_differentiableOn_slit {bt : ℝ} (hbt : 0 < bt) :
    DifferentiableOn ℂ (zetaB (aOfBt bt)) (slitStrip bt) :=
  fun _ hb => (zetaB_differentiableAt_slit hbt hb).differentiableWithinAt

/-- `zeta_{b_t}` is conformal on `Omega_{b_t}` away from the branch point `b = 0`. -/
theorem zetaB_deriv_ne_zero_of_ne {bt : ℝ} (hbt : 0 < bt) {b : ℂ} (hb : b ∈ slitStrip bt)
    (hb0 : b ≠ 0) : deriv (zetaB (aOfBt bt)) b ≠ 0 := by
  set A := aOfBt bt with hAdef
  have hd : HasDerivAt (zetaB A) (deriv (zetaB A) b) b := (zetaB_differentiableAt_slit hbt hb).hasDerivAt
  set d := deriv (zetaB A) b with hddef
  set ζ := zetaB A b with hζdef
  have hcne := cosh_ne_zero hb.1
  have hπ : HasDerivAt (fun x : ℂ => (π : ℂ) * x) (π : ℂ) b := by
    simpa using (hasDerivAt_id b).const_mul (π : ℂ)
  have hch : HasDerivAt (fun x : ℂ => Complex.cosh (π * x)) (Complex.sinh (π * b) * π) b := hπ.ccosh
  have hsh : HasDerivAt (fun x : ℂ => Complex.sinh (π * x)) (Complex.cosh (π * b) * π) b := hπ.csinh
  have hF : HasDerivAt (fun x : ℂ => (zetaB A x * Complex.cosh (π * x)) ^ 2)
      (2 * (ζ * Complex.cosh (π * b)) * (d * Complex.cosh (π * b) + ζ * (Complex.sinh (π * b) * π))) b := by
    have := (hd.fun_mul hch).fun_pow 2
    simpa using this
  have hG : HasDerivAt (fun x : ℂ => (A : ℂ) - Complex.sinh (π * x) ^ 2)
      (-(2 * Complex.sinh (π * b) * (Complex.cosh (π * b) * π))) b := by
    have := ((hsh.fun_pow 2).const_sub (A : ℂ))
    simpa using this
  have heq : (fun x : ℂ => (zetaB A x * Complex.cosh (π * x)) ^ 2) =ᶠ[𝓝 b]
      (fun x : ℂ => (A : ℂ) - Complex.sinh (π * x) ^ 2) := by
    filter_upwards [(isOpen_slitStrip bt).mem_nhds hb] with x hx
    rw [zetaB_mul_cosh (cosh_ne_zero hx.1), csqrt_sq]
  have hF' := hG.congr_of_eventuallyEq heq
  have := hF.unique hF'
  intro hd0
  rw [hd0] at this
  have hz := sub_sinh_sq_mem_slitPlane hbt hb
  have hζc : ζ * Complex.cosh (π * b) ≠ 0 := by
    rw [zetaB_mul_cosh hcne]
    intro e
    have := csqrt_sq ((A : ℂ) - Complex.sinh (π * b) ^ 2)
    rw [e] at this
    exact Complex.slitPlane_ne_zero hz (by simpa using this.symm)
  have hζre : 0 < ζ.re := zetaB_re_pos hbt hb
  have hw : Complex.sinh (π * b) = 0 := by
    have h2 : (2 * Complex.sinh (π * b) * Complex.cosh (π * b) * π) * (1 + ζ ^ 2) = 0 := by
      linear_combination this
    have hπne : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have h4 : 2 * Complex.sinh (π * b) * Complex.cosh (π * b) = 0 := by
        rcases mul_eq_zero.mp h3 with h5 | h5
        · exact h5
        · exact absurd h5 hπne
      rcases mul_eq_zero.mp h4 with h5 | h5
      · rcases mul_eq_zero.mp h5 with h6 | h6
        · norm_num at h6
        · exact h6
      · exact absurd h5 hcne
    · exact absurd h3 (one_add_sq_ne_zero_of_re_pos hζre)
  exact hb0 (sinh_pi_eq_zero hb.1 hw)

end FormalResearch.ModularBootstrap.Spin.SpinZ
