/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The factor `q_λ` of the Cohn--Elkies warped seed (`fct:Wce-warp`, `fct:qtil-bnds`)

`q_λ(w) = √(w/(λ+w))`, `λ = 1/c`. On the right edge `w = 1 - iτ` we write `q_λ(1-iτ) = q_λ(1)(1 + r(τ))`, with
`q_λ(1) = (1+1/c)^{-1/2}` and `r(τ) = q_λ(1-iτ)/q_λ(1) - 1` (`fct:qtil-bnds`).

* `qLam c w`: the factor `q_λ(w)` (principal branch);
* `qLam_one`: `q_λ(1) = √(c/(c+1))`, a positive real number in `[1/2, 1]`;
* `qLamTail_bounds`: `r` is `C²`, `r(0) = 0`, and `‖r(τ)‖ ≤ C c⁻¹ |τ|`, `‖r'‖, ‖r''‖ ≤ C c⁻¹` for `c ≥ 1`.

Class: proved, no hypotheses.
-/

@[expose] public section

open Set Filter Topology

namespace FormalResearch.SignUncertainty

/-- `q_λ(w) = √(w/(λ+w))`, `λ = 1/c` (principal branch), the right factor of the Cohn--Elkies warped seed `(fct:Wce-warp)`. -/
noncomputable def qLam (c : ℝ) (w : ℂ) : ℂ := (w / ((1 / c : ℝ) + w)) ^ (1 / 2 : ℂ)

namespace QLamAux

/-- `λ + 1 - iτ`. -/
noncomputable def D (c τ : ℝ) : ℂ := ((1 / c : ℝ) : ℂ) + (1 - (τ : ℂ) * Complex.I)

/-- `(1 - iτ)/(λ + 1 - iτ)`, the base of `q_λ(1 - iτ)`. -/
noncomputable def F (c τ : ℝ) : ℂ := (1 - (τ : ℂ) * Complex.I) / D c τ

lemma qLam_eq (c τ : ℝ) : qLam c (1 - (τ : ℂ) * Complex.I) = (F c τ) ^ (1 / 2 : ℂ) := rfl

variable {c : ℝ} (hc : 1 ≤ c)
include hc

lemma lam_pos : 0 < 1 / c := by
  have : 0 < c := by linarith
  positivity

lemma lam_le : 1 / c ≤ 1 := by
  have : 0 < c := by linarith
  rw [div_le_one this]; exact hc

omit hc in
lemma D_re (τ : ℝ) : (D c τ).re = 1 / c + 1 := by simp [D]

lemma one_le_normD (τ : ℝ) : 1 ≤ ‖D c τ‖ := by
  have h1 : (D c τ).re ≤ ‖D c τ‖ := Complex.re_le_norm _
  rw [D_re (c := c)] at h1
  have := lam_pos hc
  linarith

lemma D_ne (τ : ℝ) : D c τ ≠ 0 := by
  intro h; have := one_le_normD hc τ; rw [h, norm_zero] at this; linarith

lemma norm_lam : ‖(((1 / c : ℝ)) : ℂ)‖ = 1 / c := by
  rw [Complex.norm_real, Real.norm_of_nonneg (lam_pos hc).le]

lemma F_eq (τ : ℝ) : F c τ = 1 - ((1 / c : ℝ) : ℂ) / D c τ := by
  have := D_ne hc τ
  unfold F D at *
  field_simp
  ring

lemma norm_u_le (τ : ℝ) : ‖((1 / c : ℝ) : ℂ) / D c τ‖ ≤ 1 / 2 := by
  rw [norm_div, norm_lam hc]
  have h1 := one_le_normD hc τ
  have h2 := lam_le hc
  have h3 := lam_pos hc
  have hpos : 0 < ‖D c τ‖ := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith [D_re (c := c) τ, Complex.re_le_norm (D c τ)]

lemma F_re_ge (τ : ℝ) : 1 / 2 ≤ (F c τ).re := by
  have h := norm_u_le hc τ
  have h2 : ((((1 / c : ℝ) : ℂ) / D c τ)).re ≤ 1 / 2 := (Complex.re_le_norm _).trans h
  rw [F_eq hc]
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma F_mem (τ : ℝ) : F c τ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left; linarith [F_re_ge hc τ]

lemma F_ne (τ : ℝ) : F c τ ≠ 0 := Complex.slitPlane_ne_zero (F_mem hc τ)

lemma F_norm_ge (τ : ℝ) : 1 / 2 ≤ ‖F c τ‖ := (F_re_ge hc τ).trans (Complex.re_le_norm _)

lemma F_norm_le (τ : ℝ) : ‖F c τ‖ ≤ 3 / 2 := by
  rw [F_eq hc]
  calc ‖1 - ((1 / c : ℝ) : ℂ) / D c τ‖ ≤ ‖(1 : ℂ)‖ + ‖((1 / c : ℝ) : ℂ) / D c τ‖ := norm_sub_le _ _
    _ ≤ 3 / 2 := by rw [norm_one]; linarith [norm_u_le hc τ]

/-- First derivative of `F`. -/
noncomputable def F1 (c τ : ℝ) : ℂ := -(((1 / c : ℝ) : ℂ) * Complex.I) / (D c τ) ^ 2

/-- Second derivative of `F`. -/
noncomputable def F2 (c τ : ℝ) : ℂ := 2 * ((1 / c : ℝ) : ℂ) / (D c τ) ^ 3

omit hc in
lemma hasDerivAt_D (τ : ℝ) : HasDerivAt (D c) (-Complex.I) τ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 τ := (hasDerivAt_id τ).ofReal_comp
  have h2 := ((hasDerivAt_const τ (((1 / c : ℝ) : ℂ))).add ((hasDerivAt_const τ (1 : ℂ)).sub (h1.mul_const Complex.I)))
  have h3 : ((0 : ℂ) + (0 - 1 * Complex.I)) = -Complex.I := by ring
  rw [h3] at h2
  exact h2

lemma hasDerivAt_F (τ : ℝ) : HasDerivAt (F c) (F1 c τ) τ := by
  have hD := hasDerivAt_D (c := c) τ
  have hne := D_ne hc τ
  have h := ((hasDerivAt_const τ (1 : ℂ)).sub ((hasDerivAt_const τ (((1 / c : ℝ) : ℂ))).mul (hD.inv hne)))
  have hF : F c = fun t => 1 - ((1 / c : ℝ) : ℂ) * (D c t)⁻¹ := by
    funext t; rw [F_eq hc, div_eq_mul_inv]
  rw [hF]
  convert h using 1
  unfold F1
  field_simp
  ring

lemma hasDerivAt_F1 (τ : ℝ) : HasDerivAt (F1 c) (F2 c τ) τ := by
  have hD := hasDerivAt_D (c := c) τ
  have hne := D_ne hc τ
  have hp := hD.pow 2
  have hF1 : F1 c = fun t => -(((1 / c : ℝ) : ℂ) * Complex.I) / (D c t) ^ 2 := rfl
  have h := (hasDerivAt_const τ (-(((1 / c : ℝ) : ℂ) * Complex.I))).div hp (pow_ne_zero 2 hne)
  rw [hF1]
  convert h using 1
  unfold F2
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  linear_combination (2 * ((1 / c : ℝ) : ℂ) * D c τ) * Complex.I_sq

lemma norm_F1 (τ : ℝ) : ‖F1 c τ‖ ≤ 1 / c := by
  unfold F1
  rw [norm_div, norm_neg, norm_mul, norm_lam hc, Complex.norm_I, mul_one, norm_pow]
  have h1 := one_le_normD hc τ
  have h3 := lam_pos hc
  have : 1 ≤ ‖D c τ‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma norm_F2 (τ : ℝ) : ‖F2 c τ‖ ≤ 2 / c := by
  unfold F2
  rw [norm_div, norm_mul, norm_lam hc, norm_pow]
  have h1 := one_le_normD hc τ
  have h3 := lam_pos hc
  have h4 : 1 ≤ ‖D c τ‖ ^ 3 := one_le_pow₀ h1
  rw [div_le_iff₀ (by linarith)]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]
  calc 2 * (1 / c) = 2 / c * 1 := by ring
    _ ≤ 2 / c * ‖D c τ‖ ^ 3 := by gcongr

/-- `g τ = q_λ(1 - iτ)`. -/
noncomputable def g (c τ : ℝ) : ℂ := qLam c (1 - (τ : ℂ) * Complex.I)

/-- The logarithmic derivative `g'/g`. -/
noncomputable def M (c τ : ℝ) : ℂ := F1 c τ / F c τ / 2

/-- Derivative of `M`. -/
noncomputable def M1 (c τ : ℝ) : ℂ := (F2 c τ * F c τ - F1 c τ * F1 c τ) / (F c τ) ^ 2 / 2

lemma g_eq (τ : ℝ) : g c τ = Complex.exp (Complex.log (F c τ) * (1 / 2 : ℂ)) := by
  unfold g; rw [qLam_eq, Complex.cpow_def_of_ne_zero (F_ne hc τ)]

lemma hasDerivAt_g (τ : ℝ) : HasDerivAt (g c) (M c τ * g c τ) τ := by
  have hl := (hasDerivAt_F hc τ).clog_real (F_mem hc τ)
  have h := (hl.mul_const (1 / 2 : ℂ)).cexp
  have hg : g c = fun t => Complex.exp (Complex.log (F c t) * (1 / 2 : ℂ)) := by
    funext t; exact g_eq hc t
  rw [hg]
  convert h using 1
  beta_reduce
  unfold M; ring

lemma hasDerivAt_M (τ : ℝ) : HasDerivAt (M c) (M1 c τ) τ := by
  have h := ((hasDerivAt_F1 hc τ).div (hasDerivAt_F hc τ) (F_ne hc τ)).div_const 2
  exact h

lemma norm_M (τ : ℝ) : ‖M c τ‖ ≤ 1 / c := by
  unfold M
  rw [norm_div, norm_div]
  have h1 := norm_F1 hc τ
  have h2 := F_norm_ge hc τ
  have h3 := lam_pos hc
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]
  have hpos : 0 < ‖F c τ‖ := by linarith
  rw [div_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma norm_M1 (τ : ℝ) : ‖M1 c τ‖ ≤ 8 / c := by
  unfold M1
  rw [norm_div, norm_div, norm_pow]
  have h1 := norm_F1 hc τ
  have h2 := F_norm_ge hc τ
  have h2' := F_norm_le hc τ
  have h3 := lam_pos hc
  have h4 := lam_le hc
  have h5 := norm_F2 hc τ
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]
  have hnum : ‖F2 c τ * F c τ - F1 c τ * F1 c τ‖ ≤ 4 / c := by
    calc ‖F2 c τ * F c τ - F1 c τ * F1 c τ‖ ≤ ‖F2 c τ * F c τ‖ + ‖F1 c τ * F1 c τ‖ := norm_sub_le _ _
      _ = ‖F2 c τ‖ * ‖F c τ‖ + ‖F1 c τ‖ * ‖F1 c τ‖ := by rw [norm_mul, norm_mul]
      _ ≤ 2 / c * (3 / 2) + 1 / c * (1 / c) := by
          gcongr
      _ ≤ 4 / c := by
          have : 1 / c * (1 / c) ≤ 1 / c := by nlinarith
          have e : 2 / c * (3 / 2) = 3 * (1 / c) := by ring
          have e2 : 4 / c = 4 * (1 / c) := by ring
          rw [e, e2]; linarith
  have hden : 1 / 4 ≤ ‖F c τ‖ ^ 2 := by nlinarith
  rw [div_div, div_le_iff₀ (by positivity)]
  have e : 8 / c * (‖F c τ‖ ^ 2 * 2) = 16 * (1 / c) * ‖F c τ‖ ^ 2 := by ring
  rw [e]
  have : 4 / c = 4 * (1 / c) := by ring
  nlinarith

lemma norm_g_le (τ : ℝ) : ‖g c τ‖ ≤ 2 := by
  have hsq : (g c τ) ^ 2 = F c τ := by
    unfold g; rw [qLam_eq]
    simp [one_div]
  have : ‖g c τ‖ ^ 2 = ‖F c τ‖ := by rw [← norm_pow, hsq]
  nlinarith [F_norm_le hc τ, norm_nonneg (g c τ)]

lemma qLam_one : qLam c 1 = ((Real.sqrt (1 / (1 / c + 1)) : ℝ) : ℂ) := by
  have hx : (0 : ℝ) ≤ 1 / (1 / c + 1) := by have := lam_pos hc; positivity
  have e : qLam c 1 = (((1 / (1 / c + 1) : ℝ)) : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) := by
    unfold qLam; push_cast; ring_nf
  rw [e, ← Complex.ofReal_cpow hx, Real.sqrt_eq_rpow]

lemma sqrt_ge : 1 / 2 ≤ Real.sqrt (1 / (1 / c + 1)) := by
  have h1 := lam_le hc
  have h2 := lam_pos hc
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma sqrt_le : Real.sqrt (1 / (1 / c + 1)) ≤ 1 := by
  have h2 := lam_pos hc
  apply Real.sqrt_le_one.2
  rw [div_le_one (by linarith)]
  linarith

omit hc in
lemma continuous_D : Continuous (D c) :=
  continuous_iff_continuousAt.2 fun τ => (hasDerivAt_D (c := c) τ).continuousAt

lemma continuous_F : Continuous (F c) :=
  continuous_iff_continuousAt.2 fun τ => (hasDerivAt_F hc τ).continuousAt

lemma continuous_F1 : Continuous (F1 c) :=
  continuous_iff_continuousAt.2 fun τ => (hasDerivAt_F1 hc τ).continuousAt

lemma continuous_F2 : Continuous (F2 c) := by
  unfold F2
  exact (continuous_const.div ((continuous_D (c := c)).pow 3) fun τ => pow_ne_zero 3 (D_ne hc τ))

lemma continuous_g : Continuous (g c) :=
  continuous_iff_continuousAt.2 fun τ => (hasDerivAt_g hc τ).continuousAt

lemma continuous_M : Continuous (M c) :=
  continuous_iff_continuousAt.2 fun τ => (hasDerivAt_M hc τ).continuousAt

lemma continuous_M1 : Continuous (M1 c) := by
  unfold M1
  exact (((continuous_F2 hc).mul (continuous_F hc)).sub ((continuous_F1 hc).mul (continuous_F1 hc))).div
    ((continuous_F hc).pow 2) (fun τ => pow_ne_zero 2 (F_ne hc τ)) |>.div_const 2

lemma deriv_g : deriv (g c) = fun τ => M c τ * g c τ :=
  funext fun τ => (hasDerivAt_g hc τ).deriv

lemma contDiff_M : ContDiff ℝ 1 (M c) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun τ => (hasDerivAt_M hc τ).differentiableAt, ?_⟩
  have : deriv (M c) = M1 c := funext fun τ => (hasDerivAt_M hc τ).deriv
  rw [this]; exact continuous_M1 hc

lemma contDiff_g : ContDiff ℝ 2 (g c) := by
  have hd : Differentiable ℝ (g c) := fun τ => (hasDerivAt_g hc τ).differentiableAt
  have hg1 : ContDiff ℝ 1 (g c) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hd, by rw [deriv_g hc]; exact (continuous_M hc).mul (continuous_g hc)⟩
  have h2 : ((2 : ℕ) : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨hd, by simp, ?_⟩
  rw [deriv_g hc]
  exact (contDiff_M hc).mul hg1

end QLamAux

open QLamAux in
/-- `fct:qtil-bnds` for `c ≥ 1`: the relative right-edge error `r(τ) = q_λ(1-iτ)/q_λ(1) - 1` is `C²` with `r(0) = 0`,
`‖r(τ)‖ ≤ 4 c⁻¹ |τ|`, `‖r'‖ ≤ 4 c⁻¹`, `‖r''‖ ≤ 40 c⁻¹`. -/
theorem qLamTail_bounds {c : ℝ} (hc : 1 ≤ c) :
    ContDiff ℝ 2 (fun τ : ℝ => qLam c (1 - (τ : ℂ) * Complex.I) / qLam c 1 - 1) ∧
      ∀ τ : ℝ, ‖qLam c (1 - (τ : ℂ) * Complex.I) / qLam c 1 - 1‖ ≤ 4 * c⁻¹ * |τ| ∧
        ‖deriv (fun τ : ℝ => qLam c (1 - (τ : ℂ) * Complex.I) / qLam c 1 - 1) τ‖ ≤ 4 * c⁻¹ ∧
        ‖deriv (deriv (fun τ : ℝ => qLam c (1 - (τ : ℂ) * Complex.I) / qLam c 1 - 1)) τ‖ ≤ 40 * c⁻¹ := by
  set rc : ℝ := Real.sqrt (1 / (1 / c + 1)) with hrc
  have hrc_ge : 1 / 2 ≤ rc := sqrt_ge hc
  have hrcC : ‖(rc : ℂ)‖ = rc := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hq1 : qLam c 1 = (rc : ℂ) := qLam_one hc
  have hrfun : (fun τ : ℝ => qLam c (1 - (τ : ℂ) * Complex.I) / qLam c 1 - 1) =
      fun τ => g c τ / (rc : ℂ) - 1 := by funext τ; rw [hq1]; rfl
  rw [hrfun]
  have hcinv : c⁻¹ = 1 / c := by rw [one_div]
  have hrc_ne : (rc : ℂ) ≠ 0 := by
    intro h; rw [Complex.ofReal_eq_zero] at h; linarith
  have hd1 : ∀ τ, HasDerivAt (fun τ => g c τ / (rc : ℂ) - 1) (M c τ * g c τ / (rc : ℂ)) τ :=
    fun τ => ((hasDerivAt_g hc τ).div_const (rc : ℂ)).sub_const 1
  have hder1 : deriv (fun τ => g c τ / (rc : ℂ) - 1) = fun τ => M c τ * g c τ / (rc : ℂ) :=
    funext fun τ => (hd1 τ).deriv
  have hd2 : ∀ τ, HasDerivAt (fun τ => M c τ * g c τ / (rc : ℂ))
      ((M1 c τ * g c τ + M c τ * (M c τ * g c τ)) / (rc : ℂ)) τ :=
    fun τ => (((hasDerivAt_M hc τ).mul (hasDerivAt_g hc τ)).div_const (rc : ℂ))
  have hder2 : deriv (deriv (fun τ => g c τ / (rc : ℂ) - 1)) =
      fun τ => (M1 c τ * g c τ + M c τ * (M c τ * g c τ)) / (rc : ℂ) := by
    rw [hder1]; exact funext fun τ => (hd2 τ).deriv
  refine ⟨((contDiff_g hc).div_const (rc : ℂ)).sub contDiff_const, fun τ => ⟨?_, ?_, ?_⟩⟩
  · have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun τ => g c τ / (rc : ℂ) - 1) (C := 4 * c⁻¹)
      (s := Set.univ) (x := 0) (y := τ) (fun x _ => (hd1 x).differentiableAt)
      (fun x _ => by
        rw [hder1]
        show ‖M c x * g c x / (rc : ℂ)‖ ≤ 4 * c⁻¹
        rw [norm_div, norm_mul, hrcC, div_le_iff₀ (by linarith)]
        have := norm_M hc x
        have := norm_g_le hc x
        have := lam_pos hc
        rw [hcinv]
        nlinarith [norm_nonneg (M c x), norm_nonneg (g c x)])
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
    have h0 : g c 0 / (rc : ℂ) - 1 = 0 := by
      have : g c 0 = (rc : ℂ) := by
        unfold g; rw [← hq1]; simp
      rw [this, div_self hrc_ne, sub_self]
    have hmvt' : ‖g c τ / (rc : ℂ) - 1 - (g c 0 / (rc : ℂ) - 1)‖ ≤ 4 * c⁻¹ * ‖τ - 0‖ := hmvt
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt'
    rw [hq1]; exact hmvt'
  · rw [hder1]
    show ‖M c τ * g c τ / (rc : ℂ)‖ ≤ 4 * c⁻¹
    rw [norm_div, norm_mul, hrcC, div_le_iff₀ (by linarith)]
    have := norm_M hc τ
    have := norm_g_le hc τ
    have := lam_pos hc
    rw [hcinv]
    nlinarith [norm_nonneg (M c τ), norm_nonneg (g c τ)]
  · rw [hder2]
    show ‖(M1 c τ * g c τ + M c τ * (M c τ * g c τ)) / (rc : ℂ)‖ ≤ 40 * c⁻¹
    rw [norm_div, hrcC, div_le_iff₀ (by linarith)]
    have h1 := norm_M hc τ
    have h2 := norm_M1 hc τ
    have h3 := norm_g_le hc τ
    have h4 := lam_pos hc
    have h5 := lam_le hc
    rw [hcinv]
    calc ‖M1 c τ * g c τ + M c τ * (M c τ * g c τ)‖
        ≤ ‖M1 c τ‖ * ‖g c τ‖ + ‖M c τ‖ * (‖M c τ‖ * ‖g c τ‖) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul]
      _ ≤ 8 / c * 2 + 1 / c * (1 / c * 2) := by gcongr
      _ ≤ 40 * (1 / c) * rc := by
          have e1 : 8 / c * 2 = 16 * (1 / c) := by ring
          have : 1 / c * (1 / c * 2) ≤ 2 * (1 / c) := by nlinarith
          rw [e1]; nlinarith

/-- `q_λ(1) = √(c/(c+1))` is a positive real number in `[1/2, 1]` for `c ≥ 1`. -/
theorem qLam_one_eq {c : ℝ} (hc : 1 ≤ c) :
    qLam c 1 = ((Real.sqrt (1 / (1 / c + 1)) : ℝ) : ℂ) ∧ 1 / 2 ≤ Real.sqrt (1 / (1 / c + 1)) ∧
      Real.sqrt (1 / (1 / c + 1)) ≤ 1 ∧ 1 - Real.sqrt (1 / (1 / c + 1)) ≤ 1 / c :=
  ⟨QLamAux.qLam_one hc, QLamAux.sqrt_ge hc, QLamAux.sqrt_le hc, by
    have h2 := QLamAux.lam_pos hc
    have hr1 := QLamAux.sqrt_le hc
    have hsq : Real.sqrt (1 / (1 / c + 1)) ^ 2 = 1 / (1 / c + 1) :=
      Real.sq_sqrt (by positivity)
    have hge : 1 - 1 / c ≤ Real.sqrt (1 / (1 / c + 1)) ^ 2 := by
      rw [hsq, le_div_iff₀ (by linarith)]; nlinarith
    nlinarith [QLamAux.sqrt_ge hc]⟩

/-- info: 'FormalResearch.SignUncertainty.qLamTail_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.qLamTail_bounds

/-- info: 'FormalResearch.SignUncertainty.qLam_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.qLam_one_eq

end FormalResearch.SignUncertainty
