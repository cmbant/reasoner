module

public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Assembly
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuAmplitude

/-!
# Slit factor `(1 - (1-δ) ζ_D)^{-1/2}` of the Hankel amplitude (`E3`, `cts:SDV-upper`)

Geometry of `G_a(b) = 1 - a ζ_D(b)` (`a = 1 - δ`) on the half-region `Re b ≥ r > 0`, `|Im b - 1/2| ≤ 1/16`:
`G_a` lies in the slit plane there (so `G_a^{-1/2}` is analytic), and `‖G_a‖ ≥ min(1/8, r/16)` uniformly
in `a ∈ [9/10, 1]`.  Together with `OuterStrip.norm_one_sub_one_sub_delta_zetaD_ge` (dip strip) this gives the
growth bound `‖G_a^{-1/2}‖ ≤ C δ^{-1/2}` of the slit factor on the contour region of `slit_two_saddle`.
-/

@[expose] public section

open Complex Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.FiveTerm OuterStrip

lemma mem_imStrip_of_abs_le {b : ℂ} {ε : ℝ} (hε : ε < 1 / 2) (hb : |b.im - 1 / 2| ≤ ε) : b ∈ imStrip := by
  have h := abs_le.mp hb
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- `Im cosh(π b) = sinh(π Re b) sin(π Im b)`. -/
lemma im_cosh_pi (b : ℂ) :
    (Complex.cosh ((π : ℂ) * b)).im = Real.sinh (π * b.re) * Real.sin (π * b.im) := by
  rw [im_cosh']
  simp

/-- `‖ζ_D‖ ≤ 3` on the band. -/
lemma norm_zetaD_le_three {b : ℂ} (hb : |b.im - 1 / 2| < 3 / 32) : ‖zetaD b‖ ≤ 3 :=
  (norm_zetaD_bounds_band hb).2

/-- Lower bound for `Im cosh(π b)` on the half-region. -/
lemma im_cosh_pi_ge {r : ℝ} (hr : 0 < r) {b : ℂ} (hre : r ≤ b.re) (him : |b.im - 1 / 2| ≤ 1 / 16) :
    r ≤ (Complex.cosh ((π : ℂ) * b)).im := by
  rw [im_cosh_pi]
  have hpi := Real.pi_pos
  have h := abs_le.mp him
  have hs : 1 / 2 ≤ Real.sin (π * b.im) :=
    sin_ge_half (by nlinarith [h.1, Real.pi_gt_three]) (by nlinarith [h.2, Real.pi_gt_three])
  have hsh : π * r ≤ Real.sinh (π * b.re) :=
    (mul_le_mul_of_nonneg_left hre hpi.le).trans (Real.self_le_sinh_iff.mpr (by nlinarith [hpi]))
  have h3 : (2 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  calc r ≤ (π * r) * (1 / 2) := by nlinarith
    _ ≤ Real.sinh (π * b.re) * Real.sin (π * b.im) :=
        mul_le_mul hsh hs (by norm_num) ((by positivity : 0 ≤ π * r).trans hsh)

lemma im_cosh_pi_ne_zero {b : ℂ} (hb : b ∈ imStrip) (hre : b.re ≠ 0) :
    (Complex.cosh ((π : ℂ) * b)).im ≠ 0 := by
  rw [im_cosh_pi]
  refine mul_ne_zero ?_ (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hb.1)
    (by nlinarith [hb.2, Real.pi_pos])).ne'
  intro h
  rw [Real.sinh_eq_zero] at h
  exact hre (by nlinarith [Real.pi_pos])

/-- `Im ζ_D ≠ 0` off the imaginary axis. -/
lemma im_zetaD_ne_zero {b : ℂ} (hb : b ∈ imStrip) (hre : b.re ≠ 0) : (zetaD b).im ≠ 0 := by
  intro him
  obtain ⟨hz0, _⟩ := zetaD_w_mem_slitPlane_imStrip hb
  have hsq := zetaD_sq_eq_imStrip hb
  set C := Complex.cosh ((π : ℂ) * b) with hC
  have hCim : C.im ≠ 0 := im_cosh_pi_ne_zero hb hre
  have hq : (zetaD b ^ 2).im = 0 := by rw [pow_two, Complex.mul_im, him]; ring
  rw [hsq] at hq
  have e1 : ((√2 : ℂ) - C) / ((√2 : ℂ) + C) = ((2 * √2 : ℝ) : ℂ) * ((√2 : ℂ) + C)⁻¹ - 1 := by
    push_cast; field_simp; ring
  rw [e1, Complex.sub_im, Complex.im_ofReal_mul, Complex.inv_im] at hq
  have hz : ((√2 : ℂ) + C).im = C.im := by simp
  rw [hz, Complex.one_im] at hq
  have hn : 0 < Complex.normSq ((√2 : ℂ) + C) := Complex.normSq_pos.mpr hz0
  have : (2 * √2) * (-C.im / Complex.normSq ((√2 : ℂ) + C)) ≠ 0 := by
    have : 0 < 2 * √2 := by positivity
    exact mul_ne_zero this.ne' (div_ne_zero (neg_ne_zero.mpr hCim) hn.ne')
  exact this (by linarith)

/-- `1 - a ζ_D ∈ slitPlane` off the imaginary axis (`a ≠ 0`). -/
lemma one_sub_mul_zetaD_mem_slitPlane {a : ℝ} (ha : a ≠ 0) {b : ℂ} (hb : b ∈ imStrip) (hre : b.re ≠ 0) :
    1 - (a : ℂ) * zetaD b ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.one_im]
  have := im_zetaD_ne_zero hb hre
  intro h
  exact mul_ne_zero ha this (by linarith)

/-- Uniform lower bound for `‖1 - a ζ_D‖` on the half-region `Re b ≥ r`, `|Im b - 1/2| ≤ 1/16`. -/
lemma norm_one_sub_mul_zetaD_ge {a r : ℝ} (ha0 : 9 / 10 ≤ a) (ha1 : a ≤ 1) (hr : 0 < r) {b : ℂ}
    (hre : r ≤ b.re) (him : |b.im - 1 / 2| ≤ 1 / 16) :
    min (1 / 8) (r / 16) ≤ ‖1 - (a : ℂ) * zetaD b‖ := by
  have hbs : b ∈ imStrip := mem_imStrip_of_abs_le (by norm_num) him
  obtain ⟨hz0, _⟩ := zetaD_w_mem_slitPlane_imStrip hbs
  have hsq := zetaD_sq_eq_imStrip hbs
  have hζ3 : ‖zetaD b‖ ≤ 3 := norm_zetaD_le_three (lt_of_le_of_lt him (by norm_num))
  set C := Complex.cosh ((π : ℂ) * b) with hC
  set z : ℂ := (√2 : ℂ) + C with hz
  have hCim : r ≤ C.im := im_cosh_pi_ge hr hre him
  have hzim : z.im = C.im := by simp [hz]
  have hznorm : r ≤ ‖z‖ := hCim.trans ((le_of_eq hzim.symm).trans (Complex.abs_im_le_norm z |>.trans' (le_abs_self _)))
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hr hznorm
  have hfac : (1 - (a : ℂ) * zetaD b) * (1 + (a : ℂ) * zetaD b) =
      (1 + (a : ℂ) ^ 2) - 2 * (√2 : ℂ) * (a : ℂ) ^ 2 / z := by
    have : (1 - (a : ℂ) * zetaD b) * (1 + (a : ℂ) * zetaD b) = 1 - (a : ℂ) ^ 2 * zetaD b ^ 2 := by ring
    rw [this, hsq]
    have hC' : C = z - (√2 : ℂ) := by rw [hz]; ring
    rw [hC']
    field_simp
    ring
  have hmain : min (1 / 2) (r / 4) ≤ ‖(1 + (a : ℂ) ^ 2) - 2 * (√2 : ℂ) * (a : ℂ) ^ 2 / z‖ := by
    have ha2 : a ^ 2 ≤ 1 := by nlinarith
    have ha2' : 81 / 100 ≤ a ^ 2 := by nlinarith
    by_cases hbig : 2 * √2 ≤ ‖z‖
    · have h1 : ‖2 * (√2 : ℂ) * (a : ℂ) ^ 2 / z‖ ≤ a ^ 2 := by
        rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
          abs_of_pos (by linarith : 0 < a)]
        simp only [Complex.norm_ofNat]
        rw [div_le_iff₀ hzpos]
        nlinarith [sq_nonneg a]
      have h2 : ‖(1 + (a : ℂ) ^ 2 : ℂ)‖ = 1 + a ^ 2 := by
        have : (1 + (a : ℂ) ^ 2 : ℂ) = ((1 + a ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h3 := norm_sub_norm_le (1 + (a : ℂ) ^ 2) (2 * (√2 : ℂ) * (a : ℂ) ^ 2 / z)
      rw [h2] at h3
      exact (min_le_left _ _).trans (by linarith)
    · rw [not_le] at hbig
      have hnsq : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
      have hint : (1 + (a : ℂ) ^ 2 - 2 * (√2 : ℂ) * (a : ℂ) ^ 2 / z).im =
          2 * √2 * a ^ 2 * (C.im / ‖z‖ ^ 2) := by
        have e : 2 * (√2 : ℂ) * (a : ℂ) ^ 2 / z = ((2 * √2 * a ^ 2 : ℝ) : ℂ) * z⁻¹ := by
          push_cast; rw [div_eq_mul_inv]
        rw [e, Complex.sub_im, Complex.im_ofReal_mul, Complex.inv_im, hnsq, hzim]
        have : (1 + (a : ℂ) ^ 2 : ℂ) = ((1 + a ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_im]
        ring
      have hge : r / 4 ≤ 2 * √2 * a ^ 2 * (C.im / ‖z‖ ^ 2) := by
        have hs2 : (1.4 : ℝ) ≤ √2 := by
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
        have hz8 : ‖z‖ ^ 2 ≤ 8 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), norm_nonneg z]
        have : r / ‖z‖ ^ 2 ≤ C.im / ‖z‖ ^ 2 := by gcongr
        have h8 : r / 8 ≤ r / ‖z‖ ^ 2 := by
          apply div_le_div_of_nonneg_left hr.le (by positivity) hz8
        have ht : r / 8 ≤ C.im / ‖z‖ ^ 2 := h8.trans this
        have hk : 2 ≤ 2 * √2 * a ^ 2 := by nlinarith
        have ht0 : 0 ≤ C.im / ‖z‖ ^ 2 := (by positivity : (0 : ℝ) ≤ r / 8).trans ht
        nlinarith
      refine (min_le_right _ _).trans ?_
      refine le_trans ?_ ((Complex.abs_im_le_norm _))
      rw [hint]
      exact hge.trans (le_abs_self _)
  have hnp : ‖1 + (a : ℂ) * zetaD b‖ ≤ 4 := by
    calc ‖1 + (a : ℂ) * zetaD b‖ ≤ ‖(1 : ℂ)‖ + ‖(a : ℂ) * zetaD b‖ := norm_add_le _ _
      _ ≤ 1 + 3 := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          nlinarith [norm_nonneg (zetaD b)]
      _ = 4 := by norm_num
  have hprod := congrArg norm hfac
  rw [norm_mul] at hprod
  have hpos : 0 ≤ ‖1 - (a : ℂ) * zetaD b‖ := norm_nonneg _
  have h4 : min (1 / 2) (r / 4) ≤ ‖1 - (a : ℂ) * zetaD b‖ * 4 := by
    calc min (1 / 2) (r / 4) ≤ ‖(1 + (a : ℂ) ^ 2) - 2 * (√2 : ℂ) * (a : ℂ) ^ 2 / z‖ := hmain
      _ = ‖1 - (a : ℂ) * zetaD b‖ * ‖1 + (a : ℂ) * zetaD b‖ := hprod.symm
      _ ≤ ‖1 - (a : ℂ) * zetaD b‖ * 4 := mul_le_mul_of_nonneg_left hnp hpos
  have h5 := min_div_div_right (by norm_num : (0 : ℝ) ≤ 4) (1 / 2) (r / 4)
  rw [show (1 / 2 : ℝ) / 4 = 1 / 8 by norm_num, show r / 4 / 4 = r / 16 by ring] at h5
  rw [h5]
  linarith

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
