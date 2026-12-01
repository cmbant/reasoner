module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuHankel

/-!
# The regulariser factor on the outer half strips

C11 (2), `cts:regI-vdC`: on `{|Im b - 1/2| < 1/16, |Re b| ≥ ρ₀}` the quantity `1 - (1-δ) ζ_D(b)` has non-zero
imaginary part (so `(1 - (1-δ) ζ_D)^{-1/2}` is holomorphic there) and modulus bounded below by a constant depending only
on `ρ₀`, uniformly in `δ ∈ (0, 1/40)`.  **Proved.**  (The existing lower bound `norm_one_sub_one_sub_delta_zetaD_ge`
is for `Im b ≤ 1/2 + η_δ/2` only.)
-/

@[expose] public section

open Complex Filter Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open OuterStrip

noncomputable section

/-- The constant `s' = √2 (2δ - δ²)/(2 - 2δ + δ²)` with `1 - (1-δ)² ζ² = (2-2δ+δ²)(C + s')/(√2 + C)`, `C = cosh πb`. -/
private lemma reg_identity {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {b : ℂ} (hb : b ∈ imStrip)
    (hden : (√2 : ℂ) + Complex.cosh ((π : ℂ) * b) ≠ 0) :
    (1 - ((1 - δ : ℝ) : ℂ) ^ 2 * zetaD b ^ 2) * ((√2 : ℂ) + Complex.cosh ((π : ℂ) * b)) =
      ((2 - 2 * δ + δ ^ 2 : ℝ) : ℂ) *
        (Complex.cosh ((π : ℂ) * b) + ((√2 * (2 * δ - δ ^ 2) / (2 - 2 * δ + δ ^ 2) : ℝ) : ℂ)) := by
  rw [zetaD_sq_eq_imStrip hb]
  have hq : (2 - 2 * δ + δ ^ 2 : ℝ) ≠ 0 := by nlinarith only [sq_nonneg δ, hδ0, hδ1, sq_nonneg (δ - 1)]
  have hmul : ((2 - 2 * δ + δ ^ 2 : ℝ) : ℂ) * ((√2 * (2 * δ - δ ^ 2) / (2 - 2 * δ + δ ^ 2) : ℝ) : ℂ) =
      ((√2 * (2 * δ - δ ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  have e1 : (1 - ((1 - δ : ℝ) : ℂ) ^ 2 * (((√2 : ℂ) - Complex.cosh ((π : ℂ) * b)) /
      ((√2 : ℂ) + Complex.cosh ((π : ℂ) * b)))) * ((√2 : ℂ) + Complex.cosh ((π : ℂ) * b)) =
      ((√2 : ℂ) + Complex.cosh ((π : ℂ) * b)) -
        ((1 - δ : ℝ) : ℂ) ^ 2 * ((√2 : ℂ) - Complex.cosh ((π : ℂ) * b)) := by
    field_simp
  rw [e1, mul_add, hmul]
  push_cast
  ring

/-- `|sinh t| = sinh |t|`. -/
lemma upperIbp_abs_sinh (t : ℝ) : |Real.sinh t| = Real.sinh |t| := by
  rcases abs_cases t with ⟨h, h0⟩ | ⟨h, h0⟩
  · rw [h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h0)]
  · rw [h, Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h0.le)]

/-- `κ(t₀) cosh t ≤ |sinh t|` for `|t| ≥ t₀ > 0`, `κ(t₀) = (1 - e^{-2t₀})/(1 + e^{-2t₀})` (a `tanh t₀`). -/
lemma upperIbp_sinh_ge {t₀ t : ℝ} (_ht₀ : 0 < t₀) (ht : t₀ ≤ |t|) :
    (1 - Real.exp (-(2 * t₀))) / (1 + Real.exp (-(2 * t₀))) * Real.cosh t ≤ |Real.sinh t| := by
  rw [upperIbp_abs_sinh, ← Real.cosh_abs]
  set y : ℝ := |t|
  set x₀ : ℝ := Real.exp (-(2 * t₀)) with hx₀
  have hx₀pos : 0 < x₀ := Real.exp_pos _
  have hq : Real.exp (-y) ^ 2 ≤ x₀ := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hpq : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have hp : 0 < Real.exp y := Real.exp_pos _
  have hqpos : 0 < Real.exp (-y) := Real.exp_pos _
  rw [Real.cosh_eq, Real.sinh_eq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have key : Real.exp (-y) ≤ x₀ * Real.exp y := by
    nlinarith only [hq, hpq, hp, hqpos]
  nlinarith only [key, hpq, hp, hqpos, hx₀pos]

lemma upperIbp_reg_lower {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 40 → ∀ b ∈ bandUpper (1 / 16), ρ₀ ≤ |b.re| →
      (1 - ((1 - δ : ℝ) : ℂ) * zetaD b).im ≠ 0 ∧ c ≤ ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b‖ := by
  have hpi := Real.pi_pos
  set κ : ℝ := (1 - Real.exp (-(2 * (π * ρ₀)))) / (1 + Real.exp (-(2 * (π * ρ₀)))) with hκ
  have hκpos : 0 < κ := by
    refine div_pos ?_ (by positivity)
    have h0 := Real.exp_lt_exp.mpr (show -(2 * (π * ρ₀)) < 0 by nlinarith [mul_pos hpi hρ₀])
    rw [Real.exp_zero] at h0
    linarith
  refine ⟨κ / (8 * (√2 + 1)), by positivity, ?_⟩
  intro δ hδ0 hδ40 b hb hρ
  have hδ1 : δ < 1 := by linarith
  have hb32 : b ∈ bandUpper (3 / 32) := by
    have : |b.im - 1 / 2| < 1 / 16 := hb
    change |b.im - 1 / 2| < 3 / 32
    linarith
  have hb_strip : b ∈ imStrip := by
    have h := abs_lt.mp (show |b.im - 1 / 2| < 1 / 16 from hb)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨hden_lo, hden_hi⟩ := norm_sqrt2_add_cosh_bounds hb32
  set C : ℂ := Complex.cosh ((π : ℂ) * b) with hC
  have hcosh_pos : 0 < Real.cosh (π * b.re) := Real.cosh_pos _
  have hden : (√2 : ℂ) + C ≠ 0 := by
    intro h
    rw [hC] at h
    rw [h, norm_zero] at hden_lo
    linarith
  set s' : ℝ := √2 * (2 * δ - δ ^ 2) / (2 - 2 * δ + δ ^ 2) with hs'
  have hq : 0 < 2 - 2 * δ + δ ^ 2 := by nlinarith only [sq_nonneg (δ - 1)]
  have hid := reg_identity hδ0 hδ1 hb_strip hden
  have hy : |b.im - 1 / 2| ≤ 1 / 16 := (show |b.im - 1 / 2| < 1 / 16 from hb).le
  have hcosy : 1 / 2 ≤ Real.cos (π * (b.im - 1 / 2)) := by
    have hcos16 : 1 / 2 ≤ Real.cos (π / 16) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    have h1 : |π * (b.im - 1 / 2)| ≤ π / 16 := by
      rw [abs_mul, abs_of_pos hpi]
      calc π * |b.im - 1 / 2| ≤ π * (1 / 16) := mul_le_mul_of_nonneg_left hy hpi.le
        _ = π / 16 := by ring
    rw [← Real.cos_abs (π * (b.im - 1 / 2))]
    exact hcos16.trans (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h1)
  have hImC : C.im = Real.sinh (π * b.re) * Real.cos (π * (b.im - 1 / 2)) := by
    rw [hC, im_cosh']
    have h1 : (π * b : ℂ).re = π * b.re := by simp
    have h2 : (π * b : ℂ).im = π * b.im := by simp
    rw [h1, h2, show π * b.im = π * (b.im - 1 / 2) + π / 2 by ring, Real.sin_add_pi_div_two]
  have hπρ : π * ρ₀ ≤ |π * b.re| := by
    rw [abs_mul, abs_of_pos hpi]; exact mul_le_mul_of_nonneg_left hρ hpi.le
  have hsinh_ne : Real.sinh (π * b.re) ≠ 0 := by
    intro h
    rw [Real.sinh_eq_zero] at h
    rw [h, abs_zero] at hπρ
    nlinarith [mul_pos hpi hρ₀]
  have hImC_ne : C.im ≠ 0 := by
    rw [hImC]
    exact mul_ne_zero hsinh_ne (by linarith)
  have hImC_ge : (1 / 2) * |Real.sinh (π * b.re)| ≤ |C.im| := by
    rw [hImC, abs_mul, abs_of_pos (by linarith : 0 < Real.cos (π * (b.im - 1 / 2)))]
    nlinarith only [hcosy, abs_nonneg (Real.sinh (π * b.re))]
  have hκcosh : κ * Real.cosh (π * b.re) ≤ |Real.sinh (π * b.re)| :=
    upperIbp_sinh_ge (by positivity) hπρ
  constructor
  · intro him
    set w : ℂ := 1 - ((1 - δ : ℝ) : ℂ) * zetaD b with hw
    have hζim : (zetaD b).im = 0 := by
      have h0 : w.im = -((1 - δ) * (zetaD b).im) := by
        rw [hw]; simp
      rw [h0] at him
      have h1 : (1 - δ) ≠ 0 := by linarith
      have : (1 - δ) * (zetaD b).im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left h1
    set X : ℂ := 1 - ((1 - δ : ℝ) : ℂ) ^ 2 * zetaD b ^ 2 with hX
    have hXim : X.im = 0 := by
      rw [hX]
      simp [pow_two, Complex.sub_im, Complex.mul_im, hζim]
    have him_eq := congrArg Complex.im hid
    have hre_eq := congrArg Complex.re hid
    simp only [Complex.mul_im, Complex.mul_re, hXim, Complex.add_im, Complex.add_re, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, add_zero, zero_add, sub_zero] at him_eq hre_eq
    have hXre : X.re = 2 - 2 * δ + δ ^ 2 := by
      have h0 : (X.re - (2 - 2 * δ + δ ^ 2)) * C.im = 0 := by
        have h' : X.re * C.im = (2 - 2 * δ + δ ^ 2) * C.im := by
          simpa [Complex.ofReal_im, Complex.ofReal_re] using him_eq
        linarith
      have := (mul_eq_zero.mp h0).resolve_right hImC_ne
      linarith
    have h3 : X.re * (√2 + C.re) = (2 - 2 * δ + δ ^ 2) * (C.re + s') := by
      simpa [Complex.ofReal_im, Complex.ofReal_re] using hre_eq
    rw [hXre] at h3
    have h4 : s' = √2 := by
      have := mul_left_cancel₀ hq.ne' (show (2 - 2 * δ + δ ^ 2) * (√2 + C.re) =
        (2 - 2 * δ + δ ^ 2) * (C.re + s') by linarith)
      linarith
    have h5 : s' < √2 := by
      rw [hs', div_lt_iff₀ hq]
      have hs2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
      have h1δ : 0 < 1 - δ := by linarith
      have hpos : 0 < √2 * (2 * (1 - δ) ^ 2) := mul_pos hs2 (by positivity)
      nlinarith only [hpos]
    linarith
  · set w : ℂ := 1 - ((1 - δ : ℝ) : ℂ) * zetaD b with hw
    have hz3 : ‖zetaD b‖ ≤ 3 := (norm_zetaD_bounds_band hb32).2
    have h1p : ‖1 + ((1 - δ : ℝ) : ℂ) * zetaD b‖ ≤ 4 := by
      calc ‖1 + ((1 - δ : ℝ) : ℂ) * zetaD b‖
          ≤ ‖(1 : ℂ)‖ + ‖((1 - δ : ℝ) : ℂ) * zetaD b‖ := norm_add_le _ _
        _ = 1 + (1 - δ) * ‖zetaD b‖ := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        _ ≤ 1 + 1 * 3 := by nlinarith [norm_nonneg (zetaD b)]
        _ = 4 := by norm_num
    have hfac : 1 - ((1 - δ : ℝ) : ℂ) ^ 2 * zetaD b ^ 2 =
        (1 - ((1 - δ : ℝ) : ℂ) * zetaD b) * (1 + ((1 - δ : ℝ) : ℂ) * zetaD b) := by ring
    have hX4 : ‖1 - ((1 - δ : ℝ) : ℂ) ^ 2 * zetaD b ^ 2‖ ≤ 4 * ‖w‖ := by
      rw [hfac, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right h1p (norm_nonneg _)
    have hnorm := congrArg norm hid
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] at hnorm
    have hq1 : 1 ≤ 2 - 2 * δ + δ ^ 2 := by nlinarith only [sq_nonneg δ, hδ0, hδ1]
    have hCs : |C.im| ≤ ‖C + ((s' : ℝ) : ℂ)‖ := by
      have := Complex.abs_im_le_norm (C + ((s' : ℝ) : ℂ))
      simpa using this
    have hX_lb : |C.im| ≤ ‖1 - ((1 - δ : ℝ) : ℂ) ^ 2 * zetaD b ^ 2‖ * ‖(√2 : ℂ) + C‖ := by
      rw [hnorm]
      calc |C.im| ≤ ‖C + ((s' : ℝ) : ℂ)‖ := hCs
        _ = 1 * ‖C + ((s' : ℝ) : ℂ)‖ := (one_mul _).symm
        _ ≤ (2 - 2 * δ + δ ^ 2) * ‖C + ((s' : ℝ) : ℂ)‖ :=
            mul_le_mul_of_nonneg_right hq1 (norm_nonneg _)
    have hdenle : ‖(√2 : ℂ) + C‖ ≤ (√2 + 1) * Real.cosh (π * b.re) := hden_hi
    have hs21 : 0 < √2 + 1 := by positivity
    have hchain : (1 / 2) * (κ * Real.cosh (π * b.re)) ≤ 4 * ‖w‖ * ((√2 + 1) * Real.cosh (π * b.re)) := by
      calc (1 / 2) * (κ * Real.cosh (π * b.re)) ≤ (1 / 2) * |Real.sinh (π * b.re)| :=
            mul_le_mul_of_nonneg_left hκcosh (by norm_num)
        _ ≤ |C.im| := hImC_ge
        _ ≤ ‖1 - ((1 - δ : ℝ) : ℂ) ^ 2 * zetaD b ^ 2‖ * ‖(√2 : ℂ) + C‖ := hX_lb
        _ ≤ (4 * ‖w‖) * ((√2 + 1) * Real.cosh (π * b.re)) :=
            mul_le_mul hX4 hdenle (norm_nonneg _) (by positivity)
    have h2 : (1 / 2) * κ * Real.cosh (π * b.re) ≤ (4 * (√2 + 1) * ‖w‖) * Real.cosh (π * b.re) := by
      nlinarith only [hchain]
    have h3 := le_of_mul_le_mul_right h2 hcosh_pos
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h3]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.upperIbp_reg_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_reg_lower

end

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
