module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeCompare
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuBranch

/-!
# The regulariser quotient `ρ_δ` is `1 + O(δ)` (Lipschitz in `δ`; C11 (2), `cts:regI-vdC`)

On the real edge, `ρ_δ(s)² = W(s)` where `W` is the holomorphic factor of `upperCfu_regularizer_quotient`
(`‖W - 1‖ ≤ Cδ`, `‖W - 1‖ < 1/2`).  The sign of the square root is fixed by an argument count:
`ρ = exp z` with `Im z ∈ (-π/2, 3π/4)` (`arg(s + iσ)/2 ∈ [0, π/4)` and the principal arguments of
`1 - (1-δ)ζ_D`, `1 - ζ_D` lie in `(-π/2, π/2)`), and `Re ρ² > 1/2` then forces `Re ρ > 0`.  Hence
`‖ρ_δ - 1‖ ≤ ‖W - 1‖ ≤ C δ`.  This is the uniform-in-`s` (no `δ/y` loss) comparison the `B0ev` clause needs.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

lemma re_exp_pos_of_sq {z : ℂ} (h1 : -(π / 2) < z.im) (h2 : z.im < 3 * π / 4)
    (h : 0 < ((Complex.exp z) ^ 2).re) : 0 < (Complex.exp z).re := by
  have hpi := Real.pi_pos
  rw [← Complex.exp_nat_mul, Complex.exp_re] at h
  rw [Complex.exp_re]
  by_contra hneg
  replace hneg := not_lt.mp hneg
  have hc : Real.cos z.im ≤ 0 := by
    by_contra hc
    replace hc := not_le.mp hc
    exact absurd hneg (not_le.mpr (mul_pos (Real.exp_pos _) hc))
  have hge : π / 2 ≤ z.im := by
    by_contra hlt
    replace hlt := not_le.mp hlt
    exact absurd hc (not_le.mpr (Real.cos_pos_of_mem_Ioo ⟨h1, hlt⟩))
  have h2c : Real.cos (((2 : ℕ) : ℂ) * z).im ≤ 0 := by
    have : (((2 : ℕ) : ℂ) * z).im = 2 * z.im := by simp
    rw [this]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have : (((2 : ℕ) : ℂ) * z).re = 2 * z.re := by simp
  rw [this] at h
  nlinarith [Real.exp_pos (2 * z.re), h2c]

lemma cpow_half_sq (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
  have := Complex.cpow_nat_inv_pow x (n := 2) (by norm_num)
  rwa [show ((2 : ℕ) : ℂ)⁻¹ = (1 / 2 : ℂ) by norm_num] at this

lemma cpow_neg_half_sq (x : ℂ) : (x ^ (-(1 / 2 : ℂ))) ^ 2 = x⁻¹ := by
  rw [Complex.cpow_neg, inv_pow, cpow_half_sq]


/-- `ρ = exp z` with `Im z ∈ (-π/2, 3π/4)`, hence `Re ρ > 0` as soon as `Re ρ² > 0`. -/
lemma regQuot_re_pos {δ σ s : ℝ} {b : ℂ} (hs : 0 < s) (hσ : 0 ≤ σ)
    (hu : 0 < (1 - ((1 - δ : ℝ) : ℂ) * zetaD b).re) (hv : 0 < (1 - zetaD b).re)
    (hsq : 0 < ((regQuot δ σ s b) ^ 2).re) : 0 < (regQuot δ σ s b).re := by
  have hpi := Real.pi_pos
  set u : ℂ := 1 - ((1 - δ : ℝ) : ℂ) * zetaD b with hudef
  set v' : ℂ := 1 - zetaD b with hvdef
  have hu0 : u ≠ 0 := fun h => by rw [h] at hu; simp at hu
  have hv0 : v' ≠ 0 := fun h => by rw [h] at hv; simp at hv
  have hsσ : (s : ℂ) + σ * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs0 : ((√s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  have hexp : regQuot δ σ s b = Complex.exp
      (Complex.log ((s : ℂ) + σ * Complex.I) * (1 / 2 : ℂ) - Complex.log ((√s : ℝ) : ℂ) +
        starRingEnd ℂ (Complex.log u * (-(1 / 2 : ℂ)) + Complex.log v' * (1 / 2 : ℂ))) := by
    unfold regQuot
    have e : Complex.exp (Complex.log ((√s : ℝ) : ℂ)) = ((√s : ℝ) : ℂ) := Complex.exp_log hs0
    rw [Complex.cpow_def_of_ne_zero hsσ, Complex.cpow_def_of_ne_zero hu0, Complex.cpow_def_of_ne_zero hv0,
      Complex.exp_add, Complex.exp_sub, e, Complex.exp_conj, Complex.exp_add]
  have hargs : (Complex.log ((s : ℂ) + σ * Complex.I) * (1 / 2 : ℂ) - Complex.log ((√s : ℝ) : ℂ) +
        starRingEnd ℂ (Complex.log u * (-(1 / 2 : ℂ)) + Complex.log v' * (1 / 2 : ℂ))).im =
      Complex.arg ((s : ℂ) + σ * Complex.I) / 2 + Complex.arg u / 2 - Complex.arg v' / 2 := by
    have h0 : Complex.arg ((√s : ℝ) : ℂ) = 0 :=
      Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg _)
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.conj_im, Complex.log_re,
      Complex.log_im, h0, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im]
    norm_num
    ring
  have hasσ0 : 0 ≤ Complex.arg ((s : ℂ) + σ * Complex.I) := by
    rw [Complex.arg_nonneg_iff]; simpa using hσ
  have hasσ1 : |Complex.arg ((s : ℂ) + σ * Complex.I)| < π / 2 := by
    rw [Complex.abs_arg_lt_pi_div_two_iff]; left; simpa using hs
  have hau := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu)
  have hav := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv)
  rw [abs_lt] at hasσ1 hau hav
  rw [hexp] at hsq ⊢
  refine re_exp_pos_of_sq ?_ ?_ hsq
  · rw [hargs]; linarith [hasσ1.1, hau.1, hav.2]
  · rw [hargs]; linarith [hasσ1.2, hau.2, hav.1]


/-- `ρ_δ(s)² = W(s)`: the algebraic identity behind `upperCfu_regularizer_quotient`, on the real edge
(`ζ_D(b) = (1 - iy)/(1 + iy)`). -/
lemma regQuot_sq {δ σ s y : ℝ} {b W : ℂ} (hs : 0 < s) (hy0 : 0 < y) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hζ : zetaD b = starRingEnd ℂ (wPt y))
    (hW : ((2 / (2 - δ) : ℝ) : ℂ) * (y : ℂ) * ((s : ℂ) + σ * Complex.I) =
      (s : ℂ) * ((y : ℂ) + ((δ / (2 - δ) : ℝ) : ℂ) * Complex.I) * W) :
    (regQuot δ σ s b) ^ 2 = W := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hy0c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  have hδ2 : (2 : ℝ) - δ ≠ 0 := by linarith
  have h1y : (1 - Complex.I * (y : ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h1y' : (1 + Complex.I * (y : ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hw : starRingEnd ℂ (starRingEnd ℂ (wPt y)) = wPt y := Complex.conj_conj _
  have hwe : wPt y = (1 + Complex.I * (y : ℂ)) / (1 - Complex.I * (y : ℂ)) := wPt_eq y
  -- the quotient factor is nonzero
  have hdpos : 0 < δ / (2 - δ) := div_pos hδ0 (by linarith)
  have hq : (y : ℂ) + ((δ / (2 - δ) : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.zero_im] at this
    linarith
  have hu : (1 - ((1 - δ : ℝ) : ℂ) * wPt y) ≠ 0 := by
    rw [hwe]
    intro h
    have h2 : (1 - Complex.I * (y : ℂ)) - ((1 - δ : ℝ) : ℂ) * (1 + Complex.I * (y : ℂ)) = 0 := by
      field_simp at h; linear_combination h
    have := congrArg Complex.re h2
    simp at this; linarith
  unfold regQuot
  rw [mul_pow, div_pow, cpow_half_sq, ← map_pow, mul_pow, cpow_neg_half_sq, cpow_half_sq, map_mul, map_inv₀,
    hζ]
  simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, hw]
  rw [← Complex.ofReal_pow, Real.sq_sqrt hs.le]
  have hWeq : W = ((2 / (2 - δ) : ℝ) : ℂ) * (y : ℂ) * ((s : ℂ) + σ * Complex.I) /
      ((s : ℂ) * ((y : ℂ) + ((δ / (2 - δ) : ℝ) : ℂ) * Complex.I)) := by
    rw [eq_div_iff (mul_ne_zero hs0 hq)]; linear_combination -hW
  have hδ2c : (2 : ℂ) - δ ≠ 0 := by exact_mod_cast hδ2
  have hq' : (y : ℂ) + (δ : ℂ) / (2 - δ) * Complex.I ≠ 0 := by push_cast at hq; exact hq
  have hu' : 1 - (1 - (δ : ℂ)) * wPt y ≠ 0 := by push_cast at hu; exact hu
  have hden : (2 - (δ : ℂ)) * (y : ℂ) + Complex.I * δ ≠ 0 := by
    have : (2 - (δ : ℂ)) * (y : ℂ) + Complex.I * δ = (2 - δ) * ((y : ℂ) + (δ : ℂ) / (2 - δ) * Complex.I) := by
      field_simp
    rw [this]; exact mul_ne_zero hδ2c hq'
  have key : (1 - wPt y) * ((2 - (δ : ℂ)) * (y : ℂ) + Complex.I * δ) =
      2 * y * (1 - (1 - (δ : ℂ)) * wPt y) := by
    rw [hwe]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hWeq]
  push_cast at hWeq ⊢
  generalize wPt y = w at *
  field_simp
  linear_combination (↑s + ↑σ * Complex.I) * key


/-- **Lipschitz-in-`δ` regulariser quotient on the real edge.**  If `W` is the quotient of
`upperCfu_regularizer_quotient` at the real-edge point (`ζ_D(b) = conj (wPt y)`, `y ∈ (0,1)`), `‖W - 1‖ < 1/2`,
then `‖ρ_δ(s) - 1‖ ≤ ‖W - 1‖` (so `≤ Cδ` there).  Class: proved. -/
theorem regQuot_close {δ σ s y : ℝ} {b W : ℂ} (hs : 0 < s) (hσ : 0 ≤ σ) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hζ : zetaD b = starRingEnd ℂ (wPt y))
    (hW : ((2 / (2 - δ) : ℝ) : ℂ) * (y : ℂ) * ((s : ℂ) + σ * Complex.I) =
      (s : ℂ) * ((y : ℂ) + ((δ / (2 - δ) : ℝ) : ℂ) * Complex.I) * W)
    (hW1 : ‖W - 1‖ < 1 / 2) : ‖regQuot δ σ s b - 1‖ ≤ ‖W - 1‖ := by
  have hsq := regQuot_sq hs hy.1 hδ0 hδ1 hζ hW
  have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  have hre : (zetaD b).re = (1 - y ^ 2) / (1 + y ^ 2) := by rw [hζ, Complex.conj_re, re_wPt]
  have hre0 : 0 < (zetaD b).re := by rw [hre]; exact div_pos hy1 hy2
  have hre1 : (zetaD b).re < 1 := by
    rw [hre, div_lt_one hy2]; nlinarith [hy.1]
  have hu : 0 < (1 - ((1 - δ : ℝ) : ℂ) * zetaD b).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    nlinarith [mul_pos (sub_pos.mpr hδ1) hre0, mul_lt_mul_of_pos_right (show (1 - δ) < 1 by linarith) hre0]
  have hv : 0 < (1 - zetaD b).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hWre : 0 < (W).re := by
    have := Complex.abs_re_le_norm (W - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    have := (abs_le.mp this).1
    linarith
  have hrpos : 0 < (regQuot δ σ s b).re := regQuot_re_pos hs hσ hu hv (by rw [hsq]; exact hWre)
  have hfac : (regQuot δ σ s b - 1) * (regQuot δ σ s b + 1) = W - 1 := by
    linear_combination hsq
  have hge : 1 ≤ ‖regQuot δ σ s b + 1‖ := by
    have := Complex.re_le_norm (regQuot δ σ s b + 1)
    rw [Complex.add_re, Complex.one_re] at this
    linarith
  calc ‖regQuot δ σ s b - 1‖ = ‖regQuot δ σ s b - 1‖ * 1 := (mul_one _).symm
    _ ≤ ‖regQuot δ σ s b - 1‖ * ‖regQuot δ σ s b + 1‖ := by gcongr
    _ = ‖W - 1‖ := by rw [← norm_mul, hfac]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.regQuot_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regQuot_close

end FormalResearch.ModularBootstrap.FiveTerm
