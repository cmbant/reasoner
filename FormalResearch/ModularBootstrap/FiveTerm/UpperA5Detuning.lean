module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperDetuning
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3a

/-!
# C14: replacing the macroscopic slit amplitudes by their undetuned values
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5Detuning

open OuterStrip

private theorem abs_sub_one_le_abs_pow_four_sub_one {u : ℝ} (hu : 0 ≤ u) :
    |u - 1| ≤ |u ^ 4 - 1| := by
  have hsum : 1 ≤ u ^ 3 + u ^ 2 + u + 1 :=
    le_add_of_nonneg_left (by positivity)
  rw [show u ^ 4 - 1 = (u - 1) * (u ^ 3 + u ^ 2 + u + 1) by ring, abs_mul,
    abs_of_nonneg (zero_le_one.trans hsum)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum (abs_nonneg (u - 1))

/-- The slit value of the detuning modulus differs from one by at most `2δ y²`. -/
theorem norm_mEps_slit_near_one {δ y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    |‖mEps δ (Complex.I * (y : ℂ))‖ - 1| ≤ 2 * δ * y ^ 2 := by
  refine (abs_sub_one_le_abs_pow_four_sub_one (norm_nonneg _)).trans ?_
  rw [norm_mEps_slit_pow4 hy.1 hy.2 hδ₀ hδ₁]
  set B : ℝ := 1 + (1 - δ) ^ 2 * y ^ 2
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hBp := zero_lt_one.trans_le hB
  rw [div_sub_one hBp.ne', abs_div, abs_of_pos hBp]
  have hsplit : 1 + y ^ 2 - B = (2 * δ - δ ^ 2) * y ^ 2 := by
    dsimp only [B]
    ring
  rw [hsplit]
  have hδ : 0 ≤ 2 * δ - δ ^ 2 := by
    nlinarith only [mul_nonneg hδ₀.le (sub_nonneg.mpr hδ₁.le), hδ₀]
  rw [abs_of_nonneg (mul_nonneg hδ (sq_nonneg _)), div_le_iff₀ hBp]
  have hprod := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 * δ * y ^ 2 by positivity)
  nlinarith only [hprod, mul_nonneg (sq_nonneg δ) (sq_nonneg y)]

/-- On `y ≥ y₀ > 0` the arc value of the detuning modulus differs from one by
order `δ`, with a constant depending only on `y₀`. -/
theorem norm_mEps_arc_near_one {δ y y₀ : ℝ} (hy₀ : 0 < y₀) (hy : y₀ ≤ y)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    |‖mEps δ (starRingEnd ℂ (wPt y))‖ - 1| ≤ (4 + (y₀ ^ 2)⁻¹) * δ := by
  have hypos := hy₀.trans_le hy
  refine (abs_sub_one_le_abs_pow_four_sub_one (norm_nonneg _)).trans ?_
  rw [norm_mEps_arc_pow4 hypos hδ₀ hδ₁]
  set B := δ ^ 2 + (2 - δ) ^ 2 * y ^ 2
  have h₂ : 1 ≤ (2 - δ) ^ 2 := by nlinarith only [hδ₁, sq_nonneg (1 - δ)]
  have hB : y ^ 2 ≤ B := by
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg y), sq_nonneg δ]
  have hB₀ := (pow_pos hypos 2).trans_le hB
  have hsplit : 4 * y ^ 2 - B = (4 * δ - δ ^ 2) * y ^ 2 - δ ^ 2 := by
    dsimp only [B]
    ring
  rw [div_sub_one hB₀.ne', abs_div, abs_of_pos hB₀, hsplit, div_le_iff₀ hB₀]
  have hδ : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ₀.le (sub_nonneg.mpr hδ₁.le)]
  have hδ' : 0 ≤ 4 * δ - δ ^ 2 := by linarith only [hδ, hδ₀]
  have hnum : |(4 * δ - δ ^ 2) * y ^ 2 - δ ^ 2| ≤ 4 * δ * y ^ 2 + δ := by
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg (mul_nonneg hδ' (sq_nonneg y)), abs_of_nonneg (sq_nonneg δ)]
    nlinarith only [hδ, mul_nonneg (sq_nonneg δ) (sq_nonneg y)]
  have hyB : y₀ ^ 2 ≤ B := (pow_le_pow_left₀ hy₀.le hy 2).trans hB
  refine hnum.trans ?_
  have hfirst := mul_le_mul_of_nonneg_left hB (show 0 ≤ 4 * δ by positivity)
  have hsecond : δ ≤ (y₀ ^ 2)⁻¹ * δ * B := by
    rw [show (y₀ ^ 2)⁻¹ * δ * B = δ * B / y₀ ^ 2 by ring, le_div_iff₀ (pow_pos hy₀ 2)]
    exact mul_le_mul_of_nonneg_left hyB hδ₀.le
  linarith only [hfirst, hsecond]

/-- General-weight slit modulus product (`cts:upper-vac`, `ctu:moduli`): multiplying `|F_δ^{(D)}(i y)|`
by the positive slit weight `D.Wslit y` removes the outer factor from the modulus. -/
theorem slit_modulus_productOf (D : OuterStripDatum) {δ y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hW : 0 < D.Wslit y) :
    D.Wslit y * ‖fDelta D.Gout δ (Complex.I * (y : ℂ))‖ =
      (1 - y ^ 2) * ‖mEps δ (Complex.I * (y : ℂ))‖ := by
  have hypos := hy.1
  have hyone := hy.2
  have hGn : ‖D.Gout (Complex.I * (y : ℂ))‖ = D.Wslit y := by
    rw [D.gout_polar y hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW,
      Complex.norm_exp]
    simp
  have hreal : (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 = ((1 - y ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  have hySq : 0 ≤ 1 - y ^ 2 := by nlinarith only [hypos, hyone, mul_lt_mul_of_pos_left hyone hypos]
  unfold fDelta fStar
  rw [norm_mul, norm_div, hGn, hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hySq]
  field_simp

/-- Multiplication by the slit weight removes the outer factor from the modulus. -/
theorem slit_modulus_product {δ y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Wslit y * ‖fDelta Gout δ (Complex.I * (y : ℂ))‖ =
      (1 - y ^ 2) * ‖mEps δ (Complex.I * (y : ℂ))‖ :=
  slit_modulus_productOf virasoroOuterStripDatum hy (Wslit_pos' hy)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Detuning.norm_mEps_slit_near_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_mEps_slit_near_one

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Detuning.norm_mEps_arc_near_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_mEps_arc_near_one

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Detuning.slit_modulus_productOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slit_modulus_productOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Detuning.slit_modulus_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slit_modulus_product

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5Detuning
