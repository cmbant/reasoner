module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidPoint
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandTarget
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Dphi

/-!
# FIVE-U package E1, the comb amplitude near the tip (Lemma C11 (1), `cts:design`, middle band)

For `ξ_* < x ≤ ξ_* + 1`, `y = y(x)`: `π (x - ξ_*)/(C_1 + √2) ≤ y² ≤ C_y (x - ξ_*)` (`yOfX_sq_ge`, `yOfX_sq_le'`); the slit weight is bounded,
`W_slit(y) ≤ M_W` for `0 < y ≤ 1/2` (`Wslit_le`); and `combAmp_δ(x) R_δ(x) ≥ a_0 / y` for `0 < δ ≤ y ≤ 1/2`
(`comb_lower`, from `combAmp_mul_Rdel`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

lemma yOfX_sq_eq {x : ℝ} (hx : xiStar ≤ x) :
    yOfX x ^ 2 = (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) := by
  unfold yOfX
  have h : √2 ≤ Real.cosh (π * x) := by
    rw [← cosh_pi_xiStar]
    have h1 : 0 < π * xiStar := mul_pos Real.pi_pos xiStar_pos
    exact Real.cosh_le_cosh.2 (by
      rw [abs_of_pos h1, abs_of_pos (lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hx Real.pi_pos.le))]
      exact mul_le_mul_of_nonneg_left hx Real.pi_pos.le)
  exact Real.sq_sqrt (div_nonneg (by linarith) (by positivity))

/-- `y(x)² ≥ π (x - ξ_*)/(cosh(π(ξ_*+1)) + √2)` for `ξ_* < x ≤ ξ_* + 1`. -/
lemma yOfX_sq_ge {x : ℝ} (hx : xiStar < x) (hr : x - xiStar ≤ 1) :
    π * (x - xiStar) / (C1c + √2) ≤ yOfX x ^ 2 := by
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hC := cosh_le_C1 hx hr
  set t : ℝ := π * (x - xiStar) with ht
  have ht0 : 0 ≤ t := by rw [ht]; nlinarith
  have hπx : π * x = π * xiStar + t := by rw [ht]; ring
  have hcosh : √2 + t ≤ Real.cosh (π * x) := by
    rw [hπx, Real.cosh_add]
    have h1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
    have h2 : t ≤ Real.sinh t := Real.self_le_sinh_iff.mpr ht0
    have h3 : 0 ≤ Real.cosh (π * xiStar) := (Real.cosh_pos _).le
    rw [sinh_pi_mul_xiStar, cosh_pi_xiStar]
    nlinarith only [h1, h2, h3, Real.sqrt_nonneg 2]
  have hc : √2 < Real.cosh (π * x) := by
    have : 0 < t := by rw [ht]; exact mul_pos hpi (by linarith)
    linarith only [hcosh, this]
  have hc' : 0 < Real.cosh (π * x) + √2 := by linarith
  rw [yOfX_sq_eq hx.le, div_le_div_iff₀ (by linarith [hC, hs2, Real.cosh_pos (π * x)]) hc']
  have h1 : t ≤ Real.cosh (π * x) - √2 := by linarith only [hcosh]
  have h2 : Real.cosh (π * x) + √2 ≤ C1c + √2 := by linarith only [hC]
  have h3 := mul_le_mul h1 h2 hc'.le (by linarith only [ht0, h1])
  nlinarith only [h3, ht0, h2]

/-- `y(x)² ≤ C_y (x - ξ_*)` for `ξ_* < x ≤ ξ_* + 1`, with `C_y = C_1 π (S_1 + 1)/8`. -/
lemma yOfX_sq_le' {x : ℝ} (hx : xiStar < x) (hr : x - xiStar ≤ 1) :
    yOfX x ^ 2 ≤ C1c * π * (S1c + 1) / 8 * (x - xiStar) := by
  have h2 := yOfX_sq_le hx
  have h3 := Dx_sq_le hx hr
  linarith only [h2, h3]

lemma xOf_le {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 2) : xOf y ≤ Real.arsinh 3 / π := by
  unfold xOf
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply Real.arsinh_le_arsinh.mpr
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  unfold uSlit
  have h1 : 0 < 1 - y ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hy, hy0, h1, mul_pos hy0 hy0]

/-- **The slit weight is bounded near the tip**: `W_slit(y) ≤ M_W` for `0 < y ≤ 1/2`. -/
lemma Wslit_le : ∃ MW : ℝ, 0 < MW ∧ ∀ y : ℝ, 0 < y → y ≤ 1 / 2 → Wslit y ≤ MW := by
  have hξ := xiStar_pos
  have hpi := Real.pi_pos
  set e0 : ℝ := 1 - Real.exp (-(4 * π * xiStar)) with he0
  have he0p : 0 < e0 := by
    rw [he0, sub_pos]
    have := Real.exp_lt_exp.mpr (show -(4 * π * xiStar) < 0 by nlinarith)
    simpa using this
  set Xm : ℝ := Real.arsinh 3 / π with hXm
  have hXm0 : 0 < Xm := div_pos (Real.arsinh_pos_iff.mpr (by norm_num)) hpi
  refine ⟨√(Xm / xiStar) / e0 ^ 2 * 2, by positivity, fun y hy0 hy => ?_⟩
  have hy1 : y < 1 := by linarith
  have hxp : 0 < xOf y := xOf_pos ⟨hy0, hy1⟩
  have hxle := xOf_le hy0 hy
  unfold Wslit
  rw [← he0]
  have hA : √(xOf y / xiStar) ≤ √(Xm / xiStar) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hxle hξ.le)
  have hB0 : 0 ≤ (1 - Real.exp (-(4 * π * xOf y))) / e0 := by
    apply div_nonneg _ he0p.le
    rw [sub_nonneg]; apply Real.exp_le_one_iff.mpr; nlinarith
  have hB1 : (1 - Real.exp (-(4 * π * xOf y))) / e0 ≤ 1 / e0 := by
    apply div_le_div_of_nonneg_right _ he0p.le
    have := Real.exp_pos (-(4 * π * xOf y)); linarith
  have hB2 : ((1 - Real.exp (-(4 * π * xOf y))) / e0) ^ 2 ≤ (1 / e0) ^ 2 := pow_le_pow_left₀ hB0 hB1 2
  have hD : 1 / 2 ≤ (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4) := by
    have h1 : 1 ≤ √(1 + 6 * y ^ 2 + y ^ 4) := by
      rw [Real.one_le_sqrt]; nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
    have h3 : 3 / 4 ≤ 1 - y ^ 2 := by nlinarith only [hy, hy0]
    calc (1 : ℝ) / 2 ≤ 3 / 4 * 1 := by norm_num
      _ ≤ (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4) := mul_le_mul h3 h1 (by norm_num) (by linarith)
  have hD0 : 0 < (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4) := by linarith
  have hsq : 0 ≤ √(xOf y / xiStar) := Real.sqrt_nonneg _
  rw [div_le_iff₀ hD0]
  have h1 : √(xOf y / xiStar) * ((1 - Real.exp (-(4 * π * xOf y))) / e0) ^ 2 ≤ √(Xm / xiStar) * (1 / e0) ^ 2 :=
    mul_le_mul hA hB2 (sq_nonneg _) (Real.sqrt_nonneg _)
  have h2 : √(Xm / xiStar) * (1 / e0) ^ 2 = √(Xm / xiStar) / e0 ^ 2 := by field_simp
  have h3 : 0 ≤ √(Xm / xiStar) / e0 ^ 2 := by positivity
  nlinarith only [h1, h2, hD, h3]

/-- **`combAmp_δ(x) R_δ(x) ≥ a_0/y`** for `0 < δ ≤ y(x) ≤ 1/2`. -/
lemma comb_lower : ∃ a0 : ℝ, 0 < a0 ∧ ∀ δ x : ℝ, 0 < δ → xiStar < x → δ ≤ yOfX x → yOfX x ≤ 1 / 2 →
    a0 / yOfX x ≤ combAmp δ x * Rdel δ x := by
  obtain ⟨MW, hMW, hW⟩ := Wslit_le
  refine ⟨48 / (25 * MW), by positivity, fun δ x hδ0 hx hδy hy1 => ?_⟩
  obtain ⟨hy0, hy1'⟩ := yOfX_mem hx
  have hδ1 : δ < 1 := by linarith
  rw [combAmp_mul_Rdel hδ0 hδ1 hx]
  set y := yOfX x with hy
  have hWp := Wslit_pos' (⟨hy0, hy1'⟩ : y ∈ Ioo (0 : ℝ) 1)
  have hWle := hW y hy0 hy1
  -- the modulus of the arc multiplier
  have hm : 1 / 2 ≤ ‖mEps δ (starRingEnd ℂ (wPt y))‖ := by
    have h4 := norm_mEps_arc_pow4 hy0 hδ0 hδ1
    set m := ‖mEps δ (starRingEnd ℂ (wPt y))‖ with hmdef
    have hm0 : 0 ≤ m := norm_nonneg _
    have hden : 0 < δ ^ 2 + (2 - δ) ^ 2 * y ^ 2 := by positivity
    have hle : δ ^ 2 + (2 - δ) ^ 2 * y ^ 2 ≤ 5 * y ^ 2 := by
      have h1 : (2 - δ) ^ 2 ≤ 4 := by nlinarith only [hδ0, hδ1]
      have h2 : (2 - δ) ^ 2 * y ^ 2 ≤ 4 * y ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg y)
      have h3 : δ ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hδ0.le hδy 2
      linarith only [h2, h3]
    have h5 : 4 / 5 ≤ m ^ 4 := by
      rw [h4, le_div_iff₀ hden]; nlinarith only [hle, sq_nonneg y]
    by_contra hcon
    push Not at hcon
    have : m ^ 4 < (1 / 2) ^ 4 := pow_lt_pow_left₀ hcon hm0 (by norm_num)
    nlinarith only [this, h5]
  have hnum : 3 ≤ 8 * (1 - y ^ 2) * ‖mEps δ (starRingEnd ℂ (wPt y))‖ := by
    have : y ^ 2 ≤ 1 / 4 := by nlinarith only [hy1, hy0]
    nlinarith only [this, hm]
  have hden : y * (1 + y ^ 2) ^ 2 * Wslit y ≤ y * (25 / 16) * MW := by
    have h1 : (1 + y ^ 2) ^ 2 ≤ 25 / 16 := by
      have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith only [hy1, hy0]
      have : (1 + y ^ 2) ^ 2 ≤ (5 / 4) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hy2]) 2
      linarith only [this]
    have h2 : (1 + y ^ 2) ^ 2 * Wslit y ≤ 25 / 16 * MW :=
      mul_le_mul h1 hWle hWp.le (by norm_num)
    nlinarith only [h2, hy0]
  have hdp : 0 < y * (1 + y ^ 2) ^ 2 * Wslit y := by positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hdp]
  have e : 48 / (25 * MW) * (y * (1 + y ^ 2) ^ 2 * Wslit y) ≤ 48 / (25 * MW) * (y * (25 / 16) * MW) :=
    mul_le_mul_of_nonneg_left hden (by positivity)
  have e2 : 48 / (25 * MW) * (y * (25 / 16) * MW) = 3 * y := by field_simp; ring
  nlinarith only [e, e2, hnum, hy0]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
