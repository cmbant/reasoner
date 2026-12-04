module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZNuV
public import FormalResearch.ModularBootstrap.Spin.SpinZDominanceC1
public import FormalResearch.ModularBootstrap.Spin.SpinZH8Pairing

/-!
# SPIN-Z Part L (L1a, part i): slit Jacobian and single-row comparison (`eq:L19`, `isl:eq-F29`)

Paper II, `spinning_integer_poincare.tex`, Section `isl:F4` (`isl:eq-F29`), and Paper III,
`spinning_integer_liouville.tex`, Lemma `spinnotes:L3`(1) (`eq:L19`).

On a shifted slit ray `x ↦ (2 a x² + j' + r_L, 2 a x² + r_R)` (`x > b₀ ≥ 0`, `j', r_L, r_R ∈ ℕ`),
the energy-spin coordinates are `E = 4 a x² + j' + r_L + r_R` on the fixed signed spin row
`J = j' + r_L - r_R ∈ ℤ`, with Jacobian `dE = 8 a x dx`.

Proved:
* `spinL`, `slitW0`, `slitW`: the slit exponent `L_Δ(x) = (π/3)(√(x²+Δ) + |x|)` and polynomial
  weights `w₀(x) = min(1, x²)/(1 + |x|)` and `min(1, x²)/(1 + |x| + √Δ)`.
* `lintegral_Ioi_slit_change` and `lintegral_Ioo_slit_change`: exact Jacobian change of variables
  `E = 4 a x² + c` on `(b₀, ∞)` and `(b₀, b₁)` (`0 ≤ b₀`).
* `slit_weight_le_rhoV`: for `a ≥ 2`, `r_L, r_R ≤ a`, `x > 0`, and `max(t_L, t_R) ≥ 1` (covering
  both orientations `t_L ≥ 1` and `t_L < 1 ≤ t_R`, the latter forcing `j' = r_L = 0`),
  `slitW (j'/(2a)) x * exp(12 a spinL (j'/(2a)) x) ≤ 36 a * (8 a x * rhoV a E J)`.
* `slit_single_row_nuV_le`: single-row slit `lintegral` bound against `nuV a` with explicit
  constant `36 a`.
* `lintegral_single_row_rhoB_le` and `slit_Ioo_row_beff_le`: single-row transfer from a Narain
  dominating density `ρB` to `2 * ∫⁻ F ∂(narainBeff a)`.
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ### Section 1: Slit exponent and polynomial weights -/

/-- The slit Cardy exponent `L_Δ(x) = (π / 3) * (√(x² + Δ) + |x|)` (`isl:F3`, `isl:F4`,
`spinnotes:L3`). -/
noncomputable def spinL (Δ x : ℝ) : ℝ :=
  π / 3 * (Real.sqrt (x ^ 2 + Δ) + |x|)

/-- The slit polynomial weight `w₀(x) = min 1 (x²) / (1 + |x|)` (`isl:F4`, `isl:eq-F29`). -/
noncomputable def slitW0 (x : ℝ) : ℝ :=
  min 1 (x ^ 2) / (1 + |x|)

/-- The spin-dependent slit polynomial weight `min 1 (x²) / (1 + |x| + √Δ)` (`spinnotes:L3`(1),
`eq:L19`). -/
noncomputable def slitW (Δ x : ℝ) : ℝ :=
  min 1 (x ^ 2) / (1 + |x| + Real.sqrt Δ)

lemma spinL_even (Δ x : ℝ) : spinL Δ (-x) = spinL Δ x := by
  unfold spinL
  rw [neg_sq, abs_neg]

lemma slitW0_even (x : ℝ) : slitW0 (-x) = slitW0 x := by
  unfold slitW0
  rw [neg_sq, abs_neg]

lemma slitW_even (Δ x : ℝ) : slitW Δ (-x) = slitW Δ x := by
  unfold slitW
  rw [neg_sq, abs_neg]

lemma slitW_zero (x : ℝ) : slitW 0 x = slitW0 x := by
  unfold slitW slitW0
  simp

lemma slitW_nonneg (Δ x : ℝ) : 0 ≤ slitW Δ x := by
  unfold slitW
  have h1 : 0 ≤ min 1 (x ^ 2) := le_min zero_le_one (sq_nonneg x)
  have h2 : 0 ≤ 1 + |x| + Real.sqrt Δ := by positivity
  exact div_nonneg h1 h2

lemma slitW0_nonneg (x : ℝ) : 0 ≤ slitW0 x := by
  rw [← slitW_zero]
  exact slitW_nonneg 0 x

lemma twelve_mul_spinL (a Δ x : ℝ) :
    12 * a * spinL Δ x = 4 * π * a * (Real.sqrt (x ^ 2 + Δ) + |x|) := by
  unfold spinL
  ring

lemma slitW_of_nonneg {Δ x : ℝ} (hx : 0 ≤ x) :
    slitW Δ x = min 1 (x ^ 2) / (1 + x + Real.sqrt Δ) := by
  unfold slitW
  rw [abs_of_nonneg hx]

/-! ### Section 2: Exact Jacobian change of variables `E = 4 a x² + c` -/

/-- Exact Jacobian change of variables `E = 4 a x² + c` on `(b₀, ∞)` (`a > 0`, `b₀ ≥ 0`). -/
theorem lintegral_Ioi_slit_change {a : ℝ} (ha : 0 < a) (c : ℝ) {b0 : ℝ} (hb0 : 0 ≤ b0)
    (g : ℝ → ENNReal) :
    ∫⁻ x in Ioi b0, ENNReal.ofReal (8 * a * x) * g (4 * a * x ^ 2 + c) =
      ∫⁻ E in Ioi (4 * a * b0 ^ 2 + c), g E := by
  let φ : ℝ → ℝ := fun x => 4 * a * x ^ 2 + c
  have hφ_inj : InjOn φ (Ioi b0) := by
    intro x hx y hy hxy
    simp only [mem_Ioi, φ] at hx hy hxy
    have hx0 : 0 < x := lt_of_le_of_lt hb0 hx
    have hy0 : 0 < y := lt_of_le_of_lt hb0 hy
    have hsq : x ^ 2 = y ^ 2 := by nlinarith
    nlinarith
  have hφ_deriv : ∀ x ∈ Ioi b0, HasDerivWithinAt φ (8 * a * x) (Ioi b0) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun t : ℝ => 4 * a * t ^ 2 + c) (4 * a * (2 * x)) x :=
      (h1.const_mul (4 * a)).add_const c
    have h3 : HasDerivAt φ (8 * a * x) x := by
      refine h2.congr_deriv ?_; ring
    exact h3.hasDerivWithinAt
  have himg : φ '' Ioi b0 = Ioi (4 * a * b0 ^ 2 + c) := by
    ext E
    simp only [mem_image, mem_Ioi, φ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hsq : b0 ^ 2 < x ^ 2 := by nlinarith
      nlinarith
    · intro hE
      have hpos : 0 < (E - c) / (4 * a) := div_pos (by nlinarith) (by positivity)
      refine ⟨Real.sqrt ((E - c) / (4 * a)), ?_, ?_⟩
      · have hlt : b0 ^ 2 < (E - c) / (4 * a) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith
        have hsq : b0 = Real.sqrt (b0 ^ 2) := (Real.sqrt_sq hb0).symm
        rw [hsq]
        exact Real.sqrt_lt_sqrt (sq_nonneg b0) hlt
      · rw [Real.sq_sqrt hpos.le]
        field_simp [ha.ne']
        ring
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hφ_deriv hφ_inj g]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := lt_of_le_of_lt hb0 (mem_Ioi.mp hx)
  rw [abs_of_pos (by positivity : 0 < 8 * a * x)]

/-- Exact Jacobian change of variables `E = 4 a x² + c` on `(b₀, b₁)` (`a > 0`, `0 ≤ b₀ ≤ b₁`). -/
theorem lintegral_Ioo_slit_change {a : ℝ} (ha : 0 < a) (c : ℝ) {b0 b1 : ℝ} (hb0 : 0 ≤ b0)
    (hb01 : b0 ≤ b1) (g : ℝ → ENNReal) :
    ∫⁻ x in Ioo b0 b1, ENNReal.ofReal (8 * a * x) * g (4 * a * x ^ 2 + c) =
      ∫⁻ E in Ioo (4 * a * b0 ^ 2 + c) (4 * a * b1 ^ 2 + c), g E := by
  let φ : ℝ → ℝ := fun x => 4 * a * x ^ 2 + c
  have hφ_inj : InjOn φ (Ioo b0 b1) := by
    intro x hx y hy hxy
    simp only [mem_Ioo, φ] at hx hy hxy
    have hx0 : 0 < x := lt_of_le_of_lt hb0 hx.1
    have hy0 : 0 < y := lt_of_le_of_lt hb0 hy.1
    have hsq : x ^ 2 = y ^ 2 := by nlinarith
    nlinarith
  have hφ_deriv : ∀ x ∈ Ioo b0 b1, HasDerivWithinAt φ (8 * a * x) (Ioo b0 b1) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun t : ℝ => 4 * a * t ^ 2 + c) (4 * a * (2 * x)) x :=
      (h1.const_mul (4 * a)).add_const c
    have h3 : HasDerivAt φ (8 * a * x) x := by
      refine h2.congr_deriv ?_; ring
    exact h3.hasDerivWithinAt
  have himg : φ '' Ioo b0 b1 = Ioo (4 * a * b0 ^ 2 + c) (4 * a * b1 ^ 2 + c) := by
    ext E
    simp only [mem_image, mem_Ioo, φ]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have hx0 : 0 < x := lt_of_le_of_lt hb0 hx1
      have hsq1 : b0 ^ 2 < x ^ 2 := by nlinarith
      have hsq2 : x ^ 2 < b1 ^ 2 := by nlinarith
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hE1, hE2⟩
      have hpos : 0 < (E - c) / (4 * a) := div_pos (by nlinarith) (by positivity)
      refine ⟨Real.sqrt ((E - c) / (4 * a)), ⟨?_, ?_⟩, ?_⟩
      · have hlt : b0 ^ 2 < (E - c) / (4 * a) := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        rw [← Real.sqrt_sq hb0]
        exact Real.sqrt_lt_sqrt (sq_nonneg b0) hlt
      · have hlt : (E - c) / (4 * a) < b1 ^ 2 := by
          rw [div_lt_iff₀ (by positivity)]; linarith
        rw [← Real.sqrt_sq (hb0.trans hb01)]
        exact Real.sqrt_lt_sqrt hpos.le hlt
      · rw [Real.sq_sqrt hpos.le]
        field_simp [ha.ne']
        ring
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hφ_deriv hφ_inj g]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx0 : 0 < x := lt_of_le_of_lt hb0 (mem_Ioo.mp hx).1
  rw [abs_of_pos (by positivity : 0 < 8 * a * x)]

/-! ### Section 3: Pointwise Virasoro density comparison (both orientations) -/

/-- Auxiliary factor inequality for `t_R = 2 a x² + r_R` (`a ≥ 2`, `0 ≤ r_R ≤ a`, `x > 0`):
`min(1, x²) ≤ 2 x min(1, 2 t_R) / √(x² + r_R / (2a))`. -/
lemma slit_right_factor_le {a x : ℝ} (ha : 2 ≤ a) (hx : 0 < x) {rR : ℕ} (hrR : (rR : ℝ) ≤ a) :
    min 1 (x ^ 2) ≤
      2 * (x * min 1 (2 * (2 * a * x ^ 2 + (rR : ℝ))) /
        Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a))) := by
  have ha0 : 0 < a := by linarith
  have hrR_nn : 0 ≤ (rR : ℝ) := Nat.cast_nonneg rR
  have hden : 0 < Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a)) :=
    Real.sqrt_pos.mpr (by positivity)
  rcases Nat.eq_zero_or_pos rR with rfl | hrR_pos
  · simp only [Nat.cast_zero, add_zero, zero_div, Real.sqrt_sq hx.le]
    have hmul : x * min 1 (2 * (2 * a * x ^ 2)) / x = min 1 (4 * a * x ^ 2) := by
      have : 2 * (2 * a * x ^ 2) = 4 * a * x ^ 2 := by ring
      rw [this, mul_div_cancel_left₀ _ hx.ne']
    rw [hmul]
    have hmin : min 1 (x ^ 2) ≤ min 1 (4 * a * x ^ 2) :=
      min_le_min le_rfl (by nlinarith [sq_nonneg x])
    have hnn : 0 ≤ min 1 (4 * a * x ^ 2) := le_min zero_le_one (by positivity)
    linarith
  · have hrR1 : (1 : ℝ) ≤ (rR : ℝ) := by exact_mod_cast hrR_pos
    have hmin1 : min 1 (2 * (2 * a * x ^ 2 + (rR : ℝ))) = 1 :=
      min_eq_left (by nlinarith [sq_nonneg x])
    rw [hmin1, mul_one, mul_div_assoc', le_div_iff₀ hden]
    have hratio : (rR : ℝ) / (2 * a) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_right (by nlinarith : x ^ 2 ≤ 1)]
      have hsq : Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a)) ≤ 2 := by
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        nlinarith
      have h1 : x ^ 2 * Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a)) ≤ x ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg x)
      nlinarith
    · rw [min_eq_left (by nlinarith : 1 ≤ x ^ 2), one_mul]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith

/-- Pointwise polynomial comparison on `max(t_L, t_R) ≥ 1`, covering both `t_L ≥ 1` and
`t_L < 1 ≤ t_R` (`j' = r_L = 0`). -/
lemma slit_poly_le {a x : ℝ} (ha : 2 ≤ a) (hx : 0 < x) {j' rL rR : ℕ}
    (hrL : (rL : ℝ) ≤ a) (hrR : (rR : ℝ) ≤ a)
    (hmax : 1 ≤ 2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ) ∨ 1 ≤ 2 * a * x ^ 2 + (rR : ℝ)) :
    let tL := 2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ)
    let tR := 2 * a * x ^ 2 + (rR : ℝ)
    let Δ' := (j' : ℝ) / (2 * a)
    min 1 (x ^ 2) / (1 + x + Real.sqrt Δ') ≤
      2 * (x * (min 1 (2 * tL) * min 1 (2 * tR)) /
        (Real.sqrt (x ^ 2 + Δ' + (rL : ℝ) / (2 * a)) * Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a)))) := by
  intro tL tR Δ'
  have ha0 : 0 < a := by linarith
  have hΔ_nn : 0 ≤ Δ' := by dsimp [Δ']; positivity
  have hdenL : 0 < Real.sqrt (x ^ 2 + Δ' + (rL : ℝ) / (2 * a)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hdenR : 0 < Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a)) :=
    Real.sqrt_pos.mpr (by positivity)
  have h1xΔ : 0 < 1 + x + Real.sqrt Δ' := by positivity
  by_cases htL : 1 ≤ tL
  · -- Orientation 1: `t_L ≥ 1`
    have hminL : min 1 (2 * tL) = 1 := min_eq_left (by linarith)
    rw [hminL, one_mul]
    have hL_le : Real.sqrt (x ^ 2 + Δ' + (rL : ℝ) / (2 * a)) ≤ 1 + x + Real.sqrt Δ' := by
      refine Real.sqrt_le_iff.mpr ⟨h1xΔ.le, ?_⟩
      have hratio : (rL : ℝ) / (2 * a) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hsqΔ : Real.sqrt Δ' ^ 2 = Δ' := Real.sq_sqrt hΔ_nn
      have hnn1 : 0 ≤ x * Real.sqrt Δ' := by positivity
      nlinarith [Real.sqrt_nonneg Δ']
    have hR := slit_right_factor_le ha hx hrR
    have hdiv : min 1 (x ^ 2) / (1 + x + Real.sqrt Δ') ≤
        min 1 (x ^ 2) / Real.sqrt (x ^ 2 + Δ' + (rL : ℝ) / (2 * a)) :=
      div_le_div_of_nonneg_left (le_min zero_le_one (sq_nonneg x)) hdenL hL_le
    refine hdiv.trans ?_
    have hstep := div_le_div_of_nonneg_right hR hdenL.le
    refine hstep.trans_eq ?_
    ring
  · -- Orientation 2: `t_L < 1 ≤ t_R`, forcing `j' = 0` and `r_L = 0`
    have htL_lt : tL < 1 := not_le.mp htL
    have htR : 1 ≤ tR := hmax.resolve_left htL
    have hj'0 : j' = 0 := by
      by_contra hne
      have hj1 : (1 : ℝ) ≤ (j' : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      have : 0 < 2 * a * x ^ 2 := by positivity
      have : 0 ≤ (rL : ℝ) := Nat.cast_nonneg rL
      dsimp [tL] at htL_lt
      linarith
    have hrL0 : rL = 0 := by
      by_contra hne
      have hr1 : (1 : ℝ) ≤ (rL : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      have : 0 < 2 * a * x ^ 2 := by positivity
      have : 0 ≤ (j' : ℝ) := Nat.cast_nonneg j'
      dsimp [tL] at htL_lt
      linarith
    subst hj'0; subst hrL0
    have hΔ0 : Δ' = 0 := by dsimp [Δ']; simp
    have hminR : min 1 (2 * tR) = 1 := min_eq_left (by linarith)
    have htL_eq : 2 * tL = 4 * a * x ^ 2 := by dsimp [tL]; simp; ring
    have hdenL_eq : Real.sqrt (x ^ 2 + Δ' + ((0 : ℕ) : ℝ) / (2 * a)) = x := by
      rw [hΔ0]; simp [Real.sqrt_sq hx.le]
    rw [hminR, mul_one, htL_eq, hdenL_eq, hΔ0, Real.sqrt_zero, add_zero]
    have hcancel : x * min 1 (4 * a * x ^ 2) / (x * Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a))) =
        min 1 (4 * a * x ^ 2) / Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a)) := by
      rw [mul_div_mul_left _ _ hx.ne']
    rw [hcancel]
    have hR_le : Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a)) ≤ 1 + x := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have hratio : (rR : ℝ) / (2 * a) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    have hmin : min 1 (x ^ 2) ≤ min 1 (4 * a * x ^ 2) :=
      min_le_min le_rfl (by nlinarith [sq_nonneg x])
    have h1 : min 1 (x ^ 2) / (1 + x) ≤
        min 1 (4 * a * x ^ 2) / Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a)) :=
      calc min 1 (x ^ 2) / (1 + x)
          ≤ min 1 (4 * a * x ^ 2) / (1 + x) :=
            div_le_div_of_nonneg_right hmin (by linarith)
        _ ≤ min 1 (4 * a * x ^ 2) / Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a)) :=
            div_le_div_of_nonneg_left (le_min zero_le_one (by positivity)) hdenR hR_le
    have hnn : 0 ≤ min 1 (4 * a * x ^ 2) / Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a)) :=
      div_nonneg (le_min zero_le_one (by positivity)) hdenR.le
    linarith

/-- Pointwise Cardy-exponent comparison: shifting by nonnegative `(r_L, r_R)` only increases
`2 Y = 2 π (√(2 a t_L) + √(2 a t_R))`. -/
lemma slit_exp_le_two_yExp {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (j' rL rR : ℕ) :
    12 * a * spinL ((j' : ℝ) / (2 * a)) x ≤
      2 * yExp a (4 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ) + (rR : ℝ))
        ((j' : ℤ) + (rL : ℤ) - (rR : ℤ)) := by
  rw [twelve_mul_spinL, abs_of_pos hx, yExp_eq ha.le]
  set E : ℝ := 4 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ) + (rR : ℝ)
  set J : ℤ := (j' : ℤ) + (rL : ℤ) - (rR : ℤ)
  have hEJ_plus : E + (J : ℝ) = 4 * a * (x ^ 2 + (j' : ℝ) / (2 * a)) + 2 * (rL : ℝ) := by
    dsimp [E, J]; push_cast; field_simp [ha.ne']; ring
  have hEJ_minus : E - (J : ℝ) = 4 * a * x ^ 2 + 2 * (rR : ℝ) := by
    dsimp [E, J]; push_cast; ring
  have h1 : 2 * Real.sqrt a * Real.sqrt (x ^ 2 + (j' : ℝ) / (2 * a)) ≤
      Real.sqrt (E + (J : ℝ)) := by
    rw [hEJ_plus]
    have hlhs : 2 * Real.sqrt a * Real.sqrt (x ^ 2 + (j' : ℝ) / (2 * a)) =
        Real.sqrt (4 * a * (x ^ 2 + (j' : ℝ) / (2 * a))) := by
      rw [show (4 : ℝ) * a = (2 * Real.sqrt a) ^ 2 by rw [mul_pow, Real.sq_sqrt ha.le]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hlhs]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) rL])
  have h2 : 2 * Real.sqrt a * x ≤ Real.sqrt (E - (J : ℝ)) := by
    rw [hEJ_minus]
    have hlhs : 2 * Real.sqrt a * x = Real.sqrt (4 * a * x ^ 2) := by
      rw [show (4 : ℝ) * a * x ^ 2 = (2 * Real.sqrt a * x) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt ha.le]; ring, Real.sqrt_sq (by positivity)]
    rw [hlhs]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) rR])
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have h3 : 2 * (π * Real.sqrt a * (2 * Real.sqrt a * Real.sqrt (x ^ 2 + (j' : ℝ) / (2 * a)) +
      2 * Real.sqrt a * x)) ≤
      2 * (π * Real.sqrt a * (Real.sqrt (E + (J : ℝ)) + Real.sqrt (E - (J : ℝ)))) := by
    gcongr
  refine le_trans ?_ h3
  have : 2 * (π * Real.sqrt a * (2 * Real.sqrt a * Real.sqrt (x ^ 2 + (j' : ℝ) / (2 * a)) +
      2 * Real.sqrt a * x)) =
      4 * π * (Real.sqrt a * Real.sqrt a) * (Real.sqrt (x ^ 2 + (j' : ℝ) / (2 * a)) + x) := by
    ring
  rw [this, hsq]

/-- **Pointwise Virasoro density comparison on a shifted slit row (`eq:L19`, `isl:eq-F29`)**:
for `a ≥ 2`, `r_L, r_R ≤ a`, `x > 0`, and `max(t_L, t_R) ≥ 1`,
`slitW (j'/(2a)) x * exp(12 a spinL (j'/(2a)) x) ≤ 36 a * (8 a x * rhoV a E J)`. -/
theorem slit_weight_le_rhoV {a x : ℝ} (ha : 2 ≤ a) (hx : 0 < x) {j' rL rR : ℕ}
    (hrL : (rL : ℝ) ≤ a) (hrR : (rR : ℝ) ≤ a)
    (hmax : 1 ≤ 2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ) ∨ 1 ≤ 2 * a * x ^ 2 + (rR : ℝ)) :
    slitW ((j' : ℝ) / (2 * a)) x * Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x) ≤
      36 * a * (8 * a * x *
        rhoV a (4 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ) + (rR : ℝ))
          ((j' : ℤ) + (rL : ℤ) - (rR : ℤ))) := by
  have ha0 : 0 < a := by linarith
  set E : ℝ := 4 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ) + (rR : ℝ) with hE_def
  set J : ℤ := (j' : ℤ) + (rL : ℤ) - (rR : ℤ) with hJ_def
  set tL : ℝ := 2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ)
  set tR : ℝ := 2 * a * x ^ 2 + (rR : ℝ)
  set Δ' : ℝ := (j' : ℝ) / (2 * a)
  have hEp : E + (J : ℝ) = 2 * tL := by dsimp [E, J, tL]; push_cast; ring
  have hEm : E - (J : ℝ) = 2 * tR := by dsimp [E, J, tR]; push_cast; ring
  have htL_pos : 0 < tL := by dsimp [tL]; positivity
  have htR_pos : 0 < tR := by dsimp [tR]; positivity
  have hEJ : |(J : ℝ)| < E := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hmaxE : 2 ≤ E + (J : ℝ) ∨ 2 ≤ E - (J : ℝ) := by
    rw [hEp, hEm]
    exact hmax.imp (fun h => by linarith) (fun h => by linarith)
  have hrho := rhoV_lower ha hEJ hmaxE
  have hsqrtE : Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) =
      4 * a * (Real.sqrt (x ^ 2 + Δ' + (rL : ℝ) / (2 * a)) *
        Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a))) := by
    have hfac : E ^ 2 - (J : ℝ) ^ 2 =
        (4 * a) ^ 2 * ((x ^ 2 + Δ' + (rL : ℝ) / (2 * a)) * (x ^ 2 + (rR : ℝ) / (2 * a))) := by
      have h1 : E ^ 2 - (J : ℝ) ^ 2 = (E + (J : ℝ)) * (E - (J : ℝ)) := by ring
      rw [h1, hEp, hEm]
      dsimp [tL, tR, Δ']
      field_simp [ha0.ne']
      ring
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity)]
  have hpoly := slit_poly_le ha hx hrL hrR hmax
  have hexp : Real.exp (12 * a * spinL Δ' x) ≤ Real.exp (2 * yExp a E J) :=
    Real.exp_le_exp.mpr (slit_exp_le_two_yExp ha0 hx j' rL rR)
  have hdenL : 0 < Real.sqrt (x ^ 2 + Δ' + (rL : ℝ) / (2 * a)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hdenR : 0 < Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a)) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [slitW_of_nonneg hx.le]
  have hcomb : min 1 (x ^ 2) / (1 + x + Real.sqrt Δ') * Real.exp (12 * a * spinL Δ' x) ≤
      2 * (x * (min 1 (2 * tL) * min 1 (2 * tR)) /
        (Real.sqrt (x ^ 2 + Δ' + (rL : ℝ) / (2 * a)) * Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a)))) *
        Real.exp (2 * yExp a E J) := by
    refine mul_le_mul hpoly hexp (Real.exp_pos _).le ?_
    have hm1 : 0 ≤ min 1 (2 * tL) := le_min zero_le_one (by linarith)
    have hm2 : 0 ≤ min 1 (2 * tR) := le_min zero_le_one (by linarith)
    positivity
  refine hcomb.trans ?_
  have halg : 2 * (x * (min 1 (2 * tL) * min 1 (2 * tR)) /
        (Real.sqrt (x ^ 2 + Δ' + (rL : ℝ) / (2 * a)) * Real.sqrt (x ^ 2 + (rR : ℝ) / (2 * a)))) *
        Real.exp (2 * yExp a E J) =
      36 * a * (8 * a * x *
        (1 / 36 / a * (min 1 (E + (J : ℝ)) * min 1 (E - (J : ℝ))) * Real.exp (2 * yExp a E J) /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) := by
    rw [hEp, hEm, hsqrtE]
    field_simp [ha0.ne', hdenL.ne', hdenR.ne']
    ring
  rw [halg]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrho (by positivity)) (by positivity)

/-! ### Section 4: Single-row `lintegral` comparisons against `nuV` and `narainBeff` -/

/-- A single spin-`J` row of `nuV a` is bounded by the full `nuV a` integral. -/
lemma lintegral_nuV_row_le (a : ℝ) (J : ℤ) {F : ℝ × ℝ → ENNReal} (hF : Measurable F) :
    ∫⁻ E in Ioi |(J : ℝ)|, F (sliceMap J E) * ENNReal.ofReal (rhoV a E J) ≤
      ∫⁻ p, F p ∂(nuV a) := by
  rw [lintegral_nuV a hF]
  exact le_tsum
    (fun K : ℤ => ∫⁻ E in Ioi |(K : ℝ)|, F (sliceMap K E) * ENNReal.ofReal (rhoV a E K)) J

/-- **Single-row slit `lintegral` bound against `nuV a`** (`eq:L19`, `isl:eq-F29`):
for `a ≥ 2`, `r_L, r_R ≤ a`, `b₀ ≥ 0`, and `max(t_L(x), t_R(x)) ≥ 1` on `x > b₀`,
the slit `lintegral` of a nonnegative measurable `F` along the shifted ray
`x ↦ (2 a x² + j' + r_L, 2 a x² + r_R)` is at most `36 a * ∫⁻ F ∂(nuV a)`. -/
theorem slit_single_row_nuV_le {a : ℝ} (ha : 2 ≤ a) {j' rL rR : ℕ}
    (hrL : (rL : ℝ) ≤ a) (hrR : (rR : ℝ) ≤ a) {b0 : ℝ} (hb0 : 0 ≤ b0)
    (hmax : ∀ x : ℝ, b0 < x →
      1 ≤ 2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ) ∨ 1 ≤ 2 * a * x ^ 2 + (rR : ℝ))
    {F : ℝ × ℝ → ENNReal} (hF : Measurable F) :
    ∫⁻ x in Ioi b0,
      F (2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ), 2 * a * x ^ 2 + (rR : ℝ)) *
        ENNReal.ofReal (slitW ((j' : ℝ) / (2 * a)) x *
          Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x)) ≤
      ENNReal.ofReal (36 * a) * ∫⁻ p, F p ∂(nuV a) := by
  have ha0 : 0 < a := by linarith
  set c : ℝ := (j' : ℝ) + (rL : ℝ) + (rR : ℝ)
  set J : ℤ := (j' : ℤ) + (rL : ℤ) - (rR : ℤ)
  have hslice_eq : ∀ x : ℝ,
      sliceMap J (4 * a * x ^ 2 + c) =
        (2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ), 2 * a * x ^ 2 + (rR : ℝ)) := by
    intro x
    unfold sliceMap
    dsimp [c, J]
    ext <;> push_cast <;> ring
  have hpt : ∀ x ∈ Ioi b0,
      F (2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ), 2 * a * x ^ 2 + (rR : ℝ)) *
        ENNReal.ofReal (slitW ((j' : ℝ) / (2 * a)) x *
          Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x)) ≤
      ENNReal.ofReal (36 * a) *
        (ENNReal.ofReal (8 * a * x) *
          (F (sliceMap J (4 * a * x ^ 2 + c)) * ENNReal.ofReal (rhoV a (4 * a * x ^ 2 + c) J))) := by
    intro x hx
    have hx_gt : b0 < x := mem_Ioi.mp hx
    have hx0 : 0 < x := lt_of_le_of_lt hb0 hx_gt
    have hw := slit_weight_le_rhoV ha hx0 hrL hrR (hmax x hx_gt)
    have hE_eq : 4 * a * x ^ 2 + c = 4 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ) + (rR : ℝ) := by
      dsimp [c]; ring
    rw [hslice_eq x, hE_eq]
    have hEJ : |(J : ℝ)| < 4 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ) + (rR : ℝ) := by
      have h4ax : 0 < 4 * a * x ^ 2 := by positivity
      have hj'0 : 0 ≤ (j' : ℝ) := Nat.cast_nonneg j'
      have hrL0 : 0 ≤ (rL : ℝ) := Nat.cast_nonneg rL
      have hrR0 : 0 ≤ (rR : ℝ) := Nat.cast_nonneg rR
      refine abs_lt.mpr ⟨?_, ?_⟩ <;> dsimp [J] <;> push_cast <;> linarith
    have hrho_nn : 0 ≤ rhoV a (4 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ) + (rR : ℝ)) J :=
      (rhoV_pos ha hEJ).le
    have hofReal :
        ENNReal.ofReal (slitW ((j' : ℝ) / (2 * a)) x *
          Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x)) ≤
        ENNReal.ofReal (36 * a) * ENNReal.ofReal (8 * a * x) *
          ENNReal.ofReal (rhoV a (4 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ) + (rR : ℝ)) J) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa [J, mul_assoc] using hw
    calc F (2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ), 2 * a * x ^ 2 + (rR : ℝ)) *
          ENNReal.ofReal (slitW ((j' : ℝ) / (2 * a)) x *
            Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x))
        ≤ F (2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ), 2 * a * x ^ 2 + (rR : ℝ)) *
            (ENNReal.ofReal (36 * a) * ENNReal.ofReal (8 * a * x) *
              ENNReal.ofReal (rhoV a (4 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ) + (rR : ℝ)) J)) := by
          gcongr
      _ = ENNReal.ofReal (36 * a) *
            (ENNReal.ofReal (8 * a * x) *
              (F (2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ), 2 * a * x ^ 2 + (rR : ℝ)) *
                ENNReal.ofReal (rhoV a (4 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ) + (rR : ℝ)) J))) := by
          ring
  have hsub : Ioi (4 * a * b0 ^ 2 + c) ⊆ Ioi |(J : ℝ)| := by
    intro E hE
    simp only [mem_Ioi] at hE ⊢
    have hJle : |(J : ℝ)| ≤ 4 * a * b0 ^ 2 + c := by
      have h4ab : 0 ≤ 4 * a * b0 ^ 2 := by positivity
      have hj'0 : 0 ≤ (j' : ℝ) := Nat.cast_nonneg j'
      have hrL0 : 0 ≤ (rL : ℝ) := Nat.cast_nonneg rL
      have hrR0 : 0 ≤ (rR : ℝ) := Nat.cast_nonneg rR
      refine abs_le.mpr ⟨?_, ?_⟩ <;> dsimp [c, J] <;> push_cast <;> linarith
    exact lt_of_le_of_lt hJle hE
  calc ∫⁻ x in Ioi b0,
        F (2 * a * x ^ 2 + (j' : ℝ) + (rL : ℝ), 2 * a * x ^ 2 + (rR : ℝ)) *
          ENNReal.ofReal (slitW ((j' : ℝ) / (2 * a)) x *
            Real.exp (12 * a * spinL ((j' : ℝ) / (2 * a)) x))
      ≤ ∫⁻ x in Ioi b0,
          ENNReal.ofReal (36 * a) *
            (ENNReal.ofReal (8 * a * x) *
              (F (sliceMap J (4 * a * x ^ 2 + c)) *
                ENNReal.ofReal (rhoV a (4 * a * x ^ 2 + c) J))) := by
        refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hpt)
    _ = ENNReal.ofReal (36 * a) *
          ∫⁻ x in Ioi b0,
            ENNReal.ofReal (8 * a * x) *
              (F (sliceMap J (4 * a * x ^ 2 + c)) *
                ENNReal.ofReal (rhoV a (4 * a * x ^ 2 + c) J)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (36 * a) *
          ∫⁻ E in Ioi (4 * a * b0 ^ 2 + c),
            F (sliceMap J E) * ENNReal.ofReal (rhoV a E J) := by
        rw [lintegral_Ioi_slit_change ha0 c hb0
          (fun E => F (sliceMap J E) * ENNReal.ofReal (rhoV a E J))]
    _ ≤ ENNReal.ofReal (36 * a) *
          ∫⁻ E in Ioi |(J : ℝ)|, F (sliceMap J E) * ENNReal.ofReal (rhoV a E J) :=
        mul_le_mul_right (lintegral_mono_set hsub) _
    _ ≤ ENNReal.ofReal (36 * a) * ∫⁻ p, F p ∂(nuV a) :=
        mul_le_mul_right (lintegral_nuV_row_le a J hF) _

/-- Single-row transfer from a Narain dominating density `ρB` (`ρB(·, J) dE ≤ narainBJ a J`)
to `2 * ∫⁻ F ∂(narainBeff a)` via `tsum_lintegral_rhoB_le`. -/
theorem lintegral_single_row_rhoB_le {a : ℝ} (ha : 0 < a) {ρB : ℝ → ℤ → ℝ}
    (hρB_meas : ∀ J : ℤ, Measurable fun E : ℝ => ENNReal.ofReal (ρB E J))
    (hρB_le : ∀ J : ℤ, volume.withDensity (fun E => ENNReal.ofReal (ρB E J)) ≤ narainBJ a J)
    (J : ℤ) {F : ℝ × ℝ → ENNReal} (hF : Measurable F) :
    ∫⁻ E in Ioi |(J : ℝ)|, F (sliceMap J E) * ENNReal.ofReal (ρB E J) ≤
      2 * ∫⁻ p, F p ∂(narainBeff a) :=
  (le_tsum (fun K : ℤ => ∫⁻ E in Ioi |(K : ℝ)|, F (sliceMap K E) * ENNReal.ofReal (ρB E K)) J).trans
    (tsum_lintegral_rhoB_le ha hρB_meas hρB_le hF)

/-- Bounded-interval slit change-of-variables transfer against `narainBeff a` on a fixed spin row
`J`. Used on the origin fibre `(J = 0, c = 0, (b₀, b₁) = (0, 1/√(2a)))`. -/
theorem slit_Ioo_row_beff_le {a : ℝ} (ha : 0 < a) {ρB : ℝ → ℤ → ℝ}
    (hρB_meas : ∀ J : ℤ, Measurable fun E : ℝ => ENNReal.ofReal (ρB E J))
    (hρB_le : ∀ J : ℤ, volume.withDensity (fun E => ENNReal.ofReal (ρB E J)) ≤ narainBJ a J)
    (c : ℝ) (J : ℤ) {b0 b1 : ℝ} (hb0 : 0 ≤ b0) (hb01 : b0 ≤ b1)
    (hJle : |(J : ℝ)| ≤ 4 * a * b0 ^ 2 + c)
    {F : ℝ × ℝ → ENNReal} (hF : Measurable F) :
    ∫⁻ x in Ioo b0 b1,
      ENNReal.ofReal (8 * a * x) *
        (F (sliceMap J (4 * a * x ^ 2 + c)) * ENNReal.ofReal (ρB (4 * a * x ^ 2 + c) J)) ≤
      2 * ∫⁻ p, F p ∂(narainBeff a) := by
  rw [lintegral_Ioo_slit_change ha c hb0 hb01
    (fun E => F (sliceMap J E) * ENNReal.ofReal (ρB E J))]
  have hsub : Ioo (4 * a * b0 ^ 2 + c) (4 * a * b1 ^ 2 + c) ⊆ Ioi |(J : ℝ)| := fun E hE =>
    lt_of_le_of_lt hJle hE.1
  exact (lintegral_mono_set hsub).trans (lintegral_single_row_rhoB_le ha hρB_meas hρB_le J hF)

/-! ### Verification checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_Ioi_slit_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_Ioi_slit_change

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.slit_weight_le_rhoV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.slit_weight_le_rhoV

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.slit_single_row_nuV_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.slit_single_row_nuV_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.slit_Ioo_row_beff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.slit_Ioo_row_beff_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
