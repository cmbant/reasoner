module

public import FormalResearch.ModularBootstrap.Constants
public import FormalResearch.Special.AiryZeroOrder

/-!
# Real-analysis inputs for the integrality gap bound (`int:main`, Theorem INT-3)

`CFT/modular_bootstrap/paper/integrality.tex`, Theorem INT-3 (`int:main`), proof of the gap bound.
This file collects the elementary real-variable estimates that do not involve measures:

* `exp_sub_ge_rpow`: `(y/x)^q ≤ exp (y - x)` for `0 < x ≤ y`, `0 ≤ q ≤ x`;
* the constants `intL = (2/3) arsinh 1 = L(ξ_*)` and `intΓ = π A_opt / ξ_* = Γ_*` of the paper
  (`intL_eq_arsinh`), their positivity, and `1/90 ≤ xiBar < 1/27`;
* `four_pi_sqrt_ge`: the Cardy exponent expansion `4π √(a' T) ≥ L(ξ_*) c̃ + Γ_* c̃^{1/3} - D`
  for `a' = c̃/12` and `T ≥ ξ̄ c̃ + A_opt c̃^{1/3} - B`.

All statements are **proved**.
-/

@[expose] public section

open Real Filter Topology

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap
open FormalResearch.Special

/-- `(y/x)^q ≤ exp (y - x)` for `0 < x ≤ y` and `0 ≤ q ≤ x`. -/
lemma exp_sub_ge_rpow {x y q : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hq0 : 0 ≤ q) (hq : q ≤ x) :
    (y / x) ^ q ≤ Real.exp (y - x) := by
  have hy : 0 < y := hx.trans_le hxy
  have hyx : 0 < y / x := div_pos hy hx
  rw [Real.rpow_def_of_pos hyx]
  refine Real.exp_le_exp.2 ?_
  have hlog : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos hyx
  have h1 : Real.log (y / x) * q ≤ (y / x - 1) * q := mul_le_mul_of_nonneg_right hlog hq0
  have h2 : (y / x - 1) * q = (y - x) * (q / x) := by field_simp
  have h3 : q / x ≤ 1 := (div_le_one hx).2 hq
  have h4 : (y - x) * (q / x) ≤ (y - x) * 1 :=
    mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hxy)
  linarith

/-- The paper's exponential rate `L(ξ_*) = (2/3) arsinh 1 = 2π ξ_* / 3`. -/
noncomputable def intL : ℝ := 2 * π * xiStar / 3

/-- The paper's `Γ_* = π A_opt / ξ_* = 2π|a_1|/(3β)`. -/
noncomputable def intGamma : ℝ := π * Aopt / xiStar

lemma intL_eq_arsinh : intL = 2 / 3 * Real.arsinh 1 := by
  unfold intL xiStar
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  field_simp

lemma intL_pos : 0 < intL := by
  unfold intL; have := xiStar_pos; have := Real.pi_pos; positivity

lemma Aopt_pos' : 0 < Aopt := by
  have h1 : airyZero 1 < 0 := airyZero_neg 1
  unfold Aopt
  exact mul_pos cStar_pos (abs_pos.mpr h1.ne)

lemma intGamma_pos : 0 < intGamma := by
  unfold intGamma
  have := xiStar_pos; have := Real.pi_pos; have := Aopt_pos'
  positivity

lemma arsinh_one_lt_one' : Real.arsinh 1 < 1 := by
  rw [← Real.sinh_lt_sinh, Real.sinh_arsinh]
  exact Real.self_lt_sinh_iff.mpr one_pos

lemma two_div_three_le_arsinh_one : (2 : ℝ) / 3 < Real.arsinh 1 := by
  have h2 : Real.log 2 ≤ Real.arsinh 1 := by
    unfold Real.arsinh
    refine Real.log_le_log (by norm_num) ?_
    have : (1 : ℝ) ≤ √(1 + 1 ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have := Real.log_two_gt_d9
  linarith

lemma xiBar_eq_arsinh : xiBar = Real.arsinh 1 ^ 2 / (3 * π ^ 2) := by
  unfold xiBar xiStar
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  field_simp

lemma xiBar_ge : 1 / 90 ≤ xiBar := by
  rw [xiBar_eq_arsinh, le_div_iff₀ (by positivity)]
  have h := two_div_three_le_arsinh_one
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  nlinarith only [h, hpi, hpi0]

lemma xiBar_lt : xiBar < 1 / 27 := by
  rw [xiBar_eq_arsinh, div_lt_div_iff₀ (by positivity) (by norm_num)]
  have h := arsinh_one_lt_one'
  have h0 : 0 < Real.arsinh 1 := by linarith [two_div_three_le_arsinh_one]
  have hpi := Real.pi_gt_three
  nlinarith only [h, h0, hpi]

/-- **Cardy exponent expansion** (`int:main`, proof): for every `B ≥ 0` there are `D, r₀` such that
`4π √((c/12) T) ≥ L(ξ_*) c + Γ_* c^{1/3} - D` whenever `c^{1/3} ≥ r₀` and
`T ≥ ξ̄ c + A_opt c^{1/3} - B`. -/
theorem four_pi_sqrt_ge {B : ℝ} (hB : 0 ≤ B) :
    ∃ D r₀ : ℝ, 1 ≤ r₀ ∧ ∀ {c T : ℝ}, 0 ≤ c → r₀ ≤ c ^ ((1 : ℝ) / 3) →
      xiBar * c + Aopt * c ^ ((1 : ℝ) / 3) - B ≤ T →
        intL * c + intGamma * c ^ ((1 : ℝ) / 3) - D ≤ 4 * π * √(c / 12 * T) := by
  have hξ := xiStar_pos
  have hpi := Real.pi_pos
  have hA := Aopt_pos'
  -- u = A/(4 ξ), d = (B+1)/(4 ξ)
  set u : ℝ := Aopt / (4 * xiStar) with hu
  set d : ℝ := (B + 1) / (4 * xiStar) with hd
  have hu0 : 0 ≤ u := by positivity
  have hd0 : 0 ≤ d := by positivity
  have hAu : Aopt = 4 * xiStar * u := by rw [hu]; field_simp
  have hBd : B = 4 * xiStar * d - 1 := by rw [hd]; field_simp; ring
  refine ⟨4 * π * d, max 1 (12 * (u ^ 2 + d ^ 2)), le_max_left _ _, fun {c T} hc hr hT => ?_⟩
  set r : ℝ := c ^ ((1 : ℝ) / 3) with hr_def
  have hr0 : 0 ≤ r := Real.rpow_nonneg hc _
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr12 : 12 * (u ^ 2 + d ^ 2) ≤ r := (le_max_right _ _).trans hr
  have hc3 : c = r ^ 3 := by
    rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num
  have hxibar : xiBar = xiStar ^ 2 / 3 := rfl
  -- q := ξ r³/6 + u r - d, q² ≤ r³ T_low / 12
  set q : ℝ := xiStar * r ^ 3 / 6 + u * r - d with hq
  have hdiff : r ^ 3 * (xiStar ^ 2 * r ^ 3 / 3 + Aopt * r - B) / 12 - q ^ 2 =
      r ^ 3 / 12 - u ^ 2 * r ^ 2 + 2 * u * d * r - d ^ 2 := by
    rw [hq, hAu, hBd]; ring
  have hP : u ^ 2 * r ^ 2 + d ^ 2 ≤ r ^ 3 / 12 := by
    have hr2 : 1 ≤ r ^ 2 := by nlinarith only [hr1]
    have h1 : d ^ 2 ≤ d ^ 2 * r ^ 2 := by
      calc d ^ 2 = d ^ 2 * 1 := (mul_one _).symm
        _ ≤ d ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left hr2 (sq_nonneg d)
    have h2 : (u ^ 2 + d ^ 2) * r ^ 2 ≤ r ^ 3 / 12 := by
      have : 12 * (u ^ 2 + d ^ 2) * r ^ 2 ≤ r * r ^ 2 :=
        mul_le_mul_of_nonneg_right hr12 (sq_nonneg r)
      nlinarith only [this]
    nlinarith only [h1, h2]
  have hud : 0 ≤ 2 * u * d * r := by positivity
  have hq2 : q ^ 2 ≤ r ^ 3 * T / 12 := by
    have hTl : xiStar ^ 2 * r ^ 3 / 3 + Aopt * r - B ≤ T := by
      rw [hc3, hxibar] at hT; linarith only [hT]
    have h1 : r ^ 3 * (xiStar ^ 2 * r ^ 3 / 3 + Aopt * r - B) / 12 ≤ r ^ 3 * T / 12 := by
      have : 0 ≤ r ^ 3 := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hTl this]
    linarith only [hdiff, hP, hud, h1]
  have hsq : q ≤ √(c / 12 * T) := by
    refine (le_abs_self q).trans (Real.abs_le_sqrt ?_)
    rw [hc3]; convert hq2 using 1; ring
  have h4 : 4 * π * q ≤ 4 * π * √(c / 12 * T) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hL : 4 * π * q = intL * c + intGamma * r - 4 * π * d := by
    unfold intL intGamma
    rw [hq, hc3, hAu]
    field_simp
    ring
  linarith only [h4, hL]

/-- info: 'FormalResearch.ModularBootstrap.Integrality.four_pi_sqrt_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_pi_sqrt_ge

end FormalResearch.ModularBootstrap.Integrality
