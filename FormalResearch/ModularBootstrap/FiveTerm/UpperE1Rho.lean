module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Mc
public import FormalResearch.ModularBootstrap.Upper.Ramped.LangerTauBounds

/-!
# FIVE-U package E1, tip bounds for `ρ_U`, `ρ_U'` and `c r_a → ∞` (Lemma C11 (1), `cts:upper-design` (1))

Elementary inputs of the `M_c'`/`M_c''` comparison with `c' ρ_U`, `c' ρ_U'`: on `r = x - ξ_* ∈ (0, 1]`,
`3 k_tip √r ≤ ρ_U ≤ (3 k_tip + 4/3) √r` and `ρ_U' ≥ 9 k_tip²/(2 ρ_U)`; always `ρ_U' ≥ 4/3` and `ρ_U' ≤ ρ_U / r`;
and any point `x > ξ_*` with `c' N(x) ≥ 3/8` has `c' (x - ξ_*) ≥ R_0` once `c' ≥ c_2(R_0)`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped

lemma rhoU_ge_sqrt {x : ℝ} (hx : xiStar ≤ x) : 3 * kTip * √(x - xiStar) ≤ rhoU x := by
  have h := (le_max_left _ _).trans (rhoU_ge_max (r := x - xiStar) (by linarith))
  rwa [add_sub_cancel] at h

lemma rhoU_ge_lin {x : ℝ} (hx : xiStar ≤ x) : 4 / 3 * (x - xiStar) ≤ rhoU x := by
  have h := (le_max_right _ _).trans (rhoU_ge_max (r := x - xiStar) (by linarith))
  rwa [add_sub_cancel] at h

lemma rhoU_le_sqrt {x : ℝ} (hx : xiStar ≤ x) (hr : x - xiStar ≤ 1) :
    rhoU x ≤ (3 * kTip + 4 / 3) * √(x - xiStar) := by
  have hk := kTip_pos
  set r := x - xiStar with hrdef
  have hr0 : 0 ≤ r := by linarith
  have hsq := (rhoU_sq_bounds hr0).2
  rw [hrdef, add_sub_cancel] at hsq
  have hs : √r ^ 2 = r := Real.sq_sqrt hr0
  have hs0 := Real.sqrt_nonneg r
  have hsr : r ≤ √r := by
    rw [← Real.sqrt_one] at hr
    nlinarith [Real.sqrt_le_sqrt hr, Real.sqrt_one, hs, hs0]
  have hB : rhoU x ≤ 3 * kTip * √r + 4 / 3 * r := by
    by_contra h
    push Not at h
    have hnn := rhoU_nonneg x
    nlinarith [mul_nonneg hk.le hs0, mul_nonneg (mul_nonneg hk.le hs0) hr0]
  nlinarith

/-- `2 ρ ρ' = d/dr (ρ_U(ξ_*+r)²)`. -/
lemma two_mul_rhoU_mul_deriv {x : ℝ} (hx : xiStar < x) :
    2 * rhoU x * rhoUDeriv x = rhoUSqDeriv (x - xiStar) := by
  have hr : 0 < x - xiStar := sub_pos.mpr hx
  have h_rho : HasDerivAt (fun t => rhoU (xiStar + t)) (rhoUDeriv (xiStar + (x - xiStar))) (x - xiStar) := by
    have h1 := hasDerivAt_rhoU (show xiStar < xiStar + (x - xiStar) by linarith)
    have hl : HasDerivAt (fun t => xiStar + t) 1 (x - xiStar) := (hasDerivAt_id _).const_add xiStar
    have hc := h1.comp (x - xiStar) hl
    simp only [Function.comp_def, mul_one] at hc
    exact hc
  have h2 := h_rho.pow 2
  have h3 := hasDerivAt_rhoUSq hr
  have := h3.unique h2
  rw [add_sub_cancel] at this
  rw [this]; simp

lemma rhoUDeriv_ge_tip {x : ℝ} (hx : xiStar < x) (hr : x - xiStar ≤ 1) :
    9 * kTip ^ 2 / (2 * ((3 * kTip + 4 / 3) * √(x - xiStar))) ≤ rhoUDeriv x := by
  have hk := kTip_pos
  have hr0 : 0 < x - xiStar := sub_pos.mpr hx
  have hρ := rhoU_pos hx
  have hb := (rhoUSqDeriv_bounds hr0).1
  have h2 := two_mul_rhoU_mul_deriv hx
  have hup := rhoU_le_sqrt hx.le hr
  have hKρ : 0 < (3 * kTip + 4 / 3) * √(x - xiStar) := by
    have := Real.sqrt_pos.mpr hr0; positivity
  rw [div_le_iff₀ (by positivity)]
  have hd0 : 0 ≤ rhoUDeriv x := by
    have := rhoUDeriv_ge hx; linarith
  nlinarith [mul_le_mul_of_nonneg_right hup hd0]

lemma rhoUDeriv_le_div {x : ℝ} (hx : xiStar < x) : rhoUDeriv x ≤ rhoU x / (x - xiStar) := by
  have hr0 : 0 < x - xiStar := sub_pos.mpr hx
  have h := (logDeriv_rhoU_bounds hr0).2
  rw [add_sub_cancel] at h
  have hρ := rhoU_pos hx
  rw [div_le_div_iff₀ hρ hr0] at h
  rw [le_div_iff₀ hr0]
  nlinarith

lemma rpow_three_halves' {r : ℝ} (hr : 0 ≤ r) : r ^ (3 / 2 : ℝ) = r * √r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  · rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr, Real.rpow_one]

/-- `c N(x) ≥ 3/8` forces `c (x - ξ_*) ≥ R_0` for large `c`, uniformly in `x`. -/
theorem rc_large (R0 : ℝ) : ∃ c2 : ℝ, 1 ≤ c2 ∧ ∀ c : ℝ, c2 ≤ c → ∀ x : ℝ, xiStar < x →
    3 / 8 ≤ c * cumulN x → R0 ≤ c * (x - xiStar) := by
  have hk := kTip_pos
  have hC1 := c1K0_pos
  set T : ℝ := 8 / 3 * kTip * (1 + c1K0) * (max R0 1) * √(max R0 1) with hT
  have hR1 : 1 ≤ max R0 1 := le_max_right _ _
  have hT0 : 0 < T := by
    have := Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < max R0 1); positivity
  refine ⟨max (max R0 1) (T ^ 2 + 1), by
    exact le_trans (by nlinarith [sq_nonneg T]) (le_max_right _ _), fun c hc x hx hN => ?_⟩
  have hcR : max R0 1 ≤ c := (le_max_left _ _).trans hc
  have hcT : T ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  set r := x - xiStar with hr
  have hr0 : 0 < r := sub_pos.mpr hx
  by_contra hcon
  push Not at hcon
  have hcr : c * r < max R0 1 := lt_of_lt_of_le hcon (le_max_left _ _)
  by_cases hr1 : 1 ≤ r
  · have : c ≤ c * r := by nlinarith
    linarith
  · push Not at hr1
    have hb := (cumulN_bounds (r := r) hr0.le).2
    rw [hr, add_sub_cancel] at hb
    rw [rpow_three_halves' hr0.le] at hb
    have hs0 := Real.sqrt_nonneg r
    have hsr : √r < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith
    have h1 : cumulN x ≤ kTip * (1 + c1K0) * (r * √r) := by
      have : (1 + c1K0 * r) ≤ 1 + c1K0 := by nlinarith
      calc cumulN x ≤ kTip * (r * √r) * (1 + c1K0 * r) := hb
        _ ≤ kTip * (r * √r) * (1 + c1K0) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have h2 : 3 / 8 ≤ kTip * (1 + c1K0) * (c * r * √r) := by
      have := mul_le_mul_of_nonneg_left h1 hc0.le
      nlinarith [this, hN]
    -- c r √r < M^{3/2}/√c  with M = max R0 1
    set M := max R0 1 with hM
    have hM0 : 0 < M := by linarith
    have hsc : √r * √c < √M := by
      rw [← Real.sqrt_mul hr0.le]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hsqc : 0 < √c := Real.sqrt_pos.mpr hc0
    have hcc : c = √c * √c := (Real.mul_self_sqrt hc0.le).symm
    have h3 : c * r * √r * √c < M * √M := by
      have : c * r * √r * √c = (c * r) * (√r * √c) := by ring
      rw [this]
      calc (c * r) * (√r * √c) ≤ M * (√r * √c) :=
            mul_le_mul_of_nonneg_right hcr.le (by positivity)
        _ < M * √M := mul_lt_mul_of_pos_left hsc hM0
    have h4 : 3 / 8 * √c < kTip * (1 + c1K0) * (M * √M) := by
      have h5 : kTip * (1 + c1K0) * (c * r * √r * √c) < kTip * (1 + c1K0) * (M * √M) :=
        mul_lt_mul_of_pos_left h3 (by positivity)
      have h6 : 3 / 8 * √c ≤ kTip * (1 + c1K0) * (c * r * √r) * √c :=
        mul_le_mul_of_nonneg_right h2 hsqc.le
      nlinarith [h5, h6]
    have h7 : √c < T := by
      have : √c < 8 / 3 * (kTip * (1 + c1K0) * (M * √M)) := by linarith
      calc √c < 8 / 3 * (kTip * (1 + c1K0) * (M * √M)) := this
        _ = T := by rw [hT]; ring
    have h8 : c < T ^ 2 := by
      calc c = √c ^ 2 := (Real.sq_sqrt hc0.le).symm
        _ < T ^ 2 := by gcongr
    linarith

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
