/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacBGeo

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: the saddle point `R(s) = L` and the monotonicity of `R`

`R_saddle`: for `R(τ_a) ≤ L ≤ ¼ log c` there is `s ∈ [τ_a, 2 c^{1/4}]` with `R(s) = L`; for `τ_a/2 ≤ x ≤ y ≤ 4 c^{1/4}`, `R(y) - R(x) ≥ q (y - x)/y`;
and `R(y) ≥ L + 1/2` for `y ≥ 4 c^{1/4}`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

lemma uctM_ge_log {t : ℝ} (ht : 0 < t) : Real.log (π * t / 2) ≤ uctM t := by
  unfold uctM ceEll
  set x := π * t / 2 with hx
  have hx0 : 0 < x := by positivity
  have htanh : 0 < Real.tanh x := tanh_pos_of_pos hx0
  have h1 : Real.tanh x < 1 := Real.tanh_lt_one x
  apply Real.log_le_log hx0
  rw [le_div_iff₀ htanh]
  nlinarith only [h1, hx0]

lemma one_le_log_pi : 1 ≤ Real.log π := by
  rw [Real.le_log_iff_exp_le Real.pi_pos]
  have := Real.exp_one_lt_d9
  have := Real.pi_gt_three
  linarith only [this, ‹Real.exp 1 < 2.7182818286›]

lemma rpow_quarter_ge_two {c : ℝ} (hc : 16 ≤ c) : 2 ≤ c ^ (1 / 4 : ℝ) := by
  have : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [this]; exact Real.rpow_le_rpow (by norm_num) hc (by norm_num)

/-- **The saddle point and the monotonicity of `R`.** -/
theorem R_saddle (kind : StripKernelChoice) {τa : ℝ} (hτa : 0 < τa) (hτa8 : τa ≤ 1 / 8) {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ q c₀ : ℝ, 0 < q ∧ 16 ≤ c₀ ∧ ∀ {ε c α L : ℝ}, Zp kind K4 ε c α → c₀ ≤ c →
      farRK kind K4 ε c α τa ≤ L → L ≤ 1 / 4 * Real.log c →
      ∃ s : ℝ, τa ≤ s ∧ s ≤ 2 * c ^ (1 / 4 : ℝ) ∧ farRK kind K4 ε c α s = L ∧
        (∀ x y : ℝ, τa / 2 ≤ x → x ≤ y → y ≤ 4 * c ^ (1 / 4 : ℝ) →
          q * (y - x) / y ≤ farRK kind K4 ε c α y - farRK kind K4 ε c α x) ∧
        (∀ y : ℝ, 4 * c ^ (1 / 4 : ℝ) ≤ y → L + 1 / 2 ≤ farRK kind K4 ε c α y) := by
  obtain ⟨q, K2, K3, c₁, hq, hK2, hK3, hc₁, hwin⟩ := R_window kind hτa hK4
  obtain ⟨KR, D, c₂, hKR0, hD0, hc₂, hrel⟩ := farR_rel_bounds kind 0
  obtain ⟨Kb, cb, hKb0, hcb, hbd⟩ := farR_boundsK kind 0
  have hη : 0 < 1 / (2 * (D + 1)) := by positivity
  obtain ⟨c₃, hc₃1, hc₃⟩ := FctSym.exists_rpow_neg_le (p := 3 / 4) (η := 1 / (2 * (D + 1))) (by norm_num) hη
  refine ⟨q, max c₁ (max c₂ (max c₃ (max cb 16))), hq, ?_, ?_⟩
  · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  intro ε c α L hZ hc hRτa hL
  obtain ⟨hcc₁, hcc₂, hcc₃, hccb, hc16⟩ : c₁ ≤ c ∧ c₂ ≤ c ∧ c₃ ≤ c ∧ cb ≤ c ∧ 16 ≤ c := by
    simpa [max_le_iff] using hc
  have hc0 : 0 < c := by linarith only [hc16]
  have hX2 := rpow_quarter_ge_two hc16
  set X := c ^ (1 / 4 : ℝ) with hXd
  have hX0 : 0 < X := by linarith only [hX2]
  have hτ₁X : c ^ (-(1 / 4 : ℝ)) = X⁻¹ := by rw [hXd, Real.rpow_neg hc0.le]
  have hlogX : Real.log X = 1 / 4 * Real.log c := by rw [hXd, Real.log_rpow hc0]
  have hα2 : |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
    have := hZ.hα; nlinarith only [this, sq_nonneg (c ^ (-(1 / 4 : ℝ)))]
  obtain ⟨hRcd, -⟩ := hbd hZ.hK4 hZ.hε hccb hZ.hτD hZ.hK4τ hα2
  obtain ⟨hRm, -⟩ := hrel hZ.hK4 hZ.hε hcc₂ hZ.hτD hZ.hK4τ hα2
  have hτ3 : (c ^ (-(1 / 4 : ℝ))) ^ 3 = c ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hDτ : D * (c ^ (-(1 / 4 : ℝ))) ^ 3 ≤ 1 / 2 := by
    rw [hτ3]
    have h1 := hc₃ c hcc₃
    calc D * c ^ (-(3 / 4 : ℝ)) ≤ D * (1 / (2 * (D + 1))) := mul_le_mul_of_nonneg_left h1 hD0
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hD0]
  have hRm' : ∀ t : ℝ, 0 < t → |farRK kind K4 ε c α t - uctM t| ≤ 1 / 2 := fun t ht =>
    (hRm t ht).trans hDτ
  have hcont : ContinuousOn (farRK kind K4 ε c α) (Ioi 0) := hRcd.continuousOn
  -- monotonicity
  have hmono : ∀ x y : ℝ, τa / 2 ≤ x → x ≤ y → y ≤ 4 * X →
      q * (y - x) / y ≤ farRK kind K4 ε c α y - farRK kind K4 ε c α x := by
    intro x y hx hxy hy
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    · have hsub : Icc x y ⊆ Ioi 0 := fun z hz => lt_of_lt_of_le hx0 hz.1
      obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope (farRK kind K4 ε c α) hlt (hcont.mono hsub)
        ((hRcd.differentiableOn (by simp)).mono (fun z hz => lt_of_lt_of_le hx0 hz.1.le))
      have hξ0 : 0 < ξ := lt_trans hx0 hξ.1
      obtain ⟨hlo, -⟩ := hwin hZ.hε (le_trans (le_max_left _ _) hc) hZ.hτD hZ.hK4τ hZ.hα ξ
        (by linarith only [hx, hξ.1]) (by linarith only [hξ.2, hy])
      rw [iteratedDeriv_one] at hlo
      have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
      have h1 : q / y ≤ q / ξ := div_le_div_of_nonneg_left hq.le hξ0 hξ.2.le
      have h2 : q / y ≤ deriv (farRK kind K4 ε c α) ξ := h1.trans hlo
      have h3 : deriv (farRK kind K4 ε c α) ξ * (y - x) = farRK kind K4 ε c α y - farRK kind K4 ε c α x := by
        rw [hξd]; field_simp
      calc q * (y - x) / y = q / y * (y - x) := by ring
        _ ≤ deriv (farRK kind K4 ε c α) ξ * (y - x) := mul_le_mul_of_nonneg_right h2 (by linarith only [hlt])
        _ = _ := h3
  -- the upper end
  have hRend : L ≤ farRK kind K4 ε c α (2 * X) := by
    have h2X : 0 < 2 * X := by positivity
    have h1 := uctM_ge_log h2X
    have h2 : π * (2 * X) / 2 = π * X := by ring
    rw [h2, Real.log_mul Real.pi_pos.ne' hX0.ne', hlogX] at h1
    have h3 := hRm' (2 * X) h2X
    have h4 := one_le_log_pi
    have := (abs_le.mp h3).1
    linarith only [h1, this, h4, hL]
  have hτa0 : 0 < τa := hτa
  have hsubI : Icc τa (2 * X) ⊆ Ioi 0 := fun z hz => lt_of_lt_of_le hτa0 hz.1
  obtain ⟨s, hs, hsL⟩ := intermediate_value_Icc (by linarith only [hX2, hτa8] : τa ≤ 2 * X)
    (hcont.mono hsubI) ⟨hRτa, hRend⟩
  refine ⟨s, hs.1, hs.2, hsL, hmono, ?_⟩
  intro y hy
  have hy0 : 0 < y := by linarith only [hy, hX0]
  have hmY : uctM (4 * X) ≤ uctM y :=
    uctM_strictMonoOn.monotoneOn (show (4 * X) ∈ Set.Ioi (0 : ℝ) from Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr hy0) hy
  have h1 := uctM_ge_log (show 0 < 4 * X by positivity)
  have h2 : π * (4 * X) / 2 = 2 * (π * X) := by ring
  rw [h2, Real.log_mul (by norm_num) (by positivity), Real.log_mul Real.pi_pos.ne' hX0.ne', hlogX] at h1
  have h3 := hRm' y hy0
  have h4 := one_le_log_pi
  have h5 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have := (abs_le.mp h3).1
  linarith only [h1, hmY, this, h4, h5, hL]

/-- info: 'FormalResearch.SignUncertainty.R_saddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms R_saddle

end FormalResearch.SignUncertainty
