module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpRemClause

/-!
# S7 (saddle regime): the `hRem` bound of `etilde_clause_gt` for `v > 2`

C11 (2), `cts:regI-vdC`, remainders.  **Proved** (real arithmetic).  From the saddle bound `‖remInt‖ ≤ saddleRHS` (`upperIbp_s5`; `s₀ = 2^{1/3} v^{1/2} c^{-1/3}`, `c s₀³ = 2 v^{3/2} ≥ 2`) and
the S5 error bound, for `v > 2`:
`√(2c/(3x)) (‖remInt‖ + ‖E‖) ≤ C (c^{-2/3} (1 + v)^{-1/2} + c⁻¹)` (`hRem_gt`); the main term is `√c · c⁻¹ · c^{-1/2} s₀⁻¹ = c⁻¹ s₀⁻¹ ≍ c^{-2/3} v^{-1/2}`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-- **`hRem`, saddle range** `v > 2`.  Class: proved (real arithmetic). -/
theorem hRem_gt {CV CS CR CE c₀ s₁ x₀ : ℝ} (hs₁ : 0 < s₁) (hx₀ : 0 < x₀) (hCV : 0 ≤ CV) (hCS : 0 ≤ CS)
    (hCR : 0 ≤ CR) (hCE : 0 ≤ CE) (hc₀ : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {c a ψ x v : ℝ} {Rm E : ℂ}, Real.exp 1 ≤ c → x₀ ≤ x →
      v = -(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ) → 2 < v →
      (∀ s₀ : ℝ, 0 < s₀ → a + ψ / c = -(s₀ ^ 2) → 2 ≤ c * s₀ ^ 3 → ‖Rm‖ ≤ saddleRHS CV CS s₁ c s₀) →
      ‖E‖ ≤ CR / c ^ 2 + CE * Real.exp (-(c * c₀)) →
      Real.sqrt (2 * c / (3 * x)) * (‖Rm‖ + ‖E‖) ≤
        C * (c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) + c⁻¹) := by
  set c₁ : ℝ := s₁ / 2 * (5 / 12 * s₁ ^ 2) with hc₁
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  set A₁ : ℝ := 4 * CV / c₁ ^ 2 with hA₁
  set D : ℝ := 24 / 5 * CV / s₁ ^ 2 with hD
  set Cx : ℝ := Real.sqrt (2 / (3 * x₀)) with hCx
  set Cε : ℝ := CR + 2 * CE / c₀ ^ 2 with hCε
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hCx0 : 0 ≤ Cx := Real.sqrt_nonneg _
  have hCε0 : 0 ≤ Cε := by rw [hCε]; positivity
  refine ⟨Cx * (A₁ + D + Cε + 2 * (120 * CS)), by positivity, ?_⟩
  intro c a ψ x v Rm E hc hx hv hv2 hRm hE
  have hc1 : 1 ≤ c := ((Real.add_one_le_exp 1).trans hc).trans' (by norm_num)
  have hc0 : 0 < c := by linarith only [hc1]
  obtain ⟨T, hT1, hcT, h23, hm23, -, -, hsq, hci⟩ := exists_T hc1
  have hT0 : 0 < T := by linarith only [hT1]
  have hsqx := sqrt_two_c_le hc0 hx₀ hx
  obtain ⟨hp2, hp1⟩ := two_rpow_le
  set P : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) with hP
  have hp0 : 0 < P := by linarith only [hp1]
  have hv0 : 0 < v := by linarith only [hv2]
  have hahv : a + ψ / c = -(P * v) / T ^ 4 := by
    rw [h23] at hv
    have h1 : v * P = -(T ^ 4 * (a + ψ / c)) := by rw [hv]; field_simp
    rw [eq_div_iff (by positivity)]
    linear_combination h1
  -- the saddle `s₀ = w / T²`
  set w : ℝ := Real.sqrt (P * v) with hw
  have hPv : 0 < P * v := by positivity
  have hw0 : 0 < w := Real.sqrt_pos.mpr hPv
  have hw2 : w ^ 2 = P * v := Real.sq_sqrt hPv.le
  have hw21 : 2 ≤ w ^ 2 := by rw [hw2]; nlinarith only [hp1, hv2]
  have hw1 : 1 ≤ w := by nlinarith only [hw21, hw0]
  set s₀ : ℝ := w / T ^ 2 with hs₀def
  have hs₀ : 0 < s₀ := by positivity
  have hahs : a + ψ / c = -(s₀ ^ 2) := by
    rw [hahv, hs₀def, div_pow, ← pow_mul, hw2]; ring
  have hμ : 2 ≤ c * s₀ ^ 3 := by
    have : c * s₀ ^ 3 = w ^ 3 := by rw [hcT, hs₀def, div_pow, ← pow_mul]; field_simp
    rw [this]; nlinarith only [hw21, hw1, hw0]
  have hR := hRm s₀ hs₀ hahs hμ
  rw [hcT] at hR
  have hsq6 : Real.sqrt (T ^ 6) = T ^ 3 := by
    rw [show T ^ 6 = (T ^ 3) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  -- `T³ ‖Rm‖`
  have hRm' : T ^ 3 * ‖Rm‖ ≤ A₁ / T ^ 15 + D / T ^ 9 + (120 * CS) / (w * T ^ 4) := by
    have hy0 : 0 < T ^ 6 * c₁ := by positivity
    have h1 := exp_neg_le_inv_pow hy0 2
    have e6 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [e6] at h1
    have hexp : Real.exp (-(T ^ 6 * c₁)) ≤ 2 / (T ^ 6 * c₁) ^ 2 := h1
    unfold saddleRHS at hR
    rw [hsq6, ← hc₁] at hR
    have hmul : T ^ 3 * ‖Rm‖ ≤ T ^ 3 * ((T ^ 6)⁻¹ * (2 * (CV * Real.exp (-(T ^ 6 * c₁))) +
        120 * CS / (T ^ 3 * s₀) + 2 * (CV * (12 / 5 / (T ^ 6 * s₁ ^ 2))))) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    refine hmul.trans ?_
    have hexp' : 2 * (CV * Real.exp (-(T ^ 6 * c₁))) ≤ 2 * (CV * (2 / (T ^ 6 * c₁) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hCV) (by norm_num)
    have hinner : 2 * (CV * Real.exp (-(T ^ 6 * c₁))) + 120 * CS / (T ^ 3 * s₀) + 2 * (CV * (12 / 5 / (T ^ 6 * s₁ ^ 2))) ≤
        2 * (CV * (2 / (T ^ 6 * c₁) ^ 2)) + 120 * CS / (T ^ 3 * s₀) + 2 * (CV * (12 / 5 / (T ^ 6 * s₁ ^ 2))) := by
      linarith only [hexp']
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (by positivity)) (by positivity)).trans (le_of_eq ?_)
    rw [hs₀def, hA₁, hD]
    field_simp
    ring
  have hEn : T ^ 3 * ‖E‖ ≤ Cε / T ^ 6 := by
    have hy0 : 0 < c * c₀ := by positivity
    have h1 := exp_neg_le_inv_pow hy0 2
    have e6 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [e6] at h1
    have h2 : ‖E‖ ≤ Cε / T ^ 12 := by
      refine hE.trans ?_
      rw [hcT] at h1 ⊢
      have : CE * Real.exp (-(T ^ 6 * c₀)) ≤ CE * (2 / (T ^ 6 * c₀) ^ 2) := mul_le_mul_of_nonneg_left h1 hCE
      have e2 : CR / (T ^ 6) ^ 2 + CE * (2 / (T ^ 6 * c₀) ^ 2) = Cε / T ^ 12 := by
        rw [hCε]; field_simp
      linarith only [this, e2]
    calc T ^ 3 * ‖E‖ ≤ T ^ 3 * (Cε / T ^ 12) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Cε / T ^ 9 := by field_simp
      _ ≤ Cε / T ^ 6 := div_le_div_of_nonneg_left hCε0 (by positivity) (pow_le_pow_right₀ hT1 (by norm_num))
  -- `1/w ≤ 2 (1 + v)^{-1/2}`
  have hwv : 1 / w ≤ 2 * (1 + max v 0) ^ (-(1 / 2) : ℝ) := by
    have hm : max v 0 = v := max_eq_left hv0.le
    rw [hm, rpow_neg_half_eq (by linarith only [hv0])]
    have hs1 : Real.sqrt (1 + v) ≤ 2 * w := by
      rw [show 2 * w = Real.sqrt ((2 * w) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      refine Real.sqrt_le_sqrt ?_
      nlinarith only [hw2, hp1, hv2, hv0]
    have hs0 : 0 < Real.sqrt (1 + v) := Real.sqrt_pos.mpr (by linarith only [hv0])
    rw [one_div, ← one_div, div_le_iff₀ hw0]
    rw [show 2 * (Real.sqrt (1 + v))⁻¹ * w = (2 * w) / Real.sqrt (1 + v) by field_simp]
    rw [le_div_iff₀ hs0]
    linarith only [hs1]
  rw [hm23, hci]
  have hsum : T ^ 3 * (‖Rm‖ + ‖E‖) ≤ (A₁ + D + Cε) / T ^ 6 + (120 * CS) / (w * T ^ 4) := by
    rw [mul_add]
    have : (A₁ + D + Cε) / T ^ 6 = A₁ / T ^ 6 + D / T ^ 6 + Cε / T ^ 6 := by ring
    have hA : A₁ / T ^ 15 ≤ A₁ / T ^ 6 :=
      div_le_div_of_nonneg_left hA₁0 (by positivity) (pow_le_pow_right₀ hT1 (by norm_num))
    have hDD : D / T ^ 9 ≤ D / T ^ 6 :=
      div_le_div_of_nonneg_left hD0 (by positivity) (pow_le_pow_right₀ hT1 (by norm_num))
    rw [this]; linarith only [hRm', hEn, hA, hDD]
  have hmain : (120 * CS) / (w * T ^ 4) ≤ 2 * (120 * CS) * ((T ^ 4)⁻¹ * (1 + max v 0) ^ (-(1 / 2) : ℝ)) := by
    have : (120 * CS) / (w * T ^ 4) = (120 * CS) * (1 / w) * (T ^ 4)⁻¹ := by field_simp
    rw [this]
    have h0 : 0 ≤ (120 * CS) * (T ^ 4)⁻¹ := by positivity
    calc (120 * CS) * (1 / w) * (T ^ 4)⁻¹ = ((120 * CS) * (T ^ 4)⁻¹) * (1 / w) := by ring
      _ ≤ ((120 * CS) * (T ^ 4)⁻¹) * (2 * (1 + max v 0) ^ (-(1 / 2) : ℝ)) := mul_le_mul_of_nonneg_left hwv h0
      _ = _ := by ring
  have hW0 : 0 ≤ (1 + max v 0) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith only [le_max_right v 0]) _
  calc Real.sqrt (2 * c / (3 * x)) * (‖Rm‖ + ‖E‖) ≤ (Cx * Real.sqrt c) * (‖Rm‖ + ‖E‖) :=
        mul_le_mul_of_nonneg_right hsqx (by positivity)
    _ = Cx * (T ^ 3 * (‖Rm‖ + ‖E‖)) := by rw [hsq]; ring
    _ ≤ Cx * ((A₁ + D + Cε) / T ^ 6 + 2 * (120 * CS) * ((T ^ 4)⁻¹ * (1 + max v 0) ^ (-(1 / 2) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hsum.trans (by linarith only [hmain])) hCx0
    _ ≤ _ := by
        have d1 : 0 ≤ (A₁ + D + Cε) * ((T ^ 4)⁻¹ * (1 + max v 0) ^ (-(1 / 2) : ℝ)) := by positivity
        have d2 : 0 ≤ 2 * (120 * CS) * (T ^ 6)⁻¹ := by positivity
        have : Cx * ((A₁ + D + Cε) / T ^ 6 + 2 * (120 * CS) * ((T ^ 4)⁻¹ * (1 + max v 0) ^ (-(1 / 2) : ℝ))) ≤
            Cx * ((A₁ + D + Cε + 2 * (120 * CS)) * ((T ^ 4)⁻¹ * (1 + max v 0) ^ (-(1 / 2) : ℝ) + (T ^ 6)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ hCx0
          have e : (A₁ + D + Cε) / T ^ 6 = (A₁ + D + Cε) * (T ^ 6)⁻¹ := by ring
          rw [e]
          have d3 : 0 ≤ (A₁ + D + Cε) * (T ^ 6)⁻¹ := by positivity
          have d4 : 0 ≤ (2 * (120 * CS)) * ((T ^ 4)⁻¹ * (1 + max v 0) ^ (-(1 / 2) : ℝ)) := by positivity
          nlinarith only [d1, d2, d3, d4]
        refine this.trans (le_of_eq ?_)
        ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.hRem_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hRem_gt

end

end FormalResearch.ModularBootstrap.FiveTerm
