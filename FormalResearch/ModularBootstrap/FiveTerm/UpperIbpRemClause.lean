module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpS5
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpEtildeClause

/-!
# S7: the `hRem` bound of `etilde_clause_gt` / `etilde_clause_lobe` from the line bound

C11 (2), `cts:regI-vdC`, remainders.  **Proved** (real arithmetic).  `√c · remLineRHS` for the horizontal line `Im s = h`, `κ c^{-1/3} ≤ h`:

`√c · RHS ≤ CK (2 + s₁) c^{-1/2} h^{-1/2} e^{-(5/12) c h s₁²} + CK √π c⁻¹ h⁻¹ e^{-c h(â - h²/3)}`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-- The right-hand side of the line bound of `upperIbp_s5`. -/
def remLineRHS (CK s₁ c ahr h : ℝ) : ℝ :=
  c⁻¹ * ((CK * h ^ (-(1 : ℝ) / 2)) * (Real.exp (-(c * (5 / 12 * h * s₁ ^ 2))) * (2 + 2 * (s₁ / 2 - h)) +
    Real.exp (-(c * (h * (ahr - h ^ 2 / 3)))) * Real.sqrt (π / (c * h))))

lemma exp_neg_le_inv {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ y⁻¹ := by
  have h1 := Real.add_one_le_exp y
  rw [Real.exp_neg]
  exact inv_anti₀ hy (by linarith only [h1])

lemma exp_neg_le_inv_pow {y : ℝ} (hy : 0 < y) (n : ℕ) : Real.exp (-y) ≤ (n.factorial : ℝ) / y ^ n := by
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos y) (pow_pos hy n)]
  have := Real.pow_div_factorial_le_exp y hy.le n
  rw [div_le_iff₀ (by positivity)] at this
  linarith only [this]

lemma rpow_neg_half_mul_sqrt {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    Real.sqrt c * (c⁻¹ * (h ^ (-(1 : ℝ) / 2) * Real.sqrt (π / (c * h)))) = Real.sqrt π * (c⁻¹ * h⁻¹) := by
  have e1 : h ^ (-(1 : ℝ) / 2) = (Real.sqrt h)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hh.le]; norm_num
  rw [e1, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul hc.le]
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have h1 : c⁻¹ = (Real.sqrt c)⁻¹ ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hc.le]
  have h2 : h⁻¹ = (Real.sqrt h)⁻¹ ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hh.le]
  rw [h2]
  field_simp

/-- `√c · RHS` split into the two terms. -/
lemma sqrt_mul_remLineRHS_le {c h s₁ CK ahr : ℝ} (hc : 0 < c) (hh : 0 < h) (hCK : 0 ≤ CK) :
    Real.sqrt c * remLineRHS CK s₁ c ahr h ≤
      CK * (2 + s₁) * (Real.sqrt c * c⁻¹ * h ^ (-(1 : ℝ) / 2)) * Real.exp (-(c * (5 / 12 * h * s₁ ^ 2))) +
        CK * Real.sqrt π * (c⁻¹ * h⁻¹) * Real.exp (-(c * (h * (ahr - h ^ 2 / 3)))) := by
  unfold remLineRHS
  have hk := rpow_neg_half_mul_sqrt hc hh
  have hh0 : 0 ≤ h ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hh.le _
  have hE1 : 0 ≤ Real.exp (-(c * (5 / 12 * h * s₁ ^ 2))) := (Real.exp_pos _).le
  have hE2 : 0 ≤ Real.exp (-(c * (h * (ahr - h ^ 2 / 3)))) := (Real.exp_pos _).le
  have hsc : 0 ≤ Real.sqrt c * c⁻¹ * h ^ (-(1 : ℝ) / 2) := by positivity
  have h2 : 2 + 2 * (s₁ / 2 - h) ≤ 2 + s₁ := by linarith only [hh]
  calc Real.sqrt c * (c⁻¹ * ((CK * h ^ (-(1 : ℝ) / 2)) * (Real.exp (-(c * (5 / 12 * h * s₁ ^ 2))) * (2 + 2 * (s₁ / 2 - h)) +
        Real.exp (-(c * (h * (ahr - h ^ 2 / 3)))) * Real.sqrt (π / (c * h)))))
      = CK * ((Real.sqrt c * c⁻¹ * h ^ (-(1 : ℝ) / 2)) * (Real.exp (-(c * (5 / 12 * h * s₁ ^ 2))) * (2 + 2 * (s₁ / 2 - h)))) +
        CK * Real.exp (-(c * (h * (ahr - h ^ 2 / 3)))) * (Real.sqrt c * (c⁻¹ * (h ^ (-(1 : ℝ) / 2) * Real.sqrt (π / (c * h))))) := by
          ring
    _ ≤ CK * ((Real.sqrt c * c⁻¹ * h ^ (-(1 : ℝ) / 2)) * (Real.exp (-(c * (5 / 12 * h * s₁ ^ 2))) * (2 + s₁))) +
        CK * Real.exp (-(c * (h * (ahr - h ^ 2 / 3)))) * (Real.sqrt π * (c⁻¹ * h⁻¹)) := by
          rw [hk]
          gcongr
    _ = _ := by ring

lemma rpow_neg_half_le {h κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hh : κ / T ^ 2 ≤ h) :
    h ^ (-(1 : ℝ) / 2) ≤ T / Real.sqrt κ := by
  have hκ0 : 0 < κ / T ^ 2 := by positivity
  have hh0 : 0 < h := hκ0.trans_le hh
  have e1 : h ^ (-(1 : ℝ) / 2) = (Real.sqrt h)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hh0.le]; norm_num
  rw [e1]
  have hsκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have h1 : Real.sqrt κ / T ≤ Real.sqrt h := by
    have : Real.sqrt (κ / T ^ 2) = Real.sqrt κ / T := by
      rw [Real.sqrt_div hκ.le, Real.sqrt_sq hT.le]
    rw [← this]; exact Real.sqrt_le_sqrt hh
  rw [inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hh0) hsκ]
  calc 1 * Real.sqrt κ = T * (Real.sqrt κ / T) := by field_simp
    _ ≤ T * Real.sqrt h := mul_le_mul_of_nonneg_left h1 hT.le

/-- **The `√c · remLineRHS` bound in the scale `c = T⁶`** (mid range of `h ≍ c^{-1/3}`).  Class: proved. -/
theorem sqrt_mul_remLineRHS_core {T s₁ CK ahr h Y : ℝ} (hT : 1 ≤ T) (hs₁ : 0 < s₁) (hCK : 0 ≤ CK)
    (hh1 : (s₁ / 2) / T ^ 2 ≤ h) (hY : Y ≤ T ^ 6 * (h * (ahr - h ^ 2 / 3))) :
    Real.sqrt (T ^ 6) * remLineRHS CK s₁ (T ^ 6) ahr h ≤
      CK * (2 + s₁) * (Real.sqrt (s₁ / 2))⁻¹ * (6 / ((5 / 12 * s₁ ^ 2 * (s₁ / 2)) ^ 3)) / T ^ 14 +
        CK * Real.sqrt π * (s₁ / 2)⁻¹ * Real.exp (-Y) / T ^ 4 := by
  have hT0 : 0 < T := by linarith only [hT]
  have hκ : 0 < s₁ / 2 := by positivity
  have hc : 0 < T ^ 6 := by positivity
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh1
  have hsq : Real.sqrt (T ^ 6) = T ^ 3 := by
    rw [show T ^ 6 = (T ^ 3) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have key := sqrt_mul_remLineRHS_le (c := T ^ 6) (h := h) (s₁ := s₁) (CK := CK) (ahr := ahr) hc hh0 hCK
  refine key.trans ?_
  -- first term
  have hA : Real.sqrt (T ^ 6) * (T ^ 6)⁻¹ * h ^ (-(1 : ℝ) / 2) ≤ (Real.sqrt (s₁ / 2))⁻¹ / T ^ 2 := by
    have := rpow_neg_half_le hκ hT0 hh1
    rw [hsq]
    calc T ^ 3 * (T ^ 6)⁻¹ * h ^ (-(1 : ℝ) / 2) ≤ T ^ 3 * (T ^ 6)⁻¹ * (T / Real.sqrt (s₁ / 2)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (Real.sqrt (s₁ / 2))⁻¹ / T ^ 2 := by field_simp
  have hy : 5 / 12 * s₁ ^ 2 * (s₁ / 2) * T ^ 4 ≤ T ^ 6 * (5 / 12 * h * s₁ ^ 2) := by
    have : T ^ 4 * (s₁ / 2) ≤ T ^ 6 * h := by
      have := mul_le_mul_of_nonneg_left hh1 (by positivity : 0 ≤ T ^ 6)
      have e : T ^ 6 * ((s₁ / 2) / T ^ 2) = T ^ 4 * (s₁ / 2) := by field_simp
      linarith only [this, e]
    nlinarith only [this, sq_nonneg s₁, mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 5 / 12 * s₁ ^ 2)]
  have hμ0 : 0 < 5 / 12 * s₁ ^ 2 * (s₁ / 2) := by positivity
  have hE1 : Real.exp (-(T ^ 6 * (5 / 12 * h * s₁ ^ 2))) ≤ 6 / ((5 / 12 * s₁ ^ 2 * (s₁ / 2)) ^ 3) / T ^ 12 := by
    have hy0 : 0 < T ^ 6 * (5 / 12 * h * s₁ ^ 2) := by positivity
    have h1 := exp_neg_le_inv_pow hy0 3
    have h2 : (5 / 12 * s₁ ^ 2 * (s₁ / 2) * T ^ 4) ^ 3 ≤ (T ^ 6 * (5 / 12 * h * s₁ ^ 2)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hy 3
    refine h1.trans ?_
    have e : (5 / 12 * s₁ ^ 2 * (s₁ / 2) * T ^ 4) ^ 3 = (5 / 12 * s₁ ^ 2 * (s₁ / 2)) ^ 3 * T ^ 12 := by ring
    rw [e] at h2
    rw [div_div]
    have e6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [e6]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
  -- second term
  have hB : (T ^ 6)⁻¹ * h⁻¹ ≤ (s₁ / 2)⁻¹ / T ^ 4 := by
    have : h⁻¹ ≤ T ^ 2 / (s₁ / 2) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hh0 hκ]
      have := mul_le_mul_of_nonneg_left hh1 (by positivity : 0 ≤ T ^ 2)
      have e : T ^ 2 * ((s₁ / 2) / T ^ 2) = s₁ / 2 := by field_simp
      nlinarith only [this, e]
    calc (T ^ 6)⁻¹ * h⁻¹ ≤ (T ^ 6)⁻¹ * (T ^ 2 / (s₁ / 2)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = (s₁ / 2)⁻¹ / T ^ 4 := by field_simp
  have hE2 : Real.exp (-(T ^ 6 * (h * (ahr - h ^ 2 / 3)))) ≤ Real.exp (-Y) := Real.exp_le_exp.mpr (by linarith only [hY])
  have hC1 : 0 ≤ CK * (2 + s₁) := by positivity
  have t1 : CK * (2 + s₁) * (Real.sqrt (T ^ 6) * (T ^ 6)⁻¹ * h ^ (-(1 : ℝ) / 2)) *
      Real.exp (-(T ^ 6 * (5 / 12 * h * s₁ ^ 2))) ≤
      CK * (2 + s₁) * (Real.sqrt (s₁ / 2))⁻¹ * (6 / ((5 / 12 * s₁ ^ 2 * (s₁ / 2)) ^ 3)) / T ^ 14 := by
    have a1 : CK * (2 + s₁) * (Real.sqrt (T ^ 6) * (T ^ 6)⁻¹ * h ^ (-(1 : ℝ) / 2)) *
        Real.exp (-(T ^ 6 * (5 / 12 * h * s₁ ^ 2))) ≤
        CK * (2 + s₁) * ((Real.sqrt (s₁ / 2))⁻¹ / T ^ 2) * (6 / ((5 / 12 * s₁ ^ 2 * (s₁ / 2)) ^ 3) / T ^ 12) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA hC1) hE1 (Real.exp_pos _).le (by positivity)
    refine a1.trans_eq ?_
    field_simp
  have t2 : CK * Real.sqrt π * ((T ^ 6)⁻¹ * h⁻¹) * Real.exp (-(T ^ 6 * (h * (ahr - h ^ 2 / 3)))) ≤
      CK * Real.sqrt π * (s₁ / 2)⁻¹ * Real.exp (-Y) / T ^ 4 := by
    have a2 := mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ CK * Real.sqrt π)) hE2
      (Real.exp_pos _).le (by positivity)
    refine a2.trans_eq ?_
    field_simp
  exact add_le_add t1 t2

/-- The scale `T = c^{1/6}`. -/
lemma exists_T {c : ℝ} (hc : 1 ≤ c) : ∃ T : ℝ, 1 ≤ T ∧ c = T ^ 6 ∧ c ^ (2 / 3 : ℝ) = T ^ 4 ∧
    c ^ (-(2 / 3) : ℝ) = (T ^ 4)⁻¹ ∧ c ^ (-(4 / 3) : ℝ) = (T ^ 8)⁻¹ ∧ c ^ (-(3 / 2) : ℝ) = (T ^ 9)⁻¹ ∧
    Real.sqrt c = T ^ 3 ∧ c⁻¹ = (T ^ 6)⁻¹ := by
  have hc0 : 0 < c := by linarith only [hc]
  set T : ℝ := c ^ (1 / 6 : ℝ) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow hc (by norm_num)
  have hT0 : 0 < T := by linarith only [hT1]
  have hcT : c = T ^ 6 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hp : ∀ r : ℝ, c ^ r = T ^ (6 * r) := fun r => by
    rw [hT, ← Real.rpow_mul hc0.le]; congr 1; ring
  have hpn : ∀ n : ℕ, T ^ (n : ℝ) = T ^ n := fun n => Real.rpow_natCast T n
  refine ⟨T, hT1, hcT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, show (6 * (2 / 3 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, hpn]
  · rw [hp, show (6 * (-(2 / 3) : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT0.le, hpn]
  · rw [hp, show (6 * (-(4 / 3) : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT0.le, hpn]
  · rw [hp, show (6 * (-(3 / 2) : ℝ)) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT0.le, hpn]
  · rw [hcT, show T ^ 6 = (T ^ 3) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  · rw [hcT]

lemma sqrt_two_c_le {c x x₀ : ℝ} (hc : 0 < c) (hx₀ : 0 < x₀) (hx : x₀ ≤ x) :
    Real.sqrt (2 * c / (3 * x)) ≤ Real.sqrt (2 / (3 * x₀)) * Real.sqrt c := by
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / (3 * x₀))]
  refine Real.sqrt_le_sqrt ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hx, hc, hx₀, mul_le_mul_of_nonneg_left hx hc.le]

lemma two_rpow_le : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ∧ 1 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := by
  refine ⟨?_, Real.one_le_rpow (by norm_num) (by norm_num)⟩
  calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

/-- **`hRem`, mid range** `v ≤ 2`: from the line bound with `h = min(2c^{-1/3}, s₁/2)`.  Class: proved (real arithmetic). -/
theorem hRem_mid {CK CR CE c₀ s₁ x₀ : ℝ} (hs₁ : 0 < s₁) (hs₁1 : s₁ ≤ 1) (hx₀ : 0 < x₀) (hCK : 0 ≤ CK)
    (hCR : 0 ≤ CR) (hCE : 0 ≤ CE) (hc₀ : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {c a ψ x v : ℝ} {Rm E : ℂ}, Real.exp 1 ≤ c → x₀ ≤ x →
      v = -(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ) → v ≤ 2 →
      (∀ h : ℝ, 0 < h → h ≤ s₁ / 2 → ‖Rm‖ ≤ remLineRHS CK s₁ c (a + ψ / c) h) →
      ‖E‖ ≤ CR / c ^ 2 + CE * Real.exp (-(c * c₀)) →
      Real.sqrt (2 * c / (3 * x)) * (‖Rm‖ + ‖E‖) ≤
        C * (c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) + c⁻¹) := by
  set α : ℝ := CK * (2 + s₁) * (Real.sqrt (s₁ / 2))⁻¹ * (6 / ((5 / 12 * s₁ ^ 2 * (s₁ / 2)) ^ 3)) with hα
  set β : ℝ := CK * Real.sqrt π * (s₁ / 2)⁻¹ with hβ
  set Cx : ℝ := Real.sqrt (2 / (3 * x₀)) with hCx
  set Cε : ℝ := CR + 2 * CE / c₀ ^ 2 with hCε
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hCx0 : 0 ≤ Cx := Real.sqrt_nonneg _
  have hCε0 : 0 ≤ Cε := by rw [hCε]; positivity
  have h30 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  refine ⟨Cx * ((α + β * Real.exp 11) * Real.sqrt 3 + Cε), by positivity, ?_⟩
  intro c a ψ x v Rm E hc hx hv hv2 hRm hE
  have hc1 : 1 ≤ c := ((Real.add_one_le_exp 1).trans hc).trans' (by norm_num)
  have hc0 : 0 < c := by linarith only [hc1]
  obtain ⟨T, hT1, hcT, h23, hm23, -, -, hsq, hci⟩ := exists_T hc1
  have hT0 : 0 < T := by linarith only [hT1]
  have hsqx := sqrt_two_c_le hc0 hx₀ hx
  -- the phase
  obtain ⟨hp2, hp1⟩ := two_rpow_le
  have hp0 : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) := by linarith only [hp1]
  have hahr : -(4 / T ^ 4) ≤ a + ψ / c := by
    rw [h23] at hv
    have h1 : T ^ 4 * (a + ψ / c) = -((2 : ℝ) ^ (2 / 3 : ℝ) * v) := by
      rw [hv]; field_simp
    have h2 : -4 ≤ T ^ 4 * (a + ψ / c) := by
      rw [h1]
      nlinarith only [hp2, hp1, hv2, mul_le_mul_of_nonneg_left hv2 hp0.le]
    have e : -(4 / T ^ 4) = -4 / T ^ 4 := by ring
    rw [e, div_le_iff₀ (by positivity), mul_comm]
    exact h2
  set ahr : ℝ := a + ψ / c with hahrdef
  set h : ℝ := min (2 / T ^ 2) (s₁ / 2) with hhdef
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT1
  have hh0 : 0 < h := lt_min (by positivity) (by positivity)
  have hhd : h ≤ s₁ / 2 := min_le_right _ _
  have hh2 : h ≤ 2 / T ^ 2 := min_le_left _ _
  have hh1 : (s₁ / 2) / T ^ 2 ≤ h := by
    refine le_min ?_ ?_
    · exact div_le_div_of_nonneg_right (by linarith only [hs₁1]) (by positivity)
    · exact div_le_self (by positivity) hT2
  have hY : -11 ≤ T ^ 6 * (h * (ahr - h ^ 2 / 3)) := by
    have hh2' : h ^ 2 ≤ (2 / T ^ 2) ^ 2 := pow_le_pow_left₀ hh0.le hh2 2
    have e1 : (2 / T ^ 2) ^ 2 = 4 / T ^ 4 := by field_simp; ring
    have hbd : T ^ 6 * (h * (4 / T ^ 4 + 4 / T ^ 4 / 3)) ≤ 11 := by
      have : h * (4 / T ^ 4 + 4 / T ^ 4 / 3) ≤ (2 / T ^ 2) * (16 / 3 / T ^ 4) := by
        have : 4 / T ^ 4 + 4 / T ^ 4 / 3 = 16 / 3 / T ^ 4 := by ring
        rw [this]
        exact mul_le_mul hh2 le_rfl (by positivity) (by positivity)
      calc T ^ 6 * (h * (4 / T ^ 4 + 4 / T ^ 4 / 3)) ≤ T ^ 6 * ((2 / T ^ 2) * (16 / 3 / T ^ 4)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 32 / 3 := by field_simp; norm_num
        _ ≤ 11 := by norm_num
    have : h * (ahr - h ^ 2 / 3) ≥ -(h * (4 / T ^ 4 + 4 / T ^ 4 / 3)) := by
      nlinarith only [mul_le_mul_of_nonneg_left hahr hh0.le, mul_le_mul_of_nonneg_left hh2' hh0.le, e1, hh0]
    nlinarith only [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ T ^ 6), hbd]
  have hR := hRm h hh0 hhd
  rw [hcT] at hR
  have hsq6 : Real.sqrt (T ^ 6) = T ^ 3 := by
    rw [show T ^ 6 = (T ^ 3) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hcore := sqrt_mul_remLineRHS_core hT1 hs₁ hCK hh1 hY
  rw [neg_neg] at hcore
  have hRm' : Real.sqrt c * ‖Rm‖ ≤ (α + β * Real.exp 11) / T ^ 4 := by
    have h1 : Real.sqrt (T ^ 6) * ‖Rm‖ ≤ Real.sqrt (T ^ 6) * remLineRHS CK s₁ (T ^ 6) ahr h :=
      mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)
    rw [hcT]
    refine h1.trans (hcore.trans ?_)
    have hT14 : α / T ^ 14 ≤ α / T ^ 4 := div_le_div_of_nonneg_left hα0 (by positivity)
      (pow_le_pow_right₀ hT1 (by norm_num))
    have e : β * Real.exp 11 / T ^ 4 = CK * Real.sqrt π * (s₁ / 2)⁻¹ * Real.exp 11 / T ^ 4 := by rw [hβ]
    rw [add_div, ← e]
    linarith only [hT14]
  have hEn : Real.sqrt c * ‖E‖ ≤ Cε / T ^ 6 := by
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
    rw [hsq]
    calc T ^ 3 * ‖E‖ ≤ T ^ 3 * (Cε / T ^ 12) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Cε / T ^ 9 := by field_simp
      _ ≤ Cε / T ^ 6 := div_le_div_of_nonneg_left hCε0 (by positivity) (pow_le_pow_right₀ hT1 (by norm_num))
  -- the weight
  have hW : 1 ≤ Real.sqrt 3 * (1 + max v 0) ^ (-(1 / 2) : ℝ) := by
    have hm : 0 ≤ max v 0 := le_max_right _ _
    have h3 : (3 : ℝ) ^ (-(1 / 2) : ℝ) ≤ (1 + max v 0) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [hm]) (by linarith only [max_le hv2 (by norm_num : (0 : ℝ) ≤ 2)])
        (by norm_num)
    have h4 : Real.sqrt 3 * (3 : ℝ) ^ (-(1 / 2) : ℝ) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]; norm_num
    calc (1 : ℝ) = Real.sqrt 3 * (3 : ℝ) ^ (-(1 / 2) : ℝ) := h4.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
  rw [hm23, hci]
  have hsum : Real.sqrt c * (‖Rm‖ + ‖E‖) ≤ (α + β * Real.exp 11) / T ^ 4 + Cε / T ^ 6 := by
    rw [mul_add]; linarith only [hRm', hEn]
  calc Real.sqrt (2 * c / (3 * x)) * (‖Rm‖ + ‖E‖) ≤ (Cx * Real.sqrt c) * (‖Rm‖ + ‖E‖) :=
        mul_le_mul_of_nonneg_right hsqx (by positivity)
    _ = Cx * (Real.sqrt c * (‖Rm‖ + ‖E‖)) := by ring
    _ ≤ Cx * ((α + β * Real.exp 11) / T ^ 4 + Cε / T ^ 6) := mul_le_mul_of_nonneg_left hsum hCx0
    _ ≤ _ := by
        have hA0 : 0 ≤ α + β * Real.exp 11 := by positivity
        have e1 : (α + β * Real.exp 11) / T ^ 4 ≤
            (α + β * Real.exp 11) * Real.sqrt 3 * ((1 + max v 0) ^ (-(1 / 2) : ℝ) * (T ^ 4)⁻¹) := by
          have : (α + β * Real.exp 11) / T ^ 4 = (α + β * Real.exp 11) * (T ^ 4)⁻¹ := by ring
          rw [this]
          have h5 : 0 ≤ (α + β * Real.exp 11) * (T ^ 4)⁻¹ := by positivity
          calc (α + β * Real.exp 11) * (T ^ 4)⁻¹ = ((α + β * Real.exp 11) * (T ^ 4)⁻¹) * 1 := by ring
            _ ≤ ((α + β * Real.exp 11) * (T ^ 4)⁻¹) * (Real.sqrt 3 * (1 + max v 0) ^ (-(1 / 2) : ℝ)) :=
                mul_le_mul_of_nonneg_left hW h5
            _ = _ := by ring
        have e2 : Cε / T ^ 6 = Cε * (T ^ 6)⁻¹ := by ring
        have hW0 : 0 ≤ (1 + max v 0) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith only [le_max_right v 0]) _
        have hfin : (α + β * Real.exp 11) / T ^ 4 + Cε / T ^ 6 ≤
            ((α + β * Real.exp 11) * Real.sqrt 3 + Cε) * ((T ^ 4)⁻¹ * (1 + max v 0) ^ (-(1 / 2) : ℝ) + (T ^ 6)⁻¹) := by
          have d1 : 0 ≤ (α + β * Real.exp 11) * Real.sqrt 3 * (T ^ 6)⁻¹ := by positivity
          have d2 : 0 ≤ Cε * ((T ^ 4)⁻¹ * (1 + max v 0) ^ (-(1 / 2) : ℝ)) := by positivity
          nlinarith only [e1, e2, d1, d2]
        calc Cx * ((α + β * Real.exp 11) / T ^ 4 + Cε / T ^ 6) ≤
            Cx * (((α + β * Real.exp 11) * Real.sqrt 3 + Cε) * ((T ^ 4)⁻¹ * (1 + max v 0) ^ (-(1 / 2) : ℝ) + (T ^ 6)⁻¹)) :=
              mul_le_mul_of_nonneg_left hfin hCx0
          _ = _ := by ring

/-- `|v|^{3/2} = T⁶ w³ / 2` for `|v| = T⁴ w²/2^{2/3}`. -/
lemma abs_v_rpow {T w v : ℝ} (hT : 0 < T) (hw : 0 < w) (hv : -v = T ^ 4 * w ^ 2 / (2 : ℝ) ^ (2 / 3 : ℝ)) :
    |v| ^ (3 / 2 : ℝ) = T ^ 6 * w ^ 3 / 2 := by
  have hp : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have hv0 : 0 ≤ -v := by rw [hv]; positivity
  rw [← abs_neg, abs_of_nonneg hv0, hv]
  have hu : 0 ≤ T ^ 2 * w := by positivity
  have e1 : T ^ 4 * w ^ 2 = (T ^ 2 * w) ^ 2 := by ring
  rw [e1, Real.div_rpow (by positivity) hp.le]
  have e2 : ((T ^ 2 * w) ^ 2) ^ (3 / 2 : ℝ) = (T ^ 2 * w) ^ 3 := by
    rw [← Real.rpow_natCast (T ^ 2 * w) 2, ← Real.rpow_mul hu, ← Real.rpow_natCast]; norm_num
  have e3 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = 2 := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  rw [e2, e3]; ring

/-- **`hRem`, lobe range** `v ≤ -1`.  Class: proved (real arithmetic).  Decay constant `C_g = 2`. -/
theorem hRem_lobe {CK CR CE c₀ s₁ x₀ : ℝ} (hs₁ : 0 < s₁) (hs₁1 : s₁ ≤ 1) (hx₀ : 0 < x₀) (hCK : 0 ≤ CK)
    (hCR : 0 ≤ CR) (hCE : 0 ≤ CE) (hc₀ : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {c a ψ x v : ℝ} {Rm E : ℂ}, Real.exp 1 ≤ c → x₀ ≤ x →
      v = -(c ^ (2 / 3 : ℝ) * (a + ψ / c)) / 2 ^ (2 / 3 : ℝ) → v ≤ -1 → a + ψ / c ≤ s₁ ^ 2 / 2 →
      (∀ h : ℝ, 0 < h → h ≤ s₁ / 2 → ‖Rm‖ ≤ remLineRHS CK s₁ c (a + ψ / c) h) →
      ‖E‖ ≤ CR / c ^ 2 + CE * Real.exp (-(c * c₀)) →
      Real.sqrt (2 * c / (3 * x)) * (‖Rm‖ + ‖E‖) ≤
        C * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|v| ^ (3 / 2 : ℝ) / 2)) + c ^ (-(3 / 2) : ℝ)) := by
  set α : ℝ := CK * (2 + s₁) * (Real.sqrt (s₁ / 2))⁻¹ * (6 / ((5 / 12 * s₁ ^ 2 * (s₁ / 2)) ^ 3)) with hα
  set β : ℝ := CK * Real.sqrt π * (s₁ / 2)⁻¹ with hβ
  set Cx : ℝ := Real.sqrt (2 / (3 * x₀)) with hCx
  set Cε : ℝ := CR + 2 * CE / c₀ ^ 2 with hCε
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hCx0 : 0 ≤ Cx := Real.sqrt_nonneg _
  have hCε0 : 0 ≤ Cε := by rw [hCε]; positivity
  refine ⟨Cx * (β + α + Cε), by positivity, ?_⟩
  intro c a ψ x v Rm E hc hx hv hv1 hahs hRm hE
  have hc1 : 1 ≤ c := ((Real.add_one_le_exp 1).trans hc).trans' (by norm_num)
  have hc0 : 0 < c := by linarith only [hc1]
  obtain ⟨T, hT1, hcT, h23, hm23, -, h32, hsq, hci⟩ := exists_T hc1
  have hT0 : 0 < T := by linarith only [hT1]
  have hsqx := sqrt_two_c_le hc0 hx₀ hx
  obtain ⟨hp2, hp1⟩ := two_rpow_le
  have hp0 : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) := by linarith only [hp1]
  set ahr : ℝ := a + ψ / c with hahrdef
  have hT4 : 1 ≤ T ^ 4 := one_le_pow₀ hT1
  have h1 : T ^ 4 * ahr = -((2 : ℝ) ^ (2 / 3 : ℝ) * v) := by
    rw [h23] at hv
    rw [hv]; field_simp
  have hahr1 : 1 ≤ T ^ 4 * ahr := by
    rw [h1]; nlinarith only [hp1, hv1, mul_le_mul_of_nonneg_left hv1 hp0.le]
  have hahr0 : 0 < ahr := by
    by_contra hcon; push Not at hcon
    nlinarith only [hcon, hT4, hahr1, mul_le_mul_of_nonneg_left hcon (by positivity : (0 : ℝ) ≤ T ^ 4)]
  set w : ℝ := Real.sqrt ahr with hwdef
  have hw0 : 0 < w := Real.sqrt_pos.mpr hahr0
  have hw2 : w ^ 2 = ahr := Real.sq_sqrt hahr0.le
  have hwT : 1 / T ^ 2 ≤ w := by
    rw [hwdef, Real.le_sqrt' (by positivity)]
    have : (1 / T ^ 2) ^ 2 = 1 / T ^ 4 := by field_simp
    rw [this, div_le_iff₀ (by positivity)]
    linarith only [hahr1]
  have hws : w ≤ s₁ := by
    have : w ^ 2 ≤ s₁ ^ 2 := by nlinarith only [hw2, hahs, sq_nonneg s₁]
    exact (pow_le_pow_iff_left₀ hw0.le hs₁.le two_ne_zero).mp this
  set h : ℝ := min w (s₁ / 2) with hhdef
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT1
  have hh0 : 0 < h := lt_min hw0 (by positivity)
  have hhd : h ≤ s₁ / 2 := min_le_right _ _
  have hhw : h ≤ w := min_le_left _ _
  have hhw2 : w / 2 ≤ h := le_min (by linarith only [hw0]) (by linarith only [hws])
  have hh1 : (s₁ / 2) / T ^ 2 ≤ h := by
    refine le_min ?_ ?_
    · calc (s₁ / 2) / T ^ 2 ≤ 1 / T ^ 2 := div_le_div_of_nonneg_right (by linarith only [hs₁1]) (by positivity)
        _ ≤ w := hwT
    · exact div_le_self (by positivity) hT2
  -- the exponent
  have hv' : -v = T ^ 4 * w ^ 2 / (2 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [hw2]
    have : -v * (2 : ℝ) ^ (2 / 3 : ℝ) = T ^ 4 * ahr := by rw [h1]; ring
    rw [eq_div_iff hp0.ne']; exact this
  have hV := abs_v_rpow hT0 hw0 hv'
  have hY : |v| ^ (3 / 2 : ℝ) / 2 ≤ T ^ 6 * (h * (ahr - h ^ 2 / 3)) := by
    rw [hV]
    have hh2 : h ^ 2 ≤ ahr := by rw [← hw2]; exact pow_le_pow_left₀ hh0.le hhw 2
    have h3 : h * (ahr - h ^ 2 / 3) ≥ w ^ 3 / 3 := by
      have e1 : ahr - h ^ 2 / 3 ≥ 2 / 3 * w ^ 2 := by nlinarith only [hh2, hw2]
      have e2 : h * (ahr - h ^ 2 / 3) ≥ (w / 2) * (2 / 3 * w ^ 2) :=
        mul_le_mul hhw2 e1 (by positivity) hh0.le
      nlinarith only [e2]
    have h6 : 0 ≤ T ^ 6 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left h3 h6, pow_pos hw0 3, pow_pos hT0 6, mul_pos (pow_pos hT0 6) (pow_pos hw0 3)]
  have hR := hRm h hh0 hhd
  rw [hcT] at hR
  have hcore := sqrt_mul_remLineRHS_core hT1 hs₁ hCK hh1 hY
  have hsq6 : Real.sqrt (T ^ 6) = T ^ 3 := by
    rw [show T ^ 6 = (T ^ 3) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hRm' : Real.sqrt c * ‖Rm‖ ≤ α / T ^ 9 + β * Real.exp (-(|v| ^ (3 / 2 : ℝ) / 2)) / T ^ 4 := by
    have h1 : Real.sqrt (T ^ 6) * ‖Rm‖ ≤ Real.sqrt (T ^ 6) * remLineRHS CK s₁ (T ^ 6) ahr h :=
      mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)
    rw [hcT]
    refine h1.trans (hcore.trans ?_)
    have hT14 : α / T ^ 14 ≤ α / T ^ 9 := div_le_div_of_nonneg_left hα0 (by positivity)
      (pow_le_pow_right₀ hT1 (by norm_num))
    have e : β * Real.exp (-(|v| ^ (3 / 2 : ℝ) / 2)) / T ^ 4 =
        CK * Real.sqrt π * (s₁ / 2)⁻¹ * Real.exp (-(|v| ^ (3 / 2 : ℝ) / 2)) / T ^ 4 := by rw [hβ]
    rw [← e]
    linarith only [hT14]
  have hEn : Real.sqrt c * ‖E‖ ≤ Cε / T ^ 9 := by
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
    rw [hsq]
    calc T ^ 3 * ‖E‖ ≤ T ^ 3 * (Cε / T ^ 12) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Cε / T ^ 9 := by field_simp
  rw [hm23, h32]
  have hsum : Real.sqrt c * (‖Rm‖ + ‖E‖) ≤
      β * Real.exp (-(|v| ^ (3 / 2 : ℝ) / 2)) / T ^ 4 + (α + Cε) / T ^ 9 := by
    rw [mul_add, add_div]; linarith only [hRm', hEn]
  have hG0 : 0 ≤ Real.exp (-(|v| ^ (3 / 2 : ℝ) / 2)) := (Real.exp_pos _).le
  calc Real.sqrt (2 * c / (3 * x)) * (‖Rm‖ + ‖E‖) ≤ (Cx * Real.sqrt c) * (‖Rm‖ + ‖E‖) :=
        mul_le_mul_of_nonneg_right hsqx (by positivity)
    _ = Cx * (Real.sqrt c * (‖Rm‖ + ‖E‖)) := by ring
    _ ≤ Cx * (β * Real.exp (-(|v| ^ (3 / 2 : ℝ) / 2)) / T ^ 4 + (α + Cε) / T ^ 9) :=
        mul_le_mul_of_nonneg_left hsum hCx0
    _ ≤ Cx * ((β + α + Cε) * ((T ^ 4)⁻¹ * Real.exp (-(|v| ^ (3 / 2 : ℝ) / 2)) + (T ^ 9)⁻¹)) := by
        refine mul_le_mul_of_nonneg_left ?_ hCx0
        have d1 : 0 ≤ (α + Cε) * ((T ^ 4)⁻¹ * Real.exp (-(|v| ^ (3 / 2 : ℝ) / 2))) := by positivity
        have d2 : 0 ≤ β * (T ^ 9)⁻¹ := by positivity
        have e1 : β * Real.exp (-(|v| ^ (3 / 2 : ℝ) / 2)) / T ^ 4 = β * ((T ^ 4)⁻¹ * Real.exp (-(|v| ^ (3 / 2 : ℝ) / 2))) := by ring
        have e2 : (α + Cε) / T ^ 9 = (α + Cε) * (T ^ 9)⁻¹ := by ring
        nlinarith only [e1, e2, d1, d2]
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.hRem_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hRem_mid

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.hRem_lobe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hRem_lobe

end

end FormalResearch.ModularBootstrap.FiveTerm
