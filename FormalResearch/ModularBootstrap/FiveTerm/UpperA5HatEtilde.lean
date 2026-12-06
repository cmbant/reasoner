module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatCalc
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatDom
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxErr

/-! # A5 step (3.2b): the `E4` remainder `Ẽ` integrates to `O(c^{-4/3} log c)`

Pointwise dominators of the two `E4` clauses for `Ẽ` (`v > -1` and `v <= -1`) by continuous functions of `v` (`etilde_right_pt`, `etilde_left_pt`), and the
integral `|∫_lo^hi pw Ẽ dx| <= K c^{-4/3} log c` by `UpperA5HatDom.dom_integral` (`etilde_integral`).  Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatEtilde

open UpperA5GxCalc UpperA5HatCalc UpperA5HatDom

theorem sqrt_one_add_le {m : ℝ} (hm : 0 ≤ m) : Real.sqrt (1 + m) ≤ 1 + Real.sqrt m := by
  have h1 : 1 + m ≤ (1 + Real.sqrt m) ^ 2 := by
    have := Real.sq_sqrt hm
    nlinarith only [this, Real.sqrt_nonneg m]
  calc Real.sqrt (1 + m) ≤ Real.sqrt ((1 + Real.sqrt m) ^ 2) := Real.sqrt_le_sqrt h1
    _ = 1 + Real.sqrt m := Real.sqrt_sq (by positivity)

theorem etilde_right_pt {v τ L ℓ C b0 β : ℝ} (hC : 0 ≤ C) (_hL : 0 ≤ L) (hℓ : 0 ≤ ℓ) (_hb0 : 0 ≤ b0) (hτ : b0 ≤ β * τ) :
    C * (L ^ 2 * (1 + max v 0) ^ (-(1 / 2) : ℝ) + L ^ 3 +
        L ^ 4 * ℓ * (1 + max v 0) ^ (1 / 2 : ℝ) * Real.exp (-(β * τ * max v 0))) ≤
      C * (L ^ 2 * invSqrtC v + L ^ 3 + L ^ 4 * ℓ * (expC b0 v + sqrtExpC b0 v)) := by
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hm : 0 ≤ max v 0 := le_max_right _ _
  have h1 : (1 + max v 0) ^ (-(1 / 2) : ℝ) ≤ invSqrtC v := by
    rw [Real.rpow_neg (by linarith only [hm]), ← Real.sqrt_eq_rpow]
    unfold invSqrtC
    refine inv_anti₀ (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_right _ _))) (Real.sqrt_le_sqrt ?_)
    rcases le_total v 1 with h | h
    · rw [max_eq_right h]; linarith only [hm]
    · rw [max_eq_left h]; have := le_max_left v 0; linarith only [this]
  have h2 : (1 + max v 0) ^ (1 / 2 : ℝ) * Real.exp (-(β * τ * max v 0)) ≤ expC b0 v + sqrtExpC b0 v := by
    rw [← Real.sqrt_eq_rpow]
    have e1 : Real.exp (-(β * τ * max v 0)) ≤ Real.exp (-(b0 * max v 0)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hτ, hm]
    have e2 : Real.sqrt (1 + max v 0) * Real.exp (-(β * τ * max v 0)) ≤ (1 + Real.sqrt (max v 0)) * Real.exp (-(b0 * max v 0)) :=
      mul_le_mul (sqrt_one_add_le hm) e1 (Real.exp_pos _).le (by positivity)
    refine e2.trans ?_
    unfold expC sqrtExpC
    rcases le_total v 0 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h]; ring_nf; exact le_refl _
  have h3 : L ^ 4 * ℓ * (1 + max v 0) ^ (1 / 2 : ℝ) * Real.exp (-(β * τ * max v 0)) ≤
      L ^ 4 * ℓ * (expC b0 v + sqrtExpC b0 v) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : L ^ 2 * (1 + max v 0) ^ (-(1 / 2) : ℝ) ≤ L ^ 2 * invSqrtC v := mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith only [h3, h4]

theorem etilde_left_pt {v L C c : ℝ} (hC : 0 < C) (_hL : 0 ≤ L) (hv : v ≤ -1) (hc : 1 ≤ c) (hLc : L = c ^ (-(1 / 3) : ℝ)) :
    C * (L ^ 2 * Real.exp (-(|v| ^ (3 / 2 : ℝ) / C)) + c ^ (-(3 / 2) : ℝ)) ≤
      C * (L ^ 2 * lobeC C v + L ^ 4) := by
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have hv1 : 1 ≤ |v| := by rw [abs_of_nonpos (by linarith only [hv])]; linarith only [hv]
  have h1 : |v| ≤ |v| ^ (3 / 2 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hv1 (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    simpa using this
  have h2 : Real.exp (-(|v| ^ (3 / 2 : ℝ) / C)) ≤ lobeC C v := by
    unfold lobeC
    apply Real.exp_le_exp.mpr
    have := div_le_div_of_nonneg_right h1 hC.le
    linarith only [this]
  have h3 : c ^ (-(3 / 2) : ℝ) ≤ L ^ 4 := by
    have hc0 : 0 < c := by linarith only [hc]
    rw [hLc, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
    apply Real.rpow_le_rpow_of_exponent_le hc
    norm_num
  have h4 : L ^ 2 * Real.exp (-(|v| ^ (3 / 2 : ℝ) / C)) ≤ L ^ 2 * lobeC C v := mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith only [h3, h4]

/-- The scalar part of the dominator integral (`L = c^{-1/3}`, `ℓ = log c`, `V' = V_b/k_0`, `b_0 = β t_m L² ℓ`). -/
theorem etilde_arith {L ℓ C V' β tm A0 bb : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (hℓ : 1 ≤ ℓ) (hC : 0 < C) (hV' : 0 ≤ V')
    (hβ : 0 < β) (htm : 0 < tm) (_hA0 : 0 ≤ A0) (hbb1 : 1 ≤ bb) (hA0V : A0 ≤ V' / L ^ 2) (hbbV : bb ≤ V' / L ^ 2) :
    C * (L ^ 2 * C + L ^ 4 * A0) +
      (C * (L ^ 2 * (1 + C) + L ^ 4 * (bb + 1)) +
        C * (L ^ 2 * (2 + 2 * Real.sqrt bb) + L ^ 3 * (bb + 1) +
          L ^ 4 * ℓ * (1 + 1 / (β * tm * (L ^ 2 * ℓ)) + 2 / (β * tm * (L ^ 2 * ℓ) * Real.sqrt (β * tm * (L ^ 2 * ℓ)))))) ≤
      C * (C + V' + (1 + C) + 2 * V' + 2 + 2 * Real.sqrt V' + 2 * V' + 1 + 1 / (β * tm) +
        2 / (β * tm * Real.sqrt (β * tm))) * (L * ℓ) := by
  have hL2 : L ^ 2 ≤ L := by nlinarith only [hL, hL1]
  have hL4 : L ^ 4 ≤ L ^ 2 := by nlinarith only [hL, hL1, hL2]
  have hL3 : L ^ 3 ≤ L := by nlinarith only [hL, hL1, hL2]
  have hLℓ : L ≤ L * ℓ := by nlinarith only [hL, hℓ]
  have hL20 : 0 < L ^ 2 := by positivity
  -- L^4 * V'/L^2 = L^2 V'
  have e1 : L ^ 4 * (V' / L ^ 2) = L ^ 2 * V' := by field_simp
  have e2 : L ^ 3 * (V' / L ^ 2) = L * V' := by field_simp
  have hs : Real.sqrt bb ≤ Real.sqrt V' / L := by
    have h1 := Real.sqrt_le_sqrt hbbV
    rwa [Real.sqrt_div hV', Real.sqrt_sq hL.le] at h1
  have hs' : L ^ 2 * Real.sqrt bb ≤ L * Real.sqrt V' := by
    calc L ^ 2 * Real.sqrt bb ≤ L ^ 2 * (Real.sqrt V' / L) := mul_le_mul_of_nonneg_left hs hL20.le
      _ = L * Real.sqrt V' := by field_simp
  have hsV := Real.sqrt_nonneg V'
  have hbb0 : 0 ≤ bb := by linarith only [hbb1]
  have hA : L ^ 4 * A0 ≤ L * V' := by
    calc L ^ 4 * A0 ≤ L ^ 4 * (V' / L ^ 2) := mul_le_mul_of_nonneg_left hA0V (by positivity)
      _ = L ^ 2 * V' := e1
      _ ≤ L * V' := mul_le_mul_of_nonneg_right hL2 hV'
  have hB : L ^ 4 * (bb + 1) ≤ 2 * (L * V') := by
    have : L ^ 4 * (bb + 1) ≤ L ^ 4 * (2 * bb) := mul_le_mul_of_nonneg_left (by linarith only [hbb1]) (by positivity)
    have h2 : L ^ 4 * bb ≤ L ^ 4 * (V' / L ^ 2) := mul_le_mul_of_nonneg_left hbbV (by positivity)
    rw [e1] at h2
    have h3 : L ^ 2 * V' ≤ L * V' := mul_le_mul_of_nonneg_right hL2 hV'
    nlinarith only [this, h2, h3]
  have hD : L ^ 3 * (bb + 1) ≤ 2 * (L * V') := by
    have : L ^ 3 * (bb + 1) ≤ L ^ 3 * (2 * bb) := mul_le_mul_of_nonneg_left (by linarith only [hbb1]) (by positivity)
    have h2 : L ^ 3 * bb ≤ L ^ 3 * (V' / L ^ 2) := mul_le_mul_of_nonneg_left hbbV (by positivity)
    rw [e2] at h2
    nlinarith only [this, h2]
  -- the ℓ-term
  have hb0 : Real.sqrt (β * tm * (L ^ 2 * ℓ)) = Real.sqrt (β * tm) * (L * Real.sqrt ℓ) := by
    rw [Real.sqrt_mul (show 0 ≤ β * tm by positivity) (L ^ 2 * ℓ), Real.sqrt_mul (show 0 ≤ L ^ 2 by positivity) ℓ,
      Real.sqrt_sq hL.le]
  have hsℓ : 1 ≤ Real.sqrt ℓ := Real.one_le_sqrt.mpr hℓ
  have hbt : 0 < β * tm := by positivity
  have hsb : 0 < Real.sqrt (β * tm) := Real.sqrt_pos.mpr hbt
  have hT1 : L ^ 4 * ℓ * (1 / (β * tm * (L ^ 2 * ℓ))) = L ^ 2 / (β * tm) := by field_simp
  have hT2 : L ^ 4 * ℓ * (2 / (β * tm * (L ^ 2 * ℓ) * Real.sqrt (β * tm * (L ^ 2 * ℓ)))) =
      2 * L / (β * tm * Real.sqrt (β * tm) * Real.sqrt ℓ) := by
    rw [hb0]; field_simp
  have hT1' : L ^ 2 / (β * tm) ≤ (1 / (β * tm)) * (L * ℓ) := by
    rw [show L ^ 2 / (β * tm) = (1 / (β * tm)) * L ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hL2, hLℓ]) (by positivity)
  have hT2' : 2 * L / (β * tm * Real.sqrt (β * tm) * Real.sqrt ℓ) ≤ (2 / (β * tm * Real.sqrt (β * tm))) * (L * ℓ) := by
    rw [show 2 * L / (β * tm * Real.sqrt (β * tm) * Real.sqrt ℓ) = (2 / (β * tm * Real.sqrt (β * tm))) * (L / Real.sqrt ℓ) by
      field_simp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by linarith only [hsℓ])]
    nlinarith only [hLℓ, hsℓ, hL]
  have hT0 : L ^ 4 * ℓ ≤ L * ℓ := by nlinarith only [hL4, hL2, hℓ, hL]
  have hexp : L ^ 4 * ℓ * (1 + 1 / (β * tm * (L ^ 2 * ℓ)) + 2 / (β * tm * (L ^ 2 * ℓ) * Real.sqrt (β * tm * (L ^ 2 * ℓ)))) ≤
      (1 + 1 / (β * tm) + 2 / (β * tm * Real.sqrt (β * tm))) * (L * ℓ) := by
    have : L ^ 4 * ℓ * (1 + 1 / (β * tm * (L ^ 2 * ℓ)) + 2 / (β * tm * (L ^ 2 * ℓ) * Real.sqrt (β * tm * (L ^ 2 * ℓ)))) =
        L ^ 4 * ℓ + L ^ 4 * ℓ * (1 / (β * tm * (L ^ 2 * ℓ))) +
          L ^ 4 * ℓ * (2 / (β * tm * (L ^ 2 * ℓ) * Real.sqrt (β * tm * (L ^ 2 * ℓ)))) := by ring
    rw [this, hT1, hT2]
    nlinarith only [hT0, hT1', hT2']
  have hLC : L ^ 2 * C ≤ L * C := by nlinarith only [hL2, hC]
  -- assemble
  have hA1 : L ^ 2 * (1 + C) ≤ L * (1 + C) := mul_le_mul_of_nonneg_right hL2 (by positivity)
  have hA2 : L ^ 2 * (2 + 2 * Real.sqrt bb) ≤ L * 2 + 2 * (L * Real.sqrt V') := by
    nlinarith only [hL2, hs']
  have hCℓ : 0 ≤ C := hC.le
  have hsum : (L ^ 2 * C + L ^ 4 * A0) + ((L ^ 2 * (1 + C) + L ^ 4 * (bb + 1)) +
      (L ^ 2 * (2 + 2 * Real.sqrt bb) + L ^ 3 * (bb + 1) +
        L ^ 4 * ℓ * (1 + 1 / (β * tm * (L ^ 2 * ℓ)) + 2 / (β * tm * (L ^ 2 * ℓ) * Real.sqrt (β * tm * (L ^ 2 * ℓ)))))) ≤
      (C + V' + (1 + C) + 2 * V' + 2 + 2 * Real.sqrt V' + 2 * V' + 1 + 1 / (β * tm) +
        2 / (β * tm * Real.sqrt (β * tm))) * (L * ℓ) := by
    have hq : 0 ≤ C + V' + (1 + C) + 2 * V' + 2 + 2 * Real.sqrt V' + 2 * V' + 1 + 1 / (β * tm) +
        2 / (β * tm * Real.sqrt (β * tm)) := by positivity
    have hL0 : 0 ≤ L := hL.le
    nlinarith only [hLC, hA, hA1, hB, hA2, hD, hexp, hLℓ, hL0, hV', hsV, hC, hbb1, hℓ,
      mul_nonneg hL0 hV', mul_nonneg hL0 hsV, mul_le_mul_of_nonneg_left hLℓ hV', mul_le_mul_of_nonneg_left hLℓ hsV,
      mul_le_mul_of_nonneg_left hLℓ hC.le, mul_le_mul_of_nonneg_right hLℓ hq]
  calc _ = C * ((L ^ 2 * C + L ^ 4 * A0) + ((L ^ 2 * (1 + C) + L ^ 4 * (bb + 1)) +
      (L ^ 2 * (2 + 2 * Real.sqrt bb) + L ^ 3 * (bb + 1) +
        L ^ 4 * ℓ * (1 + 1 / (β * tm * (L ^ 2 * ℓ)) + 2 / (β * tm * (L ^ 2 * ℓ) * Real.sqrt (β * tm * (L ^ 2 * ℓ))))))) := by
        ring_nf
    _ ≤ C * ((C + V' + (1 + C) + 2 * V' + 2 + 2 * Real.sqrt V' + 2 * V' + 1 + 1 / (β * tm) +
        2 / (β * tm * Real.sqrt (β * tm))) * (L * ℓ)) := mul_le_mul_of_nonneg_left hsum hC.le
    _ = _ := by ring

/-- Right dominator `B_m`. -/
noncomputable def Bm (C L ℓ b0 w : ℝ) : ℝ :=
  (C * L ^ 2) * invSqrtC w + C * L ^ 3 + (C * L ^ 4 * ℓ) * expC b0 w + (C * L ^ 4 * ℓ) * sqrtExpC b0 w

/-- Lobe dominator `B_1`. -/
noncomputable def Bl (C L w : ℝ) : ℝ := (C * L ^ 2) * lobeC C w + C * L ^ 4

theorem Bm_nonneg {C L ℓ b0 : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hℓ : 0 ≤ ℓ) (w : ℝ) : 0 ≤ Bm C L ℓ b0 w := by
  unfold Bm
  have := invSqrtC_nonneg w
  have := expC_nonneg b0 w
  have := sqrtExpC_nonneg b0 w
  positivity

theorem Bl_nonneg {C L : ℝ} (hC : 0 ≤ C) (_hL : 0 ≤ L) (w : ℝ) : 0 ≤ Bl C L w := by
  unfold Bl
  have := lobeC_nonneg C w
  positivity

theorem Bm_continuous (C L ℓ b0 : ℝ) : Continuous (Bm C L ℓ b0) := by
  unfold Bm
  have := invSqrtC_continuous
  have := expC_continuous b0
  have := sqrtExpC_continuous b0
  fun_prop

theorem Bl_continuous (C L : ℝ) : Continuous (Bl C L) := by
  unfold Bl
  have := lobeC_continuous C
  fun_prop

theorem int_Bm {C L ℓ b0 q : ℝ} (hC : 0 ≤ C) (_hL : 0 ≤ L) (hℓ : 0 ≤ ℓ) (hb0 : 0 < b0) (hq : 1 ≤ q) :
    ∫ w in (-1)..q, Bm C L ℓ b0 w ≤
      C * (L ^ 2 * (2 + 2 * Real.sqrt q) + L ^ 3 * (q + 1) + L ^ 4 * ℓ * (1 + 1 / b0 + 2 / (b0 * Real.sqrt b0))) := by
  have h1 := invSqrtC_continuous
  have h2 := expC_continuous b0
  have h3 := sqrtExpC_continuous b0
  have e : ∫ w in (-1)..q, Bm C L ℓ b0 w = (C * L ^ 2) * (∫ w in (-1)..q, invSqrtC w) + C * L ^ 3 * (q + 1) +
      (C * L ^ 4 * ℓ) * (∫ w in (-1)..q, expC b0 w) + (C * L ^ 4 * ℓ) * (∫ w in (-1)..q, sqrtExpC b0 w) := by
    unfold Bm
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    · simp only [smul_eq_mul]; ring
    all_goals first
      | exact (by fun_prop : Continuous fun _ : ℝ => C * L ^ 3).intervalIntegrable _ _
      | exact (h1.const_mul _).intervalIntegrable _ _
      | exact (h2.const_mul _).intervalIntegrable _ _
      | exact (h3.const_mul _).intervalIntegrable _ _
      | exact ((h1.const_mul _).add (by fun_prop : Continuous fun _ : ℝ => C * L ^ 3)).intervalIntegrable _ _
      | exact (((h1.const_mul _).add (by fun_prop : Continuous fun _ : ℝ => C * L ^ 3)).add (h2.const_mul _)).intervalIntegrable _ _
  rw [e]
  have i1 := int_invSqrtC_neg1 hq
  have i2 := int_expC_neg1 hb0 (by linarith only [hq])
  have i3 := int_sqrtExpC_neg1 hb0 (by linarith only [hq])
  have c1 : 0 ≤ C * L ^ 2 := by positivity
  have c2 : 0 ≤ C * L ^ 4 * ℓ := by positivity
  calc _ ≤ (C * L ^ 2) * (2 + 2 * Real.sqrt q) + C * L ^ 3 * (q + 1) + (C * L ^ 4 * ℓ) * (1 + 1 / b0) +
        (C * L ^ 4 * ℓ) * (2 / (b0 * Real.sqrt b0)) := by
        gcongr
    _ = _ := by ring

theorem int_Bl_left {C L a : ℝ} (hC : 0 < C) (ha : a ≤ -1) :
    ∫ w in a..(-1), Bl C L w ≤ C * (L ^ 2 * C + L ^ 4 * (-1 - a)) := by
  have h1 := lobeC_continuous C
  have e : ∫ w in a..(-1), Bl C L w = (C * L ^ 2) * (∫ w in a..(-1), lobeC C w) + C * L ^ 4 * (-1 - a) := by
    unfold Bl
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    · simp only [smul_eq_mul]; ring
    · exact (h1.const_mul _).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun _ : ℝ => C * L ^ 4).intervalIntegrable _ _
  rw [e]
  have i1 := int_lobe_left hC ha
  have c1 : 0 ≤ C * L ^ 2 := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left i1 c1]

theorem int_Bl_right {C L q : ℝ} (hC : 0 < C) (hq : 0 ≤ q) :
    ∫ w in (-1)..q, Bl C L w ≤ C * (L ^ 2 * (1 + C) + L ^ 4 * (q + 1)) := by
  have h1 := lobeC_continuous C
  have e : ∫ w in (-1)..q, Bl C L w = (C * L ^ 2) * (∫ w in (-1)..q, lobeC C w) + C * L ^ 4 * (q + 1) := by
    unfold Bl
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    · simp only [smul_eq_mul]; ring
    · exact (h1.const_mul _).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun _ : ℝ => C * L ^ 4).intervalIntegrable _ _
  rw [e]
  have i1 := int_lobe_right hC hq
  have c1 : 0 ≤ C * L ^ 2 := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left i1 c1]

open UpperDesign OuterStrip in
/-- **The `E4` remainder integrates to `O(c^{-4/3} log c)`** for any chart function `σ : ℝ → ℝ`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem etilde_integral_gen (σ : ℝ → ℝ) {c lo hi : ℝ} (hc : 3 ≤ c) (hlh : lo ≤ hi)
    (pw Et τ : ℝ → ℝ) {C Apw tm Vb : ℝ} (hC : 0 < C) (hApw : 0 ≤ Apw) (htm : 0 < tm) (hVb : 0 ≤ Vb)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt σ (deriv σ x) x)
    (hσm : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv σ x)
    (hσc : ContinuousOn (deriv σ) (Icc lo hi))
    (hva : kappaComb * σ lo ≤ -1) (hvaV : -(Vb / lam c) ≤ kappaComb * σ lo)
    (hvb : 1 ≤ kappaComb * σ hi) (hvbV : kappaComb * σ hi ≤ Vb / lam c)
    (hpw : ∀ x ∈ Icc lo hi, |pw x| ≤ Apw * c ^ (-(1 / 3) : ℝ))
    (hτ : ∀ x ∈ Icc lo hi, tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) ≤ τ x)
    (hE1 : ∀ x ∈ Icc lo hi, -1 < kappaComb * σ x →
      |Et x| ≤ C * (c ^ (-(2 / 3) : ℝ) * (1 + max (kappaComb * σ x) 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
        c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max (kappaComb * σ x) 0) ^ (1 / 2 : ℝ) *
          Real.exp (-(2 ^ (2 / 3 : ℝ) * τ x * max (kappaComb * σ x) 0))))
    (hE2 : ∀ x ∈ Icc lo hi, kappaComb * σ x ≤ -1 →
      |Et x| ≤ C * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|kappaComb * σ x| ^ (3 / 2 : ℝ) / C)) +
        c ^ (-(3 / 2) : ℝ))) :
    |∫ x in lo..hi, pw x * Et x| ≤
      (4 * Apw * kTip ^ (-(2 / 3) : ℝ) / kappaComb) * C *
        (C + Vb / kTip ^ (-(2 / 3) : ℝ) + (1 + C) + 2 * (Vb / kTip ^ (-(2 / 3) : ℝ)) + 2 +
          2 * Real.sqrt (Vb / kTip ^ (-(2 / 3) : ℝ)) + 2 * (Vb / kTip ^ (-(2 / 3) : ℝ)) + 1 +
          1 / (2 ^ (2 / 3 : ℝ) * tm) + 2 / (2 ^ (2 / 3 : ℝ) * tm * Real.sqrt (2 ^ (2 / 3 : ℝ) * tm))) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  have hc0 : 0 < c := by linarith only [hc]
  have hc1 : 1 ≤ c := by linarith only [hc]
  have hℓ := UpperA5GxErr.log_ge_one hc
  have hκ := kappaComb_pos
  have hla := UpperE7.lam_pos' hc0
  have hk := kTip_pos
  set β : ℝ := 2 ^ (2 / 3 : ℝ) with hβdef
  have hβ : 0 < β := by positivity
  set L : ℝ := c ^ (-(1 / 3) : ℝ) with hLdef
  have hL : 0 < L := Real.rpow_pos_of_pos hc0 _
  have hL1 : L ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hL3 : c⁻¹ = L ^ 3 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]; norm_num
  have hL2 : c ^ (-(2 / 3) : ℝ) = L ^ 2 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hL4 : c ^ (-(4 / 3) : ℝ) = L ^ 4 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  set ℓ : ℝ := Real.log c with hℓdef
  set k0 : ℝ := kTip ^ (-(2 / 3) : ℝ) with hk0def
  have hk0 : 0 < k0 := Real.rpow_pos_of_pos hk _
  have hlam : lam c = k0 * L ^ 2 := by rw [UpperE1.lam_eq hc0, hL2]
  set m : ℝ := kappaComb / (4 * lam c) with hmdef
  have hm : 0 < m := by positivity
  set b0 : ℝ := β * tm * (L ^ 2 * ℓ) with hb0def
  have hb0 : 0 < b0 := by positivity
  set Ab : ℝ := Apw * L / m with hAbdef
  have hAb : 0 ≤ Ab := by positivity
  set v : ℝ → ℝ := fun x => kappaComb * σ x with hvdef
  set v' : ℝ → ℝ := fun x => kappaComb * deriv σ x with hv'def
  have hvd : ∀ x ∈ Icc lo hi, HasDerivAt v (v' x) x := fun x hx => (hσ x hx).const_mul kappaComb
  have hv'c : ContinuousOn v' (Icc lo hi) := continuousOn_const.mul hσc
  have hvm : ∀ x ∈ Icc lo hi, m ≤ v' x := by
    intro x hx
    have e : m = kappaComb * (1 / (4 * lam c)) := by rw [hmdef]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (hσm x hx) hκ.le
  have hvcont : ContinuousOn v (Icc lo hi) := fun x hx => (hvd x hx).continuousAt.continuousWithinAt
  have hsm := chart_mono (lo := lo) (hi := hi) hm hvd hvm
  have hlo_mem : lo ∈ Icc lo hi := ⟨le_rfl, hlh⟩
  have hhi_mem : hi ∈ Icc lo hi := ⟨hlh, le_rfl⟩
  obtain ⟨x0, hx0, hvx0⟩ := intermediate_value_Icc hlh hvcont (show (-1 : ℝ) ∈ Icc (v lo) (v hi) from
    ⟨hva, by linarith only [hvb]⟩)
  have hKnn : 0 ≤ (4 * Apw * k0 / kappaComb) * C *
      (C + Vb / k0 + (1 + C) + 2 * (Vb / k0) + 2 + 2 * Real.sqrt (Vb / k0) + 2 * (Vb / k0) + 1 + 1 / (β * tm) +
        2 / (β * tm * Real.sqrt (β * tm))) * (L ^ 4 * ℓ) := by
    have : 0 ≤ ℓ := by linarith only [hℓ]
    positivity
  rw [hL4, ← Real.norm_eq_abs]
  by_cases hint : IntervalIntegrable (fun x => pw x * Et x) volume lo hi
  swap
  · rw [intervalIntegral.integral_undef hint, norm_zero]
    exact hKnn
  have hint1 := hint.mono_set (by rw [uIcc_of_le hx0.1, uIcc_of_le hlh]; exact Icc_subset_Icc le_rfl hx0.2)
  have hint2 := hint.mono_set (by rw [uIcc_of_le hx0.2, uIcc_of_le hlh]; exact Icc_subset_Icc hx0.1 le_rfl)
  rw [← integral_add_adjacent_intervals hint1 hint2]
  have hmono1 : ∀ x ∈ Icc lo x0, v x ≤ -1 := fun x hx => by
    have := hsm.monotoneOn ⟨hx.1, hx.2.trans hx0.2⟩ hx0 hx.2
    rwa [hvx0] at this
  have hmono2 : ∀ x ∈ Icc x0 hi, -1 ≤ v x := fun x hx => by
    have := hsm.monotoneOn hx0 ⟨hx0.1.trans hx.1, hx.2⟩ hx.1
    rwa [hvx0] at this
  have hpt : ∀ x ∈ Icc lo hi, ∀ Bv : ℝ, 0 ≤ Bv → |Et x| ≤ Bv → ‖pw x * Et x‖ ≤ Ab * Bv * v' x := by
    intro x hx Bv hB hEB
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |pw x| * |Et x| ≤ (Apw * L) * Bv := mul_le_mul (hpw x hx) hEB (abs_nonneg _) (by positivity)
    have h2 : Ab * m = Apw * L := by rw [hAbdef]; field_simp
    have h3 : Ab * Bv * m ≤ Ab * Bv * v' x := mul_le_mul_of_nonneg_left (hvm x hx) (by positivity)
    have h4 : Ab * Bv * m = (Apw * L) * Bv := by rw [← h2]; ring
    linarith only [h1, h3, h4]
  have hτb : ∀ x ∈ Icc lo hi, b0 ≤ β * τ x := by
    intro x hx
    have := hτ x hx
    rw [hL2] at this
    rw [hb0def]
    calc β * tm * (L ^ 2 * ℓ) = β * (tm * (L ^ 2 * ℓ)) := by ring
      _ ≤ β * τ x := mul_le_mul_of_nonneg_left this hβ.le
  have hpm : ∀ x ∈ Icc lo hi, -1 < v x → |Et x| ≤ Bm C L ℓ b0 (v x) := by
    intro x hx hv
    have h := hE1 x hx hv
    rw [hL2, hL3, hL4] at h
    refine h.trans ?_
    have := etilde_right_pt (v := v x) (τ := τ x) (L := L) (ℓ := ℓ) (C := C) (b0 := b0) (β := β) hC.le hL.le
      (by linarith only [hℓ]) hb0.le (hτb x hx)
    refine this.trans (le_of_eq ?_)
    unfold Bm; ring
  have hpl : ∀ x ∈ Icc lo hi, v x ≤ -1 → |Et x| ≤ Bl C L (v x) := by
    intro x hx hv
    have h := hE2 x hx hv
    rw [hL2] at h
    refine h.trans ?_
    have := etilde_left_pt (v := v x) (L := L) (C := C) (c := c) hC hL.le hv hc1 hLdef
    refine this.trans (le_of_eq ?_)
    unfold Bl; ring
  have hBm0 := Bm_nonneg (C := C) (L := L) (ℓ := ℓ) (b0 := b0) hC.le hL.le (by linarith only [hℓ])
  have hBl0 := Bl_nonneg (C := C) (L := L) hC.le hL.le
  have hs1 := dom_integral (lo := lo) (hi := x0) hx0.1 (v := v) (v' := v')
    (fun x hx => hvd x ⟨hx.1, hx.2.trans hx0.2⟩) (hv'c.mono (Icc_subset_Icc le_rfl hx0.2))
    (G := fun w => Ab * Bl C L w) (continuous_const.mul (Bl_continuous C L)) (fun x => pw x * Et x)
    (fun x hx => by
      have hxm : x ∈ Icc lo hi := ⟨hx.1, hx.2.trans hx0.2⟩
      exact hpt x hxm (Bl C L (v x)) (hBl0 _) (hpl x hxm (hmono1 x hx)))
  have hs2 := dom_integral (lo := x0) (hi := hi) hx0.2 (v := v) (v' := v')
    (fun x hx => hvd x ⟨hx0.1.trans hx.1, hx.2⟩) (hv'c.mono (Icc_subset_Icc hx0.1 le_rfl))
    (G := fun w => Ab * (Bl C L w + Bm C L ℓ b0 w)) (continuous_const.mul ((Bl_continuous C L).add (Bm_continuous C L ℓ b0)))
    (fun x => pw x * Et x)
    (fun x hx => by
      have hxm : x ∈ Icc lo hi := ⟨hx0.1.trans hx.1, hx.2⟩
      rcases lt_or_ge (-1 : ℝ) (v x) with h | h
      · exact hpt x hxm _ (add_nonneg (hBl0 _) (hBm0 _)) ((hpm x hxm h).trans (le_add_of_nonneg_left (hBl0 _)))
      · exact hpt x hxm _ (add_nonneg (hBl0 _) (hBm0 _)) ((hpl x hxm h).trans (le_add_of_nonneg_right (hBm0 _))))
  rw [hvx0] at hs1 hs2
  have hI1 : ∫ w in (v lo)..(-1), Ab * Bl C L w = Ab * ∫ w in (v lo)..(-1), Bl C L w :=
    intervalIntegral.integral_const_mul _ _
  have hI2 : ∫ w in (-1)..(v hi), Ab * (Bl C L w + Bm C L ℓ b0 w) =
      Ab * ((∫ w in (-1)..(v hi), Bl C L w) + ∫ w in (-1)..(v hi), Bm C L ℓ b0 w) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((Bl_continuous C L).intervalIntegrable _ _) ((Bm_continuous C L ℓ b0).intervalIntegrable _ _)]
  rw [hI1] at hs1
  rw [hI2] at hs2
  have j1 := int_Bl_left (C := C) (L := L) hC hva
  have j2 := int_Bl_right (C := C) (L := L) (q := v hi) hC (by linarith only [hvb])
  have j3 := int_Bm (C := C) (L := L) (ℓ := ℓ) (b0 := b0) hC.le hL.le (by linarith only [hℓ]) hb0 hvb
  have hV' : Vb / lam c = (Vb / k0) / L ^ 2 := by rw [hlam]; field_simp
  have harith := etilde_arith (L := L) (ℓ := ℓ) (C := C) (V' := Vb / k0) (β := β) (tm := tm) (A0 := -1 - v lo) (bb := v hi)
    hL hL1 hℓ hC (by positivity) hβ htm (by linarith only [hva])
    hvb (by rw [← hV']; linarith only [hvaV]) (by rw [← hV']; exact hvbV)
  have hsum : ‖∫ x in lo..x0, pw x * Et x‖ + ‖∫ x in x0..hi, pw x * Et x‖ ≤
      Ab * (C * (C + Vb / k0 + (1 + C) + 2 * (Vb / k0) + 2 + 2 * Real.sqrt (Vb / k0) + 2 * (Vb / k0) + 1 +
        1 / (β * tm) + 2 / (β * tm * Real.sqrt (β * tm))) * (L * ℓ)) := by
    have := mul_le_mul_of_nonneg_left (add_le_add j1 (add_le_add j2 j3)) hAb
    have e : Ab * (C * (L ^ 2 * C + L ^ 4 * (-1 - v lo)) + (C * (L ^ 2 * (1 + C) + L ^ 4 * (v hi + 1)) +
        C * (L ^ 2 * (2 + 2 * Real.sqrt (v hi)) + L ^ 3 * (v hi + 1) +
          L ^ 4 * ℓ * (1 + 1 / b0 + 2 / (b0 * Real.sqrt b0))))) ≤ _ :=
      mul_le_mul_of_nonneg_left harith hAb
    linarith only [hs1, hs2, this, e]
  refine (norm_add_le _ _).trans (hsum.trans (le_of_eq ?_))
  rw [hAbdef, hmdef, hlam]
  field_simp

open UpperDesign OuterStrip in
/-- **General-weight `E4Of` remainder integrates to `O(c^{-4/3} log c)`** over `D : OuterTipDatum`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem etilde_integralOf (D : OuterTipDatum) (P : CutoffParams) {c lo hi : ℝ} (hc : 3 ≤ c) (hlh : lo ≤ hi)
    (pw Et τ : ℝ → ℝ) {C Apw tm Vb : ℝ} (hC : 0 < C) (hApw : 0 ≤ Apw) (htm : 0 < tm) (hVb : 0 ≤ Vb)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (UpperE1.sigmaHatOf D P c) (deriv (UpperE1.sigmaHatOf D P c) x) x)
    (hσm : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv (UpperE1.sigmaHatOf D P c) x)
    (hσc : ContinuousOn (deriv (UpperE1.sigmaHatOf D P c)) (Icc lo hi))
    (hva : kappaComb * UpperE1.sigmaHatOf D P c lo ≤ -1) (hvaV : -(Vb / lam c) ≤ kappaComb * UpperE1.sigmaHatOf D P c lo)
    (hvb : 1 ≤ kappaComb * UpperE1.sigmaHatOf D P c hi) (hvbV : kappaComb * UpperE1.sigmaHatOf D P c hi ≤ Vb / lam c)
    (hpw : ∀ x ∈ Icc lo hi, |pw x| ≤ Apw * c ^ (-(1 / 3) : ℝ))
    (hτ : ∀ x ∈ Icc lo hi, tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) ≤ τ x)
    (hE1 : ∀ x ∈ Icc lo hi, -1 < kappaComb * UpperE1.sigmaHatOf D P c x →
      |Et x| ≤ C * (c ^ (-(2 / 3) : ℝ) * (1 + max (kappaComb * UpperE1.sigmaHatOf D P c x) 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
        c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max (kappaComb * UpperE1.sigmaHatOf D P c x) 0) ^ (1 / 2 : ℝ) *
          Real.exp (-(2 ^ (2 / 3 : ℝ) * τ x * max (kappaComb * UpperE1.sigmaHatOf D P c x) 0))))
    (hE2 : ∀ x ∈ Icc lo hi, kappaComb * UpperE1.sigmaHatOf D P c x ≤ -1 →
      |Et x| ≤ C * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|kappaComb * UpperE1.sigmaHatOf D P c x| ^ (3 / 2 : ℝ) / C)) +
        c ^ (-(3 / 2) : ℝ))) :
    |∫ x in lo..hi, pw x * Et x| ≤
      (4 * Apw * kTip ^ (-(2 / 3) : ℝ) / kappaComb) * C *
        (C + Vb / kTip ^ (-(2 / 3) : ℝ) + (1 + C) + 2 * (Vb / kTip ^ (-(2 / 3) : ℝ)) + 2 +
          2 * Real.sqrt (Vb / kTip ^ (-(2 / 3) : ℝ)) + 2 * (Vb / kTip ^ (-(2 / 3) : ℝ)) + 1 +
          1 / (2 ^ (2 / 3 : ℝ) * tm) + 2 / (2 ^ (2 / 3 : ℝ) * tm * Real.sqrt (2 ^ (2 / 3 : ℝ) * tm))) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) :=
  etilde_integral_gen (UpperE1.sigmaHatOf D P c) hc hlh pw Et τ hC hApw htm hVb hσ hσm hσc hva hvaV hvb hvbV hpw hτ hE1 hE2

open UpperDesign in
/-- **The `E4` remainder integrates to `O(c^{-4/3} log c)`** (pointwise clauses of `E4` for `Ẽ` on both sides of `v = -1`, the Cardy size `|pw| <= A_pw c^{-1/3}`,
the lower damping bound, and the chart `v = κ σ̂` with `v' >= κ/(4λ)`; `v(hi) <= V_b/λ` and `v(lo) >= -V_b/λ`). -/
theorem etilde_integral (P : CutoffParams) {c lo hi : ℝ} (hc : 3 ≤ c) (hlh : lo ≤ hi)
    (pw Et τ : ℝ → ℝ) {C Apw tm Vb : ℝ} (hC : 0 < C) (hApw : 0 ≤ Apw) (htm : 0 < tm) (hVb : 0 ≤ Vb)
    (hσ : ∀ x ∈ Icc lo hi, HasDerivAt (sigmaHat P c) (deriv (sigmaHat P c) x) x)
    (hσm : ∀ x ∈ Icc lo hi, 1 / (4 * lam c) ≤ deriv (sigmaHat P c) x)
    (hσc : ContinuousOn (deriv (sigmaHat P c)) (Icc lo hi))
    (hva : kappaComb * sigmaHat P c lo ≤ -1) (hvaV : -(Vb / lam c) ≤ kappaComb * sigmaHat P c lo)
    (hvb : 1 ≤ kappaComb * sigmaHat P c hi) (hvbV : kappaComb * sigmaHat P c hi ≤ Vb / lam c)
    (hpw : ∀ x ∈ Icc lo hi, |pw x| ≤ Apw * c ^ (-(1 / 3) : ℝ))
    (hτ : ∀ x ∈ Icc lo hi, tm * (c ^ (-(2 / 3) : ℝ) * Real.log c) ≤ τ x)
    (hE1 : ∀ x ∈ Icc lo hi, -1 < kappaComb * sigmaHat P c x →
      |Et x| ≤ C * (c ^ (-(2 / 3) : ℝ) * (1 + max (kappaComb * sigmaHat P c x) 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
        c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max (kappaComb * sigmaHat P c x) 0) ^ (1 / 2 : ℝ) *
          Real.exp (-(2 ^ (2 / 3 : ℝ) * τ x * max (kappaComb * sigmaHat P c x) 0))))
    (hE2 : ∀ x ∈ Icc lo hi, kappaComb * sigmaHat P c x ≤ -1 →
      |Et x| ≤ C * (c ^ (-(2 / 3) : ℝ) * Real.exp (-(|kappaComb * sigmaHat P c x| ^ (3 / 2 : ℝ) / C)) +
        c ^ (-(3 / 2) : ℝ))) :
    |∫ x in lo..hi, pw x * Et x| ≤
      (4 * Apw * kTip ^ (-(2 / 3) : ℝ) / kappaComb) * C *
        (C + Vb / kTip ^ (-(2 / 3) : ℝ) + (1 + C) + 2 * (Vb / kTip ^ (-(2 / 3) : ℝ)) + 2 +
          2 * Real.sqrt (Vb / kTip ^ (-(2 / 3) : ℝ)) + 2 * (Vb / kTip ^ (-(2 / 3) : ℝ)) + 1 +
          1 / (2 ^ (2 / 3 : ℝ) * tm) + 2 / (2 ^ (2 / 3 : ℝ) * tm * Real.sqrt (2 ^ (2 / 3 : ℝ) * tm))) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) :=
  etilde_integral_gen (sigmaHat P c) hc hlh pw Et τ hC hApw htm hVb hσ hσm hσc hva hvaV hvb hvbV hpw hτ hE1 hE2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatEtilde.etilde_integralOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etilde_integralOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatEtilde.etilde_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etilde_integral

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatEtilde
