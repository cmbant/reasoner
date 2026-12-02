/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarPhase
public import FormalResearch.SignUncertainty.FctMInvSymbol

/-!
# Macroscopic band `fct:warp-asymp` (3): relative symbol bounds of the phase derivative `R`

`R = farR = m + c⁻¹ θ_ε' - c⁻¹ ϑ_D'` (so `Φ' = L - R`), `m = uctM`, `τ₁ = c^{-1/4}`.  For every `t > 0`:

* `uctM_rel_symbol`: `|m^{(i)}(t)| ≤ K_i m(t) edgeW(t)^{-i}`;
* `farR_rel_bounds`: `|R(t) - m(t)| ≤ D τ₁³` and `|R^{(i)}(t)| ≤ K^R_i (m(t) + τ₁³) edgeW(t)^{-i}`.

With `m ≲ u` and `τ₁³ ≲ u` on the cut region this is the `|R^{(i)}| ≲ Lm edgeW^{-i}` hypothesis of
`farP_surgery`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- `m = t² mQ ∈ SymW (0, 1/8] (t²)`. -/
lemma uctM_symW_small : ∃ K : ℕ → ℝ, SymW (Ioc (0 : ℝ) (1 / 8)) (fun t => t ^ 2) K uctM := by
  obtain ⟨K, hK⟩ := mQ_symW
  have hrp := SymW.rpow_gen (S := Ioc (0 : ℝ)  (1 / 8)) (fun x hx => hx.1) 1 (2 : ℝ)
  have hmul := hrp.mul hK
  refine ⟨_, (hmul.congr (U := Ioo 0 (1 / 4)) isOpen_Ioo
    (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) (g := uctM) (fun x hx => ?_)).of_le (fun x hx => ?_) (fun _ => le_rfl)⟩
  · have hx0 : 0 < x := hx.1
    simp only [uctM_eq_sq_mul_mQ hx0, one_mul, Real.rpow_two]
  · have hx0 : 0 < x := hx.1
    simp only [abs_one, one_mul, mul_one, Real.rpow_two]
    exact le_rfl

/-- **Relative symbol bounds of `m`:** `|m^{(i)}(t)| ≤ K_i m(t) edgeW(t)^{-i}` on `(0, ∞)`. -/
theorem uctM_rel_symbol : ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧ ∀ i : ℕ, ∀ t : ℝ, 0 < t →
    |iteratedDeriv i uctM t| ≤ K i * uctM t * edgeW t ^ (-(i : ℤ)) := by
  obtain ⟨Km, hKm⟩ := uctM_symW_small
  obtain ⟨m₀, hm₀, hge⟩ := mQ_ge
  obtain ⟨A, hA0, hA⟩ := uctM_deriv_edgeW_large
  -- `m ≥ m₁` for `t ≥ 1/8`
  have h18 : (0 : ℝ) < 1 / 8 := by norm_num
  set m₁ : ℝ := uctM (1 / 8) with hm₁
  have hm₁0 : 0 < m₁ := uctM_pos h18
  refine ⟨fun i => max (Km i / m₀) (A i / m₁) + (if i = 0 then 1 else 0), fun i => by
    have := hKm.K_nonneg i
    have h2 := hA0 i
    positivity, ?_⟩
  intro i t ht
  have hw0 : 0 ≤ edgeW t ^ (-(i : ℤ)) := zpow_nonneg (edgeW_pos ht.ne').le _
  have hmt : 0 < uctM t := uctM_pos ht
  rcases le_or_gt t (1 / 8) with h | h
  · have ht1 : t ≤ 1 := by linarith only [h]
    have hew : edgeW t ^ (-(i : ℤ)) = (t ^ i)⁻¹ := by
      have : edgeW t = t := by
        refine le_antisymm ?_ (edgeW_ge_r ht1 (by rw [abs_of_pos ht]))
        have := edgeW_le_abs t
        rwa [abs_of_pos ht] at this
      rw [this, zpow_neg, zpow_natCast]
    have b := hKm.bound i t ⟨ht, h⟩
    have hm_eq : uctM t = t ^ 2 * mQ t := uctM_eq_sq_mul_mQ ht
    have ht2 : t ^ 2 ≤ uctM t / m₀ := by
      rw [le_div_iff₀ hm₀, hm_eq]
      exact mul_le_mul_of_nonneg_left (hge t ⟨ht, h⟩) (sq_nonneg t) |>.trans_eq' (by ring)
    rw [hew]
    calc |iteratedDeriv i uctM t| ≤ Km i * t ^ 2 * (t ^ i)⁻¹ := b
      _ ≤ Km i * (uctM t / m₀) * (t ^ i)⁻¹ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 (hKm.K_nonneg i)) (by positivity)
      _ = (Km i / m₀) * uctM t * (t ^ i)⁻¹ := by ring
      _ ≤ (max (Km i / m₀) (A i / m₁) + (if i = 0 then 1 else 0)) * uctM t * (t ^ i)⁻¹ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hmt.le) (by positivity)
          have : (0 : ℝ) ≤ (if i = 0 then 1 else 0) := by split_ifs <;> norm_num
          linarith only [le_max_left (Km i / m₀) (A i / m₁), this]
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one, ite_true]
      rw [abs_of_pos hmt]
      have : 0 ≤ max (Km 0 / m₀) (A 0 / m₁) := le_max_of_le_left (div_nonneg (hKm.K_nonneg 0) hm₀.le)
      nlinarith only [this, hmt]
    · have hb := hA i hi t ht
      have hmge : m₁ ≤ uctM t := uctM_strictMonoOn.monotoneOn h18 ht h.le
      have : A i ≤ (A i / m₁) * uctM t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm₁0]
        exact mul_le_mul_of_nonneg_left hmge (hA0 i)
      calc |iteratedDeriv i uctM t| ≤ A i * edgeW t ^ (-(i : ℤ)) := hb
        _ ≤ (A i / m₁) * uctM t * edgeW t ^ (-(i : ℤ)) := mul_le_mul_of_nonneg_right this hw0
        _ ≤ (max (Km i / m₀) (A i / m₁) + (if i = 0 then 1 else 0)) * uctM t * edgeW t ^ (-(i : ℤ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hmt.le) hw0
            have : (0 : ℝ) ≤ (if i = 0 then 1 else 0) := by split_ifs <;> norm_num
            linarith only [le_max_right (Km i / m₀) (A i / m₁), this]

/-- info: 'FormalResearch.SignUncertainty.uctM_rel_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uctM_rel_symbol

/-- **Global relative symbol bounds of `R`.**  For every `t > 0`: `|R(t) - m(t)| ≤ D τ₁³` and
`|R^{(i)}(t)| ≤ K^R_i (m(t) + τ₁³) edgeW(t)^{-i}` (`i ≤ n`), `τ₁ = c^{-1/4}`. -/
theorem farR_rel_bounds (kind : StripKernelChoice) (n : ℕ) : ∃ (KR : ℕ → ℝ) (D c₀ : ℝ), (∀ k, 0 ≤ KR k) ∧ 0 ≤ D ∧ 16 ≤ c₀ ∧
    ∀ {K4 ε c α : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
      (∀ t : ℝ, 0 < t → |farRK kind K4 ε c α t - uctM t| ≤ D * (c ^ (-(1 / 4 : ℝ))) ^ 3) ∧
      ∀ i ≤ n, ∀ t : ℝ, 0 < t →
        |iteratedDeriv i (farRK kind K4 ε c α) t| ≤
          KR i * (uctM t + (c ^ (-(1 / 4 : ℝ))) ^ 3) * edgeW t ^ (-(i : ℤ)) := by
  obtain ⟨_, _, _, _, C_th_c, _, _, _, _, _, hCthc0, _, hv_th⟩ := vTotal_thetaD_edge_bounds_posK kind n
  obtain ⟨Krel, hKrel0, hKrel⟩ := uctM_rel_symbol
  obtain ⟨Cθk, hCθk0, hθk⟩ := farTheta_deriv_bounds (n + 1)
  refine ⟨fun i => Krel i + Cθk (i + 1) + C_th_c (i + 1), Cθk 1 + C_th_c 1, 16,
    fun i => add_nonneg (add_nonneg (hKrel0 i) (hCθk0 _)) (hCthc0 _),
    add_nonneg (hCθk0 1) (hCthc0 1), le_rfl, ?_⟩
  intro K4 ε c α hK4 hε hc hτD hK4τ hα
  have hc1 : 1 ≤ c := by linarith only [hc]
  have hc0 : 0 < c := by linarith only [hc]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁1 : τ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hcinv : c⁻¹ = τ₁ ^ 4 := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]; norm_num
  have hc12 : c ^ (-(1 / 2 : ℝ)) = τ₁ ^ 2 := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  obtain ⟨hv_cd, hth_cd, _, _, hv_pt⟩ := hv_th hK4 hc1 hτD hK4τ hα
  set v := vTotal kind K4 c α τ₁ with hvdef
  have hϑ_cd : ContDiff ℝ ∞ (fctThetaD v) := hth_cd
  have hθ_cd : ContDiff ℝ ∞ (outerTheta ε) := (contDiff_outerTheta ε).of_le le_top
  have hdθ_cd : ContDiff ℝ ∞ (deriv (outerTheta ε)) := (contDiff_infty_iff_deriv.mp hθ_cd).2
  have hdϑ_cd : ContDiff ℝ ∞ (deriv (fctThetaD v)) := (contDiff_infty_iff_deriv.mp hϑ_cd).2
  have hm_cd : ContDiffOn ℝ ∞ uctM (Ioi 0) := CtMDeriv.contDiffOn_hankelEdgeM
  have hR_eq : farRK kind K4 ε c α = (uctM + fun t => c⁻¹ * deriv (outerTheta ε) t) -
      fun t => c⁻¹ * deriv (fctThetaD v) t := rfl
  -- the key size bounds for the `θ`, `ϑ` terms
  have key : ∀ i ≤ n, ∀ t : ℝ, 0 < t →
      c⁻¹ * |iteratedDeriv (i + 1) (outerTheta ε) t| + c⁻¹ * |iteratedDeriv (i + 1) (fctThetaD v) t| ≤
        (Cθk (i + 1) + C_th_c (i + 1)) * τ₁ ^ 3 * edgeW t ^ (-(i : ℤ)) := by
    intro i hi t ht
    have hw1 : 1 ≤ edgeW t ^ (-(i : ℤ)) := one_le_edgeW_inv ht.ne' i
    have b2 := hθk (i + 1) (by omega) (by omega) ε hε t
    have b3 := (hv_pt t ht).2.2.2 (i + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at b3
    have b2' : c⁻¹ * |iteratedDeriv (i + 1) (outerTheta ε) t| ≤ Cθk (i + 1) * τ₁ ^ 3 * edgeW t ^ (-(i : ℤ)) := by
      calc c⁻¹ * |iteratedDeriv (i + 1) (outerTheta ε) t| ≤ τ₁ ^ 4 * Cθk (i + 1) := by
            rw [hcinv]; exact mul_le_mul_of_nonneg_left b2 (by positivity)
        _ = Cθk (i + 1) * (τ₁ ^ 3 * τ₁) := by ring
        _ ≤ Cθk (i + 1) * (τ₁ ^ 3 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ₁1 (by positivity)) (hCθk0 _)
        _ ≤ Cθk (i + 1) * (τ₁ ^ 3 * edgeW t ^ (-(i : ℤ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (hCθk0 _)
            rw [mul_one]; exact le_mul_of_one_le_right (by positivity) hw1
        _ = _ := by ring
    have b3' : c⁻¹ * |iteratedDeriv (i + 1) (fctThetaD v) t| ≤ C_th_c (i + 1) * τ₁ ^ 3 * edgeW t ^ (-(i : ℤ)) := by
      refine b3.trans (le_of_eq ?_)
      rw [hc12]; ring
    linarith only [b2', b3']
  refine ⟨fun t ht => ?_, fun i hi t ht => ?_⟩
  · have h0 := key 0 (by omega) t ht
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at h0
    have hRt : farRK kind K4 ε c α t - uctM t = c⁻¹ * deriv (outerTheta ε) t - c⁻¹ * deriv (fctThetaD v) t := by
      unfold farRK; ring
    rw [hRt]
    rw [← iteratedDeriv_one, ← iteratedDeriv_one]
    have := abs_sub (c⁻¹ * iteratedDeriv 1 (outerTheta ε) t) (c⁻¹ * iteratedDeriv 1 (fctThetaD v) t)
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hc0)] at this
    linarith only [this, h0]
  · have hcdm : ContDiffAt ℝ i uctM t := (hm_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le
      (WithTop.coe_le_coe.mpr le_top)
    have hcdθ : ContDiffAt ℝ i (fun s => c⁻¹ * deriv (outerTheta ε) s) t :=
      ((contDiff_const.mul hdθ_cd).contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
    have hcdϑ : ContDiffAt ℝ i (fun s => c⁻¹ * deriv (fctThetaD v) s) t :=
      ((contDiff_const.mul hdϑ_cd).contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
    have hcd_add : ContDiffAt ℝ i (uctM + fun s => c⁻¹ * deriv (outerTheta ε) s) t := hcdm.add hcdθ
    rw [hR_eq, iteratedDeriv_sub hcd_add hcdϑ, iteratedDeriv_add hcdm hcdθ,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ', ← iteratedDeriv_succ']
    have b1 := hKrel i t ht
    have hk := key i hi t ht
    have hw0 : 0 ≤ edgeW t ^ (-(i : ℤ)) := zpow_nonneg (edgeW_pos ht.ne').le _
    have hmt : 0 < uctM t := uctM_pos ht
    calc |iteratedDeriv i uctM t + c⁻¹ * iteratedDeriv (i + 1) (outerTheta ε) t -
          c⁻¹ * iteratedDeriv (i + 1) (fctThetaD v) t|
        ≤ |iteratedDeriv i uctM t + c⁻¹ * iteratedDeriv (i + 1) (outerTheta ε) t| +
            |c⁻¹ * iteratedDeriv (i + 1) (fctThetaD v) t| := abs_sub _ _
      _ ≤ (|iteratedDeriv i uctM t| + |c⁻¹ * iteratedDeriv (i + 1) (outerTheta ε) t|) +
            |c⁻¹ * iteratedDeriv (i + 1) (fctThetaD v) t| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ Krel i * uctM t * edgeW t ^ (-(i : ℤ)) +
            (c⁻¹ * |iteratedDeriv (i + 1) (outerTheta ε) t| + c⁻¹ * |iteratedDeriv (i + 1) (fctThetaD v) t|) := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hc0)]
          linarith only [b1]
      _ ≤ Krel i * uctM t * edgeW t ^ (-(i : ℤ)) + (Cθk (i + 1) + C_th_c (i + 1)) * τ₁ ^ 3 * edgeW t ^ (-(i : ℤ)) := by
          linarith only [hk]
      _ ≤ (Krel i + Cθk (i + 1) + C_th_c (i + 1)) * (uctM t + τ₁ ^ 3) * edgeW t ^ (-(i : ℤ)) := by
          have hK1 := hKrel0 i
          have hK2 := hCθk0 (i + 1)
          have hK3 := hCthc0 (i + 1)
          have hτ3 : 0 ≤ τ₁ ^ 3 := by positivity
          have m1 : 0 ≤ Krel i * τ₁ ^ 3 * edgeW t ^ (-(i : ℤ)) := by positivity
          have m2 : 0 ≤ (Cθk (i + 1) + C_th_c (i + 1)) * uctM t * edgeW t ^ (-(i : ℤ)) := by positivity
          nlinarith only [m1, m2]

/-- info: 'FormalResearch.SignUncertainty.farR_rel_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farR_rel_bounds

end FormalResearch.SignUncertainty
