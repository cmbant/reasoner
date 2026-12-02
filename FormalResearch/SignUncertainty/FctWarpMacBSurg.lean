/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacSurgeryGen

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: phase surgery with a large dispersion

`macP_surgery2`: the variant of `macP_surgery` for `L` large: `R = farR` is only bounded by `R ≤ L - Lm/4` (not by `Lm`); the
derivative bounds `|R^{(i)}| ≤ K^R_i Lm edgeW^{-i}` are required for `i ≥ 1`, and the product `|Λ^{(j)}| |R| ≤ B_j Lm edgeW^{-j}`
for the transition cutoff.  The conclusion is as for `macP_surgery`: `P = Φ̃ + (L - L₁)t` on `(0, T]`, `P' ≥ Lm/4`, symbol bounds.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- **Abstract phase surgery, large-`R` form**: `R` itself is not assumed small; only `|Λ^{(j)}| |R|` is. -/
theorem macP_surgery2 (kind : StripKernelChoice) (n : ℕ) {KR B : ℕ → ℝ} (hKR0 : ∀ k, 0 ≤ KR k) (hB0 : ∀ k, 0 ≤ B k) :
    ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧
    ∀ {K4 ε c L1 α L T T' Lm : ℝ} {Λ : ℝ → ℝ}, 1 ≤ K4 → 0 < c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose → 0 < T → 0 ≤ Lm → Lm / 4 ≤ L →
      ContDiff ℝ ∞ Λ → (∀ t : ℝ, t ≤ T → Λ t = 0) → (∀ t : ℝ, T' ≤ t → Λ t = 1) →
      (∀ t : ℝ, 0 ≤ Λ t ∧ Λ t ≤ 1) →
      (∀ j ≤ n, ∀ t : ℝ, 0 < t → |iteratedDeriv j Λ t| ≤ B j * edgeW t ^ (-(j : ℤ))) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ t : ℝ, 0 < t → t ≤ T' →
        |iteratedDeriv j Λ t| * |farRK kind K4 ε c α t| ≤ B j * Lm * edgeW t ^ (-(j : ℤ))) →
      ContDiffOn ℝ ∞ (farRK kind K4 ε c α) (Ioi 0) →
      (∀ i, 1 ≤ i → i ≤ n → ∀ t : ℝ, 0 < t → t ≤ T' →
        |iteratedDeriv i (farRK kind K4 ε c α) t| ≤ KR i * Lm * edgeW t ^ (-(i : ℤ))) →
      (∀ t : ℝ, 0 < t → t ≤ T' → farRK kind K4 ε c α t ≤ L - Lm / 4) →
      ContDiffOn ℝ ∞ (macP kind Λ K4 ε c L1 α L) (Ioi 0) ∧
      (∀ t : ℝ, 0 < t → t ≤ T →
        macP kind Λ K4 ε c L1 α L t = concretePhiTildeK kind K4 ε c t (L1, α) + (L - L1) * t) ∧
      (∀ t : ℝ, 0 < t → Lm / 4 ≤ deriv (macP kind Λ K4 ε c L1 α L) t) ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ t : ℝ, 0 < t →
        |iteratedDeriv (k + 1) (macP kind Λ K4 ε c L1 α L) t| ≤
          K k * edgeW t ^ (-(k : ℤ)) * |deriv (macP kind Λ K4 ε c L1 α L) t| := by
  let S : ℕ → ℝ := fun k => ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * (B j + 1) * (KR (k - j) + 1)
  have hS0 : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hB0 j])) (by linarith only [hKR0 (k - j)])
  refine ⟨fun k => 4 * S k, fun k => mul_nonneg (by norm_num) (hS0 k), ?_⟩
  intro K4 ε c L1 α L T T' Lm Λ hK4 hc0 hτD hT0 hLm0 hLm hΛ_cd' hΛ0 hΛ1 hΛ01 hΛ_bd hΛ_bd2 hR_cd hRi hRlow
  obtain ⟨hP_cd, hP_der⟩ := macP_deriv kind (L1 := L1) (L := L) hK4 hc0 hτD hT0 hΛ_cd' hΛ0 hR_cd
  have hP_eq : ∀ t : ℝ, 0 < t → t ≤ T →
      macP kind Λ K4 ε c L1 α L t = concretePhiTildeK kind K4 ε c t (L1, α) + (L - L1) * t := by
    intro t ht htT
    unfold macP
    have : ∫ s in (0 : ℝ)..t, Λ s * farRK kind K4 ε c α s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro s hs
        rw [Set.uIcc_of_le ht.le] at hs
        simp only []
        rw [hΛ0 s (hs.2.trans htT), zero_mul]
    rw [this, add_zero]
  have hν_cd : ContDiff ℝ ∞ (fun s => 1 - Λ s) := contDiff_const.sub hΛ_cd'
  have hW_zero : ∀ t : ℝ, T' < t → (fun s => (1 - Λ s) * farRK kind K4 ε c α s) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    intro t ht
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    rw [hΛ1 u (le_of_lt hu), sub_self, zero_mul]
  have hν01 : ∀ t : ℝ, 0 ≤ 1 - Λ t ∧ 1 - Λ t ≤ 1 := fun t => by
    have hm := hΛ01 t
    constructor <;> linarith only [hm.1, hm.2]
  -- `P' ≥ Lm/4`
  have hP'_ge : ∀ t : ℝ, 0 < t → Lm / 4 ≤ deriv (macP kind Λ K4 ε c L1 α L) t := by
    intro t ht
    rw [hP_der t ht]
    rcases le_or_gt t (T') with h | h
    · have hRt := hRlow t ht h
      obtain ⟨h0, h1⟩ := hν01 t
      rcases le_or_gt 0 (farRK kind K4 ε c α t) with hR0 | hR0
      · have : (1 - Λ t) * farRK kind K4 ε c α t ≤ farRK kind K4 ε c α t := by nlinarith only [h0, h1, hR0]
        linarith only [this, hRt]
      · have : (1 - Λ t) * farRK kind K4 ε c α t ≤ 0 := by nlinarith only [h0, hR0]
        linarith only [this, hLm]
    · rw [hΛ1 t h.le, sub_self, zero_mul]; linarith only [hLm]
  refine ⟨hP_cd, hP_eq, hP'_ge, ?_⟩
  intro k hk1 hkn t ht
  have hτ0 : t ≠ 0 := ht.ne'
  have hw_nn : 0 ≤ edgeW t ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ0).le _
  have hderiv_ev : deriv (macP kind Λ K4 ε c L1 α L) =ᶠ[𝓝 t] fun s => L - (1 - Λ s) * farRK kind K4 ε c α s := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact hP_der s hs
  have hWcd : ContDiffAt ℝ k (fun s => (1 - Λ s) * farRK kind K4 ε c α s) t :=
    (hν_cd.contDiffAt.mul (hR_cd.contDiffAt (isOpen_Ioi.mem_nhds ht))).of_le (WithTop.coe_le_coe.mpr le_top)
  have hPk : iteratedDeriv (k + 1) (macP kind Λ K4 ε c L1 α L) t =
      -iteratedDeriv k (fun s => (1 - Λ s) * farRK kind K4 ε c α s) t := by
    rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq k]
    have hcd0 : ContDiffAt ℝ k (fun _ : ℝ => L) t := contDiffAt_const
    change iteratedDeriv k ((fun _ : ℝ => L) - fun s => (1 - Λ s) * farRK kind K4 ε c α s) t = _
    rw [iteratedDeriv_sub hcd0 hWcd, iteratedDeriv_const]
    simp [show k ≠ 0 by omega]
  have hWk : |iteratedDeriv k (fun s => (1 - Λ s) * farRK kind K4 ε c α s) t| ≤
      Lm * S k * edgeW t ^ (-(k : ℤ)) := by
    rcases le_or_gt t (T') with h | h
    · have hRcd : ContDiffAt ℝ k (farRK kind K4 ε c α) t :=
        (hR_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hνcd : ContDiffAt ℝ k (fun s => 1 - Λ s) t :=
        hν_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      rw [show (fun s => (1 - Λ s) * farRK kind K4 ε c α s) =
        (fun s => 1 - Λ s) * farRK kind K4 ε c α from rfl, iteratedDeriv_mul hνcd hRcd]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjn : j ≤ n := hj_le.trans hkn
      have hw_eq : edgeW t ^ (-(j : ℤ)) * edgeW t ^ (-((k - j : ℕ) : ℤ)) = edgeW t ^ (-(k : ℤ)) := by
        rw [edgeW_zpow_mul hτ0]; congr 2; omega
      have hch : (0 : ℝ) ≤ (Nat.choose k j : ℝ) := Nat.cast_nonneg _
      have hwj0 : 0 ≤ edgeW t ^ (-(j : ℤ)) := zpow_nonneg (edgeW_pos hτ0).le _
      have hwkj0 : 0 ≤ edgeW t ^ (-((k - j : ℕ) : ℤ)) := zpow_nonneg (edgeW_pos hτ0).le _
      have hνjd : |iteratedDeriv j (fun s => 1 - Λ s) t| =
          if j = 0 then |1 - Λ t| else |iteratedDeriv j (Λ) t| := by
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · simp
        · have hΛj : ContDiffAt ℝ j (Λ) t := hΛ_cd'.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
          have : iteratedDeriv j (fun s => 1 - Λ s) t = -iteratedDeriv j (Λ) t := by
            change iteratedDeriv j ((fun _ : ℝ => (1 : ℝ)) - Λ) t = _
            rw [iteratedDeriv_sub contDiffAt_const hΛj, iteratedDeriv_const]
            simp [hjpos.ne']
          rw [this, abs_neg]; simp only [hjpos.ne', ↓reduceIte]
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have hgoal_rhs : Lm * ((Nat.choose k j : ℝ) * (B j + 1) * (KR (k - j) + 1)) * edgeW t ^ (-(k : ℤ)) =
          (Nat.choose k j : ℝ) * ((B j + 1) * edgeW t ^ (-(j : ℤ))) *
            (Lm * (KR (k - j) + 1) * edgeW t ^ (-((k - j : ℕ) : ℤ))) := by
        rw [← hw_eq]; ring
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · -- `j = 0`: `|1 - Λ| ≤ 1`, `|R^{(k)}| ≤ KR_k Lm edgeW^{-k}`, `k ≥ 1`
        rw [hνjd]; simp only [↓reduceIte]
        have hm := hΛ01 t
        have h1 : |1 - Λ t| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hm.1, hm.2]
        have hb := hRi (k - 0) (by omega) (by omega) t ht h
        have hRj : |iteratedDeriv (k - 0) (farRK kind K4 ε c α) t| ≤
            Lm * (KR (k - 0) + 1) * edgeW t ^ (-((k - 0 : ℕ) : ℤ)) := by
          calc _ ≤ KR (k - 0) * Lm * edgeW t ^ (-((k - 0 : ℕ) : ℤ)) := hb
            _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right ?_ hwkj0
              nlinarith only [hKR0 (k - 0), hLm0]
        calc (Nat.choose k 0 : ℝ) * |1 - Λ t| * |iteratedDeriv (k - 0) (farRK kind K4 ε c α) t|
            ≤ (Nat.choose k 0 : ℝ) * ((B 0 + 1) * edgeW t ^ (-((0 : ℕ) : ℤ))) *
                (Lm * (KR (k - 0) + 1) * edgeW t ^ (-((k - 0 : ℕ) : ℤ))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hch) hRj (abs_nonneg _)
                (mul_nonneg hch (mul_nonneg (by linarith only [hB0 0]) hwj0))
              simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
              linarith only [h1, hB0 0]
          _ = _ := hgoal_rhs.symm
      · rw [hνjd]; simp only [hjpos.ne', ↓reduceIte]
        rcases lt_or_eq_of_le hj_le with hjk | hjk
        · -- `1 ≤ j < k`
          have hb := hRi (k - j) (by omega) (by omega) t ht h
          have hRj : |iteratedDeriv (k - j) (farRK kind K4 ε c α) t| ≤
              Lm * (KR (k - j) + 1) * edgeW t ^ (-((k - j : ℕ) : ℤ)) := by
            calc _ ≤ KR (k - j) * Lm * edgeW t ^ (-((k - j : ℕ) : ℤ)) := hb
              _ ≤ _ := by
                refine mul_le_mul_of_nonneg_right ?_ hwkj0
                nlinarith only [hKR0 (k - j), hLm0]
          have hνj : |iteratedDeriv j (Λ) t| ≤ (B j + 1) * edgeW t ^ (-(j : ℤ)) :=
            (hΛ_bd j hjn t ht).trans (mul_le_mul_of_nonneg_right (by linarith only [hB0 j]) hwj0)
          calc (Nat.choose k j : ℝ) * |iteratedDeriv j (Λ) t| * |iteratedDeriv (k - j) (farRK kind K4 ε c α) t|
              ≤ (Nat.choose k j : ℝ) * ((B j + 1) * edgeW t ^ (-(j : ℤ))) *
                  (Lm * (KR (k - j) + 1) * edgeW t ^ (-((k - j : ℕ) : ℤ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hνj hch) hRj (abs_nonneg _)
                  (mul_nonneg hch (mul_nonneg (by linarith only [hB0 j]) hwj0))
            _ = _ := hgoal_rhs.symm
        · -- `j = k`: `|Λ^{(k)}| |R| ≤ B_k Lm edgeW^{-k}`
          subst hjk
          have hb := hΛ_bd2 j hjpos hkn t ht h
          have hR0 : iteratedDeriv (j - j) (farRK kind K4 ε c α) t = farRK kind K4 ε c α t := by simp
          rw [hR0, Nat.choose_self, Nat.cast_one, one_mul]
          calc |iteratedDeriv j (Λ) t| * |farRK kind K4 ε c α t| ≤ B j * Lm * edgeW t ^ (-(j : ℤ)) := hb
            _ ≤ Lm * ((1 : ℝ) * (B j + 1) * (KR (j - j) + 1)) * edgeW t ^ (-(j : ℤ)) := by
                refine mul_le_mul_of_nonneg_right ?_ hwj0
                nlinarith only [hB0 j, hKR0 (j - j), hLm0, mul_nonneg hLm0 (hB0 j), mul_nonneg (mul_nonneg hLm0 (hB0 j)) (hKR0 (j - j))]
    · rw [(hW_zero t h).iteratedDeriv_eq k]
      have h00 : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) t = 0 := by simp
      rw [h00, abs_zero]
      exact mul_nonneg (mul_nonneg hLm0 (hS0 k)) hw_nn
  rw [hPk, abs_neg]
  have hP'_abs : Lm / 4 ≤ |deriv (macP kind Λ K4 ε c L1 α L) t| := (hP'_ge t ht).trans (le_abs_self _)
  calc |iteratedDeriv k (fun s => (1 - Λ s) * farRK kind K4 ε c α s) t| ≤ Lm * S k * edgeW t ^ (-(k : ℤ)) := hWk
    _ = (4 * S k) * edgeW t ^ (-(k : ℤ)) * (Lm / 4) := by ring
    _ ≤ (4 * S k) * edgeW t ^ (-(k : ℤ)) * |deriv (macP kind Λ K4 ε c L1 α L) t| :=
        mul_le_mul_of_nonneg_left hP'_abs (mul_nonneg (mul_nonneg (by norm_num) (hS0 k)) hw_nn)


/-- info: 'FormalResearch.SignUncertainty.macP_surgery2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macP_surgery2

end FormalResearch.SignUncertainty
