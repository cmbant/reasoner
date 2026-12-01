/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarPhase
public import FormalResearch.SignUncertainty.FctWarpFarCutoff

/-!
# Macroscopic band `fct:warp-asymp` (3): the abstract phase surgery

`farP_surgery`: for `P = Φ̃ + (L - L₁) t + ∫₀^t Λ_T R` (`farP`, `Λ_T = χ(·/(2T))`: `P' = L - (1 - Λ_T) R`), if on `(0, 2T]` the dispersion
derivative `R = farR` satisfies `|R^{(i)}| ≤ K^R_i · Lm · edgeW^{-i}` (`i ≤ n`) and `R ≤ L - Lm/4`, and `Lm/4 ≤ L`, then
`P = Φ̃ + (L - L₁)t` on `(0, T]`, `P' ≥ Lm/4` on `(0, ∞)`, and `|P^{(k+1)}| ≤ K_k edgeW^{-k} |P'|`
with `K_k` depending only on `n` and `K^R` (the far-band `farP_bounds` is the case `Lm = L`, `T = e^{L/4}`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- **Abstract phase surgery** (see the module docstring). -/
theorem farP_surgery (kind : StripKernelChoice) (n : ℕ) {KR : ℕ → ℝ} (hKR0 : ∀ k, 0 ≤ KR k) :
    ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧
    ∀ {K4 ε c L1 α L T Lm : ℝ}, 1 ≤ K4 → 0 < c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose → 0 < T → 0 ≤ Lm → Lm / 4 ≤ L →
      ContDiffOn ℝ ∞ (farRK kind K4 ε c α) (Ioi 0) →
      (∀ i ≤ n, ∀ t : ℝ, 0 < t → t ≤ 2 * T →
        |iteratedDeriv i (farRK kind K4 ε c α) t| ≤ KR i * Lm * edgeW t ^ (-(i : ℤ))) →
      (∀ t : ℝ, 0 < t → t ≤ 2 * T → farRK kind K4 ε c α t ≤ L - Lm / 4) →
      ContDiffOn ℝ ∞ (farPK kind K4 ε c L1 α L T) (Ioi 0) ∧
      (∀ t : ℝ, 0 < t → t ≤ T →
        farPK kind K4 ε c L1 α L T t = concretePhiTildeK kind K4 ε c t (L1, α) + (L - L1) * t) ∧
      (∀ t : ℝ, 0 < t → Lm / 4 ≤ deriv (farPK kind K4 ε c L1 α L T) t) ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ t : ℝ, 0 < t →
        |iteratedDeriv (k + 1) (farPK kind K4 ε c L1 α L T) t| ≤
          K k * edgeW t ^ (-(k : ℤ)) * |deriv (farPK kind K4 ε c L1 α L T) t| := by
  obtain ⟨B, hB0, hcut⟩ := fctChi_scaled_bounds n
  let S : ℕ → ℝ := fun k => ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * (B j + 1) * (KR (k - j) + 1)
  have hS0 : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hB0 j])) (by linarith only [hKR0 (k - j)])
  refine ⟨fun k => 4 * S k, fun k => mul_nonneg (by norm_num) (hS0 k), ?_⟩
  intro K4 ε c L1 α L T Lm hK4 hc0 hτD hT0 hLm0 hLm hR_cd hRi hRlow
  obtain ⟨hP_cd, hP_der⟩ := farP_derivK kind (L1 := L1) (L := L) hK4 hc0 hτD hT0 hR_cd
  have hP_eq : ∀ t : ℝ, 0 < t → t ≤ T →
      farPK kind K4 ε c L1 α L T t = concretePhiTildeK kind K4 ε c t (L1, α) + (L - L1) * t := by
    intro t ht htT
    unfold farPK
    have : ∫ s in (0 : ℝ)..t, farLam T s * farRK kind K4 ε c α s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro s hs
        rw [Set.uIcc_of_le ht.le] at hs
        simp only []
        rw [farLam_zero hT0 (hs.2.trans htT), zero_mul]
    rw [this, add_zero]
  have hT2 : 0 < 2 * T := by linarith only [hT0]
  obtain ⟨hΛ_cd, hΛ_bd⟩ := hcut hT2
  have hΛ_cd' : ContDiff ℝ ∞ (farLam T) := hΛ_cd
  have hν_cd : ContDiff ℝ ∞ (fun s => 1 - farLam T s) := contDiff_const.sub hΛ_cd'
  have hW_zero : ∀ t : ℝ, 2 * T < t → (fun s => (1 - farLam T s) * farRK kind K4 ε c α s) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    intro t ht
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    rw [farLam_one hT0 (le_of_lt hu), sub_self, zero_mul]
  have hν01 : ∀ t : ℝ, 0 ≤ 1 - farLam T t ∧ 1 - farLam T t ≤ 1 := fun t => by
    have hm : 0 ≤ fctChi (t / (2 * T)) ∧ fctChi (t / (2 * T)) ≤ 1 := fctChi_isCutoff.mem _
    unfold farLam; constructor <;> linarith only [hm.1, hm.2]
  -- `P' ≥ Lm/4`
  have hP'_ge : ∀ t : ℝ, 0 < t → Lm / 4 ≤ deriv (farPK kind K4 ε c L1 α L T) t := by
    intro t ht
    rw [hP_der t ht]
    rcases le_or_gt t (2 * T) with h | h
    · have hRt := hRlow t ht h
      obtain ⟨h0, h1⟩ := hν01 t
      rcases le_or_gt 0 (farRK kind K4 ε c α t) with hR0 | hR0
      · have : (1 - farLam T t) * farRK kind K4 ε c α t ≤ farRK kind K4 ε c α t := by nlinarith only [h0, h1, hR0]
        linarith only [this, hRt]
      · have : (1 - farLam T t) * farRK kind K4 ε c α t ≤ 0 := by nlinarith only [h0, hR0]
        linarith only [this, hLm]
    · rw [farLam_one hT0 h.le, sub_self, zero_mul]; linarith only [hLm]
  refine ⟨hP_cd, hP_eq, hP'_ge, ?_⟩
  intro k hk1 hkn t ht
  have hτ0 : t ≠ 0 := ht.ne'
  have hw_nn : 0 ≤ edgeW t ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ0).le _
  have hderiv_ev : deriv (farPK kind K4 ε c L1 α L T) =ᶠ[𝓝 t] fun s => L - (1 - farLam T s) * farRK kind K4 ε c α s := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact hP_der s hs
  have hWcd : ContDiffAt ℝ k (fun s => (1 - farLam T s) * farRK kind K4 ε c α s) t :=
    (hν_cd.contDiffAt.mul (hR_cd.contDiffAt (isOpen_Ioi.mem_nhds ht))).of_le (WithTop.coe_le_coe.mpr le_top)
  have hPk : iteratedDeriv (k + 1) (farPK kind K4 ε c L1 α L T) t =
      -iteratedDeriv k (fun s => (1 - farLam T s) * farRK kind K4 ε c α s) t := by
    rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq k]
    have hcd0 : ContDiffAt ℝ k (fun _ : ℝ => L) t := contDiffAt_const
    change iteratedDeriv k ((fun _ : ℝ => L) - fun s => (1 - farLam T s) * farRK kind K4 ε c α s) t = _
    rw [iteratedDeriv_sub hcd0 hWcd, iteratedDeriv_const]
    simp [show k ≠ 0 by omega]
  have hWk : |iteratedDeriv k (fun s => (1 - farLam T s) * farRK kind K4 ε c α s) t| ≤
      Lm * S k * edgeW t ^ (-(k : ℤ)) := by
    rcases le_or_gt t (2 * T) with h | h
    · have hRcd : ContDiffAt ℝ k (farRK kind K4 ε c α) t :=
        (hR_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hνcd : ContDiffAt ℝ k (fun s => 1 - farLam T s) t :=
        hν_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      rw [show (fun s => (1 - farLam T s) * farRK kind K4 ε c α s) =
        (fun s => 1 - farLam T s) * farRK kind K4 ε c α from rfl, iteratedDeriv_mul hνcd hRcd]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjn : j ≤ n := hj_le.trans hkn
      have hνj : |iteratedDeriv j (fun s => 1 - farLam T s) t| ≤ (B j + 1) * edgeW t ^ (-(j : ℤ)) := by
        have hw1 : 1 ≤ edgeW t ^ (-(j : ℤ)) := one_le_edgeW_inv hτ0 j
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
          have hm : 0 ≤ fctChi (t / (2 * T)) ∧ fctChi (t / (2 * T)) ≤ 1 := fctChi_isCutoff.mem _
          unfold farLam; rw [abs_le]; constructor <;> linarith only [hm.1, hm.2, hB0 0]
        · have hΛj : ContDiffAt ℝ j (farLam T) t := hΛ_cd'.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
          have : iteratedDeriv j (fun s => 1 - farLam T s) t = -iteratedDeriv j (farLam T) t := by
            change iteratedDeriv j ((fun _ : ℝ => (1 : ℝ)) - farLam T) t = _
            rw [iteratedDeriv_sub contDiffAt_const hΛj, iteratedDeriv_const]
            simp [hjpos.ne']
          rw [this, abs_neg]
          calc |iteratedDeriv j (farLam T) t| ≤ B j * edgeW t ^ (-(j : ℤ)) := hΛ_bd j hjn t ht
            _ ≤ (B j + 1) * edgeW t ^ (-(j : ℤ)) :=
                mul_le_mul_of_nonneg_right (by linarith only [hB0 j]) (zpow_nonneg (edgeW_pos hτ0).le _)
      have hRj : |iteratedDeriv (k - j) (farRK kind K4 ε c α) t| ≤
          Lm * (KR (k - j) + 1) * edgeW t ^ (-((k - j : ℕ) : ℤ)) := by
        have hwj : 0 ≤ edgeW t ^ (-((k - j : ℕ) : ℤ)) := zpow_nonneg (edgeW_pos hτ0).le _
        have hb := hRi (k - j) (by omega) t ht h
        calc |iteratedDeriv (k - j) (farRK kind K4 ε c α) t| ≤ KR (k - j) * Lm * edgeW t ^ (-((k - j : ℕ) : ℤ)) := hb
          _ ≤ Lm * (KR (k - j) + 1) * edgeW t ^ (-((k - j : ℕ) : ℤ)) := by
              refine mul_le_mul_of_nonneg_right ?_ hwj
              nlinarith only [hKR0 (k - j), hLm0]
      have hw_eq : edgeW t ^ (-(j : ℤ)) * edgeW t ^ (-((k - j : ℕ) : ℤ)) = edgeW t ^ (-(k : ℤ)) := by
        rw [edgeW_zpow_mul hτ0]; congr 2; omega
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have hch : (0 : ℝ) ≤ (Nat.choose k j : ℝ) := Nat.cast_nonneg _
      calc (Nat.choose k j : ℝ) * |iteratedDeriv j (fun s => 1 - farLam T s) t| *
            |iteratedDeriv (k - j) (farRK kind K4 ε c α) t|
          ≤ (Nat.choose k j : ℝ) * ((B j + 1) * edgeW t ^ (-(j : ℤ))) *
              (Lm * (KR (k - j) + 1) * edgeW t ^ (-((k - j : ℕ) : ℤ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hνj hch) hRj (abs_nonneg _)
              (mul_nonneg hch (mul_nonneg (by linarith only [hB0 j]) (zpow_nonneg (edgeW_pos hτ0).le _)))
        _ = Lm * ((Nat.choose k j : ℝ) * (B j + 1) * (KR (k - j) + 1)) *
              (edgeW t ^ (-(j : ℤ)) * edgeW t ^ (-((k - j : ℕ) : ℤ))) := by ring
        _ = _ := by rw [hw_eq]
    · rw [(hW_zero t h).iteratedDeriv_eq k]
      have h00 : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) t = 0 := by simp
      rw [h00, abs_zero]
      exact mul_nonneg (mul_nonneg hLm0 (hS0 k)) hw_nn
  rw [hPk, abs_neg]
  have hP'_abs : Lm / 4 ≤ |deriv (farPK kind K4 ε c L1 α L T) t| := (hP'_ge t ht).trans (le_abs_self _)
  calc |iteratedDeriv k (fun s => (1 - farLam T s) * farRK kind K4 ε c α s) t| ≤ Lm * S k * edgeW t ^ (-(k : ℤ)) := hWk
    _ = (4 * S k) * edgeW t ^ (-(k : ℤ)) * (Lm / 4) := by ring
    _ ≤ (4 * S k) * edgeW t ^ (-(k : ℤ)) * |deriv (farPK kind K4 ε c L1 α L T) t| :=
        mul_le_mul_of_nonneg_left hP'_abs (mul_nonneg (mul_nonneg (by norm_num) (hS0 k)) hw_nn)

/-- info: 'FormalResearch.SignUncertainty.farP_surgery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farP_surgery

end FormalResearch.SignUncertainty
