/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarPhase
public import FormalResearch.SignUncertainty.FctWarpFarCutoff

/-!
# Macroscopic band `fct:warp-asymp` (3): phase surgery with an arbitrary cutoff

`macP_surgery`: for `P = Φ̃ + (L - L₁) t + ∫₀^t Λ R` (`macP`, `P' = L - (1 - Λ) R`) with `Λ` a smooth cutoff (`0` on `t ≤ T`, `1` on `t ≥ T'`,
`edgeW`-symbol bounds `B_j`), if on `(0, T']` the dispersion derivative `R = farR` satisfies `|R^{(i)}| ≤ K^R_i · Lm · edgeW^{-i}` (`i ≤ n`)
and `R ≤ L - Lm/4`, and `Lm/4 ≤ L`, then `P = Φ̃ + (L - L₁) t` on `(0, T]`, `P' ≥ Lm/4` on `(0, ∞)`, and `|P^{(k+1)}| ≤ K_k edgeW^{-k} |P'|`.
(`farP_surgery` is the case `Λ = farLam T`, `T' = 2T`; here the transition region is arbitrary, which is needed to reach the saddle window.)

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- The modified phase with an arbitrary cutoff `Λ`: `P = Φ̃ + (L - L₁) t + ∫₀^t Λ R`, so that `P' = L - (1 - Λ) R`. -/
noncomputable def macP (kind : StripKernelChoice) (Λ : ℝ → ℝ) (K4 ε c L1 α L : ℝ) (t : ℝ) : ℝ :=
  concretePhiTildeK kind K4 ε c t (L1, α) + (L - L1) * t + ∫ s in (0 : ℝ)..t, Λ s * farRK kind K4 ε c α s

/-- Properties of `P` on `(0, ∞)`. -/
lemma macP_deriv (kind : StripKernelChoice) {K4 ε c L1 α L T : ℝ} {Λ : ℝ → ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose) (hT : 0 < T) (hΛ_cd : ContDiff ℝ ∞ Λ) (hΛ0 : ∀ t : ℝ, t ≤ T → Λ t = 0)
    (hR : ContDiffOn ℝ ∞ (farRK kind K4 ε c α) (Ioi 0)) :
    ContDiffOn ℝ ∞ (macP kind Λ K4 ε c L1 α L) (Ioi 0) ∧
    ∀ t : ℝ, 0 < t → deriv (macP kind Λ K4 ε c L1 α L) t = L - (1 - Λ t) * farRK kind K4 ε c α t := by
  -- the integrand `h = Λ_T R` is smooth on all of `ℝ`
  have hh_cd : ContDiff ℝ ∞ (fun s => Λ s * farRK kind K4 ε c α s) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    rcases lt_or_ge s T with hs | hs
    · have hev : (fun s => Λ s * farRK kind K4 ε c α s) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hs] with u hu
        rw [hΛ0 u hu.le, zero_mul]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    · have hs0 : 0 < s := lt_of_lt_of_le hT hs
      exact hΛ_cd.contDiffAt.mul (hR.contDiffAt (isOpen_Ioi.mem_nhds hs0))
  have hE_hd : ∀ t : ℝ, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, Λ s * farRK kind K4 ε c α s)
      (Λ t * farRK kind K4 ε c α t) t := fun t =>
    (hh_cd.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hE_cd : ContDiff ℝ ∞ (fun u => ∫ s in (0 : ℝ)..u, Λ s * farRK kind K4 ε c α s) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hE_hd t).differentiableAt, ?_⟩
    have : deriv (fun u => ∫ s in (0 : ℝ)..u, Λ s * farRK kind K4 ε c α s) =
        fun s => Λ s * farRK kind K4 ε c α s := funext fun t => (hE_hd t).deriv
    rw [this]; exact hh_cd
  have hΦ_cd : ContDiffOn ℝ ∞ (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α)) (Ioi 0) :=
    concretePhiTilde_contDiffOnK kind hK4 hc hτD
  refine ⟨?_, fun t ht => ?_⟩
  · exact (hΦ_cd.add ((contDiff_const.mul contDiff_id).contDiffOn)).add hE_cd.contDiffOn
  · have hΦ_hd : HasDerivAt (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α))
        (deriv (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α)) t) t :=
      ((hΦ_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => (L - L1) * t) (L - L1) t := by
      simpa using (hasDerivAt_id t).const_mul (L - L1)
    have htot : HasDerivAt (macP kind Λ K4 ε c L1 α L)
        (deriv (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α)) t + (L - L1) +
          Λ t * farRK kind K4 ε c α t) t :=
      (hΦ_hd.add hlin).add (hE_hd t)
    rw [htot.deriv, concretePhiTilde_deriv_eqK kind hK4 hc hτD ht]
    unfold farRK
    ring

/-- **Abstract phase surgery** (see the module docstring). -/
theorem macP_surgery (kind : StripKernelChoice) (n : ℕ) {KR B : ℕ → ℝ} (hKR0 : ∀ k, 0 ≤ KR k) (hB0 : ∀ k, 0 ≤ B k) :
    ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧
    ∀ {K4 ε c L1 α L T T' Lm : ℝ} {Λ : ℝ → ℝ}, 1 ≤ K4 → 0 < c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose → 0 < T → 0 ≤ Lm → Lm / 4 ≤ L →
      ContDiff ℝ ∞ Λ → (∀ t : ℝ, t ≤ T → Λ t = 0) → (∀ t : ℝ, T' ≤ t → Λ t = 1) →
      (∀ t : ℝ, 0 ≤ Λ t ∧ Λ t ≤ 1) →
      (∀ j ≤ n, ∀ t : ℝ, 0 < t → |iteratedDeriv j Λ t| ≤ B j * edgeW t ^ (-(j : ℤ))) →
      ContDiffOn ℝ ∞ (farRK kind K4 ε c α) (Ioi 0) →
      (∀ i ≤ n, ∀ t : ℝ, 0 < t → t ≤ T' →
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
  intro K4 ε c L1 α L T T' Lm Λ hK4 hc0 hτD hT0 hLm0 hLm hΛ_cd' hΛ0 hΛ1 hΛ01 hΛ_bd hR_cd hRi hRlow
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
      have hνj : |iteratedDeriv j (fun s => 1 - Λ s) t| ≤ (B j + 1) * edgeW t ^ (-(j : ℤ)) := by
        have hw1 : 1 ≤ edgeW t ^ (-(j : ℤ)) := one_le_edgeW_inv hτ0 j
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
          have hm := hΛ01 t
          rw [abs_le]; constructor <;> linarith only [hm.1, hm.2, hB0 0]
        · have hΛj : ContDiffAt ℝ j (Λ) t := hΛ_cd'.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
          have : iteratedDeriv j (fun s => 1 - Λ s) t = -iteratedDeriv j (Λ) t := by
            change iteratedDeriv j ((fun _ : ℝ => (1 : ℝ)) - Λ) t = _
            rw [iteratedDeriv_sub contDiffAt_const hΛj, iteratedDeriv_const]
            simp [hjpos.ne']
          rw [this, abs_neg]
          calc |iteratedDeriv j (Λ) t| ≤ B j * edgeW t ^ (-(j : ℤ)) := hΛ_bd j hjn t ht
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
      calc (Nat.choose k j : ℝ) * |iteratedDeriv j (fun s => 1 - Λ s) t| *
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
  have hP'_abs : Lm / 4 ≤ |deriv (macP kind Λ K4 ε c L1 α L) t| := (hP'_ge t ht).trans (le_abs_self _)
  calc |iteratedDeriv k (fun s => (1 - Λ s) * farRK kind K4 ε c α s) t| ≤ Lm * S k * edgeW t ^ (-(k : ℤ)) := hWk
    _ = (4 * S k) * edgeW t ^ (-(k : ℤ)) * (Lm / 4) := by ring
    _ ≤ (4 * S k) * edgeW t ^ (-(k : ℤ)) * |deriv (macP kind Λ K4 ε c L1 α L) t| :=
        mul_le_mul_of_nonneg_left hP'_abs (mul_nonneg (mul_nonneg (by norm_num) (hS0 k)) hw_nn)


/-- info: 'FormalResearch.SignUncertainty.macP_surgery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macP_surgery

end FormalResearch.SignUncertainty
