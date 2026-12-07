module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# `ctu:tip-kernel` (2), cut `K_1`: algebra of comb-against-cell sums

Three elementary identities about `P_h(K) = 2 ∑_{k=2}^K h(χ̃_k) - 2 ∫_1^{K+1/2} h(χ^sh_a) da` (all for an abstract site list `χt` and curve `χ`):
`sum_cells` (unit cells `[k - 1/2, k + 1/2]`, `2 ≤ k ≤ K`, telescope to `[3/2, K + 1/2]`),
`pf_decomp` (`P` of `g = t τ + g₂ - t τ_0` is `t P_τ + P_{g₂} + t τ_0`), and
`pf_cells` (`P_G(K) = 2 ∑ (G(χ̃_k) - ∫_{cell} G∘χ) - 2 ∫_1^{3/2} G∘χ`).  Class: proved.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelCutAlg

/-- The unit cells `[k - 1/2, k + 1/2]`, `2 ≤ k ≤ K`, telescope to `[3/2, K + 1/2]`. -/
lemma sum_cells (F : ℝ → ℝ) : ∀ K : ℕ, 1 ≤ K → ContinuousOn F (Icc 1 ((K : ℝ) + 1 / 2)) →
    ∑ k ∈ Finset.Icc 2 K, ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), F t =
      ∫ t in (3 / 2 : ℝ)..((K : ℝ) + 1 / 2), F t := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    intro _
    have : ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [this]; simp
  | succ K hK ih =>
    intro hF
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hc : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    have hF' : ContinuousOn F (Icc 1 ((K : ℝ) + 1 / 2)) :=
      hF.mono (Icc_subset_Icc le_rfl (by rw [hc]; linarith))
    have e : Finset.Icc 2 (K + 1) = insert (K + 1) (Finset.Icc 2 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [e, Finset.sum_insert (by simp), ih hF', hc]
    have i1 : IntervalIntegrable F volume (3 / 2) ((K : ℝ) + 1 / 2) :=
      (hF'.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable
    have i2 : IntervalIntegrable F volume ((K : ℝ) + 1 / 2) ((K : ℝ) + 1 + 1 / 2) :=
      (hF.mono (by
        rw [uIcc_of_le (by linarith), hc]
        exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
    rw [add_comm, ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    have h1 : (K : ℝ) + 1 - 1 / 2 = (K : ℝ) + 1 / 2 := by ring
    have h2 : (K : ℝ) + 1 + 1 / 2 = (K : ℝ) + 1 + 1 / 2 := rfl
    rw [h1]

/-- `P` of `g = t τ + g₂ - t τ_0`. -/
lemma pf_decomp {g τ g₂ χ : ℝ → ℝ} {χt : ℕ → ℝ} {t τ0 : ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hg : ∀ y, g y = t * τ y + g₂ y - t * τ0)
    (hτ : IntervalIntegrable (fun a => τ (χ a)) volume 1 ((K : ℝ) + 1 / 2))
    (h₂ : IntervalIntegrable (fun a => g₂ (χ a)) volume 1 ((K : ℝ) + 1 / 2)) :
    (2 * ∑ k ∈ Finset.Icc 2 K, g (χt k) - 2 * ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), g (χ a)) =
      t * (2 * ∑ k ∈ Finset.Icc 2 K, τ (χt k) - 2 * ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), τ (χ a)) +
      (2 * ∑ k ∈ Finset.Icc 2 K, g₂ (χt k) - 2 * ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), g₂ (χ a)) + t * τ0 := by
  have hsum : ∑ k ∈ Finset.Icc 2 K, g (χt k) =
      t * ∑ k ∈ Finset.Icc 2 K, τ (χt k) + ∑ k ∈ Finset.Icc 2 K, g₂ (χt k) -
        ((Finset.Icc 2 K).card : ℝ) * (t * τ0) := by
    simp only [hg, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  have hint : (∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), g (χ a)) =
      t * (∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), τ (χ a)) + (∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), g₂ (χ a)) -
        (((K : ℝ) + 1 / 2) - 1) * (t * τ0) := by
    have e : (fun a => g (χ a)) = fun a => t * τ (χ a) + g₂ (χ a) - t * τ0 := funext fun a => hg _
    rw [e, intervalIntegral.integral_sub ((hτ.const_mul t).add h₂) intervalIntegrable_const,
      intervalIntegral.integral_add (hτ.const_mul t) h₂, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hcard : ((Finset.Icc 2 K).card : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.card_Icc, show K + 1 - 2 = K - 1 by omega, Nat.cast_sub hK]; simp
  rw [hsum, hint, hcard]
  ring

/-- `P_G(K)` as comb-minus-cell defects plus the half cell. -/
lemma pf_cells {G χ : ℝ → ℝ} {χt : ℕ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hc : ContinuousOn (fun a => G (χ a)) (Icc 1 ((K : ℝ) + 1 / 2))) :
    (2 * ∑ k ∈ Finset.Icc 2 K, G (χt k) - 2 * ∫ a in (1 : ℝ)..((K : ℝ) + 1 / 2), G (χ a)) =
      2 * ∑ k ∈ Finset.Icc 2 K, (G (χt k) - ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), G (χ t)) -
        2 * ∫ a in (1 : ℝ)..(3 / 2), G (χ a) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hs := sum_cells (fun a => G (χ a)) K hK hc
  have i1 : IntervalIntegrable (fun a => G (χ a)) volume 1 (3 / 2) :=
    (hc.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
  have i2 : IntervalIntegrable (fun a => G (χ a)) volume (3 / 2) ((K : ℝ) + 1 / 2) :=
    (hc.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable
  rw [Finset.sum_sub_distrib, hs, ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  ring

end FormalResearch.ModularBootstrap.FiveTerm.CtuTipKernelCutAlg
