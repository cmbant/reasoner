/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarShoulder
public import FormalResearch.SignUncertainty.FctWarpFarAmp
public import FormalResearch.SignUncertainty.FctMainHankel

/-!
# Far band `fct:warp-asymp` (4): scaled cutoffs and the shoulder amplitude class

* `fctChi_scaled_bounds`: `t ↦ fctChi (t / s)` (`0` for `t ≤ s/2`, `1` for `t ≥ s`) has `edgeW`-symbol bounds
  `|∂^k| ≤ B_k edgeW(t)^{-k}` on `(0, ∞)` uniformly in `s > 0` (small and large `s`);
* `shoulder_class_mul`: multiplying a shoulder amplitude (`‖∂^k a‖ ≤ A edgeW^{-k} τ^{-1/2} (1+τ)^{-2}`) by such a cutoff
  stays in the class with constant `2^n (Σ_j B_j) A`;
* `integrableOn_cuspDom`: `τ^{-1/2} (1+τ)^{-2}` is integrable on `(0, ∞)`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

lemma fctChi_iteratedDeriv_zero {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    iteratedDeriv k fctChi x = 0 := by
  have hcont : Continuous (iteratedDeriv k fctChi) :=
    fctChi_isCutoff.smooth.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  have h1 : ∀ y : ℝ, 1 < y → iteratedDeriv k fctChi y = 0 := by
    intro y hy
    have hev : fctChi =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hy] with s hs
      exact fctChi_isCutoff.one s hs.le
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const]
    simp [Nat.pos_iff_ne_zero.mp hk]
  rcases hx.eq_or_lt with rfl | h
  · have h2 : Tendsto (iteratedDeriv k fctChi) (𝓝[>] 1) (𝓝 (iteratedDeriv k fctChi 1)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (iteratedDeriv k fctChi) (𝓝[>] 1) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith : (1 : ℝ) < 2)] with y hy
      exact (h1 y hy.1).symm
    exact tendsto_nhds_unique h2 h0
  · exact h1 x h

/-- `t ↦ fctChi (t / s)` has `edgeW`-symbol bounds on `(0, ∞)`, uniformly in `s > 0`. -/
lemma fctChi_scaled_bounds (n : ℕ) : ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧ ∀ {s : ℝ}, 0 < s →
    ContDiff ℝ ∞ (fun t : ℝ => fctChi (t / s)) ∧
    ∀ k ≤ n, ∀ t : ℝ, 0 < t →
      |iteratedDeriv k (fun x : ℝ => fctChi (x / s)) t| ≤ B k * edgeW t ^ (-(k : ℤ)) := by
  obtain ⟨K, hK⟩ := fctChi_isCutoff.exists_bound
  refine ⟨fun k => max (K k) 0, fun k => le_max_right _ _, fun {s} hs => ⟨?_, fun k _ t ht => ?_⟩⟩
  · exact fctChi_isCutoff.smooth.comp (contDiff_id.div_const s)
  · have e : iteratedDeriv k (fun x : ℝ => fctChi (x / s)) t = (s⁻¹) ^ k * iteratedDeriv k fctChi (s⁻¹ * t) := by
      have := congrFun (iteratedDeriv_comp_const_mul (n := k) (f := fctChi)
        (fctChi_isCutoff.smooth.of_le (by exact_mod_cast le_top)) s⁻¹) t
      simpa [div_eq_inv_mul] using this
    rw [e, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) k)]
    have hw1 : 1 ≤ edgeW t ^ (-(k : ℤ)) := one_le_edgeW_inv ht.ne' k
    have hKk : |iteratedDeriv k fctChi (s⁻¹ * t)| ≤ max (K k) 0 := (hK k _).trans (le_max_left _ _)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, one_mul, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
      exact hKk
    · by_cases h1 : 1 ≤ s⁻¹ * t
      · rw [fctChi_iteratedDeriv_zero hk h1, abs_zero, mul_zero]
        exact mul_nonneg (le_max_right _ _) (zpow_nonneg (edgeW_pos ht.ne').le _)
      · have hts : t < s := by
          by_contra hcon
          exact h1 (by rw [inv_mul_eq_div, le_div_iff₀ hs]; linarith [not_lt.mp hcon])
        have hew : edgeW t ≤ s := ((edgeW_le_abs t).trans (le_of_eq (abs_of_pos ht))).trans hts.le
        have hsk : (s⁻¹) ^ k ≤ edgeW t ^ (-(k : ℤ)) := by
          rw [zpow_neg, zpow_natCast, ← inv_pow]
          exact pow_le_pow_left₀ (inv_nonneg.mpr hs.le) (inv_anti₀ (edgeW_pos ht.ne') hew) k
        calc (s⁻¹) ^ k * |iteratedDeriv k fctChi (s⁻¹ * t)| ≤ edgeW t ^ (-(k : ℤ)) * max (K k) 0 :=
              mul_le_mul hsk hKk (abs_nonneg _) (zpow_nonneg (edgeW_pos ht.ne').le _)
          _ = max (K k) 0 * edgeW t ^ (-(k : ℤ)) := by ring

/-- Multiplying a shoulder amplitude by a cutoff with `edgeW` symbol bounds stays in the class. -/
lemma shoulder_class_mul {n : ℕ} {f : ℝ → ℝ} {Bf : ℕ → ℝ} {a : ℝ → ℂ} {A : ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hBf : ∀ k, 0 ≤ Bf k)
    (hf_bd : ∀ k ≤ n, ∀ t : ℝ, 0 < t → |iteratedDeriv k f t| ≤ Bf k * edgeW t ^ (-(k : ℤ)))
    (ha_cd : ContDiffOn ℝ (n : ℕ) a (Ioi 0)) (hA : 0 ≤ A)
    (ha_bd : ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
      ‖iteratedDeriv k a τ‖ ≤ A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) :
    ContDiffOn ℝ (n : ℕ) (fun τ : ℝ => (f τ : ℂ) * a τ) (Ioi 0) ∧
    ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
      ‖iteratedDeriv k (fun τ : ℝ => (f τ : ℂ) * a τ) τ‖ ≤
        ((2 : ℝ) ^ n * ∑ j ∈ range (n + 1), Bf j) * A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) *
          (1 + τ) ^ (-2 : ℤ) := by
  have hS : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hS0 : ∀ τ ∈ Ioi (0 : ℝ), τ ≠ 0 := fun τ hτ => (mem_Ioi.mp hτ).ne'
  have hfC_cd : ContDiffOn ℝ (n : ℕ) (fun s : ℝ => (f s : ℂ)) (Ioi 0) :=
    (Complex.ofRealCLM.contDiff.comp (hf_cd.of_le (WithTop.coe_le_coe.mpr le_top))).contDiffOn.of_le
      (by exact_mod_cast le_top)
  refine ⟨hfC_cd.mul ha_cd, fun k hk τ hτ => ?_⟩
  have hfC_bd : ∀ j ≤ n, ∀ t ∈ Ioi (0 : ℝ),
      ‖iteratedDeriv j (fun s : ℝ => (f s : ℂ)) t‖ ≤ Bf j * 1 * edgeW t ^ (-(j : ℤ)) := by
    intro j hj t ht
    have := farAmp_ofReal_edge_bounds hS (g := f) (w := fun _ => 1) (C := Bf)
      (hf_cd.contDiffOn.mono fun _ _ => mem_univ _) (fun j hj t ht => by simpa using hf_bd j hj t ht) j hj t ht
    simpa using this
  have hmul := iteratedDeriv_mul_edgeW (wg := fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-2 : ℤ))
    hS hS0 hfC_cd ha_cd (fun _ _ => zero_le_one)
    (fun t ht => by
      have ht0 : 0 < t := ht
      exact mul_nonneg (Real.rpow_nonneg ht0.le _) (zpow_nonneg (by linarith only [ht0]) _))
    (fun k _ => hBf k) (fun _ _ => hA) hfC_bd
    (fun j hj t ht => by
      calc ‖iteratedDeriv j a t‖ ≤ A * edgeW t ^ (-(j : ℤ)) * t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-2 : ℤ) :=
            ha_bd j hj t ht
        _ = A * (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-2 : ℤ)) * edgeW t ^ (-(j : ℤ)) := by ring)
    k hk τ hτ
  rw [one_mul] at hmul
  have hτ0 : 0 < τ := hτ
  let K_k : ℝ := ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * Bf j * A
  have hK_le : K_k ≤ ((2 : ℝ) ^ n * ∑ j ∈ range (n + 1), Bf j) * A := by
    have hch : ∀ j ∈ range (k + 1), (Nat.choose k j : ℝ) ≤ (2 : ℝ) ^ n := fun j _ => by
      have : (Nat.choose k j : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.choose_le_two_pow k j
      exact this.trans (pow_le_pow_right₀ (by norm_num) hk)
    calc K_k ≤ ∑ j ∈ range (k + 1), (2 : ℝ) ^ n * Bf j * A :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hch j hj) (hBf j)) hA
      _ ≤ ∑ j ∈ range (n + 1), (2 : ℝ) ^ n * Bf j * A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
            fun j _ _ => mul_nonneg (mul_nonneg (by positivity) (hBf j)) hA
      _ = ((2 : ℝ) ^ n * ∑ j ∈ range (n + 1), Bf j) * A := by
          rw [Finset.mul_sum, Finset.sum_mul]
  have hw : 0 ≤ τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) :=
    mul_nonneg (Real.rpow_nonneg hτ0.le _) (zpow_nonneg (by linarith) _)
  have hwk : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ0.ne').le _
  calc ‖iteratedDeriv k (fun τ : ℝ => (f τ : ℂ) * a τ) τ‖
      ≤ K_k * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * edgeW τ ^ (-(k : ℤ)) := hmul
    _ ≤ (((2 : ℝ) ^ n * ∑ j ∈ range (n + 1), Bf j) * A) * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) *
          edgeW τ ^ (-(k : ℤ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le hw) hwk
    _ = _ := by ring

/-- `τ^{-1/2} (1 + τ)^{-2}` is integrable on `(0, ∞)`. -/
lemma integrableOn_cuspDom :
    IntegrableOn (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) (Ioi 0) := by
  have hmeas : Measurable (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) := by fun_prop
  have hsplit : Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine h1.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := ht.1
    have h2 : (1 + t) ^ (-2 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (zpow_nonneg (by linarith) _))]
    calc t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-2 : ℤ) ≤ t ^ (-(1 / 2 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht0.le _)
      _ = _ := mul_one _
  · have h1 : IntegrableOn (fun τ : ℝ => τ ^ (-2 : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine h1.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := lt_trans one_pos ht
    have ht1 : 1 < t := ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (zpow_nonneg (by linarith) _))]
    have h2 : t ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num)
    have h3 : (1 + t) ^ (-2 : ℤ) ≤ t ^ (-2 : ℝ) := by
      rw [zpow_neg, show (1 + t) ^ (2 : ℤ) = (1 + t) ^ 2 by norm_cast,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos ht0 2) (pow_le_pow_left₀ ht0.le (by linarith) 2)
    calc t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-2 : ℤ) ≤ 1 * t ^ (-2 : ℝ) :=
          mul_le_mul h2 h3 (zpow_nonneg (by linarith) _) zero_le_one
      _ = _ := one_mul _

end FormalResearch.SignUncertainty
