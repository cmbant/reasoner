/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatEdgeSym
public import FormalResearch.SignUncertainty.FctHhatCuspExact
public import FormalResearch.SignUncertainty.FctHhatSymRegSqrt
public import FormalResearch.SignUncertainty.FctWarpFarAmp

/-!
# `ĥ` macroscopic band: the cut endpoint model and its symbol bounds (`fct:hhat-mac`)

The endpoint model of the `ĥ` phase integral is `G_ρ(τ) = ψ₀(τ/ρ) (c⁻¹ + iτ)^{-1/2} P(τ)`, `P = 1 - iζ - ζ²/2 + bτ²`,
`ζ = (π²/36) c τ³`, with the even cutoff `ψ₀ = hhatPsi0` (`1` on `|t| ≤ 1`, `0` for `|t| ≥ 2`) at the scale `0 < ρ ≤ 1/2`.
`hhatModelAmp_symbol`: `G_ρ` lies in the shoulder amplitude class with constant `A (1+|b|)`, uniformly in `ρ` with `c ρ³ ≤ 1` (`EdgeSymC` calculus).

Class: proved.
-/

@[expose] public section

open Set Finset Filter Topology
open scoped Real ContDiff Nat
open FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- Every derivative of a smooth function supported in `|t| ≤ 2` is bounded. -/
lemma cutoff_deriv_bound {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hz : ∀ t : ℝ, 2 ≤ |t| → χ t = 0) : ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧ ∀ (k : ℕ) (t : ℝ), |iteratedDeriv k χ t| ≤ B k := by
  have hcont : ∀ r : ℕ, Continuous (iteratedDeriv r χ) := fun r => by
    rw [iteratedDeriv_eq_iterate]; exact (hχ.iterate_deriv r).continuous
  have hb : ∀ r : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, |iteratedDeriv r χ s| ≤ K := by
    intro r
    · obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn (hcont r).continuousOn
      refine ⟨max K 0, le_max_right _ _, fun s => ?_⟩
      by_cases hs : s ∈ Icc (-2 : ℝ) 2
      · exact (hK s hs).trans (le_max_left _ _)
      · have h2 : 2 < |s| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
          rcases hs with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h
        have hev : χ =ᶠ[nhds s] fun _ => (0 : ℝ) := by
          rcases lt_abs.mp h2 with h | h
          · exact Filter.eventually_of_mem (Ioi_mem_nhds h) fun y hy => hz _ (by rw [abs_of_pos (by linarith [mem_Ioi.mp hy])]; exact (mem_Ioi.mp hy).le)
          · exact Filter.eventually_of_mem (Iio_mem_nhds (by linarith : s < -2)) fun y hy => hz _ (by rw [abs_of_neg (by linarith [mem_Iio.mp hy])]; linarith [mem_Iio.mp hy])
        rw [hev.iteratedDeriv_eq]
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp
        · obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
          rw [iteratedDeriv_succ']; simp
  choose K hK0 hK using hb
  exact ⟨K, hK0, fun k t => hK k t⟩

/-- The scaled cutoff `χ(τ/ρ)` (`χ` smooth, supported in `|t| ≤ 2`) is an edge symbol of weight `1_{τ ≤ 1}`, uniformly in `0 < ρ ≤ 1/2`. -/
lemma cutoff_scaled_symbol {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hz : ∀ t : ℝ, 2 ≤ |t| → χ t = 0) (n : ℕ) :
    ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧ ∀ {ρ : ℝ}, 0 < ρ → 2 * ρ ≤ 1 →
    EdgeSymC n (fun τ => if τ ≤ 1 then 1 else 0) B (fun x : ℝ => ((χ (x / ρ) : ℝ) : ℂ)) := by
  obtain ⟨B, hB0, hB⟩ := cutoff_deriv_bound hχ hz
  refine ⟨fun k => 2 ^ k * B k, fun k => mul_nonneg (by positivity) (hB0 k), fun {ρ} hρ hρ1 => ?_⟩
  have hcd : ContDiff ℝ ∞ (fun x : ℝ => χ (x / ρ)) := hχ.comp (contDiff_id.div_const ρ)
  have hcdC : ContDiffOn ℝ ∞ (fun x : ℝ => χ (x / ρ)) (Ioi 0) := hcd.contDiffOn
  refine ⟨(Complex.ofRealCLM.contDiff.comp_contDiffOn hcdC).of_le (by exact_mod_cast le_top), fun k => mul_nonneg (by positivity) (hB0 k), ?_⟩
  refine farAmp_ofReal_edge_bounds isOpen_Ioi (n := n) (g := fun x : ℝ => χ (x / ρ)) (w := fun τ => if τ ≤ 1 then 1 else 0)
    (C := fun k => 2 ^ k * B k) hcdC ?_
  intro k _ τ hτ
  have hτ0 : 0 < τ := hτ
  have e : iteratedDeriv k (fun x : ℝ => χ (x / ρ)) τ = (ρ⁻¹) ^ k * iteratedDeriv k χ (ρ⁻¹ * τ) := by
    have := congrFun (iteratedDeriv_comp_const_mul (n := k) (f := χ)
      (hχ.of_le (by exact_mod_cast le_top)) ρ⁻¹) τ
    simpa [div_eq_inv_mul] using this
  have hew : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ0.ne').le _
  by_cases h1 : τ ≤ 1
  · simp only [h1, ite_true, mul_one]
    rw [e, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) k)]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, one_mul, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
      exact hB 0 _
    · by_cases hs : τ ≤ 2 * ρ
      · have hew' : edgeW τ ≤ τ := by
          have := edgeW_le_abs τ; rwa [abs_of_pos hτ0] at this
        have hρe : ρ⁻¹ ≤ 2 * (edgeW τ)⁻¹ := by
          have h2 : (2 * ρ)⁻¹ ≤ (edgeW τ)⁻¹ := inv_anti₀ (edgeW_pos hτ0.ne') (by linarith)
          rw [mul_inv] at h2
          linarith
        have hsk : (ρ⁻¹) ^ k ≤ 2 ^ k * edgeW τ ^ (-(k : ℤ)) := by
          rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]
          exact pow_le_pow_left₀ (inv_nonneg.mpr hρ.le) hρe k
        calc (ρ⁻¹) ^ k * |iteratedDeriv k χ (ρ⁻¹ * τ)| ≤ (2 ^ k * edgeW τ ^ (-(k : ℤ))) * B k :=
              mul_le_mul hsk (hB k _) (abs_nonneg _) (by positivity)
          _ = 2 ^ k * B k * edgeW τ ^ (-(k : ℤ)) := by ring
      · have hge : 2 < ρ⁻¹ * τ := by
          rw [lt_inv_mul_iff₀ hρ]; linarith [not_le.mp hs]
        have hev : χ =ᶠ[nhds (ρ⁻¹ * τ)] fun _ => (0 : ℝ) := by
          refine Filter.eventually_of_mem (Ioi_mem_nhds hge) fun y hy => hz _ ?_
          have hy1 := mem_Ioi.mp hy
          rw [abs_of_pos (by linarith)]
          exact hy1.le
        rw [hev.iteratedDeriv_eq]
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [iteratedDeriv_succ']
        calc _ = (0 : ℝ) := by simp
          _ ≤ _ := mul_nonneg (mul_nonneg (by positivity) (hB0 _)) hew
  · have h1' : 1 < τ := not_le.mp h1
    simp only [h1, ite_false, mul_zero, zero_mul]
    have hev : (fun x : ℝ => χ (x / ρ)) =ᶠ[nhds τ] fun _ => (0 : ℝ) := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds h1') fun y hy => hz _ ?_
      have hy1 := mem_Ioi.mp hy
      rw [abs_of_pos (div_pos (by linarith) hρ), le_div_iff₀ hρ]; linarith
    rw [hev.iteratedDeriv_eq]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [iteratedDeriv_succ']; simp

namespace EdgeSymC

variable {n : ℕ} {w : ℝ → ℝ} {K K' : ℕ → ℝ} {f g : ℝ → ℂ}

/-- Sums of edge symbols of the same weight. -/
lemma add (hf : EdgeSymC n w K f) (hg : EdgeSymC n w K' g) :
    EdgeSymC n w (fun k => K k + K' k) (fun t => f t + g t) where
  cd := hf.cd.add hg.cd
  K_nonneg := fun k => add_nonneg (hf.K_nonneg k) (hg.K_nonneg k)
  bound := fun k hk τ hτ => by
    have hcf : ContDiffAt ℝ k f τ := (hf.cd.contDiffAt (isOpen_Ioi.mem_nhds hτ)).of_le (by exact_mod_cast hk)
    have hcg : ContDiffAt ℝ k g τ := (hg.cd.contDiffAt (isOpen_Ioi.mem_nhds hτ)).of_le (by exact_mod_cast hk)
    rw [show (fun t => f t + g t) = f + g from rfl, iteratedDeriv_add hcf hcg]
    refine (norm_add_le _ _).trans ?_
    have := add_le_add (hf.bound k hk τ hτ) (hg.bound k hk τ hτ)
    nlinarith only [this]

/-- Enlarging the constants. -/
lemma mono_K (hf : EdgeSymC n w K f) (hw : ∀ τ, 0 < τ → 0 ≤ w τ) (hK : ∀ k, K k ≤ K' k) (hK' : ∀ k, 0 ≤ K' k) :
    EdgeSymC n w K' f where
  cd := hf.cd
  K_nonneg := hK'
  bound := fun k hk τ hτ => (hf.bound k hk τ hτ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK k) (hw τ hτ)) (zpow_nonneg (edgeW_pos hτ.ne').le _))

end EdgeSymC

/-- `τ^{m-k} ≤ (1+τ)^m edgeW(τ)^{-k}` for `k ≤ m`, `τ > 0`. -/
lemma pow_sub_le_edge {τ : ℝ} (hτ : 0 < τ) {m k : ℕ} (hk : k ≤ m) :
    τ ^ (m - k) ≤ (1 + τ) ^ m * edgeW τ ^ (-(k : ℤ)) := by
  have hew : 0 < edgeW τ := edgeW_pos hτ.ne'
  have h1 : τ ^ m ≤ (1 + τ) ^ m := pow_le_pow_left₀ hτ.le (by linarith) m
  by_cases hτ1 : τ ≤ 1
  · have he : edgeW τ = τ := le_antisymm (by have := edgeW_le_abs τ; rwa [abs_of_pos hτ] at this)
      (edgeW_ge_r hτ1 (by rw [abs_of_pos hτ]))
    rw [he, zpow_neg, zpow_natCast]
    have e : τ ^ (m - k) = τ ^ m * (τ ^ k)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (pow_pos hτ k).ne', ← pow_add]; congr 1; omega
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · have he : edgeW τ = 1 := le_antisymm (edgeW_le_one τ)
      (edgeW_ge_r le_rfl (by rw [abs_of_pos hτ]; exact (not_le.mp hτ1).le))
    rw [he, one_zpow, mul_one]
    exact (pow_le_pow_right₀ (not_le.mp hτ1).le (Nat.sub_le m k)).trans h1

/-- Monomials as edge symbols. -/
lemma edgeSymC_pow (n m : ℕ) :
    EdgeSymC n (fun τ => (1 + τ) ^ m) (fun k => (m.descFactorial k : ℝ)) (fun t : ℝ => (t : ℂ) ^ m) := by
  have hg : ContDiffOn ℝ ∞ (fun u : ℝ => u ^ m) (Ioi 0) := (contDiff_id.pow m).contDiffOn
  have e : (fun u : ℝ => (u : ℂ) ^ m) = fun u => (((u ^ m : ℝ)) : ℂ) := by funext u; simp
  rw [e]
  refine ⟨(Complex.ofRealCLM.contDiff.comp_contDiffOn hg).of_le (by exact_mod_cast le_top), fun k => Nat.cast_nonneg _, ?_⟩
  refine farAmp_ofReal_edge_bounds isOpen_Ioi (n := n) (g := fun u : ℝ => u ^ m) (w := fun τ => (1 + τ) ^ m)
    (C := fun k => (m.descFactorial k : ℝ)) hg ?_
  intro k _ τ hτ
  have hτ0 : 0 < τ := hτ
  rw [iteratedDeriv_pow]
  rcases Nat.lt_or_ge m k with hlt | hge
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 hlt]; simp
  · rw [abs_mul, Nat.abs_cast, abs_of_pos (pow_pos hτ0 _)]
    have := pow_sub_le_edge hτ0 hge
    calc (m.descFactorial k : ℝ) * τ ^ (m - k) ≤ (m.descFactorial k : ℝ) * ((1 + τ) ^ m * edgeW τ ^ (-(k : ℤ))) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      _ = (m.descFactorial k : ℝ) * (1 + τ) ^ m * edgeW τ ^ (-(k : ℤ)) := by ring

/-- The endpoint polynomial `P(τ) = 1 - iζ - ζ²/2 + bτ²`, `ζ = (π²/36) c τ³`. -/
noncomputable def hhatPoly (c b τ : ℝ) : ℂ :=
  (1 - Complex.I * ((π ^ 2 / 36 * c * τ ^ 3 : ℝ) : ℂ) - (((π ^ 2 / 36 * c * τ ^ 3) ^ 2 / 2 : ℝ) : ℂ)) + ((b * τ ^ 2 : ℝ) : ℂ)

/-- The cut endpoint model `G_ρ(τ) = ψ₀(τ/ρ) (c⁻¹ + iτ)^{-1/2} P(τ)` of the `ĥ` macroscopic band. -/
noncomputable def hhatModelAmp (c b ρ τ : ℝ) : ℂ :=
  ((hhatPsi0 (τ / ρ) : ℝ) : ℂ) * regSqrt (1 / c) τ * hhatPoly c b τ

lemma edgeKmul_const_mul (K K' : ℕ → ℝ) (D : ℝ) (k : ℕ) : edgeKmul K (fun j => D * K' j) k = D * edgeKmul K K' k := by
  unfold edgeKmul
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- The monomial cutoffs `χ_m(x) = x^m ψ₀(x)`. -/
noncomputable def hhatChi (m : ℕ) (x : ℝ) : ℝ := x ^ m * hhatPsi0 x

lemma hhatChi_contDiff (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (hhatChi m) :=
  (contDiff_id.pow m).mul hhatPsi0_contDiff

lemma hhatChi_zero (m : ℕ) {t : ℝ} (ht : 2 ≤ |t|) : hhatChi m t = 0 := by
  unfold hhatChi; rw [hhatPsi0_zero ht, mul_zero]

/-- **`G_ρ` is a shoulder amplitude**, with constant `A (1+|b|)`, uniformly in `0 < ρ ≤ 1/2` with `c ρ³ ≤ 1`: on the support `τ ≤ 2ρ` of the
cutoff, `c τ³ ≤ 8` and `c² τ⁶ ≤ 64` (the polynomial is the combination `1, bρ², a, a²/2` of the scaled cutoffs `χ_m(τ/ρ)`, `a = π² c ρ³/36`). -/
theorem hhatModelAmp_symbol (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ {c b ρ : ℝ}, 0 < c → 0 < ρ → 2 * ρ ≤ 1 → c * ρ ^ 3 ≤ 1 →
    EdgeAmpSymbol n (A * (1 + |b|)) (hhatModelAmp c b ρ) := by
  have hz0 : ∀ t : ℝ, 2 ≤ |t| → hhatPsi0 t = 0 := fun t ht => hhatPsi0_zero ht
  obtain ⟨B0, hB00, hB0⟩ := cutoff_scaled_symbol hhatPsi0_contDiff hz0 n
  obtain ⟨B2, hB20, hB2⟩ := cutoff_scaled_symbol (hhatChi_contDiff 2) (fun t ht => hhatChi_zero 2 ht) n
  obtain ⟨B3, hB30, hB3⟩ := cutoff_scaled_symbol (hhatChi_contDiff 3) (fun t ht => hhatChi_zero 3 ht) n
  obtain ⟨B6, hB60, hB6⟩ := cutoff_scaled_symbol (hhatChi_contDiff 6) (fun t ht => hhatChi_zero 6 ht) n
  let K5 : ℕ → ℝ := fun k => 2 * ((k.factorial : ℝ) * 2 ^ k)
  have hK50 : ∀ k, 0 ≤ K5 k := fun k => by positivity
  let Bs : ℕ → ℝ := fun k => B0 k + B2 k + B3 k + B6 k
  have hBs0 : ∀ k, 0 ≤ Bs k := fun k => by have := hB00 k; have := hB20 k; have := hB30 k; have := hB60 k; simp only [Bs]; linarith
  refine ⟨256 * ∑ k ∈ range (n + 1), edgeKmul K5 Bs k, ?_, fun {c b ρ} hc hρ hρ1 hcρ => ?_⟩
  · have : 0 ≤ ∑ k ∈ range (n + 1), edgeKmul K5 Bs k :=
      Finset.sum_nonneg fun k _ => edgeKmul_nonneg hK50 hBs0 k
    positivity
  set D : ℝ := 1 + |b| with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith only [abs_nonneg b]
  have hD0 : 0 ≤ D := by linarith only [hD1]
  set a : ℝ := π ^ 2 / 36 * c * ρ ^ 3 with ha
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := by
    have : π ^ 2 / 36 ≤ 1 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
    have h2 : π ^ 2 / 36 * (c * ρ ^ 3) ≤ 1 * 1 :=
      mul_le_mul this hcρ (by positivity) zero_le_one
    rw [ha]; linarith only [h2, mul_assoc (π ^ 2 / 36) c (ρ ^ 3)]
  -- the polynomial as a combination of scaled cutoffs
  set S : ℝ → ℂ := fun t =>
    (1 : ℂ) * ((hhatPsi0 (t / ρ) : ℝ) : ℂ) + ((b * ρ ^ 2 : ℝ) : ℂ) * ((hhatChi 2 (t / ρ) : ℝ) : ℂ) +
      (-(Complex.I * (a : ℂ))) * ((hhatChi 3 (t / ρ) : ℝ) : ℂ) + (-((a ^ 2 / 2 : ℝ) : ℂ)) * ((hhatChi 6 (t / ρ) : ℝ) : ℂ) with hS
  have hfun : hhatModelAmp c b ρ = fun t => regSqrt (1 / c) t * S t := by
    funext t
    have hρ0 : ρ ≠ 0 := hρ.ne'
    unfold hhatModelAmp hhatPoly
    simp only [hS, hhatChi]
    have h3 : π ^ 2 / 36 * c * t ^ 3 = a * (t / ρ) ^ 3 := by rw [ha]; field_simp
    have h2 : b * t ^ 2 = b * ρ ^ 2 * (t / ρ) ^ 2 := by field_simp
    rw [h3, h2]
    push_cast
    ring
  have es : EdgeSymC n (fun τ => if τ ≤ 1 then (1 : ℝ) else 0) (fun k => D * Bs k) S := by
    have hc1 := (hB0 hρ hρ1).const_mul (1 : ℂ)
    have hc2 := (hB2 hρ hρ1).const_mul ((b * ρ ^ 2 : ℝ) : ℂ)
    have hc3 := (hB3 hρ hρ1).const_mul (-(Complex.I * (a : ℂ)))
    have hc4 := (hB6 hρ hρ1).const_mul (-((a ^ 2 / 2 : ℝ) : ℂ))
    have hall := ((hc1.add hc2).add hc3).add hc4
    have hw1 : ∀ τ : ℝ, 0 < τ → 0 ≤ (if τ ≤ 1 then (1 : ℝ) else 0) := fun τ _ => by split_ifs <;> norm_num
    refine hall.mono_K hw1 (fun k => ?_) (fun k => mul_nonneg hD0 (hBs0 k))
    have n1 : ‖(1 : ℂ)‖ ≤ D := by rw [norm_one]; exact hD1
    have n2 : ‖((b * ρ ^ 2 : ℝ) : ℂ)‖ ≤ D := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ ^ 2), hD]
      have : ρ ^ 2 ≤ 1 := by nlinarith only [hρ, hρ1]
      nlinarith only [abs_nonneg b, this, mul_le_mul_of_nonneg_left this (abs_nonneg b)]
    have n3 : ‖-(Complex.I * (a : ℂ))‖ ≤ D := by
      rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ha0]
      linarith only [ha1, hD1]
    have n4 : ‖-((a ^ 2 / 2 : ℝ) : ℂ)‖ ≤ D := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      nlinarith only [ha1, ha0, hD1]
    simp only [Bs]
    nlinarith only [mul_le_mul_of_nonneg_right n1 (hB00 k), mul_le_mul_of_nonneg_right n2 (hB20 k),
      mul_le_mul_of_nonneg_right n3 (hB30 k), mul_le_mul_of_nonneg_right n4 (hB60 k)]
  have e2 : EdgeSymC n (fun τ => τ ^ (-(1 / 2 : ℝ))) K5 (regSqrt (1 / c)) :=
    { cd := (regSqrt_contDiffOn (1 / c)).of_le (by exact_mod_cast le_top)
      K_nonneg := hK50
      bound := fun k hk τ hτ => by
        have := regSqrt_symbol (1 / c) k hτ
        simpa [K5, mul_assoc] using this }
  have hw1 : ∀ τ : ℝ, 0 < τ → 0 ≤ (if τ ≤ 1 then (1 : ℝ) else 0) := fun τ _ => by split_ifs <;> norm_num
  have hw2 : ∀ τ : ℝ, 0 < τ → 0 ≤ τ ^ (-(1 / 2 : ℝ)) := fun τ hτ => Real.rpow_nonneg hτ.le _
  have m := e2.mul es hw2 hw1
  have hfin := m.toAmp (A₀ := 256) (fun τ hτ => mul_nonneg (hw2 τ hτ) (hw1 τ hτ))
    (fun τ hτ => by
      by_cases h1 : τ ≤ 1
      · simp only [h1, ite_true, mul_one]
        have h2 : (1 + τ) ^ (-2 : ℤ) ≥ 1 / 4 := by
          rw [zpow_neg, zpow_ofNat, ge_iff_le, one_div]
          exact inv_anti₀ (by positivity) (by nlinarith only [h1, hτ])
        have hp := Real.rpow_nonneg hτ.le (-(1 / 2 : ℝ))
        nlinarith only [mul_le_mul_of_nonneg_left h2 hp, hp]
      · simp only [h1, ite_false, mul_zero]
        positivity)
  have hsum : ∑ k ∈ range (n + 1), edgeKmul K5 (fun j => D * Bs j) k = D * ∑ k ∈ range (n + 1), edgeKmul K5 Bs k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => edgeKmul_const_mul K5 Bs D k
  rw [hfun]
  have hfin' : EdgeAmpSymbol n (256 * ∑ k ∈ range (n + 1), edgeKmul K5 (fun j => D * Bs j) k) (fun t => regSqrt (1 / c) t * S t) := hfin
  rw [hsum] at hfin'
  have hA : 256 * (D * ∑ k ∈ range (n + 1), edgeKmul K5 Bs k) = 256 * (∑ k ∈ range (n + 1), edgeKmul K5 Bs k) * D := by ring
  rw [hA] at hfin'
  exact hfin'

/-- info: 'FormalResearch.SignUncertainty.hhatModelAmp_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatModelAmp_symbol

end FormalResearch.SignUncertainty
