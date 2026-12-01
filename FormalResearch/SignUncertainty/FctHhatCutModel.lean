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
`hhatModelAmp_symbol`: `G_ρ` lies in the shoulder amplitude class with constant `A (1+|b|)(1+c²)`, uniformly in `ρ` (`EdgeSymC` calculus).

Class: proved.
-/

@[expose] public section

open Set Finset Filter Topology
open scoped Real ContDiff Nat
open FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- Every derivative of `ψ₀` is bounded (compact support of the derivatives). -/
lemma hhatPsi0_deriv_bound : ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧ ∀ (k : ℕ) (t : ℝ), |iteratedDeriv k hhatPsi0 t| ≤ B k := by
  have hcont : ∀ r : ℕ, Continuous (iteratedDeriv r hhatPsi0) := fun r => by
    rw [iteratedDeriv_eq_iterate]; exact (hhatPsi0_contDiff.iterate_deriv r).continuous
  have hb : ∀ r : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, |iteratedDeriv r hhatPsi0 s| ≤ K := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact ⟨1, zero_le_one, fun s => by simpa using hhatPsi0_abs_le s⟩
    · obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn (hcont r).continuousOn
      refine ⟨max K 0, le_max_right _ _, fun s => ?_⟩
      by_cases hs : s ∈ Icc (-2 : ℝ) 2
      · exact (hK s hs).trans (le_max_left _ _)
      · have h2 : 2 < |s| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
          rcases hs with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h
        have hev : hhatPsi0 =ᶠ[nhds s] fun _ => (0 : ℝ) := by
          rcases lt_abs.mp h2 with h | h
          · exact Filter.eventually_of_mem (Ioi_mem_nhds h) fun y hy => hhatPsi0_zero (by rw [abs_of_pos (by linarith [mem_Ioi.mp hy])]; exact (mem_Ioi.mp hy).le)
          · exact Filter.eventually_of_mem (Iio_mem_nhds (by linarith : s < -2)) fun y hy => hhatPsi0_zero (by rw [abs_of_neg (by linarith [mem_Iio.mp hy])]; linarith [mem_Iio.mp hy])
        rw [hev.iteratedDeriv_eq]
        obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
        rw [iteratedDeriv_succ']; simp
  choose K hK0 hK using hb
  exact ⟨K, hK0, fun k t => hK k t⟩

/-- The scaled cutoff `ψ₀(τ/ρ)` is an edge symbol of weight `1_{τ ≤ 1}`, uniformly in `0 < ρ ≤ 1/2`. -/
lemma hhatPsi0_scaled_symbol (n : ℕ) : ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧ ∀ {ρ : ℝ}, 0 < ρ → 2 * ρ ≤ 1 →
    EdgeSymC n (fun τ => if τ ≤ 1 then 1 else 0) B (fun x : ℝ => ((hhatPsi0 (x / ρ) : ℝ) : ℂ)) := by
  obtain ⟨B, hB0, hB⟩ := hhatPsi0_deriv_bound
  refine ⟨fun k => 2 ^ k * B k, fun k => mul_nonneg (by positivity) (hB0 k), fun {ρ} hρ hρ1 => ?_⟩
  have hcd : ContDiff ℝ ∞ (fun x : ℝ => hhatPsi0 (x / ρ)) := hhatPsi0_contDiff.comp (contDiff_id.div_const ρ)
  have hcdC : ContDiffOn ℝ ∞ (fun x : ℝ => hhatPsi0 (x / ρ)) (Ioi 0) := hcd.contDiffOn
  refine ⟨(Complex.ofRealCLM.contDiff.comp_contDiffOn hcdC).of_le (by exact_mod_cast le_top), fun k => mul_nonneg (by positivity) (hB0 k), ?_⟩
  refine farAmp_ofReal_edge_bounds isOpen_Ioi (n := n) (g := fun x : ℝ => hhatPsi0 (x / ρ)) (w := fun τ => if τ ≤ 1 then 1 else 0)
    (C := fun k => 2 ^ k * B k) hcdC ?_
  intro k _ τ hτ
  have hτ0 : 0 < τ := hτ
  have e : iteratedDeriv k (fun x : ℝ => hhatPsi0 (x / ρ)) τ = (ρ⁻¹) ^ k * iteratedDeriv k hhatPsi0 (ρ⁻¹ * τ) := by
    have := congrFun (iteratedDeriv_comp_const_mul (n := k) (f := hhatPsi0)
      (hhatPsi0_contDiff.of_le (by exact_mod_cast le_top)) ρ⁻¹) τ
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
        calc (ρ⁻¹) ^ k * |iteratedDeriv k hhatPsi0 (ρ⁻¹ * τ)| ≤ (2 ^ k * edgeW τ ^ (-(k : ℤ))) * B k :=
              mul_le_mul hsk (hB k _) (abs_nonneg _) (by positivity)
          _ = 2 ^ k * B k * edgeW τ ^ (-(k : ℤ)) := by ring
      · have hge : 2 < ρ⁻¹ * τ := by
          rw [lt_inv_mul_iff₀ hρ]; linarith [not_le.mp hs]
        have hev : hhatPsi0 =ᶠ[nhds (ρ⁻¹ * τ)] fun _ => (0 : ℝ) := by
          refine Filter.eventually_of_mem (Ioi_mem_nhds hge) fun y hy => hhatPsi0_zero ?_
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
    have hev : (fun x : ℝ => hhatPsi0 (x / ρ)) =ᶠ[nhds τ] fun _ => (0 : ℝ) := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds h1') fun y hy => hhatPsi0_zero ?_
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

/-- **`G_ρ` is a shoulder amplitude**, with constant `A (1+|b|)(1+c²)`, uniformly in `0 < ρ ≤ 1/2`. -/
theorem hhatModelAmp_symbol (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ {c b ρ : ℝ}, 0 < c → 0 < ρ → 2 * ρ ≤ 1 →
    EdgeAmpSymbol n (A * ((1 + |b|) * (1 + c ^ 2))) (hhatModelAmp c b ρ) := by
  obtain ⟨B1, hB10, hB1⟩ := hhatPsi0_scaled_symbol n
  let K5 : ℕ → ℝ := fun k => 2 * ((k.factorial : ℝ) * 2 ^ k)
  have hK50 : ∀ k, 0 ≤ K5 k := fun k => by positivity
  let Kp : ℕ → ℝ := fun k => (0 : ℕ).descFactorial k + (2 : ℕ).descFactorial k + (3 : ℕ).descFactorial k + (6 : ℕ).descFactorial k
  have hKp0 : ∀ k, 0 ≤ Kp k := fun k => by positivity
  let Kb : ℕ → ℝ := edgeKmul B1 K5
  have hKb0 : ∀ k, 0 ≤ Kb k := edgeKmul_nonneg hB10 hK50
  refine ⟨256 * ∑ k ∈ range (n + 1), edgeKmul Kb Kp k, ?_, fun {c b ρ} hc hρ hρ1 => ?_⟩
  · have : 0 ≤ ∑ k ∈ range (n + 1), edgeKmul Kb Kp k :=
      Finset.sum_nonneg fun k _ => edgeKmul_nonneg hKb0 hKp0 k
    positivity
  set D : ℝ := (1 + |b|) * (1 + c ^ 2) with hD
  have hD1 : 1 ≤ D := by
    have : 1 ≤ 1 + |b| := by linarith only [abs_nonneg b]
    have h2 : 1 ≤ 1 + c ^ 2 := by nlinarith only [sq_nonneg c]
    rw [hD]; nlinarith only [this, h2]
  have hD0 : 0 ≤ D := by linarith only [hD1]
  -- the polynomial
  have hpoly : hhatPoly c b = fun t : ℝ => (1 : ℂ) * (t : ℂ) ^ 0 + (b : ℂ) * (t : ℂ) ^ 2 +
      (-(Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ))) * (t : ℂ) ^ 3 + (-(((π ^ 4 / 2592 * c ^ 2 : ℝ)) : ℂ)) * (t : ℂ) ^ 6 := by
    funext t; unfold hhatPoly; push_cast; ring
  have hw6 : ∀ m ≤ 6, ∀ τ : ℝ, 0 < τ → (1 + τ) ^ m ≤ (1 + τ) ^ 6 := fun m hm τ hτ =>
    pow_le_pow_right₀ (by linarith) hm
  have q : ∀ (m : ℕ), m ≤ 6 → ∀ a : ℂ, EdgeSymC n (fun τ => (1 + τ) ^ 6) (fun k => ‖a‖ * (m.descFactorial k : ℝ))
      (fun t : ℝ => a * (t : ℂ) ^ m) := fun m hm a =>
    ((edgeSymC_pow n m).const_mul a).mono_weight (fun τ hτ => hw6 m hm τ hτ)
  have e3 := (((q 0 (by norm_num) 1).add (q 2 (by norm_num) (b : ℂ))).add
    (q 3 (by norm_num) (-(Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ))))).add (q 6 (by norm_num) (-(((π ^ 4 / 2592 * c ^ 2 : ℝ)) : ℂ)))
  have hw3 : ∀ τ : ℝ, 0 < τ → 0 ≤ (1 + τ) ^ 6 := fun τ hτ => by positivity
  have e3' : EdgeSymC n (fun τ => (1 + τ) ^ 6) (fun k => D * Kp k) (hhatPoly c b) := by
    rw [hpoly]
    refine e3.mono_K hw3 (fun k => ?_) (fun k => mul_nonneg hD0 (hKp0 k))
    have hπ : π ^ 2 / 36 ≤ 1 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
    have hπ4 : π ^ 4 / 2592 ≤ 1 := by
      have : π ^ 4 ≤ 4 ^ 4 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 4
      nlinarith only [this]
    have n1 : ‖(1 : ℂ)‖ ≤ D := by rw [norm_one]; exact hD1
    have n2 : ‖(b : ℂ)‖ ≤ D := by
      rw [Complex.norm_real, Real.norm_eq_abs, hD]; nlinarith only [abs_nonneg b, sq_nonneg c]
    have n3 : ‖-(Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ))‖ ≤ D := by
      rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hD]
      nlinarith only [hπ, hc, sq_nonneg (c - 1), abs_nonneg b, sq_nonneg c, mul_nonneg (abs_nonneg b) (sq_nonneg c),
        mul_nonneg (abs_nonneg b) hc.le]
    have n6 : ‖-(((π ^ 4 / 2592 * c ^ 2 : ℝ)) : ℂ)‖ ≤ D := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), hD]
      nlinarith only [hπ4, sq_nonneg c, abs_nonneg b, mul_nonneg (abs_nonneg b) (sq_nonneg c)]
    have hd : ∀ m : ℕ, (0 : ℝ) ≤ (m.descFactorial k : ℝ) := fun m => Nat.cast_nonneg _
    simp only [Kp]
    nlinarith only [mul_le_mul_of_nonneg_right n1 (hd 0), mul_le_mul_of_nonneg_right n2 (hd 2),
      mul_le_mul_of_nonneg_right n3 (hd 3), mul_le_mul_of_nonneg_right n6 (hd 6)]
  -- the product
  have e1 := hB1 hρ hρ1
  have e2 : EdgeSymC n (fun τ => τ ^ (-(1 / 2 : ℝ))) K5 (regSqrt (1 / c)) :=
    { cd := (regSqrt_contDiffOn (1 / c)).of_le (by exact_mod_cast le_top)
      K_nonneg := hK50
      bound := fun k hk τ hτ => by
        have := regSqrt_symbol (1 / c) k hτ
        simpa [K5, mul_assoc] using this }
  have hw1 : ∀ τ : ℝ, 0 < τ → 0 ≤ (if τ ≤ 1 then (1 : ℝ) else 0) := fun τ _ => by split_ifs <;> norm_num
  have hw2 : ∀ τ : ℝ, 0 < τ → 0 ≤ τ ^ (-(1 / 2 : ℝ)) := fun τ hτ => Real.rpow_nonneg hτ.le _
  have m12 := e1.mul e2 hw1 hw2
  have m := m12.mul e3' (fun τ hτ => mul_nonneg (hw1 τ hτ) (hw2 τ hτ)) hw3
  have hfin := m.toAmp (A₀ := 256)
    (fun τ hτ => mul_nonneg (mul_nonneg (hw1 τ hτ) (hw2 τ hτ)) (hw3 τ hτ))
    (fun τ hτ => by
      by_cases h1 : τ ≤ 1
      · simp only [h1, ite_true, one_mul]
        have h6 : (1 + τ) ^ 6 ≤ 64 := by
          have : (1 + τ) ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
          linarith only [this]
        have h2 : (1 + τ) ^ (-2 : ℤ) ≥ 1 / 4 := by
          rw [zpow_neg, zpow_ofNat, ge_iff_le, one_div]
          exact inv_anti₀ (by positivity) (by nlinarith only [h1, hτ])
        have hp := Real.rpow_nonneg hτ.le (-(1 / 2 : ℝ))
        nlinarith only [mul_le_mul_of_nonneg_left h6 hp, mul_le_mul_of_nonneg_left h2 hp, hp]
      · simp only [h1, ite_false, zero_mul]
        positivity)
  have hsum : ∑ k ∈ range (n + 1), edgeKmul Kb (fun j => D * Kp j) k = D * ∑ k ∈ range (n + 1), edgeKmul Kb Kp k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => edgeKmul_const_mul Kb Kp D k
  have hfin' : EdgeAmpSymbol n (256 * ∑ k ∈ range (n + 1), edgeKmul Kb (fun j => D * Kp j) k) (hhatModelAmp c b ρ) := hfin
  rw [hsum] at hfin'
  have hA : 256 * (D * ∑ k ∈ range (n + 1), edgeKmul Kb Kp k) = 256 * (∑ k ∈ range (n + 1), edgeKmul Kb Kp k) * D := by ring
  rw [hA] at hfin'
  exact hfin'

/-- info: 'FormalResearch.SignUncertainty.hhatModelAmp_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatModelAmp_symbol

end FormalResearch.SignUncertainty
