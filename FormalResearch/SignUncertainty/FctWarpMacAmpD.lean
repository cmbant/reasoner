/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarAmp
public import FormalResearch.SignUncertainty.FctWarpMacAmpC

/-!
# Macroscopic band `fct:warp-asymp` (3): the complex amplitude factor `1 - L₁ φ_kill/m` near the saddle

`pkM_sharp`: `‖∂^k (φ_kill(iτ; a)/m(τ))‖ ≤ K_k τ⁶ a^{-8} edgeW^{-k}` on `(0, 1]` (the factor `min(1, (τ/a)^8)` of `φ_kill` is kept,
whereas `farAmp_pkM_bounds` only keeps `a^{-2}`).  With `a = c^{-1/12}`, `a^{-8} = c^{2/3}` and `|L₁| ≲ c^{-2/3}`:
the factor `ζ_L = 1 - L₁ φ_kill/m` has `‖∂^k ζ_L(t)‖ ≲ t⁶ t^{-k}` (`k ≥ 1`), i.e. relative variation `s⁶` across the saddle window.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- **Sharp bound for `φ_kill/m`**: `‖∂^k (φ_kill(iτ; a)/m(τ))‖ ≤ K_k τ⁶ a^{-8} edgeW^{-k}` for `0 < a ≤ 1`, `0 < τ ≤ 1`, `k ≤ n`. -/
lemma pkM_sharp (n : ℕ) : ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧ ∀ {a : ℝ}, 0 < a → a ≤ 1 →
    ContDiffOn ℝ n (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I) / (uctM t : ℂ)) (Ioi 0) ∧
    ∀ k ≤ n, ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ‖iteratedDeriv k (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I) / (uctM t : ℂ)) τ‖ ≤
        K k * (τ ^ 6 * (a ^ 8)⁻¹) * edgeW τ ^ (-(k : ℤ)) := by
  obtain ⟨Cpk, hCpk0, hCpk⟩ := farAmp_phiKill_edge_bounds
  obtain ⟨Km, hmInv⟩ := FctSym.mInv_symW_all
  obtain ⟨U, hU, hIU, hcdU⟩ := hmInv.smooth
  have hmInv_cd : ContDiffOn ℝ ∞ (fun t : ℝ => (uctM t)⁻¹) (Ioi 0) := hcdU.mono hIU
  refine ⟨fun k => ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * Cpk j * Km (k - j),
    fun k => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCpk0 j)) (hmInv.K_nonneg _), ?_⟩
  intro a ha ha1
  have hS : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hS0 : ∀ τ ∈ Ioi (0 : ℝ), τ ≠ 0 := fun τ hτ => (mem_Ioi.mp hτ).ne'
  have h1 : ContDiffOn ℝ n (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I)) (Ioi 0) :=
    ((FctSym.contDiff_phiKill_imag ha).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)).mono (subset_univ _)
  have h2 : ContDiffOn ℝ n (fun t : ℝ => (((uctM t)⁻¹ : ℝ) : ℂ)) (Ioi 0) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hmInv_cd).of_le (WithTop.coe_le_coe.mpr le_top)
  have heq : (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I) / (uctM t : ℂ)) =
      fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I) * (((uctM t)⁻¹ : ℝ) : ℂ) := by
    ext t; rw [Complex.ofReal_inv, div_eq_mul_inv]
  rw [heq]
  refine ⟨h1.mul h2, ?_⟩
  intro k hk τ hτ hτ1
  have hmInv_C_bd : ∀ j ≤ n, ∀ t ∈ Ioi (0 : ℝ),
      ‖iteratedDeriv j (fun s : ℝ => (((uctM s)⁻¹ : ℝ) : ℂ)) t‖ ≤ Km j * wA t * edgeW t ^ (-(j : ℤ)) := by
    refine farAmp_ofReal_edge_bounds hS hmInv_cd ?_
    intro j _ t ht
    have hb := hmInv.bound j t ht
    have hτ_inv : (t ^ j)⁻¹ ≤ edgeW t ^ (-(j : ℤ)) := by
      have h1 := abs_inv_le_edgeW_inv (mem_Ioi.mp ht).ne' j
      rwa [zpow_neg, zpow_natCast, abs_of_pos (mem_Ioi.mp ht)] at h1
    exact hb.trans (mul_le_mul_of_nonneg_left hτ_inv (mul_nonneg (hmInv.K_nonneg j) (hmInv.w_nonneg t ht)))
  have hmul := iteratedDeriv_mul_edgeW hS hS0 h1 h2
    (fun t _ => le_min zero_le_one (by positivity))
    (fun t ht => hmInv.w_nonneg t ht) (fun j _ => hCpk0 j) (fun j _ => hmInv.K_nonneg j)
    (fun j _ t ht => hCpk ha (mem_Ioi.mp ht) j) hmInv_C_bd k hk τ hτ
  refine hmul.trans ?_
  have hw : min 1 ((τ / a) ^ 8) * wA τ ≤ τ ^ 6 * (a ^ 8)⁻¹ := by
    unfold wA
    have hτ0 : 0 < τ := mem_Ioi.mp hτ
    have hmax : max 1 ((τ ^ 2)⁻¹) = (τ ^ 2)⁻¹ := max_eq_right ((one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hτ0.le hτ1))
    rw [hmax]
    calc min 1 ((τ / a) ^ 8) * (τ ^ 2)⁻¹ ≤ (τ / a) ^ 8 * (τ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = τ ^ 6 * (a ^ 8)⁻¹ := by field_simp
  have hedge : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos (hS0 τ hτ)).le _
  have hsum0 : 0 ≤ ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * Cpk j * Km (k - j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCpk0 j)) (hmInv.K_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hsum0) hedge

/-- info: 'FormalResearch.SignUncertainty.pkM_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pkM_sharp

/-- `ζ_L - 1 = -L₁ φ_kill(iτ; c^{-1/12})/m(τ)`: the complex amplitude factor `1 - L₁ φ_kill/m` minus `1`. -/
noncomputable def zetaM (c L1 t : ℝ) : ℂ :=
  -((L1 : ℂ) * (FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((t : ℂ) * Complex.I) / (uctM t : ℂ)))

lemma zetaM_eq (c L1 t : ℝ) :
    (1 : ℂ) - (L1 : ℂ) * FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((t : ℂ) * Complex.I) / (uctM t : ℂ) =
      1 + zetaM c L1 t := by
  unfold zetaM; ring

/-- **Relative variation of `1 - L₁ φ_kill/m` across the saddle window** (see the module docstring). -/
theorem zetaM_dev : ∃ (A : ℕ → ℝ) (c₀ : ℝ), (∀ j, 0 ≤ A j) ∧ 1 ≤ c₀ ∧
    ∀ {c L1 KL s : ℝ}, c₀ ≤ c → 0 ≤ KL → |L1| ≤ KL * c ^ (-(2 / 3 : ℝ)) → 0 < s → s ≤ 1 / 10 →
      ContDiffOn ℝ ∞ (zetaM c L1) (Ioo 0 (1 / 4)) ∧
      ∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4),
        ‖iteratedDeriv j (zetaM c L1) t‖ ≤ KL * s ^ 6 * A j * (s ^ j)⁻¹ := by
  choose K hK0 hK using fun n => pkM_sharp n
  obtain ⟨Km, hmInv⟩ := FctSym.mInv_symW_all
  refine ⟨fun j => K j j * (5 / 4) ^ 6 * (4 / 3) ^ j, 1, fun j => by have := hK0 j j; positivity, le_rfl, ?_⟩
  intro c L1 KL s hc hKL hL1 hs hs10
  have hc0 : 0 < c := by linarith only [hc]
  have hc1 : 1 ≤ c := hc
  set a : ℝ := c ^ (-(1 / 12 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hc0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have ha8 : (a ^ 8)⁻¹ = c ^ (2 / 3 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg hc0.le]
    congr 1; norm_num
  have hmInv_cd : ContDiffOn ℝ ∞ (fun t : ℝ => (uctM t)⁻¹) (Ioi 0) := by
    obtain ⟨U, hU, hIU, hcdU⟩ := hmInv.smooth
    exact hcdU.mono hIU
  have h1 : ContDiffOn ℝ ∞ (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I)) (Ioi 0) :=
    (FctSym.contDiff_phiKill_imag ha0).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun t : ℝ => (((uctM t)⁻¹ : ℝ) : ℂ)) (Ioi 0) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hmInv_cd
  have hDeq : (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I) / (uctM t : ℂ)) =
      fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I) * (((uctM t)⁻¹ : ℝ) : ℂ) := by
    ext t; rw [Complex.ofReal_inv, div_eq_mul_inv]
  have hDcd : ContDiffOn ℝ ∞ (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I) / (uctM t : ℂ)) (Ioi 0) := by
    rw [hDeq]; exact h1.mul h2
  have hzeq : zetaM c L1 = fun t : ℝ => -((L1 : ℂ) * (FctPhiKill.phiKill a ((t : ℂ) * Complex.I) / (uctM t : ℂ))) := rfl
  refine ⟨?_, fun j t ht => ?_⟩
  · rw [hzeq]
    exact ((contDiffOn_const.mul (hDcd.mono (fun x (hx : x ∈ Ioo (0 : ℝ) (1 / 4)) => hx.1))).neg)
  · have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : t ≤ 1 := by linarith [ht.2]
    have hDat : ContDiffAt ℝ j (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I) / (uctM t : ℂ)) t :=
      (hDcd.contDiffAt (isOpen_Ioi.mem_nhds ht0)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hit : iteratedDeriv j (zetaM c L1) t = -((L1 : ℂ) * iteratedDeriv j
        (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I) / (uctM t : ℂ)) t) := by
      rw [hzeq, iteratedDeriv_fun_neg, iteratedDeriv_const_mul_field]
    rw [hit, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb := (hK j ha0 ha1).2 j le_rfl t ht0 ht1
    have hedge : edgeW t = t := by
      refine le_antisymm ((edgeW_le_abs t).trans (le_of_eq (abs_of_pos ht0))) (edgeW_ge_r ht1 (by rw [abs_of_pos ht0]))
    rw [hedge, zpow_neg, zpow_natCast, ha8] at hb
    have hKj := hK0 j j
    have ht6 : t ^ 6 ≤ (5 / 4) ^ 6 * s ^ 6 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ ht0.le (by linarith [ht.2]) 6
    have hts : 0 < 3 * s / 4 := by positivity
    have hinv : (t ^ j)⁻¹ ≤ (4 / 3) ^ j * (s ^ j)⁻¹ := by
      have h1 : ((3 * s / 4) ^ j)⁻¹ = (4 / 3) ^ j * (s ^ j)⁻¹ := by
        rw [div_pow, mul_pow, div_pow]; field_simp
      rw [← h1]
      exact inv_anti₀ (pow_pos hts _) (pow_le_pow_left₀ hts.le ht.1 j)
    have hcc : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc0]; simp
    have hL1' : |L1| * c ^ (2 / 3 : ℝ) ≤ KL := by
      calc |L1| * c ^ (2 / 3 : ℝ) ≤ (KL * c ^ (-(2 / 3 : ℝ))) * c ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hL1 (by positivity)
        _ = KL := by rw [mul_assoc, hcc, mul_one]
    have hcpos : 0 ≤ c ^ (2 / 3 : ℝ) := by positivity
    calc |L1| * ‖iteratedDeriv j (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I) / (uctM t : ℂ)) t‖
        ≤ |L1| * (K j j * (t ^ 6 * c ^ (2 / 3 : ℝ)) * (t ^ j)⁻¹) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = (|L1| * c ^ (2 / 3 : ℝ)) * (K j j * t ^ 6 * (t ^ j)⁻¹) := by ring
      _ ≤ KL * (K j j * ((5 / 4) ^ 6 * s ^ 6) * ((4 / 3) ^ j * (s ^ j)⁻¹)) :=
          mul_le_mul hL1' (mul_le_mul (mul_le_mul_of_nonneg_left ht6 hKj) hinv
            (inv_nonneg.mpr (pow_nonneg ht0.le j)) (by positivity)) (by positivity) hKL
      _ = KL * s ^ 6 * (K j j * (5 / 4) ^ 6 * (4 / 3) ^ j) * (s ^ j)⁻¹ := by ring

/-- info: 'FormalResearch.SignUncertainty.zetaM_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zetaM_dev

end FormalResearch.SignUncertainty
