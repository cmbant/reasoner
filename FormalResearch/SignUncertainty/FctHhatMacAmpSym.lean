/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatMacAmp

/-!
# Symbol bound of the macroscopic-band amplitude of `ĥ` (`fct:edge-ibp` (2), `fct:hhat-mac`)

`hhat_size_conditions`: the size conditions of the compensator estimates (`c^{-1/4} ≤ τ_D`, `K₄ c^{-1/2} ≤ 1`, `|α| ≤ 2 c^{-1/2}`) for `c` large,
from the zero-solve size `|α| ≤ C c^{-2/3}`.  `hhatMacAmp_symbol_ce`: **`EdgeAmpSymbol n A (hhatMacAmp ..)` for every `n`**, with `A`, `c₀` depending only on `n`
and the CE datum, for the CE zero pair `h : FctWarpSolveStmtK .ce K4`.
Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- `(1 + t)^4 e^{-πt} ≤ 16` for `t ≥ 0`. -/
lemma poly4_exp_le {t : ℝ} (ht : 0 ≤ t) : (1 + t) ^ 4 * Real.exp (-(π * t)) ≤ 16 := by
  have h1 : 1 + t ≤ 2 * Real.exp (t / 2) := by
    have := Real.add_one_le_exp (t / 2)
    linarith
  have h2 : (1 + t) ^ 4 ≤ 16 * Real.exp (2 * t) := by
    have h3 : (1 + t) ^ 4 ≤ (2 * Real.exp (t / 2)) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
    calc (1 + t) ^ 4 ≤ (2 * Real.exp (t / 2)) ^ 4 := h3
      _ = 16 * Real.exp (2 * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
  have h4 : Real.exp (2 * t) * Real.exp (-(π * t)) ≤ 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    nlinarith [Real.pi_gt_three]
  calc (1 + t) ^ 4 * Real.exp (-(π * t)) ≤ 16 * Real.exp (2 * t) * Real.exp (-(π * t)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 16 * (Real.exp (2 * t) * Real.exp (-(π * t))) := by ring
    _ ≤ 16 * 1 := by gcongr
    _ = 16 := by norm_num

/-- The size conditions of the compensator estimates for the zero-solve value `α`, for `c` large. -/
lemma hhat_size_conditions (kind : StripKernelChoice) {K4 : ℝ} (hK4 : 1 ≤ K4) (Cz : ℝ) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ {c α : ℝ}, c₀ ≤ c → |α| ≤ Cz * c ^ (-(2 / 3 : ℝ)) →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose ∧ K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 ∧
        |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
  have hτD0 : 0 < (fct_comp_D_part1 kind).choose := (fct_comp_D_part1 kind).choose_spec.1
  have hK40 : 0 < K4 := by linarith only [hK4]
  obtain ⟨M1, -, hM1⟩ := FctSym.exists_rpow_neg_le (p := (1 / 4 : ℝ)) (η := (fct_comp_D_part1 kind).choose)
    (by norm_num) hτD0
  obtain ⟨M2, -, hM2⟩ := FctSym.exists_rpow_neg_le (p := (1 / 2 : ℝ)) (η := 1 / K4) (by norm_num) (by positivity)
  obtain ⟨M3, -, hM3⟩ := FctSym.exists_rpow_neg_le (p := (1 / 6 : ℝ)) (η := 1 / (|Cz| + 1)) (by norm_num) (by positivity)
  refine ⟨max 1 (max M1 (max M2 M3)), le_max_left _ _, fun {c α} hc hα => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc1, hM1c, hM2c, hM3c⟩ := hc
  have hc0' : 0 < c := by linarith only [hc1]
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hτ₁2 : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0'.le]; norm_num
  refine ⟨hM1 c hM1c, ?_, ?_⟩
  · have := hM2 c hM2c
    rw [← hτ₁2] at this
    calc K4 * τ₁ ^ 2 ≤ K4 * (1 / K4) := mul_le_mul_of_nonneg_left this hK40.le
      _ = 1 := by field_simp
  · have h1 := hM3 c hM3c
    have e : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0']; norm_num
    have h2 : |Cz| * c ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have : |Cz| * c ^ (-(1 / 6 : ℝ)) ≤ |Cz| * (1 / (|Cz| + 1)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      refine this.trans ?_
      rw [← mul_div_assoc, div_le_one (by positivity)]
      linarith [abs_nonneg Cz]
    have h3 := hα.trans (mul_le_mul_of_nonneg_right (le_abs_self Cz) (Real.rpow_nonneg hc0'.le _))
    rw [e] at h3
    have hp : 0 ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hc0'.le _
    rw [hτ₁2]
    nlinarith only [h3, h2, hp, mul_nonneg hp (sub_nonneg.mpr h2)]

/-- The weight bound for the product of the factor weights. -/
lemma hhat_weight_le {B : ℝ} (hB : 0 ≤ B) {τ : ℝ} (hτ : 0 < τ) :
    B * (2 + τ) * Real.exp (-(π * τ)) * (1 + τ) * τ ^ (-(1 / 2 : ℝ)) ≤
      (32 * B) * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) := by
  have hp : 0 < τ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hτ _
  have h1 : 0 < 1 + τ := by linarith
  have key : (2 + τ) * (1 + τ) ^ 3 * Real.exp (-(π * τ)) ≤ 32 := by
    have h4 := poly4_exp_le hτ.le
    have h5 : (2 + τ) * (1 + τ) ^ 3 ≤ 2 * (1 + τ) ^ 4 := by nlinarith [pow_pos h1 3]
    calc (2 + τ) * (1 + τ) ^ 3 * Real.exp (-(π * τ)) ≤ 2 * (1 + τ) ^ 4 * Real.exp (-(π * τ)) :=
          mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = 2 * ((1 + τ) ^ 4 * Real.exp (-(π * τ))) := by ring
      _ ≤ 2 * 16 := by gcongr
      _ = 32 := by norm_num
  rw [zpow_neg, zpow_ofNat]
  have e : B * (2 + τ) * Real.exp (-(π * τ)) * (1 + τ) * τ ^ (-(1 / 2 : ℝ)) =
      (B * τ ^ (-(1 / 2 : ℝ)) * ((2 + τ) * (1 + τ) ^ 3 * Real.exp (-(π * τ)))) * ((1 + τ) ^ 2)⁻¹ := by
    field_simp
  rw [e]
  have e2 : (32 * B) * (τ ^ (-(1 / 2 : ℝ)) * ((1 + τ) ^ 2)⁻¹) = (B * τ ^ (-(1 / 2 : ℝ)) * 32) * ((1 + τ) ^ 2)⁻¹ := by ring
  rw [e2]
  have : 0 ≤ B * τ ^ (-(1 / 2 : ℝ)) := mul_nonneg hB hp.le
  gcongr

/-- `(1 + t)^4 e^{-(π/2)t} ≤ 256` for `t ≥ 0`. -/
lemma poly4_exp_half_le {t : ℝ} (ht : 0 ≤ t) : (1 + t) ^ 4 * Real.exp (-(π / 2 * t)) ≤ 256 := by
  have h1 : 1 + t ≤ 4 * Real.exp (t / 4) := by
    have := Real.add_one_le_exp (t / 4)
    linarith
  have h2 : (1 + t) ^ 4 ≤ 256 * Real.exp t := by
    have h3 : (1 + t) ^ 4 ≤ (4 * Real.exp (t / 4)) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
    calc (1 + t) ^ 4 ≤ (4 * Real.exp (t / 4)) ^ 4 := h3
      _ = 256 * Real.exp t := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
  have h4 : Real.exp t * Real.exp (-(π / 2 * t)) ≤ 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    nlinarith [Real.pi_gt_three]
  calc (1 + t) ^ 4 * Real.exp (-(π / 2 * t)) ≤ 256 * Real.exp t * Real.exp (-(π / 2 * t)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 256 * (Real.exp t * Real.exp (-(π / 2 * t))) := by ring
    _ ≤ 256 * 1 := by gcongr
    _ = 256 := by norm_num

/-- Exponentially weighted bound for the product of the factor weights. -/
lemma hhat_weight_exp_le {B : ℝ} (hB : 0 ≤ B) {τ : ℝ} (hτ : 0 < τ) :
    B * (2 + τ) * Real.exp (-(π * τ)) * (1 + τ) * τ ^ (-(1 / 2 : ℝ)) ≤
      (512 * B) * Real.exp (-(π / 2) * τ) * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) := by
  have hp : 0 < τ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hτ _
  have h1 : 0 < 1 + τ := by linarith
  have hexp_split : Real.exp (-(π * τ)) = Real.exp (-(π / 2) * τ) * Real.exp (-(π / 2 * τ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have key : (2 + τ) * (1 + τ) ^ 3 * Real.exp (-(π / 2 * τ)) ≤ 512 := by
    have h4 := poly4_exp_half_le hτ.le
    have h5 : (2 + τ) * (1 + τ) ^ 3 ≤ 2 * (1 + τ) ^ 4 := by nlinarith [pow_pos h1 3]
    calc (2 + τ) * (1 + τ) ^ 3 * Real.exp (-(π / 2 * τ)) ≤ 2 * (1 + τ) ^ 4 * Real.exp (-(π / 2 * τ)) :=
          mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = 2 * ((1 + τ) ^ 4 * Real.exp (-(π / 2 * τ))) := by ring
      _ ≤ 2 * 256 := by gcongr
      _ = 512 := by norm_num
  rw [hexp_split, zpow_neg, zpow_ofNat]
  have e : B * (2 + τ) * (Real.exp (-(π / 2) * τ) * Real.exp (-(π / 2 * τ))) * (1 + τ) * τ ^ (-(1 / 2 : ℝ)) =
      (B * Real.exp (-(π / 2) * τ) * τ ^ (-(1 / 2 : ℝ)) * ((2 + τ) * (1 + τ) ^ 3 * Real.exp (-(π / 2 * τ)))) *
        ((1 + τ) ^ 2)⁻¹ := by
    field_simp
  rw [e]
  have e2 : (512 * B) * Real.exp (-(π / 2) * τ) * (τ ^ (-(1 / 2 : ℝ)) * ((1 + τ) ^ 2)⁻¹) =
      (B * Real.exp (-(π / 2) * τ) * τ ^ (-(1 / 2 : ℝ)) * 512) * ((1 + τ) ^ 2)⁻¹ := by ring
  rw [e2]
  have : 0 ≤ B * Real.exp (-(π / 2) * τ) * τ ^ (-(1 / 2 : ℝ)) := by positivity
  gcongr

/-- **Exponentially decaying symbol bound of the macroscopic-band amplitude of `ĥ`**, for every order `n`,
uniformly in `c ≥ c₀`, for the CE zero pair: retains the `e^{-(π/2) τ}` decay factor from `cosh⁻²(πτ/2)`. -/
theorem hhatMacAmp_symbol_ce_exp {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) (n : ℕ) :
    ∃ A c₀ : ℝ, 0 ≤ A ∧ 1 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      ContDiffOn ℝ (n : ℕ) (hhatMacAmp K4 c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c)) (Ioi 0) ∧
      ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
        ‖iteratedDeriv k (hhatMacAmp K4 c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c)) τ‖ ≤
          A * Real.exp (-(π / 2) * τ) * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by
  have hD := fctDescent_uncondK .ce hK4 h
  obtain ⟨Mφ, cφ, hMφ, hφ⟩ := fctPhiHat_edge_symbolK .ce hK4 hD
  obtain ⟨B, Dk, hB, hDk0, hexp⟩ := expBinetV_symbol .ce n
  obtain ⟨Cz, cz, hCz⟩ := fctWarpZeroK_of_solve .ce h
  obtain ⟨c1, hc1, hsize⟩ := hhat_size_conditions .ce hK4 Cz
  obtain ⟨Kp, hKp0, hpcd, hpbd⟩ := hhatSqrtProfile_symbol
  let K2 : ℕ → ℝ := fun k => (k.factorial : ℝ) * 8 ^ k * Mφ
  let K3 : ℕ → ℝ := fun k => (k.factorial : ℝ) * 2 ^ k * (8 * Real.exp (π / 2))
  let K5 : ℕ → ℝ := fun k => 2 * ((k.factorial : ℝ) * 2 ^ k)
  have hK20 : ∀ k, 0 ≤ K2 k := fun k => by positivity
  have hK30 : ∀ k, 0 ≤ K3 k := fun k => by positivity
  have hK50 : ∀ k, 0 ≤ K5 k := fun k => by positivity
  let Kfin : ℕ → ℝ := edgeKmul (edgeKmul (edgeKmul (edgeKmul Dk K2) K3) Kp) (fun k => ‖Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ))‖ * K5 k)
  have hKfin0 : ∀ k, 0 ≤ Kfin k := fun k =>
    edgeKmul_nonneg (edgeKmul_nonneg (edgeKmul_nonneg (edgeKmul_nonneg hDk0 hK20) hK30) hKp0)
      (fun k => mul_nonneg (norm_nonneg _) (hK50 k)) k
  refine ⟨(512 * B) * ∑ k ∈ range (n + 1), Kfin k, max (max cφ cz) c1, ?_, le_max_of_le_right hc1, fun {c} hc => ?_⟩
  · have : 0 ≤ ∑ k ∈ range (n + 1), Kfin k := Finset.sum_nonneg fun k _ => hKfin0 k
    positivity
  have hcφ : cφ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hccz : cz ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcc1 : c1 ≤ c := (le_max_right _ _).trans hc
  have hc1' : 1 ≤ c := hc1.trans hcc1
  have hε : kindEps .ce (-1 : ℝ) := by simp [kindEps]
  obtain ⟨hφcd, hφbd⟩ := hφ (-1) c hε hcφ
  obtain ⟨-, hαb⟩ := hCz (-1) c hε hccz
  obtain ⟨hs1, hs2, hs3⟩ := hsize hcc1 hαb
  obtain ⟨hexp_cd, hexp_bd⟩ := hexp (K4 := K4) (c := c) (α := fctWarpAlphaK .ce h (-1) c) hK4 hc1' hs1 hs2 hs3
  have hS : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  -- the five factors
  have e1 : EdgeSymC n (fun _ => B) Dk (fun t : ℝ => Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (t : ℂ)) +
        ((vTotal StripKernelChoice.ce K4 c (fctWarpAlphaK .ce h (-1) c) (c ^ (-(1 / 4 : ℝ))) t : ℝ) : ℂ))) := {
    cd := hexp_cd
    K_nonneg := hDk0
    bound := fun k hk τ hτ => by simpa [mul_assoc] using hexp_bd k hk τ hτ }
  have e2 : EdgeSymC n (fun τ => 2 + τ) K2
      (fun t : ℝ => fctPhiHatAtK StripKernelChoice.ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c)
        (1 - (t : ℂ) * Complex.I)) := {
    cd := hφcd.contDiffOn.of_le (by exact_mod_cast le_top)
    K_nonneg := hK20
    bound := fun k hk τ hτ => by
      have hb := hφbd k τ
      rw [abs_of_pos hτ] at hb
      refine hb.trans ?_
      have h1 : 1 ≤ edgeW τ ^ (-(k : ℤ)) := one_le_edgeW_inv hτ.ne' k
      have h2 : 0 ≤ K2 k * (2 + τ) := mul_nonneg (hK20 k) (by linarith)
      calc (k.factorial : ℝ) * 8 ^ k * Mφ * (2 + τ) = K2 k * (2 + τ) := rfl
        _ ≤ K2 k * (2 + τ) * edgeW τ ^ (-(k : ℤ)) := le_mul_of_one_le_right h2 h1 }
  have e3 : EdgeSymC n (fun τ => Real.exp (-(π * τ))) K3
      (fun t : ℝ => (((Real.cosh (π * t / 2) ^ 2)⁻¹ : ℝ) : ℂ)) := {
    cd := (sechSq_contDiff_infty.contDiffOn).of_le (by exact_mod_cast le_top)
    K_nonneg := hK30
    bound := fun k hk τ hτ => by
      have hb := sechSq_symbol k τ
      rw [abs_of_pos hτ] at hb
      refine hb.trans ?_
      have h1 : 1 ≤ edgeW τ ^ (-(k : ℤ)) := one_le_edgeW_inv hτ.ne' k
      have h2 : 0 ≤ K3 k * Real.exp (-(π * τ)) := mul_nonneg (hK30 k) (Real.exp_pos _).le
      exact le_mul_of_one_le_right h2 h1 }
  have e4 : EdgeSymC n (fun τ => 1 + τ) Kp (fun t : ℝ => ((hhatSqrtProfile t : ℝ) : ℂ)) := {
    cd := (Complex.ofRealCLM.contDiff.comp_contDiffOn hpcd).of_le (by exact_mod_cast le_top)
    K_nonneg := hKp0
    bound := fun k hk τ hτ => by
      refine farAmp_ofReal_edge_bounds hS (n := n) (g := hhatSqrtProfile) (w := fun τ => 1 + τ) (C := Kp) hpcd ?_ k hk τ hτ
      intro k' _ τ' hτ'
      have h1 : 1 ≤ edgeW τ' ^ (-(k' : ℤ)) := one_le_edgeW_inv (mem_Ioi.mp hτ').ne' k'
      have h2 : 0 ≤ Kp k' * (1 + τ') := mul_nonneg (hKp0 k') (by linarith [mem_Ioi.mp hτ'])
      exact (hpbd k' τ' (mem_Ioi.mp hτ')).trans (le_mul_of_one_le_right h2 h1) }
  have e5 : EdgeSymC n (fun τ => τ ^ (-(1 / 2 : ℝ))) (fun k => ‖Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ))‖ * K5 k)
      (fun t : ℝ => Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) * regSqrt (1 / c) t) :=
    EdgeSymC.const_mul
      { cd := (regSqrt_contDiffOn (1 / c)).of_le (by exact_mod_cast le_top)
        K_nonneg := hK50
        bound := fun k hk τ hτ => by
          have := regSqrt_symbol (1 / c) k hτ
          simpa [K5, mul_assoc] using this } _
  have hw1 : ∀ τ : ℝ, 0 < τ → 0 ≤ B := fun _ _ => hB
  have hw2 : ∀ τ : ℝ, 0 < τ → 0 ≤ 2 + τ := fun τ hτ => by linarith
  have hw3 : ∀ τ : ℝ, 0 < τ → 0 ≤ Real.exp (-(π * τ)) := fun τ _ => (Real.exp_pos _).le
  have hw4 : ∀ τ : ℝ, 0 < τ → 0 ≤ 1 + τ := fun τ hτ => by linarith
  have hw5 : ∀ τ : ℝ, 0 < τ → 0 ≤ τ ^ (-(1 / 2 : ℝ)) := fun τ hτ => Real.rpow_nonneg hτ.le _
  have m12 := e1.mul e2 hw1 hw2
  have m123 := m12.mul e3 (fun τ hτ => mul_nonneg (hw1 τ hτ) (hw2 τ hτ)) hw3
  have m1234 := m123.mul e4 (fun τ hτ => mul_nonneg (mul_nonneg (hw1 τ hτ) (hw2 τ hτ)) (hw3 τ hτ)) hw4
  have m := m1234.mul e5 (fun τ hτ => mul_nonneg (mul_nonneg (mul_nonneg (hw1 τ hτ) (hw2 τ hτ)) (hw3 τ hτ)) (hw4 τ hτ)) hw5
  refine ⟨m.cd, fun k hk τ hτ => ?_⟩
  have hmb := m.bound k hk τ hτ
  have hKle : Kfin k ≤ ∑ j ∈ range (n + 1), Kfin j :=
    Finset.single_le_sum (fun j _ => hKfin0 j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hw := hhat_weight_exp_le hB hτ
  have hew0 : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ.ne').le _
  calc ‖iteratedDeriv k (hhatMacAmp K4 c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c)) τ‖
      ≤ Kfin k * (B * (2 + τ) * Real.exp (-(π * τ)) * (1 + τ) * τ ^ (-(1 / 2 : ℝ))) * edgeW τ ^ (-(k : ℤ)) := hmb
    _ ≤ (∑ j ∈ range (n + 1), Kfin j) *
          ((512 * B) * Real.exp (-(π / 2) * τ) * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ))) * edgeW τ ^ (-(k : ℤ)) := by
        have hsum0 : 0 ≤ ∑ j ∈ range (n + 1), Kfin j := Finset.sum_nonneg fun j _ => hKfin0 j
        have hwt0 : 0 ≤ B * (2 + τ) * Real.exp (-(π * τ)) * (1 + τ) * τ ^ (-(1 / 2 : ℝ)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw1 τ hτ) (hw2 τ hτ)) (hw3 τ hτ)) (hw4 τ hτ)) (hw5 τ hτ)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hKle hw hwt0 hsum0) hew0
    _ = (512 * B) * (∑ j ∈ range (n + 1), Kfin j) * Real.exp (-(π / 2) * τ) *
          edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by ring

/-- **Symbol bound of the macroscopic-band amplitude of `ĥ`** (`EdgeAmpSymbol`), for every order `n`, uniformly in `c ≥ c₀`, for the CE zero pair. -/
theorem hhatMacAmp_symbol_ce {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) (n : ℕ) :
    ∃ A c₀ : ℝ, 0 ≤ A ∧ 1 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      EdgeAmpSymbol n A (hhatMacAmp K4 c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c)) := by
  obtain ⟨A, c₀, hA, hc₀, H⟩ := hhatMacAmp_symbol_ce_exp hK4 h n
  refine ⟨A, c₀, hA, hc₀, fun hc => ?_⟩
  obtain ⟨hcd, hbd⟩ := H hc
  refine ⟨hcd, fun k hk τ hτ => (hbd k hk τ hτ).trans ?_⟩
  have hexp : Real.exp (-(π / 2) * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hew0 : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ.ne').le _
  have h1 : 0 ≤ τ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hτ.le _
  have h2 : 0 ≤ (1 + τ) ^ (-2 : ℤ) := zpow_nonneg (by linarith) _
  calc A * Real.exp (-(π / 2) * τ) * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)
      ≤ A * 1 * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by gcongr
    _ = A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by ring

/-- info: 'FormalResearch.SignUncertainty.hhatMacAmp_symbol_ce_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatMacAmp_symbol_ce_exp

/-- info: 'FormalResearch.SignUncertainty.hhatMacAmp_symbol_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatMacAmp_symbol_ce

end FormalResearch.SignUncertainty
