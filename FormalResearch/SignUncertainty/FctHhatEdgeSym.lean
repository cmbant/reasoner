/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatEdgeSymDef
public import FormalResearch.SignUncertainty.FctWarpOuterBase

/-!
# A small calculus of weighted edge symbols (`fct:edge-ibp` (2))

`EdgeSymC n w K f`: `f : ℝ → ℂ` is `C^n` on `τ > 0` with `‖∂^k f τ‖ ≤ K_k w(τ) edgeW(τ)^{-k}` (`k ≤ n`).  Closed under products
(`EdgeSymC.mul`, from `iteratedDeriv_mul_edgeW`), under multiplication by a constant (`EdgeSymC.const_mul`), and convertible to the amplitude class
`EdgeAmpSymbol` when the weight is dominated by `τ^{-1/2}(1+τ)^{-2}` (`EdgeSymC.toAmp`).  Class: proved.
-/

@[expose] public section

open Set Finset
open scoped Real ContDiff Nat

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctEdgeIbp

/-- Weighted edge symbol class on `τ > 0`. -/
structure EdgeSymC (n : ℕ) (w : ℝ → ℝ) (K : ℕ → ℝ) (f : ℝ → ℂ) : Prop where
  cd : ContDiffOn ℝ n f (Ioi 0)
  K_nonneg : ∀ k, 0 ≤ K k
  bound : ∀ k ≤ n, ∀ τ : ℝ, 0 < τ → ‖iteratedDeriv k f τ‖ ≤ K k * w τ * edgeW τ ^ (-(k : ℤ))

/-- Convolution of symbol constants (Leibniz). -/
noncomputable def edgeKmul (K K' : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * K j * K' (k - j)

lemma edgeKmul_nonneg {K K' : ℕ → ℝ} (h : ∀ k, 0 ≤ K k) (h' : ∀ k, 0 ≤ K' k) (k : ℕ) : 0 ≤ edgeKmul K K' k :=
  Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h j)) (h' _)

namespace EdgeSymC

variable {n : ℕ} {w w' : ℝ → ℝ} {K K' : ℕ → ℝ} {f g : ℝ → ℂ}

/-- Products of edge symbols. -/
lemma mul (hf : EdgeSymC n w K f) (hg : EdgeSymC n w' K' g) (hw : ∀ τ, 0 < τ → 0 ≤ w τ) (hw' : ∀ τ, 0 < τ → 0 ≤ w' τ) :
    EdgeSymC n (fun τ => w τ * w' τ) (edgeKmul K K') (fun t => f t * g t) where
  cd := hf.cd.mul hg.cd
  K_nonneg := edgeKmul_nonneg hf.K_nonneg hg.K_nonneg
  bound := fun k hk τ hτ =>
    iteratedDeriv_mul_edgeW isOpen_Ioi (fun _τ hτ => (mem_Ioi.mp hτ).ne') hf.cd hg.cd (fun τ hτ => hw τ hτ)
      (fun τ hτ => hw' τ hτ) (fun k _ => hf.K_nonneg k) (fun k _ => hg.K_nonneg k) hf.bound hg.bound k hk τ hτ

/-- A constant multiple. -/
lemma const_mul (hf : EdgeSymC n w K f) (a : ℂ) : EdgeSymC n w (fun k => ‖a‖ * K k) (fun t => a * f t) where
  cd := contDiffOn_const.mul hf.cd
  K_nonneg := fun k => mul_nonneg (norm_nonneg _) (hf.K_nonneg k)
  bound := fun k hk τ hτ => by
    have hcd : ContDiffAt ℝ k f τ := (hf.cd.contDiffAt (isOpen_Ioi.mem_nhds hτ)).of_le (by exact_mod_cast hk)
    rw [iteratedDeriv_const_mul_field a f]
    rw [norm_mul]
    have := hf.bound k hk τ hτ
    calc ‖a‖ * ‖iteratedDeriv k f τ‖ ≤ ‖a‖ * (K k * w τ * edgeW τ ^ (-(k : ℤ))) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = ‖a‖ * K k * w τ * edgeW τ ^ (-(k : ℤ)) := by ring

/-- Enlarging the weight. -/
lemma mono_weight (hf : EdgeSymC n w K f) (hww : ∀ τ, 0 < τ → w τ ≤ w' τ) : EdgeSymC n w' K f where
  cd := hf.cd
  K_nonneg := hf.K_nonneg
  bound := fun k hk τ hτ => (hf.bound k hk τ hτ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hww τ hτ) (hf.K_nonneg k))
      (zpow_nonneg (edgeW_pos hτ.ne').le _))

/-- Conversion to the amplitude symbol class when `w τ ≤ A₀ τ^{-1/2} (1+τ)^{-2}`. -/
lemma toAmp (hf : EdgeSymC n w K f) {A₀ : ℝ} (hw0 : ∀ τ : ℝ, 0 < τ → 0 ≤ w τ)
    (hw : ∀ τ : ℝ, 0 < τ → w τ ≤ A₀ * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ))) :
    EdgeAmpSymbol n (A₀ * ∑ k ∈ range (n + 1), K k) f := by
  refine ⟨hf.cd, fun k hk τ hτ => ?_⟩
  have hb := hf.bound k hk τ hτ
  have hKk : K k ≤ ∑ j ∈ range (n + 1), K j :=
    Finset.single_le_sum (f := K) (fun j _ => hf.K_nonneg j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hS0 : 0 ≤ ∑ j ∈ range (n + 1), K j := Finset.sum_nonneg fun j _ => hf.K_nonneg j
  have he0 : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ.ne').le _
  refine hb.trans ?_
  calc K k * w τ * edgeW τ ^ (-(k : ℤ))
      ≤ (∑ j ∈ range (n + 1), K j) * (A₀ * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ))) * edgeW τ ^ (-(k : ℤ)) := by
        refine mul_le_mul_of_nonneg_right ?_ he0
        exact mul_le_mul hKk (hw τ hτ) (hw0 τ hτ) hS0
    _ = A₀ * (∑ k ∈ range (n + 1), K k) * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by ring

end EdgeSymC

end FormalResearch.SignUncertainty
