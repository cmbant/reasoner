/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctSymInv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Jet calculus for the Morse chart: derivative, square root, the operator `D g = g'/X'`

Source: calculus for `ct:morse-expansion` applied to a variable phase (`fct:warp-asymp` (3), saddle zone).

On a compact window `S ⊆ (0,∞)` (in practice `[3/4, 5/4]`, the variable `y = τ/τ̃₀`) the class `SymW S 1 K` of
`FctSymCal` is the class of `C^∞` functions with `|f^{(r)}| ≤ K_r x^{-r}`.  This file adds the closure operations needed to
build and differentiate the Morse chart `X = (y-1) √q(y)`:

* `SymW.deriv_of_le`: `f' ∈ SymW S 1 (K ∘ succ)` (using `x⁻¹ ≤ B` on `S`);
* `SymW.rescale`: a constant weight `W` is absorbed into the constants;
* `SymW.sqrt_of_ge`: `√f` for `m ≤ f ≤ M`;
* `Dop Xp g = g'/Xp` and its iterates: `(Dop Xp)^[j] g ∈ SymW S 1 K_j`.

Class: proved, no hypotheses.
-/

@[expose] public section

open Set Finset
open scoped ContDiff Nat

namespace FormalResearch.SignUncertainty.FctSym

/-- A constant weight `W` is absorbed into the constants. -/
lemma SymW.rescale {S : Set ℝ} {K : ℕ → ℝ} {f : ℝ → ℝ} {W : ℝ} (hW : 0 ≤ W)
    (hf : SymW S (fun _ => W) K f) : SymW S (fun _ => (1 : ℝ)) (fun r => W * K r) f where
  pos := hf.pos
  smooth := hf.smooth
  K_nonneg := fun r => mul_nonneg hW (hf.K_nonneg r)
  w_nonneg := fun _ _ => zero_le_one
  bound := fun r x hx => by
    have := hf.bound r x hx
    calc |iteratedDeriv r f x| ≤ K r * W * (x ^ r)⁻¹ := this
      _ = W * K r * 1 * (x ^ r)⁻¹ := by ring

/-- The derivative of a symbol: `f' ∈ SymW S 1 (K ∘ succ)` when `x⁻¹ ≤ B` on `S`. -/
theorem SymW.deriv_of_le {S : Set ℝ} {K : ℕ → ℝ} {f : ℝ → ℝ} {B : ℝ} (hf : SymW S (fun _ => (1 : ℝ)) K f)
    (hB : ∀ x ∈ S, x⁻¹ ≤ B) : SymW S (fun _ => (1 : ℝ)) (fun r => max B 0 * K (r + 1)) (deriv f) where
  pos := hf.pos
  smooth := by
    obtain ⟨U, hU, hSU, hfU⟩ := hf.smooth
    exact ⟨U, hU, hSU, hfU.deriv_of_isOpen hU (by simp)⟩
  K_nonneg := fun r => mul_nonneg (le_max_right _ _) (hf.K_nonneg (r + 1))
  w_nonneg := fun _ _ => zero_le_one
  bound := fun r x hx => by
    have hxp := hf.pos x hx
    rw [← iteratedDeriv_succ']
    have h1 := hf.bound (r + 1) x hx
    have h2 : (x ^ (r + 1))⁻¹ = x⁻¹ * (x ^ r)⁻¹ := by rw [pow_succ, mul_inv, mul_comm]
    have h3 : x⁻¹ ≤ max B 0 := (hB x hx).trans (le_max_left _ _)
    have h4 : 0 ≤ K (r + 1) := hf.K_nonneg (r + 1)
    have h5 : 0 ≤ (x ^ r)⁻¹ := inv_nonneg.mpr (pow_nonneg hxp.le r)
    calc |iteratedDeriv (r + 1) f x| ≤ K (r + 1) * 1 * (x ^ (r + 1)) ⁻¹ := h1
      _ = K (r + 1) * (x⁻¹ * (x ^ r)⁻¹) := by rw [h2]; ring
      _ ≤ K (r + 1) * (max B 0 * (x ^ r)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 h5) h4
      _ = max B 0 * K (r + 1) * 1 * (x ^ r)⁻¹ := by ring

/-- Constants of `√` on `[m, M]` for the chain rule. -/
noncomputable def sqrtP (m M : ℝ) (j : ℕ) : ℝ := (∏ i ∈ range j, |(1 / 2 : ℝ) - (i : ℝ)|) * (m ^ ((1 / 2 : ℝ) - j) + M ^ (1 / 2 : ℝ))

lemma sqrtP_nonneg {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (j : ℕ) : 0 ≤ sqrtP m M j := by
  unfold sqrtP
  have := Real.rpow_nonneg hM (1 / 2 : ℝ)
  have h2 := Real.rpow_nonneg hm.le ((1 / 2 : ℝ) - j)
  exact mul_nonneg (Finset.prod_nonneg fun i _ => abs_nonneg _) (add_nonneg h2 this)

lemma abs_iteratedDeriv_sqrt_le {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (j : ℕ) {y : ℝ} (hy : m ≤ y) (hyM : y ≤ M) :
    |iteratedDeriv j Real.sqrt y| ≤ sqrtP m M j := by
  have hy0 : 0 < y := lt_of_lt_of_le hm hy
  have hs : Real.sqrt = fun z : ℝ => (z - 0) ^ (1 / 2 : ℝ) := by
    ext z; simp [Real.sqrt_eq_rpow]
  rw [hs, SymW.iteratedDeriv_rpow_sub (1 / 2 : ℝ) 0 j (by simpa using hy0)]
  simp only [sub_zero]
  rw [abs_mul, Finset.abs_prod, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
  unfold sqrtP
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => abs_nonneg _)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Nat.cast_zero, sub_zero]
    have h1 : y ^ (1 / 2 : ℝ) ≤ M ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hy0.le hyM (by norm_num)
    have h2 := Real.rpow_nonneg hm.le (1 / 2 : ℝ)
    linarith
  · have hneg : (1 / 2 : ℝ) - j ≤ 0 := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    have h1 : y ^ ((1 / 2 : ℝ) - j) ≤ m ^ ((1 / 2 : ℝ) - j) := Real.rpow_le_rpow_of_nonpos hm hy hneg
    have h2 := Real.rpow_nonneg hM (1 / 2 : ℝ)
    linarith

/-- Explicit constants of `√f`. -/
noncomputable def sqrtK (K : ℕ → ℝ) (m M : ℝ) : ℕ → ℝ :=
  compK (Real.sqrt M) (sqrtP m M) (fun k => K (k + 1)) 1

/-- **Square root of a symbol.** `f ∈ SymW S 1 K`, `m ≤ f ≤ M` on `S` gives `√f ∈ SymW S 1 (sqrtK K m M)`. -/
theorem SymW.sqrt_of_ge {S : Set ℝ} {K : ℕ → ℝ} {f : ℝ → ℝ} {m M : ℝ} (hf : SymW S (fun _ => (1 : ℝ)) K f)
    (hm : 0 < m) (hM : 0 ≤ M) (hmf : ∀ x ∈ S, m ≤ f x) (hfM : ∀ x ∈ S, f x ≤ M) :
    SymW S (fun _ => (1 : ℝ)) (sqrtK K m M) (fun x => Real.sqrt (f x)) := by
  have hΦ : ContDiffOn ℝ ∞ Real.sqrt (Ioi 0) := fun y hy =>
    (Real.contDiffAt_sqrt (ne_of_gt (mem_Ioi.mp hy))).contDiffWithinAt
  exact SymW.comp_smooth (Φ := Real.sqrt) (V := Ioi 0) (P := sqrtP m M) (B := 1) (L := Real.sqrt M)
    hf isOpen_Ioi hΦ (fun x hx => lt_of_lt_of_le hm (hmf x hx)) (fun j x hx =>
      abs_iteratedDeriv_sqrt_le hm hM j (hmf x hx) (hfM x hx)) (fun j => sqrtP_nonneg hm hM j)
    (fun _ _ => le_rfl) (Real.sqrt_nonneg _) (fun x hx => by
      rw [mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hfM x hx))

/-- The operator `D g = g'/Xp`. -/
noncomputable def Dop (Xp g : ℝ → ℝ) : ℝ → ℝ := fun y => deriv g y / Xp y

/-- Explicit constants of `D g` for `g ∈ SymW S 1 K`, `Xp ∈ SymW S 1 KX`, `Xp ≥ m`, `x⁻¹ ≤ B`. -/
noncomputable def dopK (K KX : ℕ → ℝ) (m B : ℝ) : ℕ → ℝ :=
  fun r => 1 * 1 * SymW.Kmul (fun r => max B 0 * K (r + 1)) (compK m⁻¹ (fun j => (j ! : ℝ) / m ^ (j + 1)) (fun k => KX (k + 1)) 1) r

/-- `D` preserves the class of symbols (the chart derivative `Xp ≥ m > 0` is itself a symbol). -/
theorem SymW.dop {S : Set ℝ} {K KX : ℕ → ℝ} {g Xp : ℝ → ℝ} {m B : ℝ} (hg : SymW S (fun _ => (1 : ℝ)) K g)
    (hX : SymW S (fun _ => (1 : ℝ)) KX Xp) (hm : 0 < m) (hmX : ∀ x ∈ S, m ≤ Xp x) (hB : ∀ x ∈ S, x⁻¹ ≤ B) :
    SymW S (fun _ => (1 : ℝ)) (dopK K KX m B) (Dop Xp g) := by
  have h1 := SymW.deriv_of_le hg hB
  have h2 := SymW.inv hX hm hmX
  have h3 := SymW.mul h1 h2
  have h4 := SymW.rescale (W := 1 * 1) (by norm_num) h3
  have hfun : Dop Xp g = fun x => deriv g x * (Xp x)⁻¹ := by
    funext x; simp [Dop, div_eq_mul_inv]
  rw [hfun]
  exact h4

/-- Constants of the iterates `D^j g`. -/
noncomputable def dopIterK (K KX : ℕ → ℝ) (m B : ℝ) : ℕ → (ℕ → ℝ)
  | 0 => K
  | j + 1 => dopK (dopIterK K KX m B j) KX m B

/-- Iterates of `D` preserve the class of symbols, with explicit constants. -/
theorem SymW.dop_iterate {S : Set ℝ} {K KX : ℕ → ℝ} {g Xp : ℝ → ℝ} {m B : ℝ}
    (hg : SymW S (fun _ => (1 : ℝ)) K g) (hX : SymW S (fun _ => (1 : ℝ)) KX Xp) (hm : 0 < m)
    (hmX : ∀ x ∈ S, m ≤ Xp x) (hB : ∀ x ∈ S, x⁻¹ ≤ B) (j : ℕ) :
    SymW S (fun _ => (1 : ℝ)) (dopIterK K KX m B j) ((Dop Xp)^[j] g) := by
  induction j with
  | zero => simpa [dopIterK] using hg
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact SymW.dop ih hX hm hmX hB

end FormalResearch.SignUncertainty.FctSym
