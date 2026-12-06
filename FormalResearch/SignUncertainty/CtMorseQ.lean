/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.CtJetCalc
public import FormalResearch.SignUncertainty.FctEvenDivide
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Hadamard factor `q` of a phase with a nondegenerate maximum at `y = 1`

Source: `constant_terms_five.tex`, `fct:warp-asymp` (3), saddle zone ("exact real Morse change of variable").

For a smooth phase `p` with `p(1) = p'(1) = 0` put `q(y) = -2 hadamardRem 2 (p(1+·)) (y-1) = -4 ∫₀¹ (1-t) p''(1 + t(y-1)) dt / 2`,
so that `p(y) = -(y-1)² q(y)/2`, `q(1) = -p''(1)`, and `q ≥ m₁` when `-p'' ≥ m₁`.  Its derivatives are bounded by those of `p`
(`hadamardRem`), hence `q ∈ SymW`.

Class: proved.
-/

@[expose] public section

open Set Finset MeasureTheory
open scoped ContDiff Nat

namespace FormalResearch.SignUncertainty.FctSym

lemma coe_le_infty (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

/-- The Hadamard factor of a phase vanishing to second order at `y = 1`. -/
noncomputable def hadQ (p : ℝ → ℝ) (y : ℝ) : ℝ := -2 * hadamardRem 2 (fun x => p (1 + x)) (y - 1)

lemma contDiff_shift {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (fun x : ℝ => p (1 + x)) :=
  hp.comp (contDiff_const.add contDiff_id)

lemma hadQ_contDiff {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (hadQ p) := by
  have hf := contDiff_shift hp
  have hh : ContDiff ℝ ∞ (hadamardRem 2 (fun x : ℝ => p (1 + x))) := by
    rw [contDiff_infty]
    intro n
    exact (hadamardRem_contDiff_and_iteratedDeriv (k := 2) (n := n)
      (hf.of_le (coe_le_infty _))).1
  have h2 : ContDiff ℝ ∞ (fun y : ℝ => hadamardRem 2 (fun x : ℝ => p (1 + x)) (y - 1)) :=
    hh.comp (contDiff_id.sub contDiff_const)
  exact contDiff_const.mul h2

lemma iteratedDeriv_shift (p : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun z : ℝ => p (1 + z)) x = iteratedDeriv j p (1 + x) := by
  rw [iteratedDeriv_comp_const_add]

/-- `p(y) = -(y-1)² q(y)/2`. -/
lemma hadQ_phase {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (h0 : p 1 = 0) (h1 : deriv p 1 = 0) (y : ℝ) :
    p y = -((y - 1) ^ 2 * hadQ p y) / 2 := by
  have hf := contDiff_shift hp
  have := hadamardRem_identity (k := 2) (f := fun x : ℝ => p (1 + x)) (hf.of_le (coe_le_infty _))
    (fun j hj => by
      interval_cases j
      · simp [iteratedDeriv_shift, h0]
      · simp [iteratedDeriv_shift, h1]) (y - 1)
  simp only [add_sub_cancel] at this
  unfold hadQ
  rw [this]; ring

/-- `q(1) = -p''(1)`. -/
lemma hadQ_one {p : ℝ → ℝ} (_hp : ContDiff ℝ ∞ p) : hadQ p 1 = -iteratedDeriv 2 p 1 := by
  unfold hadQ
  rw [sub_self]
  have hs : hadamardRem 2 (fun x : ℝ => p (1 + x)) 0 =
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ (2 - 1) / (Nat.factorial (2 - 1) : ℝ)) * iteratedDeriv 2 (fun x : ℝ => p (1 + x)) (t * 0) := by
    simp [hadamardRem]
  rw [hs]
  simp only [mul_zero, iteratedDeriv_shift, add_zero]
  have : ∫ t in (0 : ℝ)..1, ((1 - t) ^ (2 - 1) / (Nat.factorial (2 - 1) : ℝ)) * iteratedDeriv 2 p 1 =
      (∫ t in (0 : ℝ)..1, ((1 - t) ^ (2 - 1) / (Nat.factorial (2 - 1) : ℝ))) * iteratedDeriv 2 p 1 :=
    intervalIntegral.integral_mul_const _ _
  rw [this]
  have hi : ∫ t in (0 : ℝ)..1, ((1 - t) ^ (2 - 1) / (Nat.factorial (2 - 1) : ℝ)) = 1 / 2 := by
    simp only [Nat.add_one_sub_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [intervalIntegral.integral_comp_sub_left (fun t => t) 1]
    have := integral_pow (a := (0 : ℝ)) (b := 1) 1
    simp only [pow_one] at this
    simp only [sub_self, sub_zero] at *
    rw [this]; norm_num
  rw [hi]; ring

/-- The standard outer window `[3/4, 5/4]`. -/
noncomputable def win0 : Set ℝ := Icc (3 / 4 : ℝ) (5 / 4)

lemma mem_win0_inv_le {x : ℝ} (hx : x ∈ win0) : x⁻¹ ≤ 4 / 3 := by
  have : 3 / 4 ≤ x := hx.1
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  norm_num; linarith

lemma win0_pos {x : ℝ} (hx : x ∈ win0) : 0 < x := by have := hx.1; linarith

/-- A function with bounded derivatives on a window `S ⊆ (0, b]` is a symbol there. -/
theorem SymW.of_bdd_on {S : Set ℝ} {b : ℝ} (hb : 0 ≤ b) (hpos : ∀ x ∈ S, 0 < x) (hSb : ∀ x ∈ S, x ≤ b) {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hSU : S ⊆ U) (hf : ContDiffOn ℝ ∞ f U) {B : ℕ → ℝ} (hB : ∀ r, ∀ x ∈ S, |iteratedDeriv r f x| ≤ B r) :
    SymW S (fun _ => (1 : ℝ)) (fun r => |B r| * b ^ r) f where
  pos := hpos
  smooth := ⟨U, hU, hSU, hf⟩
  K_nonneg := fun r => mul_nonneg (abs_nonneg _) (pow_nonneg hb r)
  w_nonneg := fun _ _ => zero_le_one
  bound := fun r x hx => by
    have hx0 := hpos x hx
    have h1 := (hB r x hx).trans (le_abs_self _)
    have h2 : b ^ r * (x ^ r)⁻¹ ≥ 1 := by
      rw [← div_eq_mul_inv, ge_iff_le, one_le_div (pow_pos hx0 _)]
      exact pow_le_pow_left₀ hx0.le (hSb x hx) _
    calc |iteratedDeriv r f x| ≤ |B r| := h1
      _ = |B r| * 1 := (mul_one _).symm
      _ ≤ |B r| * (b ^ r * (x ^ r)⁻¹) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |B r| * b ^ r * 1 * (x ^ r)⁻¹ := by ring

/-- The bound `P_k (4/3)^k` of `p^{(k)}` on the outer window, from a symbol. -/
lemma symW_win0_bound {P : ℕ → ℝ} {p : ℝ → ℝ} (hp : SymW win0 (fun _ => (1 : ℝ)) P p) (k : ℕ) {y : ℝ} (hy : y ∈ win0) :
    |iteratedDeriv k p y| ≤ P k * (4 / 3) ^ k := by
  have h1 := hp.bound k y hy
  have h2 : (y ^ k)⁻¹ ≤ (4 / 3) ^ k := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr (win0_pos hy).le) (mem_win0_inv_le hy) k
  have h3 := hp.K_nonneg k
  calc |iteratedDeriv k p y| ≤ P k * 1 * (y ^ k)⁻¹ := h1
    _ ≤ P k * 1 * (4 / 3) ^ k := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = P k * (4 / 3) ^ k := by ring

lemma hadQ_iteratedDeriv_le {P : ℕ → ℝ} {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hpS : SymW win0 (fun _ => (1 : ℝ)) P p) (r : ℕ)
    {y : ℝ} (hy : y ∈ win0) :
    |iteratedDeriv r (hadQ p) y| ≤ 2 * (P (2 + r) * (4 / 3) ^ (2 + r)) := by
  have hf := contDiff_shift hp
  have hB0 : 0 ≤ P (2 + r) * (4 / 3) ^ (2 + r) := mul_nonneg (hpS.K_nonneg _) (by positivity)
  have hbd : ∀ z : ℝ, |z| ≤ 1 / 4 → |iteratedDeriv (2 + r) (fun x : ℝ => p (1 + x)) z| ≤ P (2 + r) * (4 / 3) ^ (2 + r) := by
    intro z hz
    rw [iteratedDeriv_shift]
    have hz' := abs_le.mp hz
    exact symW_win0_bound hpS _ ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
  have hyz : |y - 1| ≤ 1 / 4 := by
    have := hy.1; have := hy.2
    rw [abs_le]; constructor <;> linarith
  have hrem := abs_iteratedDeriv_hadamardRem_le (k := 2) (r := r) (hf.of_le (coe_le_infty _)) hB0 hbd hyz
  have hh : iteratedDeriv r (hadQ p) y = -2 * iteratedDeriv r (hadamardRem 2 (fun x : ℝ => p (1 + x))) (y - 1) := by
    have : hadQ p = fun y => -2 * (fun z => hadamardRem 2 (fun x : ℝ => p (1 + x)) z) (y - 1) := rfl
    rw [this, iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const]
  rw [hh, abs_mul]
  simp only [abs_neg, abs_two]
  exact mul_le_mul_of_nonneg_left hrem (by norm_num)

lemma integral_one_sub_id : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
  rw [intervalIntegral.integral_sub (by simp) (by simp)]
  have := integral_pow (a := (0 : ℝ)) (b := 1) 1
  simp only [pow_one] at this
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  rw [this]; norm_num

/-- `q ≥ m₁` on the outer window when `-p'' ≥ m₁` there. -/
lemma hadQ_ge {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) {m₁ : ℝ} (hm : ∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁) {y : ℝ}
    (hy : y ∈ win0) : m₁ ≤ hadQ p y := by
  have hf := contDiff_shift hp
  have hf2 : ContDiff ℝ 2 (fun x : ℝ => p (1 + x)) := hf.of_le (coe_le_infty _)
  have hd : ContDiff ℝ 0 (iteratedDeriv 2 (fun x : ℝ => p (1 + x))) := by
    have := hf2.iterate_deriv' 0 2
    have heq : deriv^[2] (fun x : ℝ => p (1 + x)) = iteratedDeriv 2 (fun x : ℝ => p (1 + x)) := by
      ext z; rw [iteratedDeriv_eq_iterate]
    rwa [heq] at this
  have hcont : Continuous (iteratedDeriv 2 (fun x : ℝ => p (1 + x))) := hd.continuous
  have hs : hadamardRem 2 (fun x : ℝ => p (1 + x)) (y - 1) =
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ (2 - 1) / (Nat.factorial (2 - 1) : ℝ)) *
        iteratedDeriv 2 (fun x : ℝ => p (1 + x)) (t * (y - 1)) := by
    simp [hadamardRem]
  have hcc : Continuous fun t : ℝ => ((1 - t) ^ (2 - 1) / (Nat.factorial (2 - 1) : ℝ)) *
        iteratedDeriv 2 (fun x : ℝ => p (1 + x)) (t * (y - 1)) := by
    refine Continuous.mul (by fun_prop) (hcont.comp (continuous_id.mul continuous_const))
  have hle : ∫ t in (0 : ℝ)..1, ((1 - t) ^ (2 - 1) / (Nat.factorial (2 - 1) : ℝ)) *
        iteratedDeriv 2 (fun x : ℝ => p (1 + x)) (t * (y - 1)) ≤ ∫ t in (0 : ℝ)..1, (-(m₁ * (1 - t))) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hcc.intervalIntegrable 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t ht => ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [iteratedDeriv_shift]
    have h1 : 1 + t * (y - 1) ∈ win0 := by
      have := hy.1; have := hy.2; have := ht.1; have := ht.2
      constructor <;> nlinarith
    have := hm _ h1
    have h0 : 0 ≤ 1 - t := by linarith [ht.2]
    nlinarith
  have hi : ∫ t in (0 : ℝ)..1, (-(m₁ * (1 - t))) = -(m₁ / 2) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, integral_one_sub_id]; ring
  unfold hadQ
  rw [hs]
  linarith

/-- `q ≤ 2 P₂ (4/3)²` on the outer window. -/
lemma hadQ_le {P : ℕ → ℝ} {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hpS : SymW win0 (fun _ => (1 : ℝ)) P p) {y : ℝ}
    (hy : y ∈ win0) : hadQ p y ≤ 2 * (P 2 * (4 / 3) ^ 2) := by
  have := hadQ_iteratedDeriv_le hp hpS 0 hy
  simp only [iteratedDeriv_zero, add_zero] at this
  exact (le_abs_self _).trans this

/-- **`q ∈ SymW`** on the outer window. -/
theorem hadQ_symW {P : ℕ → ℝ} {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hpS : SymW win0 (fun _ => (1 : ℝ)) P p) :
    SymW win0 (fun _ => (1 : ℝ)) (fun r => |2 * (P (2 + r) * (4 / 3) ^ (2 + r))| * (5 / 4) ^ r) (hadQ p) :=
  SymW.of_bdd_on (b := 5 / 4) (by norm_num) (fun x hx => win0_pos hx) (fun x hx => hx.2) isOpen_univ
    (subset_univ _) (hadQ_contDiff hp).contDiffOn fun r x hx => hadQ_iteratedDeriv_le hp hpS r hx

end FormalResearch.SignUncertainty.FctSym
