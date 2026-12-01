/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatMidCoeff
public import FormalResearch.SignUncertainty.FctEdgeIbp
public import FormalResearch.SignUncertainty.FctInnerB2
public import FormalResearch.SignUncertainty.FctWarpInnerIntsK
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# `ĥ` middle band, step 3a: cutoff tail `(1 - χ_ext) * hhatBleinInt` is `O(c^{-5/2})`

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, proof of `fct:ce-band`, middle band
`π² S_w c^{-2/3} ≤ L ≤ ¾ δ_L`, line 1882 ("The cutoff-tail `(1 - χ_in)(1 + α₁ s² + i γ₁ s)` is
`O_{K₄}(c^{-5/2})`").

Using the regularised-kernel identity `e^{-ρ³/12} hhatBleinInt ρ x A B u = hhatKer ρ u *
e^{i (v̂ u - u³/12)} * (1 + A u² + i B u)` (`hhatRefF_phase`), the Gaussian factor `e^{-ρ u²/4}`
gives immediate `L¹` integrability and vanishing at `+∞` without any Abel limit. On `u ≥ U = 2.7 c^{1/12}`
(where `1 - χ_ext` vanishes on `[0, U]` and belongs to `FctSymCls 8 0` by `fctInnerB2` +
`one_sub_chiExt_symCls`), we have `u²/4 - v̂ ≥ u²/8` on `L ≤ ¾ δ_L` and `|A| ≤ 3 ρ`, `|B| ≤ √ρ`,
so `8` integrations by parts via `ibp_osc_Ioi` (`FctEdgeIbp`) yield
`O(c^{-2/3} · U^{1/2 - 24}) = O(c^{-21/8}) ≤ O(c^{-5/2})`, valid for **all `S_w > 0`**.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctEdgeIbp
open FormalResearch.SignUncertainty.FctSymA FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-! ### 1. Polynomial-times-Gaussian derivative symbol bounds -/

private lemma abs_pow_mul_exp_neg_sq_half_le (k : ℕ) (t : ℝ) :
    |t| ^ k * Real.exp (-(t ^ 2 / 2)) ≤ 1 + (2 : ℝ) ^ k * (Nat.factorial k : ℝ) := by
  have h1 : |t| ^ k ≤ 1 + (t ^ 2) ^ k := by
    rcases le_or_gt |t| 1 with hle | hgt
    · have := pow_le_one₀ (abs_nonneg t) hle (n := k)
      linarith [pow_nonneg (sq_nonneg t) k]
    · have hsq : |t| ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
      have := pow_le_pow_left₀ (abs_nonneg t) hsq k
      linarith
  have hx : 0 ≤ t ^ 2 / 2 := by positivity
  have hexp_ge : (t ^ 2 / 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (t ^ 2 / 2) :=
    Real.pow_div_factorial_le_exp (t ^ 2 / 2) hx k
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h2 : (t ^ 2 / 2) ^ k * Real.exp (-(t ^ 2 / 2)) ≤ (Nat.factorial k : ℝ) := by
    rw [Real.exp_neg]
    calc (t ^ 2 / 2) ^ k * (Real.exp (t ^ 2 / 2))⁻¹
        = (Nat.factorial k : ℝ) * (((t ^ 2 / 2) ^ k / (Nat.factorial k : ℝ)) * (Real.exp (t ^ 2 / 2))⁻¹) := by
          field_simp [hfac_pos.ne']
      _ ≤ (Nat.factorial k : ℝ) * (Real.exp (t ^ 2 / 2) * (Real.exp (t ^ 2 / 2))⁻¹) := by gcongr
      _ = (Nat.factorial k : ℝ) := by rw [mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  have h3 : (t ^ 2) ^ k * Real.exp (-(t ^ 2 / 2)) ≤ (2 : ℝ) ^ k * (Nat.factorial k : ℝ) := by
    have heq : (t ^ 2) ^ k = (2 : ℝ) ^ k * (t ^ 2 / 2) ^ k := by rw [← mul_pow]; congr 1; ring
    rw [heq, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : Real.exp (-(t ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc |t| ^ k * Real.exp (-(t ^ 2 / 2))
      ≤ (1 + (t ^ 2) ^ k) * Real.exp (-(t ^ 2 / 2)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-(t ^ 2 / 2)) + (t ^ 2) ^ k * Real.exp (-(t ^ 2 / 2)) := by ring
    _ ≤ 1 + (2 : ℝ) ^ k * (Nat.factorial k : ℝ) := add_le_add h4 h3

private lemma poly_mul_exp_neg_sq_half_bounded (P : Polynomial ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |P.eval t| * Real.exp (-(t ^ 2 / 2)) ≤ M := by
  refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * (1 + (2 : ℝ) ^ k * (Nat.factorial k : ℝ)),
    Finset.sum_nonneg fun k _ => by positivity, fun t => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc |∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * t ^ k| * Real.exp (-(t ^ 2 / 2))
      ≤ (∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k * t ^ k|) * Real.exp (-(t ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ = ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * (|t| ^ k * Real.exp (-(t ^ 2 / 2))) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_pow]; ring
    _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k| * (1 + (2 : ℝ) ^ k * (Nat.factorial k : ℝ)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_sq_half_le k t) (abs_nonneg _)

private lemma iteratedDeriv_poly_mul_gauss (P : Polynomial ℝ) :
    ∀ r : ℕ, ∃ Q : Polynomial ℝ, ∀ t : ℝ,
      iteratedDeriv r (fun s : ℝ => P.eval s * Real.exp (-(s ^ 2))) t = Q.eval t * Real.exp (-(t ^ 2)) := by
  intro r
  induction r with
  | zero => exact ⟨P, fun t => by simp⟩
  | succ r ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨Polynomial.derivative Q - 2 * Polynomial.X * Q, fun t => ?_⟩
    rw [iteratedDeriv_succ, show iteratedDeriv r (fun s : ℝ => P.eval s * Real.exp (-(s ^ 2))) =
      fun s => Q.eval s * Real.exp (-(s ^ 2)) from funext hQ]
    have hd1 : HasDerivAt (fun s : ℝ => Q.eval s) (Polynomial.derivative Q |>.eval t) t :=
      Q.hasDerivAt t
    have hd2 : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2))) (Real.exp (-(t ^ 2)) * (-(2 * t))) t := by
      have hsq : HasDerivAt (fun s : ℝ => -(s ^ 2)) (-(2 * t)) t := by
        have h := (hasDerivAt_pow 2 t).const_mul (-1 : ℝ)
        exact (h.congr_of_eventuallyEq (Eventually.of_forall fun s => by ring)).congr_deriv (by ring)
      exact hsq.exp
    have hmul : HasDerivAt (fun s : ℝ => Q.eval s * Real.exp (-(s ^ 2)))
        ((Polynomial.derivative Q).eval t * Real.exp (-(t ^ 2)) +
          Q.eval t * (Real.exp (-(t ^ 2)) * (-(2 * t)))) t := hd1.mul hd2
    rw [hmul.deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring

private lemma iteratedDeriv_comp_const_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (lam : ℝ) :
    ∀ r : ℕ, ∀ u : ℝ, iteratedDeriv r (fun s => φ (lam * s)) u = lam ^ r * iteratedDeriv r φ (lam * u) := by
  intro r
  induction r with
  | zero => intro u; simp
  | succ r ih =>
    intro u
    rw [iteratedDeriv_succ, show iteratedDeriv r (fun s => φ (lam * s)) =
      fun s => lam ^ r * iteratedDeriv r φ (lam * s) from funext ih]
    have h1 : HasDerivAt (iteratedDeriv r φ) (iteratedDeriv (r + 1) φ (lam * u)) (lam * u) := by
      rw [iteratedDeriv_succ]
      exact (hφ.differentiable_iteratedDeriv r (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top r)) (lam * u)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => lam * s) lam u := by
      simpa using (hasDerivAt_id u).const_mul lam
    have h3 : HasDerivAt (fun s : ℝ => lam ^ r * iteratedDeriv r φ (lam * s))
        (lam ^ r * (iteratedDeriv (r + 1) φ (lam * u) * lam)) u :=
      (h1.comp u h2).const_mul (lam ^ r)
    rw [h3.deriv, pow_succ]; ring

/-- Uniform symbol bound for `(1 + A u² + i B u) * e^{-ρ u²/4}` when `|A| ≤ 3 ρ` and `|B| ≤ √ρ`:
for every `r : ℕ`, `‖∂_u^r [(1 + A u² + i B u) e^{-ρ u²/4}]‖ ≤ M_r * u^{-r} * e^{-ρ u²/8}`
for all `ρ > 0` and `u > 0`. -/
lemma poly_gauss_iteratedDeriv_le (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {ρ A B u : ℝ}, 0 < ρ → 0 < u → |A| ≤ 3 * ρ → |B| ≤ Real.sqrt ρ →
      ‖iteratedDeriv r (fun s : ℝ =>
        (1 + (A : ℂ) * (s : ℂ) ^ 2 + Complex.I * (B : ℂ) * (s : ℂ)) *
          Complex.exp (((-(ρ * s ^ 2 / 4) : ℝ) : ℂ))) u‖ ≤
        M * u ^ (-(r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8)) := by
  -- Helper for any fixed polynomial `P`: `|∂_u^r [P(λ u) e^{-(λ u)²}]| ≤ M_P * u^{-r} * e^{-ρ u²/8}`
  have hpoly_aux : ∀ P : Polynomial ℝ, ∃ Mp : ℝ, 0 ≤ Mp ∧ ∀ {ρ u : ℝ}, 0 < ρ → 0 < u →
      |iteratedDeriv r (fun s : ℝ => P.eval (Real.sqrt ρ / 2 * s) * Real.exp (-(ρ * s ^ 2 / 4))) u| ≤
        Mp * u ^ (-(r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8)) := fun P => by
    obtain ⟨Q, hQ⟩ := iteratedDeriv_poly_mul_gauss P r
    obtain ⟨Mp, hMp0, hMp⟩ := poly_mul_exp_neg_sq_half_bounded (Polynomial.X ^ r * Q)
    refine ⟨Mp, hMp0, fun {ρ u} hρ hu => ?_⟩
    set lam : ℝ := Real.sqrt ρ / 2 with hlam
    have hlam_pos : 0 < lam := by positivity
    have hlam_sq : lam ^ 2 = ρ / 4 := by
      dsimp only [lam]; rw [div_pow, Real.sq_sqrt hρ.le]; ring
    have hfun_eq : (fun s : ℝ => P.eval (lam * s) * Real.exp (-(ρ * s ^ 2 / 4))) =
        fun s => P.eval (lam * s) * Real.exp (-((lam * s) ^ 2)) := by
      ext s; congr 2; rw [mul_pow, hlam_sq]; ring
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => P.eval t * Real.exp (-(t ^ 2))) := by
      have hP_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => P.eval t) := by
        rw [show (fun t : ℝ => P.eval t) = fun t => ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * t ^ k from
          funext fun t => Polynomial.eval_eq_sum_range t]
        exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_id.pow k)
      exact hP_cd.mul (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)
    rw [hfun_eq, iteratedDeriv_comp_const_mul hφ_cd lam r u, hQ (lam * u)]
    have ht_sq : (lam * u) ^ 2 = ρ * u ^ 2 / 4 := by rw [mul_pow, hlam_sq]; ring
    have ht_sq2 : (lam * u) ^ 2 / 2 = ρ * u ^ 2 / 8 := by rw [ht_sq]; ring
    have hsplit_exp : Real.exp (-((lam * u) ^ 2)) =
        Real.exp (-((lam * u) ^ 2 / 2)) * Real.exp (-(ρ * u ^ 2 / 8)) := by
      rw [← Real.exp_add, ht_sq2, ht_sq]; congr 1; ring
    have hu_rpow : u ^ (-(r : ℝ)) = (u ^ r)⁻¹ := by
      rw [Real.rpow_neg hu.le, Real.rpow_natCast]
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hlam_pos r), abs_of_pos (Real.exp_pos _),
      hsplit_exp, hu_rpow]
    have hbd := hMp (lam * u)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, abs_mul, abs_pow,
      abs_of_pos (mul_pos hlam_pos hu)] at hbd
    rw [mul_pow] at hbd
    have hur_pos : 0 < u ^ r := pow_pos hu r
    have h1 : lam ^ r * |Q.eval (lam * u)| * Real.exp (-((lam * u) ^ 2 / 2)) ≤ Mp * (u ^ r)⁻¹ := by
      rw [le_mul_inv_iff₀ hur_pos]
      calc lam ^ r * |Q.eval (lam * u)| * Real.exp (-((lam * u) ^ 2 / 2)) * u ^ r
          = lam ^ r * u ^ r * |Q.eval (lam * u)| * Real.exp (-((lam * u) ^ 2 / 2)) := by ring
        _ ≤ Mp := hbd
    calc lam ^ r * (|Q.eval (lam * u)| * (Real.exp (-((lam * u) ^ 2 / 2)) * Real.exp (-(ρ * u ^ 2 / 8))))
        = (lam ^ r * |Q.eval (lam * u)| * Real.exp (-((lam * u) ^ 2 / 2))) * Real.exp (-(ρ * u ^ 2 / 8)) := by ring
      _ ≤ (Mp * (u ^ r)⁻¹) * Real.exp (-(ρ * u ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  obtain ⟨M0, hM0_nn, hM0⟩ := hpoly_aux 1
  obtain ⟨M1, hM1_nn, hM1⟩ := hpoly_aux Polynomial.X
  obtain ⟨M2, hM2_nn, hM2⟩ := hpoly_aux (Polynomial.X ^ 2)
  refine ⟨M0 + 12 * M2 + 2 * M1, by positivity, fun {ρ A B u} hρ hu hA hB => ?_⟩
  set lam : ℝ := Real.sqrt ρ / 2
  have hlam_sq : lam ^ 2 = ρ / 4 := by dsimp only [lam]; rw [div_pow, Real.sq_sqrt hρ.le]; ring
  set f0 : ℝ → ℝ := fun s => (1 : Polynomial ℝ).eval (lam * s) * Real.exp (-(ρ * s ^ 2 / 4))
  set f1 : ℝ → ℝ := fun s => (Polynomial.X : Polynomial ℝ).eval (lam * s) * Real.exp (-(ρ * s ^ 2 / 4))
  set f2 : ℝ → ℝ := fun s => (Polynomial.X ^ 2 : Polynomial ℝ).eval (lam * s) * Real.exp (-(ρ * s ^ 2 / 4))
  have hsplit : (fun s : ℝ => (1 + (A : ℂ) * (s : ℂ) ^ 2 + Complex.I * (B : ℂ) * (s : ℂ)) *
        Complex.exp (((-(ρ * s ^ 2 / 4) : ℝ) : ℂ))) =
      fun s => ((f0 s : ℝ) : ℂ) + ((4 * A / ρ : ℝ) : ℂ) * ((f2 s : ℝ) : ℂ) +
        (Complex.I * ((2 * B / Real.sqrt ρ : ℝ) : ℂ)) * ((f1 s : ℝ) : ℂ) := by
    ext s
    rw [← Complex.ofReal_exp]
    dsimp only [f0, f1, f2]
    simp only [Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow, one_mul]
    have he2 : (4 * A / ρ) * (lam * s) ^ 2 = A * s ^ 2 := by
      rw [mul_pow, hlam_sq]; field_simp [hρ.ne']
    have he1 : (2 * B / Real.sqrt ρ) * (lam * s) = B * s := by
      dsimp only [lam]; field_simp [(Real.sqrt_pos.mpr hρ).ne']
    have he2c : ((4 * A / ρ : ℝ) : ℂ) * (((lam * s) ^ 2 : ℝ) : ℂ) = (A : ℂ) * (s : ℂ) ^ 2 := by
      rw [← Complex.ofReal_mul, he2]; push_cast; ring
    have he1c : ((2 * B / Real.sqrt ρ : ℝ) : ℂ) * ((lam * s : ℝ) : ℂ) = (B : ℂ) * (s : ℂ) := by
      rw [← Complex.ofReal_mul, he1]; push_cast; ring
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    calc (1 + (A : ℂ) * (s : ℂ) ^ 2 + Complex.I * (B : ℂ) * (s : ℂ)) *
            ((Real.exp (-(ρ * s ^ 2 / 4)) : ℝ) : ℂ)
        = (1 + ((4 * A / ρ : ℝ) : ℂ) * (((lam * s) ^ 2 : ℝ) : ℂ) +
            Complex.I * (((2 * B / Real.sqrt ρ : ℝ) : ℂ) * ((lam * s : ℝ) : ℂ))) *
            ((Real.exp (-(ρ * s ^ 2 / 4)) : ℝ) : ℂ) := by rw [he2c, he1c]; ring
      _ = _ := by ring
  have hcd0 : ContDiff ℝ (⊤ : ℕ∞) f0 := by
    dsimp only [f0]; simp only [Polynomial.eval_one, one_mul]
    exact Real.contDiff_exp.comp (((contDiff_const.mul (contDiff_id.pow 2)).div_const 4).neg)
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞) f1 := by
    dsimp only [f1]; simp only [Polynomial.eval_X]
    exact (contDiff_const.mul contDiff_id).mul (Real.contDiff_exp.comp (((contDiff_const.mul (contDiff_id.pow 2)).div_const 4).neg))
  have hcd2 : ContDiff ℝ (⊤ : ℕ∞) f2 := by
    dsimp only [f2]; simp only [Polynomial.eval_pow, Polynomial.eval_X]
    exact ((contDiff_const.mul contDiff_id).pow 2).mul (Real.contDiff_exp.comp (((contDiff_const.mul (contDiff_id.pow 2)).div_const 4).neg))
  have hcd0C : ContDiffAt ℝ r (fun s : ℝ => ((f0 s : ℝ) : ℂ)) u :=
    (Complex.ofRealCLM.contDiff.comp hcd0).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd1C : ContDiffAt ℝ r (fun s : ℝ => ((f1 s : ℝ) : ℂ)) u :=
    (Complex.ofRealCLM.contDiff.comp hcd1).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd2C : ContDiffAt ℝ r (fun s : ℝ => ((f2 s : ℝ) : ℂ)) u :=
    (Complex.ofRealCLM.contDiff.comp hcd2).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [hsplit]
  have hiter_split :
      iteratedDeriv r (fun s : ℝ => ((f0 s : ℝ) : ℂ) + ((4 * A / ρ : ℝ) : ℂ) * ((f2 s : ℝ) : ℂ) +
        (Complex.I * ((2 * B / Real.sqrt ρ : ℝ) : ℂ)) * ((f1 s : ℝ) : ℂ)) u =
      iteratedDeriv r (fun s : ℝ => ((f0 s : ℝ) : ℂ)) u +
        ((4 * A / ρ : ℝ) : ℂ) * iteratedDeriv r (fun s : ℝ => ((f2 s : ℝ) : ℂ)) u +
        (Complex.I * ((2 * B / Real.sqrt ρ : ℝ) : ℂ)) * iteratedDeriv r (fun s : ℝ => ((f1 s : ℝ) : ℂ)) u := by
    have h1 := iteratedDeriv_add (f := fun s : ℝ => ((f0 s : ℝ) : ℂ) + ((4 * A / ρ : ℝ) : ℂ) * ((f2 s : ℝ) : ℂ))
      (g := fun s : ℝ => (Complex.I * ((2 * B / Real.sqrt ρ : ℝ) : ℂ)) * ((f1 s : ℝ) : ℂ))
      (hcd0C.add (contDiffAt_const.mul hcd2C)) (contDiffAt_const.mul hcd1C)
    have h2 := iteratedDeriv_add (f := fun s : ℝ => ((f0 s : ℝ) : ℂ))
      (g := fun s : ℝ => ((4 * A / ρ : ℝ) : ℂ) * ((f2 s : ℝ) : ℂ)) hcd0C (contDiffAt_const.mul hcd2C)
    have h3 := iteratedDeriv_const_mul (f := fun s : ℝ => ((f2 s : ℝ) : ℂ)) ((4 * A / ρ : ℝ) : ℂ) hcd2C
    have h4 := iteratedDeriv_const_mul (f := fun s : ℝ => ((f1 s : ℝ) : ℂ))
      (Complex.I * ((2 * B / Real.sqrt ρ : ℝ) : ℂ)) hcd1C
    change iteratedDeriv r ((fun s : ℝ => ((f0 s : ℝ) : ℂ) + ((4 * A / ρ : ℝ) : ℂ) * ((f2 s : ℝ) : ℂ)) +
      fun s : ℝ => (Complex.I * ((2 * B / Real.sqrt ρ : ℝ) : ℂ)) * ((f1 s : ℝ) : ℂ)) u = _
    rw [h1]
    change iteratedDeriv r ((fun s : ℝ => ((f0 s : ℝ) : ℂ)) +
      fun s : ℝ => ((4 * A / ρ : ℝ) : ℂ) * ((f2 s : ℝ) : ℂ)) u + _ = _
    rw [h2, h3, h4]
  rw [hiter_split]
  have hn0 : ‖iteratedDeriv r (fun s : ℝ => ((f0 s : ℝ) : ℂ)) u‖ = |iteratedDeriv r f0 u| := by
    rw [norm_iteratedDeriv_ofReal f0 r u (hcd0.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), Real.norm_eq_abs]
  have hn1 : ‖iteratedDeriv r (fun s : ℝ => ((f1 s : ℝ) : ℂ)) u‖ = |iteratedDeriv r f1 u| := by
    rw [norm_iteratedDeriv_ofReal f1 r u (hcd1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), Real.norm_eq_abs]
  have hn2 : ‖iteratedDeriv r (fun s : ℝ => ((f2 s : ℝ) : ℂ)) u‖ = |iteratedDeriv r f2 u| := by
    rw [norm_iteratedDeriv_ofReal f2 r u (hcd2.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), Real.norm_eq_abs]
  have hA_rat : |4 * A / ρ| ≤ 12 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hρ, div_le_iff₀ hρ]
    linarith only [hA]
  have hB_rat : |2 * B / Real.sqrt ρ| ≤ 2 := by
    have hsqρ : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsqρ, div_le_iff₀ hsqρ]
    linarith only [hB]
  calc ‖iteratedDeriv r (fun s : ℝ => ((f0 s : ℝ) : ℂ)) u +
          ((4 * A / ρ : ℝ) : ℂ) * iteratedDeriv r (fun s : ℝ => ((f2 s : ℝ) : ℂ)) u +
          (Complex.I * ((2 * B / Real.sqrt ρ : ℝ) : ℂ)) * iteratedDeriv r (fun s : ℝ => ((f1 s : ℝ) : ℂ)) u‖
      ≤ ‖iteratedDeriv r (fun s : ℝ => ((f0 s : ℝ) : ℂ)) u‖ +
        ‖((4 * A / ρ : ℝ) : ℂ)‖ * ‖iteratedDeriv r (fun s : ℝ => ((f2 s : ℝ) : ℂ)) u‖ +
        ‖Complex.I * ((2 * B / Real.sqrt ρ : ℝ) : ℂ)‖ * ‖iteratedDeriv r (fun s : ℝ => ((f1 s : ℝ) : ℂ)) u‖ := by
          have t1 := norm_add_le (iteratedDeriv r (fun s : ℝ => ((f0 s : ℝ) : ℂ)) u +
            ((4 * A / ρ : ℝ) : ℂ) * iteratedDeriv r (fun s : ℝ => ((f2 s : ℝ) : ℂ)) u)
            ((Complex.I * ((2 * B / Real.sqrt ρ : ℝ) : ℂ)) * iteratedDeriv r (fun s : ℝ => ((f1 s : ℝ) : ℂ)) u)
          have t2 := norm_add_le (iteratedDeriv r (fun s : ℝ => ((f0 s : ℝ) : ℂ)) u)
            (((4 * A / ρ : ℝ) : ℂ) * iteratedDeriv r (fun s : ℝ => ((f2 s : ℝ) : ℂ)) u)
          rw [norm_mul] at t1
          rw [norm_mul] at t2
          linarith only [t1, t2]
    _ = |iteratedDeriv r f0 u| + |4 * A / ρ| * |iteratedDeriv r f2 u| + |2 * B / Real.sqrt ρ| * |iteratedDeriv r f1 u| := by
          rw [hn0, hn1, hn2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ M0 * u ^ (-(r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8)) +
        12 * (M2 * u ^ (-(r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) +
        2 * (M1 * u ^ (-(r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) := by
          have b0 := hM0 hρ hu
          have b1 := hM1 hρ hu
          have b2 := hM2 hρ hu
          have p1 : |4 * A / ρ| * |iteratedDeriv r f2 u| ≤ 12 * (M2 * u ^ (-(r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) :=
            mul_le_mul hA_rat b2 (abs_nonneg _) (by norm_num)
          have p2 : |2 * B / Real.sqrt ρ| * |iteratedDeriv r f1 u| ≤ 2 * (M1 * u ^ (-(r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) :=
            mul_le_mul hB_rat b1 (abs_nonneg _) (by norm_num)
          linarith only [b0, p1, p2]
    _ = (M0 + 12 * M2 + 2 * M1) * u ^ (-(r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8)) := by ring

/-! ### 2. Derivatives of `(ρ + i u)^{-1/2}` and `(v - u² / 4)⁻¹` -/

private lemma contDiff_cpow_rho {ρ : ℝ} (hρ : 0 < ρ) (α : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => ((ρ : ℂ) + (u : ℂ) * Complex.I) ^ α) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (ρ : ℂ) + (u : ℂ) * Complex.I) :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff).mul contDiff_const)
  rw [contDiff_iff_contDiffAt]
  intro u
  have hslit : (ρ : ℂ) + (u : ℂ) * Complex.I ∈ Complex.slitPlane := Or.inl (by simpa using hρ)
  have hcpow : ContDiffAt ℂ (⊤ : ℕ∞) (fun z : ℂ => z ^ α) ((ρ : ℂ) + (u : ℂ) * Complex.I) :=
    (AnalyticAt.cpow (f := fun z : ℂ => z) (g := fun _ => α) analyticAt_id analyticAt_const hslit).contDiffAt
  exact (hcpow.restrict_scalars ℝ).comp u hlin.contDiffAt

private lemma iteratedDeriv_cpow_rho {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ r : ℕ, ∀ (α : ℂ) (u : ℝ),
      iteratedDeriv r (fun s : ℝ => ((ρ : ℂ) + (s : ℂ) * Complex.I) ^ α) u =
        (∏ j ∈ Finset.range r, (α - (j : ℂ))) * Complex.I ^ r *
          ((ρ : ℂ) + (u : ℂ) * Complex.I) ^ (α - (r : ℂ)) := by
  intro r
  induction r with
  | zero => intro α u; simp
  | succ r ih =>
    intro α u
    rw [iteratedDeriv_succ', show deriv (fun s : ℝ => ((ρ : ℂ) + (s : ℂ) * Complex.I) ^ α) =
      fun s : ℝ => α * Complex.I * ((ρ : ℂ) + (s : ℂ) * Complex.I) ^ (α - 1) from by
        ext s
        have hslit : (ρ : ℂ) + (s : ℂ) * Complex.I ∈ Complex.slitPlane := Or.inl (by simpa using hρ)
        have h1 : HasDerivAt (fun t : ℝ => (ρ : ℂ) + (t : ℂ) * Complex.I) Complex.I s := by
          have ha : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
          simpa using (ha.mul_const Complex.I).const_add (ρ : ℂ)
        have h2 : HasDerivAt (fun t : ℝ => ((ρ : ℂ) + (t : ℂ) * Complex.I) ^ α)
            (Complex.I • (α * ((ρ : ℂ) + (s : ℂ) * Complex.I) ^ (α - 1))) s := by
          simpa [Function.comp_def] using
            (Complex.hasStrictDerivAt_cpow_const (c := α) hslit).hasDerivAt.scomp s h1
        rw [h2.deriv, smul_eq_mul]; ring]
    have hcd : ContDiffAt ℝ r (fun s : ℝ => ((ρ : ℂ) + (s : ℂ) * Complex.I) ^ (α - 1)) u :=
      (contDiff_cpow_rho hρ (α - 1)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    rw [iteratedDeriv_const_mul (α * Complex.I) hcd, ih (α - 1) u]
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_succ, pow_succ]
    have hsub : α - 1 - (r : ℂ) = α - ((r : ℂ) + 1) := by ring
    have hprod : ∏ j ∈ Finset.range r, (α - 1 - (j : ℂ)) = ∏ j ∈ Finset.range r, (α - ((j : ℂ) + 1)) := by
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hsub, hprod]; ring

/-- Uniform derivative bound on `(ρ + i u)^{-1/2}` for `ρ > 0`, `u > 0`. -/
lemma cpow_rho_negHalf_iteratedDeriv_le {ρ u : ℝ} (hρ : 0 < ρ) (hu : 0 < u) (r : ℕ) :
    ‖iteratedDeriv r (fun s : ℝ => ((ρ : ℂ) + (s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) u‖ ≤
      (∏ j ∈ Finset.range r, (1 / 2 + (j : ℝ))) * u ^ (-(1 / 2 : ℝ) - (r : ℝ)) := by
  rw [iteratedDeriv_cpow_rho hρ r (-(1 / 2 : ℂ)) u, norm_mul, norm_mul, norm_pow, Complex.norm_I,
    one_pow, mul_one, norm_prod]
  have hprod : ∏ j ∈ Finset.range r, ‖-(1 / 2 : ℂ) - (j : ℂ)‖ = ∏ j ∈ Finset.range r, (1 / 2 + (j : ℝ)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have heq : -(1 / 2 : ℂ) - (j : ℂ) = -(((1 / 2 + (j : ℝ) : ℝ) : ℂ)) := by push_cast; ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hprod]
  have hz : (ρ : ℂ) + (u : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hρ.ne' this
  have hn : u ≤ ‖(ρ : ℂ) + (u : ℂ) * Complex.I‖ := by
    calc u = |((ρ : ℂ) + (u : ℂ) * Complex.I).im| := by simp [abs_of_pos hu]
      _ ≤ _ := Complex.abs_im_le_norm _
  rw [Complex.norm_cpow_of_ne_zero hz]
  have hre : (-(1 / 2 : ℂ) - (r : ℂ)).re = -(1 / 2 : ℝ) - (r : ℝ) := by simp
  have him : (-(1 / 2 : ℂ) - (r : ℂ)).im = 0 := by simp
  rw [hre, him, mul_zero, Real.exp_zero, div_one]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => by positivity)
  exact Real.rpow_le_rpow_of_nonpos hu hn (by linarith [Nat.cast_nonneg (α := ℝ) r])

/-- Recursive constants for `|(v - u² / 4)⁻¹|^{(k)} ≤ C_q k * u^{-2-k}` when `u² / 4 - v ≥ u² / 8`. -/
private def invPhaseConst : ℕ → ℝ
  | 0 => 8
  | 1 => 32
  | k + 2 => 4 * (k + 2 : ℝ) * invPhaseConst (k + 1) + 2 * (k + 2 : ℝ) * (k + 1 : ℝ) * invPhaseConst k

private lemma invPhaseConst_nonneg (k : ℕ) : 0 ≤ invPhaseConst k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => unfold invPhaseConst; norm_num
    | 1 => unfold invPhaseConst; norm_num
    | k + 2 =>
      unfold invPhaseConst
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      positivity

/-- Derivative bounds on `q(u) = (v - u² / 4)⁻¹` on `Ioi U` when `u² / 8 ≤ u² / 4 - v`. -/
private lemma inv_phaseDeriv_iteratedDeriv_le {v U : ℝ} (hU : 0 < U)
    (hph : ∀ u ∈ Ioi U, u ^ 2 / 8 ≤ u ^ 2 / 4 - v) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => (v - s ^ 2 / 4)⁻¹) (Ioi U) ∧
    ∀ k : ℕ, ∀ u ∈ Ioi U,
      |iteratedDeriv k (fun s : ℝ => (v - s ^ 2 / 4)⁻¹) u| ≤ invPhaseConst k * u ^ (-(2 : ℝ) - (k : ℝ)) := by
  let f : ℝ → ℝ := fun s => v - s ^ 2 / 4
  let q : ℝ → ℝ := fun s => (f s)⁻¹
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_const.sub ((contDiff_id.pow 2).div_const 4)
  have hf_ne : ∀ u ∈ Ioi U, f u ≠ 0 := fun u hu => by
    have hu0 : 0 < u := lt_trans hU hu
    have h1 := hph u hu
    dsimp only [f]; nlinarith [sq_pos_of_pos hu0]
  have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q (Ioi U) := hf_cd.contDiffOn.inv hf_ne
  refine ⟨hq_cd, fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u hu
    have hu0 : 0 < u := lt_trans hU hu
    have hfu_abs : u ^ 2 / 8 ≤ |f u| := by
      have h1 := hph u hu
      have h2 : f u ≤ -(u ^ 2 / 8) := by dsimp only [f]; linarith
      rw [abs_of_neg (by nlinarith [sq_pos_of_pos hu0])]
      linarith
    have hq_abs : |q u| ≤ 8 * u ^ (-(2 : ℝ)) := by
      dsimp only [q]
      rw [abs_inv, show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le, Real.rpow_natCast]
      calc |f u|⁻¹ ≤ (u ^ 2 / 8)⁻¹ := inv_anti₀ (by positivity) hfu_abs
        _ = 8 * (u ^ 2)⁻¹ := by field_simp [hu0.ne']
    match k with
    | 0 =>
      simp only [iteratedDeriv_zero, invPhaseConst, Nat.cast_zero, sub_zero]
      exact hq_abs
    | 1 =>
      have hd_f : HasDerivAt f (-(u / 2)) u := by
        dsimp only [f]
        have := ((hasDerivAt_const u v).sub ((hasDerivAt_pow 2 u).div_const 4))
        exact this.congr_deriv (by ring)
      have hd_q : HasDerivAt q (u / 2 * (f u)⁻¹ ^ 2) u := by
        have := hd_f.inv (hf_ne u hu)
        exact this.congr_deriv (by field_simp [hf_ne u hu])
      rw [iteratedDeriv_one, hd_q.deriv, abs_mul, abs_of_pos (by positivity : 0 < u / 2), abs_pow]
      have hsq : |q u| ^ 2 ≤ (8 * u ^ (-(2 : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hq_abs 2
      have hpow : u / 2 * (8 * u ^ (-(2 : ℝ))) ^ 2 = 32 * u ^ (-(2 : ℝ) - ((1 : ℕ) : ℝ)) := by
        have h1 : (u ^ (-(2 : ℝ))) ^ 2 = u ^ (-(4 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
        have h2 : u * u ^ (-(4 : ℝ)) = u ^ (-(3 : ℝ)) := by
          calc u * u ^ (-(4 : ℝ)) = u ^ (1 : ℝ) * u ^ (-(4 : ℝ)) := by rw [Real.rpow_one]
            _ = u ^ ((1 : ℝ) + -(4 : ℝ)) := (Real.rpow_add hu0 _ _).symm
            _ = u ^ (-(3 : ℝ)) := by norm_num
        have h3 : (-(2 : ℝ) - ((1 : ℕ) : ℝ)) = -(3 : ℝ) := by norm_num
        rw [mul_pow, h1, h3]
        calc u / 2 * (8 ^ 2 * u ^ (-(4 : ℝ))) = 32 * (u * u ^ (-(4 : ℝ))) := by ring
          _ = 32 * u ^ (-(3 : ℝ)) := by rw [h2]
      calc u / 2 * |(f u)⁻¹| ^ 2 ≤ u / 2 * (8 * u ^ (-(2 : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = invPhaseConst 1 * u ^ (-(2 : ℝ) - ((1 : ℕ) : ℝ)) := by rw [hpow]; rfl
    | k + 2 =>
      -- Use Leibniz rule on `f * q = 1` in a neighborhood of `u`
      have hfq_ev : (f * q) =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hu] with s hs
        exact mul_inv_cancel₀ (hf_ne s hs)
      have h0 : iteratedDeriv (k + 2) (f * q) u = 0 := by
        rw [hfq_ev.iteratedDeriv_eq (k + 2), iteratedDeriv_succ', show deriv (fun _ : ℝ => (1 : ℝ)) = 0 from by ext; exact deriv_const _ _, iteratedDeriv_const_zero]
      have hf_at : ContDiffAt ℝ (k + 2) f u := hf_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      have hq_at : ContDiffAt ℝ (k + 2) q u :=
        (hq_cd.contDiffAt (isOpen_Ioi.mem_nhds hu)).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [iteratedDeriv_mul hf_at hq_at] at h0
      -- Compute `iteratedDeriv j f u` for `j = 0, 1, 2` and `j ≥ 3`
      have hf1 : iteratedDeriv 1 f u = -(u / 2) := by
        rw [iteratedDeriv_one]; dsimp only [f]
        have hd_pow : HasDerivAt (fun s : ℝ => s ^ 2 / 4) (u / 2) u := by
          simpa [pow_one] using ((hasDerivAt_pow 2 u).div_const 4).congr_deriv (by ring)
        exact ((hasDerivAt_const u v).sub hd_pow).congr_deriv (by ring) |>.deriv
      have hf2 : iteratedDeriv 2 f u = -(1 / 2) := by
        have hd1 : deriv f = fun s => -(s / 2) := funext fun s => by
          dsimp only [f]
          have hd_pow : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (s / 2) s := by
            simpa [pow_one] using ((hasDerivAt_pow 2 s).div_const 4).congr_deriv (by ring)
          exact ((hasDerivAt_const s v).sub hd_pow).congr_deriv (by ring) |>.deriv
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
        exact (((hasDerivAt_id u).div_const 2).neg).deriv
      have hf3 : ∀ j : ℕ, 3 ≤ j → iteratedDeriv j f u = 0 := fun j hj => by
        have hd2 : iteratedDeriv 2 f = fun _ => -(1 / 2 : ℝ) := funext fun s => by
          have hd1 : deriv f = fun t => -(t / 2) := funext fun t => by
            dsimp only [f]
            have hd_pow : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (t / 2) t := by
              simpa [pow_one] using ((hasDerivAt_pow 2 t).div_const 4).congr_deriv (by ring)
            exact ((hasDerivAt_const t v).sub hd_pow).congr_deriv (by ring) |>.deriv
          rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
          exact (((hasDerivAt_id s).div_const 2).neg).deriv
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
        have h30 : iteratedDeriv 3 f = 0 := by
          ext s; rw [iteratedDeriv_succ, hd2]; exact deriv_const s _
        have hm0 : ∀ k : ℕ, iteratedDeriv (3 + k) f = 0 := by
          intro k
          induction k with
          | zero => simpa using h30
          | succ k ihk =>
            ext s; rw [show 3 + (k + 1) = (3 + k) + 1 by omega, iteratedDeriv_succ, ihk]
            exact deriv_const s (0 : ℝ)
        exact congrFun (hm0 m) u
      -- Extract `j = 0, 1, 2` from the sum in `h0`
      have hsum_eq : ∑ j ∈ Finset.range (k + 2 + 1), ((k + 2).choose j : ℝ) * iteratedDeriv j f u *
            iteratedDeriv (k + 2 - j) q u =
          f u * iteratedDeriv (k + 2) q u +
          ((k + 2 : ℕ) : ℝ) * (-(u / 2)) * iteratedDeriv (k + 1) q u +
          (((k + 2).choose 2 : ℕ) : ℝ) * (-(1 / 2)) * iteratedDeriv k q u := by
        have hsub : Finset.range 3 ⊆ Finset.range (k + 2 + 1) := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub (fun j hj hnot => by
          have hj3 : 3 ≤ j := by simp only [Finset.mem_range] at hnot; omega
          rw [hf3 j hj3, mul_zero, zero_mul])]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
          Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero, Nat.choose_one_right, hf1, hf2]
        have hs1 : k + 2 - 1 = k + 1 := by omega
        have hs2 : k + 2 - 2 = k := by omega
        rw [hs1, hs2]
      rw [hsum_eq] at h0
      have hq_k2_eq : iteratedDeriv (k + 2) q u =
          q u * (((k + 2 : ℕ) : ℝ) * (u / 2) * iteratedDeriv (k + 1) q u +
            (((k + 2).choose 2 : ℕ) : ℝ) * (1 / 2) * iteratedDeriv k q u) := by
        dsimp only [q]
        have h1 : f u * iteratedDeriv (k + 2) q u =
            ((k + 2 : ℕ) : ℝ) * (u / 2) * iteratedDeriv (k + 1) q u +
            (((k + 2).choose 2 : ℕ) : ℝ) * (1 / 2) * iteratedDeriv k q u := by linarith only [h0]
        rw [← h1, inv_mul_cancel_left₀ (hf_ne u hu)]
      have hchoose2 : (((k + 2).choose 2 : ℕ) : ℝ) = ((k + 2 : ℝ) * (k + 1 : ℝ)) / 2 := by
        rw [Nat.choose_two_right]
        have heven : 2 ∣ (k + 2) * (k + 2 - 1) := by
          have : k + 2 - 1 = k + 1 := by omega
          rw [this]; exact Nat.even_mul_succ_self (k + 1) |>.two_dvd.imp fun m hm => by linarith
        rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, show k + 2 - 1 = k + 1 by omega]
        push_cast; ring
      have ih1 := ih (k + 1) (by omega) u hu
      have ih2 := ih k (by omega) u hu
      rw [hq_k2_eq, abs_mul]
      have htri : |((k + 2 : ℕ) : ℝ) * (u / 2) * iteratedDeriv (k + 1) q u +
            (((k + 2).choose 2 : ℕ) : ℝ) * (1 / 2) * iteratedDeriv k q u| ≤
          ((k + 2 : ℝ) / 2 * invPhaseConst (k + 1) +
            (k + 2 : ℝ) * (k + 1 : ℝ) / 4 * invPhaseConst k) * u ^ (-(2 : ℝ) - (k : ℝ)) := by
        have hpow1 : u * u ^ (-(2 : ℝ) - ((k + 1 : ℕ) : ℝ)) = u ^ (-(2 : ℝ) - (k : ℝ)) := by
          calc u * u ^ (-(2 : ℝ) - ((k + 1 : ℕ) : ℝ))
              = u ^ (1 : ℝ) * u ^ (-(2 : ℝ) - ((k + 1 : ℕ) : ℝ)) := by rw [Real.rpow_one]
            _ = u ^ ((1 : ℝ) + (-(2 : ℝ) - ((k + 1 : ℕ) : ℝ))) := (Real.rpow_add hu0 _ _).symm
            _ = u ^ (-(2 : ℝ) - (k : ℝ)) := by congr 1; push_cast; ring
        calc _ ≤ |((k + 2 : ℕ) : ℝ) * (u / 2) * iteratedDeriv (k + 1) q u| +
                |(((k + 2).choose 2 : ℕ) : ℝ) * (1 / 2) * iteratedDeriv k q u| := abs_add_le _ _
          _ = ((k + 2 : ℝ) / 2) * u * |iteratedDeriv (k + 1) q u| +
              ((k + 2 : ℝ) * (k + 1 : ℝ) / 4) * |iteratedDeriv k q u| := by
                have h1_abs : |((k + 2 : ℕ) : ℝ) * (u / 2) * iteratedDeriv (k + 1) q u| =
                    ((k + 2 : ℝ) / 2) * u * |iteratedDeriv (k + 1) q u| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by positivity : 0 < u / 2)]
                  push_cast; ring
                have h2_abs : |(((k + 2).choose 2 : ℕ) : ℝ) * (1 / 2) * iteratedDeriv k q u| =
                    ((k + 2 : ℝ) * (k + 1 : ℝ) / 4) * |iteratedDeriv k q u| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                    hchoose2]
                  ring
                rw [h1_abs, h2_abs]
          _ ≤ ((k + 2 : ℝ) / 2) * u * (invPhaseConst (k + 1) * u ^ (-(2 : ℝ) - ((k + 1 : ℕ) : ℝ))) +
              ((k + 2 : ℝ) * (k + 1 : ℝ) / 4) * (invPhaseConst k * u ^ (-(2 : ℝ) - (k : ℝ))) := by gcongr
          _ = ((k + 2 : ℝ) / 2 * invPhaseConst (k + 1)) * (u * u ^ (-(2 : ℝ) - ((k + 1 : ℕ) : ℝ))) +
              ((k + 2 : ℝ) * (k + 1 : ℝ) / 4 * invPhaseConst k) * u ^ (-(2 : ℝ) - (k : ℝ)) := by ring
          _ = ((k + 2 : ℝ) / 2 * invPhaseConst (k + 1) +
                (k + 2 : ℝ) * (k + 1 : ℝ) / 4 * invPhaseConst k) * u ^ (-(2 : ℝ) - (k : ℝ)) := by
                rw [hpow1]; ring
      have hpow_tot : u ^ (-(2 : ℝ)) * u ^ (-(2 : ℝ) - (k : ℝ)) = u ^ (-(2 : ℝ) - ((k + 2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hu0]; congr 1; push_cast; ring
      calc |q u| * |((k + 2 : ℕ) : ℝ) * (u / 2) * iteratedDeriv (k + 1) q u +
              (((k + 2).choose 2 : ℕ) : ℝ) * (1 / 2) * iteratedDeriv k q u|
          ≤ (8 * u ^ (-(2 : ℝ))) * (((k + 2 : ℝ) / 2 * invPhaseConst (k + 1) +
              (k + 2 : ℝ) * (k + 1 : ℝ) / 4 * invPhaseConst k) * u ^ (-(2 : ℝ) - (k : ℝ))) :=
            mul_le_mul hq_abs htri (abs_nonneg _) (by positivity)
        _ = (4 * (k + 2 : ℝ) * invPhaseConst (k + 1) + 2 * (k + 2 : ℝ) * (k + 1 : ℝ) * invPhaseConst k) *
              (u ^ (-(2 : ℝ)) * u ^ (-(2 : ℝ) - (k : ℝ))) := by ring
        _ = invPhaseConst (k + 2) * u ^ (-(2 : ℝ) - ((k + 2 : ℕ) : ℝ)) := by rw [hpow_tot]; rfl

/-! ### 3. `n`-fold oscillatory IBP on `Ioi U` for Gaussian-damped symbols -/

private structure GaussOscSym (n : ℕ) (q B ρ U : ℝ) (g : ℝ → ℂ) : Prop where
  smooth : ContDiffOn ℝ n g (Ioi U)
  bound : ∀ r : ℕ, r ≤ n → ∀ u ∈ Ioi U, ‖iteratedDeriv r g u‖ ≤ B * u ^ (q - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))
  zero_at : ∀ r : ℕ, r < n → Tendsto (iteratedDeriv r g) (𝓝[>] U) (𝓝 0)

private lemma gauss_rpow_integrableOn {U q ρ : ℝ} (hU : 1 ≤ U) (hρ : 0 < ρ) :
    IntegrableOn (fun u : ℝ => u ^ q * Real.exp (-(ρ * u ^ 2 / 8))) (Ioi U) := by
  -- Use `u^q * exp(-ρ u² / 8) ≤ C * u^{-2}` on `Ioi U`
  obtain ⟨k, hk⟩ := exists_nat_gt (q + 2)
  have h1 : ∀ u ∈ Ioi U, u ^ q * Real.exp (-(ρ * u ^ 2 / 8)) ≤
      ((8 / ρ) ^ k * (Nat.factorial k : ℝ)) * u ^ (-(2 : ℝ)) := fun u hu => by
    have hu1 : 1 < u := lt_of_le_of_lt hU hu
    have hu0 : 0 < u := by linarith
    have hx : 0 ≤ ρ * u ^ 2 / 8 := by positivity
    have hexp := Real.pow_div_factorial_le_exp (ρ * u ^ 2 / 8) hx k
    have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hdec : (ρ * u ^ 2 / 8) ^ k * Real.exp (-(ρ * u ^ 2 / 8)) ≤ (Nat.factorial k : ℝ) := by
      rw [Real.exp_neg]
      calc (ρ * u ^ 2 / 8) ^ k * (Real.exp (ρ * u ^ 2 / 8))⁻¹
          = (Nat.factorial k : ℝ) * (((ρ * u ^ 2 / 8) ^ k / (Nat.factorial k : ℝ)) * (Real.exp (ρ * u ^ 2 / 8))⁻¹) := by
            field_simp [hfac.ne']
        _ ≤ (Nat.factorial k : ℝ) * (Real.exp (ρ * u ^ 2 / 8) * (Real.exp (ρ * u ^ 2 / 8))⁻¹) := by gcongr
        _ = (Nat.factorial k : ℝ) := by rw [mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    have hexp_le : Real.exp (-(ρ * u ^ 2 / 8)) ≤ ((8 / ρ) ^ k * (Nat.factorial k : ℝ)) * u ^ (-(2 * (k : ℝ))) := by
      have hpow : (u ^ 2) ^ k = u ^ (2 * (k : ℝ)) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; push_cast; ring
      have heq : (ρ * u ^ 2 / 8) ^ k = (ρ / 8) ^ k * u ^ (2 * (k : ℝ)) := by
        rw [← hpow, ← mul_pow]; congr 1; ring
      rw [heq] at hdec
      have hrp : 0 < (ρ / 8) ^ k * u ^ (2 * (k : ℝ)) := by positivity
      rw [Real.rpow_neg hu0.le]
      calc Real.exp (-(ρ * u ^ 2 / 8))
          = ((ρ / 8) ^ k * u ^ (2 * (k : ℝ)))⁻¹ * ((ρ / 8) ^ k * u ^ (2 * (k : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) := by
            field_simp [hrp.ne']
        _ ≤ ((ρ / 8) ^ k * u ^ (2 * (k : ℝ)))⁻¹ * (Nat.factorial k : ℝ) :=
            mul_le_mul_of_nonneg_left hdec (inv_nonneg.mpr hrp.le)
        _ = ((8 / ρ) ^ k * (Nat.factorial k : ℝ)) * (u ^ (2 * (k : ℝ)))⁻¹ := by
            rw [mul_inv, ← inv_pow, inv_div]; ring
    have hq_le : u ^ q * u ^ (-(2 * (k : ℝ))) ≤ u ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc u ^ q * Real.exp (-(ρ * u ^ 2 / 8))
        ≤ u ^ q * (((8 / ρ) ^ k * (Nat.factorial k : ℝ)) * u ^ (-(2 * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hu0.le _)
      _ = ((8 / ρ) ^ k * (Nat.factorial k : ℝ)) * (u ^ q * u ^ (-(2 * (k : ℝ)))) := by ring
      _ ≤ ((8 / ρ) ^ k * (Nat.factorial k : ℝ)) * u ^ (-(2 : ℝ)) := by gcongr
  have hint : IntegrableOn (fun u : ℝ => ((8 / ρ) ^ k * (Nat.factorial k : ℝ)) * u ^ (-(2 : ℝ))) (Ioi U) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul _
  refine hint.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_))
  · have hcont : ContinuousOn (fun u : ℝ => u ^ q * Real.exp (-(ρ * u ^ 2 / 8))) (Ioi U) :=
      (continuousOn_id.rpow_const fun u hu => Or.inl (by linarith [hu.out] : u ≠ 0)).mul
        (by fun_prop : Continuous fun u : ℝ => Real.exp (-(ρ * u ^ 2 / 8))).continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · have hu0 : 0 < u := lt_of_lt_of_le (by linarith) (le_of_lt hu)
    rw [Real.norm_of_nonneg (by positivity)]; exact h1 u hu

private lemma gauss_rpow_tendsto_zero_atTop {q ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun u : ℝ => u ^ q * Real.exp (-(ρ * u ^ 2 / 8))) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (q + 1)
  have h1 : ∀ᶠ u : ℝ in atTop, 0 ≤ u ^ q * Real.exp (-(ρ * u ^ 2 / 8)) ∧
      u ^ q * Real.exp (-(ρ * u ^ 2 / 8)) ≤ ((8 / ρ) ^ k * (Nat.factorial k : ℝ)) * u ^ (-(1 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    have hu0 : 0 < u := by linarith
    refine ⟨by positivity, ?_⟩
    have hx : 0 ≤ ρ * u ^ 2 / 8 := by positivity
    have hexp := Real.pow_div_factorial_le_exp (ρ * u ^ 2 / 8) hx k
    have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hdec : (ρ * u ^ 2 / 8) ^ k * Real.exp (-(ρ * u ^ 2 / 8)) ≤ (Nat.factorial k : ℝ) := by
      rw [Real.exp_neg]
      calc (ρ * u ^ 2 / 8) ^ k * (Real.exp (ρ * u ^ 2 / 8))⁻¹
          = (Nat.factorial k : ℝ) * (((ρ * u ^ 2 / 8) ^ k / (Nat.factorial k : ℝ)) * (Real.exp (ρ * u ^ 2 / 8))⁻¹) := by
            field_simp [hfac.ne']
        _ ≤ (Nat.factorial k : ℝ) * (Real.exp (ρ * u ^ 2 / 8) * (Real.exp (ρ * u ^ 2 / 8))⁻¹) := by gcongr
        _ = (Nat.factorial k : ℝ) := by rw [mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    have hpow : (u ^ 2) ^ k = u ^ (2 * (k : ℝ)) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; push_cast; ring
    have heq : (ρ * u ^ 2 / 8) ^ k = (ρ / 8) ^ k * u ^ (2 * (k : ℝ)) := by
      rw [← hpow, ← mul_pow]; congr 1; ring
    rw [heq] at hdec
    have hrp : 0 < (ρ / 8) ^ k * u ^ (2 * (k : ℝ)) := by positivity
    have hexp_le : Real.exp (-(ρ * u ^ 2 / 8)) ≤ ((8 / ρ) ^ k * (Nat.factorial k : ℝ)) * u ^ (-(2 * (k : ℝ))) := by
      rw [Real.rpow_neg hu0.le]
      calc Real.exp (-(ρ * u ^ 2 / 8))
          = ((ρ / 8) ^ k * u ^ (2 * (k : ℝ)))⁻¹ * ((ρ / 8) ^ k * u ^ (2 * (k : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) := by
            field_simp [hrp.ne']
        _ ≤ ((ρ / 8) ^ k * u ^ (2 * (k : ℝ)))⁻¹ * (Nat.factorial k : ℝ) :=
            mul_le_mul_of_nonneg_left hdec (inv_nonneg.mpr hrp.le)
        _ = ((8 / ρ) ^ k * (Nat.factorial k : ℝ)) * (u ^ (2 * (k : ℝ)))⁻¹ := by
            rw [mul_inv, ← inv_pow, inv_div]; ring
    have hq_le : u ^ q * u ^ (-(2 * (k : ℝ))) ≤ u ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hu0]
      exact Real.rpow_le_rpow_of_exponent_le hu.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc u ^ q * Real.exp (-(ρ * u ^ 2 / 8))
        ≤ u ^ q * (((8 / ρ) ^ k * (Nat.factorial k : ℝ)) * u ^ (-(2 * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hu0.le _)
      _ = ((8 / ρ) ^ k * (Nat.factorial k : ℝ)) * (u ^ q * u ^ (-(2 * (k : ℝ)))) := by ring
      _ ≤ ((8 / ρ) ^ k * (Nat.factorial k : ℝ)) * u ^ (-(1 : ℝ)) := by gcongr
  have ht : Tendsto (fun u : ℝ => ((8 / ρ) ^ k * (Nat.factorial k : ℝ)) * u ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop zero_lt_one).const_mul ((8 / ρ) ^ k * (Nat.factorial k : ℝ))
  exact squeeze_zero' (h1.mono fun _ h => h.1) (h1.mono fun _ h => h.2) ht

/-- **`n`-fold oscillatory IBP for Gaussian-damped symbols on `Ioi U`** (no Abel limit, no `100 ≤ v`):
if `g` satisfies `GaussOscSym n q B ρ U g` with `q < 3n - 1`, `U ≥ 1`, `ρ > 0`, and
`u²/8 ≤ u²/4 - v` on `Ioi U`, then
`‖∫ u in Ioi U, g u * e^{i (v u - u³/12)}‖ ≤ C * B * U^{q + 1 - 3n}`. -/
private theorem gauss_osc_ibp : ∀ n : ℕ, ∀ q : ℝ, q < 3 * (n : ℝ) - 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v U B ρ : ℝ} {g : ℝ → ℂ},
      1 ≤ U → 0 < ρ → 0 ≤ B →
      (∀ u ∈ Ioi U, u ^ 2 / 8 ≤ u ^ 2 / 4 - v) →
      GaussOscSym n q B ρ U g →
      ‖∫ u in Ioi U, g u * Complex.exp (Complex.I * ((v * u - u ^ 3 / 12 : ℝ) : ℂ))‖ ≤
        C * B * U ^ (q + 1 - 3 * (n : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro q hq
    have hq' : q < -1 := by simpa using hq
    refine ⟨1 / (-q - 1), div_nonneg zero_le_one (by linarith), fun {v U B ρ g} hU hρ hB _ hg => ?_⟩
    have hU0 : 0 < U := by linarith
    have hint : IntegrableOn (fun u : ℝ => B * u ^ q) (Ioi U) :=
      (integrableOn_Ioi_rpow_of_lt hq' hU0).const_mul B
    have hbd : ∀ u ∈ Ioi U, ‖g u * Complex.exp (Complex.I * ((v * u - u ^ 3 / 12 : ℝ) : ℂ))‖ ≤ B * u ^ q := fun u hu => by
      rw [norm_mul, show Complex.I * ((v * u - u ^ 3 / 12 : ℝ) : ℂ) = ((v * u - u ^ 3 / 12 : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      have h0 := hg.bound 0 le_rfl u hu
      simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at h0
      have hexp : Real.exp (-(ρ * u ^ 2 / 8)) ≤ 1 := by
        have hpos : 0 ≤ ρ * u ^ 2 / 8 := by positivity
        exact Real.exp_le_one_iff.mpr (by linarith)
      calc ‖g u‖ ≤ B * u ^ q * Real.exp (-(ρ * u ^ 2 / 8)) := h0
        _ ≤ B * u ^ q * 1 := mul_le_mul_of_nonneg_left hexp (by have : 0 < u := lt_trans hU0 hu; positivity)
        _ = B * u ^ q := mul_one _
    refine (norm_integral_le_of_norm_le hint ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hbd))).trans ?_
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hq' hU0]
    have h1 : -U ^ (q + 1) / (q + 1) = (1 / (-q - 1)) * U ^ (q + 1) := by
      have hne : q + 1 ≠ 0 := by linarith
      have hne' : -q - 1 ≠ 0 := by linarith
      field_simp [hne, hne']; ring
    rw [h1]; simp only [Nat.cast_zero, mul_zero, sub_zero]
    exact le_of_eq (by ring)
  | succ n ih =>
    intro q hq
    obtain ⟨C', hC'0, hC'⟩ := ih (q - 3) (by push_cast at hq; linarith)
    let Kstep : ℝ := ∑ j ∈ Finset.range (n + 2), ((n + 1).choose j : ℝ) * invPhaseConst (n + 1 - j)
    have hKstep0 : 0 ≤ Kstep := Finset.sum_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (invPhaseConst_nonneg _)
    -- Note: for `r ≤ n`, `∑ j ≤ r+1, C(r+1, j) * invPhaseConst(r+1-j) ≤ Kmax`
    let Kmax : ℝ := ∑ r ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.range (r + 2), ((r + 1).choose j : ℝ) * invPhaseConst (r + 1 - j)
    have hKmax0 : 0 ≤ Kmax := Finset.sum_nonneg fun r _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (invPhaseConst_nonneg _)
    refine ⟨C' * Kmax, mul_nonneg hC'0 hKmax0, fun {v U B ρ g} hU hρ hB hph hg => ?_⟩
    have hU0 : 0 < U := by linarith
    obtain ⟨hq_cd, hq_bd⟩ := inv_phaseDeriv_iteratedDeriv_le hU0 hph
    let Φ : ℝ → ℝ := fun s => v * s - s ^ 3 / 12
    have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (v - s ^ 2 / 4) s := fun s => by
      dsimp only [Φ]
      exact (((hasDerivAt_id s).const_mul v).sub ((hasDerivAt_pow 3 s).div_const 12)).congr_deriv (by ring)
    have hΦ'_eq : deriv Φ = fun s => v - s ^ 2 / 4 := funext fun s => (hΦ_deriv s).deriv
    let g1 : ℝ → ℂ := fun s => -deriv (fun t => g t / (Complex.I * ((1 : ℝ) : ℂ) * ((deriv Φ t : ℝ) : ℂ))) s
    -- Note `g t / (I * 1 * (v - t²/4)) = (-I) * (g t * ((v - t²/4)⁻¹ : ℂ))`
    have hg1_eq : EqOn g1 (fun s => Complex.I * deriv (fun t => g t * (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) s) (Ioi U) := by
      intro s hs
      dsimp only [g1]
      have hev : (fun t => g t / (Complex.I * ((1 : ℝ) : ℂ) * ((deriv Φ t : ℝ) : ℂ))) =ᶠ[𝓝 s]
          fun t => (-Complex.I) * (g t * (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) := by
        filter_upwards with t
        rw [hΦ'_eq, Complex.ofReal_one, mul_one, Complex.ofReal_inv, div_eq_mul_inv, mul_inv,
          Complex.inv_I]; ring
      rw [hev.deriv_eq, deriv_const_mul_field]; ring
    -- Prove `GaussOscSym n (q - 3) (Kmax * B) ρ U g1`
    have hqC_cd : ContDiffOn ℝ (n + 1 : ℕ) (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) (Ioi U) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hq_cd).of_le (WithTop.coe_le_coe.mpr le_top)
    have hprod_cd : ContDiffOn ℝ (n + 1 : ℕ) (fun t : ℝ => g t * (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) (Ioi U) :=
      hg.smooth.mul hqC_cd
    have hg1_cd : ContDiffOn ℝ n g1 (Ioi U) := by
      have h1 : ContDiffOn ℝ n (fun s => Complex.I * deriv (fun t => g t * (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) s) (Ioi U) :=
        contDiffOn_const.mul (hprod_cd.deriv_of_isOpen isOpen_Ioi (by norm_cast))
      exact h1.congr hg1_eq
    have hg1_iter : ∀ r : ℕ, r ≤ n → ∀ u ∈ Ioi U,
        iteratedDeriv r g1 u = Complex.I * iteratedDeriv (r + 1) (fun t => g t * (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) u := by
      intro r hr u hu
      have hev : g1 =ᶠ[𝓝 u] fun s => Complex.I * deriv (fun t => g t * (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) s := by
        filter_upwards [isOpen_Ioi.mem_nhds hu] with s hs using hg1_eq hs
      have hcd_d : ContDiffAt ℝ r (deriv (fun t => g t * (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ))) u :=
        ((hprod_cd.deriv_of_isOpen isOpen_Ioi (m := (n : WithTop ℕ∞)) (by norm_cast)).contDiffAt
          (isOpen_Ioi.mem_nhds hu)).of_le (by exact_mod_cast hr)
      rw [hev.iteratedDeriv_eq r, iteratedDeriv_const_mul Complex.I hcd_d, ← iteratedDeriv_succ']
    have hg1_bd : ∀ r : ℕ, r ≤ n → ∀ u ∈ Ioi U,
        ‖iteratedDeriv r g1 u‖ ≤ (Kmax * B) * u ^ ((q - 3) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8)) := by
      intro r hr u hu
      have hu0 : 0 < u := lt_trans hU0 hu
      rw [hg1_iter r hr u hu, norm_mul, Complex.norm_I, one_mul]
      have hg_at : ContDiffAt ℝ (r + 1) g u :=
        (hg.smooth.contDiffAt (isOpen_Ioi.mem_nhds hu)).of_le (by exact_mod_cast Nat.succ_le_succ hr)
      have hq_at : ContDiffAt ℝ (r + 1) (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) u :=
        (hqC_cd.contDiffAt (isOpen_Ioi.mem_nhds hu)).of_le (by exact_mod_cast Nat.succ_le_succ hr)
      change ‖iteratedDeriv (r + 1) (g * fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) u‖ ≤ _
      rw [iteratedDeriv_mul hg_at hq_at]
      have hterm : ∀ j ∈ Finset.range (r + 2),
          ‖(((r + 1).choose j : ℕ) : ℂ) * iteratedDeriv j g u *
            iteratedDeriv (r + 1 - j) (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) u‖ ≤
          (((r + 1).choose j : ℝ) * invPhaseConst (r + 1 - j)) *
            (B * u ^ ((q - 3) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) := by
        intro j hj
        have hj_le : j ≤ r + 1 := by simp only [Finset.mem_range] at hj; omega
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have hb1 := hg.bound j (by omega) u hu
        have hq_at_R : ContDiffAt ℝ (r + 1 - j) (fun t : ℝ => (v - t ^ 2 / 4)⁻¹) u :=
          (hq_cd.contDiffAt (isOpen_Ioi.mem_nhds hu)).of_le (WithTop.coe_le_coe.mpr le_top)
        have hb2 : ‖iteratedDeriv (r + 1 - j) (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) u‖ ≤
            invPhaseConst (r + 1 - j) * u ^ (-(2 : ℝ) - ((r + 1 - j : ℕ) : ℝ)) := by
          rw [norm_iteratedDeriv_ofReal (fun t : ℝ => (v - t ^ 2 / 4)⁻¹) (r + 1 - j) u hq_at_R, Real.norm_eq_abs]
          exact hq_bd (r + 1 - j) u hu
        have hpow : u ^ (q - (j : ℝ)) * u ^ (-(2 : ℝ) - ((r + 1 - j : ℕ) : ℝ)) = u ^ ((q - 3) - (r : ℝ)) := by
          rw [← Real.rpow_add hu0]; congr 1
          rw [Nat.cast_sub hj_le]; push_cast; ring
        calc ((r + 1).choose j : ℝ) * ‖iteratedDeriv j g u‖ *
              ‖iteratedDeriv (r + 1 - j) (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) u‖
            ≤ ((r + 1).choose j : ℝ) * (B * u ^ (q - (j : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) *
              (invPhaseConst (r + 1 - j) * u ^ (-(2 : ℝ) - ((r + 1 - j : ℕ) : ℝ))) := by gcongr
          _ = (((r + 1).choose j : ℝ) * invPhaseConst (r + 1 - j)) *
              (B * (u ^ (q - (j : ℝ)) * u ^ (-(2 : ℝ) - ((r + 1 - j : ℕ) : ℝ))) * Real.exp (-(ρ * u ^ 2 / 8))) := by ring
          _ = (((r + 1).choose j : ℝ) * invPhaseConst (r + 1 - j)) *
              (B * u ^ ((q - 3) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) := by rw [hpow]
      have hr_mem : r ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hK_le : (∑ j ∈ Finset.range (r + 2), ((r + 1).choose j : ℝ) * invPhaseConst (r + 1 - j)) ≤ Kmax :=
        Finset.single_le_sum (f := fun m => ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) * invPhaseConst (m + 1 - j))
          (fun m _ => Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (invPhaseConst_nonneg _)) hr_mem
      calc ‖∑ j ∈ Finset.range (r + 1 + 1), _‖
          ≤ ∑ j ∈ Finset.range (r + 2), ‖(((r + 1).choose j : ℕ) : ℂ) * iteratedDeriv j g u *
              iteratedDeriv (r + 1 - j) (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) u‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (r + 2), (((r + 1).choose j : ℝ) * invPhaseConst (r + 1 - j)) *
              (B * u ^ ((q - 3) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) := Finset.sum_le_sum hterm
        _ = (∑ j ∈ Finset.range (r + 2), ((r + 1).choose j : ℝ) * invPhaseConst (r + 1 - j)) *
              (B * u ^ ((q - 3) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) := (Finset.sum_mul _ _ _).symm
        _ ≤ Kmax * (B * u ^ ((q - 3) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) :=
              mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = (Kmax * B) * u ^ ((q - 3) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8)) := by ring
    have hg1_zero : ∀ r : ℕ, r < n → Tendsto (iteratedDeriv r g1) (𝓝[>] U) (𝓝 0) := by
      intro r hr
      -- `q` is smooth at `U` too because `U²/4 - v ≥ U²/8 > 0` (by continuity of `u ↦ u²/8 ≤ u²/4 - v`)
      have hU_ph : U ^ 2 / 8 ≤ U ^ 2 / 4 - v := by
        have h1 : Tendsto (fun u : ℝ => u ^ 2 / 8) (𝓝[>] U) (𝓝 (U ^ 2 / 8)) :=
          ((continuous_id.pow 2).div_const 8).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun u : ℝ => u ^ 2 / 4 - v) (𝓝[>] U) (𝓝 (U ^ 2 / 4 - v)) :=
          (((continuous_id.pow 2).div_const 4).sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact le_of_tendsto_of_tendsto h1 h2 (eventually_nhdsWithin_of_forall hph)
      have hfU_ne : v - U ^ 2 / 4 ≠ 0 := by nlinarith [sq_pos_of_pos hU0]
      have hS_open : IsOpen {t : ℝ | v - t ^ 2 / 4 ≠ 0} :=
        isOpen_ne.preimage (by fun_prop : Continuous fun t : ℝ => v - t ^ 2 / 4)
      have hqS_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ))
          {t : ℝ | v - t ^ 2 / 4 ≠ 0} :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((contDiff_const.sub ((contDiff_id.pow 2).div_const 4)).contDiffOn.inv fun t ht => ht)
      have hlim_sum : Tendsto (fun u => Complex.I * ∑ j ∈ Finset.range (r + 2),
          (((r + 1).choose j : ℕ) : ℂ) * iteratedDeriv j g u *
            iteratedDeriv (r + 1 - j) (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) u) (𝓝[>] U) (𝓝 0) := by
        have hterm_lim : ∀ j ∈ Finset.range (r + 2),
            Tendsto (fun u => (((r + 1).choose j : ℕ) : ℂ) * iteratedDeriv j g u *
              iteratedDeriv (r + 1 - j) (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) u) (𝓝[>] U) (𝓝 0) := by
          intro j hj
          have hj_lt : j < n + 1 := by simp only [Finset.mem_range] at hj; omega
          have h1 : Tendsto (fun u => (((r + 1).choose j : ℕ) : ℂ) * iteratedDeriv j g u) (𝓝[>] U) (𝓝 0) := by
            simpa [mul_zero] using (hg.zero_at j hj_lt).const_mul (((r + 1).choose j : ℕ) : ℂ)
          have h2 : Tendsto (iteratedDeriv (r + 1 - j) (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ))) (𝓝[>] U)
              (𝓝 (iteratedDeriv (r + 1 - j) (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) U)) := by
            have hcontW : ContinuousOn (iteratedDerivWithin (r + 1 - j)
                (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) {t : ℝ | v - t ^ 2 / 4 ≠ 0})
                {t : ℝ | v - t ^ 2 / 4 ≠ 0} :=
              hqS_cd.continuousOn_iteratedDerivWithin (WithTop.coe_le_coe.mpr le_top) hS_open.uniqueDiffOn
            have hcont : ContinuousOn (iteratedDeriv (r + 1 - j)
                (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ))) {t : ℝ | v - t ^ 2 / 4 ≠ 0} :=
              hcontW.congr fun t ht => (iteratedDerivWithin_eq_iteratedDeriv hS_open.uniqueDiffOn
                ((hqS_cd.contDiffAt (hS_open.mem_nhds ht)).of_le (WithTop.coe_le_coe.mpr le_top)) ht).symm
            exact (hcont.continuousAt (hS_open.mem_nhds hfU_ne)).tendsto.mono_left nhdsWithin_le_nhds
          simpa [zero_mul] using h1.mul h2
        have hsum_lim : ∀ s : Finset ℕ, (∀ j ∈ s,
            Tendsto (fun u => (((r + 1).choose j : ℕ) : ℂ) * iteratedDeriv j g u *
              iteratedDeriv (r + 1 - j) (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) u) (𝓝[>] U) (𝓝 0)) →
            Tendsto (fun u => ∑ j ∈ s, (((r + 1).choose j : ℕ) : ℂ) * iteratedDeriv j g u *
              iteratedDeriv (r + 1 - j) (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) u) (𝓝[>] U) (𝓝 0) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hs
            simp_rw [Finset.sum_insert ha]
            simpa [add_zero] using (hs a (Finset.mem_insert_self a s)).add
              (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
        simpa [mul_zero] using (hsum_lim _ hterm_lim).const_mul Complex.I
      refine hlim_sum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [hg1_iter r hr.le u hu]
      congr 1
      have hg_at : ContDiffAt ℝ (r + 1) g u :=
        (hg.smooth.contDiffAt (isOpen_Ioi.mem_nhds hu)).of_le (by exact_mod_cast Nat.succ_le_succ hr.le)
      have hq_at : ContDiffAt ℝ (r + 1) (fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) u :=
        (hqC_cd.contDiffAt (isOpen_Ioi.mem_nhds hu)).of_le (by exact_mod_cast Nat.succ_le_succ hr.le)
      change _ = iteratedDeriv (r + 1) (g * fun t : ℝ => (((v - t ^ 2 / 4)⁻¹ : ℝ) : ℂ)) u
      exact (iteratedDeriv_mul hg_at hq_at).symm
    have hg1_sym : GaussOscSym n (q - 3) (Kmax * B) ρ U g1 := ⟨hg1_cd, hg1_bd, hg1_zero⟩
    -- Apply `ibp_osc_Ioi` with `c = 1`, `Φ(u) = v * u - u³ / 12`
    have hibp : ∫ u in Ioi U, g u * Complex.exp (Complex.I * ((v * u - u ^ 3 / 12 : ℝ) : ℂ)) =
        ∫ u in Ioi U, g1 u * Complex.exp (Complex.I * ((v * u - u ^ 3 / 12 : ℝ) : ℂ)) := by
      have h1 : ∀ u : ℝ, Complex.exp (Complex.I * ((v * u - u ^ 3 / 12 : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (((1 : ℝ) * Φ u : ℝ) : ℂ)) := fun u => by simp [Φ]
      simp_rw [h1]
      refine ibp_osc_Ioi (r := U) (c := 1) one_ne_zero (g := g) (Φ := Φ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro u hu
        exact ((hg.smooth.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by norm_cast))
      · intro u _; exact (hΦ_deriv u).differentiableAt
      · intro u _; rw [hΦ'_eq]; fun_prop
      · intro u hu; rw [hΦ'_eq]; have := hph u hu; have hu0 := lt_trans hU0 hu; nlinarith [sq_pos_of_pos hu0]
      · refine ((gauss_rpow_integrableOn (U := U) (q := q) hU hρ).const_mul B).mono' ?_
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_))
        · exact (hg.smooth.continuousOn.mul (by fun_prop : Continuous fun u =>
            Complex.exp (Complex.I * (((1 : ℝ) * Φ u : ℝ) : ℂ))).continuousOn).aestronglyMeasurable measurableSet_Ioi
        · rw [norm_mul, show Complex.I * (((1 : ℝ) * Φ u : ℝ) : ℂ) = (((1 : ℝ) * Φ u : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have h0 := hg.bound 0 (Nat.zero_le _) u hu
          simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at h0
          simpa [mul_assoc] using h0
      · refine ((gauss_rpow_integrableOn (U := U) (q := q - 3) hU hρ).const_mul (Kmax * B)).mono' ?_
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_))
        · exact (hg1_cd.continuousOn.mul (by fun_prop : Continuous fun u =>
            Complex.exp (Complex.I * (((1 : ℝ) * Φ u : ℝ) : ℂ))).continuousOn).aestronglyMeasurable measurableSet_Ioi
        · rw [norm_mul, show Complex.I * (((1 : ℝ) * Φ u : ℝ) : ℂ) = (((1 : ℝ) * Φ u : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have h0 := hg1_bd 0 (Nat.zero_le _) u hu
          simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at h0
          simpa [g1, mul_assoc] using h0
      · -- Limit at `U⁺` is `0`
        have hU_ph : U ^ 2 / 8 ≤ U ^ 2 / 4 - v := by
          have h1 : Tendsto (fun u : ℝ => u ^ 2 / 8) (𝓝[>] U) (𝓝 (U ^ 2 / 8)) :=
            ((continuous_id.pow 2).div_const 8).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have h2 : Tendsto (fun u : ℝ => u ^ 2 / 4 - v) (𝓝[>] U) (𝓝 (U ^ 2 / 4 - v)) :=
            (((continuous_id.pow 2).div_const 4).sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          exact le_of_tendsto_of_tendsto h1 h2 (eventually_nhdsWithin_of_forall hph)
        have hfU_ne : Complex.I * ((1 : ℝ) : ℂ) * ((v - U ^ 2 / 4 : ℝ) : ℂ) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by norm_num)) ?_
          exact Complex.ofReal_ne_zero.mpr (by nlinarith [sq_pos_of_pos hU0])
        have hnum : Tendsto g (𝓝[>] U) (𝓝 0) := by simpa using hg.zero_at 0 (Nat.succ_pos n)
        have hden : Tendsto (fun u => Complex.I * ((1 : ℝ) : ℂ) * ((deriv Φ u : ℝ) : ℂ)) (𝓝[>] U)
            (𝓝 (Complex.I * ((1 : ℝ) : ℂ) * ((v - U ^ 2 / 4 : ℝ) : ℂ))) := by
          rw [hΦ'_eq]
          exact ((by fun_prop : Continuous fun u : ℝ =>
            Complex.I * ((1 : ℝ) : ℂ) * ((v - u ^ 2 / 4 : ℝ) : ℂ)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        have hquot := hnum.div hden hfU_ne
        rw [zero_div] at hquot
        exact hquot.congr fun u => by simp [Pi.div_apply]
      · -- Limit at `atTop` is `0`
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbd_top : ∀ᶠ u : ℝ in atTop,
            0 ≤ ‖g u / (Complex.I * ((1 : ℝ) : ℂ) * ((deriv Φ u : ℝ) : ℂ))‖ ∧
            ‖g u / (Complex.I * ((1 : ℝ) : ℂ) * ((deriv Φ u : ℝ) : ℂ))‖ ≤
              (8 * B) * (u ^ (q - 2) * Real.exp (-(ρ * u ^ 2 / 8))) := by
          filter_upwards [eventually_gt_atTop U] with u hu
          have hu0 : 0 < u := lt_trans hU0 hu
          refine ⟨norm_nonneg _, ?_⟩
          rw [hΦ'_eq, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.ofReal_one, norm_one,
            one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have h0 := hg.bound 0 (Nat.zero_le _) u hu
          simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at h0
          have hden : u ^ 2 / 8 ≤ |v - u ^ 2 / 4| := by
            have h1 := hph u hu
            rw [abs_of_neg (by nlinarith [sq_pos_of_pos hu0])]; linarith
          have hpow : u ^ q / (u ^ 2 / 8) = 8 * u ^ (q - 2) := by
            rw [Real.rpow_sub hu0, Real.rpow_two]; field_simp [hu0.ne']
          calc ‖g u‖ / |v - u ^ 2 / 4|
              ≤ (B * u ^ q * Real.exp (-(ρ * u ^ 2 / 8))) / (u ^ 2 / 8) :=
                div_le_div₀ (by positivity) h0 (by positivity) hden
            _ = B * (u ^ q / (u ^ 2 / 8)) * Real.exp (-(ρ * u ^ 2 / 8)) := by ring
            _ = (8 * B) * (u ^ (q - 2) * Real.exp (-(ρ * u ^ 2 / 8))) := by rw [hpow]; ring
        exact squeeze_zero' (hbd_top.mono fun _ h => h.1) (hbd_top.mono fun _ h => h.2)
          (by simpa [mul_zero] using (gauss_rpow_tendsto_zero_atTop (q := q - 2) hρ).const_mul (8 * B))
    rw [hibp]
    have hstep := hC' hU hρ (mul_nonneg hKmax0 hB) hph hg1_sym
    have hexp_eq : (q - 3) + 1 - 3 * (n : ℝ) = q + 1 - 3 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp_eq] at hstep
    calc _ ≤ C' * (Kmax * B) * U ^ (q + 1 - 3 * ((n + 1 : ℕ) : ℝ)) := hstep
      _ = (C' * Kmax) * B * U ^ (q + 1 - 3 * ((n + 1 : ℕ) : ℝ)) := by ring

/-! ### 4. Headline theorem: cutoff tail `HhatMidCutoffTailStmt h` (`O(c^{-5/2})`) -/

set_option maxHeartbeats 800000 in
/-- **Step 3a: Cutoff tail `O(c^{-5/2})` on the `ĥ` middle band** (`fct:ce-band`, line 1882):
for every `K₄ ≥ 1`, CE datum `h : FctWarpSolveStmtK .ce K4`, and **every `S_w > 0`**,
the regularised Bleistein cutoff tail `(1 - χ_ext) * hhatBleinInt` contributes at most
`C * c^{-5/2}` (in fact `O(c^{-21/8})`) to `(hhatWarpC h c L).re` on
`π² S_w c^{-2/3} ≤ L ≤ ¾ physDelta c`. -/
theorem hhatMid_cutoff_tail {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    HhatMidCutoffTailStmt h := by
  intro S_w hSw
  obtain ⟨C_B, c_B, hCB0, hcB15, hcoeff⟩ := hhatMid_bleistein_coeff_bounds hK4 h hSw
  obtain ⟨Cχ, cχ, hB2⟩ := fctInnerB2 outerChiIn_cutoff (pbKV_nonnegK .ce)
  obtain ⟨C_ibp, hCibp0, hIbp⟩ := gauss_osc_ibp 8 (-(1 / 2 : ℝ)) (by norm_num)
  -- Collect polynomial-Gaussian symbol constants for `0 ≤ r ≤ 8`
  choose M_g hMg_nn hMg using poly_gauss_iteratedDeriv_le
  set M_g8 : ℝ := ∑ r ∈ Finset.range 9, M_g r
  have hMg8_nn : 0 ≤ M_g8 := Finset.sum_nonneg fun r _ => hMg_nn r
  have hMg_le : ∀ r : ℕ, r ≤ 8 → M_g r ≤ M_g8 := fun r hr =>
    Finset.single_le_sum (fun j _ => hMg_nn j) (Finset.mem_range.mpr (by omega))
  set M_p8 : ℝ := ∑ r ∈ Finset.range 9, ∏ j ∈ Finset.range r, (1 / 2 + (j : ℝ))
  have hMp8_nn : 0 ≤ M_p8 := Finset.sum_nonneg fun r _ => Finset.prod_nonneg fun j _ => by positivity
  have hMp_le : ∀ r : ℕ, r ≤ 8 → (∏ j ∈ Finset.range r, (1 / 2 + (j : ℝ))) ≤ M_p8 := fun r hr =>
    Finset.single_le_sum (f := fun m : ℕ => ∏ j ∈ Finset.range m, (1 / 2 + (j : ℝ)))
      (fun m _ => Finset.prod_nonneg fun j _ => by positivity) (Finset.mem_range.mpr (by omega))
  set B_χ : ℝ := max Cχ 1
  have hBχ_pos : 0 < B_χ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Total symbol constant `B_tot` for `g = (1 - chiExt) * ((ρ + i u)^{-1/2} * ((1 + A u² + i B u) * e^{-ρ u²/4}))`
  set B_ker : ℝ := (2 : ℝ) ^ 8 * M_p8 * M_g8
  set B_tot : ℝ := (2 : ℝ) ^ 8 * B_χ * B_ker
  have hBker0 : 0 ≤ B_ker := by positivity
  have hBtot0 : 0 ≤ B_tot := by positivity
  set v_min : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (π ^ 2 * S_w)
  have hvmin_pos : 0 < v_min := by have := Real.pi_pos; positivity
  -- Threshold `c₀` so that `|B| ≤ √ρ`
  have hev : ∀ᶠ c : ℝ in atTop,
      (15000 : ℝ) ≤ c ∧ c_B ≤ c ∧ cχ ≤ c ∧
      (C_B / Real.sqrt v_min) * c ^ (-(2 / 3 : ℝ)) ≤ 1 := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and (eventually_ge_atTop _) ?_))
    have ht0 : Tendsto (fun c : ℝ => (C_B / Real.sqrt v_min) * c ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul
        (C_B / Real.sqrt v_min)
    exact ht0.eventually (Iic_mem_nhds zero_lt_one)
  obtain ⟨c1, hc1⟩ := eventually_atTop.mp hev
  set C_out : ℝ := ((π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1.08) *
    (C_ibp * B_tot * (2.7 : ℝ) ^ (-(47 / 2 : ℝ)))
  refine ⟨C_out, max 15000 c1, by positivity, le_max_left _ _, fun {c L} hc hL_lo hL_hi => ?_⟩
  obtain ⟨hc15, hc_B, hcχ, hB_cond⟩ := hc1 c ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc15]
  have hc1_ge : 1 ≤ c := by linarith only [hc15]
  obtain ⟨hg, _, hα1_lo, _, _, _, hA_le0, _, _, _, _, hB_bd2⟩ := hcoeff hc_B hL_lo hL_hi
  set L1 := fctWarpL1K .ce h (-1) c
  set α := fctWarpAlphaK .ce h (-1) c
  set V := concreteInnerVK .ce K4 (-1) c L α
  set ρ := hhatMidRho K4 c L α
  set û := winUhatK .ce K4 (-1) c α L
  set v := -û
  set x := û + ρ ^ 2 / 4
  set A := hhatMidCoeffA K4 c L1 α L
  set B := hhatMidCoeffB K4 c L1 α L
  have hV0_pos : 0 < V 0 := by linarith only [hg.hV0_lo]
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; unfold hhatMidRho; positivity
  have hv_pos : 0 < v := hg.hv_pos
  -- 1. Check `|A| ≤ 3 * ρ` and `|B| ≤ √ρ`
  have hρ_lo : c ^ (-(2 / 3 : ℝ)) ≤ ρ := by
    dsimp only [ρ]; unfold hhatMidRho
    have h2 : (1.5 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := by
      have h3 : (1.5 : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
      linarith
    have hV0_hi : V 0 ≤ 1.08 := hg.hV0_hi
    calc c ^ (-(2 / 3 : ℝ)) = 1 * c ^ (-(2 / 3 : ℝ)) := (one_mul _).symm
      _ ≤ (1.5 / 1.08) * c ^ (-(2 / 3 : ℝ)) := by gcongr; norm_num
      _ ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) / V 0) * c ^ (-(2 / 3 : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) / V 0 := by ring
  have hA_le_3ρ : |A| ≤ 3 * ρ := by
    have hmul := hhatMidAlpha1_mul_atil (K4 := K4) (c := c) (L1 := L1) (α := α) (L := L) hc0 hv_pos
    dsimp only at hmul
    have hu0_sq : hhatMidSaddleU K4 c L α ^ 2 = 4 * v := by
      unfold hhatMidSaddleU; rw [mul_pow, Real.sq_sqrt hv_pos.le]; ring
    have hA4v : -(3 * L) ≤ A * (4 * v) := by rw [← hu0_sq, hmul.2.2.1, ← hmul.1]; exact hα1_lo
    have hv_lo_L : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L ≤ v := hg.hv_comp.1
    have hL0 : 0 < L := lt_of_lt_of_le (by have := Real.pi_pos; positivity) hL_lo
    have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
    have h2inv : (2 : ℝ) ^ (-(2 / 3 : ℝ)) = ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ := Real.rpow_neg (by norm_num) _
    have hc_inv : c ^ (-(2 / 3 : ℝ)) = (c ^ (2 / 3 : ℝ))⁻¹ := Real.rpow_neg hc0.le _
    rw [abs_of_nonpos hA_le0]
    have h1 : -A ≤ 3 * L / (4 * v) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * v)]; linarith only [hA4v]
    have h2' : 3 * L / (4 * v) ≤ 3 * c ^ (-(2 / 3 : ℝ)) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * v)]
      calc 3 * L = 3 * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ (2 / 3 : ℝ)) *
              (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * L := by
            rw [h2inv, hc_inv, inv_mul_cancel₀ (by positivity), inv_mul_cancel₀ (by positivity)]; ring
        _ ≤ 3 * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * 2) * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * L := by gcongr
        _ = 3 * c ^ (-(2 / 3 : ℝ)) * (4 * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L)) := by ring
        _ ≤ 3 * c ^ (-(2 / 3 : ℝ)) * (4 * v) := by gcongr
    linarith only [h1, h2', hρ_lo]
  have hB_le_sqrtρ : |B| ≤ Real.sqrt ρ := by
    have hv_min_le : v_min ≤ v := by
      have hc_id : c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hc0]; norm_num
      calc v_min = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) * (π ^ 2 * S_w) := by
            dsimp only [v_min]; rw [hc_id, mul_one]
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * (π ^ 2 * S_w * c ^ (-(2 / 3 : ℝ))) := by ring
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L := by gcongr
        _ ≤ v := hg.hv_comp.1
    have hsqρ : c ^ (-(1 / 3 : ℝ)) ≤ Real.sqrt ρ := by
      have h1 := Real.sqrt_le_sqrt hρ_lo
      rw [Real.sqrt_eq_rpow (c ^ _), ← Real.rpow_mul hc0.le] at h1
      norm_num at h1; exact h1
    have hcinv_split : c⁻¹ = c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num [Real.rpow_neg_one]
    calc |B| ≤ C_B * c⁻¹ / Real.sqrt v := hB_bd2
      _ ≤ C_B * c⁻¹ / Real.sqrt v_min :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hvmin_pos) (Real.sqrt_le_sqrt hv_min_le)
      _ = ((C_B / Real.sqrt v_min) * c ^ (-(2 / 3 : ℝ))) * c ^ (-(1 / 3 : ℝ)) := by rw [hcinv_split]; ring
      _ ≤ 1 * Real.sqrt ρ := mul_le_mul hB_cond hsqρ (by positivity) zero_le_one
      _ = Real.sqrt ρ := one_mul _
  -- 2. Get `FctSymCls 8 0 B_χ (1 - chiExt c V)` and plateau on `[0, fctUstar c]`
  have hb2 := hB2 c hcχ V hg.hjets_V
  have hchi_sym : FctSymCls 8 0 B_χ (fun u => 1 - chiExt c V u) := by
    have hCχ_nn : 0 ≤ max Cχ 0 := le_max_right _ _
    have h1 := one_sub_chiExt_symCls hc1_ge hCχ_nn (hb2.2.2.2.1.mono_B Icc_subset_Ici_self (le_max_left _ _)) hb2.1
    refine h1.mono_B Set.Subset.rfl ?_
    dsimp only [B_χ]; exact max_le (max_le (le_max_left _ _) (by positivity)) (le_max_right _ _)
  have hchi_eq : ∀ u : ℝ, ((1 - hhatMidChiExt K4 c L α u : ℝ) : ℂ) = 1 - chiExt c V u := fun u => by
    unfold hhatMidChiExt chiExt extUc
    rcases lt_trichotomy u (fctUc c) with hlt | rfl | hgt
    · simp [hlt, hlt.le, V]
    · have hz : fctInnerChi outerChiIn c V (fctUc c) = 0 :=
        hb2.1 (fctUc c) ⟨by unfold fctUc; linarith [Real.rpow_pos_of_pos hc0 ((1 : ℝ) / 12)], le_rfl⟩
      simp [hz, V]
    · simp [not_lt.mpr hgt.le, not_le.mpr hgt]
  set U : ℝ := fctUstar c
  have hU_ge1 : 1 ≤ U := by
    dsimp only [U]; unfold fctUstar
    have : (1 : ℝ) ≤ c ^ ((1 : ℝ) / 12) := Real.one_le_rpow hc1_ge (by norm_num)
    linarith
  have hU0 : 0 < U := by linarith
  have hplat : ∀ u ∈ Icc (0 : ℝ) U, (1 : ℂ) - chiExt c V u = 0 := fun u hu => by
    have hle : u ≤ fctUc c := hu.2.trans (by dsimp only [U]; unfold fctUstar fctUc; linarith [Real.rpow_pos_of_pos hc0 ((1 : ℝ) / 12)])
    simp [chiExt, extUc, hle]
    have h1 := hb2.2.2.2.2 u hu
    have : fctInnerChi outerChiIn c V u = 1 := by linarith only [h1]
    rw [this]; simp
  -- 3. Phase lower bound `u²/8 ≤ u²/4 - v` on `Ioi U` (using `L ≤ ¾ δ_L`, so `v ≤ 0.8 c^{1/6}`)
  have hv_le_08 : v ≤ 0.8 * c ^ (1 / 6 : ℝ) := by
    have hδ : physDelta c ≤ π ^ 2 / 12 * c ^ (-(1 / 2 : ℝ)) := by
      have h1 : physDelta c ≤ π ^ 2 / 12 * (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
        unfold physDelta; exact hankelEdgeM_le_sq (Real.rpow_pos_of_pos hc0 _).le
      have hsq : (c ^ (-(1 / 4 : ℝ))) ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
      rwa [hsq] at h1
    have hpi : π ^ 2 < 9.9 := by have := Real.pi_lt_d4; have := Real.pi_pos; nlinarith
    have hL_c : L ≤ 0.62 * c ^ (-(1 / 2 : ℝ)) := by
      have h1 : L ≤ 3 / 4 * (π ^ 2 / 12 * c ^ (-(1 / 2 : ℝ))) := hL_hi.trans (by gcongr)
      have h2 : 3 / 4 * (π ^ 2 / 12) ≤ 0.62 := by linarith
      calc L ≤ (3 / 4 * (π ^ 2 / 12)) * c ^ (-(1 / 2 : ℝ)) := by linarith
        _ ≤ 0.62 * c ^ (-(1 / 2 : ℝ)) := by gcongr
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1.27 := by
      have h3 : (2 * (2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 = 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
      norm_num at this; linarith
    have hc_pow : c ^ (2 / 3 : ℝ) * c ^ (-(1 / 2 : ℝ)) = c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hL0 : 0 ≤ L := le_trans (by have := Real.pi_pos; positivity) hL_lo
    calc v ≤ 2 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L := hg.hv_comp.2
      _ ≤ 1.27 * c ^ (2 / 3 : ℝ) * (0.62 * c ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = (1.27 * 0.62) * (c ^ (2 / 3 : ℝ) * c ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ 0.8 * c ^ (1 / 6 : ℝ) := by rw [hc_pow]; gcongr; norm_num
  have hph_lo : ∀ u ∈ Ioi U, u ^ 2 / 8 ≤ u ^ 2 / 4 - v := fun u hu => by
    have hsq : U ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hU0.le hu.le 2
    have hU_sq : U ^ 2 = 2.7 ^ 2 * c ^ (1 / 6 : ℝ) := by
      dsimp only [U]; unfold fctUstar
      rw [mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc0.le]; norm_num
    have hc16 : 0 < c ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hc0 _
    nlinarith only [hsq, hU_sq, hv_le_08, hc16]
  -- 4. Rewrite the tail integral on `Ioi U` via `hhatRefF_phase`
  let f_cpow : ℝ → ℂ := fun u => ((ρ : ℂ) + (u : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))
  let f_pg : ℝ → ℂ := fun u => (1 + (A : ℂ) * (u : ℂ) ^ 2 + Complex.I * (B : ℂ) * (u : ℂ)) *
    Complex.exp (((-(ρ * u ^ 2 / 4) : ℝ) : ℂ))
  let g_ker : ℝ → ℂ := fun u => f_cpow u * f_pg u
  let g_tot : ℝ → ℂ := fun u => (1 - chiExt c V u) * g_ker u
  have hint_eq : Complex.exp (((-(ρ ^ 3 / 12) : ℝ) : ℂ)) *
        (∫ u in Ioi (0 : ℝ), ((1 - hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u) =
      ∫ u in Ioi U, g_tot u * Complex.exp (Complex.I * ((v * u - u ^ 3 / 12 : ℝ) : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul]
    have hzero_sdiff : ∀ u ∈ Ioi (0 : ℝ) \ Ioi U,
        Complex.exp (((-(ρ ^ 3 / 12) : ℝ) : ℂ)) *
          (((1 - hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u) = 0 := fun u hu => by
      have hle : u ≤ U := not_lt.mp hu.2
      rw [hchi_eq u, hplat u ⟨hu.1.le, hle⟩, zero_mul, mul_zero]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hU0.le) hzero_sdiff]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [hchi_eq u]
    have hph := hhatRefF_phase ρ û u
    have hexp : Complex.exp (((-(ρ ^ 3 / 12) : ℝ) : ℂ)) * Complex.exp ((ρ ^ 3 / 12 : ℝ) : ℂ) = 1 := by
      rw [← Complex.exp_add]; push_cast; simp
    have hph_sign : Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((v * u - u ^ 3 / 12 : ℝ) : ℂ)) := by
      congr 1; dsimp only [v]; push_cast; ring
    unfold hhatBleinInt
    dsimp only [g_tot, g_ker, f_cpow, f_pg, x]
    rw [hph, ← hph_sign]
    unfold hhatKer
    linear_combination ((1 - chiExt c V u) * f_cpow u * f_pg u *
      Complex.exp (-(Complex.I * ((û * u + u ^ 3 / 12 : ℝ) : ℂ)))) * hexp
  -- 5. Verify `GaussOscSym 8 (-1/2) B_tot ρ U g_tot`
  have hf_cpow_cd : ContDiff ℝ (⊤ : ℕ∞) f_cpow := contDiff_cpow_rho hρ_pos (-(1 / 2 : ℂ))
  have hf_pg_cd : ContDiff ℝ (⊤ : ℕ∞) f_pg := by
    dsimp only [f_pg]
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => 1 + (A : ℂ) * (u : ℂ) ^ 2 + Complex.I * (B : ℂ) * (u : ℂ)) :=
      (contDiff_const.add (contDiff_const.mul ((Complex.ofRealCLM.contDiff).pow 2))).add
        (contDiff_const.mul Complex.ofRealCLM.contDiff)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => Complex.exp (((-(ρ * u ^ 2 / 4) : ℝ) : ℂ))) :=
      Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.comp (((contDiff_const.mul (contDiff_id.pow 2)).div_const 4).neg))
    exact h1.mul h2
  have hg_ker_cd : ContDiff ℝ (⊤ : ℕ∞) g_ker := hf_cpow_cd.mul hf_pg_cd
  have hg_ker_bd : ∀ r : ℕ, r ≤ 8 → ∀ u ∈ Ioi U,
      ‖iteratedDeriv r g_ker u‖ ≤ B_ker * u ^ (-(1 / 2 : ℝ) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8)) := by
    intro r hr u hu
    have hu0 : 0 < u := lt_trans hU0 hu
    have h1 : ContDiffAt ℝ r f_cpow u := hf_cpow_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    have h2 : ContDiffAt ℝ r f_pg u := hf_pg_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    change ‖iteratedDeriv r (f_cpow * f_pg) u‖ ≤ _
    rw [iteratedDeriv_mul h1 h2]
    calc ‖∑ j ∈ Finset.range (r + 1), _‖
        ≤ ∑ j ∈ Finset.range (r + 1), ‖((r.choose j : ℕ) : ℂ) * iteratedDeriv j f_cpow u *
            iteratedDeriv (r - j) f_pg u‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
            (M_p8 * M_g8 * u ^ (-(1 / 2 : ℝ) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j ≤ r := by simp only [Finset.mem_range] at hj; omega
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have b1 : ‖iteratedDeriv j f_cpow u‖ ≤ M_p8 * u ^ (-(1 / 2 : ℝ) - (j : ℝ)) :=
            (cpow_rho_negHalf_iteratedDeriv_le hρ_pos hu0 j).trans
              (mul_le_mul_of_nonneg_right (hMp_le j (by omega)) (by positivity))
          have b2 : ‖iteratedDeriv (r - j) f_pg u‖ ≤ M_g8 * u ^ (-((r - j : ℕ) : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8)) :=
            (hMg (r - j) hρ_pos hu0 hA_le_3ρ hB_le_sqrtρ).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hMg_le (r - j) (by omega)) (by positivity))
                (Real.exp_pos _).le)
          have hpow : u ^ (-(1 / 2 : ℝ) - (j : ℝ)) * u ^ (-((r - j : ℕ) : ℝ)) = u ^ (-(1 / 2 : ℝ) - (r : ℝ)) := by
            rw [← Real.rpow_add hu0]; congr 1; rw [Nat.cast_sub hj_le]; ring
          calc (r.choose j : ℝ) * ‖iteratedDeriv j f_cpow u‖ * ‖iteratedDeriv (r - j) f_pg u‖
              ≤ (r.choose j : ℝ) * (M_p8 * u ^ (-(1 / 2 : ℝ) - (j : ℝ))) *
                (M_g8 * u ^ (-((r - j : ℕ) : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) := by gcongr
            _ = (r.choose j : ℝ) * (M_p8 * M_g8 * (u ^ (-(1 / 2 : ℝ) - (j : ℝ)) * u ^ (-((r - j : ℕ) : ℝ))) *
                Real.exp (-(ρ * u ^ 2 / 8))) := by ring
            _ = _ := by rw [hpow]
      _ = (∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ)) *
            (M_p8 * M_g8 * u ^ (-(1 / 2 : ℝ) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ 8 * (M_p8 * M_g8 * u ^ (-(1 / 2 : ℝ) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) := by
          have hsum2 : (∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ)) = (2 : ℝ) ^ r := by
            exact_mod_cast Nat.sum_range_choose r
          rw [hsum2]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity)
      _ = B_ker * u ^ (-(1 / 2 : ℝ) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8)) := by dsimp only [B_ker]; ring
  have hg_tot_cd : ContDiffOn ℝ (8 : ℕ) g_tot (Ioi U) :=
    (hchi_sym.1.mono (Ioi_subset_Ici hU0.le)).mul (hg_ker_cd.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
  have hg_tot_bd : ∀ r : ℕ, r ≤ 8 → ∀ u ∈ Ioi U,
      ‖iteratedDeriv r g_tot u‖ ≤ B_tot * u ^ (-(1 / 2 : ℝ) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8)) := by
    intro r hr u hu
    have hu0 : 0 < u := lt_trans hU0 hu
    have h1 : ContDiffAt ℝ r (fun s => 1 - chiExt c V s) u :=
      (hchi_sym.1.contDiffAt (Ici_mem_nhds hu0)).of_le (by exact_mod_cast hr)
    have h2 : ContDiffAt ℝ r g_ker u := hg_ker_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    change ‖iteratedDeriv r ((fun s => 1 - chiExt c V s) * g_ker) u‖ ≤ _
    rw [iteratedDeriv_mul h1 h2]
    calc ‖∑ j ∈ Finset.range (r + 1), _‖
        ≤ ∑ j ∈ Finset.range (r + 1), ‖((r.choose j : ℕ) : ℂ) * iteratedDeriv j (fun s => 1 - chiExt c V s) u *
            iteratedDeriv (r - j) g_ker u‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
            (B_χ * B_ker * u ^ (-(1 / 2 : ℝ) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j ≤ r := by simp only [Finset.mem_range] at hj; omega
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have h1j : ContDiffAt ℝ j (fun s => 1 - chiExt c V s) u :=
            (hchi_sym.1.contDiffAt (Ici_mem_nhds hu0)).of_le (by exact_mod_cast le_trans hj_le hr)
          have b1 : ‖iteratedDeriv j (fun s => 1 - chiExt c V s) u‖ ≤ B_χ * u ^ (-(j : ℝ)) := by
            have hsym_j := hchi_sym.2 j (by omega) u hu0.le
            rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) h1j hu0.le] at hsym_j
            have hpow : (1 + u) ^ ((0 : ℝ) - (j : ℝ)) ≤ u ^ (-(j : ℝ)) := by
              rw [zero_sub]
              exact Real.rpow_le_rpow_of_nonpos hu0 (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
            exact hsym_j.trans (mul_le_mul_of_nonneg_left hpow hBχ_pos.le)
          have b2 := hg_ker_bd (r - j) (by omega) u hu
          have hpow : u ^ (-(j : ℝ)) * u ^ (-(1 / 2 : ℝ) - ((r - j : ℕ) : ℝ)) = u ^ (-(1 / 2 : ℝ) - (r : ℝ)) := by
            rw [← Real.rpow_add hu0]; congr 1; rw [Nat.cast_sub hj_le]; ring
          calc (r.choose j : ℝ) * ‖iteratedDeriv j (fun s => 1 - chiExt c V s) u‖ * ‖iteratedDeriv (r - j) g_ker u‖
              ≤ (r.choose j : ℝ) * (B_χ * u ^ (-(j : ℝ))) *
                (B_ker * u ^ (-(1 / 2 : ℝ) - ((r - j : ℕ) : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) := by gcongr
            _ = (r.choose j : ℝ) * (B_χ * B_ker * (u ^ (-(j : ℝ)) * u ^ (-(1 / 2 : ℝ) - ((r - j : ℕ) : ℝ))) *
                Real.exp (-(ρ * u ^ 2 / 8))) := by ring
            _ = _ := by rw [hpow]
      _ = (∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ)) *
            (B_χ * B_ker * u ^ (-(1 / 2 : ℝ) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ 8 * (B_χ * B_ker * u ^ (-(1 / 2 : ℝ) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8))) := by
          have hsum2 : (∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ)) = (2 : ℝ) ^ r := by
            exact_mod_cast Nat.sum_range_choose r
          rw [hsum2]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity)
      _ = B_tot * u ^ (-(1 / 2 : ℝ) - (r : ℝ)) * Real.exp (-(ρ * u ^ 2 / 8)) := by dsimp only [B_tot]; ring
  have hg_tot_zero : ∀ r : ℕ, r < 8 → Tendsto (iteratedDeriv r g_tot) (𝓝[>] U) (𝓝 0) := by
    intro r hr
    -- `g_tot` is `C^8` on `Ioi 0` and vanishes identically on `Ioo 0 U`, so `iteratedDeriv r g_tot U = 0`
    have hgt_on : ContDiffOn ℝ (8 : ℕ) g_tot (Ioi 0) :=
      (hchi_sym.1.mono Ioi_subset_Ici_self).mul (hg_ker_cd.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
    have hzero_left : ∀ s ∈ Ioo (0 : ℝ) U, iteratedDeriv r g_tot s = 0 := fun s hs => by
      have hev : g_tot =ᶠ[𝓝 s] (0 : ℝ → ℂ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        dsimp only [g_tot]; rw [hplat t ⟨ht.1.le, ht.2.le⟩, zero_mul]; rfl
      rw [hev.iteratedDeriv_eq r, iteratedDeriv_const_zero]
    have hcont : ContinuousAt (iteratedDeriv r g_tot) U := by
      have hcontW : ContinuousOn (iteratedDerivWithin r g_tot (Ioi 0)) (Ioi 0) :=
        hgt_on.continuousOn_iteratedDerivWithin (by exact_mod_cast hr.le) isOpen_Ioi.uniqueDiffOn
      have hcontOn : ContinuousOn (iteratedDeriv r g_tot) (Ioi 0) :=
        hcontW.congr fun t ht => (iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioi.uniqueDiffOn
          ((hgt_on.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by exact_mod_cast hr.le)) ht).symm
      exact hcontOn.continuousAt (isOpen_Ioi.mem_nhds hU0)
    have hval0 : iteratedDeriv r g_tot U = 0 := by
      have hl : Tendsto (iteratedDeriv r g_tot) (𝓝[<] U) (𝓝 (iteratedDeriv r g_tot U)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hl0 : Tendsto (iteratedDeriv r g_tot) (𝓝[<] U) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsLT hU0] with s hs using (hzero_left s hs).symm)
      exact tendsto_nhds_unique hl hl0
    rw [← hval0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  -- 6. Apply 8-fold IBP and combine with `hhatMidPrefac`
  have hibp_bd := hIbp hU_ge1 hρ_pos hBtot0 hph_lo ⟨hg_tot_cd, hg_tot_bd, hg_tot_zero⟩
  have hpref_pos : 0 < hhatMidPrefac K4 c L α := by unfold hhatMidPrefac; have := Real.pi_pos; have := abs_pos.mpr uctCAi_ne; positivity
  have hpref_hi : hhatMidPrefac K4 c L α ≤ ((π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1.08) *
      c ^ (-(2 / 3 : ℝ)) := by
    unfold hhatMidPrefac
    have h1 : Real.sqrt (V 0) ≤ Real.sqrt 1.08 := Real.sqrt_le_sqrt hg.hV0_hi
    calc (π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) * Real.sqrt (V 0)
        ≤ (π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) * Real.sqrt 1.08 := by gcongr
      _ = _ := by ring
  have hU_pow : U ^ (-(1 / 2 : ℝ) + 1 - 3 * ((8 : ℕ) : ℝ)) = (2.7 : ℝ) ^ (-(47 / 2 : ℝ)) * c ^ (-(47 / 24 : ℝ)) := by
    dsimp only [U]; unfold fctUstar
    rw [show (-(1 / 2 : ℝ) + 1 - 3 * ((8 : ℕ) : ℝ)) = -(47 / 2 : ℝ) by norm_num,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le]
    norm_num
  have hc_comb : c ^ (-(2 / 3 : ℝ)) * c ^ (-(47 / 24 : ℝ)) ≤ c ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_add hc0]
    exact Real.rpow_le_rpow_of_exponent_le hc1_ge (by norm_num)
  have hre_le : |Real.exp (-(ρ ^ 3 / 12)) *
      (∫ u in Ioi (0 : ℝ), ((1 - hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u).re| ≤
      C_ibp * B_tot * (2.7 : ℝ) ^ (-(47 / 2 : ℝ)) * c ^ (-(47 / 24 : ℝ)) := by
    have heq_re : Real.exp (-(ρ ^ 3 / 12)) *
        (∫ u in Ioi (0 : ℝ), ((1 - hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u).re =
        (Complex.exp (((-(ρ ^ 3 / 12) : ℝ) : ℂ)) *
          ∫ u in Ioi (0 : ℝ), ((1 - hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u).re := by
      rw [← Complex.ofReal_exp, Complex.re_ofReal_mul]
    rw [heq_re, hint_eq]
    calc _ ≤ C_ibp * B_tot * U ^ (-(1 / 2 : ℝ) + 1 - 3 * ((8 : ℕ) : ℝ)) :=
          (Complex.abs_re_le_norm _).trans hibp_bd
      _ = C_ibp * B_tot * (2.7 : ℝ) ^ (-(47 / 2 : ℝ)) * c ^ (-(47 / 24 : ℝ)) := by rw [hU_pow]; ring
  dsimp only
  rw [mul_assoc, abs_mul, abs_of_pos hpref_pos]
  calc hhatMidPrefac K4 c L α * |Real.exp (-(ρ ^ 3 / 12)) *
        (∫ u in Ioi (0 : ℝ), ((1 - hhatMidChiExt K4 c L α u : ℝ) : ℂ) * hhatBleinInt ρ x A B u).re|
      ≤ (((π / 4 * |uctCAi|) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1.08) * c ^ (-(2 / 3 : ℝ))) *
          (C_ibp * B_tot * (2.7 : ℝ) ^ (-(47 / 2 : ℝ)) * c ^ (-(47 / 24 : ℝ))) :=
        mul_le_mul hpref_hi hre_le (abs_nonneg _) (by positivity)
    _ = C_out * (c ^ (-(2 / 3 : ℝ)) * c ^ (-(47 / 24 : ℝ))) := by dsimp only [C_out]; ring
    _ ≤ C_out * c ^ (-(5 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hc_comb (by positivity)

/-- info: 'FormalResearch.SignUncertainty.hhatMid_cutoff_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hhatMid_cutoff_tail

end FormalResearch.SignUncertainty
