module

public import Mathlib

/-!
# FIVE-U assembly A4: `sinh²` under a relative change of the width

`sinh_sq_cmp`: for `0 < η ≤ 1/4`, `W ≥ (1 - δ) η²`, `0 ≤ δ ≤ 1`: `(1 - 4δ) sinh²(πη) ≤ sinh²(π√W)`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidSinh

lemma sinh_scale {y ρ : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 - 2 * (1 - ρ)) * Real.sinh y ≤ Real.sinh (ρ * y) := by
  set g : ℝ → ℝ := fun t => Real.sinh t - Real.cosh y * t with hg
  have hanti : AntitoneOn g (Icc 0 y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 y) (by fun_prop) (by fun_prop) (fun t ht => ?_)
    have ht' := interior_subset ht
    have hd : HasDerivAt g (Real.cosh t - Real.cosh y) t := by
      have := (Real.hasDerivAt_sinh t).sub ((hasDerivAt_id t).const_mul (Real.cosh y))
      simp only [mul_one] at this
      exact this
    rw [hd.deriv, sub_nonpos, Real.cosh_le_cosh, abs_of_nonneg ht'.1, abs_of_nonneg hy0]
    exact ht'.2
  have h1 := hanti ⟨by positivity, by nlinarith⟩ ⟨hy0, le_rfl⟩ (by nlinarith : ρ * y ≤ y)
  simp only [hg] at h1
  have hsy : y ≤ Real.sinh y := Real.self_le_sinh_iff.2 hy0
  have hcy : Real.cosh y ≤ 2 := by
    have : Real.cosh y ≤ Real.cosh 1 := by
      rw [Real.cosh_le_cosh, abs_of_nonneg hy0, abs_of_nonneg (by norm_num)]; exact hy1
    have h2 : Real.cosh 1 < 2 := by
      rw [Real.cosh_eq]
      have := Real.exp_one_lt_d9
      have h3 : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
      linarith
    linarith
  have hc0 : 0 ≤ Real.cosh y := (Real.cosh_pos y).le
  have : Real.cosh y * y ≤ 2 * Real.sinh y := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hρ1) (mul_nonneg hc0 hy0), mul_nonneg (sub_nonneg.2 hρ1) (sub_nonneg.2 this)]

lemma sinh_sq_cmp {η W δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hW : (1 - δ) * η ^ 2 ≤ W) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 - 4 * δ) * Real.sinh (π * η) ^ 2 ≤ Real.sinh (π * Real.sqrt W) ^ 2 := by
  have hpi := Real.pi_pos
  have hpi4 : π < 4 := Real.pi_lt_four
  have hs0 : 0 ≤ Real.sinh (π * η) := (Real.sinh_pos_iff.2 (by positivity)).le
  by_cases hd : 1 / 2 < δ
  · nlinarith [sq_nonneg (Real.sinh (π * Real.sqrt W)), sq_nonneg (Real.sinh (π * η))]
  push Not at hd
  set ρ : ℝ := 1 - δ with hρ
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ ≤ 1 := by linarith
  have hsq : ρ * η ≤ Real.sqrt W := by
    have h1 : (ρ * η) ^ 2 ≤ W := by nlinarith [sq_nonneg η, mul_nonneg hρ0 (sq_nonneg η)]
    exact Real.le_sqrt_of_sq_le h1
  have hmono : Real.sinh (π * (ρ * η)) ≤ Real.sinh (π * Real.sqrt W) :=
    Real.sinh_le_sinh.2 (by nlinarith)
  have hy1 : π * η ≤ 1 := by nlinarith
  have hsc := sinh_scale (y := π * η) (ρ := ρ) (by positivity) hy1 hρ0 hρ1
  have e : π * (ρ * η) = ρ * (π * η) := by ring
  rw [e] at hmono
  have h2 : (1 - 2 * δ) * Real.sinh (π * η) ≤ Real.sinh (π * Real.sqrt W) := by
    have : 1 - 2 * (1 - ρ) = 1 - 2 * δ := by rw [hρ]; ring
    rw [this] at hsc; linarith
  have h3 : 0 ≤ (1 - 2 * δ) * Real.sinh (π * η) := mul_nonneg (by linarith) hs0
  have h4 := pow_le_pow_left₀ h3 h2 2
  nlinarith [mul_nonneg (mul_nonneg hδ0 hδ0) (sq_nonneg (Real.sinh (π * η)))]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidSinh.sinh_sq_cmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinh_sq_cmp

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidSinh
