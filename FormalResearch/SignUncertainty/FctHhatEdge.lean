/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatW
public import FormalResearch.SignUncertainty.FctHhatProfileSqrt
public import FormalResearch.SignUncertainty.UctSeedEdgeKW
public import FormalResearch.SignUncertainty.UctCeBandFarRef
public import FormalResearch.SignUncertainty.CtPhaseFar
public import FormalResearch.SignUncertainty.UctOuterGrowth

/-!
# The imaginary-edge factorization `(uct:KW-hhat-edge)` for `W̃_ĥ^{warp}` (`fct:ce-band`, "Band and Airy-window positivity of `ĥ_c`")

`whatMul_edge`: for every real `τ` and `ξ > 0`,
`K₀(iτ, ξ) W̃_ĥ(iτ) = (π²/4)|C_Ai| c^{-5/6} e^{i(cΦ_Ph(τ;L) - θ_-(τ))} · A(τ) · (1/c + iτ)^{-1/2}`, `L = log π²ξ`,
`A(τ) = e^{B_c(iτ)} D(iτ) Φ(1 - iτ) cosh⁻²(πτ/2) √(τ/((6/π²) m'(τ)))`, for any `Φ`, `Dd`.  The proof is exact algebra: `K₀(iτ) = (1-iτ)^{-1/2} e^{B_c(iτ)}
e^{icΦ_Ph}`, `e^{-h(iτ)} = e^{-u_R} e^{-iθ_-} e^{-i arctan τ}`, `(1-iτ)^{-1} e^{-i arctan τ} = (1+τ²)^{-1/2}`, `H_CE(1 - iτ) = π²/(4cosh²(πτ/2))` and
`e^{-u_R(τ)}(1+τ²)^{-1/2} = √(τ/((6/π²) m'(τ)))` (`hhatSqrtProfile_eq_exp_uR`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

lemma uctMderiv_eq_mPrime' {t : ℝ} (ht : 0 < t) : uctMderiv t = CtOuter.mPrime t := by
  have h := FormalResearch.SignUncertainty.CtPhaseFar.mderiv_eq ht
  unfold FormalResearch.SignUncertainty.CtPhaseFar.sj at h
  unfold CtOuter.mPrime
  have hs : Real.sinh (π * t) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  field_simp at h ⊢
  linarith

lemma hhatSqrtProfile_eq_exp_uR (τ : ℝ) :
    hhatSqrtProfile τ = Real.exp (-uR τ) / Real.sqrt (1 + τ ^ 2) := by
  have hpos : ∀ t : ℝ, 0 < t → hhatSqrtProfile t = Real.exp (-uR t) / Real.sqrt (1 + t ^ 2) := by
    intro t ht
    have h1 := exp_uR_mul ht
    have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hmd : uctMderiv t = CtOuter.mPrime t := uctMderiv_eq_mPrime' ht
    have hmp : 0 < CtOuter.mPrime t := mPrime_pos ht
    unfold hhatSqrtProfile
    rw [ite_eq_right ht.ne', abs_of_pos ht, hmd]
    have hq : 0 < 6 / π ^ 2 * CtOuter.mPrime t := by positivity
    rw [show t / (6 / π ^ 2 * CtOuter.mPrime t) = (Real.sqrt t / Real.sqrt (6 / π ^ 2 * CtOuter.mPrime t)) ^ 2 by
      rw [div_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hq.le], Real.sqrt_sq (by positivity), ← h1, Real.exp_neg]
    have he : 0 < Real.exp (uR t) := Real.exp_pos _
    field_simp
  rcases lt_trichotomy τ 0 with h | h | h
  · have := hpos (-τ) (by linarith)
    rw [hhatSqrtProfile_even, uR_neg, neg_sq] at this
    exact this
  · subst h; simp [hhatSqrtProfile, uR_zero]
  · exact hpos τ h

/-- The combined amplitude `A(τ) = e^{B_c(iτ)} D(iτ) Φ(1 - iτ) cosh⁻²(πτ/2) √(τ/((6/π²) m'(τ)))` for a splitting function `Φ` and compensator `Dd`. -/
noncomputable def hhatAmpG (c : ℝ) (Φ Dd : ℂ → ℂ) (τ : ℝ) : ℂ :=
  Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))) * Dd ((τ : ℂ) * Complex.I) *
    Φ (1 - (τ : ℂ) * Complex.I) * (((Real.cosh (π * τ / 2) ^ 2)⁻¹ * hhatSqrtProfile τ : ℝ) : ℂ)

/-- Polynomial bound of `W̃_ĥ^{warp}` on the line `Re ζ = c^{-1/3}` (`c ≥ 8`, so `c^{-1/3} ≤ 1/2`): the `Φ`-factor is `O(1 + |t|)` (`log log` growth),
`D` is bounded, `H_CE(1-ζ)` is bounded on `Re ζ ≤ 1/2`, `e^{-h(ζ)} = O((1+|t|)²)` (`re_outerHbar_ge`), `(1-ζ)^{-1/2} = O(1)`, `(1/c+ζ)^{-1/2} = O(c^{1/6})`. -/
lemma whatMul_line_bound {c : ℝ} (hc : 8 ≤ c) {Φ Dd : ℂ → ℂ} {M B C : ℝ} (hM : 0 ≤ M)
    (hll : ∀ ζ ∈ closedStrip, ‖Φ ζ‖ ≤ M * Real.log (Real.log (4 + |ζ.im|)))
    (hB : ∀ ζ ∈ closedStrip, ‖Dd ζ‖ ≤ B)
    (hC : ∀ ζ ∈ closedStrip, -2 * Real.log (1 + |ζ.im|) - C ≤ (outerHbar ζ).re) (t : ℝ) :
    ‖whatMul c Φ Dd (((c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (|uctCAi| * (4 * M) * |B| * (4 * π ^ 2) * Real.exp C * 2) * c * (1 + |t|) ^ 3 := by
  have hc0 : 0 < c := by linarith
  set σ : ℝ := c ^ (-(1 / 3 : ℝ)) with hσ
  have hσpos : 0 < σ := Real.rpow_pos_of_pos hc0 _
  have hσ3 : σ ^ 3 = c⁻¹ := by
    rw [hσ, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]
    norm_num
  have hσle : σ ≤ 1 / 2 := by
    by_contra hcon
    push Not at hcon
    have h1 : (1 / 2 : ℝ) ^ 3 < σ ^ 3 := pow_lt_pow_left₀ hcon (by norm_num) (by norm_num)
    rw [hσ3] at h1
    have : c⁻¹ ≤ 1 / 8 := by rw [inv_le_comm₀ hc0 (by norm_num)]; linarith
    nlinarith
  set ζ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hζ
  have hre : ζ.re = σ := by simp [hζ]
  have him : ζ.im = t := by simp [hζ]
  have hζS : ζ ∈ closedStrip := ⟨by rw [hre]; exact hσpos.le, by rw [hre]; linarith⟩
  have hwS : (1 - ζ) ∈ closedStrip := ⟨by simp [hre]; linarith, by simp [hre]; linarith⟩
  have hwre : (1 - ζ).re = 1 - σ := by simp [hre]
  have hwim : |(1 - ζ).im| = |t| := by simp [him]
  have hw12 : 1 / 2 ≤ ‖1 - ζ‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [hwre, abs_of_nonneg (by linarith)]; linarith
  have hw0 : 1 - ζ ≠ 0 := fun h => by rw [h] at hw12; simp at hw12; linarith
  have hl : 0 < 1 / c := by positivity
  have hdre : σ ≤ (((1 / c : ℝ) : ℂ) + ζ).re := by simp [hre]; linarith [inv_pos.mpr hc0]
  have hd12 : σ ≤ ‖((1 / c : ℝ) : ℂ) + ζ‖ := hdre.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hd0 : ((1 / c : ℝ) : ℂ) + ζ ≠ 0 := fun h => by rw [h] at hd12; simp at hd12; linarith
  -- the factors
  have f1 : ‖Φ (1 - ζ)‖ ≤ 4 * M * (1 + |t|) := by
    have := splitting_norm_le hM hll hwS
    rwa [hwim] at this
  have f2 : ‖Dd ζ‖ ≤ |B| := (hB ζ hζS).trans (le_abs_self _)
  have f3 : ‖uctHCE (1 - ζ)‖ ≤ 4 * π ^ 2 := by
    have hs := (norm_sin_pi_div_two_ge hwS).1
    have hm : (1 / 2 : ℝ) ≤ min 1 ‖1 - ζ‖ := le_min (by norm_num) hw12
    have hs4 : 1 / 4 ≤ ‖Complex.sin (π * (1 - ζ) / 2)‖ := by linarith
    rw [norm_uctHCE]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg π, mul_nonneg (sq_nonneg π) (sub_nonneg.2 (pow_le_pow_left₀ (by norm_num) hs4 2))]
  have f4 : ‖Complex.exp (-outerHbar ζ)‖ ≤ Real.exp C * (1 + |t|) ^ 2 := by
    rw [Complex.norm_exp, Complex.neg_re]
    have h1 := hC ζ hζS
    rw [him] at h1
    have hX : 0 < 1 + |t| := by positivity
    calc Real.exp (-(outerHbar ζ).re) ≤ Real.exp (2 * Real.log (1 + |t|) + C) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp C * (1 + |t|) ^ 2 := by
        rw [Real.exp_add, exp_two_log hX, mul_comm]
  have f5 : ‖(1 - ζ) ^ (-(1 / 2 : ℂ))‖ ≤ 2 := by
    rw [norm_cpow_neg_half hw0]
    have h1 : ‖1 - ζ‖ ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hw12 (by norm_num)
    have h2 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h3 : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = ((1 / 2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg (by norm_num) _
    rw [h3] at h1
    refine h1.trans ?_
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have f6 : ‖(((1 / c : ℝ) : ℂ) + ζ) ^ (-(1 / 2 : ℂ))‖ ≤ c := by
    rw [norm_cpow_neg_half hd0]
    have h1 : ‖((1 / c : ℝ) : ℂ) + ζ‖ ^ (-(1 / 2 : ℝ)) ≤ σ ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hσpos hd12 (by norm_num)
    have h2 : σ ^ (-(1 / 2 : ℝ)) = c ^ (1 / 6 : ℝ) := by
      rw [hσ, ← Real.rpow_mul hc0.le]; norm_num
    rw [h2] at h1
    refine h1.trans ?_
    calc c ^ (1 / 6 : ℝ) ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = c := Real.rpow_one c
  have f7 : ‖((|uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ)‖ ≤ |uctCAi| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : c ^ (-(5 / 6 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    nlinarith [abs_nonneg uctCAi, Real.rpow_nonneg hc0.le (-(5 / 6 : ℝ))]
  unfold whatMul
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  have hX : 0 ≤ 1 + |t| := by positivity
  have hpoly : ‖((|uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ)‖ * ‖Φ (1 - ζ)‖ * ‖Dd ζ‖ *
      (‖uctHCE (1 - ζ)‖ * ‖Complex.exp (-outerHbar ζ)‖ * ‖(1 - ζ) ^ (-(1 / 2 : ℂ))‖ *
        ‖(((1 / c : ℝ) : ℂ) + ζ) ^ (-(1 / 2 : ℂ))‖) ≤
      |uctCAi| * (4 * M * (1 + |t|)) * |B| * ((4 * π ^ 2) * (Real.exp C * (1 + |t|) ^ 2) * 2 * c) := by
    gcongr
  refine hpoly.trans (le_of_eq ?_)
  ring

/-- **Imaginary-edge factorization `(uct:KW-hhat-edge)`** for the regularised multiplier `whatMul` (exact algebra). Proved. -/
theorem whatMul_edge {c : ℝ} (_hc : 0 < c) (Φ Dd : ℂ → ℂ) {ξ : ℝ} (hξ : 0 < ξ) (τ : ℝ) :
    mellinK0 c ((τ : ℂ) * Complex.I) ξ * whatMul c Φ Dd ((τ : ℂ) * Complex.I) =
      ((π ^ 2 / 4 * |uctCAi| * c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((c * edgePhi (Real.log (π ^ 2 * ξ)) τ - outerTheta (-1) τ : ℝ) : ℂ)) *
        hhatAmpG c Φ Dd τ * regSqrt (1 / c) τ := by
  have hcomm : (τ : ℂ) * Complex.I = Complex.I * (τ : ℂ) := mul_comm _ _
  rw [mellinK0_imag_outer c ξ τ hξ, ← outerK_eq]
  unfold whatMul hhatAmpG regSqrt
  rw [← hcomm]
  have hH : uctHCE (1 - (τ : ℂ) * Complex.I) = ((π ^ 2 / (4 * Real.cosh (π * τ / 2) ^ 2) : ℝ) : ℂ) := by
    have := uctHCE_one_add_imag (-τ)
    rw [show (1 : ℂ) - (τ : ℂ) * Complex.I = 1 + ((-τ : ℝ) : ℂ) * Complex.I by push_cast; ring, this]
    rw [show π * -τ / 2 = -(π * τ / 2) by ring, Real.cosh_neg]
  have hB : Complex.exp (-outerHbar ((τ : ℂ) * Complex.I)) =
      ((Real.exp (-uR τ) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (outerTheta (-1) τ : ℂ))) *
        Complex.exp (-(Complex.I * (Real.arctan τ : ℂ))) := by
    rw [hcomm, outerHbar_edge, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  set w : ℂ := 1 - (τ : ℂ) * Complex.I with hw
  have hwe : w = (Real.sqrt (1 + τ ^ 2) : ℂ) * Complex.exp (-(Complex.I * (Real.arctan τ : ℝ))) := by
    rw [hw, hcomm]; exact one_sub_I_mul_eq
  have hs0 : 0 < Real.sqrt (1 + τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsC : (Real.sqrt (1 + τ ^ 2) : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hw0 : w ≠ 0 := by rw [hwe]; exact mul_ne_zero hsC (Complex.exp_ne_zero _)
  have hP : (w ^ (-(1 / 2 : ℂ))) * (w ^ (-(1 / 2 : ℂ))) = w⁻¹ := by
    rw [← Complex.cpow_add _ _ hw0, show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = -1 by ring, Complex.cpow_neg_one]
  have hprof := hhatSqrtProfile_eq_exp_uR τ
  have hcosh : 0 < Real.cosh (π * τ / 2) := Real.cosh_pos _
  have hexp : (Complex.exp (Complex.I * ((c * edgePhi (Real.log (π ^ 2 * ξ)) τ - outerTheta (-1) τ : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((c * edgePhi (Real.log (π ^ 2 * ξ)) τ : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * (outerTheta (-1) τ : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hH, hB, hexp, hprof]
  -- remaining: pure algebra with `hP`, `hwe`
  have hinv : w⁻¹ = ((Real.sqrt (1 + τ ^ 2) : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (Real.arctan τ : ℝ)) := by
    rw [hwe, mul_inv, ← Complex.exp_neg]; congr 2; ring
  have hexpcancel : Complex.exp (Complex.I * (Real.arctan τ : ℝ)) * Complex.exp (-(Complex.I * (Real.arctan τ : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  set Ew := Complex.exp (Complex.I * (Real.arctan τ : ℝ))
  set Ei := Complex.exp (-(Complex.I * (Real.arctan τ : ℂ)))
  set Ph := Complex.exp (Complex.I * ((c * edgePhi (Real.log (π ^ 2 * ξ)) τ : ℝ) : ℂ))
  set Th := Complex.exp (-(Complex.I * (outerTheta (-1) τ : ℂ)))
  set R := (((1 / c : ℝ) : ℂ) + (τ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))
  set Bc := Complex.exp (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ)))
  have hcosh' : (Real.cosh (π * τ / 2) : ℂ) ≠ 0 := by exact_mod_cast hcosh.ne'
  have key : w ^ (-(1 / 2 : ℂ)) * w ^ (-(1 / 2 : ℂ)) * Ei = ((Real.sqrt (1 + τ ^ 2) : ℝ) : ℂ)⁻¹ := by
    rw [hP, hinv, mul_assoc, hexpcancel, mul_one]
  push_cast
  have e1 : w ^ (-(1 / 2 : ℂ)) * w ^ (-(1 / 2 : ℂ)) * Ei = (Real.sqrt (1 + τ ^ 2) : ℂ)⁻¹ := by
    simpa using key
  have e2 : (w ^ (-(1 / 2 : ℂ))) ^ 2 * Ei * ((Real.sqrt (1 + τ ^ 2) : ℝ) : ℂ) = 1 := by
    rw [pow_two, e1]; exact inv_mul_cancel₀ hsC
  field_simp
  linear_combination (Ph * ((|uctCAi| : ℝ) : ℂ) * ((c ^ (-(5 / 6 : ℝ)) : ℝ) : ℂ) * Φ w * Dd ((τ : ℂ) * Complex.I) * Th * R /
    Complex.cosh ((τ : ℂ) * π / 2) ^ 2) * e2

/-- info: 'FormalResearch.SignUncertainty.whatMul_line_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms whatMul_line_bound

/-- info: 'FormalResearch.SignUncertainty.whatMul_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms whatMul_edge

end FormalResearch.SignUncertainty
