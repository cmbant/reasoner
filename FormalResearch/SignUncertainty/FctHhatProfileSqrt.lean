/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatProfile
public import FormalResearch.SignUncertainty.FctSymChain
public import FormalResearch.SignUncertainty.FctCompDTargets

/-!
# The square-root profile `τ ↦ √(τ/((6/π²) m'(τ)))` of the combined amplitude `A` (`fct:ce-band`, "Band and Airy-window positivity of `ĥ_c`")

`hhatSqrtProfile_even`, near `0` (`|τ| < 1/4`): `hhatSqrtProfile τ = √(1/((6/π²) m_D(τ)))` with `m_D` smooth and positive (`hhatSqrtProfile_eq_mD`),
hence `C^∞` there (`hhatSqrtProfile_contDiffOn_near`); on `τ > 0` it equals `(π/√6) τ √A(τ)` with `A = 1/(t m')` a `t`-symbol, hence a `t`-symbol itself
(`hhatSqrtProfile_symW`).  Together: `hhatSqrtProfile_env2`, a `C²` envelope of linear growth.

Class: proved.
-/
@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym FormalResearch.CohnElkies

lemma hhatSqrtProfile_even (τ : ℝ) : hhatSqrtProfile (-τ) = hhatSqrtProfile τ := by
  unfold hhatSqrtProfile
  by_cases h : τ = 0
  · simp [h]
  · have h' : -τ ≠ 0 := neg_ne_zero.mpr h
    simp [h, h', abs_neg]

lemma hhatSqrtProfile_eq_mD {τ : ℝ} (hτ : |τ| < 1 / 4) :
    hhatSqrtProfile τ = Real.sqrt (1 / (6 / π ^ 2 * mD τ)) := by
  unfold hhatSqrtProfile
  by_cases h : τ = 0
  · simp only [h, ite_true, mD_zero]
    have : 6 / π ^ 2 * (π ^ 2 / 6) = 1 := by field_simp
    rw [this]; simp
  · simp only [h, ite_false]
    have habs : 0 < |τ| := abs_pos.mpr h
    have h1 := uctMderiv_eq_mul_mD habs hτ
    have h2 : mD |τ| = mD τ := by
      rcases le_or_gt 0 τ with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, mD_even hτ]
    rw [h1, h2]
    congr 1
    field_simp

lemma hhatSqrtProfile_contDiffOn_near : ContDiffOn ℝ (⊤ : ℕ∞) hhatSqrtProfile (Ioo (-1 / 4) (1 / 4)) := by
  have hmem : ∀ τ ∈ Ioo (-1 / 4 : ℝ) (1 / 4), |τ| < 1 / 4 := fun τ hτ => abs_lt.mpr ⟨by linarith [hτ.1], hτ.2⟩
  have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => 6 / π ^ 2 * mD τ) (Ioo (-1 / 4 : ℝ) (1 / 4)) :=
    contDiffOn_const.mul contDiffOn_mD
  have hne : ∀ τ ∈ Ioo (-1 / 4 : ℝ) (1 / 4), 6 / π ^ 2 * mD τ ≠ 0 := fun τ hτ =>
    (mul_pos (by positivity) (mD_pos_of_mem (hmem τ hτ))).ne'
  have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => 1 / (6 / π ^ 2 * mD τ)) (Ioo (-1 / 4 : ℝ) (1 / 4)) :=
    contDiffOn_const.div hden hne
  have hsq := hinv.sqrt (fun τ hτ => (one_div_pos.mpr (mul_pos (by positivity) (mD_pos_of_mem (hmem τ hτ)))).ne')
  exact hsq.congr (fun τ hτ => hhatSqrtProfile_eq_mD (hmem τ hτ))


/-- `t m'(t) = 1 - π t/ sinh (π t) ∈ (0,1)`, so `A = 1/(t m') > 1`. -/
lemma one_lt_tauA {t : ℝ} (ht : 0 < t) : 1 < tauA t := by
  unfold tauA
  have h1 := theta_eq ht
  have hp := mPrime_pos ht
  have hs : 0 < π * t / Real.sinh (π * t) := div_pos (by positivity) (Real.sinh_pos_iff.mpr (by positivity))
  have h2 : 0 < t * CtOuter.mPrime t := mul_pos ht hp
  have h3 : t * CtOuter.mPrime t < 1 := by linarith
  exact one_lt_inv_iff₀.mpr ⟨h2, h3⟩

lemma hhatSqrtProfile_eq_far {t : ℝ} (ht : 0 < t) :
    hhatSqrtProfile t = π / Real.sqrt 6 * (t * (tauA t) ^ (1 / 2 : ℝ)) := by
  have hp := mPrime_pos ht
  have hmd : uctMderiv t = CtOuter.mPrime t := uctMderiv_eq_mPrime ht
  have hA : 0 < tauA t := lt_trans zero_lt_one (one_lt_tauA ht)
  unfold hhatSqrtProfile
  simp only [ht.ne', ite_false]
  rw [abs_of_pos ht, hmd, ← Real.sqrt_eq_rpow]
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6p : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hrhs : 0 ≤ π / Real.sqrt 6 * (t * Real.sqrt (tauA t)) := by positivity
  rw [← Real.sqrt_sq hrhs]
  congr 1
  rw [mul_pow, mul_pow, Real.sq_sqrt hA.le, div_pow, h6]
  unfold tauA
  field_simp


lemma tauA_sqrt_symW : ∃ K : ℕ → ℝ, SymW (Ici (1 / 8 : ℝ)) (fun _ => 1) K (fun x => (tauA x) ^ (1 / 2 : ℝ)) := by
  obtain ⟨K, hK⟩ := tauA_symW_Ici
  have hpos : ∀ x ∈ Ici (1 / 8 : ℝ), 0 < x := fun x hx => lt_of_lt_of_le (by norm_num) (show (1 / 8 : ℝ) ≤ x from hx)
  have hM : ∀ x ∈ Ici (1 / 8 : ℝ), tauA x ≤ max (K 0) 1 := fun x hx => by
    have := hK.bound 0 x hx
    simp only [iteratedDeriv_zero, pow_zero, inv_one, mul_one] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  set M := max (K 0) 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hP : ∀ j x, x ∈ Ici (1 / 8 : ℝ) →
      |iteratedDeriv j (fun y : ℝ => y ^ (1 / 2 : ℝ)) (tauA x)| ≤ |(descPochhammer ℝ j).eval (1 / 2 : ℝ)| * M := by
    intro j x hx
    have h1 := one_lt_tauA (hpos x hx)
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one h1) _)]
    calc tauA x ^ (1 / 2 - (j : ℝ)) ≤ tauA x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1.le (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
      _ ≤ M := by rw [Real.rpow_one]; exact hM x hx
  have hcomp := SymW.comp_smooth (S := Ici (1 / 8 : ℝ)) (w := fun _ => (1 : ℝ)) (f := tauA)
    (Φ := fun y : ℝ => y ^ (1 / 2 : ℝ)) (V := Ioi 0) (P := fun j => |(descPochhammer ℝ j).eval (1 / 2 : ℝ)| * M)
    (B := 1) (L := M) hK isOpen_Ioi
    (fun y hy => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt)
    (fun x hx => lt_trans zero_lt_one (one_lt_tauA (hpos x hx))) hP
    (fun j => mul_nonneg (abs_nonneg _) (by linarith)) (fun _ _ => le_rfl) (by linarith)
    (fun x hx => by
      have h1 := one_lt_tauA (hpos x hx)
      rw [abs_of_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one h1) _), mul_one]
      calc tauA x ^ (1 / 2 : ℝ) ≤ tauA x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
        _ ≤ M := by rw [Real.rpow_one]; exact hM x hx)
  exact ⟨_, hcomp⟩


lemma hhatSqrtProfile_symW : ∃ K : ℕ → ℝ, SymW (Ici (1 / 8 : ℝ)) (fun x => |π / Real.sqrt 6| * ((|(1 : ℝ)| * x ^ (1 : ℝ)) * 1)) K
    hhatSqrtProfile := by
  obtain ⟨K, hK⟩ := tauA_sqrt_symW
  have hpos : ∀ x ∈ Ici (1 / 8 : ℝ), 0 < x := fun x hx => lt_of_lt_of_le (by norm_num) (show (1 / 8 : ℝ) ≤ x from hx)
  have hid := SymW.rpow_gen (S := Ici (1 / 8 : ℝ)) hpos 1 (1 : ℝ)
  have hmul := hid.mul hK
  have hsm := hmul.smul (π / Real.sqrt 6)
  refine ⟨_, hsm.congr (U := Ioi 0) isOpen_Ioi (fun x hx => hpos x hx) (g := hhatSqrtProfile) (fun x hx => ?_)⟩
  have hx0 : 0 < x := hx
  rw [hhatSqrtProfile_eq_far hx0]
  simp only [Real.rpow_one, one_mul]

/-- For `t ≥ 1/8`, `|∂^j hhatSqrtProfile (t)| ≤ M (1 + t)`, `j = 0, 1, 2`. -/
lemma hhatSqrtProfile_far_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 1 / 8 ≤ x → ∀ j : ℕ, j ≤ 2 →
    |iteratedDeriv j hhatSqrtProfile x| ≤ M * (1 + x) := by
  obtain ⟨K, hK⟩ := hhatSqrtProfile_symW
  refine ⟨|π / Real.sqrt 6| * (K 0 + K 1 * 8 + K 2 * 64), ?_, fun x hx j hj => ?_⟩
  · have h0 := hK.K_nonneg 0; have h1 := hK.K_nonneg 1; have h2 := hK.K_nonneg 2
    positivity
  · have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
    have hb := hK.bound j x hx
    simp only [abs_one, Real.rpow_one, one_mul, mul_one] at hb
    have hinv : (x ^ j)⁻¹ ≤ 8 ^ j := by
      have : ((1 : ℝ) / 8) ^ j ≤ x ^ j := pow_le_pow_left₀ (by norm_num) hx j
      have h2 : (x ^ j)⁻¹ ≤ (((1 : ℝ) / 8) ^ j)⁻¹ := inv_anti₀ (by positivity) this
      simpa [one_div, inv_pow] using h2
    have hKj := hK.K_nonneg j
    have hA : 0 ≤ |π / Real.sqrt 6| := abs_nonneg _
    have h1 : |iteratedDeriv j hhatSqrtProfile x| ≤ K j * (|π / Real.sqrt 6| * x) * 8 ^ j := by
      refine hb.trans ?_
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    refine h1.trans ?_
    have hK0 := hK.K_nonneg 0; have hK1 := hK.K_nonneg 1; have hK2 := hK.K_nonneg 2
    have hxx : x ≤ 1 + x := by linarith
    interval_cases j
    · simp only [pow_zero, mul_one]
      nlinarith [mul_nonneg hKj hA, mul_nonneg hK1 hA, mul_nonneg hK2 hA]
    · nlinarith [mul_nonneg hKj hA, mul_nonneg hK0 hA, mul_nonneg hK2 hA]
    · nlinarith [mul_nonneg hKj hA, mul_nonneg hK1 hA, mul_nonneg hK0 hA]


lemma deriv_neg_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (x : ℝ) : deriv f (-x) = -deriv f x := by
  have h : f = fun y => f (-y) := funext fun y => (hf y).symm
  have := deriv_comp_neg f x
  rw [← h] at this
  rw [this]; ring

lemma deriv2_neg_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (x : ℝ) :
    deriv (deriv f) (-x) = deriv (deriv f) x := by
  have h1 : deriv f = fun y => -deriv f (-y) := funext fun y => by rw [deriv_neg_of_even hf y]; ring
  have h2 := deriv_comp_neg (deriv f) x
  have h3 : deriv (deriv f) x = deriv (fun y => -deriv f (-y)) x := by rw [← h1]
  rw [h3]
  have : deriv (fun y => -deriv f (-y)) x = -deriv (fun y => deriv f (-y)) x := deriv.neg
  rw [this, h2]; ring

lemma hhatSqrtProfile_contDiff : ContDiff ℝ 2 hhatSqrtProfile := by
  obtain ⟨K, hK⟩ := hhatSqrtProfile_symW
  obtain ⟨U, hU, hSU, hcU⟩ := hK.smooth
  have hfar : ContDiffOn ℝ (⊤ : ℕ∞) hhatSqrtProfile (Ioi (1 / 8)) := hcU.mono (fun x hx => hSU (le_of_lt hx))
  have hpos : ∀ τ : ℝ, 1 / 4 ≤ τ → ContDiffAt ℝ 2 hhatSqrtProfile τ := fun τ hτ =>
    ((hfar.contDiffAt (isOpen_Ioi.mem_nhds (by simp only [mem_Ioi]; linarith))).of_le (by norm_cast))
  rw [contDiff_iff_contDiffAt]
  intro τ
  by_cases h1 : |τ| < 1 / 4
  · have hmem : τ ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith [(abs_lt.mp h1).1], (abs_lt.mp h1).2⟩
    exact (hhatSqrtProfile_contDiffOn_near.contDiffAt (isOpen_Ioo.mem_nhds hmem)).of_le (by norm_cast)
  · rcases le_or_gt 0 τ with h0 | h0
    · rw [abs_of_nonneg h0] at h1; exact hpos τ (not_lt.mp h1)
    · rw [abs_of_neg h0] at h1
      have h2 := hpos (-τ) (not_lt.mp h1)
      have h3 : ContDiffAt ℝ 2 (fun y => hhatSqrtProfile (-y)) τ := by
        have := h2.comp τ (contDiff_neg.contDiffAt (x := τ)) 
        exact this
      have h4 : (fun y => hhatSqrtProfile (-y)) = hhatSqrtProfile := funext hhatSqrtProfile_even
      rwa [h4] at h3


lemma abs_even_eq {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (τ : ℝ) : |f τ| = |f (|τ|)| := by
  rcases le_or_gt 0 τ with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_neg h0, hf]

lemma abs_deriv_even_eq {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (τ : ℝ) : |deriv f τ| = |deriv f (|τ|)| := by
  rcases le_or_gt 0 τ with h0 | h0
  · rw [abs_of_nonneg h0]
  · have := deriv_neg_of_even hf (-τ)
    rw [neg_neg] at this
    rw [abs_of_neg h0, this, abs_neg]

lemma abs_deriv2_even_eq {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (τ : ℝ) :
    |deriv (deriv f) τ| = |deriv (deriv f) (|τ|)| := by
  rcases le_or_gt 0 τ with h0 | h0
  · rw [abs_of_nonneg h0]
  · have := deriv2_neg_of_even hf (-τ)
    rw [neg_neg] at this
    rw [abs_of_neg h0, this]

/-- **`hhatSqrtProfile` has a `C²` envelope of linear growth.** -/
theorem hhatSqrtProfile_env2 : ∃ M : ℝ, 0 ≤ M ∧
    Env2 (fun τ : ℝ => ((hhatSqrtProfile τ : ℝ) : ℂ)) (fun τ => M * (1 + |τ|)) := by
  obtain ⟨Mf, hMf0, hMf⟩ := hhatSqrtProfile_far_bound
  have hcd := hhatSqrtProfile_contDiff
  have hev := hhatSqrtProfile_even
  have hnear : ContDiffOn ℝ (⊤ : ℕ∞) hhatSqrtProfile (Ioo (-1 / 4) (1 / 4)) := hhatSqrtProfile_contDiffOn_near
  have hd1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv hhatSqrtProfile) (Ioo (-1 / 4) (1 / 4)) :=
    hnear.deriv_of_isOpen isOpen_Ioo (m := (⊤ : ℕ∞)) (by simp)
  have hd2 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv hhatSqrtProfile)) (Ioo (-1 / 4) (1 / 4)) :=
    hd1.deriv_of_isOpen isOpen_Ioo (m := (⊤ : ℕ∞)) (by simp)
  have hsub : Icc (-1 / 8 : ℝ) (1 / 8) ⊆ Ioo (-1 / 4) (1 / 4) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hK : IsCompact (Icc (-1 / 8 : ℝ) (1 / 8)) := isCompact_Icc
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (hnear.continuousOn.mono hsub)
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (hd1.continuousOn.mono hsub)
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (hd2.continuousOn.mono hsub)
  have hC00 : 0 ≤ C0 := (norm_nonneg _).trans (hC0 0 ⟨by norm_num, by norm_num⟩)
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0 ⟨by norm_num, by norm_num⟩)
  have hC20 : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0 ⟨by norm_num, by norm_num⟩)
  have key : ∀ (g : ℝ → ℝ) (C : ℝ), 0 ≤ C → (∀ τ, |g τ| = |g (|τ|)|) →
      (∀ x ∈ Icc (-1 / 8 : ℝ) (1 / 8), ‖g x‖ ≤ C) → (∀ x : ℝ, 1 / 8 ≤ x → |g x| ≤ Mf * (1 + x)) →
      ∀ τ : ℝ, |g τ| ≤ (Mf + C) * (1 + |τ|) := by
    intro g C hC hg hnr hfr τ
    rw [hg τ]
    have ha := abs_nonneg τ
    by_cases h : |τ| ≤ 1 / 8
    · have := hnr |τ| ⟨by linarith, h⟩
      rw [Real.norm_eq_abs] at this
      nlinarith
    · have := hfr |τ| (not_le.mp h).le
      nlinarith
  have hfar : ∀ j : ℕ, j ≤ 2 → ∀ x : ℝ, 1 / 8 ≤ x → |iteratedDeriv j hhatSqrtProfile x| ≤ Mf * (1 + x) :=
    fun j hj x hx => hMf x hx j hj
  have fin : ∀ C : ℝ, 0 ≤ C → C ≤ C0 + C1 + C2 → ∀ τ : ℝ, (Mf + C) * (1 + |τ|) ≤ (Mf + C0 + C1 + C2) * (1 + |τ|) :=
    fun C _ hC τ => mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨Mf + C0 + C1 + C2, by positivity, Env2.ofReal hcd _ (fun τ => ?_) (fun τ => ?_) (fun τ => ?_)⟩
  · refine (key hhatSqrtProfile C0 hC00 (abs_even_eq hev) hC0 (fun x hx => by
      simpa using hfar 0 (by norm_num) x hx) τ).trans (fin C0 hC00 (by linarith) τ)
  · refine (key (deriv hhatSqrtProfile) C1 hC10 (abs_deriv_even_eq hev) hC1 (fun x hx => by
      simpa [iteratedDeriv_one] using hfar 1 (by norm_num) x hx) τ).trans (fin C1 hC10 (by linarith) τ)
  · refine (key (deriv (deriv hhatSqrtProfile)) C2 hC20 (abs_deriv2_even_eq hev) hC2 (fun x hx => by
      have := hfar 2 (by norm_num) x hx
      rwa [iteratedDeriv_succ, iteratedDeriv_one] at this) τ).trans (fin C2 hC20 (by linarith) τ)

/-- info: 'FormalResearch.SignUncertainty.hhatSqrtProfile_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hhatSqrtProfile_contDiff

/-- info: 'FormalResearch.SignUncertainty.hhatSqrtProfile_env2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hhatSqrtProfile_env2

end FormalResearch.SignUncertainty
