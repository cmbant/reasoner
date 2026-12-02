/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacBId2

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: Lipschitz bounds of the explicit factors

* `hstar_ratio_lip`: `|‖H_*(ix)‖/‖H_*(iy)‖ - 1| ≤ 2 K |x - y|`, `K = π + 4/τ_a` (`x, y ≥ τ_a/2`);
* `mprime_ratio_lip`: the same for `m'`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- `coth x ≤ 1 + 1/x`. -/
lemma cosh_div_sinh_le {x : ℝ} (hx : 0 < x) : Real.cosh x / Real.sinh x ≤ 1 + 1 / x := by
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  rw [div_le_iff₀ hs]
  have h1 : x ≤ Real.sinh x := Real.self_le_sinh_iff.mpr hx.le
  have h2 : Real.cosh x - Real.sinh x = Real.exp (-x) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hx])
  have h4 : 1 ≤ Real.sinh x / x := by rw [le_div_iff₀ hx]; linarith only [h1]
  have : (1 + 1 / x) * Real.sinh x = Real.sinh x + Real.sinh x / x := by ring
  rw [this]; linarith only [h2, h3, h4]

/-- The explicit norm `‖H_*(ix)‖` and its derivative. -/
lemma hstar_hasDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => π ^ 2 / (4 * Real.sinh (π * t / 2) ^ 2) + π ^ 2 / (4 * Real.cosh (π * t / 2) ^ 2))
      (-(π ^ 3 / 4) * (Real.cosh (π * x / 2) / Real.sinh (π * x / 2) ^ 3 +
        Real.sinh (π * x / 2) / Real.cosh (π * x / 2) ^ 3)) x := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sinh (π * x / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hc : 0 < Real.cosh (π * x / 2) := Real.cosh_pos _
  have hin : HasDerivAt (fun t : ℝ => π * t / 2) (π / 2) x := by
    simpa using ((hasDerivAt_id x).const_mul π).div_const 2
  have hsh : HasDerivAt (fun t : ℝ => 4 * Real.sinh (π * t / 2) ^ 2)
      (4 * (2 * Real.sinh (π * x / 2) * (Real.cosh (π * x / 2) * (π / 2)))) x := by
    have := (hin.sinh.pow 2).const_mul 4
    simpa using this
  have hch : HasDerivAt (fun t : ℝ => 4 * Real.cosh (π * t / 2) ^ 2)
      (4 * (2 * Real.cosh (π * x / 2) * (Real.sinh (π * x / 2) * (π / 2)))) x := by
    have := (hin.cosh.pow 2).const_mul 4
    simpa using this
  have h1 := (hasDerivAt_const x (π ^ 2)).div hsh (by positivity)
  have h2 := (hasDerivAt_const x (π ^ 2)).div hch (by positivity)
  have h3 := h1.add h2
  convert h3 using 1
  field_simp
  ring

lemma hstar_ratio_lip_star {τa : ℝ} (hτa : 0 < τa) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {x y : ℝ}, τa / 2 ≤ x → τa / 2 ≤ y → K * |x - y| ≤ 1 →
      |‖uctHstar (Complex.I * (x : ℂ))‖ / ‖uctHstar (Complex.I * (y : ℂ))‖ - 1| ≤ 2 * (K * |x - y|) := by
  have hpi := Real.pi_pos
  refine ⟨π + 4 / τa, by positivity, ?_⟩
  intro x y hx hy hKd
  set f : ℝ → ℝ := fun t => π ^ 2 / (4 * Real.sinh (π * t / 2) ^ 2) + π ^ 2 / (4 * Real.cosh (π * t / 2) ^ 2) with hf
  set f' : ℝ → ℝ := fun t => -(π ^ 3 / 4) * (Real.cosh (π * t / 2) / Real.sinh (π * t / 2) ^ 3 +
        Real.sinh (π * t / 2) / Real.cosh (π * t / 2) ^ 3) with hf'
  have hnorm : ∀ t : ℝ, 0 < t → ‖uctHstar (Complex.I * (t : ℂ))‖ = f t := by
    intro t ht
    rw [mul_comm, uctHstar_imag_norm ht]
  have hxy : ∀ t : ℝ, t ∈ Icc (min x y) (max x y) → τa / 2 ≤ t := fun t ht => (le_min hx hy).trans ht.1
  have hpos : ∀ t : ℝ, t ∈ Icc (min x y) (max x y) → 0 < f t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) (hxy t ht)
    simp only [hf]
    have : 0 < Real.sinh (π * t / 2) := Real.sinh_pos_iff.mpr (by positivity)
    positivity
  have hb : ∀ t : ℝ, t ∈ Icc (min x y) (max x y) → |f' t| ≤ (π + 4 / τa) * f t := by
    intro t ht
    have ht2 := hxy t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht2
    set X := π * t / 2 with hX
    have hX0 : 0 < X := by positivity
    have hs : 0 < Real.sinh X := Real.sinh_pos_iff.mpr hX0
    have hc : 0 < Real.cosh X := Real.cosh_pos _
    have hcoth := cosh_div_sinh_le hX0
    have hKK : 1 + 1 / X ≤ (π + 4 / τa) / π := by
      have : 1 / X = 2 / (π * t) := by rw [hX]; field_simp
      rw [this, le_div_iff₀ hpi]
      have h2 : 2 / (π * t) * π = 2 / t := by field_simp
      have h3 : 2 / t ≤ 4 / τa := by
        rw [div_le_div_iff₀ ht0 hτa]; nlinarith only [ht2]
      nlinarith only [h2, h3]
    have hfpos : 0 < f t := by
      simp only [hf]; positivity
    have htanh : Real.sinh X / Real.cosh X ≤ 1 := by
      rw [div_le_one hc]; exact (Real.sinh_lt_cosh X).le
    -- `|f'| = (π³/4)(cosh/sinh³ + sinh/cosh³) ≤ π (coth X) f`
    have hA : Real.cosh X / Real.sinh X ^ 3 = (Real.cosh X / Real.sinh X) * (1 / Real.sinh X ^ 2) := by field_simp
    have hB : Real.sinh X / Real.cosh X ^ 3 = (Real.sinh X / Real.cosh X) * (1 / Real.cosh X ^ 2) := by field_simp
    have hcoth1 : 1 ≤ Real.cosh X / Real.sinh X := by rw [le_div_iff₀ hs]; linarith only [Real.sinh_lt_cosh X]
    have hfe : f t = π ^ 2 / 4 * (1 / Real.sinh X ^ 2 + 1 / Real.cosh X ^ 2) := by
      simp only [hf, hX]; field_simp
    simp only [hf']
    rw [← hX, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < π ^ 3 / 4)]
    rw [abs_of_nonneg (by positivity)]
    rw [hA, hB, hfe]
    have e1 : 0 ≤ 1 / Real.sinh X ^ 2 := by positivity
    have e2 : 0 ≤ 1 / Real.cosh X ^ 2 := by positivity
    have e3 : 0 ≤ Real.sinh X / Real.cosh X := by positivity
    have hcc : Real.cosh X / Real.sinh X ≤ (π + 4 / τa) / π := hcoth.trans hKK
    have : π ^ 3 / 4 * (Real.cosh X / Real.sinh X * (1 / Real.sinh X ^ 2) + Real.sinh X / Real.cosh X * (1 / Real.cosh X ^ 2)) ≤
        π ^ 3 / 4 * ((Real.cosh X / Real.sinh X) * (1 / Real.sinh X ^ 2 + 1 / Real.cosh X ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right htanh e2, mul_le_mul_of_nonneg_right hcoth1 e2, e1]
    refine this.trans ?_
    have e4 : 0 ≤ 1 / Real.sinh X ^ 2 + 1 / Real.cosh X ^ 2 := by positivity
    calc π ^ 3 / 4 * ((Real.cosh X / Real.sinh X) * (1 / Real.sinh X ^ 2 + 1 / Real.cosh X ^ 2))
        ≤ π ^ 3 / 4 * (((π + 4 / τa) / π) * (1 / Real.sinh X ^ 2 + 1 / Real.cosh X ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hcc e4
      _ = (π + 4 / τa) * (π ^ 2 / 4 * (1 / Real.sinh X ^ 2 + 1 / Real.cosh X ^ 2)) * (π ^ 3 / 4 / (π ^ 3 / 4 * 1)) := by
          field_simp
      _ = _ := by field_simp
  have hmin0 : 0 < min x y := lt_min (lt_of_lt_of_le (by positivity) hx) (lt_of_lt_of_le (by positivity) hy)
  have hmem : ∀ z, z = x ∨ z = y → z ∈ Icc (min x y) (max x y) := by
    intro z hz; rcases hz with rfl | rfl
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have := ratio_lip (g := f) (g' := f') (K := π + 4 / τa) (a := min x y) (b := max x y) (x := x) (y := y) (by positivity)
    (fun t ht => ⟨hpos t ht, hstar_hasDeriv (lt_of_lt_of_le (by positivity) (hxy t ht))⟩) hb (hmem x (Or.inl rfl))
    (hmem y (Or.inr rfl)) hKd
  rw [hnorm x hx0, hnorm y hy0]
  exact this

lemma hstar_pos {t : ℝ} (ht : 0 < t) : 0 < ‖uctHstar (Complex.I * (t : ℂ))‖ := by
  rw [mul_comm, uctHstar_imag_norm ht]
  have : 0 < Real.sinh (π * t / 2) := Real.sinh_pos_iff.mpr (by positivity)
  positivity

/-- **Log-Lipschitz bound of the modulus `‖H₀(iτ)‖` away from `0`**, every kernel (`‖H₀‖ = ‖H_*‖ · kindRho`). -/
lemma hstar_ratio_lip (kind : StripKernelChoice) {τa : ℝ} (hτa : 0 < τa) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {x y : ℝ}, τa / 2 ≤ x → τa / 2 ≤ y → K * |x - y| ≤ 1 →
      |‖stripH0 kind (Complex.I * (x : ℂ))‖ / ‖stripH0 kind (Complex.I * (y : ℂ))‖ - 1| ≤ 2 * (K * |x - y|) := by
  obtain ⟨K0, hK0, hl0⟩ := hstar_ratio_lip_star hτa
  obtain ⟨L, hL0, hL⟩ := kindRho_lip kind
  refine ⟨2 * K0 + L, by positivity, fun {x y} hx hy hd => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hdn : 0 ≤ |x - y| := abs_nonneg _
  have hK0d : K0 * |x - y| ≤ 1 := by nlinarith only [hd, hK0, hL0, hdn]
  have hA := hl0 hx hy hK0d
  set A : ℝ := ‖uctHstar (Complex.I * (x : ℂ))‖ / ‖uctHstar (Complex.I * (y : ℂ))‖ with hAdef
  have hr1 := kindRho_half_le kind y
  have hr2 := kindRho_le_one kind x
  have hr3 := kindRho_pos kind x
  set B : ℝ := kindRho kind x / kindRho kind y with hBdef
  have hB0 : 0 < B := div_pos hr3 (kindRho_pos kind y)
  have hB2 : B ≤ 2 := by
    rw [hBdef, div_le_iff₀ (kindRho_pos kind y)]; linarith only [hr1, hr2]
  have hB1 : |B - 1| ≤ 2 * (L * |x - y|) := by
    have e : B - 1 = (kindRho kind x - kindRho kind y) / kindRho kind y := by
      rw [hBdef]; field_simp
    rw [e, abs_div, abs_of_pos (kindRho_pos kind y), div_le_iff₀ (kindRho_pos kind y)]
    have := hL x y
    nlinarith only [this, hr1, mul_nonneg hL0 hdn]
  have hsx := norm_stripH0_eq_mul_kindRho kind hx0
  have hsy := norm_stripH0_eq_mul_kindRho kind hy0
  have hHy : 0 < ‖uctHstar (Complex.I * (y : ℂ))‖ := hstar_pos hy0
  have e : ‖stripH0 kind (Complex.I * (x : ℂ))‖ / ‖stripH0 kind (Complex.I * (y : ℂ))‖ = A * B := by
    rw [hsx, hsy, hAdef, hBdef]
    field_simp
  rw [e]
  have h3 : A * B - 1 = (A - 1) * B + (B - 1) := by ring
  rw [h3]
  have hA' : |A - 1| ≤ 2 * (K0 * |x - y|) := hA
  calc |(A - 1) * B + (B - 1)| ≤ |A - 1| * |B| + |B - 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
    _ ≤ 2 * (K0 * |x - y|) * 2 + 2 * (L * |x - y|) := by
        rw [abs_of_pos hB0]
        exact add_le_add (mul_le_mul hA' hB2 hB0.le (by positivity)) hB1
    _ = 2 * ((2 * K0 + L) * |x - y|) := by ring

lemma uctMderiv_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt uctMderiv (iteratedDeriv 2 uctM t) t := by
  have h := hasDerivAt_iteratedDeriv_Ioi contDiffOn_uctM 1 ht
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (0 : ℝ) from ht)] with y hy
  rw [iteratedDeriv_one, deriv_uctM_eq hy, FctSym.uctMderiv_eq_mPrime hy]

lemma mprime_ratio_lip {τa : ℝ} (hτa : 0 < τa) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {x y : ℝ}, τa / 2 ≤ x → τa / 2 ≤ y → K * |x - y| ≤ 1 →
      |uctMderiv x / uctMderiv y - 1| ≤ 2 * (K * |x - y|) := by
  obtain ⟨A, hA0, hA⟩ := iteratedDeriv_uctM_le
  have ht0 : 0 < τa / 2 := by positivity
  have hA2 := hA0 2
  refine ⟨A 2 * (1 / (τa / 2) ^ 3 + 1 / (τa / 2)), by positivity, ?_⟩
  intro x y hx hy hKd
  have hxy : ∀ t : ℝ, t ∈ Icc (min x y) (max x y) → τa / 2 ≤ t := fun t ht => (le_min hx hy).trans ht.1
  have hmem : ∀ z, z = x ∨ z = y → z ∈ Icc (min x y) (max x y) := by
    intro z hz; rcases hz with rfl | rfl
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  refine ratio_lip (g := uctMderiv) (g' := fun t => iteratedDeriv 2 uctM t) (a := min x y) (b := max x y)
    (by positivity) (fun t ht => ⟨uctMderiv_pos (lt_of_lt_of_le ht0 (hxy t ht)),
      uctMderiv_hasDerivAt (lt_of_lt_of_le ht0 (hxy t ht))⟩) ?_ (hmem x (Or.inl rfl)) (hmem y (Or.inr rfl)) hKd
  intro t ht
  have ht1 := hxy t ht
  have htp : 0 < t := lt_of_lt_of_le ht0 ht1
  have hb := hA 2 t (by norm_num) htp
  have hg : t / (1 + t ^ 2) ≤ uctMderiv t := by
    rw [FctSym.uctMderiv_eq_mPrime htp, ← deriv_uctM_eq htp]; exact deriv_uctM_ge htp
  have key : (1 + t ^ 2) / t ^ 3 ≤ 1 / (τa / 2) ^ 3 + 1 / (τa / 2) := by
    have e : (1 + t ^ 2) / t ^ 3 = 1 / t ^ 3 + 1 / t := by field_simp
    rw [e]
    have h1 : 1 / t ^ 3 ≤ 1 / (τa / 2) ^ 3 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ht0.le ht1 3)
    have h2 : 1 / t ≤ 1 / (τa / 2) := one_div_le_one_div_of_le ht0 ht1
    linarith only [h1, h2]
  calc |iteratedDeriv 2 uctM t| ≤ A 2 / t ^ 2 := hb
    _ = A 2 * ((1 + t ^ 2) / t ^ 3) * (t / (1 + t ^ 2)) := by field_simp
    _ ≤ A 2 * (1 / (τa / 2) ^ 3 + 1 / (τa / 2)) * (t / (1 + t ^ 2)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left key hA2
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)

lemma m_ratio_lip {τa : ℝ} (hτa : 0 < τa) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {x y : ℝ}, τa / 2 ≤ x → τa / 2 ≤ y → K * |x - y| ≤ 1 →
      |uctM x / uctM y - 1| ≤ 2 * (K * |x - y|) := by
  have ht0 : 0 < τa / 2 := by positivity
  have hm0 := uctM_pos ht0
  refine ⟨1 / ((τa / 2) * uctM (τa / 2)), by positivity, ?_⟩
  intro x y hx hy hKd
  have hxy : ∀ t : ℝ, t ∈ Icc (min x y) (max x y) → τa / 2 ≤ t := fun t ht => (le_min hx hy).trans ht.1
  have hmem : ∀ z, z = x ∨ z = y → z ∈ Icc (min x y) (max x y) := by
    intro z hz; rcases hz with rfl | rfl
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  refine ratio_lip (g := uctM) (g' := mPrime) (a := min x y) (b := max x y)
    (by positivity) (fun t ht => ⟨uctM_pos (lt_of_lt_of_le ht0 (hxy t ht)),
      FctSym.hasDerivAt_uctM' (lt_of_lt_of_le ht0 (hxy t ht))⟩) ?_ (hmem x (Or.inl rfl)) (hmem y (Or.inr rfl)) hKd
  intro t ht
  have ht1 := hxy t ht
  have htp : 0 < t := lt_of_lt_of_le ht0 ht1
  have h1 : mPrime t ≤ 1 / t := by rw [← deriv_uctM_eq htp]; exact deriv_uctM_le htp
  have h2 : 0 < mPrime t := FctSym.mPrime_pos htp
  have h3 : uctM (τa / 2) ≤ uctM t := uctM_strictMonoOn.monotoneOn ht0 htp ht1
  rw [abs_of_pos h2]
  have h4 : 1 / t ≤ 1 / (τa / 2) := one_div_le_one_div_of_le ht0 ht1
  calc mPrime t ≤ 1 / (τa / 2) := h1.trans h4
    _ = 1 / ((τa / 2) * uctM (τa / 2)) * uctM (τa / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)


end FormalResearch.SignUncertainty
