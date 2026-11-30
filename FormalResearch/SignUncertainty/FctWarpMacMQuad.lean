/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacRSharp
public import FormalResearch.SignUncertainty.FctWarpFarEndA

/-!
# Macroscopic band `fct:warp-asymp` (3): `m` is `π² t²/12` up to a symbol of weight `t⁴`

`uctM_sub_quad_symW`: `m(t) - (π²/12) t² = t² (mQ(t) - mQ(0)) ∈ SymW (0, 1/8] (t⁴)`, i.e.
`|(m - π²t²/12)^{(j)}(t)| ≤ K_j t^{4-j}` for all `j` and `0 < t ≤ 1/8` (`mQ` even and smooth, so `mQ - mQ(0) = O(t²)` in the symbol sense).
This is the quadratic model of the saddle zone: with `F(y) = R(sy)/L - y²` the contribution of `m` to `F` is `O(s²) = O(u)`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- For an even `C²` function: `f'(0) = 0` and `|f'(x)| ≤ M |x|` when `|f''| ≤ M`. -/
lemma even_deriv_le {f : ℝ → ℝ} {δ M : ℝ} (hcd : ContDiffOn ℝ 2 f (Ioo (-δ) δ))
    (heven : ∀ t, |t| < δ → f (-t) = f t) (hM : ∀ x, |x| < δ → |deriv (deriv f) x| ≤ M) :
    ∀ x : ℝ, |x| < δ → |deriv f x| ≤ M * |x| := by
  have hopen : IsOpen (Ioo (-δ) δ) := isOpen_Ioo
  have hmem : ∀ x : ℝ, |x| < δ → x ∈ Ioo (-δ) δ := fun x hx => abs_lt.mp hx
  have hd1 : ContDiffOn ℝ 1 (deriv f) (Ioo (-δ) δ) := hcd.deriv_of_isOpen hopen (by norm_num)
  have hfdd : ∀ x ∈ Ioo (-δ) δ, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x hx =>
    ((hd1.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hx)).hasDerivAt
  intro x hx
  have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg x) hx
  have hf0 : deriv f 0 = 0 := by
    have hev : (fun x => f (-x)) =ᶠ[𝓝 (0 : ℝ)] f := by
      filter_upwards [Ioo_mem_nhds (show (-δ : ℝ) < 0 by linarith) (show (0 : ℝ) < δ by linarith)] with x hx
      exact heven x (abs_lt.mpr ⟨hx.1, hx.2⟩)
    have h3 := hev.deriv_eq
    rw [deriv_comp_neg] at h3
    simp only [neg_zero] at h3
    linarith
  have hsub : uIcc 0 x ⊆ Ioo (-δ) δ := fun y hy => hmem y (by
    rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_lt]; constructor <;> linarith [abs_lt.mp hx |>.1, abs_lt.mp hx |>.2]
    · rw [abs_lt]; constructor <;> linarith [abs_lt.mp hx |>.1, abs_lt.mp hx |>.2])
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := deriv f) (s := uIcc 0 x) (C := M)
    (fun y hy => (hfdd y (hsub hy)).hasDerivWithinAt)
    (fun y hy => by
      have := hM y (by
        have := hsub hy
        exact abs_lt.mpr ⟨this.1, this.2⟩)
      simpa using this)
    (convex_uIcc 0 x) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [hf0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
  exact hmvt

/-- `mQ - mQ(0) ∈ SymW (0, 1/8] (t²)`. -/
lemma mQ_sub_symW : ∃ K : ℕ → ℝ, SymW (Ioc (0 : ℝ) (1 / 8)) (fun t => t ^ 2) K (fun t => mQ t - π ^ 2 / 12) := by
  choose B hB using fun j => CtMDeriv.bdd_iter_on_compact (isOpen_Ioo (a := (-1 / 4 : ℝ)) (b := 1 / 4))
    contDiffOn_mQ (isCompact_Icc (a := (-1 / 5 : ℝ)) (b := 1 / 5))
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) j
  have hB2 : ∀ x : ℝ, |x| < 1 / 5 → |deriv (deriv mQ) x| ≤ B 2 := fun x hx => by
    have := hB 2 x ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using this
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by
    exact_mod_cast (show ((2 : ℕ) : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have hcd2 : ContDiffOn ℝ 2 mQ (Ioo (-(1 / 5 : ℝ)) (1 / 5)) :=
    (contDiffOn_mQ.of_le h2le).mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hev : ∀ t : ℝ, |t| < 1 / 5 → mQ (-t) = mQ t := fun t _ => mQ_even t
  have h0 := even_sub_le hcd2 hev hB2
  have h1 := even_deriv_le hcd2 hev hB2
  have hBnn : ∀ j, 0 ≤ B j := fun j => (abs_nonneg _).trans (hB j 0 ⟨by norm_num, by norm_num⟩)
  have hderivc : deriv (fun t => mQ t - π ^ 2 / 12) = deriv mQ := by
    funext t; exact deriv_sub_const _
  have hit : ∀ n : ℕ, iteratedDeriv (n + 1) (fun t => mQ t - π ^ 2 / 12) = iteratedDeriv (n + 1) mQ := by
    intro n
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderivc]
  refine ⟨fun r => B 2 + B r, ?_⟩
  refine ⟨fun x hx => hx.1, ⟨Ioo (-1 / 4) (1 / 4), isOpen_Ioo, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    (contDiffOn_mQ.sub contDiffOn_const)⟩, fun r => add_nonneg (hBnn 2) (hBnn r), fun x hx => sq_nonneg x, ?_⟩
  intro r x hx
  have hx0 : 0 < x := hx.1
  have hx8 : x ≤ 1 / 8 := hx.2
  have hxabs : |x| < 1 / 5 := by rw [abs_of_pos hx0]; linarith
  have hx1 : x ≤ 1 := by linarith
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · interval_cases r
    · -- `r = 0`
      simp only [iteratedDeriv_zero]
      have hh := h0 x hxabs
      rw [mQ_zero] at hh
      calc |mQ x - π ^ 2 / 12| ≤ B 2 * x ^ 2 := hh
        _ ≤ (B 2 + B 0) * x ^ 2 * (x ^ 0)⁻¹ := by
          simp only [pow_zero, inv_one, mul_one]
          nlinarith [hBnn 0, sq_nonneg x]
    · -- `r = 1`
      rw [hit 0]
      simp only [zero_add, iteratedDeriv_one]
      have hh := h1 x hxabs
      rw [abs_of_pos hx0] at hh
      calc |deriv mQ x| ≤ B 2 * x := hh
        _ ≤ (B 2 + B 1) * x ^ 2 * (x ^ 1)⁻¹ := by
          have : x ^ 2 * (x ^ 1)⁻¹ = x := by field_simp
          rw [mul_assoc, this]
          nlinarith [hBnn 1, hx0]
    · -- `r = 2`
      rw [hit 1]
      have hh := hB 2 x ⟨by linarith, by linarith⟩
      calc |iteratedDeriv (1 + 1) mQ x| ≤ B 2 := hh
        _ ≤ (B 2 + B 2) * x ^ 2 * (x ^ 2)⁻¹ := by
          have : x ^ 2 * (x ^ 2)⁻¹ = 1 := by field_simp
          rw [mul_assoc, this]
          nlinarith [hBnn 2]
  · -- `r ≥ 3`
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    rw [hit n]
    have hh := hB (n + 1) x ⟨by linarith, by linarith⟩
    have hge : 1 ≤ x ^ 2 * (x ^ (n + 1))⁻¹ := by
      have e : x ^ 2 * (x ^ (n + 1))⁻¹ = (x ^ (n - 1))⁻¹ := by
        have : n + 1 = 2 + (n - 1) := by omega
        rw [this, pow_add]; field_simp
      rw [e]
      exact (one_le_inv₀ (pow_pos hx0 _)).mpr (pow_le_one₀ hx0.le hx1)
    calc |iteratedDeriv (n + 1) mQ x| ≤ B (n + 1) := hh
      _ ≤ B (n + 1) * (x ^ 2 * (x ^ (n + 1))⁻¹) := le_mul_of_one_le_right (hBnn _) hge
      _ ≤ (B 2 + B (n + 1)) * x ^ 2 * (x ^ (n + 1))⁻¹ := by
          have : 0 ≤ B 2 * (x ^ 2 * (x ^ (n + 1))⁻¹) := mul_nonneg (hBnn 2) (by positivity)
          nlinarith [this]

/-- **`m - π² t²/12 ∈ SymW (0, 1/8] (t⁴)`**: `|(m - π²t²/12)^{(j)}(t)| ≤ K_j t⁴ (t^j)⁻¹` on `(0, 1/8]`. -/
lemma uctM_sub_quad_symW : ∃ K : ℕ → ℝ,
    SymW (Ioc (0 : ℝ) (1 / 8)) (fun t => t ^ 4) K (fun t => uctM t - π ^ 2 / 12 * t ^ 2) := by
  obtain ⟨K, hK⟩ := mQ_sub_symW
  have hrp := SymW.rpow_gen (S := Ioc (0 : ℝ) (1 / 8)) (fun x hx => hx.1) 1 (2 : ℝ)
  have hmul := hrp.mul hK
  refine ⟨_, (hmul.congr (U := Ioo 0 (1 / 4)) isOpen_Ioo
    (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) (g := fun t => uctM t - π ^ 2 / 12 * t ^ 2) (fun x hx => ?_)).of_le
    (fun x hx => ?_) (fun _ => le_rfl)⟩
  · have hx0 : 0 < x := hx.1
    simp only [uctM_eq_sq_mul_mQ hx0, Real.rpow_two]
    ring
  · have hx0 : 0 < x := hx.1
    simp only [abs_one, one_mul, Real.rpow_two]
    nlinarith [sq_nonneg x]

/-- info: 'FormalResearch.SignUncertainty.uctM_sub_quad_symW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uctM_sub_quad_symW

end FormalResearch.SignUncertainty
