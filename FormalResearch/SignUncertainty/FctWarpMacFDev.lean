/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacSaddleNorm
public import FormalResearch.SignUncertainty.FctWarpMacMQuad
public import FormalResearch.SignUncertainty.FctWarpMacRSharp

/-!
# Macroscopic band `fct:warp-asymp` (3): the deviation `F` of the saddle zone

If `R(t) = π² t²/12 + h(t)` and `L = R(s)`, the saddle-zone deviation of the dispersion from the quadratic model is
`F(y) = R(sy)/L - y² = (h(sy) - y² h(s))/L` (this is `F(1) = 0`: the saddle `s` solves `R(s) = L`).
`deviation_F`: if `|h^{(j)}(t)| ≤ η H_j s^{-j}` on `[3s/4, 5s/4]` (a symbol bound of weight `η` on the saddle window), then there
is a globally smooth `F` (the formula, cut off outside `[5s/8, 11s/8]` of `h`) with `F(1) = 0` and
`|F^{(j)}| ≤ (η/L) (H_j + 3 H_0)` on `win0 = [3/4, 5/4]`, i.e. exactly the hypotheses of `phaseOfF_props` with `δ = η/L`.
`h_dev_bounds`: for the concrete `h = R - π²t²/12` (`R = farR`) these symbol bounds hold on `[3s/4, 5s/4]`, `0 < s ≤ 1/10`, with
`η = s⁴ + (1 + K₄)(τ₁⁴ + τ₁⁶/s)`, `τ₁ = c^{-1/4}` (from `uctM_sub_quad_symW` and `farR_err_sharp`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Finset
open scoped ContDiff Nat Real

open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty.FctSym

/-- `|(y²)^{(j)}| ≤ 3` on `win0`. -/
lemma iteratedDeriv_sq_le (j : ℕ) {y : ℝ} (hy : y ∈ win0) :
    |iteratedDeriv j (fun y : ℝ => y ^ 2) y| ≤ 3 := by
  have hy1 : (3 / 4 : ℝ) ≤ y := hy.1
  have hy2 : y ≤ 5 / 4 := hy.2
  rcases Nat.lt_or_ge j 3 with hj | hj
  · interval_cases j
    · simp only [iteratedDeriv_zero]
      rw [abs_of_nonneg (by positivity)]; nlinarith
    · have e1 : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := by funext z; simp
      rw [iteratedDeriv_one, e1]
      show |2 * y| ≤ 3
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : iteratedDeriv 2 (fun y : ℝ => y ^ 2) = fun _ => 2 := by
        funext z
        have e1 : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := by funext z; simp
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, e1]
        simp
      rw [this]; norm_num
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
    have h3 : deriv (deriv (deriv (fun y : ℝ => y ^ 2))) = fun _ => 0 := by
      funext z
      have e1 : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := by funext z; simp
      rw [e1]
      have e2 : deriv (fun y : ℝ => 2 * y) = fun _ => 2 := by funext z; simp
      rw [e2]; simp
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', h3]
    simp

/-- **The saddle-zone deviation** (see the module docstring). -/
theorem deviation_F (H : ℕ → ℝ) (hH : ∀ j, 0 ≤ H j) {s L η : ℝ} {h : ℝ → ℝ} (hs : 0 < s) (hL : 0 < L)
    (hη : 0 ≤ η) (hcd : ContDiffOn ℝ ∞ h (Ioi 0))
    (hb : ∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4), |iteratedDeriv j h t| ≤ η * H j * (s ^ j)⁻¹) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ F 1 = 0 ∧
      (∀ y ∈ Icc (5 / 8 : ℝ) (11 / 8), F y = (h (s * y) - y ^ 2 * h s) / L) ∧
      ∀ (j : ℕ), ∀ y ∈ win0, |iteratedDeriv j F y| ≤ (η / L) * (H j + 3 * H 0) := by
  let bump : ContDiffBump s := ⟨3 * s / 8, s / 2, by positivity, by linarith⟩
  set h' : ℝ → ℝ := fun t => bump t * h t with hh'
  have hbump_in : ∀ x ∈ Icc (5 * s / 8) (11 * s / 8), bump x = 1 := by
    intro x hx
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    show -(3 * s / 8) ≤ x - s ∧ x - s ≤ 3 * s / 8
    constructor <;> linarith [hx.1, hx.2]
  have hh'_cd : ContDiff ℝ ∞ h' := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : 0 < t
    · exact bump.contDiff.contDiffAt.mul ((hcd.contDiffAt (isOpen_Ioi.mem_nhds ht)))
    · have hev : h' =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (show t < s / 2 by linarith [not_lt.mp ht])] with x hx
        have : bump x = 0 := by
          apply bump.zero_of_le_dist
          rw [Real.dist_eq]
          show s / 2 ≤ |x - s|
          rw [abs_of_neg (by linarith [(Set.mem_Iio.mp hx)])]
          linarith [(Set.mem_Iio.mp hx)]
        simp [hh', this]
      exact (contDiffAt_const).congr_of_eventuallyEq hev
  have hh'_eq : ∀ t ∈ Icc (5 * s / 8) (11 * s / 8), h' t = h t := by
    intro t ht
    simp only [hh', hbump_in t ht, one_mul]
  have hh'_it : ∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4), iteratedDeriv j h' t = iteratedDeriv j h t := by
    intro j t ht
    have hmem : Ioo (5 * s / 8) (11 * s / 8) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    exact Filter.EventuallyEq.iteratedDeriv_eq j (Filter.eventually_of_mem hmem fun x hx => hh'_eq x (Ioo_subset_Icc_self hx))
  have hs_h : h' s = h s := hh'_eq s ⟨by linarith, by linarith⟩
  set F : ℝ → ℝ := fun y => L⁻¹ * (h' (s * y) - h' s * y ^ 2) with hF
  have hF_cd : ContDiff ℝ ∞ F := by
    refine contDiff_const.mul ?_
    exact (hh'_cd.comp (contDiff_const.mul contDiff_id)).sub (contDiff_const.mul (contDiff_id.pow 2))
  refine ⟨F, hF_cd, ?_, ?_, ?_⟩
  · simp [hF]
  · intro y hy
    have hsy : s * y ∈ Icc (5 * s / 8) (11 * s / 8) := by
      constructor <;> nlinarith [hy.1, hy.2]
    simp only [hF, hh'_eq _ hsy, hs_h]
    field_simp
  · intro j y hy
    have hy1 : (3 / 4 : ℝ) ≤ y := hy.1
    have hy2 : y ≤ 5 / 4 := hy.2
    have hsy : s * y ∈ Icc (3 * s / 4) (5 * s / 4) := by
      constructor <;> nlinarith
    have hle : (j : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hcdj : ContDiff ℝ j h' := hh'_cd.of_le hle
    have e1 := iteratedDeriv_const_mul_field (n := j) (x := y) L⁻¹ (fun y => h' (s * y) - h' s * y ^ 2)
    have hA : ContDiffAt ℝ j (fun y => h' (s * y)) y :=
      (hcdj.comp (contDiff_const.mul contDiff_id)).contDiffAt
    have hB : ContDiffAt ℝ j (fun y : ℝ => h' s * y ^ 2) y :=
      (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt
    have e2 := iteratedDeriv_fun_sub hA hB
    have e3 := congrFun (iteratedDeriv_comp_const_mul hcdj s) y
    have e4 := iteratedDeriv_const_mul_field (n := j) (x := y) (h' s) (fun y : ℝ => y ^ 2)
    have eF : iteratedDeriv j F y = L⁻¹ * (s ^ j * iteratedDeriv j h' (s * y) -
        h' s * iteratedDeriv j (fun y : ℝ => y ^ 2) y) := by
      rw [hF]
      refine e1.trans ?_
      rw [e2, e3, e4]
    rw [eF, hh'_it j _ hsy]
    have hbA := hb j _ hsy
    have hb0 := hb 0 s ⟨by linarith, by linarith⟩
    have hsq := iteratedDeriv_sq_le j hy
    have hspos : 0 < s ^ j := pow_pos hs j
    have hA' : |s ^ j * iteratedDeriv j h (s * y)| ≤ η * H j := by
      rw [abs_mul, abs_of_pos hspos]
      calc s ^ j * |iteratedDeriv j h (s * y)| ≤ s ^ j * (η * H j * (s ^ j)⁻¹) :=
            mul_le_mul_of_nonneg_left hbA hspos.le
        _ = η * H j := by field_simp
    have hB' : |h' s * iteratedDeriv j (fun y : ℝ => y ^ 2) y| ≤ 3 * (η * H 0) := by
      rw [abs_mul, hs_h]
      simp only [iteratedDeriv_zero, pow_zero, inv_one, mul_one] at hb0
      calc |h s| * |iteratedDeriv j (fun y : ℝ => y ^ 2) y| ≤ (η * H 0) * 3 :=
            mul_le_mul hb0 hsq (abs_nonneg _) (mul_nonneg hη (hH 0))
        _ = 3 * (η * H 0) := by ring
    rw [abs_mul, abs_of_pos (inv_pos.mpr hL)]
    have hsub := abs_sub (s ^ j * iteratedDeriv j h (s * y)) (h' s * iteratedDeriv j (fun y : ℝ => y ^ 2) y)
    calc L⁻¹ * |s ^ j * iteratedDeriv j h (s * y) - h' s * iteratedDeriv j (fun y : ℝ => y ^ 2) y|
        ≤ L⁻¹ * (η * H j + 3 * (η * H 0)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hsub, hA', hB']) (inv_pos.mpr hL).le
      _ = η / L * (H j + 3 * H 0) := by field_simp

/-- info: 'FormalResearch.SignUncertainty.FctSym.deviation_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deviation_F

end FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- **Symbol bounds of `h = R - π²t²/12` on the saddle window `[3s/4, 5s/4]`**, `0 < s ≤ 1/10`:
`|h^{(j)}(t)| ≤ η H_j s^{-j}` with `η = s⁴ + (1 + K₄)(τ₁⁴ + τ₁⁶/s)`, `τ₁ = c^{-1/4}`; `h` is smooth on `(0, ∞)`. -/
theorem h_dev_bounds (kind : StripKernelChoice) : ∃ (H : ℕ → ℝ) (c₀ : ℝ), (∀ j, 0 ≤ H j) ∧ 16 ≤ c₀ ∧
    ∀ {K4 ε c α s : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → 0 < s → s ≤ 1 / 10 →
      ContDiffOn ℝ ∞ (fun t => farRK kind K4 ε c α t - π ^ 2 / 12 * t ^ 2) (Ioi 0) ∧
      ∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4),
        |iteratedDeriv j (fun t => farRK kind K4 ε c α t - π ^ 2 / 12 * t ^ 2) t| ≤
          (s ^ 4 + (1 + K4) * ((c ^ (-(1 / 4 : ℝ))) ^ 4 + (c ^ (-(1 / 4 : ℝ))) ^ 6 / s)) *
            H j * (s ^ j)⁻¹ := by
  obtain ⟨D, hD0, hD⟩ := farR_err_sharp kind
  obtain ⟨Kq, hKq⟩ := uctM_sub_quad_symW
  obtain ⟨_, c₀, _, hc₀, hRb⟩ := farR_boundsK kind 0
  have hKq0 : ∀ j, 0 ≤ Kq j := hKq.K_nonneg
  refine ⟨fun j => (5 / 4) ^ 4 * (4 / 3) ^ j * Kq j + (4 / 3) ^ (j + 1) * D j, c₀,
    fun j => add_nonneg (by have := hKq0 j; positivity) (by have := hD0 j; positivity), hc₀, ?_⟩
  intro K4 ε c α s hK4 hε hc hτD hK4τ hα hs hs10
  have hc16 : 16 ≤ c := le_trans hc₀ hc
  have hc0 : 0 < c := by linarith only [hc16]
  have hc1 : 1 ≤ c := by linarith only [hc16]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hα2 : |α| ≤ 2 * τ₁ ^ 2 := by
    have : 0 ≤ τ₁ ^ 2 := sq_nonneg _
    linarith only [hα, this]
  obtain ⟨hR_cd, -, -⟩ := hRb hK4 hε hc hτD hK4τ hα2
  have hm_cd : ContDiffOn ℝ ∞ uctM (Ioi 0) := CtMDeriv.contDiffOn_hankelEdgeM
  have hquad : ContDiff ℝ ∞ (fun t : ℝ => π ^ 2 / 12 * t ^ 2) := contDiff_const.mul (contDiff_id.pow 2)
  have hh_cd : ContDiffOn ℝ ∞ (fun t => farRK kind K4 ε c α t - π ^ 2 / 12 * t ^ 2) (Ioi 0) :=
    hR_cd.sub hquad.contDiffOn
  refine ⟨hh_cd, ?_⟩
  intro j t ht
  have hs34 : 0 < 3 * s / 4 := by positivity
  have ht0 : 0 < t := lt_of_lt_of_le hs34 ht.1
  have ht8 : t ≤ 1 / 8 := by linarith [ht.2]
  have hRat : ContDiffAt ℝ j (farRK kind K4 ε c α) t :=
    (hR_cd.contDiffAt (isOpen_Ioi.mem_nhds ht0)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hmat : ContDiffAt ℝ j uctM t :=
    (hm_cd.contDiffAt (isOpen_Ioi.mem_nhds ht0)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hqat : ContDiffAt ℝ j (fun t : ℝ => π ^ 2 / 12 * t ^ 2) t :=
    (hquad.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have e1 : iteratedDeriv j (fun t => farRK kind K4 ε c α t - π ^ 2 / 12 * t ^ 2) t =
      iteratedDeriv j (farRK kind K4 ε c α) t - iteratedDeriv j (fun t : ℝ => π ^ 2 / 12 * t ^ 2) t :=
    iteratedDeriv_fun_sub hRat hqat
  have e2 : iteratedDeriv j (fun t => uctM t - π ^ 2 / 12 * t ^ 2) t =
      iteratedDeriv j uctM t - iteratedDeriv j (fun t : ℝ => π ^ 2 / 12 * t ^ 2) t :=
    iteratedDeriv_fun_sub hmat hqat
  have hsplit : iteratedDeriv j (fun t => farRK kind K4 ε c α t - π ^ 2 / 12 * t ^ 2) t =
      (iteratedDeriv j (farRK kind K4 ε c α) t - iteratedDeriv j uctM t) +
        iteratedDeriv j (fun t => uctM t - π ^ 2 / 12 * t ^ 2) t := by
    rw [e1, e2]; ring
  have hq := hKq.bound j t ⟨ht0, ht8⟩
  have hE := hD hK4 hε hc16 hτD hK4τ hα j t ht0
  -- elementary comparisons
  have hP1 : 1 ≤ (s ^ j)⁻¹ := (one_le_inv₀ (pow_pos hs j)).mpr (pow_le_one₀ hs.le (by linarith))
  have hP0 : 0 < (s ^ j)⁻¹ := by positivity
  have h43 : (1 : ℝ) ≤ (4 / 3) ^ j := one_le_pow₀ (by norm_num)
  have h43' : (1 : ℝ) ≤ (4 / 3) ^ (j + 1) := one_le_pow₀ (by norm_num)
  have ht4 : t ^ 4 ≤ (5 / 4) ^ 4 * s ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ ht0.le (by linarith [ht.2]) 4
  have hinvj : (t ^ j)⁻¹ ≤ (4 / 3) ^ j * (s ^ j)⁻¹ := by
    have : ((3 * s / 4) ^ j)⁻¹ = (4 / 3) ^ j * (s ^ j)⁻¹ := by
      rw [div_pow, mul_pow, div_pow]; field_simp
    rw [← this]
    exact inv_anti₀ (pow_pos hs34 _) (pow_le_pow_left₀ hs34.le ht.1 j)
  have hinvj1 : (t ^ (j + 1))⁻¹ ≤ (4 / 3) ^ (j + 1) * (s ^ j)⁻¹ * s⁻¹ := by
    have : ((3 * s / 4) ^ (j + 1))⁻¹ = (4 / 3) ^ (j + 1) * (s ^ j)⁻¹ * s⁻¹ := by
      rw [div_pow, mul_pow, div_pow, pow_succ s j]; field_simp
    rw [← this]
    exact inv_anti₀ (pow_pos hs34 _) (pow_le_pow_left₀ hs34.le ht.1 (j + 1))
  have hKj := hKq0 j
  have hDj := hD0 j
  have hK4n : 0 ≤ 1 + K4 := by linarith only [hK4]
  -- the two pieces
  set A : ℝ := (5 / 4) ^ 4 * (4 / 3) ^ j * Kq j with hA
  set B : ℝ := (4 / 3) ^ (j + 1) * D j with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  set Y : ℝ := (1 + K4) * (τ₁ ^ 4 + τ₁ ^ 6 / s) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hX0 : 0 ≤ s ^ 4 := by positivity
  have u1 : |iteratedDeriv j (fun t => uctM t - π ^ 2 / 12 * t ^ 2) t| ≤ A * s ^ 4 * (s ^ j)⁻¹ := by
    refine hq.trans ?_
    calc Kq j * t ^ 4 * (t ^ j)⁻¹ ≤ Kq j * ((5 / 4) ^ 4 * s ^ 4) * ((4 / 3) ^ j * (s ^ j)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht4 hKj) hinvj (by positivity) (by positivity)
      _ = A * s ^ 4 * (s ^ j)⁻¹ := by rw [hA]; ring
  have u2 : |iteratedDeriv j (farRK kind K4 ε c α) t - iteratedDeriv j uctM t| ≤ B * Y * (s ^ j)⁻¹ := by
    refine hE.trans ?_
    have hτ4 : τ₁ ^ 4 ≤ (4 / 3) ^ (j + 1) * (s ^ j)⁻¹ * τ₁ ^ 4 := by
      have : 1 ≤ (4 / 3) ^ (j + 1) * (s ^ j)⁻¹ := one_le_mul_of_one_le_of_one_le h43' hP1
      exact le_mul_of_one_le_left (by positivity) this
    have hτ6 : τ₁ ^ 6 * (t ^ (j + 1))⁻¹ ≤ (4 / 3) ^ (j + 1) * (s ^ j)⁻¹ * (τ₁ ^ 6 / s) := by
      calc τ₁ ^ 6 * (t ^ (j + 1))⁻¹ ≤ τ₁ ^ 6 * ((4 / 3) ^ (j + 1) * (s ^ j)⁻¹ * s⁻¹) :=
            mul_le_mul_of_nonneg_left hinvj1 (by positivity)
        _ = _ := by rw [div_eq_mul_inv]; ring
    calc D j * (1 + K4) * (τ₁ ^ 4 + τ₁ ^ 6 * (t ^ (j + 1))⁻¹)
        ≤ D j * (1 + K4) * ((4 / 3) ^ (j + 1) * (s ^ j)⁻¹ * (τ₁ ^ 4 + τ₁ ^ 6 / s)) :=
          mul_le_mul_of_nonneg_left (by rw [mul_add]; linarith only [hτ4, hτ6]) (by positivity)
      _ = B * Y * (s ^ j)⁻¹ := by rw [hB, hY]; ring
  rw [hsplit]
  have hsum := abs_add_le (iteratedDeriv j (farRK kind K4 ε c α) t - iteratedDeriv j uctM t)
    (iteratedDeriv j (fun t => uctM t - π ^ 2 / 12 * t ^ 2) t)
  have hfin : A * s ^ 4 * (s ^ j)⁻¹ + B * Y * (s ^ j)⁻¹ ≤ (s ^ 4 + Y) * (A + B) * (s ^ j)⁻¹ := by
    have hd : (s ^ 4 + Y) * (A + B) - (A * s ^ 4 + B * Y) = A * Y + B * s ^ 4 := by ring
    have h1 := mul_nonneg hA0 hY0
    have h2 := mul_nonneg hB0 hX0
    have this : A * s ^ 4 + B * Y ≤ (s ^ 4 + Y) * (A + B) := by linarith only [hd, h1, h2]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right this hP0.le
  show _ ≤ (s ^ 4 + Y) * (A + B) * (s ^ j)⁻¹
  linarith only [hsum, u1, u2, hfin]

/-- info: 'FormalResearch.SignUncertainty.h_dev_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_dev_bounds

end FormalResearch.SignUncertainty
