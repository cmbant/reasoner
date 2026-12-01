/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacFDev

/-!
# Macroscopic band `fct:warp-asymp` (3): the normalised real amplitude `G` of the saddle zone

`smooth_ext`: a function smooth on `(0, e)` agrees, near every point of `[a, b] ⊆ (0, e)`, with a globally smooth function.
`deviation_G`: if `ĝ = 1 + ψ` with `|ψ^{(j)}| ≤ θ A_j s^{-j}` on `[3s/4, 5s/4]` (`θ A_0 ≤ 1/2`, `s ≤ 1/10`, `ψ` smooth on `(0, 1/4)`), the normalised
amplitude `G(y) = y^{-1/2} ĝ(sy)/ĝ(s)` is (after a global smooth extension) exactly of the form required by `saddle_normalised`:
`G(1) = 1` and `|G^{(j)} - (y^{-1/2})^{(j)}| ≤ θ K_j` on `win0`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Finset
open scoped ContDiff Nat Real

namespace FormalResearch.SignUncertainty.FctSym

/-- A function smooth on `(0, e)` has a global smooth extension agreeing with it near every point of `[a, b] ⊆ (0, e)`. -/
lemma smooth_ext {h : ℝ → ℝ} {a b e : ℝ} (ha : 0 < a) (hab : a < b) (hbe : b < e)
    (hcd : ContDiffOn ℝ ∞ h (Ioo 0 e)) :
    ∃ h' : ℝ → ℝ, ContDiff ℝ ∞ h' ∧ ∀ t ∈ Icc a b, h' =ᶠ[𝓝 t] h := by
  set δ : ℝ := min a (e - b) / 4 with hδ
  have hδ0 : 0 < δ := by
    have : 0 < min a (e - b) := lt_min ha (by linarith)
    positivity
  have hδa : 4 * δ ≤ a := by rw [hδ]; linarith [min_le_left a (e - b)]
  have hδe : 4 * δ ≤ e - b := by rw [hδ]; linarith [min_le_right a (e - b)]
  set c₀ : ℝ := (a + b) / 2 with hc₀
  let bump : ContDiffBump c₀ := ⟨(b - a) / 2 + δ, (b - a) / 2 + 2 * δ, by linarith, by linarith⟩
  refine ⟨fun t => bump t * h t, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ Ioo 0 e
    · exact bump.contDiff.contDiffAt.mul (hcd.contDiffAt (isOpen_Ioo.mem_nhds ht))
    · have hz : ∀ x, x ≤ a - 2 * δ ∨ b + 2 * δ ≤ x → bump x = 0 := by
        intro x hx
        apply bump.zero_of_le_dist
        rw [Real.dist_eq]
        show (b - a) / 2 + 2 * δ ≤ |x - c₀|
        rcases hx with h1 | h1
        · rw [abs_of_nonpos (by rw [hc₀]; linarith)]; rw [hc₀]; linarith
        · rw [abs_of_nonneg (by rw [hc₀]; linarith)]; rw [hc₀]; linarith
      have hev : (fun t => bump t * h t) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        rcases not_and_or.mp (show ¬ (0 < t ∧ t < e) from ht) with h1 | h1
        · filter_upwards [Iio_mem_nhds (show t < a - 2 * δ by linarith [not_lt.mp h1])] with x hx
          simp [hz x (Or.inl (le_of_lt hx))]
        · filter_upwards [Ioi_mem_nhds (show b + 2 * δ < t by linarith [not_lt.mp h1])] with x hx
          simp [hz x (Or.inr (le_of_lt hx))]
      exact (contDiffAt_const).congr_of_eventuallyEq hev
  · intro t ht
    have hmem : Ioo (a - δ) (b + δ) ∈ 𝓝 t := Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    filter_upwards [hmem] with x hx
    have : bump x = 1 := by
      apply bump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      show -((b - a) / 2 + δ) ≤ x - c₀ ∧ x - c₀ ≤ (b - a) / 2 + δ
      rw [hc₀]; constructor <;> linarith [hx.1, hx.2]
    simp [this]

/-- The model amplitude `y^{-1/2}` has bounded derivatives on `win0`. -/
lemma model_deriv_le (j : ℕ) {y : ℝ} (hy : y ∈ win0) :
    |iteratedDeriv j (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) y| ≤
      2 * (∏ i ∈ range j, |(-(1 / 2 : ℝ)) - (i : ℝ)|) * (4 / 3) ^ j := by
  have hy0 : 0 < y := by linarith [hy.1]
  have hy1 : (3 / 4 : ℝ) ≤ y := hy.1
  have hfun : (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) = fun y : ℝ => (y - 0) ^ (-(1 / 2 : ℝ)) := by
    funext t; simp
  rw [hfun, SymW.iteratedDeriv_rpow_sub (-(1 / 2 : ℝ)) 0 j (by simpa using hy0), abs_mul, Finset.abs_prod]
  simp only [sub_zero]
  have hpow : y ^ (-(1 / 2 : ℝ) - (j : ℝ)) = y ^ (-(1 / 2 : ℝ)) * (y ^ j)⁻¹ := by
    rw [Real.rpow_sub hy0, Real.rpow_natCast, div_eq_mul_inv]
  rw [abs_of_pos (Real.rpow_pos_of_pos hy0 _), hpow]
  have h2 := rpow_neg_half_le hy
  have hP : 0 ≤ ∏ i ∈ range j, |(-(1 / 2 : ℝ)) - (i : ℝ)| := Finset.prod_nonneg fun i _ => abs_nonneg _
  have hI : (y ^ j)⁻¹ ≤ (4 / 3) ^ j := by
    have : (y ^ j)⁻¹ ≤ ((3 / 4 : ℝ) ^ j)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hy1 j)
    calc (y ^ j)⁻¹ ≤ ((3 / 4 : ℝ) ^ j)⁻¹ := this
      _ = (4 / 3) ^ j := by rw [← inv_pow]; norm_num
  have hI0 : 0 ≤ (y ^ j)⁻¹ := by positivity
  have hy2 : 0 ≤ y ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos hy0 _).le
  calc (∏ i ∈ range j, |(-(1 / 2 : ℝ)) - (i : ℝ)|) * (y ^ (-(1 / 2 : ℝ)) * (y ^ j)⁻¹)
      ≤ (∏ i ∈ range j, |(-(1 / 2 : ℝ)) - (i : ℝ)|) * (2 * (4 / 3) ^ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 hI hI0 (by norm_num)) hP
    _ = _ := by ring

/-- **The normalised real amplitude** (see the module docstring). -/
theorem deviation_G (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) :
    ∃ Kg : ℕ → ℝ, (∀ j, 0 ≤ Kg j) ∧ ∀ {s θ : ℝ} {ψ : ℝ → ℝ}, 0 < s → s ≤ 1 / 10 → 0 ≤ θ → θ * A 0 ≤ 1 / 2 →
      ContDiffOn ℝ ∞ ψ (Ioo 0 (1 / 4)) →
      (∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4), |iteratedDeriv j ψ t| ≤ θ * A j * (s ^ j)⁻¹) →
      ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ G 1 = 1 ∧
        (∀ y ∈ win0, G y = y ^ (-(1 / 2 : ℝ)) * ((1 + ψ (s * y)) / (1 + ψ s))) ∧
        ∀ (j : ℕ), ∀ y ∈ win0,
          |iteratedDeriv j G y - iteratedDeriv j (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) y| ≤ θ * Kg j := by
  set Dm : ℕ → ℝ := fun i => 2 * (∏ k ∈ range i, |(-(1 / 2 : ℝ)) - (k : ℝ)|) * (4 / 3) ^ i with hDm
  have hDm0 : ∀ i, 0 ≤ Dm i := fun i => by
    have : 0 ≤ ∏ k ∈ range i, |(-(1 / 2 : ℝ)) - (k : ℝ)| := Finset.prod_nonneg fun k _ => abs_nonneg _
    positivity
  refine ⟨fun j => ∑ i ∈ range (j + 1), (Nat.choose j i : ℝ) * Dm i * (2 * (A (j - i) + A 0)),
    fun j => Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hDm0 i))
      (by have := hA (j - i); have := hA 0; positivity), ?_⟩
  intro s θ ψ hs hs10 hθ hθA hψcd hψb
  have hs34 : 0 < 3 * s / 4 := by positivity
  obtain ⟨ψ', hψ'cd, hψ'eq⟩ := smooth_ext (h := ψ) (a := 3 * s / 4) (b := 5 * s / 4) (e := 1 / 4) hs34
    (by linarith) (by linarith) hψcd
  have hwin : ∀ y ∈ win0, s * y ∈ Icc (3 * s / 4) (5 * s / 4) := fun y hy =>
    ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  have hψ'it : ∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4), iteratedDeriv j ψ' t = iteratedDeriv j ψ t :=
    fun j t ht => (hψ'eq t ht).iteratedDeriv_eq j
  have hψ's' : ψ' s = ψ s := (hψ'eq s ⟨by linarith, by linarith⟩).eq_of_nhds
  have hψ's : |ψ' s| ≤ θ * A 0 := by
    have := hψb 0 s ⟨by linarith, by linarith⟩
    rw [hψ's']
    simpa using this
  have hden : 1 / 2 ≤ 1 + ψ' s := by linarith [(abs_le.mp hψ's).1]
  have hden0 : 0 < 1 + ψ' s := by linarith
  set Graw : ℝ → ℝ := fun y => y ^ (-(1 / 2 : ℝ)) * ((1 + ψ' (s * y)) / (1 + ψ' s)) with hGraw
  have hGcdAt : ∀ y : ℝ, 0 < y → ContDiffAt ℝ ∞ Graw y := by
    intro y hy
    have h1 : ContDiffAt ℝ ∞ (fun y : ℝ => y ^ (-(1 / 2 : ℝ))) y :=
      (contDiffAt_id (𝕜 := ℝ)).rpow_const_of_ne (by simpa using hy.ne')
    have h2 : ContDiffAt ℝ ∞ (fun y : ℝ => (1 + ψ' (s * y)) / (1 + ψ' s)) y :=
      ((contDiff_const.add (hψ'cd.comp (contDiff_const.mul contDiff_id))).div_const _).contDiffAt
    exact h1.mul h2
  have hGcd : ContDiffOn ℝ ∞ Graw (Ioo 0 (5 / 2)) := fun y hy => (hGcdAt y hy.1).contDiffWithinAt
  obtain ⟨G, hGcd', hGeq⟩ := smooth_ext (h := Graw) (a := 3 / 4) (b := 5 / 4) (e := 5 / 2) (by norm_num)
    (by norm_num) (by norm_num) hGcd
  have hGG : ∀ y ∈ win0, G y = Graw y := fun y hy => (hGeq y hy).eq_of_nhds
  have hψ'pt : ∀ y ∈ win0, ψ' (s * y) = ψ (s * y) := fun y hy => (hψ'eq _ (hwin y hy)).eq_of_nhds
  refine ⟨G, hGcd', ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) ∈ win0 := ⟨by norm_num, by norm_num⟩
    rw [hGG 1 h1]
    simp only [hGraw, Real.one_rpow, one_mul, mul_one]
    exact div_self hden0.ne'
  · intro y hy
    rw [hGG y hy]
    simp only [hGraw, hψ'pt y hy, hψ's']
  · intro j y hy
    have hy0 : 0 < y := by linarith [hy.1]
    set model : ℝ → ℝ := fun t => t ^ (-(1 / 2 : ℝ)) with hmodel
    set Hm : ℝ → ℝ := fun y => (1 + ψ' s)⁻¹ * (ψ' (s * y) - ψ' s) with hHm
    have hle_top : (j : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hmodcd : ContDiffAt ℝ j model y :=
      ((contDiffAt_id (𝕜 := ℝ)).rpow_const_of_ne (by simpa using hy0.ne')).of_le hle_top
    have hHmcd : ContDiffAt ℝ j Hm y := by
      have : ContDiff ℝ ∞ Hm := contDiff_const.mul ((hψ'cd.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)
      exact this.contDiffAt.of_le hle_top
    have hprodcd : ContDiffAt ℝ j (model * Hm) y := hmodcd.mul hHmcd
    have hGrawEq : Graw = fun y => model y + (model * Hm) y := by
      funext y'
      simp only [hGraw, hmodel, hHm, Pi.mul_apply]
      field_simp
      ring
    have hsplit : iteratedDeriv j Graw y = iteratedDeriv j model y + iteratedDeriv j (model * Hm) y := by
      rw [hGrawEq]
      exact iteratedDeriv_fun_add hmodcd hprodcd
    rw [(hGeq y hy).iteratedDeriv_eq j, hsplit, add_sub_cancel_left, iteratedDeriv_mul hmodcd hHmcd]
    -- derivative bounds of `Hm`
    have hHmb : ∀ l : ℕ, |iteratedDeriv l Hm y| ≤ 2 * θ * (A l + A 0) := by
      intro l
      have hsy := hwin y hy
      have hbl := hψb l (s * y) hsy
      have hsl : 0 < s ^ l := pow_pos hs l
      rw [hHm]
      rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr hden0)]
      have hinv : (1 + ψ' s)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hden0 (by norm_num)]; linarith
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp only [iteratedDeriv_zero]
        have h0 := hψb 0 (s * y) hsy
        simp only [iteratedDeriv_zero, pow_zero, inv_one, mul_one] at h0
        rw [hψ'pt y hy] at *
        have : |ψ (s * y) - ψ' s| ≤ 2 * (θ * A 0) := by
          have := abs_sub (ψ (s * y)) (ψ' s)
          linarith only [this, h0, hψ's]
        calc (1 + ψ' s)⁻¹ * |ψ (s * y) - ψ' s| ≤ 2 * (2 * (θ * A 0)) :=
              mul_le_mul hinv this (abs_nonneg _) (by norm_num)
          _ ≤ 2 * θ * (A 0 + A 0) := by nlinarith [mul_nonneg hθ (hA 0)]
      · have hcl : iteratedDeriv l (fun y => ψ' (s * y) - ψ' s) y = s ^ l * iteratedDeriv l ψ' (s * y) := by
          obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
          have hderivc : deriv (fun y => ψ' (s * y) - ψ' s) = deriv (fun y => ψ' (s * y)) := by
            funext t; exact deriv_sub_const _
          rw [iteratedDeriv_succ', hderivc, ← iteratedDeriv_succ']
          have := congrFun (iteratedDeriv_comp_const_mul (n := n + 1) (f := ψ')
            (hψ'cd.of_le (WithTop.coe_le_coe.mpr le_top)) s) y
          simpa using this
        rw [hcl, abs_mul, abs_of_pos hsl, hψ'it l (s * y) hsy]
        have h2 : s ^ l * |iteratedDeriv l ψ (s * y)| ≤ θ * A l := by
          calc s ^ l * |iteratedDeriv l ψ (s * y)| ≤ s ^ l * (θ * A l * (s ^ l)⁻¹) :=
                mul_le_mul_of_nonneg_left hbl hsl.le
            _ = θ * A l := by field_simp
        calc (1 + ψ' s)⁻¹ * (s ^ l * |iteratedDeriv l ψ (s * y)|) ≤ 2 * (θ * A l) :=
              mul_le_mul hinv h2 (by positivity) (by norm_num)
          _ ≤ 2 * θ * (A l + A 0) := by nlinarith [mul_nonneg hθ (hA 0)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [abs_mul, abs_mul, Nat.abs_cast]
    have hmi := model_deriv_le i hy
    have hHi := hHmb (j - i)
    have hch : (0 : ℝ) ≤ (Nat.choose j i : ℝ) := Nat.cast_nonneg _
    calc (Nat.choose j i : ℝ) * |iteratedDeriv i model y| * |iteratedDeriv (j - i) Hm y|
        ≤ (Nat.choose j i : ℝ) * Dm i * (2 * θ * (A (j - i) + A 0)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmi hch) hHi (abs_nonneg _) (mul_nonneg hch (hDm0 i))
      _ = θ * ((Nat.choose j i : ℝ) * Dm i * (2 * (A (j - i) + A 0))) := by ring

/-- info: 'FormalResearch.SignUncertainty.FctSym.deviation_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deviation_G

end FormalResearch.SignUncertainty.FctSym
