/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.CtMorseCov

/-!
# The modulus of the saddle expansion to relative order `μ⁻⁴`

Source: `constant_terms_five.tex`, `fct:warp-asymp` (3), saddle zone (the modulus of `e^{-iπ/4}√(2π/μ)[B(0) + i B''(0)/(2μ)
- B⁗(0)/(8μ²) + ... ]` for real `B`, the `μ⁻³` term being purely imaginary).

For real `b₀ ≥ m₀ > 0`, `|b₂|, |b₄|, |b₆| ≤ M` and `‖R‖ ≤ κ s⁴`, with `s = 1/μ` small:
`|(b₀ - b₄s²/8) + i(-b₂s/2 + b₆s³/48) + R| ≤ b₀ - b₄s²/8 + b₂²s²/(8b₀) + K s⁴`, `K = modK M m₀ κ`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Nat Real

namespace FormalResearch.SignUncertainty.FctSym

/-- Explicit constant of the modulus bound. -/
noncomputable def modK (M m₀ κ : ℝ) : ℝ :=
  κ + M ^ 2 * ((M / 8 + κ) * 2 / m₀ ^ 2) / 8 + (M * (M / 48 + κ) + (M / 48 + κ) ^ 2) / (2 * m₀) +
    (M * (M / 48 + κ) + (M / 48 + κ) ^ 2) * ((M / 8 + κ) * 2 / m₀ ^ 2) / 2

lemma modK_nonneg {M m₀ κ : ℝ} (hM : 0 ≤ M) (hm₀ : 0 < m₀) (hκ : 0 ≤ κ) : 0 ≤ modK M m₀ κ := by
  unfold modK; positivity

set_option maxHeartbeats 400000 in
/-- **Modulus of the three-term saddle expansion** (algebra). -/
theorem modulus_alg {b0 b2 b4 b6 s M m₀ κ : ℝ} {R : ℂ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M) (hm₀ : 0 < m₀)
    (hκ : 0 ≤ κ) (hb0 : m₀ ≤ b0) (hb2 : |b2| ≤ M) (hb4 : |b4| ≤ M) (hb6 : |b6| ≤ M) (hR : ‖R‖ ≤ κ * s ^ 4)
    (hsmall : M * s ^ 2 / 8 + κ * s ^ 4 ≤ m₀ / 2) :
    ‖(((b0 - b4 * s ^ 2 / 8 : ℝ) : ℂ) + ((-(b2 * s / 2) + b6 * s ^ 3 / 48 : ℝ) : ℂ) * Complex.I) + R‖ ≤
      b0 - b4 * s ^ 2 / 8 + b2 ^ 2 * s ^ 2 / (8 * b0) + modK M m₀ κ * s ^ 4 := by
  have hb0p : 0 < b0 := lt_of_lt_of_le hm₀ hb0
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
  have hs4 : s ^ 4 ≤ s ^ 3 := by nlinarith [pow_nonneg hs0.le 3]
  set x : ℝ := b0 - b4 * s ^ 2 / 8 + R.re with hx
  set e : ℝ := b6 * s ^ 3 / 48 + R.im with he
  set y : ℝ := -(b2 * s / 2) + e with hy
  have hz : (((b0 - b4 * s ^ 2 / 8 : ℝ) : ℂ) + ((-(b2 * s / 2) + b6 * s ^ 3 / 48 : ℝ) : ℂ) * Complex.I) + R =
      ⟨x, y⟩ := by
    apply Complex.ext <;> simp [hx, hy, he, ← Complex.ofReal_pow] <;> ring
  rw [hz]
  have hRre : |R.re| ≤ κ * s ^ 4 := (Complex.abs_re_le_norm R).trans hR
  have hRim : |R.im| ≤ κ * s ^ 4 := (Complex.abs_im_le_norm R).trans hR
  have hb4s : |b4 * s ^ 2 / 8| ≤ M * s ^ 2 / 8 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg s), abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have := mul_le_mul_of_nonneg_right hb4 (sq_nonneg s); linarith
  have hxlow : b0 / 2 ≤ x := by
    have h1 := abs_le.mp hb4s; have h2 := abs_le.mp hRre
    linarith
  have hxpos : 0 < x := by linarith
  have hxup : x ≤ b0 - b4 * s ^ 2 / 8 + κ * s ^ 4 := by
    have := (abs_le.mp hRre).2; linarith
  -- bound for `y²`
  set E : ℝ := M / 48 + κ with hE
  have hE0 : 0 ≤ E := by positivity
  have hes : |e| ≤ E * s ^ 3 := by
    have h1 : |b6 * s ^ 3 / 48| ≤ M * s ^ 3 / 48 := by
      rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hs0.le 3), abs_of_pos (by norm_num : (0 : ℝ) < 48)]
      have := mul_le_mul_of_nonneg_right hb6 (pow_nonneg hs0.le 3); linarith
    calc |e| ≤ |b6 * s ^ 3 / 48| + |R.im| := abs_add_le _ _
      _ ≤ M * s ^ 3 / 48 + κ * s ^ 4 := add_le_add h1 hRim
      _ ≤ M * s ^ 3 / 48 + κ * s ^ 3 := by linarith only [mul_le_mul_of_nonneg_left hs4 hκ]
      _ = E * s ^ 3 := by rw [hE]; ring
  have hy2 : y ^ 2 ≤ b2 ^ 2 * s ^ 2 / 4 + (M * E + E ^ 2) * s ^ 4 := by
    have hcross : |b2 * s / 2 * e| ≤ M * E * s ^ 4 / 2 := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hs0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |b2| * s * |e| ≤ M * s * (E * s ^ 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hb2 hs0.le) hes (abs_nonneg _) (by positivity)
      calc |b2| * s / 2 * |e| = (|b2| * s * |e|) / 2 := by ring
        _ ≤ (M * s * (E * s ^ 3)) / 2 := by linarith
        _ = M * E * s ^ 4 / 2 := by ring
    have hee : e ^ 2 ≤ E ^ 2 * s ^ 6 := by
      have h := pow_le_pow_left₀ (abs_nonneg e) hes 2
      rw [sq_abs] at h
      calc e ^ 2 ≤ (E * s ^ 3) ^ 2 := h
        _ = E ^ 2 * s ^ 6 := by ring
    have hs6 : s ^ 6 ≤ s ^ 4 := pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
    have : y ^ 2 = b2 ^ 2 * s ^ 2 / 4 - 2 * (b2 * s / 2 * e) + e ^ 2 := by rw [hy]; ring
    have hc := (abs_le.mp hcross).1
    linarith only [this, hc, hee, mul_le_mul_of_nonneg_left hs6 (sq_nonneg E)]
  -- reciprocal bound
  set K2 : ℝ := (M / 8 + κ) * 2 / m₀ ^ 2 with hK2
  have hK20 : 0 ≤ K2 := by rw [hK2]; positivity
  have hinv : 1 / x ≤ 1 / b0 + K2 * s ^ 2 := by
    have hdiff : b0 - x ≤ (M / 8 + κ) * s ^ 2 := by
      have h1 := (abs_le.mp hb4s).2; have h2 := (abs_le.mp hRre).1
      have hk : κ * s ^ 4 ≤ κ * s ^ 2 := mul_le_mul_of_nonneg_left (hs4.trans hs3) hκ
      have : b0 - x = b4 * s ^ 2 / 8 - R.re := by rw [hx]; ring
      rw [this]; linarith
    have h3 : 1 / x - 1 / b0 = (b0 - x) / (x * b0) := by field_simp
    have h4 : (b0 - x) / (x * b0) ≤ K2 * s ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hxb : m₀ ^ 2 / 2 ≤ x * b0 := by
        have h1 : b0 / 2 * b0 ≤ x * b0 := mul_le_mul_of_nonneg_right hxlow hb0p.le
        have h2 : m₀ * m₀ ≤ b0 * b0 := mul_le_mul hb0 hb0 hm₀.le hb0p.le
        calc m₀ ^ 2 / 2 = m₀ * m₀ / 2 := by ring
          _ ≤ b0 * b0 / 2 := by linarith
          _ = b0 / 2 * b0 := by ring
          _ ≤ x * b0 := h1
      have h5 : (b0 - x) ≤ (M / 8 + κ) * s ^ 2 := hdiff
      have h6 : K2 * s ^ 2 * (x * b0) ≥ K2 * s ^ 2 * (m₀ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hxb (by positivity)
      have h7 : K2 * s ^ 2 * (m₀ ^ 2 / 2) = (M / 8 + κ) * s ^ 2 := by rw [hK2]; field_simp
      linarith
    linarith
  -- norm bound
  have hnorm : ‖(⟨x, y⟩ : ℂ)‖ ≤ x + y ^ 2 / (2 * x) := by
    have hsq : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hr : 0 ≤ x + y ^ 2 / (2 * x) := by positivity
    by_contra h
    push_neg at h
    have h1 : (x + y ^ 2 / (2 * x)) ^ 2 < ‖(⟨x, y⟩ : ℂ)‖ ^ 2 := pow_lt_pow_left₀ h hr two_ne_zero
    have h2 : (x + y ^ 2 / (2 * x)) ^ 2 = x ^ 2 + y ^ 2 + (y ^ 2 / (2 * x)) ^ 2 := by field_simp; ring
    linarith [sq_nonneg (y ^ 2 / (2 * x))]
  refine hnorm.trans ?_
  -- assemble
  set K1 : ℝ := M * E + E ^ 2 with hK1
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  have hyx : y ^ 2 / (2 * x) ≤ b2 ^ 2 * s ^ 2 / (8 * b0) +
      (M ^ 2 * K2 / 8 + K1 / (2 * m₀) + K1 * K2 / 2) * s ^ 4 := by
    have h1 : y ^ 2 / (2 * x) = y ^ 2 / 2 * (1 / x) := by field_simp
    have hy2' : y ^ 2 / 2 ≤ b2 ^ 2 * s ^ 2 / 8 + K1 * s ^ 4 / 2 := by linarith
    have hinv0 : 0 ≤ 1 / x := by positivity
    have h2 : y ^ 2 / 2 * (1 / x) ≤ (b2 ^ 2 * s ^ 2 / 8 + K1 * s ^ 4 / 2) * (1 / b0 + K2 * s ^ 2) :=
      mul_le_mul hy2' hinv (by positivity) (by positivity)
    have h3 : (b2 ^ 2 * s ^ 2 / 8 + K1 * s ^ 4 / 2) * (1 / b0 + K2 * s ^ 2) =
        b2 ^ 2 * s ^ 2 / (8 * b0) + (b2 ^ 2 * K2 / 8 * s ^ 4 + K1 / (2 * b0) * s ^ 4 + K1 * K2 / 2 * s ^ 6) := by
      field_simp; ring
    have hb22 : b2 ^ 2 ≤ M ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg b2) hb2 2
      rwa [sq_abs] at h
    have h4 : b2 ^ 2 * K2 / 8 * s ^ 4 ≤ M ^ 2 * K2 / 8 * s ^ 4 := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb22 hK20) (pow_nonneg hs0.le 4)
      linarith only [h]
    have h5 : K1 / (2 * b0) * s ^ 4 ≤ K1 / (2 * m₀) * s ^ 4 := by
      have : K1 / (2 * b0) ≤ K1 / (2 * m₀) := div_le_div_of_nonneg_left hK10 (by positivity) (by linarith)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h6 : K1 * K2 / 2 * s ^ 6 ≤ K1 * K2 / 2 * s ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0.le hs1 (by norm_num)) (by positivity)
    linarith
  have hK : modK M m₀ κ = κ + (M ^ 2 * K2 / 8 + K1 / (2 * m₀) + K1 * K2 / 2) := by
    rw [modK, hK1, hK2, hE]; ring
  rw [hK]
  linarith

/-- The iterates `D^k (g/X')` are bounded by `chartKB` on the chart window. -/
lemma chart_Dop_bound {P : ℕ → ℝ} {p : ℝ → ℝ} {m₁ : ℝ} {g : ℝ → ℝ} {Kg : ℕ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hpS : SymW win0 (fun _ => (1 : ℝ)) P p) (hm₁ : 0 < m₁) (hm : ∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁)
    (h2 : iteratedDeriv 2 p 1 = -1) (hg : SymW win0 (fun _ => (1 : ℝ)) Kg g) {y : ℝ}
    (hy : y ∈ chartWin (chartW P m₁)) (k : ℕ) :
    |((Dop (deriv (XcOf p)))^[k] (fun y => g y / deriv (XcOf p) y)) y| ≤ chartKB P m₁ Kg k := by
  obtain ⟨_, _, hXp⟩ := chart_symbols hp hpS hm₁ hm
  have hXp' := hXp.mono_set (chartWin_sub_win0 P m₁)
  have hG := symW_G hp hpS hm₁ hm h2 hg
  have hmX : ∀ y ∈ chartWin (chartW P m₁), (1 / 2 : ℝ) ≤ deriv (XcOf p) y :=
    fun y hy => (chart_deriv_bounds hp hpS hm₁ hm h2 hy).1
  have hB : ∀ y ∈ chartWin (chartW P m₁), y⁻¹ ≤ 4 / 3 := fun y hy => mem_win0_inv_le (chartWin_sub_win0 P m₁ hy)
  have := (SymW.dop_iterate hG hXp' (by norm_num) hmX hB k).bound 0 y hy
  simpa [chartKB] using this

lemma chartKB_nonneg {P : ℕ → ℝ} {p : ℝ → ℝ} {m₁ : ℝ} {g : ℝ → ℝ} {Kg : ℕ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hpS : SymW win0 (fun _ => (1 : ℝ)) P p) (hm₁ : 0 < m₁) (hm : ∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁)
    (h2 : iteratedDeriv 2 p 1 = -1) (hg : SymW win0 (fun _ => (1 : ℝ)) Kg g) (k : ℕ) : 0 ≤ chartKB P m₁ Kg k :=
  (abs_nonneg _).trans (chart_Dop_bound hp hpS hm₁ hm h2 hg (y := 1)
    ⟨by linarith [chartW_pos P m₁], by linarith [chartW_pos P m₁]⟩ k)

lemma sum_four (b : ℕ → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    (∑ m ∈ Finset.range 4, ((b (2 * m) : ℝ) : ℂ) / (m ! : ℂ) * (-Complex.I / (2 * μ)) ^ m) =
      (((b 0 - b 4 * (μ⁻¹) ^ 2 / 8 : ℝ) : ℂ) + ((-(b 2 * μ⁻¹ / 2) + b 6 * (μ⁻¹) ^ 3 / 48 : ℝ) : ℂ) * Complex.I) := by
  have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  simp [Finset.sum_range_succ, Nat.factorial]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

/-- **Modulus of the saddle contribution** (`fct:warp-asymp` (3), saddle zone).  For the cutoff `χ` supported in `(-w/2, w/2)`
(`w = chartW P m₁`) there is `C` (depending only on `w, χ`) such that for every phase `p` and real symbol amplitude `g` as in
`saddle_expansion`, with `m₀ ≤ g(1)`, `b_k = (D^k (g/X'))(1)` (`D h = h'/X'`), `S = Σ_{j ≤ 8} K_j` and `μ ≥ 1` large enough
(`S/(8μ²) + C S/μ⁴ ≤ m₀/2`):
`|∫ (saddleCut χ p) g e^{iμp}| ≤ √(2π/μ) (g(1) - b₄/(8μ²) + b₂²/(8 g(1) μ²) + modK S m₀ (C S) μ⁻⁴)`.
Proved, unconditional. -/
theorem saddle_modulus (w : ℝ) (hw : 0 < w) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Ioo (-(w / 2)) (w / 2)) (hχ1 : ∀ᶠ x in 𝓝 (0 : ℝ), χ x = 1) :
    ∃ C : ℝ, ∀ {P : ℕ → ℝ} {p : ℝ → ℝ} {m₁ : ℝ} {g : ℝ → ℝ} {Kg : ℕ → ℝ} {m₀ : ℝ}, w = chartW P m₁ →
      ContDiff ℝ ∞ p → SymW win0 (fun _ => (1 : ℝ)) P p → 0 < m₁ → (∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁) →
      p 1 = 0 → deriv p 1 = 0 → iteratedDeriv 2 p 1 = -1 → SymW win0 (fun _ => (1 : ℝ)) Kg g → 0 < m₀ → m₀ ≤ g 1 →
      ∀ {μ : ℝ}, 1 ≤ μ →
        (∑ j ∈ Finset.range 9, chartKB P m₁ Kg j) / (8 * μ ^ 2) +
            C * (∑ j ∈ Finset.range 9, chartKB P m₁ Kg j) / μ ^ 4 ≤ m₀ / 2 →
        ‖∫ y : ℝ, ((saddleCut w χ p y * g y : ℝ) : ℂ) * Complex.exp (Complex.I * ((μ * p y : ℝ) : ℂ))‖ ≤
          Real.sqrt (2 * π / μ) *
            (g 1 - ((Dop (deriv (XcOf p)))^[4] (fun y => g y / deriv (XcOf p) y)) 1 / (8 * μ ^ 2) +
              (((Dop (deriv (XcOf p)))^[2] (fun y => g y / deriv (XcOf p) y)) 1) ^ 2 / (8 * g 1 * μ ^ 2) +
              modK (∑ j ∈ Finset.range 9, chartKB P m₁ Kg j) m₀ (C * (∑ j ∈ Finset.range 9, chartKB P m₁ Kg j)) / μ ^ 4) := by
  obtain ⟨C, hC⟩ := saddle_expansion w hw hχ hχs hχ1 (r := 4) (by norm_num)
  refine ⟨C, ?_⟩
  intro P p m₁ g Kg m₀ hwP hp hpS hm₁ hm h0 h1 h2 hg hm₀ hg1 μ hμ hsmall
  obtain ⟨R, hR1, hR2⟩ := hC hwP hp hpS hm₁ hm h0 h1 h2 hg hμ
  have hμ0 : 0 < μ := by linarith
  set S := ∑ j ∈ Finset.range 9, chartKB P m₁ Kg j with hS
  set G : ℝ → ℝ := fun y => g y / deriv (XcOf p) y with hG
  have hb := chart_Dop_bound hp hpS hm₁ hm h2 hg (y := 1) ⟨by linarith [chartW_pos P m₁], by linarith [chartW_pos P m₁]⟩
  obtain ⟨hX1, hXd1⟩ := chart_at_one hp hpS hm₁ hm h2
  have hb0 : ((Dop (deriv (XcOf p)))^[0] G) 1 = g 1 := by simp [hG, hXd1]
  have hMS : ∀ k ≤ 8, chartKB P m₁ Kg k ≤ S := fun k hk =>
    Finset.single_le_sum (f := chartKB P m₁ Kg) (fun i _ => chartKB_nonneg hp hpS hm₁ hm h2 hg i)
      (Finset.mem_range.mpr (by omega))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => chartKB_nonneg hp hpS hm₁ hm h2 hg i
  set b : ℕ → ℝ := fun k => ((Dop (deriv (XcOf p)))^[k] G) 1 with hbdef
  have hsum := sum_four b hμ0
  have hnorm1 : ‖Complex.exp (-((π : ℂ) / 4) * Complex.I)‖ = 1 := by
    rw [show -((π : ℂ) / 4) * Complex.I = ((-(π / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hR1, norm_mul, norm_mul, hnorm1, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), hsum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hs0 : 0 < μ⁻¹ := inv_pos.mpr hμ0
  have hs1 : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ
  have hRle : ‖R‖ ≤ C * S * μ⁻¹ ^ 4 := by
    rw [inv_pow, ← div_eq_mul_inv]; exact hR2
  have hsm : S * μ⁻¹ ^ 2 / 8 + C * S * μ⁻¹ ^ 4 ≤ m₀ / 2 := by
    have : S * μ⁻¹ ^ 2 / 8 + C * S * μ⁻¹ ^ 4 = S / (8 * μ ^ 2) + C * S / μ ^ 4 := by
      field_simp
    rw [this]; exact hsmall
  have hκ : 0 ≤ C * S := by
    have h1 : 0 ≤ C * S * μ⁻¹ ^ 4 := (norm_nonneg R).trans hRle
    exact (mul_nonneg_iff_of_pos_right (pow_pos hs0 4)).mp h1
  have hb0' : b 0 = g 1 := hb0
  have hmain := modulus_alg (b0 := b 0) (b2 := b 2) (b4 := b 4) (b6 := b 6) (s := μ⁻¹) (M := S) (m₀ := m₀) (κ := C * S)
    (R := R) hs0 hs1 hS0 hm₀ hκ (by rw [hb0']; exact hg1) ((hb 2).trans (hMS 2 (by norm_num)))
    ((hb 4).trans (hMS 4 (by norm_num))) ((hb 6).trans (hMS 6 (by norm_num))) hRle hsm
  refine hmain.trans (le_of_eq ?_)
  rw [hb0']
  simp only [hbdef]
  have hg1p : g 1 ≠ 0 := by linarith
  field_simp

/-- info: 'FormalResearch.SignUncertainty.FctSym.saddle_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_modulus

end FormalResearch.SignUncertainty.FctSym
