module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.ParabolicCylinder

/-!
# Paper J, Theorem B, proof of `thm:B`, "Soft seam": real-variable lemmas (auxiliary file of `ThbSoftSeam.lean`)

Source: Paper J `Weyl/jacobi_eigenvectors/paper/parts/thmB.tex`, proof of `thm:B` (`sec:thb-proof`), paragraph **Soft seam**.
Claim class: **proved** (elementary real analysis; no chart hypothesis).

## Statements formalised

* `sum_inv_sqrt_le`: `∑_{k<n} (1+k)^{-1/2} ≤ 2 √n` (the paper's "`h^{1/2} ∑_{k≤N} (1+k)^{-1/2} ≤ C`", which gives `‖d_i‖₂ ≤ C h^m` from the
  entry bound `|d_{i,k}| ≤ C h^{m+1/4} p_k^{-1/4}`).
* `k2_fold_bounds`: on the oscillatory segment, `|Z| ≤ √A + c` (`A = max(-a, 0)`, `0 ≤ c ≤ 2/5`) and `a = -(k+1/2) + O(1/4)` give
  `(1+k)/4 ≤ k₂(a,Z) ≤ 2(1+k)` (the paper: "`k₂(a_k, Z) ≍ p_k` there");
  `Mbal_fold_le`: `M_bal(a,Z) ≤ 2 (1+k)^{-1/4}`; `sqrtk2_Mbal_fold_le`: `k₂^{1/2} M_bal ≤ 2 (1+k)^{1/4}`.
* `corr_step_diff`: the one-step difference of the corrected row map `(A,B,w) ↦ A w(Z) + (hB)(√h w'(Z))` of a `C¹` function `w` with
  `|w| ≤ E₀`, `|w'| ≤ E₁` on the segment `[Z₀, Z₁]`:
  `|𝒞₁ - 𝒞₀| ≤ |A₁-A₀| E₀ + |A₀| |Z₁-Z₀| E₁ + (|hB₁| + |hB₀|) √h E₁`.  (It needs no second derivative: the corrector terms carry
  the extra factor `h^{3/2}`.)

## Differences from the paper

* The paper differentiates the reflection identity once more (`w'' = (Z²/4 + a_k) w`, `h p_k = O(1)`); this is not needed because the
  corrector row is bounded (`|B| ≤ C_B`), so the term `h^{3/2} B w'` is already `O(√h p^{1/4}) · h`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremB

open FormalResearch.JacobiEigenvectors.Charts

/-- `∑_{k<n} (1+k)^{-1/2} ≤ 2 √n`. -/
lemma sum_inv_sqrt_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 + (k : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hs : (1 + (n : ℝ)) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow, add_comm]
    rw [hs]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hspos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
    have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by linarith)
    have ht2 := Real.sq_sqrt hn0
    have key : (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤ 2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) := by
      rw [inv_eq_one_div, div_le_iff₀ hspos]
      nlinarith only [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n), hs2, ht2]
    push_cast
    linarith only [ih, key]

/-- `(x^{1/4})^4 = x` for `x > 0`. -/
lemma quarter_pow_four {x : ℝ} (hx : 0 < x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num

/-- **`k₂ ≍ p` on the oscillatory segment** (paper, proof of `thm:B`, "Soft seam": "`k₂(a_k,Z) ≍ p_k` there"): if `|a + (k + 1/2)| ≤ 1/4` and
`|Z| ≤ √A + c` with `A = max(-a, 0)` and `0 ≤ c ≤ 2/5`, then `(1+k)/4 ≤ k₂(a,Z) ≤ 2(1+k)`. -/
lemma k2_fold_bounds {a z c : ℝ} {k : ℕ} (hk : |a + ((k : ℝ) + 1 / 2)| ≤ 1 / 4) (hc0 : 0 ≤ c) (hc : c ≤ 2 / 5)
    (hz : |z| ≤ Real.sqrt (max (-a) 0) + c) :
    (1 + (k : ℝ)) / 4 ≤ k2 a z ∧ k2 a z ≤ 2 * (1 + (k : ℝ)) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨hk1, hk2⟩ := abs_le.1 hk
  have hA : max (-a) 0 = -a := max_eq_left (by linarith)
  rw [hA] at hz
  set s := Real.sqrt (-a) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = -a := Real.sq_sqrt (by linarith)
  have hz2 : z ^ 2 ≤ (s + c) ^ 2 := by
    have := sq_le_sq' (by linarith [abs_nonneg z, neg_abs_le z]) (le_trans (le_abs_self z) hz)
    exact this
  have habs : |a| = -a := abs_of_neg (by linarith)
  have hmax : max |a| 1 ≤ 1 + (k : ℝ) := max_le (by rw [habs]; linarith) (by linarith)
  have hmax1 : 1 ≤ max |a| 1 := le_max_right _ _
  constructor
  · by_cases h3 : 3 ≤ -a
    · have hs17 : (17 : ℝ) / 10 ≤ s := by nlinarith only [hs2, h3, hs0]
      have hzq : z ^ 2 ≤ (8 / 5) * s ^ 2 := by nlinarith only [hz2, hs17, hc0, hc, hs0]
      have h1 : -a - z ^ 2 / 4 ≤ |z ^ 2 / 4 + a| := by
        have := neg_abs_le (z ^ 2 / 4 + a)
        linarith only [this]
      have h2 : (1 + (k : ℝ)) / 4 ≤ -a - z ^ 2 / 4 := by nlinarith only [hzq, hs2, hk1, hk2, h3]
      exact le_trans h2 (le_trans h1 (le_max_left _ _))
    · push Not at h3
      have hge : 1 ≤ (max |a| 1) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hmax1 (by norm_num)
      have : (1 + (k : ℝ)) / 4 ≤ 1 := by linarith only [hk2, h3]
      exact le_trans this (le_trans hge (le_max_right _ _))
  · refine max_le ?_ ?_
    · have h1 : |z ^ 2 / 4 + a| ≤ z ^ 2 / 4 + -a := by
        rw [abs_le]; constructor <;> nlinarith only [sq_nonneg z, hs2, hz2]
      nlinarith only [h1, hz2, hs2, hk1, hc0, hc, hs0, hk0, sq_nonneg (s - c)]
    · calc (max |a| 1) ^ ((1 : ℝ) / 3) ≤ (max |a| 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hmax1 (by norm_num)
        _ = max |a| 1 := Real.rpow_one _
        _ ≤ 1 + (k : ℝ) := hmax
        _ ≤ 2 * (1 + (k : ℝ)) := by linarith

/-- `M_bal(a,Z) ≤ 2 (1+k)^{-1/4}` on the oscillatory segment. -/
lemma Mbal_fold_le {a z c : ℝ} {k : ℕ} (hk : |a + ((k : ℝ) + 1 / 2)| ≤ 1 / 4) (hc0 : 0 ≤ c) (hc : c ≤ 2 / 5)
    (hz : |z| ≤ Real.sqrt (max (-a) 0) + c) :
    Mbal a z ≤ 2 * (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨hl, -⟩ := k2_fold_bounds hk hc0 hc hz
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hp : 0 < 1 + (k : ℝ) := by linarith
  have hk2 : 0 < k2 a z := lt_of_lt_of_le (by positivity) hl
  set q := (1 + (k : ℝ)) ^ (1 / 4 : ℝ) with hq
  set μ := (k2 a z) ^ (1 / 4 : ℝ) with hμ
  have hq0 : 0 < q := Real.rpow_pos_of_pos hp _
  have hμ0 : 0 < μ := Real.rpow_pos_of_pos hk2 _
  have hq4 := quarter_pow_four hp
  have hμ4 := quarter_pow_four hk2
  rw [← hq] at hq4
  rw [← hμ] at hμ4
  have hqμ : q / 2 ≤ μ := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hμ0.le ?_
    rw [div_pow, hq4, hμ4]
    norm_num
    linarith only [hl, hp]
  have e1 : Mbal a z = μ⁻¹ := by
    unfold Mbal
    rw [hμ, ← Real.rpow_neg hk2.le]
    norm_num
  have e2 : (1 + (k : ℝ)) ^ (-(1 / 4 : ℝ)) = q⁻¹ := by rw [hq, ← Real.rpow_neg hp.le]
  rw [e1, e2]
  have : μ⁻¹ ≤ (q / 2)⁻¹ := inv_anti₀ (by positivity) hqμ
  calc μ⁻¹ ≤ (q / 2)⁻¹ := this
    _ = 2 * q⁻¹ := by field_simp

/-- `k₂^{1/2} M_bal ≤ 2 (1+k)^{1/4}` on the oscillatory segment. -/
lemma sqrtk2_Mbal_fold_le {a z c : ℝ} {k : ℕ} (hk : |a + ((k : ℝ) + 1 / 2)| ≤ 1 / 4) (hc0 : 0 ≤ c) (hc : c ≤ 2 / 5)
    (hz : |z| ≤ Real.sqrt (max (-a) 0) + c) :
    Real.sqrt (k2 a z) * Mbal a z ≤ 2 * (1 + (k : ℝ)) ^ (1 / 4 : ℝ) := by
  obtain ⟨-, hu⟩ := k2_fold_bounds hk hc0 hc hz
  obtain ⟨hl, -⟩ := k2_fold_bounds hk hc0 hc hz
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hp : 0 < 1 + (k : ℝ) := by linarith
  have hk2 : 0 < k2 a z := lt_of_lt_of_le (by positivity) hl
  set q := (1 + (k : ℝ)) ^ (1 / 4 : ℝ) with hq
  set μ := (k2 a z) ^ (1 / 4 : ℝ) with hμ
  have hq0 : 0 < q := Real.rpow_pos_of_pos hp _
  have hμ0 : 0 < μ := Real.rpow_pos_of_pos hk2 _
  have hq4 := quarter_pow_four hp
  have hμ4 := quarter_pow_four hk2
  rw [← hq] at hq4
  rw [← hμ] at hμ4
  have hμq : μ ≤ 2 * q := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    rw [mul_pow, hq4, hμ4]
    norm_num
    linarith only [hu, hp]
  have e1 : Mbal a z = μ⁻¹ := by
    unfold Mbal
    rw [hμ, ← Real.rpow_neg hk2.le]
    norm_num
  have e3 : Real.sqrt (k2 a z) = μ ^ 2 := by
    rw [← hμ4]
    have : μ ^ 4 = (μ ^ 2) ^ 2 := by ring
    rw [this]
    exact Real.sqrt_sq (by positivity)
  rw [e1, e3]
  have : μ ^ 2 * μ⁻¹ = μ := by field_simp
  rw [this]
  exact hμq

/-- **One step of the corrected row map.**  For `w` differentiable with `|w| ≤ E₀` and `|w'| ≤ E₁` on `[Z₀, Z₁]` (any order of the
endpoints), the corrected values `𝒞_i = A_i w(Z_i) + (h B_i)(√h w'(Z_i))` satisfy
`|𝒞₁ - 𝒞₀| ≤ |A₁ - A₀| E₀ + |A₀| (|Z₁ - Z₀| E₁) + |h B₁| (√h E₁) + |h B₀| (√h E₁)`. -/
lemma corr_step_diff {w : ℝ → ℝ} (hw : Differentiable ℝ w) {A0 A1 B0 B1 h Z0 Z1 E0 E1 : ℝ}
    (hE : ∀ z ∈ Set.uIcc Z0 Z1, |w z| ≤ E0 ∧ |deriv w z| ≤ E1) :
    |(A1 * w Z1 + (h * B1) * (Real.sqrt h * deriv w Z1)) - (A0 * w Z0 + (h * B0) * (Real.sqrt h * deriv w Z0))| ≤
      |A1 - A0| * E0 + |A0| * (|Z1 - Z0| * E1) + |h * B1| * (Real.sqrt h * E1) + |h * B0| * (Real.sqrt h * E1) := by
  have hmem0 : Z0 ∈ Set.uIcc Z0 Z1 := Set.left_mem_uIcc
  have hmem1 : Z1 ∈ Set.uIcc Z0 Z1 := Set.right_mem_uIcc
  have hmvt : |w Z1 - w Z0| ≤ E1 * |Z1 - Z0| := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := w) (s := Set.uIcc Z0 Z1) (C := E1)
      (fun x _ => hw.differentiableAt) (fun x hx => by simpa using (hE x hx).2) (convex_uIcc _ _) hmem0 hmem1
    simpa using this
  have h0 := hE Z0 hmem0
  have h1 := hE Z1 hmem1
  have hsq : 0 ≤ Real.sqrt h := Real.sqrt_nonneg _
  have e : (A1 * w Z1 + (h * B1) * (Real.sqrt h * deriv w Z1)) - (A0 * w Z0 + (h * B0) * (Real.sqrt h * deriv w Z0)) =
      (A1 - A0) * w Z1 + A0 * (w Z1 - w Z0) + (h * B1) * (Real.sqrt h * deriv w Z1) - (h * B0) * (Real.sqrt h * deriv w Z0) := by
    ring
  rw [e]
  have t1 : |(A1 - A0) * w Z1| ≤ |A1 - A0| * E0 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1.1 (abs_nonneg _)
  have t2 : |A0 * (w Z1 - w Z0)| ≤ |A0| * (|Z1 - Z0| * E1) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    linarith only [hmvt]
  have t3 : |(h * B1) * (Real.sqrt h * deriv w Z1)| ≤ |h * B1| * (Real.sqrt h * E1) := by
    rw [abs_mul (h * B1), abs_mul (Real.sqrt h), abs_of_nonneg hsq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1.2 hsq) (abs_nonneg _)
  have t4 : |(h * B0) * (Real.sqrt h * deriv w Z0)| ≤ |h * B0| * (Real.sqrt h * E1) := by
    rw [abs_mul (h * B0), abs_mul (Real.sqrt h), abs_of_nonneg hsq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0.2 hsq) (abs_nonneg _)
  calc _ ≤ |(A1 - A0) * w Z1 + A0 * (w Z1 - w Z0) + (h * B1) * (Real.sqrt h * deriv w Z1)| +
        |(h * B0) * (Real.sqrt h * deriv w Z0)| := abs_sub _ _
    _ ≤ |(A1 - A0) * w Z1 + A0 * (w Z1 - w Z0)| + |(h * B1) * (Real.sqrt h * deriv w Z1)| +
        |(h * B0) * (Real.sqrt h * deriv w Z0)| := by gcongr; exact abs_add_le _ _
    _ ≤ |(A1 - A0) * w Z1| + |A0 * (w Z1 - w Z0)| + |(h * B1) * (Real.sqrt h * deriv w Z1)| +
        |(h * B0) * (Real.sqrt h * deriv w Z0)| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith only [t1, t2, t3, t4]

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.sum_inv_sqrt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.sum_inv_sqrt_le

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.k2_fold_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.k2_fold_bounds

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.Mbal_fold_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.Mbal_fold_le

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.sqrtk2_Mbal_fold_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.sqrtk2_Mbal_fold_le

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremB.corr_step_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremB.corr_step_diff

end FormalResearch.JacobiEigenvectors.TheoremB
