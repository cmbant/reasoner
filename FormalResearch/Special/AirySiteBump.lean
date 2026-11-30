module

public import Mathlib

/-!
# An explicit `C³` polynomial bump on `(-1/2, 1/2)` (support lemma for `AirySiteCurve`)

`airyBump x = (max (1 - 4x²) 0)⁴`: `airyBump 0 = 1`, `0 ≤ airyBump ≤ 1`, supported in `(-1/2, 1/2)`, and `C³` on all of `ℝ`
with the explicit derivatives `airyBump1, airyBump2, airyBump3` below, bounded by `16`, `224`, `2688`
(crude bounds; the sharp values are about `3.8`, `32`, `6 · 10²`).  A polynomial bump is used instead of a
`ContDiffBump` because the head of the Airy site curve needs *explicit* derivative bounds (the first-node
correction has to be compared numerically with the slope of the main term).

All statements are proved.
-/

@[expose] public section

namespace FormalResearch.Special

/-- `(max y 0)^(p+2)` is differentiable on all of `ℝ` with derivative `(p+2) (max y 0)^(p+1)`. -/
lemma hasDerivAt_posPow (p : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ (p + 2)) (((p : ℝ) + 2) * (max y 0) ^ (p + 1)) y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 y := hasDerivAt_const _ _
    refine (h0.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hy] with z hz
      simp [max_eq_right (le_of_lt (Set.mem_Iio.mp hz))]
    · simp [max_eq_right hy.le]
  · subst hy
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hb : (fun h : ℝ => (max (0 + h) 0) ^ (p + 2) - (max (0 : ℝ) 0) ^ (p + 2) -
        h • (((p : ℝ) + 2) * (max (0 : ℝ) 0) ^ (p + 1))) =O[nhds 0] fun h : ℝ => h ^ (p + 2) := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h => ?_)
      simp only [zero_add, max_self, smul_eq_mul, norm_pow, Real.norm_eq_abs, one_mul]
      have h0' : (0 : ℝ) ^ (p + 1) = 0 := zero_pow (Nat.succ_ne_zero p)
      have hm : |max h 0| ≤ |h| := by
        rcases le_total h 0 with h1 | h1
        · rw [max_eq_right h1]; simp
        · rw [max_eq_left h1]
      have h0'' : (0 : ℝ) ^ (p + 2) = 0 := zero_pow (by omega)
      simp only [h0', h0'', mul_zero, sub_zero]
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hm _
    refine hb.trans_isLittleO ?_
    have := (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := p + 2) (by omega : 1 < p + 2))
    simpa using this
  · have h1 : HasDerivAt (fun y : ℝ => y ^ (p + 2)) (((p + 2 : ℕ) : ℝ) * y ^ (p + 2 - 1)) y :=
      hasDerivAt_pow (p + 2) y
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hy] with z hz
      simp [max_eq_left (le_of_lt (Set.mem_Ioi.mp hz))]
    · simp [max_eq_left hy.le]

/-- The positive part `w(x) = max (1 - 4x²) 0`. -/
noncomputable def airyBumpW (x : ℝ) : ℝ := max (1 - 4 * x ^ 2) 0

lemma airyBumpW_nonneg (x : ℝ) : 0 ≤ airyBumpW x := le_max_right _ _

lemma airyBumpW_le_one (x : ℝ) : airyBumpW x ≤ 1 := by
  unfold airyBumpW; exact max_le (by nlinarith only [sq_nonneg x]) (by norm_num)

lemma airyBumpW_of_abs_ge {x : ℝ} (h : 1 / 2 ≤ |x|) : airyBumpW x = 0 := by
  unfold airyBumpW
  have : 1 / 4 ≤ x ^ 2 := by nlinarith only [h, sq_abs x, abs_nonneg x]
  exact max_eq_right (by linarith)

/-- If `w x ≠ 0` then `|x| < 1/2`; hence `|x| w ≤ 1/2`, `x² w ≤ 1/4`, `|x|³ w ≤ 1/8`. -/
lemma airyBump_abs_mul_w (x : ℝ) : |x| * airyBumpW x ≤ 1 / 2 := by
  by_cases h : 1 / 2 ≤ |x|
  · rw [airyBumpW_of_abs_ge h]; norm_num
  · push Not at h
    nlinarith only [h, airyBumpW_le_one x, abs_nonneg x, airyBumpW_nonneg x]

lemma airyBump_sq_mul_w (x : ℝ) : x ^ 2 * airyBumpW x ≤ 1 / 4 := by
  by_cases h : 1 / 2 ≤ |x|
  · rw [airyBumpW_of_abs_ge h]; norm_num
  · push Not at h
    have : x ^ 2 ≤ 1 / 4 := by nlinarith only [h, sq_abs x, abs_nonneg x]
    nlinarith only [this, airyBumpW_le_one x, airyBumpW_nonneg x, sq_nonneg x]

lemma airyBump_cube_mul_w (x : ℝ) : |x| ^ 3 * airyBumpW x ≤ 1 / 8 := by
  by_cases h : 1 / 2 ≤ |x|
  · rw [airyBumpW_of_abs_ge h]; norm_num
  · push Not at h
    have h3 : |x| ^ 3 ≤ 1 / 8 := by
      have := pow_le_pow_left₀ (abs_nonneg x) h.le 3
      norm_num at this; linarith
    nlinarith only [h3, airyBumpW_le_one x, airyBumpW_nonneg x, pow_nonneg (abs_nonneg x) 3]

lemma hasDerivAt_airyBumpW_pow (p : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => airyBumpW x ^ (p + 2))
      (((p : ℝ) + 2) * airyBumpW x ^ (p + 1) * (-8 * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - 4 * x ^ 2) (-8 * x) x := by
    have := ((hasDerivAt_pow 2 x).const_mul 4).const_sub 1
    convert this using 1; simp; ring
  have := (hasDerivAt_posPow p (1 - 4 * x ^ 2)).comp x h1
  exact this

/-- The bump `(max (1 - 4x²) 0)⁴` and its first three derivatives. -/
noncomputable def airyBump (x : ℝ) : ℝ := airyBumpW x ^ 4
noncomputable def airyBump1 (x : ℝ) : ℝ := -32 * x * airyBumpW x ^ 3
noncomputable def airyBump2 (x : ℝ) : ℝ := -32 * airyBumpW x ^ 3 + 768 * x ^ 2 * airyBumpW x ^ 2
noncomputable def airyBump3 (x : ℝ) : ℝ := 2304 * x * airyBumpW x ^ 2 - 12288 * x ^ 3 * airyBumpW x

lemma airyBump_zero : airyBump 0 = 1 := by simp [airyBump, airyBumpW]

lemma hasDerivAt_airyBump (x : ℝ) : HasDerivAt airyBump (airyBump1 x) x := by
  have h : HasDerivAt (fun x : ℝ => airyBumpW x ^ (2 + 2)) _ x := hasDerivAt_airyBumpW_pow 2 x
  refine h.congr_deriv ?_
  unfold airyBump1; push_cast; ring

lemma hasDerivAt_airyBump1 (x : ℝ) : HasDerivAt airyBump1 (airyBump2 x) x := by
  have h3 := hasDerivAt_airyBumpW_pow 1 x
  have h := ((hasDerivAt_id x).const_mul (-32 : ℝ)).mul h3
  have e : airyBump1 = fun y => (-32 * id y) * airyBumpW y ^ (1 + 2) := by
    funext y; simp [airyBump1]
  rw [e]
  refine h.congr_deriv ?_
  unfold airyBump2; push_cast; simp; ring

lemma hasDerivAt_airyBump2 (x : ℝ) : HasDerivAt airyBump2 (airyBump3 x) x := by
  have h3 := hasDerivAt_airyBumpW_pow 1 x
  have h2 := hasDerivAt_airyBumpW_pow 0 x
  have a1 := h3.const_mul (-32 : ℝ)
  have a2 := ((hasDerivAt_pow 2 x).const_mul (768 : ℝ)).mul h2
  have h := a1.add a2
  have e : airyBump2 = (fun y => -32 * airyBumpW y ^ (1 + 2)) +
      (fun y => 768 * y ^ 2) * fun x => airyBumpW x ^ (0 + 2) := by
    funext y; simp [airyBump2]
  rw [e]
  refine h.congr_deriv ?_
  unfold airyBump3; push_cast; simp; ring

lemma airyBump_of_abs_ge {x : ℝ} (h : 1 / 2 ≤ |x|) :
    airyBump x = 0 ∧ airyBump1 x = 0 ∧ airyBump2 x = 0 ∧ airyBump3 x = 0 := by
  have := airyBumpW_of_abs_ge h
  simp [airyBump, airyBump1, airyBump2, airyBump3, this]

lemma airyBump_bounds (x : ℝ) :
    0 ≤ airyBump x ∧ airyBump x ≤ 1 ∧ |airyBump1 x| ≤ 16 ∧ |airyBump2 x| ≤ 224 ∧ |airyBump3 x| ≤ 2688 := by
  have h0 := airyBumpW_nonneg x
  have h1 := airyBumpW_le_one x
  have hx := airyBump_abs_mul_w x
  have hx2 := airyBump_sq_mul_w x
  have hx3 := airyBump_cube_mul_w x
  have hw2 : airyBumpW x ^ 2 ≤ airyBumpW x := by nlinarith only [h0, h1]
  have hw3 : airyBumpW x ^ 3 ≤ airyBumpW x := by nlinarith only [h0, h1, hw2]
  have hw4 : airyBumpW x ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  refine ⟨pow_nonneg h0 4, hw4, ?_, ?_, ?_⟩
  · unfold airyBump1
    have : |(-32 * x * airyBumpW x ^ 3)| = 32 * (|x| * airyBumpW x ^ 3) := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg h0]; norm_num; ring
    rw [this]
    have : |x| * airyBumpW x ^ 3 ≤ |x| * airyBumpW x := mul_le_mul_of_nonneg_left hw3 (abs_nonneg x)
    nlinarith only [this, hx]
  · unfold airyBump2
    have e1 : x ^ 2 * airyBumpW x ^ 2 ≤ x ^ 2 * airyBumpW x :=
      mul_le_mul_of_nonneg_left hw2 (sq_nonneg x)
    have p3 : 0 ≤ airyBumpW x ^ 3 := pow_nonneg h0 3
    have p2 : 0 ≤ x ^ 2 * airyBumpW x ^ 2 := by positivity
    rw [abs_le]; constructor <;> nlinarith only [e1, hx2, p3, p2, hw3, h1]
  · unfold airyBump3
    have e1 : |x| * airyBumpW x ^ 2 ≤ |x| * airyBumpW x := mul_le_mul_of_nonneg_left hw2 (abs_nonneg x)
    have p1 : 0 ≤ |x| * airyBumpW x ^ 2 := by positivity
    have p3 : 0 ≤ |x| ^ 3 * airyBumpW x := by positivity
    have a1 : |2304 * x * airyBumpW x ^ 2| ≤ 1152 := by
      have : |2304 * x * airyBumpW x ^ 2| = 2304 * (|x| * airyBumpW x ^ 2) := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg h0]; norm_num; ring
      rw [this]; nlinarith only [e1, hx]
    have a2 : |12288 * x ^ 3 * airyBumpW x| ≤ 1536 := by
      have : |12288 * x ^ 3 * airyBumpW x| = 12288 * (|x| ^ 3 * airyBumpW x) := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg h0]; norm_num; ring
      rw [this]; nlinarith only [hx3]
    calc _ ≤ |2304 * x * airyBumpW x ^ 2| + |12288 * x ^ 3 * airyBumpW x| := abs_sub _ _
      _ ≤ 2688 := by linarith only [a1, a2]

end FormalResearch.Special
