module

public import Mathlib

/-!
# Paper J, Phase III P5b: the row amplitudes of the bulk phase and their one-step regularity (`lem:smo-bulkphase` (1), note G7)

Source: Paper J `app_thmA.tex`, `lem:smo-bulkphase` (1): "`rho_{L,R}(u_{n+1}) / rho_{L,R}(u_n) = 1 + O(h)` by the uniform Stirling expansion and smooth chart data".

`ampRow A n t = A pi^{1/4} sqrt(2/pi) (2n+1)^{-1/4} (1 - t^2)^{-1/4}` is the amplitude `rho_n = A^{[m]}(u_n) kappa_bal(a_n) 2 g(mu_n) (1 - t_n^2)^{-1/4}` of the Weber branch of a bulk row for the actual `pcU`
(`kappa_gExp` and `bulk_phase_row_amp`, `TheoremA/BulkLabelsPhase.lean`), `A = AA(u_n)` the leading corrector and `t_n = Y(u_n)/(2 sqrt u_n)`.

## Proved here (axiom-pinned)

* `ampRow_step`: for adjacent overlap rows (`c' <= u_n`, `u_{n+1} = u_n + h`) with `A >= a0 > 0`, `|A' - A| <= LA h`, `|Y' - Y| <= LY h` and the margin `t^2 <= 1 - delta`:
  `|ampRow A' (n+1) t' - ampRow A n t| <= Cr h ampRow A n t`, with `Cr` explicit.  Pure real analysis: the `n`-factor `(2n+1)^{-1/4}` and the `t`-factor `(1 - t^2)^{-1/4}` (Lipschitz in `t^2` on the margin, by
  `x^4 - y^4 = (x - y)(x + y)(x^2 + y^2)`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

/-- The explicit amplitude of a bulk row: `A pi^{1/4} sqrt(2/pi) (2n+1)^{-1/4} (1 - t^2)^{-1/4}` (`A = A^{[m]}(u_n)`, `t = Y(u_n)/(2 sqrt u_n)`), i.e. `rho = A kappa_bal 2 g(mu) (1 - t^2)^{-1/4}` of `bulk_phase_left`. -/
def ampRow (A : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  A * (Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) * (2 * (n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * ((1 - t ^ 2) ^ ((1 : ℝ) / 4))⁻¹)

/-- The `n`-factor of the row amplitude, `(2n+1)^{-1/4}`. -/
def dRow (n : ℤ) : ℝ := (2 * (n : ℝ) + 1) ^ (-(1 / 4 : ℝ))

/-- The `t`-factor of the row amplitude as a function of `s = t^2`: `(1 - s)^{-1/4}`. -/
def wRow (s : ℝ) : ℝ := ((1 - s) ^ ((1 : ℝ) / 4))⁻¹

lemma ampRow_eq (A : ℝ) (n : ℤ) (t : ℝ) :
    ampRow A n t = A * ((Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi)) * dRow n * wRow (t ^ 2)) := by
  unfold ampRow dRow wRow; ring

lemma dRow_pos {n : ℤ} (hn : 0 ≤ n) : 0 < dRow n := by
  unfold dRow
  have : (0 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.rpow_pos_of_pos (by linarith) _

/-- `(2n+3)^{-1/4} <= (2n+1)^{-1/4}` and the loss is at most the factor `2/(2n+1)`. -/
lemma dRow_succ {n : ℤ} (hn : 0 ≤ n) :
    dRow (n + 1) ≤ dRow n ∧ dRow n - dRow (n + 1) ≤ dRow n * (2 / (2 * (n : ℝ) + 1)) := by
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
  have h3 : (0 : ℝ) < 2 * ((n + 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
  have hd0 := dRow_pos hn
  have hdn1 : dRow (n + 1) = dRow n * ((2 * (n : ℝ) + 1) / (2 * ((n + 1 : ℤ) : ℝ) + 1)) ^ (1 / 4 : ℝ) := by
    unfold dRow
    rw [Real.div_rpow h1.le h3.le, Real.rpow_neg h1.le, Real.rpow_neg h3.le]
    field_simp
  have hx0 : 0 < (2 * (n : ℝ) + 1) / (2 * ((n + 1 : ℤ) : ℝ) + 1) := div_pos h1 h3
  have hx1 : (2 * (n : ℝ) + 1) / (2 * ((n + 1 : ℤ) : ℝ) + 1) ≤ 1 := by
    rw [div_le_one h3]; push_cast; linarith
  have hr1 : ((2 * (n : ℝ) + 1) / (2 * ((n + 1 : ℤ) : ℝ) + 1)) ^ (1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one hx0.le hx1 (by norm_num)
  have hr2 : (2 * (n : ℝ) + 1) / (2 * ((n + 1 : ℤ) : ℝ) + 1) ≤
      ((2 * (n : ℝ) + 1) / (2 * ((n + 1 : ℤ) : ℝ) + 1)) ^ (1 / 4 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    simpa using this
  refine ⟨?_, ?_⟩
  · rw [hdn1]
    exact mul_le_of_le_one_right hd0.le hr1
  · rw [hdn1]
    have hq : 1 - (2 * (n : ℝ) + 1) / (2 * ((n + 1 : ℤ) : ℝ) + 1) = 2 / (2 * ((n + 1 : ℤ) : ℝ) + 1) := by
      field_simp; push_cast; ring
    have hq2 : 2 / (2 * ((n + 1 : ℤ) : ℝ) + 1) ≤ 2 / (2 * (n : ℝ) + 1) := by
      apply div_le_div_of_nonneg_left (by norm_num) h1; push_cast; linarith
    calc dRow n - dRow n * ((2 * (n : ℝ) + 1) / (2 * ((n + 1 : ℤ) : ℝ) + 1)) ^ (1 / 4 : ℝ)
        = dRow n * (1 - ((2 * (n : ℝ) + 1) / (2 * ((n + 1 : ℤ) : ℝ) + 1)) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ dRow n * (1 - (2 * (n : ℝ) + 1) / (2 * ((n + 1 : ℤ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hd0.le
      _ ≤ dRow n * (2 / (2 * (n : ℝ) + 1)) := by rw [hq]; exact mul_le_mul_of_nonneg_left hq2 hd0.le

lemma wRow_ge_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) : 1 ≤ wRow s := by
  unfold wRow
  have h1 : 0 < 1 - s := by linarith
  exact one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos h1 _, Real.rpow_le_one h1.le (by linarith) (by norm_num)⟩

lemma wRow_pow4 {s : ℝ} (hs1 : s < 1) : wRow s ^ 4 = (1 - s)⁻¹ := by
  unfold wRow
  have h1 : 0 < 1 - s := by linarith
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul h1.le]
  norm_num

lemma wRow_le {s δ : ℝ} (hδ : 0 < δ) (hs : s ≤ 1 - δ) (hs0 : 0 ≤ s) : wRow s ≤ δ⁻¹ := by
  have hs1 : s < 1 := by linarith
  have h1 := wRow_ge_one hs0 hs1
  have h4 := wRow_pow4 hs1
  have hle : wRow s ≤ wRow s ^ 4 := by
    have h2 : wRow s ≤ wRow s ^ 2 := by nlinarith only [h1]
    have h3 : wRow s ^ 2 ≤ wRow s ^ 4 := by nlinarith only [h1, sq_nonneg (wRow s ^ 2 - 1), h2]
    exact h2.trans h3
  refine hle.trans ?_
  rw [h4]
  exact inv_anti₀ hδ (by linarith)

lemma wRow_sub_le {s s' δ : ℝ} (hδ : 0 < δ) (hs : s ≤ 1 - δ) (hs' : s' ≤ 1 - δ) (hs0 : 0 ≤ s) (hs0' : 0 ≤ s') :
    |wRow s' - wRow s| ≤ |s' - s| / (4 * δ ^ 2) := by
  have hs1 : s < 1 := by linarith
  have hs1' : s' < 1 := by linarith
  have hx := wRow_ge_one hs0 hs1
  have hy := wRow_ge_one hs0' hs1'
  have hx4 := wRow_pow4 hs1
  have hy4 := wRow_pow4 hs1'
  generalize wRow s = x at *
  generalize wRow s' = y at *
  have e : (y - x) * ((y + x) * (y ^ 2 + x ^ 2)) = y ^ 4 - x ^ 4 := by ring
  have hpos : 4 ≤ (y + x) * (y ^ 2 + x ^ 2) := by
    have h1 : 2 ≤ y + x := by linarith
    have h2 : 2 ≤ y ^ 2 + x ^ 2 := by nlinarith only [hx, hy]
    nlinarith only [h1, h2]
  have h4 : |y ^ 4 - x ^ 4| ≤ |s' - s| / δ ^ 2 := by
    rw [hx4, hy4]
    have ha : 0 < 1 - s := by linarith
    have hb : 0 < 1 - s' := by linarith
    have : (1 - s')⁻¹ - (1 - s)⁻¹ = (s' - s) / ((1 - s') * (1 - s)) := by field_simp; ring
    rw [this, abs_div, abs_of_pos (mul_pos hb ha)]
    apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    nlinarith only [mul_le_mul (show δ ≤ 1 - s' by linarith) (show δ ≤ 1 - s by linarith) hδ.le hb.le]
  have h5 : |y - x| * 4 ≤ |y ^ 4 - x ^ 4| := by
    rw [← e, abs_mul, abs_of_pos (by linarith : 0 < (y + x) * (y ^ 2 + x ^ 2))]
    exact mul_le_mul_of_nonneg_left hpos (abs_nonneg _)
  have h6 : |y - x| ≤ |s' - s| / δ ^ 2 / 4 := by linarith
  calc |y - x| ≤ |s' - s| / δ ^ 2 / 4 := h6
    _ = |s' - s| / (4 * δ ^ 2) := by field_simp

/-- `s = t^2` moves by `O(h)` between adjacent rows when `Y` does: `s = Y^2/(4u)`, `Y^2 <= 4u`, `|Y' - Y| <= LY h`, `u >= c'`, `u + h <= Ub`. -/
lemma sRow_step {Y Y' u h LY c' Ub : ℝ} (hh : 0 < h) (hc' : 0 < c') (hcu : c' ≤ u) (huU : u + h ≤ Ub)
    (hYY : |Y' - Y| ≤ LY * h) (hY2 : Y ^ 2 ≤ 4 * u) (hY2' : Y' ^ 2 ≤ 4 * (u + h)) :
    |Y' ^ 2 / (4 * (u + h)) - Y ^ 2 / (4 * u)| ≤ (LY * (2 + 2 * Ub) / (4 * c') + 1 / c') * h := by
  have hupos : 0 < u := lt_of_lt_of_le hc' hcu
  have hu'pos : 0 < u + h := by linarith
  have hLY : 0 ≤ LY := by
    by_contra hneg
    push Not at hneg
    nlinarith only [hYY, abs_nonneg (Y' - Y), mul_pos_of_neg_of_neg hneg (neg_neg_of_pos hh)]
  have hYb : |Y| ≤ 1 + Ub := by
    have h1 : Y ^ 2 ≤ (1 + Ub) ^ 2 := by nlinarith only [hY2, sq_nonneg (1 - u), hupos, huU, hh]
    exact abs_le_of_sq_le_sq' h1 (by linarith) |> fun h2 => abs_le.mpr h2
  have hYb' : |Y'| ≤ 1 + Ub := by
    have h1 : Y' ^ 2 ≤ (1 + Ub) ^ 2 := by nlinarith only [hY2', sq_nonneg (1 - (u + h)), hu'pos, huU, hh]
    exact abs_le.mpr (abs_le_of_sq_le_sq' h1 (by linarith))
  have e : Y' ^ 2 / (4 * (u + h)) - Y ^ 2 / (4 * u)
      = (Y' - Y) * (Y' + Y) / (4 * (u + h)) + Y ^ 2 * (u - (u + h)) / (4 * u * (u + h)) := by
    field_simp; ring
  rw [e]
  have h4u : 0 < 4 * (u + h) := by linarith
  have h4uu : 0 < 4 * u * (u + h) := by positivity
  have t1 : |(Y' - Y) * (Y' + Y) / (4 * (u + h))| ≤ LY * (2 + 2 * Ub) / (4 * c') * h := by
    rw [abs_div, abs_mul, abs_of_pos h4u]
    have h1 : |Y' + Y| ≤ 2 + 2 * Ub := by
      have := abs_add_le Y' Y
      linarith
    have h2 : |Y' - Y| * |Y' + Y| ≤ LY * h * (2 + 2 * Ub) :=
      mul_le_mul hYY h1 (abs_nonneg _) (by positivity)
    rw [div_le_iff₀ h4u]
    have h3 : LY * (2 + 2 * Ub) / (4 * c') * h * (4 * c') ≤ LY * (2 + 2 * Ub) / (4 * c') * h * (4 * (u + h)) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      have : 0 ≤ Ub := by linarith
      positivity
    have h4 : LY * (2 + 2 * Ub) / (4 * c') * h * (4 * c') = LY * h * (2 + 2 * Ub) := by field_simp
    linarith
  have t2 : |Y ^ 2 * (u - (u + h)) / (4 * u * (u + h))| ≤ 1 / c' * h := by
    rw [abs_div, abs_mul, abs_of_pos h4uu, abs_of_nonneg (sq_nonneg Y)]
    have h1 : |u - (u + h)| = h := by rw [show u - (u + h) = -h by ring, abs_neg, abs_of_pos hh]
    rw [h1, div_le_iff₀ h4uu]
    have h2 : Y ^ 2 * h ≤ 4 * u * h := mul_le_mul_of_nonneg_right hY2 hh.le
    have h3 : 4 * u * h ≤ 1 / c' * h * (4 * u * (u + h)) := by
      have e3 : 1 / c' * h * (4 * u * (u + h)) = 4 * u * h * ((u + h) / c') := by field_simp
      rw [e3]
      have : 1 ≤ (u + h) / c' := by rw [le_div_iff₀ hc']; linarith
      have h5 : 0 ≤ 4 * u * h := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left this h5]
    linarith
  calc _ ≤ |(Y' - Y) * (Y' + Y) / (4 * (u + h))| + |Y ^ 2 * (u - (u + h)) / (4 * u * (u + h))| := abs_add_le _ _
    _ ≤ LY * (2 + 2 * Ub) / (4 * c') * h + 1 / c' * h := add_le_add t1 t2
    _ = _ := by ring

/-- **`rho(u_{n+1}) = rho(u_n) (1 + O(h))`** (note G7): for adjacent overlap rows with `A >= a0 > 0`, `|A' - A| <= LA h`, `|Y' - Y| <= LY h` and `t = Y/(2 sqrt u)` in the margin `t^2 <= 1 - delta`,
`|ampRow A' (n+1) t' - ampRow A n t| <= Cr h ampRow A n t`. -/
lemma ampRow_step {A A' Y Y' h u a0 LA LY δ c' Ub : ℝ} {n : ℤ} (hn : 0 ≤ n) (hh : 0 < h) (hu : u = ((n : ℝ) + 1 / 2) * h)
    (hc' : 0 < c') (hcu : c' ≤ u) (huU : u + h ≤ Ub) (ha0 : 0 < a0) (hA : a0 ≤ A) (hAA : |A' - A| ≤ LA * h)
    (hYY : |Y' - Y| ≤ LY * h) (hδ : 0 < δ)
    (ht : (Y / (2 * Real.sqrt u)) ^ 2 ≤ 1 - δ) (ht' : (Y' / (2 * Real.sqrt (u + h))) ^ 2 ≤ 1 - δ) :
    |ampRow A' (n + 1) (Y' / (2 * Real.sqrt (u + h))) - ampRow A n (Y / (2 * Real.sqrt u))|
      ≤ (LA / (a0 * δ) + 1 / (c' * δ) + (LY * (2 + 2 * Ub) / (4 * c') + 1 / c') / (4 * δ ^ 2)) * h *
        ampRow A n (Y / (2 * Real.sqrt u)) := by
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hupos : 0 < u := lt_of_lt_of_le hc' hcu
  have hu'pos : 0 < u + h := by linarith
  have hA0 : 0 < A := lt_of_lt_of_le ha0 hA
  have hsY : (Y / (2 * Real.sqrt u)) ^ 2 = Y ^ 2 / (4 * u) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hupos.le]; ring
  have hsY' : (Y' / (2 * Real.sqrt (u + h))) ^ 2 = Y' ^ 2 / (4 * (u + h)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hu'pos.le]; ring
  have hs0 : 0 ≤ Y ^ 2 / (4 * u) := by positivity
  have hs0' : 0 ≤ Y' ^ 2 / (4 * (u + h)) := by positivity
  rw [ampRow_eq, ampRow_eq]
  rw [hsY] at ht ⊢
  rw [hsY'] at ht' ⊢
  have hY2 : Y ^ 2 ≤ 4 * u := by
    have h1 : Y ^ 2 / (4 * u) ≤ 1 := by linarith
    rwa [div_le_one (by positivity)] at h1
  have hY2' : Y' ^ 2 ≤ 4 * (u + h) := by
    have h1 : Y' ^ 2 / (4 * (u + h)) ≤ 1 := by linarith
    rwa [div_le_one (by positivity)] at h1
  have hdS := sRow_step hh hc' hcu huU hYY hY2 hY2'
  generalize Y ^ 2 / (4 * u) = s at *
  generalize Y' ^ 2 / (4 * (u + h)) = s' at *
  obtain ⟨hd1, hd2⟩ := dRow_succ hn
  have hd0 := dRow_pos hn
  have hdp : 0 < dRow (n + 1) := dRow_pos (by omega)
  have hdq : 2 / (2 * (n : ℝ) + 1) ≤ h / c' := by
    have h1 : 2 * (n : ℝ) + 1 = 2 * u / h := by rw [hu]; field_simp
    rw [h1, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hc']
    nlinarith only [hcu, hh]
  have hw := wRow_ge_one hs0 (by linarith)
  have hw' := wRow_ge_one hs0' (by linarith)
  have hwle' := wRow_le hδ ht' hs0'
  have hwsub := wRow_sub_le hδ ht ht' hs0 hs0'
  have hLA : 0 ≤ LA := by
    by_contra hneg
    push Not at hneg
    nlinarith only [hAA, abs_nonneg (A' - A), mul_pos_of_neg_of_neg hneg (neg_neg_of_pos hh)]
  have hc0pos : 0 < Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) := by positivity
  generalize Real.pi ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) = c0 at *
  have e1 : A' * (c0 * dRow (n + 1) * wRow s') - A * (c0 * dRow n * wRow s)
      = c0 * ((A' - A) * dRow (n + 1) * wRow s' + A * (dRow (n + 1) - dRow n) * wRow s' + A * dRow n * (wRow s' - wRow s)) := by ring
  rw [e1, abs_mul, abs_of_pos hc0pos]
  set Kc := LY * (2 + 2 * Ub) / (4 * c') + 1 / c' with hKc
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]
    have : 0 ≤ Ub := by linarith
    have : 0 ≤ LY := by
      by_contra hneg
      push Not at hneg
      nlinarith only [hYY, abs_nonneg (Y' - Y), mul_pos_of_neg_of_neg hneg (neg_neg_of_pos hh)]
    positivity
  have hP1 : 0 < A * dRow n := mul_pos hA0 hd0
  have hAdw : A * dRow n ≤ A * (dRow n * wRow s) := by
    have := mul_le_mul_of_nonneg_left hw hP1.le
    linarith [this]
  have hDw : dRow n ≤ dRow n * wRow s := by nlinarith only [hw, hd0]
  have T1 : |(A' - A) * dRow (n + 1) * wRow s'| ≤ LA / (a0 * δ) * h * (A * (dRow n * wRow s)) := by
    rw [abs_mul, abs_mul, abs_of_pos hdp, abs_of_pos (by linarith : 0 < wRow s')]
    calc |A' - A| * dRow (n + 1) * wRow s' ≤ (LA * h) * dRow n * δ⁻¹ := by
          apply mul_le_mul (mul_le_mul hAA hd1 hdp.le (by positivity)) hwle' (by linarith) (by positivity)
      _ = (LA * h * δ⁻¹ / a0) * (a0 * dRow n) := by field_simp
      _ ≤ (LA * h * δ⁻¹ / a0) * (A * (dRow n * wRow s)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith only [mul_le_mul hA hDw hd0.le hA0.le]
      _ = LA / (a0 * δ) * h * (A * (dRow n * wRow s)) := by field_simp
  have T2 : |A * (dRow (n + 1) - dRow n) * wRow s'| ≤ 1 / (c' * δ) * h * (A * (dRow n * wRow s)) := by
    have hdd : |dRow (n + 1) - dRow n| ≤ dRow n * (h / c') := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact hd2.trans (mul_le_mul_of_nonneg_left hdq hd0.le)
    rw [abs_mul, abs_mul, abs_of_pos hA0, abs_of_pos (by linarith : 0 < wRow s')]
    calc A * |dRow (n + 1) - dRow n| * wRow s' ≤ A * (dRow n * (h / c')) * δ⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdd hA0.le) hwle' (by linarith) (by positivity)
      _ = 1 / (c' * δ) * h * (A * dRow n) := by field_simp
      _ ≤ 1 / (c' * δ) * h * (A * (dRow n * wRow s)) := mul_le_mul_of_nonneg_left hAdw (by positivity)
  have T3 : |A * dRow n * (wRow s' - wRow s)| ≤ Kc / (4 * δ ^ 2) * h * (A * (dRow n * wRow s)) := by
    rw [abs_mul, abs_of_pos hP1]
    calc A * dRow n * |wRow s' - wRow s| ≤ A * dRow n * ((Kc * h) / (4 * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hwsub.trans (div_le_div_of_nonneg_right hdS (by positivity))) hP1.le
      _ = Kc / (4 * δ ^ 2) * h * (A * dRow n) := by field_simp
      _ ≤ Kc / (4 * δ ^ 2) * h * (A * (dRow n * wRow s)) := mul_le_mul_of_nonneg_left hAdw (by positivity)
  have hmain : |(A' - A) * dRow (n + 1) * wRow s' + A * (dRow (n + 1) - dRow n) * wRow s' + A * dRow n * (wRow s' - wRow s)|
      ≤ (LA / (a0 * δ) + 1 / (c' * δ) + Kc / (4 * δ ^ 2)) * h * (A * (dRow n * wRow s)) := by
    calc _ ≤ |(A' - A) * dRow (n + 1) * wRow s' + A * (dRow (n + 1) - dRow n) * wRow s'| + |A * dRow n * (wRow s' - wRow s)| := abs_add_le _ _
      _ ≤ |(A' - A) * dRow (n + 1) * wRow s'| + |A * (dRow (n + 1) - dRow n) * wRow s'| + |A * dRow n * (wRow s' - wRow s)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ LA / (a0 * δ) * h * (A * (dRow n * wRow s)) + 1 / (c' * δ) * h * (A * (dRow n * wRow s))
            + Kc / (4 * δ ^ 2) * h * (A * (dRow n * wRow s)) := by gcongr
      _ = _ := by ring
  calc c0 * |(A' - A) * dRow (n + 1) * wRow s' + A * (dRow (n + 1) - dRow n) * wRow s' + A * dRow n * (wRow s' - wRow s)|
      ≤ c0 * ((LA / (a0 * δ) + 1 / (c' * δ) + Kc / (4 * δ ^ 2)) * h * (A * (dRow n * wRow s))) :=
        mul_le_mul_of_nonneg_left hmain hc0pos.le
    _ = _ := by ring

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.ampRow_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.ampRow_step

end FormalResearch.JacobiEigenvectors.TheoremA

end
