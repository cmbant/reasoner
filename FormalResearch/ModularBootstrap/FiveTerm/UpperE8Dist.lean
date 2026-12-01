module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Radius

/-!
# FIVE-U package E8, part 20: distances from the good circle to the Airy zeros

For a radius `R` with `|a_N| + N^{-1/3}/3 ≤ R ≤ |a_{N+1}| - N^{-1/3}/3` (`good_circle_N`), `N ≥ 10`:

* `dist_lower`: `N^{-1/3} (1 + |k - N|)/6 ≤ | R - |a_k| |` for `1 ≤ k ≤ 2N`;
* `dist_tail`: `k^{2/3}/2 ≤ |a_k| - R` for `k > 2N`;
* `radius_lower`: `(5/2) N^{2/3} ≤ R`; `zero_lower`: `(5/2) k^{2/3} ≤ |a_k|` for `k ≥ 2`.

Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.Special

lemma zero_lower {k : ℕ} (hk : 2 ≤ k) : 5 / 2 * (k : ℝ) ^ (2 / 3 : ℝ) ≤ |airyZero k| := by
  rw [abs_of_neg (airyZero_neg k)]
  have := (airyZero_abs_bounds hk).1
  norm_num at this ⊢
  linarith

lemma radius_lower {N : ℕ} {R : ℝ} (hN : 2 ≤ N) (h1 : |airyZero N| < R) :
    5 / 2 * (N : ℝ) ^ (2 / 3 : ℝ) ≤ R := (zero_lower hN).trans h1.le

lemma rpow_third_two {x : ℝ} (hx : 0 < x) : x * x ^ (-(1 / 3) : ℝ) = x ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_one_add' hx.le (by norm_num)]; norm_num

lemma dist_tail {N : ℕ} {R : ℝ} (hN : 10 ≤ N) (h2 : R < |airyZero (N + 1)|) {k : ℕ} (hk : 2 * N < k) :
    (k : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ |airyZero k| - R := by
  have hk1 : 1 ≤ N + 1 := by omega
  have hk2 : 1 ≤ k := by omega
  have hne : N + 1 ≠ k := by omega
  have h := airyZero_abs_sub_ge hk1 hk2 hne
  have hmax : max k (N + 1) = k := by omega
  rw [hmax] at h
  have hlt : airyZero k < airyZero (N + 1) := airyZero_lt_of_lt (by omega) (by omega)
  rw [abs_of_neg (airyZero_neg k)] at *
  rw [abs_of_neg (airyZero_neg (N + 1))] at h2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk2
  have hkN : (2 : ℝ) * N + 1 ≤ k := by exact_mod_cast hk
  have hN' : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have habs : |(k : ℝ) - ((N + 1 : ℕ) : ℝ)| = k - N - 1 := by
    push_cast
    rw [abs_of_nonneg (by linarith)]; ring
  have habs2 : |airyZero k - airyZero (N + 1)| = airyZero (N + 1) - airyZero k := by
    rw [abs_of_neg (by linarith)]; ring
  rw [habs, habs2] at h
  have hp : 0 < (k : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hk0 _
  have e := rpow_third_two hk0
  have h1 : (0.4 : ℝ) * k ≤ k - N - 1 := by linarith
  have h3 : 1.8 * (0.4 * (k : ℝ)) * (k : ℝ) ^ (-(1 / 3) : ℝ) ≤ 1.8 * ((k : ℝ) - N - 1) * (k : ℝ) ^ (-(1 / 3) : ℝ) := by
    gcongr
  nlinarith only [h, h3, e, h2, hp, Real.rpow_pos_of_pos hk0 (2 / 3 : ℝ)]

lemma dist_lower {N : ℕ} {R : ℝ} (hN : 10 ≤ N) (h1 : |airyZero N| < R) (h2 : R < |airyZero (N + 1)|)
    (h3 : (N : ℝ) ^ (-(1 / 3) : ℝ) / 3 ≤ R - |airyZero N|)
    (h4 : (N : ℝ) ^ (-(1 / 3) : ℝ) / 3 ≤ |airyZero (N + 1)| - R) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * N) :
    (N : ℝ) ^ (-(1 / 3) : ℝ) * (1 + |(k : ℝ) - N|) / 6 ≤ |R - (|airyZero k|)| := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs : 0 < (N : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hN0 _
  set s := (N : ℝ) ^ (-(1 / 3) : ℝ) with hsdef
  by_cases hkN : k ≤ N
  · rcases Nat.eq_or_lt_of_le hkN with hEq | hlt
    · subst hEq
      rw [abs_of_pos (by linarith [abs_nonneg (airyZero k)] : 0 < R - |airyZero k|)]
      simp only [sub_self, abs_zero]
      linarith
    · have h := airyZero_abs_sub_ge hk1 (by omega : 1 ≤ N) (by omega : k ≠ N)
      have hmax : max N k = N := by omega
      rw [hmax] at h
      have hl : airyZero N < airyZero k := airyZero_lt_of_lt hk1 hlt
      rw [abs_of_neg (airyZero_neg k)] at *
      rw [abs_of_neg (airyZero_neg N)] at h1 h3
      have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
      have habs : |(N : ℝ) - k| = N - k := abs_of_nonneg (by linarith)
      have habs2 : |airyZero N - airyZero k| = airyZero k - airyZero N := by
        rw [abs_of_neg (by linarith)]; ring
      rw [habs, habs2] at h
      have habs3 : |(k : ℝ) - N| = N - k := by
        rw [abs_sub_comm]; exact habs
      rw [habs3, abs_of_pos (by linarith : 0 < R - -airyZero k)]
      have : (N : ℝ) - k ≥ 0 := by linarith [habs, abs_nonneg ((N : ℝ) - k)]
      have e : (1.8 : ℝ) * ((N : ℝ) - k) * s ≥ s * ((N : ℝ) - k) / 6 := by nlinarith only [mul_nonneg this hs.le]
      nlinarith only [h, e, h3, this, hs]
  · have hlt : N < k := by omega
    have hk3 : N + 1 ≤ k := by omega
    have hl : airyZero (N + 1) ≥ airyZero k := airyZero_anti (by omega) hk3
    rw [abs_of_neg (airyZero_neg k)] at *
    rw [abs_of_neg (airyZero_neg (N + 1))] at h2 h4
    have hRk : R - -airyZero k ≤ 0 := by linarith
    rw [abs_of_nonpos hRk]
    have hltR : (N : ℝ) < k := by exact_mod_cast hlt
    have habs3 : |(k : ℝ) - N| = k - N := abs_of_nonneg (by linarith)
    rw [habs3]
    rcases Nat.eq_or_lt_of_le hk3 with hEq | hlt2
    · subst hEq
      push_cast
      nlinarith only [h4, hs]
    · have h := airyZero_abs_sub_ge (by omega : 1 ≤ N + 1) hk1 (by omega : N + 1 ≠ k)
      have hmax : max k (N + 1) = k := by omega
      rw [hmax] at h
      have hN2 : ((N : ℝ) + 2) ≤ k := by exact_mod_cast (by omega : N + 2 ≤ k)
      have habs : |(k : ℝ) - ((N + 1 : ℕ) : ℝ)| = k - N - 1 := by
        push_cast
        rw [abs_of_nonneg (by linarith)]; ring
      have habs2 : |airyZero k - airyZero (N + 1)| = airyZero (N + 1) - airyZero k := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [habs, habs2] at h
      -- k^{-1/3} ≥ s / 2
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hk8 : (k : ℝ) ≤ 8 * N := by
        have : k ≤ 2 * N := hk2
        have : (k : ℝ) ≤ 2 * N := by exact_mod_cast this
        linarith
      have hkk : s / 2 ≤ (k : ℝ) ^ (-(1 / 3) : ℝ) := by
        have h1' : (8 * (N : ℝ)) ^ (-(1 / 3) : ℝ) ≤ (k : ℝ) ^ (-(1 / 3) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hk0 hk8 (by norm_num)
        have h2' : (8 * (N : ℝ)) ^ (-(1 / 3) : ℝ) = s / 2 := by
          rw [Real.mul_rpow (by norm_num) hN0.le, hsdef]
          have : (8 : ℝ) ^ (-(1 / 3) : ℝ) = 1 / 2 := by
            rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          rw [this]; ring
        linarith
      have hj : (0 : ℝ) ≤ (k : ℝ) - N - 1 := by linarith
      have e : 1.8 * ((k : ℝ) - N - 1) * (s / 2) ≤ 1.8 * ((k : ℝ) - N - 1) * (k : ℝ) ^ (-(1 / 3) : ℝ) := by
        gcongr
      nlinarith only [h, e, h4, hj, hs, mul_nonneg hj hs.le]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
