module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidAlg

/-!
# FIVE-U package E1, the buffer terms `S_1`, `S_2` of the middle-band height (Lemma C11 (1), `cts:design`)

With `z = c^{-1/3}`, `g = c^{-1/3} k^{1/3}`, `1 ≤ k ≤ c`:
* `S2_le`: `c^{-2/3} τ k^{-2/3} + c^{-4/3} k^{1/3} + c^{-5/3} k^{2/3} + c^{-2} k ≤ g² (τ + 3z)` and `0 < S_2`;
* `S1_le`: `Θ (k^{-2} + c^{-1/3} k^{-2/3} + λ k^{-1/3} + c^{-1} log c) ≤ B z² + z + λ + c^{-1} log c`
  for `0 ≤ Θ ≤ min(1, A)`, `A ≤ B g²`.
Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

lemma rpow_eq_pow {x : ℝ} (hx : 0 ≤ x) (r : ℝ) (n : ℕ) (a : ℝ) (h : a = r * n) : x ^ a = (x ^ r) ^ n := by
  rw [h, Real.rpow_mul hx, Real.rpow_natCast]

lemma S2_le {c k τ : ℝ} (hc : 0 < c) (hk : 1 ≤ k) (hkc : k ≤ c) (hτ : 0 ≤ τ) (hz : c ^ (-(1 / 3) : ℝ) ≤ 1) :
    0 < c ^ (-(2 / 3) : ℝ) * τ * k ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * k ^ (1 / 3 : ℝ) +
        c ^ (-(5 / 3) : ℝ) * k ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * k ∧
    c ^ (-(2 / 3) : ℝ) * τ * k ^ (-(2 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * k ^ (1 / 3 : ℝ) +
        c ^ (-(5 / 3) : ℝ) * k ^ (2 / 3 : ℝ) + c ^ (-2 : ℝ) * k ≤
      (c ^ (-(1 / 3) : ℝ) * k ^ (1 / 3 : ℝ)) ^ 2 * (τ + 3 * c ^ (-(1 / 3) : ℝ)) := by
  have hk0 : 0 < k := by linarith
  set zc : ℝ := c ^ (-(1 / 3) : ℝ) with hzc
  set zk : ℝ := k ^ (1 / 3 : ℝ) with hzk
  have hzc0 : 0 < zc := Real.rpow_pos_of_pos hc _
  have hzk0 : 0 < zk := Real.rpow_pos_of_pos hk0 _
  have e2 : c ^ (-(2 / 3) : ℝ) = zc ^ 2 := rpow_eq_pow hc.le _ 2 _ (by norm_num)
  have e4 : c ^ (-(4 / 3) : ℝ) = zc ^ 4 := rpow_eq_pow hc.le _ 4 _ (by norm_num)
  have e5 : c ^ (-(5 / 3) : ℝ) = zc ^ 5 := rpow_eq_pow hc.le _ 5 _ (by norm_num)
  have e1 : c ^ (-1 : ℝ) = zc ^ 3 := rpow_eq_pow hc.le _ 3 _ (by norm_num)
  have e6 : c ^ (-2 : ℝ) = zc ^ 6 := rpow_eq_pow hc.le _ 6 _ (by norm_num)
  have f2 : k ^ (2 / 3 : ℝ) = zk ^ 2 := rpow_eq_pow hk0.le _ 2 _ (by norm_num)
  have f3 : k = zk ^ 3 := by
    have := rpow_eq_pow hk0.le (1 / 3 : ℝ) 3 1 (by norm_num)
    rw [Real.rpow_one] at this; exact this
  have hzk1 : 1 ≤ zk := Real.one_le_rpow hk (by norm_num)
  have hneg : k ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)
  have hneg0 : 0 < k ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hk0 _
  have hczk : zc * zk ≤ 1 := by
    have h3 : (zc * zk) ^ 3 ≤ 1 := by
      have : (zc * zk) ^ 3 = zc ^ 3 * k := by rw [mul_pow, ← f3]
      rw [this, ← e1, Real.rpow_neg_one]
      rw [← div_eq_inv_mul, div_le_one hc]; exact hkc
    by_contra hcon; push Not at hcon
    have := one_lt_pow₀ hcon (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have e7 : c ^ (-2 : ℝ) * k = zc ^ 6 * zk ^ 3 := by rw [e6, ← f3]
  rw [e2, e4, e5, e7, f2]
  have hτ' : 0 ≤ zc ^ 2 * τ * k ^ (-(2 / 3) : ℝ) := by positivity
  constructor
  · positivity
  · have a1 : zc ^ 2 * τ * k ^ (-(2 / 3) : ℝ) ≤ (zc * zk) ^ 2 * τ := by
      have h1 : k ^ (-(2 / 3) : ℝ) ≤ zk ^ 2 := hneg.trans (by nlinarith only [hzk1])
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ zc ^ 2 * τ)
      nlinarith only [h2]
    have a2 : zc ^ 4 * zk ≤ (zc * zk) ^ 2 * zc ^ 2 := by
      have : zc ^ 4 * zk ≤ zc ^ 4 * zk ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hzk1]) (by positivity)
      nlinarith only [this]
    have a3 : zc ^ 6 * (zk ^ 3) ≤ (zc * zk) ^ 2 * zc ^ 3 := by
      have h1 : zc * zk ≤ 1 := hczk
      have : zc ^ 6 * zk ^ 3 = (zc * zk) ^ 2 * zc ^ 3 * (zc * zk) := by ring
      rw [this]
      have h0 : 0 ≤ (zc * zk) ^ 2 * zc ^ 3 := by positivity
      nlinarith only [h0, h1]
    have hz1 : zc ≤ 1 := hz
    have b2 : zc ^ 2 ≤ zc := by nlinarith only [hz1, hzc0]
    have b3 : zc ^ 3 ≤ zc := by nlinarith only [hz1, hzc0, b2]
    have hg0 : 0 ≤ (zc * zk) ^ 2 := by positivity
    have c2 := mul_le_mul_of_nonneg_left b2 hg0
    have c3 := mul_le_mul_of_nonneg_left b3 hg0
    have a5 : zc ^ 5 * zk ^ 2 = (zc * zk) ^ 2 * zc ^ 3 := by ring
    nlinarith only [a1, a2, a3, a5, c2, c3]


lemma S1_le {c k Θ A B Λ : ℝ} (hc : 1 < c) (hk : 1 ≤ k) (hΘ0 : 0 ≤ Θ) (hΘ1 : Θ ≤ 1) (hΘA : Θ ≤ A)
    (hAB : A ≤ B * (c ^ (-(1 / 3) : ℝ) * k ^ (1 / 3 : ℝ)) ^ 2) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) :
    Θ * (k ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ) + Λ * k ^ (-(1 / 3) : ℝ) +
        c ^ (-1 : ℝ) * Real.log c) ≤
      B * c ^ (-(2 / 3) : ℝ) + c ^ (-(1 / 3) : ℝ) + Λ + c ^ (-1 : ℝ) * Real.log c := by
  have hc0 : 0 < c := by linarith
  have hk0 : 0 < k := by linarith
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc.le
  have hzc0 : 0 < c ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hc1 : 0 ≤ c ^ (-1 : ℝ) := (Real.rpow_pos_of_pos hc0 _).le
  have e2 : c ^ (-(2 / 3) : ℝ) = (c ^ (-(1 / 3) : ℝ)) ^ 2 := rpow_eq_pow hc0.le _ 2 _ (by norm_num)
  have f2 : k ^ (2 / 3 : ℝ) = (k ^ (1 / 3 : ℝ)) ^ 2 := rpow_eq_pow hk0.le _ 2 _ (by norm_num)
  have hg : (c ^ (-(1 / 3) : ℝ) * k ^ (1 / 3 : ℝ)) ^ 2 = c ^ (-(2 / 3) : ℝ) * k ^ (2 / 3 : ℝ) := by
    rw [mul_pow, ← e2, ← f2]
  have hkk : k ^ (2 / 3 : ℝ) * k ^ (-2 : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hk0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)
  have h2 : k ^ (-2 : ℝ) ≥ 0 := (Real.rpow_pos_of_pos hk0 _).le
  have hn23 : k ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)
  have hn13 : k ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)
  have hn23' : 0 ≤ k ^ (-(2 / 3) : ℝ) := (Real.rpow_pos_of_pos hk0 _).le
  have hn13' : 0 ≤ k ^ (-(1 / 3) : ℝ) := (Real.rpow_pos_of_pos hk0 _).le
  have t1 : Θ * k ^ (-2 : ℝ) ≤ B * c ^ (-(2 / 3) : ℝ) := by
    have a1 : Θ * k ^ (-2 : ℝ) ≤ A * k ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hΘA h2
    have a2 : A * k ^ (-2 : ℝ) ≤ B * (c ^ (-(2 / 3) : ℝ) * k ^ (2 / 3 : ℝ)) * k ^ (-2 : ℝ) := by
      rw [← hg]; exact mul_le_mul_of_nonneg_right hAB h2
    have a3 : B * (c ^ (-(2 / 3) : ℝ) * k ^ (2 / 3 : ℝ)) * k ^ (-2 : ℝ) =
        B * c ^ (-(2 / 3) : ℝ) * (k ^ (2 / 3 : ℝ) * k ^ (-2 : ℝ)) := by ring
    have a4 : B * c ^ (-(2 / 3) : ℝ) * (k ^ (2 / 3 : ℝ) * k ^ (-2 : ℝ)) ≤ B * c ^ (-(2 / 3) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hkk (by positivity)
    linarith only [a1, a2, a3, a4]
  have t2 : Θ * (c ^ (-(1 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ)) ≤ c ^ (-(1 / 3) : ℝ) := by
    have : c ^ (-(1 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ) ≤ c ^ (-(1 / 3) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hn23 hzc0.le
    nlinarith only [this, hΘ0, hΘ1, hzc0]
  have t3 : Θ * (Λ * k ^ (-(1 / 3) : ℝ)) ≤ Λ := by
    have : Λ * k ^ (-(1 / 3) : ℝ) ≤ Λ * 1 := mul_le_mul_of_nonneg_left hn13 hΛ
    nlinarith only [this, hΘ0, hΘ1, hΛ]
  have t4 : Θ * (c ^ (-1 : ℝ) * Real.log c) ≤ c ^ (-1 : ℝ) * Real.log c := by
    have : 0 ≤ c ^ (-1 : ℝ) * Real.log c := mul_nonneg hc1 hlog
    nlinarith only [this, hΘ0, hΘ1]
  have e : Θ * (k ^ (-2 : ℝ) + c ^ (-(1 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ) + Λ * k ^ (-(1 / 3) : ℝ) +
        c ^ (-1 : ℝ) * Real.log c) = Θ * k ^ (-2 : ℝ) + Θ * (c ^ (-(1 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ)) +
        Θ * (Λ * k ^ (-(1 / 3) : ℝ)) + Θ * (c ^ (-1 : ℝ) * Real.log c) := by ring
  rw [e]
  linarith only [t1, t2, t3, t4]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
