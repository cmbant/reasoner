module

public import Mathlib

/-!
# FIVE-U assembly A4, Mid cells: order lemmas (pure real arithmetic)

Absorption lemmas used to discharge the three order conditions `H1`-`H3` of `UpperA4MidCmp.mid_wire`.
With `a = n^{1/3}`, `b = c^{1/3}` every error term is a monomial `a^i b^j` (times `log c` or an exponential), and the comparisons
are elementary:

* `absorb_ab`: `K b⁻² a⁻¹ ≤ C (b⁻¹ a⁻² + b⁻³ L)` once `L ≥ K²/C²` (a `P`-dependent constant `K` times `λ n^{-1/3}` is absorbed by the
  buffer terms `c^{-1/3} n^{-2/3}` and `c^{-1} log c` of `ε_b` for `c ≥ c_0(P)`);
* `exp_pow_le`: `A³ L e^{-κ A² L} ≤ 1 + 6 κ^{-3}` (for the third term of the `Ẽ` envelope);
* `r3`: `c^{k/3} = (c^{1/3})^k` (conversion of the exponents to integer powers).
Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOrd

lemma r3 {c : ℝ} (hc : 0 < c) (k : ℤ) : c ^ ((k : ℝ) / 3) = (c ^ (1 / 3 : ℝ)) ^ k := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul hc.le]; congr 1; ring

lemma absorb_ab {K C a b L : ℝ} (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) (hL : K ^ 2 / C ^ 2 ≤ L) :
    K * (b⁻¹ ^ 2 * a⁻¹) ≤ C * (b⁻¹ * a⁻¹ ^ 2 + b⁻¹ ^ 3 * L) := by
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have key : K * (b * a) ≤ C * (b ^ 2 + a ^ 2 * L) := by
    by_cases h : K * a ≤ C * b
    · have : K * (b * a) ≤ C * b * b := by nlinarith only [h, hb]
      nlinarith only [this, mul_nonneg (sq_nonneg a) hL0, hC]
    · push Not at h
      have h1 : K * a > C * b := h
      have hK : 0 < K := by
        by_contra hK; push Not at hK
        nlinarith only [h1, hK, ha, hC, hb, mul_pos hC hb]
      have h2 : b < K * a / C := by rw [lt_div_iff₀ hC]; linarith only [h1]
      have h3 : K * (b * a) ≤ K * (K * a / C * a) := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        exact mul_le_mul_of_nonneg_right h2.le ha.le
      have h4 : K * (K * a / C * a) = K ^ 2 / C ^ 2 * (C * a ^ 2) := by field_simp
      have h5 : K ^ 2 / C ^ 2 * (C * a ^ 2) ≤ L * (C * a ^ 2) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
      nlinarith only [h3, h4, h5, sq_nonneg b, hC]
  have e1 : K * (b⁻¹ ^ 2 * a⁻¹) = K * (b * a) / (b ^ 3 * a ^ 2) := by field_simp
  have e2 : C * (b⁻¹ * a⁻¹ ^ 2 + b⁻¹ ^ 3 * L) = C * (b ^ 2 + a ^ 2 * L) / (b ^ 3 * a ^ 2) := by field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right key (by positivity)

lemma exp_pow_le {κ A L : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) (hL : 1 ≤ L) :
    A ^ 3 * L * Real.exp (-(κ * (A ^ 2 * L))) ≤ 1 + 6 / κ ^ 3 := by
  set y : ℝ := κ * (A ^ 2 * L) with hy
  have hy0 : 0 ≤ y := by positivity
  have he : y ^ 3 / 6 ≤ Real.exp y := by
    have := Real.sum_le_exp_of_nonneg hy0 4
    simp [Finset.sum_range_succ, Nat.factorial] at this
    nlinarith only [this, hy0, pow_nonneg hy0 2, pow_nonneg hy0 3]
  set m : ℝ := A ^ 3 * L * Real.exp (-y) with hm
  have hm0 : 0 ≤ m := by positivity
  have hsq : m ^ 2 ≤ 6 / κ ^ 3 := by
    have h1 : (A ^ 3 * L) ^ 2 ≤ y ^ 3 / κ ^ 3 := by
      have : y ^ 3 / κ ^ 3 = (A ^ 2 * L) ^ 3 := by rw [hy]; field_simp
      rw [this]
      have : (A ^ 3 * L) ^ 2 = A ^ 6 * L ^ 2 := by ring
      rw [this]
      have : (A ^ 2 * L) ^ 3 = A ^ 6 * L ^ 3 := by ring
      rw [this]
      have hA6 : 0 ≤ A ^ 6 := by positivity
      have : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL]
      exact mul_le_mul_of_nonneg_left this hA6
    have h2 : m ^ 2 = (A ^ 3 * L) ^ 2 * Real.exp (-y) ^ 2 := by rw [hm]; ring
    have h3 : Real.exp (-y) ^ 2 * Real.exp y = Real.exp (-y) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have h4 : y ^ 3 ≤ 6 * Real.exp y := by linarith only [he]
    have hκ3 : 0 < κ ^ 3 := by positivity
    have h5 : (A ^ 3 * L) ^ 2 ≤ 6 * Real.exp y / κ ^ 3 := by
      refine h1.trans ?_
      exact div_le_div_of_nonneg_right h4 hκ3.le
    have hex : 0 ≤ Real.exp (-y) ^ 2 := by positivity
    calc m ^ 2 = (A ^ 3 * L) ^ 2 * Real.exp (-y) ^ 2 := h2
      _ ≤ 6 * Real.exp y / κ ^ 3 * Real.exp (-y) ^ 2 := mul_le_mul_of_nonneg_right h5 hex
      _ = 6 / κ ^ 3 * (Real.exp (-y) ^ 2 * Real.exp y) := by ring
      _ = 6 / κ ^ 3 * Real.exp (-y) := by rw [h3]
      _ ≤ 6 / κ ^ 3 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.exp_le_one_iff.2 (by linarith)
      _ = 6 / κ ^ 3 := by ring
  have hb : 0 ≤ 6 / κ ^ 3 := by positivity
  -- m ≤ 6/κ³ when m ≤ 1 else m ≤ m²
  by_cases h1 : m ≤ 1
  · linarith
  · push Not at h1
    nlinarith only [hsq, h1]

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidOrd
