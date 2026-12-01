module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8TailRed
public import FormalResearch.Special.AiryZeroSpacing
public import FormalResearch.Special.AiryCftMittagLeffler

/-!
# FIVE-U package E8, part 28: geometry of the split radius (`E8 (v)`, V4)

For `N ≥ 2` and `|a_N| < R < |a_{N+1}|`: `|a_N| ≥ N^{2/3}` and `R - |a_N| ≤ 3 N^{-1/3}` (`zero_geom`, from the Airy zero estimates),
and the resulting `O(N^{-4/3})` bounds `(R - x) x^{-3/2} ≤ 3 N^{-4/3}`, `(R - x) x^{-5/2} ≤ 3 N^{-4/3}`, `R^{-2} ≤ N^{-4/3}`
(`geom_err`); `rpow_neg_sub`: `|R^{-p} - x^{-p}| ≤ p (R - x) x^{-p-1}` for `0 < x ≤ R`.

Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.Special

/-- `|R^{-p} - x^{-p}| ≤ p (R - x) x^{-p-1}` for `0 < x ≤ R`, `p > 0` (mean value theorem). -/
lemma rpow_neg_sub {x R p : ℝ} (hx : 0 < x) (hxR : x ≤ R) (hp : 0 < p) :
    |R ^ (-p) - x ^ (-p)| ≤ p * (R - x) * x ^ (-p - 1) := by
  have hd : ∀ y ∈ Ici x, HasDerivAt (fun y : ℝ => y ^ (-p)) (-p * y ^ (-p - 1)) y := fun y hy =>
    Real.hasDerivAt_rpow_const (Or.inl (by have : x ≤ y := hy; linarith))
  have hb : ∀ y ∈ Ici x, ‖deriv (fun y : ℝ => y ^ (-p)) y‖ ≤ p * x ^ (-p - 1) := by
    intro y hy
    have hxy : x ≤ y := hy
    rw [(hd y hy).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) hp.le
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun y : ℝ => y ^ (-p)) (s := Ici x)
    (fun y hy => (hd y hy).differentiableAt) hb (convex_Ici x) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxR)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxR)] at this
  linarith

/-- `|a_N| ≥ N^{2/3}` and `R - |a_N| ≤ 3 N^{-1/3}` for `|a_N| < R < |a_{N+1}|`. -/
lemma zero_geom {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (h2 : R < |airyZero (N + 1)|) :
    (N : ℝ) ^ (2 / 3 : ℝ) ≤ |airyZero N| ∧ R - |airyZero N| ≤ 3 * (N : ℝ) ^ (-(1 / 3) : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hneg : ∀ n : ℕ, 1 ≤ n → |airyZero n| = -airyZero n := fun n hn => abs_of_neg (airyZero_neg n)
  constructor
  · have h := airyCft_abs_sq_ge hN
    have hp : 0 < (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hN0 _
    have hsq : ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (N : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
    have h' : ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 ≤ |airyZero N| ^ 2 := by
      rw [sq_abs]; nlinarith only [h, hsq]
    exact (pow_le_pow_iff_left₀ hp.le (abs_nonneg _) two_ne_zero).mp h'
  · obtain ⟨-, hg⟩ := airyZero_gap_bounds hN
    rw [hneg N (by omega)]
    rw [hneg (N + 1) (by omega)] at h2
    have : (N : ℝ) ^ (-(1 / 3) : ℝ) ≥ 0 := Real.rpow_nonneg hN0.le _
    nlinarith only [hg, h2, this]

/-- The `O(N^{-4/3})` bounds from `x ≥ N^{2/3}`, `0 ≤ R - x ≤ 3 N^{-1/3}`. -/
lemma geom_err {N : ℕ} (hN : 1 ≤ N) {x R : ℝ} (hx : (N : ℝ) ^ (2 / 3 : ℝ) ≤ x) (hxR : x ≤ R)
    (hR : R - x ≤ 3 * (N : ℝ) ^ (-(1 / 3) : ℝ)) :
    (R - x) * x ^ (-(3 / 2) : ℝ) ≤ 3 * (N : ℝ) ^ (-(4 / 3) : ℝ) ∧
      (R - x) * x ^ (-(5 / 2) : ℝ) ≤ 3 * (N : ℝ) ^ (-(4 / 3) : ℝ) ∧ R ^ (-2 : ℝ) ≤ (N : ℝ) ^ (-(4 / 3) : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hN0 _
  have hx0 : 0 < x := lt_of_lt_of_le hp hx
  have hq : 0 ≤ (N : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hN0.le _
  have pw : ∀ q : ℝ, ((N : ℝ) ^ (2 / 3 : ℝ)) ^ q = (N : ℝ) ^ (2 / 3 * q) := fun q => by
    rw [← Real.rpow_mul hN0.le]
  have h32 : x ^ (-(3 / 2) : ℝ) ≤ (N : ℝ) ^ (-1 : ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos hp hx (by norm_num)).trans (le_of_eq ?_)
    rw [pw]; norm_num
  have h52 : x ^ (-(5 / 2) : ℝ) ≤ (N : ℝ) ^ (-1 : ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos hp hx (by norm_num)).trans ?_
    rw [pw]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h2 : R ^ (-2 : ℝ) ≤ (N : ℝ) ^ (-(4 / 3) : ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos hx0 hxR (by norm_num)).trans ?_
    refine (Real.rpow_le_rpow_of_nonpos hp hx (by norm_num)).trans (le_of_eq ?_)
    rw [pw]; norm_num
  have hRx : 0 ≤ R - x := by linarith
  have e : (N : ℝ) ^ (-(1 / 3) : ℝ) * (N : ℝ) ^ (-1 : ℝ) = (N : ℝ) ^ (-(4 / 3) : ℝ) := by
    rw [← Real.rpow_add hN0]; norm_num
  have a1 : (R - x) * x ^ (-(3 / 2) : ℝ) ≤ 3 * (N : ℝ) ^ (-(1 / 3) : ℝ) * (N : ℝ) ^ (-1 : ℝ) :=
    mul_le_mul hR h32 (Real.rpow_nonneg hx0.le _) (by positivity)
  have a2 : (R - x) * x ^ (-(5 / 2) : ℝ) ≤ 3 * (N : ℝ) ^ (-(1 / 3) : ℝ) * (N : ℝ) ^ (-1 : ℝ) :=
    mul_le_mul hR h52 (Real.rpow_nonneg hx0.le _) (by positivity)
  refine ⟨?_, ?_, h2⟩ <;> nlinarith only [a1, a2, e]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.geom_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms geom_err

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.zero_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_geom

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.rpow_neg_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rpow_neg_sub

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
