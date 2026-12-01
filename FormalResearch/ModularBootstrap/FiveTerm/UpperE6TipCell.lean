module

public import FormalResearch.Asymptotics.MidpointRule
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# FIVE-U package E6, step S2 (cell bookkeeping): generic comb-minus-continuum bounds on the tip window

Abstract ingredients of the tip sum rule (Lemma C12 (1), proof paragraph "tip-minus-continuum defect on `k ≤ K_1`"):
for a curve `X` (the shifted quantiles `χ^sh_a`) with jets `X1, X2` and a function `G` with jets `G1, G2`,

* `cell_G`: the midpoint remainder `|G(X k) - ∫_{k-1/2}^{k+1/2} G ∘ X| ≤ (B₂ u² + B₁ v)/12` if `|G'| ≤ B₁`, `|G''| ≤ B₂`
  along the curve and `|X'| ≤ u`, `|X''| ≤ v` on the cell;
* `site_G`: `|G(s) - G(x)| ≤ B₁ |s - x|` for `s, x` in a convex window where `|G'| ≤ B₁`;
* `sum_rpow_neg_two_thirds`: `∑_{k=1}^K k^{-2/3} ≤ 3 K^{1/3}`.

Class: proved.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

/-- **Cell remainder of a composite** `G ∘ X`. -/
lemma cell_G {X X1 X2 G G1 G2 : ℝ → ℝ} {k B1 B2 u v : ℝ}
    (hX : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), HasDerivAt X (X1 t) t ∧ HasDerivAt X1 (X2 t) t)
    (hG : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2),
      HasDerivAt G (G1 (X t)) (X t) ∧ HasDerivAt G1 (G2 (X t)) (X t))
    (hG1 : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), |G1 (X t)| ≤ B1)
    (hG2 : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), |G2 (X t)| ≤ B2)
    (hu : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), |X1 t| ≤ u)
    (hv : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), |X2 t| ≤ v) :
    |G (X k) - ∫ t in (k - 1 / 2)..(k + 1 / 2), G (X t)| ≤ (B2 * u ^ 2 + B1 * v) / 12 := by
  have hB1 : 0 ≤ B1 := (abs_nonneg _).trans (hG1 k ⟨by linarith, by linarith⟩)
  have hB2 : 0 ≤ B2 := (abs_nonneg _).trans (hG2 k ⟨by linarith, by linarith⟩)
  have hu0 : 0 ≤ u := (abs_nonneg _).trans (hu k ⟨by linarith, by linarith⟩)
  refine (FormalResearch.Asymptotics.midpoint_remainder (f := fun t => G (X t))
    (f1 := fun t => G1 (X t) * X1 t) (f2 := fun t => G2 (X t) * X1 t ^ 2 + G1 (X t) * X2 t)
    (B := B2 * u ^ 2 + B1 * v) (fun t ht => ((hG t ht).1.comp t (hX t ht).1))
    (fun t ht => ?_) (fun t ht => ?_))
  · have h3 := ((hG t ht).2.comp t (hX t ht).1).mul (hX t ht).2
    exact h3.congr_deriv (by simp only [Function.comp_apply]; ring)
  · have a1 := abs_nonneg (X1 t)
    have a2 := hu t ht
    have a3 := hG1 t ht
    have a4 := hG2 t ht
    have a5 := hv t ht
    have e1 : |X1 t ^ 2| ≤ u ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ a1 a2 2
    calc |G2 (X t) * X1 t ^ 2 + G1 (X t) * X2 t|
        ≤ |G2 (X t) * X1 t ^ 2| + |G1 (X t) * X2 t| := abs_add_le _ _
      _ = |G2 (X t)| * |X1 t ^ 2| + |G1 (X t)| * |X2 t| := by rw [abs_mul, abs_mul]
      _ ≤ B2 * u ^ 2 + B1 * v := by
          gcongr

/-- **Site comparison**: `|G(s) - G(x)| ≤ B₁ |s - x|` for `s, x` in a convex window `J` on which `G' = G1` with
`|G1| ≤ B₁`. -/
lemma site_G {J : Set ℝ} (hJ : Convex ℝ J) {G G1 : ℝ → ℝ} {B1 s x : ℝ}
    (hG : ∀ y ∈ J, HasDerivAt G (G1 y) y) (hB : ∀ y ∈ J, |G1 y| ≤ B1) (hs : s ∈ J) (hx : x ∈ J) :
    |G s - G x| ≤ B1 * |s - x| := by
  have := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := G) (f' := G1) (C := B1)
    (fun y hy => (hG y hy).hasDerivWithinAt) (fun y hy => by simpa using hB y hy) hx hs
  simpa [Real.norm_eq_abs] using this

/-- `(k+1)^{-2/3} ≤ 3 ((k+1)^{1/3} - k^{1/3})`. -/
lemma rpow_step (k : ℕ) :
    ((k : ℝ) + 1) ^ (-(2 / 3) : ℝ) ≤ 3 * (((k : ℝ) + 1) ^ (1 / 3 : ℝ) - (k : ℝ) ^ (1 / 3 : ℝ)) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  set u : ℝ := ((k : ℝ) + 1) ^ (1 / 3 : ℝ) with hu
  set v : ℝ := (k : ℝ) ^ (1 / 3 : ℝ) with hv
  have hu0 : 0 < u := Real.rpow_pos_of_pos hk1 _
  have hv0 : 0 ≤ v := Real.rpow_nonneg hk0 _
  have hu3 : u ^ 3 = (k : ℝ) + 1 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hk1.le]; norm_num
  have hv3 : v ^ 3 = (k : ℝ) := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hk0]; norm_num
  have hvu : v ≤ u := by
    by_contra h
    have h := not_le.mp h
    have := pow_lt_pow_left₀ h hu0.le (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have e : ((k : ℝ) + 1) ^ (-(2 / 3) : ℝ) = (u ^ 2)⁻¹ := by
    rw [Real.rpow_neg hk1.le, hu, ← Real.rpow_natCast, ← Real.rpow_mul hk1.le]; norm_num
  rw [e, inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith only [hu3, hv3, hvu, hu0, hv0, mul_nonneg hv0 (sub_nonneg.2 hvu), sq_nonneg (u - v),
    mul_nonneg (sub_nonneg.2 hvu) hu0.le, mul_nonneg (mul_nonneg (sub_nonneg.2 hvu) hu0.le) hv0]

/-- **`∑_{k=1}^K k^{-2/3} ≤ 3 K^{1/3}`.** -/
lemma sum_rpow_neg_two_thirds (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ((k : ℝ)) ^ (-(2 / 3) : ℝ) ≤ 3 * (K : ℝ) ^ (1 / 3 : ℝ) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have := rpow_step n
    push_cast
    linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.cell_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell_G

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.site_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_G

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.sum_rpow_neg_two_thirds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_rpow_neg_two_thirds

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
