module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Far

/-!
# FIVE-U package E7, part 90: kernel and far-cell facts for the tail `pieceTauTailOf` (`TauTailRegOf`)

* `combHThird`: `𝔥'''(z) = π³ (cosh²(πz) + 1)/sinh³(πz)`, `HasDerivAt 𝔥'' 𝔥''' z` for `z > 0`, `|𝔥'''(z)| ≤ 60/z³`.
* The `x`-derivative of the real-axis kernel for `y > x > 0` (`realLogT x y = 𝔥(y - x) + 𝔥(x + y)`):
  `realLogTx x y = 𝔥'(x+y) - 𝔥'(y-x)`, `realLogTxy`, `realLogTxyy` (its `y`-derivatives), `hasDerivAt_realLogT_x`.
* `far_cell_sum`: a kernel-agnostic version of `UpperE6.far_right_sum`.  For a site curve `s` (`ScaleHyp`, `TailHyp`), a kernel
  `F` with `F' = F1`, `F1' = F2` along `s` and `|F1 (s t)| ≤ A1/(s t - ξ_*)`, `|F2 (s t)| ≤ A2/(s t - ξ_*)²` for `t ≥ a₀`, the
  midpoint remainders `F(s k) - ∫_{k-1/2}^{k+1/2} F∘s` of the cells `k ≥ k₀ ≥ a₀ + 1/2` are summable, each at most
  `K/(6k²)`, with total at most `K/(6(k₀ - 1))`, `K = A2 B² + A1 C₀ B`.  Applied to `F = realLogT x` and to `F = ∂_x realLogT x`.

Class: proved.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb

/-- `𝔥'''(z) = π³ (cosh²(πz) + 1)/sinh³(πz)`. -/
noncomputable def combHThird (z : ℝ) : ℝ := π ^ 3 * (Real.cosh (π * z) ^ 2 + 1) / Real.sinh (π * z) ^ 3

lemma hasDerivAt_combHSecond {z : ℝ} (hz : 0 < z) : HasDerivAt combHSecond (combHThird z) z := by
  have hpi := Real.pi_pos
  have hsh : 0 < Real.sinh (π * z) := Real.sinh_pos_iff.mpr (by positivity)
  have hnum : HasDerivAt (fun t : ℝ => -π ^ 2 * Real.cosh (π * t)) (-π ^ 2 * (Real.sinh (π * z) * π)) z := by
    have h : HasDerivAt (fun t : ℝ => Real.cosh (π * t)) (Real.sinh (π * z) * π) z :=
      (Real.hasDerivAt_cosh (π * z)).comp z (by simpa using (hasDerivAt_id z).const_mul π)
    exact h.const_mul (-π ^ 2)
  have hden0 : HasDerivAt (fun t : ℝ => Real.sinh (π * t)) (Real.cosh (π * z) * π) z :=
    (Real.hasDerivAt_sinh (π * z)).comp z (by simpa using (hasDerivAt_id z).const_mul π)
  have hden : HasDerivAt (fun t : ℝ => Real.sinh (π * t) ^ 2)
      (2 * Real.sinh (π * z) * (Real.cosh (π * z) * π)) z := by
    have := hden0.mul hden0
    convert this using 1
    · funext t; simp [pow_two]
    · ring
  have hd := hnum.div hden (pow_pos hsh 2).ne'
  refine hd.congr_deriv ?_
  unfold combHThird
  have hc : Real.cosh (π * z) ^ 2 = Real.sinh (π * z) ^ 2 + 1 := by
    have := Real.cosh_sq (π * z); linarith
  field_simp
  rw [hc]
  ring

/-- `|𝔥'''(z)| ≤ 60/z³` for `z > 0`. -/
lemma combHThird_bound {z : ℝ} (hz : 0 < z) : |combHThird z| ≤ 60 / z ^ 3 := by
  have hpi := Real.pi_pos
  set u : ℝ := π * z with hu
  have hu0 : 0 < u := by positivity
  have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu0
  have hge : u ≤ Real.sinh u := Real.self_le_sinh_iff.mpr hu0.le
  have hpos : 0 ≤ combHThird z := by
    unfold combHThird; rw [← hu]; positivity
  rw [abs_of_nonneg hpos]
  have e : combHThird z = π ^ 3 * (Real.cosh u ^ 2 + 1) / Real.sinh u ^ 3 := rfl
  have hcs : Real.cosh u = Real.sinh u + Real.exp (-u) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have he1 : Real.exp (-u) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have key : u ^ 3 * (Real.cosh u ^ 2 + 1) ≤ 60 * Real.sinh u ^ 3 := by
    rcases le_or_gt u 1 with h1 | h1
    · have hc1 : Real.cosh u ≤ 4 := by
        have h3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
        have h4 := Real.exp_le_exp.mpr h1
        have hn : 0 < Real.exp (-u) := Real.exp_pos _
        have hp := Real.exp_pos u
        have : Real.sinh u ≤ Real.exp u := by rw [Real.sinh_eq]; linarith
        rw [hcs]
        linarith
      have hc0 : 0 ≤ Real.cosh u := (Real.cosh_pos u).le
      have h2 : Real.cosh u ^ 2 + 1 ≤ 17 := by nlinarith
      have h3 : u ^ 3 ≤ Real.sinh u ^ 3 := pow_le_pow_left₀ hu0.le hge 3
      have h4 : 0 ≤ u ^ 3 := by positivity
      nlinarith
    · have hs1 : 1 ≤ Real.sinh u := by linarith
      have hc2 : Real.cosh u ≤ 2 * Real.sinh u := by rw [hcs]; linarith
      have hc0 : 0 ≤ Real.cosh u := (Real.cosh_pos u).le
      have h2 : Real.cosh u ^ 2 + 1 ≤ 5 * Real.sinh u ^ 2 := by nlinarith
      have hexp : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
        have := Real.sum_le_exp_of_nonneg hu0.le 4
        simp [Finset.sum_range_succ, Nat.factorial] at this
        nlinarith [sq_nonneg u, pow_pos hu0 2]
      have hs12 : u ^ 3 ≤ 12 * Real.sinh u := by
        rw [Real.sinh_eq]
        nlinarith
      have h4 : 0 ≤ Real.sinh u ^ 2 := sq_nonneg _
      have : u ^ 3 * (Real.cosh u ^ 2 + 1) ≤ u ^ 3 * (5 * Real.sinh u ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hs12 h4]
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have hz3 : u ^ 3 = π ^ 3 * z ^ 3 := by rw [hu]; ring
  nlinarith [key, hz3, pow_pos hpi 3]


/-! ### The `x`-derivative of the kernel for `y > x > 0` -/

/-- `∂_x realLogT x y = 𝔥'(x + y) - 𝔥'(y - x)` for `y > x`. -/
noncomputable def realLogTx (x y : ℝ) : ℝ := combHDeriv (x + y) - combHDeriv (y - x)

/-- `∂_y ∂_x realLogT`. -/
noncomputable def realLogTxy (x y : ℝ) : ℝ := combHSecond (x + y) - combHSecond (y - x)

/-- `∂_y² ∂_x realLogT`. -/
noncomputable def realLogTxyy (x y : ℝ) : ℝ := combHThird (x + y) - combHThird (y - x)

lemma hasDerivAt_realLogT_x {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    HasDerivAt (fun x' => realLogT x' y) (realLogTx x y) x := by
  have hy : 0 < y := hx.trans hxy
  have h_ev : (fun x' => realLogT x' y) =ᶠ[𝓝 x] fun x' => combH (y - x') + combH (x' + y) := by
    filter_upwards [Ioo_mem_nhds hx hxy] with t ht
    rw [realLogT_eq_combH ht.1.le hy.le (ne_of_gt ht.2), abs_sub_comm, abs_of_pos (sub_pos.mpr ht.2), add_comm]
  have d1 : HasDerivAt (fun t => combH (y - t)) (-combHDeriv (y - x)) x := by
    have hd := (hasDerivAt_combH (sub_pos.mpr hxy)).comp x ((hasDerivAt_id x).const_sub y)
    refine hd.congr_deriv ?_; ring
  have d2 : HasDerivAt (fun t => combH (t + y)) (combHDeriv (x + y)) x := by
    have hd := (hasDerivAt_combH (by linarith : 0 < x + y)).comp x ((hasDerivAt_id x).add_const y)
    refine hd.congr_deriv ?_; ring
  refine ((d1.add d2).congr_of_eventuallyEq h_ev).congr_deriv ?_
  unfold realLogTx; ring

lemma hasDerivAt_realLogTx_y {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    HasDerivAt (fun t => realLogTx x t) (realLogTxy x y) y ∧
      HasDerivAt (fun t => realLogTxy x t) (realLogTxyy x y) y := by
  have hs : 0 < x + y := by linarith
  have hd : 0 < y - x := sub_pos.mpr hxy
  have a1 : HasDerivAt (fun t => combHDeriv (x + t)) (combHSecond (x + y)) y := by
    have hd := (hasDerivAt_combHDeriv hs).comp y ((hasDerivAt_id y).const_add x)
    exact hd.congr_deriv (by ring)
  have a2 : HasDerivAt (fun t => combHDeriv (t - x)) (combHSecond (y - x)) y := by
    have hd := (hasDerivAt_combHDeriv hd).comp y ((hasDerivAt_id y).sub_const x)
    exact hd.congr_deriv (by ring)
  have b1 : HasDerivAt (fun t => combHSecond (x + t)) (combHThird (x + y)) y := by
    have hd := (hasDerivAt_combHSecond hs).comp y ((hasDerivAt_id y).const_add x)
    exact hd.congr_deriv (by ring)
  have b2 : HasDerivAt (fun t => combHSecond (t - x)) (combHThird (y - x)) y := by
    have hd := (hasDerivAt_combHSecond hd).comp y ((hasDerivAt_id y).sub_const x)
    exact hd.congr_deriv (by ring)
  constructor
  · exact a1.sub a2
  · exact b1.sub b2

/-- Size of the `y`-derivatives of `∂_x realLogT` for `y > x > 0`. -/
lemma realLogTx_bounds : ∃ C : ℝ, 0 < C ∧ ∀ {x y : ℝ}, 0 < x → x < y →
    |realLogTxy x y| ≤ C / (y - x) ^ 2 + C / (x + y) ^ 2 ∧
      |realLogTxyy x y| ≤ 60 / (y - x) ^ 3 + 60 / (x + y) ^ 3 := by
  obtain ⟨C, hC, h1, -⟩ := combH_bounds
  refine ⟨C, hC, fun {x y} hx hxy => ?_⟩
  have hs : 0 < x + y := by linarith
  have hd : 0 < y - x := sub_pos.mpr hxy
  constructor
  · have := add_le_add (h1 _ hs).2.2.2.2 (h1 _ hd).2.2.2.2
    exact (abs_sub _ _).trans (by linarith)
  · have := add_le_add (combHThird_bound hs) (combHThird_bound hd)
    exact (abs_sub _ _).trans (by linarith)

/-! ### Far cells for a general kernel -/

/-- The midpoint defect of the cell `k` for `F ∘ s`. -/
noncomputable def cellRK (F s : ℝ → ℝ) (k : ℝ) : ℝ :=
  F (s k) - ∫ t in (k - 1 / 2)..(k + 1 / 2), F (s t)

/-- **Far cells for a general kernel.**  See the module docstring. -/
theorem far_cell_sum {s s1 s2 s3 : ℝ → ℝ} {C0 B A1 A2 a0 : ℝ} (hs : ScaleHyp s s1 s2 s3 C0)
    (ht : TailHyp s s1 B) {F F1 F2 : ℝ → ℝ} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (ha0 : 1 ≤ a0)
    (hF : ∀ t : ℝ, a0 ≤ t → HasDerivAt F (F1 (s t)) (s t) ∧ HasDerivAt F1 (F2 (s t)) (s t))
    (h1 : ∀ t : ℝ, a0 ≤ t → |F1 (s t)| ≤ A1 / (s t - xiStar))
    (h2 : ∀ t : ℝ, a0 ≤ t → |F2 (s t)| ≤ A2 / (s t - xiStar) ^ 2)
    (k0 : ℕ) (hk0 : 2 ≤ k0) (hka : a0 + 1 / 2 ≤ k0) :
    (∀ m : ℕ, |cellRK F s ((k0 : ℝ) + m)| ≤ (A2 * B ^ 2 + A1 * C0 * B) / 6 * (1 / (((k0 : ℝ) + m) ^ 2))) ∧
    Summable (fun m : ℕ => cellRK F s ((k0 : ℝ) + m)) ∧
      |∑' m : ℕ, cellRK F s ((k0 : ℝ) + m)| ≤ (A2 * B ^ 2 + A1 * C0 * B) / (6 * ((k0 : ℝ) - 1)) := by
  have hB : 0 ≤ B := by
    have h1' := hs.pos 1 le_rfl
    have h2' := ht.up 1 le_rfl
    have h3' := ht.gt 1 le_rfl
    by_contra hneg
    push Not at hneg
    have : B * (s 1 - xiStar) / 1 < 0 := by rw [div_one]; exact mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  set K : ℝ := A2 * B ^ 2 + A1 * C0 * B with hKdef
  have hK0 : 0 ≤ K := by have := hs.c0; rw [hKdef]; positivity
  -- pointwise bound of the second derivative
  have hg2 : ∀ t : ℝ, a0 ≤ t → |F2 (s t) * s1 t ^ 2 + F1 (s t) * s2 t| ≤ K / t ^ 2 := by
    intro t hat
    have ht1 : 1 ≤ t := ha0.trans hat
    have ht0 : 0 < t := by linarith
    set w : ℝ := s t - xiStar with hw
    have hw0 : 0 < w := by rw [hw]; linarith [ht.gt t ht1]
    have hσ := hs.pos t ht1
    have hσB : s1 t ≤ B * w / t := ht.up t ht1
    have hs2 : |s2 t| ≤ C0 * B * w / t ^ 2 := by
      refine (hs.b2 t ht1).trans ?_
      calc C0 * s1 t / t ≤ C0 * (B * w / t) / t :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hσB hs.c0) ht0.le
        _ = C0 * B * w / t ^ 2 := by field_simp
    have hσ2 : s1 t ^ 2 ≤ (B * w / t) ^ 2 := pow_le_pow_left₀ hσ.le hσB 2
    have e1 : |F2 (s t) * s1 t ^ 2| ≤ A2 * B ^ 2 / t ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (s1 t))]
      calc |F2 (s t)| * s1 t ^ 2 ≤ (A2 / w ^ 2) * (B * w / t) ^ 2 :=
            mul_le_mul (h2 t hat) hσ2 (sq_nonneg _) (by positivity)
        _ = A2 * B ^ 2 / t ^ 2 := by field_simp
    have e2 : |F1 (s t) * s2 t| ≤ A1 * C0 * B / t ^ 2 := by
      rw [abs_mul]
      calc |F1 (s t)| * |s2 t| ≤ (A1 / w) * (C0 * B * w / t ^ 2) :=
            mul_le_mul (h1 t hat) hs2 (abs_nonneg _) (by positivity)
        _ = A1 * C0 * B / t ^ 2 := by field_simp
    refine (abs_add_le _ _).trans ?_
    have : K / t ^ 2 = A2 * B ^ 2 / t ^ 2 + A1 * C0 * B / t ^ 2 := by rw [hKdef]; ring
    rw [this]; linarith
  -- one cell
  have hcell : ∀ m : ℕ, |cellRK F s ((k0 : ℝ) + m)| ≤ K / 6 * (1 / (((k0 : ℝ) + m) ^ 2)) := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hk0r : (2 : ℝ) ≤ k0 := by exact_mod_cast hk0
    set k : ℝ := (k0 : ℝ) + m with hk
    have hk2 : 2 ≤ k := by linarith
    have hcm : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), a0 ≤ t ∧ 3 * k / 4 ≤ t := fun t htm =>
      ⟨by linarith [htm.1], by linarith [htm.1]⟩
    have hderiv : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2),
        HasDerivAt (fun t => F (s t)) (F1 (s t) * s1 t) t ∧
          HasDerivAt (fun t => F1 (s t) * s1 t) (F2 (s t) * s1 t ^ 2 + F1 (s t) * s2 t) t := by
      intro t htm
      have hat := (hcm t htm).1
      have ht1 : 1 ≤ t := ha0.trans hat
      obtain ⟨d1, d2⟩ := hF t hat
      refine ⟨d1.comp t (hs.d0 t ht1), ?_⟩
      have := (d2.comp t (hs.d0 t ht1)).mul (hs.d1 t ht1)
      exact this.congr_deriv (by simp only [Function.comp_apply]; ring)
    have hB' : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2),
        |F2 (s t) * s1 t ^ 2 + F1 (s t) * s2 t| ≤ 16 / 9 * K / k ^ 2 := by
      intro t htm
      obtain ⟨hat, h34⟩ := hcm t htm
      refine (hg2 t hat).trans ?_
      have hk0' : 0 < k := by linarith
      have : K / t ^ 2 ≤ K / (3 * k / 4) ^ 2 := by
        rw [div_eq_mul_one_div K, div_eq_mul_one_div K]
        exact mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h34 2)) hK0
      refine this.trans (le_of_eq ?_)
      field_simp; ring
    have hmr := FormalResearch.Asymptotics.midpoint_remainder (c := k) (f := fun t => F (s t))
      (f1 := fun t => F1 (s t) * s1 t) (f2 := fun t => F2 (s t) * s1 t ^ 2 + F1 (s t) * s2 t)
      (fun t htm => (hderiv t htm).1) (fun t htm => (hderiv t htm).2) hB'
    unfold cellRK
    have hq : 0 ≤ K / k ^ 2 := by positivity
    calc _ ≤ (16 / 9 * K / k ^ 2) / 12 := hmr
      _ = 4 / 27 * (K / k ^ 2) := by field_simp; ring
      _ ≤ K / 6 * (1 / k ^ 2) := by
          have e : K / 6 * (1 / k ^ 2) = 1 / 6 * (K / k ^ 2) := by field_simp
          rw [e]; nlinarith
  have hsum : Summable (fun m : ℕ => K / 6 * (1 / (((k0 : ℝ) + m) ^ 2))) := by
    have h1 : Summable (fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ) ^ 2)) := by
      have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      exact (summable_nat_add_iff 1).mpr this
    refine (h1.mul_left (K / 6)).of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    have hk1 : (1 : ℝ) ≤ k0 := by exact_mod_cast (by omega : 1 ≤ k0)
    have : (((m + 1 : ℕ) : ℝ)) ≤ (k0 : ℝ) + m := by push_cast; linarith
    have h2 : 1 / (((k0 : ℝ) + m) ^ 2) ≤ 1 / (((m + 1 : ℕ) : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) this 2)
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsm : Summable (fun m : ℕ => cellRK F s ((k0 : ℝ) + m)) :=
    Summable.of_norm_bounded hsum (fun m => by rw [Real.norm_eq_abs]; exact hcell m)
  refine ⟨hcell, hsm, ?_⟩
  have hk1 : (1 : ℝ) < k0 := by exact_mod_cast (by omega : 1 < k0)
  calc |∑' m : ℕ, cellRK F s ((k0 : ℝ) + m)| = ‖∑' m : ℕ, cellRK F s ((k0 : ℝ) + m)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' m : ℕ, K / 6 * (1 / (((k0 : ℝ) + m) ^ 2)) :=
        tsum_of_norm_bounded hsum.hasSum (fun m => by rw [Real.norm_eq_abs]; exact hcell m)
    _ ≤ K / 6 * (1 / ((k0 : ℝ) - 1)) := by
        rw [tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (Real.tsum_le_of_sum_range_le (fun m => by positivity) (fun M => sum_inv_sq_le k0 hk0 M))
    _ = K / (6 * ((k0 : ℝ) - 1)) := by field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.far_cell_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms far_cell_sum

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
