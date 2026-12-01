module

public import FormalResearch.ModularBootstrap.Upper.Holes.Peano
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5CombAlg

/-! The midpoint estimate on the Airy index interval, with the two end half-cells. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMidpoint

open FormalResearch.ModularBootstrap.Upper.Holes

/-- Second symmetric difference bound from a bounded second derivative (no continuity of `f''`). -/
lemma sym_diff_le {f f' f'' : ℝ → ℝ} {k M : ℝ}
    (hf : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), HasDerivAt f' (f'' t) t)
    (hb : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), |f'' t| ≤ M) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    |f (k + s) + f (k - s) - 2 * f k| ≤ M * s ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb k ⟨by linarith, by linarith⟩)
  have hmem : ∀ u ∈ Icc (0 : ℝ) (1 / 2), k + u ∈ Icc (k - 1 / 2) (k + 1 / 2) ∧
      k - u ∈ Icc (k - 1 / 2) (k + 1 / 2) := fun u hu =>
    ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩
  -- derivative of `φ_± u = f(k+u) + f(k-u) - 2 f k ∓ M u²`
  have hd : ∀ u ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt (fun u => f (k + u) + f (k - u) - 2 * f k)
      (f' (k + u) - f' (k - u)) u := by
    intro u hu
    have h1 : HasDerivAt (fun u => f (k + u)) (f' (k + u)) u := by
      exact HasDerivAt.comp_const_add k u (hf (k + u) (hmem u hu).1)
    have h2 : HasDerivAt (fun u => f (k - u)) (-f' (k - u)) u := by
      exact HasDerivAt.comp_const_sub k u (hf (k - u) (hmem u hu).2)
    simpa [sub_eq_add_neg] using (h1.add h2).sub_const (2 * f k)
  have hlip : ∀ u ∈ Icc (0 : ℝ) (1 / 2), |f' (k + u) - f' (k - u)| ≤ M * (2 * u) := by
    intro u hu
    have := (convex_Icc (k - 1 / 2) (k + 1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f') (f' := f'') (C := M) (fun t ht => (hf' t ht).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht) (hmem u hu).2 (hmem u hu).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [abs_of_nonneg (by linarith [hu.1] : (0 : ℝ) ≤ k + u - (k - u))]; ring
  have hcont : ContinuousOn (fun u => f (k + u) + f (k - u) - 2 * f k) (Icc 0 (1 / 2)) :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hpt : ∀ u ∈ Icc (0 : ℝ) (1 / 2), (fun u => f (k + u) + f (k - u) - 2 * f k) u ≤ M * u ^ 2 := by
    have hanti : AntitoneOn (fun u => f (k + u) + f (k - u) - 2 * f k - M * u ^ 2) (Icc 0 (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hcont.sub (by fun_prop)) ?_ ?_
      · intro u hu
        rw [interior_Icc] at hu
        exact ((hd u ⟨hu.1.le, hu.2.le⟩).sub ((hasDerivAt_pow 2 u).const_mul M)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have h := ((hd u ⟨hu.1.le, hu.2.le⟩).sub ((hasDerivAt_pow 2 u).const_mul M))
        have h2 : HasDerivAt (fun u => f (k + u) + f (k - u) - 2 * f k - M * u ^ 2)
            (f' (k + u) - f' (k - u) - M * (2 * u)) u := by
          convert h using 1; simp
        rw [h2.deriv]
        have := (abs_le.mp (hlip u ⟨hu.1.le, hu.2.le⟩)).2
        nlinarith only [this]
    intro u hu
    have := hanti ⟨le_rfl, by norm_num⟩ hu hu.1
    simp only [add_zero, sub_zero] at this
    show f (k + u) + f (k - u) - 2 * f k ≤ M * u ^ 2
    nlinarith only [this]
  have hmono : MonotoneOn (fun u => f (k + u) + f (k - u) - 2 * f k + M * u ^ 2) (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcont.add (by fun_prop)) ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact ((hd u ⟨hu.1.le, hu.2.le⟩).add ((hasDerivAt_pow 2 u).const_mul M)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have h := ((hd u ⟨hu.1.le, hu.2.le⟩).add ((hasDerivAt_pow 2 u).const_mul M))
      have h2 : HasDerivAt (fun u => f (k + u) + f (k - u) - 2 * f k + M * u ^ 2)
          (f' (k + u) - f' (k - u) + M * (2 * u)) u := by
        convert h using 1; simp
      rw [h2.deriv]
      have := (abs_le.mp (hlip u ⟨hu.1.le, hu.2.le⟩)).1
      nlinarith only [this]
  have hlo := hmono ⟨le_rfl, by norm_num⟩ ⟨hs0, hs⟩ hs0
  simp only [add_zero, sub_zero] at hlo
  have hup : f (k + s) + f (k - s) - 2 * f k ≤ M * s ^ 2 := hpt s ⟨hs0, hs⟩
  refine abs_le.mpr ⟨by nlinarith only [hlo], hup⟩

/-- **Midpoint cell bound without continuity of `f''`**: `|f k - ∫_{k-1/2}^{k+1/2} f| ≤ M/24`. -/
lemma midpoint_cell {f f' f'' : ℝ → ℝ} {k M : ℝ}
    (hf : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), HasDerivAt f' (f'' t) t)
    (hb : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), |f'' t| ≤ M) :
    |f k - ∫ t in (k - 1 / 2)..(k + 1 / 2), f t| ≤ M / 24 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb k ⟨by linarith, by linarith⟩)
  have hc : ContinuousOn f (Icc (k - 1 / 2) (k + 1 / 2)) := fun t ht =>
    (hf t ht).continuousAt.continuousWithinAt
  have hi1 : IntervalIntegrable f volume (k - 1 / 2) k :=
    (hc.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hi2 : IntervalIntegrable f volume k (k + 1 / 2) :=
    (hc.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hsplit : ∫ t in (k - 1 / 2)..(k + 1 / 2), f t =
      (∫ t in (k - 1 / 2)..k, f t) + ∫ t in k..(k + 1 / 2), f t :=
    (integral_add_adjacent_intervals hi1 hi2).symm
  have hr : ∫ t in (k - 1 / 2)..k, f t = ∫ s in (0 : ℝ)..(1 / 2), f (k - s) := by
    have := intervalIntegral.integral_comp_sub_left (fun t => f t) (a := 0) (b := 1 / 2) k
    rw [this, sub_zero]
  have hl : ∫ t in k..(k + 1 / 2), f t = ∫ s in (0 : ℝ)..(1 / 2), f (k + s) := by
    have := intervalIntegral.integral_comp_add_left (fun t => f t) (a := 0) (b := 1 / 2) k
    rw [this, add_zero]
  have hcs : ContinuousOn (fun s => f (k + s) + f (k - s) - 2 * f k) (Icc 0 (1 / 2)) := by
    have h1 : ContinuousOn (fun s => f (k + s)) (Icc 0 (1 / 2)) :=
      hc.comp (by fun_prop) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have h2 : ContinuousOn (fun s => f (k - s)) (Icc 0 (1 / 2)) :=
      hc.comp (by fun_prop) (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    exact (h1.add h2).sub continuousOn_const
  have hI : IntervalIntegrable (fun s => f (k + s) + f (k - s) - 2 * f k) volume 0 (1 / 2) :=
    hcs.intervalIntegrable_of_Icc (by norm_num)
  have hI1 : IntervalIntegrable (fun s => f (k + s)) volume 0 (1 / 2) :=
    (hc.comp (by fun_prop) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) :
      ContinuousOn (fun s => f (k + s)) (Icc 0 (1 / 2))).intervalIntegrable_of_Icc (by norm_num)
  have hI2 : IntervalIntegrable (fun s => f (k - s)) volume 0 (1 / 2) :=
    (hc.comp (by fun_prop) (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩) :
      ContinuousOn (fun s => f (k - s)) (Icc 0 (1 / 2))).intervalIntegrable_of_Icc (by norm_num)
  have hkey : (∫ t in (k - 1 / 2)..(k + 1 / 2), f t) - f k =
      ∫ s in (0 : ℝ)..(1 / 2), (f (k + s) + f (k - s) - 2 * f k) := by
    rw [intervalIntegral.integral_sub (hI1.add hI2) intervalIntegrable_const,
      intervalIntegral.integral_add hI1 hI2, hsplit, hr, hl]
    simp
    ring
  have hbd : ∀ s ∈ Icc (0 : ℝ) (1 / 2), |f (k + s) + f (k - s) - 2 * f k| ≤ M * s ^ 2 :=
    fun s hs => sym_diff_le hf hf' hb hs.1 hs.2
  have hint : |∫ s in (0 : ℝ)..(1 / 2), (f (k + s) + f (k - s) - 2 * f k)| ≤ M / 24 := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    have h2 : ∫ s in (0 : ℝ)..(1 / 2), M * s ^ 2 = M / 24 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
    rw [← h2]
    exact intervalIntegral.integral_mono_on (by norm_num) hI.abs
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _) hbd
  rw [← hkey] at hint
  rwa [abs_sub_comm] at hint

/-- An inverse-square curvature bound gives a midpoint error independent of
the number of cells. Only cells contained in the integration interval use a
second derivative. -/
theorem window_midpoint_sum {N : ℕ} {B : ℝ} {f f' f'' : ℝ → ℝ} (hN : 2 ≤ N) (hB : 0 ≤ B)
    (hf : ∀ t ∈ Icc 1 (N : ℝ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc 1 (N : ℝ), HasDerivAt f' (f'' t) t)
    (hb : ∀ t ∈ Icc 1 (N : ℝ), |f t| ≤ B ∧ |f'' t| ≤ B / t ^ 2) :
    |(∑ n ∈ Finset.Icc 2 N, f n) - ∫ t in (1 : ℝ)..(N : ℝ), f t| ≤ 3 * B := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hcont : ContinuousOn f (Icc 1 (N : ℝ)) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hcells (n : ℕ) (hn : n ∈ Finset.Ico 2 N) :
      Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) ⊆ Icc 1 (N : ℝ) := by
    obtain ⟨hn2, hnN⟩ := Finset.mem_Ico.mp hn
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hnN)
    rw [Nat.cast_add, Nat.cast_one] at hn1
    exact Icc_subset_Icc (by linarith only [hn2r]) (by linarith only [hn1])
  have hcub (n : ℕ) (hn : n ∈ Finset.Ico 2 N) :
      |f n - ∫ t in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), f t| ≤
        B / 6 * (1 / (n : ℝ) ^ 2) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    have hn0 : 0 < (n : ℝ) := by linarith only [hn2]
    have hbound : ∀ t ∈ Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2), |f'' t| ≤ 4 * B / (n : ℝ) ^ 2 := by
      intro t ht
      have ht0 : 0 < t := by linarith only [hn2, ht.1]
      have ht1 : (n : ℝ) / 2 ≤ t := by linarith only [hn2, ht.1]
      have ht2 := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) / 2) ht1 2
      calc
        _ ≤ B / t ^ 2 := (hb t (hcells n hn ht)).2
        _ ≤ B / ((n : ℝ) / 2) ^ 2 := div_le_div_of_nonneg_left hB (by positivity) ht2
        _ = _ := by ring
    have hcell := midpoint_cell (fun t ht => hf t (hcells n hn ht)) (fun t ht => hf' t (hcells n hn ht)) hbound
    refine hcell.trans (le_of_eq ?_)
    ring
  have hsi (a b : ℝ) (hab : a ≤ b) (h1 : 1 ≤ a) (h2 : b ≤ (N : ℝ)) : IntervalIntegrable f volume a b :=
    (hcont.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc h1 h2)).intervalIntegrable
  let edges (n : ℕ) := (n : ℝ) - 1 / 2
  have hsInt := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (f := f) (μ := volume) (a := edges) hN (fun n hn => by
      have e : edges (n + 1) = (n : ℝ) + 1 / 2 := by simp only [edges, Nat.cast_add, Nat.cast_one]; ring
      rw [e]
      refine (hcont.mono ?_).intervalIntegrable
      rw [uIcc_of_le (by dsimp only [edges]; linarith)]
      exact hcells n (Finset.mem_Ico.mpr hn))
  simp only [edges, Nat.cast_add, Nat.cast_one] at hsInt
  simp_rw [show ∀ n : ℕ, (n : ℝ) + 1 - 1 / 2 = (n : ℝ) + 1 / 2 by intro; ring] at hsInt
  norm_num at hsInt
  have hsum : |(∑ n ∈ Finset.Ico 2 N, f n) -
      ∫ t in (3 / 2 : ℝ)..((N : ℝ) - 1 / 2), f t| ≤ B / 3 := by
    rw [← hsInt, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ Finset.Ico 2 N, |f n - ∫ t in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), f t| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico 2 N, B / 6 * (1 / (n : ℝ) ^ 2) := Finset.sum_le_sum hcub
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have hsub : Finset.Ico 2 N ⊆ Finset.Icc 1 N := fun n hn =>
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hn).1; omega, (Finset.mem_Ico.mp hn).2.le⟩
        have hpow := (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun n _ _ => by positivity : ∀ n ∈ Finset.Icc 1 N, n ∉ Finset.Ico 2 N →
            0 ≤ 1 / (n : ℝ) ^ 2)).trans (UpperE8.sum_inv_sq_le_two N)
        exact (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ B / 6)).trans_eq (by ring)
  have hend (a b : ℝ) (hab : a ≤ b) (h1 : 1 ≤ a) (h2 : b ≤ (N : ℝ)) :
      |∫ t in a..b, f t| ≤ B * (b - a) := by
    rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs]
      exact (hb t ⟨h1.trans ht.1.le, ht.2.trans h2⟩).1
  have hlo := hend 1 (3 / 2) (by norm_num) le_rfl (by linarith only [hNr])
  have hhi := hend ((N : ℝ) - 1 / 2) (N : ℝ) (by linarith) (by linarith only [hNr]) le_rfl
  have hmid : (3 / 2 : ℝ) ≤ (N : ℝ) - 1 / 2 := by linarith only [hNr]
  have he := integral_add_adjacent_intervals (hsi 1 (3 / 2) (by norm_num) le_rfl (by linarith only [hNr]))
    (hsi (3 / 2) ((N : ℝ) - 1 / 2) hmid (by norm_num) (by linarith))
  have he' := integral_add_adjacent_intervals (hsi 1 ((N : ℝ) - 1 / 2)
    (by linarith only [hNr]) le_rfl (by linarith))
    (hsi ((N : ℝ) - 1 / 2) (N : ℝ) (by linarith) (by linarith only [hNr]) le_rfl)
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hN, ← he', ← he]
  have hNval := (hb (N : ℝ) ⟨by linarith only [hNr], le_rfl⟩).1
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hB, (abs_le.mp hsum).1, (abs_le.mp hNval).1, (abs_le.mp hlo).2, (abs_le.mp hhi).2]
  · linarith only [hB, (abs_le.mp hsum).2, (abs_le.mp hNval).2, (abs_le.mp hlo).1, (abs_le.mp hhi).1]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMidpoint.window_midpoint_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_midpoint_sum

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMidpoint
