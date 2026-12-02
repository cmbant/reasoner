module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZDensity

/-!
# SPIN-Z Part A: `isl:eq-F11` and summability of the `c`-sum

Paper II, `spinning_integer_poincare.tex`, `isl:F1`(2).  From `norm_rhoC_le` (four terms, `|S| <= c`,
`eq:F-common`) and `sum_{c >= 2} c^{-2} = pi^2/6 - 1`:

* `summable_norm_rhoC`: `sum_c |rho^{(8,N,M,c)}|` converges for `E > |J|` (so `rhoTot`, the density
  `rho^{(8,N,M)} = sum_{c >= 1} rho^{(8,N,M,c)}` of `isl:F1`(1), is the sum of an absolutely convergent
  series);
* `rhoC_tail_two_le` (**`isl:eq-F11`**): `sum_{c >= 2} |rho^{(c)}| <= 64 pi^2 M (pi^2/6 - 1) E
  e^{Z/2}/sqrt(E^2 - J^2)` (the paper has `M = 1`).  The tail is indexed by `n = c - 2`.
-/

@[expose] public section

open Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The `c`-sum `rho^{(8,N,M)} = sum_{c >= 1} rho^{(8,N,M,c)}`. -/
noncomputable def rhoTot (a : ℝ) (N M : ℕ) (j : ℕ) (b : ℂ) (E : ℝ) (J : ℤ) : ℂ :=
  ∑' n : ℕ, rhoC a N M n.succPNat j b E J

lemma summable_inv_sq_shift (k : ℕ) : Summable (fun n : ℕ => 1 / ((n : ℝ) + k) ^ 2) := by
  have := (summable_nat_add_iff k).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this

/-- `sum_{n >= 0} (n + 2)^{-2} = pi^2/6 - 1`. -/
lemma hasSum_inv_sq_shift_two : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (π ^ 2 / 6 - 1) := by
  have h := hasSum_zeta_two
  have h2 := (hasSum_nat_add_iff' 2).mpr h
  simpa [Finset.sum_range_succ, add_comm] using h2

/-- Term bound: `|rho^{(c)}| <= 64 pi^2 M E e^{Z/2}/(c^2 sqrt(E^2-J^2))` for `c >= 2`. -/
lemma norm_rhoC_le_two {a : ℝ} (ha : 0 < a) (N M : ℕ) (c : ℕ+) (hc2 : 2 ≤ (c : ℕ)) (j : ℕ)
    (b : ℂ) {E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    ‖rhoC a N M c j b E J‖ ≤
      64 * π ^ 2 * M * E * Real.exp (zExp a b E J / 2) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) *
        (1 / ((c : ℕ) : ℝ) ^ 2) := by
  have hE : 0 ≤ E := (abs_nonneg _).trans hEJ
  have hc : (0 : ℝ) < (c : ℕ) := by exact_mod_cast c.pos
  have hc2' : (2 : ℝ) ≤ (c : ℕ) := by exact_mod_cast hc2
  refine (norm_rhoC_le ha N M c j b hEJ).trans ?_
  have hZ := zExp_nonneg a b (E := E) (J := J)
  have hexp : Real.exp (zExp a b E J / (c : ℝ)) ≤ Real.exp (zExp a b E J / 2) := by
    refine Real.exp_le_exp.mpr ?_
    exact div_le_div_of_nonneg_left hZ (by norm_num) hc2'
  have hmin : min 2 (8 * π ^ 2 * M * E / (c : ℝ) ^ 2) ≤ 8 * π ^ 2 * M * E / (c : ℝ) ^ 2 :=
    min_le_right _ _
  have hr := Real.sqrt_nonneg (E ^ 2 - (J : ℝ) ^ 2)
  have hX : 0 ≤ 8 * π ^ 2 * M * E / (c : ℝ) ^ 2 := by positivity
  calc 8 * (min 2 (8 * π ^ 2 * M * E / (c : ℝ) ^ 2) * Real.exp (zExp a b E J / (c : ℝ))) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)
      ≤ 8 * ((8 * π ^ 2 * M * E / (c : ℝ) ^ 2) * Real.exp (zExp a b E J / 2)) /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
        gcongr
    _ = _ := by ring

/-- Absolute convergence of the `c`-sum, with the bound by `1/c^2`. -/
theorem summable_norm_rhoC {a : ℝ} (ha : 0 < a) (N M : ℕ) (j : ℕ) (b : ℂ) {E : ℝ} {J : ℤ}
    (hEJ : |(J : ℝ)| ≤ E) :
    Summable (fun n : ℕ => ‖rhoC a N M n.succPNat j b E J‖) := by
  have hE : 0 ≤ E := (abs_nonneg _).trans hEJ
  have hZ := zExp_nonneg a b (E := E) (J := J)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_inv_sq_shift 1).mul_left
      (8 * (8 * π ^ 2 * M * E * Real.exp (zExp a b E J) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))))
  refine (norm_rhoC_le ha N M n.succPNat j b hEJ).trans ?_
  have hc : ((n.succPNat : ℕ) : ℝ) = (n : ℝ) + 1 := by simp
  have hc1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hexp : Real.exp (zExp a b E J / ((n.succPNat : ℕ) : ℝ)) ≤ Real.exp (zExp a b E J) := by
    refine Real.exp_le_exp.mpr ?_
    rw [hc]
    exact div_le_self hZ hc1
  have hmin : min 2 (8 * π ^ 2 * M * E / ((n.succPNat : ℕ) : ℝ) ^ 2)
      ≤ 8 * π ^ 2 * M * E / ((n.succPNat : ℕ) : ℝ) ^ 2 := min_le_right _ _
  have hr := Real.sqrt_nonneg (E ^ 2 - (J : ℝ) ^ 2)
  have hX : 0 ≤ 8 * π ^ 2 * M * E / ((n.succPNat : ℕ) : ℝ) ^ 2 := by positivity
  have e : (8 * π ^ 2 * M * E / ((n.succPNat : ℕ) : ℝ) ^ 2) = (8 * π ^ 2 * M * E) * (1 / ((n : ℝ) + 1) ^ 2) := by
    rw [hc]; ring
  calc 8 * (min 2 (8 * π ^ 2 * M * E / ((n.succPNat : ℕ) : ℝ) ^ 2)
        * Real.exp (zExp a b E J / ((n.succPNat : ℕ) : ℝ))) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)
      ≤ 8 * ((8 * π ^ 2 * M * E / ((n.succPNat : ℕ) : ℝ) ^ 2) * Real.exp (zExp a b E J)) /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by gcongr
    _ = _ := by
        rw [e]
        have : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
        simp only [this]
        ring

/-- **`isl:eq-F11`**: `sum_{c >= 2} |rho^{(8,N,M,c)}| <= 64 pi^2 M (pi^2/6 - 1) E e^{Z/2}/sqrt(E^2-J^2)`
(`n = c - 2`; the paper has `M = 1`). -/
theorem rhoC_tail_two_le {a : ℝ} (ha : 0 < a) (N M : ℕ) (j : ℕ) (b : ℂ) {E : ℝ} {J : ℤ}
    (hEJ : |(J : ℝ)| ≤ E) :
    Summable (fun n : ℕ => ‖rhoC a N M (n + 1).succPNat j b E J‖) ∧
      ∑' n : ℕ, ‖rhoC a N M (n + 1).succPNat j b E J‖ ≤
        64 * π ^ 2 * M * (π ^ 2 / 6 - 1) * E * Real.exp (zExp a b E J / 2) /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  set K := 64 * π ^ 2 * M * E * Real.exp (zExp a b E J / 2) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)
    with hK
  have hterm : ∀ n : ℕ, ‖rhoC a N M (n + 1).succPNat j b E J‖ ≤ K * (1 / ((n : ℝ) + 2) ^ 2) := by
    intro n
    have := norm_rhoC_le_two ha N M (n + 1).succPNat (by simp) j b hEJ
    have hc : (((n + 1).succPNat : ℕ) : ℝ) = (n : ℝ) + 2 := by simp; ring
    rw [hc] at this
    exact this
  have hsum : Summable (fun n : ℕ => K * (1 / ((n : ℝ) + 2) ^ 2)) :=
    hasSum_inv_sq_shift_two.summable.mul_left K
  have hs : Summable (fun n : ℕ => ‖rhoC a N M (n + 1).succPNat j b E J‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  refine ⟨hs, ?_⟩
  calc ∑' n : ℕ, ‖rhoC a N M (n + 1).succPNat j b E J‖ ≤ ∑' n : ℕ, K * (1 / ((n : ℝ) + 2) ^ 2) :=
        hs.tsum_le_tsum hterm hsum
    _ = K * (π ^ 2 / 6 - 1) := by rw [tsum_mul_left, hasSum_inv_sq_shift_two.tsum_eq]
    _ = _ := by rw [hK]; ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhoC_tail_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhoC_tail_two_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.summable_norm_rhoC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.summable_norm_rhoC

end FormalResearch.ModularBootstrap.Spin.SpinZ
