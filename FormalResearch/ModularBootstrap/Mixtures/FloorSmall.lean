module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# PM-S0 sufficiency, small-charge range (`positive_mixtures.tex` Proposition PM-S0, `pmix:floor-criterion`)

Generic real analysis for a finite atomic family `λ = ∑_i c_i δ_{r_i}` with shifts `r_i ∈ [0, R]`:

* `mom c r j = ∑ c_i r_i^j` (moments), `U c r a k = ∑ c_i (1 - r_i/a)^k`, `Bn m a k = binom(k,m) a^{-m}`.
* `U_sub_main`: if `mom c r j = 0` for `j < m` and `b = (-1)^m mom c r m`, then for every `a > 0`, `k`
  `|U - b Bn| ≤ TV R^m (e^{kR/a} - 1) Bn` (the binomial bound
  `binom(k,m+h)/binom(k,m) ≤ k^h/h!`; `U = 0` for `k < m`).
* `exists_small`: for `b > 0` there is `δ > 0` with `(b/2) Bn ≤ U ≤ (3b/2) Bn` whenever `k ≤ δ a`.

All statements are proved; atomic scope.
-/

@[expose] public section

open Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures.FloorCriterion

variable {ι : Type*} [Fintype ι]

/-- Moments `∑ c_i r_i^j` of an atomic shift measure. -/
noncomputable def mom (c r : ι → ℝ) (j : ℕ) : ℝ := ∑ i, c i * r i ^ j

/-- Total variation `∑ |c_i|`. -/
noncomputable def tvOf (c : ι → ℝ) : ℝ := ∑ i, |c i|

/-- `U_{a,k} = ∑ c_i (1 - r_i/a)^k`. -/
noncomputable def U (c r : ι → ℝ) (a : ℝ) (k : ℕ) : ℝ := ∑ i, c i * (1 - r i / a) ^ k

/-- `Bn m a k = binom(k, m) / a^m`. -/
noncomputable def Bn (m : ℕ) (a : ℝ) (k : ℕ) : ℝ := (k.choose m : ℝ) / a ^ m

lemma tvOf_nonneg (c : ι → ℝ) : 0 ≤ tvOf c := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma Bn_nonneg (m : ℕ) {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 ≤ Bn m a k := by
  unfold Bn; positivity

lemma abs_mom_le {c r : ι → ℝ} {R : ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ R) (j : ℕ) :
    |mom c r j| ≤ tvOf c * R ^ j := by
  unfold mom tvOf
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg (hr i).1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr i).1 (hr i).2 j) (abs_nonneg _)

lemma U_expand (c r : ι → ℝ) (a : ℝ) (k : ℕ) :
    U c r a k = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (-1 / a) ^ j * mom c r j := by
  unfold U mom
  have h1 : ∀ i, c i * (1 - r i / a) ^ k =
      ∑ j ∈ range (k + 1), c i * r i ^ j * ((k.choose j : ℝ) * (-1 / a) ^ j) := by
    intro i
    have : (1 - r i / a) = (-(r i / a)) + 1 := by ring
    rw [this, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (-(r i / a)) ^ j = r i ^ j * (-1 / a) ^ j := by
      rw [neg_pow, div_pow, div_pow, neg_pow 1]
      simp only [one_pow]; ring
    rw [this, one_pow]; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]; ring

/-- `binom(k, m+h) h! ≤ binom(k, m) k^h`. -/
lemma choose_mul_factorial_le (k m h : ℕ) :
    k.choose (m + h) * h.factorial ≤ k.choose m * k ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have h1 := Nat.choose_succ_right_eq k (m + h)
    have h2 : k.choose (m + (h + 1)) * (h + 1) ≤ k.choose (m + h) * k := by
      have : k.choose (m + (h + 1)) * (h + 1) ≤ k.choose (m + (h + 1)) * (m + h + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : k.choose (m + (h + 1)) * (m + h + 1) = k.choose (m + h) * (k - (m + h)) := by
        have e : m + (h + 1) = m + h + 1 := by omega
        rw [e]; exact h1
      calc k.choose (m + (h + 1)) * (h + 1) ≤ k.choose (m + (h + 1)) * (m + h + 1) := this
        _ = k.choose (m + h) * (k - (m + h)) := h3
        _ ≤ k.choose (m + h) * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    calc k.choose (m + (h + 1)) * (h + 1).factorial
        = (k.choose (m + (h + 1)) * (h + 1)) * h.factorial := by
          rw [Nat.factorial_succ]; ring
      _ ≤ (k.choose (m + h) * k) * h.factorial := Nat.mul_le_mul_right _ h2
      _ = (k.choose (m + h) * h.factorial) * k := by ring
      _ ≤ (k.choose m * k ^ h) * k := Nat.mul_le_mul_right _ ih
      _ = k.choose m * k ^ (h + 1) := by ring

lemma choose_real_le (k m h : ℕ) :
    (k.choose (m + h) : ℝ) ≤ k.choose m * (k : ℝ) ^ h / h.factorial := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast choose_mul_factorial_le k m h

lemma sum_exp_tail_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ h ∈ range n, x ^ (h + 1) / ((h + 1).factorial : ℝ) ≤ Real.exp x - 1 := by
  have := Real.sum_le_exp_of_nonneg hx (n + 1)
  rw [Finset.sum_range_succ'] at this
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at this
  linarith

/-- **Binomial expansion bound** (PM-S0, small `k/a`): if the first `m` moments vanish then
`|U_{a,k} - b Bn| ≤ TV R^m (e^{kR/a} - 1) Bn`, `b = (-1)^m mom_m`; `U = 0` for `k < m`. -/
theorem U_sub_main {c r : ι → ℝ} {R : ℝ} (hR : 0 ≤ R) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ R) {m : ℕ}
    (hm : ∀ j < m, mom c r j = 0) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    |U c r a k - (-1) ^ m * mom c r m * Bn m a k| ≤
      tvOf c * R ^ m * (Real.exp (k * R / a) - 1) * Bn m a k := by
  by_cases hkm : k < m
  · have hU : U c r a k = 0 := by
      rw [U_expand]
      refine Finset.sum_eq_zero fun j hj => ?_
      have : j < m := by have := Finset.mem_range.mp hj; omega
      rw [hm j this]; ring
    have hB : Bn m a k = 0 := by
      unfold Bn; rw [Nat.choose_eq_zero_of_lt hkm]; simp
    rw [hU, hB]; simp
  · push Not at hkm
    set f : ℕ → ℝ := fun j => (k.choose j : ℝ) * (-1 / a) ^ j * mom c r j with hf
    have hsplit : U c r a k = ∑ h ∈ range (k - m), f (m + (h + 1)) + f m := by
      rw [U_expand, ← Finset.sum_range_add_sum_Ico f (show m ≤ k + 1 by omega)]
      have h0 : ∑ j ∈ range m, f j = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [hf, hm j (Finset.mem_range.mp hj)]
      rw [h0, zero_add, Finset.sum_Ico_eq_sum_range]
      have : k + 1 - m = (k - m) + 1 := by omega
      rw [this, Finset.sum_range_succ']
      simp
    have hmain : f m = (-1) ^ m * mom c r m * Bn m a k := by
      simp only [hf, Bn]; rw [div_pow]; ring
    rw [hsplit, hmain]
    have e1 : ∑ h ∈ range (k - m), f (m + (h + 1)) + (-1) ^ m * mom c r m * Bn m a k
        - (-1) ^ m * mom c r m * Bn m a k = ∑ h ∈ range (k - m), f (m + (h + 1)) := by ring
    rw [e1]
    set x : ℝ := k * R / a with hx
    have hx0 : 0 ≤ x := by positivity
    have hBn := Bn_nonneg m ha k
    have hterm : ∀ h : ℕ, |f (m + (h + 1))| ≤
        tvOf c * R ^ m * Bn m a k * (x ^ (h + 1) / ((h + 1).factorial : ℝ)) := by
      intro h
      have hch := choose_real_le k m (h + 1)
      have hmom := abs_mom_le (c := c) hr (m + (h + 1))
      have habs : |f (m + (h + 1))| =
          (k.choose (m + (h + 1)) : ℝ) * (1 / a) ^ (m + (h + 1)) * |mom c r (m + (h + 1))| := by
        simp only [hf, abs_mul, abs_pow, Nat.abs_cast, abs_div, abs_neg, abs_one,
          abs_of_pos ha]
      rw [habs]
      calc (k.choose (m + (h + 1)) : ℝ) * (1 / a) ^ (m + (h + 1)) * |mom c r (m + (h + 1))|
          ≤ (k.choose m * (k : ℝ) ^ (h + 1) / ((h + 1).factorial : ℝ)) * (1 / a) ^ (m + (h + 1)) *
              (tvOf c * R ^ (m + (h + 1))) := by
            gcongr
        _ = _ := by simp only [hx, Bn, div_pow, one_pow, mul_pow, pow_add]; field_simp
    calc |∑ h ∈ range (k - m), f (m + (h + 1))|
        ≤ ∑ h ∈ range (k - m), |f (m + (h + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ range (k - m), tvOf c * R ^ m * Bn m a k *
            (x ^ (h + 1) / ((h + 1).factorial : ℝ)) := Finset.sum_le_sum fun h _ => hterm h
      _ = tvOf c * R ^ m * Bn m a k * ∑ h ∈ range (k - m), x ^ (h + 1) / ((h + 1).factorial : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ tvOf c * R ^ m * Bn m a k * (Real.exp x - 1) :=
          mul_le_mul_of_nonneg_left (sum_exp_tail_le hx0 _)
            (mul_nonneg (mul_nonneg (tvOf_nonneg c) (pow_nonneg hR _)) hBn)
      _ = _ := by ring

/-- **Small range**: for `b = (-1)^m mom_m > 0` there is `δ > 0` such that `(b/2) Bn ≤ U ≤ (3b/2) Bn`
whenever `a > 0`, `k ≤ δ a`. -/
theorem exists_small {c r : ι → ℝ} {R : ℝ} (hR : 0 ≤ R) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ R) {m : ℕ}
    (hm : ∀ j < m, mom c r j = 0) (hb : 0 < (-1) ^ m * mom c r m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a : ℝ}, 0 < a → ∀ k : ℕ, (k : ℝ) ≤ δ * a →
      ((-1) ^ m * mom c r m / 2) * Bn m a k ≤ U c r a k ∧
        U c r a k ≤ (3 * ((-1) ^ m * mom c r m) / 2) * Bn m a k := by
  set b : ℝ := (-1) ^ m * mom c r m with hbdef
  have hcont : Continuous fun δ : ℝ => tvOf c * R ^ m * (Real.exp (δ * R) - 1) := by fun_prop
  have hlim : Filter.Tendsto (fun δ : ℝ => tvOf c * R ^ m * (Real.exp (δ * R) - 1))
      (nhds 0) (nhds 0) := by simpa using hcont.tendsto 0
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < b / 2 by linarith))
  obtain ⟨ε, hε, hεδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε / 2, by positivity, fun {a} ha k hk => ?_⟩
  have hδ := hεδ (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have herr := U_sub_main hR hr hm ha k
  have hBn := Bn_nonneg m ha k
  have hx : (k : ℝ) * R / a ≤ ε / 2 * R := by
    rw [div_le_iff₀ ha]; nlinarith [mul_le_mul_of_nonneg_right hk hR]
  have hexp : Real.exp (k * R / a) ≤ Real.exp (ε / 2 * R) := Real.exp_le_exp.mpr hx
  have hbd : tvOf c * R ^ m * (Real.exp (k * R / a) - 1) ≤ b / 2 := by
    have : tvOf c * R ^ m * (Real.exp (k * R / a) - 1) ≤
        tvOf c * R ^ m * (Real.exp (ε / 2 * R) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (tvOf_nonneg c) (pow_nonneg hR _))
    linarith
  have h2 : tvOf c * R ^ m * (Real.exp (k * R / a) - 1) * Bn m a k ≤ b / 2 * Bn m a k :=
    mul_le_mul_of_nonneg_right hbd hBn
  have h3 := (abs_le.mp herr)
  constructor <;> nlinarith [h3.1, h3.2]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.FloorCriterion.U_sub_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FloorCriterion.U_sub_main

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.FloorCriterion.exists_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FloorCriterion.exists_small

end FormalResearch.ModularBootstrap.Mixtures.FloorCriterion
