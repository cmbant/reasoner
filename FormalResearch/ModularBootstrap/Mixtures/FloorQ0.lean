module

public import FormalResearch.ModularBootstrap.Mixtures.FloorMoment
public import FormalResearch.ModularBootstrap.Mixtures.FloorNecessity
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# PM-S0 sufficiency: the comparison product `Q₀(q) = (1 - q^h)^m` as an atomic profile
(`positive_mixtures.tex` Proposition PM-S0, `pmix:floor-criterion`)

For a fixed-weight problem `prob` all of whose null shifts equal `h > 0` (`m` factors, so
`Q₀ = (1 - q^h)^m` and `λ₀ = ∑_j (-1)^j binom(m,j) δ_{jh}`), viewed as the shift source
`ShiftSource.ofProblem prob` (atoms: subsets `s ⊆ Fin m`, coefficient `(-1)^{|s|}`, shift `h|s|`):

* `moments_zero`, `mom_m`: `mom_j = 0` for `j < m` and `(-1)^m mom_m = h^m m! > 0` (finite differences,
  Mathlib `fwdDiff`);
* `zmass_eq_one`: `λ₀({0}) = 1`;
* `gfun_pos`: `g₀(y) = (1 - e^{-hy})^m > 0` for `y > 0`;
* hence the `FloorProfile` hypotheses (`Profile`) for `λ₀` with `R = m h`.

Also `gfun_eq_ampl`: for any `ShiftSource`, `g(y) = A(y/(4π))`.

All proved.
-/

@[expose] public section

open Finset Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures.FloorCriterion

open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Mixtures

/-- The hypotheses of the PM-S0 sufficiency analysis for an atomic family: shifts in `[0, R]`, first
`m` moments zero, `b_m = (-1)^m mom_m > 0`, `λ({0}) > 0`, `g > 0` on `(0, ∞)`. -/
structure Profile {ι : Type*} [Fintype ι] (c r : ι → ℝ) (R : ℝ) (m : ℕ) : Prop where
  hR : 0 ≤ R
  hr : ∀ i, 0 ≤ r i ∧ r i ≤ R
  hm : ∀ j < m, mom c r j = 0
  hb : 0 < (-1) ^ m * mom c r m
  hZ : 0 < zmass c r
  hg : ∀ y : ℝ, 0 < y → 0 < gfun c r y

/-- Alternating binomial sums are finite differences:
`∑_{s ⊆ Fin m} (-1)^{|s|} |s|^j = (-1)^m Δ^m (x ↦ x^j)(0)`. -/
lemma sum_alt_card_pow (m j : ℕ) :
    ∑ s : Finset (Fin m), (-1 : ℝ) ^ s.card * (s.card : ℝ) ^ j =
      (-1) ^ m * (fwdDiff 1)^[m] (fun x : ℝ => x ^ j) 0 := by
  have h1 : ∑ s : Finset (Fin m), (-1 : ℝ) ^ s.card * (s.card : ℝ) ^ j =
      ∑ i ∈ range (m + 1), (m.choose i) • ((-1 : ℝ) ^ i * (i : ℝ) ^ j) := by
    have := Finset.sum_powerset_apply_card (α := ℝ) (x := (Finset.univ : Finset (Fin m)))
      (fun i => (-1 : ℝ) ^ i * (i : ℝ) ^ j)
    rw [Finset.powerset_univ] at this
    simpa using this
  rw [h1, fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : (-1 : ℝ) ^ m * (-1) ^ (m - i) = (-1) ^ i := by
    rw [← pow_add]
    have : m + (m - i) = 2 * (m - i) + i := by omega
    rw [this, pow_add, pow_mul]; simp
  simp only [zero_add, nsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, mul_one]
  rw [← e]
  ring

lemma sum_alt_card_pow_lt {m j : ℕ} (hj : j < m) :
    ∑ s : Finset (Fin m), (-1 : ℝ) ^ s.card * (s.card : ℝ) ^ j = 0 := by
  rw [sum_alt_card_pow, fwdDiff_iter_pow_eq_zero_of_lt hj]; simp

lemma sum_alt_card_pow_self (m : ℕ) :
    ∑ s : Finset (Fin m), (-1 : ℝ) ^ s.card * (s.card : ℝ) ^ m = (-1) ^ m * (m.factorial : ℝ) := by
  rw [sum_alt_card_pow, fwdDiff_iter_eq_factorial]; simp

section Q0

variable (prob : FixedWeightProblem) {h : ℝ} (hμ : ∀ l, prob.μ l = h)

include hμ in
lemma shiftSum_const (s : Finset (Fin prob.m)) : prob.shiftSum s = h * s.card := by
  unfold FixedWeightProblem.shiftSum
  rw [Finset.sum_congr rfl fun l _ => hμ l, Finset.sum_const, nsmul_eq_mul]; ring

include hμ in
lemma mom_Q0 (j : ℕ) :
    mom (ShiftSource.ofProblem prob).coef (ShiftSource.ofProblem prob).shift j =
      h ^ j * ∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card * (s.card : ℝ) ^ j := by
  unfold mom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun (s : Finset (Fin prob.m)) _ => ?_
  show (-1 : ℝ) ^ s.card * prob.shiftSum s ^ j = _
  rw [shiftSum_const prob hμ, mul_pow]; ring

include hμ in
/-- `mom₀_j = 0` for `j < m`. -/
lemma mom_Q0_lt {j : ℕ} (hj : j < prob.m) :
    mom (ShiftSource.ofProblem prob).coef (ShiftSource.ofProblem prob).shift j = 0 := by
  rw [mom_Q0 prob hμ, sum_alt_card_pow_lt hj, mul_zero]

include hμ in
/-- `b₀ = (-1)^m mom₀_m = h^m m!`. -/
lemma b_Q0 :
    (-1 : ℝ) ^ prob.m * mom (ShiftSource.ofProblem prob).coef (ShiftSource.ofProblem prob).shift prob.m =
      h ^ prob.m * (prob.m.factorial : ℝ) := by
  rw [mom_Q0 prob hμ, sum_alt_card_pow_self]
  have : ((-1 : ℝ) ^ prob.m) * ((-1) ^ prob.m) = 1 := by rw [← mul_pow]; simp
  calc (-1 : ℝ) ^ prob.m * (h ^ prob.m * ((-1) ^ prob.m * (prob.m.factorial : ℝ)))
      = (((-1 : ℝ) ^ prob.m) * ((-1) ^ prob.m)) * (h ^ prob.m * (prob.m.factorial : ℝ)) := by ring
    _ = _ := by rw [this, one_mul]

include hμ in
lemma zmass_Q0 (hh : 0 < h) :
    zmass (ShiftSource.ofProblem prob).coef (ShiftSource.ofProblem prob).shift = 1 := by
  have hiff : ∀ s : Finset (Fin prob.m), prob.shiftSum s = 0 ↔ s = ∅ := by
    intro s
    rw [shiftSum_const prob hμ]
    constructor
    · intro h0
      have : (s.card : ℝ) = 0 := by
        rcases mul_eq_zero.mp h0 with h1 | h1
        · exact absurd h1 hh.ne'
        · exact h1
      exact Finset.card_eq_zero.mp (by exact_mod_cast this)
    · rintro rfl; simp
  unfold zmass
  show ∑ s ∈ (Finset.univ : Finset (Finset (Fin prob.m))).filter (fun s => prob.shiftSum s = 0),
    (-1 : ℝ) ^ s.card = 1
  rw [Finset.sum_eq_single_of_mem (∅ : Finset (Fin prob.m))]
  · simp
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff ∅).mpr rfl⟩
  · intro b hb hne
    exact absurd ((hiff b).mp (Finset.mem_filter.mp hb).2) hne

end Q0

/-- `g(y) = A(y/(4π))` for a shift source. -/
lemma gfun_eq_ampl (src : ShiftSource) (y : ℝ) :
    gfun src.coef src.shift y = src.ampl (y / (4 * π)) := by
  unfold gfun ShiftSource.ampl
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  field_simp [Real.pi_pos.ne']

/-- Positivity of the amplitude (`A > 0` on `(0,∞)`) is positivity of `g` on `(0,∞)`. -/
lemma gfun_pos_of_ampl_pos (src : ShiftSource) (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) {y : ℝ}
    (hy : 0 < y) : 0 < gfun src.coef src.shift y := by
  rw [gfun_eq_ampl]; exact hA _ (by positivity)

lemma ampl_Q0_pos (prob : FixedWeightProblem) {x : ℝ} (hx : 0 < x) :
    0 < (ShiftSource.ofProblem prob).ampl x := by
  rw [ofProblem_ampl]
  exact nullPoly_pos_of_lt_one prob (Real.exp_pos _) (by
    rw [Real.exp_lt_one_iff]; have := mul_pos Real.pi_pos hx; linarith)

/-- The comparison source `λ₀` of `Q₀ = (1 - q^h)^m` satisfies the `Profile` hypotheses with `R = m h`. -/
theorem profile_Q0 (prob : FixedWeightProblem) {h : ℝ} (hh : 0 < h) (hμ : ∀ l, prob.μ l = h) :
    Profile (ShiftSource.ofProblem prob).coef (ShiftSource.ofProblem prob).shift
      (prob.m * h) prob.m where
  hR := by positivity
  hr := fun (s : Finset (Fin prob.m)) => by
    refine ⟨(ShiftSource.ofProblem prob).hshift s, ?_⟩
    show prob.shiftSum s ≤ prob.m * h
    rw [shiftSum_const prob hμ]
    have : (s.card : ℝ) ≤ prob.m := by
      exact_mod_cast (by simpa using Finset.card_le_univ s)
    nlinarith
  hm j hj := mom_Q0_lt prob hμ hj
  hb := by rw [b_Q0 prob hμ]; positivity
  hZ := by rw [zmass_Q0 prob hμ hh]; exact one_pos
  hg y hy := gfun_pos_of_ampl_pos _ (fun x hx => ampl_Q0_pos prob hx) hy

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.FloorCriterion.profile_Q0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FloorCriterion.profile_Q0

end FormalResearch.ModularBootstrap.Mixtures.FloorCriterion
