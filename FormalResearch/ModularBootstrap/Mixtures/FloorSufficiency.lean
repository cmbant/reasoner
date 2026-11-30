module

public import FormalResearch.ModularBootstrap.Mixtures.FloorCompare
public import FormalResearch.ModularBootstrap.Mixtures.FloorSeries

/-!
# PM-S0 (`pmix:floor-criterion`): sufficiency, the `CommonSource` constructor and the two-sided comparison

`positive_mixtures.tex`, Proposition PM-S0 (uniform Cardy comparison from real-temperature positivity), for an
**atomic** signed shift source `src : ShiftSource` (a finite family of atoms; the compact signed measure of
the paper is out of scope: only finitely supported `λ = ∑_j coef_j δ_{shift_j}` are covered).

Criterion `(ds:uniform-floor)`: `src.zeroMass = λ({0}) > 0` and `A(x) = src.ampl x > 0` for all `x > 0`.

* Necessity (`FloorNecessity`, `FloorData.At.criterion`): the floor at one charge forces the criterion.
* Sufficiency (this file), with the comparison product `Q₀(q) = (1 - q^h)^m` (any `h > 0`; the plan uses
  `h = 1`), `m` the order of vanishing of `A` at `0` = the index of the first nonzero moment
  `∑ coef_i shift_i^m` (`b_m = (-1)^m ∑ coef_i shift_i^m > 0`):
  * `exists_floorData_of_criterion`: floor data `F` (`F.m = m`, `F.μ ≡ h`) and `a₀ > max(S_λ, m h)` with
    `F.At a` for all `a ≥ a₀`; the floor constant `F.d` and the upper constant of the comparison are
    independent of `a`.
  * `CommonSource.ofCriterion`: the `CommonSource` (`h = 1`, `FloorData.m := m`, `FloorData.μ := fun _ => 1`)
    built from it (existential comparison data, chosen by `Classical.choose`).
  * `floor_two_sided`: the two-sided comparison `d V_{w,Q₀} ≤ V_{w,λ} ≤ D V_{w,Q₀}` for all `a ≥ a₀`,
    coefficientwise in the Bessel series of `V(t)/t^{w-1}` and hence pointwise on `t ≥ 0`.
  * `floor_criterion`: the equivalence "a floor at all large charges ⇔ `(ds:uniform-floor)`".

Proof: the three ranges of the paper in `FloorSmall` (`k ≤ δ a`: binomial expansion, `U_sub_main`),
`FloorLarge` (`k ≥ δ a`: Riemann sum `U ≈ g(k/a)` and zero-shift domination), compared for `λ` and for
`λ₀` by `two_sided` (`FloorCompare`); `FloorMoment` produces the first nonzero moment (no analyticity of
`A`) and its sign.
-/

@[expose] public section

open Finset Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap.Crossing

section Main

variable (src : ShiftSource) (hZ : 0 < src.zeroMass) (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x)
  {h : ℝ} (hh : 0 < h)

include hZ hA hh in
/-- Internal assembly of the sufficiency half (not a headline): see `exists_floorData_of_criterion`,
`floor_two_sided`. -/
theorem floor_data_main :
    ∃ (m : ℕ) (F : FloorData src) (D a₀ : ℝ), F.m = m ∧ (∀ l, F.μ l = h) ∧ 0 < D ∧
      (∀ j < m, ∑ i, src.coef i * src.shift i ^ j = 0) ∧
      0 < (-1) ^ m * ∑ i, src.coef i * src.shift i ^ m ∧
      (∀ i, src.shift i < a₀) ∧ (m : ℝ) * h < a₀ ∧
      ∀ {a : ℝ}, a₀ ≤ a → F.At a ∧
        (∀ k, F.d * (ShiftSource.ofProblem F.prob).coefU a k ≤ src.coefU a k ∧
          src.coefU a k ≤ D * (ShiftSource.ofProblem F.prob).coefU a k) ∧
        ∀ t : ℝ, 0 ≤ t → F.d * F.prob.cardyV a t ≤ src.cardyV a t ∧
          src.cardyV a t ≤ D * F.prob.cardyV a t := by
  set R : ℝ := ∑ j, src.shift j with hRdef
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun j _ => src.hshift j
  have hr : ∀ j, 0 ≤ src.shift j ∧ src.shift j ≤ R := fun j =>
    ⟨src.hshift j, Finset.single_le_sum (f := src.shift) (fun i _ => src.hshift i)
      (Finset.mem_univ j)⟩
  have hZ' : 0 < FloorCriterion.zmass src.coef src.shift := hZ
  have hg : ∀ y : ℝ, 0 < y → 0 < FloorCriterion.gfun src.coef src.shift y := fun y hy =>
    FloorCriterion.gfun_pos_of_ampl_pos src hA hy
  obtain ⟨m, hm, hb⟩ := FloorCriterion.exists_first_mom_pos hR0 hr hZ' hg
  have P : FloorCriterion.Profile src.coef src.shift R m := ⟨hR0, hr, hm, hb, hZ', hg⟩
  let prob : FixedWeightProblem := ⟨src.w, src.hw, m, fun _ => h, fun _ => hh⟩
  have P0 : FloorCriterion.Profile (ShiftSource.ofProblem prob).coef
      (ShiftSource.ofProblem prob).shift (m * h) m :=
    FloorCriterion.profile_Q0 prob hh (fun _ => rfl)
  obtain ⟨d, D, a₁, hd, hD, ha₁, hcmp⟩ := FloorCriterion.two_sided P P0
  let F : FloorData src := ⟨m, fun _ => h, fun _ => hh, d, hd⟩
  have hmh : (0 : ℝ) ≤ m * h := by positivity
  refine ⟨m, F, D, max a₁ (max (R + 1) (m * h + 1)), rfl, fun _ => rfl, hD, hm, hb, ?_, ?_, ?_⟩
  · intro i
    have := (hr i).2
    have h2 : R + 1 ≤ max a₁ (max (R + 1) (m * h + 1)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith
  · have h2 : m * h + 1 ≤ max a₁ (max (R + 1) (m * h + 1)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith
  · intro a ha
    have haR : R + 1 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
    have hamh : m * h + 1 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
    have ha₁' : a₁ ≤ a := (le_max_left _ _).trans ha
    have ha0 : 0 < a := by linarith
    have hlow' : ∀ k, d * (ShiftSource.ofProblem prob).coefU a k ≤ src.coefU a k := by
      intro k
      rw [ShiftSource.coefU_eq_mul_U _ a ha0, ShiftSource.coefU_eq_mul_U _ a ha0]
      have := (hcmp ha₁' k).1
      unfold FloorCriterion.U at this
      calc d * (a ^ k * ∑ j, (ShiftSource.ofProblem prob).coef j *
            (1 - (ShiftSource.ofProblem prob).shift j / a) ^ k)
          = a ^ k * (d * ∑ j, (ShiftSource.ofProblem prob).coef j *
            (1 - (ShiftSource.ofProblem prob).shift j / a) ^ k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (pow_nonneg ha0.le _)
    have hup' : ∀ k, src.coefU a k ≤ D * (ShiftSource.ofProblem prob).coefU a k := by
      intro k
      rw [ShiftSource.coefU_eq_mul_U _ a ha0, ShiftSource.coefU_eq_mul_U _ a ha0]
      have := (hcmp ha₁' k).2
      unfold FloorCriterion.U at this
      calc a ^ k * ∑ j, src.coef j * (1 - src.shift j / a) ^ k
          ≤ a ^ k * (D * ∑ j, (ShiftSource.ofProblem prob).coef j *
            (1 - (ShiftSource.ofProblem prob).shift j / a) ^ k) :=
            mul_le_mul_of_nonneg_left this (pow_nonneg ha0.le _)
        _ = _ := by ring
    have hlow : ∀ k, F.d * (ShiftSource.ofProblem F.prob).coefU a k ≤ src.coefU a k := hlow'
    have hup : ∀ k, src.coefU a k ≤ D * (ShiftSource.ofProblem F.prob).coefU a k := hup'
    have hlowV : ∀ t : ℝ, 0 ≤ t → F.d * F.prob.cardyV a t ≤ src.cardyV a t := fun t ht =>
      ShiftSource.lower_of_coefU src (src' := ShiftSource.ofProblem F.prob) rfl ht hlow
    have hupV : ∀ t : ℝ, 0 ≤ t → src.cardyV a t ≤ D * F.prob.cardyV a t := fun t ht =>
      ShiftSource.upper_of_coefU src (src' := ShiftSource.ofProblem F.prob) rfl ht hup
    refine ⟨⟨ha0, fun j => ?_, ?_, fun t ht => hlowV t ht.le⟩, fun k => ⟨hlow k, hup k⟩,
      fun t ht => ⟨hlowV t ht, hupV t ht⟩⟩
    · have := (hr j).2; linarith
    · show ∑ l : Fin m, h ≤ a
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith

end Main

/-- **PM-S0 sufficiency, floor data** (`pmix:floor-criterion`; atomic `λ` only, finitely many atoms).
If `λ({0}) > 0` and `A(x) > 0` for all `x > 0` then, with `m` the order of vanishing of `A` at `0`
(the first nonzero moment `∑ coef_i shift_i^m`, `b_m = (-1)^m ∑ coef_i shift_i^m > 0`) and any `h > 0`, the
product `Q₀ = (1 - q^h)^m` gives floor data `F` (`F.m = m`, `F.μ ≡ h`) and `a₀ > max(S_λ, m h)` with the
floor `V_a ≥ F.d V_{w,Q₀}(a)` of `ds:source-floor` for all `a ≥ a₀` (the constant `F.d` does not depend on
`a`). The compact signed measure of the paper is not covered. -/
theorem exists_floorData_of_criterion (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) {h : ℝ} (hh : 0 < h) :
    ∃ (m : ℕ) (F : FloorData src) (a₀ : ℝ), F.m = m ∧ (∀ l, F.μ l = h) ∧
      (∀ j < m, ∑ i, src.coef i * src.shift i ^ j = 0) ∧
      0 < (-1) ^ m * ∑ i, src.coef i * src.shift i ^ m ∧
      (∀ i, src.shift i < a₀) ∧ (m : ℝ) * h < a₀ ∧ ∀ {a : ℝ}, a₀ ≤ a → F.At a := by
  obtain ⟨m, F, D, a₀, hm, hμ, _, h1, h2, h3, h4, h5⟩ := floor_data_main src hZ hA hh
  exact ⟨m, F, a₀, hm, hμ, h1, h2, h3, h4, fun {a} ha => (h5 ha).1⟩

/-- **PM-S0 two-sided comparison** (`pmix:floor-criterion`, `(pmix:two-sided-source)`; atomic `λ` only).
Under `(ds:uniform-floor)`, for `Q₀ = (1 - q^h)^m` (`m` the order of vanishing of `A`, any `h > 0`) there are
constants `0 < d`, `0 < D` and `a₀` such that for all `a ≥ a₀`: the Bessel-series coefficients
`U_k(a) = ∑_j coef_j (a - shift_j)^k` of `V_{w,λ}(t)/(2π t)^{w-1}` and of `V_{w,Q₀}` satisfy
`d U⁰_k ≤ U_k ≤ D U⁰_k` for every `k`, and hence `d V_{w,Q₀}(t) ≤ V_{w,λ}(t) ≤ D V_{w,Q₀}(t)` for `t ≥ 0`. -/
theorem floor_two_sided (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) {h : ℝ} (hh : 0 < h) :
    ∃ (F : FloorData src) (D a₀ : ℝ), (∀ l, F.μ l = h) ∧ 0 < D ∧ ∀ {a : ℝ}, a₀ ≤ a →
      (∀ k, F.d * (ShiftSource.ofProblem F.prob).coefU a k ≤ src.coefU a k ∧
        src.coefU a k ≤ D * (ShiftSource.ofProblem F.prob).coefU a k) ∧
      ∀ t : ℝ, 0 ≤ t → F.d * F.prob.cardyV a t ≤ src.cardyV a t ∧
        src.cardyV a t ≤ D * F.prob.cardyV a t := by
  obtain ⟨m, F, D, a₀, hm, hμ, hD, _, _, _, _, h5⟩ := floor_data_main src hZ hA hh
  exact ⟨F, D, a₀, hμ, hD, fun {a} ha => ⟨(h5 ha).2.1, (h5 ha).2.2⟩⟩

/-- **PM-S0 criterion** (`pmix:floor-criterion`, atomic `λ`): a comparison product with a floor constant
`d > 0` at all sufficiently large charges exists iff `λ({0}) > 0` and `A > 0` on `(0, ∞)`. -/
theorem floor_criterion (src : ShiftSource) :
    (∃ (F : FloorData src) (a₀ : ℝ), ∀ {a : ℝ}, a₀ ≤ a → F.At a) ↔
      0 < src.zeroMass ∧ ∀ x : ℝ, 0 < x → 0 < src.ampl x := by
  constructor
  · rintro ⟨F, a₀, h⟩
    exact (h (le_refl a₀)).criterion
  · rintro ⟨hZ, hA⟩
    obtain ⟨m, F, a₀, -, -, -, -, -, -, h⟩ := exists_floorData_of_criterion src hZ hA one_pos
    exact ⟨F, a₀, h⟩

/-- **The `CommonSource` of a Laplace-positive atomic source** (`pmix:floor-criterion`, sufficiency; atomic
`λ`, `h = 1`): the standing class `(H_{w,λ})` for `src`, with existential comparison data from
`exists_floorData_of_criterion` (`FloorData.m := m`, `FloorData.μ := fun _ => 1`, `a₀ > max(S_λ, m)`). -/
noncomputable def CommonSource.ofCriterion (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) : CommonSource :=
  let hex := exists_floorData_of_criterion src hZ hA (h := 1) one_pos
  { src := src
    F := hex.choose_spec.choose
    a₀ := hex.choose_spec.choose_spec.choose
    at_ := fun {_} ha => hex.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2 ha }

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.exists_floorData_of_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_floorData_of_criterion

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.floor_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floor_two_sided

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.floor_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floor_criterion

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.CommonSource.ofCriterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CommonSource.ofCriterion

end FormalResearch.ModularBootstrap.Mixtures
