module

public import FormalResearch.ModularBootstrap.Mixtures.DominatedFloorSufficiency

/-!
# PM-S0 (`pmix:floor-criterion`): sufficiency, floor data and the `CommonSource` constructor

`positive_mixtures.tex`, Proposition PM-S0 (uniform Cardy comparison from real-temperature positivity), for a
signed shift source `src : ShiftSource` (a compactly supported finite signed Borel measure `λ = μp - μn` on
`[0, S]`).  The two-sided comparison itself is proved once, for a signed measure, in
`Mixtures/DominatedFloorSufficiency` (`pmix_floor_two_sided_dom`); this file turns it into floor data.

Criterion `(ds:uniform-floor)`: `src.zeroMass = λ({0}) > 0` and `A(x) = src.ampl x > 0` for all `x > 0`.

* Necessity (`FloorNecessity`, `FloorData.At.criterion`): the floor at one charge forces the criterion.
* Sufficiency (this file), with the comparison product `Q₀(q) = (1 - q^h)^m` (any `h > 0`), `m` the order of
  vanishing of `A` at `0`:
  * `exists_floorData_of_criterion`: floor data `F` (`F.m = m`, `F.μ ≡ h`) and `a₀ > max(S_λ, m h)` with
    `F.At a` for all `a ≥ a₀`; the floor constant `F.d` is independent of `a`.
  * `CommonSource.ofCriterion`: the `CommonSource` (`h = 1`) built from it (existential comparison data,
    chosen by `Classical.choice`).
  * `floor_criterion`: the equivalence "a floor at all large charges ⇔ `(ds:uniform-floor)`".
-/

@[expose] public section

open Finset Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

/-- **PM-S0 sufficiency, floor data** (`pmix:floor-criterion`). If `λ({0}) > 0` and `A(x) > 0` for all `x > 0`
then, with `m` the order of vanishing of `A` at `0` and any `h > 0`, the product `Q₀ = (1 - q^h)^m` gives floor
data `F` (`F.m = m`, `F.μ ≡ h`) and `a₀ > max(S_λ, m h)` with the floor `V_a ≥ F.d V_{w,Q₀}(a)` of
`ds:source-floor` for all `a ≥ a₀` (the constant `F.d` does not depend on `a`). Derived from the measure-level
`pmix_floor_two_sided_dom`. -/
theorem exists_floorData_of_criterion (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) {h : ℝ} (hh : 0 < h) :
    ∃ (m : ℕ) (F : FloorData src) (a₀ : ℝ), F.m = m ∧ (∀ l, F.μ l = h) ∧
      src.S < a₀ ∧ (m : ℝ) * h < a₀ ∧ ∀ {a : ℝ}, a₀ ≤ a → F.At a := by
  have hlp : IsLaplacePositive src.lam :=
    ⟨by rw [src_lam_zero]; exact hZ, fun x hx => by rw [src_lamAmp]; exact hA x hx⟩
  have hsupp : src.lam.totalVariation (Set.Icc 0 src.S)ᶜ = 0 :=
    src.lam_totalVariation_compl (le_refl src.S)
  obtain ⟨m, -, -, -, h3⟩ := pmix_floor_two_sided_dom src.w src.hw src.hS src.lam hsupp hlp
  obtain ⟨d, D, c₀, a₀, hd, hD, hc₀, ha₀, hcmp⟩ := h3 (h := h) hh
  let F : FloorData src := ⟨m, fun _ => h, fun _ => hh, d, hd⟩
  refine ⟨m, F, a₀, rfl, fun _ => rfl, (le_max_left _ _).trans_lt ha₀,
    (le_max_right _ _).trans_lt ha₀, fun {a} ha => ?_⟩
  have hmax : max src.S ((m : ℝ) * h) < a := ha₀.trans_le ha
  have hSa : src.S ≤ a := (le_max_left _ _).trans hmax.le
  have hmh : (m : ℝ) * h ≤ a := (le_max_right _ _).trans hmax.le
  refine ⟨lt_of_le_of_lt src.hS ((le_max_left _ _).trans_lt hmax), hSa, ?_, fun t ht => ?_⟩
  · show ∑ l : Fin m, h ≤ a
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hmh
  · have h1 := ((hcmp ha).2 ht).1
    rwa [src_lamCardyV] at h1

/-- **PM-S0 criterion** (`pmix:floor-criterion`): a comparison product with a floor constant `d > 0` at all
sufficiently large charges exists iff `λ({0}) > 0` and `A > 0` on `(0, ∞)`. -/
theorem floor_criterion (src : ShiftSource) :
    (∃ (F : FloorData src) (a₀ : ℝ), ∀ {a : ℝ}, a₀ ≤ a → F.At a) ↔
      0 < src.zeroMass ∧ ∀ x : ℝ, 0 < x → 0 < src.ampl x := by
  constructor
  · rintro ⟨F, a₀, h⟩
    exact (h (le_refl a₀)).criterion
  · rintro ⟨hZ, hA⟩
    obtain ⟨m, F, a₀, -, -, -, -, h⟩ := exists_floorData_of_criterion src hZ hA one_pos
    exact ⟨F, a₀, h⟩

/-- **The `CommonSource` of a Laplace-positive source** (`pmix:floor-criterion`, sufficiency; `h = 1`): the
standing class `(H_{w,λ})` for `src`, with existential comparison data from `exists_floorData_of_criterion`
(`FloorData.m := m`, `FloorData.μ := fun _ => 1`, `a₀ > max(S_λ, m)`). -/
noncomputable def CommonSource.ofCriterion (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) : CommonSource :=
  let hex := exists_floorData_of_criterion src hZ hA (h := 1) one_pos
  { src := src
    F := hex.choose_spec.choose
    a₀ := hex.choose_spec.choose_spec.choose
    at_ := fun {_} ha => hex.choose_spec.choose_spec.choose_spec.2.2.2.2 ha }

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.exists_floorData_of_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_floorData_of_criterion

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.floor_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floor_criterion

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.CommonSource.ofCriterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CommonSource.ofCriterion

end FormalResearch.ModularBootstrap.Mixtures
