module

public import FormalResearch.ModularBootstrap.Mixtures.DominatedFloorLarge
public import FormalResearch.ModularBootstrap.Mixtures.FloorSufficiency

/-!
# Proposition PM-S0 (`pmix:floor-criterion`) for general compactly supported signed Borel measures
(`positive_mixtures.tex`, Proposition PM-S0 `pmix:floor-criterion`, lines 590–673)

Proves the full equivalence of Proposition PM-S0 for an arbitrary finite real signed Borel measure
`λ : SignedMeasure ℝ` supported on `[0, S]` (`0 ≤ S`, `λ.totalVariation (Icc 0 S)ᶜ = 0`) and fixed
integer weight `w ≥ 1`:

* **(1) `HasUniformCardyFloor w S lam`** (`ds:source-floor` for all large `a`):
  existence of a comparison product `Q₀` (`Q₀.w = w`), `d > 0`, and `a₀` such that for all `a ≥ a₀`
  (`a > 0`, `a ≥ max S Q₀.totalShift`), `d * V_{w, Q₀}(a, t) ≤ V_{w, λ}(a, t)` on `(0, ∞)`.
* **(2) `IsLaplacePositive lam`** (`ds:uniform-floor`, `positive_mixtures.tex:595–598`):
  `0 < λ({0})` and `∀ x > 0, 0 < A(x)` (`A(x) = ∫ e^{-4π r x} dλ(r)`).
* **(3) `HasTwoSidedComparison w hw S lam`** (`pmix:two-sided-source` + power-law floor `t^{m+w-1}`,
  `positive_mixtures.tex:599–608, 140`):
  with `m` the order of vanishing of `A` at `0` (`A^{(j)}(0) = 0` for `j < m`, `A^{(m)}(0) > 0`,
  `m = 0 ↔ A(0) > 0`), for every `h > 0` the homogeneous product `Q₀(q) = (1 - q^h)^m` gives
  positive constants `d, D, c₀` and `a₀ > max(S, m h)` independent of `a` such that for all
  `a ≥ a₀`, `d U⁰_k(a) ≤ U_k(a) ≤ D U⁰_k(a)` coefficientwise in `V(t)/t^{w-1}`,
  `d V_{w, Q₀}(a, t) ≤ V_{w, λ}(a, t) ≤ D V_{w, Q₀}(a, t)` pointwise on `(0, ∞)`, and
  `c₀ t^{m + w - 1} ≤ V_{w, λ}(a, t)` on `(0, ∞)`.

Headlines:
* **`pmix_floor_two_sided_dom`**: `(2) → (3)` (`pmix:two-sided-source`).
* **`pmix_floor_criterion_dom`**: `(1) ↔ (2)`.
* **`pmix_floor_equiv_dom`**: full three-way equivalence `((1) ↔ (2)) ∧ ((2) ↔ (3)) ∧ ((1) ↔ (3))`.
* **`pmix_floor_fixed_charge_iff_dom`**: equivalence with fixed-charge `(H_{w, λ})` at one charge
  (`positive_mixtures.tex:614`).
* **`DominatedSource.ofCriterionAt`**: builds a `DominatedSource` at every `a ≥ a₀` from `(2)`.
* **`floor_criterion_of_dom`**: re-derives the atomic `Mixtures.floor_criterion` as a corollary of
  `pmix_floor_criterion_dom` and `DominatedSource.ofFloorAt`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Mixtures.FloorCriterion

/-! ### 1. Measure profile and two-sided Bessel-coefficient comparison -/

/-- Measure-level PM-S0 sufficiency profile on `[0, R]` with vanishing order `m`. -/
structure MeasProfile (lam : SignedMeasure ℝ) (R : ℝ) (m : ℕ) : Prop where
  hR : 0 ≤ R
  hsupp : lam.totalVariation (Icc 0 R)ᶜ = 0
  hm : ∀ j < m, lamMom lam j = 0
  hb : 0 < (-1 : ℝ) ^ m * lamMom lam m
  hZ : 0 < lam {0}
  hA : ∀ x : ℝ, 0 < x → 0 < lamAmp lam x

/-- **Two-sided comparison of two measure profiles with the same vanishing order `m`**
(`positive_mixtures.tex`, Proposition PM-S0 `pmix:floor-criterion`, lines 630–669). -/
theorem two_sided_dom {lam lam' : SignedMeasure ℝ} {R R' : ℝ} {m : ℕ}
    (P : MeasProfile lam R m) (P' : MeasProfile lam' R' m) :
    ∃ d D a₀ : ℝ, 0 < d ∧ 0 < D ∧ 0 < a₀ ∧ ∀ {a : ℝ}, a₀ ≤ a → ∀ k : ℕ,
      d * lamU lam' a k ≤ lamU lam a k ∧ lamU lam a k ≤ D * lamU lam' a k := by
  obtain ⟨δ₁, hδ₁, hs⟩ := exists_small_dom P.hR P.hsupp P.hm P.hb
  obtain ⟨δ₂, hδ₂, hs'⟩ := exists_small_dom P'.hR P'.hsupp P'.hm P'.hb
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨c₀, hc₀, a₁, ha₁, hl⟩ := large_lower_dom P.hR P.hsupp P.hZ P.hA hδ
  obtain ⟨c₀', hc₀', a₂, ha₂, hl'⟩ := large_lower_dom P'.hR P'.hsupp P'.hZ P'.hA hδ
  set b : ℝ := (-1 : ℝ) ^ m * lamMom lam m
  set b' : ℝ := (-1 : ℝ) ^ m * lamMom lam' m
  have hb : 0 < b := P.hb
  have hb' : 0 < b' := P'.hb
  have hT : 0 ≤ lamTv lam := lamTv_nonneg lam
  have hT' : 0 ≤ lamTv lam' := lamTv_nonneg lam'
  refine ⟨min (b / (3 * b')) (c₀ / (lamTv lam' + 1)),
    max (3 * b / b') ((lamTv lam + 1) / c₀'),
    max (max a₁ a₂) (max (R + 1) (R' + 1)),
    lt_min (by positivity) (by positivity),
    lt_max_of_lt_left (by positivity),
    lt_max_of_lt_left (lt_max_of_lt_left ha₁), ?_⟩
  intro a ha k
  have haa₁ : a₁ ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha
  have haa₂ : a₂ ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
  have haR : R + 1 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have haR' : R' + 1 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have ha0 : 0 < a := by linarith only [P.hR, haR]
  have hU : lamU lam a k ≤ lamTv lam :=
    (le_abs_self _).trans (abs_lamU_le P.hsupp (by linarith only [haR]) ha0 k)
  have hU' : lamU lam' a k ≤ lamTv lam' :=
    (le_abs_self _).trans (abs_lamU_le P'.hsupp (by linarith only [haR']) ha0 k)
  by_cases hk : (k : ℝ) ≤ min δ₁ δ₂ * a
  · have hk1 : (k : ℝ) ≤ δ₁ * a :=
      hk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha0.le)
    have hk2 : (k : ℝ) ≤ δ₂ * a :=
      hk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha0.le)
    obtain ⟨hlo, hup⟩ := hs ha0 k hk1
    obtain ⟨hlo', hup'⟩ := hs' ha0 k hk2
    set B : ℝ := Bn m a k
    have hB0 : 0 ≤ B := Bn_nonneg m ha0 k
    have hU'0 : 0 ≤ lamU lam' a k := (by positivity [hb', hB0] : 0 ≤ (b' / 2) * B).trans hlo'
    constructor
    · calc min (b / (3 * b')) (c₀ / (lamTv lam' + 1)) * lamU lam' a k
          ≤ b / (3 * b') * lamU lam' a k :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hU'0
        _ ≤ b / (3 * b') * (3 * b' / 2 * B) :=
            mul_le_mul_of_nonneg_left hup' (by positivity)
        _ = b / 2 * B := by field_simp [hb'.ne']
        _ ≤ lamU lam a k := hlo
    · calc lamU lam a k ≤ 3 * b / 2 * B := hup
        _ ≤ 3 * b / 2 * (2 * lamU lam' a k / b') := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [le_div_iff₀ hb']; linarith only [hlo']
        _ = 3 * b / b' * lamU lam' a k := by field_simp [hb'.ne']
        _ ≤ max (3 * b / b') ((lamTv lam + 1) / c₀') * lamU lam' a k :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hU'0
  · push Not at hk
    have hkδ : min δ₁ δ₂ * a ≤ (k : ℝ) := hk.le
    have h1 := hl haa₁ k hkδ
    have h2 := hl' haa₂ k hkδ
    constructor
    · calc min (b / (3 * b')) (c₀ / (lamTv lam' + 1)) * lamU lam' a k
          ≤ c₀ / (lamTv lam' + 1) * lamU lam' a k :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (hc₀'.le.trans h2)
        _ ≤ c₀ / (lamTv lam' + 1) * (lamTv lam' + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hU']) (by positivity)
        _ = c₀ := by
            have hden : lamTv lam' + 1 ≠ 0 := by linarith only [hT']
            field_simp [hden]
        _ ≤ lamU lam a k := h1
    · calc lamU lam a k ≤ lamTv lam := hU
        _ ≤ lamTv lam + 1 := by linarith only [hU]
        _ = (lamTv lam + 1) / c₀' * c₀' := by field_simp [hc₀'.ne']
        _ ≤ (lamTv lam + 1) / c₀' * lamU lam' a k :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ max (3 * b / b') ((lamTv lam + 1) / c₀') * lamU lam' a k :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (hc₀'.le.trans h2)

/-! ### 2. Atomic `ShiftSource` and homogeneous comparison product `Q₀(q) = (1 - q^h)^m` -/

lemma src_lamAmp (src : ShiftSource) (x : ℝ) : lamAmp src.lam x = src.ampl x :=
  src.integral_sub_eq fun r => Real.exp (-4 * π * r * x)

lemma src_lamCardyV (src : ShiftSource) (a t : ℝ) :
    lamCardyV src.w src.lam a t = src.cardyV a t :=
  src.integral_sub_eq fun r => kernelK src.w (a - r) t

lemma src_lamMom (src : ShiftSource) (j : ℕ) :
    lamMom src.lam j = mom src.coef src.shift j :=
  src.integral_sub_eq fun r => r ^ j

lemma src_lamCoefU (src : ShiftSource) (a : ℝ) (k : ℕ) :
    lamCoefU src.lam a k = src.coefU a k :=
  src.integral_sub_eq fun r => (a - r) ^ k

lemma src_lamU (src : ShiftSource) (a : ℝ) (k : ℕ) :
    lamU src.lam a k = U src.coef src.shift a k :=
  src.integral_sub_eq fun r => (1 - r / a) ^ k

lemma src_lam_zero (src : ShiftSource) : src.lam {0} = src.zeroMass := by
  rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real src.lam (measurableSet_singleton (0 : ℝ))]
  let ind : ℝ → ℝ := ({0} : Set ℝ).indicator fun _ => (1 : ℝ)
  have h1 := src.integral_sub_eq ind
  have hp : ∫ r, ind r ∂(src.lam).toJordanDecomposition.posPart =
      ((src.lam).toJordanDecomposition.posPart).real {0} := by
    simp only [ind, integral_indicator_const (1 : ℝ) (measurableSet_singleton (0 : ℝ)),
      smul_eq_mul, mul_one]
  have hn : ∫ r, ind r ∂(src.lam).toJordanDecomposition.negPart =
      ((src.lam).toJordanDecomposition.negPart).real {0} := by
    simp only [ind, integral_indicator_const (1 : ℝ) (measurableSet_singleton (0 : ℝ)),
      smul_eq_mul, mul_one]
  rw [hp, hn] at h1
  rw [h1]
  unfold ShiftSource.zeroMass
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : src.shift j = 0 <;> simp [ind, hj]

/-- The homogeneous comparison product `Q₀(q) = (1 - q^h)^m` of weight `w` (`positive_mixtures.tex`,
line 600). -/
def homogProblem (w : ℕ) (hw : 1 ≤ w) (m : ℕ) (h : ℝ) (hh : 0 < h) : FixedWeightProblem where
  w := w
  hw := hw
  m := m
  μ := fun _ => h
  hμ := fun _ => hh

@[simp] lemma homogProblem_w (w : ℕ) (hw : 1 ≤ w) (m : ℕ) (h : ℝ) (hh : 0 < h) :
    (homogProblem w hw m h hh).w = w := rfl

@[simp] lemma homogProblem_m (w : ℕ) (hw : 1 ≤ w) (m : ℕ) (h : ℝ) (hh : 0 < h) :
    (homogProblem w hw m h hh).m = m := rfl

lemma homogProblem_totalShift (w : ℕ) (hw : 1 ≤ w) (m : ℕ) (h : ℝ) (hh : 0 < h) :
    (homogProblem w hw m h hh).totalShift = (m : ℝ) * h := by
  unfold FixedWeightProblem.totalShift homogProblem
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma homogProblem_nullPoly (w : ℕ) (hw : 1 ≤ w) (m : ℕ) (h : ℝ) (hh : 0 < h) (q : ℝ) :
    (homogProblem w hw m h hh).nullPoly q = (1 - q ^ h) ^ m := by
  unfold FixedWeightProblem.nullPoly homogProblem
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma measProfile_homogProblem (w : ℕ) (hw : 1 ≤ w) (m : ℕ) {h : ℝ} (hh : 0 < h) :
    let Q₀ := homogProblem w hw m h hh
    MeasProfile (ShiftSource.ofProblem Q₀).lam ((m : ℝ) * h) m := by
  intro Q₀
  have P₀ := profile_Q0 Q₀ hh (fun _ => rfl)
  have hshift : (ShiftSource.ofProblem Q₀).ShiftLE ((m : ℝ) * h) := fun s =>
    P₀.hr s |>.2
  refine ⟨by positivity, (ShiftSource.ofProblem Q₀).lam_totalVariation_compl hshift,
    fun j hj => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [src_lamMom]; exact P₀.hm j hj
  · rw [src_lamMom]; exact P₀.hb
  · rw [src_lam_zero]; exact P₀.hZ
  · rw [src_lamAmp]; exact ampl_Q0_pos Q₀ hx

/-! ### 3. The three conditions of Proposition PM-S0 and their full equivalence -/

/-- **Condition (1)** of Proposition PM-S0 (`positive_mixtures.tex:592–594`, `ds:source-floor` for
all sufficiently large charges `a`): existence of a comparison product `Q₀` of weight `w` and a
floor constant `d > 0` such that `d * V_{w, Q₀}(a, t) ≤ V_{w, λ}(a, t)` on `(0, ∞)` for all
`a ≥ a₀` (with `a > 0` and `a ≥ max S Q₀.totalShift`). -/
def HasUniformCardyFloor (w : ℕ) (S : ℝ) (lam : SignedMeasure ℝ) : Prop :=
  ∃ (Q₀ : FixedWeightProblem) (d a₀ : ℝ),
    Q₀.w = w ∧ 0 < d ∧
    ∀ {a : ℝ}, a₀ ≤ a →
      0 < a ∧ S ≤ a ∧ Q₀.totalShift ≤ a ∧
      ∀ {t : ℝ}, 0 < t → d * Q₀.cardyV a t ≤ lamCardyV w lam a t

/-- **Condition (2)** of Proposition PM-S0 (`positive_mixtures.tex:595–598`, `(ds:uniform-floor)`):
`λ({0}) > 0` and `A(x) = ∫ e^{-4π r x} dλ(r) > 0` for all `x > 0`. -/
def IsLaplacePositive (lam : SignedMeasure ℝ) : Prop :=
  0 < lam {0} ∧ ∀ x : ℝ, 0 < x → 0 < lamAmp lam x

/-- **Condition (3)** of Proposition PM-S0 (`positive_mixtures.tex:599–608, 140`,
`(pmix:two-sided-source)` + uniform power-law floor `t^{m+w-1}`): there is an order of vanishing
`m : ℕ` of `A` at `0` (`A^{(j)}(0) = 0` for `j < m`, `A^{(m)}(0) > 0`, `m = 0 ↔ A(0) > 0`) such
that for every `h > 0`, the comparison product `Q₀(q) = (1 - q^h)^m` gives `a`-independent positive
constants `d, D, c₀` and `a₀ > max(S, m h)` satisfying for all `a ≥ a₀`:
* coefficientwise comparison `d U⁰_k(a) ≤ U_k(a) ≤ D U⁰_k(a)` in `V(t)/t^{w-1}`;
* pointwise two-sided comparison `d V_{w, Q₀}(a, t) ≤ V_{w, λ}(a, t) ≤ D V_{w, Q₀}(a, t)` on
  `t > 0`;
* power-law floor `c₀ t^{m + w - 1} ≤ V_{w, λ}(a, t)` on `t > 0`. -/
def HasTwoSidedComparison (w : ℕ) (hw : 1 ≤ w) (S : ℝ) (lam : SignedMeasure ℝ) : Prop :=
  ∃ m : ℕ,
    (∀ j < m, iteratedDeriv j (lamAmp lam) 0 = 0) ∧
    0 < iteratedDeriv m (lamAmp lam) 0 ∧
    (m = 0 ↔ 0 < lamAmp lam 0) ∧
    ∀ {h : ℝ} (hh : 0 < h),
      let Q₀ := homogProblem w hw m h hh
      ∃ d D c₀ a₀ : ℝ,
        0 < d ∧ 0 < D ∧ 0 < c₀ ∧ max S ((m : ℝ) * h) < a₀ ∧
        ∀ {a : ℝ}, a₀ ≤ a →
          (∀ k : ℕ,
            d * (ShiftSource.ofProblem Q₀).coefU a k ≤ lamCoefU lam a k ∧
            lamCoefU lam a k ≤ D * (ShiftSource.ofProblem Q₀).coefU a k) ∧
          (∀ {t : ℝ}, 0 < t →
            d * Q₀.cardyV a t ≤ lamCardyV w lam a t ∧
            lamCardyV w lam a t ≤ D * Q₀.cardyV a t ∧
            c₀ * t ^ ((m + w - 1 : ℕ) : ℝ) ≤ lamCardyV w lam a t)

/-- **PM-S0 two-sided sufficiency `(2) → (3)`** (`positive_mixtures.tex`, Proposition PM-S0
`pmix:floor-criterion`, `(pmix:two-sided-source)`): for any compactly supported finite signed Borel
measure `λ` on `[0, S]`, real-temperature positivity `λ({0}) > 0` and `A > 0` on `(0, ∞)` implies
`HasTwoSidedComparison w hw S lam`. -/
theorem pmix_floor_two_sided_dom (w : ℕ) (hw : 1 ≤ w) {S : ℝ} (hS : 0 ≤ S)
    (lam : SignedMeasure ℝ) (hsupp : lam.totalVariation (Icc 0 S)ᶜ = 0)
    (hlp : IsLaplacePositive lam) :
    HasTwoSidedComparison w hw S lam := by
  obtain ⟨hZ, hA⟩ := hlp
  obtain ⟨m, hm_lt, hbm, hderiv_lt, hderiv_m, hm0_iff⟩ :=
    exists_vanishing_order_pos hS hsupp hZ hA
  have P : MeasProfile lam S m := ⟨hS, hsupp, hm_lt, hbm, hZ, hA⟩
  refine ⟨m, hderiv_lt, hderiv_m, hm0_iff, fun {h} hh => ?_⟩
  let Q₀ := homogProblem w hw m h hh
  have P₀ : MeasProfile (ShiftSource.ofProblem Q₀).lam ((m : ℝ) * h) m :=
    measProfile_homogProblem w hw m hh
  obtain ⟨d, D, a₁, hd, hD, ha₁, hcmp⟩ := two_sided_dom P P₀
  obtain ⟨c_low, hc_low, hpow⟩ := cardyV_small_t_floor Q₀
  set a₀ : ℝ := max a₁ (max S ((m : ℝ) * h) + 1)
  have ha₀_gt : max S ((m : ℝ) * h) < a₀ :=
    lt_of_lt_of_le (by linarith only) (le_max_right _ _)
  refine ⟨d, D, d * c_low, a₀, hd, hD, mul_pos hd hc_low, ha₀_gt, fun {a} ha => ?_⟩
  have ha₁_le : a₁ ≤ a := (le_max_left _ _).trans ha
  have hmax_lt : max S ((m : ℝ) * h) < a := lt_of_lt_of_le ha₀_gt ha
  have hS_le : S ≤ a := (le_max_left _ _).trans hmax_lt.le
  have hmh_le : (m : ℝ) * h ≤ a := (le_max_right _ _).trans hmax_lt.le
  have ha_pos : 0 < a := lt_of_lt_of_le ha₁ ha₁_le
  have hQ_shift : Q₀.totalShift ≤ a := by
    rw [homogProblem_totalShift]; exact hmh_le
  have hcoef : ∀ k : ℕ,
      d * (ShiftSource.ofProblem Q₀).coefU a k ≤ lamCoefU lam a k ∧
      lamCoefU lam a k ≤ D * (ShiftSource.ofProblem Q₀).coefU a k := fun k => by
    obtain ⟨h1, h2⟩ := hcmp ha₁_le k
    rw [← src_lamCoefU (ShiftSource.ofProblem Q₀) a k,
      lamCoefU_eq_mul_lamU lam ha_pos k,
      lamCoefU_eq_mul_lamU (ShiftSource.ofProblem Q₀).lam ha_pos k]
    have hak : 0 ≤ a ^ k := pow_nonneg ha_pos.le k
    refine ⟨?_, ?_⟩
    · calc d * (a ^ k * lamU (ShiftSource.ofProblem Q₀).lam a k)
          = a ^ k * (d * lamU (ShiftSource.ofProblem Q₀).lam a k) := by ring
        _ ≤ a ^ k * lamU lam a k := mul_le_mul_of_nonneg_left h1 hak
    · calc a ^ k * lamU lam a k
          ≤ a ^ k * (D * lamU (ShiftSource.ofProblem Q₀).lam a k) :=
            mul_le_mul_of_nonneg_left h2 hak
        _ = D * (a ^ k * lamU (ShiftSource.ofProblem Q₀).lam a k) := by ring
  refine ⟨hcoef, fun {t} ht => ?_⟩
  have hV0_eq : lamCardyV w (ShiftSource.ofProblem Q₀).lam a t = Q₀.cardyV a t := by
    change lamCardyV (ShiftSource.ofProblem Q₀).w (ShiftSource.ofProblem Q₀).lam a t = Q₀.cardyV a t
    rw [src_lamCardyV, ofProblem_cardyV]
  have hloV : d * Q₀.cardyV a t ≤ lamCardyV w lam a t := by
    rw [← hV0_eq]
    exact lamCardyV_lower_of_coefU hS P₀.hR hsupp P₀.hsupp w ht.le fun k =>
      by simpa only [src_lamCoefU] using (hcoef k).1
  have hhiV : lamCardyV w lam a t ≤ D * Q₀.cardyV a t := by
    rw [← hV0_eq]
    exact lamCardyV_upper_of_coefU hS P₀.hR hsupp P₀.hsupp w ht.le fun k =>
      by simpa only [src_lamCoefU] using (hcoef k).2
  have hpowV : d * c_low * t ^ ((m + w - 1 : ℕ) : ℝ) ≤ lamCardyV w lam a t := by
    have h1 := hpow hQ_shift ht
    simp only [homogProblem_m, homogProblem_w, Q₀] at h1
    have h2 : d * (c_low * t ^ ((m + w - 1 : ℕ) : ℝ)) ≤ d * Q₀.cardyV a t :=
      mul_le_mul_of_nonneg_left h1 hd.le
    linarith only [h2, hloV]
  exact ⟨hloV, hhiV, hpowV⟩

/-- **`(3) → (1)`**: the two-sided comparison (instantiated at `h = 1`) gives the uniform Cardy
product floor. -/
theorem hasUniformCardyFloor_of_twoSided {w : ℕ} {hw : 1 ≤ w} {S : ℝ} (hS : 0 ≤ S)
    {lam : SignedMeasure ℝ} (h3 : HasTwoSidedComparison w hw S lam) :
    HasUniformCardyFloor w S lam := by
  obtain ⟨m, -, -, -, htwo⟩ := h3
  obtain ⟨d, _, _, a₀, hd, -, -, ha₀_gt, hall⟩ := htwo (h := 1) one_pos
  let Q₀ := homogProblem w hw m 1 one_pos
  refine ⟨Q₀, d, a₀, rfl, hd, fun {a} ha => ?_⟩
  have hmax_lt : max S ((m : ℝ) * 1) < a := lt_of_lt_of_le ha₀_gt ha
  have hS_lt : S < a := lt_of_le_of_lt (le_max_left _ _) hmax_lt
  have hmh_le : (m : ℝ) * 1 ≤ a := (le_max_right _ _).trans hmax_lt.le
  refine ⟨lt_of_le_of_lt hS hS_lt, hS_lt.le, ?_, fun {t} ht => ((hall ha).2 ht).1⟩
  rw [homogProblem_totalShift]; exact hmh_le

/-- **`(1) → (2)`**: a uniform Cardy product floor (indeed, the floor at a single charge `a ≥ a₀`)
forces `λ({0}) > 0` and `A(x) > 0` for all `x > 0`. -/
theorem isLaplacePositive_of_uniformFloor {w : ℕ} (hw : 1 ≤ w) {S : ℝ} (hS : 0 ≤ S)
    {lam : SignedMeasure ℝ} (hsupp : lam.totalVariation (Icc 0 S)ᶜ = 0)
    (h1 : HasUniformCardyFloor w S lam) :
    IsLaplacePositive lam := by
  obtain ⟨Q₀, d, a₀, hQw, hd, hall⟩ := h1
  obtain ⟨ha_pos, hS_le, hQ_le, hfl⟩ := hall (le_refl a₀)
  let D : DominatedSource :=
    { w := w
      hw := hw
      S := S
      hS := hS
      lam := lam
      hsupp := hsupp
      Q₀ := Q₀
      hQ₀_w := hQw
      d := d
      hd := hd
      a := a₀
      ha_pos := ha_pos
      hS_le := hS_le
      hQ₀_le := hQ_le
      hfloor := fun t ht => hfl ht }
  exact D.pmix_floor_necessity_dom

/-- **Proposition PM-S0 (`pmix:floor-criterion`), `(1) ↔ (2)`**
(`positive_mixtures.tex:590–598`): for any finite real signed Borel measure `λ` supported on
`[0, S]` (`0 ≤ S`) and integer weight `w ≥ 1`, existence of a uniform comparison product floor for
all sufficiently large charges `a` is equivalent to `λ({0}) > 0` and `A(x) > 0` (`x > 0`). -/
theorem pmix_floor_criterion_dom (w : ℕ) (hw : 1 ≤ w) {S : ℝ} (hS : 0 ≤ S)
    (lam : SignedMeasure ℝ) (hsupp : lam.totalVariation (Icc 0 S)ᶜ = 0) :
    HasUniformCardyFloor w S lam ↔ IsLaplacePositive lam :=
  ⟨isLaplacePositive_of_uniformFloor hw hS hsupp, fun h2 =>
    hasUniformCardyFloor_of_twoSided hS (pmix_floor_two_sided_dom w hw hS lam hsupp h2)⟩

/-- **Proposition PM-S0 (`pmix:floor-criterion`), full `(1) ⇔ (2) ⇔ (3)` equivalence**
(`positive_mixtures.tex:590–608, 140`): for any compactly supported finite real signed Borel
measure `λ` on `[0, S]` (`0 ≤ S`) and integer weight `w ≥ 1`,
(1) uniform Cardy product floor `HasUniformCardyFloor w S lam`,
(2) real-temperature positivity `IsLaplacePositive lam`, and
(3) two-sided coefficientwise/pointwise comparison and `t^{m+w-1}` floor
`HasTwoSidedComparison w hw S lam`
are all equivalent. -/
theorem pmix_floor_equiv_dom (w : ℕ) (hw : 1 ≤ w) {S : ℝ} (hS : 0 ≤ S)
    (lam : SignedMeasure ℝ) (hsupp : lam.totalVariation (Icc 0 S)ᶜ = 0) :
    (HasUniformCardyFloor w S lam ↔ IsLaplacePositive lam) ∧
    (IsLaplacePositive lam ↔ HasTwoSidedComparison w hw S lam) ∧
    (HasUniformCardyFloor w S lam ↔ HasTwoSidedComparison w hw S lam) := by
  have h12 : HasUniformCardyFloor w S lam ↔ IsLaplacePositive lam :=
    pmix_floor_criterion_dom w hw hS lam hsupp
  have h23 : IsLaplacePositive lam ↔ HasTwoSidedComparison w hw S lam :=
    ⟨pmix_floor_two_sided_dom w hw hS lam hsupp,
      fun h3 => h12.mp (hasUniformCardyFloor_of_twoSided hS h3)⟩
  exact ⟨h12, h23, h12.trans h23⟩

/-- **Fixed-charge vs uniform floor equivalence** (`positive_mixtures.tex:614`,
`dual_spectrum.tex:38–45`): existence of a `DominatedSource` structure at **one** admissible charge
`a` is equivalent to `IsLaplacePositive lam` (and hence to the uniform floor for all large `a`). -/
theorem pmix_floor_fixed_charge_iff_dom (w : ℕ) (hw : 1 ≤ w) {S : ℝ} (hS : 0 ≤ S)
    (lam : SignedMeasure ℝ) (hsupp : lam.totalVariation (Icc 0 S)ᶜ = 0) :
    (∃ D : DominatedSource, D.w = w ∧ D.S = S ∧ D.lam = lam) ↔ IsLaplacePositive lam := by
  constructor
  · rintro ⟨D, -, -, rfl⟩
    exact D.pmix_floor_necessity_dom
  · intro hlp
    obtain ⟨Q₀, d, a₀, hQw, hd, hall⟩ :=
      (pmix_floor_criterion_dom w hw hS lam hsupp).mpr hlp
    obtain ⟨ha_pos, hS_le, hQ_le, hfl⟩ := hall (le_refl a₀)
    exact ⟨⟨w, hw, S, hS, lam, hsupp, Q₀, hQw, d, hd, a₀, ha_pos, hS_le, hQ_le,
      fun t ht => hfl ht⟩, rfl, rfl, rfl⟩

/-- **`DominatedSource` family constructor from `IsLaplacePositive`** (`pmix:floor-criterion`,
sufficiency, `h = 1`): produces comparison data `(Q₀, d, a₀)` and a `DominatedSource` at every
charge `a ≥ a₀`. -/
theorem exists_dominatedSource_family_of_criterion (w : ℕ) (hw : 1 ≤ w) {S : ℝ} (hS : 0 ≤ S)
    (lam : SignedMeasure ℝ) (hsupp : lam.totalVariation (Icc 0 S)ᶜ = 0)
    (hlp : IsLaplacePositive lam) :
    ∃ (Q₀ : FixedWeightProblem) (d a₀ : ℝ),
      Q₀.w = w ∧ 0 < d ∧ max S (Q₀.m : ℝ) < a₀ ∧
      ∀ {a : ℝ}, a₀ ≤ a →
        ∃ D : DominatedSource,
          D.w = w ∧ D.S = S ∧ D.lam = lam ∧ D.Q₀ = Q₀ ∧ D.d = d ∧ D.a = a := by
  obtain ⟨m, -, -, -, htwo⟩ := pmix_floor_two_sided_dom w hw hS lam hsupp hlp
  obtain ⟨d, _, _, a₀, hd, -, -, ha₀_gt, hall⟩ := htwo (h := 1) one_pos
  let Q₀ := homogProblem w hw m 1 one_pos
  have ha₀_gt' : max S (Q₀.m : ℝ) < a₀ := by
    simpa only [homogProblem_m, mul_one, Q₀] using ha₀_gt
  refine ⟨Q₀, d, a₀, rfl, hd, ha₀_gt', fun {a} ha => ?_⟩
  have hmax_lt : max S (Q₀.m : ℝ) < a := lt_of_lt_of_le ha₀_gt' ha
  have hS_lt : S < a := lt_of_le_of_lt (le_max_left _ _) hmax_lt
  have hm_le : (Q₀.m : ℝ) ≤ a := (le_max_right _ _).trans hmax_lt.le
  have hQ_shift : Q₀.totalShift ≤ a := by
    show (homogProblem w hw m 1 one_pos).totalShift ≤ a
    rw [homogProblem_totalShift, mul_one]; exact hm_le
  exact ⟨⟨w, hw, S, hS, lam, hsupp, Q₀, rfl, d, hd, a, lt_of_le_of_lt hS hS_lt, hS_lt.le,
    hQ_shift, fun t ht => ((hall ha).2 ht).1⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 4. Atomic `floor_criterion` re-derived as a corollary via `DominatedSource.ofFloorAt` -/

/-- Re-derivation of the atomic `Mixtures.floor_criterion` (`FloorSufficiency.lean`) from the
general Borel signed-measure theorem `pmix_floor_criterion_dom` and `DominatedSource.ofFloorAt`. -/
theorem floor_criterion_of_dom (src : ShiftSource) :
    (∃ (F : FloorData src) (a₀ : ℝ), ∀ {a : ℝ}, a₀ ≤ a → F.At a) ↔
      0 < src.zeroMass ∧ ∀ x : ℝ, 0 < x → 0 < src.ampl x := by
  constructor
  · rintro ⟨F, a₀, hat⟩
    exact DominatedSource.ofFloorAt_criterion (Fl := F) (hat (le_refl a₀))
  · rintro ⟨hZ, hA⟩
    set S : ℝ := ∑ j, src.shift j
    have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => src.hshift j
    have hshiftS : src.ShiftLE S := fun j =>
      Finset.single_le_sum (f := src.shift) (fun i _ => src.hshift i) (Finset.mem_univ j)
    have hsupp : src.lam.totalVariation (Icc 0 S)ᶜ = 0 :=
      src.lam_totalVariation_compl hshiftS
    have hlp : IsLaplacePositive src.lam :=
      ⟨by rwa [src_lam_zero], fun x hx => by rw [src_lamAmp]; exact hA x hx⟩
    obtain ⟨Q₀, d, a₀, hQw, hd, hall⟩ :=
      (pmix_floor_criterion_dom src.w src.hw hS src.lam hsupp).mpr hlp
    let F : FloorData src := ⟨Q₀.m, Q₀.μ, Q₀.hμ, d, hd⟩
    have hprob_eq : F.prob = Q₀ := by
      cases Q₀
      dsimp only [FloorData.prob, F] at hQw ⊢
      subst hQw
      rfl
    refine ⟨F, a₀, fun {a} ha => ?_⟩
    obtain ⟨ha_pos, hS_le, hQ_le, hfl⟩ := hall ha
    refine ⟨ha_pos, fun j => (hshiftS j).trans hS_le, ?_, fun t ht => ?_⟩
    · rw [hprob_eq]; exact hQ_le
    · rw [hprob_eq, ← src_lamCardyV]
      exact hfl ht

end FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.pmix_floor_two_sided_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.pmix_floor_two_sided_dom

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.pmix_floor_criterion_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.pmix_floor_criterion_dom

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.pmix_floor_equiv_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.pmix_floor_equiv_dom

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.pmix_floor_fixed_charge_iff_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.pmix_floor_fixed_charge_iff_dom

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.floor_criterion_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.floor_criterion_of_dom
