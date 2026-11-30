module

public import FormalResearch.ModularBootstrap.Mixtures.FloorQ0

/-!
# PM-S0 sufficiency: the two-sided comparison and the `CommonSource` constructor
(`positive_mixtures.tex` Proposition PM-S0, `pmix:floor-criterion`)

* `two_sided`: two atomic profiles with the same first-nonzero-moment index `m` are comparable
  coefficientwise, `d U' ≤ U ≤ D U'` for all `k` and all `a ≥ a₀` (small range `k ≤ δ a` from `exists_small`,
  middle and large range `k ≥ δ a` from `large_lower` and `abs_U_le`).
* `ShiftSource.coefU`, `cardyV_eq_tsum`: the Bessel-series coefficients
  `V_a(t)/(2πt)^{w-1} = ∑_k (4π² t)^k/(k! (k+w-1)!) ∑_j coef_j (a - shift_j)^k`; coefficientwise
  comparison implies comparison of the Cardy weights (`cardyV_le_of_coefU`).
* `exists_floor_two_sided` (**internal assembly**, then the headlines in `FloorCriterion`).
-/

@[expose] public section

open Finset Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures.FloorCriterion

open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Mixtures

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Two-sided comparison of atomic profiles with the same moment order** (PM-S0, three ranges). -/
theorem two_sided {c r : ι → ℝ} {R : ℝ} {c' r' : κ → ℝ} {R' : ℝ} {m : ℕ}
    (P : Profile c r R m) (P' : Profile c' r' R' m) :
    ∃ d D a₀ : ℝ, 0 < d ∧ 0 < D ∧ 0 < a₀ ∧ ∀ {a : ℝ}, a₀ ≤ a → ∀ k : ℕ,
      d * U c' r' a k ≤ U c r a k ∧ U c r a k ≤ D * U c' r' a k := by
  obtain ⟨δ₁, hδ₁, hs⟩ := exists_small P.hR P.hr P.hm P.hb
  obtain ⟨δ₂, hδ₂, hs'⟩ := exists_small P'.hR P'.hr P'.hm P'.hb
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨c₀, hc₀, a₁, ha₁, hl⟩ := large_lower P.hR P.hr P.hZ P.hg hδ
  obtain ⟨c₀', hc₀', a₂, ha₂, hl'⟩ := large_lower P'.hR P'.hr P'.hZ P'.hg hδ
  set b : ℝ := (-1) ^ m * mom c r m with hbdef
  set b' : ℝ := (-1) ^ m * mom c' r' m with hb'def
  have hb : 0 < b := P.hb
  have hb' : 0 < b' := P'.hb
  have hT : 0 ≤ tvOf c := tvOf_nonneg c
  have hT' : 0 ≤ tvOf c' := tvOf_nonneg c'
  refine ⟨min (b / (3 * b')) (c₀ / (tvOf c' + 1)), max (3 * b / b') ((tvOf c + 1) / c₀'),
    max (max a₁ a₂) (max (R + 1) (R' + 1)), lt_min (by positivity) (by positivity),
    lt_max_of_lt_left (by positivity), lt_max_of_lt_left (lt_max_of_lt_left ha₁), ?_⟩
  intro a ha k
  have haa₁ : a₁ ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha
  have haa₂ : a₂ ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
  have haR : R + 1 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have haR' : R' + 1 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have ha0 : 0 < a := by linarith [P.hR]
  have hU : U c r a k ≤ tvOf c := (le_abs_self _).trans (abs_U_le P.hr (by linarith) ha0 k)
  have hU' : U c' r' a k ≤ tvOf c' := (le_abs_self _).trans (abs_U_le P'.hr (by linarith) ha0 k)
  by_cases hk : (k : ℝ) ≤ min δ₁ δ₂ * a
  · have hk1 : (k : ℝ) ≤ δ₁ * a := hk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha0.le)
    have hk2 : (k : ℝ) ≤ δ₂ * a := hk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha0.le)
    obtain ⟨hlo, hup⟩ := hs ha0 k hk1
    obtain ⟨hlo', hup'⟩ := hs' ha0 k hk2
    set B := Bn m a k with hB
    have hB0 : 0 ≤ B := Bn_nonneg m ha0 k
    have hU'0 : 0 ≤ U c' r' a k := le_trans (by positivity) hlo'
    constructor
    · calc min (b / (3 * b')) (c₀ / (tvOf c' + 1)) * U c' r' a k
          ≤ b / (3 * b') * U c' r' a k :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hU'0
        _ ≤ b / (3 * b') * (3 * b' / 2 * B) :=
            mul_le_mul_of_nonneg_left hup' (by positivity)
        _ = b / 2 * B := by field_simp
        _ ≤ U c r a k := hlo
    · calc U c r a k ≤ 3 * b / 2 * B := hup
        _ ≤ 3 * b / 2 * (2 * U c' r' a k / b') := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [le_div_iff₀ hb']; nlinarith
        _ = 3 * b / b' * U c' r' a k := by field_simp
        _ ≤ max (3 * b / b') ((tvOf c + 1) / c₀') * U c' r' a k :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hU'0
  · push Not at hk
    have hkδ : min δ₁ δ₂ * a ≤ k := hk.le
    have h1 := hl haa₁ k hkδ
    have h2 := hl' haa₂ k hkδ
    constructor
    · calc min (b / (3 * b')) (c₀ / (tvOf c' + 1)) * U c' r' a k
          ≤ c₀ / (tvOf c' + 1) * U c' r' a k :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (le_trans hc₀'.le h2)
        _ ≤ c₀ / (tvOf c' + 1) * (tvOf c' + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = c₀ := by field_simp
        _ ≤ U c r a k := h1
    · calc U c r a k ≤ tvOf c := hU
        _ ≤ tvOf c + 1 := by linarith
        _ = (tvOf c + 1) / c₀' * c₀' := by field_simp
        _ ≤ (tvOf c + 1) / c₀' * U c' r' a k :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ max (3 * b / b') ((tvOf c + 1) / c₀') * U c' r' a k :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (le_trans hc₀'.le h2)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.FloorCriterion.two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FloorCriterion.two_sided

end FormalResearch.ModularBootstrap.Mixtures.FloorCriterion
