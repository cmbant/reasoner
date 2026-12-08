module

public import FormalResearch.ModularBootstrap.Integrality.Atom
public import FormalResearch.ModularBootstrap.Integrality.ChebFiltered
public import FormalResearch.ModularBootstrap.Integrality.IntMainShell
public import FormalResearch.ModularBootstrap.Integrality.IntegerObstruction
public import FormalResearch.ModularBootstrap.Integrality.ReserveMeasure
public import FormalResearch.ModularBootstrap.Integrality.IntMainSrc

/-!
# The integrality gap bound (`int:main`, Theorem INT-3) at fixed weight `(H_w)`

`CFT/modular_bootstrap/paper/integrality.tex`, Theorem INT-3 (`int:main`), gap bound
`0 ≤ Δ_best^ℝ - Δ_best^ℤ ≤ C c̃^{17/6} (log c̃)^{-2} exp(-L(ξ_*) c̃ - Γ_* c̃^{1/3})`,
`L(ξ_*) = (2/3) arsinh 1`, `Γ_* = π A_opt/ξ_*`.

Derived directly from the source-level theorem `Integrality.int_main_gap_src`
(`Integrality/IntMainSrc.lean`) instantiated at `fixedWeightCommonSource prob`
(re-exported here alongside `sufficientMomentFloor_cheb_filtered`, `int_atom_fixedWeight_filtered`,
and `fixedWeight_cardyDensity_lower`). For positive finite mixtures and Laplace-positive signed
sources see `int_main_gap_mixture` and `int_main_gap_dominated` in `Integrality/IntMainSrc.lean`;
for the five-term agreement at fixed `(w, Q)` see `FiveTerm/IntMainFiveTerm.lean`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set Finset
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Bessel
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.FixedWeight

/-- **Theorem INT-1 (`int:atom`)** at fixed weight `(H_w)` with the quadratic floor `640 (M+1)²`
(`int:cheb`): the analogue of `int_atom_fixedWeight` for the paper's floor `C_filt (M+1)²`. -/
theorem int_atom_fixedWeight_filtered (prob : FixedWeightProblem) :
    ∃ K a₁ : ℝ, 0 < K ∧ max (max prob.totalShift 1) 24 ≤ a₁ ∧
      ∀ {a T δ : ℝ}, a₁ ≤ a → a / 8 ≤ T → 0 < δ → δ ≤ 1 →
        ∀ (meas : AdmissibleCrossingMeasure prob a), meas.ν (Ici T)ᶜ = 0 →
        (ENNReal.ofReal δ •
          (volume.withDensity fun t => ENNReal.ofReal (prob.cardyDensity a t)).restrict (Ici T) ≤
            meas.ν) →
        ∀ (M : ℕ → ℕ), (∀ k, 1 ≤ M k) →
          (∀ k : ℕ, 1 ≤ k →
            let B_prev := T + ((k - 1 : ℕ) : ℝ)
            let B_next := T + ((k + 1 : ℕ) : ℝ)
            let H_k := a + B_next + Real.log (1 / δ) + (prob.w : ℝ)
            let P_k := a * B_prev
            K * H_k / Real.log P_k ≤ (M k : ℝ)) →
          (∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, T + ((k - 1 : ℕ) : ℝ) ≤ s →
            640 * ((M k : ℝ) + 1) ^ 2 ≤ (δ / 8) * prob.cardyDensity a s) →
          ∃ measZ : AdmissibleCrossingMeasure prob a,
            measZ.ν (Ici T)ᶜ = 0 ∧ IsIntegerCounting measZ.ν := by
  obtain ⟨K, a₁, hK, ha₁, hmain⟩ :=
    int_atom_common (fixedWeightCommonSource prob) sufficientMomentFloor_cheb_filtered
  refine ⟨K, a₁, hK, ha₁, fun {a T δ} ha hT hδ0 hδ1 meas hsupp hres M hM1 hM_ord hM_fl => ?_⟩
  let smeas : SourceCrossingMeasure (fixedWeightCommonSource prob).src a :=
    { ν := meas.ν
      supp_nonneg := meas.supp_nonneg
      finite_laplace := meas.finite_laplace
      crossing := fun {β} hβ => by simpa [fixedWeightCommonSource] using meas.crossing hβ }
  obtain ⟨smeasZ, hsZ_supp, hsZ_cnt⟩ :=
    hmain ha hT hδ0 hδ1 smeas hsupp
      (by simpa only [fixedWeightCommonSource, ofProblem_cardyDensity] using hres) M hM1 hM_ord
      (by simpa only [fixedWeightCommonSource, ofProblem_cardyDensity] using hM_fl)
  exact ⟨⟨smeasZ.ν, smeasZ.supp_nonneg, smeasZ.finite_laplace,
    fun {β} hβ => by simpa [fixedWeightCommonSource] using smeasZ.crossing hβ⟩, hsZ_supp, hsZ_cnt⟩

/-- The uniform Cardy density lower bound `int:rho-lower` for a fixed-weight problem. -/
theorem fixedWeight_cardyDensity_lower (prob : FixedWeightProblem) :
    ∃ c_vac a_star : ℝ, 0 < c_vac ∧ 8 ≤ a_star ∧ ∀ {a t : ℝ}, a_star ≤ a → a / 8 ≤ t →
      c_vac * rhoLowerCore prob.w a t ≤ prob.cardyDensity a t := by
  obtain ⟨c_vac, a_star, hc, ha, h⟩ :=
    commonSource_cardyDensity_lower (fixedWeightCommonSource prob)
  exact ⟨c_vac, a_star, hc, (le_max_right _ _).trans ha, fun {a t} h1 h2 => by
    simpa only [fixedWeightCommonSource, ofProblem_cardyDensity, ofProblem_w] using h h1 h2⟩

/-- Bridge between `constrainedIntGapsS` of `ShiftSource.ofProblem prob` and
`constrainedIntGaps prob`. -/
lemma ofProblem_constrainedIntGaps (prob : FixedWeightProblem) (cTilde : ℝ) (F : Set ℝ) :
    constrainedIntGapsS (ShiftSource.ofProblem prob) cTilde F =
      constrainedIntGaps prob cTilde F := by
  ext τ
  simp only [constrainedIntGapsS, constrainedIntGaps, mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨smeas, hsupp, hcnt⟩
    exact ⟨⟨smeas.ν, smeas.supp_nonneg, smeas.finite_laplace,
      fun {β} hβ => by simpa using smeas.crossing hβ⟩, hsupp, hcnt⟩
  · rintro ⟨meas, hsupp, hcnt⟩
    exact ⟨⟨meas.ν, meas.supp_nonneg, meas.finite_laplace,
      fun {β} hβ => by simpa using meas.crossing hβ⟩, hsupp, hcnt⟩

/-- Bridge between `constrainedIntThresholdS` of `ShiftSource.ofProblem prob` and
`constrainedIntThreshold prob`. -/
lemma ofProblem_constrainedIntThreshold (prob : FixedWeightProblem) (cTilde : ℝ) (F : Set ℝ) :
    constrainedIntThresholdS (ShiftSource.ofProblem prob) cTilde F =
      constrainedIntThreshold prob cTilde F := by
  unfold constrainedIntThresholdS constrainedIntThreshold
  rw [ofProblem_constrainedIntGaps]

/-- Bridge between `constrainedDeltaBestIntS` of `ShiftSource.ofProblem prob` and
`constrainedDeltaBestInt prob`. -/
lemma ofProblem_constrainedDeltaBestInt (prob : FixedWeightProblem) (cTilde : ℝ) (F : Set ℝ) :
    constrainedDeltaBestIntS (ShiftSource.ofProblem prob) cTilde F =
      constrainedDeltaBestInt prob cTilde F := by
  unfold constrainedDeltaBestIntS constrainedDeltaBestInt
  rw [ofProblem_constrainedIntThreshold]

/-- **Theorem INT-3 (`int:main`), gap bound, at fixed weight `(H_w)`.**  There are `C > 0` and
`c̃₂ > 0` (depending only on `prob`) such that for every `c̃ ≥ c̃₂`,
`0 ≤ Δ_best^ℝ(c̃) - Δ_best^ℤ(c̃) ≤ C c̃^{17/6} (log c̃)^{-2} exp(-L(ξ_*) c̃ - Γ_* c̃^{1/3})`
with `L(ξ_*) = (2/3) arsinh 1` and `Γ_* = π A_opt/ξ_*`. Derived directly from
`int_main_gap_src (fixedWeightCommonSource prob)`. -/
theorem int_main_gap (prob : FixedWeightProblem) :
    ∃ C c₂ : ℝ, 0 < C ∧ 0 < c₂ ∧ ∀ {c : ℝ}, c₂ ≤ c →
      0 ≤ prob.Delta_best c - constrainedDeltaBestInt prob c ∅ ∧
      prob.Delta_best c - constrainedDeltaBestInt prob c ∅ ≤
        C * (c ^ ((17 : ℝ) / 6) / (Real.log c) ^ 2) *
          Real.exp (-((2 / 3 * Real.arsinh 1) * c + (π * Aopt / xiStar) * c ^ ((1 : ℝ) / 3))) := by
  obtain ⟨C, c₂, hC, hc₂, h⟩ := int_main_gap_src (fixedWeightCommonSource prob)
  refine ⟨C, c₂, hC, hc₂, fun {c} hc => ?_⟩
  simpa only [fixedWeightCommonSource, ofProblem_Delta_best, ofProblem_constrainedDeltaBestInt]
    using h hc

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_atom_fixedWeight_filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_atom_fixedWeight_filtered

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_main_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_main_gap

end FormalResearch.ModularBootstrap.Integrality
