module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL8Final
public import FormalResearch.ModularBootstrap.Spin.SpinZFiniteBC
public import FormalResearch.ModularBootstrap.Spin.SpinZWider
public import FormalResearch.ModularBootstrap.Integrality.Lattice.LatReserve

/-!
# SPIN-Z Part L: the downstream corollaries from the enclosure inputs

With `spinZSlackL8_of_enclosures` and `spinZLowerBound_of_enclosures` (`SpinZL8Final`, Theorem L.8)
the results that were stated under the hypothesis `SpinZLowerBound` or `SpinZSlackL8` hold from the
two enclosure structures `SpinZAuxEnclosure` and `SpinZEnclosures` alone.  Each statement below is the
statement of the `_of_lower` / `hSlack` version, with that hypothesis replaced by the enclosures:

* `isl_main_of_enclosures` (`isl:main`, test class `B`, every `η ≥ 0`, with attainment),
  `isl_main_Abar_of_enclosures` (`isl:main`, `C = Abar`, `0 ≤ η < 1/2`);
* `isl_finite_a_of_enclosures`, `isl_finite_b_of_enclosures`, `isl_finite_c_of_enclosures`
  (`isl:finite`(a)-(c));
* `int5_lat_reserve_of_enclosures`, `int6_exists_int_spectrum_of_enclosures`,
  `int6_exists_swap_int_spectrum_of_enclosures`, `int6_int_spin_of_enclosures`,
  `int6_int_spin_tendsto_of_enclosures`, `int6_airy_quadrature_tower_of_enclosures`
  (Theorems INT-5 and INT-6, `int:int-spin-eq`).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal Real FourierTransform RealInnerProductSpace

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.Spin

theorem isl_main_of_enclosures (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) {η : ℝ} (hη : 0 ≤ η) :
    ∃ Cp : ℝ, ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤ spinDeltaInt c ∧
      spinDeltaInt c ≤
        spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ∧
      spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ≤
        virasoroProblem.Delta_best (c - 1) ∧
      virasoroProblem.Delta_best (c - 1) ≤
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp ∧
      IsGreatest {τ : ℝ | 0 < τ ∧ Nonempty (SpinCrossingMeasureOn ((c - 1) / 12)
          ((∅ : Set (ℝ × ℝ)) ∪ spinConeSlice (spinIntSet ((c - 1) / 12) η) τ))}
        (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ∅) ∧
      ∃ meas : SpinCrossingMeasureOn ((c - 1) / 12) ((∅ : Set (ℝ × ℝ)) ∪
          spinConeSlice (spinIntSet ((c - 1) / 12) η)
            (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ∅)),
        IsSwapInvariantMeasure meas.ν :=
  isl_main_of_lower (spinZLowerBound_of_enclosures E E') hη

theorem isl_main_Abar_of_enclosures (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1 / 2) :
    ∃ Cp : ℝ, ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤ spinDeltaInt c ∧
      spinDeltaInt c ≤
        (c - 1) / 12 + spinWiderIntThr (SpinTestClass ((c - 1) / 12)) ((c - 1) / 12) η ∧
      (c - 1) / 12 + spinWiderIntThr (SpinTestClass ((c - 1) / 12)) ((c - 1) / 12) η ≤
        spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ∧
      spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) η) ≤
        virasoroProblem.Delta_best (c - 1) ∧
      virasoroProblem.Delta_best (c - 1) ≤
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp :=
  isl_main_Abar_of_lower (spinZLowerBound_of_enclosures E E') hη0 hη1

theorem isl_finite_a_of_enclosures (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ Cp : ℝ, ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      (∀ τ : ℝ, 0 < τ →
        Nonempty (SpinCrossingMeasureOn ((c - 1) / 12)
          (spinConeSlice (spinIntSet ((c - 1) / 12) (1 / 2)) τ)) →
        (c - 1) / 12 + τ ≤ virasoroProblem.Delta_best (c - 1)) ∧
      IsGreatest {τ : ℝ | 0 < τ ∧ Nonempty (SpinCrossingMeasureOn ((c - 1) / 12)
          (spinConeSlice (spinIntSet ((c - 1) / 12) (1 / 2)) τ))}
        (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) (1 / 2)) ∅) ∧
      (∃ meas : SpinCrossingMeasureOn ((c - 1) / 12)
          (spinConeSlice (spinIntSet ((c - 1) / 12) (1 / 2))
            (spinCertifiedThr ((c - 1) / 12) (spinIntSet ((c - 1) / 12) (1 / 2)) ∅)),
        IsSwapInvariantMeasure meas.ν) ∧
      (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤
        spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) (1 / 2)) ∧
      spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) (1 / 2)) ≤
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp :=
  isl_finite_a_of_lower (spinZLowerBound_of_enclosures E E')

theorem isl_finite_b_of_enclosures (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c → ∀ N : ℕ,
      ENNReal.ofReal ((c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3)) ≤
        ENNReal.ofReal ((c - 1) / 12) +
          spinLagThrN ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∅ N :=
  isl_finite_b_of_lower (spinZLowerBound_of_enclosures E E')

theorem isl_finite_c_of_enclosures (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ Cp : ℝ, ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      Tendsto (fun N : ℕ => ENNReal.ofReal ((c - 1) / 12) +
          spinLagThrN ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∅ N) atTop
        (𝓝 (ENNReal.ofReal (spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0)))) ∧
      (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤
        spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ∧
      spinDeltaBestReal ((c - 1) / 12) (spinIntSet ((c - 1) / 12) 0) ≤
        (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp :=
  isl_finite_c_of_lower (spinZLowerBound_of_enclosures E E')

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isl_main_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isl_main_of_enclosures

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isl_main_Abar_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isl_main_Abar_of_enclosures

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isl_finite_a_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isl_finite_a_of_enclosures

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isl_finite_b_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isl_finite_b_of_enclosures

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.isl_finite_c_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isl_finite_c_of_enclosures

end FormalResearch.ModularBootstrap.Spin.SpinZ

namespace FormalResearch.ModularBootstrap.Integrality.Lattice

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.LP
open FormalResearch.ModularBootstrap.Integrality
open FormalResearch.ModularBootstrap.Spin
open FormalResearch.ModularBootstrap.Spin.SpinZ
open FormalResearch.ModularBootstrap.Upper.Rigidity

theorem int5_lat_reserve_of_enclosures (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      let a := (c - 1) / 12
      let Tε := spinZGapThr c ε
      ∃ meas0 : Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone Tε),
        Spin.IsSwapInvariantMeasure meas0.ν ∧
        ENNReal.ofReal (a ^ (-42 : ℝ)) •
          (Spin.SpinZ.muPlus a).restrict (Spin.integerSpinCone Tε) ≤ meas0.ν ∧
        (∀ {β₀ : ℝ}, 0 < β₀ → β₀ ≤ 1 / 2 → Duality.t0 β₀ ≤ Tε →
          ∫ p : ℝ × ℝ, Duality.hMaj a β₀ (p.1 + p.2) ∂meas0.ν = Duality.dualC0 a β₀) :=
  int5_lat_reserve (spinZSlackL8_of_enclosures E E')

theorem int6_exists_int_spectrum_of_enclosures (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      let a := (c - 1) / 12
      let Tε := spinZGapThr c ε
      ∃ meas : Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone Tε),
        IsIntegerCounting meas.ν ∧
        (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
          Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2))) meas.ν) :=
  int6_exists_int_spectrum (spinZSlackL8_of_enclosures E E')

theorem int6_exists_swap_int_spectrum_of_enclosures (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
      let a := (c - 1) / 12
      let Tε := spinZGapThr c ε
      ∃ meas : Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone Tε),
        IsIntegerCounting meas.ν ∧ Spin.IsSwapInvariantMeasure meas.ν ∧
        (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
          Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2))) meas.ν) :=
  int6_exists_swap_int_spectrum (spinZSlackL8_of_enclosures E E')

theorem int6_int_spin_of_enclosures (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) {η : ℝ} (hη : 0 ≤ η) :
    ∃ Cp : ℝ,
      (∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, ∀ c : ℝ, c₀ ≤ c →
        let a := (c - 1) / 12
        let Ω₀ := Spin.SpinZ.spinIntSet a 0
        let Ωη := Spin.SpinZ.spinIntSet a η
        (c - 1) / lambdaV + (Aopt - ε) * (c - 1) ^ ((1 : ℝ) / 3) ≤
          Spin.spinDeltaBestSymInt a Ω₀ ∧
        Spin.spinDeltaBestSymInt a Ω₀ ≤ Spin.spinDeltaBestSymInt a Ωη ∧
        Spin.spinDeltaBestSymInt a Ω₀ ≤ Spin.spinDeltaBestInt a Ω₀ ∧
        Spin.spinDeltaBestInt a Ω₀ ≤ Spin.spinDeltaBestInt a Ωη ∧
        Spin.spinDeltaBestSymInt a Ωη ≤ Spin.spinDeltaBestInt a Ωη ∧
        Spin.spinDeltaBestInt a Ωη ≤ Spin.spinDeltaBestReal a Ωη ∧
        Spin.spinDeltaBestReal a Ωη ≤ virasoroProblem.Delta_best (c - 1) ∧
        virasoroProblem.Delta_best (c - 1) ≤
          (c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3) + Cp) ∧
      (∃ c₁ : ℝ, ∀ c : ℝ, c₁ ≤ c →
        let a := (c - 1) / 12
        let Ωη := Spin.SpinZ.spinIntSet a η
        IsGreatest (Spin.spinConstrainedIntGaps a Ωη) (Spin.spinConstrainedIntThreshold a Ωη) ∧
        IsGreatest (Spin.spinConstrainedSymIntGaps a Ωη) (Spin.spinConstrainedSymIntThreshold a Ωη)) :=
  int6_int_spin (spinZSlackL8_of_enclosures E E') hη

theorem int6_int_spin_tendsto_of_enclosures (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) {η : ℝ} (hη : 0 ≤ η) :
    Tendsto (fun c : ℝ =>
      (Spin.spinDeltaBestInt ((c - 1) / 12) (Spin.SpinZ.spinIntSet ((c - 1) / 12) η) -
        ((c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3))) / (c - 1) ^ ((1 : ℝ) / 3))
      atTop (𝓝 0) ∧
    Tendsto (fun c : ℝ =>
      (Spin.spinDeltaBestSymInt ((c - 1) / 12) (Spin.SpinZ.spinIntSet ((c - 1) / 12) η) -
        ((c - 1) / lambdaV + Aopt * (c - 1) ^ ((1 : ℝ) / 3))) / (c - 1) ^ ((1 : ℝ) / 3))
      atTop (𝓝 0) :=
  int6_int_spin_tendsto (spinZSlackL8_of_enclosures E E') hη

theorem int6_airy_quadrature_tower_of_enclosures (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    (∀ (cSeq τSeq : ℕ → ℝ),
      Tendsto cSeq atTop atTop →
      (∀ j, 25 ≤ cSeq j) →
      (∀ j, 0 < τSeq j) →
      GapCondition (fun j => cSeq j - 1) τSeq →
      ∀ (meas : ∀ j, Spin.SpinCrossingMeasureOn ((cSeq j - 1) / 12) (Spin.integerSpinCone (τSeq j))),
        SigmaConclusion (fun j =>
          spectralMeasure virasoroProblem (cSeq j - 1) (Spin.spinRadMarginal (meas j).ν))) ∧
    (∀ (cSeq : ℕ → ℝ),
      Tendsto cSeq atTop atTop →
      (∀ j, 25 ≤ cSeq j) →
      ∃ (j₀ : ℕ) (τSeq : ℕ → ℝ)
        (meas : ∀ j, Spin.SpinCrossingMeasureOn ((cSeq (j + j₀) - 1) / 12)
          (Spin.integerSpinCone (τSeq j))),
        (∀ j, 0 < τSeq j) ∧
        (∀ j, IsIntegerCounting (meas j).ν ∧ Spin.IsSwapInvariantMeasure (meas j).ν) ∧
        GapCondition (fun j => cSeq (j + j₀) - 1) τSeq ∧
        SigmaConclusion (fun j =>
          spectralMeasure virasoroProblem (cSeq (j + j₀) - 1) (Spin.spinRadMarginal (meas j).ν))) :=
  int6_airy_quadrature_tower (spinZSlackL8_of_enclosures E E')

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int5_lat_reserve_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int5_lat_reserve_of_enclosures

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_exists_int_spectrum_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int6_exists_int_spectrum_of_enclosures

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_exists_swap_int_spectrum_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int6_exists_swap_int_spectrum_of_enclosures

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_int_spin_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int6_int_spin_of_enclosures

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_int_spin_tendsto_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int6_int_spin_tendsto_of_enclosures

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_airy_quadrature_tower_of_enclosures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int6_airy_quadrature_tower_of_enclosures

end FormalResearch.ModularBootstrap.Integrality.Lattice
