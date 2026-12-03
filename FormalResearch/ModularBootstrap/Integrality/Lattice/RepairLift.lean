module

public import FormalResearch.ModularBootstrap.Integrality.Lattice.ExteriorDomination

/-!
# Lifted composite repairs on `LatticeCone T` and `ShellSetup.CellStep` (`int:int-spin`, `int:shell-inv`)

Paper: `CFT/modular_bootstrap/paper/integrality_lattice.tex`, proof of Theorem INT-6
(`int:int-spin`), paragraph *Repairs and exterior estimates* (lines 206--222);
`CFT/modular_bootstrap/paper/integrality.tex`, Proposition INT-S (`int:shell-inv`).
Design: `CFT/modular_bootstrap/notes/INT6_LEAN_PATH.md`, package 5.

For a `LatticePreRepairStep` at stage `j` (`B = T + (j + 2)`) and each active spin row
`J₀ ∈ activeRows T j`, this module lifts the positive and negative parts of the exterior
composite repair `r̃_{B,J}[η_{J₀}](E) dω_J(E)` above `B` (`E > B`) to atomless, locally finite
positive measures `(Rp J₀, Rm J₀)` on `LatticeCone T`, and discharges all remaining fields of
`ShellSetup.CellStep`:
1. **Nullity on `latticeΩ T (j + 2)`** (`E < B`, and in fact on `{E ≤ B}` with no atoms at `E = B`
   or row endpoints): `compositeRepairExtPos_Iic_eq_zero`, `compositeRepairExtNeg_Iic_eq_zero`,
   `LatticePreRepairStep.repairPos_null`, `LatticePreRepairStep.repairNeg_null`,
   `nullSingletonClass_compositeRepairExtPos`/`Neg`.
2. **Reserve domination `R_le`**: `∑_{J₀ ∈ activeRows T j} (Rp J₀ + Rm J₀) ≤ S.cm (int6Budget j)`
   from `LatticePreRepairStep.sum_abs_compositeRepairOmegaDensity_le_reserve_budget` given the
   `int:amgm-floor` lower bound on `rowMeasure ρ J` (`LatticePreRepairStep.sum_repair_le_reserve_budget`,
   `LatticePreRepairStep.sum_repair_le_cm`), plus helper bridges from an `Ioi T` floor or an
   explicit `omegaMeasure`-density representation of `ρ`.
3. **Joint-Laplace integrability, local finiteness, and crossing `balance`**:
   - finite joint Laplace integrals against `latticeEnv βL βR` (`compositeRepairExt_integrable_latticeEnv`)
     and finite mass on every bounded-energy region `{E ≤ R}` (`compositeRepairExt_Iic_lt_top`),
   - exact `PSL(2, ℤ)` crossing balance
     `∫ X dσ_cell + ∫ X dRp = ∫ X dμ_cell + ∫ X dRm` (`compositeRepairExt_crossing`,
     `LatticePreRepairStep.repair_balance`) from `BandInverse.compositeRepair_crossing`, dropping
     `Ioc |J| B` via `compositeRepairOmegaDensity_eq_zero_on_band_lt` and `Real.volume_singleton`.
4. **Full `ShellSetup.CellStep`**: `LatticePreRepairStep.toCellStepWithRepair` and
   `LatticePreRepairStep.toCellStepWithRepair_of_latticeEnv` via `LatticePreRepairStep.toCellStep`.
-/

@[expose] public section

open Real MeasureTheory Set Finset Filter
open scoped BigOperators ENNReal

namespace FormalResearch.ModularBootstrap.Integrality.Lattice

open FormalResearch.ModularBootstrap.Integrality
open FormalResearch.ModularBootstrap.Integrality.Kernel
open FormalResearch.ModularBootstrap.Integrality.BandRepair
open FormalResearch.ModularBootstrap.Integrality.BandInverse

/-! ## Section 1: Lifted exterior repair measures on `LatticeCone T` and nullity below `B` -/

/-- Positive part of the exterior composite repair on spin row `J` above `B`, as a measure on `ℝ`
absolutely continuous with respect to `(omegaMeasure J).restrict (Set.Ioi B)`
(`integrality_lattice.tex`, lines 206--220). -/
noncomputable def compositeRepairExtRowPos (B : ℝ) (J0 : ℤ) (ηp ηm : Measure ℝ) (J : ℤ) :
    Measure ℝ :=
  posPartMeasure ((omegaMeasure J).restrict (Set.Ioi B))
    (fun E => compositeRepairOmegaDensity B J0 ηp ηm E J)

/-- Negative part of the exterior composite repair on spin row `J` above `B`, as a measure on `ℝ`
absolutely continuous with respect to `(omegaMeasure J).restrict (Set.Ioi B)`
(`integrality_lattice.tex`, lines 206--220). -/
noncomputable def compositeRepairExtRowNeg (B : ℝ) (J0 : ℤ) (ηp ηm : Measure ℝ) (J : ℤ) :
    Measure ℝ :=
  negPartMeasure ((omegaMeasure J).restrict (Set.Ioi B))
    (fun E => compositeRepairOmegaDensity B J0 ηp ηm E J)

/-- Positive part of the exterior composite repair lifted to `LatticeCone T` (`E > B`). -/
noncomputable def compositeRepairExtPos (T B : ℝ) (J0 : ℤ) (ηp ηm : Measure ℝ) :
    Measure (LatticeCone T) :=
  Measure.sum fun J : ℤ => liftRowMeasure T J (compositeRepairExtRowPos B J0 ηp ηm J)

/-- Negative part of the exterior composite repair lifted to `LatticeCone T` (`E > B`). -/
noncomputable def compositeRepairExtNeg (T B : ℝ) (J0 : ℤ) (ηp ηm : Measure ℝ) :
    Measure (LatticeCone T) :=
  Measure.sum fun J : ℤ => liftRowMeasure T J (compositeRepairExtRowNeg B J0 ηp ηm J)

/-- Positive exterior repair measure `Rp J0` on `LatticeCone T` attached to active row `J0` of a
`LatticePreRepairStep` at stage `j` (`B = T + (j + 2)`). -/
noncomputable def LatticePreRepairStep.repairPos
    {T δ : ℝ} {j m : ℕ} {lam ρ ν0 : Measure (LatticeCone T)}
    (P : LatticePreRepairStep T δ j m lam ρ ν0) (J0 : ℤ) : Measure (LatticeCone T) :=
  compositeRepairExtPos T (T + ((j + 2 : ℕ) : ℝ)) J0 (P.σ_row J0) (P.μ_row J0)

/-- Negative exterior repair measure `Rm J0` on `LatticeCone T` attached to active row `J0` of a
`LatticePreRepairStep` at stage `j` (`B = T + (j + 2)`). -/
noncomputable def LatticePreRepairStep.repairNeg
    {T δ : ℝ} {j m : ℕ} {lam ρ ν0 : Measure (LatticeCone T)}
    (P : LatticePreRepairStep T δ j m lam ρ ν0) (J0 : ℤ) : Measure (LatticeCone T) :=
  compositeRepairExtNeg T (T + ((j + 2 : ℕ) : ℝ)) J0 (P.σ_row J0) (P.μ_row J0)

private lemma measurableSet_liftRowSlice (T : ℝ) (J : ℤ) {A : Set (LatticeCone T)}
    (hA : MeasurableSet A) :
    MeasurableSet {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ A} := by
  have hemb := measurableEmbedding_latticeConeVal T
  have heq : {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ A} =
      (fun E : ℝ => (E, J)) ⁻¹' (Subtype.val '' A) := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hmem, hx⟩; exact ⟨⟨(E, J), hmem⟩, hx, rfl⟩
    · rintro ⟨x, hx, hxval⟩
      have hmem : (E, J) ∈ latticeConeSet T := hxval ▸ x.2
      exact ⟨hmem, by convert hx using 1; exact Subtype.ext hxval.symm⟩
  rw [heq]
  exact (measurable_pairRow J) (hemb.measurableSet_image.mpr hA)

private lemma rowMeasure_liftRowSlice_eq {T : ℝ} (ρ : Measure (LatticeCone T)) (J : ℤ)
    {A : Set (LatticeCone T)} (hA : MeasurableSet A) :
    rowMeasure ρ J {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ A} =
      ρ (A ∩ rowSlice T J) := by
  have h := congrArg (fun m : Measure (LatticeCone T) => m A) (liftRowMeasure_rowMeasure ρ J)
  rw [liftRowMeasure_apply T J _ hA, Measure.restrict_apply hA] at h
  exact h

private lemma ae_omegaMeasure_gt_abs (J : ℤ) : ∀ᵐ E ∂(omegaMeasure J), |(J : ℝ)| < E := by
  unfold omegaMeasure
  exact ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp (ae_restrict_mem measurableSet_Ioi)))

private lemma ae_omegaMeasure_restrict_Ioi (B : ℝ) (J : ℤ) :
    ∀ᵐ E ∂((omegaMeasure J).restrict (Set.Ioi B)), |(J : ℝ)| < E ∧ B < E := by
  filter_upwards [ae_restrict_of_ae (ae_omegaMeasure_gt_abs J),
    ae_restrict_mem measurableSet_Ioi] with E hEJ hBE
  exact ⟨hEJ, hBE⟩

private lemma withDensity_omega_Ioi_cone_supp {T B : ℝ} (hTB : T ≤ B) (J : ℤ)
    (f : ℝ → ℝ≥0∞) :
    (((omegaMeasure J).restrict (Set.Ioi B)).withDensity f)
      {E : ℝ | (E, J) ∈ latticeConeSet T}ᶜ = 0 := by
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_omegaMeasure_restrict_Ioi B J] with E ⟨hEJ, hBE⟩
  exact not_not.mpr ⟨hEJ.le, hTB.trans hBE.le⟩

lemma compositeRepairExtRowPos_cone_supp {T B : ℝ} (hTB : T ≤ B) (J0 : ℤ)
    (ηp ηm : Measure ℝ) (J : ℤ) :
    compositeRepairExtRowPos B J0 ηp ηm J {E : ℝ | (E, J) ∈ latticeConeSet T}ᶜ = 0 :=
  withDensity_omega_Ioi_cone_supp hTB J _

lemma compositeRepairExtRowNeg_cone_supp {T B : ℝ} (hTB : T ≤ B) (J0 : ℤ)
    (ηp ηm : Measure ℝ) (J : ℤ) :
    compositeRepairExtRowNeg B J0 ηp ηm J {E : ℝ | (E, J) ∈ latticeConeSet T}ᶜ = 0 :=
  withDensity_omega_Ioi_cone_supp hTB J _

private lemma liftRowMeasure_omega_Ioi_null_of_subset_Iic {T B : ℝ} (J : ℤ) (f : ℝ → ℝ≥0∞)
    {S : Set (LatticeCone T)} (hS : MeasurableSet S)
    (hsub : S ⊆ {x : LatticeCone T | x.1.1 ≤ B}) :
    liftRowMeasure T J (((omegaMeasure J).restrict (Set.Ioi B)).withDensity f) S = 0 := by
  rw [liftRowMeasure_apply T J _ hS]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply (measurableSet_liftRowSlice T J hS)]
  have hemp : {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ S} ∩ Set.Ioi B = ∅ := by
    ext E
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨hmem, hxS⟩
    exact hsub hxS
  rw [hemp, measure_empty]

/-- Nullity of `compositeRepairExtPos` on `{E ≤ B}` (including no atoms at `E = B`). -/
theorem compositeRepairExtPos_Iic_eq_zero (T B : ℝ) (J0 : ℤ) (ηp ηm : Measure ℝ) :
    compositeRepairExtPos T B J0 ηp ηm {x : LatticeCone T | x.1.1 ≤ B} = 0 := by
  have hm : MeasurableSet {x : LatticeCone T | x.1.1 ≤ B} :=
    measurableSet_le (measurable_energy T) measurable_const
  unfold compositeRepairExtPos compositeRepairExtRowPos posPartMeasure
  rw [Measure.sum_apply _ hm]
  simp [liftRowMeasure_omega_Ioi_null_of_subset_Iic (B := B) _ _ hm subset_rfl]

/-- Nullity of `compositeRepairExtNeg` on `{E ≤ B}` (including no atoms at `E = B`). -/
theorem compositeRepairExtNeg_Iic_eq_zero (T B : ℝ) (J0 : ℤ) (ηp ηm : Measure ℝ) :
    compositeRepairExtNeg T B J0 ηp ηm {x : LatticeCone T | x.1.1 ≤ B} = 0 := by
  have hm : MeasurableSet {x : LatticeCone T | x.1.1 ≤ B} :=
    measurableSet_le (measurable_energy T) measurable_const
  unfold compositeRepairExtNeg compositeRepairExtRowNeg negPartMeasure
  rw [Measure.sum_apply _ hm]
  simp [liftRowMeasure_omega_Ioi_null_of_subset_Iic (B := B) _ _ hm subset_rfl]

/-- Nullity of `compositeRepairExtPos` on the open band `{E < B}`. -/
theorem compositeRepairExtPos_lt_eq_zero (T B : ℝ) (J0 : ℤ) (ηp ηm : Measure ℝ) :
    compositeRepairExtPos T B J0 ηp ηm {x : LatticeCone T | x.1.1 < B} = 0 :=
  measure_mono_null (fun _ hx => le_of_lt (show _ < B from hx))
    (compositeRepairExtPos_Iic_eq_zero T B J0 ηp ηm)

/-- Nullity of `compositeRepairExtNeg` on the open band `{E < B}`. -/
theorem compositeRepairExtNeg_lt_eq_zero (T B : ℝ) (J0 : ℤ) (ηp ηm : Measure ℝ) :
    compositeRepairExtNeg T B J0 ηp ηm {x : LatticeCone T | x.1.1 < B} = 0 :=
  measure_mono_null (fun _ hx => le_of_lt (show _ < B from hx))
    (compositeRepairExtNeg_Iic_eq_zero T B J0 ηp ηm)

/-- **Condition `Rp_null` of `ShellSetup.CellStep`** (`int:shell-inv`, `int:int-spin`):
the positive exterior repair vanishes on `latticeΩ T (j + 2) = {E < T + (j + 2)}`. -/
theorem LatticePreRepairStep.repairPos_null
    {T δ : ℝ} {j m : ℕ} {lam ρ ν0 : Measure (LatticeCone T)}
    (P : LatticePreRepairStep T δ j m lam ρ ν0) (J0 : ℤ) :
    P.repairPos J0 (latticeΩ T (j + 2)) = 0 :=
  compositeRepairExtPos_lt_eq_zero T (T + ((j + 2 : ℕ) : ℝ)) J0 (P.σ_row J0) (P.μ_row J0)

/-- **Condition `Rm_null` of `ShellSetup.CellStep`** (`int:shell-inv`, `int:int-spin`):
the negative exterior repair vanishes on `latticeΩ T (j + 2) = {E < T + (j + 2)}`. -/
theorem LatticePreRepairStep.repairNeg_null
    {T δ : ℝ} {j m : ℕ} {lam ρ ν0 : Measure (LatticeCone T)}
    (P : LatticePreRepairStep T δ j m lam ρ ν0) (J0 : ℤ) :
    P.repairNeg J0 (latticeΩ T (j + 2)) = 0 :=
  compositeRepairExtNeg_lt_eq_zero T (T + ((j + 2 : ℕ) : ℝ)) J0 (P.σ_row J0) (P.μ_row J0)

private lemma nullSingletonClass_sum_lift_withDensity {T B : ℝ}
    (f : ℤ → ℝ → ℝ≥0∞) :
    NullSingletonClass
      (Measure.sum fun J : ℤ =>
        liftRowMeasure T J (((omegaMeasure J).restrict (Set.Ioi B)).withDensity (f J))) := by
  constructor
  intro x
  rw [Measure.sum_apply _ (MeasurableSet.singleton x)]
  have hrow : ∀ J : ℤ,
      liftRowMeasure T J (((omegaMeasure J).restrict (Set.Ioi B)).withDensity (f J)) {x} = 0 := by
    intro J
    rw [liftRowMeasure_apply T J _ (MeasurableSet.singleton x)]
    refine withDensity_absolutelyContinuous _ _ ?_
    have hsub : {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ ({x} : Set (LatticeCone T))} ⊆
        {x.1.1} := by
      rintro E ⟨hmem, hx⟩
      have hx' : (⟨(E, J), hmem⟩ : LatticeCone T) = x := hx
      have hfst := congrArg (fun p : LatticeCone T => p.1.1) hx'
      exact hfst
    exact measure_mono_null hsub
      (le_antisymm
        ((Measure.restrict_le_self _).trans_eq ((nullSingletonClass_omegaMeasure J).measure_singleton x.1.1))
        bot_le)
  simp [hrow]

/-- The lifted positive exterior repair has no atoms (in particular none at `E = B` or row endpoints). -/
theorem nullSingletonClass_compositeRepairExtPos (T B : ℝ) (J0 : ℤ) (ηp ηm : Measure ℝ) :
    NullSingletonClass (compositeRepairExtPos T B J0 ηp ηm) :=
  nullSingletonClass_sum_lift_withDensity _

/-- The lifted negative exterior repair has no atoms (in particular none at `E = B` or row endpoints). -/
theorem nullSingletonClass_compositeRepairExtNeg (T B : ℝ) (J0 : ℤ) (ηp ηm : Measure ℝ) :
    NullSingletonClass (compositeRepairExtNeg T B J0 ηp ηm) :=
  nullSingletonClass_sum_lift_withDensity _

/-! ## Section 2: Measurability of `bandInverseOmegaDensity` and `compositeRepairOmegaDensity` -/

/-- `AEMeasurable` of `E ↦ bandInverseOmegaDensity B f E J` with respect to
`volume.restrict (Ioi |J|)` (and hence `omegaMeasure J`). -/
lemma aemeasurable_bandInverseOmegaDensity_volume {B : ℝ} (hB : 2 ≤ B) {f : ℤ × ℝ → ℝ}
    (hf : IsBoundedMeasurable f) (J : ℤ) :
    AEMeasurable (fun E : ℝ => bandInverseOmegaDensity B f E J) (volume.restrict (Set.Ioi |(J : ℝ)|)) := by
  have hB_pos : 0 < B := by linarith
  have hm : 1 ≤ bandM B := one_le_bandM hB_pos
  have hg := bandNeumann_isBoundedMeasurable hB hf
  have hm1 : Measurable (fun E : ℝ =>
      if |(J : ℝ)| < B ∧ E ≤ B then (E / B) * bandNeumann B f (J, tOfEnergy J E) else 0) := by
    have hset : MeasurableSet {E : ℝ | |(J : ℝ)| < B ∧ E ≤ B} := by
      by_cases hJ : |(J : ℝ)| < B
      · convert measurableSet_Iic (a := B) using 1; ext E; simp [hJ]
      · convert MeasurableSet.empty using 1; ext E; simp [hJ]
    exact Measurable.ite hset
      ((measurable_id.div_const B).mul (hg.1.comp (measurable_const.prodMk (measurable_tOfEnergy J))))
      measurable_const
  have hm2 : Measurable (fun E : ℝ =>
      if |(J : ℝ)| < B then
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) * rowBuffer B (bandM B) (bandNeumann B f) J E
      else 0) := by
    by_cases hJ : |(J : ℝ)| < B
    · simp only [hJ, ↓reduceIte]
      have hsqrt : Measurable (fun E : ℝ => Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) :=
        Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).sub measurable_const)
      have hbuf : Measurable (rowBuffer B (bandM B) (bandNeumann B f) J) :=
        bufferDensityOfFunc_measurable B hm (bandRowMeasureE B J) (rowDensityE_measurable hg.1 J)
      exact hsqrt.mul hbuf
    · simp only [hJ, ↓reduceIte]
      exact measurable_const
  have hm3 : AEMeasurable (fun E : ℝ => poincBuffered B (bandM B) (bandNeumann B f) E J)
      (volume.restrict (Set.Ioi |(J : ℝ)|)) := by
    have hcont : AEStronglyMeasurable (fun E : ℝ => poincBuffered B (bandM B) (bandNeumann B f) E J)
        (volume.restrict (Set.Ici |(J : ℝ)|)) :=
      (continuousOn_poincBuffered hB_pos hm hg J).aestronglyMeasurable measurableSet_Ici
    exact (hcont.mono_measure (Measure.restrict_mono Set.Ioi_subset_Ici_self le_rfl)).aemeasurable
  unfold bandInverseOmegaDensity
  exact (hm1.aemeasurable.add hm2.aemeasurable).add hm3

/-- `AEMeasurable` of `E ↦ compositeRepairOmegaDensity B J0 ηp ηm E J` with respect to
`volume.restrict (Ioi |J|)`. -/
lemma aemeasurable_compositeRepairOmegaDensity_volume {B : ℝ} (hB : 2 ≤ B) (J0 : ℤ)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm)
    (J : ℤ) :
    AEMeasurable (fun E : ℝ => compositeRepairOmegaDensity B J0 ηp ηm E J)
      (volume.restrict (Set.Ioi |(J : ℝ)|)) := by
  have hzero : ηp.real Set.univ = ηm.real Set.univ := by
    have h0 := hmom 0 (by omega)
    simpa [Measure.real] using h0
  have hf := leakageBandDensity_isBoundedMeasurable (by linarith) J0 hsp hsm hm hmom
  have hpoinc : AEMeasurable (fun E : ℝ => poincOpSigned J0 ηp ηm E J)
      (volume.restrict (Set.Ioi |(J : ℝ)|)) := by
    have hcont : AEStronglyMeasurable (fun E : ℝ => poincOpSigned J0 ηp ηm E J)
        (volume.restrict (Set.Ici |(J : ℝ)|)) :=
      (continuousOn_poincOpSigned J0 hzero (by linarith) hsp hsm J).aestronglyMeasurable
        measurableSet_Ici
    exact (hcont.mono_measure (Measure.restrict_mono Set.Ioi_subset_Ici_self le_rfl)).aemeasurable
  have hbi := aemeasurable_bandInverseOmegaDensity_volume hB hf J
  unfold compositeRepairOmegaDensity
  exact hpoinc.sub hbi

/-- `AEMeasurable` of `E ↦ compositeRepairOmegaDensity B J0 ηp ηm E J` with respect to
`omegaMeasure J`. -/
lemma aemeasurable_compositeRepairOmegaDensity {B : ℝ} (hB : 2 ≤ B) (J0 : ℤ)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm)
    (J : ℤ) :
    AEMeasurable (fun E : ℝ => compositeRepairOmegaDensity B J0 ηp ηm E J) (omegaMeasure J) :=
  (aemeasurable_compositeRepairOmegaDensity_volume hB J0 hsp hsm hm hmom J).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-! ## Section 3: Reserve domination `R_le` -/

private lemma finset_sum_measure_apply' {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, add_apply, ih]

private lemma withDensity_mono_measure {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (h : μ ≤ ν) (f : α → ℝ≥0∞) :
    μ.withDensity f ≤ ν.withDensity f := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [withDensity_apply _ hA, withDensity_apply _ hA]
  exact lintegral_mono' (Measure.restrict_mono subset_rfl h) le_rfl

/-- Helper: a global reserve floor on `Ioi T` restricts immediately to `Ioi B` for any `T ≤ B`. -/
lemma rowMeasure_ge_omegaDensity_of_Ioi_le {T B : ℝ} (hTB : T ≤ B)
    {ρ : Measure (LatticeCone T)} {f : ℝ → ℝ≥0∞}
    (hρ : ∀ J : ℤ, ((omegaMeasure J).restrict (Set.Ioi T)).withDensity f ≤ rowMeasure ρ J)
    (J : ℤ) :
    ((omegaMeasure J).restrict (Set.Ioi B)).withDensity f ≤ rowMeasure ρ J :=
  (withDensity_mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi hTB) le_rfl) f).trans (hρ J)

/-- Helper: if `ρ = ∑_J liftRowMeasure T J ((omegaMeasure J).withDensity (ofReal (ρ_dens · J)))`
and `floor E ≤ ρ_dens E J` on `E > B`, `|J| < E` (with `T ≤ B`), then `rowMeasure ρ J` dominates
`((omegaMeasure J).restrict (Set.Ioi B)).withDensity (ofReal floor)`. -/
lemma rowMeasure_ge_omegaDensity_of_sum_lift {T B : ℝ} (hTB : T ≤ B)
    (ρ_dens : ℝ → ℤ → ℝ) (floor : ℝ → ℝ)
    (hfloor : ∀ (J : ℤ) (E : ℝ), B < E → |(J : ℝ)| < E → floor E ≤ ρ_dens E J) :
    let ρ : Measure (LatticeCone T) :=
      Measure.sum fun J : ℤ =>
        liftRowMeasure T J ((omegaMeasure J).withDensity fun E => ENNReal.ofReal (ρ_dens E J))
    ∀ J : ℤ, ((omegaMeasure J).restrict (Set.Ioi B)).withDensity
      (fun E => ENNReal.ofReal (floor E)) ≤ rowMeasure ρ J := by
  intro ρ J
  refine Measure.le_iff.2 fun A hA => ?_
  rw [withDensity_apply _ hA, rowMeasure_apply ρ J hA]
  have hset_m : MeasurableSet ({x : LatticeCone T | x.1.1 ∈ A} ∩ rowSlice T J) :=
    ((measurable_energy T) hA).inter (measurableSet_rowSlice T J)
  have hle_J : liftRowMeasure T J
      ((omegaMeasure J).withDensity fun E => ENNReal.ofReal (ρ_dens E J))
        ({x : LatticeCone T | x.1.1 ∈ A} ∩ rowSlice T J) ≤
      ρ ({x : LatticeCone T | x.1.1 ∈ A} ∩ rowSlice T J) := by
    dsimp [ρ]
    rw [Measure.sum_apply _ hset_m]
    exact le_tsum (f := fun i : ℤ =>
      liftRowMeasure T i ((omegaMeasure i).withDensity fun E => ENNReal.ofReal (ρ_dens E i))
        ({x : LatticeCone T | x.1.1 ∈ A} ∩ rowSlice T J)) J
  refine le_trans ?_ hle_J
  rw [liftRowMeasure_apply T J _ hset_m]
  have hS_m : MeasurableSet
      {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T,
        ⟨(E, J), h⟩ ∈ {x : LatticeCone T | x.1.1 ∈ A} ∩ rowSlice T J} :=
    measurableSet_liftRowSlice T J hset_m
  rw [withDensity_apply _ hS_m]
  have hsub : A ∩ Set.Ioi B ∩ Set.Ioi |(J : ℝ)| ⊆
      {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T,
        ⟨(E, J), h⟩ ∈ {x : LatticeCone T | x.1.1 ∈ A} ∩ rowSlice T J} := by
    intro E ⟨⟨hEA, hEB⟩, hEJ⟩
    refine ⟨⟨le_of_lt hEJ, hTB.trans (le_of_lt hEB)⟩, hEA, rfl⟩
  have hrest_le : ((omegaMeasure J).restrict (Set.Ioi B)).restrict A ≤
      (omegaMeasure J).restrict
        {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T,
          ⟨(E, J), h⟩ ∈ {x : LatticeCone T | x.1.1 ∈ A} ∩ rowSlice T J} := by
    refine Measure.le_iff.2 fun C hC => ?_
    rw [Measure.restrict_apply hC, Measure.restrict_apply (hC.inter hA),
      Measure.restrict_apply hC]
    have hae : ∀ᵐ E ∂(omegaMeasure J), |(J : ℝ)| < E := ae_omegaMeasure_gt_abs J
    have h1 : omegaMeasure J (C ∩ A ∩ Set.Ioi B) =
        omegaMeasure J (C ∩ A ∩ Set.Ioi B ∩ Set.Ioi |(J : ℝ)|) := by
      have hdiff : (C ∩ A ∩ Set.Ioi B) \ (C ∩ A ∩ Set.Ioi B ∩ Set.Ioi |(J : ℝ)|) ⊆
          {E : ℝ | ¬ |(J : ℝ)| < E} := by
        intro E ⟨h1, h2⟩ hlt
        exact h2 ⟨h1, hlt⟩
      have hnull : omegaMeasure J
          ((C ∩ A ∩ Set.Ioi B) \ (C ∩ A ∩ Set.Ioi B ∩ Set.Ioi |(J : ℝ)|)) = 0 :=
        measure_mono_null hdiff (ae_iff.mp hae)
      have hmeas_i : MeasurableSet (C ∩ A ∩ Set.Ioi B ∩ Set.Ioi |(J : ℝ)|) :=
        ((hC.inter hA).inter measurableSet_Ioi).inter measurableSet_Ioi
      have hsplit := measure_inter_add_sdiff (C ∩ A ∩ Set.Ioi B) hmeas_i (μ := omegaMeasure J)
      have hinter : (C ∩ A ∩ Set.Ioi B) ∩ (C ∩ A ∩ Set.Ioi B ∩ Set.Ioi |(J : ℝ)|) =
          C ∩ A ∩ Set.Ioi B ∩ Set.Ioi |(J : ℝ)| := by
        ext E; simp only [Set.mem_inter_iff]; tauto
      rw [hinter, hnull, add_zero] at hsplit
      exact hsplit.symm
    rw [h1]
    refine measure_mono fun E ⟨⟨⟨hEC, hEA⟩, hEB⟩, hEJ⟩ => ⟨hEC, hsub ⟨⟨hEA, hEB⟩, hEJ⟩⟩
  calc ∫⁻ E in A, ENNReal.ofReal (floor E) ∂((omegaMeasure J).restrict (Set.Ioi B))
      ≤ ∫⁻ E in A, ENNReal.ofReal (ρ_dens E J) ∂((omegaMeasure J).restrict (Set.Ioi B)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae (ae_omegaMeasure_restrict_Ioi B J)] with E ⟨hEJ, hBE⟩
        exact ENNReal.ofReal_le_ofReal (hfloor J E hBE hEJ)
    _ ≤ ∫⁻ E in {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T,
          ⟨(E, J), h⟩ ∈ {x : LatticeCone T | x.1.1 ∈ A} ∩ rowSlice T J},
        ENNReal.ofReal (ρ_dens E J) ∂(omegaMeasure J) :=
      lintegral_mono' hrest_le le_rfl

/-- **Reserve domination `R_le` (Finset form)** (Theorem INT-6, `int:int-spin`, lines 206--220):
summing the positive and negative lifted exterior repairs over all active spin rows
`J₀ ∈ activeRows T j` is dominated as a measure on `LatticeCone T` by
`ENNReal.ofReal (int6Budget j * δ) • ρ`. -/
theorem LatticePreRepairStep.sum_repair_le_reserve_budget
    {a T δ c5 cδ : ℝ} {j m : ℕ}
    {lam ρ ν0 : Measure (LatticeCone T)}
    (P : LatticePreRepairStep T δ j m lam ρ ν0)
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (ha_thr : int6AThreshold c5 cδ ≤ a)
    (hTa : (3 / 10 : ℝ) * a ≤ T)
    (hm_ge : int6K int6C1 (int6D int6C1) * (T + ((j + 2 : ℕ) : ℝ)) ≤ (m : ℝ))
    (hδ : cδ * a ^ (-42 : ℝ) ≤ δ)
    (hρ_floor : ∀ J : ℤ,
      ((omegaMeasure J).restrict (Set.Ioi (T + ((j + 2 : ℕ) : ℝ)))).withDensity
        (fun E => ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (int6Kappa * Real.sqrt (a * E)))) ≤ rowMeasure ρ J)
    (hcount : ν0.real {x : LatticeCone T | x.1.1 ≤ T + ((j + 2 : ℕ) : ℝ)} ≤
      2 * Real.sqrt (T + ((j + 2 : ℕ) : ℝ)) *
        Real.exp (6 * π * a + 4 * π * Real.sqrt (a * (T + ((j + 2 : ℕ) : ℝ))))) :
    ∑ J0 ∈ activeRows T j, (P.repairPos J0 + P.repairNeg J0) ≤
      ENNReal.ofReal (int6Budget j * δ) • ρ := by
  set B : ℝ := T + ((j + 2 : ℕ) : ℝ) with hB_def
  have haB : (3 / 10 : ℝ) * a ≤ B := by
    have hj_nn : (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by positivity
    linarith
  have ⟨ha1, hB2, _⟩ := int6PolyConst_le_exp_half_of_ge_threshold hc5 hcδ ha_thr haB
  have hm1 : 1 ≤ m := by
    have hK_pos : 0 < int6K int6C1 (int6D int6C1) := int6K_pos int6C1_nonneg
    have hpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (mul_pos hK_pos (by linarith)) hm_ge
    exact Nat.pos_of_ne_zero (by intro h0; simp [h0] at hpos)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (mul_pos hcδ (Real.rpow_pos_of_pos (by linarith) _)) hδ
  have hbkδ_nn : 0 ≤ int6Budget j * δ := mul_nonneg (int6Budget_nonneg j) hδ_pos.le
  refine Measure.le_iff.2 fun A hA => ?_
  rw [finset_sum_measure_apply', smul_apply, smul_eq_mul, measure_eq_tsum_rowSlice ρ hA,
    ← ENNReal.tsum_mul_left]
  -- Expand each `P.repairPos J0 A + P.repairNeg J0 A` as a `tsum` over `J : ℤ` and swap sums.
  have hterm_eq : ∀ J0 : ℤ,
      (P.repairPos J0 + P.repairNeg J0) A =
        ∑' J : ℤ,
          (compositeRepairExtRowPos B J0 (P.σ_row J0) (P.μ_row J0) J
              {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ A} +
            compositeRepairExtRowNeg B J0 (P.σ_row J0) (P.μ_row J0) J
              {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ A}) := by
    intro J0
    rw [add_apply]
    unfold LatticePreRepairStep.repairPos LatticePreRepairStep.repairNeg
      compositeRepairExtPos compositeRepairExtNeg
    rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA,
      ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
    refine tsum_congr fun J => ?_
    rw [liftRowMeasure_apply T J _ hA, liftRowMeasure_apply T J _ hA]
  simp_rw [hterm_eq]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine CompleteLattice.summable.tsum_le_tsum (fun J => ?_) CompleteLattice.summable
  set S : Set ℝ := {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ A} with hS_def
  have hS_meas : MeasurableSet S := measurableSet_liftRowSlice T J hA
  set νJ : Measure ℝ := ((omegaMeasure J).restrict (Set.Ioi B)).restrict S with hνJ_def
  have hνJ_le : νJ ≤ omegaMeasure J :=
    Measure.restrict_le_self.trans Measure.restrict_le_self
  have haem_r : ∀ J0 ∈ activeRows T j,
      AEMeasurable (fun E : ℝ => compositeRepairOmegaDensity B J0 (P.σ_row J0) (P.μ_row J0) E J) νJ :=
    fun J0 hJ0 =>
      letI := P.σ_row_fin J0 hJ0
      letI := P.μ_row_fin J0 hJ0
      (aemeasurable_compositeRepairOmegaDensity hB2 J0 (P.row_ae_band_σ J0 hJ0)
        (P.row_ae_band_μ J0 hJ0) hm1 (P.row_power_moments J0 hJ0) J).mono_measure hνJ_le
  -- Combine positive and negative densities for each `J0` and pull the finite sum inside `∫⁻`.
  have hrow_eq : ∀ J0 ∈ activeRows T j,
      compositeRepairExtRowPos B J0 (P.σ_row J0) (P.μ_row J0) J S +
        compositeRepairExtRowNeg B J0 (P.σ_row J0) (P.μ_row J0) J S =
      ∫⁻ E, ENNReal.ofReal |compositeRepairOmegaDensity B J0 (P.σ_row J0) (P.μ_row J0) E J| ∂νJ := by
    intro J0 hJ0
    unfold compositeRepairExtRowPos compositeRepairExtRowNeg posPartMeasure negPartMeasure
    rw [withDensity_apply _ hS_meas, withDensity_apply _ hS_meas]
    have hpos_aem : AEMeasurable
        (fun E : ℝ => ENNReal.ofReal (compositeRepairOmegaDensity B J0 (P.σ_row J0) (P.μ_row J0) E J))
        νJ :=
      ENNReal.measurable_ofReal.comp_aemeasurable (haem_r J0 hJ0)
    change (∫⁻ E, ENNReal.ofReal (compositeRepairOmegaDensity B J0 (P.σ_row J0) (P.μ_row J0) E J) ∂νJ) +
        (∫⁻ E, ENNReal.ofReal (-compositeRepairOmegaDensity B J0 (P.σ_row J0) (P.μ_row J0) E J) ∂νJ) = _
    rw [← lintegral_add_left' hpos_aem]
    refine lintegral_congr fun E => ?_
    rcases le_total 0 (compositeRepairOmegaDensity B J0 (P.σ_row J0) (P.μ_row J0) E J) with hle | hge
    · have h0 : ENNReal.ofReal (-compositeRepairOmegaDensity B J0 (P.σ_row J0) (P.μ_row J0) E J) = 0 :=
        ENNReal.ofReal_of_nonpos (by linarith)
      rw [abs_of_nonneg hle, h0, add_zero]
    · have h0 : ENNReal.ofReal (compositeRepairOmegaDensity B J0 (P.σ_row J0) (P.μ_row J0) E J) = 0 :=
        ENNReal.ofReal_of_nonpos hge
      rw [abs_of_nonpos hge, h0, zero_add]
  have habs_aem : ∀ J0 ∈ activeRows T j,
      AEMeasurable
        (fun E : ℝ => ENNReal.ofReal |compositeRepairOmegaDensity B J0 (P.σ_row J0) (P.μ_row J0) E J|)
        νJ :=
    fun J0 hJ0 =>
      ENNReal.measurable_ofReal.comp_aemeasurable
        (continuous_abs.measurable.comp_aemeasurable (haem_r J0 hJ0))
  have hsum_lintegral :
      ∑ J0 ∈ activeRows T j,
        ∫⁻ E, ENNReal.ofReal |compositeRepairOmegaDensity B J0 (P.σ_row J0) (P.μ_row J0) E J| ∂νJ =
      ∫⁻ E, (∑ J0 ∈ activeRows T j,
        ENNReal.ofReal |compositeRepairOmegaDensity B J0 (P.σ_row J0) (P.μ_row J0) E J|) ∂νJ := by
    classical
    generalize activeRows T j = s at habs_aem ⊢
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [ih (fun J0 hJ0 => habs_aem J0 (Finset.mem_insert_of_mem hJ0)),
        ← lintegral_add_left' (habs_aem a (Finset.mem_insert_self a s))]
  rw [Finset.sum_congr rfl hrow_eq, hsum_lintegral]
  -- Bound the summed density pointwise a.e. on `νJ` by `int6Budget j * δ * floor(E)`.
  have hae_νJ : ∀ᵐ E ∂νJ, |(J : ℝ)| < E ∧ B < E :=
    ae_restrict_of_ae (ae_omegaMeasure_restrict_Ioi B J)
  calc ∫⁻ E, (∑ J0 ∈ activeRows T j,
          ENNReal.ofReal |compositeRepairOmegaDensity B J0 (P.σ_row J0) (P.μ_row J0) E J|) ∂νJ
      ≤ ∫⁻ E, ENNReal.ofReal (int6Budget j * δ) *
          ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
            Real.exp (int6Kappa * Real.sqrt (a * E))) ∂νJ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae_νJ] with E ⟨hEJ, hBE⟩
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
          ← ENNReal.ofReal_mul hbkδ_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        exact P.sum_abs_compositeRepairOmegaDensity_le_reserve_budget hc5 hcδ ha_thr hTa
          hBE hEJ hm_ge hδ le_rfl hcount
    _ = ENNReal.ofReal (int6Budget j * δ) *
          ∫⁻ E, ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
            Real.exp (int6Kappa * Real.sqrt (a * E))) ∂νJ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (int6Budget j * δ) *
          (((omegaMeasure J).restrict (Set.Ioi B)).withDensity
            (fun E => ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
              Real.exp (int6Kappa * Real.sqrt (a * E))))) S := by
        rw [withDensity_apply _ hS_meas]
    _ ≤ ENNReal.ofReal (int6Budget j * δ) * rowMeasure ρ J S :=
        mul_le_mul_of_nonneg_left (hρ_floor J S) zero_le
    _ = ENNReal.ofReal (int6Budget j * δ) * ρ (A ∩ rowSlice T J) := by
        rw [rowMeasure_liftRowSlice_eq ρ J hA]

/-- **Condition `R_le` of `ShellSetup.CellStep`** (`int:shell-inv`, `int:int-spin`):
the subtype-indexed sum `∑ r : {J0 // J0 ∈ activeRows T j}, (Rp r + Rm r)` is bounded by
`S.cm (S.b j)` whenever `S.ρ = ρ`, `S.δ = δ`, and `int6Budget j ≤ S.b j` (in particular when
`S.b = int6Budget`). -/
theorem LatticePreRepairStep.sum_repair_le_cm
    {a T δ c5 cδ : ℝ} {j m : ℕ}
    {lam ρ ν0 : Measure (LatticeCone T)}
    (P : LatticePreRepairStep T δ j m lam ρ ν0)
    (S : ShellSetup (LatticeCone T))
    (hρ : S.ρ = ρ) (hδ_eq : S.δ = δ) (hb : int6Budget j ≤ S.b j)
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (ha_thr : int6AThreshold c5 cδ ≤ a)
    (hTa : (3 / 10 : ℝ) * a ≤ T)
    (hm_ge : int6K int6C1 (int6D int6C1) * (T + ((j + 2 : ℕ) : ℝ)) ≤ (m : ℝ))
    (hδ : cδ * a ^ (-42 : ℝ) ≤ δ)
    (hρ_floor : ∀ J : ℤ,
      ((omegaMeasure J).restrict (Set.Ioi (T + ((j + 2 : ℕ) : ℝ)))).withDensity
        (fun E => ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (int6Kappa * Real.sqrt (a * E)))) ≤ rowMeasure ρ J)
    (hcount : ν0.real {x : LatticeCone T | x.1.1 ≤ T + ((j + 2 : ℕ) : ℝ)} ≤
      2 * Real.sqrt (T + ((j + 2 : ℕ) : ℝ)) *
        Real.exp (6 * π * a + 4 * π * Real.sqrt (a * (T + ((j + 2 : ℕ) : ℝ))))) :
    ∑ r : {J0 : ℤ // J0 ∈ activeRows T j}, (P.repairPos r.1 + P.repairNeg r.1) ≤
      S.cm (S.b j) := by
  have hsum : (∑ r : {J0 : ℤ // J0 ∈ activeRows T j}, (P.repairPos r.1 + P.repairNeg r.1)) =
      ∑ J0 ∈ activeRows T j, (P.repairPos J0 + P.repairNeg J0) :=
    Finset.sum_coe_sort (activeRows T j) (fun J0 => P.repairPos J0 + P.repairNeg J0)
  have hcm : ENNReal.ofReal (int6Budget j * δ) • ρ = S.cm (int6Budget j) := by
    unfold ShellSetup.cm; rw [hρ, hδ_eq]
  rw [hsum]
  exact (P.sum_repair_le_reserve_budget hc5 hcδ ha_thr hTa hm_ge hδ hρ_floor hcount).trans
    (hcm.le.trans (S.cm_mono hb))

/-! ## Section 4: Integrability, local finiteness, and crossing `balance` -/

/-- Integrability transfer between a lifted row measure on `LatticeCone T` and the underlying
energy measure on `ℝ` (companion to `integral_liftRowMeasure` in `RowFamily.lean`). -/
lemma integrable_liftRowMeasure_iff {T : ℝ} (J : ℤ) {ν : Measure ℝ}
    (hsupp : ν {E : ℝ | (E, J) ∈ latticeConeSet T}ᶜ = 0)
    {f : ℝ × ℤ → ℝ} (hf : Measurable f) :
    Integrable (fun x : LatticeCone T => f x.1) (liftRowMeasure T J ν) ↔
      Integrable (fun E : ℝ => f (E, J)) ν := by
  have hemb := measurableEmbedding_latticeConeVal T
  have hmap_supp : (ν.map (fun E : ℝ => (E, J))) (latticeConeSet T)ᶜ = 0 := by
    rw [Measure.map_apply (measurable_pairRow J) (measurableSet_latticeConeSet T).compl]
    exact hsupp
  have hmap_eq : (liftRowMeasure T J ν).map Subtype.val = ν.map (fun E : ℝ => (E, J)) := by
    unfold liftRowMeasure
    rw [hemb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem
      ((measure_eq_zero_iff_ae_notMem.1 hmap_supp).mono fun _ hp => not_not.mp hp)
  have h1 : Integrable (fun x : LatticeCone T => f x.1) (liftRowMeasure T J ν) ↔
      Integrable f ((liftRowMeasure T J ν).map Subtype.val) :=
    (integrable_map_measure hf.aestronglyMeasurable hemb.measurable.aemeasurable).symm
  have h2 : Integrable (fun E : ℝ => f (E, J)) ν ↔ Integrable f (ν.map (fun E : ℝ => (E, J))) :=
    (integrable_map_measure hf.aestronglyMeasurable (measurable_pairRow J).aemeasurable).symm
  rw [h1, hmap_eq, h2]

/-- **Absolute convergence of the joint Laplace transform of `compositeRepairOmegaDensity`** for
all real `β_L, β_R > 0`, combining `jointLaplace_poincOpSigned_abs_conv` and
`bandInverse_jointLaplace_abs_conv`. -/
theorem compositeRepair_jointLaplace_abs_conv {B : ℝ} (hB : 2 ≤ B) (J0 : ℤ)
    (hJ0 : |(J0 : ℝ)| ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    (∀ J : ℤ, IntegrableOn (fun E : ℝ =>
      Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
        (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))
      (Set.Ioi |(J : ℝ)|)) ∧
    (Summable fun J : ℤ => ∫ E in Set.Ioi |(J : ℝ)|,
      |Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
        (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) := by
  have hzero : ηp.real Set.univ = ηm.real Set.univ := by
    have h0 := hmom 0 (by omega)
    simpa [Measure.real] using h0
  have hf := leakageBandDensity_isBoundedMeasurable (by linarith) J0 hsp hsm hm hmom
  have h1 := jointLaplace_poincOpSigned_abs_conv J0 (le_rfl : |(J0 : ℝ)| ≤ |(J0 : ℝ)|)
    hJ0 hzero hsp hsm hL hR
  have h2 := bandInverse_jointLaplace_abs_conv hB hf hL hR
  have hrow : ∀ J : ℤ, IntegrableOn (fun E : ℝ =>
      Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
        (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))
      (Set.Ioi |(J : ℝ)|) := by
    intro J
    refine ((h1.1 J).sub (h2.1 J)).congr (Eventually.of_forall fun E => ?_)
    simp only [Pi.sub_apply]
    unfold compositeRepairOmegaDensity
    ring
  refine ⟨hrow, ?_⟩
  refine (h1.2.add h2.2).of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _) fun J => ?_
  calc ∫ E in Set.Ioi |(J : ℝ)|,
        |Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
          (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|
      ≤ ∫ E in Set.Ioi |(J : ℝ)|,
          (|Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
              (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))| +
           |Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
              (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
                Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) := by
        refine integral_mono (hrow J).abs ((h1.1 J).abs.add (h2.1 J).abs) fun E => ?_
        have hsub :
            Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
              (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) =
            Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
              (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) -
            Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
              (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
                Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) := by
          unfold compositeRepairOmegaDensity; ring
        rw [hsub]
        exact abs_sub _ _
    _ = (∫ E in Set.Ioi |(J : ℝ)|,
          |Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
            (poincOpSigned J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) +
        (∫ E in Set.Ioi |(J : ℝ)|,
          |Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
            (bandInverseOmegaDensity B (leakageBandDensity B J0 ηp ηm) E J /
              Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) :=
      integral_add (h1.1 J).abs (h2.1 J).abs

/-- **Absolute convergence of the crossing integrand `X_{β_L, β_R} · r̃_B`** for all real
`β_L, β_R > 0`, deduced from `compositeRepair_jointLaplace_abs_conv` at `(βL, βR)` and
`(βL⁻¹, βR⁻¹)`. -/
theorem compositeRepair_spinThermalX_abs_conv {B : ℝ} (hB : 2 ≤ B) (J0 : ℤ)
    (hJ0 : |(J0 : ℝ)| ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    (∀ J : ℤ, IntegrableOn (fun E : ℝ =>
      Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
        (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))
      (Set.Ioi |(J : ℝ)|)) ∧
    (Summable fun J : ℤ => ∫ E in Set.Ioi |(J : ℝ)|,
      |Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
        (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) := by
  have h1 := compositeRepair_jointLaplace_abs_conv hB J0 hJ0 hsp hsm hm hmom hL hR
  have h2 := compositeRepair_jointLaplace_abs_conv hB J0 hJ0 hsp hsm hm hmom
    (inv_pos.mpr hL) (inv_pos.mpr hR)
  have hcoeff_nn : 0 ≤ (βL * βR) ^ (-(1 / 2 : ℝ)) :=
    (Real.rpow_pos_of_pos (mul_pos hL hR) _).le
  have hsplit : ∀ (J : ℤ) (E : ℝ),
      Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
        (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) =
      Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
        (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) -
      (βL * βR) ^ (-(1 / 2 : ℝ)) *
        (Real.exp (-2 * π * (βL⁻¹ * ((E + (J : ℝ)) / 2) + βR⁻¹ * ((E - (J : ℝ)) / 2))) *
          (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) := by
    intro J E
    unfold Spin.spinThermalX
    simp only [div_eq_mul_inv, one_mul]
    ring_nf
  have hrow : ∀ J : ℤ, IntegrableOn (fun E : ℝ =>
      Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
        (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))
      (Set.Ioi |(J : ℝ)|) := by
    intro J
    refine ((h1.1 J).sub ((h2.1 J).const_mul ((βL * βR) ^ (-(1 / 2 : ℝ))))).congr
      (Eventually.of_forall fun E => ?_)
    exact (hsplit J E).symm
  refine ⟨hrow, ?_⟩
  refine (h1.2.add (h2.2.mul_left ((βL * βR) ^ (-(1 / 2 : ℝ))))).of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => abs_nonneg _) fun J => ?_
  calc ∫ E in Set.Ioi |(J : ℝ)|,
        |Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
          (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|
      ≤ ∫ E in Set.Ioi |(J : ℝ)|,
          (|Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
              (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))| +
           (βL * βR) ^ (-(1 / 2 : ℝ)) *
            |Real.exp (-2 * π * (βL⁻¹ * ((E + (J : ℝ)) / 2) + βR⁻¹ * ((E - (J : ℝ)) / 2))) *
              (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) := by
        refine integral_mono (hrow J).abs ((h1.1 J).abs.add ((h2.1 J).abs.const_mul _)) fun E => ?_
        rw [hsplit J E]
        refine (abs_sub _ _).trans_eq ?_
        congr 1
        rw [abs_mul, abs_of_nonneg hcoeff_nn]
    _ = (∫ E in Set.Ioi |(J : ℝ)|,
          |Real.exp (-2 * π * (βL * ((E + (J : ℝ)) / 2) + βR * ((E - (J : ℝ)) / 2))) *
            (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) +
        (βL * βR) ^ (-(1 / 2 : ℝ)) *
          ∫ E in Set.Ioi |(J : ℝ)|,
            |Real.exp (-2 * π * (βL⁻¹ * ((E + (J : ℝ)) / 2) + βR⁻¹ * ((E - (J : ℝ)) / 2))) *
              (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))| := by
      rw [integral_add (h1.1 J).abs ((h2.1 J).abs.const_mul _), integral_const_mul]

/-- General integrability and signed-integral transfer for the lifted exterior composite repairs
on `LatticeCone T`: for any continuous `g : ℝ × ℤ → ℝ` whose product with
`compositeRepairOmegaDensity / √(E² - J²)` is row-integrable and `J`-summable in `L¹`, both
`compositeRepairExtPos` and `compositeRepairExtNeg` integrate `g ∘ Subtype.val`, and their
difference equals the full `∑' J, ∫_{E > |J|}` pairing (since `compositeRepairOmegaDensity`
vanishes on `|J| < E < B` and `{B}` has Lebesgue measure zero). -/
theorem compositeRepairExt_integrable_and_sub {T B : ℝ} (hB : 2 ≤ B) (hTB : T ≤ B) (J0 : ℤ)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm)
    {g : ℝ × ℤ → ℝ} (hg_cont : Continuous g)
    (hrow : ∀ J : ℤ, IntegrableOn (fun E : ℝ =>
      g (E, J) * (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)))
      (Set.Ioi |(J : ℝ)|))
    (hsum : Summable fun J : ℤ => ∫ E in Set.Ioi |(J : ℝ)|,
      |g (E, J) * (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) :
    Integrable (fun x : LatticeCone T => g x.1) (compositeRepairExtPos T B J0 ηp ηm) ∧
    Integrable (fun x : LatticeCone T => g x.1) (compositeRepairExtNeg T B J0 ηp ηm) ∧
    (∫ x, g x.1 ∂(compositeRepairExtPos T B J0 ηp ηm)) -
      (∫ x, g x.1 ∂(compositeRepairExtNeg T B J0 ηp ηm)) =
      ∑' J : ℤ, ∫ E in Set.Ioi |(J : ℝ)|,
        g (E, J) * (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) := by
  have haem_vol : ∀ J : ℤ,
      AEMeasurable (fun E : ℝ => compositeRepairOmegaDensity B J0 ηp ηm E J)
        (volume.restrict (Set.Ioi |(J : ℝ)|)) :=
    fun J => aemeasurable_compositeRepairOmegaDensity_volume hB J0 hsp hsm hm hmom J
  have haem_ω : ∀ J : ℤ,
      AEMeasurable (fun E : ℝ => compositeRepairOmegaDensity B J0 ηp ηm E J) (omegaMeasure J) :=
    fun J => (haem_vol J).mono_ac (withDensity_absolutelyContinuous _ _)
  have hpart_int : ∀ (sgn : ℝ), |sgn| = 1 →
      (∀ J : ℤ, Integrable (fun E => g (E, J))
        (((omegaMeasure J).restrict (Set.Ioi B)).withDensity
          (fun E => ENNReal.ofReal (sgn * compositeRepairOmegaDensity B J0 ηp ηm E J)))) ∧
      (∀ J : ℤ, ∫ E, ‖g (E, J)‖
          ∂(((omegaMeasure J).restrict (Set.Ioi B)).withDensity
            (fun E => ENNReal.ofReal (sgn * compositeRepairOmegaDensity B J0 ηp ηm E J))) ≤
        ∫ E in Set.Ioi |(J : ℝ)|,
          |g (E, J) * (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))|) := by
    intro sgn hsgn
    have hrow_part : ∀ J : ℤ, Integrable (fun E => g (E, J))
        (((omegaMeasure J).restrict (Set.Ioi B)).withDensity
          (fun E => ENNReal.ofReal (sgn * compositeRepairOmegaDensity B J0 ηp ηm E J))) := by
      intro J
      have hdens_aem : AEMeasurable
          (fun E => ENNReal.ofReal (sgn * compositeRepairOmegaDensity B J0 ηp ηm E J))
          ((omegaMeasure J).restrict (Set.Ioi B)) :=
        ENNReal.measurable_ofReal.comp_aemeasurable
          (aemeasurable_const.mul ((haem_ω J).mono_measure Measure.restrict_le_self))
      rw [integrable_withDensity_iff_integrable_smul₀' hdens_aem
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      change IntegrableOn _ (Set.Ioi B) (omegaMeasure J)
      rw [← integrable_indicator_iff measurableSet_Ioi, integrable_omegaMeasure_real_iff]
      refine (hrow J).abs.mono' ?_ (Eventually.of_forall fun E => ?_)
      · have h1 : AEStronglyMeasurable
            (fun E : ℝ => (ENNReal.ofReal (sgn * compositeRepairOmegaDensity B J0 ηp ηm E J)).toReal)
            (volume.restrict (Set.Ioi |(J : ℝ)|)) :=
          (ENNReal.measurable_toReal.comp_aemeasurable
            (ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.mul (haem_vol J)))).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun E : ℝ => g (E, J))
            (volume.restrict (Set.Ioi |(J : ℝ)|)) :=
          (hg_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        have h3 : AEStronglyMeasurable (fun E : ℝ => Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))
            (volume.restrict (Set.Ioi |(J : ℝ)|)) :=
          (Real.continuous_sqrt.comp ((continuous_pow 2).sub continuous_const)).aestronglyMeasurable
        exact (((h1.mul h2).indicator measurableSet_Ioi).aemeasurable.div h3.aemeasurable).aestronglyMeasurable
      · by_cases hEB : E ∈ Set.Ioi B
        · simp only [Set.indicator_of_mem hEB, smul_eq_mul, Real.norm_eq_abs, abs_div, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _), ENNReal.toReal_ofReal']
          have hmax : |max (sgn * compositeRepairOmegaDensity B J0 ηp ηm E J) 0| ≤
              |compositeRepairOmegaDensity B J0 ηp ηm E J| := by
            have habs : |sgn * compositeRepairOmegaDensity B J0 ηp ηm E J| =
                |compositeRepairOmegaDensity B J0 ηp ηm E J| := by
              rw [abs_mul, hsgn, one_mul]
            rcases le_total (sgn * compositeRepairOmegaDensity B J0 ηp ηm E J) 0 with hle | hge
            · simp [max_eq_right hle]
            · rw [max_eq_left hge, ← habs]
          have hnum : |max (sgn * compositeRepairOmegaDensity B J0 ηp ηm E J) 0| * |g (E, J)| ≤
              |g (E, J)| * |compositeRepairOmegaDensity B J0 ηp ηm E J| := by
            rw [mul_comm (|g (E, J)|)]
            exact mul_le_mul_of_nonneg_right hmax (abs_nonneg _)
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
        · simp only [Set.indicator_of_notMem hEB, zero_div, norm_zero]
          exact abs_nonneg _
    refine ⟨hrow_part, fun J => ?_⟩
    have hdens_aem : AEMeasurable
        (fun E => ENNReal.ofReal (sgn * compositeRepairOmegaDensity B J0 ηp ηm E J))
        ((omegaMeasure J).restrict (Set.Ioi B)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (aemeasurable_const.mul ((haem_ω J).mono_measure Measure.restrict_le_self))
    rw [integral_withDensity_eq_integral_toReal_smul₀ hdens_aem
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    change ∫ E in Set.Ioi B, _ ∂(omegaMeasure J) ≤ _
    rw [← integral_indicator measurableSet_Ioi, integral_omegaMeasure_real]
    have hle_int : IntegrableOn (fun E : ℝ =>
        (Set.Ioi B).indicator
          (fun E => (ENNReal.ofReal (sgn * compositeRepairOmegaDensity B J0 ηp ηm E J)).toReal •
            ‖g (E, J)‖) E /
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) (Set.Ioi |(J : ℝ)|) := by
      have h := (hrow_part J).norm
      rw [integrable_withDensity_iff_integrable_smul₀' hdens_aem
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
      change IntegrableOn _ (Set.Ioi B) (omegaMeasure J) at h
      rwa [← integrable_indicator_iff measurableSet_Ioi, integrable_omegaMeasure_real_iff] at h
    refine integral_mono_ae hle_int (hrow J).abs (Eventually.of_forall fun E => ?_)
    by_cases hEB : E ∈ Set.Ioi B
    · simp only [Set.indicator_of_mem hEB, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_nonneg (Real.sqrt_nonneg _), ENNReal.toReal_ofReal']
      have hmax : max (sgn * compositeRepairOmegaDensity B J0 ηp ηm E J) 0 ≤
          |compositeRepairOmegaDensity B J0 ηp ηm E J| := by
        have habs : |sgn * compositeRepairOmegaDensity B J0 ηp ηm E J| =
            |compositeRepairOmegaDensity B J0 ηp ηm E J| := by
          rw [abs_mul, hsgn, one_mul]
        exact max_le ((le_abs_self _).trans_eq habs) (abs_nonneg _)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (by rw [mul_comm (|g (E, J)|)]; exact mul_le_mul_of_nonneg_right hmax (abs_nonneg _))
        (Real.sqrt_nonneg _)
    · simp only [Set.indicator_of_notMem hEB, zero_div]
      exact abs_nonneg _
  have hpos_part := hpart_int 1 (by norm_num)
  have hneg_part := hpart_int (-1) (by norm_num)
  have hint_pos : Integrable (fun x : LatticeCone T => g x.1)
      (compositeRepairExtPos T B J0 ηp ηm) := by
    unfold compositeRepairExtPos
    refine integrable_sum_measure (fun J => ?_) ?_
    · rw [integrable_liftRowMeasure_iff J (compositeRepairExtRowPos_cone_supp hTB J0 ηp ηm J)
        hg_cont.measurable]
      simpa only [compositeRepairExtRowPos, posPartMeasure, one_mul] using hpos_part.1 J
    · refine hsum.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) fun J => ?_
      rw [integral_liftRowMeasure J (compositeRepairExtRowPos_cone_supp hTB J0 ηp ηm J)
        hg_cont.norm.measurable]
      simpa only [compositeRepairExtRowPos, posPartMeasure, one_mul] using hpos_part.2 J
  have hint_neg : Integrable (fun x : LatticeCone T => g x.1)
      (compositeRepairExtNeg T B J0 ηp ηm) := by
    unfold compositeRepairExtNeg
    refine integrable_sum_measure (fun J => ?_) ?_
    · rw [integrable_liftRowMeasure_iff J (compositeRepairExtRowNeg_cone_supp hTB J0 ηp ηm J)
        hg_cont.measurable]
      simpa only [compositeRepairExtRowNeg, negPartMeasure, neg_one_mul] using hneg_part.1 J
    · refine hsum.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) fun J => ?_
      rw [integral_liftRowMeasure J (compositeRepairExtRowNeg_cone_supp hTB J0 ηp ηm J)
        hg_cont.norm.measurable]
      simpa only [compositeRepairExtRowNeg, negPartMeasure, neg_one_mul] using hneg_part.2 J
  refine ⟨hint_pos, hint_neg, ?_⟩
  have hsum_pos := (hasSum_integral_measure hint_pos).summable
  have hsum_neg := (hasSum_integral_measure hint_neg).summable
  unfold compositeRepairExtPos compositeRepairExtNeg
  rw [integral_sum_measure hint_pos, integral_sum_measure hint_neg, ← hsum_pos.tsum_sub hsum_neg]
  refine tsum_congr fun J => ?_
  rw [integral_liftRowMeasure J (compositeRepairExtRowPos_cone_supp hTB J0 ηp ηm J) hg_cont.measurable,
    integral_liftRowMeasure J (compositeRepairExtRowNeg_cone_supp hTB J0 ηp ηm J) hg_cont.measurable]
  have hp_aem : AEMeasurable
      (fun E => ENNReal.ofReal (compositeRepairOmegaDensity B J0 ηp ηm E J))
      ((omegaMeasure J).restrict (Set.Ioi B)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((haem_ω J).mono_measure Measure.restrict_le_self)
  have hm_aem : AEMeasurable
      (fun E => ENNReal.ofReal (-compositeRepairOmegaDensity B J0 ηp ηm E J))
      ((omegaMeasure J).restrict (Set.Ioi B)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((haem_ω J).mono_measure Measure.restrict_le_self).neg
  rw [compositeRepairExtRowPos, compositeRepairExtRowNeg, posPartMeasure, negPartMeasure,
    integral_withDensity_eq_integral_toReal_smul₀ hp_aem
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hm_aem
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change (∫ E in Set.Ioi B, _ ∂(omegaMeasure J)) - (∫ E in Set.Ioi B, _ ∂(omegaMeasure J)) = _
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    integral_omegaMeasure_real, integral_omegaMeasure_real]
  have hpi : IntegrableOn (fun E : ℝ =>
      (Set.Ioi B).indicator
        (fun E => (ENNReal.ofReal (compositeRepairOmegaDensity B J0 ηp ηm E J)).toReal • g (E, J)) E /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) (Set.Ioi |(J : ℝ)|) := by
    have h := hpos_part.1 J
    simp only [one_mul] at h
    rw [integrable_withDensity_iff_integrable_smul₀' hp_aem
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
    change IntegrableOn _ (Set.Ioi B) (omegaMeasure J) at h
    rwa [← integrable_indicator_iff measurableSet_Ioi, integrable_omegaMeasure_real_iff] at h
  have hmi : IntegrableOn (fun E : ℝ =>
      (Set.Ioi B).indicator
        (fun E => (ENNReal.ofReal (-compositeRepairOmegaDensity B J0 ηp ηm E J)).toReal • g (E, J)) E /
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) (Set.Ioi |(J : ℝ)|) := by
    have h := hneg_part.1 J
    simp only [neg_one_mul] at h
    rw [integrable_withDensity_iff_integrable_smul₀' hm_aem
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
    change IntegrableOn _ (Set.Ioi B) (omegaMeasure J) at h
    rwa [← integrable_indicator_iff measurableSet_Ioi, integrable_omegaMeasure_real_iff] at h
  rw [← integral_sub hpi hmi]
  -- On `Ioi |J|`, drop the `Ioi B` indicator using band cancellation (`E < B`) and `volume {B} = 0`.
  have hneB : ∀ᵐ E ∂(volume.restrict (Set.Ioi |(J : ℝ)|)), E ≠ B := by
    rw [ae_iff]
    have hset : {E : ℝ | ¬E ≠ B} = {B} := by ext E; simp
    rw [hset]
    exact le_antisymm ((Measure.restrict_le_self _).trans_eq Real.volume_singleton) bot_le
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hneB] with E hEJ hne
  by_cases hBE : B < E
  · have hmem : E ∈ Set.Ioi B := hBE
    simp only [Set.indicator_of_mem hmem, smul_eq_mul, ENNReal.toReal_ofReal']
    rcases le_total (compositeRepairOmegaDensity B J0 ηp ηm E J) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
  · have hnot : E ∉ Set.Ioi B := hBE
    have hEB : E < B := lt_of_le_of_ne (not_lt.mp hBE) hne
    have hzero := compositeRepairOmegaDensity_eq_zero_on_band_lt hB J0 hsp hsm hm hmom hEJ hEB
    simp only [Set.indicator_of_notMem hnot, zero_div, sub_self, hzero, mul_zero]

/-- **Joint-Laplace integrability of the lifted exterior repairs** for all real `β_L, β_R > 0`:
both `compositeRepairExtPos` and `compositeRepairExtNeg` integrate `latticeEnv βL βR`. -/
theorem compositeRepairExt_integrable_latticeEnv {T B : ℝ} (hB : 2 ≤ B) (hTB : T ≤ B)
    (J0 : ℤ) (hJ0 : |(J0 : ℝ)| ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    Integrable (latticeEnv βL βR) (compositeRepairExtPos T B J0 ηp ηm) ∧
    Integrable (latticeEnv βL βR) (compositeRepairExtNeg T B J0 ηp ηm) := by
  let g : ℝ × ℤ → ℝ := fun p =>
    Real.exp (-2 * π * (βL * (toChiral p).1 + βR * (toChiral p).2))
  have hg_cont : Continuous g := by
    unfold g
    exact Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul (continuous_fst.comp continuous_toChiral)).add
        (continuous_const.mul (continuous_snd.comp continuous_toChiral))))
  have hlap := compositeRepair_jointLaplace_abs_conv hB J0 hJ0 hsp hsm hm hmom hL hR
  have hres := compositeRepairExt_integrable_and_sub hB hTB J0 hsp hsm hm hmom hg_cont hlap.1 hlap.2
  exact ⟨hres.1, hres.2.1⟩

/-- **Local finiteness (bounded-energy finiteness)** of the lifted exterior repairs: for every
energy cutoff `R : ℝ`, both `compositeRepairExtPos` and `compositeRepairExtNeg` assign finite
measure to `{x : LatticeCone T | x.1.1 ≤ R}` (deduced from `latticeEnv 1 1` integrability). -/
theorem compositeRepairExt_Iic_lt_top {T B : ℝ} (hB : 2 ≤ B) (hTB : T ≤ B)
    (J0 : ℤ) (hJ0 : |(J0 : ℝ)| ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm)
    (R : ℝ) :
    compositeRepairExtPos T B J0 ηp ηm {x : LatticeCone T | x.1.1 ≤ R} < ∞ ∧
    compositeRepairExtNeg T B J0 ηp ηm {x : LatticeCone T | x.1.1 ≤ R} < ∞ := by
  have hint := compositeRepairExt_integrable_latticeEnv (T := T) hB hTB J0 hJ0 hsp hsm hm hmom
    zero_lt_one zero_lt_one
  have hhelper : ∀ {μ : Measure (LatticeCone T)}, Integrable (latticeEnv 1 1) μ →
      μ {x : LatticeCone T | x.1.1 ≤ R} < ∞ := by
    intro μ hμ
    set c : ℝ := Real.exp (-2 * π * R) with hc_def
    have hc_pos : 0 < c := Real.exp_pos _
    have hS_meas : MeasurableSet {x : LatticeCone T | x.1.1 ≤ R} :=
      measurableSet_le (measurable_energy T) measurable_const
    have hmul_lt : ENNReal.ofReal c * μ {x : LatticeCone T | x.1.1 ≤ R} < ∞ := by
      calc ENNReal.ofReal c * μ {x : LatticeCone T | x.1.1 ≤ R}
          = ∫⁻ _ in {x : LatticeCone T | x.1.1 ≤ R}, ENNReal.ofReal c ∂μ := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ x in {x : LatticeCone T | x.1.1 ≤ R}, ‖latticeEnv 1 1 x‖ₑ ∂μ := by
            refine setLIntegral_mono' hS_meas fun x hx => ?_
            rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (by unfold latticeEnv; exact Real.exp_pos _)]
            refine ENNReal.ofReal_le_ofReal ?_
            unfold latticeEnv
            apply Real.exp_le_exp.mpr
            have hsum : 1 * (toChiral x.1).1 + 1 * (toChiral x.1).2 = x.1.1 := by
              rw [one_mul, one_mul, toChiral_sum]
            rw [hsum]
            have hpi : 0 < π := Real.pi_pos
            have hxR : x.1.1 ≤ R := hx
            nlinarith
        _ ≤ ∫⁻ x, ‖latticeEnv 1 1 x‖ₑ ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
        _ < ∞ := hμ.hasFiniteIntegral
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hmul_lt
    exact lt_irrefl ∞ hmul_lt
  exact ⟨hhelper hint.1, hhelper hint.2⟩

/-- **Exact `PSL(2, ℤ)` crossing balance for the lifted exterior composite repair**
(`integrality_lattice.tex`, Lemma INT-5C `int:lat-repair` and Theorem INT-6 `int:int-spin`,
line 206): for a single-row seed `η = ηp - ηm` supported inside `LatticeCone T` on `[|J₀|, B]`
with `m ≥ 1` matching moments,
`∫ X_{β_L, β_R} d(lift ηp) + ∫ X_{β_L, β_R} dRp = ∫ X_{β_L, β_R} d(lift ηm) + ∫ X_{β_L, β_R} dRm`. -/
theorem compositeRepairExt_crossing {T B : ℝ} (hB : 2 ≤ B) (hTB : T ≤ B)
    (J0 : ℤ) (hJ0 : |(J0 : ℝ)| ≤ B)
    {ηp ηm : Measure ℝ} [IsFiniteMeasure ηp] [IsFiniteMeasure ηm]
    (hsp : ∀ᵐ E' ∂ηp, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ᵐ E' ∂ηm, |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hcone_p : ηp {E : ℝ | (E, J0) ∈ latticeConeSet T}ᶜ = 0)
    (hcone_m : ηm {E : ℝ | (E, J0) ∈ latticeConeSet T}ᶜ = 0)
    {m : ℕ} (hm : 1 ≤ m)
    (hmom : ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂ηp = ∫ E', E' ^ j ∂ηm)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂(liftRowMeasure T J0 ηp) +
      ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂(compositeRepairExtPos T B J0 ηp ηm) =
    ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂(liftRowMeasure T J0 ηm) +
      ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂(compositeRepairExtNeg T B J0 ηp ηm) := by
  let g : ℝ × ℤ → ℝ := fun p => Spin.spinThermalX βL βR (toChiral p).1 (toChiral p).2
  have hg_cont : Continuous g := by
    unfold g Spin.spinThermalX
    have h1 : Continuous (fun p : ℝ × ℤ => (toChiral p).1) := continuous_fst.comp continuous_toChiral
    have h2 : Continuous (fun p : ℝ × ℤ => (toChiral p).2) := continuous_snd.comp continuous_toChiral
    exact (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul h1).add (continuous_const.mul h2)))).sub
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul ((h1.div_const βL).add (h2.div_const βR)))))
  have hX := compositeRepair_spinThermalX_abs_conv hB J0 hJ0 hsp hsm hm hmom hL hR
  have hrep := compositeRepairExt_integrable_and_sub hB hTB J0 hsp hsm hm hmom hg_cont hX.1 hX.2
  have hcross := compositeRepair_crossing hB J0 hJ0 hsp hsm hm hmom hL hR
  have hlift_p :
      ∫ x, g x.1 ∂(liftRowMeasure T J0 ηp) =
        ∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) ∂ηp :=
    integral_liftRowMeasure J0 hcone_p hg_cont.measurable
  have hlift_m :
      ∫ x, g x.1 ∂(liftRowMeasure T J0 ηm) =
        ∫ E', Spin.spinThermalX βL βR ((E' + (J0 : ℝ)) / 2) ((E' - (J0 : ℝ)) / 2) ∂ηm :=
    integral_liftRowMeasure J0 hcone_m hg_cont.measurable
  have hrep_eq :
      (∫ x, g x.1 ∂(compositeRepairExtPos T B J0 ηp ηm)) -
        (∫ x, g x.1 ∂(compositeRepairExtNeg T B J0 ηp ηm)) =
      ∑' J : ℤ, ∫ E in Set.Ioi |(J : ℝ)|,
        Spin.spinThermalX βL βR ((E + (J : ℝ)) / 2) ((E - (J : ℝ)) / 2) *
          (compositeRepairOmegaDensity B J0 ηp ηm E J / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) := hrep.2.2
  change (∫ x, g x.1 ∂(liftRowMeasure T J0 ηp)) +
      (∫ x, g x.1 ∂(compositeRepairExtPos T B J0 ηp ηm)) =
    (∫ x, g x.1 ∂(liftRowMeasure T J0 ηm)) +
      (∫ x, g x.1 ∂(compositeRepairExtNeg T B J0 ηp ηm))
  linarith

/-- **Condition `balance` of `ShellSetup.CellStep`** (`int:shell-inv`, `int:int-spin`):
for every active row `r : {J0 // J0 ∈ activeRows T j}` of a `LatticePreRepairStep` and every
thermal crossing test `X_{β_L, β_R}` (`β_L, β_R > 0`), the seed's crossing pairing plus the
lifted repairs' pairing vanishes. -/
theorem LatticePreRepairStep.repair_balance
    {T δ : ℝ} {j m : ℕ} {lam ρ ν0 : Measure (LatticeCone T)}
    (P : LatticePreRepairStep T δ j m lam ρ ν0)
    (hB : 2 ≤ T + ((j + 2 : ℕ) : ℝ)) (hm : 1 ≤ m)
    (r : {J0 : ℤ // J0 ∈ activeRows T j})
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂P.σ_cell r.1 +
      ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂P.repairPos r.1 =
    ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂P.μ_cell r.1 +
      ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂P.repairNeg r.1 := by
  have := P.σ_row_fin r.1 r.2
  have := P.μ_row_fin r.1 r.2
  have hTB : T ≤ T + ((j + 2 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by positivity
    linarith
  have hJ0 : |(r.1 : ℝ)| ≤ T + ((j + 2 : ℕ) : ℝ) := by
    have hlt : |(r.1 : ℝ)| < T + ((j + 1 : ℕ) : ℝ) := mem_activeRows_iff.mp r.2
    push_cast at hlt ⊢
    linarith
  rw [P.σ_cell_eq r.1 r.2, P.μ_cell_eq r.1 r.2]
  exact compositeRepairExt_crossing hB hTB r.1 hJ0
    (P.row_ae_band_σ r.1 r.2) (P.row_ae_band_μ r.1 r.2)
    (P.row_cone_supp_σ r.1 r.2) (P.row_cone_supp_μ r.1 r.2)
    hm (P.row_power_moments r.1 r.2) hL hR

/-! ## Section 5: Resulting `ShellSetup.CellStep` via `LatticePreRepairStep.toCellStep` -/

/-- **Complete `ShellSetup.CellStep` from `LatticePreRepairStep` and lifted composite repairs**
(`int:int-spin`, `int:shell-inv`): discharges `Rp_null`, `Rm_null`, `R_le`, and `balance` using
`P.repairPos` and `P.repairNeg`, and feeds them into `LatticePreRepairStep.toCellStep`. -/
theorem LatticePreRepairStep.toCellStepWithRepair
    {a T δ c5 cδ : ℝ} {j m : ℕ}
    {lam ρ ν0 : Measure (LatticeCone T)}
    (P : LatticePreRepairStep T δ j m lam ρ ν0)
    (S : ShellSetup (LatticeCone T))
    (hΩ : S.Ω = latticeΩ T) (hρ : S.ρ = ρ) (hδ_eq : S.δ = δ)
    (hb : int6Budget j ≤ S.b j)
    (hK : ∀ α : S.I, ∃ βL βR : ℝ, 0 < βL ∧ 0 < βR ∧
      ∀ x : LatticeCone T, S.K α x = Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2)
    (hcomp : ∀ (r : {J : ℤ // J ∈ activeRows T j}) (γ : S.Γ),
      ∀ x ∈ rowCell T j r.1, ∀ y ∈ rowCell T j r.1, S.e γ x ≤ S.C γ * S.e (S.γ' γ) y)
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (ha_thr : int6AThreshold c5 cδ ≤ a)
    (hTa : (3 / 10 : ℝ) * a ≤ T)
    (hm_ge : int6K int6C1 (int6D int6C1) * (T + ((j + 2 : ℕ) : ℝ)) ≤ (m : ℝ))
    (hδ : cδ * a ^ (-42 : ℝ) ≤ δ)
    (hρ_floor : ∀ J : ℤ,
      ((omegaMeasure J).restrict (Set.Ioi (T + ((j + 2 : ℕ) : ℝ)))).withDensity
        (fun E => ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (int6Kappa * Real.sqrt (a * E)))) ≤ rowMeasure ρ J)
    (hcount : ν0.real {x : LatticeCone T | x.1.1 ≤ T + ((j + 2 : ℕ) : ℝ)} ≤
      2 * Real.sqrt (T + ((j + 2 : ℕ) : ℝ)) *
        Real.exp (6 * π * a + 4 * π * Real.sqrt (a * (T + ((j + 2 : ℕ) : ℝ))))) :
    S.CellStep j lam (ι := {J0 : ℤ // J0 ∈ activeRows T j})
      (fun r => rowCell T j r.1) (fun r => P.μ_cell r.1) (fun r => P.σ_cell r.1)
      (fun r => P.repairPos r.1) (fun r => P.repairNeg r.1) := by
  have haB : (3 / 10 : ℝ) * a ≤ T + ((j + 2 : ℕ) : ℝ) := by
    have hj_nn : (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by positivity
    linarith
  have ⟨_, hB2, _⟩ := int6PolyConst_le_exp_half_of_ge_threshold hc5 hcδ ha_thr haB
  have hm1 : 1 ≤ m := by
    have hK_pos : 0 < int6K int6C1 (int6D int6C1) := int6K_pos int6C1_nonneg
    have hpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (mul_pos hK_pos (by linarith)) hm_ge
    exact Nat.pos_of_ne_zero (by intro h0; simp [h0] at hpos)
  refine P.toCellStep S hΩ hρ hδ_eq hcomp
    (Rp := fun r => P.repairPos r.1) (Rm := fun r => P.repairNeg r.1)
    (fun r => by rw [hΩ]; exact P.repairPos_null r.1)
    (fun r => by rw [hΩ]; exact P.repairNeg_null r.1)
    (P.sum_repair_le_cm S hρ hδ_eq hb hc5 hcδ ha_thr hTa hm_ge hδ hρ_floor hcount)
    (fun r α => ?_)
  obtain ⟨βL, βR, hL, hR, hKα⟩ := hK α
  have hfun : S.K α = fun x : LatticeCone T =>
      Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 := funext hKα
  rw [hfun]
  exact P.repair_balance hB2 hm1 r hL hR

/-- Specialization of `toCellStepWithRepair` when the `ShellSetup` envelopes are `latticeEnv βL βR`
with comparison factor `exp (2 * π * (βL + βR))` and `S.γ' γ = γ` (`integrality_lattice.tex`,
line 222), discharging `hcomp` directly from `P.comparison`. -/
theorem LatticePreRepairStep.toCellStepWithRepair_of_latticeEnv
    {a T δ c5 cδ : ℝ} {j m : ℕ}
    {lam ρ ν0 : Measure (LatticeCone T)}
    (P : LatticePreRepairStep T δ j m lam ρ ν0)
    (S : ShellSetup (LatticeCone T))
    (hΩ : S.Ω = latticeΩ T) (hρ : S.ρ = ρ) (hδ_eq : S.δ = δ)
    (hb : int6Budget j ≤ S.b j)
    (hK : ∀ α : S.I, ∃ βL βR : ℝ, 0 < βL ∧ 0 < βR ∧
      ∀ x : LatticeCone T, S.K α x = Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2)
    (he : ∀ γ : S.Γ, ∃ βL βR : ℝ, 0 < βL ∧ 0 < βR ∧
      S.γ' γ = γ ∧
      S.C γ = Real.exp (2 * π * (βL + βR)) ∧
      ∀ x : LatticeCone T, S.e γ x = latticeEnv βL βR x)
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (ha_thr : int6AThreshold c5 cδ ≤ a)
    (hTa : (3 / 10 : ℝ) * a ≤ T)
    (hm_ge : int6K int6C1 (int6D int6C1) * (T + ((j + 2 : ℕ) : ℝ)) ≤ (m : ℝ))
    (hδ : cδ * a ^ (-42 : ℝ) ≤ δ)
    (hρ_floor : ∀ J : ℤ,
      ((omegaMeasure J).restrict (Set.Ioi (T + ((j + 2 : ℕ) : ℝ)))).withDensity
        (fun E => ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (int6Kappa * Real.sqrt (a * E)))) ≤ rowMeasure ρ J)
    (hcount : ν0.real {x : LatticeCone T | x.1.1 ≤ T + ((j + 2 : ℕ) : ℝ)} ≤
      2 * Real.sqrt (T + ((j + 2 : ℕ) : ℝ)) *
        Real.exp (6 * π * a + 4 * π * Real.sqrt (a * (T + ((j + 2 : ℕ) : ℝ))))) :
    S.CellStep j lam (ι := {J0 : ℤ // J0 ∈ activeRows T j})
      (fun r => rowCell T j r.1) (fun r => P.μ_cell r.1) (fun r => P.σ_cell r.1)
      (fun r => P.repairPos r.1) (fun r => P.repairNeg r.1) := by
  refine P.toCellStepWithRepair S hΩ hρ hδ_eq hb hK ?_ hc5 hcδ ha_thr hTa hm_ge hδ hρ_floor hcount
  intro r γ x hx y hy
  obtain ⟨βL, βR, hL, hR, hγ', hC, heγ⟩ := he γ
  rw [hγ', hC, heγ x, heγ y]
  exact P.comparison r.1 r.2 βL βR hL hR x hx y hy

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepairExtPos_Iic_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepairExtPos_Iic_eq_zero

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepairExtNeg_Iic_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepairExtNeg_Iic_eq_zero

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.repairPos_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.repairPos_null

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.repairNeg_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.repairNeg_null

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.nullSingletonClass_compositeRepairExtPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.nullSingletonClass_compositeRepairExtPos

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.nullSingletonClass_compositeRepairExtNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.nullSingletonClass_compositeRepairExtNeg

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.sum_repair_le_reserve_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.sum_repair_le_reserve_budget

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.sum_repair_le_cm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.sum_repair_le_cm

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepair_jointLaplace_abs_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepair_jointLaplace_abs_conv

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepair_spinThermalX_abs_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepair_spinThermalX_abs_conv

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepairExt_integrable_and_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepairExt_integrable_and_sub

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepairExt_integrable_latticeEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepairExt_integrable_latticeEnv

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepairExt_Iic_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepairExt_Iic_lt_top

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepairExt_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.compositeRepairExt_crossing

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.repair_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.repair_balance

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.toCellStepWithRepair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.toCellStepWithRepair

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.toCellStepWithRepair_of_latticeEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.toCellStepWithRepair_of_latticeEnv

end FormalResearch.ModularBootstrap.Integrality.Lattice
