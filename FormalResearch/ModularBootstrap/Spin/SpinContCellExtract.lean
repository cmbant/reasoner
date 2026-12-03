module

public import FormalResearch.ModularBootstrap.Spin.SpinContCells
public import FormalResearch.ModularBootstrap.Integrality.ShellInvDefs

/-!
# Continuous-spin shell-cell extraction (`int:cont-spin`, Step 2 extraction)

`CFT/modular_bootstrap/paper/integrality_spin.tex`, Proof of Theorem INT-7 (`int:cont-spin`),
Step 2 (closed-form extraction of `μ_{p,q}` on `spinShellCells T_log j`):

Given `lam` satisfying the stage-`j` invariants, `spinCellExtract_exists` constructs for every
`pq ∈ spinShellCells T_log j` a finite measure `μ_cell pq` supported in
`Subtype.val ⁻¹' spinClosedCell (spinShellH T_log (j + 1)) pq`, with integer total mass
`N_tot pq ≥ 1`, uniform reserve floor `(1 / 16) * δ * ρ` on the closed $2h \times 2h$ cell,
`∑ μ_cell ≤ lam`, `hmu_supp`, `hshell_vanish`, and `hshell_reserve`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap.Integrality

/-- Output of the stage-`j` cell extraction across `pq ∈ spinShellCells T_log j`. -/
structure SpinCellExtractData (T_log : ℝ) (j : ℕ)
    (lam : Measure ↥(staircaseR T_log)) (ρ : Measure ↥(staircaseR T_log)) (δ : ℝ) where
  μ_cell : (ℕ × ℕ) → Measure ↥(staircaseR T_log)
  N_tot : (ℕ × ℕ) → ℕ
  hN_pos : ∀ pq ∈ spinShellCells T_log j, 1 ≤ N_tot pq
  hmass : ∀ pq ∈ spinShellCells T_log j, μ_cell pq univ = (N_tot pq : ℝ≥0∞)
  hsupp : ∀ pq ∈ spinShellCells T_log j,
    μ_cell pq (Subtype.val ⁻¹' spinClosedCell (spinShellH T_log (j + 1)) pq)ᶜ = 0
  hfin : ∀ pq ∈ spinShellCells T_log j, IsFiniteMeasure (μ_cell pq)
  hfloor : ∀ pq ∈ spinShellCells T_log j,
    (ENNReal.ofReal ((1 / 16 : ℝ) * δ) • ρ).restrict
        (Subtype.val ⁻¹' spinClosedCell (spinShellH T_log (j + 1)) pq) ≤ μ_cell pq
  hmu_le : ∑ pq ∈ spinShellCells T_log j, μ_cell pq ≤ lam
  hmu_supp : (∑ pq ∈ spinShellCells T_log j, μ_cell pq)
    (Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1)) \
       Iio (spinShellR T_log j) ×ˢ Iio (spinShellR T_log j)) ∪
     Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 2)) ×ˢ Iio (spinShellR T_log (j + 2)) \
       Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1))))ᶜ = 0
  hshell_vanish : ∀ A : Set ↥(staircaseR T_log), MeasurableSet A →
    A ⊆ Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1)) \
      Iio (spinShellR T_log j) ×ˢ Iio (spinShellR T_log j)) →
    lam A ≤ (∑ pq ∈ spinShellCells T_log j, μ_cell pq) A
  hshell_reserve : ∀ A : Set ↥(staircaseR T_log), MeasurableSet A →
    A ⊆ Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 2)) ×ˢ Iio (spinShellR T_log (j + 2)) \
      Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1))) →
    (∑ pq ∈ spinShellCells T_log j, μ_cell pq + ENNReal.ofReal ((5 / 8 : ℝ) * δ) • ρ) A ≤ lam A

private lemma cm_restrict_staircase_zero {a T_log δ : ℝ} (hT : 0 < T_log)
    {S : Set (ℝ × ℝ)} (hS : volume S = 0) :
    ((ENNReal.ofReal δ • (rhoStairR a T_log).comap (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ))
      (Subtype.val ⁻¹' S : Set ↥(staircaseR T_log))) = 0 := by
  have hc : IsClosed (staircaseR T_log) := isClosed_staircaseR hT
  have hemb : MeasurableEmbedding (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe hc.measurableSet
  rw [smul_apply, smul_eq_mul, hemb.comap_apply]
  have hvol : (volume.restrict (staircaseR T_log))
      (Subtype.val '' (Subtype.val ⁻¹' S : Set ↥(staircaseR T_log))) = 0 :=
    measure_mono_null (Set.image_preimage_subset Subtype.val S)
      (Measure.restrict_le_self.absolutelyContinuous hS)
  have hmono : rhoStairR a T_log
      (Subtype.val '' (Subtype.val ⁻¹' S : Set ↥(staircaseR T_log))) = 0 :=
    withDensity_absolutelyContinuous _ _ hvol
  rw [hmono, mul_zero]

private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, add_apply, ih]

private lemma spinCellExtract_tail_props {T_log δ : ℝ} (_hT : 1 ≤ T_log) (hδ0 : 0 < δ) (j : ℕ)
    (lam μ_sum : Measure ↥(staircaseR T_log))
    (ρ : Measure ↥(staircaseR T_log))
    (U₁ U₂ : Set ↥(staircaseR T_log))
    (hU1_meas : MeasurableSet U₁) (hU2_meas : MeasurableSet U₂)
    (hU1_U2_disj : Disjoint U₁ U₂)
    (hU1_eq_lam : ∀ A : Set ↥(staircaseR T_log), MeasurableSet A → μ_sum (A ∩ U₁) = lam (A ∩ U₁))
    (hU2_le_cm : ∀ A : Set ↥(staircaseR T_log), MeasurableSet A →
      μ_sum (A ∩ U₂) ≤ (ENNReal.ofReal ((3 / 16 : ℝ) * δ) • ρ) (A ∩ U₂))
    (hU1_shell0 : U₁ ⊆ Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 1)) ×ˢ
      Iio (spinShellR T_log (j + 1)) \ Iio (spinShellR T_log j) ×ˢ Iio (spinShellR T_log j)))
    (hU2_shell1 : U₂ ⊆ Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 2)) ×ˢ
      Iio (spinShellR T_log (j + 2)) \ Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1))))
    (hshell_sub_U1 : ∀ A : Set ↥(staircaseR T_log),
      A ⊆ Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 1)) ×ˢ
        Iio (spinShellR T_log (j + 1)) \ Iio (spinShellR T_log j) ×ˢ Iio (spinShellR T_log j)) →
      A ⊆ U₁)
    (hmu_zero_off : ∀ A : Set ↥(staircaseR T_log), MeasurableSet A →
      Disjoint A U₁ → Disjoint A U₂ → μ_sum A = 0)
    (hE0 : ∀ A : Set ↥(staircaseR T_log), MeasurableSet A →
      A ⊆ (Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1))))ᶜ →
      (ENNReal.ofReal (defaultCE j * δ) • ρ) A ≤ lam A) :
    μ_sum ≤ lam ∧
    μ_sum (Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1)) \
       Iio (spinShellR T_log j) ×ˢ Iio (spinShellR T_log j)) ∪
     Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 2)) ×ˢ Iio (spinShellR T_log (j + 2)) \
       Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1))))ᶜ = 0 ∧
    (∀ A : Set ↥(staircaseR T_log), MeasurableSet A →
      A ⊆ Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1)) \
        Iio (spinShellR T_log j) ×ˢ Iio (spinShellR T_log j)) →
      lam A ≤ μ_sum A) ∧
    (∀ A : Set ↥(staircaseR T_log), MeasurableSet A →
      A ⊆ Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 2)) ×ˢ Iio (spinShellR T_log (j + 2)) \
        Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1))) →
      (μ_sum + ENNReal.ofReal ((5 / 8 : ℝ) * δ) • ρ) A ≤ lam A) := by
  let cm : ℝ → Measure ↥(staircaseR T_log) := fun b => ENNReal.ofReal (b * δ) • ρ
  let Xshell : ℕ → Set ↥(staircaseR T_log) := fun k =>
    Subtype.val ⁻¹' (Iio (spinShellR T_log (k + 1)) ×ˢ Iio (spinShellR T_log (k + 1)) \
      Iio (spinShellR T_log k) ×ˢ Iio (spinShellR T_log k))
  let Xtail : Set ↥(staircaseR T_log) :=
    (Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1))))ᶜ
  have hU2_tail : U₂ ⊆ Xtail := fun x hx => (hU2_shell1 hx).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Measure.le_iff.2 fun A hA => ?_
    have hdecomp : ∀ ν : Measure ↥(staircaseR T_log),
        ν A = ν (A ∩ U₁) + ν (A ∩ U₂) + ν (A \ (U₁ ∪ U₂)) := fun ν => by
      have h1 := (measure_inter_add_sdiff A (hU1_meas.union hU2_meas) (μ := ν)).symm
      have h2 := (measure_inter_add_sdiff (A ∩ (U₁ ∪ U₂)) hU1_meas (μ := ν)).symm
      have hi1 : (A ∩ (U₁ ∪ U₂)) ∩ U₁ = A ∩ U₁ := by
        ext x; simp only [mem_inter_iff, mem_union]; tauto
      have hi2 : (A ∩ (U₁ ∪ U₂)) \ U₁ = A ∩ U₂ := by
        ext x; simp only [mem_inter_iff, Set.mem_sdiff]
        constructor
        · rintro ⟨⟨hxA, hx1 | hx2⟩, hnx1⟩; exact absurd hx1 hnx1; exact ⟨hxA, hx2⟩
        · rintro ⟨hxA, hx2⟩; refine ⟨⟨hxA, Or.inr hx2⟩, fun hx1 => hU1_U2_disj.le_bot ⟨hx1, hx2⟩⟩
      rw [hi1, hi2] at h2
      rw [h1, h2]
    have hU2_lam : μ_sum (A ∩ U₂) ≤ lam (A ∩ U₂) := by
      refine (hU2_le_cm A hA).trans (le_trans ?_ (hE0 (A ∩ U₂) (hA.inter hU2_meas)
        (inter_subset_right.trans hU2_tail)))
      simp only [smul_apply, smul_eq_mul]
      have hce : (3 / 16 : ℝ) ≤ defaultCE j := by
        unfold defaultCE; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 3) by positivity]
      have hmul : (3 / 16 : ℝ) * δ ≤ defaultCE j * δ := by nlinarith only [hce, hδ0]
      gcongr
    have hU3_zero : μ_sum (A \ (U₁ ∪ U₂)) = 0 :=
      hmu_zero_off _ (hA.diff (hU1_meas.union hU2_meas))
        (Set.disjoint_left.mpr fun x hx hx1 => hx.2 (Or.inl hx1))
        (Set.disjoint_left.mpr fun x hx hx2 => hx.2 (Or.inr hx2))
    rw [hdecomp μ_sum, hdecomp lam, hU1_eq_lam A hA, hU3_zero, add_zero]
    exact (add_le_add le_rfl hU2_lam).trans le_self_add
  · have hm1 : MeasurableSet (Xshell j) :=
      (((measurableSet_Iio.prod measurableSet_Iio).diff (measurableSet_Iio.prod measurableSet_Iio)).preimage
        measurable_subtype_coe)
    have hm2 : MeasurableSet (Xshell (j + 1)) :=
      (((measurableSet_Iio.prod measurableSet_Iio).diff (measurableSet_Iio.prod measurableSet_Iio)).preimage
        measurable_subtype_coe)
    exact hmu_zero_off _ (hm1.union hm2).compl
      (Set.disjoint_left.mpr fun x hx hx1 => hx (Or.inl (hU1_shell0 hx1)))
      (Set.disjoint_left.mpr fun x hx hx2 => hx (Or.inr (hU2_shell1 hx2)))
  · intro A hA hAs
    rw [← inter_eq_left.mpr (hshell_sub_U1 A hAs), hU1_eq_lam A hA]
  · intro A hA hAs
    have hAE : A ⊆ Xtail := fun x hx => (hAs hx).2
    have hdisj_U1 : Disjoint A U₁ := Set.disjoint_left.mpr fun x hx hx1 =>
      (hAE hx) (hU1_shell0 hx1).1
    have hdiff_zero : μ_sum (A \ U₂) = 0 :=
      hmu_zero_off (A \ U₂) (hA.diff hU2_meas)
        (hdisj_U1.mono_left Set.sdiff_subset) disjoint_sdiff_self_left
    rw [add_apply, ← measure_inter_add_sdiff A hU2_meas (μ := μ_sum),
      ← measure_inter_add_sdiff A hU2_meas (μ := ENNReal.ofReal (5 / 8 * δ) • ρ),
      ← measure_inter_add_sdiff A hU2_meas (μ := lam), hdiff_zero, add_zero]
    have h1 : μ_sum (A ∩ U₂) + (ENNReal.ofReal (5 / 8 * δ) • ρ) (A ∩ U₂) ≤ lam (A ∩ U₂) := by
      calc μ_sum (A ∩ U₂) + (ENNReal.ofReal (5 / 8 * δ) • ρ) (A ∩ U₂)
          ≤ (ENNReal.ofReal (3 / 16 * δ) • ρ) (A ∩ U₂) + (ENNReal.ofReal (5 / 8 * δ) • ρ) (A ∩ U₂) :=
            add_le_add (hU2_le_cm A hA) le_rfl
        _ = (ENNReal.ofReal ((3 / 16 + 5 / 8) * δ) • ρ) (A ∩ U₂) := by
            simp only [smul_apply, smul_eq_mul]
            rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
        _ ≤ (ENNReal.ofReal (defaultCE j * δ) • ρ) (A ∩ U₂) := by
            simp only [smul_apply, smul_eq_mul]
            have hce : (3 / 16 : ℝ) + 5 / 8 ≤ defaultCE j := by
              unfold defaultCE; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 3) by positivity]
            have hmul : (3 / 16 + 5 / 8 : ℝ) * δ ≤ defaultCE j * δ := by nlinarith only [hce, hδ0]
            gcongr
        _ ≤ lam (A ∩ U₂) := hE0 (A ∩ U₂) (hA.inter hU2_meas) (inter_subset_right.trans hU2_tail)
    have h2 : (ENNReal.ofReal (5 / 8 * δ) • ρ) (A \ U₂) ≤ lam (A \ U₂) := by
      refine le_trans ?_ (hE0 (A \ U₂) (hA.diff hU2_meas) (Set.sdiff_subset.trans hAE))
      simp only [smul_apply, smul_eq_mul]
      have hce : (5 / 8 : ℝ) ≤ defaultCE j := by
        unfold defaultCE; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 3) by positivity]
      have hmul : (5 / 8 : ℝ) * δ ≤ defaultCE j * δ := by nlinarith only [hce, hδ0]
      gcongr
    rw [← add_assoc]
    exact add_le_add h1 h2

/-- Stage-`j` cell extraction theorem (`int:cont-spin`, Step 2). -/
theorem spinCellExtract_exists {a T_log κ : ℝ} (ha : 2 ≤ a) (hT : 1 ≤ T_log)
    (hκ0 : 0 < κ) (j : ℕ)
    (lam : Measure ↥(staircaseR T_log))
    (hlam_fin : lam (Subtype.val ⁻¹' (Icc 0 (spinShellR T_log (j + 2)) ×ˢ
      Icc 0 (spinShellR T_log (j + 2)))) < ∞)
    (hshell0 : ∀ A : Set ↥(staircaseR T_log), MeasurableSet A →
      A ⊆ Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1)) \
        Iio (spinShellR T_log j) ×ˢ Iio (spinShellR T_log j)) →
      (ENNReal.ofReal ((5 / 8 : ℝ) * (κ * spinDelta a)) • (rhoStairR a T_log).comap Subtype.val) A ≤
        lam A)
    (hE0 : ∀ A : Set ↥(staircaseR T_log), MeasurableSet A →
      A ⊆ (Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1))))ᶜ →
      (ENNReal.ofReal (defaultCE j * (κ * spinDelta a)) • (rhoStairR a T_log).comap Subtype.val) A ≤ lam A)
    (hM_avail : ∀ pq ∈ spinShellCells T_log j,
      1 ≤ ((ENNReal.ofReal ((1 / 16 : ℝ) * (κ * spinDelta a)) •
        (rhoStairR a T_log).comap (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ))
        (Subtype.val ⁻¹' spinCell (spinShellH T_log (j + 1)) (pq.1 + 1, pq.2 + 1))).toReal) :
    Nonempty (SpinCellExtractData T_log j lam ((rhoStairR a T_log).comap Subtype.val) (κ * spinDelta a)) := by
  classical
  have ha0 : 0 < a := by linarith only [ha]
  have hT0 : 0 < T_log := by linarith only [hT]
  set δ : ℝ := κ * spinDelta a
  have hδ0 : 0 < δ := mul_pos hκ0 (spinDelta_pos ha0)
  set ρ : Measure ↥(staircaseR T_log) := (rhoStairR a T_log).comap Subtype.val
  let cm : ℝ → Measure ↥(staircaseR T_log) := fun b => ENNReal.ofReal (b * δ) • ρ
  set h := spinShellH T_log (j + 1)
  have hh0 : 0 < h := spinShellH_pos hT0 (j + 1)
  set m0 := spinShellM0 T_log j
  have hm01 : 1 ≤ m0 := spinShellM0_pos hT j
  let Xcell : (ℕ × ℕ) → Set ↥(staircaseR T_log) := fun pq => Subtype.val ⁻¹' spinCell h pq
  let Xclosed : (ℕ × ℕ) → Set ↥(staircaseR T_log) := fun pq => Subtype.val ⁻¹' spinClosedCell h pq
  have hXcell_meas : ∀ pq, MeasurableSet (Xcell pq) :=
    fun pq => (measurableSet_spinCell h pq).preimage measurable_subtype_coe
  have hXclosed_meas : ∀ pq, MeasurableSet (Xclosed pq) :=
    fun pq => (measurableSet_spinClosedCell h pq).preimage measurable_subtype_coe
  let Xshell : ℕ → Set ↥(staircaseR T_log) := fun k =>
    Subtype.val ⁻¹' (Iio (spinShellR T_log (k + 1)) ×ˢ Iio (spinShellR T_log (k + 1)) \
      Iio (spinShellR T_log k) ×ˢ Iio (spinShellR T_log k))
  let Xtail : Set ↥(staircaseR T_log) :=
    (Subtype.val ⁻¹' (Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1))))ᶜ
  have hXcell_shell : ∀ pq ∈ spinShellCells T_log j, Xcell pq ⊆ Xshell j := by
    intro pq hpq x hx
    exact (staircaseR_inter_shell_eq_biUnion hT j ▸ Set.mem_iUnion₂.mpr ⟨pq, hpq, hx⟩ :
      x.1 ∈ staircaseR T_log ∩ _).2
  have hXclosed_box : ∀ pq ∈ spinShellCells T_log j,
      Xclosed pq ⊆ Subtype.val ⁻¹' (Icc 0 (spinShellR T_log (j + 2)) ×ˢ
        Icc 0 (spinShellR T_log (j + 2))) := by
    intro pq hpq x hx
    have hmax := (mem_spinShellCells_iff.mp hpq).1
    have hstep2 := spinShellR_step_twice_le hT j
    have hp1_le : ((pq.1 : ℝ) + 2) * h ≤ spinShellR T_log (j + 2) := by
      have : (pq.1 : ℝ) ≤ m0 := by exact_mod_cast le_trans (le_max_left _ _) hmax.le
      exact (mul_le_mul_of_nonneg_right (by linarith) hh0.le).trans hstep2
    have hq1_le : ((pq.2 : ℝ) + 2) * h ≤ spinShellR T_log (j + 2) := by
      have : (pq.2 : ℝ) ≤ m0 := by exact_mod_cast le_trans (le_max_right _ _) hmax.le
      exact (mul_le_mul_of_nonneg_right (by linarith) hh0.le).trans hstep2
    exact ⟨⟨(by positivity : (0 : ℝ) ≤ (pq.1 : ℝ) * h).trans hx.1.1, hx.1.2.trans hp1_le⟩,
      ⟨(by positivity : (0 : ℝ) ≤ (pq.2 : ℝ) * h).trans hx.2.1, hx.2.2.trans hq1_le⟩⟩
  have hlam_cell_fin : ∀ pq ∈ spinShellCells T_log j, IsFiniteMeasure (lam.restrict (Xcell pq)) := by
    intro pq hpq
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    have hsub : Xcell pq ⊆ Xclosed pq := fun x hx =>
      ⟨⟨hx.1.1, hx.1.2.le.trans (by linarith)⟩, ⟨hx.2.1, hx.2.2.le.trans (by linarith)⟩⟩
    exact lt_of_le_of_lt (measure_mono (hsub.trans (hXclosed_box pq hpq))) hlam_fin
  have hbor_le : ∀ pq ∈ spinShellCells T_log j,
      (cm ((spinBorrowCount T_log j pq : ℝ) / 16)).restrict (Xcell pq) ≤ lam.restrict (Xcell pq) := by
    intro pq hpq
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    have hcm_mono : cm ((spinBorrowCount T_log j pq : ℝ) / 16) ≤ cm (5 / 8) := by
      refine Measure.le_iff'.2 fun B => ?_
      simp only [cm, smul_apply, smul_eq_mul]
      have hb : (spinBorrowCount T_log j pq : ℝ) / 16 ≤ 5 / 8 := by
        have := spinBorrowCount_le_two T_log j pq
        have : (spinBorrowCount T_log j pq : ℝ) ≤ 2 := by exact_mod_cast this
        linarith
      gcongr
    exact (hcm_mono (A ∩ Xcell pq)).trans (hshell0 _ (hA.inter (hXcell_meas pq))
      (inter_subset_right.trans (hXcell_shell pq hpq)))
  have hex_κ : ∀ pq ∈ spinShellCells T_log j,
      ∃ κpq : Measure ↥(staircaseR T_log),
        lam.restrict (Xcell pq) = (cm ((spinBorrowCount T_log j pq : ℝ) / 16)).restrict (Xcell pq) + κpq ∧
        κpq (Xcell pq)ᶜ = 0 ∧
        (cm (1 / 16)).restrict (Xcell pq) ≤ κpq := by
    intro pq hpq
    have := hlam_cell_fin pq hpq
    obtain ⟨κpq, hκeq⟩ := exists_add_of_measure_le (hbor_le pq hpq)
    have hκ_null : κpq (Xcell pq)ᶜ = 0 := by
      have h0 : (lam.restrict (Xcell pq)) (Xcell pq)ᶜ = 0 := by
        rw [Measure.restrict_apply (hXcell_meas pq).compl, Set.compl_inter_self, measure_empty]
      rw [hκeq, add_apply, _root_.add_eq_zero] at h0
      exact h0.2
    have hfloor_sub : (cm (1 / 16)).restrict (Xcell pq) ≤ κpq := by
      have hadd : (cm (1 / 16)).restrict (Xcell pq) +
            (cm ((spinBorrowCount T_log j pq : ℝ) / 16)).restrict (Xcell pq) ≤
          κpq + (cm ((spinBorrowCount T_log j pq : ℝ) / 16)).restrict (Xcell pq) := by
        rw [add_comm κpq _, add_comm ((cm (1 / 16)).restrict _), ← hκeq]
        refine Measure.le_iff.2 fun A hA => ?_
        rw [add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA,
          Measure.restrict_apply hA]
        have hsum_coef : cm ((spinBorrowCount T_log j pq : ℝ) / 16) (A ∩ Xcell pq) +
            cm (1 / 16) (A ∩ Xcell pq) ≤ cm (5 / 8) (A ∩ Xcell pq) := by
          simp only [cm, smul_apply, smul_eq_mul, ← add_mul]
          have hb : (spinBorrowCount T_log j pq : ℝ) / 16 + 1 / 16 ≤ 5 / 8 := by
            have := spinBorrowCount_le_two T_log j pq
            have : (spinBorrowCount T_log j pq : ℝ) ≤ 2 := by exact_mod_cast this
            linarith
          have hcoef_le : ENNReal.ofReal ((spinBorrowCount T_log j pq : ℝ) / 16 * δ) +
              ENNReal.ofReal (1 / 16 * δ) ≤ ENNReal.ofReal (5 / 8 * δ) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by nlinarith only [hb, hδ0])
          gcongr
        exact hsum_coef.trans (hshell0 _ (hA.inter (hXcell_meas pq))
          (inter_subset_right.trans (hXcell_shell pq hpq)))
      have : IsFiniteMeasure ((cm ((spinBorrowCount T_log j pq : ℝ) / 16)).restrict (Xcell pq)) :=
        ⟨lt_of_le_of_lt (hbor_le pq hpq _) (measure_lt_top _ _)⟩
      exact measure_le_of_add_le_add_right hadd
    exact ⟨κpq, hκeq, hκ_null, hfloor_sub⟩
  choose κpq hκeq hκ_null hκ_floor using fun pq (hpq : pq ∈ spinShellCells T_log j) => hex_κ pq hpq
  let κfn : (ℕ × ℕ) → Measure ↥(staircaseR T_log) := fun pq =>
    if hpq : pq ∈ spinShellCells T_log j then κpq pq hpq else 0
  have hbox_fin : ∀ b : ℝ, ∀ pq' : ℕ × ℕ,
      (pq'.1 ≤ m0 + 1 ∧ pq'.2 ≤ m0 + 1) → IsFiniteMeasure ((cm b).restrict (Xcell pq')) := by
    intro b pq' hpq'
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    have hsub : Xcell pq' ⊆ Subtype.val ⁻¹' (Icc 0 (spinShellR T_log (j + 2)) ×ˢ
        Icc 0 (spinShellR T_log (j + 2))) := by
      intro x hx
      have hstep2 := spinShellR_step_twice_le hT j
      have hp1 : ((pq'.1 : ℝ) + 1) * h ≤ spinShellR T_log (j + 2) := by
        have : (pq'.1 : ℝ) ≤ m0 + 1 := by exact_mod_cast hpq'.1
        exact (mul_le_mul_of_nonneg_right (by linarith) hh0.le).trans hstep2
      have hq1 : ((pq'.2 : ℝ) + 1) * h ≤ spinShellR T_log (j + 2) := by
        have : (pq'.2 : ℝ) ≤ m0 + 1 := by exact_mod_cast hpq'.2
        exact (mul_le_mul_of_nonneg_right (by linarith) hh0.le).trans hstep2
      exact ⟨⟨(by positivity : (0 : ℝ) ≤ (pq'.1 : ℝ) * h).trans hx.1.1, hx.1.2.le.trans hp1⟩,
        ⟨(by positivity : (0 : ℝ) ≤ (pq'.2 : ℝ) * h).trans hx.2.1, hx.2.2.le.trans hq1⟩⟩
    have hc : IsClosed (staircaseR T_log) := isClosed_staircaseR hT0
    have hemb : MeasurableEmbedding (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) :=
      MeasurableEmbedding.subtype_coe hc.measurableSet
    calc cm b (Xcell pq')
        ≤ cm b (Subtype.val ⁻¹' (Icc 0 (spinShellR T_log (j + 2)) ×ˢ
            Icc 0 (spinShellR T_log (j + 2)))) := measure_mono hsub
      _ = ENNReal.ofReal (b * δ) * rhoStairR a T_log
            (Subtype.val '' (Subtype.val ⁻¹' (Icc 0 (spinShellR T_log (j + 2)) ×ˢ
              Icc 0 (spinShellR T_log (j + 2))) : Set ↥(staircaseR T_log))) := by
          simp only [cm, ρ, smul_apply, smul_eq_mul, hemb.comap_apply]
      _ ≤ ENNReal.ofReal (b * δ) * rhoStairR a T_log
            (Icc 0 (spinShellR T_log (j + 2)) ×ˢ Icc 0 (spinShellR T_log (j + 2))) := by
          gcongr; exact Set.image_preimage_subset Subtype.val _
      _ < ∞ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          unfold rhoStairR
          have hW : Continuous (spinW18 a) := by unfold spinW18; fun_prop
          set Bbox : Set (ℝ × ℝ) :=
            Icc 0 (spinShellR T_log (j + 2)) ×ˢ Icc 0 (spinShellR T_log (j + 2))
          have hB_compact : IsCompact Bbox := isCompact_Icc.prod isCompact_Icc
          have hB_ne : Bbox.Nonempty := ⟨(0, 0),
            ⟨le_rfl, (spinShellR_strictMono hT).monotone (Nat.zero_le _) |>.trans' (by
              rw [spinShellR_zero]; exact mul_nonneg (Nat.cast_nonneg _) (spinH0_pos hT0).le)⟩,
            ⟨le_rfl, (spinShellR_strictMono hT).monotone (Nat.zero_le _) |>.trans' (by
              rw [spinShellR_zero]; exact mul_nonneg (Nat.cast_nonneg _) (spinH0_pos hT0).le)⟩⟩
          obtain ⟨r_max, _, hr_max⟩ := hB_compact.exists_isMaxOn hB_ne hW.continuousOn
          rw [withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc)]
          have hle : ∫⁻ x in Bbox, ENNReal.ofReal (spinW18 a x) ∂(volume.restrict (staircaseR T_log)) ≤
              ENNReal.ofReal (spinW18 a r_max) * volume Bbox := by
            calc ∫⁻ x in Bbox, ENNReal.ofReal (spinW18 a x) ∂(volume.restrict (staircaseR T_log))
                ≤ ∫⁻ _x in Bbox, ENNReal.ofReal (spinW18 a r_max)
                    ∂(volume.restrict (staircaseR T_log)) :=
                  setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc)
                    (fun x hx => ENNReal.ofReal_le_ofReal (hr_max hx))
              _ = ENNReal.ofReal (spinW18 a r_max) *
                    (volume.restrict (staircaseR T_log)) Bbox := by
                  rw [setLIntegral_const]
              _ ≤ ENNReal.ofReal (spinW18 a r_max) * volume Bbox := by
                  gcongr; exact Measure.restrict_le_self
          exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            hB_compact.measure_lt_top)
  let baseFn : (ℕ × ℕ) → Measure ↥(staircaseR T_log) := fun pq =>
    κfn pq + (cm (1 / 16)).restrict (Xcell (pq.1 + 1, pq.2)) +
      (cm (1 / 16)).restrict (Xcell (pq.1, pq.2 + 1)) +
      (cm (1 / 16)).restrict (Xcell (pq.1 + 1, pq.2 + 1))
  have hbase_fin : ∀ pq ∈ spinShellCells T_log j, IsFiniteMeasure (baseFn pq) := by
    intro pq hpq
    have hmax := (mem_spinShellCells_iff.mp hpq).1
    have hp_le : pq.1 ≤ m0 := le_trans (le_max_left _ _) hmax.le
    have hq_le : pq.2 ≤ m0 := le_trans (le_max_right _ _) hmax.le
    have hκ_fin : IsFiniteMeasure (κfn pq) := by
      simp only [κfn, hpq, ↓reduceDIte]
      have := hlam_cell_fin pq hpq
      refine ⟨lt_of_le_of_lt ?_ (@measure_lt_top _ _ _ this univ)⟩
      calc (κpq pq hpq) univ
          ≤ ((cm ((spinBorrowCount T_log j pq : ℝ) / 16)).restrict (Xcell pq) + κpq pq hpq) univ := by
            rw [add_apply]; exact le_add_self
        _ = (lam.restrict (Xcell pq)) univ := by rw [← hκeq pq hpq]
    have h1 := hbox_fin (1 / 16) (pq.1 + 1, pq.2) ⟨by omega, by omega⟩
    have h2 := hbox_fin (1 / 16) (pq.1, pq.2 + 1) ⟨by omega, by omega⟩
    have h3 := hbox_fin (1 / 16) (pq.1 + 1, pq.2 + 1) ⟨by omega, by omega⟩
    refine ⟨?_⟩
    dsimp [baseFn]; simp only [add_apply]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨@measure_lt_top _ _ _ hκ_fin _, @measure_lt_top _ _ _ h1 _⟩,
      @measure_lt_top _ _ _ h2 _⟩, @measure_lt_top _ _ _ h3 _⟩
  let N_tot : (ℕ × ℕ) → ℕ := fun pq => Nat.floor ((baseFn pq).real univ) + 1
  let m_avail : (ℕ × ℕ) → ℝ := fun pq => ((cm (1 / 16)).restrict (Xcell (pq.1 + 1, pq.2 + 1))).real univ
  let alpha : (ℕ × ℕ) → ℝ := fun pq => ((N_tot pq : ℝ) - (baseFn pq).real univ) / m_avail pq
  have halpha_mem : ∀ pq ∈ spinShellCells T_log j, 0 < alpha pq ∧ alpha pq ≤ 1 := by
    intro pq hpq
    have hm1 : 1 ≤ m_avail pq := by
      dsimp [m_avail]; rw [measureReal_def, Measure.restrict_apply_univ]
      exact hM_avail pq hpq
    have hdiff_pos : 0 < (N_tot pq : ℝ) - (baseFn pq).real univ := by
      dsimp [N_tot]
      have hlt : (baseFn pq).real univ < (Nat.floor ((baseFn pq).real univ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      push_cast; linarith
    have hdiff_le : (N_tot pq : ℝ) - (baseFn pq).real univ ≤ 1 := by
      dsimp [N_tot]
      have hle : (Nat.floor ((baseFn pq).real univ) : ℝ) ≤ (baseFn pq).real univ :=
        Nat.floor_le measureReal_nonneg
      push_cast; linarith
    exact ⟨div_pos hdiff_pos (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  let μ_cell : (ℕ × ℕ) → Measure ↥(staircaseR T_log) := fun pq =>
    baseFn pq + ENNReal.ofReal (alpha pq) • ((cm (1 / 16)).restrict (Xcell (pq.1 + 1, pq.2 + 1)))
  have hμ_fin : ∀ pq ∈ spinShellCells T_log j, IsFiniteMeasure (μ_cell pq) := by
    intro pq hpq
    have hb := hbase_fin pq hpq
    have hmax := (mem_spinShellCells_iff.mp hpq).1
    have hp_le : pq.1 ≤ m0 := le_trans (le_max_left _ _) hmax.le
    have hq_le : pq.2 ≤ m0 := le_trans (le_max_right _ _) hmax.le
    have h3 := hbox_fin (1 / 16) (pq.1 + 1, pq.2 + 1) ⟨by omega, by omega⟩
    refine ⟨?_⟩
    dsimp [μ_cell]; rw [add_apply, smul_apply]
    exact ENNReal.add_lt_top.mpr ⟨@measure_lt_top _ _ _ hb _,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (@measure_lt_top _ _ _ h3 _)⟩
  -- Precompute pairwise disjointness and evaluation on cells / outer cells / complement
  let μ_sum : Measure ↥(staircaseR T_log) := ∑ pq ∈ spinShellCells T_log j, μ_cell pq
  let U₁ : Set ↥(staircaseR T_log) := ⋃ pq ∈ spinShellCells T_log j, Xcell pq
  let U₂ : Set ↥(staircaseR T_log) := ⋃ pq' ∈ spinShellOuterCells T_log j, Xcell pq'
  have hU1_meas : MeasurableSet U₁ := MeasurableSet.biUnion (Finset.countable_toSet _) fun pq _ => hXcell_meas pq
  have hU2_meas : MeasurableSet U₂ := MeasurableSet.biUnion (Finset.countable_toSet _) fun pq _ => hXcell_meas pq
  have hdisj : ∀ ab cd : ℕ × ℕ, ab ≠ cd → Xcell ab ∩ Xcell cd = ∅ := by
    intro ab cd hne
    ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact (spinCell_pairwiseDisjoint hh0 (mem_univ ab) (mem_univ cd) hne).le_bot ⟨h1, h2⟩
  have hdisj_cells : Set.PairwiseDisjoint (spinShellCells T_log j : Set (ℕ × ℕ)) Xcell := by
    intro ab _ cd _ hne; exact Disjoint.symm (Set.disjoint_iff_inter_eq_empty.mpr (hdisj cd ab hne.symm))
  have hdisj_outer : Set.PairwiseDisjoint (spinShellOuterCells T_log j : Set (ℕ × ℕ)) Xcell := by
    intro ab _ cd _ hne; exact Disjoint.symm (Set.disjoint_iff_inter_eq_empty.mpr (hdisj cd ab hne.symm))
  have hcell_eval : ∀ pq' : ℕ × ℕ, ∀ A : Set ↥(staircaseR T_log), MeasurableSet A →
      A ⊆ Xcell pq' →
      μ_sum A =
        (if hpq' : pq' ∈ spinShellCells T_log j then κpq pq' hpq' A else 0) +
        ∑ pq ∈ spinShellCells T_log j,
          ((if (pq.1 + 1, pq.2) = pq' then cm (1 / 16) A else 0) +
           (if (pq.1, pq.2 + 1) = pq' then cm (1 / 16) A else 0) +
           (if (pq.1 + 1, pq.2 + 1) = pq' then
              ENNReal.ofReal (1 + alpha pq) * cm (1 / 16) A else 0)) := by
    intro pq' A hAm hA_sub
    dsimp [μ_sum]
    rw [finset_sum_measure_apply]
    have hrest_eq : ∀ ab : ℕ × ℕ,
        (cm (1 / 16)).restrict (Xcell ab) A = if ab = pq' then cm (1 / 16) A else 0 := by
      intro ab
      rw [Measure.restrict_apply hAm]
      split_ifs with h
      · rw [h, inter_eq_left.mpr hA_sub]
      · have : A ∩ Xcell ab = ∅ :=
          subset_empty_iff.mp ((inter_subset_inter_left _ hA_sub).trans (hdisj pq' ab (Ne.symm h)).subset)
        rw [this, measure_empty]
    have hterm : ∀ pq ∈ spinShellCells T_log j,
        μ_cell pq A =
          (if pq = pq' then κfn pq A else 0) +
          ((if (pq.1 + 1, pq.2) = pq' then cm (1 / 16) A else 0) +
           (if (pq.1, pq.2 + 1) = pq' then cm (1 / 16) A else 0) +
           (if (pq.1 + 1, pq.2 + 1) = pq' then
              ENNReal.ofReal (1 + alpha pq) * cm (1 / 16) A else 0)) := by
      intro pq hpq
      have hκ_part : κfn pq A = if pq = pq' then κfn pq A else 0 := by
        split_ifs with h
        · rfl
        · have h0 : κfn pq (Xcell pq)ᶜ = 0 := by simp only [κfn, hpq, ↓reduceDIte]; exact hκ_null pq hpq
          have hAcompl : A ⊆ (Xcell pq)ᶜ := fun x hx hxp => by
            have : x ∈ Xcell pq' ∩ Xcell pq := ⟨hA_sub hx, hxp⟩
            rw [hdisj pq' pq (Ne.symm h)] at this
            exact this
          exact measure_mono_null hAcompl h0
      dsimp [μ_cell, baseFn]
      simp only [add_apply, smul_apply, smul_eq_mul, hrest_eq]
      conv_lhs => rw [hκ_part]
      by_cases hd : (pq.1 + 1, pq.2 + 1) = pq'
      · simp only [hd, ↓reduceIte]
        have ha0 := (halpha_mem pq hpq).1.le
        have hsum1 : (cm (1 / 16)) A + ENNReal.ofReal (alpha pq) * (cm (1 / 16)) A =
            ENNReal.ofReal (1 + alpha pq) * (cm (1 / 16)) A := by
          conv_lhs => arg 1; rw [← one_mul ((cm (1 / 16)) A), ← ENNReal.ofReal_one]
          rw [← add_mul, ← ENNReal.ofReal_add zero_le_one ha0]
        simp only [add_assoc]
        rw [hsum1]
      · simp only [hd, ↓reduceIte, mul_zero, add_zero, add_assoc]
    have hκ_sum : ∑ pq ∈ spinShellCells T_log j, (if pq = pq' then κfn pq A else 0) =
        if hpq' : pq' ∈ spinShellCells T_log j then κpq pq' hpq' A else 0 := by
      by_cases hpq' : pq' ∈ spinShellCells T_log j
      · simp only [hpq', ↓reduceDIte]
        rw [Finset.sum_eq_single pq'
          (fun pq _ hne => ite_eq_right_iff.mpr fun h => absurd h hne) (fun h => absurd hpq' h)]
        simp only [↓reduceIte, κfn, hpq', ↓reduceDIte]
      · simp only [hpq', ↓reduceDIte]
        refine Finset.sum_eq_zero fun pq hpq => ite_eq_right_iff.mpr fun h => False.elim (hpq' (h ▸ hpq))
    calc ∑ pq ∈ spinShellCells T_log j, μ_cell pq A
        = ∑ pq ∈ spinShellCells T_log j,
            ((if pq = pq' then κfn pq A else 0) +
             ((if (pq.1 + 1, pq.2) = pq' then cm (1 / 16) A else 0) +
              (if (pq.1, pq.2 + 1) = pq' then cm (1 / 16) A else 0) +
              (if (pq.1 + 1, pq.2 + 1) = pq' then
                 ENNReal.ofReal (1 + alpha pq) * cm (1 / 16) A else 0))) :=
          Finset.sum_congr rfl hterm
      _ = (∑ pq ∈ spinShellCells T_log j, (if pq = pq' then κfn pq A else 0)) +
            ∑ pq ∈ spinShellCells T_log j, _ := Finset.sum_add_distrib
      _ = _ := by rw [hκ_sum]
  have hcell_eq_lam : ∀ pq' ∈ spinShellCells T_log j, ∀ A : Set ↥(staircaseR T_log),
      MeasurableSet A → A ⊆ Xcell pq' → μ_sum A = lam A := by
    intro pq' hpq' A hAm hA_sub
    rw [hcell_eval pq' A hAm hA_sub]
    simp only [hpq', ↓reduceDIte]
    have hdiag_zero : ∀ pq ∈ spinShellCells T_log j, (pq.1 + 1, pq.2 + 1) ≠ pq' := by
      intro pq hpq heq
      have h1 := (mem_spinShellCells_iff.mp hpq).1
      have h2 := (mem_spinShellCells_iff.mp hpq').1
      have hpq1 : pq.1 + 1 = pq'.1 := (Prod.mk.inj heq).1
      have hpq2 : pq.2 + 1 = pq'.2 := (Prod.mk.inj heq).2
      have hmax_eq : max (pq.1 + 1) (pq.2 + 1) = max pq.1 pq.2 + 1 := by omega
      omega
    have hsum_bor :
        ∑ pq ∈ spinShellCells T_log j,
          ((if (pq.1 + 1, pq.2) = pq' then cm (1 / 16) A else 0) +
           (if (pq.1, pq.2 + 1) = pq' then cm (1 / 16) A else 0) +
           (if (pq.1 + 1, pq.2 + 1) = pq' then
              ENNReal.ofReal (1 + alpha pq) * cm (1 / 16) A else 0)) =
        cm ((spinBorrowCount T_log j pq' : ℝ) / 16) A := by
      have hsum_rw :
          ∑ pq ∈ spinShellCells T_log j,
            ((if (pq.1 + 1, pq.2) = pq' then cm (1 / 16) A else 0) +
             (if (pq.1, pq.2 + 1) = pq' then cm (1 / 16) A else 0) +
             (if (pq.1 + 1, pq.2 + 1) = pq' then
                ENNReal.ofReal (1 + alpha pq) * cm (1 / 16) A else 0)) =
          (∑ pq ∈ spinShellCells T_log j,
            ((if (pq.1 + 1, pq.2) = pq' then ENNReal.ofReal (1 / 16) else 0) +
             (if (pq.1, pq.2 + 1) = pq' then ENNReal.ofReal (1 / 16) else 0))) *
            (ENNReal.ofReal δ * ρ A) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun pq hpq => ?_
        rw [ite_eq_right_iff.mpr (fun h => absurd h (hdiag_zero pq hpq)), add_zero]
        have hcm16 : cm (1 / 16) A = ENNReal.ofReal (1 / 16) * (ENNReal.ofReal δ * ρ A) := by
          simp only [cm, smul_apply, smul_eq_mul,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 16), mul_assoc]
        rw [hcm16]
        split_ifs <;> ring
      rw [hsum_rw]
      have hcoef :
          ∑ pq ∈ spinShellCells T_log j,
            ((if (pq.1 + 1, pq.2) = pq' then ENNReal.ofReal (1 / 16) else 0) +
             (if (pq.1, pq.2 + 1) = pq' then ENNReal.ofReal (1 / 16) else 0)) =
          ENNReal.ofReal ((spinBorrowCount T_log j pq' : ℝ) / 16) := by
        have hb := spinBorrowCount_eq_sum T_log j pq'
        have hlin : (spinBorrowCount T_log j pq' : ℝ) / 16 =
            ∑ pq ∈ spinShellCells T_log j,
              ((if (pq.1 + 1, pq.2) = pq' then (1 / 16 : ℝ) else 0) +
               (if (pq.1, pq.2 + 1) = pq' then (1 / 16 : ℝ) else 0)) := by
          rw [hb, Finset.sum_div]
          refine Finset.sum_congr rfl fun pq _ => by split_ifs <;> ring
        rw [hlin, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        refine Finset.sum_congr rfl fun pq _ => ?_
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1 <;> split_ifs <;> simp
      rw [hcoef, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      simp only [cm, smul_apply, smul_eq_mul]
    rw [hsum_bor, add_comm]
    have hlam_res := congrFun (congrArg (fun m : Measure _ => (m : Set _ → ℝ≥0∞)) (hκeq pq' hpq')) A
    simpa only [add_apply, Measure.restrict_apply hAm, inter_eq_left.mpr hA_sub] using hlam_res.symm
  have houter_le_316 : ∀ pq' ∈ spinShellOuterCells T_log j, ∀ A : Set ↥(staircaseR T_log),
      MeasurableSet A → A ⊆ Xcell pq' → μ_sum A ≤ cm (3 / 16) A := by
    intro pq' hpq' A hAm hA_sub
    rw [hcell_eval pq' A hAm hA_sub]
    have hnot : pq' ∉ spinShellCells T_log j := by
      intro hmem
      have h1 := (mem_spinShellCells_iff.mp hmem).1
      unfold spinShellOuterCells at hpq'
      have h2 := (Finset.mem_filter.mp hpq').2
      omega
    rw [dite_eq_right_iff.mpr (fun h => absurd h hnot), zero_add]
    have hterm_le : ∀ pq ∈ spinShellCells T_log j,
        ((if (pq.1 + 1, pq.2) = pq' then cm (1 / 16) A else 0) +
         (if (pq.1, pq.2 + 1) = pq' then cm (1 / 16) A else 0) +
         (if (pq.1 + 1, pq.2 + 1) = pq' then
            ENNReal.ofReal (1 + alpha pq) * cm (1 / 16) A else 0)) ≤
        ((if (pq.1 + 1, pq.2) = pq' then (1 : ℝ≥0∞) else 0) +
         (if (pq.1, pq.2 + 1) = pq' then (1 : ℝ≥0∞) else 0) +
         (if (pq.1 + 1, pq.2 + 1) = pq' then (2 : ℝ≥0∞) else 0)) * cm (1 / 16) A := by
      intro pq hpq
      have h2a : ENNReal.ofReal (1 + alpha pq) ≤ 2 := by
        have : 1 + alpha pq ≤ 2 := by linarith [(halpha_mem pq hpq).2]
        exact (ENNReal.ofReal_le_ofReal this).trans (by simp)
      by_cases h1 : (pq.1 + 1, pq.2) = pq' <;>
        by_cases h2 : (pq.1, pq.2 + 1) = pq' <;>
        by_cases h3 : (pq.1 + 1, pq.2 + 1) = pq' <;>
        simp only [h1, h2, h3, ↓reduceIte, add_zero, zero_add, zero_mul, one_mul, add_mul]
      all_goals first | exact le_rfl | gcongr
    calc ∑ pq ∈ spinShellCells T_log j, _
        ≤ ∑ pq ∈ spinShellCells T_log j,
            ((if (pq.1 + 1, pq.2) = pq' then (1 : ℝ≥0∞) else 0) +
             (if (pq.1, pq.2 + 1) = pq' then (1 : ℝ≥0∞) else 0) +
             (if (pq.1 + 1, pq.2 + 1) = pq' then (2 : ℝ≥0∞) else 0)) * cm (1 / 16) A :=
          Finset.sum_le_sum fun pq hpq => hterm_le pq hpq
      _ = (∑ pq ∈ spinShellCells T_log j,
            ENNReal.ofReal ((if (pq.1 + 1, pq.2) = pq' then (1 : ℝ) else 0) +
              (if (pq.1, pq.2 + 1) = pq' then (1 : ℝ) else 0) +
              (if (pq.1 + 1, pq.2 + 1) = pq' then (2 : ℝ) else 0))) * cm (1 / 16) A := by
          rw [← Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun pq _ => ?_
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          · congr 1 <;> split_ifs <;> simp
          · split_ifs <;> norm_num
      _ ≤ ENNReal.ofReal 3 * cm (1 / 16) A := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
          gcongr; exact outer_borrow_count_le_three hpq'
      _ = cm (3 / 16) A := by
          simp only [cm, smul_apply, smul_eq_mul, ← mul_assoc,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
          ring_nf
  have houter_in_shell1 : ∀ pq' ∈ spinShellOuterCells T_log j, Xcell pq' ⊆ Xshell (j + 1) := by
    intro pq' hpq' x hx
    dsimp only [spinShellOuterCells] at hpq'
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hpq'
    have hmax' : max pq'.1 pq'.2 = m0 + 1 := hpq'.2
    have hstep2 := spinShellR_step_twice_le hT j
    have hrj1 := spinShellR_succ_eq_m0 hT j
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : ((pq'.1 : ℝ) + 1) * h ≤ ((m0 : ℝ) + 2) * h := by
        have h1 : (pq'.1 : ℝ) + 1 ≤ (m0 : ℝ) + 2 := by exact_mod_cast (by omega : pq'.1 + 1 ≤ m0 + 2)
        exact mul_le_mul_of_nonneg_right h1 hh0.le
      exact hx.1.2.trans_le (this.trans hstep2)
    · have : ((pq'.2 : ℝ) + 1) * h ≤ ((m0 : ℝ) + 2) * h := by
        have h1 : (pq'.2 : ℝ) + 1 ≤ (m0 : ℝ) + 2 := by exact_mod_cast (by omega : pq'.2 + 1 ≤ m0 + 2)
        exact mul_le_mul_of_nonneg_right h1 hh0.le
      exact hx.2.2.trans_le (this.trans hstep2)
    · rw [Set.mem_prod, Set.mem_Iio, Set.mem_Iio, not_and_or, not_lt, not_lt]
      rcases le_max_iff.mp hmax'.ge with hp | hq
      · left
        have hm : ((m0 + 1 : ℕ) : ℝ) * h ≤ (pq'.1 : ℝ) * h := by gcongr
        rw [Nat.cast_add, Nat.cast_one] at hm
        exact (hrj1.symm ▸ hm).trans hx.1.1
      · right
        have hm : ((m0 + 1 : ℕ) : ℝ) * h ≤ (pq'.2 : ℝ) * h := by gcongr
        rw [Nat.cast_add, Nat.cast_one] at hm
        exact (hrj1.symm ▸ hm).trans hx.2.1
  have houter_in_E : U₂ ⊆ Xtail := fun x hx => by
    obtain ⟨pq', hpq', hxp⟩ := Set.mem_iUnion₂.mp hx
    exact (houter_in_shell1 pq' hpq' hxp).2
  have hmu_zero_off : ∀ A : Set ↥(staircaseR T_log), MeasurableSet A →
      Disjoint A U₁ → Disjoint A U₂ → μ_sum A = 0 := by
    intro A hAm hAU1 hAU2
    dsimp [μ_sum]
    rw [finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun pq hpq => ?_
    have h_in_outer : ∀ ab : ℕ × ℕ,
        (ab = (pq.1 + 1, pq.2) ∨ ab = (pq.1, pq.2 + 1) ∨ ab = (pq.1 + 1, pq.2 + 1)) →
        ab ∈ spinShellCells T_log j ∨ ab ∈ spinShellOuterCells T_log j := by
      intro ab hab
      have hmax := (mem_spinShellCells_iff.mp hpq).1
      have hab_sub : spinCell h ab ⊆ staircaseR T_log := by
        rcases hab with rfl | rfl | rfl
        · exact spinCell_succ_subset_staircaseR hT0 (mem_spinShellCells_iff.mp hpq).2 hh0 1 0
        · exact spinCell_succ_subset_staircaseR hT0 (mem_spinShellCells_iff.mp hpq).2 hh0 0 1
        · exact spinCell_succ_subset_staircaseR hT0 (mem_spinShellCells_iff.mp hpq).2 hh0 1 1
      have hab_max : max ab.1 ab.2 = m0 ∨ max ab.1 ab.2 = m0 + 1 := by
        rcases hab with rfl | rfl | rfl <;> omega
      rcases hab_max with hm | hm
      · exact Or.inl (mem_spinShellCells_iff.mpr ⟨hm, hab_sub⟩)
      · right
        unfold spinShellOuterCells
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.zero_le, true_and]
        exact ⟨⟨le_trans (le_max_left _ _) hm.le, le_trans (le_max_right _ _) hm.le⟩, hm⟩
    have hdisj_sub : ∀ ab : ℕ × ℕ,
        ab ∈ spinShellCells T_log j ∨ ab ∈ spinShellOuterCells T_log j → A ∩ Xcell ab = ∅ := by
      rintro ab (hab | hab)
      · exact Set.disjoint_iff_inter_eq_empty.mp
          (hAU1.mono_right (Set.subset_iUnion₂ (s := fun ab _ => Xcell ab) ab hab))
      · exact Set.disjoint_iff_inter_eq_empty.mp
          (hAU2.mono_right (Set.subset_iUnion₂ (s := fun ab _ => Xcell ab) ab hab))
    have hκ0 : κfn pq A = 0 := by
      have : A ⊆ (Xcell pq)ᶜ := fun x hx hxp => by
        have he := hdisj_sub pq (Or.inl hpq)
        have : x ∈ A ∩ Xcell pq := ⟨hx, hxp⟩
        rw [he] at this; exact this
      simp only [κfn, hpq, ↓reduceDIte]
      exact measure_mono_null this (hκ_null pq hpq)
    have hcm0 : ∀ ab : ℕ × ℕ,
        (ab = (pq.1 + 1, pq.2) ∨ ab = (pq.1, pq.2 + 1) ∨ ab = (pq.1 + 1, pq.2 + 1)) →
        (cm (1 / 16)).restrict (Xcell ab) A = 0 := fun ab hab => by
      rw [Measure.restrict_apply hAm, hdisj_sub ab (h_in_outer ab hab), measure_empty]
    dsimp [μ_cell, baseFn]
    simp only [add_apply, smul_apply, smul_eq_mul, hκ0,
      hcm0 (pq.1 + 1, pq.2) (Or.inl rfl),
      hcm0 (pq.1, pq.2 + 1) (Or.inr (Or.inl rfl)),
      hcm0 (pq.1 + 1, pq.2 + 1) (Or.inr (Or.inr rfl)), add_zero, mul_zero]
  have hU1_eq_lam : ∀ A : Set ↥(staircaseR T_log), MeasurableSet A →
      μ_sum (A ∩ U₁) = lam (A ∩ U₁) := by
    intro A hAm
    have hU : A ∩ U₁ = ⋃ pq ∈ spinShellCells T_log j, A ∩ Xcell pq := by
      dsimp [U₁]; rw [Set.inter_iUnion₂]
    have hdisjA : Set.PairwiseDisjoint (spinShellCells T_log j : Set (ℕ × ℕ)) (fun pq => A ∩ Xcell pq) :=
      fun ab hab cd hcd hne => (hdisj_cells hab hcd hne).mono inter_subset_right inter_subset_right
    rw [hU, measure_biUnion_finset hdisjA (fun pq _ => hAm.inter (hXcell_meas pq)),
      measure_biUnion_finset hdisjA (fun pq _ => hAm.inter (hXcell_meas pq))]
    refine Finset.sum_congr rfl fun pq hpq =>
      hcell_eq_lam pq hpq (A ∩ Xcell pq) (hAm.inter (hXcell_meas pq)) inter_subset_right
  have hU2_le_cm : ∀ A : Set ↥(staircaseR T_log), MeasurableSet A →
      μ_sum (A ∩ U₂) ≤ cm (3 / 16) (A ∩ U₂) := by
    intro A hAm
    have hU : A ∩ U₂ = ⋃ pq' ∈ spinShellOuterCells T_log j, A ∩ Xcell pq' := by
      dsimp [U₂]; rw [Set.inter_iUnion₂]
    have hdisjA : Set.PairwiseDisjoint (spinShellOuterCells T_log j : Set (ℕ × ℕ)) (fun pq' => A ∩ Xcell pq') :=
      fun ab hab cd hcd hne => (hdisj_outer hab hcd hne).mono inter_subset_right inter_subset_right
    rw [hU, measure_biUnion_finset hdisjA (fun pq' _ => hAm.inter (hXcell_meas pq')),
      measure_biUnion_finset hdisjA (fun pq' _ => hAm.inter (hXcell_meas pq'))]
    exact Finset.sum_le_sum fun pq' hpq' =>
      houter_le_316 pq' hpq' (A ∩ Xcell pq') (hAm.inter (hXcell_meas pq')) inter_subset_right
  have hU1_U2_disj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨pq, hpq, hxp1⟩ := Set.mem_iUnion₂.mp hx1
    obtain ⟨pq', hpq', hxp2⟩ := Set.mem_iUnion₂.mp hx2
    have hne : pq ≠ pq' := by
      intro h; subst h
      have h1 := (mem_spinShellCells_iff.mp hpq).1
      unfold spinShellOuterCells at hpq'
      have h2 := (Finset.mem_filter.mp hpq').2
      omega
    have he := hdisj pq pq' hne
    have : x ∈ Xcell pq ∩ Xcell pq' := ⟨hxp1, hxp2⟩
    rw [he] at this; exact this
  have htail := spinCellExtract_tail_props hT hδ0 j lam μ_sum ρ U₁ U₂ hU1_meas hU2_meas
    hU1_U2_disj hU1_eq_lam hU2_le_cm
    (fun x hx => by obtain ⟨pq, hpq, hxp⟩ := Set.mem_iUnion₂.mp hx; exact hXcell_shell pq hpq hxp)
    (fun x hx => by obtain ⟨pq', hpq', hxp⟩ := Set.mem_iUnion₂.mp hx; exact houter_in_shell1 pq' hpq' hxp)
    (fun A hAs x hx => by
      have hmem : x.1 ∈ staircaseR T_log ∩
          (Iio (spinShellR T_log (j + 1)) ×ˢ Iio (spinShellR T_log (j + 1)) \
           Iio (spinShellR T_log j) ×ˢ Iio (spinShellR T_log j)) := ⟨x.2, hAs hx⟩
      rw [staircaseR_inter_shell_eq_biUnion hT j] at hmem
      obtain ⟨pq, hpq, hxp⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.mem_iUnion₂.mpr ⟨pq, hpq, hxp⟩)
    hmu_zero_off hE0
  -- 1. hmass
  refine ⟨μ_cell, N_tot, fun _ _ => Nat.succ_pos _, fun pq hpq => ?_, ?_, hμ_fin, ?_,
    htail.1, htail.2.1, htail.2.2.1, htail.2.2.2⟩
  · have hm1 : 1 ≤ m_avail pq := by
      dsimp [m_avail]; rw [measureReal_def, Measure.restrict_apply_univ]
      exact hM_avail pq hpq
    have ha_pos := (halpha_mem pq hpq).1
    have hμf := hμ_fin pq hpq
    have hbf := hbase_fin pq hpq
    have hmax := (mem_spinShellCells_iff.mp hpq).1
    have hp_le : pq.1 ≤ m0 := le_trans (le_max_left _ _) hmax.le
    have hq_le : pq.2 ≤ m0 := le_trans (le_max_right _ _) hmax.le
    have h3f := hbox_fin (1 / 16) (pq.1 + 1, pq.2 + 1) ⟨by omega, by omega⟩
    rw [← ENNReal.ofReal_toReal (@measure_ne_top _ _ _ hμf univ),
      ← ENNReal.ofReal_natCast (N_tot pq)]
    congr 1
    dsimp [μ_cell]
    rw [add_apply, smul_apply, smul_eq_mul,
      ENNReal.toReal_add (@measure_ne_top _ _ _ hbf univ)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (@measure_ne_top _ _ _ h3f univ)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ha_pos.le]
    simp only [alpha, m_avail, measureReal_def]
    have hm_ne : ((cm (1 / 16)).restrict (Xcell (pq.1 + 1, pq.2 + 1)) univ).toReal ≠ 0 := by
      rw [← measureReal_def]; linarith
    rw [div_mul_cancel₀ _ hm_ne]
    ring
  -- 2. hsupp
  · intro pq hpq
    have hsub0 : Xcell pq ⊆ Xclosed pq := fun x hx =>
      ⟨⟨hx.1.1, hx.1.2.le.trans (by linarith)⟩, ⟨hx.2.1, hx.2.2.le.trans (by linarith)⟩⟩
    have hsub1 : Xcell (pq.1 + 1, pq.2) ⊆ Xclosed pq := fun x hx => by
      dsimp only [Xcell, spinCell] at hx; push_cast at hx
      exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨hx.2.1, hx.2.2.le.trans (by linarith)⟩⟩
    have hsub2 : Xcell (pq.1, pq.2 + 1) ⊆ Xclosed pq := fun x hx => by
      dsimp only [Xcell, spinCell] at hx; push_cast at hx
      exact ⟨⟨hx.1.1, hx.1.2.le.trans (by linarith)⟩, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
    have hsub3 : Xcell (pq.1 + 1, pq.2 + 1) ⊆ Xclosed pq := fun x hx => by
      dsimp only [Xcell, spinCell] at hx; push_cast at hx
      exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
    have hn0 : κfn pq (Xclosed pq)ᶜ = 0 := by
      simp only [κfn, hpq, ↓reduceDIte]
      exact measure_mono_null (compl_subset_compl.mpr hsub0) (hκ_null pq hpq)
    have hnr : ∀ (S : Set ↥(staircaseR T_log)) (_ : MeasurableSet S) (hSs : S ⊆ Xclosed pq),
        (cm (1 / 16)).restrict S (Xclosed pq)ᶜ = 0 := fun S _ hSs => by
      rw [Measure.restrict_apply (hXclosed_meas pq).compl]
      have : (Xclosed pq)ᶜ ∩ S = ∅ := by
        ext x; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun hx1 hx2 => hx1 (hSs hx2)
      rw [this, measure_empty]
    change (baseFn pq + ENNReal.ofReal (alpha pq) • (cm (1 / 16)).restrict (Xcell (pq.1 + 1, pq.2 + 1)))
        (Xclosed pq)ᶜ = 0
    rw [add_apply, smul_apply, smul_eq_mul]
    change (κfn pq + (cm (1 / 16)).restrict (Xcell (pq.1 + 1, pq.2)) +
        (cm (1 / 16)).restrict (Xcell (pq.1, pq.2 + 1)) +
        (cm (1 / 16)).restrict (Xcell (pq.1 + 1, pq.2 + 1))) (Xclosed pq)ᶜ + _ = 0
    simp only [add_apply, hn0, hnr _ (hXcell_meas _) hsub1, hnr _ (hXcell_meas _) hsub2,
      hnr _ (hXcell_meas _) hsub3, add_zero, mul_zero]
  -- 3. hfloor
  · intro pq hpq
    set U := Xcell pq ∪ Xcell (pq.1 + 1, pq.2) ∪ Xcell (pq.1, pq.2 + 1) ∪ Xcell (pq.1 + 1, pq.2 + 1)
    have hdiff_zero : cm (1 / 16) (Xclosed pq \ U) = 0 := by
      have hsub : Xclosed pq \ U ⊆ Subtype.val ⁻¹' (spinClosedCell h pq \
          (spinCell h pq ∪ spinCell h (pq.1 + 1, pq.2) ∪
           spinCell h (pq.1, pq.2 + 1) ∪ spinCell h (pq.1 + 1, pq.2 + 1))) := fun x hx => hx
      exact measure_mono_null hsub (cm_restrict_staircase_zero hT0 (spinClosedCell_diff_volume_zero h pq))
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.restrict_apply hA]
    have hsplit : (A ∩ Xclosed pq) ⊆ ((A ∩ Xcell pq) ∪ (A ∩ Xcell (pq.1 + 1, pq.2)) ∪
        (A ∩ Xcell (pq.1, pq.2 + 1)) ∪ (A ∩ Xcell (pq.1 + 1, pq.2 + 1))) ∪ (Xclosed pq \ U) := by
      rintro x ⟨hxA, hxC⟩
      by_cases hxU : x ∈ U
      · rcases hxU with ((hx | hx) | hx) | hx
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hxA, hx⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hxA, hx⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨hxA, hx⟩))
        · exact Or.inl (Or.inr ⟨hxA, hx⟩)
      · exact Or.inr ⟨hxC, hxU⟩
    calc cm (1 / 16) (A ∩ Xclosed pq)
        ≤ cm (1 / 16) (A ∩ Xcell pq) + cm (1 / 16) (A ∩ Xcell (pq.1 + 1, pq.2)) +
            cm (1 / 16) (A ∩ Xcell (pq.1, pq.2 + 1)) + cm (1 / 16) (A ∩ Xcell (pq.1 + 1, pq.2 + 1)) +
            cm (1 / 16) (Xclosed pq \ U) :=
          (measure_mono hsplit).trans (by
            refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
            refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
            refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
            exact measure_union_le _ _)
      _ = (cm (1 / 16)).restrict (Xcell pq) A + (cm (1 / 16)).restrict (Xcell (pq.1 + 1, pq.2)) A +
            (cm (1 / 16)).restrict (Xcell (pq.1, pq.2 + 1)) A +
            (cm (1 / 16)).restrict (Xcell (pq.1 + 1, pq.2 + 1)) A := by
          rw [hdiff_zero, add_zero, Measure.restrict_apply hA, Measure.restrict_apply hA,
            Measure.restrict_apply hA, Measure.restrict_apply hA]
      _ ≤ κfn pq A + (cm (1 / 16)).restrict (Xcell (pq.1 + 1, pq.2)) A +
            (cm (1 / 16)).restrict (Xcell (pq.1, pq.2 + 1)) A +
            (cm (1 / 16)).restrict (Xcell (pq.1 + 1, pq.2 + 1)) A := by
          have hk := hκ_floor pq hpq A
          simp only [κfn, hpq, ↓reduceDIte]
          gcongr
      _ ≤ μ_cell pq A := by
          dsimp [μ_cell, baseFn]
          rw [add_apply]
          exact le_self_add


/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinCellExtract_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinCellExtract_exists

end FormalResearch.ModularBootstrap.Spin
