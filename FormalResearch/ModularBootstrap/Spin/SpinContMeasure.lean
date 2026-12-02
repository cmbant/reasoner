module

public import FormalResearch.ModularBootstrap.Spin.SpinContAggStep
public import FormalResearch.ModularBootstrap.Spin.SpinContIntSum

/-!
# The integer-degeneracy crossing measure of the INT-7 construction (`int:cont-spin`, Step 3)

From the shell recursion `shell_inv_agg` applied to `spinShellSetup` (with the aggregated step
`spinShellSetup_aggStep`), this file produces a positive measure `μ` on `ℝ × ℝ` in the
`t = (r²/2)` coordinates which is integer counting, supported in the staircase `staircaseT T_log`
(hence in the Liouville cone of gap `T_log - 1/2`), has finite diagonal Laplace transforms, and
satisfies the crossing identity with source `κ`: `∫ X_{β_L,β_R} dμ = -κ X_{β_L,β_R,vac}`.
`κ = 1` gives the full source; `κ = 1/2` is used for the swap-invariant version.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Integrality

/-- The shell output: an integer-counting, staircase-supported measure with the crossing identity
of source `κ`. -/
theorem spin_int_measure {a₄ a T_log κ : ℝ} (ha4096 : 4096 ≤ a₄) (ha : a₄ ≤ a)
    (hT_lo : (1 / 10 : ℝ) * a ≤ T_log) (hT_hi : T_log ≤ a)
    (hκ0 : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1)
    (hasymp : ∀ {a' T' : ℝ}, a₄ ≤ a' → (1 / 10 : ℝ) * a' ≤ T' → T' ≤ a' →
      (3 / 2 : ℝ) ≤ T' ∧
      (∀ (k : ℕ), 1 ≤ k →
        let R := spinTildeR T' k
        let M := spinMk a' R
        let h := spinShellH T' k
        let r_prev := spinShellR T' (k - 1)
        1 ≤ M ∧
        (∀ r : ℝ × ℝ, r_prev ≤ max r.1 r.2 → 2 * T' - 1 ≤ r.1 ^ 2 + r.2 ^ 2 →
          0 ≤ r.1 → 0 ≤ r.2 →
          32 * ((M : ℝ) + 1) ^ 6 * Real.sqrt ((M : ℝ) + 1) ≤
            (1 / 2 : ℝ) * (spinDelta a' * h ^ 2 / 16) * spinW18 a' r) ∧
        96 * R ^ 2 * max 2 (256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2)) *
            (27 * R * Real.exp (6 * π * a' + 4 * π * Real.sqrt a' * R)) *
            (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1) ≤
          (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 3) * spinDelta a' ∧
        48 * (27 * R * Real.exp (6 * π * a' + 4 * π * Real.sqrt a' * R)) *
            (4 / Real.sqrt a') ^ (M + 1) ≤
          (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 3) * spinDelta a'))
    (ν₀ : SpinCrossingMeasureOn a (staircaseT T_log))
    (hres : ENNReal.ofReal (spinDelta a) • ((rhoStairR a T_log).map spinSquareMap) ≤ ν₀.ν) :
    ∃ μ : Measure (ℝ × ℝ),
      IsIntegerCounting μ ∧ μ (staircaseT T_log)ᶜ = 0 ∧
      (∀ {β : ℝ}, 0 < β →
        Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) μ) ∧
      (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
        ∫ p : ℝ × ℝ, spinThermalX βL βR p.1 p.2 ∂μ = -κ * spinThermalXVac a βL βR) ∧
      (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
        Integrable (fun p : ℝ × ℝ => spinThermalX βL βR p.1 p.2) μ) ∧
      (∃ (ι' : ℕ → Type) (_ : ∀ j, Fintype (ι' j)) (xp : ∀ j, ι' j → ℝ × ℝ) (dp : ∀ j, ι' j → ℕ),
        (∀ j i, 1 ≤ dp j i) ∧ μ = Measure.sum (fun j => atomMeasure (xp j) (dp j))) := by
  classical
  have hT32 : (3 / 2 : ℝ) ≤ T_log := (hasymp ha hT_lo hT_hi).1
  have hT1 : 1 ≤ T_log := by linarith only [hT32]
  have hT0 : 0 < T_log := by linarith only [hT32]
  have hκ_pos : 0 < κ := by linarith only [hκ0]
  set S := spinShellSetup (ha4096.trans ha) hT1 hκ_pos hκ1 ν₀ hres with hSdef
  haveI : SigmaFinite S.ν0 := sigmaFinite_spinShellSetup_nu0 _ _ _ _ _ _
  have hstep : ∀ (j : ℕ) (Sg lam : Measure ↥(staircaseR T_log)), S.Inv j Sg lam →
      ∃ σ μ Rp Rm : Measure ↥(staircaseR T_log), S.AggStep j lam σ μ Rp Rm :=
    fun j Sg lam hI => spinShellSetup_aggStep ha4096 ha hT_lo hT_hi hκ0 hκ1 hasymp ν₀ hres hI
  obtain ⟨σ, hat, hcomp, -, hint, hcross⟩ := S.shell_inv_agg hstep
  -- atoms of the shells, on the staircase
  have hat' : ∀ j, ∃ (ι : Type) (_ : Fintype ι) (x : ι → ↥(staircaseR T_log)) (d : ι → ℕ),
      (∀ i, 1 ≤ d i) ∧ σ j = ∑ i, (d i : ℝ≥0∞) • Measure.dirac (x i) := fun j => by
    obtain ⟨ι, hι, x, d, h1, h2⟩ := hat j
    exact ⟨ι, hι, x, d, fun i => (h1 i).1, h2⟩
  choose ι hι x d hd hσeq using hat'
  -- the sum on the staircase and its image in the `r`-plane
  set νX : Measure ↥(staircaseR T_log) := Measure.sum σ with hνX
  have hcl : IsClosed (staircaseR T_log) := isClosed_staircaseR hT0
  have hemb : IsClosedEmbedding (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) :=
    hcl.isClosedEmbedding_subtypeVal
  set μR : Measure (ℝ × ℝ) := Measure.map Subtype.val νX with hμR
  have hμR_eq : μR = Measure.sum (fun j => atomMeasure (fun i => (x j i : ℝ × ℝ)) (d j)) := by
    refine Measure.ext fun A hA => ?_
    have hAp : MeasurableSet ((Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) ⁻¹' A) :=
      hA.preimage measurable_subtype_coe
    rw [hμR, Measure.map_apply measurable_subtype_coe hA, hνX, Measure.sum_apply _ hAp,
      Measure.sum_apply _ hA]
    refine tsum_congr fun j => ?_
    rw [hσeq j, atomMeasure_apply _ _ hA, Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hAp]
    simp [Set.indicator_apply]
  have hloc : ∀ K : Set (ℝ × ℝ), IsCompact K →
      Measure.sum (fun j => atomMeasure (fun i => (x j i : ℝ × ℝ)) (d j)) K < ∞ := by
    intro K hK
    rw [← hμR_eq, hμR, Measure.map_apply measurable_subtype_coe hK.isClosed.measurableSet]
    exact hcomp _ (hemb.isCompact_preimage hK)
  have hμR_int : IsIntegerCounting μR := by
    rw [hμR_eq]
    exact isIntegerCounting_tsum_atoms _ _ (fun j i => hd j i) hloc
  -- support in the quadrant and on the staircase image
  have hμR_quad : μR (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))ᶜ = 0 := by
    rw [hμR, Measure.map_apply measurable_subtype_coe
      ((measurableSet_Ici.prod measurableSet_Ici).compl)]
    have : (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) ⁻¹'
        (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))ᶜ = ∅ := by
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
      exact fun h => h (staircaseR_subset_quadrant hT0 x.2)
    rw [this, measure_empty]
  have hμT_int : IsIntegerCounting (μR.map spinSquareMap) :=
    isIntegerCounting_map_spinSquareMap hμR_int hμR_quad
  have hsq_closed : IsClosed (staircaseT T_log) :=
    isClosed_spinSquareMap_image hcl (staircaseR_subset_quadrant hT0)
  have hμT_supp : (μR.map spinSquareMap) (staircaseT T_log)ᶜ = 0 := by
    rw [Measure.map_apply measurable_spinSquareMap hsq_closed.measurableSet.compl, hμR,
      Measure.map_apply measurable_subtype_coe]
    · have : (Subtype.val : ↥(staircaseR T_log) → ℝ × ℝ) ⁻¹'
          (spinSquareMap ⁻¹' (staircaseT T_log)ᶜ) = ∅ := by
        ext x
        simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, staircaseT]
        exact fun h => h ⟨x.1, x.2, rfl⟩
      rw [this, hνX, Measure.sum_apply _ MeasurableSet.empty]
      simp
    · exact measurable_spinSquareMap hsq_closed.measurableSet.compl
  have hlap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) (μR.map spinSquareMap) := by
    intro β hβ
    let γ : S.Γ := ⟨(β, β), hβ, hβ⟩
    have hI : Integrable (S.e γ) νX := hint γ
    have hcontβ : Continuous (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) := by
      fun_prop
    have hcontβ' : Continuous ((fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) ∘
        spinSquareMap) := hcontβ.comp continuous_spinSquareMap
    refine (integrable_map_measure hcontβ.aestronglyMeasurable
      measurable_spinSquareMap.aemeasurable).2 ?_
    rw [hμR]
    refine (integrable_map_measure hcontβ'.aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).2 ?_
    refine hI.congr (Filter.Eventually.of_forall fun x => ?_)
    show Real.exp (-π * (β * x.1.1 ^ 2 + β * x.1.2 ^ 2)) =
      Real.exp (-2 * π * β * (x.1.1 ^ 2 / 2 + x.1.2 ^ 2 / 2))
    congr 1
    ring
  have hcont_of : ∀ {βL βR : ℝ}, Continuous (fun p : ℝ × ℝ => spinThermalX βL βR p.1 p.2) := by
    intro βL βR
    unfold spinThermalX
    fun_prop
  have hcr : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      ∫ p : ℝ × ℝ, spinThermalX βL βR p.1 p.2 ∂(μR.map spinSquareMap) =
        -κ * spinThermalXVac a βL βR := by
    intro βL βR hL hR
    have hcont' : Continuous (fun r : ℝ × ℝ => spinThermalX βL βR (spinSquareMap r).1
        (spinSquareMap r).2) := (hcont_of (βL := βL) (βR := βR)).comp continuous_spinSquareMap
    rw [integral_map measurable_spinSquareMap.aemeasurable
      (hcont_of (βL := βL) (βR := βR)).aestronglyMeasurable, hμR,
      integral_map measurable_subtype_coe.aemeasurable hcont'.aestronglyMeasurable, hνX]
    exact hcross ⟨(βL, βR), hL, hR⟩
  have hXint : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      Integrable (fun p : ℝ × ℝ => spinThermalX βL βR p.1 p.2) (μR.map spinSquareMap) := by
    intro βL βR hL hR
    have hcont' : Continuous ((fun p : ℝ × ℝ => spinThermalX βL βR p.1 p.2) ∘ spinSquareMap) :=
      (hcont_of (βL := βL) (βR := βR)).comp continuous_spinSquareMap
    refine (integrable_map_measure (hcont_of (βL := βL) (βR := βR)).aestronglyMeasurable
      measurable_spinSquareMap.aemeasurable).2 ?_
    rw [hμR]
    exact (integrable_map_measure hcont'.aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).2 (S.integrable_K hint ⟨(βL, βR), hL, hR⟩)
  have hatom : μR.map spinSquareMap = Measure.sum (fun j =>
      atomMeasure (fun i => spinSquareMap ((x j i : ↥(staircaseR T_log)) : ℝ × ℝ)) (d j)) := by
    rw [hμR_eq, Measure.map_sum measurable_spinSquareMap.aemeasurable]
    congr 1
    funext j
    exact atomMeasure_map measurable_spinSquareMap _ _
  exact ⟨μR.map spinSquareMap, hμT_int, hμT_supp, fun hβ => hlap hβ, fun hL hR => hcr hL hR,
    fun hL hR => hXint hL hR, ⟨ι, hι, fun j i => spinSquareMap ((x j i : ↥(staircaseR T_log)) : ℝ × ℝ),
      d, hd, hatom⟩⟩


/-! #/-! ### Axiom guards -/ -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.spin_int_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spin_int_measure

end FormalResearch.ModularBootstrap.Spin
