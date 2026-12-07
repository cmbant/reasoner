module

public import FormalResearch.ModularBootstrap.LP.DominatedDerivLimit
public import FormalResearch.ModularBootstrap.LP.DerivLimit

/-!
# Embedding `(H_w)` (`FixedWeightProblem`) into `(H_{w, λ})` (`DominatedSource`) and `ds:LP` corollaries

Embeds every fixed-weight product vacuum `prob : FixedWeightProblem` at charge `a > 0` with
`prob.totalShift ≤ a` as a `DominatedSource` (`ofFixedWeight`), using the finite signed sum of
point masses `λ = ∑_{s ⊆ Fin m} (-1)^{|s|} δ_{shiftSum s}` supported on `[0, prob.totalShift]`
and self-comparison product `Q₀ = prob` with floor constant `d = 1`.

From `ds_LP_{i,ii,iii,compact}_dom` (`LP.DominatedDerivLimit`), we derive in a few lines:

* `ds_LP_i_of_dom`: `ds:LP`(i) for `(H_w)` at every `a > 0`, `prob.totalShift ≤ a`;
* `ds_LP_ii_of_dom`: `ds:LP`(ii) for `(H_w)` (without the redundant `T₀ < T_F^{[∞]}` hypothesis);
* `ds_LP_iii_of_dom`: unconditional `ds:LP`(iii) for `(H_w)` (discharging the `0 < prob.T_V cTilde`
  hypothesis of `LP.ds_LP_iii`);
* `ds_LP_compact_of_dom`: `T_F^{[∞]} = T_F` for every compact `F ⊂ (0, ∞)` at `(H_w)`
  (`dual_spectrum.tex`, Scope paragraph after `ds:LP`, line 258).
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.FixedWeight

namespace FormalResearch.ModularBootstrap.LP

/-! ### Finite signed shift measure of a `FixedWeightProblem` -/

/-- Even-subset Dirac sum for `prob : FixedWeightProblem`. -/
noncomputable def fwPosMeas (prob : FixedWeightProblem) : Measure ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin prob.m) => Even s.card),
    Measure.dirac (prob.shiftSum s)

/-- Odd-subset Dirac sum for `prob : FixedWeightProblem`. -/
noncomputable def fwNegMeas (prob : FixedWeightProblem) : Measure ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin prob.m) => Odd s.card),
    Measure.dirac (prob.shiftSum s)

lemma fwSumDirac_isFinite (prob : FixedWeightProblem) (S : Finset (Finset (Fin prob.m))) :
    IsFiniteMeasure (∑ s ∈ S, Measure.dirac (prob.shiftSum s)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; infer_instance
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have := ih
    infer_instance

lemma fwPosMeas_isFinite (prob : FixedWeightProblem) : IsFiniteMeasure (fwPosMeas prob) :=
  fwSumDirac_isFinite prob _

lemma fwNegMeas_isFinite (prob : FixedWeightProblem) : IsFiniteMeasure (fwNegMeas prob) :=
  fwSumDirac_isFinite prob _

private lemma shiftSum_mem_Icc (prob : FixedWeightProblem) (s : Finset (Fin prob.m)) :
    prob.shiftSum s ∈ Icc (0 : ℝ) prob.totalShift := by
  refine ⟨Finset.sum_nonneg fun l _ => (prob.hμ l).le, ?_⟩
  unfold FixedWeightProblem.shiftSum FixedWeightProblem.totalShift
  exact Finset.sum_le_univ_sum_of_nonneg fun l => (prob.hμ l).le

private lemma fwSumDirac_compl_Icc (prob : FixedWeightProblem) (S : Finset (Finset (Fin prob.m))) :
    (∑ s ∈ S, Measure.dirac (prob.shiftSum s)) (Icc 0 prob.totalShift)ᶜ = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, add_zero,
      Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [shiftSum_mem_Icc prob a]

private lemma integral_fwSumDirac (prob : FixedWeightProblem) (S : Finset (Finset (Fin prob.m)))
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ r, f r ∂(∑ s ∈ S, Measure.dirac (prob.shiftSum s)) = ∑ s ∈ S, f (prob.shiftSum s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : Integrable f (Measure.dirac (prob.shiftSum a)) := integrable_dirac (by simp)
    have := fwSumDirac_isFinite prob s
    have h2 : Integrable f (∑ x ∈ s, Measure.dirac (prob.shiftSum x)) := by
      obtain ⟨B, hB⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := prob.totalShift)).exists_bound_of_continuousOn
          hf.continuousOn
      refine (integrable_const B).mono' hf.aestronglyMeasurable ?_
      have hae : ∀ᵐ r ∂(∑ x ∈ s, Measure.dirac (prob.shiftSum x)), r ∈ Icc 0 prob.totalShift := by
        have h0 := measure_eq_zero_iff_ae_notMem.1 (fwSumDirac_compl_Icc prob s)
        exact h0.mono fun r hr => Set.notMem_compl_iff.1 hr
      filter_upwards [hae] with r hr using hB r hr
    rw [integral_add_measure h1 h2, integral_dirac' _ _ hf.stronglyMeasurable, ih]

/-- The finite signed shift measure `λ_prob = ∑_s (-1)^{|s|} δ_{shiftSum s}` of `prob`. -/
noncomputable def fwSignedMeas (prob : FixedWeightProblem) : SignedMeasure ℝ :=
  haveI := fwPosMeas_isFinite prob
  haveI := fwNegMeas_isFinite prob
  (fwPosMeas prob).toSignedMeasure - (fwNegMeas prob).toSignedMeasure

private lemma fwSignedMeas_apply (prob : FixedWeightProblem) {E : Set ℝ} (hE : MeasurableSet E) :
    fwSignedMeas prob E = (fwPosMeas prob E).toReal - (fwNegMeas prob E).toReal := by
  have := fwPosMeas_isFinite prob
  have := fwNegMeas_isFinite prob
  unfold fwSignedMeas
  simp [hE, Measure.real]

lemma fwSignedMeas_totalVariation_compl (prob : FixedWeightProblem) :
    (fwSignedMeas prob).totalVariation (Icc 0 prob.totalShift)ᶜ = 0 := by
  set lam := fwSignedMeas prob with hlam
  set j := lam.toJordanDecomposition with hj
  set s := (Icc (0 : ℝ) prob.totalShift)ᶜ with hs
  have hsm : MeasurableSet s := measurableSet_Icc.compl
  have hlam_zero : ∀ t, MeasurableSet t → t ⊆ s → lam t = 0 := fun t htm hts => by
    rw [hlam, fwSignedMeas_apply prob htm]
    have hp : fwPosMeas prob t = 0 := measure_mono_null hts (fwSumDirac_compl_Icc prob _)
    have hn : fwNegMeas prob t = 0 := measure_mono_null hts (fwSumDirac_compl_Icc prob _)
    simp [hp, hn]
  obtain ⟨A, hAm, hposA, hnegAc⟩ := j.mutuallySingular
  have hpos_sub : j.posPart (s ∩ Aᶜ) = 0 := by
    have htm : MeasurableSet (s ∩ Aᶜ) := hsm.inter hAm.compl
    have hneg0 : j.negPart (s ∩ Aᶜ) = 0 := measure_mono_null inter_subset_right hnegAc
    have h1 : lam (s ∩ Aᶜ) = (j.posPart (s ∩ Aᶜ)).toReal - (j.negPart (s ∩ Aᶜ)).toReal := by
      have heq : j.toSignedMeasure = lam := SignedMeasure.toSignedMeasure_toJordanDecomposition lam
      rw [← heq]
      simp [JordanDecomposition.toSignedMeasure, htm, Measure.real]
    have h2 : (j.posPart (s ∩ Aᶜ)).toReal = 0 := by
      have hz := hlam_zero (s ∩ Aᶜ) htm inter_subset_left
      rw [hneg0, ENNReal.toReal_zero, sub_zero] at h1
      linarith only [h1, hz]
    exact (ENNReal.toReal_eq_zero_iff _).1 h2 |>.resolve_right (measure_ne_top _ _)
  have hneg_sub : j.negPart (s ∩ A) = 0 := by
    have htm : MeasurableSet (s ∩ A) := hsm.inter hAm
    have hpos0 : j.posPart (s ∩ A) = 0 := measure_mono_null inter_subset_right hposA
    have h1 : lam (s ∩ A) = (j.posPart (s ∩ A)).toReal - (j.negPart (s ∩ A)).toReal := by
      have heq : j.toSignedMeasure = lam := SignedMeasure.toSignedMeasure_toJordanDecomposition lam
      rw [← heq]
      simp [JordanDecomposition.toSignedMeasure, htm, Measure.real]
    have h2 : (j.negPart (s ∩ A)).toReal = 0 := by
      have hz := hlam_zero (s ∩ A) htm inter_subset_left
      rw [hpos0, ENNReal.toReal_zero, zero_sub] at h1
      linarith only [h1, hz]
    exact (ENNReal.toReal_eq_zero_iff _).1 h2 |>.resolve_right (measure_ne_top _ _)
  have hpos_s : j.posPart s = 0 := by
    have hsub : s ⊆ (s ∩ A) ∪ (s ∩ Aᶜ) := fun x hx => by
      by_cases hA : x ∈ A
      · exact Or.inl ⟨hx, hA⟩
      · exact Or.inr ⟨hx, hA⟩
    exact measure_mono_null hsub
      (measure_union_null (measure_mono_null inter_subset_right hposA) hpos_sub)
  have hneg_s : j.negPart s = 0 := by
    have hsub : s ⊆ (s ∩ A) ∪ (s ∩ Aᶜ) := fun x hx => by
      by_cases hA : x ∈ A
      · exact Or.inl ⟨hx, hA⟩
      · exact Or.inr ⟨hx, hA⟩
    exact measure_mono_null hsub
      (measure_union_null hneg_sub (measure_mono_null inter_subset_right hnegAc))
  rw [SignedMeasure.totalVariation, add_apply]
  change j.posPart s + j.negPart s = 0
  rw [hpos_s, hneg_s, add_zero]

private lemma fwSignedMeas_jordan_add (prob : FixedWeightProblem) :
    (fwSignedMeas prob).toJordanDecomposition.posPart + fwNegMeas prob =
      (fwSignedMeas prob).toJordanDecomposition.negPart + fwPosMeas prob := by
  have := fwPosMeas_isFinite prob
  have := fwNegMeas_isFinite prob
  set lam := fwSignedMeas prob with hlam
  set j := lam.toJordanDecomposition with hj
  ext E hE
  simp only [FunLike.coe_add, Pi.add_apply]
  have h1 : lam E = (j.posPart E).toReal - (j.negPart E).toReal := by
    have heq : j.toSignedMeasure = lam := SignedMeasure.toSignedMeasure_toJordanDecomposition lam
    rw [← heq]
    simp [JordanDecomposition.toSignedMeasure, hE, Measure.real]
  have h2 : lam E = (fwPosMeas prob E).toReal - (fwNegMeas prob E).toReal :=
    fwSignedMeas_apply prob hE
  have hsum : (j.posPart E + fwNegMeas prob E).toReal = (j.negPart E + fwPosMeas prob E).toReal := by
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    linarith only [h1, h2]
  exact (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)).1 hsum

lemma fwSignedMeas_integral_eq (prob : FixedWeightProblem) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ r, f r ∂(fwSignedMeas prob).toJordanDecomposition.posPart) -
      (∫ r, f r ∂(fwSignedMeas prob).toJordanDecomposition.negPart) =
      ∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card * f (prob.shiftSum s) := by
  have := fwPosMeas_isFinite prob
  have := fwNegMeas_isFinite prob
  set j := (fwSignedMeas prob).toJordanDecomposition with hj
  have htv := fwSignedMeas_totalVariation_compl prob
  rw [SignedMeasure.totalVariation, add_apply] at htv
  have hpos_compl : j.posPart (Icc 0 prob.totalShift)ᶜ = 0 := (add_eq_zero.1 htv).1
  have hneg_compl : j.negPart (Icc 0 prob.totalShift)ᶜ = 0 := (add_eq_zero.1 htv).2
  have hint_of : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      μ (Icc 0 prob.totalShift)ᶜ = 0 → Integrable f μ := fun μ _ hμ => by
    obtain ⟨B, hB⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := prob.totalShift)).exists_bound_of_continuousOn
        hf.continuousOn
    refine (integrable_const B).mono' hf.aestronglyMeasurable ?_
    have hae := (measure_eq_zero_iff_ae_notMem.1 hμ).mono fun r hr => Set.notMem_compl_iff.1 hr
    filter_upwards [hae] with r hr using hB r hr
  have hint_jp := hint_of j.posPart hpos_compl
  have hint_jn := hint_of j.negPart hneg_compl
  have hint_fp := hint_of (fwPosMeas prob) (fwSumDirac_compl_Icc prob _)
  have hint_fn := hint_of (fwNegMeas prob) (fwSumDirac_compl_Icc prob _)
  have hadd : ∫ r, f r ∂(j.posPart + fwNegMeas prob) = ∫ r, f r ∂(j.negPart + fwPosMeas prob) := by
    rw [fwSignedMeas_jordan_add prob]
  rw [integral_add_measure hint_jp hint_fn, integral_add_measure hint_jn hint_fp] at hadd
  have hsub : (∫ r, f r ∂j.posPart) - (∫ r, f r ∂j.negPart) =
      (∫ r, f r ∂fwPosMeas prob) - (∫ r, f r ∂fwNegMeas prob) := by linarith only [hadd]
  rw [hsub, fwPosMeas, fwNegMeas, integral_fwSumDirac prob _ hf, integral_fwSumDirac prob _ hf]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (Fin prob.m))))
    (p := fun s => Even s.card) (f := fun s => (-1 : ℝ) ^ s.card * f (prob.shiftSum s))).symm
  rw [hsplit]
  have heven : ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin prob.m) => Even s.card),
      (-1 : ℝ) ^ s.card * f (prob.shiftSum s) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin prob.m) => Even s.card), f (prob.shiftSum s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Even.neg_one_pow (Finset.mem_filter.1 hs).2, one_mul]
  have hodd : ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin prob.m) => ¬ Even s.card),
      (-1 : ℝ) ^ s.card * f (prob.shiftSum s) =
      -(∑ s ∈ Finset.univ.filter (fun s : Finset (Fin prob.m) => Odd s.card),
        f (prob.shiftSum s)) := by
    have hfilt : Finset.univ.filter (fun s : Finset (Fin prob.m) => ¬ Even s.card) =
        Finset.univ.filter (fun s : Finset (Fin prob.m) => Odd s.card) := by
      ext s; simp [Nat.not_even_iff_odd]
    rw [hfilt, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Odd.neg_one_pow (Finset.mem_filter.1 hs).2, neg_one_mul]
  rw [heven, hodd, sub_eq_add_neg]

/-! ### Embedding `FixedWeightProblem` into `DominatedSource` -/

/-- Embed any fixed-weight product vacuum `prob : FixedWeightProblem` at `a > 0` with
`prob.totalShift ≤ a` as a `DominatedSource` (`(H_w) ⊂ (H_{w, λ})`). -/
noncomputable def ofFixedWeight (prob : FixedWeightProblem) {a : ℝ} (ha_pos : 0 < a)
    (ha : prob.totalShift ≤ a) : DominatedSource where
  w := prob.w
  hw := prob.hw
  S := prob.totalShift
  hS := prob.totalShift_nonneg
  lam := fwSignedMeas prob
  hsupp := fwSignedMeas_totalVariation_compl prob
  Q₀ := prob
  hQ₀_w := rfl
  d := 1
  hd := one_pos
  a := a
  ha_pos := ha_pos
  hS_le := ha
  hQ₀_le := ha
  hfloor := fun t _ => by
    have hcont : Continuous fun r : ℝ => kernelK prob.w (a - r) t :=
      (continuous_kernelK_prod prob.w).comp
        ((continuous_const.sub continuous_id).prodMk continuous_const)
    rw [one_mul, fwSignedMeas_integral_eq prob hcont]
    rfl

lemma ofFixedWeight_cardyV (prob : FixedWeightProblem) {a : ℝ} (ha_pos : 0 < a)
    (ha : prob.totalShift ≤ a) (t : ℝ) :
    (ofFixedWeight prob ha_pos ha).cardyV t = prob.cardyV a t := by
  unfold DominatedSource.cardyV DominatedSource.signedInt DominatedSource.posPart
    DominatedSource.negPart ofFixedWeight
  have hcont : Continuous fun r : ℝ => kernelK prob.w (a - r) t :=
    (continuous_kernelK_prod prob.w).comp
      ((continuous_const.sub continuous_id).prodMk continuous_const)
  exact fwSignedMeas_integral_eq prob hcont

lemma ofFixedWeight_cardyDensity (prob : FixedWeightProblem) {a : ℝ} (ha_pos : 0 < a)
    (ha : prob.totalShift ≤ a) (t : ℝ) :
    (ofFixedWeight prob ha_pos ha).cardyDensity t = prob.cardyDensity a t := by
  unfold DominatedSource.cardyDensity FixedWeightProblem.cardyDensity
  rw [ofFixedWeight_cardyV]

lemma ofFixedWeight_gVac (prob : FixedWeightProblem) {a : ℝ} (ha_pos : 0 < a)
    (ha : prob.totalShift ≤ a) (g : ℝ → ℝ) :
    (ofFixedWeight prob ha_pos ha).gVac g = prob.gVac a g := by
  unfold DominatedSource.gVac FixedWeightProblem.gVac
  simp_rw [ofFixedWeight_cardyV]

lemma ofFixedWeight_testClass_iff (prob : FixedWeightProblem) {a : ℝ} (ha_pos : 0 < a)
    (ha : prob.totalShift ≤ a) (g : ℝ → ℝ) :
    (ofFixedWeight prob ha_pos ha).TestClass g ↔ Crossing.TestClass prob a g := by
  constructor <;> intro hg
  · refine ⟨hg.cont, hg.int_lift, hg.fourier_odd, ?_⟩
    simpa only [ofFixedWeight_cardyV] using hg.int_cardy
  · refine ⟨hg.cont, hg.int_lift, hg.fourier_odd, ?_⟩
    simpa only [ofFixedWeight_cardyV] using hg.int_cardy

lemma ofFixedWeight_isFeasible_iff (prob : FixedWeightProblem) {a : ℝ} (ha_pos : 0 < a)
    (ha : prob.totalShift ≤ a) (T : ℝ) (g : ℝ → ℝ) :
    (ofFixedWeight prob ha_pos ha).IsFeasible T g ↔ prob.IsFeasible a T g := by
  unfold DominatedSource.IsFeasible FixedWeightProblem.IsFeasible
  rw [ofFixedWeight_testClass_iff, ofFixedWeight_gVac]

lemma ofFixedWeight_isFeasibleOn_iff (prob : FixedWeightProblem) {a : ℝ} (ha_pos : 0 < a)
    (ha : prob.totalShift ≤ a) (X : Set ℝ) (g : ℝ → ℝ) :
    (ofFixedWeight prob ha_pos ha).IsFeasibleOn X g ↔ prob.IsFeasibleOn a X g := by
  unfold DominatedSource.IsFeasibleOn FixedWeightProblem.IsFeasibleOn
  rw [ofFixedWeight_testClass_iff, ofFixedWeight_gVac]

lemma ofFixedWeight_T_V (prob : FixedWeightProblem) {cTilde : ℝ} (hc_pos : 0 < cTilde)
    (hc : 12 * prob.totalShift ≤ cTilde) :
    (ofFixedWeight prob (a := cTilde / 12) (by linarith only [hc_pos]) (by linarith only [hc])).T_V =
      prob.T_V cTilde := by
  unfold DominatedSource.T_V FixedWeightProblem.T_V
  congr 1; ext T
  simp_rw [ofFixedWeight_isFeasible_iff]

lemma ofFixedWeight_constrainedThreshold (prob : FixedWeightProblem) {cTilde : ℝ}
    (hc_pos : 0 < cTilde) (hc : 12 * prob.totalShift ≤ cTilde) (F : Set ℝ) :
    (ofFixedWeight prob (a := cTilde / 12) (by linarith only [hc_pos])
      (by linarith only [hc])).constrainedThreshold F =
      FixedWeight.constrainedThreshold prob cTilde F := by
  unfold DominatedSource.constrainedThreshold DominatedSource.constrainedGaps
    FixedWeight.constrainedThreshold FixedWeight.constrainedGaps
  congr 1; ext τ
  simp_rw [ofFixedWeight_isFeasibleOn_iff]

lemma ofFixedWeight_oddFeasible_iff (prob : FixedWeightProblem) {a : ℝ} (ha_pos : 0 < a)
    (ha : prob.totalShift ≤ a) (N : ℕ) (X : Set ℝ) (p : ℝ → ℝ) :
    OddFeasibleD (ofFixedWeight prob ha_pos ha) N X p ↔ OddFeasible prob a N X p := by
  unfold OddFeasibleD OddFeasible
  rw [ofFixedWeight_gVac]; rfl

lemma ofFixedWeight_thrN (prob : FixedWeightProblem) {a : ℝ} (ha_pos : 0 < a)
    (ha : prob.totalShift ≤ a) (F : Set ℝ) (N : ℕ) :
    thrND (ofFixedWeight prob ha_pos ha) F N = thrN prob a F N := by
  unfold thrND thrN
  simp_rw [ofFixedWeight_oddFeasible_iff]

lemma ofFixedWeight_thrInf (prob : FixedWeightProblem) {a : ℝ} (ha_pos : 0 < a)
    (ha : prob.totalShift ≤ a) (F : Set ℝ) :
    thrInfD (ofFixedWeight prob ha_pos ha) F = thrInf prob a F := by
  unfold thrInfD thrInf
  simp_rw [ofFixedWeight_thrN]

/-- Bijection between crossing measures of `ofFixedWeight prob ha_pos ha` and
`AdmissibleCrossingMeasure prob a`, preserving the underlying measure `ν`. -/
def ofFixedWeight_crossingMeasureEquiv (prob : FixedWeightProblem) {a : ℝ} (ha_pos : 0 < a)
    (ha : prob.totalShift ≤ a) :
    (ofFixedWeight prob ha_pos ha).CrossingMeasure ≃ AdmissibleCrossingMeasure prob a where
  toFun m :=
    { ν := m.ν
      supp_nonneg := m.supp_nonneg
      finite_laplace := m.finite_laplace
      crossing := fun hβ => by
        have hc := m.crossing hβ
        simp_rw [ofFixedWeight_cardyDensity] at hc
        exact hc }
  invFun m :=
    { ν := m.ν
      supp_nonneg := m.supp_nonneg
      finite_laplace := m.finite_laplace
      crossing := fun hβ => by
        have hc := m.crossing hβ
        simp_rw [← ofFixedWeight_cardyDensity prob ha_pos ha] at hc
        exact hc }
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### `(H_w)` corollaries derived from the general `(H_{w, λ})` theorems -/

/-- **`ds:LP`(i)** for `(H_w)` (`a > 0`, `prob.totalShift ≤ a`), derived from `ds_LP_i_dom`. -/
theorem ds_LP_i_of_dom (prob : FixedWeightProblem) {a : ℝ} (ha_pos : 0 < a)
    (ha : prob.totalShift ≤ a) {T₀ : ℝ} (hT₀ : 0 < T₀) {X : Set ℝ} (hXc : IsClosed X)
    (hX : X ⊆ Ici T₀) :
    (∀ N p, ¬ OddFeasible prob a N X p) ↔
      ∃ meas : AdmissibleCrossingMeasure prob a, meas.ν Xᶜ = 0 := by
  have h := ds_LP_i_dom (ofFixedWeight prob ha_pos ha) hT₀ hXc hX
  simp_rw [ofFixedWeight_oddFeasible_iff] at h
  rw [h]
  exact ⟨fun ⟨m, hm⟩ => ⟨ofFixedWeight_crossingMeasureEquiv prob ha_pos ha m, hm⟩,
    fun ⟨m, hm⟩ => ⟨(ofFixedWeight_crossingMeasureEquiv prob ha_pos ha).symm m, hm⟩⟩

/-- **`ds:LP`(ii)** for `(H_w)` (without the redundant `T₀ < T_F^{[∞]}` hypothesis), derived from
`ds_LP_ii_dom`. -/
theorem ds_LP_ii_of_dom (prob : FixedWeightProblem) {cTilde : ℝ} (hc_pos : 0 < cTilde)
    (hc : 12 * prob.totalShift ≤ cTilde) {T₀ : ℝ} (hT₀ : 0 < T₀) {F : Set ℝ} (hFc : IsClosed F)
    (hF : F ⊆ Ici T₀) (hfin : thrInf prob (cTilde / 12) F < ⊤) :
    IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
      meas.ν (F ∪ Ici τ)ᶜ = 0} (thrInf prob (cTilde / 12) F).toReal := by
  have ha_pos : 0 < cTilde / 12 := by linarith only [hc_pos]
  have ha : prob.totalShift ≤ cTilde / 12 := by linarith only [hc]
  have h := ds_LP_ii_dom (ofFixedWeight prob ha_pos ha) hT₀ hFc hF
    (by rw [ofFixedWeight_thrInf]; exact hfin)
  rw [ofFixedWeight_thrInf] at h
  have hset : {τ : ℝ | 0 < τ ∧ ∃ meas : (ofFixedWeight prob ha_pos ha).CrossingMeasure,
      meas.ν (F ∪ Ici τ)ᶜ = 0} =
      {τ : ℝ | 0 < τ ∧ ∃ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
      meas.ν (F ∪ Ici τ)ᶜ = 0} := by
    ext τ; constructor
    · rintro ⟨hτ, m, hm⟩; exact ⟨hτ, ofFixedWeight_crossingMeasureEquiv prob ha_pos ha m, hm⟩
    · rintro ⟨hτ, m, hm⟩; exact ⟨hτ, (ofFixedWeight_crossingMeasureEquiv prob ha_pos ha).symm m, hm⟩
  rwa [hset] at h

/-- **Unconditional `ds:LP`(iii)** for `(H_w)` (discharging the `0 < prob.T_V cTilde` hypothesis of
`LP.ds_LP_iii`), derived from `ds_LP_iii_dom`. -/
theorem ds_LP_iii_of_dom (prob : FixedWeightProblem) {cTilde : ℝ} (hc_pos : 0 < cTilde)
    (hc : 12 * prob.totalShift ≤ cTilde) :
    thrInf prob (cTilde / 12) ∅ = ENNReal.ofReal (prob.T_V cTilde) ∧
    Tendsto (fun N => thrN prob (cTilde / 12) ∅ N) atTop (𝓝 (ENNReal.ofReal (prob.T_V cTilde))) ∧
    (⨅ P : ℕ, thrN prob (cTilde / 12) ∅ (2 * P + 1)) = ENNReal.ofReal (prob.T_V cTilde) ∧
    IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
      meas.ν (Ici τ)ᶜ = 0} (prob.T_V cTilde) := by
  have ha_pos : 0 < cTilde / 12 := by linarith only [hc_pos]
  have ha : prob.totalShift ≤ cTilde / 12 := by linarith only [hc]
  have h := ds_LP_iii_dom (ofFixedWeight prob ha_pos ha)
  rw [ofFixedWeight_thrInf, ofFixedWeight_T_V prob hc_pos hc] at h
  simp_rw [ofFixedWeight_thrN] at h
  have hset : {τ : ℝ | 0 < τ ∧ ∃ meas : (ofFixedWeight prob ha_pos ha).CrossingMeasure,
      meas.ν (Ici τ)ᶜ = 0} =
      {τ : ℝ | 0 < τ ∧ ∃ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
      meas.ν (Ici τ)ᶜ = 0} := by
    ext τ; constructor
    · rintro ⟨hτ, m, hm⟩; exact ⟨hτ, ofFixedWeight_crossingMeasureEquiv prob ha_pos ha m, hm⟩
    · rintro ⟨hτ, m, hm⟩; exact ⟨hτ, (ofFixedWeight_crossingMeasureEquiv prob ha_pos ha).symm m, hm⟩
  rwa [hset] at h

/-- **Scope paragraph after `ds:LP`** (`dual_spectrum.tex`, line 258) for `(H_w)`:
`T_F^{[∞]} = T_F` for every compact `F ⊂ (0, ∞)`, derived from `ds_LP_compact_dom`. -/
theorem ds_LP_compact_of_dom (prob : FixedWeightProblem) {cTilde : ℝ} (hc_pos : 0 < cTilde)
    (hc : 12 * prob.totalShift ≤ cTilde) {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) :
    thrInf prob (cTilde / 12) F = ENNReal.ofReal (FixedWeight.constrainedThreshold prob cTilde F) ∧
    Tendsto (fun N => thrN prob (cTilde / 12) F N) atTop
      (𝓝 (ENNReal.ofReal (FixedWeight.constrainedThreshold prob cTilde F))) ∧
    (⨅ P : ℕ, thrN prob (cTilde / 12) F (2 * P + 1)) =
      ENNReal.ofReal (FixedWeight.constrainedThreshold prob cTilde F) ∧
    IsGreatest {τ : ℝ | 0 < τ ∧ ∃ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
      meas.ν (F ∪ Ici τ)ᶜ = 0} (FixedWeight.constrainedThreshold prob cTilde F) := by
  have ha_pos : 0 < cTilde / 12 := by linarith only [hc_pos]
  have ha : prob.totalShift ≤ cTilde / 12 := by linarith only [hc]
  have h := ds_LP_compact_dom (ofFixedWeight prob ha_pos ha) hFc hF
  rw [ofFixedWeight_thrInf, ofFixedWeight_constrainedThreshold prob hc_pos hc] at h
  simp_rw [ofFixedWeight_thrN] at h
  have hset : {τ : ℝ | 0 < τ ∧ ∃ meas : (ofFixedWeight prob ha_pos ha).CrossingMeasure,
      meas.ν (F ∪ Ici τ)ᶜ = 0} =
      {τ : ℝ | 0 < τ ∧ ∃ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
      meas.ν (F ∪ Ici τ)ᶜ = 0} := by
    ext τ; constructor
    · rintro ⟨hτ, m, hm⟩; exact ⟨hτ, ofFixedWeight_crossingMeasureEquiv prob ha_pos ha m, hm⟩
    · rintro ⟨hτ, m, hm⟩; exact ⟨hτ, (ofFixedWeight_crossingMeasureEquiv prob ha_pos ha).symm m, hm⟩
  rwa [hset] at h

/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.LP.ds_LP_i_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.LP.ds_LP_i_of_dom

/-- info: 'FormalResearch.ModularBootstrap.LP.ds_LP_ii_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.LP.ds_LP_ii_of_dom

/-- info: 'FormalResearch.ModularBootstrap.LP.ds_LP_iii_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.LP.ds_LP_iii_of_dom

/-- info: 'FormalResearch.ModularBootstrap.LP.ds_LP_compact_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.LP.ds_LP_compact_of_dom

end FormalResearch.ModularBootstrap.LP
