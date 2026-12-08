module

public import FormalResearch.ModularBootstrap.Duality.Primal.DominatedSource
public import FormalResearch.ModularBootstrap.Mixtures.CommonSource
public import FormalResearch.ModularBootstrap.Mixtures.ThermalSeparation

/-!
# Bridge: atomic floor sources are dominated sources (`ds:source-floor`)

The common source class (`Mixtures.CommonSource`: a `ShiftSource` `λ = μp - μn` with a `FloorData` comparison at
charge `a`, `FloorData.At`) and the general dominated class (`DominatedSource`: a finite signed Borel measure `λ` on
`[0, S]`) are two formulations of one class. This file builds the dominated source of a floor and proves that its
derived objects agree with those of the shift source.

* `ShiftSource.lam := μp - μn` as a `SignedMeasure`.
* `ShiftSource.posPart_le_μp`, `negPart_le_μn`: the Jordan parts of `lam` are dominated by `μp`, `μn`; no mutual
  singularity of the pair is needed.
* `ShiftSource.integral_sub_eq`: `∫ f dλ⁺ - ∫ f dλ⁻ = ∫ f dμp - ∫ f dμn` for every continuous `f`.
* `DominatedSource.ofFloorAt Fl h`: the dominated source with `S = a`, `Q₀ = Fl.prob`, `d = Fl.d`, `λ = lam`.
* `ofFloorAt_cardyV`, `ofFloorAt_cardyVReduced`, `ofFloorAt_cardyNorm`, `ofFloorAt_gVac`,
  `ofFloorAt_testClass_iff`, `ofFloorAt_isFeasible_iff`, `ofFloorAt_T_V`, `ofFloorAt_isFeasibleOn_iff`,
  `ofFloorAt_constrainedThreshold`: the derived objects agree with those of the source (at `cTilde = 12 a`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures.ShiftSource

variable (src : FormalResearch.ModularBootstrap.Mixtures.ShiftSource)

open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure

/-! ### The signed measure `λ` and its Jordan parts -/

/-- The finite signed measure `λ = μp - μn` of the source. -/
noncomputable def lam : SignedMeasure ℝ :=
  src.μp.toSignedMeasure - src.μn.toSignedMeasure

/-- General Jordan bound: for finite `μ₁, μ₂`, the positive Jordan part of `μ₁ - μ₂` is at most `μ₁`. -/
lemma jordan_posPart_le (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.posPart ≤ μ₁ := by
  obtain ⟨i, hi₁, hi₂, -, hμ, -⟩ :=
    (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition_spec
  rw [hμ, Measure.le_iff]
  intro A hA
  refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  rw [← measureReal_def, ← measureReal_def, SignedMeasure.toMeasureOfZeroLE_real_apply _ hi₂ hi₁ hA,
    Measure.toSignedMeasure_sub_apply (hi₁.inter hA)]
  have h1 := measureReal_mono (μ := μ₁) (Set.inter_subset_right (s := i) (t := A)) (measure_ne_top _ _)
  have h2 := measureReal_nonneg (μ := μ₂) (s := i ∩ A)
  linarith

/-- General Jordan bound for the negative part: `(μ₁ - μ₂)⁻ ≤ μ₂`. -/
lemma jordan_negPart_le (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.negPart ≤ μ₂ := by
  obtain ⟨i, hi₁, -, hi₃, -, hν⟩ :=
    (μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition_spec
  rw [hν, Measure.le_iff]
  intro A hA
  refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  rw [← measureReal_def, ← measureReal_def, SignedMeasure.toMeasureOfLEZero_real_apply _ hi₃ hi₁.compl hA,
    Measure.toSignedMeasure_sub_apply (hi₁.compl.inter hA)]
  have h1 := measureReal_mono (μ := μ₂) (Set.inter_subset_right (s := iᶜ) (t := A)) (measure_ne_top _ _)
  have h2 := measureReal_nonneg (μ := μ₁) (s := iᶜ ∩ A)
  linarith

lemma posPart_le_μp : (src.lam).toJordanDecomposition.posPart ≤ src.μp :=
  jordan_posPart_le src.μp src.μn

lemma negPart_le_μn : (src.lam).toJordanDecomposition.negPart ≤ src.μn :=
  jordan_negPart_le src.μp src.μn

lemma μp_compl {a : ℝ} (hle : src.ShiftLE a) : src.μp (Icc 0 a)ᶜ = 0 := by
  have h := src.supp.p
  rw [ae_iff] at h
  refine measure_mono_null (fun r hr => ?_) h
  have h2 : src.S ≤ a := hle
  simp only [mem_compl_iff, mem_Icc, mem_setOf_eq, not_and, not_le] at hr ⊢
  intro h1
  have := hr h1
  linarith

lemma μn_compl {a : ℝ} (hle : src.ShiftLE a) : src.μn (Icc 0 a)ᶜ = 0 := by
  have h := src.supp.n
  rw [ae_iff] at h
  refine measure_mono_null (fun r hr => ?_) h
  have h2 : src.S ≤ a := hle
  simp only [mem_compl_iff, mem_Icc, mem_setOf_eq, not_and, not_le] at hr ⊢
  intro h1
  have := hr h1
  linarith

/-- The Jordan parts of `λ` vanish off `[0, a]` when `a ≥ S_λ`. -/
lemma lam_totalVariation_compl {a : ℝ} (hle : src.ShiftLE a) :
    (src.lam).totalVariation (Icc 0 a)ᶜ = 0 := by
  have hP : (src.lam).toJordanDecomposition.posPart (Icc 0 a)ᶜ = 0 :=
    nonpos_iff_eq_zero.1 ((Measure.le_iff'.1 src.posPart_le_μp _).trans_eq (src.μp_compl hle))
  have hN : (src.lam).toJordanDecomposition.negPart (Icc 0 a)ᶜ = 0 :=
    nonpos_iff_eq_zero.1 ((Measure.le_iff'.1 src.negPart_le_μn _).trans_eq (src.μn_compl hle))
  rw [SignedMeasure.totalVariation, add_apply, hP, hN, zero_add]

/-- Measure identity `λ⁺ + μn = λ⁻ + μp` for the Jordan parts of `λ`. -/
lemma jordan_measure_identity :
    (src.lam).toJordanDecomposition.posPart + src.μn =
      (src.lam).toJordanDecomposition.negPart + src.μp := by
  ext A hA
  have h1 := SignedMeasure.apply_eq_posPart_real_sub_negPart_real (src.lam) hA
  have h2 : src.lam A = src.μp.real A - src.μn.real A := by
    unfold lam
    rw [Measure.toSignedMeasure_sub_apply hA]
  rw [add_apply, add_apply]
  have hne1 : (src.lam).toJordanDecomposition.posPart A + src.μn A ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have hne2 : (src.lam).toJordanDecomposition.negPart A + src.μp A ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  refine (ENNReal.toReal_eq_toReal_iff' hne1 hne2).1 ?_
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  unfold Measure.real at h1 h2
  linarith

/-- **Signed integral against the Jordan parts**: `∫ f dλ⁺ - ∫ f dλ⁻ = ∫ f dμp - ∫ f dμn` for continuous `f`. -/
lemma integral_sub_eq {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ r, f r ∂(src.lam).toJordanDecomposition.posPart) -
      (∫ r, f r ∂(src.lam).toJordanDecomposition.negPart) =
      sInt src.μp src.μn f := by
  have hP : Integrable f (src.lam).toJordanDecomposition.posPart :=
    (src.integrable_p hf).mono_measure src.posPart_le_μp
  have hN : Integrable f (src.lam).toJordanDecomposition.negPart :=
    (src.integrable_n hf).mono_measure src.negPart_le_μn
  have e := congrArg (fun m => ∫ r, f r ∂m) src.jordan_measure_identity
  rw [integral_add_measure hP (src.integrable_n hf),
    integral_add_measure hN (src.integrable_p hf)] at e
  unfold sInt
  linarith

end FormalResearch.ModularBootstrap.Mixtures.ShiftSource

namespace FormalResearch.ModularBootstrap.Duality

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.WeightAxioms
  FormalResearch.ModularBootstrap.Mixtures

namespace DominatedSource

/-- **The dominated source of an atomic floor** (`ds:source-floor`): at a charge `a` with the floor
`Fl.At a`, the signed measure is `λ = ∑_j coef_j δ_{shift_j}`, the comparison product is `Q₀ = Fl.prob`, the
floor constant is `d = Fl.d`, and the support bound is `S = a`. -/
noncomputable def ofFloorAt {src : ShiftSource} (Fl : FloorData src) {a : ℝ} (h : Fl.At a) :
    DominatedSource where
  w := src.w
  hw := src.hw
  S := a
  hS := h.pos.le
  lam := src.lam
  hsupp := src.lam_totalVariation_compl h.shift
  Q₀ := Fl.prob
  hQ₀_w := rfl
  d := Fl.d
  hd := Fl.hd
  a := a
  ha_pos := h.pos
  hS_le := le_rfl
  hQ₀_le := h.prob_shift
  hfloor := fun t ht =>
    (h.floor t ht).trans_eq (src.integral_sub_eq (FormalResearch.ModularBootstrap.Duality.continuous_kernelK_shift src.w a t)).symm

variable {src : ShiftSource} {Fl : FloorData src} {a : ℝ} {h : Fl.At a}

lemma ofFloorAt_cardyV (t : ℝ) : (ofFloorAt Fl h).cardyV t = src.cardyV a t :=
  src.integral_sub_eq (FormalResearch.ModularBootstrap.Duality.continuous_kernelK_shift src.w a t)

lemma ofFloorAt_cardyVReduced (t : ℝ) :
    (ofFloorAt Fl h).cardyVReduced t = src.cardyVReduced a t :=
  src.integral_sub_eq (FormalResearch.ModularBootstrap.Duality.continuous_kernelKReduced_shift src.w a t)

lemma ofFloorAt_cardyNorm (g : ℝ → ℝ) :
    (ofFloorAt Fl h).cardyNorm g = src.cardyNorm a g := by
  unfold DominatedSource.cardyNorm ShiftSource.cardyNorm
  simp only [ofFloorAt_cardyV]

lemma ofFloorAt_gVac (g : ℝ → ℝ) : (ofFloorAt Fl h).gVac g = src.gVac a g := by
  unfold DominatedSource.gVac ShiftSource.gVac
  simp only [ofFloorAt_cardyV]

/-- The test classes agree (`cont`, `int_lift`, `fourier_odd` are the same data since `D.w = src.w`). -/
lemma ofFloorAt_testClass_iff (g : ℝ → ℝ) :
    (ofFloorAt Fl h).TestClass g ↔ FormalResearch.ModularBootstrap.Mixtures.TestClass src a g := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    simpa only [ofFloorAt_cardyV] using h4
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    simpa only [ofFloorAt_cardyV] using h4

lemma ofFloorAt_isFeasible_iff (T : ℝ) (g : ℝ → ℝ) :
    (ofFloorAt Fl h).IsFeasible T g ↔ src.IsFeasible a T g := by
  unfold DominatedSource.IsFeasible ShiftSource.IsFeasible
  rw [ofFloorAt_testClass_iff, ofFloorAt_gVac]

lemma ofFloorAt_isFeasibleOn_iff (X : Set ℝ) (g : ℝ → ℝ) :
    (ofFloorAt Fl h).IsFeasibleOn X g ↔ src.IsFeasibleOn a X g := by
  unfold DominatedSource.IsFeasibleOn ShiftSource.IsFeasibleOn
  rw [ofFloorAt_testClass_iff, ofFloorAt_gVac]

/-- The unconstrained thresholds agree at `c̃ = 12 a`. -/
lemma ofFloorAt_T_V : (ofFloorAt Fl h).T_V = src.T_V (12 * a) := by
  unfold DominatedSource.T_V ShiftSource.T_V
  have hdiv : 12 * a / 12 = a := mul_div_cancel_left₀ a (by norm_num)
  rw [hdiv]
  congr 1
  ext T
  constructor
  · rintro ⟨hT, g, hg⟩
    exact ⟨hT, g, (ofFloorAt_isFeasible_iff T g).1 hg⟩
  · rintro ⟨hT, g, hg⟩
    exact ⟨hT, g, (ofFloorAt_isFeasible_iff T g).2 hg⟩

/-- The constrained thresholds agree at `c̃ = 12 a`. -/
lemma ofFloorAt_constrainedThreshold (F : Set ℝ) :
    (ofFloorAt Fl h).constrainedThreshold F = constrainedThresholdS src (12 * a) F := by
  unfold DominatedSource.constrainedThreshold DominatedSource.constrainedGaps
    constrainedThresholdS constrainedGapsS
  have hdiv : 12 * a / 12 = a := mul_div_cancel_left₀ a (by norm_num)
  rw [hdiv]
  congr 1
  ext τ
  constructor
  · rintro ⟨hτ, g, hg⟩
    exact ⟨hτ, g, (ofFloorAt_isFeasibleOn_iff _ g).1 hg⟩
  · rintro ⟨hτ, g, hg⟩
    exact ⟨hτ, g, (ofFloorAt_isFeasibleOn_iff _ g).2 hg⟩

end DominatedSource

end FormalResearch.ModularBootstrap.Duality

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ShiftSource.integral_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.ShiftSource.integral_sub_eq

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.ofFloorAt_cardyV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.ofFloorAt_cardyV

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.ofFloorAt_cardyNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.ofFloorAt_cardyNorm

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.ofFloorAt_gVac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.ofFloorAt_gVac

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.ofFloorAt_testClass_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.ofFloorAt_testClass_iff

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.ofFloorAt_isFeasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.ofFloorAt_isFeasible_iff

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.ofFloorAt_T_V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.ofFloorAt_T_V

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.ofFloorAt_constrainedThreshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.ofFloorAt_constrainedThreshold
