module

public import FormalResearch.ModularBootstrap.Integrality.IntClosed

/-!
# Countable sums of integer atoms are integer counting (`int:cont-spin`, Step 3)

A countable family `σ j = ∑ i, d j i • δ_{x j i}` of finite positive-integer atomic measures on
`ℝ × ℝ`, whose sum `ν` is finite on compact sets, is an integer counting measure in the sense of
`Integrality.IsIntegerCounting`. The support is the set of atom positions. At a position `y` the
atoms `p` with `x p = y` form a finite family (otherwise `ν {y}` would be infinite), and the weight
at `y` is the natural number `∑ p, d p` over that family, which equals `ν {y}`. Local finiteness of
the support follows because every support point carries mass at least one.
-/

@[expose] public section

open Real MeasureTheory Set Finset
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap.Integrality

/-- The finite atomic measure `∑ i, d i • δ_{x i}` on `ℝ × ℝ`. -/
noncomputable def atomMeasure {κ : Type} [Fintype κ] (x : κ → ℝ × ℝ) (d : κ → ℕ) :
    Measure (ℝ × ℝ) :=
  ∑ i, (d i : ℝ≥0∞) • Measure.dirac (x i)

lemma atomMeasure_apply {κ : Type} [Fintype κ] (x : κ → ℝ × ℝ) (d : κ → ℕ)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    atomMeasure x d A = ∑ i, (d i : ℝ≥0∞) * A.indicator 1 (x i) := by
  simp only [atomMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hA]

/-- Pushing a finite atomic measure forward along a measurable map moves its atoms. -/
lemma atomMeasure_map {κ : Type} [Fintype κ] {f : ℝ × ℝ → ℝ × ℝ} (hf : Measurable f)
    (x : κ → ℝ × ℝ) (d : κ → ℕ) :
    (atomMeasure x d).map f = atomMeasure (f ∘ x) d := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hf hA, atomMeasure_apply _ _ (hf hA), atomMeasure_apply _ _ hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : f (x i) ∈ A
  · simp [Set.indicator_of_mem (show x i ∈ f ⁻¹' A from h), Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem (show x i ∉ f ⁻¹' A from h), Set.indicator_of_notMem h]

/-- An atomic measure on a disjoint union of index sets is the sum of the two atomic measures. -/
lemma atomMeasure_sum_type {κ : Type} [Fintype κ] (x y : κ → ℝ × ℝ) (d e : κ → ℕ) :
    atomMeasure (Sum.elim x y) (Sum.elim d e) = atomMeasure x d + atomMeasure y e := by
  unfold atomMeasure
  rw [Fintype.sum_sum_type]
  simp [Sum.elim_inl, Sum.elim_inr]

variable {ι : ℕ → Type} [∀ j, Fintype (ι j)]

/-- A countable sum of finite positive-integer atomic measures on `ℝ × ℝ` whose total mass is
finite on compact sets is integer counting. -/
theorem isIntegerCounting_tsum_atoms (x : (j : ℕ) → ι j → ℝ × ℝ) (d : (j : ℕ) → ι j → ℕ)
    (hd : ∀ j i, 1 ≤ d j i)
    (hloc : ∀ K : Set (ℝ × ℝ), IsCompact K →
      Measure.sum (fun j => atomMeasure (x j) (d j)) K < ∞) :
    IsIntegerCounting (Measure.sum (fun j => atomMeasure (x j) (d j))) := by
  classical
  set ν : Measure (ℝ × ℝ) := Measure.sum (fun j => atomMeasure (x j) (d j)) with hν
  -- all atoms as one sum over the sigma type
  set g : (Σ j, ι j) → ℕ := fun p => d p.1 p.2 with hg
  set pos : (Σ j, ι j) → ℝ × ℝ := fun p => x p.1 p.2 with hpos
  have hmass : ∀ A : Set (ℝ × ℝ), MeasurableSet A →
      ν A = ∑' p : (Σ j, ι j), (g p : ℝ≥0∞) * A.indicator 1 (pos p) := by
    intro A hA
    rw [hν, Measure.sum_apply _ hA, ENNReal.tsum_sigma']
    refine tsum_congr fun j => ?_
    rw [atomMeasure_apply _ _ hA, tsum_fintype]
  have hpt : ∀ y : ℝ × ℝ, ν {y} =
      ∑' p : (Σ j, ι j), (g p : ℝ≥0∞) * ({y} : Set (ℝ × ℝ)).indicator 1 (pos p) :=
    fun y => hmass _ (measurableSet_singleton y)
  -- the atoms sitting at one point form a finite family
  have hfinP : ∀ y : ℝ × ℝ, {p : (Σ j, ι j) | pos p = y}.Finite := by
    intro y
    by_contra hinf
    have hne : ν {y} ≠ ⊤ := (hloc {y} isCompact_singleton).ne
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hne
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have h1 : (∑ p ∈ F, (g p : ℝ≥0∞)) ≤ ν {y} := by
      rw [hpt y]
      calc (∑ p ∈ F, (g p : ℝ≥0∞))
          = ∑ p ∈ F, (g p : ℝ≥0∞) * ({y} : Set (ℝ × ℝ)).indicator 1 (pos p) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp' : pos p = y := hFsub hp
            simp [hp']
        _ ≤ _ := ENNReal.sum_le_tsum _
    have h2 : (N : ℝ≥0∞) ≤ ∑ p ∈ F, (g p : ℝ≥0∞) := by
      have hc : (N : ℝ≥0∞) = ∑ p ∈ F, (1 : ℝ≥0∞) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← hFcard]
      rw [hc]
      exact Finset.sum_le_sum fun p _ => by exact_mod_cast hd p.1 p.2
    exact absurd (lt_of_le_of_lt (h2.trans h1) hN) (lt_irrefl _)
  -- the weight at a point is the (finite) number of atoms counted with multiplicity
  set D : ℝ × ℝ → ℕ := fun y => ∑ p ∈ (hfinP y).toFinset, g p with hD
  have hDcast : ∀ y, (D y : ℝ≥0∞) = ν {y} := by
    intro y
    rw [hpt y, tsum_eq_sum (s := (hfinP y).toFinset)]
    · simp only [hD]
      push_cast
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : pos p = y := (hfinP y).mem_toFinset.1 hp
      simp [hp']
    · intro p hp
      have hne : pos p ≠ y := fun h => hp ((hfinP y).mem_toFinset.2 h)
      simp [Set.indicator_apply, hne]
  have hD_pos : ∀ y ∈ Set.range pos, 1 ≤ D y := by
    rintro y ⟨p, rfl⟩
    have hmem : p ∈ (hfinP (pos p)).toFinset := (hfinP (pos p)).mem_toFinset.2 rfl
    have h1 : g p ≤ D (pos p) := by
      simp only [hD]
      exact Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hmem
    exact le_trans (hd p.1 p.2) h1
  have hν_ge : ∀ y ∈ Set.range pos, (1 : ℝ≥0∞) ≤ ν {y} := by
    intro y hy
    rw [← hDcast y]
    exact_mod_cast hD_pos y hy
  -- local finiteness of the support
  have hfinS : ∀ K : Set (ℝ × ℝ), IsCompact K → (Set.range pos ∩ K).Finite := by
    intro K hK
    by_contra hinf
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (hloc K hK).ne
    obtain ⟨t, htS, htc⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hdisj : (t : Set (ℝ × ℝ)).PairwiseDisjoint fun y => ({y} : Set (ℝ × ℝ)) := by
      intro y _ z _ hyz
      exact Set.disjoint_singleton.2 hyz
    have hsub : (⋃ y ∈ t, ({y} : Set (ℝ × ℝ))) ⊆ K := by
      intro z hz
      simp only [mem_iUnion, mem_singleton_iff, exists_prop] at hz
      obtain ⟨y, hyt, rfl⟩ := hz
      exact (htS hyt).2
    have hmass_t : ∑ y ∈ t, ν {y} ≤ ν K := by
      rw [← measure_biUnion_finset hdisj (fun y _ => measurableSet_singleton y)]
      exact measure_mono hsub
    have hcard : (N : ℝ≥0∞) ≤ ∑ y ∈ t, ν {y} := by
      have hc : (N : ℝ≥0∞) = ∑ y ∈ t, (1 : ℝ≥0∞) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← htc]
      rw [hc]
      exact Finset.sum_le_sum fun y hy => hν_ge y (htS hy).1
    exact absurd (lt_of_le_of_lt (hcard.trans hmass_t) hN) (lt_irrefl _)
  refine ⟨Set.range pos, D, hfinS, hD_pos, ?_⟩
  refine Measure.ext fun A hA => ?_
  rw [hmass A hA, Measure.sum_apply _ hA]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
  have hR : ∑' y : Set.range pos, (D y : ℝ≥0∞) * A.indicator 1 (y : ℝ × ℝ) =
      ∑' y : Set.range pos, ∑' p : (Σ j, ι j), (g p : ℝ≥0∞) *
        ({(y : ℝ × ℝ)} : Set (ℝ × ℝ)).indicator 1 (pos p) * A.indicator 1 (y : ℝ × ℝ) := by
    refine tsum_congr fun y => ?_
    rw [hDcast, hpt, ENNReal.tsum_mul_right]
  rw [hR, ENNReal.tsum_comm]
  refine tsum_congr fun p => ?_
  rw [tsum_eq_single ⟨pos p, ⟨p, rfl⟩⟩]
  · simp [Set.indicator_apply]
  · intro y hy
    have hne : pos p ≠ (y : ℝ × ℝ) := fun h => hy (Subtype.ext h.symm)
    simp [Set.indicator_apply, hne]


/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.isIntegerCounting_tsum_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.isIntegerCounting_tsum_atoms

/-- info: 'FormalResearch.ModularBootstrap.Spin.atomMeasure_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.atomMeasure_apply

/-- info: 'FormalResearch.ModularBootstrap.Spin.atomMeasure_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.atomMeasure_map

/-- info: 'FormalResearch.ModularBootstrap.Spin.atomMeasure_sum_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.atomMeasure_sum_type

end FormalResearch.ModularBootstrap.Spin
