module

public import FormalResearch.ModularBootstrap.Integrality.Lattice.MassAdjust
public import FormalResearch.ModularBootstrap.Integrality.ShellInvCells
public import Mathlib.MeasureTheory.Measure.Sum

/-!
# Lattice row family and pre-repair cell step (`int:int-spin`, `int:shell-inv`)

Paper: `CFT/modular_bootstrap/paper/integrality_lattice.tex`, proof of Theorem INT-6
(`int:int-spin`), paragraph *Extraction and atomisation* (lines 187--205) and uniform cell
comparison (line 222); `CFT/modular_bootstrap/paper/integrality.tex`, Proposition INT-S
(`int:shell-inv`).
Design: `CFT/modular_bootstrap/notes/INT6_LEAN_PATH.md`, package 4.

This module builds the integer-spin cone `LatticeCone T = {(E, J) : ℝ × ℤ | |J| ≤ E ∧ T ≤ E}`,
the shell exhaustion `Ω_k = {E < T + k}`, the finite family of active spin rows `|J| < B_k` at
stage `j` (`k = j + 1`, `B_k = T + k`, `B = B_{k+1} = T + k + 1`), row disintegration and
lifting between `Measure (LatticeCone T)` and `ℤ → Measure ℝ`, and assembles `RowAtom` and
`MassAdjust` across all active rows into `LatticePreRepairStep`:
- every non-repair condition of `ShellSetup.CellStep` (`cell_closed`, `cell_sub`, `sigma_atomic`,
  `mu_supp`, `mass`, `mu_le`, `shell_vanish`, `shell_reserve`, `comparison`),
- every input needed by Package 5's repair (`Kernel` + `BandRepair`) and exterior estimates
  (`row_ae_band`, `row_mass_eq`, `row_poly_moments`, `row_power_moments`, and the `9/4` summed
  total-variation bound `sum_tv_le`).

Note on `ShellInv`: `ShellSetup` carries the error budget `b` (nonnegative, `∑_{i<n} b i ≤ 1/8`),
with `theta j = ∑_{i<j} b i` and `cE j = 1 - theta j`.  Theorem INT-6 uses the polynomially
decaying budget `b_k = 1 / (8 k (k + 1))` (`int6Budget`) so that `b_k⁻¹ = O(B²)` is absorbed by
`exp(O(√(a B)))` uniformly in `k`.  `lattice_pre_repair_step` is stated for any cumulative budget
`θ ∈ [0, 1/8]` (take `θ := S.theta j`, `1 - θ = S.cE j`).
-/

@[expose] public section

open Real MeasureTheory Set Finset Filter Topology Polynomial
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality.Lattice

open FormalResearch.ModularBootstrap.Integrality

/-! ## Section 1: The integer-spin cone `Ω_0^ℤ(T)`, shells, and cells -/

/-- The integer-spin Liouville cone `Ω_0^ℤ(T) = {(E, J) : ℝ × ℤ | |J| ≤ E ∧ T ≤ E}`
in `(E, J)`-coordinates. -/
def latticeConeSet (T : ℝ) : Set (ℝ × ℤ) :=
  {p : ℝ × ℤ | |(p.2 : ℝ)| ≤ p.1 ∧ T ≤ p.1}

/-- The topological Borel space `X = Ω_0^ℤ(T)`. -/
abbrev LatticeCone (T : ℝ) : Type := ↥(latticeConeSet T)

lemma isClosed_latticeConeSet (T : ℝ) : IsClosed (latticeConeSet T) := by
  unfold latticeConeSet
  have h1 : IsClosed {p : ℝ × ℤ | |(p.2 : ℝ)| ≤ p.1} :=
    isClosed_le (continuous_abs.comp (continuous_of_discreteTopology.comp continuous_snd))
      continuous_fst
  have h2 : IsClosed {p : ℝ × ℤ | T ≤ p.1} :=
    isClosed_le continuous_const continuous_fst
  exact h1.inter h2

lemma measurableSet_latticeConeSet (T : ℝ) : MeasurableSet (latticeConeSet T) :=
  (isClosed_latticeConeSet T).measurableSet

lemma measurableEmbedding_latticeConeVal (T : ℝ) :
    MeasurableEmbedding (Subtype.val : LatticeCone T → ℝ × ℤ) :=
  MeasurableEmbedding.subtype_coe (measurableSet_latticeConeSet T)

/-- Conversion `(E, J) ↦ (t_L, t_R) = ((E + J)/2, (E - J)/2)` to chiral weights. -/
noncomputable def toChiral (p : ℝ × ℤ) : ℝ × ℝ :=
  ((p.1 + (p.2 : ℝ)) / 2, (p.1 - (p.2 : ℝ)) / 2)

lemma continuous_toChiral : Continuous toChiral := by
  unfold toChiral
  have hJ : Continuous (fun p : ℝ × ℤ => (p.2 : ℝ)) :=
    continuous_of_discreteTopology.comp continuous_snd
  exact ((continuous_fst.add hJ).div_const 2).prodMk ((continuous_fst.sub hJ).div_const 2)

lemma toChiral_nonneg {T : ℝ} (x : LatticeCone T) :
    0 ≤ (toChiral x.1).1 ∧ 0 ≤ (toChiral x.1).2 := by
  have hJ := abs_le.mp x.2.1
  unfold toChiral
  constructor <;> linarith

lemma toChiral_sum (p : ℝ × ℤ) : (toChiral p).1 + (toChiral p).2 = p.1 := by
  unfold toChiral; ring

lemma toChiral_sub (p : ℝ × ℤ) : (toChiral p).1 - (toChiral p).2 = (p.2 : ℝ) := by
  unfold toChiral; ring

/-- The exponential envelope `e_{β_L, β_R}(E, J) = exp(-2π (β_L t_L + β_R t_R))` on `LatticeCone T`. -/
noncomputable def latticeEnv (βL βR : ℝ) {T : ℝ} (x : LatticeCone T) : ℝ :=
  Real.exp (-2 * π * (βL * (toChiral x.1).1 + βR * (toChiral x.1).2))

/-- Open exhaustion `Ω_k = X ∩ {E < T + k}` (`B_k = T + k`). -/
def latticeΩ (T : ℝ) (k : ℕ) : Set (LatticeCone T) :=
  {x : LatticeCone T | x.1.1 < T + (k : ℝ)}

/-- The stage-`j` shell `S_{j+1} = Ω_{j+1} \ Ω_j = {T + j ≤ E < T + (j + 1)}`. -/
def latticeShell (T : ℝ) (j : ℕ) : Set (LatticeCone T) :=
  latticeΩ T (j + 1) \ latticeΩ T j

lemma isOpen_latticeΩ (T : ℝ) (k : ℕ) : IsOpen (latticeΩ T k) :=
  isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const

lemma measurableSet_latticeΩ (T : ℝ) (k : ℕ) : MeasurableSet (latticeΩ T k) :=
  (isOpen_latticeΩ T k).measurableSet

lemma measurableSet_latticeShell (T : ℝ) (j : ℕ) : MeasurableSet (latticeShell T j) :=
  (measurableSet_latticeΩ T (j + 1)).diff (measurableSet_latticeΩ T j)

lemma latticeΩ_mono (T : ℝ) : Monotone (latticeΩ T) := fun i j hij x hx => by
  have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  change x.1.1 < T + (i : ℝ) at hx
  change x.1.1 < T + (j : ℝ)
  linarith

lemma latticeΩ_zero (T : ℝ) : latticeΩ T 0 = ∅ := by
  ext x
  simp only [latticeΩ, Set.mem_ofPred_eq, Nat.cast_zero, add_zero, Set.mem_empty_iff_false, iff_false]
  exact not_lt_of_ge x.2.2

lemma latticeΩ_cover (T : ℝ) : (⋃ k : ℕ, latticeΩ T k) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨k, hk⟩ := exists_nat_gt (x.1.1 - T)
  exact ⟨k, by change x.1.1 < T + (k : ℝ); linarith⟩

lemma mem_latticeShell_iff {T : ℝ} {j : ℕ} {x : LatticeCone T} :
    x ∈ latticeShell T j ↔ T + (j : ℝ) ≤ x.1.1 ∧ x.1.1 < T + ((j + 1 : ℕ) : ℝ) := by
  simp only [latticeShell, latticeΩ, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
  tauto

/-- Finite set of active spin rows `|J| < B_k = T + (j + 1)` at stage `j` (paper step `k = j + 1`). -/
noncomputable def activeRows (T : ℝ) (j : ℕ) : Finset ℤ := by
  classical
  let N : ℕ := Nat.ceil (max 0 (T + ((j + 1 : ℕ) : ℝ)))
  exact (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun J => |(J : ℝ)| < T + ((j + 1 : ℕ) : ℝ))

lemma mem_activeRows_iff {T : ℝ} {j : ℕ} {J : ℤ} :
    J ∈ activeRows T j ↔ |(J : ℝ)| < T + ((j + 1 : ℕ) : ℝ) := by
  classical
  unfold activeRows
  simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hlt
  set N : ℕ := Nat.ceil (max 0 (T + ((j + 1 : ℕ) : ℝ)))
  have hN : T + ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  have habs : |(J : ℝ)| ≤ (N : ℝ) := le_trans hlt.le hN
  have ⟨h1, h2⟩ := abs_le.mp habs
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Row lower endpoint `L_{k, J} = max(B_{k-1}, |J|) = max(T + j, |J|)`. -/
noncomputable def rowLower (T : ℝ) (j : ℕ) (J : ℤ) : ℝ :=
  max (T + (j : ℝ)) |(J : ℝ)|

lemma rowLower_lt_Bk {T : ℝ} {j : ℕ} {J : ℤ} (hJ : J ∈ activeRows T j) :
    rowLower T j J < T + ((j + 1 : ℕ) : ℝ) := by
  unfold rowLower
  rw [max_lt_iff]
  refine ⟨by push_cast; linarith, mem_activeRows_iff.mp hJ⟩

lemma rowLower_ge_Bj (T : ℝ) (j : ℕ) (J : ℤ) : T + (j : ℝ) ≤ rowLower T j J :=
  le_max_left _ _

lemma rowLower_ge_abs (T : ℝ) (j : ℕ) (J : ℤ) : |(J : ℝ)| ≤ rowLower T j J :=
  le_max_right _ _

lemma rowLower_ge_T (T : ℝ) (j : ℕ) (J : ℤ) : T ≤ rowLower T j J :=
  le_trans (by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]) (rowLower_ge_Bj T j J)

lemma cell_len_le_two (T : ℝ) (j : ℕ) (J : ℤ) :
    T + ((j + 2 : ℕ) : ℝ) - rowLower T j J ≤ 2 := by
  have h1 := rowLower_ge_Bj T j J
  push_cast
  linarith

lemma cell_len_gt_one {T : ℝ} {j : ℕ} {J : ℤ} (hJ : J ∈ activeRows T j) :
    1 < T + ((j + 2 : ℕ) : ℝ) - rowLower T j J := by
  have h1 := rowLower_lt_Bk hJ
  push_cast at h1 ⊢
  linarith

/-- Closed cell `U_{k, J} = {(E, J) ∈ X : L_{k, J} ≤ E ≤ B}` in row `J`. -/
def rowCell (T : ℝ) (j : ℕ) (J : ℤ) : Set (LatticeCone T) :=
  {x : LatticeCone T | x.1.2 = J ∧ rowLower T j J ≤ x.1.1 ∧ x.1.1 ≤ T + ((j + 2 : ℕ) : ℝ)}

lemma isClosed_rowCell (T : ℝ) (j : ℕ) (J : ℤ) : IsClosed (rowCell T j J) := by
  unfold rowCell
  have hJ : Continuous (fun x : LatticeCone T => x.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hE : Continuous (fun x : LatticeCone T => x.1.1) :=
    continuous_fst.comp continuous_subtype_val
  exact (isClosed_eq hJ continuous_const).inter
    ((isClosed_le continuous_const hE).inter (isClosed_le hE continuous_const))

lemma rowCell_subset_closure_diff {T : ℝ} {j : ℕ} {J : ℤ} (hJ : J ∈ activeRows T j) :
    rowCell T j J ⊆ closure (latticeΩ T (j + 2)) \ latticeΩ T j := by
  intro x ⟨hxJ, hxlo, hxhi⟩
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hxhi with hxeq | hxlt
    · rw [mem_closure_iff_seq_limit]
      have hLlt : rowLower T j J < T + ((j + 2 : ℕ) : ℝ) := by
        have := cell_len_gt_one hJ; linarith
      set B : ℝ := T + ((j + 2 : ℕ) : ℝ) with hB_def
      let En : ℕ → ℝ := fun n => max (rowLower T j J) (B - 1 / ((n : ℝ) + 1))
      have hmem : ∀ n, (En n, J) ∈ latticeConeSet T := fun n =>
        ⟨(rowLower_ge_abs T j J).trans (le_max_left _ _),
         (rowLower_ge_T T j J).trans (le_max_left _ _)⟩
      let seq : ℕ → LatticeCone T := fun n => ⟨(En n, J), hmem n⟩
      refine ⟨seq, fun n => ?_, ?_⟩
      · change En n < B
        dsimp [En]
        rw [max_lt_iff]
        exact ⟨hLlt, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
      · rw [tendsto_subtype_rng]
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hsub : Tendsto (fun n : ℕ => B - 1 / ((n : ℝ) + 1)) atTop (𝓝 B) := by
          simpa using tendsto_const_nhds.sub h0
        have hev : ∀ᶠ n : ℕ in atTop, rowLower T j J ≤ B - 1 / ((n : ℝ) + 1) :=
          (hsub.eventually (lt_mem_nhds hLlt)).mono fun _ hn => hn.le
        have hEn : Tendsto En atTop (𝓝 B) :=
          hsub.congr' (hev.mono fun n hn => (max_eq_right hn).symm)
        have hpair : Tendsto (fun n => (En n, J)) atTop (𝓝 (B, J)) :=
          hEn.prodMk_nhds tendsto_const_nhds
        have hx_eq : x.1 = (B, J) := Prod.ext hxeq hxJ
        simpa only [seq, hx_eq] using hpair
    · exact subset_closure hxlt
  · intro hxΩ
    have h1 : T + (j : ℝ) ≤ x.1.1 := (rowLower_ge_Bj T j J).trans hxlo
    have h2 : x.1.1 < T + (j : ℝ) := hxΩ
    linarith

/-- **Uniform cell comparison** (`integrality_lattice.tex`, line 222):
on any cell `rowCell T j J`, the spin is fixed and `E` varies by at most `2`, so
`e_{β_L, β_R}(x) ≤ exp(2π (β_L + β_R)) · e_{β_L, β_R}(y)`. -/
theorem rowCell_envelope_comparison {T : ℝ} {j : ℕ} {J : ℤ}
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR)
    {x y : LatticeCone T} (hx : x ∈ rowCell T j J) (hy : y ∈ rowCell T j J) :
    latticeEnv βL βR x ≤ Real.exp (2 * π * (βL + βR)) * latticeEnv βL βR y := by
  unfold latticeEnv toChiral
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hJeq : (x.1.2 : ℝ) = (y.1.2 : ℝ) := by rw [hx.1, hy.1]
  have hEdiff : y.1.1 - x.1.1 ≤ 2 := by
    have h1 := cell_len_le_two T j J
    linarith [hx.2.1, hy.2.2]
  have hpi : 0 < π := Real.pi_pos
  have hsum : 0 < βL + βR := by linarith
  have hdiff_eq :
      2 * π * (βL + βR) + -2 * π * (βL * ((y.1.1 + (y.1.2 : ℝ)) / 2) + βR * ((y.1.1 - (y.1.2 : ℝ)) / 2)) -
      (-2 * π * (βL * ((x.1.1 + (x.1.2 : ℝ)) / 2) + βR * ((x.1.1 - (x.1.2 : ℝ)) / 2))) =
      π * (βL + βR) * (2 - (y.1.1 - x.1.1)) := by
    rw [hJeq]; ring
  have hnonneg : 0 ≤ π * (βL + βR) * (2 - (y.1.1 - x.1.1)) := by
    have : 0 ≤ 2 - (y.1.1 - x.1.1) := by linarith
    positivity
  linarith

/-! ## Section 2: Row disintegration and lifting -/

/-- The `J`-th spin row slice `{x ∈ LatticeCone T | x.J = J}` (clopen in `LatticeCone T`). -/
def rowSlice (T : ℝ) (J : ℤ) : Set (LatticeCone T) :=
  {x : LatticeCone T | x.1.2 = J}

lemma isClosed_rowSlice (T : ℝ) (J : ℤ) : IsClosed (rowSlice T J) :=
  isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

lemma measurableSet_rowSlice (T : ℝ) (J : ℤ) : MeasurableSet (rowSlice T J) :=
  (isClosed_rowSlice T J).measurableSet

lemma rowSlice_disjoint (T : ℝ) : Pairwise (Function.onFun Disjoint (rowSlice T)) := by
  intro J₁ J₂ hne
  change Disjoint (rowSlice T J₁) (rowSlice T J₂)
  rw [Set.disjoint_left]
  intro x h1 h2
  exact hne (h1.symm.trans h2)

lemma iUnion_rowSlice (T : ℝ) : (⋃ J : ℤ, rowSlice T J) = Set.univ := by
  ext x; simp [rowSlice]

/-- The `J`-th row energy measure on `ℝ` obtained from a measure on `LatticeCone T`. -/
noncomputable def rowMeasure {T : ℝ} (μ : Measure (LatticeCone T)) (J : ℤ) : Measure ℝ :=
  (μ.restrict (rowSlice T J)).map (fun x : LatticeCone T => x.1.1)

/-- Lift an energy measure `ν : Measure ℝ` to spin row `J` of `LatticeCone T`. -/
noncomputable def liftRowMeasure (T : ℝ) (J : ℤ) (ν : Measure ℝ) : Measure (LatticeCone T) :=
  (ν.map (fun E : ℝ => (E, J))).comap Subtype.val

lemma measurable_energy (T : ℝ) : Measurable (fun x : LatticeCone T => x.1.1) :=
  measurable_fst.comp measurable_subtype_coe

lemma measurable_pairRow (J : ℤ) : Measurable (fun E : ℝ => (E, J)) :=
  measurable_id.prodMk measurable_const

lemma rowMeasure_apply {T : ℝ} (μ : Measure (LatticeCone T)) (J : ℤ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    rowMeasure μ J A = μ ({x : LatticeCone T | x.1.1 ∈ A} ∩ rowSlice T J) := by
  unfold rowMeasure
  rw [Measure.map_apply (measurable_energy T) hA,
    Measure.restrict_apply ((measurable_energy T) hA)]
  rfl

lemma liftRowMeasure_apply (T : ℝ) (J : ℤ) (ν : Measure ℝ) {A : Set (LatticeCone T)}
    (hA : MeasurableSet A) :
    liftRowMeasure T J ν A = ν {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ A} := by
  unfold liftRowMeasure
  have hemb := measurableEmbedding_latticeConeVal T
  rw [hemb.comap_apply, Measure.map_apply (measurable_pairRow J) (hemb.measurableSet_image.mpr hA)]
  congr 1
  ext E
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hxA, hxval⟩
    have hmem : (E, J) ∈ latticeConeSet T := hxval ▸ x.2
    refine ⟨hmem, ?_⟩
    have hxeq : x = ⟨(E, J), hmem⟩ := Subtype.ext hxval
    rwa [← hxeq]
  · rintro ⟨hmem, hxA⟩
    exact ⟨⟨(E, J), hmem⟩, hxA, rfl⟩

lemma liftRowMeasure_compl_rowSlice (T : ℝ) (J : ℤ) (ν : Measure ℝ) :
    liftRowMeasure T J ν (rowSlice T J)ᶜ = 0 := by
  rw [liftRowMeasure_apply T J ν (measurableSet_rowSlice T J).compl]
  have hemp : {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ (rowSlice T J)ᶜ} = ∅ := by
    ext E; simp [rowSlice]
  rw [hemp, measure_empty]

lemma liftRowMeasure_add (T : ℝ) (J : ℤ) (ν₁ ν₂ : Measure ℝ) :
    liftRowMeasure T J (ν₁ + ν₂) = liftRowMeasure T J ν₁ + liftRowMeasure T J ν₂ := by
  ext A hA
  rw [add_apply, liftRowMeasure_apply T J _ hA, liftRowMeasure_apply T J _ hA,
    liftRowMeasure_apply T J _ hA, add_apply]

lemma liftRowMeasure_smul (T : ℝ) (J : ℤ) (c : ℝ≥0∞) (ν : Measure ℝ) :
    liftRowMeasure T J (c • ν) = c • liftRowMeasure T J ν := by
  ext A hA
  rw [smul_apply, smul_eq_mul, liftRowMeasure_apply T J _ hA, liftRowMeasure_apply T J _ hA,
    smul_apply, smul_eq_mul]

lemma liftRowMeasure_mono (T : ℝ) (J : ℤ) {ν₁ ν₂ : Measure ℝ} (h : ν₁ ≤ ν₂) :
    liftRowMeasure T J ν₁ ≤ liftRowMeasure T J ν₂ := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [liftRowMeasure_apply T J _ hA, liftRowMeasure_apply T J _ hA]
  exact h _

lemma liftRowMeasure_restrict_eq (T : ℝ) (J : ℤ) (ν : Measure ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    liftRowMeasure T J (ν.restrict S) =
      (liftRowMeasure T J ν).restrict {x : LatticeCone T | x.1.1 ∈ S} := by
  ext A hA
  have hSm : MeasurableSet {x : LatticeCone T | x.1.1 ∈ S} := (measurable_energy T) hS
  rw [Measure.restrict_apply hA, liftRowMeasure_apply T J _ hA,
    liftRowMeasure_apply T J _ (hA.inter hSm)]
  have hset_meas : MeasurableSet {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ A} := by
    have hemb := measurableEmbedding_latticeConeVal T
    have heq : {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ A} =
        (fun E : ℝ => (E, J)) ⁻¹' (Subtype.val '' A) := by
      ext E; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨hmem, hx⟩; exact ⟨⟨(E, J), hmem⟩, hx, rfl⟩
      · rintro ⟨x, hx, hxval⟩
        have hmem : (E, J) ∈ latticeConeSet T := hxval ▸ x.2
        exact ⟨hmem, by convert hx using 1; exact Subtype.ext hxval.symm⟩
    rw [heq]
    exact (measurable_pairRow J) (hemb.measurableSet_image.mpr hA)
  rw [Measure.restrict_apply hset_meas]
  congr 1
  ext E
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hmem, hxA⟩, hES⟩; exact ⟨hmem, hxA, hES⟩
  · rintro ⟨hmem, hxA, hES⟩; exact ⟨⟨hmem, hxA⟩, hES⟩

/-- Lifting `rowMeasure μ J` recovers `μ.restrict (rowSlice T J)`. -/
lemma liftRowMeasure_rowMeasure {T : ℝ} (μ : Measure (LatticeCone T)) (J : ℤ) :
    liftRowMeasure T J (rowMeasure μ J) = μ.restrict (rowSlice T J) := by
  ext A hA
  have hemb := measurableEmbedding_latticeConeVal T
  have hset_meas : MeasurableSet {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ A} := by
    have heq : {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ A} =
        (fun E : ℝ => (E, J)) ⁻¹' (Subtype.val '' A) := by
      ext E; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨hmem, hx⟩; exact ⟨⟨(E, J), hmem⟩, hx, rfl⟩
      · rintro ⟨x, hx, hxval⟩
        have hmem : (E, J) ∈ latticeConeSet T := hxval ▸ x.2
        exact ⟨hmem, by convert hx using 1; exact Subtype.ext hxval.symm⟩
    rw [heq]
    exact (measurable_pairRow J) (hemb.measurableSet_image.mpr hA)
  rw [liftRowMeasure_apply T J _ hA, rowMeasure_apply μ J hset_meas,
    Measure.restrict_apply hA]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, rowSlice]
  constructor
  · rintro ⟨⟨hmem, hxA⟩, hxJ⟩
    have hxeq : x = ⟨(x.1.1, J), hmem⟩ := Subtype.ext (Prod.ext rfl hxJ)
    exact ⟨hxeq ▸ hxA, hxJ⟩
  · rintro ⟨hxA, hxJ⟩
    have hmem : (x.1.1, J) ∈ latticeConeSet T := by
      have : (x.1.1, J) = x.1 := Prod.ext rfl hxJ.symm
      rw [this]; exact x.2
    have hxeq : ⟨(x.1.1, J), hmem⟩ = x := Subtype.ext (Prod.ext rfl hxJ.symm)
    exact ⟨⟨hmem, hxeq.symm ▸ hxA⟩, hxJ⟩

lemma liftRowMeasure_univ_eq {T : ℝ} (J : ℤ) {ν : Measure ℝ}
    (hsupp : ν {E : ℝ | (E, J) ∈ latticeConeSet T}ᶜ = 0) :
    liftRowMeasure T J ν Set.univ = ν Set.univ := by
  rw [liftRowMeasure_apply T J ν MeasurableSet.univ]
  have heq : {E : ℝ | ∃ _ : (E, J) ∈ latticeConeSet T, True} =
      {E : ℝ | (E, J) ∈ latticeConeSet T} := by ext E; simp
  simp only [Set.mem_univ, heq]
  have hm : MeasurableSet {E : ℝ | (E, J) ∈ latticeConeSet T} :=
    (measurable_pairRow J) (measurableSet_latticeConeSet T)
  have hsplit := measure_add_measure_compl (μ := ν) hm
  rw [hsupp, add_zero] at hsplit
  exact hsplit

lemma liftRowMeasure_dirac {T : ℝ} (J : ℤ) {E : ℝ} (hE : (E, J) ∈ latticeConeSet T) :
    liftRowMeasure T J (Measure.dirac E) = Measure.dirac ⟨(E, J), hE⟩ := by
  ext A hA
  rw [liftRowMeasure_apply T J _ hA, Measure.dirac_apply' _ hA]
  have hemb := measurableEmbedding_latticeConeVal T
  have hset_meas : MeasurableSet {E' : ℝ | ∃ h : (E', J) ∈ latticeConeSet T, ⟨(E', J), h⟩ ∈ A} := by
    have heq : {E' : ℝ | ∃ h : (E', J) ∈ latticeConeSet T, ⟨(E', J), h⟩ ∈ A} =
        (fun E' : ℝ => (E', J)) ⁻¹' (Subtype.val '' A) := by
      ext E'; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨hmem, hx⟩; exact ⟨⟨(E', J), hmem⟩, hx, rfl⟩
      · rintro ⟨x, hx, hxval⟩
        have hmem : (E', J) ∈ latticeConeSet T := hxval ▸ x.2
        exact ⟨hmem, by convert hx using 1; exact Subtype.ext hxval.symm⟩
    rw [heq]
    exact (measurable_pairRow J) (hemb.measurableSet_image.mpr hA)
  rw [Measure.dirac_apply' _ hset_meas]
  by_cases hmem : ⟨(E, J), hE⟩ ∈ A
  · simp [hmem, hE]
  · simp [hmem]

lemma liftRowMeasure_finsetSum {ι : Type} [Fintype ι] (T : ℝ) (J : ℤ) (ν : ι → Measure ℝ) :
    liftRowMeasure T J (∑ i : ι, ν i) = ∑ i : ι, liftRowMeasure T J (ν i) := by
  classical
  refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
  · ext A hA; simp [liftRowMeasure_apply T J _ hA]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, liftRowMeasure_add, ih]

/-- Lifting an integer atomic measure on `[L_{k,J}, B]` yields an integer atomic measure on
`rowCell T j J`. -/
lemma liftRowMeasure_isIntAtomicOn {T : ℝ} {j : ℕ} {J : ℤ} {σ : Measure ℝ}
    (hσ : ShellSetup.IsIntAtomicOn (Set.Icc (rowLower T j J) (T + ((j + 2 : ℕ) : ℝ))) σ) :
    ShellSetup.IsIntAtomicOn (rowCell T j J) (liftRowMeasure T J σ) := by
  obtain ⟨κ, hfin, x, d, hd, rfl⟩ := hσ
  have hmem : ∀ k : κ, (x k, J) ∈ latticeConeSet T := fun k =>
    ⟨(rowLower_ge_abs T j J).trans (hd k).2.1, (rowLower_ge_T T j J).trans (hd k).2.1⟩
  refine ⟨κ, hfin, fun k => ⟨(x k, J), hmem k⟩, d, fun k => ⟨(hd k).1, rfl, (hd k).2⟩, ?_⟩
  rw [liftRowMeasure_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [liftRowMeasure_smul, liftRowMeasure_dirac J (hmem k)]

/-- Countable row decomposition of any measure on `LatticeCone T`. -/
lemma measure_eq_tsum_rowSlice {T : ℝ} (μ : Measure (LatticeCone T)) {A : Set (LatticeCone T)}
    (hA : MeasurableSet A) :
    μ A = ∑' J : ℤ, μ (A ∩ rowSlice T J) := by
  have hcov : A = ⋃ J : ℤ, A ∩ rowSlice T J := by
    rw [← Set.inter_iUnion, iUnion_rowSlice, Set.inter_univ]
  have hdisj : Pairwise (Function.onFun Disjoint fun J : ℤ => A ∩ rowSlice T J) :=
    fun J₁ J₂ hne => (rowSlice_disjoint T hne).mono Set.inter_subset_right Set.inter_subset_right
  conv_lhs => rw [hcov]
  exact measure_iUnion hdisj fun J => hA.inter (measurableSet_rowSlice T J)

/-- Integral transfer between a lifted row measure and the underlying energy measure on `ℝ`. -/
lemma integral_liftRowMeasure {T : ℝ} (J : ℤ) {ν : Measure ℝ}
    (hsupp : ν {E : ℝ | (E, J) ∈ latticeConeSet T}ᶜ = 0)
    {f : ℝ × ℤ → ℝ} (hf : Measurable f) :
    ∫ x, f x.1 ∂(liftRowMeasure T J ν) = ∫ E, f (E, J) ∂ν := by
  have hemb := measurableEmbedding_latticeConeVal T
  have hmap_supp : (ν.map (fun E : ℝ => (E, J))) (latticeConeSet T)ᶜ = 0 := by
    rw [Measure.map_apply (measurable_pairRow J) (measurableSet_latticeConeSet T).compl]
    exact hsupp
  have hmap_eq : (liftRowMeasure T J ν).map Subtype.val = ν.map (fun E : ℝ => (E, J)) := by
    unfold liftRowMeasure
    rw [hemb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem
      ((measure_eq_zero_iff_ae_notMem.1 hmap_supp).mono fun _ hp => not_not.mp hp)
  have h1 : ∫ x, f x.1 ∂(liftRowMeasure T J ν) =
      ∫ p, f p ∂((liftRowMeasure T J ν).map Subtype.val) :=
    (integral_map hemb.measurable.aemeasurable hf.aestronglyMeasurable).symm
  rw [h1, hmap_eq, integral_map (measurable_pairRow J).aemeasurable hf.aestronglyMeasurable]

/-! ## Section 3: Pre-repair lattice cell step across all active rows -/

/-- The pre-repair cell-step package for Theorem INT-6 (`int:int-spin`) at stage `j`
(paper step `k = j + 1`, `B_k = T + (j + 1)`, `B = T + (j + 2)`).

Records:
- the finite family of active rows `J ∈ activeRows T j`,
- the per-row mass adjustment `α J ∈ [0, 1/8)` and positive integer mass `Ntot J`,
- the row energy measures `μ_row J, σ_row J : Measure ℝ` feeding directly into Package 5's
  Poincare kernel (`Kernel.Defs`, `Kernel.BasicBound`, `Kernel.MomentBound`) and band repair
  (`BandRepair.Buffer`, `BandRepair.Neumann`),
- the lifted cone measures `μ_cell J, σ_cell J : Measure (LatticeCone T)` discharging every
  non-repair field of `ShellSetup.CellStep`, plus the paper's `9/4` summed TV bound. -/
structure LatticePreRepairStep (T δ : ℝ) (j m : ℕ)
    (lam ρ ν0 : Measure (LatticeCone T)) where
  α : ℤ → ℝ
  Ntot : ℤ → ℕ
  μ_row : ℤ → Measure ℝ
  σ_row : ℤ → Measure ℝ
  μ_cell : ℤ → Measure (LatticeCone T)
  σ_cell : ℤ → Measure (LatticeCone T)
  α_mem : ∀ J ∈ activeRows T j, 0 ≤ α J ∧ α J < 1 / 8
  Ntot_pos : ∀ J ∈ activeRows T j, 1 ≤ Ntot J
  μ_cell_eq : ∀ J ∈ activeRows T j, μ_cell J = liftRowMeasure T J (μ_row J)
  σ_cell_eq : ∀ J ∈ activeRows T j, σ_cell J = liftRowMeasure T J (σ_row J)
  μ_row_fin : ∀ J ∈ activeRows T j, IsFiniteMeasure (μ_row J)
  σ_row_fin : ∀ J ∈ activeRows T j, IsFiniteMeasure (σ_row J)
  -- Non-repair `ShellSetup.CellStep` conditions:
  cell_closed : ∀ J ∈ activeRows T j, IsClosed (rowCell T j J)
  cell_sub : ∀ J ∈ activeRows T j,
    rowCell T j J ⊆ closure (latticeΩ T (j + 2)) \ latticeΩ T j
  sigma_atomic : ∀ J ∈ activeRows T j, ShellSetup.IsIntAtomicOn (rowCell T j J) (σ_cell J)
  mu_supp : ∀ J ∈ activeRows T j,
    μ_cell J (rowCell T j J ∩ (latticeShell T j ∪ latticeShell T (j + 1)))ᶜ = 0
  mass : ∀ J ∈ activeRows T j, σ_cell J (rowCell T j J) = μ_cell J (rowCell T j J)
  mu_le : ∑ J ∈ activeRows T j, μ_cell J ≤ lam
  shell_vanish : ShellSetup.LEOn (latticeShell T j) lam (∑ J ∈ activeRows T j, μ_cell J)
  shell_reserve :
    ShellSetup.LEOn (latticeShell T (j + 1))
      (∑ J ∈ activeRows T j, μ_cell J + ENNReal.ofReal ((5 / 8) * δ) • ρ) lam
  comparison : ∀ J ∈ activeRows T j, ∀ βL βR : ℝ, 0 < βL → 0 < βR →
    ∀ x ∈ rowCell T j J, ∀ y ∈ rowCell T j J,
      latticeEnv βL βR x ≤ Real.exp (2 * π * (βL + βR)) * latticeEnv βL βR y
  -- Package 5 repair & exterior-estimate inputs:
  row_ae_band_σ : ∀ J ∈ activeRows T j,
    ∀ᵐ E' ∂(σ_row J), |(J : ℝ)| ≤ E' ∧ E' ≤ T + ((j + 2 : ℕ) : ℝ)
  row_ae_band_μ : ∀ J ∈ activeRows T j,
    ∀ᵐ E' ∂(μ_row J), |(J : ℝ)| ≤ E' ∧ E' ≤ T + ((j + 2 : ℕ) : ℝ)
  row_cone_supp_σ : ∀ J ∈ activeRows T j,
    σ_row J {E : ℝ | (E, J) ∈ latticeConeSet T}ᶜ = 0
  row_cone_supp_μ : ∀ J ∈ activeRows T j,
    μ_row J {E : ℝ | (E, J) ∈ latticeConeSet T}ᶜ = 0
  row_mass_eq : ∀ J ∈ activeRows T j, σ_row J Set.univ = μ_row J Set.univ
  row_mass_real_eq : ∀ J ∈ activeRows T j, (σ_row J).real Set.univ = (μ_row J).real Set.univ
  row_poly_moments : ∀ J ∈ activeRows T j, ∀ P : ℝ[X], P.degree < m →
    ∫ E', P.eval E' ∂(σ_row J) = ∫ E', P.eval E' ∂(μ_row J)
  row_power_moments : ∀ J ∈ activeRows T j, ∀ k : ℕ, k < m →
    ∫ E', E' ^ k ∂(σ_row J) = ∫ E', E' ^ k ∂(μ_row J)
  /-- Summed total variation bound `∑_{|J|<B_k} ‖η_{k,J}‖_TV ≤ (9/4) ν⁰({E ≤ B})`
  (`integrality_lattice.tex`, line 202). -/
  sum_tv_le :
    ∑ J ∈ activeRows T j, ((σ_row J).real Set.univ + (μ_row J).real Set.univ) ≤
      (9 / 4 : ℝ) * ν0.real {x : LatticeCone T | x.1.1 ≤ T + ((j + 2 : ℕ) : ℝ)}

private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, add_apply, ih]

/-- **Lattice pre-repair cell step** (`integrality_lattice.tex`, lines 187--204, 222):
assembles per-row integer mass adjustment (`MassAdjust`) and per-row affine Chebyshev atomisation
(`RowAtom`) across all active spin rows `|J| < B_k = T + (j + 1)`, under any cumulative shell
budget `θ ∈ [0, 1/8]` (covering both the default `2^{-k-3}` and INT-6's `1/(8k(k+1))`). -/
theorem lattice_pre_repair_step {T δ θ W0 : ℝ} {j m : ℕ}
    (hδ0 : 0 < δ) (hθle : θ ≤ 1 / 8) (hm : 1 ≤ m)
    (hW0 : 640 * (m : ℝ) ^ 2 ≤ W0)
    {lam ρ ν0 : Measure (LatticeCone T)}
    (hres_le : ENNReal.ofReal δ • ρ ≤ ν0)
    (hν0_fin : ν0 {x : LatticeCone T | x.1.1 ≤ T + ((j + 2 : ℕ) : ℝ)} < ∞)
    (hlam_le : lam ≤ ν0 + ENNReal.ofReal (θ * δ) • ρ)
    (hlam_sh : ShellSetup.LEOn (latticeShell T j) (ENNReal.ofReal ((5 / 8) * δ) • ρ) lam)
    (hlam_tail : ShellSetup.LEOn (latticeΩ T (j + 1))ᶜ (ENNReal.ofReal ((1 - θ) * δ) • ρ) lam)
    (hfloor : ∀ J ∈ activeRows T j,
      ENNReal.ofReal W0 • volume.restrict (Set.Icc (-1 : ℝ) 1) ≤
        ((ENNReal.ofReal ((1 / 8) * δ) • rowMeasure ρ J).restrict
          (Set.Ico (rowLower T j J) (T + ((j + 2 : ℕ) : ℝ)))).map
            (toUnit (rowLower T j J) (T + ((j + 2 : ℕ) : ℝ)))) :
    Nonempty (LatticePreRepairStep T δ j m lam ρ ν0) := by
  classical
  set Bk : ℝ := T + ((j + 1 : ℕ) : ℝ) with hBk_def
  set B : ℝ := T + ((j + 2 : ℕ) : ℝ) with hB_def
  set bandSet : Set (LatticeCone T) := {x : LatticeCone T | x.1.1 ≤ B} with hband_def
  have hband_meas : MeasurableSet bandSet :=
    measurableSet_le (measurable_energy T) measurable_const
  -- `lam ≤ (9/8) • ν0`
  have hlam_98 : lam ≤ ENNReal.ofReal (9 / 8 : ℝ) • ν0 := by
    have h1 : ENNReal.ofReal (θ * δ) • ρ ≤ ENNReal.ofReal (1 / 8 : ℝ) • ν0 := by
      calc ENNReal.ofReal (θ * δ) • ρ
          ≤ ENNReal.ofReal ((1 / 8 : ℝ) * δ) • ρ :=
            Measure.le_iff'.2 fun A => by
              simp only [smul_apply, smul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hθle hδ0.le)) zero_le
        _ = ENNReal.ofReal (1 / 8 : ℝ) • (ENNReal.ofReal δ • ρ) := by
            rw [smul_smul, ENNReal.ofReal_mul (by norm_num)]
        _ ≤ ENNReal.ofReal (1 / 8 : ℝ) • ν0 := smul_measure_mono _ hres_le
    calc lam ≤ ν0 + ENNReal.ofReal (θ * δ) • ρ := hlam_le
      _ ≤ ν0 + ENNReal.ofReal (1 / 8 : ℝ) • ν0 := add_le_add le_rfl h1
      _ = ENNReal.ofReal (9 / 8 : ℝ) • ν0 := by
          have h98 : ENNReal.ofReal (9 / 8 : ℝ) = 1 + ENNReal.ofReal (1 / 8 : ℝ) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
          rw [h98, add_smul, one_smul]
  have hlam_band_fin : lam bandSet < ∞ :=
    lt_of_le_of_lt (hlam_98 bandSet) (by
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν0_fin)
  have hρ_band_fin : (ENNReal.ofReal δ • ρ) bandSet < ∞ :=
    lt_of_le_of_lt (hres_le bandSet) hν0_fin
  -- Helper: row extraction and atomisation for each `J ∈ activeRows T j`
  have hW0_gt1 : 1 < W0 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  let lam_sh : ℤ → Measure ℝ := fun J =>
    (rowMeasure lam J).restrict (Set.Ico (rowLower T j J) Bk)
  let res_sh : ℤ → Measure ℝ := fun J =>
    (ENNReal.ofReal δ • rowMeasure ρ J).restrict (Set.Ico (rowLower T j J) Bk)
  let res_buf : ℤ → Measure ℝ := fun J =>
    (ENNReal.ofReal δ • rowMeasure ρ J).restrict (Set.Ico Bk B)
  have hrow_smul : ∀ (c : ℝ) (J : ℤ),
      rowMeasure (ENNReal.ofReal c • ρ) J = ENNReal.ofReal c • rowMeasure ρ J := fun c J => by
    ext A hA
    simp only [rowMeasure_apply _ J hA, smul_apply, smul_eq_mul]
  have hfin_lam_sh : ∀ J ∈ activeRows T j, IsFiniteMeasure (lam_sh J) := fun J _ => by
    refine ⟨?_⟩
    simp only [lam_sh, Measure.restrict_apply_univ,
      rowMeasure_apply lam J measurableSet_Ico]
    refine lt_of_le_of_lt (measure_mono ?_) hlam_band_fin
    intro x hx
    have hlt : x.1.1 < Bk := hx.1.2
    show x.1.1 ≤ B
    dsimp [Bk, B] at hlt ⊢; push_cast at hlt ⊢; linarith
  have hfin_res_buf : ∀ J ∈ activeRows T j, IsFiniteMeasure (res_buf J) := fun J _ => by
    refine ⟨?_⟩
    simp only [res_buf, Measure.restrict_apply_univ, smul_apply, smul_eq_mul,
      rowMeasure_apply ρ J measurableSet_Ico]
    refine lt_of_le_of_lt ?_ hρ_band_fin
    rw [smul_apply, smul_eq_mul]
    gcongr
    intro x hx
    exact hx.1.2.le
  have hfin_res_full : ∀ J ∈ activeRows T j,
      IsFiniteMeasure ((ENNReal.ofReal ((1 / 8) * δ) • rowMeasure ρ J).restrict
        (Set.Ico (rowLower T j J) B)) := fun J _ => by
    refine ⟨?_⟩
    simp only [Measure.restrict_apply_univ, smul_apply, smul_eq_mul,
      rowMeasure_apply ρ J measurableSet_Ico]
    rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    refine lt_of_le_of_lt ?_ hρ_band_fin
    rw [smul_apply, smul_eq_mul]
    gcongr
    intro x hx
    exact hx.1.2.le
  have hbuf_gt : ∀ J ∈ activeRows T j, 1 < (1 / 8 : ℝ) * (res_buf J).real Set.univ := fun J hJ => by
    have hLBk : rowLower T j J < Bk := rowLower_lt_Bk hJ
    have hbuf_len : 1 ≤ B - Bk := by dsimp [B, Bk]; push_cast; linarith
    have hcell_len : B - rowLower T j J ≤ 2 := cell_len_le_two T j J
    let ν := (ENNReal.ofReal ((1 / 8) * δ) • rowMeasure ρ J).restrict (Set.Ico (rowLower T j J) B)
    have : IsFiniteMeasure ν := hfin_res_full J hJ
    have hgt := buffer_mass_gt_one_of_rescaled_floor hLBk hbuf_len hcell_len hW0_gt1 (hfloor J hJ)
    have heq : ν.real (Set.Ico Bk B) = (1 / 8 : ℝ) * (res_buf J).real Set.univ := by
      have hinter : Set.Ico Bk B ∩ Set.Ico (rowLower T j J) B = Set.Ico Bk B :=
        Set.inter_eq_left.mpr (Set.Ico_subset_Ico_left hLBk.le)
      simp only [ν, res_buf, Measure.real, Measure.restrict_apply measurableSet_Ico,
        Measure.restrict_apply_univ, hinter, smul_apply, smul_eq_mul]
      rw [ENNReal.ofReal_mul (by norm_num), mul_assoc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
    rwa [heq] at hgt
  have hsh_floor : ∀ J ∈ activeRows T j,
      ENNReal.ofReal (1 / 8 : ℝ) • res_sh J ≤ lam_sh J := fun J _ => by
    refine Measure.le_iff.2 fun A hA => ?_
    simp only [res_sh, lam_sh, smul_apply, smul_eq_mul, Measure.restrict_apply hA,
      rowMeasure_apply _ J (hA.inter measurableSet_Ico)]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    have hsub : {x : LatticeCone T | x.1.1 ∈ A ∩ Set.Ico (rowLower T j J) Bk} ∩ rowSlice T J ⊆
        latticeShell T j := fun x ⟨hxA, _⟩ => by
      rw [mem_latticeShell_iff]
      exact ⟨(rowLower_ge_Bj T j J).trans hxA.2.1, hxA.2.2⟩
    have hmeas : MeasurableSet
        ({x : LatticeCone T | x.1.1 ∈ A ∩ Set.Ico (rowLower T j J) Bk} ∩ rowSlice T J) :=
      ((measurable_energy T) (hA.inter measurableSet_Ico)).inter (measurableSet_rowSlice T J)
    calc ENNReal.ofReal ((1 / 8 : ℝ) * δ) *
          ρ ({x : LatticeCone T | x.1.1 ∈ A ∩ Set.Ico (rowLower T j J) Bk} ∩ rowSlice T J)
        ≤ ENNReal.ofReal ((5 / 8 : ℝ) * δ) *
          ρ ({x : LatticeCone T | x.1.1 ∈ A ∩ Set.Ico (rowLower T j J) Bk} ∩ rowSlice T J) :=
          mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (by nlinarith)) zero_le
      _ ≤ lam ({x : LatticeCone T | x.1.1 ∈ A ∩ Set.Ico (rowLower T j J) Bk} ∩ rowSlice T J) :=
          hlam_sh _ hmeas hsub
  have hres_sum_eq : ∀ J ∈ activeRows T j,
      ENNReal.ofReal (1 / 8 : ℝ) • (res_sh J + res_buf J) =
        (ENNReal.ofReal ((1 / 8) * δ) • rowMeasure ρ J).restrict
          (Set.Ico (rowLower T j J) B) := fun J hJ => by
    have hLBk : rowLower T j J ≤ Bk := (rowLower_lt_Bk hJ).le
    have hBkB : Bk ≤ B := by dsimp [B, Bk]; push_cast; linarith
    ext A hA
    simp only [res_sh, res_buf, smul_apply, smul_eq_mul, add_apply, Measure.restrict_apply hA]
    rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    have hdisj : Disjoint (A ∩ Set.Ico (rowLower T j J) Bk) (A ∩ Set.Ico Bk B) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2.2, h2.2.1]
    have hunion : (A ∩ Set.Ico (rowLower T j J) Bk) ∪ (A ∩ Set.Ico Bk B) =
        A ∩ Set.Ico (rowLower T j J) B := by
      rw [← Set.inter_union_distrib_left, Set.Ico_union_Ico_eq_Ico hLBk hBkB]
    rw [← measure_union hdisj (hA.inter measurableSet_Ico), hunion]
  have hsupp_sh : ∀ J : ℤ, lam_sh J (Set.Ico (rowLower T j J) Bk)ᶜ = 0 := fun J => by
    simp [lam_sh]
  have hsupp_buf : ∀ J : ℤ, res_buf J (Set.Ico Bk B)ᶜ = 0 := fun J => by
    simp [res_buf]
  -- Extract and atomise each active row `J ∈ activeRows T j`
  have hBkB : Bk ≤ B := by dsimp [B, Bk]; push_cast; linarith
  have hextract : ∀ J (hJ : J ∈ activeRows T j),
      letI := hfin_lam_sh J hJ
      letI := hfin_res_buf J hJ
      let E := row_extract_mass_adjust (rowLower_lt_Bk hJ).le hBkB
        (hsupp_sh J) (hsupp_buf J) (hbuf_gt J hJ)
      Nonempty (RowAtomData (rowLower T j J) B m E.μ) := fun J hJ => by
    have := hfin_lam_sh J hJ
    have := hfin_res_buf J hJ
    exact row_extract_and_atomize (rowLower_lt_Bk hJ) hBkB hm (hsupp_sh J) (hsupp_buf J)
      (hsh_floor J hJ) (hbuf_gt J hJ) hW0 (by rw [hres_sum_eq J hJ]; exact hfloor J hJ)
  -- Choose `RowExtractData` and `RowAtomData` for each `J ∈ activeRows T j`
  let E_of : ∀ J (hJ : J ∈ activeRows T j), RowExtractData (rowLower T j J) Bk B (lam_sh J) (res_buf J) :=
    fun J hJ =>
      letI := hfin_lam_sh J hJ
      letI := hfin_res_buf J hJ
      row_extract_mass_adjust (rowLower_lt_Bk hJ).le hBkB (hsupp_sh J) (hsupp_buf J) (hbuf_gt J hJ)
  let A_of : ∀ J (hJ : J ∈ activeRows T j), RowAtomData (rowLower T j J) B m (E_of J hJ).μ :=
    fun J hJ => Classical.choice (hextract J hJ)
  let α : ℤ → ℝ := fun J => if hJ : J ∈ activeRows T j then (E_of J hJ).α else 0
  let Ntot : ℤ → ℕ := fun J => if hJ : J ∈ activeRows T j then (E_of J hJ).Ntot else 0
  let μ_row : ℤ → Measure ℝ := fun J => if hJ : J ∈ activeRows T j then (E_of J hJ).μ else 0
  let σ_row : ℤ → Measure ℝ := fun J => if hJ : J ∈ activeRows T j then (A_of J hJ).σ else 0
  let μ_cell : ℤ → Measure (LatticeCone T) := fun J => liftRowMeasure T J (μ_row J)
  let σ_cell : ℤ → Measure (LatticeCone T) := fun J => liftRowMeasure T J (σ_row J)
  -- Helper: lifted `lam_sh J` and `res_buf J`
  have hlift_lam_sh : ∀ J ∈ activeRows T j,
      liftRowMeasure T J (lam_sh J) = lam.restrict (latticeShell T j ∩ rowSlice T J) := fun J _ => by
    dsimp [lam_sh]
    rw [liftRowMeasure_restrict_eq T J _ measurableSet_Ico, liftRowMeasure_rowMeasure,
      Measure.restrict_restrict
        (show MeasurableSet {x : LatticeCone T | x.1.1 ∈ Set.Ico (rowLower T j J) Bk} from
          (measurable_energy T) measurableSet_Ico)]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_latticeShell_iff, rowSlice]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hxJ⟩
      exact ⟨⟨(rowLower_ge_Bj T j J).trans hlo, hhi⟩, hxJ⟩
    · rintro ⟨⟨hBj, hBk⟩, hxJ⟩
      refine ⟨⟨?_, hBk⟩, hxJ⟩
      unfold rowLower
      exact max_le hBj (hxJ ▸ x.2.1)
  have hlift_res_buf : ∀ J ∈ activeRows T j,
      liftRowMeasure T J (res_buf J) =
        (ENNReal.ofReal δ • ρ).restrict (latticeShell T (j + 1) ∩ rowSlice T J) := fun J _ => by
    dsimp [res_buf]
    rw [← hrow_smul δ J, liftRowMeasure_restrict_eq T J _ measurableSet_Ico,
      liftRowMeasure_rowMeasure,
      Measure.restrict_restrict
        (show MeasurableSet {x : LatticeCone T | x.1.1 ∈ Set.Ico Bk B} from
          (measurable_energy T) measurableSet_Ico)]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, mem_latticeShell_iff, rowSlice,
      hBk_def, hB_def]
  have hμ_cell_decomp : ∀ J (hJ : J ∈ activeRows T j),
      μ_cell J = lam.restrict (latticeShell T j ∩ rowSlice T J) +
        ENNReal.ofReal (1 / 8 + α J) •
          (ENNReal.ofReal δ • ρ).restrict (latticeShell T (j + 1) ∩ rowSlice T J) := fun J hJ => by
    dsimp [μ_cell, μ_row, α]
    simp only [hJ, ↓reduceDIte]
    rw [(E_of J hJ).μ_eq, liftRowMeasure_add, liftRowMeasure_smul,
      hlift_lam_sh J hJ, hlift_res_buf J hJ]
  -- Compare `μ_cell J` with `lam` on `rowSlice T J`
  have hμ_cell_le_row : ∀ J ∈ activeRows T j, μ_cell J ≤ lam.restrict (rowSlice T J) := fun J hJ => by
    rw [hμ_cell_decomp J hJ]
    refine Measure.le_iff.2 fun A hA => ?_
    have hdisj : Disjoint (latticeShell T j) (latticeShell T (j + 1)) := by
      rw [Set.disjoint_left]
      intro x h1 h2
      rw [mem_latticeShell_iff] at h1 h2
      linarith [h1.2, h2.1]
    have h1 : (A ∩ (latticeShell T j ∩ rowSlice T J)) ∪
        (A ∩ (latticeShell T (j + 1) ∩ rowSlice T J)) ⊆ A ∩ rowSlice T J := by
      intro x hx
      rcases hx with ⟨hA, _, hxJ⟩ | ⟨hA, _, hxJ⟩ <;> exact ⟨hA, hxJ⟩
    have hdisjA : Disjoint (A ∩ (latticeShell T j ∩ rowSlice T J))
        (A ∩ (latticeShell T (j + 1) ∩ rowSlice T J)) :=
      hdisj.mono (fun _ h => h.2.1) (fun _ h => h.2.1)
    have hbuf_le : ENNReal.ofReal (1 / 8 + α J) *
        (ENNReal.ofReal δ • ρ) (A ∩ (latticeShell T (j + 1) ∩ rowSlice T J)) ≤
        lam (A ∩ (latticeShell T (j + 1) ∩ rowSlice T J)) := by
      have hαlt : α J < 1 / 8 := by dsimp [α]; simp only [hJ, ↓reduceDIte]; exact (E_of J hJ).α_lt
      have hα0 : 0 ≤ α J := by dsimp [α]; simp only [hJ, ↓reduceDIte]; exact (E_of J hJ).α_nonneg
      rw [smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
      have hcoef : (1 / 8 + α J) * δ ≤ (1 - θ) * δ := by nlinarith
      have hsub : A ∩ (latticeShell T (j + 1) ∩ rowSlice T J) ⊆ (latticeΩ T (j + 1))ᶜ :=
        fun _ hx => hx.2.1.2
      have hmA : MeasurableSet (A ∩ (latticeShell T (j + 1) ∩ rowSlice T J)) :=
        hA.inter ((measurableSet_latticeShell T (j + 1)).inter (measurableSet_rowSlice T J))
      calc ENNReal.ofReal ((1 / 8 + α J) * δ) * ρ (A ∩ (latticeShell T (j + 1) ∩ rowSlice T J))
          ≤ ENNReal.ofReal ((1 - θ) * δ) * ρ (A ∩ (latticeShell T (j + 1) ∩ rowSlice T J)) :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoef) zero_le
        _ ≤ lam (A ∩ (latticeShell T (j + 1) ∩ rowSlice T J)) := hlam_tail _ hmA hsub
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    calc lam (A ∩ (latticeShell T j ∩ rowSlice T J)) +
          ENNReal.ofReal (1 / 8 + α J) *
            (ENNReal.ofReal δ • ρ) (A ∩ (latticeShell T (j + 1) ∩ rowSlice T J))
        ≤ lam (A ∩ (latticeShell T j ∩ rowSlice T J)) +
          lam (A ∩ (latticeShell T (j + 1) ∩ rowSlice T J)) := add_le_add le_rfl hbuf_le
      _ = lam ((A ∩ (latticeShell T j ∩ rowSlice T J)) ∪
            (A ∩ (latticeShell T (j + 1) ∩ rowSlice T J))) :=
          (measure_union hdisjA (hA.inter ((measurableSet_latticeShell T (j + 1)).inter
            (measurableSet_rowSlice T J)))).symm
      _ ≤ lam (A ∩ rowSlice T J) := measure_mono h1
  -- `∑ μ_cell ≤ lam`
  have hmu_le : ∑ J ∈ activeRows T j, μ_cell J ≤ lam := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [finset_sum_measure_apply, measure_eq_tsum_rowSlice lam hA]
    calc ∑ J ∈ activeRows T j, μ_cell J A
        ≤ ∑ J ∈ activeRows T j, lam (A ∩ rowSlice T J) :=
          Finset.sum_le_sum fun J hJ => by
            have := hμ_cell_le_row J hJ A
            rwa [Measure.restrict_apply hA] at this
      _ ≤ ∑' J : ℤ, lam (A ∩ rowSlice T J) := sum_le_tsum (activeRows T j)
  -- `shell_vanish`
  have hshell_vanish : ShellSetup.LEOn (latticeShell T j) lam (∑ J ∈ activeRows T j, μ_cell J) := by
    intro A hA hAs
    rw [finset_sum_measure_apply, measure_eq_tsum_rowSlice lam hA]
    have htsum_eq : ∑' J : ℤ, lam (A ∩ rowSlice T J) =
        ∑ J ∈ activeRows T j, lam (A ∩ rowSlice T J) := by
      refine tsum_eq_sum fun J hJ => ?_
      have hemp : A ∩ rowSlice T J = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxA hxJ
        have hxsh := (mem_latticeShell_iff).mp (hAs hxA)
        have hJlt : |(J : ℝ)| < Bk := lt_of_le_of_lt (hxJ ▸ x.2.1) hxsh.2
        exact hJ (mem_activeRows_iff.mpr hJlt)
      rw [hemp, measure_empty]
    rw [htsum_eq]
    refine Finset.sum_le_sum fun J hJ => ?_
    rw [hμ_cell_decomp J hJ, add_apply, Measure.restrict_apply hA]
    have hinter : A ∩ (latticeShell T j ∩ rowSlice T J) = A ∩ rowSlice T J := by
      ext x; simp only [Set.mem_inter_iff]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hAs h.1, h.2⟩⟩
    rw [hinter]
    exact le_self_add
  -- `shell_reserve`
  have hshell_reserve :
      ShellSetup.LEOn (latticeShell T (j + 1))
        (∑ J ∈ activeRows T j, μ_cell J + ENNReal.ofReal ((5 / 8) * δ) • ρ) lam := by
    intro A hA hAs
    rw [add_apply, finset_sum_measure_apply, smul_apply, smul_eq_mul,
      measure_eq_tsum_rowSlice ρ hA, measure_eq_tsum_rowSlice lam hA,
      ← ENNReal.tsum_mul_left]
    -- Rewrite finite sum as tsum over `ℤ` (0 outside `activeRows T j`)
    have hfin_tsum : ∑ J ∈ activeRows T j, μ_cell J A =
        ∑' J : ℤ, if J ∈ activeRows T j then μ_cell J A else 0 := by
      rw [tsum_eq_sum (s := activeRows T j) fun J hJ => by simp [hJ]]
      exact Finset.sum_congr rfl fun J hJ => by simp [hJ]
    rw [hfin_tsum, ← tsum_add]
    refine tsum_le_tsum fun J => ?_
    have hmAJ : MeasurableSet (A ∩ rowSlice T J) := hA.inter (measurableSet_rowSlice T J)
    have hAJ_tail : A ∩ rowSlice T J ⊆ (latticeΩ T (j + 1))ᶜ := fun x hx => (hAs hx.1).2
    by_cases hJ : J ∈ activeRows T j
    · simp only [hJ, ↓reduceIte]
      have hαlt : α J < 1 / 8 := by dsimp [α]; simp only [hJ, ↓reduceDIte]; exact (E_of J hJ).α_lt
      have hα0 : 0 ≤ α J := by dsimp [α]; simp only [hJ, ↓reduceDIte]; exact (E_of J hJ).α_nonneg
      rw [hμ_cell_decomp J hJ, add_apply, Measure.restrict_apply hA, smul_apply, smul_eq_mul,
        Measure.restrict_apply hA, smul_apply, smul_eq_mul]
      have hdisj0 : A ∩ (latticeShell T j ∩ rowSlice T J) = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxA hxsh _
        have h1 := mem_latticeShell_iff.mp (hAs hxA)
        have h2 := mem_latticeShell_iff.mp hxsh
        linarith [h1.1, h2.2]
      have hinter1 : A ∩ (latticeShell T (j + 1) ∩ rowSlice T J) = A ∩ rowSlice T J := by
        ext x; simp only [Set.mem_inter_iff]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hAs h.1, h.2⟩⟩
      rw [hdisj0, measure_empty, zero_add, hinter1, ← mul_assoc,
        ← ENNReal.ofReal_mul (by linarith), ← add_mul,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hcoef : (1 / 8 + α J) * δ + (5 / 8) * δ ≤ (1 - θ) * δ := by nlinarith
      calc ENNReal.ofReal ((1 / 8 + α J) * δ + (5 / 8) * δ) * ρ (A ∩ rowSlice T J)
          ≤ ENNReal.ofReal ((1 - θ) * δ) * ρ (A ∩ rowSlice T J) :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoef) zero_le
        _ ≤ lam (A ∩ rowSlice T J) := hlam_tail _ hmAJ hAJ_tail
    · simp only [hJ, ↓reduceIte, zero_add]
      have hcoef : (5 / 8 : ℝ) * δ ≤ (1 - θ) * δ := by nlinarith
      calc ENNReal.ofReal ((5 / 8 : ℝ) * δ) * ρ (A ∩ rowSlice T J)
          ≤ ENNReal.ofReal ((1 - θ) * δ) * ρ (A ∩ rowSlice T J) :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoef) zero_le
        _ ≤ lam (A ∩ rowSlice T J) := hlam_tail _ hmAJ hAJ_tail
  -- Support of `μ_row J` and `σ_row J` inside `latticeConeSet T`
  have hrow_cone_supp : ∀ J (hJ : J ∈ activeRows T j),
      μ_row J {E : ℝ | (E, J) ∈ latticeConeSet T}ᶜ = 0 ∧
      σ_row J {E : ℝ | (E, J) ∈ latticeConeSet T}ᶜ = 0 := fun J hJ => by
    have hsub : {E : ℝ | (E, J) ∈ latticeConeSet T}ᶜ ⊆ (Set.Icc (rowLower T j J) B)ᶜ := by
      intro E hE hmem
      exact hE ⟨(rowLower_ge_abs T j J).trans hmem.1, (rowLower_ge_T T j J).trans hmem.1⟩
    dsimp [μ_row, σ_row]
    simp only [hJ, ↓reduceDIte]
    exact ⟨measure_mono_null hsub (E_of J hJ).μ_supp_Icc,
      measure_mono_null hsub (A_of J hJ).supp⟩
  -- `mu_supp`
  have hmu_supp : ∀ J ∈ activeRows T j,
      μ_cell J (rowCell T j J ∩ (latticeShell T j ∪ latticeShell T (j + 1)))ᶜ = 0 := fun J hJ => by
    have hm : MeasurableSet (rowCell T j J ∩ (latticeShell T j ∪ latticeShell T (j + 1)))ᶜ :=
      ((isClosed_rowCell T j J).measurableSet.inter
        ((measurableSet_latticeShell T j).union (measurableSet_latticeShell T (j + 1)))).compl
    rw [liftRowMeasure_apply T J _ hm]
    have hsub : {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T,
        ⟨(E, J), h⟩ ∈ (rowCell T j J ∩ (latticeShell T j ∪ latticeShell T (j + 1)))ᶜ} ⊆
        (Set.Ico (rowLower T j J) B)ᶜ := by
      rintro E ⟨hmem, hnot⟩ hE
      apply hnot
      refine ⟨⟨rfl, hE.1, hE.2.le⟩, ?_⟩
      by_cases hlt : E < Bk
      · exact Or.inl ((mem_latticeShell_iff).mpr ⟨(rowLower_ge_Bj T j J).trans hE.1, hlt⟩)
      · exact Or.inr ((mem_latticeShell_iff).mpr ⟨not_lt.mp hlt, hE.2⟩)
    dsimp [μ_row]
    simp only [hJ, ↓reduceDIte]
    exact measure_mono_null hsub (E_of J hJ).μ_supp_Ico
  -- `mass`: `σ_cell J (rowCell T j J) = μ_cell J (rowCell T j J)`
  have hσ_cell_compl : ∀ J ∈ activeRows T j, σ_cell J (rowCell T j J)ᶜ = 0 := fun J hJ => by
    have hm := (isClosed_rowCell T j J).measurableSet.compl
    rw [liftRowMeasure_apply T J _ hm]
    have hsub : {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ (rowCell T j J)ᶜ} ⊆
        (Set.Icc (rowLower T j J) B)ᶜ := by
      rintro E ⟨_, hnot⟩ hE
      exact hnot ⟨rfl, hE.1, hE.2⟩
    dsimp [σ_row]
    simp only [hJ, ↓reduceDIte]
    exact measure_mono_null hsub (A_of J hJ).supp
  have hmass : ∀ J ∈ activeRows T j, σ_cell J (rowCell T j J) = μ_cell J (rowCell T j J) := fun J hJ => by
    have hm := (isClosed_rowCell T j J).measurableSet
    have h1 := measure_add_measure_compl (μ := σ_cell J) hm
    rw [hσ_cell_compl J hJ, add_zero] at h1
    have hμ_compl : μ_cell J (rowCell T j J)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr Set.inter_subset_left) (hmu_supp J hJ)
    have h2 := measure_add_measure_compl (μ := μ_cell J) hm
    rw [hμ_compl, add_zero] at h2
    rw [h1, h2]
    dsimp [σ_cell, μ_cell]
    rw [liftRowMeasure_univ_eq J (hrow_cone_supp J hJ).2,
      liftRowMeasure_univ_eq J (hrow_cone_supp J hJ).1]
    dsimp [σ_row, μ_row]
    simp only [hJ, ↓reduceDIte]
    exact (A_of J hJ).mass_eq
  -- Summed TV bound `≤ (9/4) ν0.real bandSet`
  have hsum_tv :
      ∑ J ∈ activeRows T j, ((σ_row J).real Set.univ + (μ_row J).real Set.univ) ≤
        (9 / 4 : ℝ) * ν0.real bandSet := by
    have hpair : ∀ J ∈ activeRows T j,
        (σ_row J).real Set.univ + (μ_row J).real Set.univ = 2 * (μ_cell J).real bandSet := fun J hJ => by
      have hcell_univ : μ_cell J bandSet = μ_row J Set.univ := by
        have hcompl : μ_cell J bandSetᶜ = 0 := by
          have hsub : bandSetᶜ ⊆ (rowCell T j J ∩ (latticeShell T j ∪ latticeShell T (j + 1)))ᶜ :=
            Set.compl_subset_compl.mpr (fun _ hx => hx.1.2.2)
          exact measure_mono_null hsub (hmu_supp J hJ)
        have hsplit := measure_add_measure_compl (μ := μ_cell J) hband_meas
        rw [hcompl, add_zero] at hsplit
        rw [hsplit]
        exact liftRowMeasure_univ_eq J (hrow_cone_supp J hJ).1
      have hreal : (μ_cell J).real bandSet = (μ_row J).real Set.univ :=
        congrArg ENNReal.toReal hcell_univ
      rw [hreal]
      dsimp [σ_row, μ_row]
      simp only [hJ, ↓reduceDIte]
      exact (A_of J hJ).pair_tv_eq
    rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum]
    have hfin_each : ∀ J ∈ activeRows T j, μ_cell J bandSet ≠ ⊤ := fun J hJ => by
      have hle : μ_cell J bandSet ≤ lam bandSet :=
        (hμ_cell_le_row J hJ bandSet).trans (Measure.restrict_le_self bandSet)
      exact (lt_of_le_of_lt hle hlam_band_fin).ne
    have hsum_real : ∑ J ∈ activeRows T j, (μ_cell J).real bandSet =
        (∑ J ∈ activeRows T j, μ_cell J).real bandSet := by
      simp only [Measure.real, finset_sum_measure_apply]
      rw [ENNReal.toReal_sum hfin_each]
    rw [hsum_real]
    have hle_lam : (∑ J ∈ activeRows T j, μ_cell J).real bandSet ≤ lam.real bandSet :=
      ENNReal.toReal_mono hlam_band_fin.ne (hmu_le bandSet)
    have hle_98 : lam.real bandSet ≤ (9 / 8 : ℝ) * ν0.real bandSet := by
      have hfin98 : (ENNReal.ofReal (9 / 8 : ℝ) • ν0) bandSet ≠ ⊤ := by
        simp only [smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne hν0_fin.ne
      have h1 := ENNReal.toReal_mono hfin98 (hlam_98 bandSet)
      simp only [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9 / 8)] at h1 ⊢
      exact h1
    linarith
  exact ⟨{
    α := α
    Ntot := Ntot
    μ_row := μ_row
    σ_row := σ_row
    μ_cell := μ_cell
    σ_cell := σ_cell
    α_mem := fun J hJ => by
      dsimp [α]; simp only [hJ, ↓reduceDIte]; exact ⟨(E_of J hJ).α_nonneg, (E_of J hJ).α_lt⟩
    Ntot_pos := fun J hJ => by
      dsimp [Ntot]; simp only [hJ, ↓reduceDIte]; exact (E_of J hJ).Ntot_pos
    μ_cell_eq := fun _ _ => rfl
    σ_cell_eq := fun _ _ => rfl
    μ_row_fin := fun J hJ => by
      dsimp [μ_row]; simp only [hJ, ↓reduceDIte]; exact (E_of J hJ).μ_fin
    σ_row_fin := fun J hJ => by
      dsimp [σ_row]; simp only [hJ, ↓reduceDIte]; exact (A_of J hJ).σ_fin
    cell_closed := fun J _ => isClosed_rowCell T j J
    cell_sub := fun J hJ => rowCell_subset_closure_diff hJ
    sigma_atomic := fun J hJ => by
      dsimp [σ_cell, σ_row]; simp only [hJ, ↓reduceDIte]
      exact liftRowMeasure_isIntAtomicOn (A_of J hJ).atomic
    mu_supp := hmu_supp
    mass := hmass
    mu_le := hmu_le
    shell_vanish := hshell_vanish
    shell_reserve := hshell_reserve
    comparison := fun J _ βL βR hL hR x hx y hy =>
      rowCell_envelope_comparison hL hR hx hy
    row_ae_band_σ := fun J hJ => by
      dsimp [σ_row]; simp only [hJ, ↓reduceDIte]
      exact (measure_eq_zero_iff_ae_notMem.1 (A_of J hJ).supp).mono fun E' hE' =>
        have hmem := not_not.mp hE'
        ⟨(rowLower_ge_abs T j J).trans hmem.1, hmem.2⟩
    row_ae_band_μ := fun J hJ => by
      dsimp [μ_row]; simp only [hJ, ↓reduceDIte]
      exact (measure_eq_zero_iff_ae_notMem.1 (E_of J hJ).μ_supp_Icc).mono fun E' hE' =>
        have hmem := not_not.mp hE'
        ⟨(rowLower_ge_abs T j J).trans hmem.1, hmem.2⟩
    row_cone_supp_σ := fun J hJ => (hrow_cone_supp J hJ).2
    row_cone_supp_μ := fun J hJ => (hrow_cone_supp J hJ).1
    row_mass_eq := fun J hJ => by
      dsimp [σ_row, μ_row]; simp only [hJ, ↓reduceDIte]; exact (A_of J hJ).mass_eq
    row_mass_real_eq := fun J hJ => by
      dsimp [σ_row, μ_row]; simp only [hJ, ↓reduceDIte]
      exact congrArg ENNReal.toReal (A_of J hJ).mass_eq
    row_poly_moments := fun J hJ P hP => by
      dsimp [σ_row, μ_row]; simp only [hJ, ↓reduceDIte]; exact (A_of J hJ).poly_moments P hP
    row_power_moments := fun J hJ k hk => by
      dsimp [σ_row, μ_row]; simp only [hJ, ↓reduceDIte]; exact (A_of J hJ).power_moments k hk
    sum_tv_le := hsum_tv
  }⟩

/-- Bridge to `ShellSetup.CellStep`: given a `ShellSetup (LatticeCone T)` matching the lattice
exhaustion, envelopes (`latticeEnv`), reserve `ρ`, and `δ`, together with per-row repairs
`(Rp, Rm)` satisfying the exterior support, `R_le`, and crossing-balance conditions,
`LatticePreRepairStep` discharges all remaining fields of `ShellSetup.CellStep` over the finite
index type `{J : ℤ // J ∈ activeRows T j}`.

(`ShellSetup.CellStep.R_le` uses the setup's budget `S.b j`, the paper's `b_{j+1}`; Theorem INT-6
takes `S.b = int6Budget`, `b_k = 1 / (8 k (k + 1))`.) -/
lemma LatticePreRepairStep.toCellStep {T δ : ℝ} {j m : ℕ}
    {lam ρ ν0 : Measure (LatticeCone T)}
    (P : LatticePreRepairStep T δ j m lam ρ ν0)
    (S : ShellSetup (LatticeCone T))
    (hΩ : S.Ω = latticeΩ T) (hρ : S.ρ = ρ) (hδ : S.δ = δ)
    (hcomp : ∀ (r : {J : ℤ // J ∈ activeRows T j}) (γ : S.Γ),
      ∀ x ∈ rowCell T j r.1, ∀ y ∈ rowCell T j r.1, S.e γ x ≤ S.C γ * S.e (S.γ' γ) y)
    {Rp Rm : {J : ℤ // J ∈ activeRows T j} → Measure (LatticeCone T)}
    (hRp_null : ∀ r, Rp r (S.Ω (j + 2)) = 0)
    (hRm_null : ∀ r, Rm r (S.Ω (j + 2)) = 0)
    (hR_le : ∑ r, (Rp r + Rm r) ≤ S.cm (S.b j))
    (hbalance : ∀ r α,
      ∫ x, S.K α x ∂P.σ_cell r.1 + ∫ x, S.K α x ∂Rp r =
      ∫ x, S.K α x ∂P.μ_cell r.1 + ∫ x, S.K α x ∂Rm r) :
    S.CellStep j lam (ι := {J : ℤ // J ∈ activeRows T j})
      (fun r => rowCell T j r.1) (fun r => P.μ_cell r.1) (fun r => P.σ_cell r.1) Rp Rm := by
  have hsh : ∀ k, S.shell k = latticeShell T k := fun k => by
    unfold ShellSetup.shell latticeShell; rw [hΩ]
  have hcm58 : S.cm (5 / 8) = ENNReal.ofReal ((5 / 8) * δ) • ρ := by
    unfold ShellSetup.cm; rw [hρ, hδ]
  have hsum_eq : (∑ r : {J : ℤ // J ∈ activeRows T j}, P.μ_cell r.1) =
      ∑ J ∈ activeRows T j, P.μ_cell J := by
    exact Finset.sum_coe_sort (activeRows T j) P.μ_cell
  exact {
    cell_closed := fun r => P.cell_closed r.1 r.2
    cell_sub := fun r => by rw [hΩ]; exact P.cell_sub r.1 r.2
    sigma_atomic := fun r => P.sigma_atomic r.1 r.2
    mu_supp := fun r => by rw [hsh j, hsh (j + 1)]; exact P.mu_supp r.1 r.2
    mass := fun r => P.mass r.1 r.2
    mu_le := by rw [hsum_eq]; exact P.mu_le
    shell_vanish := by rw [hsh j, hsum_eq]; exact P.shell_vanish
    shell_reserve := by rw [hsh (j + 1), hsum_eq, hcm58]; exact P.shell_reserve
    Rp_null := hRp_null
    Rm_null := hRm_null
    R_le := hR_le
    balance := hbalance
    comparison := hcomp
  }

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.rowCell_envelope_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.rowCell_envelope_comparison

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.lattice_pre_repair_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.lattice_pre_repair_step

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.toCellStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.toCellStep

end FormalResearch.ModularBootstrap.Integrality.Lattice
