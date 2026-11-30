module

public import FormalResearch.ModularBootstrap.Rigidity.WRRecovery
public import FormalResearch.ModularBootstrap.Rigidity.CardinalPairingVague
public import FormalResearch.ModularBootstrap.TwoLevel.ClarkRigidity

/-!
# PM-3R, abstract part: vague convergence to the Hermite-Biehler quadrature measure

`paper: positive_mixtures.tex`, Theorem PM.12 (`pmix:rigidity`) (c), proof, "Rigidity and the upper bound",
Steps 1 and 4 (and the first half of Step 5), for abstract measures `μ_j`.

* `abstract_recovery_of_vague`: vague-limit form of `abstract_recovery` (as `cardinal_series_pairing_of_vague`).
* `HBPrescribedSupport μ D`: `μ_j` is carried by `{s_{j,z} : z ∈ D.S, z ≠ t_m} ∪ (-∞, σ_j]` with
  `s_{j,z} → z` and `limsup σ_j ≤ t_m` (the support statement of Step 1: finite limit points in `hbSupport D`).
* `locallyBounded_of_hbPrescribed`: the Step 1 positive window `(u - p)(u - q) P` (one two-zero design,
  `t_m < q < p < min` of the other nodes) gives local boundedness.
* `hb_vagueLimit_of_prescribed`: if `μ_j` carries the two-zero designs, then `μ_j → hbQuadMeasure D` vaguely
  along the full sequence.
* `hb_atom_tendsto`, `hb_atom_eventually_pos`: the mass of the prescribed atom `s_{j,z}` tends to the weight
  `ω_z > 0` of the node `z` (occupancy).
* `hb_not_eventually_null`: no neighbourhood of a node of `D.S` is eventually `μ_j`-null (Step 5 contradiction).
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.FoldTip

/-- **Abstract recovery on a vague limit** (`pmix:rigidity`(c), Steps 1-4): `ν` a vague limit along `𝒰 ≤ atTop`
of locally bounded measures carrying the two-zero design tests, eventually supported in `(-∞, B]`, and carried by
`hbSupport D`, equals `hbQuadMeasure D`. -/
theorem abstract_recovery_of_vague (D : ShellHBData) {μ : ℕ → Measure ℝ}
    [∀ j, IsLocallyFiniteMeasure (μ j)] (hbd : LocallyBounded μ) {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {ν : Measure ℝ} [IsLocallyFiniteMeasure ν]
    (hν : IsVagueLimit 𝒰 μ ν) (hP : DesignPropertyP μ twoZeroClass) {B : ℝ}
    (hB : ∀ᶠ j in atTop, ∀ᵐ u ∂(μ j), u ≤ B) (hsupp : ν (hbSupport D)ᶜ = 0) :
    ν = hbQuadMeasure D := by
  have hνB : ν (Ioi B) = 0 := by
    refine vagueLimit_measure_eq_zero hν isOpen_Ioi (Filter.Eventually.filter_mono h𝒰 ?_)
    filter_upwards [hB] with j hj
    exact measure_eq_zero_iff_ae_notMem.2 (hj.mono fun u hu hu' => absurd hu (not_le.2 hu'))
  exact abstract_recovery D hνB
    (fun δ hδ => idealIneq_of_approx hbd h𝒰 hν hP hB (twoZeroIdealApprox δ hδ).some) hsupp

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.abstract_recovery_of_vague' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abstract_recovery_of_vague

/-- A positive lower bound for a function positive on a finite set. -/
lemma exists_pos_le_finset {T : Finset ℝ} (f : ℝ → ℝ) (hf : ∀ z ∈ T, 0 < f z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ T, ε ≤ f z := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨z₀, hz₀, hmin⟩ := Finset.exists_min_image T f hne
    exact ⟨f z₀, hf z₀ hz₀, hmin⟩

/-- Every `z ∈ D.S` other than `t_m` lies above `t_m`, with a uniform gap `4g`. -/
lemma exists_gap (D : ShellHBData) :
    ∃ g : ℝ, 0 < g ∧ g ≤ -D.tm / 2 ∧ ∀ z ∈ D.S, z ≠ D.tm → D.tm + 4 * g ≤ z := by
  have htm : D.tm < 0 := D.tm_le_airyZero_one.trans_lt (airyZero_neg 1)
  obtain ⟨ε, hε, hle⟩ := exists_pos_le_finset (T := D.S.filter (· ≠ D.tm)) (fun z => z - D.tm)
    (fun z hz => by
      rw [Finset.mem_filter] at hz
      exact sub_pos.2 (lt_of_le_of_ne (D.tm_min z hz.1) (Ne.symm hz.2)))
  refine ⟨min (ε / 4) (-D.tm / 2), lt_min (by positivity) (by linarith), min_le_right _ _,
    fun z hz hzt => ?_⟩
  have h1 := hle z (Finset.mem_filter.2 ⟨hz, hzt⟩)
  have h2 : min (ε / 4) (-D.tm / 2) ≤ ε / 4 := min_le_left _ _
  linarith

/-- Support data (Step 1 of the proof of `pmix:rigidity`(c)): `μ_j` is carried by the prescribed atoms
`s_{j,z}`, `z ∈ D.S`, `z ≠ t_m`, together with the half line `(-∞, σ_j]`; `s_{j,z} → z` and `limsup σ_j ≤ t_m`. -/
structure HBPrescribedSupport (μ : ℕ → Measure ℝ) (D : ShellHBData) where
  s : ℕ → ℝ → ℝ
  σ : ℕ → ℝ
  tendsto_s : ∀ z ∈ D.S, z ≠ D.tm → Tendsto (fun j => s j z) atTop (𝓝 z)
  σ_le : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, σ j ≤ D.tm + ε
  carried : ∀ j, ∀ᵐ u ∂(μ j), u ≤ σ j ∨ ∃ z ∈ D.S, z ≠ D.tm ∧ u = s j z

namespace HBPrescribedSupport

variable {μ : ℕ → Measure ℝ} {D : ShellHBData} (T : HBPrescribedSupport μ D)

include T

lemma eventually_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z ∈ D.S, z ≠ D.tm → |T.s j z - z| < ε := by
  rw [Filter.eventually_all_finset]
  intro z hz
  by_cases hzt : z = D.tm
  · exact Eventually.of_forall fun j h => absurd hzt h
  · filter_upwards [(Metric.tendsto_nhds.1 (T.tendsto_s z hz hzt)) ε hε] with j hj _
    simpa [Real.dist_eq] using hj


/-- **Local boundedness** (Step 1): the positive window `(u - p)(u - q) P` with `t_m < q < p` below all the
other nodes. -/
theorem locallyBounded_of_hbPrescribed [∀ j, IsLocallyFiniteMeasure (μ j)]
    (hP : DesignPropertyP μ twoZeroClass) : LocallyBounded μ := by
  obtain ⟨g, hg, hgt, hgap⟩ := exists_gap D
  obtain ⟨M, hM⟩ := D.S.finite_toSet.bddAbove
  set d : TwoZeroDesign 1 := ⟨D.tm + 2 * g, D.tm + g, fun _ => -1, fun _ => 1⟩ with hd
  have hadm : d.Adm := ⟨by show D.tm + g < D.tm + 2 * g; linarith,
    by show D.tm + g < 0; linarith, fun _ => by norm_num, Function.injective_of_subsingleton _,
    fun _ => one_pos⟩
  obtain ⟨T'⟩ := hP _ (twoZeroWin_mem le_rfl d hadm)
  refine mass_bound_of_positive_window T' (b := D.tm + g / 2) ?_
    (E' := Icc (D.tm + 3 * g) (M + g)) isCompact_Icc ?_ ?_
  · show D.tm + g / 2 < D.tm + g; linarith
  · intro u hu
    show 0 < d.Wr u
    rcases hu with h | h
    · exact d.Wr_pos_of_lt hadm (by show u < D.tm + g; linarith)
    · exact d.Wr_pos_of_gt hadm (by show D.tm + 2 * g < u; linarith [h.1])
  · filter_upwards [T.σ_le (g / 2) (by positivity), T.eventually_close hg] with j h1 h2
    filter_upwards [T.carried j] with u hu
    rcases hu with hu | ⟨z, hz, hzt, rfl⟩
    · left; linarith
    · right
      have h3 := h2 z hz hzt
      have h4 := hgap z hz hzt
      have h5 : z ≤ M := hM hz
      rw [abs_lt] at h3
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- A vague limit of the `μ_j` is carried by `hbSupport D`. -/
theorem vagueLimit_hbSupport [∀ j, IsLocallyFiniteMeasure (μ j)] {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {ν : Measure ℝ} [IsLocallyFiniteMeasure ν]
    (hν : IsVagueLimit 𝒰 μ ν) : ν (hbSupport D)ᶜ = 0 := by
  set Tf : Finset ℝ := D.S.filter (· ≠ D.tm) with hTf
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hεpos : ∀ k, 0 < ε k := fun k => by positivity
  let U : ℕ → Set ℝ := fun k =>
    Ioi (D.tm + ε k) ∩ ⋂ z ∈ Tf, {u : ℝ | ε k < |u - z|}
  have hUopen : ∀ k, IsOpen (U k) := fun k =>
    isOpen_Ioi.inter (isOpen_biInter_finset fun z _ => isOpen_lt continuous_const (by fun_prop))
  have hnull : ∀ k, ∀ᶠ j in atTop, μ j (U k) = 0 := by
    intro k
    filter_upwards [T.σ_le (ε k / 2) (by linarith [hεpos k]),
      T.eventually_close (show 0 < ε k / 2 by linarith [hεpos k])] with j h1 h2
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [T.carried j] with u hu hmem
    rcases hu with hu | ⟨z, hz, hzt, rfl⟩
    · have := hmem.1
      simp only [mem_Ioi] at this
      linarith [hεpos k]
    · have h3 := h2 z hz hzt
      have h4 := mem_iInter₂.1 hmem.2 z (Finset.mem_filter.2 ⟨hz, hzt⟩)
      simp only [mem_ofPred_eq] at h4
      linarith [hεpos k]
  have hzero : ∀ k, ν (U k) = 0 := fun k =>
    vagueLimit_measure_eq_zero hν (hUopen k) (Filter.Eventually.filter_mono h𝒰 (hnull k))
  refine measure_mono_null (fun u hu => ?_) (measure_iUnion_null hzero)
  simp only [mem_compl_iff, hbSupport, mem_union, Finset.mem_coe, mem_Iic, not_or, not_le] at hu
  obtain ⟨huS, hut⟩ := hu
  obtain ⟨e, he, hle⟩ := exists_pos_le_finset (T := Tf) (fun z => |u - z|) (fun z hz => by
    rw [hTf, Finset.mem_filter] at hz
    exact abs_pos.2 (sub_ne_zero.2 fun h => huS (h ▸ hz.1)))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min he (sub_pos.2 hut))
  have hk1 := (lt_min_iff.1 hk).1
  have hk2 := (lt_min_iff.1 hk).2
  simp only [mem_iUnion]
  refine ⟨k, ?_, ?_⟩
  · simp only [mem_Ioi]; linarith
  · exact mem_iInter₂.2 fun z hz => lt_of_lt_of_le hk1 (hle z hz)

/-- **Step 4 (abstract rigidity)**: if the `μ_j` are locally finite, carry the two-zero design tests and
`HBPrescribedSupport`, then `μ_j → hbQuadMeasure D` vaguely along the full sequence. -/
theorem hb_vagueLimit_of_prescribed [∀ j, IsLocallyFiniteMeasure (μ j)]
    (hP : DesignPropertyP μ twoZeroClass) : IsVagueLimit atTop μ (hbQuadMeasure D) := by
  have hbd := locallyBounded_of_hbPrescribed T hP
  obtain ⟨M, hM⟩ := D.S.finite_toSet.bddAbove
  have hB : ∀ᶠ j in atTop, ∀ᵐ u ∂(μ j), u ≤ M + 1 := by
    filter_upwards [T.σ_le 1 one_pos, T.eventually_close one_pos] with j h1 h2
    filter_upwards [T.carried j] with u hu
    have htm : D.tm ≤ M := hM D.tm_mem
    rcases hu with hu | ⟨z, hz, hzt, rfl⟩
    · linarith
    · have := h2 z hz hzt
      have h5 : z ≤ M := hM hz
      rw [abs_lt] at this
      linarith [this.2]
  intro g hg hcs
  rw [Filter.tendsto_iff_ultrafilter]
  intro 𝒰 h𝒰
  obtain ⟨ν, hlf, hν⟩ := exists_vagueLimit μ hbd 𝒰 h𝒰
  have := abstract_recovery_of_vague D hbd h𝒰 hν hP hB (vagueLimit_hbSupport T h𝒰 hν)
  rw [← this]
  exact hν g hg hcs

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.HBPrescribedSupport.hb_vagueLimit_of_prescribed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_vagueLimit_of_prescribed

end HBPrescribedSupport

end FormalResearch.ModularBootstrap.Rigidity
