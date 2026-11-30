module

public import FormalResearch.ModularBootstrap.Rigidity.HBVagueRecovery

/-!
# PM-3R, abstract part: occupancy of the prescribed atoms and the Step 5 contradiction

`paper: positive_mixtures.tex`, Theorem PM.12 (`pmix:rigidity`) (c), proof, Steps 4 and 5.

* `hbQuadMeasure_singleton`: the atom of `hbQuadMeasure D` at a node of `D.S` is its weight `ω_z > 0`.
* `hb_atom_tendsto`: if `μ_j → hbQuadMeasure D` vaguely and `μ_j` is carried by `HBPrescribedSupport`, the mass
  `μ_j({s_{j,z}})` of the prescribed atom tends to `ω_z` (`z ∈ D.S`, `z ≠ t_m`), so it is positive for large `j`.
* `hb_not_eventually_null`: no open neighbourhood of a node `z ∈ D.S` is eventually `μ_j`-null (Step 5).
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.FoldTip

/-- The atom of the quadrature measure at a node of `D.S` is `ofReal (ω_z)`, `ω_z = hbQuadWeight D z > 0`. -/
lemma hbQuadMeasure_singleton (D : ShellHBData) {z : ℝ} (hz : z ∈ D.S) :
    hbQuadMeasure D {z} = ENNReal.ofReal (hbQuadWeight D z) := by
  obtain ⟨n, rfl⟩ := mem_range_hbZeroEnum_of_mem_S D hz
  unfold hbQuadMeasure
  rw [Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single n]
  · simp
  · intro k hk
    have hne : hbZeroEnum D k ≠ hbZeroEnum D n := fun h =>
      hk ((hbZeroEnum_spec D).1.injective h)
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]

lemma hbQuadWeight_pos_of_mem (D : ShellHBData) {z : ℝ} (hz : z ∈ D.S) : 0 < hbQuadWeight D z := by
  obtain ⟨n, rfl⟩ := mem_range_hbZeroEnum_of_mem_S D hz
  exact hbQuadWeight_pos D n

lemma integral_eq_atom {m : Measure ℝ} {g : ℝ → ℝ} {x : ℝ}
    (hae : ∀ᵐ u ∂m, g u = Set.indicator {x} (fun _ => (1 : ℝ)) u) :
    ∫ u, g u ∂m = (m {x}).toReal := by
  rw [integral_congr_ae hae, integral_indicator_const _ (measurableSet_singleton _)]
  simp only [Measure.real, smul_eq_mul, mul_one]

lemma integral_atom_of_null {m : Measure ℝ} {g : ℝ → ℝ} {x : ℝ} {V : Set ℝ} (hg1 : g x = 1)
    (hg0 : ∀ u, u ∉ V → g u = 0) (hm : m (V \ {x}) = 0) : ∫ u, g u ∂m = (m {x}).toReal := by
  refine integral_eq_atom ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with u hu
  by_cases hx : u = x
  · subst hx; simp [hg1]
  · by_cases hV : u ∈ V
    · exact absurd ⟨hV, hx⟩ hu
    · simp [hg0 u hV, hx]

namespace HBPrescribedSupport

variable {μ : ℕ → Measure ℝ} {D : ShellHBData} (T : HBPrescribedSupport μ D)

/-- **Occupancy** (`pmix:rigidity`(c), Step 4): the mass of the prescribed atom tends to the node weight. -/
theorem hb_atom_tendsto [∀ j, IsLocallyFiniteMeasure (μ j)]
    (hv : IsVagueLimit atTop μ (hbQuadMeasure D)) {z : ℝ} (hz : z ∈ D.S) (hzt : z ≠ D.tm) :
    Tendsto (fun j => (μ j {T.s j z}).toReal) atTop (𝓝 (hbQuadWeight D z)) := by
  have hlf := isLocallyFiniteMeasure_hbQuadMeasure D
  set Tf : Finset ℝ := D.S.filter (· ≠ D.tm) with hTf
  obtain ⟨e, he, hle⟩ := exists_pos_le_finset (T := Tf)
    (fun z' => if z' = z then z - D.tm else |z' - z|) (fun z' hz' => by
      rw [hTf, Finset.mem_filter] at hz'
      by_cases h : z' = z
      · simp only [h, ite_true]
        exact sub_pos.2 (lt_of_le_of_ne (D.tm_min z hz) (Ne.symm hzt))
      · simp only [h, ite_false]
        exact abs_pos.2 (sub_ne_zero.2 h))
  set δ := e / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hzTf : z ∈ Tf := Finset.mem_filter.2 ⟨hz, hzt⟩
  have hze : e ≤ z - D.tm := by simpa using hle z hzTf
  have hother : ∀ z' ∈ D.S, z' ≠ D.tm → z' ≠ z → 4 * δ ≤ |z' - z| := fun z' h1 h2 h3 => by
    have := hle z' (Finset.mem_filter.2 ⟨h1, h2⟩)
    simp only [h3, ite_false] at this
    linarith
  obtain ⟨g, hgK, hgU, hgcs, hg01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_Icc : IsCompact (Icc (z - δ / 2) (z + δ / 2)))
    (isOpen_Ioo : IsOpen (Ioo (z - δ) (z + δ))).isClosed_compl
    (disjoint_compl_right_iff_subset.mpr fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hV : MeasurableSet (Ioo (z - δ) (z + δ) \ {z}) :=
    measurableSet_Ioo.diff (measurableSet_singleton _)
  have hg0 : ∀ u, u ∉ Ioo (z - δ) (z + δ) → g u = 0 := fun u hu => hgU hu
  have hg1 : g z = 1 := hgK ⟨by linarith, by linarith⟩
  have hνnull : hbQuadMeasure D (Ioo (z - δ) (z + δ) \ {z}) = 0 := by
    unfold hbQuadMeasure
    rw [Measure.sum_apply _ hV]
    refine tsum_eq_zero_iff.2 fun n => ?_
    have hzn : hbZeroEnum D n ∉ Ioo (z - δ) (z + δ) \ {z} := by
      rintro ⟨⟨h1, h2⟩, h3⟩
      have hN : airyPQN D.P D.Q ((hbZeroEnum D n : ℝ) : ℂ) = 0 :=
        (nodeZero_iff D (hbZeroEnum D n)).2 (((hbZeroEnum_spec D).2 (hbZeroEnum D n)).2 ⟨n, rfl⟩)
      by_cases hS : hbZeroEnum D n ∈ D.S
      · have hne : hbZeroEnum D n ≠ D.tm := fun h => by rw [h] at h1; linarith
        have := hother _ hS hne h3
        have h4 : |hbZeroEnum D n - z| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
        linarith
      · have := D.S_top _ hN hS D.tm D.tm_mem
        linarith
    simp [Measure.dirac_apply' _ hV, hzn]
  have hν : ∫ u, g u ∂(hbQuadMeasure D) = hbQuadWeight D z := by
    rw [integral_atom_of_null hg1 hg0 hνnull, hbQuadMeasure_singleton D hz,
      ENNReal.toReal_ofReal (hbQuadWeight_pos_of_mem D hz).le]
  rw [← hν]
  refine (hv g g.continuous hgcs).congr' ?_
  filter_upwards [T.σ_le δ hδ0, T.eventually_close (show 0 < δ / 2 by positivity)] with j h1 h2
  have hs := h2 z hz hzt
  rw [abs_lt] at hs
  have hsK : T.s j z ∈ Icc (z - δ / 2) (z + δ / 2) := by
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hnull : μ j (Ioo (z - δ) (z + δ) \ {T.s j z}) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [T.carried j] with u hu hmem
    obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hmem
    rcases hu with hu | ⟨z', hz', hzt', rfl⟩
    · linarith
    · by_cases hzz : z' = z
      · exact hu3 (by rw [hzz]; exact Set.mem_singleton _)
      · have h3 := hother z' hz' hzt' hzz
        have h4 := h2 z' hz' hzt'
        rw [abs_lt] at h4
        have h5 : 4 * δ ≤ |z' - z| := h3
        rcases abs_cases (z' - z) with ⟨h6, _⟩ | ⟨h6, _⟩ <;> linarith [h4.1, h4.2]
  exact integral_atom_of_null (hgK hsK) hg0 hnull

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.HBPrescribedSupport.hb_atom_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_atom_tendsto

/-- **Positive occupancy** (`pmix:rigidity`(c), Step 4): every prescribed atom carries positive mass for large `j`. -/
theorem hb_atom_eventually_pos [∀ j, IsLocallyFiniteMeasure (μ j)]
    (hv : IsVagueLimit atTop μ (hbQuadMeasure D)) {z : ℝ} (hz : z ∈ D.S) (hzt : z ≠ D.tm) :
    ∀ᶠ j in atTop, 0 < μ j {T.s j z} := by
  filter_upwards [(T.hb_atom_tendsto hv hz hzt).eventually
    (lt_mem_nhds (hbQuadWeight_pos_of_mem D hz))] with j hj
  refine pos_iff_ne_zero.2 fun h => ?_
  rw [h] at hj
  simp at hj

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.HBPrescribedSupport.hb_atom_eventually_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_atom_eventually_pos

end HBPrescribedSupport

/-- **Step 5 contradiction** (`pmix:rigidity`(c)): if `μ_j → hbQuadMeasure D` vaguely, no open neighbourhood of a
node `z ∈ D.S` is eventually `μ_j`-null (`ω_z > 0`). -/
theorem hb_not_eventually_null {μ : ℕ → Measure ℝ} [∀ j, IsLocallyFiniteMeasure (μ j)] {D : ShellHBData}
    (hv : IsVagueLimit atTop μ (hbQuadMeasure D)) {z : ℝ} (hz : z ∈ D.S) {U : Set ℝ} (hU : IsOpen U)
    (hzU : z ∈ U) : ¬ ∀ᶠ j in atTop, μ j U = 0 := by
  intro hnull
  have hlf := isLocallyFiniteMeasure_hbQuadMeasure D
  have h0 := vagueLimit_measure_eq_zero hv hU hnull
  have h1 : hbQuadMeasure D {z} ≤ hbQuadMeasure D U := measure_mono (singleton_subset_iff.2 hzU)
  rw [h0, hbQuadMeasure_singleton D hz] at h1
  exact (ENNReal.ofReal_pos.2 (hbQuadWeight_pos_of_mem D hz)).not_ge h1

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.hb_not_eventually_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_not_eventually_null

end FormalResearch.ModularBootstrap.Rigidity
