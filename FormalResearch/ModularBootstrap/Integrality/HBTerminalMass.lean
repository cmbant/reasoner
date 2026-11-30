module

public import FormalResearch.ModularBootstrap.Rigidity.HBOccupancy

/-!
# Terminal-node mass of a vague limit at a Hermite-Biehler datum (`int:hb-reserve`, terminal atom)

`integrality.tex`, Theorem INT-2HB (`int:hb-reserve`), proof: "the normalised mass near the terminal node `t_m`
tends to `ω_m`". If `μ_j → hbQuadMeasure D` vaguely (`pmix:rigidity`(c), `src_hb_vagueLimit`), then for every
small window around `t_m` the `μ_j`-mass is eventually within `ε` of `ω_{t_m} = hbQuadWeight D t_m`
(Portmanteau bounds from two bump functions; only `t_m` is a node in the window).

* `exists_isolating_radius`: `t_m` is the only zero of `N` in some window `(t_m - r, t_m + r)`.
* `hb_terminal_mass`: the two-sided window bounds.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.ModularBootstrap.Rigidity
  FormalResearch.ModularBootstrap.FoldTip

/-- The terminal node `t_m` of a Hermite-Biehler datum is isolated among the zeros of `N`. -/
lemma exists_isolating_radius (D : ShellHBData) :
    ∃ r : ℝ, 0 < r ∧ ∀ n, hbZeroEnum D n ∈ Ioo (D.tm - r) (D.tm + r) → hbZeroEnum D n = D.tm := by
  obtain ⟨n0, hn0⟩ := mem_range_hbZeroEnum_of_mem_S D D.tm_mem
  obtain ⟨g, hg, -, hgap⟩ := exists_gap D
  have hanti : StrictAnti (hbZeroEnum D) := (hbZeroEnum_spec D).1
  have hnext : hbZeroEnum D (n0 + 1) < D.tm := by
    rw [← hn0]; exact hanti (Nat.lt_succ_self n0)
  refine ⟨min (4 * g) (D.tm - hbZeroEnum D (n0 + 1)), lt_min (by linarith) (by linarith), fun n hn => ?_⟩
  have hr1 : min (4 * g) (D.tm - hbZeroEnum D (n0 + 1)) ≤ 4 * g := min_le_left _ _
  have hr2 : min (4 * g) (D.tm - hbZeroEnum D (n0 + 1)) ≤ D.tm - hbZeroEnum D (n0 + 1) := min_le_right _ _
  obtain ⟨hn1, hn2⟩ := hn
  rcases lt_trichotomy n n0 with h | h | h
  · exfalso
    have hgt : D.tm < hbZeroEnum D n := by rw [← hn0]; exact hanti h
    have hN : airyPQN D.P D.Q ((hbZeroEnum D n : ℝ) : ℂ) = 0 :=
      (nodeZero_iff D (hbZeroEnum D n)).2 (((hbZeroEnum_spec D).2 (hbZeroEnum D n)).2 ⟨n, rfl⟩)
    by_cases hS : hbZeroEnum D n ∈ D.S
    · have := hgap _ hS hgt.ne'
      linarith
    · have := D.S_top _ hN hS D.tm D.tm_mem
      linarith
  · rw [h, hn0]
  · exfalso
    have hle : hbZeroEnum D n ≤ hbZeroEnum D (n0 + 1) := hanti.antitone (by omega)
    linarith

/-- Nodes of `D.S` other than `t_m` lie outside the isolating window. -/
lemma not_mem_isolating_of_mem_S (D : ShellHBData) {r : ℝ}
    (hiso : ∀ n, hbZeroEnum D n ∈ Ioo (D.tm - r) (D.tm + r) → hbZeroEnum D n = D.tm)
    {z : ℝ} (hz : z ∈ D.S) (hzt : z ≠ D.tm) : z ∉ Ioo (D.tm - r) (D.tm + r) := by
  obtain ⟨n, rfl⟩ := mem_range_hbZeroEnum_of_mem_S D hz
  exact fun h => hzt (hiso n h)

/-- **Terminal-node mass** (`int:hb-reserve`, terminal atom): if `μ_j → hbQuadMeasure D` vaguely, then for every
`0 < δ < r` the `μ_j`-mass of the window `(t_m - δ, t_m + δ)` is eventually at least `ω_{t_m} - ε`, and that of
the closed window at most `ω_{t_m} + ε`. -/
theorem hb_terminal_mass {μ : ℕ → Measure ℝ} [∀ j, IsLocallyFiniteMeasure (μ j)] {D : ShellHBData}
    (hv : IsVagueLimit atTop μ (hbQuadMeasure D)) :
    ∃ r : ℝ, 0 < r ∧ (∀ n, hbZeroEnum D n ∈ Ioo (D.tm - r) (D.tm + r) → hbZeroEnum D n = D.tm) ∧
      ∀ δ : ℝ, 0 < δ → δ < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      hbQuadWeight D D.tm - ε ≤ (μ j (Ioo (D.tm - δ) (D.tm + δ))).toReal ∧
      (μ j (Icc (D.tm - δ) (D.tm + δ))).toReal ≤ hbQuadWeight D D.tm + ε := by
  obtain ⟨r, hr, hiso⟩ := exists_isolating_radius D
  refine ⟨r, hr, hiso, fun δ hδ hδr ε hε => ?_⟩
  have hlf := isLocallyFiniteMeasure_hbQuadMeasure D
  have hω := hbQuadWeight_pos_of_mem D D.tm_mem
  have hnull : hbQuadMeasure D (Ioo (D.tm - r) (D.tm + r) \ {D.tm}) = 0 := by
    have hV : MeasurableSet (Ioo (D.tm - r) (D.tm + r) \ {D.tm}) :=
      measurableSet_Ioo.diff (measurableSet_singleton _)
    unfold hbQuadMeasure
    rw [Measure.sum_apply _ hV]
    refine tsum_eq_zero_iff.2 fun n => ?_
    have hzn : hbZeroEnum D n ∉ Ioo (D.tm - r) (D.tm + r) \ {D.tm} := fun ⟨h1, h2⟩ =>
      h2 (hiso n h1)
    simp [Measure.dirac_apply' _ hV, hzn]
  -- the limit integral of a bump supported in the isolating window
  have hlim : ∀ φ : ℝ → ℝ, φ D.tm = 1 → (∀ u, u ∉ Ioo (D.tm - r) (D.tm + r) → φ u = 0) →
      ∫ u, φ u ∂(hbQuadMeasure D) = hbQuadWeight D D.tm := fun φ h1 h0 => by
    rw [integral_atom_of_null h1 h0 hnull, hbQuadMeasure_singleton D D.tm_mem,
      ENNReal.toReal_ofReal hω.le]
  have hint : ∀ {φ : ℝ → ℝ}, Continuous φ → HasCompactSupport φ → ∀ j, Integrable φ (μ j) :=
    fun hφ hs j => hφ.integrable_of_hasCompactSupport hs
  refine Eventually.and ?_ ?_
  · -- lower bound
    obtain ⟨φ, hφK, hφU, hφcs, hφ01⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_singleton : IsCompact ({D.tm} : Set ℝ))
      (isOpen_Ioo : IsOpen (Ioo (D.tm - δ) (D.tm + δ))).isClosed_compl
      (disjoint_compl_right_iff_subset.mpr fun u hu => by
        rw [mem_singleton_iff] at hu; subst hu; exact ⟨by linarith, by linarith⟩)
    have hφtm : φ D.tm = 1 := hφK rfl
    have hφ0 : ∀ u, u ∉ Ioo (D.tm - r) (D.tm + r) → φ u = 0 := fun u hu =>
      hφU fun ⟨h1, h2⟩ => hu ⟨by linarith, by linarith⟩
    have hL := hlim φ hφtm hφ0
    have hT := hv φ φ.continuous hφcs
    rw [hL] at hT
    filter_upwards [hT.eventually (lt_mem_nhds (show hbQuadWeight D D.tm - ε < hbQuadWeight D D.tm by
      linarith))] with j hj
    refine hj.le.trans ?_
    have hfin : μ j (Ioo (D.tm - δ) (D.tm + δ)) < ∞ :=
      (isCompact_Icc : IsCompact (Icc (D.tm - δ) (D.tm + δ))).measure_lt_top.trans_le' (measure_mono Ioo_subset_Icc_self)
    calc ∫ u, φ u ∂(μ j) ≤ ∫ u, (Ioo (D.tm - δ) (D.tm + δ)).indicator (fun _ => (1 : ℝ)) u ∂(μ j) := by
          refine integral_mono (hint φ.continuous hφcs j) ?_ fun u => ?_
          · exact (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const hfin.ne)
          · by_cases hu : u ∈ Ioo (D.tm - δ) (D.tm + δ)
            · simpa [hu] using (hφ01 u).2
            · simp [hu, hφU hu]
      _ = (μ j (Ioo (D.tm - δ) (D.tm + δ))).toReal := by
          rw [integral_indicator_const _ measurableSet_Ioo]; simp [Measure.real]
  · -- upper bound
    set δ' : ℝ := (δ + r) / 2 with hδ'
    have hδδ' : δ < δ' := by rw [hδ']; linarith
    have hδ'r : δ' < r := by rw [hδ']; linarith
    obtain ⟨φ, hφK, hφU, hφcs, hφ01⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_Icc : IsCompact (Icc (D.tm - δ) (D.tm + δ)))
      (isOpen_Ioo : IsOpen (Ioo (D.tm - δ') (D.tm + δ'))).isClosed_compl
      (disjoint_compl_right_iff_subset.mpr fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hφtm : φ D.tm = 1 := hφK ⟨by linarith, by linarith⟩
    have hφ0 : ∀ u, u ∉ Ioo (D.tm - r) (D.tm + r) → φ u = 0 := fun u hu =>
      hφU fun ⟨h1, h2⟩ => hu ⟨by linarith, by linarith⟩
    have hL := hlim φ hφtm hφ0
    have hT := hv φ φ.continuous hφcs
    rw [hL] at hT
    filter_upwards [hT.eventually (gt_mem_nhds (show hbQuadWeight D D.tm < hbQuadWeight D D.tm + ε by
      linarith))] with j hj
    refine le_trans ?_ hj.le
    have hfin : μ j (Icc (D.tm - δ) (D.tm + δ)) < ∞ := isCompact_Icc.measure_lt_top
    calc (μ j (Icc (D.tm - δ) (D.tm + δ))).toReal
        = ∫ u, (Icc (D.tm - δ) (D.tm + δ)).indicator (fun _ => (1 : ℝ)) u ∂(μ j) := by
          rw [integral_indicator_const _ measurableSet_Icc]; simp [Measure.real]
      _ ≤ ∫ u, φ u ∂(μ j) := by
          refine integral_mono ((integrable_indicator_iff measurableSet_Icc).2
            (integrableOn_const hfin.ne)) (hint φ.continuous hφcs j) fun u => ?_
          by_cases hu : u ∈ Icc (D.tm - δ) (D.tm + δ)
          · simp [hu, hφK hu]
          · simp [hu, (hφ01 u).1]

/-- info: 'FormalResearch.ModularBootstrap.Integrality.hb_terminal_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_terminal_mass

end FormalResearch.ModularBootstrap.Integrality
