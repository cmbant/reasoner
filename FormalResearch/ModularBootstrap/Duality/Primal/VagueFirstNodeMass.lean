module

public import FormalResearch.ModularBootstrap.Upper.Rigidity.SpectrumCorollary

/-!
# Full isolating-radius vague convergence at the first Airy node (`dsl:near-opt-mass`)

Problem-independent measure-theoretic input of `Proposition E'-M` (`dsl:near-opt-mass`): vague convergence to
`airyMeasure` gives convergence of open- and closed-window masses at `a₁` for every `0 < r < |a₁ - a₂|`.
Shared by the fixed-weight (`Duality/Primal/OneLevelMass`) and common-source (`Mixtures/SourceRigidity`) ports.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.FixedWeight

open FormalResearch.ModularBootstrap.Upper.Rigidity FormalResearch.Special

/-- For ANY radius `r ∈ (0, |a₁ - a₂|)` (not just `r < |a₁ - a₂|/2`), vague convergence to
`airyMeasure` gives convergence of both open-window and closed-window masses around `a₁` to
`airyNodeWeight 0 = Ai'(a₁)^{-2}`. -/
lemma vague_first_node_mass_of_lt {μ : ℕ → Measure ℝ} [∀ j, IsLocallyFiniteMeasure (μ j)]
    (hν : IsVagueLimit atTop μ airyMeasure) {r : ℝ} (hr : 0 < r)
    (hr_sep : r < |airyZero 1 - airyZero 2|) :
    Tendsto (fun j => (μ j (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop
      (𝓝 (airyNodeWeight 0)) ∧
    Tendsto (fun j => (μ j (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop
      (𝓝 (airyNodeWeight 0)) := by
  let a₁ : ℝ := airyZero 1
  let w₀ : ℝ := airyNodeWeight 0
  have hw₀ : 0 < w₀ := airyNodeWeight_pos 0
  let r₀ : ℝ := min (r / 2) (|airyZero 1 - airyZero 2| / 3)
  have h12 : airyZero 2 < airyZero 1 := airyZero_lt_of_lt le_rfl (by omega)
  have hr₀ : 0 < r₀ := lt_min (half_pos hr) (by rw [abs_of_pos (sub_pos.mpr h12)]; positivity)
  have hsep₀ : ∀ k, k ≠ 0 → 2 * r₀ ≤ |airyNode k - airyNode 0| := by
    intro k hk
    have h1 : airyNode k ≤ airyNode 1 := airyNode_strictAnti.antitone (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk))
    have h2 : airyNode 1 < airyNode 0 := airyNode_strictAnti zero_lt_one
    have hn1 : airyNode 1 = airyZero 2 := rfl
    have hn0 : airyNode 0 = airyZero 1 := airyNode_zero
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (lt_of_le_of_lt h1 h2))]
    have hdiff : airyZero 1 - airyZero 2 ≤ airyNode 0 - airyNode k := by
      rw [hn0, ← hn1]; linarith
    have habs : |airyZero 1 - airyZero 2| ≤ airyNode 0 - airyNode k := by
      rw [abs_of_pos (by rw [← hn0, ← hn1]; linarith)]; exact hdiff
    have hle : 2 * r₀ ≤ 2 * (|airyZero 1 - airyZero 2| / 3) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    linarith
  have hlow := vague_node_mass hν 0 hr₀ hsep₀
  rw [airyNode_zero] at hlow
  let r' : ℝ := (r + |airyZero 1 - airyZero 2|) / 2
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'sep : r' < |airyZero 1 - airyZero 2| := by dsimp [r']; linarith
  have hCU : Icc (a₁ - r) (a₁ + r) ⊆ Ioo (a₁ - r') (a₁ + r') := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hμA_U : airyMeasure (Ioo (a₁ - r') (a₁ + r')) ≤ ENNReal.ofReal w₀ := by
    unfold airyMeasure
    rw [Measure.sum_apply _ isOpen_Ioo.measurableSet]
    have hmem : airyNode 0 ∈ Ioo (a₁ - r') (a₁ + r') := by
      rw [airyNode_zero]; exact ⟨by linarith, by linarith⟩
    refine le_of_eq ?_
    rw [tsum_eq_single 0]
    · rw [smul_apply, Measure.dirac_apply_of_mem hmem, smul_eq_mul, mul_one]
    · intro k hk
      have hk1 : airyNode k ≤ airyNode 1 := airyNode_strictAnti.antitone (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk))
      have h2 : airyNode 1 < airyNode 0 := airyNode_strictAnti zero_lt_one
      have hn1 : airyNode 1 = airyZero 2 := rfl
      have hn0 : airyNode 0 = airyZero 1 := airyNode_zero
      have hnot : airyNode k ∉ Ioo (a₁ - r') (a₁ + r') := by
        intro hm
        have hd : |airyZero 1 - airyZero 2| = airyZero 1 - airyZero 2 :=
          abs_of_pos (by rw [← hn0, ← hn1]; linarith)
        have : a₁ - r' < airyNode k := hm.1
        dsimp [a₁] at this
        linarith [hd]
      simp [Measure.dirac_apply' _ isOpen_Ioo.measurableSet, Set.indicator, hnot]
  have hsub_lo : Icc (a₁ - r₀) (a₁ + r₀) ⊆ Ioo (a₁ - r) (a₁ + r) := fun u hu => by
    have hr₀_le : r₀ ≤ r / 2 := min_le_left _ _
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hsub_mid : Ioo (a₁ - r) (a₁ + r) ⊆ Icc (a₁ - r) (a₁ + r) := Ioo_subset_Icc_self
  have hlim_bd : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      w₀ - ε ≤ (μ j (Ioo (a₁ - r) (a₁ + r))).toReal ∧
      (μ j (Icc (a₁ - r) (a₁ + r))).toReal ≤ w₀ + ε := by
    intro ε hε
    have hup := vague_limsup_le hν isCompact_Icc isOpen_Ioo hCU hw₀.le hμA_U hε
    filter_upwards [hlow.eventually (lt_mem_nhds (by linarith : w₀ - ε < w₀)), hup] with j h1 h2
    have hfin1 : μ j (Ioo (a₁ - r) (a₁ + r)) < ∞ :=
      lt_of_le_of_lt (measure_mono hsub_mid) isCompact_Icc.measure_lt_top
    have hmono1 : (μ j (Icc (a₁ - r₀) (a₁ + r₀))).toReal ≤ (μ j (Ioo (a₁ - r) (a₁ + r))).toReal :=
      ENNReal.toReal_mono hfin1.ne (measure_mono hsub_lo)
    exact ⟨by linarith, h2⟩
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε => ?_, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  · filter_upwards [hlim_bd (ε / 2) (half_pos hε)] with j ⟨hj1, hj2⟩
    have hfin2 : μ j (Icc (a₁ - r) (a₁ + r)) < ∞ := isCompact_Icc.measure_lt_top
    have hmono2 : (μ j (Ioo (a₁ - r) (a₁ + r))).toReal ≤ (μ j (Icc (a₁ - r) (a₁ + r))).toReal :=
      ENNReal.toReal_mono hfin2.ne (measure_mono hsub_mid)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · filter_upwards [hlim_bd (ε / 2) (half_pos hε)] with j ⟨hj1, hj2⟩
    have hfin2 : μ j (Icc (a₁ - r) (a₁ + r)) < ∞ := isCompact_Icc.measure_lt_top
    have hmono2 : (μ j (Ioo (a₁ - r) (a₁ + r))).toReal ≤ (μ j (Icc (a₁ - r) (a₁ + r))).toReal :=
      ENNReal.toReal_mono hfin2.ne (measure_mono hsub_mid)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end FormalResearch.ModularBootstrap.FixedWeight
