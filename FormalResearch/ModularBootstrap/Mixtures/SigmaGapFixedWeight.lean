module

public import FormalResearch.ModularBootstrap.Mixtures.HBTheoremSeq
public import FormalResearch.ModularBootstrap.Mixtures.HbSrcBridge
public import FormalResearch.ModularBootstrap.Upper.Rigidity.SpectrumCorollaryPaper

/-!
# `sr:Sigma` and `sr:cor` for every crossing sequence satisfying (Gap), at every `FixedWeightProblem`

Source: `CFT/modular_bootstrap/paper/spectral_rigidity.tex`, Theorem `Sigma` (`sr:Sigma`), Corollary `sr:cor`;
`virasoro_two_level.tex`, Theorem HB (`gt:hb`) (1), "near-optimal crossing measures".

In the paper "near-optimal" is the hypothesis `(Gap)`: `liminf_j (τ_j - T_*(c_j)) / c_j^{1/3} ≥ 0`
(`GapCondition`).  The earlier Lean forms (`sigma_unconditional_probW`, `sigma_of_threshold_probW`) require
`T_V(c_j) ≤ τ_j`, that is extremal measures, because they use the design/window route (`sr:P`).  The Hermite-Biehler
route `gt_hb_one_vagueLimit` (`Mixtures/HBTheoremSeq`) needs only (Gap), for any `CommonSource`.  Here it is applied to
`CommonSource.ofProblem prob`:

* `crossingSequence_toSrcHB`: a `CrossingSequence prob` with (Gap), restricted to the tail where `12 a₀ ≤ c_j`, is a
  `SrcHBSequence (CommonSource.ofProblem prob) ShellHBData.airy` (the canonical Airy level has no prescribed site);
* `sr_Sigma_gap_fixedWeight`: `μ_j → μ_A` vaguely along the whole sequence, and the masses of compact sets are
  eventually bounded (`LocallyBounded`): Theorem `Sigma` (1) and (3) for (Gap) measures, no extremality, no design
  hypothesis;
* `sr_cor_gap_fixedWeight`: every clause of `SrCorConclusion` (`sr:cor`) for such a sequence, via `srCor_of_vague`.

Not covered: the last assertion of Theorem `Sigma` (3), `limsup_j ∫_{u<-R} (2/FK_c) Ψ dμ_j → 0` for every design, which
remains under the design hypothesis `sr:P` (`SigmaConclusion` component 5); and the identification of an arbitrary
vague limit along an ultrafilter (components 2-3), which follows from the whole-sequence limit and uniqueness of
vague limits and is not used by `gt:hb`.

Class: proved.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.Duality FormalResearch.ModularBootstrap.FoldTip

/-- `-c_* a_1 = A_opt`. -/
private lemma neg_cStar_mul_airyZero_one : -cStar * airyZero 1 = Aopt := by
  unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring

/-- The tail `j ↦ S (j + N)` of a (Gap) crossing sequence, where `12 a₀ ≤ c_j` for `j ≥ N`, as a `SrcHBSequence` of the
embedded source at the canonical Airy level. -/
noncomputable def crossingSequence_toSrcHB {prob : FixedWeightProblem} (S : CrossingSequence prob)
    (hgap : GapCondition S.c S.τ) {N : ℕ} (hN : ∀ j, N ≤ j → 12 * (CommonSource.ofProblem prob).a₀ ≤ S.c j) :
    SrcHBSequence (CommonSource.ofProblem prob) ShellHBData.airy where
  c := fun j => S.c (j + N)
  meas := fun j => SourceCrossingMeasure.ofAdmissible (S.meas (j + N))
  s := fun _ _ => 1
  τ := fun j => S.τ (j + N)
  tendsto_c := S.tendsto_c.comp (tendsto_add_atTop_nat N)
  c_pos := fun j => S.c_pos (j + N)
  shift_le := fun j => hN _ (Nat.le_add_left N j)
  s_pos := fun _ z hz hzt => (airy_no_site hz hzt).elim
  τ_pos := fun j => S.τ_pos (j + N)
  supp := fun j => by
    rw [hbSiteSet_airy, empty_union]
    refine measure_mono_null ?_ (S.atGap (j + N))
    intro t ht
    simpa using ht
  s_asymp := fun z hz hzt => (airy_no_site hz hzt).elim
  τ_lower := fun ε hε => by
    have hg := (tendsto_add_atTop_nat N).eventually (hgap ε hε)
    have h1 : ShellHBData.airy.tm = airyZero 1 := rfl
    filter_upwards [hg] with j hj
    rw [h1, sub_eq_add_neg, ← sub_eq_add_neg, neg_cStar_mul_airyZero_one]
    have : levelTime (Aopt - ε) (S.c (j + N)) = TStar (S.c (j + N)) - ε * S.c (j + N) ^ ((1 : ℝ) / 3) := by
      unfold levelTime TStar; ring
    linarith only [this, hj]

/-- Vague limit of a tail is the vague limit of the sequence. -/
private lemma isVagueLimit_tail {μ : ℕ → Measure ℝ} {ν : Measure ℝ} (N : ℕ)
    (h : IsVagueLimit atTop (fun j => μ (j + N)) ν) : IsVagueLimit atTop μ ν := fun g hg hcs =>
  (tendsto_add_atTop_iff_nat (f := fun j => ∫ u, g u ∂(μ j)) N).1 (h g hg hcs)

/-- A vague limit of locally finite measures has eventually bounded masses on compact sets. -/
lemma locallyBounded_of_isVagueLimit {μ : ℕ → Measure ℝ} {ν : Measure ℝ}
    [∀ j, IsLocallyFiniteMeasure (μ j)] (h : IsVagueLimit atTop μ ν) : LocallyBounded μ := by
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set g : ℝ → ℝ := fun x => max 0 (min 1 (|R| + 1 - |x|)) with hg
  have hgc : Continuous g := by
    simp only [hg]; fun_prop
  have hg0 : ∀ x, 0 ≤ g x := fun x => le_max_left _ _
  have hg1 : ∀ x, g x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hgK : ∀ x ∈ K, g x = 1 := fun x hx => by
    have := hR hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    have h2 : 1 ≤ |R| + 1 - |x| := by linarith [le_abs_self R]
    simp only [hg, min_eq_left h2, max_eq_right zero_le_one]
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-(|R| + 1)) (|R| + 1)) isCompact_Icc ?_
    intro x hx
    by_contra hx'
    apply hx
    have h2 : |R| + 1 < |x| := by
      rw [mem_Icc, not_and_or] at hx'
      rcases hx' with h | h
      · rw [not_le] at h; linarith [neg_abs_le x]
      · rw [not_le] at h; linarith [le_abs_self x]
    simp only [hg, min_eq_right (show |R| + 1 - |x| ≤ 1 by linarith [abs_nonneg R]),
      max_eq_left (show |R| + 1 - |x| ≤ 0 by linarith)]
  refine ⟨∫ u, g u ∂ν + 1, ?_⟩
  have hint := h g hgc hgs
  filter_upwards [hint.eventually (gt_mem_nhds (lt_add_one (∫ u, g u ∂ν)))] with j hj
  have hI : Integrable g (μ j) := hgc.integrable_of_hasCompactSupport hgs
  have hle : (μ j).real K ≤ ∫ u, g u ∂(μ j) := by
    rw [← integral_indicator_one hK.measurableSet]
    refine integral_mono ?_ hI fun x => ?_
    · exact (integrable_indicator_iff hK.measurableSet).2
        (integrableOn_const (hK.measure_lt_top.ne))
    · by_cases hx : x ∈ K
      · simp [Set.indicator_of_mem hx, hgK x hx]
      · simp [Set.indicator_of_notMem hx, hg0 x]
  exact (le_trans hle hj.le)

/-- **`sr:Sigma` (vague part) for (Gap) measures at every `FixedWeightProblem`** (`spectral_rigidity.tex`, Theorem
`Sigma` (1), (3); `virasoro_two_level.tex`, `gt:hb` (1)).  For every crossing sequence `S` of `prob` (admissible
crossing measures `ν_j` at `c_j → ∞` supported on `[τ_j, ∞)`, `τ_j > 0`) satisfying the near-optimal gap hypothesis
`GapCondition S.c S.τ` (`liminf (τ_j - T_*(c_j)) / c_j^{1/3} ≥ 0`), with no extremality and no design hypothesis, the
Cardy-normalised spectral measures `μ_j` converge vaguely to `μ_A = Σ_k δ_{a_k} / Ai'(a_k)²` along the whole sequence,
and the masses of compact sets are eventually bounded. -/
theorem sr_Sigma_gap_fixedWeight {prob : FixedWeightProblem} (S : CrossingSequence prob)
    (hgap : GapCondition S.c S.τ) :
    LocallyBounded S.μS ∧ IsVagueLimit atTop S.μS airyMeasure := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (S.tendsto_c.eventually (eventually_ge_atTop (12 * (CommonSource.ofProblem prob).a₀)))
  have h := gt_hb_one_vagueLimit _ (crossingSequence_toSrcHB S hgap hN)
  have h' : IsVagueLimit atTop (fun j => spectralMeasureSrc (ShiftSource.ofProblem prob)
      (S.c (j + N)) (S.meas (j + N)).ν) airyMeasure := h
  have hv : IsVagueLimit atTop S.μS airyMeasure := isVagueLimit_tail N (by
    simpa only [CrossingSequence.μS, spectralMeasureSrc_ofProblem] using h')
  exact ⟨locallyBounded_of_isVagueLimit hv, hv⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.sr_Sigma_gap_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sr_Sigma_gap_fixedWeight

/-- **`sr:cor` for (Gap) measures at every `FixedWeightProblem`**: every clause of `SrCorConclusion` (cluster masses,
positions, heavy atoms, barycentres, single-level ratios, degeneracy asymptotics, `c_*`) for the crossing measures of
any crossing sequence with `GapCondition`, not only the extremal ones. -/
theorem sr_cor_gap_fixedWeight {prob : FixedWeightProblem} (S : CrossingSequence prob)
    (hgap : GapCondition S.c S.τ) :
    SrCorConclusion prob S.c (fun j => (S.meas j).ν) :=
  srCor_of_vague S.tendsto_c S.c_pos S.shift_le S.isLocallyFinite
    (sr_Sigma_gap_fixedWeight S hgap).2

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.sr_cor_gap_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sr_cor_gap_fixedWeight

end FormalResearch.ModularBootstrap.Mixtures
