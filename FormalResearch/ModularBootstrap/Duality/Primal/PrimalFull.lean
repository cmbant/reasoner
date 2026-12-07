module

public import FormalResearch.ModularBootstrap.Duality.Primal.ActiveAndDisjoint
public import FormalResearch.ModularBootstrap.Duality.Primal.SequenceConvergence
public import FormalResearch.ModularBootstrap.Duality.Primal.StripAnalytic
public import FormalResearch.ModularBootstrap.Mixtures.Duality

/-!
# Complete fixed-charge primal attainment and discreteness (`ds:primal` (a)–(d))

Closes Gap 2 ("real-analytic on `(-a, ∞)`" in `ds:primal`(a), using the rebased parameter for
positive mixtures) and assembles the full statement of Theorem E' (`ds:primal`, clauses (a)–(d),
including the sequence clause, the finite active-set reduction `F_act`, and `T_F ∉ F`) for:

* `FixedWeight.theorem_primal_full` (every `(w, Q)` in `(H_w)` at every `0 < c̃`, `12 S ≤ c̃`);
* `Mixtures.theorem_primal_full_floor` (any atomic shift source with floor `Fl.At (c̃ / 12)`);
* `Mixtures.theorem_primal_full_src` (any `CommonSource` at `12 C.a₀ ≤ c̃`);
* `Mixtures.theorem_primal_full_mixture` (any positive finite mixture `M : MixtureData` at every
  rebased charge `0 < c̃ - 12 r_min`, `12 S'_max ≤ c̃ - 12 r_min`, with real-analyticity on
  `(-a', ∞)`, `a' = c̃ / 12 - r_min`).

Key observation: every property of `TestClass`, `cardyNorm`, `gVac`, `hankelContinuationW`,
nonnegativity on `X_{T_F}`, and positivity on `E ⊂ (0, ∞)` depends only on the values of `g` on
`[0, ∞)`. Replacing a test function `gs` by its strip-analytic extension `ĝ` on `(-a, ∞)` from
`dsl_strip_fixed_a_analytic` therefore yields a weak extremal `gs` that is **itself**
`AnalyticOnNhd ℝ gs (Ioi (-a))`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open scoped Real

/-! ### Congruence on `[0, ∞)` and real-analytic representatives -/

namespace FormalResearch.ModularBootstrap.FixedWeight

open Crossing WeightAxioms Duality

lemma radialLift_congr_nonneg {w : ℕ} {g₁ g₂ : ℝ → ℝ} (h : ∀ t : ℝ, 0 ≤ t → g₁ t = g₂ t) :
    radialLift w g₁ = radialLift w g₂ := by
  ext x
  unfold radialLift
  rw [h _ (by positivity)]

lemma hankelContinuationW_congr_nonneg {w : ℕ} {cTilde : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → g₁ t = g₂ t) (b : ℂ) :
    hankelContinuationW w cTilde g₁ b = hankelContinuationW w cTilde g₂ b := by
  unfold hankelContinuationW
  refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
  rw [h t (le_of_lt ht)]

lemma testClass_congr_nonneg {prob : FixedWeightProblem} {a : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → g₁ t = g₂ t) (hg : TestClass prob a g₁) :
    TestClass prob a g₂ where
  cont := hg.cont.congr fun t ht => (h t ht).symm
  int_lift := by rw [← radialLift_congr_nonneg h]; exact hg.int_lift
  fourier_odd := by rw [← radialLift_congr_nonneg h]; exact hg.fourier_odd
  int_cardy := hg.int_cardy.congr_fun (fun t ht => by dsimp only; rw [h t (le_of_lt ht)]) measurableSet_Ioi

lemma cardyNorm_congr_nonneg {prob : FixedWeightProblem} {a : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → g₁ t = g₂ t) :
    prob.cardyNorm a g₁ = prob.cardyNorm a g₂ := by
  unfold FixedWeightProblem.cardyNorm
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [h t (le_of_lt ht)]

lemma gVac_congr_nonneg {prob : FixedWeightProblem} {a : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → g₁ t = g₂ t) :
    prob.gVac a g₁ = prob.gVac a g₂ := by
  unfold FixedWeightProblem.gVac
  refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
  rw [h t (le_of_lt ht)]

/-- **Complete Theorem E′ (`ds:primal`, clauses (a)–(d))** for `FixedWeightProblem` at every fixed
charge `c̃ > 0` with `12 S ≤ c̃` and every compact `F ⊂ (0, ∞)` (possibly empty):

* `0 < T_V(c̃) ≤ T_F < ∞`;
* **(a)** existence of a nonzero weak extremal `g_* ∈ Ā_w` with `M[g_*] = 1`, `g_{*,vac} = 0`,
  `g_* ≥ 0` on `X_{T_F}`, real-analytic on `(-c̃/12, ∞)` (`AnalyticOnNhd ℝ g_* (Ioi (-(c̃/12)))`),
  holomorphic strip continuation and locally finite zeros; AND every normalized strictly feasible
  minimizing sequence has a subsequence converging locally holomorphically in the strip coordinate
  (and uniformly on `|Im b| ≤ 1/2`) and in `M` to such a real-analytic weak extremal;
* **(b)** every crossing measure `ν_*` on `X_{T_F}` is carried by `{t ∈ X_{T_F} | g_* t = 0}`; in
  particular `F_act := F ∩ {g_* = 0} ∩ (0, T_F)` is finite, `T_{F_act} = T_F`, with the exact same
  attaining crossing measures;
* **(c)** `T_F ∉ F`, and every attaining crossing measure `ν_*` on `X_{T_F}` is locally finite
  atomic with `0 < ν_*({T_F})` (for `F = ∅`, `ν_*(Iio T_V) = 0` and `0 < ν_*({T_V})`);
* **(d)** for every compact `E ⊂ (0, ∞)` on which `g_* > 0`, `T_{F ∪ E} = T_F` and every attaining
  crossing measure on `F ∪ E ∪ [T_F, ∞)` gives `E` zero mass. -/
theorem theorem_primal_full {prob : FixedWeightProblem} {cTilde : ℝ}
    (hc_pos : 0 < cTilde) (hc : 12 * prob.totalShift ≤ cTilde)
    {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) :
    let TF := constrainedThreshold prob cTilde F
    (0 < prob.T_V cTilde ∧ prob.T_V cTilde ≤ TF ∧ (constrainedGaps prob cTilde F).Nonempty) ∧
    (∃ gs : ℝ → ℝ,
      -- (a) existence + real-analyticity on `(-a, ∞)`
      (TestClass prob (cTilde / 12) gs ∧ prob.cardyNorm (cTilde / 12) gs = 1 ∧
        prob.gVac (cTilde / 12) gs = 0 ∧ (∀ t ∈ F ∪ Ici TF, 0 ≤ gs t) ∧
        (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
        AnalyticOnNhd ℝ gs (Ioi (-(cTilde / 12))) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
        DifferentiableOn ℂ (hankelContinuationW prob.w cTilde gs) openStrip) ∧
      -- (b) carrier + finite active set reduction
      ((∀ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
          meas.ν (F ∪ Ici TF)ᶜ = 0 → ∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici TF ∧ gs t = 0) ∧
        (activeSet F gs TF).Finite ∧
        constrainedThreshold prob cTilde (activeSet F gs TF) = TF ∧
        ∀ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
          meas.ν (activeSet F gs TF ∪ Ici TF)ᶜ = 0 ↔ meas.ν (F ∪ Ici TF)ᶜ = 0) ∧
      -- (c) `T_F ∉ F`, locally finite atomicity, positive atom at `T_F`
      (TF ∉ F ∧
        ∀ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
          meas.ν (F ∪ Ici TF)ᶜ = 0 →
            (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
            0 < meas.ν {TF}) ∧
      -- (d) inactivity of compact `E ⊂ (0, ∞)` where `g_* > 0`
      (∀ E : Set ℝ, IsCompact E → E ⊆ Ioi 0 → (∀ t ∈ E, 0 < gs t) →
        constrainedThreshold prob cTilde (F ∪ E) = TF ∧
        ∀ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
          meas.ν ((F ∪ E) ∪ Ici TF)ᶜ = 0 → meas.ν E = 0)) ∧
    -- (a) sequence clause: every normalized strictly feasible minimizing sequence
    (∀ {τ : ℕ → ℝ} {g : ℕ → ℝ → ℝ},
      (∀ k, prob.IsFeasibleOn (cTilde / 12) (F ∪ Ici (τ k)) (g k)) →
      Tendsto τ atTop (𝓝 TF) →
      (∀ k, prob.cardyNorm (cTilde / 12) (g k) = 1) →
      ∃ (φ : ℕ → ℕ) (gs : ℝ → ℝ), StrictMono φ ∧
        TestClass prob (cTilde / 12) gs ∧ prob.cardyNorm (cTilde / 12) gs = 1 ∧
        prob.gVac (cTilde / 12) gs = 0 ∧ (∀ t ∈ F ∪ Ici TF, 0 ≤ gs t) ∧
        (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
        AnalyticOnNhd ℝ gs (Ioi (-(cTilde / 12))) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
        DifferentiableOn ℂ (hankelContinuationW prob.w cTilde gs) openStrip ∧
        TendstoLocallyUniformlyOn (fun k => hankelContinuationW prob.w cTilde (g (φ k)))
          (hankelContinuationW prob.w cTilde gs) atTop openStrip ∧
        TendstoUniformlyOn (fun k => hankelContinuationW prob.w cTilde (g (φ k)))
          (hankelContinuationW prob.w cTilde gs) atTop {b : ℂ | |b.im| ≤ 1 / 2} ∧
        Tendsto (fun k => prob.cardyNorm (cTilde / 12) (fun t => g (φ k) t - gs t))
          atTop (𝓝 0)) := by
  dsimp only
  set TF : ℝ := constrainedThreshold prob cTilde F with hTF
  obtain ⟨hbounds, gs0, ⟨htc0, hM0, hvac0, hnn0, hzero0, hne0, -⟩, hsupp0, hatom0, hinact0⟩ :=
    theorem_primal (prob := prob) hc_pos hc hFc hF
  have hTF0 : 0 < TF := lt_of_lt_of_le hbounds.1 hbounds.2.1
  -- Upgrade `gs0` to its real-analytic representative `gs` on `(-c̃/12, ∞)`
  obtain ⟨-, gs, hgs_an, hgs_eq⟩ := dsl_strip_fixed_a_analytic prob hc_pos hc htc0
  have hgs_eq' : ∀ t : ℝ, 0 ≤ t → gs0 t = gs t := fun t ht => (hgs_eq t ht).symm
  have htc : TestClass prob (cTilde / 12) gs := testClass_congr_nonneg hgs_eq' htc0
  have hM : prob.cardyNorm (cTilde / 12) gs = 1 := by
    rw [← cardyNorm_congr_nonneg hgs_eq']; exact hM0
  have hvac : prob.gVac (cTilde / 12) gs = 0 := by
    rw [← gVac_congr_nonneg hgs_eq']; exact hvac0
  have hXpos : ∀ t ∈ F ∪ Ici TF, 0 ≤ t := fun t ht => by
    rcases ht with ht | ht
    · exact (hF ht).le
    · exact le_trans hTF0.le ht
  have hnn : ∀ t ∈ F ∪ Ici TF, 0 ≤ gs t := fun t ht => by
    rw [hgs_eq t (hXpos t ht)]; exact hnn0 t ht
  have hne : ∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0 := by
    obtain ⟨t, ht0, htn⟩ := hne0
    exact ⟨t, ht0, by rw [hgs_eq t ht0]; exact htn⟩
  have hzero : ∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite := fun R => by
    have heq : {t ∈ Icc (0 : ℝ) R | gs t = 0} = {t ∈ Icc (0 : ℝ) R | gs0 t = 0} := by
      ext t; constructor <;> rintro ⟨ht, hz⟩ <;> refine ⟨ht, ?_⟩
      · rw [← hgs_eq t ht.1]; exact hz
      · rw [hgs_eq t ht.1]; exact hz
    rw [heq]; exact hzero0 R
  have hdiff : DifferentiableOn ℂ (hankelContinuationW prob.w cTilde gs) openStrip :=
    differentiableOn_hankelContinuationW_fixed prob hc_pos hc htc
  have hsupp : ∀ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
      meas.ν (F ∪ Ici TF)ᶜ = 0 → ∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici TF ∧ gs t = 0 := fun meas hν => by
    filter_upwards [hsupp0 meas hν] with t ⟨htX, htz⟩
    exact ⟨htX, by rw [hgs_eq t (hXpos t htX)]; exact htz⟩
  have hact := activeSet_primal_reduction hc_pos hc hFc hF hzero hsupp
  have hnotmem : TF ∉ F := constrainedThreshold_notMem hc_pos hc hFc hF
  have hinact : ∀ E : Set ℝ, IsCompact E → E ⊆ Ioi 0 → (∀ t ∈ E, 0 < gs t) →
      constrainedThreshold prob cTilde (F ∪ E) = TF ∧
      ∀ meas : AdmissibleCrossingMeasure prob (cTilde / 12),
        meas.ν ((F ∪ E) ∪ Ici TF)ᶜ = 0 → meas.ν E = 0 := fun E hEc hE hEpos =>
    hinact0 E hEc hE fun t ht => by rw [← hgs_eq t (hE ht).le]; exact hEpos t ht
  refine ⟨hbounds, ⟨gs, ⟨htc, hM, hvac, hnn, hne, hgs_an, hzero, hdiff⟩,
    ⟨hsupp, hact⟩, ⟨hnotmem, hatom0⟩, hinact⟩, ?_⟩
  -- Sequence clause with real-analytic limit
  intro τ g hfeas hτ hMg
  obtain ⟨φ, gs1, hφ, htc1, hM1, hvac1, hnn1, hne1, hzero1, -, hloc1, hunif1, hconvM1⟩ :=
    primal_sequence_strip_convergence hc_pos hc hFc hF hfeas hτ hMg
  obtain ⟨-, gs2, hgs2_an, hgs2_eq⟩ := dsl_strip_fixed_a_analytic prob hc_pos hc htc1
  have hgs2_eq' : ∀ t : ℝ, 0 ≤ t → gs1 t = gs2 t := fun t ht => (hgs2_eq t ht).symm
  have htc2 : TestClass prob (cTilde / 12) gs2 := testClass_congr_nonneg hgs2_eq' htc1
  have hH_eq : hankelContinuationW prob.w cTilde gs2 = hankelContinuationW prob.w cTilde gs1 := by
    ext b; exact hankelContinuationW_congr_nonneg hgs2_eq b
  have hconvM2 : Tendsto (fun k => prob.cardyNorm (cTilde / 12) (fun t => g (φ k) t - gs2 t))
      atTop (𝓝 0) := by
    refine hconvM1.congr fun k => ?_
    exact cardyNorm_congr_nonneg fun t ht => by rw [hgs2_eq t ht]
  refine ⟨φ, gs2, hφ, htc2, by rw [← cardyNorm_congr_nonneg hgs2_eq']; exact hM1,
    by rw [← gVac_congr_nonneg hgs2_eq']; exact hvac1,
    fun t ht => by rw [hgs2_eq t (hXpos t ht)]; exact hnn1 t ht,
    by obtain ⟨t, ht0, htn⟩ := hne1; exact ⟨t, ht0, by rw [hgs2_eq t ht0]; exact htn⟩,
    hgs2_an, fun R => by
      have heq : {t ∈ Icc (0 : ℝ) R | gs2 t = 0} = {t ∈ Icc (0 : ℝ) R | gs1 t = 0} := by
        ext t; constructor <;> rintro ⟨ht, hz⟩ <;> refine ⟨ht, ?_⟩
        · rw [← hgs2_eq t ht.1]; exact hz
        · rw [hgs2_eq t ht.1]; exact hz
      rw [heq]; exact hzero1 R,
    differentiableOn_hankelContinuationW_fixed prob hc_pos hc htc2,
    by rw [hH_eq]; exact hloc1, by rw [hH_eq]; exact hunif1, hconvM2⟩

/-- info: 'FormalResearch.ModularBootstrap.FixedWeight.theorem_primal_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FixedWeight.theorem_primal_full

end FormalResearch.ModularBootstrap.FixedWeight

/-! ### Atomic shift sources (`FloorData.At`, `CommonSource`) and positive mixtures (`MixtureData`) -/

namespace FormalResearch.ModularBootstrap.Mixtures

open Crossing WeightAxioms Duality FixedWeight

lemma testClass_src_congr_nonneg {src : ShiftSource} {a : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → g₁ t = g₂ t) (hg : TestClass src a g₁) :
    TestClass src a g₂ where
  cont := hg.cont.congr fun t ht => (h t ht).symm
  int_lift := by rw [← radialLift_congr_nonneg h]; exact hg.int_lift
  fourier_odd := by rw [← radialLift_congr_nonneg h]; exact hg.fourier_odd
  int_cardy := hg.int_cardy.congr_fun (fun t ht => by dsimp only; rw [h t (le_of_lt ht)]) measurableSet_Ioi

lemma cardyNorm_src_congr_nonneg {src : ShiftSource} {a : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → g₁ t = g₂ t) :
    src.cardyNorm a g₁ = src.cardyNorm a g₂ := by
  unfold ShiftSource.cardyNorm
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [h t (le_of_lt ht)]

lemma gVac_src_congr_nonneg {src : ShiftSource} {a : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → g₁ t = g₂ t) :
    src.gVac a g₁ = src.gVac a g₂ := by
  unfold ShiftSource.gVac
  refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
  rw [h t (le_of_lt ht)]

/-- **Complete Theorem E′ (`ds:primal`, clauses (a)–(d))** under any floor `Fl.At (c̃ / 12)`. -/
theorem theorem_primal_full_floor {src : ShiftSource} {Fl : FloorData src} {cTilde : ℝ}
    (hAt : Fl.At (cTilde / 12)) {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) :
    let TF := constrainedThresholdS src cTilde F
    (0 < src.T_V cTilde ∧ src.T_V cTilde ≤ TF ∧ (constrainedGapsS src cTilde F).Nonempty) ∧
    (∃ gs : ℝ → ℝ,
      -- (a) existence + real-analyticity on `(-a, ∞)`
      (TestClass src (cTilde / 12) gs ∧ src.cardyNorm (cTilde / 12) gs = 1 ∧
        src.gVac (cTilde / 12) gs = 0 ∧ (∀ t ∈ F ∪ Ici TF, 0 ≤ gs t) ∧
        (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
        AnalyticOnNhd ℝ gs (Ioi (-(cTilde / 12))) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
        DifferentiableOn ℂ (hankelContinuationW src.w cTilde gs) openStrip) ∧
      -- (b) carrier + finite active set reduction
      ((∀ meas : SourceCrossingMeasure src (cTilde / 12),
          meas.ν (F ∪ Ici TF)ᶜ = 0 → ∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici TF ∧ gs t = 0) ∧
        (activeSet F gs TF).Finite ∧
        constrainedThresholdS src cTilde (activeSet F gs TF) = TF ∧
        ∀ meas : SourceCrossingMeasure src (cTilde / 12),
          meas.ν (activeSet F gs TF ∪ Ici TF)ᶜ = 0 ↔ meas.ν (F ∪ Ici TF)ᶜ = 0) ∧
      -- (c) `T_F ∉ F`, locally finite atomicity, positive atom at `T_F`
      (TF ∉ F ∧
        ∀ meas : SourceCrossingMeasure src (cTilde / 12),
          meas.ν (F ∪ Ici TF)ᶜ = 0 →
            (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
            0 < meas.ν {TF}) ∧
      -- (d) inactivity of compact `E ⊂ (0, ∞)` where `g_* > 0`
      (∀ E : Set ℝ, IsCompact E → E ⊆ Ioi 0 → (∀ t ∈ E, 0 < gs t) →
        constrainedThresholdS src cTilde (F ∪ E) = TF ∧
        ∀ meas : SourceCrossingMeasure src (cTilde / 12),
          meas.ν ((F ∪ E) ∪ Ici TF)ᶜ = 0 → meas.ν E = 0)) ∧
    -- (a) sequence clause
    (∀ {τ : ℕ → ℝ} {g : ℕ → ℝ → ℝ},
      (∀ k, src.IsFeasibleOn (cTilde / 12) (F ∪ Ici (τ k)) (g k)) →
      Tendsto τ atTop (𝓝 TF) →
      (∀ k, src.cardyNorm (cTilde / 12) (g k) = 1) →
      ∃ (φ : ℕ → ℕ) (gs : ℝ → ℝ), StrictMono φ ∧
        TestClass src (cTilde / 12) gs ∧ src.cardyNorm (cTilde / 12) gs = 1 ∧
        src.gVac (cTilde / 12) gs = 0 ∧ (∀ t ∈ F ∪ Ici TF, 0 ≤ gs t) ∧
        (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
        AnalyticOnNhd ℝ gs (Ioi (-(cTilde / 12))) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
        DifferentiableOn ℂ (hankelContinuationW src.w cTilde gs) openStrip ∧
        TendstoLocallyUniformlyOn (fun k => hankelContinuationW src.w cTilde (g (φ k)))
          (hankelContinuationW src.w cTilde gs) atTop openStrip ∧
        TendstoUniformlyOn (fun k => hankelContinuationW src.w cTilde (g (φ k)))
          (hankelContinuationW src.w cTilde gs) atTop {b : ℂ | |b.im| ≤ 1 / 2} ∧
        Tendsto (fun k => src.cardyNorm (cTilde / 12) (fun t => g (φ k) t - gs t))
          atTop (𝓝 0)) := by
  dsimp only
  set TF : ℝ := constrainedThresholdS src cTilde F with hTF
  have hc_pos : 0 < cTilde := by linarith only [hAt.pos]
  have hsh : 12 * Fl.prob.totalShift ≤ cTilde := by linarith only [hAt.prob_shift]
  obtain ⟨hbounds, gs0, ⟨htc0, hM0, hvac0, hnn0, hzero0, hne0, -⟩, hsupp0, hatom0, hinact0⟩ :=
    theorem_primal_floor hAt hFc hF
  have hTF0 : 0 < TF := lt_of_lt_of_le hbounds.1 hbounds.2.1
  obtain ⟨-, gs, hgs_an, hgs_eq⟩ :=
    dsl_strip_fixed_a_analytic Fl.prob hc_pos hsh (testClass_toProb hAt htc0).1
  have hgs_eq' : ∀ t : ℝ, 0 ≤ t → gs0 t = gs t := fun t ht => (hgs_eq t ht).symm
  have htc : TestClass src (cTilde / 12) gs := testClass_src_congr_nonneg hgs_eq' htc0
  have hM : src.cardyNorm (cTilde / 12) gs = 1 := by
    rw [← cardyNorm_src_congr_nonneg hgs_eq']; exact hM0
  have hvac : src.gVac (cTilde / 12) gs = 0 := by
    rw [← gVac_src_congr_nonneg hgs_eq']; exact hvac0
  have hXpos : ∀ t ∈ F ∪ Ici TF, 0 ≤ t := fun t ht => by
    rcases ht with ht | ht
    · exact (hF ht).le
    · exact le_trans hTF0.le ht
  have hnn : ∀ t ∈ F ∪ Ici TF, 0 ≤ gs t := fun t ht => by
    rw [hgs_eq t (hXpos t ht)]; exact hnn0 t ht
  have hne : ∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0 := by
    obtain ⟨t, ht0, htn⟩ := hne0
    exact ⟨t, ht0, by rw [hgs_eq t ht0]; exact htn⟩
  have hzero : ∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite := fun R => by
    have heq : {t ∈ Icc (0 : ℝ) R | gs t = 0} = {t ∈ Icc (0 : ℝ) R | gs0 t = 0} := by
      ext t; constructor <;> rintro ⟨ht, hz⟩ <;> refine ⟨ht, ?_⟩
      · rw [← hgs_eq t ht.1]; exact hz
      · rw [hgs_eq t ht.1]; exact hz
    rw [heq]; exact hzero0 R
  have hdiff : DifferentiableOn ℂ (hankelContinuationW src.w cTilde gs) openStrip :=
    differentiableOn_hankelContinuationW_fixed Fl.prob hc_pos hsh (testClass_toProb hAt htc).1
  have hsupp : ∀ meas : SourceCrossingMeasure src (cTilde / 12),
      meas.ν (F ∪ Ici TF)ᶜ = 0 → ∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici TF ∧ gs t = 0 := fun meas hν => by
    filter_upwards [hsupp0 meas hν] with t ⟨htX, htz⟩
    exact ⟨htX, by rw [hgs_eq t (hXpos t htX)]; exact htz⟩
  have hact := activeSetS_primal_reduction_floor hAt hFc hF hzero hsupp
  have hnotmem : TF ∉ F := constrainedThresholdS_notMem_floor hAt hFc hF
  have hinact : ∀ E : Set ℝ, IsCompact E → E ⊆ Ioi 0 → (∀ t ∈ E, 0 < gs t) →
      constrainedThresholdS src cTilde (F ∪ E) = TF ∧
      ∀ meas : SourceCrossingMeasure src (cTilde / 12),
        meas.ν ((F ∪ E) ∪ Ici TF)ᶜ = 0 → meas.ν E = 0 := fun E hEc hE hEpos =>
    hinact0 E hEc hE fun t ht => by rw [← hgs_eq t (hE ht).le]; exact hEpos t ht
  refine ⟨hbounds, ⟨gs, ⟨htc, hM, hvac, hnn, hne, hgs_an, hzero, hdiff⟩,
    ⟨hsupp, hact⟩, ⟨hnotmem, hatom0⟩, hinact⟩, ?_⟩
  intro τ g hfeas hτ hMg
  obtain ⟨φ, gs1, hφ, htc1, hM1, hvac1, hnn1, hne1, hzero1, -, hloc1, hunif1, hconvM1⟩ :=
    primal_sequence_strip_convergence_floor hAt hFc hF hfeas hτ hMg
  obtain ⟨-, gs2, hgs2_an, hgs2_eq⟩ :=
    dsl_strip_fixed_a_analytic Fl.prob hc_pos hsh (testClass_toProb hAt htc1).1
  have hgs2_eq' : ∀ t : ℝ, 0 ≤ t → gs1 t = gs2 t := fun t ht => (hgs2_eq t ht).symm
  have htc2 : TestClass src (cTilde / 12) gs2 := testClass_src_congr_nonneg hgs2_eq' htc1
  have hH_eq : hankelContinuationW src.w cTilde gs2 = hankelContinuationW src.w cTilde gs1 := by
    ext b; exact hankelContinuationW_congr_nonneg hgs2_eq b
  have hconvM2 : Tendsto (fun k => src.cardyNorm (cTilde / 12) (fun t => g (φ k) t - gs2 t))
      atTop (𝓝 0) := by
    refine hconvM1.congr fun k => ?_
    exact cardyNorm_src_congr_nonneg fun t ht => by rw [hgs2_eq t ht]
  refine ⟨φ, gs2, hφ, htc2, by rw [← cardyNorm_src_congr_nonneg hgs2_eq']; exact hM1,
    by rw [← gVac_src_congr_nonneg hgs2_eq']; exact hvac1,
    fun t ht => by rw [hgs2_eq t (hXpos t ht)]; exact hnn1 t ht,
    by obtain ⟨t, ht0, htn⟩ := hne1; exact ⟨t, ht0, by rw [hgs2_eq t ht0]; exact htn⟩,
    hgs2_an, fun R => by
      have heq : {t ∈ Icc (0 : ℝ) R | gs2 t = 0} = {t ∈ Icc (0 : ℝ) R | gs1 t = 0} := by
        ext t; constructor <;> rintro ⟨ht, hz⟩ <;> refine ⟨ht, ?_⟩
        · rw [← hgs2_eq t ht.1]; exact hz
        · rw [hgs2_eq t ht.1]; exact hz
      rw [heq]; exact hzero1 R,
    differentiableOn_hankelContinuationW_fixed Fl.prob hc_pos hsh (testClass_toProb hAt htc2).1,
    by rw [hH_eq]; exact hloc1, by rw [hH_eq]; exact hunif1, hconvM2⟩

/-- **Complete Theorem E′ (`ds:primal`, clauses (a)–(d))** for `CommonSource` at every
`12 C.a₀ ≤ c̃`. -/
theorem theorem_primal_full_src (C : CommonSource) {cTilde : ℝ} (hc : 12 * C.a₀ ≤ cTilde)
    {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) :
    let TF := constrainedThresholdS C.src cTilde F
    (0 < C.src.T_V cTilde ∧ C.src.T_V cTilde ≤ TF ∧ (constrainedGapsS C.src cTilde F).Nonempty) ∧
    (∃ gs : ℝ → ℝ,
      (TestClass C.src (cTilde / 12) gs ∧ C.src.cardyNorm (cTilde / 12) gs = 1 ∧
        C.src.gVac (cTilde / 12) gs = 0 ∧ (∀ t ∈ F ∪ Ici TF, 0 ≤ gs t) ∧
        (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
        AnalyticOnNhd ℝ gs (Ioi (-(cTilde / 12))) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
        DifferentiableOn ℂ (hankelContinuationW C.src.w cTilde gs) openStrip) ∧
      ((∀ meas : SourceCrossingMeasure C.src (cTilde / 12),
          meas.ν (F ∪ Ici TF)ᶜ = 0 → ∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici TF ∧ gs t = 0) ∧
        (activeSet F gs TF).Finite ∧
        constrainedThresholdS C.src cTilde (activeSet F gs TF) = TF ∧
        ∀ meas : SourceCrossingMeasure C.src (cTilde / 12),
          meas.ν (activeSet F gs TF ∪ Ici TF)ᶜ = 0 ↔ meas.ν (F ∪ Ici TF)ᶜ = 0) ∧
      (TF ∉ F ∧
        ∀ meas : SourceCrossingMeasure C.src (cTilde / 12),
          meas.ν (F ∪ Ici TF)ᶜ = 0 →
            (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
            0 < meas.ν {TF}) ∧
      (∀ E : Set ℝ, IsCompact E → E ⊆ Ioi 0 → (∀ t ∈ E, 0 < gs t) →
        constrainedThresholdS C.src cTilde (F ∪ E) = TF ∧
        ∀ meas : SourceCrossingMeasure C.src (cTilde / 12),
          meas.ν ((F ∪ E) ∪ Ici TF)ᶜ = 0 → meas.ν E = 0)) ∧
    (∀ {τ : ℕ → ℝ} {g : ℕ → ℝ → ℝ},
      (∀ k, C.src.IsFeasibleOn (cTilde / 12) (F ∪ Ici (τ k)) (g k)) →
      Tendsto τ atTop (𝓝 TF) →
      (∀ k, C.src.cardyNorm (cTilde / 12) (g k) = 1) →
      ∃ (φ : ℕ → ℕ) (gs : ℝ → ℝ), StrictMono φ ∧
        TestClass C.src (cTilde / 12) gs ∧ C.src.cardyNorm (cTilde / 12) gs = 1 ∧
        C.src.gVac (cTilde / 12) gs = 0 ∧ (∀ t ∈ F ∪ Ici TF, 0 ≤ gs t) ∧
        (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
        AnalyticOnNhd ℝ gs (Ioi (-(cTilde / 12))) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
        DifferentiableOn ℂ (hankelContinuationW C.src.w cTilde gs) openStrip ∧
        TendstoLocallyUniformlyOn (fun k => hankelContinuationW C.src.w cTilde (g (φ k)))
          (hankelContinuationW C.src.w cTilde gs) atTop openStrip ∧
        TendstoUniformlyOn (fun k => hankelContinuationW C.src.w cTilde (g (φ k)))
          (hankelContinuationW C.src.w cTilde gs) atTop {b : ℂ | |b.im| ≤ 1 / 2} ∧
        Tendsto (fun k => C.src.cardyNorm (cTilde / 12) (fun t => g (φ k) t - gs t))
          atTop (𝓝 0)) :=
  theorem_primal_full_floor (C.at_ (by linarith only [hc])) hFc hF

lemma rebase_isFeasibleOn_iff (M : MixtureData) {a : ℝ} {X : Set ℝ} {g : ℝ → ℝ} :
    M.rebase.toSource.IsFeasibleOn (a - M.rmin) X g ↔ M.toSource.IsFeasibleOn a X g := by
  unfold ShiftSource.IsFeasibleOn
  rw [M.rebase_testClass_iff, M.rebase_gVac]

lemma rebase_constrainedGapsS (M : MixtureData) (cTilde : ℝ) (F : Set ℝ) :
    constrainedGapsS M.rebase.toSource (cTilde - 12 * M.rmin) F =
      constrainedGapsS M.toSource cTilde F := by
  ext τ
  unfold constrainedGapsS
  simp only [mem_ofPred_eq, M.rebase_charge, rebase_isFeasibleOn_iff]

lemma rebase_constrainedThresholdS (M : MixtureData) (cTilde : ℝ) (F : Set ℝ) :
    constrainedThresholdS M.rebase.toSource (cTilde - 12 * M.rmin) F =
      constrainedThresholdS M.toSource cTilde F := by
  unfold constrainedThresholdS
  rw [rebase_constrainedGapsS]

/-- **Complete Theorem E′ (`ds:primal`, clauses (a)–(d)) for a positive finite mixture
`M : MixtureData`** at every valid rebased charge `a' = c̃ / 12 - r_min > 0` with `S'_max ≤ a'`.
Uses the rebased parameter `a' = c̃ / 12 - r_min` (`n' = c̃ - 12 r_min`) in the real-analyticity
assertion `AnalyticOnNhd ℝ gs (Ioi (-a'))` and strip coordinate, matching `dual_spectrum.tex`
line 190. -/
theorem theorem_primal_full_mixture (M : MixtureData) {cTilde : ℝ}
    (hpos : 0 < cTilde - 12 * M.rmin) (hS : 12 * M.rebase.Smax ≤ cTilde - 12 * M.rmin)
    {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) :
    let c' := cTilde - 12 * M.rmin
    let a' := cTilde / 12 - M.rmin
    let TF := constrainedThresholdS M.toSource cTilde F
    (0 < M.toSource.T_V cTilde ∧ M.toSource.T_V cTilde ≤ TF ∧
      (constrainedGapsS M.toSource cTilde F).Nonempty) ∧
    (∃ gs : ℝ → ℝ,
      (TestClass M.toSource (cTilde / 12) gs ∧ M.toSource.cardyNorm (cTilde / 12) gs = 1 ∧
        M.toSource.gVac (cTilde / 12) gs = 0 ∧ (∀ t ∈ F ∪ Ici TF, 0 ≤ gs t) ∧
        (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
        AnalyticOnNhd ℝ gs (Ioi (-a')) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
        DifferentiableOn ℂ (hankelContinuationW M.toSource.w c' gs) openStrip) ∧
      ((∀ meas : SourceCrossingMeasure M.toSource (cTilde / 12),
          meas.ν (F ∪ Ici TF)ᶜ = 0 → ∀ᵐ t ∂meas.ν, t ∈ F ∪ Ici TF ∧ gs t = 0) ∧
        (activeSet F gs TF).Finite ∧
        constrainedThresholdS M.toSource cTilde (activeSet F gs TF) = TF ∧
        ∀ meas : SourceCrossingMeasure M.toSource (cTilde / 12),
          meas.ν (activeSet F gs TF ∪ Ici TF)ᶜ = 0 ↔ meas.ν (F ∪ Ici TF)ᶜ = 0) ∧
      (TF ∉ F ∧
        ∀ meas : SourceCrossingMeasure M.toSource (cTilde / 12),
          meas.ν (F ∪ Ici TF)ᶜ = 0 →
            (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
            0 < meas.ν {TF}) ∧
      (∀ E : Set ℝ, IsCompact E → E ⊆ Ioi 0 → (∀ t ∈ E, 0 < gs t) →
        constrainedThresholdS M.toSource cTilde (F ∪ E) = TF ∧
        ∀ meas : SourceCrossingMeasure M.toSource (cTilde / 12),
          meas.ν ((F ∪ E) ∪ Ici TF)ᶜ = 0 → meas.ν E = 0)) ∧
    (∀ {τ : ℕ → ℝ} {g : ℕ → ℝ → ℝ},
      (∀ k, M.toSource.IsFeasibleOn (cTilde / 12) (F ∪ Ici (τ k)) (g k)) →
      Tendsto τ atTop (𝓝 TF) →
      (∀ k, M.toSource.cardyNorm (cTilde / 12) (g k) = 1) →
      ∃ (φ : ℕ → ℕ) (gs : ℝ → ℝ), StrictMono φ ∧
        TestClass M.toSource (cTilde / 12) gs ∧ M.toSource.cardyNorm (cTilde / 12) gs = 1 ∧
        M.toSource.gVac (cTilde / 12) gs = 0 ∧ (∀ t ∈ F ∪ Ici TF, 0 ≤ gs t) ∧
        (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
        AnalyticOnNhd ℝ gs (Ioi (-a')) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
        DifferentiableOn ℂ (hankelContinuationW M.toSource.w c' gs) openStrip ∧
        TendstoLocallyUniformlyOn (fun k => hankelContinuationW M.toSource.w c' (g (φ k)))
          (hankelContinuationW M.toSource.w c' gs) atTop openStrip ∧
        TendstoUniformlyOn (fun k => hankelContinuationW M.toSource.w c' (g (φ k)))
          (hankelContinuationW M.toSource.w c' gs) atTop {b : ℂ | |b.im| ≤ 1 / 2} ∧
        Tendsto (fun k => M.toSource.cardyNorm (cTilde / 12) (fun t => g (φ k) t - gs t))
          atTop (𝓝 0)) := by
  dsimp only
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hAt : (M.rebase.floorData i₀).At ((cTilde - 12 * M.rmin) / 12) :=
    M.rebase.floorAt hi₀ (by linarith only [hpos]) (by linarith only [hS])
  have hP := theorem_primal_full_floor hAt hFc hF
  have hch : (cTilde - 12 * M.rmin) / 12 = cTilde / 12 - M.rmin := M.rebase_charge cTilde
  rw [M.rebase_T_V, rebase_constrainedThresholdS, rebase_constrainedGapsS, hch] at hP
  obtain ⟨hbounds, ⟨gs, ⟨htc, hM, hvac, hnn, hne, han, hzero, hdiff⟩,
    ⟨hsupp, hfin, hact_eq, hact_iff⟩, ⟨hnotmem, hatom⟩, hinact⟩, hseq⟩ := hP
  refine ⟨hbounds, ⟨gs, ⟨M.rebase_testClass_iff.1 htc, by rwa [M.rebase_cardyNorm] at hM,
    by rwa [M.rebase_gVac] at hvac, hnn, hne, han, hzero, hdiff⟩,
    ⟨fun meas hν => hsupp (rebase_crossingMeasure M meas) hν, hfin,
      by rwa [rebase_constrainedThresholdS] at hact_eq,
      fun meas => hact_iff (rebase_crossingMeasure M meas)⟩,
    ⟨hnotmem, fun meas hν => hatom (rebase_crossingMeasure M meas) hν⟩,
    fun E hEc hE hEpos => by
      obtain ⟨hT, hE0⟩ := hinact E hEc hE hEpos
      rw [rebase_constrainedThresholdS] at hT
      exact ⟨hT, fun meas hν => hE0 (rebase_crossingMeasure M meas) hν⟩⟩, ?_⟩
  intro τ g hfeas hτ hMg
  have hfeas' : ∀ k, M.rebase.toSource.IsFeasibleOn (cTilde / 12 - M.rmin) (F ∪ Ici (τ k)) (g k) :=
    fun k => (rebase_isFeasibleOn_iff M).2 (hfeas k)
  have hMg' : ∀ k, M.rebase.toSource.cardyNorm (cTilde / 12 - M.rmin) (g k) = 1 :=
    fun k => by rw [M.rebase_cardyNorm]; exact hMg k
  obtain ⟨φ, gs', hφ, htc', hM', hvac', hnn', hne', han', hzero', hdiff', hloc', hunif', hconvM'⟩ :=
    hseq hfeas' hτ hMg'
  refine ⟨φ, gs', hφ, M.rebase_testClass_iff.1 htc', by rwa [M.rebase_cardyNorm] at hM',
    by rwa [M.rebase_gVac] at hvac', hnn', hne', han', hzero', hdiff', hloc', hunif', ?_⟩
  simpa only [M.rebase_cardyNorm] using hconvM'

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.theorem_primal_full_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.theorem_primal_full_floor

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.theorem_primal_full_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.theorem_primal_full_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.theorem_primal_full_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.theorem_primal_full_mixture

end FormalResearch.ModularBootstrap.Mixtures
