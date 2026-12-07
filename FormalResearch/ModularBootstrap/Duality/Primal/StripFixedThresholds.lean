module

public import FormalResearch.ModularBootstrap.Duality.Primal.PositiveThreshold
public import FormalResearch.ModularBootstrap.Duality.Primal.StripAnalytic

/-!
# `dsl:strip-fixed`(b): weak and constrained thresholds

The half-mass argument of `PositiveThreshold` for *weakly* feasible tests (`g ≢ 0`, `g_vac ≥ 0`,
`g ≥ 0` on `[T, ∞)`) gives `0 < T_weak`.  With `T_weak ≤ T_V` and the finiteness and monotonicity
results of `ConstrainedThreshold` this is the whole of `dsl:strip-fixed`(b):

`0 < T_weak ≤ T_V < ∞` and, for every compact `F ⊂ (0, ∞)`, `0 < T_V ≤ T_F < ∞`.  The bundled
`dsl_strip_fixed` states the whole of Lemma E'-S (`dsl:strip-fixed`), (a) and (b), at every fixed
charge.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.FixedWeight

open Crossing WeightAxioms

variable {prob : FixedWeightProblem} {cTilde : ℝ}

/-- A test with `g ≢ 0` has positive Cardy norm. -/
lemma cardyNorm_pos_of_ne_zero (hc : 12 * prob.totalShift ≤ cTilde) {g : ℝ → ℝ}
    (hg : TestClass prob (cTilde / 12) g) (hnz : ∃ t ≥ 0, g t ≠ 0) :
    0 < prob.cardyNorm (cTilde / 12) g := by
  have ha : prob.totalShift ≤ cTilde / 12 := by linarith
  have hVc := continuous_cardyV prob (cTilde / 12)
  obtain ⟨t₀, ht₀, hgt₀⟩ := hnz
  -- a point of `(0, ∞)` where `g ≠ 0`
  have hex : ∃ t₁ : ℝ, 0 < t₁ ∧ g t₁ ≠ 0 := by
    rcases ht₀.eq_or_lt with h | h
    · by_contra hcon
      push Not at hcon
      have hz : ∀ t, 0 < t → g t = 0 := hcon
      have hlim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
        ((hg.cont 0 (le_refl _)).tendsto).mono_left
          (nhdsWithin_mono _ (fun t ht => le_of_lt ht))
      have hlim0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact (hz t ht).symm)
      have := tendsto_nhds_unique hlim hlim0
      exact hgt₀ (by rw [← h]; exact this)
    · exact ⟨t₀, h, hgt₀⟩
  obtain ⟨t₁, ht₁, hgt₁⟩ := hex
  let f : ℝ → ℝ := fun t => |g t| * prob.cardyV (cTilde / 12) t
  have hfc : ContinuousOn f (Ioi 0) :=
    ((hg.cont.mono Ioi_subset_Ici_self).abs).mul hVc.continuousOn
  have hf0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := fun t ht =>
    mul_nonneg (abs_nonneg _) (prob.cardyV_nonneg ha (le_of_lt ht))
  unfold FixedWeightProblem.cardyNorm
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hf0)) hg.int_cardy]
  have hU : IsOpen (Ioi (0 : ℝ) ∩ {t | f t ≠ 0}) := by
    have := hfc.isOpen_inter_preimage isOpen_Ioi (isOpen_ne : IsOpen {y : ℝ | y ≠ 0})
    simpa [Set.inter_comm] using this
  have hne : (Ioi (0 : ℝ) ∩ {t | f t ≠ 0}).Nonempty := by
    refine ⟨t₁, ht₁, ?_⟩
    show |g t₁| * prob.cardyV (cTilde / 12) t₁ ≠ 0
    exact mul_ne_zero (abs_ne_zero.2 hgt₁) (prob.cardyV_pos ha ht₁).ne'
  have hpos := hU.measure_pos volume hne
  refine lt_of_lt_of_le hpos (measure_mono ?_)
  intro t ht
  exact ⟨ht.2, ht.1⟩

/-- **Weak half-mass argument** (`dsl:strip-fixed`(b)): there is `T₀ > 0` such that every weakly
feasible gap `T` satisfies `T ≥ T₀`. -/
theorem weak_gap_lower_bound (hc : 12 * prob.totalShift ≤ cTilde) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 < T → ∀ g, prob.IsWeaklyFeasible (cTilde / 12) T g → T₀ ≤ T := by
  classical
  have ha : prob.totalShift ≤ cTilde / 12 := by linarith
  obtain ⟨C, hC0, hC⟩ := testClass_sup_le hc
  have hVc := continuous_cardyV prob (cTilde / 12)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hVc.continuousOn
  set B' : ℝ := max B 1 with hB'
  have hB'pos : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hVB : ∀ t ∈ Icc (0 : ℝ) 1, prob.cardyV (cTilde / 12) t ≤ B' := fun t ht => by
    have := hB t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (prob.cardyV_nonneg ha ht.1)] at this
    exact this.trans (le_max_left _ _)
  set T₀ : ℝ := min 1 (1 / (4 * (C + 1) * B')) with hT₀
  have hT₀pos : 0 < T₀ := lt_min one_pos (by positivity)
  refine ⟨T₀, hT₀pos, fun T hT g hg => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨htc, hnz, hvac, hnn⟩ := hg
  have hT1 : T < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hTT : T < 1 / (4 * (C + 1) * B') := lt_of_lt_of_le hlt (min_le_right _ _)
  set M := prob.cardyNorm (cTilde / 12) g with hMdef
  have hMpos : 0 < M := cardyNorm_pos_of_ne_zero hc htc hnz
  set V := prob.cardyV (cTilde / 12) with hV
  have hV0 : ∀ t, 0 ≤ t → 0 ≤ V t := fun t ht => prob.cardyV_nonneg ha ht
  have hint : IntegrableOn (fun t => |g t| * V t) (Ioi 0) := htc.int_cardy
  have hint2 : IntegrableOn (fun t => g t * V t) (Ioi 0) := by
    refine hint.mono' ?_ ?_
    · exact (htc.cont.mono Ioi_subset_Ici_self |>.mul (hVc.continuousOn)).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV0 t (le_of_lt ht))]
  -- negative part
  set gm : ℝ → ℝ := fun t => (|g t| - g t) / 2 with hgm
  have hgm_int : IntegrableOn (fun t => gm t * V t) (Ioi 0) := by
    refine hint.mono' ?_ ?_
    · exact ((((htc.cont.mono Ioi_subset_Ici_self).abs.sub (htc.cont.mono Ioi_subset_Ici_self)).div_const 2).mul
        hVc.continuousOn).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have h0 := hV0 t (le_of_lt ht)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      refine mul_le_mul_of_nonneg_right ?_ h0
      have hg0 := neg_abs_le (g t)
      have hg1 := le_abs_self (g t)
      have hg2 : 0 ≤ (|g t| - g t) / 2 := by linarith
      rw [abs_of_nonneg hg2]
      linarith [abs_nonneg (g t)]
  have hrel : M = (∫ t in Ioi (0 : ℝ), g t * V t) + 2 * ∫ t in Ioi (0 : ℝ), gm t * V t := by
    rw [← integral_const_mul, ← integral_add hint2 (hgm_int.const_mul 2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    ring
  have hvneg : ∫ t in Ioi (0 : ℝ), g t * V t ≤ 0 := by
    have : prob.gVac (cTilde / 12) g = -2 * π * ∫ t in Ioi (0 : ℝ), g t * V t := rfl
    nlinarith [Real.pi_pos]
  -- the negative mass lives on `(0, T]` and is small
  have hN : ∫ t in Ioi (0 : ℝ), gm t * V t ≤ C * M * B' * T := by
    rw [← Ioc_union_Ioi_eq_Ioi hT.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hgm_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi le_rfl)))
      (hgm_int.mono_set (Ioi_subset_Ioi hT.le))]
    have hzero : ∫ t in Ioi T, gm t * V t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have := hnn t (le_of_lt ht)
      have e : gm t = (|g t| - g t) / 2 := rfl
      rw [e, abs_of_nonneg this]; ring
    rw [hzero, add_zero]
    have hb : ∀ t ∈ Ioc (0 : ℝ) T, gm t * V t ≤ C * M * B' := fun t ht => by
      have h1 : gm t ≤ C * M := by
        have := hC g htc t ht.1.le
        refine le_trans ?_ this
        have e : gm t = (|g t| - g t) / 2 := rfl
        rw [e]
        linarith [neg_abs_le (g t), le_abs_self (g t), abs_nonneg (g t)]
      have h2 : V t ≤ B' := hVB t ⟨ht.1.le, ht.2.trans hT1.le⟩
      have hgm0 : 0 ≤ gm t := by
        have e : gm t = (|g t| - g t) / 2 := rfl
        rw [e]; linarith [le_abs_self (g t)]
      exact mul_le_mul h1 h2 (hV0 t ht.1.le) (by positivity)
    calc ∫ t in Ioc (0 : ℝ) T, gm t * V t ≤ ∫ _t in Ioc (0 : ℝ) T, C * M * B' :=
          setIntegral_mono_on (hgm_int.mono_set Ioc_subset_Ioi_self) (integrableOn_const (by simp))
            measurableSet_Ioc hb
      _ = C * M * B' * T := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le]; simp [mul_comm]
  -- contradiction
  have h1 : M / 2 ≤ ∫ t in Ioi (0 : ℝ), gm t * V t := by linarith
  have h2 : C * M * B' * T < M / 2 := by
    have : T * (4 * (C + 1) * B') < 1 := by
      have := (lt_div_iff₀ (by positivity : 0 < 4 * (C + 1) * B')).1 hTT; exact this
    nlinarith [mul_pos hMpos hB'pos, mul_nonneg hC0 hMpos.le, mul_pos hMpos hT]
  linarith

/-- **`0 < T_weak`** at every fixed charge `c̃ > 0` with `12 S ≤ c̃`. -/
theorem T_weak_pos (hc : 12 * prob.totalShift ≤ cTilde) : 0 < prob.T_weak cTilde := by
  obtain ⟨T₀, hT₀, hlow⟩ := weak_gap_lower_bound hc
  have hne := prob.feasible_nonempty hc
  refine lt_of_lt_of_le hT₀ (le_csInf ?_ fun T hT => ?_)
  · obtain ⟨T, hT, g, hg⟩ := hne
    exact ⟨T, hT, g, hg.isWeaklyFeasible⟩
  · obtain ⟨hT0, g, hg⟩ := hT
    exact hlow T hT0 g hg

/-- **`dsl:strip-fixed`(b)** at every fixed charge `c̃ > 0` with `12 S ≤ c̃`:
`0 < T_weak ≤ T_V`, a strictly feasible test exists at some `T ≥ T_V` (so `T_V < ∞`), and for every
compact `F ⊂ (0, ∞)` (possibly empty) the constrained threshold satisfies `0 < T_V ≤ T_F` with a
strictly feasible test on `F ∪ [τ, ∞)` for some `τ > 0` (`T_F < ∞`). -/
theorem dsl_strip_fixed_b (prob : FixedWeightProblem) {cTilde : ℝ} (hc_pos : 0 < cTilde)
    (hc : 12 * prob.totalShift ≤ cTilde) :
    0 < prob.T_weak cTilde ∧ prob.T_weak cTilde ≤ prob.T_V cTilde ∧
    (∃ T : ℝ, 0 < T ∧ (∃ g, prob.IsFeasible (cTilde / 12) T g) ∧ prob.T_V cTilde ≤ T) ∧
    ∀ {F : Set ℝ}, IsCompact F → F ⊆ Ioi 0 →
      0 < prob.T_V cTilde ∧ prob.T_V cTilde ≤ constrainedThreshold prob cTilde F ∧
      ∃ τ : ℝ, 0 < τ ∧ ∃ g, prob.IsFeasibleOn (cTilde / 12) (F ∪ Ici τ) g := by
  refine ⟨T_weak_pos hc, prob.T_weak_le_T_V hc, (T_V_lt_top prob hc_pos hc).2, ?_⟩
  intro F hFc hF
  obtain ⟨τ, hτ, g, hg⟩ := exists_feasible_of_compact prob hc_pos hc hFc hF
  exact ⟨T_V_pos hc_pos hc,
    T_V_le_constrainedThreshold prob (hne := ⟨τ, hτ, g, hg⟩), τ, hτ, g, hg⟩

/-- info: 'FormalResearch.ModularBootstrap.FixedWeight.dsl_strip_fixed_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FixedWeight.dsl_strip_fixed_b

/-- **Lemma E'-S** (`dsl:strip-fixed`, `dual_spectrum_limit.tex`), (a) and (b), for every
`prob : FixedWeightProblem` (a source of the standing class with a single weight) at every fixed
charge `c̃ > 0`, `12 S ≤ c̃`:

(a) `‖g‖_∞ ≤ C₀ M[g]` with `C₀` independent of `c̃`; and for each `c̃` a constant `C` with, for every
test `g`, `∫ |g| K ≤ C M[g]`, `G(b) = g(c̃ b²/3)` (the Hankel continuation) continuous on
`|Im b| ≤ 1/2`, holomorphic on `|Im b| < 1/2`, even, `sup |G| ≤ 2π C M[g]`, and `g|_{[0,∞)` is the
restriction of a real-analytic function on `(-c̃/12, ∞)`;
(b) `0 < T_weak ≤ T_V < ∞` and `0 < T_V ≤ T_F < ∞` for every compact `F ⊂ (0, ∞)`.

The finiteness `T_V, T_F < ∞` is expressed by a strictly feasible test (the thresholds are real
infima). -/
theorem dsl_strip_fixed (prob : FixedWeightProblem) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {cTilde : ℝ} {g : ℝ → ℝ}, 12 * prob.totalShift ≤ cTilde →
      TestClass prob (cTilde / 12) g → ∀ {t : ℝ}, 0 ≤ t →
        |g t| ≤ C₀ * prob.cardyNorm (cTilde / 12) g) ∧
    ∀ {cTilde : ℝ}, 0 < cTilde → 12 * prob.totalShift ≤ cTilde →
      (∃ C : ℝ, 0 < C ∧ ∀ {g : ℝ → ℝ}, TestClass prob (cTilde / 12) g →
        (∫ t in Ioi (0 : ℝ), |g t| * kernelK prob.w (cTilde / 12) t ≤
          C * prob.cardyNorm (cTilde / 12) g) ∧
        ContinuousOn (hankelContinuationW prob.w cTilde g) {b : ℂ | |b.im| ≤ 1 / 2} ∧
        DifferentiableOn ℂ (hankelContinuationW prob.w cTilde g) {b : ℂ | |b.im| < 1 / 2} ∧
        (∀ {b : ℂ}, |b.im| ≤ 1 / 2 →
          ‖hankelContinuationW prob.w cTilde g b‖ ≤ 2 * π * C * prob.cardyNorm (cTilde / 12) g) ∧
        (∀ b : ℂ, hankelContinuationW prob.w cTilde g (-b) = hankelContinuationW prob.w cTilde g b) ∧
        ∃ ĝ : ℝ → ℝ, AnalyticOnNhd ℝ ĝ (Ioi (-(cTilde / 12))) ∧ ∀ t : ℝ, 0 ≤ t → ĝ t = g t) ∧
      (0 < prob.T_weak cTilde ∧ prob.T_weak cTilde ≤ prob.T_V cTilde ∧
        (∃ T : ℝ, 0 < T ∧ (∃ g, prob.IsFeasible (cTilde / 12) T g) ∧ prob.T_V cTilde ≤ T) ∧
        ∀ {F : Set ℝ}, IsCompact F → F ⊆ Ioi 0 →
          0 < prob.T_V cTilde ∧ prob.T_V cTilde ≤ constrainedThreshold prob cTilde F ∧
          ∃ τ : ℝ, 0 < τ ∧ ∃ g, prob.IsFeasibleOn (cTilde / 12) (F ∪ Ici τ) g) := by
  obtain ⟨hsup, hmain⟩ := dsl_strip_fixed_a prob
  refine ⟨hsup, fun {cTilde} hc_pos hc => ⟨?_, dsl_strip_fixed_b prob hc_pos hc⟩⟩
  obtain ⟨C, hC, hg⟩ := hmain hc_pos hc
  refine ⟨C, hC, fun {g} hgt => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hg hgt
  obtain ⟨h5, h6⟩ := dsl_strip_fixed_a_analytic prob hc_pos hc hgt
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- info: 'FormalResearch.ModularBootstrap.FixedWeight.dsl_strip_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FixedWeight.dsl_strip_fixed

end FormalResearch.ModularBootstrap.FixedWeight
