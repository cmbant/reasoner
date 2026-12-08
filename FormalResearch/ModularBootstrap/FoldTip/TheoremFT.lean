module

public import FormalResearch.ModularBootstrap.FoldTip.QuantitativeC5d
public import FormalResearch.ModularBootstrap.FoldTip.ZeroRigidity
public import FormalResearch.ModularBootstrap.FoldTip.DualMeasures
public import FormalResearch.ModularBootstrap.FoldTip.WeightRecoveryGeneral
public import FormalResearch.ModularBootstrap.FoldTip.TwoEdgeSub

/-!
# Theorem FT (`ft:FT`): Abstract Fold-Tip Universality

Source: `CFT/sign_uncertainty/paper/fold_tip_universality.tex`, Theorem FT (`ft:FT`), conclusions
`(C1)`–`(C5d)`; `CFT/sign_uncertainty/paper/fold_dual_measures.tex`, `(D1)`–`(D4)` and `(C5c)`;
`CFT/modular_bootstrap/paper/fold_tip_two_edge.tex`, Theorem FT-2E (`fto1:thm`) and
Proposition FT-Sub (`fto1:sub`).

Conventions formalised here:
* **Effective parameter `c̃ = c`**: Paper I indexes families by `c` with effective large parameter
  `c̃(c) → ∞`; `FoldTipSetting` indexes directly by `c = c̃ → ∞` (reparametrizing via `Filter.Tendsto.comp`
  recovers arbitrary `c̃(c) → ∞`).
* **Implicit measurability (`FoldTipMeasurable S`)**: Paper I (`fold_tip_universality.tex:16-19`)
  implicitly takes admissible `g` and `ρ_c` measurable so `M[g] = ∫ |g| ρ_c < ∞` implies
  `Ψ_g = g ρ_c / M[g] ∈ L¹(0, ∞)`; Lean's Bochner integral requires `AEStronglyMeasurable`,
  recorded explicitly as `FoldTipMeasurable S`.
* **Bochner vs extended-real integrals (`FTDesignPaper`)**: Because Lean's Bochner integral returns `0`
  on non-integrable functions, `FTDesignPaper` explicitly includes `Integrable (U c) (X.window c ν)`
  alongside the limsup pairing inequality `(D1)` (matching the paper's extended-real integral once
  `(D2)` lower-tail nonnegativity and `(H4b)` upper support boundedness `(−∞, B]` hold).

Main declarations:
* `FTDesignPaper`, `FTH4bPaper`, `FTH4bPaper.toFTH4b`, `ft_C5c_paper`: Paper I's `H4b` with `(D1)`
  in limsup form, shown equivalent to `FTH4b` via a compactly supported bump beyond `B`.
* `ft_FT_paper`: the complete abstract Theorem FT (`ft:FT`), deriving all conclusions `(C1)`–`(C5d)`
  from Paper I's hypotheses `H1`–`H4b` (plus `FoldTipMeasurable S`), with physical site offsets,
  uniform remainder constants, and non-vacuous quantification over `H2` envelope witnesses.
* `ft_twoEdge_lower_paper`, `ft_twoEdge_lower_hb_paper`, `ft_sub_paper` (and `toFoldChart` variants):
  `ch`-only chart-coverage closures for `fto1:thm` and `fto1:sub` from `H1 + H2` via
  `ch.canonicalFoldChart hH2.a0_pos`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set Asymptotics
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.FoldTip

open FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.TwoEdgeBootstrap
open FormalResearch.SignUncertainty FormalResearch.Special FormalResearch.ArgPrinciple

/-! ### Paper-faithful `H4b` with limsup `(D1)` (`fold_dual_measures.tex:17`) -/

/-- Paper I's one-sided design (`fold_dual_measures.tex`, `(D1)–(D4)`) with `(D1)` in limsup form:
`∀ ε > 0, ∀ᶠ c, ∀ ν ∈ X.extremal c, ∫ U_c dμ_c ≤ ∫ U_c du + ε`.
Note on integration convention: Lean's Bochner integral returns `0` on non-integrable functions,
so `Integrable (U c) (X.window c ν)` is included explicitly to match the paper's extended-real
pairing integral (where `(D2)` makes `U_c ≥ 0` on `(-∞, b]` and `(H4b)` restricts `μ_c` to `(-∞, B]`). -/
def FTDesignPaper {S : FoldTipSetting} (X : FTCrossingData S) (W : ℝ → ℝ) : Prop :=
  Continuous W ∧ Integrable W ∧
  ∃ U : ℝ → ℝ → ℝ,
    (∃ c0 : ℝ, ∀ c, c0 ≤ c → Continuous (U c) ∧ Integrable (U c) ∧
      ∀ ν ∈ X.extremal c, Integrable (U c) (X.window c ν)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c in atTop, ∀ ν ∈ X.extremal c,
      ∫ u, U c u ∂(X.window c ν) ≤ (∫ u, U c u) + ε) ∧
    (∃ b : ℝ, ∀ᶠ c in atTop, ∀ u : ℝ, u ≤ b → 0 ≤ U c u) ∧
    TendstoLocallyUniformly U W atTop ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ c in atTop, ∫ u : ℝ, U c u ≤ (∫ u : ℝ, W u) + ε

/-- Paper I's **`H4b`** (`ft:H4b`) with `(D1)` in limsup form (`FTDesignPaper`). -/
structure FTH4bPaper {S : FoldTipSetting} (D : ShellHBData) (X : FTCrossingData S) : Prop where
  support_upper : ∃ B : ℝ, ∀ᶠ c in atTop, ∀ ν ∈ X.extremal c,
    IsLocallyFiniteMeasure (X.window c ν) ∧ (X.window c ν) (Ioi B) = 0
  support_limit : ∀ (cs : ℕ → ℝ) (ν : ℕ → Measure ℝ) (xs : ℕ → ℝ) (x : ℝ),
    Tendsto cs atTop atTop → (∀ j, ν j ∈ X.extremal (cs j)) →
    (∀ j, xs j ∈ (X.window (cs j) (ν j)).support) → Tendsto xs atTop (𝓝 x) → x ∈ hbSupport D
  pos_design : ∃ W : ℝ → ℝ, (∀ u ∈ hbSupport D, 0 < W u) ∧ FTDesignPaper X W
  test_one : FTDesignPaper X (fun u => (D.G (u : ℂ)).re)
  test_simple : ∀ z ∈ D.S, ∃ δ : ℝ, 0 < δ ∧
    ∀ p : ℝ, 0 < |p - z| → |p - z| < δ → (z = D.tm → p < 0) →
      FTDesignPaper X (fun u => (hbSimpleTest D z p (u : ℂ)).re)
  test_paired : ∀ (k : ℕ), D.S.card ≤ k → ∀ (b q : ℝ),
    b < 0 → b ≠ hbZeroEnum D k → q < 0 → q ≠ D.tm → q ≠ hbZeroEnum D k →
    (∀ t ∈ D.S, t ≠ D.tm → q < t) →
      FTDesignPaper X (fun u => (hbPairedTest D k b q (u : ℂ)).re)

/-- Exact `FTDesign` is a special case of limsup `FTDesignPaper`. -/
lemma FTDesign.toPaper {S : FoldTipSetting} {X : FTCrossingData S} {W : ℝ → ℝ}
    (h : FTDesign X W) : FTDesignPaper X W := by
  obtain ⟨hWc, hWi, U, ⟨c0, hc0⟩, hb, hlu, hlim⟩ := h
  refine ⟨hWc, hWi, U, ⟨c0, fun c hc => ⟨(hc0 c hc).1, (hc0 c hc).2.1, fun ν hν => ((hc0 c hc).2.2 ν hν).1⟩⟩,
    fun ε hε => eventually_atTop.mpr ⟨c0, fun c hc ν hν => by linarith only [((hc0 c hc).2.2 ν hν).2, hε]⟩,
    hb, hlu, hlim⟩

/-- Every `FTH4b` satisfies `FTH4bPaper`. -/
lemma FTH4b.toFTH4bPaper {S : FoldTipSetting} {D : ShellHBData} {X : FTCrossingData S}
    (h : FTH4b D X) : FTH4bPaper D X where
  support_upper := h.support_upper
  support_limit := h.support_limit
  pos_design := let ⟨W, hpos, hdes⟩ := h.pos_design; ⟨W, hpos, hdes.toPaper⟩
  test_one := h.test_one.toPaper
  test_simple z hz := let ⟨δ, hδ, hp⟩ := h.test_simple z hz; ⟨δ, hδ, fun p h1 h2 h3 => (hp p h1 h2 h3).toPaper⟩
  test_paired k hk b q h1 h2 h3 h4 h5 h6 := (h.test_paired k hk b q h1 h2 h3 h4 h5 h6).toPaper

/-- Unit-area continuous tent bump supported in `[B + 1, B + 3] ⊂ (B, ∞)`. -/
private def tentBump (B u : ℝ) : ℝ := max 0 (1 - |u - (B + 2)|)

private lemma tentBump_continuous (B : ℝ) : Continuous (tentBump B) :=
  continuous_const.max (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const)))

private lemma tentBump_nonneg (B u : ℝ) : 0 ≤ tentBump B u := le_max_left _ _

private lemma tentBump_le_one (B u : ℝ) : tentBump B u ≤ 1 :=
  max_le zero_le_one (by linarith only [abs_nonneg (u - (B + 2))])

private lemma tentBump_eq_zero_of_le (B : ℝ) {u : ℝ} (hu : u ≤ B + 1) : tentBump B u = 0 := by
  unfold tentBump; rw [max_eq_left_iff]
  have : 1 ≤ |u - (B + 2)| := by rw [abs_of_nonpos (by linarith only [hu])]; linarith only [hu]
  linarith only [this]

private lemma tentBump_eq_zero_of_ge (B : ℝ) {u : ℝ} (hu : B + 3 ≤ u) : tentBump B u = 0 := by
  unfold tentBump; rw [max_eq_left_iff]
  have : 1 ≤ |u - (B + 2)| := by rw [abs_of_nonneg (by linarith only [hu])]; linarith only [hu]
  linarith only [this]

private lemma tentBump_integrable_and_integral (B : ℝ) :
    Integrable (tentBump B) ∧ ∫ u : ℝ, tentBump B u = 1 := by
  have hsupp : Function.support (tentBump B) ⊆ Icc (B + 1) (B + 3) := by
    intro u hu
    rw [Function.mem_support] at hu
    constructor
    · by_contra hlt; exact hu (tentBump_eq_zero_of_le B (le_of_not_ge hlt))
    · by_contra hgt; exact hu (tentBump_eq_zero_of_ge B (le_of_not_ge hgt))
  have hint : Integrable (tentBump B) :=
    (tentBump_continuous B).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
  refine ⟨hint, ?_⟩
  have h1 : ∫ u : ℝ, tentBump B u = ∫ u in (B + 1)..(B + 3), tentBump B u := by
    rw [intervalIntegral.integral_of_le (by linarith only []), ← integral_Icc_eq_integral_Ioc]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      by_contra hne; exact hu (hsupp hne)
  rw [h1]
  have hsplit : ∫ u in (B + 1)..(B + 3), tentBump B u =
      (∫ u in (B + 1)..(B + 2), tentBump B u) + ∫ u in (B + 2)..(B + 3), tentBump B u :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((tentBump_continuous B).intervalIntegrable _ _)
      ((tentBump_continuous B).intervalIntegrable _ _)).symm
  rw [hsplit]
  have hleft : ∫ u in (B + 1)..(B + 2), tentBump B u = 1 / 2 := by
    have hcongr : EqOn (tentBump B) (fun u => u - (B + 1)) (uIcc (B + 1) (B + 2)) := by
      intro u hu; rw [uIcc_of_le (by linarith only [])] at hu
      unfold tentBump; rw [abs_of_nonpos (by linarith only [hu.2]), max_eq_right (by linarith only [hu.1])]; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub (f := fun x : ℝ => x) (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hright : ∫ u in (B + 2)..(B + 3), tentBump B u = 1 / 2 := by
    have hcongr : EqOn (tentBump B) (fun u => (B + 3) - u) (uIcc (B + 2) (B + 3)) := by
      intro u hu; rw [uIcc_of_le (by linarith only [])] at hu
      unfold tentBump; rw [abs_of_nonneg (by linarith only [hu.1]), max_eq_right (by linarith only [hu.2])]; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub (g := fun x : ℝ => x) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring
  linarith only [hleft, hright]

/-- Under a uniform upper support bound `μ_c(Ioi B) = 0`, any limsup design `FTDesignPaper X W`
upgrades to an exact design `FTDesign X W` by adding `ε_c * tentBump B` supported in `(B, ∞)`. -/
lemma FTDesignPaper.toFTDesign {S : FoldTipSetting} {X : FTCrossingData S} {W : ℝ → ℝ}
    {B : ℝ} (hB : ∀ᶠ c in atTop, ∀ ν ∈ X.extremal c, (X.window c ν) (Ioi B) = 0)
    (h : FTDesignPaper X W) : FTDesign X W := by
  classical
  obtain ⟨hWc, hWi, U, ⟨c0, hc0⟩, hD1, ⟨b, hb⟩, hlu, hD4⟩ := h
  obtain ⟨htent_int, htent_one⟩ := tentBump_integrable_and_integral B
  obtain ⟨c1, hc1⟩ := eventually_atTop.mp (hB.and (hD1 1 one_pos))
  let cStart : ℝ := max c0 c1
  let gap : ℝ → ℝ := fun c =>
    sSup ({(0 : ℝ)} ∪ {r : ℝ | ∃ ν ∈ X.extremal c, r = (∫ u, U c u ∂(X.window c ν)) - ∫ u, U c u})
  have hgap_props : ∀ c, cStart ≤ c →
      0 ≤ gap c ∧ ∀ ν ∈ X.extremal c, (∫ u, U c u ∂(X.window c ν)) - ∫ u, U c u ≤ gap c := by
    intro c hc
    have hc1' : c1 ≤ c := (le_max_right _ _).trans hc
    have hbdd : BddAbove ({(0 : ℝ)} ∪ {r : ℝ | ∃ ν ∈ X.extremal c,
        r = (∫ u, U c u ∂(X.window c ν)) - ∫ u, U c u}) := by
      refine ⟨1, ?_⟩
      rintro r (rfl | ⟨ν, hν, rfl⟩)
      · exact zero_le_one
      · linarith only [(hc1 c hc1').2 ν hν]
    exact ⟨le_csSup hbdd (Or.inl rfl), fun ν hν => le_csSup hbdd (Or.inr ⟨ν, hν, rfl⟩)⟩
  have hgap_zero : Tendsto gap atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_ge_atTop cStart, hD1 (ε / 2) (half_pos hε)] with c hc hεc
    have h0 : 0 ≤ gap c := (hgap_props c hc).1
    have hle : gap c ≤ ε / 2 := by
      refine csSup_le ⟨0, Or.inl rfl⟩ ?_
      rintro r (rfl | ⟨ν, hν, rfl⟩)
      · linarith only [hε]
      · linarith only [hεc ν hν]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith only [hle, hε]
  let U' : ℝ → ℝ → ℝ := fun c u => U c u + gap c * tentBump B u
  refine ⟨hWc, hWi, U', ⟨cStart, fun c hc => ?_⟩, ⟨b, ?_⟩, ?_, ?_⟩
  · have hc0' : c0 ≤ c := (le_max_left _ _).trans hc
    have hc1' : c1 ≤ c := (le_max_right _ _).trans hc
    obtain ⟨hUc, hUi, hUmu⟩ := hc0 c hc0'
    refine ⟨hUc.add (continuous_const.mul (tentBump_continuous B)),
      hUi.add (htent_int.const_mul (gap c)), fun ν hν => ?_⟩
    have hμB : (X.window c ν) (Ioi B) = 0 := (hc1 c hc1').1 ν hν
    have hae0 : (fun u => gap c * tentBump B u) =ᵐ[X.window c ν] 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμB] with u hu
      have hle : u ≤ B := not_lt.mp hu
      simp only [Pi.zero_apply, mul_eq_zero]
      exact Or.inr (tentBump_eq_zero_of_le B (by linarith only [hle]))
    have hbump_int_μ : Integrable (fun u => gap c * tentBump B u) (X.window c ν) :=
      (integrable_zero _ _ _).congr hae0.symm
    have hbump_zero_μ : ∫ u, gap c * tentBump B u ∂(X.window c ν) = 0 := by
      rw [integral_congr_ae hae0]; simp
    refine ⟨(hUmu ν hν).add hbump_int_μ, ?_⟩
    rw [integral_add (hUmu ν hν) hbump_int_μ, hbump_zero_μ, add_zero,
      integral_add hUi (htent_int.const_mul (gap c)), integral_const_mul, htent_one, mul_one]
    linarith only [(hgap_props c hc).2 ν hν]
  · filter_upwards [eventually_ge_atTop cStart, hb] with c hc hbc u hub
    have hnn : 0 ≤ gap c * tentBump B u := mul_nonneg (hgap_props c hc).1 (tentBump_nonneg B u)
    dsimp only [U']; linarith only [hbc u hub, hnn]
  · rw [tendstoLocallyUniformly_iff_forall_isCompact] at hlu ⊢
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 := Metric.tendstoUniformlyOn_iff.mp (hlu K hK) (ε / 2) (half_pos hε)
    have h2 := Metric.tendsto_nhds.mp hgap_zero (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop cStart, h1, h2] with c hc h1c h2c u hu
    have h0 : 0 ≤ gap c := (hgap_props c hc).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at h2c
    have h1u := h1c u hu
    rw [Real.dist_eq] at h1u ⊢
    have hb_bd : |gap c * tentBump B u| ≤ gap c := by
      rw [abs_of_nonneg (mul_nonneg h0 (tentBump_nonneg B u))]
      exact mul_le_of_le_one_right h0 (tentBump_le_one B u)
    dsimp only [U']
    have htr : |W u - (U c u + gap c * tentBump B u)| ≤ |W u - U c u| + |gap c * tentBump B u| := by
      rw [show W u - (U c u + gap c * tentBump B u) = (W u - U c u) - gap c * tentBump B u by ring]
      exact abs_sub (W u - U c u) (gap c * tentBump B u)
    linarith only [htr, h1u, hb_bd, h2c]
  · intro ε hε
    filter_upwards [eventually_ge_atTop cStart, hD4 (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.mp hgap_zero (ε / 2) (half_pos hε)] with c hc h4c hgc
    have hc0' : c0 ≤ c := (le_max_left _ _).trans hc
    have h0 : 0 ≤ gap c := (hgap_props c hc).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hgc
    dsimp only [U']
    rw [integral_add (hc0 c hc0').2.1 (htent_int.const_mul (gap c)), integral_const_mul, htent_one, mul_one]
    linarith only [h4c, hgc]

/-- Paper I's limsup `H4b` (`FTH4bPaper`) implies exact `FTH4b`. -/
lemma FTH4bPaper.toFTH4b {S : FoldTipSetting} {D : ShellHBData} {X : FTCrossingData S}
    (h : FTH4bPaper D X) : FTH4b D X := by
  obtain ⟨B, hB⟩ := h.support_upper
  have hB0 : ∀ᶠ c in atTop, ∀ ν ∈ X.extremal c, (X.window c ν) (Ioi B) = 0 :=
    hB.mono fun c hc ν hν => (hc ν hν).2
  exact
    { support_upper := ⟨B, hB⟩
      support_limit := h.support_limit
      pos_design := let ⟨W, hpos, hdes⟩ := h.pos_design; ⟨W, hpos, hdes.toFTDesign hB0⟩
      test_one := h.test_one.toFTDesign hB0
      test_simple := fun z hz => let ⟨δ, hδ, hp⟩ := h.test_simple z hz
        ⟨δ, hδ, fun p h1 h2 h3 => (hp p h1 h2 h3).toFTDesign hB0⟩
      test_paired := fun k hk b q h1 h2 h3 h4 h5 h6 =>
        (h.test_paired k hk b q h1 h2 h3 h4 h5 h6).toFTDesign hB0 }

/-- **Conclusion `(C5c)` under paper-faithful `FTH4bPaper`** (`fold_dual_measures.tex`, `(C5c)`):
under `FTH4bPaper D X` (with `(D1)` in limsup form), along every sequence `cs j → ∞` of extremal
dual measures `ν j ∈ X.extremal (cs j)`, the rescaled window measures `μ j = X.window (cs j) (ν j)`
are locally bounded, converge vaguely to `hbQuadMeasure D`, and lose no positive pairing mass
along any `FTDesignPaper` whose limit `W` satisfies `∫ W dμ_H = ∫ W du`. -/
theorem ft_C5c_paper {S : FoldTipSetting} (D : ShellHBData) (X : FTCrossingData S)
    (hH4b : FTH4bPaper D X) (cs : ℕ → ℝ) (ν : ℕ → Measure ℝ)
    (hcs : Tendsto cs atTop atTop) (hν : ∀ j, ν j ∈ X.extremal (cs j)) :
    let μ : ℕ → Measure ℝ := fun j => X.window (cs j) (ν j)
    ∃ j₀ : ℕ, (∀ j, j₀ ≤ j → IsLocallyFiniteMeasure (μ j)) ∧
      (∀ (μ' : ℕ → Measure ℝ), (∀ j, μ' j = μ (j + j₀)) →
        LocallyBounded μ' ∧
        IsVagueLimit atTop μ' (hbQuadMeasure D) ∧
        ∀ {W : ℝ → ℝ}, FTDesignPaper X W →
          (Integrable W (hbQuadMeasure D) ∧ ∫ u, W u ∂(hbQuadMeasure D) = ∫ u, W u) →
          ∀ (des : SeqDesign μ'), des.W = W →
            ∀ {ε : ℝ}, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
              ∀ᶠ j in atTop, ∫ u in Iio (-R), des.U j u ∂(μ' j) ≤ ε) := by
  obtain ⟨B, hB⟩ := hH4b.support_upper
  have hB0 : ∀ᶠ c in atTop, ∀ ν ∈ X.extremal c, (X.window c ν) (Ioi B) = 0 :=
    hB.mono fun c hc ν hν => (hc ν hν).2
  obtain ⟨j₀, hloc, hmain⟩ := ft_C5c D X hH4b.toFTH4b cs ν hcs hν
  refine ⟨j₀, hloc, fun μ' hμ' => ?_⟩
  obtain ⟨hbd, hvag, hnoesc⟩ := hmain μ' hμ'
  exact ⟨hbd, hvag, fun {W} hdesP hWeq des hdesW {ε} hε =>
    hnoesc (hdesP.toFTDesign hB0) hWeq des hdesW hε⟩

/-! ### Headline: Abstract Theorem FT (`ft:FT`) -/

/-- **Theorem FT (`ft:FT`, Paper I `fold_tip_universality.tex`, abstract form)**:
Under Paper I's hypotheses `H1` (`FTH1 S`) and `H2` (`FTH2 S ch c0 a0 N0 q ς δ`, with effective
parameter `c̃ = c → ∞`), together with the implicit measurability condition `FoldTipMeasurable S`
(`M[g] < ∞ ⟹ Ψ_g ∈ L¹(0, ∞)`), ALL conclusions `(C1)`–`(C5d)` hold with no external
violator-family or chart-coverage hypotheses:
1. **`(C1)`**: slope lower bound `T ≥ ξ_* c - C c^{1/3}` (and `EReal` threshold form);
2. **`(C2)`**: Airy lower bound `T ≥ ξ_* c + (A - ε) c^{1/3}` and, under `H3`, sharp threshold
   `(T_c - ξ_* c) / c^{1/3} → A = |a₁| / β`;
3. **`(C3)`**: parameter-form lower remainder (without `H2+`) and logarithmic lower remainder
   `T ≥ ξ_* c + A c^{1/3} - C' log c` under `H2+` (`FTH2plus S ς δ`), plus threshold form under `H3`;
4. **`(C4)`**: conditional recovery upper bound `T_c ≤ ξ_* c + A c^{1/3} + o(c^{1/3})` under `H3`;
5. **`(C5a)`**: along any feasible family with `T c ≤ ξ_* c + A c^{1/3} + o(c^{1/3})`, every `H2`
   holomorphic envelope witness family `Ψh` converges locally uniformly on `ℂ` to `G_Ai / ‖G_Ai‖₁`,
   the truncated chart profiles converge in `L¹(ℝ)` to `ShellHBData.airy.normG`, and
   `S.mass c (g c) → 0`;
6. **`(C5b)`**: under `H4a` and `T c ≤ ξ_* c + A c^{1/3} + o(c^{1/3})`, zero-pattern rigidity of
   the analytic continuation `G_c` of `S.ev (g c) (c Re ξ_c(u))` near `a₁`, near each `a_n`
   (`n ≥ 2`), and off the Airy zeros;
7. **`(C5c)`**: at any Hermite–Biehler level `D : ShellHBData` under `H4b` (`FTH4bPaper D X`),
   local boundedness, vague convergence `μ_c → hbQuadMeasure D`, and no mass escape;
8. **`(C5d)`**: at every `D : ShellHBData` with physical site coordinates
   `xSite t = ξ_* c - (t / β) c^{1/3} + r_{t,c}`, the qualitative liminf bound, witness-quantified
   profile rigidity (`Ψh → D.G / ‖D.G‖₁`, `L¹` convergence, `S.mass → 0`), uniform quantitative
   parameter-form remainder (`ft:param-remainder`), uniform logarithmic remainder under `H2+` and
   `D_off = O(log c)`, and zero-pattern rigidity under `H4a`. -/
theorem ft_FT_paper {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ) :
    -- (C1) Slope lower bound
    (∃ C c₁ : ℝ, 0 ≤ C ∧ max c0 S.cMin ≤ c₁ ∧
      ∀ c : ℝ, c₁ ≤ c →
        (∀ (T : ℝ) (g : S.Comp), S.feasible c T g → S.scale.slope * c - C * c ^ (1 / 3 : ℝ) ≤ T) ∧
        ((S.scale.slope * c - C * c ^ (1 / 3 : ℝ) : ℝ) : EReal) ≤ S.thresholdEReal c) ∧
    -- (C2) Sharp Airy threshold
    ((∀ {ε : ℝ}, 0 < ε → ∀ᶠ c in atTop, ∀ (T : ℝ) (g : S.Comp), S.feasible c T g →
        S.scale.slope * c + (S.scale.A - ε) * c ^ (1 / 3 : ℝ) ≤ T) ∧
      (FTH3 S → Tendsto (fun c => (S.threshold c - S.scale.slope * c) / c ^ (1 / 3 : ℝ))
        atTop (𝓝 S.scale.A))) ∧
    -- (C3) Lower remainder: parameter form (without H2+) and logarithmic form (under H2+)
    ((∀ {η : ℝ → ℝ},
        (∀ᶠ c in atTop, 0 ≤ η c) → Tendsto η atTop (𝓝 0) → FTH1With S η →
        ∃ C_rem : ℝ, 0 < C_rem ∧ ∀ᶠ c in atTop,
          ∀ (T : ℝ) (g : S.Comp), S.feasible c T g →
            S.scale.slope * c + S.scale.A * c ^ (1 / 3 : ℝ) -
              C_rem * (Real.log c +
                c ^ (1 / 3 : ℝ) * (ς c + η c + δ (S.scale.A + 1) c) +
                c ^ (-(1 / 3 : ℝ))) ≤ T) ∧
      (FTH2plus S ς δ →
        ∃ C' : ℝ, 0 < C' ∧
          (∀ᶠ c in atTop, ∀ (T : ℝ) (g : S.Comp), S.feasible c T g →
            S.scale.slope * c + S.scale.A * c ^ (1 / 3 : ℝ) - C' * Real.log c ≤ T) ∧
          (FTH3 S → ∀ᶠ c in atTop,
            S.scale.slope * c + S.scale.A * c ^ (1 / 3 : ℝ) - C' * Real.log c ≤ S.threshold c))) ∧
    -- (C4) Conditional recovery upper bound under H3
    (FTH3 S → ∃ R : ℝ → ℝ, R =o[atTop] (fun c : ℝ => c ^ (1 / 3 : ℝ)) ∧
      ∀ᶠ c in atTop, S.threshold c ≤ S.scale.slope * c + S.scale.A * c ^ (1 / 3 : ℝ) + R c) ∧
    -- (C5a) Profile rigidity & vanishing mass at the Airy level
    (∀ {T : ℝ → ℝ} {g : ℝ → S.Comp},
      (∀ᶠ c in atTop, S.feasible c (T c) (g c)) →
      (∃ R : ℝ → ℝ, R =o[atTop] (fun c : ℝ => c ^ (1 / 3 : ℝ)) ∧
        ∀ᶠ c in atTop, T c ≤ S.scale.slope * c + S.scale.A * c ^ (1 / 3 : ℝ) + R c) →
      (∀ {C0 κ : ℝ} {Ψh : ℝ → ℂ → ℂ}, 0 < C0 → 0 < κ →
        (∀ᶠ c in atTop, AnalyticOnNhd ℂ (Ψh c) (closedBall (0 : ℂ) (discRadius a0 c))) →
        (∀ᶠ c in atTop, ∀ u : ℝ, |u| ≤ discRadius a0 c →
          (Ψh c (u : ℂ)).im = 0 ∧
          |ch.PsiT S c (g c) u - (Ψh c (u : ℂ)).re| ≤ C0 * Real.exp (-κ * c)) →
        (∀ᶠ c in atTop, ∀ u ∈ closedBall (0 : ℂ) (discRadius a0 c),
          ¬ (u.im = 0 ∧ u.re ≤ 0) →
          ‖Ψh c u‖ ≤ C0 * airyEnv u * Real.exp (ς c * (u ^ (1 / 2 : ℂ)).re) *
            (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q)) →
        TendstoLocallyUniformlyOn Ψh
          (fun z => airyExtremal z / ((∫ x : ℝ, ‖airyExtremal (x : ℂ)‖ : ℝ) : ℂ)) atTop univ) ∧
      Tendsto (fun c => ∫ u : ℝ,
        |(Icc (-discRadius a0 c) (discRadius a0 c)).indicator (ch.PsiT S c (g c)) u -
          ShellHBData.airy.normG u|) atTop (𝓝 0) ∧
      Tendsto (fun c => S.mass c (g c)) atTop (𝓝 0)) ∧
    -- (C5b) Zero-pattern rigidity under H4a
    (FTH4a S ch c0 a0 N0 q ς δ →
      ∀ {T : ℝ → ℝ} {g : ℝ → S.Comp},
        (∀ᶠ c in atTop, S.feasible c (T c) (g c)) →
        (∃ R : ℝ → ℝ, R =o[atTop] (fun c : ℝ => c ^ (1 / 3 : ℝ)) ∧
          ∀ᶠ c in atTop, T c ≤ S.scale.slope * c + S.scale.A * c ^ (1 / 3 : ℝ) + R c) →
        ∃ Gc : ℝ → ℂ → ℂ,
          (∀ K : Set ℂ, IsCompact K → ∀ᶠ c in atTop,
            AnalyticOnNhd ℂ (Gc c) K ∧
            ∀ u : ℝ, (u : ℂ) ∈ K → Gc c (u : ℂ) = ((S.ev (g c) (c * (ch.xic c (u : ℂ)).re) : ℝ) : ℂ)) ∧
          (∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ c in atTop,
            ∃ x : ℝ, |x - airyZero 1| < r ∧ Gc c (x : ℂ) = 0 ∧ analyticOrderNatAt (Gc c) (x : ℂ) = 1 ∧
              ∀ z ∈ ball (airyZero 1 : ℂ) r, Gc c z = 0 → z = (x : ℂ)) ∧
          (∀ n : ℕ, 2 ≤ n →
            ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ c in atTop,
              zeroCount (Gc c) (airyZero n : ℂ) r = 2 ∧
              ((∃ x : ℝ, |x - airyZero n| < r ∧ Gc c (x : ℂ) = 0 ∧ analyticOrderNatAt (Gc c) (x : ℂ) = 2 ∧
                  ∀ z ∈ ball (airyZero n : ℂ) r, Gc c z = 0 → z = (x : ℂ)) ∨
               (∃ w : ℂ, w ∈ ball (airyZero n : ℂ) r ∧ 0 < w.im ∧ Gc c w = 0 ∧ Gc c (starRingEnd ℂ w) = 0 ∧
                  analyticOrderNatAt (Gc c) w = 1 ∧ analyticOrderNatAt (Gc c) (starRingEnd ℂ w) = 1 ∧
                  ∀ z ∈ ball (airyZero n : ℂ) r, Gc c z = 0 → z = w ∨ z = starRingEnd ℂ w))) ∧
          (∀ K W : Set ℂ, IsCompact K → IsOpen W → (∀ z ∈ K, airyAiC z = 0 → z ∈ W) →
            ∀ᶠ c in atTop, ∀ z ∈ K \ W, Gc c z ≠ 0)) ∧
    -- (C5c) Dual-measure convergence at any Hermite–Biehler level under H4b
    (∀ (D : ShellHBData) (X : FTCrossingData S), FTH4bPaper D X →
      ∀ (cs : ℕ → ℝ) (ν : ℕ → Measure ℝ),
        Tendsto cs atTop atTop → (∀ j, ν j ∈ X.extremal (cs j)) →
        let μ : ℕ → Measure ℝ := fun j => X.window (cs j) (ν j)
        ∃ j₀ : ℕ, (∀ j, j₀ ≤ j → IsLocallyFiniteMeasure (μ j)) ∧
          (∀ (μ' : ℕ → Measure ℝ), (∀ j, μ' j = μ (j + j₀)) →
            LocallyBounded μ' ∧
            IsVagueLimit atTop μ' (hbQuadMeasure D) ∧
            ∀ {W : ℝ → ℝ}, FTDesignPaper X W →
              (Integrable W (hbQuadMeasure D) ∧ ∫ u, W u ∂(hbQuadMeasure D) = ∫ u, W u) →
              ∀ (des : SeqDesign μ'), des.W = W →
                ∀ {ε : ℝ}, 0 < ε → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
                  ∀ᶠ j in atTop, ∫ u in Iio (-R), des.U j u ∂(μ' j) ≤ ε)) ∧
    -- (C5d) All Hermite–Biehler levels D : ShellHBData (physical site offsets)
    (∀ (D : ShellHBData),
      -- (C5d-liminf)
      (∀ (xSite : D.S → ℝ → ℝ),
        (∀ t : D.S, (t : ℝ) ≠ D.tm →
          (fun c => xSite t c - (S.scale.slope * c - ((t : ℝ) / S.scale.beta) * c ^ (1 / 3 : ℝ))) =o[atTop]
            fun c : ℝ => c ^ (1 / 3 : ℝ)) →
        ∀ {ε : ℝ}, 0 < ε → ∀ᶠ c in atTop, ∀ (T : ℝ) (g : S.Comp),
          S.feasible c T g → (∀ t : D.S, (t : ℝ) ≠ D.tm → 0 ≤ S.ev g (xSite t c)) →
          S.scale.slope * c + (-D.tm / S.scale.beta - ε) * c ^ (1 / 3 : ℝ) ≤ T) ∧
      -- (C5d-qual)
      (∀ {T : ℝ → ℝ} {g : ℝ → S.Comp} (xSite : D.S → ℝ → ℝ),
        (∀ᶠ c in atTop, S.feasible c (T c) (g c)) →
        Tendsto (fun c => (T c - S.scale.slope * c) / c ^ (1 / 3 : ℝ)) atTop (𝓝 (-D.tm / S.scale.beta)) →
        (∀ t : D.S, (t : ℝ) ≠ D.tm →
          (fun c => xSite t c - (S.scale.slope * c - ((t : ℝ) / S.scale.beta) * c ^ (1 / 3 : ℝ))) =o[atTop]
            fun c : ℝ => c ^ (1 / 3 : ℝ)) →
        (∀ t : D.S, (t : ℝ) ≠ D.tm → ∀ᶠ c in atTop, 0 ≤ S.ev (g c) (xSite t c)) →
        (∀ {C0 κ : ℝ} {Ψh : ℝ → ℂ → ℂ}, 0 < C0 → 0 < κ →
          (∀ᶠ c in atTop, AnalyticOnNhd ℂ (Ψh c) (closedBall (0 : ℂ) (discRadius a0 c))) →
          (∀ᶠ c in atTop, ∀ u : ℝ, |u| ≤ discRadius a0 c →
            (Ψh c (u : ℂ)).im = 0 ∧
            |ch.PsiT S c (g c) u - (Ψh c (u : ℂ)).re| ≤ C0 * Real.exp (-κ * c)) →
          (∀ᶠ c in atTop, ∀ u ∈ closedBall (0 : ℂ) (discRadius a0 c),
            ¬ (u.im = 0 ∧ u.re ≤ 0) →
            ‖Ψh c u‖ ≤ C0 * airyEnv u * Real.exp (ς c * (u ^ (1 / 2 : ℂ)).re) *
              (1 + ‖u‖) ^ N0 * ((u ^ (1 / 2 : ℂ)).re) ^ (-q)) →
          TendstoLocallyUniformlyOn Ψh
            (fun z => D.G z / ((∫ x : ℝ, ‖D.G (x : ℂ)‖ : ℝ) : ℂ)) atTop univ) ∧
        Tendsto (fun c => ∫ u : ℝ,
          |(Icc (-discRadius a0 c) (discRadius a0 c)).indicator (ch.PsiT S c (g c)) u -
            D.normG u|) atTop (𝓝 0) ∧
        Tendsto (fun c => S.mass c (g c)) atTop (𝓝 0)) ∧
      -- (C5d-param)
      (∀ {η D_off : ℝ → ℝ},
        (∀ᶠ c in atTop, 0 ≤ η c) → Tendsto η atTop (𝓝 0) → FTH1With S η →
        (∀ᶠ c in atTop, 0 ≤ D_off c) →
        (D_off =o[atTop] fun c : ℝ => c ^ (1 / 3 : ℝ)) →
        ∃ C_rem : ℝ, 0 < C_rem ∧ ∀ᶠ c in atTop,
          ∀ (T : ℝ) (g : S.Comp) (xSite : D.S → ℝ),
            S.feasible c T g →
            (∀ t : D.S, (t : ℝ) ≠ D.tm →
              |xSite t - (S.scale.slope * c - ((t : ℝ) / S.scale.beta) * c ^ (1 / 3 : ℝ))| ≤ D_off c ∧
              0 ≤ S.ev g (xSite t)) →
            S.scale.slope * c - (D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) -
              C_rem * (D_off c + Real.log c +
                c ^ (1 / 3 : ℝ) * (ς c + η c + δ (-D.tm / S.scale.beta + 1) c) +
                c ^ (-(1 / 3 : ℝ))) ≤ T) ∧
      -- (C5d-log)
      (FTH2plus S ς δ →
        ∀ {D_off : ℝ → ℝ}, (∀ᶠ c in atTop, 0 ≤ D_off c) →
          (D_off =O[atTop] Real.log) →
          ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ c in atTop,
            ∀ (T : ℝ) (g : S.Comp) (xSite : D.S → ℝ),
              S.feasible c T g →
              (∀ t : D.S, (t : ℝ) ≠ D.tm →
                |xSite t - (S.scale.slope * c - ((t : ℝ) / S.scale.beta) * c ^ (1 / 3 : ℝ))| ≤ D_off c ∧
                0 ≤ S.ev g (xSite t)) →
              S.scale.slope * c - (D.tm / S.scale.beta) * c ^ (1 / 3 : ℝ) - C' * Real.log c ≤ T) ∧
      -- (C5d-zeros)
      (FTH4a S ch c0 a0 N0 q ς δ →
        ∀ {T : ℝ → ℝ} {g : ℝ → S.Comp} (xSite : D.S → ℝ → ℝ),
          (∀ᶠ c in atTop, S.feasible c (T c) (g c)) →
          Tendsto (fun c => (T c - S.scale.slope * c) / c ^ (1 / 3 : ℝ)) atTop (𝓝 (-D.tm / S.scale.beta)) →
          (∀ t : D.S, (t : ℝ) ≠ D.tm →
            (fun c => xSite t c - (S.scale.slope * c - ((t : ℝ) / S.scale.beta) * c ^ (1 / 3 : ℝ))) =o[atTop]
              fun c : ℝ => c ^ (1 / 3 : ℝ)) →
          (∀ t : D.S, (t : ℝ) ≠ D.tm → ∀ᶠ c in atTop, 0 ≤ S.ev (g c) (xSite t c)) →
          ∃ Gc : ℝ → ℂ → ℂ,
            (∀ K : Set ℂ, IsCompact K → ∀ᶠ c in atTop,
              AnalyticOnNhd ℂ (Gc c) K ∧
              ∀ u : ℝ, (u : ℂ) ∈ K → Gc c (u : ℂ) = ((S.ev (g c) (c * (ch.xic c (u : ℂ)).re) : ℝ) : ℂ)) ∧
            (∀ t ∈ D.S, ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ c in atTop,
              ∃ x : ℝ, |x - t| < r ∧ Gc c (x : ℂ) = 0 ∧ analyticOrderNatAt (Gc c) (x : ℂ) = 1 ∧
                ∀ z ∈ ball (t : ℂ) r, Gc c z = 0 → z = (x : ℂ)) ∧
            (∀ z₀ : ℂ, airyPQN D.P D.Q z₀ = 0 → z₀.re ∉ D.S →
              ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ c in atTop,
                zeroCount (Gc c) z₀ r = 2 ∧
                ((∃ x : ℝ, |x - z₀.re| < r ∧ Gc c (x : ℂ) = 0 ∧ analyticOrderNatAt (Gc c) (x : ℂ) = 2 ∧
                    ∀ z ∈ ball z₀ r, Gc c z = 0 → z = (x : ℂ)) ∨
                 (∃ w : ℂ, w ∈ ball z₀ r ∧ 0 < w.im ∧ Gc c w = 0 ∧ Gc c (starRingEnd ℂ w) = 0 ∧
                    analyticOrderNatAt (Gc c) w = 1 ∧ analyticOrderNatAt (Gc c) (starRingEnd ℂ w) = 1 ∧
                    ∀ z ∈ ball z₀ r, Gc c z = 0 → z = w ∨ z = starRingEnd ℂ w))) ∧
            (∀ K W : Set ℂ, IsCompact K → IsOpen W → (∀ z ∈ K, D.G z = 0 → z ∈ W) →
              ∀ᶠ c in atTop, ∀ z ∈ K \ W, Gc c z ≠ 0))) := by
  refine ⟨?_,
    ⟨fun {_} hε => ft_C2_liminf hM hH1 hH2 hε, fun hH3 => ft_C2_sharp hM hH1 hH2 hH3⟩,
    ?_, ?_,
    fun {_ _} hfeas hT_up => ft_C5a_of_upper hM hH1 hH2 hfeas hT_up,
    fun hH4a {_ _} hfeas hT_up => ft_C5b hM hH1 hH4a hfeas (ft_T_tendsto_of_upper hM hH1 hH2 hfeas hT_up),
    fun D X hH4b cs ν hcs hν => ft_C5c_paper D X hH4b cs ν hcs hν,
    fun D => ?_⟩
  · -- (C1)
    obtain ⟨C, c₁, hC, hc₁, hlow⟩ := ft_C1 hM hH1 hH2
    refine ⟨C, c₁, hC, hc₁, fun c hc => ⟨hlow c hc, ?_⟩⟩
    unfold FoldTipSetting.thresholdEReal
    refine le_sInf ?_
    rintro _ ⟨T, ⟨g, hf⟩, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hlow c hc T g hf)
  · -- (C3)
    refine ⟨fun {_} hη0 hηl hH1w => ft_C3_param hM hH2 hη0 hηl hH1w, fun hH2p => ?_⟩
    obtain ⟨C', hC', hlog⟩ := ft_C3_log hM hH2 hH2p
    refine ⟨C', hC', hlog, fun hH3 => ?_⟩
    obtain ⟨R, _, hR_att⟩ := hH3.attain
    filter_upwards [hlog, hR_att] with c hc ⟨g, hg⟩
    exact le_csInf ⟨_, g, hg⟩ fun T ⟨g', hg'⟩ => hc T g' hg'
  · -- (C4)
    intro hH3
    obtain ⟨R, hR_o, hR_att⟩ := hH3.attain
    refine ⟨R, hR_o, ?_⟩
    filter_upwards [ft_C2_liminf hM hH1 hH2 zero_lt_one, hR_att] with c hlow ⟨g0, hg0⟩
    exact csInf_le ⟨S.scale.slope * c + (S.scale.A - 1) * c ^ (1 / 3 : ℝ), fun T ⟨g, hf⟩ => hlow T g hf⟩ ⟨g0, hg0⟩
  · -- (C5d)
    refine ⟨?_, ?_,
      fun {_ _} hη0 hηl hH1w hD0 hDo => ft_C5d_remainder D hM hH2 hη0 hηl hH1w hD0 hDo,
      fun hH2p {_} hD0 hDr => ft_C5d_log D hM hH2 hH2p hD0 hDr,
      ?_⟩
    · intro xSite hx_o _ hε
      obtain ⟨h1, h2⟩ := ft_phys_sites_tendsto D ch xSite hx_o
      exact ft_C5d_liminf D hM hH1 hH2 xSite h1 h2 hε
    · intro T g xSite hfeas hT hx_o hnn
      obtain ⟨h1, h2⟩ := ft_phys_sites_tendsto D ch xSite hx_o
      exact ft_C5d_qual_any_witness D hM hH1 hH2 xSite hfeas hT
        (fun t ht => (h1 t ht).and (hnn t ht) |>.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩) h2
    · intro hH4a T g xSite hfeas hT hx_o hnn
      obtain ⟨h1, h2⟩ := ft_phys_sites_tendsto D ch xSite hx_o
      exact ft_C5d_zeros D hM hH1 hH4a xSite hfeas hT
        (fun t ht => (h1 t ht).and (hnn t ht) |>.mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩) h2

/-! ### Chart-coverage closure for `fto1:thm` and `fto1:sub` from `H1 + H2` -/

/-- For any shrunk chart radius `0 < a0' ≤ a0` with `hsub`, `hinv`, `H1` + `H2` + `FoldTipMeasurable`
derive `ChartCoverage` on the concrete `FoldChart` `ch.toFoldChart hCξ hsub hinv`. -/
theorem ft_chartCoverage_on_toFoldChart {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {a0' Cξ : ℝ} (ha0'_pos : 0 < a0') (ha0'_le : a0' ≤ a0) (hCξ : 0 ≤ Cξ)
    (hsub : closedBall (0 : ℂ) (a0' ^ 2) ⊆ ch.uInf '' ball (S.scale.slope : ℂ) ch.r0)
    (hinv : ∀ w ∈ closedBall (0 : ℂ) (a0' ^ 2),
      S.scale.slope / 2 ≤ (ch.xiInf w).re ∧
      ‖ch.xiInf w - ((S.scale.slope : ℂ) - w / (S.scale.beta : ℂ))‖ ≤ Cξ * ‖w‖ ^ 2)
    (ustar : ℝ) (Feasible : ℝ → ℝ → Prop)
    (hFeas : ∀ c T, Feasible c T → ∃ g : S.Comp, S.feasible c T g) :
    ∃ C1 : ℝ,
      max (ch.toFoldChart hCξ hsub hinv).C0 (max c0 S.cMin) ≤ C1 ∧
      (∀ c : ℝ, C1 ≤ c → |ustar| ≤ (ch.toFoldChart hCξ hsub hinv).U c) ∧
      (ch.toFoldChart hCξ hsub hinv).ChartCoverage Feasible ustar C1 := by
  obtain ⟨A₁, c₁, hA₁, hc₁, hC1⟩ := ft_C1 hM hH1 hH2
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) (a0' ^ 2) := mem_closedBall_self (sq_nonneg _)
  have ha_mem : ((a0' ^ 2 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) (a0' ^ 2) := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hxi_lt : (ch.xiInf ((a0' ^ 2 : ℝ) : ℂ)).re < S.scale.slope := by
    have hdisc1 : closedBall (0 : ℂ) (discRadius a0' 1) ⊆ ch.uc 1 '' ball (S.scale.slope : ℂ) ch.r0 := by
      intro v hv
      have hrad1 : discRadius a0' 1 = a0' ^ 2 := by unfold discRadius; simp
      rw [hrad1] at hv
      obtain ⟨ξ, hξ, hEq⟩ := hsub hv
      exact ⟨ξ, hξ, by unfold FTChart.uc; simpa using hEq⟩
    have hanti1 := (ch.xic_real_properties zero_lt_one hdisc1).2
    have hrad1 : discRadius a0' 1 = a0' ^ 2 := by unfold discRadius; simp
    have h1 := hanti1 (by rw [hrad1]; exact ⟨by linarith only [sq_nonneg a0'], sq_nonneg a0'⟩)
      (by rw [hrad1]; exact ⟨by linarith only [sq_nonneg a0'], le_rfl⟩) (sq_pos_of_pos ha0'_pos)
    have hx0 : (ch.xic 1 0).re = S.scale.slope := by
      rw [ch.xic_eq_xiInf zero_lt_one (hdisc1 (by rw [hrad1]; exact h0_mem))]
      simp only [Real.one_rpow, Complex.ofReal_one, div_one]
      rw [← ch.uInf_slope, ch.xiInf_analyticOnNhd.2.2.2 _ (mem_ball_self ch.r0_pos)]; rfl
    have hxa : (ch.xic 1 ((a0' ^ 2 : ℝ) : ℂ)).re = (ch.xiInf ((a0' ^ 2 : ℝ) : ℂ)).re := by
      rw [ch.xic_eq_xiInf zero_lt_one (hdisc1 (by rw [hrad1]; exact ha_mem))]; simp
    simp only [Complex.ofReal_zero] at h1
    linarith only [h1, hx0, hxa]
  set δ₀ : ℝ := S.scale.slope - (ch.xiInf ((a0' ^ 2 : ℝ) : ℂ)).re
  have hδ₀_pos : 0 < δ₀ := sub_pos.mpr hxi_lt
  have hrad_top : Tendsto (fun c : ℝ => discRadius a0' c) atTop atTop := by
    unfold discRadius
    exact (tendsto_pow_atTop two_ne_zero).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_atTop ha0'_pos)
  have hlin : ∀ᶠ c : ℝ in atTop, A₁ * c ^ (1 / 3 : ℝ) ≤ δ₀ * c := by
    have h23_top : Tendsto (fun c : ℝ => c ^ (2 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [eventually_ge_atTop (1 : ℝ), h23_top.eventually_ge_atTop (A₁ / δ₀)] with c hc1 hge
    have hc_pos : 0 < c := by linarith only [hc1]
    have hc13_pos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
    have hprod : c ^ (1 / 3 : ℝ) * c ^ (2 / 3 : ℝ) = c := by rw [← Real.rpow_add hc_pos]; norm_num
    have h1 : A₁ ≤ δ₀ * c ^ (2 / 3 : ℝ) := (div_le_iff₀ hδ₀_pos).mp hge |> fun h => by linarith only [h]
    have h2 := mul_le_mul_of_nonneg_right h1 hc13_pos.le
    have h3 : δ₀ * c ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) = δ₀ * c := by
      calc δ₀ * c ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) = δ₀ * (c ^ (1 / 3 : ℝ) * c ^ (2 / 3 : ℝ)) := by ring
        _ = δ₀ * c := by rw [hprod]
    linarith only [h2, h3]
  obtain ⟨C1_raw, hC1_raw⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max 1 (max c₁ (max c0 S.cMin)))).and <|
      (hrad_top.eventually_ge_atTop |ustar|).and hlin)
  let C1 : ℝ := max C1_raw (max 1 (max c₁ (max c0 S.cMin)))
  refine ⟨C1, ?_, fun c hc => (hC1_raw c ((le_max_left _ _).trans hc)).2.1, ?_⟩
  · show max 1 (max c0 S.cMin) ≤ C1
    exact max_le ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · refine (ch.toFoldChart hCξ hsub hinv).chartCoverage_of_C1 (A₁ := A₁)
      (fun c hc => (hC1_raw c ((le_max_left _ _).trans hc)).2.1) ?_ ?_ ?_
    · intro c hc
      have h1 := (hC1_raw c ((le_max_left _ _).trans hc)).1
      have hc0 : c0 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h1))
      have hc_pos : 0 < c := lt_of_lt_of_le hH2.c0_pos hc0
      have ha0'_disc : discRadius a0' c ≤ discRadius a0 c := by unfold discRadius; gcongr
      have han := (ch.xic_analyticOnNhd hc_pos (hH2.disc c hc0)).1
      have hU := (hC1_raw c ((le_max_left _ _).trans hc)).2.1
      refine continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        (han.continuousOn.comp continuous_ofReal.continuousOn fun u hu => ?_))
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have hu' : ustar ≤ u ∧ u ≤ discRadius a0' c := hu
      exact (abs_le.mpr ⟨by linarith only [hu'.1, neg_abs_le ustar, hU], hu'.2⟩).trans ha0'_disc
    · intro c hc
      obtain ⟨h1, _, hlin_c⟩ := hC1_raw c ((le_max_left _ _).trans hc)
      have hc0 : c0 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h1))
      have hc_pos : 0 < c := lt_of_lt_of_le hH2.c0_pos hc0
      have hc23_pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc_pos _
      have hrad : discRadius a0' c = a0' ^ 2 * c ^ (2 / 3 : ℝ) := by
        unfold discRadius; rw [mul_pow, ← Real.rpow_natCast (c ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hc_pos.le]; norm_num
      have hdisc_a0' : closedBall (0 : ℂ) (discRadius a0' c) ⊆ ch.uc c '' ball (S.scale.slope : ℂ) ch.r0 :=
        (closedBall_subset_closedBall (by unfold discRadius; gcongr)).trans (hH2.disc c hc0)
      have hmem : ((discRadius a0' c : ℝ) : ℂ) ∈ closedBall (0 : ℂ) (discRadius a0' c) := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by unfold discRadius; positivity)]
      change c * (ch.xic c ((discRadius a0' c : ℝ) : ℂ)).re ≤ S.scale.slope * c - A₁ * c ^ (1 / 3 : ℝ)
      rw [ch.xic_eq_xiInf hc_pos (hdisc_a0' hmem)]
      have hdiv : ((discRadius a0' c : ℝ) : ℂ) / ((c ^ (2 / 3 : ℝ) : ℝ) : ℂ) = ((a0' ^ 2 : ℝ) : ℂ) := by
        rw [hrad, Complex.ofReal_mul]
        exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hc23_pos.ne')
      rw [hdiv]; dsimp only [δ₀] at hlin_c; nlinarith only [hlin_c]
    · intro c hc T hFT
      have h1 := (hC1_raw c ((le_max_left _ _).trans hc)).1
      have hc₁' : c₁ ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans h1)
      obtain ⟨g, hf⟩ := hFeas c T hFT
      exact hC1 c hc₁' T g hf

/-- **Theorem FT-2E (`fto1:thm`, lower bound) with `ChartCoverage` discharged from `H1 + H2`**:
only the conditional two-edge violator hypotheses `(B1)`–`(B3)` (`TwoEdgeViolators`) remain. -/
theorem ft_twoEdge_lower_of_H1_H2 {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {a0' Cξ : ℝ} (ha0'_pos : 0 < a0') (ha0'_le : a0' ≤ a0) (hCξ : 0 ≤ Cξ)
    (hsub : closedBall (0 : ℂ) (a0' ^ 2) ⊆ ch.uInf '' ball (S.scale.slope : ℂ) ch.r0)
    (hinv : ∀ w ∈ closedBall (0 : ℂ) (a0' ^ 2),
      S.scale.slope / 2 ≤ (ch.xiInf w).re ∧
      ‖ch.xiInf w - ((S.scale.slope : ℂ) - w / (S.scale.beta : ℂ))‖ ≤ Cξ * ‖w‖ ^ 2)
    (P : BootstrapParams) {Feasible : ℝ → ℝ → Prop}
    (hFeas : ∀ c T, Feasible c T → ∃ g : S.Comp, S.feasible c T g)
    {ustar C1 : ℝ} (hu : ustar < 0)
    (hviol : TwoEdgeViolators (ch.toFoldChart hCξ hsub hinv) P Feasible ustar C1) :
    ∃ Km C₂ : ℝ, 0 ≤ Km ∧ ∀ C : ℝ, C₂ ≤ C → ∀ T : ℝ, Feasible C T →
      S.scale.slope * C + (|ustar| / S.scale.beta) * C ^ (1 / 3 : ℝ) - Km ≤ T := by
  let Ch := ch.toFoldChart hCξ hsub hinv
  obtain ⟨Ccov, hCcov, hUcov, hcov⟩ :=
    ft_chartCoverage_on_toFoldChart hM hH1 hH2 ha0'_pos ha0'_le hCξ hsub hinv ustar Feasible hFeas
  let C₂ : ℝ := max C1 (max Ccov (tebC2 P))
  have hC₂_ge : max Ch.C0 (tebC2 P) ≤ C₂ :=
    max_le (((le_max_left _ _).trans hCcov).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans (le_max_right _ _))
  have hU₂ : ∀ C : ℝ, C₂ ≤ C → |ustar| ≤ Ch.U C := fun C hC =>
    hUcov C (((le_max_left _ _).trans (le_max_right _ _)).trans hC)
  have hcov₂ : Ch.ChartCoverage Feasible ustar C₂ := fun C hC =>
    hcov C (((le_max_left _ _).trans (le_max_right _ _)).trans hC)
  have hviol₂ : TwoEdgeViolators Ch P Feasible ustar C₂ := fun C hC =>
    hviol C ((le_max_left _ _).trans hC)
  obtain ⟨Km, hKm, hlow⟩ := ft_twoEdge_lower Ch P hu hC₂_ge hU₂ hcov₂ hviol₂
  exact ⟨Km, C₂, hKm, hlow⟩

/-- **Theorem FT-2E (`fto1:thm`, fixed Hermite–Biehler data) with `ChartCoverage` discharged from
`H1 + H2`**: only `TwoEdgeViolatorsHB` remains. -/
theorem ft_twoEdge_lower_hb_of_H1_H2 {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {a0' Cξ : ℝ} (ha0'_pos : 0 < a0') (ha0'_le : a0' ≤ a0) (hCξ : 0 ≤ Cξ)
    (hsub : closedBall (0 : ℂ) (a0' ^ 2) ⊆ ch.uInf '' ball (S.scale.slope : ℂ) ch.r0)
    (hinv : ∀ w ∈ closedBall (0 : ℂ) (a0' ^ 2),
      S.scale.slope / 2 ≤ (ch.xiInf w).re ∧
      ‖ch.xiInf w - ((S.scale.slope : ℂ) - w / (S.scale.beta : ℂ))‖ ≤ Cξ * ‖w‖ ^ 2)
    (P : BootstrapParams) {W_top : ℝ} {Feasible : ℝ → ℝ → Prop}
    (hFeas : ∀ c T, Feasible c T → ∃ g : S.Comp, S.feasible c T g)
    {ustar C1 : ℝ} (hu : ustar < 0)
    (hviol : TwoEdgeViolatorsHB (ch.toFoldChart hCξ hsub hinv) P W_top Feasible ustar C1) :
    ∃ Km C₂ : ℝ, 0 ≤ Km ∧ ∀ C : ℝ, C₂ ≤ C → ∀ T : ℝ, Feasible C T →
      S.scale.slope * C + (|ustar| / S.scale.beta) * C ^ (1 / 3 : ℝ) - Km ≤ T := by
  let Ch := ch.toFoldChart hCξ hsub hinv
  obtain ⟨Ccov, hCcov, hUcov, hcov⟩ :=
    ft_chartCoverage_on_toFoldChart hM hH1 hH2 ha0'_pos ha0'_le hCξ hsub hinv ustar Feasible hFeas
  let C₂ : ℝ := max C1 (max Ccov (tebC2 P))
  have hC₂_ge : max Ch.C0 (tebC2 P) ≤ C₂ :=
    max_le (((le_max_left _ _).trans hCcov).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans (le_max_right _ _))
  have hU₂ : ∀ C : ℝ, C₂ ≤ C → |ustar| ≤ Ch.U C := fun C hC =>
    hUcov C (((le_max_left _ _).trans (le_max_right _ _)).trans hC)
  have hcov₂ : Ch.ChartCoverage Feasible ustar C₂ := fun C hC =>
    hcov C (((le_max_left _ _).trans (le_max_right _ _)).trans hC)
  have hviol₂ : TwoEdgeViolatorsHB Ch P W_top Feasible ustar C₂ := fun C hC =>
    hviol C ((le_max_left _ _).trans hC)
  obtain ⟨Km, hKm, hlow⟩ := ft_twoEdge_lower_hb Ch P hu hC₂_ge hU₂ hcov₂ hviol₂
  exact ⟨Km, C₂, hKm, hlow⟩

/-- **Proposition FT-Sub (`fto1:sub`) with `ChartCoverage` discharged from `H1 + H2`**:
only `SubViolators` remains. -/
theorem ft_sub_of_H1_H2 {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    {a0' Cξ : ℝ} (ha0'_pos : 0 < a0') (ha0'_le : a0' ≤ a0) (hCξ : 0 ≤ Cξ)
    (hsub : closedBall (0 : ℂ) (a0' ^ 2) ⊆ ch.uInf '' ball (S.scale.slope : ℂ) ch.r0)
    (hinv : ∀ w ∈ closedBall (0 : ℂ) (a0' ^ 2),
      S.scale.slope / 2 ≤ (ch.xiInf w).re ∧
      ‖ch.xiInf w - ((S.scale.slope : ℂ) - w / (S.scale.beta : ℂ))‖ ≤ Cξ * ‖w‖ ^ 2)
    (P : BootstrapParams) {θ aN Cvac CN : ℝ} {Υ : ℝ → ℝ}
    {Feasible : ℝ → ℝ → Prop}
    (hFeas : ∀ c T, Feasible c T → ∃ g : S.Comp, S.feasible c T g)
    {ustar C1 : ℝ} (hθ : 0 < θ) (haN : 0 < aN) (hCvac : 0 ≤ Cvac)
    (hu : ustar < 0) (hΥ : ∀ C : ℝ, C1 ≤ C → 1 ≤ Υ C)
    (hviol : SubViolators (ch.toFoldChart hCξ hsub hinv) P θ aN Cvac CN Υ Feasible ustar C1) :
    ∃ Cm C₂ : ℝ, 0 ≤ Cm ∧ ∀ C : ℝ, C₂ ≤ C → ∀ T : ℝ, Feasible C T →
      S.scale.slope * C + (|ustar| / S.scale.beta) * C ^ (1 / 3 : ℝ) - Cm * (1 + Real.log (Υ C)) ≤ T := by
  let Ch := ch.toFoldChart hCξ hsub hinv
  obtain ⟨Ccov, hCcov, hUcov, hcov⟩ :=
    ft_chartCoverage_on_toFoldChart hM hH1 hH2 ha0'_pos ha0'_le hCξ hsub hinv ustar Feasible hFeas
  let C₂ : ℝ := max C1 (max Ccov (tebC2 P))
  have hC₂_ge : max Ch.C0 (tebC2 P) ≤ C₂ :=
    max_le (((le_max_left _ _).trans hCcov).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans (le_max_right _ _))
  have hU₂ : ∀ C : ℝ, C₂ ≤ C → |ustar| ≤ Ch.U C := fun C hC =>
    hUcov C (((le_max_left _ _).trans (le_max_right _ _)).trans hC)
  have hcov₂ : Ch.ChartCoverage Feasible ustar C₂ := fun C hC =>
    hcov C (((le_max_left _ _).trans (le_max_right _ _)).trans hC)
  have hΥ₂ : ∀ C : ℝ, C₂ ≤ C → 1 ≤ Υ C := fun C hC => hΥ C ((le_max_left _ _).trans hC)
  have hviol₂ : SubViolators Ch P θ aN Cvac CN Υ Feasible ustar C₂ := fun C hC =>
    hviol C ((le_max_left _ _).trans hC)
  obtain ⟨Cm, hCm, hlow⟩ := ft_sub Ch P hθ haN hCvac hu hC₂_ge hΥ₂ hU₂ hcov₂ hviol₂
  exact ⟨Cm, C₂, hCm, hlow⟩

/-- **Theorem FT-2E (`fto1:thm`, lower bound, `ch`-only paper wrapper)**:
derives `a0'`, `Cξ`, `hsub`, `hinv`, and `ChartCoverage` internally from `ch` and `H2`
via `ch.canonicalFoldChart hH2.a0_pos`, requiring only `FoldTipMeasurable`, `FTH1`, `FTH2`,
and the paper's violator hypothesis `TwoEdgeViolators (ch.canonicalFoldChart hH2.a0_pos)`. -/
theorem ft_twoEdge_lower_paper {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    (P : BootstrapParams) {Feasible : ℝ → ℝ → Prop}
    (hFeas : ∀ c T, Feasible c T → ∃ g : S.Comp, S.feasible c T g)
    {ustar C1 : ℝ} (hu : ustar < 0)
    (hviol : TwoEdgeViolators (ch.canonicalFoldChart hH2.a0_pos) P Feasible ustar C1) :
    ∃ Km C₂ : ℝ, 0 ≤ Km ∧ ∀ C : ℝ, C₂ ≤ C → ∀ T : ℝ, Feasible C T →
      S.scale.slope * C + (|ustar| / S.scale.beta) * C ^ (1 / 3 : ℝ) - Km ≤ T :=
  let h := ch.exists_shrunk_a0 hH2.a0_pos
  ft_twoEdge_lower_of_H1_H2 hM hH1 hH2
    h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1
    h.choose_spec.choose_spec.2.2.1 h.choose_spec.choose_spec.2.2.2.1
    h.choose_spec.choose_spec.2.2.2.2 P hFeas hu hviol

/-- **Theorem FT-2E (`fto1:thm`, fixed Hermite–Biehler data, `ch`-only paper wrapper)**:
derives `a0'`, `Cξ`, `hsub`, `hinv`, and `ChartCoverage` internally from `ch` and `H2`
via `ch.canonicalFoldChart hH2.a0_pos`, requiring only `TwoEdgeViolatorsHB`. -/
theorem ft_twoEdge_lower_hb_paper {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    (P : BootstrapParams) {W_top : ℝ} {Feasible : ℝ → ℝ → Prop}
    (hFeas : ∀ c T, Feasible c T → ∃ g : S.Comp, S.feasible c T g)
    {ustar C1 : ℝ} (hu : ustar < 0)
    (hviol : TwoEdgeViolatorsHB (ch.canonicalFoldChart hH2.a0_pos) P W_top Feasible ustar C1) :
    ∃ Km C₂ : ℝ, 0 ≤ Km ∧ ∀ C : ℝ, C₂ ≤ C → ∀ T : ℝ, Feasible C T →
      S.scale.slope * C + (|ustar| / S.scale.beta) * C ^ (1 / 3 : ℝ) - Km ≤ T :=
  let h := ch.exists_shrunk_a0 hH2.a0_pos
  ft_twoEdge_lower_hb_of_H1_H2 hM hH1 hH2
    h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1
    h.choose_spec.choose_spec.2.2.1 h.choose_spec.choose_spec.2.2.2.1
    h.choose_spec.choose_spec.2.2.2.2 P hFeas hu hviol

/-- **Proposition FT-Sub (`fto1:sub`, `ch`-only paper wrapper)**:
derives `a0'`, `Cξ`, `hsub`, `hinv`, and `ChartCoverage` internally from `ch` and `H2`
via `ch.canonicalFoldChart hH2.a0_pos`, requiring only `SubViolators`. -/
theorem ft_sub_paper {S : FoldTipSetting} {ch : FTChart S.scale}
    {c0 a0 N0 q : ℝ} {ς : ℝ → ℝ} {δ : ℝ → ℝ → ℝ}
    (hM : FoldTipMeasurable S) (hH1 : FTH1 S) (hH2 : FTH2 S ch c0 a0 N0 q ς δ)
    (P : BootstrapParams) {θ aN Cvac CN : ℝ} {Υ : ℝ → ℝ}
    {Feasible : ℝ → ℝ → Prop}
    (hFeas : ∀ c T, Feasible c T → ∃ g : S.Comp, S.feasible c T g)
    {ustar C1 : ℝ} (hθ : 0 < θ) (haN : 0 < aN) (hCvac : 0 ≤ Cvac)
    (hu : ustar < 0) (hΥ : ∀ C : ℝ, C1 ≤ C → 1 ≤ Υ C)
    (hviol : SubViolators (ch.canonicalFoldChart hH2.a0_pos) P θ aN Cvac CN Υ Feasible ustar C1) :
    ∃ Cm C₂ : ℝ, 0 ≤ Cm ∧ ∀ C : ℝ, C₂ ≤ C → ∀ T : ℝ, Feasible C T →
      S.scale.slope * C + (|ustar| / S.scale.beta) * C ^ (1 / 3 : ℝ) - Cm * (1 + Real.log (Υ C)) ≤ T :=
  let h := ch.exists_shrunk_a0 hH2.a0_pos
  ft_sub_of_H1_H2 hM hH1 hH2
    h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1
    h.choose_spec.choose_spec.2.2.1 h.choose_spec.choose_spec.2.2.2.1
    h.choose_spec.choose_spec.2.2.2.2 P hFeas hθ haN hCvac hu hΥ hviol

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_C5c_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_C5c_paper

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_FT_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_FT_paper

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_twoEdge_lower_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_twoEdge_lower_paper

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_twoEdge_lower_hb_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_twoEdge_lower_hb_paper

/-- info: 'FormalResearch.ModularBootstrap.FoldTip.ft_sub_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FoldTip.ft_sub_paper

end FormalResearch.ModularBootstrap.FoldTip
