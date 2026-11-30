module

public import FormalResearch.ModularBootstrap.Mixtures.SourceHBLimits
public import FormalResearch.ModularBootstrap.Mixtures.CommonSourceProblem
public import FormalResearch.ModularBootstrap.Mixtures.Primal
public import FormalResearch.ModularBootstrap.Mixtures.DominatedHB
public import FormalResearch.ModularBootstrap.Integrality.HBReserveSharp
public import FormalResearch.ModularBootstrap.Integrality.HBReserveMeasure

/-!
# Theorem HB (`gt:hb`), part (2), at every strict Hermite-Biehler level: assembly (HB1)

`virasoro_two_level.tex`, Theorem HB (`gt:hb`) (2), *prescribed Hermite-Biehler levels, `m_0 ≥ 2`* (and its
`m_0 = 1` case with no prescribed site), for a `CommonSource` `C` (a fixed-weight problem is `CommonSource.ofProblem`;
a Laplace-positive atomic dominated source is `CommonSource.ofCriterion`), a strict Hermite-Biehler datum
`D : ShellHBData` (`(P, Q_HB)` with `Q_HB + iP` Hermite-Biehler, `N = P Ai + Q_HB Ai'`, `m_0 = D.S.card`,
`z_{m_0} = D.tm`) and prescribed sites `F : HBSiteFamily D`
(`s_{c,z} = ξ̄ c - c_* z c^{1/3} + o(c^{1/3})`, `z ∈ D.S`, `z ≠ z_{m_0}`).  `B(c) = F.B C c` is the maximal terminal
threshold of a positive crossing measure on `X_τ = {s_{c,z}} ∪ [τ, ∞)`.

`HBLevelStatement C D F` collects the clauses of (2) that are per-sequence-of-charges statements about `B`:
attainment by a locally finite atomic crossing measure supported on the zero set of a common analytic weak extremal
(`ds:E`, `ds:primal`), the infinite-order constrained derivative LP limit (`ds:LP`), the constrained weak infimum and
the linear ray reserve (`int:hb-reserve`), the threshold `(gt:hb-thresh)` and its bounded-offset lower side
(`wone:ftlfw`).  Each conjunct is proved from the existing declaration named in its docstring line below; the
sequence clauses (vague convergence and positive mass of the prescribed sites, `bl:norm`) are the separate theorems
`src_hb_vagueLimit`, `src_hb_atom_tendsto`, `src_hb_occupancy`, `gt_hb_blnorm_src` (they concern sequences of
measures and tests, not `B`).

Not in this file (inputs not on master; see `HB1_DESIGN.md`): `dsl:hb-clusters` for sources (single-atom clusters,
common locations, simple or double extremal zeros) and `dsl:hb-mass`, `int:hb-integer`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.FixedWeight
  FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.WeightAxioms
  FormalResearch.ModularBootstrap.Integrality

/-- **The per-`B` clauses of Theorem HB (`gt:hb`) (2)** for a `CommonSource` `C`, strict Hermite-Biehler datum `D` and
prescribed sites `F` (`X_c = F.s c`-sites, `B = F.B C c`).  Conjuncts, in order:

1. *attainment and exclusion* (`ds:E`(b)): for large `c`, `B > 0` is attained by a crossing measure on
   `X ∪ [B, ∞)`, no `τ > B` carries a crossing measure on `X ∪ [τ, ∞)` and there is a feasible test on it, and every
   attaining measure charges every `[B, B + η)`;
2. *atomic structure* (`ds:primal`, via `theorem_primal_src`): a common analytic weak extremal `g_*` (finite zero set
   on every `[0, R]`, nonnegative on `X ∪ [B, ∞)`, `g_vac = 0`) such that every attaining measure lives on its zero
   set, is locally finite atomic, and has positive mass at `B`;
3. *infinite-order LP limit* (`ds:LP`; `src_hb_lp_limit`): `inf_N T_F^{[N]} = lim_N T_F^{[N]} = B`;
4. *constrained weak infimum* (`int:hb-reserve`(c); `int_hb_reserve_weak`): `B` is the least `τ` admitting a nonzero test
   `g ≥ 0` on `X ∪ [τ, ∞)` with `g_vac ≥ 0`;
5. *linear ray reserve below `B`* (`int:hb-reserve`(a), (b); `int_hb_reserve_lower`, `int_hb_reserve_measure`),
   for `η ≤ H(c) = o(c^{1/3})`;
6. *threshold* `(gt:hb-thresh)`: `B = ξ̄ c - c_* t_m c^{1/3} + o(c^{1/3})` (`src_hb_threshold`);
7. *bounded offsets*: if `|s_{c,z} - (ξ̄ c - c_* z c^{1/3})| ≤ R_off` for large `c` then
   `B ≥ ξ̄ c - c_* t_m c^{1/3} - D_-` for large `c` (`src_hb_lower_bdd`, `wone:ftlfw`). -/
def HBLevelStatement (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) : Prop :=
  (∀ᶠ c : ℝ in atTop, 0 < F.B C c ∧
      (∃ meas : SourceCrossingMeasure C.src (c / 12), meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c))ᶜ = 0) ∧
      (∀ τ : ℝ, F.B C c < τ →
        (∀ meas : SourceCrossingMeasure C.src (c / 12), ¬ meas.ν (hbSiteSet D (F.s c) ∪ Ici τ)ᶜ = 0) ∧
        ∃ g : ℝ → ℝ, C.src.IsFeasibleOn (c / 12) (hbSiteSet D (F.s c) ∪ Ici τ) g) ∧
      (∀ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c))ᶜ = 0 →
        ∀ η : ℝ, 0 < η → meas.ν (Ico (F.B C c) (F.B C c + η)) ≠ 0)) ∧
  (∀ᶠ c : ℝ in atTop, ∃ gs : ℝ → ℝ,
      (TestClass C.src (c / 12) gs ∧ C.src.cardyNorm (c / 12) gs = 1 ∧ C.src.gVac (c / 12) gs = 0 ∧
        (∀ t ∈ hbSiteSet D (F.s c) ∪ Ici (F.B C c), 0 ≤ gs t) ∧
        (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧ (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
        (∃ G : ℂ → ℂ, DifferentiableOn ℂ G openStrip ∧
          ∀ t : ℝ, 0 ≤ t → G (stripCoord c t : ℂ) = (gs t : ℂ))) ∧
      ∀ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c))ᶜ = 0 →
          (∀ᵐ t ∂meas.ν, t ∈ hbSiteSet D (F.s c) ∪ Ici (F.B C c) ∧ gs t = 0) ∧
          (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
          0 < meas.ν {F.B C c}) ∧
  (∀ᶠ c : ℝ in atTop,
      thrInfS C.src (c / 12) (hbSiteSet D (F.s c)) = ENNReal.ofReal (F.B C c) ∧
      Tendsto (fun N : ℕ => thrNS C.src (c / 12) (hbSiteSet D (F.s c)) N) atTop
        (𝓝 (ENNReal.ofReal (F.B C c)))) ∧
  (∀ᶠ c : ℝ in atTop, IsLeast
      {τ : ℝ | ∃ g : ℝ → ℝ, TestClass C.src (c / 12) g ∧ (∃ t ≥ 0, g t ≠ 0) ∧
        (∀ t ∈ hbSiteSet D (F.s c) ∪ Ici τ, 0 ≤ g t) ∧ 0 ≤ C.src.gVac (c / 12) g}
      (F.B C c)) ∧
  (∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {H : ℝ → ℝ}, H =o[atTop] (fun c : ℝ => c ^ ((1 : ℝ) / 3)) →
    (∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c → ∀ g : ℝ → ℝ, TestClass C.src (c / 12) g →
      (∃ t ≥ 0, g t ≠ 0) → (∀ z ∈ D.S, z ≠ D.tm → 0 ≤ g (F.s c z)) →
      (∀ t, F.B C c - η ≤ t → 0 ≤ g t) →
        (1 - ε) * hbKappa D * c ^ (-(1 / 3 : ℝ)) * η * C.src.cardyNorm (c / 12) g ≤
          ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c / 12) t) ∧
    (∀ᶠ c : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ H c →
      ∃ meas : SourceCrossingMeasure C.src (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (F.B C c - η))ᶜ = 0 ∧
          ENNReal.ofReal ((1 - ε) * (hbKappa D / hbPN D) * (c ^ (-(1 / 3 : ℝ)) * η)) •
            sourceRayMeasure C.src (c / 12) (F.B C c - η) ≤ meas.ν)) ∧
  (∀ {ε : ℝ}, 0 < ε → ∀ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm - ε) c ≤ F.B C c ∧
      F.B C c ≤ levelTime (-cStar * D.tm + ε) c) ∧
  (∀ {R_off : ℝ}, 0 ≤ R_off →
    (∀ᶠ c : ℝ in atTop, ∀ z ∈ D.S, z ≠ D.tm → |F.s c z - levelTime (-cStar * z) c| ≤ R_off) →
    ∃ D_minus : ℝ, ∀ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm) c - D_minus ≤ F.B C c)

/-- **Theorem HB (`gt:hb`) (2), per-`B` clauses, every `CommonSource` and every strict Hermite-Biehler level.**
Scope and hypotheses: exactly those of `HBLevelStatement`; offsets `o(c^{1/3})` for the threshold, bounded offsets for
the lower side; zero vacuum slack; `n' = n` (no rebasing); `C` atomic (`ShiftSource`). -/
theorem gt_hb_levels (C : CommonSource) (D : ShellHBData) (F : HBSiteFamily D) : HBLevelStatement C D F := by
  refine ⟨src_hb_attained C D F, ?_, src_hb_lp_limit C D F, int_hb_reserve_weak C D F, ?_,
    fun {ε} hε => src_hb_threshold C D F hε, ?_⟩
  · filter_upwards [F.eventually_pos, eventually_ge_atTop (12 * C.a₀)] with c hpos hc
    have hXc : IsCompact (hbSiteSet D (F.s c)) := (hbSiteSet_finite D (F.s c)).isCompact
    have hXpos : hbSiteSet D (F.s c) ⊆ Ioi 0 := by
      rintro t ⟨z, hz, rfl⟩
      exact hpos z hz.1 hz.2
    obtain ⟨-, gs, hP1, hae, hZ, -⟩ := theorem_primal_src C hc hXc hXpos
    exact ⟨gs, hP1, fun meas hν => ⟨hae meas hν, hZ meas hν⟩⟩
  · intro ε hε0 hε1 H hH
    exact ⟨int_hb_reserve_lower C D F hε0 hε1 hH, int_hb_reserve_measure C D F hε0 hε1 hH⟩
  · intro R_off hR hoff
    obtain ⟨D_minus, hD⟩ := src_hb_lower_bdd C D hR
    exact ⟨D_minus, hD F hoff⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_levels

/-- **Theorem HB (`gt:hb`) (2), per-`B` clauses, every fixed-weight problem `(H_w)`** (`w` integer, any fixed `Q`) at every
strict Hermite-Biehler level: the fixed-weight problem is the `CommonSource` `CommonSource.ofProblem prob`
(`ShiftSource.ofProblem`, comparison floor the problem itself), and `B(c)` is
`constrainedThreshold prob c (hbSiteSet D (F.s c))` (`HBSiteFamily.B_ofProblem`). -/
theorem gt_hb_levels_fixedWeight (prob : FixedWeightProblem) (D : ShellHBData) (F : HBSiteFamily D) :
    HBLevelStatement (CommonSource.ofProblem prob) D F :=
  gt_hb_levels _ D F

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_levels_fixedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_levels_fixedWeight

/-- **Theorem HB (`gt:hb`) (2), per-`B` clauses, atomic Laplace-positive dominated sources** (`pmix:dominated`,
`ds:uniform-floor`): `CommonSource.ofCriterion src hZ hA`, with `B(c) = constrainedThresholdS src c (hbSiteSet D (F.s c))`
(`HBSiteFamily.B_ofCriterion`). -/
theorem gt_hb_levels_dominated (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) (D : ShellHBData) (F : HBSiteFamily D) :
    HBLevelStatement (CommonSource.ofCriterion src hZ hA) D F :=
  gt_hb_levels _ D F

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_hb_levels_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_hb_levels_dominated

end FormalResearch.ModularBootstrap.Mixtures
