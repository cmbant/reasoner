module

public import FormalResearch.ModularBootstrap.Integrality.HBIntegerGap
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHB

/-!
# `int:hb-integer` (Theorem INT-3HB) for positive finite mixtures, in the original parameter

`integrality.tex`, Theorem INT-3HB (`int:hb-integer`), gap bound and attainment, for a positive finite mixture
`M : MixtureData` of setting `(H_{w,mix})` (not necessarily rebased), at the original charge `c = n`, with the
prescribed Hermite--Biehler sites `F_n = F.s c` and the real terminal threshold `B_n = M.hbB D F c`.  The paper
states INT-3HB for the fixed vacuum data and the setting `(H_w)`; its proof works in the rebased parameter
(`pmix:rebase`, `n' = n - 12 r_min`) and absorbs the fixed shift of `n` into the constant `C`.  Here the
`CommonSource` theorem `int_hb_integer_gap` is applied to `M.rebase.commonSource`, and the statement is
transported back to the original parameter:

* the integer gap sets agree: a locally finite integer-weighted crossing measure of the rebased mixture at
  `c - 12 r_min` is the same measure as one of the original mixture at `c` (`MixtureData.crossingUnrebaseAt`,
  `MixtureData.crossingRebaseAt`), and the constrained sites are unchanged (`HBSiteFamily.rebase_s_sub`);
* `B_n` is unchanged (`MixtureData.hbB_rebase`);
* the bound `exp(-L(c - 12 r_min) + C₁ (c - 12 r_min)^{2/3}) ≤ exp(-L c + C₂ c^{2/3})` with `C₂ = max C₁ 0 + L·12 r_min`.

* `MixtureData.hbIntThreshold`: the integer terminal threshold of the mixture (`B_n^ℤ`, original parameter).
* `MixtureData.rebase_constrainedIntGapsS`: the rebase invariance of the integer gap set.
* `int_hb_integer_gap_mixture`: the gap bound `0 ≤ B_n - B_n^ℤ ≤ exp(-L(ξ_*) n + C n^{2/3})` and attainment
  (`IsGreatest`), in the original parameter.
* `int_hb_integer_optimiser_mixture`: attainment by an integer counting crossing measure carried by the sites and
  `[B_n^ℤ, ∞)`, and mass `≥ 1` at every prescribed site in every such crossing measure.

**Scope.**  The cluster-mass equivalents and exponential concentration of INT-3HB are not stated here (they are
`Integrality/HBIntegerClusters`, for `CommonSource` only).  The constant `C` is existential, as in the paper.

All statements are **proved** (positive finite mixtures; no hypothesis beyond the paper's).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.FixedWeight

/-- The integer terminal threshold of a positive finite mixture at the prescribed sites (`int:hb-integer`,
original parameter): the supremal `τ` of a locally finite crossing measure of `M.toSource` at charge `c/12`,
integer-weighted, carried by `hbSiteSet D (F.s c) ∪ [τ, ∞)`.  Junk value `0` when the gap set is empty or unbounded;
`int_hb_integer_gap_mixture` shows that for large `c` it is attained. -/
noncomputable def _root_.FormalResearch.ModularBootstrap.Mixtures.MixtureData.hbIntThreshold (M : FormalResearch.ModularBootstrap.Mixtures.MixtureData) (D : ShellHBData) (F : HBSiteFamily D) (c : ℝ) : ℝ :=
  constrainedIntThresholdS M.toSource c (hbSiteSet D (F.s c))

/-- The integer gap set is invariant under rebasing: the rebased mixture at `c - 12 r_min` has the same integer
gaps as the original mixture at `c`, for every constrained set `F`.  The crossing measures are the same measures
(`crossingUnrebaseAt`, `crossingRebaseAt`) and integer counting is a property of the measure. -/
theorem _root_.FormalResearch.ModularBootstrap.Mixtures.MixtureData.rebase_constrainedIntGapsS (M : FormalResearch.ModularBootstrap.Mixtures.MixtureData) (c : ℝ) (F : Set ℝ) :
    constrainedIntGapsS M.rebase.toSource (c - 12 * M.rmin) F = constrainedIntGapsS M.toSource c F := by
  unfold constrainedIntGapsS
  ext τ
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hτ, m, h1, h2⟩
    exact ⟨hτ, M.crossingUnrebaseAt m, h1, h2⟩
  · rintro ⟨hτ, m, h1, h2⟩
    exact ⟨hτ, M.crossingRebaseAt m, h1, h2⟩

/-- The integer threshold is invariant under rebasing (same gap set, `sSup`). -/
theorem _root_.FormalResearch.ModularBootstrap.Mixtures.MixtureData.rebase_constrainedIntThresholdS (M : FormalResearch.ModularBootstrap.Mixtures.MixtureData) (c : ℝ) (F : Set ℝ) :
    constrainedIntThresholdS M.rebase.toSource (c - 12 * M.rmin) F = constrainedIntThresholdS M.toSource c F := by
  unfold constrainedIntThresholdS
  rw [FormalResearch.ModularBootstrap.Mixtures.MixtureData.rebase_constrainedIntGapsS M]

/-- Core of `int:hb-integer` for positive finite mixtures, original parameter: for large `c`, the integer
threshold `B_n^ℤ` of the mixture is attained (`IsGreatest`), `0 ≤ B_n - B_n^ℤ`, `B_n - B_n^ℤ ≤ exp(-L c + C₁ c^{2/3})`
(the `CommonSource` bound at `c - 12 r_min`, with `C₁ = max C₁' 0 + L · 12 r_min`), and `B_n - B_n^ℤ ≤ 1`
(so that the prescribed-site mass lemma applies). -/
theorem hb_integer_core_mixture (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) :
    ∃ C₁ : ℝ, ∀ᶠ c : ℝ in atTop,
      IsGreatest (constrainedIntGapsS M.toSource c (hbSiteSet D (F.s c))) (M.hbIntThreshold D F c) ∧
      0 ≤ M.hbB D F c - M.hbIntThreshold D F c ∧
      M.hbB D F c - M.hbIntThreshold D F c ≤ Real.exp (-intL * c + C₁ * c ^ ((2 : ℝ) / 3)) ∧
      M.hbB D F c - M.hbIntThreshold D F c ≤ 1 := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hδ : 0 ≤ 12 * M.rmin := by have := M.rmin_nonneg; positivity
  obtain ⟨C₁, h⟩ := hb_integer_gap_core (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg)
  refine ⟨max C₁ 0 + intL * (12 * M.rmin), ?_⟩
  filter_upwards [(tendsto_sub_const_atTop (12 * M.rmin)).eventually h,
    eventually_ge_atTop (12 * M.rmin + 1)] with c hc hc1
  obtain ⟨hgreat, -, hle, hge, hη1⟩ := hc
  have hG : constrainedIntGapsS M.toSource c (hbSiteSet D (F.s c)) =
      hbIntGaps (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg) (c - 12 * M.rmin) := by
    unfold hbIntGaps
    rw [HBSiteFamily.rebase_s_sub]
    exact (FormalResearch.ModularBootstrap.Mixtures.MixtureData.rebase_constrainedIntGapsS M c _).symm
  have hI : M.hbIntThreshold D F c =
      hbIntThreshold (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg) (c - 12 * M.rmin) := by
    unfold FormalResearch.ModularBootstrap.Mixtures.MixtureData.hbIntThreshold hbIntThreshold
    rw [HBSiteFamily.rebase_s_sub]
    exact (FormalResearch.ModularBootstrap.Mixtures.MixtureData.rebase_constrainedIntThresholdS M c _).symm
  have hB := M.hbB_rebase hi₀ D F c
  rw [hG, hI, ← hB]
  have hx0 : 0 ≤ (c - 12 * M.rmin) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  have hx : (c - 12 * M.rmin) ^ ((2 : ℝ) / 3) ≤ c ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hy : 1 ≤ c ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  have hC : C₁ * (c - 12 * M.rmin) ^ ((2 : ℝ) / 3) ≤ max C₁ 0 * c ^ ((2 : ℝ) / 3) :=
    (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hx0).trans
      (mul_le_mul_of_nonneg_left hx (le_max_right C₁ 0))
  have hL : intL * (12 * M.rmin) ≤ intL * (12 * M.rmin) * c ^ ((2 : ℝ) / 3) :=
    le_mul_of_one_le_right (mul_nonneg intL_pos.le hδ) hy
  have hexp : -intL * (c - 12 * M.rmin) + C₁ * (c - 12 * M.rmin) ^ ((2 : ℝ) / 3) ≤
      -intL * c + (max C₁ 0 + intL * (12 * M.rmin)) * c ^ ((2 : ℝ) / 3) := by
    have e : (max C₁ 0 + intL * (12 * M.rmin)) * c ^ ((2 : ℝ) / 3) =
        max C₁ 0 * c ^ ((2 : ℝ) / 3) + intL * (12 * M.rmin) * c ^ ((2 : ℝ) / 3) := by ring
    rw [e]
    linarith
  have hBI' : Real.exp (-intL * (c - 12 * M.rmin) + C₁ * (c - 12 * M.rmin) ^ ((2 : ℝ) / 3)) ≤
      Real.exp (-intL * c + (max C₁ 0 + intL * (12 * M.rmin)) * c ^ ((2 : ℝ) / 3)) :=
    Real.exp_le_exp.2 hexp
  refine ⟨hgreat, sub_nonneg.2 hle, ?_, ?_⟩
  · linarith
  · linarith

/-- **Theorem INT-3HB (`int:hb-integer`) for positive finite mixtures, gap bound and attainment** (original
parameter `c = n`; `integrality.tex`, Theorem INT-3HB, rebased by `pmix:rebase` as in its proof).  For every
strict Hermite--Biehler datum `D`, every positive finite mixture `M` and prescribed sites `F.s c`, there is `C₁` such
that for all large `c` the integer terminal threshold `B_n^ℤ = M.hbIntThreshold D F c` is attained (`IsGreatest`),
and `0 ≤ B_n - B_n^ℤ ≤ exp(-L(ξ_*) c + C₁ c^{2/3})`, with `L(ξ_*) = intL` and `B_n = M.hbB D F c`. -/
theorem int_hb_integer_gap_mixture (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) :
    ∃ C₁ : ℝ, ∀ᶠ c : ℝ in atTop,
      IsGreatest (constrainedIntGapsS M.toSource c (hbSiteSet D (F.s c))) (M.hbIntThreshold D F c) ∧
      0 ≤ M.hbB D F c - M.hbIntThreshold D F c ∧
      M.hbB D F c - M.hbIntThreshold D F c ≤ Real.exp (-intL * c + C₁ * c ^ ((2 : ℝ) / 3)) := by
  obtain ⟨C₁, h⟩ := hb_integer_core_mixture M D F
  exact ⟨C₁, by filter_upwards [h] with c hc; exact ⟨hc.1, hc.2.1, hc.2.2.1⟩⟩

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_integer_gap_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_integer_gap_mixture

/-- **Theorem INT-3HB (`int:hb-integer`) for positive finite mixtures, attainment and positive site masses**
(original parameter; the mixture form of `int_hb_integer_optimiser`).  For large `c`:
(1) the integer optimum is attained, by an integer counting crossing measure of `M.toSource` at `c/12` carried by
`{prescribed sites} ∪ [B_n^ℤ, ∞)`;
(2) every such crossing measure, in particular every integer optimiser, has mass at least `1` at each prescribed
site (`hb_site_mass_ge_one` for the rebased `CommonSource`, transported by `crossingRebaseAt`, with
`0 ≤ B_n - B_n^ℤ ≤ 1`). -/
theorem int_hb_integer_optimiser_mixture (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop,
      (∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (M.hbIntThreshold D F c))ᶜ = 0 ∧ IsIntegerCounting meas.ν) ∧
      ∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (hbSiteSet D (F.s c) ∪ Ici (M.hbIntThreshold D F c))ᶜ = 0 →
          ∀ z ∈ D.S, z ≠ D.tm → 1 ≤ meas.ν.real {F.s c z} := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  obtain ⟨C₁, h⟩ := hb_integer_core_mixture M D F
  have hm := (tendsto_sub_const_atTop (12 * M.rmin)).eventually
    (hb_site_mass_ge_one (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg))
  filter_upwards [h, hm] with c hc hmc
  obtain ⟨hgreat, h0, -, h1⟩ := hc
  refine ⟨?_, ?_⟩
  · obtain ⟨-, meas, hs, hi⟩ := hgreat.1
    exact ⟨meas, hs, hi⟩
  · intro meas hsupp z hz hzt
    have hsup' : (M.crossingRebaseAt meas).ν (hbSiteSet D ((F.rebase M.rmin_nonneg).s (c - 12 * M.rmin)) ∪
        Ici ((F.rebase M.rmin_nonneg).B (M.rebase.commonSource hi₀) (c - 12 * M.rmin) -
          (M.hbB D F c - M.hbIntThreshold D F c)))ᶜ = 0 := by
      rw [HBSiteFamily.rebase_s_sub, M.hbB_rebase hi₀ D F c, sub_sub_cancel]
      exact hsupp
    have key := hmc (M.hbB D F c - M.hbIntThreshold D F c) h0 h1 (M.crossingRebaseAt meas) hsup' z hz hzt
    rw [HBSiteFamily.rebase_s_sub] at key
    exact key

/-- info: 'FormalResearch.ModularBootstrap.Integrality.int_hb_integer_optimiser_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_hb_integer_optimiser_mixture
