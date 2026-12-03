module

public import FormalResearch.ModularBootstrap.Mixtures.MixtureHB
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBThreshold

/-!
# `pmix:rigidity`(c), exclusion above `B_n` for positive finite mixtures (original parameter)

`positive_mixtures.tex`, Theorem PM.12 (`pmix:rigidity`) (c), proof, "Upper bound and first support point", last
paragraph: for every `τ > B_n` there is no mixed crossing measure on `{s_{1,n}, …, s_{m_0-1,n}} ∪ [τ, ∞)`, and there is
a test `g ∈ \overline{\mathcal A}_{w,mix}` with `g_{vac,mix} > 0` and `g ≥ 0` on that set (the exclusion test of
`ds:E`(b)); `B_n = T_F` is the infimum of the thresholds allowing such a strictly feasible test.

`mix_hb_exclusion` is the mixture form of the third clause of `src_hb_attained` (`CommonSource`), in the original
parameter `n = c`, for prescribed sites `HBSiteFamily` of any strict Hermite-Biehler datum `D`.  Proof: rebase
(`pmix:rebase`(a)): the crossing measures are the same measures, the test class, vacuum pairing and feasibility are
unchanged (`rebase_isFeasibleOn_iff`), the prescribed sites are unchanged points of the `t`-axis, and `B_n` is `B` of
the rebased common source at `c - 12 r_min` (`hbB_rebase`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.SignUncertainty FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.Rigidity FormalResearch.ModularBootstrap.FoldTip

/-- **`pmix:rigidity`(c), exclusion above `B_n`, positive finite mixtures** (original parameter): for all large `c`
and every `τ > B_n = M.hbB D F c`, no mixed crossing measure of `M` at `c/12` is carried by
`{s_{c,z}} ∪ [τ, ∞)`, and there is a strictly feasible test (`IsFeasibleOn`: test class, `g_{vac,mix} > 0`,
`g ≥ 0` on that set) on it. -/
theorem mix_hb_exclusion (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) :
    ∀ᶠ c : ℝ in atTop, ∀ τ : ℝ, M.hbB D F c < τ →
      (∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        ¬ meas.ν (hbSiteSet D (F.s c) ∪ Ici τ)ᶜ = 0) ∧
      ∃ g : ℝ → ℝ, M.toSource.IsFeasibleOn (c / 12) (hbSiteSet D (F.s c) ∪ Ici τ) g := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have h := src_hb_attained (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg)
  filter_upwards [(tendsto_sub_const_atTop (12 * M.rmin)).eventually h] with c hc τ hτ
  obtain ⟨-, -, hgr, -⟩ := hc
  have hB := M.hbB_rebase hi₀ D F c
  rw [← hB] at hτ
  obtain ⟨hnone, g, hg⟩ := hgr τ hτ
  rw [HBSiteFamily.rebase_s_sub] at hnone hg
  refine ⟨fun meas hν => hnone (M.crossingRebaseAt meas) hν, g, ?_⟩
  have e : (c - 12 * M.rmin) / 12 = c / 12 - M.rmin := M.rebase_charge c
  have hg' : M.rebase.toSource.IsFeasibleOn (c / 12 - M.rmin) (hbSiteSet D (F.s c) ∪ Ici τ) g := by
    rw [← e]; exact hg
  exact M.rebase_isFeasibleOn_iff.1 hg'

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_hb_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_hb_exclusion

end FormalResearch.ModularBootstrap.Mixtures
