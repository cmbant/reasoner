module

public import FormalResearch.ModularBootstrap.Mixtures.MixtureClarkTransport
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBExclusion

/-!
# `pmix:rigidity`(b), exclusion above `A_2^*(A_1)` for positive finite mixtures

`positive_mixtures.tex`, Theorem PM.12 (`pmix:rigidity`) (b): "for every `A_2 > A_2^*(A_1)` there is a strict exclusion
test in `\overline{\mathcal A}_{w,mix}`", for a positive finite mixture `M : MixtureData`, original parameter `n = c`,
and prescribed first levels `t_{1,n} = ξ̄ n + A_1 n^{1/3} + o(n^{1/3})` (the paper's bounded offsets
`|r_n| ≤ R_off` are a special case).  Following the paper's proof of (c) at `m_0 = 2` ("Upper bound and first support
point"): the upper half of `mix_hb_threshold` for the Clark datum gives `B_n ≤ ξ̄ n + (A_2^* + ε) n^{1/3}`, and
`mix_hb_exclusion` (support monotonicity: every `τ > B_n` is excluded) gives, for `τ = ξ̄ n + A_2 n^{1/3}`, that no
mixed crossing measure is carried by `{t_{1,n}} ∪ [τ, ∞)` and that a strictly feasible test exists on that set.

Scope: the exclusion test is a strictly feasible test in the sense of `IsFeasibleOn` (test class, `g_{vac,mix} > 0`,
`g ≥ 0` on `{t_{1,n}} ∪ [τ, ∞)`), as in the paper's proof; unlike `src_two_level_exclusion` (zero offset) it is not
claimed to be strictly positive on `[τ, ∞)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.SignUncertainty FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.TwoLevel

/-- The terminal node of the Clark datum `clarkDatumA` has `-c_* t_m = A_2^*(A_1)`. -/
lemma clarkDatumA_neg_cStar_tm {A₁ : ℝ} (hA₁ : A₁ < Aopt) :
    -cStar * (clarkDatumA hA₁).tm = A2star A₁ := by
  rw [clarkDatumA_tm]
  unfold A2star
  rw [abs_of_neg (clarkNode_two_lt_zero _)]
  ring

/-- The prescribed first level `t_1 c = ξ̄ c + A_1 c^{1/3} + o(c^{1/3})` as the site family of the Clark datum. -/
noncomputable def clarkSiteFamily {A₁ : ℝ} (hA₁ : A₁ < Aopt) (t₁ : ℝ → ℝ)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      |t₁ c - (xiBar * c + A₁ * c ^ ((1 : ℝ) / 3))| ≤ ε * c ^ ((1 : ℝ) / 3)) :
    HBSiteFamily (clarkDatumA hA₁) where
  s c _ := t₁ c
  s_asymp z hz hzt ε hε := by
    have hz1 : z = clarkNode (clarkAngle (-A₁ / cStar)) 1 := by
      rw [clarkDatumA_S, Finset.mem_insert, Finset.mem_singleton] at hz
      rw [clarkDatumA_tm] at hzt
      rcases hz with hz | hz
      · exact hz
      · exact absurd hz hzt
    have e : -cStar * z = A₁ := by
      rw [hz1, clarkDatumA_z1 hA₁]
      field_simp [cStar_pos.ne']
    rw [e]
    exact ht₁ ε hε

/-- **`pmix:rigidity`(b), strict exclusion above `A_2^*(A_1)`, positive finite mixtures** (original parameter).
For `A_1 < A_opt`, `A_2 > A_2^*(A_1)` and prescribed levels `t_1 c = ξ̄ c + A_1 c^{1/3} + o(c^{1/3})`: for all large `c`,
no mixed crossing measure of `M` at `c/12` is carried by `{t_1 c} ∪ [ξ̄ c + A_2 c^{1/3}, ∞)`, and there is a strictly
feasible test `g ∈ \overline{\mathcal A}_{w,mix}` (`IsFeasibleOn`: `g_{vac,mix}(g) > 0`, `g ≥ 0` on that set). -/
theorem mix_two_level_exclusion (M : MixtureData) {A₁ A₂ : ℝ} (hA₁ : A₁ < Aopt) (hA₂ : A2star A₁ < A₂)
    (t₁ : ℝ → ℝ)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      |t₁ c - (xiBar * c + A₁ * c ^ ((1 : ℝ) / 3))| ≤ ε * c ^ ((1 : ℝ) / 3)) :
    ∀ᶠ c : ℝ in atTop,
      (∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        ¬ meas.ν ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ)))ᶜ = 0) ∧
      ∃ g : ℝ → ℝ, M.toSource.IsFeasibleOn (c / 12) ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ))) g := by
  set F := clarkSiteFamily hA₁ t₁ ht₁ with hF
  have hεpos : 0 < (A₂ - A2star A₁) / 2 := by linarith
  have hthr := mix_hb_threshold M (clarkDatumA hA₁) F hεpos
  have hexcl := mix_hb_exclusion M (clarkDatumA hA₁) F
  filter_upwards [hthr, hexcl, eventually_gt_atTop (0 : ℝ)] with c h1 h2 hc0
  have hle : M.hbB (clarkDatumA hA₁) F c ≤ levelTime (A2star A₁ + (A₂ - A2star A₁) / 2) c := by
    have := h1.2
    rwa [clarkDatumA_neg_cStar_tm hA₁] at this
  have hlt : M.hbB (clarkDatumA hA₁) F c < xiBar * c + A₂ * c ^ (1 / 3 : ℝ) :=
    lt_of_le_of_lt hle (levelTime_lt hc0 (by linarith))
  have hset : hbSiteSet (clarkDatumA hA₁) (F.s c) = {t₁ c} := by
    rw [clarkDatumA_hbSiteSet hA₁]
    rfl
  have := h2 _ hlt
  rwa [hset] at this

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_two_level_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_two_level_exclusion

/-- **`pmix:rigidity`(b), strict exclusion at bounded offsets**: the case `|t_1 c - (ξ̄ c + A_1 c^{1/3})| ≤ R_off`
of `mix_two_level_exclusion` (the paper's `t_{1,n} = ξ̄ n + A_1 n^{1/3} + r_n`, `|r_n| ≤ R_off`). -/
theorem mix_two_level_exclusion_bdd (M : MixtureData) {A₁ A₂ R_off : ℝ} (hA₁ : A₁ < Aopt)
    (hA₂ : A2star A₁ < A₂) (t₁ : ℝ → ℝ)
    (ht₁ : ∀ᶠ c : ℝ in atTop, |t₁ c - (xiBar * c + A₁ * c ^ (1 / 3 : ℝ))| ≤ R_off) :
    ∀ᶠ c : ℝ in atTop,
      (∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        ¬ meas.ν ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ)))ᶜ = 0) ∧
      ∃ g : ℝ → ℝ, M.toSource.IsFeasibleOn (c / 12) ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ))) g := by
  have hlim : Tendsto (fun c : ℝ => c ^ ((1 : ℝ) / 3)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  refine mix_two_level_exclusion M hA₁ hA₂ t₁ (fun ε hε => ?_)
  filter_upwards [ht₁, hlim.eventually_ge_atTop (R_off / ε)] with c h1 h2
  have h3 : R_off ≤ ε * c ^ ((1 : ℝ) / 3) := by
    rw [div_le_iff₀ hε] at h2
    linarith
  exact h1.trans h3

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_two_level_exclusion_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_two_level_exclusion_bdd

end FormalResearch.ModularBootstrap.Mixtures
