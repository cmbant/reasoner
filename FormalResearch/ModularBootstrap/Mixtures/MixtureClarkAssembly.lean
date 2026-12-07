module

public import FormalResearch.ModularBootstrap.Mixtures.MixtureClarkExclusion
public import FormalResearch.ModularBootstrap.Mixtures.MixtureClarkVague

/-!
# Corollary 2.2 (`gt:2.4`, `gt:2.5`, `gt:2.6`) and `pmix:main` clause (4) for positive finite mixtures

Packaging only. `virasoro_two_level.tex`, Corollary 2.2 (aliases `gt:2.4`, `gt:2.5`, `gt:2.6`) is stated "in the setting of
`gt:hb` (any fixed `(w,Q)` or positive finite mixture)"; this file states it for a positive finite mixture
`M : MixtureData` at the original charge `c = n`, with the first level `t_{1,n} = ξ̄ n + A_1 n^{1/3} + o(n^{1/3})`.

* (a), leading order: `T_2(n; t_{1,n})` is the maximal terminal threshold `M.hbB (clarkDatumA hA₁) F` of the Clark
  datum with the prescribed site family `F = clarkSiteFamily hA₁ t₁ _` (the Clark datum's terminal node has
  `-c_* z_2 = A_2^*(A_1)`), and `mix_hb_threshold` gives `T_2 = ξ̄ n + A_2^*(A_1) n^{1/3} + o(n^{1/3})`.
* (a), moving-site lower bound in a compact `J ⊂ (-∞, A_opt)`: `genlower_two_mixture` with `A_1 := A_{1,n}` and offset
  zero (`gt_2_4_moving_lower_mixture`).
* (a), existence below and exclusion above: `mix_two_level_positive_mass_o` and `mix_two_level_exclusion`.
* (b), Clark rigidity: `mix_theorem_two_six` (vague limit) and `mix_tendsto_atom_weight`.

Differences from the TeX. The exclusion test is a strictly feasible test in the sense of `IsFeasibleOn` (`g_{vac,mix} > 0`,
`g ≥ 0` on `{t_1} ∪ [τ, ∞)`), as in the paper's proof, not claimed `> 0` on `[τ, ∞)`. The lower bound is for every weakly
feasible test with `g(t_1) ≥ 0`. In (b) the Lean statement concludes the vague limit and the atom weight limit; the
two derived statements `τ_j = ξ̄ n_j + (A_2^* + o(1)) n_j^{1/3}` and the higher-level clustering are not restated (the
paper derives them from the vague limit; the lower half of `τ_j` is a hypothesis of `MixTwoLevelSequence`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.TwoLevel

/-- **`gt:2.4`(a), moving-site lower bound** (`T_2(n;t_{1,n}) ≥ ξ̄ n + A_2^*(A_{1,n}) n^{1/3} - D_J` for `A_{1,n}` in a
compact `J ⊂ (-∞, A_opt)`), positive finite mixtures: for large `c`, every level `t_1` with
`A_{1} := (t_1 - ξ̄ c)/c^{1/3} ∈ J`, and every weakly feasible `g` at `(c/12, T_2)` with `g(t_1) ≥ 0`. -/
theorem gt_2_4_moving_lower_mixture (M : MixtureData) {J : Set ℝ} (hJ : IsCompact J) (hJsub : J ⊆ Iio Aopt) :
    ∃ c₂ D_J : ℝ, ∀ c : ℝ, c₂ ≤ c → ∀ (T₂ : ℝ) (g : ℝ → ℝ) (t₁ : ℝ),
      (t₁ - xiBar * c) / c ^ (1 / 3 : ℝ) ∈ J → 0 ≤ g t₁ →
      M.toSource.IsWeaklyFeasible (c / 12) T₂ g →
      xiBar * c + A2star ((t₁ - xiBar * c) / c ^ (1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) - D_J ≤ T₂ := by
  obtain ⟨c₂, D₂, h⟩ := genlower_two_mixture M (le_refl 0) hJ hJsub
  refine ⟨max c₂ 1, D₂, fun c hc T₂ g t₁ hJt hg hw => ?_⟩
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hp : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  refine h _ hJt c ((le_max_left _ _).trans hc) T₂ g t₁ ?_ hg hw
  have : (t₁ - xiBar * c) / c ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) = t₁ - xiBar * c := div_mul_cancel₀ _ hp.ne'
  rw [abs_nonpos_iff]
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_2_4_moving_lower_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_moving_lower_mixture

/-- **Corollary 2.2 (`gt:2.4`, `gt:2.5`, `gt:2.6`) for positive finite mixtures.** For `A_1 < A_opt` and a first level
`t_1 c = ξ̄ c + A_1 c^{1/3} + o(c^{1/3})`, with `F` the Clark site family of `t_1`:
(a1) the maximal terminal threshold `B_c = M.hbB (clarkDatumA hA₁) F c` is `ξ̄ c + A_2^*(A_1) c^{1/3} + o(c^{1/3})`;
(a2) for every `A_2 < A_2^*(A_1)` and large `c` there is a mixed crossing measure on `{t_1 c} ∪ [ξ̄ c + A_2 c^{1/3}, ∞)`
with strictly positive mass at `t_1 c`;
(a3) for every `A_2 > A_2^*(A_1)` and large `c` no mixed crossing measure is carried by that set, and there is a strictly
feasible exclusion test (`IsFeasibleOn`);
(b) along any `MixTwoLevelSequence M A₁`, the window measures converge vaguely to the Clark measure
`μ_α`, `α = clarkAngle(-A_1/c_*)`, and the normalised atom weight at `t_{1,n_j}` tends to `1/K(z_1,z_1)`.
The moving-site lower bound is `gt_2_4_moving_lower_mixture`. -/
theorem gt_2_4_mixture (M : MixtureData) {A₁ : ℝ} (hA₁ : A₁ < Aopt) (t₁ : ℝ → ℝ)
    (ht₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      |t₁ c - (xiBar * c + A₁ * c ^ ((1 : ℝ) / 3))| ≤ ε * c ^ ((1 : ℝ) / 3)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in atTop,
      levelTime (A2star A₁ - ε) c ≤ M.hbB (clarkDatumA hA₁) (clarkSiteFamily hA₁ t₁ ht₁) c ∧
        M.hbB (clarkDatumA hA₁) (clarkSiteFamily hA₁ t₁ ht₁) c ≤ levelTime (A2star A₁ + ε) c) ∧
    (∀ A₂ : ℝ, A₂ < A2star A₁ → ∀ᶠ c : ℝ in atTop,
      ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ)))ᶜ = 0 ∧ 0 < meas.ν {t₁ c}) ∧
    (∀ A₂ : ℝ, A2star A₁ < A₂ → ∀ᶠ c : ℝ in atTop,
      (∀ meas : SourceCrossingMeasure M.toSource (c / 12),
        ¬ meas.ν ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ)))ᶜ = 0) ∧
      ∃ g : ℝ → ℝ, M.toSource.IsFeasibleOn (c / 12) ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ))) g) ∧
    (∀ S : MixTwoLevelSequence M A₁,
      IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (S.c j) (S.meas j).ν)
        (clarkMeasure (clarkAngle (-A₁ / cStar))) ∧
      Tendsto (fun j => (spectralMeasureSrc M.toSource (S.c j) (S.meas j).ν
        {uAiry (S.c j) (S.t₁ j)}).toReal) atTop (𝓝 (clarkKernel (clarkAngle (-A₁ / cStar)) 1)⁻¹)) := by
  refine ⟨fun ε hε => ?_, fun A₂ hA₂ => mix_two_level_positive_mass_o M hA₁ hA₂ t₁ ht₁,
    fun A₂ hA₂ => mix_two_level_exclusion M hA₁ hA₂ t₁ ht₁,
    fun S => ⟨mix_theorem_two_six M hA₁ S, mix_tendsto_atom_weight M hA₁ S⟩⟩
  have h := mix_hb_threshold M (clarkDatumA hA₁) (clarkSiteFamily hA₁ t₁ ht₁) hε
  rw [clarkDatumA_neg_cStar_tm hA₁] at h
  exact h

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.gt_2_4_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gt_2_4_mixture

/-- **`pmix:main` clause (4), complete, positive finite mixtures.** For every `A_1 < A_opt` (in a compact
`J ⊂ (-∞, A_opt)`) and `R_off ≥ 0`: the two-level threshold with a prescribed first level
`t_1 = ξ̄ n + A_1 n^{1/3} + r_n`, `|r_n| ≤ R_off`, satisfies `T_2 ≥ ξ̄ n + A_2^*(A_1) n^{1/3} - D_2` (uniform on `J`);
exclusion above `A_2^*(A_1)` (strictly feasible test); constrained mixed crossing measures with positive mass at `t_1`
below `A_2^*(A_1)`; and vague convergence `μ_{ν_j} → μ_α` for near-extremal sequences. -/
theorem pmix_main_4_full (M : MixtureData) {R_off : ℝ} (hR_off : 0 ≤ R_off) {J : Set ℝ} (hJ : IsCompact J)
    (hJsub : J ⊆ Iio Aopt) :
    (∃ c₂ D₂ : ℝ, ∀ A₁ ∈ J, ∀ c : ℝ, c₂ ≤ c → ∀ (T₂ : ℝ) (g : ℝ → ℝ) (t₁ : ℝ),
      |t₁ - (xiBar * c + A₁ * c ^ (1 / 3 : ℝ))| ≤ R_off → 0 ≤ g t₁ →
      M.toSource.IsWeaklyFeasible (c / 12) T₂ g →
      xiBar * c + A2star A₁ * c ^ (1 / 3 : ℝ) - D₂ ≤ T₂) ∧
    (∀ A₁ ∈ J, ∀ t₁ : ℝ → ℝ,
      (∀ᶠ c : ℝ in atTop, |t₁ c - (xiBar * c + A₁ * c ^ (1 / 3 : ℝ))| ≤ R_off) →
      (∀ A₂ : ℝ, A2star A₁ < A₂ → ∀ᶠ c : ℝ in atTop,
        (∀ meas : SourceCrossingMeasure M.toSource (c / 12),
          ¬ meas.ν ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ)))ᶜ = 0) ∧
        ∃ g : ℝ → ℝ, M.toSource.IsFeasibleOn (c / 12)
          ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ))) g) ∧
      (∀ A₂ : ℝ, A₂ < A2star A₁ → ∀ᶠ c : ℝ in atTop,
        ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
          meas.ν ({t₁ c} ∪ Ici (xiBar * c + A₂ * c ^ (1 / 3 : ℝ)))ᶜ = 0 ∧ 0 < meas.ν {t₁ c})) ∧
    (∀ A₁ ∈ J, ∀ S : MixTwoLevelSequence M A₁,
      IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (S.c j) (S.meas j).ν)
        (clarkMeasure (clarkAngle (-A₁ / cStar)))) :=
  ⟨(pmix_main_4 M hR_off hJ hJsub).1, fun _ hA₁ t₁ ht =>
    ⟨fun _ hA₂ => mix_two_level_exclusion_bdd M (hJsub hA₁) hA₂ t₁ ht,
      fun _ hA₂ => mix_two_level_positive_mass M (hJsub hA₁) hA₂ t₁ ht⟩,
    fun _ hA₁ S => mix_theorem_two_six M (hJsub hA₁) S⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_main_4_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_main_4_full

end FormalResearch.ModularBootstrap.Mixtures
