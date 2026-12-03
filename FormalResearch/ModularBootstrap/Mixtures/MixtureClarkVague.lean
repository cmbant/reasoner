module

public import FormalResearch.ModularBootstrap.Mixtures.MixtureSpectralVague
public import FormalResearch.ModularBootstrap.Mixtures.MixtureClarkTransport
public import FormalResearch.ModularBootstrap.Mixtures.SourceTwoLevel

/-!
# `pmix:rigidity`(b), the Clark vague limit for positive finite mixtures (original chart)

`positive_mixtures.tex`, Theorem PM.12 (`pmix:rigidity`) (b), last clause: along any sequence of mixed crossing measures
`ν_j` on `{t_{1,n_j}} ∪ [τ_j, ∞)` with `t_{1,n_j} = ξ̄ n_j + A_1 n_j^{1/3} + o(n_j^{1/3})` and
`τ_j ≥ ξ̄ n_j + A_2^*(A_1) n_j^{1/3} - o(n_j^{1/3})`, the Cardy-normalised window measures
`μ_{ν_j} = (u_{n_j})_* ((2π V_mix J_{n_j})^{-1} ν_j)` of the (un-rebased) mixture converge vaguely to
`μ_α = Σ_{k ≥ 1} δ_{z_k(α)} / K(z_k(α), z_k(α))` (`clarkMeasure α`, `α = clarkAngle(-A_1/c_*)`).

* `MixTwoLevelSequence M A₁`: exactly the paper's hypotheses (the positivity of `t_{1,n_j}` and of the charges is
  recorded; `ν_j` is *not* assumed to have `t_{1,n_j}` as lowest support point: that follows for large `j` because
  `A_2^*(A_1) > A_1`, `MixTwoLevelSequence.eventually_t₁_lt_τ`).
* `mix_theorem_two_six`: `μ_{ν_j} → clarkMeasure α` vaguely along the full sequence (`src_theorem_two_six` for the
  rebased mixture on the tail, then `mix_spectral_vague_iff`).
* `mix_tendsto_atom_weight`: the normalised mass at `u_{n_j}(t_{1,n_j})` tends to `1/K(z_1, z_1)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.TwoLevel

/-- A sequence of mixed crossing measures `ν_j` of the (un-rebased) mixture `M` at charges `c_j → ∞` carried by
`{t_{1,j}} ∪ [τ_j, ∞)` with `t_{1,j} = ξ̄ c_j + A_1 c_j^{1/3} + o(c_j^{1/3})` and
`τ_j ≥ ξ̄ c_j + (A_2^*(A_1) - o(1)) c_j^{1/3}` (`pmix:rigidity`(b)). -/
structure MixTwoLevelSequence (M : MixtureData) (A₁ : ℝ) where
  c : ℕ → ℝ
  meas : ∀ j, SourceCrossingMeasure M.toSource (c j / 12)
  t₁ : ℕ → ℝ
  τ : ℕ → ℝ
  tendsto_c : Tendsto c atTop atTop
  c_pos : ∀ j, 0 < c j
  t₁_pos : ∀ j, 0 < t₁ j
  supp : ∀ j, (meas j).ν ({t₁ j} ∪ Ici (τ j))ᶜ = 0
  t₁_asymp : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, |t₁ j - levelTime A₁ (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3)
  τ_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, levelTime (A2star A₁ - ε) (c j) ≤ τ j

namespace MixTwoLevelSequence

variable {M : MixtureData} {A₁ : ℝ} (S : MixTwoLevelSequence M A₁)

/-- For large `j` the first level lies strictly below the gap edge: `t_{1,j} < τ_j` (`A_1 < A_2^*(A_1)`). -/
lemma eventually_t₁_lt_τ (hA : A₁ < Aopt) : ∀ᶠ j in atTop, S.t₁ j < S.τ j := by
  have hg : 0 < A2star A₁ - A₁ := by linarith [(A2star_mem_Ioo hA).1]
  set ε : ℝ := (A2star A₁ - A₁) / 3
  have hε : 0 < ε := by positivity
  filter_upwards [S.t₁_asymp ε hε, S.τ_lower ε hε] with j h1 h2
  have hc := S.c_pos j
  have h3 : 0 < (S.c j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc _
  have e := levelTime_sub (A2star A₁ - ε) A₁ (S.c j)
  have h1' := (abs_le.1 h1).2
  have : 0 < ε * (S.c j) ^ ((1 : ℝ) / 3) := by positivity
  have e2 : (A2star A₁ - ε - A₁) = 2 * ε := by dsimp [ε]; ring
  rw [e2] at e
  linarith

/-- The tail `j ↦ j + N` rebased to `c' = c - 12 r_min`, as a `SrcTwoLevelSequence` of the rebased common source,
for `N` past the charge bound and past the point where `t_{1,j} < τ_j`. -/
noncomputable def rebased {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0) (N : ℕ)
    (hN : ∀ j, N ≤ j → M.chargeBound ≤ S.c j) (hN₂ : ∀ j, N ≤ j → S.t₁ j < S.τ j) :
    SrcTwoLevelSequence (M.rebase.commonSource hi₀) A₁ where
  c j := S.c (j + N) - 12 * M.rmin
  meas j := M.crossingRebaseAt (S.meas (j + N))
  t₁ j := S.t₁ (j + N)
  τ j := S.τ (j + N)
  tendsto_c := (tendsto_sub_const_atTop (12 * M.rmin)).comp
    (S.tendsto_c.comp (tendsto_add_atTop_nat N))
  c_pos j := M.rebase_charge_pos (hN (j + N) (by omega))
  shift_le j := M.rebase_charge_ge hi₀ (hN (j + N) (by omega))
  t₁_pos j := S.t₁_pos (j + N)
  lowest j := by
    have h := hN₂ (j + N) (by omega)
    refine measure_mono_null (fun t (ht : t < S.t₁ (j + N)) => ?_) (S.supp (j + N))
    rintro (h1 | h1)
    · exact absurd h1 (ne_of_lt ht)
    · exact absurd (lt_trans ht h) (not_lt.2 (mem_Ici.1 h1))
  supp j := S.supp (j + N)
  t₁_asymp ε hε := by
    have hc := S.tendsto_c.comp (tendsto_add_atTop_nat N)
    filter_upwards [(tendsto_add_atTop_nat N).eventually (S.t₁_asymp (ε / 4) (by positivity)),
      hc.eventually (siteTransfer A₁ M.rmin_nonneg hε)] with j h1 h2
    exact h2 _ h1
  τ_lower ε hε := by
    have hc := S.tendsto_c.comp (tendsto_add_atTop_nat N)
    filter_upwards [(tendsto_add_atTop_nat N).eventually (S.τ_lower (ε / 2) (half_pos hε)),
      hc.eventually (levelTime_shift_cmp (A := A2star A₁ - ε) (B := A2star A₁ - ε / 2)
        (by linarith) M.rmin_nonneg)] with j h1 h2
    exact h2.2.trans h1

end MixTwoLevelSequence

/-- **`pmix:rigidity`(b), Clark vague limit in the original chart, positive finite mixtures.**  For
`A_1 < A_opt` and a `MixTwoLevelSequence M A₁`, the Cardy-normalised window measures
`μ_{ν_j} = (u_{c_j})_* ((2π V_mix J_{c_j})^{-1} ν_j)` converge vaguely, along the full sequence, to
`μ_α = Σ_k δ_{z_k(α)} / K(z_k(α), z_k(α))` (`clarkMeasure α`, `α = clarkAngle(-A_1/c_*)`). -/
theorem mix_theorem_two_six (M : MixtureData) {A₁ : ℝ} (hA : A₁ < Aopt) (S : MixTwoLevelSequence M A₁) :
    IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (S.c j) (S.meas j).ν)
      (clarkMeasure (clarkAngle (-A₁ / cStar))) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (S.tendsto_c.eventually_ge_atTop M.chargeBound)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (S.eventually_t₁_lt_τ hA)
  have hN₁' : ∀ j, max N₁ N₂ ≤ j → M.chargeBound ≤ S.c j := fun j hj =>
    hN₁ j ((le_max_left _ _).trans hj)
  have hN₂' : ∀ j, max N₁ N₂ ≤ j → S.t₁ j < S.τ j := fun j hj =>
    hN₂ j ((le_max_right _ _).trans hj)
  let S' := S.rebased hi₀ (max N₁ N₂) hN₁' hN₂'
  have h := src_theorem_two_six (M.rebase.commonSource hi₀) hA S'
  have h2 := (mix_spectral_vague_iff M hi₀ (c := fun j => S.c (j + max N₁ N₂))
    (τ := fun j => S.t₁ (j + max N₁ N₂))
    (S.tendsto_c.comp (tendsto_add_atTop_nat _)) (fun j => hN₁' _ (by omega))
    (fun j => S.meas (j + max N₁ N₂)) (fun j => S.t₁_pos _) S'.lowest
    (clarkMeasure (clarkAngle (-A₁ / cStar)))).2 h
  intro g hg hcs
  exact (tendsto_add_atTop_iff_nat (max N₁ N₂)).1 (h2 g hg hcs)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_theorem_two_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_theorem_two_six

/-- **`pmix:rigidity`(b), atom weight in the original chart**: the normalised mass at `u_{c_j}(t_{1,j})` tends to
`1/K(z_1, z_1)`. -/
theorem mix_tendsto_atom_weight (M : MixtureData) {A₁ : ℝ} (hA : A₁ < Aopt) (S : MixTwoLevelSequence M A₁) :
    Tendsto (fun j => (spectralMeasureSrc M.toSource (S.c j) (S.meas j).ν
      {uAiry (S.c j) (S.t₁ j)}).toReal) atTop (𝓝 (clarkKernel (clarkAngle (-A₁ / cStar)) 1)⁻¹) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (S.tendsto_c.eventually_ge_atTop M.chargeBound)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (S.eventually_t₁_lt_τ hA)
  have hN₁' : ∀ j, max N₁ N₂ ≤ j → M.chargeBound ≤ S.c j := fun j hj =>
    hN₁ j ((le_max_left _ _).trans hj)
  have hN₂' : ∀ j, max N₁ N₂ ≤ j → S.t₁ j < S.τ j := fun j hj =>
    hN₂ j ((le_max_right _ _).trans hj)
  let S' := S.rebased hi₀ (max N₁ N₂) hN₁' hN₂'
  have h := src_tendsto_atom_weight (M.rebase.commonSource hi₀) hA S'
  have hk : Tendsto (fun j => S.c (j + max N₁ N₂) ^ ((1 : ℝ) / 6) /
      (S.c (j + max N₁ N₂) - 12 * M.rmin) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) :=
    (tendsto_sixth_ratio (12 * M.rmin)).comp (S.tendsto_c.comp (tendsto_add_atTop_nat _))
  have hprod := hk.mul h
  rw [one_mul] at hprod
  rw [← tendsto_add_atTop_iff_nat (max N₁ N₂)]
  refine hprod.congr fun j => ?_
  exact (mix_spectral_atom M (hN₁' (j + max N₁ N₂) (by omega)) (S.meas (j + max N₁ N₂)).ν
    (S.t₁_pos _)).symm

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_tendsto_atom_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_tendsto_atom_weight

end FormalResearch.ModularBootstrap.Mixtures
