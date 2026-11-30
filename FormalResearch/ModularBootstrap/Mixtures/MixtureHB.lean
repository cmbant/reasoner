module

public import FormalResearch.ModularBootstrap.Mixtures.MixtureHBShift
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBMain
public import FormalResearch.ModularBootstrap.Mixtures.SourceHBLower
public import FormalResearch.ModularBootstrap.Mixtures.O1

/-!
# `pmix:rigidity`(c) for positive finite mixtures, in the original parameter (`pmix:rebase`)

`positive_mixtures.tex`, Theorem PM.12 (`pmix:rigidity`) (c) for a positive finite mixture `M : MixtureData` of
setting `(H_{w,mix})` (not necessarily rebased), at the charge `c = n` (`a = c/12`) of the original mixture.
The proof is the paper's: rebase to `n' = n - 12 r_min` (`MixtureData.rebase`, `pmix:rebase` (a)), where
`M.rebase` is a `CommonSource` (`MixtureData.commonSource`), apply the `CommonSource` theorem and transfer back.
The Cardy weight, the test class, the norm, the vacuum pairing and the constrained thresholds are unchanged
(`rebase_*`), the crossing measures are the same measures (`crossingRebaseAt`, `crossingUnrebaseAt`), and the
prescribed sites, which are points of the `t`-axis, are unchanged; only the asymptotic level
`levelTime A c = ξ̄ c + A c^{1/3}` moves, by `O(1)` (`MixtureHBShift`), which preserves `o(c^{1/3})` and
bounded offsets.

* `MixtureData.hbB`: the maximal terminal threshold `B_n = T_mix(n; s_1, …, s_{m_0-1})` of the mixture.
* `mix_hb_threshold`: `B_n = ξ̄ n - c_* z_{m_0} n^{1/3} + o(n^{1/3})` (`src_hb_threshold` for mixtures).
* `MixHBSequence`, `mix_hb_occupancy`: along sequences of mixed crossing measures on `{s_{j,z}} ∪ [τ_j, ∞)` with
  `o(c_j^{1/3})` offsets and `τ_j ≥ ξ̄ c_j - c_* z_{m_0} c_j^{1/3} - o(c_j^{1/3})`, every prescribed site carries
  positive mass for large `j` (`src_hb_occupancy` for mixtures).
* `ftlfw_hb_mixture`: the bounded-offset lower bound `T ≥ ξ̄ c + c_* |t_{m_0}| c^{1/3} - D_-`
  (`ftlfw_hb_commonSource` for mixtures; offsets `R'_off = R_off + 12 ξ̄ r_min + 1`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.TwoLevel
  FormalResearch.ModularBootstrap.Crossing FormalResearch.SignUncertainty

/-! ### Transport of crossing measures between sources with the same Cardy density -/

/-- A crossing measure for a source with the same weight `w` and the same Cardy density transports unchanged. -/
noncomputable def SourceCrossingMeasure.transport {src₁ src₂ : ShiftSource} {a₁ a₂ : ℝ}
    (hw : src₁.w = src₂.w) (hρ : ∀ t, src₁.cardyDensity a₁ t = src₂.cardyDensity a₂ t)
    (m : SourceCrossingMeasure src₁ a₁) : SourceCrossingMeasure src₂ a₂ where
  ν := m.ν
  supp_nonneg := m.supp_nonneg
  finite_laplace := m.finite_laplace
  crossing {β} hβ := by
    have h := m.crossing hβ
    rw [← hw]
    simpa only [← hρ] using h

namespace MixtureData

variable (M : MixtureData)

lemma rebase_cardyDensity' (c t : ℝ) :
    M.rebase.toSource.cardyDensity ((c - 12 * M.rmin) / 12) t = M.toSource.cardyDensity (c / 12) t := by
  rw [M.rebase_charge, M.rebase_cardyDensity]

/-- Transport of a mixed crossing measure at `c` to the rebased mixture at `c - 12 r_min` (same measure). -/
noncomputable def crossingRebaseAt {c : ℝ} (m : SourceCrossingMeasure M.toSource (c / 12)) :
    SourceCrossingMeasure M.rebase.toSource ((c - 12 * M.rmin) / 12) :=
  SourceCrossingMeasure.transport (src₁ := M.toSource) (src₂ := M.rebase.toSource) (a₁ := c / 12)
    (a₂ := (c - 12 * M.rmin) / 12) M.rebase_toSource_w.symm (fun t => (M.rebase_cardyDensity' c t).symm) m

/-- Transport of a crossing measure of the rebased mixture at `c - 12 r_min` back to the original (same measure). -/
noncomputable def crossingUnrebaseAt {c : ℝ} (m : SourceCrossingMeasure M.rebase.toSource ((c - 12 * M.rmin) / 12)) :
    SourceCrossingMeasure M.toSource (c / 12) :=
  SourceCrossingMeasure.transport (src₁ := M.rebase.toSource) (src₂ := M.toSource)
    (a₁ := (c - 12 * M.rmin) / 12) (a₂ := c / 12) M.rebase_toSource_w (fun t => M.rebase_cardyDensity' c t) m

@[simp] lemma crossingRebaseAt_ν {c : ℝ} (m : SourceCrossingMeasure M.toSource (c / 12)) :
    (M.crossingRebaseAt m).ν = m.ν := rfl

@[simp] lemma crossingUnrebaseAt_ν {c : ℝ} (m : SourceCrossingMeasure M.rebase.toSource ((c - 12 * M.rmin) / 12)) :
    (M.crossingUnrebaseAt m).ν = m.ν := rfl

lemma rebase_isFeasibleOn_iff {a : ℝ} {X : Set ℝ} {g : ℝ → ℝ} :
    M.rebase.toSource.IsFeasibleOn (a - M.rmin) X g ↔ M.toSource.IsFeasibleOn a X g := by
  unfold ShiftSource.IsFeasibleOn
  rw [M.rebase_testClass_iff, M.rebase_gVac]

/-- The constrained threshold `T_F` is unchanged by rebasing (`c̃' = c̃ - 12 r_min`). -/
theorem rebase_constrainedThresholdS (c : ℝ) (F : Set ℝ) :
    constrainedThresholdS M.rebase.toSource (c - 12 * M.rmin) F = constrainedThresholdS M.toSource c F := by
  unfold constrainedThresholdS constrainedGapsS
  congr 1
  ext τ
  simp only [mem_ofPred_eq, M.rebase_charge, M.rebase_isFeasibleOn_iff]

/-- The maximal terminal threshold of the mixture with prescribed sites `F.s c` (`B_n = T_mix(n; s_1,…,s_{m_0-1})`,
`ds:E`(b)), at the original charge `c = n`. -/
noncomputable def hbB (D : ShellHBData) (F : HBSiteFamily D) (c : ℝ) : ℝ :=
  constrainedThresholdS M.toSource c (hbSiteSet D (F.s c))

/-- `B_n` of the mixture is `B` of the rebased `CommonSource` at the rebased charge and sites. -/
lemma hbB_rebase {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0) (D : ShellHBData) (F : HBSiteFamily D) (c : ℝ) :
    (F.rebase M.rmin_nonneg).B (M.rebase.commonSource hi₀) (c - 12 * M.rmin) = M.hbB D F c := by
  unfold HBSiteFamily.B hbB
  rw [HBSiteFamily.rebase_s_sub]
  exact M.rebase_constrainedThresholdS c _

/-- The common-source charge bound of the rebased mixture, `12 a₀`, shifted back: all `c ≥ M.chargeBound` have
`c - 12 r_min ≥ 12 a₀`. -/
noncomputable def chargeBound : ℝ := 12 * max M.rebase.Smax 1 + 12 * M.rmin

end MixtureData

/-! ### Threshold -/

/-- **`pmix:rigidity`(c), threshold, positive finite mixtures** (original parameter, `n = c`, `o(n^{1/3})`
offsets, no hypothesis beyond the paper's): `B_n = ξ̄ n - c_* z_{m_0} n^{1/3} + o(n^{1/3})`, where
`B_n = T_mix(n; s_1,…,s_{m_0-1})` is the maximal terminal threshold of mixed crossing measures on
`{s_1,…,s_{m_0-1}} ∪ [B_n, ∞)`.  Proof: `src_hb_threshold` for the rebased mixture and `pmix:rebase` (a), (b). -/
theorem mix_hb_threshold (M : MixtureData) (D : ShellHBData) (F : HBSiteFamily D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in atTop, levelTime (-cStar * D.tm - ε) c ≤ M.hbB D F c ∧
      M.hbB D F c ≤ levelTime (-cStar * D.tm + ε) c := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have h := src_hb_threshold (M.rebase.commonSource hi₀) D (F.rebase M.rmin_nonneg) (half_pos hε)
  filter_upwards [(tendsto_sub_const_atTop (12 * M.rmin)).eventually h,
    levelTime_shift_cmp (A := -cStar * D.tm - ε) (B := -cStar * D.tm - ε / 2) (by linarith)
      M.rmin_nonneg,
    levelTime_shift_cmp (A := -cStar * D.tm + ε / 2) (B := -cStar * D.tm + ε) (by linarith)
      M.rmin_nonneg] with c hc h1 h2
  rw [M.hbB_rebase hi₀ D F c] at hc
  exact ⟨h1.1.trans hc.1, hc.2.trans h2.2⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_hb_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_hb_threshold

/-! ### Occupancy -/

/-- A sequence of mixed crossing measures `ν_j` of the (un-rebased) mixture `M` at charges `c_j → ∞` on
`{s_{j,z}} ∪ [τ_j, ∞)` at prescribed Hermite-Biehler sites (`pmix:rigidity`(c)):
`s_{j,z} = ξ̄ c_j - c_* z c_j^{1/3} + o(c_j^{1/3})` and `τ_j ≥ ξ̄ c_j - c_* t_m c_j^{1/3} - o(c_j^{1/3})`.
(In contrast to `SrcHBSequence`, there is no charge bound: the statements below are about large `j`.) -/
structure MixHBSequence (M : MixtureData) (D : ShellHBData) where
  c : ℕ → ℝ
  meas : ∀ j, SourceCrossingMeasure M.toSource (c j / 12)
  s : ℕ → ℝ → ℝ
  τ : ℕ → ℝ
  tendsto_c : Tendsto c atTop atTop
  c_pos : ∀ j, 0 < c j
  s_pos : ∀ j, ∀ z ∈ D.S, z ≠ D.tm → 0 < s j z
  τ_pos : ∀ j, 0 < τ j
  supp : ∀ j, (meas j).ν (hbSiteSet D (s j) ∪ Ici (τ j))ᶜ = 0
  s_asymp : ∀ z ∈ D.S, z ≠ D.tm → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    |s j z - levelTime (-cStar * z) (c j)| ≤ ε * (c j) ^ ((1 : ℝ) / 3)
  τ_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, levelTime (-cStar * D.tm - ε) (c j) ≤ τ j

namespace MixHBSequence

variable {M : MixtureData} {D : ShellHBData} (S : MixHBSequence M D)

/-- The tail `j ↦ j + N` of the sequence, rebased to `c' = c - 12 r_min`, as a `SrcHBSequence` of the rebased
mixture, for `N` past the charge bound of the rebased common source. -/
noncomputable def rebased {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0) (N : ℕ)
    (hN : ∀ j, N ≤ j → M.chargeBound ≤ S.c j) : SrcHBSequence (M.rebase.commonSource hi₀) D where
  c j := S.c (j + N) - 12 * M.rmin
  meas j := M.crossingRebaseAt (S.meas (j + N))
  s j z := S.s (j + N) z
  τ j := S.τ (j + N)
  tendsto_c := (tendsto_sub_const_atTop (12 * M.rmin)).comp
    (S.tendsto_c.comp (tendsto_add_atTop_nat N))
  c_pos j := by
    have := hN (j + N) (by omega)
    have h1 : (1 : ℝ) ≤ max M.rebase.Smax 1 := le_max_right _ _
    unfold MixtureData.chargeBound at this
    linarith
  shift_le j := by
    have := hN (j + N) (by omega)
    unfold MixtureData.chargeBound at this
    show 12 * max M.rebase.Smax 1 ≤ S.c (j + N) - 12 * M.rmin
    linarith
  s_pos j := S.s_pos (j + N)
  τ_pos j := S.τ_pos (j + N)
  supp j := S.supp (j + N)
  s_asymp z hz hzt ε hε := by
    have hc := S.tendsto_c.comp (tendsto_add_atTop_nat N)
    filter_upwards [(tendsto_add_atTop_nat N).eventually (S.s_asymp z hz hzt (ε / 4) (by positivity)),
      hc.eventually (siteTransfer (-cStar * z) M.rmin_nonneg hε)] with j h1 h2
    exact h2 _ h1
  τ_lower ε hε := by
    have hc := S.tendsto_c.comp (tendsto_add_atTop_nat N)
    filter_upwards [(tendsto_add_atTop_nat N).eventually (S.τ_lower (ε / 2) (half_pos hε)),
      hc.eventually (levelTime_shift_cmp (A := -cStar * D.tm - ε) (B := -cStar * D.tm - ε / 2)
        (by linarith) M.rmin_nonneg)] with j h1 h2
    exact h2.2.trans h1

end MixHBSequence

/-- **`pmix:rigidity`(c), occupancy, positive finite mixtures** (original parameter): along a sequence of mixed
crossing measures on `{s_{j,z}} ∪ [τ_j, ∞)` as in `MixHBSequence`, every prescribed site carries strictly positive
`ν_j`-mass for all large `j`.  (`src_hb_occupancy` through `pmix:rebase`: the measures are the same, the
prescribed sites are unchanged points of the `t`-axis.) -/
theorem mix_hb_occupancy (M : MixtureData) (D : ShellHBData) (S : MixHBSequence M D) {z : ℝ}
    (hz : z ∈ D.S) (hzt : z ≠ D.tm) : ∀ᶠ j in atTop, 0 < (S.meas j).ν {S.s j z} := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  obtain ⟨N, hN⟩ := eventually_atTop.1 (S.tendsto_c.eventually_ge_atTop M.chargeBound)
  have h := src_hb_occupancy (M.rebase.commonSource hi₀) D (S.rebased hi₀ N hN) hz hzt
  exact eventually_of_add_nat (P := fun j => 0 < (S.meas j).ν {S.s j z}) N h

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_hb_occupancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_hb_occupancy

/-! ### Bounded-offset lower bound -/

/-- **Theorem `FT-L.FW` (`wone:ftlfw`) for positive finite mixtures at every strict Hermite-Biehler level
`D : ShellHBData`, original parameter, bounded offsets, zero vacuum slack** (`pmix:rigidity`(c), bounded-offset
lower bound `(pmix:main-hb)`): for `R_off ≥ 0` there are `C_*`, `D_-` such that for `c ≥ C_*` every weakly feasible
test `g` of `M.toSource` at `(c/12, T)` that is nonnegative at points `t s`, `|t s - (ξ̄ c - c_* c^{1/3} s)| ≤ R_off`,
of every prescribed site `s ∈ D.S.erase D.tm`, satisfies `T ≥ ξ̄ c + c_* |t_{m₀}| c^{1/3} - D_-`.
Rebased: `R'_off = R_off + 12 ξ̄ r_min + 1` (`rebase_b_offset`).  Limitation: vacuum slack `C_vac > 0` is not covered. -/
theorem ftlfw_hb_mixture (M : MixtureData) (D : ShellHBData) {R_off : ℝ} (hR_off : 0 ≤ R_off) :
    ∃ C_star D_minus : ℝ, ∀ c : ℝ, C_star ≤ c → ∀ (T : ℝ) (g t : ℝ → ℝ),
      (∀ s ∈ D.S.erase D.tm,
        |t s - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * s)| ≤ R_off ∧ 0 ≤ g (t s)) →
      M.toSource.IsWeaklyFeasible (c / 12) T g →
      xiBar * c + cStar * |D.tm| * c ^ (1 / 3 : ℝ) - D_minus ≤ T := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hxi : 0 ≤ xiBar := by unfold xiBar; have := xiStar_pos; positivity
  have hR' : 0 ≤ R_off + 12 * xiBar * M.rmin + 1 := by
    have := M.rmin_nonneg
    positivity
  obtain ⟨C₁, D₁, hft⟩ := ftlfw_hb_commonSource (M.rebase.commonSource hi₀) D hR'
  obtain ⟨K, hK⟩ := levelTime_rebase_bdd (cStar * |D.tm|) M.rmin_nonneg
  have hoff : ∀ᶠ n : ℝ in atTop, ∀ s ∈ D.S.erase D.tm, ∀ x : ℝ,
      |x - (xiBar * n - cStar * s * n ^ ((1 : ℝ) / 3))| ≤ R_off →
        |x - (xiBar * (n - 12 * M.rmin) - cStar * s * (n - 12 * M.rmin) ^ ((1 : ℝ) / 3))| ≤
          R_off + 12 * xiBar * M.rmin + 1 := by
    rw [Filter.eventually_all_finset]
    intro s _
    obtain ⟨n₀, hn₀⟩ := rebase_b_offset s R_off M.rmin_nonneg
    exact eventually_atTop.2 ⟨n₀, hn₀⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hoff.and hK)
  refine ⟨max N (C₁ + 12 * M.rmin), D₁ + K, fun c hc T g t hs hfeas => ?_⟩
  have hcN : N ≤ c := (le_max_left _ _).trans hc
  have hcC : C₁ + 12 * M.rmin ≤ c := (le_max_right _ _).trans hc
  obtain ⟨hoffc, hKc⟩ := hN c hcN
  have h := hft (c - 12 * M.rmin) (by linarith) T g t (fun s hsm => by
      obtain ⟨h1, h2⟩ := hs s hsm
      refine ⟨?_, h2⟩
      have e : xiBar * c - cStar * c ^ (1 / 3 : ℝ) * s = xiBar * c - cStar * s * c ^ ((1 : ℝ) / 3) := by
        ring
      rw [e] at h1
      have := hoffc s hsm (t s) h1
      have e2 : cStar * (c - 12 * M.rmin) ^ (1 / 3 : ℝ) * s =
          cStar * s * (c - 12 * M.rmin) ^ ((1 : ℝ) / 3) := by ring
      rw [e2]
      exact this)
    (by
      show M.rebase.toSource.IsWeaklyFeasible ((c - 12 * M.rmin) / 12) T g
      rw [M.rebase_charge]
      exact M.rebase_isWeaklyFeasible_iff.2 hfeas)
  have hLT : ∀ c' : ℝ, xiBar * c' + cStar * |D.tm| * c' ^ (1 / 3 : ℝ) = levelTime (cStar * |D.tm|) c' :=
    fun c' => rfl
  rw [hLT] at h ⊢
  have := (abs_le.1 hKc).1
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ftlfw_hb_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ftlfw_hb_mixture

end FormalResearch.ModularBootstrap.Mixtures
