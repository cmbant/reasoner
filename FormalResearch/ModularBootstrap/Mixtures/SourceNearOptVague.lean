module

public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidity
public import FormalResearch.ModularBootstrap.Mixtures.SourceO1Lower

/-!
# Near-optimal vague convergence for common sources and mixtures (`pmix:rigidity`(a), `dsl:one-level-clusters` input)

`dual_spectrum_limit.tex`, Theorem E'-C (`dsl:one-level-clusters`) and Proposition E'-M
(`dsl:near-opt-mass`) use, for a positive mixture or uniformly dominated source, the vague-limit conclusion of
`positive_mixtures.tex` `pmix:rigidity`(a) for *near-optimal* crossing measures. This file proves that
input unconditionally for every `C : CommonSource`, the source analogue of `near_opt_isVagueLimit`
(`Duality/Primal/OneLevelClusters.lean`):

* `src_gapCondition_T_V_sub`: `(Gap)` for `τ_n = T_V(c_n) - η_n`, `η_n = o(c_n^{1/3})`;
* `src_near_opt_isVagueLimit`: `μ_S → airyMeasure` vaguely for every sequence of source crossing
  measures supported on `[T_V(c_n) - η_n, ∞)`;
* `src_near_opt_first_node_mass`: the spectral mass of any window `|u - a_1| < r`, `0 < r < |a_1 - a_2|`,
  tends to `Ai'(a_1)^{-2}`;
* `mixture_near_opt_isVagueLimit`, `mixture_near_opt_first_node_mass`: the same for a positive mixture
  `M : MixtureData`, in the rebased coordinates of `pmix:rebase` (charge `c_n - 12 r_min`, source
  `M.rebase.toSource`, crossing measures transported by `rebase_crossingMeasure`).

Scope. This is only the vague-limit half of the one-level cluster theory. The exact cluster structure
(`dsl:one-level-clusters`(a),(b)) and the raw first-cluster mass (`dsl:near-opt-mass`, `dsl:D1-exact`,
`dsl:d1-asym`) additionally use the normalised blow-up limit `bl:norm` of the weak extremals (zero structure of
`ψ̃`, first-moment bound at the simple terminal zero); that is available in Lean only for
`FixedWeightProblem`, not for sources, so those statements are not proved here. All results are proved
unconditionally. The original (unrebased) chart of a mixture is not treated: it needs local finiteness of the
unrebased spectral measure, a hypothesis of `rebase_vague_iff`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.Upper.Assembly

/-! ### 1. `(Gap)` and positivity of the near-optimal gap -/

/-- Lower threshold bound `T_*(c) - D ≤ T_V(c)` for `c ≥ c₁`, from `pmix_o1_common`. -/
lemma src_T_V_lower (C : CommonSource) :
    ∃ c₁ D : ℝ, 12 * C.a₀ ≤ c₁ ∧ ∀ {c : ℝ}, c₁ ≤ c → TStar c - D ≤ C.src.T_V c := by
  obtain ⟨c₁, D_m, D_p, _, _, h12, h⟩ := pmix_o1_common C
  exact ⟨c₁, D_m, h12, fun {c} hc => (h hc).1.trans (h hc).2.1⟩

/-- `(Gap)` for `τ_n = T_V(c_n) - η_n` when `η_n / c_n^{1/3} → 0`. -/
lemma src_gapCondition_T_V_sub (C : CommonSource) {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0)) :
    GapCondition c (fun n => C.src.T_V (c n) - η n) := by
  obtain ⟨c₁, D, -, hlo⟩ := src_T_V_lower C
  intro δ hδ
  have hc13 : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have hD_lim : Tendsto (fun n => D / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc13
  have hsum : Tendsto (fun n => D / (c n) ^ ((1 : ℝ) / 3) + η n / (c n) ^ ((1 : ℝ) / 3))
      atTop (𝓝 0) := by
    simpa using hD_lim.add hη_o
  filter_upwards [hc.eventually_ge_atTop c₁, hc13.eventually_gt_atTop 0,
    hsum.eventually (gt_mem_nhds hδ)] with n hcn hc3 hlt
  have htv := hlo hcn
  have hmul : (D / (c n) ^ ((1 : ℝ) / 3) + η n / (c n) ^ ((1 : ℝ) / 3)) * (c n) ^ ((1 : ℝ) / 3) <
      δ * (c n) ^ ((1 : ℝ) / 3) := mul_lt_mul_of_pos_right hlt hc3
  have hdiv : (D / (c n) ^ ((1 : ℝ) / 3) + η n / (c n) ^ ((1 : ℝ) / 3)) * (c n) ^ ((1 : ℝ) / 3) =
      D + η n := by field_simp [hc3.ne']
  rw [hdiv] at hmul
  linarith

/-- The near-optimal gap `T_V(c_n) - η_n` is eventually positive when `η_n = o(c_n^{1/3})`. -/
lemma src_T_V_sub_eventually_pos (C : CommonSource) {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < C.src.T_V (c n) - η n := by
  obtain ⟨c₁, D, -, hlo⟩ := src_T_V_lower C
  have hxi : 0 < xiBar := by unfold xiBar; have := xiStar_pos; positivity
  have hA : 0 ≤ Aopt := by unfold Aopt; have := cStar_pos; positivity
  have hc13 : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have hη_lt : ∀ᶠ n in atTop, η n ≤ (c n) ^ ((1 : ℝ) / 3) := by
    filter_upwards [hc13.eventually_gt_atTop 0, hη_o.eventually (gt_mem_nhds zero_lt_one)]
      with n hc3 hlt
    exact ((div_lt_one hc3).mp hlt).le
  have hT_big : ∀ᶠ n in atTop, (c n) ^ ((1 : ℝ) / 3) + D < xiBar * c n := by
    have hdiv : Tendsto (fun n => ((c n) ^ ((1 : ℝ) / 3) + D) / c n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (c n) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc
      have h2 : Tendsto (fun n => D / c n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hc
      have h0 : Tendsto (fun n => (c n) ^ (-(2 / 3 : ℝ)) + D / c n) atTop (𝓝 0) := by
        simpa using h1.add h2
      refine h0.congr' ?_
      filter_upwards [hc.eventually_gt_atTop 0] with n hcn
      have hp : (c n) ^ ((1 : ℝ) / 3) / c n = (c n) ^ (-(2 / 3 : ℝ)) := by
        calc (c n) ^ ((1 : ℝ) / 3) / c n
            = (c n) ^ ((1 : ℝ) / 3) / (c n) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (c n) ^ ((1 : ℝ) / 3 - 1) := (Real.rpow_sub hcn _ _).symm
          _ = (c n) ^ (-(2 / 3 : ℝ)) := by norm_num
      rw [add_div, hp]
    filter_upwards [hc.eventually_gt_atTop 0, hdiv.eventually (gt_mem_nhds hxi)] with n hcn hlt
    have := (div_lt_iff₀ hcn).mp hlt
    linarith
  filter_upwards [hc.eventually_ge_atTop c₁, hc.eventually_gt_atTop 0, hη_lt, hT_big]
    with n hcn hcpos hηn hTb
  have htv := hlo hcn
  have hAc : 0 ≤ Aopt * (c n) ^ ((1 : ℝ) / 3) := mul_nonneg hA (Real.rpow_pos_of_pos hcpos _).le
  unfold TStar at htv
  linarith

/-! ### 2. Vague convergence for near-optimal source crossing measures -/

/-- Index-shifted source crossing sequence built from an eventual near-optimal sequence `(c_n, ν_n)`:
`S.c j = c (j + N₀)`, `S.μS j = μ_S(c_{j+N₀}, ν_{j+N₀})`, obeying `(Gap)`. -/
lemma src_near_opt_shift (C : CommonSource) {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν_seq : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12),
      ν_seq n = meas.ν ∧ meas.ν (Ici (C.src.T_V (c n) - η n))ᶜ = 0) :
    ∃ (N₀ : ℕ) (S : SourceCrossingSequence C), GapCondition S.c S.τ ∧
      ∀ j, S.μS j = spectralMeasureSrc C.src (c (j + N₀)) (ν_seq (j + N₀)) := by
  classical
  have hev : ∀ᶠ n in atTop,
      0 < c n ∧ 12 * C.a₀ ≤ c n ∧ 0 < C.src.T_V (c n) - η n ∧
      ∃ meas : SourceCrossingMeasure C.src (c n / 12),
        ν_seq n = meas.ν ∧ meas.ν (Ici (C.src.T_V (c n) - η n))ᶜ = 0 :=
    (hc.eventually_gt_atTop 0).and ((hc.eventually_ge_atTop (12 * C.a₀)).and
      ((src_T_V_sub_eventually_pos C hc hη_o).and hν))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let c' : ℕ → ℝ := fun j => c (j + N₀)
  let τ' : ℕ → ℝ := fun j => C.src.T_V (c (j + N₀)) - η (j + N₀)
  let meas' : ∀ j : ℕ, SourceCrossingMeasure C.src (c' j / 12) :=
    fun j => (hN₀ (j + N₀) (Nat.le_add_left N₀ j)).2.2.2.choose
  have hmeas' : ∀ j : ℕ, ν_seq (j + N₀) = (meas' j).ν ∧
      (meas' j).ν (Ici (τ' j))ᶜ = 0 := fun j =>
    (hN₀ (j + N₀) (Nat.le_add_left N₀ j)).2.2.2.choose_spec
  let S : SourceCrossingSequence C :=
    { c := c'
      τ := τ'
      meas := meas'
      tendsto_c := hc.comp (tendsto_add_atTop_nat N₀)
      c_pos := fun j => (hN₀ (j + N₀) (Nat.le_add_left N₀ j)).1
      shift_le := fun j => (hN₀ (j + N₀) (Nat.le_add_left N₀ j)).2.1
      τ_pos := fun j => (hN₀ (j + N₀) (Nat.le_add_left N₀ j)).2.2.1
      gap := fun j => by
        have hm := (hmeas' j).2
        rwa [compl_Ici] at hm }
  refine ⟨N₀, S, src_gapCondition_T_V_sub C (hc.comp (tendsto_add_atTop_nat N₀))
    (hη_o.comp (tendsto_add_atTop_nat N₀)), fun j => ?_⟩
  change spectralMeasureSrc C.src (S.c j) (S.meas j).ν = _
  rw [← (hmeas' j).1]

/-- **Near-optimal vague limit for every `CommonSource`** (`pmix:rigidity`(a), vague limit of
`sr:Sigma`): for any sequence of source crossing measures `ν_n` supported on `[T_V(c_n) - η_n, ∞)` with
`η_n = o(c_n^{1/3})` and `c_n → ∞`, the Cardy-normalised spectral measures converge vaguely to
`airyMeasure`. Source analogue of `near_opt_isVagueLimit`. -/
theorem src_near_opt_isVagueLimit (C : CommonSource) {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν_seq : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12),
      ν_seq n = meas.ν ∧ meas.ν (Ici (C.src.T_V (c n) - η n))ᶜ = 0) :
    IsVagueLimit atTop (fun n => spectralMeasureSrc C.src (c n) (ν_seq n)) airyMeasure := by
  obtain ⟨N₀, S, hgap, hS⟩ := src_near_opt_shift C hc hη_o hν
  have hlim : IsVagueLimit atTop S.μS airyMeasure := (src_sigma_crossing C S hgap).2.2.2.1
  intro g hg hcs
  have h := hlim g hg hcs
  simp only [hS] at h
  exact (tendsto_add_atTop_iff_nat N₀).mp h

/-- **First-node spectral mass for near-optimal sources**: for `0 < r < |a_1 - a_2|` the spectral mass of
`{|u - a_1| < r}` (and of the closed window) tends to `Ai'(a_1)^{-2}`. This is the spectral-measure
statement behind `dsl:D1-exact`; the raw mass `ν(window) / (2π V J)(T_V)` needs the first-moment bound,
which is not available for sources. -/
theorem src_near_opt_first_node_mass (C : CommonSource) {c η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν_seq : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12),
      ν_seq n = meas.ν ∧ meas.ν (Ici (C.src.T_V (c n) - η n))ᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|) :
    Tendsto (fun n => (spectralMeasureSrc C.src (c n) (ν_seq n)
        (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) ∧
    Tendsto (fun n => (spectralMeasureSrc C.src (c n) (ν_seq n)
        (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) := by
  obtain ⟨N₀, S, hgap, hS⟩ := src_near_opt_shift C hc hη_o hν
  obtain ⟨h1, h2⟩ := src_first_node_mass_of_gap C S hgap hr hr_sep
  simp only [hS] at h1 h2
  exact ⟨(tendsto_add_atTop_iff_nat N₀).mp h1, (tendsto_add_atTop_iff_nat N₀).mp h2⟩

/-! ### 3. Positive mixtures, in rebased coordinates -/

/-- Re-index a source crossing measure along an equality of charges. -/
def SourceCrossingMeasure.ofEq {src : ShiftSource} {a a' : ℝ} (h : a = a')
    (meas : SourceCrossingMeasure src a) : SourceCrossingMeasure src a' where
  ν := meas.ν
  supp_nonneg := meas.supp_nonneg
  finite_laplace := meas.finite_laplace
  crossing {β} hβ := by
    subst h
    exact meas.crossing hβ

/-- Transport of the near-optimality hypotheses of a positive mixture to its rebased common source
(`pmix:rebase`): charge `c_n - 12 r_min`, same gap `T_mix(c_n) - η_n`, same measures `ν_n`. -/
lemma mixture_rebased_hypotheses (M : MixtureData) {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0)
    {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν_seq : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12),
      ν_seq n = meas.ν ∧ meas.ν (Ici (M.toSource.T_V (c n) - η n))ᶜ = 0) :
    Tendsto (fun n => c n - 12 * M.rmin) atTop atTop ∧
    Tendsto (fun n => η n / (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure (M.rebase.commonSource hi₀).src
        ((c n - 12 * M.rmin) / 12),
      ν_seq n = meas.ν ∧
      meas.ν (Ici ((M.rebase.commonSource hi₀).src.T_V (c n - 12 * M.rmin) - η n))ᶜ = 0 := by
  refine ⟨tendsto_atTop_add_const_right _ _ hc, ?_, ?_⟩
  · have hc13 : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
    have hr : Tendsto (fun n => c n / (c n - 12 * M.rmin)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n => 12 * M.rmin / c n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hc
      have h2 : Tendsto (fun n => 1 / (1 - 12 * M.rmin / c n)) atTop (𝓝 1) := by
        have h3 : Tendsto (fun n => 1 - 12 * M.rmin / c n) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
        have h4 := h3.inv₀ (by norm_num)
        simpa [one_div] using h4
      refine h2.congr' ?_
      filter_upwards [hc.eventually_gt_atTop (12 * M.rmin), hc.eventually_gt_atTop 0]
        with n h1n h2n
      have : c n - 12 * M.rmin ≠ 0 := by linarith
      field_simp
    have hr13 : Tendsto (fun n => (c n / (c n - 12 * M.rmin)) ^ ((1 : ℝ) / 3)) atTop (𝓝 1) := by
      simpa using hr.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3))
    have := hη_o.mul hr13
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [hc.eventually_gt_atTop (12 * M.rmin), hc.eventually_gt_atTop 0,
      hc13.eventually_gt_atTop 0] with n h1n h2n h3n
    have h4 : 0 < c n - 12 * M.rmin := by linarith
    have h5 : 0 < (c n - 12 * M.rmin) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h4 _
    rw [Real.div_rpow h2n.le h4.le]
    field_simp
  · filter_upwards [hν] with n ⟨meas, h1, h2⟩
    have hch : c n / 12 - M.rmin = (c n - 12 * M.rmin) / 12 := by ring
    refine ⟨SourceCrossingMeasure.ofEq hch (rebase_crossingMeasure M meas), h1, ?_⟩
    have hTV : (M.rebase.commonSource hi₀).src.T_V (c n - 12 * M.rmin) = M.toSource.T_V (c n) :=
      M.rebase_T_V (c n)
    change (meas.ν) (Ici ((M.rebase.commonSource hi₀).src.T_V (c n - 12 * M.rmin) - η n))ᶜ = 0
    rwa [hTV]

/-- **Near-optimal vague limit for a positive mixture** (`pmix:rigidity`(a) with `pmix:rebase`): for a
positive finite mixture `M` and crossing measures `ν_n` of `M.toSource` at charge `c_n / 12` supported on
`[T_mix(c_n) - η_n, ∞)`, `η_n = o(c_n^{1/3})`, the spectral measures of the *rebased* source
`M.rebase.toSource` at charge `c_n - 12 r_min` (same measures `ν_n`, since the Cardy density is rebase
invariant) converge vaguely to `airyMeasure`. -/
theorem mixture_near_opt_isVagueLimit (M : MixtureData) {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν_seq : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12),
      ν_seq n = meas.ν ∧ meas.ν (Ici (M.toSource.T_V (c n) - η n))ᶜ = 0) :
    IsVagueLimit atTop
      (fun n => spectralMeasureSrc M.rebase.toSource (c n - 12 * M.rmin) (ν_seq n)) airyMeasure := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  obtain ⟨h1, h2, h3⟩ := mixture_rebased_hypotheses M hi₀ hc hη_o hν
  exact src_near_opt_isVagueLimit (M.rebase.commonSource hi₀) h1 h2 h3

/-- First-node spectral mass for a positive mixture in rebased coordinates, `0 < r < |a_1 - a_2|`. -/
theorem mixture_near_opt_first_node_mass (M : MixtureData) {c η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hη_o : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν_seq : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12),
      ν_seq n = meas.ν ∧ meas.ν (Ici (M.toSource.T_V (c n) - η n))ᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|) :
    Tendsto (fun n => (spectralMeasureSrc M.rebase.toSource (c n - 12 * M.rmin) (ν_seq n)
        (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) ∧
    Tendsto (fun n => (spectralMeasureSrc M.rebase.toSource (c n - 12 * M.rmin) (ν_seq n)
        (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  obtain ⟨h1, h2, h3⟩ := mixture_rebased_hypotheses M hi₀ hc hη_o hν
  exact src_near_opt_first_node_mass (M.rebase.commonSource hi₀) h1 h2 h3 hr hr_sep

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_near_opt_isVagueLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_near_opt_isVagueLimit

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_near_opt_first_node_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_near_opt_first_node_mass

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mixture_near_opt_isVagueLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixture_near_opt_isVagueLimit

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mixture_near_opt_first_node_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixture_near_opt_first_node_mass

end FormalResearch.ModularBootstrap.Mixtures
