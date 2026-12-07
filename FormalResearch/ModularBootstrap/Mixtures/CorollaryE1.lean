module

public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidity
public import FormalResearch.ModularBootstrap.Mixtures.O1

/-!
# Corollary E1 for common sources and positive mixtures (`ds:E1`, `dual_spectrum.tex`)

`ds:E1` for every fixed positive finite mixture of `(H_{w,mix})`, from `pmix_duality_mixture`
(`ds:E`(b) with `F = ∅`), `theorem_primal_src` (`ds:primal`(c), atomicity) and `pmix_o1_mixture`
(`pmix:o1`, `T_V = T_* + O(1)`):

* `ds_E1_mixture`: for all large `c̃` there is a crossing measure `ν_*(c̃)` of `M.toSource` with gap
  exactly `T_V(c̃)` (`ν_*(Iio T_V) = 0`, positive mass in every `(-∞, T_V + ε)`), locally finite
  atomic with an atom at `T_V`, `Δ_best = c̃/12 + T_V`, `|T_V - T_*| ≤ C` and
  `|Δ_best - (c̃/Λ_V + A_opt c̃^{1/3})| ≤ C`; and `(T_V - T_*)/c̃^{1/3} → 0` along every `c̃_j → ∞`.
* `ds_E1_rigidity_common`, `ds_E1_rigidity_mixture`: the consequence "`(Gap)` of `sr:Sigma0`,
  `sr:Sigma` holds for `ν_*(c̃_j)`": every sequence `c̃_j → ∞` has a sequence of locally finite
  atomic optimal crossing measures `ν_*(c̃_j)` (a `SourceCrossingSequence`, in the rebased variable
  for a mixture) obeying `GapCondition`, with the conclusions of `Σ₀` and `Σ` for their
  Cardy-normalised spectral measures (`src_sigma_unconditional`).

Scope: the fixed-weight `(w, Q)` case is the sibling statement `Duality/CorollaryE1Atomic.ds_E1`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.Upper.Rigidity

/-- A crossing measure can be re-indexed along an equality of charges without changing `ν`. -/
lemma exists_crossingMeasure_charge_cast {src : ShiftSource} {a a' : ℝ} (h : a = a')
    (m : SourceCrossingMeasure src a) : ∃ m' : SourceCrossingMeasure src a', m'.ν = m.ν := by
  subst h
  exact ⟨m, rfl⟩

/-- **Atomicity of optimal crossing measures of a common source** (`ds:primal`(c) at `F = ∅`): every
crossing measure carried by `[T_V, ∞)` is locally finite atomic with an atom at `T_V`. -/
theorem commonSource_optimal_atomic (C : CommonSource) {cTilde : ℝ} (hc : 12 * C.a₀ ≤ cTilde)
    (meas : SourceCrossingMeasure C.src (cTilde / 12)) (hν : meas.ν (Ici (C.src.T_V cTilde))ᶜ = 0) :
    (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
      0 < meas.ν {C.src.T_V cTilde} := by
  obtain ⟨-, gs, -, -, hatom, -⟩ :=
    theorem_primal_src C hc (F := ∅) isCompact_empty (empty_subset _)
  obtain ⟨B⟩ := pmix_duality_common C hc
  have hT : constrainedThresholdS C.src cTilde ∅ = C.src.T_V cTilde :=
    (theorem_E_b_compact_empty_src B.at_ B.T_V_pos).1
  rw [hT] at hatom
  exact hatom meas (by rwa [empty_union])

/-- **Atomicity of optimal crossing measures of a mixture**, through rebasing. -/
theorem mixture_optimal_atomic (M : MixtureData) {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0)
    {cTilde : ℝ} (hc : 12 * (M.rebase.commonSource hi₀).a₀ ≤ cTilde - 12 * M.rmin)
    (meas : SourceCrossingMeasure M.toSource (cTilde / 12))
    (hν : meas.ν (Ici (M.toSource.T_V cTilde))ᶜ = 0) :
    (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
      0 < meas.ν {M.toSource.T_V cTilde} := by
  obtain ⟨m', hm'⟩ := exists_crossingMeasure_charge_cast (M.rebase_charge cTilde).symm
    (rebase_crossingMeasure M meas)
  have hTV : M.rebase.toSource.T_V (cTilde - 12 * M.rmin) = M.toSource.T_V cTilde :=
    M.rebase_T_V cTilde
  have := commonSource_optimal_atomic (M.rebase.commonSource hi₀) hc m'
    (by
      show m'.ν (Ici (M.rebase.toSource.T_V (cTilde - 12 * M.rmin)))ᶜ = 0
      rw [hm', hTV]
      exact hν)
  have e : (M.rebase.commonSource hi₀).src.T_V (cTilde - 12 * M.rmin) = M.toSource.T_V cTilde := hTV
  rw [hm', e] at this
  exact this

/-- **Corollary E1 (`ds:E1`) for a positive finite mixture** `M` of `(H_{w,mix})`: see the module
docstring. -/
theorem ds_E1_mixture (M : MixtureData) :
    ∃ c₀ C : ℝ, 0 ≤ C ∧
      (∀ {c : ℝ}, c₀ ≤ c →
        0 < M.toSource.T_V c ∧
        |M.toSource.T_V c - TStar c| ≤ C ∧
        |M.toSource.Delta_best c - (c / lambdaV + Aopt * c ^ ((1 : ℝ) / 3))| ≤ C ∧
        ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
          meas.ν (Iio (M.toSource.T_V c)) = 0 ∧
          (∀ ε : ℝ, 0 < ε → 0 < meas.ν (Iio (M.toSource.T_V c + ε))) ∧
          M.toSource.Delta_best c = c / 12 + M.toSource.T_V c ∧
          (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
          0 < meas.ν {M.toSource.T_V c}) ∧
      (∀ cSeq : ℕ → ℝ, Tendsto cSeq atTop atTop →
        Tendsto (fun j => (M.toSource.T_V (cSeq j) - TStar (cSeq j)) / (cSeq j) ^ ((1 : ℝ) / 3))
          atTop (𝓝 0)) := by
  obtain ⟨c₁, D_m, D_p, hDm, hDp, ho1⟩ := M.pmix_o1_mixture
  obtain ⟨c₂, D, hD, hdel⟩ := M.pmix_o1_Delta
  obtain ⟨i₀, hi₀, hdual⟩ := pmix_duality_mixture M
  set a₁ : ℝ := 12 * (M.rebase.commonSource hi₀).a₀ + 12 * M.rmin with ha₁
  have hCnn : 0 ≤ max (max D_m D_p) D := le_max_of_le_right hD
  have hmain : ∀ {c : ℝ}, max (max c₁ c₂) a₁ ≤ c →
      0 < M.toSource.T_V c ∧ |M.toSource.T_V c - TStar c| ≤ max (max D_m D_p) D ∧
      |M.toSource.Delta_best c - (c / lambdaV + Aopt * c ^ ((1 : ℝ) / 3))| ≤
        max (max D_m D_p) D ∧
      ∃ meas : SourceCrossingMeasure M.toSource (c / 12),
        meas.ν (Iio (M.toSource.T_V c)) = 0 ∧
        (∀ ε : ℝ, 0 < ε → 0 < meas.ν (Iio (M.toSource.T_V c + ε))) ∧
        M.toSource.Delta_best c = c / 12 + M.toSource.T_V c ∧
        (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ meas.ν Zᶜ = 0) ∧
        0 < meas.ν {M.toSource.T_V c} := by
    intro c hc
    have hc1 : c₁ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
    have hc2 : c₂ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
    have hca : a₁ ≤ c := (le_max_right _ _).trans hc
    have hcc : 12 * (M.rebase.commonSource hi₀).a₀ ≤ c - 12 * M.rmin := by
      rw [ha₁] at hca; linarith
    obtain ⟨hw0, hwle, hup⟩ := ho1 hc1
    obtain ⟨-, hTw, hwv, -, hgr⟩ := hdual hcc
    have hpos : 0 < M.toSource.T_V c := lt_of_lt_of_le hTw hwv
    obtain ⟨⟨hτmem, hmeas⟩, hmax⟩ := hgr
    obtain ⟨meas, hmν⟩ := hmeas
    have hatom := mixture_optimal_atomic M hi₀ hcc meas hmν
    refine ⟨hpos, ?_, ?_, meas, ?_, fun ε hε => ?_, rfl, hatom.1, hatom.2⟩
    · rw [abs_le]
      constructor <;> linarith [le_max_left D_m D_p, le_max_right D_m D_p,
        le_max_left (max D_m D_p) D]
    · exact (hdel hc2).trans (le_max_right _ _)
    · rwa [compl_Ici] at hmν
    · exact lt_of_lt_of_le hatom.2 (measure_mono (by
        intro t ht
        simp only [mem_singleton_iff] at ht
        simp only [mem_Iio]
        linarith))
  refine ⟨max (max c₁ c₂) a₁, max (max D_m D_p) D, hCnn, fun {c} hc => hmain hc, ?_⟩
  intro cSeq hc
  set K := max (max D_m D_p) D with hK
  have hrt : Tendsto (fun j => (cSeq j) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hc
  have hbd : Tendsto (fun j => K / (cSeq j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hrt
  have hbd' : Tendsto (fun j => -(K / (cSeq j) ^ ((1 : ℝ) / 3))) atTop (𝓝 0) := by
    simpa using hbd.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbd' hbd ?_ ?_
  · filter_upwards [hc.eventually (eventually_ge_atTop (max (max c₁ c₂) a₁)),
      hc.eventually (eventually_gt_atTop (0 : ℝ))] with j hj hj0
    have hr : 0 < (cSeq j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hj0 _
    have := (abs_le.1 (hmain hj).2.1).1
    rw [← neg_div, div_le_div_iff_of_pos_right hr]
    exact this
  · filter_upwards [hc.eventually (eventually_ge_atTop (max (max c₁ c₂) a₁)),
      hc.eventually (eventually_gt_atTop (0 : ℝ))] with j hj hj0
    have hr : 0 < (cSeq j) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hj0 _
    have := (abs_le.1 (hmain hj).2.1).2
    rw [div_le_div_iff_of_pos_right hr]
    exact this

/-- **`ds:E1`, spectral-rigidity consequence for a common source** (`(Gap)` of `sr:Sigma0`,
`sr:Sigma` holds for `ν_*(c̃_j)`): for every `c̃_j → ∞` above `c₀` there are locally finite atomic
optimal crossing measures `ν_*(c̃_j)` with `τ_j = T_V(c̃_j)`, obeying `GapCondition`, and the
Cardy-normalised spectral measures satisfy the conclusions of `Σ₀` and `Σ`. -/
theorem ds_E1_rigidity_common (C : CommonSource) :
    ∃ c₀ : ℝ, 12 * C.a₀ ≤ c₀ ∧ ∀ cSeq : ℕ → ℝ, Tendsto cSeq atTop atTop → (∀ j, c₀ ≤ cSeq j) →
      ∃ S : SourceCrossingSequence C, S.c = cSeq ∧ (∀ j, S.τ j = C.src.T_V (cSeq j)) ∧
        (∀ j, ∀ ε : ℝ, 0 < ε → 0 < (S.meas j).ν (Iio (S.τ j + ε))) ∧
        (∀ j, (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ (S.meas j).ν Zᶜ = 0) ∧
          0 < (S.meas j).ν {S.τ j}) ∧
        GapCondition S.c S.τ ∧ SigmaZeroConclusion S.c S.τ S.μS ∧ SigmaConclusion S.μS := by
  obtain ⟨c₀, hc₀, h⟩ := src_exists_optimalCrossingSequence C
  refine ⟨c₀, hc₀, fun cSeq hc hge => ?_⟩
  obtain ⟨S, hS, hτ, hchg, hgap⟩ := h cSeq hc hge
  refine ⟨S, hS, hτ, hchg, fun j => ?_, hgap, src_sigmaZero_crossing C S hgap,
    src_sigma_crossing C S hgap⟩
  have hcj : 12 * C.a₀ ≤ cSeq j := hc₀.trans (hge j)
  have hν : (S.meas j).ν (Ici (C.src.T_V (cSeq j)))ᶜ = 0 := by
    rw [compl_Ici, ← hτ j]
    exact S.gap j
  have hS' : S.c j = cSeq j := by rw [hS]
  obtain ⟨m', hm'⟩ := exists_crossingMeasure_charge_cast (congrArg (· / 12) hS') (S.meas j)
  have := commonSource_optimal_atomic C hcj m' (by rw [hm']; exact hν)
  rw [hm', ← hτ j] at this
  exact this

/-- **`ds:E1`, spectral-rigidity consequence for a positive mixture**: in the rebased variable
`c̃' = c̃ - 12 r_min` (`MixtureData.rebase`), the mixture's optimal crossing measures `ν_*(c̃_j)`,
with `τ_j = T_V^{mix}(c̃_j)`, form a `SourceCrossingSequence` of the rebased common source
obeying `GapCondition`, with the conclusions of `Σ₀` and `Σ`. -/
theorem ds_E1_rigidity_mixture (M : MixtureData) :
    ∃ (i₀ : Fin M.s) (hi₀ : M.rebase.r i₀ = 0) (c₀ : ℝ),
      12 * (M.rebase.commonSource hi₀).a₀ + 12 * M.rmin ≤ c₀ ∧
      ∀ cSeq : ℕ → ℝ, Tendsto cSeq atTop atTop → (∀ j, c₀ ≤ cSeq j) →
        ∃ S : SourceCrossingSequence (M.rebase.commonSource hi₀),
          S.c = (fun j => cSeq j - 12 * M.rmin) ∧ (∀ j, S.τ j = M.toSource.T_V (cSeq j)) ∧
          (∀ j, ∀ ε : ℝ, 0 < ε → 0 < (S.meas j).ν (Iio (S.τ j + ε))) ∧
          (∀ j, (∃ Z : Set ℝ, (∀ R : ℝ, (Z ∩ Icc 0 R).Finite) ∧ (S.meas j).ν Zᶜ = 0) ∧
            0 < (S.meas j).ν {S.τ j}) ∧
          GapCondition S.c S.τ ∧ SigmaZeroConclusion S.c S.τ S.μS ∧ SigmaConclusion S.μS := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  obtain ⟨c₁, hc₁, h⟩ := ds_E1_rigidity_common (M.rebase.commonSource hi₀)
  refine ⟨i₀, hi₀, max (c₁ + 12 * M.rmin) (12 * (M.rebase.commonSource hi₀).a₀ + 12 * M.rmin),
    le_max_right _ _, fun cSeq hc hge => ?_⟩
  have hrm := M.rmin_nonneg
  have hge' : ∀ j, c₁ ≤ cSeq j - 12 * M.rmin := fun j => by
    have := (le_max_left _ _).trans (hge j)
    linarith
  have hc' : Tendsto (fun j => cSeq j - 12 * M.rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hc
  obtain ⟨S, hS, hτ, hchg, hatom, hgap, hs0, hs1⟩ := h _ hc' hge'
  refine ⟨S, hS, fun j => ?_, hchg, hatom, hgap, hs0, hs1⟩
  rw [hτ j]
  exact M.rebase_T_V (cSeq j)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ds_E1_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.ds_E1_mixture

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ds_E1_rigidity_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.ds_E1_rigidity_common

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.ds_E1_rigidity_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.ds_E1_rigidity_mixture

end FormalResearch.ModularBootstrap.Mixtures
