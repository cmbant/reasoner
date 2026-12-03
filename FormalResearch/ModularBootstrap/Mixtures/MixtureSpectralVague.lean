module

public import FormalResearch.ModularBootstrap.Mixtures.RebaseAffine
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHB

/-!
# `pmix:rigidity`(c), vague limit in the original chart for positive finite mixtures

`positive_mixtures.tex`, Theorem PM.12 (`pmix:rigidity`) (c) and Lemma PM.1 (c) (`pmix:rebase`).  For a positive
finite mixture `M : MixtureData` and mixed crossing measures `ν_j` at the original charges `c_j = n_j`, the
Cardy-normalised window measures of the paper are
`μ_{ν_j} = (u_{n_j})_* ((2π V_mix J_{n_j})^{-1} ν_j|_{(0,∞)})` (`spectralMeasureSrc M.toSource c_j ν_j`).

* `mix_spectral_vague_iff`: `μ_{ν_j} → μ₀` vaguely iff the rebased measures `μ'_{ν_j}` (the same `ν_j`, the rebased
  mixture at `c_j - 12 r_min`) do.  This is `rebase_vague_iff` with its local-finiteness hypotheses discharged:
  the rebased measures are locally finite by `isLocallyFiniteMeasure_spectralMeasureSrc` (the rebased mixture is a
  `CommonSource`), and the original ones through the exact affine transport `u_n = l_n ∘ u_{n'}` of `Mixtures/RebaseAffine`.
* `mix_hb_vagueLimit` (**`pmix:rigidity`(c), vague limit, original chart**): along a `MixHBSequence` (mixed
  crossing measures on `{s_{j,z}} ∪ [τ_j, ∞)` with `o(c_j^{1/3})` offsets and
  `τ_j ≥ ξ̄ c_j - c_* t_m c_j^{1/3} - o(c_j^{1/3})`), `μ_{ν_j} → Σ_k ω_k δ_{z_k}` (`hbQuadMeasure D`) vaguely, along
  the full sequence.  Proof: `src_hb_vagueLimit` for the rebased mixture, then `mix_spectral_vague_iff`.
* `mix_hb_atom_tendsto`: the normalised mass `μ_{ν_j}({u_{c_j}(s_{j,z})})` of every prescribed site tends to the
  weight `ω_z` (`src_hb_atom_tendsto` and `μ_{ν_j}({u_n(s)}) = (m/m') μ'_{ν_j}({u_{n'}(s)})`, `m/m' → 1`).

Scope: finite positive mixtures of fixed products (`MixtureData`); the sequences are indexed by `ℕ` and the claims
are about the full sequence (the first finitely many terms, below the charge bound, do not matter).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.Rigidity FormalResearch.ModularBootstrap.FoldTip

/-- The Cardy-normalised spectral measure is the weighted push-forward `u_* ((W/J) ν|_{(0,∞)})`,
`W = (2π V)^{-1}`. -/
lemma spectralMeasureSrc_eq_wpush (src : ShiftSource) (c : ℝ) (ν : Measure ℝ) :
    spectralMeasureSrc src c ν =
      wpush (uAiry c) (jAiry c) (fun t => 1 / (2 * π * src.cardyV (c / 12) t)) (ν.restrict (Ioi 0)) := by
  unfold spectralMeasureSrc wpush
  have : spectralDensitySrc src c =
      fun t => ENNReal.ofReal (1 / (2 * π * src.cardyV (c / 12) t) / jAiry c t) := by
    funext t
    unfold spectralDensitySrc spectralWeightSrc
    rw [div_div]
  rw [this]

lemma restrict_Ioi_Iic_null (ν : Measure ℝ) : ν.restrict (Ioi 0) (Iic 0) = 0 := by
  rw [Measure.restrict_apply measurableSet_Iic]
  have : Iic (0 : ℝ) ∩ Ioi 0 = ∅ :=
    Set.eq_empty_of_forall_notMem fun t ht => absurd ht.1 (not_le.2 ht.2)
  rw [this, measure_empty]

namespace MixtureData

variable (M : MixtureData)

lemma rmin_lt_of_chargeBound {c : ℝ} (hc : M.chargeBound ≤ c) : 12 * M.rmin < c := by
  have h1 : (1 : ℝ) ≤ max M.rebase.Smax 1 := le_max_right _ _
  unfold chargeBound at hc
  linarith

lemma rebase_charge_pos {c : ℝ} (hc : M.chargeBound ≤ c) : 0 < c - 12 * M.rmin := by
  have h1 : (1 : ℝ) ≤ max M.rebase.Smax 1 := le_max_right _ _
  unfold chargeBound at hc
  linarith

lemma rebase_charge_ge {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0) {c : ℝ} (hc : M.chargeBound ≤ c) :
    12 * (M.rebase.commonSource hi₀).a₀ ≤ c - 12 * M.rmin := by
  unfold chargeBound at hc
  show 12 * max M.rebase.Smax 1 ≤ c - 12 * M.rmin
  linarith

end MixtureData

/-- **`pmix:rebase`(c) for mixed crossing measures** (vague convergence): for mixed crossing measures `ν_j` of the
mixture `M` at charges `c_j → ∞` above the charge bound, carried by `[τ_j, ∞)` with `τ_j > 0`, the original-chart
spectral measures `μ_{ν_j}` converge vaguely to `μ₀` if and only if the rebased ones `μ'_{ν_j}` (rebased
mixture at `c_j - 12 r_min`, the same measures `ν_j`) do. -/
theorem mix_spectral_vague_iff (M : MixtureData) {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0)
    {c τ : ℕ → ℝ} (hc : Tendsto c atTop atTop) (hcb : ∀ j, M.chargeBound ≤ c j)
    (meas : ∀ j, SourceCrossingMeasure M.toSource (c j / 12))
    (hτ : ∀ j, 0 < τ j) (hgap : ∀ j, (meas j).ν (Iio (τ j)) = 0) (μ₀ : Measure ℝ) :
    IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (c j) (meas j).ν) μ₀ ↔
      IsVagueLimit atTop
        (fun j => spectralMeasureSrc M.rebase.toSource (c j - 12 * M.rmin) (meas j).ν) μ₀ := by
  set W : ℕ → ℝ → ℝ := fun j t => 1 / (2 * π * M.toSource.cardyV (c j / 12) t) with hWdef
  have hWm : ∀ j, Measurable (W j) := fun j =>
    measurable_const.div (measurable_const.mul (M.toSource.continuous_cardyV (c j / 12)).measurable)
  have hW0 : ∀ j t, 0 < t → 0 ≤ W j t := fun j t ht => by
    have hAt := (M.rebase.commonSource hi₀).at_ (a := (c j - 12 * M.rmin) / 12)
      (by have := M.rebase_charge_ge hi₀ (hcb j); linarith)
    have hV : 0 ≤ M.rebase.toSource.cardyV ((c j - 12 * M.rmin) / 12) t := hAt.nonneg_V ht.le
    rw [M.rebase_charge, M.rebase_cardyV] at hV
    exact div_nonneg zero_le_one (by positivity)
  have hL : ∀ j, spectralMeasureSrc M.toSource (c j) (meas j).ν =
      wpush (uAiry (c j)) (jAiry (c j)) (W j) ((meas j).ν.restrict (Ioi 0)) := fun j =>
    spectralMeasureSrc_eq_wpush _ _ _
  have hR : ∀ j, spectralMeasureSrc M.rebase.toSource (c j - 12 * M.rmin) (meas j).ν =
      wpush (uAiry (c j - 12 * M.rmin)) (jAiry (c j - 12 * M.rmin)) (W j)
        ((meas j).ν.restrict (Ioi 0)) := fun j => by
    rw [spectralMeasureSrc_eq_wpush]
    congr 2
    funext t
    rw [M.rebase_charge, M.rebase_cardyV]
  have hlf : ∀ j, IsLocallyFiniteMeasure
      (wpush (uAiry (c j - 12 * M.rmin)) (jAiry (c j - 12 * M.rmin)) (W j)
        ((meas j).ν.restrict (Ioi 0))) := fun j => by
    rw [← hR j]
    exact isLocallyFiniteMeasure_spectralMeasureSrc (M.rebase.commonSource hi₀)
      (M.rebase_charge_pos (hcb j)) (M.rebase_charge_ge hi₀ (hcb j)) (M.crossingRebaseAt (meas j))
      (hτ j) (hgap j)
  have h := rebase_vague_iff_of_lf M.rmin_nonneg hc (fun j => M.rmin_lt_of_chargeBound (hcb j))
    (fun j => (meas j).ν.restrict (Ioi 0)) (fun j => restrict_Ioi_Iic_null _) W hWm hW0 hlf μ₀
  simpa only [hL, hR] using h

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_spectral_vague_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_spectral_vague_iff

/-- **`pmix:rigidity`(c), vague limit in the original chart, positive finite mixtures.**
Let `ν_j` be mixed crossing measures of `M` at the original charges `c_j → ∞` on
`{s_{j,z}} ∪ [τ_j, ∞)` (`MixHBSequence`: `s_{j,z} = ξ̄ c_j - c_* z c_j^{1/3} + o(c_j^{1/3})`,
`τ_j ≥ ξ̄ c_j - c_* t_m c_j^{1/3} - o(c_j^{1/3})`).  Then the Cardy-normalised window measures
`μ_{ν_j} = (u_{c_j})_* ((2π V_mix J_{c_j})^{-1} ν_j)` converge vaguely, along the full sequence, to
`Σ_{k ≥ 1} ω_k δ_{z_k}` (`hbQuadMeasure D`).  Proof: `src_hb_vagueLimit` for the rebased mixture on the tail of
the sequence, and `mix_spectral_vague_iff`. -/
theorem mix_hb_vagueLimit (M : MixtureData) (D : ShellHBData) (S : MixHBSequence M D) :
    IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (S.c j) (S.meas j).ν)
      (hbQuadMeasure D) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  obtain ⟨N, hN⟩ := eventually_atTop.1 (S.tendsto_c.eventually_ge_atTop M.chargeBound)
  have hN' : ∀ j, N ≤ j → M.chargeBound ≤ S.c j := fun j hj => hN j hj
  let S' := S.rebased hi₀ N hN'
  have h := src_hb_vagueLimit (M.rebase.commonSource hi₀) D S'
  have h2 := (mix_spectral_vague_iff M hi₀ (c := fun j => S.c (j + N)) (τ := S'.τ0)
    (S.tendsto_c.comp (tendsto_add_atTop_nat N)) (fun j => hN' _ (by omega))
    (fun j => S.meas (j + N)) S'.τ0_pos S'.gap0 (hbQuadMeasure D)).2 h
  intro g hg hcs
  exact (tendsto_add_atTop_iff_nat N).1 (h2 g hg hcs)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_hb_vagueLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_hb_vagueLimit

/-- `(n / (n - δ))^{1/6} → 1`. -/
lemma tendsto_sixth_ratio (δ : ℝ) :
    Tendsto (fun n : ℝ => n ^ ((1 : ℝ) / 6) / (n - δ) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℝ => 1 + δ / (n - δ)) atTop (𝓝 1) := by
    have h0 := (tendsto_const_nhds (x := δ)).div_atTop (tendsto_sub_const_atTop δ)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have h2 : Tendsto (fun n : ℝ => (1 + δ / (n - δ)) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) := by
    have := (Real.continuousAt_rpow_const (1 : ℝ) ((1 : ℝ) / 6) (Or.inl one_ne_zero)).tendsto.comp h1
    rw [Real.one_rpow] at this
    exact this
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (max δ 0)] with n hn
  have hn0 : 0 < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hnd : 0 < n - δ := by linarith [le_max_left δ 0]
  rw [← Real.div_rpow hn0.le hnd.le]
  congr 1
  field_simp
  ring

/-- **Atoms transport with the ratio `(c/c')^{1/6}`**: for `c` above the charge bound, a `ν` and `s > 0`, the
normalised mass of the point `u_c(s)` of the original chart is `(m/m')` times that of `u_{c'}(s)` in the rebased
chart (`c' = c - 12 r_min`, `m = c^{1/6}`, `m' = c'^{1/6}`).  (Consequence of `wpush_eq_affine`.) -/
theorem mix_spectral_atom (M : MixtureData) {c : ℝ} (hcb : M.chargeBound ≤ c) (ν : Measure ℝ) {s : ℝ}
    (hs : 0 < s) :
    (spectralMeasureSrc M.toSource c ν {uAiry c s}).toReal =
      (c ^ ((1 : ℝ) / 6) / (c - 12 * M.rmin) ^ ((1 : ℝ) / 6)) *
        (spectralMeasureSrc M.rebase.toSource (c - 12 * M.rmin) ν
          {uAiry (c - 12 * M.rmin) s}).toReal := by
  have hc'0 := M.rebase_charge_pos hcb
  have hc0 : 0 < c := by
    have := M.rmin_nonneg
    linarith
  set W : ℝ → ℝ := fun t => 1 / (2 * π * M.toSource.cardyV (c / 12) t) with hW
  have hWm : Measurable W :=
    measurable_const.div (measurable_const.mul (M.toSource.continuous_cardyV (c / 12)).measurable)
  have hL : spectralMeasureSrc M.toSource c ν =
      wpush (uAiry c) (jAiry c) W (ν.restrict (Ioi 0)) := spectralMeasureSrc_eq_wpush _ _ _
  have hR : spectralMeasureSrc M.rebase.toSource (c - 12 * M.rmin) ν =
      wpush (uAiry (c - 12 * M.rmin)) (jAiry (c - 12 * M.rmin)) W (ν.restrict (Ioi 0)) := by
    rw [spectralMeasureSrc_eq_wpush]
    congr 2
    funext t
    rw [M.rebase_charge, M.rebase_cardyV]
  have haff := wpush_eq_affine hc0 hc'0 W hWm (ν.restrict (Ioi 0)) (restrict_Ioi_Iic_null _)
  set k : ℝ := c ^ ((1 : ℝ) / 6) / (c - 12 * M.rmin) ^ ((1 : ℝ) / 6) with hkdef
  have hk0 : 0 < k := by
    have h1 : 0 < c ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hc0 _
    have h2 : 0 < (c - 12 * M.rmin) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hc'0 _
    positivity
  have e : ∀ y : ℝ, chartAffine c (c - 12 * M.rmin) y = k * y + chartAffine c (c - 12 * M.rmin) 0 :=
    chartAffine_eq _ _
  have hpre : chartAffine c (c - 12 * M.rmin) ⁻¹' {uAiry c s} = {uAiry (c - 12 * M.rmin) s} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    rw [uAiry_eq_chartAffine hc0 hc'0 hs.le]
    constructor
    · intro h'
      have h1 := e y
      have h2 := e (uAiry (c - 12 * M.rmin) s)
      have : k * y = k * uAiry (c - 12 * M.rmin) s := by linarith
      exact mul_left_cancel₀ hk0.ne' this
    · intro h'; rw [h']
  rw [hL, haff, smul_apply, Measure.map_apply (continuous_chartAffine _ _).measurable
    (measurableSet_singleton _), hpre, ← hR, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hk0.le]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_spectral_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_spectral_atom

/-- **`pmix:rigidity`(c), weights in the original chart**: the normalised mass `μ_{ν_j}({u_{c_j}(s_{j,z})})` of the
prescribed site `s_{j,z}` tends to the Hermite-Biehler weight `ω_z`. -/
theorem mix_hb_atom_tendsto (M : MixtureData) (D : ShellHBData) (S : MixHBSequence M D) {z : ℝ}
    (hz : z ∈ D.S) (hzt : z ≠ D.tm) :
    Tendsto (fun j => (spectralMeasureSrc M.toSource (S.c j) (S.meas j).ν
      {uAiry (S.c j) (S.s j z)}).toReal) atTop (𝓝 (hbQuadWeight D z)) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  obtain ⟨N, hN⟩ := eventually_atTop.1 (S.tendsto_c.eventually_ge_atTop M.chargeBound)
  have hN' : ∀ j, N ≤ j → M.chargeBound ≤ S.c j := fun j hj => hN j hj
  let S' := S.rebased hi₀ N hN'
  have h := src_hb_atom_tendsto (M.rebase.commonSource hi₀) D S' hz hzt
  have hk : Tendsto (fun j => S.c (j + N) ^ ((1 : ℝ) / 6) /
      (S.c (j + N) - 12 * M.rmin) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) :=
    (tendsto_sixth_ratio (12 * M.rmin)).comp (S.tendsto_c.comp (tendsto_add_atTop_nat N))
  have hprod := hk.mul h
  rw [one_mul] at hprod
  rw [← tendsto_add_atTop_iff_nat N]
  refine hprod.congr fun j => ?_
  exact (mix_spectral_atom M (hN' (j + N) (by omega)) (S.meas (j + N)).ν
    (S.s_pos (j + N) z hz hzt)).symm

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_hb_atom_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_hb_atom_tendsto

end FormalResearch.ModularBootstrap.Mixtures
