module

public import FormalResearch.ModularBootstrap.Mixtures.MixtureD1Window
public import FormalResearch.ModularBootstrap.Mixtures.SourceNearOptVague
public import FormalResearch.ModularBootstrap.Mixtures.O1
public import FormalResearch.ModularBootstrap.Duality.Primal.VagueFirstNodeMass

/-!
# `pmix:rigidity`(a): vague limit in the original chart and `pmix:D1`

`positive_mixtures.tex`, Theorem PM.12 (`pmix:rigidity`)(a), equation `pmix:D1`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.FixedWeight

/-- Local finiteness of the original-chart spectral measure of a mixed crossing measure above the charge bound. -/
theorem mix_spectral_lf (M : MixtureData) {i₀ : Fin M.s} (hi₀ : M.rebase.r i₀ = 0) {c τ : ℝ}
    (hcb : M.chargeBound ≤ c) (meas : SourceCrossingMeasure M.toSource (c / 12))
    (hτ : 0 < τ) (hgap : meas.ν (Iio τ) = 0) :
    IsLocallyFiniteMeasure (spectralMeasureSrc M.toSource c meas.ν) := by
  have hc'0 := M.rebase_charge_pos hcb
  have hc0 : 0 < c := by
    have := M.rmin_nonneg
    linarith
  set W : ℝ → ℝ := fun t => 1 / (2 * π * M.toSource.cardyV (c / 12) t) with hW
  have hWm : Measurable W :=
    measurable_const.div (measurable_const.mul (M.toSource.continuous_cardyV (c / 12)).measurable)
  have hR : spectralMeasureSrc M.rebase.toSource (c - 12 * M.rmin) meas.ν =
      wpush (uAiry (c - 12 * M.rmin)) (jAiry (c - 12 * M.rmin)) W (meas.ν.restrict (Ioi 0)) := by
    rw [spectralMeasureSrc_eq_wpush]
    congr 2
    funext t
    rw [M.rebase_charge, M.rebase_cardyV]
  have hlf : IsLocallyFiniteMeasure
      (wpush (uAiry (c - 12 * M.rmin)) (jAiry (c - 12 * M.rmin)) W (meas.ν.restrict (Ioi 0))) := by
    rw [← hR]
    exact isLocallyFiniteMeasure_spectralMeasureSrc (M.rebase.commonSource hi₀)
      hc'0 (M.rebase_charge_ge hi₀ hcb) (M.crossingRebaseAt meas) hτ hgap
  rw [spectralMeasureSrc_eq_wpush]
  exact isLocallyFiniteMeasure_wpush_of_rebase hc0 hc'0 W hWm _ (restrict_Ioi_Iic_null _)

/-- `T_mix(c) - T_*(c)` is `o(c^{1/3})` (indeed bounded) along any sequence `c_n → ∞`. -/
lemma mix_T_V_sub_TStar_littleO (M : MixtureData) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    Tendsto (fun n => (M.toSource.T_V (c n) - TStar (c n)) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
  obtain ⟨c₁, Dm, Dp, hDm, hDp, h⟩ := M.pmix_o1_mixture
  have hc3 : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have h0 : Tendsto (fun n => (Dm + Dp) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc3
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hc.eventually_ge_atTop c₁, hc.eventually_gt_atTop 0] with n hn hn0
  obtain ⟨h1, h2, h3⟩ := h hn
  have hp := Real.rpow_pos_of_pos hn0 ((1 : ℝ) / 3)
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [abs_le]
  constructor <;> linarith

/-- The gap `T_*(c_n) - η_n` is eventually positive for `η_n = o(c_n^{1/3})`. -/
lemma mix_gap_pos {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < TStar (c n) - η n := by
  have hξ := xiStar_pos
  have hxiBar : 0 < xiBar := by unfold xiBar; positivity
  have hβ := betaTip_pos
  have hAopt : 0 ≤ Aopt := by unfold Aopt cStar; positivity
  have h2 : Tendsto (fun n => xiBar * (c n) ^ ((2 : ℝ) / 3)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc).const_mul_atTop hxiBar
  filter_upwards [hη.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)),
    h2.eventually_gt_atTop 1, hc.eventually_gt_atTop 0] with n h1 h2 h0
  have hp := Real.rpow_pos_of_pos h0 ((1 : ℝ) / 3)
  have hcp : c n = (c n) ^ ((1 : ℝ) / 3) * (c n) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add h0]; norm_num
  rw [div_lt_one hp] at h1
  unfold TStar
  have : (c n) ^ ((1 : ℝ) / 3) * 1 < (c n) ^ ((1 : ℝ) / 3) * (xiBar * (c n) ^ ((2 : ℝ) / 3)) :=
    mul_lt_mul_of_pos_left h2 hp
  have h3 : xiBar * c n = (c n) ^ ((1 : ℝ) / 3) * (xiBar * (c n) ^ ((2 : ℝ) / 3)) := by
    conv_lhs => rw [hcp]
    ring
  have h4 : 0 ≤ Aopt * (c n) ^ ((1 : ℝ) / 3) := by positivity
  linarith

/-- **`pmix:rigidity`(a), vague limit in the original chart, positive finite mixtures.**  For charges `c_n → ∞`
and mixed crossing measures `ν_n` of `M` (at `c_n / 12`) carried by `[T_*(c_n) - η_n, ∞)`,
`η_n = o(c_n^{1/3})` (the paper's gap `τ_j ≥ T_*(n_j) - o(n_j^{1/3})`), the Cardy-normalised window measures
`μ_{ν_n} = (u_{c_n})_* ((2π V_mix J_{c_n})^{-1} ν_n|_{(0,∞)})` converge vaguely to `airyMeasure`
`= Σ_k δ_{a_k}/Ai'(a_k)²`, along the full sequence.  Proof: `mixture_near_opt_isVagueLimit` for the rebased
mixture on a tail, `mix_spectral_vague_iff`, and `T_mix - T_* = O(1)` (`pmix_o1_mixture`). -/
theorem mix_near_opt_isVagueLimit_orig (M : MixtureData) {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0)) {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12),
      ν n = meas.ν ∧ meas.ν (Ici (TStar (c n) - η n))ᶜ = 0) :
    IsVagueLimit atTop (fun n => spectralMeasureSrc M.toSource (c n) (ν n)) airyMeasure := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  have hξ := xiStar_pos
  have hxiBar : 0 < xiBar := by unfold xiBar; positivity
  have hβ := betaTip_pos
  have hAopt : 0 ≤ Aopt := by unfold Aopt cStar; positivity
  have hpos := mix_gap_pos hc hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hν.and ((hc.eventually_ge_atTop M.chargeBound).and hpos))
  have hex : ∀ j, ∃ meas : SourceCrossingMeasure M.toSource (c (j + N) / 12),
      ν (j + N) = meas.ν ∧ meas.ν (Ici (TStar (c (j + N)) - η (j + N)))ᶜ = 0 := fun j =>
    (hN (j + N) (by omega)).1
  choose meas hmeas hgap using hex
  have hcN : Tendsto (fun j => c (j + N)) atTop atTop := hc.comp (tendsto_add_atTop_nat N)
  set η' : ℕ → ℝ := fun j => η (j + N) + (M.toSource.T_V (c (j + N)) - TStar (c (j + N))) with hη'
  have hη'o : Tendsto (fun j => η' j / (c (j + N)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    have h1 := hη.comp (tendsto_add_atTop_nat N)
    have h2 := (mix_T_V_sub_TStar_littleO M hc).comp (tendsto_add_atTop_nat N)
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr fun j => ?_
    simp only [Function.comp_apply, hη']
    ring
  have hrebased := mixture_near_opt_isVagueLimit M (c := fun j => c (j + N)) (η := η') hcN hη'o
    (ν_seq := fun j => (meas j).ν)
    (Filter.Eventually.of_forall fun j => ⟨meas j, rfl, by
      have e : M.toSource.T_V (c (j + N)) - η' j = TStar (c (j + N)) - η (j + N) := by
        simp only [hη']; ring
      rw [e]; exact hgap j⟩)
  have h2 := (mix_spectral_vague_iff M hi₀ (c := fun j => c (j + N))
    (τ := fun j => TStar (c (j + N)) - η (j + N)) hcN (fun j => (hN (j + N) (by omega)).2.1) meas
    (fun j => (hN (j + N) (by omega)).2.2)
    (fun j => by
      have := hgap j
      rwa [Set.compl_Ici] at this) airyMeasure).2 hrebased
  intro g hg hcs
  have h3 := h2 g hg hcs
  rw [← tendsto_add_atTop_iff_nat N]
  refine h3.congr fun j => ?_
  simp only [hmeas j]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_near_opt_isVagueLimit_orig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_near_opt_isVagueLimit_orig

/-- Local finiteness of the original-chart spectral measures along a tail of the sequence. -/
theorem mix_near_opt_tail_lf (M : MixtureData) {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0)) {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12),
      ν n = meas.ν ∧ meas.ν (Ici (TStar (c n) - η n))ᶜ = 0) :
    ∃ N : ℕ, ∀ n, N ≤ n → IsLocallyFiniteMeasure (spectralMeasureSrc M.toSource (c n) (ν n)) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hν.and ((hc.eventually_ge_atTop M.chargeBound).and (mix_gap_pos hc hη)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨meas, hm, hg⟩, hcb, hτ⟩ := hN n hn
  rw [hm]
  exact mix_spectral_lf M hi₀ hcb meas hτ (by rwa [Set.compl_Ici] at hg)

/-- **`pmix:rigidity`(a), first-node window masses in the original chart**: for `0 < r < |a_1 - a_2|` the
normalised masses of the open and closed windows `|u - a_1| < r`, `≤ r` tend to `Ai'(a_1)^{-2}`. -/
theorem mix_near_opt_first_node_mass_orig (M : MixtureData) {c η : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0)) {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12),
      ν n = meas.ν ∧ meas.ν (Ici (TStar (c n) - η n))ᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|) :
    Tendsto (fun n => (spectralMeasureSrc M.toSource (c n) (ν n)
        (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) ∧
    Tendsto (fun n => (spectralMeasureSrc M.toSource (c n) (ν n)
        (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) := by
  obtain ⟨N, hN⟩ := mix_near_opt_tail_lf M hc hη hν
  have hv := mix_near_opt_isVagueLimit_orig M hc hη hν
  have hv' : IsVagueLimit atTop (fun j => spectralMeasureSrc M.toSource (c (j + N)) (ν (j + N)))
      airyMeasure := fun g hg hcs => (hv g hg hcs).comp (tendsto_add_atTop_nat N)
  have : ∀ j, IsLocallyFiniteMeasure (spectralMeasureSrc M.toSource (c (j + N)) (ν (j + N))) :=
    fun j => hN (j + N) (by omega)
  obtain ⟨h1, h2⟩ := vague_first_node_mass_of_lt hv' hr hr_sep
  exact ⟨(tendsto_add_atTop_iff_nat (f := fun n => (spectralMeasureSrc M.toSource (c n) (ν n)
      (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal) N).1 h1,
    (tendsto_add_atTop_iff_nat (f := fun n => (spectralMeasureSrc M.toSource (c n) (ν n)
      (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal) N).1 h2⟩

/-- Window-mass sandwich: if `u_c⁻¹ B ⊆ (0, ∞)` and `lo ≤ 2π V J ≤ hi` on `u_c⁻¹ B`, then
`ν(u_c⁻¹ B) / hi ≤ μ_ν(B) ≤ ν(u_c⁻¹ B) / lo`. -/
theorem spectralMeasureSrc_window_bounds (src : ShiftSource) (c : ℝ) (ν : Measure ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) (hS : uAiry c ⁻¹' B ⊆ Ioi 0) {lo hi : ℝ} (hlo : 0 < lo)
    (h : ∀ t ∈ uAiry c ⁻¹' B,
      lo ≤ 2 * π * src.cardyV (c / 12) t * jAiry c t ∧ 2 * π * src.cardyV (c / 12) t * jAiry c t ≤ hi) :
    ENNReal.ofReal (1 / hi) * ν (uAiry c ⁻¹' B) ≤ spectralMeasureSrc src c ν B ∧
      spectralMeasureSrc src c ν B ≤ ENNReal.ofReal (1 / lo) * ν (uAiry c ⁻¹' B) := by
  have hSm : MeasurableSet (uAiry c ⁻¹' B) := (continuous_uAiry c).measurable hB
  unfold spectralMeasureSrc
  rw [Measure.map_apply (continuous_uAiry c).measurable hB, withDensity_apply _ hSm,
    Measure.restrict_restrict hSm, inter_eq_left.2 hS]
  constructor
  · calc ENNReal.ofReal (1 / hi) * ν (uAiry c ⁻¹' B)
        = ∫⁻ t in uAiry c ⁻¹' B, ENNReal.ofReal (1 / hi) ∂ν := (setLIntegral_const _ _).symm
      _ ≤ _ := by
        refine setLIntegral_mono' hSm fun t ht => ?_
        obtain ⟨h1, h2⟩ := h t ht
        unfold spectralDensitySrc spectralWeightSrc
        exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by linarith) h2)
  · calc _ ≤ ∫⁻ t in uAiry c ⁻¹' B, ENNReal.ofReal (1 / lo) ∂ν := by
          refine setLIntegral_mono' hSm fun t ht => ?_
          obtain ⟨h1, h2⟩ := h t ht
          unfold spectralDensitySrc spectralWeightSrc
          exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hlo h1)
      _ = ENNReal.ofReal (1 / lo) * ν (uAiry c ⁻¹' B) := setLIntegral_const _ _

/-- **`pmix:rigidity`(a), `pmix:D1`: log first-cluster raw degeneracy, positive finite mixtures** (original
chart).  Let `M` be a positive finite mixture.  There is `K ≥ 0` (depending only on `M`) such that for every
`0 < r < |a_1 - a_2|`, every sequence of charges `c_n → ∞` and every sequence of mixed crossing measures `ν_n`
of `M` at `c_n / 12` carried by `[T_*(c_n) - η_n, ∞)` with `η_n = o(c_n^{1/3})` (the paper's gap
`τ_j ≥ T_*(n_j) - o(n_j^{1/3})`), for all large `n` the first-cluster raw degeneracy
`D_1(r) = ν_n({t : |u_{c_n}(t) - a_1| < r})` is positive and finite and
`|log D_1(r) - ((2/3) arsinh(1) c_n + (2π|a_1|/(3β)) c_n^{1/3})| ≤ C r c_n^{1/3} + (1/6) log c_n + K`,
`C = 2(π/ξ_* + 1) c_*` (a constant independent of `r`, of the sequence and of `M`).  This is the paper's
`O(r n^{1/3} + log n)` with explicit constants.  Scope: the error is not refined to `o(n^{1/3})` along a
shrinking window `r_j ↓ 0` (the `r`-dependence of the threshold `n ≥ n_0(r)` is not made explicit). -/
theorem pmix_D1 (M : MixtureData) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r < |airyZero 1 - airyZero 2| →
      ∀ {c η : ℕ → ℝ}, Tendsto c atTop atTop →
      Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
      ∀ {ν : ℕ → Measure ℝ},
      (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure M.toSource (c n / 12),
        ν n = meas.ν ∧ meas.ν (Ici (TStar (c n) - η n))ᶜ = 0) →
      ∀ᶠ n in atTop,
        0 < (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal ∧
        |Real.log (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal - d1Main (c n)| ≤
          2 * (Real.pi / xiStar + 1) * cStar * r * (c n) ^ ((1 : ℝ) / 3) +
            (1 / 6 : ℝ) * Real.log (c n) + K := by
  obtain ⟨Kw, hKw0, hKw⟩ := mix_log_cardyV_mul_jAiry_window M
  have hw₀ : 0 < airyNodeWeight 0 := airyNodeWeight_pos 0
  set w₀ := airyNodeWeight 0 with hw₀def
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨Kw + |Real.log w₀| + Real.log 2, by positivity, fun r hr hsep c η hc hη ν hν => ?_⟩
  obtain ⟨hmo, hmc⟩ := mix_near_opt_first_node_mass_orig M hc hη hν hr hsep
  have eo : ∀ᶠ n in atTop, w₀ / 2 < (spectralMeasureSrc M.toSource (c n) (ν n)
      (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal :=
    hmo.eventually (lt_mem_nhds (by linarith))
  have ec1 : ∀ᶠ n in atTop, w₀ / 2 < (spectralMeasureSrc M.toSource (c n) (ν n)
      (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal :=
    hmc.eventually (lt_mem_nhds (by linarith))
  have ec2 : ∀ᶠ n in atTop, (spectralMeasureSrc M.toSource (c n) (ν n)
      (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal < 2 * w₀ :=
    hmc.eventually (gt_mem_nhds (by linarith))
  have ew := hc.eventually (hKw r hr)
  filter_upwards [eo, ec1, ec2, ew, hc.eventually_ge_atTop 1] with n ho hc1 hc2 hw hn1
  set cc := c n with hcc
  set μ := spectralMeasureSrc M.toSource cc (ν n) with hμ
  set E : ℝ := 2 * (Real.pi / xiStar + 1) * cStar * r * cc ^ ((1 : ℝ) / 3) + Kw with hE
  set X : ℝ := d1Main cc - (1 / 6 : ℝ) * Real.log cc with hX
  have hcpos : 0 < cc := by linarith
  have hlogc : 0 ≤ Real.log cc := Real.log_nonneg hn1
  set Plo := Real.exp (X - E) with hPlo
  set Phi := Real.exp (X + E) with hPhi
  have hPlo0 : 0 < Plo := Real.exp_pos _
  have hPhi0 : 0 < Phi := Real.exp_pos _
  -- pointwise bounds on the closed window
  have hbd : ∀ t, |uAiry cc t - airyZero 1| ≤ r →
      0 < t ∧ Plo ≤ 2 * Real.pi * M.toSource.cardyV (cc / 12) t * jAiry cc t ∧
        2 * Real.pi * M.toSource.cardyV (cc / 12) t * jAiry cc t ≤ Phi := by
    intro t ht
    obtain ⟨htp, hP, hl⟩ := hw t ht
    have hlb := abs_le.1 hl
    refine ⟨htp, ?_, ?_⟩
    · calc Plo = Real.exp (X - E) := rfl
        _ ≤ Real.exp (Real.log (2 * Real.pi * M.toSource.cardyV (cc / 12) t * jAiry cc t)) :=
          Real.exp_le_exp.2 (by linarith)
        _ = _ := Real.exp_log hP
    · calc _ = Real.exp (Real.log (2 * Real.pi * M.toSource.cardyV (cc / 12) t * jAiry cc t)) :=
          (Real.exp_log hP).symm
        _ ≤ Real.exp (X + E) := Real.exp_le_exp.2 (by linarith)
  have hsubc : uAiry cc ⁻¹' Icc (airyZero 1 - r) (airyZero 1 + r) ⊆ Ioi 0 := fun t ht =>
    (hbd t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1
  have hsubo : uAiry cc ⁻¹' Ioo (airyZero 1 - r) (airyZero 1 + r) ⊆ Ioi 0 := fun t ht =>
    (hbd t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1
  have hc_b := spectralMeasureSrc_window_bounds M.toSource cc (ν n) measurableSet_Icc hsubc hPlo0
    (fun t ht => ⟨(hbd t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.1,
      (hbd t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.2⟩)
  have ho_b := spectralMeasureSrc_window_bounds M.toSource cc (ν n) measurableSet_Ioo hsubo hPlo0
    (fun t ht => ⟨(hbd t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.1,
      (hbd t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.2⟩)
  set Sc := uAiry cc ⁻¹' Icc (airyZero 1 - r) (airyZero 1 + r) with hSc
  set So := uAiry cc ⁻¹' Ioo (airyZero 1 - r) (airyZero 1 + r) with hSo
  have hoc : So ⊆ Sc := preimage_mono Ioo_subset_Icc_self
  have hset : {t : ℝ | |uAiry cc t - airyZero 1| < r} = So := by
    ext t
    simp only [Set.mem_ofPred_eq, hSo, mem_preimage, mem_Ioo, abs_lt]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hset]
  -- finiteness
  have hμc_ne : μ (Icc (airyZero 1 - r) (airyZero 1 + r)) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hc1
    linarith
  have hμo_ne : μ (Ioo (airyZero 1 - r) (airyZero 1 + r)) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at ho
    linarith
  have hpos1 : ENNReal.ofReal (1 / Phi) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hSc_ne : ν n Sc ≠ ⊤ := by
    intro h
    have := hc_b.1
    rw [h, ENNReal.mul_top hpos1] at this
    exact hμc_ne (top_le_iff.1 this)
  have hSo_ne : ν n So ≠ ⊤ := ne_top_of_le_ne_top hSc_ne (measure_mono hoc)
  -- real inequalities
  have h1 : (1 / Phi) * (ν n Sc).toReal ≤ (μ (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal := by
    have := ENNReal.toReal_mono hμc_ne hc_b.1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have h2 : (μ (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal ≤ (1 / Plo) * (ν n So).toReal := by
    have hne : ENNReal.ofReal (1 / Plo) * ν n So ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSo_ne
    have := ENNReal.toReal_mono hne ho_b.2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have h3 : (ν n So).toReal ≤ (ν n Sc).toReal := ENNReal.toReal_mono hSc_ne (measure_mono hoc)
  set D := (ν n So).toReal with hD
  set Dc := (ν n Sc).toReal with hDc
  set mo := (μ (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal with hmo'
  set mc := (μ (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal with hmc'
  have hD1 : Plo * mo ≤ D := by
    rw [one_div_mul_eq_div] at h2
    have := (le_div_iff₀ hPlo0).1 h2
    linarith
  have hD2 : D ≤ Phi * mc := by
    have : Dc ≤ Phi * mc := by
      have := mul_le_mul_of_nonneg_left h1 hPhi0.le
      rwa [← mul_assoc, mul_one_div_cancel hPhi0.ne', one_mul] at this
    linarith
  have hmo0 : 0 < mo := by linarith
  have hmc0 : 0 < mc := by linarith
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD1
  refine ⟨hDpos, ?_⟩
  have hlo : X - E + Real.log (w₀ / 2) ≤ Real.log D := by
    calc X - E + Real.log (w₀ / 2) ≤ X - E + Real.log mo := by
          have := Real.log_le_log (by positivity) ho.le
          linarith
      _ = Real.log (Plo * mo) := by rw [Real.log_mul hPlo0.ne' hmo0.ne', hPlo, Real.log_exp]
      _ ≤ Real.log D := Real.log_le_log (by positivity) hD1
  have hhi : Real.log D ≤ X + E + Real.log (2 * w₀) := by
    calc Real.log D ≤ Real.log (Phi * mc) := Real.log_le_log hDpos hD2
      _ = X + E + Real.log mc := by rw [Real.log_mul hPhi0.ne' hmc0.ne', hPhi, Real.log_exp]
      _ ≤ X + E + Real.log (2 * w₀) := by
          have := Real.log_le_log hmc0 hc2.le
          linarith
  have e1 : Real.log (w₀ / 2) = Real.log w₀ - Real.log 2 := Real.log_div hw₀.ne' (by norm_num)
  have e2 : Real.log (2 * w₀) = Real.log 2 + Real.log w₀ := Real.log_mul (by norm_num) hw₀.ne'
  have a1 := neg_abs_le (Real.log w₀)
  have a2 := le_abs_self (Real.log w₀)
  rw [abs_le]
  have hXdef : X = d1Main cc - (1 / 6 : ℝ) * Real.log cc := rfl
  constructor <;> linarith

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.mix_near_opt_first_node_mass_orig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mix_near_opt_first_node_mass_orig

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.spectralMeasureSrc_window_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spectralMeasureSrc_window_bounds

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_D1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_D1

end FormalResearch.ModularBootstrap.Mixtures
