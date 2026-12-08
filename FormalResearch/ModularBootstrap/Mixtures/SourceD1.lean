module

public import FormalResearch.ModularBootstrap.Mixtures.MixtureD1
public import FormalResearch.ModularBootstrap.Mixtures.SourceO1Lower
public import FormalResearch.ModularBootstrap.Mixtures.FloorSufficiency
public import FormalResearch.ModularBootstrap.Mixtures.Duality
public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidity

/-!
# `pmix:rigidity` (a) and `pmix:D1` for `CommonSource` and `pmix:dominated`

Source: `CFT/modular_bootstrap/paper/positive_mixtures.tex`, Theorem PM.12 (`pmix:rigidity`) (a),
equation `pmix:D1` (line 555), and Corollary PM-S (`pmix:dominated`) (c) (line 686).

Completes the common-source and `pmix:dominated` canonical-level (`m_0 = 1`) spectral rigidity
package at the paper's exact gap hypothesis `τ_j ≥ T_*(c_j) - o(c_j^{1/3})` (with `n' = n`,
`A_orig = A`):

1. `src_near_opt_gap_and_vague`: along any sequence `c_j → ∞` of crossing measures `ν_j` of
   `C : CommonSource` carried by `[τ_j, ∞)` with `τ_j ≥ T_*(c_j) - η_j`, `η_j = o(c_j^{1/3})`,
   one has `τ_j ≤ T_V(c_j)` eventually, `(τ_j - T_*(c_j)) / c_j^{1/3} → 0`
   (`τ_j = T_*(c_j) + o(c_j^{1/3})`), `u_{c_j}(τ_j) → a_1`, vague convergence `μ_{ν_j} → μ_A`, and
   first-node spectral window mass `→ Ai'(a_1)^{-2}`.
2. `src_log_cardyV_mul_jAiry_window`: uniform log-asymptotic of `2π V_s(c/12, t) J_c(t)` on bounded
   Airy windows `|u_c(t) - a_1| ≤ r`.
3. `src_D1` and `pmix_dominated_D1`: `pmix:D1` for every `CommonSource` and every Laplace-positive
   signed shift source of `pmix:dominated`:
   `|log D_1(r) - ((2/3) arsinh(1) c_n + (2π|a_1|/(3β)) c_n^{1/3})|
      ≤ 2(π/ξ_* + 1) c_* r c_n^{1/3} + (1/6) log c_n + K`.
   As in `MixtureD1.pmix_D1`, the shrinking-window refinement `o(c_n^{1/3})` along `r_n ↓ 0` is not
   formalised.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.Special FormalResearch.SignUncertainty FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Upper.Rigidity
  FormalResearch.ModularBootstrap.Upper.Assembly
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.Duality

/-- `T_V(c) - T_*(c)` is `o(c^{1/3})` (indeed `O(1)`) along `c_n → ∞` for any `CommonSource`. -/
lemma src_T_V_sub_TStar_littleO (C : CommonSource) {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    Tendsto (fun n => (C.src.T_V (c n) - TStar (c n)) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
  obtain ⟨c₁, Dm, Dp, hDm, hDp, _, ho1⟩ := pmix_o1_common C
  have hc3 : Tendsto (fun n => (c n) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have h0 : Tendsto (fun n => (Dm + Dp) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc3
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hc.eventually_ge_atTop c₁, hc.eventually_gt_atTop 0] with n hn hn0
  obtain ⟨h1, h2, h3, -⟩ := ho1 hn
  have hp := Real.rpow_pos_of_pos hn0 ((1 : ℝ) / 3)
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [abs_le]
  constructor <;> linarith

/-- **`pmix:rigidity` (a), near-optimal gap asymptotic and vague convergence for `CommonSource`**:
along any sequence `c_j → ∞` of crossing measures `ν_j` at gaps `τ_j ≥ T_*(c_j) - η_j` with
`η_j = o(c_j^{1/3})`, `τ_j ≤ T_V(c_j)` eventually, `τ_j = T_*(c_j) + o(c_j^{1/3})`,
`u_{c_j}(τ_j) → a_1`, and `μ_{ν_j} → μ_A` vaguely. -/
theorem src_near_opt_gap_and_vague (C : CommonSource) {c τ η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun j => η j / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure C.src (c j / 12),
      ν j = meas.ν ∧ meas.ν (Ici (τ j))ᶜ = 0)
    (hτ_ge : ∀ᶠ j in atTop, TStar (c j) - η j ≤ τ j) :
    (∀ᶠ j in atTop, τ j ≤ C.src.T_V (c j)) ∧
    Tendsto (fun j => (τ j - TStar (c j)) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) ∧
    Tendsto (fun j => uAiry (c j) (τ j)) atTop (𝓝 (airyZero 1)) ∧
    IsVagueLimit atTop (fun j => spectralMeasureSrc C.src (c j) (ν j)) airyMeasure := by
  have hτ_pos : ∀ᶠ j in atTop, 0 < τ j := by
    filter_upwards [mix_gap_pos hc hη, hτ_ge] with j h1 h2; linarith
  have hτ_le : ∀ᶠ j in atTop, τ j ≤ C.src.T_V (c j) := by
    filter_upwards [hν, hτ_pos, hc.eventually_ge_atTop (12 * C.a₀)] with j ⟨meas, _, hsupp⟩ hpos h12
    obtain ⟨B⟩ := pmix_duality_common C h12
    exact B.duality_E_b_empty.2.2.2 ⟨hpos, meas, hsupp⟩
  obtain ⟨c₁, Dm, Dp, _, _, _, ho1⟩ := pmix_o1_common C
  have hc13 : Tendsto (fun j => (c j) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
  have hlo : Tendsto (fun j => -(η j / (c j) ^ ((1 : ℝ) / 3))) atTop (𝓝 0) := by
    simpa using hη.neg
  have hhi : Tendsto (fun j => Dp / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc13
  have hτ_o : Tendsto (fun j => (τ j - TStar (c j)) / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hτ_ge, hc13.eventually_gt_atTop 0] with j hj hp
      rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hp.le
    · filter_upwards [hτ_le, hc.eventually_ge_atTop c₁, hc13.eventually_gt_atTop 0] with j h1 h2 hp
      have h3 := (ho1 h2).2.2.1
      exact div_le_div_of_nonneg_right (by linarith) hp.le
  have hpos_lim : Tendsto (fun j => (τ j - xiBar * c j) / (c j) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 (-cStar * airyZero 1)) := by
    have hA : -cStar * airyZero 1 = Aopt := by
      unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
    rw [hA]
    have hadd := hτ_o.add (tendsto_const_nhds (x := Aopt))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [hc13.eventually_gt_atTop 0] with j hp
    unfold TStar; field_simp [hp.ne']; ring
  have hu : Tendsto (fun j => uAiry (c j) (τ j)) atTop (𝓝 (airyZero 1)) :=
    (tendsto_uAiry_of_position hc hpos_lim).2
  set η' : ℕ → ℝ := fun j => η j + (C.src.T_V (c j) - TStar (c j))
  have hη'o : Tendsto (fun j => η' j / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    have h := hη.add (src_T_V_sub_TStar_littleO C hc)
    rw [add_zero] at h
    exact h.congr fun j => by dsimp [η']; ring
  have hν' : ∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure C.src (c j / 12),
      ν j = meas.ν ∧ meas.ν (Ici (C.src.T_V (c j) - η' j))ᶜ = 0 := by
    filter_upwards [hν, hτ_ge] with j ⟨meas, hm, hsupp⟩ hge
    refine ⟨meas, hm, measure_mono_null (compl_subset_compl.2 (Ici_subset_Ici.2 ?_)) hsupp⟩
    dsimp [η']; linarith
  exact ⟨hτ_le, hτ_o, hu, src_near_opt_isVagueLimit C hc hη'o hν'⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_near_opt_gap_and_vague' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_near_opt_gap_and_vague

/-- **`pmix:rigidity` (a) / `sr:Sigma`, tail `DesignPropertyP` and full `SigmaConclusion` for
arbitrary near-optimal sequences of `CommonSource`** (`τ_j ≥ T_*(c_j) - o(c_j^{1/3})`). -/
theorem src_near_opt_sigma (C : CommonSource) {c τ η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun j => η j / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure C.src (c j / 12),
      ν j = meas.ν ∧ meas.ν (Ici (τ j))ᶜ = 0)
    (hτ_ge : ∀ᶠ j in atTop, TStar (c j) - η j ≤ τ j) :
    ∃ N₀ : ℕ,
      let μ_tail := fun j => spectralMeasureSrc C.src (c (j + N₀)) (ν (j + N₀))
      DesignPropertyP μ_tail (designClass ∪ displacedClassX) ∧ SigmaConclusion μ_tail := by
  have hτ_pos : ∀ᶠ j in atTop, 0 < τ j := by
    filter_upwards [mix_gap_pos hc hη, hτ_ge] with j h1 h2; linarith
  have hc_pos : ∀ᶠ j in atTop, 0 < c j := hc.eventually_gt_atTop 0
  have hc_shift : ∀ᶠ j in atTop, 12 * C.a₀ ≤ c j := hc.eventually_ge_atTop (12 * C.a₀)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hν.and (hc_pos.and (hc_shift.and hτ_pos)))
  refine ⟨N₀, ?_⟩
  intro μ_tail
  have hex : ∀ j, ∃ meas : SourceCrossingMeasure C.src (c (j + N₀) / 12),
      ν (j + N₀) = meas.ν ∧ meas.ν (Ici (τ (j + N₀)))ᶜ = 0 := fun j =>
    (hN₀ (j + N₀) (Nat.le_add_left _ _)).1
  choose meas hmeas hsupp using hex
  let S_tail : SourceCrossingSequence C :=
    { c := fun j => c (j + N₀)
      τ := fun j => τ (j + N₀)
      meas := meas
      tendsto_c := hc.comp (tendsto_add_atTop_nat N₀)
      c_pos := fun j => (hN₀ (j + N₀) (Nat.le_add_left _ _)).2.1
      shift_le := fun j => (hN₀ (j + N₀) (Nat.le_add_left _ _)).2.2.1
      τ_pos := fun j => (hN₀ (j + N₀) (Nat.le_add_left _ _)).2.2.2
      gap := fun j => by have h := hsupp j; rwa [compl_Ici] at h }
  have hgap : GapCondition S_tail.c S_tail.τ := by
    intro δ hδ
    filter_upwards [(tendsto_add_atTop_nat N₀).eventually hτ_ge,
      (tendsto_add_atTop_nat N₀).eventually (hη.eventually (gt_mem_nhds hδ))] with j hj1 hj2
    have hp : 0 < (c (j + N₀)) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (S_tail.c_pos j) _
    have hη_le : η (j + N₀) ≤ δ * (c (j + N₀)) ^ ((1 : ℝ) / 3) := ((div_lt_iff₀ hp).1 hj2).le
    change TStar (c (j + N₀)) - δ * (c (j + N₀)) ^ ((1 : ℝ) / 3) ≤ τ (j + N₀)
    linarith
  have hμ_eq : S_tail.μS = μ_tail := by
    funext j; change spectralMeasureSrc C.src (c (j + N₀)) (meas j).ν = _; rw [← hmeas j]
  have hP := designPropertyP_union (src_designPropertyP C S_tail) (src_displacedPropertyP C S_tail)
  have hSig := src_sigma_crossing C S_tail hgap
  rw [hμ_eq] at hP hSig
  exact ⟨hP, hSig⟩

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_near_opt_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_near_opt_sigma

/-- **`pmix:rigidity` (a), local boundedness of spectral measures** along any near-optimal crossing
sequence (`τ_j ≥ T_*(c_j) - o(c_j^{1/3})`) of `CommonSource`. -/
theorem src_near_opt_locallyBounded (C : CommonSource) {c τ η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun j => η j / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure C.src (c j / 12),
      ν j = meas.ν ∧ meas.ν (Ici (τ j))ᶜ = 0)
    (hτ_ge : ∀ᶠ j in atTop, TStar (c j) - η j ≤ τ j) :
    LocallyBounded (fun j => spectralMeasureSrc C.src (c j) (ν j)) := by
  obtain ⟨N₀, -, hSig⟩ := src_near_opt_sigma C hc hη hν hτ_ge
  intro K hK
  obtain ⟨B, hB⟩ := hSig.1 K hK
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hB
  refine ⟨B, eventually_atTop.2 ⟨M₀ + N₀, fun m hm => ?_⟩⟩
  have h := hM₀ (m - N₀) (by omega)
  have hm_eq : m - N₀ + N₀ = m := by omega
  simpa only [hm_eq] using h

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_near_opt_locallyBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_near_opt_locallyBounded

/-- **`pmix:rigidity` (a) / `sr:Sigma`, no escaping positive pairing mass** along any near-optimal
crossing sequence (`τ_j ≥ T_*(c_j) - o(c_j^{1/3})`) of `CommonSource`. -/
theorem src_near_opt_no_escape (C : CommonSource) {c τ η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun j => η j / (c j) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ j in atTop, ∃ meas : SourceCrossingMeasure C.src (c j / 12),
      ν j = meas.ν ∧ meas.ν (Ici (τ j))ᶜ = 0)
    (hτ_ge : ∀ᶠ j in atTop, TStar (c j) - η j ≤ τ j)
    {D : Window} (T : DesignTest (fun j => spectralMeasureSrc C.src (c j) (ν j)) D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ᶠ j in atTop,
      ∫ u in Iio (-R), T.Ψ j u ∂(spectralMeasureSrc C.src (c j) (ν j)) ≤ ε := by
  obtain ⟨N₀, -, hSig⟩ := src_near_opt_sigma C hc hη hν hτ_ge
  let TS : DesignTest (fun j => spectralMeasureSrc C.src (c (j + N₀)) (ν (j + N₀))) D :=
    { Ψ := fun j => T.Ψ (j + N₀)
      θ := fun j => T.θ (j + N₀)
      continuous := fun j => T.continuous (j + N₀)
      integrable_mu := fun j => T.integrable_mu (j + N₀)
      integrable_vol := fun j => T.integrable_vol (j + N₀)
      crossing := fun j => T.crossing (j + N₀)
      nonneg := fun j => T.nonneg (j + N₀)
      theta_tendsto := T.theta_tendsto.comp (tendsto_add_atTop_nat N₀)
      window_limit := Metric.tendstoLocallyUniformly_iff.2 fun η' hη' x => by
        obtain ⟨t, ht, h⟩ := Metric.tendstoLocallyUniformly_iff.1 T.window_limit η' hη' x
        exact ⟨t, ht, (tendsto_add_atTop_nat N₀).eventually h⟩
      limsup_le := fun δ hδ => (tendsto_add_atTop_nat N₀).eventually (T.limsup_le δ hδ) }
  obtain ⟨R₀, hR₀⟩ := hSig.2.2.2.2 D TS ε hε
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hR₀ R hR)
  refine eventually_atTop.2 ⟨M₀ + N₀, fun m hm => ?_⟩
  have h := hM₀ (m - N₀) (by omega)
  have hm_eq : m - N₀ + N₀ = m := by omega
  dsimp only [TS] at h
  rwa [hm_eq] at h

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_near_opt_no_escape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_near_opt_no_escape

/-- First-node open and closed Airy-window spectral masses under `τ_j ≥ T_*(c_j) - η_j`,
`η_j = o(c_j^{1/3})`. -/
theorem src_near_opt_first_node_mass_TStar (C : CommonSource) {c η : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hη : Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0))
    {ν : ℕ → Measure ℝ}
    (hν : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12),
      ν n = meas.ν ∧ meas.ν (Ici (TStar (c n) - η n))ᶜ = 0)
    {r : ℝ} (hr : 0 < r) (hr_sep : r < |airyZero 1 - airyZero 2|) :
    Tendsto (fun n => (spectralMeasureSrc C.src (c n) (ν n)
        (Ioo (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) ∧
    Tendsto (fun n => (spectralMeasureSrc C.src (c n) (ν n)
        (Icc (airyZero 1 - r) (airyZero 1 + r))).toReal) atTop (𝓝 (airyNodeWeight 0)) := by
  set η' : ℕ → ℝ := fun n => η n + (C.src.T_V (c n) - TStar (c n))
  have hη'o : Tendsto (fun n => η' n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
    have h := hη.add (src_T_V_sub_TStar_littleO C hc)
    rw [add_zero] at h
    exact h.congr fun n => by dsimp [η']; ring
  have hν' : ∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12),
      ν n = meas.ν ∧ meas.ν (Ici (C.src.T_V (c n) - η' n))ᶜ = 0 := by
    filter_upwards [hν] with n ⟨meas, hm, hsupp⟩
    have e : C.src.T_V (c n) - η' n = TStar (c n) - η n := by dsimp [η']; ring
    rw [e]; exact ⟨meas, hm, hsupp⟩
  exact src_near_opt_first_node_mass C hc hη'o hν' hr hr_sep

/-- **`pmix:rigidity` (a), window asymptotics of `2π V_s J_c` (log form)** for any
`CommonSource`. -/
theorem src_log_cardyV_mul_jAiry_window (C : CommonSource) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r →
      ∀ᶠ c : ℝ in atTop, ∀ t : ℝ, |uAiry c t - airyZero 1| ≤ r →
        0 < t ∧ 0 < 2 * Real.pi * C.src.cardyV (c / 12) t * jAiry c t ∧
          |Real.log (2 * Real.pi * C.src.cardyV (c / 12) t * jAiry c t) -
            (d1Main c - (1 / 6 : ℝ) * Real.log c)| ≤
          2 * (Real.pi / xiStar + 1) * cStar * r * c ^ ((1 : ℝ) / 3) + K := by
  have hξ := xiStar_pos
  have hβ := betaTip_pos
  set amp : ℝ := 2 * Real.sqrt xiStar * (2 * xiStar) ^ (C.src.w - 1) * C.src.ampl xiStar /
    (Real.sqrt 3 * betaTip) with hamp
  have hamp0 : 0 < amp := by
    have := C.ampl_pos xiStar_pos
    rw [hamp]; positivity
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨2 * Real.log 2 + |Real.log amp|, by positivity, fun r hr => ?_⟩
  have e4 : ∀ᶠ c : ℝ in atTop, |uAiry c (TStar c) - airyZero 1| < 1 := by
    have h0 : Tendsto (fun c : ℝ => uAiry c (TStar c)) atTop (𝓝 (airyZero 1)) := by
      simpa using tendsto_uAiry_shift 0
    filter_upwards [h0.eventually (Metric.ball_mem_nhds (airyZero 1) one_pos)] with c hc
    simpa [Real.dist_eq] using hc
  obtain ⟨c₀, hc₀, hW⟩ := src_cardyV_mul_jAiry_window_ratio C (M := |airyZero 1| + r + 1)
    (1 / 2) (by norm_num)
  have e6 : ∀ᶠ c : ℝ in atTop, 1 / 2 ≤
      (2 * Real.pi * C.src.cardyV (c / 12) (TStar c) * jAiry c (TStar c)) /
        (amp * (c ^ (-(1 / 6 : ℝ)) * Real.exp (d1Main c))) ∧
      (2 * Real.pi * C.src.cardyV (c / 12) (TStar c) * jAiry c (TStar c)) /
        (amp * (c ^ (-(1 / 6 : ℝ)) * Real.exp (d1Main c))) ≤ 3 / 2 :=
    (src_airy_ref_tendsto C).eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [eventually_ge_atTop (max 1 (max (12 * C.a₀) c₀)), eventually_window_pos r,
    eventually_window_bracket hr, e4, e6] with c hc_all hpos hbr hu0_lt href t ht
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc_all
  have hc12 : 12 * C.a₀ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc_all
  have hcc0 : c₀ ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc_all
  have hcpos : 0 < c := by linarith
  have htpos := hpos t ht
  have hAopt : 0 ≤ Aopt := by unfold Aopt cStar; positivity
  have hxiBar : 0 < xiBar := by unfold xiBar; positivity
  have hT0 : 0 < TStar c := by unfold TStar; positivity
  have hu_t : |uAiry c t| ≤ |airyZero 1| + r + 1 := by
    have := abs_sub_abs_le_abs_sub (uAiry c t) (airyZero 1); linarith [abs_le.1 ht]
  have hu_0 : |uAiry c (TStar c)| ≤ |airyZero 1| + r + 1 := by
    have := abs_sub_abs_le_abs_sub (uAiry c (TStar c)) (airyZero 1); linarith
  obtain ⟨-, -, h3, h4, h5⟩ := hW hcc0 htpos hT0 hu_t hu_0
  have hVpos : ∀ s, 0 < s → 0 < C.src.cardyV (c / 12) s := fun s hs =>
    (C.at_ (by linarith : C.a₀ ≤ c / 12)).pos_V hs
  set a := C.src.cardyV (c / 12) t * jAiry c t with ha
  set b := C.src.cardyV (c / 12) (TStar c) * jAiry c (TStar c) with hb
  have ha0 : 0 < a := mul_pos (hVpos t htpos) (jAiry_pos_of hcpos htpos)
  have hb0 : 0 < b := mul_pos (hVpos _ hT0) (jAiry_pos_of hcpos hT0)
  set g := c * (2 * Real.pi / 3) * (√(3 * t / c) - √(3 * TStar c / c))
  set q := Real.pi / min √(3 * t / c) √(3 * TStar c / c)
  have hy3 : |Real.log (a / b * Real.exp (-g))| ≤ Real.log 2 := by
    have := abs_le.1 h3; exact abs_log_le_log_two (by linarith) (by linarith)
  have hy3' : Real.log (a / b * Real.exp (-g)) = Real.log a - Real.log b - g := by
    rw [Real.log_mul (div_pos ha0 hb0).ne' (Real.exp_pos _).ne', Real.log_div ha0.ne' hb0.ne',
      Real.log_exp]; ring
  set Y0 := 2 * Real.pi * C.src.cardyV (c / 12) (TStar c) * jAiry c (TStar c) with hY0
  have hY0b : Y0 = 2 * Real.pi * b := by rw [hY0, hb]; ring
  have hY00 : 0 < Y0 := by rw [hY0b]; positivity
  have hden0 : 0 < amp * (c ^ (-(1 / 6 : ℝ)) * Real.exp (d1Main c)) :=
    mul_pos hamp0 (mul_pos (Real.rpow_pos_of_pos hcpos _) (Real.exp_pos _))
  have hr0 : |Real.log (Y0 / (amp * (c ^ (-(1 / 6 : ℝ)) * Real.exp (d1Main c))))| ≤ Real.log 2 :=
    abs_log_le_log_two href.1 (by linarith [href.2])
  have hr0' : Real.log (Y0 / (amp * (c ^ (-(1 / 6 : ℝ)) * Real.exp (d1Main c)))) =
      Real.log Y0 - (Real.log amp - (1 / 6 : ℝ) * Real.log c + d1Main c) := by
    rw [Real.log_div hY00.ne' hden0.ne', Real.log_mul hamp0.ne'
      (mul_pos (Real.rpow_pos_of_pos hcpos _) (Real.exp_pos _)).ne',
      Real.log_mul (Real.rpow_pos_of_pos hcpos _).ne' (Real.exp_pos _).ne', Real.log_rpow hcpos,
      Real.log_exp]; ring
  have hYt : 2 * Real.pi * C.src.cardyV (c / 12) t * jAiry c t = 2 * Real.pi * a := by
    rw [ha]; ring
  have hlogY : Real.log (2 * Real.pi * a) = Real.log (2 * Real.pi) + Real.log a :=
    Real.log_mul (by positivity) ha0.ne'
  have hlogY0 : Real.log Y0 = Real.log (2 * Real.pi) + Real.log b := by
    rw [hY0b, Real.log_mul (by positivity) hb0.ne']
  have hZ : 0 ≤ cStar * r * c ^ ((1 : ℝ) / 3) := by
    have := Real.rpow_pos_of_pos hcpos ((1 : ℝ) / 3); unfold cStar; positivity
  have hgb : |g| ≤ 2 * (Real.pi / xiStar + 1) * cStar * r * c ^ ((1 : ℝ) / 3) := by
    have hq' : q ≤ Real.pi / xiStar + 1 := by linarith [(abs_le.1 h5).2]
    calc |g| ≤ q * |t - TStar c| := h4
      _ ≤ (Real.pi / xiStar + 1) * |t - TStar c| :=
          mul_le_mul_of_nonneg_right hq' (abs_nonneg _)
      _ ≤ (Real.pi / xiStar + 1) * (2 * cStar * r * c ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (hbr t ht) (by positivity)
      _ = 2 * (Real.pi / xiStar + 1) * cStar * r * c ^ ((1 : ℝ) / 3) := by ring
  refine ⟨htpos, by rw [hYt]; positivity, ?_⟩
  rw [hYt, hlogY]
  have hg2 := abs_le.1 hgb
  have hy2 := abs_le.1 hy3
  have hr2 := abs_le.1 hr0
  have hamp2 := neg_abs_le (Real.log amp)
  have hamp3 := le_abs_self (Real.log amp)
  rw [abs_le]
  constructor <;> linarith only [hg2.1, hg2.2, hy2.1, hy2.2, hr2.1, hr2.2, hy3', hr0',
    hlogY0, hamp2, hamp3, hl2]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_log_cardyV_mul_jAiry_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_log_cardyV_mul_jAiry_window

/-- **`pmix:rigidity` (a), `pmix:D1`: log first-cluster raw degeneracy for `CommonSource`**
(`positive_mixtures.tex` line 555).  There exists `K ≥ 0` (depending only on `C`) such that for
every `0 < r < |a_1 - a_2|`, `c_n → ∞`, and crossing measures `ν_n` of `C` carried by
`[T_*(c_n) - η_n, ∞)` with `η_n = o(c_n^{1/3})`, eventually `D_1(r) = ν_n({|u_{c_n}(t) - a_1| < r})`
is positive and finite and
`|log D_1(r) - ((2/3) arsinh(1) c_n + (2π|a_1|/(3β)) c_n^{1/3})|
   ≤ 2(π/ξ_* + 1) c_* r c_n^{1/3} + (1/6) log c_n + K`. -/
theorem src_D1 (C : CommonSource) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r < |airyZero 1 - airyZero 2| →
      ∀ {c η : ℕ → ℝ}, Tendsto c atTop atTop →
      Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
      ∀ {ν : ℕ → Measure ℝ},
      (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure C.src (c n / 12),
        ν n = meas.ν ∧ meas.ν (Ici (TStar (c n) - η n))ᶜ = 0) →
      ∀ᶠ n in atTop,
        0 < (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal ∧
        |Real.log (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal - d1Main (c n)| ≤
          2 * (Real.pi / xiStar + 1) * cStar * r * (c n) ^ ((1 : ℝ) / 3) +
            (1 / 6 : ℝ) * Real.log (c n) + K := by
  obtain ⟨Kw, hKw0, hKw⟩ := src_log_cardyV_mul_jAiry_window C
  have hw₀ : 0 < airyNodeWeight 0 := airyNodeWeight_pos 0
  set w₀ := airyNodeWeight 0
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨Kw + |Real.log w₀| + Real.log 2, by positivity, fun r hr hsep c η hc hη ν hν => ?_⟩
  obtain ⟨hmo, hmc⟩ := src_near_opt_first_node_mass_TStar C hc hη hν hr hsep
  filter_upwards [hmo.eventually (lt_mem_nhds (by linarith : w₀ / 2 < w₀)),
    hmc.eventually (lt_mem_nhds (by linarith : w₀ / 2 < w₀)),
    hmc.eventually (gt_mem_nhds (by linarith : w₀ < 2 * w₀)),
    hc.eventually (hKw r hr), hc.eventually_ge_atTop 1] with n ho hc1 hc2 hw hn1
  set cc := c n with hcc
  set μ := spectralMeasureSrc C.src cc (ν n) with hμ
  set E : ℝ := 2 * (Real.pi / xiStar + 1) * cStar * r * cc ^ ((1 : ℝ) / 3) + Kw with hE
  set X : ℝ := d1Main cc - (1 / 6 : ℝ) * Real.log cc with hX
  set Plo := Real.exp (X - E)
  set Phi := Real.exp (X + E)
  have hPlo0 : 0 < Plo := Real.exp_pos _
  have hPhi0 : 0 < Phi := Real.exp_pos _
  have hbd : ∀ t, |uAiry cc t - airyZero 1| ≤ r →
      0 < t ∧ Plo ≤ 2 * Real.pi * C.src.cardyV (cc / 12) t * jAiry cc t ∧
        2 * Real.pi * C.src.cardyV (cc / 12) t * jAiry cc t ≤ Phi := fun t ht => by
    obtain ⟨htp, hP, hl⟩ := hw t ht
    have hlb := abs_le.1 hl
    refine ⟨htp, ?_, ?_⟩
    · calc Plo ≤ Real.exp (Real.log (2 * Real.pi * C.src.cardyV (cc / 12) t * jAiry cc t)) :=
          Real.exp_le_exp.2 (by linarith)
        _ = _ := Real.exp_log hP
    · calc _ = Real.exp (Real.log (2 * Real.pi * C.src.cardyV (cc / 12) t * jAiry cc t)) :=
          (Real.exp_log hP).symm
        _ ≤ Phi := Real.exp_le_exp.2 (by linarith)
  have hsubc : uAiry cc ⁻¹' Icc (airyZero 1 - r) (airyZero 1 + r) ⊆ Ioi 0 := fun t ht =>
    (hbd t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1
  have hsubo : uAiry cc ⁻¹' Ioo (airyZero 1 - r) (airyZero 1 + r) ⊆ Ioi 0 := fun t ht =>
    (hbd t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1
  have hc_b := spectralMeasureSrc_window_bounds C.src cc (ν n) measurableSet_Icc hsubc hPlo0
    (fun t ht => ⟨(hbd t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.1,
      (hbd t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.2⟩)
  have ho_b := spectralMeasureSrc_window_bounds C.src cc (ν n) measurableSet_Ioo hsubo hPlo0
    (fun t ht => ⟨(hbd t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.1,
      (hbd t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.2⟩)
  set Sc := uAiry cc ⁻¹' Icc (airyZero 1 - r) (airyZero 1 + r)
  set So := uAiry cc ⁻¹' Ioo (airyZero 1 - r) (airyZero 1 + r)
  have hoc : So ⊆ Sc := preimage_mono Ioo_subset_Icc_self
  have hset : {t : ℝ | |uAiry cc t - airyZero 1| < r} = So := by
    ext t; simp only [Set.mem_ofPred_eq, So, mem_preimage, mem_Ioo, abs_lt]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hset]
  have hμc_ne : μ (Icc (airyZero 1 - r) (airyZero 1 + r)) ≠ ⊤ := fun h => by
    rw [h, ENNReal.toReal_top] at hc1; linarith
  have hpos1 : ENNReal.ofReal (1 / Phi) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hSc_ne : ν n Sc ≠ ⊤ := fun h => by
    have := hc_b.1; rw [h, ENNReal.mul_top hpos1] at this; exact hμc_ne (top_le_iff.1 this)
  have hSo_ne : ν n So ≠ ⊤ := ne_top_of_le_ne_top hSc_ne (measure_mono hoc)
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
    rw [one_div_mul_eq_div] at h2; linarith [(le_div_iff₀ hPlo0).1 h2]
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
          linarith [Real.log_le_log (by positivity) ho.le]
      _ = Real.log (Plo * mo) := by rw [Real.log_mul hPlo0.ne' hmo0.ne', Real.log_exp]
      _ ≤ Real.log D := Real.log_le_log (by positivity) hD1
  have hhi : Real.log D ≤ X + E + Real.log (2 * w₀) := by
    calc Real.log D ≤ Real.log (Phi * mc) := Real.log_le_log hDpos hD2
      _ = X + E + Real.log mc := by rw [Real.log_mul hPhi0.ne' hmc0.ne', Real.log_exp]
      _ ≤ X + E + Real.log (2 * w₀) := by linarith [Real.log_le_log hmc0 hc2.le]
  have e1 : Real.log (w₀ / 2) = Real.log w₀ - Real.log 2 := Real.log_div hw₀.ne' (by norm_num)
  have e2 : Real.log (2 * w₀) = Real.log 2 + Real.log w₀ := Real.log_mul (by norm_num) hw₀.ne'
  have a1 := neg_abs_le (Real.log w₀)
  have a2 := le_abs_self (Real.log w₀)
  rw [abs_le]
  have hlogc : 0 ≤ Real.log cc := Real.log_nonneg hn1
  have hXdef : X = d1Main cc - (1 / 6 : ℝ) * Real.log cc := rfl
  constructor <;> linarith

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.src_D1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms src_D1

/-- **`pmix:dominated` (c), `pmix:D1` for Laplace-positive signed shift sources**: specialization of
`src_D1` to `CommonSource.ofCriterion src hZ hA` (`n' = n`, `A_orig = A`). -/
theorem pmix_dominated_D1 (src : ShiftSource) (hZ : 0 < src.zeroMass)
    (hA : ∀ x : ℝ, 0 < x → 0 < src.ampl x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r < |airyZero 1 - airyZero 2| →
      ∀ {c η : ℕ → ℝ}, Tendsto c atTop atTop →
      Tendsto (fun n => η n / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) →
      ∀ {ν : ℕ → Measure ℝ},
      (∀ᶠ n in atTop, ∃ meas : SourceCrossingMeasure src (c n / 12),
        ν n = meas.ν ∧ meas.ν (Ici (TStar (c n) - η n))ᶜ = 0) →
      ∀ᶠ n in atTop,
        0 < (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal ∧
        |Real.log (ν n {t : ℝ | |uAiry (c n) t - airyZero 1| < r}).toReal - d1Main (c n)| ≤
          2 * (Real.pi / xiStar + 1) * cStar * r * (c n) ^ ((1 : ℝ) / 3) +
            (1 / 6 : ℝ) * Real.log (c n) + K :=
  src_D1 (CommonSource.ofCriterion src hZ hA)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_dominated_D1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_dominated_D1

end FormalResearch.ModularBootstrap.Mixtures
