module

public import FormalResearch.ModularBootstrap.Spin.SpinD2SD
public import FormalResearch.ModularBootstrap.Spin.SpinD3W
public import FormalResearch.ModularBootstrap.Integrality.IntClosed
public import FormalResearch.ModularBootstrap.Integrality.IntegerObstruction

/-!
# Attainment of integer optima on spin-resolving cones (`int:obstr`(b))

`CFT/modular_bootstrap/paper/integrality.tex`, Theorem INT-4 (`int:obstr`), part (b).

For `c ≥ 25` (`a = (c - 1) / 12 ≥ 2`), `B ≥ 0`, and any closed swap-invariant cone
`Ω ⊆ E_B = [-B, ∞)^2`, whenever at least one integer-degeneracy crossing spectrum
(`Integrality.IsIntegerCounting`) on `Ω(τ) = Ω ∩ {t_L + t_R ≥ τ}` with `τ > 0` exists:
* the supremal integer gap `Δ_best^ℤ(Ω) = a + T_ℤ(Ω)` is attained by an integer-degeneracy
  crossing spectrum on `Ω(T_ℤ(Ω))`, with `0 < T_ℤ(Ω) ≤ T_Ω^{\mathcal B} < ∞`;
* `Δ_best^ℤ(Ω) = Δ_best^ℝ(Ω)` (`T_ℤ(Ω) = T_Ω^{\mathcal B}`) if and only if some attaining
  real crossing measure on `Ω(T_Ω^{\mathcal B})` is locally finite integer-weighted atomic;
* the same attainment and equality criterion hold within the swap-symmetric subclass
  (`IsSwapInvariantMeasure`).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.Integrality
open FormalResearch.ModularBootstrap.Upper.Rigidity

/-! ### Section 1: Constrained integer-gap definitions on `Ω` -/

/-- The set of positive gaps `τ > 0` carrying an integer-degeneracy crossing spectrum on
`Ω(τ) = Ω ∩ {t_L + t_R ≥ τ}`. -/
def spinConstrainedIntGaps (a : ℝ) (Ω : Set (ℝ × ℝ)) : Set ℝ :=
  {τ : ℝ | 0 < τ ∧ ∃ meas : SpinCrossingMeasureOn a (spinConeSlice Ω τ), IsIntegerCounting meas.ν}

/-- The supremal integer threshold `T_ℤ(Ω)` at dimension shift `a`. -/
noncomputable def spinConstrainedIntThreshold (a : ℝ) (Ω : Set (ℝ × ℝ)) : ℝ :=
  sSup (spinConstrainedIntGaps a Ω)

/-- Optimal integer-degeneracy gap `Δ_best^ℤ(Ω) = a + T_ℤ(Ω)`. -/
noncomputable def spinDeltaBestInt (a : ℝ) (Ω : Set (ℝ × ℝ)) : ℝ :=
  a + spinConstrainedIntThreshold a Ω

/-- Optimal real crossing gap `Δ_best^ℝ(Ω) = a + T_Ω^{\mathcal B}`. -/
noncomputable def spinDeltaBestReal (a : ℝ) (Ω : Set (ℝ × ℝ)) : ℝ :=
  a + spinCertifiedThr a Ω ∅

/-- The set of positive gaps `τ > 0` carrying a swap-invariant integer-degeneracy crossing
spectrum on `Ω(τ)`. -/
def spinConstrainedSymIntGaps (a : ℝ) (Ω : Set (ℝ × ℝ)) : Set ℝ :=
  {τ : ℝ | 0 < τ ∧ ∃ meas : SpinCrossingMeasureOn a (spinConeSlice Ω τ),
    IsIntegerCounting meas.ν ∧ IsSwapInvariantMeasure meas.ν}

/-- The supremal swap-invariant integer threshold `T_ℤ^{sym}(Ω)`. -/
noncomputable def spinConstrainedSymIntThreshold (a : ℝ) (Ω : Set (ℝ × ℝ)) : ℝ :=
  sSup (spinConstrainedSymIntGaps a Ω)

/-- Optimal swap-invariant integer-degeneracy gap `Δ_best^{ℤ,sym}(Ω) = a + T_ℤ^{sym}(Ω)`. -/
noncomputable def spinDeltaBestSymInt (a : ℝ) (Ω : Set (ℝ × ℝ)) : ℝ :=
  a + spinConstrainedSymIntThreshold a Ω

/-! ### Section 2: Certified-threshold nonemptiness, upper bound, and vague limit preserving integrality -/

private lemma certifiedThr_set_nonempty {a B : ℝ} (ha : 2 ≤ a) (hB : 0 ≤ B)
    {Ω : Set (ℝ × ℝ)} (hΩc : IsClosed Ω) (hΩs : IsSwapInvariantSet Ω) (hΩB : Ω ⊆ spinConeB B) :
    {T' : ℝ | 0 < T' ∧ ∃ Φ, SpinCertifiedT a Φ ∧ 0 < spinVacT a Φ ∧
      ∀ p ∈ (∅ : Set (ℝ × ℝ)) ∪ spinConeSlice Ω T', 0 ≤ Φ p}.Nonempty := by
  let T' : ℝ := virasoroProblem.T_V (12 * a) + 1
  have hTV_nn : 0 ≤ virasoroProblem.T_V (12 * a) := by
    unfold FixedWeightProblem.T_V
    exact Real.sInf_nonneg fun _ h => h.1.le
  have hT'pos : 0 < T' := by dsimp [T']; linarith
  by_contra hemp
  have hno : ∀ N q, ¬ spinOddLagFeasible a N (spinConeSlice Ω T') q := by
    rintro N q ⟨hq_mem, hq_nn, hq_vac⟩
    apply hemp
    refine ⟨T', hT'pos, fun p => Real.exp (-2 * π * (p.1 + p.2)) * q p,
      exp_mul_mem_SpinCertifiedT hq_mem, hq_vac, fun p hp => ?_⟩
    rcases hp with hp | hp
    · exact False.elim hp
    · exact hq_nn p hp
  have hXsub : spinConeSlice Ω T' ⊆ spinConeB B ∩ {p : ℝ × ℝ | T' ≤ p.1 + p.2} :=
    fun _ ⟨hpΩ, hpT⟩ => ⟨hΩB hpΩ, hpT⟩
  obtain ⟨meas, -⟩ := (spinDLPi ha hB hT'pos (isClosed_spinConeSlice hΩc T')
    (isSwapInvariantSet_spinConeSlice hΩs T') hXsub).1 hno
  have hc_pos : (0 : ℝ) < 12 * a := by linarith
  have ha_shift : 12 * virasoroProblem.totalShift ≤ 12 * a := by
    rw [virasoroProblem_totalShift]; linarith
  have hne := virasoroProblem.feasible_nonempty ha_shift
  have hne_empty : (constrainedGaps virasoroProblem (12 * a) ∅).Nonempty := by
    rw [constrainedGaps_empty]; exact hne
  have h12 : (12 * a) / 12 = a := by ring
  let meas_12 : SpinCrossingMeasureOn (12 * a / 12) (spinConeSlice Ω T') :=
    { ν := meas.ν
      supp := meas.supp
      finite_laplace := meas.finite_laplace
      crossing := fun {βL βR} hL hR => by rw [h12]; exact meas.crossing hL hR }
  let rmeas : AdmissibleCrossingMeasure virasoroProblem (12 * a / 12) :=
    meas_12.toRadAdmissible (fun (p : ℝ × ℝ) (hp : p ∈ spinConeSlice Ω T') => hT'pos.le.trans hp.2)
  have hrad_supp : rmeas.ν (∅ ∪ Ici T')ᶜ = 0 := by
    rw [empty_union, Set.compl_Ici]
    exact meas_12.toRadAdmissible_atGap hT'pos.le (fun (p : ℝ × ℝ) (hp : p ∈ spinConeSlice Ω T') => hp.2)
  have hle_thr : T' ≤ constrainedThreshold virasoroProblem (12 * a) ∅ :=
    le_constrainedThreshold_of_crossingMeasure virasoroProblem hc_pos ha_shift hne_empty rmeas hrad_supp
  rw [constrainedThreshold_empty] at hle_thr
  dsimp [T'] at hle_thr
  linarith

private lemma le_certifiedThr_of_crossingMeasure {a B τ : ℝ} (ha : 2 ≤ a) (hB : 0 ≤ B)
    (hτ0 : 0 < τ) {Ω : Set (ℝ × ℝ)} (hΩc : IsClosed Ω) (hΩs : IsSwapInvariantSet Ω)
    (hΩB : Ω ⊆ spinConeB B) (meas : SpinCrossingMeasureOn a (spinConeSlice Ω τ)) :
    τ ≤ spinCertifiedThr a Ω ∅ := by
  have hne := certifiedThr_set_nonempty ha hB hΩc hΩs hΩB
  by_contra hlt
  push Not at hlt
  obtain ⟨T', hT'S, hT'τ⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨-, Φ, hΦmem, hΦvac, hΦnn⟩ := hT'S
  have hXsub : spinConeSlice Ω τ ⊆ spinConeB B ∩ {p : ℝ × ℝ | τ ≤ p.1 + p.2} :=
    fun _ ⟨hpΩ, hpτ⟩ => ⟨hΩB hpΩ, hpτ⟩
  have hpair := ((spinDP ha hB hτ0 hXsub meas).1 Φ hΦmem).2
  have hnn_int : 0 ≤ ∫ p, Φ p ∂meas.ν := by
    refine integral_nonneg_of_ae ?_
    have : ∀ᵐ p ∂meas.ν, p ∉ (spinConeSlice Ω τ)ᶜ := measure_eq_zero_iff_ae_notMem.1 meas.supp
    filter_upwards [this] with p hp
    have hmem := not_not.mp hp
    exact hΦnn p (Or.inr ⟨hmem.1, hT'τ.le.trans hmem.2⟩)
  linarith

/-- Vague limit of `SpinCrossingMeasureOn a (X j)` along an ultrafilter, returning the limit
measure together with `IsFiniteMeasureOnCompacts` and `IsVagueLimitAlong` so `int:int-closed`
and swap-invariance transfer directly. -/
private theorem spin_crossing_measure_compactness_vague {a B T₀ : ℝ} (ha : 2 ≤ a) (hB : 0 ≤ B)
    (hT₀ : 0 < T₀) {X : ℕ → Set (ℝ × ℝ)} (hXc : ∀ j, IsClosed (X j)) (hXa : Antitone X)
    (hX0 : X 0 ⊆ spinConeB B ∩ {p : ℝ × ℝ | T₀ ≤ p.1 + p.2})
    (meas : ∀ j, SpinCrossingMeasureOn a (X j)) :
    let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
    ∃ meas' : SpinCrossingMeasureOn a (⋂ j, X j),
      IsFiniteMeasureOnCompacts meas'.ν ∧ IsVagueLimitAlong (𝒰 : Filter ℕ) (fun j => (meas j).ν) meas'.ν := by
  intro 𝒰
  obtain ⟨β₀, hβ₀, hβ₀2, ht0⟩ := Duality.exists_beta0 hT₀
  have hM1 := (spinDM ha).1 hT₀ hβ₀ hβ₀2 ht0
  have hM3 := (spinDM ha).2.2 hβ₀ hβ₀2 hB
  set C₀ : ℝ := dualC0 a β₀ with hC₀def
  have hC₀_pos : 0 < C₀ := hM1.2.2.2.1
  let w : ℝ × ℝ → ℝ := fun p => wStar a β₀ (max (p.1 + p.2) 0)
  have hw_cont : Continuous w :=
    (continuousOn_wStar (by linarith)).comp_continuous
      ((continuous_fst.add continuous_snd).max continuous_const) (fun _ => le_max_right _ _)
  have hw_pos : ∀ p : ℝ × ℝ, 0 < w p := fun p => wStar_pos (by linarith) hβ₀ (le_max_right _ _)
  have hw_nn : ∀ p : ℝ × ℝ, 0 ≤ w p := fun p => (hw_pos p).le
  set Z : Set (ℝ × ℝ) := spinConeB B ∩ {p : ℝ × ℝ | T₀ ≤ p.1 + p.2} with hZdef
  have hXjZ : ∀ j, X j ⊆ Z := fun j => (hXa (Nat.zero_le j)).trans hX0
  have hbudget : ∀ j, ∫⁻ p, ENNReal.ofReal (w p) ∂(meas j).ν ≤ ENNReal.ofReal C₀ := by
    intro j
    let Φh : ℝ × ℝ → ℝ := fun p => hMaj a β₀ (p.1 + p.2)
    have hΦh_mem : SpinCertifiedT a Φh := Submodule.subset_span (Or.inr ⟨β₀, hβ₀, hβ₀2, rfl⟩)
    obtain ⟨hΦh_int, hΦh_eq⟩ := (spinDP ha hB hT₀ (hXjZ j) (meas j)).1 Φh hΦh_mem
    have hvac_eq : spinVacT a Φh = -C₀ := by
      have hlift : spinLiftTToR Φh = spinRadialLift (hMaj a β₀) := by
        ext r; unfold spinLiftTToR spinRadialLift Φh
        rw [show r.1 ^ 2 / 2 + r.2 ^ 2 / 2 = (r.1 ^ 2 + r.2 ^ 2) / 2 by ring]
      unfold spinVacT; rw [hlift]; exact hM1.2.2.1
    have hΦh_int_eq : ∫ p, Φh p ∂(meas j).ν = C₀ := by rw [hΦh_eq, hvac_eq, neg_neg]
    have hae_X : ∀ᵐ p ∂(meas j).ν, p ∈ X j := by
      have : ∀ᵐ p ∂(meas j).ν, p ∉ (X j)ᶜ := measure_eq_zero_iff_ae_notMem.1 (meas j).supp
      filter_upwards [this] with p hp using not_not.mp hp
    have hle_ae : ∀ᵐ p ∂(meas j).ν, ENNReal.ofReal (w p) ≤ ENNReal.ofReal (Φh p) := by
      filter_upwards [hae_X] with p hp
      have hpT₀ : T₀ ≤ p.1 + p.2 := (hXjZ j hp).2
      have hmax : max (p.1 + p.2) 0 = p.1 + p.2 := max_eq_left (hT₀.le.trans hpT₀)
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [w, Φh]; rw [hmax]
      exact (hM1.2.2.2.2 p.1 p.2 hpT₀).2
    have hΦh_nn : ∀ᵐ p ∂(meas j).ν, 0 ≤ Φh p := by
      filter_upwards [hae_X] with p hp
      have hpT₀ : T₀ ≤ p.1 + p.2 := (hXjZ j hp).2
      exact (hM1.2.2.2.2 p.1 p.2 hpT₀).1.le.trans (hM1.2.2.2.2 p.1 p.2 hpT₀).2
    calc ∫⁻ p, ENNReal.ofReal (w p) ∂(meas j).ν
        ≤ ∫⁻ p, ENNReal.ofReal (Φh p) ∂(meas j).ν := lintegral_mono_ae hle_ae
      _ = ENNReal.ofReal (∫ p, Φh p ∂(meas j).ν) :=
          (ofReal_integral_eq_lintegral_ofReal hΦh_int hΦh_nn).symm
      _ = ENNReal.ofReal C₀ := by rw [hΦh_int_eq]
  have hcomp_bound : ∀ K : Set (ℝ × ℝ), IsCompact K →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ j, (meas j).ν K ≤ ENNReal.ofReal M := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, le_rfl, fun j => by simp⟩
    · obtain ⟨p₀, hp₀K, hp₀min⟩ := hK.exists_isMinOn hKne hw_cont.continuousOn
      have hc_pos : 0 < w p₀ := hw_pos p₀
      refine ⟨C₀ / w p₀, by positivity, fun j => ?_⟩
      have h1 : ENNReal.ofReal (w p₀) * (meas j).ν K ≤ ∫⁻ p, ENNReal.ofReal (w p) ∂(meas j).ν := by
        calc ENNReal.ofReal (w p₀) * (meas j).ν K
            = ∫⁻ _ in K, ENNReal.ofReal (w p₀) ∂(meas j).ν := by rw [setLIntegral_const]
          _ ≤ ∫⁻ p in K, ENNReal.ofReal (w p) ∂(meas j).ν :=
              setLIntegral_mono' hK.isClosed.measurableSet fun p hp =>
                ENNReal.ofReal_le_ofReal (isMinOn_iff.1 hp₀min p hp)
          _ ≤ ∫⁻ p, ENNReal.ofReal (w p) ∂(meas j).ν := setLIntegral_le_lintegral _ _
      have h2 : ENNReal.ofReal (w p₀) * (meas j).ν K ≤ ENNReal.ofReal C₀ := h1.trans (hbudget j)
      rw [ENNReal.ofReal_div_of_pos hc_pos,
          ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hc_pos)) (Or.inl ENNReal.ofReal_ne_top),
          mul_comm]
      exact h2
  let _ : ∀ j, IsFiniteMeasureOnCompacts (meas j).ν := fun j =>
    ⟨fun K hK => by
      obtain ⟨M, -, hM⟩ := hcomp_bound K hK
      exact lt_of_le_of_lt (hM j) ENNReal.ofReal_lt_top⟩
  have hbd : ∀ K : Set (ℝ × ℝ), IsCompact K → ∃ M : ℝ, ∀ j, ((meas j).ν K).toReal ≤ M := by
    intro K hK
    obtain ⟨M, hM0, hM⟩ := hcomp_bound K hK
    refine ⟨M, fun j => ?_⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM j)).trans_eq (ENNReal.toReal_ofReal hM0)
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨ν, hνfin, hνlim⟩ := exists_vagueLimitAlong (fun j => (meas j).ν) hbd 𝒰
  have hν_Xn : ∀ n : ℕ, ν (X n)ᶜ = 0 := by
    intro n
    refine hνlim.measure_open_eq_zero (hXc n).isOpen_compl ?_
    refine h𝒰_le (eventually_atTop.mpr ⟨n, fun j hj => ?_⟩)
    exact measure_mono_null (compl_subset_compl.mpr (hXa hj)) (meas j).supp
  have hν_supp : ν (⋂ j, X j)ᶜ = 0 := by
    rw [compl_iInter]; exact measure_iUnion_null hν_Xn
  have hνZ : ν Zᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr ((iInter_subset X 0).trans hX0)) hν_supp
  have hbν : ∫⁻ p, ENNReal.ofReal (w p) ∂ν ≤ ENNReal.ofReal C₀ :=
    hνlim.lintegral_le hw_cont hw_nn hC₀_pos.le (Eventually.of_forall hbudget)
  have hdecay_exp : ∀ {m Cf : ℝ}, 0 < m → 0 ≤ Cf → ∀ {f : ℝ × ℝ → ℝ},
      (∀ p ∈ spinConeB B, |f p| ≤ Cf * Real.exp (-2 * π * m * (p.1 + p.2))) →
      ∀ ε > 0, ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ p ∈ Z, p ∉ K → |f p| ≤ ε * w p := by
    intro m Cf hm hCf f hf ε hε
    have htend := (hM3.1 hm).2
    have hδ : 0 < ε / (Cf + 1) := by positivity
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (htend.eventually (Metric.ball_mem_nhds 0 hδ))
    set R : ℝ := max R₀ T₀ with hR
    refine ⟨Icc (-B) (R + B) ×ˢ Icc (-B) (R + B), isCompact_Icc.prod isCompact_Icc, fun p hpZ hpK => ?_⟩
    have hpR : R ≤ p.1 + p.2 := by
      by_contra hlt
      push Not at hlt
      apply hpK
      exact ⟨⟨hpZ.1.1, by linarith [hpZ.1.2]⟩, ⟨hpZ.1.2, by linarith [hpZ.1.1]⟩⟩
    have h1 := hR₀ (p.1 + p.2) ((le_max_left R₀ T₀).trans hpR)
    rw [Real.dist_eq, sub_zero,
        abs_of_pos (div_pos (Real.exp_pos _) (wStar_pos (by linarith) hβ₀ (hT₀.le.trans hpZ.2)))] at h1
    have hw_eq : w p = wStar a β₀ (p.1 + p.2) := by
      dsimp only [w]; rw [max_eq_left (hT₀.le.trans hpZ.2)]
    have hw_p_pos : 0 < w p := hw_pos p
    have h2 : Real.exp (-2 * π * m * (p.1 + p.2)) ≤ (ε / (Cf + 1)) * w p := by
      rw [hw_eq]
      exact (div_le_iff₀ (wStar_pos (by linarith) hβ₀ (hT₀.le.trans hpZ.2))).mp h1.le
    calc |f p| ≤ Cf * Real.exp (-2 * π * m * (p.1 + p.2)) := hf p hpZ.1
      _ ≤ Cf * ((ε / (Cf + 1)) * w p) := mul_le_mul_of_nonneg_left h2 hCf
      _ = (Cf / (Cf + 1)) * (ε * w p) := by ring
      _ ≤ 1 * (ε * w p) := by gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
      _ = ε * w p := one_mul _
  have hν_lap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) ν := by
    intro β hβ
    refine integrable_of_decay hνZ hw_cont hw_nn (lt_of_le_of_lt hbν ENNReal.ofReal_lt_top)
      (by fun_prop) ?_
    obtain ⟨K, hK, hKd⟩ := hdecay_exp hβ zero_le_one
      (f := fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2)))
      (fun p _ => by rw [abs_of_pos (Real.exp_pos _), one_mul]) 1 one_pos
    exact ⟨K, hK, fun p hpZ hpK => by simpa using hKd p hpZ hpK⟩
  have hν_cross : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      ∫ p : ℝ × ℝ, spinThermalX βL βR p.1 p.2 ∂ν = -spinThermalXVac a βL βR := by
    intro βL βR hβL hβR
    obtain ⟨C, hC⟩ := hM3.2 hβL hβR
    have hm_pos : 0 < min (min βL βR) (min βL⁻¹ βR⁻¹) :=
      lt_min (lt_min hβL hβR) (lt_min (inv_pos.mpr hβL) (inv_pos.mpr hβR))
    have hCf_nn : 0 ≤ max C 0 := le_max_right _ _
    have hcont : Continuous (fun p : ℝ × ℝ => spinThermalX βL βR p.1 p.2) := by
      unfold spinThermalX; fun_prop
    have hμZ : ∀ᶠ j in (𝒰 : Filter ℕ), (meas j).ν Zᶜ = 0 :=
      Eventually.of_forall fun j => measure_mono_null (compl_subset_compl.mpr (hXjZ j)) (meas j).supp
    have hlim := hνlim.tendsto_integral hμZ hνZ hw_cont hw_nn hC₀_pos.le
      (Eventually.of_forall hbudget) hbν hcont (hdecay_exp hm_pos hCf_nn fun p hp =>
        (hC p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    have hconst : Tendsto (fun j => ∫ p : ℝ × ℝ, spinThermalX βL βR p.1 p.2 ∂(meas j).ν)
        (𝒰 : Filter ℕ) (𝓝 (-spinThermalXVac a βL βR)) := by
      simp_rw [(meas _).crossing hβL hβR]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hconst
  exact ⟨⟨ν, hν_supp, hν_lap, hν_cross⟩, hνfin, hνlim⟩

private lemma isIntegerCounting_eq_of_singletons {μ ν : Measure (ℝ × ℝ)}
    (hμ : IsIntegerCounting μ) (hν : IsIntegerCounting ν)
    (hpt : ∀ p : ℝ × ℝ, μ {p} = ν {p}) : μ = ν := by
  classical
  obtain ⟨S₁, d₁, hS₁_fin, hS₁_ge, hμ_eq⟩ := hμ
  obtain ⟨S₂, d₂, hS₂_fin, hS₂_ge, hν_eq⟩ := hν
  have hsing_μ : ∀ p : ℝ × ℝ, μ {p} = if p ∈ S₁ then (d₁ p : ℝ≥0∞) else 0 := by
    intro p
    rw [hμ_eq, Measure.sum_apply _ (measurableSet_singleton p)]
    by_cases hp : p ∈ S₁
    · simp only [hp, ↓reduceIte]
      rw [tsum_eq_single ⟨p, hp⟩]
      · simp
      · rintro ⟨q, hq⟩ hne
        have hqp : p ≠ q := fun heq => hne (Subtype.ext heq.symm)
        simp [hqp]
    · simp only [hp, ↓reduceIte]
      rw [tsum_eq_zero_iff]
      rintro ⟨q, hq⟩
      have : p ≠ q := fun heq => hp (heq ▸ hq)
      simp [this]
  have hsing_ν : ∀ p : ℝ × ℝ, ν {p} = if p ∈ S₂ then (d₂ p : ℝ≥0∞) else 0 := by
    intro p
    rw [hν_eq, Measure.sum_apply _ (measurableSet_singleton p)]
    by_cases hp : p ∈ S₂
    · simp only [hp, ↓reduceIte]
      rw [tsum_eq_single ⟨p, hp⟩]
      · simp
      · rintro ⟨q, hq⟩ hne
        have hqp : p ≠ q := fun heq => hne (Subtype.ext heq.symm)
        simp [hqp]
    · simp only [hp, ↓reduceIte]
      rw [tsum_eq_zero_iff]
      rintro ⟨q, hq⟩
      have : p ≠ q := fun heq => hp (heq ▸ hq)
      simp [this]
  have hS_eq : S₁ = S₂ := by
    ext p
    have hp := hpt p
    rw [hsing_μ, hsing_ν] at hp
    constructor
    · intro hp1
      simp only [hp1, ↓reduceIte] at hp
      by_contra hp2
      simp only [hp2, ↓reduceIte] at hp
      have : (d₁ p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.succ_le_iff.mp (hS₁_ge p hp1)).ne'
      exact this hp
    · intro hp2
      simp only [hp2, ↓reduceIte] at hp
      by_contra hp1
      simp only [hp1, ↓reduceIte] at hp
      have : (d₂ p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.succ_le_iff.mp (hS₂_ge p hp2)).ne'
      exact this hp.symm
  have hd_eq : ∀ p ∈ S₁, d₁ p = d₂ p := by
    intro p hp1
    have hp := hpt p
    rw [hsing_μ, hsing_ν] at hp
    simp only [hp1, hS_eq ▸ hp1, ↓reduceIte] at hp
    exact Nat.cast_injective hp
  rw [hμ_eq, hν_eq]
  subst hS_eq
  congr 1
  ext ⟨p, hp⟩ A
  simp [hd_eq p hp]

private lemma isSwapInvariantMeasure_of_vagueLimit {l : Filter ℕ} [l.NeBot]
    {μ : ℕ → Measure (ℝ × ℝ)} {ν : Measure (ℝ × ℝ)}
    [∀ j, IsFiniteMeasureOnCompacts (μ j)] [IsFiniteMeasureOnCompacts ν]
    (hswap : ∀ j, IsSwapInvariantMeasure (μ j))
    (hlim : IsVagueLimitAlong l μ ν) (hνint : IsIntegerCounting ν) :
    IsSwapInvariantMeasure ν := by
  have hmap_int : IsIntegerCounting (Measure.map Prod.swap ν) := by
    obtain ⟨S, d, hSfin, hdge, hνeq⟩ := hνint
    refine ⟨Prod.swap '' S, fun p => d p.swap, fun K hK => ?_, fun p hp => ?_, ?_⟩
    · have hsub : Prod.swap '' S ∩ K = Prod.swap '' (S ∩ Prod.swap '' K) := by
        ext ⟨u, v⟩
        simp only [mem_inter_iff, mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨a, b, hab, rfl, rfl⟩, hK'⟩
          exact ⟨a, b, ⟨hab, b, a, hK', rfl, rfl⟩, rfl, rfl⟩
        · rintro ⟨a, b, ⟨hab, c, e, hcK, hce1, hce2⟩, rfl, rfl⟩
          exact ⟨⟨a, b, hab, rfl, rfl⟩, by rwa [← hce2, ← hce1]⟩
      rw [hsub]
      exact (hSfin (Prod.swap '' K) (hK.image continuous_swap)).image _
    · rcases hp with ⟨q, hq, rfl⟩
      simpa using hdge q hq
    · rw [hνeq]
      ext A hA
      rw [Measure.map_apply measurable_swap hA,
        Measure.sum_apply _ (measurable_swap hA),
        Measure.sum_apply _ hA]
      let e : S ≃ (Prod.swap '' S) :=
        ⟨fun x => ⟨x.1.swap, x.1, x.2, rfl⟩,
         fun y => ⟨y.1.swap, by
           obtain ⟨q, hq, hqq⟩ := y.2
           rw [← hqq]; simp [hq]⟩,
         fun x => Subtype.ext (by simp),
         fun y => Subtype.ext (by simp)⟩
      rw [← e.tsum_eq]
      refine tsum_congr fun x => ?_
      simp only [e, smul_apply, smul_eq_mul]
      by_cases hmem : (x : ℝ × ℝ).swap ∈ A
      · have hpre : (x : ℝ × ℝ) ∈ Prod.swap ⁻¹' A := hmem
        simp [Measure.dirac_apply' _ (measurable_swap hA), Measure.dirac_apply' _ hA, hmem, hpre]
      · have hpre : (x : ℝ × ℝ) ∉ Prod.swap ⁻¹' A := hmem
        simp [Measure.dirac_apply' _ (measurable_swap hA), Measure.dirac_apply' _ hA, hmem, hpre]
  refine isIntegerCounting_eq_of_singletons hmap_int hνint fun p => ?_
  obtain ⟨S, d, hSfin, _, hνeq⟩ := hνint
  obtain ⟨S', d', hS'fin, _, hmap_eq⟩ := hmap_int
  have hfin_union : ((S ∪ S') ∩ Metric.closedBall p 1).Finite :=
    ((hSfin _ (isCompact_closedBall p 1)).union (hS'fin _ (isCompact_closedBall p 1))).subset
      (fun x hx => by rcases hx.1 with h | h <;> [exact Or.inl ⟨h, hx.2⟩; exact Or.inr ⟨h, hx.2⟩])
  have hfin_sdiff : (((S ∪ S') ∩ Metric.closedBall p 1) \ {p}).Finite := hfin_union.sdiff
  classical
  let r₀ : ℝ :=
    if h : (((S ∪ S') ∩ Metric.closedBall p 1) \ {p}).Nonempty then
      min (1 / 2) (hfin_sdiff.toFinset.inf' (by simpa using h) (fun x => dist x p) / 2)
    else 1 / 2
  have hr₀_pos : 0 < r₀ := by
    dsimp [r₀]
    split_ifs with h
    · refine lt_min (by norm_num) (half_pos ?_)
      rw [Finset.lt_inf'_iff]
      intro x hx
      exact dist_pos.mpr (by simp only [Finite.mem_toFinset] at hx; exact hx.2)
    · norm_num
  have hr₀_le : r₀ ≤ 1 / 2 := by
    dsimp [r₀]
    split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hr₀_iso : ∀ x ∈ S ∪ S', x ≠ p → r₀ ≤ dist x p := by
    intro x hx hxp
    by_cases hx1 : x ∈ Metric.closedBall p 1
    · have hxmem : x ∈ ((S ∪ S') ∩ Metric.closedBall p 1) \ {p} := ⟨⟨hx, hx1⟩, hxp⟩
      have hne : (((S ∪ S') ∩ Metric.closedBall p 1) \ {p}).Nonempty := ⟨x, hxmem⟩
      have hinf : hfin_sdiff.toFinset.inf' (by simpa using hne) (fun y => dist y p) ≤ dist x p :=
        Finset.inf'_le (fun y => dist y p) (by simpa using hxmem)
      have hnn : 0 ≤ hfin_sdiff.toFinset.inf' (by simpa using hne) (fun y => dist y p) := by
        rw [Finset.le_inf'_iff]
        intro _ _
        exact dist_nonneg
      dsimp [r₀]; split_ifs
      exact (min_le_right _ _).trans ((half_le_self hnn).trans hinf)
    · rw [Metric.mem_closedBall, not_le] at hx1
      linarith
  let g : ℝ × ℝ → ℝ := fun q => max 0 (1 - dist q p / r₀)
  have hg_cont : Continuous g := continuous_const.max (continuous_const.sub
    ((continuous_id.dist continuous_const).div_const r₀))
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p r₀) fun q hq => ?_
    rw [Function.mem_support] at hq
    rw [Metric.mem_closedBall]
    by_contra hlt
    push Not at hlt
    have hdiv : 1 ≤ dist q p / r₀ := (one_le_div hr₀_pos).mpr hlt.le
    have : g q = 0 := max_eq_left (by linarith)
    exact hq this
  have hgp : g p = 1 := by simp [g]
  have hsum_eval : ∀ (ν₀ : Measure (ℝ × ℝ)) (S₀ : Set (ℝ × ℝ)) (d₀ : ℝ × ℝ → ℕ),
      IsFiniteMeasureOnCompacts ν₀ →
      S₀ ⊆ S ∪ S' → ν₀ = Measure.sum (fun x : S₀ => (d₀ x : ℝ≥0∞) • Measure.dirac (x : ℝ × ℝ)) →
      ∫ q, g q ∂ν₀ = ((ν₀ {p}).toReal) := by
    intro ν₀ S₀ d₀ hS₀_fin hS₀sub hν₀eq
    have hvan : ∀ x ∈ S₀, x ≠ p → g x = 0 := fun x hx hxp => by
      have hd : 1 ≤ dist x p / r₀ := (one_le_div hr₀_pos).mpr (hr₀_iso x (hS₀sub hx) hxp)
      exact max_eq_left (by linarith)
    have h_ae_zero : ∀ᵐ q ∂(ν₀.restrict ({p}ᶜ)), g q = 0 := by
      rw [ae_restrict_iff' (measurableSet_singleton p).compl, ae_iff]
      have hm_set : MeasurableSet {q : ℝ × ℝ | q ∈ ({p} : Set (ℝ × ℝ))ᶜ ∧ g q ≠ 0} :=
        (measurableSet_singleton p).compl.inter (hg_cont.measurable (measurableSet_singleton 0).compl)
      have heq_set : {q : ℝ × ℝ | ¬(q ∈ ({p} : Set (ℝ × ℝ))ᶜ → g q = 0)} =
          {q : ℝ × ℝ | q ∈ ({p} : Set (ℝ × ℝ))ᶜ ∧ g q ≠ 0} := by
        ext q; simp
      rw [heq_set, hν₀eq, Measure.sum_apply _ hm_set, tsum_eq_zero_iff]
      rintro ⟨x, hx⟩
      by_cases hxp : x = p
      · simp [hxp]
      · simp [hvan x hx hxp]
    have hint_g : Integrable g ν₀ := hg_cont.integrable_of_hasCompactSupport hg_supp
    rw [← integral_add_compl (measurableSet_singleton p) hint_g]
    have h_compl0 : ∫ q in ({p} : Set (ℝ × ℝ))ᶜ, g q ∂ν₀ = 0 := integral_eq_zero_of_ae h_ae_zero
    have h_sing : ∫ q in ({p} : Set (ℝ × ℝ)), g q ∂ν₀ = (ν₀ {p}).toReal := by
      rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, hgp, smul_eq_mul, mul_one]
    rw [h_sing, h_compl0, add_zero]
  have hmap_fin : IsFiniteMeasureOnCompacts (Measure.map Prod.swap ν) := by
    refine ⟨fun K hK => ?_⟩
    rw [Measure.map_apply measurable_swap hK.measurableSet]
    have hpre : Prod.swap ⁻¹' K = Prod.swap '' K := by
      ext ⟨u, v⟩
      exact ⟨fun h => ⟨⟨v, u⟩, h, rfl⟩, fun ⟨w, hw, heq⟩ => by rw [← heq]; exact hw⟩
    rw [hpre]
    exact (hK.image continuous_swap).measure_lt_top
  have h1 := hsum_eval ν S d inferInstance subset_union_left hνeq
  have h2 := hsum_eval (Measure.map Prod.swap ν) S' d' hmap_fin subset_union_right hmap_eq
  have hg_swap_cont : Continuous (fun q : ℝ × ℝ => g q.swap) := hg_cont.comp continuous_swap
  have hg_swap_supp : HasCompactSupport (fun q : ℝ × ℝ => g q.swap) :=
    hg_supp.comp_homeomorph (Homeomorph.prodComm ℝ ℝ)
  have h_map_int : ∫ q, g q ∂(Measure.map Prod.swap ν) = ∫ q, g q.swap ∂ν :=
    integral_map measurable_swap.aemeasurable hg_cont.aestronglyMeasurable
  have hlim1 : Tendsto (fun j => ∫ q, g q ∂(μ j)) l (𝓝 (∫ q, g q ∂ν)) :=
    hlim g hg_cont hg_supp
  have hlim2 : Tendsto (fun j => ∫ q, g q.swap ∂(μ j)) l (𝓝 (∫ q, g q.swap ∂ν)) :=
    hlim (fun q => g q.swap) hg_swap_cont hg_swap_supp
  have heq_j : ∀ j, ∫ q, g q.swap ∂(μ j) = ∫ q, g q ∂(μ j) := fun j => by
    have hs := hswap j
    unfold IsSwapInvariantMeasure at hs
    calc ∫ q, g q.swap ∂(μ j) = ∫ q, g q ∂(Measure.map Prod.swap (μ j)) :=
          (integral_map measurable_swap.aemeasurable hg_cont.aestronglyMeasurable).symm
      _ = ∫ q, g q ∂(μ j) := by rw [hs]
  have hint_eq : ∫ q, g q.swap ∂ν = ∫ q, g q ∂ν :=
    tendsto_nhds_unique hlim2 (hlim1.congr fun j => (heq_j j).symm)
  have htoReal : ((Measure.map Prod.swap ν) {p}).toReal = (ν {p}).toReal := by
    rw [← h2, ← h1, h_map_int, hint_eq]
  have hf1 : (Measure.map Prod.swap ν) {p} ≠ ⊤ :=
    (isCompact_singleton.measure_lt_top (μ := Measure.map Prod.swap ν)).ne
  have hf2 : ν {p} ≠ ⊤ :=
    (isCompact_singleton.measure_lt_top (μ := ν)).ne
  exact (ENNReal.toReal_eq_toReal_iff' hf1 hf2).mp htoReal

private lemma spin_obstr_limit {a B : ℝ} (ha : 2 ≤ a) (hB : 0 ≤ B)
    {Ω : Set (ℝ × ℝ)} (hΩc : IsClosed Ω) (hΩs : IsSwapInvariantSet Ω) (hΩB : Ω ⊆ spinConeB B)
    (P_swap : Bool)
    (hne : ({τ : ℝ | 0 < τ ∧ ∃ meas : SpinCrossingMeasureOn a (spinConeSlice Ω τ),
      IsIntegerCounting meas.ν ∧ (P_swap = true → IsSwapInvariantMeasure meas.ν)}).Nonempty) :
    let G := {τ : ℝ | 0 < τ ∧ ∃ meas : SpinCrossingMeasureOn a (spinConeSlice Ω τ),
      IsIntegerCounting meas.ν ∧ (P_swap = true → IsSwapInvariantMeasure meas.ν)}
    (0 < sSup G ∧ sSup G ≤ spinCertifiedThr a Ω ∅) ∧
    IsGreatest G (sSup G) := by
  intro G
  set TZ : ℝ := sSup G with hTZ
  set TB : ℝ := spinCertifiedThr a Ω ∅ with hTB
  have hbdd : BddAbove G := ⟨TB, fun τ ⟨hτ0, meas, _⟩ =>
    le_certifiedThr_of_crossingMeasure ha hB hτ0 hΩc hΩs hΩB meas⟩
  obtain ⟨τ₀, hτ₀_mem⟩ := id hne
  obtain ⟨hτ₀_pos, meas₀, -, -⟩ := id hτ₀_mem
  have hTZ_pos : 0 < TZ := lt_of_lt_of_le hτ₀_pos (le_csSup hbdd hτ₀_mem)
  have hTZ_le_TB : TZ ≤ TB := csSup_le hne fun τ ⟨hτ0, meas, _⟩ =>
    le_certifiedThr_of_crossingMeasure ha hB hτ0 hΩc hΩs hΩB meas
  set T₀ : ℝ := TZ / 2 with hT₀
  have hT₀_pos : 0 < T₀ := half_pos hTZ_pos
  let σ : ℕ → ℝ := fun k => TZ - (TZ - T₀) / (k + 2)
  have hσ0 : ∀ k, T₀ ≤ σ k := fun k => by
    have : (TZ - T₀) / ((k : ℝ) + 2) ≤ TZ - T₀ :=
      div_le_self (by linarith) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    show T₀ ≤ TZ - (TZ - T₀) / (k + 2); linarith
  have hσlt : ∀ k, σ k < TZ := fun k => by
    have : 0 < (TZ - T₀) / ((k : ℝ) + 2) :=
      div_pos (by linarith) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    show TZ - (TZ - T₀) / (k + 2) < TZ; linarith
  have hσmono : Monotone σ := by
    refine monotone_nat_of_le_succ fun k => ?_
    show TZ - (TZ - T₀) / (k + 2) ≤ TZ - (TZ - T₀) / ((k + 1 : ℕ) + 2)
    have h1 : (TZ - T₀) / (((k + 1 : ℕ) : ℝ) + 2) ≤ (TZ - T₀) / (k + 2) := by
      refine div_le_div_of_nonneg_left (by linarith)
        (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) ?_
      push_cast; linarith
    linarith
  have hpick : ∀ k : ℕ, ∃ meas : SpinCrossingMeasureOn a (spinConeSlice Ω (σ k)),
      IsIntegerCounting meas.ν ∧ (P_swap = true → IsSwapInvariantMeasure meas.ν) := fun k => by
    obtain ⟨τ, hτ_mem, hστ⟩ := (lt_csSup_iff hbdd hne).1 (hσlt k)
    obtain ⟨-, meas, hint, hsw⟩ := hτ_mem
    have hsub : spinConeSlice Ω τ ⊆ spinConeSlice Ω (σ k) := fun p ⟨hpΩ, hpτ⟩ =>
      ⟨hpΩ, hστ.le.trans hpτ⟩
    exact ⟨⟨meas.ν, measure_mono_null (compl_subset_compl.2 hsub) meas.supp,
      meas.finite_laplace, meas.crossing⟩, hint, hsw⟩
  choose meas hmint hmswap using hpick
  let X : ℕ → Set (ℝ × ℝ) := fun k => spinConeSlice Ω (σ k)
  have hXc : ∀ k, IsClosed (X k) := fun k => isClosed_spinConeSlice hΩc (σ k)
  have hXa : Antitone X := fun j k hjk p ⟨hpΩ, hp⟩ => ⟨hpΩ, (hσmono hjk).trans hp⟩
  have hX0 : X 0 ⊆ spinConeB B ∩ {p : ℝ × ℝ | T₀ ≤ p.1 + p.2} := fun p ⟨hpΩ, hp⟩ =>
    ⟨hΩB hpΩ, (hσ0 0).trans hp⟩
  have hInter : (⋂ k, X k) = spinConeSlice Ω TZ := by
    refine Subset.antisymm (fun p hp => ?_) (fun p hp => mem_iInter.2 fun k => ?_)
    · have hpΩ : p ∈ Ω := (mem_iInter.1 hp 0).1
      refine ⟨hpΩ, ?_⟩
      have hall : ∀ k, σ k ≤ p.1 + p.2 := fun k => (mem_iInter.1 hp k).2
      by_contra hlt0
      have hlt : p.1 + p.2 < TZ := by simpa using hlt0
      obtain ⟨k, hk⟩ := exists_nat_gt ((TZ - T₀) / (TZ - (p.1 + p.2)))
      have hpos : 0 < TZ - (p.1 + p.2) := by linarith
      have : (TZ - T₀) / (k + 2) < TZ - (p.1 + p.2) := by
        rw [div_lt_iff₀ (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)]
        have := (div_lt_iff₀ hpos).mp hk
        nlinarith
      have h2 := hall k
      have : p.1 + p.2 < σ k := by show p.1 + p.2 < TZ - (TZ - T₀) / (k + 2); linarith
      linarith
    · exact ⟨hp.1, (hσlt k).le.trans hp.2⟩
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨meas', hfin', hlim'⟩ :=
    spin_crossing_measure_compactness_vague ha hB hT₀_pos hXc hXa hX0 meas
  have : ∀ k, IsFiniteMeasureOnCompacts (meas k).ν := fun k => (hmint k).isFiniteMeasureOnCompacts
  have : IsFiniteMeasureOnCompacts meas'.ν := hfin'
  have hmeas'_int : IsIntegerCounting meas'.ν := isIntegerCounting_of_vagueLimit hmint hlim'
  have hmeas'_swap : P_swap = true → IsSwapInvariantMeasure meas'.ν := fun hP =>
    isSwapInvariantMeasure_of_vagueLimit (fun j => hmswap j hP) hlim' hmeas'_int
  let meas'' : SpinCrossingMeasureOn a (spinConeSlice Ω TZ) :=
    ⟨meas'.ν, by rw [← hInter]; exact meas'.supp, meas'.finite_laplace, meas'.crossing⟩
  exact ⟨⟨hTZ_pos, hTZ_le_TB⟩, ⟨⟨hTZ_pos, meas'', hmeas'_int, hmeas'_swap⟩,
    fun τ hτ => le_csSup hbdd hτ⟩⟩

/-! ### Section 3: Theorem INT-4(b) (`int:obstr`(b)) -/

/-- **Theorem INT-4(b)** (`integrality.tex`, `int:obstr`(b)) on any closed swap-invariant cone
`Ω ⊆ E_B` (`c ≥ 25`, `B ≥ 0`): whenever an integer-degeneracy crossing spectrum with positive gap
exists on `Ω`, the supremal integer gap `Δ_best^ℤ(Ω)` is attained by an integer-degeneracy
crossing spectrum (`IsGreatest`), `0 < T_ℤ(Ω) ≤ T_Ω^{\mathcal B}`, and
`Δ_best^ℤ(Ω) = Δ_best^ℝ(Ω)` iff some attaining real crossing measure on `Ω(T_Ω^{\mathcal B})`
is locally finite integer-weighted atomic. Here `Δ_best^ℝ(Ω)` is `spinDeltaBestReal = a + T_Ω^{\mathcal B}`
(the certified-class threshold); its identification with the real-measure optimum is `sd:SD` (`spinDSD`),
not part of this theorem. -/
theorem int_obstr_b {a B : ℝ} (ha : 2 ≤ a) (hB : 0 ≤ B)
    {Ω : Set (ℝ × ℝ)} (hΩc : IsClosed Ω) (hΩs : IsSwapInvariantSet Ω) (hΩB : Ω ⊆ spinConeB B)
    (hneZ : (spinConstrainedIntGaps a Ω).Nonempty) :
    (0 < spinConstrainedIntThreshold a Ω ∧
      spinConstrainedIntThreshold a Ω ≤ spinCertifiedThr a Ω ∅) ∧
    IsGreatest (spinConstrainedIntGaps a Ω) (spinConstrainedIntThreshold a Ω) ∧
    ((spinDeltaBestInt a Ω = spinDeltaBestReal a Ω) ↔
      ∃ meas : SpinCrossingMeasureOn a (spinConeSlice Ω (spinCertifiedThr a Ω ∅)),
        IsIntegerCounting meas.ν) := by
  have hne' : ({τ : ℝ | 0 < τ ∧ ∃ meas : SpinCrossingMeasureOn a (spinConeSlice Ω τ),
      IsIntegerCounting meas.ν ∧ (false = true → IsSwapInvariantMeasure meas.ν)}).Nonempty := by
    obtain ⟨τ, hτ0, meas, hint⟩ := hneZ
    exact ⟨τ, hτ0, meas, hint, fun h => Bool.false_ne_true h |>.elim⟩
  obtain ⟨⟨hpos, hle⟩, hmem, hmax⟩ := spin_obstr_limit ha hB hΩc hΩs hΩB false hne'
  have hG_eq : {τ : ℝ | 0 < τ ∧ ∃ meas : SpinCrossingMeasureOn a (spinConeSlice Ω τ),
      IsIntegerCounting meas.ν ∧ (false = true → IsSwapInvariantMeasure meas.ν)} =
      spinConstrainedIntGaps a Ω := by
    ext τ; simp [spinConstrainedIntGaps]
  rw [hG_eq] at hpos hle hmem hmax
  refine ⟨⟨hpos, hle⟩, ⟨hmem, fun τ hτ => hmax hτ⟩, ?_⟩
  · unfold spinDeltaBestInt spinDeltaBestReal
    rw [add_right_inj]
    constructor
    · intro heq
      obtain ⟨-, meas, hint⟩ := hmem
      change spinConstrainedIntThreshold a Ω = spinCertifiedThr a Ω ∅ at heq
      unfold spinConstrainedIntThreshold at heq
      let meas' : SpinCrossingMeasureOn a (spinConeSlice Ω (spinCertifiedThr a Ω ∅)) :=
        ⟨meas.ν, heq ▸ meas.supp, meas.finite_laplace, meas.crossing⟩
      exact ⟨meas', hint⟩
    · rintro ⟨meas, hint⟩
      have hTB_pos : 0 < spinCertifiedThr a Ω ∅ := lt_of_lt_of_le hpos hle
      exact le_antisymm hle (hmax ⟨hTB_pos, meas, hint⟩)

/-- **Theorem INT-4(b), swap-symmetric subclass** (`integrality.tex`, `int:obstr`(b)):
within swap-invariant spectra (`IsSwapInvariantMeasure`), attainment of `Δ_best^{ℤ,sym}(Ω)`
and equality `Δ_best^{ℤ,sym}(Ω) = Δ_best^ℝ(Ω)` iff an attaining swap-invariant real crossing
measure is integer-weighted. -/
theorem int_obstr_b_sym {a B : ℝ} (ha : 2 ≤ a) (hB : 0 ≤ B)
    {Ω : Set (ℝ × ℝ)} (hΩc : IsClosed Ω) (hΩs : IsSwapInvariantSet Ω) (hΩB : Ω ⊆ spinConeB B)
    (hneZ : (spinConstrainedSymIntGaps a Ω).Nonempty) :
    (0 < spinConstrainedSymIntThreshold a Ω ∧
      spinConstrainedSymIntThreshold a Ω ≤ spinCertifiedThr a Ω ∅) ∧
    IsGreatest (spinConstrainedSymIntGaps a Ω) (spinConstrainedSymIntThreshold a Ω) ∧
    ((spinDeltaBestSymInt a Ω = spinDeltaBestReal a Ω) ↔
      ∃ meas : SpinCrossingMeasureOn a (spinConeSlice Ω (spinCertifiedThr a Ω ∅)),
        IsIntegerCounting meas.ν ∧ IsSwapInvariantMeasure meas.ν) := by
  have hne' : ({τ : ℝ | 0 < τ ∧ ∃ meas : SpinCrossingMeasureOn a (spinConeSlice Ω τ),
      IsIntegerCounting meas.ν ∧ (true = true → IsSwapInvariantMeasure meas.ν)}).Nonempty := by
    obtain ⟨τ, hτ0, meas, hint, hsw⟩ := hneZ
    exact ⟨τ, hτ0, meas, hint, fun _ => hsw⟩
  obtain ⟨⟨hpos, hle⟩, hmem, hmax⟩ := spin_obstr_limit ha hB hΩc hΩs hΩB true hne'
  have hG_eq : {τ : ℝ | 0 < τ ∧ ∃ meas : SpinCrossingMeasureOn a (spinConeSlice Ω τ),
      IsIntegerCounting meas.ν ∧ (true = true → IsSwapInvariantMeasure meas.ν)} =
      spinConstrainedSymIntGaps a Ω := by
    ext τ; simp [spinConstrainedSymIntGaps]
  rw [hG_eq] at hpos hle hmem hmax
  refine ⟨⟨hpos, hle⟩, ⟨hmem, fun τ hτ => hmax hτ⟩, ?_⟩
  · unfold spinDeltaBestSymInt spinDeltaBestReal
    rw [add_right_inj]
    constructor
    · intro heq
      obtain ⟨-, meas, hint, hsw⟩ := hmem
      change spinConstrainedSymIntThreshold a Ω = spinCertifiedThr a Ω ∅ at heq
      unfold spinConstrainedSymIntThreshold at heq
      let meas' : SpinCrossingMeasureOn a (spinConeSlice Ω (spinCertifiedThr a Ω ∅)) :=
        ⟨meas.ν, heq ▸ meas.supp, meas.finite_laplace, meas.crossing⟩
      exact ⟨meas', hint, hsw⟩
    · rintro ⟨meas, hint, hsw⟩
      have hTB_pos : 0 < spinCertifiedThr a Ω ∅ := lt_of_lt_of_le hpos hle
      exact le_antisymm hle (hmax ⟨hTB_pos, meas, hint, hsw⟩)

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.int_obstr_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_obstr_b

/-- info: 'FormalResearch.ModularBootstrap.Spin.int_obstr_b_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_obstr_b_sym

end FormalResearch.ModularBootstrap.Spin
