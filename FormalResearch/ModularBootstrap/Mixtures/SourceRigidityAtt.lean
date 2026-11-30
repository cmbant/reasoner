module

public import FormalResearch.ModularBootstrap.Mixtures.HBTheoremSeq

/-!
# Theorem R (`rig:R`) for common sources: `Att` from an upper threshold, and `(R1)`

Source: `CFT/modular_bootstrap/paper/rigidity.tex`, Hypothesis `Att` and Theorem R, for a `CommonSource` `C` and a
sequence `c_n → ∞` of weakly feasible tests `g_n` (`C.src.IsWeaklyFeasible (c_n/12) T_n g_n`) with least threshold
`t₁(g_n) = leastThreshold (g n)` (`blowup_limit.tex`).  The inputs are the source `bl:norm` results
`airy_blnorm_s_src` (`Mixtures/SourceBlnormS`), applied at the least threshold; no Proposition T is used.

* `isWeaklyFeasible_leastThreshold`: a weakly feasible source test is weakly feasible at `t₁(g)`.
* `att_of_upper_threshold_src` (the `Att`-free form, Step 0 input): if `g_n ≥ 0` on `[T_n, ∞)` with
  `T_n ≤ T_up,n` and `(T_up,n - ξ̄ c_n)/c_n^{1/3} → A_opt`, then `(t₁(g_n) - ξ̄ c_n)/c_n^{1/3} → A_opt`.
* `rig_R1_src` (`(R1)` under `Att`): the Airy coordinate of the least threshold tends to `a₁`, `s₁ := -u/β → s₁^*`,
  `Φ_n := psiS (psiTildeSrc C.src) c_n g_n → Φ_* = phiStar` locally uniformly on `ℂ`, and `γ_n → 0`.

Scope, read before use: `Φ_n` is the chart blow-up of `bl:norm` (`psiS`, Virasoro chart variable `u = -β s`), not the
affine-`b` tip functional `tipRescaleW` of `FixedWeightTip` used by `RigidityFamilyPackage`; the identification of the
two is not proved here.  `(R2)` and `(R3)` for sources (full-line functional, `L¹` tails, Hurwitz zeros) and the
`RigidityFamilyPackage` instance (which needs a source Proposition T) are not given here.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap Crossing WeightAxioms ConcreteBootstrap PoissonJensen TipFront
open FormalResearch.ModularBootstrap.Blowup FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.Special FormalResearch.SignUncertainty

/-- A weakly feasible source test is weakly feasible at its least threshold `t₁(g)`. -/
lemma isWeaklyFeasible_leastThreshold (C : CommonSource) {a T : ℝ} {g : ℝ → ℝ}
    (hg : C.src.IsWeaklyFeasible a T g) : C.src.IsWeaklyFeasible a (leastThreshold g) g :=
  ⟨hg.1, hg.2.1, hg.2.2.1, leastThreshold_tail hg.1.cont (fun t ht => hg.2.2.2 t ht)⟩

/-- `-cStar · airyZero 1 = Aopt`. -/
private lemma cStar_airyZero_eq_Aopt : -cStar * airyZero 1 = Aopt := by
  unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring

/-- **`Att` from an upper threshold, source form** (`rigidity.tex`, Step 0 input; `att_of_upper_threshold_general`
for `CommonSource`): weakly feasible tests with a threshold `T_n ∈ [0, T_up,n]` and `T_up,n` satisfying the upper
Airy bound have least threshold with `(t₁ - ξ̄ c)/c^{1/3} → A_opt`.  The lower half is `airy_blnorm_s_src` (a). -/
theorem att_of_upper_threshold_src (C : CommonSource)
    {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} {T_up : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hT_lim : Tendsto (fun n => (T_up n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 Aopt))
    (hg_up : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ T ≤ T_up n ∧ C.src.IsWeaklyFeasible (c n / 12) T (g n)) :
    Tendsto (fun n => (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop (𝓝 Aopt) := by
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  have hc12 : ∀ᶠ n in atTop, 12 * C.a₀ ≤ c n := hc.eventually (eventually_ge_atTop _)
  have hc1 : ∀ᶠ n in atTop, 1 ≤ c n := hc.eventually (eventually_ge_atTop _)
  have hle : ∀ᶠ n in atTop, (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤
      (T_up n - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) := by
    filter_upwards [hg_up, hc1] with n hn hcn
    obtain ⟨T, h0, hTup, hT⟩ := hn
    have hp : 0 < (c n) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
    exact div_le_div_of_nonneg_right (by linarith [leastThreshold_le h0 hT.2.2.2]) hp.le
  have hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c n / 12) (leastThreshold (g n)) 0 (g n) := by
    filter_upwards [hg_up, hc12] with n hn hcn
    obtain ⟨T, -, -, hT⟩ := hn
    exact isSlackFeasible_zero_of_isWeaklyFeasible C hcn (isWeaklyFeasible_leastThreshold C hT)
  have hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop,
      (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤ S_hi := by
    refine ⟨Aopt + 1, ?_⟩
    filter_upwards [hle, hT_lim.eventually (gt_mem_nhds (lt_add_one Aopt))] with n h1 h2
    linarith
  have hbl := airy_blnorm_s_src C Q (c' := c) (T := fun n => leastThreshold (g n)) (η := fun _ => 0)
    (g := g) hc tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) hsf hS
  obtain ⟨hlo, -⟩ := hbl
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := hlo (ε / 2) (half_pos hε)
  have h2 := Metric.tendsto_nhds.mp hT_lim (ε / 2) (half_pos hε)
  filter_upwards [h1, h2, hle] with n hn1 hn2 hn3
  rw [Real.dist_eq, abs_lt] at hn2 ⊢
  rw [cStar_airyZero_eq_Aopt] at hn1
  constructor <;> linarith

/-- The Airy integral of the profile: `∫ ‖localExtremalC‖ = ∫ ‖airyExtremal‖` (copy of a private lemma). -/
private lemma integral_norm_localExtremalC_rig :
    (∫ s : ℝ, ‖localExtremalC (s : ℂ)‖) = ∫ u : ℝ, ‖airyExtremal (u : ℂ)‖ := by
  have hnorm_s : ∀ s : ℝ, ‖localExtremalC (s : ℂ)‖ =
      betaTip * ‖airyExtremal ((-betaTip * s : ℝ) : ℂ)‖ := by
    intro s
    unfold localExtremalC
    rw [show -(betaTip : ℂ) * (s : ℂ) = ((-betaTip * s : ℝ) : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos betaTip_pos]
  simp_rw [hnorm_s, integral_const_mul, Measure.integral_comp_mul_left
    (fun u : ℝ => ‖airyExtremal (u : ℂ)‖) (-betaTip)]
  rw [abs_inv, abs_neg, abs_of_pos betaTip_pos, smul_eq_mul]
  have hp : betaTip ≠ 0 := betaTip_pos.ne'
  field_simp

/-- `profileMass airyExtremal = 2 L_*`. -/
lemma profileMass_airyExtremal : profileMass airyExtremal = 2 * LStar := by
  unfold profileMass
  rw [LStar_eq_half_norm_integral, integral_norm_localExtremalC_rig]
  ring

/-- The normalised Airy profile in the `s`-variable is `Φ_* = phiStar`. -/
lemma normProfileS_airyExtremal_eq_phiStar : normProfileS airyExtremal = phiStar := by
  funext s
  unfold normProfileS normProfile phiStar localExtremalC
  rw [profileMass_airyExtremal]
  push_cast
  ring

/-- **`(R1)` under `Att`, source form** (`rigidity.tex`, Theorem R (R1); chart blow-up `psiS` of `bl:norm`).
For a common source and weakly feasible tests `g_n` at `c_n → ∞` with `Att`:
the Airy coordinate of the least threshold tends to `airyZero 1`, hence `s₁ → s1`;
`Φ_n = psiS (psiTildeSrc C.src) c_n g_n → phiStar` locally uniformly on `ℂ`; and `γ_n → 0`. -/
theorem rig_R1_src (C : CommonSource)
    {c : ℕ → ℝ} {g : ℕ → ℝ → ℝ} (hc : Tendsto c atTop atTop)
    (hwf : ∀ᶠ n in atTop, ∃ T : ℝ, 0 ≤ T ∧ C.src.IsWeaklyFeasible (c n / 12) T (g n))
    (hAtt : Tendsto (fun n => (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3)) atTop
      (𝓝 Aopt)) :
    Tendsto (fun n => uAiry (c n) (leastThreshold (g n))) atTop (𝓝 (airyZero 1)) ∧
    Tendsto (fun n => -uAiry (c n) (leastThreshold (g n)) / betaTip) atTop (𝓝 s1) ∧
    TendstoLocallyUniformlyOn (fun n => psiS (psiTildeSrc C.src) (c n) (g n)) phiStar atTop univ ∧
    Tendsto (fun n => C.src.gVac (c n / 12) (g n) / (2 * π * C.src.cardyNorm (c n / 12) (g n)))
      atTop (𝓝 0) := by
  obtain ⟨Q⟩ := LemmaQSrcData.nonempty C
  have hc12 : ∀ᶠ n in atTop, 12 * C.a₀ ≤ c n := hc.eventually (eventually_ge_atTop _)
  have hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c n / 12) (leastThreshold (g n)) 0 (g n) := by
    filter_upwards [hwf, hc12] with n hn hcn
    obtain ⟨T, -, hT⟩ := hn
    exact isSlackFeasible_zero_of_isWeaklyFeasible C hcn (isWeaklyFeasible_leastThreshold C hT)
  have hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop,
      (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤ S_hi :=
    ⟨Aopt + 1, hAtt.eventually (gt_mem_nhds (lt_add_one Aopt)) |>.mono fun n h => h.le⟩
  have hbl := airy_blnorm_s_src C Q (c' := c) (T := fun n => leastThreshold (g n)) (η := fun _ => 0)
    (g := g) hc tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) hsf hS
  have hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (leastThreshold (g n) - xiBar * c n) / (c n) ^ ((1 : ℝ) / 3) ≤ -cStar * airyZero 1 + ε := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hAtt ε hε] with n hn
    rw [Real.dist_eq] at hn
    rw [cStar_airyZero_eq_Aopt]
    linarith [(abs_lt.mp hn).2]
  obtain ⟨-, hup'⟩ := hbl
  obtain ⟨-, huA, hunif, -, -, hvac, -⟩ := hup' hup
  have hs1 : -airyZero 1 / betaTip = s1 := by
    unfold s1 sNode; rw [abs_of_neg (airyZero_neg 1)]
  refine ⟨huA, ?_, ?_, ?_⟩
  · have h := huA.neg.div_const betaTip
    rw [hs1] at h
    exact h
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨m, hm⟩ := exists_nat_gt r
    have h := hunif m
    rw [normProfileS_airyExtremal_eq_phiStar] at h
    exact h.mono (hr.trans (Metric.closedBall_subset_closedBall (by linarith)))
  · have hfun : (fun n => C.src.gVac (c n / 12) (g n) / (2 * π * C.src.cardyNorm (c n / 12) (g n))) =
        fun n => -((C.src.cardyNorm (c n / 12) (g n))⁻¹ *
          ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c n / 12) t) := by
      funext n
      rw [show C.src.gVac (c n / 12) (g n) =
          -2 * π * ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c n / 12) t from rfl]
      by_cases hM : C.src.cardyNorm (c n / 12) (g n) = 0
      · simp [hM]
      · field_simp
    rw [hfun]
    simpa using hvac.neg

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.att_of_upper_threshold_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms att_of_upper_threshold_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.rig_R1_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rig_R1_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.normProfileS_airyExtremal_eq_phiStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normProfileS_airyExtremal_eq_phiStar

end FormalResearch.ModularBootstrap.Mixtures
