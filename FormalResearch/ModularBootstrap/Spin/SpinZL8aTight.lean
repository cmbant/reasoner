module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL8aSpin

/-!
# SPIN-Z Part L (L.8a, step 3): tightness, vanishing `B_eff`/`Φ_vac`, spin concentration and energy tightness (`spinnotes:L8a`)

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Corollary L.8a
(`spinnotes:L8a`), paragraph 4 of the proof (lines 1450–1488).

Given a moving-cutoff feasible sequence `L8MovingFeasible u₁ s` with `u₁ n → a₁` and `C₁ ≤ s.C1`,
along any convergent subsequence `𝓗 (θ m) → f` (`f = c • airyExtremal`, `∫ Re f = 0`), the
retention cutoff `p_{n,R} = χ_{|j|} 1_{|ũ| ≤ R}` (`l8aRetain`) satisfies:
- `∫_{t ≤ 10a} p_{n,R} H_n dν̃_V → 2 ∫_{-R}^R Re f`;
- the omitted negative mass `∫_{t ≤ 10a} (1 - p_{n,R}) (H_n)_- dν̃_V` is at most
  `C e^{-c R^{3/2}} + o(1)` via `l8_slice_omitted_neg_le`;
- hence `limsup ∫_{t ≤ 10a} (1 - p_{n,R}) |H_n| dν̃_V ≤ -2 ∫_{-R}^R Re f + 2 C e^{-c R^{3/2}}`,
  which tends to `0` as `R → ∞`.

Upgrading from subsequences to the full sequence via `L8RowFacts.exists_subseq_limit` yields:
- omitted-mass tightness (`l8a_omitted_abs_tight`), `∫_{t ≤ 10a} H_n dν̃_V → 0`,
  `∫_{t ≤ 10a} |H_n| dν̃_V → 1`;
- via the `spinnotes:L5` norm errors (`spinZ_eqL28_shift_integral`, `spinZ_diffV_le`) and
  `spinZ_muRef_pairing_full` + `spinZ_eqL17`: `∫ |Φ_n| dB_eff → 0`, `∫_{t > 10a} |Φ_n| dν_V → 0`,
  `∫ Φ_n dν_V → 0`, `∫ (Φ_n)_± dν_V → 1/2`, and `Φ_{n,vac} → 0`;
- global spin concentration `∫_{|p.1 - p.2| ≥ η a^{2/3}} |Φ_n| dμ_+ → 0` for every `η > 0`
  (combining `spinZ_L8a_local_spin_vanish` with `2δ < η · airyEpsConst` and omitted-mass
  tightness);
- energy tightness `lim_{R→∞} limsup_{n→∞} ∫_{|κ_* a - (p.1 + p.2)| > R s_a} |Φ_n| dμ_+ = 0`.
-/

@[expose] public section

open Real Complex Filter Topology Metric Set MeasureTheory Finset
open scoped Real ComplexConjugate ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.Special
open FormalResearch.ModularBootstrap.Integrality.Lattice

/-! ### Section 1: Retention window `p_{n,R}` and elementary helpers -/

/-- The `t ≤ 10a` energy half-space `{p | p.1 + p.2 ≤ 10 a}`. -/
def l8aS10 (a : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a}

/-- The shifted test function `H_n = nuTildeHn a_n (spinEvalT Φ_n) N_n μ_n`. -/
noncomputable def l8aHn (s : L8Seq) (n : ℕ) : ℝ × ℝ → ℝ :=
  nuTildeHn (s.a n) (spinEvalT (s.Φ n)) (s.N n) (s.μ n)

/-- The energy-spin retention window `W_{a,R,J₁} = {p | t ∈ [κ_* a - s_a R, κ_* a + s_a R], |j| ≤ J₁}`
matching `SpinZL8Slices` (`spinnotes:L8a`, line 1452). -/
def l8aWindow (a R : ℝ) (J₁ : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 + p.2 ∈ Icc (kappaStar * a - airyScale a * R)
      (kappaStar * a - airyScale a * (-R)) ∧ |p.1 - p.2| ≤ (J₁ : ℝ)}

/-- The retention weight `p_{n,R}(p) = χ_{|j|} 1_{|ũ| ≤ R}` (`spinnotes:L8a`, line 1452). -/
noncomputable def l8aRetain (C₁ a R : ℝ) : ℝ × ℝ → ℝ :=
  (l8aWindow a R (2 * airyJMax C₁ a)).indicator
    (fun p => airyChi C₁ a (round (p.1 - p.2)).natAbs)

lemma measurableSet_l8aS10 (a : ℝ) : MeasurableSet (l8aS10 a) :=
  measurableSet_le (measurable_fst.add measurable_snd) measurable_const

lemma measurableSet_l8aWindow (a R : ℝ) (J₁ : ℕ) : MeasurableSet (l8aWindow a R J₁) :=
  ((measurable_fst.add measurable_snd) measurableSet_Icc).inter
    (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
      measurable_const)

lemma measurable_l8aRetain (C₁ a R : ℝ) : Measurable (l8aRetain C₁ a R) := by
  have hr : Measurable (fun p : ℝ × ℝ => round (p.1 - p.2)) := by
    simp only [round_eq]
    exact Int.measurable_floor.comp ((measurable_fst.sub measurable_snd).add_const _)
  have hχ : Measurable (fun p : ℝ × ℝ => airyChi C₁ a (round (p.1 - p.2)).natAbs) :=
    (Measurable.of_discrete (f := fun k : ℤ => airyChi C₁ a k.natAbs)).comp hr
  exact hχ.indicator (measurableSet_l8aWindow a R (2 * airyJMax C₁ a))

lemma l8aRetain_nonneg (C₁ a R : ℝ) (p : ℝ × ℝ) : 0 ≤ l8aRetain C₁ a R p := by
  unfold l8aRetain
  by_cases hp : p ∈ l8aWindow a R (2 * airyJMax C₁ a)
  · simp [Set.indicator_of_mem hp, airyChi_nonneg]
  · simp [Set.indicator_of_notMem hp]

lemma l8aRetain_le_one (C₁ a R : ℝ) (p : ℝ × ℝ) : l8aRetain C₁ a R p ≤ 1 := by
  unfold l8aRetain
  by_cases hp : p ∈ l8aWindow a R (2 * airyJMax C₁ a)
  · simp [Set.indicator_of_mem hp, airyChi_le_one]
  · simp [Set.indicator_of_notMem hp]

lemma l8aRetain_mono {C₁ a R₁ R₂ : ℝ} (ha : 0 < a) (hR : R₁ ≤ R₂) (p : ℝ × ℝ) :
    l8aRetain C₁ a R₁ p ≤ l8aRetain C₁ a R₂ p := by
  unfold l8aRetain
  by_cases hp : p ∈ l8aWindow a R₁ (2 * airyJMax C₁ a)
  · have hs : 0 < airyScale a := airyScale_pos ha
    have hp2 : p ∈ l8aWindow a R₂ (2 * airyJMax C₁ a) := by
      refine ⟨⟨?_, ?_⟩, hp.2⟩
      · have := mul_le_mul_of_nonneg_left hR hs.le
        linarith [hp.1.1]
      · have := mul_le_mul_of_nonneg_left hR hs.le
        linarith [hp.1.2]
    rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp2]
  · rw [Set.indicator_of_notMem hp]
    exact l8aRetain_nonneg C₁ a R₂ p

lemma l8aRetain_eq_zero_of_energy_gt {C₁ a R : ℝ} {p : ℝ × ℝ}
    (hgt : R * airyScale a < |kappaStar * a - (p.1 + p.2)|) :
    l8aRetain C₁ a R p = 0 := by
  unfold l8aRetain
  apply Set.indicator_of_notMem
  intro hp
  have h1 : kappaStar * a - airyScale a * R ≤ p.1 + p.2 := hp.1.1
  have h2 : p.1 + p.2 ≤ kappaStar * a - airyScale a * (-R) := hp.1.2
  have habs : |kappaStar * a - (p.1 + p.2)| ≤ R * airyScale a :=
    abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- `ν̃_V`-almost everywhere, `|p.1 - p.2| = (round (p.1 - p.2)).natAbs`. -/
lemma ae_nuTildeV_abs_sub_eq_round (a : ℝ) :
    ∀ᵐ p ∂(nuTildeV a), |p.1 - p.2| = ((round (p.1 - p.2)).natAbs : ℝ) := by
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - p.2| ≠ ((round (p.1 - p.2)).natAbs : ℝ)}
  have hr : Measurable (fun p : ℝ × ℝ => round (p.1 - p.2)) := by
    simp only [round_eq]
    exact Int.measurable_floor.comp ((measurable_fst.sub measurable_snd).add_const _)
  have hSm : MeasurableSet S := by
    have h1 : Measurable (fun p : ℝ × ℝ => |p.1 - p.2|) :=
      continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)
    have h2 : Measurable (fun p : ℝ × ℝ => ((round (p.1 - p.2)).natAbs : ℝ)) :=
      (Measurable.of_discrete (f := fun k : ℤ => (k.natAbs : ℝ))).comp hr
    exact (measurableSet_eq_fun h1 h2).compl
  rw [ae_iff]
  change nuTildeV a S = 0
  rw [← lintegral_indicator_one hSm, lintegral_nuTildeV a (measurable_one.indicator hSm)]
  refine tsum_eq_zero_iff.2 fun J => ?_
  refine (setLIntegral_congr_fun measurableSet_Ioi fun E _ => ?_).trans lintegral_zero
  have hsub : (sliceMap J E).1 - (sliceMap J E).2 = (J : ℝ) := by
    unfold sliceMap; ring
  have hnot : sliceMap J E ∉ S := by
    simp only [S, Set.mem_ofPred_eq, not_not, hsub, round_intCast]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  simp [Set.indicator_of_notMem hnot]

/-- Subsequence-to-full-sequence convergence in `ℝ`: if every strictly monotone subsequence has
a further subsequence converging to `L`, then the whole sequence converges to `L`. -/
lemma tendsto_of_subseq_subseq {x : ℕ → ℝ} {L : ℝ}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun m => x (φ (ψ m))) atTop (𝓝 L)) :
    Tendsto x atTop (𝓝 L) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ε ≤ dist (x n) L := hfreq
  choose next hnext_ge hnext_dist using hex
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    show φ k < next (φ k + 1)
    exact Nat.lt_of_succ_le (hnext_ge (φ k + 1))
  have hφ_dist : ∀ k, ε ≤ dist (x (φ k)) L := fun k => by
    cases k with
    | zero => exact hnext_dist 0
    | succ k => exact hnext_dist (φ k + 1)
  obtain ⟨ψ, -, hlim⟩ := h φ hφ
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hlim) ε hε
  linarith [hM M le_rfl, hφ_dist (ψ M)]

/-- Subsequence-to-full-sequence tightness for a family `F n R` eventually antitone in `R`:
if along every convergent-subsequence extraction `F (φ (ψ m)) R` can be made `≤ ε` for large `R`
and large `m`, then `∀ ε > 0, ∃ R₀, ∀ R ≥ R₀, ∀ᶠ n, F n R ≤ ε`. -/
lemma tight_of_subseq_subseq {F : ℕ → ℝ → ℝ}
    (hanti : ∀ᶠ n in atTop, ∀ {R₁ R₂ : ℝ}, R₁ ≤ R₂ → F n R₂ ≤ F n R₁)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ m in atTop,
        F (φ (ψ m)) R ≤ ε) :
    ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ n in atTop, F n R ≤ ε := by
  intro ε hε
  obtain ⟨N_anti, hN_anti⟩ := eventually_atTop.1 hanti
  by_contra hnot
  push Not at hnot
  have hfreq : ∀ k : ℕ, ∀ N : ℕ, ∃ n : ℕ, max N N_anti ≤ n ∧ ε < F n (k : ℝ) := by
    intro k N
    obtain ⟨R, hRk, hinf⟩ := hnot (k : ℝ)
    rw [Filter.frequently_atTop] at hinf
    obtain ⟨n, hnN, hFn⟩ := hinf (max N N_anti)
    exact ⟨n, hnN, lt_of_lt_of_le hFn (hN_anti n ((le_max_right N N_anti).trans hnN) hRk)⟩
  let step : ℕ → ℕ → ℕ := fun k N => (hfreq k N).choose
  let φ : ℕ → ℕ := Nat.rec (step 0 0) (fun k prev => step (k + 1) (prev + 1))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    show φ k < step (k + 1) (φ k + 1)
    exact Nat.lt_of_succ_le ((le_max_left (φ k + 1) N_anti).trans
      (hfreq (k + 1) (φ k + 1)).choose_spec.1)
  have hφ_ge : ∀ k, N_anti ≤ φ k := fun k => by
    cases k with
    | zero => exact (le_max_right 0 N_anti).trans (hfreq 0 0).choose_spec.1
    | succ k => exact (le_max_right (φ k + 1) N_anti).trans (hfreq (k + 1) (φ k + 1)).choose_spec.1
  have hφ_gt : ∀ k, ε < F (φ k) (k : ℝ) := fun k => by
    cases k with
    | zero => exact (hfreq 0 0).choose_spec.2
    | succ k => exact (hfreq (k + 1) (φ k + 1)).choose_spec.2
  obtain ⟨ψ, hψ, htight⟩ := h φ hφ
  obtain ⟨R₀, hR₀⟩ := htight (ε / 2) (half_pos hε)
  set R : ℝ := max R₀ 0
  have hR_ge : R₀ ≤ R := le_max_left _ _
  have hψ_top : Tendsto (fun m => (ψ m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  have hev := (hR₀ R hR_ge).and (hψ_top.eventually_ge_atTop R)
  obtain ⟨m, hm1, hm2⟩ := hev.exists
  have hle : F (φ (ψ m)) (ψ m : ℝ) ≤ F (φ (ψ m)) R :=
    hN_anti (φ (ψ m)) (hφ_ge (ψ m)) hm2
  linarith [hφ_gt (ψ m), hle, hm1]

/-- For an integrable real function `g`, `∫_{-R}^R g → ∫_ℝ g` as `R → ∞`. -/
lemma tendsto_intervalIntegral_symm_of_integrable {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ x in (-R)..R, g x) atTop (𝓝 (∫ x : ℝ, g x)) := by
  have heq : ∀ᶠ R : ℝ in atTop, ∫ x in (-R)..R, g x = ∫ x : ℝ, (Ioc (-R) R).indicator g x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_indicator measurableSet_Ioc]
  refine (tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖) ?_ ?_ hg.norm ?_).congr'
    (heq.mono fun R hR => hR.symm)
  · exact Eventually.of_forall fun R => hg.aestronglyMeasurable.indicator measurableSet_Ioc
  · exact Eventually.of_forall fun R => ae_of_all _ fun x => by
      by_cases hx : x ∈ Ioc (-R) R
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
  · refine ae_of_all _ fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop |x|] with R hR
    have hx : x ∈ Ioc (-R) R := ⟨by linarith [(abs_lt.1 hR).1], (abs_lt.1 hR).2.le⟩
    exact (Set.indicator_of_mem hx g).symm

/-- `eq:L28` shift error, `ν̃_V - ν_V` error, and `eq:L17` `|σ_err|` error all vanish along any
`L8MovingFeasible` sequence (`spinnotes:L5`, `spinnotes:L3`). -/
lemma l8a_L5_errors {u₁ : ℕ → ℝ} {s : L8Seq} (hfs : L8MovingFeasible u₁ s) :
    Tendsto (fun n => ∫ p in l8aS10 (s.a n),
        |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV (s.a n))) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p, |spinEvalT (s.Φ n) p| ∂(diffV (s.a n))) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p, |spinEvalT (s.Φ n) p| ∂(sigmaErrAbs (s.a n))) atTop (𝓝 0) := by
  obtain ⟨a₀_sh, C_sh, hC_sh, hsh⟩ := spinZ_eqL28_shift_integral
  obtain ⟨C_d, a₀_d, hC_d, -, hdiff⟩ := spinZ_diffV_le
  obtain ⟨C4, hC4, hL17⟩ := spinZ_eqL17
  have hinv42 : Tendsto (fun n => (s.a n ^ 42)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 42 ≠ 0))).comp hfs.tendsto_a
  have hdiff_tendsto : Tendsto (fun n => ∫ p, |spinEvalT (s.Φ n) p| ∂(diffV (s.a n))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hinv42.const_mul C_d)
      (Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards [hfs.tendsto_a.eventually_ge_atTop a₀_d] with n ha
    have hd := hdiff (s.a n) ha (hfs.test n)
    rw [hfs.mass_eq n, mul_one] at hd
    have hmeas : Measurable (fun p => |spinEvalT (s.Φ n) p|) :=
      continuous_abs.measurable.comp (continuous_spinEvalT (hfs.test n)).measurable
    have hint : Integrable (fun p => |spinEvalT (s.Φ n) p|) (diffV (s.a n)) := by
      refine integrable_of_lintegral_ofReal_lt hmeas ?_
      simpa only [abs_abs] using lt_of_le_of_lt hd ENNReal.ofReal_lt_top
    exact real_integral_le_of_lintegral hint (fun _ => abs_nonneg _) (by positivity) hd
  have hsh_tendsto : Tendsto (fun n => ∫ p in l8aS10 (s.a n),
        |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV (s.a n))) atTop (𝓝 0) := by
    have hup : Tendsto (fun n => C_sh * (s.a n ^ 42)⁻¹ * (1 + C_d * (s.a n ^ 42)⁻¹)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => C_sh * (s.a n ^ 42)⁻¹) atTop (𝓝 0) := by
        simpa using hinv42.const_mul C_sh
      have h2 : Tendsto (fun n => 1 + C_d * (s.a n ^ 42)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (hinv42.const_mul C_d)
      simpa using h1.mul h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards [hfs.tendsto_a.eventually_ge_atTop (max a₀_sh a₀_d)] with n hage
    have ha_sh : a₀_sh ≤ s.a n := (le_max_left _ _).trans hage
    have ha_d : a₀_d ≤ s.a n := (le_max_right _ _).trans hage
    have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
    have hF_meas : Measurable (spinEvalT (s.Φ n)) := (continuous_spinEvalT (hfs.test n)).measurable
    have hswap : ∀ x y : ℝ, spinEvalT (s.Φ n) (y, x) = spinEvalT (s.Φ n) (x, y) :=
      fun x y => (spinEvalT_swap (hfs.test n) x y).symm
    have h1 := hsh (s.a n) ha_sh (spinEvalT (s.Φ n)) hF_meas hswap
    have hd := hdiff (s.a n) ha_d (hfs.test n)
    rw [hfs.mass_eq n, mul_one] at hd
    have hF_mu : Integrable (fun p => |spinEvalT (s.Φ n) p|) (muPlus (s.a n)) :=
      ((spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)).2.1
    have hnuV_le : ∫⁻ p, ENNReal.ofReal |spinEvalT (s.Φ n) p| ∂(nuV (s.a n)) ≤ ENNReal.ofReal 1 := by
      have hle_m : nuV (s.a n) ≤ muPlus (s.a n) := Measure.le_add_right le_rfl
      calc ∫⁻ p, ENNReal.ofReal |spinEvalT (s.Φ n) p| ∂(nuV (s.a n))
          ≤ ∫⁻ p, ENNReal.ofReal |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n)) :=
            lintegral_mono' hle_m le_rfl
        _ = ENNReal.ofReal (∫ p, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n))) :=
            (ofReal_integral_eq_lintegral_ofReal hF_mu (Eventually.of_forall fun _ => abs_nonneg _)).symm
        _ = ENNReal.ofReal 1 := by rw [hfs.mass_eq n]
    have htilde_le : ∫⁻ p, ENNReal.ofReal |spinEvalT (s.Φ n) p| ∂(nuTildeV (s.a n)) ≤
        ENNReal.ofReal (1 + C_d * (s.a n ^ 42)⁻¹) := by
      rw [nuTildeV_eq_add ha2, lintegral_add_measure, ENNReal.ofReal_add zero_le_one (by positivity)]
      exact add_le_add hnuV_le hd
    have hlint : ∫⁻ p in l8aS10 (s.a n), ENNReal.ofReal |l8aHn s n p - spinEvalT (s.Φ n) p|
          ∂(nuTildeV (s.a n)) ≤
        ENNReal.ofReal (C_sh * (s.a n ^ 42)⁻¹ * (1 + C_d * (s.a n ^ 42)⁻¹)) := by
      have hEqH : l8aHn s n = nuTildeHn (s.a n) (spinEvalT (s.Φ n))
          (6 * nuTildeK (s.a n)) (3 * nuTildeK (s.a n)) := by
        unfold l8aHn; rw [hfs.N_eq n, hfs.μ_eq n]
      rw [hEqH]
      calc ∫⁻ p in l8aS10 (s.a n),
              ENNReal.ofReal |nuTildeHn (s.a n) (spinEvalT (s.Φ n)) (6 * nuTildeK (s.a n))
                (3 * nuTildeK (s.a n)) p - spinEvalT (s.Φ n) p| ∂(nuTildeV (s.a n))
          ≤ ENNReal.ofReal (C_sh * (s.a n ^ 42)⁻¹) *
              ∫⁻ q in {q : ℝ × ℝ | q.1 + q.2 ≤ 10 * s.a n +
                  2 * ((6 * nuTildeK (s.a n) + 3 * nuTildeK (s.a n) : ℕ) : ℝ)},
                ENNReal.ofReal |spinEvalT (s.Φ n) q| ∂(nuTildeV (s.a n)) := h1
        _ ≤ ENNReal.ofReal (C_sh * (s.a n ^ 42)⁻¹) *
              ENNReal.ofReal (1 + C_d * (s.a n ^ 42)⁻¹) := by
            gcongr; exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans htilde_le
        _ = ENNReal.ofReal (C_sh * (s.a n ^ 42)⁻¹ * (1 + C_d * (s.a n ^ 42)⁻¹)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
    have hmeas_sub : Measurable (fun p => |l8aHn s n p - spinEvalT (s.Φ n) p|) :=
      continuous_abs.measurable.comp ((measurable_nuTildeHn _ _ _ hF_meas).sub hF_meas)
    have hint : Integrable (fun p => |l8aHn s n p - spinEvalT (s.Φ n) p|)
        ((nuTildeV (s.a n)).restrict (l8aS10 (s.a n))) := by
      refine integrable_of_lintegral_ofReal_lt hmeas_sub ?_
      simpa only [abs_abs] using lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
    exact real_integral_le_of_lintegral hint (fun _ => abs_nonneg _) (by positivity) hlint
  have hsig_tendsto : Tendsto (fun n => ∫ p, |spinEvalT (s.Φ n) p| ∂(sigmaErrAbs (s.a n)))
      atTop (𝓝 0) := by
    obtain ⟨A17, K17, hK17, hdec17⟩ := decay_L17
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hinv42.const_mul (C4 * K17))
      (Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards [hfs.tendsto_a.eventually_ge_atTop A17] with n hA
    have h1 := (hL17 (hfs.a_ge n) (hfs.test n)).2
    rw [hfs.mass_eq n, mul_one] at h1
    have h2 := hdec17 (s.a n) hA
    calc ∫ p, |spinEvalT (s.Φ n) p| ∂(sigmaErrAbs (s.a n))
        ≤ C4 * s.a n ^ 3 * Real.exp (-17 * √(s.a n)) := h1
      _ = C4 * (s.a n ^ 3 * Real.exp (-17 * √(s.a n))) := by ring
      _ ≤ C4 * (K17 * (s.a n ^ 42)⁻¹) := mul_le_mul_of_nonneg_left h2 hC4.le
      _ = C4 * K17 * (s.a n ^ 42)⁻¹ := by ring
  exact ⟨hsh_tendsto, hdiff_tendsto, hsig_tendsto⟩

/-! ### Section 2: Omitted negative mass and window signed integral (`spinnotes:L8a`, lines 1450–1467) -/

/-- **Omitted negative-mass bound on `{t ≤ 10 a}` (`spinnotes:L8a`, lines 1460–1461):**
for any `C₁ ≤ s.C1`, `u₁ n → a₁`, and `L8MovingFeasible u₁ s`, there exist `C_omit, c_omit > 0`
such that for every `R ≥ |a₁| + 2` and `ε > 0`, eventually in `n`,
`∫_{t ≤ 10a} (1 - p_{n,R}) max (-H_n) 0 dν̃_V ≤ C_omit * exp (-c_omit * R^{3/2}) + ε`. -/
lemma l8a_omitted_neg_bound (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    {u₁ : ℕ → ℝ} {M K₁ C₁ C_L6 a_L6 : ℝ}
    (hu₁ : ∀ᶠ n in atTop, |u₁ n| ≤ M)
    (hK₁ : 0 < K₁) (hC₁ : 0 < C₁) (hC_L6 : 0 < C_L6)
    (hloc : ∀ {a : ℝ}, a_L6 ≤ a →
      ∀ {T : ℝ}, |T - kappaStar * a| ≤ (airyScaleFactor * M) * a ^ (1 / 3 : ℝ) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      (∀ p : ℝ × ℝ, p ∈ narOmega → T ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) →
      -(a ^ 42)⁻¹ ≤ spinPhiVac a Φ →
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) = 1 →
        ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T ∧
            ¬ (|p.1 - p.2| ≤ (airyJMax C₁ a : ℝ) ∧
                kappaStar * a - K₁ * a ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) ≤ p.1 + p.2)},
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a) ≤ ENNReal.ofReal (C_L6 * (a ^ 20)⁻¹))
    {s : L8Seq} (hsC1 : s.C1 = C₁) (hfs : L8MovingFeasible u₁ s) :
    ∃ C_omit c_omit : ℝ, 0 < C_omit ∧ 0 < c_omit ∧
      ∀ R : ℝ, max 1 M ≤ R → ∀ ε > 0, ∀ᶠ n in atTop,
        ∫ p in l8aS10 (s.a n), (1 - l8aRetain s.C1 (s.a n) R p) *
            max (-l8aHn s n p) 0 ∂(nuTildeV (s.a n)) ≤
          C_omit * Real.exp (-c_omit * R ^ (3 / 2 : ℝ)) + ε := by
  have hsf : 0 < airyScaleFactor := by
    unfold airyScaleFactor
    exact mul_pos cStar_pos (Real.rpow_pos_of_pos (by norm_num) _)
  set K₂ : ℝ := K₁ / airyScaleFactor with hK₂_def
  have hK₂ : 0 < K₂ := div_pos hK₁ hsf
  obtain ⟨a_L5, C_L5, hC_L5, ha_L5, hL5⟩ := spinZ_L5_eqL28 E
  obtain ⟨a_c, _, ha_c, _, hCardy⟩ := cardySliceRatio_window_bounds hC₁ hK₂
  obtain ⟨_, _, hpart4⟩ := spinZ_L7_part4 E' hK₂ hC₁
  obtain ⟨a_lobe, C_lobe, _, _, c6, ha_lobe, hC_lobe, _, _, hc6, hP4⟩ := hpart4 le_rfl
  refine ⟨4 * C_lobe, c6, by positivity, hc6, fun R hR ε hε => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left 1 M).trans hR
  have hRM : M ≤ R := (le_max_right 1 M).trans hR
  have hR_pos : 0 < R := by linarith
  have hlogR : ∀ᶠ a : ℝ in atTop, R ≤ K₂ * (Real.log a) ^ (2 / 3 : ℝ) :=
    eventually_le_log_rpow K₂ R hK₂
  have hT_bd : ∀ᶠ a : ℝ in atTop, airyScale a * M ≤ (1 / 100 : ℝ) * a := by
    have hsm := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3)
      (airyScaleFactor * M) (1 / 100 : ℝ) (by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsm] with a ha h
    have hsc : airyScale a = airyScaleFactor * a ^ (1 / 3 : ℝ) := by
      unfold airyScale airyScaleFactor
      rw [Real.mul_rpow (by norm_num) ha.le, mul_assoc]
    rw [hsc]
    have hpow : a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ)) * a := by
      calc a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ) + 1) := by congr 1; norm_num
        _ = a ^ (-(2 / 3 : ℝ)) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
        _ = a ^ (-(2 / 3 : ℝ)) * a := by rw [Real.rpow_one]
    calc airyScaleFactor * a ^ (1 / 3 : ℝ) * M
        = (a ^ (-(2 / 3 : ℝ)) * (airyScaleFactor * M)) * a := by rw [hpow]; ring
      _ ≤ (1 / 100 : ℝ) * a := mul_le_mul_of_nonneg_right h ha.le
  have herr_tendsto : Tendsto (fun a : ℝ => C_L5 * (a ^ 42)⁻¹ + C_L6 * (a ^ 20)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ => C_L5 * (a ^ 42)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 42 ≠ 0))).const_mul C_L5
    have h2 : Tendsto (fun a : ℝ => C_L6 * (a ^ 20)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 20 ≠ 0))).const_mul C_L6
    simpa using h1.add h2
  have herr_small : ∀ᶠ a : ℝ in atTop, C_L5 * (a ^ 42)⁻¹ + C_L6 * (a ^ 20)⁻¹ ≤ ε :=
    herr_tendsto.eventually (ge_mem_nhds hε)
  set a_min : ℝ := max (max (max a_L5 a_L6) (max a_c a_lobe)) (Real.exp 1)
  filter_upwards [hfs.tendsto_a.eventually_ge_atTop a_min,
      hfs.tendsto_a.eventually hlogR, hfs.tendsto_a.eventually hT_bd,
      hfs.tendsto_a.eventually eventually_nuTilde_shifts,
      hfs.tendsto_a.eventually herr_small, hu₁] with n hage hRhi hTn hsh herr hn
  have haL5 : a_L5 ≤ s.a n :=
    (((le_max_left a_L5 a_L6).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hage
  have haL6 : a_L6 ≤ s.a n :=
    (((le_max_right a_L5 a_L6).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hage
  have hac : a_c ≤ s.a n :=
    (((le_max_left a_c a_lobe).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hage
  have halobe : a_lobe ≤ s.a n :=
    (((le_max_right a_c a_lobe).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hage
  have hae : Real.exp 1 ≤ s.a n := (le_max_right _ _).trans hage
  have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
  have ha0 : 0 < s.a n := by linarith
  have hRu1 : -R ≤ u₁ n := by linarith [(abs_le.1 hn).1]
  set a := s.a n
  set T := kappaStar * a - airyScale a * u₁ n
  set u_hi := K₂ * (Real.log a) ^ (2 / 3 : ℝ)
  set J_max := airyJMax C₁ a
  set J₁ := 2 * J_max
  have hs_pos : 0 < airyScale a := airyScale_pos ha0
  have hsc : airyScale a = airyScaleFactor * a ^ (1 / 3 : ℝ) := by
    unfold airyScale airyScaleFactor
    rw [Real.mul_rpow (by norm_num) ha0.le, mul_assoc]
  have hElo_eq : airyScale a * u_hi = K₁ * a ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) := by
    dsimp only [u_hi]; rw [hsc, hK₂_def]; field_simp [hsf.ne']
  have hT_le : T ≤ (kappaStar + 1 / 100) * a := by
    have h1 : airyScale a * (-u₁ n) ≤ airyScale a * M :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hn).1]) hs_pos.le
    dsimp only [T]; linarith
  have hT_abs : |T - kappaStar * a| ≤ (airyScaleFactor * M) * a ^ (1 / 3 : ℝ) := by
    have h1 : T - kappaStar * a = -(airyScale a * u₁ n) := by dsimp only [T]; ring
    rw [h1, abs_neg, abs_mul, abs_of_pos hs_pos, hsc]
    have h2 := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ airyScaleFactor * a ^ (1 / 3 : ℝ))
    linarith
  obtain ⟨habs_L5, -, hneg_L5, -⟩ :=
    hL5 a haL5 T hT_le (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)
  have hout : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T ∧
        ¬ (|p.1 - p.2| ≤ (J_max : ℝ) ∧ kappaStar * a - airyScale a * u_hi ≤ p.1 + p.2)},
      ENNReal.ofReal |nuTildeHn a (spinEvalT (s.Φ n)) (6 * nuTildeK a) (3 * nuTildeK a) p|
        ∂(nuTildeV a) ≤ ENNReal.ofReal (C_L6 * (a ^ 20)⁻¹) := by
    simpa only [hElo_eq] using hloc haL6 hT_abs (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)
  have hu_hi_nn : 0 ≤ u_hi := mul_nonneg hK₂.le (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hJ_le : J_max ≤ J₁ := by dsimp only [J₁]; omega
  have hwin_R := hCardy hac (j := J₁) (u := R) le_rfl (by rw [abs_of_pos hR_pos]; exact hRhi)
  have hwin_hi := hCardy hac (j := J_max) (u := u_hi) hJ_le (by rw [abs_of_nonneg hu_hi_nn])
  have hcardy_lobe : ∀ j ≤ J_max, ∀ u ∈ Icc R u_hi, cardySliceRatio a j u ≤ 2 := fun j hj u hu =>
    (hCardy hac (hj.trans hJ_le) (abs_le.2 ⟨by linarith [hu.1, hR_pos], hu.2⟩)).2.2.2.2
  have hJ_pos : 1 ≤ J_max := by
    have hlog1 : 1 ≤ Real.log a := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hae
    have hpos : 0 < C₁ * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by positivity
    exact Nat.ceil_pos.2 hpos
  have hraw := l8_slice_omitted_neg_le ha2 (hfs.test n)
    (6 * nuTildeK a) (3 * nuTildeK a) J_max J₁ hJ_le hRu1 hRhi
    (by positivity : 0 ≤ C_L5 * (a ^ 42)⁻¹) (by positivity : 0 ≤ C_L6 * (a ^ 20)⁻¹)
    (by norm_num : (0 : ℝ) < 2) hwin_R.2.1 hwin_hi.1
    (airyChi_nonneg C₁ a) (fun j _ => airyChi_le_one C₁ a j)
    (fun j hj => airyChi_eq_one_of_le hJ_pos hj) hcardy_lobe habs_L5 hneg_L5 hout
  obtain ⟨hN1, hμ1, hNμ⟩ := hsh
  have hlobe_P4 := (hP4 halobe (dvd_mul_right 6 (nuTildeK a)) hN1 hμ1 hNμ (hfs.test n)).2.2.2 hR1 hRhi
  rw [hfs.mass_eq n, mul_one] at hlobe_P4
  have hsum_le : ∑ j ∈ Finset.range (J_max + 1), airyW j *
        ∫ u in R..u_hi, ‖airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0 (u : ℂ)‖ ≤
      C_lobe * Real.exp (-c6 * R ^ (3 / 2 : ℝ)) := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hlobe_P4
    rw [intervalIntegral.integral_of_le hRhi, setIntegral_congr_set Ioc_ae_eq_Icc]
    exact mul_le_of_le_one_left (setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _)
      (airyW_le_one j)
  have hEq : ∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * max (-l8aHn s n p) 0 ∂(nuTildeV a) =
      ∫ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
        (1 - {p : ℝ × ℝ | p.1 + p.2 ∈ Icc (kappaStar * a - airyScale a * R)
            (kappaStar * a - airyScale a * (-R)) ∧ |p.1 - p.2| ≤ (J₁ : ℝ)}.indicator
          (fun p => airyChi C₁ a (round (p.1 - p.2)).natAbs) p) *
          max (-nuTildeHn a (spinEvalT (s.Φ n)) (6 * nuTildeK a) (3 * nuTildeK a) p) 0 ∂(nuTildeV a) := by
    unfold l8aS10 l8aRetain l8aWindow l8aHn
    rw [hsC1, hfs.N_eq n, hfs.μ_eq n]
  rw [hEq]
  linarith [hraw, hsum_le, herr]

/-- **Window signed integral convergence (`spinnotes:L8a`, lines 1455–1459):**
along any subsequence `θ` with `rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m)) → f` locally uniformly,
for every `R ≥ 0`,
`∫_{t ≤ 10a} p_{θ m, R} H_{θ m} dν̃_V → 2 ∫_{-R}^R Re f`. -/
lemma l8a_window_signed_tendsto (E : SpinZAuxEnclosure) {u₁ : ℕ → ℝ} {s : L8Seq}
    (hC1 : 0 < s.C1) (hu₁ : Tendsto u₁ atTop (𝓝 (airyZero 1))) (hfs : L8MovingFeasible u₁ s)
    {θ : ℕ → ℕ} {f : ℂ → ℂ} (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hconv : TendstoLocallyUniformlyOn
      (fun m => rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m))) f atTop univ)
    {R : ℝ} (hR0 : 0 ≤ R) :
    Tendsto (fun m => ∫ p in l8aS10 (s.a (θ m)),
        l8aRetain s.C1 (s.a (θ m)) R p * l8aHn s (θ m) p ∂(nuTildeV (s.a (θ m))))
      atTop (𝓝 (2 * ∫ u in (-R)..R, (f (u : ℂ)).re)) := by
  obtain ⟨a_L5, C_L5, hC_L5, ha_L5, hL5⟩ := spinZ_L5_eqL28 E
  obtain ⟨a_c, C_c, ha_c, hC_c, hCardy⟩ := cardySliceRatio_window_bounds (C1 := s.C1) (K2 := 1) hC1 one_pos
  have haθ : Tendsto (fun m => s.a (θ m)) atTop atTop := hfs.tendsto_a.comp hθ.tendsto_atTop
  have hM_u1 : ∀ᶠ n in atTop, |u₁ n| ≤ |airyZero 1| + 1 :=
    ((continuous_abs.continuousAt.tendsto.comp hu₁).eventually
      (Iio_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  -- First: `2 ∫_{-R}^R (rowSum ... (θ m)).re → 2 ∫_{-R}^R (f u).re`
  have h1D_lim : Tendsto (fun m => 2 * ∫ u in (-R)..R,
        (rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m)) (u : ℂ)).re)
      atTop (𝓝 (2 * ∫ u in (-R)..R, (f (u : ℂ)).re)) := by
    refine Tendsto.const_mul 2 ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hRlen : 0 < 2 * R + 1 := by linarith
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hconv
      (closedBall 0 R) (subset_univ _) (isCompact_closedBall 0 R)
    have hδ : ∀ᶠ m in atTop, ∀ z ∈ closedBall (0 : ℂ) R,
        ‖rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m)) z - f z‖ < ε / (2 * R + 1) := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (ε / (2 * R + 1)) (div_pos hε hRlen)] with m hm z hz
      have := hm z hz
      rwa [dist_eq_norm, ← norm_neg, neg_sub] at this
    have hlogR : ∀ᶠ a : ℝ in atTop, R ≤ 1 * (Real.log a) ^ (2 / 3 : ℝ) :=
      eventually_le_log_rpow 1 R one_pos
    have hcont_m : ∀ᶠ m in atTop, ContinuousOn
        (fun u : ℝ => (rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m)) (u : ℂ)).re) (Icc (-R) R) := by
      filter_upwards [haθ.eventually_ge_atTop a_c, haθ.eventually hlogR] with m hac hlog
      have ha0 : 0 < s.a (θ m) := by linarith [hfs.a_ge (θ m)]
      set J₁ := 2 * airyJMax s.C1 (s.a (θ m))
      have hwin := hCardy hac (j := J₁) (u := R) le_rfl (by rw [abs_of_nonneg hR0]; exact hlog)
      have hcontH : ∀ j ∈ Finset.range (J₁ + 1), ContinuousOn
          (fun u : ℝ => ((airyOmega s.C1 (s.a (θ m)) j : ℝ) : ℂ) *
            airyHShifted (s.a (θ m)) (s.Φ (θ m)) (s.N (θ m)) (s.μ (θ m)) j 0 (u : ℂ)) (Icc (-R) R) := by
        intro j hj
        have hjr : (j : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact continuousOn_const.mul (continuousOn_airyHShifted_real ha0 (hfs.test (θ m)) _ _ j
          (hjr.trans hwin.2.1) (hjr.trans hwin.1.le))
      have hrow : ContinuousOn (fun u : ℝ => rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m)) (u : ℂ))
          (Icc (-R) R) := by
        unfold L8Seq.J L8Seq.ω L8Seq.H rowSum
        have hsum : ∀ t : Finset ℕ,
            (∀ j ∈ t, ContinuousOn (fun u : ℝ => ((airyOmega s.C1 (s.a (θ m)) j : ℝ) : ℂ) *
              airyHShifted (s.a (θ m)) (s.Φ (θ m)) (s.N (θ m)) (s.μ (θ m)) j 0 (u : ℂ)) (Icc (-R) R)) →
            ContinuousOn (fun u : ℝ => ∑ j ∈ t, ((airyOmega s.C1 (s.a (θ m)) j : ℝ) : ℂ) *
              airyHShifted (s.a (θ m)) (s.Φ (θ m)) (s.N (θ m)) (s.μ (θ m)) j 0 (u : ℂ)) (Icc (-R) R) := by
          intro t; induction t using Finset.induction_on with
          | empty => intro _; simpa using continuousOn_const
          | @insert k t hk ih =>
            intro ht
            have h1 : (fun u : ℝ => ∑ j ∈ insert k t, ((airyOmega s.C1 (s.a (θ m)) j : ℝ) : ℂ) *
                airyHShifted (s.a (θ m)) (s.Φ (θ m)) (s.N (θ m)) (s.μ (θ m)) j 0 (u : ℂ)) =
              fun u : ℝ => ((airyOmega s.C1 (s.a (θ m)) k : ℝ) : ℂ) *
                airyHShifted (s.a (θ m)) (s.Φ (θ m)) (s.N (θ m)) (s.μ (θ m)) k 0 (u : ℂ) +
                ∑ j ∈ t, ((airyOmega s.C1 (s.a (θ m)) j : ℝ) : ℂ) *
                  airyHShifted (s.a (θ m)) (s.Φ (θ m)) (s.N (θ m)) (s.μ (θ m)) j 0 (u : ℂ) := by
              ext u; exact Finset.sum_insert hk
            rw [h1]
            exact (ht k (Finset.mem_insert_self k t)).add
              (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))
        exact hsum _ hcontH
      exact Complex.continuous_re.comp_continuousOn hrow
    have hf_cont : ContinuousOn (fun u : ℝ => (f (u : ℂ)).re) (Icc (-R) R) :=
      (Complex.continuous_re.comp (hf.continuous.comp Complex.continuous_ofReal)).continuousOn
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hδ.and hcont_m)
    refine ⟨M₀, fun m hm => ?_⟩
    obtain ⟨hdm, hcm⟩ := hM₀ m hm
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      (hcm.intervalIntegrable_of_Icc (by linarith)) (hf_cont.intervalIntegrable_of_Icc (by linarith))]
    have hle : |∫ u in (-R)..R, ((rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m)) (u : ℂ)).re -
          (f (u : ℂ)).re)| ≤ ∫ u in (-R)..R, ε / (2 * R + 1) := by
      calc |∫ u in (-R)..R, ((rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m)) (u : ℂ)).re -
              (f (u : ℂ)).re)|
          ≤ ∫ u in (-R)..R, |(rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m)) (u : ℂ)).re -
              (f (u : ℂ)).re| := intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ u in (-R)..R, ε / (2 * R + 1) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              ((hcm.sub hf_cont).abs.intervalIntegrable_of_Icc (by linarith))
              intervalIntegrable_const fun u hu => ?_
            have huB : (u : ℂ) ∈ closedBall (0 : ℂ) R := by
              rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hu
            have h1 : |(rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m)) (u : ℂ)).re - (f (u : ℂ)).re| ≤
                ‖rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m)) (u : ℂ) - f (u : ℂ)‖ := by
              rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
            exact h1.trans (hdm _ huB).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlt : (R - -R) * (ε / (2 * R + 1)) < ε := by
      rw [show R - -R = 2 * R by ring, mul_div_assoc', div_lt_iff₀ hRlen]
      nlinarith
    exact lt_of_le_of_lt hle hlt
  -- Second: the difference between the 2D window integral and `2 ∫_{-R}^R (rowSum ...).re` tends to 0
  have hdiff_lim : Tendsto (fun m =>
        ∫ p in l8aS10 (s.a (θ m)),
            l8aRetain s.C1 (s.a (θ m)) R p * l8aHn s (θ m) p ∂(nuTildeV (s.a (θ m))) -
          2 * ∫ u in (-R)..R, (rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m)) (u : ℂ)).re)
      atTop (𝓝 0) := by
    have herr_lim : Tendsto (fun a : ℝ =>
        (C_c * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)) *
          ((1 + C_L5 * (a ^ 42)⁻¹) / (1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun a : ℝ => C_c * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)))
          atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_mul_log_rpow (p := 1 / 3) (q := 2 / 3) (by norm_num)).const_mul C_c
      have h2 : Tendsto (fun a : ℝ => (1 + C_L5 * (a ^ 42)⁻¹) / (1 / 2 : ℝ)) atTop (𝓝 2) := by
        have h42 : Tendsto (fun a : ℝ => C_L5 * (a ^ 42)⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 42 ≠ 0))).const_mul C_L5
        have := ((tendsto_const_nhds (x := (1 : ℝ))).add h42).div_const (1 / 2 : ℝ)
        simpa [div_eq_mul_inv] using this
      have := h1.mul h2
      simpa [mul_assoc] using this
    refine squeeze_zero_norm' ?_ (herr_lim.comp haθ)
    have hlogR : ∀ᶠ a : ℝ in atTop, R ≤ 1 * (Real.log a) ^ (2 / 3 : ℝ) :=
      eventually_le_log_rpow 1 R one_pos
    have hE_bd : ∀ᶠ a : ℝ in atTop, airyScale a * R ≤ 9 * a := by
      have hsm := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3)
        (airyScaleFactor * R) 9 (by norm_num)
      filter_upwards [eventually_gt_atTop (0 : ℝ), hsm] with a ha h
      have hsc : airyScale a = airyScaleFactor * a ^ (1 / 3 : ℝ) := by
        unfold airyScale airyScaleFactor; rw [Real.mul_rpow (by norm_num) ha.le, mul_assoc]
      rw [hsc]
      have hpow : a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ)) * a := by
        calc a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ) + 1) := by congr 1; norm_num
          _ = a ^ (-(2 / 3 : ℝ)) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
          _ = a ^ (-(2 / 3 : ℝ)) * a := by rw [Real.rpow_one]
      calc airyScaleFactor * a ^ (1 / 3 : ℝ) * R
          = (a ^ (-(2 / 3 : ℝ)) * (airyScaleFactor * R)) * a := by rw [hpow]; ring
        _ ≤ 9 * a := mul_le_mul_of_nonneg_right h ha.le
    have hT_bd : ∀ᶠ a : ℝ in atTop, airyScale a * (|airyZero 1| + 1) ≤ (1 / 100 : ℝ) * a := by
      have hsm := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3)
        (airyScaleFactor * (|airyZero 1| + 1)) (1 / 100 : ℝ) (by norm_num)
      filter_upwards [eventually_gt_atTop (0 : ℝ), hsm] with a ha h
      have hsc : airyScale a = airyScaleFactor * a ^ (1 / 3 : ℝ) := by
        unfold airyScale airyScaleFactor; rw [Real.mul_rpow (by norm_num) ha.le, mul_assoc]
      rw [hsc]
      have hpow : a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ)) * a := by
        calc a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ) + 1) := by congr 1; norm_num
          _ = a ^ (-(2 / 3 : ℝ)) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
          _ = a ^ (-(2 / 3 : ℝ)) * a := by rw [Real.rpow_one]
      calc airyScaleFactor * a ^ (1 / 3 : ℝ) * (|airyZero 1| + 1)
          = (a ^ (-(2 / 3 : ℝ)) * (airyScaleFactor * (|airyZero 1| + 1))) * a := by rw [hpow]; ring
        _ ≤ (1 / 100 : ℝ) * a := mul_le_mul_of_nonneg_right h ha.le
    filter_upwards [haθ.eventually_ge_atTop (max a_L5 a_c), haθ.eventually hlogR,
        haθ.eventually hE_bd, haθ.eventually hT_bd, hθ.tendsto_atTop.eventually hM_u1] with
        m hage hlog hER hT hu1m
    set n := θ m
    set a := s.a n
    have haL5 : a_L5 ≤ a := (le_max_left _ _).trans hage
    have hac : a_c ≤ a := (le_max_right _ _).trans hage
    have ha2 : 2 ≤ a := by linarith [hfs.a_ge n]
    have ha0 : 0 < a := by linarith
    have hs_pos : 0 < airyScale a := airyScale_pos ha0
    have hT_le : kappaStar * a - airyScale a * u₁ n ≤ (kappaStar + 1 / 100) * a := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hu1m).1] : -u₁ n ≤ |airyZero 1| + 1)
        hs_pos.le
      linarith
    have hEhi : kappaStar * a + airyScale a * R ≤ 10 * a := by
      have := kappaStar_lt_one; nlinarith
    have habs_L5 := (hL5 a haL5 (kappaStar * a - airyScale a * u₁ n) hT_le
      (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)).1
    set J₁ := 2 * airyJMax s.C1 a
    set δ := C_c * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)
    have hwin := hCardy hac (j := J₁) (u := R) le_rfl (by rw [abs_of_nonneg hR0]; exact hlog)
    have hcardy_R : ∀ j ≤ J₁, ∀ u ∈ Icc (-R) R,
        1 / 2 ≤ cardySliceRatio a j u ∧ |cardySliceRatio a j u - 1| ≤ δ := fun j hj u hu => by
      have hw := hCardy hac hj ((abs_le.2 hu).trans hlog)
      exact ⟨hw.2.2.2.1, hw.2.2.1⟩
    have hδ0 : 0 ≤ δ := by
      dsimp only [δ]
      exact mul_nonneg (mul_nonneg hC_c.le (Real.rpow_nonneg ha0.le _))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    have hsub := l8_slice_window_signed_sub_le ha2 (hfs.test n)
      (6 * nuTildeK a) (3 * nuTildeK a) J₁ hR0 (by positivity : 0 ≤ 1 + C_L5 * (a ^ 42)⁻¹)
      (by norm_num : (0 : ℝ) < 1 / 2) hδ0 hwin.2.1 hwin.1 hEhi
      (airyChi_nonneg s.C1 a) (fun j _ => airyChi_le_one s.C1 a j) hcardy_R habs_L5
    -- Rewrite `∫_{S10} p_{n,R} H_n = ∫_W χ H_n`
    have hW_sub : l8aWindow a R J₁ ⊆ l8aS10 a := fun p hp => by
      show p.1 + p.2 ≤ 10 * a; linarith [hp.1.2]
    have hW_eq : ∫ p in l8aS10 a, l8aRetain s.C1 a R p * l8aHn s n p ∂(nuTildeV a) =
        ∫ p in l8aWindow a R J₁, airyChi s.C1 a (round (p.1 - p.2)).natAbs *
          nuTildeHn a (spinEvalT (s.Φ n)) (6 * nuTildeK a) (3 * nuTildeK a) p ∂(nuTildeV a) := by
      rw [← MeasureTheory.integral_indicator (measurableSet_l8aS10 a),
        ← MeasureTheory.integral_indicator (measurableSet_l8aWindow a R J₁)]
      congr 1; ext p
      unfold l8aRetain l8aHn
      rw [hfs.N_eq n, hfs.μ_eq n]
      by_cases hpW : p ∈ l8aWindow a R J₁
      · dsimp only [J₁] at hpW ⊢
        simp [Set.indicator_of_mem hpW, Set.indicator_of_mem (hW_sub hpW), a]
      · by_cases hpS : p ∈ l8aS10 a
        · dsimp only [J₁] at hpW ⊢
          simp [Set.indicator_of_notMem hpW, Set.indicator_of_mem hpS]
        · dsimp only [J₁] at hpW ⊢
          simp [Set.indicator_of_notMem hpW, Set.indicator_of_notMem hpS]
    have hrow_eq : (rowSum (s.J n) (s.ω n) (s.H n)) =
        rowSum (J₁ + 1) (fun j => airyW j * airyChi s.C1 a j)
          (fun j => airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0) := by
      unfold L8Seq.J L8Seq.ω L8Seq.H airyOmega
      rw [hfs.N_eq n, hfs.μ_eq n]
    rw [Real.norm_eq_abs, hW_eq, hrow_eq]
    exact hsub
  have hsum := hdiff_lim.add h1D_lim
  simpa using hsum

/-! ### Section 3: Full-sequence tightness, `B_eff`, `t > 10a`, sign masses, and `Φ_{n,vac}` -/

/-- **Omitted absolute mass bound along any convergent subsequence (`spinnotes:L8a`, lines 1462–1467):**
for `R ≥ max 1 (|a₁| + 1)` and `ε > 0`, eventually in `m`,
`∫_{t ≤ 10a} (1 - p_{θ m, R}) |H_{θ m}| dν̃_V ≤ -2 ∫_{-R}^R Re f + 2 C_omit exp(-c_omit R^{3/2}) + ε`. -/
lemma l8a_omitted_abs_subseq (E : SpinZAuxEnclosure) (_E' : SpinZEnclosures)
    {u₁ : ℕ → ℝ} {s : L8Seq} {C_omit c_omit : ℝ}
    (hC1 : 0 < s.C1) (hu₁ : Tendsto u₁ atTop (𝓝 (airyZero 1))) (hfs : L8MovingFeasible u₁ s)
    (homit : ∀ R : ℝ, max 1 (|airyZero 1| + 1) ≤ R → ∀ ε > 0, ∀ᶠ n in atTop,
      ∫ p in l8aS10 (s.a n), (1 - l8aRetain s.C1 (s.a n) R p) *
          max (-l8aHn s n p) 0 ∂(nuTildeV (s.a n)) ≤
        C_omit * Real.exp (-c_omit * R ^ (3 / 2 : ℝ)) + ε)
    {θ : ℕ → ℕ} {f : ℂ → ℂ} (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hconv : TendstoLocallyUniformlyOn
      (fun m => rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m))) f atTop univ)
    {R : ℝ} (hR : max 1 (|airyZero 1| + 1) ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      ∫ p in l8aS10 (s.a (θ m)), (1 - l8aRetain s.C1 (s.a (θ m)) R p) *
          |l8aHn s (θ m) p| ∂(nuTildeV (s.a (θ m))) ≤
        -2 * (∫ u in (-R)..R, (f (u : ℂ)).re) +
          2 * C_omit * Real.exp (-c_omit * R ^ (3 / 2 : ℝ)) + ε := by
  have hR0 : 0 ≤ R := by linarith [le_max_left 1 (|airyZero 1| + 1)]
  obtain ⟨a_L5, C_L5, hC_L5, ha_L5, hL5⟩ := spinZ_L5_eqL28 E
  have haθ : Tendsto (fun m => s.a (θ m)) atTop atTop := hfs.tendsto_a.comp hθ.tendsto_atTop
  have hM_u1 : ∀ᶠ n in atTop, |u₁ n| ≤ |airyZero 1| + 1 :=
    ((continuous_abs.continuousAt.tendsto.comp hu₁).eventually
      (Iio_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  have hT_bd : ∀ᶠ a : ℝ in atTop, airyScale a * (|airyZero 1| + 1) ≤ (1 / 100 : ℝ) * a := by
    have hsm := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3)
      (airyScaleFactor * (|airyZero 1| + 1)) (1 / 100 : ℝ) (by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsm] with a ha h
    have hsc : airyScale a = airyScaleFactor * a ^ (1 / 3 : ℝ) := by
      unfold airyScale airyScaleFactor; rw [Real.mul_rpow (by norm_num) ha.le, mul_assoc]
    rw [hsc]
    have hpow : a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ)) * a := by
      calc a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ) + 1) := by congr 1; norm_num
        _ = a ^ (-(2 / 3 : ℝ)) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
        _ = a ^ (-(2 / 3 : ℝ)) * a := by rw [Real.rpow_one]
    calc airyScaleFactor * a ^ (1 / 3 : ℝ) * (|airyZero 1| + 1)
        = (a ^ (-(2 / 3 : ℝ)) * (airyScaleFactor * (|airyZero 1| + 1))) * a := by rw [hpow]; ring
      _ ≤ (1 / 100 : ℝ) * a := mul_le_mul_of_nonneg_right h ha.le
  have hCL5_sm : ∀ᶠ a : ℝ in atTop, C_L5 * (a ^ 42)⁻¹ ≤ ε / 4 :=
    ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 42 ≠ 0))).const_mul C_L5).eventually
      (by simpa using ge_mem_nhds (show 0 < ε / 4 by linarith))
  have hwin_lim := l8a_window_signed_tendsto E hC1 hu₁ hfs hθ hf hconv hR0
  have hwin_ge : ∀ᶠ m in atTop,
      2 * (∫ u in (-R)..R, (f (u : ℂ)).re) - ε / 4 ≤
        ∫ p in l8aS10 (s.a (θ m)),
          l8aRetain s.C1 (s.a (θ m)) R p * l8aHn s (θ m) p ∂(nuTildeV (s.a (θ m))) :=
    hwin_lim.eventually (le_mem_nhds (by linarith))
  filter_upwards [haθ.eventually_ge_atTop a_L5, haθ.eventually hT_bd, haθ.eventually hCL5_sm,
      hθ.tendsto_atTop.eventually hM_u1, hθ.tendsto_atTop.eventually (homit R hR (ε / 4) (by linarith)),
      hwin_ge] with m haL5 hT hCL5 hu1m hneg_m hwin_m
  set n := θ m
  set a := s.a n
  have ha0 : 0 < a := by linarith [hfs.a_ge n]
  have hs_pos : 0 < airyScale a := airyScale_pos ha0
  have hT_le : kappaStar * a - airyScale a * u₁ n ≤ (kappaStar + 1 / 100) * a := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hu1m).1] : -u₁ n ≤ |airyZero 1| + 1)
      hs_pos.le
    linarith
  obtain ⟨habs_L5, hsig_L5, -, -⟩ :=
    hL5 a haL5 (kappaStar * a - airyScale a * u₁ n) hT_le
      (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)
  have hHn_eq : l8aHn s n = nuTildeHn a (spinEvalT (s.Φ n)) (6 * nuTildeK a) (3 * nuTildeK a) := by
    unfold l8aHn; rw [hfs.N_eq n, hfs.μ_eq n]
  have hH_meas : Measurable (l8aHn s n) :=
    measurable_nuTildeHn _ _ _ (continuous_spinEvalT (hfs.test n)).measurable
  have hHn_int : IntegrableOn (l8aHn s n) (l8aS10 a) (nuTildeV a) := by
    refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hcongr : ∀ p, ‖l8aHn s n p‖ₑ = ENNReal.ofReal |l8aHn s n p| := fun p => Real.eNorm_eq_ofReal_abs _
    simp_rw [hcongr]
    rw [hHn_eq]
    exact lt_of_le_of_lt habs_L5 ENNReal.ofReal_lt_top
  have hpH_int : IntegrableOn (fun p => l8aRetain s.C1 a R p * l8aHn s n p) (l8aS10 a) (nuTildeV a) := by
    refine hHn_int.abs.mono' ((measurable_l8aRetain s.C1 a R).mul hH_meas).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (l8aRetain_nonneg _ _ _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (l8aRetain_le_one _ _ _ _)
  have hneg_int : IntegrableOn (fun p => (1 - l8aRetain s.C1 a R p) * max (-l8aHn s n p) 0)
      (l8aS10 a) (nuTildeV a) := by
    refine hHn_int.abs.mono'
      ((measurable_const.sub (measurable_l8aRetain s.C1 a R)).mul
        (hH_meas.neg.max measurable_const)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [l8aRetain_le_one s.C1 a R p]),
      abs_of_nonneg (le_max_right _ _)]
    calc (1 - l8aRetain s.C1 a R p) * max (-l8aHn s n p) 0
        ≤ 1 * |l8aHn s n p| := mul_le_mul (by linarith [l8aRetain_nonneg s.C1 a R p])
          (max_le (neg_le_abs _) (abs_nonneg _)) (le_max_right _ _) zero_le_one
      _ = |l8aHn s n p| := one_mul _
  -- Pointwise identity `(1 - p) |H| = H - p H + 2 (1 - p) max (-H) 0`
  have hpt : (fun p => (1 - l8aRetain s.C1 a R p) * |l8aHn s n p|) =
      fun p => (l8aHn s n p - l8aRetain s.C1 a R p * l8aHn s n p) +
        2 * ((1 - l8aRetain s.C1 a R p) * max (-l8aHn s n p) 0) := by
    ext p
    have habs_id : |l8aHn s n p| = l8aHn s n p + 2 * max (-l8aHn s n p) 0 := by
      rcases le_or_gt 0 (l8aHn s n p) with h | h
      · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
      · rw [abs_of_neg h, max_eq_left (by linarith)]; ring
    rw [habs_id]; ring
  have hsub_int : IntegrableOn (fun p => l8aHn s n p - l8aRetain s.C1 a R p * l8aHn s n p)
      (l8aS10 a) (nuTildeV a) := hHn_int.sub hpH_int
  rw [hpt, integral_add hsub_int (hneg_int.const_mul 2),
    integral_sub hHn_int hpH_int, integral_const_mul]
  have hsig_L5' : ∫ p in l8aS10 a, l8aHn s n p ∂(nuTildeV a) ≤ C_L5 * (a ^ 42)⁻¹ := by
    unfold l8aS10; rwa [hHn_eq]
  linarith [hsig_L5', hCL5, hwin_m, hneg_m]

/-- **Subsequence `H_n` signed (`→ 0`) and absolute (`→ 1`) limits on `{t ≤ 10a}`
(`spinnotes:L8a`, lines 1467–1471).** -/
private lemma l8a_Hn_limits_subseq (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    {u₁ : ℕ → ℝ} {s : L8Seq} {C_omit c_omit : ℝ} (hc_omit : 0 < c_omit)
    (hC1 : 0 < s.C1) (hu₁ : Tendsto u₁ atTop (𝓝 (airyZero 1))) (hfs : L8MovingFeasible u₁ s)
    (homit : ∀ R : ℝ, max 1 (|airyZero 1| + 1) ≤ R → ∀ ε > 0, ∀ᶠ n in atTop,
      ∫ p in l8aS10 (s.a n), (1 - l8aRetain s.C1 (s.a n) R p) *
          max (-l8aHn s n p) 0 ∂(nuTildeV (s.a n)) ≤
        C_omit * Real.exp (-c_omit * R ^ (3 / 2 : ℝ)) + ε)
    {θ : ℕ → ℕ} {f : ℂ → ℂ} (hθ : StrictMono θ) (hf : Differentiable ℂ f)
    (hf_int : Integrable (fun u : ℝ => (f (u : ℂ)).re))
    (hf_zero : (∫ u : ℝ, (f (u : ℂ)).re) = 0)
    (hconv : TendstoLocallyUniformlyOn
      (fun m => rowSum (s.J (θ m)) (s.ω (θ m)) (s.H (θ m))) f atTop univ) :
    (∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ m in atTop,
      ∫ p in l8aS10 (s.a (θ m)), (1 - l8aRetain s.C1 (s.a (θ m)) R p) *
        |l8aHn s (θ m) p| ∂(nuTildeV (s.a (θ m))) ≤ ε) ∧
    Tendsto (fun m => ∫ p in l8aS10 (s.a (θ m)), l8aHn s (θ m) p ∂(nuTildeV (s.a (θ m))))
      atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ p in l8aS10 (s.a (θ m)), |l8aHn s (θ m) p| ∂(nuTildeV (s.a (θ m))))
      atTop (𝓝 1) := by
  have hI_lim : Tendsto (fun R : ℝ => ∫ u in (-R)..R, (f (u : ℂ)).re) atTop (𝓝 0) := by
    simpa [hf_zero] using tendsto_intervalIntegral_symm_of_integrable hf_int
  have hexp_lim : Tendsto (fun R : ℝ => 2 * C_omit * Real.exp (-c_omit * R ^ (3 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => c_omit * R ^ (3 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul_atTop hc_omit
    have h2 : Tendsto (fun R : ℝ => Real.exp (-(c_omit * R ^ (3 / 2 : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    simpa [neg_mul] using h2.const_mul (2 * C_omit)
  have htight_sub : ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ m in atTop,
      ∫ p in l8aS10 (s.a (θ m)), (1 - l8aRetain s.C1 (s.a (θ m)) R p) *
        |l8aHn s (θ m) p| ∂(nuTildeV (s.a (θ m))) ≤ ε := by
    intro ε hε
    have hrhs_lim : Tendsto (fun R : ℝ =>
        -2 * (∫ u in (-R)..R, (f (u : ℂ)).re) +
          2 * C_omit * Real.exp (-c_omit * R ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (hI_lim.const_mul (-2 : ℝ)).add hexp_lim
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (hrhs_lim.eventually (ge_mem_nhds (show 0 < ε / 2 by linarith)))
    refine ⟨max R₁ (max 1 (|airyZero 1| + 1)), fun R hR => ?_⟩
    have h1 := hR₁ R ((le_max_left _ _).trans hR)
    have h2 := l8a_omitted_abs_subseq E E' hC1 hu₁ hfs homit hθ hf hconv
      ((le_max_right _ _).trans hR) (show 0 < ε / 2 by linarith)
    exact h2.mono fun m hm => by linarith
  -- Signed `H_n` integral tends to `0`
  have haθ : Tendsto (fun m => s.a (θ m)) atTop atTop := hfs.tendsto_a.comp hθ.tendsto_atTop
  obtain ⟨a_L5, C_L5, hC_L5, ha_L5, hL5⟩ := spinZ_L5_eqL28 E
  have hM_u1 : ∀ᶠ n in atTop, |u₁ n| ≤ |airyZero 1| + 1 :=
    ((continuous_abs.continuousAt.tendsto.comp hu₁).eventually
      (Iio_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  have hT_bd : ∀ᶠ a : ℝ in atTop, airyScale a * (|airyZero 1| + 1) ≤ (1 / 100 : ℝ) * a := by
    have hsm := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3)
      (airyScaleFactor * (|airyZero 1| + 1)) (1 / 100 : ℝ) (by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsm] with a ha h
    have hsc : airyScale a = airyScaleFactor * a ^ (1 / 3 : ℝ) := by
      unfold airyScale airyScaleFactor; rw [Real.mul_rpow (by norm_num) ha.le, mul_assoc]
    rw [hsc]
    have hpow : a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ)) * a := by
      calc a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ) + 1) := by congr 1; norm_num
        _ = a ^ (-(2 / 3 : ℝ)) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
        _ = a ^ (-(2 / 3 : ℝ)) * a := by rw [Real.rpow_one]
    calc airyScaleFactor * a ^ (1 / 3 : ℝ) * (|airyZero 1| + 1)
        = (a ^ (-(2 / 3 : ℝ)) * (airyScaleFactor * (|airyZero 1| + 1))) * a := by rw [hpow]; ring
      _ ≤ (1 / 100 : ℝ) * a := mul_le_mul_of_nonneg_right h ha.le
  have hsigned_lim : Tendsto (fun m => ∫ p in l8aS10 (s.a (θ m)), l8aHn s (θ m) p
        ∂(nuTildeV (s.a (θ m)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₁, hR₁⟩ := htight_sub (ε / 3) (by linarith)
    have hI2_lim : Tendsto (fun R : ℝ => 2 * ∫ u in (-R)..R, (f (u : ℂ)).re) atTop (𝓝 0) := by
      simpa using hI_lim.const_mul 2
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.1
      (hI2_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) (show 0 < ε / 3 by linarith)))
    set R : ℝ := max (max R₁ R₂) 0
    have hR0 : 0 ≤ R := le_max_right _ _
    have hI_R : |2 * ∫ u in (-R)..R, (f (u : ℂ)).re| < ε / 3 := by
      have h := hR₂ R ((le_max_right R₁ R₂).trans (le_max_left _ _))
      simpa [Metric.mem_ball, Real.dist_eq] using h
    have hwin_R := l8a_window_signed_tendsto E hC1 hu₁ hfs hθ hf hconv hR0
    have hwin_ev : ∀ᶠ m in atTop,
        |∫ p in l8aS10 (s.a (θ m)),
            l8aRetain s.C1 (s.a (θ m)) R p * l8aHn s (θ m) p ∂(nuTildeV (s.a (θ m)))| <
          2 * ε / 3 := by
      filter_upwards [hwin_R.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 3 by linarith))] with m hm
      have hdist : |(∫ p in l8aS10 (s.a (θ m)), l8aRetain s.C1 (s.a (θ m)) R p * l8aHn s (θ m) p
          ∂(nuTildeV (s.a (θ m)))) - (2 * ∫ u in (-R)..R, (f (u : ℂ)).re)| < ε / 3 := by
        simpa [Metric.mem_ball, Real.dist_eq] using hm
      have := abs_sub_abs_le_abs_sub
        (∫ p in l8aS10 (s.a (θ m)), l8aRetain s.C1 (s.a (θ m)) R p * l8aHn s (θ m) p
          ∂(nuTildeV (s.a (θ m))))
        (2 * ∫ u in (-R)..R, (f (u : ℂ)).re)
      linarith
    have hev := (hR₁ R ((le_max_left R₁ R₂).trans (le_max_left _ _))).and
      (hwin_ev.and ((haθ.eventually_ge_atTop a_L5).and ((haθ.eventually hT_bd).and
        (hθ.tendsto_atTop.eventually hM_u1))))
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
    refine ⟨M₀, fun m hm => ?_⟩
    obtain ⟨hom_m, hwin_m, haL5, hT, hu1m⟩ := hM₀ m hm
    set n := θ m
    set a := s.a n
    have ha0 : 0 < a := by linarith [hfs.a_ge n]
    have hs_pos : 0 < airyScale a := airyScale_pos ha0
    have hT_le : kappaStar * a - airyScale a * u₁ n ≤ (kappaStar + 1 / 100) * a := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hu1m).1] : -u₁ n ≤ |airyZero 1| + 1)
        hs_pos.le
      linarith
    have habs_L5 := (hL5 a haL5 (kappaStar * a - airyScale a * u₁ n) hT_le
      (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)).1
    have hHn_eq : l8aHn s n = nuTildeHn a (spinEvalT (s.Φ n)) (6 * nuTildeK a) (3 * nuTildeK a) := by
      unfold l8aHn; rw [hfs.N_eq n, hfs.μ_eq n]
    have hH_meas : Measurable (l8aHn s n) :=
      measurable_nuTildeHn _ _ _ (continuous_spinEvalT (hfs.test n)).measurable
    have hHn_int : IntegrableOn (l8aHn s n) (l8aS10 a) (nuTildeV a) := by
      refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have hcongr : ∀ p, ‖l8aHn s n p‖ₑ = ENNReal.ofReal |l8aHn s n p| := fun p => Real.eNorm_eq_ofReal_abs _
      simp_rw [hcongr]; rw [hHn_eq]
      exact lt_of_le_of_lt habs_L5 ENNReal.ofReal_lt_top
    have hpH_int : IntegrableOn (fun p => l8aRetain s.C1 a R p * l8aHn s n p) (l8aS10 a) (nuTildeV a) := by
      refine hHn_int.abs.mono' ((measurable_l8aRetain s.C1 a R).mul hH_meas).aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (l8aRetain_nonneg _ _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (l8aRetain_le_one _ _ _ _)
    have hremH_int : IntegrableOn (fun p => (1 - l8aRetain s.C1 a R p) * l8aHn s n p)
        (l8aS10 a) (nuTildeV a) := by
      have : (fun p => (1 - l8aRetain s.C1 a R p) * l8aHn s n p) =
          fun p => l8aHn s n p - l8aRetain s.C1 a R p * l8aHn s n p := by ext p; ring
      rw [this]; exact hHn_int.sub hpH_int
    have hsplit : ∫ p in l8aS10 a, l8aHn s n p ∂(nuTildeV a) =
        (∫ p in l8aS10 a, l8aRetain s.C1 a R p * l8aHn s n p ∂(nuTildeV a)) +
          (∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * l8aHn s n p ∂(nuTildeV a)) := by
      rw [← integral_add hpH_int hremH_int]
      congr 1; ext p; ring
    have hrem_abs : |∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * l8aHn s n p ∂(nuTildeV a)| ≤
        ∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * |l8aHn s n p| ∂(nuTildeV a) := by
      calc |∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * l8aHn s n p ∂(nuTildeV a)|
          ≤ ∫ p in l8aS10 a, |(1 - l8aRetain s.C1 a R p) * l8aHn s n p| ∂(nuTildeV a) :=
            abs_integral_le_integral_abs
        _ = ∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * |l8aHn s n p| ∂(nuTildeV a) := by
            congr 1; ext p; rw [abs_mul, abs_of_nonneg (by linarith [l8aRetain_le_one s.C1 a R p])]
    rw [Real.dist_eq, sub_zero, hsplit]
    calc |(∫ p in l8aS10 a, l8aRetain s.C1 a R p * l8aHn s n p ∂(nuTildeV a)) +
            (∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * l8aHn s n p ∂(nuTildeV a))|
        ≤ |∫ p in l8aS10 a, l8aRetain s.C1 a R p * l8aHn s n p ∂(nuTildeV a)| +
            |∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * l8aHn s n p ∂(nuTildeV a)| :=
          abs_add_le _ _
      _ < 2 * ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  -- Absolute `H_n` integral on `{t ≤ 10a}` tends to `1`
  have habs_lim : Tendsto (fun m => ∫ p in l8aS10 (s.a (θ m)), |l8aHn s (θ m) p|
        ∂(nuTildeV (s.a (θ m)))) atTop (𝓝 1) := by
    have hinv42 : Tendsto (fun m => C_L5 * (s.a (θ m) ^ 42)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 42 ≠ 0))).const_mul C_L5).comp haθ
    have hlo : Tendsto (fun m => (∫ p in l8aS10 (s.a (θ m)), l8aHn s (θ m) p ∂(nuTildeV (s.a (θ m)))) +
        2 * (1 / 2 - C_L5 * (s.a (θ m) ^ 42)⁻¹)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m => 2 * (1 / 2 - C_L5 * (s.a (θ m) ^ 42)⁻¹)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ)).sub hinv42).const_mul (2 : ℝ)
      simpa using hsigned_lim.add h1
    have hhi : Tendsto (fun m => 1 + C_L5 * (s.a (θ m) ^ 42)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv42
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [haθ.eventually_ge_atTop a_L5, haθ.eventually hT_bd,
          hθ.tendsto_atTop.eventually hM_u1] with m haL5 hT hu1m
      set n := θ m
      set a := s.a n
      have ha0 : 0 < a := by linarith [hfs.a_ge n]
      have hs_pos : 0 < airyScale a := airyScale_pos ha0
      set T := kappaStar * a - airyScale a * u₁ n
      have hT_le : T ≤ (kappaStar + 1 / 100) * a := by
        have h1 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hu1m).1] : -u₁ n ≤ |airyZero 1| + 1)
          hs_pos.le
        dsimp only [T]; linarith
      have hT10 : T ≤ 10 * a := by have := kappaStar_lt_one; nlinarith
      obtain ⟨habs_L5, -, -, hdisp4⟩ :=
        hL5 a haL5 T hT_le (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)
      have hHn_eq : l8aHn s n = nuTildeHn a (spinEvalT (s.Φ n)) (6 * nuTildeK a) (3 * nuTildeK a) := by
        unfold l8aHn; rw [hfs.N_eq n, hfs.μ_eq n]
      have hH_meas : Measurable (l8aHn s n) :=
        measurable_nuTildeHn _ _ _ (continuous_spinEvalT (hfs.test n)).measurable
      have hHn_int : IntegrableOn (l8aHn s n) (l8aS10 a) (nuTildeV a) := by
        refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
        unfold HasFiniteIntegral
        have hcongr : ∀ p, ‖l8aHn s n p‖ₑ = ENNReal.ofReal |l8aHn s n p| := fun p => Real.eNorm_eq_ofReal_abs _
        simp_rw [hcongr]; rw [hHn_eq]
        exact lt_of_le_of_lt habs_L5 ENNReal.ofReal_lt_top
      have hneg_int : IntegrableOn (fun p => max (-l8aHn s n p) 0) (l8aS10 a) (nuTildeV a) := by
        refine hHn_int.abs.mono' (hH_meas.neg.max measurable_const).aestronglyMeasurable
          (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs _) (abs_nonneg _)
      have hneg_ge : 1 / 2 - C_L5 * (a ^ 42)⁻¹ ≤
          ∫ p in l8aS10 a, max (-l8aHn s n p) 0 ∂(nuTildeV a) := by
        have hnn : 0 ≤ ∫ p in l8aS10 a, max (-l8aHn s n p) 0 ∂(nuTildeV a) :=
          integral_nonneg fun _ => le_max_right _ _
        refine (ENNReal.ofReal_le_ofReal_iff hnn).1 ?_
        rw [ofReal_integral_eq_lintegral_ofReal hneg_int (Eventually.of_forall fun _ => le_max_right _ _),
          hHn_eq]
        exact hdisp4.trans (lintegral_mono_set fun p hp => le_of_lt (lt_of_lt_of_le hp hT10))
      have habs_id : (fun p => |l8aHn s n p|) = fun p => l8aHn s n p + 2 * max (-l8aHn s n p) 0 := by
        ext p
        rcases le_or_gt 0 (l8aHn s n p) with h | h
        · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
        · rw [abs_of_neg h, max_eq_left (by linarith)]; ring
      rw [habs_id, integral_add hHn_int (hneg_int.const_mul 2), integral_const_mul]
      linarith
    · filter_upwards [haθ.eventually_ge_atTop a_L5, haθ.eventually hT_bd,
          hθ.tendsto_atTop.eventually hM_u1] with m haL5 hT hu1m
      set n := θ m
      set a := s.a n
      have ha0 : 0 < a := by linarith [hfs.a_ge n]
      have hs_pos : 0 < airyScale a := airyScale_pos ha0
      have hT_le : kappaStar * a - airyScale a * u₁ n ≤ (kappaStar + 1 / 100) * a := by
        have h1 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hu1m).1] : -u₁ n ≤ |airyZero 1| + 1)
          hs_pos.le
        linarith
      have habs_L5 := (hL5 a haL5 (kappaStar * a - airyScale a * u₁ n) hT_le
        (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)).1
      have hHn_eq : l8aHn s n = nuTildeHn a (spinEvalT (s.Φ n)) (6 * nuTildeK a) (3 * nuTildeK a) := by
        unfold l8aHn; rw [hfs.N_eq n, hfs.μ_eq n]
      have hH_meas : Measurable (l8aHn s n) :=
        measurable_nuTildeHn _ _ _ (continuous_spinEvalT (hfs.test n)).measurable
      have hHn_abs_int : IntegrableOn (fun p => |l8aHn s n p|) (l8aS10 a) (nuTildeV a) := by
        refine integrable_of_lintegral_ofReal_lt (continuous_abs.measurable.comp hH_meas) ?_
        unfold l8aS10
        simpa only [abs_abs, hHn_eq] using lt_of_le_of_lt habs_L5 ENNReal.ofReal_lt_top
      exact real_integral_le_of_lintegral hHn_abs_int (fun _ => abs_nonneg _) (by positivity)
        (by rwa [hHn_eq])
  exact ⟨htight_sub, hsigned_lim, habs_lim⟩

/-- **Full-sequence omitted-mass tightness and `H_n` limits (`spinnotes:L8a`, lines 1464–1471):**
given `SpinZAuxEnclosure`, `SpinZEnclosures`, and `C₁` from `l8aSignFacts_of_localisation`,
along any moving-cutoff feasible sequence with `u₁ n → a₁` and `C₁ ≤ s.C1`:
1. `∀ ε > 0, ∃ R₀, ∀ R ≥ R₀, ∀ᶠ n, ∫_{t ≤ 10a} (1 - p_{n,R}) |H_n| dν̃_V ≤ ε`;
2. `∫_{t ≤ 10a} H_n dν̃_V → 0`;
3. `∫_{t ≤ 10a} |H_n| dν̃_V → 1`. -/
theorem l8a_Hn_tight_and_mass (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (u₁ : ℕ → ℝ) (s : L8Seq), C₁ ≤ s.C1 →
      Tendsto u₁ atTop (𝓝 (airyZero 1)) → L8MovingFeasible u₁ s →
      (∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ n in atTop,
        ∫ p in l8aS10 (s.a n), (1 - l8aRetain s.C1 (s.a n) R p) *
          |l8aHn s n p| ∂(nuTildeV (s.a n)) ≤ ε) ∧
      Tendsto (fun n => ∫ p in l8aS10 (s.a n), l8aHn s n p ∂(nuTildeV (s.a n))) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ p in l8aS10 (s.a n), |l8aHn s n p| ∂(nuTildeV (s.a n))) atTop (𝓝 1) := by
  set M : ℝ := |airyZero 1| + 1
  have hsf : 0 < airyScaleFactor := by
    unfold airyScaleFactor
    exact mul_pos cStar_pos (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨K₁, C₁, C_L6, a_L6, hK₁, hC₁, hC_L6, ha_L6, hloc⟩ :=
    spinZL6Localisation_holds E' (mul_pos hsf (by positivity : 0 < M))
  obtain ⟨C₁', hC₁', hlim⟩ := l8aLimit_of_enclosures E E'
  refine ⟨max C₁ C₁', lt_of_lt_of_le hC₁ (le_max_left _ _), fun u₁ s hC1le hu₁ hfs => ?_⟩
  have hC1_le : C₁ ≤ s.C1 := (le_max_left _ _).trans hC1le
  have hC1'_le : C₁' ≤ s.C1 := (le_max_right _ _).trans hC1le
  have hsC1_pos : 0 < s.C1 := lt_of_lt_of_le hC₁ hC1_le
  obtain ⟨W, hL⟩ := hlim u₁ s hC1'_le hu₁ hfs
  have hu₁_M : ∀ᶠ n in atTop, |u₁ n| ≤ M :=
    ((continuous_abs.continuousAt.tendsto.comp hu₁).eventually
      (Iio_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  have hloc' : ∀ {a : ℝ}, a_L6 ≤ a →
      ∀ {T : ℝ}, |T - kappaStar * a| ≤ (airyScaleFactor * M) * a ^ (1 / 3 : ℝ) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      (∀ p : ℝ × ℝ, p ∈ narOmega → T ≤ p.1 + p.2 → 0 ≤ spinEvalT Φ p) →
      -(a ^ 42)⁻¹ ≤ spinPhiVac a Φ →
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) = 1 →
        ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T ∧
            ¬ (|p.1 - p.2| ≤ (airyJMax s.C1 a : ℝ) ∧
                kappaStar * a - K₁ * a ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) ≤ p.1 + p.2)},
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) (6 * nuTildeK a) (3 * nuTildeK a) p|
            ∂(nuTildeV a) ≤ ENNReal.ofReal (C_L6 * (a ^ 20)⁻¹) := by
    intro a ha T hT Φ hΦ hfeas hvac hmass
    refine (lintegral_mono_set ?_).trans (hloc ha hT hΦ hfeas hvac hmass)
    intro p hp
    refine ⟨hp.1, fun hbox => hp.2 ⟨hbox.1.trans ?_, hbox.2⟩⟩
    have ha1 : 1 ≤ a := by linarith [ha_L6]
    unfold airyJMax
    exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC1_le (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg (Real.log_nonneg ha1) _))
  obtain ⟨C_omit, c_omit, _, hc_omit, homit⟩ :=
    l8a_omitted_neg_bound E E' hu₁_M hK₁ hsC1_pos hC_L6 hloc' rfl hfs
  -- Helper extracting all three properties along any subsequence `φ`
  have hsub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ m in atTop,
        ∫ p in l8aS10 (s.a (φ (ψ m))), (1 - l8aRetain s.C1 (s.a (φ (ψ m))) R p) *
          |l8aHn s (φ (ψ m)) p| ∂(nuTildeV (s.a (φ (ψ m)))) ≤ ε) ∧
      Tendsto (fun m => ∫ p in l8aS10 (s.a (φ (ψ m))), l8aHn s (φ (ψ m)) p
        ∂(nuTildeV (s.a (φ (ψ m))))) atTop (𝓝 0) ∧
      Tendsto (fun m => ∫ p in l8aS10 (s.a (φ (ψ m))), |l8aHn s (φ (ψ m)) p|
        ∂(nuTildeV (s.a (φ (ψ m))))) atTop (𝓝 1) := by
    intro φ hφ
    obtain ⟨ψ, f, hψ, hf, hconv⟩ := hL.toL8RowFacts.exists_subseq_limit hφ
    set θ : ℕ → ℕ := φ ∘ ψ
    have hθ : StrictMono θ := hφ.comp hψ
    have hf_int : Integrable (fun u : ℝ => (f (u : ℂ)).re) :=
      (hL.limit_integrable hθ hf hconv).re
    have hf_zero : (∫ u : ℝ, (f (u : ℂ)).re) = 0 := hL.limit_integral_eq_zero hθ hf hconv
    obtain ⟨h1, h2, h3⟩ := l8a_Hn_limits_subseq E E' hc_omit hsC1_pos hu₁ hfs homit
      hθ hf hf_int hf_zero hconv
    exact ⟨ψ, hψ, h1, h2, h3⟩
  -- Eventual integrability of `H_n` on `l8aS10 (s.a n)` gives eventual antitonicity in `R`
  obtain ⟨a₀_sh, _, _, hsh_i⟩ := spinZ_eqL28_shift_integral
  obtain ⟨_, a₀_d, _, _, hdiff_i⟩ := spinZ_diffV_le
  have hanti : ∀ᶠ n in atTop, ∀ {R₁ R₂ : ℝ}, R₁ ≤ R₂ →
      ∫ p in l8aS10 (s.a n), (1 - l8aRetain s.C1 (s.a n) R₂ p) *
          |l8aHn s n p| ∂(nuTildeV (s.a n)) ≤
        ∫ p in l8aS10 (s.a n), (1 - l8aRetain s.C1 (s.a n) R₁ p) *
          |l8aHn s n p| ∂(nuTildeV (s.a n)) := by
    filter_upwards [hfs.tendsto_a.eventually_ge_atTop (max a₀_sh a₀_d)] with n hage R₁ R₂ hR
    have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
    have ha0 : 0 < s.a n := by linarith
    have hF_meas : Measurable (spinEvalT (s.Φ n)) := (continuous_spinEvalT (hfs.test n)).measurable
    have hH_meas : Measurable (l8aHn s n) := measurable_nuTildeHn _ _ _ hF_meas
    have hL0 := (spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)
    have hF_nuV := hL0.1.mono_measure (Measure.le_add_right le_rfl)
    have hF_diff : Integrable (spinEvalT (s.Φ n)) (diffV (s.a n)) :=
      integrable_of_lintegral_ofReal_lt hF_meas
        (lt_of_le_of_lt (hdiff_i (s.a n) ((le_max_right _ _).trans hage) (hfs.test n)) ENNReal.ofReal_lt_top)
    have hF_tilde : Integrable (spinEvalT (s.Φ n)) (nuTildeV (s.a n)) := by
      rw [nuTildeV_eq_add ha2]; exact hF_nuV.add_measure hF_diff
    have htilde_fin : ∫⁻ q, ENNReal.ofReal |spinEvalT (s.Φ n) q| ∂(nuTildeV (s.a n)) < ⊤ := by
      have := hF_tilde.hasFiniteIntegral; unfold HasFiniteIntegral at this
      simpa [Real.eNorm_eq_ofReal_abs] using this
    have hsub_int : IntegrableOn (fun p => l8aHn s n p - spinEvalT (s.Φ n) p)
        (l8aS10 (s.a n)) (nuTildeV (s.a n)) := by
      have h1 := hsh_i (s.a n) ((le_max_left _ _).trans hage) (spinEvalT (s.Φ n)) hF_meas
        (fun x y => (spinEvalT_swap (hfs.test n) x y).symm)
      have hEqH : l8aHn s n = nuTildeHn (s.a n) (spinEvalT (s.Φ n))
          (6 * nuTildeK (s.a n)) (3 * nuTildeK (s.a n)) := by
        unfold l8aHn; rw [hfs.N_eq n, hfs.μ_eq n]
      refine integrable_of_lintegral_ofReal_lt (hH_meas.sub hF_meas) ?_
      rw [hEqH]
      exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) htilde_fin))
    have hHn_int : IntegrableOn (l8aHn s n) (l8aS10 (s.a n)) (nuTildeV (s.a n)) :=
      (hsub_int.add hF_tilde.restrict).congr (ae_of_all _ fun p => by simp)
    have hint : IntegrableOn (fun p => |l8aHn s n p|) (l8aS10 (s.a n)) (nuTildeV (s.a n)) :=
      hHn_int.abs
    have hi : ∀ R : ℝ, IntegrableOn (fun p => (1 - l8aRetain s.C1 (s.a n) R p) * |l8aHn s n p|)
        (l8aS10 (s.a n)) (nuTildeV (s.a n)) := fun R =>
      hint.mono' ((measurable_const.sub (measurable_l8aRetain s.C1 (s.a n) R)).mul
        (continuous_abs.measurable.comp hH_meas)).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [l8aRetain_le_one s.C1 (s.a n) R p]),
            abs_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [l8aRetain_nonneg s.C1 (s.a n) R p]))
    exact integral_mono (hi R₂) (hi R₁) fun p =>
      mul_le_mul_of_nonneg_right (by linarith [l8aRetain_mono (C₁ := s.C1) ha0 hR p]) (abs_nonneg _)
  refine ⟨tight_of_subseq_subseq hanti (fun φ hφ => by
        obtain ⟨ψ, hψ, h1, -, -⟩ := hsub φ hφ; exact ⟨ψ, hψ, h1⟩),
    tendsto_of_subseq_subseq (fun φ hφ => by
        obtain ⟨ψ, hψ, -, h2, -⟩ := hsub φ hφ; exact ⟨ψ, hψ, h2⟩),
    tendsto_of_subseq_subseq (fun φ hφ => by
        obtain ⟨ψ, hψ, -, -, h3⟩ := hsub φ hφ; exact ⟨ψ, hψ, h3⟩)⟩

/-! ### Section 4: Transfer to `Φ_n`, `B_eff`, `t > 10a`, sign masses, `Φ_{n,vac}`, spin concentration and energy tightness -/

/-- **Transfer from `H_n, ν̃_V` to `Φ_n, ν_V, B_eff, Φ_{n,vac}` (`spinnotes:L8a`, lines 1471–1478):**
given `∫_{t ≤ 10a} H_n dν̃_V → 0` and `∫_{t ≤ 10a} |H_n| dν̃_V → 1`, deduce:
- `∫ |Φ_n| dB_eff → 0`,
- `∫_{t > 10a} |Φ_n| dν_V → 0`,
- `∫ Φ_n dν_V → 0`,
- `∫ (Φ_n)_+ dν_V → 1/2` and `∫ (Φ_n)_- dν_V → 1/2`,
- `Φ_{n,vac} → 0`. -/
lemma l8a_transfer_mass_and_vac {u₁ : ℕ → ℝ} {s : L8Seq} (hfs : L8MovingFeasible u₁ s)
    (hH_sig : Tendsto (fun n => ∫ p in l8aS10 (s.a n), l8aHn s n p ∂(nuTildeV (s.a n))) atTop (𝓝 0))
    (hH_abs : Tendsto (fun n => ∫ p in l8aS10 (s.a n), |l8aHn s n p| ∂(nuTildeV (s.a n))) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ p, |spinEvalT (s.Φ n) p| ∂(narainBeff (s.a n))) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p in (l8aS10 (s.a n))ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV (s.a n))) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p, spinEvalT (s.Φ n) p ∂(nuV (s.a n))) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p, max (spinEvalT (s.Φ n) p) 0 ∂(nuV (s.a n))) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n => ∫ p, max (-spinEvalT (s.Φ n) p) 0 ∂(nuV (s.a n))) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n => spinPhiVac (s.a n) (s.Φ n)) atTop (𝓝 0) := by
  obtain ⟨hsh_err, hdiff_err, hsig_err⟩ := l8a_L5_errors hfs
  obtain ⟨a₀_sh, C_sh, -, hsh⟩ := spinZ_eqL28_shift_integral
  obtain ⟨C_d, a₀_d, -, -, hdiff⟩ := spinZ_diffV_le
  -- Integrability helpers for each `n` (once `s.a n ≥ max a₀_sh a₀_d`)
  have hint_all : ∀ᶠ n in atTop,
      Integrable (spinEvalT (s.Φ n)) (nuV (s.a n)) ∧
      Integrable (spinEvalT (s.Φ n)) (narainBeff (s.a n)) ∧
      Integrable (spinEvalT (s.Φ n)) (diffV (s.a n)) ∧
      IntegrableOn (l8aHn s n) (l8aS10 (s.a n)) (nuTildeV (s.a n)) := by
    filter_upwards [hfs.tendsto_a.eventually_ge_atTop (max a₀_sh a₀_d)] with n hage
    have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
    have hL0 := (spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)
    have hF_nuV : Integrable (spinEvalT (s.Φ n)) (nuV (s.a n)) :=
      hL0.1.mono_measure (Measure.le_add_right le_rfl)
    have hF_Beff : Integrable (spinEvalT (s.Φ n)) (narainBeff (s.a n)) :=
      hL0.1.mono_measure (Measure.le_add_left le_rfl)
    have hF_meas : Measurable (spinEvalT (s.Φ n)) := (continuous_spinEvalT (hfs.test n)).measurable
    have hd := hdiff (s.a n) ((le_max_right _ _).trans hage) (hfs.test n)
    have hF_diff : Integrable (spinEvalT (s.Φ n)) (diffV (s.a n)) :=
      integrable_of_lintegral_ofReal_lt hF_meas (lt_of_le_of_lt hd ENNReal.ofReal_lt_top)
    have hF_tilde : Integrable (spinEvalT (s.Φ n)) (nuTildeV (s.a n)) := by
      rw [nuTildeV_eq_add ha2]; exact hF_nuV.add_measure hF_diff
    have h1 := hsh (s.a n) ((le_max_left _ _).trans hage) (spinEvalT (s.Φ n)) hF_meas
      (fun x y => (spinEvalT_swap (hfs.test n) x y).symm)
    have htilde_fin : ∫⁻ q, ENNReal.ofReal |spinEvalT (s.Φ n) q| ∂(nuTildeV (s.a n)) < ⊤ := by
      have := hF_tilde.hasFiniteIntegral
      unfold HasFiniteIntegral at this
      simpa [Real.eNorm_eq_ofReal_abs] using this
    have hsub_fin : ∫⁻ p in l8aS10 (s.a n), ENNReal.ofReal |l8aHn s n p - spinEvalT (s.Φ n) p|
        ∂(nuTildeV (s.a n)) < ⊤ := by
      have hEqH : l8aHn s n = nuTildeHn (s.a n) (spinEvalT (s.Φ n))
          (6 * nuTildeK (s.a n)) (3 * nuTildeK (s.a n)) := by
        unfold l8aHn; rw [hfs.N_eq n, hfs.μ_eq n]
      rw [hEqH]
      exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) htilde_fin))
    have hsub_int : IntegrableOn (fun p => l8aHn s n p - spinEvalT (s.Φ n) p)
        (l8aS10 (s.a n)) (nuTildeV (s.a n)) :=
      integrable_of_lintegral_ofReal_lt ((measurable_nuTildeHn _ _ _ hF_meas).sub hF_meas) hsub_fin
    have hHn_int : IntegrableOn (l8aHn s n) (l8aS10 (s.a n)) (nuTildeV (s.a n)) :=
      (hsub_int.add hF_tilde.restrict).congr (ae_of_all _ fun p => by simp)
    exact ⟨hF_nuV, hF_Beff, hF_diff, hHn_int⟩
  -- Step 1: `∫_{S10} |Φ_n| dν_V → 1`
  have hS10_abs : Tendsto (fun n => ∫ p in l8aS10 (s.a n), |spinEvalT (s.Φ n) p|
        ∂(nuV (s.a n))) atTop (𝓝 1) := by
    have hdiff_lim : Tendsto (fun n =>
        (∫ p in l8aS10 (s.a n), |l8aHn s n p| ∂(nuTildeV (s.a n))) -
          (∫ p in l8aS10 (s.a n), |spinEvalT (s.Φ n) p| ∂(nuV (s.a n)))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hsh_err.add hdiff_err)
      filter_upwards [hint_all] with n ⟨hF_nuV, _, hF_diff, hHn_int⟩
      have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
      have hF_tilde_base : IntegrableOn (spinEvalT (s.Φ n)) (l8aS10 (s.a n)) (nuTildeV (s.a n)) := by
        rw [IntegrableOn, nuTildeV_eq_add ha2, Measure.restrict_add]
        exact hF_nuV.restrict.add_measure hF_diff.restrict
      have hF_tilde : IntegrableOn (fun p => |spinEvalT (s.Φ n) p|) (l8aS10 (s.a n)) (nuTildeV (s.a n)) :=
        hF_tilde_base.abs
      have hsplit : ∫ p in l8aS10 (s.a n), |spinEvalT (s.Φ n) p| ∂(nuTildeV (s.a n)) =
          (∫ p in l8aS10 (s.a n), |spinEvalT (s.Φ n) p| ∂(nuV (s.a n))) +
            (∫ p in l8aS10 (s.a n), |spinEvalT (s.Φ n) p| ∂(diffV (s.a n))) := by
        rw [nuTildeV_eq_add ha2, Measure.restrict_add]
        exact integral_add_measure hF_nuV.abs.restrict hF_diff.abs.restrict
      have htri1 : |(∫ p in l8aS10 (s.a n), |l8aHn s n p| ∂(nuTildeV (s.a n))) -
            (∫ p in l8aS10 (s.a n), |spinEvalT (s.Φ n) p| ∂(nuTildeV (s.a n)))| ≤
          ∫ p in l8aS10 (s.a n), |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV (s.a n)) := by
        rw [← integral_sub hHn_int.abs hF_tilde]
        refine abs_integral_le_integral_abs.trans (integral_mono (hHn_int.abs.sub hF_tilde).abs
          (hHn_int.sub hF_tilde_base).abs
          fun p => abs_abs_sub_abs_le_abs_sub _ _)
      have hdiff_le : ∫ p in l8aS10 (s.a n), |spinEvalT (s.Φ n) p| ∂(diffV (s.a n)) ≤
          ∫ p, |spinEvalT (s.Φ n) p| ∂(diffV (s.a n)) :=
        setIntegral_le_integral hF_diff.abs (Eventually.of_forall fun _ => abs_nonneg _)
      rw [Real.norm_eq_abs]
      have hnonneg_d : 0 ≤ ∫ p in l8aS10 (s.a n), |spinEvalT (s.Φ n) p| ∂(diffV (s.a n)) :=
        integral_nonneg fun _ => abs_nonneg _
      have heq : (∫ p in l8aS10 (s.a n), |l8aHn s n p| ∂(nuTildeV (s.a n))) -
            (∫ p in l8aS10 (s.a n), |spinEvalT (s.Φ n) p| ∂(nuV (s.a n))) =
          ((∫ p in l8aS10 (s.a n), |l8aHn s n p| ∂(nuTildeV (s.a n))) -
            (∫ p in l8aS10 (s.a n), |spinEvalT (s.Φ n) p| ∂(nuTildeV (s.a n)))) +
            (∫ p in l8aS10 (s.a n), |spinEvalT (s.Φ n) p| ∂(diffV (s.a n))) := by linarith [hsplit]
      rw [heq]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hnonneg_d]; linarith)
    simpa using hH_abs.sub hdiff_lim
  -- Step 2: `M[Φ_n] = 1 = ∫_{S10} |Φ| dν_V + ∫_{S10ᶜ} |Φ| dν_V + ∫ |Φ| dB_eff`
  have hmass_decomp : ∀ n,
      (∫ p in l8aS10 (s.a n), |spinEvalT (s.Φ n) p| ∂(nuV (s.a n))) +
        (∫ p in (l8aS10 (s.a n))ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV (s.a n))) +
        (∫ p, |spinEvalT (s.Φ n) p| ∂(narainBeff (s.a n))) = 1 := by
    intro n
    have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
    have hL0 := (spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)
    have hnuV : Integrable (fun p => |spinEvalT (s.Φ n) p|) (nuV (s.a n)) :=
      hL0.2.1.mono_measure (Measure.le_add_right le_rfl)
    have hBeff : Integrable (fun p => |spinEvalT (s.Φ n) p|) (narainBeff (s.a n)) :=
      hL0.2.1.mono_measure (Measure.le_add_left le_rfl)
    rw [integral_add_compl (measurableSet_l8aS10 (s.a n)) hnuV,
      ← integral_add_measure hnuV hBeff]
    exact hfs.mass_eq n
  have hBeff_lim : Tendsto (fun n => ∫ p, |spinEvalT (s.Φ n) p| ∂(narainBeff (s.a n)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hS10_abs)
      (Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _)
      (Eventually.of_forall fun n => by
        have hnn : 0 ≤ ∫ p in (l8aS10 (s.a n))ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV (s.a n)) :=
          integral_nonneg fun _ => abs_nonneg _
        linarith [hmass_decomp n])
  have hTail_lim : Tendsto (fun n => ∫ p in (l8aS10 (s.a n))ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV (s.a n)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hS10_abs)
      (Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _)
      (Eventually.of_forall fun n => by
        have hnn : 0 ≤ ∫ p, |spinEvalT (s.Φ n) p| ∂(narainBeff (s.a n)) :=
          integral_nonneg fun _ => abs_nonneg _
        linarith [hmass_decomp n])
  have hnuV_abs_lim : Tendsto (fun n => ∫ p, |spinEvalT (s.Φ n) p| ∂(nuV (s.a n))) atTop (𝓝 1) := by
    have heq : ∀ n, ∫ p, |spinEvalT (s.Φ n) p| ∂(nuV (s.a n)) =
        1 - ∫ p, |spinEvalT (s.Φ n) p| ∂(narainBeff (s.a n)) := fun n => by
      have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
      have hL0 := (spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)
      have hnuV := hL0.2.1.mono_measure (Measure.le_add_right le_rfl)
      have hBeff := hL0.2.1.mono_measure (Measure.le_add_left le_rfl)
      have h1 : ∫ p, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n)) =
          (∫ p, |spinEvalT (s.Φ n) p| ∂(nuV (s.a n))) +
            (∫ p, |spinEvalT (s.Φ n) p| ∂(narainBeff (s.a n))) :=
        integral_add_measure hnuV hBeff
      linarith [hfs.mass_eq n]
    simp_rw [heq]
    simpa using tendsto_const_nhds.sub hBeff_lim
  -- Step 3: `∫ Φ_n dν_V → 0`
  have hnuV_sig_lim : Tendsto (fun n => ∫ p, spinEvalT (s.Φ n) p ∂(nuV (s.a n))) atTop (𝓝 0) := by
    have hdiff_lim : Tendsto (fun n =>
        (∫ p in l8aS10 (s.a n), l8aHn s n p ∂(nuTildeV (s.a n))) -
          (∫ p, spinEvalT (s.Φ n) p ∂(nuV (s.a n)))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using (hsh_err.add hdiff_err).add hTail_lim)
      filter_upwards [hint_all] with n ⟨hF_nuV, _, hF_diff, hHn_int⟩
      have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
      have hF_tilde : IntegrableOn (spinEvalT (s.Φ n)) (l8aS10 (s.a n)) (nuTildeV (s.a n)) := by
        rw [IntegrableOn, nuTildeV_eq_add ha2, Measure.restrict_add]
        exact hF_nuV.restrict.add_measure hF_diff.restrict
      have hsplit_tilde : ∫ p in l8aS10 (s.a n), spinEvalT (s.Φ n) p ∂(nuTildeV (s.a n)) =
          (∫ p in l8aS10 (s.a n), spinEvalT (s.Φ n) p ∂(nuV (s.a n))) +
            (∫ p in l8aS10 (s.a n), spinEvalT (s.Φ n) p ∂(diffV (s.a n))) := by
        rw [nuTildeV_eq_add ha2, Measure.restrict_add]
        exact integral_add_measure hF_nuV.restrict hF_diff.restrict
      have hsplit_nuV := integral_add_compl (measurableSet_l8aS10 (s.a n)) hF_nuV
      have heq : (∫ p in l8aS10 (s.a n), l8aHn s n p ∂(nuTildeV (s.a n))) -
            (∫ p, spinEvalT (s.Φ n) p ∂(nuV (s.a n))) =
          ((∫ p in l8aS10 (s.a n), (l8aHn s n p - spinEvalT (s.Φ n) p) ∂(nuTildeV (s.a n))) +
            (∫ p in l8aS10 (s.a n), spinEvalT (s.Φ n) p ∂(diffV (s.a n)))) -
            (∫ p in (l8aS10 (s.a n))ᶜ, spinEvalT (s.Φ n) p ∂(nuV (s.a n))) := by
        rw [integral_sub hHn_int hF_tilde]; linarith [hsplit_tilde, hsplit_nuV]
      have h1 : |∫ p in l8aS10 (s.a n), (l8aHn s n p - spinEvalT (s.Φ n) p) ∂(nuTildeV (s.a n))| ≤
          ∫ p in l8aS10 (s.a n), |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV (s.a n)) :=
        abs_integral_le_integral_abs
      have h2 : |∫ p in l8aS10 (s.a n), spinEvalT (s.Φ n) p ∂(diffV (s.a n))| ≤
          ∫ p, |spinEvalT (s.Φ n) p| ∂(diffV (s.a n)) :=
        abs_integral_le_integral_abs.trans
          (setIntegral_le_integral hF_diff.abs (Eventually.of_forall fun _ => abs_nonneg _))
      have h3 : |∫ p in (l8aS10 (s.a n))ᶜ, spinEvalT (s.Φ n) p ∂(nuV (s.a n))| ≤
          ∫ p in (l8aS10 (s.a n))ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV (s.a n)) :=
        abs_integral_le_integral_abs
      rw [Real.norm_eq_abs, heq]
      have ha1 := abs_sub
        ((∫ p in l8aS10 (s.a n), (l8aHn s n p - spinEvalT (s.Φ n) p) ∂(nuTildeV (s.a n))) +
          (∫ p in l8aS10 (s.a n), spinEvalT (s.Φ n) p ∂(diffV (s.a n))))
        (∫ p in (l8aS10 (s.a n))ᶜ, spinEvalT (s.Φ n) p ∂(nuV (s.a n)))
      have ha2' := abs_add_le
        (∫ p in l8aS10 (s.a n), (l8aHn s n p - spinEvalT (s.Φ n) p) ∂(nuTildeV (s.a n)))
        (∫ p in l8aS10 (s.a n), spinEvalT (s.Φ n) p ∂(diffV (s.a n)))
      linarith
    simpa using hH_sig.sub hdiff_lim
  -- Step 4: sign masses `∫ (Φ_n)_± dν_V → 1/2`
  have hpos_lim : Tendsto (fun n => ∫ p, max (spinEvalT (s.Φ n) p) 0 ∂(nuV (s.a n)))
      atTop (𝓝 (1 / 2)) := by
    have heq : ∀ n, ∫ p, max (spinEvalT (s.Φ n) p) 0 ∂(nuV (s.a n)) =
        ((∫ p, |spinEvalT (s.Φ n) p| ∂(nuV (s.a n))) +
          (∫ p, spinEvalT (s.Φ n) p ∂(nuV (s.a n)))) / 2 := fun n => by
      have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
      have hF_nuV := ((spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)).1.mono_measure
        (Measure.le_add_right le_rfl)
      rw [← integral_add hF_nuV.abs hF_nuV, ← integral_div]
      congr 1; ext p
      rcases le_or_gt 0 (spinEvalT (s.Φ n) p) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h.le, abs_of_neg h]; ring
    simp_rw [heq]
    simpa using (hnuV_abs_lim.add hnuV_sig_lim).div_const 2
  have hneg_lim : Tendsto (fun n => ∫ p, max (-spinEvalT (s.Φ n) p) 0 ∂(nuV (s.a n)))
      atTop (𝓝 (1 / 2)) := by
    have heq : ∀ n, ∫ p, max (-spinEvalT (s.Φ n) p) 0 ∂(nuV (s.a n)) =
        ((∫ p, |spinEvalT (s.Φ n) p| ∂(nuV (s.a n))) -
          (∫ p, spinEvalT (s.Φ n) p ∂(nuV (s.a n)))) / 2 := fun n => by
      have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
      have hF_nuV := ((spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)).1.mono_measure
        (Measure.le_add_right le_rfl)
      rw [← integral_sub hF_nuV.abs hF_nuV, ← integral_div]
      congr 1; ext p
      rcases le_or_gt 0 (spinEvalT (s.Φ n) p) with h | h
      · rw [max_eq_right (by linarith), abs_of_nonneg h]; ring
      · rw [max_eq_left (by linarith), abs_of_neg h]; ring
    simp_rw [heq]
    simpa using (hnuV_abs_lim.sub hnuV_sig_lim).div_const 2
  -- Step 5: `Φ_{n,vac} → 0` via `spinZ_muRef_pairing_full` and `eq:L17`
  have hvac_lim : Tendsto (fun n => spinPhiVac (s.a n) (s.Φ n)) atTop (𝓝 0) := by
    have hmu_sig : Tendsto (fun n => ∫ p, spinEvalT (s.Φ n) p ∂(muPlus (s.a n))) atTop (𝓝 0) := by
      have hBeff_sig : Tendsto (fun n => ∫ p, spinEvalT (s.Φ n) p ∂(narainBeff (s.a n)))
          atTop (𝓝 0) :=
        squeeze_zero_norm (fun _ => abs_integral_le_integral_abs) hBeff_lim
      have heq : ∀ n, ∫ p, spinEvalT (s.Φ n) p ∂(muPlus (s.a n)) =
          (∫ p, spinEvalT (s.Φ n) p ∂(nuV (s.a n))) +
            (∫ p, spinEvalT (s.Φ n) p ∂(narainBeff (s.a n))) := fun n => by
        have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
        have hF := ((spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)).1
        exact integral_add_measure (hF.mono_measure (Measure.le_add_right le_rfl))
          (hF.mono_measure (Measure.le_add_left le_rfl))
      simp_rw [heq]
      simpa using hnuV_sig_lim.add hBeff_sig
    have hdiff_vac : Tendsto (fun n => spinPhiVac (s.a n) (s.Φ n) +
        ∫ p, spinEvalT (s.Φ n) p ∂(muPlus (s.a n))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hsig_err
      obtain ⟨hp, hn, hpair⟩ := spinZ_muRef_pairing_full (hfs.a_ge n) (hfs.test n)
      have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
      have hF_mu := ((spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)).1
      have hσp : Integrable (spinEvalT (s.Φ n)) (sigmaErrPos (s.a n)) :=
        hp.mono_measure (Measure.le_add_left le_rfl)
      have e1 : ∫ p, spinEvalT (s.Φ n) p ∂(muRefPos (s.a n)) =
          (∫ p, spinEvalT (s.Φ n) p ∂(muPlus (s.a n))) +
            (∫ p, spinEvalT (s.Φ n) p ∂(sigmaErrPos (s.a n))) :=
        integral_add_measure hF_mu hσp
      have e2 : muRefIntegral (s.a n) (spinEvalT (s.Φ n)) =
          (∫ p, spinEvalT (s.Φ n) p ∂(muRefPos (s.a n))) -
            (∫ p, spinEvalT (s.Φ n) p ∂(sigmaErrNeg (s.a n))) := rfl
      have e3 : ∫ p, |spinEvalT (s.Φ n) p| ∂(sigmaErrAbs (s.a n)) =
          (∫ p, |spinEvalT (s.Φ n) p| ∂(sigmaErrPos (s.a n))) +
            (∫ p, |spinEvalT (s.Φ n) p| ∂(sigmaErrNeg (s.a n))) :=
        integral_add_measure hσp.abs hn.abs
      have heq : spinPhiVac (s.a n) (s.Φ n) + ∫ p, spinEvalT (s.Φ n) p ∂(muPlus (s.a n)) =
          (∫ p, spinEvalT (s.Φ n) p ∂(sigmaErrNeg (s.a n))) -
            (∫ p, spinEvalT (s.Φ n) p ∂(sigmaErrPos (s.a n))) := by
        rw [e2, e1] at hpair; linarith
      rw [Real.norm_eq_abs, heq, e3]
      calc |(∫ p, spinEvalT (s.Φ n) p ∂(sigmaErrNeg (s.a n))) -
              (∫ p, spinEvalT (s.Φ n) p ∂(sigmaErrPos (s.a n)))|
          ≤ |∫ p, spinEvalT (s.Φ n) p ∂(sigmaErrNeg (s.a n))| +
              |∫ p, spinEvalT (s.Φ n) p ∂(sigmaErrPos (s.a n))| := abs_sub _ _
        _ ≤ (∫ p, |spinEvalT (s.Φ n) p| ∂(sigmaErrNeg (s.a n))) +
              (∫ p, |spinEvalT (s.Φ n) p| ∂(sigmaErrPos (s.a n))) :=
            add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
        _ = (∫ p, |spinEvalT (s.Φ n) p| ∂(sigmaErrPos (s.a n))) +
              (∫ p, |spinEvalT (s.Φ n) p| ∂(sigmaErrNeg (s.a n))) := add_comm _ _
    simpa using hdiff_vac.sub hmu_sig
  exact ⟨hBeff_lim, hTail_lim, hnuV_sig_lim, hpos_lim, hneg_lim, hvac_lim⟩

/-- **Global spin concentration (`spinnotes:L8a`, lines 1479–1482):**
combining `spinZ_L8a_local_spin_vanish` (with `2δ < η · (c_g α_*/2)`) and omitted-mass tightness,
for every `η > 0`, `∫_{|p.1 - p.2| ≥ η a^{2/3}} |Φ_n| dμ_+ → 0`. -/
lemma l8a_global_spin_concentration {u₁ : ℕ → ℝ} {s : L8Seq} (hC1 : 0 < s.C1)
    (hfs : L8MovingFeasible u₁ s)
    (htight : ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ n in atTop,
      ∫ p in l8aS10 (s.a n), (1 - l8aRetain s.C1 (s.a n) R p) *
        |l8aHn s n p| ∂(nuTildeV (s.a n)) ≤ ε)
    (hBeff : Tendsto (fun n => ∫ p, |spinEvalT (s.Φ n) p| ∂(narainBeff (s.a n))) atTop (𝓝 0))
    (hTail : Tendsto (fun n => ∫ p in (l8aS10 (s.a n))ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV (s.a n)))
      atTop (𝓝 0))
    (hloc_spin : ∀ δ > 0, ∀ R : ℝ, 0 ≤ R →
      Tendsto (fun n => ∑ j ∈ Finset.range (s.J n),
        if 2 * δ ≤ airyLambda (s.a n) j then
          s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖
        else 0) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => ∫ p in {p : ℝ × ℝ | η * (s.a n) ^ (2 / 3 : ℝ) ≤ |p.1 - p.2|},
        |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n))) atTop (𝓝 0) := by
  obtain ⟨hsh_err, -, -⟩ := l8a_L5_errors hfs
  obtain ⟨a₀_sh, _, _, hsh_i⟩ := spinZ_eqL28_shift_integral
  obtain ⟨_, a₀_d, _, _, hdiff_i⟩ := spinZ_diffV_le
  obtain ⟨a_c, _, ha_c, _, hCardy⟩ := cardySliceRatio_window_bounds (C1 := s.C1) (K2 := 1) hC1 one_pos
  -- Choose `δ > 0` with `2 δ < η * (c_g * α_* / 2)` so `j ≥ η a^{2/3} ⇒ λ_j ≥ 2 δ`
  set epsConst : ℝ := cg * airyAlphaConst / 2
  have hepsConst : 0 < epsConst := by
    have := cg_pos; have := airyAlphaConst_pos; positivity
  set δ : ℝ := η * epsConst / 4
  have hδ : 0 < δ := by positivity
  have hlam_ge : ∀ {a : ℝ}, 0 < a → ∀ j : ℕ, η * a ^ (2 / 3 : ℝ) ≤ (j : ℝ) →
      2 * δ ≤ airyLambda a j := by
    intro a ha j hj
    have hlam_eq : airyLambda a j = epsConst * ((j : ℝ) * a ^ (-(2 / 3 : ℝ))) := by
      unfold airyLambda airyEps epsConst
      unfold airyAlphaConst
      ring
    have hprod : a ^ (2 / 3 : ℝ) * a ^ (-(2 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add ha]; norm_num
    have hja : η ≤ (j : ℝ) * a ^ (-(2 / 3 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg ha.le (-(2 / 3 : ℝ)))
      calc η = η * (a ^ (2 / 3 : ℝ) * a ^ (-(2 / 3 : ℝ))) := by rw [hprod, mul_one]
        _ = η * a ^ (2 / 3 : ℝ) * a ^ (-(2 / 3 : ℝ)) := by ring
        _ ≤ (j : ℝ) * a ^ (-(2 / 3 : ℝ)) := this
    rw [hlam_eq]
    have := mul_le_mul_of_nonneg_left hja hepsConst.le
    dsimp only [δ]; nlinarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := htight (ε / 5) (by linarith)
  set R : ℝ := max R₀ 1
  have hR_ge : R₀ ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := by linarith [le_max_right R₀ 1]
  have hlogR : ∀ᶠ a : ℝ in atTop, R ≤ 1 * (Real.log a) ^ (2 / 3 : ℝ) :=
    eventually_le_log_rpow 1 R one_pos
  have hE_bd : ∀ᶠ a : ℝ in atTop, airyScale a * R ≤ 9 * a := by
    have hsm := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3)
      (airyScaleFactor * R) 9 (by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsm] with a ha h
    have hsc : airyScale a = airyScaleFactor * a ^ (1 / 3 : ℝ) := by
      unfold airyScale airyScaleFactor; rw [Real.mul_rpow (by norm_num) ha.le, mul_assoc]
    rw [hsc]
    have hpow : a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ)) * a := by
      calc a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ) + 1) := by congr 1; norm_num
        _ = a ^ (-(2 / 3 : ℝ)) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
        _ = a ^ (-(2 / 3 : ℝ)) * a := by rw [Real.rpow_one]
    calc airyScaleFactor * a ^ (1 / 3 : ℝ) * R
        = (a ^ (-(2 / 3 : ℝ)) * (airyScaleFactor * R)) * a := by rw [hpow]; ring
      _ ≤ 9 * a := mul_le_mul_of_nonneg_right h ha.le
  have hloc_ev := (hloc_spin δ hδ R hR0).eventually (gt_mem_nhds (show 0 < ε / 20 by linarith))
  have hsh_ev := hsh_err.eventually (gt_mem_nhds (show 0 < ε / 5 by linarith))
  have hBeff_ev := hBeff.eventually (gt_mem_nhds (show 0 < ε / 5 by linarith))
  have hTail_ev := hTail.eventually (gt_mem_nhds (show 0 < ε / 5 by linarith))
  have hev := (hR₀ R hR_ge).and (hloc_ev.and (hsh_ev.and (hBeff_ev.and (hTail_ev.and
    ((hfs.tendsto_a.eventually_ge_atTop (max a_c (max a₀_sh a₀_d))).and
      ((hfs.tendsto_a.eventually hlogR).and (hfs.tendsto_a.eventually hE_bd)))))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hom_n, hloc_n, hsh_n, hBeff_n, hTail_n, hage, hlog, hER⟩ := hN₀ n hn
  have hac : a_c ≤ s.a n := (le_max_left _ _).trans hage
  have ha_sh : a₀_sh ≤ s.a n := (le_max_left _ _).trans ((le_max_right _ _).trans hage)
  have ha_d : a₀_d ≤ s.a n := (le_max_right _ _).trans ((le_max_right _ _).trans hage)
  set a := s.a n
  set S_spin : Set (ℝ × ℝ) := {p : ℝ × ℝ | η * a ^ (2 / 3 : ℝ) ≤ |p.1 - p.2|}
  have hSspin_m : MeasurableSet S_spin :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
  have ha2 : 2 ≤ a := by linarith [hfs.a_ge n]
  have ha0 : 0 < a := by linarith
  have hL0 := (spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)
  have hF_nuV : Integrable (fun p => |spinEvalT (s.Φ n) p|) (nuV a) :=
    hL0.2.1.mono_measure (Measure.le_add_right le_rfl)
  have hF_Beff : Integrable (fun p => |spinEvalT (s.Φ n) p|) (narainBeff a) :=
    hL0.2.1.mono_measure (Measure.le_add_left le_rfl)
  -- Step 1: `∫_{S_spin} |Φ| dμ_+ ≤ ∫_{S_spin ∩ S10} |Φ| dν_V + ∫_{S10ᶜ} |Φ| dν_V + ∫ |Φ| dB_eff`
  have hstep1 : ∫ p in S_spin, |spinEvalT (s.Φ n) p| ∂(muPlus a) ≤
      (∫ p in S_spin ∩ l8aS10 a, |spinEvalT (s.Φ n) p| ∂(nuV a)) +
        (∫ p in (l8aS10 a)ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV a)) +
        (∫ p, |spinEvalT (s.Φ n) p| ∂(narainBeff a)) := by
    rw [show muPlus a = nuV a + narainBeff a from rfl, Measure.restrict_add,
      integral_add_measure hF_nuV.restrict hF_Beff.restrict]
    have hBeff_le : ∫ p in S_spin, |spinEvalT (s.Φ n) p| ∂(narainBeff a) ≤
        ∫ p, |spinEvalT (s.Φ n) p| ∂(narainBeff a) :=
      setIntegral_le_integral hF_Beff (Eventually.of_forall fun _ => abs_nonneg _)
    have hnuV_split : ∫ p in S_spin, |spinEvalT (s.Φ n) p| ∂(nuV a) =
        (∫ p in S_spin ∩ l8aS10 a, |spinEvalT (s.Φ n) p| ∂(nuV a)) +
          (∫ p in S_spin ∩ (l8aS10 a)ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV a)) := by
      rw [← setIntegral_union (disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)
        (hSspin_m.inter (measurableSet_l8aS10 a).compl) hF_nuV.restrict hF_nuV.restrict,
        ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    have hTail_le : ∫ p in S_spin ∩ (l8aS10 a)ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV a) ≤
        ∫ p in (l8aS10 a)ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV a) :=
      setIntegral_mono_set hF_nuV.restrict (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall fun _ hp => hp.2)
    linarith
  -- Step 2: `∫_{S_spin ∩ S10} |Φ| dν_V ≤ ∫_{S_spin ∩ W} p_{n,R} |H_n| dν̃_V + ∫_{S10} (1 - p_{n,R}) |H_n| dν̃_V + ∫_{S10} |H_n - Φ| dν̃_V`
  set J₁ := 2 * airyJMax s.C1 a
  have hwin := hCardy hac (j := J₁) (u := R) le_rfl (by rw [abs_of_nonneg hR0]; exact hlog)
  have hcardy_hi : ∀ j ≤ J₁, ∀ u ∈ Icc (-R) R, cardySliceRatio a j u ≤ 2 := fun j hj u hu =>
    (hCardy hac hj ((abs_le.2 hu).trans hlog)).2.2.2.2
  have hW_sub : l8aWindow a R J₁ ⊆ l8aS10 a := fun p hp => by
    show p.1 + p.2 ≤ 10 * a; have := kappaStar_lt_one; nlinarith [hp.1.2]
  -- Bound the retained high-spin piece via `setLIntegral_nuTildeV_abs_airyHShifted_Icc`
  let χ' : ℕ → ℝ := fun j => if 2 * δ ≤ airyLambda a j then airyChi s.C1 a j else 0
  have hχ'0 : ∀ j, 0 ≤ χ' j := fun j => by
    dsimp only [χ']; split_ifs; exact airyChi_nonneg _ _ j; exact le_rfl
  have hret_lint : ∫⁻ p in S_spin ∩ l8aS10 a,
        ENNReal.ofReal (l8aRetain s.C1 a R p * |l8aHn s n p|) ∂(nuTildeV a) ≤
      ENNReal.ofReal (4 * ∑ j ∈ Finset.range (s.J n),
        if 2 * δ ≤ airyLambda a j then
          s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖
        else 0) := by
    have hle1 : ∫⁻ p in S_spin ∩ l8aS10 a,
          ENNReal.ofReal (l8aRetain s.C1 a R p * |l8aHn s n p|) ∂(nuTildeV a) ≤
        ∫⁻ p in l8aWindow a R J₁,
          ENNReal.ofReal (χ' (round (p.1 - p.2)).natAbs * |l8aHn s n p|) ∂(nuTildeV a) := by
      rw [← lintegral_indicator (hSspin_m.inter (measurableSet_l8aS10 a)),
        ← lintegral_indicator (measurableSet_l8aWindow a R J₁)]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_nuTildeV_abs_sub_eq_round a] with p hp_rd
      by_cases hpW : p ∈ l8aWindow a R J₁
      · rw [Set.indicator_of_mem hpW]
        by_cases hpS : p ∈ S_spin ∩ l8aS10 a
        · rw [Set.indicator_of_mem hpS]
          have hj_ge : η * a ^ (2 / 3 : ℝ) ≤ ((round (p.1 - p.2)).natAbs : ℝ) := by
            rw [← hp_rd]; exact hpS.1
          have hlam := hlam_ge ha0 (round (p.1 - p.2)).natAbs hj_ge
          have hpW' : p ∈ l8aWindow a R (2 * airyJMax s.C1 a) := hpW
          simp only [l8aRetain, Set.indicator_of_mem hpW', χ', hlam, ↓reduceIte]
          exact le_rfl
        · rw [Set.indicator_of_notMem hpS]; exact bot_le
      · by_cases hpS : p ∈ S_spin ∩ l8aS10 a
        · rw [Set.indicator_of_mem hpS, Set.indicator_of_notMem hpW]
          have hpW' : p ∉ l8aWindow a R (2 * airyJMax s.C1 a) := hpW
          simp only [l8aRetain, Set.indicator_of_notMem hpW', zero_mul, ENNReal.ofReal_zero]
          exact le_rfl
        · rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hpW]
    have hHn_eq : l8aHn s n = nuTildeHn a (spinEvalT (s.Φ n)) (s.N n) (s.μ n) := rfl
    have hbox := setLIntegral_nuTildeV_abs_airyHShifted_Icc ha2 (hfs.test n) (s.N n) (s.μ n) J₁
      (by linarith : -R ≤ R) hwin.2.1 hwin.1 hχ'0
    refine hle1.trans (le_trans (le_of_eq hbox) (ENNReal.ofReal_le_ofReal ?_))
    rw [show (4 : ℝ) * _ = 2 * (2 * _) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.mul_sum]
    have hJeq : s.J n = J₁ + 1 := rfl
    rw [hJeq]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjle : j ≤ J₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjr : (j : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast hjle
    dsimp only [χ']
    by_cases hcond : 2 * δ ≤ airyLambda a j
    · simp only [hcond, ↓reduceIte]
      have hcontH : ContinuousOn (fun u : ℝ => ‖airyHShifted a (s.Φ n) (s.N n) (s.μ n) j 0 (u : ℂ)‖)
          (Icc (-R) R) :=
        (continuousOn_airyHShifted_real ha0 (hfs.test n) _ _ j
          (hjr.trans hwin.2.1) (lt_of_le_of_lt hjr hwin.1).le).norm
      have hcontR := (continuousOn_cardySliceRatio ha2 j (lt_of_le_of_lt hjr hwin.1)).mul hcontH
      have hI : ∫ u in (-R)..R, cardySliceRatio a j u *
            ‖airyHShifted a (s.Φ n) (s.N n) (s.μ n) j 0 (u : ℂ)‖ ≤
          2 * ∫ u in (-R)..R, ‖airyHShifted a (s.Φ n) (s.N n) (s.μ n) j 0 (u : ℂ)‖ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on (by linarith)
          (hcontR.intervalIntegrable_of_Icc (by linarith))
          ((hcontH.intervalIntegrable_of_Icc (by linarith)).const_mul 2)
          fun u hu => mul_le_mul_of_nonneg_right (hcardy_hi j hjle u hu) (norm_nonneg _)
      have hnn : 0 ≤ airyW j * airyChi s.C1 a j :=
        mul_nonneg (airyW_nonneg j) (airyChi_nonneg s.C1 a j)
      have hωeq : s.ω n j = airyW j * airyChi s.C1 a j := rfl
      have hHeq : s.H n j = airyHShifted a (s.Φ n) (s.N n) (s.μ n) j 0 := rfl
      rw [hωeq, hHeq]
      nlinarith
    · simp only [hcond, ↓reduceIte, mul_zero, zero_mul]
      exact le_rfl
  -- Now bound `∫_{S_spin ∩ S10} |Φ| dν_V` via `ENNReal` lintegral
  have hstep2_lint : ∫⁻ p in S_spin ∩ l8aS10 a, ENNReal.ofReal |spinEvalT (s.Φ n) p| ∂(nuV a) ≤
      ENNReal.ofReal (4 * (∑ j ∈ Finset.range (s.J n),
          if 2 * δ ≤ airyLambda a j then s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ else 0) +
        (∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * |l8aHn s n p| ∂(nuTildeV a)) +
        (∫ p in l8aS10 a, |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV a))) := by
    have hnuV_le : nuV a ≤ nuTildeV a := by rw [nuTildeV_eq_add ha2]; exact Measure.le_add_right le_rfl
    have hF_meas : Measurable (spinEvalT (s.Φ n)) := (continuous_spinEvalT (hfs.test n)).measurable
    have hH_meas : Measurable (l8aHn s n) := measurable_nuTildeHn _ _ _ hF_meas
    have hF_diff : Integrable (spinEvalT (s.Φ n)) (diffV a) :=
      integrable_of_lintegral_ofReal_lt hF_meas
        (lt_of_le_of_lt (hdiff_i a ha_d (hfs.test n)) ENNReal.ofReal_lt_top)
    have hF_tilde : Integrable (spinEvalT (s.Φ n)) (nuTildeV a) := by
      rw [nuTildeV_eq_add ha2]; exact (hL0.1.mono_measure (Measure.le_add_right le_rfl)).add_measure hF_diff
    have htilde_fin : ∫⁻ q, ENNReal.ofReal |spinEvalT (s.Φ n) q| ∂(nuTildeV a) < ⊤ := by
      have := hF_tilde.hasFiniteIntegral; unfold HasFiniteIntegral at this
      simpa [Real.eNorm_eq_ofReal_abs] using this
    have hsub_int : IntegrableOn (fun p => l8aHn s n p - spinEvalT (s.Φ n) p) (l8aS10 a) (nuTildeV a) := by
      have h1 := hsh_i a ha_sh (spinEvalT (s.Φ n)) hF_meas
        (fun x y => (spinEvalT_swap (hfs.test n) x y).symm)
      have hEqH : l8aHn s n = nuTildeHn a (spinEvalT (s.Φ n)) (6 * nuTildeK a) (3 * nuTildeK a) := by
        unfold l8aHn; rw [hfs.N_eq n, hfs.μ_eq n]
      refine integrable_of_lintegral_ofReal_lt (hH_meas.sub hF_meas) ?_
      rw [hEqH]
      exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) htilde_fin))
    have hHn_int : IntegrableOn (l8aHn s n) (l8aS10 a) (nuTildeV a) :=
      (hsub_int.add hF_tilde.restrict).congr (ae_of_all _ fun p => by simp)
    have hom_int : IntegrableOn (fun p => (1 - l8aRetain s.C1 a R p) * |l8aHn s n p|)
        (l8aS10 a) (nuTildeV a) :=
      hHn_int.abs.mono'
        ((measurable_const.sub (measurable_l8aRetain s.C1 a R)).mul
          (continuous_abs.measurable.comp hH_meas)).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [l8aRetain_le_one s.C1 a R p]), abs_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [l8aRetain_nonneg s.C1 a R p]))
    have hm1 : Measurable (fun p => ENNReal.ofReal (l8aRetain s.C1 a R p * |l8aHn s n p|)) :=
      ENNReal.measurable_ofReal.comp ((measurable_l8aRetain s.C1 a R).mul
        (continuous_abs.measurable.comp hH_meas))
    have hm2 : Measurable (fun p => ENNReal.ofReal ((1 - l8aRetain s.C1 a R p) * |l8aHn s n p|)) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.sub (measurable_l8aRetain s.C1 a R)).mul
        (continuous_abs.measurable.comp hH_meas))
    have hm12 : Measurable (fun p => ENNReal.ofReal (l8aRetain s.C1 a R p * |l8aHn s n p|) +
        ENNReal.ofReal ((1 - l8aRetain s.C1 a R p) * |l8aHn s n p|)) := hm1.add hm2
    have hnn_sum : 0 ≤ ∑ j ∈ Finset.range (s.J n),
        if 2 * δ ≤ airyLambda a j then s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ else 0 :=
      Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact mul_nonneg (s.ω_nonneg n j) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _)
        · exact le_rfl
    have hnn_om : 0 ≤ ∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * |l8aHn s n p| ∂(nuTildeV a) :=
      integral_nonneg fun p => mul_nonneg (by linarith [l8aRetain_le_one s.C1 a R p]) (abs_nonneg _)
    have hnn_sh : 0 ≤ ∫ p in l8aS10 a, |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV a) :=
      integral_nonneg fun _ => abs_nonneg _
    have hpt : ∀ p, ENNReal.ofReal |spinEvalT (s.Φ n) p| ≤
        ENNReal.ofReal (l8aRetain s.C1 a R p * |l8aHn s n p|) +
          ENNReal.ofReal ((1 - l8aRetain s.C1 a R p) * |l8aHn s n p|) +
          ENNReal.ofReal |l8aHn s n p - spinEvalT (s.Φ n) p| := fun p => by
      have hp0 := l8aRetain_nonneg s.C1 a R p
      have hp1 := l8aRetain_le_one s.C1 a R p
      rw [← ENNReal.ofReal_add (mul_nonneg hp0 (abs_nonneg _)) (mul_nonneg (by linarith) (abs_nonneg _)),
        ← ENNReal.ofReal_add (by nlinarith [abs_nonneg (l8aHn s n p)]) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri := abs_sub_abs_le_abs_sub (spinEvalT (s.Φ n) p) (l8aHn s n p)
      rw [abs_sub_comm] at htri
      linarith [le_abs_self (|spinEvalT (s.Φ n) p| - |l8aHn s n p|)]
    calc ∫⁻ p in S_spin ∩ l8aS10 a, ENNReal.ofReal |spinEvalT (s.Φ n) p| ∂(nuV a)
        ≤ ∫⁻ p in S_spin ∩ l8aS10 a, ENNReal.ofReal |spinEvalT (s.Φ n) p| ∂(nuTildeV a) :=
          lintegral_mono' (Measure.restrict_mono_measure hnuV_le _) le_rfl
      _ ≤ ∫⁻ p in S_spin ∩ l8aS10 a,
            (ENNReal.ofReal (l8aRetain s.C1 a R p * |l8aHn s n p|) +
              ENNReal.ofReal ((1 - l8aRetain s.C1 a R p) * |l8aHn s n p|) +
              ENNReal.ofReal |l8aHn s n p - spinEvalT (s.Φ n) p|) ∂(nuTildeV a) :=
          lintegral_mono hpt
      _ = (∫⁻ p in S_spin ∩ l8aS10 a, ENNReal.ofReal (l8aRetain s.C1 a R p * |l8aHn s n p|) ∂(nuTildeV a)) +
          (∫⁻ p in S_spin ∩ l8aS10 a, ENNReal.ofReal ((1 - l8aRetain s.C1 a R p) * |l8aHn s n p|) ∂(nuTildeV a)) +
          (∫⁻ p in S_spin ∩ l8aS10 a, ENNReal.ofReal |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV a)) := by
          rw [lintegral_add_left hm12, lintegral_add_left hm1]
      _ ≤ ENNReal.ofReal (4 * ∑ j ∈ Finset.range (s.J n),
            if 2 * δ ≤ airyLambda a j then s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ else 0) +
          (∫⁻ p in l8aS10 a, ENNReal.ofReal ((1 - l8aRetain s.C1 a R p) * |l8aHn s n p|) ∂(nuTildeV a)) +
          (∫⁻ p in l8aS10 a, ENNReal.ofReal |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV a)) :=
          add_le_add (add_le_add hret_lint (lintegral_mono_set inter_subset_right))
            (lintegral_mono_set inter_subset_right)
      _ = ENNReal.ofReal (4 * ∑ j ∈ Finset.range (s.J n),
            if 2 * δ ≤ airyLambda a j then s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ else 0) +
          ENNReal.ofReal (∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * |l8aHn s n p| ∂(nuTildeV a)) +
          ENNReal.ofReal (∫ p in l8aS10 a, |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV a)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hom_int
                (Eventually.of_forall fun p => mul_nonneg (by linarith [l8aRetain_le_one s.C1 a R p]) (abs_nonneg _)),
              ofReal_integral_eq_lintegral_ofReal hsub_int.abs (Eventually.of_forall fun _ => abs_nonneg _)]
      _ = ENNReal.ofReal (4 * (∑ j ∈ Finset.range (s.J n),
            if 2 * δ ≤ airyLambda a j then s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ else 0) +
          (∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * |l8aHn s n p| ∂(nuTildeV a)) +
          (∫ p in l8aS10 a, |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV a))) := by
          rw [← ENNReal.ofReal_add (by positivity) hnn_om, ← ENNReal.ofReal_add (by linarith) hnn_sh]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hstep2 : ∫ p in S_spin ∩ l8aS10 a, |spinEvalT (s.Φ n) p| ∂(nuV a) ≤
      4 * (∑ j ∈ Finset.range (s.J n),
          if 2 * δ ≤ airyLambda a j then s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ else 0) +
        (∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * |l8aHn s n p| ∂(nuTildeV a)) +
        (∫ p in l8aS10 a, |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV a)) := by
    have hnn : 0 ≤ 4 * (∑ j ∈ Finset.range (s.J n),
          if 2 * δ ≤ airyLambda a j then s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ else 0) +
        (∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * |l8aHn s n p| ∂(nuTildeV a)) +
        (∫ p in l8aS10 a, |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV a)) := by
      have h1 : 0 ≤ ∑ j ∈ Finset.range (s.J n),
          if 2 * δ ≤ airyLambda a j then s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ else 0 :=
        Finset.sum_nonneg fun j _ => by
          split_ifs
          · exact mul_nonneg (s.ω_nonneg n j) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _)
          · exact le_rfl
      have h2 : 0 ≤ ∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * |l8aHn s n p| ∂(nuTildeV a) :=
        integral_nonneg fun p => mul_nonneg (by linarith [l8aRetain_le_one s.C1 a R p]) (abs_nonneg _)
      have h3 : 0 ≤ ∫ p in l8aS10 a, |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV a) :=
        integral_nonneg fun _ => abs_nonneg _
      linarith
    exact real_integral_le_of_lintegral hF_nuV.restrict (fun _ => abs_nonneg _) hnn hstep2_lint
  linarith

/-- **Energy tightness (`spinnotes:L8a`, lines 1483–1487):**
`lim_{R → ∞} limsup_{n → ∞} ∫_{|κ_* a_n - (p.1 + p.2)| > R s_{a_n}} |Φ_n| dμ_+ = 0`. -/
lemma l8a_energy_tight {u₁ : ℕ → ℝ} {s : L8Seq} (hfs : L8MovingFeasible u₁ s)
    (htight : ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ n in atTop,
      ∫ p in l8aS10 (s.a n), (1 - l8aRetain s.C1 (s.a n) R p) *
        |l8aHn s n p| ∂(nuTildeV (s.a n)) ≤ ε)
    (hBeff : Tendsto (fun n => ∫ p, |spinEvalT (s.Φ n) p| ∂(narainBeff (s.a n))) atTop (𝓝 0))
    (hTail : Tendsto (fun n => ∫ p in (l8aS10 (s.a n))ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV (s.a n)))
      atTop (𝓝 0)) :
    ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ n in atTop,
      ∫ p in {p : ℝ × ℝ | R * airyScale (s.a n) < |kappaStar * s.a n - (p.1 + p.2)|},
        |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n)) ≤ ε := by
  obtain ⟨hsh_err, -, -⟩ := l8a_L5_errors hfs
  obtain ⟨a₀_sh, C_sh, -, hsh⟩ := spinZ_eqL28_shift_integral
  obtain ⟨C_d, a₀_d, -, -, hdiff⟩ := spinZ_diffV_le
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := htight (ε / 4) (by linarith)
  refine ⟨R₀, fun R hR => ?_⟩
  filter_upwards [hR₀ R hR, hsh_err.eventually (ge_mem_nhds (show 0 < ε / 4 by linarith)),
      hBeff.eventually (ge_mem_nhds (show 0 < ε / 4 by linarith)),
      hTail.eventually (ge_mem_nhds (show 0 < ε / 4 by linarith)),
      hfs.tendsto_a.eventually_ge_atTop (max a₀_sh a₀_d)] with
      n hom_n hsh_n hBeff_n hTail_n hage
  set a := s.a n
  set S_en : Set (ℝ × ℝ) := {p : ℝ × ℝ | R * airyScale a < |kappaStar * a - (p.1 + p.2)|}
  have hSen_m : MeasurableSet S_en :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_const.sub (measurable_fst.add measurable_snd)))
  have ha2 : 2 ≤ a := by linarith [hfs.a_ge n]
  have hL0 := (spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)
  have hF_nuV : Integrable (fun p => |spinEvalT (s.Φ n) p|) (nuV a) :=
    hL0.2.1.mono_measure (Measure.le_add_right le_rfl)
  have hF_Beff : Integrable (fun p => |spinEvalT (s.Φ n) p|) (narainBeff a) :=
    hL0.2.1.mono_measure (Measure.le_add_left le_rfl)
  have hF_meas : Measurable (spinEvalT (s.Φ n)) := (continuous_spinEvalT (hfs.test n)).measurable
  have hH_meas : Measurable (l8aHn s n) := measurable_nuTildeHn _ _ _ hF_meas
  have hF_diff : Integrable (spinEvalT (s.Φ n)) (diffV a) :=
    integrable_of_lintegral_ofReal_lt hF_meas
      (lt_of_le_of_lt (hdiff a ((le_max_right _ _).trans hage) (hfs.test n)) ENNReal.ofReal_lt_top)
  have hF_tilde : Integrable (spinEvalT (s.Φ n)) (nuTildeV a) := by
    rw [nuTildeV_eq_add ha2]; exact (hL0.1.mono_measure (Measure.le_add_right le_rfl)).add_measure hF_diff
  have htilde_fin : ∫⁻ q, ENNReal.ofReal |spinEvalT (s.Φ n) q| ∂(nuTildeV a) < ⊤ := by
    have := hF_tilde.hasFiniteIntegral; unfold HasFiniteIntegral at this
    simpa [Real.eNorm_eq_ofReal_abs] using this
  have hsub_int : IntegrableOn (fun p => l8aHn s n p - spinEvalT (s.Φ n) p) (l8aS10 a) (nuTildeV a) := by
    have h1 := hsh a ((le_max_left _ _).trans hage) (spinEvalT (s.Φ n)) hF_meas
      (fun x y => (spinEvalT_swap (hfs.test n) x y).symm)
    have hEqH : l8aHn s n = nuTildeHn a (spinEvalT (s.Φ n)) (6 * nuTildeK a) (3 * nuTildeK a) := by
      unfold l8aHn; rw [hfs.N_eq n, hfs.μ_eq n]
    refine integrable_of_lintegral_ofReal_lt (hH_meas.sub hF_meas) ?_
    rw [hEqH]
    exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) htilde_fin))
  have hHn_int : IntegrableOn (l8aHn s n) (l8aS10 a) (nuTildeV a) :=
    (hsub_int.add hF_tilde.restrict).congr (ae_of_all _ fun p => by simp)
  have hom_int : IntegrableOn (fun p => (1 - l8aRetain s.C1 a R p) * |l8aHn s n p|)
      (l8aS10 a) (nuTildeV a) :=
    hHn_int.abs.mono'
      ((measurable_const.sub (measurable_l8aRetain s.C1 a R)).mul
        (continuous_abs.measurable.comp hH_meas)).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [l8aRetain_le_one s.C1 a R p]), abs_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [l8aRetain_nonneg s.C1 a R p]))
  have hstep1 : ∫ p in S_en, |spinEvalT (s.Φ n) p| ∂(muPlus a) ≤
      (∫ p in S_en ∩ l8aS10 a, |spinEvalT (s.Φ n) p| ∂(nuV a)) +
        (∫ p in (l8aS10 a)ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV a)) +
        (∫ p, |spinEvalT (s.Φ n) p| ∂(narainBeff a)) := by
    rw [show muPlus a = nuV a + narainBeff a from rfl, Measure.restrict_add,
      integral_add_measure hF_nuV.restrict hF_Beff.restrict]
    have hB : ∫ p in S_en, |spinEvalT (s.Φ n) p| ∂(narainBeff a) ≤
        ∫ p, |spinEvalT (s.Φ n) p| ∂(narainBeff a) :=
      setIntegral_le_integral hF_Beff (Eventually.of_forall fun _ => abs_nonneg _)
    have hnuV_split : ∫ p in S_en, |spinEvalT (s.Φ n) p| ∂(nuV a) =
        (∫ p in S_en ∩ l8aS10 a, |spinEvalT (s.Φ n) p| ∂(nuV a)) +
          (∫ p in S_en ∩ (l8aS10 a)ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV a)) := by
      rw [← setIntegral_union (disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)
        (hSen_m.inter (measurableSet_l8aS10 a).compl) hF_nuV.restrict hF_nuV.restrict,
        ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    have hT : ∫ p in S_en ∩ (l8aS10 a)ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV a) ≤
        ∫ p in (l8aS10 a)ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV a) :=
      setIntegral_mono_set hF_nuV.restrict (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall fun _ hp => hp.2)
    linarith
  have hstep2 : ∫ p in S_en ∩ l8aS10 a, |spinEvalT (s.Φ n) p| ∂(nuV a) ≤
      (∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * |l8aHn s n p| ∂(nuTildeV a)) +
        (∫ p in l8aS10 a, |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV a)) := by
    have hle_nuT : ∫ p in S_en ∩ l8aS10 a, |spinEvalT (s.Φ n) p| ∂(nuV a) ≤
        ∫ p in S_en ∩ l8aS10 a, |spinEvalT (s.Φ n) p| ∂(nuTildeV a) := by
      rw [nuTildeV_eq_add ha2, Measure.restrict_add,
        integral_add_measure hF_nuV.restrict hF_diff.abs.restrict]
      linarith [integral_nonneg (μ := (diffV a).restrict (S_en ∩ l8aS10 a))
        (f := fun p => |spinEvalT (s.Φ n) p|) fun _ => abs_nonneg _]
    have htri : ∫ p in S_en ∩ l8aS10 a, |spinEvalT (s.Φ n) p| ∂(nuTildeV a) ≤
        (∫ p in S_en ∩ l8aS10 a, (1 - l8aRetain s.C1 a R p) * |l8aHn s n p| ∂(nuTildeV a)) +
          (∫ p in S_en ∩ l8aS10 a, |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV a)) := by
      have hsub_abs_m : IntegrableOn (fun p => |l8aHn s n p - spinEvalT (s.Φ n) p|)
          (S_en ∩ l8aS10 a) (nuTildeV a) := (hsub_int.mono_set Set.inter_subset_right).abs
      rw [← integral_add (hom_int.mono_set Set.inter_subset_right) hsub_abs_m]
      refine setIntegral_mono_on hF_tilde.abs.restrict
        ((hom_int.mono_set Set.inter_subset_right).add hsub_abs_m)
        (hSen_m.inter (measurableSet_l8aS10 a)) fun p hp => ?_
      have h0 : l8aRetain s.C1 a R p = 0 := l8aRetain_eq_zero_of_energy_gt hp.1
      rw [h0, sub_zero, one_mul]
      have h1 := abs_sub_abs_le_abs_sub (spinEvalT (s.Φ n) p) (l8aHn s n p)
      rw [abs_sub_comm] at h1
      linarith [le_abs_self (|spinEvalT (s.Φ n) p| - |l8aHn s n p|)]
    have hmono1 : ∫ p in S_en ∩ l8aS10 a, (1 - l8aRetain s.C1 a R p) * |l8aHn s n p| ∂(nuTildeV a) ≤
        ∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * |l8aHn s n p| ∂(nuTildeV a) :=
      setIntegral_mono_set hom_int
        (Eventually.of_forall fun p => mul_nonneg (by linarith [l8aRetain_le_one s.C1 a R p]) (abs_nonneg _))
        (Eventually.of_forall fun _ hp => hp.2)
    have hmono2 : ∫ p in S_en ∩ l8aS10 a, |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV a) ≤
        ∫ p in l8aS10 a, |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV a) :=
      setIntegral_mono_set hsub_int.abs
        (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall fun _ hp => hp.2)
    linarith
  linarith

/-- **Part (b) of Corollary L.8a (`spinnotes:L8a`, lines 1450–1488, concrete SPIN-Z headline):**
from `SpinZAuxEnclosure` and `SpinZEnclosures`, there is `C₁ > 0` such that for every
moving-cutoff feasible sequence `L8MovingFeasible u₁ s` with `u₁ n → a₁` and `C₁ ≤ s.C1`:
1. omitted-mass tightness: `∀ ε > 0, ∃ R₀, ∀ R ≥ R₀, ∀ᶠ n, ∫_{t ≤ 10a} (1 - p_{n,R}) |H_n| dν̃_V ≤ ε`;
2. `∫_{t ≤ 10a} H_n dν̃_V → 0` and `∫_{t ≤ 10a} |H_n| dν̃_V → 1`;
3. `∫ |Φ_n| dB_eff → 0`, `∫_{t > 10a} |Φ_n| dν_V → 0`, and `Φ_{n,vac} → 0`;
4. `∫ Φ_n dν_V → 0`, `∫ (Φ_n)_+ dν_V → 1/2`, and `∫ (Φ_n)_- dν_V → 1/2`;
5. global spin concentration: `∀ η > 0, ∫_{|p.1 - p.2| ≥ η a^{2/3}} |Φ_n| dμ_+ → 0`;
6. energy tightness: `∀ ε > 0, ∃ R₀, ∀ R ≥ R₀, ∀ᶠ n, ∫_{|κ_* a - (p.1 + p.2)| > R s_a} |Φ_n| dμ_+ ≤ ε`. -/
theorem spinZ_L8a_tightness (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (u₁ : ℕ → ℝ) (s : L8Seq), C₁ ≤ s.C1 →
      Tendsto u₁ atTop (𝓝 (airyZero 1)) → L8MovingFeasible u₁ s →
      (∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ n in atTop,
        ∫ p in l8aS10 (s.a n), (1 - l8aRetain s.C1 (s.a n) R p) *
          |l8aHn s n p| ∂(nuTildeV (s.a n)) ≤ ε) ∧
      Tendsto (fun n => ∫ p in l8aS10 (s.a n), l8aHn s n p ∂(nuTildeV (s.a n))) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ p in l8aS10 (s.a n), |l8aHn s n p| ∂(nuTildeV (s.a n))) atTop (𝓝 1) ∧
      Tendsto (fun n => ∫ p, |spinEvalT (s.Φ n) p| ∂(narainBeff (s.a n))) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ p in (l8aS10 (s.a n))ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV (s.a n))) atTop (𝓝 0) ∧
      Tendsto (fun n => spinPhiVac (s.a n) (s.Φ n)) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ p, spinEvalT (s.Φ n) p ∂(nuV (s.a n))) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ p, max (spinEvalT (s.Φ n) p) 0 ∂(nuV (s.a n))) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n => ∫ p, max (-spinEvalT (s.Φ n) p) 0 ∂(nuV (s.a n))) atTop (𝓝 (1 / 2)) ∧
      (∀ η > 0, Tendsto (fun n => ∫ p in {p : ℝ × ℝ | η * (s.a n) ^ (2 / 3 : ℝ) ≤ |p.1 - p.2|},
        |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n))) atTop (𝓝 0)) ∧
      (∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ n in atTop,
        ∫ p in {p : ℝ × ℝ | R * airyScale (s.a n) < |kappaStar * s.a n - (p.1 + p.2)|},
          |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n)) ≤ ε) := by
  obtain ⟨C₁, hC₁, hHn⟩ := l8a_Hn_tight_and_mass E E'
  obtain ⟨C₁', hC₁', hloc⟩ := spinZ_L8a_local_spin_vanish E E'
  refine ⟨max C₁ C₁', lt_of_lt_of_le hC₁ (le_max_left _ _), fun u₁ s hC1le hu₁ hfs => ?_⟩
  have hC1_le : C₁ ≤ s.C1 := (le_max_left _ _).trans hC1le
  have hC1'_le : C₁' ≤ s.C1 := (le_max_right _ _).trans hC1le
  have hsC1_pos : 0 < s.C1 := lt_of_lt_of_le hC₁ hC1_le
  obtain ⟨htight, hH_sig, hH_abs⟩ := hHn u₁ s hC1_le hu₁ hfs
  obtain ⟨hBeff, hTail, hnuV_sig, hpos, hneg, hvac⟩ :=
    l8a_transfer_mass_and_vac hfs hH_sig hH_abs
  have hspin : ∀ η > 0, Tendsto (fun n => ∫ p in {p : ℝ × ℝ | η * (s.a n) ^ (2 / 3 : ℝ) ≤ |p.1 - p.2|},
      |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n))) atTop (𝓝 0) := fun η hη =>
    l8a_global_spin_concentration hsC1_pos hfs htight hBeff hTail
      (fun δ hδ R hR => by simpa [Finset.sum_filter] using hloc u₁ s hC1'_le hu₁ hfs δ hδ R hR) hη
  have hen := l8a_energy_tight hfs htight hBeff hTail
  exact ⟨htight, hH_sig, hH_abs, hBeff, hTail, hvac, hnuV_sig, hpos, hneg, hspin, hen⟩

/-! ### Dependency checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l8a_Hn_tight_and_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l8a_Hn_tight_and_mass

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L8a_tightness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L8a_tightness

end FormalResearch.ModularBootstrap.Spin.SpinZ
