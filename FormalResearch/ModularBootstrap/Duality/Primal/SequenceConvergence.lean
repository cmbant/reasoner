module

public import FormalResearch.ModularBootstrap.Mixtures.Primal

/-!
# Sequence convergence clause of Theorem E' (`ds:primal`(a), `dual_spectrum.tex`)

Closes Gap 3: every strictly feasible minimising sequence normalized by `M[g_j] = 1` has a
subsequence converging **locally holomorphically in the strip coordinate** of `dsl:strip-fixed`(a)
(in fact uniformly on the entire closed strip `|Im b| ≤ 1/2`, hence locally uniformly on the open
strip `|Im b| < 1/2`) and **in `M`** to a weak extremal `g_*`.

The key observation is that `hankelContinuationW` is linear in `g` and bounded by `2π C M[·]` on
`|Im b| ≤ 1/2` (`dsl:strip-fixed`(a)), so `M`-convergence `M[g_{φ(k)} - g_*] → 0` directly implies
uniform convergence of the strip continuations on `{b : ℂ | |b.im| ≤ 1/2}` and hence
`TendstoLocallyUniformlyOn` on `openStrip`.

Proved for:
* `FixedWeightProblem` at every `0 < c̃`, `12 S ≤ c̃` (`primal_sequence_strip_convergence`);
* `FloorData.At` and `CommonSource` (`primal_sequence_strip_convergence_floor`,
  `primal_sequence_strip_convergence_src`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open scoped Real

/-! ### Linearity of `hankelContinuationW` and strip convergence from `M`-convergence -/

namespace FormalResearch.ModularBootstrap.FixedWeight

open Crossing WeightAxioms Duality

lemma integrableOn_hankelIntegrand {w : ℕ} (hw : 1 ≤ w) {cTilde : ℝ} (hc_pos : 0 < cTilde)
    {g : ℝ → ℝ} (hcont : ContinuousOn g (Ici 0))
    (hint : IntegrableOn (fun t => |g t| * kernelK w (cTilde / 12) t) (Ioi 0))
    {b : ℂ} (hb : |b.im| ≤ 1 / 2) :
    IntegrableOn (fun t : ℝ => (g t : ℂ) * kernelKC w (-(cTilde : ℂ) * b ^ 2 / 3) (t : ℂ))
      (Ioi 0) := by
  refine hint.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_))
  · exact ((Complex.continuous_ofReal.comp_continuousOn (hcont.mono Ioi_subset_Ici_self)).mul
      ((kernelKC_entire_t w _).continuous.comp Complex.continuous_ofReal).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_kernelKC_strip_le w hw hc_pos (mem_Ioi.mp hs).le hb) (abs_nonneg _)

/-- Linearity of `hankelContinuationW` on differences of strip-integrable functions. -/
lemma hankelContinuationW_sub {w : ℕ} (hw : 1 ≤ w) {cTilde : ℝ} (hc_pos : 0 < cTilde)
    {g₁ g₂ : ℝ → ℝ} (hcont₁ : ContinuousOn g₁ (Ici 0)) (hcont₂ : ContinuousOn g₂ (Ici 0))
    (hint₁ : IntegrableOn (fun t => |g₁ t| * kernelK w (cTilde / 12) t) (Ioi 0))
    (hint₂ : IntegrableOn (fun t => |g₂ t| * kernelK w (cTilde / 12) t) (Ioi 0))
    {b : ℂ} (hb : |b.im| ≤ 1 / 2) :
    hankelContinuationW w cTilde (fun t => g₁ t - g₂ t) b =
      hankelContinuationW w cTilde g₁ b - hankelContinuationW w cTilde g₂ b := by
  unfold hankelContinuationW
  have h1 := integrableOn_hankelIntegrand hw hc_pos hcont₁ hint₁ hb
  have h2 := integrableOn_hankelIntegrand hw hc_pos hcont₂ hint₂ hb
  have hfun : (fun t : ℝ => ((g₁ t - g₂ t : ℝ) : ℂ) *
        kernelKC w (-(cTilde : ℂ) * b ^ 2 / 3) (t : ℂ)) =
      fun t : ℝ => (g₁ t : ℂ) * kernelKC w (-(cTilde : ℂ) * b ^ 2 / 3) (t : ℂ) -
        (g₂ t : ℂ) * kernelKC w (-(cTilde : ℂ) * b ^ 2 / 3) (t : ℂ) := by
    ext t; push_cast; ring
  rw [hfun, integral_sub h1 h2]
  ring

lemma testClass_sub {prob : FixedWeightProblem} {a : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h₁ : TestClass prob a g₁) (h₂ : TestClass prob a g₂) :
    TestClass prob a (fun t => g₁ t - g₂ t) := by
  have heq : (fun t => g₁ t - g₂ t) = fun t => g₁ t + (-1 : ℝ) * g₂ t := by ext t; ring
  rw [heq]
  exact h₁.add (h₂.smul (-1))

/-- `M`-convergence in `TestClass prob` implies uniform convergence of the strip continuations
on the entire closed strip `|Im b| ≤ 1/2`, hence locally holomorphic convergence on `openStrip`. -/
theorem tendstoUniformlyOn_hankelContinuationW_of_cardyNorm {prob : FixedWeightProblem}
    {cTilde : ℝ} (hc_pos : 0 < cTilde) (hc : 12 * prob.totalShift ≤ cTilde)
    {g : ℕ → ℝ → ℝ} {gs : ℝ → ℝ}
    (hg : ∀ k, TestClass prob (cTilde / 12) (g k)) (hgs : TestClass prob (cTilde / 12) gs)
    (hM : Tendsto (fun k => prob.cardyNorm (cTilde / 12) (fun t => g k t - gs t)) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun k => hankelContinuationW prob.w cTilde (g k))
      (hankelContinuationW prob.w cTilde gs) atTop {b : ℂ | |b.im| ≤ 1 / 2} ∧
    TendstoLocallyUniformlyOn (fun k => hankelContinuationW prob.w cTilde (g k))
      (hankelContinuationW prob.w cTilde gs) atTop openStrip := by
  obtain ⟨C, hC_pos, hK⟩ := testClass_integral_kernelK_le_fixed prob hc_pos hc
  obtain ⟨C', hC'_pos, hbd⟩ := hankelContinuationW_strip_bound_fixed prob hc_pos hc
  have hunif : TendstoUniformlyOn (fun k => hankelContinuationW prob.w cTilde (g k))
      (hankelContinuationW prob.w cTilde gs) atTop {b : ℂ | |b.im| ≤ 1 / 2} := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hKpos : 0 < 2 * π * C' := by positivity
    filter_upwards [Metric.tendsto_nhds.1 hM (ε / (2 * π * C')) (div_pos hε hKpos)] with k hk b hb
    rw [dist_comm, dist_eq_norm]
    have hsub := hankelContinuationW_sub prob.hw hc_pos (hg k).cont hgs.cont
      (hK (hg k)).1 (hK hgs).1 hb
    rw [← hsub]
    have h1 := hbd (testClass_sub (hg k) hgs) hb
    rw [Real.dist_eq, sub_zero] at hk
    have h2 : prob.cardyNorm (cTilde / 12) (fun t => g k t - gs t) < ε / (2 * π * C') :=
      lt_of_le_of_lt (le_abs_self _) hk
    calc ‖hankelContinuationW prob.w cTilde (fun t => g k t - gs t) b‖
        ≤ 2 * π * C' * prob.cardyNorm (cTilde / 12) (fun t => g k t - gs t) := h1
      _ < 2 * π * C' * (ε / (2 * π * C')) := mul_lt_mul_of_pos_left h2 hKpos
      _ = ε := mul_div_cancel₀ ε hKpos.ne'
  refine ⟨hunif, ?_⟩
  have hsub : openStrip ⊆ {b : ℂ | |b.im| ≤ 1 / 2} := fun b hb => by
    change |b.im| < 1 / 2 at hb
    exact le_of_lt hb
  exact (hunif.mono hsub).tendstoLocallyUniformlyOn

/-- **Sequence convergence clause of Theorem E'** (`ds:primal`(a)) for `FixedWeightProblem`:
every strictly feasible minimising sequence normalized by `M[g_j] = 1` has a subsequence
converging locally holomorphically in the strip coordinate (in fact uniformly on `|Im b| ≤ 1/2`)
and in `M` to a nonzero weak extremal `g_*`. -/
theorem primal_sequence_strip_convergence {prob : FixedWeightProblem} {cTilde : ℝ}
    (hc_pos : 0 < cTilde) (hc : 12 * prob.totalShift ≤ cTilde)
    {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0) {τ : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hfeas : ∀ k, prob.IsFeasibleOn (cTilde / 12) (F ∪ Ici (τ k)) (g k))
    (hτ : Tendsto τ atTop (𝓝 (constrainedThreshold prob cTilde F)))
    (hM : ∀ k, prob.cardyNorm (cTilde / 12) (g k) = 1) :
    ∃ (φ : ℕ → ℕ) (gs : ℝ → ℝ), StrictMono φ ∧ TestClass prob (cTilde / 12) gs ∧
      prob.cardyNorm (cTilde / 12) gs = 1 ∧ prob.gVac (cTilde / 12) gs = 0 ∧
      (∀ t ∈ F ∪ Ici (constrainedThreshold prob cTilde F), 0 ≤ gs t) ∧
      (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
      (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
      DifferentiableOn ℂ (hankelContinuationW prob.w cTilde gs) openStrip ∧
      TendstoLocallyUniformlyOn (fun k => hankelContinuationW prob.w cTilde (g (φ k)))
        (hankelContinuationW prob.w cTilde gs) atTop openStrip ∧
      TendstoUniformlyOn (fun k => hankelContinuationW prob.w cTilde (g (φ k)))
        (hankelContinuationW prob.w cTilde gs) atTop {b : ℂ | |b.im| ≤ 1 / 2} ∧
      Tendsto (fun k => prob.cardyNorm (cTilde / 12) (fun t => g (φ k) t - gs t))
        atTop (𝓝 0) := by
  obtain ⟨φ, gs, hφ, htc, hM1, hvac, hnn, -, hconvM, hzero, hne0, -⟩ :=
    primal_extremal_of_sequence hc_pos hc hFc hF hfeas hτ hM
  have hdiff : DifferentiableOn ℂ (hankelContinuationW prob.w cTilde gs) openStrip :=
    differentiableOn_hankelContinuationW_fixed prob hc_pos hc htc
  obtain ⟨hunif_strip, hloc_strip⟩ :=
    tendstoUniformlyOn_hankelContinuationW_of_cardyNorm hc_pos hc
      (fun k => (hfeas (φ k)).1) htc hconvM
  exact ⟨φ, gs, hφ, htc, hM1, hvac, hnn, hne0, hzero, hdiff, hloc_strip, hunif_strip, hconvM⟩

/-- info: 'FormalResearch.ModularBootstrap.FixedWeight.primal_sequence_strip_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FixedWeight.primal_sequence_strip_convergence

end FormalResearch.ModularBootstrap.FixedWeight

/-! ### Atomic shift sources (`FloorData.At` and `CommonSource`) -/

namespace FormalResearch.ModularBootstrap.Mixtures

open Crossing WeightAxioms Duality FixedWeight

/-- **Sequence convergence clause of Theorem E'** (`ds:primal`(a)) under any floor
`Fl.At (c̃ / 12)`: every strictly feasible minimising sequence normalized by `M[g_j] = 1` has a
subsequence converging locally holomorphically in the strip coordinate (in fact uniformly on
`|Im b| ≤ 1/2`) and in `M` to a nonzero weak extremal `g_*`. -/
theorem primal_sequence_strip_convergence_floor {src : ShiftSource} {Fl : FloorData src}
    {cTilde : ℝ} (hAt : Fl.At (cTilde / 12)) {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
    {τ : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hfeas : ∀ k, src.IsFeasibleOn (cTilde / 12) (F ∪ Ici (τ k)) (g k))
    (hτ : Tendsto τ atTop (𝓝 (constrainedThresholdS src cTilde F)))
    (hM : ∀ k, src.cardyNorm (cTilde / 12) (g k) = 1) :
    ∃ (φ : ℕ → ℕ) (gs : ℝ → ℝ), StrictMono φ ∧ TestClass src (cTilde / 12) gs ∧
      src.cardyNorm (cTilde / 12) gs = 1 ∧ src.gVac (cTilde / 12) gs = 0 ∧
      (∀ t ∈ F ∪ Ici (constrainedThresholdS src cTilde F), 0 ≤ gs t) ∧
      (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
      (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
      DifferentiableOn ℂ (hankelContinuationW src.w cTilde gs) openStrip ∧
      TendstoLocallyUniformlyOn (fun k => hankelContinuationW src.w cTilde (g (φ k)))
        (hankelContinuationW src.w cTilde gs) atTop openStrip ∧
      TendstoUniformlyOn (fun k => hankelContinuationW src.w cTilde (g (φ k)))
        (hankelContinuationW src.w cTilde gs) atTop {b : ℂ | |b.im| ≤ 1 / 2} ∧
      Tendsto (fun k => src.cardyNorm (cTilde / 12) (fun t => g (φ k) t - gs t))
        atTop (𝓝 0) := by
  classical
  set TF : ℝ := constrainedThresholdS src cTilde F with hTF
  have hc_pos : 0 < cTilde := by linarith only [hAt.pos]
  have hsh : 12 * Fl.prob.totalShift ≤ cTilde := by linarith only [hAt.prob_shift]
  have hTV := T_V_pos_of_floor hAt
  have hE := theorem_E_b_compact_src hAt hFc hF hTV
  obtain ⟨hle, _⟩ := hE.1
  have hTF0 : 0 < TF := lt_of_lt_of_le hTV hle
  have hv : ∀ k, ∫ t in Ioi (0 : ℝ), g k t * src.cardyV (cTilde / 12) t ≤ 0 := fun k => by
    have h1 := (hfeas k).2.1
    change -2 * π * ∫ t in Ioi (0 : ℝ), g k t * src.cardyV (cTilde / 12) t > 0 at h1
    nlinarith only [h1, Real.pi_pos]
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hτ.eventually (eventually_le_nhds (by linarith only : TF < TF + 1)))
  let τ' : ℕ → ℝ := fun k => τ (k + N)
  let g' : ℕ → ℝ → ℝ := fun k => g (k + N)
  have hτ' : Tendsto τ' atTop (𝓝 TF) := hτ.comp (tendsto_add_atTop_nat N)
  have hneg : ∀ k, ∀ t ≥ TF + 1, 0 ≤ g' k t := fun k t ht =>
    (hfeas (k + N)).2.2 t (Or.inr ((hN (k + N) (Nat.le_add_left N k)).trans ht))
  obtain ⟨φ, gs, hφ, htc, -, hunif, -, hvac_nn, ⟨t₀, ht₀, hgt₀⟩, hzero, -, hrest⟩ :=
    exists_primal_limit_floor hAt (fun k => (hfeas (k + N)).1) (fun k => hM (k + N))
      (fun k => hv (k + N)) (by positivity) hneg
  have hpt : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => g' (φ k) t) atTop (𝓝 (gs t)) := fun t ht =>
    (hunif t).tendsto_at ⟨ht, le_rfl⟩
  have hnn : ∀ t ∈ F ∪ Ici TF, 0 ≤ gs t := fun t ht => by
    rcases ht with htF | htT
    · exact ge_of_tendsto (hpt t (hF htF).le)
        (Eventually.of_forall fun k => (hfeas (φ k + N)).2.2 t (Or.inl htF))
    · by_cases hlt : TF < t
      · obtain ⟨K, hK⟩ := eventually_atTop.1 ((hτ'.comp hφ.tendsto_atTop).eventually
          (eventually_le_nhds hlt))
        refine ge_of_tendsto (hpt t (hTF0.le.trans htT)) (eventually_atTop.2 ⟨K, fun k hk => ?_⟩)
        exact (hfeas (φ k + N)).2.2 t (Or.inr (hK k hk))
      · have heq_t : t = TF := le_antisymm (not_lt.1 hlt) htT
        subst heq_t
        have hgs_Ici : ContinuousWithinAt gs (Ici 0) TF := htc.cont TF hTF0.le
        have hseq_gt : ∀ n : ℕ, 0 ≤ gs (TF + 1 / ((n : ℝ) + 1)) := fun n => by
          have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hlt' : TF < TF + 1 / ((n : ℝ) + 1) := by linarith only [hpos_n]
          obtain ⟨K, hK⟩ := eventually_atTop.1 ((hτ'.comp hφ.tendsto_atTop).eventually
            (eventually_le_nhds hlt'))
          refine ge_of_tendsto (hpt _ (by linarith only [hTF0, hpos_n]))
            (eventually_atTop.2 ⟨K, fun k hk => ?_⟩)
          exact (hfeas (φ k + N)).2.2 _ (Or.inr (hK k hk))
        have htend_s : Tendsto (fun n : ℕ => TF + 1 / ((n : ℝ) + 1)) atTop (𝓝 TF) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have htend_w : Tendsto (fun n : ℕ => TF + 1 / ((n : ℝ) + 1)) atTop (𝓝[Ici 0] TF) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_s
            (Eventually.of_forall fun n => mem_Ici.mpr (by
              have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              linarith only [hTF0, hpos_n]))
        exact ge_of_tendsto (hgs_Ici.tendsto.comp htend_w) (Eventually.of_forall hseq_gt)
  obtain ⟨-, meas_TF, hν_TF⟩ := hE.2.1
  have hvac_le : src.gVac (cTilde / 12) gs ≤ 0 := by
    obtain ⟨hint, hle1⟩ := lemma_fwX_one_sided_src src hAt.crossingBounds hAt.pos meas_TF htc
      (T := TF) fun t ht => hnn t (Or.inr ht)
    unfold IntegrableOn at hint
    rw [restrict_Ici_eq_self_src meas_TF] at hint hle1
    have hae : 0 ≤ᵐ[meas_TF.ν] gs := by
      have := measure_eq_zero_iff_ae_notMem.1 hν_TF
      exact this.mono fun t ht => hnn t (Set.notMem_compl_iff.1 ht)
    have h0 : 0 ≤ ∫ t, gs t ∂meas_TF.ν := integral_nonneg_of_ae hae
    linarith only [hle1, h0]
  have hvac_eq : src.gVac (cTilde / 12) gs = 0 := le_antisymm hvac_le hvac_nn
  obtain ⟨hM1, hconvM⟩ := hrest hvac_le
  -- Transfer `M`-convergence to the floor problem `Fl.prob` to obtain closed-strip convergence
  have htc_prob : Crossing.TestClass Fl.prob (cTilde / 12) gs := (testClass_toProb hAt htc).1
  have hdiff : DifferentiableOn ℂ (hankelContinuationW src.w cTilde gs) openStrip :=
    differentiableOn_hankelContinuationW_fixed Fl.prob hc_pos hsh htc_prob
  have hconvM_prob : Tendsto
      (fun k => Fl.prob.cardyNorm (cTilde / 12) (fun t => g (φ k + N) t - gs t)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => ?_) (fun k => ?_) (by
      simpa using hconvM.div_const Fl.d)
    · unfold FixedWeightProblem.cardyNorm
      exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (abs_nonneg _) (Fl.prob.cardyV_nonneg hAt.prob_shift ht.le)
    · have hsub_src : TestClass src (cTilde / 12) (fun t => g (φ k + N) t - gs t) := by
        have heq : (fun t => g (φ k + N) t - gs t) = fun t => g (φ k + N) t + (-1 : ℝ) * gs t := by
          ext t; ring
        rw [heq]
        exact testClass_add_src (hfeas (φ k + N)).1 (testClass_smul_src (-1) htc)
      have hle_fl := (testClass_toProb hAt hsub_src).2
      refine (le_div_iff₀ Fl.hd).2 ?_
      change Fl.prob.cardyNorm (cTilde / 12) (fun t => g (φ k + N) t - gs t) * Fl.d ≤
        src.cardyNorm (cTilde / 12) (fun t => g (φ k + N) t - gs t)
      linarith only [hle_fl]
  obtain ⟨hunif_strip, hloc_strip⟩ :=
    tendstoUniformlyOn_hankelContinuationW_of_cardyNorm (prob := Fl.prob) hc_pos hsh
      (fun k => (testClass_toProb hAt (hfeas (φ k + N)).1).1) htc_prob hconvM_prob
  exact ⟨fun k => φ k + N, gs, hφ.add_const N, htc, hM1, hvac_eq, hnn, ⟨t₀, ht₀, hgt₀⟩, hzero,
    hdiff, hloc_strip, hunif_strip, hconvM⟩

/-- **Sequence convergence clause of Theorem E'** (`ds:primal`(a)) for `CommonSource`. -/
theorem primal_sequence_strip_convergence_src (C : CommonSource) {cTilde : ℝ}
    (hc : 12 * C.a₀ ≤ cTilde) {F : Set ℝ} (hFc : IsCompact F) (hF : F ⊆ Ioi 0)
    {τ : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hfeas : ∀ k, C.src.IsFeasibleOn (cTilde / 12) (F ∪ Ici (τ k)) (g k))
    (hτ : Tendsto τ atTop (𝓝 (constrainedThresholdS C.src cTilde F)))
    (hM : ∀ k, C.src.cardyNorm (cTilde / 12) (g k) = 1) :
    ∃ (φ : ℕ → ℕ) (gs : ℝ → ℝ), StrictMono φ ∧ TestClass C.src (cTilde / 12) gs ∧
      C.src.cardyNorm (cTilde / 12) gs = 1 ∧ C.src.gVac (cTilde / 12) gs = 0 ∧
      (∀ t ∈ F ∪ Ici (constrainedThresholdS C.src cTilde F), 0 ≤ gs t) ∧
      (∃ t : ℝ, 0 ≤ t ∧ gs t ≠ 0) ∧
      (∀ R : ℝ, {t ∈ Icc (0 : ℝ) R | gs t = 0}.Finite) ∧
      DifferentiableOn ℂ (hankelContinuationW C.src.w cTilde gs) openStrip ∧
      TendstoLocallyUniformlyOn (fun k => hankelContinuationW C.src.w cTilde (g (φ k)))
        (hankelContinuationW C.src.w cTilde gs) atTop openStrip ∧
      TendstoUniformlyOn (fun k => hankelContinuationW C.src.w cTilde (g (φ k)))
        (hankelContinuationW C.src.w cTilde gs) atTop {b : ℂ | |b.im| ≤ 1 / 2} ∧
      Tendsto (fun k => C.src.cardyNorm (cTilde / 12) (fun t => g (φ k) t - gs t))
        atTop (𝓝 0) :=
  primal_sequence_strip_convergence_floor (C.at_ (by linarith only [hc])) hFc hF hfeas hτ hM

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.primal_sequence_strip_convergence_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.primal_sequence_strip_convergence_floor

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.primal_sequence_strip_convergence_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.primal_sequence_strip_convergence_src

end FormalResearch.ModularBootstrap.Mixtures
