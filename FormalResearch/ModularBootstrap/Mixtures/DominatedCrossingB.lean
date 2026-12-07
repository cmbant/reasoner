module

public import FormalResearch.ModularBootstrap.Mixtures.DominatedWeight
public import FormalResearch.ModularBootstrap.Mixtures.DominatedFloorSufficiency
public import FormalResearch.ModularBootstrap.Mixtures.RampedSource

/-!
# `pmix:crossing` (b), `K7`, and `SmoothWeight` for General Dominated Sources `(H_{w, λ})`
(`positive_mixtures.tex`, Lemma PM.3 (b) `pmix:comb-vac`, Lemma PM.6 `pmix:smooth`,
Corollary PM.7 `pmix:o1`)

Generalizes `Mixtures/CrossingB.lean` and `Mixtures/RampedSource.lean` from finitely-atomic
`ShiftSource`/`CommonSource` to arbitrary compactly supported finite real signed Borel measures `λ`
on `[0, S]` (`D : DominatedSource` and `DominatedFloor.IsLaplacePositive`):

* `DominatedSource.testClass_of_trivial`: any test function of the trivial product `(w, Q ≡ 1)` at
  charge `D.a` belongs to `D.TestClass`.
* `DominatedSource.integral_mul_cardyV_eq_sInt`: Fubini swap
  `∫₀^∞ ψ(t) V(t) dt = ∫_{[0, S]} (∫₀^∞ ψ(t) K_{a - r}^{(w)}(t) dt) dλ(r)` for any continuous
  `ψ` on `[0, ∞)` with `KernelIntegrable D.w D.a ψ`.
* **`DominatedSource.pmix_crossing_b_dom`** (`positive_mixtures.tex:179–184`, Lemma PM.3 (b) /
  `pmix:comb-vac`): comb membership `D.TestClass (pairOdd h ĥ)`, decay, and the signed-measure
  comb vacuum identity
  `g_vac = ½ ∫_{[0, S]} H₀(b_{a - r}) dλ(r) - π ∫₀^∞ h₀(t) V(t) dt`.
* **`DominatedSource.comb_term_le_dom`**: `‖½ ∫_{[0, S]} H₀(b_{a - r}) dλ(r)‖ ≤ ‖λ‖_TV = C_vac`
  whenever `‖H₀(b_{a - r})‖ ≤ 2` on `[0, S]`.
* **`DominatedSource.k7_dom`**: `K7` comb membership, vacuum identity, and comb-term bound for any
  `D : DominatedSource` and `InnerCombHyp D.cTilde B` with source-free `K7ConclusionW` at `(w, 1)`.
* **`DominatedFloor.exists_smoothWeight_of_laplacePositive`** and
  **`DominatedSource.exists_smoothWeight_dom`**: via Step 1 (`pmix_weight_b_dom`) and Step 3
  (`exists_dominatedSource_family_of_criterion`, PM-S0), every compactly supported signed Borel
  measure with `IsLaplacePositive` (and in particular every `D : DominatedSource`) yields a
  `Mixtures.SmoothWeight w hw` with `W.V c' t = lamCardyV w lam (c'/12) t` and `W.A = lamAmp lam`,
  making `pmix_smooth_vacbound` and `pmix_smooth` (`Mixtures/SmoothVacuum.lean`, Lemma PM.6)
  applicable immediately without atomicity.
* `pmix_crossing_b_of_dom`, `k7_src_of_dom`: atomic `Mixtures.pmix_crossing_b` and `Mixtures.k7_src`
  re-derived as corollaries through `DominatedSource.ofFloorAt`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real FourierTransform ENNReal

namespace FormalResearch.ModularBootstrap.Duality.DominatedSource

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure
open FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Hankel
open FormalResearch.ModularBootstrap.Upper.Window.Cardy
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

variable (D : DominatedSource)

/-! ### 1. Fubini swap for kernel integrals against finite signed Borel measures -/

private lemma kernel_fubini_measure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 D.S) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Ici 0)) (hkψ : KernelIntegrable D.w D.a ψ) :
    IntegrableOn (fun t => ψ t * ∫ r, kernelK D.w (D.a - r) t ∂μ) (Ioi 0) ∧
    ContinuousOn (fun r => ∫ t in Ioi (0 : ℝ), ψ t * kernelK D.w (D.a - r) t) (Icc 0 D.S) ∧
    (∫ t in Ioi (0 : ℝ), ψ t * ∫ r, kernelK D.w (D.a - r) t ∂μ) =
      ∫ r, (∫ t in Ioi (0 : ℝ), ψ t * kernelK D.w (D.a - r) t) ∂μ := by
  let f : ℝ → ℝ → ℝ := fun t r => ψ t * kernelK D.w (D.a - r) t
  let f₁ : ℝ → ℝ → ℝ := fun t r => ψ (max t 0) * kernelK D.w (D.a - r) t
  have hψ₁_cont : Continuous fun t : ℝ => ψ (max t 0) :=
    hψ.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  have hf₁_cont : Continuous (Function.uncurry f₁) := by
    change Continuous fun p : ℝ × ℝ => ψ (max p.1 0) * kernelK D.w (D.a - p.2) p.1
    exact (hψ₁_cont.comp continuous_fst).mul
      ((continuous_kernelK_prod D.w).comp
        ((continuous_const.sub continuous_snd).prodMk continuous_fst))
  have hae1 : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod μ), p.1 ∈ Ioi (0 : ℝ) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).2
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht =>
        Eventually.of_forall fun _ => ht)
  have hae2 : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod μ), p.2 ∈ Icc 0 D.S :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => hsupp)
  have hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    refine hf₁_cont.aestronglyMeasurable.congr ?_
    filter_upwards [hae1] with p ht
    show ψ (max p.1 0) * kernelK D.w (D.a - p.2) p.1 = ψ p.1 * kernelK D.w (D.a - p.2) p.1
    rw [max_eq_left (le_of_lt ht)]
  have hdom : Integrable (fun p : ℝ × ℝ => (|ψ p.1| * kernelK D.w D.a p.1) * (1 : ℝ))
      ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
    Integrable.mul_prod hkψ (integrable_const (1 : ℝ))
  have hf_int : Integrable (Function.uncurry f) ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    refine hdom.mono' hf_meas ?_
    filter_upwards [hae1, hae2] with p ht hr
    have ht0 : 0 ≤ p.1 := (mem_Ioi.mp ht).le
    have hα0 : 0 ≤ D.a - p.2 := by linarith only [hr.2, D.hS_le]
    have hαa : D.a - p.2 ≤ D.a := by linarith only [hr.1]
    change ‖ψ p.1 * kernelK D.w (D.a - p.2) p.1‖ ≤ (|ψ p.1| * kernelK D.w D.a p.1) * 1
    rw [mul_one, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (kernelK_nonneg hα0 ht0)]
    exact mul_le_mul_of_nonneg_left (kernelK_mono_alpha hα0 hαa ht0) (abs_nonneg _)
  have hpull : (fun t => ψ t * ∫ r, kernelK D.w (D.a - r) t ∂μ) =
      fun t => ∫ r, f t r ∂μ := by
    ext t
    exact (integral_const_mul (ψ t) _).symm
  have hcont_r : ContinuousOn (fun r => ∫ t in Ioi (0 : ℝ), ψ t * kernelK D.w (D.a - r) t)
      (Icc 0 D.S) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun t => |ψ t| * kernelK D.w D.a t) ?_ ?_ hkψ ?_
    · intro r _
      exact ((hψ.mono Ioi_subset_Ici_self).mul
        (continuous_kernelK D.w (D.a - r)).continuousOn).aestronglyMeasurable measurableSet_Ioi
    · intro r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      have hα0 : 0 ≤ D.a - r := by linarith only [hr.2, D.hS_le]
      have hαa : D.a - r ≤ D.a := by linarith only [hr.1]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (kernelK_nonneg hα0 ht0)]
      exact mul_le_mul_of_nonneg_left (kernelK_mono_alpha hα0 hαa ht0) (abs_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      exact (continuous_const.mul ((continuous_kernelK_alpha D.w t).comp
        (continuous_const.sub continuous_id))).continuousOn
  refine ⟨?_, hcont_r, ?_⟩
  · rw [hpull]; exact hf_int.integral_prod_left
  · rw [hpull, MeasureTheory.integral_integral_swap hf_int]

/-- Fubini swap against `D.cardyV`: for continuous `ψ` on `[0, ∞)` with
`KernelIntegrable D.w D.a ψ`, `ψ * D.cardyV` is integrable on `(0, ∞)` and
`∫₀^∞ ψ(t) V(t) dt = ∫_{[0, S]} (∫₀^∞ ψ(t) K_{a - r}^{(w)}(t) dt) dλ(r)`. -/
lemma integral_mul_cardyV_eq_sInt {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ici 0))
    (hkψ : KernelIntegrable D.w D.a ψ) :
    IntegrableOn (fun t => ψ t * D.cardyV t) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), ψ t * D.cardyV t) =
      sInt D.posPart D.negPart
        (fun r => ∫ t in Ioi (0 : ℝ), ψ t * kernelK D.w (D.a - r) t) := by
  obtain ⟨hiP, _, hsP⟩ := D.kernel_fubini_measure D.posPart D.ae_mem_Icc_posPart hψ hkψ
  obtain ⟨hiN, _, hsN⟩ := D.kernel_fubini_measure D.negPart D.ae_mem_Icc_negPart hψ hkψ
  have hfun : (fun t => ψ t * D.cardyV t) =
      fun t => ψ t * (∫ r, kernelK D.w (D.a - r) t ∂D.posPart) -
        ψ t * (∫ r, kernelK D.w (D.a - r) t ∂D.negPart) := by
    ext t; unfold cardyV signedInt; ring
  rw [hfun]
  refine ⟨hiP.sub hiN, ?_⟩
  rw [integral_sub hiP hiN, hsP, hsN]
  rfl

/-! ### 2. `pmix:crossing` (b), comb-term bound, and `K7` for general dominated sources -/

/-- **`pmix:crossing` (b) for a general dominated source** (`positive_mixtures.tex:179–184`,
Lemma PM.3 (b), `pmix:comb-vac`): for `(h, ĥ, H0)` satisfying the hypotheses of `fwM_of_decay` at
parameter `c' = D.cTilde = 12 D.a`, `g_w = ½ (h - ĥ)` belongs to `D.TestClass`, obeys
`DecayBound D.cTilde C (pairOdd h ĥ)`, and satisfies the signed-measure comb vacuum identity
`g_vac = ½ ∫_{[0, S]} H₀(b_{a - r}) dλ(r) - π ∫₀^∞ h(t) V(t) dt`. -/
theorem pmix_crossing_b_dom {C : ℝ} {h ĥ : ℝ → ℝ} {H0 : ℂ → ℂ}
    (hcont : ContinuousOn h (Ici 0)) (hcont' : ContinuousOn ĥ (Ici 0))
    (hd : DecayBound D.cTilde C h) (hd' : DecayBound D.cTilde C ĥ)
    (hF : 𝓕 (radialLift D.w h) = radialLift D.w ĥ)
    (hH : StripContinuation D.cTilde h H0) :
    D.TestClass (pairOdd h ĥ) ∧ DecayBound D.cTilde C (pairOdd h ĥ) ∧
      ((D.gVac (pairOdd h ĥ) : ℝ) : ℂ) =
        (1 / 2 : ℂ) * sIntC D.posPart D.negPart (fun r => H0 (bAlpha D.cTilde (D.a - r))) -
          (π : ℂ) * ((∫ t in Ioi (0 : ℝ), h t * D.cardyV t : ℝ) : ℂ) := by
  have hc' : 0 < D.cTilde := D.cTilde_pos
  obtain ⟨hmem, hdec, -⟩ := fwM_of_decay (prob := trivialProductProblem D.w D.hw) hc'
    (by rw [trivialProductProblem_totalShift, D.cTilde_div_12]; exact D.ha_pos.le)
    hcont hcont' hd hd' hF hH
  rw [D.cTilde_div_12] at hmem
  refine ⟨(D.testClass_of_trivial hmem).1, hdec, ?_⟩
  have hp : RadialFourierPair D.w h ĥ :=
    ⟨hcont, hcont', radialLift_integrable_of_decay D.hw hc' hcont hd,
      radialLift_integrable_of_decay D.hw hc' hcont' hd', hF⟩
  have hk : KernelIntegrable D.w D.a h := by
    have := kernelIntegrable_of_decay (w := D.w) D.hw hc' hcont hd
    rwa [D.cTilde_div_12] at this
  have hk' : KernelIntegrable D.w D.a ĥ := by
    have := kernelIntegrable_of_decay (w := D.w) D.hw hc' hcont' hd'
    rwa [D.cTilde_div_12] at this
  obtain ⟨hVh, -⟩ := D.integral_mul_cardyV_eq_sInt hcont hk
  obtain ⟨hVh', hsplit'⟩ := D.integral_mul_cardyV_eq_sInt hcont' hk'
  obtain ⟨-, hcont_r', -⟩ := D.kernel_fubini_measure D.posPart D.ae_mem_Icc_posPart hcont' hk'
  have hvac : ∀ r ∈ Icc 0 D.S,
      ((2 * π * ∫ t in Ioi (0 : ℝ), ĥ t * kernelK D.w (D.a - r) t : ℝ) : ℂ) =
        H0 (bAlpha D.cTilde (D.a - r)) := fun r hr => by
    have hα0 : 0 ≤ D.a - r := by linarith only [hr.2, D.hS_le]
    have hαa : D.a - r ≤ D.cTilde / 12 := by rw [D.cTilde_div_12]; linarith only [hr.1]
    have hk'_c : KernelIntegrable D.w (D.cTilde / 12) ĥ := by rwa [D.cTilde_div_12]
    exact hH.vacuum_kernel D.hw hc' hp hk'_c hα0 hαa
  have hg : ∫ t in Ioi (0 : ℝ), pairOdd h ĥ t * D.cardyV t =
      ((∫ t in Ioi (0 : ℝ), h t * D.cardyV t) -
        (∫ t in Ioi (0 : ℝ), ĥ t * D.cardyV t)) / 2 := by
    have heq : ∀ t, pairOdd h ĥ t * D.cardyV t =
        (h t * D.cardyV t - ĥ t * D.cardyV t) / 2 := fun t => by
      simp only [pairOdd]; ring
    simp_rw [heq]
    rw [integral_div, integral_sub hVh hVh']
  have hreal : D.gVac (pairOdd h ĥ) =
      -π * (∫ t in Ioi (0 : ℝ), h t * D.cardyV t) +
        π * sInt D.posPart D.negPart
          (fun r => ∫ t in Ioi (0 : ℝ), ĥ t * kernelK D.w (D.a - r) t) := by
    unfold DominatedSource.gVac
    rw [hg, hsplit']
    ring
  -- Convert `π * sInt ...` to `(1/2) * sIntC ... H0(bAlpha ...)` using `hvac` a.e. on `[0, S]`
  let J : ℝ → ℝ := fun r => ∫ t in Ioi (0 : ℝ), ĥ t * kernelK D.w (D.a - r) t
  have hJ_int_measure : ∀ {μ : Measure ℝ} [IsFiniteMeasure μ], (∀ᵐ r ∂μ, r ∈ Icc 0 D.S) →
      Integrable J μ ∧
      ((2 * π : ℝ) : ℂ) * ((∫ r, J r ∂μ : ℝ) : ℂ) =
        ∫ r, H0 (bAlpha D.cTilde (D.a - r)) ∂μ := by
    intro μ _ hμ
    have hres : μ.restrict (Icc 0 D.S) = μ := Measure.restrict_eq_self_of_ae_mem hμ
    have hJi : Integrable J μ := by
      rw [← hres]
      exact hcont_r'.integrableOn_compact isCompact_Icc
    refine ⟨hJi, ?_⟩
    have hci : Integrable (fun r => Complex.ofRealCLM (2 * π * J r)) μ :=
      Complex.ofRealCLM.integrable_comp (hJi.const_mul (2 * π))
    have hae_eq : (fun r => Complex.ofRealCLM (2 * π * J r)) =ᵐ[μ]
        (fun r => H0 (bAlpha D.cTilde (D.a - r))) := by
      filter_upwards [hμ] with r hr
      simpa only [Complex.ofRealCLM_apply] using hvac r hr
    rw [← integral_congr_ae hae_eq, Complex.ofRealCLM.integral_comp_comm (hJi.const_mul (2 * π)),
      integral_const_mul]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
  obtain ⟨_, hJP⟩ := hJ_int_measure D.ae_mem_Icc_posPart
  obtain ⟨_, hJN⟩ := hJ_int_measure D.ae_mem_Icc_negPart
  push_cast at hJP hJN
  have hsInt_eq : (π : ℂ) * ((sInt D.posPart D.negPart J : ℝ) : ℂ) =
      (1 / 2 : ℂ) * sIntC D.posPart D.negPart (fun r => H0 (bAlpha D.cTilde (D.a - r))) := by
    unfold sInt sIntC
    push_cast
    have hsub : (2 * (π : ℂ)) * (((∫ r, J r ∂D.posPart : ℝ) : ℂ) -
        ((∫ r, J r ∂D.negPart : ℝ) : ℂ)) =
        (∫ r, H0 (bAlpha D.cTilde (D.a - r)) ∂D.posPart) -
          (∫ r, H0 (bAlpha D.cTilde (D.a - r)) ∂D.negPart) := by
      rw [mul_sub, hJP, hJN]
    linear_combination (1 / 2 : ℂ) * hsub
  rw [hreal]
  push_cast
  change -(π : ℂ) * ((∫ t in Ioi (0 : ℝ), h t * D.cardyV t : ℝ) : ℂ) +
      (π : ℂ) * ((sInt D.posPart D.negPart J : ℝ) : ℂ) = _
  rw [hsInt_eq]
  ring

/-- **Comb-term bound of `pmix:comb-vac` for general dominated sources**:
`‖½ ∫_{[0, S]} H₀(b_{a - r}) dλ(r)‖ ≤ ‖λ‖_TV` whenever `‖H₀(b_{a - r})‖ ≤ 2` on `[0, S]`. -/
theorem comb_term_le_dom {H0 : ℂ → ℂ}
    (hb : ∀ r ∈ Icc 0 D.S, ‖H0 (bAlpha D.cTilde (D.a - r))‖ ≤ 2) :
    ‖(1 / 2 : ℂ) * sIntC D.posPart D.negPart (fun r => H0 (bAlpha D.cTilde (D.a - r)))‖ ≤ D.tv := by
  rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  have hs : ‖sIntC D.posPart D.negPart (fun r => H0 (bAlpha D.cTilde (D.a - r)))‖ ≤
      2 * D.tv := by
    have h := norm_sIntC_le D.supp (f := fun r => H0 (bAlpha D.cTilde (D.a - r)))
      (ε := 2) hb
    rwa [← D.tv_eq] at h
  linarith only [hs]

/-- **`K7` / `pmix:crossing` (b) for an inner comb on a general dominated source**:
at `c' = D.cTilde`, for an inner comb `B` (`InnerCombHyp D.cTilde B`) satisfying the source-free
weight-`w` `K7` conclusion at `(w, 1)`, `g_w = ½ (h₀ - ĥ₀)` belongs to `D.TestClass`, satisfies
the signed-measure vacuum identity `pmix:comb-vac`, and its comb term is bounded by `D.tv`. -/
theorem k7_dom {B : ℂ → ℂ} (hB : InnerCombHyp D.cTilde B)
    (hK : K7ConclusionW (trivialProductProblem D.w D.hw) D.cTilde B) :
    D.TestClass
        (pairOdd (combProfile D.cTilde B) (hankelTransform D.w (combProfile D.cTilde B))) ∧
      ((D.gVac
          (pairOdd (combProfile D.cTilde B)
            (hankelTransform D.w (combProfile D.cTilde B))) : ℝ) : ℂ) =
        (1 / 2 : ℂ) * sIntC D.posPart D.negPart
            (fun r => combH0 B (bAlpha D.cTilde (D.a - r))) -
          (π : ℂ) * ((∫ t in Ioi (0 : ℝ), combProfile D.cTilde B t * D.cardyV t : ℝ) : ℂ) ∧
      ‖(1 / 2 : ℂ) * sIntC D.posPart D.negPart
          (fun r => combH0 B (bAlpha D.cTilde (D.a - r)))‖ ≤ D.tv := by
  have hc' : 0 < D.cTilde := D.cTilde_pos
  obtain ⟨C, _, hd, hd', -, -, -⟩ := hK
  have hF : 𝓕 (radialLift D.w (combProfile D.cTilde B)) =
      radialLift D.w (hankelTransform D.w (combProfile D.cTilde B)) :=
    fourier_radialLift_eq_hankelTransform D.hw _
  have hcont' : ContinuousOn (hankelTransform D.w (combProfile D.cTilde B)) (Ici 0) :=
    continuousOn_hankelTransform D.hw (hB.integrable_liftW D.hw hc' hd)
  have hcont : ContinuousOn (combProfile D.cTilde B) (Ici 0) := hB.continuousOn_combProfile hc'
  obtain ⟨hmem, -, hvac⟩ := D.pmix_crossing_b_dom hcont hcont' hd hd' hF (hB.stripContinuation hc')
  refine ⟨hmem, hvac, D.comb_term_le_dom (fun r hr => ?_)⟩
  set α : ℝ := D.a - r
  have hα1 : α ≤ D.cTilde / 12 := by rw [D.cTilde_div_12]; linarith only [hr.1]
  have hbim : |(bAlpha D.cTilde α).im| ≤ 1 / 2 := bAlpha_mem_closedStrip hc' hα1
  have hy0 : 0 ≤ Real.sqrt (3 * α / D.cTilde) := Real.sqrt_nonneg _
  have hy1 : Real.sqrt (3 * α / D.cTilde) ≤ 1 / 2 := by
    simpa [bAlpha, abs_of_nonneg hy0] using hbim
  unfold combH0
  rw [norm_mul]
  have e1 : bAlpha D.cTilde α = Complex.I * ((Real.sqrt (3 * α / D.cTilde) : ℝ) : ℂ) := rfl
  calc ‖sechSqProfile (bAlpha D.cTilde α)‖ * ‖B (bAlpha D.cTilde α)‖ ≤ 2 * 1 := by
        rw [e1]
        exact mul_le_mul (norm_sechSqProfile_imag_le hy0 hy1)
          (hB.bound _ (by rw [← e1]; exact hbim)) (norm_nonneg _) (by norm_num)
    _ = 2 := by norm_num

end FormalResearch.ModularBootstrap.Duality.DominatedSource

/-! ### 3. `SmoothWeight` for general signed Borel measures (`pmix:smooth` input) -/

namespace FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.Upper.Window
open FormalResearch.ModularBootstrap.Upper.Window.Cardy
open FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.Special

/-- **Every compactly supported finite signed Borel measure satisfying `IsLaplacePositive` gives a
`SmoothWeight`** (hypotheses (i)–(ii) of `pmix:smooth` for `V_{c'}(t) = lamCardyV w lam (c'/12) t`
and `A = lamAmp lam`), combining Step 1 (`pmix_weight_b_dom`) with Step 3
(`exists_dominatedSource_family_of_criterion`). -/
theorem exists_smoothWeight_of_laplacePositive (w : ℕ) (hw : 1 ≤ w) {S : ℝ} (hS : 0 ≤ S)
    (lam : SignedMeasure ℝ) (hsupp : lam.totalVariation (Icc 0 S)ᶜ = 0)
    (hlp : IsLaplacePositive lam) :
    ∃ W : SmoothWeight w hw,
      (∀ c' t : ℝ, W.V c' t = lamCardyV w lam (c' / 12) t) ∧
      (∀ x : ℝ, W.A x = lamAmp lam x) := by
  have hξ : 0 < xiStar := xiStar_pos
  obtain ⟨Q₀, d, a₀, _, _, ha₀_gt, hfam⟩ :=
    exists_dominatedSource_family_of_criterion w hw hS lam hsupp hlp
  obtain ⟨D₀, hD₀w, hD₀S, hD₀lam, _, _, _⟩ := hfam (le_refl a₀)
  obtain ⟨⟨Cx, n₀, hCx, hreal⟩, -, -, -, -⟩ :=
    D₀.pmix_weight_b_dom (x₀ := xiStar / 2) (half_pos hξ)
  obtain ⟨CF, cF, hCF, hFb⟩ := cardyFarBoundP_prob (trivialProductProblem w hw)
    (x₀ := xiStar + 1 / 2) (by linarith only [hξ])
  have hD₀_V : ∀ a' t : ℝ, D₀.cardyVAt a' t = lamCardyV w lam a' t := fun a' t => by
    unfold DominatedSource.cardyVAt lamCardyV DominatedSource.posPart DominatedSource.negPart
      lamPos lamNeg
    rw [hD₀w, hD₀lam]
  have hD₀_A : ∀ x : ℝ, D₀.ampl x = lamAmp lam x := fun x => by
    unfold DominatedSource.ampl lamAmp DominatedSource.posPart DominatedSource.negPart
      lamPos lamNeg
    rw [hD₀lam]
  have hD₀_tv : D₀.tv = lamTv lam := by
    unfold DominatedSource.tv lamTv
    rw [hD₀lam]
  have htv_pos : 0 < lamTv lam := hD₀_tv ▸ D₀.tv_pos
  let c_cut : ℝ := max (max 1 (max (12 * a₀) n₀)) cF
  have hD_at : ∀ {c' : ℝ}, c_cut ≤ c' →
      ∃ Dc : DominatedSource,
        Dc.w = w ∧ Dc.a = c' / 12 ∧ Dc.tv = lamTv lam ∧
        (∀ t : ℝ, Dc.cardyV t = lamCardyV w lam (c' / 12) t) := by
    intro c' hc'
    have h12 : 12 * a₀ ≤ c' :=
      (le_max_left _ _).trans ((le_max_right 1 _).trans ((le_max_left _ _).trans hc'))
    obtain ⟨Dc, hDcw, _, hDclam, _, _, hDca⟩ := hfam (a := c' / 12) (by linarith only [h12])
    refine ⟨Dc, hDcw, hDca, ?_, fun t => ?_⟩
    · unfold DominatedSource.tv lamTv; rw [hDclam]
    · unfold DominatedSource.cardyV DominatedSource.signedInt lamCardyV
        FiveTerm.CtuWeightMeasure.cardyVS FiveTerm.CtuWeightMeasure.sInt
        DominatedSource.posPart DominatedSource.negPart lamPos lamNeg
      rw [hDcw, hDca, hDclam]
  refine ⟨{
    V := fun c' t => lamCardyV w lam (c' / 12) t
    A := lamAmp lam
    c₀ := c_cut
    K := Cx
    hK := hCx
    L := 4 * π * S * lamTv lam
    hL := by positivity [Real.pi_pos, hS, htv_pos.le]
    Cd := lamTv lam
    hCd := htv_pos.le
    nonneg := fun {c' t} hc ht => by
      obtain ⟨Dc, _, _, _, hV⟩ := hD_at hc
      rw [← hV t]
      exact Dc.cardyV_nonneg ht
    cont := fun {c'} hc => by
      obtain ⟨Dc, _, _, _, hV⟩ := hD_at hc
      have heq : lamCardyV w lam (c' / 12) = Dc.cardyV := funext fun t => (hV t).symm
      rw [heq]
      exact Dc.continuous_cardyV
    dom := fun {c' t} hc ht => by
      obtain ⟨Dc, hDcw, hDca, hDctv, hV⟩ := hD_at hc
      rw [← hV t, ← hDctv, ← hDcw, ← hDca]
      exact Dc.cardyV_le ht
    asymp := fun {c' x} hc hx => by
      have hn₀ : n₀ ≤ c' :=
        (le_max_right _ _).trans ((le_max_right 1 _).trans ((le_max_left _ _).trans hc))
      have hstep := hreal hn₀ hx.1
      rwa [hD₀_V (c' / 12) (c' * x ^ 2 / 3), hD₀_A x, hD₀w] at hstep
    A_pos := hlp.2 xiStar hξ
    A_nonneg := fun x hx => (hlp.2 x (by linarith only [hx.1, hξ])).le
    A_lip := fun x hx => by
      have hlip := D₀.abs_ampl_sub_le (x := x) (y := xiStar)
        (by linarith only [hx.1, hξ]) hξ.le
      rwa [hD₀_A x, hD₀_A xiStar, hD₀S, hD₀_tv] at hlip
    far := ⟨lamTv lam * CF, c_cut, mul_pos htv_pos hCF, fun c' hc x hx => by
      obtain ⟨Dc, hDcw, hDca, hDctv, hV⟩ := hD_at hc
      obtain ⟨_, hvb⟩ := hFb c' ((le_max_right _ _).trans hc) x hx
      have ht_nn : 0 ≤ c' * x ^ 2 / 3 := by
        have hc1 : 1 ≤ c' := (le_max_left 1 _).trans ((le_max_left _ _).trans hc)
        positivity
      have hVn : 0 ≤ lamCardyV w lam (c' / 12) (c' * x ^ 2 / 3) := by
        rw [← hV _]; exact Dc.cardyV_nonneg ht_nn
      refine ⟨hVn, ?_⟩
      have hup : lamCardyV w lam (c' / 12) (c' * x ^ 2 / 3) ≤
          lamTv lam * kernelK w (c' / 12) (c' * x ^ 2 / 3) := by
        rw [← hV _, ← hDctv, ← hDcw, ← hDca]; exact Dc.cardyV_le ht_nn
      have hE : 0 ≤ Real.exp (-(c' * Bessel.besselL x)) * (2 / 3 * c' * x) := by
        have hc1 : 1 ≤ c' := (le_max_left 1 _).trans ((le_max_left _ _).trans hc)
        have hx0 : 0 ≤ x := by linarith only [hx, hξ]
        positivity
      have hKt : kernelK w (c' / 12) (c' * x ^ 2 / 3) =
          (trivialProductProblem w hw).cardyV (c' / 12) (c' * x ^ 2 / 3) := by
        rw [trivial_cardyV]
      calc lamCardyV w lam (c' / 12) (c' * x ^ 2 / 3) *
            Real.exp (-(c' * Bessel.besselL x)) * (2 / 3 * c' * x)
          = lamCardyV w lam (c' / 12) (c' * x ^ 2 / 3) *
              (Real.exp (-(c' * Bessel.besselL x)) * (2 / 3 * c' * x)) := by ring
        _ ≤ (lamTv lam * kernelK w (c' / 12) (c' * x ^ 2 / 3)) *
              (Real.exp (-(c' * Bessel.besselL x)) * (2 / 3 * c' * x)) :=
            mul_le_mul_of_nonneg_right hup hE
        _ = lamTv lam * ((trivialProductProblem w hw).cardyV (c' / 12) (c' * x ^ 2 / 3) *
              Real.exp (-(c' * Bessel.besselL x)) * (2 / 3 * c' * x)) := by rw [hKt]; ring
        _ ≤ lamTv lam * (CF * √c' * √x * (1 + x) ^ (w - 1)) :=
            mul_le_mul_of_nonneg_left hvb htv_pos.le
        _ = _ := by ring⟩
  }, fun _ _ => rfl, fun _ => rfl⟩

end FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

namespace FormalResearch.ModularBootstrap.Duality.DominatedSource

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure
open FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Hankel
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Mixtures.DominatedFloor

/-- **Every `D : DominatedSource` produces a `SmoothWeight`** across large charges via PM-S0
necessity (`D.pmix_floor_necessity_dom`) and `exists_smoothWeight_of_laplacePositive`:
`W.V c' t = D.cardyVAt (c' / 12) t` and `W.A x = D.ampl x`. -/
theorem exists_smoothWeight_dom (D : DominatedSource) :
    ∃ W : SmoothWeight D.w D.hw,
      (∀ c' t : ℝ, W.V c' t = D.cardyVAt (c' / 12) t) ∧
      (∀ x : ℝ, W.A x = D.ampl x) :=
  exists_smoothWeight_of_laplacePositive D.w D.hw D.hS D.lam D.hsupp D.pmix_floor_necessity_dom

/-! ### 4. Atomic corollaries via `DominatedSource.ofFloorAt` -/

section AtomicBridge

variable {src : ShiftSource} {Fl : FloorData src} {a : ℝ}

/-- Complex signed integral of any `f : ℝ → ℂ` against `ofFloorAt Fl h` reduces to the finite
atomic sum `∑_j coef_j f(shift_j)`. -/
lemma ofFloorAt_sIntC (h : Fl.At a) (f : ℝ → ℂ) :
    sIntC (ofFloorAt Fl h).posPart (ofFloorAt Fl h).negPart f =
      ∑ j, (src.coef j : ℂ) * f (src.shift j) := by
  let D := ofFloorAt Fl h
  have hint : ∀ (μ : Measure ℝ), μ ≤ src.atomPos ∨ μ ≤ src.atomNeg →
      (∫ r, f r ∂μ) = ((∫ r, (f r).re ∂μ : ℝ) : ℂ) + Complex.I * ((∫ r, (f r).im ∂μ : ℝ) : ℂ) := by
    intro μ hμ
    have hre : Integrable (fun r => (f r).re) μ := by
      rcases hμ with hle | hle
      · exact (src.integrable_atomPos _).mono_measure hle
      · exact (src.integrable_atomNeg _).mono_measure hle
    have him : Integrable (fun r => (f r).im) μ := by
      rcases hμ with hle | hle
      · exact (src.integrable_atomPos _).mono_measure hle
      · exact (src.integrable_atomNeg _).mono_measure hle
    have hreC : Integrable (fun r => Complex.ofRealCLM ((f r).re)) μ :=
      Complex.ofRealCLM.integrable_comp hre
    have himC : Integrable (fun r => Complex.I * Complex.ofRealCLM ((f r).im)) μ :=
      (Complex.ofRealCLM.integrable_comp him).const_mul Complex.I
    have hdecomp : f = fun r => Complex.ofRealCLM ((f r).re) +
        Complex.I * Complex.ofRealCLM ((f r).im) := by
      funext r
      apply Complex.ext <;> simp [Complex.ofRealCLM_apply]
    conv_lhs => rw [hdecomp]
    rw [integral_add hreC himC, integral_const_mul,
      Complex.ofRealCLM.integral_comp_comm hre, Complex.ofRealCLM.integral_comp_comm him]
    rfl
  unfold sIntC
  rw [hint D.posPart (Or.inl src.posPart_le_atomPos),
    hint D.negPart (Or.inr src.negPart_le_atomNeg)]
  have hsub_re : (∫ r, (f r).re ∂D.posPart) - (∫ r, (f r).re ∂D.negPart) =
      ∑ j, src.coef j * (f (src.shift j)).re := src.integral_sub_eq (fun r => (f r).re)
  have hsub_im : (∫ r, (f r).im ∂D.posPart) - (∫ r, (f r).im ∂D.negPart) =
      ∑ j, src.coef j * (f (src.shift j)).im := src.integral_sub_eq (fun r => (f r).im)
  have hsplit : (((∫ r, (f r).re ∂D.posPart : ℝ) : ℂ) +
        Complex.I * ((∫ r, (f r).im ∂D.posPart : ℝ) : ℂ)) -
      (((∫ r, (f r).re ∂D.negPart : ℝ) : ℂ) +
        Complex.I * ((∫ r, (f r).im ∂D.negPart : ℝ) : ℂ)) =
      ((((∫ r, (f r).re ∂D.posPart) - (∫ r, (f r).re ∂D.negPart) : ℝ) : ℂ)) +
        Complex.I * ((((∫ r, (f r).im ∂D.posPart) - (∫ r, (f r).im ∂D.negPart) : ℝ) : ℂ)) := by
    push_cast; ring
  change (((∫ r, (f r).re ∂D.posPart : ℝ) : ℂ) +
        Complex.I * ((∫ r, (f r).im ∂D.posPart : ℝ) : ℂ)) -
      (((∫ r, (f r).re ∂D.negPart : ℝ) : ℂ) +
        Complex.I * ((∫ r, (f r).im ∂D.negPart : ℝ) : ℂ)) = _
  rw [hsplit, hsub_re, hsub_im]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply Complex.ext <;> simp

/-- **Atomic corollary of `pmix_crossing_b_dom`**: recovers `Mixtures.pmix_crossing_b` via
`DominatedSource.ofFloorAt`. -/
theorem pmix_crossing_b_of_dom {c' C : ℝ} (_hc' : 0 < c') (hA : Fl.At (c' / 12))
    {h ĥ : ℝ → ℝ} {H0 : ℂ → ℂ}
    (hcont : ContinuousOn h (Ici 0)) (hcont' : ContinuousOn ĥ (Ici 0))
    (hd : DecayBound c' C h) (hd' : DecayBound c' C ĥ)
    (hF : 𝓕 (radialLift src.w h) = radialLift src.w ĥ)
    (hH : StripContinuation c' h H0) :
    Mixtures.TestClass src (c' / 12) (pairOdd h ĥ) ∧ DecayBound c' C (pairOdd h ĥ) ∧
      ((src.gVac (c' / 12) (pairOdd h ĥ) : ℝ) : ℂ) =
        (1 / 2 : ℂ) * ∑ j, (src.coef j : ℂ) * H0 (bAlpha c' (c' / 12 - src.shift j)) -
          (π : ℂ) * ((∫ t in Ioi (0 : ℝ), h t * src.cardyV (c' / 12) t : ℝ) : ℂ) := by
  let D := ofFloorAt Fl hA
  have hc_eq : D.cTilde = c' := by
    show 12 * (c' / 12) = c'; ring
  have hd_D : DecayBound D.cTilde C h := by rwa [hc_eq]
  have hd'_D : DecayBound D.cTilde C ĥ := by rwa [hc_eq]
  have hH_D : StripContinuation D.cTilde h H0 := by rwa [hc_eq]
  obtain ⟨hmem, hdec, hvac⟩ := D.pmix_crossing_b_dom hcont hcont' hd_D hd'_D hF hH_D
  rw [ofFloorAt_testClass_iff] at hmem
  rw [hc_eq] at hdec hvac
  rw [ofFloorAt_gVac, ofFloorAt_sIntC hA] at hvac
  have hV : (fun t => h t * D.cardyV t) = fun t => h t * src.cardyV (c' / 12) t := by
    ext t; rw [ofFloorAt_cardyV]
  rw [hV] at hvac
  exact ⟨hmem, hdec, hvac⟩

/-- **Atomic corollary of `k7_dom`**: recovers `Mixtures.k7_src` via `DominatedSource.ofFloorAt`. -/
theorem k7_src_of_dom {c' : ℝ} {B : ℂ → ℂ} (_hc' : 0 < c') (hA : Fl.At (c' / 12))
    (hB : InnerCombHyp c' B)
    (hK : K7ConclusionW (trivialProductProblem src.w src.hw) c' B) :
    Mixtures.TestClass src (c' / 12)
        (pairOdd (combProfile c' B) (hankelTransform src.w (combProfile c' B))) ∧
      ((src.gVac (c' / 12)
          (pairOdd (combProfile c' B) (hankelTransform src.w (combProfile c' B))) : ℝ) : ℂ) =
        (1 / 2 : ℂ) * ∑ j, (src.coef j : ℂ) * combH0 B (bAlpha c' (c' / 12 - src.shift j)) -
          (π : ℂ) * ((∫ t in Ioi (0 : ℝ), combProfile c' B t * src.cardyV (c' / 12) t : ℝ) : ℂ) ∧
      ‖(1 / 2 : ℂ) * ∑ j, (src.coef j : ℂ) *
          combH0 B (bAlpha c' (c' / 12 - src.shift j))‖ ≤ src.tv := by
  let D := ofFloorAt Fl hA
  have hc_eq : D.cTilde = c' := by
    show 12 * (c' / 12) = c'; ring
  have hB_D : InnerCombHyp D.cTilde B := by rwa [hc_eq]
  have hK_D : K7ConclusionW (trivialProductProblem D.w D.hw) D.cTilde B := by
    change K7ConclusionW (trivialProductProblem src.w src.hw) D.cTilde B
    rwa [hc_eq]
  obtain ⟨hmem, hvac, hbd⟩ := D.k7_dom hB_D hK_D
  change D.TestClass
      (pairOdd (combProfile D.cTilde B) (hankelTransform src.w (combProfile D.cTilde B))) at hmem
  rw [hc_eq, ofFloorAt_testClass_iff] at hmem
  change ((D.gVac
        (pairOdd (combProfile D.cTilde B)
          (hankelTransform src.w (combProfile D.cTilde B))) : ℝ) : ℂ) = _ at hvac
  rw [hc_eq, ofFloorAt_gVac, ofFloorAt_sIntC hA] at hvac
  have hV : (fun t => combProfile c' B t * D.cardyV t) =
      fun t => combProfile c' B t * src.cardyV (c' / 12) t := by
    ext t; rw [ofFloorAt_cardyV]
  rw [hV] at hvac
  rw [hc_eq, ofFloorAt_sIntC hA] at hbd
  -- Note `D.tv ≤ src.tv` (`posPart ≤ atomPos` and `negPart ≤ atomNeg` when atoms coalesce!)
  have htv_le : D.tv ≤ src.tv := by
    have hP : (D.posPart univ).toReal ≤ (src.atomPos univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.1 src.posPart_le_atomPos univ)
    have hN : (D.negPart univ).toReal ≤ (src.atomNeg univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.1 src.negPart_le_atomNeg univ)
    have hatomP : (src.atomPos univ).toReal = ∑ j, max (src.coef j) 0 := by
      have h1 := src.integral_atomPos (fun _ => (1 : ℝ))
      simp only [integral_const, smul_eq_mul, mul_one, Measure.real] at h1
      exact h1
    have hatomN : (src.atomNeg univ).toReal = ∑ j, max (-src.coef j) 0 := by
      have h1 := src.integral_atomNeg (fun _ => (1 : ℝ))
      simp only [integral_const, smul_eq_mul, mul_one, Measure.real] at h1
      exact h1
    have habs_sum : ∑ j, max (src.coef j) 0 + ∑ j, max (-src.coef j) 0 = src.tv := by
      unfold ShiftSource.tv
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases le_or_gt 0 (src.coef j) with hj | hj
      · rw [max_eq_left hj, max_eq_right (by linarith only [hj]), abs_of_nonneg hj, add_zero]
      · rw [max_eq_right hj.le, max_eq_left (by linarith only [hj]), abs_of_neg hj, zero_add]
    have hDtv : D.tv = (D.posPart univ).toReal + (D.negPart univ).toReal := D.tv_eq
    linarith only [hDtv, hP, hN, hatomP, hatomN, habs_sum]
  exact ⟨hmem, hvac, hbd.trans htv_le⟩

end AtomicBridge

end FormalResearch.ModularBootstrap.Duality.DominatedSource

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_crossing_b_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_crossing_b_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.comb_term_le_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.comb_term_le_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.k7_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.k7_dom

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.exists_smoothWeight_of_laplacePositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.DominatedFloor.exists_smoothWeight_of_laplacePositive

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.exists_smoothWeight_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.exists_smoothWeight_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_crossing_b_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_crossing_b_of_dom

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.k7_src_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.k7_src_of_dom
