module

public import FormalResearch.ModularBootstrap.Mixtures.CrossingA
public import FormalResearch.ModularBootstrap.Mixtures.KernelProd
public import FormalResearch.ModularBootstrap.Upper.Membership.FWM

/-!
# `pmix:crossing` (b): comb membership and the vacuum identity for a measure source

`positive_mixtures.tex`, Lemma PM.3 (b).  Let `(h₀, ĥ₀)` be a comb and its Hankel transform in the abstract form of
`Upper.Membership.fwM_of_decay` (continuous profiles, Fourier pair on `ℝ^{2w}`, the decay
`|h₀|, |ĥ₀| ≤ C e^{-n' L(x) - πx}`, strip continuation `H₀` with `H₀(b) = h₀(n' b²/3)` on `ℝ`), at the parameter
`n' = c'`, `a = c'/12`, and put `g_w = ½ (h₀ - ĥ₀)` (`pairOdd`).  For an atomic source at a charge with the floor:

* `g_w ∈ \overline{\mathcal A}_{w, src}` and `g_w` has the decay of the envelope;
* the vacuum identity `pmix:comb-vac`:
  `g_vac = ½ ∑_j coef_j H₀(b_{a - shift_j}) - π ∫₀^∞ h₀ V dt`, where `H₀(b_α) = "h₀(-α)"`
  (the paper's `½ ∫ h₀(-a'+r) dλ(r)`), as an identity in `ℂ` (both sides are real);
* the comb term is bounded by `‖λ‖_TV = C_vac` when `|h₀(-α)| ≤ 2` at the source shifts.

The proof is the proof of `fwM_membership_vacuum` for the signed combination of kernels
`V = ∑_j coef_j K_{a - shift_j}`, plus the comparison `|V| ≤ ‖λ‖_TV K_a` for the test-class integrability.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real FourierTransform

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FixedWeight FormalResearch.ModularBootstrap.Upper.Membership
  FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
  FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure

namespace FloorData.At

variable {src : ShiftSource} {F : FloorData src} {a : ℝ}

/-- A test function of `Q ≡ 1` (weight `V = K_a`) is a source test function. -/
lemma testClass_of_trivial (h : F.At a) {g : ℝ → ℝ}
    (hg : Crossing.TestClass (trivialProductProblem src.w src.hw) a g) : TestClass src a g := by
  refine ⟨hg.cont, hg.int_lift, hg.fourier_odd, ?_⟩
  have hKint : IntegrableOn (fun t => |g t| * kernelK src.w a t) (Ioi 0) :=
    hg.int_cardy.congr_fun (fun t _ => by simp only [trivial_cardyV]) measurableSet_Ioi
  have hc : ContinuousOn (fun t => |g t| * src.cardyV a t) (Ioi 0) :=
    ((hg.cont.abs.mono Ioi_subset_Ici_self).mul (src.continuous_cardyV _).continuousOn)
  refine (hKint.const_mul src.tv).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ht
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (h.pos_V ht0).le)]
  calc |g t| * src.cardyV a t ≤ |g t| * (src.tv * kernelK src.w a t) :=
        mul_le_mul_of_nonneg_left (h.upper ht0.le) (abs_nonneg _)
    _ = src.tv * (|g t| * kernelK src.w a t) := by ring

end FloorData.At

namespace ShiftSource

variable (src : ShiftSource)

lemma kernel_fubini_measure {a : ℝ} (ha : src.ShiftLE a) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r ∈ Icc 0 src.S) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Ici 0)) (hkψ : KernelIntegrable src.w a ψ) :
    IntegrableOn (fun t => ψ t * ∫ r, kernelK src.w (a - r) t ∂μ) (Ioi 0) ∧
    ContinuousOn (fun r => ∫ t in Ioi (0 : ℝ), ψ t * kernelK src.w (a - r) t) (Icc 0 src.S) ∧
    (∫ t in Ioi (0 : ℝ), ψ t * ∫ r, kernelK src.w (a - r) t ∂μ) =
      ∫ r, (∫ t in Ioi (0 : ℝ), ψ t * kernelK src.w (a - r) t) ∂μ := by
  let f : ℝ → ℝ → ℝ := fun t r => ψ t * kernelK src.w (a - r) t
  let f₁ : ℝ → ℝ → ℝ := fun t r => ψ (max t 0) * kernelK src.w (a - r) t
  have hψ₁_cont : Continuous fun t : ℝ => ψ (max t 0) :=
    hψ.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  have hf₁_cont : Continuous (Function.uncurry f₁) := by
    change Continuous fun p : ℝ × ℝ => ψ (max p.1 0) * kernelK src.w (a - p.2) p.1
    exact (hψ₁_cont.comp continuous_fst).mul
      ((FormalResearch.ModularBootstrap.Duality.continuous_kernelK_prod src.w).comp
        ((continuous_const.sub continuous_snd).prodMk continuous_fst))
  have hae1 : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod μ), p.1 ∈ Ioi (0 : ℝ) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).2
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht =>
        Eventually.of_forall fun _ => ht)
  have hae2 : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod μ), p.2 ∈ Icc 0 src.S :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => hsupp)
  have hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    refine hf₁_cont.aestronglyMeasurable.congr ?_
    filter_upwards [hae1] with p ht
    show ψ (max p.1 0) * kernelK src.w (a - p.2) p.1 = ψ p.1 * kernelK src.w (a - p.2) p.1
    rw [max_eq_left (le_of_lt ht)]
  have hdom : Integrable (fun p : ℝ × ℝ => (|ψ p.1| * kernelK src.w a p.1) * (1 : ℝ))
      ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
    Integrable.mul_prod hkψ (integrable_const (1 : ℝ))
  have hf_int : Integrable (Function.uncurry f) ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    refine hdom.mono' hf_meas ?_
    filter_upwards [hae1, hae2] with p ht hr
    have ht0 : 0 ≤ p.1 := (mem_Ioi.mp ht).le
    have hα0 : 0 ≤ a - p.2 := by linarith only [hr.2, (show src.S ≤ a from ha)]
    have hαa : a - p.2 ≤ a := by linarith only [hr.1]
    change ‖ψ p.1 * kernelK src.w (a - p.2) p.1‖ ≤ (|ψ p.1| * kernelK src.w a p.1) * 1
    rw [mul_one, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (kernelK_nonneg hα0 ht0)]
    exact mul_le_mul_of_nonneg_left (kernelK_mono_alpha hα0 hαa ht0) (abs_nonneg _)
  have hpull : (fun t => ψ t * ∫ r, kernelK src.w (a - r) t ∂μ) =
      fun t => ∫ r, f t r ∂μ := by
    ext t
    exact (integral_const_mul (ψ t) _).symm
  have hcont_r : ContinuousOn (fun r => ∫ t in Ioi (0 : ℝ), ψ t * kernelK src.w (a - r) t)
      (Icc 0 src.S) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun t => |ψ t| * kernelK src.w a t) ?_ ?_ hkψ ?_
    · intro r _
      exact ((hψ.mono Ioi_subset_Ici_self).mul
        (continuous_kernelK src.w (a - r)).continuousOn).aestronglyMeasurable measurableSet_Ioi
    · intro r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      have hα0 : 0 ≤ a - r := by linarith only [hr.2, (show src.S ≤ a from ha)]
      have hαa : a - r ≤ a := by linarith only [hr.1]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (kernelK_nonneg hα0 ht0)]
      exact mul_le_mul_of_nonneg_left (kernelK_mono_alpha hα0 hαa ht0) (abs_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      exact (continuous_const.mul ((continuous_kernelK_alpha src.w t).comp
        (continuous_const.sub continuous_id))).continuousOn
  refine ⟨?_, hcont_r, ?_⟩
  · rw [hpull]; exact hf_int.integral_prod_left
  · rw [hpull, MeasureTheory.integral_integral_swap hf_int]

/-- Fubini swap against `src.cardyV`: for continuous `ψ` on `[0, ∞)` with
`KernelIntegrable src.w a ψ`, `ψ * src.cardyV` is integrable on `(0, ∞)` and
`∫₀^∞ ψ(t) V(t) dt = ∫_{[0, S]} (∫₀^∞ ψ(t) K_{a - r}^{(w)}(t) dt) dλ(r)`. -/
lemma integral_mul_cardyV_eq_sInt {a : ℝ} (ha : src.ShiftLE a) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ici 0))
    (hkψ : KernelIntegrable src.w a ψ) :
    IntegrableOn (fun t => ψ t * src.cardyV a t) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), ψ t * src.cardyV a t) =
      sInt src.μp src.μn
        (fun r => ∫ t in Ioi (0 : ℝ), ψ t * kernelK src.w (a - r) t) := by
  obtain ⟨hiP, _, hsP⟩ := src.kernel_fubini_measure ha src.μp src.supp.p hψ hkψ
  obtain ⟨hiN, _, hsN⟩ := src.kernel_fubini_measure ha src.μn src.supp.n hψ hkψ
  have hfun : (fun t => ψ t * src.cardyV a t) =
      fun t => ψ t * (∫ r, kernelK src.w (a - r) t ∂src.μp) -
        ψ t * (∫ r, kernelK src.w (a - r) t ∂src.μn) := by
    ext t; unfold cardyV cardyVS sInt; ring
  rw [hfun]
  refine ⟨hiP.sub hiN, ?_⟩
  rw [integral_sub hiP hiN, hsP, hsN]
  rfl

end ShiftSource

/-- **`pmix:crossing` (b)** (Lemma PM.3 (b)): comb membership, decay and the vacuum identity `pmix:comb-vac`
for a measure source `λ = μp - μn` at the charge `a = c'/12 ≥ S`, for a test class of the trivial product
transferred to the source (the hypotheses on `(h₀, ĥ₀)` are those of `fwM_of_decay`):
`g_vac = ½ ∫ H₀(b_{a - r}) dλ(r) - π ∫₀^∞ h₀ V dt`. -/
theorem pmix_crossing_b_meas (src : ShiftSource) {c' C : ℝ} (hc' : 0 < c') (ha : src.ShiftLE (c' / 12))
    (htc : ∀ {g : ℝ → ℝ}, Crossing.TestClass (trivialProductProblem src.w src.hw) (c' / 12) g →
      TestClass src (c' / 12) g) {h ĥ : ℝ → ℝ} {H0 : ℂ → ℂ}
    (hcont : ContinuousOn h (Ici 0)) (hcont' : ContinuousOn ĥ (Ici 0))
    (hd : DecayBound c' C h) (hd' : DecayBound c' C ĥ)
    (hF : 𝓕 (radialLift src.w h) = radialLift src.w ĥ)
    (hH : StripContinuation c' h H0) :
    TestClass src (c' / 12) (pairOdd h ĥ) ∧ DecayBound c' C (pairOdd h ĥ) ∧
      ((src.gVac (c' / 12) (pairOdd h ĥ) : ℝ) : ℂ) =
        (1 / 2 : ℂ) * sIntC src.μp src.μn (fun r => H0 (bAlpha c' ((c' / 12) - r))) -
          (π : ℂ) * ((∫ t in Ioi (0 : ℝ), h t * src.cardyV (c' / 12) t : ℝ) : ℂ) := by
  obtain ⟨hmem, hdec, -⟩ := fwM_of_decay (prob := trivialProductProblem src.w src.hw) hc'
    (by rw [trivialProductProblem_totalShift]; exact src.hS.trans ha)
    hcont hcont' hd hd' hF hH
  refine ⟨htc hmem, hdec, ?_⟩
  have hp : RadialFourierPair src.w h ĥ :=
    ⟨hcont, hcont', radialLift_integrable_of_decay src.hw hc' hcont hd,
      radialLift_integrable_of_decay src.hw hc' hcont' hd', hF⟩
  have hk : KernelIntegrable src.w (c' / 12) h :=
    kernelIntegrable_of_decay (w := src.w) src.hw hc' hcont hd
  have hk' : KernelIntegrable src.w (c' / 12) ĥ :=
    kernelIntegrable_of_decay (w := src.w) src.hw hc' hcont' hd'
  obtain ⟨hVh, -⟩ := src.integral_mul_cardyV_eq_sInt ha hcont hk
  obtain ⟨hVh', hsplit'⟩ := src.integral_mul_cardyV_eq_sInt ha hcont' hk'
  obtain ⟨-, hcont_r', -⟩ := src.kernel_fubini_measure ha src.μp src.supp.p hcont' hk'
  have hvac : ∀ r ∈ Icc 0 src.S,
      ((2 * π * ∫ t in Ioi (0 : ℝ), ĥ t * kernelK src.w ((c' / 12) - r) t : ℝ) : ℂ) =
        H0 (bAlpha c' ((c' / 12) - r)) := fun r hr => by
    have hα0 : 0 ≤ c' / 12 - r := by linarith only [hr.2, (show src.S ≤ c' / 12 from ha)]
    have hαa : c' / 12 - r ≤ c' / 12 := by linarith only [hr.1]
    exact hH.vacuum_kernel src.hw hc' hp hk' hα0 hαa
  have hg : ∫ t in Ioi (0 : ℝ), pairOdd h ĥ t * src.cardyV (c' / 12) t =
      ((∫ t in Ioi (0 : ℝ), h t * src.cardyV (c' / 12) t) -
        (∫ t in Ioi (0 : ℝ), ĥ t * src.cardyV (c' / 12) t)) / 2 := by
    have heq : ∀ t, pairOdd h ĥ t * src.cardyV (c' / 12) t =
        (h t * src.cardyV (c' / 12) t - ĥ t * src.cardyV (c' / 12) t) / 2 := fun t => by
      simp only [pairOdd]; ring
    simp_rw [heq]
    rw [integral_div, integral_sub hVh hVh']
  have hreal : src.gVac (c' / 12) (pairOdd h ĥ) =
      -π * (∫ t in Ioi (0 : ℝ), h t * src.cardyV (c' / 12) t) +
        π * sInt src.μp src.μn
          (fun r => ∫ t in Ioi (0 : ℝ), ĥ t * kernelK src.w ((c' / 12) - r) t) := by
    unfold ShiftSource.gVac
    rw [hg, hsplit']
    ring
  -- Convert `π * sInt ...` to `(1/2) * sIntC ... H0(bAlpha ...)` using `hvac` a.e. on `[0, S]`
  let J : ℝ → ℝ := fun r => ∫ t in Ioi (0 : ℝ), ĥ t * kernelK src.w ((c' / 12) - r) t
  have hJ_int_measure : ∀ {μ : Measure ℝ} [IsFiniteMeasure μ], (∀ᵐ r ∂μ, r ∈ Icc 0 src.S) →
      Integrable J μ ∧
      ((2 * π : ℝ) : ℂ) * ((∫ r, J r ∂μ : ℝ) : ℂ) =
        ∫ r, H0 (bAlpha c' ((c' / 12) - r)) ∂μ := by
    intro μ _ hμ
    have hres : μ.restrict (Icc 0 src.S) = μ := Measure.restrict_eq_self_of_ae_mem hμ
    have hJi : Integrable J μ := by
      rw [← hres]
      exact hcont_r'.integrableOn_compact isCompact_Icc
    refine ⟨hJi, ?_⟩
    have hci : Integrable (fun r => Complex.ofRealCLM (2 * π * J r)) μ :=
      Complex.ofRealCLM.integrable_comp (hJi.const_mul (2 * π))
    have hae_eq : (fun r => Complex.ofRealCLM (2 * π * J r)) =ᵐ[μ]
        (fun r => H0 (bAlpha c' ((c' / 12) - r))) := by
      filter_upwards [hμ] with r hr
      simpa only [Complex.ofRealCLM_apply] using hvac r hr
    rw [← integral_congr_ae hae_eq, Complex.ofRealCLM.integral_comp_comm (hJi.const_mul (2 * π)),
      integral_const_mul]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
  obtain ⟨_, hJP⟩ := hJ_int_measure src.supp.p
  obtain ⟨_, hJN⟩ := hJ_int_measure src.supp.n
  push_cast at hJP hJN
  have hsInt_eq : (π : ℂ) * ((sInt src.μp src.μn J : ℝ) : ℂ) =
      (1 / 2 : ℂ) * sIntC src.μp src.μn (fun r => H0 (bAlpha c' ((c' / 12) - r))) := by
    unfold sInt sIntC
    push_cast
    have hsub : (2 * (π : ℂ)) * (((∫ r, J r ∂src.μp : ℝ) : ℂ) -
        ((∫ r, J r ∂src.μn : ℝ) : ℂ)) =
        (∫ r, H0 (bAlpha c' ((c' / 12) - r)) ∂src.μp) -
          (∫ r, H0 (bAlpha c' ((c' / 12) - r)) ∂src.μn) := by
      rw [mul_sub, hJP, hJN]
    linear_combination (1 / 2 : ℂ) * hsub
  rw [hreal]
  push_cast
  change -(π : ℂ) * ((∫ t in Ioi (0 : ℝ), h t * src.cardyV (c' / 12) t : ℝ) : ℂ) +
      (π : ℂ) * ((sInt src.μp src.μn J : ℝ) : ℂ) = _
  rw [hsInt_eq]
  ring

/-- **`pmix:crossing` (b)** for floor data: the transfer `htc` is `FloorData.At.testClass_of_trivial`. -/
theorem pmix_crossing_b {src : ShiftSource} {F : FloorData src} {c' C : ℝ} (hc' : 0 < c')
    (hA : F.At (c' / 12)) {h ĥ : ℝ → ℝ} {H0 : ℂ → ℂ}
    (hcont : ContinuousOn h (Ici 0)) (hcont' : ContinuousOn ĥ (Ici 0))
    (hd : DecayBound c' C h) (hd' : DecayBound c' C ĥ)
    (hF : 𝓕 (radialLift src.w h) = radialLift src.w ĥ)
    (hH : StripContinuation c' h H0) :
    TestClass src (c' / 12) (pairOdd h ĥ) ∧ DecayBound c' C (pairOdd h ĥ) ∧
      ((src.gVac (c' / 12) (pairOdd h ĥ) : ℝ) : ℂ) =
        (1 / 2 : ℂ) * sIntC src.μp src.μn (fun r => H0 (bAlpha c' (c' / 12 - r))) -
          (π : ℂ) * ((∫ t in Ioi (0 : ℝ), h t * src.cardyV (c' / 12) t : ℝ) : ℂ) :=
  pmix_crossing_b_meas src hc' hA.shift (fun hg => hA.testClass_of_trivial hg) hcont hcont' hd hd' hF hH

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.pmix_crossing_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pmix_crossing_b

/-- **The comb term of `pmix:comb-vac` is bounded by `C_vac = ‖λ‖_TV`** as soon as `‖H₀(b_{a - r})‖ ≤ 2` on the
source support `[0, S]`. -/
theorem comb_term_le {src : ShiftSource} {c' : ℝ} {H0 : ℂ → ℂ}
    (hb : ∀ r ∈ Icc 0 src.S, ‖H0 (bAlpha c' (c' / 12 - r))‖ ≤ 2) :
    ‖(1 / 2 : ℂ) * sIntC src.μp src.μn (fun r => H0 (bAlpha c' (c' / 12 - r)))‖ ≤ src.tv := by
  rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  have hs := norm_sIntC_le src.supp (f := fun r => H0 (bAlpha c' (c' / 12 - r))) (ε := 2) hb
  unfold ShiftSource.tv
  linarith only [hs]

/-- **The comb term for a mixture** (`pmix:comb-vac`, last clause): for the flattened mixture the comb term is
`½ ∑_i d_i ∑_S (-1)^{|S|} H₀(b_{a - r_i - shiftSum S})`, the paper's `½ ∑_{i,u} d_i c_{i,u} h₀(-a' + r'_i + u)`. -/
theorem MixtureData.comb_term_eq (M : MixtureData) (c' : ℝ) (H0 : ℂ → ℂ) :
    sIntC M.toSource.μp M.toSource.μn (fun r => H0 (bAlpha c' (c' / 12 - r))) =
      ∑ i, (M.d i : ℂ) * ∑ S : Finset (Fin (M.Q i).m),
        (-1 : ℂ) ^ S.card * H0 (bAlpha c' (c' / 12 - M.r i - (M.Q i).shiftSum S)) := by
  unfold MixtureData.toSource ShiftSource.ofAtoms
  dsimp only
  rw [sIntC_atoms, M.sum_toSource]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  show ((M.d i * (-1 : ℝ) ^ S.card : ℝ) : ℂ) * H0 (bAlpha c' (c' / 12 - (M.r i + (M.Q i).shiftSum S))) = _
  rw [sub_add_eq_sub_sub]
  push_cast
  ring

end FormalResearch.ModularBootstrap.Mixtures
