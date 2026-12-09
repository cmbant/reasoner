module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulkC4Base

/-!
# Paper J, Milestone M2: parametric calculus helpers (`hestenesBoth`, 2D IFT, double Hadamard, `C^2` weighted integrals)

Reusable analytic helpers for `BulkPhaseInputs` (`Sigma_reg`, `Sigma_bdd` at `M ≤ 1`) and
`SoftPhaseInputs` (`muS_reg`, `Sigma_bdd` at `M ≤ 1`):

* `hestenesBoth L f`: `C^4` Hestenes reflection of `f` across both endpoints of `[0, L]`, giving a
  `C^4` function on `[-L/16, L + L/16]` agreeing with `f` on `[0, L]`.
* `contDiffAt_implicit_prod`: local `C^n` (`n ≠ 0`) regularity of an implicit solution `F (p, η p) = 0`
  for `p ∈ ℝ × ℝ` and `η : ℝ × ℝ → ℝ`, via `ContDiffAt.implicitFunction`.
* `hadamard_double_zero`: for `f ∈ C^2([0, 1])` with `f 0 = f 1 = 0`,
  `f s = s * (1 - s) * ∫ σ in 0..1, ∫ τ in 0..1, (-τ * deriv (deriv f) (τ * (1 - σ * (1 - s))))`.
* `hasFDerivAt_integral_weight`: differentiating `p ↦ ∫ s in 0..1, w s * Φ p s` under the integral
  sign for an integrable weight `w` and `C^1` integrand `Φ : ℝ × ℝ → ℝ → ℝ`, with explicit operator
  norm bound `(∫ s in 0..1, |w s|) * M`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Filter Topology MeasureTheory intervalIntegral
open FormalResearch.JacobiEigenvectors.Charts

/-! ### 1. Two-sided `C^4` Hestenes extension on `[0, L]` -/

/-- Two-sided `C^4` Hestenes extension of `f` from `[0, L]` to `[-L/16, L + L/16]`. -/
def hestenesBoth (L : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ L / 2 then hestenes4 f u else hestenes4 (fun s => f (L - s)) (L - u)

lemma hestenesBoth_eq_of_mem {L : ℝ} {f : ℝ → ℝ} {u : ℝ} (hu : u ∈ Icc 0 L) :
    hestenesBoth L f u = f u := by
  unfold hestenesBoth
  split_ifs with h
  · exact hestenes4_of_nonneg f hu.1
  · rw [hestenes4_of_nonneg (fun s => f (L - s)) (by linarith [hu.2]), sub_sub_cancel]

lemma hestenesBoth_eq_left {L : ℝ} {f : ℝ → ℝ} {u : ℝ} (hu : u ≤ L) :
    hestenesBoth L f u = hestenes4 f u := by
  unfold hestenesBoth
  split_ifs with h
  · rfl
  · push Not at h
    have h0 : 0 ≤ u := by linarith
    rw [hestenes4_of_nonneg (fun s => f (L - s)) (by linarith), sub_sub_cancel,
      hestenes4_of_nonneg f h0]

lemma hestenesBoth_eq_right {L : ℝ} {f : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) :
    hestenesBoth L f u = hestenes4 (fun s => f (L - s)) (L - u) := by
  unfold hestenesBoth
  split_ifs with h
  · have hL : 0 ≤ L - u := by linarith
    rw [hestenes4_of_nonneg f hu, hestenes4_of_nonneg (fun s => f (L - s)) hL, sub_sub_cancel]
  · rfl

/-- `hestenesBoth L f` is `C^4` on `Icc (-L/16) (L + L/16)` whenever `f` is `C^4` on `Icc 0 L`. -/
lemma hestenesBoth_contDiffOn {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Icc 0 L)) :
    ContDiffOn ℝ 4 (hestenesBoth L f) (Icc (-(L / 16)) (L + L / 16)) := by
  have h1 : ContDiffOn ℝ 4 (hestenes4 f) (Icc (-(L / 16)) L) := (hestenes4_contDiffOn hL hf).1
  have hfr : ContDiffOn ℝ 4 (fun s => f (L - s)) (Icc 0 L) :=
    hf.comp (contDiffOn_const.sub contDiffOn_id) (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  have h2 : ContDiffOn ℝ 4 (fun u => hestenes4 (fun s => f (L - s)) (L - u)) (Icc 0 (L + L / 16)) :=
    (hestenes4_contDiffOn hL hfr).1.comp (contDiffOn_const.sub contDiffOn_id)
      (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  intro u hu
  by_cases hmid : u < 3 * L / 4
  · have hmem : Icc (-(L / 16)) L ∈ 𝓝[Icc (-(L / 16)) (L + L / 16)] u :=
      mem_nhdsWithin.mpr ⟨Iio (3 * L / 4), isOpen_Iio, hmid, fun v hv => by
        have hv1 : v < 3 * L / 4 := hv.1
        exact ⟨hv.2.1, by linarith⟩⟩
    have hcd := (h1 u ⟨hu.1, by linarith⟩).mono_of_mem_nhdsWithin hmem
    refine hcd.congr_of_eventuallyEq ?_ (hestenesBoth_eq_left (by linarith))
    filter_upwards [hmem] with v hv
    exact hestenesBoth_eq_left hv.2
  · push Not at hmid
    have hmem : Icc 0 (L + L / 16) ∈ 𝓝[Icc (-(L / 16)) (L + L / 16)] u :=
      mem_nhdsWithin.mpr ⟨Ioi (L / 4), isOpen_Ioi, show L / 4 < u by linarith, fun v hv => by
        have hv1 : L / 4 < v := hv.1
        exact ⟨by linarith, hv.2.2⟩⟩
    have hcd := (h2 u ⟨by linarith, hu.2⟩).mono_of_mem_nhdsWithin hmem
    refine hcd.congr_of_eventuallyEq ?_ (hestenesBoth_eq_right (by linarith))
    filter_upwards [hmem] with v hv
    exact hestenesBoth_eq_right hv.1

/-! ### 2. Local `C^n` Implicit Function Theorem on `(ℝ × ℝ) × ℝ → ℝ` -/

private lemma continuousLinearMap_real_isInvertible' (T : ℝ →L[ℝ] ℝ) (h : T 1 ≠ 0) :
    T.IsInvertible := by
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x => T 1 * x
      invFun := fun x => (T 1)⁻¹ * x
      left_inv := fun x => by field_simp [h]
      right_inv := fun x => by field_simp [h]
      map_add' := fun x y => by ring
      map_smul' := fun c x => by simp [smul_eq_mul]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hTe : (e : ℝ →L[ℝ] ℝ) = T := by
    apply ContinuousLinearMap.ext; intro x
    change T 1 * x = T x
    have : x = x • (1 : ℝ) := by simp
    conv_rhs => rw [this, map_smul, smul_eq_mul]
    ring
  exact ⟨e, hTe⟩

/-- Local `C^n` (`n ≠ 0`) regularity of an implicit solution `F (p, η p) = 0` on `(ℝ × ℝ) × ℝ → ℝ`. -/
theorem contDiffAt_implicit_prod {n : WithTop ℕ∞} (hn : n ≠ 0)
    {F : (ℝ × ℝ) × ℝ → ℝ} {η : ℝ × ℝ → ℝ} {p0 : ℝ × ℝ} {y0 : ℝ}
    (hF : ContDiffAt ℝ n F (p0, y0))
    (hη0 : η p0 = y0) (hηc : ContinuousAt η p0)
    (hsol : ∀ᶠ p in 𝓝 p0, F (p, η p) = 0)
    (hFy : deriv (fun w => F (p0, w)) y0 ≠ 0) :
    ContDiffAt ℝ n η p0 := by
  have hfd : HasFDerivAt F (fderiv ℝ F (p0, y0)) (p0, y0) :=
    (hF.differentiableAt hn).hasFDerivAt
  have hderiv_y : fderiv ℝ F (p0, y0) (0, 1) = deriv (fun w => F (p0, w)) y0 := by
    have hcomp : HasDerivAt (fun w => F (p0, w)) (fderiv ℝ F (p0, y0) (0, 1)) y0 := by
      have h := (hfd.comp y0 ((hasDerivAt_const y0 p0).prodMk (hasDerivAt_id y0)).hasFDerivAt).hasDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul] using h
    have hsub : HasDerivAt (fun w => F (p0, w)) (deriv (fun w => F (p0, w)) y0) y0 := by
      have hLd : DifferentiableAt ℝ (fun w => F (p0, w)) y0 :=
        (hF.differentiableAt hn).comp y0 ((differentiableAt_const p0).prodMk differentiableAt_id)
      exact hLd.hasDerivAt
    exact hcomp.unique hsub
  have hinv : (fderiv ℝ F (p0, y0) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    apply continuousLinearMap_real_isInvertible'
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hderiv_y ▸ hFy
  let ψ := hF.implicitFunction hn hinv
  have hψ_cd : ContDiffAt ℝ n ψ p0 := hF.contDiffAt_implicitFunction hn hinv
  have hψ_iff := hF.eventually_apply_eq_iff_implicitFunction hn hinv
  have hpair : Tendsto (fun p => (p, η p)) (𝓝 p0) (𝓝 (p0, y0)) := by
    rw [← hη0]
    exact continuousAt_id.prodMk hηc
  have hsol0 : F (p0, y0) = 0 := by
    have h0 := hsol.self_of_nhds
    rwa [hη0] at h0
  have heq : ψ =ᶠ[𝓝 p0] η := by
    filter_upwards [hpair.eventually hψ_iff, hsol] with p hp_iff hp_sol
    have hfp : F (p, η p) = F (p0, y0) := by rw [hp_sol, hsol0]
    exact hp_iff.mp hfp
  exact hψ_cd.congr_of_eventuallyEq heq.symm

/-! ### 3. Two-step Hadamard division on `[0, 1]` -/

/-- Two-step Hadamard division for `f ∈ C^2` on an open neighbourhood of `[0, 1]` with `f 0 = f 1 = 0`:
`f s = s * (1 - s) * ∫ σ in 0..1, ∫ τ in 0..1, (-τ * deriv (deriv f) (τ * (1 - σ * (1 - s))))`. -/
theorem hadamard_double_zero {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hsub : Icc (0 : ℝ) 1 ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) (hf0 : f 0 = 0) (hf1 : f 1 = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    f s = s * (1 - s) *
      ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, -(τ * deriv (deriv f) (τ * (1 - σ * (1 - s)))) := by
  have hf1_cd : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hf2_cont : ContinuousOn (deriv (deriv f)) U :=
    hf1_cd.continuousOn_deriv_of_isOpen hU le_rfl
  -- Step 1: `f w = w * g w` where `g w = ∫ τ in 0..1, deriv f (τ * w)`
  set g : ℝ → ℝ := fun w => ∫ τ in (0 : ℝ)..1, deriv f (τ * w)
  have hfg : ∀ w ∈ Icc (0 : ℝ) 1, f w = w * g w := by
    intro w hw
    have hF : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => f (t * w)) (deriv f (τ * w) * w) τ := by
      intro τ hτ
      have hmem : τ * w ∈ U := hsub ⟨mul_nonneg hτ.1 hw.1, by nlinarith only [hτ.1, hτ.2, hw.1, hw.2]⟩
      have hd := ((hf.of_le (by norm_num)).differentiableOn one_ne_zero (τ * w) hmem).differentiableAt
        (hU.mem_nhds hmem) |>.hasDerivAt
      exact hd.comp τ (((hasDerivAt_id τ).mul_const w).congr_deriv (one_mul w))
    have hint : IntervalIntegrable (fun τ => deriv f (τ * w) * w) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      refine (hf1_cd.continuousOn.comp (by fun_prop : ContinuousOn (fun τ : ℝ => τ * w) (Icc 0 1)) fun τ hτ => ?_).mul continuousOn_const
      exact hsub ⟨mul_nonneg hτ.1 hw.1, by nlinarith only [hτ.1, hτ.2, hw.1, hw.2]⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ =>
      hF τ (by rwa [uIcc_of_le zero_le_one] at hτ)) hint
    simp only [one_mul, zero_mul, hf0, sub_zero] at hftc
    rw [intervalIntegral.integral_mul_const] at hftc
    dsimp only [g]; linarith
  -- `g 1 = 0`
  have hg1 : g 1 = 0 := by have := hfg 1 ⟨zero_le_one, le_rfl⟩; rw [hf1, one_mul] at this; exact this.symm
  -- Step 2: `HasDerivAt g (∫ τ in 0..1, τ * deriv (deriv f) (τ * w)) w` for `w ∈ Icc 0 1`
  obtain ⟨r, hr_pos, hr_sub⟩ : ∃ r : ℝ, 0 < r ∧ Icc (-r) (1 + r) ⊆ U := by
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1, ∃ δ > 0, Metric.ball x δ ⊆ U := fun x hx =>
      Metric.isOpen_iff.mp hU x (hsub hx)
    -- use `Metric.exists_thickening_subset_open`
    obtain ⟨δ, hδ, hth⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_thickening_subset_open hU hsub
    refine ⟨δ / 2, half_pos hδ, fun x hx => hth ?_⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨max 0 (min x 1), ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, ?_⟩
    rw [Real.dist_eq]
    by_cases h1 : x < 0
    · rw [min_eq_left (by linarith), max_eq_left h1.le, sub_zero, abs_of_neg h1]; linarith [hx.1]
    · push Not at h1
      by_cases h2 : 1 < x
      · rw [min_eq_right h2.le, max_eq_right zero_le_one, abs_of_pos (by linarith)]; linarith [hx.2]
      · push Not at h2
        rw [min_eq_left h2, max_eq_right h1, sub_self, abs_zero]; exact hδ
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := -r) (b := 1 + r)).exists_bound_of_continuousOn (hf2_cont.mono hr_sub)
  have hg_deriv : ∀ w ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (∫ τ in (0 : ℝ)..1, τ * deriv (deriv f) (τ * w)) w := by
    intro w hw
    have hnh : Ioo (-r) (1 + r) ∈ 𝓝 w := Ioo_mem_nhds (by linarith [hw.1]) (by linarith [hw.2])
    have hmem_I : ∀ x ∈ Ioo (-r) (1 + r), ∀ τ ∈ Icc (0 : ℝ) 1, τ * x ∈ Icc (-r) (1 + r) := by
      intro x hx τ hτ
      constructor <;> nlinarith [hx.1, hx.2, hτ.1, hτ.2, hr_pos]
    have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (a := 0) (b := 1) (F := fun x τ => deriv f (τ * x)) (F' := fun x τ => τ * deriv (deriv f) (τ * x))
      (x₀ := w) (s := Ioo (-r) (1 + r)) (bound := fun _ => max M2 0) hnh
      (Filter.eventually_of_mem hnh fun x hx =>
        ((hf1_cd.continuousOn.comp (by fun_prop) fun τ hτ =>
          hr_sub (hmem_I x hx τ (by rwa [uIcc_of_le zero_le_one] at hτ))).mono uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc)
      ((hf1_cd.continuousOn.comp (by fun_prop) fun τ hτ =>
        hr_sub (hmem_I w ⟨by linarith [hw.1], by linarith [hw.2]⟩ τ
          (by rwa [uIcc_of_le zero_le_one] at hτ))).intervalIntegrable)
      (((continuousOn_id.mul (hf2_cont.comp (by fun_prop : ContinuousOn (fun τ : ℝ => τ * w) (uIcc 0 1)) fun τ hτ =>
        hr_sub (hmem_I w ⟨by linarith [hw.1], by linarith [hw.2]⟩ τ
          (by rwa [uIcc_of_le zero_le_one] at hτ)))).mono uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc)
      (Filter.Eventually.of_forall fun τ hτ x hx => by
        rw [uIoc_of_le zero_le_one] at hτ
        have hτI : τ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hτ
        have hb := hM2 (τ * x) (hmem_I x hx τ hτI)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hτI.1]
        have h1 : |deriv (deriv f) (τ * x)| ≤ max M2 0 := by
          rw [← Real.norm_eq_abs]; exact hb.trans (le_max_left _ _)
        nlinarith [hτI.1, hτI.2, le_max_right M2 0])
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun τ hτ x hx => by
        rw [uIoc_of_le zero_le_one] at hτ
        have hmem : τ * x ∈ U := hr_sub (hmem_I x hx τ (Ioc_subset_Icc_self hτ))
        have hd := (hf1_cd.differentiableOn one_ne_zero (τ * x) hmem).differentiableAt (hU.mem_nhds hmem) |>.hasDerivAt
        have hcomp := hd.comp x ((hasDerivAt_id x).const_mul τ)
        exact hcomp.congr_deriv (by ring))
    exact key.2
  -- Step 3: `g s = g s - g 1 = (1 - s) * ∫ σ in 0..1, -g'(1 - σ * (1 - s))`
  have hgs : g s = (1 - s) *
      ∫ σ in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..1, -(τ * deriv (deriv f) (τ * (1 - σ * (1 - s)))) := by
    have hG : ∀ σ ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t => g (1 - t * (1 - s)))
          ((∫ τ in (0 : ℝ)..1, τ * deriv (deriv f) (τ * (1 - σ * (1 - s)))) * (-(1 - s))) σ := by
      intro σ hσ
      have hmem : 1 - σ * (1 - s) ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [hσ.1, hσ.2, hs.1, hs.2], by nlinarith [hσ.1, hs.2]⟩
      have hlin : HasDerivAt (fun t => 1 - t * (1 - s)) (-(1 - s)) σ := by
        simpa using ((hasDerivAt_id σ).mul_const (1 - s)).const_sub 1
      exact (hg_deriv _ hmem).comp σ hlin
    have hint : IntervalIntegrable (fun σ => (∫ τ in (0 : ℝ)..1, τ * deriv (deriv f) (τ * (1 - σ * (1 - s)))) * (-(1 - s)))
        volume 0 1 := by
      have hcont : ContinuousOn (fun σ => ∫ τ in (0 : ℝ)..1, τ * deriv (deriv f) (τ * (1 - σ * (1 - s)))) (Icc 0 1) := by
        set φ : ℝ → ℝ → ℝ := fun σ τ => τ * deriv (deriv f) (max 0 (min (τ * (1 - σ * (1 - s))) 1))
        have hφ_cont : Continuous (Function.uncurry φ) := by
          have hc1 : Continuous (fun p : ℝ × ℝ => max (0 : ℝ) (min (p.2 * (1 - p.1 * (1 - s))) 1)) := by fun_prop
          have hc2 : ContinuousOn (deriv (deriv f)) (Icc 0 1) := hf2_cont.mono hsub
          exact continuous_snd.mul (hc2.comp_continuous hc1 fun p =>
            ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)
        have hpara := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hφ_cont (0 : ℝ) 1
        refine hpara.continuousOn.congr fun σ hσ => intervalIntegral.integral_congr fun τ hτ => ?_
        rw [uIcc_of_le zero_le_one] at hτ
        have h0 : 0 ≤ τ * (1 - σ * (1 - s)) := mul_nonneg hτ.1 (by nlinarith only [hσ.1, hσ.2, hs.1, hs.2])
        have h1 : τ * (1 - σ * (1 - s)) ≤ 1 := by
          have hb : 1 - σ * (1 - s) ≤ 1 := by nlinarith only [hσ.1, hσ.2, hs.1, hs.2]
          have ha : 0 ≤ 1 - σ * (1 - s) := by nlinarith only [hσ.1, hσ.2, hs.1, hs.2]
          nlinarith only [hτ.1, hτ.2, ha, hb]
        dsimp only [φ]; rw [min_eq_left h1, max_eq_right h0]
      exact (hcont.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ hσ =>
      hG σ (by rwa [uIcc_of_le zero_le_one] at hσ)) hint
    have h1 : 1 - (1 : ℝ) * (1 - s) = s := by ring
    have h0 : 1 - (0 : ℝ) * (1 - s) = 1 := by ring
    rw [h1, h0, hg1, sub_zero] at hftc
    rw [← hftc, intervalIntegral.integral_mul_const]
    have hneg : ∀ σ, ∫ τ in (0 : ℝ)..1, -(τ * deriv (deriv f) (τ * (1 - σ * (1 - s)))) =
        -(∫ τ in (0 : ℝ)..1, τ * deriv (deriv f) (τ * (1 - σ * (1 - s)))) := fun σ =>
      intervalIntegral.integral_neg
    simp_rw [hneg, intervalIntegral.integral_neg]
    ring
  rw [hfg s hs, hgs]
  ring

end FormalResearch.JacobiEigenvectors.TheoremA

end
