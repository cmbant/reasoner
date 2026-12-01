module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Local
public import FormalResearch.ModularBootstrap.Upper.Design.AmplitudeLogDeriv

/-!
# Local amplitude hypotheses are stable under products (`E3`, `cts:SDV-upper`)

`LocalAmp S M M' A` (analytic, zero-free, `‖(log A)'‖ ≤ M`, `‖(log A)''‖ ≤ M'` on `S`) for products, exponentials,
the square-root factor `z^{1/2}` and the Hankel factor `1 + ε_H(k z)`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Hankel

lemma LocalAmp.mono {S T : Set ℂ} {M M' : ℝ} {A : ℂ → ℂ} (h : LocalAmp S M M' A) (hT : T ⊆ S) :
    LocalAmp T M M' A :=
  ⟨h.holo.mono hT, fun b hb => h.nonzero b (hT hb), fun b hb => h.logDeriv_bound b (hT hb),
    fun b hb => h.logDeriv2_bound b (hT hb)⟩

lemma LocalAmp.mono_const {S : Set ℂ} {M M₁ M' M₁' : ℝ} {A : ℂ → ℂ} (h : LocalAmp S M M' A)
    (h1 : M ≤ M₁) (h2 : M' ≤ M₁') : LocalAmp S M₁ M₁' A :=
  ⟨h.holo, h.nonzero, fun b hb => (h.logDeriv_bound b hb).trans h1,
    fun b hb => (h.logDeriv2_bound b hb).trans h2⟩

lemma LocalAmp.mul {S : Set ℂ} {M₁ M₁' M₂ M₂' : ℝ} {f g : ℂ → ℂ} (hf : LocalAmp S M₁ M₁' f)
    (hg : LocalAmp S M₂ M₂' g) : LocalAmp S (M₁ + M₂) (M₁' + M₂') (fun z => f z * g z) := by
  have key : ∀ b ∈ S, (fun z => deriv (fun w => f w * g w) z / (f z * g z)) =ᶠ[𝓝 b]
      (fun z => deriv f z / f z + deriv g z / g z) := by
    intro b hb
    have haf := hf.holo b hb
    have hag := hg.holo b hb
    filter_upwards [haf.eventually_analyticAt, hag.eventually_analyticAt,
      haf.continuousAt.eventually_ne (hf.nonzero b hb),
      hag.continuousAt.eventually_ne (hg.nonzero b hb)] with z hfz hgz hf0 hg0
    rw [deriv_fun_mul hfz.differentiableAt hgz.differentiableAt]
    field_simp
  refine ⟨fun b hb => (hf.holo b hb).mul (hg.holo b hb),
    fun b hb => mul_ne_zero (hf.nonzero b hb) (hg.nonzero b hb), fun b hb => ?_, fun b hb => ?_⟩
  · have h := (key b hb).self_of_nhds
    have e : deriv (fun w => f w * g w) b / (f b * g b) = deriv f b / f b + deriv g b / g b := h
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (hf.logDeriv_bound b hb) (hg.logDeriv_bound b hb))
  · rw [(key b hb).deriv_eq]
    have d1 : DifferentiableAt ℂ (fun z => deriv f z / f z) b :=
      ((hf.holo.deriv b hb).div (hf.holo b hb) (hf.nonzero b hb)).differentiableAt
    have d2 : DifferentiableAt ℂ (fun z => deriv g z / g z) b :=
      ((hg.holo.deriv b hb).div (hg.holo b hb) (hg.nonzero b hb)).differentiableAt
    rw [deriv_fun_add d1 d2]
    exact (norm_add_le _ _).trans (add_le_add (hf.logDeriv2_bound b hb) (hg.logDeriv2_bound b hb))

lemma localAmp_exp {S : Set ℂ} {M M' : ℝ} {Φ : ℂ → ℂ} (hΦ : AnalyticOnNhd ℂ Φ S)
    (h1 : ∀ b ∈ S, ‖deriv Φ b‖ ≤ M) (h2 : ∀ b ∈ S, ‖deriv (deriv Φ) b‖ ≤ M') :
    LocalAmp S M M' (fun z => Complex.exp (Φ z)) := by
  have key : ∀ b ∈ S, (fun z => deriv (fun w => Complex.exp (Φ w)) z / Complex.exp (Φ z)) =ᶠ[𝓝 b]
      (fun z => deriv Φ z) := by
    intro b hb
    filter_upwards [(hΦ b hb).eventually_analyticAt] with z hz
    rw [(hz.differentiableAt.hasDerivAt.cexp).deriv]
    field_simp [Complex.exp_ne_zero]
  refine ⟨fun b hb => (hΦ b hb).cexp, fun b _ => Complex.exp_ne_zero _, fun b hb => ?_, fun b hb => ?_⟩
  · have e := (key b hb).self_of_nhds
    simp only at e
    rw [e]; exact h1 b hb
  · rw [(key b hb).deriv_eq]; exact h2 b hb

lemma localAmp_sqrt {S : Set ℂ} {m : ℝ} (hm : 0 < m) (hS : ∀ b ∈ S, 0 < b.im ∧ m ≤ ‖b‖) :
    LocalAmp S (1 / (2 * m)) (1 / (2 * m ^ 2)) (fun z : ℂ => z ^ (1 / 2 : ℂ)) := by
  have hsl : ∀ b ∈ S, b ∈ Complex.slitPlane := fun b hb => Or.inr (hS b hb).1.ne'
  have hb0 : ∀ b ∈ S, b ≠ 0 := fun b hb h => by simpa [h] using (hS b hb).1
  have han : ∀ b ∈ S, AnalyticAt ℂ (fun z : ℂ => z ^ (1 / 2 : ℂ)) b := fun b hb =>
    (analyticAt_id).cpow analyticAt_const (hsl b hb)
  have key : ∀ b ∈ S, (fun z => deriv (fun w : ℂ => w ^ (1 / 2 : ℂ)) z / z ^ (1 / 2 : ℂ)) =ᶠ[𝓝 b]
      (fun z => 1 / (2 * z)) := by
    intro b hb
    have hopen : {z : ℂ | 0 < z.im} ∈ 𝓝 b := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hS b hb).1
    filter_upwards [hopen] with z hz
    have := logDeriv_sqrt_factor (z := z) hz
    rwa [logDeriv_apply] at this
  have hn1 : ∀ b ∈ S, ‖(1 : ℂ) / (2 * b)‖ ≤ 1 / (2 * m) := by
    intro b hb
    rw [norm_div, norm_one, norm_mul]
    simp only [Complex.norm_ofNat]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [(hS b hb).2])
  refine ⟨han, fun b hb => sqrt_factor_ne_zero (hS b hb).1, fun b hb => ?_, fun b hb => ?_⟩
  · have e := (key b hb).self_of_nhds
    simp only at e
    rw [e]; exact hn1 b hb
  · rw [(key b hb).deriv_eq]
    have hd : HasDerivAt (fun z : ℂ => 1 / (2 * z)) (-1 / (2 * b ^ 2)) b := by
      have := ((hasDerivAt_id b).const_mul (2 : ℂ)).inv (mul_ne_zero two_ne_zero (hb0 b hb))
      have e : (fun z : ℂ => 1 / (2 * z)) = fun z : ℂ => (2 * id z)⁻¹ := by
        funext z; simp
      rw [e]
      refine this.congr_deriv ?_
      simp only [id]
      field_simp
    rw [hd.deriv]
    rw [norm_div, norm_neg, norm_one, norm_mul, norm_pow]
    simp only [Complex.norm_ofNat]
    have hmb : m ≤ ‖b‖ := (hS b hb).2
    have : m ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ hm.le hmb 2
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

lemma LocalAmp.inv {S : Set ℂ} {M M' : ℝ} {f : ℂ → ℂ} (hf : LocalAmp S M M' f) :
    LocalAmp S M M' (fun z => (f z)⁻¹) := by
  have key : ∀ b ∈ S, (fun z => deriv (fun w => (f w)⁻¹) z / (f z)⁻¹) =ᶠ[𝓝 b]
      (fun z => -(deriv f z / f z)) := by
    intro b hb
    have haf := hf.holo b hb
    filter_upwards [haf.eventually_analyticAt, haf.continuousAt.eventually_ne (hf.nonzero b hb)]
      with z hfz hf0
    rw [deriv_fun_inv'' hfz.differentiableAt hf0]
    field_simp
  refine ⟨fun b hb => (hf.holo b hb).inv (hf.nonzero b hb), fun b hb => inv_ne_zero (hf.nonzero b hb),
    fun b hb => ?_, fun b hb => ?_⟩
  · have e := (key b hb).self_of_nhds
    simp only at e
    rw [e, norm_neg]; exact hf.logDeriv_bound b hb
  · rw [(key b hb).deriv_eq]
    have d1 : DifferentiableAt ℂ (fun z => deriv f z / f z) b :=
      ((hf.holo.deriv b hb).div (hf.holo b hb) (hf.nonzero b hb)).differentiableAt
    rw [deriv.fun_neg, norm_neg]
    exact hf.logDeriv2_bound b hb

lemma localAmp_of_logDeriv {S : Set ℂ} {f : ℂ → ℂ} {C : ℝ} (han : AnalyticOnNhd ℂ f S)
    (hne : ∀ b ∈ S, f b ≠ 0) (h : ∀ b ∈ S, ‖logDeriv f b‖ + ‖deriv (logDeriv f) b‖ ≤ C) :
    LocalAmp S C C f := by
  have e : logDeriv f = fun z => deriv f z / f z := funext fun z => logDeriv_apply f z
  refine ⟨han, hne, fun b hb => ?_, fun b hb => ?_⟩
  · have := h b hb
    rw [logDeriv_apply] at this
    linarith [norm_nonneg (deriv (logDeriv f) b)]
  · have := h b hb
    rw [e] at this
    linarith [norm_nonneg (deriv f b / f b)]

lemma localAmp_ampF4 {k : ℝ} (hk : 8 ≤ k) {S : Set ℂ} (hS : ∀ b ∈ S, 3 / 8 ≤ b.im) :
    LocalAmp S 2 28 (ampF4 k) := by
  have hk0 : 0 < k := by linarith
  have hkpos : ∀ b ∈ S, 0 < k * b.im := fun b hb => by
    have := hS b hb; positivity
  have hkz : ∀ b ∈ S, 1 ≤ ‖(k : ℂ) * b‖ := fun b hb => by
    have h1 := Complex.abs_im_le_norm ((k : ℂ) * b)
    rw [Complex.im_ofReal_mul, abs_of_pos (hkpos b hb)] at h1
    have := hS b hb
    nlinarith
  have hdiff : DifferentiableOn ℂ (ampF4 k) {z : ℂ | 0 < k * z.im} := fun z hz =>
    (hasDerivAt_ampF4 hz).differentiableAt.differentiableWithinAt
  have hopen : IsOpen {z : ℂ | 0 < k * z.im} :=
    isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)
  have han : ∀ b ∈ S, AnalyticAt ℂ (ampF4 k) b := fun b hb =>
    hdiff.analyticAt (hopen.mem_nhds (hkpos b hb))
  have hne : ∀ b ∈ S, ampF4 k b ≠ 0 := fun b hb =>
    ampF4_ne_zero hk0 (by have := hS b hb; linarith) (hkz b hb)
  have key : ∀ b ∈ S, (fun z => deriv (ampF4 k) z / ampF4 k z) =ᶠ[𝓝 b] (hankelLogD k) := by
    intro b hb
    filter_upwards [hopen.mem_nhds (hkpos b hb)] with z hz
    have := logDeriv_ampF4 hz
    rwa [logDeriv_apply] at this
  refine ⟨han, hne, fun b hb => ?_, fun b hb => ?_⟩
  · have e := (key b hb).self_of_nhds
    simp only at e
    rw [e]
    exact (norm_hankelLogD_le hk0 (hkpos b hb) (hkz b hb)).trans (hankel_part_numeric hk (hS b hb)).1
  · rw [(key b hb).deriv_eq]
    have hnez : hankelR (-Complex.I * ((k : ℂ) * b)) ≠ 0 := by
      have := hne b hb
      rw [ampF4_eq] at this
      intro h; apply this; rw [h]; simp
    rw [(hasDerivAt_hankelLogD (hkpos b hb) hnez).deriv]
    exact (norm_deriv_hankelLogD_le hk0 (hkpos b hb) (hkz b hb)).trans
      (hankel_part_numeric hk (hS b hb)).2

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
