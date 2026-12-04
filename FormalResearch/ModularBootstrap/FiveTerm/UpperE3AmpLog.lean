module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Local
public import FormalResearch.ModularBootstrap.Upper.Design.AmplitudeLogDeriv
public import FormalResearch.ModularBootstrap.Upper.Hankel.HankelOrderPAsym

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

/-- Order-`p` reflected-power factor `z ↦ (-i z)^p` as a `LocalAmp` on any set `S ⊆ {Im > 0, ‖·‖ ≥ m}`
(`ctu:strip`, `ctu:smooth-env`). -/
lemma localAmp_negI_mul_pow (p : ℕ) {S : Set ℂ} {m : ℝ} (hm : 0 < m)
    (hS : ∀ b ∈ S, 0 < b.im ∧ m ≤ ‖b‖) :
    LocalAmp S ((p : ℝ) / m) ((p : ℝ) / m ^ 2) (fun z : ℂ => (-Complex.I * z) ^ p) := by
  have hb0 : ∀ b ∈ S, b ≠ 0 := fun b hb h => by simpa [h] using (hS b hb).1
  have hne : ∀ b ∈ S, (-Complex.I * b) ^ p ≠ 0 := fun b hb =>
    pow_ne_zero p (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (hb0 b hb))
  have han : AnalyticOnNhd ℂ (fun z : ℂ => (-Complex.I * z) ^ p) S := fun b _ =>
    (analyticAt_const.mul analyticAt_id).pow p
  have key : ∀ b ∈ S, (fun z : ℂ => deriv (fun w : ℂ => (-Complex.I * w) ^ p) z / (-Complex.I * z) ^ p) =ᶠ[𝓝 b]
      (fun z : ℂ => (p : ℂ) / z) := by
    intro b hb
    have hopen : {z : ℂ | 0 < z.im} ∈ 𝓝 b :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hS b hb).1
    filter_upwards [hopen] with z hz
    have hz0 : z ≠ 0 := fun h => by simpa [h] using hz
    have hd : HasDerivAt (fun w : ℂ => (-Complex.I * w) ^ p)
        ((p : ℂ) * (-Complex.I * z) ^ (p - 1) * (-Complex.I)) z := by
      have h1 : HasDerivAt (fun w : ℂ => -Complex.I * w) (-Complex.I) z := by
        simpa using (hasDerivAt_id z).const_mul (-Complex.I)
      have h2 := HasDerivAt.fun_pow h1 p
      exact h2.congr_deriv (by ring)
    rw [hd.deriv]
    cases p with
    | zero => simp
    | succ n =>
      have hne' : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz0
      rw [Nat.add_sub_cancel, pow_succ]
      field_simp [hne', hz0]
  refine ⟨han, hne, fun b hb => ?_, fun b hb => ?_⟩
  · have e := (key b hb).self_of_nhds
    simp only at e
    rw [e, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg p) hm (hS b hb).2
  · rw [(key b hb).deriv_eq]
    have hd : HasDerivAt (fun z : ℂ => (p : ℂ) / z) (-(p : ℂ) / b ^ 2) b := by
      have h1 := (hasDerivAt_id b).inv (hb0 b hb)
      have h2 := h1.const_mul (p : ℂ)
      have e : (fun z : ℂ => (p : ℂ) / z) = fun z : ℂ => (p : ℂ) * (id z)⁻¹ := by
        funext z; simp [div_eq_mul_inv]
      rw [e]
      refine h2.congr_deriv ?_
      simp only [id]; ring
    rw [hd.deriv, norm_div, norm_neg, Complex.norm_natCast, norm_pow]
    have hmb : m ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ hm.le (hS b hb).2 2
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg p) (sq_pos_of_pos hm) hmb

/-- Order-`p` Hankel factor `z ↦ 1 + ε_p(k z)` (`ctu:strip`, `HankelOrderPAsym`). -/
noncomputable def ampF4Ord (p : ℕ) (k : ℝ) (z : ℂ) : ℂ :=
  1 + hankelEpsOrd p ((k : ℂ) * z)

/-- `LocalAmp` for the order-`p` Hankel factor `1 + ε_p(k z)` on `{Im b ≥ 3/8}` for `k ≥ k₀(p)`
(`ctu:strip`, `HankelOrderPAsym.exists_hankelEpsOrd_bounds`). -/
theorem localAmp_ampF4Ord (p : ℕ) :
    ∃ k₀ M M' : ℝ, 0 < k₀ ∧ 0 ≤ M ∧ 0 ≤ M' ∧ ∀ {k : ℝ}, k₀ ≤ k → ∀ {S : Set ℂ},
      (∀ b ∈ S, 3 / 8 ≤ b.im) → LocalAmp S M M' (ampF4Ord p k) := by
  obtain ⟨C, hC, hb⟩ := exists_hankelEpsOrd_bounds p
  refine ⟨max (16 * C / 3 + 1) 8, 2 * (C / (3 / 8)), 2 * (C / (3 / 8) ^ 2) + (2 * (C / (3 / 8))) ^ 2,
    lt_of_lt_of_le (by norm_num) (le_max_right _ _), by positivity, by positivity, fun {k} hk {S} hS => ?_⟩
  have hk8 : 8 ≤ k := (le_max_right _ _).trans hk
  have hkC : 16 * C / 3 + 1 ≤ k := (le_max_left _ _).trans hk
  have hk0 : 0 < k := by linarith
  have him : ∀ b ∈ S, 0 < ((k : ℂ) * b).im := fun b hbS => by
    rw [Complex.im_ofReal_mul]; have := hS b hbS; positivity
  have hnorm_ge : ∀ b ∈ S, 3 / 8 * k ≤ ‖(k : ℂ) * b‖ := fun b hbS => by
    have h1 := Complex.abs_im_le_norm ((k : ℂ) * b)
    have h2 : ((k : ℂ) * b).im = k * b.im := Complex.im_ofReal_mul k b
    rw [h2, abs_of_pos (by have := hS b hbS; positivity)] at h1
    have := hS b hbS; nlinarith
  have hnorm2 : ∀ b ∈ S, 2 ≤ ‖(k : ℂ) * b‖ := fun b hbS => by linarith [hnorm_ge b hbS]
  have hε_le : ∀ b ∈ S, ‖hankelEpsOrd p ((k : ℂ) * b)‖ ≤ 1 / 2 := fun b hbS => by
    have h1 := (hb ((k : ℂ) * b) (him b hbS)).1 (by linarith [hnorm2 b hbS])
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith [hnorm2 b hbS])]
    have := hnorm_ge b hbS
    nlinarith
  have hden_ge : ∀ b ∈ S, 1 / 2 ≤ ‖ampF4Ord p k b‖ := fun b hbS => by
    unfold ampF4Ord
    have h1 := norm_sub_norm_le (1 : ℂ) (-hankelEpsOrd p ((k : ℂ) * b))
    rw [sub_neg_eq_add, norm_neg, norm_one] at h1
    linarith [hε_le b hbS]
  have hne : ∀ b ∈ S, ampF4Ord p k b ≠ 0 := fun b hbS =>
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hden_ge b hbS))
  have hopen : IsOpen {z : ℂ | 0 < ((k : ℂ) * z).im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_const.mul continuous_id))
  have hdiff_eps : DifferentiableOn ℂ (fun z => hankelEpsOrd p ((k : ℂ) * z)) {z : ℂ | 0 < ((k : ℂ) * z).im} := by
    intro z hz
    have h1 := (differentiableOn_hankelEpsOrd p).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
    exact (h1.comp z ((differentiableAt_const (k : ℂ)).mul differentiableAt_id)).differentiableWithinAt
  have han : AnalyticOnNhd ℂ (ampF4Ord p k) S := fun b hbS => by
    have h1 : DifferentiableOn ℂ (ampF4Ord p k) {z : ℂ | 0 < ((k : ℂ) * z).im} :=
      (differentiableOn_const 1).add hdiff_eps
    exact h1.analyticAt (hopen.mem_nhds (him b hbS))
  have hd1_eq : ∀ z, 0 < ((k : ℂ) * z).im →
      deriv (ampF4Ord p k) z = (k : ℂ) * deriv (hankelEpsOrd p) ((k : ℂ) * z) := by
    intro z hz
    have h1 := ((differentiableOn_hankelEpsOrd p).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => (k : ℂ) * w) (k : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (k : ℂ)
    have h3 : HasDerivAt (ampF4Ord p k) (deriv (hankelEpsOrd p) ((k : ℂ) * z) * (k : ℂ)) z :=
      (h1.comp z h2).const_add 1
    rw [h3.deriv]; ring
  have hd2_eq : ∀ z, 0 < ((k : ℂ) * z).im →
      deriv (deriv (ampF4Ord p k)) z = (k : ℂ) ^ 2 * deriv (deriv (hankelEpsOrd p)) ((k : ℂ) * z) := by
    intro z hz
    have hev : deriv (ampF4Ord p k) =ᶠ[𝓝 z] fun w => (k : ℂ) * deriv (hankelEpsOrd p) ((k : ℂ) * w) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact hd1_eq w hw
    rw [hev.deriv_eq]
    have hopen' : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have h1 := ((differentiableOn_hankelEpsOrd p).deriv hopen').differentiableAt (hopen'.mem_nhds hz)
    have h2 : HasDerivAt (fun w : ℂ => (k : ℂ) * w) (k : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (k : ℂ)
    have h3 : HasDerivAt (fun w : ℂ => (k : ℂ) * deriv (hankelEpsOrd p) ((k : ℂ) * w))
        ((k : ℂ) * (deriv (deriv (hankelEpsOrd p)) ((k : ℂ) * z) * (k : ℂ))) z :=
      (h1.hasDerivAt.comp z h2).const_mul (k : ℂ)
    rw [h3.deriv]; ring
  have hd1_bd : ∀ b ∈ S, ‖deriv (ampF4Ord p k) b‖ ≤ C / (3 / 8) := fun b hbS => by
    rw [hd1_eq b (him b hbS), norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    have h1 := (hb ((k : ℂ) * b) (him b hbS)).2.1 (by linarith [hnorm2 b hbS])
    have himb : 3 / 8 * k ≤ ((k : ℂ) * b).im := by
      rw [Complex.im_ofReal_mul]; have := hS b hbS; nlinarith
    have hprod : 3 / 8 * k ≤ ‖(k : ℂ) * b‖ * ((k : ℂ) * b).im := by
      have h1' : 1 ≤ ‖(k : ℂ) * b‖ := by linarith [hnorm2 b hbS]
      have h2' : 0 ≤ ((k : ℂ) * b).im := (him b hbS).le
      nlinarith
    calc k * ‖deriv (hankelEpsOrd p) ((k : ℂ) * b)‖
        ≤ k * (C / (‖(k : ℂ) * b‖ * ((k : ℂ) * b).im)) := mul_le_mul_of_nonneg_left h1 hk0.le
      _ ≤ k * (C / (3 / 8 * k)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hC (by positivity) hprod) hk0.le
      _ = C / (3 / 8) := by field_simp
  have hd2_bd : ∀ b ∈ S, ‖deriv (deriv (ampF4Ord p k)) b‖ ≤ C / (3 / 8) ^ 2 := fun b hbS => by
    rw [hd2_eq b (him b hbS), norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    have h2 := (hb ((k : ℂ) * b) (him b hbS)).2.2 (hnorm2 b hbS)
    have himb : 3 / 8 * k ≤ ((k : ℂ) * b).im := by
      rw [Complex.im_ofReal_mul]; have := hS b hbS; nlinarith
    have hsq : (3 / 8 * k) ^ 2 ≤ ((k : ℂ) * b).im ^ 2 := pow_le_pow_left₀ (by positivity) himb 2
    have hprod : (3 / 8) ^ 2 * k ^ 2 ≤ ‖(k : ℂ) * b‖ * ((k : ℂ) * b).im ^ 2 := by
      have h1' : 1 ≤ ‖(k : ℂ) * b‖ := by linarith [hnorm2 b hbS]
      nlinarith [sq_nonneg ((k : ℂ) * b).im]
    calc k ^ 2 * ‖deriv (deriv (hankelEpsOrd p)) ((k : ℂ) * b)‖
        ≤ k ^ 2 * (C / (‖(k : ℂ) * b‖ * ((k : ℂ) * b).im ^ 2)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg k)
      _ ≤ k ^ 2 * (C / ((3 / 8) ^ 2 * k ^ 2)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hC (by positivity) hprod) (sq_nonneg k)
      _ = C / (3 / 8) ^ 2 := by field_simp
  refine ⟨han, hne, fun b hbS => ?_, fun b hbS => ?_⟩
  · rw [norm_div]
    calc ‖deriv (ampF4Ord p k) b‖ / ‖ampF4Ord p k b‖
        ≤ (C / (3 / 8)) / (1 / 2) := div_le_div₀ (by positivity) (hd1_bd b hbS) (by norm_num) (hden_ge b hbS)
      _ = 2 * (C / (3 / 8)) := by ring
  · have hfa := han b hbS
    have hd_q : HasDerivAt (fun z => deriv (ampF4Ord p k) z / ampF4Ord p k z)
        ((deriv (deriv (ampF4Ord p k)) b * ampF4Ord p k b - deriv (ampF4Ord p k) b ^ 2) /
          ampF4Ord p k b ^ 2) b := by
      have hq := HasDerivAt.fun_div (hfa.deriv.differentiableAt.hasDerivAt) hfa.differentiableAt.hasDerivAt (hne b hbS)
      exact hq.congr_deriv (by ring)
    rw [hd_q.deriv]
    have hsplit : (deriv (deriv (ampF4Ord p k)) b * ampF4Ord p k b - deriv (ampF4Ord p k) b ^ 2) /
        ampF4Ord p k b ^ 2 =
        deriv (deriv (ampF4Ord p k)) b / ampF4Ord p k b - (deriv (ampF4Ord p k) b / ampF4Ord p k b) ^ 2 := by
      have := hne b hbS; field_simp
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div]
      calc ‖deriv (deriv (ampF4Ord p k)) b‖ / ‖ampF4Ord p k b‖
          ≤ (C / (3 / 8) ^ 2) / (1 / 2) :=
            div_le_div₀ (by positivity) (hd2_bd b hbS) (by norm_num) (hden_ge b hbS)
        _ = 2 * (C / (3 / 8) ^ 2) := by ring
    · rw [norm_pow, norm_div]
      have h1 : ‖deriv (ampF4Ord p k) b‖ / ‖ampF4Ord p k b‖ ≤ 2 * (C / (3 / 8)) := by
        calc ‖deriv (ampF4Ord p k) b‖ / ‖ampF4Ord p k b‖
            ≤ (C / (3 / 8)) / (1 / 2) :=
              div_le_div₀ (by positivity) (hd1_bd b hbS) (by norm_num) (hden_ge b hbS)
          _ = 2 * (C / (3 / 8)) := by ring
      exact pow_le_pow_left₀ (by positivity) h1 2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.localAmp_negI_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localAmp_negI_mul_pow

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.localAmp_ampF4Ord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localAmp_ampF4Ord

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
