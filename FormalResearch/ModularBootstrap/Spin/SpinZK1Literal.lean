module

public import FormalResearch.ModularBootstrap.Spin.SpinZK1Slit

/-!
# SPIN-Z: the literal `S*_slit` of `eq:K15` (`spinnotes:K1`(3))

Paper II, `spinning_integer_exact_slope.tex`, Lemma K.1 (`spinnotes:K1`) item (3).  The paper defines
`psi*_slit(u; v) = inf_{0 < rho < 1/|w(-iv)|} (-u log rho + Delta max_theta Re P_4(rho e^{i theta}; -iv))`
and `S*_slit(x, Delta; u_0) = sup_{u >= 0} (psi*_slit(u; v) - f_x(u + u_0))`.  `SpinZK1Slit` proves `eq:K15`
for every measurable `S` with `|m_n(-iv)| <= exp(a (S(x) + f_x(u_0 + n/a)))` (the witness form the proof of
`eq:K15` needs).  Here:

* `p4PsiStar`, `p4SlitSstar`: the infimum over all admissible radii and the supremum over all `u >= 0`, with
  the angular maximum over all `theta : ℝ`.
* `norm_multCoeff_le_exp_psiStar`, `norm_multCoeff_slit_le_Sstar`: `S*_slit` is a witness (Cauchy at every
  admissible radius, then the infimum).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ### Angular maximum and the radius infimum -/

/-- `theta ↦ Re P(rho e^{i theta})`. -/
noncomputable def p4Circ (S : P4Data) (ρ θ : ℝ) : ℝ :=
  (S.P ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re

/-- The angular maximum `max_theta Re P(rho e^{i theta})` (a `⨆` over `theta : ℝ`). -/
noncomputable def p4CircMax (S : P4Data) (ρ : ℝ) : ℝ := ⨆ θ : ℝ, p4Circ S ρ θ

/-- The paper's `psi*_slit(u)` for the symbol `S`: the infimum over all radii `0 < rho < 1/|w|` of
`-u log rho + Delta max_theta Re P(rho e^{i theta})`. -/
noncomputable def p4PsiStar (S : P4Data) (Δ u : ℝ) : ℝ :=
  ⨅ ρ : {ρ : ℝ // 0 < ρ ∧ ρ * ‖S.w‖ < 1}, (-u * Real.log ρ + Δ * p4CircMax S ρ)

lemma p4Circ_periodic (S : P4Data) (ρ : ℝ) : Function.Periodic (p4Circ S ρ) (2 * π) := by
  intro θ
  unfold p4Circ
  have : Complex.exp ((((θ + 2 * π : ℝ)) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [show (((θ + 2 * π : ℝ) : ℂ) * Complex.I) = (θ : ℂ) * Complex.I + 2 * π * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [this]

lemma p4Circ_continuous (S : P4Data) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ * ‖S.w‖ < 1) :
    Continuous (p4Circ S ρ) := by
  rw [continuous_iff_continuousAt]
  intro θ
  have hq : ‖S.w * ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ < 1 := by
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ0]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, Real.exp_zero, mul_one]
    nlinarith [norm_nonneg S.w]
  have hP := (S.differentiableAt_P hq).continuousAt
  have hE : ContinuousAt (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
    fun_prop
  exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := S.P) hP hE)

lemma p4Circ_range_eq (S : P4Data) :
    Set.range (p4Circ S ρ) = p4Circ S ρ '' Icc 0 (2 * π) := by
  ext y
  constructor
  · rintro ⟨θ, rfl⟩
    obtain ⟨y', hy', hyθ⟩ := (p4Circ_periodic S ρ).exists_mem_Ico₀ (by positivity) θ
    exact ⟨y', ⟨hy'.1, hy'.2.le⟩, hyθ.symm⟩
  · rintro ⟨θ, -, rfl⟩
    exact ⟨θ, rfl⟩

lemma p4Circ_bddAbove (S : P4Data) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ * ‖S.w‖ < 1) :
    BddAbove (Set.range (p4Circ S ρ)) := by
  rw [p4Circ_range_eq S]
  exact isCompact_Icc.bddAbove_image (p4Circ_continuous S hρ0 hρ).continuousOn

lemma p4Circ_le_max (S : P4Data) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ * ‖S.w‖ < 1) (θ : ℝ) :
    p4Circ S ρ θ ≤ p4CircMax S ρ :=
  le_ciSup (p4Circ_bddAbove S hρ0 hρ) θ

/-- `Delta max_theta Re P(rho e^{i theta}) >= 0` for `Delta >= 0` (since `P(0) = 0`; from the Cauchy
estimate at `n = 0`). -/
lemma p4_mul_circMax_nonneg (S : P4Data) {ρ Δ : ℝ} (hρ : 0 < ρ) (hρw : ρ * ‖S.w‖ < 1)
    (hΔ : 0 ≤ Δ) : 0 ≤ Δ * p4CircMax S ρ := by
  have hM : ∀ θ : ℝ, ((Δ : ℂ) * S.P ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re ≤
      Δ * p4CircMax S ρ := by
    intro θ
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (p4Circ_le_max S hρ hρw θ) hΔ
  have h := S.norm_multCoeff_mul_cauchy_disc (a := 1) (Δ := Δ) zero_le_one hρ hρw hM 0
  rw [one_mul, S.multCoeff_zero, norm_one, pow_zero, one_mul, one_mul] at h
  have := Real.log_le_log one_pos h
  rwa [Real.log_one, Real.log_exp] at this

lemma p4PsiStar_nonempty (S : P4Data) (hw0 : S.w ≠ 0) :
    Nonempty {ρ : ℝ // 0 < ρ ∧ ρ * ‖S.w‖ < 1} := by
  have hw : 0 < ‖S.w‖ := norm_pos_iff.mpr hw0
  refine ⟨⟨1 / (2 * ‖S.w‖), by positivity, ?_⟩⟩
  field_simp
  norm_num

lemma p4PsiStar_bddBelow (S : P4Data) (hw0 : S.w ≠ 0) {Δ u : ℝ} (hΔ : 0 ≤ Δ) (hu : 0 ≤ u) :
    BddBelow (Set.range fun ρ : {ρ : ℝ // 0 < ρ ∧ ρ * ‖S.w‖ < 1} =>
      -u * Real.log ρ + Δ * p4CircMax S ρ) := by
  have hw : 0 < ‖S.w‖ := norm_pos_iff.mpr hw0
  refine ⟨u * Real.log ‖S.w‖, ?_⟩
  rintro _ ⟨⟨ρ, hρ, hρw⟩, rfl⟩
  have h1 : Real.log ρ ≤ -Real.log ‖S.w‖ := by
    have : ρ ≤ ‖S.w‖⁻¹ := by
      rw [← one_div, le_div_iff₀ hw]; exact hρw.le
    have h2 := Real.log_le_log hρ this
    rwa [Real.log_inv] at h2
  have h2 := p4_mul_circMax_nonneg S hρ hρw hΔ
  show u * Real.log ‖S.w‖ ≤ -u * Real.log ρ + Δ * p4CircMax S ρ
  nlinarith

lemma p4PsiStar_le (S : P4Data) (hw0 : S.w ≠ 0) {Δ u ρ : ℝ} (hΔ : 0 ≤ Δ) (hu : 0 ≤ u)
    (hρ : 0 < ρ) (hρw : ρ * ‖S.w‖ < 1) :
    p4PsiStar S Δ u ≤ -u * Real.log ρ + Δ * p4CircMax S ρ :=
  ciInf_le (f := fun ρ : {ρ : ℝ // 0 < ρ ∧ ρ * ‖S.w‖ < 1} =>
    -u * Real.log ρ + Δ * p4CircMax S ρ) (p4PsiStar_bddBelow S hw0 hΔ hu) ⟨ρ, hρ, hρw⟩

/-- **The Cauchy bound with the infimum over radii** (`eq:K15`, proof of `spinnotes:K1`(3)):
`|m_n| <= exp(a psi*(n/a))`. -/
theorem norm_multCoeff_le_exp_psiStar (S : P4Data) (hw0 : S.w ≠ 0) {a Δ : ℝ} (ha : 0 < a)
    (hΔ : 0 ≤ Δ) (n : ℕ) :
    ‖multCoeff (a * Δ) S.P n‖ ≤ Real.exp (a * p4PsiStar S Δ ((n : ℝ) / a)) := by
  by_contra hcon
  rw [not_le] at hcon
  have hm_pos : 0 < ‖multCoeff (a * Δ) S.P n‖ := lt_of_le_of_lt (Real.exp_pos _).le hcon
  have hlt : p4PsiStar S Δ ((n : ℝ) / a) < Real.log ‖multCoeff (a * Δ) S.P n‖ / a := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hcon
    rw [Real.log_exp] at h1
    rw [lt_div_iff₀ ha]; linarith
  have := p4PsiStar_nonempty S hw0
  obtain ⟨⟨ρ, hρ, hρw⟩, hρlt⟩ := exists_lt_of_ciInf_lt hlt
  have hM : ∀ θ : ℝ, ((Δ : ℂ) * S.P ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re ≤
      Δ * p4CircMax S ρ := by
    intro θ
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (p4Circ_le_max S hρ hρw θ) hΔ
  have hC := S.norm_multCoeff_mul_cauchy_disc ha.le hρ hρw hM n
  have hρ_pow : ρ⁻¹ ^ n = Real.exp (-(n : ℝ) * Real.log ρ) := by
    conv_lhs => rw [← Real.exp_log hρ]
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
  rw [hρ_pow, ← Real.exp_add] at hC
  have hlt2 : -((n : ℝ) / a) * Real.log ρ + Δ * p4CircMax S ρ <
      Real.log ‖multCoeff (a * Δ) S.P n‖ / a := hρlt
  have h3 : -(n : ℝ) * Real.log ρ + a * (Δ * p4CircMax S ρ) <
      Real.log ‖multCoeff (a * Δ) S.P n‖ := by
    have := mul_lt_mul_of_pos_left hlt2 ha
    have e1 : a * (-((n : ℝ) / a) * Real.log ρ + Δ * p4CircMax S ρ) =
        -(n : ℝ) * Real.log ρ + a * (Δ * p4CircMax S ρ) := by field_simp
    have e2 : a * (Real.log ‖multCoeff (a * Δ) S.P n‖ / a) = Real.log ‖multCoeff (a * Δ) S.P n‖ := by
      field_simp
    linarith
  have h4 := Real.exp_lt_exp.mpr h3
  rw [Real.exp_log hm_pos] at h4
  exact absurd hC (not_le.mpr h4)

/-! ### The radius infimum over `t = rho |w|` (measurability reduction) -/

lemma p4_g_ge (S : P4Data) (hw0 : S.w ≠ 0) {Δ u ρ : ℝ} (hΔ : 0 ≤ Δ) (hu : 0 ≤ u) (hρ : 0 < ρ)
    (hρw : ρ * ‖S.w‖ < 1) :
    u * Real.log ‖S.w‖ ≤ -u * Real.log ρ + Δ * p4CircMax S ρ := by
  have hw : 0 < ‖S.w‖ := norm_pos_iff.mpr hw0
  have h1 : Real.log ρ ≤ -Real.log ‖S.w‖ := by
    have : ρ ≤ ‖S.w‖⁻¹ := by
      rw [← one_div, le_div_iff₀ hw]; exact hρw.le
    have h2 := Real.log_le_log hρ this
    rwa [Real.log_inv] at h2
  have h2 := p4_mul_circMax_nonneg S hρ hρw hΔ
  nlinarith

/-- `psi*` as an infimum over `t = rho ‖w‖ ∈ (0, 1)` (the "rational radii" reduction of the paper's
remark, before passing to a countable set). -/
lemma p4PsiStar_eq_inf_t (S : P4Data) (hw0 : S.w ≠ 0) {Δ u : ℝ} (hΔ : 0 ≤ Δ) (hu : 0 ≤ u) :
    p4PsiStar S Δ u = ⨅ t : Ioo (0 : ℝ) 1,
      (-u * Real.log (t / ‖S.w‖) + Δ * p4CircMax S (t / ‖S.w‖)) := by
  have hw : 0 < ‖S.w‖ := norm_pos_iff.mpr hw0
  have hadm : ∀ t : Ioo (0 : ℝ) 1, 0 < (t : ℝ) / ‖S.w‖ ∧ (t : ℝ) / ‖S.w‖ * ‖S.w‖ < 1 := fun t =>
    ⟨div_pos t.2.1 hw, by rw [div_mul_cancel₀ _ hw.ne']; exact t.2.2⟩
  have hnonempty : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hbdd : BddBelow (Set.range fun t : Ioo (0 : ℝ) 1 =>
      -u * Real.log ((t : ℝ) / ‖S.w‖) + Δ * p4CircMax S ((t : ℝ) / ‖S.w‖)) :=
    ⟨u * Real.log ‖S.w‖, by
      rintro _ ⟨t, rfl⟩
      exact p4_g_ge S hw0 hΔ hu (hadm t).1 (hadm t).2⟩
  apply le_antisymm
  · exact le_ciInf fun t => p4PsiStar_le S hw0 hΔ hu (hadm t).1 (hadm t).2
  · have := p4PsiStar_nonempty S hw0
    refine le_ciInf fun ρ => ?_
    have h := ciInf_le hbdd (⟨(ρ : ℝ) * ‖S.w‖, mul_pos ρ.2.1 hw, ρ.2.2⟩ : Ioo (0 : ℝ) 1)
    simpa [mul_div_cancel_right₀ _ hw.ne'] using h

/-! ### Concavity of `psi*` in `u` -/

lemma p4PsiStar_concaveOn (S : P4Data) (hw0 : S.w ≠ 0) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (p4PsiStar S Δ) := by
  have := p4PsiStar_nonempty S hw0
  refine ⟨convex_Ici 0, fun u hu v hv c₁ c₂ h1 h2 hsum => ?_⟩
  simp only [smul_eq_mul]
  refine le_ciInf fun ρ => ?_
  have hu' : (0 : ℝ) ≤ u := hu
  have hv' : (0 : ℝ) ≤ v := hv
  have a1 := p4PsiStar_le S hw0 hΔ hu' ρ.2.1 ρ.2.2
  have a2 := p4PsiStar_le S hw0 hΔ hv' ρ.2.1 ρ.2.2
  have e : -(c₁ * u + c₂ * v) * Real.log ρ + Δ * p4CircMax S ρ =
      c₁ * (-u * Real.log ρ + Δ * p4CircMax S ρ) +
        c₂ * (-v * Real.log ρ + Δ * p4CircMax S ρ) := by
    have : Δ * p4CircMax S ρ = (c₁ + c₂) * (Δ * p4CircMax S ρ) := by rw [hsum, one_mul]
    nlinarith [this]
  show c₁ * p4PsiStar S Δ u + c₂ * p4PsiStar S Δ v ≤
    -(c₁ * u + c₂ * v) * Real.log ρ + Δ * p4CircMax S ρ
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left a1 h1) (mul_le_mul_of_nonneg_left a2 h2)

/-! ### Continuity in a parameter: the family version -/

section Family

variable {ι : Type*} [TopologicalSpace ι] (D : ι → P4Data)

/-- All six fields of the family `D` are continuous. -/
def P4FamCont : Prop :=
  Continuous (fun i => (D i).g1) ∧ Continuous (fun i => (D i).A4) ∧ Continuous (fun i => (D i).w) ∧
    Continuous (fun i => (D i).g2) ∧ Continuous (fun i => (D i).g3) ∧
    Continuous (fun i => (D i).qs)

variable {D}

lemma p4Circ_family_continuous (hD : P4FamCont D) (hw0 : ∀ i, (D i).w ≠ 0)
    (hw1 : ∀ i, ‖(D i).w‖ < 1) (hqs : ∀ i, ‖(D i).qs‖ ≤ 1) {t : ℝ} (ht1 : t < 1) (ht0 : 0 < t) :
    Continuous (fun p : ι × ℝ => p4Circ (D p.1) (t / ‖(D p.1).w‖) p.2) := by
  obtain ⟨hg1, hA4, hw, hg2, hg3, hqc⟩ := hD
  have hfst : Continuous (fun p : ι × ℝ => p.1) := continuous_fst
  have hwn : Continuous (fun i => ‖(D i).w‖) := hw.norm
  have hwpos : ∀ i, 0 < ‖(D i).w‖ := fun i => norm_pos_iff.mpr (hw0 i)
  have hr : Continuous (fun i => ((t / ‖(D i).w‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.div hwn (fun i => (hwpos i).ne'))
  have hq : Continuous (fun p : ι × ℝ =>
      ((t / ‖(D p.1).w‖ : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
    have := hr.comp hfst
    have h2 : Continuous (fun p : ι × ℝ => Complex.exp ((p.2 : ℂ) * Complex.I)) := by fun_prop
    exact this.mul h2
  have hwq : ∀ p : ι × ℝ, ‖(D p.1).w * (((t / ‖(D p.1).w‖ : ℝ) : ℂ) *
      Complex.exp ((p.2 : ℂ) * Complex.I))‖ = t := by
    intro p
    have := hwpos p.1
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos ht0 this)]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, Real.exp_zero, mul_one]
    field_simp
  have hden1 : ∀ p : ι × ℝ, 1 - (D p.1).w * (((t / ‖(D p.1).w‖ : ℝ) : ℂ) *
      Complex.exp ((p.2 : ℂ) * Complex.I)) ≠ 0 := by
    intro p h
    have h1 : (D p.1).w * (((t / ‖(D p.1).w‖ : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) = 1 :=
      (sub_eq_zero.mp h).symm
    have := hwq p
    rw [h1, norm_one] at this
    linarith
  have hden2 : ∀ i, (1 - (D i).w * (D i).qs) ^ 2 ≠ 0 := fun i =>
    pow_ne_zero 2 (sub_ne_zero.mpr ((D i).w_mul_qs_ne_one (hw1 i) (hqs i)).symm)
  have hP : Continuous (fun p : ι × ℝ => (D p.1).P
      (((t / ‖(D p.1).w‖ : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))) := by
    unfold P4Data.P
    have c1 := (hg1.comp hfst).mul hq
    have cw := hw.comp hfst
    have cqs := hqc.comp hfst
    have cwq := cw.mul hq
    have cdiv1 := cwq.div (continuous_const.sub cwq) hden1
    have cdiv2 : Continuous (fun p : ι × ℝ => (D p.1).w * (((t / ‖(D p.1).w‖ : ℝ) : ℂ) *
        Complex.exp ((p.2 : ℂ) * Complex.I)) / (1 - (D p.1).w * (D p.1).qs) ^ 2) :=
      cwq.div ((continuous_const.sub (cw.mul cqs)).pow 2) (fun p => hden2 p.1)
    have cA := (hA4.comp hfst).mul (cdiv1.sub cdiv2)
    have c2 := (hg2.comp hfst).mul ((hq.pow 2).sub (((continuous_const (y := (2 : ℂ))).mul cqs).mul hq))
    have c3 := (hg3.comp hfst).mul ((hq.pow 3).sub
      (((continuous_const (y := (3 : ℂ))).mul (cqs.pow 2)).mul hq))
    exact ((c1.add cA).add c2).add c3
  exact Complex.continuous_re.comp hP

lemma p4CircMax_family_continuous (hD : P4FamCont D) (hw0 : ∀ i, (D i).w ≠ 0)
    (hw1 : ∀ i, ‖(D i).w‖ < 1) (hqs : ∀ i, ‖(D i).qs‖ ≤ 1) {t : ℝ} (ht1 : t < 1) (ht0 : 0 < t) :
    Continuous (fun i => p4CircMax (D i) (t / ‖(D i).w‖)) := by
  have hf := p4Circ_family_continuous hD hw0 hw1 hqs ht1 ht0
  have hc := isCompact_Icc (a := (0 : ℝ)) (b := 2 * π) |>.continuous_sSup
    (f := fun (i : ι) (θ : ℝ) => p4Circ (D i) (t / ‖(D i).w‖) θ) hf
  refine hc.congr fun i => ?_
  have hwpos : 0 < ‖(D i).w‖ := norm_pos_iff.mpr (hw0 i)
  unfold p4CircMax
  rw [iSup, p4Circ_range_eq (D i)]

/-- For fixed `u >= 0`, `i ↦ psi*(D i)(u)` is upper semicontinuous. -/
lemma p4PsiStar_family_usc (hD : P4FamCont D) (hw0 : ∀ i, (D i).w ≠ 0)
    (hw1 : ∀ i, ‖(D i).w‖ < 1) (hqs : ∀ i, ‖(D i).qs‖ ≤ 1) {Δ u : ℝ} (hΔ : 0 ≤ Δ) (hu : 0 ≤ u) :
    UpperSemicontinuous (fun i => p4PsiStar (D i) Δ u) := by
  have heq : (fun i => p4PsiStar (D i) Δ u) = fun i => ⨅ t : Ioo (0 : ℝ) 1,
      (-u * Real.log ((t : ℝ) / ‖(D i).w‖) + Δ * p4CircMax (D i) ((t : ℝ) / ‖(D i).w‖)) :=
    funext fun i => p4PsiStar_eq_inf_t (D i) (hw0 i) hΔ hu
  rw [heq]
  refine upperSemicontinuous_ciInf (fun i => ?_) (fun t => ?_)
  · have hw : 0 < ‖(D i).w‖ := norm_pos_iff.mpr (hw0 i)
    refine ⟨u * Real.log ‖(D i).w‖, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact p4_g_ge (D i) (hw0 i) hΔ hu (div_pos t.2.1 hw)
      (by rw [div_mul_cancel₀ _ hw.ne']; exact t.2.2)
  · have hwn : Continuous (fun i => ‖(D i).w‖) := hD.2.2.1.norm
    have hwpos : ∀ i, 0 < ‖(D i).w‖ := fun i => norm_pos_iff.mpr (hw0 i)
    have hlog : Continuous (fun i => Real.log ((t : ℝ) / ‖(D i).w‖)) :=
      Continuous.log (continuous_const.div hwn (fun i => (hwpos i).ne'))
        (fun i => (div_pos t.2.1 (hwpos i)).ne')
    exact (continuous_const.mul hlog |>.add
      (continuous_const.mul (p4CircMax_family_continuous hD hw0 hw1 hqs t.2.2 t.2.1))).upperSemicontinuous

end Family

/-! ### The slit family and `S*_slit` -/

section Slit

lemma slit_neg_I_mul_mem {bt x : ℝ} (hbt : 0 < bt) (hx : bt < x) :
    (-Complex.I * ((slitV bt x : ℝ) : ℂ)) ∈
      ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
  have hv := slitV_mem_Ioo hbt hx
  refine ⟨by simp, ?_⟩
  rintro (h | h)
  · have := congrArg Complex.im h; simp at this; linarith [hv.2]
  · have := congrArg Complex.im h; simp at this; linarith [hv.1]

lemma p4Slit_eq_hat {bt x : ℝ} (hbt : 0 < bt) (hx : bt < x) :
    p4Slit (slitV bt x) = p4DataHat (-Complex.I * ((slitV bt x : ℝ) : ℂ)) := by
  have hv := slitV_mem_Ioo hbt hx
  rw [p4DataHat_slit hv.1.le hv.2]

lemma p4Slit_w_ne_zero {bt x : ℝ} (hbt : 0 < bt) (hx : bt < x) : (p4Slit (slitV bt x)).w ≠ 0 := by
  rw [p4Slit_eq_hat hbt hx]
  simp [p4DataHat]

lemma p4Slit_norm_w_lt_one (hk : K1PosHyp) {bt x : ℝ} (hbt : 0 < bt) (hx : bt < x) :
    ‖(p4Slit (slitV bt x)).w‖ < 1 := by
  rw [p4Slit_eq_hat hbt hx]
  have h := slit_neg_I_mul_mem hbt hx
  exact norm_p4DataHat_w_lt_one_closed hk h.1 (fun e => h.2 (Or.inl e)) (fun e => h.2 (Or.inr e))

lemma p4Slit_norm_qs_le_one {bt x : ℝ} (hbt : 0 < bt) (hx : bt < x) :
    ‖(p4Slit (slitV bt x)).qs‖ ≤ 1 := by
  rw [p4Slit_eq_hat hbt hx]
  exact norm_p4DataHat_qs_le_one (slit_neg_I_mul_mem hbt hx).1

/-- The fields of `x ↦ p4Slit (v(x))` are continuous on `x > bt`. -/
lemma p4Slit_family_cont {bt : ℝ} (hbt : 0 < bt) :
    P4FamCont (fun x : Ioi bt => p4Slit (slitV bt x)) := by
  obtain ⟨hg1, hA4, hw, hg2, hg3, hqs⟩ := p4DataHat_fields_continuousOn
  have hmaps : MapsTo (fun x : ℝ => -Complex.I * ((slitV bt x : ℝ) : ℂ)) (Ioi bt)
      ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := fun x hx => slit_neg_I_mul_mem hbt hx
  have hv : ContinuousOn (fun x : ℝ => -Complex.I * ((slitV bt x : ℝ) : ℂ)) (Ioi bt) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (slitV_continuousOn bt))
  have key : ∀ f : P4Data → ℂ, ContinuousOn (fun ζ => f (p4DataHat ζ))
      ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) →
      Continuous (fun x : Ioi bt => f (p4Slit (slitV bt x))) := by
    intro f hf
    have h1 : ContinuousOn (fun x : ℝ => f (p4Slit (slitV bt x))) (Ioi bt) :=
      (hf.comp hv hmaps).congr fun x hx => by
        simp only [Function.comp_def]; rw [p4Slit_eq_hat hbt hx]
    exact continuousOn_iff_continuous_domRestrict.mp h1
  exact ⟨key _ hg1, key _ hA4, key _ hw, key _ hg2, key _ hg3, key _ hqs⟩

/-- **The paper's `S*_slit(x, Delta; u_0)`** (`eq:K15`): `sup_{u >= 0} (psi*_slit(u; v(x)) - f_x(u + u_0))`,
with `psi*_slit` the infimum over all admissible radii and the maximum over all `theta`. -/
noncomputable def p4SlitSstar (bt Δ u₀ x : ℝ) : ℝ :=
  ⨆ u : {u : ℝ // 0 ≤ u}, (p4PsiStar (p4Slit (slitV bt x)) Δ u - slitFx Δ x (u + u₀))

lemma slitFx_nonneg {Δ x u : ℝ} (hu : 0 ≤ u) : 0 ≤ slitFx Δ x u := by
  have := slitFx_mono (Δ := Δ) (x := x) hu
  have h0 : slitFx Δ x 0 = 0 := by simp [slitFx]
  linarith

lemma p4SlitSstar_bddAbove (hk : K1PosHyp) {bt Δ u₀ x : ℝ} (hbt : 0 < bt) (hx : bt < x)
    (hΔ : 0 ≤ Δ) (hu₀ : 0 ≤ u₀) :
    BddAbove (Set.range fun u : {u : ℝ // 0 ≤ u} =>
      p4PsiStar (p4Slit (slitV bt x)) Δ u - slitFx Δ x (u + u₀)) := by
  have hw1 := p4Slit_norm_w_lt_one hk hbt hx
  have hw0 := p4Slit_w_ne_zero hbt hx
  refine ⟨Δ * p4CircMax (p4Slit (slitV bt x)) 1, ?_⟩
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  have h1 := p4PsiStar_le (p4Slit (slitV bt x)) hw0 hΔ hu one_pos (by simpa using hw1)
  have h2 := slitFx_nonneg (Δ := Δ) (x := x) (add_nonneg hu hu₀)
  simp only [Real.log_one, mul_zero, zero_add] at h1
  show _ ≤ _
  linarith

/-- **`S*_slit` is a witness** (the Cauchy bound of the proof of `eq:K15`): for `x > bt`,
`|m_n(-i v(x))| <= exp(a (S*_slit(x) + f_x(u_0 + n/a)))`. -/
theorem norm_multCoeff_slit_le_Sstar (hk : K1PosHyp) {bt a Δ u₀ x : ℝ} (hbt : 0 < bt) (ha : 0 < a)
    (hΔ : 0 ≤ Δ) (hu₀ : 0 ≤ u₀) (hx : bt < x) (n : ℕ) :
    ‖multCoeff (a * Δ) (p4Slit (slitV bt x)).P n‖ ≤
      Real.exp (a * (p4SlitSstar bt Δ u₀ x + slitFx Δ x (u₀ + (n : ℝ) / a))) := by
  have hw0 := p4Slit_w_ne_zero hbt hx
  refine (norm_multCoeff_le_exp_psiStar _ hw0 ha hΔ n).trans (Real.exp_le_exp.mpr ?_)
  have hn : (0 : ℝ) ≤ (n : ℝ) / a := by positivity
  have hle := le_ciSup (p4SlitSstar_bddAbove hk hbt hx hΔ hu₀) (⟨(n : ℝ) / a, hn⟩ : {u : ℝ // 0 ≤ u})
  have : p4PsiStar (p4Slit (slitV bt x)) Δ ((n : ℝ) / a) - slitFx Δ x ((n : ℝ) / a + u₀) ≤
      p4SlitSstar bt Δ u₀ x := hle
  rw [add_comm u₀]
  nlinarith

/-! #### Measurability of `S*_slit` -/

lemma continuous_slitFx_u (Δ x u₀ : ℝ) : Continuous (fun u : ℝ => slitFx Δ x (u + u₀)) := by
  unfold slitFx
  fun_prop

lemma continuous_slitFx_x (Δ u : ℝ) : Continuous (fun x : ℝ => slitFx Δ x u) := by
  unfold slitFx
  fun_prop

/-- The supremum over `u >= 0` equals the supremum over `u = |q|`, `q : ℚ` (continuity of the concave
function `psi*` on `u > 0`). -/
lemma p4SlitSstar_eq_rat (hk : K1PosHyp) {bt Δ u₀ x : ℝ} (hbt : 0 < bt) (hx : bt < x)
    (hΔ : 0 ≤ Δ) (hu₀ : 0 ≤ u₀) :
    p4SlitSstar bt Δ u₀ x =
      ⨆ q : ℚ, (p4PsiStar (p4Slit (slitV bt x)) Δ |(q : ℝ)| - slitFx Δ x (|(q : ℝ)| + u₀)) := by
  have hw0 := p4Slit_w_ne_zero hbt hx
  set S := p4Slit (slitV bt x) with hS
  set φ : ℝ → ℝ := fun u => p4PsiStar S Δ u - slitFx Δ x (u + u₀) with hφ
  have hbdd := p4SlitSstar_bddAbove hk hbt hx hΔ hu₀
  have hbdd_q : BddAbove (Set.range fun q : ℚ => φ |(q : ℝ)|) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, by rintro _ ⟨q, rfl⟩; exact hM ⟨⟨|(q : ℝ)|, abs_nonneg _⟩, rfl⟩⟩
  have hcont : ContinuousOn φ (Ioi 0) := by
    have h1 : ConcaveOn ℝ (Ioi (0 : ℝ)) (p4PsiStar S Δ) :=
      (p4PsiStar_concaveOn S hw0 hΔ).subset Ioi_subset_Ici_self (convex_Ioi 0)
    exact (h1.continuousOn isOpen_Ioi).sub (continuous_slitFx_u Δ x u₀).continuousOn
  unfold p4SlitSstar
  apply le_antisymm
  · refine ciSup_le fun ⟨u, hu⟩ => ?_
    by_contra hcon
    rw [not_le] at hcon
    set T := ⨆ q : ℚ, φ |(q : ℝ)| with hT
    have hcon' : T < φ u := hcon
    rcases eq_or_lt_of_le hu with hu0 | hupos
    · have : φ u ≤ T := by
        have := le_ciSup hbdd_q (0 : ℚ)
        simpa [← hu0] using this
      linarith
    · have hopen : IsOpen (Ioi (0 : ℝ) ∩ φ ⁻¹' Ioi T) :=
        hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
      have hne : (Ioi (0 : ℝ) ∩ φ ⁻¹' Ioi T).Nonempty := ⟨u, hupos, hcon'⟩
      obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hopen hne
      have hq0 : (0 : ℝ) < q := hq.1
      have : φ |(q : ℝ)| ≤ T := le_ciSup hbdd_q q
      rw [abs_of_pos hq0] at this
      exact absurd hq.2 (not_lt.mpr this)
  · exact ciSup_le fun q => le_ciSup hbdd ⟨|(q : ℝ)|, abs_nonneg _⟩

/-- **`S*_slit` is measurable** (truncated by `0` on `x <= bt`, as the witness theorem takes a function on
all of `ℝ`): the paper's measurability remark in `spinnotes:K1`(3). -/
theorem measurable_p4SlitSstar (hk : K1PosHyp) {bt : ℝ} (hbt : 0 < bt) {Δ u₀ : ℝ} (hΔ : 0 ≤ Δ)
    (hu₀ : 0 ≤ u₀) :
    Measurable (fun x : ℝ => if bt < x then p4SlitSstar bt Δ u₀ x else 0) := by
  have hD := p4Slit_family_cont hbt
  have hw0 : ∀ x : Ioi bt, (p4Slit (slitV bt x)).w ≠ 0 := fun x => p4Slit_w_ne_zero hbt x.2
  have hw1 : ∀ x : Ioi bt, ‖(p4Slit (slitV bt x)).w‖ < 1 := fun x => p4Slit_norm_w_lt_one hk hbt x.2
  have hqs : ∀ x : Ioi bt, ‖(p4Slit (slitV bt x)).qs‖ ≤ 1 := fun x => p4Slit_norm_qs_le_one hbt x.2
  have hmeas : Measurable (fun x : Ioi bt => p4SlitSstar bt Δ u₀ x) := by
    have : (fun x : Ioi bt => p4SlitSstar bt Δ u₀ x) = fun x : Ioi bt =>
        ⨆ q : ℚ, (p4PsiStar (p4Slit (slitV bt x)) Δ |(q : ℝ)| -
          slitFx Δ x (|(q : ℝ)| + u₀)) :=
      funext fun x => p4SlitSstar_eq_rat hk hbt x.2 hΔ hu₀
    rw [this]
    refine Measurable.iSup fun q => ?_
    have h1 := p4PsiStar_family_usc hD hw0 hw1 hqs hΔ (abs_nonneg (q : ℝ))
    have h2 : Continuous (fun x : Ioi bt => slitFx Δ x (|(q : ℝ)| + u₀)) :=
      (continuous_slitFx_x Δ _).comp continuous_subtype_val
    have h3 := h1.add h2.neg.upperSemicontinuous
    simpa [sub_eq_add_neg] using h3.measurable
  refine measurable_of_restrict_of_restrict_compl (s := Ioi bt) measurableSet_Ioi ?_ ?_
  · have : (Ioi bt).domRestrict (fun x : ℝ => if bt < x then p4SlitSstar bt Δ u₀ x else 0) =
        fun x : Ioi bt => p4SlitSstar bt Δ u₀ x := by
      funext x
      have hx : bt < (x : ℝ) := x.2
      simp [Set.domRestrict, hx]
    rw [this]; exact hmeas
  · have : (Ioi bt)ᶜ.domRestrict (fun x : ℝ => if bt < x then p4SlitSstar bt Δ u₀ x else 0) =
        fun _ => (0 : ℝ) := by
      funext x
      have : ¬ bt < (x : ℝ) := x.2
      simp [Set.domRestrict, this]
    rw [this]; exact measurable_const

/-! #### `eq:K15` with the literal `S*_slit` -/

/-- **`eq:K15` (`spinnotes:K1`(3)) with the paper's `S*_slit`, literally** (an infimum over all admissible
radii and a supremum over all `u >= 0`; `a²` in place of the paper's `a³`, see
`spinZ_eqK15_literal_a3`).  For `bt_lo > 0` there is `C > 0` such that for all `bt >= bt_lo`, `a >= 100`,
`N, μ, j, k` with `6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`, `Δ = j/(2a) ≤ 1` and `Φ ∈ SpinTestClass a`:
the weighted slit integrand is integrable on `(bt, ∞)` and its integral is at most
`C (1 + √(k/a)) a² M[Φ]`, where the weight is `exp(-a S*_slit(x, Δ; k/a))`. -/
theorem spinZ_eqK15_literal (hk : K1PosHyp) {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt a : ℝ}, bt_lo ≤ bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let f : ℝ → ℝ := fun x =>
        ‖p4SlitSlice bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
          Real.exp (-a * p4SlitSstar bt Δ ((k : ℝ) / a) x)
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC, hW⟩ := spinZ_eqK15_witness hk hlo
  refine ⟨C, hC, fun {bt a} hbt ha {N μ j k} hN hN1 hμ hNμ hΔ {Φ} hΦ => ?_⟩
  intro Δ f
  have hbt0 : 0 < bt := lt_of_lt_of_le hlo hbt
  have ha0 : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hu0 : 0 ≤ (k : ℝ) / a := by positivity
  have hmeas := measurable_p4SlitSstar hk hbt0 hΔ0 hu0
  have hcoef : ∀ x : ℝ, bt < x → ∀ n : ℕ,
      ‖multCoeff (a * ((j : ℝ) / (2 * a))) (p4Slit (slitV bt x)).P n‖ ≤
        Real.exp (a * ((fun x : ℝ => if bt < x then p4SlitSstar bt Δ ((k : ℝ) / a) x else 0) x +
          slitFx ((j : ℝ) / (2 * a)) x ((k : ℝ) / a + (n : ℝ) / a))) := by
    intro x hx n
    have h1 := norm_multCoeff_slit_le_Sstar hk hbt0 ha0 hΔ0 hu0 hx n
    have h2 : (fun x : ℝ => if bt < x then p4SlitSstar bt Δ ((k : ℝ) / a) x else 0) x =
        p4SlitSstar bt Δ ((k : ℝ) / a) x := by simp [hx]
    rw [h2]
    exact h1
  have hres := hW hbt ha hN hN1 hμ hNμ hΔ hΦ hmeas hcoef
  have hfeq : ∀ x ∈ Ioi bt, f x = ‖p4SlitSlice bt a Φ N μ j k x‖ *
      (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
      Real.exp (-a * (fun x : ℝ => if bt < x then p4SlitSstar bt Δ ((k : ℝ) / a) x else 0) x) := by
    intro x hx
    have hx' : bt < x := hx
    simp only [f, hx', ite_true]
  obtain ⟨hint, hle⟩ := hres
  refine ⟨hint.congr_fun (fun x hx => (hfeq x hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hfeq]
  exact hle

/-- **`eq:K15` exactly as displayed** (`spinnotes:K1`(3)): the same with the paper's `a³`. -/
theorem spinZ_eqK15_literal_a3 (hk : K1PosHyp) {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt a : ℝ}, bt_lo ≤ bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let f : ℝ → ℝ := fun x =>
        ‖p4SlitSlice bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
          Real.exp (-a * p4SlitSstar bt Δ ((k : ℝ) / a) x)
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 3 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC, h⟩ := spinZ_eqK15_literal hk hlo
  refine ⟨C, hC, fun {bt a} hbt ha {N μ j k} hN hN1 hμ hNμ hΔ {Φ} hΦ => ?_⟩
  obtain ⟨hint, hle⟩ := h hbt ha hN hN1 hμ hNμ hΔ hΦ
  refine ⟨hint, hle.trans ?_⟩
  have ha23 : a ^ 2 ≤ a ^ 3 := by nlinarith
  have hM_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have hs : 0 ≤ 1 + Real.sqrt ((k : ℝ) / a) := by positivity
  gcongr

/-- **`S*_slit` is the optimal Cauchy witness** (the paper's remark after the proof of `eq:K15`): any
`IsP4SlitCauchyWitness` `S` dominates `S*_slit - Δ Re h_4`. -/
theorem p4SlitSstar_le_of_cauchyWitness {bt Δ u₀ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ)
    {S : ℝ → ℝ} (hS : IsP4SlitCauchyWitness bt Δ u₀ S) {x : ℝ} (hx : bt < x) :
    p4SlitSstar bt Δ u₀ x ≤ S (slitV bt x) + ((Δ : ℂ) * (p4Slit (slitV bt x)).h).re := by
  have hw0 := p4Slit_w_ne_zero hbt hx
  have hv := slitV_mem_Ioo hbt hx
  have hxv : slitX (aOfBt bt) (slitV bt x) = x := slitX_slitV hbt hx
  have : Nonempty {u : ℝ // 0 ≤ u} := ⟨⟨0, le_rfl⟩⟩
  refine ciSup_le fun ⟨u, hu⟩ => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨ρ, hρ, hρw, hbd⟩ := hS (slitV bt x) hv u hu ε hε
  have hM : ∀ θ : ℝ, -u * Real.log ρ + Δ * p4Circ (p4Slit (slitV bt x)) ρ θ -
      slitFx Δ x (u₀ + u) - ((Δ : ℂ) * (p4Slit (slitV bt x)).h).re ≤ S (slitV bt x) + ε := by
    intro θ
    have h1 := hbd θ
    rw [hxv, Complex.sub_re, Complex.re_ofReal_mul] at h1
    simp only [p4Circ, Complex.re_ofReal_mul] at *
    linarith
  have hmax : -u * Real.log ρ + Δ * p4CircMax (p4Slit (slitV bt x)) ρ -
      slitFx Δ x (u₀ + u) - ((Δ : ℂ) * (p4Slit (slitV bt x)).h).re ≤ S (slitV bt x) + ε := by
    have hρ0 := hρ
    have hbdd := p4Circ_bddAbove (p4Slit (slitV bt x)) hρ0 hρw
    have : Δ * p4CircMax (p4Slit (slitV bt x)) ρ ≤
        S (slitV bt x) + ε + slitFx Δ x (u₀ + u) + ((Δ : ℂ) * (p4Slit (slitV bt x)).h).re
          + u * Real.log ρ := by
      rcases eq_or_lt_of_le hΔ with h0 | hpos
      · rw [← h0]; have := hM 0; rw [← h0] at this; linarith
      · have : p4CircMax (p4Slit (slitV bt x)) ρ ≤
            (S (slitV bt x) + ε + slitFx Δ x (u₀ + u) + ((Δ : ℂ) * (p4Slit (slitV bt x)).h).re
              + u * Real.log ρ) / Δ := by
          refine ciSup_le fun θ => ?_
          rw [le_div_iff₀ hpos]
          have := hM θ
          linarith
        rw [le_div_iff₀ hpos] at this
        linarith
    linarith
  have h2 := p4PsiStar_le (p4Slit (slitV bt x)) hw0 hΔ hu hρ hρw
  show p4PsiStar (p4Slit (slitV bt x)) Δ u - slitFx Δ x (u + u₀) ≤
    S (slitV bt x) + ((Δ : ℂ) * (p4Slit (slitV bt x)).h).re + ε
  rw [add_comm u u₀]
  linarith

end Slit

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_multCoeff_le_exp_psiStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_multCoeff_le_exp_psiStar

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p4PsiStar_eq_inf_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.p4PsiStar_eq_inf_t

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.norm_multCoeff_slit_le_Sstar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.norm_multCoeff_slit_le_Sstar

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.measurable_p4SlitSstar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.measurable_p4SlitSstar

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_literal

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_literal_a3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_literal_a3

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p4SlitSstar_le_of_cauchyWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.p4SlitSstar_le_of_cauchyWitness

end FormalResearch.ModularBootstrap.Spin.SpinZ
