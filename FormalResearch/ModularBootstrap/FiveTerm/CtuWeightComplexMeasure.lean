module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexShift
public import FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure

/-!
# `ctu:weight` (Lemma ctu.3), locally holomorphic clause, for a finite signed measure

`ctu_weight_signed_complex`: for `λ = μp - μn` carried by `[0, R]`, every compact `K ⊂ {Re b > 0}`, there are
`c₀, C` with `‖V(c b²/3) / ((2b)^{w-1} as(c L(b))) - (A(b) + B(b)/c)‖ ≤ C / c²` for `c ≥ c₀`, `b ∈ K`, where
`V`, `A`, `B` are the complex-`b` versions of `CtuWeightMeasure` (`B` built from the complex derivatives of `A`).
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.Bessel FormalResearch.ModularBootstrap.WeightAxioms
  FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.GeneralWeight
  FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
  FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexShift

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure

/-- `∫ f dλ` for `ℂ`-valued `f` and the signed measure `λ = μp - μn`. -/
noncomputable def sIntC (μp μn : Measure ℝ) (f : ℝ → ℂ) : ℂ :=
  (∫ r, f r ∂μp) - ∫ r, f r ∂μn

/-- The complex amplitude `A(b) = ∫ e^{-4π r b} dλ(r)`. -/
noncomputable def ampAC (μp μn : Measure ℝ) (b : ℂ) : ℂ :=
  sIntC μp μn fun r => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b))

/-- The complex Cardy weight `V(t) = ∫ K^{(w)}_{a-r}(t) dλ(r)`, `t : ℂ`. -/
noncomputable def cardyVSC (w : ℕ) (μp μn : Measure ℝ) (a : ℝ) (t : ℂ) : ℂ :=
  sIntC μp μn fun r => kernelKC w ((a - r : ℝ) : ℂ) t

/-- The paper's `B(b)` of `ctu:Bx`, `p = w - 1`, `L(b) = 2π b/3`, with complex derivatives of `A`. -/
noncomputable def ctuBSC (w : ℕ) (μp μn : Measure ℝ) (b : ℂ) : ℂ :=
  -(6 * (((w - 1 : ℕ) : ℝ) : ℂ) + 3) / (4 * (π : ℂ)) * deriv (ampAC μp μn) b -
    18 * (2 * (π : ℂ) * b / 3) / (16 * (π : ℂ) ^ 2) * deriv (deriv (ampAC μp μn)) b -
    (4 * (((w - 1 : ℕ) : ℝ) : ℂ) ^ 2 - 1) / (8 * (2 * (π : ℂ) * b / 3)) * ampAC μp μn b

lemma besselAsC_ne_zero {z : ℂ} (hz : 0 < z.re) : besselAsC z ≠ 0 := by
  rw [besselAsC_eq hz]
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  intro h
  have := norm_besselOneTerm hz0
  rw [h, norm_zero] at this
  have : 0 < Real.exp z.re / (√(2 * π) * ‖z‖ ^ (1 / 2 : ℝ)) := by
    have : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    positivity
  linarith

section Basic

variable {μp μn : Measure ℝ} {R : ℝ}

lemma integrable_of_contC {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ᵐ r ∂μ, r ∈ Icc 0 R)
    {f : ℝ → ℂ} (hf : Continuous f) : Integrable f μ := by
  have : μ.restrict (Icc 0 R) = μ := Measure.restrict_eq_self_of_ae_mem h
  rw [← this]
  exact hf.integrableOn_Icc

lemma norm_sIntC_le [IsFiniteMeasure μp] [IsFiniteMeasure μn] (h : Supp R μp μn) {f : ℝ → ℂ} {ε : ℝ}
    (hf : ∀ r ∈ Icc 0 R, ‖f r‖ ≤ ε) :
    ‖sIntC μp μn f‖ ≤ ε * (μp.real univ + μn.real univ) := by
  have h1 : ‖∫ r, f r ∂μp‖ ≤ ε * μp.real univ :=
    norm_integral_le_of_norm_le_const (by filter_upwards [h.p] with r hr using hf r hr)
  have h2 : ‖∫ r, f r ∂μn‖ ≤ ε * μn.real univ :=
    norm_integral_le_of_norm_le_const (by filter_upwards [h.n] with r hr using hf r hr)
  unfold sIntC
  calc ‖(∫ r, f r ∂μp) - ∫ r, f r ∂μn‖ ≤ ‖∫ r, f r ∂μp‖ + ‖∫ r, f r ∂μn‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

variable [IsFiniteMeasure μp] [IsFiniteMeasure μn]

lemma sIntC_sub (h : Supp R μp μn) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    sIntC μp μn (fun r => f r - g r) = sIntC μp μn f - sIntC μp μn g := by
  unfold sIntC
  rw [integral_sub (integrable_of_contC h.p hf) (integrable_of_contC h.p hg),
    integral_sub (integrable_of_contC h.n hf) (integrable_of_contC h.n hg)]
  ring

lemma sIntC_add (h : Supp R μp μn) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    sIntC μp μn (fun r => f r + g r) = sIntC μp μn f + sIntC μp μn g := by
  unfold sIntC
  rw [integral_add (integrable_of_contC h.p hf) (integrable_of_contC h.p hg),
    integral_add (integrable_of_contC h.n hf) (integrable_of_contC h.n hg)]
  ring

omit [IsFiniteMeasure μp] [IsFiniteMeasure μn] in
lemma sIntC_const_mul (a : ℂ) (f : ℝ → ℂ) :
    sIntC μp μn (fun r => a * f r) = a * sIntC μp μn f := by
  unfold sIntC
  rw [integral_const_mul, integral_const_mul]; ring

omit [IsFiniteMeasure μp] [IsFiniteMeasure μn] in
lemma sIntC_div_const (f : ℝ → ℂ) (a : ℂ) :
    sIntC μp μn (fun r => f r / a) = sIntC μp μn f / a := by
  unfold sIntC
  rw [integral_div, integral_div]; ring

/-- The complex derivative of `b ↦ ∫ (-4π r)^k e^{-4π r b} dμ(r)`. -/
lemma hasDerivAt_intC_exp {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ᵐ r ∂μ, r ∈ Icc 0 R) (k : ℕ)
    (b₀ : ℂ) :
    HasDerivAt (fun b : ℂ => ∫ r, ((-4 * π * r : ℝ) : ℂ) ^ k * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) ∂μ)
      (∫ r, ((-4 * π * r : ℝ) : ℂ) ^ (k + 1) * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b₀)) ∂μ) b₀ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun b r => ((-4 * π * r : ℝ) : ℂ) ^ k * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)))
    (F' := fun b r => ((-4 * π * r : ℝ) : ℂ) ^ (k + 1) * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)))
    (Metric.ball_mem_nhds b₀ zero_lt_one) ?_ ?_ ?_
    (bound := fun _ => (4 * π * |R|) ^ (k + 1) * Real.exp (4 * π * |R| * (‖b₀‖ + 1))) ?_
    (integrable_const _) ?_).2
  · exact Filter.Eventually.of_forall fun x => by fun_prop
  · exact integrable_of_contC h (by fun_prop)
  · exact (by fun_prop : Continuous fun r : ℝ => ((-4 * π * r : ℝ) : ℂ) ^ (k + 1) *
      Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b₀))).aestronglyMeasurable
  · filter_upwards [h] with r hr b hb
    obtain ⟨hr0, hrR⟩ := hr
    have hR0 : 0 ≤ R := hr0.trans hrR
    have hba : ‖b‖ ≤ ‖b₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' b b₀
      rw [Metric.mem_ball, dist_eq_norm] at hb
      linarith [norm_sub_rev b b₀, norm_le_insert' b b₀]
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp]
    have h1 : ‖-4 * π * r‖ ≤ 4 * π * |R| := by
      rw [Real.norm_eq_abs, show -4 * π * r = -(4 * π * r) by ring, abs_neg,
        abs_of_nonneg (by positivity), abs_of_nonneg hR0]
      exact mul_le_mul_of_nonneg_left hrR (by positivity)
    have h2 : Real.exp (-(4 * (π : ℂ) * (r : ℂ) * b)).re ≤ Real.exp (4 * π * |R| * (‖b₀‖ + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have hq4 : (4 * (π : ℂ) * (r : ℂ) * b) = ((4 * π * r : ℝ) : ℂ) * b := by push_cast; ring
      rw [Complex.neg_re, hq4, Complex.re_ofReal_mul]
      have hre : -b.re ≤ ‖b‖ := by linarith [Complex.abs_re_le_norm b, neg_abs_le b.re]
      have : 0 ≤ 4 * π * r := by positivity
      calc -(4 * π * r * b.re) = 4 * π * r * (-b.re) := by ring
        _ ≤ 4 * π * r * (‖b₀‖ + 1) := by gcongr; linarith
        _ ≤ 4 * π * |R| * (‖b₀‖ + 1) := by
          rw [abs_of_nonneg hR0]
          have : r * (‖b₀‖ + 1) ≤ R * (‖b₀‖ + 1) := by gcongr
          nlinarith [Real.pi_pos]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _) h2 (Real.exp_pos _).le (by positivity)
  · refine Filter.Eventually.of_forall fun r b _ => ?_
    have h1 : HasDerivAt (fun t : ℂ => -(4 * (π : ℂ) * (r : ℂ) * t)) (-(4 * (π : ℂ) * (r : ℂ))) b := by
      exact ((hasDerivAt_id b).const_mul (4 * (π : ℂ) * (r : ℂ))).fun_neg.congr_deriv (by simp)
    have := (h1.cexp).const_mul (((-4 * π * r : ℝ) : ℂ) ^ k)
    convert this using 1
    push_cast; ring

lemma hasDerivAt_sIntC_exp (h : Supp R μp μn) (k : ℕ) (b₀ : ℂ) :
    HasDerivAt (fun b : ℂ => sIntC μp μn fun r => ((-4 * π * r : ℝ) : ℂ) ^ k *
        Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)))
      (sIntC μp μn fun r => ((-4 * π * r : ℝ) : ℂ) ^ (k + 1) *
        Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b₀))) b₀ :=
  (hasDerivAt_intC_exp h.p k b₀).sub (hasDerivAt_intC_exp h.n k b₀)

lemma deriv_ampAC (h : Supp R μp μn) :
    deriv (ampAC μp μn) = fun b => sIntC μp μn fun r => ((-4 * π * r : ℝ) : ℂ) *
      Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) := by
  funext b
  have := hasDerivAt_sIntC_exp h 0 b
  simp only [pow_zero, one_mul, zero_add, pow_one] at this
  exact this.deriv

lemma deriv_deriv_ampAC (h : Supp R μp μn) (b : ℂ) :
    deriv (deriv (ampAC μp μn)) b = sIntC μp μn fun r => ((-4 * π * r : ℝ) : ℂ) ^ 2 *
      Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) := by
  rw [deriv_ampAC h]
  have := hasDerivAt_sIntC_exp h 1 b
  simp only [pow_one] at this
  exact this.deriv

/-- `ctu:Bx` in integral form for complex `b`: `B(b) = ∫ e^{-4π r b} β(r, b) dλ(r)`. -/
lemma ctuBSC_eq_sIntC (h : Supp R μp μn) (w : ℕ) (hw : 1 ≤ w) {b : ℂ} (hb : b ≠ 0) :
    ctuBSC w μp μn b = sIntC μp μn fun r => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) * betaC w r b := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hw' : ((w : ℝ) : ℂ) = (((w - 1 : ℕ) : ℝ) : ℂ) + 1 := by
    rw [Nat.cast_sub hw]; push_cast; ring
  unfold ctuBSC
  rw [deriv_deriv_ampAC h, congrFun (deriv_ampAC h) b]
  set c1 : ℂ := -(6 * (((w - 1 : ℕ) : ℝ) : ℂ) + 3) / (4 * (π : ℂ))
  set c2 : ℂ := -(18 * (2 * (π : ℂ) * b / 3) / (16 * (π : ℂ) ^ 2))
  set c3 : ℂ := -((4 * (((w - 1 : ℕ) : ℝ) : ℂ) ^ 2 - 1) / (8 * (2 * (π : ℂ) * b / 3)))
  have e : -(6 * (((w - 1 : ℕ) : ℝ) : ℂ) + 3) / (4 * (π : ℂ)) *
        (sIntC μp μn fun r => ((-4 * π * r : ℝ) : ℂ) * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b))) -
      18 * (2 * (π : ℂ) * b / 3) / (16 * (π : ℂ) ^ 2) *
        (sIntC μp μn fun r => ((-4 * π * r : ℝ) : ℂ) ^ 2 * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b))) -
      (4 * (((w - 1 : ℕ) : ℝ) : ℂ) ^ 2 - 1) / (8 * (2 * (π : ℂ) * b / 3)) * ampAC μp μn b =
      c1 * (sIntC μp μn fun r => ((-4 * π * r : ℝ) : ℂ) * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b))) +
        c2 * (sIntC μp μn fun r => ((-4 * π * r : ℝ) : ℂ) ^ 2 * Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b))) +
        c3 * ampAC μp μn b := by
    simp only [c1, c2, c3]; ring
  rw [e]
  unfold ampAC
  rw [← sIntC_const_mul, ← sIntC_const_mul, ← sIntC_const_mul,
    ← sIntC_add h (by fun_prop) (by fun_prop), ← sIntC_add h (by fun_prop) (by fun_prop)]
  congr 1
  funext r
  simp only [c1, c2, c3, betaC]
  have hw'' : ((6 * (w : ℝ) - 3) * r : ℝ) = ((6 * (((w - 1 : ℕ) : ℝ)) + 3) * r : ℝ) := by
    have : (w : ℝ) = (((w - 1 : ℕ) : ℝ)) + 1 := by rw [Nat.cast_sub hw]; push_cast; ring
    rw [this]; ring
  rw [hw'']
  push_cast
  field_simp
  ring

/-- **`ctu:weight` (Lemma ctu.3), locally holomorphic clause** for a finite signed measure `λ = μp - μn`
on `[0, R]`: on every compact `K ⊂ {Re b > 0}`,
`‖V(c b²/3) / ((2b)^{w-1} as(c L(b))) - (A(b) + B(b)/c)‖ ≤ C/c²` for `c ≥ c₀`, `b ∈ K`. -/
theorem ctu_weight_signed_complex (w : ℕ) (hw : 1 ≤ w) (hR : 0 ≤ R) (h : Supp R μp μn)
    {K : Set ℂ} (hK : IsCompact K) (hKre : ∀ b ∈ K, 0 < b.re) :
    ∃ c₀ C : ℝ, max 1 (24 * R) ≤ c₀ ∧ 0 ≤ C ∧ ∀ {c : ℝ} {b : ℂ}, c₀ ≤ c → b ∈ K →
      ‖cardyVSC w μp μn (c / 12) ((c : ℂ) * b ^ 2 / 3) /
          ((2 * b) ^ (w - 1) * besselAsC ((c : ℂ) * (2 * (π : ℂ) * b / 3))) -
        (ampAC μp μn b + ctuBSC w μp μn b / (c : ℂ))‖ ≤ C / c ^ 2 := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨max 1 (24 * R), 0, le_rfl, le_rfl, fun {c b} _ hb => by simp [hKe] at hb⟩
  obtain ⟨b₀, hb₀, hmin⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  obtain ⟨b₁, hb₁, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hm : 0 < b₀.re := hKre b₀ hb₀
  obtain ⟨c₀, D, hc₀, hD, hh⟩ := kernelKC_shift_expansion w hw hR hm (norm_nonneg b₁)
  have hMM : 0 ≤ μp.real univ + μn.real univ := by positivity
  refine ⟨c₀, D * (μp.real univ + μn.real univ), hc₀, by positivity, fun {c b} hc hbK => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans (hc₀.trans hc)
  have hc0 : 0 < c := by linarith
  have hbre : b₀.re ≤ b.re := hmin hbK
  have hbM : ‖b‖ ≤ ‖b₁‖ := hmax hbK
  have hbre0 : 0 < b.re := hKre b hbK
  have hb0 : b ≠ 0 := fun h0 => by rw [h0] at hbre0; simp at hbre0
  have hz : 0 < ((c : ℂ) * (2 * (π : ℂ) * b / 3)).re := by
    have : (c : ℂ) * (2 * (π : ℂ) * b / 3) = ((c * (2 * π / 3) : ℝ) : ℂ) * b := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]; exact mul_pos (by positivity) hbre0
  have hden : (2 * b) ^ (w - 1) * besselAsC ((c : ℂ) * (2 * (π : ℂ) * b / 3)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hb0)) (besselAsC_ne_zero hz)
  set den := (2 * b) ^ (w - 1) * besselAsC ((c : ℂ) * (2 * (π : ℂ) * b / 3)) with hden_def
  let F : ℝ → ℂ := fun r => kernelKC w ((c / 12 - r : ℝ) : ℂ) ((c : ℂ) * b ^ 2 / 3) / den
  let G : ℝ → ℂ := fun r => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) * (1 + betaC w r b / (c : ℂ))
  have hFc : Continuous F := by
    refine Continuous.div_const ?_ _
    exact (kernelKC_entire_alpha w _).continuous.comp (by fun_prop)
  have hq : Continuous fun r : ℝ => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) := by fun_prop
  have hqb : Continuous fun r : ℝ => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) * betaC w r b := by
    unfold betaC; fun_prop
  have hGeq : G = fun r : ℝ => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) +
      (Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b)) * betaC w r b) / (c : ℂ) := by
    funext r; simp only [G]; ring
  have hGc : Continuous G := by
    rw [hGeq]; exact hq.add (hqb.div_const _)
  have e1 : cardyVSC w μp μn (c / 12) ((c : ℂ) * b ^ 2 / 3) / den = sIntC μp μn F := by
    unfold cardyVSC; rw [← sIntC_div_const]
  have e2 : ampAC μp μn b + ctuBSC w μp μn b / (c : ℂ) = sIntC μp μn G := by
    rw [hGeq, sIntC_add h hq (hqb.div_const _), sIntC_div_const, ← ctuBSC_eq_sIntC h w hw hb0]
    rfl
  rw [e1, e2, ← sIntC_sub h hFc hGc]
  refine (norm_sIntC_le h (ε := D / c ^ 2) fun r hr => ?_).trans ?_
  · exact hh hc hbre hbM hr.1 hr.2
  · rw [div_mul_eq_mul_div, mul_comm D]

end Basic

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure.ctu_weight_signed_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctu_weight_signed_complex

end FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure
