module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuWeightShift

/-!
# `ctu:weight` (Lemma ctu.3) for a finite signed measure `λ = μ⁺ - μ⁻` on `[0, R]`

A finite signed measure `λ` on `[0, R]` is represented by its Jordan pair of finite measures
`μp = λ⁺`, `μn = λ⁻` (both carried by `[0, R]`); `∫ f dλ := ∫ f dμp - ∫ f dμn` (`sInt`).
With `V(t) = ∫ K^{(w)}_{a-r}(t) dλ(r)`, `A(x) = ∫ e^{-4π r x} dλ(r)` and the paper's `B` of `ctu:Bx`
(built from `A'`, `A''`), `ctu_weight_signed` is the absolute expansion `ctu:V-exp-A` on real `x ≥ x₀`
with error `O(c⁻² x⁻²)`; the per-shift step is `CtuWeightShift.kernelK_shift_expansion_decay`.
-/

@[expose] public section

open Real MeasureTheory Set
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.Bessel FormalResearch.ModularBootstrap.FiveTerm

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure

/-- `∫ f dλ` for the signed measure `λ = μp - μn`. -/
noncomputable def sInt (μp μn : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ r, f r ∂μp) - ∫ r, f r ∂μn

/-- `μp, μn` are carried by `[0, R]`. -/
structure Supp (R : ℝ) (μp μn : Measure ℝ) : Prop where
  p : ∀ᵐ r ∂μp, r ∈ Icc 0 R
  n : ∀ᵐ r ∂μn, r ∈ Icc 0 R

/-- The amplitude `A(x) = ∫ e^{-4π r x} dλ(r)`. -/
noncomputable def ampA (μp μn : Measure ℝ) (x : ℝ) : ℝ :=
  sInt μp μn fun r => Real.exp (-4 * π * r * x)

/-- The Cardy weight `V(t) = ∫ K^{(w)}_{a-r}(t) dλ(r)`. -/
noncomputable def cardyVS (w : ℕ) (μp μn : Measure ℝ) (a t : ℝ) : ℝ :=
  sInt μp μn fun r => kernelK w (a - r) t

/-- The paper's first-order coefficient `B(x)` of `ctu:Bx`, `p = w - 1`, `L(x) = 2π x / 3`. -/
noncomputable def ctuBS (w : ℕ) (μp μn : Measure ℝ) (x : ℝ) : ℝ :=
  -(6 * ((w - 1 : ℕ) : ℝ) + 3) / (4 * π) * deriv (ampA μp μn) x -
    18 * (2 * π * x / 3) / (16 * π ^ 2) * deriv (deriv (ampA μp μn)) x -
    (4 * ((w - 1 : ℕ) : ℝ) ^ 2 - 1) / (8 * (2 * π * x / 3)) * ampA μp μn x

lemma continuous_kernelK_alpha (w : ℕ) (t : ℝ) : Continuous (fun α : ℝ => kernelK w α t) := by
  unfold kernelK
  refine continuous_const.mul ?_
  refine continuous_iff_continuousAt.mpr fun α₀ => ?_
  let R : ℝ := |α₀| + 1
  let M : ℕ → ℝ := fun k => (4 * π ^ 2 * |t| * R) ^ k / (k.factorial : ℝ)
  have hM : Summable M := Real.summable_pow_div_factorial _
  have hcont_unif : ContinuousOn (fun α => ∑' k : ℕ, kernelKTerm w α t k) (Icc (-R) R) := by
    refine continuousOn_tsum (fun k => (by unfold kernelKTerm; fun_prop :
        Continuous (fun α => kernelKTerm w α t k)).continuousOn) hM ?_
    intro k α hα
    unfold kernelKTerm
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hfac2_pos : (0 : ℝ) < ((k + w - 1).factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (mul_pos hfac_pos hfac2_pos)]
    have hfac : (1 : ℝ) ≤ ((k + w - 1).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
    have h1 : |4 * π ^ 2 * α * t| ≤ 4 * π ^ 2 * |t| * R := by
      rw [show 4 * π ^ 2 * α * t = 4 * π ^ 2 * t * α by ring]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (4 : ℝ)),
        abs_of_pos (sq_pos_of_pos Real.pi_pos)]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hα) (by positivity)
    calc |4 * π ^ 2 * α * t| ^ k / ((k.factorial : ℝ) * ((k + w - 1).factorial : ℝ))
        ≤ (4 * π ^ 2 * |t| * R) ^ k / ((k.factorial : ℝ) * ((k + w - 1).factorial : ℝ)) := by
          gcongr
      _ ≤ (4 * π ^ 2 * |t| * R) ^ k / (k.factorial : ℝ) := by
          refine div_le_div_of_nonneg_left (pow_nonneg (by positivity) k) hfac_pos ?_
          nlinarith
  have hmem : α₀ ∈ Ioo (-R) R := by
    dsimp [R]
    exact ⟨by linarith [neg_abs_le α₀], by linarith [le_abs_self α₀]⟩
  exact hcont_unif.continuousAt (Icc_mem_nhds hmem.1 hmem.2)

section Basic

variable {μp μn : Measure ℝ} {R : ℝ}

lemma integrable_of_cont {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ᵐ r ∂μ, r ∈ Icc 0 R)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  have : μ.restrict (Icc 0 R) = μ := Measure.restrict_eq_self_of_ae_mem h
  rw [← this]
  exact hf.integrableOn_Icc

lemma abs_sInt_le [IsFiniteMeasure μp] [IsFiniteMeasure μn] (h : Supp R μp μn) {f : ℝ → ℝ} {ε : ℝ}
    (hf : ∀ r ∈ Icc 0 R, |f r| ≤ ε) :
    |sInt μp μn f| ≤ ε * (μp.real univ + μn.real univ) := by
  have h1 : ‖∫ r, f r ∂μp‖ ≤ ε * μp.real univ :=
    norm_integral_le_of_norm_le_const (by filter_upwards [h.p] with r hr using hf r hr)
  have h2 : ‖∫ r, f r ∂μn‖ ≤ ε * μn.real univ :=
    norm_integral_le_of_norm_le_const (by filter_upwards [h.n] with r hr using hf r hr)
  rw [Real.norm_eq_abs] at h1 h2
  unfold sInt
  calc |(∫ r, f r ∂μp) - ∫ r, f r ∂μn| ≤ |∫ r, f r ∂μp| + |∫ r, f r ∂μn| := abs_sub _ _
    _ ≤ _ := by linarith

variable [IsFiniteMeasure μp] [IsFiniteMeasure μn]

lemma sInt_sub (h : Supp R μp μn) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    sInt μp μn (fun r => f r - g r) = sInt μp μn f - sInt μp μn g := by
  unfold sInt
  rw [integral_sub (integrable_of_cont h.p hf) (integrable_of_cont h.p hg),
    integral_sub (integrable_of_cont h.n hf) (integrable_of_cont h.n hg)]
  ring

lemma sInt_add (h : Supp R μp μn) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    sInt μp μn (fun r => f r + g r) = sInt μp μn f + sInt μp μn g := by
  unfold sInt
  rw [integral_add (integrable_of_cont h.p hf) (integrable_of_cont h.p hg),
    integral_add (integrable_of_cont h.n hf) (integrable_of_cont h.n hg)]
  ring

omit [IsFiniteMeasure μp] [IsFiniteMeasure μn] in
lemma sInt_const_mul (a : ℝ) (f : ℝ → ℝ) :
    sInt μp μn (fun r => a * f r) = a * sInt μp μn f := by
  unfold sInt
  rw [integral_const_mul, integral_const_mul]; ring

omit [IsFiniteMeasure μp] [IsFiniteMeasure μn] in
lemma sInt_div_const (f : ℝ → ℝ) (a : ℝ) :
    sInt μp μn (fun r => f r / a) = sInt μp μn f / a := by
  unfold sInt
  rw [integral_div, integral_div]; ring

/-- The derivative of `x ↦ ∫ (-4π r)^k e^{-4π r x} dμ(r)` for one finite measure carried by `[0, R]`. -/
lemma hasDerivAt_int_exp {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ᵐ r ∂μ, r ∈ Icc 0 R) (k : ℕ)
    (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ r, (-4 * π * r) ^ k * Real.exp (-4 * π * r * x) ∂μ)
      (∫ r, (-4 * π * r) ^ (k + 1) * Real.exp (-4 * π * r * x₀) ∂μ) x₀ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x r => (-4 * π * r) ^ k * Real.exp (-4 * π * r * x))
    (F' := fun x r => (-4 * π * r) ^ (k + 1) * Real.exp (-4 * π * r * x))
    (Metric.ball_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_
    (bound := fun _ => (4 * π * |R|) ^ (k + 1) * Real.exp (4 * π * |R| * (|x₀| + 1))) ?_
    (integrable_const _) ?_).2
  · exact Filter.Eventually.of_forall fun x => by fun_prop
  · exact integrable_of_cont h (by fun_prop)
  · exact (by fun_prop : Continuous fun r : ℝ => (-4 * π * r) ^ (k + 1) * Real.exp (-4 * π * r * x₀)).aestronglyMeasurable
  · filter_upwards [h] with r hr x hx
    obtain ⟨hr0, hrR⟩ := hr
    have hxa : |x| ≤ |x₀| + 1 := by
      have := abs_sub_abs_le_abs_sub x x₀
      rw [Metric.mem_ball, Real.dist_eq] at hx
      linarith
    have hR0 : 0 ≤ R := hr0.trans hrR
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have h1 : |-4 * π * r| ≤ 4 * π * |R| := by
      rw [show -4 * π * r = -(4 * π * r) by ring, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hR0]
      exact mul_le_mul_of_nonneg_left hrR (by positivity)
    have h2 : Real.exp (-4 * π * r * x) ≤ Real.exp (4 * π * |R| * (|x₀| + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have : -4 * π * r * x ≤ 4 * π * r * |x| := by
        nlinarith [neg_abs_le x, mul_nonneg hr0 Real.pi_pos.le, le_abs_self x]
      calc -4 * π * r * x ≤ 4 * π * r * |x| := this
        _ ≤ 4 * π * |R| * (|x₀| + 1) := by
          rw [abs_of_nonneg hR0]
          have : r * |x| ≤ R * (|x₀| + 1) := mul_le_mul hrR hxa (abs_nonneg _) hR0
          nlinarith [Real.pi_pos]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 _) h2 (Real.exp_pos _).le (by positivity)
  · refine Filter.Eventually.of_forall fun r x _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => -4 * π * r * t) (-4 * π * r) x := by
      simpa using (hasDerivAt_id x).const_mul (-4 * π * r)
    have := (h1.exp).const_mul ((-4 * π * r) ^ k)
    convert this using 1
    ring

lemma hasDerivAt_sInt_exp (h : Supp R μp μn) (k : ℕ) (x₀ : ℝ) :
    HasDerivAt (fun x => sInt μp μn fun r => (-4 * π * r) ^ k * Real.exp (-4 * π * r * x))
      (sInt μp μn fun r => (-4 * π * r) ^ (k + 1) * Real.exp (-4 * π * r * x₀)) x₀ :=
  (hasDerivAt_int_exp h.p k x₀).sub (hasDerivAt_int_exp h.n k x₀)

lemma deriv_ampA (h : Supp R μp μn) :
    deriv (ampA μp μn) = fun x => sInt μp μn fun r => (-4 * π * r) * Real.exp (-4 * π * r * x) := by
  funext x
  have := hasDerivAt_sInt_exp h 0 x
  simp only [pow_zero, one_mul, zero_add, pow_one] at this
  exact this.deriv

lemma deriv_deriv_ampA (h : Supp R μp μn) (x : ℝ) :
    deriv (deriv (ampA μp μn)) x =
      sInt μp μn fun r => (-4 * π * r) ^ 2 * Real.exp (-4 * π * r * x) := by
  rw [deriv_ampA h]
  have := hasDerivAt_sInt_exp h 1 x
  simp only [pow_one] at this
  exact this.deriv


/-- The first-order shift coefficient `β(r, x) = (6w-3) r - 12π r² x - 3(4(w-1)²-1)/(16π x)`
(so that `B(x) = ∫ e^{-4π r x} β(r, x) dλ(r)`). -/
noncomputable def betaS (w : ℕ) (r x : ℝ) : ℝ :=
  (6 * (w : ℝ) - 3) * r - 12 * π * r ^ 2 * x - 3 * (4 * ((w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x)

/-- `ctu:Bx` in integral form: `B(x) = ∫ e^{-4π r x} β(r, x) dλ(r)` (differentiation under the integral). -/
lemma ctuBS_eq_sInt (h : Supp R μp μn) (w : ℕ) (hw : 1 ≤ w) {x : ℝ} (hx : 0 < x) :
    ctuBS w μp μn x = sInt μp μn fun r => Real.exp (-4 * π * r * x) * betaS w r x := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hw' : (w : ℝ) = ((w - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hw]; push_cast; ring
  unfold ctuBS
  rw [deriv_deriv_ampA h, congrFun (deriv_ampA h) x]
  set c1 : ℝ := -(6 * ((w - 1 : ℕ) : ℝ) + 3) / (4 * π)
  set c2 : ℝ := -(18 * (2 * π * x / 3) / (16 * π ^ 2))
  set c3 : ℝ := -((4 * ((w - 1 : ℕ) : ℝ) ^ 2 - 1) / (8 * (2 * π * x / 3)))
  have e : -(6 * ((w - 1 : ℕ) : ℝ) + 3) / (4 * π) * (sInt μp μn fun r => (-4 * π * r) * Real.exp (-4 * π * r * x)) -
      18 * (2 * π * x / 3) / (16 * π ^ 2) * (sInt μp μn fun r => (-4 * π * r) ^ 2 * Real.exp (-4 * π * r * x)) -
      (4 * ((w - 1 : ℕ) : ℝ) ^ 2 - 1) / (8 * (2 * π * x / 3)) * ampA μp μn x =
      c1 * (sInt μp μn fun r => (-4 * π * r) * Real.exp (-4 * π * r * x)) +
        c2 * (sInt μp μn fun r => (-4 * π * r) ^ 2 * Real.exp (-4 * π * r * x)) +
        c3 * ampA μp μn x := by
    simp only [c1, c2, c3]; ring
  rw [e]
  have hc1 : Continuous fun r : ℝ => (-4 * π * r) * Real.exp (-4 * π * r * x) := by fun_prop
  have hc2 : Continuous fun r : ℝ => (-4 * π * r) ^ 2 * Real.exp (-4 * π * r * x) := by fun_prop
  have hc3 : Continuous fun r : ℝ => Real.exp (-4 * π * r * x) := by fun_prop
  unfold ampA
  rw [← sInt_const_mul, ← sInt_const_mul, ← sInt_const_mul,
    ← sInt_add h (by fun_prop) (by fun_prop), ← sInt_add h (by fun_prop) (by fun_prop)]
  congr 1
  funext r
  simp only [c1, c2, c3, betaS]
  rw [hw']
  field_simp
  ring

/-- **`ctu:weight` (Lemma ctu.3), absolute expansion `ctu:V-exp-A`, real `x`, for a finite signed measure**
`λ = μp - μn` on `[0, R]`, `V(t) = ∫ K^{(w)}_{a-r}(t) dλ(r)`, `A(x) = ∫ e^{-4π r x} dλ(r)`, `B` of `ctu:Bx`:
for `x₀ > 0` there are `c₀ ≥ max 1 (24 R)` and `C` with
`|V(c x²/3) / ((2x)^{w-1} as(c L(x))) - (A(x) + B(x)/c)| ≤ C/(c² x²)` for `c ≥ c₀`, `x ≥ x₀`. -/
theorem ctu_weight_signed (w : ℕ) (hw : 1 ≤ w) (hR : 0 ≤ R) (h : Supp R μp μn) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ c₀ C : ℝ, max 1 (24 * R) ≤ c₀ ∧ 0 ≤ C ∧ ∀ {c x : ℝ}, c₀ ≤ c → x₀ ≤ x →
      |cardyVS w μp μn (c / 12) (c * x ^ 2 / 3) /
          ((2 * x) ^ (w - 1) * besselAs (c * (2 * π * x / 3))) -
        (ampA μp μn x + ctuBS w μp μn x / c)| ≤ C / (c ^ 2 * x ^ 2) := by
  obtain ⟨c₀, D, hc₀, hD, hh⟩ := CtuWeightShift.kernelK_shift_expansion_decay w hw hR hx₀
  have hM : 0 ≤ μp.real univ + μn.real univ := by positivity
  refine ⟨c₀, D * (μp.real univ + μn.real univ), hc₀, by positivity, fun {c x} hc hx => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans (hc₀.trans hc)
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  have hden : 0 < (2 * x) ^ (w - 1) * besselAs (c * (2 * π * x / 3)) :=
    mul_pos (by positivity) (besselAs_pos (by positivity))
  set den := (2 * x) ^ (w - 1) * besselAs (c * (2 * π * x / 3)) with hden_def
  let F : ℝ → ℝ := fun r => kernelK w (c / 12 - r) (c * x ^ 2 / 3) / den
  let G : ℝ → ℝ := fun r => Real.exp (-4 * π * r * x) * (1 + betaS w r x / c)
  have hFc : Continuous F := by
    refine Continuous.div_const ?_ _
    exact (continuous_kernelK_alpha w _).comp (by fun_prop)
  have hq : Continuous fun r : ℝ => Real.exp (-4 * π * r * x) := by fun_prop
  have hqb : Continuous fun r : ℝ => Real.exp (-4 * π * r * x) * betaS w r x := by
    unfold betaS; fun_prop
  have hGc : Continuous G := by
    have : G = fun r => Real.exp (-4 * π * r * x) +
        (Real.exp (-4 * π * r * x) * betaS w r x) / c := by funext r; simp only [G]; ring
    rw [this]
    exact hq.add (hqb.div_const _)
  have e1 : cardyVS w μp μn (c / 12) (c * x ^ 2 / 3) / den = sInt μp μn F := by
    unfold cardyVS; rw [← sInt_div_const]
  have e2 : ampA μp μn x + ctuBS w μp μn x / c = sInt μp μn G := by
    have : G = fun r => Real.exp (-4 * π * r * x) +
        (Real.exp (-4 * π * r * x) * betaS w r x) / c := by funext r; simp only [G]; ring
    rw [this, sInt_add h hq (hqb.div_const _), sInt_div_const, ← ctuBS_eq_sInt h w hw hx0]
    rfl
  rw [e1, e2, ← sInt_sub h hFc hGc]
  refine (abs_sInt_le h (ε := D / (c ^ 2 * x ^ 2)) fun r hr => ?_).trans ?_
  · exact hh hc hx hr.1 hr.2
  · rw [div_mul_eq_mul_div, mul_comm D]

end Basic

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure.ctu_weight_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctu_weight_signed

end FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
