module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2Aux
public import FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
public import FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure

/-!
# `ctu:weight` (Lemma ctu.3) as a standalone statement

General-amplitude Cardy expansion on the Langer chart for the product amplitude `A(x) = Q(e^{-4π x})`
of a `FixedWeightProblem` (the atomic case of the paper's signed measure `λ`, shifts `r_s`, weights `(-1)^{|s|}`).
-/

@[expose] public section

open Real MeasureTheory Set
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Bessel FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.WeightAxioms

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuWeightStatement

/-- The amplitude `x ↦ Q(e^{-4π x})` as the signed sum of exponentials `∑_s (-1)^{|s|} e^{-4π r_s x}`. -/
lemma nullAmp_eq_sum (prob : FixedWeightProblem) :
    nullAmp prob = fun x => ∑ s : Finset (Fin prob.m),
      (-1 : ℝ) ^ s.card * Real.exp (-4 * π * prob.shiftSum s * x) := by
  funext x
  unfold nullAmp
  rw [prob.nullPoly_eq_sum (Real.exp_pos _).le]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 2; ring

lemma hasDerivAt_expSum (prob : FixedWeightProblem) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x => ∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card * (-4 * π * prob.shiftSum s) ^ k *
        Real.exp (-4 * π * prob.shiftSum s * x))
      (∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card * (-4 * π * prob.shiftSum s) ^ (k + 1) *
        Real.exp (-4 * π * prob.shiftSum s * x)) x := by
  refine HasDerivAt.fun_sum fun s _ => ?_
  have h1 : HasDerivAt (fun t : ℝ => -4 * π * prob.shiftSum s * t) (-4 * π * prob.shiftSum s) x := by
    simpa using (hasDerivAt_id x).const_mul (-4 * π * prob.shiftSum s)
  have := (h1.exp).const_mul ((-1 : ℝ) ^ s.card * (-4 * π * prob.shiftSum s) ^ k)
  convert this using 1
  ring

lemma deriv_nullAmp (prob : FixedWeightProblem) :
    deriv (nullAmp prob) = fun x => ∑ s : Finset (Fin prob.m),
      (-1 : ℝ) ^ s.card * (-4 * π * prob.shiftSum s) *
        Real.exp (-4 * π * prob.shiftSum s * x) := by
  funext x
  rw [nullAmp_eq_sum]
  have := hasDerivAt_expSum prob 0 x
  simp only [pow_zero, mul_one, zero_add, pow_one] at this
  exact this.deriv

lemma deriv_deriv_nullAmp (prob : FixedWeightProblem) (x : ℝ) :
    deriv (deriv (nullAmp prob)) x = ∑ s : Finset (Fin prob.m),
      (-1 : ℝ) ^ s.card * (-4 * π * prob.shiftSum s) ^ 2 *
        Real.exp (-4 * π * prob.shiftSum s * x) := by
  rw [deriv_nullAmp]
  have := hasDerivAt_expSum prob 1 x
  simp only [pow_one] at this
  exact this.deriv

/-- **`ctu:weight` (Lemma ctu.3), coefficient identity** (`ctu:Bx`): for the product amplitude `A = nullAmp prob`
and `L(x) = 2π x / 3`, the paper's
`B(x) = -(6p+3)/(4π) A'(x) - 18 L(x)/(16π²) A''(x) - (4p²-1)/(8 L(x)) A(x)`, `p = w-1`, equals `gwV1 prob x`. -/
theorem ctu_weight_B_eq (prob : FixedWeightProblem) {x : ℝ} (hx : 0 < x) :
    -(6 * ((prob.w - 1 : ℕ) : ℝ) + 3) / (4 * π) * deriv (nullAmp prob) x -
      18 * (2 * π * x / 3) / (16 * π ^ 2) * deriv (deriv (nullAmp prob)) x -
      (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (8 * (2 * π * x / 3)) * nullAmp prob x = gwV1 prob x := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rw [deriv_deriv_nullAmp, congrFun (deriv_nullAmp prob) x]
  have hA := congrFun (nullAmp_eq_sum prob) x
  rw [hA]
  have hw : ((prob.w : ℕ) : ℝ) = ((prob.w - 1 : ℕ) : ℝ) + 1 := by
    have := prob.hw
    rw [Nat.cast_sub this]; push_cast; ring
  unfold gwV1
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hw]
  field_simp
  ring


/-- Derivative of one term of `gwV1`. -/
private lemma hasDerivAt_gwV1_term (w : ℕ) (r β : ℝ) {x : ℝ} (hx : x ≠ 0) (σ : ℝ) :
    HasDerivAt (fun x : ℝ => σ * Real.exp (-4 * π * r * x) *
        ((6 * (w : ℝ) - 3) * r - 12 * π * r ^ 2 * x - β / x))
      (σ * Real.exp (-4 * π * r * x) *
        (-4 * π * r * ((6 * (w : ℝ) - 3) * r - 12 * π * r ^ 2 * x - β / x) - 12 * π * r ^ 2 + β / x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => -4 * π * r * t) (-4 * π * r) x := by
    simpa using (hasDerivAt_id x).const_mul (-4 * π * r)
  have h2 : HasDerivAt (fun t : ℝ => (6 * (w : ℝ) - 3) * r - 12 * π * r ^ 2 * t - β / t)
      (-(12 * π * r ^ 2) + β / x ^ 2) x := by
    have a1 : HasDerivAt (fun t : ℝ => 12 * π * r ^ 2 * t) (12 * π * r ^ 2) x := by
      simpa using (hasDerivAt_id x).const_mul (12 * π * r ^ 2)
    have a2 : HasDerivAt (fun t : ℝ => β / t) (-(β / x ^ 2)) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hx).const_mul β |>.congr_deriv (by field_simp)
    have := ((hasDerivAt_const x ((6 * (w : ℝ) - 3) * r)).sub a1).sub a2
    convert this using 1; ring
  have := (h1.exp.const_mul σ).mul h2
  convert this using 1
  ring

lemma hasDerivAt_gwV1 (prob : FixedWeightProblem) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gwV1 prob) (∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card *
      Real.exp (-4 * π * prob.shiftSum s * x) *
        (-4 * π * prob.shiftSum s * ((6 * (prob.w : ℝ) - 3) * prob.shiftSum s -
          12 * π * prob.shiftSum s ^ 2 * x - 3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x)) -
          12 * π * prob.shiftSum s ^ 2 +
          3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π) / x ^ 2)) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hfun : gwV1 prob = fun x => ∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card *
      Real.exp (-4 * π * prob.shiftSum s * x) *
        ((6 * (prob.w : ℝ) - 3) * prob.shiftSum s - 12 * π * prob.shiftSum s ^ 2 * x -
          (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π)) / x) := by
    funext y; unfold gwV1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [div_div]
  rw [hfun]
  refine HasDerivAt.fun_sum fun s _ => ?_
  have := hasDerivAt_gwV1_term prob.w (prob.shiftSum s) (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π))
    hx0 ((-1 : ℝ) ^ s.card)
  convert this using 1
  have : (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π)) / x =
      3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x) := by rw [div_div]
  rw [this]


/-- Pointwise bound on the derivative of one `gwV1` term, uniform in `x ≥ x₀`, `0 ≤ r ≤ S`. -/
private lemma gwV1_term_deriv_bound (α β S x₀ r x : ℝ) (hα : 0 ≤ α) (hx₀ : 0 < x₀) (hx : x₀ ≤ x)
    (hr : 0 ≤ r) (hrS : r ≤ S) :
    |Real.exp (-4 * π * r * x) * (-4 * π * r * (α * r - 12 * π * r ^ 2 * x - β / x) - 12 * π * r ^ 2 + β / x ^ 2)| ≤
      4 * π * α * S ^ 2 + 12 * π * S ^ 2 + 4 * π * S * (|β| / x₀) + 12 * π * S ^ 2 + |β| / x₀ ^ 2 := by
  have hxp : 0 < x := lt_of_lt_of_le hx₀ hx
  have hS : 0 ≤ S := hr.trans hrS
  have hrx : 0 ≤ r * x := mul_nonneg hr hxp.le
  have ht0 : 0 < Real.exp (-4 * π * r * x) := Real.exp_pos _
  have ht1 : Real.exp (-4 * π * r * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hrx])
  have hu : Real.exp (-4 * π * r * x) * (4 * π * r * x) ≤ 1 := by
    have h1 := Real.add_one_le_exp (4 * π * r * x)
    rw [show -4 * π * r * x = -(4 * π * r * x) by ring, Real.exp_neg]
    calc (Real.exp (4 * π * r * x))⁻¹ * (4 * π * r * x)
        ≤ (Real.exp (4 * π * r * x))⁻¹ * Real.exp (4 * π * r * x) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
  set t := Real.exp (-4 * π * r * x) with ht
  have hpi := Real.pi_pos
  have hr2 : r ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hr hrS 2
  have e1 : |t * (-4 * π * α * r ^ 2)| ≤ 4 * π * α * S ^ 2 := by
    rw [abs_mul, abs_of_pos ht0, abs_of_nonpos (by nlinarith [mul_nonneg hα (sq_nonneg r)])]
    have : 0 ≤ 4 * π * α * r ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ 4 * π * α)]
  have e2 : |12 * π * r ^ 2 * (t * (4 * π * r * x))| ≤ 12 * π * S ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have h0 : 0 ≤ t * (4 * π * r * x) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ 12 * π), mul_nonneg (by positivity : 0 ≤ 12 * π * r ^ 2) (sub_nonneg.mpr hu)]
  have hbx : |β| / x ≤ |β| / x₀ := div_le_div_of_nonneg_left (abs_nonneg _) hx₀ hx
  have e3 : |t * (4 * π * r * (β / x))| ≤ 4 * π * S * (|β| / x₀) := by
    rw [abs_mul, abs_of_pos ht0, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * π * r), abs_div,
      abs_of_pos hxp]
    calc t * (4 * π * r * (|β| / x)) ≤ 1 * (4 * π * S * (|β| / x₀)) := by
          apply mul_le_mul ht1 _ (by positivity) zero_le_one
          exact mul_le_mul (by nlinarith) hbx (by positivity) (by positivity)
      _ = _ := one_mul _
  have e4 : |12 * π * r ^ 2 * t| ≤ 12 * π * S ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ 12 * π), mul_nonneg (by positivity : 0 ≤ 12 * π * r ^ 2) (sub_nonneg.mpr ht1)]
  have hbx2 : |β| / x ^ 2 ≤ |β| / x₀ ^ 2 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_left₀ hx₀.le hx 2)
  have e5 : |t * (β / x ^ 2)| ≤ |β| / x₀ ^ 2 := by
    rw [abs_mul, abs_of_pos ht0, abs_div, abs_of_pos (by positivity : 0 < x ^ 2)]
    calc t * (|β| / x ^ 2) ≤ 1 * (|β| / x₀ ^ 2) := mul_le_mul ht1 hbx2 (by positivity) zero_le_one
      _ = _ := one_mul _
  have key : t * (-4 * π * r * (α * r - 12 * π * r ^ 2 * x - β / x) - 12 * π * r ^ 2 + β / x ^ 2) =
      t * (-4 * π * α * r ^ 2) + 12 * π * r ^ 2 * (t * (4 * π * r * x)) +
        t * (4 * π * r * (β / x)) - 12 * π * r ^ 2 * t + t * (β / x ^ 2) := by ring
  rw [key]
  rw [abs_le] at e1 e2 e3 e4 e5 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2]

lemma hasDerivAt_nullAmp (prob : FixedWeightProblem) (x : ℝ) :
    HasDerivAt (nullAmp prob) (∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card * (-4 * π * prob.shiftSum s) *
        Real.exp (-4 * π * prob.shiftSum s * x)) x := by
  rw [nullAmp_eq_sum]
  have := hasDerivAt_expSum prob 0 x
  simpa only [pow_zero, mul_one, zero_add, pow_one] using this

/-- The slit weight `a₂ = ω = gwOmega prob` has a bounded derivative on `x ≥ x₀ > 0`. -/
lemma gwOmega_deriv_abs_le (prob : FixedWeightProblem) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {x : ℝ}, x₀ ≤ x → |deriv (gwOmega prob) x| ≤ M := by
  obtain ⟨Mω, hMω, hω⟩ := gwOmega_abs_le prob hx₀
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob hx₀
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * x₀))
  have hS := prob.totalShift_nonneg
  set S := prob.totalShift
  set β : ℝ := 3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π)
  have hα : 0 ≤ 6 * (prob.w : ℝ) - 3 := by
    have : (1 : ℝ) ≤ (prob.w : ℝ) := by exact_mod_cast prob.hw
    linarith
  set K : ℝ := 4 * π * (6 * (prob.w : ℝ) - 3) * S ^ 2 + 12 * π * S ^ 2 + 4 * π * S * (|β| / x₀) +
    12 * π * S ^ 2 + |β| / x₀ ^ 2
  refine ⟨((2 ^ prob.m : ℝ) * K + Mω * ((2 ^ prob.m : ℝ) * (4 * π * S))) / q₀, by positivity, fun {x} hx => ?_⟩
  have hxp : 0 < x := lt_of_lt_of_le hx₀ hx
  have hq_ge : q₀ ≤ nullAmp prob x := (hq_bds hx).1
  have hq_pos : 0 < nullAmp prob x := lt_of_lt_of_le hq0_pos hq_ge
  set V' := ∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card *
      Real.exp (-4 * π * prob.shiftSum s * x) *
        (-4 * π * prob.shiftSum s * ((6 * (prob.w : ℝ) - 3) * prob.shiftSum s -
          12 * π * prob.shiftSum s ^ 2 * x - 3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x)) -
          12 * π * prob.shiftSum s ^ 2 +
          3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π) / x ^ 2) with hV'
  set Q' := ∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card * (-4 * π * prob.shiftSum s) *
        Real.exp (-4 * π * prob.shiftSum s * x) with hQ'
  have hV'b : |V'| ≤ (2 ^ prob.m : ℝ) * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s : Finset (Fin prob.m), |(-1 : ℝ) ^ s.card *
          Real.exp (-4 * π * prob.shiftSum s * x) *
        (-4 * π * prob.shiftSum s * ((6 * (prob.w : ℝ) - 3) * prob.shiftSum s -
          12 * π * prob.shiftSum s ^ 2 * x - 3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x)) -
          12 * π * prob.shiftSum s ^ 2 +
          3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π) / x ^ 2)|
        ≤ ∑ _s : Finset (Fin prob.m), K := by
          refine Finset.sum_le_sum fun s _ => ?_
          have := gwV1_term_deriv_bound (6 * (prob.w : ℝ) - 3) β S x₀ (prob.shiftSum s) x hα hx₀ hx
            (prob.shiftSum_nonneg s) (prob.shiftSum_le_totalShift s)
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at *
          have hb : 3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x) =
              β / x := by simp only [β, div_div]
          have hb2 : 3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π) / x ^ 2 = β / x ^ 2 := rfl
          rw [hb, hb2]
          exact this
      _ = (2 ^ prob.m : ℝ) * K := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
          norm_cast
  have hQ'b : |Q'| ≤ (2 ^ prob.m : ℝ) * (4 * π * S) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s : Finset (Fin prob.m), |(-1 : ℝ) ^ s.card * (-4 * π * prob.shiftSum s) *
          Real.exp (-4 * π * prob.shiftSum s * x)| ≤ ∑ _s : Finset (Fin prob.m), 4 * π * S := by
          refine Finset.sum_le_sum fun s _ => ?_
          have hr := prob.shiftSum_nonneg s
          have hrS := prob.shiftSum_le_totalShift s
          have he1 : Real.exp (-4 * π * prob.shiftSum s * x) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, mul_nonneg hr hxp.le])
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonpos (by nlinarith [Real.pi_pos]), abs_of_pos (Real.exp_pos _)]
          rw [show -(-4 * π * prob.shiftSum s) = 4 * π * prob.shiftSum s by ring]
          calc 4 * π * prob.shiftSum s * Real.exp (-4 * π * prob.shiftSum s * x)
              ≤ 4 * π * prob.shiftSum s * 1 := mul_le_mul_of_nonneg_left he1 (by positivity)
            _ ≤ 4 * π * S := by nlinarith [Real.pi_pos]
      _ = (2 ^ prob.m : ℝ) * (4 * π * S) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
          norm_cast
  have hdV := hasDerivAt_gwV1 prob hxp
  have hdQ := hasDerivAt_nullAmp prob x
  have hd := hdV.div hdQ hq_pos.ne'
  have hder : deriv (gwOmega prob) x = (V' * nullAmp prob x - gwV1 prob x * Q') / nullAmp prob x ^ 2 := by
    unfold gwOmega; exact hd.deriv
  rw [hder]
  have hω' := hω hx
  have hVω : gwV1 prob x = gwOmega prob x * nullAmp prob x := by
    unfold gwOmega; field_simp
  have : (V' * nullAmp prob x - gwV1 prob x * Q') / nullAmp prob x ^ 2 =
      V' / nullAmp prob x - gwOmega prob x * Q' / nullAmp prob x := by
    rw [hVω]; field_simp
  rw [this]
  have h1 : |V' / nullAmp prob x| ≤ (2 ^ prob.m : ℝ) * K / q₀ := by
    rw [abs_div, abs_of_pos hq_pos]
    exact div_le_div₀ (by positivity) hV'b hq0_pos hq_ge
  have h2 : |gwOmega prob x * Q' / nullAmp prob x| ≤ Mω * ((2 ^ prob.m : ℝ) * (4 * π * S)) / q₀ := by
    rw [abs_div, abs_of_pos hq_pos, abs_mul]
    exact div_le_div₀ (by positivity) (mul_le_mul hω' hQ'b (abs_nonneg _) hMω) hq0_pos hq_ge
  calc _ ≤ |V' / nullAmp prob x| + |gwOmega prob x * Q' / nullAmp prob x| := abs_sub _ _
    _ ≤ (2 ^ prob.m : ℝ) * K / q₀ + Mω * ((2 ^ prob.m : ℝ) * (4 * π * S)) / q₀ := add_le_add h1 h2
    _ = _ := by ring


/-- The paper's first-order coefficient `B(x)` of `ctu:Bx`, `p = w - 1`, `L(x) = 2π x/3`, for the product amplitude
`A = nullAmp prob`: `B = -(6p+3)/(4π) A' - 18 L/(16π²) A'' - (4p²-1)/(8L) A`. -/
noncomputable def ctuB (prob : FixedWeightProblem) (x : ℝ) : ℝ :=
  -(6 * ((prob.w - 1 : ℕ) : ℝ) + 3) / (4 * π) * deriv (nullAmp prob) x -
    18 * (2 * π * x / 3) / (16 * π ^ 2) * deriv (deriv (nullAmp prob)) x -
    (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (8 * (2 * π * x / 3)) * nullAmp prob x

lemma ctuB_eq_gwV1 (prob : FixedWeightProblem) {x : ℝ} (hx : 0 < x) : ctuB prob x = gwV1 prob x :=
  ctu_weight_B_eq prob hx

/-! ### The atomic measure of a `FixedWeightProblem` -/

/-- Positive part of the atomic signed measure `∑_s (-1)^{|s|} δ_{r_s}` of a `FixedWeightProblem`. -/
noncomputable def atomP (prob : FixedWeightProblem) : Measure ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin prob.m) => Even s.card), Measure.dirac (prob.shiftSum s)

/-- Negative part of the atomic signed measure. -/
noncomputable def atomN (prob : FixedWeightProblem) : Measure ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin prob.m) => ¬ Even s.card), Measure.dirac (prob.shiftSum s)

instance (prob : FixedWeightProblem) : IsFiniteMeasure (atomP prob) := by unfold atomP; infer_instance
instance (prob : FixedWeightProblem) : IsFiniteMeasure (atomN prob) := by unfold atomN; infer_instance

private lemma ae_mem_atom {ι : Type*} (T : Finset ι) (a : ι → ℝ) {S : ℝ} (h : ∀ s, a s ∈ Icc 0 S) :
    ∀ᵐ r ∂(∑ s ∈ T, Measure.dirac (a s)), r ∈ Icc 0 S := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert s T hs ih =>
    rw [Finset.sum_insert hs, ae_add_measure_iff]
    exact ⟨by rw [ae_dirac_eq]; exact Filter.eventually_pure.mpr (h s), ih⟩

lemma atom_supp (prob : FixedWeightProblem) : Supp prob.totalShift (atomP prob) (atomN prob) :=
  ⟨ae_mem_atom _ _ fun s => ⟨prob.shiftSum_nonneg s, prob.shiftSum_le_totalShift s⟩,
    ae_mem_atom _ _ fun s => ⟨prob.shiftSum_nonneg s, prob.shiftSum_le_totalShift s⟩⟩

/-- Integration against the atomic measure is the signed sum `∑_s (-1)^{|s|} f(r_s)`. -/
lemma sInt_atom (prob : FixedWeightProblem) {f : ℝ → ℝ} (hf : Continuous f) :
    CtuWeightMeasure.sInt (atomP prob) (atomN prob) f = ∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card * f (prob.shiftSum s) := by
  have hint : ∀ s : Finset (Fin prob.m), Integrable f (Measure.dirac (prob.shiftSum s)) := fun s =>
    integrable_of_cont (R := prob.totalShift) (by
      rw [ae_dirac_eq]; exact Filter.eventually_pure.mpr
        ⟨prob.shiftSum_nonneg s, prob.shiftSum_le_totalShift s⟩) hf
  unfold CtuWeightMeasure.sInt atomP atomN
  rw [integral_finsetSum_measure fun s _ => hint s, integral_finsetSum_measure fun s _ => hint s]
  simp only [integral_dirac]
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : Even s.card
  · simp [hs, hs.neg_one_pow]
  · simp [hs, (Nat.not_even_iff_odd.mp hs).neg_one_pow]

lemma ampA_atom (prob : FixedWeightProblem) : ampA (atomP prob) (atomN prob) = nullAmp prob := by
  funext x
  unfold ampA
  rw [sInt_atom prob (by fun_prop), nullAmp_eq_sum]

lemma ctuBS_atom (prob : FixedWeightProblem) : ctuBS prob.w (atomP prob) (atomN prob) = ctuB prob := by
  funext x
  unfold ctuBS ctuB
  rw [ampA_atom]

lemma cardyVS_atom (prob : FixedWeightProblem) (a t : ℝ) :
    cardyVS prob.w (atomP prob) (atomN prob) a t = prob.cardyV a t := by
  unfold cardyVS FixedWeightProblem.cardyV
  exact sInt_atom prob (f := fun r => kernelK prob.w (a - r) t)
    ((continuous_kernelK_alpha prob.w t).comp (by fun_prop))

/-- Relative form `ctu:V-exp` for a signed measure whose amplitude is bounded below on `x ≥ x₀`. -/
theorem ctu_weight_signed_rel (w : ℕ) (hw : 1 ≤ w) {R : ℝ} (hR : 0 ≤ R) {μp μn : Measure ℝ}
    [IsFiniteMeasure μp] [IsFiniteMeasure μn] (h : Supp R μp μn) {x₀ : ℝ} (hx₀ : 0 < x₀)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (hq : ∀ {x : ℝ}, x₀ ≤ x → q₀ ≤ ampA μp μn x) :
    ∃ c₀ C : ℝ, max 1 (24 * R) ≤ c₀ ∧ 0 ≤ C ∧ ∀ {c x : ℝ}, c₀ ≤ c → x₀ ≤ x →
      |cardyVS w μp μn (c / 12) (c * x ^ 2 / 3) /
          ((2 * x) ^ (w - 1) * besselAs (c * (2 * π * x / 3)) * ampA μp μn x) -
        (1 + (ctuBS w μp μn x / ampA μp μn x) / c)| ≤ C / (c ^ 2 * x ^ 2) := by
  obtain ⟨c₀, C, hc₀, hC, hV⟩ := ctu_weight_signed w hw hR h hx₀
  refine ⟨c₀, C / q₀, hc₀, by positivity, fun {c x} hc hx => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans (hc₀.trans hc)
  have hc0 : 0 < c := by linarith
  have hx0 := lt_of_lt_of_le hx₀ hx
  have hA : 0 < ampA μp μn x := lt_of_lt_of_le hq₀ (hq hx)
  have hD : 0 < (2 * x) ^ (w - 1) * besselAs (c * (2 * π * x / 3)) :=
    mul_pos (by positivity) (besselAs_pos (by positivity))
  have key : cardyVS w μp μn (c / 12) (c * x ^ 2 / 3) /
          ((2 * x) ^ (w - 1) * besselAs (c * (2 * π * x / 3)) * ampA μp μn x) -
        (1 + (ctuBS w μp μn x / ampA μp μn x) / c) =
      (cardyVS w μp μn (c / 12) (c * x ^ 2 / 3) /
          ((2 * x) ^ (w - 1) * besselAs (c * (2 * π * x / 3))) -
        (ampA μp μn x + ctuBS w μp μn x / c)) / ampA μp μn x := by
    field_simp
  rw [key, abs_div, abs_of_pos hA]
  calc _ ≤ (C / (c ^ 2 * x ^ 2)) / q₀ := div_le_div₀ (by positivity) (hV hc hx) hq₀ (hq hx)
    _ = C / q₀ / (c ^ 2 * x ^ 2) := by ring

/-- The product-amplitude clauses of `ctu:weight` for `A = nullAmp prob` (the atomic case): the expansion
`ctu:V-exp-A` with `B = ctuB prob` and error `C/(c² x²)`, the relative form `ctu:V-exp` with
`a₂ = gwOmega prob` (`A ≥ q₀ > 0` on `x ≥ x₀`), the identification `B/A = gwOmega`, and `|a₂| + |a₂'| ≤ M`. -/
def ProductClauses (prob : FixedWeightProblem) (x₀ : ℝ) : Prop :=
    (∃ c₀ C : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧ ∀ {c x : ℝ}, c₀ ≤ c → x₀ ≤ x →
      |prob.cardyV (c / 12) (c * x ^ 2 / 3) /
          ((2 * x) ^ (prob.w - 1) * besselAs (c * (2 * π * x / 3))) -
        (nullAmp prob x + ctuB prob x / c)| ≤ C / (c ^ 2 * x ^ 2)) ∧
    (∃ q₀ : ℝ, 0 < q₀ ∧ (∀ {x : ℝ}, x₀ ≤ x → q₀ ≤ nullAmp prob x) ∧
      ∃ c₀ C : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧ ∀ {c x : ℝ}, c₀ ≤ c → x₀ ≤ x →
        |prob.cardyV (c / 12) (c * x ^ 2 / 3) /
            ((2 * x) ^ (prob.w - 1) * besselAs (c * (2 * π * x / 3)) * nullAmp prob x) -
          (1 + (ctuB prob x / nullAmp prob x) / c)| ≤ C / (c ^ 2 * x ^ 2)) ∧
    (∀ {x : ℝ}, 0 < x → ctuB prob x / nullAmp prob x = gwOmega prob x) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ {x : ℝ}, x₀ ≤ x → |gwOmega prob x| + |deriv (gwOmega prob) x| ≤ M)

theorem productClauses (prob : FixedWeightProblem) {x₀ : ℝ} (hx₀ : 0 < x₀) : ProductClauses prob x₀ := by
  have hS := prob.totalShift_nonneg
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob hx₀
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * x₀))
  have hq : ∀ {x : ℝ}, x₀ ≤ x → q₀ ≤ nullAmp prob x := fun {x} hx => (hq_bds hx).1
  have hq' : ∀ {x : ℝ}, x₀ ≤ x → q₀ ≤ ampA (atomP prob) (atomN prob) x := by
    intro x hx; rw [ampA_atom]; exact hq hx
  refine ⟨?_, ⟨q₀, hq0_pos, hq, ?_⟩, ?_, ?_⟩
  · obtain ⟨c₀, C, hc₀, hC, hV⟩ := ctu_weight_signed prob.w prob.hw hS (atom_supp prob) hx₀
    refine ⟨c₀, C + 1, hc₀, by linarith, fun {c x} hc hx => ?_⟩
    have := hV hc hx
    rw [cardyVS_atom, ampA_atom, ctuBS_atom] at this
    exact this.trans (by gcongr; linarith)
  · obtain ⟨c₀, C, hc₀, hC, hV⟩ := ctu_weight_signed_rel prob.w prob.hw hS (atom_supp prob) hx₀ hq0_pos hq'
    refine ⟨c₀, C + 1, hc₀, by linarith, fun {c x} hc hx => ?_⟩
    have := hV hc hx
    rw [cardyVS_atom, ampA_atom, ctuBS_atom] at this
    exact this.trans (by gcongr; linarith)
  · intro x hx
    unfold gwOmega
    rw [ctuB_eq_gwV1 prob hx]
  · obtain ⟨M1, hM1, h1'⟩ := gwOmega_abs_le prob hx₀
    obtain ⟨M2, hM2, h2'⟩ := gwOmega_deriv_abs_le prob hx₀
    exact ⟨M1 + M2, add_nonneg hM1 hM2, fun {x} hx => add_le_add (h1' hx) (h2' hx) |>.trans_eq rfl⟩

/-- **`ctu:weight` (Lemma ctu.3)**, `p = w - 1`, `L(x) = 2π x / 3`, `as(z) = e^z / √(2π z)`.
A finite signed measure `λ` on `[0, R]` is represented by its Jordan pair of finite measures `μp = λ⁺`, `μn = λ⁻`
(`Supp R μp μn`: both carried by `[0, R]`), with `∫ f dλ := ∫ f dμp - ∫ f dμn` (`CtuWeightMeasure.sInt`).
Then `V(t) = ∫ K^{(w)}_{a-r}(t) dλ(r)` is `cardyVS`, `A(x) = ∫ e^{-4π r x} dλ(r)` is `ampA`, and the paper's
`B = -(6p+3)/(4π) A' - 18 L/(16π²) A'' - (4p²-1)/(8L) A` (`ctu:Bx`) is `ctuBS` (built from `deriv` of `ampA`).
1. (`ctu:V-exp-A`, real `x`) for `x₀ > 0` there are `c₀ ≥ max 1 (24 R)` and `C` with
   `|V(c x²/3) / ((2x)^p as(c L(x))) - (A(x) + B(x)/c)| ≤ C/(c² x²)` for `c ≥ c₀`, `x ≥ x₀`.
2. (`ctu:V-exp`, relative form) if `A ≥ q₀ > 0` on `x ≥ x₀`, the same with `V/(den A)`, `1 + (B/A)/c`.
3. (locally holomorphic version) on every compact `K ⊂ {Re b > 0}` (`ampAC`, `cardyVSC`, `ctuBSC`, complex `b`,
   `c b²/3`, `besselAsC (c L(b))`), the error is `O(c⁻²)` uniformly on `K`.
4. (`ProductClauses`) for the product amplitude `A = nullAmp prob` of a `FixedWeightProblem` (the atomic measure
   `∑_s (-1)^{|s|} δ_{r_s}`, `atomP`, `atomN`): the absolute and relative expansions with `B = ctuB prob`, `A ≥ q₀ > 0`,
   `B/A = gwOmega prob` and `|a₂| + |a₂'| ≤ M` on `x ≥ x₀`.
Differences from the paper's text: the threshold `c₀` depends on `(w, R, x₀)` (resp. `K`) instead of the bare
`c ≥ max (24 R, 1)` (the paper's "enlarge the constant on bounded intervals" is not formalised); the relative form
carries `x⁻²` where the paper has `x⁻¹`. Class: proved. -/
theorem ctu_weight :
    (∀ (w : ℕ), 1 ≤ w → ∀ (R : ℝ), 0 ≤ R → ∀ (μp μn : Measure ℝ) [IsFiniteMeasure μp] [IsFiniteMeasure μn],
      Supp R μp μn → ∀ {x₀ : ℝ}, 0 < x₀ →
      ∃ c₀ C : ℝ, max 1 (24 * R) ≤ c₀ ∧ 0 ≤ C ∧ ∀ {c x : ℝ}, c₀ ≤ c → x₀ ≤ x →
        |cardyVS w μp μn (c / 12) (c * x ^ 2 / 3) /
            ((2 * x) ^ (w - 1) * besselAs (c * (2 * π * x / 3))) -
          (ampA μp μn x + ctuBS w μp μn x / c)| ≤ C / (c ^ 2 * x ^ 2)) ∧
    (∀ (w : ℕ), 1 ≤ w → ∀ (R : ℝ), 0 ≤ R → ∀ (μp μn : Measure ℝ) [IsFiniteMeasure μp] [IsFiniteMeasure μn],
      Supp R μp μn → ∀ {K : Set ℂ}, IsCompact K → (∀ b ∈ K, 0 < b.re) →
      ∃ c₀ C : ℝ, max 1 (24 * R) ≤ c₀ ∧ 0 ≤ C ∧ ∀ {c : ℝ} {b : ℂ}, c₀ ≤ c → b ∈ K →
        ‖cardyVSC w μp μn (c / 12) ((c : ℂ) * b ^ 2 / 3) /
            ((2 * b) ^ (w - 1) * besselAsC ((c : ℂ) * (2 * (π : ℂ) * b / 3))) -
          (ampAC μp μn b + ctuBSC w μp μn b / (c : ℂ))‖ ≤ C / c ^ 2) ∧
    (∀ (w : ℕ), 1 ≤ w → ∀ (R : ℝ), 0 ≤ R → ∀ (μp μn : Measure ℝ) [IsFiniteMeasure μp] [IsFiniteMeasure μn],
      Supp R μp μn → ∀ {x₀ : ℝ}, 0 < x₀ → ∀ {q₀ : ℝ}, 0 < q₀ → (∀ {x : ℝ}, x₀ ≤ x → q₀ ≤ ampA μp μn x) →
      ∃ c₀ C : ℝ, max 1 (24 * R) ≤ c₀ ∧ 0 ≤ C ∧ ∀ {c x : ℝ}, c₀ ≤ c → x₀ ≤ x →
        |cardyVS w μp μn (c / 12) (c * x ^ 2 / 3) /
            ((2 * x) ^ (w - 1) * besselAs (c * (2 * π * x / 3)) * ampA μp μn x) -
          (1 + (ctuBS w μp μn x / ampA μp μn x) / c)| ≤ C / (c ^ 2 * x ^ 2)) ∧
    (∀ (prob : FixedWeightProblem) {x₀ : ℝ}, 0 < x₀ → ProductClauses prob x₀) :=
  ⟨fun w hw _ hR _ _ _ _ h _ hx₀ => ctu_weight_signed w hw hR h hx₀,
   fun w hw _ hR _ _ _ _ h _ hK hKre => ctu_weight_signed_complex w hw hR h hK hKre,
   fun w hw _ hR _ _ _ _ h _ hx₀ _ hq₀ hq => ctu_weight_signed_rel w hw hR h hx₀ hq₀ hq,
   fun prob _ hx₀ => productClauses prob hx₀⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuWeightStatement.ctu_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctu_weight

end FormalResearch.ModularBootstrap.FiveTerm.CtuWeightStatement
