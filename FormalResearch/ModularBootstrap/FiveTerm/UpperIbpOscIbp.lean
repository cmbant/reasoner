module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpLineIbp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# S7 (saddle regime): one integration by parts for the real cubic phase

C11 (2), `cts:regI-vdC`, remainders.  **Proved**, generic.  For a real interval `[a,b]` on which `φ'(x) = x² + â ≠ 0`, and `g` differentiable with continuous derivative,
`‖∫_a^b g e^{iλ(âx + x³/3)}‖ ≤ λ⁻¹ (‖g(b)‖/|φ'(b)| + ‖g(a)‖/|φ'(a)| + ∫_a^b w)` whenever `‖(g φ'⁻¹)'‖ ≤ w` (`ibp_bound`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

lemma norm_cubE_real (lam ah x : ℝ) : ‖cubE lam ah (x : ℂ)‖ = 1 := by
  have := norm_cubE_line lam ah x 0
  simpa using this

lemma hasDerivAt_cubE_real (lam ah x : ℝ) :
    HasDerivAt (fun x : ℝ => cubE lam ah (x : ℂ))
      (Complex.I * (lam : ℂ) * (((x : ℂ)) ^ 2 + (ah : ℂ)) * cubE lam ah (x : ℂ)) x :=
  (hasDerivAt_cubE lam ah (x : ℂ)).comp_ofReal

/-- **IBP on a real interval.**  Class: proved. -/
theorem real_ibp {a b lam ah : ℝ} (hlam : 0 < lam) (hab : a ≤ b) {W W1 : ℝ → ℂ}
    (hW : ∀ x ∈ Icc a b, HasDerivAt W (W1 x) x) (hW1 : ContinuousOn W1 (Icc a b)) :
    ∫ x in a..b, (((x : ℂ)) ^ 2 + (ah : ℂ)) * W x * cubE lam ah (x : ℂ) =
      (Complex.I * (lam : ℂ))⁻¹ *
        ((W b * cubE lam ah (b : ℂ) - W a * cubE lam ah (a : ℂ)) -
          ∫ x in a..b, W1 x * cubE lam ah (x : ℂ)) := by
  have hlamC : (Complex.I * (lam : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hlam.ne')
  have hEc : Continuous fun x : ℝ => cubE lam ah (x : ℂ) := (continuous_cubE lam ah).comp Complex.continuous_ofReal
  have hWc : ContinuousOn W (Icc a b) := fun x hx => (hW x hx).continuousAt.continuousWithinAt
  have hF : ∀ x ∈ uIcc a b, HasDerivAt (fun x : ℝ => W x * cubE lam ah (x : ℂ))
      (W1 x * cubE lam ah (x : ℂ) + Complex.I * (lam : ℂ) *
        ((((x : ℂ)) ^ 2 + (ah : ℂ)) * W x * cubE lam ah (x : ℂ))) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have := (hW x hx).mul (hasDerivAt_cubE_real lam ah x)
    refine this.congr_deriv ?_
    ring
  have hP : ContinuousOn (fun x : ℝ => (((x : ℂ)) ^ 2 + (ah : ℂ)) * W x * cubE lam ah (x : ℂ)) (Icc a b) :=
    ((by fun_prop : Continuous fun x : ℝ => (((x : ℂ)) ^ 2 + (ah : ℂ))).continuousOn.mul hWc).mul hEc.continuousOn
  have hQ : ContinuousOn (fun x : ℝ => W1 x * cubE lam ah (x : ℂ)) (Icc a b) := hW1.mul hEc.continuousOn
  have hc : ContinuousOn (fun x : ℝ => W1 x * cubE lam ah (x : ℂ) + Complex.I * (lam : ℂ) *
        ((((x : ℂ)) ^ 2 + (ah : ℂ)) * W x * cubE lam ah (x : ℂ))) (Icc a b) := hQ.add (continuousOn_const.mul hP)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_add (f := fun x : ℝ => W1 x * cubE lam ah (x : ℂ))
    (g := fun x : ℝ => Complex.I * (lam : ℂ) * ((((x : ℂ)) ^ 2 + (ah : ℂ)) * W x * cubE lam ah (x : ℂ)))
    (hQ.intervalIntegrable_of_Icc hab) ((continuousOn_const.mul hP).intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_const_mul] at hFTC
  have e1 : (Complex.I * (lam : ℂ)) * ∫ x in a..b, (((x : ℂ)) ^ 2 + (ah : ℂ)) * W x * cubE lam ah (x : ℂ) =
      (W b * cubE lam ah (b : ℂ) - W a * cubE lam ah (a : ℂ)) -
        ∫ x in a..b, W1 x * cubE lam ah (x : ℂ) := by
    linear_combination hFTC
  rw [← e1, ← mul_assoc, inv_mul_cancel₀ hlamC, one_mul]

/-- **The IBP bound.**  Class: proved. -/
theorem ibp_bound {a b lam ah : ℝ} (hlam : 0 < lam) (hab : a ≤ b) {g g1 : ℝ → ℂ}
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g1 x) x) (hg1 : ContinuousOn g1 (Icc a b))
    (hφ : ∀ x ∈ Icc a b, x ^ 2 + ah ≠ 0) {w : ℝ → ℝ} (hw : IntervalIntegrable w volume a b)
    (hwb : ∀ x ∈ Icc a b, ‖(g1 x * ((x ^ 2 + ah : ℝ) : ℂ) - g x * (2 * (x : ℂ))) / ((x ^ 2 + ah : ℝ) : ℂ) ^ 2‖ ≤ w x) :
    ‖∫ x in a..b, g x * cubE lam ah (x : ℂ)‖ ≤
      lam⁻¹ * (‖g b‖ / |b ^ 2 + ah| + ‖g a‖ / |a ^ 2 + ah| + ∫ x in a..b, w x) := by
  have hφC : ∀ x ∈ Icc a b, ((x ^ 2 + ah : ℝ) : ℂ) ≠ 0 := fun x hx => by exact_mod_cast hφ x hx
  set W : ℝ → ℂ := fun x => g x / ((x ^ 2 + ah : ℝ) : ℂ) with hWdef
  set W1 : ℝ → ℂ := fun x => (g1 x * ((x ^ 2 + ah : ℝ) : ℂ) - g x * (2 * (x : ℂ))) / ((x ^ 2 + ah : ℝ) : ℂ) ^ 2 with hW1def
  have hφd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((x ^ 2 + ah : ℝ) : ℂ)) (2 * (x : ℂ)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + ah) (2 * x) x := by
      have := (hasDerivAt_pow 2 x).add_const ah
      refine this.congr_deriv ?_
      simp
    have := h1.ofReal_comp
    refine this.congr_deriv ?_
    push_cast; ring
  have hWd : ∀ x ∈ Icc a b, HasDerivAt W (W1 x) x := by
    intro x hx
    have := (hg x hx).div (hφd x) (hφC x hx)
    refine this.congr_deriv ?_
    simp only [hW1def]
  have hW1c : ContinuousOn W1 (Icc a b) := by
    have hgc : ContinuousOn g (Icc a b) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
    have hpc : Continuous fun x : ℝ => ((x ^ 2 + ah : ℝ) : ℂ) := by fun_prop
    refine ContinuousOn.div ?_ (hpc.continuousOn.pow 2) (fun x hx => pow_ne_zero 2 (hφC x hx))
    exact (hg1.mul hpc.continuousOn).sub (hgc.mul (by fun_prop : Continuous fun x : ℝ => 2 * (x : ℂ)).continuousOn)
  have h1 := real_ibp (lam := lam) (ah := ah) hlam hab hWd hW1c
  have hconv : ∀ x ∈ Icc a b, (((x : ℂ)) ^ 2 + (ah : ℂ)) * W x * cubE lam ah (x : ℂ) = g x * cubE lam ah (x : ℂ) := by
    intro x hx
    have := hφC x hx
    simp only [hWdef]
    push_cast at this ⊢
    field_simp
  have hint : ∫ x in a..b, g x * cubE lam ah (x : ℂ) =
      ∫ x in a..b, (((x : ℂ)) ^ 2 + (ah : ℂ)) * W x * cubE lam ah (x : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    exact (hconv x hx).symm
  rw [hint, h1, norm_mul]
  have hnorm_inv : ‖(Complex.I * (lam : ℂ))⁻¹‖ = lam⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  rw [hnorm_inv]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlam.le)
  have hWb : ∀ x ∈ Icc a b, ‖W x * cubE lam ah (x : ℂ)‖ = ‖g x‖ / |x ^ 2 + ah| := by
    intro x hx
    simp only [hWdef]
    rw [norm_mul, norm_cubE_real, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hI : ‖∫ x in a..b, W1 x * cubE lam ah (x : ℂ)‖ ≤ ∫ x in a..b, w x := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall fun x hx => ?_) hw
    have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
    rw [norm_mul, norm_cubE_real, mul_one]
    exact hwb x hx'
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  calc ‖(W b * cubE lam ah (b : ℂ) - W a * cubE lam ah (a : ℂ)) - ∫ x in a..b, W1 x * cubE lam ah (x : ℂ)‖
      ≤ ‖W b * cubE lam ah (b : ℂ) - W a * cubE lam ah (a : ℂ)‖ + ‖∫ x in a..b, W1 x * cubE lam ah (x : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ (‖W b * cubE lam ah (b : ℂ)‖ + ‖W a * cubE lam ah (a : ℂ)‖) + ∫ x in a..b, w x :=
        add_le_add (norm_sub_le _ _) hI
    _ = ‖g b‖ / |b ^ 2 + ah| + ‖g a‖ / |a ^ 2 + ah| + ∫ x in a..b, w x := by
        rw [hWb b hb, hWb a ha]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ibp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ibp_bound

end

end FormalResearch.ModularBootstrap.FiveTerm
