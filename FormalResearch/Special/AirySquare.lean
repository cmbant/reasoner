module

public import FormalResearch.Special.AiryReal

/-!
# The Airy square as an Abel integral

The two vertical contours for Ai(x)^2 can be combined by taking the mean
and half difference of their heights. The cubic phase in the mean has Airy
form, with its argument shifted by the square of the half difference.
-/

@[expose] public section

open Complex MeasureTheory Set Filter
open scoped Real

namespace FormalResearch.Special

private lemma airyAiC_eq_integral_kernel {c : ℝ} (hc : 0 < c) (x : ℂ) :
    airyAiC x = (1 / (2 * (π : ℂ))) * ∫ t, airyKernel c x t := by
  rw [airyAiC_eq_airyMom hc, airyMom]
  simp only [airyPoly, pow_zero, one_mul]

private lemma airyKernel_product_integral (x : ℝ) :
    (∫ t, airyKernel 1 x t) ^ 2 =
      2 * ∫ q : ℝ, ∫ u : ℝ, airyKernel 1 x (u - q) * airyKernel 1 x (u + q) := by
  let K := airyKernel 1 (x : ℂ)
  let G := fun p : ℝ × ℝ => K (p.1 - p.2) * K (p.1 + p.2)
  let g := fun t : ℝ => Real.exp (-(2 : ℝ) * t ^ 2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (by norm_num)
  have hG : Integrable G (volume.prod volume) := by
    have hKc : Continuous K := continuous_airyKernel 1 x
    refine ((hg.mul_prod hg).const_mul (Real.exp (2 * (1 / 3 - x)))).mono'
      (show Continuous G from by dsimp [G]; fun_prop).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    dsimp [G, K, g]
    rw [norm_mul, norm_airyKernel, norm_airyKernel, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    simp only [ofReal_re, ofReal_im, zero_mul, add_zero, one_mul, one_pow]
    exact le_of_eq (congrArg Real.exp (by ring))
  have hH : Integrable (fun p : ℝ × ℝ => K p.1 * K (p.1 + 2 * p.2))
      (volume.prod volume) := by
    refine ((measurePreserving_add_prod (volume : Measure ℝ) (volume : Measure ℝ)).integrable_comp_of_integrable hG).congr (Eventually.of_forall fun p => ?_)
    dsimp [G, Function.comp_def]
    rw [add_sub_cancel_right]
    congr 2
    ring
  have hscale (t : ℝ) :
      (∫ q : ℝ, K t * K (t + 2 * q)) = (2 : ℂ)⁻¹ * ∫ y : ℝ, K t * K y := by
    have h := Measure.integral_comp_mul_left (fun q : ℝ => K t * K (t + q)) 2
    rw [abs_of_nonneg (by positivity), Complex.real_smul,
      integral_add_left_eq_self (f := fun y : ℝ => K t * K y) t] at h
    push_cast at h
    exact h
  have hswap := integral_integral_swap (f := fun t q : ℝ => K t * K (t + 2 * q)) hH
  change (∫ t, K t) ^ 2 = _
  rw [pow_two, ← integral_prod_mul]
  rw [integral_prod _ (by
    have hK : Integrable K := by
      have e : airyPoly 0 1 (x : ℂ) = K := by
        funext t
        simp only [airyPoly, pow_zero, one_mul, K]
      rw [← e]
      exact integrable_airyPoly one_pos 0 (x : ℂ)
    exact hK.mul_prod hK)]
  calc
    (∫ t : ℝ, ∫ y : ℝ, K t * K y) = 2 * ∫ t : ℝ, ∫ q : ℝ, K t * K (t + 2 * q) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [hscale]
      ring
    _ = 2 * ∫ q : ℝ, ∫ t : ℝ, K t * K (t + 2 * q) := by rw [hswap]
    _ = _ := by
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      change (∫ t : ℝ, K t * K (t + 2 * q)) = ∫ u : ℝ, K (u - q) * K (u + q)
      rw [← integral_add_right_eq_self (f := fun u : ℝ => K (u - q) * K (u + q)) q]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [add_sub_cancel_right]
      congr 2
      ring

private lemma airyKernel_mean {a : ℝ} (ha : a ^ 3 = 2) (x u q : ℝ) :
    airyKernel 1 x (u - q) * airyKernel 1 x (u + q) =
      airyKernel a (a ^ 2 * (x + q ^ 2) : ℝ) (a * u) := by
  have hac : (a : ℂ) ^ 3 = 2 := by exact_mod_cast ha
  rw [airyKernel, airyKernel, airyKernel, ← Complex.exp_add]
  congr 1
  unfold airyLine
  push_cast
  have hI : I ^ 2 = -1 := Complex.I_sq
  linear_combination (-((1 : ℂ) + (u : ℂ) * I) ^ 3 / 3 +
    ((x : ℂ) + (q : ℂ) ^ 2) * (1 + (u : ℂ) * I)) * hac +
    (2 * (1 + (u : ℂ) * I) * (q : ℂ) ^ 2) * hI

private lemma integral_airyAi_sq_shift (x : ℝ) :
    (∫ q : ℝ, airyAi ((2 : ℝ) ^ (2 / 3 : ℝ) * x + q ^ 2)) =
      (2 : ℝ) ^ (2 / 3 : ℝ) * π * airyAi x ^ 2 := by
  let a : ℝ := 2 ^ (1 / 3 : ℝ)
  have ha0 : 0 < a := by positivity
  have ha : a ^ 3 = 2 := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have ha2 : a ^ 2 = (2 : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha0.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkernel (q : ℝ) :
      (∫ u : ℝ, airyKernel 1 x (u - q) * airyKernel 1 x (u + q)) =
        ((a : ℂ)⁻¹ * (2 * π)) * airyAiC ((a ^ 2 * (x + q ^ 2) : ℝ) : ℂ) := by
    simp_rw [airyKernel_mean ha]
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha0), Complex.real_smul,
      ofReal_inv, airyAiC_eq_integral_kernel ha0]
    field_simp
  have h := airyKernel_product_integral x
  simp_rw [hkernel, integral_const_mul] at h
  have hq (q : ℝ) : a ^ 2 * (x + q ^ 2) = a ^ 2 * x + (a * q) ^ 2 := by ring
  simp_rw [hq, Measure.integral_comp_mul_left (fun q : ℝ => airyAiC ((a ^ 2 * x + q ^ 2 : ℝ) : ℂ)),
    abs_of_pos (inv_pos.mpr ha0), Complex.real_smul, ofReal_inv] at h
  have h' : (∫ q : ℝ, airyAiC ((a ^ 2 * x + q ^ 2 : ℝ) : ℂ)) =
      ((a ^ 2 * π * airyAi x ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_mul, ofReal_pow a, ofReal_pow (airyAi x),
      ← airyAiC_ofReal, airyAiC_eq_integral_kernel one_pos]
    field_simp [haC, hπ] at h ⊢
    linear_combination -h
  rw [← ha2]
  apply Complex.ofReal_injective
  calc
    _ = (∫ q : ℝ, (airyAi (a ^ 2 * x + q ^ 2) : ℂ)) := (integral_ofReal (𝕜 := ℂ)).symm
    _ = _ := by simpa only [airyAiC_ofReal] using h'

/-- **C11, cts:Ihalf-bnds, undamped Airy-square identity.** For every real
argument the shifted inverse-square-root integral represents Ai(x)^2,
with the normalization used in TeX line 998. -/
theorem integral_rpow_neg_half_airyAi (x : ℝ) :
    (∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * airyAi (s + 2 ^ (2 / 3 : ℝ) * x)) =
      2 ^ (2 / 3 : ℝ) * π * airyAi x ^ 2 := by
  let b := (2 : ℝ) ^ (2 / 3 : ℝ) * x
  let f := fun q : ℝ => airyAi (b + q ^ 2)
  change (∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * airyAi (s + b)) = _
  rw [← integral_comp_rpow_Ioi_of_pos (p := 2) (by norm_num)]
  have hs : (∫ q in Ioi (0 : ℝ), (2 * q ^ ((2 : ℝ) - 1)) •
      ((q ^ (2 : ℝ)) ^ (-(1 / 2) : ℝ) * airyAi (q ^ (2 : ℝ) + b))) =
      ∫ q in Ioi (0 : ℝ), 2 * f q := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q hq
    have hq0 : 0 < q := hq
    dsimp only
    rw [smul_eq_mul, ← Real.rpow_mul hq0.le]
    norm_num [Real.rpow_neg_one, Real.rpow_two, f]
    rw [add_comm (q ^ 2) b]
    field_simp
  rw [hs, integral_const_mul, ← integral_airyAi_sq_shift]
  change 2 * (∫ q in Ioi (0 : ℝ), f q) = ∫ q, f q
  have h := integral_comp_abs (f := f)
  simpa only [f, sq_abs] using h.symm

/-- info: 'FormalResearch.Special.integral_rpow_neg_half_airyAi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_rpow_neg_half_airyAi

end FormalResearch.Special
