module

public import FormalResearch.ModularBootstrap.Duality.DualMajorant
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# SPIN-Z: holomorphic continuation of the dual majorant `hMaj`

`hMaj a beta0 t = 2 int_{(0, beta0]} (e^{-2 pi beta t} - beta^{-1} e^{-2 pi t/beta}) vartheta_a(beta) dbeta`
is the restriction to the real axis of a function holomorphic on the half plane `Re z > -2a`
(`vartheta_a(beta) = e^{8 pi a} e^{-4 pi a/beta}` kills the singular `e^{-2 pi t/beta}` as long as
`2 pi Re t + 4 pi a > 0`).  This is the continuation of the radial certified tests `h_{beta0}` needed for
the bistrip continuation of the class `B` (`SpinZWider`): the wider cone `t_L, t_R >= -eta a`,
`eta < 1/2`, has `t_L + t_R >= -a > -2a`.

* `hMaj_exists_holo`: `exists H, DifferentiableOn C H {Re z > -2a} /\ forall real t > -2a, H t = hMaj a beta0 t`.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.Crossing

/-- The complex `beta`-integrand of `hMaj` (weight `w = 1`). -/
noncomputable def hMajInt (a : ℝ) (z : ℂ) (β : ℝ) : ℂ :=
  (Complex.exp (((-2 * π * β : ℝ) : ℂ) * z) -
    ((β⁻¹ : ℝ) : ℂ) * Complex.exp (((-2 * π / β : ℝ) : ℂ) * z)) * ((thetaW a β : ℝ) : ℂ)

/-- `z`-derivative of `hMajInt`. -/
noncomputable def hMajInt' (a : ℝ) (z : ℂ) (β : ℝ) : ℂ :=
  (Complex.exp (((-2 * π * β : ℝ) : ℂ) * z) * ((-2 * π * β : ℝ) : ℂ) -
    ((β⁻¹ : ℝ) : ℂ) * (Complex.exp (((-2 * π / β : ℝ) : ℂ) * z) * ((-2 * π / β : ℝ) : ℂ))) *
      ((thetaW a β : ℝ) : ℂ)

lemma norm_exp_ofReal_mul (c : ℝ) (z : ℂ) :
    ‖Complex.exp ((c : ℂ) * z)‖ = Real.exp (c * z.re) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul]

lemma inv_pow_mul_exp_neg_le {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (k : ℕ) :
    (β⁻¹) ^ k * Real.exp (-c / β) ≤ (k.factorial : ℝ) / c ^ k := by
  have hx : 0 ≤ c / β := by positivity
  have h1 := Real.pow_div_factorial_le_exp (c / β) hx k
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hexp : Real.exp (-c / β) = (Real.exp (c / β))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp, le_div_iff₀ (by positivity)]
  have hcb : (β⁻¹) ^ k * c ^ k = (c / β) ^ k := by
    rw [← mul_pow]; congr 1; ring
  have : (β⁻¹) ^ k * (Real.exp (c / β))⁻¹ * c ^ k = (c / β) ^ k * (Real.exp (c / β))⁻¹ := by
    rw [← hcb]; ring
  rw [this, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  rw [div_le_iff₀ hkf] at h1
  linarith

/-- Pointwise bounds for the integrand and its derivative on `Re z >= r`, `r > -2a`,
`0 < beta <= beta0`. -/
lemma hMajInt_bounds {a r β₀ β : ℝ} (ha : 0 < a) (hr : -(2 * a) < r) (hβ0 : 0 < β) (hβ : β ≤ β₀)
    {z : ℂ} (hz : r ≤ z.re) :
    ‖hMajInt a z β‖ ≤ Real.exp (2 * π * β₀ * |r|) * Real.exp (8 * π * a) +
        Real.exp (8 * π * a) * (1 / (4 * π * a + 2 * π * r)) ∧
    ‖hMajInt' a z β‖ ≤ 2 * π * β₀ * Real.exp (2 * π * β₀ * |r|) * Real.exp (8 * π * a) +
        2 * π * (Real.exp (8 * π * a) * (2 / (4 * π * a + 2 * π * r) ^ 2)) := by
  have hc : 0 < 4 * π * a + 2 * π * r := by nlinarith [Real.pi_pos]
  have hθ0 : 0 < thetaW a β := thetaW_pos a β
  have hθ : thetaW a β ≤ Real.exp (8 * π * a) := thetaW_le ha.le hβ0
  have hθeq : thetaW a β = Real.exp (8 * π * a) * Real.exp (-(4 * π * a) / β) := thetaW_eq a β
  have hn1 : ‖Complex.exp (((-2 * π * β : ℝ) : ℂ) * z)‖ ≤ Real.exp (2 * π * β₀ * |r|) := by
    rw [norm_exp_ofReal_mul]
    refine Real.exp_le_exp.2 ?_
    have h1 : -z.re ≤ |r| := by linarith [neg_le_abs r]
    have h2 : β * |r| ≤ β₀ * |r| := mul_le_mul_of_nonneg_right hβ (abs_nonneg r)
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left h1 hβ0.le]
  have hsing : ∀ k : ℕ, (β⁻¹) ^ k * ‖Complex.exp (((-2 * π / β : ℝ) : ℂ) * z)‖ *
      thetaW a β ≤ Real.exp (8 * π * a) * ((k.factorial : ℝ) / (4 * π * a + 2 * π * r) ^ k) := by
    intro k
    rw [norm_exp_ofReal_mul]
    have h1 : Real.exp (-2 * π / β * z.re) ≤ Real.exp (-2 * π * r / β) := by
      refine Real.exp_le_exp.2 ?_
      have : -2 * π / β * z.re = -2 * π * z.re / β := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hβ0.le
    have h2 : Real.exp (-2 * π * r / β) * thetaW a β =
        Real.exp (8 * π * a) * Real.exp (-(4 * π * a + 2 * π * r) / β) := by
      rw [hθeq, ← mul_assoc, mul_comm (Real.exp (-2 * π * r / β)), mul_assoc, ← Real.exp_add]
      congr 2; ring
    calc (β⁻¹) ^ k * Real.exp (-2 * π / β * z.re) * thetaW a β
        ≤ (β⁻¹) ^ k * Real.exp (-2 * π * r / β) * thetaW a β := by gcongr
      _ = (β⁻¹) ^ k * (Real.exp (-2 * π * r / β) * thetaW a β) := by ring
      _ = (β⁻¹) ^ k * (Real.exp (8 * π * a) * Real.exp (-(4 * π * a + 2 * π * r) / β)) := by
          rw [h2]
      _ = Real.exp (8 * π * a) * ((β⁻¹) ^ k * Real.exp (-(4 * π * a + 2 * π * r) / β)) := by ring
      _ ≤ _ := by gcongr; exact inv_pow_mul_exp_neg_le hβ0 hc k
  have hs1 : β⁻¹ * ‖Complex.exp (((-2 * π / β : ℝ) : ℂ) * z)‖ * thetaW a β ≤
      Real.exp (8 * π * a) * (1 / (4 * π * a + 2 * π * r)) := by
    have h := hsing 1
    rw [pow_one] at h
    refine h.trans (le_of_eq ?_)
    norm_num [Nat.factorial]
  have hs2 : (β⁻¹) ^ 2 * ‖Complex.exp (((-2 * π / β : ℝ) : ℂ) * z)‖ * thetaW a β ≤
      Real.exp (8 * π * a) * (2 / (4 * π * a + 2 * π * r) ^ 2) := by
    refine (hsing 2).trans (le_of_eq ?_)
    norm_num [Nat.factorial]
  have hnθ : ‖((thetaW a β : ℝ) : ℂ)‖ = thetaW a β := by
    rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]
  have hninv : ‖((β⁻¹ : ℝ) : ℂ)‖ = β⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hβ0.le)]
  have hn1c : ‖((-2 * π * β : ℝ) : ℂ)‖ = 2 * π * β := by
    rw [Complex.norm_real, Real.norm_eq_abs, show -2 * π * β = -(2 * π * β) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  have hn2c : ‖((-2 * π / β : ℝ) : ℂ)‖ = 2 * π * β⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, show -2 * π / β = -(2 * π * β⁻¹) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  set e1 := Complex.exp (((-2 * π * β : ℝ) : ℂ) * z) with he1
  set e2 := Complex.exp (((-2 * π / β : ℝ) : ℂ) * z) with he2
  constructor
  · unfold hMajInt
    rw [norm_mul, hnθ]
    calc ‖e1 - ((β⁻¹ : ℝ) : ℂ) * e2‖ * thetaW a β
        ≤ (‖e1‖ + β⁻¹ * ‖e2‖) * thetaW a β := by
          gcongr
          exact (norm_sub_le _ _).trans (by rw [norm_mul, hninv])
      _ = ‖e1‖ * thetaW a β + β⁻¹ * ‖e2‖ * thetaW a β := by ring
      _ ≤ _ := add_le_add (mul_le_mul hn1 hθ hθ0.le (Real.exp_pos _).le) hs1
  · unfold hMajInt'
    rw [norm_mul, hnθ]
    calc ‖e1 * ((-2 * π * β : ℝ) : ℂ) - ((β⁻¹ : ℝ) : ℂ) * (e2 * ((-2 * π / β : ℝ) : ℂ))‖ *
          thetaW a β
        ≤ (‖e1‖ * (2 * π * β) + β⁻¹ * (‖e2‖ * (2 * π * β⁻¹))) * thetaW a β := by
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul, hninv, hn1c, hn2c]
      _ = 2 * π * β * (‖e1‖ * thetaW a β) + 2 * π * ((β⁻¹) ^ 2 * ‖e2‖ * thetaW a β) := by ring
      _ ≤ _ := by
          have h3 : ‖e1‖ * thetaW a β ≤ Real.exp (2 * π * β₀ * |r|) * Real.exp (8 * π * a) :=
            mul_le_mul hn1 hθ hθ0.le (Real.exp_pos _).le
          have hβ0' : 0 ≤ β₀ := hβ0.le.trans hβ
          have h4 : 2 * π * β * (‖e1‖ * thetaW a β) ≤
              2 * π * β₀ * (Real.exp (2 * π * β₀ * |r|) * Real.exp (8 * π * a)) := by
            have hX : 0 ≤ ‖e1‖ * thetaW a β := mul_nonneg (norm_nonneg _) hθ0.le
            have a1 : 2 * π * β * (‖e1‖ * thetaW a β) ≤ 2 * π * β₀ * (‖e1‖ * thetaW a β) :=
              mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos]) hX
            exact a1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          have h5 : 2 * π * ((β⁻¹) ^ 2 * ‖e2‖ * thetaW a β) ≤
              2 * π * (Real.exp (8 * π * a) * (2 / (4 * π * a + 2 * π * r) ^ 2)) :=
            mul_le_mul_of_nonneg_left hs2 (by positivity)
          linarith


lemma hMajInt_ofReal (a : ℝ) (t β : ℝ) :
    hMajInt a (t : ℂ) β = ((thermalDiff 1 β t * thetaW a β : ℝ) : ℂ) := by
  have e1 : Complex.exp (((-2 * π * β : ℝ) : ℂ) * (t : ℂ)) =
      ((Real.exp (-2 * π * β * t) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_exp]
  have e2 : Complex.exp (((-2 * π / β : ℝ) : ℂ) * (t : ℂ)) =
      ((Real.exp (-2 * π * t / β) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; ring
  unfold hMajInt thermalDiff
  rw [e1, e2]
  simp only [Nat.cast_one, Real.rpow_neg_one]
  push_cast
  ring

lemma continuousOn_hMajInt_parts (a : ℝ) (z : ℂ) (β₀ : ℝ) :
    ContinuousOn (fun β : ℝ => Complex.exp (((-2 * π * β : ℝ) : ℂ) * z)) (Ioc 0 β₀) ∧
    ContinuousOn (fun β : ℝ => Complex.exp (((-2 * π / β : ℝ) : ℂ) * z)) (Ioc 0 β₀) ∧
    ContinuousOn (fun β : ℝ => ((β⁻¹ : ℝ) : ℂ)) (Ioc 0 β₀) ∧
    ContinuousOn (fun β : ℝ => ((thetaW a β : ℝ) : ℂ)) (Ioc 0 β₀) ∧
    ContinuousOn (fun β : ℝ => ((-2 * π * β : ℝ) : ℂ)) (Ioc 0 β₀) ∧
    ContinuousOn (fun β : ℝ => ((-2 * π / β : ℝ) : ℂ)) (Ioc 0 β₀) := by
  have hne : ∀ β ∈ Ioc (0 : ℝ) β₀, β ≠ 0 := fun β hβ => hβ.1.ne'
  have hinv : ContinuousOn (fun β : ℝ => β⁻¹) (Ioc 0 β₀) := continuousOn_inv₀.mono fun β hβ => hne β hβ
  have hdiv : ContinuousOn (fun β : ℝ => -2 * π / β) (Ioc 0 β₀) :=
    continuousOn_const.div continuousOn_id fun β hβ => hne β hβ
  have hmul : ContinuousOn (fun β : ℝ => -2 * π * β) (Ioc 0 β₀) := by fun_prop
  have hθ : ContinuousOn (fun β : ℝ => thetaW a β) (Ioc 0 β₀) := by
    unfold thetaW
    exact Real.continuous_exp.comp_continuousOn
      (ContinuousOn.mul continuousOn_const (hinv.sub continuousOn_const))
  have hc := Complex.continuous_ofReal
  refine ⟨Complex.continuous_exp.comp_continuousOn ((hc.comp_continuousOn hmul).mul continuousOn_const),
    Complex.continuous_exp.comp_continuousOn ((hc.comp_continuousOn hdiv).mul continuousOn_const),
    hc.comp_continuousOn hinv, hc.comp_continuousOn hθ, hc.comp_continuousOn hmul,
    hc.comp_continuousOn hdiv⟩

lemma continuousOn_hMajInt (a : ℝ) (z : ℂ) (β₀ : ℝ) :
    ContinuousOn (fun β => hMajInt a z β) (Ioc 0 β₀) := by
  obtain ⟨c1, c2, ci, cθ, -, -⟩ := continuousOn_hMajInt_parts a z β₀
  exact (c1.sub (ci.mul c2)).mul cθ

lemma continuousOn_hMajInt' (a : ℝ) (z : ℂ) (β₀ : ℝ) :
    ContinuousOn (fun β => hMajInt' a z β) (Ioc 0 β₀) := by
  obtain ⟨c1, c2, ci, cθ, k1, k2⟩ := continuousOn_hMajInt_parts a z β₀
  exact ((c1.mul k1).sub (ci.mul (c2.mul k2))).mul cθ

lemma hasDerivAt_hMajInt (a β : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => hMajInt a w β) (hMajInt' a z β) z := by
  unfold hMajInt hMajInt'
  have d1 : HasDerivAt (fun w : ℂ => Complex.exp (((-2 * π * β : ℝ) : ℂ) * w))
      (Complex.exp (((-2 * π * β : ℝ) : ℂ) * z) * ((-2 * π * β : ℝ) : ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul ((-2 * π * β : ℝ) : ℂ)).cexp
  have d2 : HasDerivAt (fun w : ℂ => Complex.exp (((-2 * π / β : ℝ) : ℂ) * w))
      (Complex.exp (((-2 * π / β : ℝ) : ℂ) * z) * ((-2 * π / β : ℝ) : ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul ((-2 * π / β : ℝ) : ℂ)).cexp
  exact (d1.sub (d2.const_mul ((β⁻¹ : ℝ) : ℂ))).mul_const _

/-- **Holomorphic continuation of `hMaj`** to the half plane `Re z > -2a`. -/
theorem hMaj_exists_holo {a : ℝ} (β₀ : ℝ) (ha : 0 < a) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {z : ℂ | -(2 * a) < z.re} ∧
      ∀ t : ℝ, -(2 * a) < t → H (t : ℂ) = ((hMaj a β₀ t : ℝ) : ℂ) := by
  refine ⟨fun z => 2 * ∫ β in Ioc 0 β₀, hMajInt a z β, ?_, ?_⟩
  · intro z₀ hz₀
    have hz₀' : -(2 * a) < z₀.re := hz₀
    refine DifferentiableAt.differentiableWithinAt ?_
    set r : ℝ := (z₀.re - 2 * a) / 2 with hr_def
    have hr : -(2 * a) < r := by rw [hr_def]; linarith
    set ε : ℝ := z₀.re - r with hε_def
    have hε : 0 < ε := by rw [hε_def, hr_def]; linarith
    have hball : ∀ z ∈ Metric.ball z₀ ε, r ≤ z.re := by
      intro z hz
      have : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa using Complex.abs_re_le_norm (z - z₀)
      have hd : ‖z - z₀‖ < ε := by simpa [dist_eq_norm] using hz
      have := (abs_le.1 (this.trans hd.le)).1
      linarith
    set K : ℝ := 2 * π * β₀ * Real.exp (2 * π * β₀ * |r|) * Real.exp (8 * π * a) +
        2 * π * (Real.exp (8 * π * a) * (2 / (4 * π * a + 2 * π * r) ^ 2)) with hK
    have hmeas : ∀ w : ℂ, AEStronglyMeasurable (fun β => hMajInt a w β)
        (volume.restrict (Ioc 0 β₀)) := fun w =>
      (continuousOn_hMajInt a w β₀).aestronglyMeasurable measurableSet_Ioc
    have hmeas' : AEStronglyMeasurable (fun β => hMajInt' a z₀ β) (volume.restrict (Ioc 0 β₀)) :=
      (continuousOn_hMajInt' a z₀ β₀).aestronglyMeasurable measurableSet_Ioc
    have hint0 : Integrable (fun β => hMajInt a z₀ β) (volume.restrict (Ioc 0 β₀)) := by
      refine Integrable.of_bound (C := Real.exp (2 * π * β₀ * |r|) * Real.exp (8 * π * a) +
        Real.exp (8 * π * a) * (1 / (4 * π * a + 2 * π * r))) (hmeas z₀) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun β hβ =>
        (hMajInt_bounds ha hr hβ.1 hβ.2 (hball z₀ (Metric.mem_ball_self hε))).1
    have hb : ∀ᵐ β ∂(volume.restrict (Ioc 0 β₀)), ∀ z ∈ Metric.ball z₀ ε, ‖hMajInt' a z β‖ ≤ K := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun β hβ z hz =>
        (hMajInt_bounds ha hr hβ.1 hβ.2 (hball z hz)).2
    have hdf : ∀ᵐ β ∂(volume.restrict (Ioc 0 β₀)), ∀ z ∈ Metric.ball z₀ ε,
        HasDerivAt (fun w : ℂ => hMajInt a w β) (hMajInt' a z β) z :=
      Eventually.of_forall fun β z _ => hasDerivAt_hMajInt a β z
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc 0 β₀)) (F := fun z β => hMajInt a z β)
      (F' := fun z β => hMajInt' a z β) (bound := fun _ => K) (Metric.ball_mem_nhds z₀ hε)
      (Eventually.of_forall hmeas) hint0 hmeas' hb (integrable_const K) hdf
    exact (key.2.const_mul 2).differentiableAt
  · intro t ht
    simp only [hMajInt_ofReal]
    rw [integral_complex_ofReal]
    unfold hMaj
    push_cast
    rfl

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.hMaj_exists_holo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.hMaj_exists_holo

end FormalResearch.ModularBootstrap.Spin.SpinZ
