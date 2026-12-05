module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZTipAbstract
public import FormalResearch.ModularBootstrap.Spin.SpinZUOrig
public import FormalResearch.ModularBootstrap.Spin.SpinZChartSlit
public import FormalResearch.ModularBootstrap.Spin.SpinZChartBij

/-!
# SPIN-Z Part L (L3b): the concrete tip expansion for the slit exponent (`eq:L29a`)

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, "The two tip expansions".
For `A = sinh²(π b_t) > 0` and `Δ ≥ 0` the slit function is `f(v) = 12 L_Δ(x(v; A))`; its
holomorphic continuation in `z = v²` is `tipG A Δ` (built from `csqrt`, `log`), and
`tipX A (-ζ_{b_t}(b)²) = b` (`tipX_zetaB`): `f(iζ) = 12 L_Δ(b)` on the chart.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap


lemma one_sub_mul_I_ne_zero {z : ℂ} (hz : 0 < z.re) : 1 - z * I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this; linarith

lemma arctan_slit_arg {z : ℂ} (hz : 0 < z.re) : (1 + z * I) / (1 - z * I) ∈ Complex.slitPlane := by
  have h1 := one_sub_mul_I_ne_zero hz
  rw [Complex.mem_slitPlane_iff]
  right
  have hn : 0 < Complex.normSq (1 - z * I) := Complex.normSq_pos.2 h1
  have e : ((1 + z * I) / (1 - z * I)).im = 2 * z.re / Complex.normSq (1 - z * I) := by
    rw [Complex.div_im]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, Complex.add_im, Complex.sub_im, Complex.one_im,
      Complex.mul_im, zero_sub, zero_add, add_zero, sub_zero]
    ring
  rw [e]
  exact (div_pos (by linarith) hn).ne'

lemma hasDerivAt_arctan {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Complex.arctan (1 / (1 + z ^ 2)) z := by
  have h1 := one_sub_mul_I_ne_zero hz
  have hslit := arctan_slit_arg hz
  have hw : HasDerivAt (fun z : ℂ => (1 + z * I) / (1 - z * I))
      ((I * (1 - z * I) + (1 + z * I) * I) / (1 - z * I) ^ 2) z := by
    have ha : HasDerivAt (fun z : ℂ => 1 + z * I) I z := by
      simpa using ((hasDerivAt_id z).mul_const I).const_add 1
    have hb : HasDerivAt (fun z : ℂ => 1 - z * I) (-I) z := by
      simpa using ((hasDerivAt_id z).mul_const I).const_sub 1
    have := ha.div hb h1
    convert this using 1
    ring
  have hl := (hw.clog hslit).const_mul (-I / 2)
  unfold Complex.arctan
  convert hl using 1
  have h2 : 1 + z * I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this; linarith
  have h3 : 1 + z ^ 2 ≠ 0 := by
    have : 1 + z ^ 2 = (1 + z * I) * (1 - z * I) := by ring_nf; simp [Complex.I_sq]
    rw [this]; exact mul_ne_zero h2 h1
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring


noncomputable def tipS (A : ℝ) (z : ℂ) : ℂ := csqrt (((A : ℂ) + z) / (1 - z))
noncomputable def tipT (A : ℝ) (z : ℂ) : ℂ := csqrt (1 + tipS A z ^ 2)
noncomputable def tipY (A : ℝ) (z : ℂ) : ℂ := tipS A z + tipT A z
noncomputable def tipX (A : ℝ) (z : ℂ) : ℂ := Complex.log (tipY A z) / π
noncomputable def tipG (A Δ : ℝ) (z : ℂ) : ℂ :=
  4 * π * (csqrt (tipX A z ^ 2 + Δ) + tipX A z)

lemma tipX_real {A : ℝ} (hA : 0 ≤ A) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    tipX A ((v : ℂ) ^ 2) = ((slitX A v : ℝ) : ℂ) := by
  have h1 : 0 < 1 - v ^ 2 := by nlinarith
  have hq : 0 ≤ (A + v ^ 2) / (1 - v ^ 2) := by positivity
  have e1 : ((A : ℂ) + (v : ℂ) ^ 2) / (1 - (v : ℂ) ^ 2) = (((A + v ^ 2) / (1 - v ^ 2) : ℝ) : ℂ) := by
    push_cast; rfl
  set s : ℝ := √((A + v ^ 2) / (1 - v ^ 2)) with hs
  have hS : tipS A ((v : ℂ) ^ 2) = (s : ℂ) := by
    unfold tipS; rw [e1, csqrt_ofReal hq]
  have e2 : (1 : ℂ) + (s : ℂ) ^ 2 = ((1 + s ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hpos : 0 < s + √(1 + s ^ 2) := by
    have := Real.sqrt_nonneg ((A + v ^ 2) / (1 - v ^ 2))
    have : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
    positivity
  unfold tipX tipY tipT
  rw [hS, e2, csqrt_ofReal (by positivity)]
  have e3 : (s : ℂ) + ((√(1 + s ^ 2) : ℝ) : ℂ) = ((s + √(1 + s ^ 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [e3, ← Complex.ofReal_log hpos.le, ← Complex.ofReal_div]
  congr 1


lemma tipG_real {A Δ : ℝ} (hA : 0 ≤ A) (hΔ : 0 ≤ Δ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    tipG A Δ ((v : ℂ) ^ 2) =
      ((4 * π * (√(slitX A v ^ 2 + Δ) + slitX A v) : ℝ) : ℂ) := by
  unfold tipG
  rw [tipX_real hA hv0 hv1]
  have e : ((slitX A v : ℝ) : ℂ) ^ 2 + (Δ : ℂ) = ((slitX A v ^ 2 + Δ : ℝ) : ℂ) := by push_cast; rfl
  rw [e, csqrt_ofReal (by positivity)]
  push_cast; ring

/-- The chart identity: `x(-ζ_{b_t}(b)²) = b` for `Re b > 0` on the slit strip. -/
lemma tipX_zetaB {bt : ℝ} {b : ℂ} (hb : b ∈ slitStrip bt) (hre : 0 < b.re) :
    tipX (aOfBt bt) (-(zetaB (aOfBt bt) b) ^ 2) = b := by
  set A := aOfBt bt with hAdef
  have him : |b.im| < 1 / 2 := hb.1
  have hc : Complex.cosh (π * b) ≠ 0 := cosh_ne_zero him
  have hcosq := cosh_sq_eq (π * b)
  have hz2 : zetaB A b ^ 2 * Complex.cosh (π * b) ^ 2 = (A : ℂ) - Complex.sinh (π * b) ^ 2 := by
    unfold zetaB
    rw [div_pow, csqrt_sq]
    field_simp
  have hden : (1 : ℂ) - -(zetaB A b) ^ 2 ≠ 0 := by
    intro h0
    have : (1 + zetaB A b ^ 2) * Complex.cosh (π * b) ^ 2 = Complex.cosh (π * b) ^ 2 + (A - Complex.sinh (π * b) ^ 2) := by
      rw [add_mul, one_mul, hz2]
    rw [show (1 : ℂ) - -(zetaB A b) ^ 2 = 1 + zetaB A b ^ 2 by ring] at h0
    rw [h0, zero_mul] at this
    have h1 : (A : ℂ) + 1 = 0 := by linear_combination (-1 : ℂ) * this - hcosq
    have h2 : ((A + 1 : ℝ) : ℂ) = 0 := by push_cast; exact h1
    have h3 : A + 1 = 0 := by exact_mod_cast h2
    have : 0 ≤ A := by rw [hAdef]; exact sq_nonneg _
    linarith
  have hq : ((A : ℂ) + -(zetaB A b) ^ 2) / (1 - -(zetaB A b) ^ 2) = Complex.sinh (π * b) ^ 2 := by
    rw [div_eq_iff hden]
    have : (A : ℂ) = zetaB A b ^ 2 * Complex.cosh (π * b) ^ 2 + Complex.sinh (π * b) ^ 2 := by
      linear_combination -hz2
    linear_combination this + (zetaB A b) ^ 2 * hcosq
  have hsre : 0 < (Complex.sinh (π * b)).re := by
    rw [(sinh_re_im b).1]
    exact mul_pos (Real.sinh_pos_iff.2 (by positivity)) (cos_pi_pos_of_abs him)
  have hcre := cosh_re_pos him
  have hS : tipS A (-(zetaB A b) ^ 2) = Complex.sinh (π * b) := by
    unfold tipS; rw [hq]; exact csqrt_sq_of_re_pos hsre
  have hC : csqrt (1 + Complex.sinh (π * b) ^ 2) = Complex.cosh (π * b) := by
    have : (1 : ℂ) + Complex.sinh (π * b) ^ 2 = Complex.cosh (π * b) ^ 2 := hcosq.symm
    rw [this]; exact csqrt_sq_of_re_pos hcre
  unfold tipX tipY tipT
  rw [hS, hC, add_comm, Complex.cosh_add_sinh, Complex.log_exp]
  · field_simp
  · rw [Complex.mul_im]; simp; nlinarith [Real.pi_pos, abs_lt.1 him]
  · rw [Complex.mul_im]; simp; nlinarith [Real.pi_pos, abs_lt.1 him]


lemma tipG_eventually_diff {A Δ : ℝ} (hA : 0 < A) (hΔ : 0 ≤ Δ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ (tipG A Δ) z := by
  have hslit : ∀ x : ℝ, 0 < x → ((x : ℝ) : ℂ) ∈ Complex.slitPlane := fun x hx =>
    Complex.ofReal_mem_slitPlane.2 hx
  have hopen := Complex.isOpen_slitPlane
  -- stage q
  have hq_diff : ∀ z : ℂ, 1 - z ≠ 0 → DifferentiableAt ℂ (fun z : ℂ => ((A : ℂ) + z) / (1 - z)) z := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (A : ℂ) + z) z :=
      (differentiableAt_const _).add differentiableAt_id
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) - z) z :=
      (differentiableAt_const _).sub differentiableAt_id
    exact DifferentiableAt.fun_div h1 h2 hz
  have hz1 : ∀ᶠ z in 𝓝 (0 : ℂ), 1 - z ≠ 0 := by
    have : ContinuousAt (fun z : ℂ => 1 - z) 0 := continuousAt_const.sub continuousAt_id
    exact this.eventually_ne (by simp)
  have hq0 : ((A : ℂ) + 0) / (1 - 0) = (A : ℂ) := by simp
  have hqc : ContinuousAt (fun z : ℂ => ((A : ℂ) + z) / (1 - z)) 0 := (hq_diff 0 (by simp)).continuousAt
  have hqs : ∀ᶠ z in 𝓝 (0 : ℂ), ((A : ℂ) + z) / (1 - z) ∈ Complex.slitPlane :=
    hqc.eventually (hopen.mem_nhds (by beta_reduce; rw [hq0]; exact hslit A hA))
  have hs_diff : ∀ z : ℂ, 1 - z ≠ 0 → ((A : ℂ) + z) / (1 - z) ∈ Complex.slitPlane →
      DifferentiableAt ℂ (tipS A) z := fun z h1 h2 =>
    csqrt_differentiableAt (hq_diff z h1) h2
  have hS0 : tipS A 0 = ((√A : ℝ) : ℂ) := by
    unfold tipS; rw [hq0, csqrt_ofReal hA.le]
  have hsc : ContinuousAt (tipS A) 0 :=
    (hs_diff 0 (by simp) (by beta_reduce; rw [hq0]; exact hslit A hA)).continuousAt
  -- stage w
  have hw_diff : ∀ z : ℂ, DifferentiableAt ℂ (tipS A) z →
      DifferentiableAt ℂ (fun z : ℂ => 1 + tipS A z ^ 2) z := fun z hz =>
    (differentiableAt_const _).add (hz.pow 2)
  have hw0 : 1 + tipS A 0 ^ 2 = ((1 + A : ℝ) : ℂ) := by
    rw [hS0]; push_cast; rw [← Complex.ofReal_pow, Real.sq_sqrt hA.le]
  have hwc : ContinuousAt (fun z : ℂ => 1 + tipS A z ^ 2) 0 := continuousAt_const.add (hsc.pow 2)
  have hws : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + tipS A z ^ 2 ∈ Complex.slitPlane :=
    hwc.eventually (hopen.mem_nhds (by beta_reduce; rw [hw0]; exact hslit _ (by linarith)))
  have hT0 : tipT A 0 = ((√(1 + A) : ℝ) : ℂ) := by
    unfold tipT; rw [hw0, csqrt_ofReal (by linarith)]
  have ht_diff : ∀ z : ℂ, DifferentiableAt ℂ (tipS A) z → 1 + tipS A z ^ 2 ∈ Complex.slitPlane →
      DifferentiableAt ℂ (tipT A) z := fun z h1 h2 => csqrt_differentiableAt (hw_diff z h1) h2
  have htc : ContinuousAt (tipT A) 0 :=
    (ht_diff 0 (hs_diff 0 (by simp) (by beta_reduce; rw [hq0]; exact hslit A hA)) (by beta_reduce; rw [hw0]; exact hslit _ (by linarith))).continuousAt
  -- stage y
  have hY0 : tipY A 0 = ((√A + √(1 + A) : ℝ) : ℂ) := by
    unfold tipY; rw [hS0, hT0]; rw [Complex.ofReal_add]
  have hyc : ContinuousAt (tipY A) 0 := hsc.add htc
  have hys : ∀ᶠ z in 𝓝 (0 : ℂ), tipY A z ∈ Complex.slitPlane :=
    hyc.eventually (hopen.mem_nhds (by
      rw [hY0]; exact hslit _ (by have := Real.sqrt_pos.2 hA; have := Real.sqrt_pos.2 (by linarith : 0 < 1 + A); positivity)))
  have hy_diff : ∀ z : ℂ, DifferentiableAt ℂ (tipS A) z → DifferentiableAt ℂ (tipT A) z →
      DifferentiableAt ℂ (tipY A) z := fun z h1 h2 => h1.add h2
  have hx_diff : ∀ z : ℂ, DifferentiableAt ℂ (tipY A) z → tipY A z ∈ Complex.slitPlane →
      DifferentiableAt ℂ (tipX A) z := fun z h1 h2 => (h1.clog h2).div_const _
  have hy0pos : 0 < √A + √(1 + A) := by
    have := Real.sqrt_pos.2 hA; have := Real.sqrt_pos.2 (by linarith : 0 < 1 + A); positivity
  have hd0 : DifferentiableAt ℂ (tipS A) 0 := hs_diff 0 (by simp) (by beta_reduce; rw [hq0]; exact hslit A hA)
  have hdT0 : DifferentiableAt ℂ (tipT A) 0 :=
    ht_diff 0 hd0 (by beta_reduce; rw [hw0]; exact hslit _ (by linarith))
  have hxc : ContinuousAt (tipX A) 0 :=
    (hx_diff 0 (hy_diff 0 hd0 hdT0) (by beta_reduce; rw [hY0]; exact hslit _ hy0pos)).continuousAt
  have hX0 : tipX A 0 = ((Real.log (√A + √(1 + A)) / π : ℝ) : ℂ) := by
    unfold tipX; rw [hY0, ← Complex.ofReal_log hy0pos.le, ← Complex.ofReal_div]
  have hxpos : 0 < Real.log (√A + √(1 + A)) / π := by
    refine div_pos (Real.log_pos ?_) Real.pi_pos
    have h1 : 1 < √(1 + A) := by
      exact (Real.lt_sqrt (by norm_num)).2 (by nlinarith)
    have := Real.sqrt_nonneg A
    linarith
  -- stage m
  have hm0 : tipX A 0 ^ 2 + Δ = (((Real.log (√A + √(1 + A)) / π) ^ 2 + Δ : ℝ) : ℂ) := by
    rw [hX0]; push_cast; rfl
  have hmc : ContinuousAt (fun z : ℂ => tipX A z ^ 2 + Δ) 0 := (hxc.pow 2).add continuousAt_const
  have hms : ∀ᶠ z in 𝓝 (0 : ℂ), tipX A z ^ 2 + Δ ∈ Complex.slitPlane :=
    hmc.eventually (hopen.mem_nhds (by beta_reduce; rw [hm0]; exact hslit _ (by positivity)))
  filter_upwards [hz1, hqs, hws, hys, hms] with z h1 h2 h3 h4 h5
  have d1 := hs_diff z h1 h2
  have d2 := ht_diff z d1 h3
  have d3 := hx_diff z (hy_diff z d1 d2) h4
  have d4 : DifferentiableAt ℂ (fun z : ℂ => tipX A z ^ 2 + Δ) z := (d3.pow 2).add (differentiableAt_const _)
  have d5 : DifferentiableAt ℂ (fun z : ℂ => csqrt (tipX A z ^ 2 + Δ)) z := csqrt_differentiableAt d4 h5
  unfold tipG
  exact (differentiableAt_const _).mul (d5.add d3)


lemma one_add_sq_ne_zero' {z : ℂ} (hz : 0 < z.re) : 1 + z ^ 2 ≠ 0 := by
  have h2 : 1 + z * I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this; linarith
  have : 1 + z ^ 2 = (1 + z * I) * (1 - z * I) := by ring_nf; simp [Complex.I_sq]
  rw [this]; exact mul_ne_zero h2 (one_sub_mul_I_ne_zero hz)

lemma arctan_add_arctan_inv {z : ℂ} (hz : 0 < z.re) :
    Complex.arctan z + Complex.arctan z⁻¹ = π / 2 := by
  let S : Set ℂ := {z | 0 < z.re}
  have hSo : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hSc : IsPreconnected S := (convex_halfSpace_re_gt 0).isPreconnected
  have hw0 : ∀ w ∈ S, w ≠ 0 := fun w hw h => by simp [h, S] at hw
  have hre_inv : ∀ w ∈ S, 0 < (w⁻¹).re := fun w hw => by
    rw [Complex.inv_re]; exact div_pos hw (Complex.normSq_pos.2 (hw0 w hw))
  have hderiv : ∀ w ∈ S, HasDerivAt (fun w : ℂ => Complex.arctan w + Complex.arctan w⁻¹) 0 w := by
    intro w hw
    have h1 := hasDerivAt_arctan hw
    have h2 := (hasDerivAt_arctan (hre_inv w hw)).comp w (hasDerivAt_inv (hw0 w hw))
    refine (h1.add h2).congr_deriv ?_
    have h3 := one_add_sq_ne_zero' hw
    have h4 := hw0 w hw
    have h5 : 1 + w⁻¹ ^ 2 = (w ^ 2 + 1) / w ^ 2 := by field_simp
    rw [h5]
    have : w ^ 2 + 1 ≠ 0 := by rwa [add_comm]
    field_simp
    ring_nf
  have h1 : (1 : ℂ) ∈ S := by simp [S]
  have h := hSo.is_const_of_deriv_eq_zero hSc
    (fun w hw => (hderiv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hderiv w hw).deriv) hz h1
  beta_reduce at h
  rw [h, inv_one, ← Complex.ofReal_one, ← Complex.ofReal_arctan, Real.arctan_one]
  push_cast; ring

/-- Folded Poisson identity: `∫₀¹ ζ/(ζ²+v²) dv = arctan(1/ζ)` for `Re ζ > 0`. -/
lemma integral_folded_eq_arctan_inv {ζ : ℂ} (hζ : 0 < ζ.re) :
    ∫ v in Ioo (0 : ℝ) 1, ζ / (ζ ^ 2 + (v : ℂ) ^ 2) = Complex.arctan ζ⁻¹ := by
  have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζ
  have hre : ∀ v : ℝ, 0 < v → 0 < ((v : ℂ) * ζ⁻¹).re := fun v hv => by
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.inv_re,
      Complex.inv_im]
    exact mul_pos hv (div_pos hζ (Complex.normSq_pos.2 hζ0))
  have hden : ∀ v : ℝ, ζ ^ 2 + (v : ℂ) ^ 2 ≠ 0 := fun v h => by
    have e : ζ ^ 2 + (v : ℂ) ^ 2 = (ζ + v * I) * (ζ - v * I) := by ring_nf; simp [Complex.I_sq]
    rw [e] at h
    rcases mul_eq_zero.1 h with h1 | h1 <;>
      (have := congrArg Complex.re h1; simp at this; linarith)
  have hF : ∀ v : ℝ, 0 < v → HasDerivAt (fun v : ℝ => Complex.arctan ((v : ℂ) * ζ⁻¹))
      (ζ / (ζ ^ 2 + (v : ℂ) ^ 2)) v := by
    intro v hv
    have h0 : HasDerivAt (fun u : ℂ => u * ζ⁻¹) ζ⁻¹ (v : ℂ) := by
      simpa using (hasDerivAt_id (v : ℂ)).mul_const ζ⁻¹
    have h1 := (hasDerivAt_arctan (hre v hv)).comp (v : ℂ) h0
    have h2 := h1.comp_ofReal
    refine h2.congr_deriv ?_
    have h3 := hden v
    have h5 : 1 + ((v : ℂ) * ζ⁻¹) ^ 2 = (ζ ^ 2 + (v : ℂ) ^ 2) / ζ ^ 2 := by field_simp
    rw [h5]
    field_simp
  have hcont : ContinuousOn (fun v : ℝ => Complex.arctan ((v : ℂ) * ζ⁻¹)) (Icc 0 1) := by
    intro v hv
    rcases hv.1.eq_or_lt with h0 | hpos
    · have hd : DifferentiableAt ℂ Complex.arctan ((fun v : ℝ => (v : ℂ) * ζ⁻¹) v) :=
        differentiableAt_arctan_of_norm_lt_one (by rw [← h0]; simp)
      have hc : ContinuousAt (fun v : ℝ => (v : ℂ) * ζ⁻¹) v := by fun_prop
      exact (ContinuousAt.comp (g := Complex.arctan) (f := fun v : ℝ => (v : ℂ) * ζ⁻¹)
        hd.continuousAt hc).continuousWithinAt
    · exact (hF v hpos).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun v : ℝ => ζ / (ζ ^ 2 + (v : ℂ) ^ 2)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ContinuousOn.div continuousOn_const (by fun_prop) (fun v _ => hden v)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont
      (fun v hv => hF v hv.1) hint]
  simp [Complex.arctan]

/-- Folded Poisson identity: `∫₀¹ ζ/(ζ²+v²) dv + arctan ζ = π/2` for `Re ζ > 0`. -/
lemma integral_folded_add_arctan {ζ : ℂ} (hζ : 0 < ζ.re) :
    (∫ v in Ioo (0 : ℝ) 1, ζ / (ζ ^ 2 + (v : ℂ) ^ 2)) + Complex.arctan ζ = π / 2 := by
  rw [integral_folded_eq_arctan_inv hζ, add_comm]
  exact arctan_add_arctan_inv hζ

/-- The slit function `f(v) = 12 L_Δ(x(v; A))` of the paper. -/
noncomputable def tipF (A Δ : ℝ) (v : ℝ) : ℝ := 12 * spinL Δ (slitX A v)

/-- The holomorphic exponent `L_Δ(b) = (π/3)(√(b²+Δ) + b)` (principal root) for `Re b > 0`. -/
noncomputable def spinLC (Δ : ℝ) (b : ℂ) : ℂ := (π / 3 : ℂ) * (csqrt (b ^ 2 + (Δ : ℂ)) + b)

lemma tipF_eq {A Δ : ℝ} {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    tipF A Δ v = 4 * π * (√(slitX A v ^ 2 + Δ) + slitX A v) := by
  unfold tipF spinL
  rw [abs_of_nonneg (slitX_nonneg_of_mem (A := A) (v := v))]
  ring

lemma integrableOn_folded {ζ : ℂ} (hζ : 0 < ζ.re) :
    IntegrableOn (fun v : ℝ => ζ / (ζ ^ 2 + (v : ℂ) ^ 2)) (Ioo 0 1) := by
  have hden : ∀ v : ℝ, ζ ^ 2 + (v : ℂ) ^ 2 ≠ 0 := fun v h => by
    have e : ζ ^ 2 + (v : ℂ) ^ 2 = (ζ + v * I) * (ζ - v * I) := by ring_nf; simp [Complex.I_sq]
    rw [e] at h
    rcases mul_eq_zero.1 h with h1 | h1 <;>
      (have := congrArg Complex.re h1; simp at this; linarith)
  rw [← integrableOn_Icc_iff_integrableOn_Ioo]
  refine ContinuousOn.integrableOn_Icc ?_
  exact ContinuousOn.div continuousOn_const (by fun_prop) (fun v _ => hden v)

/-- Complex form of `eq:L29a`'s first claim: for `Re ζ > 0`, `|ζ| < 1`,
`𝒲(ζ) = f(iζ) + 12 · U_orig(ζ)` where `f(iζ) = G(-ζ²)` and `U_orig` is the folded Poisson
potential `uOrigHolo`. -/
theorem tipW_eq_G_add_uOrigHolo {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) {ζ : ℂ}
    (hζ : 0 < ζ.re) (hn : ‖ζ‖ < 1) :
    tipW (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ) ζ =
      tipG (aOfBt bt) Δ (-ζ ^ 2) + 12 * uOrigHolo bt Δ ζ := by
  set A := aOfBt bt with hA
  set Gz := tipG A Δ (-ζ ^ 2) with hGz
  have hden : ∀ v : ℝ, ζ ^ 2 + (v : ℂ) ^ 2 ≠ 0 := fun v h => by
    have e : ζ ^ 2 + (v : ℂ) ^ 2 = (ζ + v * I) * (ζ - v * I) := by ring_nf; simp [Complex.I_sq]
    rw [e] at h
    rcases mul_eq_zero.1 h with h1 | h1 <;>
      (have := congrArg Complex.re h1; simp at this; linarith)
  have hUint := uOrigHolo_integrand_integrableOn (bt := bt) hΔ hζ
  have hFint : IntegrableOn (fun v : ℝ => ((tipF A Δ v : ℝ) : ℂ) * (ζ / (ζ ^ 2 + (v : ℂ) ^ 2)))
      (Ioo 0 1) := by
    refine IntegrableOn.congr_fun (hUint.const_mul (12 : ℂ)) (fun v _ => ?_) measurableSet_Ioo
    unfold tipF; push_cast; ring
  have hfold := integrableOn_folded hζ
  have hint : ∫ v in Ioo (0 : ℝ) 1, (((tipF A Δ v : ℝ) : ℂ) - Gz) / ((v : ℂ) ^ 2 + ζ ^ 2) * ζ =
      (∫ v in Ioo (0 : ℝ) 1, ((tipF A Δ v : ℝ) : ℂ) * (ζ / (ζ ^ 2 + (v : ℂ) ^ 2))) -
        Gz * ∫ v in Ioo (0 : ℝ) 1, ζ / (ζ ^ 2 + (v : ℂ) ^ 2) := by
    rw [← integral_const_mul, ← integral_sub hFint (hfold.const_mul Gz)]
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
    have := hden v
    have h2 : (v : ℂ) ^ 2 + ζ ^ 2 ≠ 0 := by rwa [add_comm]
    field_simp
    ring
  have hU : 12 * uOrigHolo bt Δ ζ =
      -(2 / π : ℂ) * ∫ v in Ioo (0 : ℝ) 1, ((tipF A Δ v : ℝ) : ℂ) * (ζ / (ζ ^ 2 + (v : ℂ) ^ 2)) := by
    unfold uOrigHolo
    rw [← hA, mul_left_comm, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
    unfold tipF; push_cast; ring
  have hfold2 := integral_folded_add_arctan hζ
  unfold tipW
  have e : ζ * ∫ v in Ioo (0 : ℝ) 1, (((tipF A Δ v : ℝ) : ℂ) - Gz) / ((v : ℂ) ^ 2 + ζ ^ 2) =
      ∫ v in Ioo (0 : ℝ) 1, (((tipF A Δ v : ℝ) : ℂ) - Gz) / ((v : ℂ) ^ 2 + ζ ^ 2) * ζ := by
    rw [mul_comm, ← integral_mul_const]
  rw [e, hint, hU]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hI : ∫ v in Ioo (0 : ℝ) 1, ζ / (ζ ^ 2 + (v : ℂ) ^ 2) = (π : ℂ) / 2 - Complex.arctan ζ := by
    linear_combination hfold2
  rw [hI]
  field_simp
  ring

/-- The concrete slit data satisfies the hypotheses of the abstract tip expansion for some
`(r, M, N)` (depending on `b_t`, `Δ`). -/
theorem exists_tipHyp_of_A {A Δ : ℝ} (hA : 0 < A) (hΔ : 0 ≤ Δ) :
    ∃ r M N : ℝ, TipHyp (tipG A Δ) (tipF A Δ) r M N := by
  obtain ⟨ε, hε, hdiff⟩ := Metric.eventually_nhds_iff.1 (tipG_eventually_diff hA hΔ)
  set r := min (1 / 2 : ℝ) (√(ε / 8)) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (Real.sqrt_pos.2 (by positivity))
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hr2 : r ^ 2 ≤ ε / 8 := by
    calc r ^ 2 ≤ (√(ε / 8)) ^ 2 := by
          gcongr; exact min_le_right _ _
      _ = ε / 8 := Real.sq_sqrt (by positivity)
  have hsub : closedBall (0 : ℂ) (ε / 2) ⊆ ball 0 ε := closedBall_subset_ball (by linarith)
  have hcont : ContinuousOn (tipG A Δ) (closedBall 0 (ε / 2)) := fun z hz =>
    (hdiff (by simpa using hsub hz)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (ε / 2)).exists_bound_of_continuousOn hcont
  have hball : ball (0 : ℂ) (4 * r ^ 2) ⊆ closedBall 0 (ε / 2) := by
    refine ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)
    linarith
  refine ⟨r, M, ∫ v in Ioo (0 : ℝ) 1, |tipF A Δ v|, ?_⟩
  refine ⟨hr0, hr1, ?_, fun z hz => hM z (hball hz), ?_, le_rfl, ?_⟩
  · intro z hz
    exact (hdiff (by simpa using hsub (hball hz))).differentiableWithinAt
  · unfold tipF
    exact (spinL_slitX_integrableOn hA.le hΔ).const_mul 12
  · intro v hv
    have hv1 : v < 1 := lt_of_le_of_lt (hv.2.trans (min_le_left _ _)) (by norm_num)
    rw [tipG_real hA.le hΔ hv.1.le hv1, tipF_eq hv.1.le hv1]

theorem exists_tipHyp {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    ∃ r M N : ℝ, TipHyp (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ) r M N :=
  exists_tipHyp_of_A (aOfBt_pos hbt) hΔ

/-- **`eq:L29a`, first claim.**  On the chart `ζ = ζ_{b_t}(b)`, `Re b > 0`, `|ζ| < 1`:
`𝒲(ζ) = 12 (L_Δ(b) + U_orig(b))` (complex identity), hence
`12 (U_orig(b) + Re L_Δ(b)) = Re 𝒲(ζ_{b_t}(b))`. -/
theorem tipW_zetaB_eq {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) {b : ℂ} (hb : b ∈ slitStrip bt)
    (hre : 0 < b.re) (hn : ‖zetaB (aOfBt bt) b‖ < 1) :
    tipW (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ) (zetaB (aOfBt bt) b) =
      12 * (spinLC Δ b + uOrigB bt Δ b) := by
  have hζ := zetaB_re_pos hbt hb
  rw [tipW_eq_G_add_uOrigHolo hbt hΔ hζ hn]
  unfold tipG spinLC uOrigB
  rw [tipX_zetaB hb hre]
  ring

theorem twelve_uOrig_add_re_spinLC {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) {b : ℂ}
    (hb : b ∈ slitStrip bt) (hre : 0 < b.re) (hn : ‖zetaB (aOfBt bt) b‖ < 1) :
    12 * (uOrig bt Δ b + (spinLC Δ b).re) =
      (tipW (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ) (zetaB (aOfBt bt) b)).re := by
  rw [tipW_zetaB_eq hbt hΔ hb hre hn]
  unfold uOrig
  simp only [Complex.mul_re, Complex.add_re]
  norm_num
  ring

/-- `W'(0)`-coefficient: `c₁ = 12 C₁^orig(b_t, Δ)` (`eq:L29a`). -/
theorem tipC1_eq {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    tipC1 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ) = ((12 * szC1 bt Δ : ℝ) : ℂ) := by
  have hA : 0 < aOfBt bt := aOfBt_pos hbt
  have hG0 : tipG (aOfBt bt) Δ 0 = ((12 * spinL Δ bt : ℝ) : ℂ) := by
    have h := tipG_real hA.le hΔ (le_refl (0 : ℝ)) zero_lt_one
    simp only [Complex.ofReal_zero] at h
    rw [show ((0 : ℂ)) ^ 2 = 0 by norm_num] at h
    rw [h, slitX_zero_eq hbt.le]
    unfold spinL
    rw [abs_of_pos hbt]
    push_cast; ring_nf
  have hI0 : tipI0 (tipG (aOfBt bt) Δ) (tipF (aOfBt bt) Δ) =
      ((12 * ∫ v in Ioo (0 : ℝ) 1, (spinL Δ (slitX (aOfBt bt) v) - spinL Δ bt) / v ^ 2 : ℝ) : ℂ) := by
    unfold tipI0
    have hc : ((12 * ∫ v in Ioo (0 : ℝ) 1, (spinL Δ (slitX (aOfBt bt) v) - spinL Δ bt) / v ^ 2 : ℝ) : ℂ) =
        12 * ∫ v in Ioo (0 : ℝ) 1,
          (((spinL Δ (slitX (aOfBt bt) v) - spinL Δ bt) / v ^ 2 : ℝ) : ℂ) := by
      rw [integral_complex_ofReal]; push_cast; ring
    rw [hG0, hc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    unfold tipF
    push_cast
    ring
  unfold tipC1
  rw [hG0, hI0]
  have hkey := integral_spinL_slitX_sub_div_sq_eq hbt hΔ
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have : ((12 * szC1 bt Δ : ℝ) : ℂ) = (2 / π : ℂ) * (((12 * spinL Δ bt : ℝ) : ℂ) -
      ((12 * ∫ v in Ioo (0 : ℝ) 1, (spinL Δ (slitX (aOfBt bt) v) - spinL Δ bt) / v ^ 2 : ℝ) : ℂ)) := by
    have h2 : (szC1 bt Δ : ℝ) = 2 / π * (spinL Δ bt - ∫ v in Ioo (0 : ℝ) 1,
        (spinL Δ (slitX (aOfBt bt) v) - spinL Δ bt) / v ^ 2) := by
      rw [hkey]; field_simp
    rw [h2]; push_cast; ring
  exact this.symm

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.integral_folded_add_arctan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_folded_add_arctan

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.exists_tipHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_tipHyp

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tipW_zetaB_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipW_zetaB_eq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.twelve_uOrig_add_re_spinLC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twelve_uOrig_add_re_spinLC

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tipC1_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipC1_eq

end FormalResearch.ModularBootstrap.Spin.SpinZ
