module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZTipSlit

/-!
# SPIN-Z Part L (L3b): real parameter estimates for the slit function `f = tipF`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, "The two tip expansions":
"for `r_0 ≤ v < 1`, ... the real derivatives of `f` in `(A, Δ)` are uniformly bounded there
(`x ≥ b_t`, `∂_A x = 1/(2π √((A+v²)(1+A)))`)".

Here: monotonicity of `f_{A,Δ}(v)` in `(A, Δ)`, and the Lipschitz bound
`|f_{A,Δ}(v) - f_{1,0}(v)| ≤ L (|A - 1| + Δ)` uniformly in `v ∈ [0, 1)` for `A ≥ 1/2`, `Δ ≥ 0`
(from `∂_A slitX = 1/(2π(1-v²)√u √(1+u)) ≤ 1/(2π (A+v²))`, `u = (A+v²)/(1-v²)`).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

lemma tipUnif_slitX_mono_A {A A' v : ℝ} (_hA : 0 ≤ A) (hAA : A ≤ A') (hv1 : v < 1) (hv0 : 0 ≤ v) :
    slitX A v ≤ slitX A' v := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  unfold slitX
  refine div_le_div_of_nonneg_right (Real.arsinh_le_arsinh.mpr (Real.sqrt_le_sqrt ?_)) Real.pi_pos.le
  exact div_le_div_of_nonneg_right (by linarith) h1v.le

/-- Lower bound `slitX A v ≥ arsinh(√(1/2))/π` for `A ≥ 1/2`. -/
lemma slitX_ge_const {A v : ℝ} (hA : 1 / 2 ≤ A) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    Real.arsinh (√(1 / 2)) / π ≤ slitX A v := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  unfold slitX
  refine div_le_div_of_nonneg_right (Real.arsinh_le_arsinh.mpr (Real.sqrt_le_sqrt ?_)) Real.pi_pos.le
  rw [le_div_iff₀ h1v]
  nlinarith [sq_nonneg v]

lemma arsinh_sqrt_half_pos : 0 < Real.arsinh (√(1 / 2)) :=
  Real.arsinh_pos_iff.2 (Real.sqrt_pos.2 (by norm_num))

lemma hasDerivAt_slitX_A {A v : ℝ} (hAv : 0 < A + v ^ 2) (hv1 : v < 1) (hv0 : 0 ≤ v) :
    HasDerivAt (fun a : ℝ => slitX a v)
      (((√(1 + ((A + v ^ 2) / (1 - v ^ 2))))⁻¹ *
        ((1 / (1 - v ^ 2)) / (2 * √((A + v ^ 2) / (1 - v ^ 2)))) ) / π) A := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have hu : (A + v ^ 2) / (1 - v ^ 2) ≠ 0 := (div_pos hAv h1v).ne'
  have h1 : HasDerivAt (fun a : ℝ => (a + v ^ 2) / (1 - v ^ 2)) (1 / (1 - v ^ 2)) A :=
    ((hasDerivAt_id A).add_const (v ^ 2)).div_const _
  have h2 := h1.sqrt hu
  have h3 := h2.arsinh
  have h4 := h3.div_const π
  unfold slitX
  convert h4 using 2
  have hs : (√((A + v ^ 2) / (1 - v ^ 2))) ^ 2 = (A + v ^ 2) / (1 - v ^ 2) :=
    Real.sq_sqrt (div_pos hAv h1v).le
  rw [hs, smul_eq_mul]

lemma norm_deriv_slitX_A_le {A v : ℝ} (hA : 1 / 2 ≤ A) (hv1 : v < 1) (hv0 : 0 ≤ v) :
    ‖deriv (fun a : ℝ => slitX a v) A‖ ≤ 1 / π := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have hAv : 0 < A + v ^ 2 := by positivity
  rw [(hasDerivAt_slitX_A hAv hv1 hv0).deriv]
  set u := (A + v ^ 2) / (1 - v ^ 2) with hu
  have hu0 : 0 < u := div_pos hAv h1v
  have hu1 : 1 / 2 ≤ u := by
    rw [hu, le_div_iff₀ h1v]; nlinarith [sq_nonneg v]
  have hs0 : 0 < √u := Real.sqrt_pos.2 hu0
  have hsq : √u ^ 2 = u := Real.sq_sqrt hu0.le
  have hle : √u ≤ √(1 + u) := Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 < √(1 + u) := Real.sqrt_pos.2 (by linarith)
  have hval : 0 ≤ (√(1 + u))⁻¹ * ((1 / (1 - v ^ 2)) / (2 * √u)) / π := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hval]
  rw [div_le_div_iff_of_pos_right Real.pi_pos]
  -- (√(1+u))⁻¹ ≤ (√u)⁻¹ and 1/(1-v²) ≤ ... : value ≤ 1/(2 u (1-v²)) = 1/(2(A+v²)) ≤ 1
  have hinv : (√(1 + u))⁻¹ ≤ (√u)⁻¹ := inv_anti₀ hs0 hle
  have hb : (√(1 + u))⁻¹ * ((1 / (1 - v ^ 2)) / (2 * √u)) ≤
      (√u)⁻¹ * ((1 / (1 - v ^ 2)) / (2 * √u)) := by
    gcongr
  refine hb.trans ?_
  have : (√u)⁻¹ * ((1 / (1 - v ^ 2)) / (2 * √u)) = 1 / (2 * (A + v ^ 2)) := by
    field_simp
    rw [hsq, hu]
    field_simp
  rw [this, div_le_one (by positivity)]
  nlinarith [sq_nonneg v]

/-- `|x_A(v) - x_{A'}(v)| ≤ |A - A'| / π` for `A, A' ≥ 1/2`, `0 ≤ v < 1`. -/
lemma abs_slitX_sub_le {A A' v : ℝ} (hA : 1 / 2 ≤ A) (hA' : 1 / 2 ≤ A') (hv0 : 0 ≤ v) (hv1 : v < 1) :
    |slitX A v - slitX A' v| ≤ |A - A'| / π := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have hd : ∀ a ∈ Ici (1 / 2 : ℝ), DifferentiableAt ℝ (fun a : ℝ => slitX a v) a := fun a ha =>
    (hasDerivAt_slitX_A (by have : (1 / 2 : ℝ) ≤ a := ha; positivity) hv1 hv0).differentiableAt
  have := (convex_Ici (1 / 2 : ℝ)).norm_image_sub_le_of_norm_deriv_le hd
    (fun a ha => norm_deriv_slitX_A_le ha hv1 hv0) hA' hA
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  calc |slitX A v - slitX A' v| ≤ 1 / π * |A - A'| := this
    _ = |A - A'| / π := by ring

/-- `f_{A,Δ}(v)` is nonnegative and monotone in `(A, Δ)`. -/
lemma tipF_nonneg {A Δ v : ℝ} (_hΔ : 0 ≤ Δ) (hv0 : 0 ≤ v) (hv1 : v < 1) : 0 ≤ tipF A Δ v := by
  rw [tipF_eq hv0 hv1]
  have := slitX_nonneg_of_mem (A := A) (v := v)
  positivity

lemma tipF_mono {A A' Δ Δ' v : ℝ} (hA : 0 ≤ A) (hAA : A ≤ A') (_hΔ : 0 ≤ Δ) (hΔΔ : Δ ≤ Δ')
    (hv0 : 0 ≤ v) (hv1 : v < 1) : tipF A Δ v ≤ tipF A' Δ' v := by
  rw [tipF_eq hv0 hv1, tipF_eq hv0 hv1]
  have hx := tipUnif_slitX_mono_A hA hAA hv1 hv0
  have hx0 := slitX_nonneg_of_mem (A := A) (v := v)
  have h1 : √(slitX A v ^ 2 + Δ) ≤ √(slitX A' v ^ 2 + Δ') :=
    Real.sqrt_le_sqrt (by nlinarith)
  have := Real.pi_pos
  nlinarith

/-- **Real parameter Lipschitz bound** for the slit function:
`|f_{A,Δ}(v) - f_{1,0}(v)| ≤ L (|A - 1| + Δ)` for `A ≥ 1/2`, `Δ ≥ 0`, `v ∈ [0, 1)`. -/
theorem tipF_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ {A Δ v : ℝ}, 1 / 2 ≤ A → 0 ≤ Δ → 0 ≤ v → v < 1 →
    |tipF A Δ v - tipF 1 0 v| ≤ L * (|A - 1| + Δ) := by
  set c0 := Real.arsinh (√(1 / 2)) / π with hc0
  have hc0pos : 0 < c0 := div_pos arsinh_sqrt_half_pos Real.pi_pos
  have hpi := Real.pi_pos
  refine ⟨4 * π * (1 / (2 * c0) + 2 / π), by positivity, ?_⟩
  intro A Δ v hA hΔ hv0 hv1
  have hxA : c0 ≤ slitX A v := slitX_ge_const hA hv0 hv1
  have hx1 : c0 ≤ slitX 1 v := slitX_ge_const (by norm_num) hv0 hv1
  set x := slitX A v with hx
  set x' := slitX 1 v with hx'
  have hxx : |x - x'| ≤ |A - 1| / π := abs_slitX_sub_le hA (by norm_num) hv0 hv1
  rw [tipF_eq hv0 hv1, tipF_eq hv0 hv1]
  have hxpos : 0 < x := lt_of_lt_of_le hc0pos hxA
  have hsq : x ≤ √(x ^ 2 + Δ) := by
    calc x = √(x ^ 2) := (Real.sqrt_sq hxpos.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have hroot0 : √(x ^ 2 + 0) = x := by simpa using Real.sqrt_sq hxpos.le
  have hroot1 : √(x' ^ 2 + 0) = x' := by simpa using Real.sqrt_sq (hc0pos.le.trans hx1)
  rw [hroot1]
  -- √(x²+Δ) - x = Δ / (√(x²+Δ) + x) ≤ Δ / (2 c0)
  have hdiff : √(x ^ 2 + Δ) - x ≤ Δ / (2 * c0) := by
    have hpos : 0 < √(x ^ 2 + Δ) + x := by linarith
    have heq : √(x ^ 2 + Δ) - x = Δ / (√(x ^ 2 + Δ) + x) := by
      rw [eq_div_iff hpos.ne']
      have := Real.sq_sqrt (show 0 ≤ x ^ 2 + Δ by positivity)
      nlinarith
    rw [heq]
    exact div_le_div_of_nonneg_left hΔ (by positivity) (by linarith)
  have hd0 : 0 ≤ √(x ^ 2 + Δ) - x := by linarith
  have key : |4 * π * (√(x ^ 2 + Δ) + x) - 4 * π * (x' + x')| ≤
      4 * π * (Δ / (2 * c0) + 2 * (|A - 1| / π)) := by
    have e : 4 * π * (√(x ^ 2 + Δ) + x) - 4 * π * (x' + x') =
        4 * π * ((√(x ^ 2 + Δ) - x) + 2 * (x - x')) := by ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 4 * π)]
    gcongr
    calc |(√(x ^ 2 + Δ) - x) + 2 * (x - x')| ≤ |√(x ^ 2 + Δ) - x| + |2 * (x - x')| := abs_add_le _ _
      _ ≤ Δ / (2 * c0) + 2 * (|A - 1| / π) := by
          rw [abs_of_nonneg hd0, abs_mul, abs_two]
          have := mul_le_mul_of_nonneg_left hxx (by norm_num : (0 : ℝ) ≤ 2)
          linarith
  refine key.trans ?_
  have e2 : 4 * π * (Δ / (2 * c0) + 2 * (|A - 1| / π)) =
      4 * π * (1 / (2 * c0)) * Δ + 8 * |A - 1| := by
    field_simp
    ring
  have e3 : 4 * π * (1 / (2 * c0) + 2 / π) * (|A - 1| + Δ) =
      4 * π * (1 / (2 * c0)) * Δ + 8 * |A - 1| + (4 * π * (1 / (2 * c0)) * |A - 1| + 8 * Δ) := by
    field_simp
    ring
  rw [e2, e3]
  have : 0 ≤ 4 * π * (1 / (2 * c0)) * |A - 1| + 8 * Δ := by positivity
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tipF_lip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tipF_lip

end FormalResearch.ModularBootstrap.Spin.SpinZ
