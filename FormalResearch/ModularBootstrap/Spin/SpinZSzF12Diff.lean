module

public import FormalResearch.ModularBootstrap.Spin.SpinZTipDeriv
public import FormalResearch.ModularBootstrap.Spin.SpinZD0Identity

/-!
# SPIN-Z: differentiability of `szF12 κ` (`isl:eq-F21`, `spinnotes:K4a`)

Paper II `CFT/modular_bootstrap/paper/spinning_integer_exact_slope.tex`, Lemma K.4a
(`spinnotes:K4a`) and `spinning_integer_poincare.tex` (`isl:eq-F21`): for every `κ > 0`, the tip
function
`szF12 κ Δ = 12 C_1(b_t(κ, Δ), Δ) = (16 / π) log sinh(π b_t) + (8 / π) ∫_0^∞ (1 - x/√(x² + Δ)) ds`
(with `b_t = √((κ - 2Δ)/4)` and `x(s; b_t) = arsinh(sinh(π b_t) cosh s) / π`) is differentiable
on the open interval `(-κ/2, κ/2)`, which contains `[0, κ/2)`.

Since `x(s; b_t) ≥ b_t` for all `s`, we have `x² + Δ ≥ b_t² + Δ = (κ + 2Δ)/4 > 0` on
`(-κ/2, κ/2)`. On any compact subinterval `[a, b] ⊂ (-κ/2, κ/2)`, `b_t` is bounded below by
`b_min > 0`, `x² + Δ ≥ c x²` for a uniform `c > 0`, and `∂_Δ x = -coth(π b_t) tanh(π x) / (4 b_t)`
is uniformly bounded, so both the integrand `1 - x/√(x² + Δ) = Δ / (√(x² + Δ)(√(x² + Δ) + x))`
and its `Δ`-derivative `(x/2 - Δ ∂_Δ x) / (x² + Δ)^{3/2}` are dominated by a constant multiple of
`1 / szX b_min s ^ 2` (already integrable on `(0, ∞)` by `inv_szX_sq_integrableOn`).

Dominated differentiation under the integral (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`)
gives `HasDerivAt (szF12 κ) (szF12Deriv κ Δ) Δ` on `(-κ/2, κ/2)`. Specialising to `κ = kappaStar`
at `Δ = 0` and comparing with the one-sided derivative `hasDerivWithinAt_szF12_kappaStar_zero_szD0`
yields the two-sided derivative `HasDerivAt (szF12 kappaStar) szD0 0` and
`deriv (szF12 kappaStar) 0 = szD0`.
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Explicit derivative formulas (`eq:K30`, `spinnotes:K4a`) -/

/-- `∂_Δ x(s; b_t(κ, Δ)) = -coth(π b_t) tanh(π x) / (4 b_t)` (`eq:K30`). -/
noncomputable def szXDeriv (κ Δ s : ℝ) : ℝ :=
  -(Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ)) *
    Real.tanh (π * szX (btOf κ Δ) s) / (4 * btOf κ Δ)

/-- `∂_Δ (1 - x/√(x² + Δ)) = (x/2 - Δ ∂_Δ x) / (x² + Δ)^{3/2}` (`spinnotes:K4a`). -/
noncomputable def szPhiDeriv (κ Δ s : ℝ) : ℝ :=
  (szX (btOf κ Δ) s / 2 - Δ * szXDeriv κ Δ s) / √(szX (btOf κ Δ) s ^ 2 + Δ) ^ 3

/-- Explicit derivative `f_κ'(Δ)` of `szF12 κ` (`isl:eq-F21`, `spinnotes:K4a`):
`-4 coth(π b_t) / b_t + (8 / π) ∫_0^∞ szPhiDeriv κ Δ s ds`. -/
noncomputable def szF12Deriv (κ Δ : ℝ) : ℝ :=
  -4 * Real.cosh (π * btOf κ Δ) / (btOf κ Δ * Real.sinh (π * btOf κ Δ)) +
    8 / π * ∫ s in Ioi (0 : ℝ), szPhiDeriv κ Δ s

/-! ### Basic positivity and algebraic bounds on `(-κ/2, κ/2)` -/

lemma btOf_eq_sqrt {κ Δ : ℝ} (hΔ : Δ < κ / 2) :
    btOf κ Δ = √((κ - 2 * Δ) / 4) := by
  unfold btOf
  have hpos : 0 ≤ κ - 2 * Δ := by linarith
  rw [max_eq_right hpos]

lemma btOf_pos {κ Δ : ℝ} (hΔ : Δ < κ / 2) : 0 < btOf κ Δ := by
  rw [btOf_eq_sqrt hΔ]
  exact Real.sqrt_pos.2 (by linarith)

lemma btOf_sq_add_eq {κ Δ : ℝ} (hΔ : Δ < κ / 2) :
    btOf κ Δ ^ 2 + Δ = (κ + 2 * Δ) / 4 := by
  rw [btOf_eq_sqrt hΔ, Real.sq_sqrt (by linarith)]
  ring

lemma szX_zero_eq {bt : ℝ} (hbt : 0 < bt) : szX bt 0 = bt := by
  unfold szX
  rw [Real.cosh_zero, mul_one, Real.arsinh_sinh]
  field_simp [Real.pi_ne_zero]

lemma bt_le_szX {bt : ℝ} (hbt : 0 < bt) (s : ℝ) : bt ≤ szX bt s :=
  (szX_zero_eq hbt).symm.trans_le (szX_zero_le hbt s)

lemma szX_sq_add_pos {κ Δ : ℝ} (hΔ : Δ ∈ Ioo (-κ / 2) (κ / 2)) (s : ℝ) :
    0 < szX (btOf κ Δ) s ^ 2 + Δ := by
  have hbt : 0 < btOf κ Δ := btOf_pos hΔ.2
  have hle : btOf κ Δ ≤ szX (btOf κ Δ) s := bt_le_szX hbt s
  have hsq : btOf κ Δ ^ 2 ≤ szX (btOf κ Δ) s ^ 2 := by nlinarith
  have hsum : btOf κ Δ ^ 2 + Δ = (κ + 2 * Δ) / 4 := btOf_sq_add_eq hΔ.2
  linarith [hΔ.1]

/-- Uniform relative lower bound: for `a ∈ (-κ/2, κ/2)` and `Δ ∈ (a, κ/2)`,
`min 1 ((κ + 2a)/(κ - 2a)) * x² ≤ x² + Δ`. -/
lemma mul_szX_sq_le_add {κ a Δ : ℝ} (ha : -κ / 2 < a) (haΔ : a < Δ) (hΔ : Δ < κ / 2) (s : ℝ) :
    min 1 ((κ + 2 * a) / (κ - 2 * a)) * szX (btOf κ Δ) s ^ 2 ≤ szX (btOf κ Δ) s ^ 2 + Δ := by
  set x := szX (btOf κ Δ) s
  have hbt : 0 < btOf κ Δ := btOf_pos hΔ
  have hle : btOf κ Δ ≤ x := bt_le_szX hbt s
  have hx_pos : 0 < x := hbt.trans_le hle
  by_cases hΔ0 : 0 ≤ Δ
  · have hc : min 1 ((κ + 2 * a) / (κ - 2 * a)) ≤ 1 := min_le_left _ _
    nlinarith [sq_nonneg x]
  · have hΔneg : Δ < 0 := lt_of_not_ge hΔ0
    have hbt2 : btOf κ Δ ^ 2 = (κ - 2 * Δ) / 4 := by
      rw [btOf_eq_sqrt hΔ, Real.sq_sqrt (by linarith)]
    have hka_pos : 0 < κ + 2 * a := by linarith
    have hka_den : 0 < κ - 2 * a := by linarith
    have hkΔ_den : 0 < κ - 2 * Δ := by linarith
    have hratio : (κ + 2 * a) / (κ - 2 * a) ≤ (κ + 2 * Δ) / (κ - 2 * Δ) := by
      rw [div_le_div_iff₀ hka_den hkΔ_den]
      nlinarith
    have hc : min 1 ((κ + 2 * a) / (κ - 2 * a)) ≤ (κ + 2 * Δ) / (κ - 2 * Δ) :=
      (min_le_right _ _).trans hratio
    have hstep : (κ + 2 * Δ) / (κ - 2 * Δ) * x ^ 2 ≤ x ^ 2 + Δ := by
      have hx2 : (κ - 2 * Δ) / 4 ≤ x ^ 2 := by nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hkΔ_den]
      nlinarith
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg x)).trans hstep

/-- Rationalised form of `szPhi`, valid for all `Δ` (including negative `Δ`) with `x² + Δ > 0`. -/
lemma szPhi_eq_div {bt Δ s : ℝ} (hbt : 0 < bt) (hpos : 0 < szX bt s ^ 2 + Δ) :
    szPhi bt Δ s = Δ / (√(szX bt s ^ 2 + Δ) * (√(szX bt s ^ 2 + Δ) + szX bt s)) := by
  unfold szPhi
  set x := szX bt s
  have hx : 0 < x := szX_pos hbt s
  set u := √(x ^ 2 + Δ)
  have hu2 : u ^ 2 = x ^ 2 + Δ := Real.sq_sqrt hpos.le
  have hu : 0 < u := Real.sqrt_pos.2 hpos
  have hux : 0 < u + x := by positivity
  field_simp [hu.ne', hux.ne']
  nlinarith

/-! ### Pointwise derivatives with respect to `Δ` -/

lemma hasDerivAt_btOf {κ Δ : ℝ} (hΔ : Δ < κ / 2) :
    HasDerivAt (btOf κ) (-(1 / (4 * btOf κ Δ))) Δ := by
  have hpos : 0 < (κ - 2 * Δ) / 4 := by linarith
  have hlin : HasDerivAt (fun t : ℝ => (κ - 2 * t) / 4) (-(1 / 2)) Δ := by
    have h := (((hasDerivAt_const Δ κ).sub ((hasDerivAt_id Δ).const_mul 2)).div_const 4)
    refine h.congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun t : ℝ => √((κ - 2 * t) / 4))
      (-(1 / 2) / (2 * √((κ - 2 * Δ) / 4))) Δ :=
    hlin.sqrt hpos.ne'
  have hval : -(1 / 2) / (2 * √((κ - 2 * Δ) / 4)) = -(1 / (4 * btOf κ Δ)) := by
    rw [btOf_eq_sqrt hΔ]
    have hne : √((κ - 2 * Δ) / 4) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    field_simp [hne]
    ring
  rw [hval] at hsqrt
  refine hsqrt.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hΔ] with t ht
  exact btOf_eq_sqrt ht

lemma hasDerivAt_log_sinh_btOf {κ Δ : ℝ} (hΔ : Δ < κ / 2) :
    HasDerivAt (fun t : ℝ => 16 / π * Real.log (Real.sinh (π * btOf κ t)))
      (-4 * Real.cosh (π * btOf κ Δ) / (btOf κ Δ * Real.sinh (π * btOf κ Δ))) Δ := by
  have hbt : 0 < btOf κ Δ := btOf_pos hΔ
  have h1 : HasDerivAt (fun t : ℝ => π * btOf κ t)
      (π * -(1 / (4 * btOf κ Δ))) Δ :=
    (hasDerivAt_btOf hΔ).const_mul π
  have h2 : HasDerivAt (fun t : ℝ => Real.sinh (π * btOf κ t))
      (Real.cosh (π * btOf κ Δ) * (π * -(1 / (4 * btOf κ Δ)))) Δ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (π * btOf κ Δ)).comp Δ h1
  have hsinh_pos : 0 < Real.sinh (π * btOf κ Δ) :=
    Real.sinh_pos_iff.2 (mul_pos Real.pi_pos hbt)
  have h3 := (h2.log hsinh_pos.ne').const_mul (16 / π)
  refine h3.congr_deriv ?_
  field_simp [Real.pi_ne_zero, hbt.ne', hsinh_pos.ne']
  ring

lemma hasDerivAt_szX_btOf {κ Δ : ℝ} (hΔ : Δ < κ / 2) (s : ℝ) :
    HasDerivAt (fun t : ℝ => szX (btOf κ t) s) (szXDeriv κ Δ s) Δ := by
  have hbt : 0 < btOf κ Δ := btOf_pos hΔ
  have hsinh_pos : 0 < Real.sinh (π * btOf κ Δ) :=
    Real.sinh_pos_iff.2 (mul_pos Real.pi_pos hbt)
  have h1 : HasDerivAt (fun t : ℝ => π * btOf κ t)
      (π * -(1 / (4 * btOf κ Δ))) Δ :=
    (hasDerivAt_btOf hΔ).const_mul π
  have h2 : HasDerivAt (fun t : ℝ => Real.sinh (π * btOf κ t) * Real.cosh s)
      (Real.cosh (π * btOf κ Δ) * (π * -(1 / (4 * btOf κ Δ))) * Real.cosh s) Δ := by
    have hsh : HasDerivAt (fun t : ℝ => Real.sinh (π * btOf κ t))
        (Real.cosh (π * btOf κ Δ) * (π * -(1 / (4 * btOf κ Δ)))) Δ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sinh (π * btOf κ Δ)).comp Δ h1
    exact hsh.mul_const (Real.cosh s)
  have h3 : HasDerivAt (fun t : ℝ => Real.arsinh (Real.sinh (π * btOf κ t) * Real.cosh s) / π)
      ((√(1 + (Real.sinh (π * btOf κ Δ) * Real.cosh s) ^ 2))⁻¹ *
        (Real.cosh (π * btOf κ Δ) * (π * -(1 / (4 * btOf κ Δ))) * Real.cosh s) / π) Δ := by
    have ha := (Real.hasDerivAt_arsinh (Real.sinh (π * btOf κ Δ) * Real.cosh s)).comp Δ h2
    exact ha.div_const π
  refine h3.congr_deriv ?_
  set W := Real.sinh (π * btOf κ Δ) * Real.cosh s
  have hpi_x : π * szX (btOf κ Δ) s = Real.arsinh W := by
    unfold szX
    exact mul_div_cancel₀ _ Real.pi_ne_zero
  have hsh_x : Real.sinh (π * szX (btOf κ Δ) s) = W := by
    rw [hpi_x, Real.sinh_arsinh]
  have hch_x : Real.cosh (π * szX (btOf κ Δ) s) = √(1 + W ^ 2) := by
    have hsq : Real.cosh (π * szX (btOf κ Δ) s) ^ 2 = 1 + W ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq (π * szX (btOf κ Δ) s)
      rw [hsh_x] at this
      linarith
    rw [← Real.sqrt_sq (Real.cosh_pos _).le, hsq]
  have htanh : Real.tanh (π * szX (btOf κ Δ) s) = W / √(1 + W ^ 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, hsh_x, hch_x]
  unfold szXDeriv
  rw [htanh]
  have hsq_pos : 0 < √(1 + W ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hW_def : W = Real.sinh (π * btOf κ Δ) * Real.cosh s := rfl
  rw [hW_def]
  field_simp [Real.pi_ne_zero, hbt.ne', hsinh_pos.ne', hsq_pos.ne']

lemma hasDerivAt_szPhi_btOf {κ Δ : ℝ} (hΔ : Δ ∈ Ioo (-κ / 2) (κ / 2)) (s : ℝ) :
    HasDerivAt (fun t : ℝ => szPhi (btOf κ t) t s) (szPhiDeriv κ Δ s) Δ := by
  have hx_d := hasDerivAt_szX_btOf hΔ.2 s
  have hpos : 0 < szX (btOf κ Δ) s ^ 2 + Δ := szX_sq_add_pos hΔ s
  have hsq_in : HasDerivAt (fun t : ℝ => szX (btOf κ t) s ^ 2 + t)
      (2 * szX (btOf κ Δ) s * szXDeriv κ Δ s + 1) Δ := by
    have h := (hx_d.pow 2).add (hasDerivAt_id Δ)
    refine h.congr_deriv ?_
    ring
  have hu_d : HasDerivAt (fun t : ℝ => √(szX (btOf κ t) s ^ 2 + t))
      ((2 * szX (btOf κ Δ) s * szXDeriv κ Δ s + 1) / (2 * √(szX (btOf κ Δ) s ^ 2 + Δ))) Δ :=
    hsq_in.sqrt hpos.ne'
  have hu_pos : 0 < √(szX (btOf κ Δ) s ^ 2 + Δ) := Real.sqrt_pos.2 hpos
  have hdiv := (hasDerivAt_const Δ (1 : ℝ)).sub (hx_d.div hu_d hu_pos.ne')
  refine hdiv.congr_deriv ?_
  unfold szPhiDeriv
  set x := szX (btOf κ Δ) s
  set u := √(x ^ 2 + Δ)
  have hu2 : u ^ 2 = x ^ 2 + Δ := Real.sq_sqrt hpos.le
  field_simp [hu_pos.ne']
  rw [hu2]
  ring

/-! ### Integrability and dominated differentiation under the integral -/

/-- `s ↦ szPhi (btOf κ Δ) Δ s` is integrable on `(0, ∞)` for every `Δ ∈ (-κ/2, κ/2)`
(including slightly negative `Δ`). -/
theorem szPhi_btOf_integrableOn {κ Δ : ℝ} (hΔ : Δ ∈ Ioo (-κ / 2) (κ / 2)) :
    IntegrableOn (fun s : ℝ => szPhi (btOf κ Δ) Δ s) (Ioi (0 : ℝ)) := by
  have hbt : 0 < btOf κ Δ := btOf_pos hΔ.2
  set a := (-κ / 2 + Δ) / 2 with ha_def
  have ha : -κ / 2 < a := by linarith [hΔ.1]
  have haΔ : a < Δ := by linarith [hΔ.1]
  set c := min 1 ((κ + 2 * a) / (κ - 2 * a)) with hc_def
  have hc_pos : 0 < c := by
    refine lt_min one_pos (div_pos (by linarith) (by linarith [hΔ.1, hΔ.2]))
  have hsc_pos : 0 < √c := Real.sqrt_pos.2 hc_pos
  have hdom : IntegrableOn (fun s : ℝ => (|Δ| / √c) * (1 / szX (btOf κ Δ) s ^ 2)) (Ioi 0) :=
    (inv_szX_sq_integrableOn hbt).const_mul (|Δ| / √c)
  refine hdom.mono' (szPhi_measurable (btOf κ Δ) Δ).aestronglyMeasurable ?_
  refine ae_of_all _ fun s => ?_
  have hx_pos : 0 < szX (btOf κ Δ) s := szX_pos hbt s
  have hpos : 0 < szX (btOf κ Δ) s ^ 2 + Δ := szX_sq_add_pos hΔ s
  have hu_pos : 0 < √(szX (btOf κ Δ) s ^ 2 + Δ) := Real.sqrt_pos.2 hpos
  have hcx : √c * szX (btOf κ Δ) s ≤ √(szX (btOf κ Δ) s ^ 2 + Δ) :=
    calc √c * szX (btOf κ Δ) s = √(c * szX (btOf κ Δ) s ^ 2) := by
          rw [Real.sqrt_mul hc_pos.le, Real.sqrt_sq hx_pos.le]
      _ ≤ √(szX (btOf κ Δ) s ^ 2 + Δ) := Real.sqrt_le_sqrt (mul_szX_sq_le_add ha haΔ hΔ.2 s)
  rw [szPhi_eq_div hbt hpos, Real.norm_eq_abs, abs_div,
    abs_of_pos (mul_pos hu_pos (add_pos hu_pos hx_pos))]
  calc |Δ| / (√(szX (btOf κ Δ) s ^ 2 + Δ) * (√(szX (btOf κ Δ) s ^ 2 + Δ) + szX (btOf κ Δ) s))
      ≤ |Δ| / (√c * szX (btOf κ Δ) s * szX (btOf κ Δ) s) := by
        apply div_le_div_of_nonneg_left (abs_nonneg Δ) (by positivity)
        have h1 : √c * szX (btOf κ Δ) s ≤ √(szX (btOf κ Δ) s ^ 2 + Δ) := hcx
        have h2 : szX (btOf κ Δ) s ≤ √(szX (btOf κ Δ) s ^ 2 + Δ) + szX (btOf κ Δ) s := by linarith
        nlinarith
    _ = |Δ| / √c * (1 / szX (btOf κ Δ) s ^ 2) := by
        field_simp [hsc_pos.ne', hx_pos.ne']

lemma szPhiDeriv_measurable (κ Δ : ℝ) : Measurable (szPhiDeriv κ Δ) := by
  have hxm : Measurable (szX (btOf κ Δ)) := szX_measurable (btOf κ Δ)
  have hxd : Measurable (szXDeriv κ Δ) := by
    unfold szXDeriv
    have hth : Measurable (fun s : ℝ => Real.tanh (π * szX (btOf κ Δ) s)) := by
      simp_rw [Real.tanh_eq_sinh_div_cosh]
      fun_prop
    exact (measurable_const.mul hth).div_const _
  unfold szPhiDeriv
  fun_prop

/-- Dominated differentiation under `∫_0^∞ szPhi (btOf κ Δ) Δ s ds` on `(-κ/2, κ/2)`. -/
theorem hasDerivAt_integral_szPhi_btOf {κ Δ₀ : ℝ} (hΔ₀ : Δ₀ ∈ Ioo (-κ / 2) (κ / 2)) :
    HasDerivAt (fun Δ : ℝ => ∫ s in Ioi (0 : ℝ), szPhi (btOf κ Δ) Δ s)
      (∫ s in Ioi (0 : ℝ), szPhiDeriv κ Δ₀ s) Δ₀ := by
  set a := (-κ / 2 + Δ₀) / 2 with ha_def
  set b := (Δ₀ + κ / 2) / 2 with hb_def
  have ha_lo : -κ / 2 < a := by linarith [hΔ₀.1]
  have ha_lt : a < Δ₀ := by linarith [hΔ₀.1]
  have hb_gt : Δ₀ < b := by linarith [hΔ₀.2]
  have hb_hi : b < κ / 2 := by linarith [hΔ₀.2]
  have hab_mem : Ioo a b ∈ 𝓝 Δ₀ := Ioo_mem_nhds ha_lt hb_gt
  set bmin := btOf κ b with hbmin_def
  set bmax := btOf κ a with hbmax_def
  have hbmin_pos : 0 < bmin := btOf_pos hb_hi
  have hbmax_pos : 0 < bmax := btOf_pos (ha_lt.trans hΔ₀.2)
  have hsinh_bmin : 0 < Real.sinh (π * bmin) :=
    Real.sinh_pos_iff.2 (mul_pos Real.pi_pos hbmin_pos)
  set c := min 1 ((κ + 2 * a) / (κ - 2 * a))
  have hc_pos : 0 < c :=
    lt_min one_pos (div_pos (by linarith) (by linarith [ha_lt, hΔ₀.2]))
  have hsc_pos : 0 < √c := Real.sqrt_pos.2 hc_pos
  set Mx' := Real.cosh (π * bmax) / Real.sinh (π * bmin) / (4 * bmin)
  have hMx'_nonneg : 0 ≤ Mx' := by
    have := (Real.cosh_pos (π * bmax)).le
    positivity
  set MΔ := max |a| |b|
  have hMΔ_nonneg : 0 ≤ MΔ := le_trans (abs_nonneg a) (le_max_left _ _)
  set Cdom := (1 / 2 + MΔ * Mx' / bmin) / (√c ^ 3)
  have hbound_int : Integrable (fun s : ℝ => Cdom * (1 / szX bmin s ^ 2))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (inv_szX_sq_integrableOn hbmin_pos).const_mul Cdom
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun Δ s => szPhi (btOf κ Δ) Δ s)
    (F' := fun Δ s => szPhiDeriv κ Δ s)
    (bound := fun s => Cdom * (1 / szX bmin s ^ 2))
    hab_mem
    (Eventually.of_forall fun Δ => (szPhi_measurable (btOf κ Δ) Δ).aestronglyMeasurable)
    (szPhi_btOf_integrableOn hΔ₀)
    (szPhiDeriv_measurable κ Δ₀).aestronglyMeasurable
    (ae_of_all _ fun s Δ hΔ => by
      have hΔ_Ioo : Δ ∈ Ioo (-κ / 2) (κ / 2) := ⟨ha_lo.trans hΔ.1, hΔ.2.trans hb_hi⟩
      have hbt_pos : 0 < btOf κ Δ := btOf_pos hΔ_Ioo.2
      have hbt_ge : bmin ≤ btOf κ Δ := by
        dsimp only [bmin]
        rw [btOf_eq_sqrt hb_hi, btOf_eq_sqrt hΔ_Ioo.2]
        exact Real.sqrt_le_sqrt (by linarith [hΔ.2])
      have hbt_le : btOf κ Δ ≤ bmax := by
        dsimp only [bmax]
        rw [btOf_eq_sqrt hΔ_Ioo.2, btOf_eq_sqrt (ha_lt.trans hΔ₀.2)]
        exact Real.sqrt_le_sqrt (by linarith [hΔ.1])
      have hx_ge_bmin : szX bmin s ≤ szX (btOf κ Δ) s := szX_mono hbt_ge s
      have hbmin_le_xbmin : bmin ≤ szX bmin s := bt_le_szX hbmin_pos s
      have hbmin_le_x : bmin ≤ szX (btOf κ Δ) s := hbmin_le_xbmin.trans hx_ge_bmin
      have hx_pos : 0 < szX (btOf κ Δ) s := hbmin_pos.trans_le hbmin_le_x
      have hxbmin_pos : 0 < szX bmin s := hbmin_pos.trans_le hbmin_le_xbmin
      have hpos : 0 < szX (btOf κ Δ) s ^ 2 + Δ := szX_sq_add_pos hΔ_Ioo s
      have hu_pos : 0 < √(szX (btOf κ Δ) s ^ 2 + Δ) := Real.sqrt_pos.2 hpos
      -- Bound `|Δ| ≤ MΔ`
      have hΔ_abs : |Δ| ≤ MΔ := by
        rw [abs_le]
        constructor
        · have : -MΔ ≤ -|a| := neg_le_neg (le_max_left _ _)
          linarith [neg_abs_le a, hΔ.1]
        · have : |b| ≤ MΔ := le_max_right _ _
          linarith [le_abs_self b, hΔ.2]
      -- Bound `|szXDeriv κ Δ s| ≤ Mx'`
      have hxd_abs : |szXDeriv κ Δ s| ≤ Mx' := by
        unfold szXDeriv
        have hsinh_bt : 0 < Real.sinh (π * btOf κ Δ) :=
          Real.sinh_pos_iff.2 (mul_pos Real.pi_pos hbt_pos)
        have hsinh_ge : Real.sinh (π * bmin) ≤ Real.sinh (π * btOf κ Δ) :=
          Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hbt_ge Real.pi_pos.le)
        have hcosh_le : Real.cosh (π * btOf κ Δ) ≤ Real.cosh (π * bmax) := by
          rw [Real.cosh_le_cosh, abs_of_pos (mul_pos Real.pi_pos hbt_pos),
            abs_of_pos (mul_pos Real.pi_pos hbmax_pos)]
          exact mul_le_mul_of_nonneg_left hbt_le Real.pi_pos.le
        have htanh_nonneg : 0 ≤ Real.tanh (π * szX (btOf κ Δ) s) := by
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_nonneg (Real.sinh_nonneg_iff.2 (mul_pos Real.pi_pos hx_pos).le)
            (Real.cosh_pos _).le
        have htanh_le : Real.tanh (π * szX (btOf κ Δ) s) ≤ 1 := by
          rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos _)]
          rw [Real.sinh_eq, Real.cosh_eq]
          linarith [Real.exp_pos (-(π * szX (btOf κ Δ) s))]
        have hneg_abs : |-(Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ)) *
            Real.tanh (π * szX (btOf κ Δ) s) / (4 * btOf κ Δ)| =
            (Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ)) *
            Real.tanh (π * szX (btOf κ Δ) s) / (4 * btOf κ Δ) := by
          rw [neg_mul, neg_div, abs_neg, abs_of_nonneg]
          have := (Real.cosh_pos (π * btOf κ Δ)).le
          positivity
        rw [hneg_abs]
        have hcoth_le : Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ) ≤
            Real.cosh (π * bmax) / Real.sinh (π * bmin) :=
          div_le_div₀ (Real.cosh_pos _).le hcosh_le hsinh_bmin hsinh_ge
        have hnum_le : Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ) *
            Real.tanh (π * szX (btOf κ Δ) s) ≤ Real.cosh (π * bmax) / Real.sinh (π * bmin) := by
          calc Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ) *
                Real.tanh (π * szX (btOf κ Δ) s)
              ≤ Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ) * 1 :=
                mul_le_mul_of_nonneg_left htanh_le (div_nonneg (Real.cosh_pos _).le hsinh_bt.le)
            _ = Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ) := mul_one _
            _ ≤ Real.cosh (π * bmax) / Real.sinh (π * bmin) := hcoth_le
        exact div_le_div₀ (div_nonneg (Real.cosh_pos _).le hsinh_bmin.le) hnum_le
          (by positivity) (by linarith)
      -- Lower bound `√c * x ≤ √(x² + Δ)`
      have hcx : √c * szX (btOf κ Δ) s ≤ √(szX (btOf κ Δ) s ^ 2 + Δ) :=
        calc √c * szX (btOf κ Δ) s = √(c * szX (btOf κ Δ) s ^ 2) := by
              rw [Real.sqrt_mul hc_pos.le, Real.sqrt_sq hx_pos.le]
          _ ≤ √(szX (btOf κ Δ) s ^ 2 + Δ) :=
              Real.sqrt_le_sqrt (mul_szX_sq_le_add ha_lo hΔ.1 hΔ_Ioo.2 s)
      -- Combine numerator and denominator bounds
      rw [Real.norm_eq_abs]
      unfold szPhiDeriv
      rw [abs_div, abs_of_pos (pow_pos hu_pos 3)]
      have hnum : |szX (btOf κ Δ) s / 2 - Δ * szXDeriv κ Δ s| ≤
          (1 / 2 + MΔ * Mx' / bmin) * szX (btOf κ Δ) s := by
        have htri : |szX (btOf κ Δ) s / 2 - Δ * szXDeriv κ Δ s| ≤
            szX (btOf κ Δ) s / 2 + |Δ| * |szXDeriv κ Δ s| := by
          calc |szX (btOf κ Δ) s / 2 - Δ * szXDeriv κ Δ s|
              ≤ |szX (btOf κ Δ) s / 2| + |Δ * szXDeriv κ Δ s| := abs_sub _ _
            _ = szX (btOf κ Δ) s / 2 + |Δ| * |szXDeriv κ Δ s| := by
                rw [abs_of_pos (by positivity), abs_mul]
        have hprod : |Δ| * |szXDeriv κ Δ s| ≤ MΔ * Mx' :=
          mul_le_mul hΔ_abs hxd_abs (abs_nonneg _) hMΔ_nonneg
        have hscale : MΔ * Mx' ≤ MΔ * Mx' / bmin * szX (btOf κ Δ) s := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hbmin_pos]
          exact mul_le_mul_of_nonneg_left hbmin_le_x (mul_nonneg hMΔ_nonneg hMx'_nonneg)
        linarith
      have hden : (√c * szX (btOf κ Δ) s) ^ 3 ≤ √(szX (btOf κ Δ) s ^ 2 + Δ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hcx 3
      calc |szX (btOf κ Δ) s / 2 - Δ * szXDeriv κ Δ s| / √(szX (btOf κ Δ) s ^ 2 + Δ) ^ 3
          ≤ ((1 / 2 + MΔ * Mx' / bmin) * szX (btOf κ Δ) s) / (√c * szX (btOf κ Δ) s) ^ 3 :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = Cdom * (1 / szX (btOf κ Δ) s ^ 2) := by
            dsimp only [Cdom]
            field_simp [hsc_pos.ne', hx_pos.ne']
        _ ≤ Cdom * (1 / szX bmin s ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply div_le_div_of_nonneg_left zero_le_one (by positivity)
            nlinarith)
    hbound_int
    (ae_of_all _ fun s Δ hΔ =>
      hasDerivAt_szPhi_btOf ⟨ha_lo.trans hΔ.1, hΔ.2.trans hb_hi⟩ s)
  exact hmain.2

/-! ### Main differentiability theorems for `szF12` -/

/-- Ordinary (two-sided) differentiability of `szF12 κ` at every `Δ ∈ (-κ/2, κ/2)` with its
explicit integral derivative (`isl:eq-F21`, `spinnotes:K4a`).
Note that for any `κ > 0`, `[0, κ/2) ⊂ (-κ/2, κ/2)`. -/
theorem hasDerivAt_szF12 {κ Δ : ℝ} (hΔ : Δ ∈ Ioo (-κ / 2) (κ / 2)) :
    HasDerivAt (szF12 κ) (szF12Deriv κ Δ) Δ := by
  have hlog := hasDerivAt_log_sinh_btOf hΔ.2
  have hint := (hasDerivAt_integral_szPhi_btOf hΔ).const_mul (8 / π)
  have hsum := hlog.add hint
  unfold szF12Deriv
  convert hsum using 1
  funext t
  unfold szF12
  rw [szC1_eq]
  change 12 * (4 / (3 * π) * Real.log (Real.sinh (π * btOf κ t)) +
      2 / (3 * π) * ∫ s in Ioi (0 : ℝ), szPhi (btOf κ t) t s) =
    16 / π * Real.log (Real.sinh (π * btOf κ t)) +
      8 / π * ∫ s in Ioi (0 : ℝ), szPhi (btOf κ t) t s
  ring

/-- `szF12 κ` is differentiable at every `Δ ∈ (-κ/2, κ/2)` (`spinnotes:K4a`). -/
theorem differentiableAt_szF12 {κ Δ : ℝ} (hΔ : Δ ∈ Ioo (-κ / 2) (κ / 2)) :
    DifferentiableAt ℝ (szF12 κ) Δ :=
  (hasDerivAt_szF12 hΔ).differentiableAt

/-- `szF12 κ` is differentiable on the open interval `(-κ/2, κ/2)` (`spinnotes:K4a`). -/
theorem differentiableOn_szF12 (κ : ℝ) :
    DifferentiableOn ℝ (szF12 κ) (Ioo (-κ / 2) (κ / 2)) :=
  fun _ hΔ => (differentiableAt_szF12 hΔ).differentiableWithinAt

/-- At the critical slope `κ = kappaStar`, the two-sided derivative of `szF12 kappaStar` at
`Δ = 0` exists and equals `szD0` (agreeing with `hasDerivWithinAt_szF12_kappaStar_zero_szD0`,
`isl:eq-H26`, `spinnotes:K4a`). -/
theorem hasDerivAt_szF12_kappaStar_zero :
    HasDerivAt (szF12 kappaStar) szD0 0 := by
  have hkpos : 0 < kappaStar := by
    unfold kappaStar
    have := xiStar_pos
    positivity
  have h0 : (0 : ℝ) ∈ Ioo (-kappaStar / 2) (kappaStar / 2) := ⟨by linarith, by linarith⟩
  have h1 := hasDerivAt_szF12 h0
  have h2 := hasDerivWithinAt_szF12_kappaStar_zero_szD0
  have heq : szF12Deriv kappaStar 0 = szD0 :=
    ((h1.hasDerivWithinAt (s := Ici 0)).derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (h2.derivWithin (uniqueDiffWithinAt_Ici 0))
  rwa [heq] at h1

/-- `deriv (szF12 kappaStar) 0 = szD0` (`isl:eq-H26`, `spinnotes:K4a`). -/
theorem deriv_szF12_kappaStar_zero : deriv (szF12 kappaStar) 0 = szD0 :=
  hasDerivAt_szF12_kappaStar_zero.deriv

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.hasDerivAt_szF12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.hasDerivAt_szF12

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.differentiableAt_szF12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.differentiableAt_szF12

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.hasDerivAt_szF12_kappaStar_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.hasDerivAt_szF12_kappaStar_zero

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.deriv_szF12_kappaStar_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.deriv_szF12_kappaStar_zero

end FormalResearch.ModularBootstrap.Spin.SpinZ
