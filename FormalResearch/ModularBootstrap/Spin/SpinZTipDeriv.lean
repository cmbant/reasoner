module

public import FormalResearch.ModularBootstrap.Spin.SpinZSzC1Mono
public import FormalResearch.ModularBootstrap.Spin.SpinZTipZero

/-!
# SPIN-Z: right derivative of `f_{kappa_*}(Delta)` at `Delta = 0` (`isl:H2`(1), `isl:eq-H26`, half (A))

Paper II `spinning_integer_multipliers.tex`, Section `isl:H2`(1) and `isl:eq-H26`:
at the critical slope `kappa_* = 4 xi_*^2` (`sinh(pi xi_*) = 1`, `coth(pi xi_*) = sqrt 2`),
the right derivative of `Delta ↦ f_{kappa_*}(Delta) = 12 C_1(b_t(kappa_*, Delta), Delta)` at
`Delta = 0` exists and equals
`-4 sqrt 2 / xi_* + (4 / pi) * ∫_0^∞ ds / X(s)^2`,
where `X(s) = szX xi_* s = arsinh(cosh s) / pi`.

The proof splits `szF12 kappaStar Delta` into its logarithmic term
`(16 / pi) log sinh(pi b_t)` (differentiated directly by the chain rule at `Delta = 0`, where
`b_t(Delta) = sqrt(xi_*^2 - Delta/2)`) and its integral term `(8 / pi) ∫_0^∞ szPhi(b_t, Delta, s) ds`.
Since `szPhi(b_t, 0, s) = 0`, the difference quotient `szPhi(b_t(Delta), Delta, s) / Delta`
simplifies algebraically to `1 / (sqrt(x^2 + Delta) * (sqrt(x^2 + Delta) + x))` with
`x = szX (b_t(Delta)) s`, converges pointwise to `1 / (2 * szX xi_* s ^ 2)` as `Delta → 0+`,
and is uniformly dominated on `(0, xi_*^2]` by the integrable function
`1 / (2 * szX (sqrt(xi_*^2 / 2)) s ^ 2)`.  Dominated convergence yields the right derivative.
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- `cosh(pi * xi_*) = sqrt 2`. -/
lemma cosh_pi_mul_xiStar : Real.cosh (π * xiStar) = √2 := by
  have hsq : Real.cosh (π * xiStar) ^ 2 = 2 := by
    have h1 := Real.cosh_sq_sub_sinh_sq (π * xiStar)
    rw [sinh_pi_mul_xiStar] at h1
    linarith
  have hpos : 0 ≤ Real.cosh (π * xiStar) := (Real.cosh_pos _).le
  rw [← Real.sqrt_sq hpos, hsq]

/-- At `b_t = xi_*`, `szX xi_* s = arsinh(cosh s) / pi`. -/
lemma szX_xiStar (s : ℝ) : szX xiStar s = Real.arsinh (Real.cosh s) / π := by
  unfold szX
  rw [sinh_pi_mul_xiStar, one_mul]

/-- `szX bt 0 ≤ szX bt s` for `bt > 0` and all `s : ℝ`. -/
lemma szX_zero_le {bt : ℝ} (hbt : 0 < bt) (s : ℝ) : szX bt 0 ≤ szX bt s := by
  unfold szX
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply Real.arsinh_le_arsinh.2
  rw [Real.cosh_zero, mul_one]
  exact le_mul_of_one_le_right (Real.sinh_pos_iff.2 (by positivity)).le (Real.one_le_cosh s)

lemma szX_measurable (bt : ℝ) : Measurable (szX bt) := by
  unfold szX
  exact (Real.continuous_arsinh.measurable.comp (by fun_prop)).div_const π

lemma szX_continuous_bt (s : ℝ) : Continuous (fun bt : ℝ => szX bt s) := by
  unfold szX
  exact (Real.continuous_arsinh.comp
    ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).mul continuous_const)).div_const π

/-- `s ↦ 1 / szX bt s ^ 2` is integrable on `(0, ∞)` for every `bt > 0`. -/
theorem inv_szX_sq_integrableOn {bt : ℝ} (hbt : 0 < bt) :
    IntegrableOn (fun s : ℝ => 1 / szX bt s ^ 2) (Ioi 0) := by
  have hπ := Real.pi_pos
  set ℓ := Real.log (Real.sinh (π * bt)) with hℓ
  set S := 1 + max 0 (-2 * ℓ) with hS
  have hS0 : 0 < S := by have := le_max_left 0 (-2 * ℓ); linarith
  have hm : Measurable (fun s : ℝ => 1 / szX bt s ^ 2) := by
    have := szX_measurable bt
    fun_prop
  have hsplit : Ioi (0 : ℝ) = Ioc 0 S ∪ Ioi S := (Ioc_union_Ioi_eq_Ioi hS0.le).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := 1 / szX bt 0 ^ 2) (by simp)
      hm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun s => ?_
    have hx0 : 0 < szX bt 0 := szX_pos hbt 0
    have hxs : szX bt 0 ≤ szX bt s := szX_zero_le hbt s
    have hpos : 0 < szX bt s := hx0.trans_le hxs
    rw [Real.norm_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    nlinarith
  · have hg : IntegrableOn (fun s : ℝ => 4 * π ^ 2 * s ^ (-2 : ℝ)) (Ioi S) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hS0).const_mul _
    refine hg.mono' hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have hsS : S < s := hs
    have hs0 : 0 < s := hS0.trans hsS
    have hxs : s / (2 * π) ≤ szX bt s := by
      refine le_trans ?_ (szX_ge hbt s)
      calc s / (2 * π) = (s / 2) / π := by field_simp
        _ ≤ (s + ℓ) / π :=
          div_le_div_of_nonneg_right (by linarith [le_max_right 0 (-2 * ℓ)]) hπ.le
    have hxp : 0 < s / (2 * π) := by positivity
    have hpos : 0 < szX bt s := hxp.trans_le hxs
    rw [Real.norm_of_nonneg (by positivity)]
    calc 1 / szX bt s ^ 2
        ≤ 1 / (s / (2 * π)) ^ 2 := by
          apply div_le_div_of_nonneg_left zero_le_one (by positivity)
          nlinarith
      _ = 4 * π ^ 2 * s ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hs0.le, Real.rpow_two]
          field_simp
          ring

/-- `s ↦ 1 / szX bt s ^ 2` is integrable on `[0, ∞)` for every `bt > 0`. -/
theorem inv_szX_sq_integrableOn_Ici {bt : ℝ} (hbt : 0 < bt) :
    IntegrableOn (fun s : ℝ => 1 / szX bt s ^ 2) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact inv_szX_sq_integrableOn hbt

/-- Integrability of `1 / X(s)^2` on `[0, ∞)` for `X(s) = szX xi_* s = arsinh(cosh s) / pi`
(`isl:H2`(1), `isl:eq-H26`). -/
theorem inv_szX_xiStar_sq_integrableOn :
    IntegrableOn (fun s : ℝ => 1 / szX xiStar s ^ 2) (Ici 0) :=
  inv_szX_sq_integrableOn_Ici xiStar_pos

lemma btOf_kappaStar_eq {Δ : ℝ} (hΔ : Δ < 2 * xiStar ^ 2) :
    btOf kappaStar Δ = √(xiStar ^ 2 - Δ / 2) := by
  unfold btOf kappaStar
  have hpos : 0 ≤ 4 * xiStar ^ 2 - 2 * Δ := by linarith
  rw [max_eq_right hpos]
  congr 1
  ring

lemma btOf_kappaStar_zero : btOf kappaStar 0 = xiStar := by
  rw [btOf_kappaStar_eq (by have := xiStar_pos; positivity)]
  simp [Real.sqrt_sq xiStar_pos.le]

/-- Two-sided derivative of `Δ ↦ b_t(kappa_*, Δ)` at `0` is `-1 / (4 xi_*)`. -/
lemma hasDerivAt_btOf_kappaStar_zero :
    HasDerivAt (btOf kappaStar) (-(1 / (4 * xiStar))) 0 := by
  have hne : xiStar ^ 2 - (0 : ℝ) / 2 ≠ 0 := by
    rw [zero_div, sub_zero]
    exact (sq_pos_of_pos xiStar_pos).ne'
  have hlin : HasDerivAt (fun Δ : ℝ => xiStar ^ 2 - Δ / 2) (-(1 / 2)) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (xiStar ^ 2)).sub ((hasDerivAt_id (0 : ℝ)).div_const 2)
    convert h using 1
    · funext Δ; rfl
    · ring
  have hsqrt : HasDerivAt (fun Δ : ℝ => √(xiStar ^ 2 - Δ / 2))
      (-(1 / 2) / (2 * √(xiStar ^ 2 - (0 : ℝ) / 2))) 0 :=
    hlin.sqrt hne
  have hval : -(1 / 2) / (2 * √(xiStar ^ 2 - (0 : ℝ) / 2)) = -(1 / (4 * xiStar)) := by
    rw [zero_div, sub_zero, Real.sqrt_sq xiStar_pos.le]
    have := xiStar_pos.ne'
    field_simp
    ring
  rw [hval] at hsqrt
  refine hsqrt.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 2 * xiStar ^ 2 by have := xiStar_pos; positivity)]
    with Δ hΔ
  exact btOf_kappaStar_eq hΔ

/-- Derivative of the logarithmic term `(16 / pi) log sinh(pi b_t(kappa_*, Δ))` at `0`
is `-4 sqrt 2 / xi_*`. -/
lemma hasDerivAt_log_sinh_btOf_kappaStar_zero :
    HasDerivAt (fun Δ : ℝ => 16 / π * Real.log (Real.sinh (π * btOf kappaStar Δ)))
      (-4 * √2 / xiStar) 0 := by
  have h1 : HasDerivAt (fun Δ : ℝ => π * btOf kappaStar Δ)
      (π * -(1 / (4 * xiStar))) 0 :=
    hasDerivAt_btOf_kappaStar_zero.const_mul π
  have h2 : HasDerivAt (fun Δ : ℝ => Real.sinh (π * btOf kappaStar Δ))
      (Real.cosh (π * btOf kappaStar 0) * (π * -(1 / (4 * xiStar)))) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (π * btOf kappaStar 0)).comp 0 h1
  have hsinh_ne : Real.sinh (π * btOf kappaStar 0) ≠ 0 := by
    rw [btOf_kappaStar_zero, sinh_pi_mul_xiStar]
    exact one_ne_zero
  have h3 : HasDerivAt (fun Δ : ℝ => Real.log (Real.sinh (π * btOf kappaStar Δ)))
      (Real.cosh (π * btOf kappaStar 0) * (π * -(1 / (4 * xiStar))) /
        Real.sinh (π * btOf kappaStar 0)) 0 :=
    h2.log hsinh_ne
  have h4 := h3.const_mul (16 / π)
  convert h4 using 1
  rw [btOf_kappaStar_zero, sinh_pi_mul_xiStar, cosh_pi_mul_xiStar]
  have hπ := Real.pi_pos.ne'
  have hξ := xiStar_pos.ne'
  field_simp
  ring

/-- Algebraic rationalisation of the difference quotient `szPhi bt Δ s / Δ` for `bt > 0`, `Δ > 0`. -/
lemma szPhi_div_eq {bt Δ s : ℝ} (hbt : 0 < bt) (hΔ : 0 < Δ) :
    szPhi bt Δ s / Δ =
      1 / (√(szX bt s ^ 2 + Δ) * (√(szX bt s ^ 2 + Δ) + szX bt s)) := by
  unfold szPhi
  set x := szX bt s with hx_def
  have hx : 0 < x := szX_pos hbt s
  set u := √(x ^ 2 + Δ) with hu_def
  have hu2 : u ^ 2 = x ^ 2 + Δ := Real.sq_sqrt (by positivity)
  have hu : 0 < u := Real.sqrt_pos.2 (by positivity)
  have hux : 0 < u + x := by positivity
  have hnum : (u - x) * (u + x) = Δ := by nlinarith
  field_simp [hu.ne', hΔ.ne', hux.ne']
  nlinarith

/-- Right derivative at `0` of the integral term `Δ ↦ ∫_0^∞ szPhi (b_t(kappa_*, Δ)) Δ s ds`. -/
lemma hasDerivWithinAt_integral_szPhi_zero :
    HasDerivWithinAt (fun Δ : ℝ => ∫ s in Ioi (0 : ℝ), szPhi (btOf kappaStar Δ) Δ s)
      (∫ s in Ioi (0 : ℝ), 1 / (2 * szX xiStar s ^ 2)) (Ici 0) 0 := by
  have hI0 : ∫ s in Ioi (0 : ℝ), szPhi (btOf kappaStar 0) 0 s = 0 := by
    have hzero : (fun s : ℝ => szPhi (btOf kappaStar 0) 0 s) = fun _ => 0 := by
      funext s
      unfold szPhi
      have hx : 0 < szX (btOf kappaStar 0) s := by
        rw [btOf_kappaStar_zero]; exact szX_pos xiStar_pos s
      rw [add_zero, Real.sqrt_sq hx.le, div_self hx.ne', sub_self]
    rw [hzero, integral_zero]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by
    ext x
    simp [lt_iff_le_and_ne, eq_comm]
  rw [hdiff]
  set b0 : ℝ := √(xiStar ^ 2 / 2) with hb0_def
  have hb0 : 0 < b0 := Real.sqrt_pos.2 (by have := xiStar_pos; positivity)
  have hbound_int : Integrable (fun s : ℝ => 1 / (2 * szX b0 s ^ 2)) (volume.restrict (Ioi 0)) := by
    have h1 := (inv_szX_sq_integrableOn hb0).const_mul (1 / 2 : ℝ)
    refine h1.congr (ae_of_all _ fun s => ?_)
    ring
  have hmem : Ioo (0 : ℝ) (xiStar ^ 2) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (by have := xiStar_pos; positivity)
  have hbt_ge : ∀ {Δ : ℝ}, Δ ∈ Ioo (0 : ℝ) (xiStar ^ 2) → b0 ≤ btOf kappaStar Δ := by
    intro Δ hΔ
    rw [btOf_kappaStar_eq (by linarith [hΔ.2, sq_pos_of_pos xiStar_pos])]
    exact Real.sqrt_le_sqrt (by linarith [hΔ.2])
  have hlim : Tendsto (fun Δ : ℝ => ∫ s in Ioi (0 : ℝ), szPhi (btOf kappaStar Δ) Δ s / Δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in Ioi (0 : ℝ), 1 / (2 * szX xiStar s ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ => 1 / (2 * szX b0 s ^ 2)) ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun Δ =>
        ((szPhi_measurable (btOf kappaStar Δ) Δ).div_const Δ).aestronglyMeasurable
    · filter_upwards [hmem] with Δ hΔ
      have hbt0 : b0 ≤ btOf kappaStar Δ := hbt_ge hΔ
      have hbt_pos : 0 < btOf kappaStar Δ := hb0.trans_le hbt0
      refine ae_of_all _ fun s => ?_
      rw [Real.norm_of_nonneg (div_nonneg (szPhi_nonneg hbt_pos hΔ.1.le s) hΔ.1.le)]
      have h1 : szPhi (btOf kappaStar Δ) Δ s / Δ ≤ 1 / (2 * szX (btOf kappaStar Δ) s ^ 2) := by
        rw [div_le_iff₀ hΔ.1]
        calc szPhi (btOf kappaStar Δ) Δ s
            ≤ Δ / (2 * szX (btOf kappaStar Δ) s ^ 2) := szPhi_le hbt_pos hΔ.1.le s
          _ = 1 / (2 * szX (btOf kappaStar Δ) s ^ 2) * Δ := by ring
      have hx_le : szX b0 s ≤ szX (btOf kappaStar Δ) s := szX_mono hbt0 s
      have hxb0 : 0 < szX b0 s := szX_pos hb0 s
      exact h1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
    · refine ae_of_all _ fun s => ?_
      have hcont_x : ContinuousAt (fun Δ : ℝ => szX (btOf kappaStar Δ) s) 0 :=
        (szX_continuous_bt s).continuousAt.comp
          hasDerivAt_btOf_kappaStar_zero.continuousAt
      have hx0 : 0 < szX xiStar s := szX_pos xiStar_pos s
      have hval_x : szX (btOf kappaStar 0) s = szX xiStar s := by rw [btOf_kappaStar_zero]
      have hden_ne : √(szX (btOf kappaStar 0) s ^ 2 + 0) *
          (√(szX (btOf kappaStar 0) s ^ 2 + 0) + szX (btOf kappaStar 0) s) ≠ 0 := by
        rw [hval_x, add_zero, Real.sqrt_sq hx0.le]
        positivity
      have hcont_g : ContinuousAt
          (fun Δ : ℝ => 1 / (√(szX (btOf kappaStar Δ) s ^ 2 + Δ) *
            (√(szX (btOf kappaStar Δ) s ^ 2 + Δ) + szX (btOf kappaStar Δ) s))) 0 := by
        have hsq : ContinuousAt (fun Δ : ℝ => √(szX (btOf kappaStar Δ) s ^ 2 + Δ)) 0 :=
          ((hcont_x.pow 2).add continuousAt_id).sqrt
        exact continuousAt_const.div (hsq.mul (hsq.add hcont_x)) hden_ne
      have hlim_g : Tendsto
          (fun Δ : ℝ => 1 / (√(szX (btOf kappaStar Δ) s ^ 2 + Δ) *
            (√(szX (btOf kappaStar Δ) s ^ 2 + Δ) + szX (btOf kappaStar Δ) s)))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 / (2 * szX xiStar s ^ 2))) := by
        have h := hcont_g.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        convert h using 2
        rw [hval_x, add_zero, Real.sqrt_sq hx0.le]
        ring
      refine hlim_g.congr' ?_
      filter_upwards [hmem] with Δ hΔ
      exact (szPhi_div_eq (hb0.trans_le (hbt_ge hΔ)) hΔ.1).symm
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  change ∫ s in Ioi (0 : ℝ), szPhi (btOf kappaStar Δ) Δ s / Δ =
    (Δ - 0)⁻¹ • ((∫ s in Ioi (0 : ℝ), szPhi (btOf kappaStar Δ) Δ s) -
      ∫ s in Ioi (0 : ℝ), szPhi (btOf kappaStar 0) 0 s)
  rw [hI0, sub_zero, sub_zero, smul_eq_mul, ← integral_const_mul]
  congr 1; funext s; ring

/-- Half (A) of the `d_0` identity (`isl:H2`(1), `isl:eq-H26`): the right derivative of
`Δ ↦ szF12 kappaStar Δ` at `0` exists and equals
`-4 * √2 / xi_* + (4 / π) * ∫ s in Ioi 0, 1 / szX xi_* s ^ 2`. -/
theorem hasDerivWithinAt_szF12_kappaStar_zero :
    HasDerivWithinAt (szF12 kappaStar)
      (-4 * √2 / xiStar + 4 / π * ∫ s in Ioi (0 : ℝ), 1 / szX xiStar s ^ 2) (Ici 0) 0 := by
  have hlog : HasDerivWithinAt
      (fun Δ : ℝ => 16 / π * Real.log (Real.sinh (π * btOf kappaStar Δ)))
      (-4 * √2 / xiStar) (Ici 0) 0 :=
    hasDerivAt_log_sinh_btOf_kappaStar_zero.hasDerivWithinAt
  have hint : HasDerivWithinAt
      (fun Δ : ℝ => 8 / π * ∫ s in Ioi (0 : ℝ), szPhi (btOf kappaStar Δ) Δ s)
      (8 / π * ∫ s in Ioi (0 : ℝ), 1 / (2 * szX xiStar s ^ 2)) (Ici 0) 0 :=
    hasDerivWithinAt_integral_szPhi_zero.const_mul (8 / π)
  have hsum := hlog.add hint
  have hval : 8 / π * ∫ s in Ioi (0 : ℝ), 1 / (2 * szX xiStar s ^ 2) =
      4 / π * ∫ s in Ioi (0 : ℝ), 1 / szX xiStar s ^ 2 := by
    have h1 : (fun s : ℝ => 1 / (2 * szX xiStar s ^ 2)) =
        fun s : ℝ => (1 / 2 : ℝ) * (1 / szX xiStar s ^ 2) := by
      funext s; ring
    rw [h1, integral_const_mul]
    ring
  rw [hval] at hsum
  convert hsum using 1
  funext Δ
  unfold szF12
  rw [szC1_eq]
  change 12 * (4 / (3 * π) * Real.log (Real.sinh (π * btOf kappaStar Δ)) +
      2 / (3 * π) * ∫ s in Ioi (0 : ℝ), szPhi (btOf kappaStar Δ) Δ s) =
    16 / π * Real.log (Real.sinh (π * btOf kappaStar Δ)) +
      8 / π * ∫ s in Ioi (0 : ℝ), szPhi (btOf kappaStar Δ) Δ s
  ring

/-- Equivalent form of `hasDerivWithinAt_szF12_kappaStar_zero` with the integral written over
`Ici 0` and `szX xiStar s` unfolded to `Real.arsinh (Real.cosh s) / π`. -/
theorem hasDerivWithinAt_szF12_kappaStar_zero_Ici :
    HasDerivWithinAt (szF12 kappaStar)
      (-4 * √2 / xiStar + 4 / π * ∫ s in Ici (0 : ℝ), 1 / (Real.arsinh (Real.cosh s) / π) ^ 2)
      (Ici 0) 0 := by
  convert hasDerivWithinAt_szF12_kappaStar_zero using 2
  rw [integral_Ici_eq_integral_Ioi]
  simp_rw [szX_xiStar]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.inv_szX_xiStar_sq_integrableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.inv_szX_xiStar_sq_integrableOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.hasDerivWithinAt_szF12_kappaStar_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.hasDerivWithinAt_szF12_kappaStar_zero

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.hasDerivWithinAt_szF12_kappaStar_zero_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.hasDerivWithinAt_szF12_kappaStar_zero_Ici

end FormalResearch.ModularBootstrap.Spin.SpinZ
