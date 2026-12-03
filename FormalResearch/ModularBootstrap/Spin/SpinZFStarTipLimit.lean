module

public import FormalResearch.ModularBootstrap.Spin.SpinZFStarBoundary
public import FormalResearch.ModularBootstrap.Spin.SpinZTipDeriv

/-!
# SPIN-Z: tip expansion and `xi -> 0+` Poisson limit of `F_* - pi / xi_*` (`isl:H2`(1), `isl:eq-H26`)

Paper II, `CFT/modular_bootstrap/paper/spinning_integer_multipliers.tex`, Section `isl:H2`(1),
formula `isl:eq-H26` (steps 3 and 4 of half (B)):

* **Step 3 (`tendsto_FStarSub_div_zetaReal`)**: on the real segment `0 < b < xi_*`,
  `((FStar b).re - pi / xi_*) / zetaReal xi_* b -> -2 sqrt 2 / xi_*` as `b -> xi_*^-`.
  The proof uses `2 arcsin(w) - pi = -2 arccos(w)`, `sqrt(1 - w^2) = sin(arccos w)`,
  `theta / sin theta -> 1` as `theta -> 0`, and `(xi_* - b) / sqrt(1 - sinh^2(pi b)) -> 0`.
* **Uniform bounds and integrability** of the slit and strip-edge integrands on `(0, 1)`:
  - `slit_integrand_bound`: `0 <= (pi / xi_* - pi / slitX 1 v) / v^2 <= M_slit` for `v in (0, 1)`,
    giving `slit_integrand_intervalIntegrable`;
  - `rStar_le`: `0 <= rStar u <= 8 log 3 + 2 pi` for all `u >= 0`, giving
    `rStar_edgeU0_intervalIntegrable`.
* **Step 4 (`FStar_poisson_tip_limit`)**: dividing `FStarSub_eq_H2_slit` by `xi = zetaReal xi_* b > 0`
  and passing to the limit `b -> xi_*^-` (`xi -> 0+`) via dominated convergence yields
  `-2 sqrt 2 / xi_* = 2 * ∫_0^1 (1 / slitX 1 v - 1 / xi_*) / v^2 dv + szD0 / 2 - 2 / xi_*`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Step 3: Tip expansion `((FStar b).re - pi / xi_*) / zetaReal xi_* b -> -2 sqrt 2 / xi_*` -/

lemma tendsto_id_div_sin_zero :
    Tendsto (fun θ : ℝ => θ / Real.sin θ) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have h1 : Tendsto (slope Real.sin 0) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa [Real.cos_zero] using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
  have h2 : Tendsto (fun θ : ℝ => Real.sin θ / θ) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    refine h1.congr' (Eventually.of_forall fun θ => ?_)
    simp [slope_def_field, Real.sin_zero]
  have h3 : Tendsto (fun θ : ℝ => (Real.sin θ / θ)⁻¹) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)⁻¹) :=
    h2.inv₀ one_ne_zero
  rw [inv_one] at h3
  refine h3.congr' (Eventually.of_forall fun θ => ?_)
  rw [inv_div]

lemma tendsto_zetaReal_xiStar :
    Tendsto (zetaReal xiStar) (𝓝[<] xiStar) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : ContinuousAt (fun b : ℝ => √(1 - Real.sinh (π * b) ^ 2) / Real.cosh (π * b)) xiStar := by
      have h1 : ContinuousAt (fun b : ℝ => √(1 - Real.sinh (π * b) ^ 2)) xiStar := by fun_prop
      have h2 : ContinuousAt (fun b : ℝ => Real.cosh (π * b)) xiStar := by fun_prop
      exact h1.div h2 (Real.cosh_pos _).ne'
    have hval : √(1 - Real.sinh (π * xiStar) ^ 2) / Real.cosh (π * xiStar) = 0 := by
      rw [sinh_pi_mul_xiStar]; simp
    have hlim : Tendsto (fun b : ℝ => √(1 - Real.sinh (π * b) ^ 2) / Real.cosh (π * b))
        (𝓝[<] xiStar) (𝓝 0) := by
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' (Eventually.of_forall fun b => ?_)
    unfold zetaReal
    rw [aOfBt_xiStar]
  · filter_upwards [Ioo_mem_nhdsLT xiStar_pos] with b hb
    show 0 < zetaReal xiStar b
    unfold zetaReal
    have hlt := sinh_sq_lt_aOfBt hb.1.le hb.2
    exact div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.cosh_pos _)

lemma tendsto_arccos_sinh_div_sqrt :
    Tendsto (fun b : ℝ => Real.arccos (Real.sinh (π * b)) / √(1 - Real.sinh (π * b) ^ 2))
      (𝓝[<] xiStar) (𝓝 1) := by
  have hθ : Tendsto (fun b : ℝ => Real.arccos (Real.sinh (π * b))) (𝓝[<] xiStar) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun b : ℝ => Real.arccos (Real.sinh (π * b))) := by fun_prop
      have hval : Real.arccos (Real.sinh (π * xiStar)) = 0 := by
        rw [sinh_pi_mul_xiStar, Real.arccos_one]
      rw [← hval]
      exact (hc.tendsto xiStar).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT xiStar_pos] with b hb
      have hw : Real.sinh (π * b) < 1 := by
        rw [← sinh_pi_mul_xiStar]
        exact Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hb.2 Real.pi_pos)
      exact (Real.arccos_pos.mpr hw).ne'
  have hcomp := tendsto_id_div_sin_zero.comp hθ
  refine hcomp.congr' (Eventually.of_forall fun b => ?_)
  simp only [Function.comp_apply, Real.sin_arccos]

lemma tendsto_sub_div_sqrt_one_sub_sinh_sq :
    Tendsto (fun b : ℝ => (xiStar - b) / √(1 - Real.sinh (π * b) ^ 2))
      (𝓝[<] xiStar) (𝓝 0) := by
  have hderiv : HasDerivAt (fun b : ℝ => Real.sinh (π * b)) (π * √2) xiStar := by
    have h1 : HasDerivAt (fun b : ℝ => π * b) π xiStar := by
      simpa using (hasDerivAt_id xiStar).const_mul π
    have h2 : HasDerivAt (fun b : ℝ => Real.sinh (π * b)) (Real.cosh (π * xiStar) * π) xiStar := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sinh (π * xiStar)).comp xiStar h1
    rw [cosh_pi_mul_xiStar, mul_comm] at h2
    exact h2
  have hslope : Tendsto (fun b : ℝ => (Real.sinh (π * b) - 1) / (b - xiStar))
      (𝓝[≠] xiStar) (𝓝 (π * √2)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hderiv
    refine h.congr' (Eventually.of_forall fun b => ?_)
    simp [slope_def_field, sinh_pi_mul_xiStar]
  have hslope' : Tendsto (fun b : ℝ => (1 - Real.sinh (π * b)) / (xiStar - b))
      (𝓝[<] xiStar) (𝓝 (π * √2)) := by
    refine (hslope.mono_left (nhdsWithin_mono _ fun _ h => ne_of_lt h)).congr'
      (Eventually.of_forall fun b => ?_)
    have : (1 - Real.sinh (π * b)) / (xiStar - b) = (Real.sinh (π * b) - 1) / (b - xiStar) := by
      rw [show 1 - Real.sinh (π * b) = -(Real.sinh (π * b) - 1) by ring,
        show xiStar - b = -(b - xiStar) by ring, neg_div_neg_eq]
    exact this.symm
  have hinv : Tendsto (fun b : ℝ => (xiStar - b) / (1 - Real.sinh (π * b)))
      (𝓝[<] xiStar) (𝓝 (π * √2)⁻¹) := by
    have hne : π * √2 ≠ 0 := by positivity
    refine (hslope'.inv₀ hne).congr' (Eventually.of_forall fun b => ?_)
    rw [inv_div]
  have hsub : Tendsto (fun b : ℝ => xiStar - b) (𝓝[<] xiStar) (𝓝 0) := by
    have hc : Continuous (fun b : ℝ => xiStar - b) := by fun_prop
    simpa [sub_self] using (hc.tendsto xiStar).mono_left nhdsWithin_le_nhds
  have h1p : Tendsto (fun b : ℝ => 1 + Real.sinh (π * b)) (𝓝[<] xiStar) (𝓝 2) := by
    have hc : Continuous (fun b : ℝ => 1 + Real.sinh (π * b)) := by fun_prop
    have hval : 1 + Real.sinh (π * xiStar) = 2 := by rw [sinh_pi_mul_xiStar]; norm_num
    rw [← hval]
    exact (hc.tendsto xiStar).mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun b : ℝ =>
      (xiStar - b) * ((xiStar - b) / (1 - Real.sinh (π * b))) / (1 + Real.sinh (π * b)))
      (𝓝[<] xiStar) (𝓝 0) := by
    have h := (hsub.mul hinv).div h1p two_ne_zero
    convert h using 1
    simp
  have hsqrt : Tendsto (fun b : ℝ =>
      √((xiStar - b) * ((xiStar - b) / (1 - Real.sinh (π * b))) / (1 + Real.sinh (π * b))))
      (𝓝[<] xiStar) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at h
    exact h
  refine hsqrt.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT xiStar_pos] with b hb
  have hw0 : 0 < Real.sinh (π * b) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hb.1)
  have hw1 : Real.sinh (π * b) < 1 := by
    rw [← sinh_pi_mul_xiStar]
    exact Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hb.2 Real.pi_pos)
  have h1mw2 : 0 < 1 - Real.sinh (π * b) ^ 2 := by nlinarith
  have hq0 : 0 ≤ (xiStar - b) / √(1 - Real.sinh (π * b) ^ 2) :=
    div_nonneg (by linarith [hb.2]) (Real.sqrt_nonneg _)
  have hsq_eq : ((xiStar - b) / √(1 - Real.sinh (π * b) ^ 2)) ^ 2 =
      (xiStar - b) * ((xiStar - b) / (1 - Real.sinh (π * b))) / (1 + Real.sinh (π * b)) := by
    rw [div_pow, Real.sq_sqrt h1mw2.le]
    have hfac : 1 - Real.sinh (π * b) ^ 2 = (1 - Real.sinh (π * b)) * (1 + Real.sinh (π * b)) := by
      ring
    rw [hfac]
    field_simp [show 1 - Real.sinh (π * b) ≠ 0 by linarith,
      show 1 + Real.sinh (π * b) ≠ 0 by linarith]
  rw [← hsq_eq, Real.sqrt_sq hq0]

/-- **Step 3 of half (B) (`isl:H2`(1), `isl:eq-H26`)**: tip expansion of `F_*` as `b -> xi_*^-`:
`((FStar b).re - pi / xi_*) / zetaReal xi_* b -> -2 sqrt 2 / xi_*`. -/
theorem tendsto_FStarSub_div_zetaReal :
    Tendsto (fun b : ℝ => ((FStar (b : ℂ)).re - π / xiStar) / zetaReal xiStar b)
      (𝓝[<] xiStar) (𝓝 (-2 * √2 / xiStar)) := by
  have hch : Tendsto (fun b : ℝ => Real.cosh (π * b) / b) (𝓝[<] xiStar) (𝓝 (√2 / xiStar)) := by
    have hc : ContinuousAt (fun b : ℝ => Real.cosh (π * b) / b) xiStar :=
      (by fun_prop : ContinuousAt (fun b : ℝ => Real.cosh (π * b)) xiStar).div
        continuousAt_id xiStar_pos.ne'
    rw [← cosh_pi_mul_xiStar]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hterm1 : Tendsto (fun b : ℝ =>
      -2 * (Real.arccos (Real.sinh (π * b)) / √(1 - Real.sinh (π * b) ^ 2)) *
        (Real.cosh (π * b) / b))
      (𝓝[<] xiStar) (𝓝 (-2 * √2 / xiStar)) := by
    have h := (tendsto_arccos_sinh_div_sqrt.const_mul (-2 : ℝ)).mul hch
    convert h using 2
    ring
  have hpref : Tendsto (fun b : ℝ => π * Real.cosh (π * b) / (b * xiStar))
      (𝓝[<] xiStar) (𝓝 (π * √2 / (xiStar * xiStar))) := by
    have hc : ContinuousAt (fun b : ℝ => π * Real.cosh (π * b) / (b * xiStar)) xiStar :=
      (by fun_prop : ContinuousAt (fun b : ℝ => π * Real.cosh (π * b)) xiStar).div
        (continuousAt_id.mul continuousAt_const) (mul_ne_zero xiStar_pos.ne' xiStar_pos.ne')
    rw [← cosh_pi_mul_xiStar]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hterm2 : Tendsto (fun b : ℝ =>
      (π * Real.cosh (π * b) / (b * xiStar)) *
        ((xiStar - b) / √(1 - Real.sinh (π * b) ^ 2)))
      (𝓝[<] xiStar) (𝓝 0) := by
    simpa using hpref.mul tendsto_sub_div_sqrt_one_sub_sinh_sq
  have hsum : Tendsto (fun b : ℝ =>
      -2 * (Real.arccos (Real.sinh (π * b)) / √(1 - Real.sinh (π * b) ^ 2)) *
        (Real.cosh (π * b) / b) +
      (π * Real.cosh (π * b) / (b * xiStar)) *
        ((xiStar - b) / √(1 - Real.sinh (π * b) ^ 2)))
      (𝓝[<] xiStar) (𝓝 (-2 * √2 / xiStar)) := by
    simpa using hterm1.add hterm2
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT xiStar_pos] with b hb
  rw [FStar_ofReal hb.1 hb.2, Complex.ofReal_re]
  unfold zetaReal
  rw [aOfBt_xiStar]
  have hw0 : 0 < Real.sinh (π * b) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hb.1)
  have hw1 : Real.sinh (π * b) < 1 := by
    rw [← sinh_pi_mul_xiStar]
    exact Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hb.2 Real.pi_pos)
  have h1mw2 : 0 < 1 - Real.sinh (π * b) ^ 2 := by nlinarith
  have hsq_ne : √(1 - Real.sinh (π * b) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mw2).ne'
  have hch_ne : Real.cosh (π * b) ≠ 0 := (Real.cosh_pos _).ne'
  have hb_ne : b ≠ 0 := hb.1.ne'
  have hxi_ne : xiStar ≠ 0 := xiStar_pos.ne'
  have harccos : Real.arccos (Real.sinh (π * b)) = π / 2 - Real.arcsin (Real.sinh (π * b)) := rfl
  rw [harccos]
  field_simp [hsq_ne, hch_ne, hb_ne, hxi_ne]
  ring

/-! ### Uniform bounds and integrability of the slit and strip-edge integrands -/

/-- `arsinh y - arsinh 1 <= y - 1` for `y >= 1` (since `arsinh' t = (1 + t^2)^{-1/2} <= 1`). -/
lemma arsinh_sub_one_le {y : ℝ} (hy : 1 ≤ y) :
    Real.arsinh y - Real.arsinh 1 ≤ y - 1 := by
  rcases hy.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.arsinh (fun t => (√(1 + t ^ 2))⁻¹) hlt
      Real.continuous_arsinh.continuousOn (fun t _ => Real.hasDerivAt_arsinh t)
    have hle : (√(1 + c ^ 2))⁻¹ ≤ 1 := by
      have h1 : 1 ≤ √(1 + c ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg c]
      exact inv_le_one_of_one_le₀ h1
    rw [hc, div_le_iff₀ (by linarith)] at hle
    linarith

lemma xiStar_le_slitX_one {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    xiStar ≤ slitX 1 v := by
  unfold xiStar slitX
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply Real.arsinh_le_arsinh.mpr
  have h1 : 0 < 1 - v ^ 2 := by nlinarith
  rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ h1]
  nlinarith

/-- Near the tip `v = 0`, `slitX 1 v - xi_* <= v^2 / (pi * (1 - v^2))` for `0 <= v < 1`. -/
lemma slitX_one_sub_xiStar_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    slitX 1 v - xiStar ≤ v ^ 2 / (π * (1 - v ^ 2)) := by
  have h1 : 0 < 1 - v ^ 2 := by nlinarith
  set y : ℝ := √((1 + v ^ 2) / (1 - v ^ 2)) with hy_def
  have hy1 : 1 ≤ y := by
    rw [hy_def, Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ h1]; nlinarith
  have hy2 : y ^ 2 = (1 + v ^ 2) / (1 - v ^ 2) := by
    rw [hy_def, Real.sq_sqrt (by positivity)]
  have hsub : y - 1 ≤ v ^ 2 / (1 - v ^ 2) := by
    have hprod : (y - 1) * (y + 1) = 2 * v ^ 2 / (1 - v ^ 2) := by
      have : (y - 1) * (y + 1) = y ^ 2 - 1 := by ring
      rw [this, hy2]
      field_simp [h1.ne']
      ring
    have hge2 : 2 ≤ y + 1 := by linarith
    have h0 : 0 ≤ y - 1 := by linarith
    have h2 : (y - 1) * 2 ≤ 2 * (v ^ 2 / (1 - v ^ 2)) := by
      calc (y - 1) * 2 ≤ (y - 1) * (y + 1) := mul_le_mul_of_nonneg_left hge2 h0
        _ = 2 * v ^ 2 / (1 - v ^ 2) := hprod
        _ = 2 * (v ^ 2 / (1 - v ^ 2)) := mul_div_assoc _ _ _
    linarith
  unfold slitX xiStar
  have hrw : v ^ 2 / (π * (1 - v ^ 2)) = (v ^ 2 / (1 - v ^ 2)) / π := by
    rw [div_div, mul_comm]
  rw [← sub_div, hrw]
  exact div_le_div_of_nonneg_right ((arsinh_sub_one_le hy1).trans hsub) Real.pi_pos.le

/-- Uniform constant bound for `(pi / xi_* - pi / slitX 1 v) / v^2` on `(0, 1)`. -/
noncomputable def slitIntegrandBound : ℝ :=
  max (4 / (3 * xiStar ^ 2)) (4 * π / xiStar)

lemma slitIntegrandBound_pos : 0 < slitIntegrandBound :=
  lt_of_lt_of_le (by have := xiStar_pos; positivity) (le_max_left _ _)

/-- Pointwise bound `0 <= (pi / xi_* - pi / slitX 1 v) / v^2 <= slitIntegrandBound` on `(0, 1)`. -/
lemma slit_integrand_bound {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    0 ≤ (π / xiStar - π / slitX 1 v) / v ^ 2 ∧
      (π / xiStar - π / slitX 1 v) / v ^ 2 ≤ slitIntegrandBound := by
  have hx_ge : xiStar ≤ slitX 1 v := xiStar_le_slitX_one hv0.le hv1
  have hx_pos : 0 < slitX 1 v := xiStar_pos.trans_le hx_ge
  have hdiff_nonneg : 0 ≤ π / xiStar - π / slitX 1 v := by
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_left Real.pi_pos.le xiStar_pos hx_ge
  refine ⟨div_nonneg hdiff_nonneg (sq_nonneg v), ?_⟩
  by_cases hv : v ≤ 1 / 2
  · refine le_trans ?_ (le_max_left _ _)
    have h1mv : 3 / 4 ≤ 1 - v ^ 2 := by nlinarith
    have h1mv_pos : 0 < 1 - v ^ 2 := by linarith
    have hsub := slitX_one_sub_xiStar_le hv0.le hv1
    have heq : (π / xiStar - π / slitX 1 v) / v ^ 2 =
        π * (slitX 1 v - xiStar) / (xiStar * slitX 1 v * v ^ 2) := by
      field_simp [xiStar_pos.ne', hx_pos.ne', hv0.ne']
    rw [heq]
    calc π * (slitX 1 v - xiStar) / (xiStar * slitX 1 v * v ^ 2)
        ≤ π * (v ^ 2 / (π * (1 - v ^ 2))) / (xiStar * xiStar * v ^ 2) := by
          apply div_le_div₀ (by positivity)
          · exact mul_le_mul_of_nonneg_left hsub Real.pi_pos.le
          · exact mul_pos (mul_pos xiStar_pos xiStar_pos) (sq_pos_of_pos hv0)
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hx_ge xiStar_pos.le) (sq_nonneg v)
      _ = 1 / (xiStar ^ 2 * (1 - v ^ 2)) := by
          field_simp [Real.pi_ne_zero, xiStar_pos.ne', hv0.ne', h1mv_pos.ne']
      _ ≤ 4 / (3 * xiStar ^ 2) := by
          rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos xiStar_pos) h1mv_pos)
            (mul_pos (by norm_num) (sq_pos_of_pos xiStar_pos))]
          nlinarith [sq_pos_of_pos xiStar_pos]
  · refine le_trans ?_ (le_max_right _ _)
    have hv' : 1 / 2 < v := not_le.mp hv
    have hv2 : 1 / 4 ≤ v ^ 2 := by nlinarith
    have htop : π / xiStar - π / slitX 1 v ≤ π / xiStar := by
      linarith [div_nonneg Real.pi_pos.le hx_pos.le]
    calc (π / xiStar - π / slitX 1 v) / v ^ 2
        ≤ (π / xiStar) / (1 / 4) :=
          div_le_div₀ (by have := xiStar_pos; positivity) htop (by norm_num) hv2
      _ = 4 * π / xiStar := by ring

lemma slitX_one_measurable : Measurable (slitX 1) := by
  unfold slitX
  exact (Real.continuous_arsinh.measurable.comp (by fun_prop)).div_const π

lemma slit_integrand_intervalIntegrable :
    IntervalIntegrable (fun v : ℝ => (π / slitX 1 v - π / xiStar) / v ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, integrableOn_Ioc_iff_integrableOn_Ioo]
  have hm : Measurable (fun v : ℝ => (π / slitX 1 v - π / xiStar) / v ^ 2) := by
    have := slitX_one_measurable
    fun_prop
  refine Measure.integrableOn_of_bounded (M := slitIntegrandBound) (by simp) hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun v hv => ?_)
  have hb := slit_integrand_bound hv.1 hv.2
  rw [Real.norm_eq_abs, ← abs_neg, show -((π / slitX 1 v - π / xiStar) / v ^ 2) =
    (π / xiStar - π / slitX 1 v) / v ^ 2 by ring, abs_of_nonneg hb.1]
  exact hb.2

/-- Uniform bound on `rStar u` for all `u >= 0`: `0 <= rStar u <= 8 log 3 + 2 pi`. -/
lemma rStar_nonneg_and_le {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ rStar u ∧ rStar u ≤ 8 * Real.log 3 + 2 * π := by
  unfold rStar
  set y : ℝ := Real.cosh (π * u) with hy_def
  have hy1 : 1 ≤ y := Real.one_le_cosh (π * u)
  have hden_pos : 0 < u ^ 2 + 1 / 4 := by positivity
  have hars_nonneg : 0 ≤ Real.arsinh y := Real.arsinh_nonneg_iff.mpr (by linarith)
  refine ⟨by positivity, ?_⟩
  have hcosh_le : y ≤ Real.exp (π * u) := by
    rw [hy_def, Real.cosh_eq]
    have h1 : Real.exp (-(π * u)) ≤ Real.exp (π * u) :=
      Real.exp_le_exp.mpr (by linarith [mul_nonneg Real.pi_pos.le hu])
    linarith
  have hsqrt_le : √(1 + y ^ 2) ≤ 2 * y := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have harg_le : y + √(1 + y ^ 2) ≤ 3 * Real.exp (π * u) := by linarith
  have harg_pos : 0 < y + √(1 + y ^ 2) := by positivity
  have hars_le : Real.arsinh y ≤ Real.log 3 + π * u := by
    calc Real.arsinh y = Real.log (y + √(1 + y ^ 2)) := rfl
      _ ≤ Real.log (3 * Real.exp (π * u)) := Real.log_le_log harg_pos harg_le
      _ = Real.log 3 + π * u := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hden_ge1 : 1 / 4 ≤ u ^ 2 + 1 / 4 := by nlinarith
  have hden_geu : u ≤ u ^ 2 + 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  calc 2 * Real.arsinh y / (u ^ 2 + 1 / 4)
      ≤ 2 * (Real.log 3 + π * u) / (u ^ 2 + 1 / 4) :=
        div_le_div_of_nonneg_right (by linarith) hden_pos.le
    _ = 2 * Real.log 3 / (u ^ 2 + 1 / 4) + 2 * π * (u / (u ^ 2 + 1 / 4)) := by ring
    _ ≤ 2 * Real.log 3 / (1 / 4) + 2 * π * 1 := by
        apply add_le_add
        · exact div_le_div_of_nonneg_left (by linarith) (by norm_num) hden_ge1
        · exact mul_le_mul_of_nonneg_left ((div_le_one hden_pos).mpr hden_geu) (by positivity)
    _ = 8 * Real.log 3 + 2 * π := by ring

lemma edgeU0_nonneg {s : ℝ} (hs0 : 0 ≤ s) : 0 ≤ edgeU0 s := by
  unfold edgeU0
  apply div_nonneg _ Real.pi_pos.le
  rw [Real.arsinh_nonneg_iff]
  positivity

lemma rStar_edgeU0_measurable : Measurable (fun s : ℝ => rStar (edgeU0 s)) := by
  have he : Measurable edgeU0 := by
    unfold edgeU0
    exact (Real.continuous_arsinh.measurable.comp (by fun_prop)).div_const π
  have hr : Measurable rStar := by
    unfold rStar
    exact ((Real.continuous_arsinh.measurable.comp (by fun_prop)).const_mul 2).div (by fun_prop)
  exact hr.comp he

/-- Integrability of the integrand `s ↦ rStar (edgeU0 s)` defining `szD0` on `[0, 1]` (`isl:eq-H26`). -/
theorem rStar_edgeU0_intervalIntegrable :
    IntervalIntegrable (fun s : ℝ => rStar (edgeU0 s)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, integrableOn_Ioc_iff_integrableOn_Ioo]
  refine Measure.integrableOn_of_bounded (M := 8 * Real.log 3 + 2 * π) (by simp)
    rStar_edgeU0_measurable.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_)
  have hb := rStar_nonneg_and_le (edgeU0_nonneg hs.1.le)
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2

/-! ### Step 4: Dominated convergence as `xi -> 0+` and the Poisson tip-limit identity -/

lemma tendsto_slit_integral :
    Tendsto (fun ξ : ℝ => ∫ v in (0 : ℝ)..1, (π / slitX 1 v - π / xiStar) / (ξ ^ 2 + v ^ 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ v in (0 : ℝ)..1, (π / slitX 1 v - π / xiStar) / v ^ 2)) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => slitIntegrandBound) ?_ ?_
    (integrableOn_const (by simp)) ?_
  · refine Eventually.of_forall fun ξ => ?_
    have hm : Measurable (fun v : ℝ => (π / slitX 1 v - π / xiStar) / (ξ ^ 2 + v ^ 2)) := by
      have := slitX_one_measurable
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ξ hξ
    have hne1 : ∀ᵐ v : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)), v ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne1' : ∀ᵐ v : ℝ, v ≠ 1 := by simp [ae_iff, measure_singleton]
      filter_upwards [hne1'] with v hv _
      exact hv
    have hmem : ∀ᵐ v : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)), v ∈ Ioc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [hmem, hne1] with v hv hv1
    have hvlt : v < 1 := lt_of_le_of_ne hv.2 hv1
    have hb := slit_integrand_bound hv.1 hvlt
    have hx_ge := xiStar_le_slitX_one hv.1.le hvlt
    have hdiff_nonneg : 0 ≤ π / xiStar - π / slitX 1 v := by
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_left Real.pi_pos.le xiStar_pos hx_ge
    rw [Real.norm_eq_abs, ← abs_neg,
      show -((π / slitX 1 v - π / xiStar) / (ξ ^ 2 + v ^ 2)) =
        (π / xiStar - π / slitX 1 v) / (ξ ^ 2 + v ^ 2) by ring,
      abs_of_nonneg (div_nonneg hdiff_nonneg (by positivity))]
    calc (π / xiStar - π / slitX 1 v) / (ξ ^ 2 + v ^ 2)
        ≤ (π / xiStar - π / slitX 1 v) / v ^ 2 :=
          div_le_div_of_nonneg_left hdiff_nonneg (sq_pos_of_pos hv.1) (by nlinarith [sq_nonneg ξ])
      _ ≤ slitIntegrandBound := hb.2
  · have hmem : ∀ᵐ v : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)), v ∈ Ioc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [hmem] with v hv
    have hc : ContinuousAt (fun ξ : ℝ => (π / slitX 1 v - π / xiStar) / (ξ ^ 2 + v ^ 2)) 0 :=
      continuousAt_const.div ((continuousAt_id.pow 2).add continuousAt_const)
        (by rw [zero_pow two_ne_zero, zero_add]; exact (sq_pos_of_pos hv.1).ne')
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

lemma tendsto_edge_integral :
    Tendsto (fun ξ : ℝ => ∫ s in (0 : ℝ)..1, (rStar (edgeU0 s) / 2 - π / xiStar) / (1 + ξ ^ 2 * s ^ 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s in (0 : ℝ)..1, (rStar (edgeU0 s) / 2 - π / xiStar))) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  set M : ℝ := (8 * Real.log 3 + 2 * π) / 2 + π / xiStar with hM_def
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    (integrableOn_const (by simp)) ?_
  · refine Eventually.of_forall fun ξ => ?_
    have hm : Measurable (fun s : ℝ => (rStar (edgeU0 s) / 2 - π / xiStar) / (1 + ξ ^ 2 * s ^ 2)) := by
      have := rStar_edgeU0_measurable
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ξ hξ
    have hne1 : ∀ᵐ s : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)), s ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne1' : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
      filter_upwards [hne1'] with s hs _
      exact hs
    have hmem : ∀ᵐ s : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)), s ∈ Ioc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [hmem, hne1] with s hs _
    have hden : 1 ≤ 1 + ξ ^ 2 * s ^ 2 := by nlinarith [mul_nonneg (sq_nonneg ξ) (sq_nonneg s)]
    have hb := rStar_nonneg_and_le (edgeU0_nonneg hs.1.le)
    rw [norm_div, Real.norm_of_nonneg (show 0 ≤ 1 + ξ ^ 2 * s ^ 2 by linarith)]
    calc ‖rStar (edgeU0 s) / 2 - π / xiStar‖ / (1 + ξ ^ 2 * s ^ 2)
        ≤ ‖rStar (edgeU0 s) / 2 - π / xiStar‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden
      _ = ‖rStar (edgeU0 s) / 2 - π / xiStar‖ := div_one _
      _ ≤ ‖rStar (edgeU0 s) / 2‖ + ‖π / xiStar‖ := norm_sub_le _ _
      _ = rStar (edgeU0 s) / 2 + π / xiStar := by
          rw [Real.norm_of_nonneg (by linarith [hb.1]),
            Real.norm_of_nonneg (div_nonneg Real.pi_pos.le xiStar_pos.le)]
      _ ≤ M := by rw [hM_def]; linarith [hb.2]
  · refine ae_of_all _ fun s => ?_
    have hc : ContinuousAt (fun ξ : ℝ => (rStar (edgeU0 s) / 2 - π / xiStar) / (1 + ξ ^ 2 * s ^ 2)) 0 :=
      continuousAt_const.div (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const))
        (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **Step 4 of half (B) (`isl:H2`(1), `isl:eq-H26`)**: dividing the Poisson representation
`FStarSub_eq_H2_slit` by `zetaReal xi_* b` and taking `b -> xi_*^-` yields
`-2 sqrt 2 / xi_* = 2 * ∫_0^1 (1 / slitX 1 v - 1 / xi_*) / v^2 dv + szD0 / 2 - 2 / xi_*`. -/
theorem FStar_poisson_tip_limit :
    -2 * √2 / xiStar =
      2 * (∫ v in (0 : ℝ)..1, (1 / slitX 1 v - 1 / xiStar) / v ^ 2) +
        szD0 / 2 - 2 / xiStar := by
  have hrhs_lim : Tendsto (fun b : ℝ =>
      2 / π * (∫ v in (0 : ℝ)..1, (π / slitX 1 v - π / xiStar) / (zetaReal xiStar b ^ 2 + v ^ 2)) +
      2 / π * (∫ s in (0 : ℝ)..1, (rStar (edgeU0 s) / 2 - π / xiStar) /
        (1 + zetaReal xiStar b ^ 2 * s ^ 2)))
      (𝓝[<] xiStar)
      (𝓝 (2 / π * (∫ v in (0 : ℝ)..1, (π / slitX 1 v - π / xiStar) / v ^ 2) +
          2 / π * (∫ s in (0 : ℝ)..1, (rStar (edgeU0 s) / 2 - π / xiStar)))) :=
    ((tendsto_slit_integral.comp tendsto_zetaReal_xiStar).const_mul (2 / π)).add
      ((tendsto_edge_integral.comp tendsto_zetaReal_xiStar).const_mul (2 / π))
  have hlhs_eq : (fun b : ℝ => ((FStar (b : ℂ)).re - π / xiStar) / zetaReal xiStar b) =ᶠ[𝓝[<] xiStar]
      (fun b : ℝ =>
        2 / π * (∫ v in (0 : ℝ)..1, (π / slitX 1 v - π / xiStar) / (zetaReal xiStar b ^ 2 + v ^ 2)) +
        2 / π * (∫ s in (0 : ℝ)..1, (rStar (edgeU0 s) / 2 - π / xiStar) /
          (1 + zetaReal xiStar b ^ 2 * s ^ 2))) := by
    filter_upwards [Ioo_mem_nhdsLT xiStar_pos] with b hb
    set ξ := zetaReal xiStar b with hξ_def
    have hξ : 0 < ξ := by
      rw [hξ_def]; unfold zetaReal
      exact div_pos (Real.sqrt_pos.mpr (by linarith [sinh_sq_lt_aOfBt hb.1.le hb.2]))
        (Real.cosh_pos _)
    have hH2 := FStarSub_eq_H2_slit hb.1.le hb.2
    rw [hH2, ← hξ_def, add_div]
    congr 1
    · rw [mul_div_assoc, ← intervalIntegral.integral_div]
      congr 1; apply intervalIntegral.integral_congr; intro v _; field_simp [hξ.ne']
    · rw [mul_div_assoc, ← intervalIntegral.integral_div]
      congr 1; apply intervalIntegral.integral_congr; intro s _; field_simp [hξ.ne']
  have heq : -2 * √2 / xiStar =
      2 / π * (∫ v in (0 : ℝ)..1, (π / slitX 1 v - π / xiStar) / v ^ 2) +
      2 / π * (∫ s in (0 : ℝ)..1, (rStar (edgeU0 s) / 2 - π / xiStar)) :=
    tendsto_nhds_unique tendsto_FStarSub_div_zetaReal (hrhs_lim.congr' hlhs_eq.symm)
  have hslit : 2 / π * (∫ v in (0 : ℝ)..1, (π / slitX 1 v - π / xiStar) / v ^ 2) =
      2 * (∫ v in (0 : ℝ)..1, (1 / slitX 1 v - 1 / xiStar) / v ^ 2) := by
    have hfun : (fun v : ℝ => (π / slitX 1 v - π / xiStar) / v ^ 2) =
        fun v : ℝ => π * ((1 / slitX 1 v - 1 / xiStar) / v ^ 2) := by
      funext v; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    field_simp [Real.pi_ne_zero]
  have hedge : 2 / π * (∫ s in (0 : ℝ)..1, (rStar (edgeU0 s) / 2 - π / xiStar)) =
      szD0 / 2 - 2 / xiStar := by
    rw [intervalIntegral.integral_sub (rStar_edgeU0_intervalIntegrable.div_const 2)
      intervalIntegrable_const, intervalIntegral.integral_div, intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    unfold szD0
    field_simp [Real.pi_ne_zero]
  rw [heq, hslit, hedge]
  ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.tendsto_FStarSub_div_zetaReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.tendsto_FStarSub_div_zetaReal

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rStar_edgeU0_intervalIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rStar_edgeU0_intervalIntegrable

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.FStar_poisson_tip_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.FStar_poisson_tip_limit

end FormalResearch.ModularBootstrap.Spin.SpinZ
