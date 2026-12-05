module

public import FormalResearch.ModularBootstrap.Spin.SpinZFStarTipLimit

/-!
# SPIN-Z: the `d_0` identity and right derivative of `f_{kappa_*}` at `0` (`isl:H2`(1), `isl:eq-H26`)

Paper II, `CFT/modular_bootstrap/paper/spinning_integer_multipliers.tex`, Section `isl:H2`(1),
formula `isl:eq-H26` (step 5 of half (B), and assembly with half (A) from `SpinZTipDeriv`):

* **Step 5 (`slit_integral_eq`)**:
  `∫_0^1 (1 / slitX 1 v - 1 / xi_*) / v^2 dv = 1 / xi_* - (1 / pi) ∫_0^∞ ds / szX xi_* s ^ 2`.
  Using the smooth parameterisation `d0SlitV s = sinh s / sqrt(1 + cosh^2 s)` (`s in (0, ∞)`),
  which satisfies `slitX 1 (d0SlitV s) = szX xi_* s` and `(szX xi_*)' s = d0SlitV s / pi`, the
  function `slitK s = (1 / xi_* - 1 / szX xi_* s) / d0SlitV s` has derivative
  `1 / (pi * szX xi_* s ^ 2) + ((1 / slitX 1 (d0SlitV s) - 1 / xi_*) / d0SlitV s ^ 2) * d0SlitV' s`.
  Integrating on `[a, b]` combines the fundamental theorem of calculus and substitution
  `u = d0SlitV s`, and letting `a -> 0+`, `b -> +∞` gives `slit_integral_eq`.
* **Half (B) (`szD0_eq`)**: substituting `slit_integral_eq` into `FStar_poisson_tip_limit` gives
  `szD0 = (4 / pi) * ∫_0^∞ ds / szX xi_* s ^ 2 - 4 * sqrt 2 / xi_*`.
* **Full `d_0` identity (`hasDerivWithinAt_szF12_kappaStar_zero_szD0`)**: combining `szD0_eq`
  with half (A) (`hasDerivWithinAt_szF12_kappaStar_zero`) yields
  `HasDerivWithinAt (szF12 kappaStar) szD0 (Ici 0) 0`.
-/

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Smooth parameterisation `d0SlitV` of the slit coordinate by `s in (0, ∞)` -/

/-- Smooth bijection `(0, ∞) -> (0, 1)` mapping `s` to `v = sinh s / sqrt(1 + cosh^2 s)`,
so that `slitX 1 (d0SlitV s) = szX xi_* s`. -/
noncomputable def d0SlitV (s : ℝ) : ℝ :=
  Real.sinh s / √(1 + Real.cosh s ^ 2)

/-- Derivative of `d0SlitV`: `2 cosh s / ((1 + cosh^2 s) * sqrt(1 + cosh^2 s))`. -/
noncomputable def d0SlitV' (s : ℝ) : ℝ :=
  2 * Real.cosh s / ((1 + Real.cosh s ^ 2) * √(1 + Real.cosh s ^ 2))

/-- Boundary term `K(s) = (1 / xi_* - 1 / szX xi_* s) / d0SlitV s` for integration by parts. -/
noncomputable def slitK (s : ℝ) : ℝ :=
  (1 / xiStar - 1 / szX xiStar s) / d0SlitV s

lemma one_add_cosh_sq_pos (s : ℝ) : 0 < 1 + Real.cosh s ^ 2 := by positivity

lemma slitV_zero : d0SlitV 0 = 0 := by simp [d0SlitV]

lemma slitV_pos {s : ℝ} (hs : 0 < s) : 0 < d0SlitV s := by
  unfold d0SlitV
  exact div_pos (Real.sinh_pos_iff.mpr hs) (Real.sqrt_pos.mpr (one_add_cosh_sq_pos s))

lemma slitV_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ d0SlitV s := by
  unfold d0SlitV
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hs) (Real.sqrt_nonneg _)

lemma slitV_sq (s : ℝ) :
    d0SlitV s ^ 2 = Real.sinh s ^ 2 / (1 + Real.cosh s ^ 2) := by
  unfold d0SlitV
  rw [div_pow, Real.sq_sqrt (one_add_cosh_sq_pos s).le]

lemma one_sub_slitV_sq (s : ℝ) :
    1 - d0SlitV s ^ 2 = 2 / (1 + Real.cosh s ^ 2) := by
  rw [slitV_sq]
  have hden : 1 + Real.cosh s ^ 2 ≠ 0 := (one_add_cosh_sq_pos s).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq s
  field_simp [hden]
  linarith

lemma one_add_slitV_sq (s : ℝ) :
    1 + d0SlitV s ^ 2 = 2 * Real.cosh s ^ 2 / (1 + Real.cosh s ^ 2) := by
  rw [slitV_sq]
  have hden : 1 + Real.cosh s ^ 2 ≠ 0 := (one_add_cosh_sq_pos s).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq s
  field_simp [hden]
  linarith

lemma slitV_lt_one (s : ℝ) : d0SlitV s < 1 := by
  have hsq : d0SlitV s ^ 2 < 1 := by
    have hpos : 0 < 1 - d0SlitV s ^ 2 := by
      rw [one_sub_slitV_sq]
      exact div_pos zero_lt_two (one_add_cosh_sq_pos s)
    linarith
  nlinarith [sq_nonneg (d0SlitV s - 1)]

/-- Exact chart identity: `slitX 1 (d0SlitV s) = szX xi_* s` for every `s : ℝ`. -/
lemma slitX_one_slitV (s : ℝ) : slitX 1 (d0SlitV s) = szX xiStar s := by
  rw [szX_xiStar]
  unfold slitX
  congr 1
  have hrat : (1 + d0SlitV s ^ 2) / (1 - d0SlitV s ^ 2) = Real.cosh s ^ 2 := by
    rw [one_add_slitV_sq, one_sub_slitV_sq]
    have hden : 1 + Real.cosh s ^ 2 ≠ 0 := (one_add_cosh_sq_pos s).ne'
    field_simp [hden]
  rw [hrat, Real.sqrt_sq (Real.cosh_pos s).le]

lemma continuous_slitV : Continuous d0SlitV := by
  unfold d0SlitV
  refine Real.continuous_sinh.div (by fun_prop) fun s =>
    (Real.sqrt_pos.mpr (one_add_cosh_sq_pos s)).ne'

lemma continuous_slitV' : Continuous d0SlitV' := by
  unfold d0SlitV'
  refine (continuous_const.mul Real.continuous_cosh).div (by fun_prop) fun s =>
    mul_ne_zero (one_add_cosh_sq_pos s).ne' (Real.sqrt_pos.mpr (one_add_cosh_sq_pos s)).ne'

lemma hasDerivAt_slitV (s : ℝ) : HasDerivAt d0SlitV (d0SlitV' s) s := by
  have hsh : HasDerivAt Real.sinh (Real.cosh s) s := Real.hasDerivAt_sinh s
  have hch : HasDerivAt Real.cosh (Real.sinh s) s := Real.hasDerivAt_cosh s
  have hch2 : HasDerivAt (fun t : ℝ => 1 + Real.cosh t ^ 2) (2 * Real.cosh s * Real.sinh s) s := by
    have h := (hch.pow 2).const_add 1
    convert h using 1
    ring
  have hden_pos : 0 < 1 + Real.cosh s ^ 2 := one_add_cosh_sq_pos s
  have hsq : HasDerivAt (fun t : ℝ => √(1 + Real.cosh t ^ 2))
      (2 * Real.cosh s * Real.sinh s / (2 * √(1 + Real.cosh s ^ 2))) s :=
    hch2.sqrt hden_pos.ne'
  have hdiv := hsh.div hsq (Real.sqrt_pos.mpr hden_pos).ne'
  convert hdiv using 1
  · rfl
  · unfold d0SlitV'
    have hsq_ne : √(1 + Real.cosh s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
    have hsq2 : √(1 + Real.cosh s ^ 2) ^ 2 = 1 + Real.cosh s ^ 2 := Real.sq_sqrt hden_pos.le
    have hcs := Real.cosh_sq_sub_sinh_sq s
    field_simp [hsq_ne, hden_pos.ne']
    rw [hsq2]
    nlinarith

lemma hasDerivAt_szX_xiStar (s : ℝ) : HasDerivAt (szX xiStar) (d0SlitV s / π) s := by
  have hfun : szX xiStar = fun t : ℝ => Real.arsinh (Real.cosh t) / π := funext szX_xiStar
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => Real.arsinh (Real.cosh t))
      ((√(1 + Real.cosh s ^ 2))⁻¹ * Real.sinh s) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arsinh (Real.cosh s)).comp s (Real.hasDerivAt_cosh s)
  have h2 := h1.div_const π
  convert h2 using 1
  unfold d0SlitV
  ring

lemma hasDerivAt_slitK {s : ℝ} (hs : 0 < s) :
    HasDerivAt slitK
      (1 / (π * szX xiStar s ^ 2) +
        (1 / slitX 1 (d0SlitV s) - 1 / xiStar) / d0SlitV s ^ 2 * d0SlitV' s) s := by
  have hx_pos : 0 < szX xiStar s := szX_pos xiStar_pos s
  have hv_pos : 0 < d0SlitV s := slitV_pos hs
  have hinv : HasDerivAt (fun t : ℝ => (szX xiStar t)⁻¹) (-(d0SlitV s / π) / szX xiStar s ^ 2) s :=
    (hasDerivAt_szX_xiStar s).inv hx_pos.ne'
  have hnum : HasDerivAt (fun t : ℝ => 1 / xiStar - 1 / szX xiStar t)
      (d0SlitV s / π / szX xiStar s ^ 2) s := by
    have h := (hasDerivAt_const s (1 / xiStar)).sub hinv
    convert h using 1
    · funext t; simp [one_div]
    · ring
  have hdiv := hnum.div (hasDerivAt_slitV s) hv_pos.ne'
  convert hdiv using 1
  · rfl
  · rw [slitX_one_slitV s]
    field_simp [hv_pos.ne', hx_pos.ne', Real.pi_ne_zero]
    ring

lemma tendsto_slitV_atTop : Tendsto d0SlitV atTop (𝓝 1) := by
  have hcosh : Tendsto Real.cosh atTop atTop := by
    refine tendsto_atTop_mono (fun s => ?_) (Real.tendsto_exp_atTop.atTop_div_const zero_lt_two)
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-s)]
  have hden : Tendsto (fun s : ℝ => 1 + Real.cosh s ^ 2) atTop atTop := by
    have hsq : Tendsto (fun s : ℝ => Real.cosh s ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp hcosh
    exact tendsto_atTop_add_const_left atTop 1 hsq
  have hfrac : Tendsto (fun s : ℝ => 2 / (1 + Real.cosh s ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hsq : Tendsto (fun s : ℝ => d0SlitV s ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ => 1 - 2 / (1 + Real.cosh s ^ 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hfrac
    refine h1.congr' (Eventually.of_forall fun s => ?_)
    linarith [one_sub_slitV_sq s]
  have hsqrt : Tendsto (fun s : ℝ => √(d0SlitV s ^ 2)) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hsq
    rw [Real.sqrt_one] at h
    exact h
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  exact Real.sqrt_sq (slitV_nonneg hs)

/-! ### Step 5: Integration by parts on `[a, b]` and the limit `a -> 0+`, `b -> +∞` -/

lemma continuousOn_slit_integrand :
    ContinuousOn (fun u : ℝ => (1 / slitX 1 u - 1 / xiStar) / u ^ 2) (Ioo (0 : ℝ) 1) := by
  have hslit_cont : ContinuousOn (slitX 1) (Ioo (0 : ℝ) 1) := by
    unfold slitX
    refine (Real.continuous_arsinh.comp_continuousOn ?_).div_const π
    refine Real.continuous_sqrt.comp_continuousOn ?_
    refine (continuousOn_const.add (continuousOn_id.pow 2)).div
      (continuousOn_const.sub (continuousOn_id.pow 2)) fun u hu => ?_
    have : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    exact this.ne'
  refine ((continuousOn_const.div hslit_cont fun u hu =>
    (xiStar_pos.trans_le (xiStar_le_slitX_one hu.1.le hu.2)).ne').sub continuousOn_const).div
    (continuousOn_id.pow 2) fun u hu => (sq_pos_of_pos hu.1).ne'

lemma slit_integral_ab {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in d0SlitV a..d0SlitV b, (1 / slitX 1 u - 1 / xiStar) / u ^ 2 =
      slitK b - slitK a - 1 / π * ∫ s in a..b, 1 / szX xiStar s ^ 2 := by
  have hIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hcont_inv_szX : ContinuousOn (fun s : ℝ => 1 / (π * szX xiStar s ^ 2)) (Icc a b) := by
    have hx : Continuous (szX xiStar) := by
      have : szX xiStar = fun s : ℝ => Real.arsinh (Real.cosh s) / π := funext szX_xiStar
      rw [this]
      exact (Real.continuous_arsinh.comp Real.continuous_cosh).div_const π
    refine continuousOn_const.div
      (continuousOn_const.mul (hx.continuousOn.pow 2)) fun s _ => ?_
    exact mul_ne_zero Real.pi_ne_zero (sq_pos_of_pos (szX_pos xiStar_pos s)).ne'
  have himg : d0SlitV '' Icc a b ⊆ Ioo (0 : ℝ) 1 := by
    rintro u ⟨s, hs, rfl⟩
    exact ⟨slitV_pos (ha.trans_le hs.1), slitV_lt_one s⟩
  have hcont_g : ContinuousOn (fun u : ℝ => (1 / slitX 1 u - 1 / xiStar) / u ^ 2)
      (d0SlitV '' uIcc a b) := by
    rw [hIcc]
    exact continuousOn_slit_integrand.mono himg
  have hcont_comp : ContinuousOn
      (fun s : ℝ => (1 / slitX 1 (d0SlitV s) - 1 / xiStar) / d0SlitV s ^ 2 * d0SlitV' s) (Icc a b) := by
    have h1 : ContinuousOn ((fun u : ℝ => (1 / slitX 1 u - 1 / xiStar) / u ^ 2) ∘ d0SlitV) (Icc a b) :=
      (continuousOn_slit_integrand.mono himg).comp continuous_slitV.continuousOn (mapsTo_image _ _)
    exact h1.mul continuous_slitV'.continuousOn
  have hi1 : IntervalIntegrable (fun s : ℝ => 1 / (π * szX xiStar s ^ 2)) volume a b :=
    (hcont_inv_szX.mono (by rw [hIcc])).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun s : ℝ => (1 / slitX 1 (d0SlitV s) - 1 / xiStar) / d0SlitV s ^ 2 * d0SlitV' s) volume a b :=
    (hcont_comp.mono (by rw [hIcc])).intervalIntegrable
  have hftc : ∫ s in a..b,
      (1 / (π * szX xiStar s ^ 2) +
        (1 / slitX 1 (d0SlitV s) - 1 / xiStar) / d0SlitV s ^ 2 * d0SlitV' s) =
      slitK b - slitK a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => ?_) (hi1.add hi2)
    rw [hIcc] at hs
    exact hasDerivAt_slitK (ha.trans_le hs.1)
  have hsub : ∫ s in a..b,
      (1 / slitX 1 (d0SlitV s) - 1 / xiStar) / d0SlitV s ^ 2 * d0SlitV' s =
      ∫ u in d0SlitV a..d0SlitV b, (1 / slitX 1 u - 1 / xiStar) / u ^ 2 := by
    exact intervalIntegral.integral_comp_mul_deriv'
      (fun s _ => hasDerivAt_slitV s) continuous_slitV'.continuousOn hcont_g
  have hpi : ∫ s in a..b, 1 / (π * szX xiStar s ^ 2) =
      1 / π * ∫ s in a..b, 1 / szX xiStar s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s; ring
  rw [intervalIntegral.integral_add hi1 hi2, hpi, hsub] at hftc
  linarith

lemma slit_integrand_div_pi_integrableOn :
    IntegrableOn (fun u : ℝ => (1 / slitX 1 u - 1 / xiStar) / u ^ 2) (uIcc (0 : ℝ) 1) := by
  rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    slit_integrand_intervalIntegrable
  have hmul : Integrable (fun u : ℝ => 1 / π * ((π / slitX 1 u - π / xiStar) / u ^ 2))
      (volume.restrict (Ioc (0 : ℝ) 1)) := h.const_mul (1 / π)
  refine hmul.congr (ae_of_all _ fun u => ?_)
  field_simp [Real.pi_ne_zero]

/-- **Step 5 of half (B) (`isl:H2`(1), `isl:eq-H26`)**:
`∫_0^1 (1 / slitX 1 v - 1 / xi_*) / v^2 dv = 1 / xi_* - (1 / pi) ∫_0^∞ ds / szX xi_* s ^ 2`. -/
theorem slit_integral_eq :
    ∫ v in (0 : ℝ)..1, (1 / slitX 1 v - 1 / xiStar) / v ^ 2 =
      1 / xiStar - 1 / π * ∫ s in Ioi (0 : ℝ), 1 / szX xiStar s ^ 2 := by
  let a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  let b : ℕ → ℝ := fun n => (n : ℝ) + 1
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n => by positivity
  have hab : ∀ n : ℕ, a n ≤ b n := fun n => by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    exact hinv.trans h1
  have hb_top : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ha_zero : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hb_top
  have hva_zero : Tendsto (fun n => d0SlitV (a n)) atTop (𝓝 0) := by
    rw [← slitV_zero]
    exact (continuous_slitV.tendsto 0).comp ha_zero
  have hvb_one : Tendsto (fun n => d0SlitV (b n)) atTop (𝓝 1) :=
    tendsto_slitV_atTop.comp hb_top
  -- Left-hand side limit: `∫_{d0SlitV(a n)}^{d0SlitV(b n)} g u -> ∫_0^1 g u`
  let g : ℝ → ℝ := fun u => (1 / slitX 1 u - 1 / xiStar) / u ^ 2
  have hP_cont : ContinuousOn (fun t : ℝ => ∫ u in (0 : ℝ)..t, g u) (Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval slit_integrand_div_pi_integrableOn
    rw [uIcc_of_le zero_le_one] at h
    exact h
  have hva_mem : ∀ n : ℕ, d0SlitV (a n) ∈ Icc (0 : ℝ) 1 := fun n =>
    ⟨(slitV_pos (ha_pos n)).le, (slitV_lt_one (a n)).le⟩
  have hvb_mem : ∀ n : ℕ, d0SlitV (b n) ∈ Icc (0 : ℝ) 1 := fun n =>
    ⟨(slitV_pos (lt_of_lt_of_le (ha_pos n) (hab n))).le, (slitV_lt_one (b n)).le⟩
  have hPa : Tendsto (fun n => ∫ u in (0 : ℝ)..d0SlitV (a n), g u) atTop (𝓝 0) := by
    have h := (hP_cont.continuousWithinAt (left_mem_Icc.mpr zero_le_one)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hva_zero
        (Eventually.of_forall hva_mem))
    rwa [intervalIntegral.integral_same] at h
  have hPb : Tendsto (fun n => ∫ u in (0 : ℝ)..d0SlitV (b n), g u) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, g u)) :=
    (hP_cont.continuousWithinAt (right_mem_Icc.mpr zero_le_one)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hvb_one
        (Eventually.of_forall hvb_mem))
  have hlhs_lim : Tendsto (fun n => ∫ u in d0SlitV (a n)..d0SlitV (b n), g u) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, g u)) := by
    have hdiff : Tendsto (fun n => (∫ u in (0 : ℝ)..d0SlitV (b n), g u) -
        (∫ u in (0 : ℝ)..d0SlitV (a n), g u)) atTop (𝓝 (∫ u in (0 : ℝ)..1, g u)) := by
      simpa using hPb.sub hPa
    refine hdiff.congr fun n => ?_
    have hia : IntervalIntegrable g volume 0 (d0SlitV (a n)) :=
      (slit_integrand_div_pi_integrableOn.mono_set
        (by rw [uIcc_of_le zero_le_one, uIcc_of_le (hva_mem n).1]; exact Icc_subset_Icc_right (hva_mem n).2)).intervalIntegrable
    have hiab : IntervalIntegrable g volume (d0SlitV (a n)) (d0SlitV (b n)) :=
      (slit_integrand_div_pi_integrableOn.mono_set
        (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc (hva_mem n) (hvb_mem n))).intervalIntegrable
    have := intervalIntegral.integral_add_adjacent_intervals hia hiab
    linarith
  -- Right-hand side limits: `slitK (b n) -> 1 / xi_*`, `slitK (a n) -> 0`, and integral `-> ∫_0^∞`
  have hKa : Tendsto (fun n => slitK (a n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_)
      (by simpa using hva_zero.const_mul (slitIntegrandBound / π))
    · unfold slitK
      have hv0 := slitV_pos (ha_pos n)
      have hx_ge : xiStar ≤ szX xiStar (a n) := by
        rw [← slitX_one_slitV]; exact xiStar_le_slitX_one hv0.le (slitV_lt_one (a n))
      exact div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le xiStar_pos hx_ge)) hv0.le
    · unfold slitK
      have hv0 := slitV_pos (ha_pos n)
      have hv1 := slitV_lt_one (a n)
      have hb := (slit_integrand_bound hv0 hv1).2
      rw [← slitX_one_slitV (a n)]
      have heq : (1 / xiStar - 1 / slitX 1 (d0SlitV (a n))) / d0SlitV (a n) =
          ((π / xiStar - π / slitX 1 (d0SlitV (a n))) / d0SlitV (a n) ^ 2) / π * d0SlitV (a n) := by
        field_simp [Real.pi_ne_zero, hv0.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb Real.pi_pos.le) hv0.le
  have hKb : Tendsto (fun n => slitK (b n)) atTop (𝓝 (1 / xiStar)) := by
    have hszX_top : Tendsto (fun n => szX xiStar (b n)) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) (hb_top.atTop_div_const Real.pi_pos)
      have hge := szX_ge xiStar_pos (b n)
      rw [sinh_pi_mul_xiStar, Real.log_one, add_zero] at hge
      exact hge
    have hinv_zero : Tendsto (fun n => 1 / szX xiStar (b n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hszX_top
    have hnum : Tendsto (fun n => 1 / xiStar - 1 / szX xiStar (b n)) atTop (𝓝 (1 / xiStar)) := by
      simpa using tendsto_const_nhds.sub hinv_zero
    have hdiv := hnum.div hvb_one one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have hint_lim : Tendsto (fun n => ∫ s in a n..b n, 1 / szX xiStar s ^ 2) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), 1 / szX xiStar s ^ 2)) := by
    have hcont_f : Continuous (fun s : ℝ => 1 / szX xiStar s ^ 2) := by
      have hx : Continuous (szX xiStar) := by
        have : szX xiStar = fun s : ℝ => Real.arsinh (Real.cosh s) / π := funext szX_xiStar
        rw [this]
        exact (Real.continuous_arsinh.comp Real.continuous_cosh).div_const π
      exact continuous_const.div (hx.pow 2) fun s => (sq_pos_of_pos (szX_pos xiStar_pos s)).ne'
    have hIb : Tendsto (fun n => ∫ s in (0 : ℝ)..b n, 1 / szX xiStar s ^ 2) atTop
        (𝓝 (∫ s in Ioi (0 : ℝ), 1 / szX xiStar s ^ 2)) :=
      intervalIntegral_tendsto_integral_Ioi 0 (inv_szX_sq_integrableOn xiStar_pos) hb_top
    have hIa : Tendsto (fun n => ∫ s in (0 : ℝ)..a n, 1 / szX xiStar s ^ 2) atTop (𝓝 0) := by
      have hPc : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, 1 / szX xiStar s ^ 2) (Icc (0 : ℝ) 1) := by
        have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) (μ := volume)
          (hcont_f.continuousOn.integrableOn_compact isCompact_uIcc)
        rw [uIcc_of_le zero_le_one] at h
        exact h
      have ha_mem : ∀ n : ℕ, a n ∈ Icc (0 : ℝ) 1 := fun n =>
        ⟨(ha_pos n).le, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
      have h := (hPc.continuousWithinAt (left_mem_Icc.mpr zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_zero
          (Eventually.of_forall ha_mem))
      rwa [intervalIntegral.integral_same] at h
    have hdiff : Tendsto (fun n => (∫ s in (0 : ℝ)..b n, 1 / szX xiStar s ^ 2) -
        (∫ s in (0 : ℝ)..a n, 1 / szX xiStar s ^ 2)) atTop
        (𝓝 (∫ s in Ioi (0 : ℝ), 1 / szX xiStar s ^ 2)) := by
      simpa using hIb.sub hIa
    refine hdiff.congr fun n => ?_
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable (μ := volume) 0 (a n))
      (hcont_f.intervalIntegrable (μ := volume) (a n) (b n))
    linarith
  have hrhs_lim : Tendsto (fun n => slitK (b n) - slitK (a n) -
      1 / π * ∫ s in a n..b n, 1 / szX xiStar s ^ 2) atTop
      (𝓝 (1 / xiStar - 1 / π * ∫ s in Ioi (0 : ℝ), 1 / szX xiStar s ^ 2)) := by
    simpa using (hKb.sub hKa).sub (hint_lim.const_mul (1 / π))
  have heq_n : (fun n => ∫ u in d0SlitV (a n)..d0SlitV (b n), g u) =
      fun n => slitK (b n) - slitK (a n) - 1 / π * ∫ s in a n..b n, 1 / szX xiStar s ^ 2 :=
    funext fun n => slit_integral_ab (ha_pos n) (hab n)
  rw [heq_n] at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

/-! ### Headline `d_0` identity (`isl:eq-H26`) and combination with half (A) -/

/-- **Half (B) of the `d_0` identity (`isl:H2`(1), `isl:eq-H26`)**:
`szD0 = (4 / pi) * ∫_0^∞ ds / szX xi_* s ^ 2 - 4 * sqrt 2 / xi_*`. -/
theorem szD0_eq :
    szD0 = 4 / π * (∫ s in Ioi (0 : ℝ), 1 / szX xiStar s ^ 2) - 4 * √2 / xiStar := by
  have h1 := FStar_poisson_tip_limit
  rw [slit_integral_eq] at h1
  ring_nf at h1 ⊢
  linarith

/-- Equivalent form of `szD0_eq` with the integral written over `Ici 0` and `szX xi_* s` unfolded
to `Real.arsinh (Real.cosh s) / pi` (`isl:H2`(1), `isl:eq-H26`). -/
theorem szD0_eq_Ici :
    szD0 = 4 / π * (∫ s in Ici (0 : ℝ), 1 / (Real.arsinh (Real.cosh s) / π) ^ 2) -
      4 * √2 / xiStar := by
  rw [szD0_eq, integral_Ici_eq_integral_Ioi]
  simp_rw [szX_xiStar]

/-- **Full `d_0` identity (`isl:H2`(1), `isl:eq-H26`)**: combining half (A)
(`hasDerivWithinAt_szF12_kappaStar_zero`) and half (B) (`szD0_eq`), the right derivative of
`Delta ↦ szF12 kappaStar Delta = 12 C_1^{orig}(b_t(kappa_*, Delta), Delta)` at `0` equals `szD0`. -/
theorem hasDerivWithinAt_szF12_kappaStar_zero_szD0 :
    HasDerivWithinAt (szF12 kappaStar) szD0 (Ici 0) 0 := by
  convert hasDerivWithinAt_szF12_kappaStar_zero using 1
  rw [szD0_eq]
  ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.slit_integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.slit_integral_eq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szD0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.szD0_eq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szD0_eq_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.szD0_eq_Ici

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.hasDerivWithinAt_szF12_kappaStar_zero_szD0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.hasDerivWithinAt_szF12_kappaStar_zero_szD0

end FormalResearch.ModularBootstrap.Spin.SpinZ
