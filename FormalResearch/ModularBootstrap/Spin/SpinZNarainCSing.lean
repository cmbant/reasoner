module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZNarainTheta
public import FormalResearch.ModularBootstrap.Spin.SpinZNarainNorm

/-!
# SPIN-Z Part A: `C_sing = int_0^infty Theta_R(i) g_sing(R) dR < infinity`

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L2`(1): with `Theta_R(i) <= 14 (R + 1/R)`
(`thetaR_le`) the integral of `Theta_R(i) g_sing(R)` over `(0, infty)` is finite.  Here the integral is a
Lebesgue integral of extended-nonnegative functions (`thetaE R = ofReal(Theta_R(i))`, `R > 0`):

* `lintegral_W_gNar_lt_top`: `int (R + 1/R) g(R) dR < infty` (`(R + 1/R) g <= (12 sqrt 3/pi)/(1 + R^2)`);
* `lintegral_narI_abs_le`: `int_{|R - sqrt(2J)| < r_J} |R - sqrt(2J)|^{-4/5} dR <= 10` (`2 * 5 r^{1/5}`);
* on the `J`-th interval `R + 1/R <= 3 sqrt(2J)`, so the `J`-th singular term contributes
  `<= 14 * 3 sqrt(2J) * J^{-3} * 10 = 420 sqrt 2 J^{-5/2}` (the paper's `C J^{-13/5}` uses the sharper
  `r_J^{1/5}`; `J^{-5/2}` is already summable);
* **`lintegral_theta_gSing_lt_top`**: `int_0^infty Theta_R(i) g_sing(R) dR < infty`
  (`thetaE R * ofReal(g_sing R)`), and the real number `CSing` is its `toReal`.
-/

@[expose] public section

open scoped Real
open MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `W(R) = 14 (R + 1/R)` as an extended-nonnegative function. -/
noncomputable def Wfun (R : ℝ) : ENNReal := ENNReal.ofReal (14 * (R + 1 / R))

lemma summable_singTerm (R : ℝ) : Summable (fun J : ℕ => singTerm J R) := by
  by_cases h : ∃ J : ℕ, 1 ≤ J ∧ R ∈ narI J
  · obtain ⟨J, hJ, hR⟩ := h
    refine summable_of_ne_finset_zero (s := {J}) (fun J' hJ' => ?_)
    have : R ∉ narI J' := fun h' => hJ' (by simpa using narI_unique hJ hR h')
    simp [singTerm, this]
  · push Not at h
    refine (summable_zero).congr (fun J => ?_)
    by_cases hJ : 1 ≤ J
    · have := h J hJ
      simp [singTerm, this]
    · have : J = 0 := by omega
      subst this
      simp [singTerm, narI_zero]

lemma ofReal_gSing {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (gSing R) = ENNReal.ofReal (gNar R) + ∑' J : ℕ, ENNReal.ofReal (singTerm J R) := by
  unfold gSing
  rw [ENNReal.ofReal_add (gNar_pos hR).le (tsum_nonneg (fun J => singTerm_nonneg J R)),
    ENNReal.ofReal_tsum_of_nonneg (fun J => singTerm_nonneg J R) (summable_singTerm R)]

lemma measurable_singTerm (J : ℕ) : Measurable (singTerm J) := by
  unfold singTerm narI
  refine Measurable.ite measurableSet_Ioo ?_ measurable_const
  fun_prop

lemma measurable_gNar : Measurable gNar := by
  unfold gNar; fun_prop

lemma measurable_Wfun : Measurable Wfun := by
  unfold Wfun
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

/-- `(R + 1/R) g(R) <= (12 sqrt 3/pi)/(1 + R^2)` for `R > 0`. -/
lemma W_gNar_le {R : ℝ} (hR : 0 < R) :
    14 * (R + 1 / R) * gNar R ≤ 14 * (12 * Real.sqrt 3 / π) * (1 / (1 + R ^ 2)) := by
  have hp := Real.pi_pos
  have h3 : 0 < Real.sqrt 3 := by positivity
  have e : 14 * (R + 1 / R) * gNar R = 14 * (3 * Real.sqrt 3 / π) * ((R ^ 4 + R ^ 2) / (R ^ 6 + 1)) := by
    unfold gNar
    have : R ^ 3 + (R ^ 3)⁻¹ = (1 + R ^ 6) / R ^ 3 := by field_simp; ring
    rw [this]; field_simp; ring
  rw [e]
  have key : (R ^ 4 + R ^ 2) / (R ^ 6 + 1) ≤ 4 * (1 / (1 + R ^ 2)) := by
    rw [div_le_iff₀ (by positivity)]
    have : 4 * (1 / (1 + R ^ 2)) * (R ^ 6 + 1) = 4 * (R ^ 6 + 1) / (1 + R ^ 2) := by ring
    rw [this, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (R ^ 2 - 1), sq_nonneg (R ^ 3 - R), pow_pos hR 2, pow_pos hR 4, pow_pos hR 6]
  have hc : 0 ≤ 14 * (3 * Real.sqrt 3 / π) := by positivity
  calc 14 * (3 * Real.sqrt 3 / π) * ((R ^ 4 + R ^ 2) / (R ^ 6 + 1))
      ≤ 14 * (3 * Real.sqrt 3 / π) * (4 * (1 / (1 + R ^ 2))) := mul_le_mul_of_nonneg_left key hc
    _ = _ := by ring

lemma lintegral_W_gNar_lt_top :
    ∫⁻ R in Ioi (0 : ℝ), Wfun R * ENNReal.ofReal (gNar R) < ⊤ := by
  have hp := Real.pi_pos
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hI : Integrable (fun R : ℝ => 1 / (1 + R ^ 2)) := by
    simpa using integrable_inv_one_add_sq
  have hI' : IntegrableOn (fun R : ℝ => 14 * (12 * Real.sqrt 3 / π) * (1 / (1 + R ^ 2))) (Ioi 0) :=
    (hI.const_mul _).integrableOn
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hI'.2)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
  have hR : 0 < R := hR
  unfold Wfun
  rw [← ENNReal.ofReal_mul (by positivity)]
  rw [Real.eNorm_eq_ofReal (by positivity)]
  exact ENNReal.ofReal_le_ofReal (W_gNar_le hR)

/-- `int_0^r y^{-4/5} dy = 5 r^{1/5}`, as an extended-nonnegative integral of the right half-interval. -/
lemma lintegral_right_half {s r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Ioc s (s + r), ENNReal.ofReal ((x - s) ^ (-(4 / 5 : ℝ))) =
      ENNReal.ofReal (5 * r ^ (1 / 5 : ℝ)) := by
  have hii : IntervalIntegrable (fun x : ℝ => (x - s) ^ (-(4 / 5 : ℝ))) volume s (s + r) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (r := -(4 / 5 : ℝ)) (by norm_num)
      (a := 0) (b := r)).comp_sub_right s
    simpa [add_comm] using this
  have hint : ∫ x in s..(s + r), (x - s) ^ (-(4 / 5 : ℝ)) = 5 * r ^ (1 / 5 : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_right (fun y : ℝ => y ^ (-(4 / 5 : ℝ))) s]
    rw [integral_rpow (Or.inl (by norm_num))]
    rw [show s + r - s = r by ring, sub_self, Real.zero_rpow (by norm_num)]
    rw [show -(4 / 5 : ℝ) + 1 = 1 / 5 by norm_num]
    field_simp; ring
  rw [← hint, intervalIntegral.integral_of_le (by linarith)]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hii
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Real.rpow_nonneg (by linarith [hx.1]) _

/-- The left half-interval. -/
lemma lintegral_left_half {s r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Ioc (s - r) s, ENNReal.ofReal ((s - x) ^ (-(4 / 5 : ℝ))) =
      ENNReal.ofReal (5 * r ^ (1 / 5 : ℝ)) := by
  have hii : IntervalIntegrable (fun x : ℝ => (s - x) ^ (-(4 / 5 : ℝ))) volume (s - r) s := by
    have := (intervalIntegral.intervalIntegrable_rpow' (r := -(4 / 5 : ℝ)) (by norm_num)
      (a := 0) (b := r)).comp_sub_left s
    simpa using this.symm
  have hint : ∫ x in (s - r)..s, (s - x) ^ (-(4 / 5 : ℝ)) = 5 * r ^ (1 / 5 : ℝ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ (-(4 / 5 : ℝ))) s]
    rw [integral_rpow (Or.inl (by norm_num))]
    rw [show s - s = 0 by ring, show s - (s - r) = r by ring, Real.zero_rpow (by norm_num)]
    rw [show -(4 / 5 : ℝ) + 1 = 1 / 5 by norm_num]
    field_simp; ring
  rw [← hint, intervalIntegral.integral_of_le (by linarith)]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hii
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Real.rpow_nonneg (by linarith [hx.2]) _

/-- `int_{|R - c| < r} |R - c|^{-4/5} dR <= 10` for `0 < r <= 1`. -/
lemma lintegral_abs_rpow_le {c r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∫⁻ x in Ioo (c - r) (c + r), ENNReal.ofReal (|x - c| ^ (-(4 / 5 : ℝ))) ≤ ENNReal.ofReal 10 := by
  have hsub : Ioo (c - r) (c + r) ⊆ Ioc (c - r) c ∪ Ioc c (c + r) := by
    intro x hx
    rcases le_or_gt x c with h | h
    · left; exact ⟨hx.1, h⟩
    · right; exact ⟨h, hx.2.le⟩
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  have h1 : ∫⁻ x in Ioc (c - r) c, ENNReal.ofReal (|x - c| ^ (-(4 / 5 : ℝ))) =
      ENNReal.ofReal (5 * r ^ (1 / 5 : ℝ)) := by
    rw [← lintegral_left_half (s := c) hr]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]
  have h2 : ∫⁻ x in Ioc c (c + r), ENNReal.ofReal (|x - c| ^ (-(4 / 5 : ℝ))) =
      ENNReal.ofReal (5 * r ^ (1 / 5 : ℝ)) := by
    rw [← lintegral_right_half (s := c) hr]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
    rw [abs_of_nonneg (by linarith [hx.1])]
  rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have : r ^ (1 / 5 : ℝ) ≤ 1 := Real.rpow_le_one hr.le hr1 (by norm_num)
  linarith

/-- On the `J`-th interval, `R + 1/R <= 3 sqrt(2J)`. -/
lemma add_inv_le_three {J : ℕ} (hJ : 1 ≤ J) {R : ℝ} (hR : R ∈ narI J) :
    R + 1 / R ≤ 3 * narC J := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hs0 : 0 < narC J := narC_pos hJ
  have hs2 : narC J ^ 2 = 2 * J := Real.sq_sqrt (by positivity)
  set s := narC J with hs
  have hr : narR J = 1 / (4 * s) := rfl
  have hr0 : 0 < narR J := by rw [hr]; positivity
  have hrs : narR J ≤ s / 2 := by
    rw [hr, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨h1, h2⟩ := hR
  have hRpos : s / 2 < R := by linarith
  have hR0 : 0 < R := by linarith
  have hinv : 1 / R ≤ 2 / s := by
    rw [div_le_div_iff₀ hR0 hs0]; linarith
  have : narR J + 2 / s ≤ 2 * s := by
    rw [hr]
    have : 1 / (4 * s) + 2 / s = 9 / (4 * s) := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- The `J`-th singular term contributes at most `840 J^{-5/2}` to `int W g_sing`. -/
lemma lintegral_W_singTerm_le (J : ℕ) :
    ∫⁻ R in Ioi (0 : ℝ), Wfun R * ENNReal.ofReal (singTerm J R) ≤
      ENNReal.ofReal (840 * (J : ℝ) ^ (-(5 / 2 : ℝ))) := by
  rcases Nat.eq_zero_or_pos J with h0 | hJ
  · subst h0
    have : ∀ R : ℝ, singTerm 0 R = 0 := by intro R; simp [singTerm, narI_zero]
    simp [this]
  have hJ1 : 1 ≤ J := hJ
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hJ0 : (0 : ℝ) < J := by linarith
  set s := narC J with hs
  have hs0 : 0 < s := narC_pos hJ1
  have hs2 : s ^ 2 = 2 * J := Real.sq_sqrt (by positivity)
  have hr : narR J = 1 / (4 * s) := rfl
  have hr0 : 0 < narR J := by rw [hr]; positivity
  have hr1 : narR J ≤ 1 := by
    rw [hr, div_le_one (by positivity)]; nlinarith
  set K : ENNReal := ENNReal.ofReal (42 * s * ((J : ℝ) ^ 3)⁻¹) with hK
  have hpt : ∀ R : ℝ, Wfun R * ENNReal.ofReal (singTerm J R) ≤
      (narI J).indicator (fun R => K * ENNReal.ofReal (|R - s| ^ (-(4 / 5 : ℝ)))) R := by
    intro R
    by_cases hR : R ∈ narI J
    · rw [Set.indicator_of_mem hR]
      have hR0 : 0 < R := by
        have := hR.1
        have : narR J ≤ s / 2 := by
          rw [hr, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      have hw : 14 * (R + 1 / R) ≤ 42 * s := by
        have := add_inv_le_three hJ1 hR; linarith
      have hsing : singTerm J R = ((J : ℝ) ^ 3)⁻¹ * |R - s| ^ (-(4 / 5 : ℝ)) := by
        simp [singTerm, hR, hs, narC]
      rw [hsing, hK]
      unfold Wfun
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have : 0 ≤ ((J : ℝ) ^ 3)⁻¹ * |R - s| ^ (-(4 / 5 : ℝ)) := by positivity
      calc 14 * (R + 1 / R) * (((J : ℝ) ^ 3)⁻¹ * |R - s| ^ (-(4 / 5 : ℝ)))
          ≤ 42 * s * (((J : ℝ) ^ 3)⁻¹ * |R - s| ^ (-(4 / 5 : ℝ))) :=
            mul_le_mul_of_nonneg_right hw this
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hR]
      have : singTerm J R = 0 := by simp [singTerm, hR]
      simp [this]
  have hmeasK : MeasurableSet (narI J) := by unfold narI; exact measurableSet_Ioo
  calc ∫⁻ R in Ioi (0 : ℝ), Wfun R * ENNReal.ofReal (singTerm J R)
      ≤ ∫⁻ R, Wfun R * ENNReal.ofReal (singTerm J R) := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ R, (narI J).indicator (fun R => K * ENNReal.ofReal (|R - s| ^ (-(4 / 5 : ℝ)))) R :=
        lintegral_mono hpt
    _ = ∫⁻ R in narI J, K * ENNReal.ofReal (|R - s| ^ (-(4 / 5 : ℝ))) := by
        rw [lintegral_indicator hmeasK]
    _ = K * ∫⁻ R in narI J, ENNReal.ofReal (|R - s| ^ (-(4 / 5 : ℝ))) := by
        rw [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
    _ ≤ K * ENNReal.ofReal 10 := by
        gcongr
        have := lintegral_abs_rpow_le (c := s) hr0 hr1
        simpa [narI, narC, hs, narR] using this
    _ = ENNReal.ofReal (420 * s * ((J : ℝ) ^ 3)⁻¹) := by
        rw [hK, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (840 * (J : ℝ) ^ (-(5 / 2 : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        have hsJ : s = Real.sqrt 2 * Real.sqrt (J : ℝ) := by
          rw [hs, narC, Real.sqrt_mul (by norm_num)]
        have hpow : Real.sqrt (J : ℝ) * ((J : ℝ) ^ 3)⁻¹ = (J : ℝ) ^ (-(5 / 2 : ℝ)) := by
          have e3 : (J : ℝ) ^ (-(3 : ℝ)) = ((J : ℝ) ^ 3)⁻¹ := by
            rw [Real.rpow_neg hJ0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [← e3, Real.sqrt_eq_rpow, ← Real.rpow_add hJ0]; norm_num
        have h2 : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hq : 0 ≤ Real.sqrt (J : ℝ) * ((J : ℝ) ^ 3)⁻¹ := by positivity
        calc 420 * s * ((J : ℝ) ^ 3)⁻¹ = 420 * Real.sqrt 2 * (Real.sqrt (J : ℝ) * ((J : ℝ) ^ 3)⁻¹) := by
              rw [hsJ]; ring
          _ ≤ 420 * 2 * (Real.sqrt (J : ℝ) * ((J : ℝ) ^ 3)⁻¹) := by gcongr
          _ = _ := by rw [hpow]; ring

/-- **`C_sing < infinity`**: `int_0^infty W(R) g_sing(R) dR < infty`, `W = 14 (R + 1/R) >= Theta_R(i)`. -/
theorem lintegral_W_gSing_lt_top :
    ∫⁻ R in Ioi (0 : ℝ), Wfun R * ENNReal.ofReal (gSing R) < ⊤ := by
  have hb : Summable (fun J : ℕ => 840 * (J : ℝ) ^ (-(5 / 2 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 840
  have h1 : ∫⁻ R in Ioi (0 : ℝ), Wfun R * ENNReal.ofReal (gSing R) =
      (∫⁻ R in Ioi (0 : ℝ), Wfun R * ENNReal.ofReal (gNar R)) +
        ∫⁻ R in Ioi (0 : ℝ), ∑' J : ℕ, Wfun R * ENNReal.ofReal (singTerm J R) := by
    rw [← lintegral_add_left]
    · refine setLIntegral_congr_fun measurableSet_Ioi (fun R hR => ?_)
      rw [ofReal_gSing hR, mul_add, ENNReal.tsum_mul_left]
    · exact measurable_Wfun.mul (ENNReal.measurable_ofReal.comp measurable_gNar)
  rw [h1]
  refine ENNReal.add_lt_top.mpr ⟨lintegral_W_gNar_lt_top, ?_⟩
  rw [lintegral_tsum (f := fun J R => Wfun R * ENNReal.ofReal (singTerm J R)) (fun J => (measurable_Wfun.mul
    (ENNReal.measurable_ofReal.comp (measurable_singTerm J))).aemeasurable)]
  refine lt_of_le_of_lt (tsum_le_tsum lintegral_W_singTerm_le) ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun J => by positivity) hb]
  exact ENNReal.ofReal_lt_top

/-- `C_sing = int_0^infty Theta_R(i) g_sing(R) dR` as an extended-nonnegative number. -/
noncomputable def CSingE : ENNReal :=
  ∫⁻ R in Ioi (0 : ℝ), thetaE R * ENNReal.ofReal (gSing R)

/-- **`C_sing < infinity`** (`spinnotes:L2`(1)): the integral of `Theta_R(i) g_sing(R)` over
`(0, infty)` is finite. -/
theorem CSingE_lt_top : CSingE < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) lintegral_W_gSing_lt_top
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
  have hR : 0 < R := hR
  exact mul_le_mul_left (thetaE_le hR) _

/-- The real number `C_sing`. -/
noncomputable def CSing : ℝ := CSingE.toReal

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.CSingE_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.CSingE_lt_top

end FormalResearch.ModularBootstrap.Spin.SpinZ
