module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE9Pt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Final

/-!
# FIVE-U package E9, part 7: the theorem `E9` (the fixed-gap lobe)

`E9` follows from `E1`, `E2`: for `0 < t ≤ t_- = c'(ξ_* - r_*)²/3`, `x = √(3t/c')`, the integrand
`(|u| + |ĥ_0|) V ≤ a_1 + a_2 t^{-1/4}` with `a_1 = 2 C_E δ^{-1/2} e^{A + B C_e} e^{-κ_1 c'}`
(`u_mul_V_le`, real axis, `κ_1 = 2.228 r_*^{3/2}`) and `a_2 = A_h e^{C_2} c'^{3/4} δ^{-1/2} e^{-κ c'}`
(`hhat_mul_V_le`, lowered edge `Im b = 1/2 - h`); `u`, `ĥ_0`, `V` are continuous on `[0, t_-]`, so the integrand is integrable,
and `∫_0^{t_-} (a_1 + a_2 t^{-1/4}) dt = a_1 t_- + (4/3) a_2 t_-^{3/4} ≤ C e^{-c'/C}` for `c'` large.  Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Membership

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE9

lemma xpow_le {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    (Real.sqrt (3 * t / c)) ^ (-(1 / 2 : ℝ)) ≤ c ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) := by
  have h3 : 0 ≤ 3 * t / c := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h3, show (1 / 2 : ℝ) * (-(1 / 2)) = -(1 / 4) by norm_num,
    Real.div_rpow (by positivity) hc.le, Real.rpow_neg hc.le, div_inv_eq_mul, Real.mul_rpow (by norm_num) ht.le]
  have h1 : (3 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have h2 : 0 ≤ t ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ht.le _
  have h4 : 0 ≤ c ^ (1 / 4 : ℝ) := Real.rpow_nonneg hc.le _
  calc 3 ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ)) * c ^ (1 / 4 : ℝ)
      ≤ 1 * t ^ (-(1 / 4 : ℝ)) * c ^ (1 / 4 : ℝ) := by gcongr
    _ = _ := by ring

lemma poly_exp_small (K κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ c : ℝ in atTop, K * c ^ 4 * Real.exp (-(κ * c)) ≤ Real.exp (-(κ / 2 * c)) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (κ / 2) (by positivity)
  have h2 := (h.const_mul K)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)), eventually_gt_atTop 0] with c hc hc0
  have hc' : K * (c ^ (4 : ℝ) * Real.exp (-(κ / 2) * c)) < 1 := hc
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hc'
  have e2 : Real.exp (-(κ / 2) * c) = Real.exp (-(κ / 2 * c)) := by congr 1; ring
  have e : Real.exp (-(κ * c)) = Real.exp (-(κ / 2 * c)) * Real.exp (-(κ / 2 * c)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e2] at hc'
  rw [e]
  have hp := Real.exp_pos (-(κ / 2 * c))
  nlinarith [mul_le_mul_of_nonneg_right hc'.le hp.le]

lemma e9_integral {F : ℝ → ℝ} {T a1 a2 : ℝ} (hT : 0 < T) (hF : ContinuousOn F (Icc 0 T))
    (hFb : ∀ t ∈ Ioc 0 T, F t ≤ a1 + a2 * t ^ (-(1 / 4 : ℝ))) :
    IntegrableOn F (Ioc 0 T) ∧ ∫ t in Ioc 0 T, F t ≤ a1 * T + a2 * (4 / 3 * T ^ (3 / 4 : ℝ)) := by
  have hFi : IntegrableOn F (Ioc 0 T) := (hF.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨hFi, ?_⟩
  have hrp : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hrp' : IntegrableOn (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hrp
  have hg : IntegrableOn (fun t : ℝ => a1 + a2 * t ^ (-(1 / 4 : ℝ))) (Ioc 0 T) :=
    (integrableOn_const (by simp)).add (hrp'.const_mul a2)
  have hmono := setIntegral_mono_on hFi hg measurableSet_Ioc hFb
  have hval : ∫ t in Ioc 0 T, (a1 + a2 * t ^ (-(1 / 4 : ℝ))) = a1 * T + a2 * (4 / 3 * T ^ (3 / 4 : ℝ)) := by
    rw [MeasureTheory.integral_add (integrableOn_const (by simp)) (hrp'.const_mul a2), setIntegral_const,
      MeasureTheory.integral_const_mul,
      Real.volume_real_Ioc_of_le hT.le, smul_eq_mul, sub_zero, ← intervalIntegral.integral_of_le hT.le,
      integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num)]
    have : (-(1 / 4 : ℝ) + 1) = 3 / 4 := by norm_num
    rw [this]
    ring
  linarith

lemma eventually_delta_pos_lt' (P : CutoffParams) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∀ᶠ c : ℝ in atTop, 1 < c ∧ 0 < delta P c ∧ delta P c < δ₀ := by
  have hlim : Tendsto (fun c : ℝ => Real.log c / c) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hdelta : Tendsto (delta P) atTop (𝓝 0) := by
    convert hlim.const_mul P.Kδ using 1
    · ext c
      unfold delta
      rw [Real.rpow_neg_one, div_eq_mul_inv]
      ring
    · rw [mul_zero]
  filter_upwards [eventually_gt_atTop (1 : ℝ), hdelta.eventually (Iio_mem_nhds hδ₀)] with c hc hδ
  exact ⟨hc, mul_pos (mul_pos P.Kδ_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hc) _))
    (Real.log_pos hc), hδ⟩

/-- `δ^{-1/2} ≤ c^{1/2}` once `K_δ log c ≥ 1`. -/
lemma delta_rpow_le (P : CutoffParams) {c : ℝ} (hc : 1 < c) (hlog : 1 ≤ P.Kδ * Real.log c) :
    (delta P c) ^ (-(1 : ℝ) / 2) ≤ c ^ (1 / 2 : ℝ) := by
  have hc0 : 0 < c := by linarith
  have hd : c⁻¹ ≤ delta P c := by
    unfold delta
    rw [Real.rpow_neg_one]
    have : c⁻¹ * 1 ≤ c⁻¹ * (P.Kδ * Real.log c) := mul_le_mul_of_nonneg_left hlog (by positivity)
    calc c⁻¹ = c⁻¹ * 1 := (mul_one _).symm
      _ ≤ c⁻¹ * (P.Kδ * Real.log c) := this
      _ = _ := by ring
  have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < c⁻¹) hd (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
  refine h1.trans (le_of_eq ?_)
  rw [Real.inv_rpow hc0.le, show (-(1 : ℝ) / 2) = -(1 / 2) by norm_num, Real.rpow_neg hc0.le, inv_inv]

/-- The final arithmetic: `a_1 T + (4/3) a_2 T^{3/4} ≤ K c^4 e^{-κ' c}`. -/
lemma final_arith {c T Tp δp CE E1 Ah E2 c2 c4 κ1 κ : ℝ} (hc : 1 ≤ c) (hT0 : 0 ≤ T) (hT : T ≤ c) (hTp0 : 0 ≤ Tp)
    (hTp : Tp ≤ c) (hδ0 : 0 ≤ δp) (hδ : δp ≤ c) (hCE : 0 ≤ CE) (hE1 : 0 ≤ E1) (hAh : 0 ≤ Ah) (hE2 : 0 ≤ E2)
    (hc2' : c2 ≤ c) (hc4 : 0 ≤ c4) (hc4' : c4 ≤ c) :
    (2 * CE * δp * E1 * Real.exp (-(κ1 * c))) * T +
      (Ah * E2 * c2 * δp * c4 * Real.exp (-(κ * c))) * (4 / 3 * Tp) ≤
    (2 * CE * E1 + 4 / 3 * Ah * E2) * c ^ 4 * Real.exp (-(min κ1 κ * c)) := by
  have hc0 : 0 ≤ c := by linarith
  have e1 : Real.exp (-(κ1 * c)) ≤ Real.exp (-(min κ1 κ * c)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left κ1 κ])
  have e2 : Real.exp (-(κ * c)) ≤ Real.exp (-(min κ1 κ * c)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right κ1 κ])
  have ep := Real.exp_pos (-(min κ1 κ * c))
  have x0 := Real.exp_pos (-(κ1 * c))
  have x1 := Real.exp_pos (-(κ * c))
  set X := Real.exp (-(min κ1 κ * c)) with hX
  have h1 : (2 * CE * δp * E1 * Real.exp (-(κ1 * c))) * T ≤ (2 * CE * E1) * c ^ 4 * X := by
    calc (2 * CE * δp * E1 * Real.exp (-(κ1 * c))) * T ≤ (2 * CE * c * E1 * X) * c := by gcongr
      _ = (2 * CE * E1) * (c * c) * X := by ring
      _ ≤ (2 * CE * E1) * c ^ 4 * X := by
        have : c * c ≤ c ^ 4 := by nlinarith [mul_nonneg hc0 hc0, mul_nonneg (mul_nonneg hc0 hc0) hc0]
        gcongr
  have h2 : (Ah * E2 * c2 * δp * c4 * Real.exp (-(κ * c))) * (4 / 3 * Tp) ≤ (4 / 3 * Ah * E2) * c ^ 4 * X := by
    calc (Ah * E2 * c2 * δp * c4 * Real.exp (-(κ * c))) * (4 / 3 * Tp)
        ≤ (Ah * E2 * c * c * c * X) * (4 / 3 * c) := by gcongr
      _ = (4 / 3 * Ah * E2) * c ^ 4 * X := by ring
  linarith [h1, h2]

/-- The integral of the integrand, from the pointwise bounds on `|u| V` and `|ĥ_0| V` and continuity. -/
lemma e9_core {P : UpperParams} {c d rs a1 b2 : ℝ} (hc0 : 0 < c) (hxs : 0 < xiStar - rs) (hb2 : 0 ≤ b2)
    (hcont_u : ContinuousOn (envProfile c (h0Vir P c d)) (Ici 0))
    (hcont_h : ContinuousOn (hankelTransform srcVir.w (envProfile c (h0Vir P c d))) (Ici 0))
    (hVc : Continuous (Vker c))
    (hU : ∀ x : ℝ, 0 < x → x ≤ xiStar - rs → |(h0Vir P c d (x : ℂ)).re| * |Vker c (c * x ^ 2 / 3)| ≤ a1)
    (hH : ∀ x : ℝ, 0 < x → x ≤ xiStar - rs →
      |hhatProf P c d x| * |Vker c (c * x ^ 2 / 3)| ≤ b2 * x ^ (-(1 / 2 : ℝ))) :
    IntegrableOn (fun t => (|envProfile c (h0Vir P c d) t| +
        |hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t|) * |Vker c t|)
      (Ioc 0 (c / 3 * (xiStar - rs) ^ 2)) ∧
    ∫ t in Ioc 0 (c / 3 * (xiStar - rs) ^ 2), (|envProfile c (h0Vir P c d) t| +
        |hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t|) * |Vker c t| ≤
      a1 * (c / 3 * (xiStar - rs) ^ 2) +
        (b2 * c ^ (1 / 4 : ℝ)) * (4 / 3 * (c / 3 * (xiStar - rs) ^ 2) ^ (3 / 4 : ℝ)) := by
  have hT0 : 0 < c / 3 * (xiStar - rs) ^ 2 := by positivity
  have hFc : ContinuousOn (fun t => (|envProfile c (h0Vir P c d) t| +
      |hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t|) * |Vker c t|)
      (Icc 0 (c / 3 * (xiStar - rs) ^ 2)) := by
    refine ContinuousOn.mul ?_ (continuous_abs.comp hVc).continuousOn
    exact ((continuous_abs.comp_continuousOn hcont_u).add
      (continuous_abs.comp_continuousOn hcont_h)).mono Icc_subset_Ici_self
  refine e9_integral hT0 hFc (fun t ht => ?_)
  have ht0 : 0 < t := ht.1
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = Upper.Membership.xOf c t := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hxdef]; exact Real.sqrt_pos.mpr (by positivity)
  have hx2 : c * x ^ 2 / 3 = t := by
    rw [hxdef]; unfold Upper.Membership.xOf; rw [Real.sq_sqrt (by positivity)]; field_simp
  have hxr : x ≤ xiStar - rs := by
    rw [hxdef]; unfold Upper.Membership.xOf
    rw [Real.sqrt_le_iff]
    refine ⟨hxs.le, ?_⟩
    rw [div_le_iff₀ hc0]
    have := ht.2
    nlinarith only [this]
  have e0 : envProfile c (h0Vir P c d) t = (h0Vir P c d (x : ℂ)).re := by
    rw [hxdef]; rfl
  have e1 : hhatProf P c d x = hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t :=
    (congrArg (hankelTransform srcVir.w (envProfile c (h0Vir P c d))) hx2 :
      hankelTransform srcVir.w (envProfile c (h0Vir P c d)) (c * x ^ 2 / 3) = _)
  have hub := hU x hx0 hxr
  have hhb := hH x hx0 hxr
  rw [hx2] at hub hhb
  have hxp : x ^ (-(1 / 2 : ℝ)) ≤ c ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) := by
    rw [hxdef]; exact xpow_le hc0 ht0
  have hm := mul_le_mul_of_nonneg_left hxp hb2
  rw [e0, ← e1, add_mul]
  linarith only [hub, hhb, hm]

/-- **`E9`: the fixed-gap lobe** is proved (from `E1`, `E2`): for `x ≤ x_- = ξ_* - r_*` the comb is exponentially below the
Cardy weight, `∫_{t ≤ t(x_-)} (|u| + |ĥ_0|) V dt ≤ C e^{-c'/C}`, with the integrand integrable. -/
theorem e9 : E9 := by
  obtain ⟨r1, hr1, h1⟩ := UpperE1.e1
  obtain ⟨r2, hr2, h2⟩ := UpperE2.e2
  have hk := kTip_pos
  have hξ := xiStar_pos
  refine ⟨min (min r1 r2) (xiStar / 2), lt_min (lt_min hr1 hr2) (by positivity), fun rs hrs hsr => ?_⟩
  have hsr1 : rs ≤ r1 := hsr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsr2 : rs ≤ r2 := hsr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsrξ : rs ≤ xiStar / 2 := hsr.trans (min_le_right _ _)
  obtain ⟨R1, hR1, h1⟩ := h1 rs hrs hsr1
  obtain ⟨R2, hR2, h2⟩ := h2 rs hrs hsr2
  let R : ParamRange :=
    ⟨min (min R1.ν0max R2.ν0max) (kTip / 10), fun ν => max (R1.Kmin ν) (R2.Kmin ν),
      max R1.CIlin R2.CIlin, max R1.n0min R2.n0min⟩
  refine ⟨R, lt_min (lt_min hR1 hR2) (by positivity), fun P0 hP0 => ?_⟩
  have hP1 : R1.ok0 P0 :=
    ⟨hP0.1.trans ((min_le_left _ _).trans (min_le_left _ _)), (le_max_left _ _).trans hP0.2⟩
  have hP2 : R2.ok0 P0 :=
    ⟨hP0.1.trans ((min_le_left _ _).trans (min_le_right _ _)), (le_max_right _ _).trans hP0.2⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_right _ _)
  obtain ⟨Ce, hCe1, h1⟩ := h1 P0 hP1
  obtain ⟨C2, hC21, h2⟩ := h2 P0 hP2
  have hCe : 0 ≤ Ce := by linarith
  have hC2 : 0 ≤ C2 := by linarith
  obtain ⟨A, B, CE, δ0, hCE, hδ0, hB, c1u, hc1u, hu⟩ := u_mul_V_le hrs P0
  obtain ⟨Ah, κ, δh, hAh, hκ, hδh, hhat⟩ := hhat_mul_V_le hrs
  obtain ⟨δS, CS, hδS, hδS10, -, hSD⟩ := h0Vir_edgeHankelHyp
  have hκ1 : 0 < (2.228 : ℝ) * rs ^ ((3 : ℝ) / 2) := by
    have := Real.rpow_pos_of_pos hrs ((3 : ℝ) / 2); positivity
  set κ' : ℝ := min ((2.228 : ℝ) * rs ^ ((3 : ℝ) / 2)) κ with hκ'
  have hκ'0 : 0 < κ' := lt_min hκ1 hκ
  refine ⟨max 1 (2 / κ'), le_max_left _ _, fun P hP hPR D hD => ?_⟩
  have hPR1 : R1.ok P := ⟨hP ▸ hP1, (add_le_add le_rfl ((le_max_left _ _))).trans hPR.2.1,
    (le_max_left _ _).trans hPR.2.2⟩
  have hPR2 : R2.ok P := ⟨hP ▸ hP2, (add_le_add le_rfl ((le_max_right _ _))).trans hPR.2.1,
    (le_max_right _ _).trans hPR.2.2⟩
  obtain ⟨c₁, h1c⟩ := h1 P hP hPR1 D hD
  obtain ⟨c₂, h2c⟩ := h2 P hP hPR2 D hD
  subst hP
  set K : ℝ := 2 * CE * Real.exp (A + B * Ce) + 4 / 3 * Ah * Real.exp C2 with hK
  obtain ⟨c3, hc3, hlam⟩ := UpperE1.lam_le_of_large (show 0 < rs / (2 * (Ce + 1)) by positivity)
  have hev1 := eventually_delta_pos_lt' P.toCutoffParams (show 0 < min (min δ0 δh) δS from
    lt_min (lt_min hδ0 hδh) hδS)
  have hev2 := poly_exp_small K κ' hκ'0
  obtain ⟨c0, hc0ev⟩ := eventually_atTop.mp (hev1.and (hev2.and
    (eventually_ge_atTop (max (max (max c1u c₁) (max c₂ c3)) (max 24 (Real.exp (1 / P.Kδ)))))))
  refine ⟨c0, fun c hc d hd => ?_⟩
  obtain ⟨⟨hc1, hδpos, hδlt⟩, hpoly, hcbig⟩ := hc0ev c hc
  have hcu : c1u ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hcbig)
  have hc₁ : c₁ ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hcbig)
  have hc₂ : c₂ ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hcbig)
  have hc₃ : c3 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hcbig)
  have hc24 : 24 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hcbig)
  have hcexp : Real.exp (1 / P.Kδ) ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hcbig)
  have hc0 : 0 < c := by linarith
  have hδlt0 : delta P.toCutoffParams c < δ0 :=
    hδlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδlth : delta P.toCutoffParams c < δh :=
    hδlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδltS : delta P.toCutoffParams c < δS := hδlt.trans_le (min_le_right _ _)
  have hKδ := P.Kδ_pos
  have hlog : 1 ≤ P.Kδ * Real.log c := by
    have h1 : 1 / P.Kδ ≤ Real.log c := (Real.le_log_iff_exp_le hc0).mpr hcexp
    rw [div_le_iff₀ hKδ] at h1
    linarith
  have hCes : Ce * lam c ≤ rs / 2 := by
    have h := hlam c hc₃
    have : Ce * lam c ≤ Ce * (rs / (2 * (Ce + 1))) := mul_le_mul_of_nonneg_left h hCe
    refine this.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  -- the data of `E1` and `E2` at `c`
  obtain ⟨_, _, _, _, _, hchi, hxi, _, hw, _, _, hsum⟩ := h1c c hc₁ d hd
  have hw' : ∀ k : ℕ, 2 ≤ k → eta P c k < 1 / 4 ∧ 0 ≤ epsPrime P c k ∧ epsPrime P c k ≤ 1 / 8 ∧
      epsPrime P c k ≤ Ce * lam c := fun k hk2 => by
    obtain ⟨_, a, b, c', d'⟩ := hw k hk2
    exact ⟨a, b, c', d'⟩
  have hwid : ∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8 := fun k hk2 => by
    obtain ⟨_, a, b, _⟩ := hw' k hk2
    rw [abs_of_nonneg a]; exact b
  obtain ⟨L, _, hexp, _, _, hbound, _, _⟩ := h2c c hc₂ d hd
  have hLdata : ∃ L : ℂ → ℂ, (∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 → Complex.exp (L b) = BD P c d b) ∧
      ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 →
        ‖L b - (c : ℂ) * Phi0 b - OuterStrip.DeltaPhi (delta P.toCutoffParams c) b‖ ≤ C2 :=
    ⟨L, hexp, fun b hb => (hbound b hb).1⟩
  -- continuity
  have hEH := hSD P c d hc0 hδpos hδltS hwid
  have hδ4 : delta P.toCutoffParams c < 1 / 4 := by linarith only [hδltS, hδS10]
  obtain ⟨hcont_u, hcont_h1, -⟩ := hhat_facts hc0 (by positivity : 0 < 2 * π) hδpos hδ4 hEH
  have hcont_h : ContinuousOn (hankelTransform srcVir.w (envProfile c (h0Vir P c d))) (Ici 0) := hcont_h1
  have hVc : Continuous (Vker c) := srcVir.continuous_cardyV (c / 12)
  have hxs : 0 < xiStar - rs := by linarith only [hsrξ, hξ]
  set δp : ℝ := (delta P.toCutoffParams c) ^ (-(1 : ℝ) / 2) with hδp
  have hδp0 : 0 ≤ δp := Real.rpow_nonneg hδpos.le _
  set a1 : ℝ := 2 * CE * δp * Real.exp (A + B * Ce) *
    Real.exp (-((2.228 : ℝ) * rs ^ ((3 : ℝ) / 2) * c)) with ha1
  set b2 : ℝ := Ah * Real.exp C2 * c ^ (1 / 2 : ℝ) * δp * Real.exp (-(κ * c)) with hb2
  have hb20 : 0 ≤ b2 := by positivity
  have hU : ∀ x : ℝ, 0 < x → x ≤ xiStar - rs → |(h0Vir P c d (x : ℂ)).re| * |Vker c (c * x ^ 2 / 3)| ≤ a1 :=
    fun x hx0 hxr => hu Ce hCe P rfl hν c hcu d hchi hw' hsum hCes hδpos hδlt0 x hx0 hxr
  have hH : ∀ x : ℝ, 0 < x → x ≤ xiStar - rs →
      |hhatProf P c d x| * |Vker c (c * x ^ 2 / 3)| ≤ b2 * x ^ (-(1 / 2 : ℝ)) := by
    intro x hx0 hxr
    refine (hhat C2 hC2 P c d hc24 hδpos hδlth hwid hLdata x hx0 hxr).trans (le_of_eq ?_)
    simp only [hb2, hδp]; ring
  obtain ⟨hint, hbd⟩ := e9_core hc0 hxs hb20 hcont_u hcont_h hVc hU hH
  refine ⟨hint, hbd.trans ?_⟩
  have hT0 : 0 < c / 3 * (xiStar - rs) ^ 2 := by positivity
  have hξ1 : xiStar < 1 := xiStar_lt_one
  have hTc : c / 3 * (xiStar - rs) ^ 2 ≤ c := by
    have : (xiStar - rs) ^ 2 ≤ 1 := by nlinarith only [hξ1, hxs, hrs]
    nlinarith only [this, hc0]
  have hc1' : (1 : ℝ) ≤ c := by linarith only [hc1]
  have hpow_le : ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 → c ^ q ≤ c := fun {q} _ hq1 =>
    (Real.rpow_le_rpow_of_exponent_le hc1' hq1).trans (le_of_eq (Real.rpow_one c))
  have hTp : (c / 3 * (xiStar - rs) ^ 2) ^ (3 / 4 : ℝ) ≤ c :=
    (Real.rpow_le_rpow hT0.le hTc (by norm_num)).trans (hpow_le (by norm_num) (by norm_num))
  have hδpc : δp ≤ c := (delta_rpow_le P.toCutoffParams hc1 hlog).trans (hpow_le (by norm_num) (by norm_num))
  have hfin := final_arith (c := c) (T := c / 3 * (xiStar - rs) ^ 2) (Tp := (c / 3 * (xiStar - rs) ^ 2) ^ (3 / 4 : ℝ))
    (δp := δp) (CE := CE)
    (E1 := Real.exp (A + B * Ce)) (Ah := Ah) (E2 := Real.exp C2) (c2 := c ^ (1 / 2 : ℝ)) (c4 := c ^ (1 / 4 : ℝ))
    (κ1 := (2.228 : ℝ) * rs ^ ((3 : ℝ) / 2)) (κ := κ) hc1' hT0.le hTc (Real.rpow_nonneg hT0.le _) hTp hδp0 hδpc
    hCE.le (Real.exp_pos _).le hAh.le (Real.exp_pos _).le (hpow_le (by norm_num) (by norm_num))
    (Real.rpow_nonneg hc0.le _) (hpow_le (by norm_num) (by norm_num))
  have hCpos : 1 ≤ max 1 (2 / κ') := le_max_left _ _
  have hC2k : 2 ≤ κ' * max 1 (2 / κ') := by
    have := le_max_right 1 (2 / κ')
    rw [div_le_iff₀ hκ'0] at this
    linarith only [this]
  have hCp : 0 < max 1 (2 / κ') := by linarith only [hCpos]
  have hexp1 : Real.exp (-(κ' / 2 * c)) ≤ Real.exp (-(c / max 1 (2 / κ'))) := by
    refine Real.exp_le_exp.mpr ?_
    have : c / max 1 (2 / κ') ≤ κ' / 2 * c := by
      rw [div_le_iff₀ hCp]
      nlinarith only [hC2k, hc0]
    linarith only [this]
  have hexp2 : Real.exp (-(c / max 1 (2 / κ'))) ≤ max 1 (2 / κ') * Real.exp (-(c / max 1 (2 / κ'))) := by
    have hp := Real.exp_pos (-(c / max 1 (2 / κ')))
    nlinarith only [hp, hCpos]
  calc _ ≤ K * c ^ 4 * Real.exp (-(κ' * c)) := by
        have e : (b2 * c ^ (1 / 4 : ℝ)) =
            Ah * Real.exp C2 * c ^ (1 / 2 : ℝ) * δp * c ^ (1 / 4 : ℝ) * Real.exp (-(κ * c)) := by
          simp only [hb2]; ring
        rw [e]
        exact hfin
    _ ≤ Real.exp (-(κ' / 2 * c)) := hpoly
    _ ≤ _ := hexp1.trans hexp2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.e9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e9

end FormalResearch.ModularBootstrap.FiveTerm.UpperE9
