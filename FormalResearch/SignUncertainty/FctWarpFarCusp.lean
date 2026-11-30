/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarCutoff
public import FormalResearch.SignUncertainty.FctWarpFarModelFourier

/-!
# Far band `fct:warp-asymp` (4): the abstract half-line cusp estimate

`cusp_halfline_estimate` compares a half-line phase integral `∫₀^∞ a(τ) e^{icΦ(τ)} dτ` with the explicit model
`∫₀^∞ farModelAmp(τ) e^{icuτ} dτ` (exact Fourier transform, `FctWarpFarModelFourier`), when

* `a` is a shoulder amplitude on `(0, ∞)` (`‖∂^k a‖ ≤ A edgeW^{-k} τ^{-1/2} (1+τ)^{-2}`, `k ≤ 6`);
* `Φh` is a phase on `{r < |τ|}` with `|Φh'| ≥ u'/4` and symbol bounds, equal to `Φ` on `(0, T]`;
* in the endpoint zone `τ ≤ 2r` the integrands differ by `τ^{-1/2} K_e` (cusp expansion);
* the tail `∫_{(T,∞)} ‖a‖ ≤ E_t`.

The difference is `≤ K_e · 2 (2r)^{1/2} + C_s (A (c u')^{-6} + (c u)^{-6}) r^{1/2-6} + 2 E_t`:
the endpoint zone, the two shoulder integrations by parts (`halfline_shoulder`, `n = 6`) against the cutoff
`fctChi (τ / (2r))`, and the tail where `Φh ≠ Φ`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- `‖exp (I * real)‖ = 1`. -/
lemma norm_exp_I_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  simp [mul_comm]

/-- **The abstract half-line cusp estimate.** -/
theorem cusp_halfline_estimate {K : ℕ → ℝ} (hK : ∀ k, 0 ≤ K k) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ {c u u' r T A Ke Et : ℝ} {a : ℝ → ℂ} {Φ Φh : ℝ → ℝ},
      0 < c → 0 < u → 0 < u' → 0 < r → r ≤ 1 → 0 ≤ T → 0 ≤ A → 0 ≤ Ke →
      ContDiffOn ℝ (6 : ℕ) a (Ioi 0) →
      (∀ k ≤ 6, ∀ τ : ℝ, 0 < τ →
        ‖iteratedDeriv k a τ‖ ≤ A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) →
      ContinuousOn Φ (Ioi 0) →
      ContDiffOn ℝ ((6 + 1 : ℕ) : WithTop ℕ∞) Φh {τ : ℝ | r < |τ|} →
      (∀ τ : ℝ, r < |τ| → (1 / 4) * u' ≤ |deriv Φh τ|) →
      (∀ k, 1 ≤ k → k ≤ 6 → ∀ τ : ℝ, r < |τ| →
        |iteratedDeriv (k + 1) Φh τ| ≤ K k * edgeW τ ^ (-(k : ℤ)) * |deriv Φh τ|) →
      (∀ t : ℝ, 0 < t → t ≤ T → Φh t = Φ t) →
      (∀ τ : ℝ, 0 < τ → τ ≤ 2 * r →
        ‖a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) -
            farModelAmp τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ))‖ ≤ τ ^ (-(1 / 2 : ℝ)) * Ke) →
      ∫ τ in Ioi T, ‖a τ‖ ≤ Et →
      ‖(∫ τ in Ioi (0 : ℝ), a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ))) -
          ∫ τ in Ioi (0 : ℝ), farModelAmp τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ))‖ ≤
        Ke * (2 * (2 * r) ^ (1 / 2 : ℝ)) +
          Cs * (A * ((c * u') ^ 6)⁻¹ + ((c * u) ^ 6)⁻¹) * r ^ (1 / 2 - (6 : ℝ)) + 2 * Et := by
  obtain ⟨B, hB0, hB⟩ := fctChi_scaled_bounds 6
  obtain ⟨AG, hAG0, hG_cd, hG_bd⟩ := farModel_symbol 6
  obtain ⟨C1, hC10, hsh1⟩ := halfline_shoulder (n := 6) (by norm_num) (κ := 1 / 4) (by norm_num) hK
  obtain ⟨C2, hC20, hsh2⟩ := halfline_shoulder (n := 6) (by norm_num) (κ := 1) one_pos
    (K := fun _ => (0 : ℝ)) (fun _ => le_refl _)
  set Bs : ℝ := (2 : ℝ) ^ 6 * ∑ j ∈ range (6 + 1), B j with hBs
  have hBs0 : 0 ≤ Bs := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hB0 j)
  refine ⟨max (C1 * Bs) (C2 * Bs * AG), le_max_of_le_left (mul_nonneg hC10 hBs0), ?_⟩
  intro c u u' r T A Ke Et a Φ Φh hc hu hu' hr hr1 hT hA hKe ha_cd ha_bd hΦc hΦh_cd hΦh_lb hΦh_bd hΦeq hend htail
  have h2r : 0 < 2 * r := by linarith
  obtain ⟨hξ_cd, hξ_bd⟩ := hB h2r
  set ξ : ℝ → ℝ := fun t => fctChi (t / (2 * r)) with hξ
  have hξ0 : ∀ t, t ≤ r → ξ t = 0 := fun t ht =>
    fctChi_isCutoff.zero _ (by rw [div_le_iff₀ h2r]; linarith)
  have hξ1 : ∀ t, 2 * r ≤ t → ξ t = 1 := fun t ht =>
    fctChi_isCutoff.one _ (by rw [le_div_iff₀ h2r]; linarith)
  have hξm : ∀ t, 0 ≤ ξ t ∧ ξ t ≤ 1 := fun t => fctChi_isCutoff.mem _
  have hξ_cont : Continuous ξ := hξ_cd.continuous
  have hξC_cont : Continuous (fun t : ℝ => (ξ t : ℂ)) := Complex.continuous_ofReal.comp hξ_cont
  have hξC_bd : ∀ t : ℝ, ‖(ξ t : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hξm t).1]; exact (hξm t).2
  -- amplitude classes
  obtain ⟨hξa_cd, hξa_bd⟩ := shoulder_class_mul (f := ξ) hξ_cd hB0 hξ_bd ha_cd hA ha_bd
  obtain ⟨hξG_cd, hξG_bd⟩ := shoulder_class_mul (f := ξ) hξ_cd hB0 hξ_bd hG_cd hAG0 hG_bd
  -- shoulder 1: `ξ a` against `Φh`
  have hshA := hsh1 (c := c) (u := u') (r := r) (A := Bs * A) (a := fun τ => (ξ τ : ℂ) * a τ) (Φ := Φh)
    hc hu' hr hr1 (mul_nonneg hBs0 hA) hξa_cd
    (fun τ hτ hτr => by simp [hξ0 τ hτr.le])
    (fun k hk τ hτ => by
      have := hξa_bd k hk τ (lt_trans hr hτ)
      rw [hBs]; linarith)
    hΦh_cd hΦh_lb hΦh_bd
  -- shoulder 2: `ξ G` against `u τ`
  have hΦ2_cd : ContDiffOn ℝ ((6 + 1 : ℕ) : WithTop ℕ∞) (fun τ : ℝ => u * τ) {τ : ℝ | r < |τ|} :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hΦ2_d : ∀ τ : ℝ, deriv (fun τ : ℝ => u * τ) τ = u := fun τ => by simp
  have hshG := hsh2 (c := c) (u := u) (r := r) (A := Bs * AG) (a := fun τ => (ξ τ : ℂ) * farModelAmp τ)
    (Φ := fun τ => u * τ) hc hu hr hr1 (mul_nonneg hBs0 hAG0) hξG_cd
    (fun τ hτ hτr => by simp [hξ0 τ hτr.le])
    (fun k hk τ hτ => by
      have := hξG_bd k hk τ (lt_trans hr hτ)
      rw [hBs]; linarith)
    hΦ2_cd (fun τ _ => by rw [hΦ2_d, one_mul]; exact le_abs_self _)
    (fun k hk _ τ _ => by
      have h1 : iteratedDeriv (k + 1) (fun τ : ℝ => u * τ) = fun _ => (0 : ℝ) := by
        rw [iteratedDeriv_succ']
        have : deriv (fun τ : ℝ => u * τ) = fun _ => u := funext hΦ2_d
        rw [this]
        funext x
        rw [iteratedDeriv_const]
        simp [Nat.pos_iff_ne_zero.mp hk]
      rw [h1]; simp)
  -- the objects
  set P : ℝ → ℂ := fun τ => a τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) with hP
  set N : ℝ → ℂ := fun τ => farModelAmp τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ)) with hN
  set E2 : ℝ → ℂ := fun τ => (ξ τ : ℂ) * a τ * Complex.exp (Complex.I * ((c * Φh τ : ℝ) : ℂ)) with hE2
  -- integrability
  have hD := integrableOn_cuspDom
  have hAint : IntegrableOn (fun τ : ℝ => ‖a τ‖) (Ioi 0) := by
    refine (hD.const_mul A).mono' ?_ ?_
    · exact (ha_cd.continuousOn.norm).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => ?_)
      have := ha_bd 0 (by norm_num) τ hτ
      rw [iteratedDeriv_zero] at this
      have hw : edgeW τ ^ (-((0 : ℕ) : ℤ)) = 1 := by simp
      rw [hw, mul_one] at this
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      linarith
  have hGint : IntegrableOn (fun τ : ℝ => ‖farModelAmp τ‖) (Ioi 0) := by
    refine (hD.const_mul AG).mono' ?_ ?_
    · exact (hG_cd.continuousOn.norm).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => ?_)
      have := hG_bd 0 (by norm_num) τ hτ
      rw [iteratedDeriv_zero] at this
      have hw : edgeW τ ^ (-((0 : ℕ) : ℤ)) = 1 := by simp
      rw [hw, mul_one] at this
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      linarith
  have hexp_cont : ContinuousOn (fun τ : ℝ => Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ))) (Ioi 0) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hΦc)))
  have hexpN_cont : Continuous (fun τ : ℝ => Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ))) := by
    fun_prop
  have hP_int : IntegrableOn P (Ioi 0) := by
    refine hAint.mono' ((ha_cd.continuousOn.mul hexp_cont).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ _ => ?_)
    simp only [hP, norm_mul, norm_exp_I_real, mul_one, le_refl]
  have hN_int : IntegrableOn N (Ioi 0) := by
    refine hGint.mono' ((hG_cd.continuousOn.mul hexpN_cont.continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ _ => ?_)
    simp only [hN, norm_mul, norm_exp_I_real, mul_one, le_refl]
  have hξP_int : IntegrableOn (fun τ => (ξ τ : ℂ) * P τ) (Ioi 0) :=
    hP_int.bdd_mul (c := 1) hξC_cont.aestronglyMeasurable (Eventually.of_forall hξC_bd)
  have hξN_int : IntegrableOn (fun τ => (ξ τ : ℂ) * N τ) (Ioi 0) :=
    hN_int.bdd_mul (c := 1) hξC_cont.aestronglyMeasurable (Eventually.of_forall hξC_bd)
  have hE2_int : IntegrableOn E2 (Ioi 0) := hshA.1
  have hE1_int : IntegrableOn (fun τ => (1 - (ξ τ : ℂ)) * (P τ - N τ)) (Ioi 0) := by
    have h1 : Continuous (fun t : ℝ => (1 : ℂ) - (ξ t : ℂ)) := continuous_const.sub hξC_cont
    refine (hP_int.sub hN_int).bdd_mul (c := 2) h1.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    calc ‖(1 : ℂ) - (ξ t : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖(ξ t : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [hξC_bd t]
  have hE3_int : IntegrableOn (fun τ => (ξ τ : ℂ) * P τ - E2 τ) (Ioi 0) := hξP_int.sub hE2_int
  -- the decomposition
  set E1 : ℝ → ℂ := fun τ => (1 - (ξ τ : ℂ)) * (P τ - N τ) with hE1
  set E3 : ℝ → ℂ := fun τ => (ξ τ : ℂ) * P τ - E2 τ with hE3
  set E4 : ℝ → ℂ := fun τ => (ξ τ : ℂ) * N τ with hE4
  have hE1_int' : IntegrableOn E1 (Ioi 0) := hE1_int
  have hE3_int' : IntegrableOn E3 (Ioi 0) := hE3_int
  have hE4_int' : IntegrableOn E4 (Ioi 0) := hξN_int
  have hE31_int : IntegrableOn (fun τ => E3 τ + E2 τ) (Ioi 0) := hE3_int'.add hE2_int
  have hE_all_int : IntegrableOn (fun τ => E1 τ + (E3 τ + E2 τ)) (Ioi 0) := hE1_int'.add hE31_int
  have hint_eq : (∫ τ in Ioi (0 : ℝ), P τ) - ∫ τ in Ioi (0 : ℝ), N τ =
      (∫ τ in Ioi (0 : ℝ), E1 τ) + ((∫ τ in Ioi (0 : ℝ), E3 τ) + ∫ τ in Ioi (0 : ℝ), E2 τ) -
        ∫ τ in Ioi (0 : ℝ), E4 τ := by
    rw [← integral_sub hP_int hN_int]
    have hpt : ∀ τ ∈ Ioi (0 : ℝ), P τ - N τ = (E1 τ + (E3 τ + E2 τ)) - E4 τ := fun τ _ => by
      simp only [hE1, hE3, hE4]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub hE_all_int hE4_int',
      integral_add hE1_int' hE31_int, integral_add hE3_int' hE2_int]
  -- the four bounds
  have hE2_bd : ‖∫ τ in Ioi (0 : ℝ), E2 τ‖ ≤ C1 * (Bs * A) * ((c * u') ^ 6)⁻¹ * r ^ (1 / 2 - (6 : ℝ)) := hshA.2
  have hξN_bd : ‖∫ τ in Ioi (0 : ℝ), E4 τ‖ ≤
      C2 * (Bs * AG) * ((c * u) ^ 6)⁻¹ * r ^ (1 / 2 - (6 : ℝ)) := by
    have hcongr : ∀ τ ∈ Ioi (0 : ℝ), (ξ τ : ℂ) * N τ =
        (ξ τ : ℂ) * farModelAmp τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ)) := fun τ _ => by
      simp only [hN]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact hshG.2
  have hE3_bd : ‖∫ τ in Ioi (0 : ℝ), ((ξ τ : ℂ) * P τ - E2 τ)‖ ≤ 2 * Et := by
    have hzero : ∀ τ ∈ Ioi (0 : ℝ) \ Ioi T, (ξ τ : ℂ) * P τ - E2 τ = 0 := by
      intro τ hτ
      have hτ0 : 0 < τ := hτ.1
      have hτT : τ ≤ T := not_lt.mp hτ.2
      simp only [hP, hE2, hΦeq τ hτ0 hτT]; ring
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hT) hzero]
    have hint2 : IntegrableOn (fun τ => 2 * ‖a τ‖) (Ioi T) := (hAint.mono_set (Ioi_subset_Ioi hT)).const_mul 2
    refine (norm_integral_le_of_norm_le hint2
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ => ?_))).trans ?_
    · have h1 : ‖(ξ τ : ℂ) * P τ‖ ≤ ‖a τ‖ := by
        simp only [hP, norm_mul, norm_exp_I_real, mul_one]
        calc ‖(ξ τ : ℂ)‖ * ‖a τ‖ ≤ 1 * ‖a τ‖ := mul_le_mul_of_nonneg_right (hξC_bd τ) (norm_nonneg _)
          _ = _ := one_mul _
      have h2 : ‖E2 τ‖ ≤ ‖a τ‖ := by
        simp only [hE2, norm_mul, norm_exp_I_real, mul_one]
        calc ‖(ξ τ : ℂ)‖ * ‖a τ‖ ≤ 1 * ‖a τ‖ := mul_le_mul_of_nonneg_right (hξC_bd τ) (norm_nonneg _)
          _ = _ := one_mul _
      calc ‖(ξ τ : ℂ) * P τ - E2 τ‖ ≤ ‖(ξ τ : ℂ) * P τ‖ + ‖E2 τ‖ := norm_sub_le _ _
        _ ≤ 2 * ‖a τ‖ := by linarith
    · rw [integral_const_mul]; linarith [htail]
  have hE1_bd : ‖∫ τ in Ioi (0 : ℝ), (1 - (ξ τ : ℂ)) * (P τ - N τ)‖ ≤ Ke * (2 * (2 * r) ^ (1 / 2 : ℝ)) := by
    have hzero : ∀ τ ∈ Ioi (0 : ℝ) \ Set.Ioc 0 (2 * r), (1 - (ξ τ : ℂ)) * (P τ - N τ) = 0 := by
      intro τ hτ
      have : 2 * r ≤ τ := by
        by_contra h
        exact hτ.2 ⟨hτ.1, (not_le.mp h).le⟩
      simp [hξ1 τ this]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self hzero]
    have hint_g : IntegrableOn (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ)) * Ke) (Set.Ioc 0 (2 * r)) := by
      have : IntegrableOn (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 (2 * r)) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le h2r.le]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact this.mul_const Ke
    refine (norm_integral_le_of_norm_le hint_g
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ hτ => ?_))).trans ?_
    · rw [norm_mul]
      have h0 := hend τ hτ.1 hτ.2
      have h1 : ‖(1 : ℂ) - (ξ τ : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [(hξm τ).2])]
        linarith [(hξm τ).1]
      calc ‖(1 : ℂ) - (ξ τ : ℂ)‖ * ‖P τ - N τ‖ ≤ 1 * (τ ^ (-(1 / 2 : ℝ)) * Ke) :=
            mul_le_mul h1 h0 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [integral_mul_const, ← intervalIntegral.integral_of_le h2r.le, integral_rpow (Or.inl (by norm_num))]
      have h12 : (-(1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
      rw [h12, Real.zero_rpow (by norm_num)]
      refine le_of_eq ?_
      ring
  -- assemble
  have hR : 0 ≤ r ^ (1 / 2 - (6 : ℝ)) := Real.rpow_nonneg hr.le _
  have hX : 0 ≤ ((c * u') ^ 6)⁻¹ := inv_nonneg.mpr (by positivity)
  have hY : 0 ≤ ((c * u) ^ 6)⁻¹ := inv_nonneg.mpr (by positivity)
  have hm1 : C1 * Bs ≤ max (C1 * Bs) (C2 * Bs * AG) := le_max_left _ _
  have hm2 : C2 * Bs * AG ≤ max (C1 * Bs) (C2 * Bs * AG) := le_max_right _ _
  have hE2' : C1 * (Bs * A) * ((c * u') ^ 6)⁻¹ * r ^ (1 / 2 - (6 : ℝ)) ≤
      max (C1 * Bs) (C2 * Bs * AG) * (A * ((c * u') ^ 6)⁻¹) * r ^ (1 / 2 - (6 : ℝ)) := by
    have : C1 * (Bs * A) * ((c * u') ^ 6)⁻¹ = (C1 * Bs) * (A * ((c * u') ^ 6)⁻¹) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm1 (mul_nonneg hA hX)) hR
  have hE4' : C2 * (Bs * AG) * ((c * u) ^ 6)⁻¹ * r ^ (1 / 2 - (6 : ℝ)) ≤
      max (C1 * Bs) (C2 * Bs * AG) * ((c * u) ^ 6)⁻¹ * r ^ (1 / 2 - (6 : ℝ)) := by
    have : C2 * (Bs * AG) * ((c * u) ^ 6)⁻¹ = (C2 * Bs * AG) * ((c * u) ^ 6)⁻¹ := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm2 hY) hR
  have hnorm : ‖(∫ τ in Ioi (0 : ℝ), P τ) - ∫ τ in Ioi (0 : ℝ), N τ‖ ≤
      ‖∫ τ in Ioi (0 : ℝ), (1 - (ξ τ : ℂ)) * (P τ - N τ)‖ +
        (‖∫ τ in Ioi (0 : ℝ), ((ξ τ : ℂ) * P τ - E2 τ)‖ + ‖∫ τ in Ioi (0 : ℝ), E2 τ‖) +
          ‖∫ τ in Ioi (0 : ℝ), (ξ τ : ℂ) * N τ‖ := by
    rw [hint_eq]
    refine (norm_sub_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    gcongr
    exact norm_add_le _ _
  have hfinal := hnorm.trans (add_le_add (add_le_add hE1_bd (add_le_add hE3_bd hE2_bd)) hξN_bd)
  refine hfinal.trans ?_
  nlinarith only [hE2', hE4']

/-- info: 'FormalResearch.SignUncertainty.cusp_halfline_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cusp_halfline_estimate

end FormalResearch.SignUncertainty
