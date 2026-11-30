module

public import FormalResearch.ModularBootstrap.Blowup.NormLimitConcrete
public import FormalResearch.ModularBootstrap.Blowup.NormLimitSAbstract

/-!
# `bl:norm` (`s`-variable form) for fixed-weight problems

Source: `CFT/modular_bootstrap/paper/blowup_limit.tex`, Lemma BL-N (`bl:norm`).

Instance, for fixed-weight problems, of `NormLimitSAbstract.blnorm_s_of_u_gen`.  Bridges `NormLimitConcrete` (`airy_blnorm`, `clark_blnorm`, `hb_blnorm` in the Langer `u`-variable)
to the paper's `s`-variable formulation:

* `normProfileS G s := (β : ℂ) * normProfile G (-β s)` (`Φ_N(s) = (β / ‖G_N‖₁) G_N(-β s)`),
  with `‖normProfileS G‖₁ = 1`;
* `psiTildeS prob c' g s := (β : ℂ) * psiTilde prob c' g (-β s)` (the Langer density in `s`);
* threshold translation `(T_j - ξ̄ c'_j) / c'_j^{1/3}` via `virasoro_deltaChart_err` and
  `uAiry`;
* `hb_blnorm_s`, `airy_blnorm_s`, `clark_blnorm_s`:
  upper-bounded `(T_j - ξ̄ c'_j) / c'_j^{1/3} ≤ S_hi` gives
  (a) `liminf (T_j - ξ̄ c'_j) / c'_j^{1/3} ≥ -c_* z_m`, and
  (b) if `(T_j - ξ̄ c'_j) / c'_j^{1/3} ≤ -c_* z_m + o(1)` (forcing convergence to `-c_* z_m` and
  `uAiry (c'_j) (T_j) → z_m`), then `psiTildeS` and its derivatives converge locally uniformly to
  `normProfileS`, converge in `L¹(ℝ)` with no escaping mass, and `M[g_j]⁻¹ ∫₀^∞ g_j V → 0`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Blowup

open FormalResearch.ModularBootstrap Crossing PoissonJensen WeightAxioms TipFront ConcreteBootstrap
  FixedWeightTip Upper.Rigidity FormalResearch.Special FormalResearch.SignUncertainty

/-- Rescaled Langer density in the `s`-variable: `Φ_j^L(s) = β Ψ̃_j(-β s)`. -/
noncomputable def psiTildeS (prob : FixedWeightProblem) (c' : ℝ) (g : ℝ → ℝ) (s : ℂ) : ℂ :=
  ((betaTip : ℝ) : ℂ) * psiTilde prob c' g (-((betaTip : ℝ) : ℂ) * s)

private lemma vac_integral_tendsto_zero_of_blnorm {prob : FixedWeightProblem}
    (D : UniformPropositionPData prob) {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0)) (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, IsSlackFeasible prob (c' n / 12) (T n) (η n) (g n))
    (hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, T n ≤ virasoroDeltaChart (c' n) (-K))
    (hre : Tendsto (fun n => ∫ x in (-(chartAC D.r_1 (c' n) ^ 2))..(chartAC D.r_1 (c' n) ^ 2),
      (psiTilde prob (c' n) (g n) (x : ℂ)).re) atTop (𝓝 0)) :
    Tendsto (fun n => (prob.cardyNorm (c' n / 12) (g n))⁻¹ *
      ∫ t in Ioi (0 : ℝ), g n t * prob.cardyV (c' n / 12) t) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hKev⟩ := hK
  obtain ⟨c_S, C₀, C_gap, κ_gap, hcS, _hC₀, hC_gap, hκ_gap, key⟩ := densityHyp_of_slack D
  have hη4 : ∀ᶠ n in atTop, η n ≤ 1 / 4 := hη.eventually (eventually_le_nhds (by norm_num))
  have hc_ge := hc'.eventually (eventually_ge_atTop c_S)
  have hcA := ((tendsto_chartAC_sq D.hr1_pos).comp hc').eventually (eventually_gt_atTop K)
  have hdl0 : Tendsto (fun n => C_gap * Real.exp (-κ_gap * c' n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => -κ_gap * c' n) atTop atBot :=
      hc'.const_mul_atTop_of_neg (by linarith)
    simpa only [mul_zero, Function.comp] using (Real.tendsto_exp_atBot.comp h1).const_mul C_gap
  have h_lo_ev : ∀ᶠ n in atTop,
      (∫ x in (-(chartAC D.r_1 (c' n) ^ 2))..(chartAC D.r_1 (c' n) ^ 2),
        (psiTilde prob (c' n) (g n) (x : ℂ)).re) - C_gap * Real.exp (-κ_gap * c' n) ≤
      (prob.cardyNorm (c' n / 12) (g n))⁻¹ *
        ∫ t in Ioi (0 : ℝ), g n t * prob.cardyV (c' n / 12) t := by
    filter_upwards [hc_ge, hη0, hη4, hsf, hKev, hcA] with n hcS_n hη0_n hη4_n hsf_n hK_n hKA_n
    have hc'_pos : 0 < c' n := D.hc₀_pos.trans_le (hcS.trans hcS_n)
    have hc'_c₀ : D.c₀ ≤ c' n := hcS.trans hcS_n
    have hint := interior_of_le_neg D.hr1_pos hc'_pos hK0 hKA_n hK_n
    obtain ⟨hdl, _, hT_lo, _⟩ := key hcS_n hη0_n hη4_n hsf_n hint
    have hA2_nn : 0 ≤ chartAC D.r_1 (c' n) ^ 2 := sq_nonneg _
    have hA2_vir := chartAC_sq_le_virasoroAC_sq D.hr1_pos hc'_pos.le
    have hre_eq := psiTilde_re_integral_eq prob hc'_pos hsf_n.1 (a := -(chartAC D.r_1 (c' n) ^ 2))
      (b := chartAC D.r_1 (c' n) ^ 2) (by linarith) hA2_vir (by linarith)
    set t_lo := virasoroDeltaChart (c' n) (chartAC D.r_1 (c' n) ^ 2)
    set t_hi := virasoroDeltaChart (c' n) (-(chartAC D.r_1 (c' n) ^ 2))
    have ht_lo_pos : 0 < t_lo := virasoroDeltaChart_pos hc'_pos
      (chart_real_abs_le_virasoro D.hr1_pos hc'_pos (by rw [abs_of_nonneg hA2_nn]))
    have ht_lo_hi : t_lo ≤ t_hi := (hT_lo.trans hint).le
    have ht_hi_nn : 0 ≤ t_hi := ht_lo_pos.le.trans ht_lo_hi
    have hV_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ prob.cardyV (c' n / 12) t := fun {t} ht =>
      (D.cardyV_nonneg hc'_c₀ ht)
    have hgv_int : IntegrableOn (fun t => g n t * prob.cardyV (c' n / 12) t) (Ioi 0) :=
      hsf_n.1.int_cardy.norm.mono'
        (((hsf_n.1.cont.mul (continuous_cardyV prob (c' n / 12)).continuousOn).mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (Eventually.of_forall fun t => by simp [Real.norm_eq_abs])
    have hsplit1 : ∫ t in Ioi (0 : ℝ), g n t * prob.cardyV (c' n / 12) t =
        (∫ t in (0 : ℝ)..t_hi, g n t * prob.cardyV (c' n / 12) t) +
        ∫ t in Ioi t_hi, g n t * prob.cardyV (c' n / 12) t := by
      rw [intervalIntegral.integral_of_le ht_hi_nn, ← setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hgv_int.mono_set Ioc_subset_Ioi_self)
        (hgv_int.mono_set (Ioi_subset_Ioi ht_hi_nn)), Ioc_union_Ioi_eq_Ioi ht_hi_nn]
    have hsplit2 : ∫ t in (0 : ℝ)..t_hi, g n t * prob.cardyV (c' n / 12) t =
        (∫ t in (0 : ℝ)..t_lo, g n t * prob.cardyV (c' n / 12) t) +
        ∫ t in t_lo..t_hi, g n t * prob.cardyV (c' n / 12) t := by
      have hcont : ContinuousOn (fun t => g n t * prob.cardyV (c' n / 12) t) (Ici 0) :=
        hsf_n.1.cont.mul (continuous_cardyV prob (c' n / 12)).continuousOn
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht_lo_pos.le)
        ((hcont.mono (fun t (ht : t ∈ Set.Icc (_ : ℝ) _) => ht_lo_pos.le.trans ht.1)).intervalIntegrable_of_Icc
          ht_lo_hi)).symm
    have htail_nn : 0 ≤ ∫ t in Ioi t_hi, g n t * prob.cardyV (c' n / 12) t :=
      setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (hsf_n.2.2.2 t (hint.le.trans (mem_Ioi.mp ht).le)) (hV_nn (ht_hi_nn.trans (mem_Ioi.mp ht).le))
    have h_lobe_bd : -(prob.cardyNorm (c' n / 12) (g n) * deltaLobe prob D.r_1 (c' n) (g n)) ≤
        ∫ t in (0 : ℝ)..t_lo, g n t * prob.cardyV (c' n / 12) t := by
      have hlobe_eq : ∫ t in (0 : ℝ)..t_lo, |g n t| * prob.cardyV (c' n / 12) t =
          prob.cardyNorm (c' n / 12) (g n) * deltaLobe prob D.r_1 (c' n) (g n) := by
        rw [deltaLobe, ← mul_assoc, mul_inv_cancel₀ hsf_n.2.1.ne', one_mul]
      have hcont1 : ContinuousOn (fun t => -(g n t * prob.cardyV (c' n / 12) t)) (Icc 0 t_lo) :=
        ((hsf_n.1.cont.mul (continuous_cardyV prob (c' n / 12)).continuousOn).mono Icc_subset_Ici_self).neg
      have hcont2 : ContinuousOn (fun t => |g n t| * prob.cardyV (c' n / 12) t) (Icc 0 t_lo) :=
        (hsf_n.1.cont.abs.mul (continuous_cardyV prob (c' n / 12)).continuousOn).mono Icc_subset_Ici_self
      have hi1 : IntervalIntegrable (fun t => -(g n t * prob.cardyV (c' n / 12) t)) volume 0 t_lo :=
        hcont1.intervalIntegrable_of_Icc ht_lo_pos.le
      have hi2 : IntervalIntegrable (fun t => |g n t| * prob.cardyV (c' n / 12) t) volume 0 t_lo :=
        hcont2.intervalIntegrable_of_Icc ht_lo_pos.le
      have hm := intervalIntegral.integral_mono_on ht_lo_pos.le hi1 hi2 fun t ht => by
        calc -(g n t * prob.cardyV (c' n / 12) t) = (-g n t) * prob.cardyV (c' n / 12) t := by ring
          _ ≤ |g n t| * prob.cardyV (c' n / 12) t :=
              mul_le_mul_of_nonneg_right (neg_le_abs _) (hV_nn ht.1)
      rw [intervalIntegral.integral_neg, hlobe_eq] at hm
      linarith
    have htot_lo : (prob.cardyNorm (c' n / 12) (g n))⁻¹ *
        (∫ t in t_lo..t_hi, g n t * prob.cardyV (c' n / 12) t) - deltaLobe prob D.r_1 (c' n) (g n) ≤
        (prob.cardyNorm (c' n / 12) (g n))⁻¹ * ∫ t in Ioi (0 : ℝ), g n t * prob.cardyV (c' n / 12) t := by
      have h_int_ineq : (∫ t in t_lo..t_hi, g n t * prob.cardyV (c' n / 12) t) -
          prob.cardyNorm (c' n / 12) (g n) * deltaLobe prob D.r_1 (c' n) (g n) ≤
          ∫ t in Ioi (0 : ℝ), g n t * prob.cardyV (c' n / 12) t := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left h_int_ineq (inv_nonneg.mpr hsf_n.2.1.le)
      have h_id : (prob.cardyNorm (c' n / 12) (g n))⁻¹ *
          ((∫ t in t_lo..t_hi, g n t * prob.cardyV (c' n / 12) t) -
            prob.cardyNorm (c' n / 12) (g n) * deltaLobe prob D.r_1 (c' n) (g n)) =
          (prob.cardyNorm (c' n / 12) (g n))⁻¹ * (∫ t in t_lo..t_hi, g n t * prob.cardyV (c' n / 12) t) -
            deltaLobe prob D.r_1 (c' n) (g n) := by
        field_simp [hsf_n.2.1.ne']
      linarith
    rw [← hre_eq] at htot_lo
    linarith
  have h_hi_ev : ∀ᶠ n in atTop,
      (prob.cardyNorm (c' n / 12) (g n))⁻¹ *
        ∫ t in Ioi (0 : ℝ), g n t * prob.cardyV (c' n / 12) t ≤ η n := by
    filter_upwards [hsf] with n hsf_n
    have hmul := mul_le_mul_of_nonneg_left hsf_n.2.2.1 (inv_nonneg.mpr hsf_n.2.1.le)
    have hid : (prob.cardyNorm (c' n / 12) (g n))⁻¹ * (η n * prob.cardyNorm (c' n / 12) (g n)) = η n := by
      field_simp [hsf_n.2.1.ne']
    rwa [hid] at hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hre.sub hdl0) hη h_lo_ev h_hi_ev

private theorem blnorm_s_of_u {prob : FixedWeightProblem} (D : UniformPropositionPData prob)
    (z_m : ℝ) (G_lim : ℂ → ℂ) (hExt : ExtremalProfile G_lim)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, IsSlackFeasible prob (c' n / 12) (T n) (η n) (g n))
    (hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop, (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ S_hi)
    (h_u_main : ∀ (K : ℝ), 0 ≤ K → (∀ᶠ n in atTop, T n ≤ virasoroDeltaChart (c' n) (-K)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, chartUT (c' n) (T n) ≤ z_m + ε) ∧
      ((∀ x < z_m, ∀ᶠ n in atTop, x ≤ chartUT (c' n) (T n)) →
        Tendsto (fun n => chartUT (c' n) (T n)) atTop (𝓝 z_m) ∧
        (∀ m : ℕ, TendstoUniformlyOn (fun n => psiTilde prob (c' n) (g n)) (normProfile G_lim) atTop
          (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
        Tendsto (fun n => ∫ x : ℝ, ‖(Icc (-(chartAC D.r_1 (c' n) ^ 2)) (chartAC D.r_1 (c' n) ^ 2)).indicator
          (fun x : ℝ => psiTilde prob (c' n) (g n) (x : ℂ)) x - normProfile G_lim (x : ℂ)‖) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x in (-(chartAC D.r_1 (c' n) ^ 2))..(chartAC D.r_1 (c' n) ^ 2),
          (psiTilde prob (c' n) (g n) (x : ℂ)).re) atTop (𝓝 0))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      -cStar * z_m - ε ≤ (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ -cStar * z_m + ε) →
      Tendsto (fun n => (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) atTop (𝓝 (-cStar * z_m)) ∧
      Tendsto (fun n => uAiry (c' n) (T n)) atTop (𝓝 z_m) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiTildeS prob (c' n) (g n)) (normProfileS G_lim) atTop
        (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => deriv (psiTildeS prob (c' n) (g n)))
        (deriv (normProfileS G_lim)) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ s : ℝ,
        ‖(Icc (-(chartAC D.r_1 (c' n) ^ 2 / betaTip)) (chartAC D.r_1 (c' n) ^ 2 / betaTip)).indicator
          (fun s : ℝ => psiTildeS prob (c' n) (g n) (s : ℂ)) s - normProfileS G_lim (s : ℂ)‖)
        atTop (𝓝 0) ∧
      Tendsto (fun n => (prob.cardyNorm (c' n / 12) (g n))⁻¹ *
        ∫ t in Ioi (0 : ℝ), g n t * prob.cardyV (c' n / 12) t) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
        ∫ s in {s : ℝ | R < |s|},
          ‖(Icc (-(chartAC D.r_1 (c' n) ^ 2 / betaTip)) (chartAC D.r_1 (c' n) ^ 2 / betaTip)).indicator
            (fun s : ℝ => psiTildeS prob (c' n) (g n) (s : ℂ)) s‖ < ε)) :=
  blnorm_s_of_u_gen (slackDensityHyp_of_problem D)
    (vac := fun c' g => (prob.cardyNorm (c' / 12) g)⁻¹ *
      ∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t)
    (by
      obtain ⟨c₀_pt, _hc₀_pos, han_pt⟩ := psiTilde_analyticOnNhd prob
      exact ⟨c₀_pt, fun hc hf => han_pt hc hf.1⟩)
    z_m G_lim hExt hc' hη hη0 hsf hS
    (fun K hK0 hKev hRe => vac_integral_tendsto_zero_of_blnorm D hc' hη hη0 hsf ⟨K, hK0, hKev⟩ hRe)
    h_u_main

/-- **`bl:norm`, general `m₀`, `s`-variable form for fixed-weight problems.** -/
theorem hb_blnorm_s {prob : FixedWeightProblem} (D : UniformPropositionPData prob)
    (H : HermiteBiehlerData)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, IsSlackFeasible prob (c' n / 12) (T n) (η n) (g n))
    (hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop, (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ S_hi)
    (hnode : ∀ i : HbNodes H, ∃ ũ : ℕ → ℝ, Tendsto ũ atTop (𝓝 i.1) ∧
      ∀ᶠ n in atTop, 0 ≤ g n (virasoroDeltaChart (c' n) (ũ n))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      -cStar * H.tm - ε ≤ (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ -cStar * H.tm + ε) →
      Tendsto (fun n => (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) atTop (𝓝 (-cStar * H.tm)) ∧
      Tendsto (fun n => uAiry (c' n) (T n)) atTop (𝓝 H.tm) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiTildeS prob (c' n) (g n)) (normProfileS H.G) atTop
        (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => deriv (psiTildeS prob (c' n) (g n)))
        (deriv (normProfileS H.G)) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ s : ℝ,
        ‖(Icc (-(chartAC D.r_1 (c' n) ^ 2 / betaTip)) (chartAC D.r_1 (c' n) ^ 2 / betaTip)).indicator
          (fun s : ℝ => psiTildeS prob (c' n) (g n) (s : ℂ)) s - normProfileS H.G (s : ℂ)‖)
        atTop (𝓝 0) ∧
      Tendsto (fun n => (prob.cardyNorm (c' n / 12) (g n))⁻¹ *
        ∫ t in Ioi (0 : ℝ), g n t * prob.cardyV (c' n / 12) t) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
        ∫ s in {s : ℝ | R < |s|},
          ‖(Icc (-(chartAC D.r_1 (c' n) ^ 2 / betaTip)) (chartAC D.r_1 (c' n) ^ 2 / betaTip)).indicator
            (fun s : ℝ => psiTildeS prob (c' n) (g n) (s : ℂ)) s‖ < ε)) :=
  blnorm_s_of_u D H.tm H.G (hbExtremalProfile H) hc' hη hη0 hsf hS fun K hK0 hKev =>
    hb_blnorm D H hc' hη hη0 hsf ⟨K, hK0, hKev⟩ hnode

/-- **`bl:norm`, `m₀ = 1` (Airy), `s`-variable form for fixed-weight problems.** -/
theorem airy_blnorm_s {prob : FixedWeightProblem} (D : UniformPropositionPData prob)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, IsSlackFeasible prob (c' n / 12) (T n) (η n) (g n))
    (hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop, (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ S_hi) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      -cStar * airyZero 1 - ε ≤ (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ -cStar * airyZero 1 + ε) →
      Tendsto (fun n => (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) atTop (𝓝 Aopt) ∧
      Tendsto (fun n => uAiry (c' n) (T n)) atTop (𝓝 (airyZero 1)) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiTildeS prob (c' n) (g n))
        (normProfileS airyExtremal) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => deriv (psiTildeS prob (c' n) (g n)))
        (deriv (normProfileS airyExtremal)) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ s : ℝ,
        ‖(Icc (-(chartAC D.r_1 (c' n) ^ 2 / betaTip)) (chartAC D.r_1 (c' n) ^ 2 / betaTip)).indicator
          (fun s : ℝ => psiTildeS prob (c' n) (g n) (s : ℂ)) s - normProfileS airyExtremal (s : ℂ)‖)
        atTop (𝓝 0) ∧
      Tendsto (fun n => (prob.cardyNorm (c' n / 12) (g n))⁻¹ *
        ∫ t in Ioi (0 : ℝ), g n t * prob.cardyV (c' n / 12) t) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
        ∫ s in {s : ℝ | R < |s|},
          ‖(Icc (-(chartAC D.r_1 (c' n) ^ 2 / betaTip)) (chartAC D.r_1 (c' n) ^ 2 / betaTip)).indicator
            (fun s : ℝ => psiTildeS prob (c' n) (g n) (s : ℂ)) s‖ < ε)) := by
  have h := blnorm_s_of_u D (airyZero 1) airyExtremal airyExtremalProfile hc' hη hη0 hsf hS
    fun K hK0 hKev => airy_blnorm D hc' hη hη0 hsf ⟨K, hK0, hKev⟩
  have hAopt : -cStar * airyZero 1 = Aopt := by
    unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
  simpa [hAopt] using h

/-- **`bl:norm`, `m₀ = 2` (Clark), `s`-variable form for fixed-weight problems.** -/
theorem clark_blnorm_s {prob : FixedWeightProblem} (D : UniformPropositionPData prob) {α : ℝ}
    (hα : Real.sin α ≠ 0)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, IsSlackFeasible prob (c' n / 12) (T n) (η n) (g n))
    (hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop, (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ S_hi)
    (hnode : ∃ ũ : ℕ → ℝ, Tendsto ũ atTop (𝓝 (clarkNode α 1)) ∧
      ∀ᶠ n in atTop, 0 ≤ g n (virasoroDeltaChart (c' n) (ũ n))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      -cStar * clarkNode α 2 - ε ≤ (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ -cStar * clarkNode α 2 + ε) →
      Tendsto (fun n => (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) atTop
        (𝓝 (-cStar * clarkNode α 2)) ∧
      Tendsto (fun n => uAiry (c' n) (T n)) atTop (𝓝 (clarkNode α 2)) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiTildeS prob (c' n) (g n))
        (normProfileS (clarkExtremal α)) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => deriv (psiTildeS prob (c' n) (g n)))
        (deriv (normProfileS (clarkExtremal α))) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ s : ℝ,
        ‖(Icc (-(chartAC D.r_1 (c' n) ^ 2 / betaTip)) (chartAC D.r_1 (c' n) ^ 2 / betaTip)).indicator
          (fun s : ℝ => psiTildeS prob (c' n) (g n) (s : ℂ)) s - normProfileS (clarkExtremal α) (s : ℂ)‖)
        atTop (𝓝 0) ∧
      Tendsto (fun n => (prob.cardyNorm (c' n / 12) (g n))⁻¹ *
        ∫ t in Ioi (0 : ℝ), g n t * prob.cardyV (c' n / 12) t) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
        ∫ s in {s : ℝ | R < |s|},
          ‖(Icc (-(chartAC D.r_1 (c' n) ^ 2 / betaTip)) (chartAC D.r_1 (c' n) ^ 2 / betaTip)).indicator
            (fun s : ℝ => psiTildeS prob (c' n) (g n) (s : ℂ)) s‖ < ε)) :=
  blnorm_s_of_u D (clarkNode α 2) (clarkExtremal α) (clarkExtremalProfile hα) hc' hη hη0 hsf hS
    fun K hK0 hKev => clark_blnorm D hα hc' hη hη0 hsf ⟨K, hK0, hKev⟩ hnode

/-- info: 'FormalResearch.ModularBootstrap.Blowup.hb_blnorm_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_blnorm_s

/-- info: 'FormalResearch.ModularBootstrap.Blowup.airy_blnorm_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_blnorm_s

/-- info: 'FormalResearch.ModularBootstrap.Blowup.clark_blnorm_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clark_blnorm_s

end FormalResearch.ModularBootstrap.Blowup
