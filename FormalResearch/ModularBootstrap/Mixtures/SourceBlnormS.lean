module

public import FormalResearch.ModularBootstrap.Mixtures.SourceBlnorm
public import FormalResearch.ModularBootstrap.Blowup.NormLimitSAbstract

/-!
# `bl:norm` (Lemma BL-N), `s`-variable form, for common sources

Source: `CFT/modular_bootstrap/paper/blowup_limit.tex`, Lemma BL-N (`bl:norm`) (a), (b), with the paper's
variable `s` (`(T_j - ξ̄ c̃_j)/c̃_j^{1/3}`, `Φ_N(s) = (β/‖G_N‖₁) G_N(-β s)`), for a `CommonSource`
(`pmix:weight`(c) gives `(W1)`-`(W4)` for a rebased positive finite mixture).

* `vac_integral_tendsto_zero_src`: `M[g_n]⁻¹ ∫₀^∞ g_n V → 0` from `∫ Re Ψ_n → 0` (port of the fixed-weight
  lemma of `NormLimitSVariable`);
* `hb_blnorm_s_src`, `airy_blnorm_s_src`, `clark_blnorm_s_src`: (a) `liminf (T_j - ξ̄ c'_j)/c'_j^{1/3} ≥ -c_* z_m`;
  (b) under `limsup ≤ -c_* z_m`: `uAiry c'_j T_j → z_m`, `psiS (psiTildeSrc C.src) → normProfileS` and the
  derivatives locally uniformly, `L¹(ℝ)` convergence with no escaping tail mass, and
  `M[g_j]⁻¹ ∫₀^∞ g_j V → 0`.  Hypotheses as in `Mixtures/SourceBlnorm`, with `hS` ("`s(T_j)` bounded above")
  in the `s`-variable and the node data as `hnode`;
* `hb_blnorm_s_src_sites`, `clark_blnorm_s_src_sites`: the node-data bridge, `hnode` replaced by prescribed
  sites `s_{i,n}` with `u_{c'_n}(s_{i,n}) → t_i` and `g_n(s_{i,n}) ≥ 0`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap
open Crossing WeightAxioms ConcreteBootstrap PoissonJensen TipFront FixedWeightTip
open FormalResearch.ModularBootstrap.Blowup FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.Special FormalResearch.SignUncertainty

/-- The normalised vacuum integral of a source test tends to `0` once `∫ Re Ψ_n → 0` (slack `η_n → 0`). -/
lemma vac_integral_tendsto_zero_src (C : CommonSource) (Q : LemmaQSrcData C)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0)) (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c' n / 12) (T n) (η n) (g n))
    (hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, T n ≤ virasoroDeltaChart (c' n) (-K))
    (hre : Tendsto (fun n => ∫ x in (-(chartAC Q.r_1 (c' n) ^ 2))..(chartAC Q.r_1 (c' n) ^ 2),
      (psiTildeSrc C.src (c' n) (g n) (x : ℂ)).re) atTop (𝓝 0)) :
    Tendsto (fun n => (C.src.cardyNorm (c' n / 12) (g n))⁻¹ *
      ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c' n / 12) t) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hKev⟩ := hK
  obtain ⟨c_S, C₀, C_gap, κ_gap, ha0, h1, _hC₀, hC_gap, hκ_gap, key⟩ := densityHyp_of_slack_src C Q
  have hη4 : ∀ᶠ n in atTop, η n ≤ 1 / 4 := hη.eventually (eventually_le_nhds (by norm_num))
  have hc_ge := hc'.eventually (eventually_ge_atTop c_S)
  have hcA := ((tendsto_chartAC_sq Q.hr1_pos).comp hc').eventually (eventually_gt_atTop K)
  have hdl0 : Tendsto (fun n => C_gap * Real.exp (-κ_gap * c' n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => -κ_gap * c' n) atTop atBot :=
      hc'.const_mul_atTop_of_neg (by linarith)
    simpa only [mul_zero, Function.comp] using (Real.tendsto_exp_atBot.comp h1).const_mul C_gap
  have h_lo_ev : ∀ᶠ n in atTop,
      (∫ x in (-(chartAC Q.r_1 (c' n) ^ 2))..(chartAC Q.r_1 (c' n) ^ 2),
        (psiTildeSrc C.src (c' n) (g n) (x : ℂ)).re) - C_gap * Real.exp (-κ_gap * c' n) ≤
      (C.src.cardyNorm (c' n / 12) (g n))⁻¹ *
        ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c' n / 12) t := by
    filter_upwards [hc_ge, hη0, hη4, hsf, hKev, hcA] with n hcS_n hη0_n hη4_n hsf_n hK_n hKA_n
    have hc'_pos : 0 < c' n := zero_lt_one.trans_le (h1.trans hcS_n)
    have ha : C.a₀ ≤ c' n / 12 := by
      have := ha0.trans hcS_n
      linarith
    have hint := interior_of_le_neg Q.hr1_pos hc'_pos hK0 hKA_n hK_n
    obtain ⟨_, hdl, _, hT_lo, _⟩ := key hcS_n hη0_n hη4_n hsf_n hint
    have hA2_nn : 0 ≤ chartAC Q.r_1 (c' n) ^ 2 := sq_nonneg _
    have hA2_vir := chartAC_sq_le_virasoroAC_sq Q.hr1_pos hc'_pos.le
    have hre_eq := psiTildeSrc_re_integral_eq C.src hc'_pos hsf_n.1 (a := -(chartAC Q.r_1 (c' n) ^ 2))
      (b := chartAC Q.r_1 (c' n) ^ 2) (by linarith) hA2_vir (by linarith)
    set t_lo := virasoroDeltaChart (c' n) (chartAC Q.r_1 (c' n) ^ 2)
    set t_hi := virasoroDeltaChart (c' n) (-(chartAC Q.r_1 (c' n) ^ 2))
    have ht_lo_pos : 0 < t_lo := virasoroDeltaChart_pos hc'_pos
      (chart_real_abs_le_virasoro Q.hr1_pos hc'_pos (by rw [abs_of_nonneg hA2_nn]))
    have ht_lo_hi : t_lo ≤ t_hi := (hT_lo.trans hint).le
    have ht_hi_nn : 0 ≤ t_hi := ht_lo_pos.le.trans ht_lo_hi
    have hV_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ C.src.cardyV (c' n / 12) t := fun {t} ht =>
      ((C.at_ ha).nonneg_V ht)
    have hgv_int : IntegrableOn (fun t => g n t * C.src.cardyV (c' n / 12) t) (Ioi 0) :=
      hsf_n.1.int_cardy.norm.mono'
        (((hsf_n.1.cont.mul (C.src.continuous_cardyV (c' n / 12)).continuousOn).mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (Eventually.of_forall fun t => by simp [Real.norm_eq_abs])
    have hsplit1 : ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c' n / 12) t =
        (∫ t in (0 : ℝ)..t_hi, g n t * C.src.cardyV (c' n / 12) t) +
        ∫ t in Ioi t_hi, g n t * C.src.cardyV (c' n / 12) t := by
      rw [intervalIntegral.integral_of_le ht_hi_nn, ← setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hgv_int.mono_set Ioc_subset_Ioi_self)
        (hgv_int.mono_set (Ioi_subset_Ioi ht_hi_nn)), Ioc_union_Ioi_eq_Ioi ht_hi_nn]
    have hsplit2 : ∫ t in (0 : ℝ)..t_hi, g n t * C.src.cardyV (c' n / 12) t =
        (∫ t in (0 : ℝ)..t_lo, g n t * C.src.cardyV (c' n / 12) t) +
        ∫ t in t_lo..t_hi, g n t * C.src.cardyV (c' n / 12) t := by
      have hcont : ContinuousOn (fun t => g n t * C.src.cardyV (c' n / 12) t) (Ici 0) :=
        hsf_n.1.cont.mul (C.src.continuous_cardyV (c' n / 12)).continuousOn
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht_lo_pos.le)
        ((hcont.mono (fun t (ht : t ∈ Set.Icc (_ : ℝ) _) => ht_lo_pos.le.trans ht.1)).intervalIntegrable_of_Icc
          ht_lo_hi)).symm
    have htail_nn : 0 ≤ ∫ t in Ioi t_hi, g n t * C.src.cardyV (c' n / 12) t :=
      setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (hsf_n.2.2.2 t (hint.le.trans (mem_Ioi.mp ht).le)) (hV_nn (ht_hi_nn.trans (mem_Ioi.mp ht).le))
    have h_lobe_bd : -(C.src.cardyNorm (c' n / 12) (g n) * deltaLobeSrc C.src Q.r_1 (c' n) (g n)) ≤
        ∫ t in (0 : ℝ)..t_lo, g n t * C.src.cardyV (c' n / 12) t := by
      have hlobe_eq : ∫ t in (0 : ℝ)..t_lo, |g n t| * C.src.cardyV (c' n / 12) t =
          C.src.cardyNorm (c' n / 12) (g n) * deltaLobeSrc C.src Q.r_1 (c' n) (g n) := by
        rw [deltaLobeSrc, ← mul_assoc, mul_inv_cancel₀ hsf_n.2.1.ne', one_mul]
      have hcont1 : ContinuousOn (fun t => -(g n t * C.src.cardyV (c' n / 12) t)) (Icc 0 t_lo) :=
        ((hsf_n.1.cont.mul (C.src.continuous_cardyV (c' n / 12)).continuousOn).mono Icc_subset_Ici_self).neg
      have hcont2 : ContinuousOn (fun t => |g n t| * C.src.cardyV (c' n / 12) t) (Icc 0 t_lo) :=
        (hsf_n.1.cont.abs.mul (C.src.continuous_cardyV (c' n / 12)).continuousOn).mono Icc_subset_Ici_self
      have hi1 : IntervalIntegrable (fun t => -(g n t * C.src.cardyV (c' n / 12) t)) volume 0 t_lo :=
        hcont1.intervalIntegrable_of_Icc ht_lo_pos.le
      have hi2 : IntervalIntegrable (fun t => |g n t| * C.src.cardyV (c' n / 12) t) volume 0 t_lo :=
        hcont2.intervalIntegrable_of_Icc ht_lo_pos.le
      have hm := intervalIntegral.integral_mono_on ht_lo_pos.le hi1 hi2 fun t ht => by
        calc -(g n t * C.src.cardyV (c' n / 12) t) = (-g n t) * C.src.cardyV (c' n / 12) t := by ring
          _ ≤ |g n t| * C.src.cardyV (c' n / 12) t :=
              mul_le_mul_of_nonneg_right (neg_le_abs _) (hV_nn ht.1)
      rw [intervalIntegral.integral_neg, hlobe_eq] at hm
      linarith
    have htot_lo : (C.src.cardyNorm (c' n / 12) (g n))⁻¹ *
        (∫ t in t_lo..t_hi, g n t * C.src.cardyV (c' n / 12) t) - deltaLobeSrc C.src Q.r_1 (c' n) (g n) ≤
        (C.src.cardyNorm (c' n / 12) (g n))⁻¹ * ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c' n / 12) t := by
      have h_int_ineq : (∫ t in t_lo..t_hi, g n t * C.src.cardyV (c' n / 12) t) -
          C.src.cardyNorm (c' n / 12) (g n) * deltaLobeSrc C.src Q.r_1 (c' n) (g n) ≤
          ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c' n / 12) t := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left h_int_ineq (inv_nonneg.mpr hsf_n.2.1.le)
      have h_id : (C.src.cardyNorm (c' n / 12) (g n))⁻¹ *
          ((∫ t in t_lo..t_hi, g n t * C.src.cardyV (c' n / 12) t) -
            C.src.cardyNorm (c' n / 12) (g n) * deltaLobeSrc C.src Q.r_1 (c' n) (g n)) =
          (C.src.cardyNorm (c' n / 12) (g n))⁻¹ * (∫ t in t_lo..t_hi, g n t * C.src.cardyV (c' n / 12) t) -
            deltaLobeSrc C.src Q.r_1 (c' n) (g n) := by
        field_simp [hsf_n.2.1.ne']
      linarith
    rw [← hre_eq] at htot_lo
    linarith
  have h_hi_ev : ∀ᶠ n in atTop,
      (C.src.cardyNorm (c' n / 12) (g n))⁻¹ *
        ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c' n / 12) t ≤ η n := by
    filter_upwards [hsf] with n hsf_n
    have hmul := mul_le_mul_of_nonneg_left hsf_n.2.2.1 (inv_nonneg.mpr hsf_n.2.1.le)
    have hid : (C.src.cardyNorm (c' n / 12) (g n))⁻¹ * (η n * C.src.cardyNorm (c' n / 12) (g n)) = η n := by
      field_simp [hsf_n.2.1.ne']
    rwa [hid] at hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hre.sub hdl0) hη h_lo_ev h_hi_ev

/-- **`bl:norm`, general `m₀`, `s`-variable form, for a common source.** -/
theorem hb_blnorm_s_src (C : CommonSource) (Q : LemmaQSrcData C) (H : HermiteBiehlerData)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c' n / 12) (T n) (η n) (g n))
    (hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop, (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ S_hi)
    (hnode : ∀ i : HbNodes H, ∃ ũ : ℕ → ℝ, Tendsto ũ atTop (𝓝 i.1) ∧
      ∀ᶠ n in atTop, 0 ≤ g n (virasoroDeltaChart (c' n) (ũ n))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      -cStar * H.tm - ε ≤ (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ -cStar * H.tm + ε) →
      Tendsto (fun n => (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) atTop
        (𝓝 (-cStar * H.tm)) ∧
      Tendsto (fun n => uAiry (c' n) (T n)) atTop (𝓝 H.tm) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiS (psiTildeSrc C.src) (c' n) (g n))
        (normProfileS H.G) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => deriv (psiS (psiTildeSrc C.src) (c' n) (g n)))
        (deriv (normProfileS H.G)) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ s : ℝ,
        ‖(Icc (-(chartAC Q.r_1 (c' n) ^ 2 / betaTip)) (chartAC Q.r_1 (c' n) ^ 2 / betaTip)).indicator
          (fun s : ℝ => psiS (psiTildeSrc C.src) (c' n) (g n) (s : ℂ)) s - normProfileS H.G (s : ℂ)‖)
        atTop (𝓝 0) ∧
      Tendsto (fun n => (C.src.cardyNorm (c' n / 12) (g n))⁻¹ *
        ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c' n / 12) t) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
        ∫ s in {s : ℝ | R < |s|},
          ‖(Icc (-(chartAC Q.r_1 (c' n) ^ 2 / betaTip)) (chartAC Q.r_1 (c' n) ^ 2 / betaTip)).indicator
            (fun s : ℝ => psiS (psiTildeSrc C.src) (c' n) (g n) (s : ℂ)) s‖ < ε)) :=
  blnorm_s_of_u_gen (slackDensityHyp_src C Q)
    (vac := fun c' g => (C.src.cardyNorm (c' / 12) g)⁻¹ *
      ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t)
    (by
      obtain ⟨c₀_pt, _, _, han_pt⟩ := psiTildeSrc_analyticOnNhd C
      exact ⟨c₀_pt, fun hc hf => han_pt hc hf.1⟩)
    H.tm H.G (hbExtremalProfile H) hc' hη hη0 hsf hS
    (fun K hK0 hKev hRe => vac_integral_tendsto_zero_src C Q hc' hη hη0 hsf ⟨K, hK0, hKev⟩ hRe)
    fun K hK0 hKev => hb_blnorm_src C Q H hc' hη hη0 hsf ⟨K, hK0, hKev⟩ hnode

/-- **`bl:norm` (a), (b) in the paper's `s`-variable for a common source and a strict Hermite–Biehler datum,
node data from prescribed sites** (`u_{c'_n}(s_{i,n}) → t_i`, `g_n(s_{i,n}) ≥ 0`). -/
theorem hb_blnorm_s_src_sites (C : CommonSource) (Q : LemmaQSrcData C) (H : HermiteBiehlerData)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c' n / 12) (T n) (η n) (g n))
    (hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop, (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ S_hi)
    {s : HbNodes H → ℕ → ℝ}
    (hs : ∀ i : HbNodes H, Tendsto (fun n => uAiry (c' n) (s i n)) atTop (𝓝 i.1))
    (hg : ∀ i : HbNodes H, ∀ᶠ n in atTop, 0 ≤ g n (s i n)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      -cStar * H.tm - ε ≤ (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ -cStar * H.tm + ε) →
      Tendsto (fun n => (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) atTop
        (𝓝 (-cStar * H.tm)) ∧
      Tendsto (fun n => uAiry (c' n) (T n)) atTop (𝓝 H.tm) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiS (psiTildeSrc C.src) (c' n) (g n))
        (normProfileS H.G) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => deriv (psiS (psiTildeSrc C.src) (c' n) (g n)))
        (deriv (normProfileS H.G)) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ s : ℝ,
        ‖(Icc (-(chartAC Q.r_1 (c' n) ^ 2 / betaTip)) (chartAC Q.r_1 (c' n) ^ 2 / betaTip)).indicator
          (fun s : ℝ => psiS (psiTildeSrc C.src) (c' n) (g n) (s : ℂ)) s - normProfileS H.G (s : ℂ)‖)
        atTop (𝓝 0) ∧
      Tendsto (fun n => (C.src.cardyNorm (c' n / 12) (g n))⁻¹ *
        ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c' n / 12) t) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
        ∫ s in {s : ℝ | R < |s|},
          ‖(Icc (-(chartAC Q.r_1 (c' n) ^ 2 / betaTip)) (chartAC Q.r_1 (c' n) ^ 2 / betaTip)).indicator
            (fun s : ℝ => psiS (psiTildeSrc C.src) (c' n) (g n) (s : ℂ)) s‖ < ε)) :=
  hb_blnorm_s_src C Q H hc' hη hη0 hsf hS (FixedWeight.exists_nodes_of_sites H hc' hs hg)

/-- **`bl:norm`, `m₀ = 1` (Airy), `s`-variable form, for a common source.** -/
theorem airy_blnorm_s_src (C : CommonSource) (Q : LemmaQSrcData C)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c' n / 12) (T n) (η n) (g n))
    (hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop, (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ S_hi) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      -cStar * (airyZero 1) - ε ≤ (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ -cStar * (airyZero 1) + ε) →
      Tendsto (fun n => (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) atTop
        (𝓝 Aopt) ∧
      Tendsto (fun n => uAiry (c' n) (T n)) atTop (𝓝 (airyZero 1)) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiS (psiTildeSrc C.src) (c' n) (g n))
        (normProfileS airyExtremal) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => deriv (psiS (psiTildeSrc C.src) (c' n) (g n)))
        (deriv (normProfileS airyExtremal)) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ s : ℝ,
        ‖(Icc (-(chartAC Q.r_1 (c' n) ^ 2 / betaTip)) (chartAC Q.r_1 (c' n) ^ 2 / betaTip)).indicator
          (fun s : ℝ => psiS (psiTildeSrc C.src) (c' n) (g n) (s : ℂ)) s - normProfileS airyExtremal (s : ℂ)‖)
        atTop (𝓝 0) ∧
      Tendsto (fun n => (C.src.cardyNorm (c' n / 12) (g n))⁻¹ *
        ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c' n / 12) t) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
        ∫ s in {s : ℝ | R < |s|},
          ‖(Icc (-(chartAC Q.r_1 (c' n) ^ 2 / betaTip)) (chartAC Q.r_1 (c' n) ^ 2 / betaTip)).indicator
            (fun s : ℝ => psiS (psiTildeSrc C.src) (c' n) (g n) (s : ℂ)) s‖ < ε)) := by
  have h := blnorm_s_of_u_gen (slackDensityHyp_src C Q)
    (vac := fun c' g => (C.src.cardyNorm (c' / 12) g)⁻¹ *
      ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t)
    (by
      obtain ⟨c₀_pt, _, _, han_pt⟩ := psiTildeSrc_analyticOnNhd C
      exact ⟨c₀_pt, fun hc hf => han_pt hc hf.1⟩)
    (airyZero 1) airyExtremal airyExtremalProfile hc' hη hη0 hsf hS
    (fun K hK0 hKev hRe => vac_integral_tendsto_zero_src C Q hc' hη hη0 hsf ⟨K, hK0, hKev⟩ hRe)
    fun K hK0 hKev => airy_blnorm_src C Q hc' hη hη0 hsf ⟨K, hK0, hKev⟩
  have hAopt : -cStar * airyZero 1 = Aopt := by
    unfold Aopt; rw [abs_of_neg (airyZero_neg 1)]; ring
  simpa [hAopt] using h

/-- **`bl:norm`, `m₀ = 2` (Clark), `s`-variable form, for a common source** (prescribed node as `hnode`). -/
theorem clark_blnorm_s_src (C : CommonSource) (Q : LemmaQSrcData C) {α : ℝ}
    (hα : Real.sin α ≠ 0)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c' n / 12) (T n) (η n) (g n))
    (hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop, (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ S_hi)
    (hnode : ∃ ũ : ℕ → ℝ, Tendsto ũ atTop (𝓝 (clarkNode α 1)) ∧
      ∀ᶠ n in atTop, 0 ≤ g n (virasoroDeltaChart (c' n) (ũ n))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      -cStar * (clarkNode α 2) - ε ≤ (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ -cStar * (clarkNode α 2) + ε) →
      Tendsto (fun n => (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) atTop
        (𝓝 (-cStar * clarkNode α 2)) ∧
      Tendsto (fun n => uAiry (c' n) (T n)) atTop (𝓝 (clarkNode α 2)) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiS (psiTildeSrc C.src) (c' n) (g n))
        (normProfileS (clarkExtremal α)) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => deriv (psiS (psiTildeSrc C.src) (c' n) (g n)))
        (deriv (normProfileS (clarkExtremal α))) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ s : ℝ,
        ‖(Icc (-(chartAC Q.r_1 (c' n) ^ 2 / betaTip)) (chartAC Q.r_1 (c' n) ^ 2 / betaTip)).indicator
          (fun s : ℝ => psiS (psiTildeSrc C.src) (c' n) (g n) (s : ℂ)) s - normProfileS (clarkExtremal α) (s : ℂ)‖)
        atTop (𝓝 0) ∧
      Tendsto (fun n => (C.src.cardyNorm (c' n / 12) (g n))⁻¹ *
        ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c' n / 12) t) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
        ∫ s in {s : ℝ | R < |s|},
          ‖(Icc (-(chartAC Q.r_1 (c' n) ^ 2 / betaTip)) (chartAC Q.r_1 (c' n) ^ 2 / betaTip)).indicator
            (fun s : ℝ => psiS (psiTildeSrc C.src) (c' n) (g n) (s : ℂ)) s‖ < ε)) :=
  blnorm_s_of_u_gen (slackDensityHyp_src C Q)
    (vac := fun c' g => (C.src.cardyNorm (c' / 12) g)⁻¹ *
      ∫ t in Ioi (0 : ℝ), g t * C.src.cardyV (c' / 12) t)
    (by
      obtain ⟨c₀_pt, _, _, han_pt⟩ := psiTildeSrc_analyticOnNhd C
      exact ⟨c₀_pt, fun hc hf => han_pt hc hf.1⟩)
    (clarkNode α 2) (clarkExtremal α) (clarkExtremalProfile hα) hc' hη hη0 hsf hS
    (fun K hK0 hKev hRe => vac_integral_tendsto_zero_src C Q hc' hη hη0 hsf ⟨K, hK0, hKev⟩ hRe)
    fun K hK0 hKev => clark_blnorm_src C Q hα hc' hη hη0 hsf ⟨K, hK0, hKev⟩ hnode

/-- **`s`-variable Clark form with the prescribed node from one site**: `u_{c'_n}(s_n) → z₁(α)`,
`g_n(s_n) ≥ 0`. -/
theorem clark_blnorm_s_src_sites (C : CommonSource) (Q : LemmaQSrcData C) {α : ℝ}
    (hα : Real.sin α ≠ 0)
    {c' T η : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hc' : Tendsto c' atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ n in atTop, 0 ≤ η n)
    (hsf : ∀ᶠ n in atTop, C.src.IsSlackFeasible (c' n / 12) (T n) (η n) (g n))
    (hS : ∃ S_hi : ℝ, ∀ᶠ n in atTop, (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ S_hi)
    {s : ℕ → ℝ}
    (hs : Tendsto (fun n => uAiry (c' n) (s n)) atTop (𝓝 (clarkNode α 1)))
    (hg : ∀ᶠ n in atTop, 0 ≤ g n (s n)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      -cStar * (clarkNode α 2) - ε ≤ (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3) ≤ -cStar * (clarkNode α 2) + ε) →
      Tendsto (fun n => (T n - xiBar * c' n) / (c' n) ^ ((1 : ℝ) / 3)) atTop
        (𝓝 (-cStar * clarkNode α 2)) ∧
      Tendsto (fun n => uAiry (c' n) (T n)) atTop (𝓝 (clarkNode α 2)) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => psiS (psiTildeSrc C.src) (c' n) (g n))
        (normProfileS (clarkExtremal α)) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun n => deriv (psiS (psiTildeSrc C.src) (c' n) (g n)))
        (deriv (normProfileS (clarkExtremal α))) atTop (closedBall (0 : ℂ) ((m : ℝ) + 1))) ∧
      Tendsto (fun n => ∫ s : ℝ,
        ‖(Icc (-(chartAC Q.r_1 (c' n) ^ 2 / betaTip)) (chartAC Q.r_1 (c' n) ^ 2 / betaTip)).indicator
          (fun s : ℝ => psiS (psiTildeSrc C.src) (c' n) (g n) (s : ℂ)) s - normProfileS (clarkExtremal α) (s : ℂ)‖)
        atTop (𝓝 0) ∧
      Tendsto (fun n => (C.src.cardyNorm (c' n / 12) (g n))⁻¹ *
        ∫ t in Ioi (0 : ℝ), g n t * C.src.cardyV (c' n / 12) t) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
        ∫ s in {s : ℝ | R < |s|},
          ‖(Icc (-(chartAC Q.r_1 (c' n) ^ 2 / betaTip)) (chartAC Q.r_1 (c' n) ^ 2 / betaTip)).indicator
            (fun s : ℝ => psiS (psiTildeSrc C.src) (c' n) (g n) (s : ℂ)) s‖ < ε)) :=
  clark_blnorm_s_src C Q hα hc' hη hη0 hsf hS (FixedWeight.exists_node_of_site hc' hs hg)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.hb_blnorm_s_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_blnorm_s_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.hb_blnorm_s_src_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hb_blnorm_s_src_sites

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.airy_blnorm_s_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_blnorm_s_src

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.clark_blnorm_s_src_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clark_blnorm_s_src_sites

end FormalResearch.ModularBootstrap.Mixtures
