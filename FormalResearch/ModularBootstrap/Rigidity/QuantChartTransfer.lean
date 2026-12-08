module

public import FormalResearch.ModularBootstrap.Rigidity.QuantChartSetup

/-!
# Quantitative Chart Transfer: Exact Tip Blow-up `bl:norm`(b) (`m₀ = 1`, `N = Ai`)

Source: `CFT/modular_bootstrap/paper/blowup_limit.tex`, Lemma BL-N (`bl:norm`(b))
at `m₀ = 1`, `N = Ai`.

Proves `airy_blnorm_s_quant`: quantitative `bl:norm`(b) at `m₀ = 1`, `N = Ai` for the exact
linear-`b` tip blow-up `tipRescaleW prob c' g` (extended by `0` below `tipSMin c'`) against
`phiStar`, with error parameter
`quantBlnormEps c' T η := c' ^ (-1/3) * log c' + |uAiry c' T - airyZero 1| + η`:
1. Global `L¹(ℝ)` rate (`blowup_limit.tex`) via the `R_c = c'^{1/6}` truncation,
   exact change of variables `u = (uOfTip c' s).re`, `phiStar` model tail `O(R_c^{-1/2})`, and
   unit-norm conservation `∫_{Ioi (tipSMin c')} ‖tipRescaleW‖ = 1`, together with the normalised
   vacuum integral rate `|M[g]⁻¹ ∫₀^∞ g V| = O(E_c^{1/6})` (constants depending only on `(prob, D)`).
2. Compact `C¹` and all-order `iteratedDeriv k` rates (`blowup_limit.tex`) on every
   disc `closedBall 0 R` (`0 < R`) via `uOfTip_spec_and_holo_id` and Cauchy's sphere estimate
   (constants depending only on `(prob, D, R)`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.ModularBootstrap
open FormalResearch.Special
open FormalResearch.ModularBootstrap.Blowup
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.TipFront
open FormalResearch.ModularBootstrap.PoissonJensen
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Upper.Rigidity

/-- **Quantitative Lemma BL-N (`bl:norm`(b), `blowup_limit.tex`) at `m₀ = 1`,
`N = Ai`, for the exact linear-`b` tip blow-up `tipRescaleW prob c' g` against `phiStar`.**

For any fixed-weight problem `prob` with uniform Proposition P data `D`:
1. **Global `L¹(ℝ)` and normalised vacuum integral rates (`blowup_limit.tex`,
   202–215)**: there exist `(c₀, ε₀, C_glob)` depending **only on `(prob, D)`** such that for all
   `c' ≥ c₀`, `η ≥ 0`, `IsSlackFeasible prob (c' / 12) T η g`, and
   `E_c := quantBlnormEps c' T η ≤ ε₀`:
   * `∫ s : ℝ, ‖1_{(tipSMin c', ∞)}(s) tipRescaleW prob c' g s - phiStar s‖ ≤ C_glob * E_c^{1/6}`,
   * `|M[g]⁻¹ ∫₀^∞ g V| ≤ C_glob * E_c^{1/6}`.
2. **Compact `C¹` and all-order derivative rates (`blowup_limit.tex`)**: for every
   `R > 0`, there exist `(c_R, ε_R, C_R)` depending **only on `(prob, D, R)`** such that for all
   `c' ≥ c_R`, `η ≥ 0`, `IsSlackFeasible prob (c' / 12) T η g`, `E_c ≤ ε_R`, and
   `z ∈ closedBall 0 R`:
   * `‖tipRescaleW prob c' g z - phiStar z‖ ≤ C_R * E_c^{1/6}`,
   * `‖deriv (tipRescaleW prob c' g) z - deriv phiStar z‖ ≤ C_R * E_c^{1/6}`,
   * `∀ k : ℕ, ‖iteratedDeriv k (tipRescaleW prob c' g - phiStar) z‖ ≤ k! * C_R * E_c^{1/6}`. -/
theorem airy_blnorm_s_quant {prob : FixedWeightProblem} (D : UniformPropositionPData prob) :
    (∃ (c₀ ε₀ C_glob : ℝ),
      max (Real.exp 1) D.c₀ ≤ c₀ ∧ 0 < ε₀ ∧ 0 < C_glob ∧
      ∀ {c' T η : ℝ} {g : ℝ → ℝ},
        c₀ ≤ c' → 0 ≤ η →
        IsSlackFeasible prob (c' / 12) T η g →
        quantBlnormEps c' T η ≤ ε₀ →
        (∫ s : ℝ,
          ‖(Ioi (tipSMin c')).indicator (fun t : ℝ => tipRescaleW prob c' g (t : ℂ)) s -
            phiStar (s : ℂ)‖) ≤
          C_glob * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) ∧
        |(prob.cardyNorm (c' / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t| ≤
          C_glob * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ)) ∧
    (∀ {R : ℝ}, 0 < R →
      ∃ (c_R ε_R C_R : ℝ),
        max (Real.exp 1) D.c₀ ≤ c_R ∧ 0 < ε_R ∧ 0 < C_R ∧
        ∀ {c' T η : ℝ} {g : ℝ → ℝ},
          c_R ≤ c' → 0 ≤ η →
          IsSlackFeasible prob (c' / 12) T η g →
          quantBlnormEps c' T η ≤ ε_R →
          ∀ z ∈ closedBall (0 : ℂ) R,
            ‖tipRescaleW prob c' g z - phiStar z‖ ≤
              C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) ∧
            ‖deriv (tipRescaleW prob c' g) z - deriv phiStar z‖ ≤
              C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) ∧
            ∀ k : ℕ, ‖iteratedDeriv k (fun w => tipRescaleW prob c' g w - phiStar w) z‖ ≤
              (k.factorial : ℝ) * C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ)) := by
  obtain ⟨c_setup, C₀, C_E, C_vac, hc_setup, hC₀, hCE_pos, hCvac_pos, hsetup⟩ :=
    blnorm_slack_chart_setup D
  obtain ⟨ε_u, _, C_L1_u, hε_u_pos, _, hCL1_u_pos, h_l1_u, h_sup_u⟩ :=
    airy_densityHyp_rates hC₀
  obtain ⟨c₀_H, _, hholo_tip⟩ := tipRescaleW_holo_exists prob
  obtain ⟨H₀, H₁, hH₀_pos, hH₁_pos, hG_c1⟩ := airyProfile_global_c1_bounds
  obtain ⟨K_φ, hK_φ_pos, hφ_tail⟩ := phiStar_tail_rpow_le
  obtain ⟨hr_φ_pos, _, hM_φ_pos, _⟩ := quantLanger_spec
  have hb_pos : 0 < betaTip := betaTip_pos
  have hξ_pos : 0 < xiStar := xiStar_pos
  set b_V : ℝ := chartBV D.r_1
  have hbV_pos : 0 < b_V := chartBV_pos D.hr1_pos
  refine ⟨?_, ?_⟩
  · -- Part 1: Global `L¹(ℝ)` rate via `R_c = c'^{1/6}` truncation and unit-norm conservation
    set c_tr1 : ℝ := (max (1 / quantLangerR) (max (2 * quantLangerM / betaTip)
      (max ((1 + 1) / xiStar) ((betaTip + quantLangerM) / (2 * b_V ^ 2))))) ^ (2 : ℝ)
    set c_tr2 : ℝ := (betaTip⁻¹) ^ (6 : ℝ)
    set c₀ : ℝ := max (max c_setup c₀_H) (max c_tr1 c_tr2)
    have hc₀_ge : max (Real.exp 1) D.c₀ ≤ c₀ :=
      hc_setup.trans ((le_max_left _ _).trans (le_max_left _ _))
    set ε₀ : ℝ := min (1 / 4) (ε_u / C_E)
    have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos hε_u_pos hCE_pos)
    set C_in : ℝ := C_L1_u * C_E ^ (1 / 6 : ℝ) + 2 * quantLangerM * H₀ +
      2 * betaTip * H₁ * quantLangerM
    set C_glob : ℝ := max (2 * C_in + 2 * K_φ) (C_L1_u * C_E ^ (1 / 6 : ℝ) + C_vac)
    have hCglob_pos : 0 < C_glob :=
      lt_of_lt_of_le (by dsimp [C_in]; positivity) (le_max_left _ _)
    refine ⟨c₀, ε₀, C_glob, hc₀_ge, hε₀_pos, hCglob_pos, ?_⟩
    intro c' T η g hc' hη0 hsf hEb_le
    have hc'_setup : c_setup ≤ c' := ((le_max_left _ _).trans (le_max_left _ _)).trans hc'
    have hc'_H : c₀_H ≤ c' := ((le_max_right _ _).trans (le_max_left _ _)).trans hc'
    have hc'_tr1 : c_tr1 ≤ c' := ((le_max_left _ _).trans (le_max_right _ _)).trans hc'
    have hc'_tr2 : c_tr2 ≤ c' := ((le_max_right _ _).trans (le_max_right _ _)).trans hc'
    have hc'_c₀ : D.c₀ ≤ c' := ((le_max_right _ _).trans hc₀_ge).trans hc'
    have hEb_q : quantBlnormEps c' T η ≤ 1 / 4 := hEb_le.trans (min_le_left _ _)
    have hEb_u : quantBlnormEps c' T η ≤ ε_u / C_E := hEb_le.trans (min_le_right _ _)
    obtain ⟨_, hEb_pos, hc18_le, hA2, hς0, hd0, hηtr0, ha1_d, hDH, hEa_pos, hEa_le_CE, hvac_bd⟩ :=
      hsetup hc'_setup hη0 hsf hEb_q
    have hc'_ge1 : 1 ≤ c' := by
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
      exact hexp1.trans (((le_max_left _ _).trans hc₀_ge).trans hc')
    have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one hc'_ge1
    have hEa_le_εu : quantAiryEps (chartAC D.r_1 c') (generalSigma D.p_e c')
        (max 0 (airyZero 1 - chartUT c' T)) (deltaLobe prob D.r_1 c' g + η) ≤ ε_u :=
      hEa_le_CE.trans ((mul_le_mul_of_nonneg_left hEb_u hCE_pos.le).trans_eq
        (mul_div_cancel₀ _ hCE_pos.ne'))
    obtain ⟨_, hl1_u_bd, hre_u_bd⟩ :=
      h_l1_u hA2 hς0 hd0 hηtr0 hDH ha1_d hEa_pos hEa_le_εu
    have hEa_sixth :
        (quantAiryEps (chartAC D.r_1 c') (generalSigma D.p_e c')
          (max 0 (airyZero 1 - chartUT c' T)) (deltaLobe prob D.r_1 c' g + η)) ^ (1 / 6 : ℝ) ≤
          C_E ^ (1 / 6 : ℝ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      calc _ ≤ (C_E * quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hEa_pos.le hEa_le_CE (by norm_num)
        _ = C_E ^ (1 / 6 : ℝ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
            Real.mul_rpow hCE_pos.le hEb_pos.le
    have hvac_rate : |(prob.cardyNorm (c' / 12) g)⁻¹ *
        ∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t| ≤
        C_glob * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      have hEb_le1 : quantBlnormEps c' T η ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        calc quantBlnormEps c' T η = (quantBlnormEps c' T η) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hEb_pos (hEb_q.trans (by norm_num)) (by norm_num)
      have hm1 := hre_u_bd.trans (mul_le_mul_of_nonneg_left hEa_sixth hCL1_u_pos.le)
      have hm2 := mul_le_mul_of_nonneg_left hEb_le1 hCvac_pos.le
      have hsum : |∫ x in (-(chartAC D.r_1 c' ^ 2))..(chartAC D.r_1 c' ^ 2),
          (psiTilde prob c' g (x : ℂ)).re| + C_vac * quantBlnormEps c' T η ≤
          (C_L1_u * C_E ^ (1 / 6 : ℝ) + C_vac) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        linarith only [hm1, hm2]
      exact (hvac_bd.trans hsum).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hEb_pos.le _))
    -- Truncation window `[-R_c, R_c]` with `R_c = c'^{1/6}` (`blowup_limit.tex`)
    set R_c : ℝ := c' ^ (1 / 6 : ℝ)
    have hRc_pos : 0 < R_c := Real.rpow_pos_of_pos hc'_pos _
    have hc_half_ge :
        max (1 / quantLangerR) (max (2 * quantLangerM / betaTip)
          (max ((1 + 1) / xiStar) ((betaTip + quantLangerM) / (2 * b_V ^ 2)))) ≤
        c' ^ (1 / 2 : ℝ) := by
      calc _ = c_tr1 ^ (1 / 2 : ℝ) := by
              dsimp [c_tr1]; rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ c' ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hc'_tr1 (by norm_num)
    have hc_mhalf_mul : c' ^ (1 / 2 : ℝ) * c' ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hc'_pos]; norm_num
    have hε_Rc : tipEps c' * R_c = c' ^ (-(1 / 2 : ℝ)) := by
      dsimp [R_c]; unfold tipEps; rw [← Real.rpow_add hc'_pos]; norm_num
    have hc_mhalf_le_R : c' ^ (-(1 / 2 : ℝ)) ≤ quantLangerR := by
      have h1 : 1 / quantLangerR ≤ c' ^ (1 / 2 : ℝ) := (le_max_left _ _).trans hc_half_ge
      have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hc'_pos.le (-(1 / 2 : ℝ)))
      rw [hc_mhalf_mul] at hm
      have hm2 := mul_le_mul_of_nonneg_left hm hr_φ_pos.le
      have hid : quantLangerR * (1 / quantLangerR * c' ^ (-(1 / 2 : ℝ))) = c' ^ (-(1 / 2 : ℝ)) := by
        field_simp [hr_φ_pos.ne']
      rwa [hid, mul_one] at hm2
    have hc_mhalf_le_b : quantLangerM * c' ^ (-(1 / 2 : ℝ)) ≤ betaTip / 2 := by
      have h1 : 2 * quantLangerM / betaTip ≤ c' ^ (1 / 2 : ℝ) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hc_half_ge
      have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hc'_pos.le (-(1 / 2 : ℝ)))
      rw [hc_mhalf_mul] at hm
      have hm2 := mul_le_mul_of_nonneg_left hm (half_pos hb_pos).le
      have hid : (betaTip / 2) * ((2 * quantLangerM / betaTip) * c' ^ (-(1 / 2 : ℝ))) =
          quantLangerM * c' ^ (-(1 / 2 : ℝ)) := by field_simp [hb_pos.ne']
      rwa [hid, mul_one] at hm2
    have hSMin_lt : tipSMin c' < -R_c := by
      rw [tipSMin_eq_neg_div_tipEps hc'_pos, neg_div]
      have h1 : (1 + 1) / xiStar ≤ c' ^ (1 / 2 : ℝ) :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc_half_ge
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hξ_pos.le) hRc_pos.le
      have hid1 : xiStar * ((1 + 1) / xiStar) * R_c = 2 * R_c := by field_simp [hξ_pos.ne']; ring
      have hid2 : xiStar * c' ^ (1 / 2 : ℝ) * R_c = xiStar / tipEps c' := by
        dsimp [R_c]; unfold tipEps
        rw [Real.rpow_neg hc'_pos.le, div_inv_eq_mul, mul_assoc, ← Real.rpow_add hc'_pos]
        norm_num
      rw [hid1, hid2] at hm
      linarith only [hm, hRc_pos]
    let uR : ℝ → ℝ := fun s => (uOfTip c' (s : ℂ)).re
    let duR : ℝ → ℝ := fun s => (deriv (uOfTip c') (s : ℂ)).re
    have hs_in_R : ∀ {s : ℝ}, s ∈ Icc (-R_c) R_c → tipEps c' * |s| ≤ quantLangerR :=
      fun {s} hs => by
        have habs : |s| ≤ R_c := abs_le.mpr hs
        calc tipEps c' * |s| ≤ tipEps c' * R_c :=
              mul_le_mul_of_nonneg_left habs (tipEps_pos hc'_pos).le
          _ = c' ^ (-(1 / 2 : ℝ)) := hε_Rc
          _ ≤ quantLangerR := hc_mhalf_le_R
    have huR_A2 : ∀ {s : ℝ}, s ∈ Icc (-R_c) R_c →
        uR s ∈ Icc (-(chartAC D.r_1 c' ^ 2)) (chartAC D.r_1 c' ^ 2) := fun {s} hs => by
      obtain ⟨_, _, _, _, _, hu_tay, _⟩ := uOfTip_real_spec hc'_pos (hs_in_R hs)
      have habs : |s| ≤ R_c := abs_le.mpr hs
      have hsq : s ^ 2 ≤ R_c ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hε_R2 : tipEps c' * R_c ^ 2 ≤ R_c := by
        have h1 : tipEps c' * R_c ^ 2 = c' ^ (-(1 / 3 : ℝ)) := by
          dsimp [R_c]; unfold tipEps
          rw [← Real.rpow_natCast (c' ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hc'_pos.le,
            ← Real.rpow_add hc'_pos]; norm_num
        rw [h1]; dsimp [R_c]
        exact Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)
      have hu_abs : |uR s| ≤ (betaTip + quantLangerM) * R_c := by
        have htri : |uR s| ≤ |uR s + betaTip * s| + |betaTip * s| := by
          simpa only [add_sub_cancel_right] using abs_sub (uR s + betaTip * s) (betaTip * s)
        have h1 : |uR s + betaTip * s| ≤ quantLangerM * R_c := by
          calc |uR s + betaTip * s| ≤ quantLangerM * tipEps c' * s ^ 2 := hu_tay
            _ ≤ quantLangerM * tipEps c' * R_c ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (mul_nonneg hM_φ_pos.le (tipEps_pos hc'_pos).le)
            _ = quantLangerM * (tipEps c' * R_c ^ 2) := by ring
            _ ≤ quantLangerM * R_c := mul_le_mul_of_nonneg_left hε_R2 hM_φ_pos.le
        have h2 : |betaTip * s| ≤ betaTip * R_c := by
          rw [abs_mul, abs_of_pos hb_pos]; exact mul_le_mul_of_nonneg_left habs hb_pos.le
        linarith only [htri, h1, h2]
      have hRc_A2 : (betaTip + quantLangerM) * R_c ≤ chartAC D.r_1 c' ^ 2 := by
        have h1 : (betaTip + quantLangerM) / (2 * b_V ^ 2) ≤ c' ^ (1 / 2 : ℝ) :=
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hc_half_ge
        have h2bV_pos : 0 < 2 * b_V ^ 2 := by positivity
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2bV_pos.le) hRc_pos.le
        have hid1 : 2 * b_V ^ 2 * ((betaTip + quantLangerM) / (2 * b_V ^ 2)) * R_c =
            (betaTip + quantLangerM) * R_c := by field_simp [h2bV_pos.ne']
        have hid2 : 2 * b_V ^ 2 * c' ^ (1 / 2 : ℝ) * R_c = chartAC D.r_1 c' ^ 2 := by
          dsimp [R_c, b_V]; rw [chartAC_sq D.r_1 c' hc'_pos.le, mul_assoc, ← Real.rpow_add hc'_pos]
          norm_num
        rwa [hid1, hid2] at hm
      exact abs_le.mp (hu_abs.trans hRc_A2)
    have hduR_neg : ∀ {s : ℝ}, s ∈ Icc (-R_c) R_c → duR s ≤ -(betaTip / 2) := fun {s} hs => by
      obtain ⟨_, _, _, _, _, _, hd_tay⟩ := uOfTip_real_spec hc'_pos (hs_in_R hs)
      have habs : |s| ≤ R_c := abs_le.mpr hs
      have h1 : |duR s + betaTip| ≤ betaTip / 2 := by
        calc |duR s + betaTip| ≤ quantLangerM * tipEps c' * |s| := hd_tay
          _ ≤ quantLangerM * tipEps c' * R_c :=
              mul_le_mul_of_nonneg_left habs (mul_nonneg hM_φ_pos.le (tipEps_pos hc'_pos).le)
          _ = quantLangerM * c' ^ (-(1 / 2 : ℝ)) := by rw [mul_assoc, hε_Rc]
          _ ≤ betaTip / 2 := hc_mhalf_le_b
      linarith only [(abs_le.mp h1).2]
    let f_ind : ℝ → ℂ :=
      (Ioi (tipSMin c')).indicator (fun t : ℝ => tipRescaleW prob c' g (t : ℂ))
    have hG_lip_R : ∀ x y : ℝ, ‖airyProfile (x : ℂ) - airyProfile (y : ℂ)‖ ≤ H₁ * |x - y| :=
      fun x y => by
        let gR : ℝ → ℂ := fun t => airyProfile (t : ℂ)
        have hgR_d : ∀ t : ℝ, HasDerivAt gR (deriv airyProfile (t : ℂ)) t := fun t =>
          (normProfile_differentiable airyExtremalProfile (t : ℂ)).hasDerivAt.comp_ofReal
        have hm := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := gR)
          (fun t _ => (hgR_d t).differentiableAt)
          (fun t _ => by rw [(hgR_d t).deriv]; exact (hG_c1 t).2) (mem_univ y) (mem_univ x)
        simpa only [gR, Real.norm_eq_abs] using hm
    have hwin_L1 : (∫ s in (-R_c)..R_c, ‖f_ind s - phiStar (s : ℂ)‖) ≤
        C_in * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      have hRc_le : -R_c ≤ R_c := by linarith only [hRc_pos]
      let errU : ℝ → ℝ := fun u => ‖psiTilde prob c' g (u : ℂ) - airyProfile (u : ℂ)‖
      have hpt_in : ∀ s ∈ Icc (-R_c) R_c,
          ‖f_ind s - phiStar (s : ℂ)‖ ≤
            (-duR s) * errU (uR s) +
              (quantLangerM * H₀ * c' ^ (-(1 / 2 : ℝ)) +
                betaTip * H₁ * quantLangerM * c' ^ (-(1 / 3 : ℝ))) := fun s hs => by
        have hs_dom : s ∈ Ioi (tipSMin c') := mem_Ioi.mpr (lt_of_lt_of_le hSMin_lt hs.1)
        have hind_s : f_ind s = tipRescaleW prob c' g (s : ℂ) := indicator_of_mem hs_dom _
        have hs_R := hs_in_R hs
        have hs_norm : tipEps c' * ‖(s : ℂ)‖ ≤ quantLangerR := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using hs_R
        obtain ⟨_, _, _, _, _, _, htip_id⟩ := uOfTip_spec_and_holo_id hc'_pos hs_norm
        obtain ⟨_, hu_cast, _, _, hdu_cast, hu_tay, hd_tay⟩ := uOfTip_real_spec hc'_pos hs_R
        have htip_s : tipRescaleW prob c' g (s : ℂ) =
            ((-duR s : ℝ) : ℂ) * psiTilde prob c' g (uR s : ℂ) := by
          rw [htip_id prob g, hu_cast, hdu_cast]; push_cast; ring
        have hphi_s : phiStar (s : ℂ) =
            (betaTip : ℂ) * airyProfile (((-betaTip * s : ℝ)) : ℂ) := by
          rw [← normProfileS_airyExtremal_eq_phiStar_pt]
          unfold normProfileS
          rw [show normProfile airyExtremal = airyProfile from rfl]
          congr 2; push_cast; ring
        have hid : f_ind s - phiStar (s : ℂ) =
            ((-duR s : ℝ) : ℂ) * (psiTilde prob c' g (uR s : ℂ) - airyProfile (uR s : ℂ)) +
              ((-(duR s + betaTip) : ℝ) : ℂ) * airyProfile (uR s : ℂ) +
              (betaTip : ℂ) * (airyProfile (uR s : ℂ) - airyProfile (((-betaTip * s : ℝ)) : ℂ)) := by
          rw [hind_s, htip_s, hphi_s]; push_cast; ring
        have hnd_pos : 0 < -duR s := by have := hduR_neg hs; linarith only [this, hb_pos]
        have habs : |s| ≤ R_c := abs_le.mpr hs
        have hsq : s ^ 2 ≤ R_c ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hε_R2 : tipEps c' * R_c ^ 2 = c' ^ (-(1 / 3 : ℝ)) := by
          dsimp [R_c]; unfold tipEps
          rw [← Real.rpow_natCast (c' ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hc'_pos.le,
            ← Real.rpow_add hc'_pos]; norm_num
        have ht2 : |-(duR s + betaTip)| * ‖airyProfile (uR s : ℂ)‖ ≤
            quantLangerM * H₀ * c' ^ (-(1 / 2 : ℝ)) := by
          rw [abs_neg]
          have hd_le : |duR s + betaTip| ≤ quantLangerM * c' ^ (-(1 / 2 : ℝ)) :=
            hd_tay.trans ((mul_le_mul_of_nonneg_left habs
              (mul_nonneg hM_φ_pos.le (tipEps_pos hc'_pos).le)).trans_eq
              (by rw [mul_assoc, hε_Rc]))
          exact (mul_le_mul hd_le (hG_c1 (uR s)).1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have ht3 : betaTip * ‖airyProfile (uR s : ℂ) - airyProfile (((-betaTip * s : ℝ)) : ℂ)‖ ≤
            betaTip * H₁ * quantLangerM * c' ^ (-(1 / 3 : ℝ)) := by
          have hlip := hG_lip_R (uR s) (-betaTip * s)
          rw [show uR s - (-betaTip * s) = uR s + betaTip * s by ring] at hlip
          have hu_le : |uR s + betaTip * s| ≤ quantLangerM * c' ^ (-(1 / 3 : ℝ)) :=
            hu_tay.trans ((mul_le_mul_of_nonneg_left hsq
              (mul_nonneg hM_φ_pos.le (tipEps_pos hc'_pos).le)).trans_eq
              (by rw [mul_assoc, hε_R2]))
          calc betaTip * ‖airyProfile (uR s : ℂ) - airyProfile (((-betaTip * s : ℝ)) : ℂ)‖
              ≤ betaTip * (H₁ * (quantLangerM * c' ^ (-(1 / 3 : ℝ)))) :=
                mul_le_mul_of_nonneg_left
                  (hlip.trans (mul_le_mul_of_nonneg_left hu_le hH₁_pos.le)) hb_pos.le
            _ = betaTip * H₁ * quantLangerM * c' ^ (-(1 / 3 : ℝ)) := by ring
        rw [hid]
        have htri1 := norm_add_le
          (((-duR s : ℝ) : ℂ) * (psiTilde prob c' g (uR s : ℂ) - airyProfile (uR s : ℂ)) +
            ((-(duR s + betaTip) : ℝ) : ℂ) * airyProfile (uR s : ℂ))
          ((betaTip : ℂ) * (airyProfile (uR s : ℂ) - airyProfile (((-betaTip * s : ℝ)) : ℂ)))
        have htri2 := norm_add_le
          (((-duR s : ℝ) : ℂ) * (psiTilde prob c' g (uR s : ℂ) - airyProfile (uR s : ℂ)))
          (((-(duR s + betaTip) : ℝ) : ℂ) * airyProfile (uR s : ℂ))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos] at htri1
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hnd_pos] at htri2
        dsimp only [errU]
        linarith only [htri1, htri2, ht2, ht3]
      have hcont_tip_in : ContinuousOn (fun s : ℝ => f_ind s) (Icc (-R_c) R_c) := by
        have hcont_w : ContinuousOn (fun s : ℝ => tipRescaleW prob c' g (s : ℂ)) (Icc (-R_c) R_c) := by
          refine (hholo_tip hc'_H hsf.1).continuousOn.comp continuous_ofReal.continuousOn fun s _ => ?_
          simp [tipEps_pos hc'_pos]
        refine hcont_w.congr fun s hs => indicator_of_mem (mem_Ioi.mpr (lt_of_lt_of_le hSMin_lt hs.1)) _
      have hcont_lhs : ContinuousOn (fun s : ℝ => ‖f_ind s - phiStar (s : ℂ)‖) (Icc (-R_c) R_c) :=
        (hcont_tip_in.sub (differentiable_phiStar_all.continuous.comp continuous_ofReal).continuousOn).norm
      have hcont_duR : ContinuousOn duR (Icc (-R_c) R_c) := by
        obtain ⟨_, _, _, hφ_an, _⟩ := quantLanger_spec
        have hcont_dφ : ContinuousOn (fun s : ℝ =>
            deriv langerPhi (((tipEps c' : ℝ) : ℂ) * (s : ℂ))) (Icc (-R_c) R_c) := by
          refine hφ_an.deriv.continuousOn.comp
            (continuous_const.mul continuous_ofReal).continuousOn fun s hs => ?_
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (tipEps_pos hc'_pos)]
          have := hs_in_R hs
          linarith only [this, hr_φ_pos]
        refine (Complex.continuous_re.comp_continuousOn hcont_dφ).congr fun s hs => ?_
        have hs_norm : tipEps c' * ‖(s : ℂ)‖ ≤ quantLangerR := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using hs_in_R hs
        have hd_u := (uOfTip_spec_and_holo_id hc'_pos hs_norm).2.2.2.1
        dsimp [duR, Function.comp]
        rw [hd_u.deriv]
      have hcont_errU : ContinuousOn errU (Icc (-(chartAC D.r_1 c' ^ 2)) (chartAC D.r_1 c' ^ 2)) :=
        (hDH.cont_real.sub
          (((normProfile_differentiable airyExtremalProfile).continuous.comp
            continuous_ofReal).continuousOn)).norm
      have hcont_uR : ContinuousOn uR (Icc (-R_c) R_c) := fun s hs =>
        ((uOfTip_real_spec hc'_pos (hs_in_R hs)).2.2.1).continuousAt.continuousWithinAt
      have hcont_term1 : ContinuousOn (fun s => (-duR s) * errU (uR s)) (Icc (-R_c) R_c) :=
        hcont_duR.neg.mul (hcont_errU.comp hcont_uR fun s hs => huR_A2 hs)
      set K_rem : ℝ := quantLangerM * H₀ * c' ^ (-(1 / 2 : ℝ)) +
        betaTip * H₁ * quantLangerM * c' ^ (-(1 / 3 : ℝ))
      have hi_lhs := hcont_lhs.intervalIntegrable_of_Icc (μ := volume) hRc_le
      have hi_t1 := hcont_term1.intervalIntegrable_of_Icc (μ := volume) hRc_le
      have hi_c : IntervalIntegrable (fun _ : ℝ => K_rem) volume (-R_c) R_c :=
        intervalIntegrable_const (μ := volume)
      have hmono := intervalIntegral.integral_mono_on hRc_le hi_lhs (hi_t1.add hi_c) hpt_in
      change (∫ s in (-R_c)..R_c, ‖f_ind s - phiStar (s : ℂ)‖) ≤
        ∫ s in (-R_c)..R_c, ((-duR s) * errU (uR s) + K_rem) at hmono
      rw [intervalIntegral.integral_add hi_t1 hi_c, intervalIntegral.integral_const,
        smul_eq_mul, show R_c - -R_c = 2 * R_c by ring] at hmono
      have hcov_t1 : (∫ s in (-R_c)..R_c, (-duR s) * errU (uR s)) ≤
          C_L1_u * C_E ^ (1 / 6 : ℝ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        have hderiv_uR : ∀ s ∈ Set.uIcc (-R_c) R_c, HasDerivAt uR (duR s) s := fun s hs => by
          rw [Set.uIcc_of_le hRc_le] at hs
          exact (uOfTip_real_spec hc'_pos (hs_in_R hs)).2.2.1
        have hcont_duR_u : ContinuousOn duR (Set.uIcc (-R_c) R_c) := by
          rwa [Set.uIcc_of_le hRc_le]
        have hcont_err_img : ContinuousOn errU (uR '' Set.uIcc (-R_c) R_c) := by
          refine hcont_errU.mono ?_
          rintro u ⟨s, hs, rfl⟩
          rw [Set.uIcc_of_le hRc_le] at hs
          exact huR_A2 hs
        have hcov := intervalIntegral.integral_comp_mul_deriv' hderiv_uR hcont_duR_u hcont_err_img
        simp only [Function.comp] at hcov
        have hrew : (∫ s in (-R_c)..R_c, (-duR s) * errU (uR s)) =
            -(∫ s in (-R_c)..R_c, errU (uR s) * duR s) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s _ => by ring
        rw [hrew, hcov, ← intervalIntegral.integral_symm (uR (-R_c)) (uR R_c)]
        have huR_ord : uR R_c ≤ uR (-R_c) := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_uR
            (hcont_duR.intervalIntegrable_of_Icc (μ := volume) hRc_le)
          have hneg_int : ∫ s in (-R_c)..R_c, duR s ≤ 0 := by
            have hm := intervalIntegral.integral_mono_on hRc_le
              (hcont_duR.intervalIntegrable_of_Icc (μ := volume) hRc_le)
              (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
              fun s hs => (hduR_neg hs).trans (by linarith only [hb_pos])
            simpa using hm
          linarith only [hftc, hneg_int]
        rw [intervalIntegral.integral_of_le huR_ord]
        let errGlob : ℝ → ℝ := fun u =>
          ‖(Icc (-(chartAC D.r_1 c' ^ 2)) (chartAC D.r_1 c' ^ 2)).indicator
            (fun t : ℝ => psiTilde prob c' g (t : ℂ)) u - airyProfile (u : ℂ)‖
        have hint_glob : Integrable errGlob :=
          (((hDH.cont_real.integrableOn_Icc).integrable_indicator measurableSet_Icc).sub
            (normProfile_integrable airyExtremalProfile)).norm
        have huR_lo := (huR_A2 ⟨hRc_le, le_rfl⟩).1
        have huR_hi := (huR_A2 ⟨le_rfl, hRc_le⟩).2
        have hcongr : ∫ u in Ioc (uR R_c) (uR (-R_c)), errU u =
            ∫ u in Ioc (uR R_c) (uR (-R_c)), errGlob u :=
          setIntegral_congr_fun measurableSet_Ioc fun u hu => by
            have hu_mem : u ∈ Icc (-(chartAC D.r_1 c' ^ 2)) (chartAC D.r_1 c' ^ 2) :=
              ⟨huR_lo.trans hu.1.le, hu.2.trans huR_hi⟩
            dsimp [errU, errGlob]; rw [indicator_of_mem hu_mem]
        rw [hcongr]
        exact (setIntegral_le_integral hint_glob (Eventually.of_forall fun _ => norm_nonneg _)).trans
          (hl1_u_bd.trans ((mul_le_mul_of_nonneg_left hEa_sixth hCL1_u_pos.le).trans_eq (by ring)))
      have hrem_bd : 2 * R_c * K_rem ≤
          (2 * quantLangerM * H₀ + 2 * betaTip * H₁ * quantLangerM) *
            (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        have hr1 : R_c * c' ^ (-(1 / 2 : ℝ)) = c' ^ (-(1 / 3 : ℝ)) := by
          dsimp [R_c]; rw [← Real.rpow_add hc'_pos]; norm_num
        have hr2 : R_c * c' ^ (-(1 / 3 : ℝ)) = c' ^ (-(1 / 6 : ℝ)) := by
          dsimp [R_c]; rw [← Real.rpow_add hc'_pos]; norm_num
        have hc3_18 : c' ^ (-(1 / 3 : ℝ)) ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)).trans hc18_le
        have hc6_18 : c' ^ (-(1 / 6 : ℝ)) ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)).trans hc18_le
        have hexp : 2 * R_c * K_rem =
            (2 * quantLangerM * H₀) * (R_c * c' ^ (-(1 / 2 : ℝ))) +
              (2 * betaTip * H₁ * quantLangerM) * (R_c * c' ^ (-(1 / 3 : ℝ))) := by
          dsimp [K_rem]; ring
        rw [hexp, hr1, hr2]
        have hm1 := mul_le_mul_of_nonneg_left hc3_18 (by positivity : 0 ≤ 2 * quantLangerM * H₀)
        have hm2 := mul_le_mul_of_nonneg_left hc6_18
          (by positivity : 0 ≤ 2 * betaTip * H₁ * quantLangerM)
        linarith only [hm1, hm2]
      dsimp only [C_in]
      linarith only [hmono, hcov_t1, hrem_bd]
    obtain ⟨hint_dom, hnorm_dom⟩ := tipRescaleW_norm_integral_of_pos hc'_pos
      (fun {t} ht => D.cardyV_nonneg hc'_c₀ ht) hsf.1 hsf.2.1
    have hint_f : Integrable f_ind := hint_dom.integrable_indicator measurableSet_Ioi
    have hf1 : ∫ s : ℝ, ‖f_ind s‖ = 1 := by
      have h1 : ∀ s : ℝ, ‖f_ind s‖ =
          (Ioi (tipSMin c')).indicator (fun t : ℝ => ‖tipRescaleW prob c' g (t : ℂ)‖) s :=
        fun s => by by_cases hs : s ∈ Ioi (tipSMin c') <;> simp [f_ind, hs]
      simp_rw [h1]
      rw [integral_indicator measurableSet_Ioi, hnorm_dom]
    have hg1 : ∫ s : ℝ, ‖phiStar (s : ℂ)‖ = 1 := by
      simp_rw [← normProfileS_airyExtremal_eq_phiStar_pt]
      exact normProfileS_integral_norm airyExtremalProfile
    have hb_inv_Rc : betaTip⁻¹ ≤ R_c := by
      calc betaTip⁻¹ = c_tr2 ^ (1 / 6 : ℝ) := by
            dsimp [c_tr2]; rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ R_c := Real.rpow_le_rpow (by positivity) hc'_tr2 (by norm_num)
    have htail_Rc : 1 - (∫ s in (-R_c)..R_c, ‖phiStar (s : ℂ)‖) ≤
        K_φ * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      have h1 := hφ_tail hb_inv_Rc
      have hr : R_c ^ (-(1 / 2 : ℝ)) = c' ^ (-(1 / 12 : ℝ)) := by
        dsimp [R_c]; rw [← Real.rpow_mul hc'_pos.le]; norm_num
      rw [hr] at h1
      have hc12_18 : c' ^ (-(1 / 12 : ℝ)) ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)).trans hc18_le
      exact h1.trans (mul_le_mul_of_nonneg_left hc12_18 hK_φ_pos.le)
    have hglob_raw := l1_dist_le_two_window_add_two_tail_of_unit_norm
      hint_f integrable_phiStar_real hf1 hg1 hRc_pos.le
    have hglob_rate : (∫ s : ℝ, ‖f_ind s - phiStar (s : ℂ)‖) ≤
        C_glob * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      have hsum : (∫ s : ℝ, ‖f_ind s - phiStar (s : ℂ)‖) ≤
          (2 * C_in + 2 * K_φ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        linarith only [hglob_raw, hwin_L1, htail_Rc]
      exact hsum.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hEb_pos.le _))
    exact ⟨hglob_rate, hvac_rate⟩
  · -- Part 2: Compact `C¹` and `iteratedDeriv k` rates on `closedBall 0 R`
    intro R hR_pos
    set R₁ : ℝ := max 1 ((betaTip + 1) * (R + 2))
    have hR₁_ge1 : 1 ≤ R₁ := le_max_left _ _
    obtain ⟨ε₁_u, C_sup_u, hε₁_pos, hCsup_pos, h_c1_u⟩ := h_sup_u hR₁_ge1
    have hG_entire : Differentiable ℂ airyProfile := normProfile_differentiable airyExtremalProfile
    have hG_an_univ : AnalyticOnNhd ℂ airyProfile univ :=
      (analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hG_entire.differentiableOn
    obtain ⟨M_G0_raw, hMG0_raw⟩ :=
      (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn hG_entire.continuous.continuousOn
    obtain ⟨M_G1_raw, hMG1_raw⟩ :=
      (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
        (hG_an_univ.deriv.continuousOn.mono (subset_univ _))
    set M_G0 : ℝ := max M_G0_raw 1
    have hMG0_pos : 0 < M_G0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set M_G1 : ℝ := max M_G1_raw 1
    have hMG1_pos : 0 < M_G1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set c_disc : ℝ := (max ((R + 1) / quantLangerR)
      (max (quantLangerM * (R + 1)) (4 * (R + 2)))) ^ (3 / 2 : ℝ)
    set c_R : ℝ := max (max c_setup c₀_H) c_disc
    have hc_R_ge : max (Real.exp 1) D.c₀ ≤ c_R :=
      hc_setup.trans ((le_max_left _ _).trans (le_max_left _ _))
    set ε_R : ℝ := min (1 / 4) (ε₁_u / C_E)
    have hε_R_pos : 0 < ε_R := lt_min (by norm_num) (div_pos hε₁_pos hCE_pos)
    set C_R : ℝ := (betaTip + 1) * C_sup_u * C_E ^ (1 / 6 : ℝ) +
      quantLangerM * (R + 1) * M_G0 + betaTip * M_G1 * quantLangerM * (R + 1) ^ 2
    have hC_R_pos : 0 < C_R := by dsimp [C_R]; positivity
    refine ⟨c_R, ε_R, C_R, hc_R_ge, hε_R_pos, hC_R_pos, ?_⟩
    intro c' T η g hc' hη0 hsf hEb_le z hz
    have hc'_setup : c_setup ≤ c' := ((le_max_left _ _).trans (le_max_left _ _)).trans hc'
    have hc'_H : c₀_H ≤ c' := ((le_max_right _ _).trans (le_max_left _ _)).trans hc'
    have hc'_disc : c_disc ≤ c' := (le_max_right _ _).trans hc'
    have hEb_q : quantBlnormEps c' T η ≤ 1 / 4 := hEb_le.trans (min_le_left _ _)
    have hEb_u1 : quantBlnormEps c' T η ≤ ε₁_u / C_E := hEb_le.trans (min_le_right _ _)
    obtain ⟨_, hEb_pos, hc18_le, hA2, hς0, hd0, hηtr0, ha1_d, hDH, hEa_pos, hEa_le_CE, _⟩ :=
      hsetup hc'_setup hη0 hsf hEb_q
    have hc'_ge1 : 1 ≤ c' := by
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
      exact hexp1.trans (((le_max_left _ _).trans hc_R_ge).trans hc')
    have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one hc'_ge1
    have hEa_le_ε1 : quantAiryEps (chartAC D.r_1 c') (generalSigma D.p_e c')
        (max 0 (airyZero 1 - chartUT c' T)) (deltaLobe prob D.r_1 c' g + η) ≤ ε₁_u :=
      hEa_le_CE.trans ((mul_le_mul_of_nonneg_left hEb_u1 hCE_pos.le).trans_eq
        (mul_div_cancel₀ _ hCE_pos.ne'))
    have hEa_sixth :
        (quantAiryEps (chartAC D.r_1 c') (generalSigma D.p_e c')
          (max 0 (airyZero 1 - chartUT c' T)) (deltaLobe prob D.r_1 c' g + η)) ^ (1 / 6 : ℝ) ≤
          C_E ^ (1 / 6 : ℝ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      calc _ ≤ (C_E * quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hEa_pos.le hEa_le_CE (by norm_num)
        _ = C_E ^ (1 / 6 : ℝ) * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) :=
            Real.mul_rpow hCE_pos.le hEb_pos.le
    have hc23_disc :
        max ((R + 1) / quantLangerR) (max (quantLangerM * (R + 1)) (4 * (R + 2))) ≤
        c' ^ (2 / 3 : ℝ) := by
      calc _ = c_disc ^ (2 / 3 : ℝ) := by
              dsimp [c_disc]; rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ c' ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hc'_disc (by norm_num)
    have hc_mul_ε : c' ^ (2 / 3 : ℝ) * tipEps c' = 1 := by
      unfold tipEps; rw [← Real.rpow_add hc'_pos]; norm_num
    have hε_pos : 0 < tipEps c' := tipEps_pos hc'_pos
    have hε_sixth : tipEps c' ≤ (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      unfold tipEps
      exact (Real.rpow_le_rpow_of_exponent_le hc'_ge1 (by norm_num)).trans hc18_le
    have h2R2_ε_lt1 : 2 * (R + 2) * tipEps c' < 1 := by
      have h1 : 4 * (R + 2) ≤ c' ^ (2 / 3 : ℝ) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hc23_disc
      have hm := mul_le_mul_of_nonneg_right h1 hε_pos.le
      rw [hc_mul_ε] at hm
      have hpos : 0 < (R + 2) * tipEps c' := by positivity
      linarith only [hm, hpos]
    have htip_ball : DifferentiableOn ℂ (tipRescaleW prob c' g) (ball (0 : ℂ) (R + 2)) :=
      tipRescaleW_holo_ball hc'_pos h2R2_ε_lt1 (hholo_tip hc'_H hsf.1)
    let h_err : ℂ → ℂ := fun w => tipRescaleW prob c' g w - phiStar w
    have hh_diff : DifferentiableOn ℂ h_err (ball (0 : ℂ) (R + 2)) :=
      htip_ball.sub differentiable_phiStar_all.differentiableOn
    have hh_sup : ∀ w ∈ closedBall (0 : ℂ) (R + 1),
        ‖h_err w‖ ≤ C_R * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
      intro w hw
      have hwn : ‖w‖ ≤ R + 1 := mem_closedBall_zero_iff.mp hw
      have hw_in_R : tipEps c' * ‖w‖ ≤ quantLangerR := by
        have h1 : (R + 1) / quantLangerR ≤ c' ^ (2 / 3 : ℝ) := (le_max_left _ _).trans hc23_disc
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1 hε_pos.le) hr_φ_pos.le
        rw [hc_mul_ε, mul_one] at hm
        have hid : quantLangerR * ((R + 1) / quantLangerR * tipEps c') = tipEps c' * (R + 1) := by
          field_simp [hr_φ_pos.ne']
        rw [hid] at hm
        exact (mul_le_mul_of_nonneg_left hwn hε_pos.le).trans hm
      obtain ⟨_, _, _, _, hu_tay, hd_tay, htip_id⟩ := uOfTip_spec_and_holo_id hc'_pos hw_in_R
      have hM_R1_ε_le1 : quantLangerM * (R + 1) * tipEps c' ≤ 1 := by
        have h1 : quantLangerM * (R + 1) ≤ c' ^ (2 / 3 : ℝ) :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hc23_disc
        have hm := mul_le_mul_of_nonneg_right h1 hε_pos.le
        rwa [hc_mul_ε] at hm
      have hd_err1 : ‖deriv (uOfTip c') w + (betaTip : ℂ)‖ ≤
          quantLangerM * (R + 1) * tipEps c' :=
        hd_tay.trans ((mul_le_mul_of_nonneg_left hwn (by positivity)).trans_eq (by ring))
      have hd_norm_le : ‖-(deriv (uOfTip c') w)‖ ≤ betaTip + 1 := by
        rw [norm_neg]
        have htri : ‖deriv (uOfTip c') w‖ ≤
            ‖deriv (uOfTip c') w + (betaTip : ℂ)‖ + ‖(betaTip : ℂ)‖ := by
          simpa only [add_sub_cancel_right] using
            norm_sub_le (deriv (uOfTip c') w + (betaTip : ℂ)) (betaTip : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos] at htri
        linarith only [htri, hd_err1, hM_R1_ε_le1]
      have hu_err_w : ‖uOfTip c' w + (betaTip : ℂ) * w‖ ≤
          quantLangerM * (R + 1) ^ 2 * tipEps c' := by
        have hsq : ‖w‖ ^ 2 ≤ (R + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwn 2
        exact hu_tay.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring))
      have hu_mem_R1 : uOfTip c' w ∈ closedBall (0 : ℂ) R₁ := by
        rw [mem_closedBall_zero_iff]
        have htri : ‖uOfTip c' w‖ ≤
            ‖uOfTip c' w + (betaTip : ℂ) * w‖ + ‖(betaTip : ℂ) * w‖ := by
          simpa only [add_sub_cancel_right] using
            norm_sub_le (uOfTip c' w + (betaTip : ℂ) * w) ((betaTip : ℂ) * w)
        have h1 : quantLangerM * (R + 1) ^ 2 * tipEps c' ≤ R + 1 := by
          calc quantLangerM * (R + 1) ^ 2 * tipEps c'
              = (quantLangerM * (R + 1) * tipEps c') * (R + 1) := by ring
            _ ≤ 1 * (R + 1) := mul_le_mul_of_nonneg_right hM_R1_ε_le1 (by positivity)
            _ = R + 1 := one_mul _
        have h2 : ‖(betaTip : ℂ) * w‖ ≤ betaTip * (R + 1) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
          exact mul_le_mul_of_nonneg_left hwn hb_pos.le
        have h3 : (betaTip + 1) * (R + 1) ≤ R₁ :=
          (mul_le_mul_of_nonneg_left (by linarith only) (by positivity)).trans (le_max_right _ _)
        linarith only [htri, hu_err_w, h1, h2, h3]
      have hbw_mem_R1 : -(betaTip : ℂ) * w ∈ closedBall (0 : ℂ) R₁ := by
        rw [mem_closedBall_zero_iff, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hb_pos]
        exact (mul_le_mul_of_nonneg_left (by linarith only [hwn] : ‖w‖ ≤ R + 2) hb_pos.le).trans
          ((mul_le_mul_of_nonneg_right (by linarith only : betaTip ≤ betaTip + 1)
            (by positivity)).trans (le_max_right _ _))
      have hid : h_err w =
          (-(deriv (uOfTip c') w)) *
            (psiTilde prob c' g (uOfTip c' w) - airyProfile (uOfTip c' w)) +
          (-(deriv (uOfTip c') w + (betaTip : ℂ))) * airyProfile (uOfTip c' w) +
          (betaTip : ℂ) * (airyProfile (uOfTip c' w) - airyProfile (-(betaTip : ℂ) * w)) := by
        dsimp [h_err]
        rw [htip_id prob g, ← normProfileS_airyExtremal_eq_phiStar_pt]
        unfold normProfileS
        rw [show normProfile airyExtremal = airyProfile from rfl]
        ring
      have h_u := (h_c1_u hA2 hς0 hd0 hηtr0 hDH ha1_d hEa_pos hEa_le_ε1
        (uOfTip c' w) hu_mem_R1).1
      have ht1 : ‖(-(deriv (uOfTip c') w)) *
          (psiTilde prob c' g (uOfTip c' w) - airyProfile (uOfTip c' w))‖ ≤
          (betaTip + 1) * C_sup_u * C_E ^ (1 / 6 : ℝ) *
            (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        rw [norm_mul]
        exact (mul_le_mul hd_norm_le
          (h_u.trans (mul_le_mul_of_nonneg_left hEa_sixth hCsup_pos.le))
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have ht2 : ‖(-(deriv (uOfTip c') w + (betaTip : ℂ))) * airyProfile (uOfTip c' w)‖ ≤
          quantLangerM * (R + 1) * M_G0 * (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        rw [norm_mul, norm_neg]
        have hG0 : ‖airyProfile (uOfTip c' w)‖ ≤ M_G0 :=
          (hMG0_raw _ hu_mem_R1).trans (le_max_left _ _)
        exact (mul_le_mul (hd_err1.trans (mul_le_mul_of_nonneg_left hε_sixth (by positivity)))
          hG0 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have ht3 : ‖(betaTip : ℂ) *
          (airyProfile (uOfTip c' w) - airyProfile (-(betaTip : ℂ) * w))‖ ≤
          betaTip * M_G1 * quantLangerM * (R + 1) ^ 2 *
            (quantBlnormEps c' T η) ^ (1 / 6 : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
        have hmvt := (convex_closedBall (0 : ℂ) R₁).norm_image_sub_le_of_norm_deriv_le
          (f := airyProfile) (fun u _ => hG_entire u)
          (fun u hu => (hMG1_raw u hu).trans (le_max_left M_G1_raw 1)) hbw_mem_R1 hu_mem_R1
        have h_sub_eq : uOfTip c' w - (-(betaTip : ℂ) * w) = uOfTip c' w + (betaTip : ℂ) * w := by
          ring
        rw [h_sub_eq] at hmvt
        have hm1 := hmvt.trans (mul_le_mul_of_nonneg_left
          (hu_err_w.trans (mul_le_mul_of_nonneg_left hε_sixth (by positivity))) hMG1_pos.le)
        exact (mul_le_mul_of_nonneg_left hm1 hb_pos.le).trans_eq (by ring)
      rw [hid]
      have htri1 := norm_add_le
        ((-(deriv (uOfTip c') w)) *
          (psiTilde prob c' g (uOfTip c' w) - airyProfile (uOfTip c' w)) +
          (-(deriv (uOfTip c') w + (betaTip : ℂ))) * airyProfile (uOfTip c' w))
        ((betaTip : ℂ) * (airyProfile (uOfTip c' w) - airyProfile (-(betaTip : ℂ) * w)))
      have htri2 := norm_add_le
        ((-(deriv (uOfTip c') w)) *
          (psiTilde prob c' g (uOfTip c' w) - airyProfile (uOfTip c' w)))
        ((-(deriv (uOfTip c') w + (betaTip : ℂ))) * airyProfile (uOfTip c' w))
      dsimp only [C_R]
      linarith only [htri1, htri2, ht1, ht2, ht3]
    obtain ⟨h0, hd1, hdk⟩ := cauchy_all_derivs_of_sup_ball hh_diff hh_sup hz
    have hz_ball : z ∈ ball (0 : ℂ) (R + 2) :=
      (closedBall_subset_ball (by linarith only)).trans (ball_subset_ball le_rfl) hz
    have hderiv_eq : deriv h_err z = deriv (tipRescaleW prob c' g) z - deriv phiStar z :=
      ((htip_ball.differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt.sub
        (differentiable_phiStar_all z).hasDerivAt).deriv
    rw [hderiv_eq] at hd1
    exact ⟨h0, hd1, fun k => (hdk k).trans_eq (by ring)⟩

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airy_blnorm_s_quant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_blnorm_s_quant

end FormalResearch.ModularBootstrap.Rigidity
