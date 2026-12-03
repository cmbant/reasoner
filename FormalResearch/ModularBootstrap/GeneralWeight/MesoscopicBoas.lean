module

public import FormalResearch.ModularBootstrap.GeneralWeight.MesoscopicBoasFreeze
public import FormalResearch.ModularBootstrap.FiveTerm.LowerBoasAssembly

/-!
# General-Weight Mesoscopic Boas Lower Bound (`cts:boas`, `ctu:s4`, Step A8)

Combines Steps A8a (`MesoscopicBoasGrowth.lean`) and A8b (`MesoscopicBoasFreeze.lean`) with
`boas_local_lower` (`FiveTerm/LowerBoasResidue.lean`) to prove `generalWeight_mesoscopicBoas`,
discharging `MesoscopicBoasInput` (`GeneralWeight/Assembly.lean`) for every
`prob : FixedWeightProblem` (`hw : 1 ≤ prob.w`) at the mesoscopic cutoff `v₀ = c^{1/3}`
(`gwZetaMin c = (2 / (3π)) c^{1/2}`) and mesoscopic radius `R ∈ MesoscopicRadiusRange c`.
-/

@[expose] public section

open Real Complex MeasureTheory Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Mixtures

noncomputable section

/-! ### 1. General-degree polynomial-exponential decay integral -/

private lemma integral_exp_poly_decay_gen (n : ℕ) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ n * Real.exp (-(2 * π * x))) (Ioi xiStar) ∧
      ∫ x in Ioi xiStar, (1 + x) ^ n * Real.exp (-(2 * π * x)) ≤
        (2 : ℝ) ^ n * (1 + (Nat.factorial n : ℝ) / π ^ n) / π := by
  have hpi := Real.pi_pos
  let C_p : ℝ := (2 : ℝ) ^ n * (1 + (Nat.factorial n : ℝ) / π ^ n)
  have hpt : ∀ x ∈ Ioi (0 : ℝ),
      (1 + x) ^ n * Real.exp (-(2 * π * x)) ≤ C_p * Real.exp (-(π * x)) := by
    intro x hx
    have hx_nn : 0 ≤ x := (mem_Ioi.mp hx).le
    have hexp_fac : x ^ n * Real.exp (-(π * x)) ≤ (Nat.factorial n : ℝ) / π ^ n := by
      have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hpi.le hx_nn) (n + 1)
      have hterm := Finset.single_le_sum (f := fun i => (π * x) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
      have hn : (π * x) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp (π * x) := hterm.trans hsum
      have hfac_pos : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr (Nat.factorial_pos n)
      rw [mul_pow, div_le_iff₀ hfac_pos] at hn
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀ (pow_pos hpi n)]
      calc x ^ n * π ^ n = π ^ n * x ^ n := by ring
        _ ≤ Real.exp (π * x) * (Nat.factorial n : ℝ) := hn
        _ = (Nat.factorial n : ℝ) * Real.exp (π * x) := by ring
    have h1x : (1 + x) ^ n ≤ (2 : ℝ) ^ n * (1 + x ^ n) := by
      by_cases hx1 : x ≤ 1
      · have hle : (1 + x) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        have h1_le : 1 ≤ 1 + x ^ n := le_add_of_nonneg_right (pow_nonneg hx_nn n)
        nlinarith [hle, h1_le, pow_pos (by norm_num : (0 : ℝ) < 2) n]
      · have hx1' : 1 ≤ x := (lt_of_not_ge hx1).le
        have hle : (1 + x) ^ n ≤ (2 * x) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        rw [mul_pow] at hle
        have hxn_le : x ^ n ≤ 1 + x ^ n := by linarith
        nlinarith [hle, hxn_le, pow_pos (by norm_num : (0 : ℝ) < 2) n]
    calc (1 + x) ^ n * Real.exp (-(2 * π * x))
        = (1 + x) ^ n * Real.exp (-(π * x)) * Real.exp (-(π * x)) := by
          rw [show -(2 * π * x) = -(π * x) + -(π * x) by ring, Real.exp_add]; ring
      _ ≤ ((2 : ℝ) ^ n * (1 + x ^ n)) * Real.exp (-(π * x)) * Real.exp (-(π * x)) := by gcongr
      _ = (2 : ℝ) ^ n * (Real.exp (-(π * x)) + x ^ n * Real.exp (-(π * x))) * Real.exp (-(π * x)) := by ring
      _ ≤ (2 : ℝ) ^ n * (1 + (Nat.factorial n : ℝ) / π ^ n) * Real.exp (-(π * x)) := by
          have hexp_le1 : Real.exp (-(π * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          gcongr
  have hint_exp : IntegrableOn (fun x : ℝ => C_p * Real.exp (-(π * x))) (Ioi 0) := by
    have h0 : IntegrableOn (fun x : ℝ => Real.exp (-π * x)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hfun : (fun x : ℝ => C_p * Real.exp (-π * x)) = fun x : ℝ => C_p * Real.exp (-(π * x)) := by
      ext x; ring_nf
    exact hfun ▸ (h0.const_mul C_p)
  have hint_0 : IntegrableOn (fun x : ℝ => (1 + x) ^ n * Real.exp (-(2 * π * x))) (Ioi 0) :=
    hint_exp.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith [(mem_Ioi.mp hx).le]) n) (Real.exp_pos _).le)]
        exact hpt x hx)
  have hval_exp : ∫ x in Ioi (0 : ℝ), Real.exp (-(π * x)) = π⁻¹ := by
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi (fun u => Real.exp (-u)) 0 hpi
    simp only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] at hsub
    exact hsub
  have hbd_0 : ∫ x in Ioi (0 : ℝ), (1 + x) ^ n * Real.exp (-(2 * π * x)) ≤ C_p / π := by
    have hm := setIntegral_mono_on hint_0 hint_exp measurableSet_Ioi hpt
    rw [integral_const_mul, hval_exp, ← div_eq_mul_inv] at hm
    exact hm
  have hbd_xi : ∫ x in Ioi xiStar, (1 + x) ^ n * Real.exp (-(2 * π * x)) ≤
      ∫ x in Ioi (0 : ℝ), (1 + x) ^ n * Real.exp (-(2 * π * x)) :=
    setIntegral_mono_set hint_0 (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (pow_nonneg (by linarith [(mem_Ioi.mp hx).le]) n) (Real.exp_pos _).le)
      (ae_of_all _ (Ioi_subset_Ioi xiStar_pos.le))
  exact ⟨hint_0.mono_set (Ioi_subset_Ioi xiStar_pos.le), hbd_xi.trans hbd_0⟩

/-! ### 2. Local frozen contour lower bound via `boas_local_lower` -/

set_option maxHeartbeats 400000 in
private lemma gwBoas_local_frozen_lower (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∃ c_L C_L : ℝ, max 10000 (24 * prob.totalShift) ≤ c_L ∧ 0 < C_L ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, c_L ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        T ≤ virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar) →
        MesoscopicRadiusRange c R →
        ∀ {z : ℝ}, gwZetaStar c ≤ z →
          -(C_L * Real.sqrt (Real.log c) *
              (c ^ (3 - 4 * π) + c ^ (-13 : ℝ)) * c ^ (4 : ℝ) *
              gwPζ prob hw c R z * (1 + xOfZeta c z) ^ 6 * Real.exp (-(2 * π * xOfZeta c z))) ≤
            gwBoasFrozenInt prob hw c R (fun ζ => (gwBoasH prob c g (ζ : ℂ)).re) z := by
  obtain ⟨c_hg, C_hg, hc_hg, hChg_pos, h_growth⟩ := gwBoasH_growth prob
  obtain ⟨c_hr, hc_hr, hhr⟩ := gwBoasH_ofReal_nonneg prob
  obtain ⟨c_dh, _, hdiff_H⟩ := differentiableOn_gwBoasH prob
  obtain ⟨c_P, C_P, hc_P, _, hPζ_props⟩ := gwPζ_properties prob hw
  let K_g : ℝ := 1 / Real.sqrt (2 * π)
  let C_top : ℝ := 36 * K_g * C_hg * 8
  let C_vert : ℝ := 6 * K_g * C_hg * 8
  let C_L : ℝ := 2 * 128 * (C_top + 2 * C_vert)
  let c_L0 : ℝ := max (max c_hg c_hr) (max c_dh c_P)
  refine ⟨c_L0, C_L, hc_hg.trans ((le_max_left _ _).trans (le_max_left _ _)),
    by positivity, fun {c T R g} hc hwf hT_hi hR {z} hz => ?_⟩
  have hc_hg' : c_hg ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc_hr' : c_hr ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc_dh' : c_dh ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc_P' : c_P ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc10S : max 10000 (24 * prob.totalShift) ≤ c := hc_hg.trans hc_hg'
  have hc10000 : 10000 ≤ c := (le_max_left _ _).trans hc10S
  have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans hc10S
  have hc0 : 0 < c := by linarith
  have hc1 : 1 < c := by linarith
  have hlog_ge1 : 1 ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc0]; linarith [Real.exp_one_lt_d9]
  have hlog_pos : 0 < Real.log c := by linarith
  have hL_le_9log : 8 * Real.log c + 1 / 2 ≤ 9 * Real.log c := by linarith
  have hexp_h : Real.exp (-(4 * π * Real.log c)) ≤ 1 / 2 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg zero_le_one 2; norm_num [Finset.sum_range_succ] at this; exact this
    have hexp_ge4 : 1 ≤ 4 * π * Real.log c := by nlinarith [Real.pi_gt_d2, hlog_ge1]
    calc Real.exp (-(4 * π * Real.log c)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by positivity) h2e
      _ = 1 / 2 := by norm_num
  have h8_le_c4 : 8 * Real.log c + 1 / 2 ≤ c / 4 := by
    have hsq_ge : 100 ≤ Real.sqrt c := Real.le_sqrt_of_sq_le (by linarith)
    have hlog_sq : Real.log c ≤ 2 * Real.sqrt c := by
      have heq : c = Real.sqrt c ^ (2 : ℕ) := (Real.sq_sqrt hc0.le).symm
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.sqrt c)
      calc Real.log c = Real.log (Real.sqrt c ^ (2 : ℕ)) := by conv_lhs => rw [heq]
        _ = 2 * Real.log (Real.sqrt c) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * Real.sqrt c := by linarith
    have hsq_ub : 100 * Real.sqrt c ≤ c := by
      calc 100 * Real.sqrt c ≤ Real.sqrt c * Real.sqrt c := by gcongr
        _ = c := Real.mul_self_sqrt hc0.le
    linarith
  -- Positive Cardy norm
  have hM_pos : 0 < prob.cardyNorm (c / 12) g := by
    have hα : prob.totalShift ≤ c / 12 := by linarith [prob.totalShift_nonneg, hcS]
    have hnn := prob.cardyNorm_nonneg hα g
    rcases hnn.eq_or_lt with h0 | hpos
    · exfalso; obtain ⟨t, ht0, hgt⟩ := hwf.2.1
      rcases ht0.eq_or_lt with rfl | ht_pos
      · have hlim := (hwf.1.cont 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        have hlim0 : Tendsto g (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun s hs => (testClass_eq_zero_of_cardyNorm_zero prob hc1.le hcS hwf.1 h0.symm s hs).symm)
        exact hgt (tendsto_nhds_unique hlim hlim0)
      · exact hgt (testClass_eq_zero_of_cardyNorm_zero prob hc1.le hcS hwf.1 h0.symm t ht_pos)
    · exact hpos
  have hzmin_pos : 0 < gwZetaMin c := gwZetaMin_pos hc0
  have hz_pos : 0 < z := by unfold gwZetaStar at hz; linarith
  -- Rectangle parameters
  let φ₀ : ℝ := gwPhi0 prob c z
  let L₀ : ℝ := goodL0 c (gwPhi0 prob c) z
  let H : ℝ := 2 * Real.log c
  have hH_pos : 0 < H := by dsimp [H]; positivity
  obtain ⟨hL_lo, hL_hi, hpole_R, hpole_L⟩ := goodL0_bounds_and_poles c (gwPhi0 prob c) z
  have hL_pos : 0 < L₀ := by dsimp [L₀]; linarith
  have hL_le9 : L₀ ≤ 9 * Real.log c := hL_hi.trans hL_le_9log
  have h_re_min : gwZetaMin c ≤ z - L₀ := by unfold gwZetaStar at hz; linarith
  have hab : z - L₀ < z + L₀ := by linarith
  let W_g : ℝ := Real.sqrt (2 * Real.log c)
  have hW_pos : 0 < W_g := Real.sqrt_pos.mpr (by positivity)
  have hW_sq : W_g ^ 2 = 2 * Real.log c := Real.sq_sqrt (by positivity)
  let gaussC : ℂ → ℂ := fun ζ =>
    Complex.exp (-((ζ - (z : ℂ)) ^ 2) / (2 * (W_g : ℂ) ^ 2)) /
      ((Real.sqrt (2 * π) * W_g : ℝ) : ℂ)
  let gz : ℂ → ℂ := fun ζ => gaussC ζ * gwBoasH prob c g ζ
  let U : Set ℂ := {ζ : ℂ | (3 / 8 : ℝ) * gwZetaMin c < ζ.re ∧ |ζ.im| < (c / 3) * xiStar}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hU_sub : U ⊆ zetaStrip c := fun ζ hζ => ⟨lt_trans (by positivity) hζ.1, hζ.2⟩
  have hrect_sub_U : (Icc (z - L₀) (z + L₀)) ×ℂ (Icc 0 H) ⊆ U := fun ζ hζ =>
    ⟨lt_of_lt_of_le (by linarith) (h_re_min.trans hζ.1.1),
      (abs_le.mpr ⟨by linarith [hζ.2.1, hH_pos], hζ.2.2⟩).trans_lt (two_log_lt_zetaStrip hc10000)⟩
  have hgz_diff : DifferentiableOn ℂ gz U :=
    (by unfold gaussC; fun_prop : Differentiable ℂ gaussC).differentiableOn.mul
      ((hdiff_H hc_dh' hwf.1).mono hU_sub)
  have hgaussC_real : ∀ u : ℝ, gaussC (u : ℂ) = ((gaussW c (z - u) : ℝ) : ℂ) := fun u => by
    rw [← gaussW_symm c (z - u), show -(z - u) = u - z by ring]
    dsimp [gaussC, gaussW]
    rw [show -(((u : ℂ) - (z : ℂ)) ^ 2) / (2 * (W_g : ℂ) ^ 2) =
        ((-(u - z) ^ 2 / (2 * (2 * Real.log c)) : ℝ) : ℂ) by
      rw [show (W_g : ℂ) ^ 2 = ((W_g ^ 2 : ℝ) : ℂ) by push_cast; ring, hW_sq]; push_cast; ring,
      ← Complex.ofReal_exp]
    push_cast; rfl
  have hgz_real_eq : ∀ {u : ℝ}, z - L₀ ≤ u →
      (gz (u : ℂ)).re = gaussW c (z - u) * (gwBoasH prob c g (u : ℂ)).re ∧ (gz (u : ℂ)).im = 0 := fun {u} hu => by
    obtain ⟨hHim, _⟩ := hhr hc_hr' hwf hT_hi (by linarith : (1 / 4 : ℝ) * gwZetaMin c ≤ u)
    have hgz_eq : gz (u : ℂ) = ((gaussW c (z - u) * (gwBoasH prob c g (u : ℂ)).re : ℝ) : ℂ) := by
      dsimp [gz]; rw [hgaussC_real u]
      have hH_eq : gwBoasH prob c g (u : ℂ) = (((gwBoasH prob c g (u : ℂ)).re : ℝ) : ℂ) :=
        Complex.ext rfl hHim
      rw [hH_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hgz_eq, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨rfl, rfl⟩
  have hgz_real : ∀ u ∈ Icc (z - L₀) (z + L₀), (gz (u : ℂ)).im = 0 := fun u hu => (hgz_real_eq hu.1).2
  have ha_ne : ∀ n : ℤ, (n : ℝ) + φ₀ ≠ z - L₀ := fun n heq => by
    have h1 := hpole_L n; rw [show z - L₀ - φ₀ - n = 0 by linarith, abs_zero] at h1; linarith
  have hb_ne : ∀ n : ℤ, (n : ℝ) + φ₀ ≠ z + L₀ := fun n heq => by
    have h1 := hpole_R n; rw [show z + L₀ - φ₀ - n = 0 by linarith, abs_zero] at h1; linarith
  have hgz_poles : ∀ n : ℤ, z - L₀ < (n : ℝ) + φ₀ → (n : ℝ) + φ₀ < z + L₀ →
      0 ≤ (gz (((n : ℝ) + φ₀ : ℝ) : ℂ)).re := fun n hlo _ => by
    rw [(hgz_real_eq hlo.le).1]
    exact mul_nonneg (gaussW_nonneg c _) (hhr hc_hr' hwf hT_hi (by linarith : (1 / 4 : ℝ) * gwZetaMin c ≤ (n : ℝ) + φ₀)).2
  -- Growth bound on rectangle
  set x : ℝ := xOfZeta c z
  obtain ⟨hx_gt, hcum_eq, _⟩ := xOfZeta_spec hc0 hz_pos
  have hx_pos : 0 < x := xiStar_pos.trans hx_gt
  have hgz_rect_growth : ∀ {ζ : ℂ}, ζ ∈ (Icc (z - L₀) (z + L₀)) ×ℂ (Icc 0 H) →
      ‖gwBoasH prob c g ζ‖ ≤ C_hg * c ^ 2 * (8 * (1 + x) ^ 6) * Real.exp (2 * π * |ζ.im|) := fun {ζ} hζ => by
    have hre_ge : (3 / 8 : ℝ) * gwZetaMin c ≤ ζ.re := by linarith [h_re_min, hζ.1.1]
    have him_le : |ζ.im| ≤ 2 * Real.log c := abs_le.mpr ⟨by linarith [hζ.2.1, hH_pos], hζ.2.2⟩
    have hg := (h_growth hc_hg' hwf.1 hM_pos hre_ge him_le).2
    have h_poly : ‖1 + ζ / (c : ℂ)‖ ^ 3 ≤ 8 * (1 + x) ^ 6 := by
      have hre_pos : 0 < ζ.re := by linarith [h_re_min, hζ.1.1]
      have hnorm_ζ : ‖ζ‖ ≤ z + L₀ + H :=
        (Complex.norm_le_abs_re_add_abs_im ζ).trans (add_le_add (by rw [abs_of_pos hre_pos]; exact hζ.1.2) him_le)
      have hz_ub : z ≤ (2 / 3 : ℝ) * c * x ^ 2 := by rw [← hcum_eq]; nlinarith [cumulN_le_sq hx_gt.le]
      have hLH_ub : L₀ + H ≤ c / 2 := by dsimp [H]; linarith [hL_hi, h8_le_c4]
      have h1ζ : ‖1 + ζ / (c : ℂ)‖ ≤ 2 * (1 + x) ^ 2 := by
        have htri : ‖1 + ζ / (c : ℂ)‖ ≤ 1 + ‖ζ‖ / c := by
          calc ‖(1 : ℂ) + ζ / (c : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖ζ / (c : ℂ)‖ := norm_add_le _ _
            _ = 1 + ‖ζ‖ / c := by rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
        have hdiv : ‖ζ‖ / c ≤ (2 / 3 : ℝ) * x ^ 2 + 1 / 2 := by
          rw [div_le_iff₀ hc0]; linarith
        nlinarith [sq_nonneg x]
      calc ‖1 + ζ / (c : ℂ)‖ ^ 3 ≤ (2 * (1 + x) ^ 2) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h1ζ 3
        _ = 8 * (1 + x) ^ 6 := by ring
    exact hg.trans (by gcongr)
  -- Top edge bound
  have hTop_bd : ‖boasTop gz φ₀ (z - L₀) (z + L₀) H‖ ≤
      C_top * Real.sqrt (Real.log c) * c ^ (3 - 4 * π) * (1 + x) ^ 6 := by
    let M_top : ℝ := (K_g * c / W_g) * (C_hg * c ^ 2 * (8 * (1 + x) ^ 6) * Real.exp (2 * π * H))
    have hM_top_spec : ∀ u : ℝ, z - L₀ ≤ u → u ≤ z + L₀ → ‖gz ((u : ℂ) + H * I)‖ ≤ M_top := fun u h1 h2 => by
      have hmem : (u : ℂ) + H * I ∈ (Icc (z - L₀) (z + L₀)) ×ℂ (Icc 0 H) := ⟨by simp [h1, h2], by simp [hH_pos.le]⟩
      have hgc_top : ‖gaussC ((u : ℂ) + H * I)‖ ≤ K_g * c / W_g := by
        dsimp [gaussC, K_g]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hW_pos),
          show ((u : ℂ) + H * I) - (z : ℂ) = (((u - z : ℝ) : ℂ) + (H : ℂ) * I) by push_cast; ring]
        have hgt : ‖Complex.exp (-(((u - z : ℝ) : ℂ) + (H : ℂ) * I) ^ 2 / (2 * (W_g : ℂ) ^ 2))‖ ≤ c :=
          (gauss_top_le (u - z) H W_g).trans_eq (by dsimp [H]; rw [hW_sq]; exact (gauss_window_exponents hc1).2.1)
        calc _ ≤ c / (Real.sqrt (2 * π) * W_g) := div_le_div_of_nonneg_right hgt (by positivity)
          _ = 1 / Real.sqrt (2 * π) * c / W_g := by ring
      dsimp [gz]; rw [norm_mul]
      exact mul_le_mul hgc_top (by simpa [abs_of_pos hH_pos] using hgz_rect_growth hmem) (norm_nonneg _) (by positivity)
    have htop := boasTop_norm_le gz φ₀ (z - L₀) (z + L₀) H M_top hab.le
      (by dsimp [H]; rwa [show -(2 * π * (2 * Real.log c)) = -(4 * π * Real.log c) by ring]) hM_top_spec
    have hexp_H_plus : Real.exp (2 * π * H) = c ^ (4 * π) := by dsimp [H]; rw [Real.rpow_def_of_pos hc0]; congr 1; ring
    have hexp_H_minus : Real.exp (-(4 * π * H)) = c ^ (-(8 * π)) := by dsimp [H]; rw [Real.rpow_def_of_pos hc0]; congr 1; ring
    have hpow_tot : c * c ^ 2 * c ^ (4 * π) * c ^ (-(8 * π)) = c ^ (3 - 4 * π) := by
      rw [show c * c ^ 2 = c ^ (3 : ℝ) by norm_cast; ring, ← Real.rpow_add hc0, ← Real.rpow_add hc0]; congr 1; ring
    have hlog_sqrt : Real.log c / W_g ≤ Real.sqrt (Real.log c) := by
      dsimp [W_g]; rw [Real.sqrt_mul zero_le_two, div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_pos.mpr hlog_pos))]
      have h12 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      calc Real.log c = Real.sqrt (Real.log c) * Real.sqrt (Real.log c) := (Real.mul_self_sqrt hlog_pos.le).symm
        _ ≤ Real.sqrt (Real.log c) * (Real.sqrt 2 * Real.sqrt (Real.log c)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.sqrt_nonneg _) h12) (Real.sqrt_nonneg _)
    calc ‖boasTop gz φ₀ (z - L₀) (z + L₀) H‖
        ≤ 2 * M_top * Real.exp (-(4 * π * H)) * ((z + L₀) - (z - L₀)) := htop
      _ ≤ 2 * M_top * Real.exp (-(4 * π * H)) * (18 * Real.log c) := by gcongr; linarith
      _ = 36 * K_g * C_hg * 8 * (Real.log c / W_g) * (c * c ^ 2 * c ^ (4 * π) * c ^ (-(8 * π))) * (1 + x) ^ 6 := by
          dsimp [M_top]; rw [hexp_H_plus, hexp_H_minus]; ring
      _ ≤ C_top * Real.sqrt (Real.log c) * c ^ (3 - 4 * π) * (1 + x) ^ 6 := by
          dsimp [C_top]; rw [hpow_tot]; gcongr
  -- Vertical edge bound
  have hVert_bd : ∀ {x₀ : ℝ}, (x₀ = z + L₀ ∨ x₀ = z - L₀) →
      (∀ n : ℤ, (1 / 8 : ℝ) ≤ |x₀ - φ₀ - n|) →
      ‖boasVert gz φ₀ x₀ H‖ ≤ C_vert * Real.sqrt (Real.log c) * c ^ (-13 : ℝ) * (1 + x) ^ 6 := fun {x₀} hx₀ hdist => by
    let C_v : ℝ := 3 * (K_g * c ^ (-15 : ℝ) / W_g) * (C_hg * c ^ 2 * (8 * (1 + x) ^ 6))
    have hCv_spec : ∀ y : ℝ, 0 ≤ y → y ≤ H → ‖gz ((x₀ : ℂ) + y * I) * boasK φ₀ ((x₀ : ℂ) + y * I)‖ ≤ C_v := fun y hy0 hyH => by
      have hx₀_mem : x₀ ∈ Icc (z - L₀) (z + L₀) := by rcases hx₀ with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      have hmem : (x₀ : ℂ) + y * I ∈ (Icc (z - L₀) (z + L₀)) ×ℂ (Icc 0 H) :=
        ⟨by simp [hx₀_mem.1, hx₀_mem.2], by simp [hy0, hyH]⟩
      have hgc_vert : ‖gaussC ((x₀ : ℂ) + y * I)‖ ≤ K_g * c ^ (-15 : ℝ) / W_g := by
        dsimp [gaussC, K_g]
        have h_abs : L₀ ≤ |x₀ - z| := by
          rcases hx₀ with rfl | rfl
          · rw [show z + L₀ - z = L₀ by ring, abs_of_pos hL_pos]
          · rw [show z - L₀ - z = -L₀ by ring, abs_neg, abs_of_pos hL_pos]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hW_pos),
          show ((x₀ : ℂ) + y * I) - (z : ℂ) = (((x₀ - z : ℝ) : ℂ) + (y : ℂ) * I) by push_cast; ring]
        have hgv_ub : Real.exp (-(L₀ ^ 2 - H ^ 2) / (2 * W_g ^ 2)) ≤ c ^ (-15 : ℝ) := by
          dsimp [H]; rw [hW_sq, neg_div]
          refine (Real.exp_le_exp.mpr ?_).trans_eq (gauss_window_exponents hc1).2.2
          have hsq : (8 * Real.log c) ^ 2 ≤ L₀ ^ 2 := pow_le_pow_left₀ (by positivity) hL_lo 2
          exact neg_le_neg (div_le_div_of_nonneg_right (by linarith) (by positivity))
        have hgv := (gauss_vert_le (x₀ - z) y H L₀ W_g hyH hy0 h_abs hL_pos.le).trans hgv_ub
        calc _ ≤ c ^ (-15 : ℝ) / (Real.sqrt (2 * π) * W_g) := div_le_div_of_nonneg_right hgv (by positivity)
          _ = 1 / Real.sqrt (2 * π) * c ^ (-15 : ℝ) / W_g := by ring
      have hHy := hgz_rect_growth hmem
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, abs_of_nonneg hy0] at hHy
      have hKy := boasK_vert_norm_le φ₀ x₀ y hy0 hdist
      have hexp_cancel : Real.exp (2 * π * y) * Real.exp (-(4 * π * y)) ≤ 1 := by
        rw [← Real.exp_add, show 2 * π * y + -(4 * π * y) = -(2 * π * y) by ring]
        exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      rw [norm_mul, norm_mul]
      calc ‖gaussC ((x₀ : ℂ) + y * I)‖ * ‖gwBoasH prob c g ((x₀ : ℂ) + y * I)‖ * ‖boasK φ₀ ((x₀ : ℂ) + y * I)‖
          ≤ (K_g * c ^ (-15 : ℝ) / W_g) * (C_hg * c ^ 2 * (8 * (1 + x) ^ 6) * Real.exp (2 * π * y)) *
              (3 * Real.exp (-(4 * π * y))) := by gcongr
        _ = C_v * (Real.exp (2 * π * y) * Real.exp (-(4 * π * y))) := by dsimp [C_v]; ring
        _ ≤ C_v * 1 := by gcongr
        _ = C_v := mul_one _
    have hH_div : H / W_g ≤ 2 * Real.sqrt (Real.log c) := by
      dsimp [H, W_g]
      have hw_sq := Real.mul_self_sqrt (by positivity : 0 ≤ 2 * Real.log c)
      conv_lhs => lhs; rw [← hw_sq]
      rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by positivity)).ne', Real.sqrt_mul zero_le_two]
      have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      gcongr
    have hpow_v : c ^ (-15 : ℝ) * c ^ 2 = c ^ (-13 : ℝ) := by
      rw [show c ^ (2 : ℕ) = c ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hc0]; norm_num
    calc ‖boasVert gz φ₀ x₀ H‖ ≤ C_v * H := boasVert_norm_le gz φ₀ x₀ H C_v hH_pos.le hCv_spec
      _ = 3 * K_g * C_hg * 8 * (H / W_g) * (c ^ (-15 : ℝ) * c ^ 2) * (1 + x) ^ 6 := by dsimp [C_v]; ring
      _ ≤ 3 * K_g * C_hg * 8 * (2 * Real.sqrt (Real.log c)) * c ^ (-13 : ℝ) * (1 + x) ^ 6 := by rw [hpow_v]; gcongr
      _ = C_vert * Real.sqrt (Real.log c) * c ^ (-13 : ℝ) * (1 + x) ^ 6 := by dsimp [C_vert]; ring
  have hRight_bd := hVert_bd (Or.inl rfl) hpole_R
  have hLeft_bd := hVert_bd (Or.inr rfl) hpole_L
  have hlocal := boas_local_lower gz φ₀ (z - L₀) (z + L₀) H hab hH_pos hU_open hgz_diff
    hrect_sub_U hgz_real ha_ne hb_ne hgz_poles
  have hosc_eq : ∫ ζ in (z - L₀)..(z + L₀), (gz (ζ : ℂ)).re * (1 + 2 * Real.cos (2 * π * (ζ - φ₀))) =
      ∫ ζ in (z - L₀)..(z + L₀),
        gaussW c (z - ζ) * (gwBoasH prob c g (ζ : ℂ)).re * (1 + 2 * Real.cos (2 * π * (ζ - φ₀))) :=
    intervalIntegral.integral_congr fun ζ hζ => by rw [uIcc_of_le hab.le] at hζ; rw [(hgz_real_eq hζ.1).1]
  rw [hosc_eq] at hlocal
  set W₀ : ℝ := lowerWeps (c ^ (-2 : ℝ)) (lowerY x)
  have hW₀_mem : W₀ ∈ Icc (0 : ℝ) 1 := lowerWeps_mem_Icc (Real.rpow_nonneg hc0.le (-2)) hx_gt
  have hPζ_nn : 0 ≤ gwPζ prob hw c R z := by
    obtain ⟨_, hP_spec, _⟩ := hPζ_props hc_P' hR
    exact (hP_spec (by linarith : gwZetaMin c / 2 ≤ z)).1.le
  have h_gaussH_int : IntervalIntegrable (fun ζ => gaussW c (z - ζ) * (gwBoasH prob c g (ζ : ℂ)).re)
      volume (z - L₀) (z + L₀) := by
    have hg_c : ContinuousOn (fun ζ => gaussW c (z - ζ)) (Icc (z - L₀) (z + L₀)) := by unfold gaussW; fun_prop
    have hH_c : ContinuousOn (fun ζ : ℝ => (gwBoasH prob c g (ζ : ℂ)).re) (Icc (z - L₀) (z + L₀)) :=
      Complex.continuous_re.comp_continuousOn ((hdiff_H hc_dh' hwf.1).continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun ζ hζ => hU_sub (hrect_sub_U ⟨hζ, ⟨le_rfl, hH_pos.le⟩⟩))
    exact (hg_c.mul hH_c).intervalIntegrable_of_Icc hab.le
  have h_osc_int : IntervalIntegrable
      (fun ζ => gaussW c (z - ζ) * (gwBoasH prob c g (ζ : ℂ)).re * (1 + 2 * Real.cos (2 * π * (ζ - φ₀))))
      volume (z - L₀) (z + L₀) :=
    h_gaussH_int.mul_continuousOn (by fun_prop : Continuous fun ζ : ℝ => 1 + 2 * Real.cos (2 * π * (ζ - φ₀))).continuousOn
  have hfrozen_eq : gwBoasFrozenInt prob hw c R (fun ζ => (gwBoasH prob c g (ζ : ℂ)).re) z =
      gwPζ prob hw c R z * ((1 - W₀) * (∫ ζ in (z - L₀)..(z + L₀), gaussW c (z - ζ) * (gwBoasH prob c g (ζ : ℂ)).re) +
        W₀ * (∫ ζ in (z - L₀)..(z + L₀),
          gaussW c (z - ζ) * (gwBoasH prob c g (ζ : ℂ)).re * (1 + 2 * Real.cos (2 * π * (ζ - φ₀))))) := by
    unfold gwBoasFrozenInt; dsimp [L₀, φ₀, W₀, x]
    rw [← intervalIntegral.integral_const_mul (1 - lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c z))),
      ← intervalIntegral.integral_const_mul (lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c z))),
      ← intervalIntegral.integral_add (h_gaussH_int.const_mul _) (h_osc_int.const_mul _),
      ← intervalIntegral.integral_const_mul (gwPζ prob hw c R z)]
    refine intervalIntegral.integral_congr fun ζ _ => ?_
    rw [gwBoasA_eq_cos prob hw c R ζ z hz_pos]; ring
  have h_sub_nn : 0 ≤ gwPζ prob hw c R z * ((1 - W₀) * ∫ ζ in (z - L₀)..(z + L₀),
      gaussW c (z - ζ) * (gwBoasH prob c g (ζ : ℂ)).re) :=
    mul_nonneg hPζ_nn (mul_nonneg (by linarith [hW₀_mem.2])
      (intervalIntegral.integral_nonneg hab.le fun ζ hζ =>
        mul_nonneg (gaussW_nonneg c _) (hhr hc_hr' hwf hT_hi (by linarith [h_re_min, hζ.1])).2))
  have hEdge_tot : ‖boasTop gz φ₀ (z - L₀) (z + L₀) H‖ +
      ‖boasVert gz φ₀ (z + L₀) H‖ + ‖boasVert gz φ₀ (z - L₀) H‖ ≤
      (C_top + 2 * C_vert) * Real.sqrt (Real.log c) * (c ^ (3 - 4 * π) + c ^ (-13 : ℝ)) * (1 + x) ^ 6 := by
    have h1 : C_top * Real.sqrt (Real.log c) * c ^ (3 - 4 * π) * (1 + x) ^ 6 ≤
        C_top * Real.sqrt (Real.log c) * (c ^ (3 - 4 * π) + c ^ (-13 : ℝ)) * (1 + x) ^ 6 := by
      gcongr; linarith [Real.rpow_nonneg hc0.le (-13 : ℝ)]
    have h2 : 2 * C_vert * Real.sqrt (Real.log c) * c ^ (-13 : ℝ) * (1 + x) ^ 6 ≤
        2 * C_vert * Real.sqrt (Real.log c) * (c ^ (3 - 4 * π) + c ^ (-13 : ℝ)) * (1 + x) ^ 6 := by
      gcongr; linarith [Real.rpow_nonneg hc0.le (3 - 4 * π)]
    linarith [add_le_add (add_le_add hTop_bd hRight_bd) hLeft_bd]
  have hW_decay : W₀ ≤ 128 * c ^ (4 : ℝ) * Real.exp (-(2 * π * x)) := lowerWeps_exp_decay hc1.le hx_gt
  have h_edge_mul : gwPζ prob hw c R z * (W₀ * (2 * (‖boasTop gz φ₀ (z - L₀) (z + L₀) H‖ +
        ‖boasVert gz φ₀ (z + L₀) H‖ + ‖boasVert gz φ₀ (z - L₀) H‖))) ≤
      C_L * Real.sqrt (Real.log c) * (c ^ (3 - 4 * π) + c ^ (-13 : ℝ)) * c ^ (4 : ℝ) *
        gwPζ prob hw c R z * (1 + x) ^ 6 * Real.exp (-(2 * π * x)) := by
    calc gwPζ prob hw c R z * (W₀ * (2 * (‖boasTop gz φ₀ (z - L₀) (z + L₀) H‖ +
            ‖boasVert gz φ₀ (z + L₀) H‖ + ‖boasVert gz φ₀ (z - L₀) H‖)))
        ≤ gwPζ prob hw c R z * ((128 * c ^ (4 : ℝ) * Real.exp (-(2 * π * x))) *
            (2 * ((C_top + 2 * C_vert) * Real.sqrt (Real.log c) *
              (c ^ (3 - 4 * π) + c ^ (-13 : ℝ)) * (1 + x) ^ 6))) := by gcongr
      _ = C_L * Real.sqrt (Real.log c) * (c ^ (3 - 4 * π) + c ^ (-13 : ℝ)) * c ^ (4 : ℝ) *
            gwPζ prob hw c R z * (1 + x) ^ 6 * Real.exp (-(2 * π * x)) := by dsimp [C_L]; ring
  rw [hfrozen_eq]
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlocal hW₀_mem.1) hPζ_nn
  linarith

/-! ### 3. Main theorem: `generalWeight_mesoscopicBoas` (`cts:boas`, `ctu:s4`, Step A8) -/

/-- **Step A8 (`generalWeight_mesoscopicBoas`, `cts:boas`, `ctu:s4`)**:
discharges `MesoscopicBoasInput` for every `prob : FixedWeightProblem` (`hw : 1 ≤ prob.w`),
with canonical outer function `GoutWA prob.w (nullAmp prob)` and shifted Airy chart
`(gwPhi, gwUhat)` at mesoscopic cutoff `v₀ = c^{1/3}` and radius `R ∈ MesoscopicRadiusRange c`. -/
theorem generalWeight_mesoscopicBoas (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    MesoscopicBoasInput prob (GoutWA prob.w (nullAmp prob))
      (gwPhi prob.w hw (jetAmplitude_nullAmp prob)) (gwUhat prob.w hw (jetAmplitude_nullAmp prob)) := by
  obtain ⟨c_L, C_L, hcL, hCL, hLocal⟩ := gwBoas_local_frozen_lower prob hw
  obtain ⟨c_F, C_F, hcF, hCF, hFreeze⟩ := gwBoas_freezing_estimate prob hw
  obtain ⟨c_B, K_B, hcB, hKB, hBridge⟩ := gwBoas_zeta_to_band prob hw
  obtain ⟨c_T, hcT, hT⟩ := gwTaperWζ_properties prob hw
  obtain ⟨c_hr, hchr, hhr⟩ := gwBoasH_ofReal_nonneg prob
  obtain ⟨c_dh, _, hdiff_H⟩ := differentiableOn_gwBoasH prob
  obtain ⟨hint_exp, hval_exp⟩ := integral_exp_poly_decay_gen (prob.w + 6)
  let I_exp : ℝ := (2 : ℝ) ^ (prob.w + 6) * (1 + (Nat.factorial (prob.w + 6) : ℝ) / π ^ (prob.w + 6)) / π
  let C_cont : ℝ := C_L * ((2 : ℝ) ^ (prob.w - 1) / (Real.sqrt 3 * π)) * I_exp
  -- Show `c^{9/2} * √(log c) * (c^{3 - 4π} + c^{-13}) ≤ c^{-1}` eventually
  have hev_cont : ∀ᶠ c : ℝ in atTop,
      Real.sqrt (Real.log c) * (c ^ (3 - 4 * π) + c ^ (-13 : ℝ)) * c ^ (4 : ℝ) * Real.sqrt c ≤ c ^ (-1 : ℝ) := by
    have hpow : Tendsto (fun c : ℝ => c ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [eventually_ge_atTop (16 : ℝ), hpow.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with c hc16 hm12
    have hc0 : 0 < c := by linarith
    have hc1 : 1 ≤ c := by linarith
    have hlog_le : Real.sqrt (Real.log c) ≤ c ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt ((Real.log_le_sub_one_of_pos hc0).trans (by linarith))
    have hpi : 3 - 4 * π ≤ -9 := by linarith [Real.pi_gt_three]
    have hp1 : c ^ (3 - 4 * π) ≤ c ^ (-9 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 hpi
    have hp2 : c ^ (-13 : ℝ) ≤ c ^ (-9 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have hcomb : c ^ (1 / 2 : ℝ) * (2 * c ^ (-9 : ℝ)) * c ^ (4 : ℝ) * Real.sqrt c = 2 * c ^ (-4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc c ^ (1 / 2 : ℝ) * (2 * c ^ (-9 : ℝ)) * c ^ (4 : ℝ) * c ^ (1 / 2 : ℝ)
          = 2 * (c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) * c ^ (4 : ℝ) * c ^ (-9 : ℝ)) := by ring
        _ = 2 * c ^ (-4 : ℝ) := by rw [← Real.rpow_add hc0, ← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
    have h2m4 : 2 * c ^ (-4 : ℝ) ≤ c ^ (-1 : ℝ) := by
      have h1 : c ^ (-4 : ℝ) = c ^ (-3 : ℝ) * c ^ (-1 : ℝ) := by rw [← Real.rpow_add hc0]; norm_num
      have h2 : c ^ (-3 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      rw [h1, ← mul_assoc]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hc0.le _) (by linarith)
    calc Real.sqrt (Real.log c) * (c ^ (3 - 4 * π) + c ^ (-13 : ℝ)) * c ^ (4 : ℝ) * Real.sqrt c
        ≤ c ^ (1 / 2 : ℝ) * (2 * c ^ (-9 : ℝ)) * c ^ (4 : ℝ) * Real.sqrt c := by gcongr; linarith
      _ = 2 * c ^ (-4 : ℝ) := hcomb
      _ ≤ c ^ (-1 : ℝ) := h2m4
  -- Total lower bound error is `≤ C_tot * c^{-1/2} * log c = o(c^{-1/3})`
  let C_tot : ℝ := C_cont + 2 * C_F + 10 * K_B
  intro η hη
  have hev_eta : ∀ᶠ c : ℝ in atTop, C_tot * (c ^ (-(1 / 2 : ℝ)) * Real.log c) ≤ η * c ^ (-(1 / 3 : ℝ)) := by
    have ht : Tendsto (fun c : ℝ => C_tot * (c ^ (-(1 / 6 : ℝ)) * Real.log c)) atTop (𝓝 0) := by
      have h1 : ∀ᶠ c : ℝ in atTop,
          0 ≤ C_tot * (c ^ (-(1 / 6 : ℝ)) * Real.log c) ∧
          C_tot * (c ^ (-(1 / 6 : ℝ)) * Real.log c) ≤ C_tot * 12 * c ^ (-(1 / 12 : ℝ)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
        have hc0 : 0 < c := by linarith
        have hlog : Real.log c ≤ 12 * c ^ (1 / 12 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hc0 (1 / 12 : ℝ))
          rw [Real.log_rpow hc0] at h; linarith
        have hCtot_nn : 0 ≤ C_tot := by dsimp [C_tot, C_cont, I_exp]; positivity
        refine ⟨mul_nonneg hCtot_nn (mul_nonneg (Real.rpow_nonneg hc0.le _) (Real.log_nonneg hc1)), ?_⟩
        have hpow : c ^ (-(1 / 6 : ℝ)) * c ^ (1 / 12 : ℝ) = c ^ (-(1 / 12 : ℝ)) := by
          rw [← Real.rpow_add hc0]; norm_num
        calc C_tot * (c ^ (-(1 / 6 : ℝ)) * Real.log c)
            ≤ C_tot * (c ^ (-(1 / 6 : ℝ)) * (12 * c ^ (1 / 12 : ℝ))) := by gcongr
          _ = C_tot * 12 * (c ^ (-(1 / 6 : ℝ)) * c ^ (1 / 12 : ℝ)) := by ring
          _ = C_tot * 12 * c ^ (-(1 / 12 : ℝ)) := by rw [hpow]
      have h0 : Tendsto (fun c : ℝ => C_tot * 12 * c ^ (-(1 / 12 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).const_mul (C_tot * 12)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.mono h1 fun _ h => h.1) (Eventually.mono h1 fun _ h => h.2)
    filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (Iic_mem_nhds hη)] with c hc0 hle
    have hpow : c ^ (-(1 / 2 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    rw [hpow]
    calc C_tot * (c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * Real.log c)
        = (C_tot * (c ^ (-(1 / 6 : ℝ)) * Real.log c)) * c ^ (-(1 / 3 : ℝ)) := by ring
      _ ≤ η * c ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hc0.le _)
  filter_upwards [eventually_ge_atTop (max (max c_L c_F) (max (max c_B c_T) (max c_hr c_dh))),
    hev_cont, hev_eta] with c hc hcont_pow heta_le
  intro T g hwf hT_hi N R _ hR
  have hcL' : c_L ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcF' : c_F ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcB' : c_B ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hc))
  have hcT' : c_T ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hc))
  have hchr' : c_hr ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hcdh' : c_dh ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hc10 : 10000 ≤ c := (le_max_left _ _).trans (hcL.trans hcL')
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hlog1 : 1 ≤ Real.log c := by rw [Real.le_log_iff_exp_le hc0]; linarith [Real.exp_one_lt_d9]
  let h : ℝ → ℝ := fun ζ => (gwBoasH prob c g (ζ : ℂ)).re
  -- Step 1: Bridge `mesoscopicBand` to `∫_{gwZetaMin c}^∞ gwBoasA ζ ζ * h ζ`
  obtain ⟨hPh_int, hPh_mass, hearly_mass, hbridge_err⟩ := hBridge hcB' hwf hT_hi hR
  -- Step 2: Global freezing estimate
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Ici (gwZetaMin c))) :=
    (Complex.continuous_re.comp_continuousOn ((hdiff_H hcdh' hwf.1).continuousOn.comp
      (Complex.continuous_ofReal.continuousOn : ContinuousOn (fun ζ : ℝ => (ζ : ℂ)) (Ici (gwZetaMin c)))
      fun ζ hζ =>
        mem_zetaStrip_of_log_im hc10 (by simpa using (gwZetaMin_pos hc0).trans_le hζ)
          (by simp; exact Real.log_nonneg hc1))).aestronglyMeasurable measurableSet_Ici
  have hh_nn : ∀ {ζ : ℝ}, gwZetaMin c ≤ ζ → 0 ≤ h ζ := fun {ζ} hζ =>
    (hhr hchr' hwf hT_hi (by linarith [gwZetaMin_pos hc0])).2
  obtain ⟨hFrozen_int, hFreeze_err⟩ := hFreeze hcF' hR hh_meas hh_nn hPh_int
  -- Step 3: Integrate the local Boas lower bound over `z ∈ Ici (gwZetaStar c)`
  let E_fac : ℝ := C_L * Real.sqrt (Real.log c) * (c ^ (3 - 4 * π) + c ^ (-13 : ℝ)) * c ^ (4 : ℝ)
  have hEfac_nn : 0 ≤ E_fac := by dsimp [E_fac]; positivity
  -- Change of variables `x = xOfZeta c z` on `Ioi (gwZetaStar c)`
  have hζstar_pos : 0 < gwZetaStar c := by unfold gwZetaStar; linarith [gwZetaMin_pos hc0, hlog1]
  have hcov_deriv : ∀ z ∈ Ioi (gwZetaStar c), HasDerivWithinAt (xOfZeta c) (2 / (c * rhoU (xOfZeta c z))) (Ioi (gwZetaStar c)) z :=
    fun z hz => (hasDerivAt_xOfZeta hc0 (hζstar_pos.trans hz)).hasDerivWithinAt
  have hcov_inj : InjOn (xOfZeta c) (Ioi (gwZetaStar c)) :=
    (xOfZeta_strictMono hc0).injOn.mono (Ioi_subset_Ioi hζstar_pos.le)
  have hcov_img : xOfZeta c '' Ioi (gwZetaStar c) ⊆ Ioi xiStar := by
    rintro _ ⟨z, hz, rfl⟩; exact (xOfZeta_spec hc0 (hζstar_pos.trans hz)).1
  have hpull_int : IntegrableOn (fun z => (2 / (c * rhoU (xOfZeta c z))) *
      ((1 + xOfZeta c z) ^ (prob.w + 6) * Real.exp (-(2 * π * xOfZeta c z)))) (Ioi (gwZetaStar c)) := by
    have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hcov_deriv hcov_inj (g := fun x => (1 + x) ^ (prob.w + 6) * Real.exp (-(2 * π * x)))).mp
      (hint_exp.mono_set hcov_img)
    refine h1.congr_fun (fun z hz => ?_) measurableSet_Ioi
    have hρ_pos := rhoU_pos (xOfZeta_spec hc0 (hζstar_pos.trans hz)).1
    simp only [smul_eq_mul, abs_of_pos (div_pos two_pos (mul_pos hc0 hρ_pos))]
  -- Pointwise domination `gwPζ * (1 + x)^6 * exp(-2π x) ≤ ((2^{w-1} / (√3 π)) * √c) * (x'(z) * (1 + x)^{w+6} * exp(-2π x))`
  let fac_c : ℝ := (2 : ℝ) ^ (prob.w - 1) / (Real.sqrt 3 * π) * Real.sqrt c
  have hfac_nn : 0 ≤ fac_c := by dsimp [fac_c]; positivity
  obtain ⟨_, hW_bds, _, _⟩ := hT hcT' hR
  have hdom_pt : ∀ z ∈ Ioi (gwZetaStar c),
      gwPζ prob hw c R z * (1 + xOfZeta c z) ^ 6 * Real.exp (-(2 * π * xOfZeta c z)) ≤
      fac_c * ((2 / (c * rhoU (xOfZeta c z))) *
        ((1 + xOfZeta c z) ^ (prob.w + 6) * Real.exp (-(2 * π * xOfZeta c z)))) := fun z hz => by
    have hz_pos : 0 < z := hζstar_pos.trans hz
    have hz_h : gwZetaMin c / 2 ≤ z := by
      have hz1 : gwZetaStar c < z := hz; unfold gwZetaStar at hz1; linarith [gwZetaMin_pos hc0, hlog1]
    set x := xOfZeta c z
    have hx_gt := (xOfZeta_spec hc0 hz_pos).1
    have hx0 : 0 < x := xiStar_pos.trans hx_gt
    have hρ_pos := rhoU_pos hx_gt
    have hW_le1 := (hW_bds hz_h).2.2
    have hq_le1 : nullAmp prob x ≤ 1 := by
      unfold nullAmp FixedWeightProblem.nullPoly
      have hfac : ∀ l : Fin prob.m, 0 ≤ 1 - Real.exp (-4 * π * x) ^ prob.μ l ∧
          1 - Real.exp (-4 * π * x) ^ prob.μ l ≤ 1 := fun l => by
        have h1 : Real.exp (-4 * π * x) ^ prob.μ l < 1 :=
          Real.rpow_lt_one (Real.exp_pos (-4 * π * x)).le
            (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hx0])) (prob.hμ l)
        have h2 := Real.rpow_pos_of_pos (Real.exp_pos (-4 * π * x)) (prob.μ l)
        exact ⟨by linarith, by linarith⟩
      have hprod_ind : ∀ s : Finset (Fin prob.m),
          0 ≤ (∏ l ∈ s, (1 - Real.exp (-4 * π * x) ^ prob.μ l)) ∧
          (∏ l ∈ s, (1 - Real.exp (-4 * π * x) ^ prob.μ l)) ≤ 1 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact ⟨mul_nonneg (hfac a).1 ih.1,
            (mul_le_mul (hfac a).2 ih.2 ih.1 zero_le_one).trans_eq (one_mul 1)⟩
      exact (hprod_ind Finset.univ).2
    have hsqrt_le : Real.sqrt x ≤ 1 + x := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith [sq_nonneg x]⟩
    have hx_pow : x ^ (prob.w - 1) * (1 + x) ≤ (1 + x) ^ prob.w := by
      have h1 : x ^ (prob.w - 1) ≤ (1 + x) ^ (prob.w - 1) := pow_le_pow_left₀ hx0.le (by linarith) _
      calc x ^ (prob.w - 1) * (1 + x) ≤ (1 + x) ^ (prob.w - 1) * (1 + x) := by gcongr
        _ = (1 + x) ^ ((prob.w - 1) + 1) := (pow_succ (1 + x) (prob.w - 1)).symm
        _ = (1 + x) ^ prob.w := by rw [Nat.sub_add_cancel hw]
    have hP0_le : gwP0 prob c z ≤ fac_c * (2 / (c * rhoU x)) * (1 + x) ^ prob.w := by
      unfold gwP0; dsimp [fac_c]
      have hsqc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
      have hident : (2 : ℝ) ^ (prob.w - 1) / (Real.sqrt 3 * π) * Real.sqrt c * (2 / (c * rhoU x)) =
          (2 : ℝ) ^ (prob.w - 1) * (2 / (Real.sqrt 3 * π * Real.sqrt c * rhoU x)) := by
        field_simp [(Real.sqrt_pos.mpr hc0).ne', hc0.ne', hρ_pos.ne', Real.pi_pos.ne',
          (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        rw [Real.sq_sqrt hc0.le]
      rw [hident, mul_pow]
      calc (2 : ℝ) ^ (prob.w - 1) * x ^ (prob.w - 1) * nullAmp prob x *
              (2 * Real.sqrt x / (Real.sqrt 3 * π * Real.sqrt c * rhoU x))
          ≤ (2 : ℝ) ^ (prob.w - 1) * x ^ (prob.w - 1) * 1 *
              (2 * (1 + x) / (Real.sqrt 3 * π * Real.sqrt c * rhoU x)) := by gcongr
        _ = (2 : ℝ) ^ (prob.w - 1) * (2 / (Real.sqrt 3 * π * Real.sqrt c * rhoU x)) *
              (x ^ (prob.w - 1) * (1 + x)) := by ring
        _ ≤ (2 : ℝ) ^ (prob.w - 1) * (2 / (Real.sqrt 3 * π * Real.sqrt c * rhoU x)) *
              (1 + x) ^ prob.w := by gcongr
    have hPζ_le : gwPζ prob hw c R z ≤ gwP0 prob c z := by
      unfold gwPζ; exact mul_le_of_le_one_left (gwP0_pos prob hc0 hz_pos).le hW_le1
    have hpow_add : (1 + x) ^ prob.w * (1 + x) ^ 6 = (1 + x) ^ (prob.w + 6) := (pow_add (1 + x) prob.w 6).symm
    calc gwPζ prob hw c R z * (1 + x) ^ 6 * Real.exp (-(2 * π * x))
        ≤ (fac_c * (2 / (c * rhoU x)) * (1 + x) ^ prob.w) * (1 + x) ^ 6 * Real.exp (-(2 * π * x)) := by
          gcongr; exact hPζ_le.trans hP0_le
      _ = fac_c * ((2 / (c * rhoU x)) * (((1 + x) ^ prob.w * (1 + x) ^ 6) * Real.exp (-(2 * π * x)))) := by ring
      _ = fac_c * ((2 / (c * rhoU x)) * ((1 + x) ^ (prob.w + 6) * Real.exp (-(2 * π * x)))) := by rw [hpow_add]
  have hFrozen_lb : -(C_cont * c ^ (-1 : ℝ)) ≤ ∫ z in Ici (gwZetaStar c), gwBoasFrozenInt prob hw c R h z := by
    rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
    have hmono := setIntegral_mono_on ((hpull_int.const_mul (E_fac * fac_c)).neg)
      (hFrozen_int.congr_set_ae Ioi_ae_eq_Ici) measurableSet_Ioi fun z hz => by
        have hloc := hLocal hcL' hwf hT_hi hR (mem_Ioi.mp hz).le
        have hdom := mul_le_mul_of_nonneg_left (hdom_pt z hz) hEfac_nn
        have hrew : -(E_fac * fac_c * ((2 / (c * rhoU (xOfZeta c z))) *
              ((1 + xOfZeta c z) ^ (prob.w + 6) * Real.exp (-(2 * π * xOfZeta c z))))) ≤
            -(E_fac * (gwPζ prob hw c R z * (1 + xOfZeta c z) ^ 6 * Real.exp (-(2 * π * xOfZeta c z)))) := by
          linarith
        have hrew2 : E_fac * (gwPζ prob hw c R z * (1 + xOfZeta c z) ^ 6 * Real.exp (-(2 * π * xOfZeta c z))) =
            C_L * Real.sqrt (Real.log c) * (c ^ (3 - 4 * π) + c ^ (-13 : ℝ)) * c ^ (4 : ℝ) *
              gwPζ prob hw c R z * (1 + xOfZeta c z) ^ 6 * Real.exp (-(2 * π * xOfZeta c z)) := by
          dsimp [E_fac]; ring
        rw [hrew2] at hrew
        exact hrew.trans hloc
    simp only [Pi.neg_apply, MeasureTheory.integral_neg, MeasureTheory.integral_const_mul] at hmono
    have hpull_val : ∫ z in Ioi (gwZetaStar c), (2 / (c * rhoU (xOfZeta c z))) *
        ((1 + xOfZeta c z) ^ (prob.w + 6) * Real.exp (-(2 * π * xOfZeta c z))) ≤ I_exp := by
      have hcov_eq : ∫ z in Ioi (gwZetaStar c), (2 / (c * rhoU (xOfZeta c z))) *
          ((1 + xOfZeta c z) ^ (prob.w + 6) * Real.exp (-(2 * π * xOfZeta c z))) =
          ∫ x in xOfZeta c '' Ioi (gwZetaStar c), (1 + x) ^ (prob.w + 6) * Real.exp (-(2 * π * x)) := by
        rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hcov_deriv hcov_inj]
        refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
        have hρ_pos := rhoU_pos (xOfZeta_spec hc0 (hζstar_pos.trans hz)).1
        simp only [smul_eq_mul, abs_of_pos (div_pos two_pos (mul_pos hc0 hρ_pos))]
      rw [hcov_eq]
      exact (setIntegral_mono_set hint_exp
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
          mul_nonneg (pow_nonneg (by linarith [(mem_Ioi.mp hx).le, xiStar_pos]) _) (Real.exp_pos _).le)
        (Eventually.of_forall hcov_img)).trans hval_exp
    have hprod_le : E_fac * fac_c * I_exp ≤ C_cont * c ^ (-1 : ℝ) := by
      have heq : E_fac * fac_c * I_exp =
          C_cont * (Real.sqrt (Real.log c) * (c ^ (3 - 4 * π) + c ^ (-13 : ℝ)) * c ^ (4 : ℝ) * Real.sqrt c) := by
        dsimp [E_fac, fac_c, C_cont]; ring
      rw [heq]; exact mul_le_mul_of_nonneg_left hcont_pow (by dsimp [C_cont, I_exp]; positivity)
    have h1 : E_fac * fac_c * ∫ z in Ioi (gwZetaStar c), (2 / (c * rhoU (xOfZeta c z))) *
        ((1 + xOfZeta c z) ^ (prob.w + 6) * Real.exp (-(2 * π * xOfZeta c z))) ≤ C_cont * c ^ (-1 : ℝ) :=
      (mul_le_mul_of_nonneg_left hpull_val (mul_nonneg hEfac_nn hfac_nn)).trans hprod_le
    linarith
  -- Step 4: Combine all three bounds (`hFrozen_lb`, `hFreeze_err`, `hbridge_err`)
  have hc_m1_le : c ^ (-1 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) * Real.log c := by
    have h1 : c ^ (-1 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    nlinarith only [h1, hlog1, Real.rpow_nonneg hc0.le (-(1 / 2 : ℝ))]
  have hc_m2_le : c ^ (-2 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) * Real.log c := by
    have h1 : c ^ (-2 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    nlinarith only [h1, hlog1, Real.rpow_nonneg hc0.le (-(1 / 2 : ℝ))]
  have hfr_lo := (abs_le.mp hFreeze_err).2
  have hbr_lo := (abs_le.mp hbridge_err).2
  have hCcont_nn : 0 ≤ C_cont := by dsimp [C_cont, I_exp]; positivity
  have h1 : C_cont * c ^ (-1 : ℝ) ≤ C_cont * (c ^ (-(1 / 2 : ℝ)) * Real.log c) :=
    mul_le_mul_of_nonneg_left hc_m1_le hCcont_nn
  have h2 : C_F * (c ^ (-(1 / 2 : ℝ)) * Real.log c) * (∫ ζ in Ici (gwZetaMin c), gwPζ prob hw c R ζ * h ζ) ≤
      2 * C_F * (c ^ (-(1 / 2 : ℝ)) * Real.log c) := by
    have := mul_le_mul_of_nonneg_left hPh_mass
      (mul_nonneg hCF.le (mul_nonneg (Real.rpow_nonneg hc0.le (-(1 / 2 : ℝ))) (Real.log_nonneg hc1)))
    linarith
  have h3 : 9 * ∫ ζ in Icc (gwZetaMin c) (2 * gwZetaMin c), gwPζ prob hw c R ζ * h ζ ≤
      9 * K_B * (c ^ (-(1 / 2 : ℝ)) * Real.log c) := by
    have := mul_le_mul_of_nonneg_left hearly_mass (by norm_num : (0 : ℝ) ≤ 9)
    have h4 := mul_le_mul_of_nonneg_left hc_m2_le (by positivity : 0 ≤ 9 * K_B)
    linarith
  have h4 : K_B * c ^ (-1 : ℝ) ≤ K_B * (c ^ (-(1 / 2 : ℝ)) * Real.log c) :=
    mul_le_mul_of_nonneg_left hc_m1_le hKB.le
  have hCtot_eq : C_cont * (c ^ (-(1 / 2 : ℝ)) * Real.log c) +
      2 * C_F * (c ^ (-(1 / 2 : ℝ)) * Real.log c) +
      9 * K_B * (c ^ (-(1 / 2 : ℝ)) * Real.log c) +
      K_B * (c ^ (-(1 / 2 : ℝ)) * Real.log c) =
      C_tot * (c ^ (-(1 / 2 : ℝ)) * Real.log c) := by dsimp [C_tot]; ring
  linarith

end

end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_mesoscopicBoas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_mesoscopicBoas
