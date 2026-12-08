module

public import FormalResearch.ModularBootstrap.Rigidity.QuantAiryProfile
public import FormalResearch.ModularBootstrap.Blowup.NormLimitSVariable
public import FormalResearch.ModularBootstrap.FixedWeightTip.BlowupAndRigidity

/-!
# Analytic Langer-to-Linear Chart Map and `phiStar` Global Bounds (`bl:norm`(b))

Source: `CFT/modular_bootstrap/paper/blowup_limit.tex`, Lemma BL-N (`bl:norm`(b))
at `m₀ = 1`, `N = Ai`.

Provides the reusable analytic chart-transfer and model-tail ingredients for the quantitative normalization
(`QuantChartTransfer.lean`):
1. `normProfileS_airyExtremal_eq_phiStar_pt`, `airyProfile_global_c1_bounds`,
   `phiStar_tail_rpow_le`: identification `normProfileS airyExtremal = phiStar`, global `C¹(ℝ)`
   bounds on `airyProfile`, and quantitative `O(R^{-1/2})` `L¹` tail bound for `phiStar`.
2. `langerPhi`, `uOfTip`, `langerPhi_taylor_exists`, `tipRescaleW_eq_neg_deriv_uOfTip_mul_psiTilde`:
   the `c'`-independent analytic map `φ(z) = u_∞((ξ_* + z)² / 3)` (`φ(0) = 0`, `φ'(0) = -β`), its
   scaled map `uOfTip c' ζ = c'^{2/3} φ(ε ζ)`, quadratic Taylor and derivative Lipschitz bounds,
   and the exact complex holomorphic identity
   `tipRescaleW prob c' g ζ = -(deriv (uOfTip c') ζ) * psiTilde prob c' g (uOfTip c' ζ)`.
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

/-! ### Section 1: `phiStar` Global `C¹(ℝ)` Bounds and `O(R^{-1/2})` Tail -/

lemma normProfileS_airyExtremal_eq_phiStar_pt (s : ℂ) :
    normProfileS airyExtremal s = phiStar s := by
  unfold normProfileS phiStar localExtremalC
  rw [show normProfile airyExtremal = airyProfile from rfl,
    airyProfile_eq_div_two_LStar, div_eq_inv_mul]
  ring

/-- Global `C¹(ℝ)` bounds on `airyProfile`: both `‖airyProfile x‖` and `‖deriv airyProfile x‖`
are uniformly bounded on all of `ℝ` (`blowup_limit.tex`). -/
theorem airyProfile_global_c1_bounds :
    ∃ (H₀ H₁ : ℝ), 0 < H₀ ∧ 0 < H₁ ∧
      ∀ x : ℝ, ‖airyProfile (x : ℂ)‖ ≤ H₀ ∧ ‖deriv airyProfile (x : ℂ)‖ ≤ H₁ := by
  obtain ⟨K_ext, hK_pos, hK_ext⟩ := airyExtremal_real_decay
  have hL : 0 < LStar := LStar_pos
  have h2L : 0 < 2 * LStar := by positivity
  set H₀ : ℝ := K_ext / (2 * LStar)
  have hH₀_pos : 0 < H₀ := div_pos hK_pos h2L
  set H₁ : ℝ := max airySlopeSup ((30 + K_ext + 1) / (2 * LStar))
  have hH₁_pos : 0 < H₁ :=
    lt_of_lt_of_le (div_pos (by positivity) h2L) (le_max_right _ _)
  have hfun : airyProfile = fun z : ℂ => (((2 * LStar)⁻¹ : ℝ) : ℂ) * airyExtremal z := by
    ext z; rw [airyProfile_eq_div_two_LStar, div_eq_inv_mul]; push_cast; ring
  have hprod_id : ∀ z : ℂ, airyExtremal z * (z - (airyZero 1 : ℂ)) = -(airyAiC z ^ 2) := fun z => by
    unfold airyExtremal
    have hds := sub_smul_dslope airyAiC (airyZero 1 : ℂ) z
    rw [airyAiC_airyZero 1, sub_zero, smul_eq_mul] at hds
    linear_combination -(airyAiC z) * hds
  refine ⟨H₀, H₁, hH₀_pos, hH₁_pos, fun x => ?_⟩
  have hX1 : 1 ≤ 1 + |x| := by have := abs_nonneg x; linarith only [this]
  have hX_pos : 0 < 1 + |x| := lt_of_lt_of_le zero_lt_one hX1
  have hext_x : ‖airyExtremal (x : ℂ)‖ ≤ K_ext := by
    have h1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    exact (hK_ext x).trans (mul_le_of_le_one_right hK_pos.le h1)
  have hG0 : ‖airyProfile (x : ℂ)‖ ≤ H₀ := by
    rw [airyProfile_eq_div_two_LStar, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hL]
    exact div_le_div_of_nonneg_right hext_x h2L.le
  refine ⟨hG0, ?_⟩
  by_cases hx_near : |x - airyZero 1| ≤ 1
  · have hx_mem : x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1) :=
      ⟨by linarith only [(abs_le.mp hx_near).1], by linarith only [(abs_le.mp hx_near).2]⟩
    exact (norm_deriv_airyProfile_le_airySlopeSup hx_mem).trans (le_max_left _ _)
  · push Not at hx_near
    have hd_lhs : HasDerivAt (fun z : ℂ => airyExtremal z * (z - (airyZero 1 : ℂ)))
        (deriv airyExtremal (x : ℂ) * ((x : ℂ) - (airyZero 1 : ℂ)) +
          airyExtremal (x : ℂ) * 1) (x : ℂ) :=
      (differentiable_airyExtremal (x : ℂ)).hasDerivAt.mul
        ((hasDerivAt_id (x : ℂ)).sub_const (airyZero 1 : ℂ))
    have hd_rhs : HasDerivAt (fun z : ℂ => -(airyAiC z ^ 2))
        (-(((2 : ℕ) : ℂ) * airyAiC (x : ℂ) ^ (2 - 1) * deriv airyAiC (x : ℂ))) (x : ℂ) :=
      ((differentiable_airyAiC (x : ℂ)).hasDerivAt.pow 2).neg
    rw [funext hprod_id] at hd_lhs
    have hdeq := hd_lhs.unique hd_rhs
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at hdeq
    have hre_id : deriv airyExtremal (x : ℂ) * ((x : ℂ) - (airyZero 1 : ℂ)) =
        -(2 * airyAiC (x : ℂ) * deriv airyAiC (x : ℂ)) - airyExtremal (x : ℂ) := by
      linear_combination hdeq
    have hAi_sq : ‖airyAiC (x : ℂ)‖ ^ 2 ≤ 9 * (1 + |x|) ^ (-(1 / 2 : ℝ)) := by
      have h1 := airyAiC_norm_sq_le (x : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      have henv := airyEnv_ofReal_le_one x
      have hnn : 0 ≤ 9 * (1 + |x|) ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith only [h1, henv, hnn]
    have hdAi : ‖deriv airyAiC (x : ℂ)‖ ≤ 5 * (1 + |x|) ^ (1 / 4 : ℝ) := by
      have h1 := airyAiC_deriv_envelope (x : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      have hexp : Real.exp (-(2 / 3) * ((x : ℂ) ^ (3 / 2 : ℂ)).re) ≤ 1 := by
        have h := airyEnv_ofReal_le_one x
        unfold airyEnv at h
        have hp := Real.exp_pos (-(2 / 3) * ((x : ℂ) ^ (3 / 2 : ℂ)).re)
        have hsq : Real.exp (-(2 / 3) * ((x : ℂ) ^ (3 / 2 : ℂ)).re) ^ 2 =
            Real.exp (-(4 / 3) * ((x : ℂ) ^ (3 / 2 : ℂ)).re) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        nlinarith only [h, hp, hsq]
      exact (h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq (mul_one _)
    have hAi_prod : ‖airyAiC (x : ℂ)‖ * ‖deriv airyAiC (x : ℂ)‖ ≤ 15 := by
      have hd_sq : ‖deriv airyAiC (x : ℂ)‖ ^ 2 ≤ 25 * (1 + |x|) ^ (1 / 2 : ℝ) := by
        calc ‖deriv airyAiC (x : ℂ)‖ ^ 2
            ≤ (5 * (1 + |x|) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdAi 2
          _ = 25 * ((1 + |x|) ^ (1 / 4 : ℝ)) ^ 2 := by ring
          _ = 25 * (1 + |x|) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast ((1 + |x|) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hX_pos.le]
              norm_num
      have hp_sq : (‖airyAiC (x : ℂ)‖ * ‖deriv airyAiC (x : ℂ)‖) ^ 2 ≤ 15 ^ 2 := by
        rw [mul_pow]
        calc ‖airyAiC (x : ℂ)‖ ^ 2 * ‖deriv airyAiC (x : ℂ)‖ ^ 2
            ≤ (9 * (1 + |x|) ^ (-(1 / 2 : ℝ))) * (25 * (1 + |x|) ^ (1 / 2 : ℝ)) :=
              mul_le_mul hAi_sq hd_sq (sq_nonneg _) (by positivity)
          _ = 225 * ((1 + |x|) ^ (-(1 / 2 : ℝ)) * (1 + |x|) ^ (1 / 2 : ℝ)) := by ring
          _ = 15 ^ 2 := by rw [← Real.rpow_add hX_pos]; norm_num
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hp_sq
    have hd_ext : ‖deriv airyExtremal (x : ℂ)‖ ≤ 30 + K_ext := by
      have h1 : ‖deriv airyExtremal (x : ℂ)‖ * 1 ≤
          ‖deriv airyExtremal (x : ℂ)‖ * |x - airyZero 1| :=
        mul_le_mul_of_nonneg_left hx_near.le (norm_nonneg _)
      have h2 : ‖deriv airyExtremal (x : ℂ) * ((x : ℂ) - (airyZero 1 : ℂ))‖ =
          ‖deriv airyExtremal (x : ℂ)‖ * |x - airyZero 1| := by
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_one, ← h2, hre_id] at h1
      have h3 := norm_sub_le (-(2 * airyAiC (x : ℂ) * deriv airyAiC (x : ℂ)))
        (airyExtremal (x : ℂ))
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_ofNat] at h3
      linarith only [h1, h3, hAi_prod, hext_x]
    have hd_prof : deriv airyProfile (x : ℂ) =
        (((2 * LStar)⁻¹ : ℝ) : ℂ) * deriv airyExtremal (x : ℂ) := by
      have hd : HasDerivAt airyProfile
          ((((2 * LStar)⁻¹ : ℝ) : ℂ) * deriv airyExtremal (x : ℂ)) (x : ℂ) := by
        rw [hfun]; exact (differentiable_airyExtremal (x : ℂ)).hasDerivAt.const_mul _
      exact hd.deriv
    rw [hd_prof, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2L),
      ← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right (by linarith only [hd_ext]) h2L.le).trans (le_max_right _ _)

/-- Quantitative `O(R^{-1/2})` `L¹` tail bound for `phiStar` outside `[-R, R]` (`β⁻¹ ≤ R`,
`blowup_limit.tex`). -/
theorem phiStar_tail_rpow_le :
    ∃ K_φ : ℝ, 0 < K_φ ∧
      ∀ {R : ℝ}, (betaTip)⁻¹ ≤ R →
        1 - (∫ s in (-R)..R, ‖phiStar (s : ℂ)‖) ≤ K_φ * R ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨K_tail, hK_pos, h_tail⟩ := airyExtremal_tail_norm_le
  have hb : 0 < betaTip := betaTip_pos
  have hL : 0 < LStar := LStar_pos
  have h2L : 0 < 2 * LStar := by positivity
  obtain ⟨hext_mass, _⟩ := airyExtremal_mass_and_neg
  refine ⟨K_tail * betaTip ^ (-(1 / 2 : ℝ)) / (2 * LStar), by positivity, fun {R} hR => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (inv_pos.mpr hb) hR
  have hbR1 : 1 ≤ betaTip * R := by
    calc (1 : ℝ) = betaTip * (betaTip)⁻¹ := (mul_inv_cancel₀ hb.ne').symm
      _ ≤ betaTip * R := mul_le_mul_of_nonneg_left hR hb.le
  have hpt : ∀ s : ℝ, ‖phiStar (s : ℂ)‖ =
      ((2 * LStar)⁻¹ * betaTip) * ‖airyExtremal (((-betaTip) * s : ℝ) : ℂ)‖ := fun s => by
    rw [← normProfileS_airyExtremal_eq_phiStar_pt]
    unfold normProfileS
    rw [show normProfile airyExtremal = airyProfile from rfl,
      airyProfile_eq_div_two_LStar, norm_mul, norm_div, norm_mul, Complex.norm_real,
      Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hb, abs_of_pos hL]
    have hcast : -(betaTip : ℂ) * (s : ℂ) = (((-betaTip) * s : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u : ℝ => ‖airyExtremal (u : ℂ)‖)
      (neg_ne_zero.mpr hb.ne'),
    smul_eq_mul,
    show (-betaTip) * (-R) = betaTip * R by ring,
    show (-betaTip) * R = -(betaTip * R) by ring,
    intervalIntegral.integral_symm (-(betaTip * R)) (betaTip * R)]
  have hsimp : ((2 * LStar)⁻¹ * betaTip) *
      ((-betaTip)⁻¹ * -(∫ x in (-(betaTip * R))..(betaTip * R), ‖airyExtremal (x : ℂ)‖)) =
      (2 * LStar)⁻¹ * ∫ x in (-(betaTip * R))..(betaTip * R), ‖airyExtremal (x : ℂ)‖ := by
    field_simp [hb.ne', h2L.ne']
  rw [hsimp]
  have h1 : 1 - (2 * LStar)⁻¹ * ∫ x in (-(betaTip * R))..(betaTip * R), ‖airyExtremal (x : ℂ)‖ =
      (2 * LStar)⁻¹ *
        ((∫ x : ℝ, ‖airyExtremal (x : ℂ)‖) -
          ∫ x in (-(betaTip * R))..(betaTip * R), ‖airyExtremal (x : ℂ)‖) := by
    rw [hext_mass]; field_simp [h2L.ne']
  rw [h1]
  have ht := h_tail hbR1
  rw [Real.mul_rpow hb.le hR_pos.le] at ht
  calc (2 * LStar)⁻¹ *
        ((∫ x : ℝ, ‖airyExtremal (x : ℂ)‖) -
          ∫ x in (-(betaTip * R))..(betaTip * R), ‖airyExtremal (x : ℂ)‖)
      ≤ (2 * LStar)⁻¹ * (K_tail * (betaTip ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ = (K_tail * betaTip ^ (-(1 / 2 : ℝ)) / (2 * LStar)) * R ^ (-(1 / 2 : ℝ)) := by ring

/-! ### Section 2: `langerPhi`, `uOfTip`, Taylor Bounds, and Complex Holomorphic Identity -/

/-- `c'`-independent analytic map `φ(z) = u_∞((ξ_* + z)² / 3)` from the linear `b - ξ_*` variable
to the unscaled Langer variable (`φ(0) = 0`, `φ'(0) = -β`). -/
noncomputable def langerPhi (z : ℂ) : ℂ :=
  virasoroUInf (((xiStar : ℂ) + z) ^ 2 / (3 : ℂ))

/-- Scaled Langer map `u_{c'}(ζ) = c'^{2/3} φ(ε ζ)` from the linear `s`-variable (`b = ξ_* + ε ζ`)
to the Langer `u`-variable (`u_{c'}(ζ) = -β ζ + O(ε ζ²)`). -/
noncomputable def uOfTip (c' : ℝ) (ζ : ℂ) : ℂ :=
  ((c' ^ (2 / 3 : ℝ) : ℝ) : ℂ) * langerPhi (((tipEps c' : ℝ) : ℂ) * ζ)

private lemma cpow_half_sq_of_re_pos {w : ℂ} (hre : 0 < w.re) :
    (w ^ 2) ^ (1 / 2 : ℂ) = w := by
  have h1 : ((w ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = w ^ 2 := cpow_half_sq (w ^ 2)
  have hfac : ((w ^ 2) ^ (1 / 2 : ℂ) - w) * ((w ^ 2) ^ (1 / 2 : ℂ) + w) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hsum_re : ((w ^ 2) ^ (1 / 2 : ℂ) + w).re = 0 := by rw [hadd, Complex.zero_re]
    have hnn : 0 ≤ ((w ^ 2) ^ (1 / 2 : ℂ)).re := by
      by_cases hw0 : w ^ 2 = 0
      · simp [hw0]
      · rw [Complex.cpow_def_of_ne_zero hw0, Complex.exp_re]
        have him : (Complex.log (w ^ 2) * (1 / 2 : ℂ)).im = (w ^ 2).arg / 2 := by
          rw [Complex.mul_im, Complex.log_im, show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
            show (1 / 2 : ℂ).im = 0 by norm_num, mul_zero, zero_add]
          ring
        rw [him]
        exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
          ⟨by have := Complex.neg_pi_lt_arg (w ^ 2); linarith only [this],
           by have := Complex.arg_le_pi (w ^ 2); linarith only [this]⟩)
    rw [Complex.add_re] at hsum_re
    linarith only [hsum_re, hnn, hre]

/-- Existence of universal `(r_φ, M_φ)` for `langerPhi`: analyticity on `ball 0 (2 r_φ)`,
inversion identities `virasoroXiInf (langerPhi z) = (ξ_* + z)² / 3` and
`virasoroBOfXi ((ξ_* + z)² / 3) = ξ_* + z`, real symmetry, and Taylor / derivative bounds
`‖langerPhi z + β z‖ ≤ M_φ ‖z‖²`, `‖deriv langerPhi z + β‖ ≤ M_φ ‖z‖` on `closedBall 0 r_φ`. -/
theorem langerPhi_taylor_exists :
    ∃ (r_φ M_φ : ℝ), 0 < r_φ ∧ r_φ ≤ min (xiStar / 2) (1 / 2) ∧ 0 < M_φ ∧
      AnalyticOnNhd ℂ langerPhi (ball (0 : ℂ) (2 * r_φ)) ∧
      langerPhi 0 = 0 ∧
      deriv langerPhi 0 = -(betaTip : ℂ) ∧
      (∀ z ∈ ball (0 : ℂ) (2 * r_φ),
        langerPhi z ∈ ball (0 : ℂ) virasoroRUInf ∧
        virasoroXiInf (langerPhi z) = ((xiStar : ℂ) + z) ^ 2 / (3 : ℂ) ∧
        virasoroBOfXi (((xiStar : ℂ) + z) ^ 2 / (3 : ℂ)) = (xiStar : ℂ) + z) ∧
      (∀ x : ℝ, |x| < 2 * r_φ → (langerPhi (x : ℂ)).im = 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) r_φ,
        ‖langerPhi z + (betaTip : ℂ) * z‖ ≤ M_φ * ‖z‖ ^ 2 ∧
        ‖deriv langerPhi z + (betaTip : ℂ)‖ ≤ M_φ * ‖z‖) := by
  have hξ_pos : 0 < xiStar := xiStar_pos
  have hb_pos : 0 < betaTip := betaTip_pos
  have hr_xi : 0 < virasoroRXiInf := virasoroRXiInf_pos
  have hr_u : 0 < virasoroRUInf := virasoroRUInf_pos
  set r₀ : ℝ := min (xiStar / 2) (virasoroRXiInf / (3 * xiStar))
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hξ_pos) (div_pos hr_xi (by positivity))
  let qMap : ℂ → ℂ := fun z => ((xiStar : ℂ) + z) ^ 2 / (3 : ℂ)
  have hq_mem : ∀ z ∈ ball (0 : ℂ) r₀, qMap z ∈ ball (xiBar : ℂ) virasoroRXiInf := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    have hz_xi : ‖z‖ < xiStar / 2 := hz.trans_le (min_le_left _ _)
    have hz_r : ‖z‖ < virasoroRXiInf / (3 * xiStar) := hz.trans_le (min_le_right _ _)
    rw [mem_ball, dist_eq_norm]
    have hid : qMap z - (xiBar : ℂ) = z * (2 * (xiStar : ℂ) + z) / (3 : ℂ) := by
      dsimp [qMap]; unfold xiBar; push_cast; ring
    rw [hid, norm_div, norm_mul, Complex.norm_ofNat]
    have h2z : ‖2 * (xiStar : ℂ) + z‖ ≤ 3 * xiStar := by
      have h1 := norm_add_le (2 * (xiStar : ℂ)) z
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hξ_pos] at h1
      linarith only [h1, hz_xi, hξ_pos]
    calc ‖z‖ * ‖2 * (xiStar : ℂ) + z‖ / 3
        ≤ ‖z‖ * (3 * xiStar) / 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2z (norm_nonneg _)) (by norm_num)
      _ = ‖z‖ * xiStar := by ring
      _ < (virasoroRXiInf / (3 * xiStar)) * xiStar := mul_lt_mul_of_pos_right hz_r hξ_pos
      _ = virasoroRXiInf / 3 := by field_simp [hξ_pos.ne']
      _ < virasoroRXiInf := by linarith only [hr_xi]
  have hq_an : AnalyticOnNhd ℂ qMap univ :=
    (analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
      ((((differentiable_const _).add differentiable_id).pow 2).div_const _).differentiableOn
  have hφ_an0 : AnalyticOnNhd ℂ langerPhi (ball (0 : ℂ) r₀) := fun z hz =>
    (virasoroUInf_an (qMap z) (hq_mem z hz)).comp (hq_an z (mem_univ z))
  have hφ0 : langerPhi 0 = 0 := by
    unfold langerPhi
    have h0 : (((xiStar : ℂ) + 0) ^ 2 / (3 : ℂ)) = (xiBar : ℂ) := by
      unfold xiBar; push_cast; ring
    rw [h0, virasoroUInf_xiBar]
  have hφ_deriv0 : deriv langerPhi 0 = -(betaTip : ℂ) := by
    have hd_q : HasDerivAt qMap (2 * (xiStar : ℂ) / (3 : ℂ)) 0 := by
      have h1 := (((hasDerivAt_id (0 : ℂ)).const_add (xiStar : ℂ)).pow 2).div_const (3 : ℂ)
      refine h1.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq]
      ring
    have hq0 : qMap 0 = (xiBar : ℂ) := by dsimp [qMap]; unfold xiBar; push_cast; ring
    have hd_u : HasDerivAt virasoroUInf (-(1 / (cStar : ℂ))) (qMap 0) := by
      rw [hq0]; exact virasoroUInf_hasDerivAt_xiBar
    have hd_comp : HasDerivAt langerPhi (-(1 / (cStar : ℂ)) * (2 * (xiStar : ℂ) / (3 : ℂ))) 0 :=
      hd_u.comp 0 hd_q
    rw [hd_comp.deriv]
    unfold cStar
    have hxi_ne : (xiStar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ_pos.ne'
    have hbt_ne : (betaTip : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
    push_cast
    field_simp [hxi_ne, hbt_ne]
  have hcont0 : ContinuousAt langerPhi 0 := (hφ_an0 0 (mem_ball_self hr₀_pos)).continuousAt
  have hev_u : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) r₀ ∧ langerPhi z ∈ ball (0 : ℂ) virasoroRUInf := by
    refine Filter.Eventually.and (Metric.ball_mem_nhds 0 hr₀_pos) ?_
    rw [ContinuousAt, hφ0] at hcont0
    exact hcont0 (Metric.ball_mem_nhds 0 hr_u)
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := Metric.eventually_nhds_iff_ball.mp hev_u
  set r_φ : ℝ := min (r₀ / 3) (min (δ_u / 3) (min (xiStar / 2) (1 / 2)))
  have hr_φ_pos : 0 < r_φ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (half_pos hξ_pos) (by norm_num)))
  have h2r_lt_r0 : 2 * r_φ < r₀ := by
    have := min_le_left (r₀ / 3) (min (δ_u / 3) (min (xiStar / 2) (1 / 2)))
    linarith only [this, hr₀_pos]
  have h2r_lt_δu : 2 * r_φ < δ_u := by
    have hle : r_φ ≤ δ_u / 3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hle, hδ_u_pos]
  have hr_φ_le : r_φ ≤ min (xiStar / 2) (1 / 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hφ_an : AnalyticOnNhd ℂ langerPhi (ball (0 : ℂ) (2 * r_φ)) :=
    hφ_an0.mono (ball_subset_ball h2r_lt_r0.le)
  -- Bound second derivative of `langerPhi` on `closedBall 0 r_φ ⊂ ball 0 (2 * r_φ)`
  have hφ2_an : AnalyticOnNhd ℂ (deriv (deriv langerPhi)) (ball (0 : ℂ) (2 * r_φ)) :=
    hφ_an.deriv.deriv
  obtain ⟨M_raw, hM_raw⟩ :=
    (isCompact_closedBall (0 : ℂ) r_φ).exists_bound_of_continuousOn
      (hφ2_an.continuousOn.mono (closedBall_subset_ball (by linarith only [hr_φ_pos])))
  set M_φ : ℝ := max M_raw 1
  have hM_φ_pos : 0 < M_φ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bd : ∀ w ∈ closedBall (0 : ℂ) r_φ, ‖deriv (deriv langerPhi) w‖ ≤ M_φ := fun w hw =>
    (hM_raw w hw).trans (le_max_left _ _)
  refine ⟨r_φ, M_φ, hr_φ_pos, hr_φ_le, hM_φ_pos, hφ_an, hφ0, hφ_deriv0, ?_, ?_, ?_⟩
  · -- Inversion identities on `ball 0 (2 * r_φ)`
    intro z hz
    have hz_u : langerPhi z ∈ ball (0 : ℂ) virasoroRUInf :=
      (hδ_u z (ball_subset_ball h2r_lt_δu.le hz)).2
    have hz_r0 : z ∈ ball (0 : ℂ) r₀ := ball_subset_ball h2r_lt_r0.le hz
    have hxi_inv : virasoroXiInf (langerPhi z) = qMap z :=
      virasoroXiInf_uInf (hq_mem z hz_r0)
    have hre_pos : 0 < ((xiStar : ℂ) + z).re := by
      have hzn : ‖z‖ < xiStar / 2 := (mem_ball_zero_iff.mp hz_r0).trans_le (min_le_left _ _)
      have hre := (abs_le.mp (Complex.abs_re_le_norm z)).1
      rw [Complex.add_re, Complex.ofReal_re]
      linarith only [hzn, hre, hξ_pos]
    have hb_inv : virasoroBOfXi (qMap z) = (xiStar : ℂ) + z := by
      unfold virasoroBOfXi
      dsimp [qMap]
      rw [mul_div_cancel₀ _ (by norm_num : (3 : ℂ) ≠ 0)]
      exact cpow_half_sq_of_re_pos hre_pos
    exact ⟨hz_u, hxi_inv, hb_inv⟩
  · -- Reality on `(-2 * r_φ, 2 * r_φ)`
    intro x hx
    have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      linarith only [hx, h2r_lt_r0]
    have hq_real : starRingEnd ℂ (qMap (x : ℂ)) = qMap (x : ℂ) := by
      dsimp [qMap]
      have : (((xiStar : ℂ) + (x : ℂ)) ^ 2 / (3 : ℂ)) =
          ((((xiStar + x) ^ 2 / 3 : ℝ) : ℂ)) := by push_cast; ring
      rw [this, Complex.conj_ofReal]
    have hc := virasoroUInf_conj (hq_mem (x : ℂ) hx_ball)
    rw [hq_real] at hc
    exact Complex.conj_eq_iff_im.mp hc.symm
  · -- Taylor and derivative Lipschitz bounds on `closedBall 0 r_φ`
    intro z hz
    have hcl_sub : closedBall (0 : ℂ) r_φ ⊆ ball (0 : ℂ) (2 * r_φ) :=
      closedBall_subset_ball (by linarith only [hr_φ_pos])
    have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) r_φ := mem_closedBall_self hr_φ_pos.le
    have hlip_d : ∀ w ∈ closedBall (0 : ℂ) r_φ,
        ‖deriv langerPhi w + (betaTip : ℂ)‖ ≤ M_φ * ‖w‖ := fun w hw => by
      have hm := (convex_closedBall (0 : ℂ) r_φ).norm_image_sub_le_of_norm_deriv_le
        (fun u hu => (hφ_an.deriv u (hcl_sub hu)).differentiableAt)
        hM_bd h0_mem hw
      rw [hφ_deriv0, sub_neg_eq_add, sub_zero] at hm
      exact hm
    have hd_z := hlip_d z hz
    let g : ℂ → ℂ := fun w => langerPhi w + (betaTip : ℂ) * w
    have hg0 : g 0 = 0 := by dsimp [g]; rw [hφ0, mul_zero, add_zero]
    have hzn_le : ‖z‖ ≤ r_φ := mem_closedBall_zero_iff.mp hz
    have hsub_z : closedBall (0 : ℂ) ‖z‖ ⊆ closedBall (0 : ℂ) r_φ :=
      closedBall_subset_closedBall hzn_le
    have hdg_bd : ∀ w ∈ closedBall (0 : ℂ) ‖z‖, ‖deriv g w‖ ≤ M_φ * ‖z‖ := fun w hw => by
      have hd_g : HasDerivAt g (deriv langerPhi w + (betaTip : ℂ)) w :=
        (hφ_an w (hcl_sub (hsub_z hw))).differentiableAt.hasDerivAt.add
          (by simpa using (hasDerivAt_id w).const_mul (betaTip : ℂ))
      rw [hd_g.deriv]
      exact (hlip_d w (hsub_z hw)).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) hM_φ_pos.le)
    have hm_g := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le (f := g)
      (fun w hw => (hφ_an w (hcl_sub (hsub_z hw))).differentiableAt.add
        ((differentiableAt_id).const_mul _))
      hdg_bd (mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.mpr le_rfl)
    rw [hg0, sub_zero, sub_zero, mul_assoc, ← sq] at hm_g
    exact ⟨hm_g, hd_z⟩

/-- Universal chart radius `r_φ > 0` for `langerPhi`. -/
noncomputable def quantLangerR : ℝ :=
  Classical.choose langerPhi_taylor_exists

/-- Universal Taylor / Lipschitz constant `M_φ > 0` for `langerPhi`. -/
noncomputable def quantLangerM : ℝ :=
  Classical.choose (Classical.choose_spec langerPhi_taylor_exists)

lemma quantLanger_spec :
    0 < quantLangerR ∧ quantLangerR ≤ min (xiStar / 2) (1 / 2) ∧ 0 < quantLangerM ∧
      AnalyticOnNhd ℂ langerPhi (ball (0 : ℂ) (2 * quantLangerR)) ∧
      langerPhi 0 = 0 ∧
      deriv langerPhi 0 = -(betaTip : ℂ) ∧
      (∀ z ∈ ball (0 : ℂ) (2 * quantLangerR),
        langerPhi z ∈ ball (0 : ℂ) virasoroRUInf ∧
        virasoroXiInf (langerPhi z) = ((xiStar : ℂ) + z) ^ 2 / (3 : ℂ) ∧
        virasoroBOfXi (((xiStar : ℂ) + z) ^ 2 / (3 : ℂ)) = (xiStar : ℂ) + z) ∧
      (∀ x : ℝ, |x| < 2 * quantLangerR → (langerPhi (x : ℂ)).im = 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) quantLangerR,
        ‖langerPhi z + (betaTip : ℂ) * z‖ ≤ quantLangerM * ‖z‖ ^ 2 ∧
        ‖deriv langerPhi z + (betaTip : ℂ)‖ ≤ quantLangerM * ‖z‖) :=
  Classical.choose_spec (Classical.choose_spec langerPhi_taylor_exists)

/-- Properties of `uOfTip c'` on `{ζ : ℂ | tipEps c' * ‖ζ‖ ≤ quantLangerR}` and the **exact
complex holomorphic identity**
`tipRescaleW prob c' g ζ = -(deriv (uOfTip c') ζ) * psiTilde prob c' g (uOfTip c' ζ)`
(`blowup_limit.tex`). -/
theorem uOfTip_spec_and_holo_id {c' : ℝ} (hc' : 0 < c') {ζ : ℂ}
    (hζ : tipEps c' * ‖ζ‖ ≤ quantLangerR) :
    uOfTip c' ζ ∈ ball (0 : ℂ) (virasoroRUInf * c' ^ (2 / 3 : ℝ)) ∧
    virasoroDeltaChartC c' (uOfTip c' ζ) = (c' : ℂ) * (bScale c' ζ) ^ 2 / (3 : ℂ) ∧
    virasoroBChart c' (uOfTip c' ζ) = bScale c' ζ ∧
    HasDerivAt (uOfTip c') (deriv langerPhi (((tipEps c' : ℝ) : ℂ) * ζ)) ζ ∧
    ‖uOfTip c' ζ + (betaTip : ℂ) * ζ‖ ≤ quantLangerM * tipEps c' * ‖ζ‖ ^ 2 ∧
    ‖deriv (uOfTip c') ζ + (betaTip : ℂ)‖ ≤ quantLangerM * tipEps c' * ‖ζ‖ ∧
    ∀ (prob : FixedWeightProblem) (g : ℝ → ℝ),
      tipRescaleW prob c' g ζ =
        -(deriv (uOfTip c') ζ) * psiTilde prob c' g (uOfTip c' ζ) := by
  obtain ⟨hr_pos, _, hM_pos, hφ_an, _, _, hinv, _, htay⟩ := quantLanger_spec
  have hε_pos : 0 < tipEps c' := tipEps_pos hc'
  have hc23_pos : 0 < c' ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc' _
  have hc_mul_ε : c' ^ (2 / 3 : ℝ) * tipEps c' = 1 := by
    unfold tipEps
    rw [← Real.rpow_add hc', add_neg_cancel, Real.rpow_zero]
  have h_open_all : ∀ {w : ℂ}, tipEps c' * ‖w‖ < 2 * quantLangerR →
      uOfTip c' w ∈ ball (0 : ℂ) (virasoroRUInf * c' ^ (2 / 3 : ℝ)) ∧
      virasoroDeltaChartC c' (uOfTip c' w) = (c' : ℂ) * (bScale c' w) ^ 2 / (3 : ℂ) ∧
      virasoroBChart c' (uOfTip c' w) = bScale c' w ∧
      HasDerivAt (uOfTip c') (deriv langerPhi (((tipEps c' : ℝ) : ℂ) * w)) w := by
    intro w hw
    let zw : ℂ := ((tipEps c' : ℝ) : ℂ) * w
    have hzw_norm : ‖zw‖ = tipEps c' * ‖w‖ := by
      dsimp [zw]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
    have hzw_ball : zw ∈ ball (0 : ℂ) (2 * quantLangerR) := by
      rw [mem_ball_zero_iff, hzw_norm]; exact hw
    obtain ⟨hφ_u, hxi_eq, hb_eq⟩ := hinv zw hzw_ball
    have hu_mul : uOfTip c' w * ((c' ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) = langerPhi zw := by
      unfold uOfTip
      have h1 : (((c' ^ (2 / 3 : ℝ) : ℝ) : ℂ) * langerPhi zw) *
          ((c' ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) =
          (((c' ^ (2 / 3 : ℝ) * tipEps c' : ℝ) : ℂ)) * langerPhi zw := by
        unfold tipEps; push_cast; ring
      rw [h1, hc_mul_ε, Complex.ofReal_one, one_mul]
    have hu_ball : uOfTip c' w ∈ ball (0 : ℂ) (virasoroRUInf * c' ^ (2 / 3 : ℝ)) := by
      rw [mem_ball_zero_iff] at hφ_u ⊢
      unfold uOfTip
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc23_pos, mul_comm]
      exact mul_lt_mul_of_pos_right hφ_u hc23_pos
    have hbScale_eq : (xiStar : ℂ) + zw = bScale c' w := by unfold bScale; rfl
    have hxi_chart : virasoroXiChartC c' (uOfTip c' w) = (bScale c' w) ^ 2 / (3 : ℂ) := by
      unfold virasoroXiChartC
      rw [hu_mul, hxi_eq, hbScale_eq]
    have hΔ_eq : virasoroDeltaChartC c' (uOfTip c' w) =
        (c' : ℂ) * (bScale c' w) ^ 2 / (3 : ℂ) := by
      unfold virasoroDeltaChartC
      rw [hxi_chart, mul_div_assoc]
    have hbChart_eq : virasoroBChart c' (uOfTip c' w) = bScale c' w := by
      unfold virasoroBChart
      rw [hxi_chart, ← hbScale_eq, hb_eq]
    have hd_u : HasDerivAt (uOfTip c') (deriv langerPhi zw) w := by
      have hd1 : HasDerivAt (fun v : ℂ => ((tipEps c' : ℝ) : ℂ) * v)
          ((tipEps c' : ℝ) : ℂ) w := by
        simpa using (hasDerivAt_id w).const_mul ((tipEps c' : ℝ) : ℂ)
      have hd2 := ((hφ_an zw hzw_ball).differentiableAt.hasDerivAt.comp w hd1).const_mul
        ((c' ^ (2 / 3 : ℝ) : ℝ) : ℂ)
      refine hd2.congr_deriv ?_
      have hmul1 : ((c' ^ (2 / 3 : ℝ) : ℝ) : ℂ) * ((tipEps c' : ℝ) : ℂ) = 1 := by
        exact_mod_cast hc_mul_ε
      linear_combination (deriv langerPhi zw) * hmul1
    exact ⟨hu_ball, hΔ_eq, hbChart_eq, hd_u⟩
  have hζ_lt : tipEps c' * ‖ζ‖ < 2 * quantLangerR := by linarith only [hζ, hr_pos]
  obtain ⟨hu_ball, hΔ_eq, hb_eq, hd_u⟩ := h_open_all hζ_lt
  let z : ℂ := ((tipEps c' : ℝ) : ℂ) * ζ
  have hz_cl : z ∈ closedBall (0 : ℂ) quantLangerR := by
    rw [mem_closedBall_zero_iff]; dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]; exact hζ
  obtain ⟨ht1, ht2⟩ := htay z hz_cl
  have hu_tay : ‖uOfTip c' ζ + (betaTip : ℂ) * ζ‖ ≤ quantLangerM * tipEps c' * ‖ζ‖ ^ 2 := by
    have hid : uOfTip c' ζ + (betaTip : ℂ) * ζ =
        ((c' ^ (2 / 3 : ℝ) : ℝ) : ℂ) * (langerPhi z + (betaTip : ℂ) * z) := by
      unfold uOfTip; dsimp [z]
      have hmul1 : ((c' ^ (2 / 3 : ℝ) : ℝ) : ℂ) * ((tipEps c' : ℝ) : ℂ) = 1 := by
        exact_mod_cast hc_mul_ε
      linear_combination -(betaTip : ℂ) * ζ * hmul1
    rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc23_pos]
    have hz_norm : ‖z‖ = tipEps c' * ‖ζ‖ := by
      dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
    calc c' ^ (2 / 3 : ℝ) * ‖langerPhi z + (betaTip : ℂ) * z‖
        ≤ c' ^ (2 / 3 : ℝ) * (quantLangerM * (tipEps c' * ‖ζ‖) ^ 2) := by
          rw [← hz_norm]; exact mul_le_mul_of_nonneg_left ht1 hc23_pos.le
      _ = quantLangerM * (c' ^ (2 / 3 : ℝ) * tipEps c') * tipEps c' * ‖ζ‖ ^ 2 := by ring
      _ = quantLangerM * tipEps c' * ‖ζ‖ ^ 2 := by rw [hc_mul_ε, mul_one]
  have hd_tay : ‖deriv (uOfTip c') ζ + (betaTip : ℂ)‖ ≤ quantLangerM * tipEps c' * ‖ζ‖ := by
    rw [hd_u.deriv]
    have hz_norm : ‖z‖ = tipEps c' * ‖ζ‖ := by
      dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
    exact ht2.trans_eq (by rw [hz_norm]; ring)
  refine ⟨hu_ball, hΔ_eq, hb_eq, hd_u, hu_tay, hd_tay, fun prob g => ?_⟩
  -- Differentiate `w ↦ virasoroDeltaChartC c' (uOfTip c' w) = c' * (bScale c' w)² / 3` at `ζ`
  have hev_Δ : (fun w => virasoroDeltaChartC c' (uOfTip c' w)) =ᶠ[𝓝 ζ]
      (fun w => (c' : ℂ) * (bScale c' w) ^ 2 / (3 : ℂ)) := by
    have hcont : ContinuousAt (fun w : ℂ => tipEps c' * ‖w‖) ζ :=
      (continuous_const.mul continuous_norm).continuousAt
    filter_upwards [hcont.eventually (Iio_mem_nhds hζ_lt)] with w hw
    exact (h_open_all hw).2.1
  have hd_lhs : HasDerivAt (fun w => virasoroDeltaChartC c' (uOfTip c' w))
      (deriv (virasoroDeltaChartC c') (uOfTip c' ζ) * deriv (uOfTip c') ζ) ζ := by
    have hd_Δ := (virasoroDeltaChartC_analyticOnNhd hc' (uOfTip c' ζ) hu_ball).differentiableAt.hasDerivAt
    exact hd_Δ.comp ζ (hd_u.deriv ▸ hd_u)
  have hd_rhs : HasDerivAt (fun w => (c' : ℂ) * (bScale c' w) ^ 2 / (3 : ℂ))
      (((tipEps c' : ℝ) : ℂ) * ((2 * c' / 3 : ℝ) : ℂ) * bScale c' ζ) ζ := by
    have hd_b : HasDerivAt (bScale c') ((tipEps c' : ℝ) : ℂ) ζ := by
      unfold bScale
      simpa using ((hasDerivAt_id ζ).const_mul ((tipEps c' : ℝ) : ℂ)).const_add (xiStar : ℂ)
    have hd1 := ((hd_b.pow 2).const_mul (c' : ℂ)).div_const (3 : ℂ)
    refine hd1.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    push_cast
    ring
  have hjac : deriv (virasoroDeltaChartC c') (uOfTip c' ζ) * deriv (uOfTip c') ζ =
      ((tipEps c' : ℝ) : ℂ) * ((2 * c' / 3 : ℝ) : ℂ) * bScale c' ζ :=
    (hd_lhs.congr_of_eventuallyEq hev_Δ.symm).unique hd_rhs
  unfold tipRescaleW W_C_prob psiTilde
  rw [hΔ_eq, hb_eq, ← hjac, div_eq_mul_inv]
  ring

/-- Real-axis specialisation of `uOfTip c'`: reality, `ℝ`-differentiability of `s ↦ (uOfTip c' s).re`,
and real Taylor / derivative bounds. -/
theorem uOfTip_real_spec {c' s : ℝ} (hc' : 0 < c') (hs : tipEps c' * |s| ≤ quantLangerR) :
    (uOfTip c' (s : ℂ)).im = 0 ∧
    uOfTip c' (s : ℂ) = (((uOfTip c' (s : ℂ)).re : ℝ) : ℂ) ∧
    HasDerivAt (fun t : ℝ => (uOfTip c' (t : ℂ)).re) ((deriv (uOfTip c') (s : ℂ)).re) s ∧
    (deriv (uOfTip c') (s : ℂ)).im = 0 ∧
    deriv (uOfTip c') (s : ℂ) = (((deriv (uOfTip c') (s : ℂ)).re : ℝ) : ℂ) ∧
    |(uOfTip c' (s : ℂ)).re + betaTip * s| ≤ quantLangerM * tipEps c' * s ^ 2 ∧
    |(deriv (uOfTip c') (s : ℂ)).re + betaTip| ≤ quantLangerM * tipEps c' * |s| := by
  obtain ⟨hr_pos, _, _, _, _, _, _, hreal, _⟩ := quantLanger_spec
  have hε_pos : 0 < tipEps c' := tipEps_pos hc'
  have hs_norm : tipEps c' * ‖(s : ℂ)‖ ≤ quantLangerR := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hs
  obtain ⟨_, _, _, hd_u, hu_tay, hd_tay, _⟩ := uOfTip_spec_and_holo_id hc' hs_norm
  have him_lt : ∀ {t : ℝ}, tipEps c' * |t| < 2 * quantLangerR → (uOfTip c' (t : ℂ)).im = 0 := by
    intro t ht
    unfold uOfTip
    have hcast : ((tipEps c' : ℝ) : ℂ) * (t : ℂ) = ((tipEps c' * t : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      hreal (tipEps c' * t) (by rwa [abs_mul, abs_of_pos hε_pos]), mul_zero]
  have hs_lt : tipEps c' * |s| < 2 * quantLangerR := by linarith only [hs, hr_pos]
  have him_s : (uOfTip c' (s : ℂ)).im = 0 := him_lt hs_lt
  have heq_s : uOfTip c' (s : ℂ) = (((uOfTip c' (s : ℂ)).re : ℝ) : ℂ) :=
    (Complex.ext rfl (by simpa using him_s))
  have hd_C : HasDerivAt (fun t : ℝ => uOfTip c' (t : ℂ)) (deriv (uOfTip c') (s : ℂ)) s :=
    hd_u.differentiableAt.hasDerivAt.comp_ofReal
  have hd_re : HasDerivAt (fun t : ℝ => (uOfTip c' (t : ℂ)).re)
      ((deriv (uOfTip c') (s : ℂ)).re) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd_C
  have hd_im : HasDerivAt (fun t : ℝ => (uOfTip c' (t : ℂ)).im)
      ((deriv (uOfTip c') (s : ℂ)).im) s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hd_C
  have hev_im : (fun t : ℝ => (uOfTip c' (t : ℂ)).im) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    have hcont : ContinuousAt (fun t : ℝ => tipEps c' * |t|) s :=
      (continuous_const.mul continuous_abs).continuousAt
    filter_upwards [hcont.eventually (Iio_mem_nhds hs_lt)] with t ht
    exact him_lt ht
  have hdim_s : (deriv (uOfTip c') (s : ℂ)).im = 0 :=
    (hd_im.congr_of_eventuallyEq hev_im.symm).unique (hasDerivAt_const s (0 : ℝ))
  have hdeq_s : deriv (uOfTip c') (s : ℂ) = (((deriv (uOfTip c') (s : ℂ)).re : ℝ) : ℂ) :=
    (Complex.ext rfl (by simpa using hdim_s))
  have hu_re_bd : |(uOfTip c' (s : ℂ)).re + betaTip * s| ≤ quantLangerM * tipEps c' * s ^ 2 := by
    have h1 : |(uOfTip c' (s : ℂ) + (betaTip : ℂ) * (s : ℂ)).re| ≤
        ‖uOfTip c' (s : ℂ) + (betaTip : ℂ) * (s : ℂ)‖ := Complex.abs_re_le_norm _
    have hre : (uOfTip c' (s : ℂ) + (betaTip : ℂ) * (s : ℂ)).re =
        (uOfTip c' (s : ℂ)).re + betaTip * s := by simp
    have hsq : ‖(s : ℂ)‖ ^ 2 = s ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hre] at h1
    rw [hsq] at hu_tay
    exact h1.trans hu_tay
  have hd_re_bd : |(deriv (uOfTip c') (s : ℂ)).re + betaTip| ≤ quantLangerM * tipEps c' * |s| := by
    have h1 : |(deriv (uOfTip c') (s : ℂ) + (betaTip : ℂ)).re| ≤
        ‖deriv (uOfTip c') (s : ℂ) + (betaTip : ℂ)‖ := Complex.abs_re_le_norm _
    have hre : (deriv (uOfTip c') (s : ℂ) + (betaTip : ℂ)).re =
        (deriv (uOfTip c') (s : ℂ)).re + betaTip := by simp
    have hn : ‖(s : ℂ)‖ = |s| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hre] at h1
    rw [hn] at hd_tay
    exact h1.trans hd_tay
  exact ⟨him_s, heq_s, hd_re, hdim_s, hdeq_s, hu_re_bd, hd_re_bd⟩

/-- Exact threshold inversion `virasoroDeltaChart c' (chartUT c' T) = T` and quantitative
comparison `|chartUT c' T - uAiry c' T| ≤ (quantLangerM / betaTip ^ 2) * tipEps c' * (uAiry c' T) ^ 2`
via `uOfTip c'` at `s_T = -uAiry c' T / betaTip`. -/
theorem chartUT_sub_uAiry_and_delta_eq {c' T : ℝ} (hc' : 0 < c') (hT : 0 ≤ T)
    (hu : tipEps c' * (|uAiry c' T| / betaTip) ≤ quantLangerR) :
    virasoroDeltaChart c' (chartUT c' T) = T ∧
    |chartUT c' T - uAiry c' T| ≤
      (quantLangerM / betaTip ^ 2) * tipEps c' * (uAiry c' T) ^ 2 := by
  have hb_pos : 0 < betaTip := betaTip_pos
  have hc_mul_ε : c' ^ ((2 : ℝ) / 3) * tipEps c' = 1 := by
    unfold tipEps; rw [← Real.rpow_add hc']; norm_num
  set s_T : ℝ := -uAiry c' T / betaTip
  have hs_abs : |s_T| = |uAiry c' T| / betaTip := by
    dsimp [s_T]; rw [abs_div, abs_neg, abs_of_pos hb_pos]
  have hs_le : tipEps c' * |s_T| ≤ quantLangerR := by rwa [hs_abs]
  have hs_norm : tipEps c' * ‖(s_T : ℂ)‖ ≤ quantLangerR := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hs_le
  have hb_sT : xiStar + tipEps c' * s_T = √(3 * T / c') := by
    dsimp [s_T]
    unfold uAiry
    have h1 : tipEps c' * (-(-betaTip * (√(3 * T / c') - xiStar) * c' ^ ((2 : ℝ) / 3)) / betaTip) =
        (√(3 * T / c') - xiStar) * (c' ^ ((2 : ℝ) / 3) * tipEps c') := by
      field_simp [hb_pos.ne']
    rw [h1, hc_mul_ε, mul_one]; ring
  have hsq_sT : (xiStar + tipEps c' * s_T) ^ 2 / 3 = T / c' := by
    rw [hb_sT, Real.sq_sqrt (by positivity)]; ring
  have hu_eq : (uOfTip c' (s_T : ℂ)).re = chartUT c' T := by
    unfold chartUT virasoroUChart uOfTip langerPhi
    have hq : (((xiStar : ℂ) + ((tipEps c' : ℝ) : ℂ) * (s_T : ℂ)) ^ 2 / (3 : ℂ)) =
        ((T / c' : ℝ) : ℂ) := by
      rw [← hsq_sT]; push_cast; ring
    rw [hq, Complex.re_ofReal_mul]
  obtain ⟨_, hu_cast, _, _, _, hu_re_bd, _⟩ := uOfTip_real_spec hc' hs_le
  obtain ⟨_, hΔ_eq, _⟩ := uOfTip_spec_and_holo_id hc' hs_norm
  rw [hu_eq] at hu_cast hu_re_bd
  rw [hu_cast] at hΔ_eq
  have hΔ_rhs : (c' : ℂ) * (bScale c' (s_T : ℂ)) ^ 2 / (3 : ℂ) = (T : ℂ) := by
    unfold bScale
    have hb_c : ((xiStar : ℂ) + ((tipEps c' : ℝ) : ℂ) * (s_T : ℂ)) =
        (((xiStar + tipEps c' * s_T : ℝ)) : ℂ) := by push_cast; ring
    rw [hb_c]
    have h_tc : (c' : ℂ) * (((xiStar + tipEps c' * s_T : ℝ)) : ℂ) ^ 2 / (3 : ℂ) =
        ((c' * ((xiStar + tipEps c' * s_T) ^ 2 / 3) : ℝ) : ℂ) := by push_cast; ring
    rw [h_tc, hsq_sT, mul_div_cancel₀ _ hc'.ne']
  have hΔ_real : virasoroDeltaChart c' (chartUT c' T) = T := by
    have hre := congrArg Complex.re (hΔ_eq.trans hΔ_rhs)
    simpa [virasoroDeltaChart, virasoroDeltaChartC, Complex.re_ofReal_mul] using hre
  have hbs_eq : betaTip * s_T = -uAiry c' T := by
    dsimp [s_T]; field_simp [hb_pos.ne']
  refine ⟨hΔ_real, ?_⟩
  rw [hbs_eq, ← sub_eq_add_neg] at hu_re_bd
  refine hu_re_bd.trans_eq ?_
  dsimp [s_T]
  field_simp [hb_pos.ne']

/-- Unit-norm conservation `∫ s in Ioi (tipSMin c'), ‖tipRescaleW prob c' g (s : ℂ)‖ = 1`
and integrability for any test `g` with `0 < cardyNorm` and `0 ≤ cardyV` on `[0, ∞)`
(extending `FixedWeightTip.tipRescaleW_norm_integral` to slack-feasible tests without `g_vac ≥ 0`). -/
theorem tipRescaleW_norm_integral_of_pos {prob : FixedWeightProblem} {c' : ℝ} (hc' : 0 < c')
    (hV_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ prob.cardyV (c' / 12) t) {g : ℝ → ℝ}
    (hg : TestClass prob (c' / 12) g) (hM_pos : 0 < prob.cardyNorm (c' / 12) g) :
    IntegrableOn (fun s : ℝ => tipRescaleW prob c' g (s : ℂ)) (Ioi (tipSMin c')) ∧
    ∫ s in Ioi (tipSMin c'), ‖tipRescaleW prob c' g (s : ℂ)‖ = 1 := by
  let M : ℝ := prob.cardyNorm (c' / 12) g
  have him : tipTReal c' '' Ioi (tipSMin c') = Ioi 0 := by
    have ht0 : tipTReal c' (tipSMin c') = 0 := by
      unfold tipTReal tipBReal
      rw [tipSMin_eq_neg_div_tipEps hc']
      field_simp [(tipEps_pos hc').ne']; ring
    rw [tipTReal_image_Ioi hc' le_rfl, ht0]
  have hint_dom : IntegrableOn (fun s : ℝ => tipRescaleW prob c' g (s : ℂ)) (Ioi (tipSMin c')) := by
    have hint_t : IntegrableOn (fun t => g t * prob.cardyV (c' / 12) t * M⁻¹) (Ioi 0) := by
      refine (hg.int_cardy.mul_const M⁻¹).mono' ?_ ?_
      · exact (((hg.cont.mul (continuous_cardyV prob (c' / 12)).continuousOn).mono
          Ioi_subset_Ici_self).mul continuousOn_const).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hMinv : |M⁻¹| = M⁻¹ := abs_of_nonneg (inv_nonneg.mpr hM_pos.le)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hV_nn (mem_Ioi.mp ht).le), hMinv]
    have hcomp := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun s _ => (tipTReal_deriv (c' := c') (s := s)).hasDerivWithinAt)
      (tipTReal_injOn hc') (fun t => g t * prob.cardyV (c' / 12) t * M⁻¹)).mp (by rwa [him])
    refine hcomp.ofReal.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have hder_nn : 0 ≤ tipEps c' * (2 * c' / 3) * tipBReal c' s :=
      mul_nonneg (mul_nonneg (tipEps_pos hc').le (by positivity))
        ((tipBReal_pos_iff hc').mpr hs).le
    have hscalar : tipEps c' * (2 * c' / 3) * tipBReal c' s *
        prob.cardyV (c' / 12) (tipTReal c' s) * g (tipTReal c' s) / M =
        |tipEps c' * (2 * c' / 3) * tipBReal c' s| •
          (g (tipTReal c' s) * prob.cardyV (c' / 12) (tipTReal c' s) * M⁻¹) := by
      rw [smul_eq_mul, abs_of_nonneg hder_nn, div_eq_mul_inv]; ring
    dsimp only
    rw [tipRescaleW_real_on_real hc' hg s]
    dsimp [M] at hscalar
    rw [hscalar]; rfl
  refine ⟨hint_dom, ?_⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun s _ => (tipTReal_deriv (c' := c') (s := s)).hasDerivWithinAt)
    (tipTReal_injOn hc') (fun t => |g t| * prob.cardyV (c' / 12) t / M)
  rw [him] at hcov
  have heq : EqOn (fun s : ℝ => ‖tipRescaleW prob c' g (s : ℂ)‖)
      (fun s => |tipEps c' * (2 * c' / 3) * tipBReal c' s| •
        (|g (tipTReal c' s)| * prob.cardyV (c' / 12) (tipTReal c' s) / M))
      (Ioi (tipSMin c')) := fun s hs => by
    have hbs : 0 < tipBReal c' s := (tipBReal_pos_iff hc').mpr hs
    have hts : 0 < tipTReal c' s := by unfold tipTReal; positivity
    have hV_s : 0 ≤ prob.cardyV (c' / 12) (tipTReal c' s) := hV_nn hts.le
    have h1_nn : 0 ≤ tipEps c' * (2 * c' / 3) := mul_nonneg (tipEps_pos hc').le (by positivity)
    have hder_nn : 0 ≤ tipEps c' * (2 * c' / 3) * tipBReal c' s := mul_nonneg h1_nn hbs.le
    dsimp only
    rw [tipRescaleW_real_on_real hc' hg s, Complex.norm_real, Real.norm_eq_abs,
      smul_eq_mul, abs_of_nonneg hder_nn, abs_div, abs_of_pos hM_pos, abs_mul,
      abs_mul, abs_mul, abs_of_nonneg h1_nn, abs_of_nonneg hbs.le, abs_of_nonneg hV_s]
    dsimp [M]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, ← hcov, integral_div]
  change M / M = 1
  exact div_self hM_pos.ne'

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airyProfile_global_c1_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyProfile_global_c1_bounds

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.phiStar_tail_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phiStar_tail_rpow_le

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.uOfTip_spec_and_holo_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uOfTip_spec_and_holo_id

end FormalResearch.ModularBootstrap.Rigidity
