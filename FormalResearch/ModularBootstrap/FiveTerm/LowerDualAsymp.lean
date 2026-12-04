module

public import FormalResearch.ModularBootstrap.GeneralWeight.LeadingDualId

/-!
# Two-Term Order-`p` Bessel, Cardy `V₁`, and Edge Hankel Asymptotics (`ctu:weight`, `ctu:strip` (2))

Upgrades the leading-order general-weight asymptotics of `GeneralWeight.BesselLeading` and
`GeneralWeight.LeadingCardyHankel` by one full power of `1 / c` to match the sharp
`O(c⁻² + c⁻³/² log(2/ε))` precision required by the general-weight Cauchy dual identity
(`cts:dual-id`, `ctu:main` Step 0):

* `besselTwoTermP`, `besselIC_two_term_sharp`: for every `n : ℕ`, `2 ≤ w.re`, `18 ≤ ‖w‖`,
  `‖I_n(w) - e^w / √(2π w) * (1 - (4n² - 1) / (8 w))‖ ≤ C_n (e^{Re w} ‖w‖^{-5/2} + ‖w‖^{-1/2})`,
  proved from `besselI0C_two_term_sharp` (`n = 0`), Cauchy differentiation via
  `hasDerivAt_besselIC_zero` (`n = 1`), and `besselIC_recurrence` + `besselIC_leading_sharp` (`n ≥ 2`).
* `gwV1`, `gwOmega`, `gwOmega_abs_le`, `generalWeight_cardyV_three_term` (**`ctu:weight`**, `ctu:V-exp`):
  for every `prob : FixedWeightProblem` and `x₀ > 0`, uniformly on `x ≥ x₀` and `c ≥ c₀`,
  `V(c x² / 3) / ((2x)^{w-1} as(c L(x))) = Q(e^{-4π x}) + V₁^{(w,Q)}(x) / c + O_{w,Q,x₀}(c⁻²)`.
* `edgeTwoIntegral`, `generalWeight_edge_hankel_two` (**`ctu:strip` (2)**):
  on `E_+ = {v + i/2 : v ≥ 0}`,
  `‖G(v + i/2) - edgeTwoIntegral prob c g v‖ ≤ C M[g] / (c² (1 + v)^{p + 1/2})`,
  with the exact subleading bracket `1 - a₂^{(w,Q)}(x) / c - 3i(4p² - 1) / (32π c x (v + i/2))`.
* `gwKedge1Eps`, `gwKedge1Eps_integrable_and_tau_eq`, `continuousOn_gwKedge1Eps`,
  `gwKedgeEps_unif_bound`, and exact Virasoro specialisation bridges (`goutWA_virasoroProblem_eq`,
  `gwV1_virasoroProblem`, `gwOmega_virasoroProblem`, `gwKedgeEps_virasoroProblem`,
  `gwKedge1Eps_virasoroProblem`).
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Bessel
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.PoissonJensen
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.GeneralWeight

noncomputable section

/-! ### 1. Two-term complex right-half-plane expansion of `I_n` (`ctu:weight`, `ctu:strip` (2)) -/

/-- Two-term complex right-half-plane asymptotic of `I_n(w)`:
`e^w / √(2π w) * (1 - (4 n² - 1) / (8 w))`. -/
def besselTwoTermP (n : ℕ) (w : ℂ) : ℂ :=
  besselOneTerm w * (1 - (4 * (n : ℂ) ^ 2 - 1) / (8 * w))

lemma besselTwoTermP_zero (w : ℂ) : besselTwoTermP 0 w = besselTwoTerm w := by
  unfold besselTwoTermP besselOneTerm besselTwoTerm
  ring

private lemma norm_besselOneTerm_gw {w : ℂ} (hw : w ≠ 0) :
    ‖besselOneTerm w‖ = Real.exp w.re / (√(2 * π) * ‖w‖ ^ (1 / 2 : ℝ)) := by
  unfold besselOneTerm
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 : ‖Complex.exp (-(1 / 2 : ℂ) * Complex.log w)‖ = ‖w‖ ^ (-(1 / 2 : ℝ)) := by
    rw [Complex.norm_exp]
    have hre : (-(1 / 2 : ℂ) * Complex.log w).re = Real.log ‖w‖ * (-(1 / 2 : ℝ)) := by
      rw [Complex.mul_re, Complex.log_re]; norm_num; ring
    rw [hre, ← Real.rpow_def_of_pos hwn]
  rw [norm_mul, norm_div, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), h1, Real.rpow_neg hwn.le]
  ring

private lemma hasDerivAt_besselOneTerm_gw {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt besselOneTerm (besselOneTerm w * (1 - 1 / (2 * w))) w := by
  have hwne : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
  have hlog : HasDerivAt Complex.log w⁻¹ w := Complex.hasDerivAt_log hslit
  have hexp1 : HasDerivAt (fun z : ℂ => Complex.exp z / ((√(2 * π) : ℝ) : ℂ))
      (Complex.exp w / ((√(2 * π) : ℝ) : ℂ)) w :=
    (Complex.hasDerivAt_exp w).div_const _
  have hexp2 : HasDerivAt (fun z : ℂ => Complex.exp (-(1 / 2 : ℂ) * Complex.log z))
      (Complex.exp (-(1 / 2 : ℂ) * Complex.log w) * (-(1 / 2 : ℂ) * w⁻¹)) w := by
    have h := (hlog.const_mul (-(1 / 2 : ℂ))).cexp
    simpa [mul_comm] using h
  have hprod := hexp1.mul hexp2
  refine hprod.congr_deriv ?_
  unfold besselOneTerm
  field_simp [hwne]
  ring

private lemma hasDerivAt_besselTwoTermP_zero {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (besselTwoTermP 0)
      (besselTwoTermP 1 w - besselOneTerm w * (3 / (16 * w ^ 2))) w := by
  have hwne : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  have h1 := hasDerivAt_besselOneTerm_gw hw
  have h2 : HasDerivAt (fun z : ℂ => (1 : ℂ) - (4 * (0 : ℂ) ^ 2 - 1) / (8 * z))
      (-1 / (8 * w ^ 2)) w := by
    have hinv : HasDerivAt (fun z : ℂ => z⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hwne
    have hmul : HasDerivAt (fun z : ℂ => (1 : ℂ) + (1 / 8 : ℂ) * z⁻¹)
        ((1 / 8 : ℂ) * (-(w ^ 2)⁻¹)) w := (hinv.const_mul (1 / 8 : ℂ)).const_add 1
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv ?_
    · by_cases hz : z = 0
      · simp [hz]
      · field_simp [hz]; ring
    · field_simp [hwne]
  have hprod := h1.mul h2
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
    simp [besselTwoTermP])).congr_deriv ?_
  unfold besselTwoTermP
  field_simp [hwne]
  ring

private lemma besselIC_one_two_term_sharp {w : ℂ} (hw : 2 ≤ w.re) (hwn : 18 ≤ ‖w‖) :
    ‖besselIC 1 w - besselTwoTermP 1 w‖ ≤
      1700 * (Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) := by
  have hw0 : 0 < ‖w‖ := by linarith
  have hwne : w ≠ 0 := norm_ne_zero_iff.mp hw0.ne'
  let E : ℂ → ℂ := fun z => besselIC 0 z - besselTwoTermP 0 z
  have hE_diff : DiffContOnCl ℂ E (ball w (1 / 2)) := by
    have hdiff_on : DifferentiableOn ℂ E (ball w 1) := fun z hz => by
      have hz_re : 1 < z.re := by
        have h1 : ‖z - w‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have h2 : |(z - w).re| < 1 := (Complex.abs_re_le_norm _).trans_lt h1
        have h3 : (z - w).re = z.re - w.re := by simp
        linarith [(abs_lt.mp (h3 ▸ h2)).1]
      exact (((besselIC_entire 0 z).sub (hasDerivAt_besselTwoTermP_zero (by linarith)).differentiableAt)).differentiableWithinAt
    exact (hdiff_on.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)))).diffContOnCl
  have hE_sphere : ∀ z ∈ sphere w (1 / 2),
      ‖E z‖ ≤ 840 * (Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) := by
    intro z hz
    have hzw : ‖z - w‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hz_re_lo : 1 ≤ z.re := by
      have h1 : |(z - w).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans hzw.le
      have h2 : (z - w).re = z.re - w.re := by simp
      linarith [(abs_le.mp (h2 ▸ h1)).1]
    have hz_re_hi : z.re ≤ w.re + 1 / 2 := by
      have h1 : |(z - w).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans hzw.le
      have h2 : (z - w).re = z.re - w.re := by simp
      linarith [(abs_le.mp (h2 ▸ h1)).2]
    have hz_norm_lo : (1 / 2) * ‖w‖ ≤ ‖z‖ := by
      have h1 := norm_sub_norm_le w z
      rw [norm_sub_rev, hzw] at h1
      linarith
    have hz_16 : 16 ≤ ‖z‖ := by
      have h1 := norm_sub_norm_le w z
      rw [norm_sub_rev, hzw] at h1
      linarith
    have h0 : ‖E z‖ ≤ 70 * Real.exp z.re * ‖z‖ ^ (-(5 : ℝ) / 2) + 10 * ‖z‖ ^ (-(1 : ℝ) / 2) := by
      dsimp [E]
      rw [besselTwoTermP_zero, besselIC_zero_eq_integration]
      exact besselI0C_two_term_sharp hz_re_lo hz_16
    have hexp_le : Real.exp z.re ≤ 2 * Real.exp w.re := by
      calc Real.exp z.re ≤ Real.exp (w.re + 1 / 2) := Real.exp_le_exp.mpr hz_re_hi
        _ = Real.exp w.re * Real.exp (1 / 2) := Real.exp_add _ _
        _ ≤ Real.exp w.re * 2 := by
            gcongr
            have h1 := Real.exp_one_lt_d9
            have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
              rw [sq, ← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        _ = 2 * Real.exp w.re := by ring
    have hr52 : ‖z‖ ^ (-(5 : ℝ) / 2) ≤ 6 * ‖w‖ ^ (-(5 : ℝ) / 2) := by
      have h1 : ‖z‖ ^ (-(5 : ℝ) / 2) ≤ ((1 / 2) * ‖w‖) ^ (-(5 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hz_norm_lo (by norm_num)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hw0.le] at h1
      have h2 : (1 / 2 : ℝ) ^ (-(5 : ℝ) / 2) ≤ 6 := by
        rw [show (-(5 : ℝ) / 2) = -(5 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
          one_div, Real.inv_rpow (by norm_num), inv_inv]
        have hsq : ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = 32 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (5 / 2 : ℝ)]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hw0.le _))
    have hr12 : ‖z‖ ^ (-(1 : ℝ) / 2) ≤ 2 * ‖w‖ ^ (-(1 : ℝ) / 2) := by
      have h1 : ‖z‖ ^ (-(1 : ℝ) / 2) ≤ ((1 / 2) * ‖w‖) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hz_norm_lo (by norm_num)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hw0.le] at h1
      have h2 : (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 := by
        rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
          one_div, Real.inv_rpow (by norm_num), inv_inv, ← one_div, ← Real.sqrt_eq_rpow]
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith [Real.sqrt_nonneg 2]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hw0.le _))
    calc ‖E z‖
        ≤ 70 * Real.exp z.re * ‖z‖ ^ (-(5 : ℝ) / 2) + 10 * ‖z‖ ^ (-(1 : ℝ) / 2) := h0
      _ ≤ 70 * (2 * Real.exp w.re) * (6 * ‖w‖ ^ (-(5 : ℝ) / 2)) +
            10 * (2 * ‖w‖ ^ (-(1 : ℝ) / 2)) := by gcongr
      _ ≤ 840 * (Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) := by
          have h1 : 0 ≤ Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) := by positivity
          have h2 : 0 ≤ ‖w‖ ^ (-(1 : ℝ) / 2) := by positivity
          linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 2) hE_diff hE_sphere
  have hE_d : deriv E w = besselIC 1 w - (besselTwoTermP 1 w - besselOneTerm w * (3 / (16 * w ^ 2))) :=
    ((hasDerivAt_besselIC_zero w).sub (hasDerivAt_besselTwoTermP_zero (by linarith))).deriv
  rw [hE_d] at hcauchy
  have hcorr : ‖besselOneTerm w * (3 / (16 * w ^ 2))‖ ≤ Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat, norm_pow,
      norm_besselOneTerm_gw hwne]
    have hpi : 1 ≤ √(2 * π) := by rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
    have hrpow : (‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ 2)⁻¹ = ‖w‖ ^ (-(5 : ℝ) / 2) := by
      calc (‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ 2)⁻¹
          = (‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (2 : ℝ))⁻¹ := by rw [Real.rpow_two]
        _ = (‖w‖ ^ (5 / 2 : ℝ))⁻¹ := by rw [← Real.rpow_add hw0]; norm_num
        _ = ‖w‖ ^ (-(5 : ℝ) / 2) := by rw [← Real.rpow_neg hw0.le]; congr 1; norm_num
    calc Real.exp w.re / (√(2 * π) * ‖w‖ ^ (1 / 2 : ℝ)) * (3 / (16 * ‖w‖ ^ 2))
        = (3 / (16 * √(2 * π))) * Real.exp w.re * (‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ 2)⁻¹ := by
          field_simp [hw0.ne', (Real.rpow_pos_of_pos hw0 _).ne']
      _ = (3 / (16 * √(2 * π))) * Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) := by rw [hrpow]
      _ ≤ 1 * Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ = Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) := by ring
  have hsplit : besselIC 1 w - besselTwoTermP 1 w =
      (besselIC 1 w - (besselTwoTermP 1 w - besselOneTerm w * (3 / (16 * w ^ 2)))) -
        besselOneTerm w * (3 / (16 * w ^ 2)) := by ring
  rw [hsplit]
  calc ‖(besselIC 1 w - (besselTwoTermP 1 w - besselOneTerm w * (3 / (16 * w ^ 2)))) -
          besselOneTerm w * (3 / (16 * w ^ 2))‖
      ≤ ‖besselIC 1 w - (besselTwoTermP 1 w - besselOneTerm w * (3 / (16 * w ^ 2)))‖ +
          ‖besselOneTerm w * (3 / (16 * w ^ 2))‖ := norm_sub_le _ _
    _ ≤ 840 * (Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) / (1 / 2) +
          Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) := add_le_add hcauchy hcorr
    _ ≤ 1700 * (Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) := by
        have h1 : 0 ≤ Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) := by positivity
        have h2 : 0 ≤ ‖w‖ ^ (-(1 : ℝ) / 2) := by positivity
        linarith

/-- **Complex right-half-plane two-term asymptotic of `I_n` (`ctu:weight`, `ctu:strip` (2))**:
for every `n : ℕ`, there exists `C > 0` such that for all `w : ℂ` with `2 ≤ w.re` and `18 ≤ ‖w‖`:
`‖besselIC n w - besselTwoTermP n w‖ ≤ C * (e^{Re w} ‖w‖^{-5/2} + ‖w‖^{-1/2})`. -/
theorem besselIC_two_term_sharp (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℂ}, 2 ≤ w.re → 18 ≤ ‖w‖ →
      ‖besselIC n w - besselTwoTermP n w‖ ≤
        C * (Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      refine ⟨70, by norm_num, fun {w} hw hwn => ?_⟩
      rw [besselTwoTermP_zero, besselIC_zero_eq_integration]
      have h0 := besselI0C_two_term_sharp (by linarith) (by linarith)
      have h1 : 0 ≤ ‖w‖ ^ (-(1 : ℝ) / 2) := by positivity
      linarith
    | 1 =>
      exact ⟨1700, by norm_num, fun {w} hw hwn => besselIC_one_two_term_sharp hw hwn⟩
    | k + 2 =>
      obtain ⟨Ck, hCk_pos, hCk⟩ := ih k (by omega)
      obtain ⟨C1, hC1_pos, hC1⟩ := besselIC_leading_sharp (k + 1)
      let C_new : ℝ := Ck + 2 * ((k : ℝ) + 1) * C1
      refine ⟨C_new, by positivity, fun {w} hw hwn => ?_⟩
      have hw0 : 0 < ‖w‖ := by linarith
      have hwne : w ≠ 0 := norm_ne_zero_iff.mp hw0.ne'
      have hrec_id : besselTwoTermP (k + 2) w =
          besselTwoTermP k w - (2 * ((k : ℂ) + 1) / w) * besselOneTerm w := by
        unfold besselTwoTermP
        push_cast
        field_simp [hwne]
        ring
      rw [besselIC_recurrence k hwne, hrec_id]
      have hrearr :
          (besselIC k w - 2 * ((k : ℂ) + 1) / w * besselIC (k + 1) w) -
            (besselTwoTermP k w - 2 * ((k : ℂ) + 1) / w * besselOneTerm w) =
          (besselIC k w - besselTwoTermP k w) -
            (2 * ((k : ℂ) + 1) / w) * (besselIC (k + 1) w - besselOneTerm w) := by ring
      rw [hrearr]
      have h1 := hCk hw hwn
      have h2 := hC1 hw hwn
      have hnorm_fac : ‖(2 * ((k : ℂ) + 1) / w)‖ = 2 * ((k : ℝ) + 1) / ‖w‖ := by
        rw [norm_div, norm_mul, Complex.norm_ofNat]
        have : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hmul : ‖(2 * ((k : ℂ) + 1) / w) * (besselIC (k + 1) w - besselOneTerm w)‖ ≤
          2 * ((k : ℝ) + 1) * C1 *
            (Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) := by
        rw [norm_mul, hnorm_fac]
        have hr5 : ‖w‖ ^ (-(3 : ℝ) / 2) / ‖w‖ = ‖w‖ ^ (-(5 : ℝ) / 2) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hw0]; congr 1; norm_num
        have hr1 : ‖w‖ ^ (-(1 : ℝ) / 2) / ‖w‖ ≤ ‖w‖ ^ (-(1 : ℝ) / 2) :=
          div_le_self (by positivity) (by linarith)
        calc (2 * ((k : ℝ) + 1) / ‖w‖) * ‖besselIC (k + 1) w - besselOneTerm w‖
            ≤ (2 * ((k : ℝ) + 1) / ‖w‖) *
                (C1 * (Real.exp w.re * ‖w‖ ^ (-(3 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2))) := by gcongr
          _ = 2 * ((k : ℝ) + 1) * C1 *
                (Real.exp w.re * (‖w‖ ^ (-(3 : ℝ) / 2) / ‖w‖) + ‖w‖ ^ (-(1 : ℝ) / 2) / ‖w‖) := by ring
          _ ≤ 2 * ((k : ℝ) + 1) * C1 *
                (Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) := by
              rw [hr5]; gcongr
      calc ‖(besselIC k w - besselTwoTermP k w) -
              (2 * ((k : ℂ) + 1) / w) * (besselIC (k + 1) w - besselOneTerm w)‖
          ≤ ‖besselIC k w - besselTwoTermP k w‖ +
              ‖(2 * ((k : ℂ) + 1) / w) * (besselIC (k + 1) w - besselOneTerm w)‖ := norm_sub_le _ _
        _ ≤ Ck * (Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) +
              2 * ((k : ℝ) + 1) * C1 *
                (Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) := add_le_add h1 hmul
        _ = C_new * (Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)) := by
            dsimp [C_new]; ring

/-! ### 2. General-weight `V₁`, `ω = a₂^{(w,Q)}`, and three-term Cardy asymptotic (`ctu:weight`) -/

/-- General-weight subleading Cardy coefficient `V₁^{(w,Q)}(x)` (`ctu:weight`, `ctu:V-exp`):
`∑_{s ⊆ Fin prob.m} (-1)^{|s|} e^{-4π r_s x} ((6 w - 3) r_s - 12π r_s² x - 3(4(w-1)² - 1)/(16π x))`. -/
def gwV1 (prob : FixedWeightProblem) (x : ℝ) : ℝ :=
  ∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card * Real.exp (-4 * π * prob.shiftSum s * x) *
    ((6 * (prob.w : ℝ) - 3) * prob.shiftSum s - 12 * π * prob.shiftSum s ^ 2 * x -
      3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x))

/-- General-weight relative `O(1/c)` Cardy correction `ω^{(w,Q)}(x) = a₂^{(w,Q)}(x) = V₁^{(w,Q)}(x) / Q(e^{-4π x})`. -/
def gwOmega (prob : FixedWeightProblem) (x : ℝ) : ℝ :=
  gwV1 prob x / nullAmp prob x

lemma nullAmp_virasoroProblem (x : ℝ) :
    nullAmp virasoroProblem x = (1 - Real.exp (-4 * π * x)) ^ 2 := by
  unfold nullAmp
  exact virasoroProblem_nullPoly (Real.exp (-4 * π * x))

lemma gwV1_virasoroProblem (x : ℝ) : gwV1 virasoroProblem x = virasoroV1 x := by
  dsimp only [gwV1, virasoroV1, virasoroProblem]
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) =
      {∅, {0}, {1}, {0, 1}} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.card_empty, Finset.card_singleton, Finset.card_pair (by decide : (0 : Fin 2) ≠ 1),
    FixedWeightProblem.shiftSum, Finset.sum_empty, Finset.sum_singleton,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  have h1 : Real.exp (-(4 * π * 2 * x)) = Real.exp (-(4 * π * x)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : Real.exp (-(8 * π * x)) = Real.exp (-(4 * π * x)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1, h2]
  ring

lemma gwOmega_virasoroProblem (x : ℝ) :
    gwOmega virasoroProblem x = virasoroV1 x / (1 - Real.exp (-4 * π * x)) ^ 2 := by
  unfold gwOmega
  rw [gwV1_virasoroProblem, nullAmp_virasoroProblem]

lemma continuousOn_gwV1 (prob : FixedWeightProblem) : ContinuousOn (gwV1 prob) (Ioi 0) := by
  unfold gwV1
  have hterm : ∀ s : Finset (Fin prob.m), ContinuousOn (fun x : ℝ =>
      (-1 : ℝ) ^ s.card * Real.exp (-4 * π * prob.shiftSum s * x) *
        ((6 * (prob.w : ℝ) - 3) * prob.shiftSum s - 12 * π * prob.shiftSum s ^ 2 * x -
          3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x))) (Ioi 0) := fun s => by
    have h1 : ContinuousOn (fun x : ℝ => (-1 : ℝ) ^ s.card * Real.exp (-4 * π * prob.shiftSum s * x)) (Ioi 0) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    have h2 : ContinuousOn (fun x : ℝ =>
        (6 * (prob.w : ℝ) - 3) * prob.shiftSum s - 12 * π * prob.shiftSum s ^ 2 * x -
          3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x)) (Ioi 0) :=
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sub
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun x hx =>
          (mul_pos (by positivity) (mem_Ioi.mp hx)).ne'))
    exact h1.mul h2
  refine Finset.induction_on (Finset.univ : Finset (Finset (Fin prob.m))) ?_ ?_
  · simp only [Finset.sum_empty]; exact continuousOn_const
  · intro s S hs hS
    simp only [Finset.sum_insert hs]
    exact (hterm s).add hS

lemma continuousOn_gwOmega (prob : FixedWeightProblem) : ContinuousOn (gwOmega prob) (Ioi 0) := by
  unfold gwOmega
  have hq : ContinuousOn (nullAmp prob) (Ioi 0) := by
    have : nullAmp prob = fun x => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) :=
      funext (nullAmp_eq_prod prob)
    rw [this]; fun_prop
  refine (continuousOn_gwV1 prob).div hq fun x hx => ?_
  unfold nullAmp
  exact (prob.nullPoly_pos (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, mem_Ioi.mp hx]))).ne'

lemma gwV1_abs_le (prob : FixedWeightProblem) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {x : ℝ}, x₀ ≤ x → |gwV1 prob x| ≤ M := by
  let S : ℝ := prob.totalShift
  have hS : 0 ≤ S := prob.totalShift_nonneg
  let p : ℕ := prob.w - 1
  let B_term : ℝ := (6 * (prob.w : ℝ) - 3) * S + 3 * S +
    |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * x₀)
  refine ⟨(2 ^ prob.m : ℝ) * B_term, by
    have : 0 ≤ 6 * (prob.w : ℝ) - 3 := by
      have : (1 : ℝ) ≤ (prob.w : ℝ) := by exact_mod_cast prob.hw
      linarith
    dsimp [B_term]; positivity, fun {x} hx => ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  unfold gwV1
  calc |∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card * Real.exp (-4 * π * prob.shiftSum s * x) *
          ((6 * (prob.w : ℝ) - 3) * prob.shiftSum s - 12 * π * prob.shiftSum s ^ 2 * x -
            3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * x))|
      ≤ ∑ s : Finset (Fin prob.m), |(-1 : ℝ) ^ s.card * Real.exp (-4 * π * prob.shiftSum s * x) *
          ((6 * (prob.w : ℝ) - 3) * prob.shiftSum s - 12 * π * prob.shiftSum s ^ 2 * x -
            3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * x))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Finset (Fin prob.m), B_term := by
        refine Finset.sum_le_sum fun s _ => ?_
        set r : ℝ := prob.shiftSum s
        have hr_nn : 0 ≤ r := prob.shiftSum_nonneg s
        have hr_le : r ≤ S := prob.shiftSum_le_totalShift s
        have hrx_nn : 0 ≤ r * x := mul_nonneg hr_nn hx_pos.le
        have he_le1 : Real.exp (-4 * π * r * x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hrx_nn])
        have he_pos : 0 < Real.exp (-4 * π * r * x) := Real.exp_pos _
        have hxe : Real.exp (-4 * π * r * x) * (4 * π * r * x) ≤ 1 := by
          have h1 := Real.add_one_le_exp (4 * π * r * x)
          rw [show -4 * π * r * x = -(4 * π * r * x) by ring, Real.exp_neg]
          calc (Real.exp (4 * π * r * x))⁻¹ * (4 * π * r * x)
              ≤ (Real.exp (4 * π * r * x))⁻¹ * Real.exp (4 * π * r * x) :=
                mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Real.exp_pos _).le)
            _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
        have h6w : 0 ≤ 6 * (prob.w : ℝ) - 3 := by
          have : (1 : ℝ) ≤ (prob.w : ℝ) := by exact_mod_cast prob.hw
          linarith
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos he_pos]
        have hsplit : Real.exp (-4 * π * r * x) *
              |(6 * (prob.w : ℝ) - 3) * r - 12 * π * r ^ 2 * x -
                3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * x)| ≤
            Real.exp (-4 * π * r * x) * ((6 * (prob.w : ℝ) - 3) * r +
              12 * π * r ^ 2 * x + |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * x)) := by
          refine mul_le_mul_of_nonneg_left ?_ he_pos.le
          have h1 := abs_sub ((6 * (prob.w : ℝ) - 3) * r - 12 * π * r ^ 2 * x)
            (3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * x))
          have h2 := abs_sub ((6 * (prob.w : ℝ) - 3) * r) (12 * π * r ^ 2 * x)
          rw [abs_div, abs_of_pos (by positivity : 0 < 16 * π * x)] at h1
          rw [abs_of_nonneg (mul_nonneg h6w hr_nn), abs_of_nonneg (by positivity : 0 ≤ 12 * π * r ^ 2 * x)] at h2
          linarith
        refine hsplit.trans ?_
        have hA : Real.exp (-4 * π * r * x) * ((6 * (prob.w : ℝ) - 3) * r) ≤
            (6 * (prob.w : ℝ) - 3) * S := by
          calc _ ≤ 1 * ((6 * (prob.w : ℝ) - 3) * S) := by gcongr
            _ = _ := one_mul _
        have hB : Real.exp (-4 * π * r * x) * (12 * π * r ^ 2 * x) ≤ 3 * S := by
          calc Real.exp (-4 * π * r * x) * (12 * π * r ^ 2 * x)
              = 3 * r * (Real.exp (-4 * π * r * x) * (4 * π * r * x)) := by ring
            _ ≤ 3 * r * 1 := by gcongr
            _ ≤ 3 * S := by linarith
        have hC : Real.exp (-4 * π * r * x) * (|3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * x)) ≤
            |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * x₀) := by
          calc _ ≤ 1 * (|3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * x₀)) := by gcongr
            _ = _ := one_mul _
        dsimp [B_term]
        linarith
    _ = (2 ^ prob.m : ℝ) * B_term := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        norm_cast

/-- Uniform bound on `|gwOmega prob x|` for `x ≥ x₀ > 0`. -/
lemma gwOmega_abs_le (prob : FixedWeightProblem) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {x : ℝ}, x₀ ≤ x → |gwOmega prob x| ≤ M := by
  obtain ⟨MV, hMV, hV⟩ := gwV1_abs_le prob hx₀
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob hx₀
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * x₀))
  refine ⟨MV / q₀, by positivity, fun {x} hx => ?_⟩
  have hq_ge : q₀ ≤ nullAmp prob x := (hq_bds hx).1
  have hq_pos : 0 < nullAmp prob x := lt_of_lt_of_le hq0_pos hq_ge
  unfold gwOmega
  rw [abs_div, abs_of_pos hq_pos]
  exact div_le_div₀ hMV (hV hx) hq0_pos hq_ge

/-! #### Elementary two-term shift helpers for `generalWeight_cardyV_three_term` -/

private lemma rpow_neg_alpha_two_term {α : ℝ} (hα : 0 < α) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |(1 - u) ^ (-α) - (1 + α * u)| ≤ α * (α + 1) * 2 ^ (α + 2) * u ^ 2 := by
  let g : ℝ → ℝ := fun t => (1 - t) ^ (-α) - (1 + α * t)
  let h : ℝ → ℝ := fun t => α * ((1 - t) ^ (-(α + 1)) - 1)
  have hg0 : g 0 = 0 := by simp [g]
  have hh0 : h 0 = 0 := by simp [h]
  have hderiv_g : ∀ t ∈ Icc (0 : ℝ) u, HasDerivAt g (h t) t := fun t ht => by
    have h1t : 0 < 1 - t := by linarith [ht.2, hu1]
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hrp : HasDerivAt (fun s : ℝ => (1 - s) ^ (-α))
        ((-α) * (1 - t) ^ (-α - 1) * (-1)) t := (hsub.rpow_const (Or.inl h1t.ne')).congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ => 1 + α * s) α t := by
      simpa using ((hasDerivAt_id t).const_mul α).const_add 1
    refine (hrp.sub hlin).congr_deriv ?_
    dsimp [h]
    have : -α - 1 = -(α + 1) := by ring
    rw [this]; ring
  have hderiv_h : ∀ t ∈ Icc (0 : ℝ) u, HasDerivAt h (α * (α + 1) * (1 - t) ^ (-(α + 2))) t := fun t ht => by
    have h1t : 0 < 1 - t := by linarith [ht.2, hu1]
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hrp : HasDerivAt (fun s : ℝ => (1 - s) ^ (-(α + 1)))
        ((-(α + 1)) * (1 - t) ^ (-(α + 1) - 1) * (-1)) t := (hsub.rpow_const (Or.inl h1t.ne')).congr_deriv (by ring)
    refine ((hrp.sub_const 1).const_mul α).congr_deriv ?_
    have : -(α + 1) - 1 = -(α + 2) := by ring
    rw [this]; ring
  have hM_h : ∀ t ∈ Icc (0 : ℝ) u, ‖α * (α + 1) * (1 - t) ^ (-(α + 2))‖ ≤ α * (α + 1) * 2 ^ (α + 2) := fun t ht => by
    have h1t : 1 / 2 ≤ 1 - t := by linarith [ht.2, hu1]
    have hpow : (1 - t) ^ (-(α + 2)) ≤ 2 ^ (α + 2) := by
      calc (1 - t) ^ (-(α + 2)) ≤ (1 / 2 : ℝ) ^ (-(α + 2)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h1t (by linarith)
        _ = 2 ^ (α + 2) := by
            rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr
  have hh_bd : ∀ t ∈ Icc (0 : ℝ) u, ‖h t‖ ≤ α * (α + 1) * 2 ^ (α + 2) * u := fun t ht => by
    have hmv := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s (hs : s ∈ Icc (0 : ℝ) t) => (hderiv_h s ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt)
      (fun s (hs : s ∈ Icc (0 : ℝ) t) => hM_h s ⟨hs.1, hs.2.trans ht.2⟩)
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmv
    exact (Real.norm_eq_abs _).le.trans (hmv.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
  have hmv_g := (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (ht : t ∈ Icc (0 : ℝ) u) => (hderiv_g t ht).hasDerivWithinAt)
    hh_bd (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0)
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu0] at hmv_g
  simpa [g, sq, mul_assoc] using hmv_g

private lemma exp_neg_two_term {δ : ℝ} (hδ : 0 ≤ δ) :
    |Real.exp (-δ) - (1 - δ)| ≤ δ ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) δ, HasDerivAt f (1 - Real.exp (-t)) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    refine (h1.sub h2).congr_deriv ?_; ring
  have hge0 : 0 ≤ f δ := by dsimp [f]; linarith [Real.add_one_le_exp (-δ)]
  have hle_half : f δ ≤ δ ^ 2 / 2 := by
    let g : ℝ → ℝ := fun t => t ^ 2 / 2 - f t
    have hg0 : g 0 = 0 := by simp [g, f]
    have hdg : ∀ t ∈ Icc (0 : ℝ) δ, HasDerivAt g (t - (1 - Real.exp (-t))) t := fun t ht => by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
      exact h1.sub (hderiv t ht)
    have hmono : MonotoneOn g (Icc 0 δ) := monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
      (fun t ht => (hdg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hdg t (interior_subset ht)).deriv]
        linarith [Real.add_one_le_exp (-t)])
    have := hmono (left_mem_Icc.mpr hδ) (right_mem_Icc.mpr hδ) hδ
    rw [hg0] at this; dsimp [g] at this; linarith
  rw [abs_of_nonneg hge0]
  exact hle_half

private lemma besselI_real_two_term (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {y : ℝ}, 18 ≤ y →
      |besselI p y / besselAs y - (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * y))| ≤ C / y ^ 2 := by
  obtain ⟨Cp, hCp_pos, hCp⟩ := besselIC_two_term_sharp p
  refine ⟨Cp * √(2 * π) * 3, by positivity, fun {y} hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hAs_pos : 0 < besselAs y := besselAs_pos hy0
  have h2t := hCp (w := (y : ℂ)) (by simpa using (by linarith : (2 : ℝ) ≤ y))
    (by rw [Complex.norm_real, Real.norm_of_nonneg hy0.le]; exact hy)
  have htwo_eq : besselTwoTermP p (y : ℂ) =
      ((besselAs y * (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * y)) : ℝ) : ℂ) := by
    unfold besselTwoTermP besselOneTerm besselAs
    have hlog : Complex.log (y : ℂ) = (Real.log y : ℂ) := (Complex.ofReal_log hy0.le).symm
    have hsqrt_inv : Complex.exp (-(1 / 2 : ℂ) * (Real.log y : ℂ)) = (((√y)⁻¹ : ℝ) : ℂ) := by
      rw [show -(1 / 2 : ℂ) * (Real.log y : ℂ) = ((-(1 / 2) * Real.log y : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hy0.le, Real.rpow_def_of_pos hy0]
      congr 1; ring
    have hsq_eq : ((√(2 * π * y) : ℝ) : ℂ) = ((√(2 * π) : ℝ) : ℂ) * ((√y : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.sqrt_mul (by positivity)]
    have hsqy : ((√y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy0).ne'
    have hsq2 : ((√(2 * π) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hlog, hsqrt_inv]
    push_cast
    rw [← Complex.ofReal_exp, hsq_eq]
    field_simp [hsqy, hsq2, Complex.ofReal_ne_zero.mpr hy0.ne']
  rw [besselIC_ofReal, htwo_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hy0.le] at h2t
  have hdiv_eq : besselI p y / besselAs y - (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * y)) =
      (besselI p y - besselAs y * (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * y))) / besselAs y := by
    field_simp [hAs_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hAs_pos]
  have hrexp : Real.exp y * y ^ (-(5 : ℝ) / 2) / besselAs y = √(2 * π) / y ^ 2 := by
    unfold besselAs
    have hsq : √(2 * π * y) = √(2 * π) * √y := Real.sqrt_mul (by positivity) y
    have hr5 : y ^ (-(5 : ℝ) / 2) * √y = (y ^ 2)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy0]
      norm_num [Real.rpow_neg hy0.le]
    rw [hsq, div_div_eq_mul_div]
    calc Real.exp y * y ^ (-(5 : ℝ) / 2) * (√(2 * π) * √y) / Real.exp y
        = (Real.exp y / Real.exp y) * (√(2 * π) * (y ^ (-(5 : ℝ) / 2) * √y)) := by ring
      _ = 1 * (√(2 * π) * (y ^ 2)⁻¹) := by rw [div_self (Real.exp_pos y).ne', hr5]
      _ = √(2 * π) / y ^ 2 := by rw [one_mul, div_eq_mul_inv]
  have hr2 : y ^ (-(1 : ℝ) / 2) / besselAs y ≤ 2 * √(2 * π) / y ^ 2 := by
    unfold besselAs
    have hsq : √(2 * π * y) = √(2 * π) * √y := Real.sqrt_mul (by positivity) y
    have hr1 : y ^ (-(1 : ℝ) / 2) * √y = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy0]; norm_num
    have hexp_ge : y ^ 2 / 2 ≤ Real.exp y := by
      have := Real.sum_le_exp_of_nonneg hy0.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      nlinarith
    rw [hsq, div_div_eq_mul_div]
    calc y ^ (-(1 : ℝ) / 2) * (√(2 * π) * √y) / Real.exp y
        = √(2 * π) * (y ^ (-(1 : ℝ) / 2) * √y) / Real.exp y := by ring
      _ = √(2 * π) / Real.exp y := by rw [hr1, mul_one]
      _ ≤ √(2 * π) / (y ^ 2 / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_ge
      _ = 2 * √(2 * π) / y ^ 2 := by ring
  calc |besselI p y - besselAs y * (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * y))| / besselAs y
      ≤ Cp * (Real.exp y * y ^ (-(5 : ℝ) / 2) + y ^ (-(1 : ℝ) / 2)) / besselAs y :=
        div_le_div_of_nonneg_right h2t hAs_pos.le
    _ = Cp * (Real.exp y * y ^ (-(5 : ℝ) / 2) / besselAs y + y ^ (-(1 : ℝ) / 2) / besselAs y) := by ring
    _ ≤ Cp * (√(2 * π) / y ^ 2 + 2 * √(2 * π) / y ^ 2) := by
        rw [hrexp]; gcongr
    _ = Cp * √(2 * π) * 3 / y ^ 2 := by ring

private lemma three_factor_two_term_err {A B C a₁ b₁ c₁ q eA eB eC M_a M_b M_c K_A K_B K_C c : ℝ}
    (hc : 1 ≤ c) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hMa : |a₁| ≤ M_a) (hMb : q * |b₁| ≤ M_b) (hMc : |c₁| ≤ M_c)
    (hA : A = 1 + a₁ / c + eA) (hB : B = q * (1 + b₁ / c) + eB) (hC : C = 1 + c₁ / c + eC)
    (heA : |eA| ≤ K_A / c ^ 2) (heB : |eB| ≤ K_B / c ^ 2) (heC : |eC| ≤ K_C / c ^ 2)
    (hKA : 0 ≤ K_A) (hKB : 0 ≤ K_B) (hKC : 0 ≤ K_C) :
    |A * B * C - q * (1 + (a₁ + b₁ + c₁) / c)| ≤
      (M_a * M_b + M_a * M_c + M_b * M_c + M_a * M_b * M_c +
        K_A * (1 + M_b + K_B) * (1 + M_c + K_C) +
        (1 + M_a) * K_B * (1 + M_c + K_C) +
        (1 + M_a) * (1 + M_b) * K_C) / c ^ 2 := by
  have hc0 : 0 < c := by linarith
  have hc2 : 0 < c ^ 2 := by positivity
  have hMa0 : 0 ≤ M_a := (abs_nonneg _).trans hMa
  have hMb0 : 0 ≤ M_b := (mul_nonneg hq0 (abs_nonneg _)).trans hMb
  have hMc0 : 0 ≤ M_c := (abs_nonneg _).trans hMc
  have hA1 : |1 + a₁ / c| ≤ 1 + M_a := by
    calc |1 + a₁ / c| ≤ 1 + |a₁| / c := (abs_add_le _ _).trans (by rw [abs_one, abs_div, abs_of_pos hc0])
      _ ≤ 1 + M_a := by linarith [div_le_self hMa0 hc, div_le_div_of_nonneg_right hMa hc0.le]
  have hB1 : |q * (1 + b₁ / c)| ≤ 1 + M_b := by
    rw [show q * (1 + b₁ / c) = q + q * b₁ / c by ring]
    calc |q + q * b₁ / c| ≤ |q| + |q * b₁ / c| := abs_add_le _ _
      _ = q + q * |b₁| / c := by rw [abs_of_nonneg hq0, abs_div, abs_mul, abs_of_nonneg hq0, abs_of_pos hc0]
      _ ≤ 1 + M_b := by linarith [div_le_self hMb0 hc, div_le_div_of_nonneg_right hMb hc0.le]
  have hB_tot : |B| ≤ 1 + M_b + K_B := by
    rw [hB]
    have heB1 : |eB| ≤ K_B := heB.trans (div_le_self hKB (by nlinarith))
    exact (abs_add_le _ _).trans (add_le_add hB1 heB1)
  have hC_tot : |C| ≤ 1 + M_c + K_C := by
    rw [hC]
    have hC1 : |1 + c₁ / c| ≤ 1 + M_c := by
      calc |1 + c₁ / c| ≤ 1 + |c₁| / c := (abs_add_le _ _).trans (by rw [abs_one, abs_div, abs_of_pos hc0])
        _ ≤ 1 + M_c := by linarith [div_le_self hMc0 hc, div_le_div_of_nonneg_right hMc hc0.le]
    have heC1 : |eC| ≤ K_C := heC.trans (div_le_self hKC (by nlinarith))
    exact (abs_add_le _ _).trans (add_le_add hC1 heC1)
  have hid : A * B * C - q * (1 + (a₁ + b₁ + c₁) / c) =
      eA * B * C + (1 + a₁ / c) * eB * C + (1 + a₁ / c) * (q * (1 + b₁ / c)) * eC +
        (q * (a₁ * b₁ + a₁ * c₁ + b₁ * c₁) / c ^ 2 + q * a₁ * b₁ * c₁ / c ^ 3) := by
    rw [hA, hB, hC]; ring
  rw [hid]
  have ht1 : |eA * B * C| ≤ K_A * (1 + M_b + K_B) * (1 + M_c + K_C) / c ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |eA| * |B| * |C|
        ≤ (K_A / c ^ 2) * (1 + M_b + K_B) * (1 + M_c + K_C) := by gcongr
      _ = _ := by ring
  have ht2 : |(1 + a₁ / c) * eB * C| ≤ (1 + M_a) * K_B * (1 + M_c + K_C) / c ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |1 + a₁ / c| * |eB| * |C|
        ≤ (1 + M_a) * (K_B / c ^ 2) * (1 + M_c + K_C) := by gcongr
      _ = _ := by ring
  have ht3 : |(1 + a₁ / c) * (q * (1 + b₁ / c)) * eC| ≤ (1 + M_a) * (1 + M_b) * K_C / c ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |1 + a₁ / c| * |q * (1 + b₁ / c)| * |eC|
        ≤ (1 + M_a) * (1 + M_b) * (K_C / c ^ 2) := by gcongr
      _ = _ := by ring
  have ht4 : |q * (a₁ * b₁ + a₁ * c₁ + b₁ * c₁) / c ^ 2 + q * a₁ * b₁ * c₁ / c ^ 3| ≤
      (M_a * M_b + M_a * M_c + M_b * M_c + M_a * M_b * M_c) / c ^ 2 := by
    have h4a : |q * (a₁ * b₁ + a₁ * c₁ + b₁ * c₁)| ≤ M_a * M_b + M_a * M_c + M_b * M_c := by
      have : q * (a₁ * b₁ + a₁ * c₁ + b₁ * c₁) = a₁ * (q * b₁) + q * (a₁ * c₁) + (q * b₁) * c₁ := by ring
      rw [this]
      have p1 : |a₁ * (q * b₁)| ≤ M_a * M_b := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq0]; exact mul_le_mul hMa hMb (by positivity) hMa0
      have p2 : |q * (a₁ * c₁)| ≤ M_a * M_c := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq0]
        calc q * (|a₁| * |c₁|) ≤ 1 * (M_a * M_c) := by gcongr
          _ = M_a * M_c := one_mul _
      have p3 : |(q * b₁) * c₁| ≤ M_b * M_c := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq0]; exact mul_le_mul hMb hMc (abs_nonneg _) hMb0
      calc |a₁ * (q * b₁) + q * (a₁ * c₁) + (q * b₁) * c₁|
          ≤ |a₁ * (q * b₁) + q * (a₁ * c₁)| + |(q * b₁) * c₁| := abs_add_le _ _
        _ ≤ |a₁ * (q * b₁)| + |q * (a₁ * c₁)| + |(q * b₁) * c₁| := by
            linarith [abs_add_le (a₁ * (q * b₁)) (q * (a₁ * c₁))]
        _ ≤ M_a * M_b + M_a * M_c + M_b * M_c := by linarith
    have h4b : |q * a₁ * b₁ * c₁| / c ^ 3 ≤ M_a * M_b * M_c / c ^ 2 := by
      have hnum : |q * a₁ * b₁ * c₁| ≤ M_a * M_b * M_c := by
        rw [show q * a₁ * b₁ * c₁ = a₁ * (q * b₁) * c₁ by ring, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg hq0]
        exact mul_le_mul (mul_le_mul hMa hMb (by positivity) hMa0) hMc (abs_nonneg _) (by positivity)
      calc |q * a₁ * b₁ * c₁| / c ^ 3
          ≤ (M_a * M_b * M_c) / c ^ 3 := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (M_a * M_b * M_c) / c ^ 2 := div_le_div_of_nonneg_left (by positivity) hc2 (by nlinarith)
    calc |q * (a₁ * b₁ + a₁ * c₁ + b₁ * c₁) / c ^ 2 + q * a₁ * b₁ * c₁ / c ^ 3|
        ≤ |q * (a₁ * b₁ + a₁ * c₁ + b₁ * c₁)| / c ^ 2 + |q * a₁ * b₁ * c₁| / c ^ 3 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_div, abs_div, abs_of_pos hc2, abs_of_pos (by positivity : 0 < c ^ 3)]
      _ ≤ (M_a * M_b + M_a * M_c + M_b * M_c) / c ^ 2 + M_a * M_b * M_c / c ^ 2 :=
          add_le_add (div_le_div_of_nonneg_right h4a hc2.le) h4b
      _ = _ := by ring
  calc |eA * B * C + (1 + a₁ / c) * eB * C + (1 + a₁ / c) * (q * (1 + b₁ / c)) * eC +
          (q * (a₁ * b₁ + a₁ * c₁ + b₁ * c₁) / c ^ 2 + q * a₁ * b₁ * c₁ / c ^ 3)|
      ≤ |eA * B * C| + |(1 + a₁ / c) * eB * C| + |(1 + a₁ / c) * (q * (1 + b₁ / c)) * eC| +
          |q * (a₁ * b₁ + a₁ * c₁ + b₁ * c₁) / c ^ 2 + q * a₁ * b₁ * c₁ / c ^ 3| := by
        have h1 := abs_add_le (eA * B * C + (1 + a₁ / c) * eB * C + (1 + a₁ / c) * (q * (1 + b₁ / c)) * eC)
          (q * (a₁ * b₁ + a₁ * c₁ + b₁ * c₁) / c ^ 2 + q * a₁ * b₁ * c₁ / c ^ 3)
        have h2 := abs_add_le (eA * B * C + (1 + a₁ / c) * eB * C) ((1 + a₁ / c) * (q * (1 + b₁ / c)) * eC)
        have h3 := abs_add_le (eA * B * C) ((1 + a₁ / c) * eB * C)
        linarith
    _ ≤ K_A * (1 + M_b + K_B) * (1 + M_c + K_C) / c ^ 2 +
          (1 + M_a) * K_B * (1 + M_c + K_C) / c ^ 2 +
          (1 + M_a) * (1 + M_b) * K_C / c ^ 2 +
          (M_a * M_b + M_a * M_c + M_b * M_c + M_a * M_b * M_c) / c ^ 2 :=
        add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
    _ = _ := by ring

private lemma kernelKC_shift_eq_besselIC' (w : ℕ) (_hw : 1 ≤ w) {c' r : ℝ}
    (hc' : 0 < c') (hr : 12 * r / c' ≤ 1 / 2) (b : ℂ) :
    let rad : ℝ := Real.sqrt (1 - 12 * r / c')
    let z₀ : ℂ := (c' : ℂ) * tipL b
    kernelKC w ((c' / 12 - r : ℝ) : ℂ) ((c' : ℂ) * b ^ 2 / 3) =
      (2 * b) ^ (w - 1) * ((rad ^ (-((w - 1 : ℕ) : ℤ)) : ℝ) : ℂ) * besselIC (w - 1) ((rad : ℂ) * z₀) := by
  intro rad z₀
  have hrad_pos : 0 < rad := Real.sqrt_pos.mpr (by linarith)
  have hrad_sq : rad ^ 2 = 1 - 12 * r / c' := Real.sq_sqrt (by linarith)
  unfold kernelKC besselIC
  have hz_sq : ((rad : ℂ) * z₀) ^ 2 / 4 =
      4 * (Real.pi : ℂ) ^ 2 * ((c' / 12 - r : ℝ) : ℂ) * ((c' : ℂ) * b ^ 2 / 3) := by
    have hrad_c : (rad : ℂ) ^ 2 = ((1 - 12 * r / c' : ℝ) : ℂ) := by exact_mod_cast hrad_sq
    rw [mul_pow, hrad_c]
    dsimp [z₀]; unfold tipL
    push_cast
    field_simp [hc'.ne']
    ring
  rw [hz_sq]
  have hrad_inv : ((rad ^ (-((w - 1 : ℕ) : ℤ)) : ℝ) : ℂ) * (rad : ℂ) ^ (w - 1) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ hrad_pos.ne')]
    rfl
  have hpref : (2 * b) ^ (w - 1) * ((rad ^ (-((w - 1 : ℕ) : ℤ)) : ℝ) : ℂ) * (((rad : ℂ) * z₀) / 2) ^ (w - 1) =
      (2 * (Real.pi : ℂ) * ((c' : ℂ) * b ^ 2 / 3)) ^ (w - 1) := by
    have hzs : ((rad : ℂ) * z₀) / 2 = (rad : ℂ) * ((c' : ℂ) * (Real.pi : ℂ) * b / 3) := by
      dsimp [z₀]; unfold tipL; push_cast; ring
    rw [hzs]
    nth_rw 2 [mul_pow]
    calc (2 * b) ^ (w - 1) * ((rad ^ (-((w - 1 : ℕ) : ℤ)) : ℝ) : ℂ) *
          ((rad : ℂ) ^ (w - 1) * ((c' : ℂ) * (Real.pi : ℂ) * b / 3) ^ (w - 1))
        = (((rad ^ (-((w - 1 : ℕ) : ℤ)) : ℝ) : ℂ) * (rad : ℂ) ^ (w - 1)) *
            ((2 * b) ^ (w - 1) * ((c' : ℂ) * (Real.pi : ℂ) * b / 3) ^ (w - 1)) := by ring
      _ = 1 * (2 * b * ((c' : ℂ) * (Real.pi : ℂ) * b / 3)) ^ (w - 1) := by
          rw [hrad_inv, ← mul_pow]
      _ = (2 * (Real.pi : ℂ) * ((c' : ℂ) * b ^ 2 / 3)) ^ (w - 1) := by ring
  calc (2 * (Real.pi : ℂ) * ((c' : ℂ) * b ^ 2 / 3)) ^ (w - 1) *
        besselSC (w - 1) (4 * (Real.pi : ℂ) ^ 2 * ((c' / 12 - r : ℝ) : ℂ) * ((c' : ℂ) * b ^ 2 / 3))
      = ((2 * b) ^ (w - 1) * ((rad ^ (-((w - 1 : ℕ) : ℤ)) : ℝ) : ℂ) * (((rad : ℂ) * z₀) / 2) ^ (w - 1)) *
          besselSC (w - 1) (4 * (Real.pi : ℂ) ^ 2 * ((c' / 12 - r : ℝ) : ℂ) * ((c' : ℂ) * b ^ 2 / 3)) := by
          rw [hpref]
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
/-- **Three-term real Cardy weight asymptotic (`ctu:weight`, `ctu:V-exp-A`)**:
for every `prob : FixedWeightProblem` and `x₀ > 0`, uniformly on `x ≥ x₀` and `c ≥ c₀`:
`|prob.cardyV (c / 12) (c * x ^ 2 / 3) / ((2x)^{w-1} as(c L(x))) - (Q(e^{-4π x}) + V₁^{(w,Q)}(x) / c)| ≤ C / c²`. -/
theorem generalWeight_cardyV_three_term (prob : FixedWeightProblem) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ c₀ C : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧
      ∀ {c x : ℝ}, c₀ ≤ c → x₀ ≤ x →
        |prob.cardyV (c / 12) (c * x ^ 2 / 3) /
            ((2 * x) ^ (prob.w - 1) * Bessel.besselAs (c * Bessel.besselL x)) -
          (nullAmp prob x + gwV1 prob x / c)| ≤ C / c ^ 2 := by
  have hw := prob.hw
  set p : ℕ := prob.w - 1
  set S : ℝ := prob.totalShift
  have hS : 0 ≤ S := prob.totalShift_nonneg
  obtain ⟨CI, hCI_pos, hI2⟩ := besselI_real_two_term p
  let α : ℝ := (2 * (p : ℝ) + 1) / 4
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let c₀ : ℝ := max (max 1 (24 * S)) (36 / (2 * π * x₀ / 3))
  let M_a : ℝ := (6 * (p : ℝ) + 3) * S
  let M_b : ℝ := 3 * S
  let M_c : ℝ := |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * x₀)
  let K_A : ℝ := α * (α + 1) * 2 ^ (α + 2) * (12 * S) ^ 2
  let K_B : ℝ := 120 * S ^ 2
  let K_C : ℝ := 4 * CI / (2 * π * x₀ / 3) ^ 2 +
    |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * x₀) * (24 * S)
  let C_s : ℝ := M_a * M_b + M_a * M_c + M_b * M_c + M_a * M_b * M_c +
    K_A * (1 + M_b + K_B) * (1 + M_c + K_C) +
    (1 + M_a) * K_B * (1 + M_c + K_C) +
    (1 + M_a) * (1 + M_b) * K_C
  have hMa0 : 0 ≤ M_a := by dsimp [M_a]; positivity
  have hMb0 : 0 ≤ M_b := by dsimp [M_b]; positivity
  have hMc0 : 0 ≤ M_c := by dsimp [M_c]; positivity
  have hKA0 : 0 ≤ K_A := by dsimp [K_A]; positivity
  have hKB0 : 0 ≤ K_B := by dsimp [K_B]; positivity
  have hKC0 : 0 ≤ K_C := by dsimp [K_C]; positivity
  have hCs0 : 0 ≤ C_s := by dsimp [C_s]; positivity
  refine ⟨c₀, (2 ^ prob.m : ℝ) * C_s + 1, le_max_left _ _, by positivity, fun {c x} hc hx => ?_⟩
  have hcm : max 1 (24 * S) ≤ c := (le_max_left _ _).trans hc
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcm
  have hcS : 24 * S ≤ c := (le_max_right _ _).trans hcm
  have hc36 : 36 / (2 * π * x₀ / 3) ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  let z₀ : ℝ := c * (2 * π * x / 3)
  have hz0_ge36 : 36 ≤ z₀ := by
    have h1 : 36 ≤ c * (2 * π * x₀ / 3) := (div_le_iff₀ (by positivity)).mp hc36
    have h2 : c * (2 * π * x₀ / 3) ≤ z₀ := by dsimp [z₀]; gcongr
    linarith
  have hz0_pos : 0 < z₀ := by linarith
  have hAs_pos : 0 < besselAs z₀ := besselAs_pos hz0_pos
  have hden_pos : 0 < (2 * x) ^ p * besselAs z₀ := by positivity
  have h6w_eq : 6 * (prob.w : ℝ) - 3 = 6 * (p : ℝ) + 3 := by
    have : (prob.w : ℝ) = (p : ℝ) + 1 := by
      dsimp [p]; exact_mod_cast (Nat.sub_add_cancel hw).symm
    linarith
  have hterm : ∀ s : Finset (Fin prob.m),
      |kernelK prob.w (c / 12 - prob.shiftSum s) (c * x ^ 2 / 3) / ((2 * x) ^ p * besselAs z₀) -
        Real.exp (-4 * π * prob.shiftSum s * x) *
          (1 + ((6 * (prob.w : ℝ) - 3) * prob.shiftSum s - 12 * π * prob.shiftSum s ^ 2 * x -
            3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * x)) / c)| ≤ C_s / c ^ 2 := by
    intro s
    set r : ℝ := prob.shiftSum s
    have hr_nn : 0 ≤ r := prob.shiftSum_nonneg s
    have hr_le : r ≤ S := prob.shiftSum_le_totalShift s
    let u : ℝ := 12 * r / c
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hu1 : u ≤ 1 / 2 := by dsimp [u]; rw [div_le_iff₀ hc0]; linarith
    let rad : ℝ := Real.sqrt (1 - u)
    have hrad_ge : 1 / 2 ≤ rad := by
      dsimp [rad]; rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
    have hrad_le1 : rad ≤ 1 := by
      dsimp [rad]; exact Real.sqrt_le_one.mpr (by linarith)
    have hrad_pos : 0 < rad := by linarith
    have hrad_sq : rad ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
    have hK_c := kernelKC_shift_eq_besselIC' prob.w hw hc0 hu1 (x : ℂ)
    dsimp only at hK_c
    rw [show ((c : ℂ) * (x : ℂ) ^ 2 / 3) = ((c * x ^ 2 / 3 : ℝ) : ℂ) by push_cast; ring,
      kernelKC_ofReal prob.w hw] at hK_c
    have hzs_c : (rad : ℂ) * ((c : ℂ) * tipL (x : ℂ)) = ((rad * z₀ : ℝ) : ℂ) := by
      unfold tipL; dsimp [z₀]; push_cast; ring
    rw [hzs_c, besselIC_ofReal] at hK_c
    have hK_r : kernelK prob.w (c / 12 - r) (c * x ^ 2 / 3) =
        (2 * x) ^ p * rad ^ (-(p : ℤ)) * besselI p (rad * z₀) := by
      have hc2 : ((kernelK prob.w (c / 12 - r) (c * x ^ 2 / 3) : ℝ) : ℂ) =
          (((2 * x) ^ p * rad ^ (-(p : ℤ)) * besselI p (rad * z₀) : ℝ) : ℂ) := by
        simpa [p, u, rad] using hK_c
      exact Complex.ofReal_inj.mp hc2
    have hzs_ge18 : 18 ≤ rad * z₀ := by nlinarith
    have hzs_pos : 0 < rad * z₀ := by linarith
    have hAs_zs_pos : 0 < besselAs (rad * z₀) := besselAs_pos hzs_pos
    have has_ratio : besselAs (rad * z₀) / besselAs z₀ =
        rad ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 - rad) * z₀) := by
      unfold besselAs
      have hsq : Real.sqrt (2 * π * (rad * z₀)) = Real.sqrt (2 * π * z₀) * Real.sqrt rad := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      have hexp : Real.exp (rad * z₀) = Real.exp z₀ * Real.exp (-(1 - rad) * z₀) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsq, hexp, Real.sqrt_eq_rpow rad, Real.rpow_neg hrad_pos.le]
      field_simp [(Real.rpow_pos_of_pos hrad_pos _).ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π * z₀)).ne', (Real.exp_pos z₀).ne']
    let A : ℝ := (1 - u) ^ (-α)
    let B : ℝ := Real.exp (-(1 - rad) * z₀)
    let C : ℝ := besselI p (rad * z₀) / besselAs (rad * z₀)
    have hA_eq : rad ^ (-(p : ℤ)) * rad ^ (-(1 / 2 : ℝ)) = A := by
      have hrp1 : rad ^ (-(p : ℤ)) * rad ^ (-(1 / 2 : ℝ)) = rad ^ (-((p : ℝ) + 1 / 2)) := by
        rw [← Real.rpow_intCast rad (-(p : ℤ)), ← Real.rpow_add hrad_pos]
        congr 1; push_cast; ring
      rw [hrp1]
      dsimp [A, rad, α]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
      congr 1; ring
    have hprod_eq : kernelK prob.w (c / 12 - r) (c * x ^ 2 / 3) / ((2 * x) ^ p * besselAs z₀) =
        A * B * C := by
      rw [hK_r, ← hA_eq]
      dsimp [B, C]
      have h1 : (2 * x) ^ p * rad ^ (-(p : ℤ)) * besselI p (rad * z₀) / ((2 * x) ^ p * besselAs z₀) =
          rad ^ (-(p : ℤ)) * (besselAs (rad * z₀) / besselAs z₀) *
            (besselI p (rad * z₀) / besselAs (rad * z₀)) := by
        field_simp [(pow_pos (by positivity : 0 < 2 * x) p).ne', hAs_pos.ne', hAs_zs_pos.ne']
      rw [h1, has_ratio]; ring
    rw [hprod_eq]
    let a₁ : ℝ := (6 * (p : ℝ) + 3) * r
    let eA : ℝ := A - (1 + a₁ / c)
    have ha1_eq : α * u = a₁ / c := by dsimp [α, u, a₁]; ring
    have heA : |eA| ≤ K_A / c ^ 2 := by
      dsimp [eA, A]
      rw [← ha1_eq]
      calc |(1 - u) ^ (-α) - (1 + α * u)|
          ≤ α * (α + 1) * 2 ^ (α + 2) * u ^ 2 := rpow_neg_alpha_two_term hα_pos hu0 hu1
        _ = α * (α + 1) * 2 ^ (α + 2) * (12 * r) ^ 2 / c ^ 2 := by dsimp [u]; ring
        _ ≤ K_A / c ^ 2 := by dsimp [K_A]; gcongr
    let q : ℝ := Real.exp (-4 * π * r * x)
    let b₁ : ℝ := -(12 * π * r ^ 2 * x)
    let eB : ℝ := B - q * (1 + b₁ / c)
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    have hrx_nn : 0 ≤ r * x := mul_nonneg hr_nn hx0.le
    have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [Real.pi_pos, hrx_nn])
    have hq_y1 : q * (4 * π * r * x) ≤ 1 := by
      dsimp [q]; rw [show -4 * π * r * x = -(4 * π * r * x) by ring, Real.exp_neg]
      calc (Real.exp (4 * π * r * x))⁻¹ * (4 * π * r * x)
          ≤ (Real.exp (4 * π * r * x))⁻¹ * Real.exp (4 * π * r * x) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (4 * π * r * x)]) (by positivity)
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    have hq_y2 : q * (4 * π * r * x) ^ 2 ≤ 2 := by
      dsimp [q]; rw [show -4 * π * r * x = -(4 * π * r * x) by ring, Real.exp_neg]
      have hsq_exp : (4 * π * r * x) ^ 2 / 2 ≤ Real.exp (4 * π * r * x) := by
        have h4prx : 0 ≤ 4 * π * r * x := by positivity
        have hsum := Real.sum_le_exp_of_nonneg h4prx 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith only [hsum, h4prx]
      calc (Real.exp (4 * π * r * x))⁻¹ * (4 * π * r * x) ^ 2
          ≤ (Real.exp (4 * π * r * x))⁻¹ * (2 * Real.exp (4 * π * r * x)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hsq_exp]) (by positivity)
        _ = 2 := by field_simp [(Real.exp_pos _).ne']
    have heB : |eB| ≤ K_B / c ^ 2 := by
      let δ : ℝ := (1 - rad - u / 2) * z₀
      have h1rad : 1 - rad = u / (1 + rad) := by
        have hne : 1 + rad ≠ 0 := by linarith only [hrad_pos]
        have hmul : (1 - rad) * (1 + rad) = u := by
          have : (1 - rad) * (1 + rad) = 1 - rad ^ 2 := by ring
          linarith only [this, hrad_sq]
        exact eq_div_of_mul_eq hne hmul
      have hdiff_id : 1 - rad - u / 2 = u ^ 2 / (2 * (1 + rad) ^ 2) := by
        have hne : 1 + rad ≠ 0 := by linarith
        rw [h1rad]
        have : u / (1 + rad) - u / 2 = u * (1 - rad) / (2 * (1 + rad)) := by
          field_simp [hne]; ring
        rw [this, h1rad]; field_simp [hne]
      have hη3_id : 1 - rad - u / 2 - u ^ 2 / 8 = u ^ 3 * (3 + rad) / (8 * (1 + rad) ^ 3) := by
        have hne : 1 + rad ≠ 0 := by linarith
        rw [hdiff_id]
        have hnum : 4 - (1 + rad) ^ 2 = (1 - rad) * (3 + rad) := by ring
        calc u ^ 2 / (2 * (1 + rad) ^ 2) - u ^ 2 / 8
            = u ^ 2 * (4 - (1 + rad) ^ 2) / (8 * (1 + rad) ^ 2) := by field_simp [hne]; ring
          _ = u ^ 2 * ((1 - rad) * (3 + rad)) / (8 * (1 + rad) ^ 2) := by rw [hnum]
          _ = u ^ 3 * (3 + rad) / (8 * (1 + rad) ^ 3) := by rw [h1rad]; field_simp [hne]
      have hδ_nn : 0 ≤ δ := by dsimp [δ]; rw [hdiff_id]; positivity
      have hB_eq : B = q * Real.exp (-δ) := by
        dsimp [B, q, δ, u, z₀]
        rw [← Real.exp_add]; congr 1; field_simp [hc0.ne']; ring
      have hu2z : u ^ 2 / 8 * z₀ = 12 * π * r ^ 2 * x / c := by
        dsimp [u, z₀]; field_simp [hc0.ne']; ring
      have hη3_bd : 0 ≤ δ - 12 * π * r ^ 2 * x / c ∧
          δ - 12 * π * r ^ 2 * x / c ≤ 200 * π * r ^ 3 * x / c ^ 2 := by
        have heq : δ - 12 * π * r ^ 2 * x / c =
            (u ^ 3 * (3 + rad) / (8 * (1 + rad) ^ 3)) * z₀ := by
          rw [← hu2z]; dsimp [δ]; rw [← hη3_id]; ring
        rw [heq]
        refine ⟨by positivity, ?_⟩
        have hfrac : (3 + rad) / (8 * (1 + rad) ^ 3) ≤ 4 / (8 * (3 / 2 : ℝ) ^ 3) := by
          have h1 : 3 + rad ≤ 4 := by linarith
          have h2 : (3 / 2 : ℝ) ^ 3 ≤ (1 + rad) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
          exact div_le_div₀ (by norm_num) h1 (by positivity) (by linarith)
        calc u ^ 3 * (3 + rad) / (8 * (1 + rad) ^ 3) * z₀
            = u ^ 3 * z₀ * ((3 + rad) / (8 * (1 + rad) ^ 3)) := by ring
          _ ≤ u ^ 3 * z₀ * (4 / (8 * (3 / 2 : ℝ) ^ 3)) := by gcongr
          _ = (12 * r / c) ^ 3 * (c * (2 * π * x / 3)) * (4 / 27) := by dsimp [u, z₀]; ring
          _ = 512 / 3 * π * r ^ 3 * x / c ^ 2 := by field_simp [hc0.ne']; ring
          _ ≤ 200 * π * r ^ 3 * x / c ^ 2 := by
              have hnn : 0 ≤ π * r ^ 3 * x / c ^ 2 := by positivity
              have he1 : 512 / 3 * π * r ^ 3 * x / c ^ 2 =
                  (512 / 3) * (π * r ^ 3 * x / c ^ 2) := by ring
              have he2 : 200 * π * r ^ 3 * x / c ^ 2 = 200 * (π * r ^ 3 * x / c ^ 2) := by ring
              linarith only [hnn, he1, he2]
      have hδ_le : δ ≤ 32 * π * r ^ 2 * x / c := by
        dsimp [δ]; rw [hdiff_id]
        have h1 : (3 / 2 : ℝ) ^ 2 ≤ (1 + rad) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [hrad_ge]) 2
        calc u ^ 2 / (2 * (1 + rad) ^ 2) * z₀
            ≤ u ^ 2 / (2 * (3 / 2 : ℝ) ^ 2) * z₀ := by gcongr
          _ = (12 * r / c) ^ 2 / (9 / 2) * (c * (2 * π * x / 3)) := by dsimp [u, z₀]; ring
          _ = 64 / 3 * π * r ^ 2 * x / c := by field_simp [hc0.ne']; ring
          _ ≤ 32 * π * r ^ 2 * x / c := by
              have hnn : 0 ≤ π * r ^ 2 * x / c := by positivity
              have he1 : 64 / 3 * π * r ^ 2 * x / c = (64 / 3) * (π * r ^ 2 * x / c) := by ring
              have he2 : 32 * π * r ^ 2 * x / c = 32 * (π * r ^ 2 * x / c) := by ring
              linarith only [hnn, he1, he2]
      have hdiff_exp : |Real.exp (-δ) - (1 + b₁ / c)| ≤ δ ^ 2 / 2 + (δ - 12 * π * r ^ 2 * x / c) := by
        have h1 : Real.exp (-δ) - (1 + b₁ / c) =
            (Real.exp (-δ) - (1 - δ)) - (δ - 12 * π * r ^ 2 * x / c) := by dsimp [b₁]; ring
        rw [h1]
        exact (abs_sub _ _).trans (add_le_add (exp_neg_two_term hδ_nn) (by rw [abs_of_nonneg hη3_bd.1]))
      dsimp [eB]
      rw [hB_eq, ← mul_sub, abs_mul, abs_of_nonneg hq0]
      calc q * |Real.exp (-δ) - (1 + b₁ / c)|
          ≤ q * (δ ^ 2 / 2 + (δ - 12 * π * r ^ 2 * x / c)) := mul_le_mul_of_nonneg_left hdiff_exp hq0
        _ ≤ q * ((32 * π * r ^ 2 * x / c) ^ 2 / 2 + 200 * π * r ^ 3 * x / c ^ 2) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ hη3_bd.2) hq0
            gcongr
        _ = 32 * r ^ 2 / c ^ 2 * (q * (4 * π * r * x) ^ 2) +
              50 * r ^ 2 / c ^ 2 * (q * (4 * π * r * x)) := by ring
        _ ≤ 32 * r ^ 2 / c ^ 2 * 2 + 50 * r ^ 2 / c ^ 2 * 1 := by gcongr
        _ = 114 * r ^ 2 / c ^ 2 := by ring
        _ ≤ K_B / c ^ 2 := by dsimp [K_B]; gcongr; linarith
    let c₁ : ℝ := -(3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * x))
    let eC : ℝ := C - (1 + c₁ / c)
    have hc1_eq : -(4 * (p : ℝ) ^ 2 - 1) / (8 * z₀) = c₁ / c := by
      dsimp [z₀, c₁]; field_simp [hc0.ne', hx0.ne', Real.pi_pos.ne']; ring
    have heC : |eC| ≤ K_C / c ^ 2 := by
      have h1 := hI2 hzs_ge18
      have hsplitC : eC = (C - (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * (rad * z₀)))) +
          ((4 * (p : ℝ) ^ 2 - 1) / (8 * z₀) - (4 * (p : ℝ) ^ 2 - 1) / (8 * (rad * z₀))) := by
        dsimp [eC]; rw [← hc1_eq]; ring
      rw [hsplitC]
      have hrad_inv : |1 - rad⁻¹| ≤ 2 * u := by
        have h1' : rad⁻¹ - 1 = (1 - rad) / rad := by field_simp [hrad_pos.ne']
        have h1rad : 1 - rad = u / (1 + rad) := by
          have hne : 1 + rad ≠ 0 := by linarith only [hrad_pos]
          have hmul : (1 - rad) * (1 + rad) = u := by
            have : (1 - rad) * (1 + rad) = 1 - rad ^ 2 := by ring
            linarith only [this, hrad_sq]
          exact eq_div_of_mul_eq hne hmul
        rw [abs_sub_comm, h1', abs_of_nonneg (div_nonneg (by linarith only [hrad_le1]) hrad_pos.le), h1rad, div_div]
        calc u / ((1 + rad) * rad) ≤ u / (1 * (1 / 2)) := by
              refine div_le_div_of_nonneg_left hu0 (by norm_num) ?_; nlinarith only [hrad_ge]
          _ = 2 * u := by ring
      have ht1 : |C - (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * (rad * z₀)))| ≤
          4 * CI / (2 * π * x₀ / 3) ^ 2 / c ^ 2 := by
        refine h1.trans ?_
        have hradz_sq : (1 / 4) * (c * (2 * π * x₀ / 3)) ^ 2 ≤ (rad * z₀) ^ 2 := by
          have h2 : (1 / 2) * (c * (2 * π * x₀ / 3)) ≤ rad * z₀ := by
            have : c * (2 * π * x₀ / 3) ≤ z₀ := by dsimp [z₀]; gcongr
            nlinarith
          have h3 := pow_le_pow_left₀ (by positivity) h2 2
          linarith [show ((1 / 2 : ℝ) * (c * (2 * π * x₀ / 3))) ^ 2 =
            (1 / 4) * (c * (2 * π * x₀ / 3)) ^ 2 by ring]
        calc CI / (rad * z₀) ^ 2
            ≤ CI / ((1 / 4) * (c * (2 * π * x₀ / 3)) ^ 2) :=
              div_le_div_of_nonneg_left hCI_pos.le (by positivity) hradz_sq
          _ = 4 * CI / (2 * π * x₀ / 3) ^ 2 / c ^ 2 := by
              field_simp [hc0.ne', (by positivity : (2 * π * x₀ / 3) ≠ 0)]
      have ht2 : |(4 * (p : ℝ) ^ 2 - 1) / (8 * z₀) - (4 * (p : ℝ) ^ 2 - 1) / (8 * (rad * z₀))| ≤
          |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * x₀) * (24 * S) / c ^ 2 := by
        have hrew : (4 * (p : ℝ) ^ 2 - 1) / (8 * z₀) - (4 * (p : ℝ) ^ 2 - 1) / (8 * (rad * z₀)) =
            (3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * x * c)) * (1 - rad⁻¹) := by
          dsimp [z₀]; field_simp [hc0.ne', hx0.ne', Real.pi_pos.ne', hrad_pos.ne']; ring
        rw [hrew, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 16 * π * x * c)]
        calc |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * x * c) * |1 - rad⁻¹|
            ≤ |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * x₀ * c) * (2 * u) := by gcongr
          _ = |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * x₀) * (24 * r) / c ^ 2 := by
              dsimp [u]; field_simp [hc0.ne', hx₀.ne', Real.pi_pos.ne']; ring
          _ ≤ |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * x₀) * (24 * S) / c ^ 2 := by gcongr
      calc |(C - (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * (rad * z₀)))) +
              ((4 * (p : ℝ) ^ 2 - 1) / (8 * z₀) - (4 * (p : ℝ) ^ 2 - 1) / (8 * (rad * z₀)))|
          ≤ |C - (1 - (4 * (p : ℝ) ^ 2 - 1) / (8 * (rad * z₀)))| +
              |(4 * (p : ℝ) ^ 2 - 1) / (8 * z₀) - (4 * (p : ℝ) ^ 2 - 1) / (8 * (rad * z₀))| := abs_add_le _ _
        _ ≤ (4 * CI / (2 * π * x₀ / 3) ^ 2) / c ^ 2 +
              (|3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * x₀) * (24 * S)) / c ^ 2 := add_le_add ht1 ht2
        _ = K_C / c ^ 2 := by dsimp [K_C]; ring
    have hMa : |a₁| ≤ M_a := by
      dsimp [a₁, M_a]; rw [abs_of_nonneg (by positivity)]; gcongr
    have hMb : q * |b₁| ≤ M_b := by
      dsimp [b₁, M_b]
      rw [abs_neg, abs_of_nonneg (by positivity)]
      calc q * (12 * π * r ^ 2 * x) = 3 * r * (q * (4 * π * r * x)) := by ring
        _ ≤ 3 * r * 1 := by gcongr
        _ ≤ 3 * S := by linarith
    have hMc : |c₁| ≤ M_c := by
      dsimp [c₁, M_c]; rw [abs_neg, abs_div, abs_of_pos (by positivity : 0 < 16 * π * x)]; gcongr
    have hcomb := three_factor_two_term_err (A := A) (B := B) (C := C) hc1 hq0 hq1 hMa hMb hMc
      (by dsimp [eA]; ring) (by dsimp [eB]; ring) (by dsimp [eC]; ring)
      heA heB heC hKA0 hKB0 hKC0
    have hrhs_eq : q * (1 + (a₁ + b₁ + c₁) / c) =
        Real.exp (-4 * π * r * x) *
          (1 + ((6 * (prob.w : ℝ) - 3) * r - 12 * π * r ^ 2 * x -
            3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * x)) / c) := by
      dsimp [q, a₁, b₁, c₁]; rw [h6w_eq]; ring
    rw [hrhs_eq] at hcomb
    exact hcomb
  -- Sum over `s : Finset (Fin prob.m)`
  have hV_sum : prob.cardyV (c / 12) (c * x ^ 2 / 3) / ((2 * x) ^ p * besselAs z₀) =
      ∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card *
        (kernelK prob.w (c / 12 - prob.shiftSum s) (c * x ^ 2 / 3) / ((2 * x) ^ p * besselAs z₀)) := by
    unfold FixedWeightProblem.cardyV
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hQ_sum : nullAmp prob x + gwV1 prob x / c =
      ∑ s : Finset (Fin prob.m), (-1 : ℝ) ^ s.card *
        (Real.exp (-4 * π * prob.shiftSum s * x) *
          (1 + ((6 * (prob.w : ℝ) - 3) * prob.shiftSum s - 12 * π * prob.shiftSum s ^ 2 * x -
            3 * (4 * (p : ℝ) ^ 2 - 1) / (16 * π * x)) / c)) := by
    unfold nullAmp gwV1
    rw [prob.nullPoly_eq_sum (Real.exp_pos _).le, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hexp : (Real.exp (-4 * π * x)) ^ prob.shiftSum s = Real.exp (-4 * π * prob.shiftSum s * x) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
    rw [hexp]; ring
  change |prob.cardyV (c / 12) (c * x ^ 2 / 3) / ((2 * x) ^ p * besselAs z₀) -
      (nullAmp prob x + gwV1 prob x / c)| ≤ ((2 ^ prob.m : ℝ) * C_s + 1) / c ^ 2
  rw [hV_sum, hQ_sum, ← Finset.sum_sub_distrib]
  calc |∑ s : Finset (Fin prob.m), ((-1 : ℝ) ^ s.card * _ - (-1 : ℝ) ^ s.card * _)|
      ≤ ∑ s : Finset (Fin prob.m), |(-1 : ℝ) ^ s.card * _ - (-1 : ℝ) ^ s.card * _| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Finset (Fin prob.m), (C_s / c ^ 2) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hterm s
    _ = (2 ^ prob.m : ℝ) * C_s / c ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ ((2 ^ prob.m : ℝ) * C_s + 1) / c ^ 2 := by gcongr; linarith

/-- Left-edge Cardy comparison at `O(c⁻²)` precision:
`|cardyLeading prob c x - prob.cardyV (c / 12) (c * x ^ 2 / 3) * (1 - gwOmega prob x / c)| ≤ C * V / c²`. -/
theorem cardyLeading_sub_cardyV_three_term (prob : FixedWeightProblem) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ c₀ C : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧
      ∀ {c x : ℝ}, c₀ ≤ c → x₀ ≤ x →
        |cardyLeading prob c x -
            prob.cardyV (c / 12) (c * x ^ 2 / 3) * (1 - gwOmega prob x / c)| ≤
          C * prob.cardyV (c / 12) (c * x ^ 2 / 3) / c ^ 2 := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h3t⟩ := generalWeight_cardyV_three_term prob hx₀
  obtain ⟨CV, hCV_pos, hV_lead⟩ := generalWeight_cardyV_leading prob hx₀
  obtain ⟨Mω, hMω, hω_bd⟩ := gwOmega_abs_le prob hx₀
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob hx₀
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * x₀))
  let c₀ : ℝ := max c₁ (max (2 * CV) (max Mω 1))
  let C : ℝ := 2 * (Mω ^ 2 + 2 * C₁ / q₀) + 1
  refine ⟨c₀, C, hc₁.trans (le_max_left _ _), by positivity, fun {c x} hc hx => ?_⟩
  have hc_1 : c₁ ≤ c := (le_max_left _ _).trans hc
  have hcm : max 1 (24 * prob.totalShift) ≤ c := hc₁.trans hc_1
  have hc_2CV : 2 * CV ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc_Mω : Mω ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hc1 : 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  have hq_ge : q₀ ≤ nullAmp prob x := (hq_bds hx).1
  have hq_pos : 0 < nullAmp prob x := lt_of_lt_of_le hq0_pos hq_ge
  have hlead_pos : 0 < cardyLeading prob c x := cardyLeading_pos prob hc0 hx0
  have hV_err := hV_lead hcm hx
  have hCV_half : CV / c ≤ 1 / 2 := by rw [div_le_iff₀ hc0]; linarith
  have hlead_le : cardyLeading prob c x ≤ 2 * prob.cardyV (c / 12) (c * x ^ 2 / 3) := by
    have h1 := (abs_le.mp (hV_err.trans hCV_half)).1
    have h2 : (1 / 2) * cardyLeading prob c x ≤ prob.cardyV (c / 12) (c * x ^ 2 / 3) :=
      (le_div_iff₀ hlead_pos).mp (by linarith)
    linarith
  have hV_pos : 0 < prob.cardyV (c / 12) (c * x ^ 2 / 3) := by linarith
  set A₀ : ℝ := (2 * x) ^ (prob.w - 1) * besselAs (c * (2 * π * x / 3))
  have hA0_pos : 0 < A₀ := mul_pos (by positivity) (besselAs_pos (by positivity))
  have hlead_eq : cardyLeading prob c x = A₀ * nullAmp prob x := rfl
  set eV : ℝ := prob.cardyV (c / 12) (c * x ^ 2 / 3) / A₀ - (nullAmp prob x + gwV1 prob x / c)
  have heV : |eV| ≤ C₁ / c ^ 2 := h3t hc_1 hx
  have hV_rep : prob.cardyV (c / 12) (c * x ^ 2 / 3) =
      cardyLeading prob c x * (1 + gwOmega prob x / c + eV / nullAmp prob x) := by
    rw [hlead_eq]; unfold gwOmega; dsimp [eV]
    field_simp [hA0_pos.ne', hq_pos.ne']
    ring
  have hdiff_id : cardyLeading prob c x -
        prob.cardyV (c / 12) (c * x ^ 2 / 3) * (1 - gwOmega prob x / c) =
      cardyLeading prob c x *
        ((gwOmega prob x) ^ 2 / c ^ 2 - (eV / nullAmp prob x) * (1 - gwOmega prob x / c)) := by
    conv_lhs => rw [hV_rep]
    ring
  rw [hdiff_id, abs_mul, abs_of_pos hlead_pos]
  have hω_le : |gwOmega prob x| ≤ Mω := hω_bd hx
  have h1m_le : |1 - gwOmega prob x / c| ≤ 2 := by
    have h1 : |gwOmega prob x / c| ≤ 1 := by
      rw [abs_div, abs_of_pos hc0, div_le_one hc0]; linarith
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
  have hbr : |(gwOmega prob x) ^ 2 / c ^ 2 - (eV / nullAmp prob x) * (1 - gwOmega prob x / c)| ≤
      (Mω ^ 2 + 2 * C₁ / q₀) / c ^ 2 := by
    calc _ ≤ |(gwOmega prob x) ^ 2 / c ^ 2| + |(eV / nullAmp prob x) * (1 - gwOmega prob x / c)| :=
          abs_sub _ _
      _ = |gwOmega prob x| ^ 2 / c ^ 2 + (|eV| / nullAmp prob x) * |1 - gwOmega prob x / c| := by
          rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < c ^ 2), abs_mul, abs_div,
            abs_of_pos hq_pos]
      _ ≤ Mω ^ 2 / c ^ 2 + ((C₁ / c ^ 2) / q₀) * 2 := by
          refine add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hω_le 2) (by positivity))
            (mul_le_mul (div_le_div₀ (by positivity) heV hq0_pos hq_ge) h1m_le (abs_nonneg _) (by positivity))
      _ = (Mω ^ 2 + 2 * C₁ / q₀) / c ^ 2 := by ring
  calc cardyLeading prob c x * |(gwOmega prob x) ^ 2 / c ^ 2 -
          (eV / nullAmp prob x) * (1 - gwOmega prob x / c)|
      ≤ (2 * prob.cardyV (c / 12) (c * x ^ 2 / 3)) * ((Mω ^ 2 + 2 * C₁ / q₀) / c ^ 2) :=
        mul_le_mul hlead_le hbr (abs_nonneg _) (by positivity)
    _ = (2 * (Mω ^ 2 + 2 * C₁ / q₀)) * prob.cardyV (c / 12) (c * x ^ 2 / 3) / c ^ 2 := by ring
    _ ≤ C * prob.cardyV (c / 12) (c * x ^ 2 / 3) / c ^ 2 := by dsimp [C]; gcongr; linarith

/-! ### 3. Two-term general-weight edge Hankel asymptotic on `E_+` (`ctu:strip` (2)) -/

/-- Two-term edge Hankel integral on `E_+ = {v + i/2 : v ≥ 0}` (`ctu:strip` (2)):
`edgeLeadingPref prob.w v * ∫_{ξ_*/2}^∞ g(c x²/3) V(c x²/3) / Q(e^{-4π x}) *
  (1 - gwOmega prob x / c - 3 i (4p² - 1) / (32π c x (v + i/2))) *
  e^{-i (4π/3) c v x} * (2 c x / 3) dx`. -/
def edgeTwoIntegral (prob : FixedWeightProblem) (c : ℝ) (g : ℝ → ℝ) (v : ℝ) : ℂ :=
  edgeLeadingPref prob.w v *
    ∫ x in Ioi (xiStar / 2),
      ((g (c * x ^ 2 / 3) * prob.cardyV (c / 12) (c * x ^ 2 / 3) / nullAmp prob x : ℝ) : ℂ) *
        ((1 : ℂ) - ((gwOmega prob x / c : ℝ) : ℂ) -
          (3 * Complex.I * ((4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1 : ℝ) : ℂ)) /
            (32 * (π : ℂ) * (c : ℂ) * (x : ℂ) * ((v : ℂ) + Complex.I / 2))) *
        Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) *
        ((2 * c * x / 3 : ℝ) : ℂ)

private lemma norm_v_add_I_div_two_ge' {v : ℝ} (hv : 0 ≤ v) :
    (1 + v) / 3 ≤ ‖(v : ℂ) + Complex.I / 2‖ := by
  have hnorm : ‖(v : ℂ) + Complex.I / 2‖ = √(v ^ 2 + (1 / 2 : ℝ) ^ 2) := by
    have : (v : ℂ) + Complex.I / 2 = (v : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_add_mul_I]
  rw [hnorm, Real.le_sqrt (by positivity) (by positivity)]
  nlinarith [sq_nonneg (2 * v - 1 / 2)]

private lemma kernelKC_eq_besselIC_edge' (w : ℕ) {c x v : ℝ} (_hc : 0 < c) (_hx : 0 < x) :
    let b : ℂ := (v : ℂ) + Complex.I / 2
    let z : ℂ := ((4 * π / 3 * c * x : ℝ) : ℂ) * (-Complex.I * b)
    kernelKC w (-(c : ℂ) * b ^ 2 / 3) ((c * x ^ 2 / 3 : ℝ) : ℂ) =
      (Complex.I * (x : ℂ) / b) ^ (w - 1) * besselIC (w - 1) z := by
  intro b z
  have hb_ne : b ≠ 0 := by intro h0; have := congrArg Complex.im h0; simp [b] at this
  have hz_sq : 4 * (π : ℂ) ^ 2 * (-(c : ℂ) * b ^ 2 / 3) * ((c * x ^ 2 / 3 : ℝ) : ℂ) = z ^ 2 / 4 := by
    dsimp [z]; push_cast
    linear_combination -16 / 9 * (π : ℂ) ^ 2 * (c : ℂ) ^ 2 * (x : ℂ) ^ 2 * b ^ 2 * Complex.I_sq / 4
  unfold kernelKC besselIC
  rw [hz_sq]
  have hfac : (2 * (π : ℂ) * ((c * x ^ 2 / 3 : ℝ) : ℂ)) ^ (w - 1) =
      (Complex.I * (x : ℂ) / b) ^ (w - 1) * (z / 2) ^ (w - 1) := by
    rw [← mul_pow]; congr 1; dsimp [z]; push_cast; field_simp [hb_ne]; ring_nf; rw [Complex.I_sq]; ring
  rw [hfac, mul_assoc]

private lemma besselOneTerm_edge_eq' {w : ℕ} {c x v : ℝ} (hc : 0 < c) (hx : 0 < x) (hv : 0 ≤ v) :
    let b : ℂ := (v : ℂ) + Complex.I / 2
    let z : ℂ := ((4 * π / 3 * c * x : ℝ) : ℂ) * (-Complex.I * b)
    (-2 * (π : ℂ)) * (Complex.I * (x : ℂ) / b) ^ (w - 1) * besselOneTerm z =
      edgeLeadingPref w v *
        (((2 * x) ^ (w - 1) * besselAs (c * (2 * π * x / 3)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) := by
  intro b z
  have hb_ne : b ≠ 0 := by intro h0; have := congrArg Complex.im h0; simp [b] at this
  have hα_pos : 0 < 4 * π / 3 * c * x := by positivity
  have hb_re : 0 ≤ b.re := by simp [b, hv]
  have hb_im : 0 < b.im := by simp [b]
  have hb_arg_pos : 0 < b.arg := by
    have hsin : 0 < Real.sin b.arg := by rw [Complex.sin_arg]; exact div_pos hb_im (norm_pos_iff.mpr hb_ne)
    have hmem := Complex.arg_mem_Ioc b
    by_contra hle; push Not at hle
    have hsin_le : Real.sin b.arg ≤ 0 := by
      have h3 : 0 ≤ Real.sin (-b.arg) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hmem.1])
      rw [Real.sin_neg] at h3; linarith
    linarith
  have hb_arg_le : b.arg ≤ π / 2 := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hb_re)
  have hnegIb : -Complex.I * b = ((1 / 2 : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * Complex.I := by
    dsimp [b]; push_cast; linear_combination -Complex.I_sq / 2
  have hnegIb_re : 0 < (-Complex.I * b).re := by rw [hnegIb]; simp
  have hnegIb_ne : -Complex.I * b ≠ 0 := by intro h0; rw [h0] at hnegIb_re; simp at hnegIb_re
  have hnegIb_arg : (-Complex.I * b).arg = b.arg - π / 2 := by
    have h1 : Complex.exp (-(Complex.I * (π / 2 : ℂ))) = -Complex.I := by
      rw [show -(Complex.I * (π / 2 : ℂ)) = ((-(π / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]; simp
    have h2 : -Complex.I * b = (‖b‖ : ℂ) * Complex.exp (((b.arg - π / 2 : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← h1, ← Complex.norm_mul_exp_arg_mul_I b]
      have : Complex.exp (-(Complex.I * (π / 2 : ℂ))) * ((‖b‖ : ℂ) * Complex.exp (b.arg * Complex.I)) =
          (‖b‖ : ℂ) * (Complex.exp (-(Complex.I * (π / 2 : ℂ))) * Complex.exp (b.arg * Complex.I)) := by ring
      rw [this, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [h2, Complex.arg_real_mul _ (norm_pos_iff.mpr hb_ne), Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlog_negIb : Complex.log (-Complex.I * b) = Complex.log b - Complex.I * (π / 2 : ℂ) := by
    apply Complex.ext
    · rw [Complex.log_re, Complex.sub_re, Complex.log_re, norm_mul, norm_neg, Complex.norm_I, one_mul]; simp
    · rw [Complex.log_im, Complex.sub_im, Complex.log_im, hnegIb_arg]; simp
  have hlog_z : Complex.log z = ((Real.log (4 * π / 3 * c * x) : ℝ) : ℂ) + Complex.log (-Complex.I * b) := by
    dsimp [z]
    rw [Complex.log_mul (Complex.ofReal_ne_zero.mpr hα_pos.ne') hnegIb_ne,
      Complex.ofReal_log hα_pos.le]
    · rw [Complex.arg_ofReal_of_nonneg hα_pos.le, zero_add, hnegIb_arg]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hexp_log : Complex.exp (-(1 / 2 : ℂ) * Complex.log z) =
      ((√(4 * π / 3 * c * x) : ℝ) : ℂ)⁻¹ *
        Complex.exp (Complex.I * (π : ℂ) / 4) / b ^ (1 / 2 : ℂ) := by
    rw [hlog_z, hlog_negIb, Complex.cpow_def_of_ne_zero hb_ne]
    rw [show -(1 / 2 : ℂ) * (((Real.log (4 * π / 3 * c * x) : ℝ) : ℂ) +
            (Complex.log b - Complex.I * (π / 2 : ℂ))) =
          ((-(1 / 2 : ℝ) * Real.log (4 * π / 3 * c * x) : ℝ) : ℂ) +
            Complex.I * (π : ℂ) / 4 - Complex.log b * (1 / 2 : ℂ) by push_cast; ring]
    rw [Complex.exp_sub, Complex.exp_add, ← Complex.ofReal_exp]
    have hsqrt : Real.exp (-(1 / 2 : ℝ) * Real.log (4 * π / 3 * c * x)) =
        (√(4 * π / 3 * c * x))⁻¹ := by
      rw [show -(1 / 2 : ℝ) * Real.log (4 * π / 3 * c * x) =
            Real.log (4 * π / 3 * c * x) * (-(1 / 2 : ℝ)) by ring,
        ← Real.rpow_def_of_pos hα_pos, Real.rpow_neg hα_pos.le, ← Real.sqrt_eq_rpow]
    rw [hsqrt, Complex.ofReal_inv]
  have hz_exp : Complex.exp z =
      ((Real.exp (c * (2 * π * x / 3)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) := by
    have hz_split : z = ((c * (2 * π * x / 3) : ℝ) : ℂ) +
        (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) := by
      dsimp [z]; rw [hnegIb]; push_cast; ring
    rw [hz_split, Complex.exp_add, Complex.ofReal_exp]
  unfold besselOneTerm edgeLeadingPref besselAs
  rw [hz_exp, hexp_log]
  have hsq_eq : (√(2 * π) : ℝ) * √(4 * π / 3 * c * x) =
      √2 * √(2 * π * (c * (2 * π * x / 3))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
  have hsq_eqC : ((√(2 * π) : ℝ) : ℂ) * ((√(4 * π / 3 * c * x) : ℝ) : ℂ) =
      (√2 : ℂ) * ((√(2 * π * (c * (2 * π * x / 3))) : ℝ) : ℂ) := by exact_mod_cast hsq_eq
  have h2sqC : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hpow_eq : (Complex.I * (x : ℂ) / b) ^ (w - 1) =
      (Complex.I / (2 * b)) ^ (w - 1) * ((2 * x : ℝ) : ℂ) ^ (w - 1) := by
    rw [← mul_pow]; congr 1; push_cast; field_simp [hb_ne]
  have hs1 : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : ((√(4 * π / 3 * c * x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs3 : ((√(2 * π * (c * (2 * π * x / 3))) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hb12 : b ^ (1 / 2 : ℂ) ≠ 0 := by rw [Complex.cpow_def_of_ne_zero hb_ne]; exact Complex.exp_ne_zero _
  have hcoeff : (-2 * (π : ℂ)) / (((√(2 * π) : ℝ) : ℂ) * ((√(4 * π / 3 * c * x) : ℝ) : ℂ)) =
      -(√2 * (π : ℂ)) / ((√(2 * π * (c * (2 * π * x / 3))) : ℝ) : ℂ) := by
    rw [hsq_eqC]
    have hs2ne : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2ne, hs3]; rw [h2sqC]
  rw [hpow_eq]
  calc (-2 * (π : ℂ)) * ((Complex.I / (2 * b)) ^ (w - 1) * ((2 * x : ℝ) : ℂ) ^ (w - 1)) *
        (((Real.exp (c * (2 * π * x / 3)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) /
          ((√(2 * π) : ℝ) : ℂ) *
          (((√(4 * π / 3 * c * x) : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (π : ℂ) / 4) / b ^ (1 / 2 : ℂ)))
      = ((-2 * (π : ℂ)) / (((√(2 * π) : ℝ) : ℂ) * ((√(4 * π / 3 * c * x) : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * (π : ℂ) / 4) / b ^ (1 / 2 : ℂ)) *
          (Complex.I / (2 * b)) ^ (w - 1) * ((2 * x : ℝ) : ℂ) ^ (w - 1) *
          ((Real.exp (c * (2 * π * x / 3)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) := by field_simp [hs1, hs2, hb12]
    _ = (-(√2 * (π : ℂ)) / ((√(2 * π * (c * (2 * π * x / 3))) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (π : ℂ) / 4) / b ^ (1 / 2 : ℂ)) *
          (Complex.I / (2 * b)) ^ (w - 1) * ((2 * x : ℝ) : ℂ) ^ (w - 1) *
          ((Real.exp (c * (2 * π * x / 3)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) := by rw [hcoeff]
    _ = _ := by simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]; dsimp [b]; ring

private lemma besselTwoTermP_edge_eq {w : ℕ} {c x v : ℝ} (hc : 0 < c) (hx : 0 < x) (hv : 0 ≤ v) :
    let b : ℂ := (v : ℂ) + Complex.I / 2
    let z : ℂ := ((4 * π / 3 * c * x : ℝ) : ℂ) * (-Complex.I * b)
    (-2 * (π : ℂ)) * (Complex.I * (x : ℂ) / b) ^ (w - 1) * besselTwoTermP (w - 1) z =
      edgeLeadingPref w v *
        (((2 * x) ^ (w - 1) * besselAs (c * (2 * π * x / 3)) : ℝ) : ℂ) *
        ((1 : ℂ) - (3 * Complex.I * ((4 * ((w - 1 : ℕ) : ℝ) ^ 2 - 1 : ℝ) : ℂ)) /
          (32 * (π : ℂ) * (c : ℂ) * (x : ℂ) * b)) *
        Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) := by
  intro b z
  have hb_ne : b ≠ 0 := by intro h0; have := congrArg Complex.im h0; simp [b] at this
  have h1t := besselOneTerm_edge_eq' (w := w) hc hx hv
  dsimp only at h1t
  have hcoef : (4 * ((w - 1 : ℕ) : ℂ) ^ 2 - 1) / (8 * z) =
      (3 * Complex.I * ((4 * ((w - 1 : ℕ) : ℝ) ^ 2 - 1 : ℝ) : ℂ)) /
        (32 * (π : ℂ) * (c : ℂ) * (x : ℂ) * b) := by
    dsimp [z]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hnegI_inv : (-Complex.I)⁻¹ = Complex.I := by
      rw [inv_eq_iff_eq_inv]; simp
    have h8z : 8 * (((4 * π / 3 * c * x : ℝ) : ℂ) * (-Complex.I * b)) =
        (32 / 3 : ℂ) * (π : ℂ) * (c : ℂ) * (x : ℂ) * b * (-Complex.I) := by push_cast; ring
    rw [h8z, div_mul_eq_div_div, div_eq_mul_inv _ (-Complex.I), hnegI_inv]
    push_cast
    field_simp [hpi, hcc, hxc, hb_ne]
  unfold besselTwoTermP
  rw [hcoef]
  calc (-2 * (π : ℂ)) * (Complex.I * (x : ℂ) / b) ^ (w - 1) *
        (besselOneTerm z * (1 - 3 * Complex.I * ((4 * ((w - 1 : ℕ) : ℝ) ^ 2 - 1 : ℝ) : ℂ) /
          (32 * (π : ℂ) * (c : ℂ) * (x : ℂ) * b)))
      = ((-2 * (π : ℂ)) * (Complex.I * (x : ℂ) / b) ^ (w - 1) * besselOneTerm z) *
          (1 - 3 * Complex.I * ((4 * ((w - 1 : ℕ) : ℝ) ^ 2 - 1 : ℝ) : ℂ) /
            (32 * (π : ℂ) * (c : ℂ) * (x : ℂ) * b)) := by ring
    _ = _ := by rw [h1t]; ring

private lemma norm_besselSC_le_exp_re' (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖besselSC n (z ^ 2 / 4)‖ ≤ Real.exp z.re := by
  rw [besselSC_eq_sin_integral n z, norm_mul, norm_inv, Complex.norm_real]
  have hsn : 0 < sinEvenIntegral n := sinEvenIntegral_pos n
  have hfac : 0 < (Nat.factorial n : ℝ) * sinEvenIntegral n := mul_pos (by positivity) hsn
  rw [Real.norm_of_nonneg hfac.le]
  have hpt : ∀ θ ∈ Ioc (0 : ℝ) π,
      ‖Complex.exp (z * (Real.cos θ : ℝ)) * ((Real.sin θ ^ (2 * n) : ℝ) : ℂ)‖ ≤
        Real.exp z.re * Real.sin θ ^ (2 * n) := fun θ _ => by
    rw [norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n),
      mul_comm z, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left hz (Real.cos_le_one θ)))
      (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n)
  have hint := intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le
    (Eventually.of_forall hpt) ((by fun_prop : Continuous fun θ : ℝ =>
      Real.exp z.re * Real.sin θ ^ (2 * n)).intervalIntegrable (μ := volume) 0 π)
  rw [intervalIntegral.integral_const_mul] at hint
  have hle : ((Nat.factorial n : ℝ) * sinEvenIntegral n)⁻¹ * (Real.exp z.re * sinEvenIntegral n) ≤ Real.exp z.re := by
    have h1 : ((Nat.factorial n : ℝ) * sinEvenIntegral n)⁻¹ * (Real.exp z.re * sinEvenIntegral n) =
        Real.exp z.re / (Nat.factorial n : ℝ) := by
      field_simp [hsn.ne', (Nat.factorial_pos n).ne']
    rw [h1]
    exact div_le_self (Real.exp_pos _).le (by exact_mod_cast Nat.factorial_pos n)
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hfac.le)).trans hle

set_option maxHeartbeats 800000 in
private lemma edge_hankel_two_head_bd (prob : FixedWeightProblem) {c v C_pt κ_pt C_eh : ℝ}
    (hc1 : 1 ≤ c) (hv : 0 ≤ v) (hC_pt : 0 < C_pt) (_hC_eh : 0 < C_eh)
    (hexp_c3 : c ^ 3 * Real.exp (-κ_pt * c) ≤ C_eh)
    {g : ℝ → ℝ} (hg : TestClass prob (c / 12) g)
    (hM_nn : 0 ≤ prob.cardyNorm (c / 12) g)
    (hpt_exp : ∀ {x : ℝ}, 0 ≤ x → x ≤ xiStar / 2 →
      |g (c * x ^ 2 / 3)| * Real.exp (c * (2 * π / 3) * x) ≤
        C_pt * Real.exp (-κ_pt * c) * prob.cardyNorm (c / 12) g) :
    let p : ℕ := prob.w - 1
    let b : ℂ := (v : ℂ) + Complex.I / 2
    let t₀ : ℝ := c * (xiStar / 2) ^ 2 / 3
    let C_h1 : ℝ := 2 * π * (2 * π * 75) ^ p * 75 * C_pt * C_eh
    let C_h2 : ℝ := 2 * π * (10 + (p : ℝ) * π) * 3 ^ (p + 1) * (xiStar / 2) ^ (p + 1) * C_pt * C_eh
    ‖(-2 * (π : ℂ)) *
      ∫ t in Ioc 0 t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)‖ ≤
      (C_h1 + C_h2) * prob.cardyNorm (c / 12) g / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by
  intro p b t₀ C_h1 C_h2
  have hξ := xiStar_pos
  have hc0 : 0 < c := by linarith
  have hb_ge : (1 + v) / 3 ≤ ‖b‖ := norm_v_add_I_div_two_ge' hv
  have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le (by positivity) hb_ge
  have h1v_pos : 0 < 1 + v := by linarith
  have h1v_ge1 : 1 ≤ 1 + v := by linarith
  have hpow_1v : (1 + v) ^ ((p : ℝ) + 1 / 2) = (1 + v) ^ p * (1 + v) ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_add h1v_pos, Real.rpow_natCast]
  have hpow_b_inv : ‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2) ≤ 3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2) := by
    have h1 : ‖b‖⁻¹ ≤ 3 / (1 + v) := by
      rw [inv_le_comm₀ hb_pos (by positivity)]; simpa [div_eq_mul_inv] using hb_ge
    have h2 : ‖b‖⁻¹ ^ p ≤ (3 / (1 + v)) ^ p := pow_le_pow_left₀ (inv_nonneg.mpr hb_pos.le) h1 p
    have h3 : ‖b‖ ^ (-(1 : ℝ) / 2) ≤ ((1 + v) / 3) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb_ge (by norm_num)
    have h4 : ((1 + v) / 3) ^ (-(1 : ℝ) / 2) ≤ 3 / (1 + v) ^ (1 / 2 : ℝ) := by
      rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
        Real.div_rpow h1v_pos.le (by norm_num), inv_div]
      have h312 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 := by
        rw [← Real.sqrt_eq_rpow]
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); nlinarith [Real.sqrt_nonneg 3]
      exact div_le_div_of_nonneg_right h312 (Real.rpow_nonneg h1v_pos.le _)
    calc ‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)
        ≤ (3 / (1 + v)) ^ p * (3 / (1 + v) ^ (1 / 2 : ℝ)) :=
          mul_le_mul h2 (h3.trans h4) (Real.rpow_nonneg hb_pos.le _) (by positivity)
      _ = 3 ^ (p + 1) / ((1 + v) ^ p * (1 + v) ^ (1 / 2 : ℝ)) := by rw [div_pow, pow_succ]; ring
      _ = 3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2) := by rw [hpow_1v]
  set M : ℝ := prob.cardyNorm (c / 12) g
  let x_cut : ℝ := min (xiStar / 2) (18 / ((4 * π / 3) * c * ‖b‖))
  have hxcut_pos : 0 < x_cut := lt_min (by positivity) (by positivity)
  have hxcut_le : x_cut ≤ xiStar / 2 := min_le_left _ _
  have hxcut_ub : x_cut ≤ 18 / ((4 * π / 3) * c * ‖b‖) := min_le_right _ _
  let φ : ℝ → ℝ := fun x => c * x ^ 2 / 3
  let φ' : ℝ → ℝ := fun x => 2 * c * x / 3
  have hsub_head : ∫ t in Ioc 0 t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ) =
      ∫ x in (0 : ℝ)..(xiStar / 2),
        ((φ' x : ℝ) : ℂ) * ((g (φ x) : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ)) := by
    have him : φ '' Ioc 0 (xiStar / 2) = Ioc 0 t₀ := by
      ext t; simp only [mem_image, mem_Ioc]; constructor
      · rintro ⟨x, hx, rfl⟩; dsimp [φ, t₀]
        have hsq : x ^ 2 ≤ (xiStar / 2) ^ 2 := pow_le_pow_left₀ hx.1.le hx.2 2
        exact ⟨by have := hx.1; positivity, by gcongr⟩
      · intro ht
        refine ⟨√(3 * t / c), ⟨Real.sqrt_pos.mpr (by have := ht.1; positivity), ?_⟩, ?_⟩
        · rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ hc0]; dsimp [t₀] at ht; linarith [ht.2]
        · dsimp [φ]; rw [Real.sq_sqrt (by have := ht.1; positivity)]; field_simp [hc0.ne']
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ xiStar / 2), ← him,
      integral_image_eq_integral_abs_deriv_smul (f' := φ') measurableSet_Ioc
      (fun x _ => ((hasDerivAt_pow 2 x).const_mul c |>.div_const 3).congr_deriv (by ring) |>.hasDerivWithinAt)
      (fun x hx y hy hxy => by
        have hsq : x ^ 2 = y ^ 2 := by
          have hxy' : c * x ^ 2 / 3 = c * y ^ 2 / 3 := hxy
          nlinarith [hc0]
        have h1 := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq hx.1.le, Real.sqrt_sq hy.1.le] at h1)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [abs_of_pos (by dsimp [φ']; have := hx.1; positivity), Complex.real_smul]
  rw [hsub_head, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  let integrandH : ℝ → ℂ := fun x =>
    ((φ' x : ℝ) : ℂ) * ((g (φ x) : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ))
  have hintH_cont : ContinuousOn integrandH (uIcc 0 (xiStar / 2)) := by
    rw [uIcc_of_le (by positivity)]
    dsimp [integrandH, φ, φ']
    refine (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.mul ?_
    exact (Complex.continuous_ofReal.comp_continuousOn
      (hg.cont.comp (by fun_prop : Continuous fun x : ℝ => c * x ^ 2 / 3).continuousOn
        fun x _ => mem_Ici.mpr (by positivity))).mul
      ((kernelKC_entire_t prob.w _).continuous.comp
        (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn
  have hsplit_x : ∫ x in (0 : ℝ)..(xiStar / 2), integrandH x =
      (∫ x in (0 : ℝ)..x_cut, integrandH x) + (∫ x in x_cut..(xiStar / 2), integrandH x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hintH_cont.mono (uIcc_subset_uIcc left_mem_uIcc
        (mem_uIcc.mpr (Or.inl ⟨hxcut_pos.le, hxcut_le⟩)))).intervalIntegrable)
      ((hintH_cont.mono (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hxcut_pos.le, hxcut_le⟩))
        right_mem_uIcc)).intervalIntegrable)).symm
  have hxcut_sq : c * x_cut ^ 2 / 3 ≤ 75 / (c * (1 + v) ^ 2) := by
    have h1 : x_cut ≤ 15 / (c * (1 + v)) := by
      have hden_ge : 4 / 3 * c * (1 + v) ≤ (4 * π / 3) * c * ‖b‖ := by
        have : (4 * π / 3) * c * ((1 + v) / 3) ≤ (4 * π / 3) * c * ‖b‖ := by gcongr
        have : 4 / 3 * c * (1 + v) ≤ (4 * π / 3) * c * ((1 + v) / 3) := by
          have hcp : 0 < c * (1 + v) := by positivity
          nlinarith [Real.pi_gt_three]
        linarith
      have h2 : 18 / ((4 * π / 3) * c * ‖b‖) ≤ 18 / (4 / 3 * c * (1 + v)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
      have h3 : 18 / (4 / 3 * c * (1 + v)) = (27 / 2) / (c * (1 + v)) := by field_simp; ring
      have h4 : (27 / 2 : ℝ) / (c * (1 + v)) ≤ 15 / (c * (1 + v)) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact hxcut_ub.trans (h2.trans (h3.trans_le h4))
    have hsq : x_cut ^ 2 ≤ (15 / (c * (1 + v))) ^ 2 := pow_le_pow_left₀ hxcut_pos.le h1 2
    calc c * x_cut ^ 2 / 3 ≤ c * (15 / (c * (1 + v))) ^ 2 / 3 := by gcongr
      _ = 75 / (c * (1 + v) ^ 2) := by field_simp [hc0.ne', h1v_pos.ne']; ring
  have hseg1 : ‖∫ x in (0 : ℝ)..x_cut, integrandH x‖ ≤
      (2 * π * 75) ^ p * 75 * C_pt * C_eh * M / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by
    have hpt1 : ∀ x ∈ Ioc (0 : ℝ) x_cut,
        ‖integrandH x‖ ≤ φ' x * ((2 * π * (75 / (c * (1 + v) ^ 2))) ^ p *
          (C_pt * Real.exp (-κ_pt * c) * M)) := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hφ'0 : 0 ≤ φ' x := by dsimp [φ']; positivity
      have hx_xi : x ≤ xiStar / 2 := hx.2.trans hxcut_le
      dsimp [integrandH]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hφ'0, Real.norm_eq_abs]
      have hK_bd : ‖kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ)‖ ≤
          (2 * π * (75 / (c * (1 + v) ^ 2))) ^ p * Real.exp (c * (2 * π / 3) * x) := by
        unfold kernelKC
        let z : ℂ := ((4 * π / 3 * c * x : ℝ) : ℂ) * (-Complex.I * b)
        have harg : 4 * (π : ℂ) ^ 2 * (-(c : ℂ) * b ^ 2 / 3) * ((φ x : ℝ) : ℂ) = z ^ 2 / 4 := by
          dsimp [z, φ]; push_cast
          linear_combination -16 / 9 * (π : ℂ) ^ 2 * (c : ℂ) ^ 2 * (x : ℂ) ^ 2 * b ^ 2 * Complex.I_sq / 4
        rw [harg, norm_mul, norm_pow,
          show 2 * (π : ℂ) * ((φ x : ℝ) : ℂ) = ((2 * π * φ x : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by dsimp [φ]; positivity)]
        have hz_re : z.re = c * (2 * π / 3) * x := by dsimp [z, b]; simp [Complex.mul_re]; ring
        have hsc := norm_besselSC_le_exp_re' p (by rw [hz_re]; positivity)
        rw [hz_re] at hsc
        have hφ_le : φ x ≤ 75 / (c * (1 + v) ^ 2) := by
          have hx2 : x ^ 2 ≤ x_cut ^ 2 := pow_le_pow_left₀ hx0.le hx.2 2
          exact (by dsimp [φ]; gcongr : φ x ≤ c * x_cut ^ 2 / 3).trans hxcut_sq
        have hpow_le' : (2 * π * φ x) ^ p ≤ (2 * π * (75 / (c * (1 + v) ^ 2))) ^ p :=
          pow_le_pow_left₀ (by dsimp [φ]; positivity) (by gcongr) p
        exact mul_le_mul hpow_le' hsc (norm_nonneg _) (by positivity)
      have hge := hpt_exp hx0.le hx_xi
      calc φ' x * (|g (φ x)| * ‖kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ)‖)
          ≤ φ' x * (|g (φ x)| * ((2 * π * (75 / (c * (1 + v) ^ 2))) ^ p *
              Real.exp (c * (2 * π / 3) * x))) := by gcongr
        _ = φ' x * ((2 * π * (75 / (c * (1 + v) ^ 2))) ^ p *
              (|g (φ x)| * Real.exp (c * (2 * π / 3) * x))) := by ring
        _ ≤ φ' x * ((2 * π * (75 / (c * (1 + v) ^ 2))) ^ p *
              (C_pt * Real.exp (-κ_pt * c) * M)) := by gcongr
    have hint1 := intervalIntegral.norm_integral_le_of_norm_le hxcut_pos.le
      (Eventually.of_forall hpt1) ((by dsimp [φ']; fun_prop : Continuous fun x : ℝ =>
        φ' x * ((2 * π * (75 / (c * (1 + v) ^ 2))) ^ p *
          (C_pt * Real.exp (-κ_pt * c) * M))).intervalIntegrable (μ := volume) 0 x_cut)
    rw [intervalIntegral.integral_mul_const] at hint1
    have hφ_int : ∫ x in (0 : ℝ)..x_cut, φ' x = c * x_cut ^ 2 / 3 := by
      have hd : ∀ x ∈ uIcc (0 : ℝ) x_cut, HasDerivAt φ (φ' x) x := fun x _ => by
        dsimp [φ, φ']; exact ((hasDerivAt_pow 2 x).const_mul c |>.div_const 3).congr_deriv (by ring)
      simpa [φ] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by dsimp [φ']; fun_prop : Continuous φ').intervalIntegrable (μ := volume) 0 x_cut)
    rw [hφ_int] at hint1
    have hpow_le1 : (2 * π * (75 / (c * (1 + v) ^ 2))) ^ p ≤ (2 * π * 75) ^ p / (1 + v) ^ p := by
      rw [show 2 * π * (75 / (c * (1 + v) ^ 2)) = (2 * π * 75) / (c * (1 + v) ^ 2) by ring, div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ h1v_pos.le (by nlinarith [hc1, h1v_ge1]) p)
    have h1v2 : (1 + v) ^ (1 / 2 : ℝ) ≤ (1 + v) ^ 2 := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le h1v_ge1 (by norm_num)
    have hxcut_le' : c * x_cut ^ 2 / 3 ≤ 75 / (c * (1 + v) ^ (1 / 2 : ℝ)) :=
      hxcut_sq.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left h1v2 hc0.le))
    have hexp_le_c : Real.exp (-κ_pt * c) ≤ C_eh / c := by
      rw [le_div_iff₀ hc0]
      calc Real.exp (-κ_pt * c) * c ≤ c ^ 3 * Real.exp (-κ_pt * c) := by
            have hc2 : 1 ≤ c ^ 2 := by nlinarith [hc1]
            have : c ≤ c ^ 3 := by nlinarith [hc1, hc2]
            nlinarith [Real.exp_pos (-κ_pt * c)]
        _ ≤ C_eh := hexp_c3
    calc ‖∫ x in (0 : ℝ)..x_cut, integrandH x‖
        ≤ (c * x_cut ^ 2 / 3) * ((2 * π * (75 / (c * (1 + v) ^ 2))) ^ p *
            (C_pt * Real.exp (-κ_pt * c) * M)) := hint1
      _ ≤ (75 / (c * (1 + v) ^ (1 / 2 : ℝ))) * (((2 * π * 75) ^ p / (1 + v) ^ p) *
            (C_pt * (C_eh / c) * M)) := by gcongr
      _ = (2 * π * 75) ^ p * 75 * C_pt * C_eh * M /
            (c ^ 2 * ((1 + v) ^ p * (1 + v) ^ (1 / 2 : ℝ))) := by ring
      _ = (2 * π * 75) ^ p * 75 * C_pt * C_eh * M / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by
          rw [hpow_1v]
  have hseg2 : ‖∫ x in x_cut..(xiStar / 2), integrandH x‖ ≤
      (10 + (p : ℝ) * π) * 3 ^ (p + 1) * (xiStar / 2) ^ (p + 1) * C_pt * C_eh * M /
        (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by
    have hpt2 : ∀ x ∈ Ioc x_cut (xiStar / 2),
        ‖integrandH x‖ ≤
          (10 + (p : ℝ) * π) * (xiStar / 2) ^ p * (3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) *
            (c * C_pt * Real.exp (-κ_pt * c) * M) := by
      intro x hx
      have hx_pos : 0 < x := lt_trans hxcut_pos hx.1
      have hx_le : x ≤ xiStar / 2 := hx.2
      have hxcut_eq : x_cut = 18 / ((4 * π / 3) * c * ‖b‖) := by
        have hlt : x_cut < xiStar / 2 := lt_of_lt_of_le hx.1 hx.2
        exact min_eq_right (le_of_not_ge fun hge => by
          dsimp [x_cut] at hlt; rw [min_eq_left hge] at hlt; exact lt_irrefl _ hlt)
      let z : ℂ := ((4 * π / 3 * c * x : ℝ) : ℂ) * (-Complex.I * b)
      have hz_re : z.re = c * (2 * π / 3) * x := by dsimp [z, b]; simp [Complex.mul_re]; ring
      have hz_norm : ‖z‖ = (4 * π / 3) * c * x * ‖b‖ := by
        dsimp [z]; rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have hz_ge16 : 16 ≤ ‖z‖ := by
        rw [hz_norm]
        have := (div_le_iff₀ (by positivity : 0 < (4 * π / 3) * c * ‖b‖)).mp (hxcut_eq ▸ hx.1.le)
        linarith
      have hK_eq := kernelKC_eq_besselIC_edge' prob.w (v := v) hc0 hx_pos
      dsimp only at hK_eq
      have hstrip := besselIC_strip_decay p (w := z) (by rw [hz_re]; positivity) hz_ge16
      rw [hz_re, hz_norm] at hstrip
      have hK_bd : ‖kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ)‖ ≤
          (10 + (p : ℝ) * π) * x ^ p * (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)) *
            ((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2) * Real.exp (c * (2 * π / 3) * x) := by
        rw [show φ x = c * x ^ 2 / 3 from rfl, hK_eq, norm_mul, norm_pow, norm_div, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
          div_eq_mul_inv, mul_pow]
        have hmul_rpow : ((4 * π / 3) * c * x * ‖b‖) ^ (-(1 : ℝ) / 2) =
            ((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2) * ‖b‖ ^ (-(1 : ℝ) / 2) :=
          Real.mul_rpow (by positivity) hb_pos.le
        rw [hmul_rpow] at hstrip
        calc x ^ p * ‖b‖⁻¹ ^ p * ‖besselIC p z‖
            ≤ x ^ p * ‖b‖⁻¹ ^ p *
                ((10 + (p : ℝ) * π) * Real.exp (c * (2 * π / 3) * x) *
                  (((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2) * ‖b‖ ^ (-(1 : ℝ) / 2))) := by gcongr
          _ = _ := by ring
      have hcx_le : φ' x * ((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2) ≤ c := by
        dsimp [φ']
        have h1 : 4 * c * x ≤ (4 * π / 3) * c * x := by nlinarith [Real.pi_gt_three, mul_pos hc0 hx_pos]
        have h2 : ((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2) ≤ (4 * c * x) ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
        have h3 : (2 * c * x / 3) * (4 * c * x) ^ (-(1 : ℝ) / 2) = (1 / 3) * √(c * x) := by
          rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
            ← Real.sqrt_eq_rpow, show 4 * c * x = 4 * (c * x) by ring, Real.sqrt_mul (by norm_num),
            show √4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          have hs_ne : √(c * x) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have hsq : √(c * x) * √(c * x) = c * x := Real.mul_self_sqrt (by positivity)
          field_simp [hs_ne]; linarith
        have h4 : √(c * x) ≤ c := by
          rw [Real.sqrt_le_iff]
          have hx1 : x ≤ 1 := hx_le.trans (by linarith [xiStar_lt_one])
          exact ⟨hc0.le, by nlinarith [hc1]⟩
        calc (2 * c * x / 3) * ((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2)
            ≤ (2 * c * x / 3) * (4 * c * x) ^ (-(1 : ℝ) / 2) := by gcongr
          _ = (1 / 3) * √(c * x) := h3
          _ ≤ c := by linarith [Real.sqrt_nonneg (c * x)]
      dsimp [integrandH]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by dsimp [φ']; positivity), Real.norm_eq_abs]
      have hge := hpt_exp hx_pos.le hx_le
      have hxp : x ^ p ≤ (xiStar / 2) ^ p := pow_le_pow_left₀ hx_pos.le hx_le p
      calc φ' x * (|g (φ x)| * ‖kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ)‖)
          ≤ φ' x * (|g (φ x)| * ((10 + (p : ℝ) * π) * x ^ p *
              (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)) *
              ((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2) * Real.exp (c * (2 * π / 3) * x))) := by gcongr
        _ = (10 + (p : ℝ) * π) * x ^ p * (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)) *
              (φ' x * ((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2)) *
              (|g (φ x)| * Real.exp (c * (2 * π / 3) * x)) := by ring
        _ ≤ (10 + (p : ℝ) * π) * (xiStar / 2) ^ p * (3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) *
              c * (C_pt * Real.exp (-κ_pt * c) * M) := by gcongr
        _ = _ := by ring
    have hint2 := intervalIntegral.norm_integral_le_of_norm_le hxcut_le
      (Eventually.of_forall hpt2) (intervalIntegrable_const (μ := volume))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint2
    have hc_exp : c * Real.exp (-κ_pt * c) ≤ C_eh / c ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc c * Real.exp (-κ_pt * c) * c ^ 2 = c ^ 3 * Real.exp (-κ_pt * c) := by ring
        _ ≤ C_eh := hexp_c3
    calc ‖∫ x in x_cut..(xiStar / 2), integrandH x‖
        ≤ (xiStar / 2 - x_cut) * ((10 + (p : ℝ) * π) * (xiStar / 2) ^ p *
            (3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) *
            (c * C_pt * Real.exp (-κ_pt * c) * M)) := hint2
      _ ≤ (xiStar / 2) * ((10 + (p : ℝ) * π) * (xiStar / 2) ^ p *
            (3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) *
            (c * C_pt * Real.exp (-κ_pt * c) * M)) := by gcongr; linarith
      _ = (10 + (p : ℝ) * π) * 3 ^ (p + 1) * (xiStar / 2) ^ (p + 1) * C_pt *
            (c * Real.exp (-κ_pt * c)) * M / (1 + v) ^ ((p : ℝ) + 1 / 2) := by rw [pow_succ']; ring
      _ ≤ (10 + (p : ℝ) * π) * 3 ^ (p + 1) * (xiStar / 2) ^ (p + 1) * C_pt *
            (C_eh / c ^ 2) * M / (1 + v) ^ ((p : ℝ) + 1 / 2) := by gcongr
      _ = (10 + (p : ℝ) * π) * 3 ^ (p + 1) * (xiStar / 2) ^ (p + 1) * C_pt * C_eh * M /
            (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by ring
  rw [hsplit_x]
  calc 2 * π * ‖(∫ x in (0 : ℝ)..x_cut, integrandH x) + (∫ x in x_cut..(xiStar / 2), integrandH x)‖
      ≤ 2 * π * (‖∫ x in (0 : ℝ)..x_cut, integrandH x‖ + ‖∫ x in x_cut..(xiStar / 2), integrandH x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ 2 * π * ((2 * π * 75) ^ p * 75 * C_pt * C_eh * M / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) +
          (10 + (p : ℝ) * π) * 3 ^ (p + 1) * (xiStar / 2) ^ (p + 1) * C_pt * C_eh * M /
            (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add hseg1 hseg2) (by positivity)
    _ = (C_h1 + C_h2) * M / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by dsimp [C_h1, C_h2]; ring

set_option maxHeartbeats 1200000 in
private lemma edge_hankel_two_tail_pt (prob : FixedWeightProblem)
    {c v x CB CV C3t C_et : ℝ}
    (hc1 : 1 ≤ c) (hv : 0 ≤ v) (hx_ge : xiStar / 2 ≤ x)
    (hCB_pos : 0 < CB) (hCV_pos : 0 < CV) (hC3t : 0 < C3t) (hCet_pos : 0 < C_et)
    (hc_2CV : 2 * CV ≤ c)
    (hc_warg : 36 / (2 * π / 3 * (xiStar / 2)) ≤ c)
    (hB2 : ∀ {w : ℂ}, 2 ≤ w.re → 18 ≤ ‖w‖ →
      ‖besselIC (prob.w - 1) w - besselTwoTermP (prob.w - 1) w‖ ≤
        CB * (Real.exp w.re * ‖w‖ ^ (-(5 : ℝ) / 2) + ‖w‖ ^ (-(1 : ℝ) / 2)))
    (hV_err : |prob.cardyV (c / 12) (c * x ^ 2 / 3) / cardyLeading prob c x - 1| ≤ CV / c)
    (hV3t : |cardyLeading prob c x - prob.cardyV (c / 12) (c * x ^ 2 / 3) * (1 - gwOmega prob x / c)| ≤
      C3t * prob.cardyV (c / 12) (c * x ^ 2 / 3) / c ^ 2)
    (het_le : c ^ (2 : ℝ) ≤ C_et * Real.exp ((2 * π / 3 * (xiStar / 2)) * c))
    (g : ℝ → ℝ) :
    let p : ℕ := prob.w - 1
    let b : ℂ := (v : ℂ) + Complex.I / 2
    let φ : ℝ → ℝ := fun y => c * y ^ 2 / 3
    let φ' : ℝ → ℝ := fun y => 2 * c * y / 3
    let q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
    let C_t1 : ℝ := (2 * π * CB * 3 ^ (p + 3) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (5 / 2 : ℝ)) / (xiStar / 2) ^ 2 +
      2 * π * CB * 3 ^ (p + 1) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) * C_et) * (2 / q₀)
    let B_p : ℝ := |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * (xiStar / 2))
    let C_t2 : ℝ := √2 * π * 3 ^ (p + 1) / q₀ * (C3t + 2 * CV * B_p)
    ‖(-2 * (π : ℂ)) * (g (φ x) : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ) * ((φ' x : ℝ) : ℂ) -
      edgeLeadingPref prob.w v *
        (((g (φ x) * prob.cardyV (c / 12) (φ x) / nullAmp prob x : ℝ) : ℂ) *
          ((1 : ℂ) - ((gwOmega prob x / c : ℝ) : ℂ) -
            (3 * Complex.I * ((4 * (p : ℝ) ^ 2 - 1 : ℝ) : ℂ)) /
              (32 * (π : ℂ) * (c : ℂ) * (x : ℂ) * b)) *
          Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) * ((φ' x : ℝ) : ℂ))‖ ≤
      ((C_t1 + C_t2) / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
        (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) := by
  intro p b φ φ' q₀ C_t1 B_p C_t2
  have hξ := xiStar_pos
  have hc0 : 0 < c := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_ge
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity)
  have hb_ge : (1 + v) / 3 ≤ ‖b‖ := norm_v_add_I_div_two_ge' hv
  have hb_ge_half : (1 / 2 : ℝ) ≤ ‖b‖ := by
    have : ‖b‖ = √(v ^ 2 + (1 / 2 : ℝ) ^ 2) := by
      have h1 : b = (v : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by dsimp [b]; push_cast; ring
      rw [h1, Complex.norm_add_mul_I]
    rw [this, Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le (by positivity) hb_ge
  have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp hb_pos.ne'
  have h1v_pos : 0 < 1 + v := by linarith
  have hpow_1v : (1 + v) ^ ((p : ℝ) + 1 / 2) = (1 + v) ^ p * (1 + v) ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_add h1v_pos, Real.rpow_natCast]
  have hpow_b_inv : ‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2) ≤ 3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2) := by
    have h1 : ‖b‖⁻¹ ≤ 3 / (1 + v) := by
      rw [inv_le_comm₀ hb_pos (by positivity)]; simpa [div_eq_mul_inv] using hb_ge
    have h2 : ‖b‖⁻¹ ^ p ≤ (3 / (1 + v)) ^ p := pow_le_pow_left₀ (inv_nonneg.mpr hb_pos.le) h1 p
    have h3 : ‖b‖ ^ (-(1 : ℝ) / 2) ≤ ((1 + v) / 3) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb_ge (by norm_num)
    have h4 : ((1 + v) / 3) ^ (-(1 : ℝ) / 2) ≤ 3 / (1 + v) ^ (1 / 2 : ℝ) := by
      rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
        Real.div_rpow h1v_pos.le (by norm_num), inv_div]
      have h312 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 := by
        rw [← Real.sqrt_eq_rpow]
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); nlinarith [Real.sqrt_nonneg 3]
      exact div_le_div_of_nonneg_right h312 (Real.rpow_nonneg h1v_pos.le _)
    calc ‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)
        ≤ (3 / (1 + v)) ^ p * (3 / (1 + v) ^ (1 / 2 : ℝ)) :=
          mul_le_mul h2 (h3.trans h4) (Real.rpow_nonneg hb_pos.le _) (by positivity)
      _ = 3 ^ (p + 1) / ((1 + v) ^ p * (1 + v) ^ (1 / 2 : ℝ)) := by rw [div_pow, pow_succ]; ring
      _ = 3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2) := by rw [hpow_1v]
  have hpref_norm : ‖edgeLeadingPref prob.w v‖ ≤ √2 * π * 3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2) := by
    unfold edgeLeadingPref
    have h1 : ‖b ^ (1 / 2 : ℂ)‖ = ‖b‖ ^ (1 / 2 : ℝ) := by
      rw [Complex.cpow_def_of_ne_zero hb_ne, Complex.norm_exp]
      have hre : (Complex.log b * (1 / 2 : ℂ)).re = Real.log ‖b‖ * (1 / 2 : ℝ) := by
        rw [Complex.mul_re, Complex.log_re]; norm_num
      rw [hre, ← Real.rpow_def_of_pos hb_pos]
    have hexp_I : ‖Complex.exp (Complex.I * (π : ℂ) / 4)‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [norm_mul, norm_div, norm_neg, norm_mul, norm_mul, hexp_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg Real.pi_pos.le, h1, norm_pow, norm_div, Complex.norm_I,
      norm_mul, Complex.norm_ofNat]
    have h2 : (1 / (2 * ‖b‖)) ^ p ≤ ‖b‖⁻¹ ^ p := by
      refine pow_le_pow_left₀ (by positivity) ?_ p
      rw [div_eq_mul_inv, one_mul, mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hb_pos.le) (by norm_num)
    calc √2 * π / ‖b‖ ^ (1 / 2 : ℝ) * (1 / (2 * ‖b‖)) ^ p
        ≤ √2 * π * (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)) := by
          rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hb_pos.le]
          have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ √2 * π / ‖b‖ ^ (1 / 2 : ℝ) by positivity)
          linarith [show √2 * π / ‖b‖ ^ (1 / 2 : ℝ) * ‖b‖⁻¹ ^ p =
            √2 * π * (‖b‖⁻¹ ^ p * (‖b‖ ^ (1 / 2 : ℝ))⁻¹) by ring]
      _ ≤ √2 * π * (3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) := by gcongr
      _ = √2 * π * 3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2) := by ring
  let z : ℂ := ((4 * π / 3 * c * x : ℝ) : ℂ) * (-Complex.I * b)
  have hz_re : z.re = c * (2 * π / 3) * x := by dsimp [z, b]; simp [Complex.mul_re]; ring
  have hz_norm : ‖z‖ = (4 * π / 3) * c * x * ‖b‖ := by
    dsimp [z]; rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hz_re_ge2 : 2 ≤ z.re := by
    rw [hz_re]
    have h1 : 36 ≤ c * (2 * π / 3 * (xiStar / 2)) := (div_le_iff₀ (by positivity)).mp hc_warg
    have h2 : c * (2 * π / 3 * (xiStar / 2)) ≤ c * (2 * π / 3) * x := by
      rw [show c * (2 * π / 3 * (xiStar / 2)) = c * (2 * π / 3) * (xiStar / 2) by ring]; gcongr
    linarith
  have hz_norm_ge18 : 18 ≤ ‖z‖ := by
    have h1 : 36 ≤ c * (2 * π / 3 * (xiStar / 2)) := (div_le_iff₀ (by positivity)).mp hc_warg
    have h2 := Complex.re_le_norm z; rw [hz_re] at h2
    have h3 : c * (2 * π / 3 * (xiStar / 2)) ≤ c * (2 * π / 3) * x := by
      rw [show c * (2 * π / 3 * (xiStar / 2)) = c * (2 * π / 3) * (xiStar / 2) by ring]; gcongr
    linarith
  have hK_eq := kernelKC_eq_besselIC_edge' prob.w (v := v) hc0 hx_pos
  have h2t_eq := besselTwoTermP_edge_eq (w := prob.w) hc0 hx_pos hv
  dsimp only at hK_eq h2t_eq
  have hq_ge : q₀ ≤ nullAmp prob x := (hq_bds hx_ge).1
  have hq_pos : 0 < nullAmp prob x := lt_of_lt_of_le hq0_pos hq_ge
  have hCV_half : CV / c ≤ 1 / 2 := by rw [div_le_iff₀ hc0]; linarith
  have hlead_pos := cardyLeading_pos prob hc0 hx_pos
  have hV_lo : (1 / 2) * cardyLeading prob c x ≤ prob.cardyV (c / 12) (φ x) := by
    have h1 := (abs_le.mp (hV_err.trans hCV_half)).1
    exact (le_div_iff₀ hlead_pos).mp (by linarith)
  have hV_nn : 0 ≤ prob.cardyV (c / 12) (φ x) := by linarith only [hV_lo, hlead_pos]
  have hAs_le_V : (2 * x) ^ p * besselAs (c * (2 * π * x / 3)) ≤ (2 / q₀) * prob.cardyV (c / 12) (φ x) := by
    have h1 : (q₀ / 2) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) ≤ prob.cardyV (c / 12) (φ x) := by
      have hAs_nn : 0 ≤ (2 * x) ^ p * besselAs (c * (2 * π * x / 3)) :=
        mul_nonneg (by positivity) (besselAs_pos (by positivity)).le
      calc (q₀ / 2) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3)))
          = (1 / 2) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3)) * q₀) := by ring
        _ ≤ (1 / 2) * cardyLeading prob c x := by
            unfold cardyLeading; dsimp [p]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_ge hAs_nn) (by norm_num)
        _ ≤ prob.cardyV (c / 12) (φ x) := hV_lo
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / q₀ by positivity)
    have h3 : (2 / q₀) * ((q₀ / 2) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3)))) =
        (2 * x) ^ p * besselAs (c * (2 * π * x / 3)) := by
      rw [← mul_assoc, div_mul_div_comm, mul_comm 2 q₀, div_self (by positivity : (q₀ * 2 : ℝ) ≠ 0), one_mul]
    linarith
  let β : ℂ := -(3 * Complex.I * ((4 * (p : ℝ) ^ 2 - 1 : ℝ) : ℂ)) /
    (32 * (π : ℂ) * (c : ℂ) * (x : ℂ) * b)
  let T1 : ℂ := (-2 * (π : ℂ)) * (g (φ x) : ℂ) * (Complex.I * (x : ℂ) / b) ^ p *
    (besselIC p z - besselTwoTermP p z) * ((φ' x : ℝ) : ℂ)
  let T2 : ℂ := edgeLeadingPref prob.w v * (g (φ x) : ℂ) *
    ((((((2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
        prob.cardyV (c / 12) (φ x) / nullAmp prob x * (1 - gwOmega prob x / c) : ℝ) : ℂ)) +
      ((((2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
        prob.cardyV (c / 12) (φ x) / nullAmp prob x : ℝ) : ℂ)) * β)) *
    Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) * ((φ' x : ℝ) : ℂ)
  have hdecomp : (-2 * (π : ℂ)) * (g (φ x) : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ) * ((φ' x : ℝ) : ℂ) -
      edgeLeadingPref prob.w v *
        (((g (φ x) * prob.cardyV (c / 12) (φ x) / nullAmp prob x : ℝ) : ℂ) *
          ((1 : ℂ) - ((gwOmega prob x / c : ℝ) : ℂ) -
            (3 * Complex.I * ((4 * (p : ℝ) ^ 2 - 1 : ℝ) : ℂ)) /
              (32 * (π : ℂ) * (c : ℂ) * (x : ℂ) * b)) *
          Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) * ((φ' x : ℝ) : ℂ)) = T1 + T2 := by
    dsimp [T1, T2, β]
    rw [show φ x = c * x ^ 2 / 3 from rfl, hK_eq]
    have h1 : -2 * (π : ℂ) * (g (c * x ^ 2 / 3) : ℂ) *
          ((Complex.I * (x : ℂ) / b) ^ p * besselIC p z) * (φ' x : ℂ) =
        -2 * (π : ℂ) * (g (c * x ^ 2 / 3) : ℂ) * (Complex.I * (x : ℂ) / b) ^ p *
          (besselIC p z - besselTwoTermP p z) * (φ' x : ℂ) +
        ((-2 * (π : ℂ)) * (Complex.I * (x : ℂ) / b) ^ p * besselTwoTermP p z) *
          (g (c * x ^ 2 / 3) : ℂ) * (φ' x : ℂ) := by ring
    rw [h1, h2t_eq]
    push_cast; ring
  have hT1_bd : ‖T1‖ ≤ (C_t1 / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
      (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) := by
    have hB := hB2 hz_re_ge2 hz_norm_ge18
    rw [hz_re, hz_norm] at hB
    have hAs_eq : besselAs (c * (2 * π * x / 3)) =
        Real.exp (c * (2 * π / 3) * x) / (√(4 * π ^ 2 / 3) * (c * x) ^ (1 / 2 : ℝ)) := by
      unfold besselAs
      rw [show 2 * π * (c * (2 * π * x / 3)) = (4 * π ^ 2 / 3) * (c * x) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (c * x)]
      congr 1; congr 1; ring
    have hexp_eq : Real.exp (c * (2 * π / 3) * x) =
        √(4 * π ^ 2 / 3) * (c * x) ^ (1 / 2 : ℝ) * besselAs (c * (2 * π * x / 3)) := by
      rw [hAs_eq]; field_simp [(by positivity : √(4 * π ^ 2 / 3) * (c * x) ^ (1 / 2 : ℝ) ≠ 0)]
    have hterm1 : x ^ p * ‖b‖⁻¹ ^ p *
          (Real.exp (c * (2 * π / 3) * x) * ((4 * π / 3) * c * x * ‖b‖) ^ (-(5 : ℝ) / 2)) ≤
        (3 ^ (p + 3) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (5 / 2 : ℝ)) / (xiStar / 2) ^ 2) /
          (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) := by
      rw [Real.mul_rpow (by positivity) hb_pos.le,
        show (4 * π / 3) * c * x = (4 * π / 3) * (c * x) by ring,
        Real.mul_rpow (by positivity : 0 ≤ 4 * π / 3) (by positivity : 0 ≤ c * x), hexp_eq]
      have hcx_rpow : (c * x) ^ (1 / 2 : ℝ) * (c * x) ^ (-(5 : ℝ) / 2) = ((c * x) ^ 2)⁻¹ := by
        rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + -(5 : ℝ) / 2 = -2 by norm_num,
          Real.rpow_neg (by positivity), Real.rpow_two]
      have h2p : x ^ p ≤ (2 * x) ^ p := pow_le_pow_left₀ hx_pos.le (by linarith) p
      have hb52 : ‖b‖⁻¹ ^ p * ‖b‖ ^ (-(5 : ℝ) / 2) ≤ 3 ^ (p + 3) / (1 + v) ^ ((p : ℝ) + 1 / 2) := by
        have hb_52_12 : ‖b‖ ^ (-(5 : ℝ) / 2) ≤ 9 * ‖b‖ ^ (-(1 : ℝ) / 2) := by
          have h1 : ‖b‖ ^ (-(5 : ℝ) / 2) = ‖b‖ ^ (-(1 : ℝ) / 2) * (‖b‖ ^ 2)⁻¹ := by
            rw [← Real.rpow_two, ← Real.rpow_neg hb_pos.le, ← Real.rpow_add hb_pos]; congr 1; norm_num
          rw [h1]
          have hinv3 : ‖b‖⁻¹ ≤ 3 := by
            rw [inv_le_comm₀ hb_pos (by norm_num)]; linarith [show (1 / 3 : ℝ) ≤ (1 + v) / 3 by linarith]
          have hinv9 : (‖b‖ ^ 2)⁻¹ ≤ 9 := by
            rw [← inv_pow]; exact (pow_le_pow_left₀ (inv_nonneg.mpr hb_pos.le) hinv3 2).trans_eq (by norm_num)
          nlinarith [Real.rpow_nonneg hb_pos.le (-(1 : ℝ) / 2)]
        calc ‖b‖⁻¹ ^ p * ‖b‖ ^ (-(5 : ℝ) / 2)
            ≤ ‖b‖⁻¹ ^ p * (9 * ‖b‖ ^ (-(1 : ℝ) / 2)) := by gcongr
          _ = 9 * (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)) := by ring
          _ ≤ 9 * (3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) := by gcongr
          _ = 3 ^ (p + 3) / (1 + v) ^ ((p : ℝ) + 1 / 2) := by
              rw [show p + 3 = (p + 1) + 2 by omega, pow_add]; ring
      have hinv_x : ((c * x) ^ 2)⁻¹ ≤ ((c * (xiStar / 2)) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hx_ge hc0.le) 2)
      have h43 : (4 * π / 3) ^ (-(5 : ℝ) / 2) = ((4 * π / 3) ^ (5 / 2 : ℝ))⁻¹ := by
        rw [show (-(5 : ℝ) / 2) = -(5 / 2 : ℝ) by ring, Real.rpow_neg (by positivity)]
      rw [h43]
      calc x ^ p * ‖b‖⁻¹ ^ p *
            (√(4 * π ^ 2 / 3) * (c * x) ^ (1 / 2 : ℝ) * besselAs (c * (2 * π * x / 3)) *
              (((4 * π / 3) ^ (5 / 2 : ℝ))⁻¹ * (c * x) ^ (-(5 : ℝ) / 2) * ‖b‖ ^ (-(5 : ℝ) / 2)))
          = (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(5 : ℝ) / 2)) *
              (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (5 / 2 : ℝ)) *
              ((c * x) ^ (1 / 2 : ℝ) * (c * x) ^ (-(5 : ℝ) / 2)) *
              (x ^ p * besselAs (c * (2 * π * x / 3))) := by ring
        _ = (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(5 : ℝ) / 2)) *
              (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (5 / 2 : ℝ)) * ((c * x) ^ 2)⁻¹ *
              (x ^ p * besselAs (c * (2 * π * x / 3))) := by rw [hcx_rpow]
        _ ≤ (3 ^ (p + 3) / (1 + v) ^ ((p : ℝ) + 1 / 2)) *
              (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (5 / 2 : ℝ)) * ((c * (xiStar / 2)) ^ 2)⁻¹ *
              ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) := by
            gcongr
            · exact mul_nonneg (by positivity) (besselAs_pos (by positivity)).le
            · exact (besselAs_pos (by positivity)).le
        _ = (3 ^ (p + 3) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (5 / 2 : ℝ)) / (xiStar / 2) ^ 2) /
              (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) := by
            rw [mul_pow, mul_inv]; ring
    have hterm2 : x ^ p * ‖b‖⁻¹ ^ p * ((4 * π / 3) * c * x * ‖b‖) ^ (-(1 : ℝ) / 2) ≤
        (3 ^ (p + 1) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) * C_et) /
          (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) := by
      rw [Real.mul_rpow (by positivity) hb_pos.le,
        show (4 * π / 3) * c * x = (4 * π / 3) * (c * x) by ring,
        Real.mul_rpow (by positivity : 0 ≤ 4 * π / 3) (by positivity : 0 ≤ c * x)]
      have h1_eq : (1 : ℝ) = Real.exp (-(c * (2 * π / 3) * x)) *
          (√(4 * π ^ 2 / 3) * (c * x) ^ (1 / 2 : ℝ) * besselAs (c * (2 * π * x / 3))) := by
        rw [← hexp_eq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hcx_1 : (c * x) ^ (1 / 2 : ℝ) * (c * x) ^ (-(1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + -(1 : ℝ) / 2 = 0 by norm_num, Real.rpow_zero]
      have hexp_c2 : Real.exp (-(c * (2 * π / 3) * x)) ≤ C_et / c ^ 2 := by
        have h1 := het_le
        rw [Real.rpow_two] at h1
        have h2 : c * (2 * π / 3 * (xiStar / 2)) ≤ c * (2 * π / 3) * x := by
          rw [show c * (2 * π / 3 * (xiStar / 2)) = c * (2 * π / 3) * (xiStar / 2) by ring]; gcongr
        rw [le_div_iff₀ (by positivity)]
        calc Real.exp (-(c * (2 * π / 3) * x)) * c ^ 2
            ≤ Real.exp (-((2 * π / 3 * (xiStar / 2)) * c)) * (C_et * Real.exp ((2 * π / 3 * (xiStar / 2)) * c)) :=
              mul_le_mul (Real.exp_le_exp.mpr (by linarith)) h1 (by positivity) (Real.exp_pos _).le
          _ = C_et * (Real.exp (-((2 * π / 3 * (xiStar / 2)) * c)) * Real.exp ((2 * π / 3 * (xiStar / 2)) * c)) := by ring
          _ = C_et := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have h2p : x ^ p ≤ (2 * x) ^ p := pow_le_pow_left₀ hx_pos.le (by linarith) p
      have h43 : (4 * π / 3) ^ (-(1 : ℝ) / 2) = ((4 * π / 3) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity)]
      rw [h43]
      calc x ^ p * ‖b‖⁻¹ ^ p * (((4 * π / 3) ^ (1 / 2 : ℝ))⁻¹ * (c * x) ^ (-(1 : ℝ) / 2) * ‖b‖ ^ (-(1 : ℝ) / 2))
          = 1 * (x ^ p * ‖b‖⁻¹ ^ p * (((4 * π / 3) ^ (1 / 2 : ℝ))⁻¹ * (c * x) ^ (-(1 : ℝ) / 2) * ‖b‖ ^ (-(1 : ℝ) / 2))) :=
            (one_mul _).symm
        _ = (Real.exp (-(c * (2 * π / 3) * x)) *
              (√(4 * π ^ 2 / 3) * (c * x) ^ (1 / 2 : ℝ) * besselAs (c * (2 * π * x / 3)))) *
              (x ^ p * ‖b‖⁻¹ ^ p * (((4 * π / 3) ^ (1 / 2 : ℝ))⁻¹ * (c * x) ^ (-(1 : ℝ) / 2) * ‖b‖ ^ (-(1 : ℝ) / 2))) := by
            rw [← h1_eq]
        _ = (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)) *
              (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) *
              Real.exp (-(c * (2 * π / 3) * x)) *
              ((c * x) ^ (1 / 2 : ℝ) * (c * x) ^ (-(1 : ℝ) / 2)) *
              (x ^ p * besselAs (c * (2 * π * x / 3))) := by ring
        _ = (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)) *
              (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) *
              Real.exp (-(c * (2 * π / 3) * x)) *
              (x ^ p * besselAs (c * (2 * π * x / 3))) := by rw [hcx_1, mul_one]
        _ ≤ (3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) *
              (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) * (C_et / c ^ 2) *
              ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) := by
            gcongr
            · exact mul_nonneg (by positivity) (besselAs_pos (by positivity)).le
            · exact (besselAs_pos (by positivity)).le
        _ = _ := by ring
    dsimp [T1]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
      Real.norm_of_nonneg (by dsimp [φ']; positivity),
      norm_pow, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hx_pos.le, div_eq_mul_inv, mul_pow]
    calc 2 * π * |g (φ x)| * (x ^ p * ‖b‖⁻¹ ^ p) * ‖besselIC p z - besselTwoTermP p z‖ * φ' x
        ≤ 2 * π * |g (φ x)| * (x ^ p * ‖b‖⁻¹ ^ p) *
            (CB * (Real.exp (c * (2 * π / 3) * x) * ((4 * π / 3) * c * x * ‖b‖) ^ (-(5 : ℝ) / 2) +
              ((4 * π / 3) * c * x * ‖b‖) ^ (-(1 : ℝ) / 2))) * φ' x := by gcongr
      _ = 2 * π * CB * |g (φ x)| * φ' x *
            (x ^ p * ‖b‖⁻¹ ^ p * (Real.exp (c * (2 * π / 3) * x) * ((4 * π / 3) * c * x * ‖b‖) ^ (-(5 : ℝ) / 2)) +
             x ^ p * ‖b‖⁻¹ ^ p * ((4 * π / 3) * c * x * ‖b‖) ^ (-(1 : ℝ) / 2)) := by ring
      _ ≤ 2 * π * CB * |g (φ x)| * φ' x *
            ((3 ^ (p + 3) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (5 / 2 : ℝ)) / (xiStar / 2) ^ 2) /
                (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) +
             (3 ^ (p + 1) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) * C_et) /
                (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3)))) := by
            gcongr
      _ = (2 * π * CB * 3 ^ (p + 3) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (5 / 2 : ℝ)) / (xiStar / 2) ^ 2 +
            2 * π * CB * 3 ^ (p + 1) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) * C_et) /
              (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) *
            (|g (φ x)| * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) * φ' x) := by ring
      _ ≤ (2 * π * CB * 3 ^ (p + 3) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (5 / 2 : ℝ)) / (xiStar / 2) ^ 2 +
            2 * π * CB * 3 ^ (p + 1) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) * C_et) /
              (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) *
            (|g (φ x)| * ((2 / q₀) * prob.cardyV (c / 12) (φ x)) * φ' x) := by gcongr
      _ = (C_t1 / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
            (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) := by dsimp [C_t1]; ring
  have hT2_bd : ‖T2‖ ≤ (C_t2 / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
      (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) := by
    dsimp [T2]
    have hexp1 : ‖Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hexp1, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by dsimp [φ']; positivity)]
    have hcardy2 : |(2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
          prob.cardyV (c / 12) (φ x) / nullAmp prob x * (1 - gwOmega prob x / c)| ≤
        (C3t / (c ^ 2 * q₀)) * prob.cardyV (c / 12) (φ x) := by
      have hrew : (2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
            prob.cardyV (c / 12) (φ x) / nullAmp prob x * (1 - gwOmega prob x / c) =
          (cardyLeading prob c x -
            prob.cardyV (c / 12) (φ x) * (1 - gwOmega prob x / c)) / nullAmp prob x := by
        unfold cardyLeading; dsimp [p]; field_simp [hq_pos.ne']
      rw [hrew, abs_div, abs_of_pos hq_pos]
      calc |cardyLeading prob c x - prob.cardyV (c / 12) (φ x) * (1 - gwOmega prob x / c)| / nullAmp prob x
          ≤ (C3t * prob.cardyV (c / 12) (φ x) / c ^ 2) / q₀ :=
            div_le_div₀ (by positivity) hV3t hq0_pos hq_ge
        _ = (C3t / (c ^ 2 * q₀)) * prob.cardyV (c / 12) (φ x) := by ring
    have hcardy1 : |(2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
          prob.cardyV (c / 12) (φ x) / nullAmp prob x| ≤
        (2 * CV / (c * q₀)) * prob.cardyV (c / 12) (φ x) := by
      have hdiff_eq : (2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
            prob.cardyV (c / 12) (φ x) / nullAmp prob x =
          -(cardyLeading prob c x / nullAmp prob x) *
            (prob.cardyV (c / 12) (φ x) / cardyLeading prob c x - 1) := by
        have h1 : (2 * x) ^ p * besselAs (c * (2 * π * x / 3)) =
            cardyLeading prob c x / nullAmp prob x := by
          unfold cardyLeading; dsimp [p]; field_simp [hq_pos.ne']
        rw [h1]; field_simp [hq_pos.ne', hlead_pos.ne']; ring
      rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos (div_pos hlead_pos hq_pos)]
      have hlead_le : cardyLeading prob c x ≤ 2 * prob.cardyV (c / 12) (φ x) := by linarith
      calc cardyLeading prob c x / nullAmp prob x *
            |prob.cardyV (c / 12) (φ x) / cardyLeading prob c x - 1|
          ≤ (2 * prob.cardyV (c / 12) (φ x)) / q₀ * (CV / c) :=
            mul_le_mul (div_le_div₀ (by positivity) hlead_le hq0_pos hq_ge) hV_err
              (abs_nonneg _) (by positivity)
        _ = (2 * CV / (c * q₀)) * prob.cardyV (c / 12) (φ x) := by ring
    have hβ_bd : ‖β‖ ≤ B_p / c := by
      dsimp [β, B_p]
      rw [norm_div, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_of_nonneg hc0.le, Real.norm_of_nonneg hx_pos.le]
      have hden : 16 * π * (xiStar / 2) * c ≤ 32 * π * c * x * ‖b‖ := by
        have h1 : 16 * π * (xiStar / 2) * c = 32 * π * c * (xiStar / 2) * (1 / 2) := by ring
        rw [h1]; gcongr
      calc 3 * |4 * (p : ℝ) ^ 2 - 1| / (32 * π * c * x * ‖b‖)
          ≤ 3 * |4 * (p : ℝ) ^ 2 - 1| / (16 * π * (xiStar / 2) * c) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * (xiStar / 2)) / c := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; ring
    have hmid_bd : ‖((((2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
          prob.cardyV (c / 12) (φ x) / nullAmp prob x * (1 - gwOmega prob x / c) : ℝ) : ℂ)) +
        ((((2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
          prob.cardyV (c / 12) (φ x) / nullAmp prob x : ℝ) : ℂ)) * β‖ ≤
        ((C3t + 2 * CV * B_p) / (c ^ 2 * q₀)) * prob.cardyV (c / 12) (φ x) := by
      calc _ ≤ ‖((((2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
            prob.cardyV (c / 12) (φ x) / nullAmp prob x * (1 - gwOmega prob x / c) : ℝ) : ℂ))‖ +
          ‖((((2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
            prob.cardyV (c / 12) (φ x) / nullAmp prob x : ℝ) : ℂ)) * β‖ := norm_add_le _ _
        _ = |(2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
              prob.cardyV (c / 12) (φ x) / nullAmp prob x * (1 - gwOmega prob x / c)| +
            |(2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
              prob.cardyV (c / 12) (φ x) / nullAmp prob x| * ‖β‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (C3t / (c ^ 2 * q₀)) * prob.cardyV (c / 12) (φ x) +
            ((2 * CV / (c * q₀)) * prob.cardyV (c / 12) (φ x)) * (B_p / c) :=
            add_le_add hcardy2 (mul_le_mul hcardy1 hβ_bd (norm_nonneg _) (by positivity))
        _ = ((C3t + 2 * CV * B_p) / (c ^ 2 * q₀)) * prob.cardyV (c / 12) (φ x) := by ring
    calc ‖edgeLeadingPref prob.w v‖ * |g (φ x)| * _ * φ' x
        ≤ (√2 * π * 3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) * |g (φ x)| *
            (((C3t + 2 * CV * B_p) / (c ^ 2 * q₀)) * prob.cardyV (c / 12) (φ x)) * φ' x := by gcongr
      _ = (C_t2 / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
            (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) := by dsimp [C_t2]; ring
  rw [hdecomp]
  calc ‖T1 + T2‖ ≤ ‖T1‖ + ‖T2‖ := norm_add_le _ _
    _ ≤ (C_t1 / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2))) * (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) +
        (C_t2 / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2))) * (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) :=
          add_le_add hT1_bd hT2_bd
    _ = ((C_t1 + C_t2) / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
          (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) := by ring

/-- **`ctu:strip` (2) at two-term `O(c⁻²)` precision (`generalWeight_edge_hankel_two`)**:
for every `prob : FixedWeightProblem`, there exist `c₀, C > 0` such that for all `c ≥ c₀`,
all `g ∈ TestClass prob (c / 12)`, and all `v ≥ 0`:
`‖hankelContinuationW prob.w c g (v + i/2) - edgeTwoIntegral prob c g v‖ ≤ C M[g] / (c² (1 + v)^{p + 1/2})`. -/
theorem generalWeight_edge_hankel_two (prob : FixedWeightProblem) :
    ∃ c₀ C : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        ∀ {v : ℝ}, 0 ≤ v →
          ‖hankelContinuationW prob.w c g ((v : ℂ) + Complex.I / 2) -
            edgeTwoIntegral prob c g v‖ ≤
            C * prob.cardyNorm (c / 12) g / (c ^ 2 * (1 + v) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ))) := by
  have hξ := xiStar_pos
  set p : ℕ := prob.w - 1 with hp_def
  obtain ⟨CB, hCB_pos, hB2⟩ := besselIC_two_term_sharp p
  obtain ⟨CV, hCV_pos, hV_lead⟩ := generalWeight_cardyV_leading prob (x₀ := xiStar / 2) (by positivity)
  obtain ⟨c3t, C3t, hc3t, hC3t, hV3t⟩ := cardyLeading_sub_cardyV_three_term prob (x₀ := xiStar / 2) (by positivity)
  obtain ⟨Mω, hMω, hω_bd⟩ := gwOmega_abs_le prob (x₀ := xiStar / 2) (by positivity)
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity)
  obtain ⟨c_pt, C_pt, κ_pt, hc_pt, hC_pt, hκ_pt, hpt_exp⟩ := pointwise_g_exp_small prob
  obtain ⟨c_int, hc_int, hint_W⟩ := hankelContinuationW_integrable prob
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
  let κ_tail : ℝ := 2 * π / 3 * (xiStar / 2)
  have hκ_tail_pos : 0 < κ_tail := by dsimp [κ_tail]; positivity
  obtain ⟨C_et, _, het_le⟩ := Integration.exists_rpow_le_mul_exp (p := (2 : ℝ)) (κ := κ_tail) hκ_tail_pos
  have hCet_pos : 0 < C_et := by
    have h1 := het_le 1 le_rfl; simp at h1; nlinarith [Real.exp_pos κ_tail]
  obtain ⟨C_eh, _, heh_le⟩ := Integration.exists_rpow_le_mul_exp (p := (3 : ℝ)) (κ := κ_pt) hκ_pt
  have hCeh_pos : 0 < C_eh := by
    have h1 := heh_le 1 le_rfl; simp at h1; nlinarith [Real.exp_pos κ_pt]
  let c₀ : ℝ := max (max (max c_pt c_int) (max c3t (max 1 (24 * prob.totalShift))))
    (max (2 * CV) (max (36 / (2 * π / 3 * (xiStar / 2))) 1))
  let C_h1 : ℝ := 2 * π * (2 * π * 75) ^ p * 75 * C_pt * C_eh
  let C_h2 : ℝ := 2 * π * (10 + (p : ℝ) * π) * 3 ^ (p + 1) * (xiStar / 2) ^ (p + 1) * C_pt * C_eh
  let C_t1 : ℝ := (2 * π * CB * 3 ^ (p + 3) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (5 / 2 : ℝ)) / (xiStar / 2) ^ 2 +
    2 * π * CB * 3 ^ (p + 1) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) * C_et) * (2 / q₀)
  let B_p : ℝ := |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * (xiStar / 2))
  let C_t2 : ℝ := √2 * π * 3 ^ (p + 1) / q₀ * (C3t + 2 * CV * B_p)
  let C_tot : ℝ := C_h1 + C_h2 + C_t1 + C_t2
  refine ⟨c₀, C_tot, (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
    by positivity, fun {c} hc {g} hg {v} hv => ?_⟩
  have hc_pt' : c_pt ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hc_int' : c_int ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hc_3t' : c3t ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hc)
  have hcm : max 1 (24 * prob.totalShift) ≤ c :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcm
  have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans hcm
  have hc0 : 0 < c := by linarith
  have hc_2CV : 2 * CV ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc_warg : 36 / (2 * π / 3 * (xiStar / 2)) ≤ c :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have ha_le : prob.totalShift ≤ c / 12 := by linarith [prob.totalShift_nonneg]
  set b : ℂ := (v : ℂ) + Complex.I / 2 with hb_def
  have hb_im : |b.im| ≤ 1 / 2 := by simp [b]
  have hb_ge : (1 + v) / 3 ≤ ‖b‖ := norm_v_add_I_div_two_ge' hv
  have hb_ge_half : (1 / 2 : ℝ) ≤ ‖b‖ := by
    have : ‖b‖ = √(v ^ 2 + (1 / 2 : ℝ) ^ 2) := by
      have h1 : b = (v : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by dsimp [b]; push_cast; ring
      rw [h1, Complex.norm_add_mul_I]
    rw [this, Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le (by positivity) hb_ge
  have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp hb_pos.ne'
  set M : ℝ := prob.cardyNorm (c / 12) g
  have hM_nn : 0 ≤ M := prob.cardyNorm_nonneg ha_le g
  set t₀ : ℝ := c * (xiStar / 2) ^ 2 / 3 with ht₀_def
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  have hint_full := hint_W hc_int' hg hb_im
  have hsplit_H : hankelContinuationW prob.w c g b =
      (-2 * (π : ℂ)) * (∫ t in Ioc 0 t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) +
      (-2 * (π : ℂ)) * (∫ t in Ioi t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) := by
    unfold hankelContinuationW
    rw [← mul_add, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi ht₀_pos.le)),
      Ioc_union_Ioi_eq_Ioi ht₀_pos.le]
  have hexp_c3 : c ^ 3 * Real.exp (-κ_pt * c) ≤ C_eh := by
    have h1 := heh_le c hc1
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    calc c ^ 3 * Real.exp (-κ_pt * c)
        ≤ (C_eh * Real.exp (κ_pt * c)) * Real.exp (-κ_pt * c) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = C_eh * (Real.exp (κ_pt * c) * Real.exp (-κ_pt * c)) := by ring
      _ = C_eh := by rw [← Real.exp_add, show κ_pt * c + -κ_pt * c = 0 by ring, Real.exp_zero, mul_one]
  have hhead_bd : ‖(-2 * (π : ℂ)) *
      ∫ t in Ioc 0 t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)‖ ≤
      (C_h1 + C_h2) * M / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) :=
    edge_hankel_two_head_bd prob hc1 hv hC_pt hCeh_pos hexp_c3 hg hM_nn
      (fun {x} hx0 hx_le => hpt_exp hc_pt' hg hx0 hx_le)
  -- **PART B: Tail bound on `Ioi (xiStar / 2)`**
  let φ : ℝ → ℝ := fun x => c * x ^ 2 / 3
  let φ' : ℝ → ℝ := fun x => 2 * c * x / 3
  have him_tail : φ '' Ioi (xiStar / 2) = Ioi t₀ := by
    ext t; simp only [mem_image, mem_Ioi]; constructor
    · rintro ⟨x, hx, rfl⟩; dsimp [φ, t₀]
      have : (xiStar / 2) ^ 2 < x ^ 2 := pow_lt_pow_left₀ hx (by positivity) two_ne_zero
      gcongr
    · intro ht
      have ht_pos : 0 < t := lt_trans ht₀_pos ht
      refine ⟨√(3 * t / c), ?_, ?_⟩
      · rw [Real.lt_sqrt (by positivity), lt_div_iff₀ hc0]; dsimp [t₀] at ht; linarith
      · dsimp [φ]; rw [Real.sq_sqrt (by positivity)]; field_simp [hc0.ne']
  have hderiv_tail : ∀ x ∈ Ioi (xiStar / 2), HasDerivWithinAt φ (φ' x) (Ioi (xiStar / 2)) x :=
    fun x _ => ((hasDerivAt_pow 2 x).const_mul c |>.div_const 3).congr_deriv (by ring) |>.hasDerivWithinAt
  have hinj_tail : Set.InjOn φ (Ioi (xiStar / 2)) := fun x hx y hy hxy => by
    have hsq : x ^ 2 = y ^ 2 := by
      have hxy' : c * x ^ 2 / 3 = c * y ^ 2 / 3 := hxy
      nlinarith [hc0]
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (lt_trans (by positivity) hx).le,
      Real.sqrt_sq (lt_trans (by positivity) hy).le] at h1
  have hsub_tail : (-2 * (π : ℂ)) *
        (∫ t in Ioi t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) =
      ∫ x in Ioi (xiStar / 2),
        (-2 * (π : ℂ)) * (g (φ x) : ℂ) *
          kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ) * ((φ' x : ℝ) : ℂ) := by
    have hcov : ∫ t in Ioi t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ) =
        ∫ x in Ioi (xiStar / 2),
          ((φ' x : ℝ) : ℂ) * ((g (φ x) : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ)) := by
      rw [← him_tail, integral_image_eq_integral_abs_deriv_smul (f' := φ') measurableSet_Ioi
        hderiv_tail hinj_tail]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [abs_of_pos (by dsimp [φ']; have := lt_trans (by positivity) hx; positivity), Complex.real_smul]
    rw [hcov, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  have hV_int_x : IntegrableOn (fun x : ℝ => |g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x)
      (Ioi (xiStar / 2)) := by
    have h1 := hg.int_cardy.mono_set (Ioi_subset_Ioi ht₀_pos.le)
    rw [← him_tail, integrableOn_image_iff_integrableOn_abs_deriv_smul (f' := φ') measurableSet_Ioi
      hderiv_tail hinj_tail] at h1
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only [Function.comp_apply]
    rw [smul_eq_mul, abs_of_pos (by dsimp [φ']; have := lt_trans (by positivity) hx; positivity), mul_comm]
  have hV_int_le_M : ∫ x in Ioi (xiStar / 2), |g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x ≤ M := by
    have hcov : ∫ t in Ioi t₀, |g t| * prob.cardyV (c / 12) t =
        ∫ x in Ioi (xiStar / 2), |g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x := by
      rw [← him_tail, integral_image_eq_integral_abs_deriv_smul (f' := φ') measurableSet_Ioi
        hderiv_tail hinj_tail]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [smul_eq_mul, abs_of_pos (by dsimp [φ']; have := lt_trans (by positivity) hx; positivity), mul_comm]
    rw [← hcov]
    refine setIntegral_mono_set hg.int_cardy ?_ (Ioi_subset_Ioi ht₀_pos.le).eventuallySubset
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
      mul_nonneg (abs_nonneg _) (prob.cardyV_nonneg ha_le (mem_Ioi.mp ht).le))
  let tailIntegrand : ℝ → ℂ := fun x =>
    (-2 * (π : ℂ)) * (g (φ x) : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ) * ((φ' x : ℝ) : ℂ)
  let twoIntegrand : ℝ → ℂ := fun x =>
    edgeLeadingPref prob.w v *
      (((g (φ x) * prob.cardyV (c / 12) (φ x) / nullAmp prob x : ℝ) : ℂ) *
        ((1 : ℂ) - ((gwOmega prob x / c : ℝ) : ℂ) -
          (3 * Complex.I * ((4 * (p : ℝ) ^ 2 - 1 : ℝ) : ℂ)) /
            (32 * (π : ℂ) * (c : ℂ) * (x : ℂ) * b)) *
        Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) * ((φ' x : ℝ) : ℂ))
  have htail_diff_pt : ∀ x ∈ Ioi (xiStar / 2),
      ‖tailIntegrand x - twoIntegrand x‖ ≤
        ((C_t1 + C_t2) / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
          (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) := fun x hx =>
    edge_hankel_two_tail_pt prob hc1 hv (mem_Ioi.mp hx).le hCB_pos hCV_pos hC3t hCet_pos
      hc_2CV hc_warg hB2 (hV_lead hcm (mem_Ioi.mp hx).le) (hV3t hc_3t' (mem_Ioi.mp hx).le)
      (het_le c hc1) g
  have htail_int : IntegrableOn tailIntegrand (Ioi (xiStar / 2)) := by
    have h1 := hint_full.mono_set (Ioi_subset_Ioi ht₀_pos.le)
    rw [← him_tail, integrableOn_image_iff_integrableOn_abs_deriv_smul (f' := φ') measurableSet_Ioi
      hderiv_tail hinj_tail] at h1
    have h1' : IntegrableOn (fun x => (-2 * (π : ℂ)) *
        (|φ' x| • ((g (φ x) : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ)))) (Ioi (xiStar / 2)) :=
      h1.const_mul (-2 * (π : ℂ))
    refine h1'.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only [tailIntegrand]
    rw [abs_of_pos (by dsimp [φ']; have := lt_trans (by positivity) hx; positivity), Complex.real_smul]; ring
  have htwo_int : IntegrableOn twoIntegrand (Ioi (xiStar / 2)) := by
    let B_fac : ℝ := 1 + Mω / c + B_p / c
    refine (hV_int_x.const_mul (‖edgeLeadingPref prob.w v‖ * B_fac / q₀)).mono' ?_
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
    · have hcont_V : Continuous (prob.cardyV (c / 12)) := by
        have heq : prob.cardyV (c / 12) = fun t : ℝ => (cardyVC prob (c / 12) (t : ℂ)).re := by
          ext t; rw [cardyVC_ofReal, Complex.ofReal_re]
        rw [heq]
        exact Complex.continuous_re.comp ((cardyVC_entire prob (c / 12)).continuous.comp Complex.continuous_ofReal)
      have hcont_q : ContinuousOn (nullAmp prob) (Ioi (xiStar / 2)) := by
        have : nullAmp prob = fun x => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) :=
          funext (nullAmp_eq_prod prob)
        rw [this]; fun_prop
      have hq_ne : ∀ x ∈ Ioi (xiStar / 2), nullAmp prob x ≠ 0 := fun x hx =>
        (lt_of_lt_of_le hq0_pos (hq_bds (mem_Ioi.mp hx).le).1).ne'
      have hcont_r : ContinuousOn (fun x => g (φ x) * prob.cardyV (c / 12) (φ x) / nullAmp prob x)
          (Ioi (xiStar / 2)) :=
        ((hg.cont.comp (by dsimp [φ]; fun_prop : Continuous φ).continuousOn
            fun x _ => mem_Ici.mpr (by dsimp [φ]; positivity)).mul
          (hcont_V.comp (by dsimp [φ]; fun_prop : Continuous φ)).continuousOn).div hcont_q hq_ne
      have hcont_br : ContinuousOn (fun x : ℝ =>
          (1 : ℂ) - ((gwOmega prob x / c : ℝ) : ℂ) -
            (3 * Complex.I * ((4 * (p : ℝ) ^ 2 - 1 : ℝ) : ℂ)) /
              (32 * (π : ℂ) * (c : ℂ) * (x : ℂ) * b)) (Ioi (xiStar / 2)) := by
        have hωc : ContinuousOn (fun x : ℝ => ((gwOmega prob x / c : ℝ) : ℂ)) (Ioi (xiStar / 2)) :=
          Complex.continuous_ofReal.comp_continuousOn
            (((continuousOn_gwOmega prob).mono (Ioi_subset_Ioi (by positivity))).div_const c)
        have hinv : ContinuousOn (fun x : ℝ =>
            (3 * Complex.I * ((4 * (p : ℝ) ^ 2 - 1 : ℝ) : ℂ)) /
              (32 * (π : ℂ) * (c : ℂ) * (x : ℂ) * b)) (Ioi (xiStar / 2)) :=
          continuousOn_const.div
            (((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul continuousOn_const))
            fun x hx => mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
              (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
              (Complex.ofReal_ne_zero.mpr hc0.ne'))
              (Complex.ofReal_ne_zero.mpr (lt_trans (by positivity) hx).ne')) hb_ne
        exact (continuousOn_const.sub hωc).sub hinv
      dsimp [twoIntegrand]
      exact (continuousOn_const.mul
        ((((Complex.continuous_ofReal.comp_continuousOn hcont_r).mul hcont_br).mul
          (by fun_prop : Continuous fun x : ℝ => Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ))).continuousOn).mul
          (Complex.continuous_ofReal.comp (by dsimp [φ']; fun_prop)).continuousOn)).aestronglyMeasurable
        measurableSet_Ioi
    · dsimp [twoIntegrand]
      have hx_ge : xiStar / 2 ≤ x := (mem_Ioi.mp hx).le
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_ge
      have hexp1 : ‖Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      have hq_ge : q₀ ≤ nullAmp prob x := (hq_bds hx_ge).1
      have hq_pos : 0 < nullAmp prob x := lt_of_lt_of_le hq0_pos hq_ge
      have hV_nn : 0 ≤ prob.cardyV (c / 12) (φ x) := prob.cardyV_nonneg ha_le (by dsimp [φ]; positivity)
      have hφ'_nn : 0 ≤ φ' x := by dsimp [φ']; positivity
      have hbr_bd : ‖(1 : ℂ) - ((gwOmega prob x / c : ℝ) : ℂ) -
            (3 * Complex.I * ((4 * (p : ℝ) ^ 2 - 1 : ℝ) : ℂ)) /
              (32 * (π : ℂ) * (c : ℂ) * (x : ℂ) * b)‖ ≤ B_fac := by
        have h1 : ‖((gwOmega prob x / c : ℝ) : ℂ)‖ ≤ Mω / c := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hc0]
          exact div_le_div_of_nonneg_right (hω_bd hx_ge) hc0.le
        have h2 : ‖(3 * Complex.I * ((4 * (p : ℝ) ^ 2 - 1 : ℝ) : ℂ)) /
              (32 * (π : ℂ) * (c : ℂ) * (x : ℂ) * b)‖ ≤ B_p / c := by
          dsimp [B_p]
          rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
            Complex.norm_ofNat, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_of_nonneg Real.pi_pos.le,
            Real.norm_of_nonneg hc0.le, Real.norm_of_nonneg hx_pos.le]
          have hden : 16 * π * (xiStar / 2) * c ≤ 32 * π * c * x * ‖b‖ := by
            rw [show 16 * π * (xiStar / 2) * c = 32 * π * c * (xiStar / 2) * (1 / 2) by ring]; gcongr
          calc 3 * |4 * (p : ℝ) ^ 2 - 1| / (32 * π * c * x * ‖b‖)
              ≤ 3 * |4 * (p : ℝ) ^ 2 - 1| / (16 * π * (xiStar / 2) * c) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            _ = |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * (xiStar / 2)) / c := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; ring
        calc _ ≤ ‖(1 : ℂ) - ((gwOmega prob x / c : ℝ) : ℂ)‖ +
              ‖(3 * Complex.I * ((4 * (p : ℝ) ^ 2 - 1 : ℝ) : ℂ)) /
                (32 * (π : ℂ) * (c : ℂ) * (x : ℂ) * b)‖ := norm_sub_le _ _
          _ ≤ (‖(1 : ℂ)‖ + ‖((gwOmega prob x / c : ℝ) : ℂ)‖) + B_p / c :=
              add_le_add (norm_sub_le _ _) h2
          _ ≤ 1 + Mω / c + B_p / c := by rw [norm_one]; linarith
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hexp1, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hV_nn, abs_of_pos hq_pos,
        Real.norm_of_nonneg hφ'_nn]
      calc ‖edgeLeadingPref prob.w v‖ * ((|g (φ x)| * prob.cardyV (c / 12) (φ x) / nullAmp prob x) *
              ‖_‖ * φ' x)
          ≤ ‖edgeLeadingPref prob.w v‖ * ((|g (φ x)| * prob.cardyV (c / 12) (φ x) / q₀) * B_fac * φ' x) := by
            gcongr
        _ = ‖edgeLeadingPref prob.w v‖ * B_fac / q₀ * (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) := by ring
  have htail_bd : ‖(-2 * (π : ℂ)) *
        (∫ t in Ioi t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) -
      edgeTwoIntegral prob c g v‖ ≤
      (C_t1 + C_t2) * M / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by
    rw [hsub_tail]
    have htwo_eq : edgeTwoIntegral prob c g v = ∫ x in Ioi (xiStar / 2), twoIntegrand x := by
      unfold edgeTwoIntegral; rw [← MeasureTheory.integral_const_mul]
    rw [htwo_eq, ← integral_sub htail_int htwo_int]
    calc ‖∫ x in Ioi (xiStar / 2), (tailIntegrand x - twoIntegrand x)‖
        ≤ ∫ x in Ioi (xiStar / 2), ‖tailIntegrand x - twoIntegrand x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (xiStar / 2),
            ((C_t1 + C_t2) / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
              (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) :=
          setIntegral_mono_on (htail_int.sub htwo_int).norm
            (hV_int_x.const_mul _) measurableSet_Ioi htail_diff_pt
      _ = ((C_t1 + C_t2) / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
            ∫ x in Ioi (xiStar / 2), |g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ ((C_t1 + C_t2) / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2))) * M := by gcongr
      _ = (C_t1 + C_t2) * M / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by ring
  rw [hsplit_H, add_sub_assoc]
  calc ‖(-2 * (π : ℂ)) * (∫ t in Ioc 0 t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) +
          ((-2 * (π : ℂ)) * (∫ t in Ioi t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) -
            edgeTwoIntegral prob c g v)‖
      ≤ ‖(-2 * (π : ℂ)) * (∫ t in Ioc 0 t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ))‖ +
        ‖(-2 * (π : ℂ)) * (∫ t in Ioi t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) -
          edgeTwoIntegral prob c g v‖ := norm_add_le _ _
    _ ≤ (C_h1 + C_h2) * M / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) +
        (C_t1 + C_t2) * M / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) := add_le_add hhead_bd htail_bd
    _ = C_tot * M / (c ^ 2 * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by dsimp [C_tot]; ring

/-! ### 4. Subleading dual edge kernel `gwKedge1Eps`, uniform bounds, and Virasoro bridge -/

/-- General-weight subleading dual edge kernel `K_{edge,1}^{ε,(w,A)}(x'; c)`
(`ctu:main` Step 0, `cts:Kedge-eps` with `(1 - 2iv)⁻¹`). -/
def gwKedge1Eps (w : ℕ) (A : ℝ → ℝ) (c ε x' : ℝ) : ℝ :=
  -(√(2 * c / 3)) *
    (Complex.exp (Complex.I * (π : ℂ) / 4) *
      ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand w A c ε x' v *
        ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹).re

private lemma norm_inv_one_sub_two_I_mul_le' (v : ℝ) :
    ‖((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  have hge1 : 1 ≤ ‖(1 : ℂ) - 2 * Complex.I * (v : ℂ)‖ := by
    rw [show (1 : ℂ) - 2 * Complex.I * (v : ℂ) = (1 : ℝ) + ((-2 * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_add_mul_I]
    exact Real.one_le_sqrt.mpr (by nlinarith)
  exact inv_le_one_of_one_le₀ hge1

lemma gwKedgeEpsIntegrand_vT_norm_le (prob : FixedWeightProblem) {c ε x' τ : ℝ}
    (hx' : xiStar / 2 ≤ x') (hτ : 0 ≤ τ) :
    ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)‖ ≤
      (1 / prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))) * lowerWeps ε (Real.tanh (π * τ / 4)) := by
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
  have hqx' : q₀ ≤ nullAmp prob x' := (hq_bds hx').1
  have hF'_le1 : edgeF' (vT τ) ≤ 1 := by
    unfold edgeF'
    exact div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.cosh_sq (π * vT τ)])) (Real.sqrt_nonneg _)
  have hAxT_le1 : nullAmp prob (xT τ) ≤ 1 := (hq_bds (by linarith [xiStar_le_xT τ, xiStar_pos])).2
  have hAxT_nn : 0 ≤ nullAmp prob (xT τ) := (lt_of_lt_of_le hq0_pos (hq_bds (by linarith [xiStar_le_xT τ, xiStar_pos])).1).le
  have hmt_n : ‖lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2‖ =
      lowerWeps ε (Real.tanh (π * τ / 4)) := by rw [norm_pow]; rfl
  rw [gwKedgeEpsIntegrand_vT _ _ hτ, norm_mul, norm_mul, norm_mul, norm_mul, hmt_n,
    show Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ) =
      (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one,
    show Complex.I * ((c * (4 * π / 3 * (xT τ - x') * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ) =
      ((c * (4 * π / 3 * (xT τ - x') * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (div_nonneg hAxT_nn (lt_of_lt_of_le hq0_pos hqx').le) (Real.sqrt_nonneg _)),
    Complex.norm_real, Real.norm_of_nonneg (vD_pos τ).le]
  have hfac : nullAmp prob (xT τ) / nullAmp prob x' * √(edgeF' (vT τ)) * vD τ ≤ 1 / q₀ := by
    calc _ ≤ (1 / q₀) * 1 * 1 := mul_le_mul
          (mul_le_mul (div_le_div₀ zero_le_one hAxT_le1 hq0_pos hqx')
            (Real.sqrt_le_one.mpr hF'_le1) (Real.sqrt_nonneg _) (by positivity))
          (vD_le_one τ) (vD_pos τ).le (by positivity)
      _ = 1 / q₀ := by ring
  nlinarith [show 0 ≤ lowerWeps ε (Real.tanh (π * τ / 4)) from sq_nonneg _]

/-- Integrability and `v = vT τ` change of variables for `gwKedge1Eps`. -/
lemma gwKedge1Eps_integrable_and_tau_eq (prob : FixedWeightProblem) (c : ℝ)
    {ε x' : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) (hx' : xiStar / 2 ≤ x') :
    IntegrableOn (fun v : ℝ => gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v *
      ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹) (Ioi 0) ∧
    (∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v *
        ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹ =
      ∫ τ in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) *
        ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ * (vD τ : ℂ)) := by
  have hA := jetAmplitude_nullAmp prob
  obtain ⟨hq0_pos, _⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
  obtain ⟨hW_int, _⟩ := lowerWeps_tanh_Ioi_bound hε
  let H : ℝ → ℂ := fun v =>
    gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v * ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹
  have hinv_c : ContinuousOn (fun v : ℝ => ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹) (Ici 0) :=
    (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn.inv₀
      fun v _ h => by have := congrArg Complex.re h; simp at this
  have hH_cont : ContinuousOn H (Ici 0) :=
    (continuousOn_gwKedgeEpsIntegrand prob.w hA c hε.1 x').mul hinv_c
  have hτ_bd : ∀ τ : ℝ, 0 ≤ τ →
      ‖H (vT τ) * (vD τ : ℂ)‖ ≤ (1 / q₀) * lowerWeps ε (Real.tanh (π * τ / 4)) := fun τ hτ => by
    dsimp [H]
    rw [mul_assoc (gwKedgeEpsIntegrand _ _ _ _ _ _), mul_comm _ (vD τ : ℂ), ← mul_assoc, norm_mul]
    calc ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)‖ *
          ‖((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹‖
        ≤ (1 / q₀) * lowerWeps ε (Real.tanh (π * τ / 4)) * 1 :=
          mul_le_mul (gwKedgeEpsIntegrand_vT_norm_le prob hx' hτ)
            (norm_inv_one_sub_two_I_mul_le' _) (norm_nonneg _)
            (mul_nonneg (by positivity) (sq_nonneg _))
      _ = _ := mul_one _
  have hτ_int : IntegrableOn (fun τ : ℝ => H (vT τ) * (vD τ : ℂ)) (Ioi 0) :=
    (hW_int.const_mul (1 / q₀)).mono'
      (((hH_cont.comp continuous_vT.continuousOn fun τ hτ => vT_nonneg (mem_Ici.mp hτ)).mul
        (Complex.continuous_ofReal.comp continuous_vD).continuousOn).mono
        Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => hτ_bd τ (mem_Ioi.mp hτ).le)
  have hcov_R : ∀ R : ℝ, 0 ≤ R →
      ∫ v in (0 : ℝ)..(vT R), H v = ∫ τ in (0 : ℝ)..R, H (vT τ) * (vD τ : ℂ) := fun R hR => by
    have hd : ∀ τ ∈ uIcc (0 : ℝ) R, HasDerivAt vT (vD τ) τ := fun τ _ => hasDerivAt_vT τ
    have himg : vT '' uIcc (0 : ℝ) R ⊆ Ici 0 := by rintro _ ⟨τ, hτ, rfl⟩; exact vT_nonneg (uIcc_of_le hR ▸ hτ).1
    have hcomp := intervalIntegral.integral_deriv_smul_comp' hd continuous_vD.continuousOn (hH_cont.mono himg)
    rw [vT_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    dsimp only [Function.comp_apply]
    simp only [Complex.real_smul]; ring
  have hH_int : IntegrableOn H (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := fun R => vT (max 0 R))
      ((1 / q₀) * ∫ τ in Ioi (0 : ℝ), lowerWeps ε (Real.tanh (π * τ / 4))) 0
      (fun R => ((hH_cont.mono (by
        intro v hv; rw [uIcc_of_le (vT_nonneg (le_max_left 0 R))] at hv; exact hv.1)).intervalIntegrable).1)
      (tendsto_vT_atTop.comp (tendsto_atTop_mono (fun R => le_max_right 0 R) tendsto_id)) ?_
    refine eventually_atTop.mpr ⟨0, fun R hR => ?_⟩
    rw [max_eq_right hR]
    have hcov_n : ∫ v in (0 : ℝ)..(vT R), ‖H v‖ = ∫ τ in (0 : ℝ)..R, ‖H (vT τ) * (vD τ : ℂ)‖ := by
      have hd : ∀ τ ∈ uIcc (0 : ℝ) R, HasDerivAt vT (vD τ) τ := fun τ _ => hasDerivAt_vT τ
      have himg : vT '' uIcc (0 : ℝ) R ⊆ Ici 0 := by rintro _ ⟨τ, hτ, rfl⟩; exact vT_nonneg (uIcc_of_le hR ▸ hτ).1
      have hcomp := intervalIntegral.integral_comp_mul_deriv' hd continuous_vD.continuousOn (hH_cont.norm.mono himg)
      rw [vT_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      dsimp only [Function.comp_apply]
      rw [norm_mul (H (vT τ)), Complex.norm_real, Real.norm_of_nonneg (vD_pos τ).le]
    rw [hcov_n, intervalIntegral.integral_of_le hR]
    calc ∫ τ in Ioc (0 : ℝ) R, ‖H (vT τ) * (vD τ : ℂ)‖
        ≤ ∫ τ in Ioc (0 : ℝ) R, (1 / q₀) * lowerWeps ε (Real.tanh (π * τ / 4)) :=
          setIntegral_mono_on (IntegrableOn.mono_set hτ_int.norm Ioc_subset_Ioi_self)
            (IntegrableOn.mono_set (hW_int.const_mul (1 / q₀)) Ioc_subset_Ioi_self) measurableSet_Ioc
            fun τ hτ => hτ_bd τ hτ.1.le
      _ ≤ ∫ τ in Ioi (0 : ℝ), (1 / q₀) * lowerWeps ε (Real.tanh (π * τ / 4)) :=
          setIntegral_mono_set (hW_int.const_mul (1 / q₀))
            (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ => mul_nonneg (by positivity) (sq_nonneg _))
            Ioc_subset_Ioi_self.eventuallySubset
      _ = (1 / q₀) * ∫ τ in Ioi (0 : ℝ), lowerWeps ε (Real.tanh (π * τ / 4)) :=
          MeasureTheory.integral_const_mul _ _
  refine ⟨hH_int, ?_⟩
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hH_int tendsto_vT_atTop
  have h2 := intervalIntegral_tendsto_integral_Ioi 0 hτ_int tendsto_id
  exact tendsto_nhds_unique h1 (h2.congr' (eventually_atTop.mpr ⟨0, fun R hR => (hcov_R R hR).symm⟩))

/-- Continuity of `gwKedge1Eps prob.w (nullAmp prob) c ε` on `Ici (xiStar / 2)`. -/
lemma continuousOn_gwKedge1Eps (prob : FixedWeightProblem) {c ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    ContinuousOn (fun x' : ℝ => gwKedge1Eps prob.w (nullAmp prob) c ε x') (Ici (xiStar / 2)) := by
  have hA := jetAmplitude_nullAmp prob
  obtain ⟨hq0_pos, _⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
  obtain ⟨hW_int, _⟩ := lowerWeps_tanh_Ioi_bound hε
  let F : ℝ → ℝ → ℂ := fun x' τ =>
    gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) *
      ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ * (vD τ : ℂ)
  have hF_meas : ∀ x' ∈ Ici (xiStar / 2),
      AEStronglyMeasurable (F x') (volume.restrict (Ioi (0 : ℝ))) := fun x' _ => by
    have hinv_c : ContinuousOn (fun τ : ℝ => ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹) (Ici 0) :=
      (continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_vT))).continuousOn.inv₀
        fun τ _ h => by have := congrArg Complex.re h; simp at this
    exact ((((continuousOn_gwKedgeEpsIntegrand prob.w hA c hε.1 x').comp continuous_vT.continuousOn
        fun τ hτ => vT_nonneg (mem_Ici.mp hτ)).mul hinv_c).mul
        (Complex.continuous_ofReal.comp continuous_vD).continuousOn).mono
        Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi
  have hF_bd : ∀ x' ∈ Ici (xiStar / 2), ∀ᵐ τ ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖F x' τ‖ ≤ (1 / q₀) * lowerWeps ε (Real.tanh (π * τ / 4)) := fun x' hx' => by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    dsimp [F]
    rw [mul_assoc (gwKedgeEpsIntegrand _ _ _ _ _ _), mul_comm _ (vD τ : ℂ), ← mul_assoc, norm_mul]
    exact (mul_le_mul (gwKedgeEpsIntegrand_vT_norm_le prob (mem_Ici.mp hx') (mem_Ioi.mp hτ).le)
      (norm_inv_one_sub_two_I_mul_le' _) (norm_nonneg _)
      (mul_nonneg (by positivity) (sq_nonneg _))).trans_eq (mul_one _)
  have hq_cont : ContinuousOn (nullAmp prob) (Ici (xiStar / 2)) := by
    have : nullAmp prob = fun x => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) :=
      funext (nullAmp_eq_prod prob)
    rw [this]; fun_prop
  have hF_cont_x : ∀ x' ∈ Ici (xiStar / 2), ∀ᵐ τ ∂(volume.restrict (Ioi (0 : ℝ))),
      ContinuousWithinAt (fun y => F y τ) (Ici (xiStar / 2)) x' := fun x' hx' => by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : 0 ≤ τ := (mem_Ioi.mp hτ).le
    have hEq : (fun y : ℝ => F y τ) = fun y : ℝ =>
        lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2 *
          Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
            (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ)) *
          ((nullAmp prob (xT τ) / nullAmp prob y * √(edgeF' (vT τ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((c * (4 * π / 3 * (xT τ - y) * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ)) *
          ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ * (vD τ : ℂ) := by
      ext y; dsimp [F]; rw [gwKedgeEpsIntegrand_vT _ _ hτ0]
    rw [hEq]
    obtain ⟨_, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
    have hne : nullAmp prob x' ≠ 0 := (lt_of_lt_of_le hq0_pos (hq_bds (mem_Ici.mp hx')).1).ne'
    have h1 : ContinuousWithinAt (fun y : ℝ => nullAmp prob (xT τ) / nullAmp prob y * √(edgeF' (vT τ)))
        (Ici (xiStar / 2)) x' :=
      (continuousWithinAt_const.div (hq_cont x' hx') hne).mul continuousWithinAt_const
    have h2 : ContinuousWithinAt (fun y : ℝ =>
        Complex.exp (Complex.I * ((c * (4 * π / 3 * (xT τ - y) * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ)))
        (Ici (xiStar / 2)) x' := (by fun_prop : Continuous _).continuousWithinAt
    exact ((((continuousWithinAt_const.mul (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt h1)).mul h2).mul
      continuousWithinAt_const).mul continuousWithinAt_const)
  have hint_c : ContinuousOn (fun x' => ∫ τ in Ioi (0 : ℝ), F x' τ) (Ici (xiStar / 2)) := by
    intro x' hx'
    exact continuousWithinAt_of_dominated
      (Filter.eventually_of_mem self_mem_nhdsWithin hF_meas)
      (Filter.eventually_of_mem self_mem_nhdsWithin hF_bd)
      (hW_int.const_mul (1 / q₀)) (hF_cont_x x' hx')
  have hrew : Set.EqOn (fun x' : ℝ => gwKedge1Eps prob.w (nullAmp prob) c ε x')
      (fun x' : ℝ => -(√(2 * c / 3)) * (Complex.exp (Complex.I * (π : ℂ) / 4) *
        ∫ τ in Ioi (0 : ℝ), F x' τ).re) (Ici (xiStar / 2)) := fun x' hx' => by
    dsimp only [gwKedge1Eps, F]
    rw [(gwKedge1Eps_integrable_and_tau_eq prob c hε (mem_Ici.mp hx')).2]
  exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
    (continuousOn_const.mul hint_c))).congr hrew

/-- Uniform pointwise bound on `gwKedgeEps` and `gwKedge1Eps` on `[ξ_*/2, ∞)` for `ε ∈ (0, 1/2)`. -/
lemma gwKedgeEps_unif_bound (prob : FixedWeightProblem) {c ε x' : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) (hx' : xiStar / 2 ≤ x') :
    let q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
    |gwKedgeEps prob.w (nullAmp prob) c ε x'| ≤ √(2 * c / 3) * ((7 / q₀) * Real.log (2 / ε)) ∧
    |gwKedge1Eps prob.w (nullAmp prob) c ε x'| ≤ √(2 * c / 3) * ((7 / q₀) * Real.log (2 / ε)) := by
  intro q₀
  have hA := jetAmplitude_nullAmp prob
  obtain ⟨hq0_pos, _⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  obtain ⟨hW_int, hW_le⟩ := lowerWeps_tanh_Ioi_bound hε
  have hk_bd : ∀ (H : ℝ → ℂ),
      (∀ τ : ℝ, 0 ≤ τ → ‖H τ‖ ≤ (1 / q₀) * lowerWeps ε (Real.tanh (π * τ / 4))) →
      ContinuousOn H (Ici 0) →
      ‖∫ τ in Ioi (0 : ℝ), H τ‖ ≤ (7 / q₀) * Real.log (2 / ε) := fun H hbd hHc => by
    have hHint : IntegrableOn H (Ioi 0) :=
      (hW_int.const_mul (1 / q₀)).mono'
        ((hHc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => hbd τ (mem_Ioi.mp hτ).le)
    calc ‖∫ τ in Ioi (0 : ℝ), H τ‖ ≤ ∫ τ in Ioi (0 : ℝ), ‖H τ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ τ in Ioi (0 : ℝ), (1 / q₀) * lowerWeps ε (Real.tanh (π * τ / 4)) :=
          integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ => norm_nonneg _)
            (hW_int.const_mul (1 / q₀))
            (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => hbd τ (mem_Ioi.mp hτ).le)
      _ = (1 / q₀) * ∫ τ in Ioi (0 : ℝ), lowerWeps ε (Real.tanh (π * τ / 4)) :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (1 / q₀) * (7 * Real.log (2 / ε)) := by gcongr
      _ = (7 / q₀) * Real.log (2 / ε) := by ring
  refine ⟨?_, ?_⟩
  · unfold gwKedgeEps
    rw [(gwKedgeEps_integrable_and_tau_eq prob c hε hx').2, abs_mul, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hre : |(Complex.exp (Complex.I * (π : ℂ) / 4) *
          ∫ τ in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)).re| ≤
        (7 / q₀) * Real.log (2 / ε) := by
      calc _ ≤ ‖Complex.exp (Complex.I * (π : ℂ) / 4) *
            ∫ τ in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)‖ :=
          Complex.abs_re_le_norm _
        _ = ‖∫ τ in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)‖ := by
            rw [norm_mul, show Complex.I * (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
        _ ≤ (7 / q₀) * Real.log (2 / ε) := hk_bd _ (fun τ hτ => gwKedgeEpsIntegrand_vT_norm_le prob hx' hτ)
            (((continuousOn_gwKedgeEpsIntegrand prob.w hA c hε.1 x').comp continuous_vT.continuousOn
              fun τ hτ => vT_nonneg (mem_Ici.mp hτ)).mul
              (Complex.continuous_ofReal.comp continuous_vD).continuousOn)
    exact mul_le_mul_of_nonneg_left hre (Real.sqrt_nonneg _)
  · unfold gwKedge1Eps
    rw [(gwKedge1Eps_integrable_and_tau_eq prob c hε hx').2, abs_mul, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hinv_c : ContinuousOn (fun τ : ℝ => ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹) (Ici 0) :=
      (continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_vT))).continuousOn.inv₀
        fun τ _ h => by have := congrArg Complex.re h; simp at this
    have hre : |(Complex.exp (Complex.I * (π : ℂ) / 4) *
          ∫ τ in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) *
            ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ * (vD τ : ℂ)).re| ≤
        (7 / q₀) * Real.log (2 / ε) := by
      calc _ ≤ ‖Complex.exp (Complex.I * (π : ℂ) / 4) *
            ∫ τ in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) *
              ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ * (vD τ : ℂ)‖ := Complex.abs_re_le_norm _
        _ = ‖∫ τ in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) *
              ((1 : ℂ) - 2 * Complex.I * (vT τ : ℂ))⁻¹ * (vD τ : ℂ)‖ := by
            rw [norm_mul, show Complex.I * (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
        _ ≤ (7 / q₀) * Real.log (2 / ε) := hk_bd _
            (fun τ hτ => by
              rw [mul_assoc (gwKedgeEpsIntegrand _ _ _ _ _ _), mul_comm _ (vD τ : ℂ), ← mul_assoc, norm_mul]
              exact (mul_le_mul (gwKedgeEpsIntegrand_vT_norm_le prob hx' hτ)
                (norm_inv_one_sub_two_I_mul_le' _) (norm_nonneg _)
                (mul_nonneg (by positivity) (sq_nonneg _))).trans_eq (mul_one _))
            ((((continuousOn_gwKedgeEpsIntegrand prob.w hA c hε.1 x').comp continuous_vT.continuousOn
              fun τ hτ => vT_nonneg (mem_Ici.mp hτ)).mul hinv_c).mul
              (Complex.continuous_ofReal.comp continuous_vD).continuousOn)
    exact mul_le_mul_of_nonneg_left hre (Real.sqrt_nonneg _)

/-! ### 5. Exact Virasoro specialisation bridges -/

/-- Exact pointwise identity `GoutWA 1 (nullAmp virasoroProblem) = OuterStrip.Gout` on all of `ℂ`. -/
lemma goutWA_virasoroProblem_eq : GoutWA 1 (nullAmp virasoroProblem) = Gout := by
  ext z
  have ha : aWA 1 (nullAmp virasoroProblem) = aAmp := by
    funext τ
    unfold aWA aRel lamT
    rw [nullAmp_virasoroProblem, nullAmp_virasoroProblem]
    have h1 : 0 < 1 - Real.exp (-4 * π * xT τ) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, xT_pos τ]))
    have h2 : 0 < 1 - Real.exp (-4 * π * xiStar) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, xiStar_pos]))
    have hneg1 : -(4 * π * xT τ) = -4 * π * xT τ := by ring
    have hneg2 : -(4 * π * xiStar) = -4 * π * xiStar := by ring
    rw [hneg1, hneg2, ← div_pow, Real.log_pow]
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, add_zero, Nat.cast_ofNat]
    ring
  unfold GoutWA Gout
  rw [ha]
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_add]
  norm_num

lemma gwKedgeEpsIntegrand_virasoroProblem {c' ε x' v : ℝ} (hv : 0 < v) :
    gwKedgeEpsIntegrand 1 (nullAmp virasoroProblem) c' ε x' v =
      kedgeEpsIntegrand c' ε x' v := by
  unfold gwKedgeEpsIntegrand kedgeEpsIntegrand
  rw [goutWA_virasoroProblem_eq, nullAmp_virasoroProblem, nullAmp_virasoroProblem]
  have hx : xiStar < edgeF v := by
    rw [← edgeF_zero]; exact edgeF_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv.le) hv
  have hy_mem : lowerY (edgeF v) ∈ Ioo (0 : ℝ) 1 := yOfX_mem hx
  have hW_pos : 0 < Wslit (lowerY (edgeF v)) := Wslit_pos' hy_mem
  have hG_polar := gout_polar hy_mem
  have hnorm : ‖Gout (Complex.I * (lowerY (edgeF v) : ℂ))‖ = Wslit (lowerY (edgeF v)) := by
    rw [hG_polar, norm_mul, Complex.norm_real, Real.norm_of_nonneg hW_pos.le,
      show Complex.I * (thetaOut (lowerY (edgeF v)) : ℂ) =
        (thetaOut (lowerY (edgeF v)) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have harg : Complex.exp (Complex.I * (Complex.arg (Gout (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ)) =
      Complex.exp (Complex.I * (thetaOut (lowerY (edgeF v)) : ℂ)) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (Gout (Complex.I * (lowerY (edgeF v) : ℂ)))
    rw [hnorm] at h1
    nth_rewrite 2 [hG_polar] at h1
    have h1' : ((Wslit (lowerY (edgeF v)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Complex.arg (Gout (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ)) =
        ((Wslit (lowerY (edgeF v)) : ℝ) : ℂ) * Complex.exp (Complex.I * (thetaOut (lowerY (edgeF v)) : ℂ)) := by
      rwa [mul_comm Complex.I (Complex.arg (Gout (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ)]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hW_pos.ne') h1'
  rw [harg, show -(4 * π * edgeF v) = -4 * π * edgeF v by ring,
    show -(4 * π * x') = -4 * π * x' by ring]

lemma gwKedgeEps_virasoroProblem (c' ε x' : ℝ) :
    gwKedgeEps 1 (nullAmp virasoroProblem) c' ε x' = virasoroKedgeEps c' ε x' := by
  unfold gwKedgeEps virasoroKedgeEps
  congr 3
  exact setIntegral_congr_fun measurableSet_Ioi fun v hv => gwKedgeEpsIntegrand_virasoroProblem hv

lemma gwKedge1Eps_virasoroProblem (c' ε x' : ℝ) :
    gwKedge1Eps 1 (nullAmp virasoroProblem) c' ε x' = virasoroKedge1Eps c' ε x' := by
  unfold gwKedge1Eps virasoroKedge1Eps
  congr 3
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  rw [gwKedgeEpsIntegrand_virasoroProblem hv]

end

end FormalResearch.ModularBootstrap.FiveTerm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.besselIC_two_term_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.besselIC_two_term_sharp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.generalWeight_cardyV_three_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.generalWeight_cardyV_three_term

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.generalWeight_edge_hankel_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.generalWeight_edge_hankel_two

