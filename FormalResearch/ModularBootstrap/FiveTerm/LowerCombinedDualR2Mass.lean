module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2Win
public import FormalResearch.ModularBootstrap.FiveTerm.LowerBoasBandBridge
public import FormalResearch.ModularBootstrap.FiveTerm.LowerKedgeOuter
public import FormalResearch.ModularBootstrap.GeneralWeight.KedgeOuter

/-!
# Outer Edge-Kernel Bound and Dual Outer Estimate (`LowerCombinedDualR2Mass`)

Generalises the outer-band `K_{edge,1}` uniform bound, the polynomial bound on `fixedWeightDualW`,
and the outer dual estimate (`cts:Kedge-outer`, `cts:dual-id`, `ctu:five` lower half, `ctu:main`
Step 0) to arbitrary `prob : FixedWeightProblem`, while preserving every Virasoro declaration
with its original name and statement:

* `gwKedgeAmp0Aux`, `generalWeight_kedge1_outer_of_delta`, `generalWeight_kedge_outer_both_of_delta`:
  uniform `O_{prob, δ}(1)` bound on `gwKedge1Eps prob.w (nullAmp prob) c ε x'` for `x' ≥ ξ_* + δ`,
  proved via the stationary-phase / integration-by-parts kernel `virasoro_kedge_outer_kernel_asymp`
  with the smooth bounded factor `(1 - 2 i v)⁻¹`;
* `fixedWeightDualW_virasoroProblem`, `continuousOn_fixedWeightDualW`, `fixedWeightDualW_bdd`:
  exact Virasoro identification, continuity on `[c (ξ_*/2)² / 3, ∞)`, and uniform `O_{prob}(c³)`
  bound on `fixedWeightDualW prob c t`;
* `fixedWeight_dual_outer_est`: `O_{prob, δ}(c⁻¹)` bound on
  `∫_{Ioi t₁} m(t) (fixedWeightDualW prob c t - lowerSc (GoutWA prob.w (nullAmp prob)) c (x(t)))`;
* `virasoroUT_continuousOn_band`, `virasoroDualW_bdd`, `dual_outer_est`, `xt_sub_xi_le`:
  original Virasoro declarations preserved verbatim.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology intervalIntegral
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.FixedWeightBand
open FormalResearch.ModularBootstrap.GeneralWeight
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Contour
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.SignUncertainty.CtOsc

noncomputable section

/-! ### 1. Outer uniform bound for `gwKedge1Eps` (`cts:Kedge-outer`, `ctu:main` Step 0) -/

/-- Auxiliary unnormalized amplitude of `gwKedge1Eps`: `gwKedgeAmp0 prob ε v * (1 - 2 i v)⁻¹`. -/
def gwKedgeAmp0Aux (prob : FixedWeightProblem) (ε v : ℝ) : ℂ :=
  gwKedgeAmp0 prob ε v * ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹

private lemma expThetaOutWA_D2_global' (prob : FixedWeightProblem) :
    ∃ K_th : ℝ, 0 < K_th ∧ ∃ E1 E2 : ℝ → ℂ,
      D2 (Ioi (0 : ℝ))
        (fun v => Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
          (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ))) E1 E2 K_th := by
  obtain ⟨C, hC_pos, Θ1, Θ2, hd1, hd2, hc_Θ2, hb⟩ := continuous_thetaOutWA_data prob
  obtain ⟨hd_tau, hd_τ1, hc_τ2, hτ_bd⟩ := tauOfV_derivs
  let τ1 : ℝ → ℝ := fun v => 2 * Real.cosh (π * v) / √(1 + Real.cosh (π * v) ^ 2)
  let τ2 : ℝ → ℝ := fun v => 2 * π * Real.sinh (π * v) / (1 + Real.cosh (π * v) ^ 2) ^ (3 / 2 : ℝ)
  let θ1 : ℝ → ℝ := fun v => Θ1 (tauOfV v) * τ1 v
  let θ2 : ℝ → ℝ := fun v => Θ2 (tauOfV v) * τ1 v ^ 2 + Θ1 (tauOfV v) * τ2 v
  let E : ℝ → ℂ := fun v => Complex.exp (Complex.I * (thetaOutWAT prob (tauOfV v) : ℂ))
  let E1 : ℝ → ℂ := fun v => Complex.I * (θ1 v : ℂ) * E v
  let E2 : ℝ → ℂ := fun v => (Complex.I * (θ2 v : ℂ) - ((θ1 v ^ 2 : ℝ) : ℂ)) * E v
  have hd_th : ∀ v, HasDerivAt (fun t => thetaOutWAT prob (tauOfV t)) (θ1 v) v := fun v =>
    (hd1 (tauOfV v)).comp v (hd_tau v)
  have hd_th1 : ∀ v, HasDerivAt θ1 (θ2 v) v := fun v =>
    (((hd2 (tauOfV v)).comp v (hd_tau v)).mul (hd_τ1 v)).congr_deriv (by dsimp [θ2]; ring)
  have hc_tau : Continuous tauOfV := continuous_iff_continuousAt.mpr fun v => (hd_tau v).continuousAt
  have hc_τ1 : Continuous τ1 := continuous_iff_continuousAt.mpr fun v => (hd_τ1 v).continuousAt
  have hc_Θ1 : Continuous Θ1 := continuous_iff_continuousAt.mpr fun τ => (hd2 τ).continuousAt
  have hc_thT : Continuous (thetaOutWAT prob) := continuous_iff_continuousAt.mpr fun τ => (hd1 τ).continuousAt
  have hc_E : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (hc_thT.comp hc_tau)))
  have hc_θ1 : Continuous θ1 := (hc_Θ1.comp hc_tau).mul hc_τ1
  have hc_θ2 : Continuous θ2 := ((hc_Θ2.comp hc_tau).mul (hc_τ1.pow 2)).add ((hc_Θ1.comp hc_tau).mul hc_τ2)
  have hc_E2 : Continuous E2 := ((continuous_const.mul (Complex.continuous_ofReal.comp hc_θ2)).sub
    (Complex.continuous_ofReal.comp (hc_θ1.pow 2))).mul hc_E
  have hEn : ∀ v, ‖E v‖ = 1 := fun v => by dsimp [E]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hd_E1 : ∀ v, HasDerivAt E (E1 v) v := fun v =>
    (((hd_th v).ofReal_comp.const_mul Complex.I).cexp).congr_deriv (by dsimp [E1, E]; ring)
  have hd_E2 : ∀ v, HasDerivAt E1 (E2 v) v := fun v => by
    have h1 := ((hd_th1 v).ofReal_comp.const_mul Complex.I).mul (hd_E1 v)
    refine h1.congr_deriv ?_
    dsimp [E2, E1, E]; push_cast
    linear_combination ((θ1 v : ℂ) ^ 2 * Complex.exp (Complex.I * (thetaOutWAT prob (tauOfV v) : ℂ))) * Complex.I_sq
  have hcongr : ∀ v ∈ Ioi (0 : ℝ),
      Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
        (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ)) = E v := fun v hv => by
    have hv_pos : 0 < v := mem_Ioi.mp hv
    have hτ_pos : 0 < tauOfV v := by
      unfold tauOfV
      have hsh : 0 < Real.sinh (π * v) / √2 := div_pos (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hv_pos))
        (Real.sqrt_pos.mpr zero_lt_two)
      exact mul_pos (div_pos two_pos Real.pi_pos) (by rw [← Real.arsinh_zero]; exact Real.arsinh_lt_arsinh.mpr hsh)
    rw [← tanh_tauOfV_eq_lowerY_edgeF hv_pos.le]
    exact exp_I_arg_goutWA_eq_thetaOutWAT prob hτ_pos
  have hθ1_bd : ∀ v : ℝ, 0 ≤ v → |θ1 v| ≤ 2 * C := fun v hv => by
    have hτnn : 0 ≤ tauOfV v := tauOfV_nonneg hv
    have hbd := (hb (tauOfV v) hτnn).1
    have h1 : |Θ1 (tauOfV v)| ≤ C := hbd.trans (div_le_self hC_pos.le (by nlinarith))
    dsimp [θ1]; rw [abs_mul]
    exact (mul_le_mul h1 (hτ_bd v hv).1 (abs_nonneg _) hC_pos.le).trans_eq (by ring)
  have hθ2_bd : ∀ v : ℝ, 0 ≤ v → |θ2 v| ≤ (4 + 2 * π) * C := fun v hv => by
    have hτnn : 0 ≤ tauOfV v := tauOfV_nonneg hv
    have hbd := hb (tauOfV v) hτnn
    have h1 : |Θ1 (tauOfV v)| ≤ C := hbd.1.trans (div_le_self hC_pos.le (by nlinarith))
    have h2 : |Θ2 (tauOfV v)| ≤ C := hbd.2.trans (div_le_self hC_pos.le (by nlinarith))
    have hτ := hτ_bd v hv
    dsimp [θ2]
    refine (abs_add_le _ _).trans ?_
    have ha : |Θ2 (tauOfV v) * τ1 v ^ 2| ≤ 4 * C := by
      rw [abs_mul, abs_pow]
      have hsq : |τ1 v| ^ 2 ≤ 4 := by
        calc |τ1 v| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hτ.1 2
          _ = 4 := by norm_num
      exact (mul_le_mul h2 hsq (sq_nonneg _) hC_pos.le).trans_eq (by ring)
    have hb' : |Θ1 (tauOfV v) * τ2 v| ≤ 2 * π * C := by
      rw [abs_mul]
      exact (mul_le_mul h1 hτ.2 (abs_nonneg _) hC_pos.le).trans_eq (by ring)
    linarith
  let K2 : ℝ := (4 + 2 * π) * C + (2 * C) ^ 2
  let K_th : ℝ := max 1 (max (2 * C) K2)
  have hpi := Real.pi_pos
  refine ⟨K_th, by positivity, E1, E2, {
    d1 := fun v hv => (hd_E1 v).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hv) hcongr)
    d2 := fun v _ => hd_E2 v
    c2 := hc_E2.continuousOn
    K0 := by positivity
    b0 := fun v hv => by rw [hcongr v hv, hEn]; exact le_max_left _ _
    b1 := fun v hv => by
      dsimp [E1]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, hEn, mul_one]
      exact (hθ1_bd v (mem_Ioi.mp hv).le).trans ((le_max_left _ _).trans (le_max_right _ _))
    b2 := fun v hv => by
      dsimp [E2]; rw [norm_mul, hEn, mul_one]
      have hsub := norm_sub_le (Complex.I * (θ2 v : ℂ)) ((θ1 v ^ 2 : ℝ) : ℂ)
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hsub
      have hsq : |θ1 v| ^ 2 ≤ (2 * C) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hθ1_bd v (mem_Ioi.mp hv).le) 2
      exact (hsub.trans (add_le_add (hθ2_bd v (mem_Ioi.mp hv).le) hsq)).trans
        ((le_max_right _ _).trans (le_max_right _ _)) }⟩

private lemma oneSubExpMu_D2_global' {μ : ℝ} (hμ : 0 < μ) :
    ∃ K : ℝ, 0 < K ∧ ∃ G1 G2 : ℝ → ℂ,
      D2 (Ici (0 : ℝ)) (fun v => ((1 - Real.exp (-4 * π * μ * edgeF v) : ℝ) : ℂ)) G1 G2 K := by
  let E : ℝ → ℝ := fun v => Real.exp (-4 * π * μ * edgeF v)
  let f : ℝ → ℝ := fun v => 1 - E v
  let f1 : ℝ → ℝ := fun v => 4 * π * μ * edgeF' v * E v
  let f2 : ℝ → ℝ := fun v => 4 * π * μ * (edgeF'' v - 4 * π * μ * edgeF' v ^ 2) * E v
  have hE_d : ∀ v, HasDerivAt E (-4 * π * μ * edgeF' v * E v) v := fun v =>
    (((hasDerivAt_edgeF v).const_mul (-4 * π * μ)).exp).congr_deriv (by dsimp [E]; ring)
  have hf1 : ∀ v, HasDerivAt f (f1 v) v := fun v =>
    ((hasDerivAt_const v (1 : ℝ)).sub (hE_d v)).congr_deriv (by dsimp [f1]; ring)
  have hf2 : ∀ v, HasDerivAt f1 (f2 v) v := fun v =>
    (((hasDerivAt_edgeF' v).const_mul (4 * π * μ)).mul (hE_d v)).congr_deriv (by dsimp [f2]; ring)
  have hc_f2 : Continuous f2 := by
    have hcF : Continuous edgeF := continuous_iff_continuousAt.mpr fun v => (hasDerivAt_edgeF v).continuousAt
    have hcF' : Continuous edgeF' := continuous_iff_continuousAt.mpr fun v => (hasDerivAt_edgeF' v).continuousAt
    have hcF'' : Continuous edgeF'' := continuous_iff_continuousAt.mpr fun v => (hasDerivAt_edgeF'' v).continuousAt
    dsimp [f2, E]; fun_prop
  have hpi := Real.pi_pos
  have hE_le1 : ∀ v : ℝ, 0 ≤ v → E v ≤ 1 := fun v hv =>
    Real.exp_le_one_iff.mpr (by have := (v_lt_edgeF v).le; have := mul_pos hpi hμ; nlinarith)
  let C2 : ℝ := 4 * π * μ * (8 * π + 4 * π * μ)
  let K : ℝ := max 1 (max (4 * π * μ) C2)
  refine ⟨K, by positivity, fun v => (f1 v : ℂ), fun v => (f2 v : ℂ), {
    d1 := fun v _ => (hf1 v).ofReal_comp
    d2 := fun v _ => (hf2 v).ofReal_comp
    c2 := Complex.continuous_ofReal.comp_continuousOn hc_f2.continuousOn
    K0 := by positivity
    b0 := fun v hv => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hbd : |f v| ≤ 1 := by
        dsimp [f]; rw [abs_le]
        exact ⟨by linarith [hE_le1 v hv], by linarith [Real.exp_pos (-4 * π * μ * edgeF v)]⟩
      exact hbd.trans (le_max_left _ _)
    b1 := fun v hv => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      dsimp [f1]; rw [abs_mul, abs_mul, abs_of_pos (by positivity),
        abs_of_nonneg (edgeF'_nonneg hv), abs_of_pos (Real.exp_pos _)]
      have h1 : 4 * π * μ * edgeF' v * E v ≤ 4 * π * μ := by
        calc 4 * π * μ * edgeF' v * E v ≤ 4 * π * μ * 1 * 1 := by
              gcongr
              · exact edgeF'_le_one v
              · exact hE_le1 v hv
          _ = 4 * π * μ := by ring
      exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
    b2 := fun v hv => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      dsimp [f2]; rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
      have hF'' : |edgeF'' v| ≤ 8 * π := by
        have h := edgeF''_bound hv
        rw [abs_of_pos h.1]
        exact h.2.trans (by
          have : Real.exp (-(2 * π * v)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := mem_Ici.mp hv; nlinarith)
          nlinarith)
      have hF'2 : edgeF' v ^ 2 ≤ 1 := by nlinarith [edgeF'_nonneg hv, edgeF'_le_one v]
      have hmid : |edgeF'' v - 4 * π * μ * edgeF' v ^ 2| ≤ 8 * π + 4 * π * μ := by
        refine (abs_sub _ _).trans (add_le_add hF'' ?_)
        rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg (sq_nonneg _)]
        have := mul_pos hpi hμ; nlinarith
      have h1 : 4 * π * μ * |edgeF'' v - 4 * π * μ * edgeF' v ^ 2| * E v ≤ C2 := by
        calc _ ≤ C2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hmid (by positivity))
              (hE_le1 v hv) (Real.exp_pos _).le (by positivity)
          _ = C2 := mul_one _
      exact h1.trans ((le_max_right _ _).trans (le_max_right _ _)) }⟩

private lemma nullAmp_D2_global' (prob : FixedWeightProblem) :
    ∃ K : ℝ, 0 < K ∧ ∃ G1 G2 : ℝ → ℂ,
      D2 (Ici (0 : ℝ)) (fun v => (nullAmp prob (edgeF v) : ℂ)) G1 G2 K := by
  have hrew : (fun v => (nullAmp prob (edgeF v) : ℂ)) =
      fun v => ∏ l : Fin prob.m, ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ) := by
    ext v; rw [nullAmp_eq_prod, Complex.ofReal_prod]
  rw [hrew]
  have hD2 : ∀ (s : Finset (Fin prob.m)), ∃ K : ℝ, 0 < K ∧ ∃ G1 G2 : ℝ → ℂ,
      D2 (Ici (0 : ℝ)) (fun v => ∏ l ∈ s, ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ)) G1 G2 K := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨1, one_pos, fun _ => 0, fun _ => 0, {
        d1 := fun v _ => by simpa using hasDerivAt_const v (1 : ℂ)
        d2 := fun v _ => hasDerivAt_const v (0 : ℂ)
        c2 := continuousOn_const
        K0 := zero_le_one
        b0 := fun _ _ => by simp
        b1 := fun _ _ => by simp
        b2 := fun _ _ => by simp }⟩
    | @insert a s ha ih =>
      obtain ⟨Ka, hKa, Ga1, Ga2, hDa⟩ := oneSubExpMu_D2_global' (prob.hμ a)
      obtain ⟨Ks, hKs, Gs1, Gs2, hDs⟩ := ih
      have hmul := D2_mulC hDa hDs
      have heq : (fun v => ((1 - Real.exp (-4 * π * prob.μ a * edgeF v) : ℝ) : ℂ) *
          ∏ l ∈ s, ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ)) =
          (fun v => ∏ l ∈ insert a s, ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ)) := by
        ext v
        exact (Finset.prod_insert (f := fun l => ((1 - Real.exp (-4 * π * prob.μ l * edgeF v) : ℝ) : ℂ)) ha).symm
      rw [heq] at hmul
      exact ⟨4 * Ka * Ks, by positivity, _, _, hmul⟩
  exact hD2 Finset.univ

/-- **Outer uniform bound for `gwKedge1Eps` (`cts:Kedge-outer`, `ctu:main` Step 0)**:
for every `prob : FixedWeightProblem` and `δ_hi > 0`, `|gwKedge1Eps prob.w (nullAmp prob) c ε x'| ≤ C`
uniformly for `c ≥ c₀`, `ε ∈ (0, 1/2)`, and `x' ≥ ξ_* + δ_hi`. -/
theorem generalWeight_kedge1_outer_of_delta (prob : FixedWeightProblem) {δ_hi : ℝ} (hδ_hi : 0 < δ_hi) :
    ∃ c₀ C : ℝ, 1 ≤ c₀ ∧ 0 ≤ C ∧
      ∀ {c ε x' : ℝ}, c₀ ≤ c → ε ∈ Ioo (0 : ℝ) (1 / 2) → xiStar + δ_hi ≤ x' →
        |gwKedge1Eps prob.w (nullAmp prob) c ε x'| ≤ C := by
  let v_min := vTip (xiStar + δ_hi)
  have hv_min_pos : 0 < v_min := vTip_pos (by linarith [xiStar_pos])
  let v₀ := v_min / 2
  have hv₀_pos : 0 < v₀ := half_pos hv_min_pos
  have hpi := Real.pi_pos
  -- 1. Small-`v` bounds on `(0, v₀]` for `gwKedgeAmp0Aux prob ε`.
  obtain ⟨K_mt, hKmt_pos, hmt_sm⟩ := mtSq_D2_small_v hv₀_pos
  obtain ⟨K_th, hKth_pos, E1, E2, hE_D2⟩ := expThetaOutWA_D2_global' prob
  obtain ⟨K_q, hKq_pos, Q1, Q2, hQ_D2⟩ := nullAmp_D2_global' prob
  obtain ⟨I1, I2, hI_D2⟩ := auxInv_D2_global
  let K_s0 : ℝ := 4 * K_mt * (4 * K_th * K_q)
  let K_s1 : ℝ := 4 * K_s0 * 8
  let cF : ℝ := 2 * π / (1 + Real.cosh (π * v₀) ^ 2) ^ (3 / 2 : ℝ)
  have hcF_pos : 0 < cF := by positivity
  let C0s : ℝ := √(8 * π)
  let C1s : ℝ := 4 * π / √cF
  let C2s : ℝ := 8 * π ^ 2 * v₀ / √cF + 16 * π ^ 2 / cF ^ (3 / 2 : ℝ)
  let M0 : ℝ := K_s1 * C0s
  let M1 : ℝ := K_s1 * C0s * v₀ + K_s1 * C1s
  let M2 : ℝ := K_s1 * C0s * v₀ ^ 2 + 2 * K_s1 * C1s * v₀ + K_s1 * C2s
  have hB_sm : ∀ {ε}, ε ∈ Ioo (0 : ℝ) (1 / 2) → ∃ B1 B2 : ℝ → ℂ,
      (∀ v ∈ Ioc (0 : ℝ) v₀, HasDerivAt (gwKedgeAmp0Aux prob ε) (B1 v) v ∧ HasDerivAt B1 (B2 v) v) ∧
      ContinuousOn B2 (Ioc (0 : ℝ) v₀) ∧
      (∀ v ∈ Ioc (0 : ℝ) v₀,
        ‖gwKedgeAmp0Aux prob ε v‖ ≤ M0 * v ^ (1 / 2 : ℝ) ∧
        ‖B1 v‖ ≤ M1 * v ^ (-(1 / 2 : ℝ)) ∧
        ‖B2 v‖ ≤ M2 * v ^ (-(3 / 2 : ℝ))) := by
    intro ε hε
    obtain ⟨Mt1, Mt2, hMt⟩ := hmt_sm hε
    have hE_sm : D2 (Ioc (0 : ℝ) v₀) _ E1 E2 K_th :=
      { d1 := fun v hv => hE_D2.d1 v hv.1, d2 := fun v hv => hE_D2.d2 v hv.1,
        c2 := hE_D2.c2.mono fun v hv => hv.1, K0 := hE_D2.K0,
        b0 := fun v hv => hE_D2.b0 v hv.1, b1 := fun v hv => hE_D2.b1 v hv.1, b2 := fun v hv => hE_D2.b2 v hv.1 }
    have hQ_sm : D2 (Ioc (0 : ℝ) v₀) _ Q1 Q2 K_q :=
      { d1 := fun v hv => hQ_D2.d1 v hv.1.le, d2 := fun v hv => hQ_D2.d2 v hv.1.le,
        c2 := hQ_D2.c2.mono fun v hv => hv.1.le, K0 := hQ_D2.K0,
        b0 := fun v hv => hQ_D2.b0 v hv.1.le, b1 := fun v hv => hQ_D2.b1 v hv.1.le, b2 := fun v hv => hQ_D2.b2 v hv.1.le }
    have hI_sm : D2 (Ioc (0 : ℝ) v₀) _ I1 I2 8 :=
      { d1 := fun v hv => hI_D2.d1 v hv.1.le, d2 := fun v hv => hI_D2.d2 v hv.1.le,
        c2 := hI_D2.c2.mono fun v hv => hv.1.le, K0 := hI_D2.K0,
        b0 := fun v hv => hI_D2.b0 v hv.1.le, b1 := fun v hv => hI_D2.b1 v hv.1.le, b2 := fun v hv => hI_D2.b2 v hv.1.le }
    have hS := D2_mulC (D2_mulC hMt (D2_mulC hE_sm hQ_sm)) hI_sm
    obtain ⟨B1, B2, hBd, hBc, hBbd⟩ := small_v_mul_sqrtEdgeF' hv₀_pos (by positivity) hS
    have hEq : ∀ v, gwKedgeAmp0Aux prob ε v =
        ((lowerMt ε (Complex.I * (lowerY (edgeF v) : ℂ)) ^ 2 *
          (Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
            (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ)) *
            (nullAmp prob (edgeF v) : ℂ))) *
          ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹) * (√(edgeF' v) : ℂ) := fun v => by
      unfold gwKedgeAmp0Aux gwKedgeAmp0; push_cast; ring
    refine ⟨B1, B2, fun v hv => ⟨(hBd v hv).1.congr_of_eventuallyEq (Eventually.of_forall hEq), (hBd v hv).2⟩,
      hBc, fun v hv => by have := hBbd v hv; rwa [← hEq v] at this⟩
  -- 2. `D2 (Ici v₀)` for `gwKedgeAmp0Aux prob ε` via `kedgeAmp0_D2_of_ge` and the ratio `D2`.
  obtain ⟨_, K_vir1, _, hKvir1_pos, hVir_D2⟩ := kedgeAmp0_D2_of_ge hv₀_pos
  obtain ⟨K_th0, hKth0_pos, E01, E02, hE0_D2⟩ := expThetaOut_D2_global
  obtain ⟨K_e0, hKe0_pos, G01, G02, hG0_D2⟩ := oneSubExp_D2_global
  have hInv_D2 : ∃ K_inv : ℝ, 0 < K_inv ∧ ∃ J1 J2 : ℝ → ℂ,
      D2 (Ici v₀) (fun v => ((((1 - Real.exp (-(4 * π * edgeF v))) ^ 2)⁻¹ : ℝ) : ℂ)) J1 J2 K_inv := by
    let c0 : ℝ := (1 - Real.exp (-(4 * π * xiStar))) ^ 2
    have hc0_pos : 0 < c0 := sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [xiStar_pos])))
    have hg_ge : ∀ v ∈ Ici (0 : ℝ), c0 ≤ ‖(((1 - Real.exp (-(4 * π * edgeF v))) ^ 2 : ℝ) : ℂ)‖ := fun v hv => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : Real.exp (-(4 * π * edgeF v)) ≤ Real.exp (-(4 * π * xiStar)) :=
        Real.exp_le_exp.mpr (by
          have : xiStar ≤ edgeF v := by
            rw [← edgeF_zero]; exact edgeF_strictMonoOn.monotoneOn le_rfl (mem_Ici.mp hv) (mem_Ici.mp hv)
          nlinarith)
      exact pow_le_pow_left₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [xiStar_pos]))).le
        (by linarith) 2
    let g : ℝ → ℂ := fun v => (((1 - Real.exp (-(4 * π * edgeF v))) ^ 2 : ℝ) : ℂ)
    let J1 : ℝ → ℂ := fun v => -(G01 v) / g v ^ 2
    let J2 : ℝ → ℂ := fun v => (-(G02 v) * g v + 2 * G01 v ^ 2) / g v ^ 3
    let K_inv : ℝ := max (1 / c0) (max (K_e0 / c0 ^ 2) ((K_e0 * K_e0 + 2 * K_e0 ^ 2) / c0 ^ 3))
    refine ⟨K_inv, by positivity, J1, J2, {
      d1 := fun v hv => by
        have hv0 : v ∈ Ici (0 : ℝ) := hv₀_pos.le.trans hv
        have hg_ne : g v ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hc0_pos (hg_ge v hv0)).ne'
        exact ((hG0_D2.d1 v hv0).inv hg_ne).congr_of_eventuallyEq (Eventually.of_forall fun t => by simp)
      d2 := fun v hv => by
        have hv0 : v ∈ Ici (0 : ℝ) := hv₀_pos.le.trans hv
        have hg_ne : g v ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hc0_pos (hg_ge v hv0)).ne'
        have h := ((hG0_D2.d2 v hv0).neg).div ((hG0_D2.d1 v hv0).pow 2) (pow_ne_zero 2 hg_ne)
        refine h.congr_deriv ?_; dsimp [J2, g]; field_simp [hg_ne]; ring
      c2 := by
        have hc_g : ContinuousOn g (Ici v₀) := hG0_D2.cont0.mono (Ici_subset_Ici.mpr hv₀_pos.le)
        have hc_g1 : ContinuousOn G01 (Ici v₀) := hG0_D2.cont1.mono (Ici_subset_Ici.mpr hv₀_pos.le)
        have hc_g2 : ContinuousOn G02 (Ici v₀) := hG0_D2.c2.mono (Ici_subset_Ici.mpr hv₀_pos.le)
        exact ((hc_g2.neg.mul hc_g).add (continuousOn_const.mul (hc_g1.pow 2))).div (hc_g.pow 3) fun v hv =>
          pow_ne_zero 3 (norm_ne_zero_iff.mp (lt_of_lt_of_le hc0_pos (hg_ge v (hv₀_pos.le.trans hv))).ne')
      K0 := by positivity
      b0 := fun v hv => by
        have hv0 : v ∈ Ici (0 : ℝ) := hv₀_pos.le.trans hv
        rw [Complex.ofReal_inv, norm_inv]
        exact (inv_anti₀ hc0_pos (hg_ge v hv0)).trans ((one_div c0).symm ▸ le_max_left _ _)
      b1 := fun v hv => by
        have hv0 : v ∈ Ici (0 : ℝ) := hv₀_pos.le.trans hv
        dsimp [J1]; rw [norm_div, norm_neg, norm_pow]
        have h1 : ‖G01 v‖ / ‖g v‖ ^ 2 ≤ K_e0 / c0 ^ 2 :=
          div_le_div₀ hKe0_pos.le (hG0_D2.b1 v hv0) (pow_pos hc0_pos 2)
            (pow_le_pow_left₀ hc0_pos.le (hg_ge v hv0) 2)
        exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      b2 := fun v hv => by
        have hv0 : v ∈ Ici (0 : ℝ) := hv₀_pos.le.trans hv
        dsimp [J2]; rw [norm_div, norm_pow]
        have hnum : ‖-(G02 v) * g v + 2 * G01 v ^ 2‖ ≤ K_e0 * K_e0 + 2 * K_e0 ^ 2 := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_neg]
            exact mul_le_mul (hG0_D2.b2 v hv0) (hG0_D2.b0 v hv0) (norm_nonneg _) hKe0_pos.le
          · rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG0_D2.b1 v hv0) 2) zero_le_two
        have h1 : ‖-(G02 v) * g v + 2 * G01 v ^ 2‖ / ‖g v‖ ^ 3 ≤ (K_e0 * K_e0 + 2 * K_e0 ^ 2) / c0 ^ 3 :=
          div_le_div₀ (by positivity) hnum (pow_pos hc0_pos 3) (pow_le_pow_left₀ hc0_pos.le (hg_ge v hv0) 3)
        exact h1.trans ((le_max_right _ _).trans (le_max_right _ _)) }⟩
  obtain ⟨K_inv, hKinv_pos, J1, J2, hJ_D2⟩ := hInv_D2
  have hE0conj_D2 : D2 (Ici v₀)
      (fun v => Complex.exp (-(Complex.I * (thetaOut (lowerY (edgeF v)) : ℂ))))
      (fun v => starRingEnd ℂ (E01 v)) (fun v => starRingEnd ℂ (E02 v)) K_th0 := {
    d1 := fun v hv => by
      have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt v (hE0_D2.d1 v (hv₀_pos.trans_le hv))
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [Function.comp_apply, Complex.conjCLE_apply, ← Complex.exp_conj, map_mul,
        Complex.conj_I, Complex.conj_ofReal]; ring_nf
    d2 := fun v hv => Complex.conjCLE.hasFDerivAt.comp_hasDerivAt v (hE0_D2.d2 v (hv₀_pos.trans_le hv))
    c2 := Complex.continuous_conj.comp_continuousOn (hE0_D2.c2.mono fun v hv => hv₀_pos.trans_le hv)
    K0 := hE0_D2.K0
    b0 := fun v hv => by
      have : Complex.exp (-(Complex.I * (thetaOut (lowerY (edgeF v)) : ℂ))) =
          starRingEnd ℂ (Complex.exp (Complex.I * (thetaOut (lowerY (edgeF v)) : ℂ))) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf
      rw [this, Complex.norm_conj]; exact hE0_D2.b0 v (hv₀_pos.trans_le hv)
    b1 := fun v hv => by rw [Complex.norm_conj]; exact hE0_D2.b1 v (hv₀_pos.trans_le hv)
    b2 := fun v hv => by rw [Complex.norm_conj]; exact hE0_D2.b2 v (hv₀_pos.trans_le hv) }
  have hE_lg : D2 (Ici v₀) _ E1 E2 K_th :=
    { d1 := fun v hv => hE_D2.d1 v (hv₀_pos.trans_le hv), d2 := fun v hv => hE_D2.d2 v (hv₀_pos.trans_le hv),
      c2 := hE_D2.c2.mono fun v hv => hv₀_pos.trans_le hv, K0 := hE_D2.K0,
      b0 := fun v hv => hE_D2.b0 v (hv₀_pos.trans_le hv), b1 := fun v hv => hE_D2.b1 v (hv₀_pos.trans_le hv),
      b2 := fun v hv => hE_D2.b2 v (hv₀_pos.trans_le hv) }
  have hQ_lg : D2 (Ici v₀) _ Q1 Q2 K_q :=
    { d1 := fun v hv => hQ_D2.d1 v (hv₀_pos.le.trans hv), d2 := fun v hv => hQ_D2.d2 v (hv₀_pos.le.trans hv),
      c2 := hQ_D2.c2.mono fun v hv => hv₀_pos.le.trans hv, K0 := hQ_D2.K0,
      b0 := fun v hv => hQ_D2.b0 v (hv₀_pos.le.trans hv), b1 := fun v hv => hQ_D2.b1 v (hv₀_pos.le.trans hv),
      b2 := fun v hv => hQ_D2.b2 v (hv₀_pos.le.trans hv) }
  have hRatio_D2 := D2_mulC (D2_mulC hE0conj_D2 hE_lg) (D2_mulC hJ_D2 hQ_lg)
  let K_B : ℝ := 4 * K_vir1 * (4 * (4 * K_th0 * K_th) * (4 * K_inv * K_q))
  have hB_lg : ∀ {ε}, ε ∈ Ioo (0 : ℝ) (1 / 2) → ∃ B1 B2 : ℝ → ℂ, D2 (Ici v₀) (gwKedgeAmp0Aux prob ε) B1 B2 K_B := by
    intro ε hε
    obtain ⟨_, ⟨V1, V2, hV⟩⟩ := hVir_D2 hε
    have hprod := D2_mulC hV hRatio_D2
    have hEq_Ioi : ∀ t ∈ Ioi (0 : ℝ), kedgeAmp0Aux ε t *
        ((Complex.exp (-(Complex.I * (thetaOut (lowerY (edgeF t)) : ℂ))) *
          Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
            (Complex.I * (lowerY (edgeF t) : ℂ))) : ℂ))) *
        (((((1 - Real.exp (-(4 * π * edgeF t))) ^ 2)⁻¹ : ℝ) : ℂ) * (nullAmp prob (edgeF t) : ℂ))) =
        gwKedgeAmp0Aux prob ε t := fun t ht => by
      set E1 := (((1 - Real.exp (-(4 * π * edgeF t))) ^ 2 : ℝ) : ℂ)
      have h1e_ne : E1 ≠ 0 := by
        have hpos : 0 < 1 - Real.exp (-(4 * π * edgeF t)) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
            have : xiStar ≤ edgeF t := by
              rw [← edgeF_zero]; exact edgeF_strictMonoOn.monotoneOn le_rfl (mem_Ioi.mp ht).le (mem_Ioi.mp ht).le
            nlinarith [Real.pi_pos, xiStar_pos]))
        exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
      have hinv_eq : (((((1 - Real.exp (-(4 * π * edgeF t))) ^ 2)⁻¹ : ℝ) : ℂ)) = E1⁻¹ := by
        dsimp [E1]; exact Complex.ofReal_inv _
      unfold kedgeAmp0Aux kedgeAmp0 gwKedgeAmp0Aux gwKedgeAmp0
      rw [hinv_eq, Complex.ofReal_mul, Complex.ofReal_mul]
      have hexp_c : Complex.exp (Complex.I * (thetaOut (lowerY (edgeF t)) : ℂ)) *
          Complex.exp (-(Complex.I * (thetaOut (lowerY (edgeF t)) : ℂ))) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      calc _ = lowerMt ε (Complex.I * (lowerY (edgeF t) : ℂ)) ^ 2 *
            (Complex.exp (Complex.I * (thetaOut (lowerY (edgeF t)) : ℂ)) *
              Complex.exp (-(Complex.I * (thetaOut (lowerY (edgeF t)) : ℂ)))) *
            (E1 * E1⁻¹) *
            Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
              (Complex.I * (lowerY (edgeF t) : ℂ))) : ℂ)) *
            ((nullAmp prob (edgeF t) : ℂ) * (√(edgeF' t) : ℂ)) *
            ((1 : ℂ) - 2 * Complex.I * (t : ℂ))⁻¹ := by dsimp [E1]; push_cast; ring
        _ = _ := by rw [hexp_c, mul_inv_cancel₀ h1e_ne]; ring
    refine ⟨_, _, {
      d1 := fun v hv =>
        (hprod.d1 v hv).congr_of_eventuallyEq
          (Eventually.mono (Ioi_mem_nhds (hv₀_pos.trans_le hv)) fun t ht => (hEq_Ioi t ht).symm)
      d2 := hprod.d2
      c2 := hprod.c2
      K0 := hprod.K0
      b0 := fun v hv => by rw [← hEq_Ioi v (hv₀_pos.trans_le hv)]; exact hprod.b0 v hv
      b1 := hprod.b1
      b2 := hprod.b2 }⟩
  -- 3. `OscAmpBound v₀` for `gwKedgeAmp0Aux prob ε` = `gwKedgeAmp0_oscAmpBound * auxInv_oscAmpBound`.
  obtain ⟨CK0, CK1, CK2, CL1, CL2, hCK0, hCK1, hCK2, hCL1, hCL2, hosc0⟩ :=
    gwKedgeAmp0_oscAmpBound prob hv₀_pos
  obtain ⟨_, _, ⟨hR⟩⟩ := auxInv_oscAmpBound hv₀_pos
  let AK0 := CK0 * hR.K0
  let AK1 := CK1 * hR.K0 + CK0 * hR.K1
  let AK2 := CK2 * hR.K0 + 2 * (CK1 * hR.K1) + CK0 * hR.K2
  let AL1 := hR.K0 * CL1 + CK0 * hR.L1
  let AL2 := hR.K0 * CL2 + 2 * (CK1 * hR.L1) + CK0 * hR.L2
  have hAK0 : 0 ≤ AK0 := mul_nonneg hCK0 hR.hK0
  have hAK1 : 0 ≤ AK1 := add_nonneg (mul_nonneg hCK1 hR.hK0) (mul_nonneg hCK0 hR.hK1)
  have hAK2 : 0 ≤ AK2 := add_nonneg (add_nonneg (mul_nonneg hCK2 hR.hK0) (by nlinarith [hCK1, hR.hK1]))
    (mul_nonneg hCK0 hR.hK2)
  have hAL1 : 0 ≤ AL1 := add_nonneg (mul_nonneg hR.hK0 hCL1) (mul_nonneg hCK0 hR.hL1)
  have hAL2 : 0 ≤ AL2 := add_nonneg (add_nonneg (mul_nonneg hR.hK0 hCL2) (by nlinarith [hCK1, hR.hL1]))
    (mul_nonneg hCK0 hR.hL2)
  have hB_osc : ∀ {ε}, ε ∈ Ioo (0 : ℝ) (1 / 2) → ∃ F1 F2 : ℝ → ℂ,
      ∃ h : OscAmpBound v₀ (gwKedgeAmp0Aux prob ε) F1 F2, h.HasConsts AK0 AK1 AK2 AL1 AL2 := by
    intro ε hε
    obtain ⟨_, _, hk, hk0, hk1, hk2, hkl1, hkl2⟩ := hosc0 hε
    let haux := hk.mul hR
    have := hR.hK0; have := hR.hK1; have := hR.hK2; have := hR.hL1; have := hR.hL2
    refine ⟨_, _, haux, ?_, ?_, ?_, ?_, ?_⟩ <;>
      dsimp [haux, OscAmpBound.mul, AK0, AK1, AK2, AL1, AL2] <;>
      gcongr
  -- 4. Integrability on `Ioi 0` from `gwKedge1Eps_integrable_and_tau_eq`.
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  have hB_int : ∀ {c' ε x' : ℝ}, 1 ≤ c' → ε ∈ Ioo (0 : ℝ) (1 / 2) → xiStar + δ_hi ≤ x' →
      IntegrableOn (fun v => gwKedgeAmp0Aux prob ε v *
        Complex.exp (Complex.I * ((c' * phiDual v x' : ℝ) : ℂ))) (Ioi 0) := by
    intro c' ε x' _ hε hx'
    have hx'_ge : xiStar / 2 ≤ x' := by linarith [xiStar_pos]
    have hqx'_pos : 0 < nullAmp prob x' := lt_of_lt_of_le hq0_pos (hq_bds hx'_ge).1
    have hint : IntegrableOn (fun v => (nullAmp prob x' : ℂ) *
        (gwKedgeEpsIntegrand prob.w (nullAmp prob) c' ε x' v * ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹))
        (Ioi 0) :=
      (gwKedge1Eps_integrable_and_tau_eq prob c' hε hx'_ge).1.const_mul (nullAmp prob x' : ℂ)
    refine hint.congr_fun (fun v _ => ?_) measurableSet_Ioi
    unfold gwKedgeEpsIntegrand gwKedgeAmp0Aux gwKedgeAmp0
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hqx'_pos.ne']
  -- 5. Apply `virasoro_kedge_outer_kernel_asymp` and bound the stationary-phase leading term.
  obtain ⟨c₀, C_ker, hc₀, hCker_nn, hasymp⟩ := virasoro_kedge_outer_kernel_asymp hδ_hi
    (by positivity : 0 ≤ M0) (by positivity : 0 ≤ M1) (by positivity : 0 ≤ M2)
    (by positivity : 0 ≤ K_B) hAK0 hAK1 hAK2 hAL1 hAL2
    (gwKedgeAmp0Aux prob) hB_sm hB_lg hB_osc hB_int
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
  have hF'0_pos : 0 < edgeF' v₀ := edgeF'_pos hv₀_pos
  refine ⟨c₀, q₀⁻¹ * (K_B / √(edgeF' v₀) + C_ker), hc₀, by positivity, fun {c ε x'} hc hε hx' => ?_⟩
  have hc1 : 1 ≤ c := hc₀.trans hc
  have hx'_ge : xiStar / 2 ≤ x' := by linarith [xiStar_pos]
  have hx'_gt : xiStar < x' := by linarith
  have hqx'_ge : q₀ ≤ nullAmp prob x' := (hq_bds hx'_ge).1
  have hqx'_pos : 0 < nullAmp prob x' := lt_of_lt_of_le hq0_pos hqx'_ge
  let vstar := vTip x'
  have hvstar_ge : v₀ ≤ vstar :=
    (by dsimp [v₀]; linarith : v₀ ≤ v_min).trans (vTip_ge_of_ge (by linarith [xiStar_pos]) hx')
  have hF'_v : edgeF' v₀ ≤ edgeF' vstar := (edgeF_deriv_bounds_of_ge hv₀_pos hvstar_ge).1
  have hF'_pos : 0 < edgeF' vstar := hF'0_pos.trans_le hF'_v
  have hbd := hasymp hc hε hx'
  obtain ⟨_, _, hA⟩ := hB_lg hε
  have hL_bd : ‖Complex.I / (√(edgeF' vstar) : ℂ) * gwKedgeAmp0Aux prob ε vstar *
      Complex.exp (-Complex.I * ((2 * π * c * cumulN x' : ℝ) : ℂ))‖ ≤ K_B / √(edgeF' v₀) := by
    rw [norm_mul, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr hF'_pos),
      show -Complex.I * ((2 * π * c * cumulN x' : ℝ) : ℂ) =
        ((-(2 * π * c * cumulN x') : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsq_ge : √(edgeF' v₀) ≤ √(edgeF' vstar) := Real.sqrt_le_sqrt hF'_v
    have hsq_pos : 0 < √(edgeF' v₀) := Real.sqrt_pos.mpr hF'0_pos
    calc (1 / √(edgeF' vstar)) * ‖gwKedgeAmp0Aux prob ε vstar‖
        ≤ (1 / √(edgeF' v₀)) * K_B :=
          mul_le_mul (one_div_le_one_div_of_le hsq_pos hsq_ge) (hA.b0 vstar hvstar_ge)
            (norm_nonneg _) (by positivity)
      _ = K_B / √(edgeF' v₀) := by ring
  have hS_bd : ‖√(2 * c / 3) * Complex.exp (Complex.I * (π : ℂ) / 4) *
      ∫ v in Ioi (0 : ℝ), gwKedgeAmp0Aux prob ε v *
        Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ))‖ ≤
      K_B / √(edgeF' v₀) + C_ker := by
    have htr := norm_add_le
      (Complex.I / (√(edgeF' vstar) : ℂ) * gwKedgeAmp0Aux prob ε vstar *
        Complex.exp (-Complex.I * ((2 * π * c * cumulN x' : ℝ) : ℂ)))
      (√(2 * c / 3) * Complex.exp (Complex.I * (π : ℂ) / 4) *
        (∫ v in Ioi (0 : ℝ), gwKedgeAmp0Aux prob ε v *
          Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ))) -
        Complex.I / (√(edgeF' vstar) : ℂ) * gwKedgeAmp0Aux prob ε vstar *
          Complex.exp (-Complex.I * ((2 * π * c * cumulN x' : ℝ) : ℂ)))
    rw [add_sub_cancel] at htr
    have hCdiv : C_ker / c ≤ C_ker := div_le_self hCker_nn hc1
    linarith [htr, hL_bd, hbd, hCdiv]
  have hK1_eq : gwKedge1Eps prob.w (nullAmp prob) c ε x' =
      -((nullAmp prob x')⁻¹) * (√(2 * c / 3) * Complex.exp (Complex.I * (π : ℂ) / 4) *
        ∫ v in Ioi (0 : ℝ), gwKedgeAmp0Aux prob ε v *
          Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ))).re := by
    unfold gwKedge1Eps
    have hint_eq : ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v *
          ((1 : ℂ) - 2 * Complex.I * (v : ℂ))⁻¹ =
        (((nullAmp prob x')⁻¹ : ℝ) : ℂ) *
          ∫ v in Ioi (0 : ℝ), gwKedgeAmp0Aux prob ε v *
            Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      unfold gwKedgeEpsIntegrand gwKedgeAmp0Aux gwKedgeAmp0
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hqx'_pos.ne']
    rw [hint_eq]
    have hmul_c : Complex.exp (Complex.I * (π : ℂ) / 4) *
        ((((nullAmp prob x')⁻¹ : ℝ) : ℂ) *
          ∫ v in Ioi (0 : ℝ), gwKedgeAmp0Aux prob ε v *
            Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ))) =
        (((nullAmp prob x')⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * (π : ℂ) / 4) *
          ∫ v in Ioi (0 : ℝ), gwKedgeAmp0Aux prob ε v *
            Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ))) := by ring
    rw [hmul_c, Complex.re_ofReal_mul, show √(2 * c / 3) * Complex.exp (Complex.I * (π : ℂ) / 4) *
        ∫ v in Ioi (0 : ℝ), gwKedgeAmp0Aux prob ε v *
          Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ)) =
        ((√(2 * c / 3) : ℝ) : ℂ) * (Complex.exp (Complex.I * (π : ℂ) / 4) *
          ∫ v in Ioi (0 : ℝ), gwKedgeAmp0Aux prob ε v *
            Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ))) by ring,
      Complex.re_ofReal_mul]
    ring
  rw [hK1_eq, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hqx'_pos)]
  exact mul_le_mul (inv_anti₀ hq0_pos hqx'_ge) ((Complex.abs_re_le_norm _).trans hS_bd)
    (abs_nonneg _) (inv_nonneg.mpr hq0_pos.le)

/-- Combined outer estimate for both `gwKedgeEps` and `gwKedge1Eps` on `x' ≥ ξ_* + δ_hi`
(`cts:Kedge-outer`, `ctu:main` Step 0). -/
theorem generalWeight_kedge_outer_both_of_delta (prob : FixedWeightProblem) {δ_hi : ℝ} (hδ_hi : 0 < δ_hi) :
    ∃ c₀ C_k : ℝ, 1 ≤ c₀ ∧ 0 ≤ C_k ∧
      ∀ {c ε x' : ℝ}, c₀ ≤ c → ε ∈ Ioo (0 : ℝ) (1 / 2) → xiStar + δ_hi ≤ x' →
        |gwKedgeEps prob.w (nullAmp prob) c ε x' -
            lowerWeps ε (lowerY x') *
              Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY x') -
                2 * π * c * cumulN x')| ≤ C_k / c ∧
        |gwKedge1Eps prob.w (nullAmp prob) c ε x'| ≤ C_k := by
  obtain ⟨c0, C0, hc0, hC0, h0⟩ := generalWeight_kedge_outer_of_delta prob hδ_hi
  obtain ⟨c1, C1, hc1, hC1, h1⟩ := generalWeight_kedge1_outer_of_delta prob hδ_hi
  refine ⟨max c0 c1, max C0 C1, le_max_of_le_left hc0, le_max_of_le_left hC0, fun {c ε x'} hc hε hx' => ?_⟩
  have hc_pos : 0 < c := by linarith [hc0, le_max_left c0 c1, hc]
  exact ⟨(h0 ((le_max_left _ _).trans hc) hε hx').trans
      (div_le_div_of_nonneg_right (le_max_left C0 C1) hc_pos.le),
    (h1 ((le_max_right _ _).trans hc) hε hx').trans (le_max_right C0 C1)⟩

/-! ### 2. `fixedWeightDualW` bridge, continuity, polynomial bound, and outer estimate -/

/-- Exact Virasoro specialisation of `fixedWeightDualW`. -/
lemma fixedWeightDualW_virasoroProblem (c t : ℝ) :
    fixedWeightDualW virasoroProblem c t = virasoroDualW c t := by
  unfold fixedWeightDualW virasoroDualW
  rw [virasoroProblem_w, gwOmega_virasoroProblem, gwKedgeEps_virasoroProblem, gwKedge1Eps_virasoroProblem]
  simp only [Nat.sub_self, Nat.cast_zero, zero_pow two_ne_zero, mul_zero, zero_sub]
  unfold virasoroOmega
  ring

/-- Continuity of `fixedWeightDualW prob c` on `[c (ξ_*/2)² / 3, ∞)`. -/
lemma continuousOn_fixedWeightDualW (prob : FixedWeightProblem) {c : ℝ} (hc : 0 < c)
    (hε : c ^ (-2 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2)) :
    ContinuousOn (fixedWeightDualW prob c) (Ici (c * (xiStar / 2) ^ 2 / 3)) := by
  have hxi := xiStar_pos
  have hx_c : ContinuousOn (fun t : ℝ => √(3 * t / c)) (Ici (c * (xiStar / 2) ^ 2 / 3)) :=
    ((continuousOn_const.mul continuousOn_id).div_const c).sqrt
  have hx_ge : ∀ t ∈ Ici (c * (xiStar / 2) ^ 2 / 3), xiStar / 2 ≤ √(3 * t / c) := fun t ht => by
    refine (Real.le_sqrt' (by positivity)).2 ?_
    rw [le_div_iff₀ hc]; linarith only [mem_Ici.mp ht]
  have hx_pos : ∀ t ∈ Ici (c * (xiStar / 2) ^ 2 / 3), 0 < √(3 * t / c) := fun t ht =>
    lt_of_lt_of_le (half_pos hxi) (hx_ge t ht)
  have hω_c : ContinuousOn (fun t : ℝ => gwOmega prob (√(3 * t / c))) (Ici (c * (xiStar / 2) ^ 2 / 3)) :=
    (continuousOn_gwOmega prob).comp hx_c fun t ht => hx_pos t ht
  have hK_c : ContinuousOn (fun t : ℝ => gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (√(3 * t / c)))
      (Ici (c * (xiStar / 2) ^ 2 / 3)) :=
    (continuousOn_gwKedgeEps prob hε).comp hx_c fun t ht => hx_ge t ht
  have hK1_c : ContinuousOn (fun t : ℝ => gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (√(3 * t / c)))
      (Ici (c * (xiStar / 2) ^ 2 / 3)) :=
    (continuousOn_gwKedge1Eps prob hε).comp hx_c fun t ht => hx_ge t ht
  have hcoef_c : ContinuousOn (fun t : ℝ =>
      3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t / c) * c))
      (Ici (c * (xiStar / 2) ^ 2 / 3)) :=
    continuousOn_const.div ((continuousOn_const.mul hx_c).mul continuousOn_const) fun t ht => by
      have := hx_pos t ht; have := Real.pi_pos; positivity
  unfold fixedWeightDualW
  exact ((continuousOn_const.sub (hω_c.div_const c)).mul hK_c).sub (hcoef_c.mul hK1_c)

/-- Continuity of `t ↦ virasoroUT c t` on the band `[Δ_c(b), Δ_c(a)]`. -/
lemma virasoroUT_continuousOn_band {c a b : ℝ} (hc0 : 0 < c) (hab : a ≤ b)
    (ha_bd : -(virasoroAC c ^ 2) ≤ a) (hb_bd : b ≤ virasoroAC c ^ 2) :
    ContinuousOn (virasoroUT c) (Icc (virasoroDeltaChart c b) (virasoroDeltaChart c a)) := by
  intro t ht
  have hbt := virasoroUT_between hc0 ha_bd hb_bd hab ht.1 ht.2
  have hu' : virasoroUT c t ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) :=
    ⟨ha_bd.trans hbt.1.1, hbt.1.2.trans hb_bd⟩
  have hdiv := virasoroDeltaChart_div_mem hc0 (abs_le.mpr hu')
  have h1_d : |virasoroDeltaChart c (virasoroUT c t) / c - xiBar| ≤ virasoroChartR0 :=
    abs_le.mpr ⟨by linarith only [hdiv.1], by linarith only [hdiv.2]⟩
  have hξ_open : ((t / c : ℝ) : ℂ) ∈ ball (xiBar : ℂ) virasoroRXiInf := by
    rw [← hbt.2, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h1_d.trans_lt
      (ConcreteBootstrap.chartParams.hr_xi0_le.trans_lt (half_lt_self virasoroRXiInf_pos))
  unfold virasoroUT virasoroUChart
  have hcomp := (virasoroUInf_an _ hξ_open).continuousAt.comp_of_eq
    (Complex.continuous_ofReal.comp (continuous_id.div_const c)).continuousAt rfl
  exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hcomp)).continuousWithinAt

/-- General fixed-weight polynomial bound `|fixedWeightDualW prob c t| ≤ C_W c³` on
`t ≥ c (ξ_*/2)² / 3` for `c ≥ 10000` (`cts:dual-id`, `ctu:five` lower half). -/
lemma fixedWeightDualW_bdd (prob : FixedWeightProblem) :
    ∃ C_W : ℝ, 0 < C_W ∧ ∀ {c t : ℝ}, 10000 ≤ c → c * (xiStar / 2) ^ 2 / 3 ≤ t →
      |fixedWeightDualW prob c t| ≤ C_W * c ^ 3 := by
  obtain ⟨hq0_pos, _⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
  obtain ⟨M, hM_nn, hω_bd⟩ := fixedWeight_omega_bdd prob
  let p : ℕ := prob.w - 1
  let B_p : ℝ := |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * (xiStar / 2) * 10000)
  let C_K : ℝ := 14 / q₀
  let C_W : ℝ := (1 + M / 10000 + B_p) * C_K + 1
  have hxi := xiStar_pos
  have hpi := Real.pi_pos
  refine ⟨C_W, by positivity, fun {c t} hc ht => ?_⟩
  have hc0 : 0 < c := by linarith only [hc]
  have hx : xiStar / 2 ≤ √(3 * t / c) := by
    refine (Real.le_sqrt' (by positivity)).2 ?_
    rw [le_div_iff₀ hc0]; linarith only [ht]
  have hε : (c ^ (-2 : ℝ)) ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [Real.rpow_neg hc0.le, Real.rpow_two, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc]
  obtain ⟨hK, hK1⟩ := gwKedgeEps_unif_bound prob (c := c) hε hx
  have hlog : Real.log (2 / c ^ (-2 : ℝ)) ≤ 2 * c ^ 2 := by
    have : 2 / c ^ (-2 : ℝ) = 2 * c ^ 2 := by
      rw [Real.rpow_neg hc0.le, Real.rpow_two]; field_simp
    rw [this]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * c ^ 2)
    linarith only [h1]
  have hl0 : 0 ≤ Real.log (2 / c ^ (-2 : ℝ)) := Real.log_nonneg (by
    rw [show 2 / c ^ (-2 : ℝ) = 2 * c ^ 2 by rw [Real.rpow_neg hc0.le, Real.rpow_two]; field_simp]
    nlinarith only [hc])
  have hsq : √(2 * c / 3) ≤ c := by
    rw [Real.sqrt_le_left hc0.le]; nlinarith only [hc]
  have hKb : |gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (√(3 * t / c))| ≤ C_K * c ^ 3 := by
    refine hK.trans ?_
    calc √(2 * c / 3) * ((7 / q₀) * Real.log (2 / c ^ (-2 : ℝ)))
        ≤ c * ((7 / q₀) * (2 * c ^ 2)) := by gcongr
      _ = C_K * c ^ 3 := by dsimp [C_K]; ring
  have hK1b : |gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (√(3 * t / c))| ≤ C_K * c ^ 3 := by
    refine hK1.trans ?_
    calc √(2 * c / 3) * ((7 / q₀) * Real.log (2 / c ^ (-2 : ℝ)))
        ≤ c * ((7 / q₀) * (2 * c ^ 2)) := by gcongr
      _ = C_K * c ^ 3 := by dsimp [C_K]; ring
  have hω := hω_bd hx
  have h1 : |1 - gwOmega prob (√(3 * t / c)) / c| ≤ 1 + M / 10000 := by
    have hdiv : |gwOmega prob (√(3 * t / c)) / c| ≤ M / 10000 := by
      rw [abs_div, abs_of_pos hc0]
      exact div_le_div₀ hM_nn hω (by norm_num) hc
    calc |1 - gwOmega prob (√(3 * t / c)) / c|
        ≤ |(1 : ℝ)| + |gwOmega prob (√(3 * t / c)) / c| := abs_sub _ _
      _ ≤ 1 + M / 10000 := by rw [abs_one]; linarith only [hdiv]
  have h2 : |3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t / c) * c)| ≤ B_p := by
    have hx_pos : 0 < √(3 * t / c) := lt_of_lt_of_le (half_pos hxi) hx
    rw [abs_div, abs_of_pos (by positivity : 0 < 16 * π * √(3 * t / c) * c)]
    dsimp [B_p, p]
    exact div_le_div₀ (abs_nonneg _) le_rfl (by positivity) (by gcongr)
  have hc3 : 0 ≤ c ^ 3 := by positivity
  unfold fixedWeightDualW
  calc |(1 - gwOmega prob (√(3 * t / c)) / c) *
          gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (√(3 * t / c)) -
        (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t / c) * c)) *
          gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (√(3 * t / c))|
      ≤ |1 - gwOmega prob (√(3 * t / c)) / c| *
          |gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (√(3 * t / c))| +
        |3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * √(3 * t / c) * c)| *
          |gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (√(3 * t / c))| := by
        refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ (1 + M / 10000) * (C_K * c ^ 3) + B_p * (C_K * c ^ 3) := by gcongr
    _ = (1 + M / 10000 + B_p) * C_K * c ^ 3 := by ring
    _ ≤ C_W * c ^ 3 := by dsimp [C_W]; nlinarith only [hc3]

lemma virasoroDualW_bdd {c t : ℝ} (hc : 10000 ≤ c) (ht : c * (xiStar / 2) ^ 2 / 3 ≤ t) :
    |virasoroDualW c t| ≤ 200 * c ^ 3 := by
  have hxi := xiStar_pos
  have hc0 : 0 < c := by linarith only [hc]
  have hx : xiStar / 2 ≤ √(3 * t / c) := by
    refine (Real.le_sqrt' (by positivity)).2 ?_
    rw [le_div_iff₀ hc0]; linarith only [ht]
  have hε : (c ^ (-2 : ℝ)) ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [Real.rpow_neg hc0.le, Real.rpow_two, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc]
  obtain ⟨hK, hK1⟩ := virasoro_kedgeEps_unif_bound (c' := c) hε hx
  have hlog : Real.log (2 / c ^ (-2 : ℝ)) ≤ 2 * c ^ 2 := by
    have : 2 / c ^ (-2 : ℝ) = 2 * c ^ 2 := by
      rw [Real.rpow_neg hc0.le, Real.rpow_two]; field_simp
    rw [this]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * c ^ 2)
    linarith only [h1]
  have hsq : √(2 * c / 3) ≤ c := by
    rw [Real.sqrt_le_left hc0.le]; nlinarith only [hc]
  have hKb : |virasoroKedgeEps c (c ^ (-2 : ℝ)) (√(3 * t / c))| ≤ 56 * c ^ 3 := by
    refine hK.trans ?_
    have hl0 : 0 ≤ Real.log (2 / c ^ (-2 : ℝ)) := Real.log_nonneg (by
      rw [show 2 / c ^ (-2 : ℝ) = 2 * c ^ 2 by rw [Real.rpow_neg hc0.le, Real.rpow_two]; field_simp]
      nlinarith only [hc])
    calc √(2 * c / 3) * (28 * Real.log (2 / c ^ (-2 : ℝ))) ≤ c * (28 * (2 * c ^ 2)) := by
          gcongr
      _ = 56 * c ^ 3 := by ring
  have hK1b : |virasoroKedge1Eps c (c ^ (-2 : ℝ)) (√(3 * t / c))| ≤ 56 * c ^ 3 := by
    refine hK1.trans ?_
    have hl0 : 0 ≤ Real.log (2 / c ^ (-2 : ℝ)) := Real.log_nonneg (by
      rw [show 2 / c ^ (-2 : ℝ) = 2 * c ^ 2 by rw [Real.rpow_neg hc0.le, Real.rpow_two]; field_simp]
      nlinarith only [hc])
    calc √(2 * c / 3) * (28 * Real.log (2 / c ^ (-2 : ℝ))) ≤ c * (28 * (2 * c ^ 2)) := by
          gcongr
      _ = 56 * c ^ 3 := by ring
  have hω := virasoroOmega_bdd hx
  have hx1 : (1 : ℝ) / 10 ≤ √(3 * t / c) := by linarith [Bessel.one_fifth_le_xiStar]
  have hc3 : 0 ≤ c ^ 3 := by positivity
  have h1 : |1 - virasoroOmega (√(3 * t / c)) / c| ≤ 2 := by
    have : |virasoroOmega (√(3 * t / c)) / c| ≤ 1 := by
      rw [abs_div, abs_of_pos hc0, div_le_one hc0]; linarith only [hω, hc]
    calc |1 - virasoroOmega (√(3 * t / c)) / c| ≤ |(1 : ℝ)| + |virasoroOmega (√(3 * t / c)) / c| := abs_sub _ _
      _ ≤ 2 := by rw [abs_one]; linarith only [this]
  have h2 : |3 / (16 * π * √(3 * t / c) * c)| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one (by positivity)]
    have hpx : 3 / 10 ≤ π * √(3 * t / c) := by nlinarith only [hx1, Real.pi_gt_three]
    have := mul_le_mul_of_nonneg_right hpx hc0.le
    nlinarith only [this, hc]
  unfold virasoroDualW
  calc |(1 - virasoroOmega (√(3 * t / c)) / c) * virasoroKedgeEps c (c ^ (-2 : ℝ)) (√(3 * t / c)) +
        (3 / (16 * π * √(3 * t / c) * c)) * virasoroKedge1Eps c (c ^ (-2 : ℝ)) (√(3 * t / c))|
      ≤ |1 - virasoroOmega (√(3 * t / c)) / c| * |virasoroKedgeEps c (c ^ (-2 : ℝ)) (√(3 * t / c))| +
        |3 / (16 * π * √(3 * t / c) * c)| * |virasoroKedge1Eps c (c ^ (-2 : ℝ)) (√(3 * t / c))| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ 2 * (56 * c ^ 3) + 1 * (56 * c ^ 3) := by gcongr
    _ ≤ 200 * c ^ 3 := by nlinarith only [hc3]

/-- General fixed-weight dual outer estimate (`cts:Kedge-outer`, `ctu:five` lower half,
`ctu:main` Step 0): on the outer band `x ≥ ξ_* + δ`,
`fixedWeightDualW prob c t - lowerSc (GoutWA prob.w (nullAmp prob)) c (x(t))` is `O_{prob, δ}(c⁻¹)`. -/
lemma fixedWeight_dual_outer_est (prob : FixedWeightProblem) {δ : ℝ} (hδ : 0 < δ) :
    ∃ cc D : ℝ, 10000 ≤ cc ∧ 0 ≤ D ∧ ∀ {c t₁ : ℝ} {m : ℝ → ℝ}, cc ≤ c →
      xiStar + δ ≤ √(3 * t₁ / c) → IntegrableOn m (Ioi t₁) →
        |∫ t in Ioi t₁, m t *
          (fixedWeightDualW prob c t -
            lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))| ≤
          D * c⁻¹ * ∫ t in Ioi t₁, |m t| := by
  obtain ⟨c₀, C_k, hc₀, hCk, hk⟩ := generalWeight_kedge_outer_both_of_delta prob hδ
  obtain ⟨M, hM_nn, hω_bd⟩ := fixedWeight_omega_bdd prob
  let p : ℕ := prob.w - 1
  let B_p : ℝ := |3 * (4 * (p : ℝ) ^ 2 - 1)| / (16 * π * xiStar)
  let D : ℝ := C_k + M * (1 + C_k) + B_p * C_k
  have hxi := xiStar_pos
  have hpi := Real.pi_pos
  refine ⟨max c₀ 10000, D, le_max_right _ _, by positivity, fun {c t₁ m} hc hx₁ hm => ?_⟩
  have hc_0 : c₀ ≤ c := (le_max_left _ _).trans hc
  have hc10000 : 10000 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc10000]
  have hε : (c ^ (-2 : ℝ)) ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [Real.rpow_neg hc0.le, Real.rpow_two, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc10000]
  have hpt : ∀ t ∈ Ioi t₁,
      |fixedWeightDualW prob c t - lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c))| ≤ D * c⁻¹ := by
    intro t ht
    have ht1 : t₁ < t := ht
    have hxt : xiStar + δ ≤ √(3 * t / c) :=
      hx₁.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith only [ht1]) hc0.le))
    obtain ⟨hkd, hk1⟩ := hk (c := c) (ε := c ^ (-2 : ℝ)) (x' := √(3 * t / c)) hc_0 hε hxt
    have hgt : xiStar < √(3 * t / c) := by linarith only [hxt, hδ]
    have hW := lowerWeps_mem_Icc (Real.rpow_nonneg hc0.le (-2)) hgt
    have hsin := Real.abs_sin_le_one
      (lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
        2 * π * c * cumulN (√(3 * t / c)))
    have hs_bd : |lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c))| ≤ 1 := by
      unfold lowerSc; rw [abs_mul, abs_of_nonneg hW.1]
      calc _ ≤ 1 * 1 := mul_le_mul hW.2 hsin (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hω := hω_bd (by linarith only [hgt, hxi] : xiStar / 2 ≤ √(3 * t / c))
    set x := √(3 * t / c) with hx
    set K := gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) x
    set K1 := gwKedge1Eps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) x
    set s := lowerSc (GoutWA prob.w (nullAmp prob)) c x
    have hkd' : |K - s| ≤ C_k / c := hkd
    have hK_bd : |K| ≤ 1 + C_k := by
      have h1 : |K| ≤ |s| + |K - s| := by
        calc |K| = |s + (K - s)| := by ring_nf
          _ ≤ |s| + |K - s| := abs_add_le _ _
      have : C_k / c ≤ C_k := by rw [div_le_iff₀ hc0]; nlinarith only [hCk, hc10000]
      linarith only [h1, hs_bd, hkd', this]
    have hxpos : 0 < x := by linarith [hgt, hxi]
    have hβ : |3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x * c)| ≤ B_p * c⁻¹ := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 16 * π * x * c)]
      calc |3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1)| / (16 * π * x * c)
          = (|3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1)| / (16 * π * x)) * c⁻¹ := by
            field_simp [hc0.ne', hpi.ne', hxpos.ne']
        _ ≤ B_p * c⁻¹ := by
            dsimp [B_p, p]
            have hle : |3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1)| / (16 * π * x) ≤
                |3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1)| / (16 * π * xiStar) :=
              div_le_div₀ (abs_nonneg _) le_rfl (by positivity) (by gcongr)
            exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hc0.le)
    have hform : fixedWeightDualW prob c t - s = (K - s) - (gwOmega prob x / c) * K -
        (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x * c)) * K1 := by
      unfold fixedWeightDualW; ring
    rw [hform]
    have h1 : |(K - s) - (gwOmega prob x / c) * K -
        (3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x * c)) * K1| ≤
        |K - s| + |gwOmega prob x / c| * |K| +
        |3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x * c)| * |K1| := by
      calc _ ≤ |(K - s) - (gwOmega prob x / c) * K| +
            |(3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x * c)) * K1| := abs_sub _ _
        _ ≤ (|K - s| + |(gwOmega prob x / c) * K|) +
            |(3 * (4 * ((prob.w - 1 : ℕ) : ℝ) ^ 2 - 1) / (16 * π * x * c)) * K1| := by
            gcongr; exact abs_sub _ _
        _ = _ := by rw [abs_mul, abs_mul]
    have hωc : |gwOmega prob x / c| ≤ M * c⁻¹ := by
      rw [abs_div, abs_of_pos hc0, div_eq_mul_inv]; gcongr
    have e1 : |K - s| ≤ C_k * c⁻¹ := by rw [← div_eq_mul_inv]; exact hkd'
    calc _ ≤ _ := h1
      _ ≤ C_k * c⁻¹ + M * c⁻¹ * (1 + C_k) + (B_p * c⁻¹) * C_k := by gcongr
      _ = D * c⁻¹ := by dsimp [D]; ring
  have hint : Integrable (fun t => D * c⁻¹ * |m t|) (volume.restrict (Ioi t₁)) := hm.norm.const_mul _
  calc |∫ t in Ioi t₁, m t *
          (fixedWeightDualW prob c t - lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))|
      = ‖∫ t in Ioi t₁, m t *
          (fixedWeightDualW prob c t - lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c)))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioi t₁, D * c⁻¹ * |m t| := by
        refine norm_integral_le_of_norm_le hint ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_mul]
        calc |m t| * |fixedWeightDualW prob c t -
                lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c))|
            ≤ |m t| * (D * c⁻¹) := mul_le_mul_of_nonneg_left (hpt t ht) (abs_nonneg _)
          _ = _ := by ring
    _ = D * c⁻¹ * ∫ t in Ioi t₁, |m t| := integral_const_mul _ _

/-- On the outer band `x ≥ ξ_* + δ`, `virasoroDualW - s_c` is `O(c⁻¹)` (`cts:Kedge-outer`;
re-derived from `fixedWeight_dual_outer_est virasoroProblem`). -/
lemma dual_outer_est {δ : ℝ} (hδ : 0 < δ) :
    ∃ cc D : ℝ, 10000 ≤ cc ∧ 0 ≤ D ∧ ∀ {c t₁ : ℝ} {m : ℝ → ℝ}, cc ≤ c →
      xiStar + δ ≤ √(3 * t₁ / c) → IntegrableOn m (Ioi t₁) →
        |∫ t in Ioi t₁, m t * (virasoroDualW c t - lowerSc Gout c (√(3 * t / c)))| ≤
          D * c⁻¹ * ∫ t in Ioi t₁, |m t| := by
  obtain ⟨cc, D, hcc, hD, hspec⟩ := fixedWeight_dual_outer_est virasoroProblem hδ
  refine ⟨cc, D, hcc, hD, fun {c t₁ m} hc hx₁ hm => ?_⟩
  have h := hspec hc hx₁ hm
  have hcongr : (∫ t in Ioi t₁, m t * (virasoroDualW c t - lowerSc Gout c (√(3 * t / c)))) =
      ∫ t in Ioi t₁, m t *
        (fixedWeightDualW virasoroProblem c t -
          lowerSc (GoutWA virasoroProblem.w (nullAmp virasoroProblem)) c (√(3 * t / c))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [fixedWeightDualW_virasoroProblem, virasoroProblem_w, goutWA_virasoroProblem_eq]
  rw [hcongr]
  exact h

/-- `x(t) - ξ_* ≤ C c^{-2/3} |ũ(t)|` on the band `Δ_c(0) ≤ t ≤ Δ_c(-R_b)`. -/
lemma xt_sub_xi_le :
    ∃ Cx : ℝ, 0 ≤ Cx ∧ ∀ {c Rb t : ℝ}, 0 < c → 0 ≤ Rb → Rb ≤ virasoroAC c ^ 2 →
      virasoroDeltaChart c 0 ≤ t → t ≤ virasoroDeltaChart c (-Rb) →
        √(3 * t / c) - xiStar ≤ Cx * c ^ (-(2 / 3 : ℝ)) * |virasoroUT c t| := by
  obtain ⟨Cd, hCd, hlip⟩ := virasoroDeltaChart_lip
  have hxi := xiStar_pos
  refine ⟨3 * Cd / xiStar, by positivity, fun {c Rb t} hc hRb hRbA ht0 htΞ => ?_⟩
  have hA2 : 0 ≤ virasoroAC c ^ 2 := sq_nonneg _
  have hbt := virasoroUT_between hc (a := -Rb) (b := 0) (by linarith only [hRbA]) hA2 (by linarith only [hRb])
    ht0 htΞ
  have hut := hbt.1
  have hΔt := hbt.2
  have hΔ0 : virasoroDeltaChart c 0 = c * xiStar ^ 2 / 3 := by
    rw [virasoroDeltaChart_zero]; unfold xiBar; ring
  have hlip' := hlip hc (abs_le.2 ⟨by linarith only [hut.1, hRbA], hut.2.trans hA2⟩ : |virasoroUT c t| ≤ virasoroAC c ^ 2)
    (by rw [abs_zero]; exact hA2 : |(0 : ℝ)| ≤ virasoroAC c ^ 2)
  rw [sub_zero] at hlip'
  have hxt_ge : xiStar ≤ √(3 * t / c) := by
    rw [← Real.sqrt_sq hxi.le]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hc]; rw [hΔ0] at ht0; linarith only [ht0]
  have hxt_sq : √(3 * t / c) ^ 2 = 3 * t / c := Real.sq_sqrt (by
    have : 0 ≤ t := by rw [hΔ0] at ht0; nlinarith only [ht0, hxi, hc]
    positivity)
  have hdiff : √(3 * t / c) - xiStar ≤ (3 * t / c - xiStar ^ 2) / xiStar := by
    rw [le_div_iff₀ hxi]
    nlinarith only [hxt_sq, hxt_ge, hxi]
  have h3 : 3 * t / c - xiStar ^ 2 = 3 * (virasoroDeltaChart c (virasoroUT c t) - virasoroDeltaChart c 0) / c := by
    rw [hΔt, hΔ0]; field_simp
  have hpow : c ^ (1 / 3 : ℝ) / c = c ^ (-(2 / 3 : ℝ)) := by
    rw [show c ^ (-(2 / 3 : ℝ)) = c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ) by
      rw [← Real.rpow_add hc]; norm_num, Real.rpow_neg_one, div_eq_mul_inv]
  calc √(3 * t / c) - xiStar ≤ (3 * t / c - xiStar ^ 2) / xiStar := hdiff
    _ = 3 * (virasoroDeltaChart c (virasoroUT c t) - virasoroDeltaChart c 0) / c / xiStar := by rw [h3]
    _ ≤ 3 * (Cd * c ^ (1 / 3 : ℝ) * |virasoroUT c t|) / c / xiStar := by
        have : virasoroDeltaChart c (virasoroUT c t) - virasoroDeltaChart c 0 ≤
            Cd * c ^ (1 / 3 : ℝ) * |virasoroUT c t| := (le_abs_self _).trans hlip'
        gcongr
    _ = 3 * Cd / xiStar * c ^ (-(2 / 3 : ℝ)) * |virasoroUT c t| := by
        rw [← hpow]; field_simp

end

end FormalResearch.ModularBootstrap.FiveTerm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.generalWeight_kedge1_outer_of_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.generalWeight_kedge1_outer_of_delta

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.generalWeight_kedge_outer_both_of_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.generalWeight_kedge_outer_both_of_delta

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeightDualW_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeightDualW_bdd

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_dual_outer_est' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_dual_outer_est

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.dual_outer_est' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.dual_outer_est
