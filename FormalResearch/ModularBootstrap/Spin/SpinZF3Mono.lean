module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZSzC1Tip
public import FormalResearch.ModularBootstrap.Spin.SpinZTipDeriv

/-!
# SPIN-Z Part L (L3a, part 2): strict monotonicity `isl:eq-F-I` and the unique zero of `C_1(b_t, Δ)`

Paper II, `spinning_integer_poincare.tex`, Section `isl:F3`(1), `isl:eq-F-I`.

For each fixed `Δ ≥ 0`, the tip coefficient `b_t ↦ szC1 b_t Δ` is strictly increasing on `(0, ∞)`
and has a unique zero `b_eq(Δ) > 0` (with `b_eq(0) = xiStar`).

The proof parametrizes by `ℓ = log sinh(π b_t) ∈ ℝ`, differentiates `isl:eq-F21` under the
integral sign (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`), and bounds the resulting
integral `I = ∫_0^∞ Δ tanh(π x) / (π (x² + Δ)^{3/2}) ds` by
`I ≤ 2 / (3 √3) + coth(1) * (1 - b_t / √(b_t² + Δ)) < 1/2 + 3/2 = 2` (`isl:eq-F-I`).
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: Log-sinh parametrization and derivative under the integral sign -/

/-- `x(s; b_t)` parametrized by `ℓ = log sinh(π b_t)`: `arsinh(exp ℓ * cosh s) / π`. -/
noncomputable def szXLog (ℓ s : ℝ) : ℝ :=
  Real.arsinh (Real.exp ℓ * Real.cosh s) / π

/-- Integrand `1 - x / √(x² + Δ)` in the `ℓ`-parametrization. -/
noncomputable def szPhiLog (ℓ Δ s : ℝ) : ℝ :=
  1 - szXLog ℓ s / Real.sqrt (szXLog ℓ s ^ 2 + Δ)

/-- `C_1` as a function of `ℓ = log sinh(π b_t)`. -/
noncomputable def szC1Log (ℓ Δ : ℝ) : ℝ :=
  4 / (3 * π) * ℓ + 2 / (3 * π) * ∫ s in Ioi (0 : ℝ), szPhiLog ℓ Δ s

/-- Inverse map `ℓ ↦ b_t(ℓ) = arsinh(exp ℓ) / π > 0`. -/
noncomputable def btOfLog (ℓ : ℝ) : ℝ :=
  Real.arsinh (Real.exp ℓ) / π

lemma btOfLog_pos (ℓ : ℝ) : 0 < btOfLog ℓ := by
  unfold btOfLog
  have h1 : 0 < Real.arsinh (Real.exp ℓ) := by
    rw [← Real.arsinh_zero]; exact Real.arsinh_strictMono (Real.exp_pos ℓ)
  exact div_pos h1 Real.pi_pos

lemma sinh_pi_btOfLog (ℓ : ℝ) : Real.sinh (π * btOfLog ℓ) = Real.exp ℓ := by
  unfold btOfLog
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]

lemma log_sinh_pi_btOfLog (ℓ : ℝ) : Real.log (Real.sinh (π * btOfLog ℓ)) = ℓ := by
  rw [sinh_pi_btOfLog, Real.log_exp]

lemma btOfLog_log_sinh {bt : ℝ} (hbt : 0 < bt) :
    btOfLog (Real.log (Real.sinh (π * bt))) = bt := by
  unfold btOfLog
  rw [Real.exp_log (Real.sinh_pos_iff.mpr (by positivity)), Real.arsinh_sinh]
  field_simp [Real.pi_pos.ne']

lemma szXLog_eq_szX (ℓ s : ℝ) : szXLog ℓ s = szX (btOfLog ℓ) s := by
  unfold szXLog szX
  rw [sinh_pi_btOfLog]

lemma szPhiLog_eq_szPhi (ℓ Δ s : ℝ) : szPhiLog ℓ Δ s = szPhi (btOfLog ℓ) Δ s := by
  unfold szPhiLog szPhi
  rw [szXLog_eq_szX]

lemma szC1Log_eq_szC1 (ℓ Δ : ℝ) : szC1Log ℓ Δ = szC1 (btOfLog ℓ) Δ := by
  rw [szC1_eq]
  unfold szC1Log
  rw [log_sinh_pi_btOfLog]
  simp_rw [szPhiLog_eq_szPhi]

lemma szC1Log_log_sinh {bt : ℝ} (hbt : 0 < bt) (Δ : ℝ) :
    szC1Log (Real.log (Real.sinh (π * bt))) Δ = szC1 bt Δ := by
  rw [szC1Log_eq_szC1, btOfLog_log_sinh hbt]

lemma szXLog_pos (ℓ s : ℝ) : 0 < szXLog ℓ s := by
  rw [szXLog_eq_szX]; exact szX_pos (btOfLog_pos ℓ) s

lemma hasDerivAt_szXLog_ell (ℓ s : ℝ) :
    HasDerivAt (fun u : ℝ => szXLog u s) (Real.tanh (π * szXLog ℓ s) / π) ℓ := by
  unfold szXLog
  have h1 : HasDerivAt (fun u : ℝ => Real.exp u * Real.cosh s) (Real.exp ℓ * Real.cosh s) ℓ :=
    (Real.hasDerivAt_exp ℓ).mul_const _
  have h2 := ((Real.hasDerivAt_arsinh _).comp ℓ h1).div_const π
  refine h2.congr_deriv ?_
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh,
    Real.cosh_arsinh]
  ring

lemma hasDerivAt_szXLog_s (ℓ s : ℝ) :
    HasDerivAt (fun t : ℝ => szXLog ℓ t) (Real.tanh (π * szXLog ℓ s) / π * Real.tanh s) s := by
  unfold szXLog
  have h1 : HasDerivAt (fun t : ℝ => Real.exp ℓ * Real.cosh t) (Real.exp ℓ * Real.sinh s) s :=
    (Real.hasDerivAt_cosh s).const_mul _
  have h2 := ((Real.hasDerivAt_arsinh _).comp s h1).div_const π
  refine h2.congr_deriv ?_
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_arsinh, Real.cosh_arsinh]
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  field_simp [hc, Real.pi_pos.ne']

lemma hasDerivAt_szPhiLog_ell (ℓ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => szPhiLog u Δ s)
      (-(Δ * Real.tanh (π * szXLog ℓ s) / (π * (szXLog ℓ s ^ 2 + Δ) ^ ((3 : ℝ) / 2)))) ℓ := by
  set x := szXLog ℓ s with hx_def
  have hx : 0 < x := szXLog_pos ℓ s
  have hpos : 0 < x ^ 2 + Δ := by positivity
  have hxd : HasDerivAt (fun u : ℝ => szXLog u s) (Real.tanh (π * x) / π) ℓ :=
    hasDerivAt_szXLog_ell ℓ s
  have hsqd : HasDerivAt (fun u : ℝ => Real.sqrt (szXLog u s ^ 2 + Δ))
      (x / Real.sqrt (x ^ 2 + Δ) * (Real.tanh (π * x) / π)) ℓ := by
    have h1 := ((hxd.pow 2).add_const Δ).sqrt hpos.ne'
    refine h1.congr_deriv ?_
    have hsr : Real.sqrt (x ^ 2 + Δ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply, ← hx_def]
    field_simp [hsr]
  have hq := (hxd.div hsqd (Real.sqrt_pos.mpr hpos).ne').const_sub 1
  refine hq.congr_deriv ?_
  have hrpow : (x ^ 2 + Δ) ^ ((3 : ℝ) / 2) = (x ^ 2 + Δ) * Real.sqrt (x ^ 2 + Δ) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsr : Real.sqrt (x ^ 2 + Δ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (x ^ 2 + Δ) ^ 2 = x ^ 2 + Δ := Real.sq_sqrt hpos.le
  simp only [← hx_def]
  rw [hrpow]
  field_simp [hsr, hpos.ne', Real.pi_pos.ne']
  rw [hsq]
  ring

/-- Derivative integrand of `isl:eq-F-I`:
`szDerivIntegrand bt Δ s = Δ * tanh(π * szX bt s) / (π * (szX bt s² + Δ)^{3/2})`. -/
noncomputable def szDerivIntegrand (bt Δ s : ℝ) : ℝ :=
  Δ * Real.tanh (π * szX bt s) / (π * (szX bt s ^ 2 + Δ) ^ ((3 : ℝ) / 2))

lemma szDerivIntegrand_nonneg {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) (s : ℝ) :
    0 ≤ szDerivIntegrand bt Δ s := by
  unfold szDerivIntegrand
  have hx : 0 < szX bt s := szX_pos hbt s
  have ht : 0 ≤ Real.tanh (π * szX bt s) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le
  have hpos : 0 ≤ (szX bt s ^ 2 + Δ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  positivity

lemma tanh_le_one (u : ℝ) : Real.tanh u ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos u)]
  rw [Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-u)]

lemma tanh_le_self {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  have hm : MonotoneOn (fun t : ℝ => t - Real.tanh t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · have hc : Continuous Real.tanh := by
        rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t by ext t; exact Real.tanh_eq_sinh_div_cosh t]
        exact Real.continuous_sinh.div Real.continuous_cosh (fun t => (Real.cosh_pos t).ne')
      exact (continuous_id.sub hc).continuousOn
    · intro t _
      have hd : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
        have h1 : HasDerivAt (fun x => Real.sinh x / Real.cosh x)
            ((Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2) t :=
          (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
        have h2 : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
          have := Real.cosh_sq_sub_sinh_sq t; nlinarith
        rw [h2] at h1
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x => Real.tanh_eq_sinh_div_cosh x)
      exact ((hasDerivAt_id t).sub hd).differentiableAt.differentiableWithinAt
    · intro t _
      have hd : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
        have h1 : HasDerivAt (fun x => Real.sinh x / Real.cosh x)
            ((Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2) t :=
          (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
        have h2 : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
          have := Real.cosh_sq_sub_sinh_sq t; nlinarith
        rw [h2] at h1
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x => Real.tanh_eq_sinh_div_cosh x)
      have hd' : HasDerivAt (fun x : ℝ => x - Real.tanh x) (1 - 1 / Real.cosh t ^ 2) t :=
        (hasDerivAt_id t).sub hd
      rw [hd'.deriv]
      have hch : 1 ≤ Real.cosh t ^ 2 := by nlinarith [Real.one_le_cosh t]
      have : 1 / Real.cosh t ^ 2 ≤ 1 := div_le_one_of_le₀ hch (by positivity)
      linarith
  have := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  simp only [Real.tanh_zero, sub_zero] at this
  linarith

lemma szDerivIntegrand_integrableOn {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 ≤ Δ) :
    IntegrableOn (szDerivIntegrand bt Δ) (Ioi 0) := by
  have hx0 : 0 < szX bt 0 := szX_pos hbt 0
  set C : ℝ := Δ / (π * szX bt 0) with hC_def
  have hdom : IntegrableOn (fun s : ℝ => C * (1 / szX bt s ^ 2)) (Ioi 0) :=
    (inv_szX_sq_integrableOn hbt).const_mul C
  have hmeas : Measurable (szDerivIntegrand bt Δ) := by
    unfold szDerivIntegrand
    have hxm := szX_measurable bt
    have htm : Measurable Real.tanh := by
      rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t by ext t; exact Real.tanh_eq_sinh_div_cosh t]
      exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
    exact (measurable_const.mul (htm.comp (measurable_const.mul hxm))).div
      (measurable_const.mul (((hxm.pow_const 2).add measurable_const).pow_const _))
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s _ => ?_)
  rw [Real.norm_of_nonneg (szDerivIntegrand_nonneg hbt hΔ s)]
  have hx : 0 < szX bt s := szX_pos hbt s
  have hle0 : szX bt 0 ≤ szX bt s := szX_zero_le hbt s
  have hpow_ge : szX bt s ^ 3 ≤ (szX bt s ^ 2 + Δ) ^ ((3 : ℝ) / 2) := by
    have h1 : (szX bt s ^ 2) ^ ((3 : ℝ) / 2) ≤ (szX bt s ^ 2 + Δ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by norm_num)
    have h2 : (szX bt s ^ 2) ^ ((3 : ℝ) / 2) = szX bt s ^ 3 := by
      rw [← Real.rpow_natCast (szX bt s) 2, ← Real.rpow_mul hx.le]
      norm_num
    linarith
  have hpow_ge' : szX bt 0 * szX bt s ^ 2 ≤ (szX bt s ^ 2 + Δ) ^ ((3 : ℝ) / 2) := by
    have : szX bt 0 * szX bt s ^ 2 ≤ szX bt s ^ 3 := by nlinarith
    linarith
  unfold szDerivIntegrand
  calc Δ * Real.tanh (π * szX bt s) / (π * (szX bt s ^ 2 + Δ) ^ ((3 : ℝ) / 2))
      ≤ Δ * 1 / (π * (szX bt 0 * szX bt s ^ 2)) := by
        refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (tanh_le_one _) hΔ)
          (by positivity) (mul_le_mul_of_nonneg_left hpow_ge' Real.pi_pos.le)
    _ = C * (1 / szX bt s ^ 2) := by dsimp [C]; field_simp [Real.pi_pos.ne', hx0.ne', hx.ne']

/-- Differentiability of `ℓ ↦ szC1Log ℓ Δ` for `Δ > 0`:
`d/dℓ szC1Log ℓ Δ = (4 - 2 I(btOfLog ℓ, Δ)) / (3 π)`. -/
theorem hasDerivAt_szC1Log (ℓ₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    HasDerivAt (fun ℓ : ℝ => szC1Log ℓ Δ)
      ((4 - 2 * ∫ s in Ioi (0 : ℝ), szDerivIntegrand (btOfLog ℓ₀) Δ s) / (3 * π)) ℓ₀ := by
  set b0 : ℝ := btOfLog (ℓ₀ - 1) with hb0_def
  have hb0 : 0 < b0 := btOfLog_pos (ℓ₀ - 1)
  have hx0 : 0 < szX b0 0 := szX_pos hb0 0
  set C : ℝ := Δ / (π * szX b0 0) with hC_def
  have hkey := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun ℓ s => szPhiLog ℓ Δ s)
    (F' := fun ℓ s => -szDerivIntegrand (btOfLog ℓ) Δ s)
    (bound := fun s => C * (1 / szX b0 s ^ 2))
    (Metric.ball_mem_nhds ℓ₀ zero_lt_one)
    (Eventually.of_forall fun ℓ => by
      have : (fun s => szPhiLog ℓ Δ s) = szPhi (btOfLog ℓ) Δ := funext (szPhiLog_eq_szPhi ℓ Δ)
      rw [this]; exact (szPhi_measurable (btOfLog ℓ) Δ).aestronglyMeasurable)
    (by
      have : (fun s => szPhiLog ℓ₀ Δ s) = szPhi (btOfLog ℓ₀) Δ := funext (szPhiLog_eq_szPhi ℓ₀ Δ)
      rw [this]; exact szPhi_integrableOn (btOfLog_pos ℓ₀) hΔ.le)
    ((szDerivIntegrand_integrableOn (btOfLog_pos ℓ₀) hΔ.le).neg.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s _ ℓ hℓ => by
      have hℓ_gt : ℓ₀ - 1 < ℓ := by
        have h1 : |ℓ - ℓ₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hℓ
        linarith [(abs_lt.mp h1).1]
      have hb_ge : b0 ≤ btOfLog ℓ := by
        unfold b0 btOfLog
        exact div_le_div_of_nonneg_right
          (Real.arsinh_le_arsinh.mpr (Real.exp_le_exp.mpr hℓ_gt.le)) Real.pi_pos.le
      have hx_ge : szX b0 s ≤ szX (btOfLog ℓ) s := szX_mono hb_ge s
      have hx_b0 : 0 < szX b0 s := szX_pos hb0 s
      have hx_l : 0 < szX (btOfLog ℓ) s := hx_b0.trans_le hx_ge
      have hge0 : szX b0 0 ≤ szX b0 s := szX_zero_le hb0 s
      rw [norm_neg, Real.norm_of_nonneg (szDerivIntegrand_nonneg (btOfLog_pos ℓ) hΔ.le s)]
      have hpow_ge : szX b0 0 * szX b0 s ^ 2 ≤ (szX (btOfLog ℓ) s ^ 2 + Δ) ^ ((3 : ℝ) / 2) := by
        have h1 : (szX b0 s ^ 2) ^ ((3 : ℝ) / 2) ≤ (szX (btOfLog ℓ) s ^ 2 + Δ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (sq_nonneg _) (by nlinarith) (by norm_num)
        have h2 : (szX b0 s ^ 2) ^ ((3 : ℝ) / 2) = szX b0 s ^ 3 := by
          rw [← Real.rpow_natCast (szX b0 s) 2, ← Real.rpow_mul hx_b0.le]; norm_num
        nlinarith
      unfold szDerivIntegrand
      calc Δ * Real.tanh (π * szX (btOfLog ℓ) s) /
              (π * (szX (btOfLog ℓ) s ^ 2 + Δ) ^ ((3 : ℝ) / 2))
          ≤ Δ * 1 / (π * (szX b0 0 * szX b0 s ^ 2)) := by
            refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (tanh_le_one _) hΔ.le)
              (by positivity) (mul_le_mul_of_nonneg_left hpow_ge Real.pi_pos.le)
        _ = C * (1 / szX b0 s ^ 2) := by dsimp [C]; field_simp [Real.pi_pos.ne', hx0.ne', hx_b0.ne']))
    ((inv_szX_sq_integrableOn hb0).const_mul C)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s _ ℓ _ => by
      have hd := hasDerivAt_szPhiLog_ell ℓ hΔ s
      simpa only [szDerivIntegrand, szXLog_eq_szX] using hd))
  have hlog : HasDerivAt (fun ℓ : ℝ => 4 / (3 * π) * ℓ) (4 / (3 * π)) ℓ₀ := by
    simpa using (hasDerivAt_id ℓ₀).const_mul (4 / (3 * π))
  have hcomb := hlog.add (hkey.2.const_mul (2 / (3 * π)))
  refine hcomb.congr_deriv ?_
  rw [integral_neg]
  ring

/-! ### Section 2: Proof of `isl:eq-F-I` (`I < 2`), strict monotonicity, and unique zero -/

/-- Algebraic AM-GM bound on `(0, 1]`: `Δ x / (x² + Δ)^{3/2} ≤ 2 / (3 √3)` for `x > 0`, `Δ > 0`. -/
lemma mul_div_rpow_three_halves_le {x Δ : ℝ} (hx : 0 < x) (hΔ : 0 < Δ) :
    Δ * x / (x ^ 2 + Δ) ^ ((3 : ℝ) / 2) ≤ 2 / (3 * Real.sqrt 3) := by
  have hpos : 0 < x ^ 2 + Δ := by positivity
  have hsq : ((x ^ 2 + Δ) ^ ((3 : ℝ) / 2)) ^ 2 = (x ^ 2 + Δ) ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; norm_num
  have hamgm : 27 / 4 * (Δ * x) ^ 2 ≤ (x ^ 2 + Δ) ^ 3 := by
    have hfact : (x ^ 2 + Δ) ^ 3 - 27 / 4 * (Δ * x) ^ 2 =
        (x ^ 2 - Δ / 2) ^ 2 * (x ^ 2 + 4 * Δ) := by ring
    have hnn : 0 ≤ (x ^ 2 - Δ / 2) ^ 2 * (x ^ 2 + 4 * Δ) := by positivity
    linarith
  have h3 : 0 < 3 * Real.sqrt 3 := by positivity
  have hrp : 0 < (x ^ 2 + Δ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hpos _
  rw [div_le_div_iff₀ hrp h3]
  have hsq_le : (Δ * x * (3 * Real.sqrt 3)) ^ 2 ≤ (2 * (x ^ 2 + Δ) ^ ((3 : ℝ) / 2)) ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hsq]
    linarith
  nlinarith [mul_nonneg (mul_nonneg hΔ.le hx.le) h3.le, hrp]

/-- **`isl:eq-F-I`**: for `b_t > 0` and `Δ > 0`,
`I(b_t, Δ) ≤ 2 / (3 √3) + coth(1) * (1 - b_t / √(b_t² + Δ)) < 2`. -/
theorem szF_I_bound {bt Δ : ℝ} (hbt : 0 < bt) (hΔ : 0 < Δ) :
    ∫ s in Ioi (0 : ℝ), szDerivIntegrand bt Δ s ≤
      2 / (3 * Real.sqrt 3) + (Real.cosh 1 / Real.sinh 1) * (1 - bt / Real.sqrt (bt ^ 2 + Δ)) ∧
    ∫ s in Ioi (0 : ℝ), szDerivIntegrand bt Δ s < 2 := by
  have hint := szDerivIntegrand_integrableOn hbt hΔ.le
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hInt_eq : ∫ s in Ioi (0 : ℝ), szDerivIntegrand bt Δ s =
      (∫ s in Ioc (0 : ℝ) 1, szDerivIntegrand bt Δ s) +
      (∫ s in Ioi (1 : ℝ), szDerivIntegrand bt Δ s) := by
    rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set (by rw [hsplit]; exact subset_union_left))
      (hint.mono_set (by rw [hsplit]; exact subset_union_right))]
  -- Part 1: on `(0, 1]`, integrand `≤ 2 / (3 √3)`
  have hpart1 : ∫ s in Ioc (0 : ℝ) 1, szDerivIntegrand bt Δ s ≤ 2 / (3 * Real.sqrt 3) := by
    have hconst : ∫ _ in Ioc (0 : ℝ) 1, (2 / (3 * Real.sqrt 3) : ℝ) = 2 / (3 * Real.sqrt 3) := by
      simp [Measure.real, Real.volume_Ioc]
    rw [← hconst]
    refine setIntegral_mono_on
      (hint.mono_set (by rw [hsplit]; exact subset_union_left))
      (by simp) measurableSet_Ioc fun s _ => ?_
    unfold szDerivIntegrand
    have hx : 0 < szX bt s := szX_pos hbt s
    have ht : Real.tanh (π * szX bt s) ≤ π * szX bt s := tanh_le_self (by positivity)
    calc Δ * Real.tanh (π * szX bt s) / (π * (szX bt s ^ 2 + Δ) ^ ((3 : ℝ) / 2))
        ≤ Δ * (π * szX bt s) / (π * (szX bt s ^ 2 + Δ) ^ ((3 : ℝ) / 2)) := by
          gcongr
      _ = Δ * szX bt s / (szX bt s ^ 2 + Δ) ^ ((3 : ℝ) / 2) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ 2 / (3 * Real.sqrt 3) := mul_div_rpow_three_halves_le hx hΔ
  -- Part 2: on `(1, ∞)`, `tanh(π x) / π = coth(s) * x'(s) ≤ coth(1) * x'(s)`
  set coth1 : ℝ := Real.cosh 1 / Real.sinh 1 with hcoth1_def
  have hcoth1_pos : 0 < coth1 := div_pos (Real.cosh_pos 1) (Real.sinh_pos_iff.mpr zero_lt_one)
  have hpart2 : ∫ s in Ioi (1 : ℝ), szDerivIntegrand bt Δ s ≤
      coth1 * (1 - bt / Real.sqrt (bt ^ 2 + Δ)) := by
    set ℓ : ℝ := Real.log (Real.sinh (π * bt)) with hℓ_def
    have hbt_eq : btOfLog ℓ = bt := btOfLog_log_sinh hbt
    let G : ℝ → ℝ := fun s => coth1 * (szX bt s / Real.sqrt (szX bt s ^ 2 + Δ))
    have hG_deriv : ∀ s ∈ Ioi (1 : ℝ),
        HasDerivAt G (coth1 * (szDerivIntegrand bt Δ s * Real.tanh s)) s := by
      intro s _
      have hx : 0 < szX bt s := szX_pos hbt s
      have hpos : 0 < szX bt s ^ 2 + Δ := by positivity
      have hxd : HasDerivAt (szX bt) (Real.tanh (π * szX bt s) / π * Real.tanh s) s := by
        have h := hasDerivAt_szXLog_s ℓ s
        simpa only [szXLog_eq_szX, hbt_eq] using h
      have hsqd : HasDerivAt (fun t => Real.sqrt (szX bt t ^ 2 + Δ))
          (szX bt s / Real.sqrt (szX bt s ^ 2 + Δ) *
            (Real.tanh (π * szX bt s) / π * Real.tanh s)) s := by
        have h1 := ((hxd.pow 2).add_const Δ).sqrt hpos.ne'
        refine h1.congr_deriv ?_
        have hsr : Real.sqrt (szX bt s ^ 2 + Δ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
        field_simp [hsr]
      have hq := (hxd.div hsqd (Real.sqrt_pos.mpr hpos).ne').const_mul coth1
      refine hq.congr_deriv ?_
      have hrpow : (szX bt s ^ 2 + Δ) ^ ((3 : ℝ) / 2) =
          (szX bt s ^ 2 + Δ) * Real.sqrt (szX bt s ^ 2 + Δ) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      have hsr : Real.sqrt (szX bt s ^ 2 + Δ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hsq : Real.sqrt (szX bt s ^ 2 + Δ) ^ 2 = szX bt s ^ 2 + Δ := Real.sq_sqrt hpos.le
      unfold szDerivIntegrand
      rw [hrpow]
      field_simp [hsr, hpos.ne', Real.pi_pos.ne']
      rw [hsq]; ring
    have hG_cont : ContinuousWithinAt G (Ici 1) 1 := by
      have hc : Continuous G := by
        dsimp [G]
        have hx : Continuous (szX bt) := by
          unfold szX
          exact (Real.continuous_arsinh.comp (continuous_const.mul Real.continuous_cosh)).div_const π
        exact continuous_const.mul (hx.div ((hx.pow 2).add continuous_const).sqrt
          (fun s => (Real.sqrt_pos.mpr (by positivity)).ne'))
      exact hc.continuousWithinAt
    have hG_top : Tendsto G atTop (𝓝 coth1) := by
      have hx_top : Tendsto (szX bt) atTop atTop :=
        tendsto_atTop_mono (fun s => szX_ge hbt s)
          ((tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const Real.pi_pos)
      have hratio : Tendsto (fun y : ℝ => y / Real.sqrt (y ^ 2 + Δ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun y : ℝ => Real.sqrt (1 + Δ / y ^ 2)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun y : ℝ => Δ / y ^ 2) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          have h1' := ((tendsto_const_nhds (x := (1 : ℝ))).add h0).sqrt
          simpa using h1'
        have h1 := hinv.inv₀ one_ne_zero
        rw [inv_one] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        have hmul : y * Real.sqrt (1 + Δ / y ^ 2) = Real.sqrt (y ^ 2 + Δ) := by
          have h1' : y * Real.sqrt (1 + Δ / y ^ 2) = Real.sqrt (y ^ 2) * Real.sqrt (1 + Δ / y ^ 2) := by
            rw [Real.sqrt_sq hy.le]
          rw [h1', ← Real.sqrt_mul (sq_nonneg y)]
          congr 1; field_simp [hy.ne']
        have hsr : Real.sqrt (1 + Δ / y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        rw [← hmul]
        field_simp [hy.ne', hsr]
      simpa [G] using (hratio.comp hx_top).const_mul coth1
    have hG_nn : ∀ s ∈ Ioi (1 : ℝ), 0 ≤ coth1 * (szDerivIntegrand bt Δ s * Real.tanh s) := by
      intro s hs
      have ht : 0 ≤ Real.tanh s := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith [mem_Ioi.mp hs])) (Real.cosh_pos s).le
      exact mul_nonneg hcoth1_pos.le (mul_nonneg (szDerivIntegrand_nonneg hbt hΔ.le s) ht)
    have hG_int := integrableOn_Ioi_deriv_of_nonneg hG_cont hG_deriv hG_nn hG_top
    have hG_eval := integral_Ioi_of_hasDerivAt_of_nonneg hG_cont hG_deriv hG_nn hG_top
    have hle : ∫ s in Ioi (1 : ℝ), szDerivIntegrand bt Δ s ≤
        ∫ s in Ioi (1 : ℝ), coth1 * (szDerivIntegrand bt Δ s * Real.tanh s) := by
      refine setIntegral_mono_on (hint.mono_set (by rw [hsplit]; exact subset_union_right))
        hG_int measurableSet_Ioi fun s hs => ?_
      have hs1 : (1 : ℝ) < s := hs
      -- `1 ≤ coth(1) * tanh(s)` since `tanh` is strictly increasing on `ℝ`
      have ht_mono : Real.tanh 1 ≤ Real.tanh s := by
        have hm : Monotone Real.tanh := by
          refine monotone_of_deriv_nonneg ?_ ?_
          · intro t
            have h1 : HasDerivAt (fun x => Real.sinh x / Real.cosh x)
                ((Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2) t :=
              (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
            exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun x =>
              Real.tanh_eq_sinh_div_cosh x)).differentiableAt
          · intro t
            have h1 : HasDerivAt (fun x => Real.sinh x / Real.cosh x)
                ((Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2) t :=
              (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
            rw [(h1.congr_of_eventuallyEq (Eventually.of_forall fun x =>
              Real.tanh_eq_sinh_div_cosh x)).deriv]
            have h2 : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
              have := Real.cosh_sq_sub_sinh_sq t; nlinarith
            rw [h2]; positivity
        exact hm hs1.le
      have h1_le : 1 ≤ coth1 * Real.tanh s := by
        have h1 : coth1 * Real.tanh 1 = 1 := by
          dsimp [coth1]; rw [Real.tanh_eq_sinh_div_cosh]
          field_simp [(Real.sinh_pos_iff.mpr zero_lt_one).ne', (Real.cosh_pos 1).ne']
        nlinarith [mul_le_mul_of_nonneg_left ht_mono hcoth1_pos.le]
      have hd_nn := szDerivIntegrand_nonneg hbt hΔ.le s
      nlinarith
    have hx1_ge : bt ≤ szX bt 1 := by
      have hx0 : szX bt 0 = bt := by
        unfold szX; rw [Real.cosh_zero, mul_one, Real.arsinh_sinh]; field_simp [Real.pi_pos.ne']
      calc bt = szX bt 0 := hx0.symm
        _ ≤ szX bt 1 := szX_zero_le hbt 1
    have hratio_ge : bt / Real.sqrt (bt ^ 2 + Δ) ≤ szX bt 1 / Real.sqrt (szX bt 1 ^ 2 + Δ) :=
      div_sqrt_mono hbt hx1_ge hΔ.le le_rfl
    have hG_le : coth1 - G 1 ≤ coth1 * (1 - bt / Real.sqrt (bt ^ 2 + Δ)) := by
      dsimp [G]; nlinarith
    linarith
  have hmain_le : ∫ s in Ioi (0 : ℝ), szDerivIntegrand bt Δ s ≤
      2 / (3 * Real.sqrt 3) + coth1 * (1 - bt / Real.sqrt (bt ^ 2 + Δ)) := by
    linarith
  refine ⟨hmain_le, ?_⟩
  -- Numerical bounds: `2 / (3 √3) < 1 / 2` and `coth(1) < 3 / 2`
  have hnum1 : 2 / (3 * Real.sqrt 3) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hnum2 : coth1 < 3 / 2 := by
    dsimp [coth1]
    rw [div_lt_div_iff₀ (Real.sinh_pos_iff.mpr zero_lt_one) two_pos, Real.cosh_eq, Real.sinh_eq]
    have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have h5 : 5 * Real.exp (-1) < Real.exp 1 := by
      have : 5 < Real.exp 1 * Real.exp 1 := by nlinarith
      nlinarith
    linarith
  have hfrac_le : 1 - bt / Real.sqrt (bt ^ 2 + Δ) ≤ 1 := by
    have : 0 ≤ bt / Real.sqrt (bt ^ 2 + Δ) := by positivity
    linarith
  have hfrac_nn : 0 ≤ 1 - bt / Real.sqrt (bt ^ 2 + Δ) := by
    have : bt / Real.sqrt (bt ^ 2 + Δ) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      exact Real.le_sqrt_of_sq_le (by linarith)
    linarith
  have hc2 : coth1 * (1 - bt / Real.sqrt (bt ^ 2 + Δ)) < 3 / 2 := by
    calc coth1 * (1 - bt / Real.sqrt (bt ^ 2 + Δ))
        ≤ coth1 * 1 := mul_le_mul_of_nonneg_left hfrac_le hcoth1_pos.le
      _ < 3 / 2 := by linarith
  linarith

/-- For each fixed `Δ ≥ 0`, `b_t ↦ szC1 b_t Δ` is strictly increasing on `(0, ∞)` (`isl:F3`(1)). -/
theorem szC1_strictMonoOn {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    StrictMonoOn (fun bt : ℝ => szC1 bt Δ) (Ioi 0) := by
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · intro b1 hb1 b2 hb2 hlt
    dsimp only
    rw [szC1_zero hb1, szC1_zero hb2]
    have h1 : Real.log (Real.sinh (π * b1)) < Real.log (Real.sinh (π * b2)) :=
      Real.log_lt_log (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hb1))
        (Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hlt Real.pi_pos))
    exact mul_lt_mul_of_pos_left h1 (by positivity)
  · have hlog_mono : StrictMono (fun ℓ : ℝ => szC1Log ℓ Δ) := by
      refine strictMono_of_deriv_pos fun ℓ => ?_
      rw [(hasDerivAt_szC1Log ℓ hΔ_pos).deriv]
      have hI := (szF_I_bound (btOfLog_pos ℓ) hΔ_pos).2
      exact div_pos (by linarith) (by positivity)
    intro b1 hb1 b2 hb2 hlt
    dsimp only
    rw [← szC1Log_log_sinh hb1, ← szC1Log_log_sinh hb2]
    exact hlog_mono (Real.log_lt_log (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hb1))
      (Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hlt Real.pi_pos)))

/-- For each fixed `Δ ≥ 0`, `b_t ↦ szC1 b_t Δ` is continuous on `(0, ∞)`. -/
theorem szC1_continuousOn {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ContinuousOn (fun bt : ℝ => szC1 bt Δ) (Ioi 0) := by
  have hlog_sinh : ∀ bt : ℝ, 0 < bt → ContinuousAt (fun b : ℝ => Real.log (Real.sinh (π * b))) bt := by
    intro bt hbt
    have h1 : ContinuousAt (fun b : ℝ => Real.sinh (π * b)) bt :=
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousAt
    exact ContinuousAt.comp (g := Real.log) (f := fun b : ℝ => Real.sinh (π * b))
      (Real.continuousAt_log (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hbt)).ne') h1
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · intro bt hbt
    have hc : ContinuousAt (fun b : ℝ => 4 / (3 * π) * Real.log (Real.sinh (π * b))) bt :=
      continuousAt_const.mul (hlog_sinh bt hbt)
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (szC1_zero hbt)
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact szC1_zero hb
  · have hc_log : Continuous (fun ℓ : ℝ => szC1Log ℓ Δ) :=
      continuous_iff_continuousAt.mpr fun ℓ => (hasDerivAt_szC1Log ℓ hΔ_pos).continuousAt
    intro bt hbt
    have hcomp : ContinuousAt (fun b : ℝ => szC1Log (Real.log (Real.sinh (π * b))) Δ) bt :=
      hc_log.continuousAt.comp (hlog_sinh bt hbt)
    refine hcomp.continuousWithinAt.congr_of_eventuallyEq ?_ (szC1Log_log_sinh hbt Δ).symm
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (szC1Log_log_sinh hb Δ).symm

/-- `szC1 b_t Δ → -∞` as `b_t → 0+` (`isl:F3`(1), via `isl:eq-F23`). -/
theorem szC1_tendsto_zero_right {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Tendsto (fun bt : ℝ => szC1 bt Δ) (𝓝[>] 0) atBot := by
  have hlog : Tendsto (fun bt : ℝ => 2 / (3 * π) * Real.log (Real.sinh (π * bt)) + 2 / 3 * Real.sqrt Δ)
      (𝓝[>] 0) atBot := by
    have hsinh : Tendsto (fun bt : ℝ => Real.sinh (π * bt)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun bt : ℝ => Real.sinh (π * bt)) :=
          Real.continuous_sinh.comp (continuous_const.mul continuous_id)
        have ht := hc.tendsto 0
        simp only [mul_zero, Real.sinh_zero] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with bt hbt
        exact Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hbt)
    have h1 : Tendsto (fun bt : ℝ => Real.log (Real.sinh (π * bt))) (𝓝[>] 0) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp hsinh
    exact (h1.const_mul_atBot (by positivity)).atBot_add tendsto_const_nhds
  refine tendsto_atBot_mono' (𝓝[>] 0) ?_ hlog
  filter_upwards [Ioo_mem_nhdsGT xiStar_pos] with bt hbt
  have hσ : Real.sinh (π * bt) ≤ 1 := by
    rw [← sinh_pi_mul_xiStar]
    exact Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hbt.2.le Real.pi_pos.le)
  exact szC1_le_tip hbt.1 hσ hΔ

/-- `szC1 b_t Δ → +∞` as `b_t → +∞` (`isl:F3`(1)). -/
theorem szC1_tendsto_atTop {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Tendsto (fun bt : ℝ => szC1 bt Δ) atTop atTop := by
  have hlog : Tendsto (fun bt : ℝ => 4 / (3 * π) * Real.log (Real.sinh (π * bt))) atTop atTop := by
    have hsinh : Tendsto (fun bt : ℝ => Real.sinh (π * bt)) atTop atTop := by
      have hexp : Tendsto (fun bt : ℝ => Real.exp (π * bt) / 2 - 1) atTop atTop := by
        have h1 : Tendsto (fun bt : ℝ => Real.exp (π * bt)) atTop atTop :=
          Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)
        exact (h1.atTop_div_const two_pos).atTop_add tendsto_const_nhds
      refine tendsto_atTop_mono' atTop ?_ hexp
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with bt hbt
      rw [Real.sinh_eq]
      have hneg : Real.exp (-(π * bt)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      linarith
    exact (Real.tendsto_log_atTop.comp hsinh).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with bt hbt
  rw [szC1_eq]
  have hnn : 0 ≤ ∫ s in Ioi (0 : ℝ), szPhi bt Δ s :=
    setIntegral_nonneg measurableSet_Ioi fun s _ => szPhi_nonneg hbt hΔ s
  have : 0 ≤ 2 / (3 * π) * ∫ s in Ioi (0 : ℝ), szPhi bt Δ s := by positivity
  linarith

/-- **`isl:F3`(1) (unique equilibrium tip `b_eq(Δ) > 0`):**
for every `Δ ≥ 0`, there is a unique `b_t > 0` with `szC1 b_t Δ = 0`. -/
theorem szC1_exists_unique_zero {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃! bt : ℝ, 0 < bt ∧ szC1 bt Δ = 0 := by
  obtain ⟨b_lo, hb_lo_pos, hb_lo_neg⟩ : ∃ b : ℝ, 0 < b ∧ szC1 b Δ < 0 := by
    have hev : ∀ᶠ b in 𝓝[>] (0 : ℝ), szC1 b Δ < 0 :=
      (szC1_tendsto_zero_right hΔ).eventually (Iio_mem_atBot 0)
    have hmem : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b ∧ szC1 b Δ < 0 :=
      Filter.Eventually.and self_mem_nhdsWithin hev
    exact hmem.exists
  obtain ⟨b_hi, hb_hi_gt, hb_hi_pos⟩ : ∃ b : ℝ, b_lo < b ∧ 0 < szC1 b Δ := by
    have hev : ∀ᶠ b in atTop, b_lo < b ∧ 0 < szC1 b Δ :=
      (eventually_gt_atTop b_lo).and ((szC1_tendsto_atTop hΔ).eventually (Ioi_mem_atTop 0))
    exact hev.exists
  have hsub : Icc b_lo b_hi ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hb_lo_pos hx.1
  have hivt := intermediate_value_Icc hb_hi_gt.le ((szC1_continuousOn hΔ).mono hsub)
  obtain ⟨bt, hbt_mem, hbt_zero⟩ := hivt ⟨hb_lo_neg.le, hb_hi_pos.le⟩
  refine ⟨bt, ⟨hsub hbt_mem, hbt_zero⟩, ?_⟩
  rintro b' ⟨hb'_pos, hb'_zero⟩
  exact (szC1_strictMonoOn hΔ).injOn hb'_pos (hsub hbt_mem) (hb'_zero.trans hbt_zero.symm)

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szF_I_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms szF_I_bound

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szC1_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms szC1_strictMonoOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.szC1_exists_unique_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms szC1_exists_unique_zero

end FormalResearch.ModularBootstrap.Spin.SpinZ
