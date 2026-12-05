module

public import FormalResearch.ModularBootstrap.Spin.SpinZK1Growth
public import FormalResearch.ModularBootstrap.Spin.SpinZSlitL1

/-!
# SPIN-Z: weighted slit `L¹` bound `eq:K15` in witness form (`spinnotes:K1`(3))

Paper II, `CFT/modular_bootstrap/paper/spinning_integer_exact_slope.tex`, Lemma K.1
(`spinnotes:K1`) item (3), equation `eq:K15`, equation `eq:K5`, and the witness remark after the
proof of K.1(3); `SPINZ_PARTL_PLAN.md` §6 ("K15/H18 by witnesses") and §7 ("K15").

1. **Cauchy estimate on the full holomorphy disc `|w q| < 1`:**
   * `P4Data.differentiableOn_P_of_mul_lt_one`, `P4Data.hasSum_multCoeff_of_mul_lt_one`, and
     `P4Data.norm_multCoeff_mul_cauchy_disc`: for any `S : P4Data` and any radius `ρ > 0` with
     `ρ * ‖S.w‖ < 1` (notably the second radius `ρ_x = exp(Re e_a(-i v) / 2)`, which exceeds
     `2 / (1 + ‖S.w‖)`), `S.P` is holomorphic on `closedBall 0 ρ`, giving
     `‖multCoeff (a * Δ) S.P n‖ ≤ ρ⁻¹ ^ n * exp(a * M)` for any upper bound `M` of
     `Re (Δ * S.P (ρ e^{i θ}))` (valid for all `0 ≤ Δ`, including `Δ = 0`, without division by `Δ`).

2. **Slit coordinates, `eq:K5`, and second-radius bounds:**
   * `slitV bt x = √(sinh(π x)² - aOfBt bt) / cosh(π x)` (inverse of `slitX (aOfBt bt)` on `(bt, ∞)`),
     `slitFx Δ x u = 4 π (√(x² + Δ + u / 2) - √(x² + Δ))`, and the exact quadratic trial-radius
     identity `eq:K5` (`slitFx_add_mul_log_trial`).
   * Uniform comparison `1 + slitX 1 v ≤ C_comp (1 + slitX A v)` for `bt ∈ [bt_lo, bt_hi]`,
     uniform slit lower bound `c_e / (1 + x)² ≤ Re e_a(-i v)`, slit Wiener bound
     `(p4Slit v).W ≤ C_W (1 + slitX 1 v)`, and the second-radius bound
     `Re (P_4(ρ_x e^{i θ}; -i v)) ≤ C_1 (1 + x)²` at `ρ_x = exp(Re e_a(-i v) / 2)`.

3. **Envelope and telescoping `O(a)` sum:**
   * Pointwise envelope `g_n(x) ≤ min 1 ((M_1 a / n)²) + min 1 (M_2 / n⁴)` for `n ≥ 1` (and
     `g_0(x) ≤ 1`), using `m_0 = 1 ⇒ S(x) ≥ -f_x(u_0)` for the raw witness `S` (never claiming
     `mbar_0 = 1` for the normalised coefficients `exp(-a H) m_n`).
   * Elementary telescoping sum bound `∑' n, (1 + √(n / a)) * B_n ≤ C_sum * a` using
     `1 / (m + 1)² ≤ 1 / m - 1 / (m + 1)` and `1 / ((m + 1) √(m + 1)) ≤ 2 (1 / √m - 1 / √(m + 1))`.

4. **Witness-form `eq:K15` via `spinZ_eqF29` and Tonelli:**
   * `spinZ_eqK15_witness`: unnormalised witness theorem (`O((1 + √(k/a)) a² M[Φ])`, sharper than
     the `a³` display in `eq:K15`).
   * `spinZ_eqK15_norm_witness`: normalised coefficients `exp(-a H) m_n` with any measurable total
     scaled `H` (reduces to `spinZ_eqK15_witness` via `S_raw = S + Re H`, never claiming
     `mbar_0 = 1`).
   * `spinZ_eqK15_of_admissibleCauchy`: from an `ε`-admissible Cauchy witness on `|w q| < 1`
     (`IsP4SlitCauchyWitness`, allowing arbitrary `ε > 0`, no attaining radius required).
   * `spinZ_eqK15_of_trial` & `spinZ_eqK15_of_trial_a3`: directly from `IsSlitMajTrial (p4Fam Δ) κ Δ Tm`
     (the exact predicate of `SpinZEnclosures.k1_slit`).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: Cauchy estimate and power series on the full holomorphy disc `|w q| < 1` -/

/-- `S.P` is holomorphic on `Metric.ball 0 R` whenever `R * ‖S.w‖ < 1` (`spinnotes:K1`(3)). -/
theorem P4Data.differentiableOn_P_of_mul_lt_one (S : P4Data) {R : ℝ}
    (hRw : R * ‖S.w‖ < 1) :
    DifferentiableOn ℂ S.P (Metric.ball 0 R) := by
  intro q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  have hqw : ‖S.w * q‖ < 1 := by
    rw [norm_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_right hq.le (norm_nonneg S.w)).trans_lt hRw
  exact (S.differentiableAt_P hqw).differentiableWithinAt

/-- Power-series expansion of `exp((a * Δ) * S.P q)` on the full holomorphy disc `‖S.w * q‖ < 1`
via `hasSum_multCoeff_ball` and `P4Data.differentiableAt_P`. -/
theorem P4Data.hasSum_multCoeff_of_mul_lt_one (S : P4Data) (a Δ : ℝ) {q : ℂ}
    (hqw : ‖S.w * q‖ < 1) :
    HasSum (fun n : ℕ => multCoeff (a * Δ) S.P n * q ^ n)
      (Complex.exp (((a * Δ : ℝ) : ℂ) * S.P q)) := by
  by_cases hw0 : ‖S.w‖ = 0
  · set R : ℝ := ‖q‖ + 1
    have hR : 0 < R := by dsimp [R]; linarith [norm_nonneg q]
    have hRw : R * ‖S.w‖ < 1 := by rw [hw0, mul_zero]; exact one_pos
    exact hasSum_multCoeff_ball hR (S.differentiableOn_P_of_mul_lt_one hRw)
      (by simp [R, Metric.mem_ball, dist_zero_right])
  · have hw_pos : 0 < ‖S.w‖ := lt_of_le_of_ne (norm_nonneg S.w) (Ne.symm hw0)
    have hq_lt : ‖q‖ < ‖S.w‖⁻¹ := by
      rw [norm_mul, mul_comm] at hqw
      rw [← one_div, lt_div_iff₀ hw_pos]
      exact hqw
    set R : ℝ := (‖q‖ + ‖S.w‖⁻¹) / 2
    have hR : 0 < R := by dsimp [R]; linarith [norm_nonneg q, inv_pos.mpr hw_pos]
    have hRw : R * ‖S.w‖ < 1 := by
      have h1 : R < 1 / ‖S.w‖ := by rw [one_div]; dsimp [R]; linarith
      exact (lt_div_iff₀ hw_pos).mp h1
    have hq_ball : q ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
    exact hasSum_multCoeff_ball hR (S.differentiableOn_P_of_mul_lt_one hRw) hq_ball

/-- **Cauchy estimate on the full holomorphy disc `|w q| < 1`** (`spinnotes:K1`(3), `isl:eq-H4`):
for any `S : P4Data`, `a ≥ 0`, `Δ : ℝ`, any radius `ρ > 0` with `ρ * ‖S.w‖ < 1`, and any real `M`
bounding `Re (Δ * S.P (ρ e^{i θ}))` for all `θ : ℝ`:
`‖multCoeff (a * Δ) S.P n‖ ≤ ρ⁻¹ ^ n * Real.exp (a * M)`.
Valid for all `Δ` (including `Δ = 0`) without dividing by `Δ`. -/
theorem P4Data.norm_multCoeff_mul_cauchy_disc (S : P4Data) {a Δ ρ M : ℝ}
    (ha : 0 ≤ a) (hρ : 0 < ρ) (hρw : ρ * ‖S.w‖ < 1)
    (hM : ∀ θ : ℝ, ((Δ : ℂ) * S.P ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re ≤ M)
    (n : ℕ) :
    ‖multCoeff (a * Δ) S.P n‖ ≤ ρ⁻¹ ^ n * Real.exp (a * M) := by
  have hdiff_cl : DiffContOnCl ℂ (fun q => Complex.exp (((a * Δ : ℝ) : ℂ) * S.P q))
      (Metric.ball 0 ρ) := by
    have hdiff_closed : DifferentiableOn ℂ (fun q => Complex.exp (((a * Δ : ℝ) : ℂ) * S.P q))
        (closure (Metric.ball (0 : ℂ) ρ)) := by
      rw [closure_ball (0 : ℂ) hρ.ne']
      intro q hq
      rw [Metric.mem_closedBall, dist_zero_right] at hq
      have hqw : ‖S.w * q‖ < 1 := by
        rw [norm_mul, mul_comm]
        exact (mul_le_mul_of_nonneg_right hq (norm_nonneg S.w)).trans_lt hρw
      exact (((S.differentiableAt_P hqw).const_mul _).cexp).differentiableWithinAt
    exact hdiff_closed.diffContOnCl
  have hC_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) ρ,
      ‖Complex.exp (((a * Δ : ℝ) : ℂ) * S.P z)‖ ≤ Real.exp (a * M) := by
    intro z hz
    have hzn : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz_polar : z = (ρ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) := by
      rw [← hzn, Complex.norm_mul_exp_arg_mul_I]
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (((a * Δ : ℝ) : ℂ) * S.P z).re = a * ((Δ : ℂ) * S.P z).re := by
      rw [Complex.ofReal_mul, mul_assoc, Complex.re_ofReal_mul]
    rw [hre, hz_polar]
    exact mul_le_mul_of_nonneg_left (hM z.arg) ha
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ hdiff_cl hC_sphere
  unfold multCoeff
  rw [norm_div]
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hfacC : ‖(n.factorial : ℂ)‖ = n.factorial := by simp
  rw [hfacC, div_le_iff₀ hfac]
  calc ‖iteratedDeriv n (fun q => Complex.exp (((a * Δ : ℝ) : ℂ) * S.P q)) 0‖
      ≤ n.factorial * Real.exp (a * M) / ρ ^ n := hC
    _ = ρ⁻¹ ^ n * Real.exp (a * M) * n.factorial := by rw [inv_pow]; field_simp

/-- At `n = 0`, the raw multiplier coefficient of any `S : P4Data` is `1` (`S.P 0 = 0`). -/
lemma P4Data.multCoeff_zero (S : P4Data) (c : ℝ) : multCoeff c S.P 0 = 1 := by
  unfold multCoeff P4Data.P
  simp

/-! ### Section 2: Slit coordinates, `eq:K5`, and second-radius bounds -/

/-- Inverse slit chart `v(x; b_t) = √(sinh(π x)² - A) / cosh(π x)` on `x > b_t`
(`A = aOfBt bt = sinh²(π b_t)`). -/
noncomputable def slitV (bt x : ℝ) : ℝ :=
  Real.sqrt (Real.sinh (π * x) ^ 2 - aOfBt bt) / Real.cosh (π * x)

/-- Relative slit Cardy shift `f_x(u) = 4 π (√(x² + Δ + u / 2) - √(x² + Δ))` (`eq:K5`, `eq:K15`). -/
noncomputable def slitFx (Δ x u : ℝ) : ℝ :=
  4 * π * (Real.sqrt (x ^ 2 + Δ + u / 2) - Real.sqrt (x ^ 2 + Δ))

/-- The `P_4`-multiplied slice evaluated on the upper slit edge `x > b_t` (`spinnotes:K1`(3)):
`F^{(M_4, k)}_{Φ, j}(x + i 0^+) = ∑' n, m_n(-i v(x)) H^{(8, N, μ)}_{Φ, j + k + n}(x)`. -/
noncomputable def p4SlitSlice (bt a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (x : ℝ) : ℂ :=
  let Δ : ℝ := (j : ℝ) / (2 * a)
  multSlice a Φ N μ j k (multCoeff (a * Δ) (p4Slit (slitV bt x)).P) (x : ℂ)

lemma slitV_mem_Ioo {bt x : ℝ} (hbt : 0 < bt) (hx : bt < x) : slitV bt x ∈ Ioo (0 : ℝ) 1 := by
  have hA : aOfBt bt = Real.sinh (π * bt) ^ 2 := rfl
  have hS_lt : Real.sinh (π * bt) < Real.sinh (π * x) :=
    Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hx Real.pi_pos)
  have hS_pos : 0 < Real.sinh (π * bt) := Real.sinh_pos_iff.mpr (by positivity)
  have hr_pos : 0 < Real.sinh (π * x) ^ 2 - aOfBt bt := by rw [hA]; nlinarith
  have hC_pos : 0 < Real.cosh (π * x) := Real.cosh_pos _
  refine ⟨div_pos (Real.sqrt_pos.mpr hr_pos) hC_pos, ?_⟩
  unfold slitV
  rw [div_lt_one hC_pos]
  have hC2 : Real.cosh (π * x) ^ 2 = 1 + Real.sinh (π * x) ^ 2 := by rw [Real.cosh_sq]; ring
  have hlt : Real.sinh (π * x) ^ 2 - aOfBt bt < Real.cosh (π * x) ^ 2 := by
    have hAnn : 0 ≤ aOfBt bt := by rw [hA]; positivity
    linarith
  have := Real.sqrt_lt_sqrt hr_pos.le hlt
  rwa [Real.sqrt_sq hC_pos.le] at this

lemma slitX_slitV {bt x : ℝ} (hbt : 0 < bt) (hx : bt < x) :
    slitX (aOfBt bt) (slitV bt x) = x := by
  set A := aOfBt bt with hA_def
  have hA_pos : 0 < A := aOfBt_pos hbt
  have hx_pos : 0 < x := hbt.trans hx
  have hS_lt : Real.sinh (π * bt) < Real.sinh (π * x) :=
    Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hx Real.pi_pos)
  have hS_pos : 0 < Real.sinh (π * x) := Real.sinh_pos_iff.mpr (by positivity)
  have hr_pos : 0 < Real.sinh (π * x) ^ 2 - A := by
    have hsb : 0 < Real.sinh (π * bt) := Real.sinh_pos_iff.mpr (by positivity)
    unfold aOfBt at hA_def; rw [hA_def]; nlinarith
  have hC_pos : 0 < Real.cosh (π * x) := Real.cosh_pos _
  have hC2 : Real.cosh (π * x) ^ 2 = 1 + Real.sinh (π * x) ^ 2 := by rw [Real.cosh_sq]; ring
  set v := slitV bt x with hv_def
  have hv2 : v ^ 2 = (Real.sinh (π * x) ^ 2 - A) / Real.cosh (π * x) ^ 2 := by
    rw [hv_def]; unfold slitV; rw [div_pow, Real.sq_sqrt hr_pos.le]
  have h1v2 : 1 - v ^ 2 = (1 + A) / Real.cosh (π * x) ^ 2 := by
    rw [hv2, hC2]; field_simp [hC_pos.ne']; ring
  have hAv2 : A + v ^ 2 = (1 + A) * Real.sinh (π * x) ^ 2 / Real.cosh (π * x) ^ 2 := by
    rw [hv2, hC2]; field_simp [hC_pos.ne']; ring
  have hquot : (A + v ^ 2) / (1 - v ^ 2) = Real.sinh (π * x) ^ 2 := by
    rw [hAv2, h1v2]; field_simp [hC_pos.ne', (show (1 + A) ≠ 0 by linarith)]
  unfold slitX
  rw [hquot, Real.sqrt_sq hS_pos.le, Real.arsinh_sinh]
  field_simp [Real.pi_pos.ne']

lemma slitV_slitX {bt v : ℝ} (hbt : 0 < bt) (hv : v ∈ Ioo (0 : ℝ) 1) :
    slitV bt (slitX (aOfBt bt) v) = v := by
  set A := aOfBt bt
  have hA_pos : 0 < A := aOfBt_pos hbt
  have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hsh2 : Real.sinh (π * slitX A v) ^ 2 = (A + v ^ 2) / (1 - v ^ 2) := by
    rw [sinh_slitX, Real.sq_sqrt (by positivity)]
  have hch2 : Real.cosh (π * slitX A v) ^ 2 = (1 + A) / (1 - v ^ 2) := by
    rw [Real.cosh_sq, hsh2]; field_simp [h1mv2.ne']; ring
  have hdiff : Real.sinh (π * slitX A v) ^ 2 - A = v ^ 2 * ((1 + A) / (1 - v ^ 2)) := by
    rw [hsh2]; field_simp [h1mv2.ne']; ring
  have hch_eq : Real.cosh (π * slitX A v) = Real.sqrt ((1 + A) / (1 - v ^ 2)) := by
    have h1 := congrArg Real.sqrt hch2
    rwa [Real.sqrt_sq (Real.cosh_pos _).le] at h1
  unfold slitV
  rw [hdiff, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv.1.le, hch_eq]
  exact mul_div_cancel_right₀ v (Real.sqrt_pos.mpr (by positivity)).ne'

lemma slitV_continuousOn (bt : ℝ) : ContinuousOn (slitV bt) (Ioi bt) := by
  unfold slitV
  refine ContinuousOn.div ?_ (by fun_prop) (fun x _ => (Real.cosh_pos _).ne')
  exact Continuous.continuousOn (by fun_prop)

lemma slitFx_mono {Δ x u₁ u₂ : ℝ} (hle : u₁ ≤ u₂) :
    slitFx Δ x u₁ ≤ slitFx Δ x u₂ := by
  unfold slitFx
  have hsq : Real.sqrt (x ^ 2 + Δ + u₁ / 2) ≤ Real.sqrt (x ^ 2 + Δ + u₂ / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.pi_pos]

/-- **Exact quadratic trial-radius identity `eq:K5`** (`spinning_integer_exact_slope.tex`):
with `y = √(x² + Δ) > 0`, `t = √(x² + Δ + u / 2) - y ≥ 0`, and `ρ = exp(-π / (y + t))`:
`f_x(u) + u * log ρ = 2 π t² / (y + t)`. -/
theorem eq_K5_trial_identity {Δ x u : ℝ} (hΔ : 0 ≤ Δ) (hu : 0 ≤ u) (hy_pos : 0 < Real.sqrt (x ^ 2 + Δ)) :
    let y : ℝ := Real.sqrt (x ^ 2 + Δ)
    let t : ℝ := Real.sqrt (x ^ 2 + Δ + u / 2) - y
    slitFx Δ x u + u * Real.log (Real.exp (-π / (y + t))) = 2 * π * t ^ 2 / (y + t) := by
  intro y t
  have hyt_eq : y + t = Real.sqrt (x ^ 2 + Δ + u / 2) := by dsimp [t]; ring
  have hyt_pos : 0 < y + t := by
    rw [hyt_eq]
    exact lt_of_lt_of_le hy_pos (Real.sqrt_le_sqrt (by linarith))
  have hy2 : y ^ 2 = x ^ 2 + Δ := Real.sq_sqrt (by positivity)
  have hyt2 : (y + t) ^ 2 = x ^ 2 + Δ + u / 2 := by
    rw [hyt_eq]; exact Real.sq_sqrt (by positivity)
  have hu_eq : u = 2 * (2 * y * t + t ^ 2) := by linarith
  have hfx_eq : slitFx Δ x u = 4 * π * t := by rfl
  rw [Real.log_exp, hfx_eq, hu_eq]
  field_simp [hyt_pos.ne']
  ring

/-- Uniform upper comparison between reference slit coordinate `x₀ = slitX 1 v` and shifted slit
coordinate `x = slitX A v` for `bt ≥ bt_lo > 0`:
`1 + slitX 1 v ≤ C_comp * (1 + slitX (aOfBt bt) v)`. -/
lemma one_add_slitX_one_le {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C_comp : ℝ, 1 ≤ C_comp ∧ ∀ {bt : ℝ}, bt_lo ≤ bt → ∀ v ∈ Ioo (0 : ℝ) 1,
      1 + slitX 1 v ≤ C_comp * (1 + slitX (aOfBt bt) v) := by
  set A_lo : ℝ := aOfBt bt_lo with hAlo_def
  have hAlo_pos : 0 < A_lo := aOfBt_pos hlo
  set K : ℝ := Real.sqrt (max 1 (1 / A_lo)) with hK_def
  have hK1 : 1 ≤ K := by rw [hK_def, Real.one_le_sqrt]; exact le_max_left _ _
  set shift : ℝ := Real.log (2 * K) with hshift_def
  have hshift_nn : 0 ≤ shift := Real.log_nonneg (by linarith)
  have hcosh_ge : K ≤ Real.cosh shift := by
    rw [Real.cosh_eq, hshift_def, Real.exp_log (by linarith), Real.exp_neg,
      Real.exp_log (by linarith)]
    have hinv_nn : 0 ≤ (2 * K)⁻¹ := by positivity
    linarith
  refine ⟨1 + shift / π, by linarith [div_nonneg hshift_nn Real.pi_pos.le], fun {bt} hbt v hv => ?_⟩
  set A : ℝ := aOfBt bt
  have hA_ge : A_lo ≤ A := by
    unfold A aOfBt
    have h1 : Real.sinh (π * bt_lo) ≤ Real.sinh (π * bt) :=
      Real.sinh_strictMono.monotone (mul_le_mul_of_nonneg_left hbt Real.pi_pos.le)
    exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by positivity)) h1 2
  have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hsh0 : Real.sinh (π * slitX 1 v) = Real.sqrt ((1 + v ^ 2) / (1 - v ^ 2)) := sinh_slitX
  have hshA : Real.sinh (π * slitX A v) = Real.sqrt ((A + v ^ 2) / (1 - v ^ 2)) := sinh_slitX
  have hshA_nn : 0 ≤ Real.sinh (π * slitX A v) := by rw [hshA]; positivity
  have hnum_le : 1 + v ^ 2 ≤ max 1 (1 / A_lo) * (A + v ^ 2) := by
    have h1 : 1 ≤ max 1 (1 / A_lo) * A := by
      have hdiv : 1 / A_lo ≤ max 1 (1 / A_lo) := le_max_right _ _
      calc (1 : ℝ) = (1 / A_lo) * A_lo := by field_simp [hAlo_pos.ne']
        _ ≤ max 1 (1 / A_lo) * A := mul_le_mul hdiv hA_ge hAlo_pos.le (by positivity)
    have h2 : v ^ 2 ≤ max 1 (1 / A_lo) * v ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg v) (le_max_left _ _)
    linarith
  have hsh_le : Real.sinh (π * slitX 1 v) ≤ K * Real.sinh (π * slitX A v) := by
    rw [hsh0, hshA, hK_def, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hnum_le h1mv2.le
  have hsh_shift : K * Real.sinh (π * slitX A v) ≤ Real.sinh (π * slitX A v + shift) := by
    rw [Real.sinh_add]
    have hch_nn : 0 ≤ Real.cosh (π * slitX A v) := (Real.cosh_pos _).le
    have hshs_nn : 0 ≤ Real.sinh shift := Real.sinh_nonneg_iff.mpr hshift_nn
    nlinarith
  have hpi_le : π * slitX 1 v ≤ π * slitX A v + shift :=
    Real.sinh_strictMono.le_iff_le.mp (hsh_le.trans hsh_shift)
  have hx0_le : slitX 1 v ≤ slitX A v + shift / π := by
    have h1 := (div_le_div_of_nonneg_right hpi_le Real.pi_pos.le)
    have h2 : π * slitX 1 v / π = slitX 1 v := mul_div_cancel_left₀ _ Real.pi_ne_zero
    have h3 : (π * slitX A v + shift) / π = slitX A v + shift / π := by
      rw [add_div, mul_div_cancel_left₀ _ Real.pi_ne_zero]
    rwa [h2, h3] at h1
  have hxA_nn : 0 ≤ slitX A v := by
    unfold slitX
    exact div_nonneg (Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _)) Real.pi_pos.le
  nlinarith [div_nonneg hshift_nn Real.pi_pos.le]

/-- Uniform lower bound `c_e0 / (1 + slitX 1 v)² ≤ Re e_a(-i v)` for all `v ∈ [0, 1)`. -/
lemma eaHat_slit_re_lower (hk : K1PosHyp) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ v ∈ Ico (0 : ℝ) 1,
      c0 / (1 + slitX 1 v) ^ 2 ≤ (eaHat (-Complex.I * (v : ℂ))).re := by
  obtain ⟨c_s, hc_s_pos, hc_s⟩ := hk.2.1
  set S6 : ℝ := Real.sinh (6 * π) with hS6_def
  have hS6_gt1 : 1 < S6 := by
    have h6 : 1 < 6 * π := by nlinarith [Real.pi_gt_three]
    have hsh : 1 < Real.sinh 1 := by
      rw [Real.sinh_eq]
      have h1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
      linarith
    exact hsh.trans (Real.sinh_strictMono h6)
  set v_cap : ℝ := 1 - 1 / (2 * S6 ^ 2) with hv_cap_def
  have hv_cap_lt1 : v_cap < 1 := by
    rw [hv_cap_def]; linarith [show (0 : ℝ) < 1 / (2 * S6 ^ 2) by positivity]
  have hv_cap_nn : 0 ≤ v_cap := by
    rw [hv_cap_def]
    have : 1 / (2 * S6 ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith
  have hcont_ea : Continuous (fun t : ℝ => (eaHat (-Complex.I * (t : ℂ))).re) :=
    Complex.continuous_re.comp
      (eaHat_continuousOn.comp_continuous (continuous_const.mul Complex.continuous_ofReal)
        (fun t => by simp))
  obtain ⟨v_min, hv_min_mem, hv_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hv_cap_nn) hcont_ea.continuousOn
  set m₀ : ℝ := (eaHat (-Complex.I * (v_min : ℂ))).re with hm₀_def
  have hm₀_pos : 0 < m₀ := by
    rw [hm₀_def]
    refine eaHat_imag_re_pos hk ?_
    rw [abs_of_nonneg hv_min_mem.1]
    linarith [hv_min_mem.2, hv_cap_lt1]
  refine ⟨min m₀ c_s, lt_min hm₀_pos hc_s_pos, fun v hv => ?_⟩
  have hx_nn : 0 ≤ slitX 1 v := by
    unfold slitX; exact div_nonneg (Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _)) Real.pi_pos.le
  by_cases hx6 : 6 ≤ slitX 1 v
  · have h1 := hc_s v hv hx6
    have hEq : eaHat (-Complex.I * (v : ℂ)) = eaOf (-Complex.I * (v : ℂ)) (slitFStar v) := by
      unfold eaHat; rw [FStarHat_slit_Ico hv.1 hv.2]
    rw [hEq]
    calc min m₀ c_s / (1 + slitX 1 v) ^ 2
        ≤ c_s / (1 + slitX 1 v) ^ 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ c_s / slitX 1 v ^ 2 :=
          div_le_div_of_nonneg_left hc_s_pos.le (by positivity)
            (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      _ ≤ (eaOf (-Complex.I * (v : ℂ)) (slitFStar v)).re := h1
  · push Not at hx6
    have hv_le_cap : v ≤ v_cap := by
      have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
      have hsh_lt : Real.sinh (π * slitX 1 v) ≤ S6 :=
        Real.sinh_strictMono.monotone (by nlinarith [Real.pi_pos])
      have hsh_eq : Real.sinh (π * slitX 1 v) ^ 2 = (1 + v ^ 2) / (1 - v ^ 2) := by
        rw [sinh_slitX, Real.sq_sqrt (by positivity)]
      have hsq_le : (1 + v ^ 2) / (1 - v ^ 2) ≤ S6 ^ 2 := by
        rw [← hsh_eq]
        exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (by positivity)) hsh_lt 2
      have h1 : 1 ≤ S6 ^ 2 * (1 - v ^ 2) := by
        have := (div_le_iff₀ h1mv2).mp hsq_le; nlinarith
      have h2 : 1 - v ^ 2 ≤ 2 * (1 - v) := by nlinarith [hv.1]
      have hS6_sq : 0 < 2 * S6 ^ 2 := by positivity
      have h3 : 1 / (2 * S6 ^ 2) ≤ 1 - v := by
        rw [div_le_iff₀ hS6_sq]
        have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg S6))
        linarith
      rw [hv_cap_def]; linarith
    have hm_le : m₀ ≤ (eaHat (-Complex.I * (v : ℂ))).re := hv_min ⟨hv.1, hv_le_cap⟩
    have hden1 : 1 ≤ (1 + slitX 1 v) ^ 2 := by nlinarith
    calc min m₀ c_s / (1 + slitX 1 v) ^ 2
        ≤ min m₀ c_s := div_le_self (le_of_lt (lt_min hm₀_pos hc_s_pos)) hden1
      _ ≤ m₀ := min_le_left _ _
      _ ≤ (eaHat (-Complex.I * (v : ℂ))).re := hm_le

/-- Slit Wiener bound `(p4Slit v).W ≤ C_W * (1 + slitX 1 v)` for all `v ∈ [0, 1)`. -/
theorem p4Slit_W_le_slitX_one (hk : K1PosHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ Ico (0 : ℝ) 1, (p4Slit v).W ≤ C * (1 + slitX 1 v) := by
  obtain ⟨Cg, hCg_pos, hCg⟩ := p4DataHat_W_le_global hk
  refine ⟨Cg * (2 * π), by positivity, fun v hv => ?_⟩
  set ζ : ℂ := -Complex.I * (v : ℂ) with hζ_def
  rw [← p4DataHat_slit hv.1 hv.2, ← hζ_def]
  have hre : 0 ≤ ζ.re := by simp [hζ_def]
  have hI1 : ζ ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h; simp [hζ_def] at this; linarith [hv.2]
  have hI2 : ζ ≠ Complex.I := by
    intro h; have := congrArg Complex.im h; simp [hζ_def] at this; linarith [hv.1]
  have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hx_nn : 0 ≤ slitX 1 v := by
    unfold slitX; exact div_nonneg (Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _)) Real.pi_pos.le
  have hsq_eq : ‖ζ ^ 2 + 1‖ = 1 - v ^ 2 := by
    have hcalc : ζ ^ 2 + 1 = ((1 - v ^ 2 : ℝ) : ℂ) := by
      rw [hζ_def]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hcalc, Complex.norm_real, Real.norm_of_nonneg h1mv2.le]
  have hch_sq : Real.cosh (π * slitX 1 v) ^ 2 = 2 / (1 - v ^ 2) := by
    have hsh_sq : Real.sinh (π * slitX 1 v) ^ 2 = (1 + v ^ 2) / (1 - v ^ 2) := by
      rw [sinh_slitX, Real.sq_sqrt (by positivity)]
    rw [Real.cosh_sq, hsh_sq]; field_simp [h1mv2.ne']; ring
  have hch_le : Real.cosh (π * slitX 1 v) ≤ Real.exp (π * slitX 1 v) := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-(π * slitX 1 v)) ≤ Real.exp (π * slitX 1 v) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith
  have hch_sq_le : Real.cosh (π * slitX 1 v) ^ 2 ≤ Real.exp (2 * π * slitX 1 v) := by
    have h1 := pow_le_pow_left₀ (Real.cosh_pos _).le hch_le 2
    have h2 : Real.exp (π * slitX 1 v) ^ 2 = Real.exp (2 * π * slitX 1 v) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rwa [h2] at h1
  have hsq_ge : Real.exp (-(2 * π * slitX 1 v)) ≤ ‖ζ ^ 2 + 1‖ := by
    rw [hsq_eq]
    have h2v : 2 / (1 - v ^ 2) ≤ Real.exp (2 * π * slitX 1 v) := hch_sq ▸ hch_sq_le
    have h3 : 2 ≤ Real.exp (2 * π * slitX 1 v) * (1 - v ^ 2) := (div_le_iff₀ h1mv2).mp h2v
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (Real.exp_pos (2 * π * slitX 1 v)).le)
    have h5 : (Real.exp (2 * π * slitX 1 v))⁻¹ * (Real.exp (2 * π * slitX 1 v) * (1 - v ^ 2)) =
        1 - v ^ 2 := by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
    rw [Real.exp_neg]
    linarith [inv_pos.mpr (Real.exp_pos (2 * π * slitX 1 v))]
  have hneg_log : -Real.log ‖ζ ^ 2 + 1‖ ≤ 2 * π * slitX 1 v := by
    have h1 := Real.log_le_log (Real.exp_pos _) hsq_ge
    rw [Real.log_exp] at h1
    linarith
  have hmax : 1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖) ≤ 2 * π * (1 + slitX 1 v) := by
    have hpi : 3 < π := Real.pi_gt_three
    have : max 0 (-Real.log ‖ζ ^ 2 + 1‖) ≤ 2 * π * slitX 1 v := max_le (by positivity) hneg_log
    nlinarith
  calc (p4DataHat ζ).W
      ≤ Cg * (1 + max 0 (-Real.log ‖ζ ^ 2 + 1‖)) := hCg ζ hre hI1 hI2
    _ ≤ Cg * (2 * π * (1 + slitX 1 v)) := mul_le_mul_of_nonneg_left hmax hCg_pos.le
    _ = Cg * (2 * π) * (1 + slitX 1 v) := by ring

/-- **Second-radius bound on the slit** (`spinnotes:K1`(3)):
for `bt ≥ bt_lo > 0`, letting `ρ_x = exp(Re e_a(-i v) / 2)`, there exist `c_e > 0` and `C_1 > 0`
(depending only on `bt_lo` and `K1PosHyp`) such that for all `bt ≥ bt_lo`, `v ∈ (0, 1)`,
`x = slitX (aOfBt bt) v`:
1. `c_e / (1 + x)² ≤ Re e_a(-i v)`;
2. `ρ_x * ‖(p4Slit v).w‖ < 1`;
3. `∀ θ, ‖(p4Slit v).P (ρ_x * exp(θ * I))‖ ≤ C_1 * (1 + x)²`. -/
theorem p4Slit_second_radius_bound (hk : K1PosHyp) {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ c_e C_1 : ℝ, 0 < c_e ∧ 0 < C_1 ∧ ∀ {bt : ℝ}, bt_lo ≤ bt → ∀ v ∈ Ioo (0 : ℝ) 1,
      let x : ℝ := slitX (aOfBt bt) v
      let ea_re : ℝ := (eaHat (-Complex.I * (v : ℂ))).re
      let ρ_x : ℝ := Real.exp (ea_re / 2)
      c_e / (1 + x) ^ 2 ≤ ea_re ∧
      ρ_x * ‖(p4Slit v).w‖ < 1 ∧
      ∀ θ : ℝ, ‖(p4Slit v).P ((ρ_x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        C_1 * (1 + x) ^ 2 := by
  obtain ⟨C_comp, hCc1, hCc⟩ := one_add_slitX_one_le hlo
  obtain ⟨c_e0, hce0_pos, hce0⟩ := eaHat_slit_re_lower hk
  obtain ⟨C_W, hCW_pos, hCW⟩ := p4Slit_W_le_slitX_one hk
  obtain ⟨C_ea, hCea⟩ := eaHat_bdd
  have hCea_nn : 0 ≤ C_ea := (norm_nonneg _).trans (hCea 0 (by simp))
  set R_max : ℝ := Real.exp (C_ea / 2) with hRmax_def
  have hRmax_ge1 : 1 ≤ R_max := Real.one_le_exp (by positivity)
  set c_e : ℝ := c_e0 / C_comp ^ 2 with hce_def
  have hce_pos : 0 < c_e := by positivity
  set c_gap : ℝ := (c_e / 2) / (1 + c_e / 2) with hcgap_def
  have hcgap_pos : 0 < c_gap := by positivity
  set C_1 : ℝ := (R_max ^ 3 + 3 * R_max) * (C_W * C_comp) + 52 / c_gap with hC1_def
  refine ⟨c_e, C_1, hce_pos, by positivity, fun {bt} hbt v hv => ?_⟩
  intro x ea_re ρ_x
  have hx_nn : 0 ≤ x := by
    dsimp [x]; unfold slitX
    exact div_nonneg (Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _)) Real.pi_pos.le
  have h1x_ge1 : 1 ≤ 1 + x := by linarith
  have hcomp : 1 + slitX 1 v ≤ C_comp * (1 + x) := hCc hbt v hv
  have hea_ge : c_e / (1 + x) ^ 2 ≤ ea_re := by
    have h1 := hce0 v ⟨hv.1.le, hv.2⟩
    have hx0_nn : 0 ≤ slitX 1 v := by
      unfold slitX; exact div_nonneg (Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _)) Real.pi_pos.le
    have h2 : (1 + slitX 1 v) ^ 2 ≤ (C_comp * (1 + x)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hcomp 2
    calc c_e / (1 + x) ^ 2
        = c_e0 / (C_comp * (1 + x)) ^ 2 := by rw [hce_def, mul_pow, div_div]
      _ ≤ c_e0 / (1 + slitX 1 v) ^ 2 :=
          div_le_div_of_nonneg_left hce0_pos.le (by positivity) h2
      _ ≤ ea_re := h1
  have hea_pos : 0 < ea_re := lt_of_lt_of_le (by positivity) hea_ge
  have hea_le : ea_re ≤ C_ea := (Complex.re_le_norm _).trans (hCea _ (by simp))
  have hρ_le : ρ_x ≤ R_max := Real.exp_le_exp.mpr (by linarith)
  have hρ_ge1 : 1 ≤ ρ_x := Real.one_le_exp (by linarith)
  have hw_eq : ‖(p4Slit v).w‖ = Real.exp (-ea_re) := by
    rw [← p4DataHat_slit hv.1.le hv.2]
    show ‖Complex.exp (-eaHat (-Complex.I * (v : ℂ)))‖ = _
    rw [Complex.norm_exp, Complex.neg_re]
  have hρw_eq : ρ_x * ‖(p4Slit v).w‖ = Real.exp (-(ea_re / 2)) := by
    rw [hw_eq]; dsimp [ρ_x]; rw [← Real.exp_add]; congr 1; ring
  have hρw_lt1 : ρ_x * ‖(p4Slit v).w‖ < 1 := by
    rw [hρw_eq, Real.exp_lt_one_iff]; linarith
  refine ⟨hea_ge, hρw_lt1, fun θ => ?_⟩
  set S : P4Data := p4Slit v with hS_def
  set q : ℂ := (ρ_x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hq_def
  have hqn : ‖q‖ = ρ_x := by
    rw [hq_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hqs_le1 : ‖S.qs‖ ≤ 1 := by
    rw [hS_def, ← p4DataHat_slit hv.1.le hv.2]
    exact norm_p4DataHat_qs_le_one (by simp)
  have hA4_le : ‖S.A4‖ ≤ 52 := by
    rw [hS_def, ← p4DataHat_slit hv.1.le hv.2]
    refine (norm_p4DataHat_A4_le (by simp)).trans ?_
    have hqs1 : ‖Complex.exp (-FStarHat (-Complex.I * (v : ℂ)))‖ ≤ 1 :=
      norm_p4DataHat_qs_le_one (by simp)
    have hz : ‖1 - Complex.exp (-FStarHat (-Complex.I * (v : ℂ)))‖ ≤ 2 := by
      calc ‖1 - Complex.exp (-FStarHat (-Complex.I * (v : ℂ)))‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-FStarHat (-Complex.I * (v : ℂ)))‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    linarith
  have h1mρw : c_gap / (1 + x) ^ 2 ≤ 1 - ρ_x * ‖S.w‖ := by
    rw [hS_def, hρw_eq]
    have h1 := div_one_add_le_one_sub_exp_neg (show 0 ≤ ea_re / 2 by linarith)
    have h2 : c_gap / (1 + x) ^ 2 ≤ (ea_re / 2) / (1 + ea_re / 2) := by
      rw [hcgap_def, div_div, div_le_div_iff₀ (by positivity) (by linarith)]
      have h3 : c_e / 2 ≤ (ea_re / 2) * (1 + x) ^ 2 := by
        have := (div_le_iff₀ (by positivity)).mp hea_ge; linarith
      have h4 : (c_e / 2) * (ea_re / 2) ≤ (c_e / 2) * (ea_re / 2) * (1 + x) ^ 2 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1x_ge1)
      linarith
    exact h2.trans h1
  have hden_wq : c_gap / (1 + x) ^ 2 ≤ ‖1 - S.w * q‖ := by
    have htri : 1 - ‖S.w * q‖ ≤ ‖1 - S.w * q‖ := by
      have := norm_sub_norm_le (1 : ℂ) (S.w * q); rwa [norm_one] at this
    rw [norm_mul, hqn, mul_comm ‖S.w‖ ρ_x] at htri
    linarith
  -- Bound each of the four pieces of `S.P q` via `S.W` and `1 / (1 - ρ_x ‖S.w‖)`
  have hR2_le3 : R_max ^ 2 ≤ R_max ^ 3 := by
    have := mul_le_mul_of_nonneg_left hRmax_ge1 (sq_nonneg R_max)
    linarith
  have hR_poly : R_max ≤ R_max ^ 3 + 3 * R_max ∧ R_max ^ 2 + 2 * R_max ≤ R_max ^ 3 + 3 * R_max :=
    ⟨by linarith [pow_nonneg (show 0 ≤ R_max by linarith) 3], by linarith⟩
  have ht1 : ‖S.g1 * q‖ ≤ (R_max ^ 3 + 3 * R_max) * ‖S.g1‖ := by
    rw [norm_mul, hqn, mul_comm]
    exact mul_le_mul_of_nonneg_right (hρ_le.trans hR_poly.1) (norm_nonneg _)
  have htA_pole : ‖S.A4 * (S.w * q / (1 - S.w * q))‖ ≤ (52 / c_gap) * (1 + x) ^ 2 := by
    rw [norm_mul, norm_div]
    have hnum : ‖S.w * q‖ ≤ 1 := by
      rw [norm_mul, hqn, mul_comm]; exact hρw_lt1.le
    have hfrac : ‖S.w * q‖ / ‖1 - S.w * q‖ ≤ (1 / c_gap) * (1 + x) ^ 2 := by
      calc ‖S.w * q‖ / ‖1 - S.w * q‖
          ≤ 1 / (c_gap / (1 + x) ^ 2) :=
            (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
              (div_le_div_of_nonneg_left zero_le_one (by positivity) hden_wq)
        _ = (1 / c_gap) * (1 + x) ^ 2 := by field_simp [hcgap_pos.ne']
    calc ‖S.A4‖ * (‖S.w * q‖ / ‖1 - S.w * q‖)
        ≤ 52 * ((1 / c_gap) * (1 + x) ^ 2) :=
          mul_le_mul hA4_le hfrac (div_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
      _ = (52 / c_gap) * (1 + x) ^ 2 := by ring
  have htA_lin : ‖S.A4 * (S.w * q / (1 - S.w * S.qs) ^ 2)‖ ≤
      (R_max ^ 3 + 3 * R_max) * (‖S.A4‖ * (‖S.w‖ / ‖1 - S.w * S.qs‖ ^ 2)) := by
    rw [norm_mul, norm_div, norm_mul, norm_pow, hqn]
    have hrew : ‖S.A4‖ * (‖S.w‖ * ρ_x / ‖1 - S.w * S.qs‖ ^ 2) =
        ρ_x * (‖S.A4‖ * (‖S.w‖ / ‖1 - S.w * S.qs‖ ^ 2)) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (hρ_le.trans hR_poly.1) (by positivity)
  have htA : ‖S.A4 * (S.w * q / (1 - S.w * q) - S.w * q / (1 - S.w * S.qs) ^ 2)‖ ≤
      (52 / c_gap) * (1 + x) ^ 2 +
        (R_max ^ 3 + 3 * R_max) * (‖S.A4‖ * (‖S.w‖ / ‖1 - S.w * S.qs‖ ^ 2)) := by
    rw [mul_sub]
    exact (norm_sub_le _ _).trans (add_le_add htA_pole htA_lin)
  have ht2 : ‖S.g2 * (q ^ 2 - 2 * S.qs * q)‖ ≤ (R_max ^ 3 + 3 * R_max) * (3 * ‖S.g2‖) := by
    rw [norm_mul]
    have hq2 : ‖q ^ 2 - 2 * S.qs * q‖ ≤ R_max ^ 3 + 3 * R_max := by
      have hρ2 : ρ_x ^ 2 ≤ R_max ^ 2 := pow_le_pow_left₀ (by linarith) hρ_le 2
      have hqsρ : ‖S.qs‖ * ρ_x ≤ 1 * R_max := mul_le_mul hqs_le1 hρ_le (by linarith) zero_le_one
      calc ‖q ^ 2 - 2 * S.qs * q‖
          ≤ ‖q ^ 2‖ + ‖2 * S.qs * q‖ := norm_sub_le _ _
        _ = ρ_x ^ 2 + 2 * ‖S.qs‖ * ρ_x := by
            rw [norm_pow, hqn, norm_mul, hqn, norm_mul, Complex.norm_ofNat]
        _ ≤ R_max ^ 2 + 2 * 1 * R_max := by linarith
        _ ≤ R_max ^ 3 + 3 * R_max := by linarith [hR_poly.2]
    calc ‖S.g2‖ * ‖q ^ 2 - 2 * S.qs * q‖
        ≤ ‖S.g2‖ * (R_max ^ 3 + 3 * R_max) := mul_le_mul_of_nonneg_left hq2 (norm_nonneg _)
      _ ≤ (R_max ^ 3 + 3 * R_max) * (3 * ‖S.g2‖) := by
          rw [mul_comm ‖S.g2‖]
          exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg S.g2]) (by positivity)
  have ht3 : ‖S.g3 * (q ^ 3 - 3 * S.qs ^ 2 * q)‖ ≤ (R_max ^ 3 + 3 * R_max) * (4 * ‖S.g3‖) := by
    rw [norm_mul]
    have hqs2 : ‖S.qs‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hqs_le1
    have hq3 : ‖q ^ 3 - 3 * S.qs ^ 2 * q‖ ≤ R_max ^ 3 + 3 * R_max := by
      have hρ3 : ρ_x ^ 3 ≤ R_max ^ 3 := pow_le_pow_left₀ (by linarith) hρ_le 3
      have hqs2ρ : ‖S.qs‖ ^ 2 * ρ_x ≤ 1 * R_max := mul_le_mul hqs2 hρ_le (by linarith) zero_le_one
      calc ‖q ^ 3 - 3 * S.qs ^ 2 * q‖
          ≤ ‖q ^ 3‖ + ‖3 * S.qs ^ 2 * q‖ := norm_sub_le _ _
        _ = ρ_x ^ 3 + 3 * ‖S.qs‖ ^ 2 * ρ_x := by
            rw [norm_pow, hqn, norm_mul, hqn, norm_mul, norm_pow, Complex.norm_ofNat]
        _ ≤ R_max ^ 3 + 3 * 1 * R_max := by linarith
        _ = R_max ^ 3 + 3 * R_max := by ring
    calc ‖S.g3‖ * ‖q ^ 3 - 3 * S.qs ^ 2 * q‖
        ≤ ‖S.g3‖ * (R_max ^ 3 + 3 * R_max) := mul_le_mul_of_nonneg_left hq3 (norm_nonneg _)
      _ ≤ (R_max ^ 3 + 3 * R_max) * (4 * ‖S.g3‖) := by
          rw [mul_comm ‖S.g3‖]
          exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg S.g3]) (by positivity)
  have hW_ge : ‖S.g1‖ + ‖S.A4‖ * (‖S.w‖ / ‖1 - S.w * S.qs‖ ^ 2) + 3 * ‖S.g2‖ + 4 * ‖S.g3‖ ≤ S.W := by
    unfold P4Data.W
    have hw_lt1 : ‖S.w‖ < 1 := by
      rw [hS_def, hw_eq, Real.exp_lt_one_iff]; linarith
    have hnn : 0 ≤ ‖S.A4‖ * (‖S.w‖ / (1 - ‖S.w‖)) :=
      mul_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (by linarith))
    linarith
  have hW_le : S.W ≤ C_W * C_comp * (1 + x) ^ 2 := by
    have h12 : 1 + x ≤ (1 + x) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1x_ge1 (show 0 ≤ 1 + x by linarith)
      linarith
    calc S.W ≤ C_W * (1 + slitX 1 v) := hCW v ⟨hv.1.le, hv.2⟩
      _ ≤ C_W * (C_comp * (1 + x)) := mul_le_mul_of_nonneg_left hcomp hCW_pos.le
      _ = C_W * C_comp * (1 + x) := by ring
      _ ≤ C_W * C_comp * (1 + x) ^ 2 := mul_le_mul_of_nonneg_left h12 (by positivity)
  have hP_le : ‖S.P q‖ ≤ (R_max ^ 3 + 3 * R_max) * S.W + (52 / c_gap) * (1 + x) ^ 2 := by
    unfold P4Data.P
    have hsum := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 htA)) ht2)) ht3)
    have hmul := mul_le_mul_of_nonneg_left hW_ge (show 0 ≤ R_max ^ 3 + 3 * R_max by positivity)
    linarith
  calc ‖S.P q‖
      ≤ (R_max ^ 3 + 3 * R_max) * (C_W * C_comp * (1 + x) ^ 2) + (52 / c_gap) * (1 + x) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hW_le (show 0 ≤ R_max ^ 3 + 3 * R_max by positivity)
        linarith
    _ = C_1 * (1 + x) ^ 2 := by rw [hC1_def]; ring

/-! ### Section 3: Pointwise envelope `g_n(x)` and elementary telescoping `O(a)` sum -/

/-- Pointwise `g_n(x)` bound (`spinnotes:K1`(3)):
for any `x > bt ≥ bt_lo > 0`, `a ≥ 1`, `0 ≤ Δ ≤ 1`, `u₀ ≥ 0`, and any real `S_x` satisfying
`∀ n, ‖multCoeff (a * Δ) (p4Slit v).P n‖ ≤ Real.exp (a * (S_x + slitFx Δ x (u₀ + n / a)))`:
`g_0(x) ≤ 1`, and for all `n ≥ 1`,
`g_n(x) ≤ min 1 ((4 C_1 / c_e * a / n)²) + min 1 ((6144 / c_e⁴) / n⁴)`. -/
lemma p4Slit_gn_envelope_bound {c_e C_1 a Δ x u₀ S_x : ℝ} {S_data : P4Data}
    (hce_pos : 0 < c_e) (hC1_pos : 0 < C_1) (ha : 0 < a) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hx : 0 ≤ x)
    {ea_re : ℝ} (hea_ge : c_e / (1 + x) ^ 2 ≤ ea_re)
    (hρw : Real.exp (ea_re / 2) * ‖S_data.w‖ < 1)
    (hP_bd : ∀ θ : ℝ, ‖S_data.P ((Real.exp (ea_re / 2) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
      C_1 * (1 + x) ^ 2)
    (hwit : ∀ n : ℕ, ‖multCoeff (a * Δ) S_data.P n‖ ≤
      Real.exp (a * (S_x + slitFx Δ x (u₀ + (n : ℝ) / a)))) (n : ℕ) :
    (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * Δ) S_data.P n‖ *
        Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x) ≤
      if n = 0 then 1
      else min 1 ((4 * C_1 / c_e * a / (n : ℝ)) ^ 2) + min 1 (6144 / c_e ^ 4 / (n : ℝ) ^ 4) := by
  have h1x_ge1 : 1 ≤ 1 + x := by linarith
  have h1x_pos : 0 < 1 + x := by linarith
  have hinv_le1 : (1 + x)⁻¹ ^ 8 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1x_ge1)
  have hbase : (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * Δ) S_data.P n‖ *
      Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x) ≤ (1 + x)⁻¹ ^ 8 := by
    have h1 := hwit n
    have h2 : ‖multCoeff (a * Δ) S_data.P n‖ *
        Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x) ≤ 1 := by
      calc ‖multCoeff (a * Δ) S_data.P n‖ *
            Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x)
          ≤ Real.exp (a * (S_x + slitFx Δ x (u₀ + (n : ℝ) / a))) *
            Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp 0 := by rw [← Real.exp_add]; congr 1; ring
        _ = 1 := Real.exp_zero
    calc (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * Δ) S_data.P n‖ *
          Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x)
        = (1 + x)⁻¹ ^ 8 * (‖multCoeff (a * Δ) S_data.P n‖ *
          Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x)) := by ring
      _ ≤ (1 + x)⁻¹ ^ 8 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 + x)⁻¹ ^ 8 := mul_one _
  by_cases hn0 : n = 0
  · subst hn0; simp only [↓reduceIte]; exact hbase.trans hinv_le1
  · simp only [hn0, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    -- From `n = 0` and `m_0 = 1`, we get `-slitFx Δ x u₀ ≤ S_x`
    have hS_ge : -slitFx Δ x u₀ ≤ S_x := by
      have h0 := hwit 0
      rw [S_data.multCoeff_zero, norm_one, Nat.cast_zero, zero_div, add_zero,
        Real.one_le_exp_iff] at h0
      have hsum_nn : 0 ≤ S_x + slitFx Δ x u₀ := nonneg_of_mul_nonneg_right h0 ha
      linarith
    have hmin1_nn : 0 ≤ min 1 ((4 * C_1 / c_e * a / (n : ℝ)) ^ 2) := le_min zero_le_one (sq_nonneg _)
    have hmin2_nn : 0 ≤ min 1 (6144 / c_e ^ 4 / (n : ℝ) ^ 4) := le_min zero_le_one (by positivity)
    by_cases hrange : (n : ℝ) ≤ (4 * C_1 / c_e) * a * (1 + x) ^ 4
    · refine le_trans ?_ (le_add_of_nonneg_right hmin2_nn)
      refine le_min (hbase.trans hinv_le1) ?_
      refine hbase.trans ?_
      have h4 : (n : ℝ) / (4 * C_1 / c_e * a) ≤ (1 + x) ^ 4 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have h8 : ((n : ℝ) / (4 * C_1 / c_e * a)) ^ 2 ≤ (1 + x) ^ 8 := by
        have := pow_le_pow_left₀ (by positivity) h4 2
        simpa [← pow_mul] using this
      have hinv : (1 + x)⁻¹ ^ 8 ≤ (4 * C_1 / c_e * a / (n : ℝ)) ^ 2 := by
        rw [inv_pow]
        have hrew : (4 * C_1 / c_e * a / (n : ℝ)) ^ 2 = (((n : ℝ) / (4 * C_1 / c_e * a)) ^ 2)⁻¹ := by
          rw [← inv_pow, inv_div]
        rw [hrew]
        exact inv_anti₀ (by positivity) h8
      exact hinv
    · push Not at hrange
      refine le_trans ?_ (le_add_of_nonneg_left hmin1_nn)
      refine le_min (hbase.trans hinv_le1) ?_
      -- Cauchy bound at second radius `ρ_x = exp(ea_re / 2)`
      set ρ_x : ℝ := Real.exp (ea_re / 2) with hρx_def
      have hCauchy : ‖multCoeff (a * Δ) S_data.P n‖ ≤
          ρ_x⁻¹ ^ n * Real.exp (a * (C_1 * (1 + x) ^ 2)) := by
        refine S_data.norm_multCoeff_mul_cauchy_disc ha.le (Real.exp_pos _) hρw (fun θ => ?_) n
        calc ((Δ : ℂ) * S_data.P ((ρ_x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re
            ≤ ‖(Δ : ℂ) * S_data.P ((ρ_x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ :=
              Complex.re_le_norm _
          _ = Δ * ‖S_data.P ((ρ_x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ0]
          _ ≤ 1 * (C_1 * (1 + x) ^ 2) :=
              mul_le_mul hΔ1 (hP_bd θ) (norm_nonneg _) zero_le_one
          _ = C_1 * (1 + x) ^ 2 := one_mul _
      have hρ_pow : ρ_x⁻¹ ^ n = Real.exp (-(n : ℝ) * (ea_re / 2)) := by
        rw [hρx_def, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
      have hexp_mon : -a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x ≤ 0 := by
        have hmono := slitFx_mono (Δ := Δ) (x := x) (show u₀ ≤ u₀ + (n : ℝ) / a by linarith [div_nonneg hn_pos.le ha.le])
        nlinarith
      have hrate : -(n : ℝ) * (ea_re / 2) + a * (C_1 * (1 + x) ^ 2) ≤
          -((n : ℝ) * c_e / (4 * (1 + x) ^ 2)) := by
        have h1 : (n : ℝ) * (c_e / (2 * (1 + x) ^ 2)) ≤ (n : ℝ) * (ea_re / 2) := by
          have : c_e / (2 * (1 + x) ^ 2) ≤ ea_re / 2 := by
            have : c_e / (1 + x) ^ 2 / 2 ≤ ea_re / 2 := div_le_div_of_nonneg_right hea_ge two_pos.le
            rwa [div_div, mul_comm ((1 + x) ^ 2) 2] at this
          exact mul_le_mul_of_nonneg_left this hn_pos.le
        have h2 : a * (C_1 * (1 + x) ^ 2) ≤ (n : ℝ) * c_e / (4 * (1 + x) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have h3 : (4 * C_1 / c_e) * a * (1 + x) ^ 4 * c_e = 4 * C_1 * a * (1 + x) ^ 4 := by
            field_simp [hce_pos.ne']
          have h4 := mul_le_mul_of_nonneg_right hrange.le hce_pos.le
          rw [h3] at h4
          nlinarith
        have hrew : (n : ℝ) * (c_e / (2 * (1 + x) ^ 2)) = 2 * ((n : ℝ) * c_e / (4 * (1 + x) ^ 2)) := by
          field_simp [h1x_pos.ne']; ring
        linarith
      set T : ℝ := (n : ℝ) * c_e / (4 * (1 + x) ^ 2) with hT_def
      have hT_pos : 0 < T := by positivity
      have hexp_T : Real.exp (-T) ≤ 24 / T ^ 4 := by
        have hpow := Real.pow_div_factorial_le_exp T hT_pos.le 4
        have hfac4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
        rw [hfac4] at hpow
        rw [Real.exp_neg, le_div_iff₀ (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left hpow (Real.exp_pos T).le
        have h2 := mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr (Real.exp_pos T).le)
        rw [mul_inv_cancel₀ (Real.exp_pos T).ne'] at h2
        have h3 : T ^ 4 / 24 * (Real.exp T)⁻¹ = (Real.exp T)⁻¹ * T ^ 4 / 24 := by ring
        rw [h3] at h2
        linarith
      calc (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * Δ) S_data.P n‖ *
            Real.exp (-a * slitFx Δ x (u₀ + (n : ℝ) / a) - a * S_x)
          ≤ (1 + x)⁻¹ ^ 8 * (ρ_x⁻¹ ^ n * Real.exp (a * (C_1 * (1 + x) ^ 2))) * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hCauchy (by positivity))
              (Real.exp_le_one_iff.mpr hexp_mon) (Real.exp_pos _).le (by positivity)
        _ = (1 + x)⁻¹ ^ 8 * Real.exp (-(n : ℝ) * (ea_re / 2) + a * (C_1 * (1 + x) ^ 2)) := by
            rw [mul_one, hρ_pow, ← Real.exp_add]
        _ ≤ (1 + x)⁻¹ ^ 8 * Real.exp (-T) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) (by positivity)
        _ ≤ (1 + x)⁻¹ ^ 8 * (24 / T ^ 4) :=
            mul_le_mul_of_nonneg_left hexp_T (by positivity)
        _ = 6144 / c_e ^ 4 / (n : ℝ) ^ 4 := by
            rw [hT_def, inv_pow, div_pow, mul_pow, mul_pow]
            field_simp [h1x_pos.ne', hce_pos.ne', hn_pos.ne']
            ring

/-! #### Elementary telescoping tail sums -/

lemma summable_and_tsum_tail_inv_sq {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    Summable (fun k : ℕ => 1 / ((N₀ + k + 1 : ℕ) : ℝ) ^ 2) ∧
    ∑' k : ℕ, 1 / ((N₀ + k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N₀ : ℝ) := by
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
  have hstep : ∀ k : ℕ, 1 / ((N₀ + k + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / ((N₀ + k : ℕ) : ℝ) - 1 / ((N₀ + k + 1 : ℕ) : ℝ) := by
    intro k
    have hm_pos : (0 : ℝ) < ((N₀ + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < N₀ + k by omega)
    have hdiff : 1 / ((N₀ + k : ℕ) : ℝ) - 1 / ((N₀ + k + 1 : ℕ) : ℝ) =
        1 / (((N₀ + k : ℕ) : ℝ) * ((N₀ + k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hm_pos.ne', (show (N₀ : ℝ) + k + 1 ≠ 0 by positivity)]; ring
    rw [hdiff]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    push_cast; nlinarith
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, 1 / ((N₀ + k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N₀ : ℝ) := by
    intro K
    calc ∑ k ∈ Finset.range K, 1 / ((N₀ + k + 1 : ℕ) : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.range K, (1 / ((N₀ + k : ℕ) : ℝ) - 1 / ((N₀ + k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = 1 / ((N₀ + 0 : ℕ) : ℝ) - 1 / ((N₀ + K : ℕ) : ℝ) := by
          have h := Finset.sum_range_sub' (fun k : ℕ => 1 / ((N₀ + k : ℕ) : ℝ)) K
          simpa [Nat.add_assoc] using h
      _ ≤ 1 / (N₀ : ℝ) := by simp only [add_zero]; linarith [show (0 : ℝ) ≤ 1 / ((N₀ + K : ℕ) : ℝ) by positivity]
  have hsum : Summable fun k : ℕ => 1 / ((N₀ + k + 1 : ℕ) : ℝ) ^ 2 :=
    summable_of_sum_range_le (fun _ => by positivity) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

lemma summable_and_tsum_tail_inv_three_halves {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    Summable (fun k : ℕ => 1 / (((N₀ + k + 1 : ℕ) : ℝ) * Real.sqrt ((N₀ + k + 1 : ℕ) : ℝ))) ∧
    ∑' k : ℕ, 1 / (((N₀ + k + 1 : ℕ) : ℝ) * Real.sqrt ((N₀ + k + 1 : ℕ) : ℝ)) ≤
      2 / Real.sqrt (N₀ : ℝ) := by
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
  have hstep : ∀ k : ℕ,
      1 / (((N₀ + k + 1 : ℕ) : ℝ) * Real.sqrt ((N₀ + k + 1 : ℕ) : ℝ)) ≤
        2 / Real.sqrt ((N₀ + k : ℕ) : ℝ) - 2 / Real.sqrt ((N₀ + k + 1 : ℕ) : ℝ) := by
    intro k
    set m : ℝ := ((N₀ + k : ℕ) : ℝ)
    have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast (show 0 < N₀ + k by omega)
    have hm1_eq : ((N₀ + k + 1 : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
    rw [hm1_eq]
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hsm1 : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr (by linarith)
    have hsm_le : Real.sqrt m ≤ Real.sqrt (m + 1) := Real.sqrt_le_sqrt (by linarith)
    have hdiff : 2 / Real.sqrt m - 2 / Real.sqrt (m + 1) =
        2 / (Real.sqrt m * Real.sqrt (m + 1) * (Real.sqrt (m + 1) + Real.sqrt m)) := by
      have hconj : (Real.sqrt (m + 1) - Real.sqrt m) * (Real.sqrt (m + 1) + Real.sqrt m) = 1 := by
        have h1 : Real.sqrt (m + 1) ^ 2 = m + 1 := Real.sq_sqrt (by linarith)
        have h2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
        nlinarith
      have hsum_ne : Real.sqrt (m + 1) + Real.sqrt m ≠ 0 := by positivity
      calc 2 / Real.sqrt m - 2 / Real.sqrt (m + 1)
          = 2 * (Real.sqrt (m + 1) - Real.sqrt m) / (Real.sqrt m * Real.sqrt (m + 1)) := by
              field_simp [hsm.ne', hsm1.ne']
        _ = 2 * ((Real.sqrt (m + 1) - Real.sqrt m) * (Real.sqrt (m + 1) + Real.sqrt m)) /
              (Real.sqrt m * Real.sqrt (m + 1) * (Real.sqrt (m + 1) + Real.sqrt m)) := by
              field_simp [hsm.ne', hsm1.ne', hsum_ne]
        _ = 2 / (Real.sqrt m * Real.sqrt (m + 1) * (Real.sqrt (m + 1) + Real.sqrt m)) := by
              rw [hconj, mul_one]
    rw [hdiff]
    have hden_le : Real.sqrt m * Real.sqrt (m + 1) * (Real.sqrt (m + 1) + Real.sqrt m) ≤
        2 * ((m + 1) * Real.sqrt (m + 1)) := by
      have hsq : Real.sqrt (m + 1) * Real.sqrt (m + 1) = m + 1 := Real.mul_self_sqrt (by linarith)
      calc Real.sqrt m * Real.sqrt (m + 1) * (Real.sqrt (m + 1) + Real.sqrt m)
          ≤ Real.sqrt (m + 1) * Real.sqrt (m + 1) * (2 * Real.sqrt (m + 1)) := by
            have h1 : Real.sqrt m * Real.sqrt (m + 1) ≤ Real.sqrt (m + 1) * Real.sqrt (m + 1) :=
              mul_le_mul_of_nonneg_right hsm_le hsm1.le
            exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
        _ = 2 * ((m + 1) * Real.sqrt (m + 1)) := by rw [hsq]; ring
    calc 1 / ((m + 1) * Real.sqrt (m + 1))
        = 2 / (2 * ((m + 1) * Real.sqrt (m + 1))) := by field_simp [(show (m + 1) * Real.sqrt (m + 1) ≠ 0 by positivity)]
      _ ≤ 2 / (Real.sqrt m * Real.sqrt (m + 1) * (Real.sqrt (m + 1) + Real.sqrt m)) :=
          div_le_div_of_nonneg_left zero_le_two (by positivity) hden_le
  have hpart : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, 1 / (((N₀ + k + 1 : ℕ) : ℝ) * Real.sqrt ((N₀ + k + 1 : ℕ) : ℝ)) ≤
        2 / Real.sqrt (N₀ : ℝ) := by
    intro K
    calc ∑ k ∈ Finset.range K, 1 / (((N₀ + k + 1 : ℕ) : ℝ) * Real.sqrt ((N₀ + k + 1 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.range K,
            (2 / Real.sqrt ((N₀ + k : ℕ) : ℝ) - 2 / Real.sqrt ((N₀ + k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = 2 / Real.sqrt ((N₀ + 0 : ℕ) : ℝ) - 2 / Real.sqrt ((N₀ + K : ℕ) : ℝ) := by
          have h := Finset.sum_range_sub' (fun k : ℕ => 2 / Real.sqrt ((N₀ + k : ℕ) : ℝ)) K
          simpa [Nat.add_assoc] using h
      _ ≤ 2 / Real.sqrt (N₀ : ℝ) := by
          simp only [add_zero]
          linarith [show (0 : ℝ) ≤ 2 / Real.sqrt ((N₀ + K : ℕ) : ℝ) by positivity]
  have hsum : Summable fun k : ℕ => 1 / (((N₀ + k + 1 : ℕ) : ℝ) * Real.sqrt ((N₀ + k + 1 : ℕ) : ℝ)) :=
    summable_of_sum_range_le (fun _ => by positivity) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

/-- Total `O(a)` sum bound for the `g_n` envelope against `1 + √(n / a)` (`spinnotes:K1`(3)). -/
lemma summable_and_tsum_slit_envelope_le {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    ∃ C_sum : ℝ, 0 < C_sum ∧ ∀ {a : ℝ}, 1 ≤ a →
      let B : ℕ → ℝ := fun n =>
        if n = 0 then 1
        else min 1 ((M₁ * a / (n : ℝ)) ^ 2) + min 1 (M₂ / (n : ℝ) ^ 4)
      Summable (fun n : ℕ => (1 + Real.sqrt ((n : ℝ) / a)) * B n) ∧
      ∑' n : ℕ, (1 + Real.sqrt ((n : ℝ) / a)) * B n ≤ C_sum * a := by
  set C_sum : ℝ := 1 + (M₁ + 2) * (1 + Real.sqrt (M₁ + 2)) + M₁ + 2 * M₁ * Real.sqrt M₁ + 4 * M₂
  refine ⟨C_sum, by positivity, fun {a} ha => ?_⟩
  intro B
  have ha_pos : 0 < a := by linarith
  -- Bound for the `min 1 (M₂ / n^4)` piece (`n ≥ 1`): `≤ 2 M₂ / n²`, summed via `N₀ = 1`
  have htail2 := summable_and_tsum_tail_inv_sq (N₀ := 1) le_rfl
  have hsum_inv_sq : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) := by
    rw [← summable_nat_add_iff 2]
    refine htail2.1.congr fun k => ?_
    have hne : k + 2 ≠ 0 := by omega
    have heq : 1 + k + 1 = k + 2 := by omega
    simp only [hne, ↓reduceIte, heq]
  have htsum_inv_sq : (∑' n : ℕ, if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) ≤ 2 := by
    rw [hsum_inv_sq.tsum_eq_zero_add]
    simp only [↓reduceIte, zero_add]
    have hshift : (fun k : ℕ => if k + 1 = 0 then (0 : ℝ) else 1 / ((k + 1 : ℕ) : ℝ) ^ 2) =
        fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
      ext k; simp
    rw [hshift]
    have hsum1 : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have h1 := (summable_nat_add_iff 1).mpr hsum_inv_sq
      exact h1.congr fun k => by simp
    rw [hsum1.tsum_eq_zero_add]
    have h0 : 1 / ((0 + 1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
    rw [h0]
    have hrest : (fun k : ℕ => 1 / ((k + 1 + 1 : ℕ) : ℝ) ^ 2) =
        fun k : ℕ => 1 / ((1 + k + 1 : ℕ) : ℝ) ^ 2 := by
      ext k; have : k + 1 + 1 = 1 + k + 1 := by omega
      rw [this]
    rw [hrest]
    have h2 := htail2.2
    simp only [Nat.cast_one, div_one] at h2
    linarith
  let t2 : ℕ → ℝ := fun n => if n = 0 then 0 else (1 + Real.sqrt ((n : ℝ) / a)) * min 1 (M₂ / (n : ℝ) ^ 4)
  have ht2_le : ∀ n : ℕ, t2 n ≤ (2 * M₂) * (if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) := by
    intro n
    by_cases hn : n = 0
    · simp [t2, hn]
    · simp only [t2, hn, ↓reduceIte]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hsq : Real.sqrt ((n : ℝ) / a) ≤ (n : ℝ) := by
        calc Real.sqrt ((n : ℝ) / a) ≤ Real.sqrt (n : ℝ) :=
              Real.sqrt_le_sqrt (div_le_self (by positivity) ha)
          _ ≤ (n : ℝ) := by
              rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
      calc (1 + Real.sqrt ((n : ℝ) / a)) * min 1 (M₂ / (n : ℝ) ^ 4)
          ≤ (2 * (n : ℝ)) * (M₂ / (n : ℝ) ^ 4) :=
            mul_le_mul (by linarith) (min_le_right _ _) (le_min zero_le_one (by positivity)) (by positivity)
        _ = 2 * M₂ * (1 / (n : ℝ) ^ 3) := by field_simp [show (n : ℝ) ≠ 0 by linarith]
        _ ≤ 2 * M₂ * (1 / (n : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_) (by positivity)
            nlinarith
  have ht2_sum : Summable t2 :=
    (hsum_inv_sq.mul_left (2 * M₂)).of_nonneg_of_le (fun n => by
      by_cases hn : n = 0 <;> simp [t2, hn]; positivity) ht2_le
  have ht2_tsum : ∑' n, t2 n ≤ 4 * M₂ * a := by
    calc ∑' n : ℕ, t2 n
        ≤ ∑' n : ℕ, (2 * M₂) * (if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) :=
          ht2_sum.tsum_le_tsum ht2_le (hsum_inv_sq.mul_left (2 * M₂))
      _ = (2 * M₂) * ∑' n : ℕ, (if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ 2) := tsum_mul_left
      _ ≤ (2 * M₂) * 2 := mul_le_mul_of_nonneg_left htsum_inv_sq (by positivity)
      _ ≤ 4 * M₂ * a := by nlinarith
  -- Bound for the `min 1 ((M₁ a / n)^2)` piece (`n ≥ 1`): split at `N₀ = max 1 ⌈M₁ a⌉`
  let t1 : ℕ → ℝ := fun n => if n = 0 then 0 else (1 + Real.sqrt ((n : ℝ) / a)) * min 1 ((M₁ * a / (n : ℝ)) ^ 2)
  set N₀ : ℕ := max 1 (Nat.ceil (M₁ * a)) with hN₀_def
  have hN₀_ge1 : 1 ≤ N₀ := le_max_left _ _
  have hN₀_ge : M₁ * a ≤ (N₀ : ℝ) := (Nat.le_ceil (M₁ * a)).trans (by exact_mod_cast le_max_right 1 _)
  have hN₀_le : (N₀ : ℝ) ≤ (M₁ + 2) * a := by
    have hceil : (Nat.ceil (M₁ * a) : ℝ) < M₁ * a + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmax : (N₀ : ℝ) ≤ max (1 : ℝ) (Nat.ceil (M₁ * a) : ℝ) := by
      rw [hN₀_def]; push_cast; exact le_rfl
    have h1 : max (1 : ℝ) (Nat.ceil (M₁ * a) : ℝ) ≤ M₁ * a + 1 := max_le (by linarith [mul_pos hM₁ ha_pos]) hceil.le
    nlinarith
  have ht_sq := summable_and_tsum_tail_inv_sq hN₀_ge1
  have ht_32 := summable_and_tsum_tail_inv_three_halves hN₀_ge1
  have ht1_tail_le : ∀ k : ℕ, t1 (N₀ + k + 1) ≤
      (M₁ * a) ^ 2 * (1 / ((N₀ + k + 1 : ℕ) : ℝ) ^ 2) +
      (M₁ ^ 2 * a * Real.sqrt a) * (1 / (((N₀ + k + 1 : ℕ) : ℝ) * Real.sqrt ((N₀ + k + 1 : ℕ) : ℝ))) := by
    intro k
    have hne : N₀ + k + 1 ≠ 0 := by omega
    simp only [t1, hne, ↓reduceIte]
    set m : ℝ := ((N₀ + k + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast (show 0 < N₀ + k + 1 by omega)
    have h1 : (1 + Real.sqrt (m / a)) * min 1 ((M₁ * a / m) ^ 2) ≤
        (1 + Real.sqrt (m / a)) * (M₁ * a / m) ^ 2 :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have h2 : (1 + Real.sqrt (m / a)) * (M₁ * a / m) ^ 2 =
        (M₁ * a) ^ 2 * (1 / m ^ 2) + (M₁ ^ 2 * a * Real.sqrt a) * (1 / (m * Real.sqrt m)) := by
      rw [Real.sqrt_div hm_pos.le]
      have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha_pos.le
      have hsqm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm_pos.le
      have hsa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
      have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      field_simp [hm_pos.ne', hsa_ne, hsm_ne]
      calc Real.sqrt m * (Real.sqrt a + Real.sqrt m) * a
          = Real.sqrt m * Real.sqrt a * a + (Real.sqrt m * Real.sqrt m) * a := by ring
        _ = Real.sqrt m * Real.sqrt a * a + m * (Real.sqrt a * Real.sqrt a) := by rw [hsqm, hsqa]
        _ = Real.sqrt a * (Real.sqrt m * a + Real.sqrt a * m) := by ring
    linarith
  have ht1_tail_dom : Summable fun k : ℕ =>
      (M₁ * a) ^ 2 * (1 / ((N₀ + k + 1 : ℕ) : ℝ) ^ 2) +
      (M₁ ^ 2 * a * Real.sqrt a) * (1 / (((N₀ + k + 1 : ℕ) : ℝ) * Real.sqrt ((N₀ + k + 1 : ℕ) : ℝ))) :=
    (ht_sq.1.mul_left _).add (ht_32.1.mul_left _)
  have ht1_shift_sum : Summable fun k : ℕ => t1 (k + (N₀ + 1)) := by
    have h1 : Summable fun k : ℕ => t1 (N₀ + k + 1) :=
      ht1_tail_dom.of_nonneg_of_le (fun k => by
        simp [t1]; positivity) ht1_tail_le
    exact h1.congr fun k => by congr 1; omega
  have ht1_sum : Summable t1 := (summable_nat_add_iff (N₀ + 1)).mp ht1_shift_sum
  have ht1_tsum : ∑' n, t1 n ≤
      ((M₁ + 2) * (1 + Real.sqrt (M₁ + 2)) + M₁ + 2 * M₁ * Real.sqrt M₁) * a := by
    rw [← ht1_sum.sum_add_tsum_nat_add (N₀ + 1)]
    have hfin : ∑ n ∈ Finset.range (N₀ + 1), t1 n ≤ (M₁ + 2) * (1 + Real.sqrt (M₁ + 2)) * a := by
      have h0_sum : ∑ n ∈ Finset.range (N₀ + 1), t1 n = ∑ n ∈ Finset.Icc 1 N₀, t1 n := by
        rw [Finset.sum_range_succ']
        simp only [t1, ↓reduceIte, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => ?_) (fun _ _ _ _ h => by omega)
          (fun b hb => ⟨b - 1, Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hb).1; have := (Finset.mem_Icc.mp hb).2; omega),
            by have := (Finset.mem_Icc.mp hb).1; omega⟩) (fun _ _ => rfl)
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩
      rw [h0_sum]
      have hterm : ∀ n ∈ Finset.Icc 1 N₀, t1 n ≤ 1 + Real.sqrt (M₁ + 2) := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N₀ := (Finset.mem_Icc.mp hn).2
        have hne : n ≠ 0 := by omega
        simp only [t1, hne, ↓reduceIte]
        have hdiv : (n : ℝ) / a ≤ M₁ + 2 := by
          rw [div_le_iff₀ ha_pos]
          exact (show (n : ℝ) ≤ (N₀ : ℝ) by exact_mod_cast hnN).trans hN₀_le
        calc (1 + Real.sqrt ((n : ℝ) / a)) * min 1 ((M₁ * a / (n : ℝ)) ^ 2)
            ≤ (1 + Real.sqrt (M₁ + 2)) * 1 :=
              mul_le_mul (add_le_add le_rfl (Real.sqrt_le_sqrt hdiv)) (min_le_left _ _)
                (le_min zero_le_one (sq_nonneg _)) (by positivity)
          _ = 1 + Real.sqrt (M₁ + 2) := mul_one _
      calc ∑ n ∈ Finset.Icc 1 N₀, t1 n
          ≤ ∑ _n ∈ Finset.Icc 1 N₀, (1 + Real.sqrt (M₁ + 2)) := Finset.sum_le_sum hterm
        _ = (N₀ : ℝ) * (1 + Real.sqrt (M₁ + 2)) := by
            simp [Nat.card_Icc]; ring
        _ ≤ ((M₁ + 2) * a) * (1 + Real.sqrt (M₁ + 2)) :=
            mul_le_mul_of_nonneg_right hN₀_le (by positivity)
        _ = (M₁ + 2) * (1 + Real.sqrt (M₁ + 2)) * a := by ring
    have htail_eq : (∑' k, t1 (k + (N₀ + 1))) = ∑' k, t1 (N₀ + k + 1) :=
      tsum_congr fun k => by congr 1; omega
    rw [htail_eq]
    have htail_bd : ∑' k, t1 (N₀ + k + 1) ≤ (M₁ + 2 * M₁ * Real.sqrt M₁) * a := by
      have ht1_sum' : Summable fun k => t1 (N₀ + k + 1) :=
        ht1_shift_sum.congr fun k => by congr 1; omega
      calc ∑' k, t1 (N₀ + k + 1)
          ≤ ∑' k, ((M₁ * a) ^ 2 * (1 / ((N₀ + k + 1 : ℕ) : ℝ) ^ 2) +
              (M₁ ^ 2 * a * Real.sqrt a) *
                (1 / (((N₀ + k + 1 : ℕ) : ℝ) * Real.sqrt ((N₀ + k + 1 : ℕ) : ℝ)))) :=
            ht1_sum'.tsum_le_tsum ht1_tail_le ht1_tail_dom
        _ = (M₁ * a) ^ 2 * (∑' k, 1 / ((N₀ + k + 1 : ℕ) : ℝ) ^ 2) +
            (M₁ ^ 2 * a * Real.sqrt a) *
              (∑' k, 1 / (((N₀ + k + 1 : ℕ) : ℝ) * Real.sqrt ((N₀ + k + 1 : ℕ) : ℝ))) := by
            rw [Summable.tsum_add (ht_sq.1.mul_left _) (ht_32.1.mul_left _), tsum_mul_left, tsum_mul_left]
        _ ≤ (M₁ * a) ^ 2 * (1 / (N₀ : ℝ)) +
            (M₁ ^ 2 * a * Real.sqrt a) * (2 / Real.sqrt (N₀ : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left ht_sq.2 (by positivity))
              (mul_le_mul_of_nonneg_left ht_32.2 (by positivity))
        _ ≤ (M₁ * a) ^ 2 * (1 / (M₁ * a)) +
            (M₁ ^ 2 * a * Real.sqrt a) * (2 / Real.sqrt (M₁ * a)) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left zero_le_one (by positivity) hN₀_ge) (by positivity)
            · exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left zero_le_two (Real.sqrt_pos.mpr (by positivity))
                  (Real.sqrt_le_sqrt hN₀_ge)) (by positivity)
        _ = (M₁ + 2 * M₁ * Real.sqrt M₁) * a := by
            rw [Real.sqrt_mul hM₁.le]
            have hMne : M₁ ≠ 0 := hM₁.ne'
            have hsMne : Real.sqrt M₁ ≠ 0 := (Real.sqrt_pos.mpr hM₁).ne'
            have hsane : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
            field_simp [hMne, ha_pos.ne', hsMne, hsane]
            calc Real.sqrt M₁ + M₁ * 2
                = Real.sqrt M₁ + (Real.sqrt M₁ * Real.sqrt M₁) * 2 := by rw [Real.mul_self_sqrt hM₁.le]
              _ = Real.sqrt M₁ * (1 + 2 * Real.sqrt M₁) := by ring
    linarith
  -- Assemble `n = 0` + `t1` + `t2`
  let t0 : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  have ht0_sum : Summable t0 := summable_of_ne_finset_zero (s := {0}) fun n hn => by
    simp [t0, Finset.mem_singleton.not.mp hn]
  have ht0_tsum : ∑' n, t0 n = 1 := by
    rw [tsum_eq_single 0 (fun n hn => by simp [t0, hn])]; simp [t0]
  have hdecomp : (fun n : ℕ => (1 + Real.sqrt ((n : ℝ) / a)) * B n) =
      fun n => t0 n + t1 n + t2 n := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp [B, t0, t1, t2]
    · simp only [B, t0, t1, t2, hn, ↓reduceIte]; ring
  rw [hdecomp]
  have hsum_all : Summable fun n => t0 n + t1 n + t2 n := (ht0_sum.add ht1_sum).add ht2_sum
  refine ⟨hsum_all, ?_⟩
  rw [Summable.tsum_add (ht0_sum.add ht1_sum) ht2_sum, Summable.tsum_add ht0_sum ht1_sum, ht0_tsum]
  dsimp only [C_sum]
  nlinarith

/-! ### Section 4: Weighted slit `L¹` bound `eq:K15` in witness form -/

lemma one_add_sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 + Real.sqrt (x + y) ≤ (1 + Real.sqrt x) * (1 + Real.sqrt y) := by
  have hsq : Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    have h2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
    nlinarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
  nlinarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

lemma aestronglyMeasurable_p4SlitSlice (hk : K1PosHyp) {bt a : ℝ} (hbt : 0 < bt) (ha : 100 ≤ a)
    {N μ j k : ℕ} (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    AEStronglyMeasurable (p4SlitSlice bt a Φ N μ j k) (volume.restrict (Ioi bt)) := by
  set Δ : ℝ := (j : ℝ) / (2 * a)
  have hterm_cont : ∀ n : ℕ, ContinuousOn
      (fun x : ℝ => multCoeff (a * Δ) (p4Slit (slitV bt x)).P n * h8F a Φ N μ (j + k + n) (x : ℂ))
      (Ioi bt) := by
    intro n
    have h1 : ContinuousOn (fun x : ℝ => multCoeff (a * Δ) (p4Slit (slitV bt x)).P n) (Ioi bt) := by
      have hmaps : MapsTo (fun x : ℝ => -Complex.I * ((slitV bt x : ℝ) : ℂ)) (Ioi bt)
          ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
        intro x hx
        have hv := slitV_mem_Ioo hbt hx
        refine ⟨by simp, ?_⟩
        rintro (h | h)
        · have := congrArg Complex.im h; simp at this; linarith [hv.2]
        · have := congrArg Complex.im h; simp at this; linarith [hv.1]
      have hc := (multCoeff_p4DataHat_continuousOn hk (a * Δ) n).comp
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (slitV_continuousOn bt)))
        hmaps
      refine hc.congr fun x hx => ?_
      have hv := slitV_mem_Ioo hbt hx
      dsimp only [Function.comp_def, Pi.mul_apply]
      rw [p4DataHat_slit hv.1.le hv.2]
    have h2 : ContinuousOn (fun x : ℝ => h8F a Φ N μ (j + k + n) (x : ℂ)) (Ioi bt) :=
      (h8F_continuousOn_strip (by linarith) hΦ hN1 μ (j + k + n)).comp
        Complex.continuous_ofReal.continuousOn (fun x _ => by simp)
    exact h1.mul h2
  have hpart_meas : ∀ M : ℕ, AEStronglyMeasurable
      (fun x : ℝ => ∑ n ∈ Finset.range M,
        multCoeff (a * Δ) (p4Slit (slitV bt x)).P n * h8F a Φ N μ (j + k + n) (x : ℂ))
      (volume.restrict (Ioi bt)) := fun M =>
    Finset.aestronglyMeasurable_fun_sum _ fun n _ =>
      (hterm_cont n).aestronglyMeasurable measurableSet_Ioi
  refine aestronglyMeasurable_of_tendsto_ae atTop hpart_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hv := slitV_mem_Ioo hbt hx
  have hw : ‖(p4Slit (slitV bt x)).w‖ < 1 := by
    rw [← p4DataHat_slit hv.1.le hv.2]
    refine norm_p4DataHat_w_lt_one_closed hk (by simp) ?_ ?_
    · intro h; have := congrArg Complex.im h; simp at this; linarith [hv.2]
    · intro h; have := congrArg Complex.im h; simp at this; linarith [hv.1]
  set B : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
    ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hsum_m := (p4Slit (slitV bt x)).summable_norm_multCoeff hw (a * Δ)
  have hsum : Summable fun n : ℕ =>
      multCoeff (a * Δ) (p4Slit (slitV bt x)).P n * h8F a Φ N μ (j + k + n) (x : ℂ) := by
    refine Summable.of_norm ((hsum_m.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) (by simp) hΦ) (norm_nonneg _)
  exact hsum.hasSum.tendsto_sum_nat

/-- **`eq:K15` (`spinnotes:K1`(3), witness form, unnormalised, sharper `a²` rate):**
for `bt_lo > 0` and `hk : K1PosHyp`, there is a constant `C > 0` (depending only on `bt_lo` and
`hk`) such that for all `bt ≥ bt_lo`, `a ≥ 100`, `N, μ, j, k : ℕ` with `6 ∣ N`, `1 ≤ N`, `1 ≤ μ`,
`N + μ ≤ a`, `Δ = j / (2a) ≤ 1`, `Φ ∈ SpinTestClass a`, and every measurable `S : ℝ → ℝ` satisfying
`∀ x > bt, ∀ n, ‖multCoeff (a * Δ) (p4Slit (slitV bt x)).P n‖ ≤ exp(a * (S x + slitFx Δ x ((k + n)/a)))`:
the weighted slit integrand is integrable on `(bt, ∞)` and its integral is at most
`C * (1 + √(k / a)) * a² * M[Φ]`. -/
theorem spinZ_eqK15_witness (hk : K1PosHyp) {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt a : ℝ}, bt_lo ≤ bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {S : ℝ → ℝ}, Measurable S →
      (∀ x : ℝ, bt < x → ∀ n : ℕ,
        ‖multCoeff (a * ((j : ℝ) / (2 * a))) (p4Slit (slitV bt x)).P n‖ ≤
          Real.exp (a * (S x + slitFx ((j : ℝ) / (2 * a)) x ((k : ℝ) / a + (n : ℝ) / a)))) →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let f : ℝ → ℝ := fun x =>
        ‖p4SlitSlice bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) * Real.exp (-a * S x)
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨c_e, C_1, hce_pos, hC1_pos, hrad⟩ := p4Slit_second_radius_bound hk hlo
  obtain ⟨C_sum, hCsum_pos, hCsum⟩ :=
    summable_and_tsum_slit_envelope_le (M₁ := 4 * C_1 / c_e) (M₂ := 6144 / c_e ^ 4)
      (by positivity) (by positivity)
  obtain ⟨C_F29, hCF29_pos, hF29⟩ := spinZ_eqF29
  refine ⟨C_F29 * C_sum, by positivity,
    fun {bt a} hbt ha {N μ j k} hN hN1 hμ hNμ hΔ {Φ} hΦ {S} hS_meas hwit => ?_⟩
  intro Δ f
  have hbt_pos : 0 < bt := lt_of_lt_of_le hlo hbt
  have ha_pos : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hM_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  let B_env : ℕ → ℝ := fun n =>
    if n = 0 then 1
    else min 1 ((4 * C_1 / c_e * a / (n : ℝ)) ^ 2) + min 1 (6144 / c_e ^ 4 / (n : ℝ) ^ 4)
  have hB_nn : ∀ n : ℕ, 0 ≤ B_env n := fun n => by
    by_cases hn : n = 0
    · simp [B_env, hn]
    · simp only [B_env, hn, ↓reduceIte]
      exact add_nonneg (le_min zero_le_one (sq_nonneg _)) (le_min zero_le_one (by positivity))
  obtain ⟨hB_sum, hB_tsum⟩ := hCsum (show 1 ≤ a by linarith)
  let fF29 : ℕ → ℝ → ℝ := fun n x =>
    ‖h8F a Φ N μ (j + (k + n)) (x : ℂ)‖ * slitW0 x *
      Real.exp (4 * π * a * (Real.sqrt (x ^ 2 + Δ + ((k + n : ℕ) : ℝ) / (2 * a)) + x))
  have hfF29_nn : ∀ n x, 0 ≤ fF29 n x := fun n x =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (slitW0_nonneg x)) (Real.exp_pos _).le
  have hfF29_meas : ∀ n : ℕ, Measurable (fun x => ENNReal.ofReal (B_env n * fF29 n x)) := by
    intro n
    have hcont_h8 : Continuous (fun x : ℝ => ‖h8F a Φ N μ (j + (k + n)) (x : ℂ)‖) := by
      have heq : (fun x : ℝ => ‖h8F a Φ N μ (j + (k + n)) (x : ℂ)‖) =
          fun x => |h8Shift a Φ N μ (j + (k + n)) x| := by
        ext x; rw [h8F_eq_shift_real ha_pos hΦ N μ (j + (k + n)) x, Complex.norm_real, Real.norm_eq_abs]
      rw [heq]; exact (continuous_h8Shift hΦ N μ (j + (k + n))).abs
    have hcont_w : Continuous slitW0 := by
      unfold slitW0
      exact (continuous_const.min (continuous_pow 2)).div (continuous_const.add continuous_abs)
        fun x => by positivity
    have hcont_e : Continuous (fun x : ℝ =>
        Real.exp (4 * π * a * (Real.sqrt (x ^ 2 + Δ + ((k + n : ℕ) : ℝ) / (2 * a)) + x))) := by
      fun_prop
    have hcont : Continuous (fun x => B_env n * fF29 n x) :=
      continuous_const.mul ((hcont_h8.mul hcont_w).mul hcont_e)
    exact ENNReal.continuous_ofReal.comp hcont |>.measurable
  -- Pointwise domination `ENNReal.ofReal (f x) ≤ ∑' n, ENNReal.ofReal (B_env n * fF29 n x)` on `Ioi bt`
  have hpt : ∀ x ∈ Ioi bt, ENNReal.ofReal (f x) ≤ ∑' n : ℕ, ENNReal.ofReal (B_env n * fF29 n x) := by
    intro x hx
    have hx_gt : bt < x := hx
    have hx_pos : 0 < x := hbt_pos.trans hx_gt
    set v : ℝ := slitV bt x with hv_def
    have hv : v ∈ Ioo (0 : ℝ) 1 := slitV_mem_Ioo hbt_pos hx_gt
    have hxv : slitX (aOfBt bt) v = x := slitX_slitV hbt_pos hx_gt
    obtain ⟨hea_ge, hρw, hP_bd⟩ := hrad hbt v hv
    rw [hxv] at hea_ge hP_bd
    have hgn : ∀ n : ℕ,
        (1 + x)⁻¹ ^ 8 * ‖multCoeff (a * Δ) (p4Slit v).P n‖ *
            Real.exp (-a * slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a) - a * S x) ≤ B_env n := fun n =>
      p4Slit_gn_envelope_bound hce_pos hC1_pos ha_pos hΔ0 hΔ hx_pos.le
        hea_ge hρw hP_bd (hwit x hx_gt) n
    have hw_lt1 : ‖(p4Slit v).w‖ < 1 := by
      rw [← p4DataHat_slit hv.1.le hv.2]
      refine norm_p4DataHat_w_lt_one_closed hk (by simp) ?_ ?_
      · intro h; have := congrArg Complex.im h; simp at this; linarith [hv.2]
      · intro h; have := congrArg Complex.im h; simp at this; linarith [hv.1]
    set B_h8 : ℝ := 204800 * π ^ 2 * (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 *
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
    have hsum_m := (p4Slit v).summable_norm_multCoeff hw_lt1 (a * Δ)
    have hsum_term : Summable fun n : ℕ =>
        ‖multCoeff (a * Δ) (p4Slit v).P n * h8F a Φ N μ (j + k + n) (x : ℂ)‖ :=
      (hsum_m.mul_right B_h8).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_h8F_le_muPlus ha hN hN1 hμ (j + k + n) (by simp) hΦ) (norm_nonneg _)
    set W_x : ℝ := (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) * Real.exp (-a * S x)
    have hWx_nn : 0 ≤ W_x := by
      have := slitW0_nonneg x; positivity
    have hnorm_slice : ‖p4SlitSlice bt a Φ N μ j k x‖ ≤
        ∑' n : ℕ, ‖multCoeff (a * Δ) (p4Slit v).P n * h8F a Φ N μ (j + k + n) (x : ℂ)‖ :=
      norm_tsum_le_tsum_norm hsum_term
    have hf_le_tsum : f x ≤ ∑' n : ℕ,
        ‖multCoeff (a * Δ) (p4Slit v).P n * h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x := by
      calc f x = ‖p4SlitSlice bt a Φ N μ j k x‖ * W_x := by dsimp [f, W_x]; ring
        _ ≤ (∑' n, ‖multCoeff (a * Δ) (p4Slit v).P n * h8F a Φ N μ (j + k + n) (x : ℂ)‖) * W_x :=
            mul_le_mul_of_nonneg_right hnorm_slice hWx_nn
        _ = ∑' n, ‖multCoeff (a * Δ) (p4Slit v).P n * h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x :=
            tsum_mul_right.symm
    have hterm_le : ∀ n : ℕ,
        ‖multCoeff (a * Δ) (p4Slit v).P n * h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x ≤
          B_env n * fF29 n x := by
      intro n
      have harg_eq : x ^ 2 + Δ + ((k + n : ℕ) : ℝ) / (2 * a) =
          x ^ 2 + Δ + ((k : ℝ) / a + (n : ℝ) / a) / 2 := by
        push_cast; field_simp [ha_pos.ne']
      have hexp_eq : Real.exp (12 * a * spinL Δ x) * Real.exp (-a * S x) =
          Real.exp (-a * slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a) - a * S x) *
            Real.exp (4 * π * a * (Real.sqrt (x ^ 2 + Δ + ((k + n : ℕ) : ℝ) / (2 * a)) + x)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        unfold spinL slitFx
        rw [abs_of_pos hx_pos, harg_eq]
        ring
      have hrew : ‖multCoeff (a * Δ) (p4Slit v).P n * h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x =
          ((1 + x)⁻¹ ^ 8 * ‖multCoeff (a * Δ) (p4Slit v).P n‖ *
            Real.exp (-a * slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a) - a * S x)) * fF29 n x := by
        dsimp only [W_x, fF29]
        rw [norm_mul, show j + (k + n) = j + k + n by omega]
        have h1 : slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8 * Real.exp (-a * S x) =
            (1 + x)⁻¹ ^ 8 * slitW0 x * (Real.exp (12 * a * spinL Δ x) * Real.exp (-a * S x)) := by
          rw [inv_pow]; ring
        rw [h1, hexp_eq]
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (hgn n) (hfF29_nn n x)
    calc ENNReal.ofReal (f x)
        ≤ ENNReal.ofReal (∑' n, ‖multCoeff (a * Δ) (p4Slit v).P n *
            h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x) := ENNReal.ofReal_le_ofReal hf_le_tsum
      _ = ∑' n, ENNReal.ofReal (‖multCoeff (a * Δ) (p4Slit v).P n *
            h8F a Φ N μ (j + k + n) (x : ℂ)‖ * W_x) :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) hWx_nn)
            (hsum_term.mul_right W_x)
      _ ≤ ∑' n, ENNReal.ofReal (B_env n * fF29 n x) :=
          tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hterm_le n)
  -- Tonelli + `spinZ_eqF29`
  have hlint_le : ∫⁻ x in Ioi bt, ENNReal.ofReal (f x) ≤
      ENNReal.ofReal (C_F29 * C_sum * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
    have hstep1 : ∫⁻ x in Ioi bt, ENNReal.ofReal (f x) ≤
        ∫⁻ x in Ioi bt, ∑' n : ℕ, ENNReal.ofReal (B_env n * fF29 n x) :=
      setLIntegral_mono' measurableSet_Ioi hpt
    rw [lintegral_tsum (fun n => (hfF29_meas n).aemeasurable)] at hstep1
    have hterm_int : ∀ n : ℕ,
        ∫⁻ x in Ioi bt, ENNReal.ofReal (B_env n * fF29 n x) ≤
          ENNReal.ofReal ((C_F29 * a * (1 + Real.sqrt ((k : ℝ) / a)) *
            ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            ((1 + Real.sqrt ((n : ℝ) / a)) * B_env n)) := by
      intro n
      obtain ⟨hInt_n, hBnd_n⟩ := hF29 ha hNμ hΔ hbt_pos.le (ℓ := k + n) hΦ
      have hInt_Bn : IntegrableOn (fun x => B_env n * fF29 n x) (Ioi bt) :=
        hInt_n.const_mul (B_env n)
      rw [← ofReal_integral_eq_lintegral_ofReal hInt_Bn
        (Eventually.of_forall fun x => mul_nonneg (hB_nn n) (hfF29_nn n x))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_const_mul]
      have hsqrt_split : 1 + Real.sqrt (((k + n : ℕ) : ℝ) / a) ≤
          (1 + Real.sqrt ((k : ℝ) / a)) * (1 + Real.sqrt ((n : ℝ) / a)) := by
        have hadd : ((k + n : ℕ) : ℝ) / a = (k : ℝ) / a + (n : ℝ) / a := by push_cast; ring
        rw [hadd]
        exact one_add_sqrt_add_le (by positivity) (by positivity)
      calc B_env n * ∫ x in Ioi bt, fF29 n x
          ≤ B_env n * (C_F29 * a * (1 + Real.sqrt (((k + n : ℕ) : ℝ) / a)) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
            mul_le_mul_of_nonneg_left hBnd_n (hB_nn n)
        _ ≤ B_env n * (C_F29 * a * ((1 + Real.sqrt ((k : ℝ) / a)) * (1 + Real.sqrt ((n : ℝ) / a))) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
            have h1 : C_F29 * a * (1 + Real.sqrt (((k + n : ℕ) : ℝ) / a)) *
                  ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) ≤
                C_F29 * a * ((1 + Real.sqrt ((k : ℝ) / a)) * (1 + Real.sqrt ((n : ℝ) / a))) *
                  ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
              gcongr
            exact mul_le_mul_of_nonneg_left h1 (hB_nn n)
        _ = (C_F29 * a * (1 + Real.sqrt ((k : ℝ) / a)) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            ((1 + Real.sqrt ((n : ℝ) / a)) * B_env n) := by ring
    set P : ℝ := C_F29 * a * (1 + Real.sqrt ((k : ℝ) / a)) *
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
    have hP_nn : 0 ≤ P := by positivity
    calc ∫⁻ x in Ioi bt, ENNReal.ofReal (f x)
        ≤ ∑' n : ℕ, ∫⁻ x in Ioi bt, ENNReal.ofReal (B_env n * fF29 n x) := hstep1
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (P * ((1 + Real.sqrt ((n : ℝ) / a)) * B_env n)) :=
          tsum_le_tsum hterm_int
      _ = ENNReal.ofReal (∑' n : ℕ, P * ((1 + Real.sqrt ((n : ℝ) / a)) * B_env n)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hP_nn
            (mul_nonneg (by positivity) (hB_nn n))) (hB_sum.mul_left P)).symm
      _ ≤ ENNReal.ofReal (C_F29 * C_sum * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
            ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left]
          calc P * ∑' n : ℕ, (1 + Real.sqrt ((n : ℝ) / a)) * B_env n
              ≤ P * (C_sum * a) := mul_le_mul_of_nonneg_left hB_tsum hP_nn
            _ = C_F29 * C_sum * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
                  ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by dsimp [P]; ring
  -- Measurability & Integrability of `f` on `Ioi bt`
  have hf_nn : ∀ x ∈ Ioi bt, 0 ≤ f x := fun x hx => by
    have hx0 : 0 < x := hbt_pos.trans hx
    have hw := slitW0_nonneg x
    dsimp [f]; positivity
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi bt)) := by
    have h1 := (aestronglyMeasurable_p4SlitSlice hk hbt_pos ha (j := j) (k := k) hN hN1 hμ hΦ).norm
    have h2 : ContinuousOn (fun x : ℝ => slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8)
        (Ioi bt) := by
      have hw : Continuous slitW0 := by
        unfold slitW0
        exact (continuous_const.min (continuous_pow 2)).div (continuous_const.add continuous_abs)
          fun x => by positivity
      have he : Continuous (fun x : ℝ => Real.exp (12 * a * spinL Δ x)) := by
        unfold spinL; fun_prop
      exact ((hw.mul he).continuousOn).div (by fun_prop)
        (fun x hx => by have : 0 < x := hbt_pos.trans hx; positivity)
    have h3 : Measurable (fun x : ℝ => Real.exp (-a * S x)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hS_meas)
    exact (h1.mul (h2.aestronglyMeasurable measurableSet_Ioi)).mul h3.aestronglyMeasurable
  have hf_int : IntegrableOn f (Ioi bt) := by
    refine ⟨hf_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hf_nn x hx)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hf_nn x hx)] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le

/-- **`eq:K15` (`spinnotes:K1`(3), normalised witness form):**
for any measurable scaling `H : ℝ → ℂ` (e.g. `H x = Δ * (p4Slit (slitV bt x)).h`) and any
measurable real-valued `S : ℝ → ℝ` bounding the normalised coefficients
`mbar_n(x) = exp(-a * H x) * m_n(-i v(x))` by `exp(a * (S x + f_x(u_0 + n / a)))`:
`∫_{b_t}^∞ ‖exp(-a H x) F^{(M_4, k)}_{Φ, j}(x + i0^+)‖ (w_slit(x)/(1+x)^8) exp(-a S x) dx ≤ C (1 + √(k/a)) a² M[Φ]`.
Reduces directly to `spinZ_eqK15_witness` via `S_raw x = S x + (H x).re` (never claiming `mbar_0 = 1`). -/
theorem spinZ_eqK15_norm_witness (hk : K1PosHyp) {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt a : ℝ}, bt_lo ≤ bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {H : ℝ → ℂ} {S : ℝ → ℝ}, Measurable (fun x => (H x).re) → Measurable S →
      (∀ x : ℝ, bt < x → ∀ n : ℕ,
        ‖Complex.exp (-(a : ℂ) * H x) *
            multCoeff (a * ((j : ℝ) / (2 * a))) (p4Slit (slitV bt x)).P n‖ ≤
          Real.exp (a * (S x + slitFx ((j : ℝ) / (2 * a)) x ((k : ℝ) / a + (n : ℝ) / a)))) →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let f : ℝ → ℝ := fun x =>
        ‖Complex.exp (-(a : ℂ) * H x) * p4SlitSlice bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) * Real.exp (-a * S x)
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC_pos, hK15⟩ := spinZ_eqK15_witness hk hlo
  refine ⟨C, hC_pos, fun {bt a} hbt ha {N μ j k} hN hN1 hμ hNμ hΔ {Φ} hΦ {H S} hH_meas hS_meas hwit => ?_⟩
  intro Δ f
  let S_raw : ℝ → ℝ := fun x => S x + (H x).re
  have hSraw_meas : Measurable S_raw := hS_meas.add hH_meas
  have hwit_raw : ∀ x : ℝ, bt < x → ∀ n : ℕ,
      ‖multCoeff (a * Δ) (p4Slit (slitV bt x)).P n‖ ≤
        Real.exp (a * (S_raw x + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a))) := by
    intro x hx n
    have h1 := hwit x hx n
    rw [norm_mul, Complex.norm_exp, show (-(a : ℂ) * H x).re = -a * (H x).re by
      rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a * (H x).re)).le
    have hlhs : Real.exp (a * (H x).re) *
        (Real.exp (-a * (H x).re) * ‖multCoeff (a * Δ) (p4Slit (slitV bt x)).P n‖) =
        ‖multCoeff (a * Δ) (p4Slit (slitV bt x)).P n‖ := by
      rw [← mul_assoc, ← Real.exp_add, show a * (H x).re + -a * (H x).re = 0 by ring,
        Real.exp_zero, one_mul]
    have hrhs : Real.exp (a * (H x).re) *
        Real.exp (a * (S x + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a))) =
        Real.exp (a * (S_raw x + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a))) := by
      rw [← Real.exp_add]; congr 1; dsimp [S_raw]; ring
    rwa [hlhs, hrhs] at h2
  have hres := hK15 hbt ha hN hN1 hμ hNμ hΔ hΦ hSraw_meas hwit_raw
  have hf_eq : f = fun x =>
      ‖p4SlitSlice bt a Φ N μ j k x‖ *
        (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) * Real.exp (-a * S_raw x) := by
    ext x
    dsimp only [f, S_raw]
    rw [norm_mul, Complex.norm_exp, show (-(a : ℂ) * H x).re = -a * (H x).re by
      rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]]
    have hexp : Real.exp (-a * (H x).re) * Real.exp (-a * S x) =
        Real.exp (-a * (S x + (H x).re)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-a * (H x).re) * ‖p4SlitSlice bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) * Real.exp (-a * S x)
        = ‖p4SlitSlice bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
          (Real.exp (-a * (H x).re) * Real.exp (-a * S x)) := by ring
      _ = _ := by rw [hexp]
  rwa [hf_eq]

/-- **Admissible Cauchy witness predicate on the holomorphy disc `|w q| < 1` for `P_4`**
(`spinnotes:K1`(3), TeX remark after the K.1(3) proof): allows an arbitrary positive tolerance
`ε > 0` (no attaining radius required). -/
def IsP4SlitCauchyWitness (bt Δ u₀ : ℝ) (S : ℝ → ℝ) : Prop :=
  ∀ v ∈ Ioo (0 : ℝ) 1, ∀ u : ℝ, 0 ≤ u → ∀ ε : ℝ, 0 < ε →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ * ‖(p4Slit v).w‖ < 1 ∧ ∀ θ : ℝ,
      -u * Real.log ρ +
        ((Δ : ℂ) * (p4Slit v).P ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
          (Δ : ℂ) * (p4Slit v).h).re -
        slitFx Δ (slitX (aOfBt bt) v) (u₀ + u) ≤ S v + ε

/-- `IsP4SlitCauchyWitness` implies the normalised coefficient bound for every `n : ℕ`
(by Cauchy on `|w q| < 1` and letting `ε ↓ 0`). -/
lemma norm_mbar_le_of_isP4SlitCauchyWitness {bt a Δ u₀ : ℝ} {S : ℝ → ℝ}
    (ha : 0 < a) (hbt : 0 < bt) (hwit : IsP4SlitCauchyWitness bt Δ u₀ S)
    {x : ℝ} (hx : bt < x) (n : ℕ) :
    let v : ℝ := slitV bt x
    ‖Complex.exp (-(a : ℂ) * ((Δ : ℂ) * (p4Slit v).h)) *
        multCoeff (a * Δ) (p4Slit v).P n‖ ≤
      Real.exp (a * (S v + slitFx Δ x (u₀ + (n : ℝ) / a))) := by
  intro v
  have hv : v ∈ Ioo (0 : ℝ) 1 := slitV_mem_Ioo hbt hx
  have hxv : slitX (aOfBt bt) v = x := slitX_slitV hbt hx
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      ‖Complex.exp (-(a : ℂ) * ((Δ : ℂ) * (p4Slit v).h)) *
          multCoeff (a * Δ) (p4Slit v).P n‖ ≤
        Real.exp (a * (S v + slitFx Δ x (u₀ + (n : ℝ) / a) + ε)) := by
    intro ε hε
    obtain ⟨ρ, hρ_pos, hρw, hρ_bd⟩ := hwit v hv ((n : ℝ) / a) (by positivity) ε hε
    set M : ℝ := S v + slitFx Δ x (u₀ + (n : ℝ) / a) + ε + ((n : ℝ) / a) * Real.log ρ +
      ((Δ : ℂ) * (p4Slit v).h).re
    have hM : ∀ θ : ℝ,
        ((Δ : ℂ) * (p4Slit v).P ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re ≤ M := by
      intro θ
      have h1 := hρ_bd θ
      rw [hxv, Complex.sub_re] at h1
      dsimp only [M]; linarith
    have hC := (p4Slit v).norm_multCoeff_mul_cauchy_disc ha.le hρ_pos hρw hM n
    rw [norm_mul, Complex.norm_exp, show (-(a : ℂ) * ((Δ : ℂ) * (p4Slit v).h)).re =
      -a * ((Δ : ℂ) * (p4Slit v).h).re by rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]]
    calc Real.exp (-a * ((Δ : ℂ) * (p4Slit v).h).re) * ‖multCoeff (a * Δ) (p4Slit v).P n‖
        ≤ Real.exp (-a * ((Δ : ℂ) * (p4Slit v).h).re) * (ρ⁻¹ ^ n * Real.exp (a * M)) :=
          mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le
      _ = Real.exp (a * (S v + slitFx Δ x (u₀ + (n : ℝ) / a) + ε)) := by
          have hρ_pow : ρ⁻¹ ^ n = Real.exp (-(n : ℝ) * Real.log ρ) := by
            conv_lhs => rw [← Real.exp_log hρ_pos]
            rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
          rw [hρ_pow, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 1
          dsimp only [M]
          field_simp [ha.ne']
          ring
  have htend : Tendsto (fun ε : ℝ => Real.exp (a * (S v + slitFx Δ x (u₀ + (n : ℝ) / a) + ε)))
      (𝓝[>] 0) (𝓝 (Real.exp (a * (S v + slitFx Δ x (u₀ + (n : ℝ) / a))))) := by
    have hc : Continuous (fun ε : ℝ => Real.exp (a * (S v + slitFx Δ x (u₀ + (n : ℝ) / a) + ε))) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hle_eps ε hε)

/-- Measurability of `x ↦ (Δ * (p4Slit (slitV bt x)).h).re` on `ℝ` (truncated to `0` on `x ≤ bt`). -/
lemma measurable_p4Slit_h_re (hk : K1PosHyp) {bt : ℝ} (hbt : 0 < bt) (Δ : ℝ) :
    Measurable (fun x : ℝ => if bt < x then ((Δ : ℂ) * (p4Slit (slitV bt x)).h).re else 0) := by
  have hcont : ContinuousOn (fun x : ℝ => ((Δ : ℂ) * (p4Slit (slitV bt x)).h).re) (Ioi bt) := by
    have hmaps : MapsTo (fun x : ℝ => -Complex.I * ((slitV bt x : ℝ) : ℂ)) (Ioi bt)
        ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
      intro x hx
      have hv := slitV_mem_Ioo hbt hx
      refine ⟨by simp, ?_⟩
      rintro (h | h)
      · have := congrArg Complex.im h; simp at this; linarith [hv.2]
      · have := congrArg Complex.im h; simp at this; linarith [hv.1]
    obtain ⟨hg1, hA4, hw, hg2, hg3, hqs⟩ := p4DataHat_fields_continuousOn
    have hh_hat : ContinuousOn (fun ζ : ℂ => (p4DataHat ζ).h)
        ({ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I}) := by
      intro ζ hζ
      have hne : 1 - (p4DataHat ζ).w * (p4DataHat ζ).qs ≠ 0 :=
        sub_ne_zero.mpr ((p4DataHat ζ).w_mul_qs_ne_one
          (norm_p4DataHat_w_lt_one_closed hk hζ.1 (fun h => hζ.2 (Or.inl h))
            (fun h => hζ.2 (Or.inr h)))
          (norm_p4DataHat_qs_le_one hζ.1)).symm
      have h1 := (hg1 ζ hζ).mul (hqs ζ hζ)
      have hnum := (hw ζ hζ).mul (hqs ζ hζ)
      have hden := (continuousWithinAt_const (b := (1 : ℂ))).sub hnum
      have hA := (hA4 ζ hζ).mul ((hnum.div hden hne).sub (hnum.div (hden.pow 2) (pow_ne_zero 2 hne)))
      have h2 := (hg2 ζ hζ).mul (((hqs ζ hζ).pow 2).sub
        (((continuousWithinAt_const (b := (2 : ℂ))).mul (hqs ζ hζ)).mul (hqs ζ hζ)))
      have h3 := (hg3 ζ hζ).mul (((hqs ζ hζ).pow 3).sub
        (((continuousWithinAt_const (b := (3 : ℂ))).mul ((hqs ζ hζ).pow 2)).mul (hqs ζ hζ)))
      exact ((h1.add hA).add h2).add h3
    have hc := hh_hat.comp
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (slitV_continuousOn bt)))
      hmaps
    have hc' : ContinuousOn (fun x : ℝ => (p4Slit (slitV bt x)).h) (Ioi bt) :=
      hc.congr fun x hx => by
        have hv := slitV_mem_Ioo hbt hx
        dsimp only [Function.comp_def, Pi.mul_apply]
        rw [p4DataHat_slit hv.1.le hv.2]
    exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hc')
  refine measurable_of_isOpen fun U hU => ?_
  by_cases h0 : (0 : ℝ) ∈ U
  · have hpre : (fun x : ℝ => if bt < x then ((Δ : ℂ) * (p4Slit (slitV bt x)).h).re else 0) ⁻¹' U =
        ((Ioi bt) ∩ (fun x : ℝ => ((Δ : ℂ) * (p4Slit (slitV bt x)).h).re) ⁻¹' U) ∪ (Ioi bt)ᶜ := by
      ext x; by_cases hx : bt < x <;> simp [hx, h0, Set.mem_Ioi]
      exact not_lt.mp hx
    rw [hpre]
    exact (hcont.isOpen_inter_preimage isOpen_Ioi hU).measurableSet.union measurableSet_Ioi.compl
  · have hpre : (fun x : ℝ => if bt < x then ((Δ : ℂ) * (p4Slit (slitV bt x)).h).re else 0) ⁻¹' U =
        (Ioi bt) ∩ (fun x : ℝ => ((Δ : ℂ) * (p4Slit (slitV bt x)).h).re) ⁻¹' U := by
      ext x; by_cases hx : bt < x <;> simp [hx, h0, Set.mem_Ioi]
    rw [hpre]
    exact (hcont.isOpen_inter_preimage isOpen_Ioi hU).measurableSet

/-- **`eq:K15` (`spinnotes:K1`(3), admissible Cauchy witness form):**
for any measurable `S : ℝ → ℝ` satisfying `IsP4SlitCauchyWitness bt Δ (k / a) S`,
`∫_{bt}^∞ ‖exp(-a Δ h_4(-i v(x))) * F^{(M_4, k)}_{Φ, j}(x + i0^+)‖ (w_slit(x)/(1+x)^8) exp(-a S(v(x))) dx ≤ C (1 + √(k/a)) a² M[Φ]`. -/
theorem spinZ_eqK15_of_admissibleCauchy (hk : K1PosHyp) {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {bt a : ℝ}, bt_lo ≤ bt → 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {S : ℝ → ℝ}, Measurable S →
      IsP4SlitCauchyWitness bt ((j : ℝ) / (2 * a)) ((k : ℝ) / a) S →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let f : ℝ → ℝ := fun x =>
        ‖Complex.exp (-(a : ℂ) * ((Δ : ℂ) * (p4Slit (slitV bt x)).h)) *
            p4SlitSlice bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
          Real.exp (-a * S (slitV bt x))
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC_pos, hK15⟩ := spinZ_eqK15_norm_witness hk hlo
  refine ⟨C, hC_pos, fun {bt a} hbt ha {N μ j k} hN hN1 hμ hNμ hΔ {Φ} hΦ {S} hS_meas hwit => ?_⟩
  intro Δ f
  have hbt_pos : 0 < bt := lt_of_lt_of_le hlo hbt
  let H : ℝ → ℂ := fun x => if bt < x then (Δ : ℂ) * (p4Slit (slitV bt x)).h else 0
  have hH_meas : Measurable (fun x => (H x).re) := by
    have heq : (fun x => (H x).re) =
        fun x => if bt < x then ((Δ : ℂ) * (p4Slit (slitV bt x)).h).re else 0 := by
      ext x; dsimp only [H]; split_ifs <;> simp
    rw [heq]; exact measurable_p4Slit_h_re hk hbt_pos Δ
  have hSv_meas : Measurable (fun x => S (slitV bt x)) :=
    hS_meas.comp ((Real.continuous_sqrt.comp (by fun_prop)).div (by fun_prop)
      (fun x => (Real.cosh_pos _).ne')).measurable
  have hcoef : ∀ x : ℝ, bt < x → ∀ n : ℕ,
      ‖Complex.exp (-(a : ℂ) * H x) * multCoeff (a * Δ) (p4Slit (slitV bt x)).P n‖ ≤
        Real.exp (a * (S (slitV bt x) + slitFx Δ x ((k : ℝ) / a + (n : ℝ) / a))) := by
    intro x hx n
    simp only [H, hx, ↓reduceIte]
    exact norm_mbar_le_of_isP4SlitCauchyWitness (by linarith) hbt_pos hwit hx n
  have hres := hK15 hbt ha hN hN1 hμ hNμ hΔ hΦ hH_meas hSv_meas hcoef
  have heq_Ioi : EqOn (fun x =>
      ‖Complex.exp (-(a : ℂ) * H x) * p4SlitSlice bt a Φ N μ j k x‖ *
        (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
        Real.exp (-a * S (slitV bt x))) f (Ioi bt) := fun x hx => by
    have hx' : bt < x := hx
    simp only [H, f, hx', ↓reduceIte]
  refine ⟨hres.1.congr_fun heq_Ioi measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq_Ioi]
  exact hres.2

/-- **`IsSlitMajTrial` implies `IsP4SlitCauchyWitness`** via the exact quadratic identity `eq:K5`
and monotonicity of `f_x` (valid for every shift `u₀ ≥ 0`, and with trial radius
`ρ = exp(-π / (√(x² + Δ) + t)) < 1 < 1 / ‖w‖` automatically inside the holomorphy disc). -/
theorem isP4SlitCauchyWitness_of_isSlitMajTrial (hk : K1PosHyp) {κ Δ u₀ : ℝ} {Tm : ℝ → ℝ}
    (hΔ : 0 ≤ Δ) (hu₀ : 0 ≤ u₀) (hκ : 0 < κ - 2 * Δ)
    (htrial : IsSlitMajTrial (p4Fam Δ) κ Δ Tm) :
    IsP4SlitCauchyWitness (btOf κ Δ) Δ u₀ Tm := by
  have hbt_pos : 0 < btOf κ Δ := by
    unfold btOf
    rw [max_eq_right hκ.le]
    exact Real.sqrt_pos.mpr (by linarith)
  have hA_eq : aOfBt (btOf κ Δ) = AOf κ Δ := rfl
  intro v hv u hu ε hε
  set x : ℝ := slitX (AOf κ Δ) v
  have hx_pos : 0 < x := by
    dsimp [x]; unfold slitX
    refine div_pos (arsinh_pos_of_pos (Real.sqrt_pos.mpr (div_pos ?_ ?_))) Real.pi_pos
    · have hA_pos : 0 < AOf κ Δ := by rw [← hA_eq]; exact aOfBt_pos hbt_pos
      positivity
    · nlinarith [hv.1, hv.2]
  set y : ℝ := Real.sqrt (x ^ 2 + Δ) with hy_def
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by positivity)
  set t : ℝ := Real.sqrt (x ^ 2 + Δ + u / 2) - y with ht_def
  have ht_nn : 0 ≤ t := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  set ρ : ℝ := Real.exp (-π / (y + t)) with hρ_def
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_lt1 : ρ < 1 := by
    rw [hρ_def, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (by linarith)
  have hw_lt1 : ‖(p4Slit v).w‖ < 1 := by
    rw [← p4DataHat_slit hv.1.le hv.2]
    refine norm_p4DataHat_w_lt_one_closed hk (by simp) ?_ ?_
    · intro h; have := congrArg Complex.im h; simp at this; linarith [hv.2]
    · intro h; have := congrArg Complex.im h; simp at this; linarith [hv.1]
  have hρw : ρ * ‖(p4Slit v).w‖ < 1 :=
    (mul_le_mul_of_nonneg_left hw_lt1.le hρ_pos.le).trans_lt (by linarith)
  refine ⟨ρ, hρ_pos, hρw, fun θ => ?_⟩
  have hK5 := eq_K5_trial_identity (x := x) hΔ hu hy_pos
  have htr := (htrial v hv).2 t ht_nn θ
  have hρC : (ρ : ℂ) = Complex.exp (-(π : ℂ) / ((y + t : ℝ) : ℂ)) := by
    rw [hρ_def, Complex.ofReal_exp]; push_cast; rfl
  have hfx_mono : slitFx Δ x u ≤ slitFx Δ x (u₀ + u) := slitFx_mono (by linarith)
  dsimp only [p4Fam] at htr
  rw [← hρC, ← hy_def] at htr
  rw [hA_eq]
  change -u * Real.log ρ +
      ((Δ : ℂ) * (p4Slit v).P ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
        (Δ : ℂ) * (p4Slit v).h).re - slitFx Δ x (u₀ + u) ≤ Tm v + ε
  linarith [hK5, htr, hfx_mono]

/-- **`eq:K15` (`spinnotes:K1`(3), directly from `IsSlitMajTrial (p4Fam Δ) κ Δ Tm`, sharper `a²` rate):**
for `bt_lo > 0`, `κ` and `Δ = j / (2a) ≤ 1` with `0 < κ - 2 Δ` and `bt_lo ≤ btOf κ Δ`,
and any measurable `Tm` satisfying `IsSlitMajTrial (p4Fam Δ) κ Δ Tm` (the exact predicate of
`SpinZEnclosures.k1_slit`):
`∫_{bt}^∞ ‖exp(-a Δ h_4(-i v(x))) F^{(M_4, k)}_{Φ, j}(x + i0^+)‖ (w_slit(x)/(1+x)^8) exp(-a Tm(v(x))) dx ≤ C (1 + √(k/a)) a² M[Φ]`. -/
theorem spinZ_eqK15_of_trial (hk : K1PosHyp) {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ a : ℝ}, 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      0 < κ - 2 * ((j : ℝ) / (2 * a)) → bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {Tm : ℝ → ℝ}, Measurable Tm →
      IsSlitMajTrial (p4Fam ((j : ℝ) / (2 * a))) κ ((j : ℝ) / (2 * a)) Tm →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let bt : ℝ := btOf κ Δ
      let f : ℝ → ℝ := fun x =>
        ‖Complex.exp (-(a : ℂ) * ((Δ : ℂ) * (p4Slit (slitV bt x)).h)) *
            p4SlitSlice bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
          Real.exp (-a * Tm (slitV bt x))
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC_pos, hK15⟩ := spinZ_eqK15_of_admissibleCauchy hk hlo
  refine ⟨C, hC_pos, fun {κ a} ha {N μ j k} hN hN1 hμ hNμ hΔ hκ hbt {Φ} hΦ {Tm} hTm_meas htrial => ?_⟩
  have hΔ0 : 0 ≤ (j : ℝ) / (2 * a) := by positivity
  have hwit := isP4SlitCauchyWitness_of_isSlitMajTrial hk (u₀ := (k : ℝ) / a) hΔ0 (by positivity) hκ htrial
  exact hK15 hbt ha hN hN1 hμ hNμ hΔ hΦ hTm_meas hwit

/-- **`eq:K15` (`spinnotes:K1`(3), literal `a³` display corollary from `IsSlitMajTrial`):**
immediate corollary of `spinZ_eqK15_of_trial` since `a² ≤ a³` for `a ≥ 100`. -/
theorem spinZ_eqK15_of_trial_a3 (hk : K1PosHyp) {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ a : ℝ}, 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      0 < κ - 2 * ((j : ℝ) / (2 * a)) → bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {Tm : ℝ → ℝ}, Measurable Tm →
      IsSlitMajTrial (p4Fam ((j : ℝ) / (2 * a))) κ ((j : ℝ) / (2 * a)) Tm →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let bt : ℝ := btOf κ Δ
      let f : ℝ → ℝ := fun x =>
        ‖Complex.exp (-(a : ℂ) * ((Δ : ℂ) * (p4Slit (slitV bt x)).h)) *
            p4SlitSlice bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
          Real.exp (-a * Tm (slitV bt x))
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 3 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC_pos, hK15⟩ := spinZ_eqK15_of_trial hk hlo
  refine ⟨C, hC_pos, fun {κ a} ha {N μ j k} hN hN1 hμ hNμ hΔ hκ hbt {Φ} hΦ {Tm} hTm_meas htrial => ?_⟩
  obtain ⟨hInt, hBnd⟩ := hK15 ha hN hN1 hμ hNμ hΔ hκ hbt hΦ hTm_meas htrial
  refine ⟨hInt, hBnd.trans ?_⟩
  have ha23 : a ^ 2 ≤ a ^ 3 := by nlinarith
  have hM_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
  gcongr

/-- **Admissible `IsSlitMajCauchy` predicate for `P_4`** (strengthening `SpinZEnclosures.IsSlitMajCauchy`
with the pole-disc admissibility `ρ * ‖(p4Slit v).w‖ < 1`), and its `eq:K15` corollary. -/
def IsP4SlitMajCauchy (κ Δ : ℝ) (Sm : ℝ → ℝ) : Prop :=
  ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ Sm v ∧ ∀ u : ℝ, 0 ≤ u →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ * ‖(p4Slit v).w‖ < 1 ∧ ∀ θ : ℝ,
      -u * Real.log ρ +
        ((p4Fam Δ).slitP v ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re -
        4 * π * (Real.sqrt (slitX (AOf κ Δ) v ^ 2 + Δ + u / 2) -
          Real.sqrt (slitX (AOf κ Δ) v ^ 2 + Δ)) -
        ((p4Fam Δ).slitH v).re ≤ Sm v

/-- **`eq:K15` (`spinnotes:K1`(3), directly from `IsP4SlitMajCauchy`):**
for any measurable `Sm` satisfying `IsP4SlitMajCauchy κ Δ Sm`. -/
theorem spinZ_eqK15_of_cauchy (hk : K1PosHyp) {bt_lo : ℝ} (hlo : 0 < bt_lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ a : ℝ}, 100 ≤ a →
      ∀ {N μ j k : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 →
      0 < κ - 2 * ((j : ℝ) / (2 * a)) → bt_lo ≤ btOf κ ((j : ℝ) / (2 * a)) →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {Sm : ℝ → ℝ}, Measurable Sm →
      IsP4SlitMajCauchy κ ((j : ℝ) / (2 * a)) Sm →
      let Δ : ℝ := (j : ℝ) / (2 * a)
      let bt : ℝ := btOf κ Δ
      let f : ℝ → ℝ := fun x =>
        ‖Complex.exp (-(a : ℂ) * ((Δ : ℂ) * (p4Slit (slitV bt x)).h)) *
            p4SlitSlice bt a Φ N μ j k x‖ *
          (slitW0 x * Real.exp (12 * a * spinL Δ x) / (1 + x) ^ 8) *
          Real.exp (-a * Sm (slitV bt x))
      IntegrableOn f (Ioi bt) ∧
      ∫ x in Ioi bt, f x ≤
        C * (1 + Real.sqrt ((k : ℝ) / a)) * a ^ 2 *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C, hC_pos, hK15⟩ := spinZ_eqK15_of_admissibleCauchy hk hlo
  refine ⟨C, hC_pos, fun {κ a} ha {N μ j k} hN hN1 hμ hNμ hΔ hκ hbt {Φ} hΦ {Sm} hSm_meas hcauchy => ?_⟩
  have hwit : IsP4SlitCauchyWitness (btOf κ ((j : ℝ) / (2 * a))) ((j : ℝ) / (2 * a))
      ((k : ℝ) / a) Sm := by
    intro v hv u hu ε hε
    obtain ⟨ρ, hρ_pos, hρw, hρ_bd⟩ := (hcauchy v hv).2 u hu
    refine ⟨ρ, hρ_pos, hρw, fun θ => ?_⟩
    have h1 := hρ_bd θ
    have hfx_mono : slitFx ((j : ℝ) / (2 * a)) (slitX (AOf κ ((j : ℝ) / (2 * a))) v) u ≤
        slitFx ((j : ℝ) / (2 * a)) (slitX (AOf κ ((j : ℝ) / (2 * a))) v) ((k : ℝ) / a + u) :=
      slitFx_mono (by linarith [show (0 : ℝ) ≤ (k : ℝ) / a by positivity])
    dsimp only [p4Fam] at h1
    rw [show aOfBt (btOf κ ((j : ℝ) / (2 * a))) = AOf κ ((j : ℝ) / (2 * a)) from rfl, Complex.sub_re]
    unfold slitFx at hfx_mono ⊢
    linarith
  exact hK15 hbt ha hN hN1 hμ hNμ hΔ hΦ hSm_meas hwit

/-! ### Dependency checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.hasSum_multCoeff_of_mul_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.hasSum_multCoeff_of_mul_lt_one

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.norm_multCoeff_mul_cauchy_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.P4Data.norm_multCoeff_mul_cauchy_disc

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eq_K5_trial_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eq_K5_trial_identity

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p4Slit_W_le_slitX_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.p4Slit_W_le_slitX_one

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.p4Slit_second_radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.p4Slit_second_radius_bound

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_witness

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_norm_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_norm_witness

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_of_admissibleCauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_of_admissibleCauchy

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_of_trial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_of_trial

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_of_trial_a3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_of_trial_a3

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqK15_of_cauchy

end FormalResearch.ModularBootstrap.Spin.SpinZ
