module

public import FormalResearch.ModularBootstrap.Spin.SpinZEqH13
public import FormalResearch.ModularBootstrap.Spin.SpinZEqK13
public import FormalResearch.ModularBootstrap.Spin.SpinZCsqrt

/-!
# SPIN-Z: Wiener-algebra extension of `isl:eq-H13` (`K1M_N` for holomorphic symbols on a disc)

Paper II, `spinning_integer_multipliers.tex`, `isl:H1`(2), eq. `isl:eq-H13`;
`spinning_integer_exact_slope.tex`, Lemma K.1(2) (`spinnotes:K1`, `eq:K14`);
`SPINZ_PARTL_PLAN.md` §5 (Simplification 5).

The Bromwich representations `bromwich_series_N` / `bromwich_subtracted_N` (`SpinZBromwichSeries`,
`SpinZBromwichSubtract`) already accept any absolutely summable coefficient sequence `m`, and the
real-variable cores `coreA` / `coreB` (`SpinZH13Core`) already accept any continuous real function
`Pr` satisfying `|Pr Y| ≤ W * exp(-2 π ρ v / (v² + Y²))`.  Accordingly, `isl:eq-H13` transfers
directly — with no finite-polynomial truncation or limit passage — to every symbol `P` holomorphic
on a disc `Metric.ball 0 R` (`R > 1`) with `P 0 = 0` and Taylor coefficients in `ℓ¹` bounded by
`W`:

* `norm_wiener_le`: `‖P q‖ ≤ W * ‖q‖` for `‖q‖ ≤ 1`;
* `K1M_N_le_A_wiener` and `K1M_N_le_B_wiener`: Cases A and B for `K1M_N a (multCoeff a P)` with
  explicit affine constant `896 * W + 1536` and `(1 + u)²` prefactor, valid for any majorant `E`
  of the `isl:eq-H11` edge exponent `edgeQuad u Δ r θ + (P (qEdge u Δ r θ)).re`;
* `eqH13_N_wiener` and `eqH13_N_wiener_eRaw`: unified `min 1 (2 * t)` form (for any majorant `E`,
  matching `SpinZEnclosures.IsEdgeMaj`, and for the exact supremum `eRawOf P u Δ`);
* `eqH13_N_P4`: specialisation to the total `P_4` symbol `q ↦ Δ * S.P q` (`S : P4Data`, `‖S.w‖ < 1`,
  `‖S.qs‖ ≤ 1`, Wiener norm `Δ * S.W`).
-/

@[expose] public section

open Complex MeasureTheory Set Finset Metric Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ### Section 1: Properties of `bL u Δ`, `qEdge`, and `eRawOf` -/

/-- `(bL u Δ)² = (u + i/2)² + Δ`. -/
lemma bL_sq (u Δ : ℝ) : bL u Δ ^ 2 = ((u : ℂ) + I / 2) ^ 2 + (Δ : ℂ) :=
  csqrt_sq _

/-- `0 ≤ (bL u Δ).re`. -/
lemma bL_re_nonneg (u Δ : ℝ) : 0 ≤ (bL u Δ).re :=
  csqrt_re_nonneg _

/-- `0 < (bL u Δ).im` for `u ≥ 0` and `Δ < 1/4`. -/
lemma bL_im_pos {u Δ : ℝ} (hu : 0 ≤ u) (hΔ : Δ < 1 / 4) : 0 < (bL u Δ).im := by
  unfold bL
  set z : ℂ := ((u : ℂ) + I / 2) ^ 2 + (Δ : ℂ) with hzdef
  have hzim : z.im = u := by
    simp only [hzdef, pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.div_im,
      Complex.I_re, Complex.I_im]
    norm_num
    ring
  rcases hu.eq_or_lt with rfl | hu0
  · have hzreal : z = (((Δ - 1 / 4 : ℝ) : ℂ)) := by
      simp only [hzdef, Complex.ofReal_zero, zero_add, div_pow, Complex.I_sq]
      push_cast
      ring
    have hzneg : Δ - 1 / 4 < 0 := by linarith
    have hzne : z ≠ 0 := by
      rw [hzreal]
      exact Complex.ofReal_ne_zero.mpr hzneg.ne
    rw [csqrt_im hzne, hzreal, Complex.arg_ofReal_of_neg hzneg, Real.sin_pi_div_two, mul_one]
    exact Real.exp_pos _
  · exact (csqrt_quadrant_of_im_pos (by rwa [hzim])).2

/-- `((bL u Δ).re : ℂ) + (bL u Δ).im * I = bL u Δ`. -/
lemma bL_re_add_im (u Δ : ℝ) : (((bL u Δ).re : ℂ) + ((bL u Δ).im : ℂ) * I) = bL u Δ :=
  Complex.re_add_im (bL u Δ)

/-- `qEdge u Δ r θ` agrees identically with `qRT u (bL u Δ).im r θ`. -/
lemma qEdge_eq_qRT (u Δ r θ : ℝ) : qEdge u Δ r θ = qRT u (bL u Δ).im r θ := by
  unfold qEdge qRT
  rw [neg_mul]

/-- The raw strip-edge exponent set for a general symbol `P : ℂ → ℂ` (`isl:eq-H12`, `eq:K14`). -/
def eRawSetOf (P : ℂ → ℂ) (u Δ : ℝ) : Set ℝ :=
  {x | ∃ r θ : ℝ, 0 ≤ r ∧ -(π / 2) < θ ∧ θ < π / 2 ∧
    x = edgeQuad u Δ r θ + (P (qEdge u Δ r θ)).re}

/-- **`isl:eq-H12` / `eq:K14`**: the raw strip-edge exponent `E_raw(u, Δ)` for a general symbol `P`. -/
noncomputable def eRawOf (P : ℂ → ℂ) (u Δ : ℝ) : ℝ := sSup (eRawSetOf P u Δ)

/-- If `Re P(q) ≤ W` on the closed unit disc `‖q‖ ≤ 1`, then every element of `eRawSetOf P u Δ`
is at most `W`. -/
lemma eRawSetOf_le {P : ℂ → ℂ} {W u Δ : ℝ} (hu : 0 ≤ u) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1 / 4)
    (hPW : ∀ q : ℂ, ‖q‖ ≤ 1 → (P q).re ≤ W) {x : ℝ} (hx : x ∈ eRawSetOf P u Δ) : x ≤ W := by
  obtain ⟨r, θ, hr, hθ, hθ', rfl⟩ := hx
  have hv : 0 < (bL u Δ).im := bL_im_pos hu hΔ1
  have h1 : 0 ≤ 8 * (bL u Δ).im ^ 2 * (u ^ 2 + 1 / 4) * Δ /
      ((1 + 2 * (bL u Δ).im) * (u ^ 2 + (bL u Δ).im ^ 2)) := by positivity
  have h2 : 0 ≤ 2 * (u ^ 2 + 1 / 4) * ((bL u Δ).re ^ 2 + (bL u Δ).im ^ 2) / (bL u Δ).im *
      Real.sin (θ - Real.arctan (-(bL u Δ).re / (bL u Δ).im)) ^ 2 := by positivity
  have hquad : edgeQuad u Δ r θ ≤ 0 := by
    unfold edgeQuad
    dsimp only
    have := mul_nonneg hr (add_nonneg h1 h2)
    linarith
  have hq : ‖qEdge u Δ r θ‖ ≤ 1 := by
    rw [qEdge_eq_qRT]
    exact norm_qRT_le_one hv hr hθ hθ'
  have hP := hPW _ hq
  linarith

lemma bddAbove_eRawSetOf {P : ℂ → ℂ} {W u Δ : ℝ} (hu : 0 ≤ u) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1 / 4)
    (hPW : ∀ q : ℂ, ‖q‖ ≤ 1 → (P q).re ≤ W) : BddAbove (eRawSetOf P u Δ) :=
  ⟨W, fun _ hx => eRawSetOf_le hu hΔ0 hΔ1 hPW hx⟩

/-- Every point of the `(r, θ)` domain lies at or below `eRawOf P u Δ`. -/
lemma le_eRawOf {P : ℂ → ℂ} {W u Δ : ℝ} (hu : 0 ≤ u) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1 / 4)
    (hPW : ∀ q : ℂ, ‖q‖ ≤ 1 → (P q).re ≤ W)
    {r θ : ℝ} (hr : 0 ≤ r) (hθ : -(π / 2) < θ) (hθ' : θ < π / 2) :
    edgeQuad u Δ r θ + (P (qEdge u Δ r θ)).re ≤ eRawOf P u Δ :=
  le_csSup (bddAbove_eRawSetOf hu hΔ0 hΔ1 hPW) ⟨r, θ, hr, hθ, hθ', rfl⟩

/-! ### Section 2: Power-series bound on the unit disc and Bromwich integrand bounds -/

/-- Taylor power-series representation on `Metric.ball 0 ρ` (`0 < ρ`) for any holomorphic `P`. -/
lemma hasSum_taylorCoeff0_ball {ρ : ℝ} (hρ : 0 < ρ) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 ρ)) {q : ℂ} (hq : q ∈ ball (0 : ℂ) ρ) :
    HasSum (fun r : ℕ => (iteratedDeriv r P 0 / r.factorial) * q ^ r) (P q) := by
  have hq_lt : ‖q‖ < ρ := by simpa [mem_ball_zero_iff] using hq
  let R : NNReal := ⟨(‖q‖ + ρ) / 2, by linarith [norm_nonneg q]⟩
  have hR_pos : (0 : NNReal) < R := by
    change (0 : ℝ) < (‖q‖ + ρ) / 2
    linarith [norm_nonneg q]
  have hR_lt : (R : ℝ) < ρ := by
    change (‖q‖ + ρ) / 2 < ρ
    linarith
  have hq_lt_R : ‖q‖ < (R : ℝ) := by
    change ‖q‖ < (‖q‖ + ρ) / 2
    linarith
  have hsub : closedBall (0 : ℂ) (R : ℝ) ⊆ ball (0 : ℂ) ρ := closedBall_subset_ball hR_lt
  have hP_diff : DifferentiableOn ℂ P (closedBall 0 (R : ℝ)) := hP.mono hsub
  have hfps : HasFPowerSeriesOnBall P (cauchyPowerSeries P 0 R) 0 R :=
    hP_diff.hasFPowerSeriesOnBall hR_pos
  have hP_an : AnalyticAt ℂ P 0 := hP.analyticAt (ball_mem_nhds 0 hρ)
  have hfps' : HasFPowerSeriesOnBall P
      (FormalMultilinearSeries.ofScalars ℂ (fun r => iteratedDeriv r P 0 / r.factorial)) 0 R := by
    have h2 : HasFPowerSeriesAt P
        (FormalMultilinearSeries.ofScalars ℂ (fun r => iteratedDeriv r P 0 / r.factorial)) 0 :=
      hP_an.hasFPowerSeriesAt
    exact h2.eq_formalMultilinearSeries hfps.hasFPowerSeriesAt ▸ hfps
  have hq_eball : q ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast hq_lt_R
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
    hfps'.hasSum hq_eball

/-- Wiener-algebra modulus bound on the closed unit disc: `‖P q‖ ≤ W * ‖q‖` for `‖q‖ ≤ 1`. -/
lemma norm_wiener_le {R W : ℝ} (hR : 1 < R) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 R)) (hP0 : P 0 = 0)
    (hp : Summable fun r => ‖iteratedDeriv r P 0 / r.factorial‖)
    (hW : ∑' r, ‖iteratedDeriv r P 0 / r.factorial‖ ≤ W) {q : ℂ} (hq : ‖q‖ ≤ 1) :
    ‖P q‖ ≤ W * ‖q‖ := by
  have hqR : q ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    linarith
  have hsum := hasSum_taylorCoeff0_ball (zero_lt_one.trans hR) hP hqR
  have hpt : ∀ r : ℕ, ‖(iteratedDeriv r P 0 / r.factorial) * q ^ r‖ ≤
      ‖iteratedDeriv r P 0 / r.factorial‖ * ‖q‖ := by
    intro r
    cases r with
    | zero =>
      simp [hP0]
    | succ k =>
      rw [norm_mul, norm_pow]
      have hpow : ‖q‖ ^ (k + 1) ≤ ‖q‖ := by
        calc ‖q‖ ^ (k + 1) ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hq (Nat.succ_pos k)
          _ = ‖q‖ := pow_one _
      exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
  have hs_maj : Summable fun r => ‖iteratedDeriv r P 0 / r.factorial‖ * ‖q‖ := hp.mul_right ‖q‖
  have hs_norm : Summable fun r => ‖(iteratedDeriv r P 0 / r.factorial) * q ^ r‖ :=
    hs_maj.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  rw [← hsum.tsum_eq]
  calc ‖∑' r : ℕ, (iteratedDeriv r P 0 / r.factorial) * q ^ r‖
      ≤ ∑' r : ℕ, ‖(iteratedDeriv r P 0 / r.factorial) * q ^ r‖ := norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' r : ℕ, ‖iteratedDeriv r P 0 / r.factorial‖ * ‖q‖ := hs_norm.tsum_le_tsum hpt hs_maj
    _ = (∑' r : ℕ, ‖iteratedDeriv r P 0 / r.factorial‖) * ‖q‖ := tsum_mul_right
    _ ≤ W * ‖q‖ := mul_le_mul_of_nonneg_right hW (norm_nonneg _)

/-- `‖∑' n, multCoeff a P n * q ^ n‖ = exp(a * Re P(q))` for `q ∈ Metric.ball 0 R`. -/
lemma norm_tsum_multCoeff_ball (a : ℝ) {R : ℝ} (hR : 0 < R) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 R)) {q : ℂ} (hq : q ∈ ball (0 : ℂ) R) :
    ‖∑' n : ℕ, multCoeff a P n * q ^ n‖ = Real.exp (a * (P q).re) := by
  rw [(hasSum_multCoeff_ball hR hP hq).tsum_eq, Complex.norm_exp, Complex.re_ofReal_mul]

/-- Pointwise bound of the `N`-step `isl:eq-H8` integrand for a symbol `P` holomorphic on
`Metric.ball 0 R` (`R > 1`). -/
lemma norm_integrand_A_le_N_ball (a : ℝ) {R : ℝ} (hR : 1 < R) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 R)) {z : ℂ} (hz : 0 < z.re) (t k : ℝ) (ts : ℂ)
    (hk : 0 ≤ k) {N : ℕ} (hN : 1 ≤ N) :
    ‖z ^ (-(1 / 2 : ℂ)) * cexp (2 * π * t * z - 2 * π * (ts + k) / z) *
        (∑' n : ℕ, multCoeff a P n * cexp (-(2 * π) / z) ^ n) *
        (1 - cexp (-(2 * π * (N : ℂ)) / z))‖ ≤
      (N : ℝ) * ‖z‖ ^ (-(1 / 2 : ℝ)) * min 2 (2 * π / ‖z‖) *
        Real.exp ((2 * π * t * z - 2 * π * ts / z).re + a * (P (cexp (-(2 * π) / z))).re) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hq_mem : cexp (-(2 * π) / z) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    exact (bromG_norm_exp_le_one hz).trans_lt hR
  rw [norm_mul, norm_mul, norm_mul, norm_cpow_neg_half hz0,
    norm_tsum_multCoeff_ball a (zero_lt_one.trans hR) hP hq_mem]
  have h1 := norm_cexp_le hz t k ts hk
  have h2 := norm_one_sub_cexp_neg_le_mul hz hN
  rw [Real.exp_add]
  have e1 : 0 ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖cexp (2 * π * t * z - 2 * π * (ts + k) / z)‖ *
        Real.exp (a * (P (cexp (-(2 * π) / z))).re) * ‖1 - cexp (-(2 * π * (N : ℂ)) / z)‖
      ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) * Real.exp ((2 * π * t * z - 2 * π * ts / z).re) *
        Real.exp (a * (P (cexp (-(2 * π) / z))).re) * ((N : ℝ) * min 2 (2 * π / ‖z‖)) := by
        gcongr
    _ = _ := by ring

/-- Pointwise bound of the `N`-step `isl:eq-H9` subtracted integrand for a symbol `P` holomorphic on
`Metric.ball 0 R` (`R > 1`). -/
lemma norm_integrand_B_le_N_ball (a : ℝ) {R : ℝ} (hR : 1 < R) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 R)) {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 < t)
    (k : ℝ) (ts : ℂ) (hk : 0 ≤ k) {N : ℕ} (hN : 1 ≤ N) :
    ‖z ^ (-(1 / 2 : ℂ)) * ((cexp (2 * π * t * z) - 1) * cexp (-(2 * π * (ts + k)) / z)) *
        (∑' n : ℕ, multCoeff a P n * cexp (-(2 * π) / z) ^ n) *
        (1 - cexp (-(2 * π * (N : ℂ)) / z))‖ ≤
      (N : ℝ) * ‖z‖ ^ (-(1 / 2 : ℝ)) * min 2 (2 * π * t * ‖z‖) * min 2 (2 * π / ‖z‖) *
        Real.exp ((2 * π * t * z - 2 * π * ts / z).re + a * (P (cexp (-(2 * π) / z))).re) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hq_mem : cexp (-(2 * π) / z) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    exact (bromG_norm_exp_le_one hz).trans_lt hR
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_cpow_neg_half hz0,
    norm_tsum_multCoeff_ball a (zero_lt_one.trans hR) hP hq_mem]
  have hw : 0 ≤ (2 * π * t * z).re := by
    rw [show (2 * π * t * z : ℂ) = ((2 * π * t : ℝ) : ℂ) * z by push_cast; ring,
      Complex.re_ofReal_mul]
    positivity
  have hnw : ‖(2 * π * t * z : ℂ)‖ = 2 * π * t * ‖z‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    simp [abs_of_pos Real.pi_pos, abs_of_pos ht]
  have h1 := norm_cexp_sub_one_le hw
  rw [hnw] at h1
  have h2 := norm_cexp_neg_le hz k ts hk
  have h3 := norm_one_sub_cexp_neg_le_mul hz hN
  have hre : (2 * π * t * z - 2 * π * ts / z).re =
      (2 * π * t * z).re + (-(2 * π * ts) / z).re := by
    rw [show (2 * π * t * z - 2 * π * ts / z : ℂ) = 2 * π * t * z + (-(2 * π * ts) / z) by ring,
      Complex.add_re]
  rw [hre, Real.exp_add, Real.exp_add]
  have e1 : 0 ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖z‖ ^ (-(1 / 2 : ℝ)) * (‖cexp (2 * π * t * z) - 1‖ *
          ‖cexp (-(2 * π * (ts + k)) / z)‖) * Real.exp (a * (P (cexp (-(2 * π) / z))).re) *
          ‖1 - cexp (-(2 * π * (N : ℂ)) / z)‖
      ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) * ((Real.exp (2 * π * t * z).re * min 2 (2 * π * t * ‖z‖)) *
          Real.exp ((-(2 * π * ts) / z).re)) *
          Real.exp (a * (P (cexp (-(2 * π) / z))).re) * ((N : ℝ) * min 2 (2 * π / ‖z‖)) := by
        gcongr
    _ = _ := by ring

/-! ### Section 3: Bromwich line profile and Wiener-algebra `isl:eq-H13` -/

/-- `Re P(q(z))` on the Bromwich line `z = linePt ρ v Y` for a general symbol `P`. -/
noncomputable def prLineOf (P : ℂ → ℂ) (ρ v Y : ℝ) : ℝ :=
  (P (cexp (-(2 * π : ℂ) / linePt ρ v Y))).re

lemma continuous_prLineOf {R : ℝ} (hR : 1 < R) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 R)) {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 < v) :
    Continuous (prLineOf P ρ v) := by
  have hz : Continuous fun Y : ℝ => linePt ρ v Y := by
    unfold linePt
    exact (by fun_prop : Continuous fun Y : ℝ => (v : ℂ) + (Y : ℂ) * I).div_const _
  have hne : ∀ Y : ℝ, linePt ρ v Y ≠ 0 := fun Y h => by
    have := linePt_re (ρ := ρ) (v := v) Y
    rw [h] at this
    simp at this
    exact (div_pos hv hρ).ne' this.symm
  have hq : Continuous fun Y : ℝ => cexp (-(2 * π : ℂ) / linePt ρ v Y) :=
    Complex.continuous_exp.comp (continuous_const.div hz hne)
  have hq_mem : ∀ Y : ℝ, cexp (-(2 * π : ℂ) / linePt ρ v Y) ∈ ball (0 : ℂ) R := fun Y => by
    rw [mem_ball_zero_iff, norm_q_linePt hρ hv]
    have h1 : Real.exp (-(2 * π * ρ * v / (v ^ 2 + Y ^ 2))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ 2 * π * ρ * v / (v ^ 2 + Y ^ 2) := by positivity
      linarith
    linarith
  have hPq : Continuous fun Y : ℝ => P (cexp (-(2 * π : ℂ) / linePt ρ v Y)) :=
    hP.continuousOn.comp_continuous hq hq_mem
  exact Complex.continuous_re.comp hPq

lemma prLineOf_bounds {R W : ℝ} (hR : 1 < R) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 R)) (hP0 : P 0 = 0)
    (hp : Summable fun r => ‖iteratedDeriv r P 0 / r.factorial‖)
    (hW : ∑' r, ‖iteratedDeriv r P 0 / r.factorial‖ ≤ W)
    {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 < v) (Y : ℝ) :
    prLineOf P ρ v Y ≤ W ∧
      |prLineOf P ρ v Y| ≤ W * Real.exp (-(2 * π * ρ * v / (v ^ 2 + Y ^ 2))) := by
  have hW0 : 0 ≤ W := (tsum_nonneg fun _ => norm_nonneg _).trans hW
  have hq1 : ‖cexp (-(2 * π : ℂ) / linePt ρ v Y)‖ ≤ 1 := by
    rw [norm_q_linePt hρ hv, Real.exp_le_one_iff]
    have : 0 ≤ 2 * π * ρ * v / (v ^ 2 + Y ^ 2) := by positivity
    linarith
  have hPbd := norm_wiener_le hR hP hP0 hp hW hq1
  rw [norm_q_linePt hρ hv] at hPbd
  have h2 : |prLineOf P ρ v Y| ≤ W * Real.exp (-(2 * π * ρ * v / (v ^ 2 + Y ^ 2))) :=
    (Complex.abs_re_le_norm _).trans hPbd
  refine ⟨?_, h2⟩
  have h3 : Real.exp (-(2 * π * ρ * v / (v ^ 2 + Y ^ 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 2 * π * ρ * v / (v ^ 2 + Y ^ 2) := by positivity
    linarith
  calc prLineOf P ρ v Y ≤ |prLineOf P ρ v Y| := le_abs_self _
    _ ≤ W * Real.exp (-(2 * π * ρ * v / (v ^ 2 + Y ^ 2))) := h2
    _ ≤ W * 1 := by gcongr
    _ = W := mul_one _

/-- Exact identification of `phiA` on the Bromwich line with `a * (edgeQuad + Re P(qEdge))`
(`isl:eq-H10` + `isl:eq-H11`). -/
lemma phiA_eq_edgeQuad (P : ℂ → ℂ) {a t u Δ : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hu : 0 ≤ u) (hΔ1 : Δ < 1 / 4) (Y : ℝ) :
    phiA a (spinZRho a t) (bL u Δ).im (bL u Δ).re (prLineOf P (spinZRho a t) (bL u Δ).im) Y =
      a * (edgeQuad u Δ (spinZRtilde u a t) (Real.arctan (Y / (bL u Δ).im)) +
        (P (qEdge u Δ (spinZRtilde u a t) (Real.arctan (Y / (bL u Δ).im)))).re) := by
  set p := (bL u Δ).re
  set v := (bL u Δ).im
  have hv : 0 < v := bL_im_pos hu hΔ1
  have hb : ((p : ℂ) + v * I) ^ 2 = ((u : ℂ) + I / 2) ^ 2 + (Δ : ℂ) := by
    rw [bL_re_add_im, bL_sq]
  set ρ := spinZRho a t with hρdef
  have hρ : 0 < ρ := spinZRho_pos ha ht
  have ht2 : t = 2 * a * ρ ^ 2 := spinZRho_sq ha ht
  have h11 := eqH11 (y := Y) ha ht hv hb
  have hsq : 2 * π * Real.sqrt (2 * a * t) = 4 * π * a * ρ := by
    rw [ht2, show 2 * a * (2 * a * ρ ^ 2) = (2 * a * ρ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  have hre := re_exponent_eq (a := a) (t := t) p hρ hv ht2 Y
  have hline : linePt ρ v Y = ((v : ℂ) + Y * I) / (spinZRho a t : ℂ) := rfl
  rw [← hline, hsq] at h11
  have hq : cexp (-(2 * π : ℂ) / linePt ρ v Y) =
      qEdge u Δ (spinZRtilde u a t) (Real.arctan (Y / v)) := by
    rw [qEdge_eq_qRT]
    exact cexp_eq_qRT u hρ hv Y
  have h11' : (2 * π * t * linePt ρ v Y -
        2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2) / linePt ρ v Y).re - 4 * π * a * ρ =
      a * edgeQuad u Δ (spinZRtilde u a t) (Real.arctan (Y / v)) := by
    unfold edgeQuad
    dsimp only
    rw [← h11]
    field_simp
  unfold phiA prLineOf
  rw [hq]
  rw [hre] at h11'
  linarith

/-- **`isl:eq-H13`, Case A, `N`-step Wiener-algebra form** (any `t > 0`, any `P` holomorphic on
`Metric.ball 0 R` with `R > 1`, `P 0 = 0`, `∑' r, ‖P^{(r)}(0)/r!‖ ≤ W`, and any edge majorant `E`). -/
theorem K1M_N_le_A_wiener {R W : ℝ} (hR : 1 < R) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 R)) (hP0 : P 0 = 0)
    (hp : Summable fun r => ‖iteratedDeriv r P 0 / r.factorial‖)
    (hW : ∑' r, ‖iteratedDeriv r P 0 / r.factorial‖ ≤ W)
    {a t u Δ k E : ℝ} {N : ℕ} (hN : 1 ≤ N) (ha : 1 ≤ a) (ht : 0 < t)
    (hu : 0 ≤ u) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 2 / 25) (hk : 0 ≤ k)
    (hE : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Ioo (-(π / 2)) (π / 2),
      edgeQuad u Δ r θ + (P (qEdge u Δ r θ)).re ≤ E) :
    ‖K1M_N a (multCoeff a P) k (bL u Δ) t N‖ ≤
      (896 * W + 1536) * (N : ℝ) * Real.sqrt a * (1 + u) ^ 2 *
        Real.log (2 + a) * Real.exp (2 * π * Real.sqrt (2 * a * t) + a * E) := by
  have ha0 : 0 < a := by linarith
  have hW0 : 0 ≤ W := (tsum_nonneg fun _ => norm_nonneg _).trans hW
  have hΔlt : Δ < 1 / 4 := by linarith
  set p := (bL u Δ).re
  set v := (bL u Δ).im
  have hp0 : 0 ≤ p := bL_re_nonneg u Δ
  have hv : 0 < v := bL_im_pos hu hΔlt
  have hb : ((p : ℂ) + v * I) ^ 2 = ((u : ℂ) + I / 2) ^ 2 + (Δ : ℂ) := by
    rw [bL_re_add_im, bL_sq]
  obtain ⟨hv2, hv1, hpu⟩ := bL_bounds hΔ0 hΔ1 hv hb
  set ρ := spinZRho a t with hρdef
  have hρ : 0 < ρ := spinZRho_pos ha0 ht
  have ht2 : t = 2 * a * ρ ^ 2 := spinZRho_sq ha0 ht
  have hE1 : ∀ Y, phiA a ρ v p (prLineOf P ρ v) Y ≤ a * E := fun Y => by
    rw [phiA_eq_edgeQuad P ha0 ht hu hΔlt Y]
    refine mul_le_mul_of_nonneg_left ?_ ha0.le
    exact hE _ (by unfold spinZRtilde; positivity) _
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hE2 : -(a * W) ≤ a * E := by
    have h0 := hE 0 le_rfl 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hq0 : qEdge u Δ 0 0 = 1 := by simp [qEdge]
    have heq0 : edgeQuad u Δ 0 0 = 0 := by simp [edgeQuad]
    rw [hq0, heq0, zero_add] at h0
    have hP1 : ‖P 1‖ ≤ W := by simpa using norm_wiener_le hR hP hP0 hp hW (q := 1) (by simp)
    have hneg : -W ≤ (P 1).re := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hP1)
    nlinarith
  obtain ⟨hFi, hFb⟩ := coreA hW0 (prLineOf P ρ v) ha hρ hu hv1 hv2 hp0
    (by rw [abs_of_nonneg hu] at hpu; exact hpu) (continuous_prLineOf hR hP hρ hv)
    (fun Y => (prLineOf_bounds hR hP hP0 hp hW hρ hv Y).1)
    (fun Y => (prLineOf_bounds hR hP hP0 hp hW hρ hv Y).2) hE1 hE2
  have hm := summable_norm_multCoeff_wiener a (zero_lt_one.trans hR) hP hP0 hp
  have hbrom := bromwich_series_N (c := v / ρ) (t := t) (div_pos hv hρ) ht N
    (multCoeff a P) hm (2 * a * ((p : ℂ) + v * I) ^ 2 + k)
  have hβ : 2 * π * Real.sqrt (2 * a * t) = 4 * π * a * ρ := by
    rw [ht2, show 2 * a * (2 * a * ρ ^ 2) = (2 * a * ρ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  have hK : K1M_N a (multCoeff a P) k (bL u Δ) t N =
      ((π * Real.sqrt (2 * t) : ℝ) : ℂ) * ((2 * π : ℂ)⁻¹ *
        ∫ y : ℝ, (((v / ρ : ℝ) : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
          cexp (2 * π * t * (((v / ρ : ℝ) : ℂ) + y * I) -
            2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2 + k) / (((v / ρ : ℝ) : ℂ) + y * I)) *
          (∑' n : ℕ, multCoeff a P n *
            cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I)) ^ n) *
          (1 - cexp (-(2 * π * (N : ℂ)) / (((v / ρ : ℝ) : ℂ) + y * I)))) := by
    rw [← bL_re_add_im u Δ]
    exact hbrom.symm
  have hnorm := norm_mul_form ha0 hρ ht2
    (∫ y : ℝ, (((v / ρ : ℝ) : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
          cexp (2 * π * t * (((v / ρ : ℝ) : ℂ) + y * I) -
            2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2 + k) / (((v / ρ : ℝ) : ℂ) + y * I)) *
          (∑' n : ℕ, multCoeff a P n *
            cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I)) ^ n) *
          (1 - cexp (-(2 * π * (N : ℂ)) / (((v / ρ : ℝ) : ℂ) + y * I))))
  rw [← hK] at hnorm
  rw [hnorm, hβ]
  set G : ℝ → ℝ := fun Y => (N : ℝ) * Real.exp (4 * π * a * ρ) *
    (h13A a ρ v Y * Real.exp (phiA a ρ v p (prLineOf P ρ v) Y)) with hG
  have hGi : Integrable G := hFi.const_mul _
  have hmain := norm_integral_le_scaled
    (f := fun y : ℝ => (((v / ρ : ℝ) : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
          cexp (2 * π * t * (((v / ρ : ℝ) : ℂ) + y * I) -
            2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2 + k) / (((v / ρ : ℝ) : ℂ) + y * I)) *
          (∑' n : ℕ, multCoeff a P n *
            cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I)) ^ n) *
          (1 - cexp (-(2 * π * (N : ℂ)) / (((v / ρ : ℝ) : ℂ) + y * I))))
    (c0 := ρ * Real.sqrt a) (by positivity) hρ hGi (fun y => ?_)
  · calc ρ * Real.sqrt a * ‖∫ y : ℝ, _‖ ≤ ∫ Y, G Y := hmain
      _ = (N : ℝ) * Real.exp (4 * π * a * ρ) *
          ∫ Y, h13A a ρ v Y * Real.exp (phiA a ρ v p (prLineOf P ρ v) Y) :=
          integral_const_mul _ _
      _ ≤ (N : ℝ) * Real.exp (4 * π * a * ρ) * ((896 * W + 1536) *
          Real.sqrt a * (1 + u) ^ 2 * Real.log (2 + a) * Real.exp (a * E)) :=
          mul_le_mul_of_nonneg_left hFb (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  · have hlp := linePt_eq hρ (v := v) y
    have hz : 0 < (((v / ρ : ℝ) : ℂ) + y * I).re := by simpa using div_pos hv hρ
    have hpt := norm_integrand_A_le_N_ball a hR hP hz t k (2 * a * ((p : ℂ) + v * I) ^ 2) hk hN
    rw [hlp] at hpt ⊢
    have hre := re_exponent_eq (a := a) (t := t) p hρ hv ht2 (ρ * y)
    have hs := scale_A ha0 hρ hv (ρ * y)
    have hexp : Real.exp ((2 * π * t * linePt ρ v (ρ * y) -
          2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2) / linePt ρ v (ρ * y)).re +
        a * (P (cexp (-(2 * π) / linePt ρ v (ρ * y)))).re) =
        Real.exp (4 * π * a * ρ) * Real.exp (phiA a ρ v p (prLineOf P ρ v) (ρ * y)) := by
      rw [← Real.exp_add, hre]
      congr 1
      unfold phiA prLineOf
      ring
    calc ρ * Real.sqrt a * _ ≤ ρ * Real.sqrt a * ((N : ℝ) * ‖linePt ρ v (ρ * y)‖ ^ (-(1 / 2 : ℝ)) *
            min 2 (2 * π / ‖linePt ρ v (ρ * y)‖) *
            Real.exp ((2 * π * t * linePt ρ v (ρ * y) -
              2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2) / linePt ρ v (ρ * y)).re +
            a * (P (cexp (-(2 * π) / linePt ρ v (ρ * y)))).re)) :=
          mul_le_mul_of_nonneg_left hpt (by positivity)
      _ = (ρ * Real.sqrt a) * (‖linePt ρ v (ρ * y)‖ ^ (-(1 / 2 : ℝ)) *
            min 2 (2 * π / ‖linePt ρ v (ρ * y)‖)) * ((N : ℝ) * (Real.exp (4 * π * a * ρ) *
              Real.exp (phiA a ρ v p (prLineOf P ρ v) (ρ * y)))) := by
          rw [← hexp]; ring
      _ = _ := by rw [hs]; simp only [hG]; ring

/-- **`isl:eq-H13`, Case B, `N`-step Wiener-algebra form** (from `isl:eq-H9`, any `t > 0`, `N ≥ 1`). -/
theorem K1M_N_le_B_wiener {R : ℝ} (hR : 1 < R) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 R)) (hP0 : P 0 = 0)
    (hp : Summable fun r => ‖iteratedDeriv r P 0 / r.factorial‖)
    {a t u Δ k E : ℝ} {N : ℕ} (hN : 1 ≤ N) (ha : 0 < a) (ht : 0 < t)
    (hu : 0 ≤ u) (hΔ1 : Δ < 1 / 4) (hk : 0 ≤ k)
    (hE : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Ioo (-(π / 2)) (π / 2),
      edgeQuad u Δ r θ + (P (qEdge u Δ r θ)).re ≤ E) :
    ‖K1M_N a (multCoeff a P) k (bL u Δ) t N‖ ≤
      127 * (N : ℝ) * t * Real.exp (2 * π * Real.sqrt (2 * a * t) + a * E) := by
  set p := (bL u Δ).re
  set v := (bL u Δ).im
  have hv : 0 < v := bL_im_pos hu hΔ1
  set ρ := spinZRho a t with hρdef
  have hρ : 0 < ρ := spinZRho_pos ha ht
  have ht2 : t = 2 * a * ρ ^ 2 := spinZRho_sq ha ht
  have hE1 : ∀ Y, phiA a ρ v p (prLineOf P ρ v) Y ≤ a * E := fun Y => by
    rw [phiA_eq_edgeQuad P ha ht hu hΔ1 Y]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    exact hE _ (by unfold spinZRtilde; positivity) _
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  obtain ⟨hFi, hFb⟩ := coreB ha hρ hv (φ := phiA a ρ v p (prLineOf P ρ v))
    (continuous_phiA hv (continuous_prLineOf hR hP hρ hv)) hE1
  have hm := summable_norm_multCoeff_wiener a (zero_lt_one.trans hR) hP hP0 hp
  have hbrom := bromwich_subtracted_N (c := v / ρ) (t := t) (div_pos hv hρ) ht N
    (multCoeff a P) hm (2 * a * ((p : ℂ) + v * I) ^ 2 + k)
  have hβ : 2 * π * Real.sqrt (2 * a * t) = 4 * π * a * ρ := by
    rw [ht2, show 2 * a * (2 * a * ρ ^ 2) = (2 * a * ρ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  have hK : K1M_N a (multCoeff a P) k (bL u Δ) t N =
      ((π * Real.sqrt (2 * t) : ℝ) : ℂ) * ((2 * π : ℂ)⁻¹ *
        ∫ y : ℝ, (((v / ρ : ℝ) : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
          ((cexp (2 * π * t * (((v / ρ : ℝ) : ℂ) + y * I)) - 1) *
            cexp (-(2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2 + k)) / (((v / ρ : ℝ) : ℂ) + y * I))) *
          (∑' n : ℕ, multCoeff a P n *
            cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I)) ^ n) *
          (1 - cexp (-(2 * π * (N : ℂ)) / (((v / ρ : ℝ) : ℂ) + y * I)))) := by
    rw [← bL_re_add_im u Δ]
    exact hbrom.symm
  have hnorm := norm_mul_form ha hρ ht2
    (∫ y : ℝ, (((v / ρ : ℝ) : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
          ((cexp (2 * π * t * (((v / ρ : ℝ) : ℂ) + y * I)) - 1) *
            cexp (-(2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2 + k)) / (((v / ρ : ℝ) : ℂ) + y * I))) *
          (∑' n : ℕ, multCoeff a P n *
            cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I)) ^ n) *
          (1 - cexp (-(2 * π * (N : ℂ)) / (((v / ρ : ℝ) : ℂ) + y * I))))
  rw [← hK] at hnorm
  rw [hnorm, hβ]
  set G : ℝ → ℝ := fun Y => (N : ℝ) * Real.exp (4 * π * a * ρ) *
    (h13B a ρ v Y * Real.exp (phiA a ρ v p (prLineOf P ρ v) Y)) with hG
  have hGi : Integrable G := hFi.const_mul _
  have hmain := norm_integral_le_scaled
    (f := fun y : ℝ => (((v / ρ : ℝ) : ℂ) + y * I) ^ (-(1 / 2 : ℂ)) *
          ((cexp (2 * π * t * (((v / ρ : ℝ) : ℂ) + y * I)) - 1) *
            cexp (-(2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2 + k)) / (((v / ρ : ℝ) : ℂ) + y * I))) *
          (∑' n : ℕ, multCoeff a P n *
            cexp (-(2 * π) / (((v / ρ : ℝ) : ℂ) + y * I)) ^ n) *
          (1 - cexp (-(2 * π * (N : ℂ)) / (((v / ρ : ℝ) : ℂ) + y * I))))
    (c0 := ρ * Real.sqrt a) (by positivity) hρ hGi (fun y => ?_)
  · calc ρ * Real.sqrt a * ‖∫ y : ℝ, _‖ ≤ ∫ Y, G Y := hmain
      _ = (N : ℝ) * Real.exp (4 * π * a * ρ) *
          ∫ Y, h13B a ρ v Y * Real.exp (phiA a ρ v p (prLineOf P ρ v) Y) :=
          integral_const_mul _ _
      _ ≤ (N : ℝ) * Real.exp (4 * π * a * ρ) * (254 * a * ρ ^ 2 * Real.exp (a * E)) :=
          mul_le_mul_of_nonneg_left hFb (by positivity)
      _ = 127 * (N : ℝ) * t * Real.exp (4 * π * a * ρ + a * E) := by
          rw [Real.exp_add, ht2]; ring
  · have hlp := linePt_eq hρ (v := v) y
    have hz : 0 < (((v / ρ : ℝ) : ℂ) + y * I).re := by simpa using div_pos hv hρ
    have hpt := norm_integrand_B_le_N_ball a hR hP hz ht k (2 * a * ((p : ℂ) + v * I) ^ 2) hk hN
    rw [hlp] at hpt ⊢
    have hre := re_exponent_eq (a := a) (t := t) p hρ hv ht2 (ρ * y)
    have hs := scale_B ha hρ hv ht2 (ρ * y)
    have hexp : Real.exp ((2 * π * t * linePt ρ v (ρ * y) -
          2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2) / linePt ρ v (ρ * y)).re +
        a * (P (cexp (-(2 * π) / linePt ρ v (ρ * y)))).re) =
        Real.exp (4 * π * a * ρ) * Real.exp (phiA a ρ v p (prLineOf P ρ v) (ρ * y)) := by
      rw [← Real.exp_add, hre]
      congr 1
      unfold phiA prLineOf
      ring
    calc ρ * Real.sqrt a * _ ≤ ρ * Real.sqrt a * ((N : ℝ) * ‖linePt ρ v (ρ * y)‖ ^ (-(1 / 2 : ℝ)) *
            min 2 (2 * π * t * ‖linePt ρ v (ρ * y)‖) *
            min 2 (2 * π / ‖linePt ρ v (ρ * y)‖) *
            Real.exp ((2 * π * t * linePt ρ v (ρ * y) -
              2 * π * (2 * a * ((p : ℂ) + v * I) ^ 2) / linePt ρ v (ρ * y)).re +
            a * (P (cexp (-(2 * π) / linePt ρ v (ρ * y)))).re)) :=
          mul_le_mul_of_nonneg_left hpt (by positivity)
      _ = (ρ * Real.sqrt a) * (‖linePt ρ v (ρ * y)‖ ^ (-(1 / 2 : ℝ)) *
            min 2 (2 * π * t * ‖linePt ρ v (ρ * y)‖) *
            min 2 (2 * π / ‖linePt ρ v (ρ * y)‖)) * ((N : ℝ) * (Real.exp (4 * π * a * ρ) *
              Real.exp (phiA a ρ v p (prLineOf P ρ v) (ρ * y)))) := by
          rw [← hexp]; ring
      _ = _ := by rw [hs]; simp only [hG]; ring

/-- **`isl:eq-H13`, unified `N`-step Wiener-algebra form** (majorant form): for any symbol `P`
holomorphic on `Metric.ball 0 R` (`R > 1`) with `P 0 = 0`, `∑' r, ‖P^{(r)}(0)/r!‖ ≤ W`, and any
majorant `E` of `edgeQuad u Δ r θ + Re P(qEdge u Δ r θ)`:
`‖K1M_N a (multCoeff a P) k (bL u Δ) t N‖ ≤ (896 * W + 1536) * N * √a * (1 + u)² * log(2 + a) *
min 1 (2 * t) * exp(2 π √(2 a t) + a * E)`. -/
theorem eqH13_N_wiener {R W : ℝ} (hR : 1 < R) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 R)) (hP0 : P 0 = 0)
    (hp : Summable fun r => ‖iteratedDeriv r P 0 / r.factorial‖)
    (hW : ∑' r, ‖iteratedDeriv r P 0 / r.factorial‖ ≤ W)
    {a t u Δ k E : ℝ} {N : ℕ} (hN : 1 ≤ N) (ha : 1 ≤ a) (ht : 0 < t)
    (hu : 0 ≤ u) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 2 / 25) (hk : 0 ≤ k)
    (hE : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Ioo (-(π / 2)) (π / 2),
      edgeQuad u Δ r θ + (P (qEdge u Δ r θ)).re ≤ E) :
    ‖K1M_N a (multCoeff a P) k (bL u Δ) t N‖ ≤
      (896 * W + 1536) * (N : ℝ) * Real.sqrt a * (1 + u) ^ 2 *
        Real.log (2 + a) * min 1 (2 * t) * Real.exp (2 * π * Real.sqrt (2 * a * t) + a * E) := by
  have ha0 : 0 < a := by linarith
  have hW0 : 0 ≤ W := (tsum_nonneg fun _ => norm_nonneg _).trans hW
  rcases le_or_gt 1 (2 * t) with h2t | h2t
  · rw [min_eq_left h2t, mul_one]
    exact K1M_N_le_A_wiener hR hP hP0 hp hW hN ha ht hu hΔ0 hΔ1 hk hE
  · rw [min_eq_right h2t.le]
    refine (K1M_N_le_B_wiener hR hP hP0 hp hN ha0 ht hu (by linarith) hk hE).trans ?_
    have hL : 1 ≤ Real.log (2 + a) := one_le_log_two_add ha
    have hsa : 1 ≤ Real.sqrt a := by rw [Real.one_le_sqrt]; exact ha
    have hu2 : 1 ≤ (1 + u) ^ 2 := by nlinarith
    have hX : 1 ≤ Real.sqrt a * (1 + u) ^ 2 * Real.log (2 + a) := by
      have h1 : 1 ≤ Real.sqrt a * (1 + u) ^ 2 := by nlinarith
      nlinarith
    have hC : (127 / 2 : ℝ) ≤ (896 * W + 1536) * (Real.sqrt a * (1 + u) ^ 2 * Real.log (2 + a)) := by
      have h1 : (127 / 2 : ℝ) ≤ 896 * W + 1536 := by linarith
      have h2 : 0 ≤ 896 * W + 1536 := by linarith
      exact h1.trans (le_mul_of_one_le_right h2 hX)
    have hT : 0 ≤ (N : ℝ) * (2 * t) * Real.exp (2 * π * Real.sqrt (2 * a * t) + a * E) := by
      positivity
    calc 127 * (N : ℝ) * t * Real.exp (2 * π * Real.sqrt (2 * a * t) + a * E)
        = (127 / 2 : ℝ) * ((N : ℝ) * (2 * t) * Real.exp (2 * π * Real.sqrt (2 * a * t) + a * E)) := by
          ring
      _ ≤ ((896 * W + 1536) * (Real.sqrt a * (1 + u) ^ 2 * Real.log (2 + a))) *
          ((N : ℝ) * (2 * t) * Real.exp (2 * π * Real.sqrt (2 * a * t) + a * E)) :=
          mul_le_mul_of_nonneg_right hC hT
      _ = _ := by ring

/-- **`isl:eq-H13`, `N`-step Wiener-algebra form with `eRawOf` (`sSup`)**. -/
theorem eqH13_N_wiener_eRaw {R W : ℝ} (hR : 1 < R) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 R)) (hP0 : P 0 = 0)
    (hp : Summable fun r => ‖iteratedDeriv r P 0 / r.factorial‖)
    (hW : ∑' r, ‖iteratedDeriv r P 0 / r.factorial‖ ≤ W)
    {a t u Δ k : ℝ} {N : ℕ} (hN : 1 ≤ N) (ha : 1 ≤ a) (ht : 0 < t)
    (hu : 0 ≤ u) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 2 / 25) (hk : 0 ≤ k) :
    ‖K1M_N a (multCoeff a P) k (bL u Δ) t N‖ ≤
      (896 * W + 1536) * (N : ℝ) * Real.sqrt a * (1 + u) ^ 2 *
        Real.log (2 + a) * min 1 (2 * t) *
          Real.exp (2 * π * Real.sqrt (2 * a * t) + a * eRawOf P u Δ) := by
  have hPW : ∀ q : ℂ, ‖q‖ ≤ 1 → (P q).re ≤ W := fun q hq => by
    have hW0 : 0 ≤ W := (tsum_nonneg fun _ => norm_nonneg _).trans hW
    calc (P q).re ≤ ‖P q‖ := Complex.re_le_norm _
      _ ≤ W * ‖q‖ := norm_wiener_le hR hP hP0 hp hW hq
      _ ≤ W * 1 := mul_le_mul_of_nonneg_left hq hW0
      _ = W := mul_one _
  exact eqH13_N_wiener hR hP hP0 hp hW hN ha ht hu hΔ0 hΔ1 hk
    (fun r hr θ hθ => le_eRawOf hu hΔ0 (by linarith) hPW hr hθ.1 hθ.2)

/-! ### Section 4: Specialisation to `P_4` (`S : P4Data`, total symbol `Δ * S.P`) -/

/-- Rescaling identity `multCoeff a (q ↦ Δ * P q) = multCoeff (a * Δ) P`. -/
lemma multCoeff_const_mul (a Δ : ℝ) (P : ℂ → ℂ) (n : ℕ) :
    multCoeff a (fun q => (Δ : ℂ) * P q) n = multCoeff (a * Δ) P n := by
  have hfun : (fun q => cexp ((a : ℂ) * ((Δ : ℂ) * P q))) =
      fun q => cexp (((a * Δ : ℝ) : ℂ) * P q) := by
    funext q
    congr 1
    push_cast
    ring
  unfold multCoeff
  rw [hfun]

/-- Taylor coefficients of the scaled symbol `q ↦ Δ * S.P q` have `ℓ¹` norm at most `Δ * S.W`
when `Δ ≥ 0`, `‖S.w‖ < 1`, `‖S.qs‖ ≤ 1` (`eq:K12`). -/
lemma P4Data.summable_and_tsum_norm_scaled_le (S : P4Data) (hw : ‖S.w‖ < 1) (hqs : ‖S.qs‖ ≤ 1)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) :
    Summable (fun r : ℕ => ‖iteratedDeriv r (fun q => (Δ : ℂ) * S.P q) 0 / r.factorial‖) ∧
      ∑' r : ℕ, ‖iteratedDeriv r (fun q => (Δ : ℂ) * S.P q) 0 / r.factorial‖ ≤ Δ * S.W := by
  have heq : ∀ r : ℕ,
      ‖iteratedDeriv r (fun q => (Δ : ℂ) * S.P q) 0 / r.factorial‖ = Δ * ‖S.taylorCoeff r‖ := by
    intro r
    rw [iteratedDeriv_const_mul_field, mul_div_assoc, S.iteratedDeriv_P_div_factorial hw r,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ0]
  simp_rw [heq]
  have hsum := (S.summable_and_tsum_norm_taylorCoeff_le hw).1
  refine ⟨hsum.mul_left Δ, ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (S.tsum_norm_taylorCoeff_le_W hw hqs) hΔ0

/-- **`isl:eq-H13` for the `P_4` multiplier** `M_4 = exp(a Δ S.P)` (`spinnotes:K1`(2), `eq:K14`
`c = 1` core, majorant form): for `S : P4Data` with `‖S.w‖ < 1`, `‖S.qs‖ ≤ 1`, and any majorant
`E` of `edgeQuad u Δ r θ + Re(Δ * S.P (qEdge u Δ r θ))`. -/
theorem eqH13_N_P4 (S : P4Data) (hw : ‖S.w‖ < 1) (hqs : ‖S.qs‖ ≤ 1)
    {a t u Δ k E : ℝ} {N : ℕ} (hN : 1 ≤ N) (ha : 1 ≤ a) (ht : 0 < t)
    (hu : 0 ≤ u) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 2 / 25) (hk : 0 ≤ k)
    (hE : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Ioo (-(π / 2)) (π / 2),
      edgeQuad u Δ r θ + ((Δ : ℂ) * S.P (qEdge u Δ r θ)).re ≤ E) :
    ‖K1M_N a (multCoeff (a * Δ) S.P) k (bL u Δ) t N‖ ≤
      (896 * (Δ * S.W) + 1536) * (N : ℝ) * Real.sqrt a * (1 + u) ^ 2 *
        Real.log (2 + a) * min 1 (2 * t) * Real.exp (2 * π * Real.sqrt (2 * a * t) + a * E) := by
  have hR : (1 : ℝ) < 2 / (1 + ‖S.w‖) := one_lt_p4_radius hw
  have hP : DifferentiableOn ℂ (fun q => (Δ : ℂ) * S.P q) (ball 0 (2 / (1 + ‖S.w‖))) :=
    (S.differentiableOn_P hw).const_mul (Δ : ℂ)
  have hP0 : (Δ : ℂ) * S.P 0 = 0 := by simp [P4Data.P]
  obtain ⟨hp, hW⟩ := S.summable_and_tsum_norm_scaled_le hw hqs hΔ0
  have hres := eqH13_N_wiener hR hP hP0 hp hW hN ha ht hu hΔ0 hΔ1 hk hE
  have hmc : multCoeff a (fun q => (Δ : ℂ) * S.P q) = multCoeff (a * Δ) S.P :=
    funext (multCoeff_const_mul a Δ S.P)
  rwa [hmc] at hres

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eqH13_N_wiener' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eqH13_N_wiener

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eqH13_N_wiener_eRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eqH13_N_wiener_eRaw

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eqH13_N_P4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eqH13_N_P4

end FormalResearch.ModularBootstrap.Spin.SpinZ
