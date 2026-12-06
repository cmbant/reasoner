module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL8a

/-!
# SPIN-Z Part L (L.8a, step 2): spin concentration and local high-spin vanishing (`spinnotes:L8a`)

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Corollary L.8a
(`spinnotes:L8a`), paragraphs 2–3 of the proof (lines 1416–1448).

For any fixed `δ > 0`, take the Lipschitz cutoff `spinTaper δ` (`0` on `[0, δ]`, `1` on
`[2δ, ∞)`, linear on `[δ, 2δ]`), and split `ω_j = ω_{j,θ} + ω_{j,1-θ}`. Along any convergent
subsequence with `𝓗 → f` (`∫ Re f = 0`), any extracted limits `f_θ, f_{1-θ}` satisfy
`f_θ + f_{1-θ} = f`, lie in the Airy class, are integrable and nonnegative on `(-∞, a₁]`,
hence have nonnegative integrals by Theorem Q(4) (`airy_shift_hasSum`); thus `∫ Re f_θ = 0`.
Retaining the spin-penalty term `-40 a Δ_j² Re ζ_j(b_j(-z²))` in `hardy_finite_row` at
`z = i y` (`y > 0`) yields `‖airyQG f_θ (i y)‖ ≤ C₀ y⁻¹ exp(-c_spin δ² y)`. Comparing with
the positive-ray Airy lower bound `airyAiC_sq_ge_sector` rules out any positive multiple of
`airyExtremal`, forcing `f_θ = 0`. Hence the tapered sum tends to `0` locally uniformly along
the whole sequence, and `noCancel_integral` gives local high-spin `L¹` vanishing
`∑_{λ_j ≥ 2δ} ω_j ∫_{-R}^R ‖H̃_j‖ → 0` (`spinZ_L8a_local_spin_vanish`).

This module also provides shared sub-weight lemmas (`l8a_subweight_l1_sum`, `l8a_subweight_l1`,
`l8a_subweight_exists_limit`, `l8a_subweight_conj`, `l8a_subweight_integrable`,
`l8a_subweight_nonneg`, `airyClass_integral_nonneg`) reused by `SpinZL8aNorm`.
-/

@[expose] public section

open Real Complex Filter Topology Metric Set MeasureTheory Finset
open scoped Real ComplexConjugate ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.Special

/-! ### Section 1: Spin-penalty lower bound at `z = i y` (`y > 0`) -/

/-- Absolute positive constant `20 / (c_g² · α_*^{3/2})` in the spin-penalty lower bound
`40 a Δ_j² Re ζ_j(y²) ≥ c_spin λ_j² y` (`spinnotes:L8a`, lines 1429–1431). -/
noncomputable def spinPenaltyConst : ℝ :=
  20 / (cg ^ 2 * airyAlphaConst ^ (3 / 2 : ℝ))

lemma spinPenaltyConst_pos : 0 < spinPenaltyConst := by
  unfold spinPenaltyConst
  have := cg_pos
  have := airyAlphaConst_pos
  positivity

private lemma re_csqrt_ge_sqrt_of_re_nonneg {w : ℂ} (_hw : 0 ≤ w.re) :
    √w.re ≤ (csqrt w).re := by
  have hsq : (csqrt w) ^ 2 = w := csqrt_sq w
  have hre_nn : 0 ≤ (csqrt w).re := csqrt_re_nonneg w
  have hre : w.re = (csqrt w).re ^ 2 - (csqrt w).im ^ 2 := by
    have := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re] using this.symm
  have hle : w.re ≤ (csqrt w).re ^ 2 := by nlinarith [sq_nonneg (csqrt w).im]
  calc √w.re ≤ √((csqrt w).re ^ 2) := Real.sqrt_le_sqrt hle
    _ = (csqrt w).re := Real.sqrt_sq hre_nn

/-- At a positive real point `u = y²` (`y > 0`), `Re ζ_j(b_j(y²)) ≥ (1/2) √(α_a) y` whenever
the chart error satisfies `‖η‖ ≤ 1/2` on `ball 0 (y² + 1)`. -/
lemma airyZeta_re_ge_posReal {a Δ y : ℝ} (ha : 0 < a) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2)
    (hy : 0 < y) (hRrho : a ^ (-(2 / 3 : ℝ)) * (y ^ 2 + 1) ≤ airyChartRho0)
    (hReta : ∀ u ∈ ball (0 : ℂ) (y ^ 2 + 1), ‖airyChartEta a Δ u‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) * √(airyAlpha a) * y ≤ (airyZeta a Δ ((y ^ 2 : ℝ) : ℂ)).re := by
  have hu_ball : ((y ^ 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) (y ^ 2 + 1) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]
    linarith
  have hu_slit : ((y ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (by rw [Complex.ofReal_re]; exact sq_pos_of_pos hy))
  have hfac := airyZeta_eq_sqrt_factor ha hΔ0 hΔ (R := y ^ 2 + 1) (by positivity) hRrho hReta
    ((y ^ 2 : ℝ) : ℂ) ⟨hu_ball, hu_slit⟩
  rw [hfac, csqrt_ofReal (sq_nonneg y), Real.sqrt_sq hy.le]
  have hre_mul : (((√(airyAlpha a) : ℝ) : ℂ) * (y : ℂ) *
      csqrt (1 + airyChartEta a Δ ((y ^ 2 : ℝ) : ℂ))).re =
      √(airyAlpha a) * y * (csqrt (1 + airyChartEta a Δ ((y ^ 2 : ℝ) : ℂ))).re := by
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rw [hre_mul]
  have hη : ‖airyChartEta a Δ ((y ^ 2 : ℝ) : ℂ)‖ ≤ 1 / 2 := hReta _ hu_ball
  have h1re : (1 / 2 : ℝ) ≤ (1 + airyChartEta a Δ ((y ^ 2 : ℝ) : ℂ)).re := by
    have := (abs_le.1 ((Complex.abs_re_le_norm _).trans hη)).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hcs : (1 / 2 : ℝ) ≤ (csqrt (1 + airyChartEta a Δ ((y ^ 2 : ℝ) : ℂ))).re := by
    have h1 := re_csqrt_ge_sqrt_of_re_nonneg (by linarith : 0 ≤ (1 + airyChartEta a Δ ((y ^ 2 : ℝ) : ℂ)).re)
    have h2 : (1 / 2 : ℝ) ≤ √(1 / 2) := by
      rw [show (1 / 2 : ℝ) = √((1 / 2 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact h2.trans ((Real.sqrt_le_sqrt h1re).trans h1)
  have hα0 : 0 ≤ √(airyAlpha a) := Real.sqrt_nonneg _
  nlinarith [mul_nonneg hα0 hy.le]

/-- **Spin penalty in `λ_j` coordinates (`spinnotes:L8a`, lines 1429–1431):**
`40 a Δ_j² Re ζ_j(b_j(y²)) ≥ spinPenaltyConst · λ_j² · y` for `y > 0`. -/
lemma spinPenalty_ge_posReal {a y : ℝ} {j : ℕ} (ha : 0 < a)
    (hΔ : (j : ℝ) / (2 * a) ≤ xiStar ^ 2 / 2) (hy : 0 < y)
    (hRrho : a ^ (-(2 / 3 : ℝ)) * (y ^ 2 + 1) ≤ airyChartRho0)
    (hReta : ∀ u ∈ ball (0 : ℂ) (y ^ 2 + 1), ‖airyChartEta a ((j : ℝ) / (2 * a)) u‖ ≤ 1 / 2) :
    spinPenaltyConst * (airyLambda a j) ^ 2 * y ≤
      40 * a * ((j : ℝ) / (2 * a)) ^ 2 * (airyZeta a ((j : ℝ) / (2 * a)) ((y ^ 2 : ℝ) : ℂ)).re := by
  have hζ := airyZeta_re_ge_posReal ha (by positivity) hΔ hy hRrho hReta
  have h1 : 20 * a * ((j : ℝ) / (2 * a)) ^ 2 * √(airyAlpha a) * y ≤
      40 * a * ((j : ℝ) / (2 * a)) ^ 2 * (airyZeta a ((j : ℝ) / (2 * a)) ((y ^ 2 : ℝ) : ℂ)).re := by
    have hnn : 0 ≤ 40 * a * ((j : ℝ) / (2 * a)) ^ 2 := by positivity
    nlinarith
  refine le_trans (le_of_eq ?_) h1
  rw [airyDelta_eq_lambda ha j, airyAlpha_eq_const ha]
  have hαC := airyAlphaConst_pos
  have hcg := cg_pos
  have hsqrt : √(airyAlphaConst * a ^ (-(2 / 3 : ℝ))) = √airyAlphaConst * a ^ (-(1 / 3 : ℝ)) := by
    rw [Real.sqrt_mul hαC.le, Real.sqrt_eq_rpow (a ^ (-(2 / 3 : ℝ))), ← Real.rpow_mul ha.le]
    norm_num
  have hapow : a * (a ^ (-(1 / 3 : ℝ))) ^ 2 * a ^ (-(1 / 3 : ℝ)) = 1 := by
    have h2 : (a ^ (-(1 / 3 : ℝ))) ^ 2 = a ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
    rw [h2, mul_assoc, ← Real.rpow_add ha]
    have h3 : -(2 / 3 : ℝ) + -(1 / 3 : ℝ) = -1 := by norm_num
    rw [h3, Real.rpow_neg_one, mul_inv_cancel₀ ha.ne']
  have hαpow : √airyAlphaConst * (airyAlphaConst ^ (3 / 2 : ℝ)) = airyAlphaConst ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hαC]
    norm_num
  rw [hsqrt]
  unfold spinPenaltyConst
  have hαCne : airyAlphaConst ≠ 0 := hαC.ne'
  have hα32ne : airyAlphaConst ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hαC _).ne'
  have hcgne : cg ≠ 0 := hcg.ne'
  have heq : 20 * a * ((cg * airyAlphaConst)⁻¹ * a ^ (-(1 / 3 : ℝ)) * airyLambda a j) ^ 2 *
      (√airyAlphaConst * a ^ (-(1 / 3 : ℝ))) * y =
      20 * (a * (a ^ (-(1 / 3 : ℝ))) ^ 2 * a ^ (-(1 / 3 : ℝ))) *
      (√airyAlphaConst / (cg ^ 2 * airyAlphaConst ^ 2)) * (airyLambda a j) ^ 2 * y := by
    field_simp
  rw [heq, hapow, mul_one, ← hαpow]
  field_simp

/-! ### Section 2: Airy-class positivity and ruling out `c • airyExtremal` under extra decay -/

/-- **Theorem Q(4) positivity (`ap:thmQ`(4), `spinnotes:L8a` line 1423):** any real entire `g`
in the Airy class with `Re g ≥ 0` on `(-∞, a₁]` has `∫_ℝ Re g ≥ 0`. -/
lemma airyClass_integral_nonneg {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hgi : Integrable (fun x : ℝ => g (x : ℂ)))
    {C ν : ℝ} (hC : 0 ≤ C) (hb : ∀ u : ℂ, ‖g u‖ ≤ C * (1 + ‖u‖) ^ ν * airyEnv u)
    (hreal : ∀ x : ℝ, (g (x : ℂ)).im = 0) (hpos : ∀ x : ℝ, x ≤ airyZero 1 → 0 ≤ (g (x : ℂ)).re) :
    0 ≤ ∫ x : ℝ, (g (x : ℂ)).re := by
  have hs := airy_shift_hasSum hg hgi hC hb hreal (ε := 0) le_rfl
  refine hs.nonneg fun n => ?_
  simp only [add_zero]
  have hle : airyZero (n + 1) ≤ airyZero 1 := airyZero_le_of_le (by norm_num) (Nat.succ_pos n)
  exact div_nonneg (hpos _ hle) (sq_nonneg _)

/-- **Positive-ray Airy lower bound rules out extra exponential decay (`spinnotes:L8a`, lines
1439–1445):** for `c > 0`, `C₀ ≥ 0`, `α > 0`, `c • airyExtremal` cannot satisfy
`‖airyQG (c • airyExtremal) (i y)‖ ≤ C₀ y⁻¹ exp(-α y)` for all `y > 0`. -/
theorem airyExtremal_not_exp_decay {c C₀ α : ℝ} (hc : 0 < c) (_hC₀ : 0 ≤ C₀) (hα : 0 < α)
    (hdec : ∀ y : ℝ, 0 < y →
      ‖airyQG (c • airyExtremal) ((y : ℂ) * I)‖ ≤ C₀ * y⁻¹ * Real.exp (-α * y)) : False := by
  have ha1_neg : airyZero 1 < 0 := airyZero_neg 1
  have hlb : ∀ y : ℝ, 1 ≤ y →
      c / (16 * π) ≤ C₀ * ((y ^ 2 - airyZero 1) / y) * Real.exp (-α * y) := by
    intro y hy1
    have hy0 : 0 < y := by linarith
    have hy2_pos : 0 < y ^ 2 := sq_pos_of_pos hy0
    have hy2_ge1 : 1 ≤ y ^ 2 := by nlinarith
    have hden_pos : 0 < y ^ 2 - airyZero 1 := by linarith
    -- Evaluate `airyQG (c • airyExtremal) (i y)`
    have hsq : -(((y : ℂ) * I) ^ 2) = ((y ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; simp [Complex.I_sq]
    have hcube : ((4 / 3 : ℂ) * I * ((y : ℂ) * I) ^ 3) = (((4 / 3) * y ^ 3 : ℝ) : ℂ) := by
      have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, pow_two, Complex.I_mul_I]; ring
      calc (4 / 3 : ℂ) * I * ((y : ℂ) * I) ^ 3
          = (4 / 3 : ℂ) * I * ((y : ℂ) ^ 3 * I ^ 3) := by rw [mul_pow]
        _ = (4 / 3 : ℂ) * (y : ℂ) ^ 3 * (-(I * I)) := by rw [hI3]; ring
        _ = (4 / 3 : ℂ) * (y : ℂ) ^ 3 := by rw [Complex.I_mul_I]; ring
        _ = (((4 / 3) * y ^ 3 : ℝ) : ℂ) := by push_cast; ring
    have hnormE : ‖Complex.exp ((4 / 3 : ℂ) * I * ((y : ℂ) * I) ^ 3)‖ =
        Real.exp ((4 / 3) * y ^ 3) := by
      rw [hcube, Complex.norm_exp, Complex.ofReal_re]
    have hne : ((y ^ 2 : ℝ) : ℂ) ≠ (airyZero 1 : ℂ) := by
      intro h; have := Complex.ofReal_injective h; linarith
    have hnormExt : ‖airyExtremal ((y ^ 2 : ℝ) : ℂ)‖ =
        ‖airyAiC ((y ^ 2 : ℝ) : ℂ)‖ ^ 2 / (y ^ 2 - airyZero 1) := by
      rw [airyExtremal_eq hne, norm_neg, norm_div, norm_pow, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
    have hnormQG : ‖airyQG (c • airyExtremal) ((y : ℂ) * I)‖ =
        y * (c * (‖airyAiC ((y ^ 2 : ℝ) : ℂ)‖ ^ 2 / (y ^ 2 - airyZero 1))) *
          Real.exp ((4 / 3) * y ^ 3) := by
      unfold airyQG
      rw [norm_mul, norm_mul, hsq, hnormE, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos hy0, Pi.smul_apply, Complex.real_smul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, hnormExt]
    -- Sector lower bound on `‖Ai(y²)‖²` via `airyAiC_sq_ge_sector` at `s = 1`
    have hnorm_y2 : ‖((y ^ 2 : ℝ) : ℂ)‖ = y ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]
    have hy2_rpow : (y ^ 2) ^ (3 / 2 : ℝ) = y ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    have hsec : airyEnv ((y ^ 2 : ℝ) : ℂ) / (16 * π * √(y ^ 2)) ≤
        ‖airyAiC ((y ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
      have h := airyAiC_sq_ge_sector (z := ((y ^ 2 : ℝ) : ℂ)) (s := 1) one_pos
        (by rw [hnorm_y2]; exact hy2_pos)
        (by rw [hnorm_y2, Complex.ofReal_re]; norm_num)
        (by
          rw [hnorm_y2, hy2_rpow, one_pow, Real.sqrt_one, one_mul, one_mul]
          have hy3 : 1 ≤ y ^ 3 := by nlinarith
          rw [div_le_iff₀ (by positivity)]
          linarith)
      simpa [hnorm_y2] using h
    have henv : airyEnv ((y ^ 2 : ℝ) : ℂ) = Real.exp (-(4 / 3) * y ^ 3) := by
      unfold airyEnv
      have hcp : (((y ^ 2 : ℝ) : ℂ) ^ (3 / 2 : ℂ)) = (((y ^ 2) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (sq_nonneg y)]; norm_num
      rw [hcp, Complex.ofReal_re, hy2_rpow]
    rw [henv, Real.sqrt_sq hy0.le] at hsec
    have hprod_exp : Real.exp (-(4 / 3) * y ^ 3) * Real.exp ((4 / 3) * y ^ 3) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hge : c / (16 * π * (y ^ 2 - airyZero 1)) ≤ ‖airyQG (c • airyExtremal) ((y : ℂ) * I)‖ := by
      rw [hnormQG]
      calc c / (16 * π * (y ^ 2 - airyZero 1))
          = y * (c * ((Real.exp (-(4 / 3) * y ^ 3) / (16 * π * y)) / (y ^ 2 - airyZero 1))) *
              Real.exp ((4 / 3) * y ^ 3) := by
            have hpi : π ≠ 0 := Real.pi_pos.ne'
            have hyne : y ≠ 0 := hy0.ne'
            have hdn : y ^ 2 - airyZero 1 ≠ 0 := hden_pos.ne'
            have hrw : y * (c * ((Real.exp (-(4 / 3) * y ^ 3) / (16 * π * y)) / (y ^ 2 - airyZero 1))) *
                Real.exp ((4 / 3) * y ^ 3) =
                (c / (16 * π * (y ^ 2 - airyZero 1))) *
                  (Real.exp (-(4 / 3) * y ^ 3) * Real.exp ((4 / 3) * y ^ 3)) := by
              field_simp
            rw [hrw, hprod_exp, mul_one]
        _ ≤ y * (c * (‖airyAiC ((y ^ 2 : ℝ) : ℂ)‖ ^ 2 / (y ^ 2 - airyZero 1))) *
              Real.exp ((4 / 3) * y ^ 3) := by
            have he0 : 0 ≤ Real.exp ((4 / 3) * y ^ 3) := (Real.exp_pos _).le
            gcongr
    have hle := hge.trans (hdec y hy0)
    have hmul := mul_le_mul_of_nonneg_right hle hden_pos.le
    have hlhs : c / (16 * π * (y ^ 2 - airyZero 1)) * (y ^ 2 - airyZero 1) = c / (16 * π) := by
      have hpi : π ≠ 0 := Real.pi_pos.ne'
      have hdn : y ^ 2 - airyZero 1 ≠ 0 := hden_pos.ne'
      field_simp
    have hrhs : C₀ * y⁻¹ * Real.exp (-α * y) * (y ^ 2 - airyZero 1) =
        C₀ * ((y ^ 2 - airyZero 1) / y) * Real.exp (-α * y) := by ring
    linarith
  -- Pass `y → ∞`: RHS → 0 while `c / (16 π) > 0`
  have htend : Tendsto (fun y : ℝ => C₀ * ((y ^ 2 - airyZero 1) / y) * Real.exp (-α * y))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => y * Real.exp (-α * y)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hcomp := h.comp (tendsto_id.const_mul_atTop hα)
      have hdiv := hcomp.div_const α
      rw [zero_div] at hdiv
      refine hdiv.congr fun y => ?_
      simp only [Function.comp_def, pow_one, id_eq]
      rw [← neg_mul]
      field_simp [hα.ne']
    have h2 : Tendsto (fun y : ℝ => (-airyZero 1) * y⁻¹ * Real.exp (-α * y)) atTop (𝓝 0) := by
      have ha : Tendsto (fun y : ℝ => (-airyZero 1) * y⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul (-airyZero 1)
      have hb : Tendsto (fun y : ℝ => Real.exp (-α * y)) atTop (𝓝 0) := by
        simpa [Function.comp_def, neg_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
      simpa using ha.mul hb
    have h3 : Tendsto (fun y : ℝ => C₀ * (y * Real.exp (-α * y) + (-airyZero 1) * y⁻¹ * Real.exp (-α * y)))
        atTop (𝓝 0) := by
      simpa using (h1.add h2).const_mul C₀
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    field_simp [hy.ne']
    ring
  have hle0 : c / (16 * π) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy using hlb y hy)
  have hpos : 0 < c / (16 * π) := by positivity
  linarith

/-! ### Section 3: Shared sub-weight machinery (reused by `SpinZL8aNorm`) -/

/-- Moving-cutoff feasible sequence `L8MovingFeasible u₁ s` with `0 < s.C1` is `s.Admissible 1`. -/
lemma L8MovingFeasible.admissible {u₁ : ℕ → ℝ} {s : L8Seq} (hC1 : 0 < s.C1)
    (hfs : L8MovingFeasible u₁ s) : s.Admissible 1 := by
  refine ⟨hC1, hfs.tendsto_a, Eventually.of_forall hfs.test, ?_,
    Eventually.of_forall fun n => (hfs.mass_eq n).le⟩
  filter_upwards [hfs.tendsto_a.eventually eventually_nuTilde_shifts] with n hn
  rw [hfs.N_eq n, hfs.μ_eq n]
  exact ⟨dvd_mul_right _ _, hn.1, hn.2.1, hn.2.2⟩

/-- **Uniform summed `L¹` bound for all rows (`spinnotes:L5` + Cardy ratio):**
for any `L8MovingFeasible u₁ s` with `u₁ n → a₁` and `0 < s.C1`, and any `R ≥ 0`, eventually
`∑_{j < J n} ω n j ∫_{-R}^R ‖H̃_j‖ ≤ 2`. -/
theorem l8a_subweight_l1_sum (E : SpinZAuxEnclosure) {u₁ : ℕ → ℝ} {s : L8Seq} (hC1 : 0 < s.C1)
    (hu₁ : Tendsto u₁ atTop (𝓝 (airyZero 1))) (hfs : L8MovingFeasible u₁ s) :
    ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop,
      ∑ j ∈ Finset.range (s.J n), s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ ≤ 2 := by
  obtain ⟨a_L5, C_L5, hC_L5, ha_L5, hL5⟩ := spinZ_L5_eqL28 E
  obtain ⟨a_c, _, ha_c, _, hCardy⟩ := cardySliceRatio_window_bounds (C1 := s.C1) (K2 := 1) hC1 one_pos
  set M : ℝ := |airyZero 1| + 1
  have hu₁_M : ∀ᶠ n in atTop, |u₁ n| ≤ M :=
    ((continuous_abs.continuousAt.tendsto.comp hu₁).eventually
      (Iio_mem_nhds (lt_add_one |airyZero 1|))).mono fun _ h => h.le
  intro R hR
  have hlogR : ∀ᶠ a : ℝ in atTop, R ≤ 1 * (Real.log a) ^ (2 / 3 : ℝ) :=
    eventually_le_log_rpow 1 R one_pos
  have hT_bd : ∀ᶠ a : ℝ in atTop, airyScale a * M ≤ (1 / 100 : ℝ) * a := by
    have hsf : 0 < airyScaleFactor := by
      unfold airyScaleFactor; exact mul_pos cStar_pos (Real.rpow_pos_of_pos (by norm_num) _)
    have hsmall := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3)
      (airyScaleFactor * M) (1 / 100) (by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with a ha hsm
    have hsc : airyScale a = airyScaleFactor * a ^ (1 / 3 : ℝ) := by
      unfold airyScale airyScaleFactor; rw [Real.mul_rpow (by norm_num) ha.le, mul_assoc]
    rw [hsc]
    have hpow : a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ)) * a := by
      calc a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ) + 1) := by congr 1; norm_num
        _ = a ^ (-(2 / 3 : ℝ)) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
        _ = a ^ (-(2 / 3 : ℝ)) * a := by rw [Real.rpow_one]
    calc airyScaleFactor * a ^ (1 / 3 : ℝ) * M
        = (a ^ (-(2 / 3 : ℝ)) * (airyScaleFactor * M)) * a := by rw [hpow]; ring
      _ ≤ (1 / 100 : ℝ) * a := mul_le_mul_of_nonneg_right hsm ha.le
  have hER_bd : ∀ᶠ a : ℝ in atTop, airyScale a * R ≤ 9 * a := by
    have hsmall := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3)
      (airyScaleFactor * R) 9 (by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with a ha hsm
    have hsc : airyScale a = airyScaleFactor * a ^ (1 / 3 : ℝ) := by
      unfold airyScale airyScaleFactor; rw [Real.mul_rpow (by norm_num) ha.le, mul_assoc]
    rw [hsc]
    have hpow : a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ)) * a := by
      calc a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ) + 1) := by congr 1; norm_num
        _ = a ^ (-(2 / 3 : ℝ)) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
        _ = a ^ (-(2 / 3 : ℝ)) * a := by rw [Real.rpow_one]
    calc airyScaleFactor * a ^ (1 / 3 : ℝ) * R
        = (a ^ (-(2 / 3 : ℝ)) * (airyScaleFactor * R)) * a := by rw [hpow]; ring
      _ ≤ 9 * a := mul_le_mul_of_nonneg_right hsm ha.le
  have herr_le1 : ∀ᶠ a : ℝ in atTop, C_L5 * (a ^ 42)⁻¹ ≤ 1 := by
    have h1 : Tendsto (fun a : ℝ => C_L5 * (a ^ 42)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 42 ≠ 0))).const_mul C_L5
    exact h1.eventually (ge_mem_nhds one_pos)
  filter_upwards [hfs.tendsto_a.eventually_ge_atTop (max a_L5 a_c),
    hfs.tendsto_a.eventually hlogR, hfs.tendsto_a.eventually hT_bd,
    hfs.tendsto_a.eventually hER_bd, hfs.tendsto_a.eventually herr_le1, hu₁_M] with
    n hage hRhi hTn hERn hCL5_1 hn
  have haL5 : a_L5 ≤ s.a n := (le_max_left _ _).trans hage
  have hac : a_c ≤ s.a n := (le_max_right _ _).trans hage
  have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
  have ha0 : 0 < s.a n := by linarith
  set a := s.a n
  set T := kappaStar * a - airyScale a * u₁ n
  set J₁ := 2 * airyJMax s.C1 a
  have hs_pos : 0 < airyScale a := airyScale_pos ha0
  have hT_le : T ≤ (kappaStar + 1 / 100) * a := by
    have h1 : airyScale a * (-u₁ n) ≤ airyScale a * M :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hn).1]) hs_pos.le
    dsimp only [T]; linarith
  have hEc : kappaStar * a - airyScale a * (-R) ≤ 10 * a := by
    have hκ : kappaStar < 1 := kappaStar_lt_one; nlinarith
  have habs_L5 := (hL5 a haL5 T hT_le (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)).1
  have hwin_R := hCardy hac (j := J₁) (u := R) le_rfl (by rw [abs_of_nonneg hR]; exact hRhi)
  have hcardy_lo : ∀ j ≤ J₁, ∀ u ∈ Icc (-R) R, 1 / 2 ≤ cardySliceRatio a j u := fun j hj u hu =>
    (hCardy hac hj ((abs_le.2 hu).trans hRhi)).2.2.2.1
  have hl1 := (l8_slice_l1_le ha2 (hfs.test n) (6 * nuTildeK a) (3 * nuTildeK a) J₁
    (by linarith : -R ≤ R) (by positivity : 0 ≤ 1 + C_L5 * (a ^ 42)⁻¹)
    (by norm_num : (0 : ℝ) < 1 / 2) hwin_R.2.1 hwin_R.1 hEc
    (airyChi_nonneg s.C1 a) (fun j _ => airyChi_le_one s.C1 a j)
    hcardy_lo habs_L5).1
  have hEq : ∑ j ∈ Finset.range (s.J n), s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ =
      ∑ j ∈ Finset.range (J₁ + 1), (airyW j * airyChi s.C1 a j) *
        ∫ u in (-R)..R, ‖airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0 (u : ℂ)‖ := by
    unfold L8Seq.J L8Seq.ω L8Seq.H airyOmega
    rw [hfs.N_eq n, hfs.μ_eq n]
  rw [hEq]
  have hdiv : (1 + C_L5 * (a ^ 42)⁻¹) / (2 * (1 / 2 : ℝ)) = 1 + C_L5 * (a ^ 42)⁻¹ := by ring
  rw [hdiv] at hl1
  linarith

/-- **Uniform `L¹` bound for arbitrary sub-weights `0 ≤ v ≤ s.ω`:** eventually
`∫_{-R}^R ‖rowSum (s.J n) (v n) (s.H n) x‖ ≤ 2` for every `R ≥ 0`. -/
theorem l8a_subweight_l1 (E : SpinZAuxEnclosure) {u₁ : ℕ → ℝ} {s : L8Seq} (hC1 : 0 < s.C1)
    (hu₁ : Tendsto u₁ atTop (𝓝 (airyZero 1))) (hfs : L8MovingFeasible u₁ s)
    {v : ℕ → ℕ → ℝ} (hv0 : ∀ n j, 0 ≤ v n j) (hvω : ∀ n j, v n j ≤ s.ω n j) :
    ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop,
      ∫ x in (-R)..R, ‖rowSum (s.J n) (v n) (s.H n) (x : ℂ)‖ ≤ 2 := by
  have hadm := hfs.admissible hC1
  intro R hR
  filter_upwards [l8a_subweight_l1_sum E hC1 hu₁ hfs R hR, L8Seq.hol hadm (R + 1)] with n hsum hhol
  have hmem : ∀ x ∈ Icc (-R) R, (x : ℂ) ∈ ball (0 : ℂ) (R + 1) := by
    intro x hx; rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_le.2 hx]
  have hcontH : ∀ j ∈ Finset.range (s.J n), ContinuousOn (fun x : ℝ => ‖s.H n j (x : ℂ)‖) (Icc (-R) R) :=
    fun j hj => ((hhol j (Finset.mem_range.1 hj)).continuousOn.comp
      Complex.continuous_ofReal.continuousOn (fun x hx => hmem x hx)).norm
  have hcontS : ContinuousOn (fun x : ℝ => ‖rowSum (s.J n) (v n) (s.H n) (x : ℂ)‖) (Icc (-R) R) := by
    have hd : DifferentiableOn ℂ (rowSum (s.J n) (v n) (s.H n)) (ball 0 (R + 1)) := by
      unfold rowSum
      exact DifferentiableOn.fun_sum fun j hj =>
        (differentiableOn_const _).mul (hhol j (Finset.mem_range.1 hj))
    exact (hd.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun x hx => hmem x hx)).norm
  have hint_j : ∀ j ∈ Finset.range (s.J n),
      IntervalIntegrable (fun x : ℝ => v n j * ‖s.H n j (x : ℂ)‖) volume (-R) R := fun j hj =>
    (continuousOn_const.mul (hcontH j hj)).intervalIntegrable_of_Icc (by linarith)
  have hint_sum : IntervalIntegrable
      (fun x : ℝ => ∑ j ∈ Finset.range (s.J n), v n j * ‖s.H n j (x : ℂ)‖) volume (-R) R := by
    have := IntervalIntegrable.sum (Finset.range (s.J n)) hint_j
    convert this using 1; ext x; simp [Finset.sum_apply]
  calc ∫ x in (-R)..R, ‖rowSum (s.J n) (v n) (s.H n) (x : ℂ)‖
      ≤ ∫ x in (-R)..R, ∑ j ∈ Finset.range (s.J n), v n j * ‖s.H n j (x : ℂ)‖ := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (hcontS.intervalIntegrable_of_Icc (by linarith)) hint_sum fun x _ => ?_
        unfold rowSum
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv0 n j)]
    _ = ∑ j ∈ Finset.range (s.J n), v n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ := by
        rw [intervalIntegral.integral_finsetSum hint_j]
        exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
    _ ≤ ∑ j ∈ Finset.range (s.J n), s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hvω n j) ?_
        exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
    _ ≤ 2 := hsum

/-- **Diagonal Montel along any subsequence `ψ` for arbitrary sub-weights `0 ≤ v ≤ s.ω`.** -/
lemma l8a_subweight_exists_limit (E' : SpinZEnclosures) {s : L8Seq} (hadm : s.Admissible 1)
    {v : ℕ → ℕ → ℝ} (hv0 : ∀ n j, 0 ≤ v n j) (hvω : ∀ n j, v n j ≤ s.ω n j)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ Differentiable ℂ g ∧
      TendstoLocallyUniformlyOn
        (fun m => rowSum (s.J (ψ (φ m))) (v (ψ (φ m))) (s.H (ψ (φ m)))) g atTop univ := by
  have hhol : ∀ R : ℝ, 0 ≤ R → ∀ᶠ k in atTop,
      DifferentiableOn ℂ (rowSum (s.J (ψ k)) (v (ψ k)) (s.H (ψ k))) (ball 0 R) := by
    intro R _
    refine (hψ.tendsto_atTop.eventually (L8Seq.hol hadm R)).mono fun k hk => ?_
    unfold rowSum
    exact DifferentiableOn.fun_sum fun j hj =>
      (differentiableOn_const _).mul (hk j (Finset.mem_range.1 hj))
  have hbdd : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball (0 : ℂ) R,
      ‖rowSum (s.J (ψ k)) (v (ψ k)) (s.H (ψ k)) z‖ ≤ M := by
    intro R _
    obtain ⟨C, hC⟩ := L8Seq.bdd E' hadm R
    refine ⟨C, (hψ.tendsto_atTop.eventually hC).mono fun k hk z hz => ?_⟩
    unfold rowSum
    calc ‖∑ j ∈ Finset.range (s.J (ψ k)), ((v (ψ k) j : ℝ) : ℂ) * s.H (ψ k) j z‖
        ≤ ∑ j ∈ Finset.range (s.J (ψ k)), ‖((v (ψ k) j : ℝ) : ℂ) * s.H (ψ k) j z‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (s.J (ψ k)), ‖s.H (ψ k) j z‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv0 _ _)]
          exact mul_le_of_le_one_left (norm_nonneg _) ((hvω _ _).trans (s.ω_le_one _ _))
      _ ≤ C := hk z hz
  exact montel_exhaustion_entire (fun k => rowSum (s.J (ψ k)) (v (ψ k)) (s.H (ψ k))) hhol hbdd

/-- **Real symmetry of any sub-weight limit.** -/
lemma l8a_subweight_conj {s : L8Seq} (hadm : s.Admissible 1)
    {v : ℕ → ℕ → ℝ} {θ : ℕ → ℕ} {g : ℂ → ℂ} (hθ : StrictMono θ)
    (hlim : TendstoLocallyUniformlyOn (fun m => rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m))) g atTop univ)
    (z : ℂ) : g (conj z) = conj (g z) := by
  have h1 : Tendsto (fun m => rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m)) (conj z)) atTop (𝓝 (g (conj z))) :=
    hlim.tendsto_at (mem_univ _)
  have h2 : Tendsto (fun m => conj (rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m)) z)) atTop (𝓝 (conj (g z))) :=
    (Complex.continuous_conj.tendsto _).comp (hlim.tendsto_at (mem_univ _))
  have hev : ∀ᶠ m in atTop, rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m)) (conj z) =
      conj (rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m)) z) := by
    have hz : z ∈ ball (0 : ℂ) (‖z‖ + 1) := by rw [mem_ball_zero_iff]; linarith
    filter_upwards [hθ.tendsto_atTop.eventually (L8Seq.conj_symm hadm (‖z‖ + 1))] with m hm
    unfold rowSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_mul, Complex.conj_ofReal, hm j (Finset.mem_range.1 hj) z hz]
  exact tendsto_nhds_unique (h1.congr' hev) h2

/-- **Integrability on `ℝ` of any sub-weight limit.** -/
lemma l8a_subweight_integrable (E : SpinZAuxEnclosure) {u₁ : ℕ → ℝ} {s : L8Seq} (hC1 : 0 < s.C1)
    (hu₁ : Tendsto u₁ atTop (𝓝 (airyZero 1))) (hfs : L8MovingFeasible u₁ s)
    {v : ℕ → ℕ → ℝ} (hv0 : ∀ n j, 0 ≤ v n j) (hvω : ∀ n j, v n j ≤ s.ω n j)
    {θ : ℕ → ℕ} {g : ℂ → ℂ} (hθ : StrictMono θ) (hg : Differentiable ℂ g)
    (hlim : TendstoLocallyUniformlyOn (fun m => rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m))) g atTop univ) :
    Integrable (fun x : ℝ => g (x : ℂ)) := by
  have hadm := hfs.admissible hC1
  have hbd : ∀ R : ℝ, 0 ≤ R → ∫ x in (-R)..R, ‖g (x : ℂ)‖ ≤ 2 := by
    intro R hR
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε' : 0 < ε / (2 * R + 1) := by positivity
    have hcont : ∀ᶠ m in atTop,
        ContinuousOn (fun x : ℝ => rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m)) (x : ℂ)) (Icc (-R) R) := by
      have hmem : ∀ y ∈ Icc (-R) R, (y : ℂ) ∈ ball (0 : ℂ) (R + 1) := by
        intro y hy; rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_le.2 hy]
      filter_upwards [hθ.tendsto_atTop.eventually (L8Seq.hol hadm (R + 1))] with m hm
      have hd : DifferentiableOn ℂ (rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m))) (ball 0 (R + 1)) := by
        unfold rowSum
        exact DifferentiableOn.fun_sum fun j hj =>
          (differentiableOn_const _).mul (hm j (Finset.mem_range.1 hj))
      exact hd.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun y hy => hmem y hy)
    obtain ⟨m, hm1, hm2, hm3⟩ := ((hθ.tendsto_atTop.eventually (l8a_subweight_l1 E hC1 hu₁ hfs hv0 hvω R hR)).and
      (hcont.and (L8RowFacts.unif_closedBall hlim R hε'))).exists
    have hgc : Continuous fun x : ℝ => ‖g (x : ℂ)‖ := (hg.continuous.comp Complex.continuous_ofReal).norm
    calc ∫ x in (-R)..R, ‖g (x : ℂ)‖
        ≤ ∫ x in (-R)..R, (‖rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m)) (x : ℂ)‖ + ε / (2 * R + 1)) := by
          refine intervalIntegral.integral_mono_on (by linarith) (hgc.intervalIntegrable _ _)
            ((hm2.norm.intervalIntegrable_of_Icc (by linarith)).add intervalIntegrable_const) fun x hx => ?_
          have h1 := hm3 (x : ℂ) (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hx)
          have h2 : ‖g (x : ℂ)‖ ≤ ‖rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m)) (x : ℂ)‖ +
              ‖rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m)) (x : ℂ) - g (x : ℂ)‖ := by
            have := norm_sub_le (rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m)) (x : ℂ))
              (rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m)) (x : ℂ) - g (x : ℂ))
            simpa using this
          linarith
      _ = (∫ x in (-R)..R, ‖rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m)) (x : ℂ)‖) +
            (R - -R) * (ε / (2 * R + 1)) := by
          rw [intervalIntegral.integral_add (hm2.norm.intervalIntegrable_of_Icc (by linarith))
            intervalIntegrable_const]
          simp only [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 2 + ε := by
          have h5 : (R - -R) * (ε / (2 * R + 1)) ≤ ε := by
            rw [show R - -R = 2 * R by ring, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
          linarith
  have hgc : Continuous fun x : ℝ => g (x : ℂ) := hg.continuous.comp Complex.continuous_ofReal
  refine integrable_of_intervalIntegral_norm_bounded (a := fun i : ℕ => -(i : ℝ))
    (b := fun i : ℕ => (i : ℝ)) (l := atTop) 2
    (fun i => hgc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop ?_
  filter_upwards [Eventually.of_forall fun i : ℕ => (Nat.cast_nonneg i : (0 : ℝ) ≤ i)] with i hi
  simpa using hbd (i : ℝ) hi

/-- **Nonnegativity on `(-∞, a₁]` of any sub-weight limit (`spinnotes:L8a`):**
for `0 ≤ v n j ≤ s.ω n j`, every locally uniform entire limit `g` of `∑ v H̃` satisfies
`0 ≤ (g x).re` for all `x ≤ airyZero 1`. -/
theorem l8a_subweight_nonneg (E : SpinZAuxEnclosure) {u₁ : ℕ → ℝ} {s : L8Seq} (hC1 : 0 < s.C1)
    (hu₁ : Tendsto u₁ atTop (𝓝 (airyZero 1))) (hfs : L8MovingFeasible u₁ s)
    {v : ℕ → ℕ → ℝ} (hv0 : ∀ n j, 0 ≤ v n j) (hvω : ∀ n j, v n j ≤ s.ω n j)
    {θ : ℕ → ℕ} {g : ℂ → ℂ} (hθ : StrictMono θ) (hg : Differentiable ℂ g)
    (hlim : TendstoLocallyUniformlyOn (fun m => rowSum (s.J (θ m)) (v (θ m)) (s.H (θ m))) g atTop univ)
    (x : ℝ) (hx : x ≤ airyZero 1) : 0 ≤ (g (x : ℂ)).re := by
  have hadm := hfs.admissible hC1
  -- First prove `0 ≤ (g y).re` for every `y < airyZero 1`
  have hlt : ∀ y : ℝ, y < airyZero 1 → 0 ≤ (g (y : ℂ)).re := by
    intro y hy
    set R : ℝ := |y| + |airyZero 1| + 2 with hR_def
    have hRy : -R < y := by have := neg_abs_le y; have := abs_nonneg (airyZero 1); linarith
    have hRa : -R < airyZero 1 := hRy.trans hy
    have habs_lt : |airyZero 1| < R := by rw [abs_of_neg (airyZero_neg 1)]; linarith
    have hu₁_R : ∀ᶠ n in atTop, |u₁ n| ≤ R :=
      ((continuous_abs.continuousAt.tendsto.comp hu₁).eventually (Iio_mem_nhds habs_lt)).mono fun _ h => h.le
    have hneg_mov := l8_sign_neg_moving E hC1 hfs R hu₁_R
    have hneg_y : Tendsto (fun n => ∑ j ∈ Finset.range (s.J n),
        s.ω n j * ∫ t in (-R)..y, max (-(s.H n j (t : ℂ)).re) 0) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hneg_mov ?_ ?_
      · exact Eventually.of_forall fun n => Finset.sum_nonneg fun j _ =>
          mul_nonneg (s.ω_nonneg n j)
            (intervalIntegral.integral_nonneg hRy.le fun _ _ => le_max_right _ _)
      · filter_upwards [hu₁.eventually (Ioi_mem_nhds hy), hu₁_R, L8Seq.hol hadm (R + 1)] with n hgt hleR hhol
        refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (s.ω_nonneg n j)
        have hmem : ∀ t ∈ Icc (-R) (u₁ n), (t : ℂ) ∈ ball (0 : ℂ) (R + 1) := by
          intro t ht; rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
          have : |t| ≤ R := abs_le.2 ⟨ht.1, ht.2.trans (abs_le.1 hleR).2⟩
          linarith
        have hcontH : ContinuousOn (fun t : ℝ => s.H n j (t : ℂ)) (Icc (-R) (u₁ n)) :=
          (hhol j (Finset.mem_range.1 hj)).continuousOn.comp Complex.continuous_ofReal.continuousOn
            (fun t ht => hmem t ht)
        have hcontM : ContinuousOn (fun t : ℝ => max (-(s.H n j (t : ℂ)).re) 0) (Icc (-R) (u₁ n)) :=
          (continuous_id.max continuous_const).comp_continuousOn
            (Complex.continuous_re.comp_continuousOn hcontH).neg
        exact intervalIntegral.integral_mono_interval le_rfl hRy.le hgt.le
          (Eventually.of_forall fun _ => le_max_right _ _)
          (hcontM.intervalIntegrable_of_Icc (hRy.trans hgt).le)
    have hmem_y : ∀ t ∈ Icc (-R) y, (t : ℂ) ∈ ball (0 : ℂ) (R + 1) := by
      intro t ht; rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have : |t| ≤ R := abs_le.2 ⟨ht.1, by have := le_abs_self y; have := abs_nonneg (airyZero 1); linarith [ht.2]⟩
      linarith
    have hcont : ∀ᶠ n in atTop, ∀ j < s.J n, ContinuousOn (s.H n j ∘ ((↑) : ℝ → ℂ)) (Icc (-R) y) := by
      filter_upwards [L8Seq.hol hadm (R + 1)] with n hn j hj
      exact (hn j hj).continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => hmem_y t ht)
    have hgc : ContinuousOn (g ∘ ((↑) : ℝ → ℂ)) (Icc (-R) y) :=
      hg.continuous.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun _ _ => mem_univ _)
    have hI := neg_mass_limit (J := s.J) (H := s.H) (v := s.ω) (w := v) (θ := θ)
      (c := -R) (d := y) hθ.tendsto_atTop hv0 hvω hcont hRy hneg_y hgc (by
        intro ε hε
        filter_upwards [L8RowFacts.unif_closedBall hlim (R + 1) hε] with m hm t ht
        exact hm (t : ℂ) (mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 (hmem_y t ht)).le))
    have hz := eq_zero_of_integral_nonpos hRy
      (by have h1 := Complex.continuous_re.comp_continuousOn hgc; fun_prop)
      (fun _ _ => le_max_right _ _) hI
    have h0 := hz y ⟨hRy, le_rfl⟩
    have := le_max_left (-(g (y : ℂ)).re) 0
    rw [h0] at this; linarith
  -- Extend to `x ≤ airyZero 1` by continuity
  have hcont : Continuous fun y : ℝ => (g (y : ℂ)).re :=
    Complex.continuous_re.comp (hg.continuous.comp Complex.continuous_ofReal)
  have hseq : Tendsto (fun k : ℕ => x - 1 / ((k : ℝ) + 1)) atTop (𝓝 x) := by
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h0
  refine ge_of_tendsto (hcont.continuousAt.tendsto.comp hseq) (Eventually.of_forall fun k => ?_)
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  exact hlt _ (by linarith)

/-! ### Section 4: Lipschitz spin taper `spinTaper δ` and its `L8RowFacts` -/

/-- Explicit Lipschitz cutoff `θ_δ : ℝ → ℝ` equal to `0` on `(-∞, δ]`, `1` on `[2δ, ∞)`, and
linear on `[δ, 2δ]` (`spinnotes:L8a`, line 1416). -/
noncomputable def spinTaper (δ x : ℝ) : ℝ := min 1 (max 0 ((x - δ) / δ))

lemma spinTaper_nonneg (δ x : ℝ) : 0 ≤ spinTaper δ x :=
  le_min zero_le_one (le_max_left _ _)

lemma spinTaper_le_one (δ x : ℝ) : spinTaper δ x ≤ 1 := min_le_left _ _

lemma spinTaper_eq_zero_of_le {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ δ) : spinTaper δ x = 0 := by
  unfold spinTaper
  have h1 : (x - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [max_eq_left h1, min_eq_right zero_le_one]

lemma spinTaper_eq_one_of_ge {δ x : ℝ} (hδ : 0 < δ) (hx : 2 * δ ≤ x) : spinTaper δ x = 1 := by
  unfold spinTaper
  have h1 : 1 ≤ (x - δ) / δ := (one_le_div hδ).2 (by linarith)
  rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]

lemma spinTaper_lipschitz {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |spinTaper δ x - spinTaper δ y| ≤ (1 / δ) * |x - y| := by
  have hmin : ∀ a b : ℝ, |min (1 : ℝ) a - min 1 b| ≤ |a - b| := fun a b => by
    rw [abs_le]; constructor <;>
      cases le_total 1 a <;> cases le_total 1 b <;>
      simp [*] <;>
      linarith [le_abs_self (a - b), neg_abs_le (a - b)]
  have hmax : ∀ a b : ℝ, |max (0 : ℝ) a - max 0 b| ≤ |a - b| := fun a b => by
    rw [abs_le]; constructor <;>
      cases le_total 0 a <;> cases le_total 0 b <;>
      simp [*] <;>
      linarith [le_abs_self (a - b), neg_abs_le (a - b)]
  unfold spinTaper
  have h1 := (hmin (max 0 ((x - δ) / δ)) (max 0 ((y - δ) / δ))).trans
    (hmax ((x - δ) / δ) ((y - δ) / δ))
  have h3 : (x - δ) / δ - (y - δ) / δ = (1 / δ) * (x - y) := by field_simp [hδ.ne']; ring
  rw [h3, abs_mul, abs_of_pos (one_div_pos.2 hδ)] at h1
  exact h1

/-- Raw-average matching for any Lipschitz taper `θ : [0, ∞) → [0, 1]`
(from `spinZ_L7_raw_average_tapered`). -/
lemma l8a_taper_raw (E' : SpinZEnclosures) {s : L8Seq} (hadm : s.Admissible 1)
    {θ : ℝ → ℝ} {Lθ : ℝ} (hLθ : 0 ≤ Lθ)
    (hθ01 : ∀ x : ℝ, 0 ≤ x → 0 ≤ θ x ∧ θ x ≤ 1)
    (hθlip : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |θ x - θ y| ≤ Lθ * |x - y|)
    (R : ℝ) (_hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) R, z ∈ Complex.slitPlane →
      ‖rowSum (s.J n) (fun j => s.ω n j * θ (airyLambda (s.a n) j)) (s.F n) z -
        rowSum (s.J n) (fun j => s.ω n j * θ (airyLambda (s.a n) j)) (s.H n) z‖ ≤ ε := by
  obtain ⟨a₀, C, ha₀, hC, hTap⟩ := spinZ_L7_raw_average_tapered E' hadm.hC1
  set R' : ℝ := max R 1
  have hlog := eventually_le_log_rpow 1 R' one_pos
  have hsmall := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 1 / 3)
    (C * (1 + Lθ) * Real.exp (C * R' ^ (3 / 2 : ℝ))) ε hε
  filter_upwards [hadm.eventually_good a₀, hadm.tendsto_a.eventually hlog,
    hadm.tendsto_a.eventually hsmall] with n hg hlogn hsm z hz _
  obtain ⟨ha, hΦ, ⟨hN6, hN1, hμ1, hNμ⟩, hM⟩ := hg
  have hzR : ‖z‖ ≤ R' := ((mem_ball_zero_iff.1 hz).le).trans (le_max_left _ _)
  have hlogn' : R' ≤ (Real.log (s.a n)) ^ (2 / 3 : ℝ) := by simpa [one_mul] using hlogn
  have h1 := ((hTap ha hN6 hN1 hμ1 hNμ hΦ (R := R') (le_max_right R 1) hlogn').1
    hLθ hθ01 hθlip).1 hzR
  refine h1.trans (le_trans ?_ hsm)
  have hE : 0 ≤ Real.exp (C * R' ^ (3 / 2 : ℝ)) := (Real.exp_pos _).le
  have ha0 : 0 ≤ s.a n ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by linarith [ha₀, ha]) _
  calc C * (1 + Lθ) * s.a n ^ (-(1 / 3 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n))) *
        Real.exp (C * R' ^ (3 / 2 : ℝ))
      = C * (1 + Lθ) * s.a n ^ (-(1 / 3 : ℝ)) * s.mass n * Real.exp (C * R' ^ (3 / 2 : ℝ)) := rfl
    _ ≤ C * (1 + Lθ) * s.a n ^ (-(1 / 3 : ℝ)) * 1 * Real.exp (C * R' ^ (3 / 2 : ℝ)) := by gcongr
    _ = s.a n ^ (-(1 / 3 : ℝ)) * (C * (1 + Lθ) * Real.exp (C * R' ^ (3 / 2 : ℝ))) := by ring

/-- **`L8RowFacts` for any Lipschitz taper `θ : [0, ∞) → [0, 1]`** (using the same `W` as
`L8Seq.rowFacts_subweight_hardy`). -/
theorem l8a_taper_rowFacts (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    {u₁ : ℕ → ℝ} {s : L8Seq} (hC1 : 0 < s.C1)
    (hu₁ : Tendsto u₁ atTop (𝓝 (airyZero 1))) (hfs : L8MovingFeasible u₁ s)
    {θ : ℝ → ℝ} {Lθ : ℝ} (hLθ : 0 ≤ Lθ)
    (hθ01 : ∀ x : ℝ, 0 ≤ x → 0 ≤ θ x ∧ θ x ≤ 1)
    (hθlip : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |θ x - θ y| ≤ Lθ * |x - y|) :
    ∃ W : ℕ → ℝ → ℝ,
      L8RowFacts s.J s.H s.F (fun n j => s.ω n j * θ (airyLambda (s.a n) j)) W := by
  have hadm := hfs.admissible hC1
  obtain ⟨W, -, hWm, hW0, hWmass, hWhardy⟩ := L8Seq.rowFacts_subweight_hardy E' hadm
  have hv0 : ∀ n j, 0 ≤ s.ω n j * θ (airyLambda (s.a n) j) := fun n j =>
    mul_nonneg (s.ω_nonneg n j) (hθ01 _ (airyLambda_nonneg (by linarith [hfs.a_ge n]) j)).1
  have hvω : ∀ n j, s.ω n j * θ (airyLambda (s.a n) j) ≤ s.ω n j := fun n j =>
    mul_le_of_le_one_right (s.ω_nonneg n j) (hθ01 _ (airyLambda_nonneg (by linarith [hfs.a_ge n]) j)).2
  exact ⟨W, ⟨hv0, fun n j => (hvω n j).trans (s.ω_le_one n j),
    fun R _ => L8Seq.hol hadm R, fun R _ => L8Seq.conj_symm hadm R,
    fun R _ => L8Seq.bdd E' hadm R, ⟨2, l8a_subweight_l1 E hC1 hu₁ hfs hv0 hvω⟩,
    fun R hR ε hε => l8a_taper_raw E' hadm hLθ hθ01 hθlip R hR hε,
    hWm, hW0, hWmass, hWhardy _ hv0 hvω⟩⟩

/-! ### Section 5: Spin-penalty decay bound for `f_θ` and `f_θ = 0` -/

/-- **Spin-penalty exponential decay of any limit `f_θ` of the `spinTaper δ`-weighted sum
(`spinnotes:L8a`, lines 1427–1438):** there is `C₀ ≥ 0` (independent of `y`) such that
`‖airyQG f_θ (i y)‖ ≤ C₀ y⁻¹ exp(-spinPenaltyConst · δ² · y)` for all `y > 0`. -/
theorem l8a_taper_decay (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    {u₁ : ℕ → ℝ} {s : L8Seq} (hC1 : 0 < s.C1)
    (hu₁ : Tendsto u₁ atTop (𝓝 (airyZero 1))) (hfs : L8MovingFeasible u₁ s)
    {δ : ℝ} (hδ : 0 < δ) {φ : ℕ → ℕ} {fθ : ℂ → ℂ} (hφ : StrictMono φ)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (s.J (φ m)) (fun j => s.ω (φ m) j * spinTaper δ (airyLambda (s.a (φ m)) j))
        (s.H (φ m))) fθ atTop univ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ y : ℝ, 0 < y →
      ‖airyQG fθ ((y : ℂ) * I)‖ ≤ C₀ * y⁻¹ * Real.exp (-spinPenaltyConst * δ ^ 2 * y) := by
  have hadm := hfs.admissible hC1
  obtain ⟨_, _, _, Cb, _, _, _, hCb, hpk⟩ := L8Seq.package E' hadm
  obtain ⟨W, hRows⟩ := l8a_taper_rowFacts E E' hC1 hu₁ hfs (θ := spinTaper δ) (Lθ := 1 / δ)
    (by positivity) (fun x _ => ⟨spinTaper_nonneg δ x, spinTaper_le_one δ x⟩)
    (fun x y _ _ => spinTaper_lipschitz hδ x y)
  refine ⟨Cb / π, by positivity, fun y hy => ?_⟩
  have hz_slit : -(((y : ℂ) * I) ^ 2) ∈ Complex.slitPlane := by
    have : 0 < ((y : ℂ) * I).im := by simpa using hy
    exact L8RowFacts.neg_sq_mem_slitPlane this
  have hpsi : Tendsto (fun m => ‖airyQG
      (rowSum (s.J (φ m)) (fun j => s.ω (φ m) j * spinTaper δ (airyLambda (s.a (φ m)) j)) (s.F (φ m)))
      ((y : ℂ) * I)‖) atTop (𝓝 ‖airyQG fθ ((y : ℂ) * I)‖) := by
    have h1 := hRows.psi_tendsto hφ hlim hz_slit
    unfold airyQG
    exact (((tendsto_const_nhds.mul h1).mul tendsto_const_nhds).norm)
  -- Per-row Hardy bound with spin penalty at `x = 0, Z = y²`
  obtain ⟨a₀, C₁, C₂, Cerr, CJ, ha₀, hC₁, hC₂, hCerr, hCJ, hRow⟩ :=
    hardy_finite_row E' hC1 hy (Z := y ^ 2) (sq_pos_of_pos hy)
  obtain ⟨a₂, CJ₂, ha₂, hCJ₂, hJ2⟩ := airyJ2_div_two_a_le hC1 one_pos
  obtain ⟨Cη, hCη, hEta⟩ := airyChartEta_bound
  have hξ := xiStar_pos
  have hΔev : ∀ᶠ a : ℝ in atTop,
      CJ₂ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ min (xiStar ^ 2 / 2) (1 / (4 * Cη)) := by
    have h := (tendsto_rpow_neg_mul_log_rpow (q := 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3)).const_mul CJ₂
    rw [mul_zero] at h
    have hpos : (0 : ℝ) < min (xiStar ^ 2 / 2) (1 / (4 * Cη)) := lt_min (by positivity) (by positivity)
    filter_upwards [h.eventually (ge_mem_nhds hpos)] with a ha
    simpa [mul_assoc] using ha
  have hρev : ∀ᶠ a : ℝ in atTop,
      a ^ (-(2 / 3 : ℝ)) * (y ^ 2 + 1) ≤ min airyChartRho0 (1 / (4 * Cη)) :=
    eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3) (y ^ 2 + 1) _
      (lt_min airyChartRho0_pos (by positivity))
  -- Upper bound sequence tending to `(Cb / π) * y⁻¹ * exp(-c_spin δ² y)`
  have hRHS_lim : Tendsto (fun m =>
      Real.exp (-spinPenaltyConst * δ ^ 2 * y) * hardyTheta C₁ Cerr CJ (y ^ 2) (s.a (φ m)) *
        (Cb / (π * y) + C₂ * y / s.a (φ m))) atTop
      (𝓝 (Cb / π * y⁻¹ * Real.exp (-spinPenaltyConst * δ ^ 2 * y))) := by
    have hΘ : Tendsto (fun m => hardyTheta C₁ Cerr CJ (y ^ 2) (s.a (φ m))) atTop (𝓝 1) :=
      (tendsto_hardyTheta C₁ Cerr CJ (y ^ 2)).comp (hfs.tendsto_a.comp hφ.tendsto_atTop)
    have herr : Tendsto (fun m => C₂ * y / s.a (φ m)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (hfs.tendsto_a.comp hφ.tendsto_atTop)).const_mul (C₂ * y)
      simpa [div_eq_mul_inv] using this
    have hcomb := ((tendsto_const_nhds (x := Real.exp (-spinPenaltyConst * δ ^ 2 * y))).mul hΘ).mul
      ((tendsto_const_nhds (x := Cb / (π * y))).add herr)
    convert hcomb using 1
    congr 1
    field_simp [Real.pi_pos.ne', hy.ne']
    ring
  refine le_of_tendsto_of_tendsto hpsi hRHS_lim ?_
  have hφt := hφ.tendsto_atTop
  filter_upwards [hφt.eventually (hadm.eventually_good (max (max a₀ a₂) 2)),
    hφt.eventually (hpk 1 le_rfl),
    (hfs.tendsto_a.comp hφt).eventually hΔev,
    (hfs.tendsto_a.comp hφt).eventually hρev,
    (hfs.tendsto_a.comp hφt).eventually (L8Seq.eventually_J_le hC1)] with m hg hpk1 hΔm hρm hJn
  obtain ⟨ha, hΦ, ⟨hN6, hN1, hμ1, hNμ⟩, hM⟩ := hg
  obtain ⟨-, -, -, -, hband, -⟩ := hpk1
  have ha₀m : a₀ ≤ s.a (φ m) := ((le_max_left a₀ a₂).trans (le_max_left _ _)).trans ha
  have ha₂m : a₂ ≤ s.a (φ m) := ((le_max_right a₀ a₂).trans (le_max_left _ _)).trans ha
  have ha2 : 2 ≤ s.a (φ m) := (le_max_right _ _).trans ha
  have ha0 : 0 < s.a (φ m) := by linarith
  set a := s.a (φ m)
  set Φ := s.Φ (φ m)
  set N := s.N (φ m)
  set μ := s.μ (φ m)
  set L := √(airyLn a)
  set Θ := hardyTheta C₁ Cerr CJ (y ^ 2) a
  have hΘ0 : 0 ≤ Θ := by
    have := one_le_hardyTheta hC₁ hCerr.le hCJ.le (sq_nonneg y) (by linarith : (1 : ℝ) ≤ a)
    linarith
  set e₂ : ℝ := C₂ * a ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * (y / L)
  have he₂0 : 0 ≤ e₂ := by
    have : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
    positivity
  have hsq : -((y : ℂ) * I) ^ 2 = ((y ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; simp [Complex.I_sq]
  have hP0_le : ∀ t : ℝ, poissonKernel 0 y t ≤ 1 / (π * y) := by
    intro t
    unfold poissonKernel
    have hden : π * y ^ 2 ≤ π * ((t - 0) ^ 2 + y ^ 2) := by
      have := Real.pi_pos; nlinarith [sq_nonneg (t - 0)]
    calc y / (π * ((t - 0) ^ 2 + y ^ 2)) ≤ y / (π * y ^ 2) :=
          div_le_div_of_nonneg_left hy.le (by positivity) hden
      _ = 1 / (π * y) := by field_simp [Real.pi_pos.ne', hy.ne']
  -- Term-by-term bound using `hardy_finite_row` + `spinPenalty_ge_posReal`
  have hterm : ∀ j ∈ Finset.range (s.J (φ m)),
      (s.ω (φ m) j * spinTaper δ (airyLambda a j)) *
        (‖(y : ℂ) * I‖ * ‖airyFTilde a Φ N μ j 0 (-((y : ℂ) * I) ^ 2)‖ *
          ‖Complex.exp ((4 / 3 : ℂ) * I * ((y : ℂ) * I) ^ 3)‖) ≤
      Real.exp (-spinPenaltyConst * δ ^ 2 * y) * Θ *
        (1 / (π * y) * airyBandMass a Φ N μ j 0 + e₂) := by
    intro j hj
    have hjle : j ≤ 2 * airyJMax s.C1 a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    by_cases hlam : airyLambda a j ≤ δ
    · rw [spinTaper_eq_zero_of_le hδ hlam, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hΘ0)
        (add_nonneg (mul_nonneg (by positivity) (airyBandMass_nonneg _ _ _ _ _ _)) he₂0)
    · push Not at hlam
      obtain ⟨hintP, hbd⟩ := hRow ha₀m hN6 hN1 hμ1 hNμ hΦ 0 (by simp) j hjle
      simp only [Complex.ofReal_zero, zero_add] at hbd
      rw [hsq] at hbd
      have hjJ : j ≤ airyJ2 s.C1 1 a := hjle.trans (airyJMax_two_mul_le_airyJ2 s.C1 1 a)
      have hΔle : (j : ℝ) / (2 * a) ≤ min (xiStar ^ 2 / 2) (1 / (4 * Cη)) :=
        (hJ2 ha₂m hjJ).trans hΔm
      have hΔξ : (j : ℝ) / (2 * a) ≤ xiStar ^ 2 / 2 := hΔle.trans (min_le_left _ _)
      have hReta : ∀ u ∈ ball (0 : ℂ) (y ^ 2 + 1), ‖airyChartEta a ((j : ℝ) / (2 * a)) u‖ ≤ 1 / 2 := by
        intro u hu
        have hu' : ‖u‖ ≤ y ^ 2 + 1 := (mem_ball_zero_iff.1 hu).le
        have huρ : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ min airyChartRho0 (1 / (4 * Cη)) :=
          (mul_le_mul_of_nonneg_left hu' (by positivity)).trans hρm
        have h1 := hEta ha0 (by positivity) hΔξ (huρ.trans (min_le_left _ _))
        have h2 : (j : ℝ) / (2 * a) ≤ 1 / (4 * Cη) := hΔle.trans (min_le_right _ _)
        have h3 : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 1 / (4 * Cη) := huρ.trans (min_le_right _ _)
        calc ‖airyChartEta a ((j : ℝ) / (2 * a)) u‖
            ≤ Cη * ((j : ℝ) / (2 * a) + a ^ (-(2 / 3 : ℝ)) * ‖u‖) := h1
          _ ≤ Cη * (1 / (4 * Cη) + 1 / (4 * Cη)) := mul_le_mul_of_nonneg_left (by linarith) hCη.le
          _ = 1 / 2 := by field_simp [hCη.ne']; ring
      have hpen := spinPenalty_ge_posReal ha0 hΔξ hy (hρm.trans (min_le_left _ _)) hReta
      have hδ2 : spinPenaltyConst * δ ^ 2 * y ≤ spinPenaltyConst * (airyLambda a j) ^ 2 * y :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hlam.le) spinPenaltyConst_pos.le) hy.le
      have hexp_le : Real.exp (-40 * a * ((j : ℝ) / (2 * a)) ^ 2 *
            (airyZeta a ((j : ℝ) / (2 * a)) ((y ^ 2 : ℝ) : ℂ)).re) ≤
          Real.exp (-spinPenaltyConst * δ ^ 2 * y) := by
        apply Real.exp_le_exp.2; linarith
      have hintQ : IntegrableOn (fun t : ℝ => |t| * ‖airyFHatSlit a Φ N μ j 0 t‖) (Ioo (-L) L) :=
        integrableOn_of_poisson (x := 0) (y := y) hy (by simpa [mul_assoc] using hintP)
      have hInt_le : ∫ t in Ioo (-L) L, poissonKernel 0 y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖ ≤
          1 / (π * y) * airyBandMass a Φ N μ j 0 := by
        rw [← airyBandMass_eq_slit_integral ha0, ← integral_const_mul]
        refine setIntegral_mono_on hintP (hintQ.const_mul _) measurableSet_Ioo fun t _ => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hP0_le t) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      have hw1 : s.ω (φ m) j * spinTaper δ (airyLambda a j) ≤ 1 :=
        (mul_le_of_le_one_right (s.ω_nonneg _ _) (spinTaper_le_one _ _)).trans (s.ω_le_one _ _)
      have hI0 : 0 ≤ (∫ t in Ioo (-L) L, poissonKernel 0 y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖) + e₂ := by
        refine add_nonneg (setIntegral_nonneg measurableSet_Ioo fun t _ => ?_) he₂0
        have := poissonKernel_nonneg hy.le (x := 0) t; positivity
      rw [hsq]
      refine (mul_le_of_le_one_left (by positivity) hw1).trans (hbd.trans ?_)
      have hstep : Real.exp (-40 * a * ((j : ℝ) / (2 * a)) ^ 2 *
            (airyZeta a ((j : ℝ) / (2 * a)) ((y ^ 2 : ℝ) : ℂ)).re) * Θ *
            ((∫ t in Ioo (-L) L, poissonKernel 0 y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖) + e₂) ≤
          Real.exp (-spinPenaltyConst * δ ^ 2 * y) * Θ *
            (1 / (π * y) * airyBandMass a Φ N μ j 0 + e₂) := by
        have h1 : Real.exp (-40 * a * ((j : ℝ) / (2 * a)) ^ 2 *
              (airyZeta a ((j : ℝ) / (2 * a)) ((y ^ 2 : ℝ) : ℂ)).re) * Θ ≤
            Real.exp (-spinPenaltyConst * δ ^ 2 * y) * Θ :=
          mul_le_mul_of_nonneg_right hexp_le hΘ0
        exact mul_le_mul h1 (add_le_add hInt_le le_rfl) hI0 (mul_nonneg (Real.exp_pos _).le hΘ0)
      exact hstep
  -- Sum over `j < s.J (φ m)`
  have hsum_norm : ‖airyQG (rowSum (s.J (φ m))
      (fun j => s.ω (φ m) j * spinTaper δ (airyLambda a j)) (s.F (φ m))) ((y : ℂ) * I)‖ ≤
      Real.exp (-spinPenaltyConst * δ ^ 2 * y) * Θ *
        (1 / (π * y) * (∑ j ∈ Finset.range (s.J (φ m)), airyBandMass a Φ N μ j 0) +
          ((s.J (φ m) : ℝ)) * e₂) := by
    have htri : ‖airyQG (rowSum (s.J (φ m))
        (fun j => s.ω (φ m) j * spinTaper δ (airyLambda a j)) (s.F (φ m))) ((y : ℂ) * I)‖ ≤
        ∑ j ∈ Finset.range (s.J (φ m)), (s.ω (φ m) j * spinTaper δ (airyLambda a j)) *
          (‖(y : ℂ) * I‖ * ‖airyFTilde a Φ N μ j 0 (-((y : ℂ) * I) ^ 2)‖ *
            ‖Complex.exp ((4 / 3 : ℂ) * I * ((y : ℂ) * I) ^ 3)‖) := by
      unfold airyQG rowSum L8Seq.F
      rw [norm_mul, norm_mul]
      calc ‖(y : ℂ) * I‖ * ‖∑ j ∈ Finset.range (s.J (φ m)),
              (((s.ω (φ m) j * spinTaper δ (airyLambda a j) : ℝ) : ℂ) *
                airyFTilde a Φ N μ j 0 (-((y : ℂ) * I) ^ 2))‖ *
            ‖Complex.exp ((4 / 3 : ℂ) * I * ((y : ℂ) * I) ^ 3)‖
          ≤ ‖(y : ℂ) * I‖ * (∑ j ∈ Finset.range (s.J (φ m)),
              (s.ω (φ m) j * spinTaper δ (airyLambda a j)) *
                ‖airyFTilde a Φ N μ j 0 (-((y : ℂ) * I) ^ 2)‖) *
            ‖Complex.exp ((4 / 3 : ℂ) * I * ((y : ℂ) * I) ^ 3)‖ := by
            gcongr
            refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
              (mul_nonneg (s.ω_nonneg _ _) (spinTaper_nonneg _ _))]
        _ = _ := by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    refine htri.trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  refine hsum_norm.trans ?_
  have hB : 1 / (π * y) * (∑ j ∈ Finset.range (s.J (φ m)), airyBandMass a Φ N μ j 0) ≤ Cb / (π * y) := by
    have h1 : ∑ j ∈ Finset.range (s.J (φ m)), airyBandMass a Φ N μ j 0 ≤ Cb :=
      hband.trans (by nlinarith [hCb])
    calc 1 / (π * y) * (∑ j ∈ Finset.range (s.J (φ m)), airyBandMass a Φ N μ j 0)
        ≤ 1 / (π * y) * Cb := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Cb / (π * y) := by ring
  have hE : ((s.J (φ m) : ℝ)) * e₂ ≤ C₂ * y / a := by
    have hL1 : 1 ≤ L := by rw [Real.one_le_sqrt]; exact Real.one_le_rpow (by linarith) (by norm_num)
    have hy1 : y / L ≤ y := div_le_self hy.le hL1
    have hm0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
    have hapow : a ^ (-(2 : ℝ)) = (a ^ 2)⁻¹ := by rw [Real.rpow_neg ha0.le, Real.rpow_two]
    have hJle : (s.J (φ m) : ℝ) ≤ a := hJn
    calc (s.J (φ m) : ℝ) * e₂ ≤ a * (C₂ * a ^ (-(2 : ℝ)) * 1 * y) := by
          dsimp only [e₂]
          calc (s.J (φ m) : ℝ) * (C₂ * a ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * (y / L))
              ≤ a * (C₂ * a ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * (y / L)) :=
                mul_le_mul_of_nonneg_right hJle (by positivity)
            _ ≤ a * (C₂ * a ^ (-(2 : ℝ)) * 1 * y) := by gcongr; exact hM
      _ = C₂ * y / a := by rw [hapow]; field_simp
  exact mul_le_mul_of_nonneg_left (add_le_add hB hE) (mul_nonneg (Real.exp_pos _).le hΘ0)

/-- **Vanishing of every high-spin taper limit (`spinnotes:L8a`, lines 1416–1446):**
for `δ > 0`, any locally uniform entire limit `f_θ` of the `spinTaper δ`-weighted sum is `0`. -/
theorem l8a_taper_limit_eq_zero (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    {u₁ : ℕ → ℝ} {s : L8Seq} (hC1 : 0 < s.C1)
    (hL : ∃ W, L8aLimit s.J s.H s.F s.ω u₁ W)
    (hu₁ : Tendsto u₁ atTop (𝓝 (airyZero 1))) (hfs : L8MovingFeasible u₁ s)
    {δ : ℝ} (hδ : 0 < δ) {φ : ℕ → ℕ} {fθ : ℂ → ℂ} (hφ : StrictMono φ) (hfθ : Differentiable ℂ fθ)
    (hlim : TendstoLocallyUniformlyOn
      (fun m => rowSum (s.J (φ m)) (fun j => s.ω (φ m) j * spinTaper δ (airyLambda (s.a (φ m)) j))
        (s.H (φ m))) fθ atTop univ) :
    ∀ z : ℂ, fθ z = 0 := by
  have hadm := hfs.admissible hC1
  obtain ⟨W, hLim⟩ := hL
  set ωθ : ℕ → ℕ → ℝ := fun n j => s.ω n j * spinTaper δ (airyLambda (s.a n) j)
  set ωc : ℕ → ℕ → ℝ := fun n j => s.ω n j * (1 - spinTaper δ (airyLambda (s.a n) j))
  -- Extract a further subsequence along which the full sum `𝓗` also converges to `f`
  obtain ⟨ψ, f, hψ, hf, hlimF₀⟩ := l8a_subweight_exists_limit E' hadm
    (fun n j => s.ω_nonneg n j) (fun _ _ => le_rfl) hφ
  set ξ : ℕ → ℕ := fun m => φ (ψ m)
  have hξ : StrictMono ξ := hφ.comp hψ
  have hlimF : TendstoLocallyUniformlyOn
      (fun m => rowSum (s.J (ξ m)) (s.ω (ξ m)) (s.H (ξ m))) f atTop univ := hlimF₀
  have hlimθ : TendstoLocallyUniformlyOn
      (fun m => rowSum (s.J (ξ m)) (ωθ (ξ m)) (s.H (ξ m))) fθ atTop univ :=
    fun u hu x hx => let ⟨t, ht, hev⟩ := hlim u hu x hx; ⟨t, ht, hψ.tendsto_atTop.eventually hev⟩
  have hlimC : TendstoLocallyUniformlyOn
      (fun m => rowSum (s.J (ξ m)) (ωc (ξ m)) (s.H (ξ m))) (f - fθ) atTop univ := by
    have hsub := hlimF.sub hlimθ
    refine hsub.congr fun m z _ => ?_
    change rowSum (s.J (ξ m)) (s.ω (ξ m)) (s.H (ξ m)) z -
        rowSum (s.J (ξ m)) (ωθ (ξ m)) (s.H (ξ m)) z =
      rowSum (s.J (ξ m)) (ωc (ξ m)) (s.H (ξ m)) z
    unfold rowSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [ωθ, ωc]; push_cast; ring
  -- Airy-class properties for `f_θ` and `f_{1-θ} = f - f_θ`
  obtain ⟨Wθ, hRθ⟩ := l8a_taper_rowFacts E E' hC1 hu₁ hfs (θ := spinTaper δ) (Lθ := 1 / δ)
    (by positivity) (fun x _ => ⟨spinTaper_nonneg δ x, spinTaper_le_one δ x⟩)
    (fun x y _ _ => spinTaper_lipschitz hδ x y)
  obtain ⟨Wc, hRc⟩ := l8a_taper_rowFacts E E' hC1 hu₁ hfs (θ := fun x => 1 - spinTaper δ x) (Lθ := 1 / δ)
    (by positivity)
    (fun x _ => ⟨sub_nonneg.2 (spinTaper_le_one δ x), by linarith [spinTaper_nonneg δ x]⟩)
    (fun x y _ _ => by
      have : (1 - spinTaper δ x) - (1 - spinTaper δ y) = -(spinTaper δ x - spinTaper δ y) := by ring
      rw [this, abs_neg]; exact spinTaper_lipschitz hδ x y)
  obtain ⟨Bθ, hBθ0, hBθ⟩ := hRθ.limit_hardy hξ hfθ hlimθ
  obtain ⟨Cθ, νθ, hCθ, hbθ, hrealθ⟩ := airy_lemHp_class hfθ (hRθ.limit_conj hξ hlimθ) hBθ0 hBθ
  have hintθ : Integrable (fun x : ℝ => fθ (x : ℂ)) := hRθ.limit_integrable hξ hfθ hlimθ
  have hposθ : ∀ x : ℝ, x ≤ airyZero 1 → 0 ≤ (fθ (x : ℂ)).re :=
    l8a_subweight_nonneg E hC1 hu₁ hfs (v := ωθ)
      (fun n j => mul_nonneg (s.ω_nonneg n j) (spinTaper_nonneg δ _))
      (fun n j => mul_le_of_le_one_right (s.ω_nonneg n j) (spinTaper_le_one δ _)) hξ hfθ hlimθ
  have hfc : Differentiable ℂ (f - fθ) := hf.sub hfθ
  obtain ⟨Bc, hBc0, hBc⟩ := hRc.limit_hardy hξ hfc hlimC
  obtain ⟨Cc, νc, hCc, hbc, hrealc⟩ := airy_lemHp_class hfc (hRc.limit_conj hξ hlimC) hBc0 hBc
  have hintc : Integrable (fun x : ℝ => (f - fθ) (x : ℂ)) := hRc.limit_integrable hξ hfc hlimC
  have hposc : ∀ x : ℝ, x ≤ airyZero 1 → 0 ≤ ((f - fθ) (x : ℂ)).re :=
    l8a_subweight_nonneg E hC1 hu₁ hfs (v := ωc)
      (fun n j => mul_nonneg (s.ω_nonneg n j) (sub_nonneg.2 (spinTaper_le_one δ _)))
      (fun n j => mul_le_of_le_one_right (s.ω_nonneg n j) (by linarith [spinTaper_nonneg δ (airyLambda (s.a n) j)]))
      hξ hfc hlimC
  -- Both integrals are `≥ 0` and sum to `∫ Re f = 0`, hence `∫ Re f_θ = 0`
  have hIθ_nn : 0 ≤ ∫ x : ℝ, (fθ (x : ℂ)).re :=
    airyClass_integral_nonneg hfθ hintθ hCθ hbθ hrealθ hposθ
  have hIc_nn : 0 ≤ ∫ x : ℝ, ((f - fθ) (x : ℂ)).re :=
    airyClass_integral_nonneg hfc hintc hCc hbc hrealc hposc
  have hIf0 : ∫ x : ℝ, (f (x : ℂ)).re = 0 := hLim.limit_integral_eq_zero hξ hf hlimF
  have hIf_int : Integrable (fun x : ℝ => (f (x : ℂ)).re) := (hLim.limit_integrable hξ hf hlimF).re
  have hIθ_int : Integrable (fun x : ℝ => (fθ (x : ℂ)).re) := hintθ.re
  have hIsub : ∫ x : ℝ, ((f - fθ) (x : ℂ)).re =
      (∫ x : ℝ, (f (x : ℂ)).re) - ∫ x : ℝ, (fθ (x : ℂ)).re := by
    have : (fun x : ℝ => ((f - fθ) (x : ℂ)).re) = fun x : ℝ => (f (x : ℂ)).re - (fθ (x : ℂ)).re := by
      ext x; simp
    rw [this, integral_sub hIf_int hIθ_int]
  have hIθ_le0 : ∫ x : ℝ, (fθ (x : ℂ)).re ≤ 0 := by linarith
  -- If `f_θ ≢ 0`, `airy_sign_equality_iff` contradicts `l8a_taper_decay`
  by_contra hne
  push Not at hne
  obtain ⟨c, hc, hfe⟩ := (airy_sign_equality_iff (f := fθ)).1
    ⟨hfθ, hintθ, ⟨Cθ, νθ, hCθ, hbθ⟩, hrealθ, hposθ, hIθ_le0, hne⟩
  have hfe' : fθ = (-c) • airyExtremal := funext fun u => by
    simpa [Pi.smul_apply, Complex.real_smul] using hfe u
  obtain ⟨C₀, hC₀, hdec⟩ := l8a_taper_decay E E' hC1 hu₁ hfs hδ hφ hlim
  rw [hfe'] at hdec
  exact airyExtremal_not_exp_decay (c := -c) (by linarith) hC₀
    (mul_pos spinPenaltyConst_pos (sq_pos_of_pos hδ)) (by simpa [mul_assoc] using hdec)

/-- **Full-sequence locally uniform vanishing of the high-spin taper sum (`spinnotes:L8a`):**
for `δ > 0`, `rowSum (s.J n) (ω_θ n) (s.H n) → 0` uniformly on every `ball 0 R`. -/
theorem l8a_taper_tendsto_zero (E : SpinZAuxEnclosure) (E' : SpinZEnclosures)
    {u₁ : ℕ → ℝ} {s : L8Seq} (hC1 : 0 < s.C1)
    (hL : ∃ W, L8aLimit s.J s.H s.F s.ω u₁ W)
    (hu₁ : Tendsto u₁ atTop (𝓝 (airyZero 1))) (hfs : L8MovingFeasible u₁ s)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) R,
      ‖rowSum (s.J n) (fun j => s.ω n j * spinTaper δ (airyLambda (s.a n) j)) (s.H n) z‖ ≤ ε := by
  have hadm := hfs.admissible hC1
  intro R _ ε hε
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ∃ z ∈ ball (0 : ℂ) R,
      ε < ‖rowSum (s.J n) (fun j => s.ω n j * spinTaper δ (airyLambda (s.a n) j)) (s.H n) z‖ := by
    rw [Filter.Frequently]
    intro hev; apply hnot
    filter_upwards [hev] with n hn z hz
    by_contra hlt; push Not at hlt; exact hn ⟨z, hz, hlt⟩
  obtain ⟨ψ, hψ, hbad⟩ := Filter.extraction_of_frequently_atTop hfreq
  set ωθ : ℕ → ℕ → ℝ := fun n j => s.ω n j * spinTaper δ (airyLambda (s.a n) j)
  obtain ⟨φ, fθ, hφ, hfθ, hlim⟩ := l8a_subweight_exists_limit E' hadm (v := ωθ)
    (fun n j => mul_nonneg (s.ω_nonneg n j) (spinTaper_nonneg δ _))
    (fun n j => mul_le_of_le_one_right (s.ω_nonneg n j) (spinTaper_le_one δ _)) hψ
  set ξ : ℕ → ℕ := fun m => ψ (φ m)
  have hξ : StrictMono ξ := hψ.comp hφ
  have hlim' : TendstoLocallyUniformlyOn
      (fun m => rowSum (s.J (ξ m)) (fun j => s.ω (ξ m) j * spinTaper δ (airyLambda (s.a (ξ m)) j))
        (s.H (ξ m))) fθ atTop univ := hlim
  have hfθ0 : ∀ z : ℂ, fθ z = 0 :=
    l8a_taper_limit_eq_zero E E' hC1 hL hu₁ hfs hδ hξ hfθ hlim'
  have hunif : TendstoUniformlyOn
      (fun m => rowSum (s.J (ξ m)) (fun j => s.ω (ξ m) j * spinTaper δ (airyLambda (s.a (ξ m)) j))
        (s.H (ξ m))) fθ atTop (closedBall 0 R) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hlim'
      (closedBall 0 R) (Set.subset_univ _) (isCompact_closedBall 0 R)
  obtain ⟨m, hm⟩ := (Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2) (half_pos hε)).exists
  obtain ⟨z, hz, hlt⟩ := hbad (φ m)
  have hle := hm z (mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz).le)
  rw [dist_eq_norm, hfθ0 z, zero_sub, norm_neg] at hle
  linarith

/-- **Headline (`spinnotes:L8a`, Part (a), lines 1416–1448):** from `SpinZAuxEnclosure` and
`SpinZEnclosures`, there is `C₁ > 0` such that for every moving-cutoff feasible sequence
`L8MovingFeasible u₁ s` with `u₁ n → a₁` and `C₁ ≤ s.C1`, every `δ > 0`, and every `R ≥ 0`,
the weighted absolute row mass with `λ_j ≥ 2δ` tends to `0` on `[-R, R]`. -/
theorem spinZ_L8a_local_spin_vanish (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (u₁ : ℕ → ℝ) (s : L8Seq), C₁ ≤ s.C1 →
      Tendsto u₁ atTop (𝓝 (airyZero 1)) → L8MovingFeasible u₁ s →
      ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, 0 ≤ R →
        Tendsto (fun n => ∑ j ∈ (Finset.range (s.J n)).filter (fun j => 2 * δ ≤ airyLambda (s.a n) j),
            s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, hlim⟩ := l8aLimit_of_enclosures E E'
  refine ⟨C₁, hC₁, fun u₁ s hC1le hu₁ hfs δ hδ R hR => ?_⟩
  have hsC1 : 0 < s.C1 := lt_of_lt_of_le hC₁ hC1le
  have hadm := hfs.admissible hsC1
  obtain ⟨W, hL⟩ := hlim u₁ s hC1le hu₁ hfs
  set v : ℕ → ℕ → ℝ := fun n j => s.ω n j * spinTaper δ (airyLambda (s.a n) j)
  have hv0 : ∀ n j, 0 ≤ v n j := fun n j => mul_nonneg (s.ω_nonneg n j) (spinTaper_nonneg δ _)
  have hvω : ∀ n j, v n j ≤ s.ω n j := fun n j => mul_le_of_le_one_right (s.ω_nonneg n j) (spinTaper_le_one δ _)
  have hv1 : ∀ n j, v n j ≤ 1 := fun n j => (hvω n j).trans (s.ω_le_one n j)
  -- Fixed feasible interval `[-(|a₁|+2), a₁ - 1]` for `noCancel_integral`
  set u₀ : ℝ := airyZero 1 - 1
  set R' : ℝ := |u₀| + 1
  have hcd : -R' < u₀ := by have := neg_abs_le u₀; linarith
  have hneg_v : Tendsto (fun n => ∑ j ∈ Finset.range (s.J n),
      v n j * ∫ x in (-R')..u₀, max (-(s.H n j (x : ℂ)).re) 0) atTop (𝓝 0) := by
    have hneg_ω := (hL.toL8Limit (sub_one_lt (airyZero 1))).neg R' hcd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hneg_ω
      (Eventually.of_forall fun n => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hv0 n j) (intervalIntegral.integral_nonneg hcd.le fun _ _ => le_max_right _ _))
      (Eventually.of_forall fun n => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hvω n j)
          (intervalIntegral.integral_nonneg hcd.le fun _ _ => le_max_right _ _))
  have hNC := noCancel_integral (J := s.J) (H := s.H) (v := v) hv0 hv1
    (fun r _ => L8Seq.hol hadm r) (fun r _ => L8Seq.conj_symm hadm r)
    (fun r _ => L8Seq.bdd E' hadm r)
    (l8a_taper_tendsto_zero E E' hsC1 ⟨W, hL⟩ hu₁ hfs hδ) hcd hneg_v hR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hNC
    (Eventually.of_forall fun n => Finset.sum_nonneg fun j _ =>
      mul_nonneg (s.ω_nonneg n j) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _))
    (Eventually.of_forall fun n => ?_)
  calc ∑ j ∈ (Finset.range (s.J n)).filter (fun j => 2 * δ ≤ airyLambda (s.a n) j),
        s.ω n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖
      = ∑ j ∈ (Finset.range (s.J n)).filter (fun j => 2 * δ ≤ airyLambda (s.a n) j),
          v n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hge : 2 * δ ≤ airyLambda (s.a n) j := (Finset.mem_filter.1 hj).2
        simp only [v, spinTaper_eq_one_of_ge hδ hge, mul_one]
    _ ≤ ∑ j ∈ Finset.range (s.J n), v n j * ∫ x in (-R)..R, ‖s.H n j (x : ℂ)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
          mul_nonneg (hv0 n j) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _)

/-! ### Dependency checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.airyExtremal_not_exp_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyExtremal_not_exp_decay

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l8a_taper_limit_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l8a_taper_limit_eq_zero

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L8a_local_spin_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L8a_local_spin_vanish

end FormalResearch.ModularBootstrap.Spin.SpinZ
