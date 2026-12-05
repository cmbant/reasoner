module

public import Mathlib
public import FormalResearch.ModularBootstrap.Constants
public import FormalResearch.ModularBootstrap.Spin.SpinZChartSqrt
public import FormalResearch.ModularBootstrap.Spin.SpinZTipJet
public import FormalResearch.ModularBootstrap.Spin.SpinZSmallSpin
public import FormalResearch.ModularBootstrap.Spin.SpinZUOrig

/-!
# SPIN-Z Part L (L9, chart & scaling): Airy-scale coordinate and local chart for Lemma L.7

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.7 (`spinnotes:L7`),
coordinate `eq:L31`, constants `s_a`, `ε`, `λ_j`, `c_g`, and the local Airy-chart expansion
`ζ_j(b_j(ũ))² = (π√2 / (β n^{2/3})) ũ (1 + O(Δ_j + a^{-2/3} |ũ|))` used by both L.7(1) (`eq:L34`)
and L.7(2) (`eq:L37`), as well as downstream `eq:L41` and L.7(5).

Main exports:
* `airyScale` (`s_a = cStar * (12 a)^{1/3}`), `airyAlpha` (`π√2 / (β (12 a)^{2/3})`),
  `airyEps` (`ε = c_g π√2 / (2 β 12^{2/3}) a^{-2/3}`), `airyLambda` (`λ_j = j ε`),
  `airyB` (`b_j(ũ)`), `airyZeta` (`ζ_j(b_j(ũ))`), `airyLn`, `airyJMax`, `airyKn`, `airyM1`, `airyJ2`.
* `airyScale_div_four_a`: `s_a / (4a) = 2 ξ_* / (β (12 a)^{2/3})`.
* `airy_cubic_coeff_eq`: exact identity `a * (-32 / (3π)) * (airyAlpha a)^(3/2) = -4/3`,
  matching `Constants.betaTip` via `four_thirds_betaTip_rpow`.
* `airy_linear_coeff_eq`: `a * (j / (2a)) * c_g * airyAlpha a = airyLambda a j`.
* `cg_lt_one` (`c_g ∈ (0, 1)`) and `six_mul_q0_le` (`6 q_0 ≤ 3/2`).
* `airyZeta_sq_expansion`: uniform chart expansion `chartSq b_t (b_t - b_j(ũ)) = α_a ũ (1 + η)`
  with `‖η‖ ≤ C (Δ + a^{-2/3} ‖ũ‖)` on the full complex disc `a^{-2/3} ‖ũ‖ ≤ ρ₀`.
* `airyZeta_eq_sqrt_factor` and `airyZeta_cube_sub_le`: branch identification on the slit disc
  and `|-(32 a / (3π)) Re(ζ_j³) - (-(4/3) Re((√ũ)³))| ≤ C ‖ũ‖^{3/2} (Δ + a^{-2/3} ‖ũ‖)`.
* `airyZeta_realBand_slitFace`: on the real band `-L_n ≤ ũ ≤ 0`, `b_j(ũ) ≥ b_t` is real and
  both slit faces `±i v` have `Re = 0`, `v ∈ [0, 1)`, and square `chartSq b_t (b_t - b_j(ũ))`.
-/

@[expose] public section

open Real Complex Filter Topology Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Airy-scale parameters and coordinates (`eq:L31`, `spinnotes:L7`) -/

/-- Airy energy scale `s_a = c_tip * n^{1/3}` with `n = 12 a` and `c_tip = cStar = 2 ξ_* / (3 β)`. -/
noncomputable def airyScale (a : ℝ) : ℝ := cStar * (12 * a) ^ (1 / 3 : ℝ)

/-- Dimensionless prefactor of `s_a / (4 a) = airyScaleConst * a^{-2/3}`. -/
noncomputable def airyScaleConst : ℝ := 2 * xiStar / (betaTip * (12 : ℝ) ^ (2 / 3 : ℝ))

/-- Quadratic chart scale `α_a = π √2 / (β (12 a)^{2/3})`: `ζ_j² ≈ α_a ũ`. -/
noncomputable def airyAlpha (a : ℝ) : ℝ := π * √2 / (betaTip * (12 * a) ^ (2 / 3 : ℝ))

/-- Dimensionless prefactor of `α_a = airyAlphaConst * a^{-2/3}`. -/
noncomputable def airyAlphaConst : ℝ := π * √2 / (betaTip * (12 : ℝ) ^ (2 / 3 : ℝ))

/-- Spin-step Airy parameter `ε = c_g (π √2 / (2 β 12^{2/3})) a^{-2/3}` (`spinnotes:L7`(2)). -/
noncomputable def airyEps (a : ℝ) : ℝ :=
  cg * (π * √2 / (2 * betaTip * (12 : ℝ) ^ (2 / 3 : ℝ))) * a ^ (-(2 / 3 : ℝ))

/-- Rescaled spin `λ_j = j ε` (`spinnotes:L7`(2)). -/
noncomputable def airyLambda (a : ℝ) (j : ℕ) : ℝ := (j : ℝ) * airyEps a

/-- Real-band length `L_n = a^{1/6}` (`spinnotes:L7`). -/
noncomputable def airyLn (a : ℝ) : ℝ := a ^ (1 / 6 : ℝ)

/-- Box spin cutoff `J_max = ⌈C_1 a^{2/3} (log a)^{1/3}⌉` (`spinnotes:L6`). -/
noncomputable def airyJMax (C1 a : ℝ) : ℕ :=
  Nat.ceil (C1 * a ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ))

/-- Inverse-shift cutoff `K_n = ⌈C_* log a⌉` (`spinnotes:L7`). -/
noncomputable def airyKn (Cstar a : ℝ) : ℕ := Nat.ceil (Cstar * Real.log a)

/-- Forward-tail cutoff `M_1 = ⌈L_n log a⌉` (`spinnotes:L7`). -/
noncomputable def airyM1 (a : ℝ) : ℕ := Nat.ceil (airyLn a * Real.log a)

/-- Extended spin cutoff `J_2 = 2 J_max + M_1 + 2 K_n` (`spinnotes:L7`). -/
noncomputable def airyJ2 (C1 Cstar a : ℝ) : ℕ :=
  2 * airyJMax C1 a + airyM1 a + 2 * airyKn Cstar a

/-- Local Airy spectral coordinate `b_j(ũ) = √(b_{t,j}² - (s_a / (4a)) ũ)` (`eq:L31`),
with the principal square root `csqrt`. -/
noncomputable def airyB (a Δ : ℝ) (u : ℂ) : ℂ :=
  csqrt ((btOf kappaStar Δ : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * u)

/-- Conformal coordinate `ζ_j(b_j(ũ))` at critical slope `κ = κ_*` (`spinnotes:L7`). -/
noncomputable def airyZeta (a Δ : ℝ) (u : ℂ) : ℂ :=
  zetaB (aOfBt (btOf kappaStar Δ)) (airyB a Δ u)

/-- Relative error factor `η(a, Δ, u)` in `chartSq b_t (b_t - b_j(u)) = α_a u (1 + η)`. -/
noncomputable def airyChartEta (a Δ : ℝ) (u : ℂ) : ℂ :=
  ((√2 * xiStar / π : ℝ) : ℂ) *
    (chartV (btOf kappaStar Δ) ((btOf kappaStar Δ : ℂ) - airyB a Δ u) /
      ((btOf kappaStar Δ : ℂ) + airyB a Δ u)) - 1

/-- Domain radius constant for `a^{-2/3} ‖u‖ ≤ airyChartRho0`. -/
noncomputable def airyChartRho0 : ℝ :=
  min (xiStar ^ 2 / (4 * airyScaleConst)) (xiStar / (16 * airyScaleConst))

/-! ### Exact algebraic identities for the Airy constants -/

lemma airyScaleConst_pos : 0 < airyScaleConst := by
  unfold airyScaleConst
  have := xiStar_pos
  have := betaTip_pos
  positivity

lemma airyAlphaConst_pos : 0 < airyAlphaConst := by
  unfold airyAlphaConst
  have := Real.pi_pos
  have := betaTip_pos
  positivity

lemma airyChartRho0_pos : 0 < airyChartRho0 := by
  unfold airyChartRho0
  have := xiStar_pos
  have := airyScaleConst_pos
  exact lt_min (by positivity) (by positivity)

lemma airyScale_pos {a : ℝ} (ha : 0 < a) : 0 < airyScale a := by
  unfold airyScale
  have := cStar_pos
  positivity

lemma airyAlpha_pos {a : ℝ} (ha : 0 < a) : 0 < airyAlpha a := by
  unfold airyAlpha
  have := Real.pi_pos
  have := betaTip_pos
  positivity

lemma airyEps_pos {a : ℝ} (ha : 0 < a) : 0 < airyEps a := by
  unfold airyEps
  have := cg_pos
  have := Real.pi_pos
  have := betaTip_pos
  positivity

lemma airyLambda_nonneg {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 ≤ airyLambda a j :=
  mul_nonneg (Nat.cast_nonneg j) (airyEps_pos ha).le

/-- Exact identity `s_a / (4a) = 2 ξ_* / (β (12 a)^{2/3})` (`spinnotes:L7`(1) proof). -/
lemma airyScale_div_four_a {a : ℝ} (ha : 0 < a) :
    airyScale a / (4 * a) = 2 * xiStar / (betaTip * (12 * a) ^ (2 / 3 : ℝ)) := by
  unfold airyScale cStar
  have h12a : 0 < 12 * a := by positivity
  have hpow : (12 * a) ^ (1 / 3 : ℝ) * (12 * a) ^ (2 / 3 : ℝ) = 12 * a := by
    rw [← Real.rpow_add h12a]; norm_num
  have hb : betaTip ≠ 0 := betaTip_pos.ne'
  have h12a23 : (12 * a) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h12a _).ne'
  have ha0 : a ≠ 0 := ha.ne'
  field_simp
  linear_combination xiStar * hpow

lemma airyScale_div_four_a_eq_const {a : ℝ} (ha : 0 < a) :
    airyScale a / (4 * a) = airyScaleConst * a ^ (-(2 / 3 : ℝ)) := by
  rw [airyScale_div_four_a ha]
  unfold airyScaleConst
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 12) ha.le, Real.rpow_neg ha.le]
  have hb : betaTip ≠ 0 := betaTip_pos.ne'
  have h12p : (12 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hap : a ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  field_simp

lemma airyAlpha_eq_const {a : ℝ} (ha : 0 < a) :
    airyAlpha a = airyAlphaConst * a ^ (-(2 / 3 : ℝ)) := by
  unfold airyAlpha airyAlphaConst
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 12) ha.le, Real.rpow_neg ha.le]
  have hb : betaTip ≠ 0 := betaTip_pos.ne'
  have h12p : (12 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hap : a ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  field_simp

lemma airyScale_div_four_a_eq_alpha {a : ℝ} (ha : 0 < a) :
    airyScale a / (4 * a) = airyAlpha a * (√2 * xiStar / π) := by
  rw [airyScale_div_four_a ha]
  unfold airyAlpha
  have hb : betaTip ≠ 0 := betaTip_pos.ne'
  have h12a : (12 * a) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  linear_combination -xiStar * hs2

/-- Exact relation `ε = c_g α_a / 2`. -/
lemma airyEps_eq {a : ℝ} (ha : 0 < a) : airyEps a = cg * airyAlpha a / 2 := by
  unfold airyEps airyAlpha
  have h12 : (0 : ℝ) ≤ 12 := by norm_num
  rw [Real.mul_rpow h12 ha.le, Real.rpow_neg ha.le]
  have hb : betaTip ≠ 0 := betaTip_pos.ne'
  have h12p : (12 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hap : a ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  field_simp

/-- Exact relation `a * (j / (2a)) * c_g * α_a = λ_j`. -/
lemma airy_linear_coeff_eq {a : ℝ} (ha : 0 < a) (j : ℕ) :
    a * ((j : ℝ) / (2 * a)) * cg * airyAlpha a = airyLambda a j := by
  unfold airyLambda
  rw [airyEps_eq ha]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp

/-- Express `Δ_j = j / (2a)` in terms of `λ_j`:
`j / (2a) = (1 / (cg * airyAlphaConst)) * a^{-1/3} * λ_j`. -/
lemma airyDelta_eq_lambda {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (j : ℝ) / (2 * a) = (cg * airyAlphaConst)⁻¹ * a ^ (-(1 / 3 : ℝ)) * airyLambda a j := by
  unfold airyLambda
  rw [airyEps_eq ha, airyAlpha_eq_const ha]
  have hcg : cg ≠ 0 := cg_pos.ne'
  have hα : airyAlphaConst ≠ 0 := airyAlphaConst_pos.ne'
  have ha0 : a ≠ 0 := ha.ne'
  have hpow : a ^ (-(1 / 3 : ℝ)) * a ^ (-(2 / 3 : ℝ)) = a⁻¹ := by
    rw [← Real.rpow_add ha]; norm_num; exact Real.rpow_neg_one a
  calc (j : ℝ) / (2 * a) = (j : ℝ) * a⁻¹ / 2 := by field_simp
    _ = (j : ℝ) * (a ^ (-(1 / 3 : ℝ)) * a ^ (-(2 / 3 : ℝ))) / 2 := by rw [hpow]
    _ = (cg * airyAlphaConst)⁻¹ * a ^ (-(1 / 3 : ℝ)) *
          ((j : ℝ) * (cg * (airyAlphaConst * a ^ (-(2 / 3 : ℝ))) / 2)) := by
          field_simp

/-- Exact cubic Airy coefficient:
`a * (-32 / (3π)) * (π √2 / (β (12 a)^{2/3}))^{3/2} = -4/3` (`spinnotes:L7`(1) proof, matching
`Constants.betaTip` via `four_thirds_betaTip_rpow`). -/
theorem airy_cubic_coeff_eq {a : ℝ} (ha : 0 < a) :
    a * (-32 / (3 * π)) * airyAlpha a ^ (3 / 2 : ℝ) = -(4 / 3 : ℝ) := by
  unfold airyAlpha
  have h12a : 0 < 12 * a := by positivity
  have hpi : 0 < π := Real.pi_pos
  have hb : 0 < betaTip := betaTip_pos
  have hs2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hden_pos : 0 < betaTip * (12 * a) ^ (2 / 3 : ℝ) := by positivity
  rw [Real.div_rpow (by positivity) hden_pos.le,
    Real.mul_rpow hpi.le hs2.le,
    Real.mul_rpow hb.le (Real.rpow_nonneg h12a.le _),
    ← Real.rpow_mul h12a.le]
  norm_num only
  rw [Real.rpow_one]
  have hpi32 : π ^ (3 / 2 : ℝ) = π * √π := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpi, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hs2_32 : (√2) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]; norm_num
  have hbeta32 : betaTip ^ (3 / 2 : ℝ) = (3 / 4 : ℝ) * KTip := by
    linarith [four_thirds_betaTip_rpow]
  rw [hpi32, hs2_32, hbeta32]
  unfold KTip kTip
  have hspi : √π ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
  have h234 : (2 : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hpi0 : π ≠ 0 := hpi.ne'
  have ha0 : a ≠ 0 := ha.ne'
  have hsq : √π * √π = π := Real.mul_self_sqrt hpi.le
  field_simp
  nlinarith [hsq]

/-- `c_g < 1` (together with `cg_pos`, `c_g ∈ (0, 1)`, `spinnotes:L7`(2)). -/
theorem cg_lt_one : cg < 1 := by
  unfold cg xiStar
  have hpi : 0 < π := Real.pi_pos
  rw [mul_div_cancel₀ _ hpi.ne']
  have hs2 : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hars : (3 / 4 : ℝ) < Real.arsinh 1 := by
    change (3 / 4 : ℝ) < Real.log (1 + √(1 + 1 ^ 2))
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have hexp1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have hexp3 : Real.exp (3 / 4 : ℝ) ^ 4 < 21 := by
      rw [← Real.exp_nat_mul]
      norm_num
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have : Real.exp 1 ^ 3 < (272 / 100 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hexp1 (Real.exp_pos _).le (by norm_num)
      linarith [show (272 / 100 : ℝ) ^ 3 < 21 by norm_num]
    have h1s2 : (21 : ℝ) < (1 + √(1 + 1 ^ 2)) ^ 4 := by
      have hsq : √(1 + 1 ^ 2 : ℝ) ^ 2 = 2 := by norm_num
      have h1 : (1 : ℝ) < √(1 + 1 ^ 2) := by
        rw [Real.lt_sqrt zero_le_one]; norm_num
      have hexp4 : (1 + √(1 + 1 ^ 2 : ℝ)) ^ 4 =
          17 + 12 * √(1 + 1 ^ 2) := by
        calc (1 + √(1 + 1 ^ 2 : ℝ)) ^ 4
            = ((1 + √(1 + 1 ^ 2 : ℝ)) ^ 2) ^ 2 := by ring
          _ = (3 + 2 * √(1 + 1 ^ 2 : ℝ)) ^ 2 := by
                congr 1; nlinarith [hsq]
          _ = 17 + 12 * √(1 + 1 ^ 2 : ℝ) := by nlinarith [hsq]
      rw [hexp4]
      linarith
    have h4 : Real.exp (3 / 4 : ℝ) ^ 4 < (1 + √(1 + 1 ^ 2)) ^ 4 := lt_trans hexp3 h1s2
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity) h4
  have hars_pos : 0 < Real.arsinh 1 := by linarith
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hars_pos]
  linarith

/-- `6 * q_0 ≤ 3 / 2` (so `‖q̃‖ ≤ 6` implies `‖q_0 q̃‖ ≤ 3 / 2` for `p4_tip_jet`). -/
theorem six_mul_q0_le : 6 * q0 ≤ 3 / 2 := by
  unfold q0
  have hx : xiStar < 3 / 10 := xiStar_lt_three_tenths
  have hpi : 3 < π := Real.pi_gt_three
  have hratio : (10 : ℝ) < π / xiStar := by
    rw [lt_div_iff₀ xiStar_pos]; linarith
  have hexp : (4 : ℝ) ≤ Real.exp (π / xiStar) := by
    have h1 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
    have h2 : Real.exp 10 ≤ Real.exp (π / xiStar) := Real.exp_le_exp.2 hratio.le
    linarith
  rw [Real.exp_neg]
  have hinv : (Real.exp (π / xiStar))⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  linarith

/-! ### Elementary parameter bounds at `κ = κ_*` -/

lemma btOf_kappaStar_sq {Δ : ℝ} (hΔ : Δ ≤ 2 * xiStar ^ 2) :
    btOf kappaStar Δ ^ 2 = xiStar ^ 2 - Δ / 2 := by
  unfold btOf kappaStar
  have hnn : 0 ≤ (4 * xiStar ^ 2 - 2 * Δ) / 4 := by linarith
  rw [max_eq_right (by linarith), Real.sq_sqrt hnn]
  ring

lemma btOf_kappaStar_ge {Δ : ℝ} (hΔ : Δ ≤ xiStar ^ 2 / 2) :
    xiStar / 2 ≤ btOf kappaStar Δ := by
  have hsq := btOf_kappaStar_sq (by nlinarith [sq_nonneg xiStar] : Δ ≤ 2 * xiStar ^ 2)
  have h1 : (xiStar / 2) ^ 2 ≤ btOf kappaStar Δ ^ 2 := by nlinarith
  exact le_of_sq_le_sq h1 (Real.sqrt_nonneg _)

lemma btOf_kappaStar_le {Δ : ℝ} (hΔ0 : 0 ≤ Δ) : btOf kappaStar Δ ≤ xiStar := by
  unfold btOf kappaStar
  rw [Real.sqrt_le_iff]
  refine ⟨xiStar_pos.le, ?_⟩
  rw [div_le_iff₀ (by norm_num)]
  exact max_le (by nlinarith [sq_nonneg xiStar]) (by linarith)

lemma xiStar_sub_btOf_kappaStar_le {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2) :
    xiStar - btOf kappaStar Δ ≤ Δ / (3 * xiStar) := by
  have hsq := btOf_kappaStar_sq (by nlinarith [sq_nonneg xiStar] : Δ ≤ 2 * xiStar ^ 2)
  have hge := btOf_kappaStar_ge hΔ
  have hdiff : (xiStar - btOf kappaStar Δ) * (xiStar + btOf kappaStar Δ) = Δ / 2 := by
    nlinarith [hsq]
  have hsum : 3 / 2 * xiStar ≤ xiStar + btOf kappaStar Δ := by linarith
  rw [le_div_iff₀ (by have := xiStar_pos; positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 (btOf_kappaStar_le hΔ0))]

/-- `0 ≤ 1 - aOfBt (btOf kappaStar Δ) ≤ 32 * Δ` for `0 ≤ Δ ≤ xiStar² / 2`. -/
lemma aOfBt_btOf_kappaStar_sub_one_le {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2) :
    0 ≤ 1 - aOfBt (btOf kappaStar Δ) ∧ |aOfBt (btOf kappaStar Δ) - 1| ≤ 32 * Δ := by
  have hle : btOf kappaStar Δ ≤ xiStar := btOf_kappaStar_le hΔ0
  have hge : xiStar / 2 ≤ btOf kappaStar Δ := btOf_kappaStar_ge hΔ
  have hbt0 : 0 < btOf kappaStar Δ := by linarith [xiStar_pos]
  have hs0 : 0 ≤ Real.sinh (π * btOf kappaStar Δ) := Real.sinh_nonneg_iff.2 (by positivity)
  have hs1 : Real.sinh (π * btOf kappaStar Δ) ≤ 1 := by
    rw [← sinh_pi_mul_xiStar]
    exact Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hle Real.pi_pos.le)
  have hA1 : aOfBt (btOf kappaStar Δ) ≤ 1 := by unfold aOfBt; nlinarith
  refine ⟨by linarith, ?_⟩
  rw [abs_of_nonpos (by linarith)]
  have hsinh_lip : Real.sinh (π * xiStar) - Real.sinh (π * btOf kappaStar Δ) ≤
      Real.cosh (π * xiStar) * (π * (xiStar - btOf kappaStar Δ)) := by
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.sinh)
      (s := Icc (π * btOf kappaStar Δ) (π * xiStar))
      (C := Real.cosh (π * xiStar))
      (fun x _ => Real.differentiableAt_sinh)
      (fun x hx => by
        rw [Real.deriv_sinh, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos x),
          Real.cosh_le_cosh, abs_of_nonneg (by nlinarith [hx.1, hbt0, Real.pi_pos]),
          abs_of_pos (mul_pos Real.pi_pos xiStar_pos)]
        exact hx.2)
      (convex_Icc _ _)
      ⟨le_rfl, mul_le_mul_of_nonneg_left hle Real.pi_pos.le⟩
      ⟨mul_le_mul_of_nonneg_left hle Real.pi_pos.le, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by rw [sinh_pi_mul_xiStar]; linarith),
      abs_of_nonneg (by nlinarith [Real.pi_pos])] at hm
    nlinarith
  have hcosh : Real.cosh (π * xiStar) = √2 := by
    have hsq : Real.cosh (π * xiStar) ^ 2 = 2 := by
      rw [Real.cosh_sq, sinh_pi_mul_xiStar]; norm_num
    rw [← Real.sqrt_sq (Real.cosh_pos _).le, hsq]
  have h1 : 1 - aOfBt (btOf kappaStar Δ) ≤ 2 * (1 - Real.sinh (π * btOf kappaStar Δ)) := by
    unfold aOfBt; nlinarith
  have h2 : 1 - Real.sinh (π * btOf kappaStar Δ) ≤ √2 * (π * (Δ / (3 * xiStar))) := by
    rw [← sinh_pi_mul_xiStar, ← hcosh]
    have hd := xiStar_sub_btOf_kappaStar_le hΔ0 hΔ
    have hpos : 0 ≤ Real.cosh (π * xiStar) * π := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hd hpos]
  have hpi4 : π < 4 := Real.pi_lt_four
  have hs2 : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hx8 : 1 / 8 < xiStar := one_eighth_lt_xiStar
  have hcoef : 2 * √2 * π / (3 * xiStar) ≤ 32 := by
    rw [div_le_iff₀ (by have := xiStar_pos; positivity)]
    have h3 : 2 * √2 * π ≤ 12 := by nlinarith [Real.pi_pos]
    linarith
  have h4 : 2 * (√2 * (π * (Δ / (3 * xiStar)))) = (2 * √2 * π / (3 * xiStar)) * Δ := by ring
  nlinarith [mul_le_mul_of_nonneg_right hcoef hΔ0]

/-! ### Local Airy-chart geometry and expansion (`eq:L31` → `ζ_j² = α_a ũ (1 + η)`) -/

private lemma re_csqrt_ge_sqrt {z : ℂ} {m : ℝ} (hz : m ≤ z.re) :
    √m ≤ (csqrt z).re := by
  have h := two_mul_re_sq (csqrt z)
  rw [csqrt_sq, ← norm_pow, csqrt_sq] at h
  have h1 : z.re ≤ ‖z‖ := Complex.re_le_norm z
  exact Real.sqrt_le_iff.2 ⟨csqrt_re_nonneg _, by linarith⟩

/-- Basic bounds for `b = airyB a Δ u` and `s = b_t - b` on the disc `a^{-2/3} ‖u‖ ≤ airyChartRho0`. -/
lemma airyB_facts {a Δ : ℝ} (ha : 0 < a) (_hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2)
    {u : ℂ} (hu : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0) :
    xiStar ^ 2 / 2 ≤ ((btOf kappaStar Δ : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * u).re ∧
    xiStar / 2 ≤ (airyB a Δ u).re ∧
    xiStar ≤ ((btOf kappaStar Δ : ℂ) + airyB a Δ u).re ∧
    xiStar ≤ ‖(btOf kappaStar Δ : ℂ) + airyB a Δ u‖ ∧
    (btOf kappaStar Δ : ℂ) - airyB a Δ u =
      ((airyScale a / (4 * a) : ℝ) : ℂ) * u / ((btOf kappaStar Δ : ℂ) + airyB a Δ u) ∧
    ‖(btOf kappaStar Δ : ℂ) - airyB a Δ u‖ ≤
      (airyScaleConst / xiStar) * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) ∧
    ‖(btOf kappaStar Δ : ℂ) - airyB a Δ u‖ ≤ 1 / 16 := by
  have hx := xiStar_pos
  have hsc := airyScaleConst_pos
  have hbt_sq := btOf_kappaStar_sq (by nlinarith [sq_nonneg xiStar] : Δ ≤ 2 * xiStar ^ 2)
  have hbt_ge := btOf_kappaStar_ge hΔ
  have hsc_u : (airyScale a / (4 * a)) * ‖u‖ ≤ xiStar ^ 2 / 4 := by
    rw [airyScale_div_four_a_eq_const ha, mul_assoc]
    have h1 : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ xiStar ^ 2 / (4 * airyScaleConst) :=
      hu.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hre_arg : xiStar ^ 2 / 2 ≤
      ((btOf kappaStar Δ : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * u).re := by
    have he : ((btOf kappaStar Δ : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * u).re =
        btOf kappaStar Δ ^ 2 - (airyScale a / (4 * a)) * u.re := by
      rw [Complex.sub_re, Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [he, hbt_sq]
    have hure : u.re ≤ ‖u‖ := Complex.re_le_norm u
    have hpos : 0 ≤ airyScale a / (4 * a) := div_nonneg (airyScale_pos ha).le (by positivity)
    have hmul : (airyScale a / (4 * a)) * u.re ≤ (airyScale a / (4 * a)) * ‖u‖ :=
      mul_le_mul_of_nonneg_left hure hpos
    linarith
  have hb_re : xiStar / 2 ≤ (airyB a Δ u).re := by
    have h1 := re_csqrt_ge_sqrt hre_arg
    have h2 : xiStar / 2 ≤ √(xiStar ^ 2 / 2) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      nlinarith
    exact h2.trans h1
  have hsum_re : xiStar ≤ ((btOf kappaStar Δ : ℂ) + airyB a Δ u).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hsum_norm : xiStar ≤ ‖(btOf kappaStar Δ : ℂ) + airyB a Δ u‖ :=
    hsum_re.trans (Complex.re_le_norm _)
  have hsum_ne : (btOf kappaStar Δ : ℂ) + airyB a Δ u ≠ 0 := by
    intro h; rw [h, norm_zero] at hsum_norm; linarith
  have hs_eq : (btOf kappaStar Δ : ℂ) - airyB a Δ u =
      ((airyScale a / (4 * a) : ℝ) : ℂ) * u / ((btOf kappaStar Δ : ℂ) + airyB a Δ u) := by
    rw [eq_div_iff hsum_ne]
    have hsq : airyB a Δ u ^ 2 =
        (btOf kappaStar Δ : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * u :=
      csqrt_sq _
    linear_combination -hsq
  have hs_le : ‖(btOf kappaStar Δ : ℂ) - airyB a Δ u‖ ≤
      (airyScaleConst / xiStar) * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
    rw [hs_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (airyScale_pos ha) (by positivity)),
      airyScale_div_four_a_eq_const ha]
    rw [div_le_iff₀ (lt_of_lt_of_le hx hsum_norm)]
    calc airyScaleConst * a ^ (-(2 / 3 : ℝ)) * ‖u‖
        = (airyScaleConst / xiStar) * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) * xiStar := by
            field_simp
      _ ≤ (airyScaleConst / xiStar) * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) *
            ‖(btOf kappaStar Δ : ℂ) + airyB a Δ u‖ := by
            gcongr
  have hs_16 : ‖(btOf kappaStar Δ : ℂ) - airyB a Δ u‖ ≤ 1 / 16 := by
    have h1 : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ xiStar / (16 * airyScaleConst) :=
      hu.trans (min_le_right _ _)
    refine hs_le.trans ?_
    have h2 : (airyScaleConst / xiStar) * (xiStar / (16 * airyScaleConst)) = 1 / 16 := by
      field_simp [hx.ne', hsc.ne']
    calc (airyScaleConst / xiStar) * (a ^ (-(2 / 3 : ℝ)) * ‖u‖)
        ≤ (airyScaleConst / xiStar) * (xiStar / (16 * airyScaleConst)) := by gcongr
      _ = 1 / 16 := h2
  exact ⟨hre_arg, hb_re, hsum_re, hsum_norm, hs_eq, hs_le, hs_16⟩

/-- Off the slit (`u ∈ Complex.slitPlane`), `airyB a Δ u` lies in `slitStrip (btOf kappaStar Δ)`. -/
lemma airyB_mem_slitStrip {a Δ : ℝ} (ha : 0 < a) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2)
    {u : ℂ} (hu : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0) (hslit : u ∈ Complex.slitPlane) :
    airyB a Δ u ∈ slitStrip (btOf kappaStar Δ) := by
  obtain ⟨_, hb_re, _, _, _, _, hs16⟩ := airyB_facts ha hΔ0 hΔ hu
  have him : |(airyB a Δ u).im| < 1 / 2 := by
    have h1 : |(airyB a Δ u).im| ≤ ‖(btOf kappaStar Δ : ℂ) - airyB a Δ u‖ := by
      simpa using Complex.abs_im_le_norm ((btOf kappaStar Δ : ℂ) - airyB a Δ u)
    linarith
  refine ⟨him, ?_⟩
  rintro ⟨hbim, hbre⟩
  have hb_pos : 0 < (airyB a Δ u).re := by linarith [xiStar_pos]
  rw [abs_of_pos hb_pos] at hbre
  have hb_real : airyB a Δ u = (((airyB a Δ u).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hbim])
  have hsq : airyB a Δ u ^ 2 =
      (btOf kappaStar Δ : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * u := csqrt_sq _
  have hu_eq : ((airyScale a / (4 * a) : ℝ) : ℂ) * u =
      ((btOf kappaStar Δ ^ 2 - (airyB a Δ u).re ^ 2 : ℝ) : ℂ) := by
    rw [hb_real] at hsq
    rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
    linear_combination hsq
  have hsc_pos : 0 < airyScale a / (4 * a) := div_pos (airyScale_pos ha) (by positivity)
  have hu_im : u.im = 0 := by
    have := congrArg Complex.im hu_eq
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hsc_pos.ne'
  have hu_re : u.re ≤ 0 := by
    have := congrArg Complex.re hu_eq
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
    have hbt0 : 0 ≤ btOf kappaStar Δ := Real.sqrt_nonneg _
    have hle : btOf kappaStar Δ ^ 2 - (airyB a Δ u).re ^ 2 ≤ 0 := by nlinarith
    nlinarith
  rw [Complex.mem_slitPlane_iff] at hslit
  rcases hslit with hpos | hne
  · linarith
  · exact hne hu_im

/-- Exact chart factorisation:
`chartSq b_t (b_t - airyB a Δ u) = airyAlpha a * u * (1 + airyChartEta a Δ u)`. -/
lemma chartSq_airyB_eq {a Δ : ℝ} (ha : 0 < a) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2)
    {u : ℂ} (hu : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0) :
    chartSq (btOf kappaStar Δ) ((btOf kappaStar Δ : ℂ) - airyB a Δ u) =
      (airyAlpha a : ℂ) * u * (1 + airyChartEta a Δ u) := by
  obtain ⟨_, _, _, _, hs_eq, _, _⟩ := airyB_facts ha hΔ0 hΔ hu
  conv_lhs => rw [← chartV_mul]; arg 1; rw [hs_eq]
  unfold airyChartEta
  have hsc : ((airyScale a / (4 * a) : ℝ) : ℂ) =
      (airyAlpha a : ℂ) * ((√2 * xiStar / π : ℝ) : ℂ) := by
    exact_mod_cast airyScale_div_four_a_eq_alpha ha
  rw [hsc]
  ring

private lemma abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hd : ∀ t : ℝ, HasDerivAt Real.tanh ((Real.cosh t) ^ 2)⁻¹ t := by
    intro t
    have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
    have heq : Real.sinh / Real.cosh = Real.tanh := by
      ext z; exact (Real.tanh_eq_sinh_div_cosh z).symm
    rw [heq] at h
    refine h.congr_deriv ?_
    have hc : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    field_simp [(Real.cosh_pos t).ne']
    linarith
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.tanh) (s := Set.univ) (C := 1)
    (fun t _ => (hd t).differentiableAt)
    (fun t _ => by
      rw [(hd t).deriv, Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos (Real.cosh_pos t) 2)]
      have h1 : 1 ≤ Real.cosh t ^ 2 := by nlinarith [Real.one_le_cosh t]
      exact inv_le_one_of_one_le₀ h1)
    convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using hm

/-- Uniform bound `‖airyChartEta a Δ u‖ ≤ C_η * (Δ + a^{-2/3} ‖u‖)` on the full complex disc
`a^{-2/3} ‖u‖ ≤ airyChartRho0` (`spinnotes:L7`(1)–(2)). -/
theorem airyChartEta_bound : ∃ Cη : ℝ, 0 < Cη ∧
    ∀ {a Δ : ℝ}, 0 < a → 0 ≤ Δ → Δ ≤ xiStar ^ 2 / 2 →
    ∀ {u : ℂ}, a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0 →
      ‖airyChartEta a Δ u‖ ≤ Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
  -- Assemble the three explicit pieces in `chartV bt s / (bt + b) - π / (√2 ξ_*)`.
  set c1 : ℝ := 384 * π * airyScaleConst / xiStar ^ 2
  set c2 : ℝ := 2 * π ^ 2 / (3 * xiStar ^ 2)
  set c3 : ℝ := π * √2 / (3 * xiStar ^ 3)
  set c4 : ℝ := π * √2 * airyScaleConst / (2 * xiStar ^ 3)
  set K : ℝ := (√2 * xiStar / π) * max (c2 + c3) (c1 + c4) with hKdef
  have hx := xiStar_pos
  have hpi := Real.pi_pos
  have hsc := airyScaleConst_pos
  have hKpos : 0 < K := by
    rw [hKdef]
    have : 0 < c2 + c3 := by positivity
    have : 0 < max (c2 + c3) (c1 + c4) := lt_of_lt_of_le this (le_max_left _ _)
    positivity
  refine ⟨K, hKpos, fun {a Δ} ha hΔ0 hΔ {u} hu => ?_⟩
  set bt := btOf kappaStar Δ with hbt_def
  set b := airyB a Δ u with hb_def
  set s : ℂ := (bt : ℂ) - b with hs_def
  obtain ⟨_, _, _, hsum_norm, _, hs_le, hs16⟩ := airyB_facts ha hΔ0 hΔ hu
  have hsum_ne : (bt : ℂ) + b ≠ 0 := by
    intro h; rw [h, norm_zero] at hsum_norm; linarith
  have hA1 : aOfBt bt ≤ 1 := by
    have := (aOfBt_btOf_kappaStar_sub_one_le hΔ0 hΔ).1; linarith
  have hM : 24 * π * (1 + aOfBt bt) ≤ 48 * π := by nlinarith
  have hs8 : ‖s‖ < 1 / 8 := by linarith
  have hVlip := chartV_lipschitz hM (by simp : ‖(0 : ℂ)‖ < 1 / 8) hs8
  rw [sub_zero, chartV_zero] at hVlip
  set V0 : ℂ := ((2 * π * Real.tanh (π * bt) : ℝ) : ℂ) with hV0
  set Vs : ℂ := ((π * √2 : ℝ) : ℂ) with hVs
  have htan_xs : Real.tanh (π * xiStar) = 1 / √2 := by
    rw [Real.tanh_eq_sinh_div_cosh, sinh_pi_mul_xiStar]
    have hcosh : Real.cosh (π * xiStar) = √2 := by
      have hsq : Real.cosh (π * xiStar) ^ 2 = 2 := by
        rw [Real.cosh_sq, sinh_pi_mul_xiStar]; norm_num
      rw [← Real.sqrt_sq (Real.cosh_pos _).le, hsq]
    rw [hcosh]
  have hVs_eq : (π * √2 : ℝ) = 2 * π * Real.tanh (π * xiStar) := by
    rw [htan_xs]
    have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.2 two_pos).ne']
    nlinarith [hs2]
  have hfactor : airyChartEta a Δ u =
      ((√2 * xiStar / π : ℝ) : ℂ) *
        ((chartV bt s - V0) / ((bt : ℂ) + b) +
          (V0 - Vs) / ((bt : ℂ) + b) +
          Vs * (2 * (xiStar : ℂ) - ((bt : ℂ) + b)) / (2 * (xiStar : ℂ) * ((bt : ℂ) + b))) := by
    unfold airyChartEta
    rw [← hbt_def, ← hb_def, ← hs_def]
    have hpiC : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    have hxC : (xiStar : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have h1eq : ((√2 * xiStar / π : ℝ) : ℂ) * (Vs / (2 * (xiStar : ℂ))) = 1 := by
      rw [hVs]
      have h2x : (2 : ℂ) * (xiStar : ℂ) = ((2 * xiStar : ℝ) : ℂ) := by push_cast; rfl
      have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hr : (√2 * xiStar / π) * (π * √2 / (2 * xiStar)) = 1 := by
        field_simp [hpi.ne', hx.ne']; linarith [hsq]
      rw [h2x, ← Complex.ofReal_div, ← Complex.ofReal_mul, hr, Complex.ofReal_one]
    have hsplit : (chartV bt s - V0) / ((bt : ℂ) + b) +
        (V0 - Vs) / ((bt : ℂ) + b) +
        Vs * (2 * (xiStar : ℂ) - ((bt : ℂ) + b)) / (2 * (xiStar : ℂ) * ((bt : ℂ) + b)) =
        chartV bt s / ((bt : ℂ) + b) - Vs / (2 * (xiStar : ℂ)) := by
      field_simp [hxC, hsum_ne]
      ring
    rw [hsplit, mul_sub, h1eq]
  rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  -- Term 1
  have ht1 : ‖(chartV bt s - V0) / ((bt : ℂ) + b)‖ ≤ c1 * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
    rw [norm_div, div_le_iff₀ (lt_of_lt_of_le hx hsum_norm)]
    calc ‖chartV bt s - V0‖ ≤ 8 * (48 * π) * ‖s‖ := hVlip
      _ ≤ 8 * (48 * π) * ((airyScaleConst / xiStar) * (a ^ (-(2 / 3 : ℝ)) * ‖u‖)) :=
            mul_le_mul_of_nonneg_left hs_le (by positivity)
      _ = c1 * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) * xiStar := by
            dsimp only [c1]; field_simp [hx.ne']; ring
      _ ≤ c1 * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) * ‖(bt : ℂ) + b‖ := by
            gcongr
  -- Term 2
  have hbt_diff := xiStar_sub_btOf_kappaStar_le hΔ0 hΔ
  have hbt_le := btOf_kappaStar_le hΔ0
  have ht2 : ‖(V0 - Vs) / ((bt : ℂ) + b)‖ ≤ c2 * Δ := by
    rw [norm_div, div_le_iff₀ (lt_of_lt_of_le hx hsum_norm)]
    have hV0Vs : ‖V0 - Vs‖ ≤ 2 * π ^ 2 * (Δ / (3 * xiStar)) := by
      rw [hV0, hVs, hVs_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have he : 2 * π * Real.tanh (π * bt) - 2 * π * Real.tanh (π * xiStar) =
          2 * π * (Real.tanh (π * bt) - Real.tanh (π * xiStar)) := by ring
      rw [he, abs_mul, abs_of_pos (by positivity)]
      have htl := abs_tanh_sub_le (π * bt) (π * xiStar)
      have habs : |π * bt - π * xiStar| = π * (xiStar - bt) := by
        rw [show π * bt - π * xiStar = -(π * (xiStar - bt)) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg hpi.le (sub_nonneg.2 hbt_le))]
      rw [habs] at htl
      have h1 : 2 * π * |Real.tanh (π * bt) - Real.tanh (π * xiStar)| ≤ 2 * π * (π * (xiStar - bt)) :=
        mul_le_mul_of_nonneg_left htl (by positivity)
      have h2 : 2 * π * (π * (xiStar - bt)) ≤ 2 * π * (π * (Δ / (3 * xiStar))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbt_diff hpi.le) (by positivity)
      linarith
    calc ‖V0 - Vs‖ ≤ 2 * π ^ 2 * (Δ / (3 * xiStar)) := hV0Vs
      _ = c2 * Δ * xiStar := by dsimp only [c2]; field_simp [hx.ne']
      _ ≤ c2 * Δ * ‖(bt : ℂ) + b‖ := by gcongr
  -- Term 3
  have ht3 : ‖Vs * (2 * (xiStar : ℂ) - ((bt : ℂ) + b)) / (2 * (xiStar : ℂ) * ((bt : ℂ) + b))‖ ≤
      c3 * Δ + c4 * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
    have hdiff_eq : 2 * (xiStar : ℂ) - ((bt : ℂ) + b) = 2 * ((xiStar - bt : ℝ) : ℂ) + s := by
      rw [hs_def]; push_cast; ring
    have hdiff_norm : ‖2 * (xiStar : ℂ) - ((bt : ℂ) + b)‖ ≤
        2 * (Δ / (3 * xiStar)) + (airyScaleConst / xiStar) * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
      rw [hdiff_eq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 hbt_le)]
      linarith
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx,
      abs_of_pos (mul_pos hpi (Real.sqrt_pos.2 two_pos))]
    have hden_pos : 0 < 2 * xiStar * ‖(bt : ℂ) + b‖ :=
      mul_pos (by positivity) (lt_of_lt_of_le hx hsum_norm)
    rw [div_le_iff₀ hden_pos]
    calc π * √2 * ‖2 * (xiStar : ℂ) - ((bt : ℂ) + b)‖
        ≤ π * √2 * (2 * (Δ / (3 * xiStar)) + (airyScaleConst / xiStar) * (a ^ (-(2 / 3 : ℝ)) * ‖u‖)) :=
            mul_le_mul_of_nonneg_left hdiff_norm (by positivity)
      _ = (c3 * Δ + c4 * (a ^ (-(2 / 3 : ℝ)) * ‖u‖)) * (2 * xiStar * xiStar) := by
            dsimp only [c3, c4]; field_simp [hx.ne']
      _ ≤ (c3 * Δ + c4 * (a ^ (-(2 / 3 : ℝ)) * ‖u‖)) * (2 * xiStar * ‖(bt : ℂ) + b‖) := by
            have hnn : 0 ≤ c3 * Δ + c4 * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by positivity
            gcongr
  have hsum3 : ‖(chartV bt s - V0) / ((bt : ℂ) + b) + (V0 - Vs) / ((bt : ℂ) + b) +
      Vs * (2 * (xiStar : ℂ) - ((bt : ℂ) + b)) / (2 * (xiStar : ℂ) * ((bt : ℂ) + b))‖ ≤
      max (c2 + c3) (c1 + c4) * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
    have htr1 := norm_add_le ((chartV bt s - V0) / ((bt : ℂ) + b) + (V0 - Vs) / ((bt : ℂ) + b))
      (Vs * (2 * (xiStar : ℂ) - ((bt : ℂ) + b)) / (2 * (xiStar : ℂ) * ((bt : ℂ) + b)))
    have htr2 := norm_add_le ((chartV bt s - V0) / ((bt : ℂ) + b)) ((V0 - Vs) / ((bt : ℂ) + b))
    have hm1 : c2 + c3 ≤ max (c2 + c3) (c1 + c4) := le_max_left _ _
    have hm2 : c1 + c4 ≤ max (c2 + c3) (c1 + c4) := le_max_right _ _
    have hnn1 : 0 ≤ a ^ (-(2 / 3 : ℝ)) * ‖u‖ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hm1 hΔ0, mul_le_mul_of_nonneg_right hm2 hnn1]
  rw [hKdef, mul_assoc]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsum3 (by positivity : 0 ≤ √2 * xiStar / π)

/-- Uniform chart norm bound for ANY `ζ` with `ζ² = chartSq b_t (b_t - airyB a Δ u)`
when `‖airyChartEta a Δ u‖ ≤ 1/2`. -/
lemma airyZeta_norm_sq_le_of_sq {a Δ : ℝ} (ha : 0 < a) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2)
    {u ζ : ℂ} (hu : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0)
    (hη : ‖airyChartEta a Δ u‖ ≤ 1 / 2)
    (hsq : ζ ^ 2 = chartSq (btOf kappaStar Δ) ((btOf kappaStar Δ : ℂ) - airyB a Δ u)) :
    ‖ζ‖ ^ 2 ≤ 3 / 2 * airyAlpha a * ‖u‖ ∧ ‖ζ‖ ≤ √(3 / 2 * airyAlpha a) * √‖u‖ := by
  have hfac := chartSq_airyB_eq ha hΔ0 hΔ hu
  have h1 : ‖1 + airyChartEta a Δ u‖ ≤ 3 / 2 := by
    have := norm_add_le (1 : ℂ) (airyChartEta a Δ u)
    rw [norm_one] at this; linarith
  have hsqn : ‖ζ‖ ^ 2 ≤ 3 / 2 * airyAlpha a * ‖u‖ := by
    rw [← norm_pow, hsq, hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (airyAlpha_pos ha)]
    have : 0 ≤ airyAlpha a * ‖u‖ := by have := airyAlpha_pos ha; positivity
    nlinarith
  refine ⟨hsqn, ?_⟩
  rw [← Real.sqrt_mul (by have := airyAlpha_pos ha; positivity)]
  exact Real.le_sqrt_of_sq_le hsqn

/-! ### Branch identification on the slit disc and cubic expansion (`eq:L34`) -/

private lemma isPreconnected_ball_inter_slitPlane {R : ℝ} (hR : 0 < R) :
    IsPreconnected (ball (0 : ℂ) R ∩ Complex.slitPlane) := by
  -- Star-convex at `(R / 2 : ℂ)` ⇒ path-connected ⇒ preconnected.
  have hstar : StarConvex ℝ ((R / 2 : ℝ) : ℂ) (ball (0 : ℂ) R ∩ Complex.slitPlane) := by
    intro z hz a b ha hb hab
    have hball : a • ((R / 2 : ℝ) : ℂ) + b • z ∈ ball (0 : ℂ) R := by
      refine (convex_ball (0 : ℂ) R) ?_ hz.1 ha hb hab
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    refine ⟨hball, ?_⟩
    rw [Complex.mem_slitPlane_iff]
    have hre : (a • ((R / 2 : ℝ) : ℂ) + b • z).re = a * (R / 2) + b * z.re := by
      simp [Complex.real_smul]
    have him : (a • ((R / 2 : ℝ) : ℂ) + b • z).im = b * z.im := by
      simp [Complex.real_smul]
    rcases Complex.mem_slitPlane_iff.1 hz.2 with hzre | hzim
    · left; rw [hre]
      rcases ha.eq_or_lt with ha0 | hap
      · have hb1 : b = 1 := by linarith
        rw [← ha0, hb1]; linarith
      · have : 0 < a * (R / 2) := by positivity
        have : 0 ≤ b * z.re := by positivity
        linarith
    · rcases hb.eq_or_lt with hb0 | hbp
      · left; rw [hre, ← hb0]
        have ha1 : a = 1 := by linarith
        rw [ha1]; linarith
      · right; rw [him]; exact mul_ne_zero hbp.ne' hzim
  have hmem0 : ((R / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) R ∩ Complex.slitPlane := by
    refine ⟨?_, Complex.ofReal_mem_slitPlane.2 (by positivity)⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  exact (IsPathConnected.isConnected (hstar.isPathConnected hmem0)).isPreconnected

/-- Branch identification on the slit disc: if `R > 0`, `a^{-2/3} R ≤ airyChartRho0`, and
`‖airyChartEta a Δ u‖ ≤ 1 / 2` on `ball 0 R`, then for every `u ∈ ball 0 R ∩ Complex.slitPlane`,
`airyZeta a Δ u = √(airyAlpha a) * csqrt u * csqrt (1 + airyChartEta a Δ u)`. -/
theorem airyZeta_eq_sqrt_factor {a Δ R : ℝ} (ha : 0 < a) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2)
    (hR : 0 < R) (hRrho : a ^ (-(2 / 3 : ℝ)) * R ≤ airyChartRho0)
    (hReta : ∀ u ∈ ball (0 : ℂ) R, ‖airyChartEta a Δ u‖ ≤ 1 / 2) :
    ∀ u ∈ ball (0 : ℂ) R ∩ Complex.slitPlane,
      airyZeta a Δ u =
        ((√(airyAlpha a) : ℝ) : ℂ) * csqrt u * csqrt (1 + airyChartEta a Δ u) := by
  set U : Set ℂ := ball (0 : ℂ) R ∩ Complex.slitPlane with hU
  set bt := btOf kappaStar Δ with hbt_def
  have hbt_pos : 0 < bt := by linarith [btOf_kappaStar_ge hΔ, xiStar_pos]
  have hα_pos : 0 < airyAlpha a := airyAlpha_pos ha
  -- Continuity of `airyB` and `airyChartEta` on `ball 0 R`
  have harg_slit : ∀ u ∈ ball (0 : ℂ) R,
      (bt : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * u ∈ Complex.slitPlane := by
    intro u hu
    have hu' : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0 := by
      have h1 : ‖u‖ < R := by simpa [mem_ball_zero_iff] using hu
      exact (mul_le_mul_of_nonneg_left h1.le (by positivity)).trans hRrho
    have hre := (airyB_facts ha hΔ0 hΔ hu').1
    exact Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [sq_pos_of_pos xiStar_pos]))
  have hB_diff : DifferentiableOn ℂ (airyB a Δ) (ball (0 : ℂ) R) := fun u hu => by
    have hd : DifferentiableAt ℂ
        (fun w : ℂ => (bt : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * w) u := by fun_prop
    exact (csqrt_differentiableAt hd (harg_slit u hu)).differentiableWithinAt
  have hEta_cont : ContinuousOn (airyChartEta a Δ) (ball (0 : ℂ) R) := by
    intro u hu
    have hu' : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0 := by
      have h1 : ‖u‖ < R := by simpa [mem_ball_zero_iff] using hu
      exact (mul_le_mul_of_nonneg_left h1.le (by positivity)).trans hRrho
    obtain ⟨_, _, _, hsum_norm, _, _, hs16⟩ := airyB_facts ha hΔ0 hΔ hu'
    have hsum_ne : (bt : ℂ) + airyB a Δ u ≠ 0 := by
      intro h; rw [h, norm_zero] at hsum_norm; linarith [xiStar_pos]
    have hB_at : ContinuousAt (airyB a Δ) u :=
      (hB_diff.differentiableAt (isOpen_ball.mem_nhds hu)).continuousAt
    have hV_at : ContinuousAt (chartV bt) ((bt : ℂ) - airyB a Δ u) :=
      ((differentiableOn_chartV bt).differentiableAt
        (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))).continuousAt
    have hcomp : ContinuousAt (fun w => chartV bt ((bt : ℂ) - airyB a Δ w)) u :=
      ContinuousAt.comp (g := chartV bt) (f := fun w => (bt : ℂ) - airyB a Δ w)
        hV_at (continuousAt_const.sub hB_at)
    have hdiv : ContinuousAt (fun w => chartV bt ((bt : ℂ) - airyB a Δ w) / ((bt : ℂ) + airyB a Δ w)) u :=
      hcomp.div (continuousAt_const.add hB_at) hsum_ne
    exact ((continuousAt_const.mul hdiv).sub continuousAt_const).continuousWithinAt
  -- Define ratio `g u = airyZeta / rhs` on `U`
  let rhs : ℂ → ℂ := fun u => ((√(airyAlpha a) : ℝ) : ℂ) * csqrt u * csqrt (1 + airyChartEta a Δ u)
  let g : ℂ → ℂ := fun u => airyZeta a Δ u / rhs u
  have hrhs_ne : ∀ u ∈ U, rhs u ≠ 0 := by
    intro u hu
    have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero hu.2
    have hcu : csqrt u ≠ 0 := by
      intro h; apply hu0; rw [← csqrt_sq u, h]; simp
    have heta : ‖airyChartEta a Δ u‖ ≤ 1 / 2 := hReta u hu.1
    have h1re : 1 / 2 ≤ (1 + airyChartEta a Δ u).re := by
      have h1 := Complex.abs_re_le_norm (airyChartEta a Δ u)
      simp only [Complex.add_re, Complex.one_re]
      linarith [(abs_le.1 (h1.trans heta)).1]
    have hceta : csqrt (1 + airyChartEta a Δ u) ≠ 0 := by
      intro h
      have := csqrt_sq (1 + airyChartEta a Δ u)
      rw [h] at this; simp at this
      rw [← this] at h1re; norm_num at h1re
    have hαc : ((√(airyAlpha a) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hα_pos).ne'
    exact mul_ne_zero (mul_ne_zero hαc hcu) hceta
  have hg_cont : ContinuousOn g U := by
    intro u hu
    have hUo : IsOpen U := isOpen_ball.inter Complex.isOpen_slitPlane
    have hu' : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0 := by
      have h1 : ‖u‖ < R := by simpa [mem_ball_zero_iff] using hu.1
      exact (mul_le_mul_of_nonneg_left h1.le (by positivity)).trans hRrho
    have hmem : airyB a Δ u ∈ slitStrip bt := airyB_mem_slitStrip ha hΔ0 hΔ hu' hu.2
    have hB_at : ContinuousAt (airyB a Δ) u :=
      (hB_diff.differentiableAt (isOpen_ball.mem_nhds hu.1)).continuousAt
    have hZ_at : ContinuousAt (airyZeta a Δ) u := by
      have hopen_ss : IsOpen (slitStrip bt) := by
        have h1 : IsOpen {b : ℂ | |b.im| < 1 / 2} :=
          isOpen_lt (Complex.continuous_im.abs) continuous_const
        have h2 : IsClosed {b : ℂ | b.im = 0 ∧ bt ≤ |b.re|} :=
          (isClosed_eq Complex.continuous_im continuous_const).inter
            (isClosed_le continuous_const Complex.continuous_re.abs)
        exact h1.sdiff h2
      have hz := (zetaB_differentiableOn_slit hbt_pos).differentiableAt (hopen_ss.mem_nhds hmem)
      exact hz.continuousAt.comp hB_at
    have hcu_at : ContinuousAt csqrt u :=
      (csqrt_differentiableAt differentiableAt_id hu.2).continuousAt
    have h1slit : 1 + airyChartEta a Δ u ∈ Complex.slitPlane := by
      have heta := hReta u hu.1
      have h1 := Complex.abs_re_le_norm (airyChartEta a Δ u)
      exact Complex.mem_slitPlane_iff.2 (Or.inl (by
        simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.1 (h1.trans heta)).1]))
    have hceta_at : ContinuousAt (fun w => csqrt (1 + airyChartEta a Δ w)) u := by
      have h1 : ContinuousAt (fun w => 1 + airyChartEta a Δ w) u :=
        continuousAt_const.add (hEta_cont.continuousAt (isOpen_ball.mem_nhds hu.1))
      exact ContinuousAt.comp (g := csqrt) (f := fun w => 1 + airyChartEta a Δ w)
        (csqrt_differentiableAt differentiableAt_id h1slit).continuousAt h1
    have hrhs_at : ContinuousAt rhs u :=
      (continuousAt_const.mul hcu_at).mul hceta_at
    exact (hZ_at.div hrhs_at (hrhs_ne u hu)).continuousWithinAt
  have hg_sq : ∀ u ∈ U, g u = 1 ∨ g u = -1 := by
    intro u hu
    have hu' : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0 := by
      have h1 : ‖u‖ < R := by simpa [mem_ball_zero_iff] using hu.1
      exact (mul_le_mul_of_nonneg_left h1.le (by positivity)).trans hRrho
    have hsq1 : airyZeta a Δ u ^ 2 = (airyAlpha a : ℂ) * u * (1 + airyChartEta a Δ u) := by
      unfold airyZeta
      rw [zetaB_sq_eq, chartSq_airyB_eq ha hΔ0 hΔ hu']
    have hsq2 : rhs u ^ 2 = (airyAlpha a : ℂ) * u * (1 + airyChartEta a Δ u) := by
      dsimp only [rhs]
      rw [mul_pow, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hα_pos.le, csqrt_sq, csqrt_sq]
    have hg2 : g u ^ 2 = 1 := by
      dsimp only [g]
      rw [div_pow, hsq1, hsq2, div_self]
      rw [← hsq2]; exact pow_ne_zero 2 (hrhs_ne u hu)
    have hfac : (g u - 1) * (g u + 1) = 0 := by linear_combination hg2
    rcases mul_eq_zero.1 hfac with h1 | h2
    · left; exact sub_eq_zero.1 h1
    · right; linear_combination h2
  -- Evaluate at `u0 = (R / 2 : ℂ) ∈ U`: both numerator and denominator have `Re > 0`, so `g u0 = 1`.
  have hu0_mem : ((R / 2 : ℝ) : ℂ) ∈ U := by
    refine ⟨?_, Complex.ofReal_mem_slitPlane.2 (by positivity)⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hg_u0 : g ((R / 2 : ℝ) : ℂ) = 1 := by
    have hu0' : a ^ (-(2 / 3 : ℝ)) * ‖((R / 2 : ℝ) : ℂ)‖ ≤ airyChartRho0 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hRrho
    have hre_num : 0 < (airyZeta a Δ ((R / 2 : ℝ) : ℂ)).re :=
      zetaB_re_pos hbt_pos (airyB_mem_slitStrip ha hΔ0 hΔ hu0' hu0_mem.2)
    -- `rhs (R/2)` is positive real, since `airyB (R/2)` is real, hence `chartV` is real, hence `1 + η` is real > 0.
    have harg_pos : 0 < bt ^ 2 - (airyScale a / (4 * a)) * (R / 2) := by
      have h1 := (airyB_facts ha hΔ0 hΔ hu0').1
      have he : ((bt : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * ((R / 2 : ℝ) : ℂ)).re =
          bt ^ 2 - (airyScale a / (4 * a)) * (R / 2) := by
        rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [← hbt_def, he] at h1; linarith [sq_pos_of_pos xiStar_pos]
    have hB_real : airyB a Δ ((R / 2 : ℝ) : ℂ) =
        ((√(bt ^ 2 - (airyScale a / (4 * a)) * (R / 2)) : ℝ) : ℂ) := by
      unfold airyB
      have he : (bt : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * ((R / 2 : ℝ) : ℂ) =
          ((bt ^ 2 - (airyScale a / (4 * a)) * (R / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      rw [← hbt_def, he, csqrt_ofReal harg_pos.le]
    have hEta_conj : starRingEnd ℂ (airyChartEta a Δ ((R / 2 : ℝ) : ℂ)) =
        airyChartEta a Δ ((R / 2 : ℝ) : ℂ) := by
      unfold airyChartEta
      rw [← hbt_def, hB_real]
      have hs_real : starRingEnd ℂ ((bt : ℂ) - ((√(bt ^ 2 - (airyScale a / (4 * a)) * (R / 2)) : ℝ) : ℂ)) =
          (bt : ℂ) - ((√(bt ^ 2 - (airyScale a / (4 * a)) * (R / 2)) : ℝ) : ℂ) := by
        simp only [map_sub, Complex.conj_ofReal]
      have hV_conj : starRingEnd ℂ (chartV bt ((bt : ℂ) - ((√(bt ^ 2 - (airyScale a / (4 * a)) * (R / 2)) : ℝ) : ℂ))) =
          chartV bt ((bt : ℂ) - ((√(bt ^ 2 - (airyScale a / (4 * a)) * (R / 2)) : ℝ) : ℂ)) := by
        rw [← chartV_conj, hs_real]
      simp only [map_sub, map_one, map_mul, map_div₀, map_add, Complex.conj_ofReal, hV_conj]
    have hEta_im : (airyChartEta a Δ ((R / 2 : ℝ) : ℂ)).im = 0 := by
      have := congrArg Complex.im hEta_conj
      simp only [Complex.conj_im] at this
      linarith
    have h1eta_pos : 0 < (1 + airyChartEta a Δ ((R / 2 : ℝ) : ℂ)).re := by
      have heta := hReta _ hu0_mem.1
      have h1 := Complex.abs_re_le_norm (airyChartEta a Δ ((R / 2 : ℝ) : ℂ))
      simp only [Complex.add_re, Complex.one_re]
      linarith [(abs_le.1 (h1.trans heta)).1]
    have h1eta_real : 1 + airyChartEta a Δ ((R / 2 : ℝ) : ℂ) =
        (((1 + airyChartEta a Δ ((R / 2 : ℝ) : ℂ)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]
      · rw [Complex.add_im, Complex.one_im, hEta_im, zero_add, Complex.ofReal_im]
    have hrhs_pos : 0 < (rhs ((R / 2 : ℝ) : ℂ)).re ∧ (rhs ((R / 2 : ℝ) : ℂ)).im = 0 := by
      dsimp only [rhs]
      rw [csqrt_ofReal (by positivity : 0 ≤ R / 2), h1eta_real, csqrt_ofReal h1eta_pos.le]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨mul_pos (mul_pos (Real.sqrt_pos.2 hα_pos) (Real.sqrt_pos.2 (by positivity)))
        (Real.sqrt_pos.2 h1eta_pos), rfl⟩
    rcases hg_sq _ hu0_mem with h1 | hm1
    · exact h1
    · exfalso
      have hneg : airyZeta a Δ ((R / 2 : ℝ) : ℂ) = -rhs ((R / 2 : ℝ) : ℂ) := by
        have hne := hrhs_ne _ hu0_mem
        have := (div_eq_iff hne).1 hm1
        linear_combination this
      have := congrArg Complex.re hneg
      rw [Complex.neg_re] at this
      linarith
  -- Connectedness of `g '' U ⊆ {1, -1}` forces `g = 1` on all of `U`.
  have hpre : IsPreconnected (g '' U) := (isPreconnected_ball_inter_slitPlane hR).image g hg_cont
  have hsub : g '' U ⊆ ({1} : Set ℂ) ∪ {-1} := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hg_sq u hu with h | h
    · exact Or.inl h
    · exact Or.inr h
  have h1 : (g '' U ∩ {1}).Nonempty := ⟨1, ⟨((R / 2 : ℝ) : ℂ), hu0_mem, hg_u0⟩, rfl⟩
  have hleft : g '' U ⊆ {1} := by
    by_contra hnot
    have hcontra := isPreconnected_iff_subset_of_disjoint_closed.1 hpre
      ({1} : Set ℂ) ({-1} : Set ℂ) isClosed_singleton isClosed_singleton
      hsub (by rw [Set.inter_singleton_eq_empty.2 (by norm_num), Set.inter_empty])
    rcases hcontra with hL | hR'
    · exact hnot hL
    · obtain ⟨z, hzU, hz1⟩ := h1
      have hzm1 : z ∈ ({-1} : Set ℂ) := hR' hzU
      rw [mem_singleton_iff] at hz1 hzm1
      norm_num [hz1] at hzm1
  intro u hu
  have hgu : g u = 1 := hleft ⟨u, hu, rfl⟩
  exact (div_eq_one_iff_eq (hrhs_ne u hu)).1 hgu

/-- Auxiliary bound: for `‖η‖ ≤ 1/2`, `‖csqrt (1 + η) ^ 3 - 1‖ ≤ 7 * ‖η‖`. -/
private lemma norm_csqrt_one_add_cube_sub_one_le {η : ℂ} (hη : ‖η‖ ≤ 1 / 2) :
    ‖csqrt (1 + η) ^ 3 - 1‖ ≤ 7 * ‖η‖ := by
  set w := csqrt (1 + η) with hw
  have hw2 : w ^ 2 = 1 + η := csqrt_sq (1 + η)
  have h1re : 1 / 2 ≤ (1 + η).re := by
    have := Complex.abs_re_le_norm η
    simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.1 (this.trans hη)).1]
  have hwre : 1 / 2 ≤ w.re := by
    have h1 := re_csqrt_ge_sqrt h1re
    have h2 : (1 / 2 : ℝ) ≤ √(1 / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    exact h2.trans h1
  have hw1_ge : (1 : ℝ) ≤ ‖w + 1‖ := by
    have : 1 ≤ (w + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
    exact this.trans (Complex.re_le_norm _)
  have hw_sub : ‖w - 1‖ ≤ ‖η‖ := by
    have hprod : (w - 1) * (w + 1) = η := by linear_combination hw2
    have hnm : ‖w - 1‖ * ‖w + 1‖ = ‖η‖ := by rw [← norm_mul, hprod]
    nlinarith [norm_nonneg (w - 1)]
  have hw_norm : ‖w‖ ≤ 2 := by
    have h1 : ‖1 + η‖ ≤ 3 / 2 := by
      have := norm_add_le (1 : ℂ) η; rw [norm_one] at this; linarith
    have h2 : ‖w‖ ^ 2 ≤ 4 := by rw [← norm_pow, hw2]; linarith
    exact le_of_sq_le_sq (by linarith) (by norm_num)
  have hfac : w ^ 3 - 1 = (w - 1) * (w ^ 2 + w + 1) := by ring
  have hq : ‖w ^ 2 + w + 1‖ ≤ 7 := by
    have h1 := norm_add_le (w ^ 2 + w) 1
    have h2 := norm_add_le (w ^ 2) w
    rw [norm_one] at h1
    rw [norm_pow] at h2
    nlinarith [norm_nonneg w]
  rw [hfac, norm_mul]
  calc ‖w - 1‖ * ‖w ^ 2 + w + 1‖ ≤ ‖η‖ * 7 :=
        mul_le_mul hw_sub hq (norm_nonneg _) (norm_nonneg _)
    _ = 7 * ‖η‖ := by ring

/-- Cubic comparison on the slit disc (`spinnotes:L7`(1) proof):
`-(32 a / (3π)) Re(ζ_j³)` equals `-(4/3) Re((√ũ)³)` up to `C ‖ũ‖^{3/2} (Δ + a^{-2/3} ‖ũ‖)`. -/
theorem airyZeta_cube_sub_le : ∃ ρ₁ C₃ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ airyChartRho0 ∧ 0 < C₃ ∧
    ∀ {a Δ : ℝ}, 0 < a → 0 ≤ Δ → Δ ≤ min (xiStar ^ 2 / 2) ρ₁ →
    ∀ {u : ℂ}, u ∈ Complex.slitPlane → a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ ρ₁ →
      |-(32 * a / (3 * π)) * (airyZeta a Δ u ^ 3).re - (-(4 / 3) * (csqrt u ^ 3).re)| ≤
        C₃ * ‖u‖ ^ (3 / 2 : ℝ) * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
  obtain ⟨Cη, hCη, hEta⟩ := airyChartEta_bound
  set ρ₁ : ℝ := min (airyChartRho0 / 2) (1 / (6 * Cη)) with hρ₁
  have hρ₁_pos : 0 < ρ₁ := lt_min (half_pos airyChartRho0_pos) (by positivity)
  have hρ₁_le : ρ₁ ≤ airyChartRho0 := (min_le_left _ _).trans (by linarith [airyChartRho0_pos])
  refine ⟨ρ₁, 28 / 3 * Cη, hρ₁_pos, hρ₁_le, by positivity, ?_⟩
  intro a Δ ha hΔ0 hΔ u hslit hu
  have hΔx : Δ ≤ xiStar ^ 2 / 2 := hΔ.trans (min_le_left _ _)
  have hΔρ : Δ ≤ ρ₁ := hΔ.trans (min_le_right _ _)
  have ha23 : 0 < a ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ha _
  have hapow : a ^ (-(2 / 3 : ℝ)) * a ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add ha]; norm_num
  set R : ℝ := (3 / 2) * ρ₁ * a ^ (2 / 3 : ℝ) with hRdef
  have hRpos : 0 < R := by positivity
  have hRa : a ^ (-(2 / 3 : ℝ)) * R = (3 / 2) * ρ₁ := by
    rw [hRdef]; calc a ^ (-(2 / 3 : ℝ)) * (3 / 2 * ρ₁ * a ^ (2 / 3 : ℝ))
        = (3 / 2) * ρ₁ * (a ^ (-(2 / 3 : ℝ)) * a ^ (2 / 3 : ℝ)) := by ring
      _ = (3 / 2) * ρ₁ := by rw [hapow, mul_one]
  have hRrho : a ^ (-(2 / 3 : ℝ)) * R ≤ airyChartRho0 := by
    rw [hRa]
    have : ρ₁ ≤ airyChartRho0 / 2 := min_le_left _ _
    linarith
  have hReta : ∀ w ∈ ball (0 : ℂ) R, ‖airyChartEta a Δ w‖ ≤ 1 / 2 := by
    intro w hw
    have hwR : ‖w‖ < R := by simpa [mem_ball_zero_iff] using hw
    have hwa : a ^ (-(2 / 3 : ℝ)) * ‖w‖ ≤ (3 / 2) * ρ₁ := by
      rw [← hRa]; exact mul_le_mul_of_nonneg_left hwR.le (by positivity)
    have hw_rho : a ^ (-(2 / 3 : ℝ)) * ‖w‖ ≤ airyChartRho0 := hwa.trans (by
      have : ρ₁ ≤ airyChartRho0 / 2 := min_le_left _ _; linarith)
    have hb := hEta ha hΔ0 hΔx hw_rho
    have hρC : ρ₁ ≤ 1 / (6 * Cη) := min_le_right _ _
    have h52 : Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖w‖) ≤ Cη * ((5 / 2) * ρ₁) :=
      mul_le_mul_of_nonneg_left (by linarith) hCη.le
    have hCρ : Cη * ρ₁ ≤ 1 / 6 := by
      rw [le_div_iff₀ (by positivity)] at hρC; linarith
    linarith
  have hu_mem : u ∈ ball (0 : ℂ) R ∩ Complex.slitPlane := by
    refine ⟨?_, hslit⟩
    rw [mem_ball_zero_iff]
    have h1 : ‖u‖ ≤ ρ₁ * a ^ (2 / 3 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hu ha23.le
      calc ‖u‖ = a ^ (-(2 / 3 : ℝ)) * a ^ (2 / 3 : ℝ) * ‖u‖ := by rw [hapow, one_mul]
        _ = a ^ (-(2 / 3 : ℝ)) * ‖u‖ * a ^ (2 / 3 : ℝ) := by ring
        _ ≤ ρ₁ * a ^ (2 / 3 : ℝ) := hmul
    rw [hRdef]; nlinarith
  have hfac := airyZeta_eq_sqrt_factor ha hΔ0 hΔx hRpos hRrho hReta u hu_mem
  have hα_pos : 0 < airyAlpha a := airyAlpha_pos ha
  have hα32 : ((√(airyAlpha a) : ℝ) : ℂ) ^ 3 = ((airyAlpha a ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le]
    norm_num
  have hcube : airyZeta a Δ u ^ 3 - ((airyAlpha a ^ (3 / 2 : ℝ) : ℝ) : ℂ) * csqrt u ^ 3 =
      ((airyAlpha a ^ (3 / 2 : ℝ) : ℝ) : ℂ) * csqrt u ^ 3 *
        (csqrt (1 + airyChartEta a Δ u) ^ 3 - 1) := by
    rw [hfac, mul_pow, mul_pow, hα32]; ring
  have hcsqrt_norm3 : ‖csqrt u ^ 3‖ = ‖u‖ ^ (3 / 2 : ℝ) := by
    rw [norm_pow]
    have hns : ‖csqrt u‖ = √‖u‖ := by
      have h1 : ‖csqrt u‖ ^ 2 = ‖u‖ := by rw [← norm_pow, csqrt_sq]
      rw [← h1, Real.sqrt_sq (norm_nonneg _)]
    rw [hns, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hηu : ‖airyChartEta a Δ u‖ ≤ Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) :=
    hEta ha hΔ0 hΔx (hu.trans hρ₁_le)
  have hηhalf : ‖airyChartEta a Δ u‖ ≤ 1 / 2 := hReta u hu_mem.1
  have hdiff_norm : ‖airyZeta a Δ u ^ 3 - ((airyAlpha a ^ (3 / 2 : ℝ) : ℝ) : ℂ) * csqrt u ^ 3‖ ≤
      7 * Cη * airyAlpha a ^ (3 / 2 : ℝ) * ‖u‖ ^ (3 / 2 : ℝ) * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
    rw [hcube, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hα_pos _), hcsqrt_norm3]
    have h3 := norm_csqrt_one_add_cube_sub_one_le hηhalf
    have h4 : ‖csqrt (1 + airyChartEta a Δ u) ^ 3 - 1‖ ≤
        7 * (Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖)) := h3.trans (by linarith)
    have hnn : 0 ≤ airyAlpha a ^ (3 / 2 : ℝ) * ‖u‖ ^ (3 / 2 : ℝ) := by positivity
    calc airyAlpha a ^ (3 / 2 : ℝ) * ‖u‖ ^ (3 / 2 : ℝ) * ‖csqrt (1 + airyChartEta a Δ u) ^ 3 - 1‖
        ≤ airyAlpha a ^ (3 / 2 : ℝ) * ‖u‖ ^ (3 / 2 : ℝ) *
            (7 * (Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖))) := mul_le_mul_of_nonneg_left h4 hnn
      _ = _ := by ring
  have hcoeff := airy_cubic_coeff_eq ha
  have hre_id : -(32 * a / (3 * π)) * (airyZeta a Δ u ^ 3).re - (-(4 / 3) * (csqrt u ^ 3).re) =
      -(32 * a / (3 * π)) *
        (airyZeta a Δ u ^ 3 - ((airyAlpha a ^ (3 / 2 : ℝ) : ℝ) : ℂ) * csqrt u ^ 3).re := by
    rw [Complex.sub_re, Complex.re_ofReal_mul]
    have : -(32 * a / (3 * π)) * airyAlpha a ^ (3 / 2 : ℝ) = -(4 / 3 : ℝ) := by
      have h1 : a * (-32 / (3 * π)) * airyAlpha a ^ (3 / 2 : ℝ) =
          -(32 * a / (3 * π)) * airyAlpha a ^ (3 / 2 : ℝ) := by ring
      linarith
    linear_combination (csqrt u ^ 3).re * this
  rw [hre_id, abs_mul, abs_neg, abs_of_pos (by have := Real.pi_pos; positivity)]
  have h32a : 32 * a / (3 * π) * airyAlpha a ^ (3 / 2 : ℝ) = 4 / 3 := by
    have h1 : a * (-32 / (3 * π)) * airyAlpha a ^ (3 / 2 : ℝ) =
        -(32 * a / (3 * π) * airyAlpha a ^ (3 / 2 : ℝ)) := by ring
    linarith
  calc 32 * a / (3 * π) *
        |(airyZeta a Δ u ^ 3 - ((airyAlpha a ^ (3 / 2 : ℝ) : ℝ) : ℂ) * csqrt u ^ 3).re|
      ≤ 32 * a / (3 * π) *
          ‖airyZeta a Δ u ^ 3 - ((airyAlpha a ^ (3 / 2 : ℝ) : ℝ) : ℂ) * csqrt u ^ 3‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by have := Real.pi_pos; positivity)
    _ ≤ 32 * a / (3 * π) *
          (7 * Cη * airyAlpha a ^ (3 / 2 : ℝ) * ‖u‖ ^ (3 / 2 : ℝ) *
            (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖)) :=
        mul_le_mul_of_nonneg_left hdiff_norm (by have := Real.pi_pos; positivity)
    _ = 7 * Cη * (32 * a / (3 * π) * airyAlpha a ^ (3 / 2 : ℝ)) * ‖u‖ ^ (3 / 2 : ℝ) *
          (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by ring
    _ = 28 / 3 * Cη * ‖u‖ ^ (3 / 2 : ℝ) * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
        rw [h32a]; ring

/-! ### Real-band slit-face parametrization (`-L_n ≤ ũ ≤ 0`) -/

/-- On the real slit `u ≤ 0` (`u : ℝ`), `airyB a Δ (u : ℂ)` is real and `≥ btOf kappaStar Δ`,
and the slit coordinate `v = √(sinh²(π x) - A) / cosh(π x)` lies in `[0, 1)`, with
`airyZeta a Δ (u : ℂ) = i v` (lower slit face) and `-i v` (upper slit face, matching `p4Slit v`)
both satisfying `0 ≤ Re ζ` and `ζ² = chartSq b_t (b_t - airyB a Δ u)`. -/
theorem airyZeta_realBand_slitFace {a Δ u : ℝ} (ha : 0 < a) (hu0 : u ≤ 0) :
    let bt := btOf kappaStar Δ
    let x := √(bt ^ 2 + (airyScale a / (4 * a)) * (-u))
    let v := √(Real.sinh (π * x) ^ 2 - aOfBt bt) / Real.cosh (π * x)
    bt ≤ x ∧ 0 ≤ v ∧ v < 1 ∧
    airyB a Δ (u : ℂ) = (x : ℂ) ∧
    airyZeta a Δ (u : ℂ) = Complex.I * (v : ℂ) ∧
    (0 ≤ (Complex.I * (v : ℂ)).re ∧
      (Complex.I * (v : ℂ)) ^ 2 = chartSq bt ((bt : ℂ) - airyB a Δ (u : ℂ))) ∧
    (0 ≤ (-Complex.I * (v : ℂ)).re ∧
      (-Complex.I * (v : ℂ)) ^ 2 = chartSq bt ((bt : ℂ) - airyB a Δ (u : ℂ))) := by
  intro bt x v
  have hsc : 0 < airyScale a / (4 * a) := div_pos (airyScale_pos ha) (by positivity)
  have hbt0 : 0 ≤ bt := Real.sqrt_nonneg _
  have harg : 0 ≤ bt ^ 2 + (airyScale a / (4 * a)) * (-u) := by nlinarith [sq_nonneg bt]
  have hbx : bt ≤ x := by
    rw [← Real.sqrt_sq hbt0]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hx0 : 0 ≤ x := hbt0.trans hbx
  have hsh_le : Real.sinh (π * bt) ≤ Real.sinh (π * x) :=
    Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hbx Real.pi_pos.le)
  have hsh_nn : 0 ≤ Real.sinh (π * bt) := Real.sinh_nonneg_iff.2 (by positivity)
  have hdiff_nn : 0 ≤ Real.sinh (π * x) ^ 2 - aOfBt bt := by
    unfold aOfBt; nlinarith
  have hv0 : 0 ≤ v := div_nonneg (Real.sqrt_nonneg _) (Real.cosh_pos _).le
  have hv1 : v < 1 := by
    dsimp only [v]
    rw [div_lt_one (Real.cosh_pos _)]
    have hA0 : 0 ≤ aOfBt bt := by unfold aOfBt; positivity
    have hch2 : Real.cosh (π * x) ^ 2 = 1 + Real.sinh (π * x) ^ 2 := by rw [Real.cosh_sq]; ring
    have hsq : Real.sinh (π * x) ^ 2 - aOfBt bt < Real.cosh (π * x) ^ 2 := by linarith
    calc √(Real.sinh (π * x) ^ 2 - aOfBt bt) < √(Real.cosh (π * x) ^ 2) :=
          Real.sqrt_lt_sqrt hdiff_nn hsq
      _ = Real.cosh (π * x) := Real.sqrt_sq (Real.cosh_pos _).le
  have hB : airyB a Δ (u : ℂ) = (x : ℂ) := by
    unfold airyB
    have he : (bt : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * (u : ℂ) =
        ((bt ^ 2 + (airyScale a / (4 * a)) * (-u) : ℝ) : ℂ) := by push_cast; ring
    rw [he, csqrt_ofReal harg]
  have hZ : airyZeta a Δ (u : ℂ) = Complex.I * (v : ℂ) := by
    unfold airyZeta zetaB
    rw [hB]
    have hcosh : Complex.cosh (π * (x : ℂ)) = ((Real.cosh (π * x) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_cosh]
    have hnum : (aOfBt bt : ℂ) - Complex.sinh (π * (x : ℂ)) ^ 2 =
        -((Real.sinh (π * x) ^ 2 - aOfBt bt : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh, ← Complex.ofReal_pow,
        Complex.ofReal_sub, neg_sub]
    rw [hcosh, hnum]
    set r : ℝ := Real.sinh (π * x) ^ 2 - aOfBt bt with hr
    have hcs : csqrt (-(r : ℂ)) = Complex.I * ((√r : ℝ) : ℂ) := by
      rcases hdiff_nn.eq_or_lt with hr0 | hrpos
      · rw [← hr0]; simp [csqrt]
      · have hne : (-(r : ℂ)) ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith
        have harg_pi : Complex.arg (-(r : ℂ)) = π := by
          rw [← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (by linarith)]
        have hnorm : ‖-(r : ℂ)‖ = r := by
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
        rw [csqrt_eq_exp hne, Complex.log, hnorm, harg_pi]
        have he : ((Real.log r : ℂ) + (π : ℂ) * Complex.I) * (1 / 2 : ℂ) =
            ((Real.log r / 2 : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [he, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
        have hcos : Complex.cos ((π / 2 : ℝ) : ℂ) = 0 := by
          rw [← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
        have hsin : Complex.sin ((π / 2 : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
        have hexp_sqrt : Real.exp (Real.log r / 2) = √r := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hrpos]; ring_nf
        rw [hcos, hsin, hexp_sqrt]; ring
    rw [hcs]
    dsimp only [v]
    rw [Complex.ofReal_div]
    ring
  have hsq_plus : (Complex.I * (v : ℂ)) ^ 2 = chartSq bt ((bt : ℂ) - airyB a Δ (u : ℂ)) := by
    rw [← hZ]; unfold airyZeta; exact zetaB_sq_eq
  have hsq_minus : (-Complex.I * (v : ℂ)) ^ 2 = chartSq bt ((bt : ℂ) - airyB a Δ (u : ℂ)) := by
    have : (-Complex.I * (v : ℂ)) ^ 2 = (Complex.I * (v : ℂ)) ^ 2 := by ring
    rw [this, hsq_plus]
  refine ⟨hbx, hv0, hv1, hB, hZ, ⟨by simp, hsq_plus⟩, ⟨by simp, hsq_minus⟩⟩

/-! ### Guard checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.airy_cubic_coeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_cubic_coeff_eq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.airyChartEta_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyChartEta_bound

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.airyZeta_eq_sqrt_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyZeta_eq_sqrt_factor

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.airyZeta_cube_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyZeta_cube_sub_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.airyZeta_realBand_slitFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyZeta_realBand_slitFace

end FormalResearch.ModularBootstrap.Spin.SpinZ
