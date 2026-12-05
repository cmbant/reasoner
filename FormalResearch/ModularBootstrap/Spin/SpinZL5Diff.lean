module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZNuTildeIntegral
public import FormalResearch.ModularBootstrap.Spin.SpinZL4NuVShift
public import FormalResearch.ModularBootstrap.Spin.SpinZDominanceLow
public import FormalResearch.ModularBootstrap.Spin.SpinZH8Pairing
public import FormalResearch.ModularBootstrap.Spin.SpinZEqL16
public import FormalResearch.ModularBootstrap.Spin.SpinZEqL17
public import FormalResearch.ModularBootstrap.Spin.SpinZBeffBound

/-!
# SPIN-Z Part L (L8, `spinnotes:L5`(2)): the difference `ν̃_V - ν_V` and its mass bound

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.5 (`spinnotes:L5`),
part (2), the step "The positive difference `ν̃_V - ν_V` has density bounded by `CE` since
`D_0(2u) ≤ 8π²u`", giving `∫|Φ| d(ν̃_V - ν_V) = O(a^{-42})`.

Objects:
* `diffDens a E J := g(t_L) g(t_R) - ρ_V(E, J)` on the slice `E > |J|` (`t_{L,R} = (E ± J)/2`).
  Exact identity (`diffDens_eq`): `diffDens = 2 D_0(E+J) D_0(E-J) / √(E²-J²) ≥ 0`, because
  `g(t_L) g(t_R) = 2 D_a(E+J) D_a(E-J)/√(E²-J²)` and `ρ_V` is the same expression with `D_0 D_0`
  subtracted (`eq:L10`).
* `diffV a`: the measure with slice density `diffDens`, built as `nuV`; `nuTildeV_eq_add`:
  `ν̃_V = ν_V + diffV`.

Main results:
* `diffDens_le_sqrt`: `diffDens ≤ 32 π⁴ √(E²-J²)` (from `D_0(u) ≤ 4π² u`).
* `diffDens_le_lo`: on `{Y ≤ γa}`, `diffDens ≤ 1024 π⁴ a⁴ e^{-γa} ρ_B` (`eq:L14` via `narain_floor_low`).
* `diffDens_le_hi`: `diffDens ≤ 32 π² E e^{Y}/(a √(E²-J²))` (from `e^Y ≥ π² a E`).
* `spinZ_diffV_le`: for `a ≥ a₀` and `Φ ∈ SpinTestClass a`,
  `∫|Φ| d(ν̃_V - ν_V) ≤ C a^{-42} M[Φ]`, with `M[Φ] = ∫|Φ| dμ_+`.

Class: **proved, unconditional** (same hypotheses as `spinZ_eqL16_strong`, `spinZ_L0b_part1`,
`narain_floor_low`, all on master).
-/

@[expose] public section

open scoped Real ENNReal
open MeasureTheory Set Filter

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: the slice density of `ν̃_V - ν_V` -/

/-- The slice density `g(t_L) g(t_R) - ρ_V(E, J)` of `ν̃_V - ν_V` on `E > |J|`. -/
noncomputable def diffDens (a E : ℝ) (J : ℤ) : ℝ :=
  nuTildeG a ((E + (J : ℝ)) / 2) * nuTildeG a ((E - (J : ℝ)) / 2) - rhoV a E J

/-- Exact identity: `diffDens = 2 D_0(E+J) D_0(E-J) / √(E²-J²)` on `E > |J|`. -/
lemma diffDens_eq {a E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| < E) :
    diffDens a E J = 2 * (D0 (E + J) * D0 (E - J)) / Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have h1 := abs_lt.mp hEJ
  have hu : 0 < (E + (J : ℝ)) / 2 := by linarith
  have hv : 0 < (E - (J : ℝ)) / 2 := by linarith
  unfold diffDens rhoV
  rw [nuTildeG_of_pos hu, nuTildeG_of_pos hv, show 2 * ((E + (J : ℝ)) / 2) = E + J by ring,
    show 2 * ((E - (J : ℝ)) / 2) = E - J by ring, sqrt_sq_sub_sq_eq h1.1 h1.2]
  have hsu := Real.sqrt_pos.2 hu
  have hsv := Real.sqrt_pos.2 hv
  field_simp
  ring

lemma diffDens_nonneg {a E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| < E) : 0 ≤ diffDens a E J := by
  rw [diffDens_eq hEJ]
  have h1 := abs_lt.mp hEJ
  have hu : 0 ≤ E + (J : ℝ) := by linarith
  have hv : 0 ≤ E - (J : ℝ) := by linarith
  exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (D0_le hu).1 (D0_le hv).1))
    (Real.sqrt_nonneg _)

lemma E2_sub_pos' {E J : ℝ} (h : |J| < E) : 0 < E ^ 2 - J ^ 2 := by
  have h1 := abs_lt.mp h
  nlinarith [abs_nonneg J]

lemma sqrt_E2_pos' {E J : ℝ} (h : |J| < E) : 0 < Real.sqrt (E ^ 2 - J ^ 2) :=
  Real.sqrt_pos.2 (E2_sub_pos' h)

lemma sqrt_E2_mul_self {E J : ℝ} (h : |J| < E) :
    Real.sqrt (E ^ 2 - J ^ 2) * Real.sqrt (E ^ 2 - J ^ 2) = E ^ 2 - J ^ 2 :=
  Real.mul_self_sqrt (E2_sub_pos' h).le

/-- `diffDens ≤ 32 π⁴ √(E²-J²)` (from `D_0(u) ≤ 4 π² u`). -/
lemma diffDens_le_sqrt {a E : ℝ} {J : ℤ} (hEJ : |(J : ℝ)| < E) :
    diffDens a E J ≤ 32 * π ^ 4 * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have h1 := abs_lt.mp hEJ
  have hu : 0 ≤ E + (J : ℝ) := by linarith
  have hv : 0 ≤ E - (J : ℝ) := by linarith
  have hr := sqrt_E2_pos' hEJ
  have hrr := sqrt_E2_mul_self hEJ
  have hD : D0 (E + J) * D0 (E - J) ≤ (4 * π ^ 2 * (E + J)) * (4 * π ^ 2 * (E - J)) :=
    mul_le_mul (D0_le hu).2.2 (D0_le hv).2.2 (D0_le hv).1 (by positivity)
  rw [diffDens_eq hEJ, div_le_iff₀ hr]
  calc 2 * (D0 (E + J) * D0 (E - J)) ≤ 2 * ((4 * π ^ 2 * (E + J)) * (4 * π ^ 2 * (E - J))) :=
        mul_le_mul_of_nonneg_left hD (by norm_num)
    _ = 32 * π ^ 4 * (E ^ 2 - (J : ℝ) ^ 2) := by ring
    _ = 32 * π ^ 4 * (Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) := by
        rw [hrr]
    _ = 32 * π ^ 4 * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by ring

/-! ### Section 2: the low-`Y` bound (`eq:L14`, `eq:L12` type) -/

/-- On `{Y ≤ γ a}`: `diffDens ≤ 1024 π⁴ a⁴ e^{-γa} ρ_B` for every Narain-dominating `ρ_B`. -/
lemma diffDens_le_lo {a E : ℝ} (ha : 1 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| < E)
    (hY : yExp a E J ≤ gammaK * a) {ρB : ℝ → ℤ → ℝ} (hd : NarainDominates a ρB) :
    diffDens a E J ≤ 1024 * π ^ 4 * a ^ 4 * Real.exp (-(gammaK * a)) * ρB E J := by
  have hfl := narain_floor_low ha hEJ hY hd
  have hEθ := E_le_theta ha hEJ hY
  have hE0 : 0 < E := lt_of_le_of_lt (abs_nonneg _) hEJ
  have hθ0 : 0 < thetaF E J := thetaF_pos hE0
  have hθ1 : thetaF E J ≤ 1 := thetaF_le_one E J
  have hr := sqrt_E2_pos' hEJ
  have hrr := sqrt_E2_mul_self hEJ
  have hD := diffDens_le_sqrt (a := a) hEJ
  have ha0 : 0 < a := by linarith
  have hlam : lamA a = Real.exp (gammaK * a) * Real.exp (gammaK * a) := by
    unfold lamA; rw [← Real.exp_add]; ring_nf
  have hexp : Real.exp (-(gammaK * a)) * Real.exp (gammaK * a) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp1 : 1 ≤ Real.exp (gammaK * a) := Real.one_le_exp (mul_nonneg gammaK_pos.le ha0.le)
  set θ := thetaF E J with hθ
  set r := Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) with hr_def
  set ρ := ρB E J with hρ
  set K := 1024 * π ^ 4 * a ^ 4 * Real.exp (-(gammaK * a)) with hK
  -- `K ρ r ≥ 32 π⁴ a² θ e^{γa}` from the floor
  have hKfl : 32 * π ^ 4 * a ^ 2 * θ * Real.exp (gammaK * a) ≤ K * (ρ * r) := by
    have h2 : K * (θ * lamA a / (32 * a ^ 2)) ≤ K * (ρ * r) := mul_le_mul_of_nonneg_left hfl (by positivity)
    have h3 : K * (θ * lamA a / (32 * a ^ 2)) = 32 * π ^ 4 * a ^ 2 * θ * Real.exp (gammaK * a) := by
      rw [hK, hlam]
      have : (1024 * π ^ 4 * a ^ 4 * Real.exp (-(gammaK * a))) * (θ * (Real.exp (gammaK * a) * Real.exp (gammaK * a)) / (32 * a ^ 2))
          = 32 * π ^ 4 * a ^ 2 * θ * (Real.exp (-(gammaK * a)) * Real.exp (gammaK * a)) * Real.exp (gammaK * a) := by
        field_simp
        ring
      rw [this, hexp, mul_one]
    linarith
  -- `r² ≤ a² θ ≤ a² θ e^{γa}`
  have hr2 : r * r ≤ a ^ 2 * θ * Real.exp (gammaK * a) := by
    have hE_sq : E ^ 2 - (J : ℝ) ^ 2 ≤ (a * θ) ^ 2 := by
      have : E ^ 2 ≤ (a * θ) ^ 2 := by
        exact pow_le_pow_left₀ hE0.le hEθ 2
      nlinarith [sq_nonneg (J : ℝ)]
    have hθθ : θ * θ ≤ θ := by nlinarith
    calc r * r = E ^ 2 - (J : ℝ) ^ 2 := hrr
      _ ≤ (a * θ) ^ 2 := hE_sq
      _ = a ^ 2 * (θ * θ) := by ring
      _ ≤ a ^ 2 * θ := mul_le_mul_of_nonneg_left hθθ (by positivity)
      _ ≤ a ^ 2 * θ * Real.exp (gammaK * a) := by
          have : 0 ≤ a ^ 2 * θ := by positivity
          nlinarith
  -- `32 π⁴ r · r ≤ K ρ r`, hence `32 π⁴ r ≤ K ρ`
  have hkey : 32 * π ^ 4 * r * r ≤ K * ρ * r := by
    have : 32 * π ^ 4 * r * r ≤ 32 * π ^ 4 * (a ^ 2 * θ * Real.exp (gammaK * a)) := by
      rw [mul_assoc (32 * π ^ 4)]
      exact mul_le_mul_of_nonneg_left hr2 (by positivity)
    have h5 : 32 * π ^ 4 * (a ^ 2 * θ * Real.exp (gammaK * a)) ≤ K * (ρ * r) := by
      have := hKfl; nlinarith
    calc 32 * π ^ 4 * r * r ≤ _ := this
      _ ≤ K * (ρ * r) := h5
      _ = K * ρ * r := by ring
  have hdiff : 32 * π ^ 4 * r ≤ K * ρ := by
    have : (32 * π ^ 4 * r) * r ≤ (K * ρ) * r := by linarith [hkey]
    exact le_of_mul_le_mul_right this hr
  exact hD.trans hdiff

/-! ### Section 3: the high-`Y` bound -/

/-- `π² a E ≤ e^{Y}` with `Y = yExp a E J`, `E > |J|`, `a ≥ 1`. -/
lemma pi_sq_mul_le_exp_yExp {a E : ℝ} (ha : 1 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| < E) :
    π ^ 2 * a * E ≤ Real.exp (yExp a E J) := by
  have h1 := abs_lt.mp hEJ
  have hu : 0 ≤ (E + (J : ℝ)) / 2 := by linarith
  have hv : 0 ≤ (E - (J : ℝ)) / 2 := by linarith
  have hE0 : 0 ≤ E := by linarith
  have ha0 : 0 ≤ a := by linarith
  set p := Real.sqrt ((E + (J : ℝ)) / 2) with hp
  set q := Real.sqrt ((E - (J : ℝ)) / 2) with hq
  have hp2 : p ^ 2 = (E + (J : ℝ)) / 2 := Real.sq_sqrt hu
  have hq2 : q ^ 2 = (E - (J : ℝ)) / 2 := Real.sq_sqrt hv
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hs : Real.sqrt E ≤ p + q := by
    have hsE : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE0
    have hs0 : 0 ≤ Real.sqrt E := Real.sqrt_nonneg _
    nlinarith [mul_nonneg hp0 hq0]
  have hY : π * Real.sqrt (2 * a * E) ≤ yExp a E J := by
    unfold yExp
    have e1 : Real.sqrt (2 * a * E) = Real.sqrt (2 * a) * Real.sqrt E := by
      rw [← Real.sqrt_mul (by positivity)]
    have e2 : Real.sqrt (2 * a * ((E + (J : ℝ)) / 2)) = Real.sqrt (2 * a) * p := by
      rw [hp, ← Real.sqrt_mul (by positivity)]
    have e3 : Real.sqrt (2 * a * ((E - (J : ℝ)) / 2)) = Real.sqrt (2 * a) * q := by
      rw [hq, ← Real.sqrt_mul (by positivity)]
    rw [e1, e2, e3]
    have hsa : 0 ≤ Real.sqrt (2 * a) := Real.sqrt_nonneg _
    have hpi : 0 ≤ π := Real.pi_pos.le
    nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hpi hsa)]
  set Y := yExp a E J with hYdef
  have hY0 : 0 ≤ π * Real.sqrt (2 * a * E) := by positivity
  have hsq : (π * Real.sqrt (2 * a * E)) ^ 2 = π ^ 2 * (2 * a * E) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hYsq : π ^ 2 * (2 * a * E) ≤ Y ^ 2 := by
    rw [← hsq]; exact pow_le_pow_left₀ hY0 hY 2
  have hquad := Real.quadratic_le_exp_of_nonneg (hY0.trans hY)
  nlinarith [hYsq, hquad]

/-- `diffDens ≤ 32 π² E e^{Y} / (a √(E²-J²))` on `E > |J|`, `a ≥ 1`. -/
lemma diffDens_le_hi {a E : ℝ} (ha : 1 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| < E) :
    diffDens a E J ≤ 32 * π ^ 2 * (E * Real.exp (yExp a E J)) / (a * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) := by
  have hr := sqrt_E2_pos' hEJ
  have hE0 : 0 < E := lt_of_le_of_lt (abs_nonneg _) hEJ
  have ha0 : 0 < a := by linarith
  have hpi : 0 < π := Real.pi_pos
  have hD : 2 * (D0 (E + J) * D0 (E - J)) ≤ 32 * π ^ 4 * E ^ 2 := by
    have h1 := abs_lt.mp hEJ
    have hu : 0 ≤ E + (J : ℝ) := by linarith
    have hv : 0 ≤ E - (J : ℝ) := by linarith
    have hD' : D0 (E + J) * D0 (E - J) ≤ (4 * π ^ 2 * (E + J)) * (4 * π ^ 2 * (E - J)) :=
      mul_le_mul (D0_le hu).2.2 (D0_le hv).2.2 (D0_le hv).1 (by positivity)
    have hle : E ^ 2 - (J : ℝ) ^ 2 ≤ E ^ 2 := by nlinarith [sq_nonneg (J : ℝ)]
    calc 2 * (D0 (E + J) * D0 (E - J)) ≤ 2 * ((4 * π ^ 2 * (E + J)) * (4 * π ^ 2 * (E - J))) :=
          mul_le_mul_of_nonneg_left hD' (by norm_num)
      _ = 32 * π ^ 4 * (E ^ 2 - (J : ℝ) ^ 2) := by ring
      _ ≤ 32 * π ^ 4 * E ^ 2 := mul_le_mul_of_nonneg_left hle (by positivity)
  have hE_exp := pi_sq_mul_le_exp_yExp ha hEJ
  rw [diffDens_eq hEJ, div_le_div_iff₀ hr (by positivity)]
  have hr' : 0 ≤ Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := hr.le
  have hkey : π ^ 2 * a * E ^ 2 ≤ E * Real.exp (yExp a E J) := by
    nlinarith [mul_le_mul_of_nonneg_left hE_exp hE0.le]
  have h2 : 2 * (D0 (E + J) * D0 (E - J)) * a ≤ 32 * π ^ 2 * (E * Real.exp (yExp a E J)) := by
    calc 2 * (D0 (E + J) * D0 (E - J)) * a ≤ 32 * π ^ 4 * E ^ 2 * a :=
          mul_le_mul_of_nonneg_right hD ha0.le
      _ = 32 * π ^ 2 * (π ^ 2 * a * E ^ 2) := by ring
      _ ≤ 32 * π ^ 2 * (E * Real.exp (yExp a E J)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right h2 hr']

/-- Pointwise high-`Y` (`gammaK * a < yExp a E J`) decay bound for `E > |J|`, `a ≥ 100`. -/
lemma diff_highY_factor_le {a E : ℝ} (ha : 100 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| < E)
    (hY : gammaK * a < yExp a E J) :
    (E / √(E ^ 2 - (J : ℝ) ^ 2)) * (Real.exp (-1.958 * yExp a E J) * Real.exp (yExp a E J)) ≤
      Real.exp (-0.8 * a) *
        ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|)) *
          Real.exp (-(1 / 2) * √|(J : ℝ)|)) := by
  have ha0 : 0 < a := by linarith
  set Y : ℝ := yExp a E J with hY_def
  set u : ℝ := E - |(J : ℝ)| with hu_def
  have hu_pos : 0 < u := by linarith
  have hE_pos : 0 < E := lt_of_le_of_lt (abs_nonneg _) hEJ
  have hE2J2 : E ^ 2 - (J : ℝ) ^ 2 = u * (u + 2 * |(J : ℝ)|) := by
    rw [hu_def, ← sq_abs (J : ℝ)]; ring
  have hfac_ratio : E / √(E ^ 2 - (J : ℝ) ^ 2) ≤ √E / √u := by
    rw [hE2J2, Real.sqrt_mul hu_pos.le]
    have hu2J : 0 < u + 2 * |(J : ℝ)| := by linarith [abs_nonneg (J : ℝ)]
    rw [div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hu_pos) (Real.sqrt_pos.mpr hu2J))
      (Real.sqrt_pos.mpr hu_pos)]
    have h1 : E ≤ √E * √(u + 2 * |(J : ℝ)|) := by
      calc E = √(E ^ 2) := (Real.sqrt_sq hE_pos.le).symm
        _ ≤ √(E * (u + 2 * |(J : ℝ)|)) :=
            Real.sqrt_le_sqrt (by rw [hu_def]; nlinarith [abs_nonneg (J : ℝ)])
        _ = √E * √(u + 2 * |(J : ℝ)|) := Real.sqrt_mul hE_pos.le _
    have hsu : 0 < √u := Real.sqrt_pos.mpr hu_pos
    nlinarith
  have hY_ge_E : π * √(2 * a * E) ≤ Y := by
    rw [hY_def, yExp_eq ha0.le]
    have hsq : √(2 * E) ≤ √(E + (J : ℝ)) + √(E - (J : ℝ)) := by
      have h1 : 0 ≤ E + (J : ℝ) := by linarith [(abs_le.mp hEJ.le).1]
      have h2 : 0 ≤ E - (J : ℝ) := by linarith [(abs_le.mp hEJ.le).2]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ √(E + (J : ℝ)) + √(E - (J : ℝ)))]
      refine Real.sqrt_le_sqrt ?_
      rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
      nlinarith [Real.sqrt_nonneg (E + (J : ℝ)), Real.sqrt_nonneg (E - (J : ℝ))]
    have hEq : √(2 * a * E) = √a * √(2 * E) := by
      rw [show 2 * a * E = a * (2 * E) by ring, Real.sqrt_mul ha0.le]
    rw [hEq]
    have hpa : 0 ≤ π * √a := by positivity
    nlinarith
  have h005Y : 2 * √E ≤ 0.05 * Y := by
    have hsq2a : (14 : ℝ) ≤ √(2 * a) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hcoef : (2 : ℝ) ≤ 0.05 * π * √(2 * a) := by nlinarith [Real.pi_gt_three]
    have hEq : √(2 * a * E) = √(2 * a) * √E := Real.sqrt_mul (by positivity) E
    calc 2 * √E ≤ (0.05 * π * √(2 * a)) * √E := mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg E)
      _ = 0.05 * (π * √(2 * a * E)) := by rw [hEq]; ring
      _ ≤ 0.05 * Y := by linarith
  have h0908Y : 0.8 * a ≤ 0.908 * Y := by
    have hg : (9 : ℝ) / 10 < gammaK := gammaK_gt
    nlinarith
  have hsqE_split : (1 / 2 : ℝ) * √u + (1 / 2 : ℝ) * √|(J : ℝ)| ≤ √E := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * √u + (1 / 2 : ℝ) * √|(J : ℝ)|)]
    refine Real.sqrt_le_sqrt ?_
    have hcs : (√u + √|(J : ℝ)|) ^ 2 ≤ 2 * (√u ^ 2 + √|(J : ℝ)| ^ 2) := by
      nlinarith [sq_nonneg (√u - √|(J : ℝ)|)]
    rw [Real.sq_sqrt hu_pos.le, Real.sq_sqrt (abs_nonneg _)] at hcs
    rw [hu_def] at hcs
    nlinarith
  have hsqE_exp : √E * Real.exp (-√E) ≤ 1 := by
    have h := Real.add_one_le_exp (√E)
    have hinv : Real.exp (-√E) = (Real.exp (√E))⁻¹ := Real.exp_neg _
    rw [hinv, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  have hexp_comb : Real.exp (-1.958 * Y) * Real.exp Y ≤
      Real.exp (-0.8 * a) * Real.exp (-√E) * Real.exp (-(1 / 2) * √u) *
        Real.exp (-(1 / 2) * √|(J : ℝ)|) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith [h0908Y, h005Y, hsqE_split]
  calc (E / √(E ^ 2 - (J : ℝ) ^ 2)) * (Real.exp (-1.958 * Y) * Real.exp Y)
      ≤ (√E / √u) * (Real.exp (-0.8 * a) * Real.exp (-√E) *
          Real.exp (-(1 / 2) * √u) * Real.exp (-(1 / 2) * √|(J : ℝ)|)) :=
        mul_le_mul hfac_ratio hexp_comb (by positivity) (by positivity)
    _ = (√E * Real.exp (-√E)) *
          (Real.exp (-0.8 * a) * ((1 / √u) * Real.exp (-(1 / 2) * √u) * Real.exp (-(1 / 2) * √|(J : ℝ)|))) := by
        ring
    _ ≤ 1 * (Real.exp (-0.8 * a) * ((1 / √u) * Real.exp (-(1 / 2) * √u) * Real.exp (-(1 / 2) * √|(J : ℝ)|))) :=
        mul_le_mul_of_nonneg_right hsqE_exp (by positivity)
    _ = _ := one_mul _


/-! ### Section 4: the measure `ν̃_V - ν_V` as a slice measure -/

/-- The spin-`J` slice of `ν̃_V - ν_V`: `dE` on `E > |J|` with density `diffDens`. -/
noncomputable def diffSlice (a : ℝ) (J : ℤ) : Measure ℝ :=
  (volume.restrict (Ioi |(J : ℝ)|)).withDensity (fun E => ENNReal.ofReal (diffDens a E J))

/-- The positive measure `ν̃_V - ν_V` on the integer-spin cone (built as `nuV`). -/
noncomputable def diffV (a : ℝ) : Measure (ℝ × ℝ) :=
  Measure.sum (fun J : ℤ => (diffSlice a J).map (sliceMap J))

lemma measurable_diffDens_slice (a : ℝ) (J : ℤ) :
    Measurable (fun E : ℝ => ENNReal.ofReal (diffDens a E J)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold diffDens
  refine Measurable.sub ?_ (measurable_rhoV a J)
  exact ((measurable_nuTildeG a).comp (by fun_prop)).mul ((measurable_nuTildeG a).comp (by fun_prop))

/-- Slice formula for `diffV` on measurable nonnegative functions (as `lintegral_nuV`). -/
theorem lintegral_diffV (a : ℝ) {f : ℝ × ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ p, f p ∂(diffV a) =
      ∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|,
        f (sliceMap J E) * ENNReal.ofReal (diffDens a E J) := by
  unfold diffV
  rw [lintegral_sum_measure]
  congr 1
  ext J
  rw [lintegral_map hf (measurable_sliceMap J)]
  unfold diffSlice
  rw [lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi |(J : ℝ)|))
      (measurable_diffDens_slice a J) (g := fun E => f (sliceMap J E))
      (hf.comp (measurable_sliceMap J))]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun E _ => ?_)
  simp [mul_comm]

/-- `ν̃_V = ν_V + (ν̃_V - ν_V)`: the slice densities satisfy `g g = ρ_V + diffDens` on `E > |J|`. -/
theorem nuTildeV_eq_add {a : ℝ} (ha : 2 ≤ a) : nuTildeV a = nuV a + diffV a := by
  ext s hs
  have hm : Measurable (s.indicator (1 : ℝ × ℝ → ENNReal)) := measurable_const.indicator hs
  rw [add_apply, ← lintegral_indicator_one (μ := nuTildeV a) hs,
    ← lintegral_indicator_one (μ := nuV a) hs, ← lintegral_indicator_one (μ := diffV a) hs,
    lintegral_nuTildeV a hm, lintegral_nuV a hm, lintegral_diffV a hm, ← tsum_add]
  refine tsum_congr fun J => ?_
  have hmeas1 : Measurable (fun E : ℝ => s.indicator (1 : ℝ × ℝ → ENNReal) (sliceMap J E) *
      ENNReal.ofReal (rhoV a E J)) :=
    ((hm.comp (measurable_sliceMap J))).mul (measurable_nuVDens a J)
  show ∫⁻ E in Ioi |(J : ℝ)|, s.indicator (1 : ℝ × ℝ → ENNReal) (sliceMap J E) *
      ENNReal.ofReal (nuTildeDens a (sliceMap J E)) =
    (∫⁻ E in Ioi |(J : ℝ)|, s.indicator (1 : ℝ × ℝ → ENNReal) (sliceMap J E) *
      ENNReal.ofReal (rhoV a E J)) +
    ∫⁻ E in Ioi |(J : ℝ)|, s.indicator (1 : ℝ × ℝ → ENNReal) (sliceMap J E) *
      ENNReal.ofReal (diffDens a E J)
  rw [← lintegral_add_left hmeas1]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun E hE => ?_)
  have hE' : |(J : ℝ)| < E := hE
  have hsplit : nuTildeDens a (sliceMap J E) = rhoV a E J + diffDens a E J := by
    unfold diffDens nuTildeDens sliceMap; ring
  have hρ : 0 ≤ rhoV a E J := (rhoV_pos ha hE').le
  have hd : 0 ≤ diffDens a E J := diffDens_nonneg hE'
  show s.indicator (1 : ℝ × ℝ → ENNReal) (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E)) =
    s.indicator (1 : ℝ × ℝ → ENNReal) (sliceMap J E) * ENNReal.ofReal (rhoV a E J) +
      s.indicator (1 : ℝ × ℝ → ENNReal) (sliceMap J E) * ENNReal.ofReal (diffDens a E J)
  rw [← mul_add, hsplit, ENNReal.ofReal_add hρ hd]

/-! ### Section 5: the `ν̃_V - ν_V` mass bound (`eq:L28` difference step) -/

/-- Decay: `a^k e^{-c a} ≤ c^{-k}` for `a` large (used for the `a^{-42}` bound). -/
lemma exp_decay_pow (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, ∀ a : ℝ, A ≤ a → a ^ k * Real.exp (-(c * a)) ≤ 1 / c ^ k := by
  have ht : Tendsto (fun a : ℝ => (c * a) ^ k * Real.exp (-(c * a))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.const_mul_atTop hc)
  obtain ⟨A, hA⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds one_pos))
  refine ⟨max A 0, fun a ha => ?_⟩
  have h1 := hA a (le_of_max_le_left ha)
  have hpow : 0 < c ^ k := pow_pos hc k
  have hc1 : (c * a) ^ k * Real.exp (-(c * a)) = c ^ k * (a ^ k * Real.exp (-(c * a))) := by
    rw [mul_pow]; ring
  rw [hc1] at h1
  rw [le_div_iff₀ hpow]
  nlinarith [h1]


/-- The bound `∫|Φ| d(ν̃_V - ν_V) ≤ C a^{-42} M[Φ]` (`eq:L28` difference step, `spinnotes:L5`(2)),
for `a ≥ a₀` and `Φ ∈ SpinTestClass a`, with `M[Φ] = ∫|Φ| dμ_+`. -/
theorem spinZ_diffV_le : ∃ C a₀ : ℝ, 0 < C ∧ 100 ≤ a₀ ∧ ∀ a : ℝ, a₀ ≤ a →
    ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∫⁻ p, ENNReal.ofReal |spinEvalT Φ p| ∂(diffV a) ≤
        ENNReal.ofReal (C * (a ^ 42)⁻¹ * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
  obtain ⟨C3, hC3, hL16⟩ := spinZ_eqL16_strong
  have hγ : 0 < gammaK := gammaK_pos
  obtain ⟨A1, hA1⟩ := exp_decay_pow 46 hγ
  obtain ⟨A2, hA2⟩ := exp_decay_pow 43 (c := (0.8 : ℝ)) (by norm_num)
  set C : ℝ := 2048 * π ^ 4 / gammaK ^ 46 + 6152 * C3 * (32 * π ^ 2) / (0.8 : ℝ) ^ 43 with hC
  have hCpos : 0 < C := by
    rw [hC]; have : 0 < π := Real.pi_pos
    have h1 : 0 < 2048 * π ^ 4 / gammaK ^ 46 := by positivity
    have h2 : 0 < 6152 * C3 * (32 * π ^ 2) / (0.8 : ℝ) ^ 43 := by positivity
    linarith
  refine ⟨C, max (max 100 A1) A2, hCpos, le_max_of_le_left (le_max_left _ _), fun a ha Φ hΦ => ?_⟩
  have ha100 : 100 ≤ a := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ha)
  have hA1a : A1 ≤ a := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ha)
  have hA2a : A2 ≤ a := le_trans (le_max_right _ _) ha
  have ha1 : (1 : ℝ) ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have ha2 : (2 : ℝ) ≤ a := by linarith
  obtain ⟨_, _, hL0b⟩ := spinZ_L0b_part1 ha2
  have hmu_abs_int : Integrable (fun p : ℝ × ℝ => |spinEvalT Φ p|) (muPlus a) := (hL0b hΦ).2.1
  have hEval_cont : Continuous (spinEvalT Φ) := continuous_spinEvalT hΦ
  set f : ℝ × ℝ → ENNReal := fun p => ENNReal.ofReal |spinEvalT Φ p| with hf_def
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp (measurable_abs.comp hEval_cont.measurable)
  set μM : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hμM_def
  have hμM_nn : 0 ≤ μM := integral_nonneg fun _ => abs_nonneg _
  have hμ_lin : ∫⁻ p, f p ∂(muPlus a) = ENNReal.ofReal μM :=
    (ofReal_integral_eq_lintegral_ofReal hmu_abs_int
      (Eventually.of_forall fun _ => abs_nonneg _)).symm
  obtain ⟨ρB, hρB_nn, hρB_meas, hd, hρB_le⟩ := exists_measurable_narainDominates a
  set Klo : ℝ := 1024 * π ^ 4 * a ^ 4 * Real.exp (-(gammaK * a)) with hKlo_def
  have hKlo_nn : 0 ≤ Klo := by rw [hKlo_def]; positivity
  set Khi : ℝ := C3 * (32 * π ^ 2) * a * Real.exp (-0.8 * a) * μM with hKhi_def
  have hKhi_nn : 0 ≤ Khi := by rw [hKhi_def]; have := Real.exp_pos (-0.8 * a); positivity
  have hpt : ∀ (J : ℤ) {E : ℝ}, |(J : ℝ)| < E →
      f (sliceMap J E) * ENNReal.ofReal (diffDens a E J) ≤
        ENNReal.ofReal Klo * (f (sliceMap J E) * ENNReal.ofReal (ρB E J)) +
        ENNReal.ofReal Khi *
          (ENNReal.ofReal ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|))) *
            ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|))) := by
    intro J E hEJ
    by_cases hY : yExp a E J ≤ gammaK * a
    · -- Low-`Y` region: `diffDens ≤ Klo ρ_B`
      refine le_trans ?_ le_self_add
      have hlo := diffDens_le_lo ha1 hEJ hY hd
      have hdiff : ENNReal.ofReal (diffDens a E J) ≤ ENNReal.ofReal Klo * ENNReal.ofReal (ρB E J) := by
        rw [← ENNReal.ofReal_mul hKlo_nn]
        exact ENNReal.ofReal_le_ofReal (by rw [hKlo_def]; exact hlo)
      calc f (sliceMap J E) * ENNReal.ofReal (diffDens a E J)
          ≤ f (sliceMap J E) * (ENNReal.ofReal Klo * ENNReal.ofReal (ρB E J)) := by gcongr
        _ = ENNReal.ofReal Klo * (f (sliceMap J E) * ENNReal.ofReal (ρB E J)) := by ring
    · -- High-`Y` region: `|Φ| ≤ eq:L16` and `diffDens ≤ 32 π² E e^Y /(a r)`
      push Not at hY
      refine le_trans ?_ le_add_self
      have hmem : sliceMap J E ∈ narOmega := sliceMap_mem_narOmega hEJ
      have h16 := hL16 ha100 hΦ hmem
      have hY_eq1 : π * √(2 * a * (sliceMap J E).1) + π * √(2 * a * (sliceMap J E).2) =
          yExp a E J := rfl
      rw [hY_eq1] at h16
      have hdiffhi := diffDens_le_hi ha1 hEJ
      have hinner := diff_highY_factor_le ha100 hEJ hY
      have hreal : |spinEvalT Φ (sliceMap J E)| * diffDens a E J ≤
          Khi * ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|)) *
            Real.exp (-(1 / 2) * √|(J : ℝ)|)) := by
        have hA0 : 0 ≤ C3 * a ^ 2 * Real.exp (-1.958 * yExp a E J) * μM :=
          mul_nonneg (mul_nonneg (mul_nonneg hC3.le (by positivity)) (Real.exp_pos _).le) hμM_nn
        have hmul := mul_le_mul h16 hdiffhi (diffDens_nonneg hEJ) hA0
        have hfac : C3 * a ^ 2 * Real.exp (-1.958 * yExp a E J) * μM *
            (32 * π ^ 2 * (E * Real.exp (yExp a E J)) / (a * √(E ^ 2 - (J : ℝ) ^ 2))) =
            (C3 * (32 * π ^ 2) * a * μM) *
              ((E / √(E ^ 2 - (J : ℝ) ^ 2)) * (Real.exp (-1.958 * yExp a E J) * Real.exp (yExp a E J))) := by
          field_simp
        have hstep : (C3 * (32 * π ^ 2) * a * μM) *
              ((E / √(E ^ 2 - (J : ℝ) ^ 2)) * (Real.exp (-1.958 * yExp a E J) * Real.exp (yExp a E J))) ≤
            (C3 * (32 * π ^ 2) * a * μM) * (Real.exp (-0.8 * a) *
              ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|)) *
                Real.exp (-(1 / 2) * √|(J : ℝ)|))) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
        calc |spinEvalT Φ (sliceMap J E)| * diffDens a E J
            ≤ C3 * a ^ 2 * Real.exp (-1.958 * yExp a E J) * μM *
                (32 * π ^ 2 * (E * Real.exp (yExp a E J)) / (a * √(E ^ 2 - (J : ℝ) ^ 2))) := hmul
          _ = (C3 * (32 * π ^ 2) * a * μM) *
              ((E / √(E ^ 2 - (J : ℝ) ^ 2)) * (Real.exp (-1.958 * yExp a E J) * Real.exp (yExp a E J))) := hfac
          _ ≤ _ := hstep
          _ = Khi * ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|)) *
                Real.exp (-(1 / 2) * √|(J : ℝ)|)) := by
              rw [hKhi_def]; ring
      have hfac1 : 0 ≤ (1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|)) := by positivity
      have hc0 : 0 ≤ Real.exp (-(1 / 2) * √|(J : ℝ)|) := (Real.exp_pos _).le
      have e1 : ENNReal.ofReal |spinEvalT Φ (sliceMap J E)| * ENNReal.ofReal (diffDens a E J) =
          ENNReal.ofReal (|spinEvalT Φ (sliceMap J E)| * diffDens a E J) :=
        (ENNReal.ofReal_mul (abs_nonneg _)).symm
      have e2 : ENNReal.ofReal ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|))) *
          ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|)) =
          ENNReal.ofReal ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|)) *
            Real.exp (-(1 / 2) * √|(J : ℝ)|)) := (ENNReal.ofReal_mul hfac1).symm
      have e3 : ENNReal.ofReal Khi * ENNReal.ofReal ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|)) *
            Real.exp (-(1 / 2) * √|(J : ℝ)|)) =
          ENNReal.ofReal (Khi * ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|)) *
            Real.exp (-(1 / 2) * √|(J : ℝ)|))) := (ENNReal.ofReal_mul hKhi_nn).symm
      rw [e1, e2, e3]
      exact ENNReal.ofReal_le_ofReal hreal
  -- Integrate each slice (`htrans`: `∫_{E > |J|} (1/√(E-|J|)) e^{-√(E-|J|)/2} dE = 4`)
  have hrow : ∀ J : ℤ,
      (∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (diffDens a E J)) ≤
        ENNReal.ofReal Klo * (∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J)) +
        ENNReal.ofReal (Khi * 4) * ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|)) := by
    intro J
    have hm_lo : Measurable (fun E : ℝ => ENNReal.ofReal Klo * (f (sliceMap J E) * ENNReal.ofReal (ρB E J))) :=
      measurable_const.mul ((hf_meas.comp (measurable_sliceMap J)).mul (hρB_meas J))
    have hstep : (∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (diffDens a E J)) ≤
        (∫⁻ E in Ioi |(J : ℝ)|, ENNReal.ofReal Klo * (f (sliceMap J E) * ENNReal.ofReal (ρB E J))) +
        ∫⁻ E in Ioi |(J : ℝ)|, ENNReal.ofReal Khi *
          (ENNReal.ofReal ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|))) *
            ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|))) := by
      rw [← lintegral_add_left hm_lo]
      exact setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun E hE => hpt J hE)
    refine hstep.trans (add_le_add ?_ ?_)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have htrans : (∫⁻ E in Ioi |(J : ℝ)|,
            ENNReal.ofReal ((1 / √(E - |(J : ℝ)|)) * Real.exp (-(1 / 2) * √(E - |(J : ℝ)|)))) =
          ENNReal.ofReal 4 := by
        have himg : (fun u : ℝ => u + |(J : ℝ)|) '' Ioi (0 : ℝ) = Ioi |(J : ℝ)| := by
          ext E; simp only [mem_image, mem_Ioi]
          constructor
          · rintro ⟨u, hu, rfl⟩; linarith
          · intro hE; exact ⟨E - |(J : ℝ)|, by linarith, by ring⟩
        have hderiv : ∀ u ∈ Ioi (0 : ℝ),
            HasDerivWithinAt (fun t : ℝ => t + |(J : ℝ)|) 1 (Ioi 0) u :=
          fun u _ => ((hasDerivAt_id u).add_const |(J : ℝ)|).hasDerivWithinAt
        have hinj : InjOn (fun u : ℝ => u + |(J : ℝ)|) (Ioi 0) := fun x _ y _ h => by linarith
        rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
        simp only [abs_one, ENNReal.ofReal_one, one_mul, add_sub_cancel_right]
        exact lintegral_Ioi_inv_sqrt_mul_exp
      rw [htrans, ← mul_assoc, ← ENNReal.ofReal_mul hKhi_nn]
  -- Sum over `J : ℤ`
  have hsum_lo : ENNReal.ofReal Klo *
      (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J)) ≤
      ENNReal.ofReal (Klo * (2 * μM)) := by
    have hB := tsum_lintegral_rhoB_le ha0 hρB_meas hρB_le hf_meas
    have hBeff_le : ∫⁻ p, f p ∂(narainBeff a) ≤ ∫⁻ p, f p ∂(muPlus a) := by
      unfold muPlus; rw [lintegral_add_measure]; exact le_add_self
    calc ENNReal.ofReal Klo *
            (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J))
        ≤ ENNReal.ofReal Klo * (2 * ∫⁻ p, f p ∂(muPlus a)) := by
          gcongr
          exact hB.trans (by gcongr)
      _ = ENNReal.ofReal Klo * (2 * ENNReal.ofReal μM) := by rw [hμ_lin]
      _ = ENNReal.ofReal (Klo * (2 * μM)) := by
          rw [ENNReal.ofReal_mul hKlo_nn, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hsum_hi : ENNReal.ofReal (Khi * 4) *
      (∑' J : ℤ, ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|))) ≤
      ENNReal.ofReal (Khi * 4 * 1538) := by
    calc ENNReal.ofReal (Khi * 4) *
            (∑' J : ℤ, ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|)))
        ≤ ENNReal.ofReal (Khi * 4) * ENNReal.ofReal 1538 := by
          gcongr
          exact tsum_int_exp_neg_half_sqrt_le
      _ = ENNReal.ofReal (Khi * 4 * 1538) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  have htot : ∫⁻ p, f p ∂(diffV a) ≤ ENNReal.ofReal (Klo * (2 * μM)) + ENNReal.ofReal (Khi * 4 * 1538) := by
    rw [lintegral_diffV a hf_meas]
    calc (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (diffDens a E J))
        ≤ ∑' J : ℤ, (ENNReal.ofReal Klo *
              (∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J)) +
            ENNReal.ofReal (Khi * 4) * ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|))) :=
          tsum_le_tsum hrow
      _ = ENNReal.ofReal Klo *
              (∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)|, f (sliceMap J E) * ENNReal.ofReal (ρB E J)) +
            ENNReal.ofReal (Khi * 4) *
              (∑' J : ℤ, ENNReal.ofReal (Real.exp (-(1 / 2) * √|(J : ℝ)|))) := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ _ := add_le_add hsum_lo hsum_hi
  -- Real bound: the coefficient of `μM` is `≤ C a^{-42}`
  have hA1' : a ^ 46 * Real.exp (-(gammaK * a)) ≤ 1 / gammaK ^ 46 := hA1 a hA1a
  have hA2' : a ^ 43 * Real.exp (-(0.8 * a)) ≤ 1 / (0.8 : ℝ) ^ 43 := hA2 a hA2a
  have hexp08 : Real.exp (-0.8 * a) = Real.exp (-(0.8 * a)) := by congr 1; ring
  have ha42 : a ^ 42 ≠ 0 := pow_ne_zero _ ha0.ne'
  have hKlo_le : Klo ≤ 1024 * π ^ 4 / gammaK ^ 46 * (a ^ 42)⁻¹ := by
    have e : Klo = 1024 * π ^ 4 * (a ^ 42)⁻¹ * (a ^ 46 * Real.exp (-(gammaK * a))) := by
      rw [hKlo_def]; field_simp
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hA1' (by positivity : (0 : ℝ) ≤ 1024 * π ^ 4 * (a ^ 42)⁻¹)
    calc 1024 * π ^ 4 * (a ^ 42)⁻¹ * (a ^ 46 * Real.exp (-(gammaK * a)))
        ≤ 1024 * π ^ 4 * (a ^ 42)⁻¹ * (1 / gammaK ^ 46) := h1
      _ = 1024 * π ^ 4 / gammaK ^ 46 * (a ^ 42)⁻¹ := by ring
  have hKhi_le : C3 * (32 * π ^ 2) * a * Real.exp (-0.8 * a) ≤
      C3 * (32 * π ^ 2) / (0.8 : ℝ) ^ 43 * (a ^ 42)⁻¹ := by
    have e : C3 * (32 * π ^ 2) * a * Real.exp (-0.8 * a) =
        C3 * (32 * π ^ 2) * (a ^ 42)⁻¹ * (a ^ 43 * Real.exp (-(0.8 * a))) := by
      rw [hexp08]; field_simp
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hA2' (by positivity : (0 : ℝ) ≤ C3 * (32 * π ^ 2) * (a ^ 42)⁻¹)
    calc C3 * (32 * π ^ 2) * (a ^ 42)⁻¹ * (a ^ 43 * Real.exp (-(0.8 * a)))
        ≤ C3 * (32 * π ^ 2) * (a ^ 42)⁻¹ * (1 / (0.8 : ℝ) ^ 43) := h1
      _ = C3 * (32 * π ^ 2) / (0.8 : ℝ) ^ 43 * (a ^ 42)⁻¹ := by ring
  have hbr : 2 * Klo + 6152 * (C3 * (32 * π ^ 2) * a * Real.exp (-0.8 * a)) ≤ C * (a ^ 42)⁻¹ := by
    have hCe : C * (a ^ 42)⁻¹ = 2048 * π ^ 4 / gammaK ^ 46 * (a ^ 42)⁻¹ +
        6152 * C3 * (32 * π ^ 2) / (0.8 : ℝ) ^ 43 * (a ^ 42)⁻¹ := by
      rw [hC]; ring
    have e1 : 6152 * (C3 * (32 * π ^ 2) / (0.8 : ℝ) ^ 43 * (a ^ 42)⁻¹) =
        6152 * C3 * (32 * π ^ 2) / (0.8 : ℝ) ^ 43 * (a ^ 42)⁻¹ := by ring
    have e2 : 2048 * π ^ 4 / gammaK ^ 46 * (a ^ 42)⁻¹ = 2 * (1024 * π ^ 4 / gammaK ^ 46 * (a ^ 42)⁻¹) := by
      ring
    nlinarith [hKlo_le, hKhi_le, e1, e2, hCe]
  have hreal_fin : Klo * (2 * μM) + Khi * 4 * 1538 = (2 * Klo + 6152 * (C3 * (32 * π ^ 2) * a * Real.exp (-0.8 * a))) * μM := by
    rw [hKhi_def]; ring
  have hfinal : ENNReal.ofReal (Klo * (2 * μM)) + ENNReal.ofReal (Khi * 4 * 1538) ≤
      ENNReal.ofReal (C * (a ^ 42)⁻¹ * μM) := by
    rw [← ENNReal.ofReal_add (mul_nonneg hKlo_nn (by linarith)) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc Klo * (2 * μM) + Khi * 4 * 1538 = (2 * Klo + 6152 * (C3 * (32 * π ^ 2) * a * Real.exp (-0.8 * a))) * μM := hreal_fin
      _ ≤ C * (a ^ 42)⁻¹ * μM := mul_le_mul_of_nonneg_right hbr hμM_nn
  exact htot.trans hfinal

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.nuTildeV_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nuTildeV_eq_add

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.lintegral_diffV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_diffV

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.diffDens_le_lo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diffDens_le_lo

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.diffDens_le_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diffDens_le_hi

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_diffV_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_diffV_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
