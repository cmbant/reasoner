module

public import FormalResearch.ModularBootstrap.Integrality.Lattice.ConditionalAssembly
public import FormalResearch.ModularBootstrap.Spin.SpinZDominanceHigh
public import FormalResearch.ModularBootstrap.Spin.SpinZBeffBound

/-!
# Chiral-boundary reserve floor (`int:amgm-floor`, Lemma INT-5B) and `LatticeCone T` bridge

Paper: `CFT/modular_bootstrap/paper/integrality_lattice.tex`, Lemma INT-5B (`int:amgm-floor`,
`int:amgm-eq`, lines 102--117), using `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`,
Lemma L.2 (`spinnotes:L2`(2), `rho_V` lower bound and `eq:L15` Narain singular-fibre floor).

This module proves Lemma INT-5B with explicit absolute constants `int5Bc5 = 1 / 2304 > 0` and
`int5Ba5 = 8`, both in pointwise density form and directly as a measure inequality for
`Spin.SpinZ.muPlus a = nuV a + narainBeff a`, and builds the bridge to `LatticeCone T` discharging
the `hρ_floor` hypothesis of `int6_conditional_virasoro` and `int6_conditional_virasoro_swap`:

1. **Pointwise Lemma INT-5B (`int:amgm-floor`, `int:amgm-eq`)**:
   - `int5B_case1_regular`: on `J = 0` or `t_R ≥ 1 / (128 |J|)` (`E - |J| ≥ 1 / (64 |J|)`),
     reuses `SpinZ.rhoV_lower` (`rhoV_ge` + `Da_lower`), `SpinZ.min_prod_ge`, `SpinZ.yExp_sq_ge_mul`,
     and `SpinZ.gammaK_lt_one` to obtain
     `int5BFloorFull a E ≤ rhoV a E J * √(E² - J²)`.
   - `int5B_case2_singular`: on `J ≠ 0` and `0 < t_R < 1 / (128 |J|)`, combines `SpinZ.rhoV_lower`
     (keeping the full `2 Y ≥ 2 π √(2 a E)` with zero exponent loss) and `SpinZ.rhoFib_J1_sing_ge`
     (`eq:L15`) via weighted AM--GM with weights `(2/7, 5/7)` (`Real.geom_mean_le_arith_mean2_weighted`)
     to cancel `t_R` and obtain
     `int5BFloorFull a E ≤ (rhoV a E J + rhoFib (Rplus · J) a E) * √(E² - J²)`.
   - `int5B_amgm_floor_pointwise`: combines the two cases for any `ρB` satisfying
     `SpinZ.NarainDominates a ρB`, every `a ≥ 8`, `J ∈ ℤ`, and `E > max(|J|, a/4)`.
2. **Measure-level Lemma INT-5B directly for `Spin.SpinZ.muPlus a`**:
   - `nuV_comap_sliceMap_ge`, `narainBeff_comap_sliceMap_ge_J1`, `narainBeff_comap_sliceMap_ge_10`:
     exact 1D change-of-variables pushforward lower bounds for `nuV a` and the `(J, 1)` (`J ≠ 0`)
     and `(1, 0)` (`J = 0`) Narain fibres of `narainBeff a` (no factor-`1/2` loss since `(0, 0)`
     lies outside `E > |J|`).
   - `int5B_amgm_floor_muPlus`: `((omegaMeasure J).restrict (Ioi (a / 4))).withDensity (ofReal ∘ int5BFloorFull a) ≤ (muPlus a).comap (sliceMap J)`.
3. **Pullback to `LatticeCone T` and bridge to `int6_conditional_virasoro`**:
   - `pullToLatticeCone T μ := μ.comap (toChiralCone T)` and `muPlusCone a T := pullToLatticeCone T (muPlus a)`
     via `measurableEmbedding_toChiralCone`.
   - `muPlusCone_rowMeasure_floor_full` (for `T ≥ a / 4`, retaining `exp((10/7) γ a)`),
     `muPlusCone_hρ_floor` (for `T ≥ (3/10) a`, dropping `exp((10/7) γ a)` to match the exact
     `hρ_floor` type of `int6_conditional_virasoro`).
   - `int6_conditional_virasoro_muPlus` and `int6_conditional_virasoro_swap_muPlus`: plug
     `muPlusCone_hρ_floor` directly into `int6_conditional_virasoro` and
     `int6_conditional_virasoro_swap`, consuming a `Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone T)`
     satisfying `int:lat-reserve`.

All statements are **proved**.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace FormalResearch.ModularBootstrap.Integrality.Lattice

open FormalResearch.ModularBootstrap.Integrality
open FormalResearch.ModularBootstrap.Integrality.Kernel
open FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ## Section 1: Explicit constants and pointwise Lemma INT-5B (`int:amgm-floor`, `int:amgm-eq`) -/

/-- Explicit absolute constant `c₅ = 1 / 2304` in Lemma INT-5B (`int:amgm-floor`, `int:amgm-eq`),
arising from `c_6² ≥ 1 / 36` (`SpinZ.rhoV_lower`) and `1 / (64 (1 + |J|))` (`SpinZ.min_prod_ge`). -/
noncomputable def int5Bc5 : ℝ := 1 / 2304

/-- Explicit absolute threshold `a₅ = 8` in Lemma INT-5B (`int:amgm-floor`), ensuring
`a / 4 ≥ 2` (hence `max(t_L, t_R) ≥ 1` on `E > a / 4`). -/
noncomputable def int5Ba5 : ℝ := 8

lemma int5Bc5_pos : 0 < int5Bc5 := by
  unfold int5Bc5; norm_num

/-- Full Lemma INT-5B lower bound density (`int:amgm-eq`):
`c₅ a⁻¹ (1 + E)^{-25/14} exp(κ √(a E) + (10/7) γ a)` with `κ = 4 π √2 / 7` and `γ = (1/8) log 1728`. -/
noncomputable def int5BFloorFull (a E : ℝ) : ℝ :=
  int5Bc5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
    Real.exp (int6Kappa * Real.sqrt (a * E) + (10 / 7 : ℝ) * gammaK * a)

/-- Reduced Lemma INT-5B lower bound density (dropping `exp((10/7) γ a) ≥ 1`), matching the exact
form consumed by `int6_conditional_virasoro` (`integrality_lattice.tex`, line 208). -/
noncomputable def int5BFloor (a E : ℝ) : ℝ :=
  int5Bc5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
    Real.exp (int6Kappa * Real.sqrt (a * E))

lemma int5BFloor_le_full {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E) :
    int5BFloor a E ≤ int5BFloorFull a E := by
  unfold int5BFloor int5BFloorFull
  have h1 : 0 ≤ int5Bc5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) := by
    have := int5Bc5_pos
    have : 0 ≤ (1 + E) ^ (-(25 / 14 : ℝ)) := Real.rpow_nonneg (by linarith) _
    positivity
  have hgam : 0 ≤ (10 / 7 : ℝ) * gammaK * a := by
    have := gammaK_pos
    positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) h1

/-- From `SpinZ.yExp_sq_ge_mul`: `2 π √2 √(a E) ≤ 2 Y(a, E, J)` for `a ≥ 0` and `|J| ≤ E`. -/
lemma two_yExp_ge_sqrt {a E : ℝ} (ha : 0 ≤ a) {J : ℤ} (hEJ : |(J : ℝ)| ≤ E) :
    2 * π * Real.sqrt 2 * Real.sqrt (a * E) ≤ 2 * yExp a E J := by
  have hsq := yExp_sq_ge_mul ha hEJ
  have hY0 := yExp_nonneg a E J
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) hEJ
  have hLHS0 : 0 ≤ π * Real.sqrt 2 * Real.sqrt (a * E) := by positivity
  have hLHS_sq : (π * Real.sqrt 2 * Real.sqrt (a * E)) ^ 2 = 2 * π ^ 2 * a * E := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (mul_nonneg ha hE0)]
    ring
  have hle : π * Real.sqrt 2 * Real.sqrt (a * E) ≤ yExp a E J := by
    nlinarith
  linarith

/-- **Case 1 of Lemma INT-5B (`int:amgm-floor`)**: when `J = 0` or `t_R ≥ 1 / (128 |J|)`
(equivalently `1 / (64 |J|) ≤ E - |J|`), `rho_V` alone dominates the full INT-5B floor
`int5BFloorFull a E` for all `a ≥ 8` and `E > max(|J|, a/4)`. -/
theorem int5B_case1_regular {a E : ℝ} {J : ℤ}
    (ha : int5Ba5 ≤ a) (hE : max |(J : ℝ)| (a / 4) < E)
    (hreg : 1 / (64 * |(J : ℝ)|) ≤ E - |(J : ℝ)|) :
    int5BFloorFull a E ≤ rhoV a E J * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have ha8 : 8 ≤ a := ha
  have ha2 : 2 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hEJ : |(J : ℝ)| < E := lt_of_le_of_lt (le_max_left _ _) hE
  have hEa : a / 4 < E := lt_of_le_of_lt (le_max_right _ _) hE
  have hE2 : 2 < E := by linarith
  have hr := sqrt_E2_pos (E := E) (J := (J : ℝ)) hEJ
  have hlow := rhoV_lower ha2 hEJ (hmax_of_two_lt hE2)
  have hm := min_prod_ge hE2 hEJ hreg
  have h1 : 1 / 36 / a * (min 1 (E + J) * min 1 (E - J)) * Real.exp (2 * yExp a E J) ≤
      rhoV a E J * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
    have := mul_le_mul_of_nonneg_right hlow hr.le
    rwa [div_mul_cancel₀ _ hr.ne'] at this
  -- Compare `(1 + E)^{-25/14} ≤ (1 + |J|)⁻¹`.
  have h1E_ge1 : (1 : ℝ) ≤ 1 + E := by linarith
  have h1J_pos : 0 < 1 + |(J : ℝ)| := by linarith [abs_nonneg (J : ℝ)]
  have hpow_le : (1 + E) ^ (-(25 / 14 : ℝ)) ≤ (1 + |(J : ℝ)|)⁻¹ := by
    have h1r : (1 + E) ^ (-(25 / 14 : ℝ)) ≤ (1 + E) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h1E_ge1 (by norm_num)
    have hinvE : (1 + E) ^ (-(1 : ℝ)) = (1 + E)⁻¹ := Real.rpow_neg_one (1 + E)
    have hinv_le : (1 + E)⁻¹ ≤ (1 + |(J : ℝ)|)⁻¹ := inv_anti₀ h1J_pos (by linarith)
    exact h1r.trans (hinvE ▸ hinv_le)
  -- Compare exponents: `κ √(a E) + (10/7) γ a ≤ 2 π √2 √(a E) ≤ 2 Y`.
  have hexp_le : int6Kappa * Real.sqrt (a * E) + (10 / 7 : ℝ) * gammaK * a ≤
      2 * yExp a E J := by
    have h2Y := two_yExp_ge_sqrt ha0.le hEJ.le
    have hsqrt_aE : a / 2 ≤ Real.sqrt (a * E) := by
      have : (a / 2) ^ 2 ≤ a * E := by nlinarith
      exact Real.le_sqrt_of_sq_le this
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have hsqrt2 : (1.4 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hgam : gammaK < 1 := gammaK_lt_one
    have hpi_sqrt2 : (2 : ℝ) ≤ π * Real.sqrt 2 := by nlinarith
    have hdiff : (10 / 7 : ℝ) * gammaK * a ≤ (10 * π * Real.sqrt 2 / 7) * Real.sqrt (a * E) := by
      calc (10 / 7 : ℝ) * gammaK * a
          ≤ (10 / 7 : ℝ) * 1 * a := by nlinarith
        _ = (5 / 7 : ℝ) * 2 * a := by ring
        _ ≤ (5 / 7 : ℝ) * (π * Real.sqrt 2) * a := by nlinarith
        _ = (10 * π * Real.sqrt 2 / 7) * (a / 2) := by ring
        _ ≤ (10 * π * Real.sqrt 2 / 7) * Real.sqrt (a * E) := by
            exact mul_le_mul_of_nonneg_left hsqrt_aE (by positivity)
    have hsplit : int6Kappa * Real.sqrt (a * E) + (10 * π * Real.sqrt 2 / 7) * Real.sqrt (a * E) =
        2 * π * Real.sqrt 2 * Real.sqrt (a * E) := by
      unfold int6Kappa; ring
    linarith
  -- Assemble Case 1.
  unfold int5BFloorFull int5Bc5
  have hLHS_le : (1 / 2304 : ℝ) * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
      Real.exp (int6Kappa * Real.sqrt (a * E) + (10 / 7 : ℝ) * gammaK * a) ≤
      1 / 36 / a * (1 / (64 * (1 + |(J : ℝ)|))) * Real.exp (2 * yExp a E J) := by
    have hcoef : (1 / 2304 : ℝ) * a⁻¹ * (1 + |(J : ℝ)|)⁻¹ =
        1 / 36 / a * (1 / (64 * (1 + |(J : ℝ)|))) := by
      field_simp [ha0.ne', h1J_pos.ne']; ring
    calc (1 / 2304 : ℝ) * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (int6Kappa * Real.sqrt (a * E) + (10 / 7 : ℝ) * gammaK * a)
        ≤ (1 / 2304 : ℝ) * a⁻¹ * (1 + |(J : ℝ)|)⁻¹ * Real.exp (2 * yExp a E J) := by
          gcongr
      _ = 1 / 36 / a * (1 / (64 * (1 + |(J : ℝ)|))) * Real.exp (2 * yExp a E J) := by
          rw [hcoef]
  exact hLHS_le.trans ((by gcongr : 1 / 36 / a * (1 / (64 * (1 + |(J : ℝ)|))) *
    Real.exp (2 * yExp a E J) ≤ 1 / 36 / a * (min 1 (E + J) * min 1 (E - J)) *
      Real.exp (2 * yExp a E J)).trans h1)

/-- **Case 2 of Lemma INT-5B (`int:amgm-floor`)**: when `J ≠ 0` and `0 < t_R < 1 / (128 |J|)`
(equivalently `E - |J| < 1 / (64 |J|)`), weighted AM--GM with weights `(2/7, 5/7)` between
`SpinZ.rhoV_lower` (keeping the full `2 Y ≥ 2 π √(2 a E)` with zero exponent loss) and
`SpinZ.rhoFib_J1_sing_ge` (`eq:L15`) cancels `t_R` and gives `int5BFloorFull a E`. -/
theorem int5B_case2_singular {a E : ℝ} {J : ℤ}
    (ha : int5Ba5 ≤ a) (hEJ : |(J : ℝ)| < E) (hJ : J ≠ 0)
    (hsing : E - |(J : ℝ)| < 1 / (64 * |(J : ℝ)|)) :
    int5BFloorFull a E ≤
      (rhoV a E J + rhoFib (fun E => Rplus E (J : ℝ)) a E) *
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have ha8 : 8 ≤ a := ha
  have ha2 : 2 ≤ a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hr := sqrt_E2_pos (E := E) (J := (J : ℝ)) hEJ
  set n : ℕ := J.natAbs with hn_def
  have hn1 : 1 ≤ n := by have := Int.natCast_natAbs J; omega
  have hnR : (n : ℝ) = |(J : ℝ)| := by rw [hn_def, Nat.cast_natAbs, Int.cast_abs]
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set s : ℝ := (E - n) / 2 with hs_def
  have hEn : E = n + 2 * s := by rw [hs_def]; ring
  have hs0 : 0 < s := by
    have : (n : ℝ) < E := by rw [hnR]; exact hEJ
    rw [hs_def]; linarith
  have hsn : s < 1 / (128 * (n : ℝ)) := by
    rw [hs_def, hnR]
    have hdiv : 1 / (128 * |(J : ℝ)|) = 1 / (64 * |(J : ℝ)|) / 2 := by
      rw [← hnR]; field_simp [hn0.ne']; ring
    linarith
  have h2s_lt1 : 2 * s < 1 := by
    have h1 : 1 / (128 * (n : ℝ)) ≤ 1 / 128 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  -- Step 1: Virasoro lower bound `X := (1/18) a⁻¹ s exp(2 π √2 √(a E)) ≤ rhoV * r`.
  set X : ℝ := (1 / 18 : ℝ) * a⁻¹ * s * Real.exp (2 * π * Real.sqrt 2 * Real.sqrt (a * E)) with hX_def
  have hX_pos : 0 < X := by dsimp [X]; positivity
  have hX_le : X ≤ rhoV a E J * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
    have hmax : 2 ≤ E + J ∨ 2 ≤ E - J := by
      rcases abs_cases (J : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩
      · left; rw [← hnR] at h1; linarith
      · right; rw [← hnR] at h1; linarith
    have hlow := rhoV_lower ha2 hEJ hmax
    have h1 := mul_le_mul_of_nonneg_right hlow hr.le
    rw [div_mul_cancel₀ _ hr.ne', min_prod_abs, ← hnR] at h1
    have hmin1 : min 1 (E + (n : ℝ)) = 1 := min_eq_left (by linarith)
    have hmin2 : min 1 (E - (n : ℝ)) = 2 * s := by
      rw [show E - (n : ℝ) = 2 * s by linarith]
      exact min_eq_right h2s_lt1.le
    rw [hmin1, hmin2, mul_one] at h1
    have h2Y := two_yExp_ge_sqrt ha0.le hEJ.le
    have hcoef : (1 / 18 : ℝ) * a⁻¹ * s = 1 / 36 / a * (2 * s) := by ring
    calc X = (1 / 36 / a * (2 * s)) * Real.exp (2 * π * Real.sqrt 2 * Real.sqrt (a * E)) := by
            rw [hX_def, hcoef]
      _ ≤ 1 / 36 / a * (2 * s) * Real.exp (2 * yExp a E J) := by
            gcongr
      _ ≤ rhoV a E J * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := h1
  -- Step 2: Narain `(J, 1)` singular fibre floor `Y' ≤ rhoFib * r` from `SpinZ.rhoFib_J1_sing_ge` (`eq:L15`).
  set Y' : ℝ := Real.sqrt 2 * (2 : ℝ) ^ (-(6 / 5 : ℝ)) * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
      s ^ (-(2 / 5 : ℝ)) * Real.exp (2 * gammaK * a) with hY'_def
  have hY'_pos : 0 < Y' := by dsimp [Y']; positivity
  have hY'_le : Y' ≤ rhoFib (fun E => Rplus E (J : ℝ)) a E * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
    have h15 := rhoFib_J1_sing_ge (a := a) hn1 hs0 hsn
    have hfun : (fun E => Rplus E (n : ℝ)) = fun E => Rplus E (J : ℝ) := by
      funext x; rw [hnR, Rplus_abs]
    have hsq : E ^ 2 - (n : ℝ) ^ 2 = E ^ 2 - (J : ℝ) ^ 2 := by rw [hnR, sq_abs]
    rw [hfun, ← hEn, hsq] at h15
    exact h15
  -- Step 3: Weighted AM--GM with weights `(2/7, 5/7)` cancels `s`.
  have hamgm : X ^ (2 / 7 : ℝ) * Y' ^ (5 / 7 : ℝ) ≤
      (rhoV a E J + rhoFib (fun E => Rplus E (J : ℝ)) a E) *
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted
      (by norm_num : (0 : ℝ) ≤ 2 / 7) (by norm_num : (0 : ℝ) ≤ 5 / 7)
      hX_pos.le hY'_pos.le (by norm_num : (2 / 7 : ℝ) + 5 / 7 = 1)
    have hsum : (2 / 7 : ℝ) * X + (5 / 7 : ℝ) * Y' ≤ X + Y' := by linarith
    rw [add_mul]
    exact hgm.trans (hsum.trans (add_le_add hX_le hY'_le))
  -- Step 4: Simplify `X^{2/7} * (Y')^{5/7}` and bound it below by `int5BFloorFull a E`.
  have hX_rpow : X ^ (2 / 7 : ℝ) =
      (1 / 18 : ℝ) ^ (2 / 7 : ℝ) * a ^ (-(2 / 7 : ℝ)) * s ^ (2 / 7 : ℝ) *
        Real.exp (int6Kappa * Real.sqrt (a * E)) := by
    rw [hX_def,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) hs0.le,
      Real.mul_rpow (by norm_num) (inv_nonneg.mpr ha0.le),
      Real.inv_rpow ha0.le, ← Real.rpow_neg ha0.le,
      ← Real.exp_mul]
    congr 1
    congr 1
    unfold int6Kappa
    ring
  have hY'_rpow : Y' ^ (5 / 7 : ℝ) =
      (Real.sqrt 2 * (2 : ℝ) ^ (-(6 / 5 : ℝ))) ^ (5 / 7 : ℝ) *
        (n : ℝ) ^ (-(25 / 14 : ℝ)) * s ^ (-(2 / 7 : ℝ)) *
        Real.exp ((10 / 7 : ℝ) * gammaK * a) := by
    rw [hY'_def,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hn0.le, ← Real.rpow_mul hs0.le,
      ← Real.exp_mul]
    rw [show -(5 / 2 : ℝ) * (5 / 7 : ℝ) = -(25 / 14 : ℝ) by norm_num,
      show -(2 / 5 : ℝ) * (5 / 7 : ℝ) = -(2 / 7 : ℝ) by norm_num,
      show 2 * gammaK * a * (5 / 7 : ℝ) = (10 / 7 : ℝ) * gammaK * a by ring]
  have hs_cancel : s ^ (2 / 7 : ℝ) * s ^ (-(2 / 7 : ℝ)) = 1 := by
    rw [← Real.rpow_add hs0]; norm_num
  have hprod_eq : X ^ (2 / 7 : ℝ) * Y' ^ (5 / 7 : ℝ) =
      ((1 / 18 : ℝ) ^ (2 / 7 : ℝ) * (Real.sqrt 2 * (2 : ℝ) ^ (-(6 / 5 : ℝ))) ^ (5 / 7 : ℝ)) *
        a ^ (-(2 / 7 : ℝ)) * (n : ℝ) ^ (-(25 / 14 : ℝ)) *
        Real.exp (int6Kappa * Real.sqrt (a * E) + (10 / 7 : ℝ) * gammaK * a) := by
    rw [hX_rpow, hY'_rpow, Real.exp_add]
    calc (1 / 18 : ℝ) ^ (2 / 7 : ℝ) * a ^ (-(2 / 7 : ℝ)) * s ^ (2 / 7 : ℝ) *
            Real.exp (int6Kappa * Real.sqrt (a * E)) *
          ((Real.sqrt 2 * (2 : ℝ) ^ (-(6 / 5 : ℝ))) ^ (5 / 7 : ℝ) * (n : ℝ) ^ (-(25 / 14 : ℝ)) *
            s ^ (-(2 / 7 : ℝ)) * Real.exp ((10 / 7 : ℝ) * gammaK * a))
        = ((1 / 18 : ℝ) ^ (2 / 7 : ℝ) * (Real.sqrt 2 * (2 : ℝ) ^ (-(6 / 5 : ℝ))) ^ (5 / 7 : ℝ)) *
            a ^ (-(2 / 7 : ℝ)) * (n : ℝ) ^ (-(25 / 14 : ℝ)) *
            (s ^ (2 / 7 : ℝ) * s ^ (-(2 / 7 : ℝ))) *
            (Real.exp (int6Kappa * Real.sqrt (a * E)) * Real.exp ((10 / 7 : ℝ) * gammaK * a)) := by
          ring
      _ = _ := by rw [hs_cancel, mul_one]
  -- Bound the constant factor: `(1/18)^{2/7} * (√2 * 2^{-6/5})^{5/7} ≥ (1/18) * (1/4) = 1/72 ≥ 1/2304`.
  have hconst_ge : int5Bc5 ≤
      (1 / 18 : ℝ) ^ (2 / 7 : ℝ) * (Real.sqrt 2 * (2 : ℝ) ^ (-(6 / 5 : ℝ))) ^ (5 / 7 : ℝ) := by
    have h1 : (1 / 18 : ℝ) ≤ (1 / 18 : ℝ) ^ (2 / 7 : ℝ) := by
      calc (1 / 18 : ℝ) = (1 / 18 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 18 : ℝ) ^ (2 / 7 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have hβ : (1 / 4 : ℝ) ≤ Real.sqrt 2 * (2 : ℝ) ^ (-(6 / 5 : ℝ)) := by
      have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
      have h2 : (2 : ℝ) ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ (-(6 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
        rw [Real.rpow_neg (by norm_num)]; norm_num
      nlinarith
    have h2 : (1 / 4 : ℝ) ≤ (Real.sqrt 2 * (2 : ℝ) ^ (-(6 / 5 : ℝ))) ^ (5 / 7 : ℝ) := by
      calc (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 4 : ℝ) ^ (5 / 7 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ ≤ (Real.sqrt 2 * (2 : ℝ) ^ (-(6 / 5 : ℝ))) ^ (5 / 7 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) hβ (by norm_num)
    have hprod : (1 / 18 : ℝ) * (1 / 4 : ℝ) ≤
        (1 / 18 : ℝ) ^ (2 / 7 : ℝ) * (Real.sqrt 2 * (2 : ℝ) ^ (-(6 / 5 : ℝ))) ^ (5 / 7 : ℝ) :=
      mul_le_mul h1 h2 (by norm_num) (by positivity)
    unfold int5Bc5
    linarith
  have ha_pow : a⁻¹ ≤ a ^ (-(2 / 7 : ℝ)) := by
    rw [← Real.rpow_neg_one a]
    exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  have hn_pow : (1 + E) ^ (-(25 / 14 : ℝ)) ≤ (n : ℝ) ^ (-(25 / 14 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hn0 (by linarith [hnR ▸ hEJ]) (by norm_num)
  refine le_trans ?_ hamgm
  rw [hprod_eq]
  unfold int5BFloorFull
  have hc5_nn : 0 ≤ int5Bc5 := int5Bc5_pos.le
  have h1E_nn : 0 ≤ (1 + E) ^ (-(25 / 14 : ℝ)) := Real.rpow_nonneg (by linarith) _
  gcongr

/-- **Lemma INT-5B (`int:amgm-floor`, `int:amgm-eq`) — pointwise density form**:
for `a ≥ int5Ba5 = 8`, every `J ∈ ℤ`, every `E > max(|J|, a/4)`, and any Narain density `ρB`
dominating the `(J, 1)` and `(1, 0)` fibres (`SpinZ.NarainDominates a ρB`),
`c₅ a⁻¹ (1 + E)^{-25/14} exp((4 π √2 / 7) √(a E) + (10 / 7) γ a) ≤ (ρ_V + ρ_B)(E, J) √(E² - J²)`
with `c₅ = int5Bc5 = 1 / 2304`. -/
theorem int5B_amgm_floor_pointwise {a E : ℝ} {J : ℤ} {ρB : ℝ → ℤ → ℝ}
    (ha : int5Ba5 ≤ a) (hE : max |(J : ℝ)| (a / 4) < E)
    (hd : NarainDominates a ρB) :
    int5Bc5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
        Real.exp (int6Kappa * Real.sqrt (a * E) + (10 / 7 : ℝ) * gammaK * a) ≤
      (rhoV a E J + ρB E J) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
  have hEJ : |(J : ℝ)| < E := lt_of_le_of_lt (le_max_left _ _) hE
  have hr := sqrt_E2_pos (E := E) (J := (J : ℝ)) hEJ
  by_cases hreg : 1 / (64 * |(J : ℝ)|) ≤ E - |(J : ℝ)|
  · have h1 := int5B_case1_regular ha hE hreg
    have hBpos := rhoB_pos hEJ hd
    have h2 : rhoV a E J * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) ≤
        (rhoV a E J + ρB E J) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := by
      rw [add_mul]; linarith [mul_pos hBpos hr]
    exact h1.trans h2
  · have hJ : J ≠ 0 := by
      rintro rfl
      apply hreg
      have hE0 : 0 ≤ E := by simpa using hEJ.le
      simpa using hE0
    have h2 := int5B_case2_singular ha hEJ hJ (not_le.mp hreg)
    have hdJ := hd.fib_J1 E J (Int.one_le_abs hJ) hEJ
    have h3 : (rhoV a E J + rhoFib (fun E => Rplus E (J : ℝ)) a E) *
          Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) ≤
        (rhoV a E J + ρB E J) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hdJ) hr.le
    exact h2.trans h3

/-- Explicit single-fibre Narain lower-bound density: `rhoFib Rone` at `J = 0`, and
`rhoFib (Rplus · J)` at `J ≠ 0`. -/
noncomputable def narainFibreFloorDensity (a E : ℝ) (J : ℤ) : ℝ :=
  if J = 0 then rhoFib Rone a E else rhoFib (fun E => Rplus E (J : ℝ)) a E

lemma narainDominates_narainFibreFloorDensity (a : ℝ) :
    NarainDominates a (narainFibreFloorDensity a) where
  fib_J1 E J hJ _ := by
    have hne : J ≠ 0 := by rintro rfl; simp at hJ
    simp [narainFibreFloorDensity, hne]
  fib_10 E _ := by
    simp [narainFibreFloorDensity]

/-! ## Section 2: Measure-theoretic slice lower bounds for `nuV`, `narainBeff`, and `muPlus` -/

lemma injective_sliceMap (J : ℤ) : Function.Injective (sliceMap J) := by
  intro E₁ E₂ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [sliceMap] at h1 h2
  linarith

lemma measurableEmbedding_sliceMap (J : ℤ) : MeasurableEmbedding (sliceMap J) := by
  refine ⟨injective_sliceMap J, measurable_sliceMap J, fun A hA => ?_⟩
  have heq : sliceMap J '' A =
      {p : ℝ × ℝ | p.1 - p.2 = (J : ℝ)} ∩ (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' A := by
    ext p
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨E, hEA, rfl⟩
      exact ⟨by unfold sliceMap; ring, by unfold sliceMap; simpa [show (E + J) / 2 + (E - J) / 2 = E by ring] using hEA⟩
    · rintro ⟨hsub, hsum⟩
      refine ⟨p.1 + p.2, hsum, ?_⟩
      ext <;> simp [sliceMap] <;> linarith
  rw [heq]
  exact (measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const).inter
    ((measurable_fst.add measurable_snd) hA)

lemma omegaMeasure_withDensity_eq_volume {J : ℤ} {g : ℝ → ℝ}
    (_hg : ∀ E, |(J : ℝ)| < E → 0 ≤ g E) :
    (omegaMeasure J).withDensity (fun E => ENNReal.ofReal (g E * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) =
      (volume.restrict (Ioi |(J : ℝ)|)).withDensity (fun E => ENNReal.ofReal (g E)) := by
  ext A hA
  rw [withDensity_apply _ hA, withDensity_apply _ hA]
  unfold omegaMeasure
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀' _ A
    (measurable_omegaDensity J).aemeasurable _
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine lintegral_congr_ae ?_
  rw [Measure.restrict_restrict hA]
  filter_upwards [ae_restrict_mem (hA.inter measurableSet_Ioi)] with E hE
  have hEJ : |(J : ℝ)| < E := hE.2
  have hr : 0 < Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := sqrt_E2_pos hEJ
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hr.ne']

/-- Measure-theoretic slice lower bound for `nuV a`: on every spin row `J : ℤ`,
`(omegaMeasure J).withDensity (ofReal (rhoV a E J * √(E² - J²))) ≤ (nuV a).comap (sliceMap J)`. -/
theorem nuV_comap_sliceMap_ge {a : ℝ} (ha : 2 ≤ a) (J : ℤ) :
    (omegaMeasure J).withDensity
        (fun E => ENNReal.ofReal (rhoV a E J * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) ≤
      (nuV a).comap (sliceMap J) := by
  rw [omegaMeasure_withDensity_eq_volume (fun E hEJ => (rhoV_pos ha hEJ).le)]
  refine Measure.le_iff.2 fun A hA => ?_
  have hemb := measurableEmbedding_sliceMap J
  rw [hemb.comap_apply]
  have himg_m : MeasurableSet (sliceMap J '' A) := hemb.measurableSet_image.mpr hA
  unfold nuV
  rw [Measure.sum_apply _ himg_m]
  refine le_trans ?_ (le_tsum (f := fun i : ℤ => ((nuVSlice a i).map (sliceMap i)) (sliceMap J '' A)) J)
  rw [Measure.map_apply (measurable_sliceMap J) himg_m,
    Set.preimage_image_eq A (injective_sliceMap J)]
  rfl

lemma narainBeff_ge_narainB_of_notMem_zero {a : ℝ} (ha : 0 < a) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (h0 : ((0 : ℝ), (0 : ℝ)) ∉ S) :
    narainB a S ≤ narainBeff a S := by
  unfold narainBeff
  have hsub : (narainB a - Measure.dirac ((0 : ℝ), (0 : ℝ))) S = narainB a S := by
    rw [Measure.sub_apply hS (dirac_le_B ha), Measure.dirac_apply' _ hS,
      Set.indicator_of_notMem h0, tsub_zero]
  rw [add_apply, add_apply, hsub]
  exact le_self_add.trans le_self_add

private lemma strictMonoOn_Rplus (J : ℤ) :
    StrictMonoOn (fun E : ℝ => Rplus E (J : ℝ)) (Ioi |(J : ℝ)|) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
  · unfold Rplus
    have hcont : Continuous (fun E : ℝ => Real.sqrt (E + (J : ℝ)) + Real.sqrt (E - (J : ℝ))) := by
      fun_prop
    exact hcont.continuousOn
  · intro E hE
    rw [interior_Ioi] at hE
    rw [(hasDerivAt_Rplus hE).deriv]
    have hR := Rplus_pos hE
    have hr := sqrt_E2_pos hE
    positivity

private lemma strictAntiOn_Rone : StrictAntiOn Rone (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  unfold Rone
  exact inv_strictAnti₀ (Real.sqrt_pos.mpr hx) (Real.sqrt_lt_sqrt hx.le hxy)

/-- Measure-theoretic `(J, 1)` Narain fibre lower bound for `narainBeff a` (`J ≠ 0`, `a > 0`):
keeping only the `(J, 1)` vector and `R > √(2|J|)` in `narainB a`, and using `(0, 0) ∉ sliceMap J '' Ioi |J|`,
gives `(omegaMeasure J).withDensity (ofReal (rhoFib (Rplus · J) a E * √(E² - J²))) ≤ (narainBeff a).comap (sliceMap J)`. -/
theorem narainBeff_comap_sliceMap_ge_J1 {a : ℝ} (ha : 0 < a) {J : ℤ} (_hJ : J ≠ 0) :
    (omegaMeasure J).withDensity
        (fun E => ENNReal.ofReal
          (rhoFib (fun E => Rplus E (J : ℝ)) a E * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) ≤
      (narainBeff a).comap (sliceMap J) := by
  have hfib_nn : ∀ E : ℝ, |(J : ℝ)| < E → 0 ≤ rhoFib (fun E => Rplus E (J : ℝ)) a E := by
    intro E hEJ
    unfold rhoFib
    have := lamA_pos a
    have := (gSing_pos (Rplus_pos hEJ)).le
    positivity
  rw [omegaMeasure_withDensity_eq_volume hfib_nn]
  refine Measure.le_iff.2 fun A hA => ?_
  have hemb := measurableEmbedding_sliceMap J
  rw [hemb.comap_apply]
  set U : Set ℝ := A ∩ Ioi |(J : ℝ)| with hU_def
  have hU_m : MeasurableSet U := hA.inter measurableSet_Ioi
  have hS_m : MeasurableSet (sliceMap J '' U) := hemb.measurableSet_image.mpr hU_m
  have h0_not : ((0 : ℝ), (0 : ℝ)) ∉ sliceMap J '' U := by
    rintro ⟨E, ⟨_, hEJ⟩, heq⟩
    have hEJ' : |(J : ℝ)| < E := hEJ
    have hsum : (sliceMap J E).1 + (sliceMap J E).2 = E := by unfold sliceMap; ring
    have h0 : (sliceMap J E).1 + (sliceMap J E).2 = 0 := by rw [heq]; norm_num
    linarith [abs_nonneg (J : ℝ)]
  have hmono_A : narainBeff a (sliceMap J '' U) ≤ narainBeff a (sliceMap J '' A) :=
    measure_mono (Set.image_mono Set.inter_subset_left)
  refine le_trans ?_ ((narainBeff_ge_narainB_of_notMem_zero ha hS_m h0_not).trans hmono_A)
  -- Keep only the `(J, 1)` term of `narainB a`.
  have hB_ge : ENNReal.ofReal (2 * lamA a) *
      (gMeas.map (fun R => narVec R (J, 1))) (sliceMap J '' U) ≤ narainB a (sliceMap J '' U) := by
    unfold narainB
    rw [smul_apply, smul_eq_mul, Measure.sum_apply _ hS_m]
    exact mul_le_mul_of_nonneg_left
      (le_tsum (f := fun mw : ℤ × ℤ => (gMeas.map (fun R => narVec R mw)) (sliceMap J '' U)) (J, 1))
      zero_le
  refine le_trans ?_ hB_ge
  rw [Measure.map_apply (measurable_narVec (J, 1)) hS_m, gMeas,
    withDensity_apply _ ((measurable_narVec (J, 1)) hS_m),
    Measure.restrict_restrict ((measurable_narVec (J, 1)) hS_m)]
  -- Show `(Rplus · J) '' U ⊆ (narVec · (J, 1)) ⁻¹' (sliceMap J '' U) ∩ Ioi 0`.
  set φ : ℝ → ℝ := fun E => Rplus E (J : ℝ) with hφ_def
  have hsub : φ '' U ⊆ (fun R => narVec R (J, 1)) ⁻¹' (sliceMap J '' U) ∩ Ioi (0 : ℝ) := by
    rintro R ⟨E, hEU, rfl⟩
    refine ⟨?_, Rplus_pos hEU.2⟩
    refine ⟨E, hEU, ?_⟩
    have hT := narT_Rplus hEU.2
    exact Prod.ext hT.1.symm hT.2.symm
  -- Apply 1D change of variables `lintegral_image_eq_lintegral_abs_deriv_mul` on `U`.
  have hφ_inj : InjOn φ U := (strictMonoOn_Rplus J).injOn.mono Set.inter_subset_right
  have hφ_deriv : ∀ E ∈ U, HasDerivWithinAt φ (deriv φ E) U E := fun E hEU => by
    have hd := hasDerivAt_Rplus hEU.2
    rw [hd.deriv]
    exact hd.hasDerivWithinAt
  have hch := lintegral_image_eq_lintegral_abs_deriv_mul hU_m hφ_deriv hφ_inj gDens
  have hlhs : ((volume.restrict (Ioi |(J : ℝ)|)).withDensity
      (fun E => ENNReal.ofReal (rhoFib φ a E))) A =
      ENNReal.ofReal (2 * lamA a) * ∫⁻ E in U, ENNReal.ofReal |deriv φ E| * gDens (φ E) := by
    rw [withDensity_apply _ hA, Measure.restrict_restrict hA,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hU_m fun E hEU => ?_
    have hR0 : 0 < φ E := Rplus_pos hEU.2
    have hΛ0 : 0 < lamA a := lamA_pos a
    have hg0 : 0 ≤ gSing (φ E) := (gSing_pos hR0).le
    rw [gDens_eq hR0]
    unfold rhoFib
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hlhs, ← hch]
  exact mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) zero_le

/-- Measure-theoretic `(1, 0)` Narain fibre lower bound for `narainBeff a` at `J = 0` (`a > 0`):
keeping only the `(1, 0)` vector gives
`(omegaMeasure 0).withDensity (ofReal (rhoFib Rone a E * √(E² - 0²))) ≤ (narainBeff a).comap (sliceMap 0)`. -/
theorem narainBeff_comap_sliceMap_ge_10 {a : ℝ} (ha : 0 < a) :
    (omegaMeasure 0).withDensity
        (fun E => ENNReal.ofReal (rhoFib Rone a E * Real.sqrt (E ^ 2 - ((0 : ℤ) : ℝ) ^ 2))) ≤
      (narainBeff a).comap (sliceMap 0) := by
  have hfib_nn : ∀ E : ℝ, |((0 : ℤ) : ℝ)| < E → 0 ≤ rhoFib Rone a E := by
    intro E hE0
    have hE : 0 < E := by simpa using hE0
    unfold rhoFib
    have := lamA_pos a
    have hR0 : 0 < Rone E := inv_pos.mpr (Real.sqrt_pos.mpr hE)
    have := (gSing_pos hR0).le
    positivity
  rw [omegaMeasure_withDensity_eq_volume hfib_nn]
  refine Measure.le_iff.2 fun A hA => ?_
  have hemb := measurableEmbedding_sliceMap 0
  rw [hemb.comap_apply]
  set U : Set ℝ := A ∩ Ioi |((0 : ℤ) : ℝ)| with hU_def
  have hU_m : MeasurableSet U := hA.inter measurableSet_Ioi
  have hS_m : MeasurableSet (sliceMap 0 '' U) := hemb.measurableSet_image.mpr hU_m
  have h0_not : ((0 : ℝ), (0 : ℝ)) ∉ sliceMap 0 '' U := by
    rintro ⟨E, ⟨_, hE0⟩, heq⟩
    have hE : 0 < E := by simpa using hE0
    have hsum : (sliceMap 0 E).1 + (sliceMap 0 E).2 = E := by unfold sliceMap; ring
    have h0 : (sliceMap 0 E).1 + (sliceMap 0 E).2 = 0 := by rw [heq]; norm_num
    linarith
  have hmono_A : narainBeff a (sliceMap 0 '' U) ≤ narainBeff a (sliceMap 0 '' A) :=
    measure_mono (Set.image_mono Set.inter_subset_left)
  refine le_trans ?_ ((narainBeff_ge_narainB_of_notMem_zero ha hS_m h0_not).trans hmono_A)
  have hB_ge : ENNReal.ofReal (2 * lamA a) *
      (gMeas.map (fun R => narVec R (1, 0))) (sliceMap 0 '' U) ≤ narainB a (sliceMap 0 '' U) := by
    unfold narainB
    rw [smul_apply, smul_eq_mul, Measure.sum_apply _ hS_m]
    exact mul_le_mul_of_nonneg_left
      (le_tsum (f := fun mw : ℤ × ℤ => (gMeas.map (fun R => narVec R mw)) (sliceMap 0 '' U)) (1, 0))
      zero_le
  refine le_trans ?_ hB_ge
  rw [Measure.map_apply (measurable_narVec (1, 0)) hS_m, gMeas,
    withDensity_apply _ ((measurable_narVec (1, 0)) hS_m),
    Measure.restrict_restrict ((measurable_narVec (1, 0)) hS_m)]
  have hsub : Rone '' U ⊆ (fun R => narVec R (1, 0)) ⁻¹' (sliceMap 0 '' U) ∩ Ioi (0 : ℝ) := by
    rintro R ⟨E, hEU, rfl⟩
    have hE : 0 < E := by simpa using hEU.2
    refine ⟨⟨E, hEU, ?_⟩, inv_pos.mpr (Real.sqrt_pos.mpr hE)⟩
    have hT := narT_Rone hE
    ext
    · simpa [sliceMap, narVec] using hT.1.symm
    · simpa [sliceMap, narVec] using hT.2.symm
  have hU_pos : U ⊆ Ioi (0 : ℝ) := fun E hEU => by simpa using hEU.2
  have hRone_inj : InjOn Rone U := strictAntiOn_Rone.injOn.mono hU_pos
  have hRone_deriv : ∀ E ∈ U, HasDerivWithinAt Rone (deriv Rone E) U E := fun E hEU => by
    have hd := hasDerivAt_Rone (by simpa using hEU.2 : 0 < E)
    rw [hd.deriv]
    exact hd.hasDerivWithinAt
  have hch := lintegral_image_eq_lintegral_abs_deriv_mul hU_m hRone_deriv hRone_inj gDens
  have hlhs : ((volume.restrict (Ioi |((0 : ℤ) : ℝ)|)).withDensity
      (fun E => ENNReal.ofReal (rhoFib Rone a E))) A =
      ENNReal.ofReal (2 * lamA a) * ∫⁻ E in U, ENNReal.ofReal |deriv Rone E| * gDens (Rone E) := by
    rw [withDensity_apply _ hA, Measure.restrict_restrict hA,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hU_m fun E hEU => ?_
    have hE : 0 < E := by simpa using hEU.2
    have hR0 : 0 < Rone E := inv_pos.mpr (Real.sqrt_pos.mpr hE)
    have hΛ0 : 0 < lamA a := lamA_pos a
    have hg0 : 0 ≤ gSing (Rone E) := (gSing_pos hR0).le
    rw [gDens_eq hR0]
    unfold rhoFib
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hlhs, ← hch]
  exact mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) zero_le

/-- Combined measure-theoretic fibre floor for `SpinZ.muPlus a = nuV a + narainBeff a` on every
spin row `J : ℤ` (`a ≥ 2`). -/
theorem muPlus_comap_sliceMap_ge_fib {a : ℝ} (ha : 2 ≤ a) (J : ℤ) :
    (omegaMeasure J).withDensity
        (fun E => ENNReal.ofReal
          ((rhoV a E J + narainFibreFloorDensity a E J) * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) ≤
      (muPlus a).comap (sliceMap J) := by
  have ha0 : 0 < a := by linarith
  have hnu := nuV_comap_sliceMap_ge ha J
  have hbe : (omegaMeasure J).withDensity
      (fun E => ENNReal.ofReal
        (narainFibreFloorDensity a E J * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) ≤
      (narainBeff a).comap (sliceMap J) := by
    by_cases hJ : J = 0
    · subst hJ
      simpa [narainFibreFloorDensity] using narainBeff_comap_sliceMap_ge_10 ha0
    · simpa [narainFibreFloorDensity, hJ] using narainBeff_comap_sliceMap_ge_J1 ha0 hJ
  have hmeas_V : Measurable (fun E : ℝ =>
      ENNReal.ofReal (rhoV a E J * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_rhoV a J).mul
        (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).sub measurable_const)))
  refine Measure.le_iff.2 fun A hA => ?_
  have hemb := measurableEmbedding_sliceMap J
  rw [withDensity_apply _ hA, hemb.comap_apply, muPlus, add_apply]
  have hsum : ∫⁻ E in A,
      ENNReal.ofReal ((rhoV a E J + narainFibreFloorDensity a E J) *
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) ∂(omegaMeasure J) =
      (∫⁻ E in A, ENNReal.ofReal (rhoV a E J * Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) ∂(omegaMeasure J)) +
      (∫⁻ E in A, ENNReal.ofReal (narainFibreFloorDensity a E J *
        Real.sqrt (E ^ 2 - (J : ℝ) ^ 2)) ∂(omegaMeasure J)) := by
    rw [← lintegral_add_left hmeas_V]
    refine lintegral_congr_ae ?_
    have hae : ∀ᵐ E ∂((omegaMeasure J).restrict A), |(J : ℝ)| < E := by
      refine ae_restrict_of_ae ?_
      unfold omegaMeasure
      exact ae_iff.mpr (withDensity_absolutelyContinuous _ _
        (ae_iff.mp (ae_restrict_mem measurableSet_Ioi)))
    filter_upwards [hae] with E hEJ
    have hr_nn : 0 ≤ Real.sqrt (E ^ 2 - (J : ℝ) ^ 2) := Real.sqrt_nonneg _
    have hV_nn : 0 ≤ rhoV a E J := (rhoV_pos ha hEJ).le
    have hB_nn : 0 ≤ narainFibreFloorDensity a E J :=
      (rhoB_pos hEJ (narainDominates_narainFibreFloorDensity a)).le
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg hV_nn hr_nn) (mul_nonneg hB_nn hr_nn)]
  rw [hsum]
  have h1 := hnu A
  have h2 := hbe A
  rw [withDensity_apply _ hA, hemb.comap_apply] at h1 h2
  exact add_le_add h1 h2

/-- **Lemma INT-5B (`int:amgm-floor`, `int:amgm-eq`) — measure form directly on `muPlus a`**:
for `a ≥ int5Ba5 = 8` and every `J ∈ ℤ`, on `E > max(|J|, a/4)` the density of
`muPlus a = nuV a + narainBeff a` along spin row `J` with respect to `dω_J = dE / √(E² - J²)` is
bounded below by `c₅ a⁻¹ (1 + E)^{-25/14} exp((4 π √2 / 7) √(a E) + (10 / 7) γ a)`
with `c₅ = int5Bc5 = 1 / 2304`. -/
theorem int5B_amgm_floor_muPlus {a : ℝ} (ha : int5Ba5 ≤ a) (J : ℤ) :
    ((omegaMeasure J).restrict (Set.Ioi (a / 4))).withDensity
        (fun E => ENNReal.ofReal (int5Bc5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (int6Kappa * Real.sqrt (a * E) + (10 / 7 : ℝ) * gammaK * a))) ≤
      (muPlus a).comap (sliceMap J) := by
  have ha2 : 2 ≤ a := by unfold int5Ba5 at ha; linarith
  have hfib := muPlus_comap_sliceMap_ge_fib ha2 J
  refine Measure.le_iff.2 fun A hA => ?_
  refine le_trans ?_ (hfib A)
  rw [withDensity_apply _ hA, withDensity_apply _ hA, Measure.restrict_restrict hA]
  refine (lintegral_mono_ae ?_).trans
    (lintegral_mono_set (Set.inter_subset_left (s := A) (t := Set.Ioi (a / 4))))
  have hae : ∀ᵐ E ∂((omegaMeasure J).restrict (A ∩ Set.Ioi (a / 4))),
      |(J : ℝ)| < E ∧ a / 4 < E := by
    have h1 : ∀ᵐ E ∂(omegaMeasure J), |(J : ℝ)| < E := by
      unfold omegaMeasure
      exact ae_iff.mpr (withDensity_absolutelyContinuous _ _
        (ae_iff.mp (ae_restrict_mem measurableSet_Ioi)))
    filter_upwards [ae_restrict_of_ae h1,
      ae_restrict_mem (hA.inter measurableSet_Ioi)] with E hEJ hAE
    exact ⟨hEJ, hAE.2⟩
  filter_upwards [hae] with E ⟨hEJ, hEa⟩
  exact ENNReal.ofReal_le_ofReal
    (int5B_amgm_floor_pointwise ha (max_lt hEJ hEa) (narainDominates_narainFibreFloorDensity a))

/-! ## Section 3: Pullback to `LatticeCone T` and bridge to `int6_conditional_virasoro` -/

lemma injective_toChiral : Function.Injective toChiral := by
  intro p₁ p₂ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [toChiral] at h1 h2
  have hE : p₁.1 = p₂.1 := by linarith
  have hJ_real : (p₁.2 : ℝ) = (p₂.2 : ℝ) := by linarith
  exact Prod.ext hE (Int.cast_injective hJ_real)

lemma injective_toChiralCone (T : ℝ) : Function.Injective (toChiralCone T) :=
  fun _ _ h => Subtype.ext (injective_toChiral h)

/-- `toChiralCone T : LatticeCone T → ℝ × ℝ` is a `MeasurableEmbedding` with range
`Spin.integerSpinCone T`. -/
theorem measurableEmbedding_toChiralCone (T : ℝ) : MeasurableEmbedding (toChiralCone T) := by
  refine ⟨injective_toChiralCone T, measurable_toChiralCone T, fun A hA => ?_⟩
  have hrange : toChiralCone T '' A =
      ⋃ J : ℤ, ({p : ℝ × ℝ | p.1 - p.2 = (J : ℝ)} ∩
        (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹'
          {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ A}) := by
    ext p
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_preimage]
    constructor
    · rintro ⟨x, hxA, rfl⟩
      refine ⟨x.1.2, toChiral_sub x.1, ?_⟩
      rw [toChiralCone, toChiral_sum x.1]
      exact ⟨x.2, by simpa using hxA⟩
    · rintro ⟨J, hsub, hmem, hxA⟩
      refine ⟨⟨(p.1 + p.2, J), hmem⟩, hxA, ?_⟩
      ext <;> simp [toChiralCone, toChiral] <;> linarith
  rw [hrange]
  refine MeasurableSet.iUnion fun J => ?_
  have hslice_m : MeasurableSet {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ A} := by
    have hemb := measurableEmbedding_latticeConeVal T
    have heq : {E : ℝ | ∃ h : (E, J) ∈ latticeConeSet T, ⟨(E, J), h⟩ ∈ A} =
        (fun E : ℝ => (E, J)) ⁻¹' (Subtype.val '' A) := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨hmem, hx⟩; exact ⟨⟨(E, J), hmem⟩, hx, rfl⟩
      · rintro ⟨x, hx, hxval⟩
        have hmem : (E, J) ∈ latticeConeSet T := hxval ▸ x.2
        exact ⟨hmem, by convert hx using 1; exact Subtype.ext hxval.symm⟩
    rw [heq]
    exact (measurable_pairRow J) (hemb.measurableSet_image.mpr hA)
  exact (measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const).inter
    ((measurable_fst.add measurable_snd) hslice_m)

lemma range_toChiralCone (T : ℝ) : Set.range (toChiralCone T) = Spin.integerSpinCone T := by
  ext p
  simp only [Set.mem_range, Spin.integerSpinCone, Spin.liouvilleCone, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    exact toChiralCone_mem_integerSpinCone x
  · rintro ⟨⟨hp1, hp2, hsum⟩, J, hsub⟩
    have hmem : (p.1 + p.2, J) ∈ latticeConeSet T := by
      refine ⟨?_, hsum⟩
      rw [← hsub, abs_le]
      constructor <;> linarith
    refine ⟨⟨(p.1 + p.2, J), hmem⟩, ?_⟩
    ext <;> simp [toChiralCone, toChiral] <;> linarith

/-- Pull a measure `μ` on the chiral plane `ℝ × ℝ` back to `LatticeCone T` via `toChiralCone T`. -/
noncomputable def pullToLatticeCone (T : ℝ) (μ : Measure (ℝ × ℝ)) : Measure (LatticeCone T) :=
  μ.comap (toChiralCone T)

/-- The canonical INT-6 reserve measure `μ_+ = ν_V + B_eff` pulled back to `LatticeCone T`. -/
noncomputable def muPlusCone (a T : ℝ) : Measure (LatticeCone T) :=
  pullToLatticeCone T (muPlus a)

lemma pullToLatticeCone_apply (T : ℝ) (μ : Measure (ℝ × ℝ)) (A : Set (LatticeCone T)) :
    pullToLatticeCone T μ A = μ (toChiralCone T '' A) :=
  (measurableEmbedding_toChiralCone T).comap_apply μ A

lemma pullToLatticeCone_mono {T : ℝ} {μ₁ μ₂ : Measure (ℝ × ℝ)} (h : μ₁ ≤ μ₂) :
    pullToLatticeCone T μ₁ ≤ pullToLatticeCone T μ₂ :=
  Measure.le_iff.2 fun A _ => by
    rw [pullToLatticeCone_apply T μ₁ A, pullToLatticeCone_apply T μ₂ A]
    exact h _

lemma pullToLatticeCone_mono_restrict {T : ℝ} {μ₁ μ₂ : Measure (ℝ × ℝ)}
    (h : μ₁.restrict (Spin.integerSpinCone T) ≤ μ₂) :
    pullToLatticeCone T μ₁ ≤ pullToLatticeCone T μ₂ :=
  Measure.le_iff.2 fun A hA => by
    rw [pullToLatticeCone_apply T μ₁ A, pullToLatticeCone_apply T μ₂ A]
    have hsub : toChiralCone T '' A ⊆ Spin.integerSpinCone T := by
      rintro _ ⟨x, _, rfl⟩; exact toChiralCone_mem_integerSpinCone x
    have hA' : MeasurableSet (toChiralCone T '' A) :=
      (measurableEmbedding_toChiralCone T).measurableSet_image.mpr hA
    have hrest : μ₁.restrict (Spin.integerSpinCone T) (toChiralCone T '' A) =
        μ₁ (toChiralCone T '' A) := by
      rw [Measure.restrict_apply hA', Set.inter_eq_left.mpr hsub]
    rw [← hrest]
    exact h _

lemma pullToLatticeCone_smul (T : ℝ) (c : ℝ≥0∞) (μ : Measure (ℝ × ℝ)) :
    pullToLatticeCone T (c • μ) = c • pullToLatticeCone T μ := by
  ext A _
  rw [pullToLatticeCone_apply T _ A, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
    pullToLatticeCone_apply T _ A]

lemma pullToLatticeCone_add (T : ℝ) (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    pullToLatticeCone T (μ₁ + μ₂) = pullToLatticeCone T μ₁ + pullToLatticeCone T μ₂ := by
  ext A _
  rw [pullToLatticeCone_apply T _ A, add_apply, add_apply,
    pullToLatticeCone_apply T _ A, pullToLatticeCone_apply T _ A]

lemma map_toChiralCone_pullToLatticeCone (T : ℝ) (μ : Measure (ℝ × ℝ)) :
    (pullToLatticeCone T μ).map (toChiralCone T) = μ.restrict (Spin.integerSpinCone T) := by
  unfold pullToLatticeCone
  rw [(measurableEmbedding_toChiralCone T).map_comap, range_toChiralCone]

lemma rowMeasure_pullToLatticeCone_ge_comap_sliceMap (T : ℝ) (μ : Measure (ℝ × ℝ)) (J : ℤ) :
    ((μ.comap (sliceMap J)).restrict (Set.Ioi T ∩ Set.Ioi |(J : ℝ)|)) ≤
      rowMeasure (pullToLatticeCone T μ) J := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.restrict_apply hA,
    (measurableEmbedding_sliceMap J).comap_apply,
    rowMeasure_apply (pullToLatticeCone T μ) J hA,
    pullToLatticeCone_apply T μ]
  refine measure_mono ?_
  rintro p ⟨E, ⟨hEA, hET, hEJ⟩, rfl⟩
  have hmem : (E, J) ∈ latticeConeSet T := ⟨hEJ.le, hET.le⟩
  exact ⟨⟨(E, J), hmem⟩, ⟨hEA, rfl⟩, rfl⟩

/-- **Full INT-5B reserve floor on `LatticeCone T`** (`int:amgm-floor`, `int:amgm-eq`):
for `a ≥ int5Ba5 = 8`, `T ≥ a / 4`, and every `J ∈ ℤ`, `rowMeasure (muPlusCone a T) J` dominates
`((omegaMeasure J).restrict (Set.Ioi T)).withDensity` of the full INT-5B density including
`exp((10/7) γ a)`. -/
theorem muPlusCone_rowMeasure_floor_full {a T : ℝ}
    (ha : int5Ba5 ≤ a) (hTa : a / 4 ≤ T) (J : ℤ) :
    ((omegaMeasure J).restrict (Set.Ioi T)).withDensity
        (fun E => ENNReal.ofReal (int5Bc5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (int6Kappa * Real.sqrt (a * E) + (10 / 7 : ℝ) * gammaK * a))) ≤
      rowMeasure (muPlusCone a T) J := by
  have h1 := int5B_amgm_floor_muPlus ha J
  have h2 := rowMeasure_pullToLatticeCone_ge_comap_sliceMap T (muPlus a) J
  refine Measure.le_iff.2 fun A hA => ?_
  refine le_trans ?_ (h2 A)
  rw [Measure.restrict_apply hA, withDensity_apply _ hA]
  have hA' : MeasurableSet (A ∩ (Set.Ioi T ∩ Set.Ioi |(J : ℝ)|)) :=
    hA.inter (measurableSet_Ioi.inter measurableSet_Ioi)
  refine le_trans ?_ (h1 (A ∩ (Set.Ioi T ∩ Set.Ioi |(J : ℝ)|)))
  rw [withDensity_apply _ hA', Measure.restrict_restrict hA, Measure.restrict_restrict hA']
  have hsub : A ∩ Set.Ioi T ∩ Set.Ioi |(J : ℝ)| ⊆
      A ∩ (Set.Ioi T ∩ Set.Ioi |(J : ℝ)|) ∩ Set.Ioi (a / 4) := by
    intro E ⟨⟨hEA, hET⟩, hEJ⟩
    exact ⟨⟨hEA, hET, hEJ⟩, lt_of_le_of_lt hTa hET⟩
  have hnull : (omegaMeasure J).restrict (A ∩ Set.Ioi T) =
      (omegaMeasure J).restrict (A ∩ Set.Ioi T ∩ Set.Ioi |(J : ℝ)|) := by
    ext C hC
    rw [Measure.restrict_apply hC, Measure.restrict_apply hC]
    have hae : ∀ᵐ E ∂(omegaMeasure J), |(J : ℝ)| < E := by
      unfold omegaMeasure
      exact ae_iff.mpr (withDensity_absolutelyContinuous _ _
        (ae_iff.mp (ae_restrict_mem measurableSet_Ioi)))
    have hdiff : (C ∩ (A ∩ Set.Ioi T)) \ (C ∩ (A ∩ Set.Ioi T ∩ Set.Ioi |(J : ℝ)|)) ⊆
        {E : ℝ | ¬ |(J : ℝ)| < E} := by
      intro E ⟨h1, h2⟩ hlt
      exact h2 ⟨h1.1, h1.2, hlt⟩
    have hzero : omegaMeasure J
        ((C ∩ (A ∩ Set.Ioi T)) \ (C ∩ (A ∩ Set.Ioi T ∩ Set.Ioi |(J : ℝ)|))) = 0 :=
      measure_mono_null hdiff (ae_iff.mp hae)
    have hmeas_i : MeasurableSet (C ∩ (A ∩ Set.Ioi T ∩ Set.Ioi |(J : ℝ)|)) :=
      hC.inter ((hA.inter measurableSet_Ioi).inter measurableSet_Ioi)
    have hsplit := measure_inter_add_sdiff (C ∩ (A ∩ Set.Ioi T)) hmeas_i (μ := omegaMeasure J)
    have hinter : (C ∩ (A ∩ Set.Ioi T)) ∩ (C ∩ (A ∩ Set.Ioi T ∩ Set.Ioi |(J : ℝ)|)) =
        C ∩ (A ∩ Set.Ioi T ∩ Set.Ioi |(J : ℝ)|) := by
      ext E; simp only [Set.mem_inter_iff]; tauto
    rw [hinter, hzero, add_zero] at hsplit
    exact hsplit.symm
  rw [hnull]
  exact lintegral_mono_set hsub

/-- **Bridge to `int6_conditional_virasoro`'s exact `hρ_floor` hypothesis**
(`integrality_lattice.tex`, Lemma INT-5B `int:amgm-floor` and line 208):
for `a ≥ int5Ba5 = 8`, `T ≥ (3 / 10) a` (hence `T ≥ a / 4`), and every `J ∈ ℤ`, dropping the
positive factor `exp((10 / 7) γ a) ≥ 1` gives the exact `hρ_floor` consumed by
`int6_conditional_virasoro` and `int6_conditional_virasoro_swap` for `ρ = muPlusCone a T`. -/
theorem muPlusCone_hρ_floor {a T : ℝ}
    (ha : int5Ba5 ≤ a) (hTa : (3 / 10 : ℝ) * a ≤ T) (J : ℤ) :
    ((omegaMeasure J).restrict (Set.Ioi T)).withDensity
        (fun E => ENNReal.ofReal (int5Bc5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (int6Kappa * Real.sqrt (a * E)))) ≤
      rowMeasure (muPlusCone a T) J := by
  have ha0 : 0 < a := by unfold int5Ba5 at ha; linarith
  have hTa4 : a / 4 ≤ T := by linarith
  refine le_trans ?_ (muPlusCone_rowMeasure_floor_full ha hTa4 J)
  refine Measure.le_iff.2 fun A hA => ?_
  rw [withDensity_apply _ hA, withDensity_apply _ hA, Measure.restrict_restrict hA]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (hA.inter measurableSet_Ioi)] with E hE
  have hET : T < E := hE.2
  have hE0 : 0 ≤ E := by linarith
  exact ENNReal.ofReal_le_ofReal (int5BFloor_le_full ha0 hE0)

/-- **Conditional Theorem INT-6 (Virasoro form) with `int:amgm-floor` discharged**:
given a `Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone T)` carrying the `int:lat-reserve`
reserve `c_δ a^{-42} (μ_+|_{Ω_0^ℤ(T)}) ≤ meas0.ν`, for `a ≥ int6FullAThreshold int5Bc5 cδ` and
`T ≥ (3 / 10) a`, there exists an integer-counting `Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone T)`. -/
theorem int6_conditional_virasoro_muPlus {a T cδ : ℝ}
    (hcδ : 0 < cδ)
    (ha_thr : int6FullAThreshold int5Bc5 cδ ≤ a)
    (hTa : (3 / 10 : ℝ) * a ≤ T)
    (meas0 : Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone T))
    (hres : ENNReal.ofReal (cδ * a ^ (-42 : ℝ)) • (muPlus a).restrict (Spin.integerSpinCone T) ≤
      meas0.ν) :
    ∃ meas : Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone T),
      IsIntegerCounting meas.ν ∧
      (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
        Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2))) meas.ν) := by
  have ha_fl : int6AFloorThreshold int5Bc5 cδ ≤ a :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ha_thr)
  have ha14 : 14 ≤ a := le_trans (le_max_left _ _) ha_fl
  have ha5 : int5Ba5 ≤ a := by unfold int5Ba5; linarith
  set ν0 : Measure (LatticeCone T) := pullToLatticeCone T meas0.ν with hν0_def
  have hmap_ν0 : ν0.map (toChiralCone T) = meas0.ν := by
    rw [hν0_def, map_toChiralCone_pullToLatticeCone,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr meas0.supp)]
  have hν0_lap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun x : LatticeCone T => Real.exp (-2 * π * β * x.1.1)) ν0 := by
    intro β hβ
    have hcont : Continuous (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) := by fun_prop
    have hint := meas0.finite_laplace hβ
    rw [← hmap_ν0, integrable_map_measure hcont.aestronglyMeasurable
      (measurable_toChiralCone T).aemeasurable] at hint
    refine hint.congr (Eventually.of_forall fun x => ?_)
    show Real.exp (-2 * π * β * ((toChiralCone T x).1 + (toChiralCone T x).2)) =
      Real.exp (-2 * π * β * x.1.1)
    rw [toChiralCone, toChiral_sum x.1]
  have hν0_K : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂ν0 =
        -Spin.spinThermalXVac a βL βR := by
    intro βL βR hL hR
    have hcontX : Continuous (fun p : ℝ × ℝ => Spin.spinThermalX βL βR p.1 p.2) := by
      unfold Spin.spinThermalX; fun_prop
    have hcr := meas0.crossing hL hR
    rw [← hmap_ν0, integral_map (measurable_toChiralCone T).aemeasurable
      hcontX.aestronglyMeasurable] at hcr
    exact hcr
  have hres_cone : ENNReal.ofReal (cδ * a ^ (-42 : ℝ)) • muPlusCone a T ≤ ν0 := by
    rw [muPlusCone, hν0_def, ← pullToLatticeCone_smul]
    refine pullToLatticeCone_mono_restrict ?_
    rw [Measure.restrict_smul]
    exact hres
  exact int6_conditional_virasoro int5Bc5_pos hcδ ha_thr hTa (muPlusCone a T) ν0
    hν0_lap hν0_K hres_cone (muPlusCone_hρ_floor ha5 hTa)

/-- **Swap-invariant conditional Theorem INT-6 with `int:amgm-floor` discharged**:
same interface as `int6_conditional_virasoro_muPlus`, returning a swap-invariant integer-counting
`Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone T)`. -/
theorem int6_conditional_virasoro_swap_muPlus {a T cδ : ℝ}
    (hcδ : 0 < cδ)
    (ha_thr : int6FullAThreshold int5Bc5 (cδ / 2) ≤ a)
    (hTa : (3 / 10 : ℝ) * a ≤ T)
    (meas0 : Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone T))
    (hres : ENNReal.ofReal (cδ * a ^ (-42 : ℝ)) • (muPlus a).restrict (Spin.integerSpinCone T) ≤
      meas0.ν) :
    ∃ meas : Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone T),
      IsIntegerCounting meas.ν ∧ Spin.IsSwapInvariantMeasure meas.ν ∧
      (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
        Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2))) meas.ν) := by
  have ha_fl : int6AFloorThreshold int5Bc5 (cδ / 2) ≤ a :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ha_thr)
  have ha14 : 14 ≤ a := le_trans (le_max_left _ _) ha_fl
  have ha5 : int5Ba5 ≤ a := by unfold int5Ba5; linarith
  set ν0 : Measure (LatticeCone T) := pullToLatticeCone T meas0.ν with hν0_def
  have hmap_ν0 : ν0.map (toChiralCone T) = meas0.ν := by
    rw [hν0_def, map_toChiralCone_pullToLatticeCone,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr meas0.supp)]
  have hν0_lap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun x : LatticeCone T => Real.exp (-2 * π * β * x.1.1)) ν0 := by
    intro β hβ
    have hcont : Continuous (fun p : ℝ × ℝ => Real.exp (-2 * π * β * (p.1 + p.2))) := by fun_prop
    have hint := meas0.finite_laplace hβ
    rw [← hmap_ν0, integrable_map_measure hcont.aestronglyMeasurable
      (measurable_toChiralCone T).aemeasurable] at hint
    refine hint.congr (Eventually.of_forall fun x => ?_)
    show Real.exp (-2 * π * β * ((toChiralCone T x).1 + (toChiralCone T x).2)) =
      Real.exp (-2 * π * β * x.1.1)
    rw [toChiralCone, toChiral_sum x.1]
  have hν0_K : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂ν0 =
        -Spin.spinThermalXVac a βL βR := by
    intro βL βR hL hR
    have hcontX : Continuous (fun p : ℝ × ℝ => Spin.spinThermalX βL βR p.1 p.2) := by
      unfold Spin.spinThermalX; fun_prop
    have hcr := meas0.crossing hL hR
    rw [← hmap_ν0, integral_map (measurable_toChiralCone T).aemeasurable
      hcontX.aestronglyMeasurable] at hcr
    exact hcr
  have hres_cone : ENNReal.ofReal (cδ * a ^ (-42 : ℝ)) • muPlusCone a T ≤ ν0 := by
    rw [muPlusCone, hν0_def, ← pullToLatticeCone_smul]
    refine pullToLatticeCone_mono_restrict ?_
    rw [Measure.restrict_smul]
    exact hres
  exact int6_conditional_virasoro_swap int5Bc5_pos hcδ ha_thr hTa (muPlusCone a T) ν0
    hν0_lap hν0_K hres_cone (muPlusCone_hρ_floor ha5 hTa)

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int5B_amgm_floor_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int5B_amgm_floor_pointwise

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.nuV_comap_sliceMap_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.nuV_comap_sliceMap_ge

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.narainBeff_comap_sliceMap_ge_J1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.narainBeff_comap_sliceMap_ge_J1

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.narainBeff_comap_sliceMap_ge_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.narainBeff_comap_sliceMap_ge_10

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int5B_amgm_floor_muPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int5B_amgm_floor_muPlus

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.muPlusCone_rowMeasure_floor_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.muPlusCone_rowMeasure_floor_full

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.muPlusCone_hρ_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.muPlusCone_hρ_floor

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_conditional_virasoro_muPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_conditional_virasoro_muPlus

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_conditional_virasoro_swap_muPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_conditional_virasoro_swap_muPlus

end FormalResearch.ModularBootstrap.Integrality.Lattice
