module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL7Band

/-!
# SPIN-Z Part L (L10, second module): inverse bounds `eq:L-pointwise-inverse` and `eq:L-damped-inverse` (Lemma L.7(4))

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.7 (`spinnotes:L7`),
part (4) (statement around `eq:L-damped-inverse`, lines 807–820; proof "(4) A single inverse
estimate", lines 1109–1166, including `eq:L-pointwise-inverse`).

Contents:
1. Row-majorant weight `airyD` (`D_j = a^{-2} M[Φ] + ∑_{k=0}^{K_n} 3^{-k} B_{j, k}` with `M[Φ]`
   kept explicit) and its unconditional summed bound `spinZ_L7_airyD_sum` (`∑_{j ≤ J_1 + K_n} D_j
   ≤ C M[Φ]`, via `spinZ_L7_band_mass`).
2. Slit-integrability bridge `integrableOn_airyFHatSlit_of_band`, the `k ≤ K_n` pointwise bound
   from `spinZ_L7_eqL41` + `airyBandMass_eq_slit_integral`, and the witness-parametric polynomial
   row bound `airyFTilde_eqAirypoly_of_witness` (with exponent `P` independent of `C_*`).
3. Pointwise inverse bound `spinZ_L7_pointwise_inverse` (`eq:L-pointwise-inverse`, lines
   1140–1145), splitting `airyHShifted_inversion` at `K_n = ⌈C_* log a⌉` with `C_* ≥ C_{*0}(C_1, K_2)`
   chosen non-circularly before `a` and `C_*`.
4. Real-lobe decay `spinZ_L7_real_lobe` (`1 ≤ x ≤ K_2 (log a)^{2/3}`, via the square completion
   `-40 Δ² ξ + 8 Δ ξ² ≤ (2/5) ξ³` and `a ξ³ = (π/8 + o(1)) x^{3/2}`) and the summed lobe integral
   above `R` (`spinZ_L7_real_lobe_integral`, lines 816–819).
5. Full-disc damped inverse bound `spinZ_L7_damped_inverse` (`eq:L-damped-inverse`, lines
   809–815, 1153–1165, via `max_modulus_bound_disc` / `eq:L-MM` on `|ũ| = 2 R`) and the combined
   Lemma L.7(4) bundle `spinZ_L7_part4`.
-/

@[expose] public section

open Real Complex Filter Topology Set Metric MeasureTheory Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: Row-majorant weight `airyD` and summed bound -/

/-- Row-majorant weight `D_j = a^{-2} M[Φ] + ∑_{k = 0}^{K_n} 3^{-k} B_{j, k}`
(`spinnotes:L7`(4), line 808), with `M[Φ] = ∫ |spinEvalT Φ p| dμ^+_a(p)` kept explicit. -/
noncomputable def airyD (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ : ℕ) (Cstar : ℝ) (j : ℕ) : ℝ :=
  a ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) +
    ∑ k ∈ Finset.range (airyKn Cstar a + 1), (3 : ℝ)⁻¹ ^ k * airyBandMass a Φ N μ j k

lemma airyD_nonneg {a : ℝ} (ha : 0 ≤ a) (Φ : ℝ × ℝ → ℝ) (N μ : ℕ) (Cstar : ℝ) (j : ℕ) :
    0 ≤ airyD a Φ N μ Cstar j := by
  unfold airyD
  have hM : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have h1 : 0 ≤ a ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
    mul_nonneg (Real.rpow_nonneg ha _) hM
  have h2 : 0 ≤ ∑ k ∈ Finset.range (airyKn Cstar a + 1),
      (3 : ℝ)⁻¹ ^ k * airyBandMass a Φ N μ j k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (airyBandMass_nonneg a Φ N μ j k)
  linarith

lemma a_inv_sq_mul_M_le_airyD (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ : ℕ) (Cstar : ℝ) (j : ℕ) :
    a ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) ≤ airyD a Φ N μ Cstar j := by
  unfold airyD
  have h2 : 0 ≤ ∑ k ∈ Finset.range (airyKn Cstar a + 1),
      (3 : ℝ)⁻¹ ^ k * airyBandMass a Φ N μ j k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (airyBandMass_nonneg a Φ N μ j k)
  linarith

lemma airyBandMass_le_three_pow_mul_airyD {a : ℝ} (ha : 0 ≤ a) (Φ : ℝ × ℝ → ℝ)
    (N μ : ℕ) (Cstar : ℝ) (j : ℕ) {k : ℕ} (hk : k ≤ airyKn Cstar a) :
    airyBandMass a Φ N μ j k ≤ (3 : ℝ) ^ k * airyD a Φ N μ Cstar j := by
  have hmem : k ∈ Finset.range (airyKn Cstar a + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hsingle : (3 : ℝ)⁻¹ ^ k * airyBandMass a Φ N μ j k ≤
      ∑ m ∈ Finset.range (airyKn Cstar a + 1), (3 : ℝ)⁻¹ ^ m * airyBandMass a Φ N μ j m :=
    Finset.single_le_sum (fun m _ => mul_nonneg (by positivity) (airyBandMass_nonneg a Φ N μ j m)) hmem
  have hM : 0 ≤ a ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
    mul_nonneg (Real.rpow_nonneg ha _) (integral_nonneg fun _ => abs_nonneg _)
  have hle : (3 : ℝ)⁻¹ ^ k * airyBandMass a Φ N μ j k ≤ airyD a Φ N μ Cstar j := by
    unfold airyD; linarith
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hmul := mul_le_mul_of_nonneg_left hle h3pos.le
  have hcancel : (3 : ℝ) ^ k * ((3 : ℝ)⁻¹ ^ k * airyBandMass a Φ N μ j k) =
      airyBandMass a Φ N μ j k := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_pow, one_mul]
  rwa [hcancel] at hmul

private lemma sum_inv_three_pow_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (3 : ℝ)⁻¹ ^ k ≤ 3 / 2 := by
  rw [geom_sum_eq (by norm_num : (3 : ℝ)⁻¹ ≠ 1)]
  have hnn : 0 ≤ (3 : ℝ)⁻¹ ^ n := by positivity
  have hden : (3 : ℝ)⁻¹ - 1 = -(2 / 3 : ℝ) := by norm_num
  rw [hden]; linarith

private lemma sum_inv_two_pow_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℝ)⁻¹ ^ k ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
  have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ n := by positivity
  have hden : (2 : ℝ)⁻¹ - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hden]; linarith

/-- For `a ≥ max (C_* ^ 6) 1` with `C_* > 0`, `K_n = ⌈C_* log a⌉ ≤ M_1 = ⌈a^{1/6} log a⌉`, so
`J_1 + K_n = 2 J_max + K_n ≤ J_2(C_1, 1, a)`. This keeps `Δ_j` and `λ_j` bounded with constants
independent of `C_*` on `j ≤ J_1 + K_n`. -/
lemma airyJ1Kn_le_airyJ2_one {C1 Cstar a : ℝ} (hCstar : 0 < Cstar)
    (ha1 : 1 ≤ a) (ha6 : Cstar ^ 6 ≤ a) :
    2 * airyJMax C1 a + airyKn Cstar a ≤ airyJ2 C1 1 a := by
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha1
  have hC_le : Cstar ≤ a ^ (1 / 6 : ℝ) := by
    calc Cstar = (Cstar ^ 6) ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hCstar.le]; norm_num
      _ ≤ a ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) ha6 (by norm_num)
  have hKn_le_M1 : airyKn Cstar a ≤ airyM1 a := by
    unfold airyKn airyM1 airyLn
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_right hC_le hlog0)
  unfold airyJ2
  omega

/-- **Summed row-majorant bound (`spinnotes:L7`(4), line 809):**
unconditionally (with no `SpinZEnclosures` or `K1PosHyp` needed), for any `C₁, C_* > 0`,
there exist `a₀ ≥ 100` and `C > 0` such that for all `a ≥ a₀`, all `N, μ : ℕ` with `N + μ ≤ a`,
and every `Φ ∈ SpinTestClass a`:
`∑_{j = 0}^{J_1 + K_n} D_j ≤ C M[Φ]`. -/
theorem spinZ_L7_airyD_sum {C1 Cstar : ℝ} (hC1 : 0 < C1) (hCstar : 0 < Cstar) :
    ∃ a₀ C : ℝ, 100 ≤ a₀ ∧ 0 < C ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ : ℕ}, (N + μ : ℝ) ≤ a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
        ∑ j ∈ Finset.range (2 * airyJMax C1 a + airyKn Cstar a + 1),
          airyD a Φ N μ Cstar j ≤
            C * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨a_band, C_band, ha_band100, hC_band, hBand⟩ := spinZ_L7_band_mass hC1 hCstar
  obtain ⟨a_j2, CJ, _, hCJ, hJ2⟩ := airyJ2_div_two_a_le hC1 hCstar
  set a₀ : ℝ := max (max a_band a_j2) (max (Real.exp 1) (4 * CJ + 1))
  have ha₀100 : 100 ≤ a₀ := ha_band100.trans ((le_max_left _ _).trans (le_max_left _ _))
  set C : ℝ := 1 + 3 / 2 * C_band
  refine ⟨a₀, C, ha₀100, by positivity, ?_⟩
  intro a ha N μ hNμ Φ hΦ
  have ha_band : a_band ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha
  have ha_j2 : a_j2 ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
  have hae : Real.exp 1 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have ha_cj : 4 * CJ + 1 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have ha100 : 100 ≤ a := ha₀100.trans ha
  have ha_pos : 0 < a := by linarith
  have ha_ge1 : 1 ≤ a := by linarith
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha_ge1
  set J1K : ℕ := 2 * airyJMax C1 a + airyKn Cstar a
  set MΦ : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hMΦ0 : 0 ≤ MΦ := integral_nonneg fun _ => abs_nonneg _
  -- Bound `(J1K + 1) * a^{-2} ≤ 1`
  have hcount : ((J1K + 1 : ℕ) : ℝ) * a ^ (-(2 : ℝ)) ≤ 1 := by
    have hJ1K_le_J2 : J1K ≤ airyJ2 C1 Cstar a := by unfold airyJ2; omega
    have hΔ := hJ2 ha_j2 hJ1K_le_J2
    have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
      have := Real.log_le_rpow_div ha_pos.le (by norm_num : (0 : ℝ) < 1 / 2); linarith
    have hlog13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
      norm_num at h1
      have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact h1.trans (mul_le_mul_of_nonneg_right h213 (by positivity))
    have hJ1K_real : (J1K : ℝ) ≤ 4 * CJ * a := by
      have h1 : (J1K : ℝ) ≤ (2 * a) * (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * a)] at hΔ; linarith
      have hp : a * a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) ≤ a := by
        have hsum : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
          rw [← Real.rpow_add ha_pos]; norm_num
        have hle1 : a ^ (-(1 / 6 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg ha_pos.le]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow ha_ge1 (by norm_num))
        calc a * a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)
            = a * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
          _ = a * a ^ (-(1 / 6 : ℝ)) := by rw [hsum]
          _ ≤ a * 1 := mul_le_mul_of_nonneg_left hle1 ha_pos.le
          _ = a := mul_one a
      calc (J1K : ℝ)
          ≤ (2 * a) * (CJ * a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ))) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog13 (by positivity)) (by positivity))
        _ = 4 * CJ * (a * a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
        _ ≤ 4 * CJ * a := mul_le_mul_of_nonneg_left hp (by positivity)
    have hle_sq : ((J1K + 1 : ℕ) : ℝ) ≤ a ^ 2 := by
      push_cast
      nlinarith
    have ha_neg2 : a ^ (-(2 : ℝ)) = (a ^ 2)⁻¹ := by
      rw [Real.rpow_neg ha_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [ha_neg2, mul_inv_le_iff₀ (by positivity)]
    linarith
  -- Expand `∑_j D_j` and swap the finite sums
  have hsum_eq :
      ∑ j ∈ Finset.range (J1K + 1), airyD a Φ N μ Cstar j =
        ((J1K + 1 : ℕ) : ℝ) * a ^ (-(2 : ℝ)) * MΦ +
          ∑ k ∈ Finset.range (airyKn Cstar a + 1),
            (3 : ℝ)⁻¹ ^ k * ∑ j ∈ Finset.range (J1K + 1), airyBandMass a Φ N μ j k := by
    unfold airyD
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
  rw [hsum_eq]
  have hpart1 : ((J1K + 1 : ℕ) : ℝ) * a ^ (-(2 : ℝ)) * MΦ ≤ 1 * MΦ :=
    mul_le_mul_of_nonneg_right hcount hMΦ0
  have hpart2 :
      ∑ k ∈ Finset.range (airyKn Cstar a + 1),
        (3 : ℝ)⁻¹ ^ k * ∑ j ∈ Finset.range (J1K + 1), airyBandMass a Φ N μ j k ≤
      (3 / 2 * C_band) * MΦ := by
    calc ∑ k ∈ Finset.range (airyKn Cstar a + 1),
          (3 : ℝ)⁻¹ ^ k * ∑ j ∈ Finset.range (J1K + 1), airyBandMass a Φ N μ j k
        ≤ ∑ k ∈ Finset.range (airyKn Cstar a + 1), (3 : ℝ)⁻¹ ^ k * (C_band * MΦ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_le : k ≤ airyKn Cstar a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact mul_le_mul_of_nonneg_left (hBand ha_band hNμ hk_le hΦ).2 (by positivity)
      _ = (∑ k ∈ Finset.range (airyKn Cstar a + 1), (3 : ℝ)⁻¹ ^ k) * (C_band * MΦ) := by
          rw [← Finset.sum_mul]
      _ ≤ (3 / 2) * (C_band * MΦ) :=
          mul_le_mul_of_nonneg_right (sum_inv_three_pow_le _) (by positivity)
      _ = (3 / 2 * C_band) * MΦ := by ring
  dsimp only [C]
  linarith

/-- Slit-integrability bridge from the real band `[-L_n, 0]` to `(-√L_n, √L_n)` under `u = -t²`. -/
lemma integrableOn_airyFHatSlit_of_band {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} {N μ j k : ℕ}
    (hint : IntegrableOn (fun u : ℝ => ‖airyFHatBand a Φ N μ j k u‖) (Icc (-airyLn a) 0)) :
    IntegrableOn (fun t : ℝ => |t| * ‖airyFHatSlit a Φ N μ j k t‖)
      (Ioo (-√(airyLn a)) (√(airyLn a))) := by
  set L : ℝ := airyLn a with hL_def
  have hL_pos : 0 < L := Real.rpow_pos_of_pos ha _
  set R : ℝ := √L with hR_def
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hL_pos
  have hR_sq : R ^ 2 = L := Real.sq_sqrt hL_pos.le
  set f : ℝ → ℝ := fun t => |t| * ‖airyFHatSlit a Φ N μ j k t‖
  have hint_Ioo : IntegrableOn (fun u : ℝ => ‖airyFHatBand a Φ N μ j k u‖) (Ioo (-L) 0) :=
    hint.mono_set Ioo_subset_Icc_self
  have himg_sq : (fun t : ℝ => -t ^ 2) '' Ioo 0 R = Ioo (-L) 0 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht0, htR⟩, rfl⟩
      have htsq : t ^ 2 < R ^ 2 := by nlinarith
      exact ⟨by linarith [hR_sq], by nlinarith⟩
    · rintro ⟨hu1, hu2⟩
      refine ⟨√(-u), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
      · rw [hR_def]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
      · rw [Real.sq_sqrt (by linarith)]; ring
  have hinj_sq : InjOn (fun t : ℝ => -t ^ 2) (Ioo 0 R) := fun x hx y hy hxy => by
    nlinarith [hx.1, hy.1]
  have hderiv_sq : ∀ t ∈ Ioo 0 R, HasDerivWithinAt (fun t : ℝ => -t ^ 2) (-2 * t) (Ioo 0 R) t :=
    fun t _ => by
      have h := ((hasDerivAt_pow 2 t).neg).hasDerivWithinAt (s := Ioo 0 R)
      convert h using 1; simp
  have hpos_2f : IntegrableOn (fun t : ℝ => |-2 * t| • ‖airyFHatBand a Φ N μ j k (-t ^ 2)‖)
      (Ioo 0 R) := by
    rw [← himg_sq] at hint_Ioo
    exact (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hderiv_sq hinj_sq (fun u => ‖airyFHatBand a Φ N μ j k u‖)).mp hint_Ioo
  have hpos_f : IntegrableOn f (Ioo 0 R) := by
    have hcongr : EqOn (fun t : ℝ => (1 / 2 : ℝ) * (|-2 * t| • ‖airyFHatBand a Φ N μ j k (-t ^ 2)‖))
        f (Ioo 0 R) := by
      intro t ht
      dsimp only
      rw [airyFHatBand_neg_sq, smul_eq_mul, abs_of_neg (by linarith [ht.1] : -2 * t < 0)]
      dsimp only [f]
      rw [abs_of_pos ht.1]
      ring
    exact MeasureTheory.IntegrableOn.congr_fun (hpos_2f.const_mul (1 / 2 : ℝ)) hcongr measurableSet_Ioo
  have hneg_f : IntegrableOn f (Ioo (-R) 0) := by
    have himg_neg : (fun t : ℝ => -t) '' Ioo 0 R = Ioo (-R) 0 := by
      ext y; simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨t, ⟨ht0, htR⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨hy1, hy2⟩; exact ⟨-y, ⟨by linarith, by linarith⟩, by ring⟩
    rw [← himg_neg]
    have hf_even : ∀ t : ℝ, f (-t) = f t := fun t => by
      simp only [f, abs_neg, norm_airyFHatSlit_neg]
    have h1 : IntegrableOn (fun t : ℝ => |(-1 : ℝ)| • f (-t)) (Ioo 0 R) := by
      simpa [hf_even] using hpos_f
    exact (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun t _ => (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn f).mpr h1
  have hsplit : Ioo (-R) R =ᵐ[volume] Ioo (-R) 0 ∪ Ioo 0 R := by
    have hsub : (Ioo (-R) 0 ∪ Ioo 0 R) ⊆ Ioo (-R) R := by
      rintro x (hx | hx)
      · exact ⟨hx.1, hx.2.trans hR_pos⟩
      · exact ⟨(neg_lt_zero.mpr hR_pos).trans hx.1, hx.2⟩
    have hdiff : Ioo (-R) R \ (Ioo (-R) 0 ∪ Ioo 0 R) ⊆ ({0} : Set ℝ) := by
      rintro x ⟨hx1, hx2⟩
      simp only [Set.mem_union, Set.mem_Ioo, not_or, not_and_or, not_lt] at hx2
      simp only [Set.mem_singleton_iff]
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · exfalso; rcases hx2.1 with h1 | h1 <;> linarith [hx1.1]
      · rfl
      · exfalso; rcases hx2.2 with h1 | h1 <;> linarith [hx1.2]
    refine ae_eq_set.mpr ⟨measure_mono_null hdiff (measure_singleton 0), ?_⟩
    rw [Set.sdiff_eq_empty.mpr hsub]; simp
  exact (hneg_f.union hpos_f).congr_set_ae hsplit

/-! ### Section 2: Witness-parametric `eq:airypoly` and `k ≤ K_n` pointwise bound -/

/-- Witness-parametric polynomial row bound (`eq:airypoly`) with exponent `P = max Prow 6`
independent of `C_*`: given `(Crow, Prow)` from `rowG_bound`, any witness `(Em, E, S)`
satisfying `CriticalSlitCircleWitness` yields the `eq:airypoly` bound for EVERY `k : ℕ`. -/
private lemma airyFTilde_eqAirypoly_of_witness {Crow Prow v₁ Ccap KS KE Cη : ℝ}
    (hCrow : 0 < Crow) (hCη : 0 < Cη) (hKS : 0 < KS) (hKE : 0 < KE)
    (hRow : ∀ {κ a : ℝ} {N μ j k : ℕ} {Φ : ℝ × ℝ → ℝ} {Em Eh Tm : ℝ → ℝ} {KS' KE' : ℝ},
      CircleData κ a N μ j Φ Em Eh Tm KS' KE' →
      xiStar / 2 ≤ btOf κ ((j : ℝ) / (2 * a)) → btOf κ ((j : ℝ) / (2 * a)) ≤ xiStar →
      ∀ {b : ℂ}, b ∈ slitStrip (btOf κ ((j : ℝ) / (2 * a))) →
        ‖zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b‖ ≤ 1 →
        ‖rowG (btOf κ ((j : ℝ) / (2 * a))) a Φ N μ j k b‖ ≤
          Crow * (1 + (zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b).re⁻¹) ^ Prow *
            ((1 + √((k : ℝ) / a)) *
              ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
                ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a))) *
            Real.exp (a * slitHarmonicExt (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) ((j : ℝ) / (2 * a))
              (fun x => Tm (slitV (btOf κ ((j : ℝ) / (2 * a))) x))
              (fun t => Eh (edgeS (btOf κ ((j : ℝ) / (2 * a))) t))
              (zetaB (aOfBt (btOf κ ((j : ℝ) / (2 * a)))) b)))
    (hEta : ∀ {a Δ : ℝ}, 0 < a → 0 ≤ Δ → Δ ≤ xiStar ^ 2 / 2 →
      ∀ {u : ℂ}, a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0 →
        ‖airyChartEta a Δ u‖ ≤ Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖))
    {a : ℝ} (ha100 : 100 ≤ a) {r N μ k : ℕ}
    (hN : 6 ∣ N) (hN1 : 1 ≤ N) (hμ : 1 ≤ μ) (hNμ : (N + μ : ℝ) ≤ a)
    {Em E S : ℝ → ℝ}
    (hΔ_xi : (r : ℝ) / (2 * a) ≤ xiStar ^ 2 / 2)
    (hΔ_225 : (r : ℝ) / (2 * a) ≤ 2 / 25)
    (hΔ_eta : (r : ℝ) / (2 * a) ≤ 1 / (4 * Cη))
    (hW : CriticalSlitCircleWitness ((r : ℝ) / (2 * a)) v₁ Ccap KS KE Em E S)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {u : ℂ} (hslit : u ∈ Complex.slitPlane)
    (hu_rho0 : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0)
    (hu_eta : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 1 / (4 * Cη))
    (hu_alpha : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 1 / (2 * airyAlphaConst)) :
    let Δ := (r : ℝ) / (2 * a)
    let P := max Prow 6
    ‖airyFTilde a Φ N μ r k u‖ ≤
      (2 * (airyCV / betaTip) * Crow) * a ^ P * (1 + (k : ℝ) / a) *
        (1 + ((airyZeta a Δ u).re)⁻¹) ^ P *
        (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
        Real.exp (airyPotV a Δ E S u) := by
  intro Δ P
  have ha_ge1 : 1 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have hΔ0 : 0 ≤ Δ := by positivity
  have hbt_lo : xiStar / 2 ≤ btOf kappaStar Δ := btOf_kappaStar_ge hΔ_xi
  have hbt_hi : btOf kappaStar Δ ≤ xiStar := btOf_kappaStar_le hΔ0
  have hbt_pos : 0 < btOf kappaStar Δ := by linarith [xiStar_pos]
  have hκ_sub : 0 < kappaStar - 2 * Δ := by unfold kappaStar; nlinarith [xiStar_pos]
  have hCD := hW.toCircleData rfl ha100 hN hN1 hμ hNμ hΔ_225 hκ_sub hΦ hKS.le hKE.le
  have hb_mem : airyB a Δ u ∈ slitStrip (btOf kappaStar Δ) :=
    airyB_mem_slitStrip ha_pos hΔ0 hΔ_xi hu_rho0 hslit
  have hζ_le1 : ‖airyZeta a Δ u‖ ≤ 1 := by
    have hη_le : ‖airyChartEta a Δ u‖ ≤ 1 / 2 := by
      calc ‖airyChartEta a Δ u‖ ≤ Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) :=
            hEta ha_pos hΔ0 hΔ_xi hu_rho0
        _ ≤ Cη * (1 / (4 * Cη) + 1 / (4 * Cη)) := mul_le_mul_of_nonneg_left (by linarith) hCη.le
        _ = 1 / 2 := by field_simp [hCη.ne']; ring
    have hsq := airyZeta_norm_sq_le_of_sq (ζ := airyZeta a Δ u) ha_pos hΔ0 hΔ_xi hu_rho0 hη_le
      (by unfold airyZeta; rw [zetaB_sq_eq])
    have hαC := airyAlphaConst_pos
    have hsq1 : ‖airyZeta a Δ u‖ ^ 2 ≤ 1 := by
      calc ‖airyZeta a Δ u‖ ^ 2 ≤ 3 / 2 * airyAlpha a * ‖u‖ := hsq.1
        _ = 3 / 2 * airyAlphaConst * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
              rw [airyAlpha_eq_const ha_pos]; ring
        _ ≤ 3 / 2 * airyAlphaConst * (1 / (2 * airyAlphaConst)) :=
              mul_le_mul_of_nonneg_left hu_alpha (by positivity)
        _ = 3 / 4 := by field_simp [hαC.ne']; ring
        _ ≤ 1 := by norm_num
    nlinarith only [hsq1, norm_nonneg (airyZeta a Δ u)]
  have hrow_bd := hRow (k := k) hCD hbt_lo hbt_hi hb_mem hζ_le1
  have hpot := airyPotV_eq_slitHarmonicExt (E := E) ha_pos hΔ0 hΔ_xi hKS.le hW.S_meas hW.S_lin hslit hu_rho0
  set MΦ : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hMΦ0 : 0 ≤ MΦ := integral_nonneg fun _ => abs_nonneg _
  have hζ_re : 0 < (airyZeta a Δ u).re := zetaB_re_pos hbt_pos hb_mem
  have hX1 : 1 ≤ 1 + ((airyZeta a Δ u).re)⁻¹ := by have := inv_pos.2 hζ_re; linarith
  have hXP : (1 + ((airyZeta a Δ u).re)⁻¹) ^ Prow ≤ (1 + ((airyZeta a Δ u).re)⁻¹) ^ P :=
    Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left Prow 6)
  have hsqrt_k : 1 + √((k : ℝ) / a) ≤ 2 * (1 + (k : ℝ) / a) := by
    have hk0 : 0 ≤ (k : ℝ) / a := by positivity
    have h1 : √((k : ℝ) / a) ≤ 1 + (k : ℝ) / a := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith only [sq_nonneg ((k : ℝ) / a), hk0]
    linarith only [h1, hk0]
  have hNμ_bd : (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) ≤ a ^ P := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have hμ0 : (0 : ℝ) ≤ (μ : ℝ) := by positivity
    have hNa : (N : ℝ) ≤ a := by linarith only [hNμ, hμ0]
    have hμa : (μ : ℝ) ≤ a := by linarith only [hNμ, hN0]
    have hlog2a : Real.log (2 + a) ≤ a := by
      have hx : 0 < √(2 + a) := Real.sqrt_pos.2 (by linarith only [ha100])
      have hsq : Real.log (2 + a) = 2 * Real.log (√(2 + a)) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (by linarith only [ha100])]
      have hl : Real.log (√(2 + a)) ≤ √(2 + a) - 1 := Real.log_le_sub_one_of_pos hx
      have hsqrt_le : 2 * √(2 + a) ≤ a := by
        have hsq2 : (2 * √(2 + a)) ^ 2 ≤ a ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith only [ha100])]; nlinarith only [ha100]
        nlinarith only [hsq2, Real.sqrt_nonneg (2 + a), ha100]
      linarith only [hsq, hl, hsqrt_le]
    have h6 : (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) ≤ a ^ 6 := by
      have hN2 : (N : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) hNa 2
      have hN2μ : (N : ℝ) ^ 2 * (μ : ℝ) ≤ a ^ 3 := by
        calc (N : ℝ) ^ 2 * (μ : ℝ) ≤ a ^ 2 * a := mul_le_mul hN2 hμa (by positivity) (by positivity)
          _ = a ^ 3 := by ring
      calc (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a)
          ≤ a ^ 3 * a ^ 2 * a := by
            gcongr
            exact Real.log_nonneg (by linarith)
        _ = a ^ 6 := by ring
    have ha6 : a ^ 6 ≤ a ^ P := by
      rw [← Real.rpow_natCast a 6]
      exact Real.rpow_le_rpow_of_exponent_le ha_ge1 (le_max_right Prow 6)
    exact h6.trans ha6
  have hpre_le : airyPrefactor a ≤ airyCV / betaTip := airyPrefactor_le ha_ge1
  rw [norm_airyFTilde ha_pos]
  have hexp_eq : Real.exp (12 * a * (spinLC Δ (airyB a Δ u)).re) *
      Real.exp (a * slitHarmonicExt (aOfBt (btOf kappaStar Δ)) Δ
        (fun x => S (slitV (btOf kappaStar Δ) x)) (fun t => E (edgeS (btOf kappaStar Δ) t))
        (airyZeta a Δ u)) = Real.exp (airyPotV a Δ E S u) := by
    rw [← Real.exp_add, hpot]; congr 1; ring
  have hCV := airyCV_pos; have hβ := betaTip_pos
  have hlognn : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  calc airyPrefactor a * Real.exp (12 * a * (spinLC Δ (airyB a Δ u)).re) *
        ‖rowG (btOf kappaStar Δ) a Φ N μ r k (airyB a Δ u)‖
      ≤ (airyCV / betaTip) * Real.exp (12 * a * (spinLC Δ (airyB a Δ u)).re) *
          (Crow * (1 + ((airyZeta a Δ u).re)⁻¹) ^ Prow *
            ((1 + √((k : ℝ) / a)) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * MΦ)) *
            Real.exp (a * slitHarmonicExt (aOfBt (btOf kappaStar Δ)) Δ
              (fun x => S (slitV (btOf kappaStar Δ) x)) (fun t => E (edgeS (btOf kappaStar Δ) t))
              (airyZeta a Δ u))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hpre_le (Real.exp_pos _).le) hrow_bd
          (norm_nonneg _) (by positivity)
    _ = (airyCV / betaTip) * Crow * (1 + ((airyZeta a Δ u).re)⁻¹) ^ Prow *
          (1 + √((k : ℝ) / a)) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a)) * MΦ *
          (Real.exp (12 * a * (spinLC Δ (airyB a Δ u)).re) *
            Real.exp (a * slitHarmonicExt (aOfBt (btOf kappaStar Δ)) Δ
              (fun x => S (slitV (btOf kappaStar Δ) x)) (fun t => E (edgeS (btOf kappaStar Δ) t))
              (airyZeta a Δ u))) := by ring
    _ = (airyCV / betaTip) * Crow * (1 + ((airyZeta a Δ u).re)⁻¹) ^ Prow *
          (1 + √((k : ℝ) / a)) * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a)) * MΦ *
          Real.exp (airyPotV a Δ E S u) := by rw [hexp_eq]
    _ ≤ (airyCV / betaTip) * Crow * (1 + ((airyZeta a Δ u).re)⁻¹) ^ P *
          (2 * (1 + (k : ℝ) / a)) * a ^ P * MΦ * Real.exp (airyPotV a Δ E S u) := by
        gcongr
    _ = (2 * (airyCV / betaTip) * Crow) * a ^ P * (1 + (k : ℝ) / a) *
          (1 + ((airyZeta a Δ u).re)⁻¹) ^ P * MΦ * Real.exp (airyPotV a Δ E S u) := by ring

/-- Pointwise bound for `\widehat{\mathcal F}^{(k)}_{n, j}(u)` (`k ≤ K_n`) from `eq:L41` and
`P_y ≤ 1 / (π y)` (`spinnotes:L7`(4), lines 1110–1117). -/
private lemma airyFHat_pointwise_of_eqL41 {a C₁ C₂ Cstar : ℝ} (ha1 : 1 ≤ a) (_hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) {Φ : ℝ × ℝ → ℝ} {N μ j k : ℕ} {E S : ℝ → ℝ}
    (hk : k ≤ airyKn Cstar a)
    (h1C : 1 + C₁ * a ^ (-(1 / 13 : ℝ)) ≤ 2)
    (hband_int : IntegrableOn (fun u : ℝ => ‖airyFHatBand a Φ N μ j k u‖) (Icc (-airyLn a) 0))
    {u : ℂ} (hslit : u ∈ Complex.slitPlane) (hu1 : 1 ≤ ‖u‖)
    (hL41 :
      let z : ℂ := Complex.I * csqrt u
      IntegrableOn (fun t : ℝ => poissonKernel z.re z.im t * |t| *
        ‖airyFHatSlit a Φ N μ j k t‖) (Ioo (-√(airyLn a)) (√(airyLn a))) ∧
      ‖z‖ * ‖airyFHat a Φ N μ j k (-z ^ 2)‖ ≤
        (1 + C₁ * a ^ (-(1 / 13 : ℝ))) * Real.exp (airyPotV a ((j : ℝ) / (2 * a)) E S (-z ^ 2)) *
          ((∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
              poissonKernel z.re z.im t * |t| * ‖airyFHatSlit a Φ N μ j k t‖) +
            C₂ * a ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
              (z.im / √(airyLn a)))) :
    ‖airyFHat a Φ N μ j k u‖ ≤
      (2 * max π⁻¹ C₂) * airyD a Φ N μ Cstar j * (3 : ℝ) ^ k *
        (1 + ((csqrt u).re)⁻¹) * Real.exp (airyPotV a ((j : ℝ) / (2 * a)) E S u) := by
  have ha0 : 0 < a := by linarith
  set z : ℂ := Complex.I * csqrt u with hz_def
  set y : ℝ := (csqrt u).re with hy_def
  have hy_pos : 0 < y := csqrt_re_pos_of_mem_slitPlane hslit
  have hzim : z.im = y := by simp [hz_def, hy_def]
  have hneg_sq : -z ^ 2 = u := by rw [hz_def, mul_pow, Complex.I_sq, csqrt_sq]; ring
  have hz_norm_sq : ‖z‖ ^ 2 = ‖u‖ := by
    rw [hz_def, norm_mul, Complex.norm_I, one_mul, norm_csqrt_sq]
  have hz_ge1 : 1 ≤ ‖z‖ := by
    have : (1 : ℝ) ^ 2 ≤ ‖z‖ ^ 2 := by rw [one_pow, hz_norm_sq]; exact hu1
    nlinarith [norm_nonneg z]
  have hz_pos : 0 < ‖z‖ := by linarith
  have hylz : y ≤ ‖z‖ := by
    rw [← hzim]; exact (le_abs_self _).trans (Complex.abs_im_le_norm z)
  have hLn_ge1 : 1 ≤ airyLn a := Real.one_le_rpow ha1 (by norm_num)
  have hsqrtL_ge1 : 1 ≤ √(airyLn a) := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt hLn_ge1
  have hsqrtL_pos : 0 < √(airyLn a) := by linarith
  obtain ⟨hint_pk, hbd_L41⟩ := hL41
  rw [hneg_sq, hzim] at hbd_L41
  have hslit_int := integrableOn_airyFHatSlit_of_band ha0 hband_int
  -- Bound near-slit integral by `(π * y)⁻¹ * B_{j, k}`
  have hnear_le :
      (∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
        poissonKernel z.re y t * |t| * ‖airyFHatSlit a Φ N μ j k t‖) ≤
      π⁻¹ * y⁻¹ * airyBandMass a Φ N μ j k := by
    rw [← airyBandMass_eq_slit_integral ha0 Φ N μ j k, ← MeasureTheory.integral_const_mul]
    have hpt : ∀ t ∈ Ioo (-√(airyLn a)) (√(airyLn a)),
        poissonKernel z.re y t * |t| * ‖airyFHatSlit a Φ N μ j k t‖ ≤
          π⁻¹ * y⁻¹ * (|t| * ‖airyFHatSlit a Φ N μ j k t‖) := by
      intro t _
      have hpk := poissonKernel_le_inv_pi_mul_y (x := z.re) hy_pos t
      have hinv : 1 / (π * y) = π⁻¹ * y⁻¹ := by rw [one_div, mul_inv]
      rw [hinv] at hpk
      have hnn : 0 ≤ |t| * ‖airyFHatSlit a Φ N μ j k t‖ := by positivity
      calc poissonKernel z.re y t * |t| * ‖airyFHatSlit a Φ N μ j k t‖
          = poissonKernel z.re y t * (|t| * ‖airyFHatSlit a Φ N μ j k t‖) := by ring
        _ ≤ (π⁻¹ * y⁻¹) * (|t| * ‖airyFHatSlit a Φ N μ j k t‖) :=
            mul_le_mul_of_nonneg_right hpk hnn
    refine MeasureTheory.setIntegral_mono_on ?_ (hslit_int.const_mul _) measurableSet_Ioo hpt
    simpa only [hzim] using hint_pk
  set MΦ : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hMΦ0 : 0 ≤ MΦ := integral_nonneg fun _ => abs_nonneg _
  set D : ℝ := airyD a Φ N μ Cstar j
  have hD0 : 0 ≤ D := airyD_nonneg ha0.le Φ N μ Cstar j
  have hB_le : airyBandMass a Φ N μ j k ≤ (3 : ℝ) ^ k * D :=
    airyBandMass_le_three_pow_mul_airyD ha0.le Φ N μ Cstar j hk
  have ha2M_le : a ^ (-(2 : ℝ)) * MΦ ≤ D := a_inv_sq_mul_M_le_airyD a Φ N μ Cstar j
  have h3k_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hfar_div : C₂ * a ^ (-(2 : ℝ)) * MΦ * (y / √(airyLn a)) / ‖z‖ ≤ C₂ * D * (3 : ℝ) ^ k := by
    have hyz : y / √(airyLn a) / ‖z‖ ≤ 1 := by
      have h1 : y / √(airyLn a) ≤ y := div_le_self hy_pos.le hsqrtL_ge1
      have h2 : y / √(airyLn a) ≤ ‖z‖ := h1.trans hylz
      exact (div_le_one hz_pos).mpr h2
    calc C₂ * a ^ (-(2 : ℝ)) * MΦ * (y / √(airyLn a)) / ‖z‖
        = C₂ * (a ^ (-(2 : ℝ)) * MΦ) * (y / √(airyLn a) / ‖z‖) := by ring
      _ ≤ C₂ * D * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ha2M_le hC₂.le) hyz (by positivity) (by positivity)
      _ = C₂ * D := mul_one _
      _ ≤ C₂ * D * (3 : ℝ) ^ k := le_mul_of_one_le_right (by positivity) h3k_ge1
  have hnear_div :
      (∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
        poissonKernel z.re y t * |t| * ‖airyFHatSlit a Φ N μ j k t‖) / ‖z‖ ≤
      π⁻¹ * D * (3 : ℝ) ^ k * y⁻¹ := by
    have hnn : 0 ≤ ∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
        poissonKernel z.re y t * |t| * ‖airyFHatSlit a Φ N μ j k t‖ :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun t _ =>
        mul_nonneg (mul_nonneg (poissonKernel_nonneg hy_pos.le t) (abs_nonneg t)) (norm_nonneg _)
    calc (∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
            poissonKernel z.re y t * |t| * ‖airyFHatSlit a Φ N μ j k t‖) / ‖z‖
        ≤ ∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
            poissonKernel z.re y t * |t| * ‖airyFHatSlit a Φ N μ j k t‖ :=
          div_le_self hnn hz_ge1
      _ ≤ π⁻¹ * y⁻¹ * airyBandMass a Φ N μ j k := hnear_le
      _ ≤ π⁻¹ * y⁻¹ * ((3 : ℝ) ^ k * D) := mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = π⁻¹ * D * (3 : ℝ) ^ k * y⁻¹ := by ring
  have hbrack :
      ((∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
          poissonKernel z.re y t * |t| * ‖airyFHatSlit a Φ N μ j k t‖) +
        C₂ * a ^ (-(2 : ℝ)) * MΦ * (y / √(airyLn a))) / ‖z‖ ≤
      max π⁻¹ C₂ * D * (3 : ℝ) ^ k * (1 + y⁻¹) := by
    rw [add_div]
    have h1 : π⁻¹ * D * (3 : ℝ) ^ k * y⁻¹ ≤ max π⁻¹ C₂ * D * (3 : ℝ) ^ k * y⁻¹ := by
      gcongr; exact le_max_left _ _
    have h2 : C₂ * D * (3 : ℝ) ^ k ≤ max π⁻¹ C₂ * D * (3 : ℝ) ^ k := by
      gcongr; exact le_max_right _ _
    linarith
  have hdiv := (le_div_iff₀' hz_pos).mpr hbd_L41
  rw [mul_div_assoc] at hdiv
  have hbrack_nn : 0 ≤ ((∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
      poissonKernel z.re y t * |t| * ‖airyFHatSlit a Φ N μ j k t‖) +
      C₂ * a ^ (-(2 : ℝ)) * MΦ * (y / √(airyLn a))) / ‖z‖ := by
    have hnn1 : 0 ≤ ∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
        poissonKernel z.re y t * |t| * ‖airyFHatSlit a Φ N μ j k t‖ :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun t _ =>
        mul_nonneg (mul_nonneg (poissonKernel_nonneg hy_pos.le t) (abs_nonneg t)) (norm_nonneg _)
    positivity
  calc ‖airyFHat a Φ N μ j k u‖
      ≤ (1 + C₁ * a ^ (-(1 / 13 : ℝ))) * Real.exp (airyPotV a ((j : ℝ) / (2 * a)) E S u) *
          (((∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
              poissonKernel z.re y t * |t| * ‖airyFHatSlit a Φ N μ j k t‖) +
            C₂ * a ^ (-(2 : ℝ)) * MΦ * (y / √(airyLn a))) / ‖z‖) := hdiv
    _ ≤ (2 * Real.exp (airyPotV a ((j : ℝ) / (2 * a)) E S u)) *
          (max π⁻¹ C₂ * D * (3 : ℝ) ^ k * (1 + y⁻¹)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1C (Real.exp_pos _).le) hbrack hbrack_nn (by positivity)
    _ = (2 * max π⁻¹ C₂) * D * (3 : ℝ) ^ k * (1 + y⁻¹) *
          Real.exp (airyPotV a ((j : ℝ) / (2 * a)) E S u) := by ring

/-! ### Section 3: Pointwise inverse bound `eq:L-pointwise-inverse` -/

/-- **Pointwise inverse bound (`eq:L-pointwise-inverse`, `spinnotes:L7`(4), lines 1109–1145):**
for any fixed `K₂, C₁ > 0`, there exists a threshold `C_{*0} > 0` (depending only on
`SpinZEnclosures`, `K₂`, `C₁` — non-circularly) such that for every `C_* ≥ C_{*0}`, there exist
`a₀ ≥ 100`, `C > 0`, `P ≥ 1`, and witness parameters `(v₁, C_cap, K_S, K_E)` such that for all
`a ≥ a₀` and `j ≤ J_1 + K_n`, there exist critical-slit witnesses `(Em, E, S)` for which,
uniformly for `6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`, `Φ ∈ SpinTestClass a`, and every
`u ∈ Complex.slitPlane` with `1 ≤ ‖u‖ ≤ K₂ (log a)^{2/3}`:
`‖\widetilde H_j(u)‖ ≤ C D_j (1 + y⁻¹)^P exp(V_j(u) + 8 a Δ_j ‖ζ_j(u)‖²)`,
where `y = Re(csqrt u) = Im √(-u) > 0` and `D_j = airyD a Φ N μ C_* j` keeps `M[Φ]` explicit. -/
theorem spinZ_L7_pointwise_inverse (E_enc : SpinZEnclosures) {K2 C1 : ℝ}
    (hK2 : 0 < K2) (hC1 : 0 < C1) :
    ∃ Cstar₀ : ℝ, 0 < Cstar₀ ∧
      ∀ {Cstar : ℝ}, Cstar₀ ≤ Cstar →
        ∃ a₀ C P v₁ Ccap KS KE : ℝ,
          100 ≤ a₀ ∧ 0 < C ∧ 1 ≤ P ∧ 0 < v₁ ∧ v₁ ≤ 1 / 2 ∧ 0 ≤ Ccap ∧ 0 < KS ∧ 0 < KE ∧
          ∀ {a : ℝ}, a₀ ≤ a → ∀ {j : ℕ}, j ≤ 2 * airyJMax C1 a + airyKn Cstar a →
            let Δ := (j : ℝ) / (2 * a)
            ∃ Em E S : ℝ → ℝ, CriticalSlitCircleWitness Δ v₁ Ccap KS KE Em E S ∧
              ∀ {N μ : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
              ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
              ∀ {u : ℂ}, u ∈ Complex.slitPlane → 1 ≤ ‖u‖ → ‖u‖ ≤ K2 * (Real.log a) ^ (2 / 3 : ℝ) →
                ‖airyHShifted a Φ N μ j 0 u‖ ≤
                  C * airyD a Φ N μ Cstar j * (1 + ((csqrt u).re)⁻¹) ^ P *
                    Real.exp (airyPotV a Δ E S u + 8 * a * Δ * ‖airyZeta a Δ u‖ ^ 2) := by
  -- Extract all `C_*`-independent parameters FIRST to guarantee non-circularity of `C_{*0}`.
  obtain ⟨Crow, Prow, hCrow, _, hRow⟩ :=
    rowG_bound E_enc.k1_pos (bt_lo := xiStar / 2) (B0 := xiStar) (Z := 1)
      (by linarith [xiStar_pos]) xiStar_pos.le zero_lt_one
  obtain ⟨δ_c, ρ_c, Cjet, hδ_c, hρ_c, hCjet, hCauchy32⟩ := spinZ_L7_part2_cauchy_three_halves
  obtain ⟨δ6, hδ6, hCauchy6⟩ := spinZ_L7_part2_cauchy_six_q0
  obtain ⟨ρw, clo, hρw, hclo, hρw_le, hZeta_re⟩ := airyZeta_re_ge_csqrt_re
  obtain ⟨Cη, hCη, hEta⟩ := airyChartEta_bound
  obtain ⟨a_j1, CJ1, _, hCJ1, hJ1⟩ := airyJ2_div_two_a_le hC1 zero_lt_one
  have hcg := cg_pos; have hαC := airyAlphaConst_pos
  set P : ℝ := max Prow 6 with hP_def
  have hP1 : 1 ≤ P := le_trans (by norm_num) (le_max_right Prow 6)
  set CL1 : ℝ := cg * airyAlphaConst * CJ1
  set C0 : ℝ := Cjet * CL1 * K2
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  set Cstar₀ : ℝ := (4 / 3 * P + C0 + 2) / Real.log (3 / 2 : ℝ) + 1
  have hCstar₀_pos : 0 < Cstar₀ := by positivity
  refine ⟨Cstar₀, hCstar₀_pos, ?_⟩
  intro Cstar hCstar_ge
  have hCstar_pos : 0 < Cstar := lt_of_lt_of_le hCstar₀_pos hCstar_ge
  obtain ⟨a_l41, C₁_l41, C₂_l41, v₁, Ccap, KS, KE, ha_l41_100, hC₁_l41, hC₂_l41,
    hv₁, hv₁h, hCcap, hKS, hKE, hL41⟩ := spinZ_L7_eqL41 E_enc hK2 hC1 hCstar_pos
  obtain ⟨a_band, _, ha_band100, _, hBand⟩ := spinZ_L7_band_mass hC1 hCstar_pos
  -- Smallness thresholds independent of `a`
  set δm : ℝ := min (min (min (xiStar ^ 2 / 2) (2 / 25)) (1 / (4 * Cη))) δ_c
  have hδm_pos : 0 < δm :=
    lt_min (lt_min (lt_min (by have := xiStar_pos; positivity) (by norm_num)) (by positivity)) hδ_c
  set ζ_max : ℝ := min 1 δ6
  have hζ_max_pos : 0 < ζ_max := lt_min zero_lt_one hδ6
  set ρm : ℝ := min (min (min ρw ρ_c) (1 / (4 * Cη))) (min (1 / (2 * airyAlphaConst)) (ζ_max ^ 2 / (2 * airyAlphaConst)))
  have hρm_pos : 0 < ρm :=
    lt_min (lt_min (lt_min hρw hρ_c) (by positivity)) (lt_min (by positivity) (by positivity))
  set a₀ : ℝ := max (max (max a_l41 a_band) (max a_j1 (Real.exp 1)))
    (max (max (Cstar ^ 6) ((2 * CJ1 / δm) ^ 6))
      (max (max ((4 * K2 / ρm) ^ 3) ((2 * Cstar + 2) ^ 2)) (C₁_l41 ^ 13)))
  have ha₀100 : 100 ≤ a₀ :=
    ha_l41_100.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  set Cpoly : ℝ := 2 * (airyCV / betaTip) * Crow
  have hCpoly_pos : 0 < Cpoly := by have := airyCV_pos; have := betaTip_pos; positivity
  set Czeta : ℝ := max 1 clo⁻¹
  have hCzeta1 : 1 ≤ Czeta := le_max_left _ _
  have hCzeta_pos : 0 < Czeta := by linarith
  set C_head : ℝ := 4 * max π⁻¹ C₂_l41
  set C_tail : ℝ := 18 * Cpoly * Czeta ^ P
  set C_tot : ℝ := C_head + C_tail
  have hC_tot_pos : 0 < C_tot := by positivity
  refine ⟨a₀, C_tot, P, v₁, Ccap, KS, KE, ha₀100, hC_tot_pos, hP1, hv₁, hv₁h, hCcap, hKS, hKE, ?_⟩
  intro a ha j hj Δ
  -- Unpack all thresholds on `a`
  have ha_l41 : a_l41 ≤ a := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ha
  have ha_band : a_band ≤ a := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ha
  have ha_j1 : a_j1 ≤ a := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha
  have hae : Real.exp 1 ≤ a := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha
  have ha_C6 : Cstar ^ 6 ≤ a := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans ha
  have ha_δm : (2 * CJ1 / δm) ^ 6 ≤ a := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans ha
  have ha_ρm : (4 * K2 / ρm) ^ 3 ≤ a := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ha
  have ha_Kn : (2 * Cstar + 2) ^ 2 ≤ a := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ha
  have ha_C13 : C₁_l41 ^ 13 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans ha
  have ha100 : 100 ≤ a := ha₀100.trans ha
  have ha_ge1 : 1 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have hlog1 : 1 ≤ Real.log a := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) hae
  have hlog0 : 0 ≤ Real.log a := by linarith
  have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div ha_pos.le (by norm_num : (0 : ℝ) < 1 / 2); linarith
  have hlog_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
    norm_num at h1
    have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact h1.trans (mul_le_mul_of_nonneg_right h213 (by positivity))
  have hlog_23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 4 * a ^ (1 / 3 : ℝ) := by
    have hsq : (Real.log a) ^ (2 / 3 : ℝ) = ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0]; norm_num
    rw [hsq]
    have hsq2 : (2 * a ^ (1 / 6 : ℝ)) ^ 2 = 4 * a ^ (1 / 3 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]; norm_num
    rw [← hsq2]; exact pow_le_pow_left₀ (by positivity) hlog_13 2
  -- `j ≤ airyJ2 C1 Cstar a` AND `j ≤ airyJ2 C1 1 a`
  have hj_J2 : j ≤ airyJ2 C1 Cstar a := by unfold airyJ2; omega
  have hj_J2_one : j ≤ airyJ2 C1 1 a := hj.trans (airyJ1Kn_le_airyJ2_one hCstar_pos ha_ge1 ha_C6)
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔ_bd : Δ ≤ CJ1 * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hJ1 ha_j1 hj_J2_one
  have hΔ_le_δm : Δ ≤ δm := by
    have h1 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (-(1 / 6 : ℝ)) := by
      have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)
          ≤ a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_13 (by positivity)
        _ = 2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
        _ = 2 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
    have h3 : 2 * CJ1 / δm ≤ a ^ (1 / 6 : ℝ) := by
      calc 2 * CJ1 / δm = ((2 * CJ1 / δm) ^ 6) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) ha_δm (by norm_num)
    have h4 : 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) ≤ δm := by
      rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      rw [div_le_iff₀ hδm_pos] at h3; linarith
    calc Δ ≤ CJ1 * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hΔ_bd
      _ = CJ1 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ CJ1 * (2 * a ^ (-(1 / 6 : ℝ))) := mul_le_mul_of_nonneg_left h1 hCJ1.le
      _ = 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) := by ring
      _ ≤ δm := h4
  have hΔ_xi : Δ ≤ xiStar ^ 2 / 2 :=
    hΔ_le_δm.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hΔ_225 : Δ ≤ 2 / 25 :=
    hΔ_le_δm.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hΔ_eta : Δ ≤ 1 / (4 * Cη) := hΔ_le_δm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hΔ_c : Δ ≤ δ_c := hΔ_le_δm.trans (min_le_right _ _)
  -- Obtain the SINGLE critical-slit witness `(Em, E, S)` from `spinZ_L7_eqL41`
  obtain ⟨Em, E, S, hW, hL41_j⟩ := hL41 ha_l41 hj_J2
  refine ⟨Em, E, S, hW, ?_⟩
  intro N μ hN hN1 hμ hNμ Φ hΦ u hslit hu1 hu_K2
  set y : ℝ := (csqrt u).re
  have hy_pos : 0 < y := csqrt_re_pos_of_mem_slitPlane hslit
  have hy1 : 1 ≤ 1 + y⁻¹ := by have := inv_pos.mpr hy_pos; linarith
  -- Smallness of `a^{-2/3} ‖u‖ ≤ ρm`
  have hu_ρm : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ ρm := by
    have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have h1 : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 4 * K2 * a ^ (-(1 / 3 : ℝ)) := by
      calc a ^ (-(2 / 3 : ℝ)) * ‖u‖
          ≤ a ^ (-(2 / 3 : ℝ)) * (K2 * (Real.log a) ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hu_K2 (by positivity)
        _ ≤ a ^ (-(2 / 3 : ℝ)) * (K2 * (4 * a ^ (1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_23 hK2.le) (by positivity)
        _ = 4 * K2 * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
        _ = 4 * K2 * a ^ (-(1 / 3 : ℝ)) := by rw [hp]
    have h3 : 4 * K2 / ρm ≤ a ^ (1 / 3 : ℝ) := by
      calc 4 * K2 / ρm = ((4 * K2 / ρm) ^ 3) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) ha_ρm (by norm_num)
    have h4 : 4 * K2 * a ^ (-(1 / 3 : ℝ)) ≤ ρm := by
      rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      rw [div_le_iff₀ hρm_pos] at h3; linarith
    exact h1.trans h4
  have hu_ρw : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ ρw :=
    hu_ρm.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hu_ρc : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ ρ_c :=
    hu_ρm.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hu_eta : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 1 / (4 * Cη) :=
    hu_ρm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hu_alpha : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ 1 / (2 * airyAlphaConst) :=
    hu_ρm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu_ζmax : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ ζ_max ^ 2 / (2 * airyAlphaConst) :=
    hu_ρm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hu_rho0 : a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤ airyChartRho0 := hu_ρw.trans hρw_le
  -- Chart facts at `(j, u)`: `0 < Re ζ`, `‖ζ‖ ≤ δ6`, `Re ζ ≥ clo * a^{-1/3} * y`
  set ζ : ℂ := airyZeta a Δ u
  have hbt_pos : 0 < btOf kappaStar Δ := by linarith [btOf_kappaStar_ge hΔ_xi, xiStar_pos]
  have hb_mem : airyB a Δ u ∈ slitStrip (btOf kappaStar Δ) :=
    airyB_mem_slitStrip ha_pos hΔ0 hΔ_xi hu_rho0 hslit
  have hζ_re_pos : 0 < ζ.re := zetaB_re_pos hbt_pos hb_mem
  have hζ_sq_eq : ζ ^ 2 = chartSq (btOf kappaStar Δ) ((btOf kappaStar Δ : ℂ) - airyB a Δ u) := by
    unfold ζ airyZeta; rw [zetaB_sq_eq]
  have hζ_le_δ6 : ‖ζ‖ ≤ δ6 := by
    have hη_le : ‖airyChartEta a Δ u‖ ≤ 1 / 2 := by
      calc ‖airyChartEta a Δ u‖ ≤ Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖u‖) :=
            hEta ha_pos hΔ0 hΔ_xi hu_rho0
        _ ≤ Cη * (1 / (4 * Cη) + 1 / (4 * Cη)) := mul_le_mul_of_nonneg_left (by linarith) hCη.le
        _ = 1 / 2 := by field_simp [hCη.ne']; ring
    have hsq := airyZeta_norm_sq_le_of_sq ha_pos hΔ0 hΔ_xi hu_rho0 hη_le hζ_sq_eq
    have hsq_le : ‖ζ‖ ^ 2 ≤ ζ_max ^ 2 := by
      calc ‖ζ‖ ^ 2 ≤ 3 / 2 * airyAlpha a * ‖u‖ := hsq.1
        _ = 3 / 2 * airyAlphaConst * (a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
              rw [airyAlpha_eq_const ha_pos]; ring
        _ ≤ 3 / 2 * airyAlphaConst * (ζ_max ^ 2 / (2 * airyAlphaConst)) :=
              mul_le_mul_of_nonneg_left hu_ζmax (by positivity)
        _ = 3 / 4 * ζ_max ^ 2 := by field_simp [hαC.ne']; ring
        _ ≤ ζ_max ^ 2 := by nlinarith only [sq_nonneg ζ_max]
    exact (le_of_sq_le_sq hsq_le hζ_max_pos.le).trans (min_le_right _ _)
  have hζ_re_ge : clo * a ^ (-(1 / 3 : ℝ)) * y ≤ ζ.re :=
    hZeta_re ha_pos hΔ0 hΔ_xi hslit hu_ρw
  have hX_le : (1 + (ζ.re)⁻¹) ^ P ≤ Czeta ^ P * a ^ (P / 3) * (1 + y⁻¹) ^ P := by
    have hinv : (ζ.re)⁻¹ ≤ clo⁻¹ * a ^ (1 / 3 : ℝ) * y⁻¹ := by
      have h1 := inv_anti₀ (by positivity : 0 < clo * a ^ (-(1 / 3 : ℝ)) * y) hζ_re_ge
      rw [mul_inv, mul_inv, ← Real.rpow_neg ha_pos.le, neg_neg] at h1
      exact h1
    have ha13_ge1 : 1 ≤ a ^ (1 / 3 : ℝ) := Real.one_le_rpow ha_ge1 (by norm_num)
    have hbase : 1 + (ζ.re)⁻¹ ≤ Czeta * a ^ (1 / 3 : ℝ) * (1 + y⁻¹) := by
      have h1 : 1 ≤ Czeta * a ^ (1 / 3 : ℝ) := by nlinarith only [hCzeta1, ha13_ge1]
      have h2 : (ζ.re)⁻¹ ≤ Czeta * a ^ (1 / 3 : ℝ) * y⁻¹ := by
        refine hinv.trans ?_
        have : 0 ≤ a ^ (1 / 3 : ℝ) * y⁻¹ := by positivity
        calc clo⁻¹ * a ^ (1 / 3 : ℝ) * y⁻¹ = clo⁻¹ * (a ^ (1 / 3 : ℝ) * y⁻¹) := by ring
          _ ≤ Czeta * (a ^ (1 / 3 : ℝ) * y⁻¹) := mul_le_mul_of_nonneg_right (le_max_right _ _) this
          _ = Czeta * a ^ (1 / 3 : ℝ) * y⁻¹ := by ring
      linarith only [h1, h2]
    have hpow := Real.rpow_le_rpow (by positivity) hbase (by linarith only [hP1] : 0 ≤ P)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha_pos.le] at hpow
    rwa [show (1 / 3 : ℝ) * P = P / 3 by ring] at hpow
  -- Bound `Cjet * λ_j * ‖u‖ ≤ C0 * log a` (so `exp(Cjet * λ_j * ‖u‖) ≤ a ^ C0`)
  have hexp_C0 : Real.exp (Cjet * airyLambda a j * ‖u‖) ≤ a ^ C0 := by
    have hlam_eq : airyLambda a j = cg * airyAlphaConst * a ^ (1 / 3 : ℝ) * Δ := by
      have h1 := airyDelta_eq_lambda ha_pos j
      have hp : a ^ (1 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add ha_pos]; norm_num
      have hne : cg * airyAlphaConst ≠ 0 := (mul_pos hcg hαC).ne'
      calc airyLambda a j
          = cg * airyAlphaConst * a ^ (1 / 3 : ℝ) *
              ((cg * airyAlphaConst)⁻¹ * a ^ (-(1 / 3 : ℝ)) * airyLambda a j) := by
              rw [show cg * airyAlphaConst * a ^ (1 / 3 : ℝ) *
                ((cg * airyAlphaConst)⁻¹ * a ^ (-(1 / 3 : ℝ)) * airyLambda a j) =
                (cg * airyAlphaConst * (cg * airyAlphaConst)⁻¹) *
                (a ^ (1 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ))) * airyLambda a j by ring,
                mul_inv_cancel₀ hne, hp, one_mul, one_mul]
        _ = cg * airyAlphaConst * a ^ (1 / 3 : ℝ) * Δ := by rw [← h1]
    have hlam_bd : airyLambda a j ≤ CL1 * (Real.log a) ^ (1 / 3 : ℝ) := by
      have hp : a ^ (1 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add ha_pos]; norm_num
      rw [hlam_eq]
      calc cg * airyAlphaConst * a ^ (1 / 3 : ℝ) * Δ
          ≤ cg * airyAlphaConst * a ^ (1 / 3 : ℝ) *
              (CJ1 * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hΔ_bd (by positivity)
        _ = CL1 * (a ^ (1 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ))) * (Real.log a) ^ (1 / 3 : ℝ) := by
            dsimp only [CL1]; ring
        _ = CL1 * (Real.log a) ^ (1 / 3 : ℝ) := by rw [hp, mul_one]
    have hlog_add : (Real.log a) ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) = Real.log a := by
      rw [← Real.rpow_add (by linarith only [hlog1] : 0 < Real.log a)]; norm_num
    have h1 : Cjet * airyLambda a j * ‖u‖ ≤ C0 * Real.log a := by
      calc Cjet * airyLambda a j * ‖u‖
          ≤ Cjet * (CL1 * (Real.log a) ^ (1 / 3 : ℝ)) * (K2 * (Real.log a) ^ (2 / 3 : ℝ)) := by
            gcongr
        _ = C0 * ((Real.log a) ^ (1 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ)) := by
            dsimp only [C0]; ring
        _ = C0 * Real.log a := by rw [hlog_add]
    calc Real.exp (Cjet * airyLambda a j * ‖u‖)
        ≤ Real.exp (Real.log a * C0) := Real.exp_le_exp.mpr (by linarith only [h1])
      _ = a ^ C0 := by rw [Real.rpow_def_of_pos ha_pos]
  -- Exact inversion series `airyHShifted_inversion` (at `ℓ = 0`)
  set term : ℕ → ℂ := fun k =>
    (Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
      multCoeff (-(a * Δ)) (p4DataHat ζ).P k) * airyFTilde a Φ N μ j k u
  have hinv_eq : ∑' k : ℕ, term k = airyHShifted a Φ N μ j 0 u := by
    have h := airyHShifted_inversion (ℓ := 0) E_enc.k1_pos ha100 hN hN1 hμ hΔ_xi hΦ hslit hu_rho0
    simpa only [Nat.zero_add, term, ζ, Δ] using h
  set MΦ : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
  have hMΦ0 : 0 ≤ MΦ := integral_nonneg fun _ => abs_nonneg _
  set D : ℝ := airyD a Φ N μ Cstar j
  have hD0 : 0 ≤ D := airyD_nonneg ha_pos.le Φ N μ Cstar j
  set V : ℝ := airyPotV a Δ E S u
  -- General term bound (for summability and the `k > K_n` tail)
  set B_tail : ℝ := Cpoly * Czeta ^ P * a ^ (4 / 3 * P + C0) * MΦ * (1 + y⁻¹) ^ P * Real.exp V
  have hB_tail0 : 0 ≤ B_tail := by positivity
  have hterm_all : ∀ k : ℕ, ‖term k‖ ≤ (2 / 3 : ℝ) ^ k * (1 + (k : ℝ) / a) * B_tail := by
    intro k
    have hC32 := (hCauchy32 ha_pos hΔ_c hu_ρc hζ_re_pos.le hζ_sq_eq k).2
    have hFT := airyFTilde_eqAirypoly_of_witness (r := j) (k := k) hCrow hCη hKS hKE
      hRow hEta
      ha100 hN hN1 hμ hNμ hΔ_xi hΔ_225 hΔ_eta hW hΦ hslit hu_rho0 hu_eta hu_alpha
    have h23 : ((3 / 2 : ℝ)⁻¹) ^ k = (2 / 3 : ℝ) ^ k := by norm_num
    have ha_pow : a ^ P * a ^ (P / 3) * a ^ C0 = a ^ (4 / 3 * P + C0) := by
      rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]; congr 1; ring
    dsimp only [term]
    rw [norm_mul]
    calc ‖Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
            multCoeff (-(a * Δ)) (p4DataHat ζ).P k‖ * ‖airyFTilde a Φ N μ j k u‖
        ≤ ((3 / 2 : ℝ)⁻¹ ^ k * Real.exp (Cjet * airyLambda a j * ‖u‖)) *
            (Cpoly * a ^ P * (1 + (k : ℝ) / a) * (1 + (ζ.re)⁻¹) ^ P * MΦ * Real.exp V) :=
          mul_le_mul hC32 hFT (norm_nonneg _) (by positivity)
      _ = (2 / 3 : ℝ) ^ k * (1 + (k : ℝ) / a) * Cpoly * a ^ P *
            (1 + (ζ.re)⁻¹) ^ P * Real.exp (Cjet * airyLambda a j * ‖u‖) * MΦ * Real.exp V := by
          rw [h23]; ring
      _ ≤ (2 / 3 : ℝ) ^ k * (1 + (k : ℝ) / a) * Cpoly * a ^ P *
            (Czeta ^ P * a ^ (P / 3) * (1 + y⁻¹) ^ P) * a ^ C0 * MΦ * Real.exp V := by
          gcongr
      _ = (2 / 3 : ℝ) ^ k * (1 + (k : ℝ) / a) *
            (Cpoly * Czeta ^ P * (a ^ P * a ^ (P / 3) * a ^ C0) * MΦ * (1 + y⁻¹) ^ P * Real.exp V) := by
          ring
      _ = (2 / 3 : ℝ) ^ k * (1 + (k : ℝ) / a) * B_tail := by rw [ha_pow]
  -- Summability of `term`
  have hterm_summable : Summable term := by
    have hsum_maj := hasSum_two_thirds_one_add.mul_right B_tail
    refine Summable.of_norm_bounded (f := term) hsum_maj.summable fun k => ?_
    refine (hterm_all k).trans ?_
    have hka : (k : ℝ) / a ≤ (k : ℝ) := div_le_self (by positivity) ha_ge1
    have h1ka : 1 + (k : ℝ) / a ≤ 1 + (k : ℝ) := by linarith
    gcongr
  -- Split `∑' k, term k` at `Kn + 1`
  set Kn : ℕ := airyKn Cstar a
  have hsplit := hterm_summable.sum_add_tsum_nat_add (Kn + 1)
  rw [hinv_eq] at hsplit
  -- (A) Head bound: `∑ k ∈ range (Kn + 1), ‖term k‖ ≤ C_head * D * (1 + y⁻¹)^P * exp(V + 8 a Δ ‖ζ‖²)`
  have h1C : 1 + C₁_l41 * a ^ (-(1 / 13 : ℝ)) ≤ 2 := by
    have h1 : C₁_l41 ≤ a ^ (1 / 13 : ℝ) := by
      calc C₁_l41 = (C₁_l41 ^ 13) ^ (1 / 13 : ℝ) := by
            rw [← Real.rpow_natCast _ 13, ← Real.rpow_mul hC₁_l41.le]; norm_num
        _ ≤ a ^ (1 / 13 : ℝ) := Real.rpow_le_rpow (by positivity) ha_C13 (by norm_num)
    have h2 : C₁_l41 * a ^ (-(1 / 13 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith
    linarith
  have hhead_le :
      ‖∑ k ∈ Finset.range (Kn + 1), term k‖ ≤
        C_head * D * (1 + y⁻¹) ^ P * Real.exp (V + 8 * a * Δ * ‖ζ‖ ^ 2) := by
    have hpt : ∀ k ∈ Finset.range (Kn + 1),
        ‖term k‖ ≤ (2 : ℝ)⁻¹ ^ k *
          ((2 * max π⁻¹ C₂_l41) * D * (1 + y⁻¹) ^ P * Real.exp (V + 8 * a * Δ * ‖ζ‖ ^ 2)) := by
      intro k hk
      have hk_le : k ≤ Kn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      -- Rewrite `term k` in terms of `q0^k * e^{a Δ h_4} m_k^{(-1)}` and `airyFHat`
      have hterm_rw : term k =
          ((q0 : ℂ) ^ k * Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
            multCoeff (-(a * Δ)) (p4DataHat ζ).P k) * airyFHat a Φ N μ j k u := by
        dsimp only [term]
        unfold airyFHat
        have hq0ne : (q0 : ℂ) ≠ 0 := by exact_mod_cast q0_pos.ne'
        have hcancel : (q0 : ℂ) ^ k * ((q0 : ℂ)⁻¹ ^ k) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hq0ne, one_pow]
        calc (Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
                multCoeff (-(a * Δ)) (p4DataHat ζ).P k) * airyFTilde a Φ N μ j k u
            = ((q0 : ℂ) ^ k * ((q0 : ℂ)⁻¹ ^ k)) *
                ((Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
                  multCoeff (-(a * Δ)) (p4DataHat ζ).P k) * airyFTilde a Φ N μ j k u) := by
                rw [hcancel, one_mul]
          _ = ((q0 : ℂ) ^ k * Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
                multCoeff (-(a * Δ)) (p4DataHat ζ).P k) *
                ((q0 : ℂ)⁻¹ ^ k * airyFTilde a Φ N μ j k u) := by ring
      have hC6 := hCauchy6 ha_pos.le hΔ0 hζ_re_pos.le hζ_le_δ6 k
      have hband_int := (hBand ha_band hNμ hk_le hΦ).1 j hj
      have hL41_u :
          let z : ℂ := Complex.I * csqrt u
          IntegrableOn (fun t : ℝ => poissonKernel z.re z.im t * |t| *
            ‖airyFHatSlit a Φ N μ j k t‖) (Ioo (-√(airyLn a)) (√(airyLn a))) ∧
          ‖z‖ * ‖airyFHat a Φ N μ j k (-z ^ 2)‖ ≤
            (1 + C₁_l41 * a ^ (-(1 / 13 : ℝ))) * Real.exp (airyPotV a Δ E S (-z ^ 2)) *
              ((∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
                  poissonKernel z.re z.im t * |t| * ‖airyFHatSlit a Φ N μ j k t‖) +
                C₂_l41 * a ^ (-(2 : ℝ)) * MΦ * (z.im / √(airyLn a))) := by
        have hzim : (Complex.I * csqrt u).im = y := by simp [y]
        have hznorm : ‖Complex.I * csqrt u‖ ^ 2 = ‖u‖ := by
          rw [norm_mul, Complex.norm_I, one_mul, norm_csqrt_sq]
        exact hL41_j hN hN1 hμ hNμ hk_le hΦ (by rw [hzim]; exact hy_pos) (by rw [hznorm]; exact hu_K2)
      have hFHat := airyFHat_pointwise_of_eqL41 ha_ge1 hC₁_l41 hC₂_l41 hk_le h1C hband_int hslit hu1 hL41_u
      have h1y_P : 1 + y⁻¹ ≤ (1 + y⁻¹) ^ P := by
        calc 1 + y⁻¹ = (1 + y⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 + y⁻¹) ^ P := Real.rpow_le_rpow_of_exponent_le hy1 hP1
      have h63 : (6 : ℝ)⁻¹ ^ k * (3 : ℝ) ^ k = (2 : ℝ)⁻¹ ^ k := by
        rw [← mul_pow]; congr 1; norm_num
      rw [hterm_rw, norm_mul]
      calc ‖(q0 : ℂ) ^ k * Complex.exp (((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
              multCoeff (-(a * Δ)) (p4DataHat ζ).P k‖ * ‖airyFHat a Φ N μ j k u‖
          ≤ ((6 : ℝ)⁻¹ ^ k * Real.exp (8 * a * Δ * ‖ζ‖ ^ 2)) *
              ((2 * max π⁻¹ C₂_l41) * D * (3 : ℝ) ^ k * (1 + y⁻¹) * Real.exp V) :=
            mul_le_mul hC6 hFHat (norm_nonneg _) (by positivity)
        _ = ((6 : ℝ)⁻¹ ^ k * (3 : ℝ) ^ k) *
              ((2 * max π⁻¹ C₂_l41) * D * (1 + y⁻¹) * (Real.exp V * Real.exp (8 * a * Δ * ‖ζ‖ ^ 2))) := by
            ring
        _ = (2 : ℝ)⁻¹ ^ k *
              ((2 * max π⁻¹ C₂_l41) * D * (1 + y⁻¹) * Real.exp (V + 8 * a * Δ * ‖ζ‖ ^ 2)) := by
            rw [h63, ← Real.exp_add]
        _ ≤ (2 : ℝ)⁻¹ ^ k *
              ((2 * max π⁻¹ C₂_l41) * D * (1 + y⁻¹) ^ P * Real.exp (V + 8 * a * Δ * ‖ζ‖ ^ 2)) := by
            gcongr
    calc ‖∑ k ∈ Finset.range (Kn + 1), term k‖
        ≤ ∑ k ∈ Finset.range (Kn + 1), ‖term k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (Kn + 1), (2 : ℝ)⁻¹ ^ k *
            ((2 * max π⁻¹ C₂_l41) * D * (1 + y⁻¹) ^ P * Real.exp (V + 8 * a * Δ * ‖ζ‖ ^ 2)) :=
          Finset.sum_le_sum hpt
      _ = (∑ k ∈ Finset.range (Kn + 1), (2 : ℝ)⁻¹ ^ k) *
            ((2 * max π⁻¹ C₂_l41) * D * (1 + y⁻¹) ^ P * Real.exp (V + 8 * a * Δ * ‖ζ‖ ^ 2)) := by
          rw [← Finset.sum_mul]
      _ ≤ 2 * ((2 * max π⁻¹ C₂_l41) * D * (1 + y⁻¹) ^ P * Real.exp (V + 8 * a * Δ * ‖ζ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right (sum_inv_two_pow_le _) (by positivity)
      _ = C_head * D * (1 + y⁻¹) ^ P * Real.exp (V + 8 * a * Δ * ‖ζ‖ ^ 2) := by
          dsimp only [C_head]; ring
  -- (B) Tail bound: `‖∑' m, term (m + (Kn + 1))‖ ≤ C_tail * D * (1 + y⁻¹)^P * exp(V + 8 a Δ ‖ζ‖²)`
  have hKn_div_a : ((Kn + 1 : ℕ) : ℝ) / a ≤ 1 := by
    have hKn_le : (Kn : ℝ) ≤ Cstar * Real.log a + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ Cstar * Real.log a)).le
    have hsq : 2 * Cstar + 2 ≤ a ^ (1 / 2 : ℝ) := by
      calc 2 * Cstar + 2 = ((2 * Cstar + 2) ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) ha_Kn (by norm_num)
    have hnum : ((Kn + 1 : ℕ) : ℝ) ≤ (2 * Cstar + 2) * a ^ (1 / 2 : ℝ) := by
      push_cast
      have ha12_ge1 : 1 ≤ a ^ (1 / 2 : ℝ) := Real.one_le_rpow ha_ge1 (by norm_num)
      nlinarith only [hKn_le, hlog_half, ha12_ge1, hCstar_pos]
    have ha_sq : a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
      rw [← Real.rpow_add ha_pos]; norm_num
    rw [div_le_one ha_pos]
    calc ((Kn + 1 : ℕ) : ℝ) ≤ (2 * Cstar + 2) * a ^ (1 / 2 : ℝ) := hnum
      _ ≤ a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = a := ha_sq
  have h23_Kn : (2 / 3 : ℝ) ^ (Kn + 1) * a ^ (4 / 3 * P + C0) ≤ a ^ (-(2 : ℝ)) := by
    have hKn_ge : Cstar * Real.log a ≤ (Kn : ℝ) := Nat.le_ceil _
    have hpow_le : (2 / 3 : ℝ) ^ (Kn + 1) ≤ a ^ (-(Cstar * Real.log (3 / 2 : ℝ))) := by
      have h1 : (2 / 3 : ℝ) ^ (Kn + 1) ≤ (2 / 3 : ℝ) ^ Kn :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ Kn)
      have h2 : (2 / 3 : ℝ) ^ Kn = Real.exp (-((Kn : ℝ) * Real.log (3 / 2 : ℝ))) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2), ← inv_pow]
        norm_num
      have h3 : -( (Kn : ℝ) * Real.log (3 / 2 : ℝ) ) ≤ Real.log a * -(Cstar * Real.log (3 / 2 : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hKn_ge hlog32_pos.le
        linarith
      calc (2 / 3 : ℝ) ^ (Kn + 1) ≤ (2 / 3 : ℝ) ^ Kn := h1
        _ = Real.exp (-((Kn : ℝ) * Real.log (3 / 2 : ℝ))) := h2
        _ ≤ Real.exp (Real.log a * -(Cstar * Real.log (3 / 2 : ℝ))) := Real.exp_le_exp.mpr h3
        _ = a ^ (-(Cstar * Real.log (3 / 2 : ℝ))) := (Real.rpow_def_of_pos ha_pos _).symm
    have hexp_le : -(Cstar * Real.log (3 / 2 : ℝ)) + (4 / 3 * P + C0) ≤ -(2 : ℝ) := by
      have h1 : (4 / 3 * P + C0 + 2) / Real.log (3 / 2 : ℝ) ≤ Cstar := by
        dsimp only [Cstar₀] at hCstar_ge; linarith
      have h2 := (div_le_iff₀ hlog32_pos).mp h1
      linarith
    calc (2 / 3 : ℝ) ^ (Kn + 1) * a ^ (4 / 3 * P + C0)
        ≤ a ^ (-(Cstar * Real.log (3 / 2 : ℝ))) * a ^ (4 / 3 * P + C0) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = a ^ (-(Cstar * Real.log (3 / 2 : ℝ)) + (4 / 3 * P + C0)) :=
          (Real.rpow_add ha_pos _ _).symm
      _ ≤ a ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le ha_ge1 hexp_le
  have htail_le :
      ‖∑' m : ℕ, term (m + (Kn + 1))‖ ≤
        C_tail * D * (1 + y⁻¹) ^ P * Real.exp (V + 8 * a * Δ * ‖ζ‖ ^ 2) := by
    set B_t : ℝ := 2 * Cpoly * Czeta ^ P * D * (1 + y⁻¹) ^ P * Real.exp V
    have hB_t0 : 0 ≤ B_t := by positivity
    have hsum_t := hasSum_two_thirds_one_add.mul_right B_t
    have hpt_t : ∀ m : ℕ, ‖term (m + (Kn + 1))‖ ≤ (2 / 3 : ℝ) ^ m * (1 + (m : ℝ)) * B_t := by
      intro m
      have h1 := hterm_all (m + (Kn + 1))
      have hpow_m : (2 / 3 : ℝ) ^ (m + (Kn + 1)) = (2 / 3 : ℝ) ^ m * (2 / 3 : ℝ) ^ (Kn + 1) :=
        pow_add _ _ _
      have hlin : 1 + ((m + (Kn + 1) : ℕ) : ℝ) / a ≤ 2 * (1 + (m : ℝ)) := by
        push_cast
        rw [add_div]
        have hma : (m : ℝ) / a ≤ (m : ℝ) := div_le_self (by positivity) ha_ge1
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
        have hKn1 : ((Kn : ℝ) + 1) / a ≤ 1 := by
          simpa [Nat.cast_add, Nat.cast_one] using hKn_div_a
        linarith
      have hD_step : (2 / 3 : ℝ) ^ (Kn + 1) * a ^ (4 / 3 * P + C0) * MΦ ≤ D := by
        calc (2 / 3 : ℝ) ^ (Kn + 1) * a ^ (4 / 3 * P + C0) * MΦ
            ≤ a ^ (-(2 : ℝ)) * MΦ := mul_le_mul_of_nonneg_right h23_Kn hMΦ0
          _ ≤ D := a_inv_sq_mul_M_le_airyD a Φ N μ Cstar j
      calc ‖term (m + (Kn + 1))‖
          ≤ (2 / 3 : ℝ) ^ (m + (Kn + 1)) * (1 + ((m + (Kn + 1) : ℕ) : ℝ) / a) * B_tail := h1
        _ = (2 / 3 : ℝ) ^ m * (1 + ((m + (Kn + 1) : ℕ) : ℝ) / a) *
              (Cpoly * Czeta ^ P * ((2 / 3 : ℝ) ^ (Kn + 1) * a ^ (4 / 3 * P + C0) * MΦ) *
                (1 + y⁻¹) ^ P * Real.exp V) := by
            rw [hpow_m]; dsimp only [B_tail]; ring
        _ ≤ (2 / 3 : ℝ) ^ m * (2 * (1 + (m : ℝ))) *
              (Cpoly * Czeta ^ P * D * (1 + y⁻¹) ^ P * Real.exp V) := by
            gcongr
        _ = (2 / 3 : ℝ) ^ m * (1 + (m : ℝ)) * B_t := by dsimp only [B_t]; ring
    have hnorm_le : ‖∑' m : ℕ, term (m + (Kn + 1))‖ ≤ 9 * B_t := by
      calc ‖∑' m : ℕ, term (m + (Kn + 1))‖
          ≤ ∑' m : ℕ, ‖term (m + (Kn + 1))‖ :=
            norm_tsum_le_tsum_norm (hterm_summable.comp_injective (add_left_injective (Kn + 1))).norm
        _ ≤ ∑' m : ℕ, (2 / 3 : ℝ) ^ m * (1 + (m : ℝ)) * B_t :=
            Summable.tsum_le_tsum hpt_t
              (hterm_summable.comp_injective (add_left_injective (Kn + 1))).norm hsum_t.summable
        _ = 9 * B_t := hsum_t.tsum_eq
    have hexp_le : Real.exp V ≤ Real.exp (V + 8 * a * Δ * ‖ζ‖ ^ 2) :=
      Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
    calc ‖∑' m : ℕ, term (m + (Kn + 1))‖
        ≤ 9 * B_t := hnorm_le
      _ = C_tail * D * (1 + y⁻¹) ^ P * Real.exp V := by dsimp only [C_tail, B_t]; ring
      _ ≤ C_tail * D * (1 + y⁻¹) ^ P * Real.exp (V + 8 * a * Δ * ‖ζ‖ ^ 2) := by gcongr
  -- Combine head and tail
  rw [← hsplit]
  calc ‖(∑ k ∈ Finset.range (Kn + 1), term k) + ∑' m : ℕ, term (m + (Kn + 1))‖
      ≤ ‖∑ k ∈ Finset.range (Kn + 1), term k‖ + ‖∑' m : ℕ, term (m + (Kn + 1))‖ :=
        norm_add_le _ _
    _ ≤ C_head * D * (1 + y⁻¹) ^ P * Real.exp (V + 8 * a * Δ * ‖ζ‖ ^ 2) +
          C_tail * D * (1 + y⁻¹) ^ P * Real.exp (V + 8 * a * Δ * ‖ζ‖ ^ 2) :=
        add_le_add hhead_le htail_le
    _ = C_tot * D * (1 + y⁻¹) ^ P * Real.exp (V + 8 * a * Δ * ‖ζ‖ ^ 2) := by
        dsimp only [C_tot]; ring

/-! ### Section 4: Real-lobe decay and summed lobe integral above `R` -/

/-- Exact square completion on the real lobe (`spinnotes:L7`(4), line 1150):
`-40 Δ² ξ + 8 Δ ξ² ≤ (2/5) ξ³` for `ξ ≥ 0`. -/
lemma real_lobe_square_completion {Δ ξ : ℝ} (hξ : 0 ≤ ξ) :
    -40 * Δ ^ 2 * ξ + 8 * Δ * ξ ^ 2 ≤ (2 / 5 : ℝ) * ξ ^ 3 := by
  nlinarith [sq_nonneg (10 * Δ - ξ)]

/-- On the real lobe `u = x > 0` (with `a^{-2/3} x ≤ airyChartRho0`), `airyZeta a Δ (x : ℂ)`
is real and positive, so `‖airyZeta a Δ (x : ℂ)‖ = (airyZeta a Δ (x : ℂ)).re`. -/
lemma airyZeta_real_lobe {a Δ x : ℝ} (ha : 0 < a) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ xiStar ^ 2 / 2)
    (hx : 0 < x) (hx_rho : a ^ (-(2 / 3 : ℝ)) * x ≤ airyChartRho0) :
    0 < (airyZeta a Δ (x : ℂ)).re ∧ ‖airyZeta a Δ (x : ℂ)‖ = (airyZeta a Δ (x : ℂ)).re := by
  set bt := btOf kappaStar Δ
  have hbt_pos : 0 < bt := by linarith [btOf_kappaStar_ge hΔ, xiStar_pos]
  have hnorm_x : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  have hfacts := airyB_facts ha hΔ0 hΔ (u := (x : ℂ)) (by rw [hnorm_x]; exact hx_rho)
  have harg_pos : 0 < bt ^ 2 - (airyScale a / (4 * a)) * x := by
    have h1 := hfacts.1
    simp only [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.ofReal_mul] at h1
    have hξ := xiStar_pos
    nlinarith
  have hb_eq : airyB a Δ (x : ℂ) = ((√(bt ^ 2 - (airyScale a / (4 * a)) * x) : ℝ) : ℂ) := by
    unfold airyB
    have he : ((bt : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * (x : ℂ)) =
        (((bt ^ 2 - (airyScale a / (4 * a)) * x : ℝ) : ℂ)) := by push_cast; ring
    rw [he, csqrt_ofReal harg_pos.le]
  set br : ℝ := √(bt ^ 2 - (airyScale a / (4 * a)) * x)
  have hbr_pos : 0 < br := Real.sqrt_pos.mpr harg_pos
  have hbr_lt : br < bt := by
    have hsc : 0 < (airyScale a / (4 * a)) * x := mul_pos (div_pos (airyScale_pos ha) (by positivity)) hx
    have hsq : br ^ 2 < bt ^ 2 := by rw [Real.sq_sqrt harg_pos.le]; linarith
    nlinarith
  have hsinh_le : Real.sinh (π * br) ^ 2 ≤ aOfBt bt := by
    unfold aOfBt
    have h1 : Real.sinh (π * br) ≤ Real.sinh (π * bt) :=
      Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hbr_lt.le Real.pi_pos.le)
    have h0 : 0 ≤ Real.sinh (π * br) := Real.sinh_nonneg_iff.mpr (by positivity)
    exact pow_le_pow_left₀ h0 h1 2
  have hζ_real := zetaB_real hsinh_le
  have hζ_eq : airyZeta a Δ (x : ℂ) =
      ((√(aOfBt bt - Real.sinh (π * br) ^ 2) / Real.cosh (π * br) : ℝ) : ℂ) := by
    unfold airyZeta
    rw [hb_eq, hζ_real]
  have hmem : airyB a Δ (x : ℂ) ∈ slitStrip bt :=
    airyB_mem_slitStrip ha hΔ0 hΔ (by rw [hnorm_x]; exact hx_rho)
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx)))
  have hre_pos : 0 < (airyZeta a Δ (x : ℂ)).re := zetaB_re_pos hbt_pos hmem
  refine ⟨hre_pos, ?_⟩
  rw [hζ_eq, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Quantitative cubic coefficient bound on the real lobe: with `a α_a^{3/2} = π/8` (from
`airy_cubic_coeff_eq`) and `ξ² ≤ (3/2) α_a x`, `(2/5) a ξ³ ≤ (1/3) x^{3/2}`. -/
private lemma two_fifths_a_xi_cube_le {a x ξ : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hξ : 0 ≤ ξ)
    (hξ_sq : ξ ^ 2 ≤ 3 / 2 * airyAlpha a * x) :
    (2 / 5 : ℝ) * a * ξ ^ 3 ≤ (1 / 3 : ℝ) * x ^ (3 / 2 : ℝ) := by
  have hα_pos : 0 < airyAlpha a := airyAlpha_pos ha
  have ha_α32 : a * airyAlpha a ^ (3 / 2 : ℝ) = π / 8 := by
    have h := airy_cubic_coeff_eq ha
    have hπ := Real.pi_pos.ne'
    field_simp at h ⊢
    linarith
  have hξ3 : ξ ^ 3 ≤ (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * airyAlpha a ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (sq_nonneg ξ) hξ_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hlhs : (ξ ^ 2) ^ (3 / 2 : ℝ) = ξ ^ 3 := by
      rw [← Real.rpow_natCast ξ 2, ← Real.rpow_mul hξ]; norm_num
    rw [hlhs, Real.mul_rpow (by positivity) hx, Real.mul_rpow (by norm_num) hα_pos.le] at h1
    exact h1
  have hconst : (2 / 5 : ℝ) * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * (π / 8) ≤ 1 / 3 := by
    have hpi : π < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 < π := Real.pi_pos
    have h32 : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 27 / 8 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    have hsq : ((2 / 5 : ℝ) * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * (π / 8)) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      have heq : ((2 / 5 : ℝ) * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * (π / 8)) ^ 2 =
          (2 / 5 : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 * (π / 8) ^ 2 := by ring
      rw [heq, h32]
      nlinarith
    have hnn : 0 ≤ (2 / 5 : ℝ) * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * (π / 8) := by positivity
    nlinarith
  calc (2 / 5 : ℝ) * a * ξ ^ 3
      ≤ (2 / 5 : ℝ) * a * ((3 / 2 : ℝ) ^ (3 / 2 : ℝ) * airyAlpha a ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hξ3 (by positivity)
    _ = (2 / 5 : ℝ) * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * (a * airyAlpha a ^ (3 / 2 : ℝ)) * x ^ (3 / 2 : ℝ) := by
        ring
    _ = ((2 / 5 : ℝ) * (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * (π / 8)) * x ^ (3 / 2 : ℝ) := by rw [ha_α32]
    _ ≤ (1 / 3 : ℝ) * x ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hx _)

/-- Shared helper bounding the `Cerr` error term of `airyPotV_le_of_witness` by an explicit
constant `Cpot_err` whenever `Δ ≤ CJ * a^{-1/3} (log a)^{1/3}` and `‖w‖ ≤ K2 (log a)^{2/3}`. -/
private lemma airyPotV_err_le_const {a Δ w_norm CJ K2 Cerr : ℝ}
    (ha_ge1 : 1 ≤ a) (hlog1 : 1 ≤ Real.log a) (hΔ0 : 0 ≤ Δ) (hCJ : 0 < CJ) (hK2 : 0 < K2)
    (hCerr : 0 < Cerr) (hΔ_bd : Δ ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ))
    (hw0 : 0 ≤ w_norm) (hw_le : w_norm ≤ K2 * (Real.log a) ^ (2 / 3 : ℝ)) :
    Cerr * (a ^ (1 / 3 : ℝ) * Δ ^ 2 * w_norm + Δ * w_norm ^ (3 / 2 : ℝ) +
      a ^ (-(2 / 3 : ℝ)) * w_norm ^ (5 / 2 : ℝ)) ≤
    7 * Cerr * (CJ ^ 2 * K2 + CJ * K2 ^ (3 / 2 : ℝ) + K2 ^ (5 / 2 : ℝ)) := by
  have ha_pos : 0 < a := by linarith
  have hlog0 : 0 ≤ Real.log a := by linarith
  have ha13_log43 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ) ≤ 7 := by
    have h4 : Real.log a ≤ 4 * a ^ (1 / 4 : ℝ) := by
      have := Real.log_le_rpow_div ha_pos.le (by norm_num : (0 : ℝ) < 1 / 4); linarith only [this]
    have h43 : (Real.log a) ^ (4 / 3 : ℝ) ≤ 7 * a ^ (1 / 3 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlog0 h4 (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
      norm_num at h1
      have h443 : (4 : ℝ) ^ (4 / 3 : ℝ) ≤ 7 := by
        have h3 : ((4 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 ≤ (7 : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h3
      exact h1.trans (mul_le_mul_of_nonneg_right h443 (by positivity))
    have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add ha_pos]; norm_num
    calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)
        ≤ a ^ (-(1 / 3 : ℝ)) * (7 * a ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h43 (by positivity)
      _ = 7 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
      _ = 7 := by rw [hp, mul_one]
  have he1 : a ^ (1 / 3 : ℝ) * Δ ^ 2 * w_norm ≤
      CJ ^ 2 * K2 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by
    have hΔ2 : Δ ^ 2 ≤ CJ ^ 2 * a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) := by
      have h1 := pow_le_pow_left₀ hΔ0 hΔ_bd 2
      have hp1 : (a ^ (-(1 / 3 : ℝ))) ^ 2 = a ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha_pos.le]; norm_num
      have hp2 : ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 = (Real.log a) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0]; norm_num
      calc Δ ^ 2 ≤ (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := h1
        _ = CJ ^ 2 * (a ^ (-(1 / 3 : ℝ))) ^ 2 * ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by ring
        _ = CJ ^ 2 * a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) := by rw [hp1, hp2]
    have hp_a : a ^ (1 / 3 : ℝ) * a ^ (-(2 / 3 : ℝ)) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have hp_l : (Real.log a) ^ (2 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ) =
        (Real.log a) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add (by linarith only [hlog1] : 0 < Real.log a)]; norm_num
    calc a ^ (1 / 3 : ℝ) * Δ ^ 2 * w_norm
        ≤ a ^ (1 / 3 : ℝ) * (CJ ^ 2 * a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)) *
            (K2 * (Real.log a) ^ (2 / 3 : ℝ)) := by gcongr
      _ = CJ ^ 2 * K2 * ((a ^ (1 / 3 : ℝ) * a ^ (-(2 / 3 : ℝ))) *
            ((Real.log a) ^ (2 / 3 : ℝ) * (Real.log a) ^ (2 / 3 : ℝ))) := by ring
      _ = CJ ^ 2 * K2 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by rw [hp_a, hp_l]
  have he2 : Δ * w_norm ^ (3 / 2 : ℝ) ≤
      CJ * K2 ^ (3 / 2 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by
    have hw32 : w_norm ^ (3 / 2 : ℝ) ≤ K2 ^ (3 / 2 : ℝ) * Real.log a := by
      calc w_norm ^ (3 / 2 : ℝ)
          ≤ (K2 * (Real.log a) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow hw0 hw_le (by norm_num)
        _ = K2 ^ (3 / 2 : ℝ) * Real.log a := by
            rw [Real.mul_rpow hK2.le (by positivity), ← Real.rpow_mul hlog0]; norm_num
    have hp_l : (Real.log a) ^ (1 / 3 : ℝ) * Real.log a = (Real.log a) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add_one (by linarith only [hlog1] : Real.log a ≠ 0)]; norm_num
    calc Δ * w_norm ^ (3 / 2 : ℝ)
        ≤ (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) *
            (K2 ^ (3 / 2 : ℝ) * Real.log a) := by gcongr
      _ = CJ * K2 ^ (3 / 2 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * ((Real.log a) ^ (1 / 3 : ℝ) * Real.log a)) := by ring
      _ = CJ * K2 ^ (3 / 2 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by rw [hp_l]
  have he3 : a ^ (-(2 / 3 : ℝ)) * w_norm ^ (5 / 2 : ℝ) ≤
      K2 ^ (5 / 2 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by
    have hw52 : w_norm ^ (5 / 2 : ℝ) ≤ K2 ^ (5 / 2 : ℝ) * (Real.log a) ^ (5 / 3 : ℝ) := by
      calc w_norm ^ (5 / 2 : ℝ)
          ≤ (K2 * (Real.log a) ^ (2 / 3 : ℝ)) ^ (5 / 2 : ℝ) :=
            Real.rpow_le_rpow hw0 hw_le (by norm_num)
        _ = K2 ^ (5 / 2 : ℝ) * (Real.log a) ^ (5 / 3 : ℝ) := by
            rw [Real.mul_rpow hK2.le (by positivity), ← Real.rpow_mul hlog0]; norm_num
    have hlog_le_a : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha_pos).trans (by linarith only [ha_ge1])
    have hlog13_a13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ a ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hlog0 hlog_le_a (by norm_num)
    have hp_a : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have hp_l : (Real.log a) ^ (5 / 3 : ℝ) =
        (Real.log a) ^ (1 / 3 : ℝ) * (Real.log a) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add (by linarith only [hlog1] : 0 < Real.log a)]; norm_num
    calc a ^ (-(2 / 3 : ℝ)) * w_norm ^ (5 / 2 : ℝ)
        ≤ a ^ (-(2 / 3 : ℝ)) * (K2 ^ (5 / 2 : ℝ) * (Real.log a) ^ (5 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hw52 (by positivity)
      _ = K2 ^ (5 / 2 : ℝ) * (a ^ (-(2 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) *
            (Real.log a) ^ (4 / 3 : ℝ)) := by rw [hp_l]; ring
      _ ≤ K2 ^ (5 / 2 : ℝ) * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) *
            (Real.log a) ^ (4 / 3 : ℝ)) := by gcongr
      _ = K2 ^ (5 / 2 : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by rw [hp_a]
  have hsum : a ^ (1 / 3 : ℝ) * Δ ^ 2 * w_norm + Δ * w_norm ^ (3 / 2 : ℝ) +
        a ^ (-(2 / 3 : ℝ)) * w_norm ^ (5 / 2 : ℝ) ≤
      (CJ ^ 2 * K2 + CJ * K2 ^ (3 / 2 : ℝ) + K2 ^ (5 / 2 : ℝ)) *
        (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by linarith only [he1, he2, he3]
  have h2 := mul_le_mul_of_nonneg_left
    (hsum.trans (mul_le_mul_of_nonneg_left ha13_log43 (by positivity))) hCerr.le
  linarith only [h2]

/-- **Real-lobe exponential decay (`spinnotes:L7`(4), lines 816–817, 1149–1152):**
for any fixed `K₂, C₁ > 0`, there exists `C_{*0} > 0` such that for every `C_* ≥ C_{*0}`,
there exist `a₀ ≥ 100`, `C > 0`, and `c₅ > 0` (in fact `c₅ = 1`) such that uniformly for
`a ≥ a₀`, `6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`, `j ≤ J_1 + K_n`, `Φ ∈ SpinTestClass a`,
and `1 ≤ x ≤ K₂ (log a)^{2/3}`:
`‖\widetilde H_j(x)‖ ≤ C D_j exp(-c₅ x^{3/2})`. -/
theorem spinZ_L7_real_lobe (E_enc : SpinZEnclosures) {K2 C1 : ℝ}
    (hK2 : 0 < K2) (hC1 : 0 < C1) :
    ∃ Cstar₀ : ℝ, 0 < Cstar₀ ∧
      ∀ {Cstar : ℝ}, Cstar₀ ≤ Cstar →
        ∃ a₀ C c5 : ℝ, 100 ≤ a₀ ∧ 0 < C ∧ 0 < c5 ∧
          ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ j : ℕ},
            6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
            j ≤ 2 * airyJMax C1 a + airyKn Cstar a →
          ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
          ∀ {x : ℝ}, 1 ≤ x → x ≤ K2 * (Real.log a) ^ (2 / 3 : ℝ) →
            ‖airyHShifted a Φ N μ j 0 (x : ℂ)‖ ≤
              C * airyD a Φ N μ Cstar j * Real.exp (-c5 * x ^ (3 / 2 : ℝ)) := by
  obtain ⟨Cstar₀, hCstar₀, hPt⟩ := spinZ_L7_pointwise_inverse E_enc hK2 hC1
  obtain ⟨Cη, hCη, hEta⟩ := airyChartEta_bound
  obtain ⟨a_j1, CJ1, _, hCJ1, hJ1⟩ := airyJ2_div_two_a_le hC1 zero_lt_one
  refine ⟨Cstar₀, hCstar₀, ?_⟩
  intro Cstar hCstar
  have hCstar_pos : 0 < Cstar := lt_of_lt_of_le hCstar₀ hCstar
  obtain ⟨a₁, Cinv, P, v₁, Ccap, KS, KE, ha₁100, hCinv, hP1, hv₁, hv₁h, hCcap, _, _, hInv⟩ :=
    hPt hCstar
  obtain ⟨δ_pot, ρ_pot, Cerr, hδ_pot, hρ_pot, hCerr, hPot⟩ :=
    airyPotV_le_of_witness hv₁ hv₁h hCcap
  set δm : ℝ := min (min (xiStar ^ 2 / 2) (1 / (4 * Cη))) δ_pot
  have hδm_pos : 0 < δm := lt_min (lt_min (by have := xiStar_pos; positivity) (by positivity)) hδ_pot
  set ρm : ℝ := min (min airyChartRho0 (1 / (4 * Cη))) ρ_pot
  have hρm_pos : 0 < ρm := lt_min (lt_min airyChartRho0_pos (by positivity)) hρ_pot
  set a₀ : ℝ := max (max (max a₁ a_j1) (max (Real.exp 1) (Cstar ^ 6)))
    (max ((2 * CJ1 / δm) ^ 6) ((4 * K2 / ρm) ^ 3))
  have ha₀100 : 100 ≤ a₀ := ha₁100.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  set Cpot_err : ℝ := 7 * Cerr * (CJ1 ^ 2 * K2 + CJ1 * K2 ^ (3 / 2 : ℝ) + K2 ^ (5 / 2 : ℝ))
  set C : ℝ := Cinv * (2 : ℝ) ^ P * Real.exp Cpot_err
  refine ⟨a₀, C, 1, ha₀100, by positivity, zero_lt_one, ?_⟩
  intro a ha N μ j hN hN1 hμ hNμ hj Φ hΦ x hx1 hx_K2
  have ha₁ : a₁ ≤ a := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ha
  have ha_j1 : a_j1 ≤ a := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ha
  have hae : Real.exp 1 ≤ a := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha
  have ha_C6 : Cstar ^ 6 ≤ a := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha
  have ha_δm : (2 * CJ1 / δm) ^ 6 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have ha_ρm : (4 * K2 / ρm) ^ 3 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have ha_ge1 : 1 ≤ a := by linarith [ha₀100]
  have ha_pos : 0 < a := by linarith
  have hlog1 : 1 ≤ Real.log a := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) hae
  have hlog0 : 0 ≤ Real.log a := by linarith
  have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div ha_pos.le (by norm_num : (0 : ℝ) < 1 / 2); linarith
  have hlog_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
    norm_num at h1
    have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact h1.trans (mul_le_mul_of_nonneg_right h213 (by positivity))
  have hlog_23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 4 * a ^ (1 / 3 : ℝ) := by
    have hsq : (Real.log a) ^ (2 / 3 : ℝ) = ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0]; norm_num
    rw [hsq]
    have hsq2 : (2 * a ^ (1 / 6 : ℝ)) ^ 2 = 4 * a ^ (1 / 3 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]; norm_num
    rw [← hsq2]; exact pow_le_pow_left₀ (by positivity) hlog_13 2
  set Δ : ℝ := (j : ℝ) / (2 * a)
  have hΔ0 : 0 ≤ Δ := by positivity
  have hj_J2_one : j ≤ airyJ2 C1 1 a := hj.trans (airyJ1Kn_le_airyJ2_one hCstar_pos ha_ge1 ha_C6)
  have hΔ_bd := hJ1 ha_j1 hj_J2_one
  have hΔ_le_δm : Δ ≤ δm := by
    have h1 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (-(1 / 6 : ℝ)) := by
      have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)
          ≤ a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_13 (by positivity)
        _ = 2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
        _ = 2 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
    have h3 : 2 * CJ1 / δm ≤ a ^ (1 / 6 : ℝ) := by
      calc 2 * CJ1 / δm = ((2 * CJ1 / δm) ^ 6) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) ha_δm (by norm_num)
    have h4 : 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) ≤ δm := by
      rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      rw [div_le_iff₀ hδm_pos] at h3; linarith
    calc Δ ≤ CJ1 * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hΔ_bd
      _ = CJ1 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ CJ1 * (2 * a ^ (-(1 / 6 : ℝ))) := mul_le_mul_of_nonneg_left h1 hCJ1.le
      _ = 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) := by ring
      _ ≤ δm := h4
  have hΔ_xi : Δ ≤ xiStar ^ 2 / 2 := hΔ_le_δm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hΔ_eta : Δ ≤ 1 / (4 * Cη) := hΔ_le_δm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hΔ_pot : Δ ≤ δ_pot := hΔ_le_δm.trans (min_le_right _ _)
  have hx0 : 0 < x := by linarith
  have hnorm_x : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hx_ρm : a ^ (-(2 / 3 : ℝ)) * x ≤ ρm := by
    have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have h1 : a ^ (-(2 / 3 : ℝ)) * x ≤ 4 * K2 * a ^ (-(1 / 3 : ℝ)) := by
      calc a ^ (-(2 / 3 : ℝ)) * x
          ≤ a ^ (-(2 / 3 : ℝ)) * (K2 * (Real.log a) ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hx_K2 (by positivity)
        _ ≤ a ^ (-(2 / 3 : ℝ)) * (K2 * (4 * a ^ (1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_23 hK2.le) (by positivity)
        _ = 4 * K2 * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
        _ = 4 * K2 * a ^ (-(1 / 3 : ℝ)) := by rw [hp]
    have h3 : 4 * K2 / ρm ≤ a ^ (1 / 3 : ℝ) := by
      calc 4 * K2 / ρm = ((4 * K2 / ρm) ^ 3) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) ha_ρm (by norm_num)
    have h4 : 4 * K2 * a ^ (-(1 / 3 : ℝ)) ≤ ρm := by
      rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      rw [div_le_iff₀ hρm_pos] at h3; linarith
    exact h1.trans h4
  have hx_rho0 : a ^ (-(2 / 3 : ℝ)) * x ≤ airyChartRho0 :=
    hx_ρm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx_eta : a ^ (-(2 / 3 : ℝ)) * x ≤ 1 / (4 * Cη) :=
    hx_ρm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx_pot : a ^ (-(2 / 3 : ℝ)) * x ≤ ρ_pot := hx_ρm.trans (min_le_right _ _)
  obtain ⟨Em, E, S, hW, hInv_j⟩ := hInv ha₁ hj
  have hslit : (x : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx0))
  have hpt_bd := hInv_j hN hN1 hμ hNμ hΦ hslit (by rw [hnorm_x]; exact hx1) (by rw [hnorm_x]; exact hx_K2)
  -- Evaluate `csqrt (x : ℂ)` and `(csqrt (x : ℂ) ^ 3).re`
  have hcs_eq : csqrt (x : ℂ) = ((√x : ℝ) : ℂ) := csqrt_ofReal hx0.le
  have hcs_re : (csqrt (x : ℂ)).re = √x := by rw [hcs_eq, Complex.ofReal_re]
  have hcs3_re : (csqrt (x : ℂ) ^ 3).re = x ^ (3 / 2 : ℝ) := by
    rw [hcs_eq, ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ 3, ← Real.rpow_mul hx0.le]; norm_num
  have h1y_le2 : (1 + ((csqrt (x : ℂ)).re)⁻¹) ^ P ≤ (2 : ℝ) ^ P := by
    rw [hcs_re]
    have hsqrt1 : 1 ≤ √x := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hx1
    have hinv1 : (√x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt1
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  -- Evaluate `airyZeta` on the real lobe (`ζ = ξ > 0`) and apply `eq:L34` + square completion
  obtain ⟨hξ_pos, hξ_norm⟩ := airyZeta_real_lobe ha_pos hΔ0 hΔ_xi hx0 hx_rho0
  set ξ : ℝ := (airyZeta a Δ (x : ℂ)).re
  have hV_bd := hPot ha_pos hΔ0 hΔ_pot hW.crit hslit (by rw [hnorm_x]; exact hx_pot)
  rw [hcs3_re, hnorm_x] at hV_bd
  have herr_le := airyPotV_err_le_const ha_ge1 hlog1 hΔ0 hCJ1 hK2 hCerr hΔ_bd hx0.le hx_K2
  have hη_le : ‖airyChartEta a Δ (x : ℂ)‖ ≤ 1 / 2 := by
    have h1 := hEta ha_pos hΔ0 hΔ_xi (by rw [hnorm_x]; exact hx_rho0)
    rw [hnorm_x] at h1
    calc ‖airyChartEta a Δ (x : ℂ)‖ ≤ Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * x) := h1
      _ ≤ Cη * (1 / (4 * Cη) + 1 / (4 * Cη)) := mul_le_mul_of_nonneg_left (by linarith) hCη.le
      _ = 1 / 2 := by field_simp [hCη.ne']; ring
  have hζ_sq_eq : airyZeta a Δ (x : ℂ) ^ 2 =
      chartSq (btOf kappaStar Δ) ((btOf kappaStar Δ : ℂ) - airyB a Δ (x : ℂ)) := by
    unfold airyZeta; rw [zetaB_sq_eq]
  have hξ_sq : ξ ^ 2 ≤ 3 / 2 * airyAlpha a * x := by
    have h1 := (airyZeta_norm_sq_le_of_sq ha_pos hΔ0 hΔ_xi (by rw [hnorm_x]; exact hx_rho0) hη_le hζ_sq_eq).1
    rwa [hξ_norm, hnorm_x] at h1
  have hsq_comp : -40 * a * Δ ^ 2 * ξ + 8 * a * Δ * ξ ^ 2 ≤ (2 / 5 : ℝ) * a * ξ ^ 3 := by
    have h := real_lobe_square_completion (Δ := Δ) hξ_pos.le
    have hmul := mul_le_mul_of_nonneg_left h ha_pos.le
    linarith
  have hcub := two_fifths_a_xi_cube_le ha_pos hx0.le hξ_pos.le hξ_sq
  have hexp_le : airyPotV a Δ E S (x : ℂ) + 8 * a * Δ * ‖airyZeta a Δ (x : ℂ)‖ ^ 2 ≤
      Cpot_err + (-1 * x ^ (3 / 2 : ℝ)) := by
    rw [hξ_norm]
    dsimp only [Cpot_err]
    linarith only [hV_bd, herr_le, hsq_comp, hcub]
  have hD0 : 0 ≤ airyD a Φ N μ Cstar j := airyD_nonneg ha_pos.le Φ N μ Cstar j
  calc ‖airyHShifted a Φ N μ j 0 (x : ℂ)‖
      ≤ Cinv * airyD a Φ N μ Cstar j * (1 + ((csqrt (x : ℂ)).re)⁻¹) ^ P *
          Real.exp (airyPotV a Δ E S (x : ℂ) + 8 * a * Δ * ‖airyZeta a Δ (x : ℂ)‖ ^ 2) := hpt_bd
    _ ≤ Cinv * airyD a Φ N μ Cstar j * (2 : ℝ) ^ P *
          Real.exp (Cpot_err + (-1 * x ^ (3 / 2 : ℝ))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1y_le2 (by positivity))
          (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
    _ = C * airyD a Φ N μ Cstar j * Real.exp (-1 * x ^ (3 / 2 : ℝ)) := by
        rw [Real.exp_add]; dsimp only [C]; ring

/-- Elementary integral bound: for `c > 0` and `1 ≤ R ≤ B`,
`∫_{x ∈ [R, B]} exp(-c x^{3/2}) dx ≤ (c⁻¹ + 1) exp(-c R^{3/2})`. -/
private lemma integral_exp_neg_mul_rpow_three_halves_le {c R B : ℝ}
    (hc : 0 < c) (hR : 1 ≤ R) (hRB : R ≤ B) :
    ∫ x in Icc R B, Real.exp (-c * x ^ (3 / 2 : ℝ)) ≤
      (c⁻¹ + 1) * Real.exp (-c * R ^ (3 / 2 : ℝ)) := by
  have hIcc_eq : ∫ x in Icc R B, Real.exp (-c * x ^ (3 / 2 : ℝ)) =
      ∫ x in R..B, Real.exp (-c * x ^ (3 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_of_le hRB, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hIcc_eq]
  have hderiv : ∀ x ∈ Set.uIcc R B,
      HasDerivAt (fun t : ℝ => -c⁻¹ * Real.exp (-c * t ^ (3 / 2 : ℝ)))
        ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * Real.exp (-c * x ^ (3 / 2 : ℝ))) x := by
    intro x hx
    rw [Set.uIcc_of_le hRB] at hx
    have hx_pos : 0 < x := by linarith [hR, hx.1]
    have h1 : HasDerivAt (fun t : ℝ => t ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) x := by
      have h := Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hx_pos.ne')
      convert h using 1; norm_num
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-c * t ^ (3 / 2 : ℝ)))
        (Real.exp (-c * x ^ (3 / 2 : ℝ)) * (-c * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ)))) x :=
      (h1.const_mul (-c)).exp
    have h3 := h2.const_mul (-c⁻¹)
    convert h3 using 1
    field_simp [hc.ne']
  have hcont_lhs : ContinuousOn (fun x : ℝ => Real.exp (-c * x ^ (3 / 2 : ℝ))) (Set.uIcc R B) := by
    rw [Set.uIcc_of_le hRB]
    refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
    exact continuousOn_id.rpow_const fun x hx => Or.inl (show x ≠ 0 by linarith [hR, hx.1])
  have hcont_rhs : ContinuousOn (fun x : ℝ => (3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) *
      Real.exp (-c * x ^ (3 / 2 : ℝ))) (Set.uIcc R B) := by
    rw [Set.uIcc_of_le hRB]
    refine (continuousOn_const.mul (continuousOn_id.rpow_const fun x hx =>
      Or.inl (show x ≠ 0 by linarith [hR, hx.1]))).mul ?_
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (show x ≠ 0 by linarith [hR, hx.1])))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_rhs.intervalIntegrable)
  have hmono : ∫ x in R..B, Real.exp (-c * x ^ (3 / 2 : ℝ)) ≤
      ∫ x in R..B, (3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * Real.exp (-c * x ^ (3 / 2 : ℝ)) := by
    refine intervalIntegral.integral_mono_on hRB hcont_lhs.intervalIntegrable
      hcont_rhs.intervalIntegrable fun x hx => ?_
    have hx1 : 1 ≤ x := hR.trans hx.1
    have h1 : 1 ≤ (3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
      have hx12 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      linarith
    calc Real.exp (-c * x ^ (3 / 2 : ℝ)) = 1 * Real.exp (-c * x ^ (3 / 2 : ℝ)) := (one_mul _).symm
      _ ≤ ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) * Real.exp (-c * x ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  rw [hftc] at hmono
  have hpos_B : 0 ≤ c⁻¹ * Real.exp (-c * B ^ (3 / 2 : ℝ)) := by positivity
  have hpos_R : 0 < Real.exp (-c * R ^ (3 / 2 : ℝ)) := Real.exp_pos _
  linarith

/-- **Summed real-lobe tail integral above `R` (`spinnotes:L7`(4), lines 818–819):**
for any fixed `K₂, C₁ > 0`, there exists `C_{*0} > 0` such that for every `C_* ≥ C_{*0}`,
there exist `a₀ ≥ 100`, `C > 0`, `c₆ > 0` (in fact `c₆ = 1`) such that for all `a ≥ a₀`,
`6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`, `Φ ∈ SpinTestClass a`, and
`1 ≤ R ≤ K₂ (log a)^{2/3}`, each `x ↦ ‖\widetilde H_j(x)‖` is integrable on `[R, K₂ (log a)^{2/3}]`
and
`∑_{j = 0}^{J_1 + K_n} ∫_R^{K₂ (log a)^{2/3}} ‖\widetilde H_j(x)‖ dx ≤ C M[Φ] exp(-c₆ R^{3/2})`.
(In particular, the same bound holds for the sub-sum `j ≤ J_max`.) -/
theorem spinZ_L7_real_lobe_integral (E_enc : SpinZEnclosures) {K2 C1 : ℝ}
    (hK2 : 0 < K2) (hC1 : 0 < C1) :
    ∃ Cstar₀ : ℝ, 0 < Cstar₀ ∧
      ∀ {Cstar : ℝ}, Cstar₀ ≤ Cstar →
        ∃ a₀ C c6 : ℝ, 100 ≤ a₀ ∧ 0 < C ∧ 0 < c6 ∧
          ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ : ℕ},
            6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
          ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
          ∀ {R : ℝ}, 1 ≤ R → R ≤ K2 * (Real.log a) ^ (2 / 3 : ℝ) →
            (∀ j ≤ 2 * airyJMax C1 a + airyKn Cstar a,
              IntegrableOn (fun x : ℝ => ‖airyHShifted a Φ N μ j 0 (x : ℂ)‖)
                (Icc R (K2 * (Real.log a) ^ (2 / 3 : ℝ)))) ∧
            ∑ j ∈ Finset.range (2 * airyJMax C1 a + airyKn Cstar a + 1),
              ∫ x in Icc R (K2 * (Real.log a) ^ (2 / 3 : ℝ)),
                ‖airyHShifted a Φ N μ j 0 (x : ℂ)‖ ≤
              C * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (-c6 * R ^ (3 / 2 : ℝ)) := by
  obtain ⟨Cstar₀, hCstar₀, hLobe⟩ := spinZ_L7_real_lobe E_enc hK2 hC1
  obtain ⟨a_j1, CJ1, _, hCJ1, hJ1⟩ := airyJ2_div_two_a_le hC1 zero_lt_one
  refine ⟨Cstar₀, hCstar₀, ?_⟩
  intro Cstar hCstar
  have hCstar_pos : 0 < Cstar := lt_of_lt_of_le hCstar₀ hCstar
  obtain ⟨a₁, Clobe, c5, ha₁100, hClobe, hc5, hLobe_bd⟩ := hLobe hCstar
  obtain ⟨a_D, CD, ha_D100, hCD, hD_sum⟩ := spinZ_L7_airyD_sum hC1 hCstar_pos
  set a₀ : ℝ := max (max (max a₁ a_D) (max a_j1 (Real.exp 1)))
    (max (Cstar ^ 6) (max ((4 * CJ1 / xiStar ^ 2) ^ 6) ((4 * K2 / airyChartRho0) ^ 3)))
  have ha₀100 : 100 ≤ a₀ :=
    ha₁100.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  -- Rescale `c5`: since `c5 > 0`, `exp(-c5 x^{3/2})` integrates to `≤ c5⁻¹ * exp(-c5 R^{3/2})`.
  set C : ℝ := Clobe * CD * (c5⁻¹ + 1)
  refine ⟨a₀, C, c5, ha₀100, by positivity, hc5, ?_⟩
  intro a ha N μ hN hN1 hμ hNμ Φ hΦ R hR1 hR_K2
  have ha₁ : a₁ ≤ a := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ha
  have ha_D : a_D ≤ a := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ha
  have ha_j1 : a_j1 ≤ a := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha
  have hae : Real.exp 1 ≤ a := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha
  have ha_C6 : Cstar ^ 6 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have ha_xi : (4 * CJ1 / xiStar ^ 2) ^ 6 ≤ a :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ha
  have ha_rho : (4 * K2 / airyChartRho0) ^ 3 ≤ a :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ha
  have ha100 : 100 ≤ a := ha₀100.trans ha
  have ha_ge1 : 1 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha_ge1
  have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div ha_pos.le (by norm_num : (0 : ℝ) < 1 / 2); linarith
  have hlog_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
    norm_num at h1
    have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact h1.trans (mul_le_mul_of_nonneg_right h213 (by positivity))
  have hlog_23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 4 * a ^ (1 / 3 : ℝ) := by
    have hsq : (Real.log a) ^ (2 / 3 : ℝ) = ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0]; norm_num
    rw [hsq]
    have hsq2 : (2 * a ^ (1 / 6 : ℝ)) ^ 2 = 4 * a ^ (1 / 3 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]; norm_num
    rw [← hsq2]; exact pow_le_pow_left₀ (by positivity) hlog_13 2
  set B : ℝ := K2 * (Real.log a) ^ (2 / 3 : ℝ)
  have hB_rho : a ^ (-(2 / 3 : ℝ)) * B ≤ airyChartRho0 := by
    have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have h1 : a ^ (-(2 / 3 : ℝ)) * B ≤ 4 * K2 * a ^ (-(1 / 3 : ℝ)) := by
      calc a ^ (-(2 / 3 : ℝ)) * B
          ≤ a ^ (-(2 / 3 : ℝ)) * (K2 * (4 * a ^ (1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_23 hK2.le) (by positivity)
        _ = 4 * K2 * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
        _ = 4 * K2 * a ^ (-(1 / 3 : ℝ)) := by rw [hp]
    have h3 : 4 * K2 / airyChartRho0 ≤ a ^ (1 / 3 : ℝ) := by
      have hrho0 := airyChartRho0_pos
      calc 4 * K2 / airyChartRho0 = ((4 * K2 / airyChartRho0) ^ 3) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) ha_rho (by norm_num)
    have h4 : 4 * K2 * a ^ (-(1 / 3 : ℝ)) ≤ airyChartRho0 := by
      rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      rw [div_le_iff₀ airyChartRho0_pos] at h3; linarith
    exact h1.trans h4
  -- Continuity and integrability of `x ↦ ‖airyHShifted ... (x : ℂ)‖` on `Icc R B`
  have hint_j : ∀ j ≤ 2 * airyJMax C1 a + airyKn Cstar a,
      IntegrableOn (fun x : ℝ => ‖airyHShifted a Φ N μ j 0 (x : ℂ)‖) (Icc R B) := by
    intro j hj
    have hj_one : j ≤ airyJ2 C1 1 a := hj.trans (airyJ1Kn_le_airyJ2_one hCstar_pos ha_ge1 ha_C6)
    have hΔ_xi : (j : ℝ) / (2 * a) ≤ xiStar ^ 2 / 2 := by
      have h1 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (-(1 / 6 : ℝ)) := by
        have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
          rw [← Real.rpow_add ha_pos]; norm_num
        calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)
            ≤ a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_13 (by positivity)
          _ = 2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
          _ = 2 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
      have h3 : 4 * CJ1 / xiStar ^ 2 ≤ a ^ (1 / 6 : ℝ) := by
        calc 4 * CJ1 / xiStar ^ 2 = ((4 * CJ1 / xiStar ^ 2) ^ 6) ^ (1 / 6 : ℝ) := by
              rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ a ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) ha_xi (by norm_num)
      have h4 : 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) ≤ xiStar ^ 2 / 2 := by
        rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
        have hxi2 : 0 < xiStar ^ 2 := by have := xiStar_pos; positivity
        rw [div_le_iff₀ hxi2] at h3; nlinarith only [h3]
      calc (j : ℝ) / (2 * a)
          ≤ CJ1 * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hJ1 ha_j1 hj_one
        _ = CJ1 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by ring
        _ ≤ CJ1 * (2 * a ^ (-(1 / 6 : ℝ))) := mul_le_mul_of_nonneg_left h1 hCJ1.le
        _ = 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) := by ring
        _ ≤ xiStar ^ 2 / 2 := h4
    have hdiff := airyHShifted_differentiableOn_closedBall (μ := μ) (ℓ := 0) (by linarith : 2 ≤ a) hN1 hΔ_xi hΦ hB_rho
    have hmaps : MapsTo (fun x : ℝ => (x : ℂ)) (Icc R B) (closedBall (0 : ℂ) B) := fun x hx => by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [hR1, hx.1])]
      exact hx.2
    have hcont : ContinuousOn (fun x : ℝ => ‖airyHShifted a Φ N μ j 0 (x : ℂ)‖) (Icc R B) :=
      (hdiff.continuousOn.comp Complex.continuous_ofReal.continuousOn hmaps).norm
    exact hcont.integrableOn_Icc
  refine ⟨hint_j, ?_⟩
  -- Bound `∫ x in Icc R B, exp(-c5 * x^{3/2}) ≤ (c5⁻¹ + 1) * exp(-c5 * R^{3/2})`
  have hint_exp := integral_exp_neg_mul_rpow_three_halves_le hc5 hR1 hR_K2
  have hcont_exp : ContinuousOn (fun x : ℝ => Real.exp (-c5 * x ^ (3 / 2 : ℝ))) (Icc R B) := by
    refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
    exact continuousOn_id.rpow_const fun x hx => Or.inl (show x ≠ 0 by linarith [hR1, hx.1])
  -- Integrate each row bound and sum over `j ≤ 2 J_max + K_n`
  have hrow_int : ∀ j ∈ Finset.range (2 * airyJMax C1 a + airyKn Cstar a + 1),
      ∫ x in Icc R B, ‖airyHShifted a Φ N μ j 0 (x : ℂ)‖ ≤
        Clobe * airyD a Φ N μ Cstar j * ((c5⁻¹ + 1) * Real.exp (-c5 * R ^ (3 / 2 : ℝ))) := by
    intro j hj
    have hj_le : j ≤ 2 * airyJMax C1 a + airyKn Cstar a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hD0 : 0 ≤ airyD a Φ N μ Cstar j := airyD_nonneg ha_pos.le Φ N μ Cstar j
    calc ∫ x in Icc R B, ‖airyHShifted a Φ N μ j 0 (x : ℂ)‖
        ≤ ∫ x in Icc R B, Clobe * airyD a Φ N μ Cstar j * Real.exp (-c5 * x ^ (3 / 2 : ℝ)) := by
          refine MeasureTheory.setIntegral_mono_on (hint_j j hj_le)
            (hcont_exp.integrableOn_Icc.const_mul _) measurableSet_Icc fun x hx => ?_
          exact hLobe_bd ha₁ hN hN1 hμ hNμ hj_le hΦ (hR1.trans hx.1) hx.2
      _ = Clobe * airyD a Φ N μ Cstar j * ∫ x in Icc R B, Real.exp (-c5 * x ^ (3 / 2 : ℝ)) :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ Clobe * airyD a Φ N μ Cstar j * ((c5⁻¹ + 1) * Real.exp (-c5 * R ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hint_exp (by positivity)
  calc ∑ j ∈ Finset.range (2 * airyJMax C1 a + airyKn Cstar a + 1),
        ∫ x in Icc R B, ‖airyHShifted a Φ N μ j 0 (x : ℂ)‖
      ≤ ∑ j ∈ Finset.range (2 * airyJMax C1 a + airyKn Cstar a + 1),
          Clobe * airyD a Φ N μ Cstar j * ((c5⁻¹ + 1) * Real.exp (-c5 * R ^ (3 / 2 : ℝ))) :=
        Finset.sum_le_sum hrow_int
    _ = Clobe * (∑ j ∈ Finset.range (2 * airyJMax C1 a + airyKn Cstar a + 1),
          airyD a Φ N μ Cstar j) * ((c5⁻¹ + 1) * Real.exp (-c5 * R ^ (3 / 2 : ℝ))) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ Clobe * (CD * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
          ((c5⁻¹ + 1) * Real.exp (-c5 * R ^ (3 / 2 : ℝ))) := by
        have hsumD := hD_sum ha_D hNμ hΦ
        gcongr
    _ = C * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (-c5 * R ^ (3 / 2 : ℝ)) := by
        dsimp only [C]; ring

/-! ### Section 5: Damped full-disc inverse bound `eq:L-damped-inverse` and Lemma L.7(4) bundle -/

/-- **Full-disc damped inverse bound (`eq:L-damped-inverse`, `spinnotes:L7`(4), lines 809–815,
1153–1165):**
for any fixed `K₂, C₁ > 0`, there exists `C_{*0} > 0` such that for every `C_* ≥ C_{*0}`,
there exist `a₀ ≥ 100`, `C > 0`, and `c > 0` such that uniformly for all `a ≥ a₀`,
`6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`, `j ≤ J_1 + K_n`, `Φ ∈ SpinTestClass a`,
every radius `1 ≤ R ≤ (K₂ / 2) (log a)^{2/3}`, and every `ũ ∈ ℂ` with `‖ũ‖ ≤ R`:
`‖\widetilde H_j(ũ)‖ ≤ C D_j exp(C R^{3/2} - c λ_j² √R)`.
Proved by applying `max_modulus_bound_disc` (`eq:L-MM`) on `‖w‖ = 2 R` to
`spinZ_L7_pointwise_inverse`, using `csqrt_re_eq_circle_identity` and completing the square in
`λ_j`. -/
theorem spinZ_L7_damped_inverse (E_enc : SpinZEnclosures) {K2 C1 : ℝ}
    (hK2 : 0 < K2) (hC1 : 0 < C1) :
    ∃ Cstar₀ : ℝ, 0 < Cstar₀ ∧
      ∀ {Cstar : ℝ}, Cstar₀ ≤ Cstar →
        ∃ a₀ C c : ℝ, 100 ≤ a₀ ∧ 0 < C ∧ 0 < c ∧
          ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ j : ℕ},
            6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
            j ≤ 2 * airyJMax C1 a + airyKn Cstar a →
          ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
          ∀ {R : ℝ}, 1 ≤ R → R ≤ (K2 / 2) * (Real.log a) ^ (2 / 3 : ℝ) →
          ∀ {u : ℂ}, ‖u‖ ≤ R →
            ‖airyHShifted a Φ N μ j 0 u‖ ≤
              C * airyD a Φ N μ Cstar j *
                Real.exp (C * R ^ (3 / 2 : ℝ) - c * airyLambda a j ^ 2 * √R) := by
  obtain ⟨Cstar₀, hCstar₀, hPt⟩ := spinZ_L7_pointwise_inverse E_enc hK2 hC1
  obtain ⟨ρw, clo, hρw, hclo, hρw_le, hZeta_re⟩ := airyZeta_re_ge_csqrt_re
  obtain ⟨Cη, hCη, hEta⟩ := airyChartEta_bound
  obtain ⟨a_j1, CJ1, _, hCJ1, hJ1⟩ := airyJ2_div_two_a_le hC1 zero_lt_one
  have hcg := cg_pos; have hαC := airyAlphaConst_pos
  refine ⟨Cstar₀, hCstar₀, ?_⟩
  intro Cstar hCstar
  have hCstar_pos : 0 < Cstar := lt_of_lt_of_le hCstar₀ hCstar
  obtain ⟨a₁, Cinv, P, v₁, Ccap, KS, KE, ha₁100, hCinv, hP1, hv₁, hv₁h, hCcap, _, _, hInv⟩ :=
    hPt hCstar
  obtain ⟨δ_pot, ρ_pot, Cerr, hδ_pot, hρ_pot, hCerr, hPot⟩ :=
    airyPotV_le_of_witness hv₁ hv₁h hCcap
  set δm : ℝ := min (min (xiStar ^ 2 / 2) (1 / (4 * Cη))) δ_pot
  have hδm_pos : 0 < δm := lt_min (lt_min (by have := xiStar_pos; positivity) (by positivity)) hδ_pot
  set ρm : ℝ := min (min ρw (1 / (4 * Cη))) ρ_pot
  have hρm_pos : 0 < ρm := lt_min (lt_min hρw (by positivity)) hρ_pot
  set a₀ : ℝ := max (max (max a₁ a_j1) (max (Real.exp 1) (Cstar ^ 6)))
    (max ((2 * CJ1 / δm) ^ 6) ((4 * K2 / ρm) ^ 3))
  have ha₀100 : 100 ≤ a₀ :=
    ha₁100.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  -- Explicit exponent and prefactor constants for `eq:L-MM`
  set Cpot_err : ℝ := 7 * Cerr * (CJ1 ^ 2 * K2 + CJ1 * K2 ^ (3 / 2 : ℝ) + K2 ^ (5 / 2 : ℝ))
  set C_lam : ℝ := 24 / cg
  have hC_lam_pos : 0 < C_lam := by positivity
  set c_pen : ℝ := 40 * clo / (cg * airyAlphaConst) ^ 2
  have hc_pen_pos : 0 < c_pen := by positivity
  set c_mm : ℝ := (√2 / 4) * c_pen
  have hc_mm_pos : 0 < c_mm := by positivity
  set c_final : ℝ := c_mm / 2
  have hc_final_pos : 0 < c_final := by positivity
  set m_mm : ℕ := Nat.ceil (max 1 P)
  set C_pre : ℝ := Cinv * Real.exp Cpot_err * (8 : ℝ) ^ m_mm
  set C_exp : ℝ := 4 + C_lam ^ 2 / (2 * c_mm)
  set C : ℝ := max C_pre C_exp
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left C_pre C_exp)
  refine ⟨a₀, C, c_final, ha₀100, hC_pos, hc_final_pos, ?_⟩
  intro a ha N μ j hN hN1 hμ hNμ hj Φ hΦ R hR1 hR_K2 u hu
  have ha₁ : a₁ ≤ a := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ha
  have ha_j1 : a_j1 ≤ a := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ha
  have hae : Real.exp 1 ≤ a := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha
  have ha_C6 : Cstar ^ 6 ≤ a := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha
  have ha_δm : (2 * CJ1 / δm) ^ 6 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have ha_ρm : (4 * K2 / ρm) ^ 3 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have ha100 : 100 ≤ a := ha₀100.trans ha
  have ha_ge1 : 1 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have hlog1 : 1 ≤ Real.log a := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) hae
  have hlog0 : 0 ≤ Real.log a := by linarith
  have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div ha_pos.le (by norm_num : (0 : ℝ) < 1 / 2); linarith
  have hlog_13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
    norm_num at h1
    have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact h1.trans (mul_le_mul_of_nonneg_right h213 (by positivity))
  have hlog_23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 4 * a ^ (1 / 3 : ℝ) := by
    have hsq : (Real.log a) ^ (2 / 3 : ℝ) = ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog0]; norm_num
    rw [hsq]
    have hsq2 : (2 * a ^ (1 / 6 : ℝ)) ^ 2 = 4 * a ^ (1 / 3 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul ha_pos.le]; norm_num
    rw [← hsq2]; exact pow_le_pow_left₀ (by positivity) hlog_13 2
  set S : ℝ := 2 * R with hS_def
  have hS_ge2 : 2 ≤ S := by linarith
  have hS_pos : 0 < S := by linarith
  have hS_K2 : S ≤ K2 * (Real.log a) ^ (2 / 3 : ℝ) := by linarith
  set Δ : ℝ := (j : ℝ) / (2 * a)
  have hΔ0 : 0 ≤ Δ := by positivity
  have hj_J2_one : j ≤ airyJ2 C1 1 a := hj.trans (airyJ1Kn_le_airyJ2_one hCstar_pos ha_ge1 ha_C6)
  have hΔ_bd := hJ1 ha_j1 hj_J2_one
  have hΔ_le_δm : Δ ≤ δm := by
    have h1 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (-(1 / 6 : ℝ)) := by
      have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)
          ≤ a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_13 (by positivity)
        _ = 2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
        _ = 2 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
    have h3 : 2 * CJ1 / δm ≤ a ^ (1 / 6 : ℝ) := by
      calc 2 * CJ1 / δm = ((2 * CJ1 / δm) ^ 6) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) ha_δm (by norm_num)
    have h4 : 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) ≤ δm := by
      rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      rw [div_le_iff₀ hδm_pos] at h3; linarith
    calc Δ ≤ CJ1 * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hΔ_bd
      _ = CJ1 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ CJ1 * (2 * a ^ (-(1 / 6 : ℝ))) := mul_le_mul_of_nonneg_left h1 hCJ1.le
      _ = 2 * CJ1 * a ^ (-(1 / 6 : ℝ)) := by ring
      _ ≤ δm := h4
  have hΔ_xi : Δ ≤ xiStar ^ 2 / 2 := hΔ_le_δm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hΔ_eta : Δ ≤ 1 / (4 * Cη) := hΔ_le_δm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hΔ_pot : Δ ≤ δ_pot := hΔ_le_δm.trans (min_le_right _ _)
  have hS_ρm : a ^ (-(2 / 3 : ℝ)) * S ≤ ρm := by
    have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have h1 : a ^ (-(2 / 3 : ℝ)) * S ≤ 4 * K2 * a ^ (-(1 / 3 : ℝ)) := by
      calc a ^ (-(2 / 3 : ℝ)) * S
          ≤ a ^ (-(2 / 3 : ℝ)) * (K2 * (Real.log a) ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hS_K2 (by positivity)
        _ ≤ a ^ (-(2 / 3 : ℝ)) * (K2 * (4 * a ^ (1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_23 hK2.le) (by positivity)
        _ = 4 * K2 * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
        _ = 4 * K2 * a ^ (-(1 / 3 : ℝ)) := by rw [hp]
    have h3 : 4 * K2 / ρm ≤ a ^ (1 / 3 : ℝ) := by
      calc 4 * K2 / ρm = ((4 * K2 / ρm) ^ 3) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) ha_ρm (by norm_num)
    have h4 : 4 * K2 * a ^ (-(1 / 3 : ℝ)) ≤ ρm := by
      rw [Real.rpow_neg ha_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      rw [div_le_iff₀ hρm_pos] at h3; linarith
    exact h1.trans h4
  have hS_ρw : a ^ (-(2 / 3 : ℝ)) * S ≤ ρw := hS_ρm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hS_eta : a ^ (-(2 / 3 : ℝ)) * S ≤ 1 / (4 * Cη) :=
    hS_ρm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hS_pot : a ^ (-(2 / 3 : ℝ)) * S ≤ ρ_pot := hS_ρm.trans (min_le_right _ _)
  have hS_rho0 : a ^ (-(2 / 3 : ℝ)) * S ≤ airyChartRho0 := hS_ρw.trans hρw_le
  -- Obtain the pointwise inverse bound for `(a, j)`
  obtain ⟨Em, E, S_w, hW, hInv_j⟩ := hInv ha₁ hj
  set D : ℝ := airyD a Φ N μ Cstar j
  have hD0 : 0 ≤ D := airyD_nonneg ha_pos.le Φ N μ Cstar j
  set lam : ℝ := airyLambda a j
  have hlam0 : 0 ≤ lam := airyLambda_nonneg ha_pos j
  set Bcirc : ℝ := Cinv * Real.exp Cpot_err * D
  set Ucirc : ℝ := 4 * R ^ (3 / 2 : ℝ) + C_lam * lam * R
  set Dcirc : ℝ := c_pen * lam ^ 2
  -- Circle bound on `‖w‖ = S = 2 R`, `w ≠ -S`
  have hcirc_bd : ∀ w : ℂ, ‖w - 0‖ = S → (-1 : ℂ) * ((w - 0) / (S : ℂ)) ≠ 1 →
      (√S / 2) * ‖(1 : ℂ) - (-1 : ℂ) * ((w - 0) / (S : ℂ))‖ ≤ (csqrt w).re ∧
      ‖airyHShifted a Φ N μ j 0 w‖ ≤
        Bcirc * (1 + ((csqrt w).re)⁻¹) ^ P * Real.exp (Ucirc - Dcirc * (csqrt w).re) := by
    intro w hw hne
    rw [sub_zero] at hw hne ⊢
    have hS_ne : (S : ℂ) ≠ 0 := by exact_mod_cast hS_pos.ne'
    have hw_ne_negS : w ≠ -(S : ℂ) := by
      intro h; apply hne; rw [h, neg_div, div_self hS_ne]; ring
    have hw_slit : w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra hcon
      push Not at hcon
      obtain ⟨hre, him⟩ := hcon
      have hw_real : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
      have habs : -w.re = S := by
        have h1 : ‖w‖ = |w.re| := by
          conv_lhs => rw [hw_real]
          rw [Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonpos hre] at h1; linarith only [h1, hw]
      apply hw_ne_negS
      rw [hw_real]; exact_mod_cast (by linarith only [habs] : w.re = -S)
    refine ⟨(csqrt_re_eq_circle_identity hS_pos hw).symm.le, ?_⟩
    have hpt_w := hInv_j hN hN1 hμ hNμ hΦ hw_slit (by rw [hw]; linarith) (by rw [hw]; exact hS_K2)
    -- Bound the exponent `V_j(w) + 8 a Δ ‖ζ_j(w)‖² ≤ Cpot_err + Ucirc - Dcirc * y`
    have hV_w := hPot ha_pos hΔ0 hΔ_pot hW.crit hw_slit (by rw [hw]; exact hS_pot)
    have herr_le := airyPotV_err_le_const ha_ge1 hlog1 hΔ0 hCJ1 hK2 hCerr hΔ_bd
      (norm_nonneg w) (by rw [hw]; exact hS_K2)
    -- Cubic term: `-(4/3) Re((csqrt w)³) ≤ 4 R^{3/2}`
    have hcub : -(4 / 3 : ℝ) * (csqrt w ^ 3).re ≤ 4 * R ^ (3 / 2 : ℝ) := by
      have h1 : -(csqrt w ^ 3).re ≤ ‖csqrt w ^ 3‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      have h2 : ‖csqrt w ^ 3‖ = S ^ (3 / 2 : ℝ) := by
        rw [norm_pow, show ‖csqrt w‖ = √S by
          have := norm_csqrt_sq w; rw [hw] at this
          nlinarith only [this, norm_nonneg (csqrt w), Real.sqrt_nonneg S, Real.sq_sqrt hS_pos.le],
          Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hS_pos.le]; norm_num
      have h3 : S ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * R ^ (3 / 2 : ℝ) := by
        rw [hS_def, Real.mul_rpow (by norm_num) (by linarith)]
      have h232 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
        have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (3 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
        nlinarith only [hsq, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
      have hR32_nn : 0 ≤ R ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith only [hR1]) _
      nlinarith only [h1, h2, h3, h232, hR32_nn]
    -- Positive quadratic term: `8 a Δ ‖ζ‖² ≤ C_lam * lam * R`
    have hquad : 8 * a * Δ * ‖airyZeta a Δ w‖ ^ 2 ≤ C_lam * lam * R := by
      have hη_le : ‖airyChartEta a Δ w‖ ≤ 1 / 2 := by
        have h1 := hEta ha_pos hΔ0 hΔ_xi (by rw [hw]; exact hS_rho0)
        rw [hw] at h1
        calc ‖airyChartEta a Δ w‖ ≤ Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * S) := h1
          _ ≤ Cη * (1 / (4 * Cη) + 1 / (4 * Cη)) := mul_le_mul_of_nonneg_left (by linarith) hCη.le
          _ = 1 / 2 := by field_simp [hCη.ne']; ring
      have hζ_sq_eq : airyZeta a Δ w ^ 2 =
          chartSq (btOf kappaStar Δ) ((btOf kappaStar Δ : ℂ) - airyB a Δ w) := by
        unfold airyZeta; rw [zetaB_sq_eq]
      have hζ_sq := (airyZeta_norm_sq_le_of_sq ha_pos hΔ0 hΔ_xi (by rw [hw]; exact hS_rho0) hη_le hζ_sq_eq).1
      rw [hw, hS_def] at hζ_sq
      have hlin : a * Δ * airyAlpha a = lam / cg := by
        have h1 := airy_linear_coeff_eq ha_pos j
        dsimp only [Δ, lam]
        rw [← h1]
        field_simp [hcg.ne']
      calc 8 * a * Δ * ‖airyZeta a Δ w‖ ^ 2
          ≤ 8 * a * Δ * (3 / 2 * airyAlpha a * (2 * R)) :=
            mul_le_mul_of_nonneg_left hζ_sq (by positivity)
        _ = 24 * (a * Δ * airyAlpha a) * R := by ring
        _ = 24 * (lam / cg) * R := by rw [hlin]
        _ = C_lam * lam * R := by dsimp only [C_lam]; ring
    -- Negative spin penalty: `-40 a Δ² Re ζ ≤ -c_pen * lam² * y`
    have hpen : -40 * a * Δ ^ 2 * (airyZeta a Δ w).re ≤ -Dcirc * (csqrt w).re := by
      have hζ_re_ge := hZeta_re ha_pos hΔ0 hΔ_xi hw_slit (by rw [hw]; exact hS_ρw)
      have hΔ_lam := airyDelta_eq_lambda ha_pos j
      have ha_cancel : a * Δ ^ 2 * a ^ (-(1 / 3 : ℝ)) = (cg * airyAlphaConst)⁻¹ ^ 2 * lam ^ 2 := by
        have h1 : Δ = (cg * airyAlphaConst)⁻¹ * a ^ (-(1 / 3 : ℝ)) * lam := hΔ_lam
        rw [h1]
        have hp : a * (a ^ (-(1 / 3 : ℝ))) ^ 2 * a ^ (-(1 / 3 : ℝ)) = 1 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha_pos.le]
          norm_num
          nth_rw 1 [← Real.rpow_one a]
          rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]
          norm_num
        calc a * ((cg * airyAlphaConst)⁻¹ * a ^ (-(1 / 3 : ℝ)) * lam) ^ 2 * a ^ (-(1 / 3 : ℝ))
            = (cg * airyAlphaConst)⁻¹ ^ 2 * lam ^ 2 *
                (a * (a ^ (-(1 / 3 : ℝ))) ^ 2 * a ^ (-(1 / 3 : ℝ))) := by ring
          _ = (cg * airyAlphaConst)⁻¹ ^ 2 * lam ^ 2 * 1 := by rw [hp]
          _ = (cg * airyAlphaConst)⁻¹ ^ 2 * lam ^ 2 := mul_one _
      have hmul : 40 * a * Δ ^ 2 * (clo * a ^ (-(1 / 3 : ℝ)) * (csqrt w).re) ≤
          40 * a * Δ ^ 2 * (airyZeta a Δ w).re :=
        mul_le_mul_of_nonneg_left hζ_re_ge (by positivity)
      have hlhs : 40 * a * Δ ^ 2 * (clo * a ^ (-(1 / 3 : ℝ)) * (csqrt w).re) =
          Dcirc * (csqrt w).re := by
        calc 40 * a * Δ ^ 2 * (clo * a ^ (-(1 / 3 : ℝ)) * (csqrt w).re)
            = 40 * clo * (a * Δ ^ 2 * a ^ (-(1 / 3 : ℝ))) * (csqrt w).re := by ring
          _ = 40 * clo * ((cg * airyAlphaConst)⁻¹ ^ 2 * lam ^ 2) * (csqrt w).re := by rw [ha_cancel]
          _ = Dcirc * (csqrt w).re := by
              dsimp only [Dcirc, c_pen]; rw [inv_pow]; ring
      linarith
    have hexp_all : airyPotV a Δ E S_w w + 8 * a * Δ * ‖airyZeta a Δ w‖ ^ 2 ≤
        Cpot_err + (Ucirc - Dcirc * (csqrt w).re) := by
      dsimp only [Cpot_err, Ucirc]
      linarith only [hV_w, herr_le, hcub, hquad, hpen]
    have hcs_pos : 0 < (csqrt w).re := csqrt_re_pos_of_mem_slitPlane hw_slit
    calc ‖airyHShifted a Φ N μ j 0 w‖
        ≤ Cinv * D * (1 + ((csqrt w).re)⁻¹) ^ P *
            Real.exp (airyPotV a Δ E S_w w + 8 * a * Δ * ‖airyZeta a Δ w‖ ^ 2) := hpt_w
      _ ≤ Cinv * D * (1 + ((csqrt w).re)⁻¹) ^ P *
            Real.exp (Cpot_err + (Ucirc - Dcirc * (csqrt w).re)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_all) (by positivity)
      _ = Bcirc * (1 + ((csqrt w).re)⁻¹) ^ P * Real.exp (Ucirc - Dcirc * (csqrt w).re) := by
          rw [Real.exp_add]; dsimp only [Bcirc]; ring
  -- Apply `max_modulus_bound_disc` (`eq:L-MM`) on `closedBall 0 S` with `θ = 1/2`
  have hdiff := airyHShifted_differentiableOn_closedBall (μ := μ) (ℓ := 0) (by linarith : 2 ≤ a) hN1 hΔ_xi hΦ hS_rho0
  have hη_pos : 0 < √S / 2 := by positivity
  have hm_ge : max 1 P ≤ (m_mm : ℝ) := Nat.le_ceil _
  have hmm := max_modulus_bound_disc (c := (0 : ℂ)) (e := (-1 : ℂ)) (R := S)
    (B := Bcirc) (D := Dcirc) (P := P) (η := √S / 2) (U := Ucirc) (y := fun w => (csqrt w).re)
    (m := m_mm) hS_pos (by simp) hdiff (by positivity) (by positivity) hη_pos hm_ge hcirc_bd
    (θ := 1 / 2) (by norm_num) (by norm_num) u (by rw [sub_zero, hS_def]; linarith)
  -- Prefactor `((2 + (√S / 2)⁻¹) / (1 - 1/2))^m ≤ 8^m` (since `S ≥ 2 ⇒ √S / 2 ≥ 1/2`)
  have hpref : ((2 + (√S / 2)⁻¹) / (1 - 1 / 2 : ℝ)) ^ m_mm ≤ (8 : ℝ) ^ m_mm := by
    have hη_ge : (1 / 2 : ℝ) ≤ √S / 2 := by
      have : (1 : ℝ) ≤ √S := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hinv : (√S / 2)⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hη_ge
      linarith
    refine pow_le_pow_left₀ (by positivity) ?_ m_mm
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    linarith only [hinv]
  -- Exponent square completion: `Ucirc - Dcirc * (√S / 2) * (1/2) ≤ C_exp * R^{3/2} - c_final * lam² * √R`
  have hexp_sq : Ucirc - Dcirc * (√S / 2) * (1 - 1 / 2 : ℝ) ≤
      C_exp * R ^ (3 / 2 : ℝ) - c_final * lam ^ 2 * √R := by
    have hsqrtS : √S = √2 * √R := by rw [hS_def, Real.sqrt_mul (by norm_num)]
    have hD_term : Dcirc * (√S / 2) * (1 - 1 / 2 : ℝ) = c_mm * lam ^ 2 * √R := by
      rw [hsqrtS]; dsimp only [Dcirc, c_mm]; ring
    rw [hD_term]
    have hsqrtR_pos : 0 < √R := Real.sqrt_pos.mpr (by linarith)
    have hR32_eq : R ^ (3 / 2 : ℝ) = R * √R := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsq_lam : C_lam * lam * R - (c_mm / 2) * lam ^ 2 * √R ≤
        (C_lam ^ 2 / (2 * c_mm)) * (R * √R) := by
      have hsq : 0 ≤ (c_mm / 2) * √R * (lam - C_lam * √R / c_mm) ^ 2 := by positivity
      have hR_eq : (√R) ^ 2 = R := Real.sq_sqrt (by linarith)
      have hexpand : (c_mm / 2) * √R * (lam - C_lam * √R / c_mm) ^ 2 =
          (c_mm / 2) * lam ^ 2 * √R - C_lam * lam * (√R) ^ 2 +
            (C_lam ^ 2 / (2 * c_mm)) * ((√R) ^ 2 * √R) := by
        field_simp [hc_mm_pos.ne']
        ring
      rw [hR_eq] at hexpand
      linarith
    dsimp only [Ucirc, C_exp, c_final]
    rw [hR32_eq]
    linarith
  have hR32_nn : 0 ≤ R ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  calc ‖airyHShifted a Φ N μ j 0 u‖
      ≤ Bcirc * ((2 + (√S / 2)⁻¹) / (1 - 1 / 2 : ℝ)) ^ m_mm *
          Real.exp (Ucirc - Dcirc * (√S / 2) * (1 - 1 / 2 : ℝ)) := hmm
    _ ≤ (Bcirc * (8 : ℝ) ^ m_mm) *
          Real.exp (C_exp * R ^ (3 / 2 : ℝ) - c_final * lam ^ 2 * √R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpref (by positivity))
          (Real.exp_le_exp.mpr hexp_sq) (Real.exp_pos _).le (by positivity)
    _ = C_pre * D * Real.exp (C_exp * R ^ (3 / 2 : ℝ) - c_final * lam ^ 2 * √R) := by
        dsimp only [C_pre, Bcirc]; ring
    _ ≤ C * D * Real.exp (C * R ^ (3 / 2 : ℝ) - c_final * lam ^ 2 * √R) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left C_pre C_exp) hD0)
          (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        have := mul_le_mul_of_nonneg_right (le_max_right C_pre C_exp) hR32_nn
        linarith

/-- **Complete Lemma L.7(4) bundle (`spinnotes:L7`(4), lines 807–820):**
combines `spinZ_L7_airyD_sum`, `spinZ_L7_damped_inverse` (`eq:L-damped-inverse`),
`spinZ_L7_real_lobe`, and `spinZ_L7_real_lobe_integral` (restricted to `j ≤ J_max`) under a single
non-circular cutoff `C_{*0}` and a single `a₀`. -/
theorem spinZ_L7_part4 (E_enc : SpinZEnclosures) {K2 C1 : ℝ}
    (hK2 : 0 < K2) (hC1 : 0 < C1) :
    ∃ Cstar₀ : ℝ, 0 < Cstar₀ ∧
      ∀ {Cstar : ℝ}, Cstar₀ ≤ Cstar →
        ∃ a₀ C c c5 c6 : ℝ, 100 ≤ a₀ ∧ 0 < C ∧ 0 < c ∧ 0 < c5 ∧ 0 < c6 ∧
          ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ : ℕ},
            6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
          ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
            (∑ j ∈ Finset.range (2 * airyJMax C1 a + airyKn Cstar a + 1),
              airyD a Φ N μ Cstar j ≤
                C * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) ∧
            (∀ {j : ℕ}, j ≤ 2 * airyJMax C1 a + airyKn Cstar a →
              ∀ {R : ℝ}, 1 ≤ R → R ≤ (K2 / 2) * (Real.log a) ^ (2 / 3 : ℝ) →
              ∀ {u : ℂ}, ‖u‖ ≤ R →
                ‖airyHShifted a Φ N μ j 0 u‖ ≤
                  C * airyD a Φ N μ Cstar j *
                    Real.exp (C * R ^ (3 / 2 : ℝ) - c * airyLambda a j ^ 2 * √R)) ∧
            (∀ {j : ℕ}, j ≤ 2 * airyJMax C1 a + airyKn Cstar a →
              ∀ {x : ℝ}, 1 ≤ x → x ≤ K2 * (Real.log a) ^ (2 / 3 : ℝ) →
                ‖airyHShifted a Φ N μ j 0 (x : ℂ)‖ ≤
                  C * airyD a Φ N μ Cstar j * Real.exp (-c5 * x ^ (3 / 2 : ℝ))) ∧
            (∀ {R : ℝ}, 1 ≤ R → R ≤ K2 * (Real.log a) ^ (2 / 3 : ℝ) →
              ∑ j ∈ Finset.range (airyJMax C1 a + 1),
                ∫ x in Icc R (K2 * (Real.log a) ^ (2 / 3 : ℝ)),
                  ‖airyHShifted a Φ N μ j 0 (x : ℂ)‖ ≤
                C * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (-c6 * R ^ (3 / 2 : ℝ))) := by
  obtain ⟨Cs_d, hCs_d, hDamp⟩ := spinZ_L7_damped_inverse E_enc hK2 hC1
  obtain ⟨Cs_l, hCs_l, hLobe⟩ := spinZ_L7_real_lobe E_enc hK2 hC1
  obtain ⟨Cs_i, hCs_i, hLint⟩ := spinZ_L7_real_lobe_integral E_enc hK2 hC1
  set Cstar₀ : ℝ := max (max Cs_d Cs_l) Cs_i
  have hCstar₀ : 0 < Cstar₀ := lt_of_lt_of_le hCs_d ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨Cstar₀, hCstar₀, ?_⟩
  intro Cstar hCstar
  have hCstar_pos : 0 < Cstar := lt_of_lt_of_le hCstar₀ hCstar
  obtain ⟨a_D, C_D, ha_D100, hC_D, hD_sum⟩ := spinZ_L7_airyD_sum hC1 hCstar_pos
  obtain ⟨a_d, C_d, c, ha_d100, hC_d, hc, hDamp_bd⟩ :=
    hDamp (((le_max_left _ _).trans (le_max_left _ _)).trans hCstar)
  obtain ⟨a_l, C_l, c5, ha_l100, hC_l, hc5, hLobe_bd⟩ :=
    hLobe (((le_max_right _ _).trans (le_max_left _ _)).trans hCstar)
  obtain ⟨a_i, C_i, c6, ha_i100, hC_i, hc6, hLint_bd⟩ :=
    hLint ((le_max_right _ _).trans hCstar)
  set a₀ : ℝ := max (max a_D a_d) (max a_l a_i)
  have ha₀100 : 100 ≤ a₀ := ha_D100.trans ((le_max_left _ _).trans (le_max_left _ _))
  set C : ℝ := max (max C_D C_d) (max C_l C_i)
  have hC_pos : 0 < C := lt_of_lt_of_le hC_D ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨a₀, C, c, c5, c6, ha₀100, hC_pos, hc, hc5, hc6, ?_⟩
  intro a ha N μ hN hN1 hμ hNμ Φ hΦ
  have ha_D : a_D ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha
  have ha_d : a_d ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
  have ha_l : a_l ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have ha_i : a_i ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have ha_pos : 0 < a := by linarith [ha₀100]
  have hMΦ0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hD_sum ha_D hNμ hΦ).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hMΦ0)
  · intro j hj R hR1 hR_K2 u hu
    have hD0 := airyD_nonneg ha_pos.le Φ N μ Cstar j
    have hR32 : 0 ≤ R ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hCd_le : C_d ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    refine (hDamp_bd ha_d hN hN1 hμ hNμ hj hΦ hR1 hR_K2 hu).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_right hCd_le hD0)
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    have := mul_le_mul_of_nonneg_right hCd_le hR32
    linarith
  · intro j hj x hx1 hx_K2
    have hD0 := airyD_nonneg ha_pos.le Φ N μ Cstar j
    have hCl_le : C_l ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    exact (hLobe_bd ha_l hN hN1 hμ hNμ hj hΦ hx1 hx_K2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCl_le hD0) (Real.exp_pos _).le)
  · intro R hR1 hR_K2
    have hsub : Finset.range (airyJMax C1 a + 1) ⊆
        Finset.range (2 * airyJMax C1 a + airyKn Cstar a + 1) :=
      Finset.range_mono (by omega)
    have hnn : ∀ j ∈ Finset.range (2 * airyJMax C1 a + airyKn Cstar a + 1),
        j ∉ Finset.range (airyJMax C1 a + 1) →
        0 ≤ ∫ x in Icc R (K2 * (Real.log a) ^ (2 / 3 : ℝ)),
          ‖airyHShifted a Φ N μ j 0 (x : ℂ)‖ := fun j _ _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _
    have hCi_le : C_i ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc ∑ j ∈ Finset.range (airyJMax C1 a + 1),
          ∫ x in Icc R (K2 * (Real.log a) ^ (2 / 3 : ℝ)),
            ‖airyHShifted a Φ N μ j 0 (x : ℂ)‖
        ≤ ∑ j ∈ Finset.range (2 * airyJMax C1 a + airyKn Cstar a + 1),
            ∫ x in Icc R (K2 * (Real.log a) ^ (2 / 3 : ℝ)),
              ‖airyHShifted a Φ N μ j 0 (x : ℂ)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
      _ ≤ C_i * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (-c6 * R ^ (3 / 2 : ℝ)) :=
          (hLint_bd ha_i hN hN1 hμ hNμ hΦ hR1 hR_K2).2
      _ ≤ C * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (-c6 * R ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCi_le hMΦ0) (Real.exp_pos _).le

/-! ### Dependency guards (`#guard_msgs`) -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_airyD_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_airyD_sum

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_pointwise_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_pointwise_inverse

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_real_lobe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_real_lobe

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_real_lobe_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_real_lobe_integral

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_damped_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_damped_inverse

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_part4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_part4

end FormalResearch.ModularBootstrap.Spin.SpinZ
