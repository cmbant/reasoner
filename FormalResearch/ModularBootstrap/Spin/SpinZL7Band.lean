module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL7L41
public import FormalResearch.ModularBootstrap.Spin.SpinZL5Shift
public import FormalResearch.ModularBootstrap.Spin.SpinZL4NuVShift
public import FormalResearch.ModularBootstrap.Spin.SpinZSlitL1
public import FormalResearch.ModularBootstrap.Spin.SpinZBeffBound

/-!
# SPIN-Z Part L (L10, first module): band shift calculus and `eq:airy-band-mass` (Lemma L.7(3))

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.7 (`spinnotes:L7`),
part (3) (`eq:airy-band-mass`) and its proof "Band shift calculus (proof of (3))"
(including the shift/Cardy ratio `eq:L-chart-ratio` on both complex discs and the real band).

Contents:
1. Band definitions (`airyShift`, `airyFHatBand`, `airyBandMass`) and the exact change-of-variables
   identity `airyBandMass_eq_slit_integral` bridging `airyBandMass` to the slit integral of
   `spinZ_L7_eqL41` (`SpinZL7L41`).
2. Exact spectral shift `airyB_shift_eq` (`b_{j+ℓ}(u - d_ℓ) = b_j(u)` with `d_ℓ = ℓ / s_a`) and the
   Cardy chart ratio `eq:L-chart-ratio` on complex discs (`spinZ_L7_chart_ratio_disc`) and on the
   real band (`spinZ_L7_chart_ratio_band`).
3. Virasoro band density asymptotic (`nuTildeG_two_mul_sq_eq`, `band_density_ratio_asymp`) and the
   unconditional summed raw band mass bound `spinZ_L7_raw_band_mass` against `M[Φ]` (via `nuTildeG`
   shift monotonicity and `nuTildeG_mul_le_rhoV` from `SpinZL5Shift` / `SpinZL4NuVShift`).
4. Real-band forward series, continuity/measurability near `ζ = 0` without `K1PosHyp`, and the
   superpolynomially small forward tail `m > M_1` (`spinZ_eqF29` + `spinZ_L7_part2_cauchy_three_halves`).
5. Poisson freezing (`p_ν(s) ≤ exp(S - s) p_ν(S)`), column summation, and the unconditional headline
   band bound `spinZ_L7_band_mass` (`eq:airy-band-mass`) with `M[Φ]` explicit.
-/

@[expose] public section

open Real Complex Filter Topology Set Metric MeasureTheory Finset
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: Band definitions and slit-to-band change of variables -/

private lemma log_le_rpow_div {a α : ℝ} (ha : 1 ≤ a) (hα : 0 < α) :
    Real.log a ≤ a ^ α / α := by
  have ha0 : 0 < a := by linarith
  have h1 : α * Real.log a ≤ a ^ α - 1 := by
    rw [Real.rpow_def_of_pos ha0, mul_comm (Real.log a) α]
    linarith [Real.add_one_le_exp (α * Real.log a)]
  rw [le_div_iff₀ hα]
  linarith

private lemma xiStar_ge_one_seventh : (1 / 7 : ℝ) ≤ xiStar := by
  have hsinh : Real.sinh (π * xiStar) = 1 := sinh_pi_mul_xiStar
  have h12 : Real.sinh (1 / 2 : ℝ) < 1 := by
    rw [Real.sinh_eq]
    have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hpos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
    linarith
  have hlt : (1 / 2 : ℝ) < π * xiStar :=
    Real.sinh_lt_sinh.mp (by rw [hsinh]; exact h12)
  have hπ : π < 7 / 2 := by linarith [Real.pi_lt_d2]
  nlinarith [xiStar_pos]

/-- Common spectral shift `d_ℓ = ℓ / s_a` (`spinnotes:L7`(3), line 1053). -/
noncomputable def airyShift (a : ℝ) (ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) / airyScale a

/-- Real-band upper-slit-face evaluation of `\widehat{\mathcal F}^{(k)}_{n, j}(u)` for `u ≤ 0`
(`spinnotes:L7`(3), `eq:L32`): evaluated at `b = √(b_{t,j}² + (s_a / (4a)) (-u)) ≥ b_{t,j}`. -/
noncomputable def airyFHatBand (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (u : ℝ) : ℂ :=
  let Δ := (j : ℝ) / (2 * a)
  let bt := btOf kappaStar Δ
  let b := √(bt ^ 2 + (airyScale a / (4 * a)) * (-u))
  ((q0 : ℂ)⁻¹ ^ k) * (airyPrefactor a : ℂ) *
    Complex.exp (((12 * a * spinL Δ b : ℝ) : ℂ)) * slitRow bt a Φ N μ j k b

/-- Band mass `B_{j, k} = ∫_{-L_n}^0 |\widehat{\mathcal F}^{(k)}_{n, j}(u)| du`
(`spinnotes:L7`(3), `eq:airy-band-mass`). -/
noncomputable def airyBandMass (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) : ℝ :=
  ∫ u in Icc (-airyLn a) 0, ‖airyFHatBand a Φ N μ j k u‖

lemma airyShift_nonneg {a : ℝ} (ha : 0 < a) (ℓ : ℕ) : 0 ≤ airyShift a ℓ := by
  unfold airyShift
  exact div_nonneg (Nat.cast_nonneg _) (airyScale_pos ha).le

lemma airyBandMass_nonneg (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) :
    0 ≤ airyBandMass a Φ N μ j k :=
  MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun _ _ => norm_nonneg _)

lemma airyFHatBand_neg_sq (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (t : ℝ) :
    airyFHatBand a Φ N μ j k (-t ^ 2) = airyFHatSlit a Φ N μ j k t := by
  unfold airyFHatBand airyFHatSlit
  simp

lemma norm_airyFHatBand {a : ℝ} (ha : 0 < a) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) (u : ℝ) :
    ‖airyFHatBand a Φ N μ j k u‖ =
      q0⁻¹ ^ k * airyPrefactor a *
        Real.exp (12 * a * spinL ((j : ℝ) / (2 * a))
          (√(btOf kappaStar ((j : ℝ) / (2 * a)) ^ 2 + (airyScale a / (4 * a)) * (-u)))) *
        ‖slitRow (btOf kappaStar ((j : ℝ) / (2 * a))) a Φ N μ j k
          (√(btOf kappaStar ((j : ℝ) / (2 * a)) ^ 2 + (airyScale a / (4 * a)) * (-u)))‖ := by
  unfold airyFHatBand
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg q0_pos.le, Real.norm_of_nonneg (airyPrefactor_pos ha).le,
    Complex.norm_exp, Complex.ofReal_re]

/-- Exact slit-to-band change of variables (`u = -t²`, `du = 2|t| dt`):
`∫_{-√L_n}^{√L_n} |t| ‖airyFHatSlit a Φ N μ j k t‖ dt = B_{j, k}` (`airyBandMass`).
Bridges `spinZ_L7_eqL41` directly to `spinZ_L7_band_mass` for Lemma L.7(4). -/
theorem airyBandMass_eq_slit_integral {a : ℝ} (ha : 0 < a) (Φ : ℝ × ℝ → ℝ) (N μ j k : ℕ) :
    ∫ t in Ioo (-√(airyLn a)) (√(airyLn a)), |t| * ‖airyFHatSlit a Φ N μ j k t‖ =
      airyBandMass a Φ N μ j k := by
  set L : ℝ := airyLn a with hL_def
  have hL_pos : 0 < L := Real.rpow_pos_of_pos ha _
  set R : ℝ := √L with hR_def
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hL_pos
  have hR_sq : R ^ 2 = L := Real.sq_sqrt hL_pos.le
  set f : ℝ → ℝ := fun t => |t| * ‖airyFHatSlit a Φ N μ j k t‖ with hf_def
  have hf_even : ∀ t : ℝ, f (-t) = f t := fun t => by
    simp only [f, abs_neg, norm_airyFHatSlit_neg]
  -- Split `Ioo (-R) R` into `Ioo (-R) 0` and `Ioo 0 R` (up to `{0}` of measure 0)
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
      · exfalso
        rcases hx2.1 with h1 | h1 <;> linarith [hx1.1]
      · rfl
      · exfalso
        rcases hx2.2 with h1 | h1 <;> linarith [hx1.2]
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · exact measure_mono_null hdiff (measure_singleton 0)
    · rw [Set.sdiff_eq_empty.mpr hsub]; simp
  -- Evenness: `∫_{(-R, 0)} f = ∫_{(0, R)} f`
  have hneg_eq : ∫ t in Ioo (-R) 0, f t = ∫ t in Ioo 0 R, f t := by
    have himg : (fun t : ℝ => -t) '' Ioo 0 R = Ioo (-R) 0 := by
      ext y; simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨t, ⟨ht0, htR⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨hy1, hy2⟩; exact ⟨-y, ⟨by linarith, by linarith⟩, by ring⟩
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ => (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    simp [hf_even t]
  -- Change of variables `g(t) = -t²` maps `Ioo 0 R` onto `Ioo (-L) 0` with `|g'(t)| = 2t`.
  have hcov : ∫ u in Ioo (-L) 0, ‖airyFHatBand a Φ N μ j k u‖ =
      2 * ∫ t in Ioo 0 R, f t := by
    have himg : (fun t : ℝ => -t ^ 2) '' Ioo 0 R = Ioo (-L) 0 := by
      ext u; simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨t, ⟨ht0, htR⟩, rfl⟩
        refine ⟨?_, by nlinarith⟩
        have : t ^ 2 < R ^ 2 := by nlinarith
        linarith
      · rintro ⟨hu1, hu2⟩
        refine ⟨√(-u), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
        · rw [hR_def]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
        · rw [Real.sq_sqrt (by linarith)]; ring
    have hinj : InjOn (fun t : ℝ => -t ^ 2) (Ioo 0 R) := by
      intro x hx y hy hxy
      have hx0 : 0 < x := hx.1
      have hy0 : 0 < y := hy.1
      nlinarith
    have hderiv : ∀ t ∈ Ioo 0 R, HasDerivWithinAt (fun t : ℝ => -t ^ 2) (-2 * t) (Ioo 0 R) t :=
      fun t _ => by
        have h := ((hasDerivAt_pow 2 t).neg).hasDerivWithinAt (s := Ioo 0 R)
        convert h using 1
        simp
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ht.1
    rw [airyFHatBand_neg_sq, smul_eq_mul, abs_of_neg (by linarith : -2 * t < 0)]
    dsimp only [f]
    rw [abs_of_pos ht0]
    ring
  -- Check integrability case split so `setIntegral_union` applies unconditionally
  unfold airyBandMass
  rw [← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Icc, hcov]
  rw [MeasureTheory.setIntegral_congr_set hsplit]
  by_cases hint : IntegrableOn f (Ioo 0 R)
  · have hint_neg : IntegrableOn f (Ioo (-R) 0) := by
      have himg : (fun t : ℝ => -t) '' Ioo 0 R = Ioo (-R) 0 := by
        ext y; simp only [Set.mem_image, Set.mem_Ioo]
        constructor
        · rintro ⟨t, ⟨ht0, htR⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨hy1, hy2⟩; exact ⟨-y, ⟨by linarith, by linarith⟩, by ring⟩
      rw [← himg]
      have h1 : IntegrableOn (fun t => |(-1 : ℝ)| • f (-t)) (Ioo 0 R) := by
        simpa [hf_even] using hint
      exact (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (fun t _ => (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn f).mpr h1
    change ∫ t in Ioo (-R) 0 ∪ Ioo 0 R, f t = 2 * ∫ t in Ioo 0 R, f t
    rw [MeasureTheory.setIntegral_union (disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1])
      measurableSet_Ioo hint_neg hint, hneg_eq]
    ring
  · -- If not integrable on `Ioo 0 R`, both integrals are `0` by Bochner integral convention
    have hnot_u : ¬ IntegrableOn f (Ioo (-R) 0 ∪ Ioo 0 R) := fun h =>
      hint (h.mono_set subset_union_right)
    change ∫ t in Ioo (-R) 0 ∪ Ioo 0 R, f t = 2 * ∫ t in Ioo 0 R, f t
    rw [MeasureTheory.integral_undef hnot_u, MeasureTheory.integral_undef hint, mul_zero]

/-! ### Section 2: Exact shift identity and Cardy chart ratio `eq:L-chart-ratio` -/

/-- Exact spectral shift identity (`spinnotes:L7`(3), line 1053):
`b_{j + ℓ}(u - d_ℓ) = b_j(u)` with `d_ℓ = ℓ / s_a`, for every `u : ℂ`, whenever
`Δ_{j + ℓ} = (j + ℓ) / (2 a) ≤ 2 ξ_*²` (`= κ_* / 2`). -/
theorem airyB_shift_eq {a : ℝ} (ha : 0 < a) {j ℓ : ℕ}
    (hΔ : ((j + ℓ : ℕ) : ℝ) / (2 * a) ≤ 2 * xiStar ^ 2) (u : ℂ) :
    airyB a (((j + ℓ : ℕ) : ℝ) / (2 * a)) (u - (airyShift a ℓ : ℂ)) =
      airyB a ((j : ℝ) / (2 * a)) u := by
  have hsc_ne : airyScale a ≠ 0 := (airyScale_pos ha).ne'
  have ha_ne : a ≠ 0 := ha.ne'
  have hΔj : (j : ℝ) / (2 * a) ≤ 2 * xiStar ^ 2 := by
    have hle : (j : ℝ) ≤ ((j + ℓ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right j ℓ
    exact le_trans (div_le_div_of_nonneg_right hle (by positivity)) hΔ
  have hbt1 : btOf kappaStar (((j + ℓ : ℕ) : ℝ) / (2 * a)) ^ 2 =
      (kappaStar - 2 * (((j + ℓ : ℕ) : ℝ) / (2 * a))) / 4 := by
    unfold btOf
    rw [max_eq_right (by unfold kappaStar; linarith)]
    refine Real.sq_sqrt ?_
    unfold kappaStar; linarith
  have hbt0 : btOf kappaStar ((j : ℝ) / (2 * a)) ^ 2 =
      (kappaStar - 2 * ((j : ℝ) / (2 * a))) / 4 := by
    unfold btOf
    rw [max_eq_right (by unfold kappaStar; linarith)]
    refine Real.sq_sqrt ?_
    unfold kappaStar; linarith
  unfold airyB airyShift
  congr 1
  have h1 : ((btOf kappaStar (((j + ℓ : ℕ) : ℝ) / (2 * a)) : ℝ) : ℂ) ^ 2 =
      (((kappaStar - 2 * (((j + ℓ : ℕ) : ℝ) / (2 * a))) / 4 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, hbt1]
  have h0 : ((btOf kappaStar ((j : ℝ) / (2 * a)) : ℝ) : ℂ) ^ 2 =
      (((kappaStar - 2 * ((j : ℝ) / (2 * a))) / 4 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, hbt0]
  rw [h1, h0]
  have hprod : (airyScale a / (4 * a)) * ((ℓ : ℝ) / airyScale a) = (ℓ : ℝ) / (4 * a) := by
    field_simp [hsc_ne, ha_ne]
  have hsub_real :
      (kappaStar - 2 * (((j + ℓ : ℕ) : ℝ) / (2 * a))) / 4 + (airyScale a / (4 * a)) * ((ℓ : ℝ) / airyScale a) =
        (kappaStar - 2 * ((j : ℝ) / (2 * a))) / 4 := by
    rw [hprod]
    push_cast
    field_simp [ha_ne]
    ring
  calc (((kappaStar - 2 * (((j + ℓ : ℕ) : ℝ) / (2 * a))) / 4 : ℝ) : ℂ) -
          ((airyScale a / (4 * a) : ℝ) : ℂ) * (u - (((ℓ : ℝ) / airyScale a : ℝ) : ℂ))
      = ((((kappaStar - 2 * (((j + ℓ : ℕ) : ℝ) / (2 * a))) / 4 +
          (airyScale a / (4 * a)) * ((ℓ : ℝ) / airyScale a) : ℝ)) : ℂ) -
          ((airyScale a / (4 * a) : ℝ) : ℂ) * u := by push_cast; ring
    _ = (((kappaStar - 2 * ((j : ℝ) / (2 * a))) / 4 : ℝ) : ℂ) -
          ((airyScale a / (4 * a) : ℝ) : ℂ) * u := by rw [hsub_real]

/-- Exact exponent of the Cardy chart ratio `q_0^{-ℓ} \widetilde H_{j, ℓ}(u) / \widetilde H_{j+ℓ}(u - d_ℓ)`
(`eq:L-chart-ratio`). -/
noncomputable def airyChartRatioExp (a : ℝ) (j ℓ : ℕ) (u : ℂ) : ℂ :=
  let Δj := (j : ℝ) / (2 * a)
  let Δr := ((j + ℓ : ℕ) : ℝ) / (2 * a)
  let b := airyB a Δj u
  ((π * (ℓ : ℝ) / xiStar : ℝ) : ℂ) + ((12 * a : ℝ) : ℂ) * (spinLC Δj b - spinLC Δr b)

/-- Exact identity for `eq:L-chart-ratio`:
`q_0^{-ℓ} \widetilde H_{j, ℓ}(u) = exp(airyChartRatioExp a j ℓ u) * \widetilde H_{j+ℓ}(u - d_ℓ)`. -/
theorem airyHShifted_chart_ratio_eq {a : ℝ} (ha : 0 < a) (Φ : ℝ × ℝ → ℝ) (N μ j ℓ : ℕ)
    (hΔ : ((j + ℓ : ℕ) : ℝ) / (2 * a) ≤ 2 * xiStar ^ 2) (u : ℂ) :
    ((q0 : ℂ)⁻¹ ^ ℓ) * airyHShifted a Φ N μ j ℓ u =
      Complex.exp (airyChartRatioExp a j ℓ u) *
        airyHShifted a Φ N μ (j + ℓ) 0 (u - (airyShift a ℓ : ℂ)) := by
  have hb := airyB_shift_eq ha hΔ u
  have hq0_pow : ((q0 : ℂ)⁻¹ ^ ℓ) = Complex.exp (((π * (ℓ : ℝ) / xiStar : ℝ) : ℂ)) := by
    unfold q0
    rw [← Complex.ofReal_inv, ← Real.exp_neg, neg_neg, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
      Complex.ofReal_exp]
    congr 2
    ring
  unfold airyHShifted airyChartRatioExp
  simp only [Nat.add_zero]
  rw [hb, hq0_pow]
  have hexp :
      Complex.exp (((π * (ℓ : ℝ) / xiStar : ℝ) : ℂ)) *
          Complex.exp (((12 * a : ℝ) : ℂ) * spinLC ((j : ℝ) / (2 * a)) (airyB a ((j : ℝ) / (2 * a)) u)) =
        Complex.exp (((π * (ℓ : ℝ) / xiStar : ℝ) : ℂ) +
          ((12 * a : ℝ) : ℂ) * (spinLC ((j : ℝ) / (2 * a)) (airyB a ((j : ℝ) / (2 * a)) u) -
            spinLC (((j + ℓ : ℕ) : ℝ) / (2 * a)) (airyB a ((j : ℝ) / (2 * a)) u))) *
          Complex.exp (((12 * a : ℝ) : ℂ) *
            spinLC (((j + ℓ : ℕ) : ℝ) / (2 * a)) (airyB a ((j : ℝ) / (2 * a)) u)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  calc Complex.exp (((π * (ℓ : ℝ) / xiStar : ℝ) : ℂ)) *
        ((airyPrefactor a : ℂ) *
          Complex.exp (((12 * a : ℝ) : ℂ) *
            spinLC ((j : ℝ) / (2 * a)) (airyB a ((j : ℝ) / (2 * a)) u)) *
          h8F a Φ N μ (j + ℓ) (airyB a ((j : ℝ) / (2 * a)) u))
      = (Complex.exp (((π * (ℓ : ℝ) / xiStar : ℝ) : ℂ)) *
          Complex.exp (((12 * a : ℝ) : ℂ) *
            spinLC ((j : ℝ) / (2 * a)) (airyB a ((j : ℝ) / (2 * a)) u))) *
          ((airyPrefactor a : ℂ) * h8F a Φ N μ (j + ℓ) (airyB a ((j : ℝ) / (2 * a)) u)) := by
            ring
    _ = (Complex.exp (((π * (ℓ : ℝ) / xiStar : ℝ) : ℂ) +
          ((12 * a : ℝ) : ℂ) * (spinLC ((j : ℝ) / (2 * a)) (airyB a ((j : ℝ) / (2 * a)) u) -
            spinLC (((j + ℓ : ℕ) : ℝ) / (2 * a)) (airyB a ((j : ℝ) / (2 * a)) u))) *
          Complex.exp (((12 * a : ℝ) : ℂ) *
            spinLC (((j + ℓ : ℕ) : ℝ) / (2 * a)) (airyB a ((j : ℝ) / (2 * a)) u))) *
          ((airyPrefactor a : ℂ) * h8F a Φ N μ (j + ℓ) (airyB a ((j : ℝ) / (2 * a)) u)) := by
            rw [hexp]
    _ = _ := by ring

lemma csqrt_re_ge_sqrt_re (z : ℂ) : Real.sqrt z.re ≤ (csqrt z).re := by
  have hsq : z.re = (csqrt z).re ^ 2 - (csqrt z).im ^ 2 := by
    have := congrArg Complex.re (csqrt_sq z)
    simpa [sq, Complex.mul_re] using this.symm
  have hle : z.re ≤ (csqrt z).re ^ 2 := by nlinarith [sq_nonneg (csqrt z).im]
  calc Real.sqrt z.re ≤ Real.sqrt ((csqrt z).re ^ 2) := Real.sqrt_le_sqrt hle
    _ = (csqrt z).re := Real.sqrt_sq (csqrt_re_nonneg z)

/-- **`eq:L-chart-ratio` on complex discs (`spinnotes:L7`(3), lines 1063–1064):**
there exists an explicit constant `C_rat > 0` such that for all `a > 0`, `j, ℓ : ℕ`, and `u : ℂ`
with `Δ_{j+ℓ} + (s_a / (4 a)) ‖u‖ ≤ ξ_*² / 4`:
`‖airyChartRatioExp a j ℓ u‖ ≤ C_rat * ℓ * (Δ_{j+ℓ} + a^{-2/3} ‖u‖)`.
Consequently, `q_0^{-ℓ} \widetilde H_{j, ℓ}(u) = (1 + O(ℓ (Δ_{j+ℓ} + a^{-2/3} ‖u‖))) \widetilde H_{j+ℓ}(u - d_ℓ)`
whenever the bound is `≤ 1`. -/
theorem spinZ_L7_chart_ratio_disc : ∃ Crat : ℝ, 0 < Crat ∧
    ∀ {a : ℝ}, 0 < a → ∀ {j ℓ : ℕ} {u : ℂ},
      ((j + ℓ : ℕ) : ℝ) / (2 * a) + (airyScale a / (4 * a)) * ‖u‖ ≤ xiStar ^ 2 / 4 →
      let Δr := ((j + ℓ : ℕ) : ℝ) / (2 * a)
      ‖airyChartRatioExp a j ℓ u‖ ≤ Crat * (ℓ : ℝ) * (Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖) ∧
      (Crat * (ℓ : ℝ) * (Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖) ≤ 1 →
        ‖Complex.exp (airyChartRatioExp a j ℓ u) - 1‖ ≤
          2 * Crat * (ℓ : ℝ) * (Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖)) := by
  have hξ := xiStar_pos
  have hπ := Real.pi_pos
  have hscC := airyScaleConst_pos
  set Crat : ℝ := (2 * π / xiStar ^ 3) * max 1 airyScaleConst with hCrat_def
  refine ⟨Crat, by positivity, ?_⟩
  intro a ha j ℓ u hsmall Δr
  set Δj : ℝ := (j : ℝ) / (2 * a) with hΔj_def
  set s : ℝ := airyScale a / (4 * a) with hs_def
  have hs_pos : 0 < s := div_pos (airyScale_pos ha) (by positivity)
  have hΔj_nn : 0 ≤ Δj := by positivity
  have hΔr_nn : 0 ≤ Δr := by positivity
  have hΔ_le : Δj ≤ Δr := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.le_add_right j ℓ
  have hΔr_small : Δr ≤ xiStar ^ 2 / 4 := by
    have : 0 ≤ s * ‖u‖ := mul_nonneg hs_pos.le (norm_nonneg u)
    linarith
  have hΔj_small : Δj ≤ 2 * xiStar ^ 2 := by nlinarith
  -- Compute `b² = ξ_*² - Δ_j / 2 - s u`
  set b : ℂ := airyB a Δj u with hb_def
  have hb_sq : b ^ 2 = ((xiStar ^ 2 - Δj / 2 : ℝ) : ℂ) - (s : ℂ) * u := by
    rw [hb_def]; unfold airyB
    rw [csqrt_sq]
    have hbt_sq : btOf kappaStar Δj ^ 2 = xiStar ^ 2 - Δj / 2 := by
      unfold btOf kappaStar
      rw [max_eq_right (by linarith), Real.sq_sqrt (by linarith)]
      ring
    rw [← Complex.ofReal_pow, hbt_sq]
  set z : ℂ := b ^ 2 + (Δj : ℂ) with hz_def
  set w : ℂ := b ^ 2 + (Δr : ℂ) with hw_def
  have hz_eq : z - ((xiStar ^ 2 : ℝ) : ℂ) = ((Δj / 2 : ℝ) : ℂ) - (s : ℂ) * u := by
    rw [hz_def, hb_sq]; push_cast; ring
  have hw_eq : w - ((xiStar ^ 2 : ℝ) : ℂ) = ((Δr - Δj / 2 : ℝ) : ℂ) - (s : ℂ) * u := by
    rw [hw_def, hb_sq]; push_cast; ring
  have hz_sub_norm : ‖z - ((xiStar ^ 2 : ℝ) : ℂ)‖ ≤ Δj / 2 + s * ‖u‖ := by
    rw [hz_eq]
    calc ‖((Δj / 2 : ℝ) : ℂ) - (s : ℂ) * u‖
        ≤ ‖((Δj / 2 : ℝ) : ℂ)‖ + ‖(s : ℂ) * u‖ := norm_sub_le _ _
      _ = Δj / 2 + s * ‖u‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hs_pos.le]
  have hw_sub_norm : ‖w - ((xiStar ^ 2 : ℝ) : ℂ)‖ ≤ Δr + s * ‖u‖ := by
    rw [hw_eq]
    have hdiff_nn : 0 ≤ Δr - Δj / 2 := by linarith
    calc ‖((Δr - Δj / 2 : ℝ) : ℂ) - (s : ℂ) * u‖
        ≤ ‖((Δr - Δj / 2 : ℝ) : ℂ)‖ + ‖(s : ℂ) * u‖ := norm_sub_le _ _
      _ = (Δr - Δj / 2) + s * ‖u‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hdiff_nn, Real.norm_of_nonneg hs_pos.le]
      _ ≤ Δr + s * ‖u‖ := by linarith
  -- Lower bounds on `Re z`, `Re w`, and hence `Re(csqrt z)`, `Re(csqrt w)`
  have hsu_re : -(s * ‖u‖) ≤ -((s : ℂ) * u).re := by
    have h1 : ((s : ℂ) * u).re ≤ ‖(s : ℂ) * u‖ := Complex.re_le_norm _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le] at h1
    linarith
  have hz_re : xiStar ^ 2 / 4 ≤ z.re := by
    have : z = ((xiStar ^ 2 : ℝ) : ℂ) + (((Δj / 2 : ℝ) : ℂ) - (s : ℂ) * u) := by
      rw [← hz_eq]; ring
    rw [this]; simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    linarith
  have hw_re : xiStar ^ 2 / 4 ≤ w.re := by
    have : w = ((xiStar ^ 2 : ℝ) : ℂ) + (((Δr - Δj / 2 : ℝ) : ℂ) - (s : ℂ) * u) := by
      rw [← hw_eq]; ring
    rw [this]; simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    linarith
  have hsz_re : xiStar / 2 ≤ (csqrt z).re := by
    have h := csqrt_re_ge_sqrt_re z
    have h2 : xiStar / 2 ≤ Real.sqrt z.re := by
      rw [show xiStar / 2 = Real.sqrt (xiStar ^ 2 / 4) by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hξ.le,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
      exact Real.sqrt_le_sqrt hz_re
    linarith
  have hsw_re : xiStar / 2 ≤ (csqrt w).re := by
    have h := csqrt_re_ge_sqrt_re w
    have h2 : xiStar / 2 ≤ Real.sqrt w.re := by
      rw [show xiStar / 2 = Real.sqrt (xiStar ^ 2 / 4) by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hξ.le,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
      exact Real.sqrt_le_sqrt hw_re
    linarith
  -- Denominators bounded below by `ξ_*`
  have hden_zw : xiStar ≤ ‖csqrt z + csqrt w‖ := by
    have := Complex.re_le_norm (csqrt z + csqrt w)
    simp only [Complex.add_re] at this; linarith
  have hden_z : xiStar ≤ ‖csqrt z + (xiStar : ℂ)‖ := by
    have := Complex.re_le_norm (csqrt z + (xiStar : ℂ))
    simp only [Complex.add_re, Complex.ofReal_re] at this; linarith
  have hden_w : xiStar ≤ ‖csqrt w + (xiStar : ℂ)‖ := by
    have := Complex.re_le_norm (csqrt w + (xiStar : ℂ))
    simp only [Complex.add_re, Complex.ofReal_re] at this; linarith
  have hzw_ne : csqrt z + csqrt w ≠ 0 := by
    intro h; rw [h, norm_zero] at hden_zw; linarith
  have hzxi_ne : csqrt z + (xiStar : ℂ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hden_z; linarith
  have hwxi_ne : csqrt w + (xiStar : ℂ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hden_w; linarith
  -- Exact conjugate-rationalization identity for `airyChartRatioExp`
  have hdiff_zw : csqrt z - csqrt w = -(((ℓ : ℝ) / (2 * a) : ℝ) : ℂ) / (csqrt z + csqrt w) := by
    rw [eq_div_iff hzw_ne]
    have hmul : (csqrt z - csqrt w) * (csqrt z + csqrt w) = csqrt z ^ 2 - csqrt w ^ 2 := by ring
    rw [hmul, csqrt_sq, csqrt_sq, hz_def, hw_def]
    dsimp only [Δr]
    rw [hΔj_def]
    push_cast
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp [ha_ne]
    ring
  have hE_eq : airyChartRatioExp a j ℓ u =
      ((π * (ℓ : ℝ) / xiStar : ℝ) : ℂ) *
        ((csqrt z - (xiStar : ℂ)) + (csqrt w - (xiStar : ℂ))) / (csqrt z + csqrt w) := by
    unfold airyChartRatioExp spinLC
    change ((π * (ℓ : ℝ) / xiStar : ℝ) : ℂ) +
        ((12 * a : ℝ) : ℂ) * ((π / 3 : ℂ) * (csqrt z + b) - (π / 3 : ℂ) * (csqrt w + b)) = _
    have h1 : ((12 * a : ℝ) : ℂ) * ((π / 3 : ℂ) * (csqrt z + b) - (π / 3 : ℂ) * (csqrt w + b)) =
        ((4 * π * a : ℝ) : ℂ) * (csqrt z - csqrt w) := by push_cast; ring
    rw [h1, hdiff_zw]
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hξ_ne : (xiStar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
    push_cast
    field_simp [ha_ne, hξ_ne, hzw_ne]
    ring
  -- Bound `‖csqrt z - ξ_*‖` and `‖csqrt w - ξ_*‖`
  have hcz_sub : ‖csqrt z - (xiStar : ℂ)‖ ≤ (Δj / 2 + s * ‖u‖) / xiStar := by
    have he : csqrt z - (xiStar : ℂ) = (z - ((xiStar ^ 2 : ℝ) : ℂ)) / (csqrt z + (xiStar : ℂ)) := by
      rw [eq_div_iff hzxi_ne]
      have : (csqrt z - (xiStar : ℂ)) * (csqrt z + (xiStar : ℂ)) = csqrt z ^ 2 - (xiStar : ℂ) ^ 2 := by ring
      rw [this, csqrt_sq]; push_cast; ring
    rw [he, norm_div]
    exact div_le_div₀ (by positivity) hz_sub_norm hξ hden_z
  have hcw_sub : ‖csqrt w - (xiStar : ℂ)‖ ≤ (Δr + s * ‖u‖) / xiStar := by
    have he : csqrt w - (xiStar : ℂ) = (w - ((xiStar ^ 2 : ℝ) : ℂ)) / (csqrt w + (xiStar : ℂ)) := by
      rw [eq_div_iff hwxi_ne]
      have : (csqrt w - (xiStar : ℂ)) * (csqrt w + (xiStar : ℂ)) = csqrt w ^ 2 - (xiStar : ℂ) ^ 2 := by ring
      rw [this, csqrt_sq]; push_cast; ring
    rw [he, norm_div]
    exact div_le_div₀ (by positivity) hw_sub_norm hξ hden_w
  -- Combine into the bound on `‖airyChartRatioExp‖`
  have hs_eq : s = airyScaleConst * a ^ (-(2 / 3 : ℝ)) := airyScale_div_four_a_eq_const ha
  have hmain : ‖airyChartRatioExp a j ℓ u‖ ≤ Crat * (ℓ : ℝ) * (Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
    rw [hE_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnum : ‖(csqrt z - (xiStar : ℂ)) + (csqrt w - (xiStar : ℂ))‖ ≤
        (2 * Δr + 2 * s * ‖u‖) / xiStar := by
      calc ‖(csqrt z - (xiStar : ℂ)) + (csqrt w - (xiStar : ℂ))‖
          ≤ ‖csqrt z - (xiStar : ℂ)‖ + ‖csqrt w - (xiStar : ℂ)‖ := norm_add_le _ _
        _ ≤ (Δj / 2 + s * ‖u‖) / xiStar + (Δr + s * ‖u‖) / xiStar := add_le_add hcz_sub hcw_sub
        _ = (Δj / 2 + Δr + 2 * s * ‖u‖) / xiStar := by ring
        _ ≤ (2 * Δr + 2 * s * ‖u‖) / xiStar := by
              apply div_le_div_of_nonneg_right _ hξ.le; linarith
    have hstep1 : (π * (ℓ : ℝ) / xiStar) * ‖(csqrt z - (xiStar : ℂ)) + (csqrt w - (xiStar : ℂ))‖ /
        ‖csqrt z + csqrt w‖ ≤
        (π * (ℓ : ℝ) / xiStar) * ((2 * Δr + 2 * s * ‖u‖) / xiStar) / xiStar := by
      refine div_le_div₀ (by positivity) ?_ hξ hden_zw
      exact mul_le_mul_of_nonneg_left hnum (by positivity)
    refine hstep1.trans ?_
    rw [hs_eq, hCrat_def]
    have h1 : Δr + airyScaleConst * a ^ (-(2 / 3 : ℝ)) * ‖u‖ ≤
        max 1 airyScaleConst * (Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
      have hm1 : (1 : ℝ) ≤ max 1 airyScaleConst := le_max_left _ _
      have hm2 : airyScaleConst ≤ max 1 airyScaleConst := le_max_right _ _
      have hnn : 0 ≤ a ^ (-(2 / 3 : ℝ)) * ‖u‖ := by positivity
      nlinarith
    have hcoeff_nn : 0 ≤ 2 * π * (ℓ : ℝ) / xiStar ^ 3 := by positivity
    calc (π * (ℓ : ℝ) / xiStar) * ((2 * Δr + 2 * (airyScaleConst * a ^ (-(2 / 3 : ℝ))) * ‖u‖) / xiStar) / xiStar
        = (2 * π * (ℓ : ℝ) / xiStar ^ 3) * (Δr + airyScaleConst * a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
            field_simp [hξ.ne']
      _ ≤ (2 * π * (ℓ : ℝ) / xiStar ^ 3) * (max 1 airyScaleConst * (Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖)) :=
            mul_le_mul_of_nonneg_left h1 hcoeff_nn
      _ = (2 * π / xiStar ^ 3) * max 1 airyScaleConst * (ℓ : ℝ) * (Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by
            ring
  refine ⟨hmain, fun hle1 => ?_⟩
  have h1 := Complex.norm_exp_sub_one_le (hmain.trans hle1)
  calc ‖Complex.exp (airyChartRatioExp a j ℓ u) - 1‖
      ≤ 2 * ‖airyChartRatioExp a j ℓ u‖ := h1
    _ ≤ 2 * (Crat * (ℓ : ℝ) * (Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖)) :=
          mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ = 2 * Crat * (ℓ : ℝ) * (Δr + a ^ (-(2 / 3 : ℝ)) * ‖u‖) := by ring

/-- **`eq:L-chart-ratio` on the real band `[-L_n, 0]` (`spinnotes:L7`(3), lines 1056–1062):**
for fixed `C₁, C_* > 0`, there exist `a₀ ≥ 100`, `C_b > 0`, `C_13 > 0` such that for all `a ≥ a₀`,
`j + ℓ ≤ J_2(a)`, `ℓ ≤ M_1(a) + K_n(a)`, and `x ∈ [-L_n, 0]`:
- `d_ℓ = airyShift a ℓ ≤ 1` (so `x - d_ℓ ∈ [-L_n - 1, 0]`);
- `‖exp(airyChartRatioExp a j ℓ x) - 1‖ ≤ C_b * ℓ * (a^{-1/3} (log a)^{1/3} + a^{-2/3} L_n) ≤ C_13 a^{-1/13}`;
- `‖exp(airyChartRatioExp a j ℓ x)‖ ≤ 2`, hence
  `q_0^{-ℓ} ‖airyHShifted a Φ N μ j ℓ x‖ ≤ 2 * ‖airyHShifted a Φ N μ (j+ℓ) 0 (x - d_ℓ)‖`. -/
theorem spinZ_L7_chart_ratio_band {C1 Cstar : ℝ} (hC1 : 0 < C1) (hCstar : 0 < Cstar) :
    ∃ a₀ Cb C13 : ℝ, 100 ≤ a₀ ∧ 0 < Cb ∧ 0 < C13 ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {j ℓ : ℕ},
        j + ℓ ≤ airyJ2 C1 Cstar a → ℓ ≤ airyM1 a + airyKn Cstar a →
        airyShift a ℓ ≤ 1 ∧
        ∀ {x : ℝ}, x ∈ Icc (-airyLn a) 0 →
          ‖Complex.exp (airyChartRatioExp a j ℓ (x : ℂ)) - 1‖ ≤
            Cb * (ℓ : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) +
              a ^ (-(2 / 3 : ℝ)) * airyLn a) ∧
          ‖Complex.exp (airyChartRatioExp a j ℓ (x : ℂ)) - 1‖ ≤ C13 * a ^ (-(1 / 13 : ℝ)) ∧
          ‖Complex.exp (airyChartRatioExp a j ℓ (x : ℂ))‖ ≤ 2 := by
  obtain ⟨Crat, hCrat, hDisc⟩ := spinZ_L7_chart_ratio_disc
  obtain ⟨a₁, CJ, ha₁2, hCJ, hJ2⟩ := airyJ2_div_two_a_le hC1 hCstar
  have hξ := xiStar_pos
  have hscC := airyScaleConst_pos
  have hcS : 0 < cStar * (12 : ℝ) ^ (1 / 3 : ℝ) := by
    have := cStar_pos; positivity
  set CM : ℝ := Cstar + 3 with hCM_def
  set K_lin : ℝ := Crat * max CJ 1 with hKlin_def
  set Cb : ℝ := 2 * K_lin with hCb_def
  set B_err : ℝ := K_lin * CM * (20 ^ (4 / 3 : ℝ) + 20) with hBerr_def
  set C13 : ℝ := 2 * B_err with hC13_def
  -- Thresholds for `a`
  set a_shift : ℝ := (20 * CM / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ))) ^ 10
  set a_small1 : ℝ := (16 * CJ / xiStar ^ 2) ^ 6
  set a_small2 : ℝ := (8 * airyScaleConst / xiStar ^ 2) ^ 2
  set a_err : ℝ := (2 * B_err) ^ 13
  set a₀ : ℝ := max (max (max 100 a₁) (Real.exp 1)) (max (max a_shift a_small1) (max a_small2 a_err))
  refine ⟨a₀, Cb, C13, by
    exact le_trans (le_max_left 100 a₁) ((le_max_left _ _).trans (le_max_left _ _)),
    by positivity, by positivity, ?_⟩
  intro a ha j ℓ hjℓ hℓ
  have ha100 : 100 ≤ a :=
    (le_max_left 100 a₁).trans (((le_max_left _ _).trans (le_max_left _ _)).trans ha)
  have ha₁ : a₁ ≤ a :=
    (le_max_right 100 a₁).trans (((le_max_left _ _).trans (le_max_left _ _)).trans ha)
  have hae : Real.exp 1 ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
  have ha_shift : a_shift ≤ a :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans ha
  have ha_small1 : a_small1 ≤ a :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans ha
  have ha_small2 : a_small2 ≤ a :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha
  have ha_err : a_err ≤ a :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha
  have ha_pos : 0 < a := by linarith
  have ha_ge1 : 1 ≤ a := by linarith
  have hlog1 : 1 ≤ Real.log a := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) hae
  have hlog0 : 0 ≤ Real.log a := by linarith
  have hLn1 : 1 ≤ airyLn a := Real.one_le_rpow ha_ge1 (by norm_num)
  have hlog_20 : Real.log a ≤ 20 * a ^ (1 / 20 : ℝ) := by
    have := log_le_rpow_div ha_ge1 (by norm_num : (0 : ℝ) < 1 / 20); linarith
  -- Bound `ℓ ≤ CM * a^{1/6} * log a`
  have hℓ_le : (ℓ : ℝ) ≤ CM * a ^ (1 / 6 : ℝ) * Real.log a := by
    have hM1 : (airyM1 a : ℝ) ≤ airyLn a * Real.log a + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hKn : (airyKn Cstar a : ℝ) ≤ Cstar * Real.log a + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hℓ' : (ℓ : ℝ) ≤ (airyM1 a : ℝ) + (airyKn Cstar a : ℝ) := by exact_mod_cast hℓ
    have hprod1 : (1 : ℝ) ≤ a ^ (1 / 6 : ℝ) * Real.log a :=
      one_le_mul_of_one_le_of_one_le hLn1 hlog1
    have hlog_le_prod : Real.log a ≤ a ^ (1 / 6 : ℝ) * Real.log a :=
      le_mul_of_one_le_left hlog0 hLn1
    have h1 : (ℓ : ℝ) ≤ a ^ (1 / 6 : ℝ) * Real.log a + Cstar * Real.log a + 2 := by
      unfold airyLn at hM1; linarith
    have h2 : Cstar * Real.log a ≤ Cstar * (a ^ (1 / 6 : ℝ) * Real.log a) :=
      mul_le_mul_of_nonneg_left hlog_le_prod hCstar.le
    rw [hCM_def]
    linarith
  -- Step 1: `airyShift a ℓ ≤ 1`
  have hshift_le : airyShift a ℓ ≤ 1 := by
    unfold airyShift airyScale
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 12) ha_pos.le]
    have hden_pos : 0 < cStar * ((12 : ℝ) ^ (1 / 3 : ℝ) * a ^ (1 / 3 : ℝ)) := by
      have := cStar_pos; positivity
    rw [div_le_one hden_pos]
    have hnum : (ℓ : ℝ) ≤ 20 * CM * a ^ (13 / 60 : ℝ) := by
      calc (ℓ : ℝ) ≤ CM * a ^ (1 / 6 : ℝ) * Real.log a := hℓ_le
        _ ≤ CM * a ^ (1 / 6 : ℝ) * (20 * a ^ (1 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_20 (by positivity)
        _ = 20 * CM * (a ^ (1 / 6 : ℝ) * a ^ (1 / 20 : ℝ)) := by ring
        _ = 20 * CM * a ^ (13 / 60 : ℝ) := by rw [← Real.rpow_add ha_pos]; norm_num
    have hpow : a ^ (13 / 60 : ℝ) * a ^ (1 / 10 : ℝ) ≤ a ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add ha_pos]
      exact Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num)
    have hbase : 20 * CM / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ)) ≤ a ^ (1 / 10 : ℝ) := by
      have h1 : ((20 * CM / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ))) ^ 10) ^ (1 / 10 : ℝ) =
          20 * CM / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← h1]
      exact Real.rpow_le_rpow (by positivity) ha_shift (by norm_num)
    have hbase' : 20 * CM ≤ cStar * (12 : ℝ) ^ (1 / 3 : ℝ) * a ^ (1 / 10 : ℝ) := by
      rw [div_le_iff₀ hcS] at hbase
      linarith
    calc (ℓ : ℝ) ≤ 20 * CM * a ^ (13 / 60 : ℝ) := hnum
      _ ≤ (cStar * (12 : ℝ) ^ (1 / 3 : ℝ) * a ^ (1 / 10 : ℝ)) * a ^ (13 / 60 : ℝ) :=
            mul_le_mul_of_nonneg_right hbase' (by positivity)
      _ = cStar * (12 : ℝ) ^ (1 / 3 : ℝ) * (a ^ (13 / 60 : ℝ) * a ^ (1 / 10 : ℝ)) := by ring
      _ ≤ cStar * (12 : ℝ) ^ (1 / 3 : ℝ) * a ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hpow hcS.le
      _ = cStar * ((12 : ℝ) ^ (1 / 3 : ℝ) * a ^ (1 / 3 : ℝ)) := by ring
  refine ⟨hshift_le, ?_⟩
  intro x hx
  have hx_norm : ‖(x : ℂ)‖ ≤ airyLn a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨hx.1, hx.2.trans (by positivity)⟩
  -- Bound `Δ_{j+ℓ} ≤ CJ * a^{-1/3} * (log a)^{1/3}` and verify `≤ ξ_*² / 8`
  have hΔr_bd := hJ2 ha₁ hjℓ
  have hΔr_small : ((j + ℓ : ℕ) : ℝ) / (2 * a) ≤ xiStar ^ 2 / 8 := by
    have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
      have := log_le_rpow_div ha_ge1 (by norm_num : (0 : ℝ) < 1 / 2); linarith
    have hlog13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
      norm_num at h1
      have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact h1.trans (mul_le_mul_of_nonneg_right h213 (by positivity))
    have h2 : 16 * CJ / xiStar ^ 2 ≤ a ^ (1 / 6 : ℝ) := by
      have h1 : ((16 * CJ / xiStar ^ 2) ^ 6) ^ (1 / 6 : ℝ) = 16 * CJ / xiStar ^ 2 := by
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← h1]
      exact Real.rpow_le_rpow (by positivity) ha_small1 (by norm_num)
    have h3 : 2 * CJ * a ^ (-(1 / 6 : ℝ)) ≤ xiStar ^ 2 / 8 := by
      rw [Real.rpow_neg ha_pos.le]
      rw [div_le_iff₀ (sq_pos_of_pos hξ)] at h2
      have hpos6 : 0 < a ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos ha_pos _
      rw [← div_eq_mul_inv, div_le_iff₀ hpos6]
      linarith
    have h4 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (-(1 / 6 : ℝ)) := by
      have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)
          ≤ a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog13 (by positivity)
        _ = 2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
        _ = 2 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
    calc ((j + ℓ : ℕ) : ℝ) / (2 * a)
        ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hΔr_bd
      _ = CJ * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ CJ * (2 * a ^ (-(1 / 6 : ℝ))) := mul_le_mul_of_nonneg_left h4 hCJ.le
      _ = 2 * CJ * a ^ (-(1 / 6 : ℝ)) := by ring
      _ ≤ xiStar ^ 2 / 8 := h3
  -- Bound `(s_a / (4 a)) * ‖x‖ ≤ ξ_*² / 8`
  have hsx_small : (airyScale a / (4 * a)) * ‖(x : ℂ)‖ ≤ xiStar ^ 2 / 8 := by
    rw [airyScale_div_four_a_eq_const ha_pos]
    have hprod : a ^ (-(2 / 3 : ℝ)) * airyLn a = a ^ (-(1 / 2 : ℝ)) := by
      unfold airyLn; rw [← Real.rpow_add ha_pos]; norm_num
    have hbase : 8 * airyScaleConst / xiStar ^ 2 ≤ a ^ (1 / 2 : ℝ) := by
      have h1 : ((8 * airyScaleConst / xiStar ^ 2) ^ 2) ^ (1 / 2 : ℝ) =
          8 * airyScaleConst / xiStar ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← h1]
      exact Real.rpow_le_rpow (by positivity) ha_small2 (by norm_num)
    rw [div_le_iff₀ (sq_pos_of_pos hξ)] at hbase
    have hpos2 : 0 < a ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ha_pos _
    have h3 : airyScaleConst * a ^ (-(1 / 2 : ℝ)) ≤ xiStar ^ 2 / 8 := by
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ hpos2]
      linarith
    calc airyScaleConst * a ^ (-(2 / 3 : ℝ)) * ‖(x : ℂ)‖
        ≤ airyScaleConst * a ^ (-(2 / 3 : ℝ)) * airyLn a :=
          mul_le_mul_of_nonneg_left hx_norm (by positivity)
      _ = airyScaleConst * (a ^ (-(2 / 3 : ℝ)) * airyLn a) := by ring
      _ = airyScaleConst * a ^ (-(1 / 2 : ℝ)) := by rw [hprod]
      _ ≤ xiStar ^ 2 / 8 := h3
  have hsmall : ((j + ℓ : ℕ) : ℝ) / (2 * a) + (airyScale a / (4 * a)) * ‖(x : ℂ)‖ ≤ xiStar ^ 2 / 4 := by
    linarith
  obtain ⟨_, hExp_bd⟩ := hDisc ha_pos hsmall
  -- Simplify `Crat * ℓ * (Δ_r + a^{-2/3} ‖x‖) ≤ K_lin * ℓ * (a^{-1/3} (log a)^{1/3} + a^{-2/3} L_n) ≤ B_err * a^{-1/13} ≤ 1`
  have hlin1 : Crat * (ℓ : ℝ) * (((j + ℓ : ℕ) : ℝ) / (2 * a) + a ^ (-(2 / 3 : ℝ)) * ‖(x : ℂ)‖) ≤
      K_lin * (ℓ : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) +
        a ^ (-(2 / 3 : ℝ)) * airyLn a) := by
    have hsum : ((j + ℓ : ℕ) : ℝ) / (2 * a) + a ^ (-(2 / 3 : ℝ)) * ‖(x : ℂ)‖ ≤
        max CJ 1 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) +
          a ^ (-(2 / 3 : ℝ)) * airyLn a) := by
      have hm1 : CJ ≤ max CJ 1 := le_max_left _ _
      have hm2 : (1 : ℝ) ≤ max CJ 1 := le_max_right _ _
      have h1 : ((j + ℓ : ℕ) : ℝ) / (2 * a) ≤
          max CJ 1 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by
        calc ((j + ℓ : ℕ) : ℝ) / (2 * a)
            ≤ CJ * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by
              linarith [hΔr_bd]
          _ ≤ max CJ 1 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_right hm1 (by positivity)
      have h2 : a ^ (-(2 / 3 : ℝ)) * ‖(x : ℂ)‖ ≤ max CJ 1 * (a ^ (-(2 / 3 : ℝ)) * airyLn a) := by
        calc a ^ (-(2 / 3 : ℝ)) * ‖(x : ℂ)‖
            ≤ 1 * (a ^ (-(2 / 3 : ℝ)) * airyLn a) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hx_norm (by positivity)
          _ ≤ max CJ 1 * (a ^ (-(2 / 3 : ℝ)) * airyLn a) :=
              mul_le_mul_of_nonneg_right hm2 (by positivity)
      linarith
    rw [hKlin_def]
    calc Crat * (ℓ : ℝ) * (((j + ℓ : ℕ) : ℝ) / (2 * a) + a ^ (-(2 / 3 : ℝ)) * ‖(x : ℂ)‖)
        ≤ Crat * (ℓ : ℝ) * (max CJ 1 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) +
            a ^ (-(2 / 3 : ℝ)) * airyLn a)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Crat * max CJ 1 * (ℓ : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) +
            a ^ (-(2 / 3 : ℝ)) * airyLn a) := by ring
  have hlin2 : K_lin * (ℓ : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) +
        a ^ (-(2 / 3 : ℝ)) * airyLn a) ≤ B_err * a ^ (-(1 / 13 : ℝ)) := by
    have hlog43 : (Real.log a) ^ (4 / 3 : ℝ) ≤ 20 ^ (4 / 3 : ℝ) * a ^ (1 / 15 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlog0 hlog_20 (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
      norm_num at h1; exact h1
    have ht1 : a ^ (1 / 6 : ℝ) * Real.log a * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) ≤
        20 ^ (4 / 3 : ℝ) * a ^ (-(1 / 13 : ℝ)) := by
      have hp1 : a ^ (1 / 6 : ℝ) * a ^ (-(1 / 3 : ℝ)) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      have hp2 : Real.log a * (Real.log a) ^ (1 / 3 : ℝ) = (Real.log a) ^ (4 / 3 : ℝ) := by
        calc Real.log a * (Real.log a) ^ (1 / 3 : ℝ)
            = (Real.log a) ^ (1 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
          _ = (Real.log a) ^ ((1 : ℝ) + 1 / 3) := (Real.rpow_add (by linarith : 0 < Real.log a) 1 (1 / 3 : ℝ)).symm
          _ = (Real.log a) ^ (4 / 3 : ℝ) := by norm_num
      have hp3 : a ^ (-(1 / 6 : ℝ)) * a ^ (1 / 15 : ℝ) = a ^ (-(1 / 10 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      have hdec : a ^ (-(1 / 10 : ℝ)) ≤ a ^ (-(1 / 13 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num)
      calc a ^ (1 / 6 : ℝ) * Real.log a * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ))
          = (a ^ (1 / 6 : ℝ) * a ^ (-(1 / 3 : ℝ))) * (Real.log a * (Real.log a) ^ (1 / 3 : ℝ)) := by ring
        _ = a ^ (-(1 / 6 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ) := by rw [hp1, hp2]
        _ ≤ a ^ (-(1 / 6 : ℝ)) * (20 ^ (4 / 3 : ℝ) * a ^ (1 / 15 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog43 (by positivity)
        _ = 20 ^ (4 / 3 : ℝ) * (a ^ (-(1 / 6 : ℝ)) * a ^ (1 / 15 : ℝ)) := by ring
        _ = 20 ^ (4 / 3 : ℝ) * a ^ (-(1 / 10 : ℝ)) := by rw [hp3]
        _ ≤ 20 ^ (4 / 3 : ℝ) * a ^ (-(1 / 13 : ℝ)) :=
            mul_le_mul_of_nonneg_left hdec (by positivity)
    have ht2 : a ^ (1 / 6 : ℝ) * Real.log a * (a ^ (-(2 / 3 : ℝ)) * airyLn a) ≤
        20 * a ^ (-(1 / 13 : ℝ)) := by
      have hp1 : a ^ (1 / 6 : ℝ) * (a ^ (-(2 / 3 : ℝ)) * airyLn a) = a ^ (-(1 / 3 : ℝ)) := by
        unfold airyLn
        rw [← mul_assoc, ← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]; norm_num
      have hp2 : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 20 : ℝ) = a ^ (-(17 / 60 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      have hdec : a ^ (-(17 / 60 : ℝ)) ≤ a ^ (-(1 / 13 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num)
      calc a ^ (1 / 6 : ℝ) * Real.log a * (a ^ (-(2 / 3 : ℝ)) * airyLn a)
          = (a ^ (1 / 6 : ℝ) * (a ^ (-(2 / 3 : ℝ)) * airyLn a)) * Real.log a := by ring
        _ = a ^ (-(1 / 3 : ℝ)) * Real.log a := by rw [hp1]
        _ ≤ a ^ (-(1 / 3 : ℝ)) * (20 * a ^ (1 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_20 (by positivity)
        _ = 20 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 20 : ℝ)) := by ring
        _ = 20 * a ^ (-(17 / 60 : ℝ)) := by rw [hp2]
        _ ≤ 20 * a ^ (-(1 / 13 : ℝ)) := mul_le_mul_of_nonneg_left hdec (by norm_num)
    rw [hBerr_def]
    calc K_lin * (ℓ : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) +
          a ^ (-(2 / 3 : ℝ)) * airyLn a)
        ≤ K_lin * (CM * a ^ (1 / 6 : ℝ) * Real.log a) *
            (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) + a ^ (-(2 / 3 : ℝ)) * airyLn a) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_le (by positivity)) (by positivity)
      _ = K_lin * CM * (a ^ (1 / 6 : ℝ) * Real.log a * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) +
            a ^ (1 / 6 : ℝ) * Real.log a * (a ^ (-(2 / 3 : ℝ)) * airyLn a)) := by ring
      _ ≤ K_lin * CM * (20 ^ (4 / 3 : ℝ) * a ^ (-(1 / 13 : ℝ)) + 20 * a ^ (-(1 / 13 : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)
      _ = K_lin * CM * (20 ^ (4 / 3 : ℝ) + 20) * a ^ (-(1 / 13 : ℝ)) := by ring
  have hBerr_le12 : B_err * a ^ (-(1 / 13 : ℝ)) ≤ 1 / 2 := by
    have h1 : 2 * B_err ≤ a ^ (1 / 13 : ℝ) := by
      have he : ((2 * B_err) ^ 13) ^ (1 / 13 : ℝ) = 2 * B_err := by
        rw [← Real.rpow_natCast _ 13, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← he]
      exact Real.rpow_le_rpow (by positivity) ha_err (by norm_num)
    rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
    linarith
  have hBerr_le1 : B_err * a ^ (-(1 / 13 : ℝ)) ≤ 1 := by linarith
  have hle1 : Crat * (ℓ : ℝ) * (((j + ℓ : ℕ) : ℝ) / (2 * a) + a ^ (-(2 / 3 : ℝ)) * ‖(x : ℂ)‖) ≤ 1 :=
    (hlin1.trans hlin2).trans hBerr_le1
  have hExp1 := hExp_bd hle1
  have hExp_lin : ‖Complex.exp (airyChartRatioExp a j ℓ (x : ℂ)) - 1‖ ≤
      Cb * (ℓ : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) +
        a ^ (-(2 / 3 : ℝ)) * airyLn a) := by
    rw [hCb_def]
    calc ‖Complex.exp (airyChartRatioExp a j ℓ (x : ℂ)) - 1‖
        ≤ 2 * Crat * (ℓ : ℝ) * (((j + ℓ : ℕ) : ℝ) / (2 * a) + a ^ (-(2 / 3 : ℝ)) * ‖(x : ℂ)‖) := hExp1
      _ = 2 * (Crat * (ℓ : ℝ) * (((j + ℓ : ℕ) : ℝ) / (2 * a) + a ^ (-(2 / 3 : ℝ)) * ‖(x : ℂ)‖)) := by ring
      _ ≤ 2 * (K_lin * (ℓ : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) +
            a ^ (-(2 / 3 : ℝ)) * airyLn a)) :=
          mul_le_mul_of_nonneg_left hlin1 (by norm_num)
      _ = 2 * K_lin * (ℓ : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) +
            a ^ (-(2 / 3 : ℝ)) * airyLn a) := by ring
  have hExp_13 : ‖Complex.exp (airyChartRatioExp a j ℓ (x : ℂ)) - 1‖ ≤ C13 * a ^ (-(1 / 13 : ℝ)) := by
    rw [hC13_def]
    calc ‖Complex.exp (airyChartRatioExp a j ℓ (x : ℂ)) - 1‖
        ≤ 2 * K_lin * (ℓ : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) +
            a ^ (-(2 / 3 : ℝ)) * airyLn a) := hExp_lin
      _ = 2 * (K_lin * (ℓ : ℝ) * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) +
            a ^ (-(2 / 3 : ℝ)) * airyLn a)) := by ring
      _ ≤ 2 * (B_err * a ^ (-(1 / 13 : ℝ))) :=
          mul_le_mul_of_nonneg_left hlin2 (by norm_num)
      _ = 2 * B_err * a ^ (-(1 / 13 : ℝ)) := by ring
  have hExp_le2 : ‖Complex.exp (airyChartRatioExp a j ℓ (x : ℂ))‖ ≤ 2 := by
    have htri : ‖Complex.exp (airyChartRatioExp a j ℓ (x : ℂ))‖ ≤
        1 + ‖Complex.exp (airyChartRatioExp a j ℓ (x : ℂ)) - 1‖ := by
      have h := norm_add_le (1 : ℂ) (Complex.exp (airyChartRatioExp a j ℓ (x : ℂ)) - 1)
      simpa using h
    have hsub1 : ‖Complex.exp (airyChartRatioExp a j ℓ (x : ℂ)) - 1‖ ≤ 1 := by
      calc ‖Complex.exp (airyChartRatioExp a j ℓ (x : ℂ)) - 1‖
          ≤ C13 * a ^ (-(1 / 13 : ℝ)) := hExp_13
        _ = 2 * (B_err * a ^ (-(1 / 13 : ℝ))) := by rw [hC13_def]; ring
        _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hBerr_le12 (by norm_num)
        _ = 1 := by norm_num
    linarith
  exact ⟨hExp_lin, hExp_13, hExp_le2⟩

/-! ### Section 3: Virasoro band density asymptotic and raw summed band mass bound -/

lemma cosh_sub_cosh_eq_exp (X Y : ℝ) :
    Real.cosh X - Real.cosh Y =
      (1 / 2 : ℝ) * Real.exp X * (1 - Real.exp (-(X - Y))) * (1 - Real.exp (-(X + Y))) := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp X * Real.exp (-(X - Y)) = Real.exp Y := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp X * Real.exp (-(X + Y)) = Real.exp (-Y) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp X * Real.exp (-(X - Y)) * Real.exp (-(X + Y)) = Real.exp (-X) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination (1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2 - (1 / 2 : ℝ) * h3

/-- Exact factored form of `g(2 a b²) = D_a(4 a b²) / √(2 a b²)` (`spinnotes:L7`(3), line 1039). -/
lemma nuTildeG_two_mul_sq_eq {a b : ℝ} (ha : 2 ≤ a) (hb : 0 < b) :
    nuTildeG a (2 * a * b ^ 2) =
      (Real.exp (4 * π * a * b) / (2 * Real.sqrt (2 * a) * b)) *
        (1 - Real.exp (-(4 * π * b * (a - Real.sqrt (a * (a - 2)))))) *
        (1 - Real.exp (-(4 * π * b * (a + Real.sqrt (a * (a - 2)))))) := by
  have ha0 : 0 < a := by linarith
  have hu : 0 < 2 * a * b ^ 2 := by positivity
  rw [nuTildeG_of_pos hu]
  have hsqrt_u : Real.sqrt (2 * a * b ^ 2) = Real.sqrt (2 * a) * b := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hb.le]
  have hDa : Da a (2 * (2 * a * b ^ 2)) =
      Real.cosh (4 * π * a * b) - Real.cosh (4 * π * Real.sqrt (a * (a - 2)) * b) := by
    unfold Da
    have hs1 : Real.sqrt (a * (2 * (2 * a * b ^ 2))) = 2 * a * b := by
      have : a * (2 * (2 * a * b ^ 2)) = (2 * a * b) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by positivity)]
    have hs2 : Real.sqrt ((a - 2) * (2 * (2 * a * b ^ 2))) = 2 * Real.sqrt (a * (a - 2)) * b := by
      have : (a - 2) * (2 * (2 * a * b ^ 2)) = (a * (a - 2)) * (2 * b) ^ 2 := by ring
      rw [this, Real.sqrt_mul (by nlinarith), Real.sqrt_sq (by positivity)]; ring
    rw [hs1, hs2]
    congr 2 <;> ring
  rw [hDa, hsqrt_u, cosh_sub_cosh_eq_exp]
  have e1 : 4 * π * a * b - 4 * π * Real.sqrt (a * (a - 2)) * b =
      4 * π * b * (a - Real.sqrt (a * (a - 2))) := by ring
  have e2 : 4 * π * a * b + 4 * π * Real.sqrt (a * (a - 2)) * b =
      4 * π * b * (a + Real.sqrt (a * (a - 2))) := by ring
  rw [e1, e2]
  ring

/-- Sharp lower bound on `g(2 a b²)` from `nuTildeG_two_mul_sq_eq`:
for `a ≥ 2`, `b > 0`, `g(2 a b²) ≥ (e^{4πab} (1 - e^{-4πb}) / (2 √(2a) b)) * (1 - e^{-4πab})`. -/
lemma nuTildeG_two_mul_sq_ge {a b : ℝ} (ha : 2 ≤ a) (hb : 0 < b) :
    (Real.exp (4 * π * a * b) * (1 - Real.exp (-4 * π * b)) / (2 * Real.sqrt (2 * a) * b)) *
        (1 - Real.exp (-4 * π * a * b)) ≤
      nuTildeG a (2 * a * b ^ 2) := by
  rw [nuTildeG_two_mul_sq_eq ha hb]
  have hπ := Real.pi_pos
  have h1 : 1 ≤ a - Real.sqrt (a * (a - 2)) := by
    have hsq : Real.sqrt (a * (a - 2)) ≤ a - 1 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ a - 1)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have h2 : a ≤ a + Real.sqrt (a * (a - 2)) := by linarith [Real.sqrt_nonneg (a * (a - 2))]
  have h4πb : 0 < 4 * π * b := by positivity
  have hf1 : 1 - Real.exp (-4 * π * b) ≤ 1 - Real.exp (-(4 * π * b * (a - Real.sqrt (a * (a - 2))))) := by
    have : -(4 * π * b * (a - Real.sqrt (a * (a - 2)))) ≤ -4 * π * b := by nlinarith
    linarith [Real.exp_le_exp.mpr this]
  have hf2 : 1 - Real.exp (-4 * π * a * b) ≤ 1 - Real.exp (-(4 * π * b * (a + Real.sqrt (a * (a - 2))))) := by
    have : -(4 * π * b * (a + Real.sqrt (a * (a - 2)))) ≤ -4 * π * a * b := by nlinarith
    linarith [Real.exp_le_exp.mpr this]
  have hnn1 : 0 ≤ 1 - Real.exp (-4 * π * b) := by
    have : Real.exp (-4 * π * b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hnn2 : 0 ≤ 1 - Real.exp (-4 * π * a * b) := by
    have : Real.exp (-4 * π * a * b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hnn0 : 0 ≤ Real.exp (4 * π * a * b) / (2 * Real.sqrt (2 * a) * b) := by positivity
  calc (Real.exp (4 * π * a * b) * (1 - Real.exp (-4 * π * b)) / (2 * Real.sqrt (2 * a) * b)) *
          (1 - Real.exp (-4 * π * a * b))
      = (Real.exp (4 * π * a * b) / (2 * Real.sqrt (2 * a) * b)) *
          ((1 - Real.exp (-4 * π * b)) * (1 - Real.exp (-4 * π * a * b))) := by ring
    _ ≤ (Real.exp (4 * π * a * b) / (2 * Real.sqrt (2 * a) * b)) *
          ((1 - Real.exp (-(4 * π * b * (a - Real.sqrt (a * (a - 2)))))) *
            (1 - Real.exp (-(4 * π * b * (a + Real.sqrt (a * (a - 2))))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hf1 hf2 hnn2 (hnn1.trans hf1)) hnn0
    _ = _ := by ring

/-- Pointwise density comparison helper (clean context, no `a₀` thresholds):
when `a ≥ 100`, `b, bL ∈ [ξ_* - δb, ξ_* + δb]` with `δb ≤ min (ξ_*/8) ((1 - e^{-4πξ_*})/(40π))`,
and `bL = √(b² + Δ)`, we have `airyPrefactor a * exp(12 a spinL Δ b) ≤ 2 s_a g(2 a bL²) g(2 a b²)`. -/
private lemma band_density_pointwise {a Δ b bL δb : ℝ} (ha100 : 100 ≤ a)
    (hδb1 : δb ≤ xiStar / 8) (hδb2 : δb ≤ (1 - Real.exp (-4 * π * xiStar)) / (40 * π))
    (hb_lo : xiStar - δb ≤ b) (hb_hi : b ≤ xiStar + δb)
    (hbL_lo : xiStar - δb ≤ bL) (hbL_hi : bL ≤ xiStar + δb)
    (hbL_eq : bL = √(b ^ 2 + Δ)) :
    airyPrefactor a * Real.exp (12 * a * spinL Δ b) ≤
      2 * airyScale a * nuTildeG a (2 * a * bL ^ 2) * nuTildeG a (2 * a * b ^ 2) := by
  have hξ := xiStar_pos
  have hπ := Real.pi_pos
  have ha_pos : 0 < a := by linarith
  have ha_ge2 : 2 ≤ a := by linarith
  have hb_pos : 0 < b := by linarith
  have hbL_pos : 0 < bL := by linarith
  have h1m_pos : 0 < 1 - Real.exp (-4 * π * xiStar) := by
    have : Real.exp (-4 * π * xiStar) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hg1 := nuTildeG_two_mul_sq_ge ha_ge2 hbL_pos
  have hg2 := nuTildeG_two_mul_sq_ge ha_ge2 hb_pos
  have h1m_ratio : ∀ t : ℝ, xiStar - δb ≤ t →
      (9 / 10 : ℝ) * (1 - Real.exp (-4 * π * xiStar)) ≤ 1 - Real.exp (-4 * π * t) := by
    intro t ht
    by_cases htx : xiStar ≤ t
    · have hle_arg : -4 * π * t ≤ -4 * π * xiStar := by
        have := mul_le_mul_of_nonneg_left htx (by positivity : (0 : ℝ) ≤ 4 * π)
        linarith
      have : Real.exp (-4 * π * t) ≤ Real.exp (-4 * π * xiStar) := Real.exp_le_exp.mpr hle_arg
      linarith
    · push Not at htx
      have ht_pos : 0 < t := by linarith
      have hdiff_pos : 0 ≤ xiStar - t := by linarith
      have hdiff_le : Real.exp (-4 * π * t) - Real.exp (-4 * π * xiStar) ≤ 4 * π * δb := by
        have h1 : Real.exp (-4 * π * t) - Real.exp (-4 * π * xiStar) =
            Real.exp (-4 * π * t) * (1 - Real.exp (-(4 * π * (xiStar - t)))) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        have h2 : 1 - Real.exp (-(4 * π * (xiStar - t))) ≤ 4 * π * (xiStar - t) := by
          linarith [Real.add_one_le_exp (-(4 * π * (xiStar - t)))]
        have h3 : Real.exp (-4 * π * t) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have hpos4 : 0 ≤ 4 * π * t := by positivity
          linarith)
        have h4 : 0 ≤ 1 - Real.exp (-(4 * π * (xiStar - t))) := by
          have hpos4 : 0 ≤ 4 * π * (xiStar - t) := by positivity
          have : Real.exp (-(4 * π * (xiStar - t))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
        rw [h1]
        calc Real.exp (-4 * π * t) * (1 - Real.exp (-(4 * π * (xiStar - t))))
            ≤ 1 * (4 * π * (xiStar - t)) := mul_le_mul h3 h2 h4 (by norm_num)
          _ = 4 * π * (xiStar - t) := one_mul _
          _ ≤ 4 * π * δb := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hδb_mul : 40 * π * δb ≤ 1 - Real.exp (-4 * π * xiStar) := by
        rw [le_div_iff₀ (by positivity)] at hδb2; linarith
      linarith
  have hm_b := h1m_ratio b hb_lo
  have hm_bL := h1m_ratio bL hbL_lo
  have htail_ge : ∀ t : ℝ, xiStar / 2 ≤ t → (19 / 20 : ℝ) ≤ 1 - Real.exp (-4 * π * a * t) := by
    intro t ht
    have hξ17 : (1 / 7 : ℝ) ≤ xiStar := xiStar_ge_one_seventh
    have ht14 : (1 / 14 : ℝ) ≤ t := by linarith
    have hexp_arg : 20 ≤ 4 * π * a * t := by
      have hπ3 : (3 : ℝ) ≤ π := Real.pi_gt_three.le
      have h1 : (12 : ℝ) * 100 ≤ 4 * π * a :=
        mul_le_mul (by linarith : (12 : ℝ) ≤ 4 * π) ha100 (by norm_num) (by positivity)
      have h2 : (12 : ℝ) * 100 * (1 / 14 : ℝ) ≤ 4 * π * a * t :=
        mul_le_mul h1 ht14 (by norm_num) (by positivity)
      linarith
    have hexp_le : Real.exp (-4 * π * a * t) ≤ 1 / 20 := by
      have h1 : 1 + 4 * π * a * t ≤ Real.exp (4 * π * a * t) := by
        linarith [Real.add_one_le_exp (4 * π * a * t)]
      rw [show -4 * π * a * t = -(4 * π * a * t) by ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  have ht_b := htail_ge b (by linarith)
  have ht_bL := htail_ge bL (by linarith)
  have h12L : 12 * a * spinL Δ b = 4 * π * a * bL + 4 * π * a * b := by
    unfold spinL; rw [abs_of_pos hb_pos, ← hbL_eq]; ring
  have hscale : airyScale a / (8 * a) = xiStar / (betaTip * (12 * a) ^ (2 / 3 : ℝ)) := by
    have h := airyScale_div_four_a ha_pos
    calc airyScale a / (8 * a) = (airyScale a / (4 * a)) / 2 := by ring
      _ = (2 * xiStar / (betaTip * (12 * a) ^ (2 / 3 : ℝ))) / 2 := by rw [h]
      _ = xiStar / (betaTip * (12 * a) ^ (2 / 3 : ℝ)) := by ring
  have hpref : airyPrefactor a =
      (airyScale a / (8 * a)) * ((1 - Real.exp (-4 * π * xiStar)) ^ 2 / xiStar ^ 2) := by
    unfold airyPrefactor airyCV
    rw [hscale]
    have h12ne : (12 * a) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hξ.ne', betaTip_pos.ne', h12ne]
  have hbb_le : bL * b ≤ (9 / 8 : ℝ) ^ 2 * xiStar ^ 2 := by
    have hmul := mul_le_mul (by linarith : bL ≤ (9 / 8 : ℝ) * xiStar)
      (by linarith : b ≤ (9 / 8 : ℝ) * xiStar) hb_pos.le (by positivity)
    linarith
  have hprod_ge :
      (1 / 2 : ℝ) * ((1 - Real.exp (-4 * π * xiStar)) ^ 2 / xiStar ^ 2) ≤
        ((1 - Real.exp (-4 * π * bL)) * (1 - Real.exp (-4 * π * b)) / (bL * b)) *
          ((1 - Real.exp (-4 * π * a * bL)) * (1 - Real.exp (-4 * π * a * b))) := by
    have hm_b_nn : 0 ≤ 1 - Real.exp (-4 * π * b) := by linarith
    have hm_bL_nn : 0 ≤ 1 - Real.exp (-4 * π * bL) := by linarith
    have hnum1 : (81 / 100 : ℝ) * (1 - Real.exp (-4 * π * xiStar)) ^ 2 ≤
        (1 - Real.exp (-4 * π * bL)) * (1 - Real.exp (-4 * π * b)) := by
      have := mul_le_mul hm_bL hm_b (by positivity) hm_bL_nn
      linarith
    have hnum2 : (361 / 400 : ℝ) ≤
        (1 - Real.exp (-4 * π * a * bL)) * (1 - Real.exp (-4 * π * a * b)) := by
      have := mul_le_mul ht_bL ht_b (by norm_num) (by linarith)
      linarith
    have hquot : ((81 / 100 : ℝ) * (1 - Real.exp (-4 * π * xiStar)) ^ 2) / ((9 / 8 : ℝ) ^ 2 * xiStar ^ 2) ≤
        (1 - Real.exp (-4 * π * bL)) * (1 - Real.exp (-4 * π * b)) / (bL * b) :=
      div_le_div₀ (mul_nonneg hm_bL_nn hm_b_nn) hnum1 (mul_pos hbL_pos hb_pos) hbb_le
    have hconst : (1 / 2 : ℝ) ≤ (81 / 100 : ℝ) / (9 / 8 : ℝ) ^ 2 * (361 / 400 : ℝ) := by norm_num
    have hq2 : (81 / 100 : ℝ) / (9 / 8 : ℝ) ^ 2 * ((1 - Real.exp (-4 * π * xiStar)) ^ 2 / xiStar ^ 2) ≤
        (1 - Real.exp (-4 * π * bL)) * (1 - Real.exp (-4 * π * b)) / (bL * b) := by
      have he : ((81 / 100 : ℝ) * (1 - Real.exp (-4 * π * xiStar)) ^ 2) / ((9 / 8 : ℝ) ^ 2 * xiStar ^ 2) =
          (81 / 100 : ℝ) / (9 / 8 : ℝ) ^ 2 * ((1 - Real.exp (-4 * π * xiStar)) ^ 2 / xiStar ^ 2) := by ring
      linarith
    have hq_nn : 0 ≤ (1 - Real.exp (-4 * π * bL)) * (1 - Real.exp (-4 * π * b)) / (bL * b) :=
      div_nonneg (mul_nonneg hm_bL_nn hm_b_nn) (mul_pos hbL_pos hb_pos).le
    calc (1 / 2 : ℝ) * ((1 - Real.exp (-4 * π * xiStar)) ^ 2 / xiStar ^ 2)
        ≤ ((81 / 100 : ℝ) / (9 / 8 : ℝ) ^ 2 * (361 / 400 : ℝ)) *
            ((1 - Real.exp (-4 * π * xiStar)) ^ 2 / xiStar ^ 2) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = ((81 / 100 : ℝ) / (9 / 8 : ℝ) ^ 2 * ((1 - Real.exp (-4 * π * xiStar)) ^ 2 / xiStar ^ 2)) *
            (361 / 400 : ℝ) := by ring
      _ ≤ ((1 - Real.exp (-4 * π * bL)) * (1 - Real.exp (-4 * π * b)) / (bL * b)) *
            ((1 - Real.exp (-4 * π * a * bL)) * (1 - Real.exp (-4 * π * a * b))) :=
          mul_le_mul hq2 hnum2 (by norm_num) hq_nn
  have hsq2a : Real.sqrt (2 * a) * Real.sqrt (2 * a) = 2 * a := Real.mul_self_sqrt (by positivity)
  have hsc_pos : 0 < airyScale a := airyScale_pos ha_pos
  have hg_prod : ((Real.exp (4 * π * a * bL) * (1 - Real.exp (-4 * π * bL)) / (2 * Real.sqrt (2 * a) * bL)) *
        (1 - Real.exp (-4 * π * a * bL))) *
      ((Real.exp (4 * π * a * b) * (1 - Real.exp (-4 * π * b)) / (2 * Real.sqrt (2 * a) * b)) *
        (1 - Real.exp (-4 * π * a * b))) ≤
      nuTildeG a (2 * a * bL ^ 2) * nuTildeG a (2 * a * b ^ 2) := by
    have hnn_b : 0 ≤ (Real.exp (4 * π * a * b) * (1 - Real.exp (-4 * π * b)) / (2 * Real.sqrt (2 * a) * b)) *
        (1 - Real.exp (-4 * π * a * b)) := by
      have h1 : 0 ≤ 1 - Real.exp (-4 * π * b) := by linarith [hm_b]
      have h2 : 0 ≤ 1 - Real.exp (-4 * π * a * b) := by linarith [ht_b]
      positivity
    exact mul_le_mul hg1 hg2 hnn_b (nuTildeG_nonneg ha_ge2 _)
  have hgoal_alg :
      2 * airyScale a *
        (((Real.exp (4 * π * a * bL) * (1 - Real.exp (-4 * π * bL)) / (2 * Real.sqrt (2 * a) * bL)) *
            (1 - Real.exp (-4 * π * a * bL))) *
          ((Real.exp (4 * π * a * b) * (1 - Real.exp (-4 * π * b)) / (2 * Real.sqrt (2 * a) * b)) *
            (1 - Real.exp (-4 * π * a * b)))) =
      2 * (airyScale a / (8 * a)) * Real.exp (12 * a * spinL Δ b) *
        (((1 - Real.exp (-4 * π * bL)) * (1 - Real.exp (-4 * π * b)) / (bL * b)) *
          ((1 - Real.exp (-4 * π * a * bL)) * (1 - Real.exp (-4 * π * a * b)))) := by
    rw [h12L, Real.exp_add]
    have hne1 : Real.sqrt (2 * a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne2 : bL ≠ 0 := hbL_pos.ne'
    have hne3 : b ≠ 0 := hb_pos.ne'
    have hne4 : a ≠ 0 := ha_pos.ne'
    field_simp [hne1, hne2, hne3, hne4]
    rw [show Real.sqrt (2 * a) ^ 2 = 2 * a by rw [sq, hsq2a]]
    ring
  calc airyPrefactor a * Real.exp (12 * a * spinL Δ b)
      = 2 * (airyScale a / (8 * a)) * Real.exp (12 * a * spinL Δ b) *
          ((1 / 2 : ℝ) * ((1 - Real.exp (-4 * π * xiStar)) ^ 2 / xiStar ^ 2)) := by
        rw [hpref]; ring
    _ ≤ 2 * (airyScale a / (8 * a)) * Real.exp (12 * a * spinL Δ b) *
          (((1 - Real.exp (-4 * π * bL)) * (1 - Real.exp (-4 * π * b)) / (bL * b)) *
            ((1 - Real.exp (-4 * π * a * bL)) * (1 - Real.exp (-4 * π * a * b)))) :=
        mul_le_mul_of_nonneg_left hprod_ge (by positivity)
    _ = 2 * airyScale a *
          (((Real.exp (4 * π * a * bL) * (1 - Real.exp (-4 * π * bL)) / (2 * Real.sqrt (2 * a) * bL)) *
              (1 - Real.exp (-4 * π * a * bL))) *
            ((Real.exp (4 * π * a * b) * (1 - Real.exp (-4 * π * b)) / (2 * Real.sqrt (2 * a) * b)) *
              (1 - Real.exp (-4 * π * a * b)))) := hgoal_alg.symm
    _ ≤ 2 * airyScale a * (nuTildeG a (2 * a * bL ^ 2) * nuTildeG a (2 * a * b ^ 2)) :=
        mul_le_mul_of_nonneg_left hg_prod (by positivity)
    _ = 2 * airyScale a * nuTildeG a (2 * a * bL ^ 2) * nuTildeG a (2 * a * b ^ 2) := by ring

/-- Band density comparison (`spinnotes:L7`(3), lines 1042–1050):
for `C₁, C_* > 0`, there exists `a₀ ≥ 100` such that for all `a ≥ a₀`, `r ≤ J_2(a)`, and
`x ∈ [-L_n - 1, 0]` (with `Δ_r = r / (2 a)` and `b = √(b_{t,r}² + (s_a / (4 a)) (-x))`):
- `ξ_* / 2 ≤ b` and `b ≤ 2 ξ_*`, `4 a b² + r = κ_* a - s_a x`;
- `airyPrefactor a * exp(12 a spinL Δ_r b) ≤ 2 * airyScale a * g(2 a b² + r) * g(2 a b²)`. -/
lemma band_density_le_two_nuTildeG {C1 Cstar : ℝ} (hC1 : 0 < C1) (hCstar : 0 < Cstar) :
    ∃ a₀ : ℝ, 100 ≤ a₀ ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {r : ℕ}, r ≤ airyJ2 C1 Cstar a →
      ∀ {x : ℝ}, x ∈ Icc (-airyLn a - 1) 0 →
        let Δ := (r : ℝ) / (2 * a)
        let b := √(btOf kappaStar Δ ^ 2 + (airyScale a / (4 * a)) * (-x))
        xiStar / 2 ≤ b ∧ b ≤ 2 * xiStar ∧
        2 * a * b ^ 2 + (r : ℝ) + 2 * a * b ^ 2 = kappaStar * a - airyScale a * x ∧
        airyPrefactor a * Real.exp (12 * a * spinL Δ b) ≤
          2 * airyScale a * nuTildeG a (2 * a * b ^ 2 + (r : ℝ)) * nuTildeG a (2 * a * b ^ 2) := by
  obtain ⟨a₁, CJ, ha₁2, hCJ, hJ2⟩ := airyJ2_div_two_a_le hC1 hCstar
  have hξ := xiStar_pos
  have hπ := Real.pi_pos
  have hscC := airyScaleConst_pos
  have h1m_pos : 0 < 1 - Real.exp (-4 * π * xiStar) := by
    have : Real.exp (-4 * π * xiStar) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  set δb : ℝ := min (xiStar / 8) ((1 - Real.exp (-4 * π * xiStar)) / (40 * π)) with hδb_def
  have hδb_pos : 0 < δb := lt_min (by positivity) (by positivity)
  set εsq : ℝ := xiStar * δb with hεsq_def
  have hεsq_pos : 0 < εsq := by positivity
  set a_d1 : ℝ := (4 * CJ / εsq) ^ 6
  set a_d2 : ℝ := (4 * airyScaleConst / εsq) ^ 2
  set a₀ : ℝ := max (max (max 100 a₁) (Real.exp 1)) (max a_d1 a_d2)
  refine ⟨a₀, (le_max_left 100 a₁).trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro a ha r hr x hx Δ b
  have ha100 : 100 ≤ a :=
    (le_max_left 100 a₁).trans (((le_max_left _ _).trans (le_max_left _ _)).trans ha)
  have ha₁ : a₁ ≤ a :=
    (le_max_right 100 a₁).trans (((le_max_left _ _).trans (le_max_left _ _)).trans ha)
  have ha_d1 : a_d1 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have ha_d2 : a_d2 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have ha_pos : 0 < a := by linarith
  have ha_ge1 : 1 ≤ a := by linarith
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha_ge1
  have hΔ_le : Δ ≤ εsq / 2 := by
    have hΔ_bd := hJ2 ha₁ hr
    have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
      have := log_le_rpow_div ha_ge1 (by norm_num : (0 : ℝ) < 1 / 2); linarith
    have hlog13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
      norm_num at h1
      have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact h1.trans (mul_le_mul_of_nonneg_right h213 (by positivity))
    have h4 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (-(1 / 6 : ℝ)) := by
      have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)
          ≤ a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog13 (by positivity)
        _ = 2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
        _ = 2 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
    have hbase : 4 * CJ / εsq ≤ a ^ (1 / 6 : ℝ) := by
      have he : ((4 * CJ / εsq) ^ 6) ^ (1 / 6 : ℝ) = 4 * CJ / εsq := by
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← he]
      exact Real.rpow_le_rpow (by positivity) ha_d1 (by norm_num)
    rw [div_le_iff₀ hεsq_pos] at hbase
    have h3 : 2 * CJ * a ^ (-(1 / 6 : ℝ)) ≤ εsq / 2 := by
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith
    calc Δ ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hΔ_bd
      _ = CJ * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ CJ * (2 * a ^ (-(1 / 6 : ℝ))) := mul_le_mul_of_nonneg_left h4 hCJ.le
      _ = 2 * CJ * a ^ (-(1 / 6 : ℝ)) := by ring
      _ ≤ εsq / 2 := h3
  have hsx_le : (airyScale a / (4 * a)) * (-x) ≤ εsq / 2 := by
    rw [airyScale_div_four_a_eq_const ha_pos]
    have hLn1 : 1 ≤ airyLn a := Real.one_le_rpow ha_ge1 (by norm_num)
    have hnegx : -x ≤ 2 * airyLn a := by linarith [hx.1]
    have hprod : a ^ (-(2 / 3 : ℝ)) * airyLn a = a ^ (-(1 / 2 : ℝ)) := by
      unfold airyLn; rw [← Real.rpow_add ha_pos]; norm_num
    have hbase : 4 * airyScaleConst / εsq ≤ a ^ (1 / 2 : ℝ) := by
      have he : ((4 * airyScaleConst / εsq) ^ 2) ^ (1 / 2 : ℝ) = 4 * airyScaleConst / εsq := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← he]
      exact Real.rpow_le_rpow (by positivity) ha_d2 (by norm_num)
    rw [div_le_iff₀ hεsq_pos] at hbase
    have h3 : 2 * airyScaleConst * a ^ (-(1 / 2 : ℝ)) ≤ εsq / 2 := by
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith
    calc airyScaleConst * a ^ (-(2 / 3 : ℝ)) * (-x)
        ≤ airyScaleConst * a ^ (-(2 / 3 : ℝ)) * (2 * airyLn a) :=
          mul_le_mul_of_nonneg_left hnegx (by positivity)
      _ = 2 * airyScaleConst * (a ^ (-(2 / 3 : ℝ)) * airyLn a) := by ring
      _ = 2 * airyScaleConst * a ^ (-(1 / 2 : ℝ)) := by rw [hprod]
      _ ≤ εsq / 2 := h3
  have hδb1 : δb ≤ xiStar / 8 := min_le_left _ _
  have hδb2 : δb ≤ (1 - Real.exp (-4 * π * xiStar)) / (40 * π) := min_le_right _ _
  have hεsq_le : εsq ≤ xiStar ^ 2 / 8 := by rw [hεsq_def]; nlinarith
  have hnegx_nn : 0 ≤ -x := by linarith [hx.2]
  have hsx_nn : 0 ≤ (airyScale a / (4 * a)) * (-x) :=
    mul_nonneg (div_nonneg (airyScale_pos ha_pos).le (by positivity)) hnegx_nn
  have hΔ_nn : 0 ≤ Δ := by positivity
  have hbt_sq : btOf kappaStar Δ ^ 2 = xiStar ^ 2 - Δ / 2 := by
    unfold btOf kappaStar
    rw [max_eq_right (by linarith), Real.sq_sqrt (by linarith)]
    ring
  have hb_sq : b ^ 2 = xiStar ^ 2 - Δ / 2 + (airyScale a / (4 * a)) * (-x) := by
    dsimp only [b]
    rw [Real.sq_sqrt (by rw [hbt_sq]; linarith), hbt_sq]
  set bL : ℝ := √(b ^ 2 + Δ) with hbL_def
  have hb_lo : xiStar - δb ≤ b := by
    have h1 : (xiStar - δb) ^ 2 ≤ b ^ 2 := by rw [hb_sq, hεsq_def] at *; nlinarith
    calc xiStar - δb = √((xiStar - δb) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ √(b ^ 2) := Real.sqrt_le_sqrt h1
      _ = b := Real.sqrt_sq (Real.sqrt_nonneg _)
  have hb_hi : b ≤ xiStar + δb := by
    have h1 : b ^ 2 ≤ (xiStar + δb) ^ 2 := by rw [hb_sq, hεsq_def] at *; nlinarith
    calc b = √(b ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      _ ≤ √((xiStar + δb) ^ 2) := Real.sqrt_le_sqrt h1
      _ = xiStar + δb := Real.sqrt_sq (by linarith)
  have hbL_lo : xiStar - δb ≤ bL :=
    hb_lo.trans ((Real.sqrt_sq (Real.sqrt_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))
  have hbL_hi : bL ≤ xiStar + δb := by
    have h1 : b ^ 2 + Δ ≤ (xiStar + δb) ^ 2 := by rw [hb_sq, hεsq_def] at *; nlinarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
  have hsum_eq : 2 * a * b ^ 2 + (r : ℝ) + 2 * a * b ^ 2 = kappaStar * a - airyScale a * x := by
    rw [hb_sq]
    unfold kappaStar
    have h2aΔ : 2 * a * Δ = (r : ℝ) := by dsimp only [Δ]; field_simp [ha_pos.ne']
    have h4as : 4 * a * (airyScale a / (4 * a)) = airyScale a := by field_simp [ha_pos.ne']
    linear_combination -h2aΔ - x * h4as
  have hbL_sq : bL ^ 2 = b ^ 2 + Δ := Real.sq_sqrt (by positivity)
  have h2abL : 2 * a * b ^ 2 + (r : ℝ) = 2 * a * bL ^ 2 := by
    rw [hbL_sq]
    have h2aΔ : 2 * a * Δ = (r : ℝ) := by dsimp only [Δ]; field_simp [ha_pos.ne']
    linarith
  refine ⟨by linarith, by linarith, hsum_eq, ?_⟩
  rw [h2abL]
  exact band_density_pointwise ha100 hδb1 hδb2 hb_lo hb_hi hbL_lo hbL_hi hbL_def

/-- The eight nonnegative integer shifts `(σL, σR)` of `h8ShiftOp N μ`. -/
def h8OffNM (N μ : ℕ) : Fin 8 → ℕ × ℕ :=
  ![(0, 0), (N, 0), (0, N), (N, N), (μ, μ), (μ + N, μ), (μ, μ + N), (μ + N, μ + N)]

lemma abs_h8Shift_le_sum (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ r : ℕ) (b : ℝ) :
    |h8Shift a Φ N μ r b| ≤
      ∑ i : Fin 8, |spinEvalT Φ (2 * a * b ^ 2 + r + (h8OffNM N μ i).1,
        2 * a * b ^ 2 + (h8OffNM N μ i).2)| := by
  rw [h8Shift_eq, Fin.sum_univ_eight]
  simp only [h8OffNM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_zero,
    add_zero, Nat.cast_add]
  have h : ∀ z : ℝ, -|z| ≤ z ∧ z ≤ |z| := fun z => ⟨neg_abs_le z, le_abs_self z⟩
  have e1 : 2 * a * b ^ 2 + (r : ℝ) + ((μ : ℝ) + (N : ℝ)) = 2 * a * b ^ 2 + (r : ℝ) + (μ : ℝ) + (N : ℝ) := by ring
  have e2 : 2 * a * b ^ 2 + ((μ : ℝ) + (N : ℝ)) = 2 * a * b ^ 2 + (μ : ℝ) + (N : ℝ) := by ring
  rw [e1, e2]
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    linarith [h (spinEvalT Φ (2 * a * b ^ 2 + r, 2 * a * b ^ 2)),
      h (spinEvalT Φ (2 * a * b ^ 2 + r + N, 2 * a * b ^ 2)),
      h (spinEvalT Φ (2 * a * b ^ 2 + r, 2 * a * b ^ 2 + N)),
      h (spinEvalT Φ (2 * a * b ^ 2 + r + N, 2 * a * b ^ 2 + N)),
      h (spinEvalT Φ (2 * a * b ^ 2 + r + μ, 2 * a * b ^ 2 + μ)),
      h (spinEvalT Φ (2 * a * b ^ 2 + r + μ + N, 2 * a * b ^ 2 + μ)),
      h (spinEvalT Φ (2 * a * b ^ 2 + r + μ, 2 * a * b ^ 2 + μ + N)),
      h (spinEvalT Φ (2 * a * b ^ 2 + r + μ + N, 2 * a * b ^ 2 + μ + N))]

/-- Helper: on the real band `x ≤ 0`, `airyHShifted a Φ N μ r ℓ (x : ℂ)` is real-valued up to `ofReal`
and continuous in `x` (when `SpinTestClass a Φ`). -/
lemma norm_airyHShifted_realBand {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N μ r ℓ : ℕ) {x : ℝ} (hx : x ≤ 0) :
    let Δ := (r : ℝ) / (2 * a)
    let b := √(btOf kappaStar Δ ^ 2 + (airyScale a / (4 * a)) * (-x))
    ‖airyHShifted a Φ N μ r ℓ (x : ℂ)‖ =
      airyPrefactor a * Real.exp (12 * a * spinL Δ b) * |h8Shift a Φ N μ (r + ℓ) b| := by
  intro Δ b
  have hB : airyB a Δ (x : ℂ) = (b : ℂ) := (airyZeta_realBand_slitFace ha hx).2.2.2.1
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hΔ0 : 0 ≤ Δ := by positivity
  have hspinL : spinLC Δ (b : ℂ) = ((spinL Δ b : ℝ) : ℂ) := by
    unfold spinLC spinL
    have harg : (b : ℂ) ^ 2 + (Δ : ℂ) = ((b ^ 2 + Δ : ℝ) : ℂ) := by push_cast; ring
    rw [harg, csqrt_ofReal (by positivity), abs_of_nonneg hb0]
    push_cast; ring
  unfold airyHShifted
  dsimp only
  rw [hB, hspinL, h8F_eq_shift_real ha hΦ N μ (r + ℓ) b]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (airyPrefactor_pos ha).le,
    Real.norm_eq_abs, Complex.norm_exp]
  congr 2
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- Continuity of `x ↦ ‖airyHShifted a Φ N μ r ℓ (x : ℂ)‖` on `(-∞, 0]`. -/
lemma continuousOn_norm_airyHShifted_realBand {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ}
    (hΦ : SpinTestClass a Φ) (N μ r ℓ : ℕ) :
    ContinuousOn (fun x : ℝ => ‖airyHShifted a Φ N μ r ℓ (x : ℂ)‖) (Iic 0) := by
  set Δ := (r : ℝ) / (2 * a)
  have hcont_b : Continuous (fun x : ℝ => √(btOf kappaStar Δ ^ 2 + (airyScale a / (4 * a)) * (-x))) := by
    fun_prop
  have hcont_eval : Continuous (spinEvalT Φ) := continuous_spinEvalT hΦ
  have hcont_shift : Continuous (fun b : ℝ => h8Shift a Φ N μ (r + ℓ) b) := by
    have heq : (fun b : ℝ => h8Shift a Φ N μ (r + ℓ) b) = fun b =>
        spinEvalT Φ (2 * a * b ^ 2 + (r + ℓ : ℕ), 2 * a * b ^ 2)
        - spinEvalT Φ (2 * a * b ^ 2 + (r + ℓ : ℕ) + N, 2 * a * b ^ 2)
        - spinEvalT Φ (2 * a * b ^ 2 + (r + ℓ : ℕ), 2 * a * b ^ 2 + N)
        + spinEvalT Φ (2 * a * b ^ 2 + (r + ℓ : ℕ) + N, 2 * a * b ^ 2 + N)
        - spinEvalT Φ (2 * a * b ^ 2 + (r + ℓ : ℕ) + μ, 2 * a * b ^ 2 + μ)
        + spinEvalT Φ (2 * a * b ^ 2 + (r + ℓ : ℕ) + μ + N, 2 * a * b ^ 2 + μ)
        + spinEvalT Φ (2 * a * b ^ 2 + (r + ℓ : ℕ) + μ, 2 * a * b ^ 2 + μ + N)
        - spinEvalT Φ (2 * a * b ^ 2 + (r + ℓ : ℕ) + μ + N, 2 * a * b ^ 2 + μ + N) := by
      ext b; exact h8Shift_eq a Φ N μ (r + ℓ) b
    rw [heq]
    fun_prop
  have hcont_rhs : Continuous (fun x : ℝ =>
      airyPrefactor a * Real.exp (12 * a * spinL Δ
        (√(btOf kappaStar Δ ^ 2 + (airyScale a / (4 * a)) * (-x)))) *
      |h8Shift a Φ N μ (r + ℓ) (√(btOf kappaStar Δ ^ 2 + (airyScale a / (4 * a)) * (-x)))|) := by
    unfold spinL
    fun_prop
  exact hcont_rhs.continuousOn.congr fun x hx => norm_airyHShifted_realBand ha hΦ N μ r ℓ hx

/-- **Unconditional summed raw band mass bound (`spinnotes:L7`(3), lines 1050–1051):**
for fixed `C₁, C_* > 0`, there exists `a₀ ≥ 100` such that for all `a ≥ a₀`, ALL `N, μ : ℕ`,
and ALL `Φ ∈ SpinTestClass a`:
`∑_{r = 0}^{J_2(a)} ∫_{-L_n - 1}^0 ‖\widetilde H_r(x)‖ dx ≤ 32 * M[Φ]`.
Proved unconditionally (no `SpinZEnclosures`, no `L.5`(2) hypothesis, no swap symmetry, no `Φ_vac`
bound) directly from `band_density_le_two_nuTildeG`, monotonicity of `nuTildeG` (`nuTildeG_shift_le`),
and `nuTildeG_mul_le_rhoV` (`g g ≤ 2 ρ_V`). -/
theorem spinZ_L7_raw_band_mass {C1 Cstar : ℝ} (hC1 : 0 < C1) (hCstar : 0 < Cstar) :
    ∃ a₀ : ℝ, 100 ≤ a₀ ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ : ℕ} {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
        (∀ r ≤ airyJ2 C1 Cstar a,
          IntegrableOn (fun x : ℝ => ‖airyHShifted a Φ N μ r 0 (x : ℂ)‖) (Icc (-airyLn a - 1) 0)) ∧
        ∑ r ∈ Finset.range (airyJ2 C1 Cstar a + 1),
          ∫ x in Icc (-airyLn a - 1) 0, ‖airyHShifted a Φ N μ r 0 (x : ℂ)‖ ≤
            32 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨a₀, ha₀100, hdens⟩ := band_density_le_two_nuTildeG hC1 hCstar
  refine ⟨a₀, ha₀100, ?_⟩
  intro a ha N μ Φ hΦ
  have ha100 : 100 ≤ a := ha₀100.trans ha
  have ha_ge2 : 2 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have hsc_pos : 0 < airyScale a := airyScale_pos ha_pos
  have hint_r : ∀ r ≤ airyJ2 C1 Cstar a,
      IntegrableOn (fun x : ℝ => ‖airyHShifted a Φ N μ r 0 (x : ℂ)‖) (Icc (-airyLn a - 1) 0) :=
    fun r _ => ((continuousOn_norm_airyHShifted_realBand ha_pos hΦ N μ r 0).mono
      (fun (_ : ℝ) (hx : _ ∈ Icc (-airyLn a - 1) 0) => hx.2)).integrableOn_Icc
  refine ⟨hint_r, ?_⟩
  -- `M[Φ]` integrability and `nuV ≤ muPlus`
  have hint_mu := ((spinZ_L0b_part1 ha_ge2).choose_spec.2 hΦ).2.1
  have hM_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    MeasureTheory.integral_nonneg fun _ => abs_nonneg _
  have hnuV_le_mu : ∫⁻ p, ENNReal.ofReal |spinEvalT Φ p| ∂(nuV a) ≤
      ENNReal.ofReal (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_mu (Eventually.of_forall fun _ => abs_nonneg _)]
    exact lintegral_mono' (by unfold muPlus; exact Measure.le_add_right le_rfl) le_rfl
  -- Work in `ENNReal` via `ofReal` so every intermediate step needs only measurability.
  suffices h_enn :
      ENNReal.ofReal (∑ r ∈ Finset.range (airyJ2 C1 Cstar a + 1),
        ∫ x in Icc (-airyLn a - 1) 0, ‖airyHShifted a Φ N μ r 0 (x : ℂ)‖) ≤
      ENNReal.ofReal (32 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) by
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_enn
  have hsum_nn : ∀ r ∈ Finset.range (airyJ2 C1 Cstar a + 1),
      0 ≤ ∫ x in Icc (-airyLn a - 1) 0, ‖airyHShifted a Φ N μ r 0 (x : ℂ)‖ :=
    fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun _ _ => norm_nonneg _)
  rw [ENNReal.ofReal_sum_of_nonneg hsum_nn]
  have hr_conv : ∀ r ∈ Finset.range (airyJ2 C1 Cstar a + 1),
      ENNReal.ofReal (∫ x in Icc (-airyLn a - 1) 0, ‖airyHShifted a Φ N μ r 0 (x : ℂ)‖) =
      ∫⁻ x in Icc (-airyLn a - 1) 0, ENNReal.ofReal ‖airyHShifted a Φ N μ r 0 (x : ℂ)‖ := by
    intro r hr
    rw [ofReal_integral_eq_lintegral_ofReal (hint_r r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
      (Eventually.of_forall fun _ => norm_nonneg _)]
  rw [Finset.sum_congr rfl hr_conv]
  -- Pointwise bound on each `r ≤ J_2` and `x ∈ [-L_n - 1, 0]` using the 8 shifts `h8OffNM N μ i`
  have hpt : ∀ r ∈ Finset.range (airyJ2 C1 Cstar a + 1),
      ∫⁻ x in Icc (-airyLn a - 1) 0, ENNReal.ofReal ‖airyHShifted a Φ N μ r 0 (x : ℂ)‖ ≤
        ∑ i : Fin 8,
          ENNReal.ofReal 4 *
            ∫⁻ E' in Ioi |(((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ) : ℤ) : ℝ)|,
              ENNReal.ofReal |spinEvalT Φ (sliceMap ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ)) E')| *
              ENNReal.ofReal (rhoV a E' ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ))) := by
    intro r hr
    have hr_le : r ≤ airyJ2 C1 Cstar a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    set Δ := (r : ℝ) / (2 * a)
    -- Step 1: pointwise bound inside the `x`-lintegral
    have hstep1 : ∫⁻ x in Icc (-airyLn a - 1) 0, ENNReal.ofReal ‖airyHShifted a Φ N μ r 0 (x : ℂ)‖ ≤
        ∫⁻ x in Icc (-airyLn a - 1) 0, ∑ i : Fin 8,
          ENNReal.ofReal (4 * airyScale a *
            |spinEvalT Φ (sliceMap ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ))
              (kappaStar * a - airyScale a * x + ((h8OffNM N μ i).1 : ℝ) + ((h8OffNM N μ i).2 : ℝ)))| *
            rhoV a (kappaStar * a - airyScale a * x + ((h8OffNM N μ i).1 : ℝ) + ((h8OffNM N μ i).2 : ℝ))
              ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ))) := by
      refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
      obtain ⟨hb_lo, _, hsum_eq, hdens_bd⟩ := hdens ha hr_le hx
      set b := √(btOf kappaStar Δ ^ 2 + (airyScale a / (4 * a)) * (-x))
      have hb_pos : 0 < b := lt_of_lt_of_le (by have := xiStar_pos; positivity) hb_lo
      rw [norm_airyHShifted_realBand ha_pos hΦ N μ r 0 hx.2, Nat.add_zero]
      have h8 := abs_h8Shift_le_sum a Φ N μ r b
      have hbd_real : airyPrefactor a * Real.exp (12 * a * spinL Δ b) * |h8Shift a Φ N μ r b| ≤
          ∑ i : Fin 8, 4 * airyScale a *
            |spinEvalT Φ (sliceMap ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ))
              (kappaStar * a - airyScale a * x + ((h8OffNM N μ i).1 : ℝ) + ((h8OffNM N μ i).2 : ℝ)))| *
            rhoV a (kappaStar * a - airyScale a * x + ((h8OffNM N μ i).1 : ℝ) + ((h8OffNM N μ i).2 : ℝ))
              ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ)) := by
        calc airyPrefactor a * Real.exp (12 * a * spinL Δ b) * |h8Shift a Φ N μ r b|
            ≤ (2 * airyScale a * nuTildeG a (2 * a * b ^ 2 + (r : ℝ)) * nuTildeG a (2 * a * b ^ 2)) *
                (∑ i : Fin 8, |spinEvalT Φ (2 * a * b ^ 2 + (r : ℝ) + ((h8OffNM N μ i).1 : ℝ),
                  2 * a * b ^ 2 + ((h8OffNM N μ i).2 : ℝ))|) :=
              mul_le_mul hdens_bd h8 (abs_nonneg _) (by
                have := nuTildeG_nonneg ha_ge2 (2 * a * b ^ 2 + (r : ℝ))
                have := nuTildeG_nonneg ha_ge2 (2 * a * b ^ 2)
                positivity)
          _ = ∑ i : Fin 8, 2 * airyScale a *
                |spinEvalT Φ (2 * a * b ^ 2 + (r : ℝ) + ((h8OffNM N μ i).1 : ℝ),
                  2 * a * b ^ 2 + ((h8OffNM N μ i).2 : ℝ))| *
                (nuTildeG a (2 * a * b ^ 2 + (r : ℝ)) * nuTildeG a (2 * a * b ^ 2)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; ring
          _ ≤ ∑ i : Fin 8, 4 * airyScale a *
                |spinEvalT Φ (sliceMap ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ))
                  (kappaStar * a - airyScale a * x + ((h8OffNM N μ i).1 : ℝ) + ((h8OffNM N μ i).2 : ℝ)))| *
                rhoV a (kappaStar * a - airyScale a * x + ((h8OffNM N μ i).1 : ℝ) + ((h8OffNM N μ i).2 : ℝ))
                  ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              set σL := (h8OffNM N μ i).1
              set σR := (h8OffNM N μ i).2
              set tL := 2 * a * b ^ 2 + (r : ℝ)
              set tR := 2 * a * b ^ 2
              set E' := kappaStar * a - airyScale a * x + (σL : ℝ) + (σR : ℝ)
              set J' : ℤ := (r : ℤ) + (σL : ℤ) - (σR : ℤ)
              have htL_pos : 0 < tL := by positivity
              have htR_pos : 0 < tR := by positivity
              have htL'_pos : 0 < tL + (σL : ℝ) := by positivity
              have htR'_pos : 0 < tR + (σR : ℝ) := by positivity
              -- Monotonicity of `nuTildeG`: `g(t) ≤ g(t + σ)`
              have hgL : nuTildeG a tL ≤ nuTildeG a (tL + (σL : ℝ)) := by
                have h := nuTildeG_shift_le ha_ge2 htL'_pos (Nat.cast_nonneg σL)
                rw [add_sub_cancel_right] at h
                have hexp : Real.exp (-(nuTildeA a * (σL : ℝ) / (2 * Real.sqrt (tL + (σL : ℝ))))) ≤ 1 := by
                  rw [Real.exp_le_one_iff]
                  have := nuTildeA_nonneg ha_ge2
                  have : 0 ≤ nuTildeA a * (σL : ℝ) / (2 * Real.sqrt (tL + (σL : ℝ))) := by positivity
                  linarith
                exact h.trans (mul_le_of_le_one_left (nuTildeG_nonneg ha_ge2 _) hexp)
              have hgR : nuTildeG a tR ≤ nuTildeG a (tR + (σR : ℝ)) := by
                have h := nuTildeG_shift_le ha_ge2 htR'_pos (Nat.cast_nonneg σR)
                rw [add_sub_cancel_right] at h
                have hexp : Real.exp (-(nuTildeA a * (σR : ℝ) / (2 * Real.sqrt (tR + (σR : ℝ))))) ≤ 1 := by
                  rw [Real.exp_le_one_iff]
                  have := nuTildeA_nonneg ha_ge2
                  have : 0 ≤ nuTildeA a * (σR : ℝ) / (2 * Real.sqrt (tR + (σR : ℝ))) := by positivity
                  linarith
                exact h.trans (mul_le_of_le_one_left (nuTildeG_nonneg ha_ge2 _) hexp)
              -- Identify `(E' ± J') / 2 = (tL + σL, tR + σR)`
              have hE'_eq : E' = (tL + (σL : ℝ)) + (tR + (σR : ℝ)) := by
                dsimp only [E', tL, tR]; linarith
              have hJ'_eq : (J' : ℝ) = (tL + (σL : ℝ)) - (tR + (σR : ℝ)) := by
                dsimp only [J', tL, tR]; push_cast; ring
              have hslice_eq : sliceMap J' E' = (tL + (σL : ℝ), tR + (σR : ℝ)) := by
                unfold sliceMap
                ext <;> simp [hE'_eq, hJ'_eq]
              have hEJ' : |(J' : ℝ)| < E' := by
                rw [hE'_eq, hJ'_eq, abs_lt]; constructor <;> linarith
              have hkappa_ge : 2 ≤ kappaStar * a := by
                unfold kappaStar
                have hξ17 : (1 / 7 : ℝ) ≤ xiStar := xiStar_ge_one_seventh
                nlinarith
              have hmax' : 2 ≤ E' + (J' : ℝ) ∨ 2 ≤ E' - (J' : ℝ) := by
                have hE2 : 2 ≤ E' := by
                  dsimp only [E']
                  have : 0 ≤ -(airyScale a * x) := by nlinarith [hx.2, hsc_pos]
                  have := Nat.cast_nonneg (α := ℝ) σL
                  have := Nat.cast_nonneg (α := ℝ) σR
                  linarith
                by_cases hJ0 : 0 ≤ (J' : ℝ)
                · left; linarith
                · right; linarith
              have hrho := nuTildeG_mul_le_rhoV ha_ge2 hEJ' hmax'
              have he1 : (E' + (J' : ℝ)) / 2 = tL + (σL : ℝ) := by rw [hE'_eq, hJ'_eq]; ring
              have he2 : (E' - (J' : ℝ)) / 2 = tR + (σR : ℝ) := by rw [hE'_eq, hJ'_eq]; ring
              rw [he1, he2] at hrho
              rw [hslice_eq]
              have hgg : nuTildeG a tL * nuTildeG a tR ≤ 2 * rhoV a E' J' :=
                (mul_le_mul hgL hgR (nuTildeG_nonneg ha_ge2 _) (nuTildeG_nonneg ha_ge2 _)).trans hrho
              have hc_nn : 0 ≤ 2 * airyScale a * |spinEvalT Φ (tL + (σL : ℝ), tR + (σR : ℝ))| := by
                positivity
              have hmul := mul_le_mul_of_nonneg_left hgg hc_nn
              linarith
      refine (ENNReal.ofReal_le_ofReal hbd_real).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro i _
      have hrho_nn : 0 ≤ rhoV a (kappaStar * a - airyScale a * x + ((h8OffNM N μ i).1 : ℝ) + ((h8OffNM N μ i).2 : ℝ))
          ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ)) := by
        -- `rhoV ≥ 0` on `|J'| < E'`
        obtain ⟨hb_lo, _, hsum_eq, _⟩ := hdens ha hr_le hx
        set b := √(btOf kappaStar Δ ^ 2 + (airyScale a / (4 * a)) * (-x))
        have hb_pos : 0 < b := lt_of_lt_of_le (by have := xiStar_pos; positivity) hb_lo
        set σL := (h8OffNM N μ i).1
        set σR := (h8OffNM N μ i).2
        set E' := kappaStar * a - airyScale a * x + (σL : ℝ) + (σR : ℝ)
        set J' : ℤ := (r : ℤ) + (σL : ℤ) - (σR : ℤ)
        have hEJ' : |(J' : ℝ)| < E' := by
          have h1 : E' = (2 * a * b ^ 2 + (r : ℝ) + (σL : ℝ)) + (2 * a * b ^ 2 + (σR : ℝ)) := by
            dsimp only [E']; linarith
          have h2 : (J' : ℝ) = (2 * a * b ^ 2 + (r : ℝ) + (σL : ℝ)) - (2 * a * b ^ 2 + (σR : ℝ)) := by
            dsimp only [J']; push_cast; ring
          rw [h1, h2, abs_lt]
          have : 0 < 2 * a * b ^ 2 := by positivity
          have := Nat.cast_nonneg (α := ℝ) r
          have := Nat.cast_nonneg (α := ℝ) σL
          have := Nat.cast_nonneg (α := ℝ) σR
          constructor <;> linarith
        exact (rhoV_pos ha_ge2 hEJ').le
      positivity
    refine hstep1.trans ?_
    rw [lintegral_finsetSum]
    · refine Finset.sum_le_sum fun i _ => ?_
      set σL := (h8OffNM N μ i).1
      set σR := (h8OffNM N μ i).2
      set J' : ℤ := (r : ℤ) + (σL : ℤ) - (σR : ℤ)
      set c : ℝ := kappaStar * a + (σL : ℝ) + (σR : ℝ)
      -- Affine change of variables `g(x) = c - s_a x` (`|g'(x)| = s_a`), injective on `Icc (-L_n - 1) 0`
      set g : ℝ → ℝ := fun x => c - airyScale a * x
      have hderiv : ∀ x ∈ Icc (-airyLn a - 1) 0, HasDerivWithinAt g (-airyScale a) (Icc (-airyLn a - 1) 0) x :=
        fun x _ => by
          have h := ((hasDerivAt_const x c).sub ((hasDerivAt_id x).const_mul (airyScale a))).hasDerivWithinAt
            (s := Icc (-airyLn a - 1) 0)
          convert h using 1
          · ext y; simp [g]
          · ring
      have hinj : InjOn g (Icc (-airyLn a - 1) 0) := by
        intro x _ y _ hxy
        dsimp only [g] at hxy
        have : airyScale a * x = airyScale a * y := by linarith
        exact mul_left_cancel₀ hsc_pos.ne' this
      have himg_sub : g '' Icc (-airyLn a - 1) 0 ⊆ Ioi |(J' : ℝ)| := by
        rintro E' ⟨x, hx, rfl⟩
        obtain ⟨hb_lo, _, hsum_eq, _⟩ := hdens ha hr_le hx
        set b := √(btOf kappaStar Δ ^ 2 + (airyScale a / (4 * a)) * (-x))
        have hb_pos : 0 < b := lt_of_lt_of_le (by have := xiStar_pos; positivity) hb_lo
        have h1 : g x = (2 * a * b ^ 2 + (r : ℝ) + (σL : ℝ)) + (2 * a * b ^ 2 + (σR : ℝ)) := by
          dsimp only [g, c]; linarith
        have h2 : (J' : ℝ) = (2 * a * b ^ 2 + (r : ℝ) + (σL : ℝ)) - (2 * a * b ^ 2 + (σR : ℝ)) := by
          dsimp only [J']; push_cast; ring
        rw [Set.mem_Ioi, h1, h2, abs_lt]
        have : 0 < 2 * a * b ^ 2 := by positivity
        have := Nat.cast_nonneg (α := ℝ) r
        have := Nat.cast_nonneg (α := ℝ) σL
        have := Nat.cast_nonneg (α := ℝ) σR
        constructor <;> linarith
      set F : ℝ → ℝ≥0∞ := fun E' =>
        ENNReal.ofReal |spinEvalT Φ (sliceMap J' E')| * ENNReal.ofReal (rhoV a E' J')
      have hcongr : ∀ x ∈ Icc (-airyLn a - 1) 0,
          ENNReal.ofReal (4 * airyScale a *
              |spinEvalT Φ (sliceMap J' (kappaStar * a - airyScale a * x + (σL : ℝ) + (σR : ℝ)))| *
              rhoV a (kappaStar * a - airyScale a * x + (σL : ℝ) + (σR : ℝ)) J') =
            ENNReal.ofReal 4 * (ENNReal.ofReal |-airyScale a| * F (g x)) := by
        intro x hx
        have he : kappaStar * a - airyScale a * x + (σL : ℝ) + (σR : ℝ) = g x := by
          dsimp only [g, c]; ring
        rw [he, abs_neg, abs_of_pos hsc_pos]
        dsimp only [F]
        have hgx : |(J' : ℝ)| < g x := himg_sub ⟨x, hx, rfl⟩
        have hrho_nn : 0 ≤ rhoV a (g x) J' := (rhoV_pos ha_ge2 hgx).le
        rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hsc_pos.le,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Icc hcongr,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul' le_rfl ?_
      have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
        hderiv hinj F
      rw [← hcov]
      exact lintegral_mono_set himg_sub
    · intro i _
      refine ENNReal.measurable_ofReal.comp ?_
      have h1 : Measurable (fun x : ℝ => kappaStar * a - airyScale a * x + ((h8OffNM N μ i).1 : ℝ) +
          ((h8OffNM N μ i).2 : ℝ)) := by fun_prop
      have h2 : Measurable (fun x : ℝ => |spinEvalT Φ (sliceMap ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) -
          ((h8OffNM N μ i).2 : ℤ)) (kappaStar * a - airyScale a * x + ((h8OffNM N μ i).1 : ℝ) +
          ((h8OffNM N μ i).2 : ℝ)))|) :=
        continuous_abs.measurable.comp ((continuous_spinEvalT hΦ).measurable.comp
          ((measurable_sliceMap _).comp h1))
      have h3 : Measurable (fun x : ℝ => rhoV a (kappaStar * a - airyScale a * x +
          ((h8OffNM N μ i).1 : ℝ) + ((h8OffNM N μ i).2 : ℝ))
          ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ))) :=
        (measurable_rhoV a _).comp h1
      exact (measurable_const.mul h2).mul h3
  -- Sum `hpt` over `r ∈ range (J_2 + 1)`, swap `∑_r` and `∑_{i : Fin 8}`, and bound each `i` by `4 * ∫ d(nuV)`
  calc ∑ r ∈ Finset.range (airyJ2 C1 Cstar a + 1),
        ∫⁻ x in Icc (-airyLn a - 1) 0, ENNReal.ofReal ‖airyHShifted a Φ N μ r 0 (x : ℂ)‖
      ≤ ∑ r ∈ Finset.range (airyJ2 C1 Cstar a + 1), ∑ i : Fin 8,
          ENNReal.ofReal 4 *
            ∫⁻ E' in Ioi |(((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ) : ℤ) : ℝ)|,
              ENNReal.ofReal |spinEvalT Φ (sliceMap ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ)) E')| *
              ENNReal.ofReal (rhoV a E' ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ))) :=
        Finset.sum_le_sum hpt
    _ = ∑ i : Fin 8, ENNReal.ofReal 4 *
          ∑ r ∈ Finset.range (airyJ2 C1 Cstar a + 1),
            ∫⁻ E' in Ioi |(((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ) : ℤ) : ℝ)|,
              ENNReal.ofReal |spinEvalT Φ (sliceMap ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ)) E')| *
              ENNReal.ofReal (rhoV a E' ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    _ ≤ ∑ _i : Fin 8, ENNReal.ofReal 4 * ∫⁻ p, ENNReal.ofReal |spinEvalT Φ p| ∂(nuV a) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl ?_
        have hfm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal |spinEvalT Φ p| :=
          ENNReal.measurable_ofReal.comp (continuous_spinEvalT hΦ).measurable.abs
        rw [lintegral_nuV a hfm]
        set d : ℤ := ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ)
        set B : ℤ → ℝ≥0∞ := fun J => ∫⁻ E in Ioi |(J : ℝ)|,
          ENNReal.ofReal |spinEvalT Φ (sliceMap J E)| * ENNReal.ofReal (rhoV a E J)
        have hinj : Function.Injective (fun r : ℕ => (r : ℤ) + d) := fun r1 r2 h => by
          have : (r1 : ℤ) = (r2 : ℤ) := add_right_cancel h
          exact Int.ofNat.inj this
        have hsum_eq : ∑ r ∈ Finset.range (airyJ2 C1 Cstar a + 1), B ((r : ℤ) + d) =
            ∑ J ∈ (Finset.range (airyJ2 C1 Cstar a + 1)).image (fun r : ℕ => (r : ℤ) + d), B J :=
          (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
        have hcongr_B : ∑ r ∈ Finset.range (airyJ2 C1 Cstar a + 1),
            ∫⁻ E' in Ioi |(((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ) : ℤ) : ℝ)|,
              ENNReal.ofReal |spinEvalT Φ (sliceMap ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ)) E')| *
              ENNReal.ofReal (rhoV a E' ((r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ))) =
            ∑ r ∈ Finset.range (airyJ2 C1 Cstar a + 1), B ((r : ℤ) + d) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hJ : (r : ℤ) + ((h8OffNM N μ i).1 : ℤ) - ((h8OffNM N μ i).2 : ℤ) = (r : ℤ) + d := by
            dsimp only [d]; ring
          rw [hJ]
        rw [hcongr_B, hsum_eq]
        exact sum_le_tsum _
    _ ≤ ∑ _i : Fin 8, ENNReal.ofReal 4 * ENNReal.ofReal (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
        Finset.sum_le_sum fun _ _ => mul_le_mul' le_rfl hnuV_le_mu
    _ = ENNReal.ofReal (32 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_mul (by norm_num),
          show ((8 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring


/-! ### Section 4: Real-band forward series, continuity near `ζ = 0`, and tail bound (`m > M_1`) -/

/-- Unconditional continuity of `ζ ↦ (p4DataHat ζ).h` and `ζ ↦ multCoeff c (p4DataHat ζ).P m`
on a small right half-disc `{ζ : ℂ | 0 ≤ ζ.re ∧ ‖ζ‖ ≤ δ}` (without `K1PosHyp`, using only
`p4_tip_jet` for `‖w‖ ≤ 1/2` and `p4DataHat_fields_continuousOn`). -/
lemma p4DataHat_nearZero_continuousOn : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
    (∀ ζ : ℂ, 0 ≤ ζ.re → ‖ζ‖ ≤ δ → ‖(p4DataHat ζ).w‖ ≤ 1 / 2) ∧
    ContinuousOn (fun ζ : ℂ => (p4DataHat ζ).h) {ζ : ℂ | 0 ≤ ζ.re ∧ ‖ζ‖ ≤ δ} ∧
    ∀ (c : ℝ) (n : ℕ),
      ContinuousOn (fun ζ : ℂ => multCoeff c (p4DataHat ζ).P n) {ζ : ℂ | 0 ≤ ζ.re ∧ ‖ζ‖ ≤ δ} := by
  obtain ⟨δj, Cj, hδj, _, hJet⟩ := p4_tip_jet
  set δ : ℝ := min δj (1 / 2) with hδ_def
  have hδ_pos : 0 < δ := lt_min hδj (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have hw_bd : ∀ ζ : ℂ, 0 ≤ ζ.re → ‖ζ‖ ≤ δ → ‖(p4DataHat ζ).w‖ ≤ 1 / 2 :=
    fun ζ hre hnorm => (hJet ζ hre (hnorm.trans (min_le_left _ _))).1
  set S : Set ℂ := {ζ : ℂ | 0 ≤ ζ.re ∧ ‖ζ‖ ≤ δ} with hS_def
  set U : Set ℂ := {ζ : ℂ | 0 ≤ ζ.re} \ {-Complex.I, Complex.I} with hU_def
  have hSU : S ⊆ U := by
    intro ζ hζ
    refine ⟨hζ.1, ?_⟩
    rintro (rfl | rfl)
    · have : (1 : ℝ) ≤ δ := by simpa using hζ.2
      linarith
    · have : (1 : ℝ) ≤ δ := by simpa using hζ.2
      linarith
  obtain ⟨hg1, hA4, hw, hg2, hg3, hqs⟩ := p4DataHat_fields_continuousOn
  have hg1S := hg1.mono hSU
  have hA4S := hA4.mono hSU
  have hwS := hw.mono hSU
  have hg2S := hg2.mono hSU
  have hg3S := hg3.mono hSU
  have hqsS := hqs.mono hSU
  have hne_wq : ∀ ζ ∈ S, 1 - (p4DataHat ζ).w * (p4DataHat ζ).qs ≠ 0 := fun ζ hζ =>
    sub_ne_zero.mpr ((p4DataHat ζ).w_mul_qs_ne_one
      (lt_of_le_of_lt (hw_bd ζ hζ.1 hζ.2) (by norm_num))
      (norm_p4DataHat_qs_le_one hζ.1)).symm
  have hh_cont : ContinuousOn (fun ζ : ℂ => (p4DataHat ζ).h) S := by
    intro ζ hζ
    unfold P4Data.h P4Data.P
    have h1 := (hg1S ζ hζ).mul (hqsS ζ hζ)
    have hden := (continuousWithinAt_const (b := (1 : ℂ))).sub ((hwS ζ hζ).mul (hqsS ζ hζ))
    have hnum := (hwS ζ hζ).mul (hqsS ζ hζ)
    have h2 := (hA4S ζ hζ).mul ((hnum.div hden (hne_wq ζ hζ)).sub
      (hnum.div (hden.pow 2) (pow_ne_zero 2 (hne_wq ζ hζ))))
    have h3 := (hg2S ζ hζ).mul (((hqsS ζ hζ).pow 2).sub
      (((continuousWithinAt_const (b := (2 : ℂ))).mul (hqsS ζ hζ)).mul (hqsS ζ hζ)))
    have h4 := (hg3S ζ hζ).mul (((hqsS ζ hζ).pow 3).sub
      (((continuousWithinAt_const (b := (3 : ℂ))).mul ((hqsS ζ hζ).pow 2)).mul (hqsS ζ hζ)))
    exact ((h1.add h2).add h3).add h4
  refine ⟨δ, hδ_pos, hδ_le, hw_bd, hh_cont, fun c n => ?_⟩
  have htc : ∀ r : ℕ, 1 ≤ r → r ≤ n →
      ContinuousOn (fun ζ : ℂ => (p4DataHat ζ).taylorCoeff r) S := by
    intro r _ _
    match r with
    | 0 => exact continuousOn_const
    | 1 =>
      intro ζ hζ
      have hden := ((continuousWithinAt_const (b := (1 : ℂ))).sub ((hwS ζ hζ).mul (hqsS ζ hζ))).pow 2
      have h1 := (hg1S ζ hζ).add ((hA4S ζ hζ).mul ((hwS ζ hζ).sub ((hwS ζ hζ).div hden (pow_ne_zero 2 (hne_wq ζ hζ)))))
      have h2 := h1.sub (((continuousWithinAt_const (b := (2 : ℂ))).mul (hg2S ζ hζ)).mul (hqsS ζ hζ))
      exact h2.sub (((continuousWithinAt_const (b := (3 : ℂ))).mul (hg3S ζ hζ)).mul ((hqsS ζ hζ).pow 2))
    | 2 => exact (hA4S.mul (hwS.pow 2)).add hg2S
    | 3 => exact (hA4S.mul (hwS.pow 3)).add hg3S
    | k + 4 => exact hA4S.mul (hwS.pow (k + 4))
  have hpoly := continuousOn_multCoeff_symbolP c (fun r ζ => (p4DataHat ζ).taylorCoeff r) n htc n
  refine hpoly.congr fun ζ hζ => ?_
  exact (p4DataHat ζ).multCoeff_eq_symbolP
    (lt_of_le_of_lt (hw_bd ζ hζ.1 hζ.2) (by norm_num)) c n

/-- Uniform pointwise bound on `‖h8F a Φ N μ j' (x : ℂ)‖` for real `x : ℝ` and arbitrary `N, μ, j' : ℕ`
(via `h8F_eq_shift_real` and `spinTestClass_exp_decay`). -/
lemma norm_h8F_real_uniform {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N μ j' : ℕ) (x : ℝ), ‖h8F a Φ N μ j' (x : ℂ)‖ ≤ B := by
  obtain ⟨C3, hC3, hdec⟩ := spinTestClass_exp_decay ha
  refine ⟨8 * (C3 * spinM2 a Φ), by have := spinM2_nonneg ha Φ; positivity, fun N μ j' x => ?_⟩
  rw [h8F_eq_shift_real (by linarith) hΦ N μ j' x, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_h8Shift_le_sum a Φ N μ j' x).trans ?_
  have hpt : ∀ p : ℝ × ℝ, |spinEvalT Φ p| ≤ C3 * spinM2 a Φ := fun p => by
    unfold spinEvalT
    refine (hdec hΦ _).trans ?_
    have hexp : Real.exp (-(π / 6) * Real.sqrt a * (|Real.sqrt (2 * p.1)| + |Real.sqrt (2 * p.2)|)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : 0 ≤ (π / 6) * Real.sqrt a * (|Real.sqrt (2 * p.1)| + |Real.sqrt (2 * p.2)|) := by
        have := Real.pi_pos; positivity
      linarith
    exact mul_le_of_le_one_right (by have := spinM2_nonneg ha Φ; positivity) hexp
  calc ∑ i : Fin 8, |spinEvalT Φ (2 * a * x ^ 2 + ↑j' + ↑(h8OffNM N μ i).1,
        2 * a * x ^ 2 + ↑(h8OffNM N μ i).2)|
      ≤ ∑ _i : Fin 8, C3 * spinM2 a Φ := Finset.sum_le_sum fun i _ => hpt _
    _ = 8 * (C3 * spinM2 a Φ) := by simp

/-- Band-level forward series representation and `AEStronglyMeasurable` for `airyFHatBand` on
`Icc (-L_n) 0`, plus the Cauchy bound at `|q| = 3/2` and the `p4DataHat` smallness condition. -/
lemma airyFHatBand_forward_setup {C1 Cstar : ℝ} (hC1 : 0 < C1) (hCstar : 0 < Cstar) :
    ∃ a₀ C32 : ℝ, 100 ≤ a₀ ∧ 0 < C32 ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {j : ℕ}, j ≤ airyJ2 C1 Cstar a →
      let Δ := (j : ℝ) / (2 * a)
      let bt := btOf kappaStar Δ
      (∀ {u : ℝ}, u ∈ Icc (-airyLn a) 0 →
        let b := √(bt ^ 2 + (airyScale a / (4 * a)) * (-u))
        let v := slitV bt b
        0 ≤ v ∧ v < 1 ∧ ‖(p4DataHat (-Complex.I * (v : ℂ))).w‖ ≤ 1 / 2 ∧
        (∀ m : ℕ,
          ‖Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat (-Complex.I * (v : ℂ))).h) *
              multCoeff (a * Δ) (p4DataHat (-Complex.I * (v : ℂ))).P m‖ ≤
            (3 / 2 : ℝ)⁻¹ ^ m * Real.exp (C32 * airyLambda a j * |u|))) ∧
      (∀ {N μ k : ℕ} {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
        AEStronglyMeasurable (airyFHatBand a Φ N μ j k) (volume.restrict (Icc (-airyLn a) 0)) ∧
        ∀ {u : ℝ}, u ∈ Icc (-airyLn a) 0 →
          let b := √(bt ^ 2 + (airyScale a / (4 * a)) * (-u))
          let v := slitV bt b
          Summable (fun m : ℕ =>
            ‖Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat (-Complex.I * (v : ℂ))).h) *
                multCoeff (a * Δ) (p4DataHat (-Complex.I * (v : ℂ))).P m *
              airyHShifted a Φ N μ j (k + m) (u : ℂ)‖) ∧
          airyFHatBand a Φ N μ j k u =
            ((q0 : ℂ)⁻¹ ^ k) * ∑' m : ℕ,
              (Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat (-Complex.I * (v : ℂ))).h) *
                multCoeff (a * Δ) (p4DataHat (-Complex.I * (v : ℂ))).P m) *
              airyHShifted a Φ N μ j (k + m) (u : ℂ)) := by
  obtain ⟨δc, hδc_pos, _, hw_near, hh_near, hm_near⟩ := p4DataHat_nearZero_continuousOn
  obtain ⟨δ32, ρ32, C32, hδ32, hρ32, hC32, hC32_bd⟩ := spinZ_L7_part2_cauchy_three_halves
  obtain ⟨Cη, hCη, hEta⟩ := airyChartEta_bound
  obtain ⟨a₁, CJ, ha₁2, hCJ, hJ2⟩ := airyJ2_div_two_a_le hC1 hCstar
  have hαC := airyAlphaConst_pos
  have hξ := xiStar_pos
  set δm : ℝ := min (min δ32 (xiStar ^ 2 / 2)) (1 / (4 * Cη)) with hδm_def
  have hδm_pos : 0 < δm := lt_min (lt_min hδ32 (by positivity)) (by positivity)
  set ρm : ℝ := min (min ρ32 airyChartRho0) (min (1 / (4 * Cη)) (δc ^ 2 / (2 * airyAlphaConst))) with hρm_def
  have hρm_pos : 0 < ρm := lt_min (lt_min hρ32 airyChartRho0_pos) (lt_min (by positivity) (by positivity))
  set a_δ : ℝ := (2 * CJ / δm) ^ 6
  set a_ρ : ℝ := (1 / ρm) ^ 2
  set a₀ : ℝ := max (max (max 100 a₁) (Real.exp 1)) (max a_δ a_ρ)
  refine ⟨a₀, C32, (le_max_left 100 a₁).trans ((le_max_left _ _).trans (le_max_left _ _)), hC32, ?_⟩
  intro a ha j hj Δ bt
  have ha100 : 100 ≤ a :=
    (le_max_left 100 a₁).trans (((le_max_left _ _).trans (le_max_left _ _)).trans ha)
  have ha₁ : a₁ ≤ a :=
    (le_max_right 100 a₁).trans (((le_max_left _ _).trans (le_max_left _ _)).trans ha)
  have ha_δ : a_δ ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have ha_ρ : a_ρ ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have ha_pos : 0 < a := by linarith
  have ha_ge1 : 1 ≤ a := by linarith
  have ha_ge2 : 2 ≤ a := by linarith
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha_ge1
  have hΔ0 : 0 ≤ Δ := by positivity
  -- `Δ ≤ δm`
  have hΔ_le : Δ ≤ δm := by
    have hΔ_bd := hJ2 ha₁ hj
    have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
      have := log_le_rpow_div ha_ge1 (by norm_num : (0 : ℝ) < 1 / 2); linarith
    have hlog13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
      norm_num at h1
      have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact h1.trans (mul_le_mul_of_nonneg_right h213 (by positivity))
    have h4 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (-(1 / 6 : ℝ)) := by
      have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)
          ≤ a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog13 (by positivity)
        _ = 2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
        _ = 2 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
    have hbase : 2 * CJ / δm ≤ a ^ (1 / 6 : ℝ) := by
      have he : ((2 * CJ / δm) ^ 6) ^ (1 / 6 : ℝ) = 2 * CJ / δm := by
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← he]
      exact Real.rpow_le_rpow (by positivity) ha_δ (by norm_num)
    rw [div_le_iff₀ hδm_pos] at hbase
    have h3 : 2 * CJ * a ^ (-(1 / 6 : ℝ)) ≤ δm := by
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith
    calc Δ ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hΔ_bd
      _ = CJ * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ CJ * (2 * a ^ (-(1 / 6 : ℝ))) := mul_le_mul_of_nonneg_left h4 hCJ.le
      _ = 2 * CJ * a ^ (-(1 / 6 : ℝ)) := by ring
      _ ≤ δm := h3
  have hΔ_32 : Δ ≤ δ32 := hΔ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hΔ_xi : Δ ≤ xiStar ^ 2 / 2 := hΔ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hΔ_η : Δ ≤ 1 / (4 * Cη) := hΔ_le.trans (min_le_right _ _)
  -- `a^{-2/3} L_n = a^{-1/2} ≤ ρm`
  have haLn_le : a ^ (-(2 / 3 : ℝ)) * airyLn a ≤ ρm := by
    have hp : a ^ (-(2 / 3 : ℝ)) * airyLn a = a ^ (-(1 / 2 : ℝ)) := by
      unfold airyLn; rw [← Real.rpow_add ha_pos]; norm_num
    rw [hp, Real.rpow_neg ha_pos.le]
    have hbase : 1 / ρm ≤ a ^ (1 / 2 : ℝ) := by
      have he : ((1 / ρm) ^ 2) ^ (1 / 2 : ℝ) = 1 / ρm := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← he]
      exact Real.rpow_le_rpow (by positivity) ha_ρ (by norm_num)
    rw [div_le_iff₀ hρm_pos] at hbase
    rw [inv_le_comm₀ (Real.rpow_pos_of_pos ha_pos _) hρm_pos]
    have h1 : ρm⁻¹ ≤ a ^ (1 / 2 : ℝ) := by
      rw [inv_eq_one_div, div_le_iff₀ hρm_pos]; linarith
    exact h1
  -- Per-point facts on `u ∈ Icc (-L_n) 0`
  have hpt_u : ∀ {u : ℝ}, u ∈ Icc (-airyLn a) 0 →
      let b := √(bt ^ 2 + (airyScale a / (4 * a)) * (-u))
      let v := slitV bt b
      0 ≤ v ∧ v < 1 ∧ ‖-Complex.I * (v : ℂ)‖ ≤ δc ∧
      ‖(p4DataHat (-Complex.I * (v : ℂ))).w‖ ≤ 1 / 2 ∧
      (∀ m : ℕ,
        ‖Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat (-Complex.I * (v : ℂ))).h) *
            multCoeff (a * Δ) (p4DataHat (-Complex.I * (v : ℂ))).P m‖ ≤
          (3 / 2 : ℝ)⁻¹ ^ m * Real.exp (C32 * airyLambda a j * |u|)) := by
    intro u hu b v
    have hsf := airyZeta_realBand_slitFace (Δ := Δ) ha_pos hu.2
    have hv0 : 0 ≤ v := hsf.2.1
    have hv1 : v < 1 := hsf.2.2.1
    have hζre : 0 ≤ (-Complex.I * (v : ℂ)).re := hsf.2.2.2.2.2.2.1
    have hζsq : (-Complex.I * (v : ℂ)) ^ 2 = chartSq bt ((bt : ℂ) - airyB a Δ (u : ℂ)) :=
      hsf.2.2.2.2.2.2.2
    have hu_norm : ‖(u : ℂ)‖ = |u| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hu_le_Ln : ‖(u : ℂ)‖ ≤ airyLn a := by
      have hLn_nn : 0 ≤ airyLn a := (Real.rpow_pos_of_pos ha_pos _).le
      rw [hu_norm, abs_le]; exact ⟨hu.1, hu.2.trans hLn_nn⟩
    have hu_ρm : a ^ (-(2 / 3 : ℝ)) * ‖(u : ℂ)‖ ≤ ρm :=
      (mul_le_mul_of_nonneg_left hu_le_Ln (by positivity)).trans haLn_le
    have hu_32 : a ^ (-(2 / 3 : ℝ)) * ‖(u : ℂ)‖ ≤ ρ32 :=
      hu_ρm.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hu_ch : a ^ (-(2 / 3 : ℝ)) * ‖(u : ℂ)‖ ≤ airyChartRho0 :=
      hu_ρm.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hu_η : a ^ (-(2 / 3 : ℝ)) * ‖(u : ℂ)‖ ≤ 1 / (4 * Cη) :=
      hu_ρm.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hu_δc : a ^ (-(2 / 3 : ℝ)) * ‖(u : ℂ)‖ ≤ δc ^ 2 / (2 * airyAlphaConst) :=
      hu_ρm.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hη_half : ‖airyChartEta a Δ (u : ℂ)‖ ≤ 1 / 2 := by
      have h1 := hEta ha_pos hΔ0 hΔ_xi hu_ch
      have h2 : Cη * (Δ + a ^ (-(2 / 3 : ℝ)) * ‖(u : ℂ)‖) ≤ Cη * (1 / (4 * Cη) + 1 / (4 * Cη)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCη.le
      have h3 : Cη * (1 / (4 * Cη) + 1 / (4 * Cη)) = 1 / 2 := by field_simp [hCη.ne']; ring
      linarith
    obtain ⟨hζ_sq, _⟩ := airyZeta_norm_sq_le_of_sq ha_pos hΔ0 hΔ_xi hu_ch hη_half hζsq
    have hζ_le_δc : ‖-Complex.I * (v : ℂ)‖ ≤ δc := by
      have hsq : ‖-Complex.I * (v : ℂ)‖ ^ 2 ≤ δc ^ 2 := by
        calc ‖-Complex.I * (v : ℂ)‖ ^ 2 ≤ 3 / 2 * airyAlpha a * ‖(u : ℂ)‖ := hζ_sq
          _ = 3 / 2 * airyAlphaConst * (a ^ (-(2 / 3 : ℝ)) * ‖(u : ℂ)‖) := by
                rw [airyAlpha_eq_const ha_pos]; ring
          _ ≤ 3 / 2 * airyAlphaConst * (δc ^ 2 / (2 * airyAlphaConst)) :=
                mul_le_mul_of_nonneg_left hu_δc (by positivity)
          _ = 3 / 4 * δc ^ 2 := by field_simp [hαC.ne']; ring
          _ ≤ δc ^ 2 := by nlinarith [sq_nonneg δc]
      exact le_of_sq_le_sq hsq hδc_pos.le
    refine ⟨hv0, hv1, hζ_le_δc, hw_near _ hζre hζ_le_δc, fun m => ?_⟩
    have hc := (hC32_bd ha_pos hΔ_32 hu_32 hζre hζsq m).1
    rwa [hu_norm] at hc
  refine ⟨fun hu => let h := hpt_u hu; ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩, ?_⟩
  intro N μ k Φ hΦ
  obtain ⟨BΦ, hBΦ_nn, hBΦ⟩ := norm_h8F_real_uniform ha_ge2 hΦ
  -- Pointwise summability and identity
  have hsum_and_eq : ∀ {u : ℝ}, u ∈ Icc (-airyLn a) 0 →
      let b := √(bt ^ 2 + (airyScale a / (4 * a)) * (-u))
      let v := slitV bt b
      Summable (fun m : ℕ =>
        ‖Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat (-Complex.I * (v : ℂ))).h) *
            multCoeff (a * Δ) (p4DataHat (-Complex.I * (v : ℂ))).P m *
          airyHShifted a Φ N μ j (k + m) (u : ℂ)‖) ∧
      airyFHatBand a Φ N μ j k u =
        ((q0 : ℂ)⁻¹ ^ k) * ∑' m : ℕ,
          (Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat (-Complex.I * (v : ℂ))).h) *
            multCoeff (a * Δ) (p4DataHat (-Complex.I * (v : ℂ))).P m) *
          airyHShifted a Φ N μ j (k + m) (u : ℂ) := by
    intro u hu b v
    obtain ⟨hv0, hv1, _, _, hc32⟩ := hpt_u hu
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hB_eq : airyB a Δ (u : ℂ) = (b : ℂ) := (airyZeta_realBand_slitFace (Δ := Δ) ha_pos hu.2).2.2.2.1
    have hspinL : spinLC Δ (b : ℂ) = ((spinL Δ b : ℝ) : ℂ) := by
      unfold spinLC spinL
      have harg : (b : ℂ) ^ 2 + (Δ : ℂ) = ((b ^ 2 + Δ : ℝ) : ℂ) := by push_cast; ring
      rw [harg, csqrt_ofReal (by positivity), abs_of_nonneg hb0]; push_cast; ring
    have hH_eq : ∀ m : ℕ, airyHShifted a Φ N μ j (k + m) (u : ℂ) =
        (airyPrefactor a : ℂ) * Complex.exp (((12 * a * spinL Δ b : ℝ) : ℂ)) *
          h8F a Φ N μ (j + k + m) (b : ℂ) := fun m => by
      unfold airyHShifted
      dsimp only
      rw [hB_eq, hspinL, show j + (k + m) = j + k + m by omega]
      push_cast; ring
    have hterm_bd : ∀ m : ℕ,
        ‖Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat (-Complex.I * (v : ℂ))).h) *
            multCoeff (a * Δ) (p4DataHat (-Complex.I * (v : ℂ))).P m *
          airyHShifted a Φ N μ j (k + m) (u : ℂ)‖ ≤
          (airyPrefactor a * Real.exp (12 * a * spinL Δ b) * BΦ * Real.exp (C32 * airyLambda a j * |u|)) *
            (3 / 2 : ℝ)⁻¹ ^ m := fun m => by
      have hnorm_H : ‖airyHShifted a Φ N μ j (k + m) (u : ℂ)‖ =
          airyPrefactor a * Real.exp (12 * a * spinL Δ b) * ‖h8F a Φ N μ (j + k + m) (b : ℂ)‖ := by
        rw [hH_eq m, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (airyPrefactor_pos ha_pos).le, Complex.norm_exp, Complex.ofReal_re]
      rw [norm_mul (Complex.exp _ * _), hnorm_H]
      have h1 := hc32 m
      have h2 := hBΦ N μ (j + k + m) b
      have h3 : 0 ≤ airyPrefactor a * Real.exp (12 * a * spinL Δ b) := by
        have := airyPrefactor_pos ha_pos; positivity
      have h4 : 0 ≤ (3 / 2 : ℝ)⁻¹ ^ m * Real.exp (C32 * airyLambda a j * |u|) := by positivity
      calc ‖Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat (-Complex.I * (v : ℂ))).h) *
              multCoeff (a * Δ) (p4DataHat (-Complex.I * (v : ℂ))).P m‖ *
            (airyPrefactor a * Real.exp (12 * a * spinL Δ b) * ‖h8F a Φ N μ (j + k + m) (b : ℂ)‖)
          ≤ ((3 / 2 : ℝ)⁻¹ ^ m * Real.exp (C32 * airyLambda a j * |u|)) *
              (airyPrefactor a * Real.exp (12 * a * spinL Δ b) * BΦ) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 h3) (by positivity) h4
        _ = (airyPrefactor a * Real.exp (12 * a * spinL Δ b) * BΦ * Real.exp (C32 * airyLambda a j * |u|)) *
              (3 / 2 : ℝ)⁻¹ ^ m := by ring
    have hsum : Summable (fun m : ℕ =>
        ‖Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat (-Complex.I * (v : ℂ))).h) *
            multCoeff (a * Δ) (p4DataHat (-Complex.I * (v : ℂ))).P m *
          airyHShifted a Φ N μ j (k + m) (u : ℂ)‖) := by
      have hgeom : Summable (fun m : ℕ => (3 / 2 : ℝ)⁻¹ ^ m) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact (hgeom.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd
    refine ⟨hsum, ?_⟩
    unfold airyFHatBand slitRow p4SlitSlice multSlice
    dsimp only
    rw [← p4DataHat_slit hv0 hv1]
    have hfactor : ∀ m : ℕ,
        Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat (-Complex.I * (v : ℂ))).h) *
            multCoeff (a * Δ) (p4DataHat (-Complex.I * (v : ℂ))).P m *
          airyHShifted a Φ N μ j (k + m) (u : ℂ) =
        ((airyPrefactor a : ℂ) * Complex.exp (((12 * a * spinL Δ b : ℝ) : ℂ)) *
          Complex.exp (-(a : ℂ) * ((Δ : ℂ) * (p4DataHat (-Complex.I * (v : ℂ))).h))) *
          (multCoeff (a * Δ) (p4DataHat (-Complex.I * (v : ℂ))).P m *
            h8F a Φ N μ (j + k + m) (b : ℂ)) := fun m => by
      rw [hH_eq m]
      have he : -((a * Δ : ℝ) : ℂ) * (p4DataHat (-Complex.I * (v : ℂ))).h =
          -(a : ℂ) * ((Δ : ℂ) * (p4DataHat (-Complex.I * (v : ℂ))).h) := by push_cast; ring
      rw [he]; ring
    simp_rw [hfactor]
    rw [tsum_mul_left]
    ring
  -- `AEStronglyMeasurable` on `Icc (-L_n) 0` as pointwise limit of continuous partial sums
  have hmeas : AEStronglyMeasurable (airyFHatBand a Φ N μ j k) (volume.restrict (Icc (-airyLn a) 0)) := by
    set bf : ℝ → ℝ := fun u => √(bt ^ 2 + (airyScale a / (4 * a)) * (-u))
    set vf : ℝ → ℝ := fun u => slitV bt (bf u)
    set ζf : ℝ → ℂ := fun u => -Complex.I * (vf u : ℂ)
    have hbf_cont : Continuous bf := by dsimp only [bf]; fun_prop
    have hvf_cont : Continuous vf := by
      dsimp only [vf]; unfold slitV
      exact Continuous.div (by fun_prop) (by fun_prop) (fun u => (Real.cosh_pos _).ne')
    have hζf_cont : Continuous ζf := by dsimp only [ζf]; fun_prop
    have hmaps : MapsTo ζf (Icc (-airyLn a) 0) {ζ : ℂ | 0 ≤ ζ.re ∧ ‖ζ‖ ≤ δc} := fun u hu =>
      ⟨by simp [ζf], (hpt_u hu).2.2.1⟩
    have hh_cont : ContinuousOn (fun u : ℝ => (p4DataHat (ζf u)).h) (Icc (-airyLn a) 0) :=
      hh_near.comp hζf_cont.continuousOn hmaps
    have hterm_cont : ∀ m : ℕ, ContinuousOn (fun u : ℝ =>
        ((q0 : ℂ)⁻¹ ^ k) *
          (Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat (ζf u)).h) *
            multCoeff (a * Δ) (p4DataHat (ζf u)).P m) *
          airyHShifted a Φ N μ j (k + m) (u : ℂ)) (Icc (-airyLn a) 0) := fun m => by
      have hm_cont : ContinuousOn (fun u : ℝ => multCoeff (a * Δ) (p4DataHat (ζf u)).P m) (Icc (-airyLn a) 0) :=
        (hm_near (a * Δ) m).comp hζf_cont.continuousOn hmaps
      have hH_cont : ContinuousOn (fun u : ℝ => airyHShifted a Φ N μ j (k + m) (u : ℂ)) (Icc (-airyLn a) 0) := by
        have hcont_shift : Continuous (fun b : ℝ => h8Shift a Φ N μ (j + (k + m)) b) := by
          have heq : (fun b : ℝ => h8Shift a Φ N μ (j + (k + m)) b) = fun b =>
              spinEvalT Φ (2 * a * b ^ 2 + (j + (k + m) : ℕ), 2 * a * b ^ 2)
              - spinEvalT Φ (2 * a * b ^ 2 + (j + (k + m) : ℕ) + N, 2 * a * b ^ 2)
              - spinEvalT Φ (2 * a * b ^ 2 + (j + (k + m) : ℕ), 2 * a * b ^ 2 + N)
              + spinEvalT Φ (2 * a * b ^ 2 + (j + (k + m) : ℕ) + N, 2 * a * b ^ 2 + N)
              - spinEvalT Φ (2 * a * b ^ 2 + (j + (k + m) : ℕ) + μ, 2 * a * b ^ 2 + μ)
              + spinEvalT Φ (2 * a * b ^ 2 + (j + (k + m) : ℕ) + μ + N, 2 * a * b ^ 2 + μ)
              + spinEvalT Φ (2 * a * b ^ 2 + (j + (k + m) : ℕ) + μ, 2 * a * b ^ 2 + μ + N)
              - spinEvalT Φ (2 * a * b ^ 2 + (j + (k + m) : ℕ) + μ + N, 2 * a * b ^ 2 + μ + N) := by
            ext b; exact h8Shift_eq a Φ N μ (j + (k + m)) b
          rw [heq]; have := continuous_spinEvalT hΦ; fun_prop
        have hcont_rhs : Continuous (fun u : ℝ =>
            (airyPrefactor a : ℂ) * Complex.exp (((12 * a * spinL Δ (bf u) : ℝ) : ℂ)) *
              ((h8Shift a Φ N μ (j + (k + m)) (bf u) : ℝ) : ℂ)) := by
          unfold spinL; fun_prop
        refine hcont_rhs.continuousOn.congr fun u hu => ?_
        have hB_eq : airyB a Δ (u : ℂ) = (bf u : ℂ) :=
          (airyZeta_realBand_slitFace (Δ := Δ) ha_pos hu.2).2.2.2.1
        have hspinL : spinLC Δ (bf u : ℂ) = ((spinL Δ (bf u) : ℝ) : ℂ) := by
          unfold spinLC spinL
          have harg : (bf u : ℂ) ^ 2 + (Δ : ℂ) = ((bf u ^ 2 + Δ : ℝ) : ℂ) := by push_cast; ring
          rw [harg, csqrt_ofReal (by positivity), abs_of_nonneg (Real.sqrt_nonneg _)]; push_cast; ring
        unfold airyHShifted; dsimp only
        rw [hB_eq, hspinL, h8F_eq_shift_real ha_pos hΦ N μ (j + (k + m)) (bf u)]
        push_cast; ring
      exact (continuousOn_const.mul
        ((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hh_cont)).mul hm_cont)).mul hH_cont
    have hpart_meas : ∀ M : ℕ, AEStronglyMeasurable (fun u : ℝ =>
        ∑ m ∈ Finset.range M,
          ((q0 : ℂ)⁻¹ ^ k) *
            (Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat (ζf u)).h) *
              multCoeff (a * Δ) (p4DataHat (ζf u)).P m) *
            airyHShifted a Φ N μ j (k + m) (u : ℂ))
        (volume.restrict (Icc (-airyLn a) 0)) := fun M =>
      Finset.aestronglyMeasurable_fun_sum _ fun m _ =>
        (hterm_cont m).aestronglyMeasurable measurableSet_Icc
    refine aestronglyMeasurable_of_tendsto_ae atTop hpart_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    obtain ⟨hsum, heq⟩ := hsum_and_eq hu
    have hsum' : Summable (fun m : ℕ =>
        ((q0 : ℂ)⁻¹ ^ k) *
          (Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat (ζf u)).h) *
            multCoeff (a * Δ) (p4DataHat (ζf u)).P m) *
          airyHShifted a Φ N μ j (k + m) (u : ℂ)) := by
      have h1 := (Summable.of_norm hsum).mul_left ((q0 : ℂ)⁻¹ ^ k)
      refine h1.congr fun m => by ring
    have hhas := hsum'.hasSum.tendsto_sum_nat
    have hval : ∑' m : ℕ, ((q0 : ℂ)⁻¹ ^ k) *
          (Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat (ζf u)).h) *
            multCoeff (a * Δ) (p4DataHat (ζf u)).P m) *
          airyHShifted a Φ N μ j (k + m) (u : ℂ) = airyFHatBand a Φ N μ j k u := by
      rw [heq, ← tsum_mul_left]
      exact tsum_congr fun m => by ring
    rwa [hval] at hhas
  exact ⟨hmeas, fun hu => hsum_and_eq hu⟩

/-- Pointwise integrand bound for `airyHShifted_band_integral_le_F29`: compares the rescaled
band integrand against `spinZ_eqF29`'s integrand on `Ioo bt bmax`. -/
private lemma band_integrand_le_F29 {a Δ bt bmax cW : ℝ} {j ℓ N μ : ℕ} {Φ : ℝ × ℝ → ℝ}
    (ha_pos : 0 < a) (hbt_lo : xiStar / 2 ≤ bt) (hbmax_hi : bmax ≤ 2 * xiStar)
    (hΔ_def : Δ = (j : ℝ) / (2 * a)) (hbt_def : bt = btOf kappaStar Δ)
    (hcW_def : cW = min 1 ((xiStar / 2) ^ 2) / (1 + 2 * xiStar))
    (hΦ : SpinTestClass a Φ) {b : ℝ} (hb : b ∈ Ioo bt bmax) :
    let g : ℝ → ℝ := fun b => (4 * a / airyScale a) * (bt ^ 2 - b ^ 2)
    |-(8 * a / airyScale a) * b| • ‖airyHShifted a Φ N μ j ℓ (g b : ℂ)‖ ≤
      (2 * airyCV / cW) *
        (‖h8F a Φ N μ (j + ℓ) (b : ℂ)‖ * slitW0 b *
          Real.exp (4 * π * a * (Real.sqrt (b ^ 2 + Δ + (ℓ : ℝ) / (2 * a)) + b))) := by
  intro g
  have hξ := xiStar_pos
  have hCV := airyCV_pos
  have hsc_pos : 0 < airyScale a := airyScale_pos ha_pos
  have hbt_pos : 0 < bt := lt_of_lt_of_le (by positivity) hbt_lo
  have hcW_pos : 0 < cW := by rw [hcW_def]; positivity
  have hb_pos : 0 < b := hbt_pos.trans hb.1
  have hgb_neg : g b ≤ 0 := by
    have hsq : bt ^ 2 < b ^ 2 := by
      have := mul_lt_mul hb.1 hb.1.le hbt_pos hb_pos.le
      linarith
    dsimp only [g]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hbg : √(bt ^ 2 + (airyScale a / (4 * a)) * (-g b)) = b := by
    dsimp only [g]
    have he : bt ^ 2 + (airyScale a / (4 * a)) * -((4 * a / airyScale a) * (bt ^ 2 - b ^ 2)) = b ^ 2 := by
      field_simp [ha_pos.ne', hsc_pos.ne']; ring
    rw [he, Real.sqrt_sq hb_pos.le]
  have habs_g : |-(8 * a / airyScale a) * b| = (8 * a / airyScale a) * b := by
    rw [show -(8 * a / airyScale a) * b = -((8 * a / airyScale a) * b) by ring, abs_neg,
      abs_of_pos (mul_pos (div_pos (by positivity) hsc_pos) hb_pos)]
  have hpref_mul : airyPrefactor a * (8 * a / airyScale a) = airyCV / xiStar := by
    unfold airyPrefactor
    have h := airyScale_div_four_a ha_pos
    have h8 : 8 * a / airyScale a = betaTip * (12 * a) ^ (2 / 3 : ℝ) / xiStar := by
      have hne : airyScale a ≠ 0 := hsc_pos.ne'
      have ha4 : 4 * a ≠ 0 := by positivity
      have hbne : betaTip * (12 * a) ^ (2 / 3 : ℝ) ≠ 0 := by
        have := betaTip_pos; positivity
      have h2 : 2 / (airyScale a / (4 * a)) = 2 / (2 * xiStar / (betaTip * (12 * a) ^ (2 / 3 : ℝ))) :=
        congrArg (fun t => 2 / t) h
      have hl : 2 / (airyScale a / (4 * a)) = 8 * a / airyScale a := by field_simp [hne, ha4]; ring
      have hr : 2 / (2 * xiStar / (betaTip * (12 * a) ^ (2 / 3 : ℝ))) =
          betaTip * (12 * a) ^ (2 / 3 : ℝ) / xiStar := by field_simp [hξ.ne', hbne]
      linarith
    rw [h8]
    have h12ne : (12 * a) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hξ.ne', betaTip_pos.ne', h12ne]
  rw [smul_eq_mul, habs_g, norm_airyHShifted_realBand ha_pos hΦ N μ j ℓ hgb_neg]
  rw [← hΔ_def, ← hbt_def, hbg]
  have hnorm_shift : |h8Shift a Φ N μ (j + ℓ) b| = ‖h8F a Φ N μ (j + ℓ) (b : ℂ)‖ := by
    rw [h8F_eq_shift_real ha_pos hΦ N μ (j + ℓ) b, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_shift]
  have hslitW : cW ≤ slitW0 b := by
    unfold slitW0
    rw [abs_of_pos hb_pos, hcW_def]
    have hnum : min 1 ((xiStar / 2) ^ 2) ≤ min 1 (b ^ 2) := by
      refine le_min (min_le_left _ _) ?_
      have hle : xiStar / 2 ≤ b := hbt_lo.trans hb.1.le
      have h1 : (xiStar / 2) ^ 2 ≤ b ^ 2 := by
        rw [sq, sq]; exact mul_le_mul hle hle (by positivity) hb_pos.le
      exact (min_le_right _ _).trans h1
    have hden : 1 + b ≤ 1 + 2 * xiStar := by linarith [hb.2, hbmax_hi]
    exact div_le_div₀ (by positivity) hnum (by linarith) hden
  have hexp_le : Real.exp (12 * a * spinL Δ b) ≤
      Real.exp (4 * π * a * (Real.sqrt (b ^ 2 + Δ + (ℓ : ℝ) / (2 * a)) + b)) := by
    apply Real.exp_le_exp.mpr
    unfold spinL
    rw [abs_of_pos hb_pos]
    have hs : Real.sqrt (b ^ 2 + Δ) ≤ Real.sqrt (b ^ 2 + Δ + (ℓ : ℝ) / (2 * a)) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have h4πa : 0 ≤ 4 * π * a := by have := Real.pi_pos; positivity
    have he : 12 * a * (π / 3 * (Real.sqrt (b ^ 2 + Δ) + b)) =
        4 * π * a * (Real.sqrt (b ^ 2 + Δ) + b) := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith) h4πa
  have hcoeff_le : (airyCV / xiStar) * b ≤ (2 * airyCV / cW) * slitW0 b := by
    have h1 : (airyCV / xiStar) * b ≤ 2 * airyCV := by
      have hb2 : b ≤ 2 * xiStar := hb.2.le.trans hbmax_hi
      calc (airyCV / xiStar) * b ≤ (airyCV / xiStar) * (2 * xiStar) :=
            mul_le_mul_of_nonneg_left hb2 (by positivity)
        _ = 2 * airyCV := by field_simp [hξ.ne']
    have h2 : 2 * airyCV = (2 * airyCV / cW) * cW := by field_simp [hcW_pos.ne']
    calc (airyCV / xiStar) * b ≤ 2 * airyCV := h1
      _ = (2 * airyCV / cW) * cW := h2
      _ ≤ (2 * airyCV / cW) * slitW0 b := mul_le_mul_of_nonneg_left hslitW (by positivity)
  have hslit_nn : 0 ≤ slitW0 b := by unfold slitW0; positivity
  calc (8 * a / airyScale a) * b *
        (airyPrefactor a * Real.exp (12 * a * spinL Δ b) * ‖h8F a Φ N μ (j + ℓ) (b : ℂ)‖)
      = ((airyPrefactor a * (8 * a / airyScale a)) * b) *
          (‖h8F a Φ N μ (j + ℓ) (b : ℂ)‖ * Real.exp (12 * a * spinL Δ b)) := by ring
    _ = ((airyCV / xiStar) * b) *
          (‖h8F a Φ N μ (j + ℓ) (b : ℂ)‖ * Real.exp (12 * a * spinL Δ b)) := by rw [hpref_mul]
    _ ≤ ((2 * airyCV / cW) * slitW0 b) *
          (‖h8F a Φ N μ (j + ℓ) (b : ℂ)‖ *
            Real.exp (4 * π * a * (Real.sqrt (b ^ 2 + Δ + (ℓ : ℝ) / (2 * a)) + b))) :=
        mul_le_mul hcoeff_le
          (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))
          (by positivity) (by positivity)
    _ = (2 * airyCV / cW) *
          (‖h8F a Φ N μ (j + ℓ) (b : ℂ)‖ * slitW0 b *
            Real.exp (4 * π * a * (Real.sqrt (b ^ 2 + Δ + (ℓ : ℝ) / (2 * a)) + b))) := by ring

/-- **Band `L¹` bound for shifted rows via `spinZ_eqF29` (`spinnotes:L7`(3), lines 1079–1082):**
for `C₁, C_* > 0`, there exist `a₀ ≥ 100` and `C_F > 0` such that for all `a ≥ a₀`, `j ≤ J_2(a)`,
`(N + μ : ℝ) ≤ a`, `ℓ : ℕ`, and `Φ ∈ SpinTestClass a`:
`∫_{-L_n}^0 ‖\widetilde H_{j, ℓ}(u)‖ du ≤ C_F * a * (1 + √(ℓ / a)) * M[Φ]`. -/
lemma airyHShifted_band_integral_le_F29 {C1 Cstar : ℝ} (hC1 : 0 < C1) (hCstar : 0 < Cstar) :
    ∃ a₀ CF : ℝ, 100 ≤ a₀ ∧ 0 < CF ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {j ℓ N μ : ℕ},
        j ≤ airyJ2 C1 Cstar a → (N + μ : ℝ) ≤ a →
        ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
          ∫ u in Icc (-airyLn a) 0, ‖airyHShifted a Φ N μ j ℓ (u : ℂ)‖ ≤
            CF * a * (1 + Real.sqrt ((ℓ : ℝ) / a)) *
              ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C29, hC29, hF29⟩ := spinZ_eqF29
  obtain ⟨a₀, ha₀100, hdens⟩ := band_density_le_two_nuTildeG hC1 hCstar
  have hξ := xiStar_pos
  have hCV := airyCV_pos
  -- Lower bound on `slitW0 b` for `b ∈ [ξ_* / 2, 2 ξ_*]`
  set cW : ℝ := min 1 ((xiStar / 2) ^ 2) / (1 + 2 * xiStar) with hcW_def
  have hcW_pos : 0 < cW := by positivity
  set CF : ℝ := (2 * airyCV / cW) * C29 with hCF_def
  refine ⟨a₀, CF, ha₀100, by positivity, ?_⟩
  intro a ha j ℓ N μ hj hNμ Φ hΦ
  have ha100 : 100 ≤ a := ha₀100.trans ha
  have ha_pos : 0 < a := by linarith
  have hsc_pos : 0 < airyScale a := airyScale_pos ha_pos
  set Δ := (j : ℝ) / (2 * a) with hΔ_def
  set bt := btOf kappaStar Δ with hbt_def
  have hLn_pos : 0 < airyLn a := Real.rpow_pos_of_pos ha_pos _
  -- Check `Δ ≤ 1` and `ξ_* / 2 ≤ bt` from `hdens` at `x = 0`
  have hx0_mem : (0 : ℝ) ∈ Icc (-airyLn a - 1) 0 := ⟨by linarith, le_rfl⟩
  have hbt_lo : xiStar / 2 ≤ bt := by
    have h := (hdens ha hj hx0_mem).1
    rw [neg_zero, mul_zero, add_zero, Real.sqrt_sq (by unfold btOf; positivity)] at h
    exact h
  have hbt_pos : 0 < bt := lt_of_lt_of_le (by positivity) hbt_lo
  have hΔ_le1 : Δ ≤ 1 := by
    have hsum := (hdens ha hj hx0_mem).2.2.1
    have hbt_b : √(bt ^ 2 + (airyScale a / (4 * a)) * (-0)) = bt := by
      simp [Real.sqrt_sq hbt_pos.le]
    rw [hbt_b, mul_zero, sub_zero] at hsum
    have hκ : kappaStar ≤ 1 := by
      unfold kappaStar
      have hξ12 : xiStar < 1 / 2 := by
        have hsinh : Real.sinh (π * xiStar) = 1 := sinh_pi_mul_xiStar
        have hlt : 1 < Real.sinh (π / 2) := by
          rw [Real.sinh_eq]
          have hπ2 : (3 / 2 : ℝ) < π / 2 := by linarith [Real.pi_gt_three]
          have h2 : (3 : ℝ) < Real.exp (π / 2) := by
            have h1 : 1 + π / 2 + (π / 2) ^ 2 / 2 ≤ Real.exp (π / 2) := by
              have := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ π / 2) 3
              simp [Finset.sum_range_succ, Nat.factorial] at this
              linarith
            nlinarith
          have hinv : Real.exp (-(π / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          linarith
        have : π * xiStar < π / 2 := Real.sinh_lt_sinh.mp (by rw [hsinh]; exact hlt)
        nlinarith [Real.pi_pos]
      nlinarith
    have hr_le : (j : ℝ) ≤ kappaStar * a := by nlinarith [sq_nonneg bt]
    dsimp only [Δ]
    rw [div_le_one (by positivity)]
    nlinarith
  set bmax : ℝ := √(bt ^ 2 + (airyScale a / (4 * a)) * airyLn a) with hbmax_def
  have hbmax_gt : bt < bmax := by
    rw [hbmax_def]
    have hpos_add : 0 < (airyScale a / (4 * a)) * airyLn a :=
      mul_pos (div_pos hsc_pos (by positivity)) hLn_pos
    calc bt = √(bt ^ 2) := (Real.sqrt_sq hbt_pos.le).symm
      _ < √(bt ^ 2 + (airyScale a / (4 * a)) * airyLn a) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hbmax_hi : bmax ≤ 2 * xiStar := by
    have hmem : -airyLn a ∈ Icc (-airyLn a - 1) 0 := ⟨by linarith, by linarith⟩
    have h := (hdens ha hj hmem).2.1
    simpa [hbmax_def, neg_neg] using h
  -- Change of variables `g(b) = (4 a / s_a) * (bt² - b²)` mapping `Ioo bt bmax` onto `Ioo (-L_n) 0`
  set g : ℝ → ℝ := fun b => (4 * a / airyScale a) * (bt ^ 2 - b ^ 2) with hg_def
  have himg : g '' Ioo bt bmax = Ioo (-airyLn a) 0 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨b, ⟨hb1, hb2⟩, rfl⟩
      have hb_pos : 0 < b := hbt_pos.trans hb1
      have hsq1 : bt ^ 2 < b ^ 2 := by nlinarith
      have hsq2 : b ^ 2 < bt ^ 2 + (airyScale a / (4 * a)) * airyLn a := by
        have : b ^ 2 < bmax ^ 2 := by nlinarith
        rwa [hbmax_def, Real.sq_sqrt (by positivity)] at this
      constructor
      · have h1 : -((airyScale a / (4 * a)) * airyLn a) < bt ^ 2 - b ^ 2 := by linarith
        have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 4 * a / airyScale a)
        have h3 : (4 * a / airyScale a) * -((airyScale a / (4 * a)) * airyLn a) = -airyLn a := by
          field_simp [ha_pos.ne', hsc_pos.ne']
        linarith
      · dsimp only [g]
        exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    · rintro ⟨hu1, hu2⟩
      set b := √(bt ^ 2 + (airyScale a / (4 * a)) * (-u))
      refine ⟨b, ⟨?_, ?_⟩, ?_⟩
      · calc bt = √(bt ^ 2) := (Real.sqrt_sq hbt_pos.le).symm
          _ < b := Real.sqrt_lt_sqrt (sq_nonneg _) (by
              have : 0 < (airyScale a / (4 * a)) * (-u) :=
                mul_pos (div_pos hsc_pos (by positivity)) (by linarith)
              linarith)
      · have harg_nn : 0 ≤ bt ^ 2 + (airyScale a / (4 * a)) * (-u) := by
          have : 0 ≤ (airyScale a / (4 * a)) * (-u) :=
            mul_nonneg (div_nonneg hsc_pos.le (by positivity)) (by linarith)
          linarith [sq_nonneg bt]
        exact Real.sqrt_lt_sqrt harg_nn (by
          have : (airyScale a / (4 * a)) * (-u) < (airyScale a / (4 * a)) * airyLn a :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hsc_pos (by positivity))
          linarith)
      · have harg_nn : 0 ≤ bt ^ 2 + (airyScale a / (4 * a)) * (-u) := by
          have : 0 ≤ (airyScale a / (4 * a)) * (-u) :=
            mul_nonneg (div_nonneg hsc_pos.le (by positivity)) (by linarith)
          linarith [sq_nonneg bt]
        dsimp only [g, b]
        rw [Real.sq_sqrt harg_nn]
        field_simp [ha_pos.ne', hsc_pos.ne']
        ring
  have hinj : InjOn g (Ioo bt bmax) := fun b1 hb1 b2 hb2 heq => by
    have h1 : 0 < b1 := hbt_pos.trans hb1.1
    have h2 : 0 < b2 := hbt_pos.trans hb2.1
    dsimp only [g] at heq
    have hsq : bt ^ 2 - b1 ^ 2 = bt ^ 2 - b2 ^ 2 :=
      mul_left_cancel₀ (div_pos (by positivity) hsc_pos).ne' heq
    nlinarith
  have hderiv : ∀ b ∈ Ioo bt bmax,
      HasDerivWithinAt g (-(8 * a / airyScale a) * b) (Ioo bt bmax) b := fun b _ => by
    have h := (((hasDerivAt_const b (bt ^ 2)).sub (hasDerivAt_pow 2 b)).const_mul
      (4 * a / airyScale a)).hasDerivWithinAt (s := Ioo bt bmax)
    convert h using 1
    ring
  rw [← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Icc, ← himg,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  -- Apply `spinZ_eqF29`
  obtain ⟨hInt29, hBd29⟩ := hF29 ha100 hNμ hΔ_le1 hbt_pos.le hΦ
  -- Compare integrand on `Ioo bt bmax` with `spinZ_eqF29` integrand on `Ioi bt`
  have hpt_le : ∀ b ∈ Ioo bt bmax,
      |-(8 * a / airyScale a) * b| • ‖airyHShifted a Φ N μ j ℓ (g b : ℂ)‖ ≤
        (2 * airyCV / cW) *
          (‖h8F a Φ N μ (j + ℓ) (b : ℂ)‖ * slitW0 b *
            Real.exp (4 * π * a * (Real.sqrt (b ^ 2 + Δ + (ℓ : ℝ) / (2 * a)) + b))) :=
    fun _ hb => band_integrand_le_F29 ha_pos hbt_lo hbmax_hi hΔ_def hbt_def hcW_def hΦ hb
  have hInt_lhs : IntegrableOn (fun b : ℝ =>
      |-(8 * a / airyScale a) * b| • ‖airyHShifted a Φ N μ j ℓ (g b : ℂ)‖) (Ioo bt bmax) := by
    have hcont : ContinuousOn (fun b : ℝ =>
        |-(8 * a / airyScale a) * b| • ‖airyHShifted a Φ N μ j ℓ (g b : ℂ)‖) (Icc bt bmax) := by
      have hg_cont : Continuous g := by dsimp only [g]; fun_prop
      have hmaps : MapsTo g (Icc bt bmax) (Iic 0) := fun b hb => by
        have hsq : bt ^ 2 ≤ b ^ 2 := by
          have := mul_le_mul hb.1 hb.1 hbt_pos.le (hbt_pos.le.trans hb.1)
          linarith
        dsimp only [g]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have hH := (continuousOn_norm_airyHShifted_realBand ha_pos hΦ N μ j ℓ).comp hg_cont.continuousOn hmaps
      exact (by fun_prop : ContinuousOn (fun b : ℝ => |-(8 * a / airyScale a) * b|) (Icc bt bmax)).smul hH
    exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hInt_rhs : IntegrableOn (fun b : ℝ => (2 * airyCV / cW) *
      (‖h8F a Φ N μ (j + ℓ) (b : ℂ)‖ * slitW0 b *
        Real.exp (4 * π * a * (Real.sqrt (b ^ 2 + Δ + (ℓ : ℝ) / (2 * a)) + b)))) (Ioi bt) :=
    hInt29.const_mul _
  calc ∫ b in Ioo bt bmax, |-(8 * a / airyScale a) * b| • ‖airyHShifted a Φ N μ j ℓ (g b : ℂ)‖
      ≤ ∫ b in Ioo bt bmax, (2 * airyCV / cW) *
          (‖h8F a Φ N μ (j + ℓ) (b : ℂ)‖ * slitW0 b *
            Real.exp (4 * π * a * (Real.sqrt (b ^ 2 + Δ + (ℓ : ℝ) / (2 * a)) + b))) :=
        MeasureTheory.setIntegral_mono_on hInt_lhs (hInt_rhs.mono_set Ioo_subset_Ioi_self)
          measurableSet_Ioo hpt_le
    _ ≤ ∫ b in Ioi bt, (2 * airyCV / cW) *
          (‖h8F a Φ N μ (j + ℓ) (b : ℂ)‖ * slitW0 b *
            Real.exp (4 * π * a * (Real.sqrt (b ^ 2 + Δ + (ℓ : ℝ) / (2 * a)) + b))) :=
        MeasureTheory.setIntegral_mono_set hInt_rhs
          (Eventually.of_forall fun b => by
            have : 0 ≤ slitW0 b := by unfold slitW0; positivity
            positivity)
          (Eventually.of_forall fun _ h => Ioo_subset_Ioi_self h)
    _ = (2 * airyCV / cW) * ∫ b in Ioi bt,
          ‖h8F a Φ N μ (j + ℓ) (b : ℂ)‖ * slitW0 b *
            Real.exp (4 * π * a * (Real.sqrt (b ^ 2 + Δ + (ℓ : ℝ) / (2 * a)) + b)) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (2 * airyCV / cW) *
          (C29 * a * (1 + Real.sqrt ((ℓ : ℝ) / a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) :=
        mul_le_mul_of_nonneg_left hBd29 (by positivity)
    _ = CF * a * (1 + Real.sqrt ((ℓ : ℝ) / a)) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
        rw [hCF_def]; ring

/-- Elementary weighted geometric series bound for the tail `m > M_1`:
`∑' n : ℕ, (3/2)⁻¹ ^ n * (n + 1 : ℝ) ≤ 24` (via `(n + 1) ≤ 4 * (5/4)^n`). -/
private lemma tsum_two_thirds_mul_succ_le :
    Summable (fun n : ℕ => (3 / 2 : ℝ)⁻¹ ^ n * ((n : ℝ) + 1)) ∧
    ∑' n : ℕ, (3 / 2 : ℝ)⁻¹ ^ n * ((n : ℝ) + 1) ≤ 24 := by
  have hbd : ∀ n : ℕ, (3 / 2 : ℝ)⁻¹ ^ n * ((n : ℝ) + 1) ≤ 4 * (5 / 6 : ℝ) ^ n := fun n => by
    have hbern : 1 + (n : ℝ) * (1 / 4 : ℝ) ≤ (1 + (1 / 4 : ℝ)) ^ n :=
      one_add_mul_le_pow (by norm_num) n
    have hn1 : ((n : ℝ) + 1) ≤ 4 * (5 / 4 : ℝ) ^ n := by
      have : (1 + (1 / 4 : ℝ)) = 5 / 4 := by norm_num
      rw [this] at hbern; linarith
    calc (3 / 2 : ℝ)⁻¹ ^ n * ((n : ℝ) + 1)
        ≤ (3 / 2 : ℝ)⁻¹ ^ n * (4 * (5 / 4 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hn1 (by positivity)
      _ = 4 * ((3 / 2 : ℝ)⁻¹ * (5 / 4 : ℝ)) ^ n := by rw [mul_pow]; ring
      _ = 4 * (5 / 6 : ℝ) ^ n := by norm_num
  have hgeom : Summable (fun n : ℕ => 4 * (5 / 6 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
  have hsum : Summable (fun n : ℕ => (3 / 2 : ℝ)⁻¹ ^ n * ((n : ℝ) + 1)) :=
    hgeom.of_nonneg_of_le (fun _ => by positivity) hbd
  refine ⟨hsum, (hsum.tsum_le_tsum hbd hgeom).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-! ### Section 5: Poisson freezing, column summation, and `eq:airy-band-mass` (Lemma L.7(3)) -/

lemma poissonCoeff_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (m : ℕ) : 0 ≤ poissonCoeff lam m := by
  unfold poissonCoeff; positivity

lemma poissonCoeff_hasSum (lam : ℝ) : HasSum (poissonCoeff lam) 1 := by
  have h1 : HasSum (fun m : ℕ => lam ^ m / (m.factorial : ℝ)) (Real.exp lam) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp lam
  have h2 := h1.mul_left (Real.exp (-lam))
  have hprod : Real.exp (-lam) * Real.exp lam = 1 := by rw [← Real.exp_add]; simp
  rw [hprod] at h2
  refine h2.congr_fun fun m => ?_
  unfold poissonCoeff; ring

lemma poissonCoeff_sum_le_one {lam : ℝ} (hlam : 0 ≤ lam) (s : Finset ℕ) :
    ∑ m ∈ s, poissonCoeff lam m ≤ 1 := by
  have hhas := poissonCoeff_hasSum lam
  calc ∑ m ∈ s, poissonCoeff lam m ≤ ∑' m : ℕ, poissonCoeff lam m :=
        hhas.summable.sum_le_tsum s (fun m _ => poissonCoeff_nonneg hlam m)
    _ = 1 := hhas.tsum_eq

/-- Elementary Poisson freezing inequality (`spinnotes:L7`(3), line 1085):
for `0 ≤ s ≤ S` and every `ν : ℕ`, `p_ν(s) ≤ exp(S - s) * p_ν(S)`. -/
lemma poissonCoeff_freeze {s S : ℝ} (hs : 0 ≤ s) (hS : s ≤ S) (ν : ℕ) :
    poissonCoeff s ν ≤ Real.exp (S - s) * poissonCoeff S ν := by
  unfold poissonCoeff
  have hpow : s ^ ν ≤ S ^ ν := pow_le_pow_left₀ hs hS ν
  have hexp : Real.exp (S - s) * Real.exp (-S) = Real.exp (-s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfac : (0 : ℝ) ≤ (ν.factorial : ℝ) := by positivity
  calc Real.exp (-s) * s ^ ν / (ν.factorial : ℝ)
      ≤ Real.exp (-s) * S ^ ν / (ν.factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le) hfac
    _ = Real.exp (S - s) * (Real.exp (-S) * S ^ ν / (ν.factorial : ℝ)) := by
        rw [← hexp]; ring

/-- Double-sum column bound for the error convolution (`spinnotes:L7`(3), lines 1096–1099):
for `S ≥ 0` and any cutoff `M : ℕ`,
`∑ m ∈ range (M + 1), ∑ ab ∈ antidiagonal m, 6⁻¹ ^ ab.2 * p_{ab.1}(S) ≤ 6 / 5`. -/
lemma poisson_antidiag_sum_le {S : ℝ} (hS : 0 ≤ S) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), ∑ ab ∈ antidiagonal m,
        (6 : ℝ)⁻¹ ^ ab.2 * poissonCoeff S ab.1 ≤ 6 / 5 := by
  have hsub :
      ∑ m ∈ Finset.range (M + 1), ∑ ab ∈ antidiagonal m,
          (6 : ℝ)⁻¹ ^ ab.2 * poissonCoeff S ab.1 ≤
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          (6 : ℝ)⁻¹ ^ p.2 * poissonCoeff S p.1 := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ =>
        mul_nonneg (by positivity) (poissonCoeff_nonneg hS p.1))
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨m, hm, hp_anti⟩
      rw [Finset.mem_range] at hm
      rw [HasAntidiagonal.mem_antidiagonal] at hp_anti
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    · intro m1 _ m2 _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp1 hp2
      omega
  have hprod :
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          (6 : ℝ)⁻¹ ^ p.2 * poissonCoeff S p.1 =
      (∑ k ∈ Finset.range (M + 1), poissonCoeff S k) *
        (∑ l ∈ Finset.range (M + 1), (6 : ℝ)⁻¹ ^ l) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hgeom : ∑ l ∈ Finset.range (M + 1), (6 : ℝ)⁻¹ ^ l ≤ 6 / 5 := by
    have hhas : HasSum (fun l : ℕ => (6 : ℝ)⁻¹ ^ l) (1 - (6 : ℝ)⁻¹)⁻¹ :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    calc ∑ l ∈ Finset.range (M + 1), (6 : ℝ)⁻¹ ^ l
        ≤ ∑' l : ℕ, (6 : ℝ)⁻¹ ^ l := hhas.summable.sum_le_tsum _ (fun _ _ => by positivity)
      _ = (1 - (6 : ℝ)⁻¹)⁻¹ := hhas.tsum_eq
      _ = 6 / 5 := by norm_num
  have hpoiss := poissonCoeff_sum_le_one hS (Finset.range (M + 1))
  have hp_nn : 0 ≤ ∑ k ∈ Finset.range (M + 1), poissonCoeff S k :=
    Finset.sum_nonneg fun k _ => poissonCoeff_nonneg hS k
  have hg_nn : 0 ≤ ∑ l ∈ Finset.range (M + 1), (6 : ℝ)⁻¹ ^ l :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ m ∈ Finset.range (M + 1), ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 * poissonCoeff S ab.1
      ≤ (∑ k ∈ Finset.range (M + 1), poissonCoeff S k) *
          (∑ l ∈ Finset.range (M + 1), (6 : ℝ)⁻¹ ^ l) := hsub.trans_eq hprod
    _ ≤ 1 * (6 / 5) := mul_le_mul hpoiss hgeom hg_nn (by norm_num)
    _ = 6 / 5 := one_mul _

/-- Clean numerical helper for Step 3 of `spinZ_L7_band_mass`:
absorbs the polynomial and `exp(C₃₂ C_L a^{1/6} (log a)^{1/3})` tail prefactors into `(3/2)⁻¹ ^ M₁`. -/
private lemma tail_coeff_le_one {a Cstar C32 CL CF CJ CM : ℝ} {J1K k M1 : ℕ}
    (ha100 : 100 ≤ a) (hae : Real.exp 1 ≤ a) (hCstar : 0 < Cstar) (hC32 : 0 < C32)
    (hCL : 0 < CL) (hCF : 0 < CF) (hCJ : 0 < CJ) (hCM : 0 < CM)
    (hk : (k : ℝ) ≤ Cstar * Real.log a + 1) (hM1_ge : airyLn a * Real.log a ≤ (M1 : ℝ))
    (hJ1K_le : ((J1K + 1 : ℕ) : ℝ) ≤ (2 * CJ + 1) * a)
    (h3KM : 3 + (airyKn Cstar a : ℝ) + (M1 : ℝ) ≤ (CM + 4) * a)
    (ha_tail1 : Real.exp ((8 * (C32 * CL)) ^ (3 / 2 : ℝ)) ≤ a)
    (ha_tail2 : (8 * ((π / xiStar) * Cstar + 4) +
      8 * (24 * CF * (2 * CJ + 1) * (CM + 4) * Real.exp (π / xiStar) + 1)) ^ 6 ≤ a) :
    ((J1K + 1 : ℕ) : ℝ) * (q0⁻¹ ^ k * Real.exp (C32 * (CL * (Real.log a) ^ (1 / 3 : ℝ)) * airyLn a) *
      (3 / 2 : ℝ)⁻¹ ^ M1 * CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * 24) ≤ 1 := by
  have ha_pos : 0 < a := by linarith
  have hlog1 : 1 ≤ Real.log a := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) hae
  have hlog0 : 0 ≤ Real.log a := by linarith
  have hξ := xiStar_pos
  have hπ := Real.pi_pos
  set A1 : ℝ := C32 * CL
  set A2 : ℝ := (π / xiStar) * Cstar + 4
  set Cpoly : ℝ := 24 * CF * (2 * CJ + 1) * (CM + 4) * Real.exp (π / xiStar) + 1
  have hCpoly_pos : 0 < Cpoly := by positivity
  have hlog32 : (1 / 4 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h4 : Real.exp (1 / 4 : ℝ) ^ 4 < (3 / 2 : ℝ) ^ 4 := by
      have he : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [he]; linarith [Real.exp_one_lt_d9]
    exact (lt_of_pow_lt_pow_left₀ 4 (by norm_num : (0 : ℝ) ≤ 3 / 2) h4).le
  have h23_M1 : (3 / 2 : ℝ)⁻¹ ^ M1 ≤ Real.exp (-(1 / 4 : ℝ) * a ^ (1 / 6 : ℝ) * Real.log a) := by
    have h1 : (3 / 2 : ℝ)⁻¹ ^ M1 = Real.exp (-(Real.log (3 / 2 : ℝ) * (M1 : ℝ))) := by
      rw [inv_pow, Real.exp_neg, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    rw [h1]
    apply Real.exp_le_exp.mpr
    have hmul : (1 / 4 : ℝ) * (a ^ (1 / 6 : ℝ) * Real.log a) ≤ Real.log (3 / 2 : ℝ) * (M1 : ℝ) :=
      mul_le_mul hlog32 hM1_ge (by positivity) (by linarith)
    linarith
  have hq0_k : q0⁻¹ ^ k ≤ Real.exp (π / xiStar) * Real.exp ((π / xiStar) * Cstar * Real.log a) := by
    have hq : q0⁻¹ ^ k = Real.exp ((π / xiStar) * (k : ℝ)) := by
      unfold q0; rw [← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]; congr 1; ring
    rw [hq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ π / xiStar)
    linarith
  have ha3_exp : a ^ 3 = Real.exp (3 * Real.log a) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log ha_pos]; norm_cast
  have hCpoly_exp : Cpoly ≤ Real.exp Cpoly := by linarith [Real.add_one_le_exp Cpoly]
  have hpre :
      ((J1K + 1 : ℕ) : ℝ) * (CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * 24 * Real.exp (π / xiStar)) ≤
        Cpoly * Real.exp (3 * Real.log a) := by
    rw [← ha3_exp]
    have h1 : ((J1K + 1 : ℕ) : ℝ) * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) ≤
        (2 * CJ + 1) * (CM + 4) * a ^ 2 := by
      have := mul_le_mul hJ1K_le h3KM (by positivity) (by positivity)
      linarith
    have hconst : 24 * CF * (2 * CJ + 1) * (CM + 4) * Real.exp (π / xiStar) ≤ Cpoly := by
      dsimp only [Cpoly]; linarith
    calc ((J1K + 1 : ℕ) : ℝ) * (CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * 24 * Real.exp (π / xiStar))
        = (24 * CF * Real.exp (π / xiStar) * a) *
            (((J1K + 1 : ℕ) : ℝ) * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ))) := by ring
      _ ≤ (24 * CF * Real.exp (π / xiStar) * a) * ((2 * CJ + 1) * (CM + 4) * a ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (24 * CF * (2 * CJ + 1) * (CM + 4) * Real.exp (π / xiStar)) * a ^ 3 := by ring
      _ ≤ Cpoly * a ^ 3 := mul_le_mul_of_nonneg_right hconst (by positivity)
  have hexp_nonpos :
      Cpoly + (3 * Real.log a + (π / xiStar) * Cstar * Real.log a) +
        C32 * (CL * (Real.log a) ^ (1 / 3 : ℝ)) * airyLn a +
        -(1 / 4 : ℝ) * a ^ (1 / 6 : ℝ) * Real.log a ≤ 0 := by
    have ht1 : A1 * a ^ (1 / 6 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) ≤
        (1 / 8 : ℝ) * a ^ (1 / 6 : ℝ) * Real.log a := by
      have hlog_ge : (8 * A1) ^ (3 / 2 : ℝ) ≤ Real.log a := by
        rw [← Real.log_exp ((8 * A1) ^ (3 / 2 : ℝ))]
        exact Real.log_le_log (Real.exp_pos _) ha_tail1
      have h23 : 8 * A1 ≤ (Real.log a) ^ (2 / 3 : ℝ) := by
        have he : ((8 * A1) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = 8 * A1 := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
        rw [← he]; exact Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num)
      have hprod : (Real.log a) ^ (2 / 3 : ℝ) * (Real.log a) ^ (1 / 3 : ℝ) = Real.log a := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have hmul := mul_le_mul_of_nonneg_right h23 (by positivity : 0 ≤ (Real.log a) ^ (1 / 3 : ℝ))
      rw [hprod] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ a ^ (1 / 6 : ℝ))
      linarith
    have ht2 : Cpoly + A2 * Real.log a ≤ (1 / 8 : ℝ) * a ^ (1 / 6 : ℝ) * Real.log a := by
      have h16 : 8 * A2 + 8 * Cpoly ≤ a ^ (1 / 6 : ℝ) := by
        have he : ((8 * A2 + 8 * Cpoly) ^ 6) ^ (1 / 6 : ℝ) = 8 * A2 + 8 * Cpoly := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
        rw [← he]; exact Real.rpow_le_rpow (by positivity) ha_tail2 (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right h16 hlog0
      have hClog : Cpoly ≤ Cpoly * Real.log a := le_mul_of_one_le_right hCpoly_pos.le hlog1
      linarith
    unfold airyLn; dsimp only [A1, A2] at ht1 ht2
    linarith
  calc ((J1K + 1 : ℕ) : ℝ) *
        (q0⁻¹ ^ k * Real.exp (C32 * (CL * (Real.log a) ^ (1 / 3 : ℝ)) * airyLn a) *
          (3 / 2 : ℝ)⁻¹ ^ M1 * CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * 24)
      = (((J1K + 1 : ℕ) : ℝ) * (CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * 24)) *
          q0⁻¹ ^ k * Real.exp (C32 * (CL * (Real.log a) ^ (1 / 3 : ℝ)) * airyLn a) *
          (3 / 2 : ℝ)⁻¹ ^ M1 := by ring
    _ ≤ (((J1K + 1 : ℕ) : ℝ) * (CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * 24)) *
          (Real.exp (π / xiStar) * Real.exp ((π / xiStar) * Cstar * Real.log a)) *
          Real.exp (C32 * (CL * (Real.log a) ^ (1 / 3 : ℝ)) * airyLn a) *
          Real.exp (-(1 / 4 : ℝ) * a ^ (1 / 6 : ℝ) * Real.log a) := by
        refine mul_le_mul ?_ h23_M1 (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hq0_k (by positivity)
    _ = (((J1K + 1 : ℕ) : ℝ) * (CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * 24 * Real.exp (π / xiStar))) *
          Real.exp ((π / xiStar) * Cstar * Real.log a) *
          Real.exp (C32 * (CL * (Real.log a) ^ (1 / 3 : ℝ)) * airyLn a) *
          Real.exp (-(1 / 4 : ℝ) * a ^ (1 / 6 : ℝ) * Real.log a) := by ring
    _ ≤ (Real.exp Cpoly * Real.exp (3 * Real.log a)) *
          Real.exp ((π / xiStar) * Cstar * Real.log a) *
          Real.exp (C32 * (CL * (Real.log a) ^ (1 / 3 : ℝ)) * airyLn a) *
          Real.exp (-(1 / 4 : ℝ) * a ^ (1 / 6 : ℝ) * Real.log a) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le
        exact hpre.trans (mul_le_mul_of_nonneg_right hCpoly_exp (Real.exp_pos _).le)
    _ = Real.exp (Cpoly + (3 * Real.log a + (π / xiStar) * Cstar * Real.log a) +
          C32 * (CL * (Real.log a) ^ (1 / 3 : ℝ)) * airyLn a +
          -(1 / 4 : ℝ) * a ^ (1 / 6 : ℝ) * Real.log a) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp_nonpos
    _ = 1 := Real.exp_zero

/-- Clean helper for the Poisson freezing gap `λ_r |u - d_{k+m}| - λ_j |u| ≤ 1`. -/
private lemma band_freezing_gap {a CL CM Ceps : ℝ} {j k m : ℕ} {u : ℝ}
    (ha100 : 100 ≤ a) (hae : Real.exp 1 ≤ a) (hCL : 0 < CL) (hCM : 0 < CM)
    (hCeps : Ceps = cg * airyAlphaConst / 2)
    (hlam_r : airyLambda a (j + k + m) ≤ CL * (Real.log a) ^ (1 / 3 : ℝ))
    (hkm_bd : ((k + m : ℕ) : ℝ) ≤ CM * a ^ (1 / 6 : ℝ) * Real.log a)
    (hu : u ∈ Icc (-airyLn a) 0)
    (ha_frz : ((CL * CM / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ))) * (20 : ℝ) ^ (4 / 3 : ℝ) +
      Ceps * CM * 20) ^ 10 ≤ a) :
    let r := j + k + m
    let y := u - airyShift a (k + m)
    0 ≤ airyLambda a j * |u| ∧
    airyLambda a j * |u| ≤ airyLambda a r * |y| ∧
    airyLambda a r * |y| - airyLambda a j * |u| ≤ 1 := by
  intro r y
  have ha_pos : 0 < a := by linarith
  have ha_ge1 : 1 ≤ a := by linarith
  have hlog1 : 1 ≤ Real.log a := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) hae
  have hlog0 : 0 ≤ Real.log a := by linarith
  have hlog_20 : Real.log a ≤ 20 * a ^ (1 / 20 : ℝ) := by
    have := log_le_rpow_div ha_ge1 (by norm_num : (0 : ℝ) < 1 / 20); linarith
  have hcS : 0 < cStar * (12 : ℝ) ^ (1 / 3 : ℝ) := by have := cStar_pos; positivity
  have hCeps_pos : 0 < Ceps := by rw [hCeps]; have := cg_pos; have := airyAlphaConst_pos; positivity
  have hd_nn : 0 ≤ airyShift a (k + m) := airyShift_nonneg ha_pos _
  have hu_abs : |u| = -u := abs_of_nonpos hu.2
  have hy_nonpos : y ≤ 0 := by dsimp only [y]; linarith [hu.2]
  have hy_abs : |y| = -u + airyShift a (k + m) := by
    rw [abs_of_nonpos hy_nonpos]; dsimp only [y]; ring
  have hlam_mono : airyLambda a j ≤ airyLambda a r := by
    unfold airyLambda
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ r)) (airyEps_pos ha_pos).le
  have h0 : 0 ≤ airyLambda a j * |u| := mul_nonneg (airyLambda_nonneg ha_pos j) (abs_nonneg u)
  have hle : airyLambda a j * |u| ≤ airyLambda a r * |y| := by
    rw [hu_abs, hy_abs]
    exact mul_le_mul hlam_mono (by linarith) (by linarith [hu.2]) (airyLambda_nonneg ha_pos r)
  refine ⟨h0, hle, ?_⟩
  have hdiff_eq : airyLambda a r * |y| - airyLambda a j * |u| =
      airyLambda a r * airyShift a (k + m) + ((k + m : ℕ) : ℝ) * airyEps a * |u| := by
    rw [hu_abs, hy_abs]
    have hsub : airyLambda a r - airyLambda a j = ((k + m : ℕ) : ℝ) * airyEps a := by
      unfold airyLambda; dsimp only [r]; push_cast; ring
    linear_combination (-u) * hsub
  rw [hdiff_eq]
  have hlog43 : (Real.log a) ^ (4 / 3 : ℝ) ≤ (20 : ℝ) ^ (4 / 3 : ℝ) * a ^ (1 / 15 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 hlog_20 (by norm_num : (0 : ℝ) ≤ 4 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
    norm_num at h1; exact h1
  have hsc_eq : airyScale a = (cStar * (12 : ℝ) ^ (1 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) := by
    unfold airyScale; rw [Real.mul_rpow (by norm_num) ha_pos.le]; ring
  have ht1 : airyLambda a r * airyShift a (k + m) ≤
      (CL * CM / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ))) * (20 : ℝ) ^ (4 / 3 : ℝ) * a ^ (-(1 / 10 : ℝ)) := by
    unfold airyShift
    rw [hsc_eq]
    have h1 : airyLambda a r * (((k + m : ℕ) : ℝ) / ((cStar * (12 : ℝ) ^ (1 / 3 : ℝ)) * a ^ (1 / 3 : ℝ))) ≤
        (CL * (Real.log a) ^ (1 / 3 : ℝ)) *
          ((CM * a ^ (1 / 6 : ℝ) * Real.log a) / ((cStar * (12 : ℝ) ^ (1 / 3 : ℝ)) * a ^ (1 / 3 : ℝ))) :=
      mul_le_mul hlam_r (div_le_div_of_nonneg_right hkm_bd (by positivity))
        (by positivity) (by positivity)
    have hp1 : a ^ (1 / 6 : ℝ) / a ^ (1 / 3 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
      rw [← Real.rpow_sub ha_pos]; norm_num
    have hp2 : (Real.log a) ^ (1 / 3 : ℝ) * Real.log a = (Real.log a) ^ (4 / 3 : ℝ) := by
      calc (Real.log a) ^ (1 / 3 : ℝ) * Real.log a
          = (Real.log a) ^ (1 / 3 : ℝ) * (Real.log a) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (Real.log a) ^ ((1 / 3 : ℝ) + 1) := (Real.rpow_add (by linarith) (1 / 3 : ℝ) 1).symm
        _ = (Real.log a) ^ (4 / 3 : ℝ) := by norm_num
    have hp3 : a ^ (-(1 / 6 : ℝ)) * a ^ (1 / 15 : ℝ) = a ^ (-(1 / 10 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    refine h1.trans ?_
    have he : (CL * (Real.log a) ^ (1 / 3 : ℝ)) *
          ((CM * a ^ (1 / 6 : ℝ) * Real.log a) / ((cStar * (12 : ℝ) ^ (1 / 3 : ℝ)) * a ^ (1 / 3 : ℝ))) =
        (CL * CM / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ))) *
          (a ^ (-(1 / 6 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ)) := by
      rw [← hp1, ← hp2]; field_simp [hcS.ne', (Real.rpow_pos_of_pos ha_pos _).ne']
    rw [he]
    calc (CL * CM / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ))) *
          (a ^ (-(1 / 6 : ℝ)) * (Real.log a) ^ (4 / 3 : ℝ))
        ≤ (CL * CM / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ))) *
            (a ^ (-(1 / 6 : ℝ)) * ((20 : ℝ) ^ (4 / 3 : ℝ) * a ^ (1 / 15 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog43 (by positivity)) (by positivity)
      _ = (CL * CM / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ))) * (20 : ℝ) ^ (4 / 3 : ℝ) *
            (a ^ (-(1 / 6 : ℝ)) * a ^ (1 / 15 : ℝ)) := by ring
      _ = (CL * CM / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ))) * (20 : ℝ) ^ (4 / 3 : ℝ) *
            a ^ (-(1 / 10 : ℝ)) := by rw [hp3]
  have ht2 : ((k + m : ℕ) : ℝ) * airyEps a * |u| ≤ Ceps * CM * 20 * a ^ (-(1 / 10 : ℝ)) := by
    have hu_le : |u| ≤ airyLn a := by rw [hu_abs]; linarith [hu.1]
    have heps : airyEps a = Ceps * a ^ (-(2 / 3 : ℝ)) := by
      rw [airyEps_eq ha_pos, airyAlpha_eq_const ha_pos, hCeps]; ring
    rw [heps]
    have hp1 : a ^ (1 / 6 : ℝ) * a ^ (-(2 / 3 : ℝ)) * airyLn a = a ^ (-(1 / 3 : ℝ)) := by
      unfold airyLn; rw [← Real.rpow_add ha_pos, ← Real.rpow_add ha_pos]; norm_num
    have hp2 : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 20 : ℝ) = a ^ (-(17 / 60 : ℝ)) := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have hdec : a ^ (-(17 / 60 : ℝ)) ≤ a ^ (-(1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le ha_ge1 (by norm_num)
    calc ((k + m : ℕ) : ℝ) * (Ceps * a ^ (-(2 / 3 : ℝ))) * |u|
        ≤ (CM * a ^ (1 / 6 : ℝ) * Real.log a) * (Ceps * a ^ (-(2 / 3 : ℝ))) * airyLn a :=
          mul_le_mul (mul_le_mul_of_nonneg_right hkm_bd (by positivity)) hu_le (abs_nonneg _) (by positivity)
      _ = Ceps * CM * (a ^ (1 / 6 : ℝ) * a ^ (-(2 / 3 : ℝ)) * airyLn a) * Real.log a := by ring
      _ = Ceps * CM * a ^ (-(1 / 3 : ℝ)) * Real.log a := by rw [hp1]
      _ ≤ Ceps * CM * a ^ (-(1 / 3 : ℝ)) * (20 * a ^ (1 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_20 (by positivity)
      _ = Ceps * CM * 20 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 20 : ℝ)) := by ring
      _ = Ceps * CM * 20 * a ^ (-(17 / 60 : ℝ)) := by rw [hp2]
      _ ≤ Ceps * CM * 20 * a ^ (-(1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hdec (by positivity)
  set B_frz : ℝ := (CL * CM / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ))) * (20 : ℝ) ^ (4 / 3 : ℝ) + Ceps * CM * 20
  have hBfrz_le1 : B_frz * a ^ (-(1 / 10 : ℝ)) ≤ 1 := by
    have h1 : B_frz ≤ a ^ (1 / 10 : ℝ) := by
      have he : (B_frz ^ 10) ^ (1 / 10 : ℝ) = B_frz := by
        rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← he]; exact Real.rpow_le_rpow (by positivity) ha_frz (by norm_num)
    rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos ha_pos _)]
    exact h1
  dsimp only [B_frz] at hBfrz_le1
  linarith

private lemma one_add_sqrt_div_le {a : ℝ} (ha : 1 ≤ a) {k Kn M1 n : ℕ} (hk : k ≤ Kn) :
    1 + Real.sqrt (((k + (M1 + 1 + n) : ℕ) : ℝ) / a) ≤
      (3 + (Kn : ℝ) + (M1 : ℝ)) * ((n : ℝ) + 1) := by
  set t : ℝ := ((k + (M1 + 1 + n) : ℕ) : ℝ)
  have ht_nn : 0 ≤ t := Nat.cast_nonneg _
  have hdiv_le : t / a ≤ t := div_le_self ht_nn ha
  have hsq : Real.sqrt (t / a) ≤ t + 1 := by
    have h1 : Real.sqrt (t / a) ≤ Real.sqrt ((t + 1) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at h1
  have hk_cast : (k : ℝ) ≤ (Kn : ℝ) := by exact_mod_cast hk
  have ht_eq : t = (k : ℝ) + (M1 : ℝ) + 1 + (n : ℝ) := by dsimp only [t]; push_cast; ring
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hKn_nn : (0 : ℝ) ≤ (Kn : ℝ) := Nat.cast_nonneg Kn
  have hM1_nn : (0 : ℝ) ≤ (M1 : ℝ) := Nat.cast_nonneg M1
  nlinarith

/-- Step 2 helper for `spinZ_L7_band_mass`: reindexes `(j, m) ↦ (j + k + m, m)` and collapses
each Poisson + error convolution column `m ≤ M₁` to `≤ 11 / 5` times the raw band mass. -/
private lemma band_main_sum_le {a MΦ : ℝ} (ha_pos : 0 < a) {N μ k J1K M1 J2 : ℕ}
    (hJ2_ge : J1K + k + M1 ≤ J2) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (hRaw_int : ∀ r ≤ J2,
      IntegrableOn (fun x : ℝ => ‖airyHShifted a Φ N μ r 0 (x : ℂ)‖) (Icc (-airyLn a - 1) 0))
    (hRaw_sum : ∑ r ∈ Finset.range (J2 + 1),
      ∫ x in Icc (-airyLn a - 1) 0, ‖airyHShifted a Φ N μ r 0 (x : ℂ)‖ ≤ 32 * MΦ) :
    ∑ j ∈ Finset.range (J1K + 1),
      ∑ m ∈ Finset.range (M1 + 1),
        ENNReal.ofReal (2 * Real.exp 1) *
          ∫⁻ y in Icc (-airyLn a - 1) 0,
            ENNReal.ofReal ((poissonCoeff (airyLambda a (j + k + m) * |y|) m +
              ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 * poissonCoeff (airyLambda a (j + k + m) * |y|) ab.1) *
              ‖airyHShifted a Φ N μ (j + k + m) 0 (y : ℂ)‖) ≤
      ENNReal.ofReal (2 * Real.exp 1 * (11 / 5 : ℝ) * 32 * MΦ) := by
  set G : ℕ → ℕ → ℝ≥0∞ := fun r m =>
    ∫⁻ y in Icc (-airyLn a - 1) 0,
      ENNReal.ofReal ((poissonCoeff (airyLambda a r * |y|) m +
        ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
          poissonCoeff (airyLambda a r * |y|) ab.1) *
        ‖airyHShifted a Φ N μ r 0 (y : ℂ)‖)
  have hreindex :
      ∑ j ∈ Finset.range (J1K + 1), ∑ m ∈ Finset.range (M1 + 1), G (j + k + m) m ≤
      ∑ r ∈ Finset.range (J2 + 1), ∑ m ∈ Finset.range (M1 + 1), G r m := by
    rw [← Finset.sum_product', ← Finset.sum_product']
    set φ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + k + p.2, p.2)
    have hinj : Set.InjOn φ ↑(Finset.range (J1K + 1) ×ˢ Finset.range (M1 + 1)) := by
      rintro ⟨j1, m1⟩ _ ⟨j2, m2⟩ _ h
      simp only [φ, Prod.mk.injEq] at h
      ext <;> omega
    have hsub : (Finset.range (J1K + 1) ×ˢ Finset.range (M1 + 1)).image φ ⊆
        Finset.range (J2 + 1) ×ˢ Finset.range (M1 + 1) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨⟨j, m⟩, hjm, rfl⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hjm ⊢
      dsimp only [φ]
      omega
    calc ∑ p ∈ Finset.range (J1K + 1) ×ˢ Finset.range (M1 + 1), G (φ p).1 (φ p).2
        = ∑ q ∈ (Finset.range (J1K + 1) ×ˢ Finset.range (M1 + 1)).image φ, G q.1 q.2 :=
          (Finset.sum_image (f := fun q : ℕ × ℕ => G q.1 q.2) fun x hx y hy h => hinj hx hy h).symm
      _ ≤ ∑ q ∈ Finset.range (J2 + 1) ×ˢ Finset.range (M1 + 1), G q.1 q.2 :=
          Finset.sum_le_sum_of_subset hsub
  have hcol : ∀ r ∈ Finset.range (J2 + 1),
      ∑ m ∈ Finset.range (M1 + 1), G r m ≤
        ENNReal.ofReal (11 / 5 : ℝ) *
          ENNReal.ofReal (∫ y in Icc (-airyLn a - 1) 0, ‖airyHShifted a Φ N μ r 0 (y : ℂ)‖) := by
    intro r hr
    have hr_le : r ≤ J2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have haemeas_G : ∀ m ∈ Finset.range (M1 + 1), AEMeasurable (fun y : ℝ =>
        ENNReal.ofReal ((poissonCoeff (airyLambda a r * |y|) m +
          ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
            poissonCoeff (airyLambda a r * |y|) ab.1) *
          ‖airyHShifted a Φ N μ r 0 (y : ℂ)‖)) (volume.restrict (Icc (-airyLn a - 1) 0)) := fun m _ => by
      have hH_cont : ContinuousOn (fun y : ℝ => ‖airyHShifted a Φ N μ r 0 (y : ℂ)‖)
          (Icc (-airyLn a - 1) 0) :=
        (continuousOn_norm_airyHShifted_realBand ha_pos hΦ N μ r 0).mono
          (fun (_ : ℝ) (hy : _ ∈ Icc (-airyLn a - 1) 0) => hy.2)
      have hp_cont : ∀ ν : ℕ, Continuous (fun y : ℝ => poissonCoeff (airyLambda a r * |y|) ν) :=
        fun ν => by unfold poissonCoeff; fun_prop
      have hsum_cont : Continuous (fun y : ℝ =>
          ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 * poissonCoeff (airyLambda a r * |y|) ab.1) := by
        unfold poissonCoeff; fun_prop
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        ((((hp_cont m).continuousOn.add hsum_cont.continuousOn).mul hH_cont).aemeasurable measurableSet_Icc)
    rw [← lintegral_finsetSum' _ haemeas_G,
      ofReal_integral_eq_lintegral_ofReal (hRaw_int r hr_le) (Eventually.of_forall fun _ => norm_nonneg _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun y _ => ?_
    have hS0 : 0 ≤ airyLambda a r * |y| := mul_nonneg (airyLambda_nonneg ha_pos r) (abs_nonneg y)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => by
        have := poissonCoeff_nonneg hS0 m
        have : 0 ≤ ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 * poissonCoeff (airyLambda a r * |y|) ab.1 :=
          Finset.sum_nonneg fun ab _ => mul_nonneg (by positivity) (poissonCoeff_nonneg hS0 ab.1)
        positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfactor :
        ∑ m ∈ Finset.range (M1 + 1),
          (poissonCoeff (airyLambda a r * |y|) m +
            ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 * poissonCoeff (airyLambda a r * |y|) ab.1) *
          ‖airyHShifted a Φ N μ r 0 (y : ℂ)‖ =
        ((∑ m ∈ Finset.range (M1 + 1), poissonCoeff (airyLambda a r * |y|) m) +
          ∑ m ∈ Finset.range (M1 + 1),
            ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 * poissonCoeff (airyLambda a r * |y|) ab.1) *
          ‖airyHShifted a Φ N μ r 0 (y : ℂ)‖ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
    rw [hfactor]
    have h1 := poissonCoeff_sum_le_one hS0 (Finset.range (M1 + 1))
    have h2 := poisson_antidiag_sum_le hS0 M1
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  calc ∑ j ∈ Finset.range (J1K + 1), ∑ m ∈ Finset.range (M1 + 1), ENNReal.ofReal (2 * Real.exp 1) * G (j + k + m) m
      = ENNReal.ofReal (2 * Real.exp 1) *
          ∑ j ∈ Finset.range (J1K + 1), ∑ m ∈ Finset.range (M1 + 1), G (j + k + m) m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp 1) *
          ∑ r ∈ Finset.range (J2 + 1), ∑ m ∈ Finset.range (M1 + 1), G r m :=
        mul_le_mul' le_rfl hreindex
    _ ≤ ENNReal.ofReal (2 * Real.exp 1) *
          ∑ r ∈ Finset.range (J2 + 1),
            ENNReal.ofReal (11 / 5 : ℝ) *
              ENNReal.ofReal (∫ y in Icc (-airyLn a - 1) 0, ‖airyHShifted a Φ N μ r 0 (y : ℂ)‖) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum hcol)
    _ = ENNReal.ofReal (2 * Real.exp 1) * ENNReal.ofReal (11 / 5 : ℝ) *
          ENNReal.ofReal (∑ r ∈ Finset.range (J2 + 1),
            ∫ y in Icc (-airyLn a - 1) 0, ‖airyHShifted a Φ N μ r 0 (y : ℂ)‖) := by
        rw [← Finset.mul_sum, ← mul_assoc, ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
          MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _)]
    _ ≤ ENNReal.ofReal (2 * Real.exp 1) * ENNReal.ofReal (11 / 5 : ℝ) *
          ENNReal.ofReal (32 * MΦ) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hRaw_sum)
    _ = ENNReal.ofReal (2 * Real.exp 1 * (11 / 5 : ℝ) * 32 * MΦ) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Step 3 helper for `spinZ_L7_band_mass`: linear-in-`a` bounds on `J₁ + K_n + 1` and `3 + K_n + M₁`. -/
private lemma band_J1K_M1_linear_bounds {a Cstar CJ CM : ℝ} {J1K M1 J2 : ℕ}
    (ha100 : 100 ≤ a) (hCJ : 0 < CJ) (hCM : 0 < CM) (hJ1K_J2 : J1K ≤ J2)
    (hJ2_bd : (J2 : ℝ) / (2 * a) ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ))
    (hM1Kn_le : ((M1 + airyKn Cstar a : ℕ) : ℝ) ≤ CM * a ^ (1 / 6 : ℝ) * Real.log a) :
    ((J1K + 1 : ℕ) : ℝ) ≤ (2 * CJ + 1) * a ∧
    3 + (airyKn Cstar a : ℝ) + (M1 : ℝ) ≤ (CM + 4) * a := by
  have ha_pos : 0 < a := by linarith
  have ha_ge1 : 1 ≤ a := by linarith
  have hlog0 : 0 ≤ Real.log a := Real.log_nonneg ha_ge1
  constructor
  · have h1 : (J1K : ℝ) ≤ (J2 : ℝ) := by exact_mod_cast hJ1K_J2
    have h3 : (J2 : ℝ) / (2 * a) ≤ CJ := by
      have hlog_le : Real.log a ≤ a := by linarith [Real.log_le_sub_one_of_pos ha_pos]
      have h13 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ 1 := by
        have hl : (Real.log a) ^ (1 / 3 : ℝ) ≤ a ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hlog0 hlog_le (by norm_num)
        calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)
            ≤ a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hl (by positivity)
          _ = 1 := by rw [← Real.rpow_add ha_pos]; norm_num
      calc (J2 : ℝ) / (2 * a) ≤ CJ * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by linarith
        _ ≤ CJ * 1 := mul_le_mul_of_nonneg_left h13 hCJ.le
        _ = CJ := mul_one _
    rw [div_le_iff₀ (by positivity)] at h3
    push_cast; linarith
  · have hprod : a ^ (1 / 6 : ℝ) * Real.log a ≤ a := by
      have hlog_le' : Real.log a ≤ a ^ (5 / 6 : ℝ) := by
        have h1 := log_le_rpow_div ha_ge1 (by norm_num : (0 : ℝ) < 1 / 2)
        have h2a : (2 : ℝ) ≤ a ^ (1 / 3 : ℝ) := by
          have h8 : (8 : ℝ) ≤ a := by linarith
          have he : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
          rw [← he]; exact Real.rpow_le_rpow (by norm_num) h8 (by norm_num)
        have hp : a ^ (1 / 3 : ℝ) * a ^ (1 / 2 : ℝ) = a ^ (5 / 6 : ℝ) := by
          rw [← Real.rpow_add ha_pos]; norm_num
        calc Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by linarith
          _ ≤ a ^ (1 / 3 : ℝ) * a ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h2a (by positivity)
          _ = a ^ (5 / 6 : ℝ) := hp
      calc a ^ (1 / 6 : ℝ) * Real.log a ≤ a ^ (1 / 6 : ℝ) * a ^ (5 / 6 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_le' (by positivity)
        _ = a := by rw [← Real.rpow_add ha_pos]; norm_num
    have h1 : ((M1 + airyKn Cstar a : ℕ) : ℝ) ≤ CM * a :=
      calc ((M1 + airyKn Cstar a : ℕ) : ℝ) ≤ CM * a ^ (1 / 6 : ℝ) * Real.log a := hM1Kn_le
        _ = CM * (a ^ (1 / 6 : ℝ) * Real.log a) := by ring
        _ ≤ CM * a := mul_le_mul_of_nonneg_left hprod hCM.le
    push_cast at h1; linarith

/-- **Lemma L.7(3), band bound `eq:airy-band-mass` (`spinnotes:L7`(3)):**
unconditionally (no `SpinZEnclosures`, no `K1PosHyp`, no `L.5`(2) hypothesis), for any fixed
`C₁, C_* > 0`, there exist `a₀ ≥ 100` and `C > 0` such that for all `a ≥ a₀`, all `N, μ : ℕ` with
`N + μ ≤ a`, all `0 ≤ k ≤ K_n(a)`, and every `Φ ∈ SpinTestClass a`:
- for each `j ≤ J_1 + K_n`, `u ↦ ‖airyFHatBand a Φ N μ j k u‖` is integrable on `[-L_n, 0]`;
- `∑_{j = 0}^{J_1 + K_n} B_{j, k} ≤ C * M[Φ]`, where
  `B_{j, k} = airyBandMass a Φ N μ j k = ∫_{-L_n}^0 ‖\widehat{\mathcal F}^{(k)}_{n, j}(u)‖ du`
  and `M[Φ] = ∫ |spinEvalT Φ p| dμ^+_a(p)` is kept explicit. -/
theorem spinZ_L7_band_mass {C1 Cstar : ℝ} (hC1 : 0 < C1) (hCstar : 0 < Cstar) :
    ∃ a₀ C : ℝ, 100 ≤ a₀ ∧ 0 < C ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ k : ℕ}, (N + μ : ℝ) ≤ a → k ≤ airyKn Cstar a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
        (∀ j ≤ 2 * airyJMax C1 a + airyKn Cstar a,
          IntegrableOn (fun u : ℝ => ‖airyFHatBand a Φ N μ j k u‖) (Icc (-airyLn a) 0)) ∧
        ∑ j ∈ Finset.range (2 * airyJMax C1 a + airyKn Cstar a + 1),
          airyBandMass a Φ N μ j k ≤
            C * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨a_rat, _, _, ha_rat100, _, _, hRat⟩ := spinZ_L7_chart_ratio_band hC1 hCstar
  obtain ⟨a_raw, ha_raw100, hRaw⟩ := spinZ_L7_raw_band_mass hC1 hCstar
  obtain ⟨a_p2, _, C13_p2, ha_p2, _, hC13_p2, hPart2⟩ := spinZ_L7_part2 hC1 hCstar
  obtain ⟨a_fwd, C32, ha_fwd100, hC32, hFwd⟩ := airyFHatBand_forward_setup hC1 hCstar
  obtain ⟨a_f29, CF, ha_f29, hCF, hF29_band⟩ := airyHShifted_band_integral_le_F29 hC1 hCstar
  obtain ⟨a_j2, CJ, ha_j2, hCJ, hJ2⟩ := airyJ2_div_two_a_le hC1 hCstar
  have hcg := cg_pos
  have hαC := airyAlphaConst_pos
  have hξ := xiStar_pos
  have hπ := Real.pi_pos
  have hcS : 0 < cStar * (12 : ℝ) ^ (1 / 3 : ℝ) := by have := cStar_pos; positivity
  -- Derived positive constants for asymptotic thresholds
  set CL : ℝ := cg * airyAlphaConst * CJ with hCL_def
  have hCL_pos : 0 < CL := by positivity
  set CM : ℝ := Cstar + 3 with hCM_def
  have hCM_pos : 0 < CM := by positivity
  set Ceps : ℝ := cg * airyAlphaConst / 2 with hCeps_def
  have hCeps_pos : 0 < Ceps := by positivity
  -- Threshold for `C13_p2 * a^{-1/13} ≤ 1 / 3` (so `M_R * exp(M_R) ≤ 1`)
  set a_rem : ℝ := (3 * C13_p2) ^ 13
  -- Threshold for Poisson freezing gap `S - s ≤ 1`:
  -- `S - s ≤ (CL * CM / (cStar * 12^{1/3})) * 20^{4/3} * a^{-1/10} + Ceps * CM * 20 * a^{-1/10}`
  set B_frz : ℝ := (CL * CM / (cStar * (12 : ℝ) ^ (1 / 3 : ℝ))) * (20 : ℝ) ^ (4 / 3 : ℝ) +
      Ceps * CM * 20 with hBfrz_def
  have hBfrz_pos : 0 < B_frz := by positivity
  set a_frz : ℝ := B_frz ^ 10
  -- Threshold for the tail `m > M_1`:
  -- Total exponent before `-(1/4) * a^{1/6} * log a`:
  -- `A1 * a^{1/6} * (log a)^{1/3} + A2 * log a + A3`
  set A1 : ℝ := C32 * CL with hA1_def
  set A2 : ℝ := (π / xiStar) * Cstar + 4 with hA2_def
  set Cpoly : ℝ := 24 * CF * (2 * CJ + 1) * (CM + 4) * Real.exp (π / xiStar) + 1 with hCpoly_def
  have hCpoly_pos : 0 < Cpoly := by positivity
  set a_tail1 : ℝ := Real.exp ((8 * A1) ^ (3 / 2 : ℝ))
  set a_tail2 : ℝ := (8 * A2 + 8 * Cpoly) ^ 6
  -- Also ensure `Δ_{J_2} ≤ 2 ξ_*²` for `airyHShifted_chart_ratio_eq`
  set a_xi : ℝ := (CJ / xiStar ^ 2) ^ 6
  set a₀ : ℝ := max (max (max a_rat a_raw) (max a_p2 a_fwd))
      (max (max (max a_f29 a_j2) (max a_rem a_frz)) (max (max a_tail1 a_tail2) (max a_xi (Real.exp 1))))
  have ha₀100 : 100 ≤ a₀ :=
    ha_rat100.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  set C_main : ℝ := 2 * Real.exp 1 * (11 / 5 : ℝ) * 32 + 1 with hCmain_def
  refine ⟨a₀, C_main, ha₀100, by positivity, ?_⟩
  intro a ha N μ k hNμ hk Φ hΦ
  -- Unpack all lower bounds on `a`
  have ha_rat : a_rat ≤ a :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ha
  have ha_raw : a_raw ≤ a :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ha
  have ha_p2' : a_p2 ≤ a :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ha
  have ha_fwd : a_fwd ≤ a :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ha
  have ha_f29' : a_f29 ≤ a :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans ha
  have ha_j2' : a_j2 ≤ a :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans ha
  have ha_rem : a_rem ≤ a :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans ha
  have ha_frz : a_frz ≤ a :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans ha
  have ha_tail1 : a_tail1 ≤ a :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans ha
  have ha_tail2 : a_tail2 ≤ a :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans ha
  have ha_xi : a_xi ≤ a :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans ha
  have hae : Real.exp 1 ≤ a :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans ha
  have ha100 : 100 ≤ a := ha₀100.trans ha
  have ha_pos : 0 < a := by linarith
  have ha_ge1 : 1 ≤ a := by linarith
  have hlog1 : 1 ≤ Real.log a := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) hae
  have hlog0 : 0 ≤ Real.log a := by linarith
  have hLn1 : 1 ≤ airyLn a := Real.one_le_rpow ha_ge1 (by norm_num)
  have hlog_20 : Real.log a ≤ 20 * a ^ (1 / 20 : ℝ) := by
    have := log_le_rpow_div ha_ge1 (by norm_num : (0 : ℝ) < 1 / 20); linarith
  set J1K : ℕ := 2 * airyJMax C1 a + airyKn Cstar a with hJ1K_def
  set M1 : ℕ := airyM1 a with hM1_def
  set J2 : ℕ := airyJ2 C1 Cstar a with hJ2_def
  set MΦ : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hMΦ_def
  have hMΦ_nn : 0 ≤ MΦ := MeasureTheory.integral_nonneg fun _ => abs_nonneg _
  -- Common bounds: `λ_r ≤ CL * (log a)^{1/3}` for `r ≤ J_2`, and `Δ_r ≤ 2 ξ_*²`
  have hlam_le : ∀ r : ℕ, r ≤ J2 → airyLambda a r ≤ CL * (Real.log a) ^ (1 / 3 : ℝ) := fun r hr => by
    have hΔ := hJ2 ha_j2' hr
    have hlam : airyLambda a r = cg * airyAlphaConst * a ^ (1 / 3 : ℝ) * ((r : ℝ) / (2 * a)) := by
      unfold airyLambda
      rw [airyEps_eq ha_pos, airyAlpha_eq_const ha_pos]
      have hpow : a ^ (-(2 / 3 : ℝ)) * a = a ^ (1 / 3 : ℝ) := by
        calc a ^ (-(2 / 3 : ℝ)) * a = a ^ (-(2 / 3 : ℝ)) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = a ^ (-(2 / 3 : ℝ) + 1) := (Real.rpow_add ha_pos (-(2 / 3 : ℝ)) 1).symm
          _ = a ^ (1 / 3 : ℝ) := by norm_num
      field_simp [ha_pos.ne']
      rw [mul_assoc, hpow]
    have hpow0 : a ^ (1 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add ha_pos]; norm_num
    rw [hlam, hCL_def]
    calc cg * airyAlphaConst * a ^ (1 / 3 : ℝ) * ((r : ℝ) / (2 * a))
        ≤ cg * airyAlphaConst * a ^ (1 / 3 : ℝ) *
            (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hΔ (by positivity)
      _ = cg * airyAlphaConst * CJ * (a ^ (1 / 3 : ℝ) * a ^ (-(1 / 3 : ℝ))) * (Real.log a) ^ (1 / 3 : ℝ) := by ring
      _ = cg * airyAlphaConst * CJ * (Real.log a) ^ (1 / 3 : ℝ) := by rw [hpow0, mul_one]
  have hΔ_xi2 : ∀ r : ℕ, r ≤ J2 → (r : ℝ) / (2 * a) ≤ 2 * xiStar ^ 2 := fun r hr => by
    have hΔ := hJ2 ha_j2' hr
    have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
      have := log_le_rpow_div ha_ge1 (by norm_num : (0 : ℝ) < 1 / 2); linarith
    have hlog13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha_pos.le] at h1
      norm_num at h1
      have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact h1.trans (mul_le_mul_of_nonneg_right h213 (by positivity))
    have h4 : a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (-(1 / 6 : ℝ)) := by
      have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_add ha_pos]; norm_num
      calc a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)
          ≤ a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog13 (by positivity)
        _ = 2 * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
        _ = 2 * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
    have hbase : CJ / xiStar ^ 2 ≤ a ^ (1 / 6 : ℝ) := by
      have he : ((CJ / xiStar ^ 2) ^ 6) ^ (1 / 6 : ℝ) = CJ / xiStar ^ 2 := by
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← he]
      exact Real.rpow_le_rpow (by positivity) ha_xi (by norm_num)
    rw [div_le_iff₀ (sq_pos_of_pos hξ)] at hbase
    have h3 : 2 * CJ * a ^ (-(1 / 6 : ℝ)) ≤ 2 * xiStar ^ 2 := by
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith
    calc (r : ℝ) / (2 * a) ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hΔ
      _ = CJ * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ CJ * (2 * a ^ (-(1 / 6 : ℝ))) := mul_le_mul_of_nonneg_left h4 hCJ.le
      _ = 2 * CJ * a ^ (-(1 / 6 : ℝ)) := by ring
      _ ≤ 2 * xiStar ^ 2 := h3
  have hM1Kn_le : ((M1 + airyKn Cstar a : ℕ) : ℝ) ≤ CM * a ^ (1 / 6 : ℝ) * Real.log a := by
    have hM1b : (M1 : ℝ) ≤ airyLn a * Real.log a + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hKnb : (airyKn Cstar a : ℝ) ≤ Cstar * Real.log a + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hprod1 : (1 : ℝ) ≤ a ^ (1 / 6 : ℝ) * Real.log a := one_le_mul_of_one_le_of_one_le hLn1 hlog1
    have hlog_le_prod : Real.log a ≤ a ^ (1 / 6 : ℝ) * Real.log a := le_mul_of_one_le_left hlog0 hLn1
    have h2 : Cstar * Real.log a ≤ Cstar * (a ^ (1 / 6 : ℝ) * Real.log a) :=
      mul_le_mul_of_nonneg_left hlog_le_prod hCstar.le
    push_cast; unfold airyLn at hM1b; rw [hCM_def]; linarith
  -- Remainder coefficient bound: `M_R * exp(M_R) ≤ 1` for `M_R = C13_p2 * a^{-1/13}`
  have hMR_exp_le1 : (C13_p2 * a ^ (-(1 / 13 : ℝ))) * Real.exp (C13_p2 * a ^ (-(1 / 13 : ℝ))) ≤ 1 := by
    have hMR_le : C13_p2 * a ^ (-(1 / 13 : ℝ)) ≤ 1 / 3 := by
      have h1 : 3 * C13_p2 ≤ a ^ (1 / 13 : ℝ) := by
        have he : ((3 * C13_p2) ^ 13) ^ (1 / 13 : ℝ) = 3 * C13_p2 := by
          rw [← Real.rpow_natCast _ 13, ← Real.rpow_mul (by positivity)]; norm_num
        rw [← he]; exact Real.rpow_le_rpow (by positivity) ha_rem (by norm_num)
      rw [Real.rpow_neg ha_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      linarith
    have hexp3 : Real.exp (C13_p2 * a ^ (-(1 / 13 : ℝ))) ≤ 3 :=
      (Real.exp_le_exp.mpr (show C13_p2 * a ^ (-(1 / 13 : ℝ)) ≤ 1 by linarith)).trans
        (by linarith [Real.exp_one_lt_d9])
    calc (C13_p2 * a ^ (-(1 / 13 : ℝ))) * Real.exp (C13_p2 * a ^ (-(1 / 13 : ℝ)))
        ≤ (1 / 3) * 3 := mul_le_mul hMR_le hexp3 (Real.exp_pos _).le (by norm_num)
      _ = 1 := by norm_num
  -- Freezing gap bound: for `j ≤ J1K`, `m ≤ M1`, `u ∈ [-L_n, 0]`, `λ_r |u - d_{k+m}| - λ_j |u| ≤ 1`
  have hfrz_gap : ∀ {j m : ℕ}, j ≤ J1K → m ≤ M1 → ∀ {u : ℝ}, u ∈ Icc (-airyLn a) 0 →
      let r := j + k + m
      let y := u - airyShift a (k + m)
      0 ≤ airyLambda a j * |u| ∧
      airyLambda a j * |u| ≤ airyLambda a r * |y| ∧
      airyLambda a r * |y| - airyLambda a j * |u| ≤ 1 := fun {j m} hj hm {u} hu =>
    band_freezing_gap ha100 hae hCL_pos hCM_pos hCeps_def
      (hlam_le (j + k + m) (by dsimp only [J2, airyJ2]; omega))
      ((by exact_mod_cast (by omega : k + m ≤ M1 + airyKn Cstar a) :
        ((k + m : ℕ) : ℝ) ≤ ((M1 + airyKn Cstar a : ℕ) : ℝ)).trans hM1Kn_le)
      hu ha_frz
  -- Step 1: Per-row `ENNReal` split into `main (m ≤ M_1)` + `tail (m > M_1)`
  set mainInt : ℕ → ℝ≥0∞ := fun j =>
    ∑ m ∈ Finset.range (M1 + 1),
      ENNReal.ofReal (2 * Real.exp 1) *
        ∫⁻ y in Icc (-airyLn a - 1) 0,
          ENNReal.ofReal ((poissonCoeff (airyLambda a (j + k + m) * |y|) m +
            ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 * poissonCoeff (airyLambda a (j + k + m) * |y|) ab.1) *
            ‖airyHShifted a Φ N μ (j + k + m) 0 (y : ℂ)‖)
  set tailInt : ℕ → ℝ≥0∞ := fun j =>
    ENNReal.ofReal (q0⁻¹ ^ k * Real.exp (C32 * airyLambda a j * airyLn a) *
      (3 / 2 : ℝ)⁻¹ ^ M1 * CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * 24 * MΦ)
  have hrow_enn : ∀ j : ℕ, j ≤ J1K →
      ∫⁻ u in Icc (-airyLn a) 0, ENNReal.ofReal ‖airyFHatBand a Φ N μ j k u‖ ≤
        mainInt j + tailInt j := by
    intro j hj
    have hj_J2 : j ≤ J2 := by dsimp only [J2, airyJ2]; omega
    obtain ⟨hpt_f, hrow_f⟩ := hFwd ha_fwd hj_J2
    obtain ⟨_, hfwd_u⟩ := hrow_f (N := N) (μ := μ) (k := k) hΦ
    set Δ := (j : ℝ) / (2 * a)
    set bt := btOf kappaStar Δ
    -- Pointwise triangle inequality on `u ∈ Icc (-L_n) 0`
    have hpt_split : ∀ u ∈ Icc (-airyLn a) 0,
        ENNReal.ofReal ‖airyFHatBand a Φ N μ j k u‖ ≤
          (∑ m ∈ Finset.range (M1 + 1),
            ENNReal.ofReal (2 * Real.exp 1 *
              ((poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) m +
                ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
                  poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1) *
                ‖airyHShifted a Φ N μ (j + k + m) 0 ((u - airyShift a (k + m) : ℝ) : ℂ)‖))) +
          ∑' n : ℕ,
            ENNReal.ofReal (q0⁻¹ ^ k * (3 / 2 : ℝ)⁻¹ ^ (M1 + 1 + n) *
              Real.exp (C32 * airyLambda a j * airyLn a) *
              ‖airyHShifted a Φ N μ j (k + (M1 + 1 + n)) (u : ℂ)‖) := by
      intro u hu
      obtain ⟨hsum_u, heq_u⟩ := hfwd_u hu
      obtain ⟨hv0, hv1, hw_half, hc32⟩ := hpt_f hu
      set b := √(bt ^ 2 + (airyScale a / (4 * a)) * (-u))
      set v := slitV bt b
      set ζ : ℂ := -Complex.I * (v : ℂ)
      set c_m : ℕ → ℂ := fun m =>
        Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
          multCoeff (a * Δ) (p4DataHat ζ).P m
      have htsum_split := (Summable.of_norm hsum_u).tsum_eq_zero_add
      have hsplit_nat := (Summable.of_norm hsum_u).sum_add_tsum_nat_add (M1 + 1)
      rw [heq_u, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg q0_pos.le,
        ← hsplit_nat]
      have hnorm_add : ‖(∑ m ∈ Finset.range (M1 + 1), c_m m * airyHShifted a Φ N μ j (k + m) (u : ℂ)) +
          ∑' n : ℕ, c_m (n + (M1 + 1)) * airyHShifted a Φ N μ j (k + (n + (M1 + 1))) (u : ℂ)‖ ≤
          (∑ m ∈ Finset.range (M1 + 1), ‖c_m m * airyHShifted a Φ N μ j (k + m) (u : ℂ)‖) +
          ∑' n : ℕ, ‖c_m (n + (M1 + 1)) * airyHShifted a Φ N μ j (k + (n + (M1 + 1))) (u : ℂ)‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
        exact norm_tsum_le_tsum_norm ((hsum_u.comp_injective (add_left_injective (M1 + 1))))
      have hsum_tail_nn : Summable (fun n : ℕ =>
          ‖c_m (n + (M1 + 1)) * airyHShifted a Φ N μ j (k + (n + (M1 + 1))) (u : ℂ)‖) :=
        hsum_u.comp_injective (add_left_injective (M1 + 1))
      -- Bound each main term `m ≤ M_1`
      have hmain_m : ∀ m ∈ Finset.range (M1 + 1),
          q0⁻¹ ^ k * ‖c_m m * airyHShifted a Φ N μ j (k + m) (u : ℂ)‖ ≤
            2 * Real.exp 1 *
              ((poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) m +
                ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
                  poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1) *
                ‖airyHShifted a Φ N μ (j + k + m) 0 ((u - airyShift a (k + m) : ℝ) : ℂ)‖) := by
        intro m hm
        have hm_le : m ≤ M1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hkm_le : k + m ≤ M1 + airyKn Cstar a := by omega
        have hr_le : j + (k + m) ≤ J2 := by dsimp only [J2, airyJ2]; omega
        -- Insert `q0^m * q0⁻¹^m = 1`
        have hq0_ins : q0⁻¹ ^ k * ‖c_m m * airyHShifted a Φ N μ j (k + m) (u : ℂ)‖ =
            ‖(q0 : ℂ) ^ m * c_m m‖ * ‖((q0 : ℂ)⁻¹ ^ (k + m)) * airyHShifted a Φ N μ j (k + m) (u : ℂ)‖ := by
          simp only [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg q0_pos.le,
            pow_add]
          have hq : q0 ^ m * (q0⁻¹) ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ q0_pos.ne', one_pow]
          calc q0⁻¹ ^ k * (‖c_m m‖ * ‖airyHShifted a Φ N μ j (k + m) (u : ℂ)‖)
              = (q0 ^ m * (q0⁻¹) ^ m) * (q0⁻¹ ^ k * ‖c_m m‖ * ‖airyHShifted a Φ N μ j (k + m) (u : ℂ)‖) := by
                rw [hq, one_mul]; ring
            _ = _ := by ring
        rw [hq0_ins]
        -- Apply `eq:L-chart-ratio` to the shifted row factor
        have hΔr_xi : ((j + (k + m) : ℕ) : ℝ) / (2 * a) ≤ 2 * xiStar ^ 2 := hΔ_xi2 _ hr_le
        have hH_ratio := airyHShifted_chart_ratio_eq ha_pos Φ N μ j (k + m) hΔr_xi (u : ℂ)
        have hExp_le2 := ((hRat ha_rat hr_le hkm_le).2 hu).2.2
        have hH_bd : ‖((q0 : ℂ)⁻¹ ^ (k + m)) * airyHShifted a Φ N μ j (k + m) (u : ℂ)‖ ≤
            2 * ‖airyHShifted a Φ N μ (j + k + m) 0 ((u - airyShift a (k + m) : ℝ) : ℂ)‖ := by
          rw [hH_ratio, norm_mul, show j + (k + m) = j + k + m by omega, Complex.ofReal_sub]
          exact mul_le_mul_of_nonneg_right hExp_le2 (norm_nonneg _)
        -- Apply `spinZ_L7_part2_poisson_split` + `spinZ_L7_part2_cauchy_rem` + `poissonCoeff_freeze`
        have hsplit_c := spinZ_L7_part2_poisson_split (a := a) hu.2 j hw_half m
        have hrem_bd : ∀ qt : ℂ, ‖qt‖ ≤ 6 →
            ‖airyRem a j ζ (u : ℂ) qt‖ ≤ C13_p2 * a ^ (-(1 / 13 : ℝ)) :=
          fun qt hqt => ((hPart2 ha_p2' hj_J2 hu (Or.inr rfl)).1 hqt).2
        have hcr : ∀ ℓ : ℕ, ‖iteratedDeriv ℓ (fun qt => Complex.exp (airyRem a j ζ (u : ℂ) qt) - 1) 0 /
            (ℓ.factorial : ℂ)‖ ≤ (6 : ℝ)⁻¹ ^ ℓ := fun ℓ => by
          have hc := spinZ_L7_part2_cauchy_rem (a := a) (M_R := C13_p2 * a ^ (-(1 / 13 : ℝ)))
            (by positivity) j hw_half (fun qt hqt => hrem_bd qt (by linarith)) ℓ
          exact hc.trans (mul_le_of_le_one_right (by positivity) hMR_exp_le1)
        obtain ⟨hs0, hsS, hgap⟩ := hfrz_gap hj hm_le hu
        have hcoeff_bd : ‖(q0 : ℂ) ^ m * c_m m‖ ≤
            Real.exp 1 * (poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) m +
              ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
                poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1) := by
          have hcm_eq : (q0 : ℂ) ^ m * c_m m =
              (q0 : ℂ) ^ m * Complex.exp (-((a * Δ : ℝ) : ℂ) * (p4DataHat ζ).h) *
                multCoeff (a * Δ) (p4DataHat ζ).P m := by dsimp only [c_m]; ring
          rw [hcm_eq, hsplit_c]
          have h1 : ‖((poissonCoeff (airyLambda a j * |u|) m : ℝ) : ℂ) +
              ∑ ab ∈ antidiagonal m, ((poissonCoeff (airyLambda a j * |u|) ab.1 : ℝ) : ℂ) *
                (iteratedDeriv ab.2 (fun qt => Complex.exp (airyRem a j ζ (u : ℂ) qt) - 1) 0 /
                  (ab.2.factorial : ℂ))‖ ≤
              poissonCoeff (airyLambda a j * |u|) m +
                ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 * poissonCoeff (airyLambda a j * |u|) ab.1 := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [Complex.norm_real, Real.norm_of_nonneg (poissonCoeff_nonneg hs0 m)]
            · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ab _ => ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonCoeff_nonneg hs0 ab.1)]
              calc poissonCoeff (airyLambda a j * |u|) ab.1 *
                    ‖iteratedDeriv ab.2 (fun qt => Complex.exp (airyRem a j ζ (u : ℂ) qt) - 1) 0 /
                      (ab.2.factorial : ℂ)‖
                  ≤ poissonCoeff (airyLambda a j * |u|) ab.1 * (6 : ℝ)⁻¹ ^ ab.2 :=
                    mul_le_mul_of_nonneg_left (hcr ab.2) (poissonCoeff_nonneg hs0 ab.1)
                _ = (6 : ℝ)⁻¹ ^ ab.2 * poissonCoeff (airyLambda a j * |u|) ab.1 := mul_comm _ _
          have hfrz_all : ∀ ν : ℕ, poissonCoeff (airyLambda a j * |u|) ν ≤
              Real.exp 1 * poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ν := fun ν =>
            (poissonCoeff_freeze hs0 hsS ν).trans
              (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hgap)
                (poissonCoeff_nonneg (hs0.trans hsS) ν))
          refine h1.trans ?_
          rw [mul_add, Finset.mul_sum]
          refine add_le_add (hfrz_all m) (Finset.sum_le_sum fun ab _ => ?_)
          calc (6 : ℝ)⁻¹ ^ ab.2 * poissonCoeff (airyLambda a j * |u|) ab.1
              ≤ (6 : ℝ)⁻¹ ^ ab.2 * (Real.exp 1 *
                  poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1) :=
                mul_le_mul_of_nonneg_left (hfrz_all ab.1) (by positivity)
            _ = Real.exp 1 * ((6 : ℝ)⁻¹ ^ ab.2 *
                  poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1) := by ring
        calc ‖(q0 : ℂ) ^ m * c_m m‖ *
              ‖((q0 : ℂ)⁻¹ ^ (k + m)) * airyHShifted a Φ N μ j (k + m) (u : ℂ)‖
            ≤ (Real.exp 1 * (poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) m +
                ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
                  poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1)) *
              (2 * ‖airyHShifted a Φ N μ (j + k + m) 0 ((u - airyShift a (k + m) : ℝ) : ℂ)‖) :=
              mul_le_mul hcoeff_bd hH_bd (norm_nonneg _) (by
                have hS0 := hs0.trans hsS
                have := poissonCoeff_nonneg hS0 m
                have : 0 ≤ ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
                    poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1 :=
                  Finset.sum_nonneg fun ab _ => mul_nonneg (by positivity) (poissonCoeff_nonneg hS0 ab.1)
                positivity)
          _ = 2 * Real.exp 1 *
                ((poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) m +
                  ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
                    poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1) *
                  ‖airyHShifted a Φ N μ (j + k + m) 0 ((u - airyShift a (k + m) : ℝ) : ℂ)‖) := by ring
      -- Bound each tail term `n : ℕ` (`m = M_1 + 1 + n`)
      have htail_n : ∀ n : ℕ,
          q0⁻¹ ^ k * ‖c_m (n + (M1 + 1)) * airyHShifted a Φ N μ j (k + (n + (M1 + 1))) (u : ℂ)‖ ≤
            q0⁻¹ ^ k * (3 / 2 : ℝ)⁻¹ ^ (M1 + 1 + n) *
              Real.exp (C32 * airyLambda a j * airyLn a) *
              ‖airyHShifted a Φ N μ j (k + (M1 + 1 + n)) (u : ℂ)‖ := fun n => by
        rw [norm_mul, show n + (M1 + 1) = M1 + 1 + n by omega]
        have hu_le : |u| ≤ airyLn a := by rw [abs_le]; exact ⟨hu.1, hu.2.trans (by positivity)⟩
        have hexp : Real.exp (C32 * airyLambda a j * |u|) ≤ Real.exp (C32 * airyLambda a j * airyLn a) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_le
            (mul_nonneg hC32.le (airyLambda_nonneg ha_pos j)))
        have hc := (hc32 (M1 + 1 + n)).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
        have hqk_nn : 0 ≤ q0⁻¹ ^ k := by have := q0_pos; positivity
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hqk_nn)
          (norm_nonneg (airyHShifted a Φ N μ j (k + (M1 + 1 + n)) (u : ℂ)))
        simpa only [mul_assoc] using hmul
      -- Assemble the `ENNReal` inequality at `u`
      calc ENNReal.ofReal (q0⁻¹ ^ k *
              ‖(∑ m ∈ Finset.range (M1 + 1), c_m m * airyHShifted a Φ N μ j (k + m) (u : ℂ)) +
                ∑' n : ℕ, c_m (n + (M1 + 1)) * airyHShifted a Φ N μ j (k + (n + (M1 + 1))) (u : ℂ)‖)
          ≤ ENNReal.ofReal ((∑ m ∈ Finset.range (M1 + 1),
                q0⁻¹ ^ k * ‖c_m m * airyHShifted a Φ N μ j (k + m) (u : ℂ)‖) +
              ∑' n : ℕ, q0⁻¹ ^ k * ‖c_m (n + (M1 + 1)) *
                airyHShifted a Φ N μ j (k + (n + (M1 + 1))) (u : ℂ)‖) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc q0⁻¹ ^ k * _ ≤ q0⁻¹ ^ k *
                  ((∑ m ∈ Finset.range (M1 + 1), ‖c_m m * airyHShifted a Φ N μ j (k + m) (u : ℂ)‖) +
                    ∑' n : ℕ, ‖c_m (n + (M1 + 1)) * airyHShifted a Φ N μ j (k + (n + (M1 + 1))) (u : ℂ)‖) :=
                  mul_le_mul_of_nonneg_left hnorm_add (by have := q0_pos; positivity)
              _ = (∑ m ∈ Finset.range (M1 + 1),
                    q0⁻¹ ^ k * ‖c_m m * airyHShifted a Φ N μ j (k + m) (u : ℂ)‖) +
                  ∑' n : ℕ, q0⁻¹ ^ k * ‖c_m (n + (M1 + 1)) *
                    airyHShifted a Φ N μ j (k + (n + (M1 + 1))) (u : ℂ)‖ := by
                  rw [mul_add, Finset.mul_sum, tsum_mul_left]
        _ = (∑ m ∈ Finset.range (M1 + 1),
                ENNReal.ofReal (q0⁻¹ ^ k * ‖c_m m * airyHShifted a Φ N μ j (k + m) (u : ℂ)‖)) +
            ∑' n : ℕ, ENNReal.ofReal (q0⁻¹ ^ k * ‖c_m (n + (M1 + 1)) *
                airyHShifted a Φ N μ j (k + (n + (M1 + 1))) (u : ℂ)‖) := by
            rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => by have := q0_pos; positivity)
                (tsum_nonneg fun _ => by have := q0_pos; positivity),
              ENNReal.ofReal_sum_of_nonneg (fun _ _ => by have := q0_pos; positivity),
              ENNReal.ofReal_tsum_of_nonneg (fun _ => by have := q0_pos; positivity)
                (hsum_tail_nn.mul_left _)]
        _ ≤ _ := add_le_add
            (Finset.sum_le_sum fun m hm => ENNReal.ofReal_le_ofReal (hmain_m m hm))
            (tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (htail_n n))
    -- Integrate `hpt_split` over `Icc (-L_n) 0` in `ENNReal` using `AEMeasurable` on `Icc (-L_n) 0`
    have hint_split := setLIntegral_mono' (μ := volume) measurableSet_Icc hpt_split
    have haemeas_main : ∀ m ∈ Finset.range (M1 + 1), AEMeasurable (fun u : ℝ =>
        ENNReal.ofReal (2 * Real.exp 1 *
          ((poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) m +
            ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
              poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1) *
            ‖airyHShifted a Φ N μ (j + k + m) 0 ((u - airyShift a (k + m) : ℝ) : ℂ)‖)))
        (volume.restrict (Icc (-airyLn a) 0)) := by
      intro m _
      have hd_nn : 0 ≤ airyShift a (k + m) := airyShift_nonneg ha_pos _
      have hH_cont : ContinuousOn (fun u : ℝ =>
          ‖airyHShifted a Φ N μ (j + k + m) 0 ((u - airyShift a (k + m) : ℝ) : ℂ)‖)
          (Icc (-airyLn a) 0) :=
        (continuousOn_norm_airyHShifted_realBand ha_pos hΦ N μ (j + k + m) 0).comp
          (continuous_id.sub continuous_const).continuousOn (fun u hu => by
            show u - airyShift a (k + m) ≤ 0; linarith [hu.2])
      have hp_cont : ∀ ν : ℕ, Continuous (fun u : ℝ =>
          poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ν) := fun ν => by
        unfold poissonCoeff; fun_prop
      have hsum_cont : Continuous (fun u : ℝ =>
          ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
            poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1) := by
        unfold poissonCoeff; fun_prop
      have hprod_cont : ContinuousOn (fun u : ℝ => 2 * Real.exp 1 *
          ((poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) m +
            ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
              poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1) *
            ‖airyHShifted a Φ N μ (j + k + m) 0 ((u - airyShift a (k + m) : ℝ) : ℂ)‖))
          (Icc (-airyLn a) 0) :=
        continuousOn_const.mul ((((hp_cont m).continuousOn.add hsum_cont.continuousOn)).mul hH_cont)
      exact ENNReal.measurable_ofReal.comp_aemeasurable (hprod_cont.aemeasurable measurableSet_Icc)
    have haemeas_tail : ∀ n : ℕ, AEMeasurable (fun u : ℝ =>
        ENNReal.ofReal (q0⁻¹ ^ k * (3 / 2 : ℝ)⁻¹ ^ (M1 + 1 + n) *
          Real.exp (C32 * airyLambda a j * airyLn a) *
          ‖airyHShifted a Φ N μ j (k + (M1 + 1 + n)) (u : ℂ)‖))
        (volume.restrict (Icc (-airyLn a) 0)) := fun n => by
      have hH_cont : ContinuousOn (fun u : ℝ =>
          ‖airyHShifted a Φ N μ j (k + (M1 + 1 + n)) (u : ℂ)‖) (Icc (-airyLn a) 0) :=
        (continuousOn_norm_airyHShifted_realBand ha_pos hΦ N μ j (k + (M1 + 1 + n))).mono
          (fun (_ : ℝ) (hu : _ ∈ Icc (-airyLn a) 0) => hu.2)
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        ((continuousOn_const.mul hH_cont).aemeasurable measurableSet_Icc)
    have haemeas_main_sum : AEMeasurable (fun u : ℝ =>
        ∑ m ∈ Finset.range (M1 + 1), ENNReal.ofReal (2 * Real.exp 1 *
          ((poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) m +
            ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
              poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1) *
            ‖airyHShifted a Φ N μ (j + k + m) 0 ((u - airyShift a (k + m) : ℝ) : ℂ)‖)))
        (volume.restrict (Icc (-airyLn a) 0)) :=
      Finset.aemeasurable_fun_sum _ haemeas_main
    -- Bound the main integral by shifting `y = u - d_{k+m} ∈ [-L_n - 1, 0]`
    have hmain_int_le :
        ∑ m ∈ Finset.range (M1 + 1),
          ∫⁻ u in Icc (-airyLn a) 0,
            ENNReal.ofReal (2 * Real.exp 1 *
              ((poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) m +
                ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
                  poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1) *
                ‖airyHShifted a Φ N μ (j + k + m) 0 ((u - airyShift a (k + m) : ℝ) : ℂ)‖)) ≤
        mainInt j := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm_le : m ≤ M1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hkm_le : k + m ≤ M1 + airyKn Cstar a := by omega
      have hr_le : j + (k + m) ≤ J2 := by dsimp only [J2, airyJ2]; omega
      have hd_le1 : airyShift a (k + m) ≤ 1 := (hRat ha_rat hr_le hkm_le).1
      have hd_nn : 0 ≤ airyShift a (k + m) := airyShift_nonneg ha_pos _
      set F : ℝ → ℝ≥0∞ := fun y =>
        ENNReal.ofReal ((poissonCoeff (airyLambda a (j + k + m) * |y|) m +
          ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
            poissonCoeff (airyLambda a (j + k + m) * |y|) ab.1) *
          ‖airyHShifted a Φ N μ (j + k + m) 0 (y : ℂ)‖)
      have hcongr : ∀ u : ℝ,
          ENNReal.ofReal (2 * Real.exp 1 *
            ((poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) m +
              ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
                poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1) *
              ‖airyHShifted a Φ N μ (j + k + m) 0 ((u - airyShift a (k + m) : ℝ) : ℂ)‖)) =
          ENNReal.ofReal (2 * Real.exp 1) * F (u - airyShift a (k + m)) := fun u => by
        rw [← ENNReal.ofReal_mul (by positivity)]
      simp_rw [hcongr]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul' le_rfl ?_
      -- Translation `g(u) = u - d` maps `Icc (-L_n) 0` into `Icc (-L_n - 1) 0` with `|g'(u)| = 1`
      set g : ℝ → ℝ := fun u => u - airyShift a (k + m)
      have hderiv : ∀ u ∈ Icc (-airyLn a) 0, HasDerivWithinAt g 1 (Icc (-airyLn a) 0) u := fun u _ => by
        have h := ((hasDerivAt_id u).sub (hasDerivAt_const u (airyShift a (k + m)))).hasDerivWithinAt
          (s := Icc (-airyLn a) 0)
        convert h using 1
        · ext t; simp [g]
        · ring
      have hinj : InjOn g (Icc (-airyLn a) 0) := fun x _ y _ hxy => by dsimp only [g] at hxy; linarith
      have himg_sub : g '' Icc (-airyLn a) 0 ⊆ Icc (-airyLn a - 1) 0 := by
        rintro y ⟨u, hu, rfl⟩
        exact ⟨by dsimp only [g]; linarith [hu.1], by dsimp only [g]; linarith [hu.2]⟩
      have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
        hderiv hinj F
      simp only [abs_one, ENNReal.ofReal_one, one_mul] at hcov
      rw [← hcov]
      exact lintegral_mono_set himg_sub
    -- Bound the tail integral via `airyHShifted_band_integral_le_F29` and `tsum_two_thirds_mul_succ_le`
    have htail_int_le :
        ∑' n : ℕ, ∫⁻ u in Icc (-airyLn a) 0,
            ENNReal.ofReal (q0⁻¹ ^ k * (3 / 2 : ℝ)⁻¹ ^ (M1 + 1 + n) *
              Real.exp (C32 * airyLambda a j * airyLn a) *
              ‖airyHShifted a Φ N μ j (k + (M1 + 1 + n)) (u : ℂ)‖) ≤
        tailInt j := by
      have hterm_le : ∀ n : ℕ,
          ∫⁻ u in Icc (-airyLn a) 0,
              ENNReal.ofReal (q0⁻¹ ^ k * (3 / 2 : ℝ)⁻¹ ^ (M1 + 1 + n) *
                Real.exp (C32 * airyLambda a j * airyLn a) *
                ‖airyHShifted a Φ N μ j (k + (M1 + 1 + n)) (u : ℂ)‖) ≤
            ENNReal.ofReal ((q0⁻¹ ^ k * Real.exp (C32 * airyLambda a j * airyLn a) *
              (3 / 2 : ℝ)⁻¹ ^ M1 * CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * MΦ) *
              ((3 / 2 : ℝ)⁻¹ ^ n * ((n : ℝ) + 1))) := fun n => by
        set c_n : ℝ := q0⁻¹ ^ k * (3 / 2 : ℝ)⁻¹ ^ (M1 + 1 + n) * Real.exp (C32 * airyLambda a j * airyLn a)
        have hcn_nn : 0 ≤ c_n := by have := q0_pos; positivity
        have hH_int : IntegrableOn (fun u : ℝ =>
            ‖airyHShifted a Φ N μ j (k + (M1 + 1 + n)) (u : ℂ)‖) (Icc (-airyLn a) 0) :=
          ((continuousOn_norm_airyHShifted_realBand ha_pos hΦ N μ j (k + (M1 + 1 + n))).mono
            (fun (_ : ℝ) (hu : _ ∈ Icc (-airyLn a) 0) => hu.2)).integrableOn_Icc
        have hcongr : ∀ u : ℝ,
            ENNReal.ofReal (c_n * ‖airyHShifted a Φ N μ j (k + (M1 + 1 + n)) (u : ℂ)‖) =
              ENNReal.ofReal c_n * ENNReal.ofReal ‖airyHShifted a Φ N μ j (k + (M1 + 1 + n)) (u : ℂ)‖ :=
          fun u => ENNReal.ofReal_mul hcn_nn
        simp_rw [hcongr]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hH_int (Eventually.of_forall fun _ => norm_nonneg _),
          ← ENNReal.ofReal_mul hcn_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        have hF29 := hF29_band ha_f29' (ℓ := k + (M1 + 1 + n)) hj_J2 hNμ hΦ
        have hsqrt_le : 1 + Real.sqrt (((k + (M1 + 1 + n) : ℕ) : ℝ) / a) ≤
            (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * ((n : ℝ) + 1) :=
          one_add_sqrt_div_le ha_ge1 hk
        have hpow_le : (3 / 2 : ℝ)⁻¹ ^ (M1 + 1 + n) ≤ (3 / 2 : ℝ)⁻¹ ^ M1 * (3 / 2 : ℝ)⁻¹ ^ n := by
          rw [show M1 + 1 + n = M1 + n + 1 by omega, pow_succ, pow_add]
          exact mul_le_of_le_one_right (by positivity) (by norm_num)
        calc c_n * ∫ u in Icc (-airyLn a) 0, ‖airyHShifted a Φ N μ j (k + (M1 + 1 + n)) (u : ℂ)‖
            ≤ c_n * (CF * a * (1 + Real.sqrt (((k + (M1 + 1 + n) : ℕ) : ℝ) / a)) * MΦ) :=
              mul_le_mul_of_nonneg_left hF29 hcn_nn
          _ ≤ (q0⁻¹ ^ k * ((3 / 2 : ℝ)⁻¹ ^ M1 * (3 / 2 : ℝ)⁻¹ ^ n) *
                Real.exp (C32 * airyLambda a j * airyLn a)) *
              (CF * a * ((3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * ((n : ℝ) + 1)) * MΦ) := by
              refine mul_le_mul ?_ ?_ (by positivity) (by have := q0_pos; positivity)
              · exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_le (by have := q0_pos; positivity))
                  (Real.exp_pos _).le
              · exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hMΦ_nn
          _ = (q0⁻¹ ^ k * Real.exp (C32 * airyLambda a j * airyLn a) *
                (3 / 2 : ℝ)⁻¹ ^ M1 * CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * MΦ) *
              ((3 / 2 : ℝ)⁻¹ ^ n * ((n : ℝ) + 1)) := by ring
      obtain ⟨hsum24, hle24⟩ := tsum_two_thirds_mul_succ_le
      set K_j : ℝ := q0⁻¹ ^ k * Real.exp (C32 * airyLambda a j * airyLn a) *
          (3 / 2 : ℝ)⁻¹ ^ M1 * CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * MΦ
      have hKj_nn : 0 ≤ K_j := by have := q0_pos; positivity
      calc ∑' n : ℕ, ∫⁻ u in Icc (-airyLn a) 0,
              ENNReal.ofReal (q0⁻¹ ^ k * (3 / 2 : ℝ)⁻¹ ^ (M1 + 1 + n) *
                Real.exp (C32 * airyLambda a j * airyLn a) *
                ‖airyHShifted a Φ N μ j (k + (M1 + 1 + n)) (u : ℂ)‖)
          ≤ ∑' n : ℕ, ENNReal.ofReal (K_j * ((3 / 2 : ℝ)⁻¹ ^ n * ((n : ℝ) + 1))) :=
            tsum_le_tsum hterm_le
        _ = ENNReal.ofReal (∑' n : ℕ, K_j * ((3 / 2 : ℝ)⁻¹ ^ n * ((n : ℝ) + 1))) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsum24.mul_left K_j)).symm
        _ = ENNReal.ofReal (K_j * ∑' n : ℕ, (3 / 2 : ℝ)⁻¹ ^ n * ((n : ℝ) + 1)) := by rw [tsum_mul_left]
        _ ≤ ENNReal.ofReal (K_j * 24) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle24 hKj_nn)
        _ = tailInt j := by dsimp only [tailInt, K_j]; congr 1; ring
    calc ∫⁻ u in Icc (-airyLn a) 0, ENNReal.ofReal ‖airyFHatBand a Φ N μ j k u‖
        ≤ ∫⁻ u in Icc (-airyLn a) 0,
            ((∑ m ∈ Finset.range (M1 + 1),
              ENNReal.ofReal (2 * Real.exp 1 *
                ((poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) m +
                  ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
                    poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1) *
                  ‖airyHShifted a Φ N μ (j + k + m) 0 ((u - airyShift a (k + m) : ℝ) : ℂ)‖))) +
            ∑' n : ℕ,
              ENNReal.ofReal (q0⁻¹ ^ k * (3 / 2 : ℝ)⁻¹ ^ (M1 + 1 + n) *
                Real.exp (C32 * airyLambda a j * airyLn a) *
                ‖airyHShifted a Φ N μ j (k + (M1 + 1 + n)) (u : ℂ)‖)) := hint_split
      _ = (∫⁻ u in Icc (-airyLn a) 0, ∑ m ∈ Finset.range (M1 + 1),
              ENNReal.ofReal (2 * Real.exp 1 *
                ((poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) m +
                  ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
                    poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1) *
                  ‖airyHShifted a Φ N μ (j + k + m) 0 ((u - airyShift a (k + m) : ℝ) : ℂ)‖))) +
          ∫⁻ u in Icc (-airyLn a) 0, ∑' n : ℕ,
              ENNReal.ofReal (q0⁻¹ ^ k * (3 / 2 : ℝ)⁻¹ ^ (M1 + 1 + n) *
                Real.exp (C32 * airyLambda a j * airyLn a) *
                ‖airyHShifted a Φ N μ j (k + (M1 + 1 + n)) (u : ℂ)‖) :=
            lintegral_add_left' haemeas_main_sum _
      _ = (∑ m ∈ Finset.range (M1 + 1), ∫⁻ u in Icc (-airyLn a) 0,
              ENNReal.ofReal (2 * Real.exp 1 *
                ((poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) m +
                  ∑ ab ∈ antidiagonal m, (6 : ℝ)⁻¹ ^ ab.2 *
                    poissonCoeff (airyLambda a (j + k + m) * |u - airyShift a (k + m)|) ab.1) *
                  ‖airyHShifted a Φ N μ (j + k + m) 0 ((u - airyShift a (k + m) : ℝ) : ℂ)‖))) +
          ∑' n : ℕ, ∫⁻ u in Icc (-airyLn a) 0,
              ENNReal.ofReal (q0⁻¹ ^ k * (3 / 2 : ℝ)⁻¹ ^ (M1 + 1 + n) *
                Real.exp (C32 * airyLambda a j * airyLn a) *
                ‖airyHShifted a Φ N μ j (k + (M1 + 1 + n)) (u : ℂ)‖) := by
            rw [lintegral_finsetSum' _ haemeas_main, lintegral_tsum haemeas_tail]
      _ ≤ mainInt j + tailInt j := add_le_add hmain_int_le htail_int_le
  -- Step 2: Sum `mainInt j` over `j ∈ range (J1K + 1)` by reindexing `r = j + k + m`
  obtain ⟨hRaw_int, hRaw_sum⟩ := hRaw ha_raw (N := N) (μ := μ) hΦ
  have hmain_total :
      ∑ j ∈ Finset.range (J1K + 1), mainInt j ≤
        ENNReal.ofReal (2 * Real.exp 1 * (11 / 5 : ℝ) * 32 * MΦ) :=
    band_main_sum_le ha_pos (by dsimp only [J2, airyJ2]; omega) hΦ hRaw_int hRaw_sum
  -- Step 3: Sum `tailInt j` over `j ∈ range (J1K + 1)` and show `≤ ENNReal.ofReal MΦ`
  have htail_total : ∑ j ∈ Finset.range (J1K + 1), tailInt j ≤ ENNReal.ofReal MΦ := by
    have hk_le : (k : ℝ) ≤ Cstar * Real.log a + 1 :=
      (by exact_mod_cast hk : (k : ℝ) ≤ (airyKn Cstar a : ℝ)).trans (Nat.ceil_lt_add_one (by positivity)).le
    have hM1_ge : airyLn a * Real.log a ≤ (M1 : ℝ) := Nat.le_ceil _
    obtain ⟨hJ1K_le, h3KM⟩ := band_J1K_M1_linear_bounds (J1K := J1K) ha100 hCJ hCM_pos
      (by dsimp only [J1K, J2, airyJ2]; omega) (hJ2 ha_j2' (le_refl J2)) hM1Kn_le
    have hcoeff_le1 :
        ((J1K + 1 : ℕ) : ℝ) * (q0⁻¹ ^ k * Real.exp (C32 * (CL * (Real.log a) ^ (1 / 3 : ℝ)) * airyLn a) *
          (3 / 2 : ℝ)⁻¹ ^ M1 * CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * 24) ≤ 1 :=
      tail_coeff_le_one ha100 hae hCstar hC32 hCL_pos hCF hCJ hCM_pos hk_le hM1_ge hJ1K_le h3KM
        ha_tail1 ha_tail2
    -- Bound each `tailInt j` uniformly in `j ≤ J1K` and sum
    have htail_j : ∀ j ∈ Finset.range (J1K + 1),
        tailInt j ≤ ENNReal.ofReal (q0⁻¹ ^ k * Real.exp (C32 * (CL * (Real.log a) ^ (1 / 3 : ℝ)) * airyLn a) *
          (3 / 2 : ℝ)⁻¹ ^ M1 * CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * 24 * MΦ) := fun j hj => by
      have hj_le : j ≤ J2 := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        dsimp only [J2, airyJ2]; omega
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : Real.exp (C32 * airyLambda a j * airyLn a) ≤
          Real.exp (C32 * (CL * (Real.log a) ^ (1 / 3 : ℝ)) * airyLn a) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hlam_le j hj_le) hC32.le) (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hexp (by have := q0_pos; positivity : 0 ≤ q0⁻¹ ^ k)
      have hrest_nn : 0 ≤ (3 / 2 : ℝ)⁻¹ ^ M1 * CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * 24 * MΦ := by
        positivity
      have hmul2 := mul_le_mul_of_nonneg_right hmul hrest_nn
      linarith
    calc ∑ j ∈ Finset.range (J1K + 1), tailInt j
        ≤ ∑ _j ∈ Finset.range (J1K + 1),
            ENNReal.ofReal (q0⁻¹ ^ k * Real.exp (C32 * (CL * (Real.log a) ^ (1 / 3 : ℝ)) * airyLn a) *
              (3 / 2 : ℝ)⁻¹ ^ M1 * CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * 24 * MΦ) :=
          Finset.sum_le_sum htail_j
      _ = ENNReal.ofReal (((J1K + 1 : ℕ) : ℝ) *
            (q0⁻¹ ^ k * Real.exp (C32 * (CL * (Real.log a) ^ (1 / 3 : ℝ)) * airyLn a) *
              (3 / 2 : ℝ)⁻¹ ^ M1 * CF * a * (3 + (airyKn Cstar a : ℝ) + (M1 : ℝ)) * 24) * MΦ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast (J1K + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (1 * MΦ) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoeff_le1 hMΦ_nn)
      _ = ENNReal.ofReal MΦ := by rw [one_mul]
  -- Step 4: Combine `hrow_enn`, `hmain_total`, `htail_total` to get both `IntegrableOn` and the sum bound
  have htotal_enn :
      ∑ j ∈ Finset.range (J1K + 1),
        ∫⁻ u in Icc (-airyLn a) 0, ENNReal.ofReal ‖airyFHatBand a Φ N μ j k u‖ ≤
      ENNReal.ofReal (C_main * MΦ) := by
    calc ∑ j ∈ Finset.range (J1K + 1),
          ∫⁻ u in Icc (-airyLn a) 0, ENNReal.ofReal ‖airyFHatBand a Φ N μ j k u‖
        ≤ ∑ j ∈ Finset.range (J1K + 1), (mainInt j + tailInt j) :=
          Finset.sum_le_sum fun j hj => hrow_enn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = (∑ j ∈ Finset.range (J1K + 1), mainInt j) + ∑ j ∈ Finset.range (J1K + 1), tailInt j :=
          Finset.sum_add_distrib
      _ ≤ ENNReal.ofReal (2 * Real.exp 1 * (11 / 5 : ℝ) * 32 * MΦ) + ENNReal.ofReal MΦ :=
          add_le_add hmain_total htail_total
      _ = ENNReal.ofReal (C_main * MΦ) := by
          rw [← ENNReal.ofReal_add (by positivity) hMΦ_nn, hCmain_def]
          congr 1; ring
  have hint_all : ∀ j ≤ J1K,
      IntegrableOn (fun u : ℝ => ‖airyFHatBand a Φ N μ j k u‖) (Icc (-airyLn a) 0) := by
    intro j hj
    have hj_J2 : j ≤ J2 := by dsimp only [J2, airyJ2]; omega
    have hmeas := ((hFwd ha_fwd hj_J2).2 (N := N) (μ := μ) (k := k) hΦ).1.norm
    have hfin : ∫⁻ u in Icc (-airyLn a) 0, ‖‖airyFHatBand a Φ N μ j k u‖‖ₑ < ⊤ := by
      have heq : ∀ u : ℝ, ‖‖airyFHatBand a Φ N μ j k u‖‖ₑ = ENNReal.ofReal ‖airyFHatBand a Φ N μ j k u‖ :=
        fun u => by rw [Real.eNorm_eq_ofReal (norm_nonneg _)]
      simp_rw [heq]
      have hmem : j ∈ Finset.range (J1K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      have hle_sum : ∫⁻ u in Icc (-airyLn a) 0, ENNReal.ofReal ‖airyFHatBand a Φ N μ j k u‖ ≤
          ∑ j' ∈ Finset.range (J1K + 1),
            ∫⁻ u in Icc (-airyLn a) 0, ENNReal.ofReal ‖airyFHatBand a Φ N μ j' k u‖ :=
        Finset.single_le_sum
          (f := fun j' => ∫⁻ u in Icc (-airyLn a) 0, ENNReal.ofReal ‖airyFHatBand a Φ N μ j' k u‖)
          (fun _ _ => bot_le) hmem
      exact lt_of_le_of_lt (hle_sum.trans htotal_enn) ENNReal.ofReal_lt_top
    exact ⟨hmeas, hfin⟩
  refine ⟨hint_all, ?_⟩
  -- Convert the `ENNReal` total bound to the real `Finset.sum` bound
  have hreal_enn :
      ENNReal.ofReal (∑ j ∈ Finset.range (J1K + 1), airyBandMass a Φ N μ j k) ≤
      ENNReal.ofReal (C_main * MΦ) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => airyBandMass_nonneg a Φ N μ j k)]
    have hconv : ∀ j ∈ Finset.range (J1K + 1),
        ENNReal.ofReal (airyBandMass a Φ N μ j k) =
          ∫⁻ u in Icc (-airyLn a) 0, ENNReal.ofReal ‖airyFHatBand a Φ N μ j k u‖ := fun j hj => by
      unfold airyBandMass
      exact ofReal_integral_eq_lintegral_ofReal
        (hint_all j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Eventually.of_forall fun _ => norm_nonneg _)
    rw [Finset.sum_congr rfl hconv]
    exact htotal_enn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hreal_enn

/-! ### Dependency guards (`#guard_msgs`) -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.airyBandMass_eq_slit_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyBandMass_eq_slit_integral

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_chart_ratio_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_chart_ratio_disc

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_chart_ratio_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_chart_ratio_band

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_raw_band_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_raw_band_mass

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L7_band_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L7_band_mass

end FormalResearch.ModularBootstrap.Spin.SpinZ

