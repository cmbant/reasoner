module

public import FormalResearch.ModularBootstrap.Rigidity.QuantAiryBasisJet

/-!
# `L¹(ℝ)` and Compact-Disc `sup` Bounds for the Airy Principal-Part Sum (`TE.0'`, `teb:SR`)

Source: `CFT/common/two_edge_bootstrap.tex`, Proposition `TE.0'` (`teb:quant_c1_hb`), eqs. `(146)–(151)`, at `(P, Q) = (1, 0)` (`N = Ai`, `m₀ = 1`, `h = airyExtremal`).

Main declarations:
* `airyBasis_L1_bounds`: uniform `L¹(ℝ)` bounds `O((1 + |a_j|)^{-1})` on `airyBasisH j` and
  `(x - a_j) airyBasisH j` with constant independent of compact radius `M`.
* `airyBasis_sup_bounds`: uniform `sup_{closedBall 0 M}` bounds `O_M((1 + |a_j|)^{-1})` (`M ≥ 1`).
* `quantPrincipalSum_bounds`: principal-part sum bounds `(teb:SR)` (eq. `(150)`) in both `L¹(ℝ)`
  (with absolute constant) and `sup_{closedBall 0 M}` (`M ≥ 1`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special
open FormalResearch.EntireDiv

/-- **Uniform `L¹(ℝ)` basis bounds `(146)` and `(148)`** (`TE.0'`, `teb:SR`). -/
lemma airyBasis_L1_bounds :
    ∃ B_L1 : ℝ, 0 < B_L1 ∧
      Integrable (fun x : ℝ => airyBasis1 (x : ℂ)) ∧
      (∫ x : ℝ, ‖airyBasis1 (x : ℂ)‖ ≤ B_L1) ∧
      ∀ j : ℕ, 2 ≤ j →
        Integrable (fun x : ℝ => airyBasisH j (x : ℂ)) ∧
        Integrable (fun x : ℝ => ((x : ℂ) - (airyZero j : ℂ)) * airyBasisH j (x : ℂ)) ∧
        (∫ x : ℝ, ‖airyBasisH j (x : ℂ)‖ ≤ B_L1 * (1 + |airyZero j|) ^ (-1 : ℝ)) ∧
        (∫ x : ℝ, ‖((x : ℂ) - (airyZero j : ℂ)) * airyBasisH j (x : ℂ)‖ ≤
          B_L1 * (1 + |airyZero j|) ^ (-1 : ℝ)) := by
  obtain ⟨K_ext, hK_pos, hK_ext⟩ := airyExtremal_real_decay
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := airyZero 1 - 1) (b := airyZero 1 + 1)).exists_bound_of_continuousOn
    (differentiable_airyBasis1.continuous.comp Complex.continuous_ofReal).continuousOn
  set C₁ : ℝ := max M₁ 0 + 1
  have hint_b1 : Integrable (fun x : ℝ => airyBasis1 (x : ℂ)) := by
    have hmaj : Integrable (fun x : ℝ =>
        (Icc (airyZero 1 - 1) (airyZero 1 + 1)).indicator (fun _ => C₁) x +
          ‖airyExtremal (x : ℂ)‖) :=
      ((integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))).add
        airyExtremal_integrable.norm
    refine Integrable.mono' hmaj
      (differentiable_airyBasis1.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1)
    · rw [Set.indicator_of_mem hx]
      have h1 := hM₁ x hx
      dsimp only [Function.comp_def] at h1
      have h2 : M₁ ≤ C₁ := by dsimp [C₁]; linarith only [le_max_left M₁ 0]
      linarith only [h1, h2, norm_nonneg (airyExtremal (x : ℂ))]
    · rw [Set.indicator_of_notMem hx, zero_add]
      have habs : 1 < |x - airyZero 1| := by
        by_contra hle; push Not at hle
        exact hx ⟨by linarith only [(abs_le.mp hle).1], by linarith only [(abs_le.mp hle).2]⟩
      have hm := congrArg norm (airyBasis1_mul (x : ℂ))
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hm
      nlinarith only [hm, habs, norm_nonneg (airyBasis1 (x : ℂ))]
  set I_ext : ℝ := ∫ x : ℝ, ‖airyExtremal (x : ℂ)‖
  have hI_ext_nn : 0 ≤ I_ext := integral_nonneg fun _ => norm_nonneg _
  set I_b1 : ℝ := ∫ x : ℝ, ‖airyBasis1 (x : ℂ)‖
  have hI_b1_nn : 0 ≤ I_b1 := integral_nonneg fun _ => norm_nonneg _
  set B_L1 : ℝ := I_b1 + 750 + 30 * K_ext + 8 * I_ext + 1
  refine ⟨B_L1, by dsimp [B_L1]; positivity, hint_b1,
    by dsimp [B_L1]; linarith only [hK_pos, hI_ext_nn], ?_⟩
  intro j hj
  have hr2 : 2 < airyZeroRoot j := two_lt_airyZeroRoot hj
  have haj_lt : airyZero j < -4 := by rw [airyZero_eq_neg_root_sq j]; nlinarith only [hr2]
  set a_j : ℝ := airyZero j
  have habs_j : |a_j| = -a_j := abs_of_neg (by dsimp [a_j]; linarith only [haj_lt])
  set X_j : ℝ := 1 + |a_j|
  have hX_ge5 : 5 ≤ X_j := by dsimp [X_j]; rw [habs_j]; dsimp [a_j]; linarith only [haj_lt]
  have hX_pos : 0 < X_j := by linarith only [hX_ge5]
  have hX_le_aj : (3 / 4 : ℝ) * X_j ≤ |a_j| := by
    dsimp [X_j]; rw [habs_j]; dsimp [a_j]; linarith only [haj_lt]
  set r_j : ℝ := (1 / 2 : ℝ) * X_j ^ (-(1 / 2 : ℝ))
  have hr_j_pos : 0 < r_j := by dsimp [r_j]; positivity
  have hr_j_half : r_j ≤ 1 / 2 := by
    have : X_j ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hX_ge5]) (by norm_num)
    dsimp [r_j]; linarith only [this]
  have hr_j_lt_aj2 : r_j < |a_j| / 2 := by linarith only [hr_j_half, habs_j, haj_lt]
  have hmid_ext : ∀ x ∈ Icc (a_j - |a_j| / 2) (a_j + |a_j| / 2),
      ‖airyExtremal (x : ℂ)‖ ≤ 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) := by
    intro x hx
    have hx_lo : (1 / 2 : ℝ) * X_j ≤ 1 + |x| := by
      have hx_neg : x < 0 := by linarith only [hx.2, habs_j, haj_lt]
      rw [abs_of_neg hx_neg]
      dsimp [X_j]; linarith only [hx.2, habs_j]
    have hpow : (1 + |x|) ^ (-(3 / 2 : ℝ)) ≤ ((1 / 2 : ℝ) * X_j) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hx_lo (by norm_num)
    have h12 : ((1 / 2 : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ 4 := by
      rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
      have hsq : (1 : ℝ) ≤ (4 * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by norm_num),
          show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by simpa using hsq)
    rw [Real.mul_rpow (by norm_num) hX_pos.le] at hpow
    calc ‖airyExtremal (x : ℂ)‖ ≤ K_ext * (1 + |x|) ^ (-(3 / 2 : ℝ)) := hK_ext x
      _ ≤ K_ext * (((1 / 2 : ℝ)) ^ (-(3 / 2 : ℝ)) * X_j ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow hK_pos.le
      _ ≤ K_ext * (4 * X_j ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hX_pos.le _)) hK_pos.le
      _ = 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) := by ring
  let m1 : ℝ → ℝ := (Icc (a_j - r_j) (a_j + r_j)).indicator (fun _ => 500 * X_j ^ (-(1 / 2 : ℝ)))
  let m2_L2 : ℝ → ℝ := (Icc (a_j - |a_j| / 2) (a_j - r_j)).indicator
    (fun x => 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / (x - a_j) ^ 2)
  let m2_R2 : ℝ → ℝ := (Icc (a_j + r_j) (a_j + |a_j| / 2)).indicator
    (fun x => 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / (x - a_j) ^ 2)
  let m2_L1 : ℝ → ℝ := (Icc (a_j - |a_j| / 2) (a_j - r_j)).indicator
    (fun x => 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / (a_j - x))
  let m2_R1 : ℝ → ℝ := (Icc (a_j + r_j) (a_j + |a_j| / 2)).indicator
    (fun x => 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / (x - a_j))
  let m3 : ℝ → ℝ := fun x => 8 * X_j ^ (-1 : ℝ) * ‖airyExtremal (x : ℂ)‖
  have hm1_int : Integrable m1 :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hm2_L2_int : Integrable m2_L2 :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (ContinuousOn.integrableOn_Icc (continuousOn_const.div (by fun_prop) fun x hx =>
        pow_ne_zero 2 (by linarith only [hx.2, hr_j_pos])))
  have hm2_R2_int : Integrable m2_R2 :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (ContinuousOn.integrableOn_Icc (continuousOn_const.div (by fun_prop) fun x hx =>
        pow_ne_zero 2 (by linarith only [hx.1, hr_j_pos])))
  have hm2_L1_int : Integrable m2_L1 :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (ContinuousOn.integrableOn_Icc (continuousOn_const.div (by fun_prop) fun x hx =>
        by linarith only [hx.2, hr_j_pos]))
  have hm2_R1_int : Integrable m2_R1 :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (ContinuousOn.integrableOn_Icc (continuousOn_const.div (by fun_prop) fun x hx =>
        by linarith only [hx.1, hr_j_pos]))
  have hm3_int : Integrable m3 := airyExtremal_integrable.norm.const_mul _
  have hpt_2 : ∀ x : ℝ, ‖airyBasisH j (x : ℂ)‖ ≤ m1 x + m2_L2 x + m2_R2 x + m3 x := by
    intro x
    have hm1_nn : 0 ≤ m1 x := Set.indicator_nonneg (fun _ _ => by positivity) x
    have hm2L_nn : 0 ≤ m2_L2 x := Set.indicator_nonneg (fun _ _ => by positivity) x
    have hm2R_nn : 0 ≤ m2_R2 x := Set.indicator_nonneg (fun _ _ => by positivity) x
    have hm3_nn : 0 ≤ m3 x := by dsimp [m3]; positivity
    by_cases hnear : |x - a_j| ≤ r_j
    · have hmem : x ∈ Icc (a_j - r_j) (a_j + r_j) :=
        ⟨by linarith only [(abs_le.mp hnear).1], by linarith only [(abs_le.mp hnear).2]⟩
      have h1 := airyBasisH_near_real_le hj (hnear.trans hr_j_half)
      have hm1_eq : m1 x = 500 * X_j ^ (-(1 / 2 : ℝ)) := Set.indicator_of_mem hmem _
      linarith only [h1, hm1_eq, hm2L_nn, hm2R_nn, hm3_nn]
    · push Not at hnear
      have hne_j : x ≠ a_j := fun h => by
        rw [h, sub_self, abs_zero] at hnear; linarith only [hnear, hr_j_pos]
      have hId : ‖airyBasisH j (x : ℂ)‖ = ‖airyExtremal (x : ℂ)‖ / (x - a_j) ^ 2 := by
        have hm := congrArg norm (airyBasisH_mul hj (x : ℂ))
        rw [norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          sq_abs] at hm
        rw [eq_div_iff (sq_pos_of_ne_zero (sub_ne_zero.mpr hne_j)).ne', mul_comm]
        exact hm
      rw [hId]
      by_cases hmid : |x - a_j| ≤ |a_j| / 2
      · have hmem_mid : x ∈ Icc (a_j - |a_j| / 2) (a_j + |a_j| / 2) :=
          ⟨by linarith only [(abs_le.mp hmid).1], by linarith only [(abs_le.mp hmid).2]⟩
        have hbd := div_le_div_of_nonneg_right (hmid_ext x hmem_mid) (sq_nonneg (x - a_j))
        rcases lt_or_gt_of_ne hne_j with hlt_x | hgt_x
        · have hx_sub : x - a_j < -r_j := by
            rw [abs_of_neg (by linarith only [hlt_x])] at hnear; linarith only [hnear]
          have hmem_L : x ∈ Icc (a_j - |a_j| / 2) (a_j - r_j) :=
            ⟨hmem_mid.1, by linarith only [hx_sub]⟩
          have hm_eq : m2_L2 x = 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / (x - a_j) ^ 2 :=
            Set.indicator_of_mem hmem_L _
          linarith only [hbd, hm_eq, hm1_nn, hm2R_nn, hm3_nn]
        · have hx_sub : r_j < x - a_j := by
            rw [abs_of_pos (by linarith only [hgt_x])] at hnear; exact hnear
          have hmem_R : x ∈ Icc (a_j + r_j) (a_j + |a_j| / 2) :=
            ⟨by linarith only [hx_sub], hmem_mid.2⟩
          have hm_eq : m2_R2 x = 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / (x - a_j) ^ 2 :=
            Set.indicator_of_mem hmem_R _
          linarith only [hbd, hm_eq, hm1_nn, hm2L_nn, hm3_nn]
      · push Not at hmid
        have hden : (3 / 8 : ℝ) * X_j ≤ |x - a_j| := by linarith only [hmid, hX_le_aj]
        have hden_sq : (1 / 8 : ℝ) * X_j ≤ (x - a_j) ^ 2 := by
          have h1 : ((3 / 8 : ℝ) * X_j) ^ 2 ≤ |x - a_j| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hden 2
          rw [sq_abs] at h1
          nlinarith only [h1, hX_ge5]
        have h3_bd : ‖airyExtremal (x : ℂ)‖ / (x - a_j) ^ 2 ≤ m3 x := by
          dsimp [m3]
          rw [div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne_j)), Real.rpow_neg_one]
          have hmul := mul_le_mul_of_nonneg_left hden_sq
            (show 0 ≤ 8 * X_j⁻¹ * ‖airyExtremal (x : ℂ)‖ by positivity)
          have hsimp : 8 * X_j⁻¹ * ‖airyExtremal (x : ℂ)‖ * ((1 / 8 : ℝ) * X_j) =
              ‖airyExtremal (x : ℂ)‖ := by field_simp [hX_pos.ne']
          linarith only [hmul, hsimp]
        linarith only [h3_bd, hm1_nn, hm2L_nn, hm2R_nn]
  have hpt_1 : ∀ x : ℝ,
      ‖((x : ℂ) - (airyZero j : ℂ)) * airyBasisH j (x : ℂ)‖ ≤
        m1 x + m2_L1 x + m2_R1 x + m3 x := by
    intro x
    have hm1_nn : 0 ≤ m1 x := Set.indicator_nonneg (fun _ _ => by positivity) x
    have hm2L_nn : 0 ≤ m2_L1 x :=
      Set.indicator_nonneg (fun u hu => div_nonneg (by positivity) (by linarith only [hu.2, hr_j_pos])) x
    have hm2R_nn : 0 ≤ m2_R1 x :=
      Set.indicator_nonneg (fun u hu => div_nonneg (by positivity) (by linarith only [hu.1, hr_j_pos])) x
    have hm3_nn : 0 ≤ m3 x := by dsimp [m3]; positivity
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases hnear : |x - a_j| ≤ r_j
    · have hmem : x ∈ Icc (a_j - r_j) (a_j + r_j) :=
        ⟨by linarith only [(abs_le.mp hnear).1], by linarith only [(abs_le.mp hnear).2]⟩
      have h1 := airyBasisH_near_real_le hj (hnear.trans hr_j_half)
      have hprod : |x - a_j| * ‖airyBasisH j (x : ℂ)‖ ≤ 500 * X_j ^ (-(1 / 2 : ℝ)) := by
        calc |x - a_j| * ‖airyBasisH j (x : ℂ)‖
            ≤ (1 / 2 : ℝ) * (500 * X_j ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul (hnear.trans hr_j_half) h1 (norm_nonneg _) (by norm_num)
          _ ≤ 500 * X_j ^ (-(1 / 2 : ℝ)) := by
              have : 0 ≤ X_j ^ (-(1 / 2 : ℝ)) := by positivity
              linarith only [this]
      have hm1_eq : m1 x = 500 * X_j ^ (-(1 / 2 : ℝ)) := Set.indicator_of_mem hmem _
      linarith only [hprod, hm1_eq, hm2L_nn, hm2R_nn, hm3_nn]
    · push Not at hnear
      have hne_j : x ≠ a_j := fun h => by
        rw [h, sub_self, abs_zero] at hnear; linarith only [hnear, hr_j_pos]
      have hId : |x - a_j| * ‖airyBasisH j (x : ℂ)‖ = ‖airyExtremal (x : ℂ)‖ / |x - a_j| := by
        have hm := congrArg norm (airyBasisH_mul hj (x : ℂ))
        rw [norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hm
        rw [eq_div_iff (abs_pos.mpr (sub_ne_zero.mpr hne_j)).ne', ← hm]; ring
      rw [hId]
      by_cases hmid : |x - a_j| ≤ |a_j| / 2
      · have hmem_mid : x ∈ Icc (a_j - |a_j| / 2) (a_j + |a_j| / 2) :=
          ⟨by linarith only [(abs_le.mp hmid).1], by linarith only [(abs_le.mp hmid).2]⟩
        have hbd := div_le_div_of_nonneg_right (hmid_ext x hmem_mid) (abs_nonneg (x - a_j))
        rcases lt_or_gt_of_ne hne_j with hlt_x | hgt_x
        · have hx_sub : x - a_j < -r_j := by
            rw [abs_of_neg (by linarith only [hlt_x])] at hnear; linarith only [hnear]
          have hmem_L : x ∈ Icc (a_j - |a_j| / 2) (a_j - r_j) :=
            ⟨hmem_mid.1, by linarith only [hx_sub]⟩
          rw [abs_of_neg (by linarith only [hlt_x]), show -(x - a_j) = a_j - x by ring] at hbd ⊢
          have hm_eq : m2_L1 x = 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / (a_j - x) :=
            Set.indicator_of_mem hmem_L _
          linarith only [hbd, hm_eq, hm1_nn, hm2R_nn, hm3_nn]
        · have hx_sub : r_j < x - a_j := by
            rw [abs_of_pos (by linarith only [hgt_x])] at hnear; exact hnear
          have hmem_R : x ∈ Icc (a_j + r_j) (a_j + |a_j| / 2) :=
            ⟨by linarith only [hx_sub], hmem_mid.2⟩
          rw [abs_of_pos (by linarith only [hgt_x])] at hbd ⊢
          have hm_eq : m2_R1 x = 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / (x - a_j) :=
            Set.indicator_of_mem hmem_R _
          linarith only [hbd, hm_eq, hm1_nn, hm2L_nn, hm3_nn]
      · push Not at hmid
        have hden : (3 / 8 : ℝ) * X_j ≤ |x - a_j| := by linarith only [hmid, hX_le_aj]
        have h3_bd : ‖airyExtremal (x : ℂ)‖ / |x - a_j| ≤ m3 x := by
          dsimp [m3]
          rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne_j)), Real.rpow_neg_one]
          have hmul := mul_le_mul_of_nonneg_left hden
            (show 0 ≤ 8 * X_j⁻¹ * ‖airyExtremal (x : ℂ)‖ by positivity)
          have hsimp : 8 * X_j⁻¹ * ‖airyExtremal (x : ℂ)‖ * ((3 / 8 : ℝ) * X_j) =
              3 * ‖airyExtremal (x : ℂ)‖ := by field_simp [hX_pos.ne']
          linarith only [hmul, hsimp, norm_nonneg (airyExtremal (x : ℂ))]
        linarith only [h3_bd, hm1_nn, hm2L_nn, hm2R_nn]
  have hint_H : Integrable (fun x : ℝ => airyBasisH j (x : ℂ)) :=
    Integrable.mono' (((hm1_int.add hm2_L2_int).add hm2_R2_int).add hm3_int)
      ((differentiable_airyBasisH j).continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (Eventually.of_forall hpt_2)
  have hint_H1 : Integrable (fun x : ℝ => ((x : ℂ) - (airyZero j : ℂ)) * airyBasisH j (x : ℂ)) :=
    Integrable.mono' (((hm1_int.add hm2_L1_int).add hm2_R1_int).add hm3_int)
      ((((continuous_id.comp Complex.continuous_ofReal).sub continuous_const).mul
        ((differentiable_airyBasisH j).continuous.comp Complex.continuous_ofReal))).aestronglyMeasurable
      (Eventually.of_forall hpt_1)
  have hint_m1_eq : ∫ x : ℝ, m1 x = 500 * X_j ^ (-1 : ℝ) := by
    dsimp [m1]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith only [hr_j_pos])]
    have : a_j + r_j - (a_j - r_j) = X_j ^ (-(1 / 2 : ℝ)) := by dsimp [r_j]; ring
    rw [this]
    have hpow : X_j ^ (-(1 / 2 : ℝ)) * (500 * X_j ^ (-(1 / 2 : ℝ))) = 500 * X_j ^ (-1 : ℝ) := by
      calc X_j ^ (-(1 / 2 : ℝ)) * (500 * X_j ^ (-(1 / 2 : ℝ)))
          = 500 * (X_j ^ (-(1 / 2 : ℝ)) * X_j ^ (-(1 / 2 : ℝ))) := by ring
        _ = 500 * X_j ^ (-1 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    exact hpow
  have hint_m3_eq : ∫ x : ℝ, m3 x = 8 * I_ext * X_j ^ (-1 : ℝ) := by
    dsimp [m3, I_ext]; rw [integral_const_mul]; ring
  have hr_inv_eval : 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / r_j = 8 * K_ext * X_j ^ (-1 : ℝ) := by
    rw [div_eq_iff hr_j_pos.ne']
    dsimp [r_j]
    have hpow : X_j ^ (-1 : ℝ) * X_j ^ (-(1 / 2 : ℝ)) = X_j ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    calc 4 * K_ext * X_j ^ (-(3 / 2 : ℝ))
        = 4 * K_ext * (X_j ^ (-1 : ℝ) * X_j ^ (-(1 / 2 : ℝ))) := by rw [hpow]
      _ = 8 * K_ext * X_j ^ (-1 : ℝ) * (1 / 2 * X_j ^ (-(1 / 2 : ℝ))) := by ring
  have hint_m2_R2_le : ∫ x : ℝ, m2_R2 x ≤ 8 * K_ext * X_j ^ (-1 : ℝ) := by
    dsimp [m2_R2]
    rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith only [hr_j_lt_aj2])]
    have hder : ∀ x ∈ Set.uIcc (a_j + r_j) (a_j + |a_j| / 2),
        HasDerivAt (fun u : ℝ => -(4 * K_ext * X_j ^ (-(3 / 2 : ℝ))) / (u - a_j))
          (4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / (x - a_j) ^ 2) x := fun x hx => by
      rw [Set.uIcc_of_le (by linarith only [hr_j_lt_aj2])] at hx
      have hne : x - a_j ≠ 0 := by linarith only [hx.1, hr_j_pos]
      refine (((hasDerivAt_id' x).sub_const a_j).inv hne |>.const_mul
        (-(4 * K_ext * X_j ^ (-(3 / 2 : ℝ))))).congr_deriv ?_
      field_simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((continuousOn_const.div (by fun_prop) fun x hx => by
        rw [Set.uIcc_of_le (by linarith only [hr_j_lt_aj2])] at hx
        exact pow_ne_zero 2 (by linarith only [hx.1, hr_j_pos])).intervalIntegrable)]
    simp only [add_sub_cancel_left]
    have hneg_term : -(4 * K_ext * X_j ^ (-(3 / 2 : ℝ))) / (|a_j| / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hK_pos, Real.rpow_pos_of_pos hX_pos (-(3 / 2 : ℝ))])
        (by positivity)
    have hrew : -(4 * K_ext * X_j ^ (-(3 / 2 : ℝ))) / (|a_j| / 2) -
          -(4 * K_ext * X_j ^ (-(3 / 2 : ℝ))) / r_j =
        (-(4 * K_ext * X_j ^ (-(3 / 2 : ℝ))) / (|a_j| / 2)) +
          (4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / r_j) := by ring
    linarith only [hneg_term, hrew, hr_inv_eval]
  have hint_m2_L2_le : ∫ x : ℝ, m2_L2 x ≤ 8 * K_ext * X_j ^ (-1 : ℝ) := by
    dsimp [m2_L2]
    rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith only [hr_j_lt_aj2])]
    have hder : ∀ x ∈ Set.uIcc (a_j - |a_j| / 2) (a_j - r_j),
        HasDerivAt (fun u : ℝ => -(4 * K_ext * X_j ^ (-(3 / 2 : ℝ))) / (u - a_j))
          (4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / (x - a_j) ^ 2) x := fun x hx => by
      rw [Set.uIcc_of_le (by linarith only [hr_j_lt_aj2])] at hx
      have hne : x - a_j ≠ 0 := by linarith only [hx.2, hr_j_pos]
      refine (((hasDerivAt_id' x).sub_const a_j).inv hne |>.const_mul
        (-(4 * K_ext * X_j ^ (-(3 / 2 : ℝ))))).congr_deriv ?_
      field_simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((continuousOn_const.div (by fun_prop) fun x hx => by
        rw [Set.uIcc_of_le (by linarith only [hr_j_lt_aj2])] at hx
        exact pow_ne_zero 2 (by linarith only [hx.2, hr_j_pos])).intervalIntegrable)]
    rw [show a_j - r_j - a_j = -r_j by ring, show a_j - |a_j| / 2 - a_j = -(|a_j| / 2) by ring]
    have hnn : 0 ≤ 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / (|a_j| / 2) :=
      div_nonneg (by positivity) (by positivity)
    have hrew : -(4 * K_ext * X_j ^ (-(3 / 2 : ℝ))) / -r_j -
          -(4 * K_ext * X_j ^ (-(3 / 2 : ℝ))) / -(|a_j| / 2) =
        (4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / r_j) -
          (4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / (|a_j| / 2)) := by ring
    linarith only [hnn, hrew, hr_inv_eval]
  have hlog_bd : Real.log (|a_j| / 2) - Real.log r_j ≤ 3 * X_j ^ (1 / 2 : ℝ) := by
    have haj2_pos : 0 < |a_j| / 2 := by linarith only [hr_j_pos, hr_j_lt_aj2]
    rw [← Real.log_div haj2_pos.ne' hr_j_pos.ne']
    set u : ℝ := (|a_j| / 2) / r_j
    have hu_pos : 0 < u := div_pos haj2_pos hr_j_pos
    have hu_le : u ≤ X_j ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hr_j_pos]
      dsimp [r_j]
      have hpow : X_j ^ (3 / 2 : ℝ) * X_j ^ (-(1 / 2 : ℝ)) = X_j := by
        rw [← Real.rpow_add hX_pos]; norm_num
      have haj_le_X : |a_j| ≤ X_j := by dsimp [X_j]; linarith only []
      calc |a_j| / 2 ≤ X_j / 2 := by linarith only [haj_le_X]
        _ = (X_j ^ (3 / 2 : ℝ) * X_j ^ (-(1 / 2 : ℝ))) / 2 := by rw [hpow]
        _ = X_j ^ (3 / 2 : ℝ) * (1 / 2 * X_j ^ (-(1 / 2 : ℝ))) := by ring
    have hlog_u : Real.log u ≤ 3 * u ^ (1 / 3 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (1 / 3 : ℝ))
      rw [Real.log_rpow hu_pos] at h
      linarith only [h, Real.rpow_nonneg hu_pos.le (1 / 3 : ℝ)]
    have hu_pow : u ^ (1 / 3 : ℝ) ≤ X_j ^ (1 / 2 : ℝ) := by
      calc u ^ (1 / 3 : ℝ) ≤ (X_j ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hu_pos.le hu_le (by norm_num)
        _ = X_j ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hX_pos.le]; norm_num
    linarith only [hlog_u, hu_pow]
  have hlog_prod : 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) * (Real.log (|a_j| / 2) - Real.log r_j) ≤
      12 * K_ext * X_j ^ (-1 : ℝ) := by
    have hpow : X_j ^ (-(3 / 2 : ℝ)) * X_j ^ (1 / 2 : ℝ) = X_j ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    calc 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) * (Real.log (|a_j| / 2) - Real.log r_j)
        ≤ 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) * (3 * X_j ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_bd (by positivity)
      _ = 12 * K_ext * (X_j ^ (-(3 / 2 : ℝ)) * X_j ^ (1 / 2 : ℝ)) := by ring
      _ = 12 * K_ext * X_j ^ (-1 : ℝ) := by rw [hpow]
  have hint_m2_R1_le : ∫ x : ℝ, m2_R1 x ≤ 12 * K_ext * X_j ^ (-1 : ℝ) := by
    dsimp [m2_R1]
    rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith only [hr_j_lt_aj2])]
    have hder : ∀ x ∈ Set.uIcc (a_j + r_j) (a_j + |a_j| / 2),
        HasDerivAt (fun u : ℝ => 4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) * Real.log (u - a_j))
          (4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / (x - a_j)) x := fun x hx => by
      rw [Set.uIcc_of_le (by linarith only [hr_j_lt_aj2])] at hx
      refine ((((hasDerivAt_id' x).sub_const a_j).log (by linarith only [hx.1, hr_j_pos])).const_mul
        (4 * K_ext * X_j ^ (-(3 / 2 : ℝ)))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((continuousOn_const.div (by fun_prop) fun x hx => by
        rw [Set.uIcc_of_le (by linarith only [hr_j_lt_aj2])] at hx
        exact by linarith only [hx.1, hr_j_pos]).intervalIntegrable)]
    simp only [add_sub_cancel_left]; rw [← mul_sub]; exact hlog_prod
  have hint_m2_L1_le : ∫ x : ℝ, m2_L1 x ≤ 12 * K_ext * X_j ^ (-1 : ℝ) := by
    dsimp [m2_L1]
    rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith only [hr_j_lt_aj2])]
    have hder : ∀ x ∈ Set.uIcc (a_j - |a_j| / 2) (a_j - r_j),
        HasDerivAt (fun u : ℝ => -(4 * K_ext * X_j ^ (-(3 / 2 : ℝ))) * Real.log (a_j - u))
          (4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) / (a_j - x)) x := fun x hx => by
      rw [Set.uIcc_of_le (by linarith only [hr_j_lt_aj2])] at hx
      have hd_sub : HasDerivAt (fun u : ℝ => a_j - u) (-1) x :=
        (hasDerivAt_id' x).const_sub a_j
      refine ((hd_sub.log (by linarith only [hx.2, hr_j_pos])).const_mul
        (-(4 * K_ext * X_j ^ (-(3 / 2 : ℝ))))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((continuousOn_const.div (by fun_prop) fun x hx => by
        rw [Set.uIcc_of_le (by linarith only [hr_j_lt_aj2])] at hx
        exact by linarith only [hx.2, hr_j_pos]).intervalIntegrable)]
    rw [show a_j - (a_j - r_j) = r_j by ring, show a_j - (a_j - |a_j| / 2) = |a_j| / 2 by ring,
      show -(4 * K_ext * X_j ^ (-(3 / 2 : ℝ))) * Real.log r_j -
        -(4 * K_ext * X_j ^ (-(3 / 2 : ℝ))) * Real.log (|a_j| / 2) =
        4 * K_ext * X_j ^ (-(3 / 2 : ℝ)) * (Real.log (|a_j| / 2) - Real.log r_j) by ring]
    exact hlog_prod
  refine ⟨hint_H, hint_H1, ?_, ?_⟩
  · have hmono := integral_mono hint_H.norm
      (((hm1_int.add hm2_L2_int).add hm2_R2_int).add hm3_int) hpt_2
    change (∫ x : ℝ, ‖airyBasisH j (x : ℂ)‖) ≤
      ∫ x : ℝ, (((m1 x + m2_L2 x) + m2_R2 x) + m3 x) at hmono
    have hsum_eq : (∫ x : ℝ, (((m1 x + m2_L2 x) + m2_R2 x) + m3 x)) =
        ((∫ x : ℝ, m1 x) + (∫ x : ℝ, m2_L2 x) + (∫ x : ℝ, m2_R2 x)) + (∫ x : ℝ, m3 x) := by
      have h12 : Integrable (fun x => m1 x + m2_L2 x) := hm1_int.add hm2_L2_int
      have h123 : Integrable (fun x => (m1 x + m2_L2 x) + m2_R2 x) := h12.add hm2_R2_int
      rw [integral_add h123 hm3_int, integral_add h12 hm2_R2_int, integral_add hm1_int hm2_L2_int]
    rw [hsum_eq, hint_m1_eq, hint_m3_eq] at hmono
    have hX_inv_nn : 0 ≤ X_j ^ (-1 : ℝ) := Real.rpow_nonneg hX_pos.le _
    dsimp [B_L1]
    nlinarith only [hmono, hint_m2_L2_le, hint_m2_R2_le, hI_b1_nn, hK_pos, hX_inv_nn]
  · have hmono := integral_mono hint_H1.norm
      (((hm1_int.add hm2_L1_int).add hm2_R1_int).add hm3_int) hpt_1
    change (∫ x : ℝ, ‖((x : ℂ) - (airyZero j : ℂ)) * airyBasisH j (x : ℂ)‖) ≤
      ∫ x : ℝ, (((m1 x + m2_L1 x) + m2_R1 x) + m3 x) at hmono
    have hsum_eq : (∫ x : ℝ, (((m1 x + m2_L1 x) + m2_R1 x) + m3 x)) =
        ((∫ x : ℝ, m1 x) + (∫ x : ℝ, m2_L1 x) + (∫ x : ℝ, m2_R1 x)) + (∫ x : ℝ, m3 x) := by
      have h12 : Integrable (fun x => m1 x + m2_L1 x) := hm1_int.add hm2_L1_int
      have h123 : Integrable (fun x => (m1 x + m2_L1 x) + m2_R1 x) := h12.add hm2_R1_int
      rw [integral_add h123 hm3_int, integral_add h12 hm2_R1_int, integral_add hm1_int hm2_L1_int]
    rw [hsum_eq, hint_m1_eq, hint_m3_eq] at hmono
    have hX_inv_nn : 0 ≤ X_j ^ (-1 : ℝ) := Real.rpow_nonneg hX_pos.le _
    dsimp [B_L1]
    nlinarith only [hmono, hint_m2_L1_le, hint_m2_R1_le, hI_b1_nn, hK_pos, hX_inv_nn]

/-- **Compact-disc `sup` basis bounds `(146)` and `(148)`** (`TE.0'`, `teb:SR`). -/
lemma airyBasis_sup_bounds {M : ℝ} (hM : 1 ≤ M) :
    ∃ B_M : ℝ, 0 < B_M ∧
      (∀ z ∈ closedBall (0 : ℂ) M, ‖airyBasis1 z‖ ≤ B_M) ∧
      ∀ j : ℕ, 2 ≤ j → ∀ z ∈ closedBall (0 : ℂ) M,
        ‖airyBasisH j z‖ ≤ B_M * (1 + |airyZero j|) ^ (-1 : ℝ) ∧
        ‖(z - (airyZero j : ℂ)) * airyBasisH j z‖ ≤ B_M * (1 + |airyZero j|) ^ (-1 : ℝ) := by
  obtain ⟨S_b1, hS_b1⟩ := (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn
    differentiable_airyBasis1.continuous.continuousOn
  obtain ⟨S_ext, hS_ext⟩ := (isCompact_closedBall (0 : ℂ) (5 * M + 2)).exists_bound_of_continuousOn
    differentiable_airyExtremal.continuous.continuousOn
  set S₀ : ℝ := max (max S_b1 0) (max S_ext 0) + 1
  have hS₀_pos : 0 < S₀ := by dsimp [S₀]; positivity
  set B_M : ℝ := (8 + 2 * M) * S₀
  refine ⟨B_M, by dsimp [B_M]; positivity, fun z hz => ?_, fun j hj z hz => ?_⟩
  · have h1 := (hS_b1 z hz).trans (le_max_left S_b1 0)
    have h2 : max S_b1 0 ≤ S₀ := by dsimp [S₀]; linarith only [le_max_left (max S_b1 0) (max S_ext 0)]
    dsimp [B_M]; nlinarith only [h1, h2, hM, hS₀_pos]
  · have hr2 : 2 < airyZeroRoot j := two_lt_airyZeroRoot hj
    have haj_lt : airyZero j < -4 := by rw [airyZero_eq_neg_root_sq j]; nlinarith only [hr2]
    set a_j : ℝ := airyZero j
    have habs_j : |a_j| = -a_j := abs_of_neg (by dsimp [a_j]; linarith only [haj_lt])
    set X_j : ℝ := 1 + |a_j|
    have hX_ge5 : 5 ≤ X_j := by dsimp [X_j]; rw [habs_j]; dsimp [a_j]; linarith only [haj_lt]
    have hX_pos : 0 < X_j := by linarith only [hX_ge5]
    have hX_le_aj : (3 / 4 : ℝ) * X_j ≤ |a_j| := by
      dsimp [X_j]; rw [habs_j]; dsimp [a_j]; linarith only [haj_lt]
    have hz_norm : ‖z‖ ≤ M := mem_closedBall_zero_iff.mp hz
    have hS_ext_le : ∀ w ∈ closedBall (0 : ℂ) (5 * M + 2), ‖airyExtremal w‖ ≤ S₀ := fun w hw => by
      have h1 := (hS_ext w hw).trans (le_max_left S_ext 0)
      dsimp [S₀]; linarith only [h1, le_max_right (max S_b1 0) (max S_ext 0)]
    by_cases hfar : 2 * M ≤ |a_j|
    · have hdist : (3 / 8 : ℝ) * X_j ≤ ‖z - (a_j : ℂ)‖ := by
        have htri := norm_sub_norm_le (a_j : ℂ) z
        rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at htri
        linarith only [htri, hz_norm, hfar, hX_le_aj]
      have hdist_ge1 : 1 ≤ ‖z - (a_j : ℂ)‖ := by linarith only [hdist, hX_ge5]
      have hz_5M : z ∈ closedBall (0 : ℂ) (5 * M + 2) :=
        closedBall_subset_closedBall (by linarith only [hM]) hz
      have hext_z : ‖airyExtremal z‖ ≤ S₀ := hS_ext_le z hz_5M
      have hm := congrArg norm (airyBasisH_mul hj z)
      rw [norm_mul, norm_pow] at hm
      have h1_bd : ‖(z - (a_j : ℂ)) * airyBasisH j z‖ ≤ B_M * X_j ^ (-1 : ℝ) := by
        rw [norm_mul]
        have hmul_id : ‖z - (a_j : ℂ)‖ * (‖z - (a_j : ℂ)‖ * ‖airyBasisH j z‖) =
            ‖airyExtremal z‖ := by rw [← hm]; ring
        have hle1 : ((3 / 8 : ℝ) * X_j) * (‖z - (a_j : ℂ)‖ * ‖airyBasisH j z‖) ≤ S₀ :=
          (mul_le_mul_of_nonneg_right hdist (by positivity)).trans (hmul_id ▸ hext_z)
        rw [mul_comm, ← le_div_iff₀ (by positivity)] at hle1
        rw [Real.rpow_neg_one]
        refine hle1.trans ?_
        rw [show S₀ / ((3 / 8 : ℝ) * X_j) = ((8 / 3 : ℝ) * S₀) * X_j⁻¹ by
          field_simp [hX_pos.ne'] ]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp [B_M]; nlinarith only [hM, hS₀_pos]
      have h2_bd : ‖airyBasisH j z‖ ≤ B_M * X_j ^ (-1 : ℝ) := by
        refine le_trans ?_ h1_bd
        rw [norm_mul]
        nlinarith only [hdist_ge1, norm_nonneg (airyBasisH j z)]
      exact ⟨h2_bd, h1_bd⟩
    · push Not at hfar
      set R_m : ℝ := 3 * M + 1
      have hRm_pos : 0 < R_m := by dsimp [R_m]; positivity
      have hRm_ge1 : 1 ≤ R_m := by dsimp [R_m]; linarith only [hM]
      have hz_cl : z ∈ closure (ball (a_j : ℂ) R_m) := by
        rw [closure_ball (a_j : ℂ) hRm_pos.ne', mem_closedBall, dist_eq_norm]
        calc ‖z - (a_j : ℂ)‖ ≤ ‖z‖ + ‖(a_j : ℂ)‖ := norm_sub_le _ _
          _ ≤ M + 2 * M := by
              rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hz_norm, hfar.le]
          _ ≤ R_m := by dsimp [R_m]; linarith only []
      have hsph_sub : ∀ w : ℂ, ‖w - (a_j : ℂ)‖ = R_m → w ∈ closedBall (0 : ℂ) (5 * M + 2) := by
        intro w hw
        rw [mem_closedBall_zero_iff]
        calc ‖w‖ = ‖(w - (a_j : ℂ)) + (a_j : ℂ)‖ := by ring_nf
          _ ≤ ‖w - (a_j : ℂ)‖ + ‖(a_j : ℂ)‖ := norm_add_le _ _
          _ ≤ R_m + 2 * M := by rw [hw, Complex.norm_real, Real.norm_eq_abs]; linarith only [hfar.le]
          _ ≤ 5 * M + 2 := by dsimp [R_m]; linarith only []
      have hmax2 : ‖airyBasisH j z‖ ≤ S₀ := by
        refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
          (differentiable_airyBasisH j).diffContOnCl (fun w hw => ?_) hz_cl
        rw [frontier_ball (a_j : ℂ) hRm_pos.ne', mem_sphere, dist_eq_norm] at hw
        have hm := congrArg norm (airyBasisH_mul hj w)
        rw [norm_mul, norm_pow, hw] at hm
        have h1 : 1 * ‖airyBasisH j w‖ ≤ R_m ^ 2 * ‖airyBasisH j w‖ :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hRm_ge1]) (norm_nonneg _)
        have h2 := hS_ext_le w (hsph_sub w hw)
        linarith only [h1, hm, h2]
      have hmax1 : ‖(z - (a_j : ℂ)) * airyBasisH j z‖ ≤ S₀ := by
        refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
          (((differentiable_id.sub (differentiable_const _)).mul
            (differentiable_airyBasisH j))).diffContOnCl (fun w hw => ?_) hz_cl
        rw [frontier_ball (a_j : ℂ) hRm_pos.ne', mem_sphere, dist_eq_norm] at hw
        have hm := congrArg norm (airyBasisH_mul hj w)
        rw [norm_mul, norm_pow, hw] at hm
        have h1 : 1 * (R_m * ‖airyBasisH j w‖) ≤ R_m * (R_m * ‖airyBasisH j w‖) :=
          mul_le_mul_of_nonneg_right hRm_ge1 (by positivity)
        have h2 : R_m * (R_m * ‖airyBasisH j w‖) = ‖airyExtremal w‖ := by rw [← hm]; ring
        have h3 := hS_ext_le w (hsph_sub w hw)
        change ‖(w - (a_j : ℂ)) * airyBasisH j w‖ ≤ S₀
        rw [norm_mul, hw]
        linarith only [h1, h2, h3]
      have hS₀_le_BM : S₀ ≤ B_M * X_j ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, le_mul_inv_iff₀ hX_pos]
        have hX_ub : X_j ≤ 8 + 2 * M := by dsimp [X_j]; linarith only [hfar.le]
        dsimp [B_M]
        nlinarith only [hX_ub, hS₀_pos]
      exact ⟨hmax2.trans hS₀_le_BM, hmax1.trans hS₀_le_BM⟩

private lemma integrable_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Principal-part sum bounds `(teb:SR)`** (`CFT/common/two_edge_bootstrap.tex`, eq. `(150)`):
both `∫_ℝ ‖S_R(x)‖ dx` (with constant independent of `M`) and `sup_{closedBall 0 M} ‖S_R‖` (`M ≥ 1`)
are controlled by `‖F(a₁)‖ + ∑_{j=2}^N ((1 + |a_j|)^{-1/2} ‖F'(a_j)‖ + ‖F(a_j)‖)`. -/
theorem quantPrincipalSum_bounds :
    (∃ C_L1 : ℝ, 0 < C_L1 ∧
      ∀ (F : ℂ → ℂ) (N : ℕ),
        Integrable (fun x : ℝ => quantPrincipalSum F N (x : ℂ)) ∧
        (∫ x : ℝ, ‖quantPrincipalSum F N (x : ℂ)‖) ≤
          C_L1 * (‖F (airyZero 1 : ℂ)‖ +
            ∑ j ∈ Finset.Icc 2 N,
              ((1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ +
                ‖F (airyZero j : ℂ)‖))) ∧
    (∀ {M : ℝ}, 1 ≤ M →
      ∃ C_M : ℝ, 0 < C_M ∧
        ∀ (F : ℂ → ℂ) (N : ℕ) {z : ℂ}, z ∈ closedBall (0 : ℂ) M →
          ‖quantPrincipalSum F N z‖ ≤
            C_M * (‖F (airyZero 1 : ℂ)‖ +
              ∑ j ∈ Finset.Icc 2 N,
                ((1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ +
                  ‖F (airyZero j : ℂ)‖))) := by
  have hpi_pos : 0 < π := Real.pi_pos
  have hc11_bd : ∀ F : ℂ → ℂ,
      ‖quantCoeffC11 F‖ ≤ 36 * π ^ 2 * ‖F (airyZero 1 : ℂ)‖ := fun F => by
    unfold quantCoeffC11
    rw [airyExtremal_deriv_a1, ← deriv_airyAiC_ofReal, div_eq_mul_inv, inv_neg, norm_mul, norm_neg]
    have hle := airyZero_inv_deriv_sq_le 1
    have hrpow : (1 + (-airyZero 1)) ^ (-(1 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [airyZero_neg 1]) (by norm_num)
    have hinv : ‖((deriv airyAiC (airyZero 1 : ℂ)) ^ 2)⁻¹‖ ≤ 36 * π ^ 2 :=
      hle.trans (by nlinarith only [hrpow, sq_pos_of_pos hpi_pos])
    nlinarith only [hinv, norm_nonneg (F (airyZero 1 : ℂ))]
  have hc_band_bd : ∀ (F : ℂ → ℂ) {j : ℕ}, 2 ≤ j →
      ‖quantCoeffC2 F j‖ ≤ 36 * π ^ 2 * (1 + |airyZero j|) ^ (1 / 2 : ℝ) * ‖F (airyZero j : ℂ)‖ ∧
      ‖quantCoeffC1 F j‖ ≤ 36 * π ^ 2 * (1 + |airyZero j|) ^ (1 / 2 : ℝ) *
        (‖deriv F (airyZero j : ℂ)‖ + ‖F (airyZero j : ℂ)‖) := by
    intro F j hj
    have ha1 := airyZero_one
    have hr2 : 2 < airyZeroRoot j := two_lt_airyZeroRoot hj
    have haj_lt : airyZero j < -4 := by rw [airyZero_eq_neg_root_sq j]; nlinarith only [hr2]
    have habs_j : |airyZero j| = -airyZero j := abs_of_neg (by linarith only [haj_lt])
    set X_j : ℝ := 1 + |airyZero j|
    have hX_pos : 0 < X_j := by dsimp [X_j]; positivity
    have hgap_ge1 : 1 ≤ airyZero 1 - airyZero j := by linarith only [ha1.1, haj_lt]
    have hgap_le_X : airyZero 1 - airyZero j ≤ X_j := by
      dsimp [X_j]; rw [habs_j]; linarith only [ha1.2]
    obtain ⟨hHj_eq, _, _⟩ := airyBasisH_eval_and_deriv hj
    have hHj_inv : ‖(airyBasisH j (airyZero j : ℂ))⁻¹‖ ≤ 36 * π ^ 2 * X_j ^ (1 / 2 : ℝ) := by
      have hcast : (((airyAi' (airyZero j)) ^ 2 / (airyZero 1 - airyZero j) : ℝ) : ℂ) =
          (deriv airyAiC (airyZero j : ℂ)) ^ 2 / ((airyZero 1 - airyZero j : ℝ) : ℂ) := by
        rw [deriv_airyAiC_ofReal]; push_cast; rfl
      rw [hHj_eq, hcast, inv_div, div_eq_inv_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith only [hgap_ge1])]
      have hle := airyZero_inv_deriv_sq_le j
      rw [← habs_j] at hle
      have hmul : ‖((deriv airyAiC (airyZero j : ℂ)) ^ 2)⁻¹‖ * (airyZero 1 - airyZero j) ≤
          (36 * π ^ 2 * X_j ^ (-(1 / 2) : ℝ)) * X_j :=
        mul_le_mul hle hgap_le_X (by linarith only [hgap_ge1]) (by positivity)
      have hpow : X_j ^ (-(1 / 2 : ℝ)) * X_j = X_j ^ (1 / 2 : ℝ) := by
        nth_rewrite 2 [← Real.rpow_one X_j]; rw [← Real.rpow_add hX_pos]; norm_num
      linarith only [hmul, show (36 * π ^ 2 * X_j ^ (-(1 / 2) : ℝ)) * X_j =
        36 * π ^ 2 * (X_j ^ (-(1 / 2 : ℝ)) * X_j) by ring,
        show 36 * π ^ 2 * (X_j ^ (-(1 / 2 : ℝ)) * X_j) = 36 * π ^ 2 * X_j ^ (1 / 2 : ℝ) by
          rw [hpow] ]
    have hc2 : ‖quantCoeffC2 F j‖ ≤ 36 * π ^ 2 * X_j ^ (1 / 2 : ℝ) * ‖F (airyZero j : ℂ)‖ := by
      unfold quantCoeffC2
      rw [div_eq_mul_inv, norm_mul]
      nlinarith only [hHj_inv, norm_nonneg (F (airyZero j : ℂ))]
    refine ⟨hc2, ?_⟩
    unfold quantCoeffC1
    have hsub := norm_sub_le (deriv F (airyZero j : ℂ) / airyBasisH j (airyZero j : ℂ))
      (quantCoeffC2 F j / ((airyZero 1 - airyZero j : ℝ) : ℂ))
    have h1 : ‖deriv F (airyZero j : ℂ) / airyBasisH j (airyZero j : ℂ)‖ ≤
        36 * π ^ 2 * X_j ^ (1 / 2 : ℝ) * ‖deriv F (airyZero j : ℂ)‖ := by
      rw [div_eq_mul_inv, norm_mul]
      nlinarith only [hHj_inv, norm_nonneg (deriv F (airyZero j : ℂ))]
    have h2 : ‖quantCoeffC2 F j / ((airyZero 1 - airyZero j : ℝ) : ℂ)‖ ≤ ‖quantCoeffC2 F j‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hgap_ge1]),
        div_le_iff₀ (by linarith only [hgap_ge1])]
      nlinarith only [hgap_ge1, norm_nonneg (quantCoeffC2 F j)]
    linarith only [hsub, h1, h2, hc2]
  have hterm_combine : ∀ (B : ℝ) (hB : 0 < B) (F : ℂ → ℂ) {j : ℕ} (hj : 2 ≤ j) {U₂ U₁ : ℝ},
      0 ≤ U₂ → 0 ≤ U₁ →
      U₂ ≤ B * (1 + |airyZero j|) ^ (-1 : ℝ) →
      U₁ ≤ B * (1 + |airyZero j|) ^ (-1 : ℝ) →
      ‖quantCoeffC2 F j‖ * U₂ + ‖quantCoeffC1 F j‖ * U₁ ≤
        (72 * π ^ 2 * B) *
          ((1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ +
            ‖F (airyZero j : ℂ)‖) := by
    intro B hB F j hj U₂ U₁ hU₂0 hU₁0 hU₂ hU₁
    set X_j : ℝ := 1 + |airyZero j|
    have hX_ge1 : 1 ≤ X_j := by dsimp [X_j]; linarith only [abs_nonneg (airyZero j)]
    have hX_pos : 0 < X_j := by linarith only [hX_ge1]
    have hX_mhalf_le1 : X_j ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hX_ge1 (by norm_num)
    have hpow : X_j ^ (1 / 2 : ℝ) * X_j ^ (-1 : ℝ) = X_j ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    obtain ⟨hc2, hc1⟩ := hc_band_bd F hj
    have hp2 : ‖quantCoeffC2 F j‖ * U₂ ≤ (36 * π ^ 2 * B) * ‖F (airyZero j : ℂ)‖ := by
      have h1 := mul_le_mul hc2 hU₂ hU₂0 (by positivity)
      have h2 : (36 * π ^ 2 * X_j ^ (1 / 2 : ℝ) * ‖F (airyZero j : ℂ)‖) * (B * X_j ^ (-1 : ℝ)) =
          (36 * π ^ 2 * B * ‖F (airyZero j : ℂ)‖) * X_j ^ (-(1 / 2 : ℝ)) := by
        rw [← hpow]; ring
      rw [h2] at h1
      exact h1.trans (by nlinarith only [hX_mhalf_le1, show 0 ≤ 36 * π ^ 2 * B * ‖F (airyZero j : ℂ)‖ by positivity])
    have hp1 : ‖quantCoeffC1 F j‖ * U₁ ≤
        (36 * π ^ 2 * B) * (X_j ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ + ‖F (airyZero j : ℂ)‖) := by
      have h1 := mul_le_mul hc1 hU₁ hU₁0 (by positivity)
      have h2 : (36 * π ^ 2 * X_j ^ (1 / 2 : ℝ) * (‖deriv F (airyZero j : ℂ)‖ + ‖F (airyZero j : ℂ)‖)) *
            (B * X_j ^ (-1 : ℝ)) =
          (36 * π ^ 2 * B) * (X_j ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖) +
            (36 * π ^ 2 * B * ‖F (airyZero j : ℂ)‖) * X_j ^ (-(1 / 2 : ℝ)) := by
        rw [← hpow]; ring
      rw [h2] at h1
      nlinarith only [h1, hX_mhalf_le1, show 0 ≤ 36 * π ^ 2 * B * ‖F (airyZero j : ℂ)‖ by positivity]
    have hnn_d : 0 ≤ (36 * π ^ 2 * B) * (X_j ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖) := by positivity
    linarith only [hp2, hp1, hnn_d]
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hB_pos, hint_b1, hI_b1, hband⟩ := airyBasis_L1_bounds
    refine ⟨72 * π ^ 2 * B, by positivity, fun F N => ?_⟩
    have hint_S : Integrable (fun x : ℝ => quantPrincipalSum F N (x : ℂ)) := by
      unfold quantPrincipalSum
      refine (hint_b1.const_mul _).add (integrable_finset_sum_complex _ _ fun j hj => ?_)
      obtain ⟨h1, h2, _, _⟩ := hband j (Finset.mem_Icc.mp hj).1
      exact (h1.const_mul _).add (h2.const_mul _)
    refine ⟨hint_S, ?_⟩
    let g_sum : ℕ → ℝ → ℝ := fun j x =>
      ‖quantCoeffC2 F j‖ * ‖airyBasisH j (x : ℂ)‖ +
        ‖quantCoeffC1 F j‖ * ‖((x : ℂ) - (airyZero j : ℂ)) * airyBasisH j (x : ℂ)‖
    have hg_int : ∀ j ∈ Finset.Icc 2 N, Integrable (g_sum j) := fun j hj => by
      obtain ⟨h1, h2, _, _⟩ := hband j (Finset.mem_Icc.mp hj).1
      exact (h1.norm.const_mul _).add (h2.norm.const_mul _)
    have hpt : ∀ x : ℝ, ‖quantPrincipalSum F N (x : ℂ)‖ ≤
        ‖quantCoeffC11 F‖ * ‖airyBasis1 (x : ℂ)‖ + ∑ j ∈ Finset.Icc 2 N, g_sum j x := fun x => by
      unfold quantPrincipalSum
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      exact (norm_add_le _ _).trans_eq (by dsimp only [g_sum]; rw [norm_mul, norm_mul])
    have hmono := integral_mono hint_S.norm
      ((hint_b1.norm.const_mul _).add (integrable_finset_sum_real _ _ hg_int)) hpt
    change (∫ x : ℝ, ‖quantPrincipalSum F N (x : ℂ)‖) ≤
      ∫ x : ℝ, (‖quantCoeffC11 F‖ * ‖airyBasis1 (x : ℂ)‖ + ∑ j ∈ Finset.Icc 2 N, g_sum j x) at hmono
    rw [integral_add (hint_b1.norm.const_mul _) (integrable_finset_sum_real _ _ hg_int),
      integral_const_mul, integral_finset_sum_real _ _ hg_int] at hmono
    have h1_bd : ‖quantCoeffC11 F‖ * ∫ x : ℝ, ‖airyBasis1 (x : ℂ)‖ ≤
        (72 * π ^ 2 * B) * ‖F (airyZero 1 : ℂ)‖ := by
      have hm := mul_le_mul (hc11_bd F) hI_b1 (integral_nonneg fun _ => norm_nonneg _) (by positivity)
      nlinarith only [hm, show 0 ≤ 36 * π ^ 2 * B * ‖F (airyZero 1 : ℂ)‖ by positivity]
    have hsum_bd : (∑ j ∈ Finset.Icc 2 N, ∫ x : ℝ, g_sum j x) ≤
        ∑ j ∈ Finset.Icc 2 N, (72 * π ^ 2 * B) *
          ((1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ + ‖F (airyZero j : ℂ)‖) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj2 := (Finset.mem_Icc.mp hj).1
      obtain ⟨h1, h2, hb1, hb2⟩ := hband j hj2
      dsimp only [g_sum]
      rw [integral_add (h1.norm.const_mul _) (h2.norm.const_mul _),
        integral_const_mul, integral_const_mul]
      exact hterm_combine B hB_pos F hj2 (integral_nonneg fun _ => norm_nonneg _)
        (integral_nonneg fun _ => norm_nonneg _) hb1 hb2
    rw [← Finset.mul_sum] at hsum_bd
    linarith only [hmono, h1_bd, hsum_bd]
  · intro M hM
    obtain ⟨B, hB_pos, hb1_sup, hband_sup⟩ := airyBasis_sup_bounds hM
    refine ⟨72 * π ^ 2 * B, by positivity, fun F N z hz => ?_⟩
    unfold quantPrincipalSum
    have htri : ‖quantCoeffC11 F * airyBasis1 z +
        ∑ j ∈ Finset.Icc 2 N, (quantCoeffC2 F j * airyBasisH j z +
          quantCoeffC1 F j * ((z - (airyZero j : ℂ)) * airyBasisH j z))‖ ≤
        ‖quantCoeffC11 F‖ * ‖airyBasis1 z‖ +
          ∑ j ∈ Finset.Icc 2 N, (‖quantCoeffC2 F j‖ * ‖airyBasisH j z‖ +
            ‖quantCoeffC1 F j‖ * ‖(z - (airyZero j : ℂ)) * airyBasisH j z‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
    have h1_bd : ‖quantCoeffC11 F‖ * ‖airyBasis1 z‖ ≤ (72 * π ^ 2 * B) * ‖F (airyZero 1 : ℂ)‖ := by
      have hm := mul_le_mul (hc11_bd F) (hb1_sup z hz) (norm_nonneg _) (by positivity)
      nlinarith only [hm, show 0 ≤ 36 * π ^ 2 * B * ‖F (airyZero 1 : ℂ)‖ by positivity]
    have hsum_bd : (∑ j ∈ Finset.Icc 2 N, (‖quantCoeffC2 F j‖ * ‖airyBasisH j z‖ +
          ‖quantCoeffC1 F j‖ * ‖(z - (airyZero j : ℂ)) * airyBasisH j z‖)) ≤
        ∑ j ∈ Finset.Icc 2 N, (72 * π ^ 2 * B) *
          ((1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ + ‖F (airyZero j : ℂ)‖) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj2 := (Finset.mem_Icc.mp hj).1
      obtain ⟨hb1, hb2⟩ := hband_sup j hj2 z hz
      exact hterm_combine B hB_pos F hj2 (norm_nonneg _) (norm_nonneg _) hb1 hb2
    rw [← Finset.mul_sum] at hsum_bd
    linarith only [htri, h1_bd, hsum_bd]

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.quantPrincipalSum_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quantPrincipalSum_bounds

end FormalResearch.ModularBootstrap.Rigidity
