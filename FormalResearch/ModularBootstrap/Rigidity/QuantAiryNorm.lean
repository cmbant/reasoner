module

public import FormalResearch.ModularBootstrap.Rigidity.QuantAiryDecomp

/-!
# Quantitative Airy Normalization and `L¹` / Compact `C^k` Rates (`TE.0'` normalization on `DensityHyp`)

Source: `CFT/common/two_edge_bootstrap.tex`, Proposition `TE.0'` (`teb:quant_c1_hb`), at `(P, Q) = (1, 0)`, `N = Ai`, `m₀ = 1`, `r_∞ = 0`, on `Blowup.DensityHyp`.

Integrates the decomposition (`airy_densityHyp_decomp`, `QuantAiryDecomp.lean`) over
`[-L, L]` (`L = (1/2) E^{-1/3}`) to pin `|a₀ - (2 L_*)⁻¹| ≤ C_a(C₀) E^{1/6}` and prove:
1. the global zero-extended `L¹(ℝ)` rate `∫_ℝ ‖1_{[-A², A²]} F - airyProfile‖ ≤ C_L1(C₀) E^{1/6}`
   and truncated real integral rate `|∫_{-A²}^{A²} Re F| ≤ C_L1(C₀) E^{1/6}`, with `(ε₀, C_L1)`
   depending **only on `C₀`**;
2. the compact `C¹` and `C^k` rates on `closedBall 0 R₁` (`1 ≤ R₁`), with `(ε₁, C_sup)` depending
   **only on `(C₀, R₁)`**.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special
open FormalResearch.ModularBootstrap.Blowup
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FiveTerm

/-- **Proposition `TE.0'` on `Blowup.DensityHyp`**
(`CFT/common/two_edge_bootstrap.tex`, `teb:quant_c1_hb`, at `m₀ = 1`, `N = Ai`,
`r_∞ = 0`):
for every `0 < C₀`, there exist `(ε₀, C_node, C_L1)` depending **only on `C₀`** and, for each
compact radius `1 ≤ R₁`, `(ε₁, C_sup)` depending **only on `(C₀, R₁)`** such that for every
`DensityHyp C₀ (A²) ς η_tr F uT` with `2 ≤ A`, `0 ≤ ς`, `0 ≤ d`, `0 ≤ η_tr`, `a₁ - d ≤ uT`, and
`E := quantAiryEps A ς d η_tr > 0`:
1. if `E ≤ ε₀`, then `‖F(a₁)‖ ≤ C_node * E`,
   `∫_ℝ ‖1_{[-A², A²]} F - airyProfile‖ ≤ C_L1 * E^{1/6}`, and
   `|∫_{-A²}^{A²} Re F| ≤ C_L1 * E^{1/6}`;
2. if `E ≤ ε₁`, then on `closedBall 0 R₁`:
   `‖F z - airyProfile z‖ ≤ C_sup * E^{1/6}`,
   `‖deriv F z - deriv airyProfile z‖ ≤ C_sup * E^{1/6}`, and
   `∀ k : ℕ, ‖iteratedDeriv k (F - airyProfile) z‖ ≤ k! * C_sup * E^{1/6}`. -/
theorem airy_densityHyp_rates {C₀ : ℝ} (hC0 : 0 < C₀) :
    ∃ (ε₀ C_node C_L1 : ℝ), 0 < ε₀ ∧ 0 < C_node ∧ 0 < C_L1 ∧
      (∀ {A ς d η_tr uT : ℝ} {F : ℂ → ℂ},
        2 ≤ A → 0 ≤ ς → 0 ≤ d → 0 ≤ η_tr →
        DensityHyp C₀ (A ^ 2) ς η_tr F uT →
        airyZero 1 - d ≤ uT →
        0 < quantAiryEps A ς d η_tr →
        quantAiryEps A ς d η_tr ≤ ε₀ →
        ‖F (airyZero 1 : ℂ)‖ ≤ C_node * quantAiryEps A ς d η_tr ∧
        (∫ x : ℝ,
          ‖(Icc (-(A ^ 2)) (A ^ 2)).indicator (fun t : ℝ => F (t : ℂ)) x -
            airyProfile (x : ℂ)‖) ≤
          C_L1 * (quantAiryEps A ς d η_tr) ^ (1 / 6 : ℝ) ∧
        |∫ x in (-(A ^ 2))..(A ^ 2), (F (x : ℂ)).re| ≤
          C_L1 * (quantAiryEps A ς d η_tr) ^ (1 / 6 : ℝ)) ∧
      (∀ {R₁ : ℝ}, 1 ≤ R₁ →
        ∃ (ε₁ C_sup : ℝ), 0 < ε₁ ∧ 0 < C_sup ∧
          ∀ {A ς d η_tr uT : ℝ} {F : ℂ → ℂ},
            2 ≤ A → 0 ≤ ς → 0 ≤ d → 0 ≤ η_tr →
            DensityHyp C₀ (A ^ 2) ς η_tr F uT →
            airyZero 1 - d ≤ uT →
            0 < quantAiryEps A ς d η_tr →
            quantAiryEps A ς d η_tr ≤ ε₁ →
            ∀ z ∈ closedBall (0 : ℂ) R₁,
              ‖F z - airyProfile z‖ ≤ C_sup * (quantAiryEps A ς d η_tr) ^ (1 / 6 : ℝ) ∧
              ‖deriv F z - deriv airyProfile z‖ ≤
                C_sup * (quantAiryEps A ς d η_tr) ^ (1 / 6 : ℝ) ∧
              ∀ k : ℕ, ‖iteratedDeriv k (fun w => F w - airyProfile w) z‖ ≤
                (k.factorial : ℝ) * C_sup * (quantAiryEps A ς d η_tr) ^ (1 / 6 : ℝ)) := by
  obtain ⟨ε_dec, C_circ, C_node, C_sum, C_neg,
    hε_dec_pos, hC_circ_pos, hC_node_pos, hC_sum_pos, hC_neg_pos, h_decomp⟩ :=
    airy_densityHyp_decomp hC0
  obtain ⟨⟨K_SL1, hK_SL1_pos, hS_L1⟩, hS_sup_all⟩ := quantPrincipalSum_bounds
  obtain ⟨K_tail, hK_tail_pos, h_tail_ext⟩ := airyExtremal_tail_norm_le
  obtain ⟨K_mom, hK_mom_pos, h_mom_ext⟩ := airyExtremal_moment_integral_le
  have hLStar_pos : 0 < LStar := LStar_pos
  obtain ⟨hext_mass, hext_neg⟩ := airyExtremal_mass_and_neg
  set w₀ : ℂ := (quantMidpoint : ℂ)
  set C_ER : ℝ := 200 * C_circ * K_mom
  have hC_ER_pos : 0 < C_ER := by dsimp [C_ER]; positivity
  set C_lo : ℝ :=
    C_neg + (1 + 6 * C₀ + 2 * LStar * C_neg + K_SL1 * C_sum + C_ER) / LStar
  have hC_lo_pos : 0 < C_lo := by dsimp [C_lo]; positivity
  set C_4 : ℝ := 2 * LStar * C_neg + K_SL1 * C_sum + C_ER
  have hC_4_pos : 0 < C_4 := by dsimp [C_4]; positivity
  set C_hi : ℝ := (C_4 + ((1 + C_4) / LStar) * (2 * K_tail)) / (2 * LStar)
  have hC_hi_pos : 0 < C_hi := by dsimp [C_hi]; positivity
  set C_a : ℝ := max C_lo C_hi
  have hC_a_pos : 0 < C_a := lt_of_lt_of_le hC_lo_pos (le_max_left _ _)
  set C_box : ℝ := 2 * LStar * C_a + K_SL1 * C_sum + C_ER
  set C_L1 : ℝ := 2 * C_box + 2 * (K_tail / LStar)
  have hC_L1_pos : 0 < C_L1 := by dsimp [C_L1, C_box]; positivity
  have hhalf_mhalf : ((1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
    rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity), ← Real.sqrt_eq_rpow]
    have : (1 / 2 : ℝ) ≤ √(1 / 2 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith only [this]
  set gap12 : ℝ := airyZero 1 - airyZero 2
  have hgap12_pos : 0 < gap12 := by
    dsimp [gap12]; linarith only [airyZero_strictAnti (le_rfl : 1 ≤ 1)]
  set ε₀ : ℝ :=
    min (1 / 5000)
      (min ε_dec
        (min (gap12 / 4)
          ((LStar / (2 * K_tail + 1)) ^ (6 : ℝ))))
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    refine lt_min (by norm_num) (lt_min hε_dec_pos (lt_min (by positivity) ?_))
    exact Real.rpow_pos_of_pos (by positivity) _
  -- normalization lemma returning the `a₀` pin, decomposition witness, and global `L¹` rate
  have h_norm : ∀ {A ς d η_tr uT : ℝ} {F : ℂ → ℂ},
      2 ≤ A → 0 ≤ ς → 0 ≤ d → 0 ≤ η_tr →
      DensityHyp C₀ (A ^ 2) ς η_tr F uT →
      airyZero 1 - d ≤ uT →
      0 < quantAiryEps A ς d η_tr →
      quantAiryEps A ς d η_tr ≤ ε₀ →
      let E := quantAiryEps A ς d η_tr
      let r := E ^ (-(2 / 3 : ℝ))
      ‖F (airyZero 1 : ℂ)‖ ≤ C_node * E ∧
      (∫ x : ℝ,
        ‖(Icc (-(A ^ 2)) (A ^ 2)).indicator (fun t : ℝ => F (t : ℂ)) x -
          airyProfile (x : ℂ)‖) ≤ C_L1 * E ^ (1 / 6 : ℝ) ∧
      ∃ (R : ℝ) (N : ℕ),
        (8 / 9 : ℝ) * r ≤ R ∧ R ≤ A ^ 2 ∧
        (‖F (airyZero 1 : ℂ)‖ +
          ∑ j ∈ Finset.Icc 2 N,
            ((1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ +
              ‖F (airyZero j : ℂ)‖)) ≤ C_sum * E ^ (1 / 6 : ℝ) ∧
        |(((F w₀ - quantPrincipalSum F N w₀) / airyExtremal w₀).re) - (2 * LStar)⁻¹| ≤
          C_a * E ^ (1 / 6 : ℝ) ∧
        ∀ w ∈ closedBall (0 : ℂ) (R / 2),
          ‖F w - ((((F w₀ - quantPrincipalSum F N w₀) / airyExtremal w₀).re : ℂ) *
            airyExtremal w + quantPrincipalSum F N w)‖ ≤
            200 * C_circ * R ^ (-(1 / 2 : ℝ)) * ‖w - w₀‖ * ‖airyExtremal w‖ := by
    intro A ς d η_tr uT F hA2 hς0 hd0 hη0 hF huT hE_pos hE_le
    set δ : ℝ := quantAiryDelta A ς
    set E : ℝ := quantAiryEps A ς d η_tr
    set r : ℝ := E ^ (-(2 / 3 : ℝ))
    have hE_5000 : E ≤ 1 / 5000 := hE_le.trans (min_le_left _ _)
    have hE_1 : E ≤ 1 := hE_5000.trans (by norm_num)
    have hE_dec : E ≤ ε_dec :=
      hE_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hE_gap : E ≤ gap12 / 4 :=
      hE_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hE_ktail : E ≤ (LStar / (2 * K_tail + 1)) ^ (6 : ℝ) :=
      hE_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨hFa1_bd, R, N, hr113, hR16, hR_lo, _, hR_le_A2, _, htot_sum, ha₀_neg_lo, hML_bd⟩ :=
      h_decomp hA2 hς0 hd0 hη0 hF huT hE_pos hE_dec
    change 113 ≤ r at hr113
    change (8 / 9 : ℝ) * r ≤ R at hR_lo
    change _ ≤ C_sum * E ^ (1 / 6 : ℝ) at htot_sum
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hE_pos _
    obtain ⟨hint_SR, hSR_L1_raw⟩ := hS_L1 F N
    have hSR_L1 : ∫ x : ℝ, ‖quantPrincipalSum F N (x : ℂ)‖ ≤ K_SL1 * C_sum * E ^ (1 / 6 : ℝ) :=
      hSR_L1_raw.trans ((mul_le_mul_of_nonneg_left htot_sum hK_SL1_pos.le).trans_eq (by ring))
    set a₀ : ℝ := ((F w₀ - quantPrincipalSum F N w₀) / airyExtremal w₀).re
    change -C_neg * E ^ (1 / 6 : ℝ) ≤ a₀ at ha₀_neg_lo
    -- Central box `[-L, L]` with `L := (1 / 2) * √r`
    set L : ℝ := (1 / 2 : ℝ) * √r
    have h8_le_sqrtr : (8 : ℝ) ≤ √r := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
      exact Real.sqrt_le_sqrt (by linarith only [hr113])
    have hL_ge4 : 4 ≤ L := by dsimp [L]; linarith only [h8_le_sqrtr]
    have hL_ge1 : 1 ≤ L := by linarith only [hL_ge4]
    have hL_pos : 0 < L := by linarith only [hL_ge1]
    have hL_le_R2 : L ≤ R / 2 := by
      have h8sq : 8 * √r ≤ r := (mul_le_mul_of_nonneg_right h8_le_sqrtr
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hr_pos.le)
      dsimp [L]; linarith only [h8sq, hR_lo, hr113]
    have hL_le_A2 : L ≤ A ^ 2 := by linarith only [hL_le_R2, hR_le_A2, hR16]
    have hsub_LA : Icc (-L) L ⊆ Icc (-(A ^ 2)) (A ^ 2) :=
      Icc_subset_Icc (by linarith only [hL_le_A2]) hL_le_A2
    have hL_eq_rpow : L = (1 / 2 : ℝ) * E ^ (-(1 / 3 : ℝ)) := by
      dsimp [L, r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hE_pos.le]; norm_num
    have hL_mhalf : L ^ (-(1 / 2 : ℝ)) ≤ 2 * E ^ (1 / 6 : ℝ) := by
      rw [hL_eq_rpow, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hE_pos.le _),
        ← Real.rpow_mul hE_pos.le, show -(1 / 3 : ℝ) * -(1 / 2 : ℝ) = 1 / 6 by norm_num]
      exact mul_le_mul_of_nonneg_right hhalf_mhalf (Real.rpow_nonneg hE_pos.le _)
    have hRL_prod : R ^ (-(1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ) ≤ E ^ (1 / 6 : ℝ) := by
      have hR_mhalf : R ^ (-(1 / 2 : ℝ)) ≤ ((8 / 9 : ℝ) * r) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hR_lo (by norm_num)
      rw [Real.mul_rpow (by norm_num) hr_pos.le] at hR_mhalf
      have hL_half : L ^ (1 / 2 : ℝ) =
          (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (r ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
        dsimp [L]; rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr_pos.le _)]
      have hr_pow : r ^ (-(1 / 2 : ℝ)) * (r ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = E ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
        dsimp [r]; rw [← Real.rpow_mul hE_pos.le]; norm_num
      have hconst_le : (8 / 9 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          inv_mul_le_one₀ (by positivity)]
        exact Real.sqrt_le_sqrt (by norm_num)
      calc R ^ (-(1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ)
          ≤ ((8 / 9 : ℝ) ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))) *
              ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (r ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)) :=
            mul_le_mul hR_mhalf (le_of_eq hL_half) (by positivity) (by positivity)
        _ = ((8 / 9 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) * E ^ (1 / 6 : ℝ) := by
            rw [← hr_pow]; ring
        _ ≤ 1 * E ^ (1 / 6 : ℝ) :=
            mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hE_pos.le _)
        _ = E ^ (1 / 6 : ℝ) := one_mul _
    -- Continuity and `[-L, L]` integral bounds for `S_R` and `E_R`
    let E_R : ℂ → ℂ := fun w => F w - ((a₀ : ℂ) * airyExtremal w + quantPrincipalSum F N w)
    have hcont_SR_c : Continuous (fun w : ℂ => quantPrincipalSum F N w) := by
      unfold quantPrincipalSum
      refine (continuous_const.mul differentiable_airyBasis1.continuous).add ?_
      classical
      induction (Finset.Icc 2 N) using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact ((continuous_const.mul (differentiable_airyBasisH j).continuous).add
          (continuous_const.mul ((continuous_id.sub continuous_const).mul
            (differentiable_airyBasisH j).continuous))).add ih
    have hcont_SR : Continuous (fun x : ℝ => ‖quantPrincipalSum F N (x : ℂ)‖) :=
      (hcont_SR_c.comp continuous_ofReal).norm
    have hcont_hnorm : Continuous (fun x : ℝ => ‖airyExtremal (x : ℂ)‖) :=
      (differentiable_airyExtremal.continuous.comp continuous_ofReal).norm
    have hcont_ER : ContinuousOn (fun x : ℝ => ‖E_R (x : ℂ)‖) (Icc (-L) L) :=
      ((hF.cont_real.mono hsub_LA).sub
        (((continuous_const.mul differentiable_airyExtremal.continuous).add
          hcont_SR_c).comp continuous_ofReal).continuousOn).norm
    have hER_int_le : ∫ x in (-L)..L, ‖E_R (x : ℂ)‖ ≤ C_ER * E ^ (1 / 6 : ℝ) := by
      have hcont_rhs : Continuous (fun x : ℝ =>
          200 * C_circ * R ^ (-(1 / 2 : ℝ)) *
            (‖(x : ℂ) - w₀‖ * ‖airyExtremal (x : ℂ)‖)) :=
        continuous_const.mul (((continuous_ofReal.sub continuous_const).norm).mul hcont_hnorm)
      have hmono := intervalIntegral.integral_mono_on (by linarith only [hL_pos] : -L ≤ L)
        (hcont_ER.intervalIntegrable_of_Icc (by linarith only [hL_pos]))
        (hcont_rhs.intervalIntegrable (μ := volume) (-L) L) fun x hx => by
          have hx_R2 : (x : ℂ) ∈ closedBall (0 : ℂ) (R / 2) := by
            rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
            exact (abs_le.mpr hx).trans hL_le_R2
          exact (hML_bd (x : ℂ) hx_R2).trans_eq (by ring)
      rw [intervalIntegral.integral_const_mul] at hmono
      have hm1 := mul_le_mul_of_nonneg_left (h_mom_ext hL_ge1)
        (show (0 : ℝ) ≤ 200 * C_circ * R ^ (-(1 / 2 : ℝ)) by positivity)
      have hm2 : 200 * C_circ * R ^ (-(1 / 2 : ℝ)) * (K_mom * L ^ (1 / 2 : ℝ)) =
          C_ER * (R ^ (-(1 / 2 : ℝ)) * L ^ (1 / 2 : ℝ)) := by dsimp [C_ER]; ring
      exact hmono.trans (hm1.trans ((le_of_eq hm2).trans
        (mul_le_mul_of_nonneg_left hRL_prod hC_ER_pos.le)))
    have hSR_box : ∫ x in (-L)..L, ‖quantPrincipalSum F N (x : ℂ)‖ ≤
        K_SL1 * C_sum * E ^ (1 / 6 : ℝ) := by
      refine le_trans ?_ hSR_L1
      rw [intervalIntegral.integral_of_le (by linarith only [hL_pos])]
      exact setIntegral_le_integral hint_SR.norm (Eventually.of_forall fun _ => norm_nonneg _)
    -- Pin `a₀` via `a₊ := max a₀ 0`
    set a_plus : ℝ := max a₀ 0
    have ha_plus_nn : 0 ≤ a_plus := le_max_right _ _
    have ha_diff_le : |a_plus - a₀| ≤ C_neg * E ^ (1 / 6 : ℝ) := by
      have hge : a₀ ≤ a_plus := le_max_left _ _
      rw [abs_of_nonneg (by linarith only [hge])]
      dsimp only [a_plus]
      rcases max_choice a₀ 0 with h | h <;> rw [h]
      · rw [sub_self]; positivity
      · linarith only [ha₀_neg_lo]
    have hδ_pos : 0 < δ := by
      have hA_pos : 0 < A := by linarith only [hA2]
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
        rw [lt_iff_not_ge]; intro hle
        have h1 := Real.exp_le_exp.mpr hle; rw [Real.exp_log two_pos] at h1
        have h2 : Real.exp (1 / 2 : ℝ) ^ 2 < 3 := by
          rw [← Real.exp_nat_mul]; simpa using Real.exp_one_lt_d9.trans (by norm_num)
        nlinarith only [h1, h2, Real.exp_pos (1 / 2 : ℝ)]
      have hlogA := lt_of_lt_of_le hlog2 (Real.log_le_log two_pos hA2)
      exact lt_of_lt_of_le (div_pos (by have := Real.pi_pos; nlinarith only [this, hlogA]) hA_pos)
        (le_max_right _ _)
    have h4ς_le_δ : 4 * ς ≤ δ := by dsimp [δ, quantAiryDelta]; exact le_max_left _ _
    have h4ς_le_E : 4 * ς ≤ E := h4ς_le_δ.trans (by dsimp [E, quantAiryEps, δ]; linarith only [hd0, hη0])
    have hd_le_E : d ≤ E := by dsimp [E, quantAiryEps]; linarith only [hδ_pos, hη0]
    have hη_le_E : η_tr ≤ E := by dsimp [E, quantAiryEps]; linarith only [hδ_pos, hd0]
    have hς_half : ς ≤ 1 / 2 := by linarith only [h4ς_le_E, hE_1]
    have hw₀_lt_uT : quantMidpoint < uT := by
      have hmid : quantMidpoint = airyZero 1 - gap12 / 2 := by
        unfold quantMidpoint; dsimp [gap12]; ring
      linarith only [hmid, hd_le_E, hE_gap, hgap12_pos, huT]
    have hnegL_uT : -L ≤ uT := by linarith only [hL_ge4, quantMidpoint_bounds.1, hw₀_lt_uT]
    have hF_neg_box := hF.symm_neg_ge hC0 hς0 hς_half hL_ge1 hL_le_A2 hnegL_uT
    have htail_sixth : tailBound C₀ L ≤ 6 * C₀ * E ^ (1 / 6 : ℝ) := by
      have h1 := tailBound_le_inv hC0 hL_pos
      have hL_inv : L⁻¹ ≤ L ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
      calc tailBound C₀ L ≤ (36 / 25 : ℝ) * C₀ * L⁻¹ := h1
        _ ≤ 3 * C₀ * (2 * E ^ (1 / 6 : ℝ)) := by
            have hm := mul_le_mul_of_nonneg_left (hL_inv.trans hL_mhalf)
              (show (0 : ℝ) ≤ (36 / 25 : ℝ) * C₀ by positivity)
            have : 0 ≤ C₀ * E ^ (1 / 6 : ℝ) := by positivity
            linarith only [hm, this]
        _ = 6 * C₀ * E ^ (1 / 6 : ℝ) := by ring
    have hE16_le1 : E ^ (1 / 6 : ℝ) ≤ 1 := Real.rpow_le_one hE_pos.le hE_1 (by norm_num)
    have hη_sixth : η_tr ≤ E ^ (1 / 6 : ℝ) := by
      refine hη_le_E.trans ?_
      nth_rewrite 1 [← Real.rpow_one E]
      exact Real.rpow_le_rpow_of_exponent_ge hE_pos hE_1 (by norm_num)
    have hhnorm_box : ∫ x in (-L)..L, ‖airyExtremal (x : ℂ)‖ ≤ 2 * LStar := by
      rw [← hext_mass, intervalIntegral.integral_of_le (by linarith only [hL_pos])]
      exact setIntegral_le_integral airyExtremal_integrable.norm
        (Eventually.of_forall fun _ => norm_nonneg _)
    -- Lower bound `(2 L_*)⁻¹ - C_lo * E^{1/6} ≤ a₀`
    have ha₀_lo : (2 * LStar)⁻¹ - C_lo * E ^ (1 / 6 : ℝ) ≤ a₀ := by
      have hcont_Fneg : ContinuousOn (fun x : ℝ => max 0 (-(F (x : ℂ)).re)) (Icc (-L) L) :=
        ContinuousOn.sup continuousOn_const
          ((Complex.continuous_re.comp_continuousOn hF.cont_real).neg.mono hsub_LA)
      have hcont_hneg : Continuous (fun x : ℝ => max 0 (-(airyExtremal (x : ℂ)).re)) :=
        continuous_const.max
          ((Complex.continuous_re.comp (differentiable_airyExtremal.continuous.comp
            continuous_ofReal)).neg)
      have hpt_neg : ∀ x ∈ Icc (-L) L,
          max 0 (-(F (x : ℂ)).re) ≤
            a_plus * max 0 (-(airyExtremal (x : ℂ)).re) +
              |a_plus - a₀| * ‖airyExtremal (x : ℂ)‖ +
              ‖quantPrincipalSum F N (x : ℂ)‖ + ‖E_R (x : ℂ)‖ := by
        intro x _
        have hid : (F (x : ℂ)).re = a_plus * (airyExtremal (x : ℂ)).re +
            ((a₀ - a_plus) * (airyExtremal (x : ℂ)).re +
              (quantPrincipalSum F N (x : ℂ)).re + (E_R (x : ℂ)).re) := by
          have : F (x : ℂ) = (a₀ : ℂ) * airyExtremal (x : ℂ) + quantPrincipalSum F N (x : ℂ) +
              E_R (x : ℂ) := by dsimp [E_R]; ring
          have hre := congrArg Complex.re this
          simp only [Complex.add_re, Complex.re_ofReal_mul] at hre
          linarith only [hre]
        have hrem : |((a₀ - a_plus) * (airyExtremal (x : ℂ)).re +
            (quantPrincipalSum F N (x : ℂ)).re + (E_R (x : ℂ)).re)| ≤
            |a_plus - a₀| * ‖airyExtremal (x : ℂ)‖ +
              ‖quantPrincipalSum F N (x : ℂ)‖ + ‖E_R (x : ℂ)‖ := by
          have h1 := abs_add_le ((a₀ - a_plus) * (airyExtremal (x : ℂ)).re +
            (quantPrincipalSum F N (x : ℂ)).re) (E_R (x : ℂ)).re
          have h2 := abs_add_le ((a₀ - a_plus) * (airyExtremal (x : ℂ)).re)
            (quantPrincipalSum F N (x : ℂ)).re
          rw [abs_mul, abs_sub_comm] at h2
          have h3 := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (airyExtremal (x : ℂ)))
            (abs_nonneg (a_plus - a₀))
          have h4 := Complex.abs_re_le_norm (quantPrincipalSum F N (x : ℂ))
          have h5 := Complex.abs_re_le_norm (E_R (x : ℂ))
          linarith only [h1, h2, h3, h4, h5]
        have hmax_scale : max 0 (-(a_plus * (airyExtremal (x : ℂ)).re)) =
            a_plus * max 0 (-(airyExtremal (x : ℂ)).re) := by
          rw [show -(a_plus * (airyExtremal (x : ℂ)).re) =
            a_plus * (-(airyExtremal (x : ℂ)).re) by ring,
            mul_max_of_nonneg _ _ ha_plus_nn, mul_zero]
        have hmax_sub : max 0 (-(F (x : ℂ)).re) ≤
            max 0 (-(a_plus * (airyExtremal (x : ℂ)).re)) +
              |((a₀ - a_plus) * (airyExtremal (x : ℂ)).re +
                (quantPrincipalSum F N (x : ℂ)).re + (E_R (x : ℂ)).re)| := by
          refine max_le (add_nonneg (le_max_left _ _) (abs_nonneg _)) ?_
          have habs := (abs_le.mp (le_rfl : |((a₀ - a_plus) * (airyExtremal (x : ℂ)).re +
            (quantPrincipalSum F N (x : ℂ)).re + (E_R (x : ℂ)).re)| ≤ _)).1
          have hle1 := le_max_right 0 (-(a_plus * (airyExtremal (x : ℂ)).re))
          linarith only [hid, habs, hle1]
        rw [hmax_scale] at hmax_sub
        linarith only [hmax_sub, hrem]
      have hi1 := (hcont_hneg.const_mul a_plus).intervalIntegrable (μ := volume) (-L) L
      have hi2 := (hcont_hnorm.const_mul |a_plus - a₀|).intervalIntegrable (μ := volume) (-L) L
      have hi3 := hcont_SR.intervalIntegrable (μ := volume) (-L) L
      have hi4 := hcont_ER.intervalIntegrable_of_Icc (μ := volume) (by linarith only [hL_pos])
      have hmono := intervalIntegral.integral_mono_on (by linarith only [hL_pos] : -L ≤ L)
        (hcont_Fneg.intervalIntegrable_of_Icc (by linarith only [hL_pos]))
        (((hi1.add hi2).add hi3).add hi4) hpt_neg
      change (∫ x in (-L)..L, max 0 (-(F (x : ℂ)).re)) ≤
        ∫ x in (-L)..L, (((a_plus * max 0 (-(airyExtremal (x : ℂ)).re) +
          |a_plus - a₀| * ‖airyExtremal (x : ℂ)‖) +
          ‖quantPrincipalSum F N (x : ℂ)‖) + ‖E_R (x : ℂ)‖) at hmono
      rw [intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
        intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      have hint_hneg : Integrable (fun x : ℝ => max 0 (-(airyExtremal (x : ℂ)).re)) := by
        refine airyExtremal_integrable.norm.mono' hcont_hneg.aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact max_le (norm_nonneg _)
          ((neg_le.mp (abs_le.mp (Complex.abs_re_le_norm _)).1).trans le_rfl)
      have hhneg_box : ∫ x in (-L)..L, max 0 (-(airyExtremal (x : ℂ)).re) ≤ LStar := by
        rw [← hext_neg, intervalIntegral.integral_of_le (by linarith only [hL_pos])]
        exact setIntegral_le_integral hint_hneg (Eventually.of_forall fun _ => le_max_left _ _)
      have hm_ap := mul_le_mul_of_nonneg_left hhneg_box ha_plus_nn
      have hm_diff := mul_le_mul ha_diff_le hhnorm_box
        (intervalIntegral.integral_nonneg (by linarith only [hL_pos]) fun _ _ => norm_nonneg _)
        (by positivity)
      have hap_L : (1 / 2 : ℝ) -
          (1 + 6 * C₀ + 2 * LStar * C_neg + K_SL1 * C_sum + C_ER) * E ^ (1 / 6 : ℝ) ≤
          a_plus * LStar := by
        linarith only [hF_neg_box, hη_sixth, htail_sixth, hmono, hm_ap, hm_diff, hSR_box,
          hER_int_le]
      have hap_div := (div_le_iff₀ hLStar_pos).mpr hap_L
      have hrew : ((1 / 2 : ℝ) -
          (1 + 6 * C₀ + 2 * LStar * C_neg + K_SL1 * C_sum + C_ER) * E ^ (1 / 6 : ℝ)) / LStar =
          (2 * LStar)⁻¹ -
            ((1 + 6 * C₀ + 2 * LStar * C_neg + K_SL1 * C_sum + C_ER) / LStar) * E ^ (1 / 6 : ℝ) := by
        field_simp [hLStar_pos.ne']
      rw [hrew] at hap_div
      have ha_ge : a_plus - C_neg * E ^ (1 / 6 : ℝ) ≤ a₀ := by
        have := (abs_le.mp ha_diff_le).2
        linarith only [this]
      dsimp only [C_lo]
      linarith only [hap_div, ha_ge]
    -- Upper bound `a₀ ≤ (2 L_*)⁻¹ + C_hi * E^{1/6}`
    have htail_h := h_tail_ext hL_ge1
    rw [hext_mass] at htail_h
    have htail_h_sixth : 2 * LStar - ∫ x in (-L)..L, ‖airyExtremal (x : ℂ)‖ ≤
        2 * K_tail * E ^ (1 / 6 : ℝ) :=
      htail_h.trans ((mul_le_mul_of_nonneg_left hL_mhalf hK_tail_pos.le).trans_eq (by ring))
    have ha₀_hi : a₀ ≤ (2 * LStar)⁻¹ + C_hi * E ^ (1 / 6 : ℝ) := by
      have hpt_norm : ∀ x ∈ Icc (-L) L,
          a_plus * ‖airyExtremal (x : ℂ)‖ ≤
            ‖F (x : ℂ)‖ + |a_plus - a₀| * ‖airyExtremal (x : ℂ)‖ +
              ‖quantPrincipalSum F N (x : ℂ)‖ + ‖E_R (x : ℂ)‖ := by
        intro x _
        have hid : (a_plus : ℂ) * airyExtremal (x : ℂ) =
            F (x : ℂ) + ((a_plus - a₀ : ℝ) : ℂ) * airyExtremal (x : ℂ) -
              quantPrincipalSum F N (x : ℂ) - E_R (x : ℂ) := by
          dsimp [E_R]; push_cast; ring
        have h1 : ‖(a_plus : ℂ) * airyExtremal (x : ℂ)‖ = a_plus * ‖airyExtremal (x : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha_plus_nn]
        rw [← h1, hid]
        have ht1 := norm_sub_le (F (x : ℂ) + ((a_plus - a₀ : ℝ) : ℂ) * airyExtremal (x : ℂ) -
          quantPrincipalSum F N (x : ℂ)) (E_R (x : ℂ))
        have ht2 := norm_sub_le (F (x : ℂ) + ((a_plus - a₀ : ℝ) : ℂ) * airyExtremal (x : ℂ))
          (quantPrincipalSum F N (x : ℂ))
        have ht3 := norm_add_le (F (x : ℂ)) (((a_plus - a₀ : ℝ) : ℂ) * airyExtremal (x : ℂ))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht3
        linarith only [ht1, ht2, ht3]
      have hi1 := (hF.norm_cont.mono hsub_LA).intervalIntegrable_of_Icc (μ := volume)
        (by linarith only [hL_pos])
      have hi2 := (hcont_hnorm.const_mul |a_plus - a₀|).intervalIntegrable (μ := volume) (-L) L
      have hi3 := hcont_SR.intervalIntegrable (μ := volume) (-L) L
      have hi4 := hcont_ER.intervalIntegrable_of_Icc (μ := volume) (by linarith only [hL_pos])
      have hmono := intervalIntegral.integral_mono_on (by linarith only [hL_pos] : -L ≤ L)
        ((hcont_hnorm.const_mul a_plus).intervalIntegrable (μ := volume) (-L) L)
        (((hi1.add hi2).add hi3).add hi4) hpt_norm
      change (∫ x in (-L)..L, a_plus * ‖airyExtremal (x : ℂ)‖) ≤
        ∫ x in (-L)..L, (((‖F (x : ℂ)‖ + |a_plus - a₀| * ‖airyExtremal (x : ℂ)‖) +
          ‖quantPrincipalSum F N (x : ℂ)‖) + ‖E_R (x : ℂ)‖) at hmono
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
        intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul] at hmono
      have hF_l1_box := hF.symm_norm_le hL_pos.le hL_le_A2
      have hE16_ktail : 2 * K_tail * E ^ (1 / 6 : ℝ) ≤ LStar := by
        have h1 : E ^ (1 / 6 : ℝ) ≤ LStar / (2 * K_tail + 1) := by
          calc E ^ (1 / 6 : ℝ) ≤ ((LStar / (2 * K_tail + 1)) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) :=
                Real.rpow_le_rpow hE_pos.le hE_ktail (by norm_num)
            _ = LStar / (2 * K_tail + 1) := by rw [← Real.rpow_mul (by positivity)]; norm_num
        have hm := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * K_tail by positivity)
        have hdiv : 2 * K_tail * (LStar / (2 * K_tail + 1)) ≤ LStar := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          linarith only [hLStar_pos]
        exact hm.trans hdiv
      have hh_ge_LStar : LStar ≤ ∫ x in (-L)..L, ‖airyExtremal (x : ℂ)‖ := by
        linarith only [htail_h_sixth, hE16_ktail]
      have hm_diff := mul_le_mul ha_diff_le hhnorm_box
        (intervalIntegral.integral_nonneg (by linarith only [hL_pos]) fun _ _ => norm_nonneg _)
        (by positivity)
      have hap_prod : a_plus * ∫ x in (-L)..L, ‖airyExtremal (x : ℂ)‖ ≤
          1 + C_4 * E ^ (1 / 6 : ℝ) := by
        dsimp only [C_4]
        linarith only [hmono, hF_l1_box, hm_diff, hSR_box, hER_int_le]
      have hap_coarse : a_plus ≤ (1 + C_4) / LStar := by
        rw [le_div_iff₀ hLStar_pos]
        have h1 := mul_le_mul_of_nonneg_left hh_ge_LStar ha_plus_nn
        have h2 : C_4 * E ^ (1 / 6 : ℝ) ≤ C_4 :=
          mul_le_of_le_one_right hC_4_pos.le hE16_le1
        linarith only [h1, hap_prod, h2]
      have hap_tail : a_plus * (2 * LStar - ∫ x in (-L)..L, ‖airyExtremal (x : ℂ)‖) ≤
          ((1 + C_4) / LStar) * (2 * K_tail) * E ^ (1 / 6 : ℝ) := by
        have hnn : 0 ≤ 2 * LStar - ∫ x in (-L)..L, ‖airyExtremal (x : ℂ)‖ := by
          linarith only [hhnorm_box]
        calc a_plus * (2 * LStar - ∫ x in (-L)..L, ‖airyExtremal (x : ℂ)‖)
            ≤ ((1 + C_4) / LStar) * (2 * K_tail * E ^ (1 / 6 : ℝ)) :=
              mul_le_mul hap_coarse htail_h_sixth hnn (by positivity)
          _ = ((1 + C_4) / LStar) * (2 * K_tail) * E ^ (1 / 6 : ℝ) := by ring
      have hap_2L : a_plus * (2 * LStar) ≤
          1 + (C_4 + ((1 + C_4) / LStar) * (2 * K_tail)) * E ^ (1 / 6 : ℝ) := by
        linarith only [hap_prod, hap_tail]
      have h2L_pos : 0 < 2 * LStar := by positivity
      have hap_div := (le_div_iff₀ h2L_pos).mpr hap_2L
      have hrew : (1 + (C_4 + ((1 + C_4) / LStar) * (2 * K_tail)) * E ^ (1 / 6 : ℝ)) / (2 * LStar) =
          (2 * LStar)⁻¹ + C_hi * E ^ (1 / 6 : ℝ) := by
        dsimp only [C_hi]; field_simp [h2L_pos.ne']
      rw [hrew] at hap_div
      exact (le_max_left a₀ 0).trans hap_div
    have ha₀_pin : |a₀ - (2 * LStar)⁻¹| ≤ C_a * E ^ (1 / 6 : ℝ) := by
      have hlo_Ca : C_lo * E ^ (1 / 6 : ℝ) ≤ C_a * E ^ (1 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hE_pos.le _)
      have hhi_Ca : C_hi * E ^ (1 / 6 : ℝ) ≤ C_a * E ^ (1 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hE_pos.le _)
      exact abs_le.mpr ⟨by linarith only [ha₀_lo, hlo_Ca], by linarith only [ha₀_hi, hhi_Ca]⟩
    -- Central box `L¹` bound `∫_{-L}^L ‖F - airyProfile‖ ≤ C_box * E^{1/6}`
    have hcont_diff_box : ContinuousOn (fun x : ℝ => ‖F (x : ℂ) - airyProfile (x : ℂ)‖)
        (Icc (-L) L) :=
      ((hF.cont_real.mono hsub_LA).sub
        ((normProfile_differentiable airyExtremalProfile).continuous.comp
          continuous_ofReal).continuousOn).norm
    have hbox_L1 : ∫ x in (-L)..L, ‖F (x : ℂ) - airyProfile (x : ℂ)‖ ≤
        C_box * E ^ (1 / 6 : ℝ) := by
      have hpt : ∀ x ∈ Icc (-L) L,
          ‖F (x : ℂ) - airyProfile (x : ℂ)‖ ≤
            |a₀ - (2 * LStar)⁻¹| * ‖airyExtremal (x : ℂ)‖ +
              ‖quantPrincipalSum F N (x : ℂ)‖ + ‖E_R (x : ℂ)‖ := by
        intro x _
        have hid : F (x : ℂ) - airyProfile (x : ℂ) =
            ((a₀ - (2 * LStar)⁻¹ : ℝ) : ℂ) * airyExtremal (x : ℂ) +
              quantPrincipalSum F N (x : ℂ) + E_R (x : ℂ) := by
          rw [airyProfile_eq_div_two_LStar, div_eq_inv_mul]
          dsimp [E_R]; push_cast; ring
        rw [hid]
        have h1 := norm_add_le
          (((a₀ - (2 * LStar)⁻¹ : ℝ) : ℂ) * airyExtremal (x : ℂ) + quantPrincipalSum F N (x : ℂ))
          (E_R (x : ℂ))
        have h2 := norm_add_le
          (((a₀ - (2 * LStar)⁻¹ : ℝ) : ℂ) * airyExtremal (x : ℂ))
          (quantPrincipalSum F N (x : ℂ))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
        linarith only [h1, h2]
      have hi1 := (hcont_hnorm.const_mul |a₀ - (2 * LStar)⁻¹|).intervalIntegrable (μ := volume) (-L) L
      have hi2 := hcont_SR.intervalIntegrable (μ := volume) (-L) L
      have hi3 := hcont_ER.intervalIntegrable_of_Icc (μ := volume) (by linarith only [hL_pos])
      have hmono := intervalIntegral.integral_mono_on (by linarith only [hL_pos] : -L ≤ L)
        (hcont_diff_box.intervalIntegrable_of_Icc (by linarith only [hL_pos]))
        ((hi1.add hi2).add hi3) hpt
      change (∫ x in (-L)..L, ‖F (x : ℂ) - airyProfile (x : ℂ)‖) ≤
        ∫ x in (-L)..L, ((|a₀ - (2 * LStar)⁻¹| * ‖airyExtremal (x : ℂ)‖ +
          ‖quantPrincipalSum F N (x : ℂ)‖) + ‖E_R (x : ℂ)‖) at hmono
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul] at hmono
      have hm := mul_le_mul ha₀_pin hhnorm_box
        (intervalIntegral.integral_nonneg (by linarith only [hL_pos]) fun _ _ => norm_nonneg _)
        (by positivity)
      dsimp only [C_box]
      linarith only [hmono, hm, hSR_box, hER_int_le]
    -- Global zero-extended `L¹(ℝ)` bound
    let F_ext : ℝ → ℂ := (Icc (-(A ^ 2)) (A ^ 2)).indicator (fun t : ℝ => F (t : ℂ))
    have hint_Fext : Integrable F_ext :=
      (hF.cont_real.integrableOn_Icc).integrable_indicator measurableSet_Icc
    have hint_G : Integrable (fun x : ℝ => airyProfile (x : ℂ)) :=
      normProfile_integrable airyExtremalProfile
    have hcont_Gnorm : Continuous (fun x : ℝ => ‖airyProfile (x : ℂ)‖) :=
      ((normProfile_differentiable airyExtremalProfile).continuous.comp continuous_ofReal).norm
    let ind_diff : ℝ → ℝ :=
      (Icc (-L) L).indicator (fun t : ℝ => ‖F (t : ℂ) - airyProfile (t : ℂ)‖)
    let ind_F : ℝ → ℝ := (Icc (-L) L).indicator (fun t : ℝ => ‖F (t : ℂ)‖)
    let ind_G : ℝ → ℝ := (Icc (-L) L).indicator (fun t : ℝ => ‖airyProfile (t : ℂ)‖)
    have hint_ind_diff : Integrable ind_diff :=
      (integrable_indicator_iff measurableSet_Icc).mpr hcont_diff_box.integrableOn_Icc
    have hint_ind_F : Integrable ind_F :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (hF.norm_cont.mono hsub_LA).integrableOn_Icc
    have hint_ind_G : Integrable ind_G :=
      (integrable_indicator_iff measurableSet_Icc).mpr hcont_Gnorm.continuousOn.integrableOn_Icc
    have hpt_glob : ∀ x : ℝ,
        ‖F_ext x - airyProfile (x : ℂ)‖ ≤
          ind_diff x + (‖F_ext x‖ - ind_F x) + (‖airyProfile (x : ℂ)‖ - ind_G x) := by
      intro x
      dsimp only [F_ext, ind_diff, ind_F, ind_G]
      by_cases hx : x ∈ Icc (-L) L
      · have hxA : x ∈ Icc (-(A ^ 2)) (A ^ 2) := hsub_LA hx
        simp only [indicator_of_mem hx, indicator_of_mem hxA]
        linarith only
      · simp only [indicator_of_notMem hx]
        have := norm_sub_le ((Icc (-(A ^ 2)) (A ^ 2)).indicator (fun t : ℝ => F (t : ℂ)) x)
          (airyProfile (x : ℂ))
        linarith only [this]
    have hint_d1 : Integrable (fun x : ℝ => ‖F_ext x‖ - ind_F x) := hint_Fext.norm.sub hint_ind_F
    have hint_d2 : Integrable (fun x : ℝ => ‖airyProfile (x : ℂ)‖ - ind_G x) :=
      hint_G.norm.sub hint_ind_G
    have hint_d12 : Integrable (fun x : ℝ => ind_diff x + (‖F_ext x‖ - ind_F x)) :=
      hint_ind_diff.add hint_d1
    have hmono_glob := integral_mono (hint_Fext.sub hint_G).norm
      (hint_d12.add hint_d2) hpt_glob
    change (∫ x : ℝ, ‖F_ext x - airyProfile (x : ℂ)‖) ≤
      ∫ x : ℝ, ((ind_diff x + (‖F_ext x‖ - ind_F x)) + (‖airyProfile (x : ℂ)‖ - ind_G x))
      at hmono_glob
    rw [integral_add hint_d12 hint_d2,
      integral_add hint_ind_diff hint_d1,
      integral_sub hint_Fext.norm hint_ind_F,
      integral_sub hint_G.norm hint_ind_G] at hmono_glob
    have hind_diff_eq : ∫ x : ℝ, ind_diff x = ∫ x in (-L)..L, ‖F (x : ℂ) - airyProfile (x : ℂ)‖ := by
      dsimp only [ind_diff]; rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by linarith only [hL_pos])]
    have hind_F_eq : ∫ x : ℝ, ind_F x = ∫ x in (-L)..L, ‖F (x : ℂ)‖ := by
      dsimp only [ind_F]; rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by linarith only [hL_pos])]
    have hind_G_eq : ∫ x : ℝ, ind_G x = ∫ x in (-L)..L, ‖airyProfile (x : ℂ)‖ := by
      dsimp only [ind_G]; rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by linarith only [hL_pos])]
    have hFext_eq : ∫ x : ℝ, ‖F_ext x‖ = ∫ x in (-(A ^ 2))..(A ^ 2), ‖F (x : ℂ)‖ := by
      dsimp only [F_ext]; simp_rw [norm_indicator_eq_indicator_norm]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by have := sq_nonneg A; linarith only [this])]
    have hG_mass1 : ∫ x : ℝ, ‖airyProfile (x : ℂ)‖ = 1 := normProfile_integral_norm airyExtremalProfile
    have hrev_box : (∫ x in (-L)..L, ‖airyProfile (x : ℂ)‖) - (∫ x in (-L)..L, ‖F (x : ℂ)‖) ≤
        ∫ x in (-L)..L, ‖F (x : ℂ) - airyProfile (x : ℂ)‖ := by
      have hiF := (hF.norm_cont.mono hsub_LA).intervalIntegrable_of_Icc (μ := volume) (by linarith only [hL_pos])
      have hiG := hcont_Gnorm.intervalIntegrable (μ := volume) (-L) L
      have hiD := hcont_diff_box.intervalIntegrable_of_Icc (μ := volume) (by linarith only [hL_pos])
      have h1 := intervalIntegral.integral_mono_on (by linarith only [hL_pos] : -L ≤ L) hiG (hiF.add hiD)
        fun x _ => by
          simpa only [add_sub_cancel, norm_sub_rev] using norm_add_le (F (x : ℂ)) (airyProfile (x : ℂ) - F (x : ℂ))
      change (∫ x in (-L)..L, ‖airyProfile (x : ℂ)‖) ≤
        ∫ x in (-L)..L, (‖F (x : ℂ)‖ + ‖F (x : ℂ) - airyProfile (x : ℂ)‖) at h1
      rw [intervalIntegral.integral_add hiF hiD] at h1; linarith only [h1]
    have hG_tail : 1 - ∫ x in (-L)..L, ‖airyProfile (x : ℂ)‖ ≤
        (K_tail / LStar) * E ^ (1 / 6 : ℝ) := by
      have hG_box : ∫ x in (-L)..L, ‖airyProfile (x : ℂ)‖ =
          (2 * LStar)⁻¹ * ∫ x in (-L)..L, ‖airyExtremal (x : ℂ)‖ := by
        have hcongr : ∀ x : ℝ, ‖airyProfile (x : ℂ)‖ = (2 * LStar)⁻¹ * ‖airyExtremal (x : ℂ)‖ :=
          fun x => by
            rw [airyProfile_eq_div_two_LStar, norm_div, norm_mul, Complex.norm_ofNat,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLStar_pos, div_eq_inv_mul]
        simp_rw [hcongr]
        exact intervalIntegral.integral_const_mul _ _
      rw [hG_box]
      have h2L_pos : 0 < 2 * LStar := by positivity
      have h1 : 1 - (2 * LStar)⁻¹ * ∫ x in (-L)..L, ‖airyExtremal (x : ℂ)‖ =
          (2 * LStar)⁻¹ * (2 * LStar - ∫ x in (-L)..L, ‖airyExtremal (x : ℂ)‖) := by
        field_simp [h2L_pos.ne']
      rw [h1]
      calc (2 * LStar)⁻¹ * (2 * LStar - ∫ x in (-L)..L, ‖airyExtremal (x : ℂ)‖)
          ≤ (2 * LStar)⁻¹ * (2 * K_tail * E ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_left htail_h_sixth (by positivity)
        _ = (K_tail / LStar) * E ^ (1 / 6 : ℝ) := by field_simp [hLStar_pos.ne']
    have hglob_L1 : ∫ x : ℝ, ‖F_ext x - airyProfile (x : ℂ)‖ ≤ C_L1 * E ^ (1 / 6 : ℝ) := by
      rw [hind_diff_eq, hFext_eq, hind_F_eq, hG_mass1, hind_G_eq] at hmono_glob
      have hFl1 := hF.l1
      dsimp only [C_L1]
      linarith only [hmono_glob, hFl1, hrev_box, hbox_L1, hG_tail]
    exact ⟨hFa1_bd, hglob_L1, R, N, hR_lo, hR_le_A2, htot_sum, ha₀_pin, hML_bd⟩
  refine ⟨ε₀, C_node, C_L1, hε₀_pos, hC_node_pos, hC_L1_pos, ?_, ?_⟩
  · -- Clause 1: global `L¹(ℝ)` rate and truncated real integral rate
    intro A ς d η_tr uT F hA2 hς0 hd0 hη0 hF huT hE_pos hE_le
    obtain ⟨hFa1_bd, hglob_L1, _⟩ := h_norm hA2 hς0 hd0 hη0 hF huT hE_pos hE_le
    refine ⟨hFa1_bd, hglob_L1, ?_⟩
    let F_ext : ℝ → ℂ := (Icc (-(A ^ 2)) (A ^ 2)).indicator (fun t : ℝ => F (t : ℂ))
    have hint_Fext : Integrable F_ext :=
      (hF.cont_real.integrableOn_Icc).integrable_indicator measurableSet_Icc
    have hint_G : Integrable (fun x : ℝ => airyProfile (x : ℂ)) :=
      normProfile_integrable airyExtremalProfile
    have hre_id : ∫ x in (-(A ^ 2))..(A ^ 2), (F (x : ℂ)).re =
        ∫ x : ℝ, (F_ext x - airyProfile (x : ℂ)).re := by
      have hre0 := normProfile_integral_re airyExtremalProfile
      have e1 : ∫ x : ℝ, (F_ext x - airyProfile (x : ℂ)).re =
          (∫ x : ℝ, (F_ext x).re) - ∫ x : ℝ, (airyProfile (x : ℂ)).re := by
        simp_rw [Complex.sub_re]
        exact integral_sub hint_Fext.re hint_G.re
      rw [e1, hre0, sub_zero]
      have e2 : ∀ x : ℝ, (F_ext x).re =
          (Icc (-(A ^ 2)) (A ^ 2)).indicator (fun t : ℝ => (F (t : ℂ)).re) x := fun x => by
        dsimp only [F_ext]
        by_cases hx : x ∈ Icc (-(A ^ 2)) (A ^ 2) <;> simp [hx]
      simp_rw [e2]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by have := sq_nonneg A; linarith only [this])]
    rw [hre_id, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le (hint_Fext.sub hint_G).norm
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)).trans hglob_L1
  · -- Clause 2: compact `C¹` and `C^k` rates on `closedBall 0 R₁`
    intro R₁ hR₁
    set M : ℝ := max 4 (R₁ + 1)
    have hM4 : 4 ≤ M := le_max_left _ _
    have hR₁_M : R₁ + 1 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := by linarith only [hM4]
    obtain ⟨K_SM, hK_SM_pos, hS_supM⟩ := hS_sup_all (M := M) (by linarith only [hM4])
    obtain ⟨H_raw, hH_raw⟩ := (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn
      differentiable_airyExtremal.continuous.continuousOn
    set H_M : ℝ := max H_raw 1
    have hH_pos : 0 < H_M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hH_bd : ∀ w ∈ closedBall (0 : ℂ) M, ‖airyExtremal w‖ ≤ H_M := fun w hw =>
      (hH_raw w hw).trans (le_max_left _ _)
    set C_sup : ℝ := C_a * H_M + K_SM * C_sum + 400 * C_circ * (M + 4) * H_M
    have hC_sup_pos : 0 < C_sup := by dsimp [C_sup]; positivity
    set ε₁ : ℝ := min ε₀ (((4 / 9 : ℝ) / M) ^ (3 / 2 : ℝ))
    have hε₁_pos : 0 < ε₁ := lt_min hε₀_pos (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨ε₁, C_sup, hε₁_pos, hC_sup_pos, ?_⟩
    intro A ς d η_tr uT F hA2 hς0 hd0 hη0 hF huT hE_pos hE_le z hz
    set E : ℝ := quantAiryEps A ς d η_tr
    set r : ℝ := E ^ (-(2 / 3 : ℝ))
    have hE_ε₀ : E ≤ ε₀ := hE_le.trans (min_le_left _ _)
    have hE_M : E ≤ ((4 / 9 : ℝ) / M) ^ (3 / 2 : ℝ) := hE_le.trans (min_le_right _ _)
    have hE_1 : E ≤ 1 := (hE_ε₀.trans (min_le_left _ _)).trans (by norm_num)
    obtain ⟨_, _, R, N, hR_lo, hR_le_A2, htot_sum, ha₀_pin, hML_bd⟩ :=
      h_norm hA2 hς0 hd0 hη0 hF huT hE_pos hE_ε₀
    change (8 / 9 : ℝ) * r ≤ R at hR_lo
    change _ ≤ C_sum * E ^ (1 / 6 : ℝ) at htot_sum
    change _ ≤ C_a * E ^ (1 / 6 : ℝ) at ha₀_pin
    have hM_le_R2 : M ≤ R / 2 := by
      have hr_ge : ((4 / 9 : ℝ) / M)⁻¹ ≤ r := by
        calc ((4 / 9 : ℝ) / M)⁻¹
            = (((4 / 9 : ℝ) / M) ^ (3 / 2 : ℝ)) ^ (-(2 / 3 : ℝ)) := by
              rw [← Real.rpow_mul (by positivity),
                show (3 / 2 : ℝ) * -(2 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
          _ ≤ E ^ (-(2 / 3 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hE_pos hE_M (by norm_num)
      have hinv : ((4 / 9 : ℝ) / M)⁻¹ = (9 / 4 : ℝ) * M := by field_simp [hM_pos.ne']
      rw [hinv] at hr_ge
      linarith only [hr_ge, hR_lo]
    have hR_mhalf : R ^ (-(1 / 2 : ℝ)) ≤ 2 * E ^ (1 / 6 : ℝ) := by
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hE_pos _
      have hhalf_r : (1 / 2 : ℝ) * r ≤ R := by linarith only [hR_lo, hr_pos]
      have h1 : R ^ (-(1 / 2 : ℝ)) ≤ ((1 / 2 : ℝ) * r) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_r (by norm_num)
      rw [Real.mul_rpow (by norm_num) hr_pos.le] at h1
      dsimp [r] at h1
      rw [← Real.rpow_mul hE_pos.le, show -(2 / 3 : ℝ) * -(1 / 2 : ℝ) = 1 / 3 by norm_num] at h1
      have hE36 : E ^ (1 / 3 : ℝ) ≤ E ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hE_pos hE_1 (by norm_num)
      exact h1.trans (mul_le_mul hhalf_mhalf hE36 (Real.rpow_nonneg hE_pos.le _) (by norm_num))
    -- Sup bound on `closedBall 0 (R₁ + 1) ⊆ closedBall 0 M ⊆ closedBall 0 (R / 2)`
    let g : ℂ → ℂ := fun w => F w - airyProfile w
    have hg_sup : ∀ w ∈ closedBall (0 : ℂ) (R₁ + 1),
        ‖g w‖ ≤ C_sup * E ^ (1 / 6 : ℝ) := by
      intro w hw
      have hw_M : w ∈ closedBall (0 : ℂ) M := closedBall_subset_closedBall hR₁_M hw
      have hw_R2 : w ∈ closedBall (0 : ℂ) (R / 2) := closedBall_subset_closedBall hM_le_R2 hw_M
      set a₀ : ℝ := ((F w₀ - quantPrincipalSum F N w₀) / airyExtremal w₀).re
      have hid : g w = ((a₀ - (2 * LStar)⁻¹ : ℝ) : ℂ) * airyExtremal w +
          quantPrincipalSum F N w +
          (F w - ((a₀ : ℂ) * airyExtremal w + quantPrincipalSum F N w)) := by
        dsimp only [g]
        rw [airyProfile_eq_div_two_LStar, div_eq_inv_mul]
        push_cast; ring
      rw [hid]
      have ht1 := norm_add_le
        (((a₀ - (2 * LStar)⁻¹ : ℝ) : ℂ) * airyExtremal w + quantPrincipalSum F N w)
        (F w - ((a₀ : ℂ) * airyExtremal w + quantPrincipalSum F N w))
      have ht2 := norm_add_le (((a₀ - (2 * LStar)⁻¹ : ℝ) : ℂ) * airyExtremal w)
        (quantPrincipalSum F N w)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht2
      have hb1 : |a₀ - (2 * LStar)⁻¹| * ‖airyExtremal w‖ ≤ C_a * H_M * E ^ (1 / 6 : ℝ) :=
        (mul_le_mul ha₀_pin (hH_bd w hw_M) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hb2 : ‖quantPrincipalSum F N w‖ ≤ K_SM * C_sum * E ^ (1 / 6 : ℝ) :=
        (hS_supM F N hw_M).trans ((mul_le_mul_of_nonneg_left htot_sum hK_SM_pos.le).trans_eq (by ring))
      have hw_dist : ‖w - w₀‖ ≤ M + 4 := by
        have h1 := norm_sub_le w w₀; have h2 : ‖w‖ ≤ M := mem_closedBall_zero_iff.mp hw_M
        have h3 : ‖w₀‖ < 4 := by dsimp [w₀]; rw [Complex.norm_real, Real.norm_eq_abs]; exact quantMidpoint_bounds.2.2.1
        linarith only [h1, h2, h3]
      have hb3 : ‖F w - ((a₀ : ℂ) * airyExtremal w + quantPrincipalSum F N w)‖ ≤
          400 * C_circ * (M + 4) * H_M * E ^ (1 / 6 : ℝ) := by
        have p1 : 200 * C_circ * R ^ (-(1 / 2 : ℝ)) ≤ 200 * C_circ * (2 * E ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hR_mhalf (by positivity)
        have p2 := mul_le_mul (mul_le_mul p1 hw_dist (norm_nonneg _) (by positivity))
          (hH_bd w hw_M) (norm_nonneg _) (by positivity)
        exact (hML_bd w hw_R2).trans (p2.trans_eq (by ring))
      dsimp only [C_sup]
      linarith only [ht1, ht2, hb1, hb2, hb3]
    -- Cauchy derivative estimates on `closedBall z 1 ⊆ closedBall 0 (R₁ + 1)`
    have hR₁_A2 : R₁ + 1 ≤ A ^ 2 := by
      have hR_nn : 0 ≤ R := by linarith only [hM_pos, hM_le_R2]
      linarith only [hR₁_M, hM_le_R2, hR_le_A2, hR_nn]
    have hF_an_R1 : AnalyticOnNhd ℂ F (closedBall (0 : ℂ) (R₁ + 1)) :=
      hF.analytic.mono (closedBall_subset_closedBall hR₁_A2)
    have hG_an_R1 : AnalyticOnNhd ℂ airyProfile (closedBall (0 : ℂ) (R₁ + 1)) :=
      ((analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
        (normProfile_differentiable airyExtremalProfile).differentiableOn).mono (subset_univ _)
    have hg_an : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) (R₁ + 1)) := hF_an_R1.sub hG_an_R1
    have hz_R11 : z ∈ closedBall (0 : ℂ) (R₁ + 1) :=
      closedBall_subset_closedBall (by linarith only) hz
    have hsub_z : closedBall z 1 ⊆ closedBall (0 : ℂ) (R₁ + 1) := fun w hw => by
      rw [mem_closedBall_zero_iff]
      rw [mem_closedBall, dist_eq_norm] at hw
      have hzn : ‖z‖ ≤ R₁ := mem_closedBall_zero_iff.mp hz
      have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - z) z
      linarith only [htri, hw, hzn]
    have hdiff_z : DiffContOnCl ℂ g (ball z 1) :=
      ⟨hg_an.differentiableOn.mono (ball_subset_closedBall.trans hsub_z),
        (hg_an.mono hsub_z).continuousOn.mono closure_ball_subset_closedBall⟩
    have hS_z : ∀ w ∈ sphere z 1, ‖g w‖ ≤ C_sup * E ^ (1 / 6 : ℝ) := fun w hw =>
      hg_sup w (hsub_z (sphere_subset_closedBall hw))
    have hd1 : ‖deriv F z - deriv airyProfile z‖ ≤ C_sup * E ^ (1 / 6 : ℝ) := by
      have hderiv_g : HasDerivAt g (deriv F z - deriv airyProfile z) z :=
        (hF_an_R1 z hz_R11).differentiableAt.hasDerivAt.sub
          (normProfile_differentiable airyExtremalProfile z).hasDerivAt
      rw [← hderiv_g.deriv]
      have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hdiff_z hS_z
      rwa [div_one] at hc
    refine ⟨hg_sup z hz_R11, hd1, fun k => ?_⟩
    have hck := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k one_pos hdiff_z hS_z
    simpa only [one_pow, div_one, mul_assoc] using hck

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airy_densityHyp_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_densityHyp_rates

end FormalResearch.ModularBootstrap.Rigidity
