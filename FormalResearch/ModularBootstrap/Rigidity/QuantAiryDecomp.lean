module

public import FormalResearch.ModularBootstrap.Rigidity.QuantAiryHardy
public import FormalResearch.ModularBootstrap.Rigidity.QuantAiryNodes
public import FormalResearch.ModularBootstrap.Rigidity.QuantAiryLandau
public import FormalResearch.ModularBootstrap.Rigidity.QuantAiryMittagLeffler
public import FormalResearch.ModularBootstrap.ConcreteBootstrap.QuantC1AiryLimit

/-!
# Quantitative Airy One-Subtraction Reconstruction Assembly (`TE.0'` on `DensityHyp`)

Source: `CFT/common/two_edge_bootstrap.tex`, Proposition `TE.0'` (`teb:quant_c1_hb`), at `(P, Q) = (1, 0)`, `N = Ai`, `m₀ = 1`, `r_∞ = 0`, on `Blowup.DensityHyp`.

Main exports:
* `airyExtremal_mass_and_neg`, `airyExtremal_tail_norm_le`, `airyExtremal_moment_integral_le`,
  `tailBound_le_inv`: real-axis mass, `O(L^{-1/2})` tail, and `O(L^{1/2})` first-moment estimates
  for `airyExtremal`.
* `airy_densityHyp_decomp`: combines the shifted nodal bound (`airy_shifted_nodal_bound`), the good-circle step
  (`airy_hardy_circle_and_budgets`), the node bounds (`airy_node_deriv_backshift`,
  `airy_node_sum_rate_sixth`, `quantPrincipalSum_bounds`), and the Mittag-Leffler step
  (`airy_mittag_leffler_decomp`) at `r = E^{-2/3}` (`E = quantAiryEps A ς d η_tr`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special
open FormalResearch.ModularBootstrap.Blowup
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FiveTerm

/-! ### Section 1: Real-Axis Mass, Tail, and Moment Estimates for `airyExtremal` -/

/-- Exact total `L¹` mass `2 L_*` and negative-part mass `L_*` of `airyExtremal` on `ℝ`. -/
lemma airyExtremal_mass_and_neg :
    (∫ x : ℝ, ‖airyExtremal (x : ℂ)‖) = 2 * LStar ∧
    (∫ x : ℝ, max 0 (-(airyExtremal (x : ℂ)).re)) = LStar := by
  have hmass : profileMass airyExtremal = 2 * LStar := by
    have hL := LStar_eq_half_norm_integral
    rw [integral_norm_localExtremalC] at hL
    unfold profileMass
    linarith only [hL]
  have hneg := airyExtremalProfile.neg_half
  rw [hmass] at hneg
  exact ⟨hmass, by linarith only [hneg]⟩

/-- Quantitative `O(L^{-1/2})` `L¹` tail bound for `airyExtremal` outside `[-L, L]` (`1 ≤ L`). -/
lemma airyExtremal_tail_norm_le :
    ∃ K_tail : ℝ, 0 < K_tail ∧
      ∀ {L : ℝ}, 1 ≤ L →
        (∫ x : ℝ, ‖airyExtremal (x : ℂ)‖) - (∫ x in (-L)..L, ‖airyExtremal (x : ℂ)‖) ≤
          K_tail * L ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨K_ext, hK_pos, hK_ext⟩ := airyExtremal_real_decay
  refine ⟨4 * K_ext, by positivity, fun {L} hL1 => ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hint_norm : Integrable (fun x : ℝ => ‖airyExtremal (x : ℂ)‖) :=
    airyExtremal_integrable.norm
  have hcont_norm : Continuous (fun x : ℝ => ‖airyExtremal (x : ℂ)‖) :=
    (differentiable_airyExtremal.continuous.comp continuous_ofReal).norm
  have h_pos_wing : ∀ {T : ℝ}, L ≤ T →
      ∫ x in L..T, ‖airyExtremal (x : ℂ)‖ ≤ 2 * K_ext * L ^ (-(1 / 2 : ℝ)) := by
    intro T hLT
    have hcont_maj : ContinuousOn (fun x : ℝ => K_ext * x ^ (-(3 / 2 : ℝ))) (Icc L T) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx =>
        Or.inl (lt_of_lt_of_le hL_pos hx.1).ne')
    have hmono : (∫ x in L..T, ‖airyExtremal (x : ℂ)‖) ≤
        ∫ x in L..T, K_ext * x ^ (-(3 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hLT
        (hcont_norm.intervalIntegrable L T)
        (hcont_maj.intervalIntegrable_of_Icc hLT) fun x hx => ?_
      have hx_pos : 0 < x := lt_of_lt_of_le hL_pos hx.1
      have h1 : x ≤ 1 + |x| := by rw [abs_of_pos hx_pos]; linarith only
      exact (hK_ext x).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx_pos h1 (by norm_num)) hK_pos.le)
    have hderiv : ∀ x ∈ Set.uIcc L T,
        HasDerivAt (fun t : ℝ => -2 * K_ext * t ^ (-(1 / 2 : ℝ)))
          (K_ext * x ^ (-(3 / 2 : ℝ))) x := fun x hx => by
      rw [Set.uIcc_of_le hLT] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hL_pos hx.1
      have hd := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hx_pos.ne')).const_mul
        (-2 * K_ext)
      refine hd.congr_deriv ?_
      norm_num
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_maj.intervalIntegrable_of_Icc hLT)
    have hT_nn : 0 ≤ 2 * K_ext * T ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (hL_pos.le.trans hLT) _)
    linarith only [hmono, hftc, hT_nn]
  have h_neg_wing : ∀ {T : ℝ}, L ≤ T →
      ∫ x in (-T)..(-L), ‖airyExtremal (x : ℂ)‖ ≤ 2 * K_ext * L ^ (-(1 / 2 : ℝ)) := by
    intro T hLT
    have hcont_abs : ContinuousOn (fun x : ℝ => K_ext * |x| ^ (-(3 / 2 : ℝ))) (Icc (-T) (-L)) := by
      refine continuousOn_const.mul (ContinuousOn.rpow_const continuous_abs.continuousOn ?_)
      intro x hx
      refine Or.inl (abs_ne_zero.mpr ?_)
      linarith only [hx.2, hL_pos]
    have hmono : (∫ x in (-T)..(-L), ‖airyExtremal (x : ℂ)‖) ≤
        ∫ x in (-T)..(-L), K_ext * |x| ^ (-(3 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_on (by linarith only [hLT])
        (hcont_norm.intervalIntegrable (-T) (-L))
        (hcont_abs.intervalIntegrable_of_Icc (by linarith only [hLT])) fun x hx => ?_
      have habs_pos : 0 < |x| := abs_pos.mpr (by linarith only [hx.2, hL_pos])
      exact (hK_ext x).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos habs_pos (by linarith only) (by norm_num)) hK_pos.le)
    have hcomp : (∫ x in L..T, K_ext * |-x| ^ (-(3 / 2 : ℝ))) =
        ∫ x in (-T)..(-L), K_ext * |x| ^ (-(3 / 2 : ℝ)) :=
      intervalIntegral.integral_comp_neg (fun x : ℝ => K_ext * |x| ^ (-(3 / 2 : ℝ)))
    simp only [abs_neg] at hcomp
    rw [← hcomp] at hmono
    have hcongr : ∀ x ∈ Set.uIcc L T,
        K_ext * |x| ^ (-(3 / 2 : ℝ)) = K_ext * x ^ (-(3 / 2 : ℝ)) := fun x hx => by
      rw [Set.uIcc_of_le hLT] at hx
      rw [abs_of_pos (lt_of_lt_of_le hL_pos hx.1)]
    rw [intervalIntegral.integral_congr hcongr] at hmono
    have hcont_pos : ContinuousOn (fun x : ℝ => K_ext * x ^ (-(3 / 2 : ℝ))) (Icc L T) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx =>
        Or.inl (lt_of_lt_of_le hL_pos hx.1).ne')
    have hderiv : ∀ x ∈ Set.uIcc L T,
        HasDerivAt (fun t : ℝ => -2 * K_ext * t ^ (-(1 / 2 : ℝ)))
          (K_ext * x ^ (-(3 / 2 : ℝ))) x := fun x hx => by
      rw [Set.uIcc_of_le hLT] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hL_pos hx.1
      refine ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hx_pos.ne')).const_mul
        (-2 * K_ext)).congr_deriv ?_
      norm_num
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_pos.intervalIntegrable_of_Icc hLT)
    have hT_nn : 0 ≤ 2 * K_ext * T ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (hL_pos.le.trans hLT) _)
    linarith only [hmono, hftc, hT_nn]
  have htend : Tendsto (fun T : ℝ => ∫ x in (-T)..T, ‖airyExtremal (x : ℂ)‖) atTop
      (𝓝 (∫ x : ℝ, ‖airyExtremal (x : ℂ)‖)) :=
    intervalIntegral_tendsto_integral hint_norm tendsto_neg_atTop_atBot tendsto_id
  have hev : ∀ᶠ T : ℝ in atTop,
      ∫ x in (-T)..T, ‖airyExtremal (x : ℂ)‖ ≤
        (∫ x in (-L)..L, ‖airyExtremal (x : ℂ)‖) + 4 * K_ext * L ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop L] with T hLT
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_norm.intervalIntegrable (μ := volume) (-T) (-L))
      (hcont_norm.intervalIntegrable (μ := volume) (-L) L)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_norm.intervalIntegrable (μ := volume) (-T) L)
      (hcont_norm.intervalIntegrable (μ := volume) L T)
    have hw1 := h_neg_wing hLT
    have hw2 := h_pos_wing hLT
    linarith only [h1, h2, hw1, hw2]
  have hlim := le_of_tendsto htend hev
  linarith only [hlim]

/-- Quantitative `O(L^{1/2})` first-moment bound for `‖x - w₀‖ * ‖airyExtremal x‖` on `[-L, L]`
(`1 ≤ L`, `w₀ = quantMidpoint`). -/
lemma airyExtremal_moment_integral_le :
    ∃ K_mom : ℝ, 0 < K_mom ∧
      ∀ {L : ℝ}, 1 ≤ L →
        ∫ x in (-L)..L, ‖(x : ℂ) - (quantMidpoint : ℂ)‖ * ‖airyExtremal (x : ℂ)‖ ≤
          K_mom * L ^ (1 / 2 : ℝ) := by
  obtain ⟨K_ext, hK_pos, hK_ext⟩ := airyExtremal_real_decay
  refine ⟨32 * K_ext, by positivity, fun {L} hL1 => ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hw₀_abs : |quantMidpoint| < 4 := quantMidpoint_bounds.2.2.1
  let f_lhs : ℝ → ℝ := fun x => ‖(x : ℂ) - (quantMidpoint : ℂ)‖ * ‖airyExtremal (x : ℂ)‖
  let f_maj : ℝ → ℝ := fun x => 4 * K_ext * (1 + |x|) ^ (-(1 / 2 : ℝ))
  have hcont_lhs : Continuous f_lhs :=
    ((continuous_ofReal.sub continuous_const).norm).mul
      ((differentiable_airyExtremal.continuous.comp continuous_ofReal).norm)
  have hcont_maj : Continuous f_maj := by
    refine continuous_const.mul (Continuous.rpow_const (continuous_const.add continuous_abs) ?_)
    intro x
    exact Or.inl (by positivity)
  have hpt : ∀ x : ℝ, f_lhs x ≤ f_maj x := fun x => by
    dsimp only [f_lhs, f_maj]
    have hdist : ‖(x : ℂ) - (quantMidpoint : ℂ)‖ ≤ 4 * (1 + |x|) := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have htri : |x - quantMidpoint| ≤ |x| + |quantMidpoint| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-quantMidpoint)
      have habs_nn := abs_nonneg x
      linarith only [htri, hw₀_abs, habs_nn]
    have hx1 : 0 < 1 + |x| := by positivity
    have hpow : (1 + |x|) * (1 + |x|) ^ (-(3 / 2 : ℝ)) = (1 + |x|) ^ (-(1 / 2 : ℝ)) := by
      nth_rewrite 1 [← Real.rpow_one (1 + |x|)]
      rw [← Real.rpow_add hx1]
      norm_num
    have hm := mul_le_mul hdist (hK_ext x) (norm_nonneg _) (by positivity)
    calc ‖(x : ℂ) - (quantMidpoint : ℂ)‖ * ‖airyExtremal (x : ℂ)‖
        ≤ (4 * (1 + |x|)) * (K_ext * (1 + |x|) ^ (-(3 / 2 : ℝ))) := hm
      _ = 4 * K_ext * ((1 + |x|) * (1 + |x|) ^ (-(3 / 2 : ℝ))) := by ring
      _ = 4 * K_ext * (1 + |x|) ^ (-(1 / 2 : ℝ)) := by rw [hpow]
  have hmono := intervalIntegral.integral_mono_on (by linarith only [hL_pos] : -L ≤ L)
    (hcont_lhs.intervalIntegrable (μ := volume) (-L) L)
    (hcont_maj.intervalIntegrable (μ := volume) (-L) L)
    fun x _ => hpt x
  have hpos_half : ∫ x in (0 : ℝ)..L, f_maj x ≤ 16 * K_ext * L ^ (1 / 2 : ℝ) := by
    have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        f_maj x = 4 * K_ext * (1 + x) ^ (-(1 / 2 : ℝ)) := fun x hx => by
      rw [Set.uIcc_of_le hL_pos.le] at hx
      dsimp only [f_maj]
      rw [abs_of_nonneg hx.1]
    rw [intervalIntegral.integral_congr hcongr]
    have hcont_p : ContinuousOn (fun x : ℝ => 4 * K_ext * (1 + x) ^ (-(1 / 2 : ℝ))) (Icc 0 L) :=
      continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
        fun x hx => Or.inl (by linarith only [hx.1]))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun t : ℝ => 8 * K_ext * (1 + t) ^ (1 / 2 : ℝ))
          (4 * K_ext * (1 + x) ^ (-(1 / 2 : ℝ))) x := fun x hx => by
      rw [Set.uIcc_of_le hL_pos.le] at hx
      have h1x : 0 < 1 + x := by linarith only [hx.1]
      have hd := (((hasDerivAt_id' x).const_add 1).rpow_const (p := (1 / 2 : ℝ))
        (Or.inl h1x.ne')).const_mul (8 * K_ext)
      refine hd.congr_deriv ?_
      norm_num
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_p.intervalIntegrable_of_Icc hL_pos.le)
    have h1L_le : (1 + L) ^ (1 / 2 : ℝ) ≤ 2 * L ^ (1 / 2 : ℝ) := by
      have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [← Real.sqrt_eq_rpow]
        norm_num
      calc (1 + L) ^ (1 / 2 : ℝ) ≤ (4 * L) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith only [hL1]) (by norm_num)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hL_pos.le
        _ = 2 * L ^ (1 / 2 : ℝ) := by rw [h4]
    have h0_nn : 0 ≤ 8 * K_ext * (1 + (0 : ℝ)) ^ (1 / 2 : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1L_le (show (0 : ℝ) ≤ 8 * K_ext by positivity)
    linarith only [hftc, h0_nn, hmul]
  have hneg_half : ∫ x in (-L)..(0 : ℝ), f_maj x = ∫ x in (0 : ℝ)..L, f_maj x := by
    have hcomp : (∫ x in (0 : ℝ)..L, f_maj (-x)) = ∫ x in (-L)..(-(0 : ℝ)), f_maj x :=
      intervalIntegral.integral_comp_neg f_maj
    have heven : ∀ x : ℝ, f_maj (-x) = f_maj x := fun x => by dsimp only [f_maj]; rw [abs_neg]
    simp_rw [heven, neg_zero] at hcomp
    exact hcomp.symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont_maj.intervalIntegrable (μ := volume) (-L) 0)
    (hcont_maj.intervalIntegrable (μ := volume) 0 L)
  linarith only [hmono, hsplit, hneg_half, hpos_half]

/-- Exponential positive-ray tail `tailBound C₀ L` is bounded by `(36 / 25) * C₀ * L⁻¹`. -/
lemma tailBound_le_inv {C₀ L : ℝ} (hC0 : 0 < C₀) (hL : 0 < L) :
    tailBound C₀ L ≤ (36 / 25 : ℝ) * C₀ * L⁻¹ := by
  unfold tailBound
  have hexp_ge : (5 / 6 : ℝ) * L ≤ Real.exp ((5 / 6 : ℝ) * L) := by
    have := Real.add_one_le_exp ((5 / 6 : ℝ) * L)
    linarith only [this]
  have hexp_inv : Real.exp (-(5 / 6 : ℝ) * L) ≤ ((5 / 6 : ℝ) * L)⁻¹ := by
    rw [show -(5 / 6 : ℝ) * L = -((5 / 6 : ℝ) * L) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp_ge
  calc (6 / 5 : ℝ) * C₀ * Real.exp (-(5 / 6 : ℝ) * L)
      ≤ (6 / 5 : ℝ) * C₀ * ((5 / 6 : ℝ) * L)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_inv (by positivity)
    _ = (36 / 25 : ℝ) * C₀ * L⁻¹ := by field_simp [hL.ne']; ring

/-! ### Section 2: Combined Decomposition on `DensityHyp` -/

/-- **Proposition `TE.0'` decomposition on `Blowup.DensityHyp`**
(`CFT/common/two_edge_bootstrap.tex`, `teb:quant_c1_hb`, at `m₀ = 1`, `N = Ai`,
`r_∞ = 0`):
at `r = E^{-2/3}` (`E = quantAiryEps A ς d η_tr`), for `0 < E ≤ ε_dec(C₀)`, there exist a good
Airy circle `R ∈ [(8/9) r, 2 r]` (`16 ≤ R ≤ A²`) and `N : ℕ` (`LowerGoodCircle N R`) such that:
* the good-circle `L¹` ratio is bounded by `C_circ(C₀)`;
* the node jet sum `‖F(a₁)‖ + ∑_{j=2}^N (X_j^{-1/2} ‖F'(a_j)‖ + ‖F(a_j)‖)` is bounded by
  `C_sum(C₀) * E^{1/6}`;
* `‖F(a₁)‖ ≤ C_node(C₀) * E`;
* `a₀ = Re ((F w₀ - quantPrincipalSum F N w₀) / airyExtremal w₀) ≥ -C_neg(C₀) * E^{1/6}` at
  `w₀ = quantMidpoint`;
* the subtracted Cauchy error `F w - (a₀ * airyExtremal w + quantPrincipalSum F N w)` satisfies
  `‖E_R(w)‖ ≤ 200 * C_circ(C₀) * R^{-1/2} * ‖w - w₀‖ * ‖airyExtremal w‖` on `closedBall 0 (R / 2)`. -/
theorem airy_densityHyp_decomp {C₀ : ℝ} (hC0 : 0 < C₀) :
    ∃ (ε_dec C_circ C_node C_sum C_neg : ℝ),
      0 < ε_dec ∧ 0 < C_circ ∧ 0 < C_node ∧ 0 < C_sum ∧ 0 < C_neg ∧
      ∀ {A ς d η_tr uT : ℝ} {F : ℂ → ℂ},
        2 ≤ A → 0 ≤ ς → 0 ≤ d → 0 ≤ η_tr →
        DensityHyp C₀ (A ^ 2) ς η_tr F uT →
        airyZero 1 - d ≤ uT →
        0 < quantAiryEps A ς d η_tr →
        quantAiryEps A ς d η_tr ≤ ε_dec →
        let E := quantAiryEps A ς d η_tr
        let r := E ^ (-(2 / 3 : ℝ))
        let w₀ : ℂ := (quantMidpoint : ℂ)
        ‖F (airyZero 1 : ℂ)‖ ≤ C_node * E ∧
        ∃ (R : ℝ) (N : ℕ),
          113 ≤ r ∧ 16 ≤ R ∧ (8 / 9 : ℝ) * r ≤ R ∧ R ≤ 2 * r ∧ R ≤ A ^ 2 ∧
          LowerGoodCircle N R ∧
          (‖F (airyZero 1 : ℂ)‖ +
            ∑ j ∈ Finset.Icc 2 N,
              ((1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ +
                ‖F (airyZero j : ℂ)‖)) ≤ C_sum * E ^ (1 / 6 : ℝ) ∧
          -C_neg * E ^ (1 / 6 : ℝ) ≤
            ((F w₀ - quantPrincipalSum F N w₀) / airyExtremal w₀).re ∧
          ∀ w ∈ closedBall (0 : ℂ) (R / 2),
            ‖F w - ((((F w₀ - quantPrincipalSum F N w₀) / airyExtremal w₀).re : ℂ) *
              airyExtremal w + quantPrincipalSum F N w)‖ ≤
              200 * C_circ * R ^ (-(1 / 2 : ℝ)) * ‖w - w₀‖ * ‖airyExtremal w‖ := by
  obtain ⟨ε_node, C_node, hε_node_pos, hC_node_pos, h_nodal⟩ := airy_shifted_nodal_bound hC0
  obtain ⟨C_circ, C_B, hC_circ_pos, hC_B_pos, h_hardy⟩ := airy_hardy_circle_and_budgets hC0
  obtain ⟨_, hS_sup_all⟩ := quantPrincipalSum_bounds
  obtain ⟨K_S4, hK_S4_pos, hS_sup4⟩ := hS_sup_all (M := 4) (by norm_num)
  set gap12 : ℝ := airyZero 1 - airyZero 2
  have hgap12_pos : 0 < gap12 := by
    dsimp [gap12]; linarith only [airyZero_strictAnti (le_rfl : 1 ≤ 1)]
  set c_star : ℝ := min (1 / 60) (gap12 / 4)
  have hc_pos : 0 < c_star := lt_min (by norm_num) (by positivity)
  have hc_60 : c_star ≤ 1 / 60 := min_le_left _ _
  have hc_gap : c_star ≤ gap12 / 4 := min_le_right _ _
  set w₀ : ℂ := (quantMidpoint : ℂ)
  set h₀ : ℝ := (airyExtremal w₀).re
  have hh₀_pos : 0 < h₀ := airyExtremal_quantMidpoint_pos.1
  set C_sum : ℝ :=
    C_node +
      (422 * c_star ^ (-2 : ℝ) * ((1 / 2 : ℝ) * C_node + (9 / 2 : ℝ) * C_B + 3 * √3 * C_B) +
        2 * √3 * C_node)
  have hC_sum_pos : 0 < C_sum := by
    dsimp [C_sum]
    have : 0 ≤ c_star ^ (-2 : ℝ) := Real.rpow_nonneg hc_pos.le _
    positivity
  set C_neg : ℝ := (K_S4 * C_sum) / h₀
  have hC_neg_pos : 0 < C_neg := div_pos (mul_pos hK_S4_pos hC_sum_pos) hh₀_pos
  set ε_dec : ℝ :=
    min (1 / 5000)
      (min ε_node
        (min (gap12 / 4) (((1 / 8 : ℝ) * c_star) ^ (3 / 2 : ℝ))))
  have hε_dec_pos : 0 < ε_dec := by
    dsimp [ε_dec]
    refine lt_min (by norm_num) (lt_min hε_node_pos (lt_min (by positivity) ?_))
    exact Real.rpow_pos_of_pos (by positivity) _
  refine ⟨ε_dec, C_circ, C_node, C_sum, C_neg, hε_dec_pos, hC_circ_pos, hC_node_pos,
    hC_sum_pos, hC_neg_pos, ?_⟩
  intro A ς d η_tr uT F hA2 hς0 hd0 hη0 hF huT hE_pos hE_le
  set δ : ℝ := quantAiryDelta A ς
  set E : ℝ := quantAiryEps A ς d η_tr
  set r : ℝ := E ^ (-(2 / 3 : ℝ))
  have hE_5000 : E ≤ 1 / 5000 := hE_le.trans (min_le_left _ _)
  have hE_1 : E ≤ 1 := hE_5000.trans (by norm_num)
  have hE_node : E ≤ ε_node :=
    hE_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hE_gap : E ≤ gap12 / 4 :=
    hE_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hE_cstar : E ≤ ((1 / 8 : ℝ) * c_star) ^ (3 / 2 : ℝ) :=
    hE_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hA_pos : 0 < A := by linarith only [hA2]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [lt_iff_not_ge]; intro hle
    have h1 := Real.exp_le_exp.mpr hle
    rw [Real.exp_log two_pos] at h1
    have h2 : Real.exp (1 / 2 : ℝ) ^ 2 < 3 := by
      rw [← Real.exp_nat_mul]; simpa using Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith only [h1, h2, Real.exp_pos (1 / 2 : ℝ)]
  have hlogA : (1 / 2 : ℝ) < Real.log A := lt_of_lt_of_le hlog2 (Real.log_le_log two_pos hA2)
  have hδ_ge_log : 40 * π * Real.log A / A ≤ δ := le_max_right _ _
  have h4ς_le_δ : 4 * ς ≤ δ := le_max_left _ _
  have hδ_pos : 0 < δ :=
    lt_of_lt_of_le (div_pos (by have := Real.pi_pos; nlinarith only [this, hlogA]) hA_pos)
      hδ_ge_log
  have hδ_le_E : δ ≤ E := by dsimp [E, quantAiryEps]; linarith only [hd0, hη0]
  have hd_le_E : d ≤ E := by dsimp [E, quantAiryEps]; linarith only [hδ_pos, hη0]
  have h60_le_AE : 60 ≤ A * E := by
    have hpi := Real.pi_gt_three
    have h1 : 60 / A ≤ 40 * π * Real.log A / A :=
      div_le_div_of_nonneg_right (by nlinarith only [hpi, hlogA]) hA_pos.le
    have h2 : 60 ≤ E * A := (div_le_iff₀ hA_pos).mp (h1.trans (hδ_ge_log.trans hδ_le_E))
    linarith only [h2]
  have hA_ge_60E : 60 * E ^ (-1 : ℝ) ≤ A := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hE_pos]
    linarith only [h60_le_AE]
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hE_pos _
  have hr113 : 113 ≤ r := by
    have h1300 : (113 : ℝ) ^ (3 / 2 : ℝ) ≤ 5000 := by
      have hsq : ((113 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 5000 ^ 2 := by
        rw [← Real.rpow_natCast ((113 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
          show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
    have hE_113 : E ≤ (113 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num)]
      exact hE_5000.trans (by rw [one_div]; exact inv_anti₀ (by positivity) h1300)
    calc (113 : ℝ) = ((113 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (-(2 / 3 : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ E ^ (-(2 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hE_pos hE_113 (by norm_num)
  have hsqrt_2r : √(2 * r) = √2 * E ^ (-(1 / 3 : ℝ)) := by
    dsimp [r]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (E ^ (-(2 / 3 : ℝ))),
      ← Real.rpow_mul hE_pos.le]
    norm_num
  have hsqrt2_le : √2 ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hA6 : 6 * √(2 * r) ≤ A := by
    rw [hsqrt_2r]
    have h1 : E ^ (-(1 / 3 : ℝ)) ≤ E ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hE_pos hE_1 (by norm_num)
    have h2 : 6 * (√2 * E ^ (-(1 / 3 : ℝ))) ≤ 9 * E ^ (-(1 / 3 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hsqrt2_le (Real.rpow_nonneg hE_pos.le (-(1 / 3 : ℝ)))
      linarith only [hm]
    have h3 : 9 * E ^ (-(1 / 3 : ℝ)) ≤ 60 * E ^ (-1 : ℝ) := by
      have := Real.rpow_pos_of_pos hE_pos (-1 : ℝ)
      nlinarith only [h1, this]
    linarith only [h2, h3, hA_ge_60E]
  have hς_r : (ς + A ^ (-(1 / 2 : ℝ))) * √(2 * r) ≤ 1 := by
    have hς_half : ς ≤ E ^ (1 / 2 : ℝ) := by
      have h1 : ς ≤ E := by linarith only [h4ς_le_δ, hδ_le_E, hς0]
      refine h1.trans ?_
      nth_rewrite 1 [← Real.rpow_one E]
      exact Real.rpow_le_rpow_of_exponent_ge hE_pos hE_1 (by norm_num)
    have hA_mhalf : A ^ (-(1 / 2 : ℝ)) ≤ E ^ (1 / 2 : ℝ) := by
      have hA_inv : A⁻¹ ≤ E :=
        (inv_le_iff_one_le_mul₀ hA_pos).mpr (by linarith only [h60_le_AE])
      calc A ^ (-(1 / 2 : ℝ)) = (A⁻¹) ^ (1 / 2 : ℝ) := by
            rw [Real.inv_rpow hA_pos.le, Real.rpow_neg hA_pos.le]
        _ ≤ E ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (inv_nonneg.mpr hA_pos.le) hA_inv (by norm_num)
    rw [hsqrt_2r]
    have hprod : E ^ (1 / 2 : ℝ) * E ^ (-(1 / 3 : ℝ)) = E ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hE_pos]; norm_num
    have hE16 : E ^ (1 / 6 : ℝ) ≤ 1 / 4 := by
      have h46 : (1 / 5000 : ℝ) ≤ (1 / 4 : ℝ) ^ (6 : ℝ) := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      calc E ^ (1 / 6 : ℝ) ≤ ((1 / 4 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hE_pos.le (hE_5000.trans h46) (by norm_num)
        _ = 1 / 4 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have hm1 : (ς + A ^ (-(1 / 2 : ℝ))) * (√2 * E ^ (-(1 / 3 : ℝ))) ≤
        (2 * E ^ (1 / 2 : ℝ)) * ((3 / 2 : ℝ) * E ^ (-(1 / 3 : ℝ))) :=
      mul_le_mul (by linarith only [hς_half, hA_mhalf])
        (mul_le_mul_of_nonneg_right hsqrt2_le (Real.rpow_nonneg hE_pos.le _))
        (by positivity) (by positivity)
    have hm2 : (2 * E ^ (1 / 2 : ℝ)) * ((3 / 2 : ℝ) * E ^ (-(1 / 3 : ℝ))) =
        3 * E ^ (1 / 6 : ℝ) := by rw [← hprod]; ring
    linarith only [hm1, hm2, hE16]
  obtain ⟨hFa1_bd, hband_nn, hS1_all⟩ :=
    h_nodal hA2 hς0 hd0 hη0 hF huT hE_pos hE_node
  obtain ⟨⟨R, N, hR_lo, hR_hi, hgood, hcirc_bd⟩, hb_pos, hB_sum_all, hb_c2⟩ :=
    h_hardy hr113 hA6 hς0 hς_r hF
  have hR16 : 16 ≤ R := by linarith only [hR_lo, hr113]
  have h2r_A2 : 72 * r ≤ A ^ 2 := by
    have hsq : (6 * √(2 * r)) ^ 2 ≤ A ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA6 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith only [hsq]
  have hR_le_A2 : R ≤ A ^ 2 := by linarith only [hR_hi, h2r_A2, hr113]
  have hIcc_2r : ∀ j ∈ Finset.Icc 2 N, 2 ≤ j ∧ |airyZero j| ≤ 2 * r := fun j hj => by
    obtain ⟨hj2, hjN⟩ := Finset.mem_Icc.mp hj
    exact ⟨hj2, ((hgood.2 j (by omega)).mp hjN).le.trans hR_hi⟩
  have hnode_each : ∀ j ∈ Finset.Icc 2 N,
      let X := 1 + |airyZero j|
      let v_j := (F ((airyZero j + δ : ℝ) : ℂ)).re
      let C₃ := 422 * c_star ^ (-2 : ℝ)
      ‖deriv F (airyZero j : ℂ)‖ ≤
        C₃ * (X ^ (3 / 4 : ℝ) * √(quantLocalBudget F A ς j * v_j) +
          δ * X ^ (3 / 2 : ℝ) * quantLocalBudget F A ς j) ∧
      ‖F (airyZero j : ℂ)‖ ≤
        2 * v_j + C₃ * δ ^ 2 * X ^ (3 / 2 : ℝ) * quantLocalBudget F A ς j := by
    intro j hj
    obtain ⟨hj2, hj_2r⟩ := hIcc_2r j hj
    set X : ℝ := 1 + |airyZero j|
    have hX_ge1 : 1 ≤ X := by dsimp [X]; linarith only [abs_nonneg (airyZero j)]
    have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX_ge1
    have hX_le_3r : X ≤ 3 * r := by dsimp [X]; linarith only [hj_2r, hr113]
    set ρ_j : ℝ := c_star * X ^ (-(1 / 2 : ℝ))
    have hρ_le_c : ρ_j ≤ c_star := by
      dsimp [ρ_j]
      exact mul_le_of_le_one_right hc_pos.le
        (Real.rpow_le_one_of_one_le_of_nonpos hX_ge1 (by norm_num))
    have hρ_le1 : ρ_j ≤ 1 := hρ_le_c.trans (hc_60.trans (by norm_num))
    have hδ_hi_j : δ ≤ (1 / 4 : ℝ) * c_star * X ^ (-(1 / 2 : ℝ)) := by
      have hXm : (1 / 2 : ℝ) * E ^ (1 / 3 : ℝ) ≤ X ^ (-(1 / 2 : ℝ)) := by
        have h1 : (3 * E ^ (-(2 / 3 : ℝ))) ^ (-(1 / 2 : ℝ)) ≤ X ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hX_pos hX_le_3r (by norm_num)
        rw [Real.mul_rpow (by norm_num) hr_pos.le, ← Real.rpow_mul hE_pos.le] at h1
        have h3_lo : (1 / 2 : ℝ) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div,
            inv_le_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num)),
            ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        rw [show -(2 / 3 : ℝ) * -(1 / 2 : ℝ) = 1 / 3 by norm_num] at h1
        exact (mul_le_mul_of_nonneg_right h3_lo (Real.rpow_nonneg hE_pos.le _)).trans h1
      have hE23 : E ^ (2 / 3 : ℝ) ≤ (1 / 8 : ℝ) * c_star := by
        calc E ^ (2 / 3 : ℝ) ≤ (((1 / 8 : ℝ) * c_star) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
              Real.rpow_le_rpow hE_pos.le hE_cstar (by norm_num)
          _ = (1 / 8 : ℝ) * c_star := by rw [← Real.rpow_mul (by positivity)]; norm_num
      have hE_split : E = E ^ (2 / 3 : ℝ) * E ^ (1 / 3 : ℝ) := by
        nth_rewrite 1 [← Real.rpow_one E]; rw [← Real.rpow_add hE_pos]; norm_num
      calc δ ≤ E := hδ_le_E
        _ = E ^ (2 / 3 : ℝ) * E ^ (1 / 3 : ℝ) := hE_split
        _ ≤ ((1 / 8 : ℝ) * c_star) * E ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hE23 (Real.rpow_nonneg hE_pos.le _)
        _ = (1 / 4 : ℝ) * c_star * ((1 / 2 : ℝ) * E ^ (1 / 3 : ℝ)) := by ring
        _ ≤ (1 / 4 : ℝ) * c_star * X ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hXm (by positivity)
    have hsub_dom : closedBall (airyZero j : ℂ) ρ_j ⊆ closedBall (0 : ℂ) (A ^ 2) := fun z hz => by
      rw [mem_closedBall_zero_iff]
      rw [mem_closedBall, dist_eq_norm] at hz
      have htri : ‖z‖ ≤ ‖z - (airyZero j : ℂ)‖ + ‖(airyZero j : ℂ)‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - (airyZero j : ℂ)) (airyZero j : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      linarith only [htri, hz, hj_2r, hρ_le1, h2r_A2, hr113]
    have hReal_j : ∀ t ∈ Icc (airyZero j - ρ_j) (airyZero j + ρ_j), (F (t : ℂ)).im = 0 :=
      fun t ht => hF.real t ⟨by
        have : -|airyZero j| ≤ airyZero j := neg_abs_le _
        linarith only [ht.1, this, hj_2r, hρ_le1, h2r_A2, hr113],
        by
        have : airyZero j ≤ |airyZero j| := le_abs_self _
        linarith only [ht.2, this, hj_2r, hρ_le1, h2r_A2, hr113]⟩
    have hnn_j : ∀ t ∈ Icc (airyZero j + δ - (1 / 2 : ℝ) * c_star * X ^ (-(1 / 2 : ℝ)))
        (airyZero j + δ + (1 / 2 : ℝ) * c_star * X ^ (-(1 / 2 : ℝ))), 0 ≤ (F (t : ℂ)).re := by
      intro t ht
      have haj_a2 : airyZero j ≤ airyZero 2 := airyZero_anti (by omega) hj2
      have hδd_E : δ + d ≤ E := by dsimp [E, quantAiryEps]; linarith only [hη0]
      have hhalf_ρ : (1 / 2 : ℝ) * c_star * X ^ (-(1 / 2 : ℝ)) = (1 / 2 : ℝ) * ρ_j := by
        dsimp [ρ_j]; ring
      have ht_uT : t ≤ uT := by
        dsimp [gap12] at hE_gap hc_gap hgap12_pos
        linarith only [ht.2, hhalf_ρ, haj_a2, hρ_le_c, hc_gap, hδd_E, hE_gap, hgap12_pos, huT]
      have ht_dom : t ∈ Icc (-(A ^ 2)) (A ^ 2) := ⟨by
        have h1 : -|airyZero j| ≤ airyZero j := neg_abs_le _
        linarith only [ht.1, h1, hhalf_ρ, hδ_pos, hj_2r, hρ_le1, h2r_A2, hr113],
        by
        have h1 : airyZero j < 0 := airyZero_neg j
        linarith only [ht.2, h1, hhalf_ρ, hδ_le_E, hE_1, hρ_le1, h2r_A2, hr113]⟩
      exact hF.nonneg t ht_dom ht_uT
    exact airy_node_deriv_backshift hc_pos hc_60 (hb_pos j) hδ_pos.le hδ_hi_j
      (hF.analytic.mono hsub_dom) hReal_j hnn_j
      (fun z hz => (hb_c2 hj2 hj_2r hc_pos hc_60 hz).1)
      (fun z hz => (hb_c2 hj2 hj_2r hc_pos hc_60 hz).2.2)
  have hband_sum_sixth : ∑ j ∈ Finset.Icc 2 N,
      ((1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ +
        ‖F (airyZero j : ℂ)‖) ≤
      (422 * c_star ^ (-2 : ℝ) * ((1 / 2 : ℝ) * C_node + (9 / 2 : ℝ) * C_B + 3 * √3 * C_B) +
        2 * √3 * C_node) * E ^ (1 / 6 : ℝ) :=
    airy_node_sum_rate_sixth hc_pos hE_pos hE_1 hδ_pos.le hδ_le_E hC_node_pos.le hC_B_pos.le
      (fun j hj => (hIcc_2r j hj).2)
      (fun j _ => (hb_pos j).le)
      (fun j hj => hband_nn j (hIcc_2r j hj).1
        ((hIcc_2r j hj).2.trans (by linarith only [h2r_A2, hr113])))
      (hS1_all (Finset.Icc 2 N) hIcc_2r)
      (hB_sum_all (Finset.Icc 2 N) hIcc_2r)
      hnode_each
  have hFa1_sixth : ‖F (airyZero 1 : ℂ)‖ ≤ C_node * E ^ (1 / 6 : ℝ) := by
    have hE16 : E ≤ E ^ (1 / 6 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one E]
      exact Real.rpow_le_rpow_of_exponent_ge hE_pos hE_1 (by norm_num)
    exact hFa1_bd.trans (mul_le_mul_of_nonneg_left hE16 hC_node_pos.le)
  have htot_sum : ‖F (airyZero 1 : ℂ)‖ +
      ∑ j ∈ Finset.Icc 2 N,
        ((1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * ‖deriv F (airyZero j : ℂ)‖ +
          ‖F (airyZero j : ℂ)‖) ≤ C_sum * E ^ (1 / 6 : ℝ) := by
    dsimp only [C_sum]; linarith only [hFa1_sixth, hband_sum_sixth]
  have hw₀_mem4 : w₀ ∈ closedBall (0 : ℂ) 4 := by
    rw [mem_closedBall_zero_iff]; dsimp [w₀]
    rw [Complex.norm_real, Real.norm_eq_abs]; exact quantMidpoint_bounds.2.2.1.le
  have hSR_w₀ : ‖quantPrincipalSum F N w₀‖ ≤ K_S4 * C_sum * E ^ (1 / 6 : ℝ) :=
    (hS_sup4 F N hw₀_mem4).trans
      ((mul_le_mul_of_nonneg_left htot_sum hK_S4_pos.le).trans_eq (by ring))
  have hML := airy_mittag_leffler_decomp hR16 hgood
    (hF.analytic.mono (closedBall_subset_closedBall hR_le_A2))
    (fun x hx => hF.real x (Icc_subset_Icc (by linarith only [hR_le_A2]) hR_le_A2 hx))
  set a₀ : ℝ := ((F w₀ - quantPrincipalSum F N w₀) / airyExtremal w₀).re
  have hw₀_lt_uT : quantMidpoint < uT := by
    have hmid : quantMidpoint = airyZero 1 - gap12 / 2 := by
      unfold quantMidpoint; dsimp [gap12]; ring
    linarith only [hmid, hd_le_E, hE_gap, hgap12_pos, huT]
  have hFw₀_nn : 0 ≤ (F w₀).re := by
    have hw₀_dom : quantMidpoint ∈ Icc (-(A ^ 2)) (A ^ 2) := by
      have hb := quantMidpoint_bounds
      exact ⟨by linarith only [hb.1, h2r_A2, hr113], by linarith only [hb.2.1, h2r_A2, hr113]⟩
    exact hF.nonneg quantMidpoint hw₀_dom hw₀_lt_uT.le
  have ha₀_neg_lo : -C_neg * E ^ (1 / 6 : ℝ) ≤ a₀ := by
    have hw₀_R2 : w₀ ∈ closedBall (0 : ℂ) (R / 2) := by
      rw [mem_closedBall_zero_iff]; dsimp [w₀]
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith only [quantMidpoint_bounds.2.2.1, hR16]
    have hML0 := hML w₀ hw₀_R2
    rw [sub_self, norm_zero] at hML0
    simp only [mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hML0
    have hre_eq : (F w₀).re = a₀ * h₀ + (quantPrincipalSum F N w₀).re := by
      have := congrArg Complex.re hML0
      simpa only [Complex.add_re, Complex.re_ofReal_mul, h₀] using this
    have hSR_re : (quantPrincipalSum F N w₀).re ≤ K_S4 * C_sum * E ^ (1 / 6 : ℝ) :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hSR_w₀)
    have ha₀h₀ : -(K_S4 * C_sum * E ^ (1 / 6 : ℝ)) ≤ a₀ * h₀ := by
      linarith only [hFw₀_nn, hre_eq, hSR_re]
    have hdiv := (div_le_iff₀ hh₀_pos).mpr ha₀h₀
    dsimp [C_neg]
    linarith only [hdiv, show -(K_S4 * C_sum * E ^ (1 / 6 : ℝ)) / h₀ =
      -(K_S4 * C_sum / h₀) * E ^ (1 / 6 : ℝ) by ring]
  refine ⟨hFa1_bd, R, N, hr113, hR16, hR_lo, hR_hi, hR_le_A2, hgood, htot_sum, ha₀_neg_lo,
    fun w hw => ?_⟩
  exact (hML w hw).trans ((mul_le_mul_of_nonneg_left hcirc_bd (by positivity)).trans_eq (by ring))

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airy_densityHyp_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_densityHyp_decomp

end FormalResearch.ModularBootstrap.Rigidity
