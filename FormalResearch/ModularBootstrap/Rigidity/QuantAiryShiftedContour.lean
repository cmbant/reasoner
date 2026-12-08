module

public import FormalResearch.ModularBootstrap.Blowup.NormLimitCore
public import FormalResearch.ModularBootstrap.ConcreteBootstrap.QuadratureBounds
public import FormalResearch.Special.AiryCftZeros
public import FormalResearch.Special.AiryCftWeights
public import FormalResearch.Special.AiryRatioBounds

/-!
# Shifted Good-Circle Contour Quadrature for `Blowup.DensityHyp` (`TE.0'`, `teb:node-small`)

Source: `CFT/common/two_edge_bootstrap.tex`, Proposition `TE.0'` (`teb:quant_c1_hb`) and
Proposition `TE.0` (`teb:quant_c1`) at `(P, Q) = (1, 0)` (`N = Ai`, `m₀ = 1`, `t₁ = a₁`,
`r_∞ = 0`), for type-(II) transported densities (`Blowup.DensityHyp`).

This leaf module is part of the quantitative route to the `O(E^{1/6})` / `O(E^{1/12})`
rates of Theorem `R` (`rig:R`, `CFT/modular_bootstrap/paper/rigidity.tex`) and the cluster
position rate `O(c^{-1/18} (log c)^{1/6})` of `sr:single-level`(a)
(`CFT/modular_bootstrap/paper/spectral_rigidity.tex`).

Main declarations:
* `airyZero_inv_deriv_sq_ge`: lower bound `(1 / 25) (1 + |a_n|)^{-1/2} ≤ 1 / Ai'(a_n)²` on the
  Airy quadrature weights (`gt:1.0p`(3)).
* `densityHyp_uT_le_U0`: automatic upper threshold bound `u_T ≤ quantC1_U0 C₀` for any
  `Blowup.DensityHyp` (`teb:node-small`), without requiring `u_T ≤ R_dom`.
* `quantShiftedFun`, `quantAiryDelta`, `quantAiryEps`: the shifted quadrature test
  `H(u) = (1 + u / R_b)^{k + 1} F(u + δ)`, shift `δ = max(4 ς, 40 π log A / A)`, and error
  parameter `E = δ + d + η_tr` of `teb:quant_c1_hb` (`two_edge_bootstrap.tex`).
* `quant_shifted_arc_defect_le`: `YVInput`-free shifted good-circle quadrature defect bound
  (`two_edge_bootstrap.tex`).
* `quant_shifted_line_le`: `YVInput`-free shifted line-integral bound (`two_edge_bootstrap.tex`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.Blowup

/-! ### Section 1: Airy Node Weight Lower Bound and Automatic `u_T ≤ U₀` -/

/-- **Airy quadrature weight lower bound** (`gt:1.0p`(3) at `(P, Q) = (1, 0)`): for every `n : ℕ`,
`(1 / 25) * (1 + |a_n|)^{-1/2} ≤ 1 / Ai'(a_n)²`, from `(E1')` (`airyAiC_deriv_envelope`) and
`e(a_n) = 1` on the negative real axis. -/
theorem airyZero_inv_deriv_sq_ge (n : ℕ) :
    (1 / 25 : ℝ) * (1 + |airyZero n|) ^ (-(1 / 2 : ℝ)) ≤ 1 / (airyAi' (airyZero n)) ^ 2 := by
  have han_neg : airyZero n < 0 := airyZero_neg n
  have henv := airyAiC_deriv_envelope (airyZero n : ℂ)
  have hnorm_d : ‖deriv airyAiC (airyZero n : ℂ)‖ = |airyAi' (airyZero n)| := by
    rw [deriv_airyAiC_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_z : ‖(airyZero n : ℂ)‖ = |airyZero n| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hexp_eq : Real.exp (-(2 / 3 : ℝ) * ((airyZero n : ℂ) ^ (3 / 2 : ℂ)).re) = 1 := by
    have hae : airyEnv (airyZero n : ℂ) = 1 := airyEnv_ofReal_neg han_neg
    unfold airyEnv at hae
    have h0 : -(4 / 3 : ℝ) * ((airyZero n : ℂ) ^ (3 / 2 : ℂ)).re = 0 :=
      Real.exp_injective (hae.trans Real.exp_zero.symm)
    have hre0 : ((airyZero n : ℂ) ^ (3 / 2 : ℂ)).re = 0 := by linarith only [h0]
    rw [hre0, mul_zero, Real.exp_zero]
  rw [hnorm_d, hnorm_z, hexp_eq, mul_one] at henv
  have h1_pos : 0 < 1 + |airyZero n| := by linarith only [abs_nonneg (airyZero n)]
  have hsq : (airyAi' (airyZero n)) ^ 2 ≤ 25 * (1 + |airyZero n|) ^ (1 / 2 : ℝ) := by
    have hpow2 : (5 * (1 + |airyZero n|) ^ (1 / 4 : ℝ)) ^ 2 =
        25 * (1 + |airyZero n|) ^ (1 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((1 + |airyZero n|) ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul h1_pos.le]
      norm_num
    have habs_sq : |airyAi' (airyZero n)| ^ 2 ≤ (5 * (1 + |airyZero n|) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) henv 2
    rwa [sq_abs, hpow2] at habs_sq
  have hd_ne : airyAi' (airyZero n) ≠ 0 := by
    intro h0
    apply airyZero_deriv_ne_zero n
    rw [deriv_airyAiC_ofReal, h0, Complex.ofReal_zero]
  have hd_sq_pos : 0 < (airyAi' (airyZero n)) ^ 2 := sq_pos_of_ne_zero hd_ne
  rw [Real.rpow_neg h1_pos.le]
  have hdiv : (1 / 25 : ℝ) * ((1 + |airyZero n|) ^ (1 / 2 : ℝ))⁻¹ =
      1 / (25 * (1 + |airyZero n|) ^ (1 / 2 : ℝ)) := by
    field_simp
  rw [hdiv]
  exact one_div_le_one_div_of_le hd_sq_pos hsq

/-- **Automatic upper threshold bound `u_T ≤ quantC1_U0 C₀` for `Blowup.DensityHyp`**
(`teb:node-small`): positive-ray exponential decay and the `1/2 - η_tr`
negative-mass lower bound force `u_T ≤ quantC1_U0 C₀` without assuming `u_T ≤ R_dom`. -/
theorem densityHyp_uT_le_U0 {C₀ R_dom ς η_tr : ℝ} {F : ℂ → ℂ} {uT : ℝ}
    (hF : DensityHyp C₀ R_dom ς η_tr F uT)
    (hC0 : 0 < C₀) (hς0 : 0 ≤ ς) (hς_half : ς ≤ 1 / 2)
    (hη : η_tr ≤ 1 / 4) (hR : quantC1_U0 C₀ ≤ R_dom) :
    uT ≤ quantC1_U0 C₀ := by
  have h1_U0 : 1 ≤ quantC1_U0 C₀ := one_le_quantC1_U0 C₀
  have hR_pos : 0 < R_dom := lt_of_lt_of_le zero_lt_one (h1_U0.trans hR)
  set u' : ℝ := min uT R_dom
  by_contra hgt
  push Not at hgt
  have hu'_ge : quantC1_U0 C₀ ≤ u' := le_min hgt.le hR
  have hu'_le : u' ≤ R_dom := min_le_right _ _
  have h1_u' : 1 ≤ u' := h1_U0.trans hu'_ge
  have hneg_cont : ContinuousOn (fun x : ℝ => max 0 (-(F (x : ℂ)).re)) (Icc (-R_dom) R_dom) :=
    ContinuousOn.sup continuousOn_const
      ((Complex.continuous_re.comp_continuousOn hF.cont_real).neg)
  have hsplit : (∫ x in (-R_dom)..u', max 0 (-(F (x : ℂ)).re)) +
      (∫ x in u'..R_dom, max 0 (-(F (x : ℂ)).re)) =
      ∫ x in (-R_dom)..R_dom, max 0 (-(F (x : ℂ)).re) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hneg_cont.mono (Icc_subset_Icc le_rfl hu'_le)).intervalIntegrable_of_Icc
        (by linarith only [hR_pos, h1_u']))
      ((hneg_cont.mono (Icc_subset_Icc (by linarith only [hR_pos, h1_u']) le_rfl)).intervalIntegrable_of_Icc
        hu'_le)
  have hleft_zero : ∫ x in (-R_dom)..u', max 0 (-(F (x : ℂ)).re) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith only [hR_pos, h1_u'])]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hnn := hF.nonneg x ⟨hx.1.le, hx.2.trans hu'_le⟩ (hx.2.trans (min_le_left _ _))
    exact max_eq_left (by linarith only [hnn])
  have hright_le : ∫ x in u'..R_dom, max 0 (-(F (x : ℂ)).re) ≤
      (6 / 5 : ℝ) * C₀ * Real.exp (-(5 / 6 : ℝ) * u') := by
    refine le_trans ?_ (hF.tail_norm hC0 hς0 hς_half h1_u' hu'_le)
    refine intervalIntegral.integral_mono_on hu'_le
      ((hneg_cont.mono (Icc_subset_Icc (by linarith only [hR_pos, h1_u']) le_rfl)).intervalIntegrable_of_Icc
        hu'_le)
      ((hF.norm_cont.mono (Icc_subset_Icc (by linarith only [hR_pos, h1_u']) le_rfl)).intervalIntegrable_of_Icc
        hu'_le)
      fun x _ => max_le (norm_nonneg _)
        (neg_le.mp (abs_le.mp (Complex.abs_re_le_norm (F (x : ℂ)))).1)
  have hlog : (6 / 5 : ℝ) * Real.log (5 * C₀ + 1) ≤ u' :=
    (le_max_right 1 ((6 / 5 : ℝ) * Real.log (5 * C₀ + 1))).trans hu'_ge
  have h5C : 0 < 5 * C₀ + 1 := by linarith only [hC0]
  have hexp_le : Real.exp (-(5 / 6 : ℝ) * u') ≤ (5 * C₀ + 1)⁻¹ := by
    have hinv : Real.exp (-Real.log (5 * C₀ + 1)) = (5 * C₀ + 1)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log h5C]
    rw [← hinv, Real.exp_le_exp]
    linarith only [hlog]
  have htail_lt : (6 / 5 : ℝ) * C₀ * Real.exp (-(5 / 6 : ℝ) * u') < 1 / 4 := by
    have hmul : (6 / 5 : ℝ) * C₀ * Real.exp (-(5 / 6 : ℝ) * u') ≤
        (6 / 5 : ℝ) * C₀ * (5 * C₀ + 1)⁻¹ :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hfrac : (6 / 5 : ℝ) * C₀ * (5 * C₀ + 1)⁻¹ < 1 / 4 := by
      rw [mul_inv_lt_iff₀ h5C]
      linarith only [hC0]
    exact hmul.trans_lt hfrac
  have hneg := hF.neg
  linarith only [hsplit, hleft_zero, hright_le, htail_lt, hneg, hη]

/-! ### Section 2: `YVInput`-Free Shifted Good-Circle Arc and Line Estimates -/

/-- Shifted good-circle quadrature test `H(u) = (1 + u / R_b)^{k + 1} F(u + δ)`
(`teb:node-small`). -/
noncomputable def quantShiftedFun (F : ℂ → ℂ) (R_b δ : ℝ) (k : ℕ) (u : ℂ) : ℂ :=
  (1 + u / (R_b : ℂ)) ^ (k + 1) * F (u + (δ : ℂ))

/-- Shift parameter `δ = max(4 ς, 40 π log A / A)` of `teb:quant_c1_hb`
(`two_edge_bootstrap.tex`). -/
noncomputable def quantAiryDelta (A ς : ℝ) : ℝ :=
  max (4 * ς) (40 * π * Real.log A / A)

/-- Error parameter `E = δ + d + η_tr` of `teb:quant_c1_hb`
(`two_edge_bootstrap.tex`). -/
noncomputable def quantAiryEps (A ς d η_tr : ℝ) : ℝ :=
  quantAiryDelta A ς + d + η_tr

/-- Elementary maximum `(2 s)^k e^{-α s} ≤ (2 k / (e α))^k` (`two_edge_bootstrap.tex`, eq. `(51)`). -/
lemma pow_mul_exp_neg_le {k : ℕ} (hk : 1 ≤ k) {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    (2 * s) ^ k * Real.exp (-α * s) ≤ (2 * (k : ℝ) / (Real.exp 1 * α)) ^ k := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  set t : ℝ := α * s
  have ht_nn : 0 ≤ t := mul_nonneg hα.le hs
  have h1 : t / (k : ℝ) ≤ Real.exp (t / (k : ℝ) - 1) := by
    have := Real.add_one_le_exp (t / (k : ℝ) - 1)
    linarith only [this]
  have hpow : (t / (k : ℝ)) ^ k ≤ (Real.exp (t / (k : ℝ) - 1)) ^ k :=
    pow_le_pow_left₀ (div_nonneg ht_nn hk_pos.le) h1 k
  have hexp_pow : (Real.exp (t / (k : ℝ) - 1)) ^ k = Real.exp t * (Real.exp (-1)) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have halg : (k : ℝ) * (t / (k : ℝ) - 1) = t + (k : ℝ) * (-1) := by
      field_simp [hk_pos.ne']
      ring
    rw [halg, Real.exp_add]
  rw [hexp_pow] at hpow
  have htk : t ^ k * Real.exp (-t) ≤ ((k : ℝ) / Real.exp 1) ^ k := by
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-t)).le
    have hleft : (t / (k : ℝ)) ^ k * Real.exp (-t) = (t ^ k * Real.exp (-t)) / (k : ℝ) ^ k := by
      rw [div_pow]; ring
    have hright : Real.exp t * Real.exp (-1) ^ k * Real.exp (-t) = (Real.exp (-1)) ^ k := by
      calc Real.exp t * Real.exp (-1) ^ k * Real.exp (-t)
          = (Real.exp t * Real.exp (-t)) * Real.exp (-1) ^ k := by ring
        _ = 1 * Real.exp (-1) ^ k := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = Real.exp (-1) ^ k := one_mul _
    rw [hleft, hright] at hmul
    have hkpow_pos : 0 < (k : ℝ) ^ k := pow_pos hk_pos k
    have hmul2 := (div_le_iff₀ hkpow_pos).mp hmul
    have he1 : Real.exp (-1) ^ k * (k : ℝ) ^ k = ((k : ℝ) / Real.exp 1) ^ k := by
      rw [← mul_pow, Real.exp_neg, div_eq_inv_mul]
    linarith only [hmul2, he1]
  have h2s : (2 * s) ^ k * Real.exp (-α * s) = (2 / α) ^ k * (t ^ k * Real.exp (-t)) := by
    have hs_eq : 2 * s = (2 / α) * t := by dsimp [t]; field_simp [hα.ne']
    have hat : -α * s = -t := by dsimp [t]; ring
    rw [hs_eq, mul_pow, hat, mul_assoc]
  rw [h2s]
  calc (2 / α) ^ k * (t ^ k * Real.exp (-t))
      ≤ (2 / α) ^ k * ((k : ℝ) / Real.exp 1) ^ k :=
        mul_le_mul_of_nonneg_left htk (pow_nonneg (by positivity) k)
    _ = (2 * (k : ℝ) / (Real.exp 1 * α)) ^ k := by
        rw [← mul_pow]
        congr 1
        field_simp [hα.ne', (Real.exp_pos 1).ne']

private lemma circleMap_mem_slitPlane' {R θ : ℝ} (hR : 0 < R) (hθ : θ ∈ Ioo (-π) π) :
    circleMap 0 R θ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hθ0 : θ = 0
  · left; subst hθ0; simpa [circleMap] using hR
  · right
    have him_eq : (circleMap 0 R θ).im = R * Real.sin θ := by
      simp [circleMap, Complex.exp_mul_I, Complex.sin_ofReal_re]
    rw [him_eq]
    have hsin_ne : Real.sin θ ≠ 0 := by
      rcases lt_or_gt_of_ne hθ0 with hlt | hlt
      · rw [← neg_ne_zero, ← Real.sin_neg]
        exact (Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith only [hθ.1])).ne'
      · exact (Real.sin_pos_of_pos_of_lt_pi hlt hθ.2).ne'
    exact mul_ne_zero hR.ne' hsin_ne

/-- **Shifted good-circle quadrature defect bound without `YVInput`** (`two_edge_bootstrap.tex`,
`teb:node-small`): for a type-(II) `DensityHyp` on `closedBall 0 R_dom` with `10 ≤ R_b`,
`R_b + 1 ≤ R_dom`, `0 < δ ≤ 1 / 2`, `4 * ς ≤ δ`, `0 ≤ ς`, and `1 ≤ k`, the finite good-circle
quadrature defect of `quantShiftedFun F R_b δ k` is bounded by
`60 √2 π √π e C₀ (2 k / (e δ √R_b))^k`. -/
theorem quant_shifted_arc_defect_le {C₀ R_dom ς η_tr : ℝ} {F : ℂ → ℂ} {uT : ℝ}
    (hF : DensityHyp C₀ R_dom ς η_tr F uT) (hC0 : 0 < C₀) (hς0 : 0 ≤ ς)
    {R_b δ : ℝ} {k N : ℕ}
    (hRb10 : 10 ≤ R_b) (hRb_dom : R_b + 1 ≤ R_dom)
    (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2) (h4ς : 4 * ς ≤ δ) (hk1 : 1 ≤ k)
    (hD : CftCircleData airyAiC (fun n => (airyZero n : ℂ)) (Finset.Icc 1 N) R_b)
    (hRp : ∀ w : ℂ, ‖w‖ = R_b → 0 ≤ w.im →
      ‖(airyBiC w - I * airyAiC w) / airyAiC w‖ * airyEnv w ≤ 30 * √π)
    (hRm : ∀ w : ℂ, ‖w‖ = R_b → w.im ≤ 0 →
      ‖(airyBiC w + I * airyAiC w) / airyAiC w‖ * airyEnv w ≤ 30 * √π) :
    |(∑ j ∈ Finset.Icc 1 N,
        (1 + airyZero j / R_b) ^ (k + 1) * (F ((airyZero j + δ : ℝ) : ℂ)).re /
          airyAi' (airyZero j) ^ 2) -
      ∫ x in (-R_b)..R_b, (quantShiftedFun F R_b δ k (x : ℂ)).re| ≤
      60 * √2 * π * √π * Real.exp 1 * C₀ *
        (2 * (k : ℝ) / (Real.exp 1 * (δ * √R_b))) ^ k := by
  have hRb_pos : 0 < R_b := by linarith only [hRb10]
  set a : ℝ := √R_b
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hRb_pos
  have ha_sq : a ^ 2 = R_b := Real.sq_sqrt hRb_pos.le
  set H : ℂ → ℂ := quantShiftedFun F R_b δ k
  have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) (R_b + 1 / 3)) := by
    intro u hu
    have hu_mem : u + (δ : ℂ) ∈ closedBall (0 : ℂ) R_dom := by
      rw [mem_closedBall_zero_iff]
      rw [mem_ball_zero_iff] at hu
      have hd_norm : ‖(δ : ℂ)‖ = δ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      calc ‖u + (δ : ℂ)‖ ≤ ‖u‖ + ‖(δ : ℂ)‖ := norm_add_le _ _
        _ ≤ (R_b + 1 / 3) + 1 / 2 := by rw [hd_norm]; linarith only [hu, hδ_half]
        _ ≤ R_dom := by linarith only [hRb_dom]
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (1 + z / (R_b : ℂ)) ^ (k + 1)) u :=
      ((differentiableAt_const _).add (differentiableAt_id.div_const _)).pow _
    have h2 : DifferentiableAt ℂ (fun z : ℂ => F (z + (δ : ℂ))) u :=
      ((hF.analytic _ hu_mem).differentiableAt).comp u
        (differentiableAt_id.add (differentiableAt_const _))
    exact (h1.mul h2).differentiableWithinAt
  set B₀ : ℝ := (2 * √2 * Real.exp 1 * C₀ / R_b) *
      (2 * (k : ℝ) / (Real.exp 1 * (δ * a))) ^ k
  have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hB_int : IntervalIntegrable (fun _ : ℝ => B₀) volume (-π) π :=
    intervalIntegrable_const
  have hB_bd : ∀ θ ∈ Icc (-π) π,
      ‖H (circleMap 0 R_b θ)‖ / airyEnv (circleMap 0 R_b θ) ≤ B₀ := by
    intro θ hθ
    have he_pos : 0 < airyEnv (circleMap 0 R_b θ) := airyEnv_pos _
    rw [div_le_iff₀ he_pos]
    have h1w : ‖1 + circleMap 0 R_b θ / (R_b : ℂ)‖ = 2 * Real.cos (θ / 2) :=
      norm_one_add_circleMap_div hRb_pos hθ
    by_cases hpi : |θ| = π
    · have hcos0 : Real.cos (θ / 2) = 0 := by
        rcases abs_eq Real.pi_pos.le |>.mp hpi with rfl | rfl
        · simp [Real.cos_pi_div_two]
        · simp [neg_div, Real.cos_neg, Real.cos_pi_div_two]
      have hH0 : ‖H (circleMap 0 R_b θ)‖ = 0 := by
        dsimp [H, quantShiftedFun]
        rw [norm_mul, norm_pow, h1w, hcos0, mul_zero, zero_pow (Nat.succ_ne_zero k), zero_mul]
      rw [hH0]
      exact mul_nonneg hB₀_nn he_pos.le
    · have habs_lt : |θ| < π := lt_of_le_of_ne (abs_le.mpr hθ) hpi
      have hθ_oo : θ ∈ Ioo (-π) π := abs_lt.mp habs_lt
      set w : ℂ := circleMap 0 R_b θ
      have hw_slit : w ∈ Complex.slitPlane := circleMap_mem_slitPlane' hRb_pos hθ_oo
      have hw_shift_slit : w + (δ : ℂ) ∈ Complex.slitPlane :=
        not_nonpos_add_ofReal hw_slit hδ_pos.le
      have hcut : ¬ ((w + (δ : ℂ)).im = 0 ∧ (w + (δ : ℂ)).re ≤ 0) := by
        intro hbad
        rcases Complex.mem_slitPlane_iff.mp hw_shift_slit with hre | him
        · linarith only [hre, hbad.2]
        · exact him hbad.1
      have hw_norm : ‖w‖ = R_b := by simp [w, norm_circleMap_zero, abs_of_pos hRb_pos]
      have hd_norm : ‖(δ : ℂ)‖ = δ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      have hw_dom : w + (δ : ℂ) ∈ closedBall (0 : ℂ) R_dom := by
        rw [mem_closedBall_zero_iff]
        calc ‖w + (δ : ℂ)‖ ≤ ‖w‖ + ‖(δ : ℂ)‖ := norm_add_le _ _
          _ = R_b + δ := by rw [hw_norm, hd_norm]
          _ ≤ R_dom := by linarith only [hRb_dom, hδ_half]
      have hF_env := hF.env (w + (δ : ℂ)) hw_dom hcut
      set s : ℝ := Real.cos (θ / 2)
      have hs_pos : 0 < s := by
        dsimp [s]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith only [hθ_oo.1], by linarith only [hθ_oo.2]⟩
      have hre_w : (w ^ (1 / 2 : ℂ)).re = a * s := re_cpow_half_circleMap hRb_pos hθ_oo
      have hre_bounds := re_cpow_half_add_real_bounds hw_slit hδ_pos.le
      rw [hre_w] at hre_bounds
      have henv_shift : airyEnv (w + (δ : ℂ)) ≤ airyEnv w * Real.exp (-2 * δ * (a * s)) := by
        have := airyEnv_add_real_le hw_slit hδ_pos.le
        rwa [hre_w] at this
      have hexp_comb : airyEnv (w + (δ : ℂ)) * Real.exp (ς * ((w + (δ : ℂ)) ^ (1 / 2 : ℂ)).re) ≤
          airyEnv w * Real.exp 1 * Real.exp (-(δ * a) * s) := by
        have h1 : ς * ((w + (δ : ℂ)) ^ (1 / 2 : ℂ)).re ≤ ς * (a * s + √δ) :=
          mul_le_mul_of_nonneg_left hre_bounds.2 hς0
        have hsqrt_δ : √δ ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hδ_half])
        have hς_le1 : ς ≤ 1 / 4 := by linarith only [h4ς, hδ_half]
        have h2 : -2 * δ * (a * s) + ς * (a * s + √δ) ≤ 1 + (-(δ * a) * s) := by
          have has_nn : 0 ≤ a * s := mul_nonneg ha_pos.le hs_pos.le
          nlinarith only [h4ς, hsqrt_δ, hς_le1, hς0, has_nn]
        calc airyEnv (w + (δ : ℂ)) * Real.exp (ς * ((w + (δ : ℂ)) ^ (1 / 2 : ℂ)).re)
            ≤ (airyEnv w * Real.exp (-2 * δ * (a * s))) * Real.exp (ς * (a * s + √δ)) :=
              mul_le_mul henv_shift (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le
                (mul_nonneg he_pos.le (Real.exp_pos _).le)
          _ = airyEnv w * Real.exp (-2 * δ * (a * s) + ς * (a * s + √δ)) := by
              rw [mul_assoc, ← Real.exp_add]
          _ ≤ airyEnv w * Real.exp (1 + (-(δ * a) * s)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) he_pos.le
          _ = airyEnv w * Real.exp 1 * Real.exp (-(δ * a) * s) := by
              rw [Real.exp_add, mul_assoc]
      have hnorm_lo : R_b / 2 ≤ ‖w + (δ : ℂ)‖ := by
        have hsub := norm_sub_le (w + (δ : ℂ)) (δ : ℂ)
        rw [add_sub_cancel_right, hw_norm, hd_norm] at hsub
        linarith only [hsub, hRb10, hδ_half]
      have hnorm_nh : ‖w + (δ : ℂ)‖ ^ (-(1 / 2 : ℝ)) ≤ √2 * a⁻¹ := by
        have h1 : (R_b / 2) ^ (-(1 / 2 : ℝ)) = √2 * a⁻¹ := by
          rw [← ha_sq, div_eq_mul_inv, Real.mul_rpow (sq_nonneg a) (by norm_num),
            ← Real.rpow_natCast a 2, ← Real.rpow_mul ha_pos.le,
            show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
            Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv, ← Real.sqrt_eq_rpow]
          ring
        calc ‖w + (δ : ℂ)‖ ^ (-(1 / 2 : ℝ)) ≤ (R_b / 2) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_lo (by norm_num)
          _ = √2 * a⁻¹ := h1
      have hre_pos : 0 < ((w + (δ : ℂ)) ^ (1 / 2 : ℂ)).re :=
        lt_of_lt_of_le (mul_pos ha_pos hs_pos) hre_bounds.1
      have hre_inv : (((w + (δ : ℂ)) ^ (1 / 2 : ℂ)).re)⁻¹ ≤ (a * s)⁻¹ :=
        inv_anti₀ (mul_pos ha_pos hs_pos) hre_bounds.1
      have hF_bd : ‖F (w + (δ : ℂ))‖ ≤
          C₀ * (airyEnv w * Real.exp 1 * Real.exp (-(δ * a) * s)) * (√2 * a⁻¹) * (a * s)⁻¹ := by
        calc ‖F (w + (δ : ℂ))‖
            ≤ C₀ * (airyEnv (w + (δ : ℂ)) * Real.exp (ς * ((w + (δ : ℂ)) ^ (1 / 2 : ℂ)).re)) *
                ‖w + (δ : ℂ)‖ ^ (-(1 / 2 : ℝ)) * (((w + (δ : ℂ)) ^ (1 / 2 : ℂ)).re)⁻¹ := by
              simpa only [mul_assoc] using hF_env
          _ ≤ C₀ * (airyEnv w * Real.exp 1 * Real.exp (-(δ * a) * s)) *
                (√2 * a⁻¹) * (a * s)⁻¹ := by
              have hnn1 : 0 ≤ ‖w + (δ : ℂ)‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
              have hnn2 : 0 ≤ (((w + (δ : ℂ)) ^ (1 / 2 : ℂ)).re)⁻¹ := inv_nonneg.mpr hre_pos.le
              exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hexp_comb hC0.le)
                hnorm_nh hnn1 (by positivity)) hre_inv hnn2 (by positivity)
      have hpow_max := pow_mul_exp_neg_le hk1 (mul_pos hδ_pos ha_pos) hs_pos.le
      dsimp [H, quantShiftedFun]
      rw [norm_mul, norm_pow, h1w, pow_succ']
      calc (2 * s * (2 * s) ^ k) * ‖F (w + (δ : ℂ))‖
          ≤ (2 * s * (2 * s) ^ k) *
              (C₀ * (airyEnv w * Real.exp 1 * Real.exp (-(δ * a) * s)) * (√2 * a⁻¹) * (a * s)⁻¹) :=
            mul_le_mul_of_nonneg_left hF_bd (by positivity)
        _ = (2 * √2 * Real.exp 1 * C₀ / (a ^ 2)) * ((2 * s) ^ k * Real.exp (-(δ * a) * s)) *
              airyEnv w := by
            field_simp [ha_pos.ne', hs_pos.ne']
        _ ≤ (2 * √2 * Real.exp 1 * C₀ / R_b) * (2 * (k : ℝ) / (Real.exp 1 * (δ * a))) ^ k *
              airyEnv w := by
            rw [ha_sq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_max (by positivity)) he_pos.le
  have hdef := airy_defect_ball_split hD (by linarith only : R_b < R_b + 1 / 3) hH_diff
    hRp hRm hB_int hB_bd
  have hsum_re : (∑ j ∈ Finset.Icc 1 N,
      H (airyZero j : ℂ) / (deriv airyAiC (airyZero j : ℂ)) ^ 2).re =
      ∑ j ∈ Finset.Icc 1 N,
        (1 + airyZero j / R_b) ^ (k + 1) * (F ((airyZero j + δ : ℝ) : ℂ)).re /
          airyAi' (airyZero j) ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [deriv_airyAiC_ofReal, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    dsimp [H, quantShiftedFun]
    have hw_cast : (1 + (airyZero j : ℂ) / (R_b : ℂ)) ^ (k + 1) =
        (((1 + airyZero j / R_b) ^ (k + 1) : ℝ) : ℂ) := by push_cast; ring
    have ha_cast : (airyZero j : ℂ) + (δ : ℂ) = ((airyZero j + δ : ℝ) : ℂ) := by push_cast; ring
    rw [hw_cast, ha_cast, Complex.re_ofReal_mul]
  have hint_re : (∫ x in (-R_b)..R_b, H (x : ℂ)).re = ∫ x in (-R_b)..R_b, (H (x : ℂ)).re := by
    have hcont : ContinuousOn (fun x : ℝ => H (x : ℂ)) (Icc (-R_b) R_b) := by
      refine hH_diff.continuousOn.comp continuous_ofReal.continuousOn fun x hx => ?_
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have hx' := abs_le.mpr hx
      linarith only [hx', hRb_pos]
    exact (Complex.reCLM.intervalIntegral_comp_comm
      (hcont.intervalIntegrable_of_Icc (by linarith only [hRb_pos]))).symm
  have hre_le : |(∑ j ∈ Finset.Icc 1 N,
        (1 + airyZero j / R_b) ^ (k + 1) * (F ((airyZero j + δ : ℝ) : ℂ)).re /
          airyAi' (airyZero j) ^ 2) -
      ∫ x in (-R_b)..R_b, (H (x : ℂ)).re| ≤
      ‖(∑ j ∈ Finset.Icc 1 N, H (airyZero j : ℂ) / (deriv airyAiC (airyZero j : ℂ)) ^ 2) -
        ∫ x in (-R_b)..R_b, H (x : ℂ)‖ := by
    rw [← hsum_re, ← hint_re, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hB_eval : (15 * √π * R_b) * (∫ _ in (-π)..π, B₀) =
      60 * √2 * π * √π * Real.exp 1 * C₀ *
        (2 * (k : ℝ) / (Real.exp 1 * (δ * √R_b))) ^ k := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    dsimp [B₀, a]
    have hRb_ne : R_b ≠ 0 := hRb_pos.ne'
    field_simp [hRb_ne]
    ring
  exact hre_le.trans (hdef.trans_eq hB_eval)

/-- **Shifted line-integral bound without `YVInput`** (`teb:node-small`):
splitting `W(v) = (1 + (v - δ)/R_b)^{k+1}` at `u_T` and at `v₁ = max (U₀ + 1) (12 log A)` bounds
`∫_{-R_b}^{R_b} Re H(x) dx` using only `DensityHyp.{nonneg, l1, top, tail_norm}`. -/
theorem quant_shifted_line_le {C₀ R_dom ς η_tr : ℝ} {F : ℂ → ℂ} {uT : ℝ}
    (hF : DensityHyp C₀ R_dom ς η_tr F uT)
    (hC0 : 0 < C₀) (hς0 : 0 ≤ ς) (hς_half : ς ≤ 1 / 2) (hη0 : 0 ≤ η_tr)
    {R_b δ v₁ : ℝ} {k : ℕ}
    (hRb_pos : 0 < R_b) (hRb_dom : R_b + δ ≤ R_dom)
    (hδ0 : 0 ≤ δ) (hδ_Rb : δ ≤ R_b)
    (huT_lo : -R_b + δ ≤ uT) (huT_v1 : uT ≤ v₁)
    (hv1_1 : 1 ≤ v₁) (hv1_hi : v₁ ≤ R_b + δ)
    (hk_exp : ((k : ℝ) + 1) * v₁ ≤ R_b) :
    ∫ x in (-R_b)..R_b, (quantShiftedFun F R_b δ k (x : ℂ)).re ≤
      Real.exp 1 * (η_tr + (6 / 5 : ℝ) * C₀ * Real.exp (-(5 / 6 : ℝ) * (R_b + δ))) +
        Real.exp 1 * ((k : ℝ) + 1) * (v₁ - uT) / R_b +
        (2 : ℝ) ^ (k + 1) * ((6 / 5 : ℝ) * C₀ * Real.exp (-(5 / 6 : ℝ) * v₁)) := by
  set W : ℝ → ℝ := fun v => (1 + (v - δ) / R_b) ^ (k + 1)
  set f : ℝ → ℝ := fun v => (F (v : ℂ)).re
  have hf_cont : ContinuousOn f (Icc (-R_dom) R_dom) :=
    Complex.continuous_re.comp_continuousOn hF.cont_real
  have hW_cont : Continuous W := by unfold W; fun_prop
  have h_sub : ∫ x in (-R_b)..R_b, (quantShiftedFun F R_b δ k (x : ℂ)).re =
      ∫ v in (-R_b + δ)..(R_b + δ), W v * f v := by
    have hcomp := intervalIntegral.integral_comp_add_right (fun v : ℝ => W v * f v) δ
      (a := -R_b) (b := R_b)
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith only [hRb_pos])] at hx
    dsimp [quantShiftedFun, W, f]
    have hw_cast : (1 + (x : ℂ) / (R_b : ℂ)) ^ (k + 1) =
        (((1 + x / R_b) ^ (k + 1) : ℝ) : ℂ) := by push_cast; ring
    have ha_cast : (x : ℂ) + (δ : ℂ) = ((x + δ : ℝ) : ℂ) := by push_cast; ring
    rw [hw_cast, ha_cast, Complex.re_ofReal_mul]
    congr 2
    ring
  rw [h_sub]
  have h_dom_sub : Icc (-R_b + δ) (R_b + δ) ⊆ Icc (-R_dom) R_dom := fun v hv =>
    ⟨by linarith only [hv.1, hRb_dom, hδ0], by linarith only [hv.2, hRb_dom]⟩
  have hf_int : ∀ a b, -R_dom ≤ a → a ≤ b → b ≤ R_dom →
      IntervalIntegrable f volume a b := fun a b ha hab hb =>
    (hf_cont.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hdecomp : ∫ v in (-R_b + δ)..(R_b + δ), W v * f v =
      W uT * (∫ v in (-R_b + δ)..(R_b + δ), f v) +
        (∫ v in (-R_b + δ)..uT, (W v - W uT) * f v) +
        (∫ v in uT..(R_b + δ), (W v - W uT) * f v) := by
    have h1 : (fun v => W v * f v) = fun v => W uT * f v + (W v - W uT) * f v := by
      ext v; ring
    have hiA : IntervalIntegrable (fun v => W uT * f v) volume (-R_b + δ) (R_b + δ) :=
      (hf_int (-R_b + δ) (R_b + δ) (by linarith only [hRb_dom, hδ0])
        (by linarith only [hRb_pos]) hRb_dom).const_mul (W uT)
    have hiB1 : IntervalIntegrable (fun v => (W v - W uT) * f v) volume (-R_b + δ) uT :=
      (((hW_cont.sub continuous_const).continuousOn.mul (hf_cont.mono h_dom_sub)).mono
        (Icc_subset_Icc le_rfl (huT_v1.trans hv1_hi))).intervalIntegrable_of_Icc huT_lo
    have hiB2 : IntervalIntegrable (fun v => (W v - W uT) * f v) volume uT (R_b + δ) :=
      (((hW_cont.sub continuous_const).continuousOn.mul (hf_cont.mono h_dom_sub)).mono
        (Icc_subset_Icc huT_lo le_rfl)).intervalIntegrable_of_Icc (huT_v1.trans hv1_hi)
    have hiB : IntervalIntegrable (fun v => (W v - W uT) * f v) volume (-R_b + δ) (R_b + δ) :=
      hiB1.trans hiB2
    rw [show (∫ v in (-R_b + δ)..(R_b + δ), W v * f v) =
        ∫ v in (-R_b + δ)..(R_b + δ), (W uT * f v + (W v - W uT) * f v) by rw [← h1],
      intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals hiB1 hiB2]
    ring
  rw [hdecomp]
  have hW_nn : ∀ v ∈ Icc (-R_b + δ) (R_b + δ), 0 ≤ W v := fun v hv => by
    dsimp [W]
    apply pow_nonneg
    have h1 : -1 ≤ (v - δ) / R_b := by rw [le_div_iff₀ hRb_pos]; linarith only [hv.1]
    linarith only [h1]
  have hW_le_exp1 : ∀ v ∈ Icc (-R_b + δ) v₁, W v ≤ Real.exp 1 := fun v hv => by
    dsimp [W]
    have hbase_nn : 0 ≤ 1 + (v - δ) / R_b := by
      have h1 : -1 ≤ (v - δ) / R_b := by rw [le_div_iff₀ hRb_pos]; linarith only [hv.1]
      linarith only [h1]
    have h1 : 1 + (v - δ) / R_b ≤ Real.exp ((v - δ) / R_b) := by
      have := Real.add_one_le_exp ((v - δ) / R_b)
      linarith only [this]
    calc (1 + (v - δ) / R_b) ^ (k + 1)
        ≤ (Real.exp ((v - δ) / R_b)) ^ (k + 1) := pow_le_pow_left₀ hbase_nn h1 (k + 1)
      _ = Real.exp (((k : ℝ) + 1) * ((v - δ) / R_b)) := by
          rw [← Real.exp_nat_mul]; push_cast; rfl
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [mul_div_assoc', div_le_one hRb_pos]
          have hk_pos : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
          have hv_le : v - δ ≤ v₁ := by linarith only [hv.2, hδ0]
          exact (mul_le_mul_of_nonneg_left hv_le hk_pos).trans hk_exp
  have hWuT_nn : 0 ≤ W uT := hW_nn uT ⟨huT_lo, huT_v1.trans hv1_hi⟩
  have hWuT_le : W uT ≤ Real.exp 1 := hW_le_exp1 uT ⟨huT_lo, huT_v1⟩
  have h_signed : ∫ v in (-R_b + δ)..(R_b + δ), f v ≤
      η_tr + (6 / 5 : ℝ) * C₀ * Real.exp (-(5 / 6 : ℝ) * (R_b + δ)) := by
    have hR'_nn : 0 ≤ R_b - δ := by linarith only [hδ_Rb]
    have hR'_dom : R_b - δ ≤ R_dom := by linarith only [hRb_dom, hδ0]
    have htop := hF.top (R_b - δ) ⟨hR'_nn, hR'_dom⟩ (by linarith only [huT_lo])
    have hneg_eq : -(R_b - δ) = -R_b + δ := by ring
    rw [hneg_eq] at htop
    have hsplit_top := intervalIntegral.integral_add_adjacent_intervals
      (hf_int (-R_b + δ) (R_b + δ) (by linarith only [hRb_dom, hδ0])
        (by linarith only [hRb_pos]) hRb_dom)
      (hf_int (R_b + δ) R_dom (by linarith only [hRb_pos, hRb_dom, hδ0]) hRb_dom le_rfl)
    have htail_abs : -(∫ v in (R_b + δ)..R_dom, f v) ≤
        (6 / 5 : ℝ) * C₀ * Real.exp (-(5 / 6 : ℝ) * (R_b + δ)) := by
      rw [← intervalIntegral.integral_neg]
      refine le_trans ?_ (hF.tail_norm hC0 hς0 hς_half (hv1_1.trans hv1_hi) hRb_dom)
      refine intervalIntegral.integral_mono_on hRb_dom
        (hf_int (R_b + δ) R_dom (by linarith only [hRb_pos, hRb_dom, hδ0]) hRb_dom le_rfl).neg
        ((hF.norm_cont.mono (Icc_subset_Icc (by linarith only [hRb_pos, hRb_dom, hδ0])
          le_rfl)).intervalIntegrable_of_Icc hRb_dom)
        fun v _ => neg_le.mp (abs_le.mp (Complex.abs_re_le_norm (F (v : ℂ)))).1
    linarith only [htop, hsplit_top, htail_abs]
  have hTerm1 : W uT * (∫ v in (-R_b + δ)..(R_b + δ), f v) ≤
      Real.exp 1 * (η_tr + (6 / 5 : ℝ) * C₀ * Real.exp (-(5 / 6 : ℝ) * (R_b + δ))) := by
    by_cases hint_nn : 0 ≤ ∫ v in (-R_b + δ)..(R_b + δ), f v
    · exact mul_le_mul hWuT_le h_signed hint_nn (Real.exp_pos 1).le
    · push Not at hint_nn
      have hle0 : W uT * (∫ v in (-R_b + δ)..(R_b + δ), f v) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hWuT_nn hint_nn.le
      exact hle0.trans (by positivity)
  have hTerm2 : ∫ v in (-R_b + δ)..uT, (W v - W uT) * f v ≤ 0 := by
    rw [intervalIntegral.integral_of_le huT_lo]
    refine setIntegral_nonpos measurableSet_Ioc fun v hv => ?_
    have hv_dom : v ∈ Icc (-R_dom) R_dom := h_dom_sub ⟨hv.1.le, hv.2.trans (huT_v1.trans hv1_hi)⟩
    have hf_nn : 0 ≤ f v := hF.nonneg v hv_dom hv.2
    have hWv_le : W v ≤ W uT := by
      dsimp [W]
      apply pow_le_pow_left₀
      · have h1 : -1 ≤ (v - δ) / R_b := by rw [le_div_iff₀ hRb_pos]; linarith only [hv.1]
        linarith only [h1]
      · gcongr; exact hv.2
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hWv_le]) hf_nn
  have hi3a : IntervalIntegrable (fun v => (W v - W uT) * f v) volume uT v₁ :=
    (((hW_cont.sub continuous_const).continuousOn.mul (hf_cont.mono h_dom_sub)).mono
      (Icc_subset_Icc huT_lo hv1_hi)).intervalIntegrable_of_Icc huT_v1
  have hi3b : IntervalIntegrable (fun v => (W v - W uT) * f v) volume v₁ (R_b + δ) :=
    (((hW_cont.sub continuous_const).continuousOn.mul (hf_cont.mono h_dom_sub)).mono
      (Icc_subset_Icc (huT_lo.trans huT_v1) le_rfl)).intervalIntegrable_of_Icc hv1_hi
  have hsplit3 := intervalIntegral.integral_add_adjacent_intervals hi3a hi3b
  have hTerm3a : ∫ v in uT..v₁, (W v - W uT) * f v ≤
      Real.exp 1 * ((k : ℝ) + 1) * (v₁ - uT) / R_b := by
    have hderiv : ∀ t : ℝ, HasDerivAt W
        (((k : ℝ) + 1) / R_b * (1 + (t - δ) / R_b) ^ k) t := fun t => by
      dsimp [W]
      have hd1 : HasDerivAt (fun s : ℝ => 1 + (s - δ) / R_b) (1 / R_b) t := by
        simpa using (((hasDerivAt_id t).sub_const δ).div_const R_b).const_add 1
      refine (hd1.pow (k + 1)).congr_deriv ?_
      push_cast; ring
    have hW_lip : ∀ v ∈ Icc uT v₁, |W v - W uT| ≤
        Real.exp 1 * ((k : ℝ) + 1) * (v₁ - uT) / R_b := by
      intro v hv
      have hd_bd : ∀ t ∈ Icc uT v, ‖deriv W t‖ ≤ Real.exp 1 * ((k : ℝ) + 1) / R_b := by
        intro t ht
        rw [(hderiv t).deriv]
        have ht_nn : 0 ≤ 1 + (t - δ) / R_b := by
          have h1 : -1 ≤ (t - δ) / R_b := by
            rw [le_div_iff₀ hRb_pos]; linarith only [huT_lo, ht.1]
          linarith only [h1]
        have h1 : 1 + (t - δ) / R_b ≤ Real.exp ((t - δ) / R_b) := by
          have := Real.add_one_le_exp ((t - δ) / R_b)
          linarith only [this]
        have hpow_le : (1 + (t - δ) / R_b) ^ k ≤ Real.exp 1 := by
          calc (1 + (t - δ) / R_b) ^ k
              ≤ (Real.exp ((t - δ) / R_b)) ^ k := pow_le_pow_left₀ ht_nn h1 k
            _ = Real.exp ((k : ℝ) * ((t - δ) / R_b)) := by rw [← Real.exp_nat_mul]
            _ ≤ Real.exp 1 := by
                apply Real.exp_le_exp.mpr
                rw [mul_div_assoc', div_le_one hRb_pos]
                have ht_v1 : t - δ ≤ v₁ := by linarith only [ht.2, hv.2, hδ0]
                have hk_le : (k : ℝ) * (t - δ) ≤ ((k : ℝ) + 1) * v₁ := by
                  have hv1_pos : 0 ≤ v₁ := by linarith only [hv1_1]
                  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                  calc (k : ℝ) * (t - δ) ≤ (k : ℝ) * v₁ := mul_le_mul_of_nonneg_left ht_v1 hk_nn
                    _ ≤ ((k : ℝ) + 1) * v₁ := mul_le_mul_of_nonneg_right (by linarith only) hv1_pos
                exact hk_le.trans hk_exp
        have hval_nn : 0 ≤ ((k : ℝ) + 1) / R_b * (1 + (t - δ) / R_b) ^ k :=
          mul_nonneg (by positivity) (pow_nonneg ht_nn k)
        rw [Real.norm_of_nonneg hval_nn]
        calc ((k : ℝ) + 1) / R_b * (1 + (t - δ) / R_b) ^ k
            ≤ ((k : ℝ) + 1) / R_b * Real.exp 1 :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = Real.exp 1 * ((k : ℝ) + 1) / R_b := by ring
      have hmvt := (convex_Icc uT v).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => (hderiv t).differentiableAt) hd_bd ⟨le_rfl, hv.1⟩ ⟨hv.1, le_rfl⟩
      simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hv.1)] at hmvt
      calc |W v - W uT| ≤ Real.exp 1 * ((k : ℝ) + 1) / R_b * (v - uT) := hmvt
        _ ≤ Real.exp 1 * ((k : ℝ) + 1) / R_b * (v₁ - uT) :=
            mul_le_mul_of_nonneg_left (by linarith only [hv.2]) (by positivity)
        _ = Real.exp 1 * ((k : ℝ) + 1) * (v₁ - uT) / R_b := by ring
    set M_lip : ℝ := Real.exp 1 * ((k : ℝ) + 1) * (v₁ - uT) / R_b
    have hM_nn : 0 ≤ M_lip := by
      dsimp [M_lip]; exact div_nonneg (mul_nonneg (by positivity) (by linarith only [huT_v1])) hRb_pos.le
    have hsub_dom1 : Icc uT v₁ ⊆ Icc (-R_dom) R_dom :=
      (Icc_subset_Icc huT_lo hv1_hi).trans h_dom_sub
    have hmono := intervalIntegral.integral_mono_on huT_v1 hi3a
      (((hF.norm_cont.mono hsub_dom1).intervalIntegrable_of_Icc huT_v1).const_mul M_lip)
      fun v hv => by
        calc (W v - W uT) * f v ≤ |(W v - W uT) * f v| := le_abs_self _
          _ = |W v - W uT| * |f v| := abs_mul _ _
          _ ≤ M_lip * ‖F (v : ℂ)‖ :=
              mul_le_mul (hW_lip v hv) (Complex.abs_re_le_norm _) (abs_nonneg _) hM_nn
    rw [intervalIntegral.integral_const_mul] at hmono
    have hl1_sub : ∫ v in uT..v₁, ‖F (v : ℂ)‖ ≤ 1 := by
      refine le_trans ?_ hF.l1
      rw [intervalIntegral.integral_of_le huT_v1,
        intervalIntegral.integral_of_le (by linarith only [hRb_pos, hRb_dom, hδ0])]
      exact setIntegral_mono_set
        (hF.norm_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun v hv =>
          ⟨lt_of_le_of_lt (by linarith only [huT_lo, hRb_dom, hδ0]) hv.1,
            hv.2.trans (hv1_hi.trans hRb_dom)⟩)
    calc ∫ v in uT..v₁, (W v - W uT) * f v ≤ M_lip * ∫ v in uT..v₁, ‖F (v : ℂ)‖ := hmono
      _ ≤ M_lip * 1 := mul_le_mul_of_nonneg_left hl1_sub hM_nn
      _ = M_lip := mul_one _
  have hTerm3b : ∫ v in v₁..(R_b + δ), (W v - W uT) * f v ≤
      (2 : ℝ) ^ (k + 1) * ((6 / 5 : ℝ) * C₀ * Real.exp (-(5 / 6 : ℝ) * v₁)) := by
    have hW_2 : ∀ v ∈ Icc (-R_b + δ) (R_b + δ), W v ≤ (2 : ℝ) ^ (k + 1) := fun v hv => by
      dsimp [W]
      apply pow_le_pow_left₀
      · have h1 : -1 ≤ (v - δ) / R_b := by rw [le_div_iff₀ hRb_pos]; linarith only [hv.1]
        linarith only [h1]
      · have h2 : (v - δ) / R_b ≤ 1 := by rw [div_le_one hRb_pos]; linarith only [hv.2]
        linarith only [h2]
    have hsub_dom2 : Icc v₁ (R_b + δ) ⊆ Icc (-R_dom) R_dom :=
      (Icc_subset_Icc (huT_lo.trans huT_v1) le_rfl).trans h_dom_sub
    have hmono := intervalIntegral.integral_mono_on hv1_hi hi3b
      (((hF.norm_cont.mono hsub_dom2).intervalIntegrable_of_Icc hv1_hi).const_mul ((2 : ℝ) ^ (k + 1)))
      fun v hv => by
        have hWv_nn : 0 ≤ W v := hW_nn v ⟨(huT_lo.trans huT_v1).trans hv.1, hv.2⟩
        have hWv_hi : W v ≤ (2 : ℝ) ^ (k + 1) := hW_2 v ⟨(huT_lo.trans huT_v1).trans hv.1, hv.2⟩
        have hWuT_hi : W uT ≤ (2 : ℝ) ^ (k + 1) := hW_2 uT ⟨huT_lo, huT_v1.trans hv1_hi⟩
        have habs_W : |W v - W uT| ≤ (2 : ℝ) ^ (k + 1) :=
          abs_le.mpr ⟨by linarith only [hWv_nn, hWuT_hi], by linarith only [hWv_hi, hWuT_nn]⟩
        calc (W v - W uT) * f v ≤ |(W v - W uT) * f v| := le_abs_self _
          _ = |W v - W uT| * |f v| := abs_mul _ _
          _ ≤ (2 : ℝ) ^ (k + 1) * ‖F (v : ℂ)‖ :=
              mul_le_mul habs_W (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)
    rw [intervalIntegral.integral_const_mul] at hmono
    have htail_sub : ∫ v in v₁..(R_b + δ), ‖F (v : ℂ)‖ ≤ ∫ v in v₁..R_dom, ‖F (v : ℂ)‖ := by
      rw [intervalIntegral.integral_of_le hv1_hi,
        intervalIntegral.integral_of_le (hv1_hi.trans hRb_dom)]
      exact setIntegral_mono_set
        (hF.norm_cont.integrableOn_Icc.mono_set
          ((Ioc_subset_Icc_self).trans (Icc_subset_Icc (by linarith only [hv1_1, hv1_hi, hRb_dom]) le_rfl)))
        (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun _ hv => ⟨hv.1, hv.2.trans hRb_dom⟩)
    have htail := htail_sub.trans (hF.tail_norm hC0 hς0 hς_half hv1_1 (hv1_hi.trans hRb_dom))
    exact hmono.trans (mul_le_mul_of_nonneg_left htail (by positivity))
  linarith only [hTerm1, hTerm2, hsplit3, hTerm3a, hTerm3b]

/-! ### Guards -/

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airyZero_inv_deriv_sq_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyZero_inv_deriv_sq_ge

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.densityHyp_uT_le_U0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms densityHyp_uT_le_U0

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.quant_shifted_arc_defect_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quant_shifted_arc_defect_le

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.quant_shifted_line_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quant_shifted_line_le

end FormalResearch.ModularBootstrap.Rigidity
