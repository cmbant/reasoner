module

public import FormalResearch.ModularBootstrap.Rigidity.QuantAiryShiftedContour

/-!
# Quantitative Shifted Nodal Bounds `(teb:node-small)` and `(teb:S1)` (`TE.0'`, `teb:node-small`, `teb:S1`)

Source: `CFT/common/two_edge_bootstrap.tex`, Proposition `TE.0'` (`teb:quant_c1_hb`) and
Proposition `TE.0` (`teb:quant_c1`) at `(P, Q) = (1, 0)` (`N = Ai`, `m₀ = 1`, `t₁ = a₁`,
`r_∞ = 0`), eqs. `(58)` and `(128)`, for type-(II) transported densities
(`Blowup.DensityHyp`).

This leaf module is part of the quantitative route to the `O(E^{1/6})` / `O(E^{1/12})`
rates of Theorem `R` (`rig:R`, `CFT/modular_bootstrap/paper/rigidity.tex`) and the cluster
position rate `O(c^{-1/18} (log c)^{1/6})` of `sr:single-level`(a)
(`CFT/modular_bootstrap/paper/spectral_rigidity.tex`).

Main declaration:
* `airy_shifted_nodal_bound`: combines `quant_shifted_arc_defect_le` and `quant_shifted_line_le`
  on a good circle `R_b ∈ [⌊A²/2⌋₊, ⌊A²/2⌋₊ + 1]` at exponent `k = ⌈4 log A⌉₊` to establish, for
  `E = quantAiryEps A ς d η_tr ≤ ε₀(C₀)`:
  1. `‖F(a₁)‖ ≤ C_node * E` (`(teb:node-small)` at `j = 1`);
  2. `0 ≤ Re F(a_j + δ)` for all `j ≥ 2` with `|a_j| ≤ A² / 2 + 2`;
  3. `∑_{j ∈ S} (1 + |a_j|)^{-1/2} Re F(a_j + δ) ≤ C_node * E` for any finite set `S` of band
     nodes `j ≥ 2` with `|a_j| ≤ 2 E^{-2/3}` (`(teb:S1)`, eq. `(128)`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.Blowup

/-! ### Helper Constants and Bernoulli Bound -/

/-- Bernoulli lower bound `(1 - x)^m ≥ 1 - m x` for `x ≤ 1`. -/
private lemma one_sub_mul_le_pow {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have h1x_nn : 0 ≤ 1 - x := by linarith only [hx1]
    calc 1 - ((m + 1 : ℕ) : ℝ) * x
        ≤ (1 - (m : ℝ) * x) * (1 - x) := by
          push_cast
          have hmx2 : 0 ≤ (m : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x)
          nlinarith only [hmx2]
      _ ≤ (1 - x) ^ m * (1 - x) := mul_le_mul_of_nonneg_right ih h1x_nn

private noncomputable def nodalRfix : ℝ := |airyZero 1| + 2

private lemma nodalRfix_pos : 0 < nodalRfix := by
  unfold nodalRfix; positivity

private lemma nodalRfix_lt_five : nodalRfix < 5 := by
  unfold nodalRfix
  rw [abs_of_neg (airyZero_neg 1)]
  linarith only [airyZero_one.1]

private noncomputable def nodalMfix (C₀ : ℝ) : ℝ :=
  8 * Real.exp (7 / 2) * C₀ * (1 + (nodalRfix + 1)) ^ (1 / 2 : ℝ) *
    Real.exp ((4 / 3 : ℝ) * (nodalRfix + 1) ^ (3 / 2 : ℝ))

private lemma nodalMfix_pos {C₀ : ℝ} (hC0 : 0 < C₀) : 0 < nodalMfix C₀ := by
  unfold nodalMfix
  have := nodalRfix_pos
  positivity

private noncomputable def nodalGap12 : ℝ := airyZero 1 - airyZero 2

private lemma nodalGap12_pos : 0 < nodalGap12 := by
  unfold nodalGap12
  have hlt : airyZero 2 < airyZero 1 := airyZero_lt_of_lt (by norm_num) (by norm_num)
  linarith only [hlt]

private noncomputable def nodalAmin (C₀ : ℝ) : ℝ :=
  max 10000 (100 * (quantC1_U0 C₀ + 6))

private lemma nodalAmin_pos (C₀ : ℝ) : 0 < nodalAmin C₀ :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10000) (le_max_left _ _)

private noncomputable def nodalEps0 (C₀ : ℝ) : ℝ :=
  min (1 / 4) (min (nodalGap12 / 2) (min (1 / √(nodalRfix + 3)) (20 * π / nodalAmin C₀)))

private lemma nodalEps0_pos (C₀ : ℝ) : 0 < nodalEps0 C₀ := by
  unfold nodalEps0
  have h1 := nodalGap12_pos
  have h2 := nodalRfix_pos
  have h3 := nodalAmin_pos C₀
  have hpi := Real.pi_pos
  refine lt_min (by norm_num) (lt_min (half_pos h1) (lt_min (by positivity) ?_))
  exact div_pos (by positivity) h3

private noncomputable def nodalCarc (C₀ : ℝ) : ℝ :=
  60 * √2 * π * √π * Real.exp 1 * C₀

private noncomputable def nodalCline (C₀ : ℝ) : ℝ :=
  Real.exp 1 * (1 + (6 / 5 : ℝ) * C₀) + Real.exp 1 + (12 / 5 : ℝ) * C₀

private noncomputable def nodalCquad (C₀ : ℝ) : ℝ :=
  nodalCarc C₀ + nodalCline C₀

private lemma nodalCquad_pos {C₀ : ℝ} (hC0 : 0 < C₀) : 0 < nodalCquad C₀ := by
  unfold nodalCquad nodalCarc nodalCline
  have := Real.pi_pos
  positivity

private lemma airyAi'_one_sq_pos : 0 < airyAi' (airyZero 1) ^ 2 := by
  have hne : airyAi' (airyZero 1) ≠ 0 := by
    intro h0
    apply airyZero_deriv_ne_zero 1
    rw [deriv_airyAiC_ofReal, h0, Complex.ofReal_zero]
  exact sq_pos_of_ne_zero hne

private noncomputable def nodalCa1 (C₀ : ℝ) : ℝ :=
  max (2 * airyAi' (airyZero 1) ^ 2 * nodalCquad C₀) (nodalMfix C₀) + nodalMfix C₀

private noncomputable def nodalCsum (C₀ : ℝ) : ℝ :=
  nodalCquad C₀ + nodalMfix C₀ / airyAi' (airyZero 1) ^ 2

private noncomputable def nodalConst (C₀ : ℝ) : ℝ :=
  max (nodalCa1 C₀) (50 * nodalCsum C₀) + 1

private lemma nodalConst_pos {C₀ : ℝ} (hC0 : 0 < C₀) : 0 < nodalConst C₀ := by
  unfold nodalConst
  have h1 : 0 < nodalCa1 C₀ := by
    unfold nodalCa1
    have := nodalMfix_pos hC0
    have := le_max_right (2 * airyAi' (airyZero 1) ^ 2 * nodalCquad C₀) (nodalMfix C₀)
    linarith only [ ‹0 < nodalMfix C₀›, this]
  have := le_max_left (nodalCa1 C₀) (50 * nodalCsum C₀)
  linarith only [h1, this]

/-! ### Good-Circle Shifted Quadrature Sum Bound -/

private lemma nodal_good_circle_quad {C₀ A ς d η_tr uT : ℝ} {F : ℂ → ℂ}
    (hC0 : 0 < C₀) (hA10000 : 10000 ≤ A) (hA_U0 : 100 * (quantC1_U0 C₀ + 6) ≤ A)
    (hς0 : 0 ≤ ς) (hd0 : 0 ≤ d) (hη0 : 0 ≤ η_tr)
    (hF : DensityHyp C₀ (A ^ 2) ς η_tr F uT)
    (huT : airyZero 1 - d ≤ uT)
    (hE_quarter : quantAiryEps A ς d η_tr ≤ 1 / 4) :
    ∃ (R_b : ℝ) (k N : ℕ),
      10 ≤ R_b ∧ A ^ 2 / 3 ≤ R_b ∧ R_b ≤ A ^ 2 / 2 + 1 ∧
      ((k : ℝ) + 1 ≤ 30 * A ^ (1 / 6 : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n → (n ≤ N ↔ -airyZero n < R_b)) ∧
      (∑ j ∈ Finset.Icc 1 N,
        (1 + airyZero j / R_b) ^ (k + 1) *
          (F ((airyZero j + quantAiryDelta A ς : ℝ) : ℂ)).re /
            airyAi' (airyZero j) ^ 2 ≤
        nodalCquad C₀ * quantAiryEps A ς d η_tr) := by
  set δ : ℝ := quantAiryDelta A ς
  set E : ℝ := quantAiryEps A ς d η_tr
  have hA_pos : 0 < A := by linarith only [hA10000]
  have h1_U0 : 1 ≤ quantC1_U0 C₀ := one_le_quantC1_U0 C₀
  have hlogA_ge2 : 2 ≤ Real.log A := by
    have hexp2 : Real.exp 2 ≤ A := by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h9 : Real.exp 2 < 9 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        nlinarith only [h3, Real.exp_pos 1]
      linarith only [h9, hA10000]
    exact (Real.log_exp 2).symm.le.trans (Real.log_le_log (Real.exp_pos 2) hexp2)
  have hlogA_le_sqrt : Real.log A ≤ 2 * √A := by
    have hsq_pos : 0 < √A := Real.sqrt_pos.mpr hA_pos
    have h1 := Real.log_le_sub_one_of_pos hsq_pos
    have h2 : Real.log (√A) = Real.log A / 2 := Real.log_sqrt hA_pos.le
    linarith only [h1, h2]
  have hlogA_le_a16 : Real.log A ≤ 6 * A ^ (1 / 6 : ℝ) := by
    have ha16_pos : 0 < A ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hA_pos _
    have h1 := Real.log_le_sub_one_of_pos ha16_pos
    have h2 : Real.log (A ^ (1 / 6 : ℝ)) = (1 / 6 : ℝ) * Real.log A :=
      Real.log_rpow hA_pos (1 / 6 : ℝ)
    linarith only [h1, h2]
  have hδ_ge_log : 40 * π * Real.log A / A ≤ δ := le_max_right _ _
  have h4ς_le_δ : 4 * ς ≤ δ := le_max_left _ _
  have hδ_pos : 0 < δ := by
    have hpi := Real.pi_pos
    exact lt_of_lt_of_le (div_pos (by nlinarith only [hpi, hlogA_ge2]) hA_pos) hδ_ge_log
  have hδ_le_E : δ ≤ E := by dsimp [E, quantAiryEps]; linarith only [hd0, hη0]
  have hd_le_E : d ≤ E := by dsimp [E, quantAiryEps]; linarith only [hδ_pos, hη0]
  have hη_le_E : η_tr ≤ E := by dsimp [E, quantAiryEps]; linarith only [hδ_pos, hd0]
  have hς_le_quarter : ς ≤ 1 / 4 := by linarith only [h4ς_le_δ, hδ_le_E, hE_quarter]
  have hU0_le_A2 : quantC1_U0 C₀ ≤ A ^ 2 := by nlinarith only [hA10000, hA_U0, h1_U0]
  have huT_hi : uT ≤ quantC1_U0 C₀ :=
    densityHyp_uT_le_U0 hF hC0 hς0 (by linarith only [hς_le_quarter])
      (hη_le_E.trans hE_quarter) hU0_le_A2
  set k_b : ℕ := ⌊A ^ 2 / 2⌋₊
  have hkb_ge : 5000 ≤ k_b := Nat.le_floor (by push_cast; nlinarith only [hA10000])
  obtain ⟨R_b, hRb_lo, hRb_hi, hRb_good⟩ := good_circle_ratio_bounds k_b (by omega)
  have hkb_le : (k_b : ℝ) ≤ A ^ 2 / 2 := Nat.floor_le (by positivity)
  have hkb_gt : A ^ 2 / 2 - 1 < (k_b : ℝ) := Nat.sub_one_lt_floor _
  have hRb_10 : 10 ≤ R_b := by
    have : (5000 : ℝ) ≤ (k_b : ℝ) := by exact_mod_cast hkb_ge
    linarith only [this, hRb_lo]
  have hRb_ge_A2_3 : A ^ 2 / 3 ≤ R_b := by nlinarith only [hkb_gt, hRb_lo, hA10000]
  have hRb_le_half1 : R_b ≤ A ^ 2 / 2 + 1 := hRb_hi.trans (by linarith only [hkb_le])
  have hRb_dom1 : R_b + 1 ≤ A ^ 2 := by nlinarith only [hRb_le_half1, hA10000]
  have hgood_nz : ∀ u : ℂ, ‖u‖ = R_b → airyAiC u ≠ 0 := by
    intro u hu h0
    have h1 := (hRb_good u hu).1
    rw [h0, norm_zero, sq, mul_zero] at h1
    have h2 : 0 < 1 / (25 * π) * (1 + R_b) ^ (-(1 / 2) : ℝ) * airyEnv u := by
      have := airyEnv_pos u
      have := Real.pi_pos
      have : 0 < (1 + R_b) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (by linarith only [hRb_10]) _
      positivity
    linarith only [h1, h2]
  obtain ⟨N, hN_split, hD⟩ := airy_circleData (by linarith only [hRb_10]) hgood_nz
  set k : ℕ := ⌈4 * Real.log A⌉₊
  have hk_lo : 4 * Real.log A ≤ (k : ℝ) := Nat.le_ceil _
  have hk_hi : (k : ℝ) ≤ (9 / 2 : ℝ) * Real.log A := by
    have h1 : (k : ℝ) < 4 * Real.log A + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h1, hlogA_ge2]
  have hk1_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, Nat.cast_zero] at hk_lo
    linarith only [hk_lo, hlogA_ge2]
  have hk1_le : (k : ℝ) + 1 ≤ 5 * Real.log A := by linarith only [hk_hi, hlogA_ge2]
  have hk1_30 : (k : ℝ) + 1 ≤ 30 * A ^ (1 / 6 : ℝ) := by linarith only [hk1_le, hlogA_le_a16]
  have harc_raw := quant_shifted_arc_defect_le hF hC0 hς0 hRb_10 hRb_dom1
    hδ_pos (by linarith only [hδ_le_E, hE_quarter]) h4ς_le_δ hk1_pos hD
    (fun w hw him => (hRb_good w hw).2.1 him) (fun w hw him => (hRb_good w hw).2.2 him)
  have hA_inv_le_E : A⁻¹ ≤ E := by
    rw [inv_eq_one_div]
    have h1 : 1 / A ≤ 40 * π * Real.log A / A :=
      div_le_div_of_nonneg_right (by nlinarith only [Real.pi_gt_three, hlogA_ge2]) hA_pos.le
    exact h1.trans (hδ_ge_log.trans hδ_le_E)
  have hratio_pow_le_E : (2 * (k : ℝ) / (Real.exp 1 * (δ * √R_b))) ^ k ≤ E := by
    have hsqrt_Rb : A / √3 ≤ √R_b := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      calc A = √(A ^ 2) := (Real.sqrt_sq hA_pos.le).symm
        _ = √((A ^ 2 / 3) * 3) := by ring_nf
        _ ≤ √(R_b * 3) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hRb_ge_A2_3 (by norm_num))
        _ = √R_b * √3 := Real.sqrt_mul (by linarith only [hRb_10]) 3
    have hden_ge : 120 * Real.log A ≤ Real.exp 1 * (δ * √R_b) := by
      have hδ_sqrt : 40 * π * Real.log A / √3 ≤ δ * √R_b := by
        calc 40 * π * Real.log A / √3
            = (40 * π * Real.log A / A) * (A / √3) := by field_simp [hA_pos.ne']
          _ ≤ δ * √R_b := mul_le_mul hδ_ge_log hsqrt_Rb (by positivity) hδ_pos.le
      have hexp1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp 1; linarith only [this]
      have hsqrt3_le2 : √3 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      have hpi3 : 3 < π := Real.pi_gt_three
      have h1 : 60 * Real.log A ≤ 40 * π * Real.log A / √3 := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        nlinarith only [hsqrt3_le2, hpi3, hlogA_ge2]
      nlinarith only [hexp1_ge2, h1, hδ_sqrt, hlogA_ge2]
    have hratio_le : 2 * (k : ℝ) / (Real.exp 1 * (δ * √R_b)) ≤ Real.exp (-2) := by
      have hnum_le : 2 * (k : ℝ) ≤ 9 * Real.log A := by linarith only [hk_hi]
      have hfrac : 2 * (k : ℝ) / (Real.exp 1 * (δ * √R_b)) ≤ 1 / 9 := by
        rw [div_le_div_iff₀ (by linarith only [hden_ge, hlogA_ge2]) (by norm_num)]
        linarith only [hnum_le, hden_ge, hlogA_ge2]
      have h9_exp : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
        have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have he2_9 : Real.exp 2 < 9 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          nlinarith only [he3, Real.exp_pos 1]
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 2) he2_9.le
      exact hfrac.trans h9_exp
    have hpow_exp : (2 * (k : ℝ) / (Real.exp 1 * (δ * √R_b))) ^ k ≤ A ^ (-1 : ℝ) := by
      calc (2 * (k : ℝ) / (Real.exp 1 * (δ * √R_b))) ^ k
          ≤ (Real.exp (-2)) ^ k := pow_le_pow_left₀ (by positivity) hratio_le k
        _ = Real.exp (-(2 * (k : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-8 * Real.log A) := Real.exp_le_exp.mpr (by linarith only [hk_lo])
        _ = A ^ (-8 : ℝ) := by rw [Real.rpow_def_of_pos hA_pos]; congr 1; ring
        _ ≤ A ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hA10000]) (by norm_num)
    rw [Real.rpow_neg_one] at hpow_exp
    exact hpow_exp.trans hA_inv_le_E
  have harc_le : |(∑ j ∈ Finset.Icc 1 N,
        (1 + airyZero j / R_b) ^ (k + 1) * (F ((airyZero j + δ : ℝ) : ℂ)).re /
          airyAi' (airyZero j) ^ 2) -
      ∫ x in (-R_b)..R_b, (quantShiftedFun F R_b δ k (x : ℂ)).re| ≤ nodalCarc C₀ * E := by
    have hnn : 0 ≤ nodalCarc C₀ := by unfold nodalCarc; have := Real.pi_pos; positivity
    exact harc_raw.trans (mul_le_mul_of_nonneg_left hratio_pow_le_E hnn)
  set v₁ : ℝ := max (quantC1_U0 C₀ + 1) (12 * Real.log A)
  have hv1_1 : 1 ≤ v₁ := (by linarith only [h1_U0] : (1 : ℝ) ≤ quantC1_U0 C₀ + 1).trans (le_max_left _ _)
  have huT_v1 : uT ≤ v₁ := (by linarith only [huT_hi] : uT ≤ quantC1_U0 C₀ + 1).trans (le_max_left _ _)
  have hsqrtA_le : √A ≤ A / 100 := by
    rw [le_div_iff₀ (by norm_num)]
    have hsq : (100 * √A) ^ 2 ≤ A ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA_pos.le]; nlinarith only [hA10000]
    nlinarith only [hsq, Real.sqrt_nonneg A, hA_pos]
  have hv1_quarter : v₁ ≤ A / 4 :=
    max_le (by linarith only [hA_U0, h1_U0]) (by linarith only [hlogA_le_sqrt, hsqrtA_le, hA_pos])
  have hv1_hi : v₁ ≤ R_b + δ := by nlinarith only [hv1_quarter, hRb_ge_A2_3, hA10000, hδ_pos]
  have hk_exp : ((k : ℝ) + 1) * v₁ ≤ R_b := by
    have hk1_A : (k : ℝ) + 1 ≤ A := by linarith only [hk1_le, hlogA_le_sqrt, hsqrtA_le, hA_pos]
    have hprod : ((k : ℝ) + 1) * v₁ ≤ A * (A / 4) :=
      mul_le_mul hk1_A hv1_quarter (by linarith only [hv1_1]) hA_pos.le
    nlinarith only [hprod, hRb_ge_A2_3, hA10000]
  have ha1_lo : -3 < airyZero 1 := by linarith only [airyZero_one.1]
  have huT_lo : -R_b + δ ≤ uT := by
    nlinarith only [huT, ha1_lo, hd_le_E, hδ_le_E, hE_quarter, hRb_ge_A2_3, hA10000]
  have hline_raw := quant_shifted_line_le hF hC0 hς0 (by linarith only [hς_le_quarter]) hη0
    (by linarith only [hRb_10]) (by linarith only [hRb_dom1, hδ_le_E, hE_quarter])
    hδ_pos.le (by linarith only [hδ_le_E, hE_quarter, hRb_10])
    huT_lo huT_v1 hv1_1 hv1_hi hk_exp
  have hexp_Rb_le_E : Real.exp (-(5 / 6 : ℝ) * (R_b + δ)) ≤ E := by
    have h1 : Real.exp (-(5 / 6 : ℝ) * (R_b + δ)) ≤ Real.exp (-10 * Real.log A) := by
      apply Real.exp_le_exp.mpr
      have hlog_le : 12 * Real.log A ≤ R_b + δ := (le_max_right _ _).trans hv1_hi
      linarith only [hlog_le]
    have h2 : Real.exp (-10 * Real.log A) = A ^ (-10 : ℝ) := by
      rw [Real.rpow_def_of_pos hA_pos]; congr 1; ring
    have h3 : A ^ (-10 : ℝ) ≤ A ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hA10000]) (by norm_num)
    rw [Real.rpow_neg_one] at h3
    exact h1.trans ((le_of_eq h2).trans (h3.trans hA_inv_le_E))
  have hlip_le_E : ((k : ℝ) + 1) * (v₁ - uT) / R_b ≤ E := by
    have hv1_uT_A : v₁ - uT ≤ A / 2 := by
      linarith only [hv1_quarter, huT, ha1_lo, hd_le_E, hE_quarter, hA10000]
    have hnum : ((k : ℝ) + 1) * (v₁ - uT) ≤ (5 / 2 : ℝ) * A * Real.log A := by
      have h1 := mul_le_mul hk1_le hv1_uT_A (by linarith only [huT_v1]) (by positivity)
      linarith only [h1]
    have hfrac : ((k : ℝ) + 1) * (v₁ - uT) / R_b ≤ 40 * π * Real.log A / A := by
      rw [div_le_div_iff₀ (by linarith only [hRb_10]) hA_pos]
      have hpi3 : 3 < π := Real.pi_gt_three
      have h1 : ((k : ℝ) + 1) * (v₁ - uT) * A ≤ (5 / 2 : ℝ) * A ^ 2 * Real.log A := by
        have := mul_le_mul_of_nonneg_right hnum hA_pos.le
        linarith only [this]
      have h2 : (5 / 2 : ℝ) * A ^ 2 * Real.log A ≤ 40 * π * Real.log A * R_b := by
        have hRb_40 : (5 / 2 : ℝ) * A ^ 2 ≤ 40 * π * R_b := by
          nlinarith only [hRb_ge_A2_3, hpi3, hA10000]
        have := mul_le_mul_of_nonneg_right hRb_40 (by linarith only [hlogA_ge2])
        linarith only [this]
      exact h1.trans h2
    exact hfrac.trans (hδ_ge_log.trans hδ_le_E)
  have h2k_exp_le_E : (2 : ℝ) ^ (k + 1) * Real.exp (-(5 / 6 : ℝ) * v₁) ≤ 2 * E := by
    have h2_lt_e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp 1; linarith only [this]
    have hpow2 : (2 : ℝ) ^ (k + 1) ≤ 2 * Real.exp ((9 / 2 : ℝ) * Real.log A) := by
      rw [pow_succ]
      calc (2 : ℝ) ^ k * 2 ≤ (Real.exp 1) ^ k * 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two h2_lt_e k) zero_le_two
        _ = 2 * Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one, mul_comm]
        _ ≤ 2 * Real.exp ((9 / 2 : ℝ) * Real.log A) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk_hi) zero_le_two
    have hexp_v1 : Real.exp (-(5 / 6 : ℝ) * v₁) ≤ Real.exp (-10 * Real.log A) := by
      apply Real.exp_le_exp.mpr
      have h12 : 12 * Real.log A ≤ v₁ := le_max_right _ _
      linarith only [h12]
    have hcomb : (2 : ℝ) ^ (k + 1) * Real.exp (-(5 / 6 : ℝ) * v₁) ≤ 2 * A ^ (-1 : ℝ) := by
      calc (2 : ℝ) ^ (k + 1) * Real.exp (-(5 / 6 : ℝ) * v₁)
          ≤ (2 * Real.exp ((9 / 2 : ℝ) * Real.log A)) * Real.exp (-10 * Real.log A) :=
            mul_le_mul hpow2 hexp_v1 (Real.exp_pos _).le (by positivity)
        _ = 2 * Real.exp (-(11 / 2 : ℝ) * Real.log A) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ = 2 * A ^ (-(11 / 2 : ℝ)) := by
            rw [Real.rpow_def_of_pos hA_pos]; congr 2; ring
        _ ≤ 2 * A ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith only [hA10000]) (by norm_num)) zero_le_two
    rw [Real.rpow_neg_one] at hcomb
    exact hcomb.trans (mul_le_mul_of_nonneg_left hA_inv_le_E zero_le_two)
  have hline_le : ∫ x in (-R_b)..R_b, (quantShiftedFun F R_b δ k (x : ℂ)).re ≤
      nodalCline C₀ * E := by
    have h1 : Real.exp 1 * (η_tr + (6 / 5 : ℝ) * C₀ * Real.exp (-(5 / 6 : ℝ) * (R_b + δ))) ≤
        Real.exp 1 * (1 + (6 / 5 : ℝ) * C₀) * E := by
      have ha : η_tr + (6 / 5 : ℝ) * C₀ * Real.exp (-(5 / 6 : ℝ) * (R_b + δ)) ≤
          (1 + (6 / 5 : ℝ) * C₀) * E := by
        have := mul_le_mul_of_nonneg_left hexp_Rb_le_E (show (0 : ℝ) ≤ (6 / 5) * C₀ by positivity)
        linarith only [hη_le_E, this]
      have := mul_le_mul_of_nonneg_left ha (Real.exp_pos 1).le
      linarith only [this]
    have h2 : Real.exp 1 * ((k : ℝ) + 1) * (v₁ - uT) / R_b ≤ Real.exp 1 * E := by
      have : Real.exp 1 * ((k : ℝ) + 1) * (v₁ - uT) / R_b =
          Real.exp 1 * (((k : ℝ) + 1) * (v₁ - uT) / R_b) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hlip_le_E (Real.exp_pos 1).le
    have h3 : (2 : ℝ) ^ (k + 1) * ((6 / 5 : ℝ) * C₀ * Real.exp (-(5 / 6 : ℝ) * v₁)) ≤
        (12 / 5 : ℝ) * C₀ * E := by
      have : (2 : ℝ) ^ (k + 1) * ((6 / 5 : ℝ) * C₀ * Real.exp (-(5 / 6 : ℝ) * v₁)) =
          (6 / 5 : ℝ) * C₀ * ((2 : ℝ) ^ (k + 1) * Real.exp (-(5 / 6 : ℝ) * v₁)) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left h2k_exp_le_E (show (0 : ℝ) ≤ (6 / 5) * C₀ by positivity)
      linarith only [this]
    unfold nodalCline
    linarith only [hline_raw, h1, h2, h3]
  refine ⟨R_b, k, N, hRb_10, hRb_ge_A2_3, hRb_le_half1, hk1_30, hN_split, ?_⟩
  have harc_hi := (abs_le.mp harc_le).2
  unfold nodalCquad
  linarith only [harc_hi, hline_le]

/-! ### Main Theorem: Shifted Nodal Bounds `(teb:node-small)` and `(teb:S1)` -/

/-- **Proposition `TE.0'`: Shifted nodal bounds `(teb:node-small)` and `(teb:S1)`**
(`CFT/common/two_edge_bootstrap.tex`, eqs. `(58)` and `(128)` at `(P, Q) = (1, 0)`, `N = Ai`,
`m₀ = 1`, `r_∞ = 0`): for any `C₀ > 0`, there are `ε₀ > 0` and `C_node > 0` depending only on
`C₀` such that every `Blowup.DensityHyp C₀ (A²) ς η_tr F u_T` (`2 ≤ A`, `0 ≤ ς`, `0 ≤ d`,
`0 ≤ η_tr`, `a₁ - d ≤ u_T`) with `E := quantAiryEps A ς d η_tr ≤ ε₀` satisfies, with
`δ := quantAiryDelta A ς`:
1. `‖F(a₁)‖ ≤ C_node * E`;
2. `0 ≤ Re F(a_j + δ)` for all `j ≥ 2` with `|a_j| ≤ A² / 2 + 2`;
3. for every finite set `S` of band indices `j ≥ 2` with `|a_j| ≤ 2 * E^{-2/3}`,
   `∑_{j ∈ S} (1 + |a_j|)^{-1/2} Re F(a_j + δ) ≤ C_node * E`. -/
theorem airy_shifted_nodal_bound {C₀ : ℝ} (hC0 : 0 < C₀) :
    ∃ (ε₀ C_node : ℝ), 0 < ε₀ ∧ 0 < C_node ∧
      ∀ {A ς d η_tr : ℝ} {F : ℂ → ℂ} {uT : ℝ},
        2 ≤ A → 0 ≤ ς → 0 ≤ d → 0 ≤ η_tr →
        DensityHyp C₀ (A ^ 2) ς η_tr F uT →
        airyZero 1 - d ≤ uT →
        0 < quantAiryEps A ς d η_tr →
        quantAiryEps A ς d η_tr ≤ ε₀ →
        let δ := quantAiryDelta A ς
        let E := quantAiryEps A ς d η_tr
        ‖F (airyZero 1 : ℂ)‖ ≤ C_node * E ∧
        (∀ j : ℕ, 2 ≤ j → |airyZero j| ≤ A ^ 2 / 2 + 2 →
          0 ≤ (F ((airyZero j + δ : ℝ) : ℂ)).re) ∧
        (∀ S : Finset ℕ, (∀ j ∈ S, 2 ≤ j ∧ |airyZero j| ≤ 2 * E ^ (-(2 / 3 : ℝ))) →
          ∑ j ∈ S, (1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) *
            (F ((airyZero j + δ : ℝ) : ℂ)).re ≤ C_node * E) := by
  refine ⟨nodalEps0 C₀, nodalConst C₀, nodalEps0_pos C₀, nodalConst_pos hC0, ?_⟩
  intro A ς d η_tr F uT hA2 hς0 hd0 hη0 hF huT hE_pos hE_le
  set δ : ℝ := quantAiryDelta A ς
  set E : ℝ := quantAiryEps A ς d η_tr
  have h1_U0 : 1 ≤ quantC1_U0 C₀ := one_le_quantC1_U0 C₀
  have hM_fix_pos : 0 < nodalMfix C₀ := nodalMfix_pos hC0
  have hgap_pos : 0 < nodalGap12 := nodalGap12_pos
  have ha1'_pos : 0 < airyAi' (airyZero 1) ^ 2 := airyAi'_one_sq_pos
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [lt_iff_not_ge]
    intro hle
    have h1 := Real.exp_le_exp.mpr hle
    rw [Real.exp_log two_pos] at h1
    have h2 : Real.exp (1 / 2 : ℝ) ^ 2 < 3 := by
      rw [← Real.exp_nat_mul]
      simpa using Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith only [h1, h2, Real.exp_pos (1 / 2 : ℝ)]
  have hlogA_gt : (1 / 2 : ℝ) < Real.log A :=
    lt_of_lt_of_le hlog2 (Real.log_le_log two_pos hA2)
  have hA_pos : 0 < A := by linarith only [hA2]
  have hδ_ge_log : 40 * π * Real.log A / A ≤ δ := le_max_right _ _
  have h4ς_le_δ : 4 * ς ≤ δ := le_max_left _ _
  have hδ_pos : 0 < δ := by
    have hpi := Real.pi_pos
    exact lt_of_lt_of_le (div_pos (by nlinarith only [hpi, hlogA_gt]) hA_pos) hδ_ge_log
  have hδ_le_E : δ ≤ E := by dsimp [E, quantAiryEps]; linarith only [hd0, hη0]
  have hd_le_E : d ≤ E := by dsimp [E, quantAiryEps]; linarith only [hδ_pos, hη0]
  have hE_quarter : E ≤ 1 / 4 := hE_le.trans (min_le_left _ _)
  have hE_gap : E ≤ nodalGap12 / 2 :=
    hE_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hE_Rfix : E ≤ 1 / √(nodalRfix + 3) :=
    hE_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hE_Amin : E ≤ 20 * π / nodalAmin C₀ :=
    hE_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hAmin_le_A : nodalAmin C₀ ≤ A := by
    have hpi := Real.pi_pos
    have h1 : 20 * π / A ≤ 40 * π * Real.log A / A :=
      div_le_div_of_nonneg_right (by nlinarith only [hpi, hlogA_gt]) hA_pos.le
    have h2 : 20 * π / A ≤ 20 * π / nodalAmin C₀ :=
      h1.trans (hδ_ge_log.trans (hδ_le_E.trans hE_Amin))
    have h20pi : 0 < 20 * π := by positivity
    rw [div_le_div_iff₀ hA_pos (nodalAmin_pos C₀)] at h2
    exact le_of_mul_le_mul_left h2 h20pi
  have hA10000 : 10000 ≤ A := (le_max_left 10000 _).trans hAmin_le_A
  have hA_U0 : 100 * (quantC1_U0 C₀ + 6) ≤ A := (le_max_right 10000 _).trans hAmin_le_A
  have hU0_le_A2 : quantC1_U0 C₀ ≤ A ^ 2 := by nlinarith only [hA10000, hA_U0, h1_U0]
  have hRfix_lt5 : nodalRfix < 5 := nodalRfix_lt_five
  have hRfix_pos : 0 < nodalRfix := nodalRfix_pos
  have ha1_lo : -3 < airyZero 1 := by linarith only [airyZero_one.1]
  have hA_inv_le_E : A⁻¹ ≤ E := by
    rw [inv_eq_one_div]
    have hpi := Real.pi_gt_three
    have h1 : 1 / A ≤ 40 * π * Real.log A / A :=
      div_le_div_of_nonneg_right (by nlinarith only [hpi, hlogA_gt]) hA_pos.le
    exact h1.trans (hδ_ge_log.trans hδ_le_E)
  -- Fixed-disc derivative & Lipschitz bound
  have hderiv_fix : ∀ z ∈ closedBall (0 : ℂ) nodalRfix, ‖deriv F z‖ ≤ nodalMfix C₀ := fun z hz => by
    have hRfix_dom : (nodalRfix + 1) + 2 ≤ A ^ 2 := by nlinarith only [hRfix_lt5, hA10000]
    have hς_Rfix : ς * √((nodalRfix + 1) + 2) ≤ 1 := by
      have hς_E : ς ≤ E := by linarith only [h4ς_le_δ, hδ_le_E, hς0]
      have hsq_pos : 0 < √(nodalRfix + 3) := Real.sqrt_pos.mpr (by linarith only [hRfix_pos])
      calc ς * √((nodalRfix + 1) + 2) = ς * √(nodalRfix + 3) := by ring_nf
        _ ≤ (1 / √(nodalRfix + 3)) * √(nodalRfix + 3) :=
            mul_le_mul_of_nonneg_right (hς_E.trans hE_Rfix) hsq_pos.le
        _ = 1 := one_div_mul_cancel hsq_pos.ne'
    have hcut_bd : ∀ u ∈ closedBall (0 : ℂ) (nodalRfix + 1), ‖F u‖ ≤ nodalMfix C₀ := fun u hu => by
      unfold nodalMfix
      exact typeII_cut_bound (by linarith only [hRfix_pos]) hRfix_dom hC0 hς0
        hF.analytic hF.env hς_Rfix hu
    exact (typeII_cauchy_deriv_bounds (hF.analytic.mono
      (closedBall_subset_closedBall (by nlinarith only [hRfix_lt5, hA10000])))
      hM_fix_pos.le hcut_bd hz).1
  have hlip_Rfix : ∀ x y : ℝ, x ∈ Icc (-nodalRfix) nodalRfix → y ∈ Icc (-nodalRfix) nodalRfix →
      ‖F (x : ℂ) - F (y : ℂ)‖ ≤ nodalMfix C₀ * |x - y| := by
    intro x y hx hy
    have hdiff : ∀ z ∈ closedBall (0 : ℂ) nodalRfix, DifferentiableAt ℂ F z := fun z hz =>
      (hF.analytic z (closedBall_subset_closedBall
        (by nlinarith only [hRfix_lt5, hA10000]) hz)).differentiableAt
    have hx_cl : (x : ℂ) ∈ closedBall (0 : ℂ) nodalRfix := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hx
    have hy_cl : (y : ℂ) ∈ closedBall (0 : ℂ) nodalRfix := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hy
    have hm := (convex_closedBall (0 : ℂ) nodalRfix).norm_image_sub_le_of_norm_deriv_le
      hdiff hderiv_fix hy_cl hx_cl
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hm
  -- Clause (2): positivity at shifted band nodes `a_j + δ` (`j ≥ 2`, `|a_j| ≤ A² / 2 + 2`)
  have hband_nn : ∀ j : ℕ, 2 ≤ j → |airyZero j| ≤ A ^ 2 / 2 + 2 →
      0 ≤ (F ((airyZero j + δ : ℝ) : ℂ)).re := by
    intro j hj2 haj_bd
    have haj_le_a2 : airyZero j ≤ airyZero 2 := airyZero_anti (by omega) hj2
    have hδd_gap : δ + d ≤ nodalGap12 := by
      have : δ + d ≤ E := by dsimp [E, quantAiryEps]; linarith only [hη0]
      linarith only [this, hE_gap, hgap_pos]
    have hajδ_le_uT : airyZero j + δ ≤ uT := by
      unfold nodalGap12 at hδd_gap
      linarith only [haj_le_a2, hδd_gap, huT]
    have haj_neg : airyZero j < 0 := airyZero_neg j
    have haj_lo : -(A ^ 2 / 2 + 2) ≤ airyZero j := by
      rw [abs_of_neg haj_neg] at haj_bd; linarith only [haj_bd]
    have hmem : airyZero j + δ ∈ Icc (-(A ^ 2)) (A ^ 2) :=
      ⟨by nlinarith only [haj_lo, hδ_pos, hA10000],
        by linarith only [haj_neg, hδ_le_E, hE_quarter, hU0_le_A2, h1_U0]⟩
    exact hF.nonneg (airyZero j + δ) hmem hajδ_le_uT
  -- Good-circle quadrature sum
  obtain ⟨R_b, k, N, hRb_10, hRb_ge_A2_3, hRb_le_half1, hk1_30, hN_split, hsum_quad⟩ :=
    nodal_good_circle_quad hC0 hA10000 hA_U0 hς0 hd0 hη0 hF huT hE_quarter
  have h1_le_N : 1 ≤ N := (hN_split 1 le_rfl).mpr (by linarith only [ha1_lo, hRb_10])
  have hIcc_split : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  rw [hIcc_split, Finset.sum_insert h1_not_mem] at hsum_quad
  have hterm_nn : ∀ j ∈ Finset.Icc 2 N,
      0 ≤ (1 + airyZero j / R_b) ^ (k + 1) * (F ((airyZero j + δ : ℝ) : ℂ)).re /
        airyAi' (airyZero j) ^ 2 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have haj_lt : -airyZero j < R_b := (hN_split j (by omega)).mp hj.2
    have haj_neg : airyZero j < 0 := airyZero_neg j
    have hw_nn : 0 ≤ (1 + airyZero j / R_b) ^ (k + 1) := by
      apply pow_nonneg
      have : -1 < airyZero j / R_b := by
        rw [lt_div_iff₀ (by linarith only [hRb_10])]; linarith only [haj_lt]
      linarith only [this]
    have hf_nn : 0 ≤ (F ((airyZero j + δ : ℝ) : ℂ)).re :=
      hband_nn j hj.1 (by rw [abs_of_neg haj_neg]; linarith only [haj_lt, hRb_le_half1])
    exact div_nonneg (mul_nonneg hw_nn hf_nn) (sq_nonneg _)
  have hsum2_nn : 0 ≤ ∑ j ∈ Finset.Icc 2 N,
      (1 + airyZero j / R_b) ^ (k + 1) * (F ((airyZero j + δ : ℝ) : ℂ)).re /
        airyAi' (airyZero j) ^ 2 :=
    Finset.sum_nonneg hterm_nn
  -- Weight bounds at `j = 1`
  have hw1_bounds : (1 / 2 : ℝ) ≤ (1 + airyZero 1 / R_b) ^ (k + 1) ∧
      (1 + airyZero 1 / R_b) ^ (k + 1) ≤ 1 := by
    have ha1_neg : airyZero 1 < 0 := airyZero_neg 1
    have hx0 : 0 ≤ -(airyZero 1 / R_b) := by
      rw [← neg_div]
      exact div_nonneg (by linarith only [ha1_neg]) (by linarith only [hRb_10])
    have hx1 : -(airyZero 1 / R_b) ≤ 1 := by
      rw [← neg_div, div_le_one (by linarith only [hRb_10])]
      linarith only [ha1_lo, hRb_10]
    have hbern := one_sub_mul_le_pow hx1 (k + 1)
    rw [sub_neg_eq_add] at hbern
    have hprod_half : (((k + 1 : ℕ) : ℝ) * -(airyZero 1 / R_b)) ≤ 1 / 2 := by
      push_cast
      rw [← neg_div, mul_div_assoc', div_le_iff₀ (by linarith only [hRb_10])]
      have ha16_le_A : A ^ (1 / 6 : ℝ) ≤ A := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hA10000]) (by norm_num : (1 / 6 : ℝ) ≤ 1)
      have hk1_30A : (k : ℝ) + 1 ≤ 30 * A := by linarith only [hk1_30, ha16_le_A]
      have ha1_3 : -airyZero 1 ≤ 3 := by linarith only [ha1_lo]
      have hmul : ((k : ℝ) + 1) * (-airyZero 1) ≤ 90 * A :=
        (mul_le_mul hk1_30A ha1_3 (by linarith only [ha1_neg]) (by positivity)).trans_eq (by ring)
      nlinarith only [hmul, hRb_ge_A2_3, hA10000]
    refine ⟨by linarith only [hbern, hprod_half], ?_⟩
    exact pow_le_one₀ (by linarith only [hx1]) (by linarith only [hx0])
  -- Lipschitz lower and quadrature upper bounds on `Re F(a₁ + δ)`
  have ha1δ_lo : -nodalMfix C₀ * E ≤ (F ((airyZero 1 + δ : ℝ) : ℂ)).re := by
    by_cases hle_uT : airyZero 1 + δ ≤ uT
    · have hmem : airyZero 1 + δ ∈ Icc (-(A ^ 2)) (A ^ 2) :=
        ⟨by nlinarith only [ha1_lo, hδ_pos, hA10000],
          by linarith only [airyZero_neg 1, hδ_le_E, hE_quarter, hU0_le_A2, h1_U0]⟩
      have hnn := hF.nonneg (airyZero 1 + δ) hmem hle_uT
      have : -nodalMfix C₀ * E ≤ 0 := by nlinarith only [hM_fix_pos, hE_pos]
      linarith only [hnn, this]
    · push Not at hle_uT
      have huT_mem_fix : uT ∈ Icc (-nodalRfix) nodalRfix := by
        unfold nodalRfix; rw [abs_of_neg (airyZero_neg 1)]
        exact ⟨by linarith only [huT, hd_le_E, hE_quarter],
          by linarith only [hle_uT, airyZero_neg 1, hδ_le_E, hE_quarter]⟩
      have ha1δ_mem_fix : airyZero 1 + δ ∈ Icc (-nodalRfix) nodalRfix := by
        unfold nodalRfix; rw [abs_of_neg (airyZero_neg 1)]
        exact ⟨by linarith only [hδ_pos], by linarith only [airyZero_neg 1, hδ_le_E, hE_quarter]⟩
      have huT_nn : 0 ≤ (F (uT : ℂ)).re :=
        hF.nonneg uT ⟨by nlinarith only [huT_mem_fix.1, hRfix_lt5, hA10000],
          by nlinarith only [huT_mem_fix.2, hRfix_lt5, hA10000]⟩ le_rfl
      have hdiff := hlip_Rfix (airyZero 1 + δ) uT ha1δ_mem_fix huT_mem_fix
      have hre_diff : |(F ((airyZero 1 + δ : ℝ) : ℂ)).re - (F (uT : ℂ)).re| ≤
          ‖F ((airyZero 1 + δ : ℝ) : ℂ) - F (uT : ℂ)‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have habs_dist : |(airyZero 1 + δ) - uT| ≤ E := by
        rw [abs_of_pos (by linarith only [hle_uT])]
        dsimp [E, quantAiryEps]; linarith only [huT, hη0]
      have hbd : |(F ((airyZero 1 + δ : ℝ) : ℂ)).re - (F (uT : ℂ)).re| ≤ nodalMfix C₀ * E :=
        hre_diff.trans (hdiff.trans (mul_le_mul_of_nonneg_left habs_dist hM_fix_pos.le))
      linarith only [(abs_le.mp hbd).1, huT_nn]
  have ha1δ_hi : (F ((airyZero 1 + δ : ℝ) : ℂ)).re ≤
      2 * airyAi' (airyZero 1) ^ 2 * nodalCquad C₀ * E := by
    have h1 : (1 + airyZero 1 / R_b) ^ (k + 1) * (F ((airyZero 1 + δ : ℝ) : ℂ)).re /
        airyAi' (airyZero 1) ^ 2 ≤ nodalCquad C₀ * E := by
      linarith only [hsum_quad, hsum2_nn]
    by_cases hpos : 0 ≤ (F ((airyZero 1 + δ : ℝ) : ℂ)).re
    · have h2 := (div_le_iff₀ ha1'_pos).mp h1
      have h3 : (1 / 2 : ℝ) * (F ((airyZero 1 + δ : ℝ) : ℂ)).re ≤
          (1 + airyZero 1 / R_b) ^ (k + 1) * (F ((airyZero 1 + δ : ℝ) : ℂ)).re :=
        mul_le_mul_of_nonneg_right hw1_bounds.1 hpos
      nlinarith only [h2, h3]
    · push Not at hpos
      have hcq_pos := nodalCquad_pos hC0
      have : 0 ≤ 2 * airyAi' (airyZero 1) ^ 2 * nodalCquad C₀ * E := by positivity
      linarith only [hpos, this]
  -- Clause (1): `‖F(a₁)‖ ≤ nodalConst C₀ * E`
  have hF_a1_norm : ‖F (airyZero 1 : ℂ)‖ ≤ nodalConst C₀ * E := by
    have ha1_mem_fix : airyZero 1 ∈ Icc (-nodalRfix) nodalRfix := by
      unfold nodalRfix; rw [abs_of_neg (airyZero_neg 1)]
      exact ⟨by linarith only, by linarith only [airyZero_neg 1]⟩
    have ha1δ_mem_fix : airyZero 1 + δ ∈ Icc (-nodalRfix) nodalRfix := by
      unfold nodalRfix; rw [abs_of_neg (airyZero_neg 1)]
      exact ⟨by linarith only [hδ_pos], by linarith only [airyZero_neg 1, hδ_le_E, hE_quarter]⟩
    have hback := hlip_Rfix (airyZero 1) (airyZero 1 + δ) ha1_mem_fix ha1δ_mem_fix
    rw [show airyZero 1 - (airyZero 1 + δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos] at hback
    have him_a1δ : (F ((airyZero 1 + δ : ℝ) : ℂ)).im = 0 :=
      hF.real (airyZero 1 + δ)
        ⟨by nlinarith only [ha1δ_mem_fix.1, hRfix_lt5, hA10000],
          by nlinarith only [ha1δ_mem_fix.2, hRfix_lt5, hA10000]⟩
    have hnorm_a1δ : ‖F ((airyZero 1 + δ : ℝ) : ℂ)‖ ≤
        max (2 * airyAi' (airyZero 1) ^ 2 * nodalCquad C₀) (nodalMfix C₀) * E := by
      have heq_re : F ((airyZero 1 + δ : ℝ) : ℂ) =
          (((F ((airyZero 1 + δ : ℝ) : ℂ)).re : ℝ) : ℂ) :=
        Complex.ext rfl (by rw [him_a1δ]; rfl)
      rw [heq_re, Complex.norm_real, Real.norm_eq_abs, abs_le]
      refine ⟨?_, ?_⟩
      · have hM_le : nodalMfix C₀ ≤
            max (2 * airyAi' (airyZero 1) ^ 2 * nodalCquad C₀) (nodalMfix C₀) := le_max_right _ _
        have := mul_le_mul_of_nonneg_right hM_le hE_pos.le
        linarith only [ha1δ_lo, this]
      · have hQ_le : 2 * airyAi' (airyZero 1) ^ 2 * nodalCquad C₀ ≤
            max (2 * airyAi' (airyZero 1) ^ 2 * nodalCquad C₀) (nodalMfix C₀) := le_max_left _ _
        have := mul_le_mul_of_nonneg_right hQ_le hE_pos.le
        linarith only [ha1δ_hi, this]
    have htri : ‖F (airyZero 1 : ℂ)‖ ≤
        ‖F ((airyZero 1 + δ : ℝ) : ℂ)‖ +
          ‖F (airyZero 1 : ℂ) - F ((airyZero 1 + δ : ℝ) : ℂ)‖ := by
      calc ‖F (airyZero 1 : ℂ)‖
          = ‖F ((airyZero 1 + δ : ℝ) : ℂ) +
              (F (airyZero 1 : ℂ) - F ((airyZero 1 + δ : ℝ) : ℂ))‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have hca1_le : nodalCa1 C₀ ≤ nodalConst C₀ := by
      unfold nodalConst
      have := le_max_left (nodalCa1 C₀) (50 * nodalCsum C₀)
      linarith only [this]
    calc ‖F (airyZero 1 : ℂ)‖
        ≤ max (2 * airyAi' (airyZero 1) ^ 2 * nodalCquad C₀) (nodalMfix C₀) * E +
            nodalMfix C₀ * δ := htri.trans (add_le_add hnorm_a1δ hback)
      _ ≤ nodalCa1 C₀ * E := by
          unfold nodalCa1
          have := mul_le_mul_of_nonneg_left hδ_le_E hM_fix_pos.le
          linarith only [this]
      _ ≤ nodalConst C₀ * E := mul_le_mul_of_nonneg_right hca1_le hE_pos.le
  -- Weighted band sum `≤ nodalCsum C₀ * E`
  have hsum2_le : ∑ j ∈ Finset.Icc 2 N,
      (1 + airyZero j / R_b) ^ (k + 1) * (F ((airyZero j + δ : ℝ) : ℂ)).re /
        airyAi' (airyZero j) ^ 2 ≤ nodalCsum C₀ * E := by
    have hw1_lower : -(nodalMfix C₀ / airyAi' (airyZero 1) ^ 2 * E) ≤
        (1 + airyZero 1 / R_b) ^ (k + 1) * (F ((airyZero 1 + δ : ℝ) : ℂ)).re /
          airyAi' (airyZero 1) ^ 2 := by
      rw [neg_le_iff_add_nonneg]
      by_cases hpos : 0 ≤ (F ((airyZero 1 + δ : ℝ) : ℂ)).re
      · have t1 : 0 ≤ (1 + airyZero 1 / R_b) ^ (k + 1) * (F ((airyZero 1 + δ : ℝ) : ℂ)).re /
            airyAi' (airyZero 1) ^ 2 :=
          div_nonneg (mul_nonneg (by linarith only [hw1_bounds.1]) hpos) ha1'_pos.le
        have t2 : 0 ≤ nodalMfix C₀ / airyAi' (airyZero 1) ^ 2 * E := by positivity
        linarith only [t1, t2]
      · push Not at hpos
        have hm1 : -(nodalMfix C₀ * E) ≤ (1 + airyZero 1 / R_b) ^ (k + 1) *
            (F ((airyZero 1 + δ : ℝ) : ℂ)).re := by
          have hw1_mul : (F ((airyZero 1 + δ : ℝ) : ℂ)).re ≤
              (1 + airyZero 1 / R_b) ^ (k + 1) * (F ((airyZero 1 + δ : ℝ) : ℂ)).re := by
            nlinarith only [hw1_bounds.2, hpos]
          linarith only [ha1δ_lo, hw1_mul]
        have hdiv := div_le_div_of_nonneg_right hm1 ha1'_pos.le
        have hrew : -(nodalMfix C₀ * E) / airyAi' (airyZero 1) ^ 2 =
            -(nodalMfix C₀ / airyAi' (airyZero 1) ^ 2 * E) := by ring
        linarith only [hdiv, hrew]
    unfold nodalCsum
    linarith only [hsum_quad, hw1_lower]
  -- Clause (3): `(teb:S1)` for `|a_j| ≤ 2 E^{-2/3}`
  refine ⟨hF_a1_norm, hband_nn, fun S hS => ?_⟩
  have hE_rpow_le : E ^ (-(2 / 3 : ℝ)) ≤ A ^ (2 / 3 : ℝ) := by
    calc E ^ (-(2 / 3 : ℝ)) ≤ (A⁻¹) ^ (-(2 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hA_pos) hA_inv_le_E (by norm_num)
      _ = A ^ (2 / 3 : ℝ) := by
          rw [Real.inv_rpow hA_pos.le, Real.rpow_neg hA_pos.le, inv_inv]
  have h2E_k1_Rb : 2 * E ^ (-(2 / 3 : ℝ)) * ((k : ℝ) + 1) ≤ R_b / 2 := by
    have hmul1 : 2 * E ^ (-(2 / 3 : ℝ)) * ((k : ℝ) + 1) ≤
        2 * A ^ (2 / 3 : ℝ) * (30 * A ^ (1 / 6 : ℝ)) := by
      have h1 : 2 * E ^ (-(2 / 3 : ℝ)) ≤ 2 * A ^ (2 / 3 : ℝ) := by linarith only [hE_rpow_le]
      exact mul_le_mul h1 hk1_30 (by positivity) (by positivity)
    have hrpow_add : A ^ (2 / 3 : ℝ) * A ^ (1 / 6 : ℝ) = A ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_add hA_pos]; norm_num
    have ha56_A : A ^ (5 / 6 : ℝ) ≤ A := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hA10000]) (by norm_num : (5 / 6 : ℝ) ≤ 1)
    have h60A : 2 * A ^ (2 / 3 : ℝ) * (30 * A ^ (1 / 6 : ℝ)) ≤ 60 * A := by
      calc 2 * A ^ (2 / 3 : ℝ) * (30 * A ^ (1 / 6 : ℝ))
          = 60 * (A ^ (2 / 3 : ℝ) * A ^ (1 / 6 : ℝ)) := by ring
        _ = 60 * A ^ (5 / 6 : ℝ) := by rw [hrpow_add]
        _ ≤ 60 * A := mul_le_mul_of_nonneg_left ha56_A (by norm_num)
    nlinarith only [hmul1, h60A, hRb_ge_A2_3, hA10000]
  have hS_sub : S ⊆ Finset.Icc 2 N := by
    intro j hj
    obtain ⟨hj2, hj_abs⟩ := hS j hj
    rw [Finset.mem_Icc]
    refine ⟨hj2, (hN_split j (by omega)).mpr ?_⟩
    rw [abs_of_neg (airyZero_neg j)] at hj_abs
    have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
    have h1 : -airyZero j ≤ 2 * E ^ (-(2 / 3 : ℝ)) * ((k : ℝ) + 1) :=
      hj_abs.trans (le_mul_of_one_le_right (by positivity) hk1_ge1)
    linarith only [h1, h2E_k1_Rb, hRb_10]
  have hpt_S : ∀ j ∈ S,
      (1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * (F ((airyZero j + δ : ℝ) : ℂ)).re ≤
        50 * ((1 + airyZero j / R_b) ^ (k + 1) * (F ((airyZero j + δ : ℝ) : ℂ)).re /
          airyAi' (airyZero j) ^ 2) := by
    intro j hj
    obtain ⟨hj2, hj_abs⟩ := hS j hj
    have hj_Icc := hS_sub hj
    have haj_neg : airyZero j < 0 := airyZero_neg j
    have haj_lt : -airyZero j < R_b := (hN_split j (by omega)).mp (Finset.mem_Icc.mp hj_Icc).2
    have hf_nn : 0 ≤ (F ((airyZero j + δ : ℝ) : ℂ)).re :=
      hband_nn j hj2 (by rw [abs_of_neg haj_neg]; linarith only [haj_lt, hRb_le_half1])
    have hwj_half : (1 / 2 : ℝ) ≤ (1 + airyZero j / R_b) ^ (k + 1) := by
      have hx1 : -(airyZero j / R_b) ≤ 1 := by
        rw [← neg_div, div_le_one (by linarith only [hRb_10])]; linarith only [haj_lt]
      have hbern := one_sub_mul_le_pow hx1 (k + 1)
      rw [sub_neg_eq_add] at hbern
      have hprod_half : (((k + 1 : ℕ) : ℝ) * -(airyZero j / R_b)) ≤ 1 / 2 := by
        push_cast
        rw [← neg_div, mul_div_assoc', div_le_iff₀ (by linarith only [hRb_10])]
        rw [abs_of_neg haj_neg] at hj_abs
        have hmul := mul_le_mul_of_nonneg_left hj_abs (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
        have hmul' : ((k : ℝ) + 1) * -airyZero j ≤ 2 * E ^ (-(2 / 3 : ℝ)) * ((k : ℝ) + 1) := by
          linarith only [hmul]
        linarith only [hmul', h2E_k1_Rb]
      linarith only [hbern, hprod_half]
    have hwt := airyZero_inv_deriv_sq_ge j
    calc (1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * (F ((airyZero j + δ : ℝ) : ℂ)).re
        = 50 * ((1 / 2 : ℝ) * ((1 / 25 : ℝ) * (1 + |airyZero j|) ^ (-(1 / 2 : ℝ))) *
            (F ((airyZero j + δ : ℝ) : ℂ)).re) := by ring
      _ ≤ 50 * ((1 + airyZero j / R_b) ^ (k + 1) * (1 / airyAi' (airyZero j) ^ 2) *
            (F ((airyZero j + δ : ℝ) : ℂ)).re) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hwj_half hwt (by positivity) (by linarith only [hwj_half])) hf_nn
      _ = 50 * ((1 + airyZero j / R_b) ^ (k + 1) * (F ((airyZero j + δ : ℝ) : ℂ)).re /
            airyAi' (airyZero j) ^ 2) := by ring
  have h50_le : 50 * nodalCsum C₀ ≤ nodalConst C₀ := by
    unfold nodalConst
    have := le_max_right (nodalCa1 C₀) (50 * nodalCsum C₀)
    linarith only [this]
  calc ∑ j ∈ S, (1 + |airyZero j|) ^ (-(1 / 2 : ℝ)) * (F ((airyZero j + δ : ℝ) : ℂ)).re
      ≤ ∑ j ∈ S, 50 * ((1 + airyZero j / R_b) ^ (k + 1) * (F ((airyZero j + δ : ℝ) : ℂ)).re /
          airyAi' (airyZero j) ^ 2) := Finset.sum_le_sum hpt_S
    _ = 50 * ∑ j ∈ S, (1 + airyZero j / R_b) ^ (k + 1) * (F ((airyZero j + δ : ℝ) : ℂ)).re /
          airyAi' (airyZero j) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ 50 * ∑ j ∈ Finset.Icc 2 N,
          (1 + airyZero j / R_b) ^ (k + 1) * (F ((airyZero j + δ : ℝ) : ℂ)).re /
            airyAi' (airyZero j) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun j hj _ => hterm_nn j hj) (by norm_num)
    _ ≤ 50 * (nodalCsum C₀ * E) := mul_le_mul_of_nonneg_left hsum2_le (by norm_num)
    _ = (50 * nodalCsum C₀) * E := by ring
    _ ≤ nodalConst C₀ * E := mul_le_mul_of_nonneg_right h50_le hE_pos.le

/-! ### Guards -/

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airy_shifted_nodal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_shifted_nodal_bound

end FormalResearch.ModularBootstrap.Rigidity
