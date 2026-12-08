module

public import FormalResearch.ModularBootstrap.Rigidity.QuantAiryNorm

/-!
# Quantitative Airy `C¹` / `L¹` Stability and Violator Slopes (`TE.0'` at `m₀ = 1`, `N = Ai`)

Source: `CFT/common/two_edge_bootstrap.tex`, Proposition `TE.0'` (`teb:quant_c1_hb`), Proposition `TE.0` (`teb:quant_c1`), and Remark `TE.0♭`
(`teb:quant_c1_near`) specialized to `(P, Q) = (1, 0)` (`N = Ai`, `m₀ = 1`,
`t₁ = a₁ = airyZero 1`, `δ_* = a₁ - a₂`, `G₀ = airyProfile = f_* / (2 L_*)`, `r_∞ = 0`).

This leaf module completes the profile stage of the quantitative route to `rig:R`:
1. Rescales the paper's `(Q2_N)` total-variation bound `∫_{-A²}^{A²} ‖F‖ ≤ 1 + η_tr` and strict
   threshold condition `-R' < uT` to `Blowup.DensityHyp C₀ (A²) ς (2 η_tr) ((1 + η_tr)⁻¹ • F) uT`.
2. Defines the exact universal Airy constants of `TE.0'`(2)–(3):
   * `airyKappaStar := Ai'(a₁)² / (8 L_*) = |G₀'(a₁)| / 4 > 0`,
   * `airySlopeSup := sup_{x ∈ [a₁ - 1, a₁ + 1]} ‖G₀'(x)‖` (`C₁ = 1 + airySlopeSup`),
   * `airyEta0 ∈ (0, min (a₁ - a₂) (1 / 2)]` with `Re G₀' ≤ -3 κ_*` on `[a₁ - η₀, a₁ + η₀]`.
3. Exports the explicit-hypothesis headline theorems `teb_quant_c1_airy_rate` (`TE.0'`(1)) and
   `teb_quant_c1_airy_violator_and_slopes` (`TE.0'`(2)–(3)) with exact constant dependences.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special
open FormalResearch.ModularBootstrap.Blowup
open FormalResearch.ModularBootstrap.ConcreteBootstrap

/-! ### Section 1: Universal Airy Slope Constants of `TE.0'`(2)–(3) -/

private lemma abs_airyZero_one_lt_three : |airyZero 1| < 3 := by
  rw [abs_of_neg (airyZero_neg 1)]
  linarith only [airyZero_one.1]

/-- Exact `TE.0'`(2)–(3) Airy slope constant `κ_* := Ai'(a₁)² / (8 L_*) = |G₀'(a₁)| / 4 > 0`
(`CFT/common/two_edge_bootstrap.tex`). -/
noncomputable def airyKappaStar : ℝ :=
  airyAi' (airyZero 1) ^ 2 / (8 * LStar)

lemma airyKappaStar_pos : 0 < airyKappaStar := by
  have hne : airyAi' (airyZero 1) ≠ 0 := fun h0 =>
    airyZero_deriv_ne_zero 1 (by rw [deriv_airyAiC_ofReal, h0, Complex.ofReal_zero])
  have hsq : 0 < airyAi' (airyZero 1) ^ 2 := sq_pos_of_ne_zero hne
  have hL : 0 < LStar := LStar_pos
  unfold airyKappaStar
  positivity

lemma deriv_airyProfile_a1 :
    deriv airyProfile (airyZero 1 : ℂ) = ((-4 * airyKappaStar : ℝ) : ℂ) := by
  have hfun : airyProfile = fun z : ℂ => (((2 * LStar)⁻¹ : ℝ) : ℂ) * airyExtremal z := by
    ext z
    rw [airyProfile_eq_div_two_LStar, div_eq_inv_mul]
    push_cast
    ring
  have hd : HasDerivAt airyProfile
      ((((2 * LStar)⁻¹ : ℝ) : ℂ) * deriv airyExtremal (airyZero 1 : ℂ)) (airyZero 1 : ℂ) := by
    rw [hfun]
    exact (differentiable_airyExtremal (airyZero 1 : ℂ)).hasDerivAt.const_mul _
  rw [hd.deriv, airyExtremal_deriv_a1]
  have hreal : -((2 * LStar)⁻¹ * airyAi' (airyZero 1) ^ 2) = -4 * airyKappaStar := by
    unfold airyKappaStar
    rw [div_eq_mul_inv, mul_inv, mul_inv]
    ring
  rw [← hreal]
  push_cast
  ring

private lemma airyProfile_analyticOnNhd_univ : AnalyticOnNhd ℂ airyProfile univ :=
  (analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
    (normProfile_differentiable airyExtremalProfile).differentiableOn

private lemma continuous_deriv_airyProfile_real :
    Continuous (fun x : ℝ => deriv airyProfile (x : ℂ)) :=
  continuous_iff_continuousAt.mpr fun x =>
    ((airyProfile_analyticOnNhd_univ.deriv (x : ℂ) (mem_univ _)).continuousAt).comp
      continuous_ofReal.continuousAt

/-- Exact `TE.0'`(2)–(3) slope supremum `sup_{x ∈ [a₁ - 1, a₁ + 1]} ‖G₀'(x)‖`
(`CFT/common/two_edge_bootstrap.tex`, where `C₁ = 1 + airySlopeSup`). -/
noncomputable def airySlopeSup : ℝ :=
  sSup ((fun x : ℝ => ‖deriv airyProfile (x : ℂ)‖) '' Icc (airyZero 1 - 1) (airyZero 1 + 1))

lemma norm_deriv_airyProfile_le_airySlopeSup {x : ℝ}
    (hx : x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1)) :
    ‖deriv airyProfile (x : ℂ)‖ ≤ airySlopeSup := by
  have hcomp : IsCompact
      ((fun t : ℝ => ‖deriv airyProfile (t : ℂ)‖) '' Icc (airyZero 1 - 1) (airyZero 1 + 1)) :=
    isCompact_Icc.image continuous_deriv_airyProfile_real.norm
  exact le_csSup hcomp.bddAbove (mem_image_of_mem _ hx)

lemma airySlopeSup_nonneg : 0 ≤ airySlopeSup :=
  (norm_nonneg _).trans
    (norm_deriv_airyProfile_le_airySlopeSup ⟨by linarith only, by linarith only⟩)

lemma airyEta0_exists :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ min (airyZero 1 - airyZero 2) (1 / 2) ∧
      ∀ x ∈ Icc (airyZero 1 - η₀) (airyZero 1 + η₀),
        (deriv airyProfile (x : ℂ)).re ≤ -3 * airyKappaStar := by
  have hgap : 0 < airyZero 1 - airyZero 2 := by
    have hlt := airyZero_strictAnti (le_rfl : 1 ≤ 1)
    linarith only [hlt]
  have hκ : 0 < airyKappaStar := airyKappaStar_pos
  have hc : ContinuousAt (fun x : ℝ => (deriv airyProfile (x : ℂ)).re) (airyZero 1) :=
    (Complex.continuous_re.comp continuous_deriv_airyProfile_real).continuousAt
  have hval : (deriv airyProfile (airyZero 1 : ℂ)).re = -4 * airyKappaStar := by
    rw [deriv_airyProfile_a1, Complex.ofReal_re]
  have hev : ∀ᶠ x : ℝ in 𝓝 (airyZero 1), (deriv airyProfile (x : ℂ)).re ≤ -3 * airyKappaStar := by
    rw [ContinuousAt, hval] at hc
    exact hc (Iic_mem_nhds (by linarith only [hκ]))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set η₀ : ℝ := min (δ / 2) (min (airyZero 1 - airyZero 2) (1 / 2))
  have hη₀_pos : 0 < η₀ := lt_min (half_pos hδ_pos) (lt_min hgap (by norm_num))
  refine ⟨η₀, hη₀_pos, min_le_right _ _, fun x hx => hδ x ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have hsub : |x - airyZero 1| ≤ η₀ :=
    abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  exact lt_of_le_of_lt (hsub.trans (min_le_left _ _)) (half_lt_self hδ_pos)

/-- Universal `TE.0'`(2)–(3) neighborhood radius `η₀ ∈ (0, min (a₁ - a₂, 1 / 2)]` around `a₁` on
which `Re G₀' ≤ -3 κ_*` (`CFT/common/two_edge_bootstrap.tex`). -/
noncomputable def airyEta0 : ℝ :=
  Classical.choose airyEta0_exists

lemma airyEta0_spec :
    0 < airyEta0 ∧ airyEta0 ≤ min (airyZero 1 - airyZero 2) (1 / 2) ∧
      ∀ x ∈ Icc (airyZero 1 - airyEta0) (airyZero 1 + airyEta0),
        (deriv airyProfile (x : ℂ)).re ≤ -3 * airyKappaStar :=
  Classical.choose_spec airyEta0_exists

lemma airyEta0_pos : 0 < airyEta0 := airyEta0_spec.1

lemma airyEta0_le : airyEta0 ≤ min (airyZero 1 - airyZero 2) (1 / 2) := airyEta0_spec.2.1

lemma airyEta0_le_half : airyEta0 ≤ 1 / 2 := airyEta0_le.trans (min_le_right _ _)

/-! ### Section 2: Rescaling Bridge from Explicit `(Q1)` + `(Q2_N)` to `Blowup.DensityHyp` -/

/-- Rescaling `F₁ := (1 + η_tr)⁻¹ • F` turns the explicit `(Q1)` and `(Q2_N)` hypotheses of
Proposition `TE.0'` (`∫_{-A²}^{A²} ‖F‖ ≤ 1 + η_tr`, strict `-R' < uT`) into
`Blowup.DensityHyp C₀ (A²) ς (2 * η_tr) F₁ uT`. -/
lemma densityHyp_of_teb_q2 {C₀ A ς η_tr uT : ℝ} {F : ℂ → ℂ}
    (hη0 : 0 ≤ η_tr) (huT_lo : -(A ^ 2) < uT)
    (hF_an : AnalyticOnNhd ℂ F (closedBall (0 : ℂ) (A ^ 2)))
    (hF_real : ∀ x ∈ Icc (-(A ^ 2)) (A ^ 2), (F (x : ℂ)).im = 0)
    (hF_env : ∀ u ∈ closedBall (0 : ℂ) (A ^ 2), ¬ (u.im = 0 ∧ u.re ≤ 0) →
      ‖F u‖ ≤ C₀ * airyEnv u * Real.exp (ς * (u ^ (1 / 2 : ℂ)).re) *
        ‖u‖ ^ (-(1 / 2 : ℝ)) * ((u ^ (1 / 2 : ℂ)).re)⁻¹)
    (hF_nonneg : ∀ x ∈ Icc (-(A ^ 2)) (A ^ 2), x ≤ uT → 0 ≤ (F (x : ℂ)).re)
    (hF_l1 : ∫ x in (-(A ^ 2))..(A ^ 2), ‖F (x : ℂ)‖ ≤ 1 + η_tr)
    (hF_neg : (1 / 2 : ℝ) - η_tr ≤ ∫ x in (-(A ^ 2))..(A ^ 2), max 0 (-(F (x : ℂ)).re))
    (hF_top : ∀ R' ∈ Icc (0 : ℝ) (A ^ 2), -R' < uT →
      ∫ x in (-R')..(A ^ 2), (F (x : ℂ)).re ≤ η_tr) :
    DensityHyp C₀ (A ^ 2) ς (2 * η_tr)
      (fun z => (((1 + η_tr)⁻¹ : ℝ) : ℂ) * F z) uT := by
  set s : ℝ := (1 + η_tr)⁻¹
  have h1η_pos : 0 < 1 + η_tr := by linarith only [hη0]
  have hs_pos : 0 < s := inv_pos.mpr h1η_pos
  have hs_le1 : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hη0])
  refine
    { analytic := ?_
      real := ?_
      env := ?_
      nonneg := ?_
      l1 := ?_
      neg := ?_
      top := ?_ }
  · have hconst : AnalyticOnNhd ℂ (fun _ : ℂ => ((s : ℝ) : ℂ)) (closedBall (0 : ℂ) (A ^ 2)) :=
      analyticOnNhd_const
    exact hconst.mul hF_an
  · intro x hx
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hF_real x hx,
      mul_zero, zero_mul, add_zero]
  · intro u hu hcut
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs_le1).trans (hF_env u hu hcut)
  · intro x hx hxuT
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg hs_pos.le (hF_nonneg x hx hxuT)
  · have hcongr : ∀ x : ℝ, ‖(((s : ℝ) : ℂ) * F (x : ℂ))‖ = s * ‖F (x : ℂ)‖ := fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul]
    calc s * ∫ x in (-(A ^ 2))..(A ^ 2), ‖F (x : ℂ)‖
        ≤ s * (1 + η_tr) := mul_le_mul_of_nonneg_left hF_l1 hs_pos.le
      _ = 1 := inv_mul_cancel₀ h1η_pos.ne'
  · have hcongr : ∀ x : ℝ, max 0 (-((((s : ℝ) : ℂ) * F (x : ℂ)).re)) =
        s * max 0 (-(F (x : ℂ)).re) := fun x => by
      rw [Complex.re_ofReal_mul, show -(s * (F (x : ℂ)).re) = s * (-(F (x : ℂ)).re) by ring,
        mul_max_of_nonneg _ _ hs_pos.le, mul_zero]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul]
    have h1 : (1 / 2 - 2 * η_tr) * (1 + η_tr) ≤ (1 / 2 : ℝ) - η_tr := by
      nlinarith only [hη0, sq_nonneg η_tr]
    have h2 : (1 / 2 : ℝ) - 2 * η_tr ≤ s * ((1 / 2 : ℝ) - η_tr) := by
      dsimp [s]
      rw [← div_eq_inv_mul, le_div_iff₀ h1η_pos]
      exact h1
    exact h2.trans (mul_le_mul_of_nonneg_left hF_neg hs_pos.le)
  · intro R' hR' hR'uT
    have hcongr : ∀ x : ℝ, ((((s : ℝ) : ℂ) * F (x : ℂ)).re) = s * (F (x : ℂ)).re :=
      fun x => Complex.re_ofReal_mul _ _
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul]
    have hF_R' : ∫ x in (-R')..(A ^ 2), (F (x : ℂ)).re ≤ η_tr := by
      rcases lt_or_eq_of_le hR'uT with hlt | heq
      · exact hF_top R' hR' hlt
      · have hcont_re : ContinuousOn (fun x : ℝ => (F (x : ℂ)).re) (Icc (-(A ^ 2)) (A ^ 2)) :=
          Complex.continuous_re.comp_continuousOn
            (hF_an.continuousOn.comp continuous_ofReal.continuousOn fun x hx => by
              rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
              exact abs_le.mpr hx)
        have hle1 : -(A ^ 2) ≤ -R' := by linarith only [hR'.2]
        have hle2 : -R' ≤ A ^ 2 := by
          have hA2_nn := sq_nonneg A
          linarith only [hR'.1, hA2_nn]
        have hi1 := (hcont_re.mono (Icc_subset_Icc le_rfl hle2)).intervalIntegrable_of_Icc
          (μ := volume) hle1
        have hi2 := (hcont_re.mono (Icc_subset_Icc hle1 le_rfl)).intervalIntegrable_of_Icc
          (μ := volume) hle2
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hleft_nn : 0 ≤ ∫ x in (-(A ^ 2))..(-R'), (F (x : ℂ)).re :=
          intervalIntegral.integral_nonneg hle1 fun x hx =>
            hF_nonneg x ⟨hx.1, hx.2.trans hle2⟩ (by linarith only [hx.2, heq])
        have hfull := hF_top (A ^ 2) ⟨sq_nonneg A, le_rfl⟩ huT_lo
        linarith only [hsplit, hleft_nn, hfull]
    calc s * ∫ x in (-R')..(A ^ 2), (F (x : ℂ)).re
        ≤ s * η_tr := mul_le_mul_of_nonneg_left hF_R' hs_pos.le
      _ ≤ 1 * η_tr := mul_le_mul_of_nonneg_right hs_le1 hη0
      _ ≤ 2 * η_tr := by linarith only [hη0]

private lemma quantAiryDelta_nonneg {A ς : ℝ} (hς0 : 0 ≤ ς) :
    0 ≤ quantAiryDelta A ς :=
  (mul_nonneg (by norm_num) hς0).trans (le_max_left _ _)

private lemma quantAiryEps_two_eta_bounds {A ς d η_tr : ℝ}
    (hς0 : 0 ≤ ς) (hd0 : 0 ≤ d) (hη0 : 0 ≤ η_tr) :
    quantAiryEps A ς d η_tr ≤ quantAiryEps A ς d (2 * η_tr) ∧
    quantAiryEps A ς d (2 * η_tr) ≤ 2 * quantAiryEps A ς d η_tr ∧
    d ≤ quantAiryEps A ς d η_tr ∧
    η_tr ≤ quantAiryEps A ς d η_tr := by
  have hδ0 := quantAiryDelta_nonneg (A := A) hς0
  unfold quantAiryEps
  exact ⟨by linarith only [hη0], by linarith only [hδ0, hd0, hη0],
    by linarith only [hδ0, hη0], by linarith only [hδ0, hd0]⟩

private lemma two_mul_rpow_sixth_le {E : ℝ} (hE0 : 0 ≤ E) :
    (2 * E) ^ (1 / 6 : ℝ) ≤ 2 * E ^ (1 / 6 : ℝ) := by
  rw [Real.mul_rpow (by norm_num) hE0]
  have h2 : (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
    nth_rewrite 2 [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hE0 _)

private lemma neg_A_sq_lt_uT {A d uT : ℝ} (hA2 : 2 ≤ A) (hd_half : d ≤ 1 / 2)
    (huT : airyZero 1 - d ≤ uT) : -(A ^ 2) < uT := by
  have hA4 : 4 ≤ A ^ 2 := by nlinarith only [hA2]
  have ha1 : -3 < airyZero 1 := (abs_lt.mp abs_airyZero_one_lt_three).1
  linarith only [hA4, ha1, hd_half, huT]

/-! ### Section 3: Headline Theorems (`TE.0'`(1) and `TE.0'`(2)–(3) at `m₀ = 1`, `N = Ai`) -/

/-- **Proposition `TE.0'`(1) at `(P, Q) = (1, 0)`, `N = Ai`, `m₀ = 1`, `r_∞ = 0`, type `(II)`**
(`CFT/common/two_edge_bootstrap.tex`, `teb:quant_c1_hb`):
for every envelope constant `0 < C₀`:
1. there exist `(ε₀, C_node, C_L1)` depending **only on `C₀`** such that for any `2 ≤ A`,
   `0 ≤ ς`, `0 ≤ d`, `0 ≤ η_tr`, threshold `airyZero 1 - d ≤ uT`, and `F : ℂ → ℂ` satisfying the
   explicit `(Q1)` type-(II) slit envelope and `(Q2_N)` transport/mass conditions on `[-A², A²]`
   (`∫_{-A²}^{A²} ‖F‖ ≤ 1 + η_tr`, `-R' < uT`), if `0 < E := quantAiryEps A ς d η_tr ≤ ε₀`, then
   * `‖F(a₁)‖ ≤ C_node * E`,
   * `∫_ℝ ‖1_{[-A², A²]} F - airyProfile‖ ≤ C_L1 * E^{1/6}`,
   * `|∫_{-A²}^{A²} Re F| ≤ C_L1 * E^{1/6}`;
2. for every compact radius `1 ≤ R₁`, there exist `(ε₁, C_R1)` depending **only on `(C₀, R₁)`**
   such that under the same hypotheses with `0 < E ≤ ε₁`, for all `z ∈ closedBall 0 R₁`:
   * `‖F z - airyProfile z‖ ≤ C_R1 * E^{1/6}`,
   * `‖deriv F z - deriv airyProfile z‖ ≤ C_R1 * E^{1/6}`,
   * `∀ k : ℕ, ‖iteratedDeriv k (F - airyProfile) z‖ ≤ k! * C_R1 * E^{1/6}`. -/
theorem teb_quant_c1_airy_rate {C₀ : ℝ} (hC0 : 0 < C₀) :
    ∃ (ε₀ C_node C_L1 : ℝ), 0 < ε₀ ∧ 0 < C_node ∧ 0 < C_L1 ∧
      (∀ {A ς d η_tr uT : ℝ} {F : ℂ → ℂ},
        2 ≤ A → 0 ≤ ς → 0 ≤ d → 0 ≤ η_tr →
        AnalyticOnNhd ℂ F (closedBall (0 : ℂ) (A ^ 2)) →
        (∀ x ∈ Icc (-(A ^ 2)) (A ^ 2), (F (x : ℂ)).im = 0) →
        (∀ u ∈ closedBall (0 : ℂ) (A ^ 2), ¬ (u.im = 0 ∧ u.re ≤ 0) →
          ‖F u‖ ≤ C₀ * airyEnv u * Real.exp (ς * (u ^ (1 / 2 : ℂ)).re) *
            ‖u‖ ^ (-(1 / 2 : ℝ)) * ((u ^ (1 / 2 : ℂ)).re)⁻¹) →
        (∀ x ∈ Icc (-(A ^ 2)) (A ^ 2), x ≤ uT → 0 ≤ (F (x : ℂ)).re) →
        (∫ x in (-(A ^ 2))..(A ^ 2), ‖F (x : ℂ)‖ ≤ 1 + η_tr) →
        ((1 / 2 : ℝ) - η_tr ≤ ∫ x in (-(A ^ 2))..(A ^ 2), max 0 (-(F (x : ℂ)).re)) →
        (∀ R' ∈ Icc (0 : ℝ) (A ^ 2), -R' < uT →
          ∫ x in (-R')..(A ^ 2), (F (x : ℂ)).re ≤ η_tr) →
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
        ∃ (ε₁ C_R1 : ℝ), 0 < ε₁ ∧ 0 < C_R1 ∧
          ∀ {A ς d η_tr uT : ℝ} {F : ℂ → ℂ},
            2 ≤ A → 0 ≤ ς → 0 ≤ d → 0 ≤ η_tr →
            AnalyticOnNhd ℂ F (closedBall (0 : ℂ) (A ^ 2)) →
            (∀ x ∈ Icc (-(A ^ 2)) (A ^ 2), (F (x : ℂ)).im = 0) →
            (∀ u ∈ closedBall (0 : ℂ) (A ^ 2), ¬ (u.im = 0 ∧ u.re ≤ 0) →
              ‖F u‖ ≤ C₀ * airyEnv u * Real.exp (ς * (u ^ (1 / 2 : ℂ)).re) *
                ‖u‖ ^ (-(1 / 2 : ℝ)) * ((u ^ (1 / 2 : ℂ)).re)⁻¹) →
            (∀ x ∈ Icc (-(A ^ 2)) (A ^ 2), x ≤ uT → 0 ≤ (F (x : ℂ)).re) →
            (∫ x in (-(A ^ 2))..(A ^ 2), ‖F (x : ℂ)‖ ≤ 1 + η_tr) →
            ((1 / 2 : ℝ) - η_tr ≤ ∫ x in (-(A ^ 2))..(A ^ 2), max 0 (-(F (x : ℂ)).re)) →
            (∀ R' ∈ Icc (0 : ℝ) (A ^ 2), -R' < uT →
              ∫ x in (-R')..(A ^ 2), (F (x : ℂ)).re ≤ η_tr) →
            airyZero 1 - d ≤ uT →
            0 < quantAiryEps A ς d η_tr →
            quantAiryEps A ς d η_tr ≤ ε₁ →
            ∀ z ∈ closedBall (0 : ℂ) R₁,
              ‖F z - airyProfile z‖ ≤ C_R1 * (quantAiryEps A ς d η_tr) ^ (1 / 6 : ℝ) ∧
              ‖deriv F z - deriv airyProfile z‖ ≤
                C_R1 * (quantAiryEps A ς d η_tr) ^ (1 / 6 : ℝ) ∧
              ∀ k : ℕ, ‖iteratedDeriv k (fun w => F w - airyProfile w) z‖ ≤
                (k.factorial : ℝ) * C_R1 * (quantAiryEps A ς d η_tr) ^ (1 / 6 : ℝ)) := by
  obtain ⟨ε₀_dh, C_node_dh, C_L1_dh, hε₀_dh, hCn_dh, hCL_dh, h_l1_dh, h_sup_dh⟩ :=
    airy_densityHyp_rates hC0
  set ε₀ : ℝ := min (1 / 4) (ε₀_dh / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (half_pos hε₀_dh)
  set C_node : ℝ := 3 * C_node_dh
  set C_L1 : ℝ := 3 * C_L1_dh + 1
  refine ⟨ε₀, C_node, C_L1, hε₀_pos, by dsimp [C_node]; positivity, by dsimp [C_L1]; positivity,
    ?_, ?_⟩
  · -- Clause 1: nodal bound, global zero-extended `L¹(ℝ)` rate, and truncated real integral rate
    intro A ς d η_tr uT F hA2 hς0 hd0 hη0 hF_an hF_real hF_env hF_nonneg hF_l1 hF_neg hF_top
      huT hE_pos hE_le
    set E : ℝ := quantAiryEps A ς d η_tr
    set E₁ : ℝ := quantAiryEps A ς d (2 * η_tr)
    obtain ⟨hE_le_E1, hE1_le_2E, hd_le_E, hη_le_E⟩ := quantAiryEps_two_eta_bounds hς0 hd0 hη0
    change E ≤ E₁ at hE_le_E1
    change E₁ ≤ 2 * E at hE1_le_2E
    change d ≤ E at hd_le_E
    change η_tr ≤ E at hη_le_E
    have hE_q : E ≤ 1 / 4 := hE_le.trans (min_le_left _ _)
    have hE1_pos : 0 < E₁ := lt_of_lt_of_le hE_pos hE_le_E1
    have hE1_le : E₁ ≤ ε₀_dh := by
      have := hE_le.trans (min_le_right _ _)
      linarith only [hE1_le_2E, this]
    have huT_lo : -(A ^ 2) < uT := neg_A_sq_lt_uT hA2 (hd_le_E.trans (by linarith only [hE_q])) huT
    let F₁ : ℂ → ℂ := fun z => (((1 + η_tr)⁻¹ : ℝ) : ℂ) * F z
    have hDH : DensityHyp C₀ (A ^ 2) ς (2 * η_tr) F₁ uT :=
      densityHyp_of_teb_q2 hη0 huT_lo hF_an hF_real hF_env hF_nonneg hF_l1 hF_neg hF_top
    obtain ⟨hF1_a1, hF1_L1, hF1_re⟩ :=
      h_l1_dh hA2 hς0 hd0 (by positivity : 0 ≤ 2 * η_tr) hDH huT hE1_pos hE1_le
    change ‖F₁ (airyZero 1 : ℂ)‖ ≤ C_node_dh * E₁ at hF1_a1
    change _ ≤ C_L1_dh * E₁ ^ (1 / 6 : ℝ) at hF1_L1
    change |∫ x in (-(A ^ 2))..(A ^ 2), (F₁ (x : ℂ)).re| ≤ C_L1_dh * E₁ ^ (1 / 6 : ℝ) at hF1_re
    have h1η_pos : 0 < 1 + η_tr := by linarith only [hη0]
    have hF_eq_F1 : ∀ z : ℂ, F z = ((1 + η_tr : ℝ) : ℂ) * F₁ z := fun z => by
      dsimp [F₁]
      rw [← mul_assoc]
      have hmul : ((1 + η_tr : ℝ) : ℂ) * (((1 + η_tr)⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ h1η_pos.ne'
      rw [hmul, one_mul]
    have hE1_sixth : E₁ ^ (1 / 6 : ℝ) ≤ 2 * E ^ (1 / 6 : ℝ) :=
      (Real.rpow_le_rpow hE1_pos.le hE1_le_2E (by norm_num)).trans (two_mul_rpow_sixth_le hE_pos.le)
    have hη_sixth : η_tr ≤ E ^ (1 / 6 : ℝ) := by
      refine hη_le_E.trans ?_
      nth_rewrite 1 [← Real.rpow_one E]
      exact Real.rpow_le_rpow_of_exponent_ge hE_pos (hE_q.trans (by norm_num)) (by norm_num)
    have h1η_le : 1 + η_tr ≤ 5 / 4 := by linarith only [hη_le_E, hE_q]
    -- (a) `‖F(a₁)‖ ≤ C_node * E`
    have ha1_bd : ‖F (airyZero 1 : ℂ)‖ ≤ C_node * E := by
      rw [hF_eq_F1 (airyZero 1 : ℂ), norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos h1η_pos]
      have hm := mul_le_mul h1η_le (hF1_a1.trans (mul_le_mul_of_nonneg_left hE1_le_2E hCn_dh.le))
        (norm_nonneg _) (by norm_num)
      have hnn : 0 ≤ C_node_dh * E := by positivity
      dsimp only [C_node]
      linarith only [hm, hnn]
    -- (b) Global zero-extended `L¹(ℝ)` rate
    let F_ext : ℝ → ℂ := (Icc (-(A ^ 2)) (A ^ 2)).indicator (fun t : ℝ => F (t : ℂ))
    let F₁_ext : ℝ → ℂ := (Icc (-(A ^ 2)) (A ^ 2)).indicator (fun t : ℝ => F₁ (t : ℂ))
    have hint_F1ext : Integrable F₁_ext :=
      (hDH.cont_real.integrableOn_Icc).integrable_indicator measurableSet_Icc
    have hint_Fext : Integrable F_ext := by
      have hcont_F : ContinuousOn (fun x : ℝ => F (x : ℂ)) (Icc (-(A ^ 2)) (A ^ 2)) :=
        hF_an.continuousOn.comp continuous_ofReal.continuousOn fun x hx => by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hx
      exact (hcont_F.integrableOn_Icc).integrable_indicator measurableSet_Icc
    have hint_G : Integrable (fun x : ℝ => airyProfile (x : ℂ)) :=
      normProfile_integrable airyExtremalProfile
    have hpt_L1 : ∀ x : ℝ,
        ‖F_ext x - airyProfile (x : ℂ)‖ ≤
          ‖F₁_ext x - airyProfile (x : ℂ)‖ + η_tr * ‖F₁_ext x‖ := fun x => by
      have hrel : F_ext x = F₁_ext x + (η_tr : ℂ) * F₁_ext x := by
        dsimp only [F_ext, F₁_ext]
        by_cases hx : x ∈ Icc (-(A ^ 2)) (A ^ 2)
        · simp only [indicator_of_mem hx, hF_eq_F1 (x : ℂ)]
          push_cast; ring
        · simp only [indicator_of_notMem hx, mul_zero, add_zero]
      rw [hrel, show F₁_ext x + (η_tr : ℂ) * F₁_ext x - airyProfile (x : ℂ) =
        (F₁_ext x - airyProfile (x : ℂ)) + (η_tr : ℂ) * F₁_ext x by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]
    have hint_diff1 : Integrable (fun x : ℝ => ‖F₁_ext x - airyProfile (x : ℂ)‖) :=
      (hint_F1ext.sub hint_G).norm
    have hint_sc1 : Integrable (fun x : ℝ => η_tr * ‖F₁_ext x‖) := hint_F1ext.norm.const_mul η_tr
    have hmono_L1 := integral_mono (hint_Fext.sub hint_G).norm (hint_diff1.add hint_sc1) hpt_L1
    change (∫ x : ℝ, ‖F_ext x - airyProfile (x : ℂ)‖) ≤
      ∫ x : ℝ, (‖F₁_ext x - airyProfile (x : ℂ)‖ + η_tr * ‖F₁_ext x‖) at hmono_L1
    rw [integral_add hint_diff1 hint_sc1, integral_const_mul] at hmono_L1
    have hF1ext_mass : ∫ x : ℝ, ‖F₁_ext x‖ ≤ 1 := by
      dsimp only [F₁_ext]
      simp_rw [norm_indicator_eq_indicator_norm]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by have := sq_nonneg A; linarith only [this])]
      exact hDH.l1
    have hL1_bd : ∫ x : ℝ, ‖F_ext x - airyProfile (x : ℂ)‖ ≤ C_L1 * E ^ (1 / 6 : ℝ) := by
      have hm1 := hF1_L1.trans (mul_le_mul_of_nonneg_left hE1_sixth hCL_dh.le)
      have hm2 : η_tr * ∫ x : ℝ, ‖F₁_ext x‖ ≤ E ^ (1 / 6 : ℝ) :=
        (mul_le_of_le_one_right hη0 hF1ext_mass).trans hη_sixth
      have hnn : 0 ≤ C_L1_dh * E ^ (1 / 6 : ℝ) := by positivity
      dsimp only [C_L1]
      linarith only [hmono_L1, hm1, hm2, hnn]
    -- (c) Truncated real integral rate
    have hre_bd : |∫ x in (-(A ^ 2))..(A ^ 2), (F (x : ℂ)).re| ≤ C_L1 * E ^ (1 / 6 : ℝ) := by
      have hcongr : ∀ x : ℝ, (F (x : ℂ)).re = (1 + η_tr) * (F₁ (x : ℂ)).re := fun x => by
        rw [hF_eq_F1 (x : ℂ), Complex.re_ofReal_mul]
      simp_rw [hcongr]
      rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_pos h1η_pos]
      have hm := mul_le_mul h1η_le
        (hF1_re.trans (mul_le_mul_of_nonneg_left hE1_sixth hCL_dh.le))
        (abs_nonneg _) (by norm_num)
      have hnn1 : 0 ≤ C_L1_dh * E ^ (1 / 6 : ℝ) := by positivity
      have hnn2 : 0 ≤ E ^ (1 / 6 : ℝ) := Real.rpow_nonneg hE_pos.le _
      dsimp only [C_L1]
      linarith only [hm, hnn1, hnn2]
    exact ⟨ha1_bd, hL1_bd, hre_bd⟩
  · -- Clause 2: compact `C¹` and `C^k` rates on `closedBall 0 R₁` via Cauchy on `closedBall z 1`
    intro R₁ hR₁
    obtain ⟨ε₁_dh, C_sup1, hε₁_dh, hCs1_pos, h_c1⟩ :=
      h_sup_dh (R₁ := R₁ + 1) (by linarith only [hR₁])
    obtain ⟨H_raw, hH_raw⟩ :=
      (isCompact_closedBall (0 : ℂ) (R₁ + 1)).exists_bound_of_continuousOn
        (normProfile_differentiable airyExtremalProfile).continuous.continuousOn
    set H₁ : ℝ := max H_raw 1
    have hH₁_pos : 0 < H₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hH₁_bd : ∀ w ∈ closedBall (0 : ℂ) (R₁ + 1), ‖airyProfile w‖ ≤ H₁ := fun w hw =>
      (hH_raw w hw).trans (le_max_left _ _)
    set ε₁ : ℝ := min (1 / 4) (min (ε₁_dh / 2) ((R₁ + 2) ^ (-(3 / 2 : ℝ))))
    have hε₁_pos : 0 < ε₁ :=
      lt_min (by norm_num) (lt_min (half_pos hε₁_dh) (Real.rpow_pos_of_pos (by positivity) _))
    set C_R1 : ℝ := 3 * C_sup1 + H₁
    have hC_R1_pos : 0 < C_R1 := by dsimp [C_R1]; positivity
    refine ⟨ε₁, C_R1, hε₁_pos, hC_R1_pos, ?_⟩
    intro A ς d η_tr uT F hA2 hς0 hd0 hη0 hF_an hF_real hF_env hF_nonneg hF_l1 hF_neg hF_top
      huT hE_pos hE_le z hz
    set E : ℝ := quantAiryEps A ς d η_tr
    set E₁ : ℝ := quantAiryEps A ς d (2 * η_tr)
    obtain ⟨hE_le_E1, hE1_le_2E, hd_le_E, hη_le_E⟩ := quantAiryEps_two_eta_bounds hς0 hd0 hη0
    change E ≤ E₁ at hE_le_E1
    change E₁ ≤ 2 * E at hE1_le_2E
    change d ≤ E at hd_le_E
    change η_tr ≤ E at hη_le_E
    have hE_q : E ≤ 1 / 4 := hE_le.trans (min_le_left _ _)
    have hE1_pos : 0 < E₁ := lt_of_lt_of_le hE_pos hE_le_E1
    have hE1_le : E₁ ≤ ε₁_dh := by
      have := hE_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith only [hE1_le_2E, this]
    have hE_R1 : E ≤ (R₁ + 2) ^ (-(3 / 2 : ℝ)) :=
      hE_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hE1_le1 : E₁ ≤ 1 := by linarith only [hE1_le_2E, hE_q]
    have huT_lo : -(A ^ 2) < uT := neg_A_sq_lt_uT hA2 (hd_le_E.trans (by linarith only [hE_q])) huT
    let F₁ : ℂ → ℂ := fun w => (((1 + η_tr)⁻¹ : ℝ) : ℂ) * F w
    have hDH : DensityHyp C₀ (A ^ 2) ς (2 * η_tr) F₁ uT :=
      densityHyp_of_teb_q2 hη0 huT_lo hF_an hF_real hF_env hF_nonneg hF_l1 hF_neg hF_top
    have h1η_pos : 0 < 1 + η_tr := by linarith only [hη0]
    have hF_eq_F1 : ∀ w : ℂ, F w = ((1 + η_tr : ℝ) : ℂ) * F₁ w := fun w => by
      dsimp [F₁]
      rw [← mul_assoc]
      have hmul : ((1 + η_tr : ℝ) : ℂ) * (((1 + η_tr)⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ h1η_pos.ne'
      rw [hmul, one_mul]
    have hE1_sixth : E₁ ^ (1 / 6 : ℝ) ≤ 2 * E ^ (1 / 6 : ℝ) :=
      (Real.rpow_le_rpow hE1_pos.le hE1_le_2E (by norm_num)).trans (two_mul_rpow_sixth_le hE_pos.le)
    have hE1_sixth_le1 : E₁ ^ (1 / 6 : ℝ) ≤ 1 := Real.rpow_le_one hE1_pos.le hE1_le1 (by norm_num)
    have hη_sixth : η_tr ≤ E ^ (1 / 6 : ℝ) := by
      refine hη_le_E.trans ?_
      nth_rewrite 1 [← Real.rpow_one E]
      exact Real.rpow_le_rpow_of_exponent_ge hE_pos (hE_q.trans (by norm_num)) (by norm_num)
    -- Sup bound on `closedBall 0 (R₁ + 1)`
    let g : ℂ → ℂ := fun w => F w - airyProfile w
    have hg_sup : ∀ w ∈ closedBall (0 : ℂ) (R₁ + 1), ‖g w‖ ≤ C_R1 * E ^ (1 / 6 : ℝ) := by
      intro w hw
      have hF1_w := (h_c1 hA2 hς0 hd0 (by positivity : 0 ≤ 2 * η_tr) hDH huT hE1_pos hE1_le w hw).1
      change ‖F₁ w - airyProfile w‖ ≤ C_sup1 * E₁ ^ (1 / 6 : ℝ) at hF1_w
      have hF1_norm : ‖F₁ w‖ ≤ H₁ + C_sup1 := by
        have htri : ‖F₁ w‖ ≤ ‖airyProfile w‖ + ‖F₁ w - airyProfile w‖ := by
          simpa only [add_sub_cancel] using norm_add_le (airyProfile w) (F₁ w - airyProfile w)
        have hc : C_sup1 * E₁ ^ (1 / 6 : ℝ) ≤ C_sup1 :=
          mul_le_of_le_one_right hCs1_pos.le hE1_sixth_le1
        linarith only [htri, hH₁_bd w hw, hF1_w, hc]
      have hid : g w = (F₁ w - airyProfile w) + (η_tr : ℂ) * F₁ w := by
        dsimp only [g]; rw [hF_eq_F1 w]; push_cast; ring
      rw [hid]
      have ht := norm_add_le (F₁ w - airyProfile w) ((η_tr : ℂ) * F₁ w)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0] at ht
      have hm1 := hF1_w.trans (mul_le_mul_of_nonneg_left hE1_sixth hCs1_pos.le)
      have hm2 := mul_le_mul hη_sixth hF1_norm (norm_nonneg _) (Real.rpow_nonneg hE_pos.le _)
      dsimp only [C_R1]
      linarith only [ht, hm1, hm2]
    -- Show `R₁ + 1 ≤ A²` from `40 π log A / A ≤ E ≤ (R₁ + 2)^{-3/2}`
    have hR₁_A2 : R₁ + 1 ≤ A ^ 2 := by
      have hA_pos : 0 < A := by linarith only [hA2]
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
        rw [lt_iff_not_ge]; intro hle
        have h1 := Real.exp_le_exp.mpr hle; rw [Real.exp_log two_pos] at h1
        have h2 : Real.exp (1 / 2 : ℝ) ^ 2 < 3 := by
          rw [← Real.exp_nat_mul]; simpa using Real.exp_one_lt_d9.trans (by norm_num)
        nlinarith only [h1, h2, Real.exp_pos (1 / 2 : ℝ)]
      have hlogA := lt_of_lt_of_le hlog2 (Real.log_le_log two_pos hA2)
      have hpi : (3 : ℝ) < π := Real.pi_gt_three
      have hE_lo : (60 : ℝ) / A ≤ E := by
        have h1 : 40 * π * Real.log A / A ≤ quantAiryDelta A ς := le_max_right _ _
        have h2 : (60 : ℝ) / A ≤ 40 * π * Real.log A / A :=
          div_le_div_of_nonneg_right (by nlinarith only [hpi, hlogA]) hA_pos.le
        unfold E quantAiryEps
        linarith only [h1, h2, hd0, hη0]
      have hA_ge_Einv : E ^ (-(2 / 3 : ℝ)) ≤ A ^ 2 := by
        have hE_inv : E⁻¹ ≤ A := by
          have h1 : (1 : ℝ) / A ≤ E := (div_le_div_of_nonneg_right (by norm_num) hA_pos.le).trans hE_lo
          rw [one_div] at h1
          exact (inv_le_comm₀ hE_pos hA_pos).mpr h1
        have hpow : E ^ (-(2 / 3 : ℝ)) ≤ E ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hE_pos (hE_q.trans (by norm_num)) (by norm_num)
        have heq2 : E ^ (-2 : ℝ) = (E⁻¹) ^ 2 := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hE_pos.le,
            Real.rpow_natCast, inv_pow]
        rw [heq2] at hpow
        exact hpow.trans (pow_le_pow_left₀ (inv_nonneg.mpr hE_pos.le) hE_inv 2)
      have hR_le_Einv : R₁ + 2 ≤ E ^ (-(2 / 3 : ℝ)) := by
        calc R₁ + 2
            = ((R₁ + 2) ^ (-(3 / 2 : ℝ))) ^ (-(2 / 3 : ℝ)) := by
              rw [← Real.rpow_mul (by positivity),
                show -(3 / 2 : ℝ) * -(2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
          _ ≤ E ^ (-(2 / 3 : ℝ)) := Real.rpow_le_rpow_of_nonpos hE_pos hE_R1 (by norm_num)
      linarith only [hR_le_Einv, hA_ge_Einv]
    -- Cauchy derivative estimates on `closedBall z 1 ⊆ closedBall 0 (R₁ + 1)`
    have hF_an_R1 : AnalyticOnNhd ℂ F (closedBall (0 : ℂ) (R₁ + 1)) :=
      hF_an.mono (closedBall_subset_closedBall hR₁_A2)
    have hg_an : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) (R₁ + 1)) :=
      hF_an_R1.sub (airyProfile_analyticOnNhd_univ.mono (subset_univ _))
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
    have hS_z : ∀ w ∈ sphere z 1, ‖g w‖ ≤ C_R1 * E ^ (1 / 6 : ℝ) := fun w hw =>
      hg_sup w (hsub_z (sphere_subset_closedBall hw))
    have hd1 : ‖deriv F z - deriv airyProfile z‖ ≤ C_R1 * E ^ (1 / 6 : ℝ) := by
      have hderiv_g : HasDerivAt g (deriv F z - deriv airyProfile z) z :=
        (hF_an_R1 z hz_R11).differentiableAt.hasDerivAt.sub
          (normProfile_differentiable airyExtremalProfile z).hasDerivAt
      rw [← hderiv_g.deriv]
      have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hdiff_z hS_z
      rwa [div_one] at hc
    refine ⟨hg_sup z hz_R11, hd1, fun k => ?_⟩
    have hck := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k one_pos hdiff_z hS_z
    simpa only [one_pow, div_one, mul_assoc] using hck

/-- **Proposition `TE.0'`(2)–(3) at `(P, Q) = (1, 0)`, `N = Ai`, `m₀ = 1`, `r_∞ = 0`, type `(II)`**
(`CFT/common/two_edge_bootstrap.tex`, `teb:quant_c1_hb`):
for every envelope constant `0 < C₀`, there exist `(ε₂, C_viol)` depending **only on `C₀`** such
that for any `2 ≤ A`, `0 ≤ ς`, `0 ≤ d`, `0 ≤ η_tr`, threshold `airyZero 1 - d ≤ uT`, and `F : ℂ → ℂ`
satisfying the explicit `(Q1)` type-(II) slit envelope and `(Q2_N)` transport/mass conditions on
`[-A², A²]`, if `0 < E := quantAiryEps A ς d η_tr ≤ ε₂`, then:
1. (`TE.0'`(3), slopes for every admissible threshold, violator or not):
   * `∀ x ∈ [a₁ - 1, a₁ + 1], ‖deriv F x‖ ≤ 1 + airySlopeSup`,
   * `∀ x ∈ [a₁ - airyEta0, a₁ + airyEta0], Re (deriv F x) ≤ -2 * airyKappaStar`;
2. (`TE.0'`(2), violator displacement and `θ`-slope lower bound): if `a₁ < uT`, then
   * `uT - a₁ ≤ C_viol * E` and `C_viol * E ≤ airyEta0`,
   * `∀ θ ∈ [0, 1], 2 * airyKappaStar * (1 - θ) * (uT - a₁) ≤ Re (F (a₁ + θ * (uT - a₁)))`. -/
theorem teb_quant_c1_airy_violator_and_slopes {C₀ : ℝ} (hC0 : 0 < C₀) :
    ∃ (ε₂ C_viol : ℝ), 0 < ε₂ ∧ 0 < C_viol ∧
      ∀ {A ς d η_tr uT : ℝ} {F : ℂ → ℂ},
        2 ≤ A → 0 ≤ ς → 0 ≤ d → 0 ≤ η_tr →
        AnalyticOnNhd ℂ F (closedBall (0 : ℂ) (A ^ 2)) →
        (∀ x ∈ Icc (-(A ^ 2)) (A ^ 2), (F (x : ℂ)).im = 0) →
        (∀ u ∈ closedBall (0 : ℂ) (A ^ 2), ¬ (u.im = 0 ∧ u.re ≤ 0) →
          ‖F u‖ ≤ C₀ * airyEnv u * Real.exp (ς * (u ^ (1 / 2 : ℂ)).re) *
            ‖u‖ ^ (-(1 / 2 : ℝ)) * ((u ^ (1 / 2 : ℂ)).re)⁻¹) →
        (∀ x ∈ Icc (-(A ^ 2)) (A ^ 2), x ≤ uT → 0 ≤ (F (x : ℂ)).re) →
        (∫ x in (-(A ^ 2))..(A ^ 2), ‖F (x : ℂ)‖ ≤ 1 + η_tr) →
        ((1 / 2 : ℝ) - η_tr ≤ ∫ x in (-(A ^ 2))..(A ^ 2), max 0 (-(F (x : ℂ)).re)) →
        (∀ R' ∈ Icc (0 : ℝ) (A ^ 2), -R' < uT →
          ∫ x in (-R')..(A ^ 2), (F (x : ℂ)).re ≤ η_tr) →
        airyZero 1 - d ≤ uT →
        0 < quantAiryEps A ς d η_tr →
        quantAiryEps A ς d η_tr ≤ ε₂ →
        (∀ x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1),
          ‖deriv F (x : ℂ)‖ ≤ 1 + airySlopeSup) ∧
        (∀ x ∈ Icc (airyZero 1 - airyEta0) (airyZero 1 + airyEta0),
          (deriv F (x : ℂ)).re ≤ -2 * airyKappaStar) ∧
        (airyZero 1 < uT →
          uT - airyZero 1 ≤ C_viol * quantAiryEps A ς d η_tr ∧
          C_viol * quantAiryEps A ς d η_tr ≤ airyEta0 ∧
          ∀ θ ∈ Icc (0 : ℝ) 1,
            2 * airyKappaStar * (1 - θ) * (uT - airyZero 1) ≤
              (F ((airyZero 1 + θ * (uT - airyZero 1) : ℝ) : ℂ)).re) := by
  obtain ⟨ε₀, C_node, _, hε₀_pos, hC_node_pos, _, h_l1, h_sup⟩ := teb_quant_c1_airy_rate hC0
  set R_fix : ℝ := |airyZero 1| + 1
  have hR_fix_ge1 : 1 ≤ R_fix := by dsimp [R_fix]; have := abs_nonneg (airyZero 1); linarith only [this]
  obtain ⟨ε₁, C_fix, hε₁_pos, hC_fix_pos, h_c1⟩ := h_sup hR_fix_ge1
  have hκ_pos : 0 < airyKappaStar := airyKappaStar_pos
  have hη₀_pos : 0 < airyEta0 := airyEta0_pos
  set C_viol : ℝ := C_node / airyKappaStar
  have hC_viol_pos : 0 < C_viol := div_pos hC_node_pos hκ_pos
  set τ_min : ℝ := min 1 airyKappaStar
  have hτ_pos : 0 < τ_min := lt_min zero_lt_one hκ_pos
  set ε₂ : ℝ :=
    min ε₀ (min ε₁ (min (airyEta0 / C_viol) ((τ_min / C_fix) ^ (6 : ℝ))))
  have hε₂_pos : 0 < ε₂ :=
    lt_min hε₀_pos (lt_min hε₁_pos (lt_min (div_pos hη₀_pos hC_viol_pos)
      (Real.rpow_pos_of_pos (div_pos hτ_pos hC_fix_pos) _)))
  refine ⟨ε₂, C_viol, hε₂_pos, hC_viol_pos, ?_⟩
  intro A ς d η_tr uT F hA2 hς0 hd0 hη0 hF_an hF_real hF_env hF_nonneg hF_l1 hF_neg hF_top
    huT hE_pos hE_le
  set E : ℝ := quantAiryEps A ς d η_tr
  have hE_ε₀ : E ≤ ε₀ := hE_le.trans (min_le_left _ _)
  have hE_ε₁ : E ≤ ε₁ := hE_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hE_viol : E ≤ airyEta0 / C_viol :=
    hE_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hE_τ : E ≤ (τ_min / C_fix) ^ (6 : ℝ) :=
    hE_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hFa1 : ‖F (airyZero 1 : ℂ)‖ ≤ C_node * E :=
    (h_l1 hA2 hς0 hd0 hη0 hF_an hF_real hF_env hF_nonneg hF_l1 hF_neg hF_top huT hE_pos hE_ε₀).1
  have hCfix_E : C_fix * E ^ (1 / 6 : ℝ) ≤ τ_min := by
    have h1 : E ^ (1 / 6 : ℝ) ≤ τ_min / C_fix := by
      calc E ^ (1 / 6 : ℝ) ≤ ((τ_min / C_fix) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hE_pos.le hE_τ (by norm_num)
        _ = τ_min / C_fix := by rw [← Real.rpow_mul (by positivity)]; norm_num
    exact (mul_le_mul_of_nonneg_left h1 hC_fix_pos.le).trans_eq (mul_div_cancel₀ _ hC_fix_pos.ne')
  have hmem_Rfix : ∀ x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1),
      (x : ℂ) ∈ closedBall (0 : ℂ) R_fix := fun x hx => by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |x - airyZero 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    have h2 : |x| ≤ |x - airyZero 1| + |airyZero 1| := by
      simpa only [sub_add_cancel] using abs_add_le (x - airyZero 1) (airyZero 1)
    dsimp [R_fix]
    linarith only [h1, h2]
  have hderiv_err : ∀ x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1),
      ‖deriv F (x : ℂ) - deriv airyProfile (x : ℂ)‖ ≤ τ_min := fun x hx =>
    ((h_c1 hA2 hς0 hd0 hη0 hF_an hF_real hF_env hF_nonneg hF_l1 hF_neg hF_top
      huT hE_pos hE_ε₁ (x : ℂ) (hmem_Rfix x hx)).2.1).trans hCfix_E
  -- Clause (3a): `‖deriv F x‖ ≤ 1 + airySlopeSup` on `[a₁ - 1, a₁ + 1]`
  have hslope_sup : ∀ x ∈ Icc (airyZero 1 - 1) (airyZero 1 + 1),
      ‖deriv F (x : ℂ)‖ ≤ 1 + airySlopeSup := fun x hx => by
    have htri : ‖deriv F (x : ℂ)‖ ≤
        ‖deriv airyProfile (x : ℂ)‖ + ‖deriv F (x : ℂ) - deriv airyProfile (x : ℂ)‖ := by
      simpa only [add_sub_cancel] using
        norm_add_le (deriv airyProfile (x : ℂ)) (deriv F (x : ℂ) - deriv airyProfile (x : ℂ))
    have herr : ‖deriv F (x : ℂ) - deriv airyProfile (x : ℂ)‖ ≤ 1 :=
      (hderiv_err x hx).trans (min_le_left _ _)
    have hG := norm_deriv_airyProfile_le_airySlopeSup hx
    linarith only [htri, herr, hG]
  -- Clause (3b): `Re (deriv F x) ≤ -2 * airyKappaStar` on `[a₁ - airyEta0, a₁ + airyEta0]`
  have hsub_eta1 : Icc (airyZero 1 - airyEta0) (airyZero 1 + airyEta0) ⊆
      Icc (airyZero 1 - 1) (airyZero 1 + 1) := by
    have hh := airyEta0_le_half
    exact Icc_subset_Icc (by linarith only [hh]) (by linarith only [hh])
  have hslope_neg : ∀ x ∈ Icc (airyZero 1 - airyEta0) (airyZero 1 + airyEta0),
      (deriv F (x : ℂ)).re ≤ -2 * airyKappaStar := fun x hx => by
    have hG := airyEta0_spec.2.2 x hx
    have herr : ‖deriv F (x : ℂ) - deriv airyProfile (x : ℂ)‖ ≤ airyKappaStar :=
      (hderiv_err x (hsub_eta1 hx)).trans (min_le_right _ _)
    have hre : (deriv F (x : ℂ)).re - (deriv airyProfile (x : ℂ)).re ≤
        ‖deriv F (x : ℂ) - deriv airyProfile (x : ℂ)‖ := by
      rw [← Complex.sub_re]
      exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    linarith only [hG, herr, hre]
  -- Helper integrating `Re (deriv F) ≤ -2 κ_*` on any `[a, b] ⊆ [a₁ - airyEta0, a₁ + airyEta0]`
  have h_ftc : ∀ {a b : ℝ}, a ≤ b →
      Icc a b ⊆ Icc (airyZero 1 - airyEta0) (airyZero 1 + airyEta0) →
      (F (b : ℂ)).re - (F (a : ℂ)).re ≤ -2 * airyKappaStar * (b - a) := by
    intro a b hab hsub
    have h_in_open : ∀ x ∈ Icc a b, (x : ℂ) ∈ ball (0 : ℂ) (A ^ 2) := fun x hx => by
      have hx1 := hsub_eta1 (hsub hx)
      have h1 : |x - airyZero 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [hx1.1], by linarith only [hx1.2]⟩
      have h2 : |x| ≤ |x - airyZero 1| + |airyZero 1| := by
        simpa only [sub_add_cancel] using abs_add_le (x - airyZero 1) (airyZero 1)
      have ha1_3 := abs_airyZero_one_lt_three
      have hA4 : 4 ≤ A ^ 2 := by nlinarith only [hA2]
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      linarith only [h1, h2, ha1_3, hA4]
    have hderiv_re : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => (F (t : ℂ)).re) ((deriv F (x : ℂ)).re) x := fun x hx => by
      rw [Set.uIcc_of_le hab] at hx
      have hd_c := ((hF_an (x : ℂ) (ball_subset_closedBall (h_in_open x hx))).differentiableAt.hasDerivAt).comp_ofReal
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_c
    have hcont_d : ContinuousOn (fun x : ℝ => (deriv F (x : ℂ)).re) (Icc a b) := by
      have han_d : AnalyticOnNhd ℂ (deriv F) (ball (0 : ℂ) (A ^ 2)) :=
        (hF_an.mono ball_subset_closedBall).deriv
      exact Complex.continuous_re.comp_continuousOn
        (han_d.continuousOn.comp continuous_ofReal.continuousOn h_in_open)
    have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_re
      (hcont_d.intervalIntegrable_of_Icc (μ := volume) hab)
    have hmono := intervalIntegral.integral_mono_on hab
      (hcont_d.intervalIntegrable_of_Icc (μ := volume) hab)
      (intervalIntegrable_const (μ := volume))
      fun x hx => hslope_neg x (hsub hx)
    rw [hev, intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith only [hmono]
  refine ⟨hslope_sup, hslope_neg, fun huT_gt => ?_⟩
  -- Clause (2): violator displacement `uT - a₁ ≤ C_viol * E ≤ airyEta0` and `θ`-slope lower bound
  have hCE_le_eta : C_viol * E ≤ airyEta0 :=
    (mul_le_mul_of_nonneg_left hE_viol hC_viol_pos.le).trans_eq
      (mul_div_cancel₀ _ hC_viol_pos.ne')
  have hdisp : uT - airyZero 1 ≤ C_viol * E := by
    by_contra h_gt
    push Not at h_gt
    set x₁ : ℝ := airyZero 1 + C_viol * E
    have ha1_le_x1 : airyZero 1 ≤ x₁ := by
      dsimp [x₁]; have := mul_nonneg hC_viol_pos.le hE_pos.le; linarith only [this]
    have hx1_lt_uT : x₁ < uT := by dsimp [x₁]; linarith only [h_gt]
    have hsub1 : Icc (airyZero 1) x₁ ⊆ Icc (airyZero 1 - airyEta0) (airyZero 1 + airyEta0) :=
      fun x hx => ⟨by linarith only [hx.1, hη₀_pos], by dsimp [x₁] at hx; linarith only [hx.2, hCE_le_eta]⟩
    have hx1_in_A2 : x₁ ∈ Icc (-(A ^ 2)) (A ^ 2) := by
      have hx1_1 := hsub_eta1 (hsub1 ⟨ha1_le_x1, le_rfl⟩)
      have h1 : |x₁ - airyZero 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [hx1_1.1], by linarith only [hx1_1.2]⟩
      have h2 : |x₁| ≤ |x₁ - airyZero 1| + |airyZero 1| := by
        simpa only [sub_add_cancel] using abs_add_le (x₁ - airyZero 1) (airyZero 1)
      have ha1_3 := abs_airyZero_one_lt_three
      have hA4 : 4 ≤ A ^ 2 := by nlinarith only [hA2]
      exact abs_le.mp (by linarith only [h1, h2, ha1_3, hA4])
    have hx1_nn : 0 ≤ (F (x₁ : ℂ)).re := hF_nonneg x₁ hx1_in_A2 hx1_lt_uT.le
    have hftc1 := h_ftc ha1_le_x1 hsub1
    have hdiff1 : x₁ - airyZero 1 = C_viol * E := by dsimp [x₁]; ring
    rw [hdiff1] at hftc1
    have hprod : 2 * airyKappaStar * (C_viol * E) = 2 * C_node * E := by
      dsimp only [C_viol]
      field_simp [hκ_pos.ne']
    have ha1_re : (F (airyZero 1 : ℂ)).re ≤ C_node * E :=
      ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hFa1
    have hCnE_pos : 0 < C_node * E := mul_pos hC_node_pos hE_pos
    linarith only [hx1_nn, hftc1, hprod, ha1_re, hCnE_pos]
  refine ⟨hdisp, hCE_le_eta, fun θ hθ => ?_⟩
  set x_θ : ℝ := airyZero 1 + θ * (uT - airyZero 1)
  have huT_sub_pos : 0 < uT - airyZero 1 := by linarith only [huT_gt]
  have ha1_le_xθ : airyZero 1 ≤ x_θ := by
    dsimp [x_θ]; have := mul_nonneg hθ.1 huT_sub_pos.le; linarith only [this]
  have hxθ_le_uT : x_θ ≤ uT := by
    dsimp [x_θ]; nlinarith only [hθ.2, huT_sub_pos]
  have huT_le_eta : uT ≤ airyZero 1 + airyEta0 := by linarith only [hdisp, hCE_le_eta]
  have hsubθ : Icc x_θ uT ⊆ Icc (airyZero 1 - airyEta0) (airyZero 1 + airyEta0) :=
    fun x hx => ⟨by linarith only [hx.1, ha1_le_xθ, hη₀_pos], hx.2.trans huT_le_eta⟩
  have huT_in_A2 : uT ∈ Icc (-(A ^ 2)) (A ^ 2) := by
    have huT_1 := hsub_eta1 (hsubθ ⟨hxθ_le_uT, le_rfl⟩)
    have h1 : |uT - airyZero 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [huT_1.1], by linarith only [huT_1.2]⟩
    have h2 : |uT| ≤ |uT - airyZero 1| + |airyZero 1| := by
      simpa only [sub_add_cancel] using abs_add_le (uT - airyZero 1) (airyZero 1)
    have ha1_3 := abs_airyZero_one_lt_three
    have hA4 : 4 ≤ A ^ 2 := by nlinarith only [hA2]
    exact abs_le.mp (by linarith only [h1, h2, ha1_3, hA4])
  have huT_nn : 0 ≤ (F (uT : ℂ)).re := hF_nonneg uT huT_in_A2 le_rfl
  have hftcθ := h_ftc hxθ_le_uT hsubθ
  have hdiffθ : uT - x_θ = (1 - θ) * (uT - airyZero 1) := by dsimp [x_θ]; ring
  rw [hdiffθ] at hftcθ
  have hrew : -2 * airyKappaStar * ((1 - θ) * (uT - airyZero 1)) =
      -(2 * airyKappaStar * (1 - θ) * (uT - airyZero 1)) := by ring
  rw [hrew] at hftcθ
  linarith only [huT_nn, hftcθ]

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.teb_quant_c1_airy_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms teb_quant_c1_airy_rate

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.teb_quant_c1_airy_violator_and_slopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms teb_quant_c1_airy_violator_and_slopes

end FormalResearch.ModularBootstrap.Rigidity
