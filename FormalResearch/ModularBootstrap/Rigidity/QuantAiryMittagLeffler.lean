module

public import FormalResearch.ModularBootstrap.Rigidity.QuantAiryBasis
public import FormalResearch.ModularBootstrap.Rigidity.QuantAiryHardy
public import FormalResearch.Special.AiryCftResidue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Quantitative Mittag-Leffler Decomposition on Good Airy Circles (`TE.0'`, Mittag-Leffler decomposition)

Source: `CFT/common/two_edge_bootstrap.tex`, Proposition `TE.0'` (`teb:quant_c1_hb`), eqs. `(158)–(165)`, at `(P, Q) = (1, 0)` (`N = Ai`, `m₀ = 1`, `h = airyExtremal`).

Given a good Airy circle `LowerGoodCircle N R` (`16 ≤ R`) on which `F` is analytic (`closedBall 0 R`)
and real on `[-R, R]`, subtracting the entire principal-part sum `quantPrincipalSum F N` cancels the
zeros of `airyExtremal` inside `closedBall 0 R` to full multiplicity (`1` at `a₁`, `2` at `a₂, …, a_N`).
Dividing by `airyExtremal` yields an analytic quotient `Q` on `closedBall 0 R`, and applying the
subtracted Cauchy integral formula to `(Q(w) - Q(w₀)) / (w - w₀)` at the fixed band midpoint
`quantMidpoint = (a₁ + a₂) / 2` eliminates all principal-part integrals on `|ζ| = R`.

Main declarations:
* `quantMidpoint`: fixed band anchor `w₀ = (a₁ + a₂) / 2 ∈ (-4, -3)` where `airyExtremal w₀ > 0`.
* `airy_quotient_analytic_closedBall`: pole-free analytic quotient `Q` on `closedBall 0 R` such that
  `F z - quantPrincipalSum F N z = Q z * airyExtremal z`.
* `airy_mittag_leffler_decomp`: quantitative Mittag-Leffler decomposition `(teb:ER)` (eq. `(164)`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special
open FormalResearch.EntireDiv
open FormalResearch.ModularBootstrap.FiveTerm

/-! ### Section 1: Anchor Point `quantMidpoint` and Isolated Zeros of `airyExtremal` -/

/-- Fixed band anchor `w₀ = (a₁ + a₂) / 2` in the first open Airy band `(a₂, a₁)`. -/
noncomputable def quantMidpoint : ℝ :=
  (airyZero 1 + airyZero 2) / 2

lemma quantMidpoint_bounds :
    -4 < quantMidpoint ∧ quantMidpoint < -3 ∧
      |quantMidpoint| < 4 ∧ quantMidpoint < airyZero 1 := by
  obtain ⟨h1a, h1b⟩ := airyZero_one
  obtain ⟨h2a, h2b⟩ := airyZero_two
  unfold quantMidpoint
  refine ⟨by linarith only [h1a, h2a], by linarith only [h1b, h2b], ?_, by linarith only [h1a, h2b]⟩
  rw [abs_lt]
  exact ⟨by linarith only [h1a, h2a], by linarith only [h1b, h2b]⟩

lemma airyExtremal_quantMidpoint_pos :
    0 < (airyExtremal (quantMidpoint : ℂ)).re ∧ airyExtremal (quantMidpoint : ℂ) ≠ 0 := by
  obtain ⟨_, _, _, hlt1⟩ := quantMidpoint_bounds
  have h21 : airyZero 2 < airyZero 1 := airyZero_strictAnti (n := 1) le_rfl
  have hgt2 : airyZero 2 < quantMidpoint := by unfold quantMidpoint; linarith only [h21]
  have hAi : airyAi quantMidpoint ≠ 0 := by
    intro h0
    have hc : airyAiC (quantMidpoint : ℂ) = 0 := by rw [airyAiC_ofReal, h0]; simp
    obtain ⟨n, hn, hxn⟩ := (airyAiC_eq_zero_iff _).1 hc
    have hxn' : quantMidpoint = airyZero n := by exact_mod_cast hxn
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 1 := by omega
      subst this; linarith only [hlt1, hxn']
    · have hle := airyZero_le_of_le (n := 2) (by norm_num) h
      linarith only [hgt2, hxn', hle]
  have hpos : 0 < (airyExtremal (quantMidpoint : ℂ)).re := by
    rw [airyExtremal_re]
    have hneg : airyAi quantMidpoint ^ 2 / (quantMidpoint - airyZero 1) < 0 :=
      div_neg_of_pos_of_neg (by positivity) (by linarith only [hlt1])
    linarith only [hneg]
  refine ⟨hpos, fun h0 => ?_⟩
  rw [h0, Complex.zero_re] at hpos
  linarith only [hpos]

/-- The zeros of `airyExtremal` in `ℂ` are exactly `a_n` for `n ≥ 1`. -/
lemma airyExtremal_eq_zero_iff (z : ℂ) :
    airyExtremal z = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ z = (airyZero n : ℂ) := by
  constructor
  · intro hz
    by_cases h1 : z = (airyZero 1 : ℂ)
    · exact ⟨1, le_rfl, h1⟩
    · rw [airyExtremal_eq h1, neg_eq_zero, div_eq_zero_iff] at hz
      rcases hz with hsq | hden
      · exact (airyAiC_eq_zero_iff z).mp (eq_zero_of_pow_eq_zero hsq)
      · exact absurd (sub_eq_zero.mp hden) h1
  · rintro ⟨n, -, rfl⟩
    exact airyExtremal_zero n

/-- Every point of `ℂ` has a punctured neighbourhood on which `airyExtremal` is nonzero. -/
lemma airyExtremal_eventually_ne_zero_nhdsNE (w : ℂ) :
    ∀ᶠ x in 𝓝[≠] w, airyExtremal x ≠ 0 := by
  by_cases hw : airyExtremal w = 0
  · obtain ⟨n, hn1, rfl⟩ := (airyExtremal_eq_zero_iff w).mp hw
    rcases hn1.eq_or_lt with h1 | hn2
    · rw [← h1]
      have h1' : airyBasis1 (airyZero 1 : ℂ) ≠ 0 := by
        rw [airyBasis1_eval_a1]; exact airyExtremal_deriv_a1_ne_zero
      have hnz := differentiable_airyBasis1.continuous.continuousAt.eventually_ne h1'
      filter_upwards [nhdsWithin_le_nhds hnz, self_mem_nhdsWithin] with x hx1 hx2
      rw [← airyBasis1_mul x]
      exact mul_ne_zero (sub_ne_zero.mpr hx2) hx1
    · obtain ⟨_, hne0, _⟩ := airyBasisH_eval_and_deriv (j := n) (by omega)
      have hnz := (differentiable_airyBasisH n).continuous.continuousAt.eventually_ne hne0
      filter_upwards [nhdsWithin_le_nhds hnz, self_mem_nhdsWithin] with x hx1 hx2
      rw [← airyBasisH_mul (j := n) (by omega) x]
      exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hx2)) hx1
  · exact nhdsWithin_le_nhds
      (differentiable_airyExtremal.continuous.continuousAt.eventually_ne hw)

/-! ### Section 2: Pole-Free Analytic Quotient on `closedBall 0 R` -/

/-- Under `LowerGoodCircle N R` (`0 < R`), `airyExtremal` has no zeros on `sphere 0 R`, and its
zeros in `closedBall 0 R` are exactly `a_1, …, a_N` (all inside `ball 0 R`). -/
lemma airyExtremal_zeros_in_good_closedBall {N : ℕ} {R : ℝ} (hR : 16 ≤ R)
    (hgood : LowerGoodCircle N R) :
    (∀ ζ ∈ sphere (0 : ℂ) R, airyExtremal ζ ≠ 0) ∧
    (∀ z ∈ closedBall (0 : ℂ) R, airyExtremal z = 0 →
      z = (airyZero 1 : ℂ) ∨ ∃ k ∈ Finset.Icc 2 N, z = (airyZero k : ℂ)) := by
  have hR_pos : 0 < R := by linarith only [hR]
  have hsphere : ∀ ζ ∈ sphere (0 : ℂ) R, airyExtremal ζ ≠ 0 := by
    intro ζ hζ h0
    rw [mem_sphere_zero_iff_norm] at hζ
    obtain ⟨n, _, rfl⟩ := (airyExtremal_eq_zero_iff ζ).mp h0
    have hlo := hgood.1 (airyZero n : ℂ) hζ
    rw [airyAiC_airyZero n, norm_zero] at hlo
    have hpos : 0 < 1 / (25 * π) * (1 + R) ^ (-(1 / 2 : ℝ)) * airyEnv (airyZero n : ℂ) :=
      mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith only [hR_pos]) _))
        (airyEnv_pos _)
    nlinarith only [hlo, hpos]
  refine ⟨hsphere, fun z hz h0 => ?_⟩
  rw [mem_closedBall_zero_iff] at hz
  obtain ⟨n, hn1, rfl⟩ := (airyExtremal_eq_zero_iff z).mp h0
  have hlt_R : |airyZero n| < R := by
    have hle : |airyZero n| ≤ R := by simpa [Complex.norm_real, Real.norm_eq_abs] using hz
    refine lt_of_le_of_ne hle fun heq => hsphere (airyZero n : ℂ) ?_ (airyExtremal_zero n)
    simpa [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs] using heq
  have hnN : n ≤ N := (hgood.2 n hn1).mpr hlt_R
  rcases hn1.eq_or_lt with h1 | hn2
  · exact Or.inl (by rw [← h1])
  · exact Or.inr ⟨n, Finset.mem_Icc.mpr ⟨by omega, hnN⟩, rfl⟩

/-- Local division of `D = F - quantPrincipalSum F N` by `airyExtremal` on `closedBall 0 R`. -/
theorem airy_quotient_analytic_closedBall {F : ℂ → ℂ} {N : ℕ} {R : ℝ}
    (hR : 16 ≤ R) (hgood : LowerGoodCircle N R)
    (hF_an : AnalyticOnNhd ℂ F (closedBall (0 : ℂ) R)) :
    ∃ (Q : ℂ → ℂ) (U : Set ℂ),
      IsOpen U ∧ closedBall (0 : ℂ) R ⊆ U ∧ DifferentiableOn ℂ Q U ∧
      (∀ z ∈ closedBall (0 : ℂ) R,
        F z - quantPrincipalSum F N z = Q z * airyExtremal z) ∧
      (∀ z ∈ closedBall (0 : ℂ) R, airyExtremal z ≠ 0 →
        Q z = (F z - quantPrincipalSum F N z) / airyExtremal z) := by
  classical
  set D : ℂ → ℂ := fun z => F z - quantPrincipalSum F N z
  set Q : ℂ → ℂ := fun w => limUnder (𝓝[≠] w) (fun x => D x / airyExtremal x)
  have hD_ev : ∀ z₀ ∈ closedBall (0 : ℂ) R, ∀ᶠ w in 𝓝 z₀, DifferentiableAt ℂ D w := by
    intro z₀ hz₀
    filter_upwards [(hF_an z₀ hz₀).eventually_analyticAt] with w hw
    exact hw.differentiableAt.sub (differentiable_quantPrincipalSum F N w)
  have key : ∀ (G : ℂ → ℂ) (w : ℂ), ContinuousAt G w →
      (∀ᶠ x in 𝓝 w, D x = G x * airyExtremal x) → Q w = G w := by
    intro G w hG he
    have h1 : Tendsto (fun x => D x / airyExtremal x) (𝓝[≠] w) (𝓝 (G w)) := by
      have hq : ∀ᶠ x in 𝓝[≠] w, D x / airyExtremal x = G x := by
        filter_upwards [nhdsWithin_le_nhds he, airyExtremal_eventually_ne_zero_nhdsNE w]
          with x hx hx0
        rw [hx, mul_div_cancel_right₀ _ hx0]
      exact (hG.tendsto.mono_left nhdsWithin_le_nhds).congr' (hq.mono fun _ h => h.symm)
    exact h1.limUnder_eq
  obtain ⟨_, hzeros⟩ := airyExtremal_zeros_in_good_closedBall hR hgood
  have hloc : ∀ z₀ ∈ closedBall (0 : ℂ) R, ∃ G : ℂ → ℂ,
      (∀ᶠ w in 𝓝 z₀, DifferentiableAt ℂ G w) ∧
      (∀ᶠ w in 𝓝 z₀, D w = G w * airyExtremal w) := by
    intro z₀ hz₀
    set V : Set ℂ := interior {w : ℂ | DifferentiableAt ℂ D w}
    have hV_open : IsOpen V := isOpen_interior
    have hz₀_V : z₀ ∈ V := mem_interior_iff_mem_nhds.mpr (hD_ev z₀ hz₀)
    have hV_nhds : V ∈ 𝓝 z₀ := hV_open.mem_nhds hz₀_V
    have hD_V : DifferentiableOn ℂ D V := fun w hw =>
      (interior_subset hw).differentiableWithinAt
    by_cases h0 : airyExtremal z₀ = 0
    · rcases hzeros z₀ hz₀ h0 with rfl | ⟨k, hk_mem, rfl⟩
      · -- Simple zero at `a₁`
        have hDa1 : D (airyZero 1 : ℂ) = 0 := by
          dsimp [D]; rw [quantPrincipalSum_eval_a1, sub_self]
        have hD1_V : DifferentiableOn ℂ (dslope D (airyZero 1 : ℂ)) V :=
          (Complex.differentiableOn_dslope hV_nhds).mpr hD_V
        have hb1_ne : airyBasis1 (airyZero 1 : ℂ) ≠ 0 := by
          rw [airyBasis1_eval_a1]; exact airyExtremal_deriv_a1_ne_zero
        have hnz := differentiable_airyBasis1.continuous.continuousAt.eventually_ne hb1_ne
        refine ⟨fun w => dslope D (airyZero 1 : ℂ) w / airyBasis1 w, ?_, ?_⟩
        · filter_upwards [hV_nhds, hnz] with w hwV hwb
          exact ((hD1_V w hwV).differentiableAt (hV_open.mem_nhds hwV)).div
            (differentiable_airyBasis1 w) hwb
        · filter_upwards [hnz] with w hwb
          have hmD := sub_smul_dslope D (airyZero 1 : ℂ) w
          rw [hDa1, sub_zero, smul_eq_mul] at hmD
          rw [← hmD, ← airyBasis1_mul w]
          field_simp [hwb]
      · -- Double zero at `a_k` (`2 ≤ k ≤ N`)
        obtain ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hk_mem
        obtain ⟨hS_val, hS_der⟩ := quantPrincipalSum_jet_band F hk2 hkN
        have hDak : D (airyZero k : ℂ) = 0 := by dsimp [D]; rw [hS_val, sub_self]
        have hdDak : deriv D (airyZero k : ℂ) = 0 := by
          have hdF : DifferentiableAt ℂ F (airyZero k : ℂ) := (hF_an _ hz₀).differentiableAt
          have hdS : DifferentiableAt ℂ (quantPrincipalSum F N) (airyZero k : ℂ) :=
            differentiable_quantPrincipalSum F N _
          have hdD : HasDerivAt D
              (deriv F (airyZero k : ℂ) - deriv (quantPrincipalSum F N) (airyZero k : ℂ))
              (airyZero k : ℂ) :=
            hdF.hasDerivAt.sub hdS.hasDerivAt
          rw [hdD.deriv, hS_der, sub_self]
        set D₁ : ℂ → ℂ := dslope D (airyZero k : ℂ)
        set D₂ : ℂ → ℂ := dslope D₁ (airyZero k : ℂ)
        have hD1_V : DifferentiableOn ℂ D₁ V :=
          (Complex.differentiableOn_dslope hV_nhds).mpr hD_V
        have hD2_V : DifferentiableOn ℂ D₂ V :=
          (Complex.differentiableOn_dslope hV_nhds).mpr hD1_V
        have hD1_zero : D₁ (airyZero k : ℂ) = 0 := by dsimp [D₁]; rw [dslope_same]; exact hdDak
        obtain ⟨_, hHk_ne, _⟩ := airyBasisH_eval_and_deriv hk2
        have hnz := (differentiable_airyBasisH k).continuous.continuousAt.eventually_ne hHk_ne
        refine ⟨fun w => D₂ w / airyBasisH k w, ?_, ?_⟩
        · filter_upwards [hV_nhds, hnz] with w hwV hwH
          exact ((hD2_V w hwV).differentiableAt (hV_open.mem_nhds hwV)).div
            (differentiable_airyBasisH k w) hwH
        · filter_upwards [hnz] with w hwH
          have hm1 := sub_smul_dslope D (airyZero k : ℂ) w
          have hm2 := sub_smul_dslope D₁ (airyZero k : ℂ) w
          rw [hDak, sub_zero, smul_eq_mul] at hm1
          rw [hD1_zero, sub_zero, smul_eq_mul] at hm2
          change (w - (airyZero k : ℂ)) * D₁ w = D w at hm1
          change (w - (airyZero k : ℂ)) * D₂ w = D₁ w at hm2
          have hDw : D w = (w - (airyZero k : ℂ)) ^ 2 * D₂ w := by
            rw [← hm1, ← hm2]; ring
          rw [hDw, ← airyBasisH_mul hk2 w]
          field_simp [hwH]
    · -- Nonzero point
      have hnz := differentiable_airyExtremal.continuous.continuousAt.eventually_ne h0
      refine ⟨fun w => D w / airyExtremal w, ?_, ?_⟩
      · filter_upwards [hD_ev z₀ hz₀, hnz] with w hwD hwh
        exact hwD.div (differentiable_airyExtremal w) hwh
      · filter_upwards [hnz] with w hwh
        exact (div_mul_cancel₀ _ hwh).symm
  have hQ_all : ∀ z₀ ∈ closedBall (0 : ℂ) R,
      (∀ᶠ w in 𝓝 z₀, DifferentiableAt ℂ Q w) ∧ D z₀ = Q z₀ * airyExtremal z₀ := by
    intro z₀ hz₀
    obtain ⟨G, hdG, heG⟩ := hloc z₀ hz₀
    have hQG : ∀ᶠ w in 𝓝 z₀, Q w = G w := by
      filter_upwards [hdG, heG.eventually_nhds] with w hwD hwE
      exact key G w hwD.continuousAt hwE
    refine ⟨?_, ?_⟩
    · filter_upwards [hdG.eventually_nhds, hQG.eventually_nhds] with w hwD hwQ
      exact hwD.self_of_nhds.congr_of_eventuallyEq hwQ
    · rw [hQG.self_of_nhds]; exact heG.self_of_nhds
  set U : Set ℂ := interior {z : ℂ | DifferentiableAt ℂ Q z}
  refine ⟨Q, U, isOpen_interior, fun z hz => mem_interior_iff_mem_nhds.mpr (hQ_all z hz).1,
    fun z hz => (interior_subset hz).differentiableWithinAt,
    fun z hz => (hQ_all z hz).2, fun z hz hne => ?_⟩
  have hDz : F z - quantPrincipalSum F N z = Q z * airyExtremal z := (hQ_all z hz).2
  rw [hDz, mul_div_cancel_right₀ _ hne]

/-! ### Section 3: Rational Circle-Integral Vanishing on `C(0, R)` -/

private lemma circleIntegrable_const_mul {f : ℂ → ℂ} {R : ℝ} (c : ℂ)
    (hf : CircleIntegrable f 0 R) :
    CircleIntegrable (fun ζ : ℂ => c * f ζ) 0 R := by
  have h : (fun ζ : ℂ => c * f ζ) = c • f := by
    ext ζ
    simp [smul_eq_mul]
  rw [h]
  exact hf.const_smul

private lemma sphere_sub_ne_zero {R : ℝ} {u : ℂ} (hu : ‖u‖ < R) :
    ∀ ζ ∈ sphere (0 : ℂ) R, ζ - u ≠ 0 := by
  intro ζ hζ h0
  rw [mem_sphere_zero_iff_norm, sub_eq_zero.mp h0] at hζ
  linarith only [hu, hζ]

private lemma circleIntegrable_prod_inv_two {R : ℝ} (hR : 0 ≤ R) {a b : ℂ}
    (ha : ‖a‖ < R) (hb : ‖b‖ < R) :
    CircleIntegrable (fun ζ : ℂ => (ζ - a)⁻¹ * (ζ - b)⁻¹) 0 R :=
  ContinuousOn.circleIntegrable hR
    (((continuousOn_id.sub continuousOn_const).inv₀ (sphere_sub_ne_zero ha)).mul
      ((continuousOn_id.sub continuousOn_const).inv₀ (sphere_sub_ne_zero hb)))

private lemma circleIntegrable_prod_inv_three {R : ℝ} (hR : 0 ≤ R) {a b c : ℂ}
    (ha : ‖a‖ < R) (hb : ‖b‖ < R) (hc : ‖c‖ < R) :
    CircleIntegrable (fun ζ : ℂ => (ζ - a)⁻¹ * (ζ - b)⁻¹ * (ζ - c)⁻¹) 0 R :=
  ContinuousOn.circleIntegrable hR
    ((((continuousOn_id.sub continuousOn_const).inv₀ (sphere_sub_ne_zero ha)).mul
      ((continuousOn_id.sub continuousOn_const).inv₀ (sphere_sub_ne_zero hb))).mul
      ((continuousOn_id.sub continuousOn_const).inv₀ (sphere_sub_ne_zero hc)))

private lemma circleIntegrable_prod_inv_sq {R : ℝ} (hR : 0 ≤ R) {a b c : ℂ}
    (ha : ‖a‖ < R) (hb : ‖b‖ < R) (hc : ‖c‖ < R) :
    CircleIntegrable (fun ζ : ℂ => (ζ - a)⁻¹ * (ζ - b)⁻¹ * ((ζ - c) ^ 2)⁻¹) 0 R :=
  ContinuousOn.circleIntegrable hR
    ((((continuousOn_id.sub continuousOn_const).inv₀ (sphere_sub_ne_zero ha)).mul
      ((continuousOn_id.sub continuousOn_const).inv₀ (sphere_sub_ne_zero hb))).mul
      (((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun ζ hζ =>
        pow_ne_zero 2 (sphere_sub_ne_zero hc ζ hζ)))

/-- Vanishing of `∮_{|ζ|=R} (ζ - w)⁻¹ (ζ - w₀)⁻¹ (ζ - c)⁻¹ dζ` for distinct `w, w₀, c ∈ ball 0 R`. -/
lemma circleIntegral_triple_inv_eq_zero {R : ℝ} (hR : 0 ≤ R) {w w₀ c : ℂ}
    (hw : ‖w‖ < R) (hw₀ : ‖w₀‖ < R) (hc : ‖c‖ < R)
    (hww₀ : w ≠ w₀) (hwc : w ≠ c) (hw₀c : w₀ ≠ c) :
    (∮ ζ in C(0, R), (ζ - w)⁻¹ * (ζ - w₀)⁻¹ * (ζ - c)⁻¹) = 0 := by
  have hcw₀ : c - w₀ ≠ 0 := sub_ne_zero.mpr hw₀c.symm
  have hcongr : ∀ ζ ∈ sphere (0 : ℂ) R,
      (ζ - w)⁻¹ * (ζ - w₀)⁻¹ * (ζ - c)⁻¹ =
        (c - w₀)⁻¹ * ((ζ - w)⁻¹ * (ζ - c)⁻¹ - (ζ - w)⁻¹ * (ζ - w₀)⁻¹) := by
    intro ζ hζ
    rw [mem_sphere_zero_iff_norm] at hζ
    have h1 : ζ - w ≠ 0 := fun h => by rw [sub_eq_zero.mp h] at hζ; linarith only [hw, hζ]
    have h2 : ζ - w₀ ≠ 0 := fun h => by rw [sub_eq_zero.mp h] at hζ; linarith only [hw₀, hζ]
    have h3 : ζ - c ≠ 0 := fun h => by rw [sub_eq_zero.mp h] at hζ; linarith only [hc, hζ]
    field_simp
    ring
  rw [circleIntegral.integral_congr hR hcongr, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub (circleIntegrable_prod_inv_two hR hw hc)
      (circleIntegrable_prod_inv_two hR hw hw₀),
    cftCircle_integral_pair hR hw hc hwc, cftCircle_integral_pair hR hw hw₀ hww₀]
  simp

/-- Vanishing of `∮_{|ζ|=R} (ζ - u)⁻¹ (ζ - c)⁻² dζ` for distinct `u, c ∈ ball 0 R`. -/
private lemma circleIntegral_inv_mul_inv_sq_eq_zero {R : ℝ} (hR : 0 ≤ R) {u c : ℂ}
    (hu : ‖u‖ < R) (hc : ‖c‖ < R) (huc : u ≠ c) :
    (∮ ζ in C(0, R), (ζ - u)⁻¹ * ((ζ - c) ^ 2)⁻¹) = 0 := by
  have hub : u ∈ ball (0 : ℂ) R := by simpa using hu
  have hcb : c ∈ ball (0 : ℂ) R := by simpa using hc
  have huc_sub : u - c ≠ 0 := sub_ne_zero.mpr huc
  have hcongr : ∀ ζ ∈ sphere (0 : ℂ) R,
      (ζ - u)⁻¹ * ((ζ - c) ^ 2)⁻¹ =
        ((u - c) ^ 2)⁻¹ * ((ζ - u)⁻¹ - (ζ - c)⁻¹) - (u - c)⁻¹ * (ζ - c) ^ (-2 : ℤ) := by
    intro ζ hζ
    rw [mem_sphere_zero_iff_norm] at hζ
    have h1 : ζ - u ≠ 0 := fun h => by rw [sub_eq_zero.mp h] at hζ; linarith only [hu, hζ]
    have h2 : ζ - c ≠ 0 := fun h => by rw [sub_eq_zero.mp h] at hζ; linarith only [hc, hζ]
    have hzpow : (ζ - c) ^ (-2 : ℤ) = ((ζ - c) ^ 2)⁻¹ := by
      change (ζ - c) ^ (-(2 : ℕ) : ℤ) = _; rw [zpow_neg, zpow_natCast]
    rw [hzpow]
    field_simp
    ring
  have hI_diff : CircleIntegrable (fun ζ : ℂ => (ζ - u)⁻¹ - (ζ - c)⁻¹) 0 R :=
    (cftCircle_integrable_inv hR hu).sub (cftCircle_integrable_inv hR hc)
  have hI_zpow : CircleIntegrable (fun ζ : ℂ => (ζ - c) ^ (-2 : ℤ)) 0 R := by
    refine ContinuousOn.circleIntegrable hR ?_
    have heq : Set.EqOn (fun ζ : ℂ => ((ζ - c) ^ 2)⁻¹) (fun ζ : ℂ => (ζ - c) ^ (-2 : ℤ))
        (sphere (0 : ℂ) R) := fun ζ _ => by
      change _ = (ζ - c) ^ (-(2 : ℕ) : ℤ); rw [zpow_neg, zpow_natCast]
    exact (((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun ζ hζ =>
      pow_ne_zero 2 (sphere_sub_ne_zero hc ζ hζ)).congr heq
  rw [circleIntegral.integral_congr hR hcongr,
    circleIntegral.integral_sub (circleIntegrable_const_mul _ hI_diff)
      (circleIntegrable_const_mul _ hI_zpow),
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub (cftCircle_integrable_inv hR hu) (cftCircle_integrable_inv hR hc),
    circleIntegral.integral_sub_inv_of_mem_ball hub,
    circleIntegral.integral_sub_inv_of_mem_ball hcb,
    circleIntegral.integral_sub_zpow_of_ne (by norm_num : (-2 : ℤ) ≠ -1) 0 c R]
  simp

/-- Vanishing of `∮_{|ζ|=R} (ζ - w)⁻¹ (ζ - w₀)⁻¹ (ζ - c)⁻² dζ` for distinct `w, w₀, c ∈ ball 0 R`. -/
lemma circleIntegral_pair_mul_inv_sq_eq_zero {R : ℝ} (hR : 0 ≤ R) {w w₀ c : ℂ}
    (hw : ‖w‖ < R) (hw₀ : ‖w₀‖ < R) (hc : ‖c‖ < R)
    (hww₀ : w ≠ w₀) (hwc : w ≠ c) (hw₀c : w₀ ≠ c) :
    (∮ ζ in C(0, R), (ζ - w)⁻¹ * (ζ - w₀)⁻¹ * ((ζ - c) ^ 2)⁻¹) = 0 := by
  have hw₀w : w₀ - w ≠ 0 := sub_ne_zero.mpr hww₀.symm
  have hcongr : ∀ ζ ∈ sphere (0 : ℂ) R,
      (ζ - w)⁻¹ * (ζ - w₀)⁻¹ * ((ζ - c) ^ 2)⁻¹ =
        (w₀ - w)⁻¹ * ((ζ - w₀)⁻¹ * ((ζ - c) ^ 2)⁻¹ - (ζ - w)⁻¹ * ((ζ - c) ^ 2)⁻¹) := by
    intro ζ hζ
    rw [mem_sphere_zero_iff_norm] at hζ
    have h1 : ζ - w ≠ 0 := fun h => by rw [sub_eq_zero.mp h] at hζ; linarith only [hw, hζ]
    have h2 : ζ - w₀ ≠ 0 := fun h => by rw [sub_eq_zero.mp h] at hζ; linarith only [hw₀, hζ]
    have h3 : ζ - c ≠ 0 := fun h => by rw [sub_eq_zero.mp h] at hζ; linarith only [hc, hζ]
    field_simp
    ring
  have hI_u : ∀ {u : ℂ}, ‖u‖ < R →
      CircleIntegrable (fun ζ : ℂ => (ζ - u)⁻¹ * ((ζ - c) ^ 2)⁻¹) 0 R := fun {u} hu =>
    ContinuousOn.circleIntegrable hR
      (((continuousOn_id.sub continuousOn_const).inv₀ (sphere_sub_ne_zero hu)).mul
        (((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun ζ hζ =>
          pow_ne_zero 2 (sphere_sub_ne_zero hc ζ hζ)))
  rw [circleIntegral.integral_congr hR hcongr, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub (hI_u hw₀) (hI_u hw),
    circleIntegral_inv_mul_inv_sq_eq_zero hR hw₀ hc hw₀c,
    circleIntegral_inv_mul_inv_sq_eq_zero hR hw hc hwc]
  simp

/-! ### Section 4: Quantitative Mittag-Leffler Decomposition (`TE.0'`, Mittag-Leffler decomposition) -/

/-- **Quantitative Mittag-Leffler decomposition `(teb:ER)`** (`CFT/common/two_edge_bootstrap.tex`,
Proposition `TE.0'`, eqs. `(159)–(164)`):
for any good Airy circle `LowerGoodCircle N R` (`16 ≤ R`) on which `F` is analytic (`closedBall 0 R`)
and real on `[-R, R]`, with real constant
`a₀ = Re ((F w₀ - quantPrincipalSum F N w₀) / airyExtremal w₀)` at `w₀ = quantMidpoint`,
every `w ∈ closedBall 0 (R / 2)` satisfies
`‖F w - ((a₀ : ℂ) * airyExtremal w + quantPrincipalSum F N w)‖ ≤`
`  200 * R^{-1/2} * ‖w - w₀‖ * ‖airyExtremal w‖ * (R * ∫_{-π}^π ‖F(R e^{iθ})‖ / airyEnv(R e^{iθ}) dθ)`. -/
theorem airy_mittag_leffler_decomp {F : ℂ → ℂ} {N : ℕ} {R : ℝ}
    (hR : 16 ≤ R) (hgood : LowerGoodCircle N R)
    (hF_an : AnalyticOnNhd ℂ F (closedBall (0 : ℂ) R))
    (hF_real : ∀ x ∈ Icc (-R) R, (F (x : ℂ)).im = 0) :
    let w₀ : ℂ := (quantMidpoint : ℂ)
    let a₀ : ℝ := ((F w₀ - quantPrincipalSum F N w₀) / airyExtremal w₀).re
    ∀ w ∈ closedBall (0 : ℂ) (R / 2),
      ‖F w - ((a₀ : ℂ) * airyExtremal w + quantPrincipalSum F N w)‖ ≤
        200 * R ^ (-(1 / 2 : ℝ)) * ‖w - w₀‖ * ‖airyExtremal w‖ *
          (R * ∫ θ in (-π)..π, ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)) := by
  intro w₀ a₀
  have hR_pos : 0 < R := by linarith only [hR]
  obtain ⟨_, _, hw₀_abs, _⟩ := quantMidpoint_bounds
  obtain ⟨hw₀_ext_pos, hw₀_ext_ne⟩ := airyExtremal_quantMidpoint_pos
  have hw₀_norm : ‖w₀‖ < 4 := by
    simpa [w₀, Complex.norm_real, Real.norm_eq_abs] using hw₀_abs
  have hw₀_lt_R2 : ‖w₀‖ ≤ R / 2 := by linarith only [hw₀_norm, hR]
  have hw₀_lt_R : ‖w₀‖ < R := by linarith only [hw₀_norm, hR]
  have hw₀_cl : w₀ ∈ closedBall (0 : ℂ) R :=
    mem_closedBall_zero_iff.mpr hw₀_lt_R.le
  obtain ⟨Q, U, hU_open, hcl_sub, hQ_U, hQ_mul, hQ_div⟩ :=
    airy_quotient_analytic_closedBall hR hgood hF_an
  -- Reality of `Q w₀`
  have hF_nodes_real : ∀ j ∈ Finset.Icc 2 N,
      (F (airyZero j : ℂ)).im = 0 ∧ (deriv F (airyZero j : ℂ)).im = 0 := by
    intro j hj
    obtain ⟨hj2, hjN⟩ := Finset.mem_Icc.mp hj
    have haj_lt_R : |airyZero j| < R := (hgood.2 j (by omega)).mp hjN
    have haj_Ioo : airyZero j ∈ Ioo (-R) R := abs_lt.mp haj_lt_R
    have hval_im : (F (airyZero j : ℂ)).im = 0 :=
      hF_real _ ⟨haj_Ioo.1.le, haj_Ioo.2.le⟩
    have hdF : DifferentiableAt ℂ F (airyZero j : ℂ) :=
      (hF_an _ (mem_closedBall_zero_iff.mpr (by
        simpa [Complex.norm_real, Real.norm_eq_abs] using haj_lt_R.le))).differentiableAt
    have h1 : HasDerivAt (fun x : ℝ => F (x : ℂ)) (deriv F (airyZero j : ℂ)) (airyZero j) :=
      hdF.hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun x : ℝ => (((F (x : ℂ)).re : ℝ) : ℂ))
        (((deriv F (airyZero j : ℂ)).re : ℝ) : ℂ) (airyZero j) :=
      hdF.hasDerivAt.real_of_complex.ofReal_comp
    have hev : (fun x : ℝ => (((F (x : ℂ)).re : ℝ) : ℂ)) =ᶠ[𝓝 (airyZero j)]
        (fun x : ℝ => F (x : ℂ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds haj_Ioo] with x hx
      exact Complex.ext rfl (by simpa using (hF_real x ⟨hx.1.le, hx.2.le⟩).symm)
    rw [h1.unique (h2.congr_of_eventuallyEq hev.symm)]
    exact ⟨hval_im, rfl⟩
  have hF_a1_real : (F (airyZero 1 : ℂ)).im = 0 := by
    have ha1 := airyZero_one
    exact hF_real _ ⟨by linarith only [ha1.1, hR], by linarith only [ha1.2, hR]⟩
  have hQw₀_eq : Q w₀ = ((((F w₀ - quantPrincipalSum F N w₀) / airyExtremal w₀).re : ℝ) : ℂ) := by
    rw [hQ_div w₀ hw₀_cl hw₀_ext_ne]
    have hFw₀_im : (F w₀).im = 0 :=
      hF_real quantMidpoint ⟨by linarith only [(abs_lt.mp hw₀_abs).1, hR],
        by linarith only [(abs_lt.mp hw₀_abs).2, hR]⟩
    have hSw₀_im : (quantPrincipalSum F N w₀).im = 0 :=
      quantPrincipalSum_real hF_nodes_real hF_a1_real quantMidpoint
    have hnum : F w₀ - quantPrincipalSum F N w₀ =
        ((((F w₀ - quantPrincipalSum F N w₀).re : ℝ) : ℂ)) :=
      Complex.ext rfl (by simp [hFw₀_im, hSw₀_im])
    have hden : airyExtremal w₀ = (((airyExtremal w₀).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simpa using airyExtremal_attains.2.2.2.1 quantMidpoint)
    rw [hnum, hden]
    set nr : ℝ := (F w₀ - quantPrincipalSum F N w₀).re
    set dr : ℝ := (airyExtremal w₀).re
    have hq : (nr : ℂ) / (dr : ℂ) = ((nr / dr : ℝ) : ℂ) := by push_cast; rfl
    rw [hq, Complex.ofReal_re]
  -- Circle integral is nonnegative
  have hcont_env : Continuous airyEnv := by
    unfold airyEnv
    have hre32 : Continuous (fun z : ℂ => (z ^ (3 / 2 : ℂ)).re) := by
      have heq : (fun z : ℂ => (z ^ (3 / 2 : ℂ)).re) =
          fun z => 3 * z.re * √((‖z‖ + z.re) / 2) - 2 * (√((‖z‖ + z.re) / 2)) ^ 3 := by
        ext z; rw [re_cpow_three_halves_eq]
        have h1 := airySqrtRe_sq_sub z
        have h2 := airySqrtRe_sq_add z
        have hsq : airySqrtRe z ^ 2 = (‖z‖ + z.re) / 2 := by linarith only [h1, h2]
        have hsr : airySqrtRe z = √((‖z‖ + z.re) / 2) := by
          rw [← hsq, Real.sqrt_sq (airySqrtRe_nonneg z)]
        rw [hsr]
      rw [heq]; fun_prop
    exact Real.continuous_exp.comp (continuous_const.mul hre32)
  have hcirc_nn : 0 ≤ R * ∫ θ in (-π)..π, ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ) :=
    mul_nonneg hR_pos.le (intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos])
      fun _ _ => div_nonneg (norm_nonneg _) (airyEnv_pos _).le)
  -- Main estimate for `w ∈ closedBall 0 (R / 2)`
  intro w hw
  have hw_norm : ‖w‖ ≤ R / 2 := mem_closedBall_zero_iff.mp hw
  have hw_lt_R : ‖w‖ < R := by linarith only [hw_norm, hR]
  have hw_cl : w ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr hw_lt_R.le
  have hrew_E : F w - ((a₀ : ℂ) * airyExtremal w + quantPrincipalSum F N w) =
      (Q w - Q w₀) * airyExtremal w := by
    have h1 := hQ_mul w hw_cl
    rw [← hQw₀_eq]
    linear_combination h1
  rw [hrew_E]
  by_cases htrivial : w = w₀ ∨ airyExtremal w = 0
  · rcases htrivial with rfl | h0
    · rw [sub_self, zero_mul, norm_zero]
      exact mul_nonneg (by positivity) hcirc_nn
    · rw [h0, mul_zero, norm_zero]
      exact mul_nonneg (by positivity) hcirc_nn
  push Not at htrivial
  obtain ⟨hww₀, hw_ext_ne⟩ := htrivial
  -- Subtracted Cauchy integral formula for `Q₁ = dslope Q w₀`
  set Q₁ : ℂ → ℂ := dslope Q w₀
  have hQ₁_U : DifferentiableOn ℂ Q₁ U :=
    (Complex.differentiableOn_dslope (hU_open.mem_nhds (hcl_sub hw₀_cl))).mpr hQ_U
  have hQ₁_cl : DifferentiableOn ℂ Q₁ (closedBall (0 : ℂ) R) := hQ₁_U.mono hcl_sub
  have hcauchy : (∮ ζ in C(0, R), (ζ - w)⁻¹ * Q₁ ζ) = (2 * π * I : ℂ) * Q₁ w := by
    simpa only [smul_eq_mul] using
      hQ₁_cl.circleIntegral_sub_inv_smul (mem_ball_zero_iff.mpr hw_lt_R)
  obtain ⟨hsphere_ext_ne, _⟩ := airyExtremal_zeros_in_good_closedBall hR hgood
  -- Decompose `(ζ - w)⁻¹ * Q₁ ζ` on `sphere 0 R` into the `F / h` term minus vanishing rational terms
  let g_main : ℂ → ℂ := fun ζ => (ζ - w)⁻¹ * (ζ - w₀)⁻¹ * (F ζ / airyExtremal ζ)
  let g_a1 : ℂ → ℂ := fun ζ =>
    quantCoeffC11 F * ((ζ - w)⁻¹ * (ζ - w₀)⁻¹ * (ζ - (airyZero 1 : ℂ))⁻¹)
  let g_band : ℕ → ℂ → ℂ := fun j ζ =>
    quantCoeffC2 F j * ((ζ - w)⁻¹ * (ζ - w₀)⁻¹ * ((ζ - (airyZero j : ℂ)) ^ 2)⁻¹) +
      quantCoeffC1 F j * ((ζ - w)⁻¹ * (ζ - w₀)⁻¹ * (ζ - (airyZero j : ℂ))⁻¹)
  let g_const : ℂ → ℂ := fun ζ => Q w₀ * ((ζ - w)⁻¹ * (ζ - w₀)⁻¹)
  have ha1_lt_R : ‖(airyZero 1 : ℂ)‖ < R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (airyZero_neg 1)]
    linarith only [airyZero_one.1, hR]
  have hband_lt_R : ∀ j ∈ Finset.Icc 2 N, ‖(airyZero j : ℂ)‖ < R := fun j hj => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hgood.2 j (by linarith only [(Finset.mem_Icc.mp hj).1])).mp (Finset.mem_Icc.mp hj).2
  have h_ne_node : ∀ n : ℕ, w ≠ (airyZero n : ℂ) ∧ w₀ ≠ (airyZero n : ℂ) := fun n =>
    ⟨fun h => hw_ext_ne (h ▸ airyExtremal_zero n),
     fun h => by
       have h0 : airyExtremal w₀ = 0 := by rw [h]; exact airyExtremal_zero n
       exact hw₀_ext_ne h0⟩
  have hcongr_Q₁ : ∀ ζ ∈ sphere (0 : ℂ) R,
      (ζ - w)⁻¹ * Q₁ ζ =
        g_main ζ - g_a1 ζ - (∑ j ∈ Finset.Icc 2 N, g_band j ζ) - g_const ζ := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    have hζ_ne_w₀ : ζ ≠ w₀ := fun h => by rw [h] at hζ_norm; linarith only [hw₀_lt_R, hζ_norm]
    have hζ_cl : ζ ∈ closedBall (0 : ℂ) R := sphere_subset_closedBall hζ
    have hζ_ext : airyExtremal ζ ≠ 0 := hsphere_ext_ne ζ hζ
    dsimp only [Q₁]
    rw [dslope_of_ne _ hζ_ne_w₀, slope_def_field, div_eq_mul_inv _ (ζ - w₀),
      hQ_div ζ hζ_cl hζ_ext, sub_div, quantPrincipalSum_div_airyExtremal F N hζ_ext]
    dsimp only [g_main, g_a1, g_band, g_const]
    have hsum_mul : (ζ - w)⁻¹ * (ζ - w₀)⁻¹ *
          (∑ j ∈ Finset.Icc 2 N,
            (quantCoeffC2 F j * ((ζ - (airyZero j : ℂ)) ^ 2)⁻¹ +
              quantCoeffC1 F j * (ζ - (airyZero j : ℂ))⁻¹)) =
        ∑ j ∈ Finset.Icc 2 N,
          (quantCoeffC2 F j * ((ζ - w)⁻¹ * (ζ - w₀)⁻¹ * ((ζ - (airyZero j : ℂ)) ^ 2)⁻¹) +
            quantCoeffC1 F j * ((ζ - w)⁻¹ * (ζ - w₀)⁻¹ * (ζ - (airyZero j : ℂ))⁻¹)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    linear_combination -hsum_mul
  -- Integrability and vanishing of the rational terms
  have hI_main : CircleIntegrable g_main 0 R := by
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    exact (((continuousOn_id.sub continuousOn_const).inv₀ (sphere_sub_ne_zero hw_lt_R)).mul
      ((continuousOn_id.sub continuousOn_const).inv₀ (sphere_sub_ne_zero hw₀_lt_R))).mul
      ((hF_an.continuousOn.mono sphere_subset_closedBall).div
        differentiable_airyExtremal.continuous.continuousOn hsphere_ext_ne)
  have hI_a1 : CircleIntegrable g_a1 0 R :=
    circleIntegrable_const_mul _ (circleIntegrable_prod_inv_three hR_pos.le hw_lt_R hw₀_lt_R ha1_lt_R)
  have h0_a1 : (∮ ζ in C(0, R), g_a1 ζ) = 0 := by
    dsimp only [g_a1]
    rw [circleIntegral.integral_const_mul,
      circleIntegral_triple_inv_eq_zero hR_pos.le hw_lt_R hw₀_lt_R ha1_lt_R
        hww₀ (h_ne_node 1).1 (h_ne_node 1).2, mul_zero]
  have hI_band_each : ∀ j ∈ Finset.Icc 2 N, CircleIntegrable (g_band j) 0 R := fun j hj =>
    (circleIntegrable_const_mul _
      (circleIntegrable_prod_inv_sq hR_pos.le hw_lt_R hw₀_lt_R (hband_lt_R j hj))).add
      (circleIntegrable_const_mul _
        (circleIntegrable_prod_inv_three hR_pos.le hw_lt_R hw₀_lt_R (hband_lt_R j hj)))
  obtain ⟨hI_band, hsum_band_int⟩ :=
    cftRes_integral_finset_sum (Finset.Icc 2 N) g_band hI_band_each
  have h0_band : (∮ ζ in C(0, R), ∑ j ∈ Finset.Icc 2 N, g_band j ζ) = 0 := by
    rw [hsum_band_int]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hlt_j := hband_lt_R j hj
    dsimp only [g_band]
    rw [circleIntegral.integral_add
        (circleIntegrable_const_mul _
          (circleIntegrable_prod_inv_sq hR_pos.le hw_lt_R hw₀_lt_R hlt_j))
        (circleIntegrable_const_mul _
          (circleIntegrable_prod_inv_three hR_pos.le hw_lt_R hw₀_lt_R hlt_j)),
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
      circleIntegral_pair_mul_inv_sq_eq_zero hR_pos.le hw_lt_R hw₀_lt_R hlt_j
        hww₀ (h_ne_node j).1 (h_ne_node j).2,
      circleIntegral_triple_inv_eq_zero hR_pos.le hw_lt_R hw₀_lt_R hlt_j
        hww₀ (h_ne_node j).1 (h_ne_node j).2]
    simp
  have hI_const : CircleIntegrable g_const 0 R :=
    circleIntegrable_const_mul _ (circleIntegrable_prod_inv_two hR_pos.le hw_lt_R hw₀_lt_R)
  have h0_const : (∮ ζ in C(0, R), g_const ζ) = 0 := by
    dsimp only [g_const]
    rw [circleIntegral.integral_const_mul,
      cftCircle_integral_pair hR_pos.le hw_lt_R hw₀_lt_R hww₀, mul_zero]
  have hmain_eq : (∮ ζ in C(0, R), g_main ζ) = (2 * π * I : ℂ) * Q₁ w := by
    have hI_12 : CircleIntegrable (fun z => g_main z - g_a1 z) 0 R := by
      have h : (fun z => g_main z - g_a1 z) = g_main - g_a1 := by ext z; rfl
      exact h ▸ hI_main.sub hI_a1
    have hI_123 : CircleIntegrable
        (fun z => (g_main z - g_a1 z) - ∑ j ∈ Finset.Icc 2 N, g_band j z) 0 R := by
      have h : (fun z => (g_main z - g_a1 z) - ∑ j ∈ Finset.Icc 2 N, g_band j z) =
          (fun z => g_main z - g_a1 z) - (fun z => ∑ j ∈ Finset.Icc 2 N, g_band j z) := by
        ext z; rfl
      exact h ▸ hI_12.sub hI_band
    rw [← hcauchy, circleIntegral.integral_congr hR_pos.le hcongr_Q₁,
      circleIntegral.integral_sub hI_123 hI_const,
      circleIntegral.integral_sub hI_12 hI_band,
      circleIntegral.integral_sub hI_main hI_a1,
      h0_a1, h0_band, h0_const, sub_zero, sub_zero, sub_zero]
  -- Extract `Q w - Q w₀` and estimate the circle integral
  have h2pi_ne : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  have hQ_sub : Q w - Q w₀ = (w - w₀) * ((2 * π * I : ℂ)⁻¹ * ∮ ζ in C(0, R), g_main ζ) := by
    have h1 := sub_smul_dslope Q w₀ w
    rw [smul_eq_mul] at h1
    change (w - w₀) * Q₁ w = Q w - Q w₀ at h1
    rw [← h1, hmain_eq, inv_mul_cancel_left₀ h2pi_ne]
  -- Pointwise kernel bound on `sphere 0 R`
  have hker_pt : ∀ ζ ∈ sphere (0 : ℂ) R,
      ‖g_main ζ‖ ≤ (400 * π * R ^ (-(1 / 2 : ℝ))) * (‖F ζ‖ / airyEnv ζ) := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = R := mem_sphere_zero_iff_norm.mp hζ
    have hdw : R / 2 ≤ ‖ζ - w‖ := by
      have htri := norm_sub_norm_le ζ w
      linarith only [htri, hζ_norm, hw_norm]
    have hdw₀ : R / 2 ≤ ‖ζ - w₀‖ := by
      have htri := norm_sub_norm_le ζ w₀
      linarith only [htri, hζ_norm, hw₀_lt_R2]
    have hinv_w : ‖(ζ - w)⁻¹‖ ≤ 2 / R := by
      rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith only [hdw, hR_pos]),
        div_mul_eq_mul_div, one_le_div hR_pos]
      linarith only [hdw]
    have hinv_w₀ : ‖(ζ - w₀)⁻¹‖ ≤ 2 / R := by
      rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith only [hdw₀, hR_pos]),
        div_mul_eq_mul_div, one_le_div hR_pos]
      linarith only [hdw₀]
    have hζ_ne_a1 : ζ ≠ (airyZero 1 : ℂ) := fun h => by
      rw [h] at hζ_norm; linarith only [ha1_lt_R, hζ_norm]
    have hζ_a1_le : ‖ζ - (airyZero 1 : ℂ)‖ ≤ 2 * R := by
      calc ‖ζ - (airyZero 1 : ℂ)‖ ≤ ‖ζ‖ + ‖(airyZero 1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ R + R := by linarith only [hζ_norm, ha1_lt_R.le]
        _ = 2 * R := by ring
    have hAi_lo : (1 / (50 * π)) * R ^ (-(1 / 2 : ℝ)) * airyEnv ζ ≤ ‖airyAiC ζ‖ ^ 2 := by
      have h1 := hgood.1 ζ hζ_norm
      have hrpow : (2 * R) ^ (-(1 / 2 : ℝ)) ≤ (1 + R) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith only [hR_pos]) (by linarith only [hR]) (by norm_num)
      have h2_lo : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), le_inv_comm₀ (by norm_num) (by positivity),
          show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num]
        have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
            show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
          norm_num
        exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
      rw [Real.mul_rpow (by norm_num) hR_pos.le] at hrpow
      have hprod : (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ)) ≤ (1 + R) ^ (-(1 / 2 : ℝ)) :=
        (mul_le_mul_of_nonneg_right h2_lo (Real.rpow_nonneg hR_pos.le _)).trans hrpow
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 1 / (25 * π)))
        (airyEnv_pos ζ).le
      linarith only [h1, hmul, show 1 / (25 * π) * (1 / 2 * R ^ (-(1 / 2 : ℝ))) * airyEnv ζ =
        1 / (50 * π) * R ^ (-(1 / 2 : ℝ)) * airyEnv ζ by ring]
    have hAi_pos : 0 < ‖airyAiC ζ‖ ^ 2 := lt_of_lt_of_le
      (mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hR_pos _)) (airyEnv_pos ζ)) hAi_lo
    have hext_inv : ‖(airyExtremal ζ)⁻¹‖ ≤ 100 * π * R ^ (3 / 2 : ℝ) / airyEnv ζ := by
      rw [airyExtremal_eq hζ_ne_a1, inv_neg, norm_neg, inv_div, norm_div, norm_pow,
        div_le_iff₀ hAi_pos]
      have h1 : ‖ζ - (airyZero 1 : ℂ)‖ ≤
          (100 * π * R ^ (3 / 2 : ℝ) / airyEnv ζ) *
            ((1 / (50 * π)) * R ^ (-(1 / 2 : ℝ)) * airyEnv ζ) := by
        have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
        have henv_ne : airyEnv ζ ≠ 0 := (airyEnv_pos ζ).ne'
        have hpow : R ^ (3 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ)) = R := by
          rw [← Real.rpow_add hR_pos]; norm_num
        have hsimp : (100 * π * R ^ (3 / 2 : ℝ) / airyEnv ζ) *
              ((1 / (50 * π)) * R ^ (-(1 / 2 : ℝ)) * airyEnv ζ) =
            2 * (R ^ (3 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ))) := by
          field_simp [hpi_ne, henv_ne]; ring
        rw [hsimp, hpow]
        exact hζ_a1_le
      exact h1.trans (mul_le_mul_of_nonneg_left hAi_lo (div_nonneg (by positivity) (airyEnv_pos ζ).le))
    dsimp only [g_main]
    rw [div_eq_mul_inv (F ζ), norm_mul, norm_mul, norm_mul]
    have hprod1 : ‖(ζ - w)⁻¹‖ * ‖(ζ - w₀)⁻¹‖ ≤ (2 / R) * (2 / R) :=
      mul_le_mul hinv_w hinv_w₀ (norm_nonneg _) (by positivity)
    have hprod2 : (‖(ζ - w)⁻¹‖ * ‖(ζ - w₀)⁻¹‖) * (‖F ζ‖ * ‖(airyExtremal ζ)⁻¹‖) ≤
        ((2 / R) * (2 / R)) * (‖F ζ‖ * (100 * π * R ^ (3 / 2 : ℝ) / airyEnv ζ)) :=
      mul_le_mul hprod1
        (mul_le_mul_of_nonneg_left hext_inv (norm_nonneg _))
        (by positivity) (by positivity)
    refine hprod2.trans (le_of_eq ?_)
    have hpow_R : R ^ (3 / 2 : ℝ) = R ^ (-(1 / 2 : ℝ)) * (R * R) := by
      have h1 : R ^ (-(1 / 2 : ℝ)) * R ^ (1 : ℝ) * R ^ (1 : ℝ) = R ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; norm_num
      rw [Real.rpow_one] at h1
      linarith only [h1]
    rw [hpow_R]
    field_simp [hR_pos.ne']
    ring
  -- Bound the circle integral via `circleMap 0 R` and periodicity `0..2π = -π..π`
  have hcirc_norm : ‖∮ ζ in C(0, R), g_main ζ‖ ≤
      (400 * π * R ^ (-(1 / 2 : ℝ))) *
        (R * ∫ θ in (-π)..π, ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)) := by
    rw [circleIntegral]
    have hle1 : ‖∫ θ in (0 : ℝ)..2 * π, deriv (circleMap 0 R) θ • g_main (circleMap 0 R θ)‖ ≤
        ∫ θ in (0 : ℝ)..2 * π, ‖deriv (circleMap 0 R) θ • g_main (circleMap 0 R θ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by positivity)
    have hcont_rhs : Continuous (fun θ : ℝ =>
        (400 * π * R ^ (-(1 / 2 : ℝ))) *
          (R * (‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)))) := by
      have hF_θ : Continuous (fun θ : ℝ => ‖F (circleMap 0 R θ)‖) :=
        (hF_an.continuousOn.comp_continuous (continuous_circleMap 0 R) fun θ =>
          sphere_subset_closedBall (circleMap_mem_sphere 0 hR_pos.le θ)).norm
      exact continuous_const.mul (continuous_const.mul
        (hF_θ.div (hcont_env.comp (continuous_circleMap 0 R)) fun _ => (airyEnv_pos _).ne'))
    have hle2 : (∫ θ in (0 : ℝ)..2 * π, ‖deriv (circleMap 0 R) θ • g_main (circleMap 0 R θ)‖) ≤
        ∫ θ in (0 : ℝ)..2 * π,
          (400 * π * R ^ (-(1 / 2 : ℝ))) *
            (R * (‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ))) := by
      refine intervalIntegral.integral_mono_on (by positivity) hI_main.out.norm
        (hcont_rhs.intervalIntegrable 0 (2 * π)) fun θ _ => ?_
      rw [smul_eq_mul, norm_mul, deriv_circleMap, norm_mul,
        norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hR_pos]
      have hpt := hker_pt (circleMap 0 R θ) (circleMap_mem_sphere 0 hR_pos.le θ)
      have hm := mul_le_mul_of_nonneg_left hpt hR_pos.le
      linarith only [hm, show R * (400 * π * R ^ (-(1 / 2 : ℝ)) *
        (‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ))) =
        400 * π * R ^ (-(1 / 2 : ℝ)) *
          (R * (‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ))) by ring]
    have hper : Function.Periodic
        (fun θ : ℝ => ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)) (2 * π) :=
      fun θ => by simp only [(periodic_circleMap 0 R) θ]
    have hshift : (∫ θ in (0 : ℝ)..2 * π, ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)) =
        ∫ θ in (-π)..π, ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ) := by
      have h := hper.intervalIntegral_add_eq 0 (-π)
      simpa [show -π + 2 * π = π by ring] using h
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hshift] at hle2
    exact hle1.trans hle2
  -- Combine all factors
  have hnorm_2pi : ‖((2 * ↑π * I : ℂ))⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  rw [hQ_sub, norm_mul, norm_mul, norm_mul, hnorm_2pi]
  have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
  have hmul1 : (2 * π)⁻¹ * ‖∮ ζ in C(0, R), g_main ζ‖ ≤
      200 * R ^ (-(1 / 2 : ℝ)) *
        (R * ∫ θ in (-π)..π, ‖F (circleMap 0 R θ)‖ / airyEnv (circleMap 0 R θ)) := by
    have hm := mul_le_mul_of_nonneg_left hcirc_norm (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)
    refine hm.trans (le_of_eq ?_)
    field_simp [hpi_ne]; ring
  have hmul2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmul1 (norm_nonneg (w - w₀))) (norm_nonneg (airyExtremal w))
  exact hmul2.trans (le_of_eq (by ring))

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.airy_mittag_leffler_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_mittag_leffler_decomp

end FormalResearch.ModularBootstrap.Rigidity
