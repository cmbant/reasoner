module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL6LowSlice
public import FormalResearch.ModularBootstrap.Spin.SpinZL6LowE
public import FormalResearch.ModularBootstrap.Spin.SpinZL6Box
public import FormalResearch.ModularBootstrap.Spin.SpinZL6CircleGen
public import FormalResearch.ModularBootstrap.Spin.SpinZL6RangeIII
public import FormalResearch.ModularBootstrap.Spin.SpinZL6ScaledFull
public import FormalResearch.ModularBootstrap.Spin.SpinZL4TipPointwise
public import FormalResearch.ModularBootstrap.Spin.SpinZL4TipNeg
public import FormalResearch.ModularBootstrap.Spin.SpinZL4Beff
public import FormalResearch.ModularBootstrap.Spin.SpinZL4PartIb
public import FormalResearch.ModularBootstrap.Spin.SpinZL4PartIc
public import FormalResearch.ModularBootstrap.Spin.SpinZEqL18a
public import FormalResearch.ModularBootstrap.Spin.SpinZSmallSpin
public import FormalResearch.ModularBootstrap.Spin.SpinZF3LowEnergy
public import FormalResearch.ModularBootstrap.Spin.SpinZSzF12Diff

/-!
# SPIN-Z Part L (L.6): the uncovered region of `L6LowSlice`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, `spinnotes:L6`, low energies.
`L6LowUncovered K₁` (`Spin/SpinZL6LowSlice`) is the slice bound on the three regions that the
covered lemmas do not reach. This module proves it, unconditionally from `SpinZEnclosures`,
and chains to `L6LowE`.

The tip row `‖tipRow a Φ N μ j Δ (b_t(κ', Δ))‖` at `(N, μ) = (6K, 3K)` is bounded in each region by
a deficit at a cut `κ_p ≥ κ'` (strict tip, `tipRow_le_of_deficit`), or by the corner bound
`spinZ_eqL18a_nm` (when `b_t ≤ r/4`), or by `plainTip_fixed` (at `κ_*`, when `b_t > r/4`):

* `κ' < 24/100` (any `Δ`): cut `κ_p = 1/4`, where `4 b_t² + 2Δ = 1/4` gives `12 C₁ ≤ -γ`.
* `κ' ≤ κ_* - 10⁻⁴`, `Δ < 5·10⁻⁵`: cut `κ_p = κ_* - 5·10⁻⁵` (`l4PartISlice_a2`).
* `Δ > 0.072`, `κ' ≤ κ_* - δ`: cut `κ_* ` (`szF12_far_le`).
* `Δ > 0.072`, `κ' > κ_* - δ`: corner if `b_t ≤ r/4`, else `plainTip_fixed` at `ρ = r/2`.

Main results: `L6LowUncovered_holds`, `L6LowE_holds`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

lemma l6u_btOf_nonneg (κ Δ : ℝ) : 0 ≤ btOf κ Δ := by
  unfold btOf; exact Real.sqrt_nonneg _

lemma l6u_btOf_sq {κ Δ : ℝ} (hΔ : Δ < κ / 2) : btOf κ Δ ^ 2 = (κ - 2 * Δ) / 4 := by
  rw [btOf_eq_sqrt hΔ, Real.sq_sqrt (by linarith)]

lemma l6u_btOf_lt {κ₁ κ₂ Δ : ℝ} (h2 : 2 * Δ < κ₁) (h12 : κ₁ < κ₂) :
    btOf κ₁ Δ < btOf κ₂ Δ := by
  rw [btOf_eq_sqrt (by linarith : Δ < κ₁ / 2), btOf_eq_sqrt (by linarith : Δ < κ₂ / 2)]
  exact Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by norm_num)) (by linarith)

lemma l6u_btOf_le {κ₁ κ₂ Δ : ℝ} (h2 : 2 * Δ < κ₁) (h12 : κ₁ ≤ κ₂) :
    btOf κ₁ Δ ≤ btOf κ₂ Δ := by
  rw [btOf_eq_sqrt (by linarith : Δ < κ₁ / 2), btOf_eq_sqrt (by linarith : Δ < κ₂ / 2)]
  exact Real.sqrt_le_sqrt (by linarith)

lemma l6u_kappaStar_le_one : kappaStar ≤ 1 := by
  have h2 : kappaStar = 4 * xiStar ^ 2 := rfl
  have h3 := xiStar_lt_three_tenths
  have h4 := xiStar_pos
  nlinarith

/-- The cut gap: `b_t(κ', Δ) < b_t(κ_p, Δ)` with `√ε₀ ≤ ξ` when `(κ_p - κ')/4 ≥ 5ε₀/8`. -/
lemma l6u_tip_gap {κp κ' Δ ε0 : ℝ} (hΔ0 : 0 ≤ Δ) (h2 : 2 * Δ < κ') (hκ : κ' < κp)
    (hκK : κp ≤ kappaStar) (hε : 0 < ε0) (hgap : 5 / 8 * ε0 ≤ (κp - κ') / 4) :
    btOf κ' Δ < btOf κp Δ ∧ √ε0 ≤ xiChart (btOf κp Δ) (btOf κ' Δ) := by
  have hlt : btOf κ' Δ < btOf κp Δ := l6u_btOf_lt h2 hκ
  refine ⟨hlt, ?_⟩
  have hsq1 : btOf κp Δ ^ 2 = (κp - 2 * Δ) / 4 := l6u_btOf_sq (by linarith)
  have hsq2 : btOf κ' Δ ^ 2 = (κ' - 2 * Δ) / 4 := l6u_btOf_sq (by linarith)
  have h2' : kappaStar = 4 * xiStar ^ 2 := rfl
  have hbtx : btOf κp Δ ≤ xiStar := by
    have hsq : btOf κp Δ ^ 2 ≤ xiStar ^ 2 := by rw [hsq1]; linarith
    exact (pow_le_pow_iff_left₀ (l6u_btOf_nonneg _ _) xiStar_pos.le (by norm_num)).1 hsq
  have hgap' : 5 / 8 * ε0 ≤ btOf κp Δ ^ 2 - btOf κ' Δ ^ 2 := by rw [hsq1, hsq2]; linarith
  have hξ := eqL25_xi_lower (l6u_btOf_nonneg _ _) (l6u_btOf_nonneg _ _) (hlt.le.trans hbtx) hε.le
    hgap'
  have h5 : (2 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  have hπ5 : 1 ≤ π * √5 / 4 := by
    have : 6 ≤ π * √5 := by nlinarith [Real.pi_gt_three]
    linarith
  exact le_trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hπ5) hξ

/-- Monotonicity of the uniform tip bound in the constant and the rate. -/
lemma l6u_mono {a C0 C1 c0 c1 X T : ℝ} (ha : 0 < a) (hC0 : 0 ≤ C0) (hCC : C0 ≤ C1)
    (hX : 0 ≤ X) (hc : c1 ≤ c0) (hT : T ≤ C0 * X * Real.exp (-(c0 * a))) :
    T ≤ C1 * X * Real.exp (-(c1 * a)) := by
  refine hT.trans ?_
  apply mul_le_mul (mul_le_mul_of_nonneg_right hCC hX) _ (Real.exp_nonneg _)
    (mul_nonneg (le_trans hC0 hCC) hX)
  apply Real.exp_le_exp.2
  have := mul_le_mul_of_nonneg_right hc ha.le
  linarith

lemma l6u_Xnn {a : ℝ} (ha : 1 ≤ a) (N μ : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ (N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) * M :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
    (Real.log_nonneg (by linarith))) hM

/-- The `(6K, 3K)` weight is at most `216 a⁶ M` for `K ≤ a`, `a ≥ 100`. -/
lemma l6u_X_bound {a : ℝ} (ha : 100 ≤ a) (K : ℕ) (hKa : (K : ℝ) ≤ a) {M : ℝ} (hM : 0 ≤ M) :
    ((6 * K : ℕ) : ℝ) ^ 2 * ((3 * K : ℕ) : ℝ) * a ^ 2 * Real.log (2 + a) * M ≤
      216 * a ^ 6 * M := by
  push_cast
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have ha0 : 0 ≤ a := by linarith
  have h1 : (6 * (K : ℝ)) ^ 2 * (3 * (K : ℝ)) ≤ 108 * a ^ 3 := by
    have e : (6 * (K : ℝ)) ^ 2 * (3 * (K : ℝ)) = 108 * (K : ℝ) ^ 3 := by ring
    rw [e]
    have := pow_le_pow_left₀ hK0 hKa 3
    linarith
  have h2 : Real.log (2 + a) ≤ 2 * a := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 + a)
    linarith
  have hlog0 : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  have hA : (6 * (K : ℝ)) ^ 2 * (3 * (K : ℝ)) * a ^ 2 * Real.log (2 + a) ≤
      108 * a ^ 3 * a ^ 2 * (2 * a) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h1 (sq_nonneg a)) h2 hlog0
      (by positivity)
  calc (6 * (K : ℝ)) ^ 2 * (3 * (K : ℝ)) * a ^ 2 * Real.log (2 + a) * M
      ≤ 108 * a ^ 3 * a ^ 2 * (2 * a) * M := mul_le_mul_of_nonneg_right hA hM
    _ = 216 * a ^ 6 * M := by ring

/-- The final step: a tip bound `C₀ X e^{-c₀ a}` with `c ≤ c₀`, `X ≤ 216 a⁶ M` and
`a⁶ e^{-ca} ≤ a^{-23}` gives the `L6LowUncovered`-shape bound. -/
lemma l6u_finish {a C' c c0 C0 X M T : ℝ} (ha0 : 0 < a) (hcc : c ≤ c0) (hC0 : 0 ≤ C0)
    (hCC : C0 ≤ C') (hX0 : 0 ≤ X) (hXb : X ≤ 216 * a ^ 6 * M) (hM : 0 ≤ M)
    (htail : a ^ 6 * Real.exp (-(c * a)) ≤ (a ^ 23)⁻¹)
    (hT : T ≤ C0 * X * Real.exp (-(c0 * a))) : T ≤ 216 * C' * (a ^ 23)⁻¹ * M := by
  have hC'0 : 0 ≤ C' := le_trans hC0 hCC
  have hmono : C0 * X * Real.exp (-(c0 * a)) ≤ C' * X * Real.exp (-(c * a)) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hCC hX0) _ (Real.exp_nonneg _)
      (mul_nonneg hC'0 hX0)
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_right hcc ha0.le
    linarith
  calc T ≤ C0 * X * Real.exp (-(c0 * a)) := hT
    _ ≤ C' * X * Real.exp (-(c * a)) := hmono
    _ ≤ C' * (216 * a ^ 6 * M) * Real.exp (-(c * a)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXb hC'0) (Real.exp_nonneg _)
    _ = 216 * C' * M * (a ^ 6 * Real.exp (-(c * a))) := by ring
    _ ≤ 216 * C' * M * (a ^ 23)⁻¹ :=
        mul_le_mul_of_nonneg_left htail (mul_nonneg (mul_nonneg (by norm_num) hC'0) hM)
    _ = 216 * C' * (a ^ 23)⁻¹ * M := by ring

/-- **Corner.** For `b ≤ r/4` (the tip near the branch point), the `(N, M)` tip row is bounded by
`spinZ_eqL18a_nm` (the `ν̃_V` corner bound, `Δ ≤ 1`). -/
lemma l6u_corner : ∃ r c C : ℝ, 0 < r ∧ 0 < c ∧ 0 < C ∧
    ∀ {a : ℝ} {N M j : ℕ} {Φ : ℝ × ℝ → ℝ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ M →
      (N + M : ℝ) ≤ a → (j : ℝ) / (2 * a) ≤ 1 → SpinTestClass a Φ → ∀ {b : ℝ}, 0 ≤ b →
      b ≤ r / 4 →
      ‖tipRow a Φ N M j ((j : ℝ) / (2 * a)) (b : ℂ)‖ ≤
        C * ((N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * Real.log (2 + a) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (-(c * a)) := by
  obtain ⟨r, c, C, hr, hc, hC, hnm⟩ := spinZ_eqL18a_nm 1 zero_le_one
  refine ⟨r, c, C, hr, hc, hC, ?_⟩
  intro a N M j Φ ha hN6 hN1 hM1 hNM hΔ1 hΦ b hb0 hbr
  have hΔ0 : 0 ≤ (j : ℝ) / (2 * a) := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have habs : |b| ≤ r / 4 := by rw [abs_of_nonneg hb0]; exact hbr
  have h := hnm ha hN6 hN1 hM1 hNM hΔ1 hΦ habs
  rw [norm_tipRow, spinLC_ofReal hΔ0 hb0]
  rw [neg_mul] at h
  have hlog := log_two_add_ge_one ha
  have hI : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have hYlog : (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) ≤
      (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * Real.log (2 + a) *
        ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
    have hY0 : 0 ≤ (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)) hI
    calc (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)
        = ((N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * 1 := by
          ring
      _ ≤ ((N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
            Real.log (2 + a) := mul_le_mul_of_nonneg_left hlog hY0
      _ = _ := by ring
  refine le_trans h ?_
  have e1 : C * (N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * Real.exp (-(c * a)) *
      ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) =
      C * ((N : ℝ) ^ 2 * (M : ℝ) * a ^ 2 * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
        Real.exp (-(c * a)) := by ring
  rw [e1]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  exact mul_le_mul_of_nonneg_left hYlog hC.le

/-- **Region `κ' < 24/100`** (any `Δ`): deficit at the cut `κ_p = 1/4`, where
`4 b_t² + 2Δ = 1/4` and `szC1_low_energy_neg` gives `12 C₁ ≤ -γ` for every `Δ ≥ 0`. -/
lemma l6u_tip_low : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {κ' : ℝ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      ((N : ℝ) + μ) ≤ a → SpinTestClass a Φ → 2 * ((j : ℝ) / (2 * a)) < κ' → κ' < 24 / 100 →
      ‖tipRow a Φ N μ j ((j : ℝ) / (2 * a)) ((btOf κ' ((j : ℝ) / (2 * a)) : ℝ) : ℂ)‖ ≤
        C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (-(c * a)) := by
  obtain ⟨C0, P0, hC0, hP0, hdefl⟩ := tipRow_le_of_deficit
  have hA12 : aOfBt (1 / 20) ≤ 1 := by
    have h1 := aOfBt_mono_of_le (by norm_num : (0 : ℝ) ≤ 1 / 20)
      (le_trans (by norm_num : (1 / 20 : ℝ) ≤ 1 / 4) quarter_le_xiStar)
    have h2 : aOfBt xiStar = 1 := by unfold aOfBt; rw [sinh_pi_mul_xiStar]; norm_num
    linarith
  have hγpos : 0 < -(12 * (2 / (3 * π) * Real.log (5 / (3 * Real.sqrt 3)))) := by
    have := (szC1_low_energy_neg (bt := 1 / 4) (Δ := 0) (by norm_num) le_rfl (by norm_num)).2
    linarith
  obtain ⟨ξ0, c0, hξ0, hξ01, hc0, htip⟩ := tip_deficit_uniform (A₁ := aOfBt (1 / 20)) (A₂ := 1)
    (Δ₂ := 3 / 25) (γ := -(12 * (2 / (3 * π) * Real.log (5 / (3 * Real.sqrt 3)))))
    (aOfBt_pos (bt := 1 / 20) (by norm_num)) hA12 (by norm_num) hγpos
  have hε0pos : (0 : ℝ) < 1 / 250 := by norm_num
  have hsq : 0 < √(1 / 250 : ℝ) := Real.sqrt_pos.2 hε0pos
  refine ⟨C0 * (1 + (√(1 / 250 : ℝ))⁻¹) ^ P0, c0 * min (√(1 / 250 : ℝ)) ξ0,
    by positivity, mul_pos hc0 (lt_min hsq hξ0), ?_⟩
  intro a N μ j Φ κ' ha h6 hN1 hμ hNμ hΦ h2 hκ'
  have ha0 : 0 < a := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, (j : ℝ) / (2 * a) = Δ := ⟨_, rfl⟩
  rw [hΔ] at h2 ⊢
  have hΔ0 : 0 ≤ Δ := by rw [← hΔ]; exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hΔ1 : Δ ≤ 3 / 25 := by linarith
  have hbt_sq : btOf (1 / 4) Δ ^ 2 = (1 / 4 - 2 * Δ) / 4 := l6u_btOf_sq (by linarith)
  have hbt_nn : 0 ≤ btOf (1 / 4) Δ := l6u_btOf_nonneg _ _
  have hbt_lb : 1 / 20 ≤ btOf (1 / 4) Δ := by nlinarith
  have hbt_pos : 0 < btOf (1 / 4) Δ := by linarith
  have hbt_x : btOf (1 / 4) Δ ≤ xiStar := by
    have : btOf (1 / 4) Δ ≤ 1 / 4 := by nlinarith
    linarith [quarter_le_xiStar]
  have hA1 : aOfBt (1 / 20) ≤ aOfBt (btOf (1 / 4) Δ) := aOfBt_mono_of_le (by norm_num) hbt_lb
  have hA2 : aOfBt (btOf (1 / 4) Δ) ≤ 1 := by
    have h1 := aOfBt_mono_of_le hbt_nn hbt_x
    have h2' : aOfBt xiStar = 1 := by unfold aOfBt; rw [sinh_pi_mul_xiStar]; norm_num
    linarith
  have hlow : 4 * btOf (1 / 4) Δ ^ 2 + 2 * Δ ≤ 1 / 4 := by rw [hbt_sq]; linarith
  have hszC : 12 * szC1 (btOf (1 / 4) Δ) Δ ≤
      -(-(12 * (2 / (3 * π) * Real.log (5 / (3 * Real.sqrt 3))))) := by
    have := (szC1_low_energy_neg hbt_pos hΔ0 hlow).1
    linarith
  have hb0 : 0 ≤ btOf κ' Δ := l6u_btOf_nonneg _ _
  obtain ⟨hlt, hξ⟩ := l6u_tip_gap (κp := 1 / 4) hΔ0 h2 (by linarith) quarter_le_kappaStar hε0pos
    (by linarith)
  have hdeficit := htip (bt := btOf (1 / 4) Δ) (Δ := Δ) hbt_pos hA1 hA2 hΔ0 hΔ1 hszC
    (b := btOf κ' Δ) hb0 hlt
  have hbound := hdefl (a := a) (ε0 := 1 / 250) (κ := 1 / 4) (θ := c0) (ξ₀ := ξ0) (N := N)
    (μ := μ) (j := j) (Φ := Φ) (Δ := Δ) (b := btOf κ' Δ) ha hε0pos quarter_le_kappaStar hc0.le
    h6 hN1 hμ hNμ hΦ hΔ (by linarith) (by linarith) hb0 hlt hξ hdeficit
  rw [show -(a * c0 * min (√(1 / 250 : ℝ)) ξ0) = -(c0 * min (√(1 / 250 : ℝ)) ξ0 * a) by ring]
    at hbound
  exact hbound

/-- **Region `κ' ≤ κ_* - 10⁻⁴`, `Δ < 5·10⁻⁵`**: deficit at the cut `κ_p = κ_* - 5·10⁻⁵`
(as in `l4PartISlice_a2`), with `12 C₁ ≤ -10⁻⁴` from `szF12_small_spin`. -/
lemma l6u_tip_mid (Ez : SpinZEnclosures) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {κ' : ℝ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      ((N : ℝ) + μ) ≤ a → SpinTestClass a Φ → 2 * ((j : ℝ) / (2 * a)) < κ' →
      κ' ≤ kappaStar - 1 / 10000 → (j : ℝ) / (2 * a) < 1 / 20000 →
      ‖tipRow a Φ N μ j ((j : ℝ) / (2 * a)) ((btOf κ' ((j : ℝ) / (2 * a)) : ℝ) : ℂ)‖ ≤
        C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (-(c * a)) := by
  obtain ⟨C0, P0, hC0, hP0, hdefl⟩ := tipRow_le_of_deficit
  set κp : ℝ := kappaStar - 5 / 100000 with hκp
  set ε0 : ℝ := 2 / 100000 with hε0
  have hκpI : κp ∈ Icc (kappaStar - 1 / 10000) kappaStar :=
    ⟨by rw [hκp]; linarith, by rw [hκp]; linarith⟩
  obtain ⟨ξ₀, θ, hξ₀, hξ₀1, hθ, htip⟩ := tip_deficit_uniform (A₁ := 1 / 9) (A₂ := 1)
    (Δ₂ := 1 / 20000) (γ := 1 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hε0pos : 0 < ε0 := by rw [hε0]; norm_num
  have hsqε : 0 < √ε0 := Real.sqrt_pos.2 hε0pos
  have hdef : ∀ {Δ b : ℝ}, Δ ≤ 1 / 20000 → 0 ≤ Δ → 2 * Δ < κp → 0 ≤ b → b < btOf κp Δ →
      12 * (uOrig (btOf κp Δ) Δ (b : ℂ) + spinL Δ b) ≤ -θ * min (xiChart (btOf κp Δ) b) ξ₀ := by
    intro Δ b hΔS' hΔ0 hΔκ hb0 hb
    obtain ⟨hbt0, hbtx, hsq1, hsq⟩ := btOf_facts hκpI.1 hκpI.2 hΔ0 hΔS'
    have hbt19 : 1 / 9 ≤ btOf κp Δ := by
      by_contra h
      rw [not_le] at h
      nlinarith
    have hA1 : 1 / 9 ≤ aOfBt (btOf κp Δ) := aOfBt_ge_ninth hbt19
    have hA2 : aOfBt (btOf κp Δ) ≤ 1 := by
      have hsb : Real.sinh (π * btOf κp Δ) ≤ 1 := by
        rw [← sinh_pi_mul_xiStar]
        exact Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hbtx Real.pi_pos.le)
      have hs0 : 0 ≤ Real.sinh (π * btOf κp Δ) := Real.sinh_nonneg_iff.mpr (by positivity)
      unfold aOfBt
      nlinarith
    have hc1 : 12 * szC1 (btOf κp Δ) Δ ≤ -(1 / 10000) := by
      have h := szF12_small_spin Ez.k4a_quad (δ := 5 / 100000) (Δ := Δ) (by norm_num)
        (by norm_num) hΔ0 hΔS'
      have h5 := szD0_le_five
      have h6 := mul_le_mul_of_nonneg_right h5 hΔ0
      unfold szF12 at h
      rw [← hκp] at h
      nlinarith [sq_nonneg Δ]
    exact htip hbt0 hA1 hA2 hΔ0 hΔS' hc1 hb0 hb
  refine ⟨C0 * (1 + (√ε0)⁻¹) ^ P0, θ * min (√ε0) ξ₀, by positivity, mul_pos hθ (lt_min hsqε hξ₀),
    ?_⟩
  intro a N μ j Φ κ' ha h6 hN1 hμ hNμ hΦ h2 hκ' hΔS
  have ha0 : 0 < a := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, (j : ℝ) / (2 * a) = Δ := ⟨_, rfl⟩
  rw [hΔ] at h2 hΔS ⊢
  have hΔ0 : 0 ≤ Δ := by rw [← hΔ]; exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hΔ1 : Δ ≤ 1 := by linarith
  have hκpΔ : 2 * Δ < κp := by rw [hκp]; linarith
  obtain ⟨hlt, hξ⟩ := l6u_tip_gap (κp := κp) hΔ0 h2 (by rw [hκp]; linarith)
    (by rw [hκp]; linarith) hε0pos (by rw [hε0, hκp]; linarith)
  have hdeficit := hdef hΔS.le hΔ0 hκpΔ (l6u_btOf_nonneg _ _) hlt
  have hbound := hdefl (a := a) (ε0 := ε0) (κ := κp) (θ := θ) (ξ₀ := ξ₀) (N := N) (μ := μ)
    (j := j) (Φ := Φ) (Δ := Δ) (b := btOf κ' Δ) ha hε0pos (by rw [hκp]; linarith) hθ.le h6 hN1
    hμ hNμ hΦ hΔ hΔ1 hκpΔ (l6u_btOf_nonneg _ _) hlt hξ hdeficit
  rw [show -(a * θ * min (√ε0) ξ₀) = -(θ * min (√ε0) ξ₀ * a) by ring] at hbound
  exact hbound

/-- **Region `Δ > 72/1000`, `κ' ≤ κ_* - δ`**: deficit at `κ_*`, from `szF12_far_le`
(`12 C₁(b_t(κ_*, Δ), Δ) ≤ -5·10⁻³`), with gap `(κ_* - κ')/4 ≥ δ/4`. -/
lemma l6u_tip_far (Ez : SpinZEnclosures) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {κ' : ℝ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ →
        ((N : ℝ) + μ) ≤ a → SpinTestClass a Φ → 2 * ((j : ℝ) / (2 * a)) < κ' →
        κ' ≤ kappaStar - δ → 72 / 1000 < (j : ℝ) / (2 * a) →
        ‖tipRow a Φ N μ j ((j : ℝ) / (2 * a)) ((btOf κ' ((j : ℝ) / (2 * a)) : ℝ) : ℂ)‖ ≤
          C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
            ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (-(c * a)) := by
  obtain ⟨C0, P0, hC0, hP0, hdefl⟩ := tipRow_le_of_deficit
  have hA_pos : 0 < aOfBt (δ / 4) := aOfBt_pos (by linarith)
  have hA12 : aOfBt (δ / 4) ≤ 1 := by
    have h1 := aOfBt_mono_of_le (by linarith : (0 : ℝ) ≤ δ / 4)
      (by linarith [quarter_le_xiStar] : δ / 4 ≤ xiStar)
    have h2 : aOfBt xiStar = 1 := by unfold aOfBt; rw [sinh_pi_mul_xiStar]; norm_num
    linarith
  have hΔ₂ : (0 : ℝ) ≤ kappaStar / 2 := by linarith [quarter_le_kappaStar]
  obtain ⟨ξ₃, c3, hξ₃, hξ₃1, hc3, htip3⟩ := tip_deficit_uniform (A₁ := aOfBt (δ / 4)) (A₂ := 1)
    (Δ₂ := kappaStar / 2) (γ := 5 / 1000) hA_pos hA12 hΔ₂ (by norm_num)
  have hε0pos : 0 < 2 * δ / 5 := by positivity
  have hsq : 0 < √(2 * δ / 5) := Real.sqrt_pos.2 hε0pos
  refine ⟨C0 * (1 + (√(2 * δ / 5))⁻¹) ^ P0, c3 * min (√(2 * δ / 5)) ξ₃,
    by positivity, mul_pos hc3 (lt_min hsq hξ₃), ?_⟩
  intro a N μ j Φ κ' ha h6 hN1 hμ hNμ hΦ h2 hκ hΔ72
  have ha0 : 0 < a := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, (j : ℝ) / (2 * a) = Δ := ⟨_, rfl⟩
  rw [hΔ] at h2 hΔ72 ⊢
  have hΔ0 : 0 ≤ Δ := by rw [← hΔ]; exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hΔκ : Δ < kappaStar / 2 := by linarith
  have hΔ2 : Δ ≤ kappaStar / 2 := hΔκ.le
  have hΔ1 : Δ ≤ 1 := by linarith [l6u_kappaStar_le_one]
  have hκ_lt : κ' < kappaStar := by linarith
  have hsqstar : btOf kappaStar Δ ^ 2 = (kappaStar - 2 * Δ) / 4 := l6u_btOf_sq hΔκ
  have hbt_lb : δ / 4 ≤ btOf kappaStar Δ := by
    have hsq_lb : δ / 4 ≤ btOf kappaStar Δ ^ 2 := by rw [hsqstar]; linarith
    have h1 : (δ / 4) ^ 2 ≤ btOf kappaStar Δ ^ 2 := le_trans (by nlinarith) hsq_lb
    exact (pow_le_pow_iff_left₀ (by linarith) (l6u_btOf_nonneg _ _) (by norm_num)).1 h1
  have hbt_pos : 0 < btOf kappaStar Δ := by linarith
  have hbt_x : btOf kappaStar Δ ≤ xiStar := by
    have h2' : kappaStar = 4 * xiStar ^ 2 := rfl
    have hsq : btOf kappaStar Δ ^ 2 ≤ xiStar ^ 2 := by rw [hsqstar]; linarith
    exact (pow_le_pow_iff_left₀ (l6u_btOf_nonneg _ _) xiStar_pos.le (by norm_num)).1 hsq
  have hA1 : aOfBt (δ / 4) ≤ aOfBt (btOf kappaStar Δ) :=
    aOfBt_mono_of_le (by linarith) hbt_lb
  have hA2 : aOfBt (btOf kappaStar Δ) ≤ 1 := by
    have h1 := aOfBt_mono_of_le (l6u_btOf_nonneg _ _) hbt_x
    have h2' : aOfBt xiStar = 1 := by unfold aOfBt; rw [sinh_pi_mul_xiStar]; norm_num
    linarith
  have hfar : 12 * szC1 (btOf kappaStar Δ) Δ ≤ -(5 / 1000) := by
    have h := szF12_far_le Ez (κ := kappaStar) (Δ := Δ) ⟨by linarith, le_rfl⟩
      (by linarith) hΔκ
    unfold szF12 at h
    exact h
  obtain ⟨hlt, hξ⟩ := l6u_tip_gap (κp := kappaStar) hΔ0 h2 hκ_lt le_rfl hε0pos (by linarith)
  have hdeficit := htip3 (bt := btOf kappaStar Δ) (Δ := Δ) hbt_pos hA1 hA2 hΔ0 hΔ2 hfar
    (b := btOf κ' Δ) (l6u_btOf_nonneg _ _) hlt
  have hbound := hdefl (a := a) (ε0 := 2 * δ / 5) (κ := kappaStar) (θ := c3) (ξ₀ := ξ₃) (N := N)
    (μ := μ) (j := j) (Φ := Φ) (Δ := Δ) (b := btOf κ' Δ) ha hε0pos le_rfl hc3.le h6 hN1 hμ hNμ
    hΦ hΔ hΔ1 (by linarith) (l6u_btOf_nonneg _ _) hlt hξ hdeficit
  rw [show -(a * c3 * min (√(2 * δ / 5)) ξ₃) = -(c3 * min (√(2 * δ / 5)) ξ₃ * a) by ring]
    at hbound
  exact hbound

/-- **Region `Δ > 72/1000`, `κ' ≤ κ_*`**, combining the far deficit (`l6u_tip_far`), the
corner (`b_t ≤ r/4`), and `plainTip_fixed` (`b_t > r/4`, with `κ' > κ_* - δ`). -/
lemma l6u_tip_high (Ez : SpinZEnclosures) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {a : ℝ} {N μ j : ℕ} {Φ : ℝ × ℝ → ℝ} {κ' : ℝ}, 100 ≤ a → 6 ∣ N → 1 ≤ N → 1 ≤ μ →
      ((N : ℝ) + μ) ≤ a → SpinTestClass a Φ → 2 * ((j : ℝ) / (2 * a)) < κ' →
      κ' ≤ kappaStar → 72 / 1000 < (j : ℝ) / (2 * a) →
      ‖tipRow a Φ N μ j ((j : ℝ) / (2 * a)) ((btOf κ' ((j : ℝ) / (2 * a)) : ℝ) : ℂ)‖ ≤
        C * ((N : ℝ) ^ 2 * (μ : ℝ) * a ^ 2 * Real.log (2 + a) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * Real.exp (-(c * a)) := by
  obtain ⟨r, cK, CK, hr, hcK, hCK, hcor⟩ := l6u_corner
  obtain ⟨R, cP, CP, hR, hcP, hCP, hpl⟩ := plainTip_fixed Ez (ρ := r / 2) (by positivity)
  set δ : ℝ := min (R * r / 2) (1 / 10) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 10 := min_le_right _ _
  have hδR : δ ≤ R * r / 2 := min_le_left _ _
  obtain ⟨C3, c3, hC3, hc3, hfar⟩ := l6u_tip_far Ez hδ hδ1
  refine ⟨C3 + CP + CK, min c3 (min cP cK), by linarith, lt_min hc3 (lt_min hcP hcK), ?_⟩
  intro a N μ j Φ κ' ha h6 hN1 hμ hNμ hΦ h2 hκ hΔ72
  have ha0 : 0 < a := by linarith
  have hI : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have hX := l6u_Xnn (by linarith : (1 : ℝ) ≤ a) N μ hI
  have hΔ0 : 0 ≤ (j : ℝ) / (2 * a) := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hΔ1 : (j : ℝ) / (2 * a) ≤ 1 := by linarith [l6u_kappaStar_le_one]
  by_cases hF : κ' ≤ kappaStar - δ
  · exact l6u_mono ha0 hC3.le (by linarith) hX (min_le_left _ _)
      (hfar ha h6 hN1 hμ hNμ hΦ h2 hF hΔ72)
  rw [not_le] at hF
  by_cases hcase : btOf κ' ((j : ℝ) / (2 * a)) ≤ r / 4
  · exact l6u_mono ha0 hCK.le (by linarith) hX ((min_le_right _ _).trans (min_le_right _ _))
      (hcor ha h6 hN1 hμ hNμ hΔ1 hΦ (l6u_btOf_nonneg _ _) hcase)
  rw [not_le] at hcase
  have hb_le : btOf κ' ((j : ℝ) / (2 * a)) ≤ btOf kappaStar ((j : ℝ) / (2 * a)) :=
    l6u_btOf_le h2 hκ
  have hsq1 : btOf kappaStar ((j : ℝ) / (2 * a)) ^ 2 = (kappaStar - 2 * ((j : ℝ) / (2 * a))) / 4 :=
    l6u_btOf_sq (by linarith)
  have hsq2 : btOf κ' ((j : ℝ) / (2 * a)) ^ 2 = (κ' - 2 * ((j : ℝ) / (2 * a))) / 4 :=
    l6u_btOf_sq (by linarith)
  have hprod : (btOf kappaStar ((j : ℝ) / (2 * a)) - btOf κ' ((j : ℝ) / (2 * a))) *
      (btOf kappaStar ((j : ℝ) / (2 * a)) + btOf κ' ((j : ℝ) / (2 * a))) =
      (kappaStar - κ') / 4 := by
    have e : (btOf kappaStar ((j : ℝ) / (2 * a)) - btOf κ' ((j : ℝ) / (2 * a))) *
        (btOf kappaStar ((j : ℝ) / (2 * a)) + btOf κ' ((j : ℝ) / (2 * a))) =
        btOf kappaStar ((j : ℝ) / (2 * a)) ^ 2 - btOf κ' ((j : ℝ) / (2 * a)) ^ 2 := by ring
    rw [e, hsq1, hsq2]; ring
  -- plain case: `b_t > r/4`
  have hbt_ge : r / 4 ≤ btOf kappaStar ((j : ℝ) / (2 * a)) := by linarith
  have hdist : ‖((btOf κ' ((j : ℝ) / (2 * a)) : ℝ) : ℂ) -
      ((btOf kappaStar ((j : ℝ) / (2 * a)) : ℝ) : ℂ)‖ ≤ R / 4 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hd0 : 0 ≤ btOf kappaStar ((j : ℝ) / (2 * a)) - btOf κ' ((j : ℝ) / (2 * a)) := by
      linarith
    have hs : r / 2 ≤ btOf kappaStar ((j : ℝ) / (2 * a)) + btOf κ' ((j : ℝ) / (2 * a)) := by
      linarith
    have hdlt : (btOf kappaStar ((j : ℝ) / (2 * a)) - btOf κ' ((j : ℝ) / (2 * a))) * (r / 2) ≤
        (btOf kappaStar ((j : ℝ) / (2 * a)) - btOf κ' ((j : ℝ) / (2 * a))) *
          (btOf kappaStar ((j : ℝ) / (2 * a)) + btOf κ' ((j : ℝ) / (2 * a))) :=
      mul_le_mul_of_nonneg_left hs hd0
    rw [hprod] at hdlt
    have hκδ : kappaStar - κ' < δ := by linarith
    have hkey : (btOf kappaStar ((j : ℝ) / (2 * a)) - btOf κ' ((j : ℝ) / (2 * a))) * (r / 2) <
        R * r / 8 := by linarith
    have hbd : btOf kappaStar ((j : ℝ) / (2 * a)) - btOf κ' ((j : ℝ) / (2 * a)) ≤ R / 4 := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [mul_lt_mul_of_pos_right hcon (by linarith : (0 : ℝ) < r / 2)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hρ : r / 2 / 2 ≤ btOf kappaStar ((j : ℝ) / (2 * a)) := by linarith
  have hpl' := hpl ha h6 hN1 hμ hNμ hΦ (by linarith) hΔ1 hρ (b' := ((btOf κ' ((j : ℝ) / (2 * a)) : ℝ) : ℂ))
    hdist
  exact l6u_mono ha0 hCP.le (by linarith) hX ((min_le_right _ _).trans (min_le_left _ _)) hpl'

/-- **`L6LowUncovered K₁`**: the slice bound on the three uncovered regions, for every `K₁ ≥ 0`. -/
theorem L6LowUncovered_holds (Ez : SpinZEnclosures) (K1 : ℝ) (hK1 : 0 ≤ K1) :
    L6LowUncovered K1 := by
  obtain ⟨C1, c1, hC1, hc1, T1⟩ := l6u_tip_low
  obtain ⟨C2, c2, hC2, hc2, T2⟩ := l6u_tip_mid Ez
  obtain ⟨C3, c3, hC3, hc3, T3⟩ := l6u_tip_high Ez
  have hcpos : 0 < min c1 (min c2 c3) := lt_min hc1 (lt_min hc2 hc3)
  obtain ⟨a1, ha1, hK⟩ := l6_eventually_K
  obtain ⟨a2, ha2, hexp⟩ := l6_exp_pow_le 29 hcpos
  refine ⟨max (max a1 a2) 100, 216 * (C1 + C2 + C3), by linarith,
    le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro a ha Φ hΦ J x hJE hEl hU
  have ha100 : (100 : ℝ) ≤ a := le_trans (le_max_right _ 100) ha
  have ha1' : a1 ≤ a := le_trans (le_trans (le_max_left a1 a2) (le_max_left _ 100)) ha
  have ha2' : a2 ≤ a := le_trans (le_trans (le_max_right a1 a2) (le_max_left _ 100)) ha
  have ha0 : 0 < a := by linarith
  obtain ⟨hK1N, hK9⟩ := hK a ha1'
  have hKa : (nuTildeK a : ℝ) ≤ a := by linarith
  have h6 : 6 ∣ 6 * nuTildeK a := dvd_mul_right 6 _
  have hN1 : 1 ≤ 6 * nuTildeK a := by omega
  have hμ1 : 1 ≤ 3 * nuTildeK a := by omega
  have hNμ : ((6 * nuTildeK a : ℕ) : ℝ) + ((3 * nuTildeK a : ℕ) : ℝ) ≤ a := by
    push_cast; linarith
  have hJa : ((J.natAbs : ℕ) : ℝ) = |(J : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h2Δ : 2 * ((J.natAbs : ℝ) / (2 * a)) < x / a := by
    have e : 2 * ((J.natAbs : ℝ) / (2 * a)) = |(J : ℝ)| / a := by
      rw [hJa]; field_simp
    rw [e]
    exact div_lt_div_of_pos_right hJE ha0
  rw [l6_slice_tip_eq ha0 hΦ (6 * nuTildeK a) (3 * nuTildeK a) hJE]
  have hM : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  have hXb := l6u_X_bound ha100 (nuTildeK a) hKa hM
  have hX0 := l6u_Xnn (by linarith : (1 : ℝ) ≤ a) (6 * nuTildeK a) (3 * nuTildeK a) hM
  have htail : a ^ 6 * Real.exp (-(min c1 (min c2 c3) * a)) ≤ (a ^ 23)⁻¹ := by
    have h29 := hexp a ha2'
    rw [neg_mul] at h29
    have hpos : 0 < a ^ 23 := by positivity
    rw [inv_eq_one_div, le_div_iff₀ hpos]
    calc a ^ 6 * Real.exp (-(min c1 (min c2 c3) * a)) * a ^ 23
        = a ^ 29 * Real.exp (-(min c1 (min c2 c3) * a)) := by ring
      _ ≤ 1 := h29
  rcases hU with hA | ⟨hB, hC⟩ | hD
  · have hκ : x / a < 24 / 100 := by
      rw [div_lt_iff₀ ha0]
      have e : kLo = 24 / 100 := rfl
      rw [e] at hA
      linarith
    exact l6u_finish ha0 (min_le_left _ _) hC1.le (by linarith) hX0 hXb hM htail
      (T1 (a := a) (N := 6 * nuTildeK a) (μ := 3 * nuTildeK a) (j := J.natAbs) (Φ := Φ)
        ha100 h6 hN1 hμ1 hNμ hΦ h2Δ hκ)
  · have hκ : x / a ≤ kappaStar - 1 / 10000 := by
      rw [div_le_iff₀ ha0]
      have e : (kappaStar - 1 / 10000) * a = kappaStar * a - a / 10000 := by ring
      rw [e]
      linarith
    exact l6u_finish ha0 ((min_le_right _ _).trans (min_le_left _ _)) hC2.le (by linarith) hX0
      hXb hM htail
      (T2 (a := a) (N := 6 * nuTildeK a) (μ := 3 * nuTildeK a) (j := J.natAbs) (Φ := Φ)
        ha100 h6 hN1 hμ1 hNμ hΦ h2Δ hκ hC)
  · have hκ : x / a ≤ kappaStar := by
      have hxk : x ≤ kappaStar * a := by
        rcases lt_max_iff.1 hEl with h | h
        · have := l6Low_le_kappa hK1 (by linarith : (1 : ℝ) ≤ a)
          linarith
        · have hκa : (3 / 10 : ℝ) * a ≤ kappaStar * a :=
            mul_le_mul_of_nonneg_right kappaStar_gt_three_tenths.le ha0.le
          linarith
      rw [div_le_iff₀ ha0]
      linarith
    exact l6u_finish ha0 ((min_le_right _ _).trans (min_le_right _ _)) hC3.le (by linarith) hX0
      hXb hM htail
      (T3 (a := a) (N := 6 * nuTildeK a) (μ := 3 * nuTildeK a) (j := J.natAbs) (Φ := Φ)
        ha100 h6 hN1 hμ1 hNμ hΦ h2Δ hκ hD)

/-- **`L6LowE` from the covered and uncovered slice bounds.** For all large `K₁`, the low-energy
integral bound `L6LowE K₁` holds (`L6LowSlice_of_uncovered` + `L6LowUncovered_holds` +
`L6LowE_of_slice`). -/
theorem L6LowE_holds (Ez : SpinZEnclosures) :
    ∃ K0 : ℝ, 0 < K0 ∧ ∀ K1 : ℝ, K0 ≤ K1 → L6LowE K1 := by
  obtain ⟨K0, hK0⟩ := L6LowSlice_of_uncovered Ez
  refine ⟨max K0 1, by positivity, fun K1 hK1 => ?_⟩
  have hK1pos : 0 < K1 := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hK1)
  exact L6LowE_of_slice hK1pos
    (hK0 K1 (le_trans (le_max_left _ _) hK1) (L6LowUncovered_holds Ez K1 hK1pos.le))

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.L6LowUncovered_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.L6LowUncovered_holds

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.L6LowE_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.L6LowE_holds

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6u_tip_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l6u_tip_high

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6u_tip_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l6u_tip_far


/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6u_tip_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l6u_tip_low

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6u_tip_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l6u_tip_mid

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l6u_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l6u_corner

end FormalResearch.ModularBootstrap.Spin.SpinZ
