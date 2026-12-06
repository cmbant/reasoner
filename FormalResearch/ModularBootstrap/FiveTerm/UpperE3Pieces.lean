module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Local

/-!
# Non-local pieces of the dipped contour of `E3`

Pointwise phase bounds on the chord region (heights `u ∈ [u_d, u₀]`, `0 ≤ v ≤ v_x - u₀`) and on the lower ray
(`v ≥ v_x + u₀`, height `-u₀`), following Paper I's `(SD.6)-(SD.8)` with the chord height `u_d` in the exponent.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle

lemma saddleIntegrand_norm (Φ₀ : ℂ → ℂ) (x n : ℝ) (A : ℂ → ℂ) (w : ℂ) :
    ‖saddleIntegrand Φ₀ x n A w‖ = ‖A w‖ * Real.exp (n * (phiX Φ₀ x w).re) := by
  dsimp [saddleIntegrand]
  rw [norm_mul, norm_mul, show -Complex.I * (Real.pi / 4 : ℂ) =
    ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp]
  simp

lemma saddleLength_eq {δ C₃ M M' x : ℝ} :
    saddleLength δ C₃ M M' x = √2 * saddleU₀ δ C₃ M M' x := by
  unfold saddleU₀
  have hs : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp

/-- `C₃ u₀² ≤ 2π s_x u₀` and `C₃ u₀ ≤ α_x` style bounds, in terms of `u₀`. -/
lemma C3_u0_sq_le {δ C₃ M M' x : ℝ} (hδ : 0 < δ) (hC₃ : 0 ≤ C₃) (hx : xiStar < x) :
    C₃ * saddleU₀ δ C₃ M M' x ^ 2 ≤ 2 * Real.pi * slopeX x * saddleU₀ δ C₃ M M' x := by
  have hm_pos : 0 < mX x := mX_pos hx
  have hC₃ℓ : C₃ * saddleLength δ C₃ M M' x ≤ 2 * √2 * Real.pi * slopeX x := by
    calc C₃ * saddleLength δ C₃ M M' x = (C₃ * saddleScaleD δ C₃ M M') * mX x := by
          unfold saddleLength; ring
      _ ≤ (2 * √2 * Real.pi) * slopeX x :=
          mul_le_mul (saddleScaleD_mul_C3_le_slope_const hC₃) (mX_le_slopeX x)
            hm_pos.le (by positivity)
      _ = _ := by ring
  rw [saddleLength_eq] at hC₃ℓ
  have hs : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hu : 0 ≤ saddleU₀ δ C₃ M M' x := (saddleU₀_pos hδ hx).le
  nlinarith [hC₃ℓ, hu, hs]

lemma C3_u0_sq_le_alpha {δ C₃ M M' x : ℝ} (hδ : 0 < δ) (hC₃ : 0 ≤ C₃) (hx : xiStar < x) :
    C₃ * saddleU₀ δ C₃ M M' x ^ 2 ≤ alphaX x * saddleU₀ δ C₃ M M' x := by
  have hm_pos : 0 < mX x := mX_pos hx
  have hC₃ℓ : C₃ * saddleLength δ C₃ M M' x ≤ alphaX x := by
    calc C₃ * saddleLength δ C₃ M M' x = (C₃ * saddleScaleD δ C₃ M M') * mX x := by
          unfold saddleLength; ring
      _ ≤ 1 * alphaX x := mul_le_mul (saddleScaleD_mul_C3_le_one hC₃) (mX_le_alphaX x)
            hm_pos.le zero_le_one
      _ = _ := one_mul _
  rw [saddleLength_eq] at hC₃ℓ
  have hs : 1 ≤ √2 := (Real.lt_sqrt_of_sq_lt (by norm_num)).le
  have hu : 0 ≤ saddleU₀ δ C₃ M M' x := (saddleU₀_pos hδ hx).le
  have h1 : C₃ * saddleU₀ δ C₃ M M' x ≤ alphaX x :=
    le_trans (by nlinarith [mul_nonneg hC₃ hu]) hC₃ℓ
  nlinarith [mul_le_mul_of_nonneg_right h1 hu]

/-- Phase decay on the chord region (`(SD.6)-(SD.7)` of Paper I, at height `u ≤ u₀`). -/
lemma phi_re_mid {δ C₃ C₄ M M' x : ℝ} {Φ₀ : ℂ → ℂ} (hδ : 0 < δ) (hC₃ : 0 ≤ C₃) (hx : xiStar < x)
    (hΦ : EdgePhaseData δ C₃ C₄ Φ₀) {u v : ℝ} (hu0 : 0 < u) (hu : u ≤ saddleU₀ δ C₃ M M' x)
    (hv0 : 0 ≤ v) (hv : v ≤ edgeV x - saddleU₀ δ C₃ M M' x) :
    (phiX Φ₀ x ((v : ℂ) + Complex.I * ((1 / 2 + u : ℝ) : ℂ))).re ≤
      -Real.pi * u * slopeX x * (edgeV x - v) := by
  have hu₀le : saddleU₀ δ C₃ M M' x ≤ δ := saddleU₀_le_delta hδ hx
  have hs_pos : 0 < slopeX x := slopeX_pos hx
  have hTay := phiX_re_normal_taylor hΦ hδ.le x v u (by rw [abs_of_pos hu0]; linarith)
  have hch := edgeF_chord_lower hx hv0 (by linarith)
  have hC3 := C3_u0_sq_le (M := M) (M' := M') hδ hC₃ hx
  have hcub : C₃ * |u| ^ 3 / 6 ≤ (Real.pi / 3) * u * slopeX x * (edgeV x - v) := by
    rw [abs_of_pos hu0]
    have h1 : C₃ * u ^ 2 ≤ 2 * Real.pi * slopeX x * saddleU₀ δ C₃ M M' x := by
      calc C₃ * u ^ 2 ≤ C₃ * saddleU₀ δ C₃ M M' x ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu 2) hC₃
        _ ≤ _ := hC3
    calc C₃ * u ^ 3 / 6 = (C₃ * u ^ 2) * u / 6 := by ring
      _ ≤ (2 * Real.pi * slopeX x * saddleU₀ δ C₃ M M' x) * u / 6 := by gcongr
      _ = (Real.pi / 3) * slopeX x * saddleU₀ δ C₃ M M' x * u := by ring
      _ ≤ (Real.pi / 3) * slopeX x * (edgeV x - v) * u := by gcongr; linarith
      _ = _ := by ring
  have ht := (abs_le.mp hTay).2
  have hlin : (4 * Real.pi / 3) * u * (edgeF v - x) ≤
      -(4 * Real.pi / 3) * u * slopeX x * (edgeV x - v) := by
    have h1 : (edgeF v - x) ≤ -slopeX x * (edgeV x - v) := by linarith
    nlinarith [mul_pos (by positivity : 0 < 4 * Real.pi / 3) hu0]
  have hpi := Real.pi_pos
  nlinarith [mul_pos (mul_pos hu0 hs_pos) hpi]

/-- Phase decay on the lower ray. -/
lemma phi_re_out {δ C₃ C₄ M M' x : ℝ} {Φ₀ : ℂ → ℂ} (hδ : 0 < δ) (hC₃ : 0 ≤ C₃) (hx : xiStar < x)
    (hΦ : EdgePhaseData δ C₃ C₄ Φ₀) {v : ℝ} (hv : edgeV x + saddleU₀ δ C₃ M M' x ≤ v) :
    (phiX Φ₀ x ((v : ℂ) + Complex.I * ((1 / 2 - saddleU₀ δ C₃ M M' x : ℝ) : ℂ))).re ≤
      -(3 / 4) * alphaX x * saddleU₀ δ C₃ M M' x * (v - edgeV x) := by
  have hu₀pos := saddleU₀_pos (C₃ := C₃) (M := M) (M' := M') hδ hx
  have hu₀le : saddleU₀ δ C₃ M M' x ≤ δ := saddleU₀_le_delta hδ hx
  have ha_pos : 0 < alphaX x := alphaX_pos hx
  have hTay := phiX_re_normal_taylor hΦ hδ.le x v (-saddleU₀ δ C₃ M M' x)
    (by rw [abs_neg, abs_of_pos hu₀pos]; exact hu₀le)
  have htan := edgeF_tangent_lower hx (v := v) (by linarith)
  have hC3 := C3_u0_sq_le_alpha (M := M) (M' := M') hδ hC₃ hx
  have e1 : (1 / 2 + -saddleU₀ δ C₃ M M' x : ℝ) = 1 / 2 - saddleU₀ δ C₃ M M' x := by ring
  rw [e1] at hTay
  have ht := (abs_le.mp hTay).2
  have hcub : C₃ * |-saddleU₀ δ C₃ M M' x| ^ 3 / 6 ≤
      (alphaX x / 6) * saddleU₀ δ C₃ M M' x * (v - edgeV x) := by
    rw [abs_neg, abs_of_pos hu₀pos]
    calc C₃ * saddleU₀ δ C₃ M M' x ^ 3 / 6 = (C₃ * saddleU₀ δ C₃ M M' x ^ 2) * saddleU₀ δ C₃ M M' x / 6 := by ring
      _ ≤ (alphaX x * saddleU₀ δ C₃ M M' x) * saddleU₀ δ C₃ M M' x / 6 := by gcongr
      _ = (alphaX x / 6) * saddleU₀ δ C₃ M M' x * saddleU₀ δ C₃ M M' x := by ring
      _ ≤ _ := by gcongr; linarith
  have hα : alphaX x * (v - edgeV x) ≤ (4 * Real.pi / 3) * (edgeF v - x) := by
    unfold alphaX
    nlinarith [htan, Real.pi_pos]
  have hlin : (4 * Real.pi / 3) * (-saddleU₀ δ C₃ M M' x) * (edgeF v - x) ≤
      -(saddleU₀ δ C₃ M M' x * (alphaX x * (v - edgeV x))) := by
    nlinarith [mul_le_mul_of_nonneg_left hα hu₀pos.le]
  have hnn : 0 ≤ alphaX x * saddleU₀ δ C₃ M M' x * (v - edgeV x) := by
    have : 0 ≤ v - edgeV x := by linarith
    positivity
  nlinarith [hnn]

/-- Global growth hypothesis of the slit amplitude on the contour region. -/
def GrowthHyp (δ C₃ M M' K x ud : ℝ) (A : ℂ → ℂ) : Prop :=
  ∀ w : ℂ, 0 ≤ w.re → |w.im - 1 / 2| ≤ saddleU₀ δ C₃ M M' x →
    (w.im ≤ 1 / 2 + ud ∨ edgeV x / 2 ≤ w.re) →
    ‖A w‖ ≤ K * ‖A (bX x)‖ * Real.exp (M * ‖w - bX x‖)

/-- Pointwise bound on the chord region. -/
lemma mid_point {δ C₃ C₄ M M' K x n ud : ℝ} {Φ₀ : ℂ → ℂ} {A : ℂ → ℂ} (hδ : 0 < δ) (hC₃ : 0 ≤ C₃)
    (hM : 0 ≤ M) (hx : xiStar < x) (hn : 0 < n) (hΦ : EdgePhaseData δ C₃ C₄ Φ₀)
    (hG : GrowthHyp δ C₃ M M' K x ud A) (hud : 0 < ud) (hlarge : 8 * M ≤ n * ud * mX x)
    {u v : ℝ} (hu1 : ud ≤ u) (hu2 : u ≤ saddleU₀ δ C₃ M M' x) (hv0 : 0 ≤ v)
    (hv : v ≤ edgeV x - saddleU₀ δ C₃ M M' x) (hcase : u ≤ ud ∨ edgeV x / 2 ≤ v) :
    ‖saddleIntegrand Φ₀ x n A ((v : ℂ) + Complex.I * ((1 / 2 + u : ℝ) : ℂ))‖ ≤
      K * ‖A (bX x)‖ * Real.exp (-(Real.pi / 2 * n * u * slopeX x) * (edgeV x - v)) := by
  have hu0 : 0 < u := hud.trans_le hu1
  have hu₀pos := saddleU₀_pos (C₃ := C₃) (M := M) (M' := M') hδ hx
  set w : ℂ := (v : ℂ) + Complex.I * ((1 / 2 + u : ℝ) : ℂ) with hw
  have hw_re : 0 ≤ w.re := by simp [hw, hv0]
  have hw_im : |w.im - 1 / 2| ≤ saddleU₀ δ C₃ M M' x := by
    have : w.im - 1 / 2 = u := by simp [hw]
    rw [this, abs_of_pos hu0]; exact hu2
  have hgr := hG w hw_re hw_im (by
    rcases hcase with h | h
    · left; simp [hw]; linarith
    · right; simpa [hw] using h)
  have hnd : ‖w - bX x‖ ≤ 2 * (edgeV x - v) := by
    have hsub : w - bX x = ((v - edgeV x : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
      simp only [hw, bX]; push_cast; ring
    rw [hsub]
    calc ‖((v - edgeV x : ℝ) : ℂ) + (u : ℂ) * Complex.I‖
        ≤ ‖((v - edgeV x : ℝ) : ℂ)‖ + ‖(u : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |v - edgeV x| + u := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            Complex.norm_I, mul_one, abs_of_pos hu0]
      _ = (edgeV x - v) + u := by rw [abs_of_nonpos (by linarith)]; ring
      _ ≤ _ := by linarith
  have hphi := phi_re_mid (M := M) (M' := M') hδ hC₃ hx hΦ hu0 hu2 hv0 hv
  have hs_pos : 0 < slopeX x := slopeX_pos hx
  have hmdom : 2 * M ≤ Real.pi / 2 * n * u * slopeX x := by
    have h1 : n * ud * mX x ≤ n * u * slopeX x := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hu1 hn.le) (mX_le_slopeX x) (mX_pos hx).le
        (by positivity)
      exact this
    have hpi3 : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [mul_pos (mul_pos hn hu0) hs_pos]
  have hexp : n * (phiX Φ₀ x w).re + M * ‖w - bX x‖ ≤
      -(Real.pi / 2 * n * u * slopeX x) * (edgeV x - v) := by
    have h1 : n * (phiX Φ₀ x w).re ≤ -Real.pi * n * u * slopeX x * (edgeV x - v) := by
      calc n * (phiX Φ₀ x w).re ≤ n * (-Real.pi * u * slopeX x * (edgeV x - v)) :=
          mul_le_mul_of_nonneg_left hphi hn.le
        _ = _ := by ring
    have h2 : M * ‖w - bX x‖ ≤ 2 * M * (edgeV x - v) := by
      calc M * ‖w - bX x‖ ≤ M * (2 * (edgeV x - v)) := mul_le_mul_of_nonneg_left hnd hM
        _ = _ := by ring
    have h3 : 2 * M * (edgeV x - v) ≤ (Real.pi / 2 * n * u * slopeX x) * (edgeV x - v) :=
      mul_le_mul_of_nonneg_right hmdom (by linarith)
    nlinarith
  rw [saddleIntegrand_norm]
  calc ‖A w‖ * Real.exp (n * (phiX Φ₀ x w).re)
      ≤ (K * ‖A (bX x)‖ * Real.exp (M * ‖w - bX x‖)) * Real.exp (n * (phiX Φ₀ x w).re) :=
        mul_le_mul_of_nonneg_right hgr (Real.exp_pos _).le
    _ = K * ‖A (bX x)‖ * Real.exp (n * (phiX Φ₀ x w).re + M * ‖w - bX x‖) := by
        rw [mul_assoc, ← Real.exp_add, add_comm (M * _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
        (by have := hG (bX x) (by simp [bX, (edgeV_pos hx).le]) (by simp [bX, hu₀pos.le])
              (Or.inr (by simp [bX]; linarith [edgeV_pos hx]))
            have hK : 0 ≤ K * ‖A (bX x)‖ * Real.exp (M * ‖bX x - bX x‖) :=
              (norm_nonneg _).trans this
            simpa using hK)

/-- Pointwise bound on the lower ray. -/
lemma out_point {δ C₃ C₄ M M' K x n ud : ℝ} {Φ₀ : ℂ → ℂ} {A : ℂ → ℂ} (hδ : 0 < δ) (hC₃ : 0 ≤ C₃)
    (hM : 0 ≤ M) (hx : xiStar < x) (hn : 0 < n) (hΦ : EdgePhaseData δ C₃ C₄ Φ₀)
    (hG : GrowthHyp δ C₃ M M' K x ud A)
    (hlarge : 8 * M ≤ n * saddleU₀ δ C₃ M M' x * mX x)
    {v : ℝ} (hv : edgeV x + saddleU₀ δ C₃ M M' x ≤ v) :
    ‖saddleIntegrand Φ₀ x n A ((v : ℂ) + Complex.I * ((1 / 2 - saddleU₀ δ C₃ M M' x : ℝ) : ℂ))‖ ≤
      K * ‖A (bX x)‖ * Real.exp (-(1 / 2 * n * alphaX x * saddleU₀ δ C₃ M M' x) * (v - edgeV x)) := by
  have hu₀pos := saddleU₀_pos (C₃ := C₃) (M := M) (M' := M') hδ hx
  have hvx := edgeV_pos hx
  set w : ℂ := (v : ℂ) + Complex.I * ((1 / 2 - saddleU₀ δ C₃ M M' x : ℝ) : ℂ) with hw
  have hw_re : 0 ≤ w.re := by simp [hw]; linarith
  have hw_im : |w.im - 1 / 2| ≤ saddleU₀ δ C₃ M M' x := by
    have : w.im - 1 / 2 = -saddleU₀ δ C₃ M M' x := by simp [hw]
    rw [this, abs_neg, abs_of_pos hu₀pos]
  have hgr := hG w hw_re hw_im (Or.inr (by simp [hw]; linarith))
  have hnd : ‖w - bX x‖ ≤ 2 * (v - edgeV x) := by
    have hsub : w - bX x = ((v - edgeV x : ℝ) : ℂ) + ((-saddleU₀ δ C₃ M M' x : ℝ) : ℂ) * Complex.I := by
      simp only [hw, bX]; push_cast; ring
    rw [hsub]
    calc ‖((v - edgeV x : ℝ) : ℂ) + ((-saddleU₀ δ C₃ M M' x : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((v - edgeV x : ℝ) : ℂ)‖ + ‖((-saddleU₀ δ C₃ M M' x : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |v - edgeV x| + saddleU₀ δ C₃ M M' x := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            Complex.norm_I, mul_one, abs_neg, abs_of_pos hu₀pos]
      _ = (v - edgeV x) + saddleU₀ δ C₃ M M' x := by rw [abs_of_nonneg (by linarith)]
      _ ≤ _ := by linarith
  have hphi := phi_re_out (M := M) (M' := M') hδ hC₃ hx hΦ hv
  have ha_pos := alphaX_pos hx
  have hmdom : 2 * M ≤ (1 / 4) * n * alphaX x * saddleU₀ δ C₃ M M' x := by
    have h1 : n * saddleU₀ δ C₃ M M' x * mX x ≤ n * saddleU₀ δ C₃ M M' x * alphaX x :=
      mul_le_mul_of_nonneg_left (mX_le_alphaX x) (by positivity)
    nlinarith
  have hexp : n * (phiX Φ₀ x w).re + M * ‖w - bX x‖ ≤
      -(1 / 2 * n * alphaX x * saddleU₀ δ C₃ M M' x) * (v - edgeV x) := by
    have h1 : n * (phiX Φ₀ x w).re ≤
        -(3 / 4) * n * alphaX x * saddleU₀ δ C₃ M M' x * (v - edgeV x) := by
      calc n * (phiX Φ₀ x w).re ≤ n * (-(3 / 4) * alphaX x * saddleU₀ δ C₃ M M' x * (v - edgeV x)) :=
          mul_le_mul_of_nonneg_left hphi hn.le
        _ = _ := by ring
    have h2 : M * ‖w - bX x‖ ≤ 2 * M * (v - edgeV x) := by
      calc M * ‖w - bX x‖ ≤ M * (2 * (v - edgeV x)) := mul_le_mul_of_nonneg_left hnd hM
        _ = _ := by ring
    have h3 : 2 * M * (v - edgeV x) ≤ ((1 / 4) * n * alphaX x * saddleU₀ δ C₃ M M' x) * (v - edgeV x) :=
      mul_le_mul_of_nonneg_right hmdom (by linarith)
    nlinarith
  rw [saddleIntegrand_norm]
  calc ‖A w‖ * Real.exp (n * (phiX Φ₀ x w).re)
      ≤ (K * ‖A (bX x)‖ * Real.exp (M * ‖w - bX x‖)) * Real.exp (n * (phiX Φ₀ x w).re) :=
        mul_le_mul_of_nonneg_right hgr (Real.exp_pos _).le
    _ = K * ‖A (bX x)‖ * Real.exp (n * (phiX Φ₀ x w).re + M * ‖w - bX x‖) := by
        rw [mul_assoc, ← Real.exp_add, add_comm (M * _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
        (by have := hG (bX x) (by simp [bX, hvx.le]) (by simp [bX, hu₀pos.le])
              (Or.inr (by simp [bX]; linarith))
            have hK : 0 ≤ K * ‖A (bX x)‖ * Real.exp (M * ‖bX x - bX x‖) :=
              (norm_nonneg _).trans this
            simpa using hK)

lemma exp_int_le {A vx a b u₀ : ℝ} (hA : 0 < A) (_hab : a ≤ b) (hb : b ≤ vx - u₀) :
    ∫ v in a..b, Real.exp (-A * (vx - v)) ≤ Real.exp (-A * u₀) / A := by
  have hd : ∀ v ∈ uIcc a b, HasDerivAt (fun t => Real.exp (-A * (vx - t)) / A)
      (Real.exp (-A * (vx - v))) v := fun v _ => by
    have hlin : HasDerivAt (fun t => -A * (vx - t)) A v := by
      have h1 : HasDerivAt (fun t => vx - t) (-1) v := (hasDerivAt_id v).const_sub _
      exact (h1.const_mul (-A)).congr_deriv (by ring)
    exact (hlin.exp.div_const A).congr_deriv (by field_simp [hA.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun v => Real.exp (-A * (vx - v))).intervalIntegrable _ _)]
  have h1 : Real.exp (-A * (vx - b)) ≤ Real.exp (-A * u₀) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : 0 ≤ Real.exp (-A * (vx - a)) / A := by positivity
  calc Real.exp (-A * (vx - b)) / A - Real.exp (-A * (vx - a)) / A
      ≤ Real.exp (-A * (vx - b)) / A := by linarith
    _ ≤ _ := by gcongr

lemma exp_int_out_le {A vx R u₀ : ℝ} (hA : 0 < A) (_hR : vx + u₀ ≤ R) :
    ∫ v in (vx + u₀)..R, Real.exp (-A * (v - vx)) ≤ Real.exp (-A * u₀) / A := by
  have hd : ∀ v ∈ uIcc (vx + u₀) R, HasDerivAt (fun t => -Real.exp (-A * (t - vx)) / A)
      (Real.exp (-A * (v - vx))) v := fun v _ => by
    have hlin : HasDerivAt (fun t => -A * (t - vx)) (-A) v := by
      have h1 : HasDerivAt (fun t => t - vx) 1 v := (hasDerivAt_id v).sub_const _
      exact (h1.const_mul (-A)).congr_deriv (by ring)
    exact ((hlin.exp).neg.div_const A).congr_deriv (by field_simp [hA.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun v => Real.exp (-A * (v - vx))).intervalIntegrable _ _)]
  have h1 : 0 ≤ Real.exp (-A * (R - vx)) / A := by positivity
  have e : -Real.exp (-A * (R - vx)) / A - -Real.exp (-A * (vx + u₀ - vx)) / A =
      Real.exp (-A * u₀) / A - Real.exp (-A * (R - vx)) / A := by
    rw [show vx + u₀ - vx = u₀ by ring]; ring
  rw [e]; linarith

/-- Horizontal chord piece. -/
lemma horiz_bound {δ C₃ C₄ M M' K x n ud : ℝ} {Φ₀ : ℂ → ℂ} {A : ℂ → ℂ} (hδ : 0 < δ) (hC₃ : 0 ≤ C₃)
    (hM : 0 ≤ M) (hx : xiStar < x) (hn : 0 < n) (hΦ : EdgePhaseData δ C₃ C₄ Φ₀)
    (hG : GrowthHyp δ C₃ M M' K x ud A) (hud : 0 < ud) (hlarge : 8 * M ≤ n * ud * mX x)
    {u a b : ℝ} (hu1 : ud ≤ u) (hu2 : u ≤ saddleU₀ δ C₃ M M' x) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ edgeV x - saddleU₀ δ C₃ M M' x) (hcase : u ≤ ud ∨ edgeV x / 2 ≤ a) :
    ‖∫ v in a..b, saddleIntegrand Φ₀ x n A ((v : ℂ) + Complex.I * ((1 / 2 + u : ℝ) : ℂ))‖ ≤
      K * ‖A (bX x)‖ * (Real.exp (-(Real.pi / 2 * n * ud * slopeX x) * saddleU₀ δ C₃ M M' x) /
        (Real.pi / 2 * n * ud * slopeX x)) := by
  have hu0 : 0 < u := hud.trans_le hu1
  have hs_pos : 0 < slopeX x := slopeX_pos hx
  have hu₀pos := saddleU₀_pos (C₃ := C₃) (M := M) (M' := M') hδ hx
  set Ad : ℝ := Real.pi / 2 * n * ud * slopeX x with hAd
  have hAd_pos : 0 < Ad := by positivity
  have hAu : Ad ≤ Real.pi / 2 * n * u * slopeX x := by
    have := mul_le_mul_of_nonneg_left hu1 (by positivity : 0 ≤ Real.pi / 2 * n)
    nlinarith [this, hs_pos]
  have hKA : 0 ≤ K * ‖A (bX x)‖ := by
    have := hG (bX x) (by simp [bX, (edgeV_pos hx).le]) (by simp [bX, hu₀pos.le])
      (Or.inr (by simp [bX]; linarith [edgeV_pos hx]))
    have hK : 0 ≤ K * ‖A (bX x)‖ * Real.exp (M * ‖bX x - bX x‖) := (norm_nonneg _).trans this
    simpa using hK
  refine (intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall fun v hv => ?_)
    ((by fun_prop : Continuous fun v : ℝ => K * ‖A (bX x)‖ * Real.exp (-Ad * (edgeV x - v))).intervalIntegrable _ _)).trans ?_
  · calc _ ≤ K * ‖A (bX x)‖ * Real.exp (-(Real.pi / 2 * n * u * slopeX x) * (edgeV x - v)) :=
          mid_point hδ hC₃ hM hx hn hΦ hG hud hlarge hu1 hu2 (by linarith [hv.1]) (by linarith [hv.2])
            (hcase.imp_right fun h => h.trans hv.1.le)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hKA
          have : 0 ≤ edgeV x - v := by linarith [hv.2, hu₀pos]
          nlinarith [mul_le_mul_of_nonneg_right hAu this]
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (exp_int_le hAd_pos hab hb) hKA

/-- Vertical connector piece at abscissa `v₁ ≤ v_x - u₀`. -/
lemma vert_bound {δ C₃ C₄ M M' K x n ud v₁ : ℝ} {Φ₀ : ℂ → ℂ} {A : ℂ → ℂ} (hδ : 0 < δ) (hC₃ : 0 ≤ C₃)
    (hM : 0 ≤ M) (hx : xiStar < x) (hn : 0 < n) (hΦ : EdgePhaseData δ C₃ C₄ Φ₀)
    (hG : GrowthHyp δ C₃ M M' K x ud A) (hud : 0 < ud) (hlarge : 8 * M ≤ n * ud * mX x)
    (hv₁ : 0 ≤ v₁) (hv₂ : v₁ ≤ edgeV x - saddleU₀ δ C₃ M M' x)
    (hudu : ud ≤ saddleU₀ δ C₃ M M' x) (hv₁' : edgeV x / 2 ≤ v₁) :
    ‖Complex.I * ∫ t in (1 / 2 + ud : ℝ)..(1 / 2 + saddleU₀ δ C₃ M M' x),
        saddleIntegrand Φ₀ x n A ((v₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      saddleU₀ δ C₃ M M' x * (K * ‖A (bX x)‖ *
        Real.exp (-(Real.pi / 2 * n * ud * slopeX x) * saddleU₀ δ C₃ M M' x)) := by
  have hs_pos : 0 < slopeX x := slopeX_pos hx
  have hu₀pos := saddleU₀_pos (C₃ := C₃) (M := M) (M' := M') hδ hx
  set Ad : ℝ := Real.pi / 2 * n * ud * slopeX x with hAd
  have hAd_pos : 0 < Ad := by positivity
  have hKA : 0 ≤ K * ‖A (bX x)‖ := by
    have := hG (bX x) (by simp [bX, (edgeV_pos hx).le]) (by simp [bX, hu₀pos.le])
      (Or.inr (by simp [bX]; linarith [edgeV_pos hx]))
    have hK : 0 ≤ K * ‖A (bX x)‖ * Real.exp (M * ‖bX x - bX x‖) := (norm_nonneg _).trans this
    simpa using hK
  rw [norm_mul, Complex.norm_I, one_mul]
  have hle : (1 / 2 + ud : ℝ) ≤ 1 / 2 + saddleU₀ δ C₃ M M' x := by linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le hle
    (Filter.Eventually.of_forall fun t ht => ?_)
    (intervalIntegrable_const (c := K * ‖A (bX x)‖ * Real.exp (-Ad * saddleU₀ δ C₃ M M' x)))).trans ?_
  · have hu : t - 1 / 2 ∈ Icc ud (saddleU₀ δ C₃ M M' x) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hp := mid_point hδ hC₃ hM hx hn hΦ hG hud hlarge hu.1 hu.2 hv₁ hv₂ (Or.inr hv₁')
    have e : ((v₁ : ℂ) + (t : ℂ) * Complex.I) = (v₁ : ℂ) + Complex.I * ((1 / 2 + (t - 1 / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e]
    refine hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hKA)
    have hu0 : 0 < t - 1 / 2 := hud.trans_le hu.1
    have h1 : Ad ≤ Real.pi / 2 * n * (t - 1 / 2) * slopeX x := by
      have := mul_le_mul_of_nonneg_left hu.1 (by positivity : 0 ≤ Real.pi / 2 * n)
      nlinarith [this, hs_pos]
    have h2 : saddleU₀ δ C₃ M M' x ≤ edgeV x - v₁ := by linarith
    nlinarith [mul_le_mul h1 h2 hu₀pos.le (by positivity)]
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    have : (1 / 2 + saddleU₀ δ C₃ M M' x) - (1 / 2 + ud) ≤ saddleU₀ δ C₃ M M' x := by linarith
    nlinarith [mul_nonneg hKA (Real.exp_pos (-Ad * saddleU₀ δ C₃ M M' x)).le]

/-- Lower ray piece (finite `R`). -/
lemma out_bound {δ C₃ C₄ M M' K x n R ud : ℝ} {Φ₀ : ℂ → ℂ} {A : ℂ → ℂ} (hδ : 0 < δ) (hC₃ : 0 ≤ C₃)
    (hM : 0 ≤ M) (hx : xiStar < x) (hn : 0 < n) (hΦ : EdgePhaseData δ C₃ C₄ Φ₀)
    (hG : GrowthHyp δ C₃ M M' K x ud A)
    (hlarge : 8 * M ≤ n * saddleU₀ δ C₃ M M' x * mX x)
    (hR : edgeV x + saddleU₀ δ C₃ M M' x ≤ R) :
    ‖∫ v in (edgeV x + saddleU₀ δ C₃ M M' x)..R,
        saddleIntegrand Φ₀ x n A ((v : ℂ) + Complex.I * ((1 / 2 - saddleU₀ δ C₃ M M' x : ℝ) : ℂ))‖ ≤
      K * ‖A (bX x)‖ * (Real.exp (-(1 / 2 * n * alphaX x * saddleU₀ δ C₃ M M' x) *
          saddleU₀ δ C₃ M M' x) / (1 / 2 * n * alphaX x * saddleU₀ δ C₃ M M' x)) := by
  have hu₀pos := saddleU₀_pos (C₃ := C₃) (M := M) (M' := M') hδ hx
  have ha_pos := alphaX_pos hx
  set Ao : ℝ := 1 / 2 * n * alphaX x * saddleU₀ δ C₃ M M' x with hAo
  have hAo_pos : 0 < Ao := by positivity
  have hKA : 0 ≤ K * ‖A (bX x)‖ := by
    have := hG (bX x) (by simp [bX, (edgeV_pos hx).le]) (by simp [bX, hu₀pos.le])
      (Or.inr (by simp [bX]; linarith [edgeV_pos hx]))
    have hK : 0 ≤ K * ‖A (bX x)‖ * Real.exp (M * ‖bX x - bX x‖) := (norm_nonneg _).trans this
    simpa using hK
  refine (intervalIntegral.norm_integral_le_of_norm_le hR
    (Filter.Eventually.of_forall fun v hv => ?_)
    ((by fun_prop : Continuous fun v : ℝ => K * ‖A (bX x)‖ * Real.exp (-Ao * (v - edgeV x))).intervalIntegrable _ _)).trans ?_
  · exact out_point hδ hC₃ hM hx hn hΦ hG hlarge hv.1.le
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (exp_int_out_le hAo_pos hR) hKA

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
