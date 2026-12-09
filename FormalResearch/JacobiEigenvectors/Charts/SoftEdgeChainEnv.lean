module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeChain

/-!
# Paper J, charts (Phase III, soft S1): envelope rows `EnvRows` of the three-patch soft chain

Source: `charts.tex` `lem:cha-PCenv` (1b)/(2), `lem:cha-weber-env` (1); `app_engine.tex` `app:cha-PC`;
`app_thmA.tex` Steps 2--3.

Proves `softChain_envRows`: the rescaled three-patch chain `(softChain ...).rescale1 lam` satisfies
`LadderData.EnvRows Kw (F.step N)` uniformly on all three patches, including the four overlap evaluations:
* patch 1 at `j_1 + 1`: one-step ratio of `E_Web` (bounded forbidden integrand) and `E_-` (`Eminus_ratio`),
  plus comparability `M_Web ≍ h^{1/4} ≍ M_bal`;
* patch 2 at `j_1`: `W(j_1) = E_-(j_1)` exact, `M_bal ≍ M_Web`;
* patch 2 at `j_2 + 1` and patch 3 at `j_2`: `|Z| ≤ dp √h`, `E_well ≥ exp(-dp^2 / 4)`, and
  `pcSwap = pcMinus · M_-(a) S` (`pcSwap_eq_pcMinus`) with entries bounded by `√(π/2)`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Engine

/-! ### PC node factor `h * k2 ≤ B` and single-row PC envelopes -/

/-- For `0 < h ≤ 1`, `|ζ| ≤ CZ`, `|a| ≤ Ca / h`, the scaled turning-point factor satisfies
`h * k2 a (ζ / √h) ≤ max (CZ^2 / 4 + Ca) (Ca + 1)`. -/
lemma pc_h_mul_k2_le {h ζ a CZ Ca : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (_hCZ : 0 ≤ CZ) (hCa : 0 ≤ Ca)
    (hζ : |ζ| ≤ CZ) (ha : |a| ≤ Ca / h) :
    h * k2 a (ζ / Real.sqrt h) ≤ max (CZ ^ 2 / 4 + Ca) (Ca + 1) := by
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  unfold k2
  rw [mul_max_of_nonneg _ _ hh.le]
  refine max_le ?_ ?_
  · have e1 : h * |(ζ / Real.sqrt h) ^ 2 / 4 + a| = |ζ ^ 2 / 4 + a * h| := by
      rw [← abs_of_pos hh, ← abs_mul]
      congr 1
      rw [abs_of_pos hh, div_pow, hsq]; field_simp [hh.ne']
    rw [e1]
    have h1 : |ζ ^ 2 / 4| ≤ CZ ^ 2 / 4 := by
      rw [abs_of_nonneg (by positivity)]
      have : ζ ^ 2 ≤ CZ ^ 2 := by rw [← sq_abs ζ]; exact pow_le_pow_left₀ (abs_nonneg _) hζ 2
      linarith
    have h2 : |a * h| ≤ Ca := by
      rw [abs_mul, abs_of_pos hh]
      exact (mul_le_mul_of_nonneg_right ha hh.le).trans (by rw [div_mul_cancel₀ _ hh.ne'])
    exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans (le_max_left _ _)
  · have h3 : max |a| 1 ≤ (Ca + 1) / h := by
      refine max_le (ha.trans (div_le_div_of_nonneg_right (by linarith) hh.le)) ?_
      rw [le_div_iff₀ hh]; linarith
    have h4 : (max |a| 1) ^ ((1 : ℝ) / 3) ≤ max |a| 1 := by
      have hge1 : 1 ≤ max |a| 1 := le_max_right _ _
      calc (max |a| 1) ^ ((1 : ℝ) / 3) ≤ (max |a| 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
        _ = max |a| 1 := Real.rpow_one _
    have h5 : h * (max |a| 1) ^ ((1 : ℝ) / 3) ≤ Ca + 1 := by
      calc h * (max |a| 1) ^ ((1 : ℝ) / 3) ≤ h * ((Ca + 1) / h) :=
            mul_le_mul_of_nonneg_left (h4.trans h3) hh.le
        _ = Ca + 1 := mul_div_cancel₀ _ hh.ne'
    exact h5.trans (le_max_right _ _)

/-- From `√(y^2 + d^2 / k2) ≤ T` and `h * k2 ≤ B`, deduce `|y| ≤ T` and `√h * |d| ≤ √B * T`. -/
lemma abs_and_deriv_of_sqrt_bound {y d k2v h B T : ℝ} (hk : 0 < k2v) (hh : 0 < h) (_hB : 0 ≤ B)
    (hhk : h * k2v ≤ B) (hT : Real.sqrt (y ^ 2 + d ^ 2 / k2v) ≤ T) :
    |y| ≤ T ∧ Real.sqrt h * |d| ≤ Real.sqrt B * T := by
  have hTnn : 0 ≤ T := le_trans (Real.sqrt_nonneg _) hT
  refine ⟨?_, ?_⟩
  · calc |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
      _ ≤ Real.sqrt (y ^ 2 + d ^ 2 / k2v) := Real.sqrt_le_sqrt (by linarith [div_nonneg (sq_nonneg d) hk.le])
      _ ≤ T := hT
  · have hd : |d| / Real.sqrt k2v ≤ T := by
      calc |d| / Real.sqrt k2v = Real.sqrt (d ^ 2 / k2v) := by
            rw [Real.sqrt_div (sq_nonneg d), Real.sqrt_sq_eq_abs]
        _ ≤ Real.sqrt (y ^ 2 + d ^ 2 / k2v) := Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
        _ ≤ T := hT
    have hsq : Real.sqrt h * Real.sqrt k2v ≤ Real.sqrt B := by
      rw [← Real.sqrt_mul hh.le]; exact Real.sqrt_le_sqrt hhk
    calc Real.sqrt h * |d| = (Real.sqrt h * Real.sqrt k2v) * (|d| / Real.sqrt k2v) := by
          field_simp [(Real.sqrt_pos.mpr hk).ne']
      _ ≤ Real.sqrt B * T := mul_le_mul hsq hd (by positivity) (Real.sqrt_nonneg B)

/-- Uniform envelope bounds for `pcMinus pcU pcV a` on `z ≤ 0` and `pcSwap pcU pcV a` on `z ≥ 0`
(value and `√h * deriv`). -/
lemma pc_pair_env_bounds (CZ Ca : ℝ) (hCZ : 0 ≤ CZ) (hCa : 0 ≤ Ca) :
    ∃ K : ℝ, 0 < K ∧
      (∀ (h ζ a : ℝ), 0 < h → h ≤ 1 → |ζ| ≤ CZ → |a| ≤ Ca / h → ζ ≤ 0 →
        |pcMinus pcU pcV a 0 (ζ / Real.sqrt h)| ≤ K * Eminus a (ζ / Real.sqrt h) * Mbal a (ζ / Real.sqrt h) ∧
        |pcMinus pcU pcV a 1 (ζ / Real.sqrt h)| ≤ K * (Eminus a (ζ / Real.sqrt h))⁻¹ * Mbal a (ζ / Real.sqrt h) ∧
        Real.sqrt h * |deriv (pcMinus pcU pcV a 0) (ζ / Real.sqrt h)| ≤
          K * Eminus a (ζ / Real.sqrt h) * Mbal a (ζ / Real.sqrt h) ∧
        Real.sqrt h * |deriv (pcMinus pcU pcV a 1) (ζ / Real.sqrt h)| ≤
          K * (Eminus a (ζ / Real.sqrt h))⁻¹ * Mbal a (ζ / Real.sqrt h)) ∧
      (∀ (h ζ a : ℝ), 0 < h → h ≤ 1 → |ζ| ≤ CZ → |a| ≤ Ca / h → 0 ≤ ζ →
        |pcSwap pcU pcV a 0 (ζ / Real.sqrt h)| ≤ K * Eswap a (ζ / Real.sqrt h) * Mbal a (ζ / Real.sqrt h) ∧
        |pcSwap pcU pcV a 1 (ζ / Real.sqrt h)| ≤ K * (Eswap a (ζ / Real.sqrt h))⁻¹ * Mbal a (ζ / Real.sqrt h) ∧
        Real.sqrt h * |deriv (pcSwap pcU pcV a 0) (ζ / Real.sqrt h)| ≤
          K * Eswap a (ζ / Real.sqrt h) * Mbal a (ζ / Real.sqrt h) ∧
        Real.sqrt h * |deriv (pcSwap pcU pcV a 1) (ζ / Real.sqrt h)| ≤
          K * (Eswap a (ζ / Real.sqrt h))⁻¹ * Mbal a (ζ / Real.sqrt h)) := by
  obtain ⟨Cw, hCw, hw⟩ := pc_env_well
  obtain ⟨Cb, hCb, hb⟩ := pc_env_bar
  set B := max (CZ ^ 2 / 4 + Ca) (Ca + 1)
  have hB : 0 ≤ B := le_trans (by positivity) (le_max_right _ _)
  set C0 := max Cw Cb
  have hC0 : 0 < C0 := lt_of_lt_of_le hCw (le_max_left _ _)
  set K := C0 * max 1 (Real.sqrt B)
  have hK : 0 < K := mul_pos hC0 (lt_of_lt_of_le one_pos (le_max_left _ _))
  have h1K : ∀ (T : ℝ), 0 ≤ T → C0 * T ≤ K * T := fun T hT =>
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC0.le (le_max_left _ _)) hT
  have hBK : ∀ (T : ℝ), 0 ≤ T → Real.sqrt B * (C0 * T) ≤ K * T := fun T hT => by
    calc Real.sqrt B * (C0 * T) = (C0 * Real.sqrt B) * T := by ring
      _ ≤ (C0 * max 1 (Real.sqrt B)) * T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hC0.le) hT
  -- Helper to extract derivative of `c * f(-w)` and `c * f(w)`
  have hd_U_neg : ∀ (a z : ℝ), deriv (fun w => kappaBal a * pcU a (-w)) z = -(kappaBal a * deriv (pcU a) (-z)) := by
    intro a z
    have h1 : HasDerivAt (fun w : ℝ => kappaBal a * pcU a (-w)) (kappaBal a * (pcUD a (-z) * -1)) z :=
      ((hasDerivAt_pcU a (-z)).comp z (hasDerivAt_neg z)).const_mul (kappaBal a)
    rw [h1.deriv, deriv_pcU]; ring
  have hd_V_neg : ∀ (a z : ℝ), deriv (fun w => -cV a * pcV a (-w)) z = cV a * deriv (pcV a) (-z) := by
    intro a z
    have h1 : HasDerivAt (fun w : ℝ => -cV a * pcV a (-w)) (-cV a * (pcVD a (-z) * -1)) z :=
      ((hasDerivAt_pcV a (-z)).comp z (hasDerivAt_neg z)).const_mul (-cV a)
    rw [h1.deriv, deriv_pcV]; ring
  have hd_U_pos : ∀ (a z : ℝ), deriv (fun w => -kappaBal a * pcU a w) z = -(kappaBal a * deriv (pcU a) z) := by
    intro a z
    have h1 := (hasDerivAt_pcU a z).const_mul (-kappaBal a)
    rw [h1.deriv, deriv_pcU]; ring
  have hd_V_pos : ∀ (a z : ℝ), deriv (fun w => cV a * pcV a w) z = cV a * deriv (pcV a) z := by
    intro a z
    have h1 := (hasDerivAt_pcV a z).const_mul (cV a)
    rw [h1.deriv, deriv_pcV]
  have hd_neg_U : ∀ (a z : ℝ), deriv (fun w => pcU a (-w)) z = -deriv (pcU a) (-z) := by
    intro a z
    have h1 : HasDerivAt (fun w : ℝ => pcU a (-w)) (pcUD a (-z) * -1) z :=
      (hasDerivAt_pcU a (-z)).comp z (hasDerivAt_neg z)
    rw [h1.deriv, deriv_pcU]; ring
  refine ⟨K, hK, ?_, ?_⟩
  · -- `pcMinus` on `ζ ≤ 0`
    intro h ζ a hh hh1 hζ ha hζ0
    set z := ζ / Real.sqrt h
    have hz0 : z ≤ 0 := div_nonpos_of_nonpos_of_nonneg hζ0 (Real.sqrt_nonneg h)
    have hkB : h * k2 a z ≤ B := pc_h_mul_k2_le hh hh1 hCZ hCa hζ ha
    have hkpos : 0 < k2 a z := k2_pos a z
    have hMnn : 0 ≤ Mbal a z := (Real.rpow_pos_of_pos hkpos _).le
    by_cases ha0 : a ≤ 0
    · obtain ⟨hU, hV⟩ := hw a ha0 (-z) (by linarith)
      rw [k2_neg, Mbal_neg] at hU hV
      have hEnn : 0 ≤ Ewell a (-z) := (Ewell_pos a (-z)).le
      have hU' : Real.sqrt (ut pcU a (-z) ^ 2 + (kappaBal a * deriv (pcU a) (-z)) ^ 2 / k2 a z) ≤
          C0 * (Ewell a (-z) * Mbal a z) :=
        hU.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hEnn hMnn))
      have hV' : Real.sqrt (vt pcV a (-z) ^ 2 + (cV a * deriv (pcV a) (-z)) ^ 2 / k2 a z) ≤
          C0 * ((Ewell a (-z))⁻¹ * Mbal a z) :=
        hV.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (inv_nonneg.mpr hEnn) hMnn))
      obtain ⟨hU0, hU1⟩ := abs_and_deriv_of_sqrt_bound hkpos hh hB hkB hU'
      obtain ⟨hV0, hV1⟩ := abs_and_deriv_of_sqrt_bound hkpos hh hB hkB hV'
      have hEm : Eminus a z = Ewell a (-z) := by simp [Eminus, ha0, abs_of_nonpos hz0]
      rw [hEm, pcMinus_zero_eq, pcMinus_one_eq_of_nonpos ha0, hd_U_neg, hd_V_neg]
      simp only [abs_neg, neg_mul]
      have hVt : |cV a * pcV a (-z)| = |vt pcV a (-z)| := by simp [vt, cV, mul_assoc]
      have hUt : |kappaBal a * pcU a (-z)| = |ut pcU a (-z)| := rfl
      rw [hUt, hVt, mul_assoc K, mul_assoc K]
      exact ⟨hU0.trans (h1K _ (mul_nonneg hEnn hMnn)),
        hV0.trans (h1K _ (mul_nonneg (inv_nonneg.mpr hEnn) hMnn)),
        hU1.trans (hBK _ (mul_nonneg hEnn hMnn)),
        hV1.trans (hBK _ (mul_nonneg (inv_nonneg.mpr hEnn) hMnn))⟩
    · have ha' : 0 < a := not_le.mp ha0
      obtain ⟨h1, h2⟩ := hb a ha' z
      have hEnn : 0 ≤ Ebar a z := (Ebar_pos a z).le
      have h1' : Real.sqrt ((kappaBal a * pcU a z) ^ 2 + (kappaBal a * deriv (pcU a) z) ^ 2 / k2 a z) ≤
          C0 * (Ebar a z * Mbal a z) :=
        h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hEnn hMnn))
      have h2' : Real.sqrt ((kappaBal a * pcU a (-z)) ^ 2 + (kappaBal a * deriv (pcU a) (-z)) ^ 2 / k2 a z) ≤
          C0 * ((Ebar a z)⁻¹ * Mbal a z) := by
        refine (le_of_eq ?_).trans (h2.trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (inv_nonneg.mpr hEnn) hMnn)))
        congr 2; rw [hd_neg_U]; ring
      obtain ⟨h10, h11⟩ := abs_and_deriv_of_sqrt_bound hkpos hh hB hkB h1'
      obtain ⟨h20, h21⟩ := abs_and_deriv_of_sqrt_bound hkpos hh hB hkB h2'
      have hEm : Eminus a z = (Ebar a z)⁻¹ := by simp [Eminus, ha0]
      rw [hEm, inv_inv, pcMinus_zero_eq, pcMinus_one_eq_of_pos ha', hd_U_neg, hd_U_pos]
      simp only [abs_neg, neg_mul, mul_assoc K]
      exact ⟨h20.trans (h1K _ (mul_nonneg (inv_nonneg.mpr hEnn) hMnn)),
        h10.trans (h1K _ (mul_nonneg hEnn hMnn)),
        h21.trans (hBK _ (mul_nonneg (inv_nonneg.mpr hEnn) hMnn)),
        h11.trans (hBK _ (mul_nonneg hEnn hMnn))⟩
  · -- `pcSwap` on `0 ≤ ζ`
    intro h ζ a hh hh1 hζ ha hζ0
    set z := ζ / Real.sqrt h
    have hz0 : 0 ≤ z := div_nonneg hζ0 (Real.sqrt_nonneg h)
    have hkB : h * k2 a z ≤ B := pc_h_mul_k2_le hh hh1 hCZ hCa hζ ha
    have hkpos : 0 < k2 a z := k2_pos a z
    have hMnn : 0 ≤ Mbal a z := (Real.rpow_pos_of_pos hkpos _).le
    by_cases ha0 : a ≤ 0
    · obtain ⟨hU, hV⟩ := hw a ha0 z hz0
      have hEnn : 0 ≤ Ewell a z := (Ewell_pos a z).le
      have hU' : Real.sqrt (ut pcU a z ^ 2 + (kappaBal a * deriv (pcU a) z) ^ 2 / k2 a z) ≤
          C0 * (Ewell a z * Mbal a z) :=
        hU.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hEnn hMnn))
      have hV' : Real.sqrt (vt pcV a z ^ 2 + (cV a * deriv (pcV a) z) ^ 2 / k2 a z) ≤
          C0 * ((Ewell a z)⁻¹ * Mbal a z) :=
        hV.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (inv_nonneg.mpr hEnn) hMnn))
      obtain ⟨hU0, hU1⟩ := abs_and_deriv_of_sqrt_bound hkpos hh hB hkB hU'
      obtain ⟨hV0, hV1⟩ := abs_and_deriv_of_sqrt_bound hkpos hh hB hkB hV'
      have hEs : Eswap a z = (Ewell a z)⁻¹ := by simp [Eswap, ha0, abs_of_nonneg hz0]
      rw [hEs, inv_inv, pcSwap_zero_eq_of_nonpos ha0, pcSwap_one_eq, hd_V_pos, hd_U_pos]
      simp only [abs_neg, neg_mul]
      have hVt : |cV a * pcV a z| = |vt pcV a z| := by simp [vt, cV, mul_assoc]
      have hUt : |kappaBal a * pcU a z| = |ut pcU a z| := rfl
      rw [hUt, hVt, mul_assoc K, mul_assoc K]
      exact ⟨hV0.trans (h1K _ (mul_nonneg (inv_nonneg.mpr hEnn) hMnn)),
        hU0.trans (h1K _ (mul_nonneg hEnn hMnn)),
        hV1.trans (hBK _ (mul_nonneg (inv_nonneg.mpr hEnn) hMnn)),
        hU1.trans (hBK _ (mul_nonneg hEnn hMnn))⟩
    · have ha' : 0 < a := not_le.mp ha0
      obtain ⟨h1, h2⟩ := hb a ha' z
      have hEnn : 0 ≤ Ebar a z := (Ebar_pos a z).le
      have h1' : Real.sqrt ((kappaBal a * pcU a z) ^ 2 + (kappaBal a * deriv (pcU a) z) ^ 2 / k2 a z) ≤
          C0 * (Ebar a z * Mbal a z) :=
        h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hEnn hMnn))
      have h2' : Real.sqrt ((kappaBal a * pcU a (-z)) ^ 2 + (kappaBal a * deriv (pcU a) (-z)) ^ 2 / k2 a z) ≤
          C0 * ((Ebar a z)⁻¹ * Mbal a z) := by
        refine (le_of_eq ?_).trans (h2.trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (inv_nonneg.mpr hEnn) hMnn)))
        congr 2; rw [hd_neg_U]; ring
      obtain ⟨h10, h11⟩ := abs_and_deriv_of_sqrt_bound hkpos hh hB hkB h1'
      obtain ⟨h20, h21⟩ := abs_and_deriv_of_sqrt_bound hkpos hh hB hkB h2'
      have hEs : Eswap a z = (Ebar a z)⁻¹ := by simp [Eswap, ha0]
      rw [hEs, inv_inv, pcSwap_zero_eq_of_pos ha', pcSwap_one_eq, hd_U_neg, hd_U_pos]
      simp only [abs_neg, neg_mul, mul_assoc K]
      exact ⟨h20.trans (h1K _ (mul_nonneg (inv_nonneg.mpr hEnn) hMnn)),
        h10.trans (h1K _ (mul_nonneg hEnn hMnn)),
        h21.trans (hBK _ (mul_nonneg (inv_nonneg.mpr hEnn) hMnn)),
        h11.trans (hBK _ (mul_nonneg hEnn hMnn))⟩

/-! ### Opposite-sign overlap at `j_2` and `j_2 + 1` via `pcSwap_eq_pcMinus` -/

/-- Inverse of `pcSwap_eq_pcMinus` for `a ≤ 0`: expresses `pcMinus` as a linear combination of `pcSwap`
with coefficients bounded by `√(π/2)` (determinant 1). -/
lemma pcMinus_eq_pcSwap {a : ℝ} (ha : a ≤ 0) (z : ℝ) :
    pcMinus pcU pcV a 0 z =
      Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * a) * pcSwap pcU pcV a 0 z +
        Real.sin (Real.pi * a) * pcSwap pcU pcV a 1 z ∧
    pcMinus pcU pcV a 1 z =
      -Real.sin (Real.pi * a) * pcSwap pcU pcV a 0 z +
        Real.sqrt (Real.pi / 2) * Real.cos (Real.pi * a) * pcSwap pcU pcV a 1 z := by
  obtain ⟨_, _, hf⟩ := parabolicCylinderFacts
  obtain ⟨h0, h1⟩ := pcSwap_eq_pcMinus hf ha z
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * a)
  have hsq : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp
    rw [this, Real.sqrt_one]
  constructor
  · rw [h0, h1]
    linear_combination -pcMinus pcU pcV a 0 z * (Real.cos (Real.pi * a) ^ 2 * hsq + hsc) +
      pcMinus pcU pcV a 0 z * (Real.cos (Real.pi * a) ^ 2 + 1)
  · rw [h0, h1]
    linear_combination -pcMinus pcU pcV a 1 z * (Real.cos (Real.pi * a) ^ 2 * hsq + hsc) +
      pcMinus pcU pcV a 1 z * (Real.cos (Real.pi * a) ^ 2 + 1)

/-- Derivative version of `pcSwap_eq_pcMinus` and `pcMinus_eq_pcSwap` for `a ≤ 0`. -/
lemma deriv_pcSwap_eq_pcMinus {a : ℝ} (ha : a ≤ 0) (z : ℝ) :
    deriv (pcSwap pcU pcV a 0) z =
      Real.sqrt (Real.pi / 2) * Real.cos (Real.pi * a) * deriv (pcMinus pcU pcV a 0) z -
        Real.sin (Real.pi * a) * deriv (pcMinus pcU pcV a 1) z ∧
    deriv (pcSwap pcU pcV a 1) z =
      Real.sin (Real.pi * a) * deriv (pcMinus pcU pcV a 0) z +
        Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * a) * deriv (pcMinus pcU pcV a 1) z := by
  obtain ⟨_, _, hf⟩ := parabolicCylinderFacts
  have hd0 := ((pcMinus_odePair a 0).choose_spec.ladder_facts).1 z
  have hd1 := ((pcMinus_odePair a 1).choose_spec.ladder_facts).1 z
  have hf0 : pcSwap pcU pcV a 0 = fun w =>
      Real.sqrt (Real.pi / 2) * Real.cos (Real.pi * a) * pcMinus pcU pcV a 0 w -
        Real.sin (Real.pi * a) * pcMinus pcU pcV a 1 w :=
    funext fun w => (pcSwap_eq_pcMinus hf ha w).1
  have hf1 : pcSwap pcU pcV a 1 = fun w =>
      Real.sin (Real.pi * a) * pcMinus pcU pcV a 0 w +
        Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * a) * pcMinus pcU pcV a 1 w :=
    funext fun w => (pcSwap_eq_pcMinus hf ha w).2
  constructor
  · rw [hf0]; exact ((hd0.const_mul _).sub (hd1.const_mul _)).deriv
  · rw [hf1]; exact ((hd0.const_mul _).add (hd1.const_mul _)).deriv

lemma deriv_pcMinus_eq_pcSwap {a : ℝ} (ha : a ≤ 0) (z : ℝ) :
    deriv (pcMinus pcU pcV a 0) z =
      Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * a) * deriv (pcSwap pcU pcV a 0) z +
        Real.sin (Real.pi * a) * deriv (pcSwap pcU pcV a 1) z ∧
    deriv (pcMinus pcU pcV a 1) z =
      -Real.sin (Real.pi * a) * deriv (pcSwap pcU pcV a 0) z +
        Real.sqrt (Real.pi / 2) * Real.cos (Real.pi * a) * deriv (pcSwap pcU pcV a 1) z := by
  have hd0 := ((pcSwap_odePair a 0).choose_spec.ladder_facts).1 z
  have hd1 := ((pcSwap_odePair a 1).choose_spec.ladder_facts).1 z
  have hf0 : pcMinus pcU pcV a 0 = fun w =>
      Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * a) * pcSwap pcU pcV a 0 w +
        Real.sin (Real.pi * a) * pcSwap pcU pcV a 1 w :=
    funext fun w => (pcMinus_eq_pcSwap ha w).1
  have hf1 : pcMinus pcU pcV a 1 = fun w =>
      -Real.sin (Real.pi * a) * pcSwap pcU pcV a 0 w +
        Real.sqrt (Real.pi / 2) * Real.cos (Real.pi * a) * pcSwap pcU pcV a 1 w :=
    funext fun w => (pcMinus_eq_pcSwap ha w).2
  constructor
  · rw [hf0]; exact ((hd0.const_mul _).add (hd1.const_mul _)).deriv
  · rw [hf1]; exact ((hd0.const_mul _).add (hd1.const_mul _)).deriv

/-- Bounding a linear combination `|c1 * x + c2 * y|` when `|c1|, |c2| ≤ 2`, `|x| ≤ K * E * M`,
`|y| ≤ K * E⁻¹ * M`, and `r ≤ E ≤ 1` (`0 < r ≤ 1`), giving `|c1 * x + c2 * y| ≤ (4 / r^2) * K * E^{±1} * M`. -/
lemma lincomb_overlap_bound {c1 c2 x y K E M r : ℝ} (hK : 0 ≤ K) (hE : 0 < E) (hE1 : E ≤ 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hrE : r ≤ E) (hM : 0 ≤ M)
    (hc1 : |c1| ≤ 2) (hc2 : |c2| ≤ 2) (hx : |x| ≤ K * E * M) (hy : |y| ≤ K * E⁻¹ * M) :
    |c1 * x + c2 * y| ≤ (4 / r ^ 2) * K * E * M ∧ |c1 * x + c2 * y| ≤ (4 / r ^ 2) * K * E⁻¹ * M := by
  have hEinv : E⁻¹ ≤ r⁻¹ := (inv_le_inv₀ hE hr).mpr hrE
  have hEinv_ge : 1 ≤ E⁻¹ := one_le_inv₀ hE |>.mpr hE1
  have h1 : |c1 * x + c2 * y| ≤ 4 * r⁻¹ * K * M := by
    calc |c1 * x + c2 * y| ≤ |c1| * |x| + |c2| * |y| := by
          simpa [abs_mul] using abs_add_le (c1 * x) (c2 * y)
      _ ≤ 2 * (K * E * M) + 2 * (K * E⁻¹ * M) :=
          add_le_add (mul_le_mul hc1 hx (abs_nonneg _) (by norm_num))
            (mul_le_mul hc2 hy (abs_nonneg _) (by norm_num))
      _ ≤ 2 * (K * r⁻¹ * M) + 2 * (K * r⁻¹ * M) := by
          have hEr : E ≤ r⁻¹ := hE1.trans (one_le_inv₀ hr |>.mpr hr1)
          have t1 : K * E * M ≤ K * r⁻¹ * M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEr hK) hM
          have t2 : K * E⁻¹ * M ≤ K * r⁻¹ * M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEinv hK) hM
          linarith
      _ = 4 * r⁻¹ * K * M := by ring
  have h4r : 4 * r⁻¹ ≤ (4 / r ^ 2) * E := by
    have : 4 * r ≤ 4 * E := by linarith
    calc 4 * r⁻¹ = (4 * r) / r ^ 2 := by field_simp [hr.ne']
      _ ≤ (4 * E) / r ^ 2 := div_le_div_of_nonneg_right this (sq_nonneg r)
      _ = (4 / r ^ 2) * E := by ring
  have h4r' : 4 * r⁻¹ ≤ (4 / r ^ 2) * E⁻¹ := h4r.trans (by nlinarith [hE1, hEinv_ge, div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg r)])
  exact ⟨h1.trans (by nlinarith [mul_nonneg hK hM]), h1.trans (by nlinarith [mul_nonneg hK hM])⟩

lemma sqrt_pi_div_two_le_two : Real.sqrt (Real.pi / 2) ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]

lemma sqrt_two_div_pi_le_two : Real.sqrt (2 / Real.pi) ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]

lemma mul_le_mul_right3 {a b c d : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : a * c * d ≤ b * c * d :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hc) hd

lemma mul_le_mul_right2 {a b c d : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : a * c * d ≤ b * (c * d) := by
  rw [← mul_assoc]; exact mul_le_mul_right3 hab hc hd

lemma mul_rho_le {r x K W M : ℝ} (hr : 0 ≤ r) (h : x ≤ K * W * M) : r * x ≤ K * r * W * M := by
  have h1 : K * r * W * M = r * (K * W * M) := by ring
  rw [h1]; exact mul_le_mul_of_nonneg_left h hr

/-! ### Complete `EnvRows` for `(softChain ...).rescale1 lam` -/

set_option maxHeartbeats 600000 in
/-- **Uniform `EnvRows` constant for the rescaled three-patch soft chain**:
given uniform bounds on `Y`, `ζ`, `μ_0`, `μ_2`, `cF`, `cz1`, `dp`, and a uniform upper bound `Mf` on
the forbidden integrand `f` on `[u_c - 3 η / 2, u_c - η / 2]`, there exists `Kw > 0` such that
`(softChain ...).rescale1 lam` satisfies `EnvRows Kw (F.step N)`. -/
theorem exists_softChain_envRows {Par : Type*} (F : SymbolFamily Par)
    {η cF CY CZ Cmu cz1 dp Mf : ℝ}
    (hη : 0 < η) (hcF : 0 < cF) (hCY : 0 ≤ CY) (hCZ : 0 ≤ CZ) (hCmu : 0 ≤ Cmu)
    (hcz1 : 0 < cz1) (hdp : 0 < dp) (hMf : 0 ≤ Mf) :
    ∃ Kw : ℝ, 0 < Kw ∧
      ∀ (uc Fstar : ℝ) (Yf g0W ζf g0PC f : ℝ → ℝ) (muS : ℕ → ℝ) (μ : Par) (X : ℝ) (N : ℕ),
        let h := F.step N
        h ≤ 1 → h ≤ F.L → h ≤ η / 4 →
        0 < uc - 2 * η → uc + 2 * η + h < F.L →
        5 / 2 * h ≤ uc - η →
        (∀ u ∈ Set.Icc (0 : ℝ) (uc - η / 2), 4 * u + cF ≤ Yf u ^ 2 ∧ 0 < Yf u ∧ Yf u ≤ CY) →
        (∀ u ∈ Set.Icc (0 : ℝ) (uc - η / 2),
          (∫ v in u..(Yf u ^ 2 / 4), arccoshR (Yf u / (2 * Real.sqrt v))) = Fstar + ∫ v in u..(uc - η / 2), f v) →
        (∀ u ∈ Set.Ioc (0 : ℝ) (uc - η / 2), IntervalIntegrable f MeasureTheory.volume u (uc - η / 2)) →
        (∀ v ∈ Set.Ioc (0 : ℝ) (uc - η / 2), 0 ≤ f v) →
        (∀ v ∈ Set.Icc (uc - 3 * η / 2) (uc - η / 2), f v ≤ Mf) →
        (∀ x ∈ Set.Icc (-(2 * η)) (2 * η), |ζf x| ≤ CZ) →
        (∀ x1 ∈ Set.Icc (-(2 * η)) (2 * η), ∀ x2 ∈ Set.Icc (-(2 * η)) (2 * η), x1 ≤ x2 →
          0 ≤ ζf x2 - ζf x1 ∧ ζf x2 - ζf x1 ≤ dp * (x2 - x1)) →
        (∀ x ∈ Set.Icc (-(2 * η)) (-(η / 4)), ζf x < 0) →
        (∀ x ∈ Set.Icc (η / 4) (2 * η), 0 < ζf x) →
        |muS 0| ≤ Cmu → |muS 1| ≤ Cmu →
        (∀ x ∈ Set.Icc (-(2 * η)) (-(η / 4)), cz1 / 2 ≤ ζf x ^ 2 - 4 * muEvenPoly muS 2 h) →
        ((softChain F uc η Yf g0W ζf muS g0PC μ X N).rescale1
          (softLamVal h (weberNR (uc - η) h) (Yf (uNode h (weberNR (uc - η) h)))
            (-(muEvenPoly muS 2 h / h))
            (ζf (uNode h (weberNR (uc - η) h) - uc)))).EnvRows Kw h := by
  obtain ⟨Kw_w, hKw_w, hWeb⟩ := weber_env_row F.L CY F.L
  set Ca := 2 * Cmu
  have hCa : 0 ≤ Ca := by positivity
  obtain ⟨Kpc, hKpc, hPCm, hPCs⟩ := pc_pair_env_bounds CZ Ca hCZ hCa
  set Bpc := max (CZ ^ 2 / 4 + Ca) (Ca + 1)
  have hBpc : 0 < Bpc := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set Bweb := max (CY ^ 2 / 4 + F.L) (F.L + 1)
  have hBweb : 0 < Bweb := lt_of_lt_of_le (by linarith [F.L_pos]) (le_max_right _ _)
  -- Overlap factors:
  -- 1. At `j_2, j_2 + 1`: `r = exp(-dp^2 / 4)`
  set r2 := Real.exp (-(dp ^ 2 / 4))
  have hr2_pos : 0 < r2 := Real.exp_pos _
  have hr2_le1 : r2 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set F2 := 4 / r2 ^ 2
  have hF2_ge1 : 1 ≤ F2 := by
    rw [one_le_div (sq_pos_of_pos hr2_pos)]; nlinarith [hr2_pos, hr2_le1]
  -- 2. At `j_1` (patch 2): `Mbal_PC / Mbal_Web ≤ (8 * Bweb / cz1)^{1/4}`
  set CM1 := (8 * Bweb / cz1) ^ ((1 : ℝ) / 4)
  have hCM1_pos : 0 < CM1 := Real.rpow_pos_of_pos (by positivity) _
  -- 3. At `j_1 + 1` (patch 1): weight ratio `≤ max (exp Mf) (exp (dp * (CZ/2 + √Ca)))`, `M_Web / M_PC ≤ (4 * Bpc / cF)^{1/4}`
  set CW1 := max (Real.exp Mf) (Real.exp (dp * (CZ / 2 + Real.sqrt Ca)))
  have hCW1_pos : 0 < CW1 := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  set CM1' := (4 * Bpc / cF) ^ ((1 : ℝ) / 4)
  have hCM1'_pos : 0 < CM1' := Real.rpow_pos_of_pos (by positivity) _
  set Kw := max (Kw_w * max 1 (CW1 * CM1')) (Kpc * max F2 (max 1 CM1))
  have hKw_pos : 0 < Kw := by positivity
  refine ⟨Kw, hKw_pos, ?_⟩
  intro uc Fstar Yf g0W ζf g0PC f muS μ X N h hh1 hhL hhη huc0 hucL h52 hY hmatch hint hnn hfM hζB hζL hneg hpos hm0 hm1 hcz
  have hh : 0 < h := FormalResearch.JB.stepSize_pos F.L_pos N
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  set j1 := weberNR (uc - η) h
  set j2 := softJ2 ζf uc η h
  set nr := weberNR (uc + 2 * η) h
  set μh := muEvenPoly muS 2
  set a := -(μh h / h)
  set lam := softLamVal h j1 (Yf (uNode h j1)) a (ζf (uNode h j1 - uc))
  have hlam_pos : 0 < lam := div_pos (Ewell_pos _ _) (Eminus_pos _ _)
  have hj1_ge2 : 2 ≤ j1 := two_le_weberNR hh h52
  obtain ⟨hj12, hj2nr, hζj2_le, hζj2_gt, _, _⟩ := softJ2_spec (uc := uc) hh hη hhη hneg hpos
  have hu_step : ∀ k : ℤ, uNode h (k + 1) = uNode h k + h := fun k => by unfold uNode; push_cast; ring
  have hu_mono : ∀ {p q : ℤ}, p ≤ q → uNode h p ≤ uNode h q := fun {p q} hpq => by
    unfold uNode
    have hle : (p : ℝ) ≤ q := by exact_mod_cast hpq
    nlinarith only [hle, hh]
  have hu_j1_le : uNode h j1 ≤ uc - η := uNode_weberNR_le hh
  have hu_j1_gt : uc - η < uNode h (j1 + 1) := lt_uNode_weberNR_succ hh
  have hu_nr_le : uNode h nr ≤ uc + 2 * η := uNode_weberNR_le hh
  -- `|a| ≤ Ca / h`
  have ha_bd : |a| ≤ Ca / h := by
    have hμ : |μh h| ≤ Ca := by
      have e : μh h = muS 0 + h ^ 2 * muS 1 := by
        unfold μh muEvenPoly
        have hI : Finset.Icc 1 (2 / 2) = {1} := by decide
        rw [hI, Finset.sum_singleton, mul_one]
      rw [e]
      have hh2 : h ^ 2 ≤ 1 := by nlinarith
      calc |muS 0 + h ^ 2 * muS 1| ≤ |muS 0| + |h ^ 2 * muS 1| := abs_add_le _ _
        _ = |muS 0| + h ^ 2 * |muS 1| := by rw [abs_mul, abs_of_pos (sq_pos_of_pos hh)]
        _ ≤ Cmu + 1 * Cmu := add_le_add hm0 (mul_le_mul hh2 hm1 (abs_nonneg _) zero_le_one)
        _ = Ca := by ring
    unfold a; rw [abs_neg, abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right hμ hh.le
  have hnode_collar : ∀ k : ℤ, j1 ≤ k → k ≤ nr → uNode h k - uc ∈ Set.Icc (-(2 * η)) (2 * η) := fun k hk1 hk2 => by
    have h1 : uc - η - h < uNode h j1 := by linarith [hu_step j1]
    exact ⟨by linarith [hu_mono hk1], by linarith [hu_mono hk2]⟩
  have hζ_le0 : ∀ k : ℤ, j1 ≤ k → k ≤ j2 → ζf (uNode h k - uc) ≤ 0 := fun k hk1 hk2 => by
    have hm := (hζL _ (hnode_collar k hk1 (by omega)) _ (hnode_collar j2 hj12.le (by omega))
      (by linarith [hu_mono hk2])).1
    linarith
  have hζ_ge0 : ∀ k : ℤ, j2 < k → k ≤ nr → 0 ≤ ζf (uNode h k - uc) := fun k hk1 hk2 => by
    have hm := (hζL _ (hnode_collar (j2 + 1) (by omega) (by omega)) _ (hnode_collar k (by omega) hk2)
      (by linarith [hu_mono (by omega : j2 + 1 ≤ k)])).1
    linarith
  -- `M` comparisons at `j_1` (`M_PC ≤ CM1 * M_Web`) and `j_1 + 1` (`M_Web ≤ CM1' * M_PC`)
  have hM_j1 : Mbal a (ζf (uNode h j1 - uc) / Real.sqrt h) ≤
      CM1 * Mbal (-((j1 : ℝ) + 1 / 2)) (Yf (uNode h j1) / Real.sqrt h) := by
    have hj10 : 0 ≤ j1 := by omega
    have huk0 : 0 ≤ uNode h j1 := by
      unfold uNode
      have hj10' : (0 : ℝ) ≤ j1 := by exact_mod_cast hj10
      positivity
    have hYj1 := hY (uNode h j1) ⟨huk0, by linarith⟩
    have haW : |-((j1 : ℝ) + 1 / 2)| ≤ F.L / h := by
      have hj10' : (0 : ℝ) ≤ j1 := by exact_mod_cast hj10
      rw [abs_neg, abs_of_pos (by linarith)]
      rw [le_div_iff₀ hh]; exact le_trans hu_j1_le (by linarith)
    have hk_web : h * k2 (-((j1 : ℝ) + 1 / 2)) (Yf (uNode h j1) / Real.sqrt h) ≤ Bweb :=
      pc_h_mul_k2_le hh hh1 hCY F.L_pos.le (by rw [abs_of_pos hYj1.2.1]; exact hYj1.2.2) haW
    have hx_in : uNode h j1 - uc ∈ Set.Icc (-(2 * η)) (-(η / 4)) :=
      ⟨by linarith [hu_step j1], by linarith⟩
    have hcz_j1 : cz1 / 2 ≤ ζf (uNode h j1 - uc) ^ 2 - 4 * μh h := hcz _ hx_in
    have hk_pc : cz1 / 8 ≤ h * k2 a (ζf (uNode h j1 - uc) / Real.sqrt h) := by
      have h1 : |(ζf (uNode h j1 - uc) / Real.sqrt h) ^ 2 / 4 + a| ≤
          k2 a (ζf (uNode h j1 - uc) / Real.sqrt h) := le_max_left _ _
      have e : h * ((ζf (uNode h j1 - uc) / Real.sqrt h) ^ 2 / 4 + a) =
          (ζf (uNode h j1 - uc) ^ 2 - 4 * μh h) / 4 := by
        unfold a; rw [div_pow, Real.sq_sqrt hh.le]; field_simp [hh.ne']; ring
      calc cz1 / 8 ≤ (ζf (uNode h j1 - uc) ^ 2 - 4 * μh h) / 4 := by linarith
        _ = h * ((ζf (uNode h j1 - uc) / Real.sqrt h) ^ 2 / 4 + a) := e.symm
        _ ≤ h * |(ζf (uNode h j1 - uc) / Real.sqrt h) ^ 2 / 4 + a| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hh.le
        _ ≤ h * k2 a (ζf (uNode h j1 - uc) / Real.sqrt h) := mul_le_mul_of_nonneg_left h1 hh.le
    have hkp := k2_pos a (ζf (uNode h j1 - uc) / Real.sqrt h)
    have hkw := k2_pos (-((j1 : ℝ) + 1 / 2)) (Yf (uNode h j1) / Real.sqrt h)
    have hrat : k2 (-((j1 : ℝ) + 1 / 2)) (Yf (uNode h j1) / Real.sqrt h) ≤
        (8 * Bweb / cz1) * k2 a (ζf (uNode h j1 - uc) / Real.sqrt h) := by
      have : h * k2 (-((j1 : ℝ) + 1 / 2)) (Yf (uNode h j1) / Real.sqrt h) ≤
          (8 * Bweb / cz1) * (h * k2 a (ζf (uNode h j1 - uc) / Real.sqrt h)) := by
        calc _ ≤ Bweb := hk_web
          _ = (8 * Bweb / cz1) * (cz1 / 8) := by field_simp [hcz1.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hk_pc (by positivity)
      nlinarith only [this, hh]
    unfold Mbal
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by norm_num, Real.rpow_neg hkp.le, Real.rpow_neg hkw.le]
    have hrpow := Real.rpow_le_rpow hkw.le hrat (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (by positivity) hkp.le] at hrpow
    have h1 : 0 < k2 a (ζf (uNode h j1 - uc) / Real.sqrt h) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hkp _
    have h2 : 0 < k2 (-((j1 : ℝ) + 1 / 2)) (Yf (uNode h j1) / Real.sqrt h) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hkw _
    rw [inv_le_iff_one_le_mul₀ h1]
    calc (1 : ℝ) = k2 (-((j1 : ℝ) + 1 / 2)) (Yf (uNode h j1) / Real.sqrt h) ^ ((1 : ℝ) / 4) *
          (k2 (-((j1 : ℝ) + 1 / 2)) (Yf (uNode h j1) / Real.sqrt h) ^ ((1 : ℝ) / 4))⁻¹ := (mul_inv_cancel₀ h2.ne').symm
      _ ≤ (CM1 * k2 a (ζf (uNode h j1 - uc) / Real.sqrt h) ^ ((1 : ℝ) / 4)) *
          (k2 (-((j1 : ℝ) + 1 / 2)) (Yf (uNode h j1) / Real.sqrt h) ^ ((1 : ℝ) / 4))⁻¹ :=
          mul_le_mul_of_nonneg_right hrpow (inv_nonneg.mpr h2.le)
      _ = CM1 * (k2 (-((j1 : ℝ) + 1 / 2)) (Yf (uNode h j1) / Real.sqrt h) ^ ((1 : ℝ) / 4))⁻¹ *
          k2 a (ζf (uNode h j1 - uc) / Real.sqrt h) ^ ((1 : ℝ) / 4) := by ring
  have hM_j1p : Mbal (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) (Yf (uNode h (j1 + 1)) / Real.sqrt h) ≤
      CM1' * Mbal a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h) := by
    have hj1p0 : 0 ≤ j1 + 1 := by omega
    have hu_j1p_in : uNode h (j1 + 1) ∈ Set.Icc (0 : ℝ) (uc - η / 2) := by
      refine ⟨?_, by rw [hu_step]; linarith⟩
      unfold uNode
      have h0' : (0 : ℝ) ≤ (j1 + 1 : ℤ) := by exact_mod_cast hj1p0
      positivity
    have hYj1p := hY (uNode h (j1 + 1)) hu_j1p_in
    have hk_pc : h * k2 a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h) ≤ Bpc :=
      pc_h_mul_k2_le hh hh1 hCZ hCa (hζB _ (hnode_collar (j1 + 1) (by omega) (by omega))) ha_bd
    have hk_web : cF / 4 ≤ h * k2 (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) (Yf (uNode h (j1 + 1)) / Real.sqrt h) := by
      have h1 : |(Yf (uNode h (j1 + 1)) / Real.sqrt h) ^ 2 / 4 + -(((j1 + 1 : ℤ) : ℝ) + 1 / 2)| ≤
          k2 (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) (Yf (uNode h (j1 + 1)) / Real.sqrt h) := le_max_left _ _
      have e : h * ((Yf (uNode h (j1 + 1)) / Real.sqrt h) ^ 2 / 4 + -(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) =
          (Yf (uNode h (j1 + 1)) ^ 2 - 4 * uNode h (j1 + 1)) / 4 := by
        unfold uNode; rw [div_pow, Real.sq_sqrt hh.le]; field_simp [hh.ne']; ring
      calc cF / 4 ≤ (Yf (uNode h (j1 + 1)) ^ 2 - 4 * uNode h (j1 + 1)) / 4 := by linarith [hYj1p.1]
        _ = h * ((Yf (uNode h (j1 + 1)) / Real.sqrt h) ^ 2 / 4 + -(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) := e.symm
        _ ≤ h * |(Yf (uNode h (j1 + 1)) / Real.sqrt h) ^ 2 / 4 + -(((j1 + 1 : ℤ) : ℝ) + 1 / 2)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hh.le
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hh.le
    have hkp := k2_pos a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h)
    have hkw := k2_pos (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) (Yf (uNode h (j1 + 1)) / Real.sqrt h)
    have hrat : k2 a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h) ≤
        (4 * Bpc / cF) * k2 (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) (Yf (uNode h (j1 + 1)) / Real.sqrt h) := by
      have : h * k2 a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h) ≤
          (4 * Bpc / cF) * (h * k2 (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) (Yf (uNode h (j1 + 1)) / Real.sqrt h)) := by
        calc _ ≤ Bpc := hk_pc
          _ = (4 * Bpc / cF) * (cF / 4) := by field_simp [hcF.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hk_web (by positivity)
      nlinarith only [this, hh]
    unfold Mbal
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by norm_num, Real.rpow_neg hkp.le, Real.rpow_neg hkw.le]
    have hrpow := Real.rpow_le_rpow hkp.le hrat (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (by positivity) hkw.le] at hrpow
    have h1 : 0 < k2 (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) (Yf (uNode h (j1 + 1)) / Real.sqrt h) ^ ((1 : ℝ) / 4) :=
      Real.rpow_pos_of_pos hkw _
    have h2 : 0 < k2 a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hkp _
    rw [inv_le_iff_one_le_mul₀ h1]
    calc (1 : ℝ) = k2 a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h) ^ ((1 : ℝ) / 4) *
          (k2 a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h) ^ ((1 : ℝ) / 4))⁻¹ := (mul_inv_cancel₀ h2.ne').symm
      _ ≤ (CM1' * k2 (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) (Yf (uNode h (j1 + 1)) / Real.sqrt h) ^ ((1 : ℝ) / 4)) *
          (k2 a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h) ^ ((1 : ℝ) / 4))⁻¹ :=
          mul_le_mul_of_nonneg_right hrpow (inv_nonneg.mpr h2.le)
      _ = CM1' * (k2 a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h) ^ ((1 : ℝ) / 4))⁻¹ *
          k2 (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) (Yf (uNode h (j1 + 1)) / Real.sqrt h) ^ ((1 : ℝ) / 4) := by ring
  -- One-step weight comparability at `j_1 + 1` for patch 1:
  -- `E_Web(j_1 + 1) / lam ≤ CW1 * E_-(j_1 + 1)` and `lam / E_Web(j_1 + 1) ≤ CW1 / E_-(j_1 + 1)`
  have hW_j1p :
      Ewell (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) |Yf (uNode h (j1 + 1)) / Real.sqrt h| / lam ≤
        CW1 * Eminus a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h) ∧
      (Ewell (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) |Yf (uNode h (j1 + 1)) / Real.sqrt h| / lam)⁻¹ ≤
        CW1 * (Eminus a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h))⁻¹ := by
    have hj10 : 0 ≤ j1 := by omega
    have hu0 : 0 < uNode h j1 := by
      unfold uNode
      have hj10' : (0 : ℝ) ≤ j1 := by exact_mod_cast hj10
      positivity
    have hu1 : 0 < uNode h (j1 + 1) := by rw [hu_step]; linarith
    have hu_le : uNode h (j1 + 1) ≤ uc - η / 2 := by rw [hu_step]; linarith
    have hrep : ∀ u, 0 < u → u ≤ uc - η / 2 →
        Ewell (-(u / h)) |Yf u / Real.sqrt h| = Real.exp (-((Fstar + ∫ v in u..(uc - η / 2), f v) / h)) := by
      intro u hu_p hu_u
      obtain ⟨h4, hYp, _⟩ := hY u ⟨hu_p.le, hu_u⟩
      have h4' : 4 * u ≤ Yf u ^ 2 := by linarith
      rw [abs_div, abs_of_pos hs, abs_of_pos hYp, ewell_forb_eq hh hu_p hYp h4']
      congr 2
      rw [← hmatch u ⟨hu_p.le, hu_u⟩, integral_arccoshR_eq_Fmod hu_p.le hYp h4']
    have hEw_mono : Ewell (-((j1 : ℝ) + 1 / 2)) |Yf (uNode h j1) / Real.sqrt h| ≤
        Ewell (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) |Yf (uNode h (j1 + 1)) / Real.sqrt h| := by
      have key := ewell_soft_mono (h := h) hh (fun u hu => ⟨(hY u hu).1, (hY u hu).2.1⟩) hcF hmatch hint hnn
        hu0 (hu_mono (by omega : j1 ≤ j1 + 1)) hu_le
      simpa only [neg_half_eq hh] using key
    have hEw_ratio : Ewell (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) |Yf (uNode h (j1 + 1)) / Real.sqrt h| ≤
        Real.exp Mf * Ewell (-((j1 : ℝ) + 1 / 2)) |Yf (uNode h j1) / Real.sqrt h| := by
      rw [← neg_half_eq hh j1, ← neg_half_eq hh (j1 + 1),
        hrep (uNode h j1) hu0 (by linarith), hrep (uNode h (j1 + 1)) hu1 hu_le, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hle_u : uNode h j1 ≤ uNode h (j1 + 1) := hu_mono (by omega)
      have hsplit : (∫ v in (uNode h j1)..(uc - η / 2), f v) =
          (∫ v in (uNode h j1)..(uNode h (j1 + 1)), f v) + ∫ v in (uNode h (j1 + 1))..(uc - η / 2), f v :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((hint _ ⟨hu0, by linarith⟩).mono_set (by
            rw [Set.uIcc_of_le hle_u, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc le_rfl hu_le))
          ((hint _ ⟨hu1, hu_le⟩).mono_set (by rw [Set.uIcc_of_le hu_le]))).symm
      have hint1 : IntervalIntegrable f MeasureTheory.volume (uNode h j1) (uNode h (j1 + 1)) :=
        (hint _ ⟨hu0, by linarith⟩).mono_set (by
          rw [Set.uIcc_of_le hle_u, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc le_rfl hu_le)
      have hI : ∫ v in (uNode h j1)..(uNode h (j1 + 1)), f v ≤ h * Mf := by
        have h1 : ∫ v in (uNode h j1)..(uNode h (j1 + 1)), f v ≤ ∫ _ in (uNode h j1)..(uNode h (j1 + 1)), Mf :=
          intervalIntegral.integral_mono_on hle_u hint1 intervalIntegrable_const fun v hv =>
            hfM v ⟨by linarith [hv.1, hu_step j1], by linarith [hv.2]⟩
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        have hsub : uNode h (j1 + 1) - uNode h j1 = h := by rw [hu_step]; ring
        rw [hsub] at h1
        exact h1
      have h2 : (∫ v in (uNode h j1)..(uNode h (j1 + 1)), f v) / h ≤ Mf := by
        rw [div_le_iff₀ hh]; linarith
      have : -((Fstar + ∫ v in (uNode h (j1 + 1))..(uc - η / 2), f v) / h) -
          -((Fstar + ∫ v in (uNode h j1)..(uc - η / 2), f v) / h) =
          (∫ v in (uNode h j1)..(uNode h (j1 + 1)), f v) / h := by rw [hsplit]; ring
      linarith
    have hEm_mono : Eminus a (ζf (uNode h j1 - uc) / Real.sqrt h) ≤
        Eminus a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h) :=
      Eminus_mono a (div_le_div_of_nonneg_right
        (by linarith [(hζL _ (hnode_collar j1 le_rfl (by omega)) _ (hnode_collar (j1 + 1) (by omega) (by omega))
          (by linarith [hu_step j1])).1]) hs.le)
        (div_nonpos_of_nonpos_of_nonneg (hζ_le0 (j1 + 1) (by omega) (by omega)) hs.le)
    have hEm_ratio : Eminus a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h) ≤
        Real.exp (dp * (CZ / 2 + Real.sqrt Ca)) * Eminus a (ζf (uNode h j1 - uc) / Real.sqrt h) := by
      have h1 := Eminus_ratio a
        (z1 := ζf (uNode h j1 - uc) / Real.sqrt h) (z2 := ζf (uNode h (j1 + 1) - uc) / Real.sqrt h)
        (div_le_div_of_nonneg_right
          (by linarith [(hζL _ (hnode_collar j1 le_rfl (by omega)) _ (hnode_collar (j1 + 1) (by omega) (by omega))
            (by linarith [hu_step j1])).1]) hs.le)
        (div_nonpos_of_nonpos_of_nonneg (hζ_le0 (j1 + 1) (by omega) (by omega)) hs.le)
      refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Eminus_pos _ _).le)
      have hdiff : ζf (uNode h (j1 + 1) - uc) / Real.sqrt h - ζf (uNode h j1 - uc) / Real.sqrt h ≤ dp * Real.sqrt h := by
        have hd := (hζL _ (hnode_collar j1 le_rfl (by omega)) _ (hnode_collar (j1 + 1) (by omega) (by omega))
          (by linarith [hu_step j1])).2
        have hsub : uNode h (j1 + 1) - uc - (uNode h j1 - uc) = h := by rw [hu_step]; ring
        rw [hsub] at hd
        rw [← sub_div, div_le_iff₀ hs]
        have : dp * Real.sqrt h * Real.sqrt h = dp * h := by rw [mul_assoc, Real.mul_self_sqrt hh.le]
        linarith
      have hdiff_nn : 0 ≤ ζf (uNode h (j1 + 1) - uc) / Real.sqrt h - ζf (uNode h j1 - uc) / Real.sqrt h := by
        rw [sub_nonneg]
        exact div_le_div_of_nonneg_right
          (by linarith [(hζL _ (hnode_collar j1 le_rfl (by omega)) _ (hnode_collar (j1 + 1) (by omega) (by omega))
            (by linarith [hu_step j1])).1]) hs.le
      have hfac : |ζf (uNode h j1 - uc) / Real.sqrt h| / 2 + Real.sqrt (max a 0) ≤
          (CZ / 2 + Real.sqrt Ca) / Real.sqrt h := by
        have ha1 : |ζf (uNode h j1 - uc) / Real.sqrt h| / 2 ≤ CZ / 2 / Real.sqrt h := by
          rw [abs_div, abs_of_pos hs, div_right_comm]
          exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hζB _ (hnode_collar j1 le_rfl (by omega))) (by norm_num)) hs.le
        have ha2 : Real.sqrt (max a 0) ≤ Real.sqrt Ca / Real.sqrt h := by
          rw [← Real.sqrt_div hCa]
          exact Real.sqrt_le_sqrt (max_le ((le_abs_self a).trans ha_bd) (by positivity))
        rw [add_div]; linarith
      calc (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h - ζf (uNode h j1 - uc) / Real.sqrt h) *
            (|ζf (uNode h j1 - uc) / Real.sqrt h| / 2 + Real.sqrt (max a 0))
          ≤ (dp * Real.sqrt h) * ((CZ / 2 + Real.sqrt Ca) / Real.sqrt h) :=
            mul_le_mul hdiff hfac (by positivity) (by positivity)
        _ = dp * (CZ / 2 + Real.sqrt Ca) := by field_simp [hs.ne']
    have hE1p := Ewell_pos (-((j1 : ℝ) + 1 / 2)) |Yf (uNode h j1) / Real.sqrt h|
    have hE2p := Ewell_pos (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) |Yf (uNode h (j1 + 1)) / Real.sqrt h|
    have hEm1p := Eminus_pos a (ζf (uNode h j1 - uc) / Real.sqrt h)
    have hEm2p := Eminus_pos a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h)
    constructor
    · calc Ewell (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) |Yf (uNode h (j1 + 1)) / Real.sqrt h| / lam
          = (Ewell (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) |Yf (uNode h (j1 + 1)) / Real.sqrt h| /
              Ewell (-((j1 : ℝ) + 1 / 2)) |Yf (uNode h j1) / Real.sqrt h|) *
            Eminus a (ζf (uNode h j1 - uc) / Real.sqrt h) := by unfold lam softLamVal; field_simp [hE1p.ne', hEm1p.ne']
        _ ≤ Real.exp Mf * Eminus a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h) :=
            mul_le_mul ((div_le_iff₀ hE1p).mpr hEw_ratio) hEm_mono hEm1p.le (Real.exp_pos _).le
        _ ≤ CW1 * Eminus a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hEm2p.le
    · calc (Ewell (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) |Yf (uNode h (j1 + 1)) / Real.sqrt h| / lam)⁻¹
          = (Ewell (-((j1 : ℝ) + 1 / 2)) |Yf (uNode h j1) / Real.sqrt h| /
              Ewell (-(((j1 + 1 : ℤ) : ℝ) + 1 / 2)) |Yf (uNode h (j1 + 1)) / Real.sqrt h|) *
            (Eminus a (ζf (uNode h j1 - uc) / Real.sqrt h))⁻¹ := by unfold lam softLamVal; field_simp [hE1p.ne', hE2p.ne', hEm1p.ne']
        _ ≤ 1 * (Real.exp (dp * (CZ / 2 + Real.sqrt Ca)) * (Eminus a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h))⁻¹) := by
            refine mul_le_mul ((div_le_one hE2p).mpr hEw_mono) ?_ (inv_nonneg.mpr hEm1p.le) zero_le_one
            rw [inv_le_iff_one_le_mul₀ hEm1p]
            calc (1 : ℝ) = Eminus a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h) *
                  (Eminus a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h))⁻¹ := (mul_inv_cancel₀ hEm2p.ne').symm
              _ ≤ (Real.exp (dp * (CZ / 2 + Real.sqrt Ca)) * Eminus a (ζf (uNode h j1 - uc) / Real.sqrt h)) *
                  (Eminus a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h))⁻¹ :=
                  mul_le_mul_of_nonneg_right hEm_ratio (inv_nonneg.mpr hEm2p.le)
              _ = _ := by ring
        _ ≤ CW1 * (Eminus a (ζf (uNode h (j1 + 1) - uc) / Real.sqrt h))⁻¹ := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hEm2p.le)
  -- Now verify `EnvRows` on all 3 patches
  intro p hp k hk
  simp only [LadderData.rescale1, softChain, Finset.mem_Icc] at hp hk ⊢
  have hstep_eq : F.step N = h := rfl
  simp only [hstep_eq] at hk ⊢
  obtain ⟨hp1, hp3⟩ := hp
  have hρ_pos : 0 < softRho ζf uc (μh h) h j1 k := softRho_pos hh j1 k
  interval_cases p
  · -- Patch 1 (`k ∈ [0, j_1 + 1]`)
    simp only [Nat.sub_self, ↓reduceIte, max_self] at hk ⊢
    obtain ⟨hk0, hkj1p⟩ := hk
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    have hu_in : uNode h (j : ℤ) ∈ Set.Icc (0 : ℝ) (uc - η / 2) :=
      ⟨by unfold uNode; positivity, (hu_mono (by change (j : ℤ) ≤ j1 + 1; exact hkj1p)).trans (by rw [hu_step]; linarith)⟩
    have hYj := hY (uNode h (j : ℤ)) hu_in
    have hW0 := hWeb h (Yf (uNode h (j : ℤ))) j hh hhL
      (by have : ((j : ℝ) + 1 / 2) * h = uNode h (j : ℤ) := by unfold uNode; simp
          rw [this]; linarith [hu_in.2])
      (by rw [abs_of_pos hYj.2.1]; exact hYj.2.2)
    have ew0 := wWeb_zero_apply Yf hh ((j : ℝ) + 1 / 2)
    have ew1 := wWeb_one_apply Yf hh ((j : ℝ) + 1 / 2)
    have hej : ((j : ℤ) : ℝ) = (j : ℝ) := Int.cast_natCast j
    have hu_j : uNode h (j : ℤ) = ((j : ℝ) + 1 / 2) * h := by unfold uNode; rw [hej]
    rw [hu_j] at hW0
    rw [hej]
    have hrf0 : LadderData.rescaleFactor lam 1 0 = lam⁻¹ := by simp [LadderData.rescaleFactor]
    have hrf1 : LadderData.rescaleFactor lam 1 1 = lam := by simp [LadderData.rescaleFactor]
    simp only [Pi.smul_apply, smul_eq_mul, hrf0, hrf1, ew0, ew1,
      Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul, abs_inv, abs_of_pos hlam_pos, abs_of_pos hs]
    have hKw1 : Kw_w ≤ Kw :=
      (le_mul_of_one_le_right hKw_w.le (le_max_left _ _)).trans (le_max_left _ _)
    have hKw2 : Kw_w * (CW1 * CM1') ≤ Kw :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hKw_w.le).trans (le_max_left _ _)
    by_cases hkj : (j : ℤ) ≤ j1
    · change _ ≤ Kw * (if (j : ℤ) ≤ j1 then _ else _) * (if (j : ℤ) ≤ j1 then _ else _) ∧
        _ ≤ Kw * (if (j : ℤ) ≤ j1 then _ else _)⁻¹ * (if (j : ℤ) ≤ j1 then _ else _) ∧
        _ ≤ Kw * _ * (if (j : ℤ) ≤ j1 then _ else _) * (if (j : ℤ) ≤ j1 then _ else _) ∧
        _ ≤ Kw * _ * (if (j : ℤ) ≤ j1 then _ else _)⁻¹ * (if (j : ℤ) ≤ j1 then _ else _)
      simp only [hkj, ↓reduceIte]
      have hE := (Ewell_pos (-((j : ℝ) + 1 / 2)) |Yf (((j : ℝ) + 1 / 2) * h) / Real.sqrt h|).le
      have hM := (Mbal_pos (-((j : ℝ) + 1 / 2)) (Yf (((j : ℝ) + 1 / 2) * h) / Real.sqrt h)).le
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc lam⁻¹ * |ut pcU _ _| ≤ lam⁻¹ * (Kw_w * Ewell _ _ * Mbal _ _) :=
              mul_le_mul_of_nonneg_left hW0.1 (inv_nonneg.mpr hlam_pos.le)
          _ = Kw_w * (Ewell _ _ / lam) * Mbal _ _ := by ring
          _ ≤ Kw * (Ewell _ _ / lam) * Mbal _ _ := mul_le_mul_right3 hKw1 (div_nonneg hE hlam_pos.le) hM
      · calc lam * |vt pcV _ _| ≤ lam * (Kw_w * (Ewell _ _)⁻¹ * Mbal _ _) :=
              mul_le_mul_of_nonneg_left hW0.2.1 hlam_pos.le
          _ = Kw_w * (Ewell _ _ / lam)⁻¹ * Mbal _ _ := by rw [inv_div]; ring
          _ ≤ Kw * (Ewell _ _ / lam)⁻¹ * Mbal _ _ :=
              mul_le_mul_right3 hKw1 (inv_nonneg.mpr (div_nonneg hE hlam_pos.le)) hM
      · refine mul_rho_le hρ_pos.le ?_
        calc lam⁻¹ * (Real.sqrt h * |deriv (ut pcU _) _|) ≤ lam⁻¹ * (Kw_w * Ewell _ _ * Mbal _ _) :=
              mul_le_mul_of_nonneg_left hW0.2.2.1 (inv_nonneg.mpr hlam_pos.le)
          _ = Kw_w * (Ewell _ _ / lam) * Mbal _ _ := by ring
          _ ≤ Kw * (Ewell _ _ / lam) * Mbal _ _ := mul_le_mul_right3 hKw1 (div_nonneg hE hlam_pos.le) hM
      · refine mul_rho_le hρ_pos.le ?_
        calc lam * (Real.sqrt h * |deriv (vt pcV _) _|) ≤ lam * (Kw_w * (Ewell _ _)⁻¹ * Mbal _ _) :=
              mul_le_mul_of_nonneg_left hW0.2.2.2 hlam_pos.le
          _ = Kw_w * (Ewell _ _ / lam)⁻¹ * Mbal _ _ := by rw [inv_div]; ring
          _ ≤ Kw * (Ewell _ _ / lam)⁻¹ * Mbal _ _ :=
              mul_le_mul_right3 hKw1 (inv_nonneg.mpr (div_nonneg hE hlam_pos.le)) hM
    · -- Overlap row `k = j_1 + 1`
      have hjeq : (j : ℤ) = j1 + 1 := by omega
      have hkj2 : (j : ℤ) ≤ j2 := by omega
      change _ ≤ Kw * (if (j : ℤ) ≤ j1 then _ else if (j : ℤ) ≤ j2 then _ else _) * (if (j : ℤ) ≤ j1 then _ else _) ∧
        _ ≤ Kw * (if (j : ℤ) ≤ j1 then _ else if (j : ℤ) ≤ j2 then _ else _)⁻¹ * (if (j : ℤ) ≤ j1 then _ else _) ∧
        _ ≤ Kw * _ * (if (j : ℤ) ≤ j1 then _ else if (j : ℤ) ≤ j2 then _ else _) * (if (j : ℤ) ≤ j1 then _ else _) ∧
        _ ≤ Kw * _ * (if (j : ℤ) ≤ j1 then _ else if (j : ℤ) ≤ j2 then _ else _)⁻¹ * (if (j : ℤ) ≤ j1 then _ else _)
      simp only [hkj, hkj2, ↓reduceIte]
      have hu_eq : ((j : ℝ) + 1 / 2) * h = uNode h (j1 + 1) := by
        unfold uNode; rw [← hej, hjeq]
      have hjeqR : (j : ℝ) = ((j1 + 1 : ℤ) : ℝ) := by rw [← hej, hjeq]
      have hEm := (Eminus_pos a (ζf (((j : ℝ) + 1 / 2) * h - uc) / Real.sqrt h)).le
      have hMm := (Mbal_pos a (ζf (((j : ℝ) + 1 / 2) * h - uc) / Real.sqrt h)).le
      have hW1' : Ewell (-((j : ℝ) + 1 / 2)) |Yf (((j : ℝ) + 1 / 2) * h) / Real.sqrt h| / lam ≤
          CW1 * Eminus a (ζf (((j : ℝ) + 1 / 2) * h - uc) / Real.sqrt h) := by
        rw [hu_eq, hjeqR]; exact hW_j1p.1
      have hW2' : (Ewell (-((j : ℝ) + 1 / 2)) |Yf (((j : ℝ) + 1 / 2) * h) / Real.sqrt h| / lam)⁻¹ ≤
          CW1 * (Eminus a (ζf (((j : ℝ) + 1 / 2) * h - uc) / Real.sqrt h))⁻¹ := by
        rw [hu_eq, hjeqR]; exact hW_j1p.2
      have hM' : Mbal (-((j : ℝ) + 1 / 2)) (Yf (((j : ℝ) + 1 / 2) * h) / Real.sqrt h) ≤
          CM1' * Mbal a (ζf (((j : ℝ) + 1 / 2) * h - uc) / Real.sqrt h) := by
        rw [hu_eq, hjeqR]; exact hM_j1p
      have hE := (Ewell_pos (-((j : ℝ) + 1 / 2)) |Yf (((j : ℝ) + 1 / 2) * h) / Real.sqrt h|).le
      have hM := (Mbal_pos (-((j : ℝ) + 1 / 2)) (Yf (((j : ℝ) + 1 / 2) * h) / Real.sqrt h)).le
      rw [hu_j]
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc lam⁻¹ * |ut pcU _ _| ≤ lam⁻¹ * (Kw_w * Ewell _ _ * Mbal _ _) :=
              mul_le_mul_of_nonneg_left hW0.1 (inv_nonneg.mpr hlam_pos.le)
          _ = Kw_w * (Ewell _ _ / lam) * Mbal _ _ := by ring
          _ ≤ Kw_w * (CW1 * Eminus _ _) * (CM1' * Mbal _ _) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hW1' hKw_w.le) hM' hM (by positivity)
          _ = (Kw_w * (CW1 * CM1')) * Eminus _ _ * Mbal _ _ := by ring
          _ ≤ Kw * Eminus _ _ * Mbal _ _ := mul_le_mul_right3 hKw2 hEm hMm
      · calc lam * |vt pcV _ _| ≤ lam * (Kw_w * (Ewell _ _)⁻¹ * Mbal _ _) :=
              mul_le_mul_of_nonneg_left hW0.2.1 hlam_pos.le
          _ = Kw_w * (Ewell _ _ / lam)⁻¹ * Mbal _ _ := by rw [inv_div]; ring
          _ ≤ Kw_w * (CW1 * (Eminus _ _)⁻¹) * (CM1' * Mbal _ _) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hW2' hKw_w.le) hM' hM (by positivity)
          _ = (Kw_w * (CW1 * CM1')) * (Eminus _ _)⁻¹ * Mbal _ _ := by ring
          _ ≤ Kw * (Eminus _ _)⁻¹ * Mbal _ _ := mul_le_mul_right3 hKw2 (inv_nonneg.mpr hEm) hMm
      · refine mul_rho_le hρ_pos.le ?_
        calc lam⁻¹ * (Real.sqrt h * |deriv (ut pcU _) _|) ≤ lam⁻¹ * (Kw_w * Ewell _ _ * Mbal _ _) :=
              mul_le_mul_of_nonneg_left hW0.2.2.1 (inv_nonneg.mpr hlam_pos.le)
          _ = Kw_w * (Ewell _ _ / lam) * Mbal _ _ := by ring
          _ ≤ Kw_w * (CW1 * Eminus _ _) * (CM1' * Mbal _ _) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hW1' hKw_w.le) hM' hM (by positivity)
          _ = (Kw_w * (CW1 * CM1')) * Eminus _ _ * Mbal _ _ := by ring
          _ ≤ Kw * Eminus _ _ * Mbal _ _ := mul_le_mul_right3 hKw2 hEm hMm
      · refine mul_rho_le hρ_pos.le ?_
        calc lam * (Real.sqrt h * |deriv (vt pcV _) _|) ≤ lam * (Kw_w * (Ewell _ _)⁻¹ * Mbal _ _) :=
              mul_le_mul_of_nonneg_left hW0.2.2.2 hlam_pos.le
          _ = Kw_w * (Ewell _ _ / lam)⁻¹ * Mbal _ _ := by rw [inv_div]; ring
          _ ≤ Kw_w * (CW1 * (Eminus _ _)⁻¹) * (CM1' * Mbal _ _) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hW2' hKw_w.le) hM' hM (by positivity)
          _ = (Kw_w * (CW1 * CM1')) * (Eminus _ _)⁻¹ * Mbal _ _ := by ring
          _ ≤ Kw * (Eminus _ _)⁻¹ * Mbal _ _ := mul_le_mul_right3 hKw2 (inv_nonneg.mpr hEm) hMm
  · -- Patch 2 (`k ∈ [j_1, j_2 + 1]`)
    simp only [Nat.reduceSub, OfNat.ofNat_ne_one, ↓reduceIte, OfNat.ofNat_ne_zero, LadderData.rescaleFactor,
      one_smul] at hk ⊢
    change max j1 0 ≤ k ∧ k ≤ j2 + 1 at hk
    have hmax : max j1 0 = j1 := max_eq_left (by omega)
    rw [hmax] at hk
    obtain ⟨hkj1, hkj2p⟩ := hk
    have hKpc1 : Kpc ≤ Kw :=
      (le_mul_of_one_le_right hKpc.le ((le_max_left _ _).trans (le_max_right _ _))).trans (le_max_right _ _)
    have hKpcM : Kpc * CM1 ≤ Kw :=
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hKpc.le).trans (le_max_right _ _)
    have hKpcF2 : Kpc * F2 ≤ Kw :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hKpc.le).trans (le_max_right _ _)
    simp only [wPC, hh.not_ge, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul, abs_of_pos hs]
    by_cases hkeq1 : k ≤ j1
    · -- Overlap row `k = j_1`
      have hk1 : k = j1 := by omega
      subst hk1
      change _ ≤ Kw * (if j1 ≤ j1 then _ else _) * (if j1 ≤ j1 then _ else _) ∧
        _ ≤ Kw * (if j1 ≤ j1 then _ else _)⁻¹ * (if j1 ≤ j1 then _ else _) ∧
        _ ≤ Kw * _ * (if j1 ≤ j1 then _ else _) * (if j1 ≤ j1 then _ else _) ∧
        _ ≤ Kw * _ * (if j1 ≤ j1 then _ else _)⁻¹ * (if j1 ≤ j1 then _ else _)
      simp only [le_refl, ↓reduceIte]
      have hW_eq : Ewell (-((j1 : ℝ) + 1 / 2)) |Yf (uNode h j1) / Real.sqrt h| / lam =
          Eminus a (ζf (uNode h j1 - uc) / Real.sqrt h) := by
        unfold lam softLamVal
        exact div_div_cancel₀ (Ewell_pos _ _).ne'
      have hu_eq : ((j1 : ℝ) + 1 / 2) * h = uNode h j1 := rfl
      rw [hu_eq, hW_eq]
      have hPC := hPCm h (ζf (uNode h j1 - uc)) a hh hh1
        (hζB _ (hnode_collar j1 le_rfl (by omega))) ha_bd (hζ_le0 j1 le_rfl hj12.le)
      have hEm := (Eminus_pos a (ζf (uNode h j1 - uc) / Real.sqrt h)).le
      have hMw := (Mbal_pos (-((j1 : ℝ) + 1 / 2)) (Yf (uNode h j1) / Real.sqrt h)).le
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc |pcMinus pcU pcV a 0 _| ≤ Kpc * Eminus _ _ * Mbal _ _ := hPC.1
          _ ≤ Kpc * Eminus _ _ * (CM1 * Mbal _ _) := mul_le_mul_of_nonneg_left hM_j1 (by positivity)
          _ = (Kpc * CM1) * Eminus _ _ * Mbal _ _ := by ring
          _ ≤ Kw * Eminus _ _ * Mbal _ _ := mul_le_mul_right3 hKpcM hEm hMw
      · calc |pcMinus pcU pcV a 1 _| ≤ Kpc * (Eminus _ _)⁻¹ * Mbal _ _ := hPC.2.1
          _ ≤ Kpc * (Eminus _ _)⁻¹ * (CM1 * Mbal _ _) := mul_le_mul_of_nonneg_left hM_j1 (by positivity)
          _ = (Kpc * CM1) * (Eminus _ _)⁻¹ * Mbal _ _ := by ring
          _ ≤ Kw * (Eminus _ _)⁻¹ * Mbal _ _ := mul_le_mul_right3 hKpcM (inv_nonneg.mpr hEm) hMw
      · refine mul_rho_le hρ_pos.le ?_
        calc Real.sqrt h * |deriv (pcMinus pcU pcV a 0) _| ≤ Kpc * Eminus _ _ * Mbal _ _ := hPC.2.2.1
          _ ≤ Kpc * Eminus _ _ * (CM1 * Mbal _ _) := mul_le_mul_of_nonneg_left hM_j1 (by positivity)
          _ = (Kpc * CM1) * Eminus _ _ * Mbal _ _ := by ring
          _ ≤ Kw * Eminus _ _ * Mbal _ _ := mul_le_mul_right3 hKpcM hEm hMw
      · refine mul_rho_le hρ_pos.le ?_
        calc Real.sqrt h * |deriv (pcMinus pcU pcV a 1) _| ≤ Kpc * (Eminus _ _)⁻¹ * Mbal _ _ := hPC.2.2.2
          _ ≤ Kpc * (Eminus _ _)⁻¹ * (CM1 * Mbal _ _) := mul_le_mul_of_nonneg_left hM_j1 (by positivity)
          _ = (Kpc * CM1) * (Eminus _ _)⁻¹ * Mbal _ _ := by ring
          _ ≤ Kw * (Eminus _ _)⁻¹ * Mbal _ _ := mul_le_mul_right3 hKpcM (inv_nonneg.mpr hEm) hMw
    · by_cases hkj2 : k ≤ j2
      · -- Interior of patch 2 (`j_1 < k ≤ j_2`)
        change _ ≤ Kw * (if k ≤ j1 then _ else if k ≤ j2 then _ else _) * (if k ≤ j1 then _ else _) ∧
          _ ≤ Kw * (if k ≤ j1 then _ else if k ≤ j2 then _ else _)⁻¹ * (if k ≤ j1 then _ else _) ∧
          _ ≤ Kw * _ * (if k ≤ j1 then _ else if k ≤ j2 then _ else _) * (if k ≤ j1 then _ else _) ∧
          _ ≤ Kw * _ * (if k ≤ j1 then _ else if k ≤ j2 then _ else _)⁻¹ * (if k ≤ j1 then _ else _)
        simp only [hkeq1, hkj2, ↓reduceIte]
        have hu_eq : ((k : ℝ) + 1 / 2) * h = uNode h k := rfl
        rw [hu_eq]
        have hPC := hPCm h (ζf (uNode h k - uc)) a hh hh1
          (hζB _ (hnode_collar k hkj1 (by omega))) ha_bd (hζ_le0 k hkj1 hkj2)
        have hEm := (Eminus_pos a (ζf (uNode h k - uc) / Real.sqrt h)).le
        have hMm := (Mbal_pos a (ζf (uNode h k - uc) / Real.sqrt h)).le
        refine ⟨hPC.1.trans (mul_le_mul_right3 hKpc1 hEm hMm),
          hPC.2.1.trans (mul_le_mul_right3 hKpc1 (inv_nonneg.mpr hEm) hMm),
          mul_rho_le hρ_pos.le (hPC.2.2.1.trans (mul_le_mul_right3 hKpc1 hEm hMm)),
          mul_rho_le hρ_pos.le (hPC.2.2.2.trans (mul_le_mul_right3 hKpc1 (inv_nonneg.mpr hEm) hMm))⟩
      · -- Overlap row `k = j_2 + 1`
        have hk2 : k = j2 + 1 := by omega
        subst hk2
        change _ ≤ Kw * (if j2 + 1 ≤ j1 then _ else if j2 + 1 ≤ j2 then _ else _) * (if j2 + 1 ≤ j1 then _ else _) ∧
          _ ≤ Kw * (if j2 + 1 ≤ j1 then _ else if j2 + 1 ≤ j2 then _ else _)⁻¹ * (if j2 + 1 ≤ j1 then _ else _) ∧
          _ ≤ Kw * _ * (if j2 + 1 ≤ j1 then _ else if j2 + 1 ≤ j2 then _ else _) * (if j2 + 1 ≤ j1 then _ else _) ∧
          _ ≤ Kw * _ * (if j2 + 1 ≤ j1 then _ else if j2 + 1 ≤ j2 then _ else _)⁻¹ * (if j2 + 1 ≤ j1 then _ else _)
        simp only [hkeq1, hkj2, ↓reduceIte]
        have hu_eq : (((j2 + 1 : ℤ) : ℝ) + 1 / 2) * h = uNode h (j2 + 1) := rfl
        rw [hu_eq]
        set ζk := ζf (uNode h (j2 + 1) - uc)
        set zk := ζk / Real.sqrt h
        have hζk_pos : 0 ≤ ζk := hζj2_gt.le
        have hPC := hPCs h ζk a hh hh1 (hζB _ (hnode_collar (j2 + 1) (by omega) (by omega))) ha_bd hζk_pos
        have hEs := (Eswap_pos a zk).le
        have hMm := (Mbal_pos a zk).le
        by_cases ha0 : a ≤ 0
        · have hζk_le : ζk ≤ dp * h := by
            have hd := (hζL _ (hnode_collar j2 hj12.le (by omega)) _ (hnode_collar (j2 + 1) (by omega) (by omega))
              (by linarith [hu_step j2])).2
            have hsub : uNode h (j2 + 1) - uc - (uNode h j2 - uc) = h := by rw [hu_step]; ring
            rw [hsub] at hd; linarith only [hd, hζj2_le]
          have hzk_le : zk ≤ dp * Real.sqrt h := by
            dsimp only [zk]; rw [div_le_iff₀ hs]
            have hmul : dp * Real.sqrt h * Real.sqrt h = dp * h := by rw [mul_assoc, Real.mul_self_sqrt hh.le]
            linarith only [hζk_le, hmul]
          have hzk_nn : 0 ≤ zk := div_nonneg hζk_pos hs.le
          have hEw_ge : r2 ≤ Ewell a zk := by
            have h1 := Ewell_ge_exp a hzk_nn
            refine (Real.exp_le_exp.mpr ?_).trans h1
            have hsq : zk ^ 2 ≤ dp ^ 2 * h := by
              calc zk ^ 2 ≤ (dp * Real.sqrt h) ^ 2 := pow_le_pow_left₀ hzk_nn hzk_le 2
                _ = dp ^ 2 * h := by rw [mul_pow, Real.sq_sqrt hh.le]
            nlinarith only [hsq, hh1, sq_nonneg dp]
          have hEs_eq : Eswap a zk = (Ewell a zk)⁻¹ := by simp [Eswap, ha0, abs_of_nonneg hzk_nn]
          have hEw_pos := Ewell_pos a zk
          have hEw_le1 := Ewell_le_one a hzk_nn
          have hc_a : |Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * a)| ≤ 2 := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact (mul_le_mul sqrt_two_div_pi_le_two (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
          have hc_b : |Real.sin (Real.pi * a)| ≤ 2 := (Real.abs_sin_le_one _).trans (by norm_num)
          have hc_c : |-Real.sin (Real.pi * a)| ≤ 2 := by rw [abs_neg]; exact hc_b
          have hc_d : |Real.sqrt (Real.pi / 2) * Real.cos (Real.pi * a)| ≤ 2 := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact (mul_le_mul sqrt_pi_div_two_le_two (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
          have h0 := (pcMinus_eq_pcSwap ha0 zk).1
          have h1 := (pcMinus_eq_pcSwap ha0 zk).2
          have hd0 := (deriv_pcMinus_eq_pcSwap ha0 zk).1
          have hd1 := (deriv_pcMinus_eq_pcSwap ha0 zk).2
          rw [hEs_eq] at hPC ⊢
          rw [inv_inv] at hPC ⊢
          have b0 := (lincomb_overlap_bound hKpc.le hEw_pos hEw_le1 hr2_pos hr2_le1 hEw_ge hMm hc_b hc_a hPC.2.1 hPC.1).2
          have b1 := (lincomb_overlap_bound hKpc.le hEw_pos hEw_le1 hr2_pos hr2_le1 hEw_ge hMm hc_d hc_c hPC.2.1 hPC.1).1
          have hF2K : 4 / r2 ^ 2 * Kpc ≤ Kw := by rw [mul_comm]; exact hKpcF2
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [h0, add_comm]; exact b0.trans (mul_le_mul_right3 hF2K (inv_nonneg.mpr hEw_pos.le) hMm)
          · rw [h1, add_comm]; exact b1.trans (mul_le_mul_right3 hF2K hEw_pos.le hMm)
          · refine mul_rho_le hρ_pos.le ?_
            rw [hd0, ← abs_of_pos hs, ← abs_mul]
            have e : Real.sqrt h * (Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * a) * deriv (pcSwap pcU pcV a 0) zk +
                Real.sin (Real.pi * a) * deriv (pcSwap pcU pcV a 1) zk) =
              Real.sin (Real.pi * a) * (Real.sqrt h * deriv (pcSwap pcU pcV a 1) zk) +
              Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * a) * (Real.sqrt h * deriv (pcSwap pcU pcV a 0) zk) := by ring
            rw [e]
            have hPCd1 : |Real.sqrt h * deriv (pcSwap pcU pcV a 1) zk| ≤ Kpc * Ewell a zk * Mbal a zk := by
              rw [abs_mul, abs_of_pos hs]; exact hPC.2.2.2
            have hPCd0 : |Real.sqrt h * deriv (pcSwap pcU pcV a 0) zk| ≤ Kpc * (Ewell a zk)⁻¹ * Mbal a zk := by
              rw [abs_mul, abs_of_pos hs]; exact hPC.2.2.1
            have bd0' := (lincomb_overlap_bound hKpc.le hEw_pos hEw_le1 hr2_pos hr2_le1 hEw_ge hMm hc_b hc_a hPCd1 hPCd0).2
            exact bd0'.trans (mul_le_mul_right3 hF2K (inv_nonneg.mpr hEw_pos.le) hMm)
          · refine mul_rho_le hρ_pos.le ?_
            rw [hd1, ← abs_of_pos hs, ← abs_mul]
            have e : Real.sqrt h * (-Real.sin (Real.pi * a) * deriv (pcSwap pcU pcV a 0) zk +
                Real.sqrt (Real.pi / 2) * Real.cos (Real.pi * a) * deriv (pcSwap pcU pcV a 1) zk) =
              Real.sqrt (Real.pi / 2) * Real.cos (Real.pi * a) * (Real.sqrt h * deriv (pcSwap pcU pcV a 1) zk) +
              -Real.sin (Real.pi * a) * (Real.sqrt h * deriv (pcSwap pcU pcV a 0) zk) := by ring
            rw [e]
            have hPCd1 : |Real.sqrt h * deriv (pcSwap pcU pcV a 1) zk| ≤ Kpc * Ewell a zk * Mbal a zk := by
              rw [abs_mul, abs_of_pos hs]; exact hPC.2.2.2
            have hPCd0 : |Real.sqrt h * deriv (pcSwap pcU pcV a 0) zk| ≤ Kpc * (Ewell a zk)⁻¹ * Mbal a zk := by
              rw [abs_mul, abs_of_pos hs]; exact hPC.2.2.1
            have bd1' := (lincomb_overlap_bound hKpc.le hEw_pos hEw_le1 hr2_pos hr2_le1 hEw_ge hMm hc_d hc_c hPCd1 hPCd0).1
            exact bd1'.trans (mul_le_mul_right3 hF2K hEw_pos.le hMm)
        · -- `a > 0`: `pcMinus = pcSwap` identically!
          have ha' : 0 < a := not_le.mp ha0
          have hm0' : pcMinus pcU pcV a 0 = pcSwap pcU pcV a 0 := by rw [pcMinus_zero_eq, pcSwap_zero_eq_of_pos ha']
          have hm1' : pcMinus pcU pcV a 1 = pcSwap pcU pcV a 1 := by rw [pcMinus_one_eq_of_pos ha', pcSwap_one_eq]
          rw [hm0', hm1']
          refine ⟨hPC.1.trans (mul_le_mul_right3 hKpc1 hEs hMm),
            hPC.2.1.trans (mul_le_mul_right3 hKpc1 (inv_nonneg.mpr hEs) hMm),
            mul_rho_le hρ_pos.le (hPC.2.2.1.trans (mul_le_mul_right3 hKpc1 hEs hMm)),
            mul_rho_le hρ_pos.le (hPC.2.2.2.trans (mul_le_mul_right3 hKpc1 (inv_nonneg.mpr hEs) hMm))⟩
  · -- Patch 3 (`k ∈ [j_2, nr]`)
    simp only [Nat.reduceSub, OfNat.ofNat_ne_one, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
      LadderData.rescaleFactor, one_smul] at hk ⊢
    change max j2 0 ≤ k ∧ k ≤ nr - 1 + 1 at hk
    have hmax : max j2 0 = j2 := max_eq_left (by omega)
    rw [hmax] at hk
    obtain ⟨hkj2, hknr⟩ := hk
    have hkj1 : ¬ k ≤ j1 := by omega
    have hKpc1 : Kpc ≤ Kw :=
      (le_mul_of_one_le_right hKpc.le ((le_max_left _ _).trans (le_max_right _ _))).trans (le_max_right _ _)
    have hKpcF2 : Kpc * F2 ≤ Kw :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hKpc.le).trans (le_max_right _ _)
    simp only [wPC, hh.not_ge, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul, abs_of_pos hs]
    by_cases hkeq2 : k ≤ j2
    · -- Overlap row `k = j_2`
      have hk2 : k = j2 := by omega
      subst hk2
      have hkj1' : ¬ j2 ≤ j1 := by omega
      change |pcSwap pcU pcV a 0 _| ≤ Kw * (if j2 ≤ j1 then _ else if j2 ≤ j2 then _ else _) * (if j2 ≤ j1 then _ else _) ∧
        |pcSwap pcU pcV a 1 _| ≤ Kw * (if j2 ≤ j1 then _ else if j2 ≤ j2 then _ else _)⁻¹ * (if j2 ≤ j1 then _ else _) ∧
        _ ≤ Kw * _ * (if j2 ≤ j1 then _ else if j2 ≤ j2 then _ else _) * (if j2 ≤ j1 then _ else _) ∧
        _ ≤ Kw * _ * (if j2 ≤ j1 then _ else if j2 ≤ j2 then _ else _)⁻¹ * (if j2 ≤ j1 then _ else _)
      simp only [hkj1', le_refl, ↓reduceIte]
      have hu_eq : ((j2 : ℝ) + 1 / 2) * h = uNode h j2 := rfl
      rw [hu_eq]
      set ζk := ζf (uNode h j2 - uc)
      set zk := ζk / Real.sqrt h
      have hζk_np : ζk ≤ 0 := hζj2_le
      have hPC := hPCm h ζk a hh hh1 (hζB _ (hnode_collar j2 hj12.le (by omega))) ha_bd hζk_np
      have hEm := (Eminus_pos a zk).le
      have hMm := (Mbal_pos a zk).le
      by_cases ha0 : a ≤ 0
      · have hζk_ge : -(dp * h) ≤ ζk := by
          have hd := (hζL _ (hnode_collar j2 hj12.le (by omega)) _ (hnode_collar (j2 + 1) (by omega) (by omega))
            (by linarith [hu_step j2])).2
          have hsub : uNode h (j2 + 1) - uc - (uNode h j2 - uc) = h := by rw [hu_step]; ring
          rw [hsub] at hd; linarith only [hd, hζj2_gt]
        have hzk_abs : |zk| ≤ dp * Real.sqrt h := by
          have hzk_np : zk ≤ 0 := div_nonpos_of_nonpos_of_nonneg hζk_np hs.le
          rw [abs_of_nonpos hzk_np]; dsimp only [zk]; rw [← neg_div, div_le_iff₀ hs]
          have hmul : dp * Real.sqrt h * Real.sqrt h = dp * h := by rw [mul_assoc, Real.mul_self_sqrt hh.le]
          linarith only [hζk_ge, hmul]
        have hEw_ge : r2 ≤ Ewell a |zk| := by
          have h1 := Ewell_ge_exp a (abs_nonneg zk)
          refine (Real.exp_le_exp.mpr ?_).trans h1
          have hsq : |zk| ^ 2 ≤ dp ^ 2 * h := by
            calc |zk| ^ 2 ≤ (dp * Real.sqrt h) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hzk_abs 2
              _ = dp ^ 2 * h := by rw [mul_pow, Real.sq_sqrt hh.le]
          nlinarith only [hsq, hh1, sq_nonneg dp]
        have hEm_eq : Eminus a zk = Ewell a |zk| := by simp [Eminus, ha0]
        have hEw_pos := Ewell_pos a |zk|
        have hEw_le1 := Ewell_le_one a (abs_nonneg zk)
        have hc_a : |Real.sqrt (Real.pi / 2) * Real.cos (Real.pi * a)| ≤ 2 := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact (mul_le_mul sqrt_pi_div_two_le_two (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
        have hc_b : |-Real.sin (Real.pi * a)| ≤ 2 := by rw [abs_neg]; exact (Real.abs_sin_le_one _).trans (by norm_num)
        have hc_c : |Real.sin (Real.pi * a)| ≤ 2 := (Real.abs_sin_le_one _).trans (by norm_num)
        have hc_d : |Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * a)| ≤ 2 := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact (mul_le_mul sqrt_two_div_pi_le_two (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
        obtain ⟨_, _, hf⟩ := parabolicCylinderFacts
        have h0 := (pcSwap_eq_pcMinus hf ha0 zk).1
        have h1 := (pcSwap_eq_pcMinus hf ha0 zk).2
        have hd0 := (deriv_pcSwap_eq_pcMinus ha0 zk).1
        have hd1 := (deriv_pcSwap_eq_pcMinus ha0 zk).2
        rw [hEm_eq] at hPC ⊢
        have b0 := (lincomb_overlap_bound hKpc.le hEw_pos hEw_le1 hr2_pos hr2_le1 hEw_ge hMm hc_a hc_b hPC.1 hPC.2.1).1
        have b1 := (lincomb_overlap_bound hKpc.le hEw_pos hEw_le1 hr2_pos hr2_le1 hEw_ge hMm hc_c hc_d hPC.1 hPC.2.1).2
        have hF2K : 4 / r2 ^ 2 * Kpc ≤ Kw := by rw [mul_comm]; exact hKpcF2
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [h0, sub_eq_add_neg, ← neg_mul]; exact b0.trans (mul_le_mul_right3 hF2K hEw_pos.le hMm)
        · rw [h1]; exact b1.trans (mul_le_mul_right3 hF2K (inv_nonneg.mpr hEw_pos.le) hMm)
        · refine mul_rho_le hρ_pos.le ?_
          rw [hd0, ← abs_of_pos hs, ← abs_mul]
          have e : Real.sqrt h * (Real.sqrt (Real.pi / 2) * Real.cos (Real.pi * a) * deriv (pcMinus pcU pcV a 0) zk -
              Real.sin (Real.pi * a) * deriv (pcMinus pcU pcV a 1) zk) =
            Real.sqrt (Real.pi / 2) * Real.cos (Real.pi * a) * (Real.sqrt h * deriv (pcMinus pcU pcV a 0) zk) +
            (-Real.sin (Real.pi * a)) * (Real.sqrt h * deriv (pcMinus pcU pcV a 1) zk) := by ring
          rw [e]
          have hPCd0 : |Real.sqrt h * deriv (pcMinus pcU pcV a 0) zk| ≤ Kpc * Ewell a |zk| * Mbal a zk := by
            rw [abs_mul, abs_of_pos hs]; exact hPC.2.2.1
          have hPCd1 : |Real.sqrt h * deriv (pcMinus pcU pcV a 1) zk| ≤ Kpc * (Ewell a |zk|)⁻¹ * Mbal a zk := by
            rw [abs_mul, abs_of_pos hs]; exact hPC.2.2.2
          have bd0' := (lincomb_overlap_bound hKpc.le hEw_pos hEw_le1 hr2_pos hr2_le1 hEw_ge hMm hc_a hc_b hPCd0 hPCd1).1
          exact bd0'.trans (mul_le_mul_right3 hF2K hEw_pos.le hMm)
        · refine mul_rho_le hρ_pos.le ?_
          rw [hd1, ← abs_of_pos hs, ← abs_mul]
          have e : Real.sqrt h * (Real.sin (Real.pi * a) * deriv (pcMinus pcU pcV a 0) zk +
              Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * a) * deriv (pcMinus pcU pcV a 1) zk) =
            Real.sin (Real.pi * a) * (Real.sqrt h * deriv (pcMinus pcU pcV a 0) zk) +
            Real.sqrt (2 / Real.pi) * Real.cos (Real.pi * a) * (Real.sqrt h * deriv (pcMinus pcU pcV a 1) zk) := by ring
          rw [e]
          have hPCd0 : |Real.sqrt h * deriv (pcMinus pcU pcV a 0) zk| ≤ Kpc * Ewell a |zk| * Mbal a zk := by
            rw [abs_mul, abs_of_pos hs]; exact hPC.2.2.1
          have hPCd1 : |Real.sqrt h * deriv (pcMinus pcU pcV a 1) zk| ≤ Kpc * (Ewell a |zk|)⁻¹ * Mbal a zk := by
            rw [abs_mul, abs_of_pos hs]; exact hPC.2.2.2
          have bd1' := (lincomb_overlap_bound hKpc.le hEw_pos hEw_le1 hr2_pos hr2_le1 hEw_ge hMm hc_c hc_d hPCd0 hPCd1).2
          exact bd1'.trans (mul_le_mul_right3 hF2K (inv_nonneg.mpr hEw_pos.le) hMm)
      · -- `a > 0`: `pcSwap = pcMinus` identically!
        have ha' : 0 < a := not_le.mp ha0
        have hm0' : pcSwap pcU pcV a 0 = pcMinus pcU pcV a 0 := by rw [pcSwap_zero_eq_of_pos ha', pcMinus_zero_eq]
        have hm1' : pcSwap pcU pcV a 1 = pcMinus pcU pcV a 1 := by rw [pcSwap_one_eq, pcMinus_one_eq_of_pos ha']
        rw [hm0', hm1']
        refine ⟨hPC.1.trans (mul_le_mul_right3 hKpc1 hEm hMm),
          hPC.2.1.trans (mul_le_mul_right3 hKpc1 (inv_nonneg.mpr hEm) hMm),
          mul_rho_le hρ_pos.le (hPC.2.2.1.trans (mul_le_mul_right3 hKpc1 hEm hMm)),
          mul_rho_le hρ_pos.le (hPC.2.2.2.trans (mul_le_mul_right3 hKpc1 (inv_nonneg.mpr hEm) hMm))⟩
    · -- Interior of patch 3 (`j_2 < k ≤ nr`)
      change _ ≤ Kw * (if k ≤ j1 then _ else if k ≤ j2 then _ else _) * (if k ≤ j1 then _ else _) ∧
        _ ≤ Kw * (if k ≤ j1 then _ else if k ≤ j2 then _ else _)⁻¹ * (if k ≤ j1 then _ else _) ∧
        _ ≤ Kw * _ * (if k ≤ j1 then _ else if k ≤ j2 then _ else _) * (if k ≤ j1 then _ else _) ∧
        _ ≤ Kw * _ * (if k ≤ j1 then _ else if k ≤ j2 then _ else _)⁻¹ * (if k ≤ j1 then _ else _)
      simp only [hkj1, hkeq2, ↓reduceIte]
      have hu_eq : ((k : ℝ) + 1 / 2) * h = uNode h k := rfl
      rw [hu_eq]
      have hPC := hPCs h (ζf (uNode h k - uc)) a hh hh1
        (hζB _ (hnode_collar k (by omega) (by omega))) ha_bd (hζ_ge0 k (by omega) (by omega))
      have hEs := (Eswap_pos a (ζf (uNode h k - uc) / Real.sqrt h)).le
      have hMm := (Mbal_pos a (ζf (uNode h k - uc) / Real.sqrt h)).le
      refine ⟨hPC.1.trans (mul_le_mul_right3 hKpc1 hEs hMm),
        hPC.2.1.trans (mul_le_mul_right3 hKpc1 (inv_nonneg.mpr hEs) hMm),
        mul_rho_le hρ_pos.le (hPC.2.2.1.trans (mul_le_mul_right3 hKpc1 hEs hMm)),
        mul_rho_le hρ_pos.le (hPC.2.2.2.trans (mul_le_mul_right3 hKpc1 (inv_nonneg.mpr hEs) hMm))⟩

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.exists_softChain_envRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_softChain_envRows

end FormalResearch.JacobiEigenvectors.Charts
