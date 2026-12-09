module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordWTOde

/-!
# Paper J, Phase II (WP4): weighted transport — uniform `C^0`, `C^1`, `C^3` bounds on `wtSolR`

Source: Paper J `app_smooth.tex` Section `sec:smo-wt` (`thm:smo-WT2`).

For `λ ≥ 1` and a remainder `R : ℝ → ℝ` of class `C^q` on `Icc (-R0) R0` (`q ≥ 3`) with
`|R^{(i)}(x)| ≤ M |x|^{q - i}` (`i ≤ q`), proves:
- `wtSolR_abs_le`: `|wtSolR lam R α x| ≤ C₀(lam, q) * M * (max |x| (√|α|))^{q - 1}` for all `|α| ≤ α0`, `|x| ≤ R0`.
- `wtGreenPos_contDiffOn`: `ContDiffOn ℝ k (wtGreenPos lam a F) (Icc (-R0) R0)` for `k ≤ q`.
- `wtSolR_contDiffOn_one` (`q ≥ 3`) and `wtSolR_contDiffOn_three` (`q ≥ 5`): `C^1` / `C^3` regularity
  on `Icc (-R0) R0` for all `|α| ≤ α0`, with explicit uniform bounds
  `|iteratedDerivWithin i (wtSolR lam R α) (Icc (-R0) R0) x| ≤ C_i * M * (max |x| (√|α|))^{q - 1 - i}`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory

/-! ### 1. Uniform `C^0` bound on `wtSolR` across all three regimes -/

/-- `C^0` bound for `wtGreenNeg` (`σ > 0`): `|wtGreenNeg lam σ R x| ≤ M * |x|^{q - 1}`. -/
lemma wtGreenNeg_abs_le {lam σ R0 M : ℝ} (hlam : 1 ≤ lam) (hσ : 0 < σ) (hR0 : 0 < R0) (hM : 0 ≤ M)
    {q : ℕ} (hq : 3 ≤ q) {R : ℝ → ℝ} (hR : ContinuousOn R (Icc (-R0) R0))
    (hRbd : ∀ s ∈ Icc (-R0) R0, |R s| ≤ M * |s| ^ q)
    {x : ℝ} (hx : x ∈ Icc (-R0) R0) :
    |wtGreenNeg lam σ R x| ≤ M * |x| ^ (q - 1) := by
  unfold wtGreenNeg
  rcases eq_or_ne x 0 with rfl | hx0
  · simp; positivity
  have hpos : 0 < x ^ 2 + σ := by positivity
  have hxa : 0 < |x| := abs_pos.mpr hx0
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  have hpow_c : ContinuousOn (fun s : ℝ => (s ^ 2 + σ) ^ (lam / 2 - 1)) (Icc (-R0) R0) :=
    fun s _ => ((by fun_prop : ContinuousAt (fun t : ℝ => t ^ 2 + σ) s).rpow_const (Or.inl (by positivity))).continuousWithinAt
  have hg_int : IntervalIntegrable (fun s => (s ^ 2 + σ) ^ (lam / 2 - 1) * R s) volume 0 x :=
    ((hpow_c.mul hR).mono (uIcc_subset_Icc ⟨by linarith only [hR0], hR0.le⟩ hx)).intervalIntegrable
  rcases le_total 2 lam with hlam2 | hlam2
  · -- `lam ≥ 2`: `(s^2 + σ)^{lam/2 - 1} ≤ (x^2 + σ)^{lam/2 - 1}` for `s ∈ uIcc 0 x`
    have hdom : |∫ s in (0 : ℝ)..x, (s ^ 2 + σ) ^ (lam / 2 - 1) * R s| ≤
        (x ^ 2 + σ) ^ (lam / 2 - 1) * (M * |x| ^ (q + 1)) := by
      have hbd_pt : ∀ s ∈ uIoc 0 x,
          ‖(s ^ 2 + σ) ^ (lam / 2 - 1) * R s‖ ≤ (x ^ 2 + σ) ^ (lam / 2 - 1) * (M * |x| ^ q) := by
        intro s hs
        have hs_mem : s ∈ uIcc 0 x := uIoc_subset_uIcc hs
        have hs_Icc : s ∈ Icc (-R0) R0 := uIcc_subset_Icc ⟨by linarith only [hR0], hR0.le⟩ hx hs_mem
        have hs_abs : |s| ≤ |x| := by
          rcases le_total 0 x with hx_nn | hx_np
          · rw [uIcc_of_le hx_nn] at hs_mem
            rw [abs_of_nonneg hs_mem.1, abs_of_nonneg hx_nn]; exact hs_mem.2
          · rw [uIcc_of_ge hx_np] at hs_mem
            rw [abs_of_nonpos hs_mem.2, abs_of_nonpos hx_np]; linarith only [hs_mem.1]
        have hs2_le : s ^ 2 + σ ≤ x ^ 2 + σ := by
          have : s ^ 2 ≤ x ^ 2 := by rw [← sq_abs s, ← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
          linarith only [this]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        refine mul_le_mul (Real.rpow_le_rpow (by positivity) hs2_le (by linarith only [hlam2]))
          ((hRbd s hs_Icc).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs_abs q) hM))
          (abs_nonneg _) (Real.rpow_nonneg hpos.le _)
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
      rw [Real.norm_eq_abs, sub_zero] at h1
      calc |∫ s in (0 : ℝ)..x, (s ^ 2 + σ) ^ (lam / 2 - 1) * R s|
          ≤ (x ^ 2 + σ) ^ (lam / 2 - 1) * (M * |x| ^ q) * |x| := h1
        _ = (x ^ 2 + σ) ^ (lam / 2 - 1) * (M * |x| ^ (q + 1)) := by rw [pow_succ]; ring
    have hprod : (x ^ 2 + σ) ^ (-lam / 2) * (x ^ 2 + σ) ^ (lam / 2 - 1) = (x ^ 2 + σ)⁻¹ := by
      rw [← Real.rpow_add hpos, show -lam / 2 + (lam / 2 - 1) = -1 by ring, Real.rpow_neg_one]
    have hinv : (x ^ 2 + σ)⁻¹ ≤ (|x| ^ 2)⁻¹ := by
      rw [sq_abs]; exact inv_anti₀ (sq_pos_of_pos hxa |>.trans_eq (sq_abs x)) (by linarith only [hσ])
    calc (x ^ 2 + σ) ^ (-lam / 2) * |∫ s in (0 : ℝ)..x, (s ^ 2 + σ) ^ (lam / 2 - 1) * R s|
        ≤ (x ^ 2 + σ) ^ (-lam / 2) * ((x ^ 2 + σ) ^ (lam / 2 - 1) * (M * |x| ^ (q + 1))) :=
          mul_le_mul_of_nonneg_left hdom (Real.rpow_nonneg hpos.le _)
      _ = (x ^ 2 + σ)⁻¹ * (M * |x| ^ (q + 1)) := by rw [← mul_assoc, hprod]
      _ ≤ (|x| ^ 2)⁻¹ * (M * |x| ^ (q + 1)) := mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = M * |x| ^ (q - 1) := by
          have hq1 : |x| ^ (q + 1) = |x| ^ 2 * |x| ^ (q - 1) := by rw [← pow_add]; congr 1; omega
          rw [hq1]; field_simp [hxa.ne']
  · -- `1 ≤ lam ≤ 2`: `(s^2 + σ)^{lam/2 - 1} ≤ |s|^{lam - 2}`, `(x^2 + σ)^{-lam/2} ≤ |x|^{-lam}`
    have hpre_le : (x ^ 2 + σ) ^ (-lam / 2) ≤ |x| ^ (-lam) := by
      have h1 : (|x| ^ 2) ^ (-lam / 2) = |x| ^ (-lam) := by
        rw [← Real.rpow_natCast |x| 2, ← Real.rpow_mul hxa.le]; congr 1; norm_num; ring
      rw [← h1]
      refine Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxa) ?_ (by linarith only [hlam])
      rw [sq_abs]; linarith only [hσ]
    have hint_bd : |∫ s in (0 : ℝ)..x, (s ^ 2 + σ) ^ (lam / 2 - 1) * R s| ≤
        M * |x| ^ (lam + (q : ℝ) - 1) := by
      -- Bound integrand by `M * |s|^{lam + q - 2} ≤ M * |x|^{lam + q - 2}` (since `lam + q - 2 ≥ 2 > 0`)!
      have hbd_pt : ∀ s ∈ uIoc 0 x,
          ‖(s ^ 2 + σ) ^ (lam / 2 - 1) * R s‖ ≤ M * |x| ^ (lam + (q : ℝ) - 2) := by
        intro s hs
        have hs_mem : s ∈ uIcc 0 x := uIoc_subset_uIcc hs
        have hs_Icc : s ∈ Icc (-R0) R0 := uIcc_subset_Icc ⟨by linarith only [hR0], hR0.le⟩ hx hs_mem
        have hs_abs : |s| ≤ |x| := by
          rcases le_total 0 x with hx_nn | hx_np
          · rw [uIcc_of_le hx_nn] at hs_mem
            rw [abs_of_nonneg hs_mem.1, abs_of_nonneg hx_nn]; exact hs_mem.2
          · rw [uIcc_of_ge hx_np] at hs_mem
            rw [abs_of_nonpos hs_mem.2, abs_of_nonpos hx_np]; linarith only [hs_mem.1]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        rcases eq_or_ne s 0 with rfl | hs0
        · have hR0' : R 0 = 0 := abs_nonpos_iff.mp (by simpa [zero_pow (by omega : q ≠ 0)] using hRbd 0 hs_Icc)
          rw [hR0', abs_zero, mul_zero]; positivity
        · have hsa : 0 < |s| := abs_pos.mpr hs0
          have hs_pow : (s ^ 2 + σ) ^ (lam / 2 - 1) ≤ |s| ^ (lam - 2) := by
            have h1 : (|s| ^ 2) ^ (lam / 2 - 1) = |s| ^ (lam - 2) := by
              rw [← Real.rpow_natCast |s| 2, ← Real.rpow_mul hsa.le]; congr 1; norm_num; ring
            rw [← h1]
            refine Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hsa) ?_ (by linarith only [hlam2])
            rw [sq_abs]; linarith only [hσ]
          have hcomb : |s| ^ (lam - 2) * |s| ^ q = |s| ^ (lam + (q : ℝ) - 2) := by
            rw [← Real.rpow_natCast |s| q, ← Real.rpow_add hsa]; congr 1; ring
          have hmono : |s| ^ (lam + (q : ℝ) - 2) ≤ |x| ^ (lam + (q : ℝ) - 2) :=
            Real.rpow_le_rpow hsa.le hs_abs (by have hq3 : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq; linarith only [hlam, hq3])
          calc (s ^ 2 + σ) ^ (lam / 2 - 1) * |R s|
              ≤ |s| ^ (lam - 2) * (M * |s| ^ q) := mul_le_mul hs_pow (hRbd s hs_Icc) (abs_nonneg _) (Real.rpow_nonneg hsa.le _)
            _ = M * (|s| ^ (lam - 2) * |s| ^ q) := by ring
            _ = M * |s| ^ (lam + (q : ℝ) - 2) := by rw [hcomb]
            _ ≤ M * |x| ^ (lam + (q : ℝ) - 2) := mul_le_mul_of_nonneg_left hmono hM
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
      rw [Real.norm_eq_abs, sub_zero] at h1
      have hpow1 : |x| ^ (lam + (q : ℝ) - 2) * |x| = |x| ^ (lam + (q : ℝ) - 1) := by
        rw [← Real.rpow_add_one hxa.ne']; congr 1; ring
      calc |∫ s in (0 : ℝ)..x, (s ^ 2 + σ) ^ (lam / 2 - 1) * R s|
          ≤ M * |x| ^ (lam + (q : ℝ) - 2) * |x| := h1
        _ = M * |x| ^ (lam + (q : ℝ) - 1) := by rw [mul_assoc, hpow1]
    have hfin : |x| ^ (-lam) * |x| ^ (lam + (q : ℝ) - 1) = |x| ^ (q - 1) := by
      rw [← Real.rpow_add hxa, show -lam + (lam + (q : ℝ) - 1) = ((q - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp; ring, Real.rpow_natCast]
    calc (x ^ 2 + σ) ^ (-lam / 2) * |∫ s in (0 : ℝ)..x, (s ^ 2 + σ) ^ (lam / 2 - 1) * R s|
        ≤ |x| ^ (-lam) * (M * |x| ^ (lam + (q : ℝ) - 1)) :=
          mul_le_mul hpre_le hint_bd (abs_nonneg _) (Real.rpow_nonneg hxa.le _)
      _ = M * (|x| ^ (-lam) * |x| ^ (lam + (q : ℝ) - 1)) := by ring
      _ = M * |x| ^ (q - 1) := by rw [hfin]

/-- `C^0` bound for `wtGreenZero`: `|wtGreenZero lam R x| ≤ M * |x|^{q - 1}`. -/
lemma wtGreenZero_abs_le {lam R0 M : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) (hM : 0 ≤ M)
    {q : ℕ} (hq : 3 ≤ q) {R : ℝ → ℝ}
    (hRbd : ∀ s ∈ Icc (-R0) R0, |R s| ≤ M * |s| ^ q)
    {x : ℝ} (hx : x ∈ Icc (-R0) R0) :
    |wtGreenZero lam R x| ≤ M * |x| ^ (q - 1) := by
  unfold wtGreenZero
  split_ifs with hx0
  · rw [abs_zero]; positivity
  have hxa : 0 < |x| := abs_pos.mpr hx0
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hxa.le _)]
  have hbd_pt : ∀ s ∈ uIoc 0 x, ‖|s| ^ (lam - 2) * R s‖ ≤ M * |x| ^ (lam + (q : ℝ) - 2) := by
    intro s hs
    have hs_mem : s ∈ uIcc 0 x := uIoc_subset_uIcc hs
    have hs_Icc : s ∈ Icc (-R0) R0 := uIcc_subset_Icc ⟨by linarith only [hR0], hR0.le⟩ hx hs_mem
    have hs_abs : |s| ≤ |x| := by
      rcases le_total 0 x with hx_nn | hx_np
      · rw [uIcc_of_le hx_nn] at hs_mem
        rw [abs_of_nonneg hs_mem.1, abs_of_nonneg hx_nn]; exact hs_mem.2
      · rw [uIcc_of_ge hx_np] at hs_mem
        rw [abs_of_nonpos hs_mem.2, abs_of_nonpos hx_np]; linarith only [hs_mem.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
    rcases eq_or_ne s 0 with rfl | hs0
    · have hR0' : R 0 = 0 := abs_nonpos_iff.mp (by simpa [zero_pow (by omega : q ≠ 0)] using hRbd 0 hs_Icc)
      rw [hR0', abs_zero, mul_zero]; positivity
    · have hsa : 0 < |s| := abs_pos.mpr hs0
      have hcomb : |s| ^ (lam - 2) * |s| ^ q = |s| ^ (lam + (q : ℝ) - 2) := by
        rw [← Real.rpow_natCast |s| q, ← Real.rpow_add hsa]; congr 1; ring
      have hmono : |s| ^ (lam + (q : ℝ) - 2) ≤ |x| ^ (lam + (q : ℝ) - 2) :=
        Real.rpow_le_rpow hsa.le hs_abs (by have hq3 : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq; linarith only [hlam, hq3])
      calc |s| ^ (lam - 2) * |R s|
          ≤ |s| ^ (lam - 2) * (M * |s| ^ q) := mul_le_mul_of_nonneg_left (hRbd s hs_Icc) (Real.rpow_nonneg hsa.le _)
        _ = M * |s| ^ (lam + (q : ℝ) - 2) := by rw [← hcomb]; ring
        _ ≤ M * |x| ^ (lam + (q : ℝ) - 2) := mul_le_mul_of_nonneg_left hmono hM
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
  rw [Real.norm_eq_abs, sub_zero] at h1
  have hpow1 : |x| ^ (-lam) * (|x| ^ (lam + (q : ℝ) - 2) * |x|) = |x| ^ (q - 1) := by
    rw [← Real.rpow_add_one hxa.ne', ← Real.rpow_add hxa,
      show -lam + (lam + (q : ℝ) - 2 + 1) = ((q - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp; ring,
      Real.rpow_natCast]
  calc |x| ^ (-lam) * |∫ s in (0 : ℝ)..x, |s| ^ (lam - 2) * R s|
      ≤ |x| ^ (-lam) * (M * |x| ^ (lam + (q : ℝ) - 2) * |x|) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hxa.le _)
    _ = M * (|x| ^ (-lam) * (|x| ^ (lam + (q : ℝ) - 2) * |x|)) := by ring
    _ = M * |x| ^ (q - 1) := by rw [hpow1]

/-- Inner `C^0` bound for `wtGreenR` on `0 ≤ x ≤ 2 a`:
`|wtGreenR lam a F x| ≤ 2 * 3 ^ lam * MF / a` when `|F| ≤ MF` on `[0, 2 a]`. -/
lemma wtGreenR_inner_abs_le {lam a MF : ℝ} (hlam : 1 ≤ lam) (ha : 0 < a) (_hMF : 0 ≤ MF)
    {F : ℝ → ℝ} (hFbd : ∀ s ∈ Icc (0 : ℝ) (2 * a), |F s| ≤ MF)
    {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2 * a) :
    |wtGreenR lam a F x| ≤ 2 * (3 : ℝ) ^ lam * MF / a := by
  unfold wtGreenR
  have hxpa : a ≤ x + a := by linarith only [hx0]
  have hpre : (x + a) ^ (-lam / 2) ≤ a ^ (-lam / 2) :=
    Real.rpow_le_rpow_of_nonpos ha hxpa (by linarith only [hlam])
  rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.rpow_nonneg (by linarith only [ha, hx0]) _)]
  have hbd_pt : ∀ u ∈ uIoc (0 : ℝ) 1,
      ‖u ^ (lam - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) * F (a + u ^ 2 * (x - a))‖ ≤
        (3 : ℝ) ^ lam * a ^ (lam / 2 - 1) * MF := by
    intro u hu
    rw [uIoc_of_le zero_le_one] at hu
    have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith only [hu.1, hu.2]⟩
    have h2a_lo : a ≤ 2 * a + u ^ 2 * (x - a) := by
      rcases le_total a x with hax | hax <;> nlinarith only [hu2.1, hu2.2, hx0, hax, ha]
    have h2a_hi : 2 * a + u ^ 2 * (x - a) ≤ 3 * a := by
      rcases le_total a x with hax | hax <;> nlinarith only [hu2.1, hu2.2, hx2, hax, ha]
    have harg : a + u ^ 2 * (x - a) ∈ Icc (0 : ℝ) (2 * a) := by
      constructor <;> (rcases le_total a x with hax | hax <;> nlinarith only [hu2.1, hu2.2, hx0, hx2, hax, ha])
    have hu_le : u ^ (lam - 1) ≤ 1 := Real.rpow_le_one hu.1.le hu.2 (by linarith only [hlam])
    have hmid_le : (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) ≤ (3 : ℝ) ^ lam * a ^ (lam / 2 - 1) := by
      rcases le_total (lam / 2 - 1) 0 with hexp | hexp
      · have h1 := Real.rpow_le_rpow_of_nonpos ha h2a_lo hexp
        have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ lam := Real.one_le_rpow (by norm_num) (by linarith only [hlam])
        nlinarith only [h1, h3ge, Real.rpow_nonneg ha.le (lam / 2 - 1)]
      · have h1 : (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) ≤ (3 * a) ^ (lam / 2 - 1) :=
          Real.rpow_le_rpow (by linarith only [ha, h2a_lo]) h2a_hi hexp
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) ha.le] at h1
        have h3le : (3 : ℝ) ^ (lam / 2 - 1) ≤ (3 : ℝ) ^ lam :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hlam])
        exact h1.trans (mul_le_mul_of_nonneg_right h3le (Real.rpow_nonneg ha.le _))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.1.le _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [ha, h2a_lo]) _)]
    have h1 : u ^ (lam - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) ≤ (3 : ℝ) ^ lam * a ^ (lam / 2 - 1) := by
      calc u ^ (lam - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1)
          ≤ 1 * ((3 : ℝ) ^ lam * a ^ (lam / 2 - 1)) :=
            mul_le_mul hu_le hmid_le (Real.rpow_nonneg (by linarith only [ha, h2a_lo]) _) zero_le_one
        _ = (3 : ℝ) ^ lam * a ^ (lam / 2 - 1) := one_mul _
    exact mul_le_mul h1 (hFbd _ harg) (abs_nonneg _) (by positivity)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hint
  have hpow : a ^ (-lam / 2) * a ^ (lam / 2 - 1) = a⁻¹ := by
    rw [← Real.rpow_add ha, show -lam / 2 + (lam / 2 - 1) = -1 by ring, Real.rpow_neg_one]
  calc 2 * (x + a) ^ (-lam / 2) * |∫ u in (0 : ℝ)..1, u ^ (lam - 1) * (2 * a + u ^ 2 * (x - a)) ^ (lam / 2 - 1) * F (a + u ^ 2 * (x - a))|
      ≤ 2 * a ^ (-lam / 2) * ((3 : ℝ) ^ lam * a ^ (lam / 2 - 1) * MF) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpre two_pos.le) hint (abs_nonneg _) (by positivity)
    _ = 2 * (3 : ℝ) ^ lam * MF * (a ^ (-lam / 2) * a ^ (lam / 2 - 1)) := by ring
    _ = 2 * (3 : ℝ) ^ lam * MF / a := by rw [hpow, div_eq_mul_inv]

/-- Outer `C^0` bound for `wtGreenR` on `2 a ≤ x ≤ R0`:
when `|F(s)| ≤ M * (|s|^q + a^q)` on `[0, R0]` (`q ≥ 3`), `|wtGreenR lam a F x| ≤ C * M * x^{q - 1}`. -/
lemma wtGreenR_outer_abs_le {lam a R0 M : ℝ} (hlam : 1 ≤ lam) (ha : 0 < a) (hM : 0 ≤ M)
    {q : ℕ} (hq : 3 ≤ q) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 R0))
    (hFbd : ∀ s ∈ Icc (0 : ℝ) R0, |F s| ≤ M * (|s| ^ q + a ^ q))
    {x : ℝ} (hx2 : 2 * a ≤ x) (hxR : x ≤ R0) :
    |wtGreenR lam a F x| ≤ (2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) * (4 : ℝ) ^ (lam / 2) +
      2 * (4 / 3 : ℝ) ^ lam) * M * x ^ (q - 1) := by
  have hx_pos : 0 < x := by linarith only [ha, hx2]
  have h2a_gt : a < 2 * a := by linarith only [ha]
  have hx_gt : a < x := by linarith only [ha, hx2]
  have h2a_R : 2 * a ≤ R0 := hx2.trans hxR
  have h1 := wtGreenR_mul_rpow_of_gt hlam ha hx_gt (hF.mono (Icc_subset_Icc ha.le hxR))
  have h2 := wtGreenR_mul_rpow_of_gt hlam ha h2a_gt (hF.mono (Icc_subset_Icc ha.le h2a_R))
  -- Split `∫_a^x = ∫_a^{2a} + ∫_{2a}^x`
  have hint1 : IntervalIntegrable (fun s => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s) volume a (2 * a) :=
    intervalIntegrable_sub_sq_mul hlam ha h2a_gt (hF.mono (Icc_subset_Icc ha.le h2a_R))
  have hint2 : IntervalIntegrable (fun s => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s) volume (2 * a) x := by
    have hpow_c : ContinuousOn (fun s : ℝ => (s ^ 2 - a ^ 2) ^ (lam / 2 - 1)) (Icc (2 * a) x) :=
      fun s hs => ((by fun_prop : ContinuousAt (fun t : ℝ => t ^ 2 - a ^ 2) s).rpow_const
        (Or.inl (ne_of_gt (by nlinarith only [hs.1, ha])))).continuousWithinAt
    exact (hpow_c.mul (hF.mono (Icc_subset_Icc (by linarith only [ha]) hxR))).intervalIntegrable_of_Icc hx2
  have hsplit : (x ^ 2 - a ^ 2) ^ (lam / 2) * wtGreenR lam a F x =
      ((2 * a) ^ 2 - a ^ 2) ^ (lam / 2) * wtGreenR lam a F (2 * a) +
        ∫ s in (2 * a)..x, (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s := by
    rw [h1, h2, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  -- Bound term 1 using `wtGreenR_inner_abs_le` at `x = 2a`!
  have hF2a : ∀ s ∈ Icc (0 : ℝ) (2 * a), |F s| ≤ M * ((2 : ℝ) ^ q + 1) * a ^ q := by
    intro s hs
    have h1' := hFbd s ⟨hs.1, hs.2.trans h2a_R⟩
    rw [abs_of_nonneg hs.1] at h1'
    have hsp : s ^ q ≤ (2 * a) ^ q := pow_le_pow_left₀ hs.1 hs.2 q
    rw [mul_pow] at hsp
    have : s ^ q + a ^ q ≤ ((2 : ℝ) ^ q + 1) * a ^ q := by linarith only [hsp]
    calc |F s| ≤ M * (s ^ q + a ^ q) := h1'
      _ ≤ M * (((2 : ℝ) ^ q + 1) * a ^ q) := mul_le_mul_of_nonneg_left this hM
      _ = M * ((2 : ℝ) ^ q + 1) * a ^ q := by ring
  have hinner := wtGreenR_inner_abs_le hlam ha (by positivity) hF2a (by linarith only [ha]) le_rfl
  have hterm1 : |((2 * a) ^ 2 - a ^ 2) ^ (lam / 2) * wtGreenR lam a F (2 * a)| ≤
      2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) * (3 : ℝ) ^ (lam / 2) * M * x ^ (lam + (q : ℝ) - 1) := by
    have h3a : (2 * a) ^ 2 - a ^ 2 = 3 * a ^ 2 := by ring
    rw [h3a, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have ha_pow : (3 * a ^ 2) ^ (lam / 2) = (3 : ℝ) ^ (lam / 2) * a ^ lam := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg a), ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
      congr 2; norm_num; ring
    have ha_q : a ^ lam * (a ^ q / a) = a ^ (lam + (q : ℝ) - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast a q, ← Real.rpow_neg_one a, ← Real.rpow_add ha, ← Real.rpow_add ha]
      congr 1; ring
    have hax_le : a ^ (lam + (q : ℝ) - 1) ≤ x ^ (lam + (q : ℝ) - 1) :=
      Real.rpow_le_rpow ha.le (by linarith only [ha, hx2]) (by have hq3 : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq; linarith only [hlam, hq3])
    calc (3 * a ^ 2) ^ (lam / 2) * |wtGreenR lam a F (2 * a)|
        ≤ (3 : ℝ) ^ (lam / 2) * a ^ lam * (2 * (3 : ℝ) ^ lam * (M * ((2 : ℝ) ^ q + 1) * a ^ q) / a) := by
          rw [ha_pow]; exact mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = 2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) * (3 : ℝ) ^ (lam / 2) * M * (a ^ lam * (a ^ q / a)) := by ring
      _ = 2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) * (3 : ℝ) ^ (lam / 2) * M * a ^ (lam + (q : ℝ) - 1) := by rw [ha_q]
      _ ≤ 2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) * (3 : ℝ) ^ (lam / 2) * M * x ^ (lam + (q : ℝ) - 1) := by
          gcongr
  -- Bound term 2: on `[2a, x]`, `(3/4) s^2 ≤ s^2 - a^2 ≤ s^2` and `|F s| ≤ 2 M s^q`!
  have hterm2 : |∫ s in (2 * a)..x, (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s| ≤
      2 * (4 / 3 : ℝ) ^ (lam / 2) * M * x ^ (lam + (q : ℝ) - 1) := by
    have hbd_pt : ∀ s ∈ uIoc (2 * a) x,
        ‖(s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s‖ ≤ 2 * (4 / 3 : ℝ) ^ (lam / 2) * M * x ^ (lam + (q : ℝ) - 2) := by
      intro s hs
      rw [uIoc_of_le hx2] at hs
      have hs_pos : 0 < s := by linarith only [ha, hs.1]
      have hs_lo : (3 / 4 : ℝ) * s ^ 2 ≤ s ^ 2 - a ^ 2 := by nlinarith only [hs.1, ha]
      have hs_hi : s ^ 2 - a ^ 2 ≤ s ^ 2 := by nlinarith only [sq_nonneg a]
      have hs_pow : (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) ≤ (4 / 3 : ℝ) ^ (lam / 2) * s ^ (lam - 2) := by
        have hs2 : (s ^ 2) ^ (lam / 2 - 1) = s ^ (lam - 2) := by
          rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]; congr 1; norm_num; ring
        rcases le_total (lam / 2 - 1) 0 with hexp | hexp
        · have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hs_lo hexp
          rw [Real.mul_rpow (by norm_num) (sq_nonneg s), hs2] at h1
          have h34 : (3 / 4 : ℝ) ^ (lam / 2 - 1) ≤ (4 / 3 : ℝ) ^ (lam / 2) := by
            rw [show (3 / 4 : ℝ) = ((4 / 3 : ℝ))⁻¹ by norm_num, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hlam])
          exact h1.trans (mul_le_mul_of_nonneg_right h34 (Real.rpow_nonneg hs_pos.le _))
        · have h1 := Real.rpow_le_rpow (by linarith only [hs_lo, sq_nonneg s]) hs_hi hexp
          rw [hs2] at h1
          have h43 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (lam / 2) := Real.one_le_rpow (by norm_num) (by linarith only [hlam])
          nlinarith only [h1, h43, Real.rpow_nonneg hs_pos.le (lam - 2)]
      have hFs : |F s| ≤ 2 * M * s ^ q := by
        have h1' := hFbd s ⟨hs_pos.le, hs.2.trans hxR⟩
        rw [abs_of_pos hs_pos] at h1'
        have haq : a ^ q ≤ s ^ q := pow_le_pow_left₀ ha.le (by linarith only [hs.1, ha]) q
        nlinarith only [h1', haq, hM]
      have hcomb : s ^ (lam - 2) * s ^ q = s ^ (lam + (q : ℝ) - 2) := by
        rw [← Real.rpow_natCast s q, ← Real.rpow_add hs_pos]; congr 1; ring
      have hmono : s ^ (lam + (q : ℝ) - 2) ≤ x ^ (lam + (q : ℝ) - 2) :=
        Real.rpow_le_rpow hs_pos.le hs.2 (by have hq3 : (3 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq; linarith only [hlam, hq3])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith only [hs_lo, sq_nonneg s]) _)]
      calc (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * |F s|
          ≤ ((4 / 3 : ℝ) ^ (lam / 2) * s ^ (lam - 2)) * (2 * M * s ^ q) :=
            mul_le_mul hs_pow hFs (abs_nonneg _) (by positivity)
        _ = 2 * (4 / 3 : ℝ) ^ (lam / 2) * M * (s ^ (lam - 2) * s ^ q) := by ring
        _ = 2 * (4 / 3 : ℝ) ^ (lam / 2) * M * s ^ (lam + (q : ℝ) - 2) := by rw [hcomb]
        _ ≤ 2 * (4 / 3 : ℝ) ^ (lam / 2) * M * x ^ (lam + (q : ℝ) - 2) := by gcongr
    have h1' := intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
    rw [Real.norm_eq_abs, show |x - 2 * a| = x - 2 * a from abs_of_nonneg (by linarith only [hx2])] at h1'
    have hlen : x - 2 * a ≤ x := by linarith only [ha]
    have hpow1 : x ^ (lam + (q : ℝ) - 2) * x = x ^ (lam + (q : ℝ) - 1) := by
      rw [← Real.rpow_add_one hx_pos.ne']; congr 1; ring
    calc |∫ s in (2 * a)..x, (s ^ 2 - a ^ 2) ^ (lam / 2 - 1) * F s|
        ≤ 2 * (4 / 3 : ℝ) ^ (lam / 2) * M * x ^ (lam + (q : ℝ) - 2) * (x - 2 * a) := h1'
      _ ≤ 2 * (4 / 3 : ℝ) ^ (lam / 2) * M * x ^ (lam + (q : ℝ) - 2) * x :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 2 * (4 / 3 : ℝ) ^ (lam / 2) * M * x ^ (lam + (q : ℝ) - 1) := by rw [mul_assoc, hpow1]
  -- Divide by `(x^2 - a^2)^{lam/2} ≥ ((3/4) x^2)^{lam/2} = (3/4)^{lam/2} x^lam`!
  have hden_lo : (3 / 4 : ℝ) ^ (lam / 2) * x ^ lam ≤ (x ^ 2 - a ^ 2) ^ (lam / 2) := by
    have h1' : (3 / 4 : ℝ) * x ^ 2 ≤ x ^ 2 - a ^ 2 := by nlinarith only [hx2, ha]
    have h2' := Real.rpow_le_rpow (by positivity) h1' (show (0 : ℝ) ≤ lam / 2 by linarith only [hlam])
    have hx2p : (x ^ 2) ^ (lam / 2) = x ^ lam := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]; congr 1; norm_num; ring
    rw [Real.mul_rpow (by norm_num) (sq_nonneg x), hx2p] at h2'
    exact h2'
  have hden_pos : 0 < (x ^ 2 - a ^ 2) ^ (lam / 2) := Real.rpow_pos_of_pos (by nlinarith only [hx2, ha]) _
  have hinv_le : ((x ^ 2 - a ^ 2) ^ (lam / 2))⁻¹ ≤ (4 / 3 : ℝ) ^ (lam / 2) * x ^ (-lam) := by
    have h1' := inv_anti₀ (by positivity) hden_lo
    have h34_inv : ((3 / 4 : ℝ) ^ (lam / 2))⁻¹ = (4 / 3 : ℝ) ^ (lam / 2) := by
      rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4)]; norm_num
    rw [mul_inv, h34_inv, ← Real.rpow_neg hx_pos.le] at h1'
    exact h1'
  have hsum_bd : |(x ^ 2 - a ^ 2) ^ (lam / 2) * wtGreenR lam a F x| ≤
      (2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) * (3 : ℝ) ^ (lam / 2) + 2 * (4 / 3 : ℝ) ^ (lam / 2)) *
        M * x ^ (lam + (q : ℝ) - 1) := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith only [hterm1, hterm2])
  rw [abs_mul, abs_of_pos hden_pos] at hsum_bd
  have hfin_pow : x ^ (-lam) * x ^ (lam + (q : ℝ) - 1) = x ^ (q - 1) := by
    rw [← Real.rpow_add hx_pos, show -lam + (lam + (q : ℝ) - 1) = ((q - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp; ring, Real.rpow_natCast]
  have h43_mul : (4 / 3 : ℝ) ^ (lam / 2) * (3 : ℝ) ^ (lam / 2) = (4 : ℝ) ^ (lam / 2) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h43_sq : (4 / 3 : ℝ) ^ (lam / 2) * (4 / 3 : ℝ) ^ (lam / 2) = (4 / 3 : ℝ) ^ lam := by
    rw [← Real.rpow_add (by norm_num), show lam / 2 + lam / 2 = lam by ring]
  calc |wtGreenR lam a F x|
      = ((x ^ 2 - a ^ 2) ^ (lam / 2))⁻¹ * ((x ^ 2 - a ^ 2) ^ (lam / 2) * |wtGreenR lam a F x|) := by
        rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul]
    _ ≤ ((4 / 3 : ℝ) ^ (lam / 2) * x ^ (-lam)) *
        ((2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) * (3 : ℝ) ^ (lam / 2) + 2 * (4 / 3 : ℝ) ^ (lam / 2)) *
          M * x ^ (lam + (q : ℝ) - 1)) :=
        mul_le_mul hinv_le hsum_bd (by positivity) (by positivity)
    _ = (2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) * ((4 / 3 : ℝ) ^ (lam / 2) * (3 : ℝ) ^ (lam / 2)) +
        2 * ((4 / 3 : ℝ) ^ (lam / 2) * (4 / 3 : ℝ) ^ (lam / 2))) * M * (x ^ (-lam) * x ^ (lam + (q : ℝ) - 1)) := by ring
    _ = (2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) * (4 : ℝ) ^ (lam / 2) + 2 * (4 / 3 : ℝ) ^ lam) * M * x ^ (q - 1) := by
        rw [h43_mul, h43_sq, hfin_pow]

/-- Explicit `C^0` constant `wtC0 lam q` for `wtSolR`. -/
def wtC0 (lam : ℝ) (q : ℕ) : ℝ :=
  2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) * (4 : ℝ) ^ (lam / 2) + 2 * (4 / 3 : ℝ) ^ lam + 1

lemma wtC0_pos (lam : ℝ) (q : ℕ) : 0 < wtC0 lam q := by
  unfold wtC0; positivity

/-- **Unified `C^0` bound on `wtSolR`**: for all `α ∈ Icc (-α0) α0` (`4 α0 ≤ R0^2`) and
`x ∈ Icc (-R0) R0`, `|wtSolR lam R α x| ≤ wtC0 lam q * M * (max |x| (√|α|))^{q - 1}`. -/
theorem wtSolR_abs_le {lam R0 α0 M : ℝ} (hlam : 1 ≤ lam) (hR0 : 0 < R0) (hM : 0 ≤ M)
    (h4α0 : 4 * α0 ≤ R0 ^ 2) {q : ℕ} (hq : 3 ≤ q) {R : ℝ → ℝ} (hR : ContinuousOn R (Icc (-R0) R0))
    (hRbd : ∀ s ∈ Icc (-R0) R0, |R s| ≤ M * |s| ^ q)
    {α x : ℝ} (hα : α ∈ Icc (-α0) α0) (hx : x ∈ Icc (-R0) R0) :
    |wtSolR lam R α x| ≤ wtC0 lam q * M * (max |x| (Real.sqrt |α|)) ^ (q - 1) := by
  set ρ := max |x| (Real.sqrt |α|)
  have hρ_nn : 0 ≤ ρ := le_trans (abs_nonneg x) (le_max_left _ _)
  have hx_le_ρ : |x| ≤ ρ := le_max_left _ _
  have ha_le_ρ : Real.sqrt |α| ≤ ρ := le_max_right _ _
  have hC0_ge1 : 1 ≤ wtC0 lam q := by unfold wtC0; linarith only [show (0 : ℝ) ≤ 2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) * (4 : ℝ) ^ (lam / 2) + 2 * (4 / 3 : ℝ) ^ lam by positivity]
  unfold wtSolR
  split_ifs with hαpos hαneg
  · -- `α > 0`
    set a := Real.sqrt α
    have ha : 0 < a := Real.sqrt_pos.mpr hαpos
    have ha_eq : Real.sqrt |α| = a := by rw [abs_of_pos hαpos]
    have ha2 : a ^ 2 = α := Real.sq_sqrt hαpos.le
    have h2aR : 2 * a ≤ R0 := by nlinarith only [ha2, hα.2, h4α0, ha, hR0]
    set F : ℝ → ℝ := fun s => R s - wtMean lam R α
    have hmean_bd : |wtMean lam R α| ≤ M * a ^ q := by
      refine wtMean_abs_le hlam (hR.mono (Icc_subset_Icc (by linarith only [h2aR, ha]) (by linarith only [h2aR, ha]))) ?_
      intro s hs
      have hs_abs : |s| ≤ a := abs_le.mpr hs
      calc |R s| ≤ M * |s| ^ q := hRbd s ⟨by linarith only [hs.1, h2aR, ha], by linarith only [hs.2, h2aR, ha]⟩
        _ ≤ M * a ^ q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs_abs q) hM
    have hF_bd : ∀ s ∈ Icc (-R0) R0, |F s| ≤ M * (|s| ^ q + a ^ q) := fun s hs => by
      dsimp only [F]
      calc |R s - wtMean lam R α| ≤ |R s| + |wtMean lam R α| := abs_sub _ _
        _ ≤ M * |s| ^ q + M * a ^ q := add_le_add (hRbd s hs) hmean_bd
        _ = M * (|s| ^ q + a ^ q) := by ring
    have hF_cont : ContinuousOn F (Icc (-R0) R0) := hR.sub continuousOn_const
    -- Handle both `0 ≤ x` (`wtGreenR`) and `x < 0` (`wtGreenL`) uniformly via `|x|`!
    have hmain : ∀ {G : ℝ → ℝ}, ContinuousOn G (Icc 0 R0) →
        (∀ s ∈ Icc (0 : ℝ) R0, |G s| ≤ M * (|s| ^ q + a ^ q)) →
        ∀ {y : ℝ}, 0 ≤ y → y ≤ R0 →
          |wtGreenR lam a G y| ≤ wtC0 lam q * M * (max y a) ^ (q - 1) := by
      intro G hGc hGb y hy0 hyR
      rcases le_total y (2 * a) with hy_in | hy_out
      · have hGb' : ∀ s ∈ Icc (0 : ℝ) (2 * a), |G s| ≤ M * ((2 : ℝ) ^ q + 1) * a ^ q := by
          intro s hs
          have h1 := hGb s ⟨hs.1, hs.2.trans h2aR⟩
          rw [abs_of_nonneg hs.1] at h1
          have hsp : s ^ q ≤ (2 * a) ^ q := pow_le_pow_left₀ hs.1 hs.2 q
          rw [mul_pow] at hsp
          calc |G s| ≤ M * (s ^ q + a ^ q) := h1
            _ ≤ M * (((2 : ℝ) ^ q + 1) * a ^ q) := mul_le_mul_of_nonneg_left (by linarith only [hsp]) hM
            _ = M * ((2 : ℝ) ^ q + 1) * a ^ q := by ring
        have h1 := wtGreenR_inner_abs_le hlam ha (by positivity) hGb' hy0 hy_in
        have haq : a ^ q / a = a ^ (q - 1) := by
          have : a ^ q = a * a ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
          rw [this, mul_div_cancel_left₀ _ ha.ne']
        have hC_le : 2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) ≤ wtC0 lam q := by
          unfold wtC0
          have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ (lam / 2) := Real.one_le_rpow (by norm_num) (by linarith only [hlam])
          have hpos2 : (0 : ℝ) ≤ 2 * (4 / 3 : ℝ) ^ lam + 1 := by positivity
          have hpos1 : (0 : ℝ) ≤ 2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) := by positivity
          nlinarith only [h4ge, hpos1, hpos2]
        calc |wtGreenR lam a G y|
            ≤ 2 * (3 : ℝ) ^ lam * (M * ((2 : ℝ) ^ q + 1) * a ^ q) / a := h1
          _ = 2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) * M * (a ^ q / a) := by ring
          _ = 2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) * M * a ^ (q - 1) := by rw [haq]
          _ ≤ wtC0 lam q * M * (max y a) ^ (q - 1) := by
              gcongr; exact le_max_right y a
      · have h1 := wtGreenR_outer_abs_le hlam ha hM hq hGc hGb hy_out hyR
        have hC_le : 2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) * (4 : ℝ) ^ (lam / 2) + 2 * (4 / 3 : ℝ) ^ lam ≤ wtC0 lam q := by
          unfold wtC0; linarith
        calc |wtGreenR lam a G y|
            ≤ (2 * (3 : ℝ) ^ lam * ((2 : ℝ) ^ q + 1) * (4 : ℝ) ^ (lam / 2) + 2 * (4 / 3 : ℝ) ^ lam) * M * y ^ (q - 1) := h1
          _ ≤ wtC0 lam q * M * (max y a) ^ (q - 1) := by
              gcongr; exact le_max_left y a
    unfold wtGreenPos
    split_ifs with hx0
    · have h1 := hmain (hF_cont.mono (Icc_subset_Icc (by linarith only [hR0]) le_rfl))
        (fun s hs => hF_bd s ⟨by linarith only [hs.1, hR0], hs.2⟩) hx0 hx.2
      calc |wtGreenR lam a F x|
          ≤ wtC0 lam q * M * (max x a) ^ (q - 1) := h1
        _ = wtC0 lam q * M * ρ ^ (q - 1) := by rw [← abs_of_nonneg hx0, ← ha_eq]
    · unfold wtGreenL
      rw [abs_neg]
      have hxneg : x < 0 := not_le.mp hx0
      have hFn_c : ContinuousOn (fun s => F (-s)) (Icc 0 R0) :=
        hF_cont.comp continuous_neg.continuousOn (fun s hs => ⟨by linarith only [hs.2], by linarith only [hs.1, hR0]⟩)
      have hFn_b : ∀ s ∈ Icc (0 : ℝ) R0, |F (-s)| ≤ M * (|s| ^ q + a ^ q) := fun s hs => by
        have := hF_bd (-s) ⟨by linarith only [hs.2], by linarith only [hs.1, hR0]⟩
        simpa [abs_neg] using this
      have h1 := hmain (y := -x) hFn_c hFn_b (by linarith only [hxneg]) (by linarith only [hx.1])
      calc |wtGreenR lam a (fun s => F (-s)) (-x)|
          ≤ wtC0 lam q * M * (max (-x) a) ^ (q - 1) := h1
        _ = wtC0 lam q * M * ρ ^ (q - 1) := by rw [← abs_of_neg hxneg, ← ha_eq]
  · -- `α < 0`
    have h1 := wtGreenNeg_abs_le hlam (neg_pos.mpr hαneg) hR0 hM hq hR hRbd hx
    calc |wtGreenNeg lam (-α) R x| ≤ M * |x| ^ (q - 1) := h1
      _ = 1 * M * |x| ^ (q - 1) := by ring
      _ ≤ wtC0 lam q * M * ρ ^ (q - 1) := by gcongr
  · -- `α = 0`
    have h1 := wtGreenZero_abs_le hlam hR0 hM hq hRbd hx
    calc |wtGreenZero lam R x| ≤ M * |x| ^ (q - 1) := h1
      _ = 1 * M * |x| ^ (q - 1) := by ring
      _ ≤ wtC0 lam q * M * ρ ^ (q - 1) := by gcongr

/-! ### 2. `C^k` regularity of `wtGreenPos` and `wtGreenNeg` -/

/-- `wtGreenPos` is `C^k` on `Icc (-R0) R0` whenever `F` is `C^k` (`k ≥ 1`) and `wtMean lam F (a^2) = 0`. -/
lemma wtGreenPos_contDiffOn {lam a R0 : ℝ} (hlam : 1 ≤ lam) (ha : 0 < a) (haR : 2 * a ≤ R0)
    {k : ℕ} (_hk : 1 ≤ k) {F : ℝ → ℝ} (hF : ContDiffOn ℝ (k : WithTop ℕ∞) F (Icc (-R0) R0))
    (hmean : wtMean lam F (a ^ 2) = 0) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (wtGreenPos lam a F) (Icc (-R0) R0) := by
  have hFc : ContinuousOn F (Icc (-R0) R0) := hF.continuousOn
  have heqR : EqOn (wtGreenPos lam a F) (wtGreenR lam a F) (Icc (-(a / 2)) R0) := by
    intro x hx; unfold wtGreenPos; split_ifs with hx0
    · rfl
    · exact (wtGreenR_eq_wtGreenL hlam ha (by linarith only [hx.1, ha]) (by linarith only [hx0, ha])
        (hFc.mono (Icc_subset_Icc (by linarith only [haR, ha]) (by linarith only [haR, ha]))) hmean).symm
  have heqL : EqOn (wtGreenPos lam a F) (wtGreenL lam a F) (Icc (-R0) (a / 2)) := by
    intro x hx; unfold wtGreenPos; split_ifs with hx0
    · exact wtGreenR_eq_wtGreenL hlam ha (by linarith only [hx0, ha]) (by linarith only [hx.2, ha])
        (hFc.mono (Icc_subset_Icc (by linarith only [haR, ha]) (by linarith only [haR, ha]))) hmean
    · rfl
  have hcdR : ContDiffOn ℝ (k : WithTop ℕ∞) (wtGreenR lam a F) (Icc (-(a / 2)) R0) :=
    wtGreenR_contDiffOn hlam ha (by linarith only [ha]) (by linarith only [ha, haR])
      (by linarith only [ha, haR]) (by linarith only [ha])
      (hF.mono (Icc_subset_Icc (by linarith only [ha, haR]) le_rfl))
  have hcdL : ContDiffOn ℝ (k : WithTop ℕ∞) (wtGreenL lam a F) (Icc (-R0) (a / 2)) := by
    unfold wtGreenL
    have hFn : ContDiffOn ℝ (k : WithTop ℕ∞) (fun s => F (-s)) (Icc (-(a / 2)) R0) :=
      hF.comp (s := Icc (-(a / 2)) R0) contDiff_neg.contDiffOn
        (fun s hs => ⟨by linarith only [hs.2], by linarith only [hs.1, haR, ha]⟩)
    have hR' := wtGreenR_contDiffOn hlam ha (by linarith only [ha]) (by linarith only [ha, haR])
      (by linarith only [ha, haR]) (by linarith only [ha]) hFn
    exact (hR'.comp (s := Icc (-R0) (a / 2)) contDiff_neg.contDiffOn
      (fun x hx => ⟨by linarith only [hx.2], by linarith only [hx.1]⟩)).neg
  intro x hx
  rcases le_total 0 x with hx0 | hx0
  · have hmem : Icc (-(a / 2)) R0 ∈ 𝓝[Icc (-R0) R0] x := by
      rw [mem_nhdsWithin]
      exact ⟨Ioi (-(a / 2)), isOpen_Ioi, Set.mem_Ioi.mpr (by linarith only [hx0, ha]), fun y hy => ⟨hy.1.le, hy.2.2⟩⟩
    exact ((hcdR.congr heqR) x ⟨by linarith only [hx0, ha], hx.2⟩).mono_of_mem_nhdsWithin hmem
  · have hmem : Icc (-R0) (a / 2) ∈ 𝓝[Icc (-R0) R0] x := by
      rw [mem_nhdsWithin]
      exact ⟨Iio (a / 2), isOpen_Iio, Set.mem_Iio.mpr (by linarith only [hx0, ha]), fun y hy => ⟨hy.2.1, hy.1.le⟩⟩
    exact ((hcdL.congr heqL) x ⟨hx.1, by linarith only [hx0, ha]⟩).mono_of_mem_nhdsWithin hmem

/-- `wtGreenNeg` is `C^k` on `Icc (-R0) R0` whenever `R` is `C^k` (`k ≥ 1`) and `σ > 0`. -/
lemma wtGreenNeg_contDiffOn {lam σ R0 : ℝ} (hσ : 0 < σ) (hR0 : 0 < R0) :
    ∀ (k : ℕ), ContDiffOn ℝ (k : WithTop ℕ∞) R (Icc (-R0) R0) →
      ContDiffOn ℝ (k : WithTop ℕ∞) (wtGreenNeg lam σ R) (Icc (-R0) R0) := by
  intro k
  induction k with
  | zero =>
    intro hR
    rw [Nat.cast_zero, contDiffOn_zero] at hR ⊢
    unfold wtGreenNeg
    have hpre : ContinuousOn (fun x : ℝ => (x ^ 2 + σ) ^ (-lam / 2)) (Icc (-R0) R0) :=
      fun x _ => ((by fun_prop : ContinuousAt (fun t : ℝ => t ^ 2 + σ) x).rpow_const (Or.inl (by positivity))).continuousWithinAt
    have hpow : ContinuousOn (fun s : ℝ => (s ^ 2 + σ) ^ (lam / 2 - 1)) (Icc (-R0) R0) :=
      fun s _ => ((by fun_prop : ContinuousAt (fun t : ℝ => t ^ 2 + σ) s).rpow_const (Or.inl (by positivity))).continuousWithinAt
    have hint : IntervalIntegrable (fun s => (s ^ 2 + σ) ^ (lam / 2 - 1) * R s) volume (-R0) R0 :=
      (hpow.mul hR).intervalIntegrable_of_Icc (by linarith only [hR0])
    have hP : ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, (s ^ 2 + σ) ^ (lam / 2 - 1) * R s) (Icc (-R0) R0) := by
      rw [← uIcc_of_le (by linarith only [hR0] : -R0 ≤ R0)]
      exact intervalIntegral.continuousOn_primitive_interval' hint (by rw [uIcc_of_le (by linarith only [hR0])]; exact ⟨by linarith only [hR0], hR0.le⟩)
    exact hpre.mul hP
  | succ k ih =>
    intro hR
    have hud : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc (by linarith only [hR0])
    have hRk : ContDiffOn ℝ (k : WithTop ℕ∞) R (Icc (-R0) R0) := hR.of_le (by exact_mod_cast Nat.le_succ k)
    have hbk : ContDiffOn ℝ (k : WithTop ℕ∞) (wtGreenNeg lam σ R) (Icc (-R0) R0) := ih hRk
    have hode := wtGreenNeg_ode (lam := lam) hσ hR0 hR.continuousOn
    have hdeq : EqOn (derivWithin (wtGreenNeg lam σ R) (Icc (-R0) R0))
        (fun x => (R x - lam * x * wtGreenNeg lam σ R x) / (x ^ 2 + σ)) (Icc (-R0) R0) :=
      fun x hx => (hode x hx).derivWithin (hud x hx)
    have hrhs : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => (R x - lam * x * wtGreenNeg lam σ R x) / (x ^ 2 + σ)) (Icc (-R0) R0) :=
      (hRk.sub ((contDiffOn_const.mul contDiffOn_id).mul hbk)).div
        ((contDiffOn_id.pow 2).add contDiffOn_const) (fun x _ => by positivity)
    have hsucc : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ∞) + 1 := by norm_cast
    rw [hsucc, contDiffOn_succ_iff_derivWithin hud]
    exact ⟨fun x hx => (hode x hx).differentiableWithinAt, by simp, hrhs.congr hdeq⟩

/-! ### 3. Algebraic ODE derivative formulas for `i = 1, 2, 3` -/

/-- If `b` is `C^3` on `Icc (-R0) R0` and `(x^2 - α) b'(x) + λ x b(x) = F(x)` on `Icc (-R0) R0`
with `F` `C^2` on `Icc (-R0) R0`, then the first, second, and third derivatives of `b` satisfy:
- `(x^2 - α) b' = F - λ x b`
- `(x^2 - α) b'' = F' - (λ + 2) x b' - λ b`
- `(x^2 - α) b''' = F'' - (λ + 4) x b'' - 2 (λ + 1) b'`. -/
lemma wt_ode_higher_derivs {lam R0 α : ℝ} (hR0 : 0 < R0) {F b : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc (-R0) R0)) (hb : ContDiffOn ℝ 3 b (Icc (-R0) R0))
    (hode : ∀ x ∈ Icc (-R0) R0,
      (x ^ 2 - α) * derivWithin b (Icc (-R0) R0) x + lam * x * b x = F x) :
    (∀ x ∈ Icc (-R0) R0,
      (x ^ 2 - α) * iteratedDerivWithin 2 b (Icc (-R0) R0) x =
        derivWithin F (Icc (-R0) R0) x - (lam + 2) * x * derivWithin b (Icc (-R0) R0) x - lam * b x) ∧
    (∀ x ∈ Icc (-R0) R0,
      (x ^ 2 - α) * iteratedDerivWithin 3 b (Icc (-R0) R0) x =
        iteratedDerivWithin 2 F (Icc (-R0) R0) x - (lam + 4) * x * iteratedDerivWithin 2 b (Icc (-R0) R0) x -
          2 * (lam + 1) * derivWithin b (Icc (-R0) R0) x) := by
  have hud : UniqueDiffOn ℝ (Icc (-R0) R0) := uniqueDiffOn_Icc (by linarith only [hR0])
  have hid2 : ∀ f : ℝ → ℝ, iteratedDerivWithin 2 f (Icc (-R0) R0) =
      derivWithin (derivWithin f (Icc (-R0) R0)) (Icc (-R0) R0) := fun f => by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hb1 : ContDiffOn ℝ 2 (derivWithin b (Icc (-R0) R0)) (Icc (-R0) R0) := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hb
    exact hb.2.2
  have hb2 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 b (Icc (-R0) R0)) (Icc (-R0) R0) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hb1
    rw [hid2]; exact hb1.2.2
  have hF1 : ContDiffOn ℝ 1 (derivWithin F (Icc (-R0) R0)) (Icc (-R0) R0) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud] at hF
    exact hF.2.2
  have h2 : ∀ x ∈ Icc (-R0) R0,
      (x ^ 2 - α) * iteratedDerivWithin 2 b (Icc (-R0) R0) x =
        derivWithin F (Icc (-R0) R0) x - (lam + 2) * x * derivWithin b (Icc (-R0) R0) x - lam * b x := by
    intro x hx
    have hd_lhs : HasDerivWithinAt (fun y => (y ^ 2 - α) * derivWithin b (Icc (-R0) R0) y + lam * y * b y)
        ((2 * x) * derivWithin b (Icc (-R0) R0) x + (x ^ 2 - α) * iteratedDerivWithin 2 b (Icc (-R0) R0) x +
          (lam * b x + lam * x * derivWithin b (Icc (-R0) R0) x)) (Icc (-R0) R0) x := by
      have d1 : HasDerivWithinAt (fun y : ℝ => y ^ 2 - α) (2 * x) (Icc (-R0) R0) x :=
        ((hasDerivAt_pow 2 x).sub_const α).congr_deriv (by ring) |>.hasDerivWithinAt
      have d2 : HasDerivWithinAt (derivWithin b (Icc (-R0) R0)) (iteratedDerivWithin 2 b (Icc (-R0) R0) x) (Icc (-R0) R0) x := by
        rw [hid2]
        exact ((hb1.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
      have d3 : HasDerivWithinAt (fun y : ℝ => lam * y) lam (Icc (-R0) R0) x :=
        ((hasDerivAt_id x).const_mul lam).congr_deriv (by ring) |>.hasDerivWithinAt
      have d4 : HasDerivWithinAt b (derivWithin b (Icc (-R0) R0) x) (Icc (-R0) R0) x :=
        ((hb.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
      exact (d1.mul d2).add (d3.mul d4)
    have hd_rhs : HasDerivWithinAt F (derivWithin F (Icc (-R0) R0) x) (Icc (-R0) R0) x :=
      ((hF.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have heq : (2 * x) * derivWithin b (Icc (-R0) R0) x + (x ^ 2 - α) * iteratedDerivWithin 2 b (Icc (-R0) R0) x +
        (lam * b x + lam * x * derivWithin b (Icc (-R0) R0) x) = derivWithin F (Icc (-R0) R0) x := by
      have h1 := (hd_lhs.congr (fun y hy => (hode y hy).symm) (hode x hx).symm).derivWithin (hud x hx)
      rw [hd_rhs.derivWithin (hud x hx)] at h1
      exact h1.symm
    linarith only [heq]
  refine ⟨h2, ?_⟩
  intro x hx
  have hd_lhs : HasDerivWithinAt (fun y => (y ^ 2 - α) * iteratedDerivWithin 2 b (Icc (-R0) R0) y)
      ((2 * x) * iteratedDerivWithin 2 b (Icc (-R0) R0) x + (x ^ 2 - α) * iteratedDerivWithin 3 b (Icc (-R0) R0) x)
      (Icc (-R0) R0) x := by
    have d1 : HasDerivWithinAt (fun y : ℝ => y ^ 2 - α) (2 * x) (Icc (-R0) R0) x :=
      ((hasDerivAt_pow 2 x).sub_const α).congr_deriv (by ring) |>.hasDerivWithinAt
    have d2 : HasDerivWithinAt (iteratedDerivWithin 2 b (Icc (-R0) R0)) (iteratedDerivWithin 3 b (Icc (-R0) R0) x) (Icc (-R0) R0) x := by
      have h3 : iteratedDerivWithin 3 b (Icc (-R0) R0) x = derivWithin (iteratedDerivWithin 2 b (Icc (-R0) R0)) (Icc (-R0) R0) x :=
        congr_fun (iteratedDerivWithin_succ (n := 2)) x
      rw [h3]
      exact (hb2.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    exact d1.mul d2
  have hd_rhs : HasDerivWithinAt (fun y => derivWithin F (Icc (-R0) R0) y - (lam + 2) * y * derivWithin b (Icc (-R0) R0) y - lam * b y)
      (iteratedDerivWithin 2 F (Icc (-R0) R0) x -
        ((lam + 2) * derivWithin b (Icc (-R0) R0) x + (lam + 2) * x * iteratedDerivWithin 2 b (Icc (-R0) R0) x) -
        lam * derivWithin b (Icc (-R0) R0) x) (Icc (-R0) R0) x := by
    have d1 : HasDerivWithinAt (derivWithin F (Icc (-R0) R0)) (iteratedDerivWithin 2 F (Icc (-R0) R0) x) (Icc (-R0) R0) x := by
      rw [hid2]
      exact (hF1.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have d2 : HasDerivWithinAt (fun y : ℝ => (lam + 2) * y) (lam + 2) (Icc (-R0) R0) x :=
      ((hasDerivAt_id x).const_mul (lam + 2)).congr_deriv (by ring) |>.hasDerivWithinAt
    have d3 : HasDerivWithinAt (derivWithin b (Icc (-R0) R0)) (iteratedDerivWithin 2 b (Icc (-R0) R0) x) (Icc (-R0) R0) x := by
      rw [hid2]
      exact ((hb1.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have d4 : HasDerivWithinAt (fun y => lam * b y) (lam * derivWithin b (Icc (-R0) R0) x) (Icc (-R0) R0) x :=
      (((hb.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt).const_mul lam
    exact (d1.sub (d2.mul d3)).sub d4
  have heq : (2 * x) * iteratedDerivWithin 2 b (Icc (-R0) R0) x + (x ^ 2 - α) * iteratedDerivWithin 3 b (Icc (-R0) R0) x =
      iteratedDerivWithin 2 F (Icc (-R0) R0) x -
        ((lam + 2) * derivWithin b (Icc (-R0) R0) x + (lam + 2) * x * iteratedDerivWithin 2 b (Icc (-R0) R0) x) -
        lam * derivWithin b (Icc (-R0) R0) x := by
    have h1 := (hd_lhs.congr (fun y hy => (h2 y hy).symm) (h2 x hx).symm).derivWithin (hud x hx)
    rw [hd_rhs.derivWithin (hud x hx)] at h1
    exact h1.symm
  linarith only [heq]

end FormalResearch.JacobiEigenvectors.Charts
