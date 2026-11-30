/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.CtMorseCubic

/-!
# Macroscopic band `fct:warp-asymp` (3): the normalised saddle phase from the deviation `F`

For a saddle `s` of the phase (`Φ'(s) = 0`, `Φ' = L - R`, `L = R(s)`), the phase `p(y) = (Φ(sy) - Φ(s)) / (s² |Φ''(s)|)` in the variable
`y = τ/s` has the exact derivative `p'(y) = (1 - y² - F(y)) / (2 + F'(1))`, `F(y) = R(sy)/L - y²` (`F(1) = 0`).  The cubic model corresponds to `F = 0`.
`phaseOfF F` is this phase, defined by the primitive `∫₁^y (1 - t² - F)`, and `phaseOfF_props` verifies, for `F` smooth with `F(1) = 0` and
`|F^{(j)}| ≤ δ K_j` on the Morse window `win0 = [3/4, 5/4]`, `δ K₁ ≤ 1/2`, every hypothesis of `saddle_cubic` on the phase:

* `p` smooth, `p(1) = p'(1) = 0`, `p''(1) = -1`, `p'' ≤ -2/5` on `win0`, `p ∈ SymW win0 1 P` with `P` depending only on `K`;
* the Taylor coefficients at `1` are `δ K_c`-close to the cubic model `Pm` (orders `≤ 6`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff Nat Real

namespace FormalResearch.SignUncertainty.FctSym

/-- The normalised saddle phase `p(y) = (∫₁^y (1 - t² - F t)) / (2 + F'(1))`. -/
noncomputable def phaseOfF (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ t in (1 : ℝ)..y, (1 - t ^ 2 - F t)) / (2 + deriv F 1)

/-- Derivatives of `1 - t²`. -/
lemma iteratedDeriv_one_sub_sq (r : ℕ) (y : ℝ) :
    iteratedDeriv r (fun t : ℝ => 1 - t ^ 2) y =
      if r = 0 then 1 - y ^ 2 else if r = 1 then -2 * y else if r = 2 then -2 else 0 := by
  have h1 : deriv (fun t : ℝ => 1 - t ^ 2) = fun t => -2 * t := by
    funext t
    have := ((hasDerivAt_pow 2 t).const_sub 1).deriv
    simpa [mul_comm] using this
  have h2 : deriv (fun t : ℝ => -2 * t) = fun _ => (-2 : ℝ) := by
    funext t
    have := ((hasDerivAt_id t).const_mul (-2 : ℝ)).deriv
    simpa using this
  rcases r with _ | _ | _ | r
  · simp
  · simp [iteratedDeriv_one, h1]
  · simp [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]
  · rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', h1, h2]
    simp [iteratedDeriv_const_zero]

/-- The primitive of a smooth function from `1` is smooth with derivative `g`. -/
lemma primitive_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun y => ∫ t in (1 : ℝ)..y, g t) ∧ deriv (fun y => ∫ t in (1 : ℝ)..y, g t) = g := by
  have hd : ∀ y, HasDerivAt (fun y => ∫ t in (1 : ℝ)..y, g t) (g y) y := fun y =>
    (hg.continuous.integral_hasStrictDerivAt 1 y).hasDerivAt
  have hder : deriv (fun y => ∫ t in (1 : ℝ)..y, g t) = g := funext fun y => (hd y).deriv
  refine ⟨?_, hder⟩
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun y => (hd y).differentiableAt, by rw [hder]; exact hg⟩

/-- Derivative of the normalised phase. -/
lemma deriv_phaseOfF {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (phaseOfF F) ∧
      deriv (phaseOfF F) = fun y => (2 + deriv F 1)⁻¹ * ((fun t : ℝ => 1 - t ^ 2) y - F y) := by
  have hg : ContDiff ℝ ∞ (fun t : ℝ => 1 - t ^ 2 - F t) := (contDiff_const.sub (contDiff_id.pow 2)).sub hF
  obtain ⟨hs, hd⟩ := primitive_smooth hg
  have hp : phaseOfF F = fun y => (2 + deriv F 1)⁻¹ * ∫ t in (1 : ℝ)..y, (1 - t ^ 2 - F t) := by
    funext y; unfold phaseOfF; rw [div_eq_inv_mul]
  rw [hp]
  refine ⟨contDiff_const.mul hs, ?_⟩
  funext y
  rw [deriv_const_mul_field', hd]

/-- `iteratedDeriv (r+1) p = q⁻¹ (iteratedDeriv r (1 - t²) - iteratedDeriv r F)`. -/
lemma iteratedDeriv_phaseOfF {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (r : ℕ) (y : ℝ) :
    iteratedDeriv (r + 1) (phaseOfF F) y = (2 + deriv F 1)⁻¹ *
      (iteratedDeriv r (fun t : ℝ => 1 - t ^ 2) y - iteratedDeriv r F y) := by
  obtain ⟨_, hd⟩ := deriv_phaseOfF hF
  rw [iteratedDeriv_succ', hd]
  have h1 : ContDiffAt ℝ r (fun t : ℝ => 1 - t ^ 2) y :=
    (contDiff_const.sub (contDiff_id.pow 2)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have h2 : ContDiffAt ℝ r F y := hF.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hfun : (fun y : ℝ => (2 + deriv F 1)⁻¹ * ((fun t : ℝ => 1 - t ^ 2) y - F y)) =
      fun y => (2 + deriv F 1)⁻¹ * ((((fun t : ℝ => 1 - t ^ 2) - F : ℝ → ℝ)) y) := rfl
  rw [hfun, iteratedDeriv_const_mul_field]
  change _ * iteratedDeriv r ((fun t : ℝ => 1 - t ^ 2) - F) y = _
  rw [iteratedDeriv_sub h1 h2]

/-- **The normalised saddle phase satisfies the hypotheses of `saddle_cubic`** (see the module docstring). -/
theorem phaseOfF_props (Kf : ℕ → ℝ) (hKf : ∀ j, 0 ≤ Kf j) :
    ∃ (P : ℕ → ℝ) (Kc : ℝ), (∀ r, 0 ≤ P r) ∧ 0 ≤ Kc ∧
      ∀ {F : ℝ → ℝ} {δ : ℝ}, ContDiff ℝ ∞ F → F 1 = 0 → 0 ≤ δ → δ ≤ 1 → δ * Kf 1 ≤ 1 / 2 →
        (∀ j : ℕ, ∀ y ∈ win0, |iteratedDeriv j F y| ≤ δ * Kf j) →
        ContDiff ℝ ∞ (phaseOfF F) ∧ SymW win0 (fun _ => (1 : ℝ)) P (phaseOfF F) ∧
        (∀ z ∈ win0, iteratedDeriv 2 (phaseOfF F) z ≤ -(2 / 5)) ∧
        phaseOfF F 1 = 0 ∧ deriv (phaseOfF F) 1 = 0 ∧ iteratedDeriv 2 (phaseOfF F) 1 = -1 ∧
        ∀ k ≤ 6, |tc (phaseOfF F) k| ≤ 1 + Kc ∧ |tc (phaseOfF F) k - Pm k| ≤ δ * Kc := by
  refine ⟨fun r => (5 / 4) ^ r * (4 + Kf 0 + Kf (r - 1)), Kf 1 + Kf 2 + Kf 3 + Kf 4 + Kf 5,
    fun r => by have := hKf 0; have := hKf (r - 1); positivity,
    by have := hKf 1; have := hKf 2; have := hKf 3; have := hKf 4; have := hKf 5; positivity, ?_⟩
  intro F δ hF hF1 hδ0 hδ1 hδK hFb
  have hKc : 0 ≤ Kf 1 + Kf 2 + Kf 3 + Kf 4 + Kf 5 := by
    have := hKf 1; have := hKf 2; have := hKf 3; have := hKf 4; have := hKf 5; positivity
  have h1win : (1 : ℝ) ∈ win0 := ⟨by norm_num, by norm_num⟩
  have hF'1 : |deriv F 1| ≤ δ * Kf 1 := by
    have := hFb 1 1 h1win
    simpa [iteratedDeriv_one] using this
  obtain ⟨hp_cd, hpd⟩ := deriv_phaseOfF hF
  set q : ℝ := 2 + deriv F 1 with hq
  have hq_lo : 3 / 2 ≤ q := by
    have := (abs_le.mp hF'1).1; rw [hq]; linarith only [this, hδK]
  have hq_hi : q ≤ 5 / 2 := by
    have := (abs_le.mp hF'1).2; rw [hq]; linarith only [this, hδK]
  have hq0 : 0 < q := by linarith only [hq_lo]
  have hqi : q⁻¹ ≤ 2 / 3 := by
    rw [inv_le_comm₀ hq0 (by norm_num)]; linarith only [hq_lo]
  have hqi0 : 0 ≤ q⁻¹ := inv_nonneg.mpr hq0.le
  have hit := iteratedDeriv_phaseOfF hF
  have hp1 : phaseOfF F 1 = 0 := by simp [phaseOfF]
  have hdp1 : deriv (phaseOfF F) 1 = 0 := by
    rw [hpd]; simp [hF1]
  have hE : ∀ j : ℕ, iteratedDeriv (j + 1) (phaseOfF F) 1 = q⁻¹ *
      ((if j = 0 then (0 : ℝ) else if j = 1 then -2 else if j = 2 then -2 else 0) - iteratedDeriv j F 1) := by
    intro j
    rw [hit j 1, iteratedDeriv_one_sub_sq]
    split_ifs <;> (norm_num <;> left <;> exact hq.symm)
  have hd2 : iteratedDeriv 2 (phaseOfF F) 1 = -1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, hE 1, iteratedDeriv_one]
    simp only [one_ne_zero, if_false, if_true]
    have h2 : (-2 : ℝ) - deriv F 1 = -q := by rw [hq]; ring
    rw [h2, mul_neg, inv_mul_cancel₀ hq0.ne']
  -- the Taylor coefficients
  have hbF : ∀ j, |iteratedDeriv j F 1| ≤ δ * Kf j := fun j => hFb j 1 h1win
  have hδKj : ∀ j, 1 ≤ j → j ≤ 5 → δ * Kf j ≤ δ * (Kf 1 + Kf 2 + Kf 3 + Kf 4 + Kf 5) := by
    intro j h1 h5
    refine mul_le_mul_of_nonneg_left ?_ hδ0
    have := hKf 1; have := hKf 2; have := hKf 3; have := hKf 4; have := hKf 5
    interval_cases j <;> linarith
  have hk4 : ∀ j : ℕ, 3 ≤ j → j ≤ 5 →
      |tc (phaseOfF F) (j + 1) - Pm (j + 1)| ≤ δ * (Kf 1 + Kf 2 + Kf 3 + Kf 4 + Kf 5) := by
    intro j hj3 hj5
    have hPm : Pm (j + 1) = 0 := by
      simp [Pm, show j + 1 ≠ 2 by omega, show j + 1 ≠ 3 by omega]
    rw [hPm, sub_zero]
    unfold tc
    rw [hE j, if_neg (by omega : j ≠ 0), if_neg (by omega : j ≠ 1), if_neg (by omega : j ≠ 2)]
    have hfac : (1 : ℝ) ≤ ((j + 1)! : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    rw [abs_div, abs_mul, abs_of_nonneg hqi0, abs_of_pos (lt_of_lt_of_le one_pos hfac), zero_sub, abs_neg]
    have h1 : q⁻¹ * |iteratedDeriv j F 1| ≤ 2 / 3 * (δ * Kf j) := mul_le_mul hqi (hbF j) (abs_nonneg _) (by norm_num)
    have h2 : 0 ≤ q⁻¹ * |iteratedDeriv j F 1| := mul_nonneg hqi0 (abs_nonneg _)
    have h3 : δ * Kf j ≤ δ * (Kf 1 + Kf 2 + Kf 3 + Kf 4 + Kf 5) := hδKj j (by omega) hj5
    have h4 : 0 ≤ δ * Kf j := mul_nonneg hδ0 (hKf j)
    calc q⁻¹ * |iteratedDeriv j F 1| / ((j + 1)! : ℝ) ≤ q⁻¹ * |iteratedDeriv j F 1| :=
          div_le_self h2 hfac
      _ ≤ _ := by linarith only [h1, h3, h4]
  have htc : ∀ k ≤ 6, |tc (phaseOfF F) k - Pm k| ≤ δ * (Kf 1 + Kf 2 + Kf 3 + Kf 4 + Kf 5) := by
    have hnn : 0 ≤ δ * (Kf 1 + Kf 2 + Kf 3 + Kf 4 + Kf 5) := mul_nonneg hδ0 hKc
    intro k hk
    interval_cases k
    · simp only [tc, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero, hp1, Pm]
      simpa using hnn
    · simp only [tc, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one, hdp1, Pm]
      simpa using hnn
    · simp only [tc, hd2, Pm]
      norm_num
      exact hnn
    · -- `k = 3`
      have e3 : iteratedDeriv 3 (phaseOfF F) 1 = q⁻¹ * (-2 - iteratedDeriv 2 F 1) := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, hE 2]
        simp
      have hrel : q⁻¹ * (-2 - iteratedDeriv 2 F 1) + 1 = q⁻¹ * (deriv F 1 - iteratedDeriv 2 F 1) := by
        have h1 : deriv F 1 - iteratedDeriv 2 F 1 = (-2 - iteratedDeriv 2 F 1) + q := by rw [hq]; ring
        rw [h1, mul_add, inv_mul_cancel₀ hq0.ne']
      have key : tc (phaseOfF F) 3 - Pm 3 = (q⁻¹ * (deriv F 1 - iteratedDeriv 2 F 1)) / 6 := by
        simp only [tc, e3, Pm]
        norm_num [Nat.factorial]
        linarith only [hrel]
      rw [key, abs_div, abs_mul, abs_of_nonneg hqi0, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have hF' : |deriv F 1| ≤ δ * Kf 1 := hF'1
      have hs : |deriv F 1 - iteratedDeriv 2 F 1| ≤ δ * Kf 1 + δ * Kf 2 :=
        (abs_sub _ _).trans (add_le_add hF' (hbF 2))
      have h1 : q⁻¹ * |deriv F 1 - iteratedDeriv 2 F 1| ≤ 2 / 3 * (δ * Kf 1 + δ * Kf 2) :=
        mul_le_mul hqi hs (abs_nonneg _) (by norm_num)
      have h3 : 0 ≤ δ * Kf 3 + δ * Kf 4 + δ * Kf 5 := by
        have := hKf 3; have := hKf 4; have := hKf 5; positivity
      have hexp : δ * (Kf 1 + Kf 2 + Kf 3 + Kf 4 + Kf 5) =
          (δ * Kf 1 + δ * Kf 2) + (δ * Kf 3 + δ * Kf 4 + δ * Kf 5) := by ring
      have h0 : 0 ≤ δ * Kf 1 + δ * Kf 2 := by have := hKf 1; have := hKf 2; positivity
      rw [hexp]
      linarith only [h1, h3, h0]
    · exact hk4 3 le_rfl (by norm_num)
    · exact hk4 4 (by norm_num) (by norm_num)
    · exact hk4 5 (by norm_num) le_rfl
  have hPm1 : ∀ k, |Pm k| ≤ 1 := fun k => by unfold Pm; split_ifs <;> norm_num
  have hKc' : δ * (Kf 1 + Kf 2 + Kf 3 + Kf 4 + Kf 5) ≤ Kf 1 + Kf 2 + Kf 3 + Kf 4 + Kf 5 := by
    nlinarith only [hKc, hδ0, hδ1]
  refine ⟨hp_cd, ?_, ?_, hp1, hdp1, hd2, fun k hk => ⟨?_, htc k hk⟩⟩
  · -- `SymW`
    have hg_bd : ∀ x ∈ win0, ∀ t ∈ uIcc (1 : ℝ) x, |1 - t ^ 2 - F t| ≤ 1 + Kf 0 := by
      intro x hx t ht
      have htw : t ∈ win0 := by
        rcases mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h1 : |1 - t ^ 2| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [htw.1, htw.2]
      have h2 : |F t| ≤ Kf 0 := by
        have := hFb 0 t htw
        simp only [iteratedDeriv_zero] at this
        exact this.trans (by nlinarith [hKf 0])
      calc |1 - t ^ 2 - F t| ≤ |1 - t ^ 2| + |F t| := abs_sub _ _
        _ ≤ 1 + Kf 0 := by linarith only [h1, h2]
    refine ⟨fun x hx => by linarith [hx.1], ⟨univ, isOpen_univ, subset_univ _, hp_cd.contDiffOn⟩,
      fun r => by have := hKf 0; have := hKf (r - 1); positivity, fun x _ => zero_le_one, ?_⟩
    intro r x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hxr : ((5 / 4 : ℝ) ^ r)⁻¹ ≤ (x ^ r)⁻¹ := by
      refine inv_anti₀ (pow_pos hx0 _) (pow_le_pow_left₀ hx0.le hx.2 r)
    have hB : |iteratedDeriv r (phaseOfF F) x| ≤ 4 + Kf 0 + Kf (r - 1) := by
      have hK0 := hKf 0
      rcases r with _ | j
      · simp only [iteratedDeriv_zero]
        unfold phaseOfF
        rw [abs_div, abs_of_pos hq0]
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := x)
          (f := fun t => 1 - t ^ 2 - F t) (C := 1 + Kf 0) (fun t ht => by
            rw [Real.norm_eq_abs]; exact hg_bd x hx t (uIoc_subset_uIcc ht))
        rw [Real.norm_eq_abs] at hint
        have hx1 : |x - 1| ≤ 1 / 4 := by
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
        have h2 : |∫ t in (1 : ℝ)..x, (1 - t ^ 2 - F t)| ≤ (1 + Kf 0) * (1 / 4) :=
          hint.trans (mul_le_mul_of_nonneg_left hx1 (by linarith))
        rw [div_le_iff₀ hq0]
        nlinarith only [h2, hq_lo, hK0, hKf (0 - 1)]
      · rw [hit j x, Nat.add_sub_cancel, abs_mul, abs_of_nonneg hqi0]
        have hqd : |iteratedDeriv j (fun t : ℝ => 1 - t ^ 2) x| ≤ 3 := by
          rw [iteratedDeriv_one_sub_sq]
          have h1 : |1 - x ^ 2| ≤ 1 := by
            rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
          have h2 : |-2 * x| ≤ 3 := by
            rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
          have h1' : |1 - x ^ 2| ≤ 3 := h1.trans (by norm_num)
          split_ifs <;> first | exact h1' | exact h2 | norm_num
        have hFj := hFb j x hx
        have h3 : |iteratedDeriv j (fun t : ℝ => 1 - t ^ 2) x - iteratedDeriv j F x| ≤ 3 + Kf j :=
          (abs_sub _ _).trans (add_le_add hqd (hFj.trans (by nlinarith [hKf j])))
        have h4 := mul_le_mul hqi h3 (abs_nonneg _) (by norm_num)
        have h5 := hKf j
        nlinarith only [h4, h5, hK0]
    have hBnn : 0 ≤ 4 + Kf 0 + Kf (r - 1) := by have := hKf 0; have := hKf (r - 1); positivity
    calc |iteratedDeriv r (phaseOfF F) x| ≤ 4 + Kf 0 + Kf (r - 1) := hB
      _ = (5 / 4) ^ r * (4 + Kf 0 + Kf (r - 1)) * ((5 / 4 : ℝ) ^ r)⁻¹ := by
          field_simp
      _ ≤ (5 / 4) ^ r * (4 + Kf 0 + Kf (r - 1)) * (x ^ r)⁻¹ :=
          mul_le_mul_of_nonneg_left hxr (by positivity)
      _ = _ := by ring
  · intro z hz
    rw [show (2 : ℕ) = 1 + 1 by rfl, hit 1 z, iteratedDeriv_one_sub_sq, iteratedDeriv_one]
    simp only [one_ne_zero, if_false, if_true]
    have hF'z : |deriv F z| ≤ δ * Kf 1 := by
      have := hFb 1 z hz
      simpa [iteratedDeriv_one] using this
    have hnum : -2 * z - deriv F z ≤ -1 := by
      have := (abs_le.mp hF'z).1
      linarith only [hz.1, this, hδK]
    have hqi2 : 2 / 5 ≤ q⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hq0]; norm_num; exact hq_hi
    calc q⁻¹ * (-2 * z - deriv F z) ≤ q⁻¹ * (-1) := mul_le_mul_of_nonneg_left hnum hqi0
      _ ≤ -(2 / 5) := by linarith only [hqi2]
  · have h1 := htc k hk
    have h2 := hPm1 k
    have h3 : |tc (phaseOfF F) k| ≤ |tc (phaseOfF F) k - Pm k| + |Pm k| := by
      have := abs_add_le (tc (phaseOfF F) k - Pm k) (Pm k)
      rwa [sub_add_cancel] at this
    linarith only [h1, h2, h3, hKc']

/-- info: 'FormalResearch.SignUncertainty.FctSym.phaseOfF_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phaseOfF_props

end FormalResearch.SignUncertainty.FctSym
