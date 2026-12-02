module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQPoint
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A5 defect, `Q` structure: calculus layer

For `C²` functions `g, X, U` with the scale bounds of `UpperA5FPQPoint.Hyps` on `[0, W]` (`s W ≤ 1`, `δ ≤ s`), the function
`Q w = g w · ((w + z)(U w e^{X w} - 1) - w X w)` is `C²` and
* `|Q''| ≤ 55 L² s²`,  `|Q'| ≤ 15 L³ (s² + δ s w)` on `[0, W]`,
* `|Q w - Q 0 - Q'(0) w| ≤ 30 L³ s² w + 15 L³ δ s w²` on `[0, W]`.
These are exactly the inputs `hM`, `hR` of `UpperA5FPDefect.defect_pointwise` (`M = 55 L² s²`, `K = 30 L³ s²`, `K' = 15 L³ δ s`).
Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQAbs

open UpperA5FPQPoint

/-- The defect profile `Q = g ((w + z)(U e^X - 1) - w X)`. -/
noncomputable def Qf (g X U : ℝ → ℝ) (z w : ℝ) : ℝ :=
  g w * Bv w z (U w) (X w)

theorem contDiff_Qf {g X U : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hX : ContDiff ℝ 2 X) (hU : ContDiff ℝ 2 U) (z : ℝ) :
    ContDiff ℝ 2 (Qf g X U z) := by
  unfold Qf Bv Vv
  exact hg.mul (((contDiff_id.add contDiff_const).mul ((hU.mul (Real.contDiff_exp.comp hX)).sub contDiff_const)).sub
    (contDiff_id.mul hX))

private theorem hasDeriv_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (w : ℝ) :
    HasDerivAt f (deriv f w) w ∧ HasDerivAt (deriv f) (deriv (deriv f) w) w := by
  have hf2 : ContDiff ℝ (1 + 1) f := by norm_num; exact hf
  have hd : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf2).2.2
  exact ⟨(hf.differentiable (by norm_num) w).hasDerivAt, (hd.differentiable (by norm_num) w).hasDerivAt⟩

variable {g X U : ℝ → ℝ} {z : ℝ}

/-- Derivative formulas for `Q` and `B`. -/
theorem hasDeriv_B (hX : ContDiff ℝ 2 X) (hU : ContDiff ℝ 2 U) (w : ℝ) :
    HasDerivAt (fun w => Bv w z (U w) (X w)) (B1 w z (U w) (deriv U w) (X w) (deriv X w)) w ∧
    HasDerivAt (fun w => B1 w z (U w) (deriv U w) (X w) (deriv X w))
      (B2 w z (U w) (deriv U w) (deriv (deriv U) w) (X w) (deriv X w) (deriv (deriv X) w)) w := by
  obtain ⟨hX1, hX2⟩ := hasDeriv_two hX w
  obtain ⟨hU1, hU2⟩ := hasDeriv_two hU w
  have hE : HasDerivAt (fun w => Real.exp (X w)) (Real.exp (X w) * deriv X w) w := hX1.exp
  have hV : HasDerivAt (fun w => Vv (U w) (X w)) (V1 (U w) (deriv U w) (X w) (deriv X w)) w := by
    have := (hU1.mul hE).sub_const 1
    convert this using 1
    · funext w; simp [Vv]
    · simp only [V1]; ring
  have hV1 : HasDerivAt (fun w => V1 (U w) (deriv U w) (X w) (deriv X w))
      (V2 (U w) (deriv U w) (deriv (deriv U) w) (X w) (deriv X w) (deriv (deriv X) w)) w := by
    have := (hU2.add (hU1.mul hX2)).mul hE
    convert this using 1
    · funext w; simp [V1]
    · simp only [V2, Pi.add_apply, Pi.mul_apply]; ring
  have hw : HasDerivAt (fun w : ℝ => w) 1 w := hasDerivAt_id w
  have hwz : HasDerivAt (fun w : ℝ => w + z) 1 w := hw.add_const z
  have hB : HasDerivAt (fun w => Bv w z (U w) (X w)) (B1 w z (U w) (deriv U w) (X w) (deriv X w)) w := by
    have := (hwz.mul hV).sub (hw.mul hX1)
    convert this using 1
    · funext w; simp [Bv]
    · simp only [B1]; ring
  refine ⟨hB, ?_⟩
  have := ((hV.add (hwz.mul hV1)).sub hX1).sub (hw.mul hX2)
  convert this using 1
  · funext w; simp [B1]
  · simp only [B2]; ring

theorem deriv_Qf (hg : ContDiff ℝ 2 g) (hX : ContDiff ℝ 2 X) (hU : ContDiff ℝ 2 U) :
    deriv (Qf g X U z) = (fun w => deriv g w * Bv w z (U w) (X w) + g w * B1 w z (U w) (deriv U w) (X w) (deriv X w)) ∧
    ∀ w, deriv (deriv (Qf g X U z)) w =
      deriv (deriv g) w * Bv w z (U w) (X w) + 2 * deriv g w * B1 w z (U w) (deriv U w) (X w) (deriv X w) +
        g w * B2 w z (U w) (deriv U w) (deriv (deriv U) w) (X w) (deriv X w) (deriv (deriv X) w) := by
  have h1 : deriv (Qf g X U z) = fun w => deriv g w * Bv w z (U w) (X w) +
      g w * B1 w z (U w) (deriv U w) (X w) (deriv X w) := by
    funext w
    exact ((hasDeriv_two hg w).1.mul (hasDeriv_B hX hU w).1).deriv
  refine ⟨h1, fun w => ?_⟩
  rw [h1]
  obtain ⟨hg1, hg2⟩ := hasDeriv_two hg w
  obtain ⟨hB, hB1⟩ := hasDeriv_B (z := z) hX hU w
  have := (hg2.mul hB).add (hg1.mul hB1)
  have h2 : deriv (fun w => deriv g w * Bv w z (U w) (X w) + g w * B1 w z (U w) (deriv U w) (X w) (deriv X w)) w = _ :=
    this.deriv
  rw [h2]
  ring

/-- **`Q` structure.**  Scale hypotheses on `g, X, U` over `[0, W]` give the `hM`, `hR` inputs of `defect_pointwise`. -/
theorem Q_structure (hg : ContDiff ℝ 2 g) (hX : ContDiff ℝ 2 X) (hU : ContDiff ℝ 2 U)
    {L s δ W : ℝ} (hL : 1 ≤ L) (hs : 0 < s) (hδ0 : 0 ≤ δ) (hδs : δ ≤ s) (hsW : s * W ≤ 1)
    (hLs : L * s ≤ 1 / 2) (hz0 : 0 ≤ z) (hzL : z ≤ L) (hW : 0 ≤ W)
    (hg0 : ∀ w ∈ Icc (0 : ℝ) W, |g w| ≤ L)
    (hg1 : ∀ w ∈ Icc (0 : ℝ) W, |deriv g w| ≤ L * s)
    (hg2 : ∀ w ∈ Icc (0 : ℝ) W, |deriv (deriv g) w| ≤ L * s ^ 2)
    (hX0 : ∀ w ∈ Icc (0 : ℝ) W, |X w| ≤ L * s)
    (hX1 : ∀ w ∈ Icc (0 : ℝ) W, |deriv X w| ≤ L * s ^ 2)
    (hX2 : ∀ w ∈ Icc (0 : ℝ) W, |deriv (deriv X) w| ≤ L * s ^ 3)
    (hU0 : ∀ w ∈ Icc (0 : ℝ) W, |U w - 1| ≤ L * δ * s * w)
    (hU1 : ∀ w ∈ Icc (0 : ℝ) W, |deriv U w| ≤ L * δ * s)
    (hU2 : ∀ w ∈ Icc (0 : ℝ) W, |deriv (deriv U) w| ≤ L * δ * s ^ 2) :
    ContDiff ℝ 2 (Qf g X U z) ∧
    (∀ w ∈ Icc (0 : ℝ) W, |deriv (deriv (Qf g X U z)) w| ≤ 55 * L ^ 2 * s ^ 2) ∧
    (∀ w ∈ Icc (0 : ℝ) W, |deriv (Qf g X U z) w| ≤ 15 * L ^ 3 * (s ^ 2 + δ * s * w)) ∧
    (∀ w ∈ Icc (0 : ℝ) W,
      |Qf g X U z w - Qf g X U z 0 - deriv (Qf g X U z) 0 * w| ≤ 30 * L ^ 3 * s ^ 2 * w + 15 * L ^ 3 * δ * s * w ^ 2) ∧
    |Qf g X U z 0| ≤ 4 * L ^ 3 * s := by
  have hQ := contDiff_Qf hg hX hU z
  obtain ⟨hd1, hd2⟩ := deriv_Qf (z := z) hg hX hU
  have hH : ∀ w ∈ Icc (0 : ℝ) W, Hyps L s δ w z (g w) (deriv g w) (deriv (deriv g) w) (X w) (deriv X w)
      (deriv (deriv X) w) (U w) (deriv U w) (deriv (deriv U) w) := by
    intro w hw
    exact ⟨hL, hs, hδ0, hδs, hw.1, (mul_le_mul_of_nonneg_left hw.2 hs.le).trans hsW, hLs, hz0, hzL, hg0 w hw, hg1 w hw,
      hg2 w hw, hX0 w hw, hX1 w hw, hX2 w hw, hU0 w hw, hU1 w hw, hU2 w hw⟩
  have hQ1 : ∀ w ∈ Icc (0 : ℝ) W, |deriv (Qf g X U z) w| ≤ 15 * L ^ 3 * (s ^ 2 + δ * s * w) := by
    intro w hw
    rw [hd1]
    exact pt_Q1 (hH w hw)
  have hQ2 : ∀ w ∈ Icc (0 : ℝ) W, |deriv (deriv (Qf g X U z)) w| ≤ 55 * L ^ 2 * s ^ 2 := by
    intro w hw
    rw [hd2]
    exact pt_Q2 (hH w hw)
  have hdiff : Differentiable ℝ (Qf g X U z) := hQ.differentiable (by norm_num)
  have hL0 : (0 : ℝ) ≤ L := by linarith only [hL]
  refine ⟨hQ, hQ2, hQ1, ?_, ?_⟩
  · intro w hw
    have hb : ∀ t ∈ Icc (0 : ℝ) w, ‖deriv (Qf g X U z) t‖ ≤ 15 * L ^ 3 * (s ^ 2 + δ * s * w) := by
      intro t ht
      rw [Real.norm_eq_abs]
      refine (hQ1 t ⟨ht.1, ht.2.trans hw.2⟩).trans ?_
      have : δ * s * t ≤ δ * s * w := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hδ0 hs.le)
      have h15 : (0 : ℝ) ≤ 15 * L ^ 3 := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left this h15]
    have hm := (convex_Icc (0 : ℝ) w).norm_image_sub_le_of_norm_deriv_le (f := Qf g X U z)
      (fun y _ => hdiff y) hb (left_mem_Icc.mpr hw.1) (right_mem_Icc.mpr hw.1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hw.1] at hm
    have h0 : |deriv (Qf g X U z) 0| ≤ 15 * L ^ 3 * (s ^ 2 + δ * s * 0) := hQ1 0 ⟨le_rfl, hW⟩
    have hmul : |deriv (Qf g X U z) 0 * w| ≤ 15 * L ^ 3 * s ^ 2 * w := by
      rw [abs_mul, abs_of_nonneg hw.1]
      exact mul_le_mul_of_nonneg_right (by simpa using h0) hw.1
    have e : Qf g X U z w - Qf g X U z 0 - deriv (Qf g X U z) 0 * w =
        (Qf g X U z w - Qf g X U z 0) - deriv (Qf g X U z) 0 * w := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    nlinarith only [hm, hmul]
  · have h0 := hH 0 ⟨le_rfl, hW⟩
    have hV := pt_V h0
    have e : Qf g X U z 0 = g 0 * (z * Vv (U 0) (X 0)) := by unfold Qf Bv; ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg hz0]
    have h1 : z * |Vv (U 0) (X 0)| ≤ L * (4 * L * s) := mul_le_mul hzL hV (abs_nonneg _) hL0
    have h2 := mul_le_mul (hg0 0 ⟨le_rfl, hW⟩) h1 (by positivity) hL0
    nlinarith only [h2]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQAbs.Q_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Q_structure

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQAbs
