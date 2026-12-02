module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # A5 defect, `Q` structure, pointwise algebra

The smooth function `Q = g ((w + z)(U e^X - 1) - w X)` of the defect `a w^{-5/2} Q` (`UpperA5FPMacro.defect_algebra`), with scale
hypotheses `g, X, U` of orders `1, s, 1` resp. `X ~ s`, `U - 1 ~ δ s w` and `s w ≤ 1`, `δ ≤ s`.  At a point, the first and second
derivative values `Q1, Q2` (given by the product and chain rule) satisfy `|Q1| ≤ C(s² + δ s w)`, `|Q2| ≤ C s²`.
Class: proved (pure real algebra). -/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQPoint

/-- The point data of `Q`: value-level quantities and the derivative formulas. -/
noncomputable def Vv (U0 X0 : ℝ) : ℝ := U0 * Real.exp X0 - 1
noncomputable def V1 (U0 U1 X0 X1 : ℝ) : ℝ := (U1 + U0 * X1) * Real.exp X0
noncomputable def V2 (U0 U1 U2 X0 X1 X2 : ℝ) : ℝ := (U2 + 2 * U1 * X1 + U0 * X2 + U0 * X1 ^ 2) * Real.exp X0
noncomputable def Bv (w z U0 X0 : ℝ) : ℝ := (w + z) * Vv U0 X0 - w * X0
noncomputable def B1 (w z U0 U1 X0 X1 : ℝ) : ℝ :=
  Vv U0 X0 + (w + z) * V1 U0 U1 X0 X1 - X0 - w * X1
noncomputable def B2 (w z U0 U1 U2 X0 X1 X2 : ℝ) : ℝ :=
  2 * V1 U0 U1 X0 X1 + (w + z) * V2 U0 U1 U2 X0 X1 X2 - 2 * X1 - w * X2

section
variable {L s δ w z g0 g1 g2 X0 X1 X2 U0 U1 U2 : ℝ}

private theorem abs_mul_le' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B :=
  (abs_mul a b).trans_le (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))

structure Hyps (L s δ w z g0 g1 g2 X0 X1 X2 U0 U1 U2 : ℝ) : Prop where
  hL : 1 ≤ L
  hs : 0 < s
  hδ0 : 0 ≤ δ
  hδs : δ ≤ s
  hw : 0 ≤ w
  hsw : s * w ≤ 1
  hLs : L * s ≤ 1 / 2
  hz0 : 0 ≤ z
  hzL : z ≤ L
  hg0 : |g0| ≤ L
  hg1 : |g1| ≤ L * s
  hg2 : |g2| ≤ L * s ^ 2
  hX0 : |X0| ≤ L * s
  hX1 : |X1| ≤ L * s ^ 2
  hX2 : |X2| ≤ L * s ^ 3
  hU0 : |U0 - 1| ≤ L * δ * s * w
  hU1 : |U1| ≤ L * δ * s
  hU2 : |U2| ≤ L * δ * s ^ 2

variable (H : Hyps L s δ w z g0 g1 g2 X0 X1 X2 U0 U1 U2)
include H

theorem pt_U0 : |U0| ≤ 3 / 2 ∧ |U0 - 1| ≤ 1 / 2 := by
  have h1 : L * δ * s * w ≤ L * s := by
    have : δ * (s * w) ≤ s * 1 := mul_le_mul H.hδs H.hsw (by nlinarith only [H.hs, H.hw]) H.hs.le
    nlinarith only [this, H.hL]
  have h2 : |U0 - 1| ≤ 1 / 2 := H.hU0.trans (h1.trans H.hLs)
  refine ⟨?_, h2⟩
  have := abs_le.mp h2
  rw [abs_le]; constructor <;> linarith only [this.1, this.2]


theorem pt_dsw : δ * s * w ≤ s := by
  have : δ * (s * w) ≤ s * 1 := mul_le_mul H.hδs H.hsw (by nlinarith only [H.hs, H.hw]) H.hs.le
  nlinarith only [this]

theorem pt_E : |Real.exp X0| ≤ 2 ∧ |Real.exp X0 - 1 - X0| ≤ (L * s) ^ 2 := by
  have hX : |X0| ≤ 1 / 2 := H.hX0.trans H.hLs
  have h1 : |Real.exp X0 - 1| ≤ 2 * |X0| := Real.abs_exp_sub_one_le (by linarith only [hX])
  have h2 : |Real.exp X0 - 1 - X0| ≤ X0 ^ 2 := Real.abs_exp_sub_one_sub_id_le (by linarith only [hX])
  refine ⟨?_, ?_⟩
  · have := abs_le.mp h1
    rw [abs_of_pos (Real.exp_pos _)]
    nlinarith only [this.2, hX, abs_nonneg X0]
  · refine h2.trans ?_
    have : X0 ^ 2 = |X0| ^ 2 := (sq_abs X0).symm
    rw [this]
    exact pow_le_pow_left₀ (abs_nonneg _) H.hX0 2

theorem pt_VX : |Vv U0 X0 - X0| ≤ 2 * L * δ * s * w + L ^ 2 * s ^ 2 := by
  obtain ⟨hE, hEX⟩ := pt_E H
  have e : Vv U0 X0 - X0 = (U0 - 1) * Real.exp X0 + (Real.exp X0 - 1 - X0) := by unfold Vv; ring
  rw [e]
  have h1 : |(U0 - 1) * Real.exp X0| ≤ (L * δ * s * w) * 2 := abs_mul_le' H.hU0 hE
  calc _ ≤ |(U0 - 1) * Real.exp X0| + |Real.exp X0 - 1 - X0| := abs_add_le _ _
    _ ≤ (L * δ * s * w) * 2 + (L * s) ^ 2 := add_le_add h1 hEX
    _ = _ := by ring

theorem pt_V : |Vv U0 X0| ≤ 4 * L * s := by
  have h1 := pt_VX H
  have h2 := pt_dsw H
  have e : Vv U0 X0 = (Vv U0 X0 - X0) + X0 := by ring
  rw [e]
  have h3 : L * δ * s * w ≤ L * s := by nlinarith only [h2, H.hL]
  have h4 : L ^ 2 * s ^ 2 ≤ L * s * (1 / 2) := by
    have := mul_le_mul_of_nonneg_right H.hLs (by nlinarith only [H.hL, H.hs] : (0:ℝ) ≤ L * s)
    nlinarith only [this]
  calc _ ≤ |Vv U0 X0 - X0| + |X0| := abs_add_le _ _
    _ ≤ (2 * L * δ * s * w + L ^ 2 * s ^ 2) + L * s := add_le_add h1 H.hX0
    _ ≤ _ := by nlinarith only [h3, h4]

theorem pt_V1 : |V1 U0 U1 X0 X1| ≤ 2 * L * δ * s + 3 * L * s ^ 2 := by
  obtain ⟨hE, -⟩ := pt_E H
  obtain ⟨hU, -⟩ := pt_U0 H
  unfold V1
  have h1 : |U1 + U0 * X1| ≤ L * δ * s + (3 / 2) * (L * s ^ 2) :=
    (abs_add_le _ _).trans (add_le_add H.hU1 (abs_mul_le' hU H.hX1))
  have h2 : |(U1 + U0 * X1) * Real.exp X0| ≤ (L * δ * s + (3 / 2) * (L * s ^ 2)) * 2 := abs_mul_le' h1 hE
  nlinarith only [h2]

theorem pt_V1X : |V1 U0 U1 X0 X1 - X1| ≤ 2 * L * δ * s + 4 * L ^ 2 * s ^ 3 := by
  obtain ⟨hE, -⟩ := pt_E H
  have e : V1 U0 U1 X0 X1 - X1 = U1 * Real.exp X0 + X1 * Vv U0 X0 := by unfold V1 Vv; ring
  rw [e]
  have h1 : |U1 * Real.exp X0| ≤ (L * δ * s) * 2 := abs_mul_le' H.hU1 hE
  have h2 : |X1 * Vv U0 X0| ≤ (L * s ^ 2) * (4 * L * s) := abs_mul_le' H.hX1 (pt_V H)
  calc _ ≤ |U1 * Real.exp X0| + |X1 * Vv U0 X0| := abs_add_le _ _
    _ ≤ (L * δ * s) * 2 + (L * s ^ 2) * (4 * L * s) := add_le_add h1 h2
    _ = _ := by ring

theorem pt_V2 : |V2 U0 U1 U2 X0 X1 X2| ≤ 12 * L * s ^ 3 := by
  obtain ⟨hE, -⟩ := pt_E H
  obtain ⟨hU, -⟩ := pt_U0 H
  unfold V2
  have hs := H.hs
  have hLs := H.hLs
  have hL := H.hL
  have hδs := H.hδs
  have hδ0 := H.hδ0
  have a1 : |U2| ≤ L * s ^ 3 := H.hU2.trans (by nlinarith only [hδs, hL, hs, mul_nonneg (by linarith only [hL] : (0:ℝ) ≤ L) (sq_nonneg s)])
  have a2 : |2 * U1 * X1| ≤ 2 * (L * s ^ 3) := by
    have : |U1 * X1| ≤ (L * δ * s) * (L * s ^ 2) := abs_mul_le' H.hU1 H.hX1
    have e : 2 * U1 * X1 = 2 * (U1 * X1) := by ring
    rw [e, abs_mul, abs_two]
    have h3 : (L * δ * s) * (L * s ^ 2) ≤ L * s ^ 3 := by
      have : L * s ≤ 1 / 2 := hLs
      nlinarith only [mul_nonneg (mul_nonneg (by linarith only [hL] : (0:ℝ) ≤ L) hδ0) (sq_nonneg s), hδs, hLs, hs, hL,
        mul_nonneg (by linarith only [hL] : (0:ℝ) ≤ L) (pow_nonneg hs.le 3), mul_nonneg (by linarith only [hL] : (0:ℝ) ≤ L) (sq_nonneg s)]
    nlinarith only [this, h3]
  have a3 : |U0 * X2| ≤ (3 / 2) * (L * s ^ 3) := abs_mul_le' hU H.hX2
  have a4 : |U0 * X1 ^ 2| ≤ (3 / 2) * (L ^ 2 * s ^ 4) := by
    have : |X1 ^ 2| ≤ (L * s ^ 2) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) H.hX1 2
    have := abs_mul_le' hU this
    nlinarith only [this]
  have a5 : L ^ 2 * s ^ 4 ≤ L * s ^ 3 / 2 := by
    have := mul_le_mul_of_nonneg_right hLs (by positivity : (0:ℝ) ≤ L * s ^ 3)
    nlinarith only [this]
  have hsum : |U2 + 2 * U1 * X1 + U0 * X2 + U0 * X1 ^ 2| ≤ 6 * (L * s ^ 3) := by
    calc _ ≤ |U2| + |2 * U1 * X1| + |U0 * X2| + |U0 * X1 ^ 2| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add_left ?_ _)) le_rfl)
          exact (abs_add_le _ _)
      _ ≤ _ := by linarith only [a1, a2, a3, a4, a5, (by positivity : (0:ℝ) ≤ L * s ^ 3), hL]
  have := abs_mul_le' hsum hE
  nlinarith only [this]

theorem pt_B : |Bv w z U0 X0| ≤ 2 * L * δ * s * w ^ 2 + 5 * L ^ 2 * s := by
  have hVX := pt_VX H
  have hV := pt_V H
  have hL0 : (0:ℝ) ≤ L := by linarith only [H.hL]
  have hs := H.hs
  have e : Bv w z U0 X0 = w * (Vv U0 X0 - X0) + z * Vv U0 X0 := by unfold Bv; ring
  rw [e]
  have h1 : |w * (Vv U0 X0 - X0)| ≤ w * (2 * L * δ * s * w + L ^ 2 * s ^ 2) := by
    rw [abs_mul, abs_of_nonneg H.hw]; exact mul_le_mul_of_nonneg_left hVX H.hw
  have h2 : |z * Vv U0 X0| ≤ L * (4 * L * s) := by
    rw [abs_mul, abs_of_nonneg H.hz0]; exact mul_le_mul H.hzL hV (abs_nonneg _) hL0
  have h3 : w * (L ^ 2 * s ^ 2) ≤ L ^ 2 * s := by
    have : L ^ 2 * s * (s * w) ≤ L ^ 2 * s * 1 := mul_le_mul_of_nonneg_left H.hsw (by positivity)
    nlinarith only [this]
  calc _ ≤ |w * (Vv U0 X0 - X0)| + |z * Vv U0 X0| := abs_add_le _ _
    _ ≤ w * (2 * L * δ * s * w + L ^ 2 * s ^ 2) + L * (4 * L * s) := add_le_add h1 h2
    _ ≤ _ := by nlinarith only [h3]

theorem pt_B1 : |B1 w z U0 U1 X0 X1| ≤ 4 * L * δ * s * w + 10 * L ^ 2 * s ^ 2 := by
  have hVX := pt_VX H
  have hV1 := pt_V1 H
  have hV1X := pt_V1X H
  have hL0 : (0:ℝ) ≤ L := by linarith only [H.hL]
  have hs := H.hs
  have e : B1 w z U0 U1 X0 X1 =
      (Vv U0 X0 - X0) + w * (V1 U0 U1 X0 X1 - X1) + z * V1 U0 U1 X0 X1 := by unfold B1; ring
  rw [e]
  have h2 : |w * (V1 U0 U1 X0 X1 - X1)| ≤ w * (2 * L * δ * s + 4 * L ^ 2 * s ^ 3) := by
    rw [abs_mul, abs_of_nonneg H.hw]; exact mul_le_mul_of_nonneg_left hV1X H.hw
  have h3 : |z * V1 U0 U1 X0 X1| ≤ L * (2 * L * δ * s + 3 * L * s ^ 2) := by
    rw [abs_mul, abs_of_nonneg H.hz0]; exact mul_le_mul H.hzL hV1 (abs_nonneg _) hL0
  have h4 : w * (4 * L ^ 2 * s ^ 3) ≤ 4 * L ^ 2 * s ^ 2 := by
    have : 4 * L ^ 2 * s ^ 2 * (s * w) ≤ 4 * L ^ 2 * s ^ 2 * 1 := mul_le_mul_of_nonneg_left H.hsw (by positivity)
    nlinarith only [this]
  have h5 : L * (2 * L * δ * s) ≤ L * (2 * L * s ^ 2) := by
    have : δ * s ≤ s * s := mul_le_mul_of_nonneg_right H.hδs hs.le
    exact mul_le_mul_of_nonneg_left (by nlinarith only [this, hL0]) hL0
  calc _ ≤ |Vv U0 X0 - X0| + |w * (V1 U0 U1 X0 X1 - X1)| + |z * V1 U0 U1 X0 X1| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (2 * L * δ * s * w + L ^ 2 * s ^ 2) + w * (2 * L * δ * s + 4 * L ^ 2 * s ^ 3) +
          L * (2 * L * δ * s + 3 * L * s ^ 2) := add_le_add (add_le_add hVX h2) h3
    _ ≤ _ := by nlinarith only [h4, h5]

theorem pt_B2 : |B2 w z U0 U1 U2 X0 X1 X2| ≤ 30 * L * s ^ 2 := by
  have hV1X := pt_V1X H
  have hV2 := pt_V2 H
  have hL0 : (0:ℝ) ≤ L := by linarith only [H.hL]
  have hs := H.hs
  have e : B2 w z U0 U1 U2 X0 X1 X2 = 2 * (V1 U0 U1 X0 X1 - X1) +
      w * (V2 U0 U1 U2 X0 X1 X2 - X2) + z * V2 U0 U1 U2 X0 X1 X2 := by unfold B2; ring
  rw [e]
  have h1 : |2 * (V1 U0 U1 X0 X1 - X1)| ≤ 2 * (2 * L * δ * s + 4 * L ^ 2 * s ^ 3) := by
    rw [abs_mul, abs_two]; linarith only [hV1X]
  have h2 : |w * (V2 U0 U1 U2 X0 X1 X2 - X2)| ≤ w * (12 * L * s ^ 3 + L * s ^ 3) := by
    rw [abs_mul, abs_of_nonneg H.hw]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hV2 H.hX2)) H.hw
  have h3 : |z * V2 U0 U1 U2 X0 X1 X2| ≤ L * (12 * L * s ^ 3) := by
    rw [abs_mul, abs_of_nonneg H.hz0]; exact mul_le_mul H.hzL hV2 (abs_nonneg _) hL0
  have h4 : w * (13 * L * s ^ 3) ≤ 13 * L * s ^ 2 := by
    have : 13 * L * s ^ 2 * (s * w) ≤ 13 * L * s ^ 2 * 1 := mul_le_mul_of_nonneg_left H.hsw (by positivity)
    nlinarith only [this]
  have h5 : L * s ^ 2 * (L * s) ≤ L * s ^ 2 * (1 / 2) := mul_le_mul_of_nonneg_left H.hLs (by positivity)
  have h6 : L * (2 * L * δ * s) ≤ L * (2 * L * s ^ 2) := by
    have : δ * s ≤ s * s := mul_le_mul_of_nonneg_right H.hδs hs.le
    exact mul_le_mul_of_nonneg_left (by nlinarith only [this, hL0]) hL0
  have h7 : 2 * L * δ * s ≤ 2 * L * s ^ 2 := by
    have : δ * s ≤ s * s := mul_le_mul_of_nonneg_right H.hδs hs.le
    nlinarith only [this, hL0]
  calc _ ≤ |2 * (V1 U0 U1 X0 X1 - X1)| + |w * (V2 U0 U1 U2 X0 X1 X2 - X2)| + |z * V2 U0 U1 U2 X0 X1 X2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 2 * (2 * L * δ * s + 4 * L ^ 2 * s ^ 3) + w * (12 * L * s ^ 3 + L * s ^ 3) + L * (12 * L * s ^ 3) :=
        add_le_add (add_le_add h1 h2) h3
    _ ≤ _ := by nlinarith only [h4, h5, h7, hL0]

/-- First derivative value of `Q = g B`. -/
theorem pt_Q1 : |g1 * Bv w z U0 X0 + g0 * B1 w z U0 U1 X0 X1| ≤ 15 * L ^ 3 * (s ^ 2 + δ * s * w) := by
  have hB := pt_B H
  have hB1 := pt_B1 H
  have hL := H.hL
  have hL0 : (0:ℝ) ≤ L := by linarith only [hL]
  have hs := H.hs
  have hδ0 := H.hδ0
  have hw := H.hw
  have h1 : |g1 * Bv w z U0 X0| ≤ (L * s) * (2 * L * δ * s * w ^ 2 + 5 * L ^ 2 * s) := abs_mul_le' H.hg1 hB
  have h2 : |g0 * B1 w z U0 U1 X0 X1| ≤ L * (4 * L * δ * s * w + 10 * L ^ 2 * s ^ 2) := abs_mul_le' H.hg0 hB1
  have h3 : δ * s * w * (s * w) ≤ δ * s * w * 1 :=
    mul_le_mul_of_nonneg_left H.hsw (by positivity)
  have h4 : 0 ≤ L ^ 2 * (δ * s * w) := by positivity
  have h5 : L ^ 2 * (δ * s * w) ≤ L ^ 3 * (δ * s * w) := by
    have : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL, sq_nonneg L]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h6 : 0 ≤ L ^ 3 * s ^ 2 := by positivity
  calc _ ≤ |g1 * Bv w z U0 X0| + |g0 * B1 w z U0 U1 X0 X1| := abs_add_le _ _
    _ ≤ (L * s) * (2 * L * δ * s * w ^ 2 + 5 * L ^ 2 * s) + L * (4 * L * δ * s * w + 10 * L ^ 2 * s ^ 2) :=
        add_le_add h1 h2
    _ ≤ _ := by nlinarith only [h3, h4, h5, h6, mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2 * L ^ 2)]

/-- Second derivative value of `Q = g B`. -/
theorem pt_Q2 : |g2 * Bv w z U0 X0 + 2 * g1 * B1 w z U0 U1 X0 X1 + g0 * B2 w z U0 U1 U2 X0 X1 X2| ≤
    55 * L ^ 2 * s ^ 2 := by
  have hB := pt_B H
  have hB1 := pt_B1 H
  have hB2 := pt_B2 H
  have hL := H.hL
  have hL0 : (0:ℝ) ≤ L := by linarith only [hL]
  have hs := H.hs
  have hδ0 := H.hδ0
  have hw := H.hw
  have hLs := H.hLs
  have hsw := H.hsw
  have hδs := H.hδs
  have h1 : |g2 * Bv w z U0 X0| ≤ (L * s ^ 2) * (2 * L * δ * s * w ^ 2 + 5 * L ^ 2 * s) := abs_mul_le' H.hg2 hB
  have h2 : |2 * g1 * B1 w z U0 U1 X0 X1| ≤ 2 * ((L * s) * (4 * L * δ * s * w + 10 * L ^ 2 * s ^ 2)) := by
    have := abs_mul_le' H.hg1 hB1
    have e : 2 * g1 * B1 w z U0 U1 X0 X1 = 2 * (g1 * B1 w z U0 U1 X0 X1) := by ring
    rw [e, abs_mul, abs_two]; linarith only [this]
  have h3 : |g0 * B2 w z U0 U1 U2 X0 X1 X2| ≤ L * (30 * L * s ^ 2) := abs_mul_le' H.hg0 hB2
  -- helpers: δ s² w ≤ s², δ s³ w² ≤ s²
  have k1 : δ * s * w ≤ s := by
    have : δ * (s * w) ≤ s * 1 := mul_le_mul hδs hsw (by positivity) hs.le
    nlinarith only [this]
  have k2 : δ * s * w ^ 2 * s ^ 2 ≤ s ^ 2 := by
    have a : δ * s * w * (s * w) ≤ s * 1 := mul_le_mul k1 hsw (by positivity) hs.le
    nlinarith only [mul_le_mul_of_nonneg_right a hs.le]
  have k3 : L ^ 3 * s ^ 3 ≤ L ^ 2 * s ^ 2 * (1 / 2) := by
    have := mul_le_mul_of_nonneg_left hLs (by positivity : (0:ℝ) ≤ L ^ 2 * s ^ 2)
    nlinarith only [this]
  have k4 : L ^ 2 * (δ * s * w * s) ≤ L ^ 2 * s ^ 2 := by
    have := mul_le_mul_of_nonneg_right k1 hs.le
    exact mul_le_mul_of_nonneg_left (by nlinarith only [this]) (by positivity)
  have k5 : L ^ 2 * (δ * s * w ^ 2 * s ^ 2) ≤ L ^ 2 * s ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left k2 (by positivity : (0:ℝ) ≤ L ^ 2), sq_nonneg L, sq_nonneg s]
  calc _ ≤ |g2 * Bv w z U0 X0| + |2 * g1 * B1 w z U0 U1 X0 X1| + |g0 * B2 w z U0 U1 U2 X0 X1 X2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (L * s ^ 2) * (2 * L * δ * s * w ^ 2 + 5 * L ^ 2 * s) +
          2 * ((L * s) * (4 * L * δ * s * w + 10 * L ^ 2 * s ^ 2)) + L * (30 * L * s ^ 2) :=
        add_le_add (add_le_add h1 h2) h3
    _ ≤ _ := by nlinarith only [k3, k4, k5, hL0, mul_nonneg (sq_nonneg L) (sq_nonneg s)]

end

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQPoint.pt_Q1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pt_Q1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQPoint.pt_Q2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pt_Q2

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQPoint
