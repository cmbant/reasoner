module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift3

/-! # A5 step (4a-ii): the origin-shift comparison of two Airy finite parts

**`fp_shift`** (abstract real analysis).  Let `A, e` be `C^2`, `φ w = w + e w`, `V = W + e W`, `2 ≤ W`, `|A''| ≤ B` on `[-1, W+1]`,
`|e| ≤ e0 ≤ 1/4`, `|e'| ≤ δ1 ≤ 1/4`, `|e''| ≤ δ2` on `[0, W]`.  Then the Airy finite part (at the Taylor centre `0`) of `A` at the
hat endpoint `V` and the Airy finite part (at its own centre `w = 0`) of the pulled-back amplitude `A ∘ φ` at `W` differ by
`K (|A 0| e0 W^{-3/2} + (|A'(0)| + B)(e0 W^{-1/2} + δ1 W^{1/2} + δ2 W^{3/2}) + B (1 + e0 W^{1/2} + δ1 W^{3/2}))`,
with `K` an absolute constant (the Airy constants only).  With `B ~ λ²`, `|A'(0)| ~ λ`, `e0 ~ c^{-1/3}`, `δ1 ~ 1/c`, `δ2 ~ λ/c`, `W ~ c^{2/3}`
every term is `O(c^{-4/3})`.
Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift

open UpperA5WindowAiry UpperA5WindowFinitePart UpperA5FPRho UpperDesign FormalResearch.Special

section
variable {A e : ℝ → ℝ} {W B δ1 δ2 e0 : ℝ}

theorem explicit_part_unif : ∃ Kx : ℝ, 0 ≤ Kx ∧ ∀ {A e : ℝ → ℝ} {W B δ1 δ2 e0 : ℝ}, Hyp A e W B δ1 δ2 e0 →
    |windowAffinePrimitive (shiftF A e 0) (deriv (shiftF A e) 0) W -
        windowAffinePrimitive (A 0) (deriv A 0) (W + e W)| ≤
      Kx * (|A 0| * e0 * W ^ (-(3 / 2) : ℝ) +
        (|deriv A 0| + B) * (e0 * W ^ (-(1 / 2) : ℝ) + δ1 * W ^ (1 / 2 : ℝ)) + B * e0 * W ^ (1 / 2 : ℝ)) := by
  obtain ⟨Kd, hKd, hd⟩ := affinePrim_diff_le
  obtain ⟨Ks, hKs, hs⟩ := affinePrim_size
  refine ⟨3 * Kd + 2 * Ks * ((2 : ℝ) ^ (1 / 2 : ℝ)), by positivity, ?_⟩
  intro A e W B δ1 δ2 e0 H
  have hW := H.hW
  have hB := H.hB; have he0 := H.he0; have hδ1 := H.hδ1
  have hW0 : 0 < W := by linarith only [hW]
  obtain ⟨hWe, -, -⟩ := H.heb W ⟨hW0.le, le_rfl⟩
  obtain ⟨h0e, -, -⟩ := H.heb 0 ⟨le_rfl, hW0.le⟩
  have hVW : |W + e W - W| ≤ e0 := by rw [add_sub_cancel_left]; exact hWe
  have hVW' : |W + e W - W| ≤ 1 / 4 := hVW.trans H.he0'
  have hWa := abs_le.mp hWe
  have hc0 : (0 + e 0) ∈ Icc (-1 : ℝ) (W + 1) := by
    have := abs_le.mp h0e
    constructor <;> linarith only [this.1, this.2, H.he0', hW]
  obtain ⟨hA1, hA2⟩ := H.rem_bd hc0
  have hc0abs : |0 + e 0| ≤ e0 := by rw [zero_add]; exact h0e
  -- constants
  set Au0 := shiftF A e 0 with hAu0
  set Au1 := deriv (shiftF A e) 0 with hAu1
  have hAu0' : |Au0 - A 0| ≤ (|deriv A 0| + B) * e0 := by
    have : Au0 - A 0 = remA A (0 + e 0) + deriv A 0 * (0 + e 0) := by
      simp only [hAu0, shiftF, remA]; ring
    rw [this]
    have h1 : |remA A (0 + e 0)| ≤ B * e0 := by
      refine hA2.trans ?_
      have : (0 + e 0) ^ 2 ≤ e0 := by
        rw [← sq_abs]; nlinarith only [abs_nonneg (0 + e 0), hc0abs, H.he0']
      exact mul_le_mul_of_nonneg_left this hB
    calc _ ≤ |remA A (0 + e 0)| + |deriv A 0 * (0 + e 0)| := abs_add_le _ _
      _ ≤ B * e0 + |deriv A 0| * e0 := by
        rw [abs_mul]; exact add_le_add h1 (mul_le_mul_of_nonneg_left hc0abs (abs_nonneg _))
      _ = _ := by ring
  have hAc : |deriv A (0 + e 0)| ≤ |deriv A 0| + B := by
    calc |deriv A (0 + e 0)| = |(deriv A (0 + e 0) - deriv A 0) + deriv A 0| := by ring_nf
      _ ≤ |deriv A (0 + e 0) - deriv A 0| + |deriv A 0| := abs_add_le _ _
      _ ≤ B * e0 + |deriv A 0| := by
        have := mul_le_mul_of_nonneg_left hc0abs hB
        linarith only [hA1, this]
      _ ≤ |deriv A 0| + B := by nlinarith only [hB, H.he0']
  have hd0 : |deriv e 0| ≤ δ1 := (H.heb 0 ⟨le_rfl, hW0.le⟩).2.1
  have hAu1def : Au1 = deriv A (0 + e 0) * (1 + deriv e 0) := H.deriv_shiftF 0
  have hAu1' : |Au1| ≤ 2 * (|deriv A 0| + B) := by
    rw [hAu1def, abs_mul]
    have h1 : |1 + deriv e 0| ≤ 5 / 4 := by
      have := abs_le.mp hd0
      rw [abs_le]; constructor <;> linarith only [this.1, this.2, H.hδ1']
    nlinarith only [mul_le_mul hAc h1 (abs_nonneg _) (add_nonneg (abs_nonneg _) hB), abs_nonneg (deriv A 0), hB,
      abs_nonneg (1 + deriv e 0)]
  have hAu1'' : |Au1 - deriv A 0| ≤ B * e0 + (|deriv A 0| + B) * δ1 := by
    have : Au1 - deriv A 0 = (deriv A (0 + e 0) - deriv A 0) + deriv A (0 + e 0) * deriv e 0 := by
      rw [hAu1def]; ring
    rw [this]
    calc _ ≤ |deriv A (0 + e 0) - deriv A 0| + |deriv A (0 + e 0) * deriv e 0| := abs_add_le _ _
      _ ≤ B * e0 + (|deriv A 0| + B) * δ1 := by
        rw [abs_mul]
        exact add_le_add (hA1.trans (mul_le_mul_of_nonneg_left hc0abs hB))
          (mul_le_mul hAc hd0 (abs_nonneg _) (add_nonneg (abs_nonneg _) hB))
  have hAu0b : |Au0| ≤ |A 0| + (|deriv A 0| + B) := by
    have h1 : |Au0 - A 0| ≤ |deriv A 0| + B := by
      refine hAu0'.trans ?_
      nlinarith only [add_nonneg (abs_nonneg (deriv A 0)) hB, H.he0']
    calc |Au0| = |(Au0 - A 0) + A 0| := by ring_nf
      _ ≤ |Au0 - A 0| + |A 0| := abs_add_le _ _
      _ ≤ _ := by linarith only [h1]
  -- split
  have hsplit : windowAffinePrimitive Au0 Au1 W - windowAffinePrimitive (A 0) (deriv A 0) (W + e W) =
      -(windowAffinePrimitive Au0 Au1 (W + e W) - windowAffinePrimitive Au0 Au1 W) +
        (Au0 - A 0) * windowAffinePrimitive 1 0 (W + e W) +
        (Au1 - deriv A 0) * windowAffinePrimitive 0 1 (W + e W) := by
    rw [affinePrim_eq Au0 Au1 W, affinePrim_eq Au0 Au1 (W + e W), affinePrim_eq (A 0) (deriv A 0) (W + e W)]
    ring
  rw [hsplit]
  -- term a
  have Ta := hd Au0 Au1 W (W + e W) hW hVW'
  have hW3 := Real.rpow_pos_of_pos hW0 (-(3 / 2) : ℝ)
  have hW1' := Real.rpow_pos_of_pos hW0 (-(1 / 2) : ℝ)
  have hWp := Real.rpow_pos_of_pos hW0 (1 / 2 : ℝ)
  have m3 : W ^ (-(3 / 2) : ℝ) ≤ W ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hW]) (by norm_num)
  have Ta' : |windowAffinePrimitive Au0 Au1 (W + e W) - windowAffinePrimitive Au0 Au1 W| ≤
      Kd * (|A 0| * e0 * W ^ (-(3 / 2) : ℝ) + 3 * ((|deriv A 0| + B) * e0 * W ^ (-(1 / 2) : ℝ))) := by
    refine Ta.trans ?_
    have h1 : |Au0| * W ^ (-(3 / 2) : ℝ) + |Au1| * W ^ (-(1 / 2) : ℝ) ≤
        |A 0| * W ^ (-(3 / 2) : ℝ) + 3 * ((|deriv A 0| + B) * W ^ (-(1 / 2) : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hAu0b hW3.le
      have := mul_le_mul_of_nonneg_right hAu1' hW1'.le
      have := mul_le_mul_of_nonneg_left m3 (add_nonneg (abs_nonneg (deriv A 0)) hB)
      nlinarith only [‹|Au0| * W ^ (-(3 / 2) : ℝ) ≤ _›, ‹|Au1| * W ^ (-(1 / 2) : ℝ) ≤ _›, this]
    calc Kd * (|Au0| * W ^ (-(3 / 2) : ℝ) + |Au1| * W ^ (-(1 / 2) : ℝ)) * |W + e W - W|
        ≤ Kd * (|A 0| * W ^ (-(3 / 2) : ℝ) + 3 * ((|deriv A 0| + B) * W ^ (-(1 / 2) : ℝ))) * e0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hKd) hVW (abs_nonneg _) (by positivity)
      _ = _ := by ring
  -- term b
  have hV1 : W / 2 ≤ W + e W := by linarith only [hWa.1, H.he0', hW]
  have hV2 : W + e W ≤ 2 * W := by linarith only [hWa.2, H.he0', hW]
  have hVge : 1 ≤ W + e W := by linarith only [hV1, hW]
  obtain ⟨hs0, hs1⟩ := hs (W + e W) hVge
  have hsq0 : |windowAffinePrimitive 1 0 (W + e W)| ≤ Ks * ((2 : ℝ) ^ (1 / 2 : ℝ) * W ^ (-(1 / 2) : ℝ)) := by
    refine hs0.trans (mul_le_mul_of_nonneg_left ?_ hKs)
    have := rpow_half_mono_neg (q := W / 2) (by linarith only [hW]) hV1 (p := 1 / 2) (by norm_num)
    rw [half_rpow hW0 (1 / 2)] at this
    linarith only [this, mul_comm (W ^ (-(1 / 2) : ℝ)) ((2 : ℝ) ^ (1 / 2 : ℝ))]
  have hsq1 : |windowAffinePrimitive 0 1 (W + e W)| ≤ Ks * ((2 : ℝ) ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ)) := by
    refine hs1.trans (mul_le_mul_of_nonneg_left ?_ hKs)
    calc (W + e W) ^ (1 / 2 : ℝ) ≤ (2 * W) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith only [hVge]) hV2 (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hW0.le
  have h2p := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2 : ℝ)
  have Tb1 : |(Au0 - A 0) * windowAffinePrimitive 1 0 (W + e W)| ≤
      Ks * (2 : ℝ) ^ (1 / 2 : ℝ) * ((|deriv A 0| + B) * e0 * W ^ (-(1 / 2) : ℝ)) := by
    rw [abs_mul]
    calc |Au0 - A 0| * |windowAffinePrimitive 1 0 (W + e W)| ≤
        ((|deriv A 0| + B) * e0) * (Ks * ((2 : ℝ) ^ (1 / 2 : ℝ) * W ^ (-(1 / 2) : ℝ))) :=
          mul_le_mul hAu0' hsq0 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have Tb2 : |(Au1 - deriv A 0) * windowAffinePrimitive 0 1 (W + e W)| ≤
      Ks * (2 : ℝ) ^ (1 / 2 : ℝ) * ((B * e0 + (|deriv A 0| + B) * δ1) * W ^ (1 / 2 : ℝ)) := by
    rw [abs_mul]
    calc |Au1 - deriv A 0| * |windowAffinePrimitive 0 1 (W + e W)| ≤
        (B * e0 + (|deriv A 0| + B) * δ1) * (Ks * ((2 : ℝ) ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ))) :=
          mul_le_mul hAu1'' hsq1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  -- combine
  have q1 : 0 ≤ |A 0| * e0 * W ^ (-(3 / 2) : ℝ) := by positivity
  have q2 : 0 ≤ (|deriv A 0| + B) * e0 * W ^ (-(1 / 2) : ℝ) := by
    have := add_nonneg (abs_nonneg (deriv A 0)) hB; positivity
  have q3 : 0 ≤ (|deriv A 0| + B) * δ1 * W ^ (1 / 2 : ℝ) := by
    have := add_nonneg (abs_nonneg (deriv A 0)) hB; positivity
  have q4 : 0 ≤ B * e0 * W ^ (1 / 2 : ℝ) := by positivity
  have habs := abs_add_le (-(windowAffinePrimitive Au0 Au1 (W + e W) - windowAffinePrimitive Au0 Au1 W) +
      (Au0 - A 0) * windowAffinePrimitive 1 0 (W + e W)) ((Au1 - deriv A 0) * windowAffinePrimitive 0 1 (W + e W))
  have habs2 := abs_add_le (-(windowAffinePrimitive Au0 Au1 (W + e W) - windowAffinePrimitive Au0 Au1 W))
    ((Au0 - A 0) * windowAffinePrimitive 1 0 (W + e W))
  rw [abs_neg] at habs2
  have hKs2 : 0 ≤ Ks * (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
  nlinarith only [habs, habs2, Ta', Tb1, Tb2, q1, q2, q3, q4, hKd, hKs2, mul_nonneg hKd q1, mul_nonneg hKd q2,
    mul_nonneg hKs2 q2, mul_nonneg hKs2 q3, mul_nonneg hKs2 q4]

theorem Hyp.explicit_part (H : Hyp A e W B δ1 δ2 e0) :
    ∃ Kx : ℝ, 0 ≤ Kx ∧ |windowAffinePrimitive (shiftF A e 0) (deriv (shiftF A e) 0) W -
        windowAffinePrimitive (A 0) (deriv A 0) (W + e W)| ≤
      Kx * (|A 0| * e0 * W ^ (-(3 / 2) : ℝ) +
        (|deriv A 0| + B) * (e0 * W ^ (-(1 / 2) : ℝ) + δ1 * W ^ (1 / 2 : ℝ)) + B * e0 * W ^ (1 / 2 : ℝ)) := by
  obtain ⟨Kx, hKx, h⟩ := explicit_part_unif
  exact ⟨Kx, hKx, h H⟩

theorem airyWindowFinitePart_eq (A : ℝ → ℝ) (A₀ A₁ S : ℝ) :
    airyWindowFinitePart A A₀ A₁ S =
      windowAffinePrimitive A₀ A₁ S + ∫ v in (0 : ℝ)..S, (A v - A₀ - A₁ * v) * airyWindowDensity v := rfl

theorem fp_shift_unif : ∃ K : ℝ, 0 ≤ K ∧ ∀ {A e : ℝ → ℝ} {W B δ1 δ2 e0 : ℝ}, Hyp A e W B δ1 δ2 e0 →
    |airyWindowFinitePart (fun w => A (w + e w)) (A (0 + e 0))
          (deriv (fun w => A (w + e w)) 0) W -
        airyWindowFinitePart A (A 0) (deriv A 0) (W + e W)| ≤
      K * (|A 0| * e0 * W ^ (-(3 / 2) : ℝ) +
        (|deriv A 0| + B) * (e0 * W ^ (-(1 / 2) : ℝ) + δ1 * W ^ (1 / 2 : ℝ) + δ2 * W ^ (3 / 2 : ℝ)) +
        B * (1 + e0 * W ^ (1 / 2 : ℝ) + δ1 * W ^ (3 / 2 : ℝ))) := by
  obtain ⟨Kx, hKx, hexu⟩ := explicit_part_unif
  refine ⟨Kx + Ki, add_nonneg hKx Ki_nonneg, ?_⟩
  intro A e W B δ1 δ2 e0 H
  have hex := hexu H
  have hI := H.integral_part
  have e1 : airyWindowFinitePart (fun w => A (w + e w)) (A (0 + e 0))
          (deriv (fun w => A (w + e w)) 0) W -
        airyWindowFinitePart A (A 0) (deriv A 0) (W + e W) =
      (windowAffinePrimitive (shiftF A e 0) (deriv (shiftF A e) 0) W -
        windowAffinePrimitive (A 0) (deriv A 0) (W + e W)) +
      ((∫ w in (0 : ℝ)..W, uAmp A e w * airyWindowDensity w) -
        ∫ v in (0 : ℝ)..(W + e W), remA A v * airyWindowDensity v) := by
    rw [airyWindowFinitePart_eq, airyWindowFinitePart_eq]
    have hi : ∀ w, (A (w + e w) - A (0 + e 0) - deriv (fun w => A (w + e w)) 0 * w) = uAmp A e w := fun w => rfl
    have hj : ∀ v, (A v - A 0 - deriv A 0 * v) = remA A v := fun v => rfl
    simp only [hi, hj]
    change (windowAffinePrimitive (shiftF A e 0) (deriv (shiftF A e) 0) W + _) - _ = _
    ring
  rw [e1]
  have hB := H.hB; have he0 := H.he0; have hδ1 := H.hδ1; have hδ2 := H.hδ2
  have hW0 : 0 < W := by linarith only [H.hW]
  have hA1 := abs_nonneg (deriv A 0)
  have p1 := Real.rpow_pos_of_pos hW0 (-(3 / 2) : ℝ)
  have p2 := Real.rpow_pos_of_pos hW0 (-(1 / 2) : ℝ)
  have p3 := Real.rpow_pos_of_pos hW0 (1 / 2 : ℝ)
  have p4 := Real.rpow_pos_of_pos hW0 (3 / 2 : ℝ)
  have hAn := abs_nonneg (A 0)
  have t1 : 0 ≤ |A 0| * e0 * W ^ (-(3 / 2) : ℝ) := by positivity
  have t2 : 0 ≤ (|deriv A 0| + B) * (e0 * W ^ (-(1 / 2) : ℝ) + δ1 * W ^ (1 / 2 : ℝ) + δ2 * W ^ (3 / 2 : ℝ)) := by
    positivity
  have t3 : 0 ≤ B * (1 + e0 * W ^ (1 / 2 : ℝ) + δ1 * W ^ (3 / 2 : ℝ)) := by positivity
  have hex' : |windowAffinePrimitive (shiftF A e 0) (deriv (shiftF A e) 0) W -
        windowAffinePrimitive (A 0) (deriv A 0) (W + e W)| ≤
      Kx * (|A 0| * e0 * W ^ (-(3 / 2) : ℝ) +
        (|deriv A 0| + B) * (e0 * W ^ (-(1 / 2) : ℝ) + δ1 * W ^ (1 / 2 : ℝ) + δ2 * W ^ (3 / 2 : ℝ)) +
        B * (1 + e0 * W ^ (1 / 2 : ℝ) + δ1 * W ^ (3 / 2 : ℝ))) := by
    refine hex.trans (mul_le_mul_of_nonneg_left ?_ hKx)
    have u1 : 0 ≤ (|deriv A 0| + B) * (δ2 * W ^ (3 / 2 : ℝ)) := by positivity
    have u2 : 0 ≤ B * (1 + δ1 * W ^ (3 / 2 : ℝ)) := by positivity
    nlinarith only [t1, t2, t3, u1, u2, mul_nonneg hB (mul_nonneg he0 p3.le)]
  have hI' : |(∫ w in (0 : ℝ)..W, uAmp A e w * airyWindowDensity w) -
        ∫ v in (0 : ℝ)..(W + e W), remA A v * airyWindowDensity v| ≤
      Ki * (|A 0| * e0 * W ^ (-(3 / 2) : ℝ) +
        (|deriv A 0| + B) * (e0 * W ^ (-(1 / 2) : ℝ) + δ1 * W ^ (1 / 2 : ℝ) + δ2 * W ^ (3 / 2 : ℝ)) +
        B * (1 + e0 * W ^ (1 / 2 : ℝ) + δ1 * W ^ (3 / 2 : ℝ))) := by
    refine hI.trans (mul_le_mul_of_nonneg_left ?_ Ki_nonneg)
    have u1 : 0 ≤ (|deriv A 0| + B) * (e0 * W ^ (-(1 / 2) : ℝ) + δ1 * W ^ (1 / 2 : ℝ)) := by positivity
    nlinarith only [t1, t2, t3, u1, mul_nonneg hA1 (mul_nonneg hδ2 p4.le), mul_nonneg hB (mul_nonneg hδ2 p4.le)]
  refine (abs_add_le _ _).trans ?_
  nlinarith only [hex', hI']

theorem Hyp.fp_shift (H : Hyp A e W B δ1 δ2 e0) :
    ∃ K : ℝ, 0 ≤ K ∧ |airyWindowFinitePart (fun w => A (w + e w)) (A (0 + e 0))
          (deriv (fun w => A (w + e w)) 0) W -
        airyWindowFinitePart A (A 0) (deriv A 0) (W + e W)| ≤
      K * (|A 0| * e0 * W ^ (-(3 / 2) : ℝ) +
        (|deriv A 0| + B) * (e0 * W ^ (-(1 / 2) : ℝ) + δ1 * W ^ (1 / 2 : ℝ) + δ2 * W ^ (3 / 2 : ℝ)) +
        B * (1 + e0 * W ^ (1 / 2 : ℝ) + δ1 * W ^ (3 / 2 : ℝ))) := by
  obtain ⟨K, hK, h⟩ := fp_shift_unif
  exact ⟨K, hK, h H⟩

end

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift.Hyp.fp_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hyp.fp_shift

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift.fp_shift_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fp_shift_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift.Hyp.explicit_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hyp.explicit_part

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift
