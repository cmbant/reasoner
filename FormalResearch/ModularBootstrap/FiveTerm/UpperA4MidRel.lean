module

public import Mathlib

/-!
# FIVE-U assembly A4, Mid cells: multiplicative (relative) comparison lemmas

The `x ↔ χ̃_n` mismatches of the Mid comparison are all *relative* factors on `R(1 - e^{-A})`:
* `fE_cmp`: `|A' - A| ≤ η A`, `η ≤ 1` give `(1 - η) (1 - e^{-A}) ≤ 1 - e^{-A'} ≤ (1 + η)(1 - e^{-A})` (concavity of `1 - e^{-A}`);
* `mism_up`: with `R' ≤ (1 + m) R` it gives `R'(1 - e^{-A'}) ≤ (1 + m)(1 + η) R (1 - e^{-A})`;
* `exp_mul_le`: `A e^{-A} ≤ 1 - e^{-A}` (the bound that turns `e^{-A}` terms into `(1 - e^{-A})/A`).
Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidRel

/-- `A e^{-A} ≤ 1 - e^{-A}`. -/
lemma exp_mul_le (A : ℝ) : A * Real.exp (-A) ≤ 1 - Real.exp (-A) := by
  have h := Real.add_one_le_exp A
  have h2 := Real.exp_pos (-A)
  have h3 : Real.exp A * Real.exp (-A) = 1 := by rw [← Real.exp_add]; simp
  nlinarith only [mul_le_mul_of_nonneg_right h h2.le, h3]

/-- `1 - e^{-λ A} ≤ λ (1 - e^{-A})` for `λ ≥ 1`, `A ≥ 0`. -/
lemma fE_scale_up {A l : ℝ} (_hA : 0 ≤ A) (hl : 1 ≤ l) : 1 - Real.exp (-(l * A)) ≤ l * (1 - Real.exp (-A)) := by
  have ht0 : 0 < Real.exp (-A) := Real.exp_pos _
  have h := one_add_mul_self_le_rpow_one_add (s := Real.exp (-A) - 1) (by linarith) hl
  have e : (1 + (Real.exp (-A) - 1)) ^ l = Real.exp (-(l * A)) := by
    rw [show 1 + (Real.exp (-A) - 1) = Real.exp (-A) by ring, ← Real.exp_mul]; ring_nf
  rw [e] at h
  nlinarith only [h]

/-- `μ (1 - e^{-A}) ≤ 1 - e^{-μ A}` for `0 ≤ μ ≤ 1`, `A ≥ 0`. -/
lemma fE_scale_down {A μ : ℝ} (hA : 0 ≤ A) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1) :
    μ * (1 - Real.exp (-A)) ≤ 1 - Real.exp (-(μ * A)) := by
  rcases hμ0.eq_or_lt with h | h
  · subst h; simp
  · have := fE_scale_up (A := μ * A) (l := 1 / μ) (by positivity) (by rw [le_div_iff₀ h]; linarith)
    have e : 1 / μ * (μ * A) = A := by field_simp
    rw [e] at this
    have h2 := mul_le_mul_of_nonneg_left this h.le
    have e2 : μ * (1 / μ * (1 - Real.exp (-(μ * A)))) = 1 - Real.exp (-(μ * A)) := by field_simp
    nlinarith only [h2, e2]

lemma fE_mono {A B : ℝ} (h : A ≤ B) : 1 - Real.exp (-A) ≤ 1 - Real.exp (-B) := by
  have := Real.exp_le_exp.2 (neg_le_neg h); linarith

/-- **Relative comparison of `1 - e^{-A}`**. -/
theorem fE_cmp {A A' η : ℝ} (hA : 0 < A) (h : |A' - A| ≤ η * A) (hη : η ≤ 1) :
    (1 - η) * (1 - Real.exp (-A)) ≤ 1 - Real.exp (-A') ∧ 1 - Real.exp (-A') ≤ (1 + η) * (1 - Real.exp (-A)) := by
  have hη0 : 0 ≤ η := by
    have := abs_nonneg (A' - A); nlinarith only [this, h, hA]
  have h1 := abs_le.mp h
  constructor
  · have hd := fE_scale_down (A := A) (μ := 1 - η) hA.le (by linarith) (by linarith)
    have hm := fE_mono (A := (1 - η) * A) (B := A') (by nlinarith only [h1.1])
    linarith only [hd, hm]
  · have hu := fE_scale_up (A := A) (l := 1 + η) hA.le (by linarith)
    have hm := fE_mono (A := A') (B := (1 + η) * A) (by nlinarith only [h1.2])
    linarith only [hu, hm]

/-- **Mismatch factor**: `R' ≤ (1 + m) R`, `|A' - A| ≤ η A` give `R'(1 - e^{-A'}) ≤ (1 + m)(1 + η) R (1 - e^{-A})`. -/
theorem mism_up {R R' A A' m η : ℝ} (hR : 0 ≤ R) (hm : 0 ≤ 1 + m) (hA : 0 < A) (hRR : R' ≤ (1 + m) * R) (h : |A' - A| ≤ η * A)
    (hη : η ≤ 1) (hf : 0 ≤ 1 - Real.exp (-A')) :
    R' * (1 - Real.exp (-A')) ≤ (1 + m) * (1 + η) * (R * (1 - Real.exp (-A))) := by
  obtain ⟨-, h2⟩ := fE_cmp hA h hη
  have h3 := mul_le_mul hRR h2 hf (mul_nonneg hm hR)
  nlinarith only [h3]

/-- `|e^u - 1| ≤ 3|u|` for `|u| ≤ 1`. -/
lemma abs_exp_sub_one_le {u : ℝ} (hu : |u| ≤ 1) : |Real.exp u - 1| ≤ 3 * |u| := by
  have h1 := abs_le.mp hu
  have h2 := Real.add_one_le_exp u
  rcases le_or_gt 0 u with h | h
  · have h3 : Real.exp u ≤ 1 + 3 * u := by
      rcases h.eq_or_lt with h0 | h0
      · subst h0; simp
      · have hb := Real.exp_bound_div_one_sub_of_interval' (x := u / 2) (by linarith) (by linarith)
        have hsq : Real.exp u = Real.exp (u / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
        have hq : 1 / (1 - u / 2) ≤ 1 + u := by
          rw [div_le_iff₀ (by linarith)]; nlinarith only [h1.2, h0]
        have hp := Real.exp_pos (u / 2)
        have : Real.exp (u / 2) ≤ 1 + u := hb.le.trans hq
        rw [hsq]; nlinarith only [this, hp, h1.2, h0]
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp u, (by linarith : (0 : ℝ) ≤ u)])]
    · linarith only [h3]
  · have h3 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr h.le
    rw [abs_of_neg h, abs_of_nonpos (by linarith only [h3])]
    linarith only [h2, h]

/-- **The `C^up_sub` numerator at two points** (`N(y) = C(y) c'^{-1/3} (k v_y)^{1/2} e^{-A_y}`, `k = 2^{2/3}`, `A_y = k τ_y v_y`),
in the node-relative form: `|C_x - C_n| ≤ D`, `|C_n| ≤ C_b`, `|v_x - v_n| ≤ η_v v_n`, `|A_x - A_n| ≤ η_A`, `η_v, η_A ≤ 1`:
`|N_x - N_n| ≤ c'^{-1/3} (k v_n)^{1/2} e^{-A_n} (8 D + C_b (4 η_v + 3 η_A))`. -/
theorem N_rel {Cx Cn Cb D cm k vx vn Ax An ηv ηA : ℝ} (hcm : 0 ≤ cm) (hk : 0 < k) (hvn : 0 < vn) (hvx : 0 < vx)
    (hC : |Cx - Cn| ≤ D) (hCn : |Cn| ≤ Cb) (hv : |vx - vn| ≤ ηv * vn) (hηv : ηv ≤ 1)
    (hA : |Ax - An| ≤ ηA) (hηA : ηA ≤ 1) :
    |Cx * cm * ((k * vx) ^ (1 / 2 : ℝ) * Real.exp (-Ax)) - Cn * cm * ((k * vn) ^ (1 / 2 : ℝ) * Real.exp (-An))| ≤
      cm * ((k * vn) ^ (1 / 2 : ℝ) * Real.exp (-An)) * (8 * D + Cb * (4 * ηv + 3 * ηA)) := by
  set w : ℝ := cm * ((k * vn) ^ (1 / 2 : ℝ) * Real.exp (-An)) with hw
  have hw0 : 0 ≤ w := by positivity
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hC
  have hCb0 : 0 ≤ Cb := (abs_nonneg _).trans hCn
  have hηv0 : 0 ≤ ηv := by have := abs_nonneg (vx - vn); nlinarith only [this, hv, hvn]
  have hηA0 : 0 ≤ ηA := (abs_nonneg _).trans hA
  set ρv : ℝ := (vx / vn) ^ (1 / 2 : ℝ) with hρv
  set ρE : ℝ := Real.exp (An - Ax) with hρE
  have e1 : cm * ((k * vx) ^ (1 / 2 : ℝ) * Real.exp (-Ax)) = w * (ρv * ρE) := by
    rw [hw, hρv, hρE, Real.exp_sub, Real.div_rpow hvx.le hvn.le, Real.mul_rpow hk.le hvx.le,
      Real.mul_rpow hk.le hvn.le, Real.exp_neg, Real.exp_neg]
    have : (vn : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hvn _).ne'
    have : (k : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
    field_simp
  have hρv0 : 0 ≤ ρv := Real.rpow_nonneg (by positivity) _
  have hρE0 : 0 < ρE := Real.exp_pos _
  have hρv1 : |ρv - 1| ≤ ηv := by
    have ht : |vx / vn - 1| ≤ ηv := by
      rw [show vx / vn - 1 = (vx - vn) / vn by field_simp, abs_div, abs_of_pos hvn, div_le_iff₀ hvn]; exact hv
    have hs : ρv = Real.sqrt (vx / vn) := by rw [hρv, Real.sqrt_eq_rpow]
    rw [hs]
    have h0 : 0 ≤ vx / vn := by positivity
    have := Real.sqrt_nonneg (vx / vn)
    have hsq := Real.sq_sqrt h0
    have e : Real.sqrt (vx / vn) - 1 = (vx / vn - 1) / (Real.sqrt (vx / vn) + 1) := by
      have hne : Real.sqrt (vx / vn) + 1 ≠ 0 := by positivity
      rw [eq_div_iff hne]; nlinarith only [hsq]
    rw [e, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt (vx / vn) + 1), div_le_iff₀ (by linarith)]
    nlinarith only [ht, this, hηv0]
  have hρE1 : |ρE - 1| ≤ 3 * ηA := by
    have hu : |An - Ax| ≤ 1 := by rw [abs_sub_comm]; exact hA.trans hηA
    have := abs_exp_sub_one_le hu
    rw [abs_sub_comm] at hA
    linarith only [this, hA]
  have hρE2 : ρE ≤ 1 + 3 * ηA := by linarith only [(abs_le.mp hρE1).2]
  have hρv2 : ρv ≤ 1 + ηv := by linarith only [(abs_le.mp hρv1).2]
  have hprod : |ρv * ρE - 1| ≤ 4 * ηv + 3 * ηA := by
    have e : ρv * ρE - 1 = (ρv - 1) * ρE + (ρE - 1) := by ring
    rw [e]
    calc |(ρv - 1) * ρE + (ρE - 1)| ≤ |(ρv - 1) * ρE| + |ρE - 1| := abs_add_le _ _
      _ = |ρv - 1| * ρE + |ρE - 1| := by rw [abs_mul, abs_of_pos hρE0]
      _ ≤ ηv * (1 + 3 * ηA) + 3 * ηA := by
          have := mul_le_mul hρv1 hρE2 hρE0.le hηv0
          linarith only [this, hρE1]
      _ ≤ 4 * ηv + 3 * ηA := by nlinarith only [hηv0, hηA0, hηA]
  have hprod2 : ρv * ρE ≤ 8 := by
    have := mul_le_mul hρv2 hρE2 hρE0.le (by linarith)
    nlinarith only [this, hηv, hηA, hηv0, hηA0]
  have hprod0 : 0 ≤ ρv * ρE := by positivity
  have e3 : Cx * cm * ((k * vx) ^ (1 / 2 : ℝ) * Real.exp (-Ax)) =
      Cx * (cm * ((k * vx) ^ (1 / 2 : ℝ) * Real.exp (-Ax))) := by ring
  have e4 : Cn * cm * ((k * vn) ^ (1 / 2 : ℝ) * Real.exp (-An)) = Cn * w := by rw [hw]; ring
  rw [e3, e1, e4]
  have e5 : Cx * (w * (ρv * ρE)) - Cn * w = w * ((Cx - Cn) * (ρv * ρE) + Cn * (ρv * ρE - 1)) := by ring
  rw [e5, abs_mul, abs_of_nonneg hw0]
  refine mul_le_mul_of_nonneg_left ?_ hw0
  calc |(Cx - Cn) * (ρv * ρE) + Cn * (ρv * ρE - 1)| ≤ |(Cx - Cn) * (ρv * ρE)| + |Cn * (ρv * ρE - 1)| :=
        abs_add_le _ _
    _ = |Cx - Cn| * (ρv * ρE) + |Cn| * |ρv * ρE - 1| := by
        have e6 : |(Cx - Cn) * (ρv * ρE)| = |Cx - Cn| * (ρv * ρE) := by rw [abs_mul, abs_of_nonneg hprod0]
        rw [e6, abs_mul Cn]
    _ ≤ D * 8 + Cb * (4 * ηv + 3 * ηA) := by
        have h1 := mul_le_mul hC hprod2 hprod0 hD0
        have h2 := mul_le_mul hCn hprod (abs_nonneg _) hCb0
        linarith only [h1, h2]
    _ = 8 * D + Cb * (4 * ηv + 3 * ηA) := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidRel.fE_cmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fE_cmp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidRel.mism_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mism_up

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidRel.N_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms N_rel

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidRel
