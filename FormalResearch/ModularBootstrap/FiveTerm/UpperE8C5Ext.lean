module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6LogReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Cut

/-!
# FIVE-U package E8, part 34: extending a logarithmically regular function from `[1, A]` to `[1, ∞)` (step C5.2)

`pair_drift` (`UpperPairDrift`) asks `ScaleHyp` / `WeightHyp` for **all** `a ≥ 1`, while the interpolations of the design
(the site curve `S`, the heights) are only controlled on `[1, A]` (`A = k_tip c/4`, resp. `2 N_split`).  Since the comb sum of
`E8` (iii) uses indices `≤ 2 N_split ≤ A/2` only, regularity on `[1, A]` suffices:

* `LogRegOn A u u1 u2 C`: `LogReg` with the hypotheses restricted to `1 ≤ a ≤ A`;
* `LogRegOn.extend`: `v = u(A/2) + ψ (u - u(A/2))`, `ψ = θ(2a/A)` the cutoff, is `LogReg` on all of `[1, ∞)` with constant
  `K (C + 1)` (`K` absolute), and `v = u` on `[1, A/2]`;
* `ScaleHyp.of_weight`: a primitive `s` of a `WeightHyp` function `s'` is a `ScaleHyp` function;
* `LogRegOn.scale`: for `s1 > 0` with `LogRegOn A (log s1)` there is a global `ScaleHyp` function `s̃` equal to the primitive of `s1` on `[1, A/2]`...
  (stated for a given primitive `s` of `s1`: `s̃ = s` on `[1, A/2]`).

Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperE1 UpperE6 UpperDesign

/-- `LogReg` with the hypotheses only on `1 ≤ a ≤ A`. -/
structure LogRegOn (A : ℝ) (u u1 u2 : ℝ → ℝ) (C : ℝ) : Prop where
  d0 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt u (u1 a) a
  d1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt u1 (u2 a) a
  b1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |u1 a| ≤ C / a
  b2 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |u2 a| ≤ C / a ^ 2

lemma LogRegOn.c0 {A : ℝ} (hA : 1 ≤ A) {u u1 u2 : ℝ → ℝ} {C : ℝ} (h : LogRegOn A u u1 u2 C) : 0 ≤ C := by
  have := h.b1 1 le_rfl hA
  simp only [div_one] at this
  exact (abs_nonneg _).trans this

lemma LogReg.on {u u1 u2 : ℝ → ℝ} {C : ℝ} (A : ℝ) (h : LogReg u u1 u2 C) : LogRegOn A u u1 u2 C :=
  ⟨fun a ha _ => h.d0 a ha, fun a ha _ => h.d1 a ha, fun a ha _ => h.b1 a ha, fun a ha _ => h.b2 a ha⟩

/-- **Regular extension.** -/
theorem logRegOn_extend : ∃ K : ℝ, 0 < K ∧ ∀ (A : ℝ) (u u1 u2 : ℝ → ℝ) (C : ℝ), 2 ≤ A →
    LogRegOn A u u1 u2 C → ∃ v v1 v2 : ℝ → ℝ, LogReg v v1 v2 (K * (C + 1)) ∧ ∀ a, 1 ≤ a → a ≤ A / 2 → v a = u a := by
  obtain ⟨B, hB, hd, hz, hb⟩ := thetaCut_jet
  refine ⟨1 + 8 * B, by positivity, fun A u u1 u2 C hA h => ?_⟩
  have hC := h.c0 (by linarith)
  set N : ℝ := A / 2 with hN
  have hN1 : 1 ≤ N := by rw [hN]; linarith
  have hN0 : 0 < N := by linarith
  set u0 : ℝ := u N with hu0
  set ψ : ℝ → ℝ := fun a => thetaCut (a / N) with hψ
  set ψ1 : ℝ → ℝ := fun a => deriv thetaCut (a / N) / N with hψ1
  set ψ2 : ℝ → ℝ := fun a => deriv (deriv thetaCut) (a / N) / N ^ 2 with hψ2
  have hψd : ∀ a, HasDerivAt ψ (ψ1 a) a ∧ HasDerivAt ψ1 (ψ2 a) a := by
    intro a
    have hl : HasDerivAt (fun a : ℝ => a / N) (1 / N) a := (hasDerivAt_id a).div_const N
    obtain ⟨d0, d1, -⟩ := hd (a / N)
    refine ⟨?_, ?_⟩
    · exact (d0.comp a hl).congr_deriv (by show _ = deriv thetaCut (a / N) / N; ring)
    · have := (d1.comp a hl).div_const N
      exact this.congr_deriv (by show _ = deriv (deriv thetaCut) (a / N) / N ^ 2; field_simp)
  -- support and size of the cutoff derivatives
  have hψ0 : ∀ a, 0 ≤ ψ a ∧ ψ a ≤ 1 := fun a => thetaCut_mem' _
  have hψz1 : ∀ a, (a < N ∨ 2 * N < a) → ψ1 a = 0 ∧ ψ2 a = 0 := by
    intro a ha
    have hr : a / N < 1 ∨ 2 < a / N := by
      rcases ha with ha | ha
      · left; rw [div_lt_one hN0]; exact ha
      · right; rw [lt_div_iff₀ hN0]; linarith
    have := (hz (a / N) hr)
    simp [hψ1, hψ2, this.1, this.2.1]
  have hψ1b : ∀ a, 0 < a → |ψ1 a| ≤ 2 * B / a := by
    intro a ha
    by_cases hs : N ≤ a ∧ a ≤ 2 * N
    · have := (hb (a / N)).1
      rw [hψ1, abs_div, abs_of_pos hN0, div_le_div_iff₀ hN0 ha]
      nlinarith only [this, hs.2, hB, abs_nonneg (deriv thetaCut (a / N)), hN0, ha, mul_le_mul_of_nonneg_left hs.2 hB.le]
    · have : ψ1 a = 0 := (hψz1 a (by by_contra hh; exact hs ⟨not_or.mp hh |>.1 |> not_lt.mp, not_or.mp hh |>.2 |> not_lt.mp⟩)).1
      rw [this]; simp; positivity
  have hψ2b : ∀ a, 0 < a → |ψ2 a| ≤ 4 * B / a ^ 2 := by
    intro a ha
    by_cases hs : N ≤ a ∧ a ≤ 2 * N
    · have := (hb (a / N)).2.1
      rw [hψ2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N ^ 2), div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : a ^ 2 ≤ 4 * N ^ 2 := by nlinarith only [hs.2, ha]
      nlinarith only [this, h2, hB, abs_nonneg (deriv (deriv thetaCut) (a / N)), mul_le_mul_of_nonneg_left h2 hB.le,
        mul_le_mul_of_nonneg_right this (sq_nonneg a)]
    · have : ψ2 a = 0 := (hψz1 a (by by_contra hh; exact hs ⟨not_or.mp hh |>.1 |> not_lt.mp, not_or.mp hh |>.2 |> not_lt.mp⟩)).2
      rw [this]; simp; positivity
  have hψ_hi : ∀ a, 2 * N ≤ a → ψ a = 0 := fun a ha => by
    have := (thetaScale_jet.choose_spec.2 N hN0).2.2.2.2 a ha
    simpa [hψ, thS] using this
  have hψ_lo : ∀ a, a ≤ N → ψ a = 1 := fun a ha => by
    have := (thetaScale_jet.choose_spec.2 N hN0).2.2.2.1 a ha
    simpa [hψ, thS] using this
  -- the extension
  set v : ℝ → ℝ := fun a => u0 + ψ a * (u a - u0) with hv
  set v1 : ℝ → ℝ := fun a => ψ a * u1 a + ψ1 a * (u a - u0) with hv1
  set v2 : ℝ → ℝ := fun a => ψ a * u2 a + 2 * (ψ1 a * u1 a) + ψ2 a * (u a - u0) with hv2
  -- on `a > 2N = A` all of `ψ, ψ1, ψ2` vanish
  have hvan : ∀ a, A < a → ψ a = 0 ∧ ψ1 a = 0 ∧ ψ2 a = 0 := by
    intro a ha
    have : 2 * N < a := by rw [hN]; linarith
    exact ⟨hψ_hi a this.le, (hψz1 a (Or.inr this)).1, (hψz1 a (Or.inr this)).2⟩
  have hosc : ∀ a, N ≤ a → a ≤ A → |u a - u0| ≤ C := by
    intro a ha1 ha2
    have hmv : ∀ x ∈ Icc N A, HasDerivWithinAt u (u1 x) (Icc N A) x := fun x hx =>
      (h.d0 x (by linarith [hx.1]) hx.2).hasDerivWithinAt
    have hbd : ∀ x ∈ Icc N A, ‖u1 x‖ ≤ 2 * C / A := by
      intro x hx
      have h1 := h.b1 x (by linarith [hx.1]) hx.2
      rw [Real.norm_eq_abs]
      refine h1.trans ?_
      rw [div_le_div_iff₀ (by linarith [hx.1]) (by linarith)]
      nlinarith only [hx.1, hN, hC]
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hmv hbd (convex_Icc N A)
      (show N ∈ Icc N A from ⟨le_rfl, by rw [hN]; linarith⟩) (show a ∈ Icc N A from ⟨ha1, ha2⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ a - N)] at this
    refine this.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith only [ha2, hN, hC]
  refine ⟨v, v1, v2, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- d0
    intro a ha
    by_cases hA' : a ≤ A
    · have := (hψd a).1.mul ((h.d0 a ha hA').sub_const u0)
      exact (this.const_add u0).congr_deriv (by simp only [hv1]; ring)
    · replace hA' := not_le.mp hA'
      obtain ⟨h0, h1, -⟩ := hvan a hA'
      have hev : v =ᶠ[𝓝 a] fun _ => u0 := by
        filter_upwards [Ioi_mem_nhds hA'] with b hb
        simp only [hv, (hvan b hb).1]; ring
      have := (hasDerivAt_const a u0).congr_of_eventuallyEq hev
      exact this.congr_deriv (by simp [hv1, h0, h1])
  · -- d1
    intro a ha
    by_cases hA' : a ≤ A
    · have e := ((hψd a).1.mul (h.d1 a ha hA')).add ((hψd a).2.mul ((h.d0 a ha hA').sub_const u0))
      exact e.congr_deriv (by simp only [hv2]; ring)
    · replace hA' := not_le.mp hA'
      obtain ⟨h0, h1, h2⟩ := hvan a hA'
      have hev : v1 =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hA'] with b hb
        obtain ⟨hb0, hb1, -⟩ := hvan b hb
        simp only [hv1, hb0, hb1]; ring
      have := (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq hev
      exact this.congr_deriv (by simp [hv2, h0, h1, h2])
  · -- b1
    intro a ha
    have ha0 : 0 < a := by linarith
    by_cases hA' : a ≤ A
    · by_cases hlo : a < N
      · have := (hψz1 a (Or.inl hlo)).1
        have h1 := h.b1 a ha hA'
        have hp := hψ0 a
        simp only [hv1, this, zero_mul, add_zero]
        rw [abs_mul, abs_of_nonneg hp.1]
        calc ψ a * |u1 a| ≤ 1 * (C / a) := mul_le_mul hp.2 h1 (abs_nonneg _) zero_le_one
          _ ≤ (1 + 8 * B) * (C + 1) / a := by
            rw [one_mul]
            exact div_le_div_of_nonneg_right (by nlinarith only [hB, hC]) ha0.le
      · replace hlo := not_lt.mp hlo
        have hp := hψ0 a
        have h1 := h.b1 a ha hA'
        have h2 := hψ1b a ha0
        have h3 := hosc a hlo hA'
        simp only [hv1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hp.1]
        have t1 : ψ a * |u1 a| ≤ C / a := (mul_le_mul hp.2 h1 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
        have t2 : |ψ1 a| * |u a - u0| ≤ 2 * B / a * C :=
          mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
        calc ψ a * |u1 a| + |ψ1 a| * |u a - u0| ≤ C / a + 2 * B / a * C := add_le_add t1 t2
          _ ≤ (1 + 8 * B) * (C + 1) / a := by
            rw [← sub_nonneg]
            have : (1 + 8 * B) * (C + 1) / a - (C / a + 2 * B / a * C) =
                ((1 + 8 * B) * (C + 1) - (C + 2 * B * C)) / a := by field_simp
            rw [this]
            exact div_nonneg (by nlinarith only [hB, hC]) ha0.le
    · replace hA' := not_le.mp hA'
      obtain ⟨h0, h1, -⟩ := hvan a hA'
      simp only [hv1, h0, h1]; simp; positivity
  · -- b2
    intro a ha
    have ha0 : 0 < a := by linarith
    by_cases hA' : a ≤ A
    · by_cases hlo : a < N
      · obtain ⟨h1', h2'⟩ := hψz1 a (Or.inl hlo)
        have h2 := h.b2 a ha hA'
        have hp := hψ0 a
        simp only [hv2, h1', h2', zero_mul, mul_zero, add_zero]
        rw [abs_mul, abs_of_nonneg hp.1]
        calc ψ a * |u2 a| ≤ 1 * (C / a ^ 2) := mul_le_mul hp.2 h2 (abs_nonneg _) zero_le_one
          _ ≤ (1 + 8 * B) * (C + 1) / a ^ 2 := by
            rw [one_mul]
            exact div_le_div_of_nonneg_right (by nlinarith only [hB, hC]) (by positivity)
      · replace hlo := not_lt.mp hlo
        have hp := hψ0 a
        have h1 := h.b1 a ha hA'
        have h2 := h.b2 a ha hA'
        have g1 := hψ1b a ha0
        have g2 := hψ2b a ha0
        have h3 := hosc a hlo hA'
        simp only [hv2]
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hp.1, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have t1 : ψ a * |u2 a| ≤ C / a ^ 2 := (mul_le_mul hp.2 h2 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
        have t2 : |ψ1 a| * |u1 a| ≤ 2 * B / a * (C / a) := mul_le_mul g1 h1 (abs_nonneg _) (by positivity)
        have t3 : |ψ2 a| * |u a - u0| ≤ 4 * B / a ^ 2 * C := mul_le_mul g2 h3 (abs_nonneg _) (by positivity)
        calc ψ a * |u2 a| + 2 * (|ψ1 a| * |u1 a|) + |ψ2 a| * |u a - u0|
            ≤ C / a ^ 2 + 2 * (2 * B / a * (C / a)) + 4 * B / a ^ 2 * C := by linarith only [t1, t2, t3]
          _ ≤ (1 + 8 * B) * (C + 1) / a ^ 2 := by
            rw [← sub_nonneg]
            have : (1 + 8 * B) * (C + 1) / a ^ 2 - (C / a ^ 2 + 2 * (2 * B / a * (C / a)) + 4 * B / a ^ 2 * C) =
                ((1 + 8 * B) * (C + 1) - (C + 4 * B * C + 4 * B * C)) / a ^ 2 := by field_simp; ring
            rw [this]
            exact div_nonneg (by nlinarith only [hB, hC]) (by positivity)
    · replace hA' := not_le.mp hA'
      obtain ⟨h0, h1, h2⟩ := hvan a hA'
      simp only [hv2, h0, h1, h2]; simp; positivity
  · intro a ha ha2
    simp only [hv, hψ_lo a ha2]; ring

/-- A primitive of a `WeightHyp` function is a `ScaleHyp` function. -/
lemma ScaleHyp.of_weight {s s1 s2 s3 : ℝ → ℝ} {C0 : ℝ} (hw : WeightHyp s1 s2 s3 C0)
    (hs : ∀ a : ℝ, 1 ≤ a → HasDerivAt s (s1 a) a) : ScaleHyp s s1 s2 s3 C0 :=
  ⟨hw.c0, hs, hw.d0, hw.d1, hw.pos, hw.b1, hw.b2⟩

/-- The logarithm of a positive function with `|f'| ≤ C f/a`, `|f''| ≤ C f/a²` on `[1, A]` is `LogRegOn A` (`logReg_log` on `[1, A]`). -/
lemma logRegOn_log {A : ℝ} {f f1 f2 : ℝ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hd0 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt f (f1 a) a)
    (hd1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt f1 (f2 a) a) (hpos : ∀ a : ℝ, 1 ≤ a → a ≤ A → 0 < f a)
    (hb1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |f1 a| ≤ C * f a / a)
    (hb2 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |f2 a| ≤ C * f a / a ^ 2) :
    LogRegOn A (fun a => Real.log (f a)) (fun a => f1 a / f a)
      (fun a => (f2 a * f a - f1 a * f1 a) / f a ^ 2) (C + C ^ 2) := by
  refine ⟨fun a ha hA => (hd0 a ha hA).log (hpos a ha hA).ne', fun a ha hA => ?_, fun a ha hA => ?_,
    fun a ha hA => ?_⟩
  · exact ((hd1 a ha hA).div (hd0 a ha hA) (hpos a ha hA).ne').congr_deriv (by ring)
  · have hf := hpos a ha hA
    have ha0 : 0 < a := by linarith
    rw [abs_div, abs_of_pos hf, div_le_iff₀ hf]
    have := hb1 a ha hA
    calc |f1 a| ≤ C * f a / a := this
      _ = C / a * f a := by ring
      _ ≤ (C + C ^ 2) / a * f a := by
        apply mul_le_mul_of_nonneg_right _ hf.le
        exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg C]) ha0.le
  · have hf := hpos a ha hA
    have ha0 : 0 < a := by linarith
    have e : (f2 a * f a - f1 a * f1 a) / f a ^ 2 = f2 a / f a - (f1 a / f a) ^ 2 := by
      field_simp
    rw [e]
    have t1 : |f2 a / f a| ≤ C / a ^ 2 := by
      rw [abs_div, abs_of_pos hf, div_le_iff₀ hf]
      calc |f2 a| ≤ C * f a / a ^ 2 := hb2 a ha hA
        _ = C / a ^ 2 * f a := by ring
    have t2 : (f1 a / f a) ^ 2 ≤ C ^ 2 / a ^ 2 := by
      have : |f1 a / f a| ≤ C / a := by
        rw [abs_div, abs_of_pos hf, div_le_iff₀ hf]
        calc |f1 a| ≤ C * f a / a := hb1 a ha hA
          _ = C / a * f a := by ring
      calc (f1 a / f a) ^ 2 = |f1 a / f a| ^ 2 := (sq_abs _).symm
        _ ≤ (C / a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = C ^ 2 / a ^ 2 := by rw [div_pow]
    calc |f2 a / f a - (f1 a / f a) ^ 2| ≤ |f2 a / f a| + |(f1 a / f a) ^ 2| := abs_sub _ _
      _ ≤ C / a ^ 2 + C ^ 2 / a ^ 2 := by
        rw [abs_pow, sq_abs]; exact add_le_add t1 t2
      _ = (C + C ^ 2) / a ^ 2 := by ring

/-- The `ScaleHyp` constant of the extension: a function of `C` and the absolute constant `K` only. -/
def extC (K C : ℝ) : ℝ := K * (C + C ^ 2 + 1) + (K * (C + C ^ 2 + 1)) ^ 2

/-- A continuous function on `[1, ∞)` has a primitive there. -/
lemma exists_primitive {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 1)) :
    ∃ F : ℝ → ℝ, (∀ a : ℝ, 1 ≤ a → HasDerivAt F (f a) a) ∧ ∀ a : ℝ, 1 ≤ a → F a = ∫ t in (1 : ℝ)..a, f t := by
  have hc : Continuous fun t : ℝ => f (max t 1) :=
    hf.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right _ _)
  refine ⟨fun a => ∫ t in (1 : ℝ)..a, f (max t 1), fun a ha => ?_, fun a ha => ?_⟩
  · have := (hc.integral_hasStrictDerivAt 1 a).hasDerivAt
    simpa [max_eq_left ha] using this
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le ha] at ht
    simp [max_eq_left ht.1]

/-- **Regular extension of a scale function.** If `s, s1, s2, s3` satisfy the `ScaleHyp` conditions (with constant `C`) only on
`[1, A]`, there is a global `ScaleHyp` function (constant `extC K C`, `K` absolute) agreeing with `s` on `[1, A/2]`. -/
theorem scaleHyp_extend : ∃ K : ℝ, 0 < K ∧ ∀ (A : ℝ) (s s1 s2 s3 : ℝ → ℝ) (C : ℝ), 2 ≤ A →
    (∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt s (s1 a) a ∧ HasDerivAt s1 (s2 a) a ∧ HasDerivAt s2 (s3 a) a ∧ 0 < s1 a ∧
      |s2 a| ≤ C * s1 a / a ∧ |s3 a| ≤ C * s1 a / a ^ 2) →
    ∃ t t1 t2 t3 : ℝ → ℝ, ScaleHyp t t1 t2 t3 (extC K C) ∧ ∀ a : ℝ, 1 ≤ a → a ≤ A / 2 → t a = s a := by
  obtain ⟨K1, hK1, hext⟩ := logRegOn_extend
  refine ⟨K1, hK1, fun A s s1 s2 s3 C hA h => ?_⟩
  have hC : 0 ≤ C := by
    have h1 := h 1 le_rfl (by linarith)
    have h2 := (abs_nonneg _).trans h1.2.2.2.2.1
    have hp := h1.2.2.2.1
    simp only [div_one] at h2
    by_contra hneg
    have hneg := not_le.mp hneg
    nlinarith only [h2, hp, hneg]
  have hlr := logRegOn_log (A := A) (f := s1) (f1 := s2) (f2 := s3) hC (fun a ha haA => (h a ha haA).2.1)
    (fun a ha haA => (h a ha haA).2.2.1) (fun a ha haA => (h a ha haA).2.2.2.1)
    (fun a ha haA => (h a ha haA).2.2.2.2.1) (fun a ha haA => (h a ha haA).2.2.2.2.2)
  obtain ⟨v, v1, v2, hv, hveq⟩ := hext A _ _ _ _ hA hlr
  have hw := hv.exp_weight
  -- the primitive
  have hcont : ContinuousOn (fun a => Real.exp (v a)) (Ici 1) := fun a ha =>
    (Real.continuous_exp.continuousAt.comp (hv.d0 a ha).continuousAt).continuousWithinAt
  obtain ⟨F, hF, hFint⟩ := exists_primitive hcont
  refine ⟨fun a => s 1 + F a, _, _, _, ScaleHyp.of_weight (s := fun a => s 1 + F a) hw
    (fun a ha => (hF a ha).const_add (s 1)), fun a ha ha2 => ?_⟩
  have hN : ∀ t, 1 ≤ t → t ≤ A / 2 → Real.exp (v t) = s1 t := fun t ht ht2 => by
    rw [hveq t ht ht2]; exact Real.exp_log (h t ht (by linarith)).2.2.2.1
  have e1 : F a = ∫ t in (1 : ℝ)..a, Real.exp (v t) := hFint a ha
  have e2 : ∫ t in (1 : ℝ)..a, Real.exp (v t) = ∫ t in (1 : ℝ)..a, s1 t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le ha] at ht
    exact hN t ht.1 (ht.2.trans ha2)
  have e3 : ∫ t in (1 : ℝ)..a, s1 t = s a - s 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le ha] at ht
      exact (h t ht.1 (by linarith [ht.2])).1
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ha]
      exact fun t ht => (h t ht.1 (by linarith [ht.2])).2.1.continuousAt.continuousWithinAt
  show s 1 + F a = s a
  rw [e1, e2, e3]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.scaleHyp_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scaleHyp_extend

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.logRegOn_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms logRegOn_extend

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
