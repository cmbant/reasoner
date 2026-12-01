module

public import Mathlib

/-!
# FIVE-U assembly A4: a half-cell lower bound for a concave solution of `f'' = -t f` (abstract)

`half_lower`: let `f ≥ 0` on `[0, L]` with `f(0) = f(L) = 0`, `f'(0) = s ≥ 0`, `-T f ≤ f'' ≤ 0` on `[0, L]`, `T ≥ 0`, and
`h > 0` with `T h² ≤ 1`.  Then `(s/4) min(t, h) ≤ f(t)` for `0 ≤ t ≤ L/2`.
(`f' ≤ s` by concavity, hence `f ≤ s t`; then `f'' ≥ -T s t` gives `f' ≥ s - T s t²/2 ≥ s/2` up to `h`; beyond, the chord to the
far zero.)  It is used for `f = ε Ai(-·)` between consecutive zeros, see `UpperA4AiryCell`.

Class: proved.
-/

@[expose] public section

open Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4AiryHalf

/-- Derivative nonnegative on `[a, b]` gives monotone. -/
lemma mono_of_hasDeriv {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) {a b : ℝ}
    (h : ∀ t ∈ Icc a b, 0 ≤ g' t) : MonotoneOn g (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun t _ => (hg t).continuousAt.continuousWithinAt)
    (fun t _ => (hg t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
  rw [(hg t).deriv]
  exact h t (interior_subset ht)

theorem half_lower {f f' f'' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    {s T L h : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T) (hL : 0 < L) (hh : 0 < h) (hTh : T * h ^ 2 ≤ 1)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = s) (hfL : f L = 0)
    (hnn : ∀ t ∈ Icc 0 L, 0 ≤ f t) (hle : ∀ t ∈ Icc 0 L, f'' t ≤ 0)
    (hge : ∀ t ∈ Icc 0 L, -T * f t ≤ f'' t) :
    ∀ t ∈ Icc 0 (L / 2), s / 4 * min t h ≤ f t := by
  -- Step A: f' ≤ s
  have hA : ∀ t ∈ Icc 0 L, f' t ≤ s := by
    have hm := mono_of_hasDeriv (g := fun t => -f' t) (g' := fun t => -f'' t)
      (fun t => (hf' t).neg) (a := 0) (b := L) (fun t ht => by have := hle t ht; linarith)
    intro t ht
    have := hm (left_mem_Icc.2 hL.le) ht ht.1
    simp only [hf'0] at this
    linarith
  -- Step B: f ≤ s t
  have hB : ∀ t ∈ Icc 0 L, f t ≤ s * t := by
    have hm := mono_of_hasDeriv (g := fun t => s * t - f t) (g' := fun t => s - f' t)
      (fun t => ((hasDerivAt_id t).const_mul s |>.sub (hf t)).congr_deriv (by simp)) (a := 0) (b := L)
      (fun t ht => by have := hA t ht; linarith)
    intro t ht
    have := hm (left_mem_Icc.2 hL.le) ht ht.1
    simp only [hf0] at this
    linarith
  -- Step C: f' ≥ s - T s t² / 2
  have hC : ∀ t ∈ Icc 0 L, s - T * s * t ^ 2 / 2 ≤ f' t := by
    have hm := mono_of_hasDeriv (g := fun t => f' t - s + T * s * t ^ 2 / 2) (g' := fun t => f'' t + T * s * t)
      (fun t => by
        have h1 := ((hasDerivAt_pow 2 t).const_mul (T * s)).div_const 2
        have := ((hf' t).sub_const s).add h1
        refine this.congr_deriv ?_
        simp; ring) (a := 0) (b := L)
      (fun t ht => by
        have h1 := hge t ht; have h2 := hB t ht
        have : T * f t ≤ T * (s * t) := mul_le_mul_of_nonneg_left h2 hT
        nlinarith)
    intro t ht
    have := hm (left_mem_Icc.2 hL.le) ht ht.1
    simp only [hf'0] at this
    linarith
  -- Step D: f t ≥ s t / 2 for t ≤ min h L
  have hD : ∀ t0, 0 ≤ t0 → t0 ≤ h → t0 ≤ L → s / 2 * t0 ≤ f t0 := by
    intro t0 h0 hth htL
    have hm := mono_of_hasDeriv (g := fun t => f t - s / 2 * t) (g' := fun t => f' t - s / 2)
      (fun t => ((hf t).sub ((hasDerivAt_id t).const_mul (s / 2))).congr_deriv (by simp)) (a := 0) (b := t0)
      (fun t ht => by
        have htL' : t ∈ Icc 0 L := ⟨ht.1, ht.2.trans htL⟩
        have h1 := hC t htL'
        have h2 : T * t ^ 2 ≤ 1 := by
          have : t ^ 2 ≤ h ^ 2 := by nlinarith [ht.1, ht.2]
          nlinarith [mul_le_mul_of_nonneg_left this hT]
        have : T * s * t ^ 2 = s * (T * t ^ 2) := by ring
        nlinarith [mul_le_mul_of_nonneg_left h2 hs])
    have := hm (left_mem_Icc.2 h0) (right_mem_Icc.2 h0) h0
    simp only [hf0] at this
    linarith
  -- Step E: concavity
  have hconc : ConcaveOn ℝ (Icc 0 L) f := by
    have hd : deriv f = f' := funext fun t => (hf t).deriv
    have hd2 : deriv f' = f'' := funext fun t => (hf' t).deriv
    refine concaveOn_of_deriv2_nonpos' (convex_Icc 0 L)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt) ?_ ?_
    · rw [hd]; exact fun t _ => (hf' t).differentiableAt.differentiableWithinAt
    · intro t ht
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, hd, hd2]
      exact hle t ht
  intro t ht
  rcases le_or_gt t h with hth | hth
  · rw [min_eq_left hth]
    have := hD t ht.1 hth (by linarith [ht.2])
    nlinarith [ht.1]
  · rw [min_eq_right hth.le]
    have hhL : h < L / 2 := lt_of_lt_of_le hth ht.2
    have hfh := hD h hh.le le_rfl (by linarith)
    have hfh0 := hnn h ⟨hh.le, by linarith⟩
    -- chord
    have hLh : 0 < L - h := by linarith
    have hx : h ∈ Icc 0 L := ⟨hh.le, by linarith⟩
    have hy : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
    have ha : 0 ≤ (L - t) / (L - h) := div_nonneg (by linarith [ht.2]) hLh.le
    have hb : 0 ≤ (t - h) / (L - h) := div_nonneg (by linarith) hLh.le
    have hab : (L - t) / (L - h) + (t - h) / (L - h) = 1 := by field_simp; ring
    have hc := hconc.2 hx hy ha hb hab
    have hpt : (L - t) / (L - h) * h + (t - h) / (L - h) * L = t := by field_simp; ring
    simp only [smul_eq_mul, hpt, hfL, mul_zero, add_zero] at hc
    have hq : 1 / 2 ≤ (L - t) / (L - h) := by
      rw [div_eq_mul_inv, ← div_eq_mul_inv, le_div_iff₀ hLh]; linarith [ht.2]
    calc s / 4 * h = (1 / 2) * (s / 2 * h) := by ring
      _ ≤ (1 / 2) * f h := by nlinarith
      _ ≤ (L - t) / (L - h) * f h := mul_le_mul_of_nonneg_right hq hfh0
      _ ≤ f t := hc

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4AiryHalf
