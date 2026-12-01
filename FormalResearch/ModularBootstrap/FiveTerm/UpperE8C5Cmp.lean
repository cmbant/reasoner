module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperPairTaylor

/-!
# FIVE-U package E8, part 45: comparing two scale curves at an integer (step C5.3, 1)

For a `ScaleHyp` curve the symmetric difference `s(n+1) - s(n-1)` equals `2 s'(n)` up to `(4/3) C₀ e^{C₀} s'(n)/n²`
(`scale_diff_taylor`).  Hence two scale curves whose values at `n-1, n+1` differ by `D` have derivatives at `n` differing by
`D/2 + (2/3) C₀ e^{C₀} (t'(n) + s'(n))/n²` (`scale_deriv_cmp`): this compares the taper site curve `t = κ σ̂(χ̃)` with
the Airy curve `κ s_Ai` without any analytic input.  Also constant multiples: `scaleHyp_smul`, `weightHyp_smul`. Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm

lemma scale_diff_taylor {s s1 s2 s3 : ℝ → ℝ} {C0 n : ℝ} (h : ScaleHyp s s1 s2 s3 C0) (hn : 2 ≤ n) :
    |s (n + 1) - s (n - 1) - 2 * s1 n| ≤ 4 / 3 * C0 * Real.exp C0 * s1 n / n ^ 2 := by
  have h1 := h.taylor hn (m := 1) (by rw [abs_one]; linarith)
  have h2 := h.taylor hn (m := -1) (by rw [abs_neg, abs_one]; linarith)
  simp only [abs_one, abs_neg, one_pow, mul_one, neg_sq, sub_neg_eq_add, neg_mul, one_mul] at h1 h2
  rw [← sub_eq_add_neg] at h2
  rw [abs_le] at h1 h2 ⊢
  have e : 4 * C0 * Real.exp C0 * s1 n / n ^ 2 / 6 * 2 = 4 / 3 * C0 * Real.exp C0 * s1 n / n ^ 2 := by ring
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, e]

lemma scale_deriv_cmp {s s1 s2 s3 t t1 t2 t3 : ℝ → ℝ} {C0 n D : ℝ} (hs : ScaleHyp s s1 s2 s3 C0)
    (ht : ScaleHyp t t1 t2 t3 C0) (hn : 2 ≤ n)
    (hD : |(t (n + 1) - t (n - 1)) - (s (n + 1) - s (n - 1))| ≤ D) :
    |t1 n - s1 n| ≤ D / 2 + 2 / 3 * C0 * Real.exp C0 * (t1 n + s1 n) / n ^ 2 := by
  have a := scale_diff_taylor hs hn
  have b := scale_diff_taylor ht hn
  rw [abs_le] at a b hD ⊢
  have hn2 : 0 < n ^ 2 := by positivity
  have e : 2 / 3 * C0 * Real.exp C0 * (t1 n + s1 n) / n ^ 2 =
      (4 / 3 * C0 * Real.exp C0 * t1 n / n ^ 2 + 4 / 3 * C0 * Real.exp C0 * s1 n / n ^ 2) / 2 := by ring
  rw [e]
  constructor <;> linarith only [a.1, a.2, b.1, b.2, hD.1, hD.2]

lemma scaleHyp_smul {s s1 s2 s3 : ℝ → ℝ} {C0 κ : ℝ} (h : ScaleHyp s s1 s2 s3 C0) (hκ : 0 < κ) :
    ScaleHyp (fun x => κ * s x) (fun x => κ * s1 x) (fun x => κ * s2 x) (fun x => κ * s3 x) C0 where
  c0 := h.c0
  d0 := fun a ha => (h.d0 a ha).const_mul κ
  d1 := fun a ha => (h.d1 a ha).const_mul κ
  d2 := fun a ha => (h.d2 a ha).const_mul κ
  pos := fun a ha => mul_pos hκ (h.pos a ha)
  b2 := fun a ha => by
    have := h.b2 a ha
    rw [abs_mul, abs_of_pos hκ]
    calc κ * |s2 a| ≤ κ * (C0 * s1 a / a) := mul_le_mul_of_nonneg_left this hκ.le
      _ = _ := by ring
  b3 := fun a ha => by
    have := h.b3 a ha
    rw [abs_mul, abs_of_pos hκ]
    calc κ * |s3 a| ≤ κ * (C0 * s1 a / a ^ 2) := mul_le_mul_of_nonneg_left this hκ.le
      _ = _ := by ring

lemma weightHyp_smul {w w1 w2 : ℝ → ℝ} {C0 κ : ℝ} (h : WeightHyp w w1 w2 C0) (hκ : 0 < κ) :
    WeightHyp (fun x => κ * w x) (fun x => κ * w1 x) (fun x => κ * w2 x) C0 where
  c0 := h.c0
  d0 := fun a ha => (h.d0 a ha).const_mul κ
  d1 := fun a ha => (h.d1 a ha).const_mul κ
  pos := fun a ha => mul_pos hκ (h.pos a ha)
  b1 := fun a ha => by
    have := h.b1 a ha
    rw [abs_mul, abs_of_pos hκ]
    calc κ * |w1 a| ≤ κ * (C0 * w a / a) := mul_le_mul_of_nonneg_left this hκ.le
      _ = _ := by ring
  b2 := fun a ha => by
    have := h.b2 a ha
    rw [abs_mul, abs_of_pos hκ]
    calc κ * |w2 a| ≤ κ * (C0 * w a / a ^ 2) := mul_le_mul_of_nonneg_left this hκ.le
      _ = _ := by ring

lemma abs_sub_aux {x y a D : ℝ} (hx0 : 0 ≤ x) (hy : 0 < y) (hD : 0 ≤ D) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4)
    (h : |x - y| ≤ D / 2 + a * (x + y)) : |x - y| ≤ D + 3 * a * y := by
  rw [abs_le] at h ⊢
  have hx : x ≤ 4 / 3 * ((1 + a) * y + D / 2) := by
    nlinarith only [h.2, ha, ha0, hy, hD, mul_nonneg ha0 hx0, mul_nonneg ha0 hy.le, mul_nonneg (sub_nonneg.2 ha) hx0]
  have hax : a * x ≤ a * (4 / 3 * ((1 + a) * y + D / 2)) := mul_le_mul_of_nonneg_left hx ha0
  have h1 : a * (4 / 3 * ((1 + a) * y + D / 2)) ≤ a * (4 / 3 * (5 / 4 * y + D / 2)) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [ha, hy, hD]) ha0
  have h2 : a * D ≤ D / 4 := by nlinarith only [mul_le_mul_of_nonneg_right ha hD]
  constructor
  · nlinarith only [h.1, hax, h1, h2, ha, ha0, hy, hD, mul_nonneg ha0 hD, mul_nonneg ha0 hy.le]
  · nlinarith only [h.2, hax, h1, h2, ha, ha0, hy, hD, mul_nonneg ha0 hD, mul_nonneg ha0 hy.le]

/-- **Relative comparison of two scale curves at `n`**: if `|(t(n+1)-t(n-1)) - (s(n+1)-s(n-1))| ≤ D` and
`(8/3) C₀ e^{C₀} ≤ n²`, then `|t'(n) - s'(n)| ≤ D + 2 C₀ e^{C₀} s'(n)/n²`. -/
lemma scale_ratio_cmp {s s1 s2 s3 t t1 t2 t3 : ℝ → ℝ} {C0 n D : ℝ} (hs : ScaleHyp s s1 s2 s3 C0)
    (ht : ScaleHyp t t1 t2 t3 C0) (hn : 2 ≤ n) (hnA : 8 / 3 * C0 * Real.exp C0 ≤ n ^ 2) (hD0 : 0 ≤ D)
    (hD : |(t (n + 1) - t (n - 1)) - (s (n + 1) - s (n - 1))| ≤ D) :
    |t1 n - s1 n| ≤ D + 2 * C0 * Real.exp C0 / n ^ 2 * s1 n := by
  have h := scale_deriv_cmp hs ht hn hD
  have hn2 : 0 < n ^ 2 := by positivity
  have hs1 : 0 < s1 n := hs.pos n (by linarith)
  have hA0 : 0 ≤ C0 * Real.exp C0 := mul_nonneg hs.c0 (Real.exp_pos _).le
  have e : 2 / 3 * C0 * Real.exp C0 * (t1 n + s1 n) / n ^ 2 = (2 / 3 * C0 * Real.exp C0 / n ^ 2) * (t1 n + s1 n) := by
    ring
  rw [e] at h
  have ha : 2 / 3 * C0 * Real.exp C0 / n ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ hn2]; linarith only [hnA]
  have ha0 : 0 ≤ 2 / 3 * C0 * Real.exp C0 / n ^ 2 :=
    div_nonneg (by nlinarith only [hA0]) hn2.le
  have := abs_sub_aux (ht.pos n (by linarith)).le hs1 hD0 ha0 ha h
  calc _ ≤ _ := this
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.scale_deriv_cmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scale_deriv_cmp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.scale_ratio_cmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scale_ratio_cmp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
