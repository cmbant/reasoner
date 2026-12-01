module

public import Mathlib
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7DeltaDeriv
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6LogReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Smooth

/-!
# FIVE-U package E7, part 47: cancellation in `∂_y XiDet_k` — the `sinh` side

`ddDetune_main`: for `0 < |u| ≤ 1/7`, `0 ≤ s ≤ 1/2`,
`|ddDetune s u + 2 s/(u (u² + s))| ≤ 12 s |u|/(u² + s)`.  The leading term `-2s/(u(u²+s))` is exactly matched by the
`log(1 + ε̃²/D̂²)` side (see `UpperE7XiCancel2`).  Class: proved.
-/

@[expose] public section

open Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

lemma ddDetune_neg (s u : ℝ) : ddDetune s (-u) = -ddDetune s u := by
  unfold ddDetune
  rw [Real.sinh_neg, Real.cosh_neg]
  have : (-sinh u) ^ 2 = sinh u ^ 2 := by ring
  rw [this]
  by_cases h : sinh u = 0
  · simp [h]
  · field_simp
    ring

lemma R_close {α β w s : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ w) (hβ0 : 0 ≤ β) (hβ : β ≤ w) (hw : 0 < w) (hw1 : w ≤ 1 / 49)
    (hs0 : 0 ≤ s) :
    |(1 + β) * (w + s) / ((1 + α) * (w * (1 + α) ^ 2 + s)) - 1| ≤ 4 * w := by
  have hden : w + s ≤ (1 + α) * (w * (1 + α) ^ 2 + s) := by
    have h1 : 1 ≤ 1 + α := by linarith
    nlinarith [mul_nonneg hα0 hw.le, mul_nonneg hα0 hs0, mul_nonneg (mul_nonneg hα0 hα0) hw.le,
      mul_nonneg (mul_nonneg hα0 hα0) (mul_nonneg hα0 hw.le), mul_nonneg hα0 (mul_nonneg hα0 hw.le)]
  have hdp : 0 < (1 + α) * (w * (1 + α) ^ 2 + s) := lt_of_lt_of_le (by linarith) hden
  rw [div_sub_one hdp.ne', abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
  have hnum : |(1 + β) * (w + s) - (1 + α) * (w * (1 + α) ^ 2 + s)| ≤ 4 * w * (w + s) := by
    have e : (1 + β) * (w + s) - (1 + α) * (w * (1 + α) ^ 2 + s) =
        w * (1 + β - (1 + α) ^ 3) + s * (β - α) := by ring
    rw [e, abs_le]
    have h3 : (1 + α) ^ 3 - 1 ≤ 3 * w + 3 * w ^ 2 + w ^ 3 := by
      nlinarith [mul_nonneg hα0 hα0, mul_nonneg (mul_nonneg hα0 hα0) hα0, pow_le_pow_left₀ hα0 hα 2,
        pow_le_pow_left₀ hα0 hα 3]
    have h4 : 3 * w ^ 2 + w ^ 3 ≤ w := by nlinarith [pow_pos hw 2]
    constructor <;> nlinarith [mul_nonneg hw.le hw.le, mul_nonneg hs0 hw.le, mul_nonneg hs0 hα0,
      mul_nonneg hs0 hβ0, mul_nonneg hs0 (sub_nonneg.mpr hα), mul_nonneg hs0 (sub_nonneg.mpr hβ),
      mul_nonneg hw.le (sub_nonneg.mpr h3), mul_nonneg hw.le (sub_nonneg.mpr h4),
      mul_nonneg hw.le hβ0, mul_nonneg hw.le hα0]
  calc _ ≤ 4 * w * (w + s) := hnum
    _ ≤ 4 * w * ((1 + α) * (w * (1 + α) ^ 2 + s)) := by gcongr

lemma ddDetune_main_pos {s u : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) (hu0 : 0 < u) (hu : u ≤ 1 / 7) :
    |ddDetune s u + 2 * s / (u * (u ^ 2 + s))| ≤ 12 * s * u / (u ^ 2 + s) := by
  have hsh : u ≤ sinh u := Real.self_le_sinh_iff.mpr hu0.le
  have hsc : sinh u ≤ u * cosh u := UpperE6.sinh_le_mul_cosh hu0.le
  have hcc : cosh u ≤ 1 + u ^ 2 := UpperE6.cosh_le_one_add_sq hu0.le (by linarith)
  have hc1 : 1 ≤ cosh u := Real.one_le_cosh u
  set α := sinh u / u - 1 with hα
  set β := cosh u - 1 with hβ
  have hsu : sinh u = u * (1 + α) := by rw [hα]; field_simp; ring
  have hα0 : 0 ≤ α := by
    rw [hα, sub_nonneg, le_div_iff₀ hu0]; linarith
  have hαw : α ≤ u ^ 2 := by
    have : sinh u ≤ u * (1 + u ^ 2) := hsc.trans (by gcongr)
    rw [hα, sub_le_iff_le_add, div_le_iff₀ hu0]; nlinarith
  have hβ0 : 0 ≤ β := by linarith
  have hβw : β ≤ u ^ 2 := by linarith
  have hw : 0 < u ^ 2 := by positivity
  have hw1 : u ^ 2 ≤ 1 / 49 := by nlinarith
  have hR := R_close hα0 hαw hβ0 hβw hw hw1 hs0
  have hcu : cosh u = 1 + β := by rw [hβ]; ring
  have hden : 0 < u ^ 2 + s := by positivity
  have h1α : 0 < 1 + α := by linarith
  have hden2 : 0 < u ^ 2 * (1 + α) ^ 2 + s := by positivity
  have hA : cosh u / (sinh u * (sinh u ^ 2 + s)) =
      ((1 + β) * (u ^ 2 + s) / ((1 + α) * (u ^ 2 * (1 + α) ^ 2 + s))) / (u * (u ^ 2 + s)) := by
    rw [hcu, hsu]; field_simp
  have hB : |sinh u / (cosh u * (cosh u ^ 2 - s))| ≤ 2 * u := by
    have hcs : 1 / 2 ≤ cosh u ^ 2 - s := by nlinarith
    rw [abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have : sinh u ≤ u * cosh u := hsc
    nlinarith [mul_pos hu0 (by linarith : (0:ℝ) < cosh u), mul_nonneg hu0.le (sub_nonneg.mpr hcs)]
  have e : ddDetune s u + 2 * s / (u * (u ^ 2 + s)) =
      -2 * s * (((1 + β) * (u ^ 2 + s) / ((1 + α) * (u ^ 2 * (1 + α) ^ 2 + s)) - 1) / (u * (u ^ 2 + s))) +
      -2 * s * (sinh u / (cosh u * (cosh u ^ 2 - s))) := by
    unfold ddDetune
    rw [hA]; field_simp; ring
  rw [e]
  have hq : |((1 + β) * (u ^ 2 + s) / ((1 + α) * (u ^ 2 * (1 + α) ^ 2 + s)) - 1) / (u * (u ^ 2 + s))| ≤
      4 * u ^ 2 / (u * (u ^ 2 + s)) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < u * (u ^ 2 + s))]
    exact div_le_div_of_nonneg_right hR (by positivity)
  have hs2 : |-2 * s| = 2 * s := by rw [abs_of_nonpos (by linarith)]; ring
  have t1 : |-2 * s * (((1 + β) * (u ^ 2 + s) / ((1 + α) * (u ^ 2 * (1 + α) ^ 2 + s)) - 1) / (u * (u ^ 2 + s)))| ≤
      8 * s * u / (u ^ 2 + s) := by
    rw [abs_mul, hs2]
    calc 2 * s * _ ≤ 2 * s * (4 * u ^ 2 / (u * (u ^ 2 + s))) := by gcongr
      _ = 8 * s * u / (u ^ 2 + s) := by field_simp; ring
  have t2 : |-2 * s * (sinh u / (cosh u * (cosh u ^ 2 - s)))| ≤ 4 * s * u / (u ^ 2 + s) := by
    rw [abs_mul, hs2]
    have : 2 * s * |sinh u / (cosh u * (cosh u ^ 2 - s))| ≤ 2 * s * (2 * u) := by gcongr
    refine this.trans ?_
    rw [le_div_iff₀ hden]
    have : u ^ 2 + s ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hs0 hu0.le]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 8 * s * u / (u ^ 2 + s) + 4 * s * u / (u ^ 2 + s) := add_le_add t1 t2
    _ = 12 * s * u / (u ^ 2 + s) := by ring

lemma ddDetune_main {s u : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) (hu0 : u ≠ 0) (hu : |u| ≤ 1 / 7) :
    |ddDetune s u + 2 * s / (u * (u ^ 2 + s))| ≤ 12 * s * |u| / (u ^ 2 + s) := by
  rcases lt_or_gt_of_ne hu0 with h | h
  · have := ddDetune_main_pos hs0 hs (neg_pos.mpr h) (by rwa [abs_of_neg h] at hu)
    rw [ddDetune_neg] at this
    have e : -ddDetune s u + 2 * s / (-u * ((-u) ^ 2 + s)) = -(ddDetune s u + 2 * s / (u * (u ^ 2 + s))) := by
      have : (-u) ^ 2 = u ^ 2 := by ring
      rw [this]
      have : u * (u ^ 2 + s) ≠ 0 := by
        have : 0 < u ^ 2 + s := by positivity
        exact mul_ne_zero hu0 this.ne'
      field_simp
      ring
    rw [e, abs_neg] at this
    rw [abs_of_neg h]
    simpa [neg_sq] using this
  · rw [abs_of_pos h] at hu ⊢
    exact ddDetune_main_pos hs0 hs h hu

/-- Perturbation of the reduced `log(1+ε̃²/D̂²)` derivative: `D̂ = T₀ d (1+θ)`, `T = T₀ (1+φ)`. -/
lemma P_close {d e θ φ : ℝ} (hd : d ≠ 0) (hθ : |θ| ≤ 1 / 2) (hφ : |φ| ≤ 1 / 2) :
    |2 * e ^ 2 * (1 + φ) / (d * (1 + θ) * (d ^ 2 * (1 + θ) ^ 2 + e ^ 2)) - 2 * e ^ 2 / (d * (d ^ 2 + e ^ 2))| ≤
      2 * e ^ 2 / |d| * (48 * (|φ| + |θ|) / (d ^ 2 + e ^ 2)) := by
  have hθ' := abs_le.mp hθ
  have hφ' := abs_le.mp hφ
  have hq : 0 < d ^ 2 + e ^ 2 := by positivity
  have h1 : 0 < 1 + θ := by linarith
  have hd2 : 0 < d ^ 2 := by positivity
  have hden1 : (d ^ 2 + e ^ 2) / 8 ≤ (1 + θ) * (d ^ 2 * (1 + θ) ^ 2 + e ^ 2) := by
    have a1 : (1 + θ) ^ 2 ≥ 1 / 4 := by nlinarith
    have a2 : d ^ 2 * (1 + θ) ^ 2 + e ^ 2 ≥ (d ^ 2 + e ^ 2) / 4 := by nlinarith [sq_nonneg e]
    nlinarith
  have hden : 0 < (1 + θ) * (d ^ 2 * (1 + θ) ^ 2 + e ^ 2) := lt_of_lt_of_le (by positivity) hden1
  have key : 2 * e ^ 2 * (1 + φ) / (d * (1 + θ) * (d ^ 2 * (1 + θ) ^ 2 + e ^ 2)) -
      2 * e ^ 2 / (d * (d ^ 2 + e ^ 2)) =
      2 * e ^ 2 / d * (((1 + φ) * (d ^ 2 + e ^ 2) - (1 + θ) * (d ^ 2 * (1 + θ) ^ 2 + e ^ 2)) /
        ((1 + θ) * (d ^ 2 * (1 + θ) ^ 2 + e ^ 2) * (d ^ 2 + e ^ 2))) := by
    field_simp
  rw [key, abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * e ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_div, abs_of_pos (mul_pos hden hq), div_le_div_iff₀ (mul_pos hden hq) hq]
  have hnum : |(1 + φ) * (d ^ 2 + e ^ 2) - (1 + θ) * (d ^ 2 * (1 + θ) ^ 2 + e ^ 2)| ≤
      (d ^ 2 + e ^ 2) * (2 * |φ| + 6 * |θ|) := by
    have e1 : (1 + φ) * (d ^ 2 + e ^ 2) - (1 + θ) * (d ^ 2 * (1 + θ) ^ 2 + e ^ 2) =
        d ^ 2 * (φ - (3 * θ + 3 * θ ^ 2 + θ ^ 3)) + e ^ 2 * (φ - θ) := by ring
    rw [e1]
    have c1 : |3 * θ + 3 * θ ^ 2 + θ ^ 3| ≤ 5 * |θ| := by
      have : |3 * θ + 3 * θ ^ 2 + θ ^ 3| = |θ| * |3 + 3 * θ + θ ^ 2| := by
        rw [← abs_mul]; ring_nf
      rw [this]
      have : |3 + 3 * θ + θ ^ 2| ≤ 5 := by
        rw [abs_le]; constructor <;> nlinarith
      nlinarith [abs_nonneg θ]
    have c2 : |φ - (3 * θ + 3 * θ ^ 2 + θ ^ 3)| ≤ 2 * |φ| + 6 * |θ| := by
      have := abs_sub (φ) (3 * θ + 3 * θ ^ 2 + θ ^ 3)
      nlinarith [abs_nonneg φ, abs_nonneg θ]
    have c3 : |φ - θ| ≤ 2 * |φ| + 6 * |θ| := by
      have := abs_sub φ θ
      nlinarith [abs_nonneg φ, abs_nonneg θ]
    calc _ ≤ |d ^ 2 * (φ - (3 * θ + 3 * θ ^ 2 + θ ^ 3))| + |e ^ 2 * (φ - θ)| := abs_add_le _ _
      _ = d ^ 2 * |φ - (3 * θ + 3 * θ ^ 2 + θ ^ 3)| + e ^ 2 * |φ - θ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg d), abs_of_nonneg (sq_nonneg e)]
      _ ≤ d ^ 2 * (2 * |φ| + 6 * |θ|) + e ^ 2 * (2 * |φ| + 6 * |θ|) := by gcongr
      _ = _ := by ring
  have hp : 2 * |φ| + 6 * |θ| ≤ 6 * (|φ| + |θ|) := by linarith [abs_nonneg φ]
  have hp0 : 0 ≤ |φ| + |θ| := by positivity
  calc _ ≤ (d ^ 2 + e ^ 2) * (2 * |φ| + 6 * |θ|) * (d ^ 2 + e ^ 2) := by gcongr
    _ ≤ (d ^ 2 + e ^ 2) * (6 * (|φ| + |θ|)) * (d ^ 2 + e ^ 2) := by gcongr
    _ = 48 * (|φ| + |θ|) * ((d ^ 2 + e ^ 2) / 8 * (d ^ 2 + e ^ 2)) := by ring
    _ ≤ _ := by gcongr

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
