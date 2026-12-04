module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6LogReg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum

/-!
# FIVE-U package E8, part 65: the height `η² = arcosh²(1 + X)/(4π²)` is 1/(2π²)-Lipschitz in `X = cosh(2πη) - 1`

`arcosh_sq_lip`: for `X, Y > 0`, `|arcosh²(1+X) - arcosh²(1+Y)| ≤ 2 |X - Y|` (the derivative is `2 t/sinh t ≤ 2`, `t = arcosh(1+X)`).
`eta_sq_eq`: for `X = coshm1 P c k > 0`, `η_k² = arcosh²(1+X)/(4π²)`.  Hence an ADDITIVE closeness of two heights `coshm1`
gives an ADDITIVE closeness of the squared widths, with no lower bound on the heights: this is what the width weight of the comb needs.
`arcosh_sq_ge`: `arcosh²(1+X) ≥ 2X/(1+X)` (a crude lower bound used only for ratios).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE6

/-- `d/dX arcosh²(1+X) = 2 t/sinh t ∈ (0, 2]` on `X > 0`. -/
lemma arcosh_sq_lip {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.arcosh (1 + x) ^ 2 - Real.arcosh (1 + y) ^ 2| ≤ 2 * |x - y| := by
  have hd : ∀ z ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun z : ℝ => Real.arcosh (1 + z) ^ 2)
      (2 * Real.arcosh (1 + z) * (√((1 + z) ^ 2 - 1))⁻¹) (Ioi 0) z := fun z hz => by
    have hi : (1 + z) ∈ Ioi (1 : ℝ) := by simp only [mem_Ioi]; linarith [mem_Ioi.mp hz]
    have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 z := (hasDerivAt_id z).const_add 1
    have h2 := ((Real.hasDerivAt_arcosh hi).comp z h1).pow 2
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    simp only [Nat.cast_ofNat, Function.comp]
    ring
  have hb : ∀ z ∈ Ioi (0 : ℝ), ‖2 * Real.arcosh (1 + z) * (√((1 + z) ^ 2 - 1))⁻¹‖ ≤ 2 := fun z hz => by
    have hz0 : 0 < z := mem_Ioi.mp hz
    have hS : 0 < √((1 + z) ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith only [hz0])
    have ht : 0 < Real.arcosh (1 + z) := Real.arcosh_pos (by linarith)
    have hle : Real.arcosh (1 + z) ≤ √((1 + z) ^ 2 - 1) := by
      have := Real.self_le_sinh_iff.mpr ht.le
      rwa [Real.sinh_arcosh (by linarith)] at this
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : Real.arcosh (1 + z) * (√((1 + z) ^ 2 - 1))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hS]; exact hle
    linarith only [this]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Ioi 0) (mem_Ioi.mpr hy) (mem_Ioi.mpr hx)
  simpa only [Real.norm_eq_abs] using this

lemma etaOf_sq_eq (D : OuterStrip.UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ)
    (h : 0 < OuterStrip.coshm1Of D P c k) :
    OuterStrip.etaOf D P c k ^ 2 = Real.arcosh (1 + OuterStrip.coshm1Of D P c k) ^ 2 / (4 * π ^ 2) := by
  unfold OuterStrip.etaOf etaOfCoshm1
  rw [max_eq_left h.le, div_pow, mul_pow]
  ring

lemma eta_sq_eq (P : UpperParams) (c : ℝ) (k : ℕ) (h : 0 < coshm1 P c k) :
    eta P c k ^ 2 = Real.arcosh (1 + coshm1 P c k) ^ 2 / (4 * π ^ 2) := by
  unfold eta etaOfCoshm1
  rw [max_eq_left h.le, div_pow, mul_pow]
  ring

/-- `arcosh²(1+X) ≥ 2X/(1+X)`. -/
lemma arcosh_sq_ge {x : ℝ} (hx : 0 < x) : 2 * x / (1 + x) ≤ Real.arcosh (1 + x) ^ 2 := by
  set t := Real.arcosh (1 + x) with ht
  have ht0 : 0 < t := Real.arcosh_pos (by linarith)
  have hc : Real.cosh t = 1 + x := Real.cosh_arcosh (by linarith)
  have h1 := two_cosh_sub_two_le ht0.le
  have h2 := sinh_le_mul_cosh ht0.le
  rw [hc] at h1 h2
  have hs : 0 ≤ Real.sinh t := (Real.sinh_pos_iff.mpr ht0).le
  rw [div_le_iff₀ (by linarith)]
  nlinarith only [h1, h2, hs, ht0, mul_le_mul_of_nonneg_left h2 ht0.le]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
