module

public import FormalResearch.ModularBootstrap.Upper.Hankel.EdgeRepresentation
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates

/-!
# FIVE-U package E9, part 3: the Hankel representation on a lowered edge

`SD_H` with `E_+` lowered to `Im b = η ∈ (0, 1/2]` (TeX, proof of C14, first bullet):
`ĥ(c' x²/3) = (2π c'/3) ∫_ℝ h(v + iη) H_0^{(1)}(k (v+iη)) (v+iη) dv`, `k = 4π c' x/3`, and the bound
`|ĥ| ≤ (2π c'/3) K √(2/π) k^{-1/2} (1 + 2/a) e^{-kη} ∫ e^{-(a/2)|v|}` when `|h(v + iη)| ≤ K e^{-a|v|}`.
Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Hankel

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE9

/-- `SD_H` on the line `Im b = η`. -/
theorem edgeHankel_lowered {h : ℂ → ℂ} {a C : ℝ} (ha : 0 < a) (hh : EdgeHankelHyp h a C)
    {c x η : ℝ} (hc : 0 < c) (hx : 0 < x) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    edgeHankel c h (c * x ^ 2 / 3) =
      (2 * π * c / 3 : ℂ) * ∫ v : ℝ, h ((v : ℂ) + (η : ℂ) * I) *
        hankel0 (((4 * π * c * x / 3 : ℝ) : ℂ) * ((v : ℂ) + (η : ℂ) * I)) * ((v : ℂ) + (η : ℂ) * I) := by
  have hk : 0 < 4 * π * c * x / 3 := by positivity
  have h1 := edge_hankel_representation ha hh hc hx
  have h2 : ∀ v : ℝ, h ((v : ℂ) + I / 2) *
        hankel0 (((4 * π * c * x / 3 : ℝ) : ℂ) * ((v : ℂ) + I / 2)) * ((v : ℂ) + I / 2) =
      edgeIntegrand h (4 * π * c * x / 3) ((v : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) := by
    intro v
    unfold edgeIntegrand
    have : ((v : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) = (v : ℂ) + I / 2 := by push_cast; ring
    rw [this]
  simp only [h2] at h1
  rw [h1, integral_edge_eq_line ha hh hk hη0 hη1]
  rfl

/-- The pointwise bound of the integrand on `0 < Im b ≤ 1/2` from a decaying bound on `h`, keeping `e^{-k Im b}`. -/
theorem norm_edgeIntegrand_le_decay {h : ℂ → ℂ} {a K k : ℝ} (ha : 0 < a) (hk : 0 < k) (hK : 0 ≤ K)
    {b : ℂ} (hb0 : 0 < b.im) (hb1 : b.im ≤ 1 / 2) (hdec : ‖h b‖ ≤ K * Real.exp (-a * |b.re|)) :
    ‖edgeIntegrand h k b‖ ≤
      K * √(2 / π) * k ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * b.im)) *
        ((1 + 2 / a) * Real.exp (-(a / 2) * |b.re|)) := by
  have hb : b ≠ 0 := by intro h; rw [h] at hb0; simp at hb0
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hkb : (k : ℂ) * b ∈ {z : ℂ | 0 < z.im} := by
    show 0 < ((k : ℂ) * b).im
    rw [Complex.im_ofReal_mul]; positivity
  have hH := norm_hankel0_le (z := (k : ℂ) * b) hkb
  have hn : ‖(k : ℂ) * b‖ = k * ‖b‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
  rw [hn] at hH
  have him : ((k : ℂ) * b).im = k * b.im := Complex.im_ofReal_mul k b
  rw [him] at hH
  unfold edgeIntegrand
  rw [norm_mul, norm_mul]
  have hnb : ‖b‖ ≤ |b.re| + 1 / 2 := by
    have := Complex.norm_le_abs_re_add_abs_im b
    rw [abs_of_pos hb0] at this
    linarith
  have hsq : ‖b‖ ^ (1 / 2 : ℝ) ≤ 1 + |b.re| := by
    refine (Real.rpow_le_rpow hbn.le hnb (by norm_num)).trans ?_
    have := rpow_half_le (y := |b.re| + 1 / 2) (by positivity)
    linarith [abs_nonneg b.re]
  have hkb' : (k * ‖b‖) ^ (-(1 / 2 : ℝ)) * ‖b‖ = k ^ (-(1 / 2 : ℝ)) * ‖b‖ ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow hk.le hbn.le]
    have : ‖b‖ ^ (1 / 2 : ℝ) = ‖b‖ ^ (-(1 / 2 : ℝ)) * ‖b‖ := by
      rw [← Real.rpow_add_one hbn.ne']; norm_num
    rw [this]; ring
  have hk12 : 0 < k ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hk _
  have hs2 : 0 ≤ √(2 / π) := Real.sqrt_nonneg _
  have hex : 0 ≤ Real.exp (-(k * b.im)) := (Real.exp_pos _).le
  calc ‖h b‖ * ‖hankel0 ((k : ℂ) * b)‖ * ‖b‖
      ≤ (K * Real.exp (-a * |b.re|)) * (√(2 / π) * (k * ‖b‖) ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * b.im))) * ‖b‖ := by
        gcongr
    _ = K * √(2 / π) * Real.exp (-(k * b.im)) * Real.exp (-a * |b.re|) *
          ((k * ‖b‖) ^ (-(1 / 2 : ℝ)) * ‖b‖) := by ring
    _ = K * √(2 / π) * k ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * b.im)) *
          (Real.exp (-a * |b.re|) * ‖b‖ ^ (1 / 2 : ℝ)) := by
        rw [hkb']; ring
    _ ≤ K * √(2 / π) * k ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * b.im)) *
          (Real.exp (-a * |b.re|) * (1 + |b.re|)) := by
        gcongr
    _ ≤ K * √(2 / π) * k ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * b.im)) *
          ((1 + 2 / a) * Real.exp (-(a / 2) * |b.re|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact one_add_mul_exp_le ha _ (abs_nonneg _)

/-- **The lowered-edge bound**: if `|h(v + iη)| ≤ K e^{-a|v|}` (`0 < η ≤ 1/2`, `EdgeHankelHyp h a C`), then
`‖ĥ(c' x²/3)‖ ≤ (2π c'/3) K √(2/π) k^{-1/2} (1 + 2/a) e^{-kη} ∫ e^{-(a/2)|v|} dv`. -/
theorem norm_edgeHankel_lowered_le {h : ℂ → ℂ} {a C K : ℝ} (ha : 0 < a) (hh : EdgeHankelHyp h a C)
    {c x η : ℝ} (hc : 0 < c) (hx : 0 < x) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hK : 0 ≤ K)
    (hdec : ∀ v : ℝ, ‖h ((v : ℂ) + (η : ℂ) * I)‖ ≤ K * Real.exp (-a * |v|)) :
    ‖edgeHankel c h (c * x ^ 2 / 3)‖ ≤
      (2 * π * c / 3) * (K * √(2 / π) * (4 * π * c * x / 3) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((4 * π * c * x / 3) * η)) * ((1 + 2 / a) * ∫ v : ℝ, Real.exp (-(a / 2) * |v|))) := by
  have hk : 0 < 4 * π * c * x / 3 := by positivity
  rw [edgeHankel_lowered ha hh hc hx hη0 hη1, norm_mul]
  have hpre : ‖(2 * π * c / 3 : ℂ)‖ = 2 * π * c / 3 := by
    rw [show (2 * π * c / 3 : ℂ) = ((2 * π * c / 3 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hpre]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set B : ℝ := K * √(2 / π) * (4 * π * c * x / 3) ^ (-(1 / 2 : ℝ)) * Real.exp (-((4 * π * c * x / 3) * η)) with hB
  have hbd : ∀ v : ℝ, ‖h ((v : ℂ) + (η : ℂ) * I) * hankel0 (((4 * π * c * x / 3 : ℝ) : ℂ) *
        ((v : ℂ) + (η : ℂ) * I)) * ((v : ℂ) + (η : ℂ) * I)‖ ≤ B * ((1 + 2 / a) * Real.exp (-(a / 2) * |v|)) := by
    intro v
    have := norm_edgeIntegrand_le_decay (h := h) (a := a) (K := K) (k := 4 * π * c * x / 3) ha hk hK
      (b := (v : ℂ) + (η : ℂ) * I) (by simpa using hη0) (by simpa using hη1)
      (by simpa using hdec v)
    simpa [edgeIntegrand, hB] using this
  have hint : Integrable fun v : ℝ => B * ((1 + 2 / a) * Real.exp (-(a / 2) * |v|)) :=
    ((integrable_exp_neg_abs (c := a / 2) (by positivity)).const_mul (1 + 2 / a)).const_mul B
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall hbd)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_const_mul]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE9.norm_edgeHankel_lowered_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_edgeHankel_lowered_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE9
