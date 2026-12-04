module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3AmpSlit

/-!
# Decay of the amplitude along the edge (`E3`, `cts:SDV-upper`)

`‖smoothAmp F k b‖ ≤ K₀ e^{B} e^{-2π|Re b|}` on `|Im b - 1/2| < 1/16` (`‖F‖ ≤ B` there, `k > 0`), where the growth
`‖b^{1/2}‖ ≤ (1 + |Re b|)^{1/2}` cancels the `(1 + |Re b|)^{-1/2}` of `‖R4cStrip‖`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Hankel
  FormalResearch.ModularBootstrap.Upper.Design

theorem norm_smoothAmp_le : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {F : ℂ → ℂ} {B k : ℝ}, 0 < k →
    (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 → ‖F b‖ ≤ B) →
    ∀ b ∈ bandUpper (1 / 16), ‖smoothAmp F k b‖ ≤ K₀ * Real.exp B * Real.exp (-(2 * π * |b.re|)) := by
  obtain ⟨c1, C1, hc1, h1⟩ := norm_one_add_zetaD_sq_sq_bounds
  obtain ⟨c2, C2, hc2, h2⟩ := norm_R4cStrip_bounds
  obtain ⟨M, hM, h3⟩ := abs_re_logGhatRefl_le
  have hC1 : 0 < C1 := by
    have h := h1 (Complex.I / 2) (by change |(Complex.I / 2).im - 1 / 2| < 1 / 16; simp)
    simp only [Complex.div_ofNat_re, Complex.I_re, zero_div, abs_zero, mul_zero, neg_zero, Real.exp_zero,
      mul_one] at h
    linarith [h.1, h.2, show 0 < c1 from by positivity]
  set K₀ : ℝ := C1 / (c2 * Real.exp (-M)) * Real.exp (3 / 2 * (15 + π)) with hK₀
  have hK₀pos : 0 < K₀ := by positivity
  refine ⟨K₀, hK₀pos, fun {F B k} hk hF b hb => ?_⟩
  have hb16 : |b.im - 1 / 2| < 1 / 16 := hb
  have hb4 : |b.im - 1 / 2| < 1 / 4 := lt_trans hb16 (by norm_num)
  have hb32 : b ∈ bandUpper (3 / 32) := by
    change |b.im - 1 / 2| < 3 / 32; exact lt_trans hb16 (by norm_num)
  have him : 7 / 16 < b.im := by linarith [(abs_lt.mp hb16).1]
  have himup : b.im < 9 / 16 := by linarith [(abs_lt.mp hb16).2]
  -- factors
  have hE : ‖(1 + zetaD b ^ 2) ^ 2‖ ≤ C1 * Real.exp (-(2 * π * |b.re|)) := (h1 b hb).2
  have hR : c2 * (1 + |b.re|) ^ (1 / 2 : ℝ) ≤ ‖R4cStrip b‖ := (h2 b hb).1
  have hL : Real.exp (-M) ≤ ‖Complex.exp (logGhatRefl b)‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (h3 b hb32)).1])
  have hφ : ‖Complex.exp (-((3 / 2 : ℂ) * phiY xiStar b))‖ ≤ Real.exp (3 / 2 * (15 + π)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have := (Complex.re_le_norm (-((3 / 2 : ℂ) * phiY xiStar b)))
    have h4 := norm_phiY_le (y := xiStar) hb4
    rw [norm_neg, norm_mul] at this
    simp only [Complex.norm_div, Complex.norm_ofNat] at this
    nlinarith [norm_nonneg (phiY xiStar b)]
  have hF' : ‖Complex.exp (F b)‖ ≤ Real.exp B := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hF b hb16.le))
  have hsq : ‖b ^ (1 / 2 : ℂ)‖ ≤ (1 + |b.re|) ^ (1 / 2 : ℝ) := by
    have e : (b ^ (1 / 2 : ℂ)) = b ^ (((1 / 2 : ℝ)) : ℂ) := by push_cast; rfl
    rw [e, norm_cpow_real]
    apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
    have h5 : ‖b‖ ≤ |b.re| + |b.im| := by
      calc ‖b‖ ≤ ‖(b.re : ℂ)‖ + ‖(b.im : ℂ) * Complex.I‖ := by
            have : b = (b.re : ℂ) + (b.im : ℂ) * Complex.I := (Complex.re_add_im b).symm
            conv_lhs => rw [this]
            exact norm_add_le _ _
        _ = |b.re| + |b.im| := by simp
    have : |b.im| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hε : ‖ampF4 k b‖ ≤ 1 := by
    unfold ampF4
    exact norm_one_add_hankelEps_le (by rw [Complex.im_ofReal_mul]; positivity)
  -- assemble
  have hrpos : 0 < (1 + |b.re|) ^ (1 / 2 : ℝ) := by positivity
  have hRpos : 0 < ‖R4cStrip b‖ := lt_of_lt_of_le (by positivity) hR
  have hLpos : 0 < ‖Complex.exp (logGhatRefl b)‖ := lt_of_lt_of_le (Real.exp_pos _) hL
  have hEhat : ‖Ehat b‖ ≤ C1 * Real.exp (-(2 * π * |b.re|)) /
      (c2 * (1 + |b.re|) ^ (1 / 2 : ℝ) * Real.exp (-M)) := by
    unfold Ehat
    rw [norm_div, norm_mul]
    exact div_le_div₀ (by positivity) hE (by positivity) (mul_le_mul hR hL (Real.exp_pos _).le hRpos.le)
  have hsm : smoothAmp F k b = Ehat b * Complex.exp (-((3 / 2 : ℂ) * phiY xiStar b)) *
      Complex.exp (F b) * b ^ (1 / 2 : ℂ) * ampF4 k b := by
    unfold smoothAmp ampFix Ehat ampF4; ring
  rw [hsm]
  simp only [norm_mul]
  have hEnn : 0 ≤ ‖Ehat b‖ := norm_nonneg _
  calc ‖Ehat b‖ * ‖Complex.exp (-((3 / 2 : ℂ) * phiY xiStar b))‖ * ‖Complex.exp (F b)‖ *
        ‖b ^ (1 / 2 : ℂ)‖ * ‖ampF4 k b‖
      ≤ (C1 * Real.exp (-(2 * π * |b.re|)) / (c2 * (1 + |b.re|) ^ (1 / 2 : ℝ) * Real.exp (-M))) *
        Real.exp (3 / 2 * (15 + π)) * Real.exp B * (1 + |b.re|) ^ (1 / 2 : ℝ) * 1 := by
        gcongr
    _ = K₀ * Real.exp B * Real.exp (-(2 * π * |b.re|)) := by
        rw [hK₀]
        field_simp

/-! ### General-weight decay of `smoothAmpOf D` -/

/-- Upper and lower modulus bounds `1/2 ≤ ‖1 + ε_p(k b)‖ ≤ 3/2` on `bandUpper (1/16)` for `k ≥ k₀(p)`. -/
lemma ampF4Ord_norm_bounds (p : ℕ) :
    ∃ k₀ : ℝ, 8 ≤ k₀ ∧ ∀ {k : ℝ}, k₀ ≤ k → ∀ b ∈ bandUpper (1 / 16),
      1 / 2 ≤ ‖ampF4Ord p k b‖ ∧ ‖ampF4Ord p k b‖ ≤ 3 / 2 := by
  obtain ⟨Cε, hCε, hε⟩ := exists_norm_hankelEpsOrd_le p
  refine ⟨max (32 * Cε / 7 + 1) 8, le_max_right _ _, fun {k} hk b hb => ?_⟩
  have hk8 : 8 ≤ k := (le_max_right _ _).trans hk
  have hkC : 32 * Cε / 7 + 1 ≤ k := (le_max_left _ _).trans hk
  have him : 7 / 16 < b.im := by linarith [(abs_lt.mp (show |b.im - 1 / 2| < 1 / 16 from hb)).1]
  have hkim : 0 < ((k : ℂ) * b).im := by rw [Complex.im_ofReal_mul]; positivity
  have hnorm_ge : 7 / 16 * k ≤ ‖(k : ℂ) * b‖ := by
    have h1 := Complex.abs_im_le_norm ((k : ℂ) * b)
    rw [Complex.im_ofReal_mul, abs_of_pos (by positivity)] at h1
    nlinarith
  have hnorm_half : 1 / 2 ≤ ‖(k : ℂ) * b‖ := by linarith
  have hε_le : ‖hankelEpsOrd p ((k : ℂ) * b)‖ ≤ 1 / 2 := by
    refine (hε ((k : ℂ) * b) hkim hnorm_half).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  unfold ampF4Ord
  constructor
  · have h1 := norm_sub_norm_le (1 : ℂ) (-hankelEpsOrd p ((k : ℂ) * b))
    rw [sub_neg_eq_add, norm_neg, norm_one] at h1
    linarith
  · have h1 := norm_add_le (1 : ℂ) (hankelEpsOrd p ((k : ℂ) * b))
    rw [norm_one] at h1
    linarith

/-- **General-weight decay of the smooth amplitude along the edge** (`cts:SDV-upper`, `ctu:smooth-env`,
`ctu:strip`): on `bandUpper (1/16)` for `k ≥ k₀(w)`, `‖smoothAmpOf D F k b‖ ≤ K₀ e^B e^{-2π|Re b|}`,
where `‖(-i b)^{w - 1} b^{1/2}‖ ≤ (1 + |Re b|)^{w - 1/2}` cancels `D.hampFix_bound`. -/
theorem norm_smoothAmpOf_le (D : UpperDatum) :
    ∃ k₀ K₀ : ℝ, 8 ≤ k₀ ∧ 0 < K₀ ∧ ∀ {F : ℂ → ℂ} {B k : ℝ}, k₀ ≤ k →
      (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 → ‖F b‖ ≤ B) →
      ∀ b ∈ bandUpper (1 / 16), ‖smoothAmpOf D F k b‖ ≤ K₀ * Real.exp B * Real.exp (-(2 * π * |b.re|)) := by
  obtain ⟨Cf, hCf, hamp⟩ := D.hampFix_bound
  set p : ℕ := D.prob.w - 1 with hp
  obtain ⟨k₀, hk₀, hF4⟩ := ampF4Ord_norm_bounds p
  refine ⟨k₀, (3 / 2) * Cf, hk₀, by positivity, fun {F B k} hk hF b hb => ?_⟩
  have hb16 : |b.im - 1 / 2| < 1 / 16 := hb
  have him : 7 / 16 < b.im := by linarith [(abs_lt.mp hb16).1]
  have himup : b.im < 9 / 16 := by linarith [(abs_lt.mp hb16).2]
  have hxpos : 0 < 1 + |b.re| := by positivity
  have hnb : ‖b‖ ≤ 1 + |b.re| := by
    have h5 : ‖b‖ ≤ |b.re| + |b.im| := by
      calc ‖b‖ ≤ ‖(b.re : ℂ)‖ + ‖(b.im : ℂ) * Complex.I‖ := by
            have : b = (b.re : ℂ) + (b.im : ℂ) * Complex.I := (Complex.re_add_im b).symm
            conv_lhs => rw [this]
            exact norm_add_le _ _
        _ = |b.re| + |b.im| := by simp
    have : |b.im| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith
  have h1 : ‖D.ampFix b‖ ≤ Cf * (1 + |b.re|) ^ (-(p : ℝ) - 1 / 2) * Real.exp (-(2 * π * |b.re|)) :=
    hamp b hb
  have h2 : ‖Complex.exp (F b)‖ ≤ Real.exp B := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hF b hb16.le))
  have h3 : ‖(-Complex.I * b) ^ p‖ ≤ (1 + |b.re|) ^ (p : ℝ) := by
    rw [norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Real.rpow_natCast]
    exact pow_le_pow_left₀ (norm_nonneg _) hnb p
  have h4 : ‖b ^ (1 / 2 : ℂ)‖ ≤ (1 + |b.re|) ^ (1 / 2 : ℝ) := by
    have e : (b ^ (1 / 2 : ℂ)) = b ^ (((1 / 2 : ℝ)) : ℂ) := by push_cast; rfl
    rw [e, norm_cpow_real]
    exact Real.rpow_le_rpow (norm_nonneg _) hnb (by norm_num)
  have h5 : ‖ampF4Ord p k b‖ ≤ 3 / 2 := (hF4 hk b hb).2
  have hpow_cancel : (1 + |b.re|) ^ (-(p : ℝ) - 1 / 2) * (1 + |b.re|) ^ (p : ℝ) *
      (1 + |b.re|) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    have hexp : (-(p : ℝ) - 1 / 2) + (p : ℝ) + 1 / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  unfold smoothAmpOf
  simp only [norm_mul]
  calc ‖D.ampFix b‖ * ‖Complex.exp (F b)‖ * ‖(-Complex.I * b) ^ p‖ * ‖b ^ (1 / 2 : ℂ)‖ * ‖ampF4Ord p k b‖
      ≤ (Cf * (1 + |b.re|) ^ (-(p : ℝ) - 1 / 2) * Real.exp (-(2 * π * |b.re|))) *
          Real.exp B * (1 + |b.re|) ^ (p : ℝ) * (1 + |b.re|) ^ (1 / 2 : ℝ) * (3 / 2) := by
        gcongr
    _ = ((3 / 2) * Cf) * Real.exp B * Real.exp (-(2 * π * |b.re|)) *
          ((1 + |b.re|) ^ (-(p : ℝ) - 1 / 2) * (1 + |b.re|) ^ (p : ℝ) * (1 + |b.re|) ^ (1 / 2 : ℝ)) := by ring
    _ = (3 / 2) * Cf * Real.exp B * Real.exp (-(2 * π * |b.re|)) := by rw [hpow_cancel, mul_one]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
