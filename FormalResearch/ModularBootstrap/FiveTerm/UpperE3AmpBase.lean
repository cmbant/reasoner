module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3AmpLog
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Slit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum

/-!
# The smooth factor of the Hankel amplitude is a `LocalAmp` on a band (`E3`, `cts:SDV-upper`)

`smoothAmp F k b = ampFix b e^{F b} b^{1/2} (1 + ε_H(k b))` with `ampFix = Ê · e^{-(3/2) φ_{ξ_*}}`, `Ê = (1+ζ_D²)²/(R4 e^{log Ĝ})`
(the `δ`-independent part of `Esm e^{ΔΦ}`).  On the closed band `|Im b - 1/2| ≤ 1/20` it is analytic, zero-free, with
`‖(log h)'‖ ≤ M_h + B`, `‖(log h)''‖ ≤ M_h' + B` for absolute constants and `‖F'‖, ‖F''‖ ≤ B` on `|Im b - 1/2| ≤ 1/16`, `k ≥ 8`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Design
  FormalResearch.ModularBootstrap.Upper.Hankel

/-- The closed band `|Im b - 1/2| ≤ 1/20`. -/
def bandS : Set ℂ := {b : ℂ | |b.im - 1 / 2| ≤ 1 / 20}

lemma bandS_convex : Convex ℝ bandS := by
  intro x hx y hy a b ha hb hab
  have hx' := abs_le.mp (show |x.im - 1 / 2| ≤ 1 / 20 from hx)
  have hy' := abs_le.mp (show |y.im - 1 / 2| ≤ 1 / 20 from hy)
  show |(a • x + b • y).im - 1 / 2| ≤ 1 / 20
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg ha (sub_nonneg.mpr hx'.1), mul_nonneg hb (sub_nonneg.mpr hy'.1),
    mul_nonneg ha (sub_nonneg.mpr hx'.2), mul_nonneg hb (sub_nonneg.mpr hy'.2)]

lemma bandS_subset_band16 : bandS ⊆ bandUpper (1 / 16) := fun b hb =>
  lt_of_le_of_lt (show |b.im - 1 / 2| ≤ 1 / 20 from hb) (by norm_num)

lemma isOpen_bandUpper (ε : ℝ) : IsOpen (bandUpper ε) :=
  isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const

lemma band16_subset_imStrip : bandUpper (1 / 16) ⊆ imStrip := fun b hb =>
  mem_imStrip_of_abs_le (ε := 1 / 16) (by norm_num) (le_of_lt hb)

lemma band_mono {ε ε' : ℝ} (h : ε ≤ ε') : bandUpper ε ⊆ bandUpper ε' := fun b hb =>
  lt_of_lt_of_le (show |b.im - 1 / 2| < ε from hb) h

lemma bandS_subset_imStrip : bandS ⊆ imStrip := fun _b hb =>
  band16_subset_imStrip (bandS_subset_band16 hb)

/-- The `δ`-independent smooth envelope `Ê = (1+ζ_D²)² / (R4 e^{log Ĝ})`. -/
noncomputable def Ehat (z : ℂ) : ℂ := (1 + zetaD z ^ 2) ^ 2 / (R4cStrip z * Complex.exp (logGhatRefl z))

lemma localAmp_Ehat : ∃ C : ℝ, 0 ≤ C ∧ LocalAmp bandS C C Ehat := by
  obtain ⟨C_A, hCA, hA⟩ := norm_logDeriv_one_add_zetaD_sq_sq_le
  obtain ⟨C_B, hCB, hB⟩ := norm_logDeriv_R4cStrip_le
  obtain ⟨C_lg, hClg, hlg⟩ := norm_deriv_logGhatRefl_le
  have hopen := isOpen_bandUpper (1 / 16)
  have hzan : AnalyticOnNhd ℂ zetaD (bandUpper (1 / 16)) :=
    (differentiableOn_zetaD_imStrip.mono band16_subset_imStrip).analyticOnNhd hopen
  have h1 : LocalAmp bandS C_A C_A (fun w => (1 + zetaD w ^ 2) ^ 2) := by
    refine localAmp_of_logDeriv ?_ ?_ fun b hb => hA b (bandS_subset_band16 hb)
    · intro b hb
      exact (analyticAt_const.add ((hzan b (bandS_subset_band16 hb)).pow 2)).pow 2
    · intro b hb
      exact pow_ne_zero 2 (one_add_zetaD_sq_ne_zero_imStrip (bandS_subset_imStrip hb))
  have h2 : LocalAmp bandS C_B C_B R4cStrip := by
    refine localAmp_of_logDeriv ?_ ?_ fun b hb => hB b (bandS_subset_band16 hb)
    · exact ((differentiableOn_R4cStrip.analyticOnNhd (isOpen_bandUpper (1 / 4))).mono
        ((band_mono (by norm_num : (1 / 16 : ℝ) ≤ 1 / 4)).trans' bandS_subset_band16))
    · intro b hb
      exact R4cStrip_ne_zero (band_mono (by norm_num : (1 / 16 : ℝ) ≤ 1 / 4) (bandS_subset_band16 hb))
  have hlgan : AnalyticOnNhd ℂ logGhatRefl (bandUpper (1 / 16)) :=
    (differentiableOn_logGhatRefl.mono (band_mono (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8))).analyticOnNhd hopen
  have h3 : LocalAmp bandS C_lg C_lg (fun z => Complex.exp (-logGhatRefl z)) := by
    refine localAmp_exp (fun b hb => (hlgan b (bandS_subset_band16 hb)).neg) ?_ ?_
    · intro b hb
      rw [deriv.fun_neg, norm_neg]
      have := hlg b (bandS_subset_band16 hb)
      linarith [norm_nonneg (deriv (deriv logGhatRefl) b)]
    · intro b hb
      have e : deriv (fun z => -logGhatRefl z) = fun z => -deriv logGhatRefl z :=
        funext fun z => deriv.fun_neg
      rw [e, deriv.fun_neg, norm_neg]
      have := hlg b (bandS_subset_band16 hb)
      linarith [norm_nonneg (deriv logGhatRefl b)]
  have hprod := (h1.mul h2.inv).mul h3
  refine ⟨C_A + C_B + C_lg, by positivity, ?_⟩
  have e : Ehat = fun z => (1 + zetaD z ^ 2) ^ 2 * (R4cStrip z)⁻¹ * Complex.exp (-logGhatRefl z) := by
    funext z
    unfold Ehat
    rw [Complex.exp_neg, div_eq_mul_inv, mul_inv, mul_assoc]
  rw [e]
  exact hprod

lemma isOpen_imStrip' : IsOpen imStrip := isOpen_imStrip

lemma localAmp_phi : LocalAmp bandS (3 / 2 * (4 * π)) (3 / 2 * (8 * π ^ 2))
    (fun z => Complex.exp (-((3 / 2 : ℂ) * phiY xiStar z))) := by
  have hd : ∀ b ∈ imStrip, HasDerivAt (fun z => -((3 / 2 : ℂ) * phiY xiStar z))
      (-((3 / 2 : ℂ) * phiYDeriv xiStar b)) b := fun b hb =>
    ((hasDerivAt_phiY hb).const_mul (3 / 2 : ℂ)).neg
  have han : AnalyticOnNhd ℂ (fun z => -((3 / 2 : ℂ) * phiY xiStar z)) imStrip :=
    DifferentiableOn.analyticOnNhd (fun b hb => (hd b hb).differentiableAt.differentiableWithinAt)
      isOpen_imStrip
  have hband : ∀ b ∈ bandS, |b.im - 1 / 2| < 1 / 4 := fun b hb =>
    lt_of_le_of_lt (show |b.im - 1 / 2| ≤ 1 / 20 from hb) (by norm_num)
  refine localAmp_exp (han.mono bandS_subset_imStrip) ?_ ?_
  · intro b hb
    rw [(hd b (bandS_subset_imStrip hb)).deriv, norm_neg, norm_mul]
    have := norm_phiYDeriv_le (y := xiStar) (hband b hb)
    simp only [Complex.norm_div, Complex.norm_ofNat]
    nlinarith [norm_nonneg (phiYDeriv xiStar b)]
  · intro b hb
    have hev : deriv (fun z => -((3 / 2 : ℂ) * phiY xiStar z)) =ᶠ[𝓝 b]
        (fun z => -((3 / 2 : ℂ) * phiYDeriv xiStar z)) := by
      filter_upwards [isOpen_imStrip.mem_nhds (bandS_subset_imStrip hb)] with z hz
      exact (hd z hz).deriv
    have h2 : HasDerivAt (fun z => -((3 / 2 : ℂ) * phiYDeriv xiStar z))
        (-((3 / 2 : ℂ) * phiYDeriv2 xiStar b)) b :=
      ((hasDerivAt_phiYDeriv (bandS_subset_imStrip hb)).const_mul (3 / 2 : ℂ)).neg
    rw [hev.deriv_eq, h2.deriv, norm_neg, norm_mul]
    have := norm_phiYDeriv2_le (y := xiStar) (hband b hb)
    simp only [Complex.norm_div, Complex.norm_ofNat]
    nlinarith [norm_nonneg (phiYDeriv2 xiStar b)]

lemma localAmp_expF {F : ℂ → ℂ} {B : ℝ} (hF : DifferentiableOn ℂ F (bandUpper (1 / 8)))
    (hB : ∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 → ‖deriv F b‖ ≤ B ∧ ‖deriv (deriv F) b‖ ≤ B) :
    LocalAmp bandS B B (fun z => Complex.exp (F z)) := by
  have han : AnalyticOnNhd ℂ F (bandUpper (1 / 8)) := hF.analyticOnNhd (isOpen_bandUpper _)
  have hsub : bandS ⊆ bandUpper (1 / 8) := (band_mono (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8)).trans'
    bandS_subset_band16
  refine localAmp_exp (han.mono hsub) (fun b hb => (hB b ?_).1) (fun b hb => (hB b ?_).2)
  · exact (show |b.im - 1 / 2| ≤ 1 / 20 from hb).trans (by norm_num)
  · exact (show |b.im - 1 / 2| ≤ 1 / 20 from hb).trans (by norm_num)

/-- **The smooth factor of the amplitude is a `LocalAmp` on `bandS`.** -/
theorem localAmp_smoothAmp : ∃ Mh Mh' : ℝ, 0 ≤ Mh ∧ 0 ≤ Mh' ∧
    ∀ {F : ℂ → ℂ} {k B : ℝ}, 0 ≤ B → 8 ≤ k → DifferentiableOn ℂ F (bandUpper (1 / 8)) →
      (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 → ‖deriv F b‖ ≤ B ∧ ‖deriv (deriv F) b‖ ≤ B) →
      LocalAmp bandS (Mh + B) (Mh' + B) (smoothAmp F k) := by
  obtain ⟨CE, hCE, hE⟩ := localAmp_Ehat
  refine ⟨CE + 3 / 2 * (4 * π) + 1 / (2 * (9 / 20)) + 2, CE + 3 / 2 * (8 * π ^ 2) + 1 / (2 * (9 / 20) ^ 2) + 28,
    by positivity, by positivity, fun {F k B} hB0 hk hF hFB => ?_⟩
  have hsq := localAmp_sqrt (S := bandS) (m := 9 / 20) (by norm_num) (fun b hb => by
    have h := abs_le.mp (show |b.im - 1 / 2| ≤ 1 / 20 from hb)
    refine ⟨by linarith [h.1], ?_⟩
    have := Complex.abs_im_le_norm b
    rw [abs_of_pos (by linarith [h.1])] at this
    linarith [h.1])
  have hF4 := localAmp_ampF4 hk (S := bandS) (fun b hb => by
    have h := abs_le.mp (show |b.im - 1 / 2| ≤ 1 / 20 from hb)
    linarith [h.1])
  have hprod := ((((hE.mul localAmp_phi).mul (localAmp_expF hF hFB)).mul hsq).mul hF4)
  have e : smoothAmp F k = fun z => Ehat z * Complex.exp (-((3 / 2 : ℂ) * phiY xiStar z)) *
      Complex.exp (F z) * z ^ (1 / 2 : ℂ) * ampF4 k z := by
    funext z
    unfold smoothAmp ampFix Ehat ampF4
    ring
  rw [e]
  refine hprod.mono_const (le_of_eq ?_) (le_of_eq ?_) <;> ring

/-! ### General-weight smooth factor `smoothAmpOf D` -/

/-- General-weight smooth factor of the Hankel amplitude for `D : UpperDatum` (`ctu:smooth-env`,
`ctu:strip`, `cts:SDV-upper`):
`smoothAmpOf D F k b = D.ampFix b · e^{F b} · (-i b)^{w - 1} · b^{1/2} · (1 + ε_{w - 1}(k b))`. -/
noncomputable def smoothAmpOf (D : UpperDatum) (F : ℂ → ℂ) (k : ℝ) (b : ℂ) : ℂ :=
  D.ampFix b * Complex.exp (F b) * (-Complex.I * b) ^ (D.prob.w - 1) *
    b ^ (1 / 2 : ℂ) * ampF4Ord (D.prob.w - 1) k b

/-- `D.ampFix` is a `LocalAmp` on `bandS` for every `D : UpperDatum`. -/
lemma localAmp_ampFixOf (D : UpperDatum) : ∃ C : ℝ, 0 ≤ C ∧ LocalAmp bandS C C D.ampFix := by
  obtain ⟨C, hC, hne, hbd⟩ := D.hampFix_logDeriv
  have han : AnalyticOnNhd ℂ D.ampFix bandS :=
    (D.hampFix_diff.analyticOnNhd (isOpen_bandUpper (1 / 8))).mono
      ((band_mono (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8)).trans' bandS_subset_band16)
  exact ⟨C, hC, han, fun b hb => hne b hb, fun b hb => (hbd b hb).1, fun b hb => (hbd b hb).2⟩

/-- **The general-weight smooth factor `smoothAmpOf D` is a `LocalAmp` on `bandS`**
for `k ≥ k₀(w)` (`cts:SDV-upper`, `ctu:smooth-env`, `ctu:strip`). -/
theorem localAmp_smoothAmpOf (D : UpperDatum) :
    ∃ k₀ Mh Mh' : ℝ, 8 ≤ k₀ ∧ 0 ≤ Mh ∧ 0 ≤ Mh' ∧
      ∀ {F : ℂ → ℂ} {k B : ℝ}, 0 ≤ B → k₀ ≤ k → DifferentiableOn ℂ F (bandUpper (1 / 8)) →
        (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 → ‖deriv F b‖ ≤ B ∧ ‖deriv (deriv F) b‖ ≤ B) →
        LocalAmp bandS (Mh + B) (Mh' + B) (smoothAmpOf D F k) := by
  obtain ⟨CA, hCA, hA⟩ := localAmp_ampFixOf D
  set p : ℕ := D.prob.w - 1 with hp
  obtain ⟨k₁, MF, MF', hk₁, hMF, hMF', hF4all⟩ := localAmp_ampF4Ord p
  refine ⟨max k₁ 8, CA + (p : ℝ) / (9 / 20) + 1 / (2 * (9 / 20)) + MF,
    CA + (p : ℝ) / (9 / 20) ^ 2 + 1 / (2 * (9 / 20) ^ 2) + MF',
    le_max_right _ _, by positivity, by positivity, fun {F k B} hB0 hk hF hFB => ?_⟩
  have hS_pos : ∀ b ∈ bandS, 0 < b.im ∧ (9 / 20 : ℝ) ≤ ‖b‖ := fun b hb => by
    have h := abs_le.mp (show |b.im - 1 / 2| ≤ 1 / 20 from hb)
    refine ⟨by linarith [h.1], ?_⟩
    have := Complex.abs_im_le_norm b
    rw [abs_of_pos (by linarith [h.1])] at this
    linarith [h.1]
  have hpow := localAmp_negI_mul_pow p (S := bandS) (m := 9 / 20) (by norm_num) hS_pos
  have hsq := localAmp_sqrt (S := bandS) (m := 9 / 20) (by norm_num) hS_pos
  have hF4 := hF4all ((le_max_left _ _).trans hk) (S := bandS) (fun b hb => by
    have h := abs_le.mp (show |b.im - 1 / 2| ≤ 1 / 20 from hb)
    linarith [h.1])
  have hprod := (((hA.mul (localAmp_expF hF hFB)).mul hpow).mul hsq).mul hF4
  have e : smoothAmpOf D F k = fun z => D.ampFix z * Complex.exp (F z) *
      (-Complex.I * z) ^ p * z ^ (1 / 2 : ℂ) * ampF4Ord p k z := rfl
  rw [e]
  refine hprod.mono_const (le_of_eq ?_) (le_of_eq ?_) <;> ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
