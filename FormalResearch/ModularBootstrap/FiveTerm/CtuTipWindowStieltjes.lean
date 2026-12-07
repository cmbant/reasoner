module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Tip

/-!
# `ctu:tip-window` (4), the Stieltjes identity

For `D : OuterStripDatum`, `c` large and `b` with `|Im b - 1/2| < 1/8`, with `x₁ = χ^sh_1`, `M = M_c^{(D)}`, `φ_y(b) = phiZeta y b`:

`2 ∫_{(ξ_*, x₁]} φ_y(b) M'(y) dy = (3/2) φ_{x₁}(b) - 2 ∫_{ξ_*}^{x₁} M(y) ∂_yφ_y(b) dy`

(`stieltjes_ibp`: `M(ξ_*) = 0`, `M(x₁) = 3/4`; integration by parts, no inversion of `M_c` and no sign of `c_1`), and
`|∂_yφ_y(b)| ≤ C` on `|Im b - 1/2| ≤ 1/16`, `y ≥ ξ_*` (`K1(d)`, `iteratedDeriv_phiZeta_le`).  Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE2
open UpperDesign OuterStrip UpperE1

/-- `∂_y φ_y(b) = -π/sinh π(b-y) + π/sinh π(b+y)` along the real axis, for `y > 0`. -/
lemma hasDerivAt_phiZeta_real {b : ℂ} (hb : |b.im - 1 / 2| < 1 / 8) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => phiZeta (t : ℂ) b) (-sinhKernel (b - (y : ℂ)) + sinhKernel (b + (y : ℂ))) y := by
  have hsub : b ∈ combNOpen := hb.trans (by norm_num : (1 / 8 : ℝ) < 9 / 32)
  have hy' : (y : ℂ) ∈ combZOpen := by
    constructor
    · change (-1 / 4 : ℝ) < y
      linarith only [hy]
    · simp
  exact (hasDerivAt_phiZeta_zeta hsub hy').comp_ofReal

/-- `K1(d)`: `|∂_y φ_y(b)| ≤ C` for `y > 0` and `|Im b - 1/2| < 1/8`. -/
lemma deriv_phiZeta_real_bound : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y → ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 →
    ‖deriv (fun t : ℝ => phiZeta (t : ℂ) b) y‖ ≤ C := by
  obtain ⟨C, hC, hbd⟩ := iteratedDeriv_phiZeta_le
  refine ⟨C, hC, fun y hy b hb8 => ?_⟩
  have hbN : b ∈ combN := (hb8.le).trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)
  have hζ : (y : ℂ) ∈ combZ := ⟨by simpa using hy.le, by simp⟩
  have h1 := hbd 0 1 (by norm_num) (by norm_num) hbN hζ
  have hd : HasDerivAt (fun w : ℂ => phiZeta w b) (-sinhKernel (b - (y : ℂ)) + sinhKernel (b + (y : ℂ))) (y : ℂ) := by
    have hsub : b ∈ combNOpen := hb8.trans (by norm_num : (1 / 8 : ℝ) < 9 / 32)
    have hy' : (y : ℂ) ∈ combZOpen := by
      constructor
      · change (-1 / 4 : ℝ) < y
        linarith only [hy]
      · simp
    exact hasDerivAt_phiZeta_zeta hsub hy'
  rw [(hasDerivAt_phiZeta_real hb8 hy).deriv]
  have h2 : iteratedDeriv 0 (fun b' : ℂ => iteratedDeriv 1 (fun ζ' : ℂ => phiZeta ζ' b') (y : ℂ)) b =
      -sinhKernel (b - (y : ℂ)) + sinhKernel (b + (y : ℂ)) := by
    rw [iteratedDeriv_zero, iteratedDeriv_one, hd.deriv]
  rw [h2] at h1
  refine h1.trans ?_
  have : Real.exp (-π * abs ((y : ℂ).re - |b.re|)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := Real.pi_pos; nlinarith [abs_nonneg ((y : ℂ).re - |b.re|)])
  nlinarith [this, hC]

/-- **The Stieltjes identity** `2 ∫ φ_y(b) dM_c = (3/2) φ_{χ_1}(b) - 2 ∫ M_c ∂_yφ_y(b) dy`. -/
theorem stieltjes_ibp (D : OuterStripDatum) (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 →
      ∫ y in Ioc xiStar (chiShOf D P c 1), ((2 * deriv (McOf D P c) y : ℝ) : ℂ) * phiZeta (y : ℂ) b =
        (3 / 2 : ℂ) * phiZeta ((chiShOf D P c 1 : ℝ) : ℂ) b -
          2 * ∫ y in xiStar..chiShOf D P c 1,
            ((McOf D P c y : ℝ) : ℂ) * deriv (fun t : ℝ => phiZeta (t : ℂ) b) y := by
  obtain ⟨C, hC, hbd⟩ := deriv_phiZeta_real_bound
  have hKd := P.Kδ_pos
  refine ⟨(16 * P.Kδ) ^ 2 + 1, by nlinarith [sq_nonneg (16 * P.Kδ)], fun c hc b hb => ?_⟩
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hc
  obtain ⟨hlt, hM1, -⟩ := chiShOf_spec D P hc0 (le_refl (1 : ℝ))
  set x1 := chiShOf D P c 1 with hx1
  have hxi0 : 0 < xiStar := xiStar_pos
  have hM1' : McOf D P c x1 = 3 / 4 := by rw [hM1]; norm_num
  set dφ : ℝ → ℂ := fun y => deriv (fun t : ℝ => phiZeta (t : ℂ) b) y with hdφ
  set φ : ℝ → ℂ := fun t => phiZeta (t : ℂ) b with hφ
  have hφd : ∀ y : ℝ, 0 < y → HasDerivAt φ (dφ y) y := fun y hy =>
    (hasDerivAt_phiZeta_real hb hy).differentiableAt.hasDerivAt
  have hφc : ContinuousOn φ (Icc xiStar x1) :=
    (continuous_phiZeta_real hb).mono (fun y hy => lt_of_lt_of_le hxi0 hy.1)
  have hMc : ContinuousOn (McOf D P c) (Icc xiStar x1) :=
    (continuousOn_McOf D P c).mono (fun y (hy : y ∈ Icc xiStar x1) => show y ∈ Ici xiStar from hy.1)
  have hMcC : ContinuousOn (fun y => ((McOf D P c y : ℝ) : ℂ)) (Icc xiStar x1) :=
    Complex.continuous_ofReal.comp_continuousOn hMc
  -- integrability of the two pieces of the derivative
  have hM'I : IntegrableOn (fun y => ((deriv (McOf D P c) y : ℝ) : ℂ)) (Ioc xiStar x1) :=
    (integrableOn_deriv_McOf_Ioc D P rfl hδ0 hδ1).ofReal
  have hM'IC : IntegrableOn (fun y => ((deriv (McOf D P c) y : ℝ) : ℂ)) (Icc xiStar x1) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (ha := eNorm_ne_top)).mpr hM'I
  have hI1 : IntegrableOn (fun y => ((deriv (McOf D P c) y : ℝ) : ℂ) * φ y) (Icc xiStar x1) :=
    hM'IC.mul_continuousOn hφc isCompact_Icc
  have hI2 : IntegrableOn (fun y => ((McOf D P c y : ℝ) : ℂ) * dφ y) (Icc xiStar x1) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hMcC
    have hm1 : AEStronglyMeasurable (fun y => ((McOf D P c y : ℝ) : ℂ)) (volume.restrict (Icc xiStar x1)) :=
      hMcC.aestronglyMeasurable measurableSet_Icc
    have hm2 : AEStronglyMeasurable dφ (volume.restrict (Icc xiStar x1)) :=
      (measurable_deriv _).aestronglyMeasurable
    refine (integrableOn_const (C := B * C) (by simp)).mono' (hm1.mul hm2) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy => ?_)
    rw [norm_mul]
    exact mul_le_mul (hB y hy) (hbd y (lt_of_lt_of_le hxi0 hy.1) b hb) (norm_nonneg _)
      ((norm_nonneg _).trans (hB y hy))
  have hint : IntervalIntegrable (fun y => ((deriv (McOf D P c) y : ℝ) : ℂ) * φ y +
      ((McOf D P c y : ℝ) : ℂ) * dφ y) volume xiStar x1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr (hI1.add hI2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun y => ((McOf D P c y : ℝ) : ℂ) * φ y)
    hlt.le (hMcC.mul hφc)
    (fun y hy => by
      have hy1 : xiStar < y := hy.1
      have hM : HasDerivAt (fun y => ((McOf D P c y : ℝ) : ℂ)) ((deriv (McOf D P c) y : ℝ) : ℂ) y :=
        (hasDerivAt_McOf D P c hy1).differentiableAt.hasDerivAt.ofReal_comp
      exact (hM.mul (hφd y (lt_trans hxi0 hy1))).hasDerivWithinAt) hint
  have hi1 : IntervalIntegrable (fun y => ((deriv (McOf D P c) y : ℝ) : ℂ) * φ y) volume xiStar x1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr hI1
  have hi2 : IntervalIntegrable (fun y => ((McOf D P c y : ℝ) : ℂ) * dφ y) volume xiStar x1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr hI2
  rw [intervalIntegral.integral_add hi1 hi2, McOf_xiStar, hM1'] at hftc
  have hLHS : ∫ y in Ioc xiStar x1, ((2 * deriv (McOf D P c) y : ℝ) : ℂ) * φ y =
      2 * ∫ y in xiStar..x1, ((deriv (McOf D P c) y : ℝ) : ℂ) * φ y := by
    rw [intervalIntegral.integral_of_le hlt.le, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  change ∫ y in Ioc xiStar x1, ((2 * deriv (McOf D P c) y : ℝ) : ℂ) * φ y = _
  rw [hLHS]
  push_cast at hftc ⊢
  linear_combination 2 * hftc

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
