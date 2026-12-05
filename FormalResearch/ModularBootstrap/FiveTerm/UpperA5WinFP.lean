module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatTotal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Reduce

/-! # A5 step (4): the finite-part statement and the abstract window assembly

* `FinitePartWindow τ0 a0`, `FinitePartWindowGen`, `FinitePartWindowOf`: the finite-part estimate of A5 (steps (4a), (4b)): the continuous Airy-kernel
  integral of the comb weight plus the finite-part integral `∫ pw C_pre c^{1/3} g(κ σ̂)` equals the slit vacuum mean `slitVacuumMain c (yOfX x_split)` up to
  `O(c^{-4/3} log c)`, under the E4 pointwise facts on `C_pre` (positivity, `|C_pre'|`, the `B_{0,ev}` clause, the band clause) and a site-model
  witness (`FPSite`: the weight `A`, its jet at `0`).  `FinitePartWindowGen` is abstract in the tip chart; `FinitePartWindow` is its Virasoro instance
  (proved in `UpperA5FPFinal.finitePartWindow`) and `FinitePartWindowOf D T` the datum instance (`UpperA5FPFinalOf`).
* `SiteModelOut_mono`: `SiteModelOut` is monotone in its two constants (for `c ≥ 1`).
* `window_parts_core`, `window_of_parts`: pure bookkeeping.  The comb-side estimate, the total estimate `window_total` and the finite-part estimate give `C14Window`.
Class: definitions and proved bookkeeping. -/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WinFP

open UpperDesign UpperA5WindowHatSide UpperA5WindowPhysical UpperA5HatAssembly UpperA5WindowSiteModel UpperA5WindowCombQuad
  UpperA5WindowCombSide UpperA5Reduce UpperA5Slit OuterStrip FormalResearch.Special
open FormalResearch.ModularBootstrap.Mixtures FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Membership FormalResearch.ModularBootstrap.Upper.Ramped

/-- The remaining A5 statement (4a)+(4b): `∫ wCW Re f_Airy(-v) v' dx + ∫ pw C_pre c^{1/3} g(v) dx = slitVacuumMain + O(c^{-4/3} log c)`. -/
def FinitePartWindow (τ0 a0 : ℝ) : Prop :=
  ∃ rg ν1 : ℝ, 0 < rg ∧ 0 < ν1 ∧ ∀ P : UpperParams, P.ν0 ≤ ν1 → ∀ rs : ℝ, 0 < rs → rs ≤ rg →
    ∀ C Cm Cb : ℝ, 1 ≤ C → 0 ≤ Cm → 0 ≤ Cb → ∃ K c0 : ℝ, 0 ≤ K ∧ ∀ c : ℝ, c0 ≤ c → ∀ C' d : ℝ, |d| ≤ 1 / 100 →
      SiteModelOut τ0 a0 rs Cm C' P c d → ∀ Cpre : ℝ → ℝ, ContDiff ℝ 1 Cpre → |Cpre xiStar| ≤ Cb →
      (∀ x ∈ Icc (xiStar - rs) (xsplit P.toCutoffParams c),
        0 < Cpre x ∧ |deriv Cpre x| ≤ C ∧
        (xiStar ≤ x → |Cpre x - 2 * Real.sqrt (2 / (3 * x)) * (B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
          C * (delta P.toCutoffParams c + c⁻¹) * (2 * Real.sqrt (2 / (3 * x)) * |(B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|)) ∧
        (chi1 P.toCutoffParams c d ≤ x →
          |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
                (kappaComb * sigmaHat P.toCutoffParams c x) ^ (-(1 / 2) : ℝ)) -
              combAmp (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x| ≤
            C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * sigmaHat P.toCutoffParams c x)⁻¹) *
              (combAmp (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x))) →
      |(∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c), windowCombWeight P.toCutoffParams c x *
            (fAiry ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
            (kappaComb * deriv (sigmaHat P.toCutoffParams c) x)) +
        (∫ x in (xiStar - rs)..(xsplit P.toCutoffParams c), windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ) *
            gfin (kappaComb * sigmaHat P.toCutoffParams c x)) -
        slitVacuumMain c (yOfX (xsplit P.toCutoffParams c))| ≤ K * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- The part of the site-model package that the finite-part estimate uses, for any `σ̂`, split point `hi` and comb weight `cw`:
the holomorphic weight `A` on `B(0, κ τ0/(2λ))` with bound `Mw ≤ C`, its identity with `cw` along the chart `x ↦ -κ σ̂(x)` on
`[ξ_* - rs, hi]`, the Taylor clause at `0` with `g1`, and the radius clauses.  It is a projection of `SiteModelOut` (Virasoro)
and of `SiteModelOutOf D T` (general weight). -/
def FPSite (τ0 rs C : ℝ) (P : CutoffParams) (c : ℝ) (σ : ℝ → ℝ) (hi : ℝ) (cw : ℝ → ℝ) : Prop :=
  ∃ (A : ℂ → ℂ) (g1 Mw : ℝ), 0 ≤ Mw ∧ Mw ≤ C ∧ |airyZero (Nsplit P c + 1)| < kappaComb * τ0 / (2 * lam c) ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ hi → |kappaComb * σ x| < kappaComb * τ0 / (2 * lam c)) ∧
    DifferentiableOn ℂ A (Metric.ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c))) ∧
    (∀ u ∈ Metric.ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)), ‖A u‖ ≤ Mw) ∧
    (∀ x : ℝ, xiStar - rs ≤ x → x ≤ hi → A ((-(kappaComb * σ x) : ℝ) : ℂ) = ((cw x : ℝ) : ℂ)) ∧
    |g1 - g1GeoZero| ≤ Mw * delta P c ∧
    (∀ u ∈ Metric.ball (0 : ℂ) (kappaComb * τ0 / (2 * lam c)),
      ‖A u - 1 - (lam c : ℂ) * ((cSmTip : ℂ) - (g1 : ℂ) * u / (kappaComb : ℂ))‖ ≤
        Mw * (lam c ^ 2 * (1 + ‖u‖ ^ 2) + c⁻¹))

/-- **The finite-part statement over a datum, abstract in the tip chart** (`cts:upper-vac`, `ctu:upper-transfer`): `σf` is
the family `σ̂`, `xsf` the split point, `chif` the first site and `cwf` the comb weight; the physical weight, the comb
amplitude and the transform limit are those of `D`.  `FinitePartWindowOf D T τ0` is the instance at `sigmaHatOf`, `xsplitOf`,
`chi1Of`, `windowCombWeightOf D.toOuterTipDatum T`; `FinitePartWindow τ0 a0` is the instance at the Virasoro objects. -/
def FinitePartWindowGen (D : UpperDatum) (σf : CutoffParams → ℝ → ℝ → ℝ) (xsf : CutoffParams → ℝ → ℝ)
    (chif : CutoffParams → ℝ → ℝ → ℝ) (cwf : CutoffParams → ℝ → ℝ → ℝ) (τ0 : ℝ) : Prop :=
  ∃ rg ν1 : ℝ, 0 < rg ∧ 0 < ν1 ∧ ∀ P : UpperParams, P.ν0 ≤ ν1 → ∀ rs : ℝ, 0 < rs → rs ≤ rg →
    ∀ C Cm Cb : ℝ, 1 ≤ C → 0 ≤ Cm → 0 ≤ Cb → ∃ K c0 : ℝ, 0 ≤ K ∧ ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
      FPSite τ0 rs Cm P.toCutoffParams c (σf P.toCutoffParams c) (xsf P.toCutoffParams c) (cwf P.toCutoffParams c) →
      ∀ Cpre : ℝ → ℝ, ContDiff ℝ 1 Cpre → |Cpre xiStar| ≤ Cb →
      (∀ x ∈ Icc (xiStar - rs) (xsf P.toCutoffParams c),
        0 < Cpre x ∧ |deriv Cpre x| ≤ C ∧
        (xiStar ≤ x → |Cpre x - 2 * Real.sqrt (2 / (3 * x)) * (D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re| ≤
          C * (delta P.toCutoffParams c + c⁻¹) * (2 * Real.sqrt (2 / (3 * x)) * |(D.B0ev (-(aOfX x : ℂ)) (aOfX x : ℂ)).re|)) ∧
        (chif P.toCutoffParams c d ≤ x →
          |Cpre x * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π *
                (kappaComb * σf P.toCutoffParams c x) ^ (-(1 / 2) : ℝ)) -
              combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x| ≤
            C * (c⁻¹ + c ^ (-(1 / 3) : ℝ) * (kappaComb * σf P.toCutoffParams c x)⁻¹) *
              (combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * Rdel (delta P.toCutoffParams c) x))) →
      |(∫ x in (xiStar - rs)..(xsf P.toCutoffParams c), cwf P.toCutoffParams c x *
            (fAiry ((-(kappaComb * σf P.toCutoffParams c x) : ℝ) : ℂ)).re *
            (kappaComb * deriv (σf P.toCutoffParams c) x)) +
        (∫ x in (xiStar - rs)..(xsf P.toCutoffParams c), windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ) *
            gfin (kappaComb * σf P.toCutoffParams c x)) -
        slitVacuumMain c (yOfX (xsf P.toCutoffParams c))| ≤ K * (c ^ (-(4 / 3) : ℝ) * Real.log c)

/-- The general-weight finite-part statement (`cts:upper-vac`): `FinitePartWindowGen` at the datum objects `σ̂^{(D)}`,
`x_split^{(D)}`, `χ'^{(D)}_1` and the comb weight `windowCombWeightOf D T`. -/
def FinitePartWindowOf (D : UpperDatum) (T : UpperE10.TipThermalDatum D.toOuterTipDatum) (τ0 : ℝ) : Prop :=
  FinitePartWindowGen D (fun P => UpperE1.sigmaHatOf D.toOuterTipDatum P) (fun P => UpperE1.xsplitOf D.toOuterTipDatum P)
    (fun P c d => UpperE1.chi1Of D.toOuterTipDatum P c d)
    (fun P c x => UpperA5WindowDensity.windowCombWeightOf D.toOuterTipDatum T P c x) τ0

theorem SiteModelOut_mono {τ0 a0 rs C C₁ C' C₁' : ℝ} {P : UpperParams} {c d : ℝ} (hc : 1 ≤ c) (hC : C ≤ C₁)
    (hC' : C' ≤ C₁') (h : SiteModelOut τ0 a0 rs C C' P c d) : SiteModelOut τ0 a0 rs C₁ C₁' P c d := by
  have hε : 0 ≤ c ^ (-(4 / 3) : ℝ) * Real.log c :=
    mul_nonneg (Real.rpow_nonneg (by linarith only [hc]) _) (Real.log_nonneg hc)
  obtain ⟨A, g1, Mw, Km, Kw, mt, W, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact ⟨A, g1, Mw, Km, Kw, mt, W, h0, h1.trans hC, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    fun t ht1 ht2 => (h15 t ht1 ht2).trans (mul_le_mul_of_nonneg_right hC' hε), h16,
    h17.trans (mul_le_mul_of_nonneg_right hC' hε)⟩

/-- Pure bookkeeping, abstract in the window split: if `W = u - h`, `nh = -h`, and the comb side, the Hankel side and the finite part
estimate `u + d ≈ S + J`, `S + nh ≈ L`, `J + L ≈ sv`, then `W + d ≈ sv` with the sum of the three errors.  It serves the Virasoro
`window_of_parts` and the datum assembly `UpperA5WindowGW.window_of_packages`. -/
theorem window_parts_core {W u h nh d S J L sv B1 B2 B3 : ℝ} (hW : W = u - h) (hnh : nh = -h)
    (H1 : |u + d - (S + J)| ≤ B1) (H2 : |S + nh - L| ≤ B2) (H3 : |J + L - sv| ≤ B3) :
    |W + d - sv| ≤ B1 + B2 + B3 := by
  subst hW hnh
  rw [abs_le] at H1 H2 H3 ⊢
  constructor <;> linarith only [H1.1, H1.2, H2.1, H2.2, H3.1, H3.2]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WinFP.window_parts_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_parts_core

/-- Pure bookkeeping: comb side + total + finite part give the window estimate (an instance of `window_parts_core` at the window split
of `window_split_of_continuous`). -/
theorem window_of_parts (P : UpperParams) {c d lo hi : ℝ} (hc : 0 < c) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hu : ContinuousOn (envProfile c (h0Vir P c d)) (Ici 0))
    (hh : ContinuousOn (hankelTransform srcVir.w (envProfile c (h0Vir P c d))) (Ici 0))
    {S Jint Lg sv B1 B2 B3 : ℝ}
    (H1 : |(∫ x in lo..hi, windowPhysicalWeight c x * (uProf P c d x * Real.exp (c * Lfun x))) + d - (S + Jint)| ≤ B1)
    (H2 : |S + (∫ x in lo..hi, windowPhysicalWeight c x * (-hhatProf P c d x * Real.exp (c * Lfun x))) - Lg| ≤ B2)
    (H3 : |Jint + Lg - sv| ≤ B3) :
    |(∫ t in Ioc (c / 3 * lo ^ 2) (c / 3 * hi ^ 2),
        (envProfile c (h0Vir P c d) t - hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t) * Vker c t) / FcVir c +
      d - sv| ≤ B1 + B2 + B3 := by
  rw [window_split_of_continuous P hc hlo hlh hu hh]
  have hneg : (∫ x in lo..hi, windowPhysicalWeight c x * (-hhatProf P c d x * Real.exp (c * Lfun x))) =
      -∫ x in lo..hi, windowPhysicalWeight c x * (hhatProf P c d x * Real.exp (c * Lfun x)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ => by ring
  exact window_parts_core rfl hneg H1 H2 H3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WinFP.SiteModelOut_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SiteModelOut_mono

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WinFP.window_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_of_parts

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WinFP
