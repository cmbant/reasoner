module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowQuad
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowDensity

/-! The weighted comb quadrature in the physical window coordinate of C14. -/

@[expose] public section

open Set Metric Complex MeasureTheory intervalIntegral
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombQuad

open UpperDesign OuterStrip UpperE8 UpperE10 UpperA5WindowDensity
open FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped

/-- The full geometric weight from E10. -/
noncomputable def windowCombWeight (P : CutoffParams) (c x : ℝ) : ℝ :=
  Ggeo P c x * Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar))

/-- Generic change-of-variables step converting the real-window Airy quadrature into the physical
window coordinate `x`. -/
private theorem comb_defect_in_x_gen {N : ℕ} {lo hi d ρ B : ℝ} {A W : ℂ → ℂ}
    {σ wC : ℝ → ℝ} {χ : ℕ → ℝ} {Pi : ℕ → ℝ}
    (hlo : lo ≤ hi) (hWc : Continuous W)
    (huhi : -(kappaComb * σ hi) = airyZero N)
    (hdu : ∀ x ∈ Icc lo hi, HasDerivAt σ (deriv σ x) x)
    (hcu : ContinuousOn (deriv σ) (Icc lo hi))
    (hχ : ∀ n ∈ Finset.Icc 2 N, χ n ∈ Icc lo hi ∧ -(kappaComb * σ (χ n)) = airyZero n)
    (hA : DifferentiableOn ℂ A (ball (0 : ℂ) ρ))
    (hident : ∀ x ∈ Icc lo hi, |-(kappaComb * σ x)| < ρ ∧ A ((-(kappaComb * σ x) : ℝ) : ℂ) = (wC x : ℂ))
    (hquad : (∀ v ∈ Icc (airyZero N) (-(kappaComb * σ lo)), (A (v : ℂ)).im = 0) →
      |(∫ v : ℝ in (airyZero N)..(-(kappaComb * σ lo)),
          (A (v : ℂ)).re * ((W (v : ℂ)).re - (fAiry (v : ℂ)).re)) + d -
        ∑ k ∈ Finset.Icc 2 N, (A (airyZero k : ℂ)).re * Pi k| ≤ B) :
    |(∫ x in lo..hi, wC x *
        ((W ((-(kappaComb * σ x) : ℝ) : ℂ)).re - (fAiry ((-(kappaComb * σ x) : ℝ) : ℂ)).re) *
        (kappaComb * deriv σ x)) + d -
      ∑ n ∈ Finset.Icc 2 N, wC (χ n) * Pi n| ≤ B := by
  let u : ℝ → ℝ := fun x => -(kappaComb * σ x)
  let L := u lo
  have huc : ContinuousOn u (Icc lo hi) := fun x hx =>
    ((hdu x hx).const_mul kappaComb).neg.continuousAt.continuousWithinAt
  have hrange : Icc (airyZero N) L ⊆ u '' Icc lo hi := by
    have h := intermediate_value_Icc' hlo huc
    dsimp only [u, L] at h ⊢
    rwa [huhi] at h
  have hreal : ∀ v ∈ Icc (airyZero N) L, (A (v : ℂ)).im = 0 := by
    intro v hv
    obtain ⟨x, hx, hxv⟩ := hrange hv
    rw [← hxv, (hident x hx).2, Complex.ofReal_im]
  let G : ℝ → ℝ := fun v => (A (v : ℂ)).re * ((W (v : ℂ)).re - (fAiry (v : ℂ)).re)
  have hq := hquad hreal
  change |(∫ v in airyZero N..L, G v) + d -
      ∑ n ∈ Finset.Icc 2 N, (A (airyZero n : ℂ)).re * Pi n| ≤ B at hq
  have hGcont : ContinuousOn G (u '' Icc lo hi) := by
    have hU : Set.MapsTo (fun v : ℝ => (v : ℂ)) (u '' Icc lo hi) (ball (0 : ℂ) ρ) := by
      rintro v ⟨x, hx, rfl⟩
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact (hident x hx).1
    have hWtR := Complex.continuous_re.comp (hWc.comp Complex.continuous_ofReal)
    have hfR := Complex.continuous_re.comp (fAiry_differentiable.continuous.comp Complex.continuous_ofReal)
    exact (Complex.continuous_re.comp_continuousOn
      (hA.continuousOn.comp Complex.continuous_ofReal.continuousOn hU)).mul
      (hWtR.sub hfR).continuousOn
  have hsubst := intervalIntegral.integral_comp_mul_deriv'
    (f := u) (f' := fun x => -(kappaComb * deriv σ x)) (g := G)
    (a := lo) (b := hi)
    (by rw [uIcc_of_le hlo]; exact fun x hx => ((hdu x hx).const_mul kappaComb).neg)
    (by rw [uIcc_of_le hlo]; exact (hcu.const_mul _).neg)
    (by rw [uIcc_of_le hlo]; exact hGcont)
  have hintegral : (∫ v in airyZero N..L, G v) =
      ∫ x in lo..hi, wC x *
        ((W (u x : ℂ)).re - (fAiry (u x : ℂ)).re) *
        (kappaComb * deriv σ x) := by
    rw [← huhi, intervalIntegral.integral_symm L (u hi), show L = u lo from rfl, ← hsubst,
      ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hlo] at hx
    simp only [Function.comp_apply, G, u, (hident x hx).2, Complex.ofReal_re, mul_neg, neg_neg]
  have hsum : (∑ n ∈ Finset.Icc 2 N, (A (airyZero n : ℂ)).re * Pi n) =
      ∑ n ∈ Finset.Icc 2 N, wC (χ n) * Pi n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hmem, hu⟩ := hχ n hn
    rw [← hu, (hident _ hmem).2, Complex.ofReal_re]
  rw [hintegral, hsum] at hq
  exact hq

/-- Reading the `E10Of` trace along the whole real window gives the quadrature for the comb defect
in `x` over `D : UpperDatum` and `T : TipThermalDatum D.toOuterTipDatum` (`cts:upper-vac`,
`ctu:upper-transfer`). -/
theorem comb_defect_in_xOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧
      ∀ (P : UpperParams) {c d C rs C' Cvi M ρ Δ : ℝ} {A : ℂ → ℂ},
        let P0 := P.toCutoffParams
        let N := Nsplit P0 c
        let lo := xiStar - rs
        let hi := UpperE1.xsplitOf D.toOuterTipDatum P0 c
        let u : ℝ → ℝ := fun x => -(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P0 c x)
        let L := u lo
        let K := M * (C + Cf)
        0 ≤ C → 0 ≤ M → lo ≤ hi → 10 ≤ L →
        2 ≤ N → 10 ≤ |airyZero N| → |airyZero (N + 1)| < ρ →
        u hi = airyZero N →
        (∀ x ∈ Icc lo hi, HasDerivAt (UpperE1.sigmaHatOf D.toOuterTipDatum P0 c)
          (deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P0 c) x) x) →
        ContinuousOn (deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P0 c)) (Icc lo hi) →
        (∀ n ∈ Finset.Icc 2 N,
          UpperE1.chiTildeOf D.toOuterTipDatum P0 c n ∈ Icc lo hi ∧
            u (UpperE1.chiTildeOf D.toOuterTipDatum P0 c n) = airyZero n) →
        E8Cl1Of D rs C C' P c d → E8Cl6Of D rs C C' P c d →
        E8Cl2Of D rs C C' P c d → E8Cl2Of D rs C C' P c 0 →
        DifferentiableOn ℂ A (ball (0 : ℂ) ρ) → (∀ z ∈ ball (0 : ℂ) ρ, ‖A z‖ ≤ M) →
        (∀ x ∈ Icc lo hi, |u x| < ρ ∧
          A (u x : ℂ) = (windowCombWeightOf D.toOuterTipDatum T P0 c x : ℂ)) →
        |(A (airyZero 1 : ℂ)).re - 1| ≤ Δ →
        |(WtipOf D P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤
          Cvi * |d| * (lam c + c⁻¹ * Real.log c) →
        |(∫ x in lo..hi, windowCombWeightOf D.toOuterTipDatum T P0 c x *
            ((WtipOf D P c d (u x : ℂ)).re - (fAiry (u x : ℂ)).re) *
            (kappaComb * deriv (UpperE1.sigmaHatOf D.toOuterTipDatum P0 c) x)) + d -
          ∑ n ∈ Finset.Icc 2 N,
            windowCombWeightOf D.toOuterTipDatum T P0 c
              (UpperE1.chiTildeOf D.toOuterTipDatum P0 c n) * Pi0Of D P c n| ≤
          C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N) +
            4 * K * (N : ℝ) ^ (-(4 / 3) : ℝ) + K * L ^ (-2 : ℝ) +
            M * ((C + 2 * Cvi) * |d| * (lam c + c⁻¹ * Real.log c) + 2 * C * c ^ (-(7 / 3) : ℝ)) +
            Δ * |d| := by
  obtain ⟨Cf, hCf, hquad⟩ := UpperA5WindowQuad.real_window_comb_samplesOf D
  refine ⟨Cf, hCf, ?_⟩
  intro P c d C rs C' Cvi M ρ Δ A P0 N lo hi u L K hC hM hlo hL hN hS hρ huhi hdu hcu hχ
    henv hloc hV hV0 hA hAb hident hA1 h1
  have hLρ : L < ρ := (le_abs_self L).trans_lt (hident lo ⟨le_rfl, hlo⟩).1
  have hzero : (WtipOf D P c 0 (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 = 0 := by
    simp only [WtipOf, sub_zero, Upper.Window.airyWindowProd_at_airyZero_le _ _ _ _ (n := 1)
      le_rfl le_rfl, sub_self, mul_zero, zero_div, zero_mul, Complex.zero_re]
  have hWc : Continuous (WtipOf D P c d) :=
    (Upper.Window.airyWindowProd_differentiable 1 le_rfl _ _ _ (wtip_tail_hypOf D P c)).continuous
  exact comb_defect_in_x_gen (χ := fun n : ℕ => UpperE1.chiTildeOf D.toOuterTipDatum P0 c n)
    hlo hWc huhi hdu hcu hχ hA hident
    (fun hreal => hquad P (A := A) hC hM hL hLρ hN hS hρ henv hloc hV hV0 hA hAb hreal hA1 h1 hzero)

/-- Reading the E10 trace along the whole real window gives the quadrature for
the comb defect in (x). The sum is supported on the physical middle sites. -/
theorem comb_defect_in_x :
    ∃ Cf : ℝ, 0 ≤ Cf ∧
      ∀ (P : UpperParams) {c d C rs C' Cvi M ρ Δ : ℝ} {A : ℂ → ℂ},
        let P0 := P.toCutoffParams
        let N := Nsplit P0 c
        let lo := xiStar - rs
        let hi := xsplit P0 c
        let u : ℝ → ℝ := fun x => -(kappaComb * sigmaHat P0 c x)
        let L := u lo
        let K := M * (C + Cf)
        0 ≤ C → 0 ≤ M → lo ≤ hi → 10 ≤ L →
        2 ≤ N → 10 ≤ |airyZero N| → |airyZero (N + 1)| < ρ →
        u hi = airyZero N →
        (∀ x ∈ Icc lo hi, HasDerivAt (sigmaHat P0 c) (deriv (sigmaHat P0 c) x) x) →
        ContinuousOn (deriv (sigmaHat P0 c)) (Icc lo hi) →
        (∀ n ∈ Finset.Icc 2 N,
          chiTilde P0 c n ∈ Icc lo hi ∧ u (chiTilde P0 c n) = airyZero n) →
        E8Cl1 rs C C' P c d → E8Cl6 rs C C' P c d →
        E8Cl2 rs C C' P c d → E8Cl2 rs C C' P c 0 →
        DifferentiableOn ℂ A (ball (0 : ℂ) ρ) → (∀ z ∈ ball (0 : ℂ) ρ, ‖A z‖ ≤ M) →
        (∀ x ∈ Icc lo hi, |u x| < ρ ∧ A (u x : ℂ) = (windowCombWeight P0 c x : ℂ)) →
        |(A (airyZero 1 : ℂ)).re - 1| ≤ Δ →
        |(Wtip P c d (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 + d| ≤
          Cvi * |d| * (lam c + c⁻¹ * Real.log c) →
        |(∫ x in lo..hi, windowCombWeight P0 c x *
            ((Wtip P c d (u x : ℂ)).re - (fAiry (u x : ℂ)).re) *
            (kappaComb * deriv (sigmaHat P0 c) x)) + d -
          ∑ n ∈ Finset.Icc 2 N, windowCombWeight P0 c (chiTilde P0 c n) * Pi0 P c n| ≤
          C * M * (N : ℝ) ^ (-(4 / 3) : ℝ) * Real.log (2 * N) +
            4 * K * (N : ℝ) ^ (-(4 / 3) : ℝ) + K * L ^ (-2 : ℝ) +
            M * ((C + 2 * Cvi) * |d| * (lam c + c⁻¹ * Real.log c) + 2 * C * c ^ (-(7 / 3) : ℝ)) +
            Δ * |d| := by
  obtain ⟨Cf, hCf, hquad⟩ := UpperA5WindowQuad.real_window_comb_samples
  refine ⟨Cf, hCf, ?_⟩
  intro P c d C rs C' Cvi M ρ Δ A P0 N lo hi u L K hC hM hlo hL hN hS hρ huhi hdu hcu hχ
    henv hloc hV hV0 hA hAb hident hA1 h1
  have hLρ : L < ρ := (le_abs_self L).trans_lt (hident lo ⟨le_rfl, hlo⟩).1
  have hzero : (Wtip P c 0 (airyZero 1 : ℂ)).re / airyAi' (airyZero 1) ^ 2 = 0 := by
    simp only [Wtip, sub_zero, Upper.Window.airyWindowProd_at_airyZero_le _ _ _ _ (n := 1)
      le_rfl le_rfl, sub_self, mul_zero, zero_div, zero_mul, Complex.zero_re]
  have hWc : Continuous (Wtip P c d) :=
    (Upper.Window.airyWindowProd_differentiable 1 le_rfl _ _ _ (wtip_tail_hyp P c)).continuous
  exact comb_defect_in_x_gen (χ := fun n : ℕ => chiTilde P0 c n)
    hlo hWc huhi hdu hcu hχ hA hident
    (fun hreal => hquad P (A := A) hC hM hL hLρ hN hS hρ henv hloc hV hV0 hA hAb hreal hA1 h1 hzero)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombQuad.comb_defect_in_xOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comb_defect_in_xOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombQuad.comb_defect_in_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comb_defect_in_x

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCombQuad
