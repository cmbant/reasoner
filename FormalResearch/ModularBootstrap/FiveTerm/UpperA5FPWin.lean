module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPair

/-! # A5 step (4a-i): the window comb integral in `x` is the Airy finite part of the Cauchy jet

`window_I1_pairing`: for a monotone `C^1` chart `v = κ σ(x)` on `[lo, hi]` with `v(lo) = a ≤ -10`,
`v(hi) = S ∈ [10, R/2]`, and a real window weight `w(x) = Re A(-v(x))` of a holomorphic amplitude `A`
bounded by `M` on `ball 0 R`:
`∫_lo^hi w(x) Re f_Airy(-v(x)) κ σ'(x) dx` equals `airyWindowFinitePart (Re A(-·)) A0 A1 S` with
`A0 = Re A(0)`, `A1 = -Re A'(0)`, up to `K (25 M/R² (1 + log S) + |A0| S^{-2} + |A1|/S + (|A0|+|A1|)/a²)`.
Class: proved. -/

@[expose] public section

open Set Filter Topology MeasureTheory intervalIntegral Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPWin

open UpperA5WindowAiry UpperA5WindowFinitePart UpperA5FPJet UpperA5FPPair UpperDesign FormalResearch.Special

theorem window_I1_pairing :
    ∃ K : ℝ, 0 < K ∧ ∀ {A : ℂ → ℂ} {R M κ : ℝ} {σ σ' w : ℝ → ℝ} {lo hi : ℝ}, 0 < κ → 0 < R → lo ≤ hi →
      DifferentiableOn ℂ A (ball 0 R) → (∀ z ∈ ball (0 : ℂ) R, ‖A z‖ ≤ M) →
      (∀ x ∈ Icc lo hi, HasDerivAt σ (σ' x) x) → ContinuousOn σ' (Icc lo hi) →
      (∀ x ∈ Icc lo hi, 0 < σ' x) →
      (∀ x ∈ Icc lo hi, A ((-(κ * σ x) : ℝ) : ℂ) = (w x : ℂ)) →
      (∀ x ∈ Icc lo hi, |κ * σ x| < R) →
      κ * σ lo ≤ -10 → 10 ≤ κ * σ hi → κ * σ hi ≤ R / 2 →
      |(∫ x in lo..hi, w x * (fAiry ((-(κ * σ x) : ℝ) : ℂ)).re * (κ * σ' x)) -
        airyWindowFinitePart (realTrace A) (realTrace A 0) (-(deriv A 0).re) (κ * σ hi)| ≤
        K * (25 * M / R ^ 2 * (1 + Real.log (κ * σ hi)) + |realTrace A 0| * (κ * σ hi) ^ (-2 : ℝ) +
          |(-(deriv A 0).re)| / (κ * σ hi) +
          (|realTrace A 0| + |(-(deriv A 0).re)|) / (κ * σ lo) ^ 2) := by
  obtain ⟨K, hK, hP⟩ := holo_airy_pairing
  refine ⟨K, hK, ?_⟩
  intro A R M κ σ σ' w lo hi hκ hR hlh hA hM hσ hσ' hpos hw hwin hlo hhi hhiR
  set φ : ℝ → ℝ := fun x => κ * σ x with hφ
  have hφd : ∀ x ∈ uIcc lo hi, HasDerivAt φ (κ * σ' x) x := by
    intro x hx
    rw [uIcc_of_le hlh] at hx
    exact (hσ x hx).const_mul κ
  have hφ' : ContinuousOn (fun x => κ * σ' x) (uIcc lo hi) := by
    rw [uIcc_of_le hlh]; exact continuousOn_const.mul hσ'
  have hmono : MonotoneOn φ (Icc lo hi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc lo hi)
    · intro x hx; exact (hφd x (by rwa [uIcc_of_le hlh])).continuousAt.continuousWithinAt
    · intro x hx; exact (hφd x (by rw [uIcc_of_le hlh]; exact interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hφd x (by rw [uIcc_of_le hlh]; exact interior_subset hx)).deriv]
      exact mul_nonneg hκ.le (hpos x (interior_subset hx)).le
  have himg : φ '' uIcc lo hi ⊆ Icc (φ lo) (φ hi) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [uIcc_of_le hlh] at hx
    exact ⟨hmono ⟨le_rfl, hlh⟩ hx hx.1, hmono hx ⟨hlh, le_rfl⟩ hx.2⟩
  -- continuity of the integrand `g` on `[φ lo, φ hi]`
  set g : ℝ → ℝ := fun v => realTrace A v * airyWindowKernel v with hg
  have hRlo : -R < φ lo := by
    have := hwin lo ⟨le_rfl, hlh⟩
    exact (abs_lt.mp this).1
  have hRhi : φ hi < R := by linarith only [hhiR, hR]
  have hgc : ContinuousOn g (Icc (φ lo) (φ hi)) := by
    intro v hv
    have hvR : |v| < R := by
      rw [abs_lt]; constructor <;> linarith only [hv.1, hv.2, hRlo, hRhi]
    have h1 := (hasDerivAt_realTrace hA hvR).continuousAt
    have h2 : ContinuousAt airyWindowKernel v :=
      (Complex.continuous_re.comp
        (UpperE8.fAiry_differentiable.continuous.comp (Complex.continuous_ofReal.comp continuous_neg))).continuousAt
    exact (h1.mul h2).continuousWithinAt
  have hcv := intervalIntegral.integral_comp_mul_deriv' (a := lo) (b := hi) (f := φ) (f' := fun x => κ * σ' x)
    (g := g) hφd hφ' (hgc.mono himg)
  have hint : (∫ x in lo..hi, w x * (fAiry ((-(κ * σ x) : ℝ) : ℂ)).re * (κ * σ' x)) =
      ∫ x in lo..hi, (g ∘ φ) x * (κ * σ' x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hlh] at hx
    have hrt : realTrace A (φ x) = w x := by
      have := hw x hx
      simp only [realTrace, hφ]
      rw [this]; simp
    have hrt' : realTrace A (κ * σ x) = w x := hrt
    simp only [Function.comp, hg, airyWindowKernel, hφ]
    rw [hrt']
  rw [hint, hcv]
  exact hP hR hA hM hRlo hlo hhi hhiR

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPWin.window_I1_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_I1_pairing

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPWin
