module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperGammaOdd
public import FormalResearch.Analysis.ContDiffExtend

/-!
# `B_1` of `E4`: a global `C¹` function from the shifted odd amplitude (`cts:regI-vdC`)

`b1Exp δ k c F ψt a = Re Γ_1(a)`, `Γ_1(a) = B_odd(-â; a)` (`gamma1Fun`), is real-analytic on `|a| < gammaRad r`; for every `A < gammaRad r / 2` there is a
function `B_1 ∈ C¹(ℝ)` equal to `b1Exp` near every point of `[-A, A]`, with `|B_1| ≤ B` and `|B_1'| ≤ 2B/gammaRad r` there, `B = C e^{M+Ψ r}/(r/2)`.
These are the *structural* clauses on `B_1` (the `C¹` clause of `E4`, `E4`'s `ContDiff ℝ 1 B1`) with the crude `O(1)` size; the smallness
`|B_1| + |B_1'| ≤ C c^{-2/3}` of `E4` requires the closeness of the amplitude to its limit on a polydisc (Lemma BC of the plan in
`e4_statement_issues.md`) and is not proved here.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- `B_1(a) = Re B_odd(-â; a)` for real `a`. -/
noncomputable def b1Exp (δ k c : ℝ) (F ψt : ℂ → ℂ) (a : ℝ) : ℝ := (gamma1Fun δ k c F ψt (a : ℂ)).re

/-- **`C¹` extension of `B_1`.**  Class: proved (constants `r, δ₀, C` of `ampB_smooth`; the size bound is the crude one from the
Cauchy estimate). -/
theorem upperB1_global_of {r δ₀ C : ℝ} (hr : 0 < r) (hγ : Gamma1HoloAt r δ₀ C) :
    ∀ (δ k M Ψ c : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k → 0 < c → Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
      ∀ A : ℝ, 0 ≤ A → A < gammaRad r / 2 →
        ∃ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 ∧ (∀ a ∈ Icc (-A) A, B1 =ᶠ[𝓝 a] b1Exp δ k c F ψt) ∧
          ∀ a ∈ Icc (-A) A, |B1 a| ≤ C * Real.exp (M + Ψ * r) / (r / 2) ∧
            |deriv B1 a| ≤ C * Real.exp (M + Ψ * r) / (r / 2) / (gammaRad r / 2) := by
  intro δ k M Ψ c F ψt hδ hδδ hk hc hΨc hFd hFb hψd hψb A hA hAr
  obtain ⟨hΓd, hΓb⟩ := hγ δ k M Ψ c F ψt hδ hδδ hk hc hΨc hFd hFb hψd hψb
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
  set Bm : ℝ := C * Real.exp (M + Ψ * r) / (r / 2) with hBm
  have hcd : ∀ a : ℝ, |a - 0| < ra / 2 → ContDiffAt ℝ 1 (b1Exp δ k c F ψt) a := by
    intro a ha
    have ha' : |a| < ra / 2 := by simpa using ha
    have hmem : (a : ℂ) ∈ ball (0 : ℂ) ra := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
    have han : AnalyticAt ℂ (gamma1Fun δ k c F ψt) (a : ℂ) := (hΓd.analyticOnNhd isOpen_ball) _ hmem
    have h1 : ContDiffAt ℝ 1 (gamma1Fun δ k c F ψt) ((fun a : ℝ => (a : ℂ)) a) := by
      simpa using han.contDiffAt.restrict_scalars ℝ
    have h2 : ContDiffAt ℝ 1 (fun a : ℝ => gamma1Fun δ k c F ψt (a : ℂ)) a :=
      h1.comp a Complex.ofRealCLM.contDiff.contDiffAt
    exact Complex.reCLM.contDiff.contDiffAt.comp a h2
  obtain ⟨g, hg, hgf⟩ := FormalResearch.Analysis.exists_contDiff_extend (n := 1) (f := b1Exp δ k c F ψt) (c := 0)
    (ρ := ra / 2) (by positivity) hcd (by linarith) (by linarith : -A ≤ A) (by linarith)
  refine ⟨g, hg, hgf, fun a ha => ?_⟩
  have haA : |a| ≤ A := abs_le.mpr ⟨ha.1, ha.2⟩
  have ha' : |a| < ra / 2 := lt_of_le_of_lt haA hAr
  have hmem : (a : ℂ) ∈ ball (0 : ℂ) ra := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hgx : g a = b1Exp δ k c F ψt a := (hgf a ha).eq_of_nhds
  have hasm : ‖(a : ℂ)‖ < ra / 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha'
  refine ⟨?_, ?_⟩
  · rw [hgx]
    unfold b1Exp
    exact (Complex.abs_re_le_norm _).trans (hΓb _ hmem)
  · rw [(hgf a ha).deriv_eq]
    have hder : ‖deriv (gamma1Fun δ k c F ψt) (a : ℂ)‖ ≤ Bm / (ra / 2) :=
      norm_deriv_le_of_holo hra0 hΓd hΓb hasm
    have hhas : HasDerivAt (gamma1Fun δ k c F ψt) (deriv (gamma1Fun δ k c F ψt) (a : ℂ)) (a : ℂ) :=
      ((hΓd.differentiableAt (isOpen_ball.mem_nhds hmem))).hasDerivAt
    have hre : HasDerivAt (b1Exp δ k c F ψt) (deriv (gamma1Fun δ k c F ψt) (a : ℂ)).re a :=
      hhas.real_of_complex
    rw [hre.deriv]
    exact (Complex.abs_re_le_norm _).trans hder

/-- **`B_1` is `C¹`, with crude bounds** (constants of `ampB_smooth`).  Class: proved. -/
theorem upperB1_global : ∃ r δ₀ C : ℝ, 0 < r ∧ 0 < δ₀ ∧ 0 < C ∧
    ∀ (δ k M Ψ c : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k → 0 < c → Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
      ∀ A : ℝ, 0 ≤ A → A < gammaRad r / 2 →
        ∃ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 ∧ (∀ a ∈ Icc (-A) A, B1 =ᶠ[𝓝 a] b1Exp δ k c F ψt) ∧
          ∀ a ∈ Icc (-A) A, |B1 a| ≤ C * Real.exp (M + Ψ * r) / (r / 2) ∧
            |deriv B1 a| ≤ C * Real.exp (M + Ψ * r) / (r / 2) / (gammaRad r / 2) := by
  obtain ⟨r, δ₀, C, hr, hδ₀, hC, hγ⟩ := gamma1Fun_holo
  exact ⟨r, δ₀, C, hr, hδ₀, hC, upperB1_global_of hr hγ⟩

/-- **`B_1` is `C¹`, with crude bounds, for every phase disc `r ≤ r_0`** (`ampB_smooth_le`).  Class: proved. -/
theorem upperB1_global_le : ∃ r₀ δ₀ C : ℝ, 0 < r₀ ∧ 0 < δ₀ ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∀ (δ k M Ψ c : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k → 0 < c → Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
      ∀ A : ℝ, 0 ≤ A → A < gammaRad r / 2 →
        ∃ B1 : ℝ → ℝ, ContDiff ℝ 1 B1 ∧ (∀ a ∈ Icc (-A) A, B1 =ᶠ[𝓝 a] b1Exp δ k c F ψt) ∧
          ∀ a ∈ Icc (-A) A, |B1 a| ≤ C * Real.exp (M + Ψ * r) / (r / 2) ∧
            |deriv B1 a| ≤ C * Real.exp (M + Ψ * r) / (r / 2) / (gammaRad r / 2) := by
  obtain ⟨r₀, δ₀, C, hr₀, hδ₀, hC, hsm⟩ := ampB_smooth_le
  exact ⟨r₀, δ₀, C, hr₀, hδ₀, hC, fun r hr hrle => upperB1_global_of hr (gamma1Fun_holo_of hr (hsm r hr hrle))⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperB1_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperB1_global

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperB1_global_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperB1_global_le

end FormalResearch.ModularBootstrap.FiveTerm
