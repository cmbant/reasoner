module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperGamma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipLink

/-!
# `C_pre` is `C¹` in `x` with bounded derivative (C11 (2), `cts:regI-vdC`; first clauses of `E4`)

`C_pre(x) = 2 √(2/(3x)) Re B_e(-â; a)`, `a = a(x)` (the tip chart of `UpperTipLink`), `â = a + ψ(a)/c`, with `B_e` the even part
of the explicit amplitude `ampB` (`UpperAmpExplicit`).  `Γ(a) = B_e(-â; a)` is holomorphic on a disc in `a` and bounded
(`gammaFun_holo`); with `a(x)` `C¹` and `|a'| ≤ 1/κ` (`upperTip_chart`), the chain rule gives `C_pre ∈ C¹` near the tip with
`|C_pre'| ≤ C₀ e^{M + Ψ r}` (`upperCpre_smooth`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- The prefactor `2 √(2/(3x))` of `C_pre`. -/
noncomputable def cpreScale (x : ℝ) : ℝ := 2 * √(2 / (3 * x))

lemma contDiffAt_cpreScale {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 cpreScale x := by
  unfold cpreScale
  have h1 : ContDiffAt ℝ 1 (fun x : ℝ => 2 / (3 * x)) x :=
    contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (by positivity)
  exact contDiffAt_const.mul (h1.sqrt (by positivity))

lemma cpreScale_bounds : ∃ H₁ H₂ : ℝ, 0 ≤ H₁ ∧ 0 ≤ H₂ ∧ ∀ x ∈ Icc (xiStar / 2) (3 * xiStar / 2),
    |cpreScale x| ≤ H₁ ∧ |deriv cpreScale x| ≤ H₂ := by
  have hξ := xiStar_pos
  have hcd : ContDiffOn ℝ 1 cpreScale (Ioi 0) := fun x hx => (contDiffAt_cpreScale hx).contDiffWithinAt
  have hsub : Icc (xiStar / 2) (3 * xiStar / 2) ⊆ Ioi (0 : ℝ) := fun x hx => by
    simp only [mem_Ioi]; linarith [hx.1]
  have hK : IsCompact (Icc (xiStar / 2) (3 * xiStar / 2)) := isCompact_Icc
  obtain ⟨H₁, hH₁⟩ := hK.exists_bound_of_continuousOn (hcd.continuousOn.mono hsub)
  obtain ⟨H₂, hH₂⟩ := hK.exists_bound_of_continuousOn
    ((hcd.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).mono hsub)
  refine ⟨|H₁|, |H₂|, abs_nonneg _, abs_nonneg _, fun x hx => ⟨?_, ?_⟩⟩
  · exact (Real.norm_eq_abs _ ▸ hH₁ x hx).trans (le_abs_self _)
  · exact (Real.norm_eq_abs _ ▸ hH₂ x hx).trans (le_abs_self _)

/-- `C_pre(x) = 2 √(2/(3x)) · Re B_e(-â(a(x)); a(x))` for the explicit amplitude. -/
noncomputable def cpreExp (δ k c : ℝ) (F ψt : ℂ → ℂ) (x : ℝ) : ℝ :=
  cpreScale x * (gammaFun δ k c F ψt ((aOfX x : ℝ) : ℂ)).re

/-- The conclusion of `upperCpre_smooth` for given constants. -/
def CpreSmoothAt (r δ₀ rx C₀ : ℝ) : Prop :=
  ∀ (δ k M Ψ c : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k → 0 < c → Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
      ∀ x : ℝ, |x - xiStar| < rx →
        ContDiffAt ℝ 1 (cpreExp δ k c F ψt) x ∧
          |deriv (cpreExp δ k c F ψt) x| ≤ C₀ * Real.exp (M + Ψ * r)

/-- **`C_pre` is `C¹` near the tip with bounded derivative**, for any constants `r, δ₀, C` of `gammaFun_holo`.
Class: proved. -/
theorem upperCpre_smooth_of {r δ₀ C : ℝ} (hr : 0 < r) (hC : 0 < C) (hγ : GammaHoloAt r δ₀ C) :
    ∃ rx C₀ : ℝ, 0 < rx ∧ 0 < C₀ ∧ CpreSmoothAt r δ₀ rx C₀ := by
  obtain ⟨rt, κ, a₁, hrt, hκ, ha₁, htip⟩ := upperTip_chart
  obtain ⟨H₁, H₂, hH₁, hH₂, hHb⟩ := cpreScale_bounds
  have hξ := xiStar_pos
  have hra := gammaRad_pos hr
  set ra : ℝ := gammaRad r with hradef
  refine ⟨min (min rt (κ * (ra / 2))) (xiStar / 2), C * (H₂ + 2 * H₁ / (ra * κ)) + 1,
    lt_min (lt_min hrt (by positivity)) (by positivity), by positivity, ?_⟩
  intro δ k M Ψ c F ψt hδ hδδ hk hc hΨc hFd hFb hψd hψb x hx
  obtain ⟨hΓd, hΓb⟩ := hγ δ k M Ψ c F ψt hδ hδδ hk hc hΨc hFd hFb hψd hψb
  have hxrt : |x - xiStar| < rt := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))
  have hxκ : |x - xiStar| < κ * (ra / 2) := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))
  have hxξ : |x - xiStar| < xiStar / 2 := lt_of_lt_of_le hx (min_le_right _ _)
  obtain ⟨-, h4, -, -, hcdA, hdA, -⟩ := htip x hxrt
  have hxI : x ∈ Icc (xiStar / 2) (3 * xiStar / 2) := by
    rw [abs_lt] at hxξ; exact ⟨by linarith, by linarith⟩
  have hx0 : 0 < x := by linarith [hxI.1]
  have ha_small : |aOfX x| < ra / 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith only [h4, hxκ, hcon, hκ]
  have haball : ((aOfX x : ℝ) : ℂ) ∈ ball (0 : ℂ) ra := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hasm : ‖((aOfX x : ℝ) : ℂ)‖ < ra / 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha_small
  -- `Γ` is analytic at `a`
  have hΓan : AnalyticAt ℂ (gammaFun δ k c F ψt) ((aOfX x : ℝ) : ℂ) :=
    (hΓd.analyticOnNhd isOpen_ball) _ haball
  have hΓcd : ContDiffAt ℂ 1 (gammaFun δ k c F ψt) ((aOfX x : ℝ) : ℂ) := hΓan.contDiffAt
  have hgcd : ContDiffAt ℝ 1 (fun a : ℝ => (gammaFun δ k c F ψt (a : ℂ)).re) (aOfX x) := by
    have h1 : ContDiffAt ℝ 1 (gammaFun δ k c F ψt) ((fun a : ℝ => (a : ℂ)) (aOfX x)) := by
      simpa using hΓcd.restrict_scalars ℝ
    have h2 : ContDiffAt ℝ 1 (fun a : ℝ => gammaFun δ k c F ψt (a : ℂ)) (aOfX x) :=
      h1.comp (aOfX x) Complex.ofRealCLM.contDiff.contDiffAt
    exact Complex.reCLM.contDiff.contDiffAt.comp (aOfX x) h2
  have hGcd : ContDiffAt ℝ 1 (fun y : ℝ => (gammaFun δ k c F ψt ((aOfX y : ℝ) : ℂ)).re) x :=
    ContDiffAt.comp (g := fun a : ℝ => (gammaFun δ k c F ψt (a : ℂ)).re) (f := aOfX) x hgcd hcdA
  have hcd : ContDiffAt ℝ 1 (cpreExp δ k c F ψt) x := (contDiffAt_cpreScale hx0).mul hGcd
  refine ⟨hcd, ?_⟩
  -- the derivative bound
  have hΓder : HasDerivAt (gammaFun δ k c F ψt) (deriv (gammaFun δ k c F ψt) ((aOfX x : ℝ) : ℂ))
      ((aOfX x : ℝ) : ℂ) := (hΓan.differentiableAt).hasDerivAt
  have hgder : HasDerivAt (fun a : ℝ => (gammaFun δ k c F ψt (a : ℂ)).re)
      (deriv (gammaFun δ k c F ψt) ((aOfX x : ℝ) : ℂ)).re (aOfX x) := hΓder.real_of_complex
  have hAder : HasDerivAt aOfX (deriv aOfX x) x := (hcdA.differentiableAt (by simp)).hasDerivAt
  have hGder := hgder.comp x hAder
  have hSder : HasDerivAt cpreScale (deriv cpreScale x) x :=
    ((contDiffAt_cpreScale hx0).differentiableAt (by simp)).hasDerivAt
  have hPder := hSder.mul hGder
  have hPd : deriv (cpreExp δ k c F ψt) x = deriv cpreScale x * (gammaFun δ k c F ψt ((aOfX x : ℝ) : ℂ)).re +
      cpreScale x * ((deriv (gammaFun δ k c F ψt) ((aOfX x : ℝ) : ℂ)).re * deriv aOfX x) := hPder.deriv
  rw [hPd]
  have hBγ : ‖gammaFun δ k c F ψt ((aOfX x : ℝ) : ℂ)‖ ≤ C * Real.exp (M + Ψ * r) := hΓb _ haball
  have hBγ' : ‖deriv (gammaFun δ k c F ψt) ((aOfX x : ℝ) : ℂ)‖ ≤ C * Real.exp (M + Ψ * r) / (ra / 2) :=
    norm_deriv_le_of_holo hra hΓd hΓb hasm
  obtain ⟨hs1, hs2⟩ := hHb x hxI
  set E : ℝ := Real.exp (M + Ψ * r) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hre1 : |(gammaFun δ k c F ψt ((aOfX x : ℝ) : ℂ)).re| ≤ C * E :=
    (Complex.abs_re_le_norm _).trans hBγ
  have hre2 : |(deriv (gammaFun δ k c F ψt) ((aOfX x : ℝ) : ℂ)).re| ≤ C * E / (ra / 2) :=
    (Complex.abs_re_le_norm _).trans hBγ'
  have hdA' : |deriv aOfX x| ≤ 1 / κ := hdA
  calc |deriv cpreScale x * (gammaFun δ k c F ψt ((aOfX x : ℝ) : ℂ)).re +
        cpreScale x * ((deriv (gammaFun δ k c F ψt) ((aOfX x : ℝ) : ℂ)).re * deriv aOfX x)|
      ≤ |deriv cpreScale x| * |(gammaFun δ k c F ψt ((aOfX x : ℝ) : ℂ)).re| +
        |cpreScale x| * (|(deriv (gammaFun δ k c F ψt) ((aOfX x : ℝ) : ℂ)).re| * |deriv aOfX x|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ H₂ * (C * E) + H₁ * (C * E / (ra / 2) * (1 / κ)) := by
        gcongr
    _ = C * E * (H₂ + 2 * H₁ / (ra * κ)) := by field_simp
    _ ≤ (C * (H₂ + 2 * H₁ / (ra * κ)) + 1) * E := by nlinarith only [hE0]

/-- **`C_pre` is `C¹` near the tip with bounded derivative.**  There are `r, δ₀, r_x, C₀ > 0` such that for `0 < δ < δ₀`,
`c ≥ Ψ/gammaRad r`, a comb remainder `F` (`‖F‖ ≤ M` near `i/2`) and a holomorphic phase `ψ` on `ball 0 r` with `‖ψ‖ ≤ Ψ`:
for `|x - ξ_*| < r_x`, `cpreExp` is `C¹` at `x` and `|cpreExp'(x)| ≤ C₀ e^{M + Ψ r}`.  Class: proved. -/
theorem upperCpre_smooth : ∃ r δ₀ rx C₀ : ℝ, 0 < r ∧ 0 < δ₀ ∧ 0 < rx ∧ 0 < C₀ ∧
    ∀ (δ k M Ψ c : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k → 0 < c → Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
      ∀ x : ℝ, |x - xiStar| < rx →
        ContDiffAt ℝ 1 (cpreExp δ k c F ψt) x ∧
          |deriv (cpreExp δ k c F ψt) x| ≤ C₀ * Real.exp (M + Ψ * r) := by
  obtain ⟨r, δ₀, C, hr, hδ₀, hC, hγ⟩ := gammaFun_holo
  obtain ⟨rx, C₀, hrx, hC₀, h⟩ := upperCpre_smooth_of hr hC hγ
  exact ⟨r, δ₀, rx, C₀, hr, hδ₀, hrx, hC₀, h⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCpre_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCpre_smooth

end FormalResearch.ModularBootstrap.FiveTerm
