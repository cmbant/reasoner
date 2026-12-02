module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPLaurentChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartJet

/-! # A5 step R4: the second jet of the strip profile `Qt = y² ∘ τ⁻¹` at the tip

`g` is the local inverse of the Langer chart `τ` at `ξ_*`.  Then `g''(0) = -τ''(ξ_*) = -π/(15√2)`, and for the explicit
`P(x) = (cosh πx - √2)/(cosh πx + √2) = y(x)²` (`x ≥ ξ_*`) one has `P'(ξ_*) = π/(2√2)`, `P''(ξ_*) = π²/4`; hence
`(P∘g)''(0) = 7π²/30`.  Combined with `laurent_abstract`, `tip_primitive_laurent_jet` records `Ha, Hb` together with
`Hb'(0) = q₀^{-5/2} (7π²/30)/4 + q₀^{-1/2}`, `q₀ = π/(2√2)`.  Class: proved. -/

@[expose] public section

open Set Filter Topology Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQtJet

open FiveTerm.UpperDesign UpperA5FPLaurentTip UpperA5FPLaurentChart UpperA5Slit FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Upper.Ramped FiveTerm.OuterStrip UpperA5FPChartJet

/-- The explicit smooth `y²`. -/
noncomputable def Pfun (x : ℝ) : ℝ := (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2)
noncomputable def dPfun (x : ℝ) : ℝ :=
  2 * √2 * π * Real.sinh (π * x) / (Real.cosh (π * x) + √2) ^ 2
noncomputable def ddPfun (x : ℝ) : ℝ :=
  2 * √2 * π ^ 2 * (Real.cosh (π * x) * (Real.cosh (π * x) + √2) - 2 * Real.sinh (π * x) ^ 2) /
    (Real.cosh (π * x) + √2) ^ 3

theorem cosh_add_ne (x : ℝ) : Real.cosh (π * x) + √2 ≠ 0 := by
  have := Real.cosh_pos (π * x); have : 0 < √2 := by positivity
  positivity

theorem contDiff_P : ContDiff ℝ 3 Pfun := by
  have hcd : ContDiff ℝ 3 (fun x : ℝ => Real.cosh (π * x)) :=
    Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
  exact (hcd.sub contDiff_const).div (hcd.add contDiff_const) cosh_add_ne

theorem hasDerivAt_cosh_pi (x : ℝ) : HasDerivAt (fun x : ℝ => Real.cosh (π * x)) (Real.sinh (π * x) * π) x := by
  simpa using ((hasDerivAt_id x).const_mul π).cosh

theorem hasDerivAt_sinh_pi (x : ℝ) : HasDerivAt (fun x : ℝ => Real.sinh (π * x)) (Real.cosh (π * x) * π) x := by
  simpa using ((hasDerivAt_id x).const_mul π).sinh

theorem hasDerivAt_P (x : ℝ) : HasDerivAt Pfun (dPfun x) x := by
  have := ((hasDerivAt_cosh_pi x).sub_const √2).div ((hasDerivAt_cosh_pi x).add_const √2) (cosh_add_ne x)
  refine HasDerivAt.congr_deriv this ?_
  unfold dPfun
  have := cosh_add_ne x
  field_simp
  ring

theorem hasDerivAt_dP (x : ℝ) : HasDerivAt dPfun (ddPfun x) x := by
  have h1 := ((hasDerivAt_sinh_pi x).const_mul (2 * √2 * π))
  have h2 := (((hasDerivAt_cosh_pi x).add_const √2).pow 2)
  have := h1.div h2 (pow_ne_zero 2 (cosh_add_ne x))
  refine HasDerivAt.congr_deriv this ?_
  unfold ddPfun
  have := cosh_add_ne x
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  norm_num
  field_simp

theorem dP_xiStar : dPfun xiStar = π / (2 * √2) := by
  unfold dPfun
  rw [cosh_pi_xiStar, sinh_pi_mul_xiStar]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith only [hsq]

theorem ddP_xiStar : ddPfun xiStar = π ^ 2 / 4 := by
  unfold ddPfun
  rw [cosh_pi_xiStar, sinh_pi_mul_xiStar]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith only [hsq]

/-- `g''(0) = -τ''(ξ_*)`. -/
theorem local_inverse_deriv2 {g : ℝ → ℝ} (hgc : ContDiffAt ℝ 3 g 0) (hgd : HasDerivAt g 1 0) (hg0 : g 0 = xiStar)
    (hinv : ∀ᶠ s in 𝓝 (0 : ℝ), langerTau (g s) = s) :
    HasDerivAt (deriv g) (-(π / (15 * √2))) 0 := by
  have hd2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    ((hgc.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 g s := hgc.eventually (by simp)
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < g s :=
    hgd.continuousAt.eventually (lt_mem_nhds (by rw [hg0]; exact xiStar_pos))
  have hτd : ∀ y, 0 < y → DifferentiableAt ℝ langerTau y := fun y hy =>
    (((contDiffOn_langerTau 1).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hy))
  have hone : ∀ᶠ s in 𝓝 (0 : ℝ), deriv langerTau (g s) * deriv g s = 1 := by
    filter_upwards [hinv.eventually_nhds, hev, hpos] with s h1 h2 h3
    have hgs := (h2.differentiableAt (by norm_num)).hasDerivAt
    have hc := (hτd _ h3).hasDerivAt.comp s hgs
    have hc2 : HasDerivAt (langerTau ∘ g) 1 s :=
      (hasDerivAt_id s).congr_of_eventuallyEq (h1.mono fun x hx => hx)
    exact hc.unique hc2
  have hg1 : deriv g 0 = 1 := hgd.deriv
  have hτ'' : HasDerivAt (deriv langerTau) (π / (15 * √2)) (g 0) := by
    rw [hg0]; exact langerTau_deriv2_xiStar
  have hA : HasDerivAt (fun s => deriv langerTau (g s)) (π / (15 * √2) * 1) 0 :=
    hτ''.comp 0 hgd
  have hprod := hA.mul hd2
  have hz : HasDerivAt (fun s => deriv langerTau (g s) * deriv g s) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hone
  have := hprod.unique hz
  rw [hg0, deriv_langerTau_xiStar, hg1] at this
  have hval : deriv (deriv g) 0 = -(π / (15 * √2)) := by linarith only [this]
  rw [← hval]; exact hd2

/-- `(P∘g)''(0) = 7π²/30`. -/
theorem Qt_deriv2 {g : ℝ → ℝ} (hgc : ContDiffAt ℝ 3 g 0) (hgd : HasDerivAt g 1 0) (hg0 : g 0 = xiStar)
    (hinv : ∀ᶠ s in 𝓝 (0 : ℝ), langerTau (g s) = s) :
    deriv (deriv (Pfun ∘ g)) 0 = 7 * π ^ 2 / 30 := by
  have hg2 := local_inverse_deriv2 hgc hgd hg0 hinv
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 g s := hgc.eventually (by simp)
  have hder : deriv (Pfun ∘ g) =ᶠ[𝓝 0] fun s => dPfun (g s) * deriv g s := by
    filter_upwards [hev] with s hs
    exact ((hasDerivAt_P (g s)).comp s (hs.differentiableAt (by norm_num)).hasDerivAt).deriv
  have h1 : HasDerivAt (fun s => dPfun (g s)) (ddPfun (g 0) * 1) 0 := (hasDerivAt_dP (g 0)).comp 0 hgd
  have h2 := (h1.mul hg2).congr_of_eventuallyEq hder
  rw [h2.deriv, hg0, ddP_xiStar, dP_xiStar, hgd.deriv]
  have h2' : (0 : ℝ) < √2 := by positivity
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith only [hsq]

theorem tip_primitive_laurent_jet : ∃ r0 : ℝ, 0 < r0 ∧ ∃ Ha Hb : ℝ → ℝ, ContDiff ℝ 2 Ha ∧ ContDiff ℝ 2 Hb ∧
    Ha 0 = 0 ∧ deriv Ha 0 = -(√(π / (2 * √2)))⁻¹ ∧
    Hb 0 = -(1 / 3) * (√(π / (2 * √2)) * (π / (2 * √2)))⁻¹ ∧
    deriv Hb 0 = (√(π / (2 * √2)) * (π / (2 * √2)) ^ 2)⁻¹ * (7 * π ^ 2 / 30) / 4 + (√(π / (2 * √2)))⁻¹ ∧
    ∀ τ ∈ Ioo (0 : ℝ) r0,
      bandRegularPrimitive (yOfX (langerTauInv τ)) = (τ * √τ)⁻¹ * Ha τ ∧
      bandTipPrimitive (yOfX (langerTauInv τ)) = (τ * √τ)⁻¹ * Hb τ := by
  obtain ⟨g, ε, hε, hgc, hgd, hg0, hinv, hgeq⟩ := local_inverse
  have hQt : ContDiffAt ℝ 3 (Pfun ∘ g) 0 := (contDiff_P.contDiffAt (x := g 0)).comp 0 hgc
  have hev := hQt.eventually (by simp)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.eventually_nhds_iff.mp hev
  have hQt0 : (Pfun ∘ g) 0 = 0 := by
    simp only [Function.comp, hg0, Pfun, cosh_pi_xiStar]; ring
  have hQtd : HasDerivAt (Pfun ∘ g) (π / (2 * √2)) 0 := by
    have := ((hasDerivAt_P (g 0)).comp 0 hgd)
    rw [hg0, dP_xiStar] at this
    simpa using this
  have hder : deriv (Pfun ∘ g) 0 = π / (2 * √2) := hQtd.deriv
  have hpos : 0 < deriv (Pfun ∘ g) 0 := by rw [hder]; positivity
  have hon : ContDiffOn ℝ 3 (Pfun ∘ g) (Ioo (-(min ρ ε)) (min ρ ε)) := by
    intro τ hτ
    refine ContDiffAt.contDiffWithinAt (hρU ?_)
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr ⟨by linarith [hτ.1, min_le_left ρ ε], by linarith [hτ.2, min_le_left ρ ε]⟩
  obtain ⟨r', hr', Ha, Hb, hHa, hHb, hA0, hAd, hB0, hBd, hmain⟩ :=
    laurent_abstract (lt_min hρ hε) hon hQt0 hpos
  rw [hder] at hAd hB0 hBd
  rw [Qt_deriv2 hgc hgd hg0 hinv] at hBd
  refine ⟨min r' (min ρ ε), lt_min hr' (lt_min hρ hε), Ha, Hb, hHa, hHb, hA0, hAd, hB0, hBd, ?_⟩
  intro τ hτ
  obtain ⟨hτ0, hτ1⟩ := hτ
  have hτr : τ < r' := lt_of_lt_of_le hτ1 (min_le_left _ _)
  have hτε : τ < ε := lt_of_lt_of_le hτ1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨-, h1, h2⟩ := hmain τ ⟨hτ0, hτr⟩
  have hge : xiStar ≤ langerTauInv τ := (langerTauInv_spec hτ0.le).1
  have hy : √((Pfun ∘ g) τ) = yOfX (langerTauInv τ) := by
    simp only [Function.comp, hgeq τ hτ0.le hτε]
    rw [Pfun, ← yOfX_sq hge]
    exact Real.sqrt_sq (Real.sqrt_nonneg _)
  rw [hy] at h1 h2
  exact ⟨h1, h2⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQtJet.tip_primitive_laurent_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_primitive_laurent_jet

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQtJet
