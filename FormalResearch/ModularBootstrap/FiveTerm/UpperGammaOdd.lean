module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperGamma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperOddPartParam

/-!
# The shifted odd amplitude `Γ_1(a) = B_odd(-â; a)` is holomorphic in `a` (`B_1` of `E4`; `cts:regI-vdC`)

`Γ_1(a) = oddPartI (ampB δ k F ψ · a) (-(a + ψ(a)/c))`, the odd analogue of `gammaFun` (`UpperGamma`):
`B(s; a) = B_e(s²; a) + i s B_o(s²; a)` and `B_1(a) = B_o(-â; a)` (TeX line 985).  By `ampB_smooth`, the parametric odd Cauchy integral
(`contDiffAt_cauchyOddP`) and the chain rule, `Γ_1` is holomorphic and bounded on `‖a‖ < gammaRad r`, so Cauchy's estimate bounds `Γ_1'`.
This is the *regularity* of `B_1` (the `C¹` clause of `E4`); its smallness `|B_1| + |B_1'| ≤ C c^{-2/3}` is not proved here.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit FormalResearch.EvenPartParam

/-- `Γ_1(a) = B_o(-â; a)`, `â = a + ψ(a)/c`, the odd part (`B = B_e + i s B_o`) of the explicit amplitude at `q = -â`. -/
noncomputable def gamma1Fun (δ k c : ℝ) (F ψt : ℂ → ℂ) (a : ℂ) : ℂ :=
  oddPartI (fun s => ampB δ k F ψt s a) (-(a + ψt a / (c : ℂ)))

/-- The conclusion of `gamma1Fun_holo_of` for given constants. -/
def Gamma1HoloAt (r δ₀ C : ℝ) : Prop :=
  ∀ (δ k M Ψ c : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k → 0 < c → Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
      DifferentiableOn ℂ (gamma1Fun δ k c F ψt) (ball (0 : ℂ) (gammaRad r)) ∧
      ∀ a ∈ ball (0 : ℂ) (gammaRad r), ‖gamma1Fun δ k c F ψt a‖ ≤ C * Real.exp (M + Ψ * r) / (r / 2)

/-- **`Γ_1` is holomorphic and bounded on `‖a‖ < gammaRad r`**, for any constants `r, δ₀, C` of `ampB_smooth` (or `ampB_smooth_le`).
Class: proved. -/
theorem gamma1Fun_holo_of {r δ₀ C : ℝ} (hr : 0 < r) (hsm : AmpBSmoothAt r δ₀ C) : Gamma1HoloAt r δ₀ C := by
  intro δ k M Ψ c F ψt hδ hδδ hk hc hΨc hFd hFb hψd hψb
  set ra : ℝ := gammaRad r with hra
  have hra0 : 0 < ra := gammaRad_pos hr
  have hra4 : ra ≤ r / 4 := gammaRad_le_quarter r
  have hra32 : ra ≤ r ^ 2 / 32 := gammaRad_le_sq r
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by rw [hρ]; linarith
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
  have hΨc' : Ψ / c ≤ ra := by rw [div_le_iff₀ hc]; linarith
  have hr_a : ∀ a ∈ ball (0 : ℂ) ra, a ∈ ball (0 : ℂ) r := fun a ha =>
    ball_subset_ball (by linarith) ha
  have hq : ∀ a ∈ ball (0 : ℂ) ra, ‖-(a + ψt a / (c : ℂ))‖ < ρ ^ 2 := by
    intro a ha
    have ha' : ‖a‖ < ra := mem_ball_zero_iff.mp ha
    have h1 : ‖ψt a / (c : ℂ)‖ ≤ ra := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
      calc ‖ψt a‖ / c ≤ Ψ / c := div_le_div_of_nonneg_right (hψb a (hr_a a ha)) hc.le
        _ ≤ ra := hΨc'
    calc ‖-(a + ψt a / (c : ℂ))‖ = ‖a + ψt a / (c : ℂ)‖ := norm_neg _
      _ ≤ ‖a‖ + ‖ψt a / (c : ℂ)‖ := norm_add_le _ _
      _ < ra + ra := add_lt_add_of_lt_of_le ha' h1
      _ ≤ ρ ^ 2 := by rw [hρ]; nlinarith only [hra32]
  have hHd : ∀ a ∈ ball (0 : ℂ) ra, DifferentiableOn ℂ (fun s => ampB δ k F ψt s a) (ball (0 : ℂ) r) := by
    intro a ha s hs
    have h := (hsm δ k M Ψ F ψt hδ hδδ hk hFd hFb hψd hψb s a (mem_ball_zero_iff.mp hs)
      (mem_ball_zero_iff.mp (hr_a a ha))).2
    have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => ampB δ k F ψt p.1 p.2) (s, a) := h.differentiableAt (by simp)
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, a)) s := differentiableAt_id.prodMk (differentiableAt_const _)
    exact (hd.comp s hi).differentiableWithinAt
  refine ⟨?_, ?_⟩
  · intro a₀ ha₀
    have hq₀ := hq a₀ ha₀
    have hVcd : ContDiffAt ℂ 1 (fun v : ℂ × ℂ => ∫ t in (0 : ℝ)..1,
        ampB δ k F ψt (cpt ρ (t : ℂ)) v.2 * ((cpt ρ (t : ℂ)) / ((cpt ρ (t : ℂ)) ^ 2 - v.1)))
        (-(a₀ + ψt a₀ / (c : ℂ)), a₀) := by
      refine contDiffAt_cauchyOddP (H := fun p : ℂ × ℂ => ampB δ k F ψt p.1 p.2) hρ0 hq₀ ?_
      intro t
      exact (hsm δ k M Ψ F ψt hδ hδδ hk hFd hFb hψd hψb (cpt ρ (t : ℂ)) a₀
        (by rw [norm_cpt ρ hρ0.le]; exact hρr) (mem_ball_zero_iff.mp (hr_a a₀ ha₀))).2
    have hψ₀ : DifferentiableAt ℂ ψt a₀ := hψd.differentiableAt (isOpen_ball.mem_nhds (hr_a a₀ ha₀))
    have hqd : DifferentiableAt ℂ (fun a : ℂ => (-(a + ψt a / (c : ℂ)), a)) a₀ :=
      (((differentiableAt_id.add (hψ₀.div_const _)).neg).prodMk differentiableAt_id)
    have hcomp := DifferentiableAt.comp (g := fun v : ℂ × ℂ => ∫ t in (0 : ℝ)..1,
        ampB δ k F ψt (cpt ρ (t : ℂ)) v.2 * ((cpt ρ (t : ℂ)) / ((cpt ρ (t : ℂ)) ^ 2 - v.1)))
      (f := fun a : ℂ => (-(a + ψt a / (c : ℂ)), a)) a₀ (hVcd.differentiableAt (by simp)) hqd
    refine ((hcomp.const_mul (-Complex.I)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds ha₀] with a ha
    unfold gamma1Fun oddPartI
    rw [← cauchyOdd_eq hρ0 hρr (hHd a ha) (hq a ha)]
    rfl
  · intro a ha
    have hM : ∀ w ∈ ball (0 : ℂ) ρ, ‖ampB δ k F ψt w a‖ ≤ C * Real.exp (M + Ψ * r) := fun w hw =>
      (hsm δ k M Ψ F ψt hδ hδδ hk hFd hFb hψd hψb w a
        (lt_trans (mem_ball_zero_iff.mp hw) hρr) (mem_ball_zero_iff.mp (hr_a a ha))).1
    have hMr : ∀ w ∈ ball (0 : ℂ) r, ‖ampB δ k F ψt w a‖ ≤ C * Real.exp (M + Ψ * r) := fun w hw =>
      (hsm δ k M Ψ F ψt hδ hδδ hk hFd hFb hψd hψb w a (mem_ball_zero_iff.mp hw)
        (mem_ball_zero_iff.mp (hr_a a ha))).1
    exact norm_oddPartI_le hρ0 hρr (hHd a ha) hMr (hq a ha).le

/-- **`Γ_1` is holomorphic and bounded on `‖a‖ < gammaRad r`** (constants of `ampB_smooth`).  Class: proved. -/
theorem gamma1Fun_holo : ∃ r δ₀ C : ℝ, 0 < r ∧ 0 < δ₀ ∧ 0 < C ∧ Gamma1HoloAt r δ₀ C := by
  obtain ⟨r, δ₀, C, hr, hδ₀, hC, hsm⟩ := ampB_smooth
  exact ⟨r, δ₀, C, hr, hδ₀, hC, gamma1Fun_holo_of hr hsm⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gamma1Fun_holo_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gamma1Fun_holo_of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gamma1Fun_holo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gamma1Fun_holo

end FormalResearch.ModularBootstrap.FiveTerm
