module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperAmpExplicit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEvenPartParam

/-!
# The shifted even amplitude `Γ(a) = B_e(-â; a)` is holomorphic in `a` (C11 (2), `cts:regI-vdC`; `E4`)

`Γ(a) = evenPart (ampB δ k F ψ · a) (-(a + ψ(a)/c))`, `â = a + ψ(a)/c` with a holomorphic phase `ψ`.  By the explicit amplitude
(`ampB_smooth`), the parametric Cauchy integral (`contDiffAt_cauchyEvenP`) and the chain rule, `Γ` is holomorphic on a disc
`‖a‖ < gammaRad r` and bounded there, so Cauchy's estimate bounds `Γ'`.  This is the `a`-regularity behind `|C_pre'| ≤ C`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit FormalResearch.EvenPartParam

/-- The radius of validity in `a`: `min (r/4) (r²/32)`. -/
noncomputable def gammaRad (r : ℝ) : ℝ := min (r / 4) (r ^ 2 / 32)

/-- `Γ(a) = B_e(-â; a)`, `â = a + ψ(a)/c`, the even part of the explicit amplitude at `q = -â`. -/
noncomputable def gammaFun (δ k c : ℝ) (F ψt : ℂ → ℂ) (a : ℂ) : ℂ :=
  evenPart (fun s => ampB δ k F ψt s a) (-(a + ψt a / (c : ℂ)))

lemma gammaRad_pos {r : ℝ} (hr : 0 < r) : 0 < gammaRad r := lt_min (by positivity) (by positivity)

lemma gammaRad_le_quarter (r : ℝ) : gammaRad r ≤ r / 4 := min_le_left _ _
lemma gammaRad_le_sq (r : ℝ) : gammaRad r ≤ r ^ 2 / 32 := min_le_right _ _

/-- The conclusion of `ampB_smooth` for given constants `r, δ₀, C` (so that its constants can be shared by later results). -/
def AmpBSmoothAt (r δ₀ C : ℝ) : Prop :=
  ∀ (δ k M Ψ : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψ (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψ a‖ ≤ Ψ) →
      ∀ s a : ℂ, ‖s‖ < r → ‖a‖ < r →
        ‖ampB δ k F ψ s a‖ ≤ C * Real.exp (M + Ψ * r) ∧
        ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampB δ k F ψ p.1 p.2) (s, a)

/-- The conclusion of `gammaFun_holo` for given constants. -/
def GammaHoloAt (r δ₀ C : ℝ) : Prop :=
  ∀ (δ k M Ψ c : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k → 0 < c → Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
      DifferentiableOn ℂ (gammaFun δ k c F ψt) (ball (0 : ℂ) (gammaRad r)) ∧
      ∀ a ∈ ball (0 : ℂ) (gammaRad r), ‖gammaFun δ k c F ψt a‖ ≤ C * Real.exp (M + Ψ * r)

/-- **`Γ` is holomorphic and bounded on `‖a‖ < gammaRad r`**, for any constants `r, δ₀, C` of `ampB_smooth`.
Class: proved. -/
theorem gammaFun_holo_of {r δ₀ C : ℝ} (hr : 0 < r) (hsm : AmpBSmoothAt r δ₀ C) : GammaHoloAt r δ₀ C := by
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
        ampB δ k F ψt (cpt ρ (t : ℂ)) v.2 * ((cpt ρ (t : ℂ)) ^ 2 / ((cpt ρ (t : ℂ)) ^ 2 - v.1)))
        (-(a₀ + ψt a₀ / (c : ℂ)), a₀) := by
      refine contDiffAt_cauchyEvenP (H := fun p : ℂ × ℂ => ampB δ k F ψt p.1 p.2) hρ0 hq₀ ?_
      intro t
      exact (hsm δ k M Ψ F ψt hδ hδδ hk hFd hFb hψd hψb (cpt ρ (t : ℂ)) a₀
        (by rw [norm_cpt ρ hρ0.le]; exact hρr) (mem_ball_zero_iff.mp (hr_a a₀ ha₀))).2
    have hψ₀ : DifferentiableAt ℂ ψt a₀ := hψd.differentiableAt (isOpen_ball.mem_nhds (hr_a a₀ ha₀))
    have hqd : DifferentiableAt ℂ (fun a : ℂ => (-(a + ψt a / (c : ℂ)), a)) a₀ :=
      (((differentiableAt_id.add (hψ₀.div_const _)).neg).prodMk differentiableAt_id)
    have hcomp := DifferentiableAt.comp (g := fun v : ℂ × ℂ => ∫ t in (0 : ℝ)..1,
        ampB δ k F ψt (cpt ρ (t : ℂ)) v.2 * ((cpt ρ (t : ℂ)) ^ 2 / ((cpt ρ (t : ℂ)) ^ 2 - v.1)))
      (f := fun a : ℂ => (-(a + ψt a / (c : ℂ)), a)) a₀ (hVcd.differentiableAt (by simp)) hqd
    refine (hcomp.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds ha₀] with a ha
    unfold gammaFun
    rw [← cauchyEven_eq hρ0 hρr (hHd a ha) (hq a ha)]
    rfl
  · intro a ha
    have hM : ∀ w ∈ ball (0 : ℂ) ρ, ‖ampB δ k F ψt w a‖ ≤ C * Real.exp (M + Ψ * r) := fun w hw =>
      (hsm δ k M Ψ F ψt hδ hδδ hk hFd hFb hψd hψb w a
        (lt_trans (mem_ball_zero_iff.mp hw) hρr) (mem_ball_zero_iff.mp (hr_a a ha))).1
    exact norm_evenPart_le hρ0 hM (mem_ball_zero_iff.mpr (hq a ha))

/-- **`Γ` is holomorphic and bounded on `‖a‖ < gammaRad r`.**  Class: proved. -/
theorem gammaFun_holo : ∃ r δ₀ C : ℝ, 0 < r ∧ 0 < δ₀ ∧ 0 < C ∧
    ∀ (δ k M Ψ c : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k → 0 < c → Ψ ≤ c * gammaRad r →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
      DifferentiableOn ℂ (gammaFun δ k c F ψt) (ball (0 : ℂ) (gammaRad r)) ∧
      ∀ a ∈ ball (0 : ℂ) (gammaRad r), ‖gammaFun δ k c F ψt a‖ ≤ C * Real.exp (M + Ψ * r) := by
  obtain ⟨r, δ₀, C, hr, hδ₀, hC, hsm⟩ := ampB_smooth
  exact ⟨r, δ₀, C, hr, hδ₀, hC, gammaFun_holo_of hr hsm⟩

/-- Cauchy estimate for `Γ'`: on `‖a‖ < ra/2`, `‖Γ'(a)‖ ≤ 2 B / ra`. -/
lemma norm_deriv_le_of_holo {Γ : ℂ → ℂ} {ra B : ℝ} (hra : 0 < ra)
    (hd : DifferentiableOn ℂ Γ (ball (0 : ℂ) ra)) (hB : ∀ a ∈ ball (0 : ℂ) ra, ‖Γ a‖ ≤ B) {a : ℂ}
    (ha : ‖a‖ < ra / 2) : ‖deriv Γ a‖ ≤ B / (ra / 2) := by
  have hsub : closedBall a (ra / 2) ⊆ ball (0 : ℂ) ra := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    calc ‖z‖ = ‖(z - a) + a‖ := by ring_nf
      _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
      _ < ra / 2 + ra / 2 := add_lt_add_of_le_of_lt hz ha
      _ = ra := by ring
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ ?_
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball a (by positivity)]
    exact hd.mono hsub
  · intro z hz
    exact hB z (hsub (sphere_subset_closedBall hz))

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gammaFun_holo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gammaFun_holo

end FormalResearch.ModularBootstrap.FiveTerm
