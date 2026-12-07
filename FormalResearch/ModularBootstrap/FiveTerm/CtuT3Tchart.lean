module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuT3Core
public import FormalResearch.ModularBootstrap.FiveTerm.CtuT3Cauchy
public import FormalResearch.ModularBootstrap.FiveTerm.CtuT3Scaling

/-!
# `ctu:tip-kernel` (3): the `t`-chart assembly with explicit error (piece 6b)

`tchart_explicit`: `∫_{-T+s_0(-T)}^{S+s_0(S)} μ(t) A(σ(t)) dt = A_0 𝓕_as(S) + A_1 𝓖_as(S) + ∫_0^S μ̄ r dσ + (error)`, with
`μ(t) = κ k(κ t)`, `A(σ) = Re 𝒜(λσ)`, `s_0 = Re Ψ(λσ)/(λ c̃)`, `T = τ_0/(2λ)`, `σ(t)` any inverse of `σ ↦ σ + s_0(σ)` on `[-T, S]`, `Ψ, 𝒜`
holomorphic and bounded on `|τ| ≤ τ_0`; the error is `K` times the bracket of `CtuT3Core.core_finite_part` with
`B = 16 (λ/κ)²/τ_0²`, `ε_0 = κ M_Ψ/(λ c̃)`, `ε_1 = 2 M_Ψ/(τ_0 c̃)`, `a = -κT`, `b = κ S`.  Class: proved.
-/

@[expose] public section

open Set Metric MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuT3Tchart

open UpperA5WindowAiry UpperA5WindowFinitePart FormalResearch.Special UpperDesign CtuT3Freg CtuT3Chart CtuT3Kernel
  CtuT3Core CtuT3Cauchy CtuT3Scaling

/-- The explicit form of the `t`-chart assembly. -/
theorem tchart_explicit : ∃ K : ℝ, 0 ≤ K ∧ ∀ {τ₀ MΨ lamv c S T : ℝ} {Ψ 𝒜 : ℂ → ℂ} {ω : ℝ → ℝ},
    0 < τ₀ → 0 ≤ MΨ → 0 < lamv → 0 < c → T = τ₀ / (2 * lamv) → 11 ≤ kappaComb * T → 12 ≤ kappaComb * S → S ≤ T →
    kappaComb * MΨ / (lamv * c) ≤ 1 / 4 → 2 * MΨ / (τ₀ * c) ≤ 1 / 2 →
    DifferentiableOn ℂ Ψ (closedBall 0 τ₀) → (∀ z ∈ closedBall 0 τ₀, ‖Ψ z‖ ≤ MΨ) →
    DifferentiableOn ℂ 𝒜 (closedBall 0 τ₀) → (∀ z ∈ closedBall 0 τ₀, ‖𝒜 z‖ ≤ 1) →
    (∀ σ ∈ Icc (-T) S, ω (σ + s0 Ψ lamv c σ) = σ) →
    |(∫ t in (-T + s0 Ψ lamv c (-T))..(S + s0 Ψ lamv c S),
          kappaComb * airyWindowKernel (kappaComb * t) * (𝒜 ((lamv * ω t : ℝ) : ℂ)).re) -
        ((𝒜 0).re * Fas S + lamv * (deriv 𝒜 0).re * Gas S +
          ∫ σ in (0 : ℝ)..S, muBar σ * ((𝒜 ((lamv * σ : ℝ) : ℂ)).re - (𝒜 0).re - lamv * (deriv 𝒜 0).re * σ))| ≤
      K * (16 * (lamv / kappaComb) ^ 2 / τ₀ ^ 2 *
            (1 + Real.log (kappaComb * S) + kappaComb * MΨ / (lamv * c) * √(kappaComb * S)) +
          |(𝒜 0).re| * ((kappaComb * S) ^ (-(2) : ℝ) +
            kappaComb * MΨ / (lamv * c) * (kappaComb * S) ^ (-(3 / 2) : ℝ) + 1 / (-(kappaComb * T)) ^ 2) +
          |lamv / kappaComb * (deriv 𝒜 0).re| * (1 / (kappaComb * S) +
            kappaComb * MΨ / (lamv * c) * (kappaComb * S) ^ (-(1 / 2) : ℝ) +
            2 * MΨ / (τ₀ * c) * (1 + √(kappaComb * S)) + 1 / (-(kappaComb * T)) ^ 2)) := by
  obtain ⟨K, hK, hcore⟩ := core_finite_part
  refine ⟨K, hK, ?_⟩
  intro τ₀ MΨ lamv c S T Ψ 𝒜 ω hτ hMΨ hlam hc hT hTκ hSκ hST hε0 hε1 hΨd hΨb h𝒜d h𝒜b hω
  have hκ := kappaComb_pos
  set κ := kappaComb with hκdef
  have hS0 : 0 < S := by
    have : 0 < κ * S := by linarith
    exact pos_of_mul_pos_right this hκ.le |> fun h => by simpa using h
  have hT0 : 0 < T := by linarith
  have hlT : lamv * T = τ₀ / 2 := by rw [hT]; field_simp
  set ℓ := lamv / κ with hℓdef
  have hℓ0 : 0 < ℓ := by positivity
  have hu : ∀ w : ℝ, lamv * (w / κ) = ℓ * w := fun w => by rw [hℓdef]; ring
  have hlκ : ℓ * κ = lamv := by rw [hℓdef]; field_simp
  have hmem : ∀ w ∈ Icc (-(κ * T)) (κ * S), |ℓ * w| ≤ τ₀ / 2 := by
    intro w hw
    have h1 : |w| ≤ κ * T := abs_le.mpr ⟨by linarith [hw.1], by nlinarith [hw.2, hκ, hST]⟩
    rw [abs_mul, abs_of_pos hℓ0]
    calc ℓ * |w| ≤ ℓ * (κ * T) := mul_le_mul_of_nonneg_left h1 hℓ0.le
      _ = lamv * T := by rw [← mul_assoc, hlκ]
      _ = τ₀ / 2 := hlT
  have hballA := cauchy_jet (f := 𝒜) (R := τ₀) (M := 1) hτ h𝒜d h𝒜b
  have hballΨ := cauchy_jet (f := Ψ) (R := τ₀) (M := MΨ) hτ hΨd hΨb
  obtain ⟨hA1, hA2, hA3, hA4, hA5⟩ := hballA
  obtain ⟨hP1, hP2, hP3, hP4, hP5⟩ := hballΨ
  have hmem' : ∀ w ∈ Icc (-(κ * T)) (κ * S), |lamv * (w / κ)| ≤ τ₀ / 2 := fun w hw => by
    rw [hu]; exact hmem w hw
  have hlin : ∀ w : ℝ, HasDerivAt (fun w : ℝ => lamv * (w / κ)) ℓ w := fun w => by
    have := ((hasDerivAt_id w).div_const κ).const_mul lamv
    exact this.congr_deriv (by rw [hℓdef]; simp; ring)
  -- the amplitude
  have hdA : ∀ w ∈ Icc (-(κ * T)) (κ * S),
      HasDerivAt (fun w : ℝ => (𝒜 ((lamv * (w / κ) : ℝ) : ℂ)).re)
        (ℓ * (deriv 𝒜 ((lamv * (w / κ) : ℝ) : ℂ)).re) w := fun w hw => by
    have := (hA1 (lamv * (w / κ)) (hmem' w hw)).comp w (hlin w)
    exact this.congr_deriv (by ring)
  have hcA : ContinuousOn (fun w : ℝ => ℓ * (deriv 𝒜 ((lamv * (w / κ) : ℝ) : ℂ)).re) (Icc (-(κ * T)) (κ * S)) := by
    refine continuousOn_const.mul (hA2.comp (f := fun w : ℝ => lamv * (w / κ)) ?_ (fun w hw => ?_))
    · exact (continuous_const.mul (continuous_id.div_const κ)).continuousOn
    · have := hmem' w hw
      exact ⟨by linarith [(abs_le.mp this).1], (abs_le.mp this).2⟩
  have hrA1 : ∀ w ∈ Icc (-(κ * T)) (κ * S), |(𝒜 ((lamv * (w / κ) : ℝ) : ℂ)).re - (𝒜 0).re - (ℓ * (deriv 𝒜 0).re) * w| ≤
      16 * ℓ ^ 2 / τ₀ ^ 2 * w ^ 2 := fun w hw => by
    have := hA5 (lamv * (w / κ)) (hmem' w hw)
    rw [hu] at this ⊢
    have e1 : (𝒜 ((ℓ * w : ℝ) : ℂ)).re - (𝒜 0).re - (ℓ * (deriv 𝒜 0).re) * w =
        (𝒜 ((ℓ * w : ℝ) : ℂ)).re - (𝒜 0).re - (deriv 𝒜 0).re * (ℓ * w) := by ring
    rw [e1]
    refine this.trans (le_of_eq ?_)
    ring
  have hrA2 : ∀ w ∈ Icc (-(κ * T)) (κ * S), |ℓ * (deriv 𝒜 ((lamv * (w / κ) : ℝ) : ℂ)).re - ℓ * (deriv 𝒜 0).re| ≤
      16 * ℓ ^ 2 / τ₀ ^ 2 * |w| := fun w hw => by
    have := hA4 (lamv * (w / κ)) (hmem' w hw)
    rw [hu] at this ⊢
    have e1 : ℓ * (deriv 𝒜 ((ℓ * w : ℝ) : ℂ)).re - ℓ * (deriv 𝒜 0).re =
        ℓ * ((deriv 𝒜 ((ℓ * w : ℝ) : ℂ)).re - (deriv 𝒜 0).re) := by ring
    rw [e1, abs_mul, abs_of_pos hℓ0]
    calc ℓ * |(deriv 𝒜 ((ℓ * w : ℝ) : ℂ)).re - (deriv 𝒜 0).re| ≤ ℓ * (16 * 1 / τ₀ ^ 2 * |ℓ * w|) :=
          mul_le_mul_of_nonneg_left this hℓ0.le
      _ = _ := by rw [abs_mul, abs_of_pos hℓ0]; ring
  -- the chart shift
  have hdE : ∀ w ∈ Icc (-(κ * T)) (κ * S),
      HasDerivAt (fun w : ℝ => κ * ((Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re / (lamv * c)))
        ((deriv Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re / c) w := fun w hw => by
    have := ((hP1 (lamv * (w / κ)) (hmem' w hw)).comp w (hlin w)).div_const (lamv * c) |>.const_mul κ
    refine this.congr_deriv ?_
    rw [hℓdef]; field_simp
  have hcE : ContinuousOn (fun w : ℝ => (deriv Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re / c) (Icc (-(κ * T)) (κ * S)) := by
    refine (hP2.comp (f := fun w : ℝ => lamv * (w / κ)) ?_ (fun w hw => ?_)).div_const c
    · exact (continuous_const.mul (continuous_id.div_const κ)).continuousOn
    · have := hmem' w hw
      exact ⟨by linarith [(abs_le.mp this).1], (abs_le.mp this).2⟩
  have hbE : ∀ w ∈ Icc (-(κ * T)) (κ * S), |κ * ((Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re / (lamv * c))| ≤
      κ * MΨ / (lamv * c) := fun w hw => by
    have hz : ‖Ψ ((lamv * (w / κ) : ℝ) : ℂ)‖ ≤ MΨ := by
      refine hΨb _ ?_
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      linarith [hmem' w hw]
    have h1 : |(Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re| ≤ MΨ := (Complex.abs_re_le_norm _).trans hz
    rw [abs_mul, abs_of_pos hκ, abs_div, abs_of_pos (by positivity : 0 < lamv * c)]
    calc κ * (|(Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re| / (lamv * c)) ≤ κ * (MΨ / (lamv * c)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity)) hκ.le
      _ = _ := by ring
  have hbE' : ∀ w ∈ Icc (-(κ * T)) (κ * S), |(deriv Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re / c| ≤ 2 * MΨ / (τ₀ * c) := fun w hw => by
    have := hP3 (lamv * (w / κ)) (hmem' w hw)
    rw [abs_div, abs_of_pos hc]
    calc |(deriv Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re| / c ≤ (2 * MΨ / τ₀) / c :=
          div_le_div_of_nonneg_right this hc.le
      _ = _ := by field_simp
  have hmain := hcore (a := -(κ * T)) (b := κ * S) (ε₀ := κ * MΨ / (lamv * c)) (ε₁ := 2 * MΨ / (τ₀ * c))
    (B := 16 * ℓ ^ 2 / τ₀ ^ 2) (Ā₀ := (𝒜 0).re) (Ā₁ := ℓ * (deriv 𝒜 0).re)
    (e := fun w : ℝ => κ * ((Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re / (lamv * c)))
    (e' := fun w : ℝ => (deriv Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re / c)
    (Ā := fun w : ℝ => (𝒜 ((lamv * (w / κ) : ℝ) : ℂ)).re)
    (Ā' := fun w : ℝ => ℓ * (deriv 𝒜 ((lamv * (w / κ) : ℝ) : ℂ)).re)
    (by linarith) hSκ (by positivity) hε0 (by positivity) hε1 (by positivity)
    hdE hcE hbE hbE' hdA hcA hrA1 hrA2
  -- bridge: the integral
  have hab : -(κ * T) ≤ κ * S := by linarith
  have hderE : ∀ w ∈ Icc (-(κ * T)) (κ * S),
      HasDerivAt (fun w : ℝ => κ * ((Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re / (lamv * c)))
        ((deriv Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re / c) w := hdE
  have hE1 : (∫ t in (-T + s0 Ψ lamv c (-T))..(S + s0 Ψ lamv c S),
        κ * airyWindowKernel (κ * t) * (𝒜 ((lamv * ω t : ℝ) : ℂ)).re) =
      ∫ w in (-(κ * T))..(κ * S), airyWindowKernel (w + κ * ((Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re / (lamv * c))) *
        (1 + (deriv Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re / c) * (𝒜 ((lamv * (w / κ) : ℝ) : ℂ)).re := by
    set F : ℝ → ℝ := fun u => (𝒜 ((lamv * ω u : ℝ) : ℂ)).re with hF
    set k : ℝ → ℝ := airyWindowKernel with hk
    have hcomp := intervalIntegral.integral_comp_mul_left (a := -T + s0 Ψ lamv c (-T)) (b := S + s0 Ψ lamv c S)
      (fun v : ℝ => k v * F (v / κ)) hκ.ne'
    have h1 : (∫ t in (-T + s0 Ψ lamv c (-T))..(S + s0 Ψ lamv c S), κ * k (κ * t) * F t) =
        ∫ v in (κ * (-T + s0 Ψ lamv c (-T)))..(κ * (S + s0 Ψ lamv c S)), k v * F (v / κ) := by
      have e1 : (fun t : ℝ => κ * k (κ * t) * F t) = fun t => κ * ((fun v : ℝ => k v * F (v / κ)) (κ * t)) := by
        funext t
        simp only
        rw [show κ * t / κ = t by field_simp]; ring
      rw [e1, intervalIntegral.integral_const_mul, hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
    rw [h1]
    -- the chart
    have hxa : κ * (-T + s0 Ψ lamv c (-T)) = -(κ * T) + κ * ((Ψ ((lamv * (-(κ * T) / κ) : ℝ) : ℂ)).re / (lamv * c)) := by
      have : -(κ * T) / κ = -T := by field_simp
      rw [this]; unfold s0; ring
    have hyb : κ * (S + s0 Ψ lamv c S) = κ * S + κ * ((Ψ ((lamv * (κ * S / κ) : ℝ) : ℂ)).re / (lamv * c)) := by
      have : κ * S / κ = S := by field_simp
      rw [this]; unfold s0; ring
    rw [hxa, hyb]
    have hsub := chart_subst (a := -(κ * T)) (b := κ * S) (e := fun w : ℝ => κ * ((Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re / (lamv * c)))
      (e' := fun w : ℝ => (deriv Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re / c) hab hdE
      (fun w hw => (hbE' w hw).trans hε1 |> fun h => by
        refine h.trans ?_
        norm_num) (fun v => k v * F (v / κ))
    have hsub' : (∫ v in (-(κ * T) + κ * ((Ψ ((lamv * (-(κ * T) / κ) : ℝ) : ℂ)).re / (lamv * c)))..
          (κ * S + κ * ((Ψ ((lamv * (κ * S / κ) : ℝ) : ℂ)).re / (lamv * c))), k v * F (v / κ)) = _ := hsub
    rw [hsub']
    refine intervalIntegral.integral_congr (fun w hw => ?_)
    rw [uIcc_of_le hab] at hw
    have hσ : w / κ ∈ Icc (-T) S := ⟨by
        rw [le_div_iff₀ hκ]; linarith [hw.1], by rw [div_le_iff₀ hκ]; linarith [hw.2]⟩
    have h2 : (w + κ * ((Ψ ((lamv * (w / κ) : ℝ) : ℂ)).re / (lamv * c))) / κ = w / κ + s0 Ψ lamv c (w / κ) := by
      unfold s0; field_simp
    rw [h2]
    simp only [hF]
    rw [hω (w / κ) hσ]
    ring
  have hE2 : (𝒜 0).re * Fas S + lamv * (deriv 𝒜 0).re * Gas S +
      (∫ σ in (0 : ℝ)..S, muBar σ * ((𝒜 ((lamv * σ : ℝ) : ℂ)).re - (𝒜 0).re - lamv * (deriv 𝒜 0).re * σ)) =
      airyWindowFinitePart (fun w : ℝ => (𝒜 ((lamv * (w / κ) : ℝ) : ℂ)).re) (𝒜 0).re (ℓ * (deriv 𝒜 0).re) (κ * S) := by
    rw [finitePart_eq, P0_kappa hS0, P1_kappa hS0]
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := S)
      (fun v : ℝ => ((𝒜 ((lamv * (v / κ) : ℝ) : ℂ)).re - (𝒜 0).re - ℓ * (deriv 𝒜 0).re * v) * airyWindowDensity v)
      hκ.ne'
    rw [mul_zero] at hcomp
    have hIv : (∫ v in (0 : ℝ)..(κ * S), ((𝒜 ((lamv * (v / κ) : ℝ) : ℂ)).re - (𝒜 0).re - ℓ * (deriv 𝒜 0).re * v) *
        airyWindowDensity v) = κ * ∫ x in (0 : ℝ)..S, ((𝒜 ((lamv * (κ * x / κ) : ℝ) : ℂ)).re - (𝒜 0).re -
          ℓ * (deriv 𝒜 0).re * (κ * x)) * airyWindowDensity (κ * x) := by
      rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
    have hIσ : (∫ σ in (0 : ℝ)..S, muBar σ * ((𝒜 ((lamv * σ : ℝ) : ℂ)).re - (𝒜 0).re - lamv * (deriv 𝒜 0).re * σ)) =
        κ * ∫ x in (0 : ℝ)..S, ((𝒜 ((lamv * (κ * x / κ) : ℝ) : ℂ)).re - (𝒜 0).re -
          ℓ * (deriv 𝒜 0).re * (κ * x)) * airyWindowDensity (κ * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [uIcc_of_le hS0.le] at hx
      have h1 : κ * x / κ = x := by field_simp
      have h2 : ℓ * (deriv 𝒜 0).re * (κ * x) = lamv * (deriv 𝒜 0).re * x := by
        rw [hℓdef]; field_simp
      simp only [h1, h2]
      rw [← muBar_eq_nonneg hx.1]
      ring
    rw [hIv, hIσ]
    have h3 : ℓ * (deriv 𝒜 0).re * (κ * Gas S) = lamv * (deriv 𝒜 0).re * Gas S := by
      rw [hℓdef]; field_simp
    rw [h3]
  rw [hE1, hE2]
  exact hmain

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.CtuT3Tchart.tchart_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tchart_explicit

end FormalResearch.ModularBootstrap.FiveTerm.CtuT3Tchart
