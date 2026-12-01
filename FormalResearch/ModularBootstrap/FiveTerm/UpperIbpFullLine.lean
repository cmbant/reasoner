module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpC11Tail
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# From the segment `Γ_Ai` to the full Airy line (S6 of the C11 tail estimate)

C11 (2), `cts:regI-vdC`.  **Proved.**  The cubic exponential on the line `Im s = d`, `s = x + id`, has
`|e^{iλ(a s + s³/3)}| = e^{-λ d (a + x² - d²/3)}`.  For `d = s₁/2`, `a ≥ -s₁²/2` and `|x| ≥ s₁` this is at most
`e^{-(5/12) κ s₁²} e^{-κ (|x| - s₁)²}` (`κ = λ d`), so the part of any amplitude `G` of polynomial growth
`|G(x + id)| ≤ W (1 + x²)` outside `[-s₁, s₁]` contributes at most `2 W (1 + 2 s₁² + 4/κ) √(2π/κ) e^{-(5/12)κ s₁²}`.
`upperIbp_c11_tail_fullLine` combines this with `upperIbp_c11_tail_concrete`: for any such global model `G` equal to the
`s`-chart amplitude on the segment, the real-line tail integral equals the **full-line** integral
`∫_ℝ G(x + i s₁/2) e^{iλ(a s + s³/3)} dx` (to which the Laplace-Airy identities `UpperCfuAiryTerms` apply) up to the
`O(λ⁻²)` remainder and exponentially small terms (the far-end boundary terms `F_g(P₀^±)`, `F_H(P₀^±)` are already in
`‖E‖`, the outer pieces of the line are the new exponentially small terms).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

noncomputable section

/-- The modulus of the cubic exponential on the horizontal line `Im s = d`. -/
lemma norm_exp_cubic_line (lam a d x : ℝ) :
    ‖Complex.exp (Complex.I * (lam : ℂ) * ((a : ℂ) * ((x : ℂ) + (d : ℂ) * Complex.I) +
        ((x : ℂ) + (d : ℂ) * Complex.I) ^ 3 / 3))‖ = Real.exp (-(lam * (d * (a + x ^ 2 - d ^ 2 / 3)))) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [pow_succ, pow_zero, one_mul, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im]
  ring

/-- `(1 + 2 s² + 2 y²) e^{-κ y²} ≤ (1 + 2 s² + 4/κ) e^{-(κ/2) y²}`. -/
lemma gauss_aux {κ : ℝ} (hκ : 0 < κ) (s y : ℝ) :
    (1 + 2 * s ^ 2 + 2 * y ^ 2) * Real.exp (-(κ * y ^ 2)) ≤
      (1 + 2 * s ^ 2 + 4 / κ) * Real.exp (-(κ / 2 * y ^ 2)) := by
  have hE : Real.exp (-(κ * y ^ 2)) = Real.exp (-(κ / 2 * y ^ 2)) * Real.exp (-(κ / 2 * y ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : (κ / 2 * y ^ 2) ≤ Real.exp (κ / 2 * y ^ 2) := by
    have := Real.add_one_le_exp (κ / 2 * y ^ 2); linarith only [this]
  have h2 : κ / 2 * y ^ 2 * Real.exp (-(κ / 2 * y ^ 2)) ≤ 1 := by
    have hpos : 0 < Real.exp (κ / 2 * y ^ 2) := Real.exp_pos _
    have : Real.exp (-(κ / 2 * y ^ 2)) = 1 / Real.exp (κ / 2 * y ^ 2) := by
      rw [Real.exp_neg, one_div]
    rw [this, mul_one_div, div_le_one hpos]; exact h1
  have h3 : 2 * y ^ 2 * Real.exp (-(κ / 2 * y ^ 2)) ≤ 4 / κ := by
    rw [le_div_iff₀ hκ]; nlinarith only [h2]
  have hP : 0 < Real.exp (-(κ / 2 * y ^ 2)) := Real.exp_pos _
  rw [hE]
  have hP1 : Real.exp (-(κ / 2 * y ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ κ / 2 * y ^ 2 := by positivity
    linarith only [this])
  have hnn : 0 ≤ 1 + 2 * s ^ 2 := by positivity
  have a1 : (1 + 2 * s ^ 2) * Real.exp (-(κ / 2 * y ^ 2)) * Real.exp (-(κ / 2 * y ^ 2)) ≤
      (1 + 2 * s ^ 2) * Real.exp (-(κ / 2 * y ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hP1 (mul_nonneg hnn hP.le)
    simpa only [mul_one] using this
  calc (1 + 2 * s ^ 2 + 2 * y ^ 2) * (Real.exp (-(κ / 2 * y ^ 2)) * Real.exp (-(κ / 2 * y ^ 2)))
      = (1 + 2 * s ^ 2) * Real.exp (-(κ / 2 * y ^ 2)) * Real.exp (-(κ / 2 * y ^ 2)) +
        (2 * y ^ 2 * Real.exp (-(κ / 2 * y ^ 2))) * Real.exp (-(κ / 2 * y ^ 2)) := by ring
    _ ≤ (1 + 2 * s ^ 2) * Real.exp (-(κ / 2 * y ^ 2)) + 4 / κ * Real.exp (-(κ / 2 * y ^ 2)) :=
        add_le_add a1 (mul_le_mul_of_nonneg_right h3 hP.le)
    _ = (1 + 2 * s ^ 2 + 4 / κ) * Real.exp (-(κ / 2 * y ^ 2)) := by ring

/-- A Gaussian majorant on a measurable set gives integrability and a bound. -/
lemma gauss_majorant {Φ : ℝ → ℂ} {S : Set ℝ} {K b t : ℝ} (hb : 0 < b) (hK : 0 ≤ K) (hS : MeasurableSet S)
    (hmeas : AEStronglyMeasurable Φ (volume.restrict S))
    (hΦ : ∀ x ∈ S, ‖Φ x‖ ≤ K * Real.exp (-(b * (x - t) ^ 2))) :
    IntegrableOn Φ S ∧ ‖∫ x in S, Φ x‖ ≤ K * √(π / b) := by
  have hg : Integrable (fun x : ℝ => K * Real.exp (-(b * (x - t) ^ 2))) := by
    have := ((integrable_exp_neg_mul_sq hb).comp_sub_right t).const_mul K
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [neg_mul]
  have hint : ∫ x : ℝ, K * Real.exp (-(b * (x - t) ^ 2)) = K * √(π / b) := by
    rw [integral_const_mul]
    congr 1
    have := integral_sub_right_eq_self (μ := volume) (fun x : ℝ => Real.exp (-b * x ^ 2)) t
    simp only [neg_mul] at this
    rw [this]
    simpa only [neg_mul] using integral_gaussian b
  have hae : ∀ᵐ x ∂(volume.restrict S), ‖Φ x‖ ≤ K * Real.exp (-(b * (x - t) ^ 2)) :=
    (ae_restrict_iff' hS).mpr (Eventually.of_forall hΦ)
  have hi : IntegrableOn Φ S := Integrable.mono' hg.integrableOn hmeas hae
  refine ⟨hi, ?_⟩
  calc ‖∫ x in S, Φ x‖ ≤ ∫ x in S, K * Real.exp (-(b * (x - t) ^ 2)) :=
        norm_integral_le_of_norm_le hg.integrableOn hae
    _ ≤ ∫ x : ℝ, K * Real.exp (-(b * (x - t) ^ 2)) :=
        setIntegral_le_integral hg (Eventually.of_forall fun x => by positivity)
    _ = K * √(π / b) := hint

/-- **Pointwise outer bound.**  On the line `Im s = s₁/2` for `|x| ≥ s₁`, `a ≥ -s₁²/2`, `λ > 0`, an amplitude value `gv` with
`‖gv‖ ≤ W (1 + x²)` gives `‖gv e^{iλ(a s + s³/3)}‖ ≤ K e^{-(κ/2)(|x| - s₁)²}` with `κ = λ s₁/2` and
`K = W e^{-(5/12) κ s₁²} (1 + 2 s₁² + 4/κ)`. -/
lemma line_tail_pointwise {lam a s₁ W x : ℝ} {gv : ℂ} (hlam : 0 < lam) (hs₁ : 0 < s₁)
    (hah : -(s₁ ^ 2 / 2) ≤ a) (hx : s₁ ≤ |x|) (hW : 0 ≤ W) (hG : ‖gv‖ ≤ W * (1 + x ^ 2)) :
    ‖gv * Complex.exp (Complex.I * (lam : ℂ) * ((a : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
        ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3))‖ ≤
      (W * Real.exp (-(lam * (s₁ / 2) * (5 / 12 * s₁ ^ 2))) * (1 + 2 * s₁ ^ 2 + 4 / (lam * (s₁ / 2)))) *
        Real.exp (-(lam * (s₁ / 2) / 2 * (|x| - s₁) ^ 2)) := by
  have hκ : 0 < lam * (s₁ / 2) := by positivity
  set κ : ℝ := lam * (s₁ / 2) with hκdef
  set y : ℝ := |x| - s₁ with hy
  have hy0 : 0 ≤ y := by rw [hy]; linarith only [hx]
  have hx2 : x ^ 2 = (s₁ + y) ^ 2 := by
    rw [← sq_abs x, hy]; ring
  rw [norm_mul, norm_exp_cubic_line]
  have hexp : Real.exp (-(lam * (s₁ / 2 * (a + x ^ 2 - (s₁ / 2) ^ 2 / 3)))) ≤
      Real.exp (-(κ * (5 / 12 * s₁ ^ 2))) * Real.exp (-(κ * y ^ 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 5 / 12 * s₁ ^ 2 + y ^ 2 ≤ a + x ^ 2 - (s₁ / 2) ^ 2 / 3 := by
      rw [hx2]; nlinarith only [hah, mul_nonneg hs₁.le hy0]
    have h2 : lam * (s₁ / 2 * (a + x ^ 2 - (s₁ / 2) ^ 2 / 3)) =
        κ * (a + x ^ 2 - (s₁ / 2) ^ 2 / 3) := by rw [hκdef]; ring
    rw [h2]
    nlinarith only [mul_le_mul_of_nonneg_left h1 hκ.le]
  have hx2' : 1 + x ^ 2 ≤ 1 + 2 * s₁ ^ 2 + 2 * y ^ 2 := by
    rw [hx2]; nlinarith only [sq_nonneg (s₁ - y)]
  have hE0 : 0 ≤ Real.exp (-(κ * (5 / 12 * s₁ ^ 2))) * Real.exp (-(κ * y ^ 2)) := by positivity
  calc ‖gv‖ * Real.exp (-(lam * (s₁ / 2 * (a + x ^ 2 - (s₁ / 2) ^ 2 / 3))))
      ≤ (W * (1 + x ^ 2)) * (Real.exp (-(κ * (5 / 12 * s₁ ^ 2))) * Real.exp (-(κ * y ^ 2))) :=
        mul_le_mul hG hexp (Real.exp_pos _).le (by positivity)
    _ ≤ (W * (1 + 2 * s₁ ^ 2 + 2 * y ^ 2)) * (Real.exp (-(κ * (5 / 12 * s₁ ^ 2))) * Real.exp (-(κ * y ^ 2))) := by
        gcongr
    _ = W * Real.exp (-(κ * (5 / 12 * s₁ ^ 2))) * ((1 + 2 * s₁ ^ 2 + 2 * y ^ 2) * Real.exp (-(κ * y ^ 2))) := by
        ring
    _ ≤ W * Real.exp (-(κ * (5 / 12 * s₁ ^ 2))) * ((1 + 2 * s₁ ^ 2 + 4 / κ) * Real.exp (-(κ / 2 * y ^ 2))) := by
        exact mul_le_mul_of_nonneg_left (gauss_aux hκ s₁ y) (by positivity)
    _ = _ := by ring

/-- **C11 tail on the full Airy line.**  Class: proved.  With `r, η₀, δ₀, s₁, C_R, C_P, c` as in
`upperIbp_c11_tail_concrete`, let `G` be a global model amplitude on the line `Im s = s₁/2` that is continuous, has
polynomial growth `‖G(x + i s₁/2)‖ ≤ W_g (1 + x²)`, and equals the `s`-chart amplitude `ampG` on `|x| ≤ s₁`.  Then the real-line
tail integral equals the **full-line** integral `∫_ℝ G(x + i s₁/2) e^{iλ(a s + s³/3)} dx` plus `E` with
`‖E‖ ≤ C_R/λ² + (C_P (λ⁻¹ + λ⁻²) + 2 W_g (1 + 2 s₁² + 4/κ) √(π/(κ/2))) e^{-cλ}`, `κ = λ s₁/2`. -/
theorem upperIbp_c11_tail_fullLine (M Ψ : ℝ) :
    ∃ rbar η₀ δ₀ : ℝ, 0 < rbar ∧ 0 < η₀ ∧ 0 < δ₀ ∧ ∀ r : ℝ, 0 < r → r ≤ rbar → ∀ s₁ : ℝ, 0 < s₁ → s₁ ≤ 1 → 2 * s₁ < r →
      ∃ CR CP c : ℝ, 0 ≤ CR ∧ 0 ≤ CP ∧ 0 < c ∧
      ∀ (δ k lam a ψ Wg : ℝ) (F ψt G : ℂ → ℂ), 0 < δ → δ < δ₀ → etaDelta δ < η₀ → 0 < k → 0 < lam →
        |a| ≤ s₁ ^ 2 / 4 → DifferentiableOn ℂ F (bandUpper (1 / 8)) →
        (∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) →
        DifferentiableOn ℂ ψt (ball (0 : ℂ) r) → (∀ a' ∈ ball (0 : ℂ) r, ‖ψt a'‖ ≤ Ψ) →
        ψt (a : ℂ) = (ψ : ℂ) → 0 ≤ Wg →
        Continuous (fun x : ℝ => G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I)) →
        (∀ x : ℝ, ‖G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ Wg * (1 + x ^ 2)) →
        (∀ x ∈ Icc (-s₁) s₁, G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) =
          ampG δ k F ψt a (sigmaDelta δ a) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I)) →
        ∃ E : ℂ,
          ((∫ u in Iic (virVr a (-s₁)), starRingEnd ℂ (upperAmp δ F k ((u : ℂ) + Complex.I / 2)) *
                Complex.exp (Complex.I * ((lam * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ))) +
            (∫ u in virVr a (-s₁)..virVr a s₁, starRingEnd ℂ (upperAmp δ F k ((u : ℂ) + Complex.I / 2)) *
                Complex.exp (Complex.I * ((lam * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ))) +
            ∫ u in Ioi (virVr a s₁), starRingEnd ℂ (upperAmp δ F k ((u : ℂ) + Complex.I / 2)) *
                Complex.exp (Complex.I * ((lam * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ))) =
          (∫ x : ℝ, G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (Complex.I * lam * ((a : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
                ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3))) + E ∧
          ‖E‖ ≤ CR / lam ^ 2 + (CP * (1 / lam + 1 / lam ^ 2) +
              2 * Wg * ((1 + 2 * s₁ ^ 2 + 4 / (lam * (s₁ / 2))) * √(π / (lam * (s₁ / 2) / 2)))) *
            Real.exp (-(lam * c)) := by
  obtain ⟨rbar, η₀, δ₀, hr, hη₀, hδ₀, H⟩ := upperIbp_c11_tail_concrete M Ψ
  refine ⟨rbar, η₀, δ₀, hr, hη₀, hδ₀, fun r hr0 hrle s₁ hs₁ hs₁1 hs₁r => ?_⟩
  obtain ⟨CR, CP, c, hCR, hCP, hcdef, H2⟩ := H r hr0 hrle s₁ hs₁ hs₁1 hs₁r
  have hc0 : 0 < c := by rw [hcdef]; positivity
  refine ⟨CR, CP, c, hCR, hCP, hc0, ?_⟩
  intro δ k lam a ψ Wg F ψt G hδ hδδ hη hk hlam ha hFd hFb hψd hψb hψ hWg hGc hGb hGg
  obtain ⟨E, hEeq, hEb⟩ := H2 δ k lam a ψ F ψt hδ hδδ hη hk hlam ha hFd hFb hψd hψb hψ
  have hah : -(s₁ ^ 2 / 2) ≤ a := by have := neg_abs_le a; nlinarith only [this, ha, sq_nonneg s₁]
  have hκ : 0 < lam * (s₁ / 2) := by positivity
  have hb : 0 < lam * (s₁ / 2) / 2 := by positivity
  set Φ : ℝ → ℂ := fun x : ℝ => G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (Complex.I * lam * ((a : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
        ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3)) with hΦ
  have hΦc : Continuous Φ := hGc.mul (by fun_prop)
  obtain ⟨K, hK0, hKdef⟩ : ∃ K : ℝ, 0 ≤ K ∧ K = Wg * Real.exp (-(lam * (s₁ / 2) * (5 / 12 * s₁ ^ 2))) *
      (1 + 2 * s₁ ^ 2 + 4 / (lam * (s₁ / 2))) := ⟨_, by positivity, rfl⟩
  have hpt : ∀ x : ℝ, s₁ ≤ |x| → ‖Φ x‖ ≤ K * Real.exp (-(lam * (s₁ / 2) / 2 * (|x| - s₁) ^ 2)) := by
    intro x hx
    rw [hKdef]
    exact line_tail_pointwise hlam hs₁ hah hx hWg (hGb x)
  have hR := gauss_majorant (Φ := Φ) (S := Ioi s₁) (K := K) (b := lam * (s₁ / 2) / 2) (t := s₁) hb hK0
    measurableSet_Ioi hΦc.aestronglyMeasurable.restrict (fun x hx => by
      have hx' : s₁ < x := hx
      have := hpt x (by rw [abs_of_pos (hs₁.trans hx')]; exact hx'.le)
      rwa [abs_of_pos (hs₁.trans hx')] at this)
  have hL := gauss_majorant (Φ := Φ) (S := Iic (-s₁)) (K := K) (b := lam * (s₁ / 2) / 2) (t := -s₁) hb hK0
    measurableSet_Iic hΦc.aestronglyMeasurable.restrict (fun x hx => by
      have hx' : x ≤ -s₁ := hx
      have := hpt x (by rw [abs_of_neg (by linarith only [hx', hs₁])]; linarith only [hx'])
      rw [abs_of_neg (by linarith only [hx', hs₁])] at this
      have e : (-x - s₁) ^ 2 = (x - -s₁) ^ 2 := by ring
      rwa [e] at this)
  have hmid : IntegrableOn Φ (Ioc (-s₁) s₁) := hΦc.integrableOn_Ioc
  have hIoi : IntegrableOn Φ (Ioi (-s₁)) := by
    have := hmid.union hR.1
    rwa [Ioc_union_Ioi_eq_Ioi (by linarith only [hs₁])] at this
  have h1 := intervalIntegral.integral_Iic_add_Ioi hL.1 hIoi
  have h2 := intervalIntegral.integral_interval_add_Ioi hIoi hR.1
  have hTop : (∫ x in (-s₁)..s₁, ampG δ k F ψt a (sigmaDelta δ a) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (Complex.I * lam * ((a : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
        ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3))) = ∫ x in (-s₁)..s₁, Φ x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith only [hs₁])] at hx
    simp only [hΦ]
    rw [hGg x hx]
  refine ⟨E - (∫ x in Iic (-s₁), Φ x) - ∫ x in Ioi s₁, Φ x, ?_, ?_⟩
  · rw [hEeq, hTop]
    linear_combination h1 + h2
  · have hn1 := norm_sub_le (E - ∫ x in Iic (-s₁), Φ x) (∫ x in Ioi s₁, Φ x)
    have hn2 := norm_sub_le E (∫ x in Iic (-s₁), Φ x)
    have hexp : Real.exp (-(lam * (s₁ / 2) * (5 / 12 * s₁ ^ 2))) = Real.exp (-(lam * c)) := by
      rw [hcdef]; congr 1; ring
    have hKb : K * √(π / (lam * (s₁ / 2) / 2)) =
        Wg * ((1 + 2 * s₁ ^ 2 + 4 / (lam * (s₁ / 2))) * √(π / (lam * (s₁ / 2) / 2))) * Real.exp (-(lam * c)) := by
      rw [hKdef, hexp]; ring
    have hLn := hL.2
    have hRn := hR.2
    rw [hKb] at hLn hRn
    linarith only [hn1, hn2, hEb, hLn, hRn]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_c11_tail_fullLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_c11_tail_fullLine

end

end FormalResearch.ModularBootstrap.FiveTerm
