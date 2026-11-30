module

public import FormalResearch.Analysis.OscIbpHolomorphic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# C11 tail beyond `±u₁`: double integration by parts with endpoint cancellation

C11 (2), `cts:regI-vdC`, the "double-IBP tail estimate of `cts:cauchy-dual` Step 4 on `Γ̃_arc^± ∪ {|u| ≥ u₁}`".
**Proved, under explicit hypotheses** on the holomorphic amplitude `Ã_x` and phase `φ = virPhiDualC(·; x')`
(supplied by Lemma BC, the contour deformation and the strip bounds; see the docstring of `upperIbp_tail_arc_ray`).

The tail path is one `C¹` arc `γ̃_arc` (the `u`-image of `Γ_arc^+`) from `P₀` (its far end, on the Airy contour) to
`P₁ = u₁` (real), followed by the real ray `u₁ + t`, `t ≥ 0`.  The boundary terms at `u₁` cancel; only the far end
`P₀` survives.  Everything is stated for a general holomorphic pair `(g, φ)`, so the mirror tail `u ≤ -u₁` is the same
statement for `g(-·), φ(-·)`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Analysis.OscIbp

noncomputable section

/-- **C11 tail, exponential amplitude weight.**  Class: proved under explicit hypotheses.

Let `g, φ` be holomorphic on an open `U`, `λ > 0`, `γ : [a,b] → S ⊆ U` a `C¹` arc from `P₀ = γ a` to `P₁ = γ b`, and
the ray `P₁ + t ≥ ...` (`t ≥ 0`) inside `S`.  Suppose on `S`: `Im φ ≥ 0`, `‖φ'‖ ≥ m > 0`, `‖φ''‖ ≤ P₂`, `‖φ'''‖ ≤ P₃`
and `‖g^{(j)}(z)‖ ≤ C e^{-κ Re z}` for `j = 0, 1, 2` (`κ = 2π` in C11), the arc has `Re γ ≥ x₀` and length
`∫ ‖γ'‖ ≤ L`.  Then the tail `∫_γ gE dz + ∫_{ray} gE dz` equals
`-(iλ)⁻¹ F_g(P₀) + (iλ)⁻² F_H(P₀) + R` with `F_g = g E/φ'`, `F_H = (g/φ')' E/φ'` and
`‖R‖ ≤ λ⁻² K C (L e^{-κ x₀} + e^{-κ Re P₁}/κ)`, `K = m⁻² + 3P₂m⁻³ + P₃m⁻³ + 3P₂²m⁻⁴`.
The boundary terms at the corner `P₁ = u₁` cancel exactly; the surviving `F_g(P₀)`, `F_H(P₀)` are bounded by
`C e^{-κ Re P₀}/m` times `e^{-λ Im φ(P₀)}`, exponentially small in `λ` where `Im φ(P₀) > 0`.

Hypotheses not discharged here: the amplitude bounds `‖Ã^{(j)}‖ ≤ C e^{-2π|Re u|}` (`j ≤ 2`, from the strip bound plus
Cauchy, `cauchy_weighted_bounds`), the phase bounds `Im φ ≥ 0`, `‖φ'‖ ≥ m`, `‖φ''‖, ‖φ'''‖ ≤ C` on the tail. -/
theorem upperIbp_tail_arc_ray {lam : ℝ} (hlam : 0 < lam) {U : Set ℂ} (hU : IsOpen U) {g φ : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hφ : DifferentiableOn ℂ φ U)
    {a b : ℝ} (hab : a ≤ b) {γ γ' : ℝ → ℂ}
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t) (cγ' : ContinuousOn γ' (Icc a b))
    {S : Set ℂ} (hSU : S ⊆ U) (hγS : ∀ t ∈ Icc a b, γ t ∈ S)
    (hrS : ∀ t : ℝ, 0 ≤ t → γ b + (t : ℂ) ∈ S)
    {m P₂ P₃ C κ x₀ L : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hIm : ∀ z ∈ S, 0 ≤ (φ z).im)
    (hφ1 : ∀ z ∈ S, m ≤ ‖deriv φ z‖) (hφ2 : ∀ z ∈ S, ‖deriv (deriv φ) z‖ ≤ P₂)
    (hφ3 : ∀ z ∈ S, ‖deriv (deriv (deriv φ)) z‖ ≤ P₃)
    (hg0 : ∀ z ∈ S, ‖g z‖ ≤ C * Real.exp (-κ * z.re))
    (hg1 : ∀ z ∈ S, ‖deriv g z‖ ≤ C * Real.exp (-κ * z.re))
    (hg2 : ∀ z ∈ S, ‖deriv (deriv g) z‖ ≤ C * Real.exp (-κ * z.re))
    (hx₀ : ∀ t ∈ Icc a b, x₀ ≤ (γ t).re) (hL : ∫ t in a..b, ‖γ' t‖ ≤ L) :
    ∃ R : ℂ,
      (∫ t in a..b, g (γ t) * γ' t * oscE lam φ (γ t)) +
          ∫ t in Ioi (0 : ℝ), g (γ b + (t : ℂ)) * oscE lam φ (γ b + (t : ℂ)) =
        -(1 / (Complex.I * lam)) * oscBd lam g (deriv φ) φ (γ a) +
          (1 / (Complex.I * lam)) ^ 2 *
            oscBd lam (oscH g (deriv g) (deriv φ) (deriv (deriv φ))) (deriv φ) φ (γ a) + R ∧
      ‖R‖ ≤ (1 / lam ^ 2) *
        ((1 / m ^ 2 + 3 * P₂ / m ^ 3 + P₃ / m ^ 3 + 3 * P₂ ^ 2 / m ^ 4) *
          (C * (L * Real.exp (-κ * x₀) + Real.exp (-κ * (γ b).re) / κ))) := by
  set w : ℂ → ℝ := fun z => C * Real.exp (-κ * z.re) with hw
  have hwnn : ∀ z, 0 ≤ w z := fun z => by simp only [hw]; positivity
  -- weight integrability along the arc and the ray
  have hcγ : ContinuousOn γ (Icc a b) := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hwi : IntervalIntegrable (fun t => w (γ t) * ‖γ' t‖) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    have : ContinuousOn (fun t => w (γ t)) (Icc a b) := by
      simp only [hw]
      exact continuousOn_const.mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.continuous_re.comp_continuousOn hcγ)))
    exact this.mul cγ'.norm
  have hray_eq : ∀ t : ℝ, w (γ b + (t : ℂ)) = C * Real.exp (-κ * (γ b).re) * Real.exp (-κ * t) := by
    intro t
    simp only [hw, Complex.add_re, Complex.ofReal_re]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hwr : IntegrableOn (fun t : ℝ => w (γ b + (t : ℂ))) (Ioi 0) := by
    simp only [hray_eq]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hκ) 0).const_mul _
  have hw0 : Tendsto (fun t : ℝ => w (γ b + (t : ℂ))) atTop (𝓝 0) := by
    simp only [hray_eq]
    have : Tendsto (fun t : ℝ => Real.exp (-κ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
    simpa using this.const_mul (C * Real.exp (-κ * (γ b).re))
  have hrS' : ∀ t : ℝ, 0 ≤ t → (fun k : ℕ => if k = 0 then γ a else γ b) 1 + (t : ℂ) ∈ S := fun t ht => by
    simpa using hrS t ht
  obtain ⟨R, hR, hRb⟩ := osc_tail_theorem (lam := lam) (w := w) hlam hU hg hφ 1
    (a := fun _ => a) (b := fun _ => b) (γ := fun _ => γ) (γ' := fun _ => γ')
    (P := fun k => if k = 0 then γ a else γ b)
    (fun _ _ => hab) (fun _ _ => hγ) (fun _ _ => cγ') (fun k hk => by simp [Nat.lt_one_iff.mp hk])
    (fun k hk => by simp [Nat.lt_one_iff.mp hk]) hSU (fun _ _ => hγS) hrS' hm hIm hφ1 hφ2 hφ3
    hg0 hg1 hg2 (fun _ _ => hwi) hwr hw0
  simp only [Finset.sum_range_one, ite_true, one_ne_zero, ite_false] at hR hRb
  refine ⟨R, hR, hRb.trans ?_⟩
  have hP₂ : 0 ≤ P₂ := (norm_nonneg _).trans (hφ2 (γ b + ((0 : ℝ) : ℂ)) (hrS 0 le_rfl))
  have hP₃ : 0 ≤ P₃ := (norm_nonneg _).trans (hφ3 (γ b + ((0 : ℝ) : ℂ)) (hrS 0 le_rfl))
  have hK0 : 0 ≤ 1 / m ^ 2 + 3 * P₂ / m ^ 3 + P₃ / m ^ 3 + 3 * P₂ ^ 2 / m ^ 4 := by positivity
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK0) (by positivity)
  -- arc part
  have harc : ∫ t in a..b, w (γ t) * ‖γ' t‖ ≤ C * Real.exp (-κ * x₀) * L := by
    have hn : IntervalIntegrable (fun t => ‖γ' t‖) volume a b :=
      cγ'.norm.intervalIntegrable_of_Icc hab
    calc ∫ t in a..b, w (γ t) * ‖γ' t‖
        ≤ ∫ t in a..b, C * Real.exp (-κ * x₀) * ‖γ' t‖ := by
          refine intervalIntegral.integral_mono_on hab hwi (hn.const_mul _) fun t ht => ?_
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          simp only [hw]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
          nlinarith only [hx₀ t ht, hκ]
      _ = C * Real.exp (-κ * x₀) * ∫ t in a..b, ‖γ' t‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ C * Real.exp (-κ * x₀) * L :=
          mul_le_mul_of_nonneg_left hL (by positivity)
  -- ray part
  have hray : ∫ t in Ioi (0 : ℝ), w (γ b + (t : ℂ)) = C * Real.exp (-κ * (γ b).re) / κ := by
    simp only [hray_eq]
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hκ)]
    field_simp
    simp
  rw [hray]
  have e : C * (L * Real.exp (-κ * x₀) + Real.exp (-κ * (γ b).re) / κ) =
      C * Real.exp (-κ * x₀) * L + C * Real.exp (-κ * (γ b).re) / κ := by ring
  rw [e]
  exact add_le_add_left harc _

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_tail_arc_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_tail_arc_ray

end

end FormalResearch.ModularBootstrap.FiveTerm
