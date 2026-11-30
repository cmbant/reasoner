module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerKedgeTailIBP
public import FormalResearch.Analysis.OscIbpHolomorphic

/-!
# Weighted amplitude bound on the edge ray, from a holomorphic bound on a strip (Cauchy)

C11 (2), `cts:regI-vdC`, hypothesis (i) of the tail estimate.  **Proved.**  If `g` is holomorphic on an open `U` and
`‖g w‖ ≤ C e^{-κ Re w}` on `U`, and `closedBall (v + i/2) (2r) ⊆ U` for all `v ≥ v₀`, then the real function
`B(v) = conj (g (v + i/2))`, with `B' = conj g'`, `B'' = conj g''` (complex derivatives on the edge `Im b = 1/2`), is an
`OscAmpBound v₀ B B' B''` (the data of the real-line double IBP `phiDual_tail_ibp2`) with
`‖B^{(j)}(v)‖ ≤ C e^{2κr} e^{-κ v} r^{-j}`.  The conjugation is the one of `Ã_x(u) = conj A_x(ū + i/2)` at real `u = v`.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Analysis.OscIbp

noncomputable section

/-- **Edge-ray `OscAmpBound` from a weighted holomorphic bound.**  Class: proved.  Hypotheses: `U` open, `g` holomorphic
on `U`, `0 < r`, `0 ≤ C`, `0 < κ`, `closedBall (v + i/2) (2r) ⊆ U` for `v ≥ v₀` and `‖g w‖ ≤ C e^{-κ Re w}` on `U`.
Conclusion: with `E = C e^{2κr}`, there are `B1, B2` and `h : OscAmpBound v₀ (v ↦ conj g(v + i/2)) B1 B2` with
`K0 = E e^{-κ v₀}`, `K1 = K0/r`, `K2 = K0/r/r`, `L1 = K1/κ`, `L2 = K2/κ`, and `B1 v = conj (g' (v + i/2))`,
`B2 v = conj (g'' (v + i/2))` for `v ≥ v₀`, and `‖g (v + i/2)‖ ≤ E e^{-κ v}`. -/
theorem upper_oscAmpBound_of_weight {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    {v₀ r C κ : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hsub : ∀ v : ℝ, v₀ ≤ v → closedBall ((v : ℂ) + Complex.I / 2) (2 * r) ⊆ U)
    (hB : ∀ w ∈ U, ‖g w‖ ≤ C * Real.exp (-κ * w.re)) :
    ∃ (B1 B2 : ℝ → ℂ) (h : OscAmpBound v₀ (fun v : ℝ => starRingEnd ℂ (g ((v : ℂ) + Complex.I / 2))) B1 B2),
      h.K0 = C * Real.exp (2 * κ * r) * Real.exp (-κ * v₀) ∧
      h.K1 = C * Real.exp (2 * κ * r) * Real.exp (-κ * v₀) / r ∧
      h.K2 = C * Real.exp (2 * κ * r) * Real.exp (-κ * v₀) / r / r ∧
      h.L1 = C * Real.exp (2 * κ * r) * Real.exp (-κ * v₀) / r / κ ∧
      h.L2 = C * Real.exp (2 * κ * r) * Real.exp (-κ * v₀) / r / r / κ ∧
      (∀ v : ℝ, B1 v = starRingEnd ℂ (deriv g ((v : ℂ) + Complex.I / 2))) ∧
      (∀ v : ℝ, B2 v = starRingEnd ℂ (deriv (deriv g) ((v : ℂ) + Complex.I / 2))) ∧
      (∀ v : ℝ, v₀ ≤ v → ‖g ((v : ℂ) + Complex.I / 2)‖ ≤ C * Real.exp (2 * κ * r) * Real.exp (-κ * v)) := by
  set E : ℝ := C * Real.exp (2 * κ * r) with hE
  have hE0 : 0 ≤ E := by positivity
  -- pointwise Cauchy bounds at the edge points
  have hcb : ∀ v : ℝ, v₀ ≤ v →
      ‖g ((v : ℂ) + Complex.I / 2)‖ ≤ E * Real.exp (-κ * v) ∧
      ‖deriv g ((v : ℂ) + Complex.I / 2)‖ ≤ E * Real.exp (-κ * v) / r ∧
      ‖deriv (deriv g) ((v : ℂ) + Complex.I / 2)‖ ≤ E * Real.exp (-κ * v) / r / r := by
    intro v hv
    have := cauchy_weighted_bounds hU hg (z := (v : ℂ) + Complex.I / 2) hr hC hκ.le (hsub v hv)
      (fun w hw => hB w (hsub v hv hw))
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re, zero_div, add_zero, hE,
      mul_assoc] using this
  have hd0 : ∀ v : ℝ, (v : ℂ) + Complex.I / 2 ∈ U → HasDerivAt (fun x : ℝ => g ((x : ℂ) + Complex.I / 2))
      (deriv g ((v : ℂ) + Complex.I / 2)) v := by
    intro v hv
    have h1 : HasDerivAt g (deriv g ((v : ℂ) + Complex.I / 2)) ((v : ℂ) + Complex.I / 2) :=
      (hg.differentiableAt (hU.mem_nhds hv)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => g (z + Complex.I / 2)) (deriv g ((v : ℂ) + Complex.I / 2)) (v : ℂ) := by
      have := h1.comp_add_const (v : ℂ) (Complex.I / 2)
      simpa using this
    exact h2.comp_ofReal
  have hdg : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U → ∀ v : ℝ, (v : ℂ) + Complex.I / 2 ∈ U →
      HasDerivAt (fun x : ℝ => f ((x : ℂ) + Complex.I / 2)) (deriv f ((v : ℂ) + Complex.I / 2)) v := by
    intro f hf v hv
    have h1 : HasDerivAt f (deriv f ((v : ℂ) + Complex.I / 2)) ((v : ℂ) + Complex.I / 2) :=
      (hf.differentiableAt (hU.mem_nhds hv)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => f (z + Complex.I / 2)) (deriv f ((v : ℂ) + Complex.I / 2)) (v : ℂ) := by
      have := h1.comp_add_const (v : ℂ) (Complex.I / 2)
      simpa using this
    exact h2.comp_ofReal
  have hmem : ∀ v : ℝ, v₀ ≤ v → (v : ℂ) + Complex.I / 2 ∈ U := fun v hv =>
    hsub v hv (mem_closedBall_self (by positivity))
  have hg1 := hg.deriv hU
  have hg2 := hg1.deriv hU
  have hconj : ∀ {f : ℝ → ℂ} {f' : ℂ} {v : ℝ}, HasDerivAt f f' v →
      HasDerivAt (fun x => starRingEnd ℂ (f x)) (starRingEnd ℂ f') v := fun h => h.star
  -- integrability of exponentials
  have hexpint : ∀ c : ℝ, IntegrableOn (fun v : ℝ => c * Real.exp (-κ * v)) (Ioi v₀) := fun c =>
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hκ) v₀).const_mul c
  have hexpval : ∀ c : ℝ, ∫ v in Ioi v₀, c * Real.exp (-κ * v) = c * Real.exp (-κ * v₀) / κ := by
    intro c
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hκ)]
    field_simp
  have hcontB1 : ContinuousOn (fun v : ℝ => starRingEnd ℂ (deriv g ((v : ℂ) + Complex.I / 2))) (Ioi v₀) := by
    intro v hv
    exact ((hconj (hdg (deriv g) hg1 v (hmem v (le_of_lt hv)))).continuousAt).continuousWithinAt
  have hcontB2 : ContinuousOn (fun v : ℝ => starRingEnd ℂ (deriv (deriv g) ((v : ℂ) + Complex.I / 2))) (Ioi v₀) := by
    intro v hv
    have h1 : HasDerivAt (fun x : ℝ => deriv (deriv g) ((x : ℂ) + Complex.I / 2))
        (deriv (deriv (deriv g)) ((v : ℂ) + Complex.I / 2)) v :=
      hdg (deriv (deriv g)) (hg2) v (hmem v (le_of_lt hv)) |> fun h => by exact h
    exact ((hconj h1).continuousAt).continuousWithinAt
  have hexpmono : ∀ v : ℝ, v₀ ≤ v → Real.exp (-κ * v) ≤ Real.exp (-κ * v₀) := fun v hv =>
    Real.exp_le_exp.mpr (by nlinarith only [hv, hκ])
  have hbd1 : ∀ v : ℝ, v ∈ Ioi v₀ →
      ‖starRingEnd ℂ (deriv g ((v : ℂ) + Complex.I / 2))‖ ≤ E / r * Real.exp (-κ * v) := fun v hv => by
    rw [RCLike.norm_conj]
    have := (hcb v (le_of_lt hv)).2.1
    calc _ ≤ E * Real.exp (-κ * v) / r := this
      _ = E / r * Real.exp (-κ * v) := by ring
  have hbd2 : ∀ v : ℝ, v ∈ Ioi v₀ →
      ‖starRingEnd ℂ (deriv (deriv g) ((v : ℂ) + Complex.I / 2))‖ ≤ E / r / r * Real.exp (-κ * v) :=
    fun v hv => by
    rw [RCLike.norm_conj]
    have := (hcb v (le_of_lt hv)).2.2
    calc _ ≤ E * Real.exp (-κ * v) / r / r := this
      _ = E / r / r * Real.exp (-κ * v) := by ring
  have hi1 : IntegrableOn (fun v : ℝ => starRingEnd ℂ (deriv g ((v : ℂ) + Complex.I / 2))) (Ioi v₀) :=
    Integrable.mono' (hexpint (E / r)) (hcontB1.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hbd1))
  have hi2 : IntegrableOn (fun v : ℝ => starRingEnd ℂ (deriv (deriv g) ((v : ℂ) + Complex.I / 2))) (Ioi v₀) :=
    Integrable.mono' (hexpint (E / r / r)) (hcontB2.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hbd2))
  have hint1 : ∫ v in Ioi v₀, ‖starRingEnd ℂ (deriv g ((v : ℂ) + Complex.I / 2))‖ ≤
      E * Real.exp (-κ * v₀) / r / κ := by
    calc _ ≤ ∫ v in Ioi v₀, E / r * Real.exp (-κ * v) :=
          setIntegral_mono_on hi1.norm (hexpint (E / r)) measurableSet_Ioi hbd1
      _ = E / r * Real.exp (-κ * v₀) / κ := hexpval _
      _ = E * Real.exp (-κ * v₀) / r / κ := by ring
  have hint2 : ∫ v in Ioi v₀, ‖starRingEnd ℂ (deriv (deriv g) ((v : ℂ) + Complex.I / 2))‖ ≤
      E * Real.exp (-κ * v₀) / r / r / κ := by
    calc _ ≤ ∫ v in Ioi v₀, E / r / r * Real.exp (-κ * v) :=
          setIntegral_mono_on hi2.norm (hexpint (E / r / r)) measurableSet_Ioi hbd2
      _ = E / r / r * Real.exp (-κ * v₀) / κ := hexpval _
      _ = E * Real.exp (-κ * v₀) / r / r / κ := by ring
  let h : OscAmpBound v₀ (fun v : ℝ => starRingEnd ℂ (g ((v : ℂ) + Complex.I / 2)))
      (fun v => starRingEnd ℂ (deriv g ((v : ℂ) + Complex.I / 2)))
      (fun v => starRingEnd ℂ (deriv (deriv g) ((v : ℂ) + Complex.I / 2))) :=
    { hd1 := fun v hv => hconj (hdg g hg v (hmem v hv))
      hd2 := fun v hv => hconj (hdg (deriv g) hg1 v (hmem v hv))
      K0 := E * Real.exp (-κ * v₀)
      K1 := E * Real.exp (-κ * v₀) / r
      K2 := E * Real.exp (-κ * v₀) / r / r
      L1 := E * Real.exp (-κ * v₀) / r / κ
      L2 := E * Real.exp (-κ * v₀) / r / r / κ
      hK0 := by positivity
      hK1 := by positivity
      hK2 := by positivity
      hL1 := by positivity
      hL2 := by positivity
      b0 := fun v hv => by
        rw [RCLike.norm_conj]
        exact ((hcb v hv).1).trans (mul_le_mul_of_nonneg_left (hexpmono v hv) hE0)
      b1 := fun v hv => by
        rw [RCLike.norm_conj]
        exact ((hcb v hv).2.1).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hexpmono v hv) hE0) hr.le)
      b2 := fun v hv => by
        rw [RCLike.norm_conj]
        exact ((hcb v hv).2.2).trans
          (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hexpmono v hv) hE0) hr.le) hr.le)
      i1 := hi1
      int1 := hint1
      i2 := hi2
      int2 := hint2 }
  exact ⟨_, _, h, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun v hv => (hcb v hv).1⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upper_oscAmpBound_of_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upper_oscAmpBound_of_weight

end

end FormalResearch.ModularBootstrap.FiveTerm
