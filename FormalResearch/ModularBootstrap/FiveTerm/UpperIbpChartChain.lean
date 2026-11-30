module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpPhase

/-!
# Chain-rule identities for the chart `u = V(s)` and the dual phase

C11 (2), `cts:regI-vdC`.  **Proved.**  If `V` is a `C²` real chart on `(-s₂, s₂)` with
`phiDual (V s) x' = â s + s³/3` there (`virPhiDualC_virV_eq` on the real axis), then with `ϕ1 = (4π/3)(F - x')`,
`ϕ2 = (4π/3) F'`:
`ϕ1(V s) V'(s) = â + s²` and `ϕ2(V s) V'(s)² + ϕ1(V s) V''(s) = 2 s`.
These are the derivative relations `φ_s' = (φ'∘V) V'`, `φ_s'' = (φ''∘V) V'² + (φ'∘V) V''` used by the chart invariance of
the boundary functionals (`oscBd_chart_value`, `oscHBd_chart_value`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.ModularBootstrap.Upper.Saddle

noncomputable section

lemma hasDerivAt_phiDual_real (v x' : ℝ) :
    HasDerivAt (fun u => phiDual u x') ((4 * π / 3) * (edgeF v - x')) v := by
  have hF_c : Continuous edgeF :=
    continuous_iff_continuousAt.mpr fun v => (hasDerivAt_edgeF v).continuousAt
  unfold phiDual
  have hi : IntervalIntegrable (fun u => edgeF u - x') volume 0 v :=
    (hF_c.sub continuous_const).intervalIntegrable 0 v
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    ((hF_c.sub continuous_const).stronglyMeasurableAtFilter _ _)
    (hF_c.sub continuous_const).continuousAt
  exact hd.const_mul (4 * π / 3)

lemma hasDerivAt_phiDual1_real (v x' : ℝ) :
    HasDerivAt (fun u => (4 * π / 3) * (edgeF u - x')) ((4 * π / 3) * edgeF' v) v :=
  ((hasDerivAt_edgeF v).sub_const x').const_mul (4 * π / 3)

/-- **Chart chain rule, first and second order.**  Class: proved. -/
theorem chart_phase_derivs {V V1 V2 : ℝ → ℝ} {s₂ x' ah : ℝ}
    (hVd : ∀ s ∈ Ioo (-s₂) s₂, HasDerivAt V (V1 s) s) (hV1d : ∀ s ∈ Ioo (-s₂) s₂, HasDerivAt V1 (V2 s) s)
    (hph : ∀ s ∈ Ioo (-s₂) s₂, phiDual (V s) x' = ah * s + s ^ 3 / 3) {s : ℝ} (hs : s ∈ Ioo (-s₂) s₂) :
    (4 * π / 3) * (edgeF (V s) - x') * V1 s = ah + s ^ 2 ∧
    (4 * π / 3) * edgeF' (V s) * V1 s ^ 2 + (4 * π / 3) * (edgeF (V s) - x') * V2 s = 2 * s := by
  have hopen : ∀ t ∈ Ioo (-s₂) s₂, Ioo (-s₂) s₂ ∈ 𝓝 t := fun t ht => Ioo_mem_nhds ht.1 ht.2
  have first : ∀ t ∈ Ioo (-s₂) s₂, (4 * π / 3) * (edgeF (V t) - x') * V1 t = ah + t ^ 2 := by
    intro t ht
    have h1 : HasDerivAt (fun r => phiDual (V r) x') ((4 * π / 3) * (edgeF (V t) - x') * V1 t) t :=
      (hasDerivAt_phiDual_real (V t) x').comp t (hVd t ht)
    have h2 : HasDerivAt (fun r : ℝ => ah * r + r ^ 3 / 3) (ah + t ^ 2) t := by
      have := ((hasDerivAt_id t).const_mul ah).add ((hasDerivAt_pow 3 t).div_const 3)
      refine this.congr_deriv ?_
      simp only [id, Nat.cast_ofNat]
      ring
    have h3 : HasDerivAt (fun r => phiDual (V r) x') (ah + t ^ 2) t :=
      h2.congr_of_eventuallyEq (by filter_upwards [hopen t ht] with r hr using hph r hr)
    exact h1.unique h3
  refine ⟨first s hs, ?_⟩
  have h1 : HasDerivAt (fun r => (4 * π / 3) * (edgeF (V r) - x') * V1 r)
      ((4 * π / 3) * edgeF' (V s) * V1 s * V1 s + (4 * π / 3) * (edgeF (V s) - x') * V2 s) s := by
    have hA : HasDerivAt (fun r => (4 * π / 3) * (edgeF (V r) - x')) ((4 * π / 3) * edgeF' (V s) * V1 s) s :=
      (hasDerivAt_phiDual1_real (V s) x').comp s (hVd s hs)
    exact hA.mul (hV1d s hs)
  have h2 : HasDerivAt (fun r : ℝ => ah + r ^ 2) (2 * s) s := by
    have := (hasDerivAt_const s ah).add (hasDerivAt_pow 2 s)
    refine this.congr_deriv ?_
    simp
  have h3 : HasDerivAt (fun r => (4 * π / 3) * (edgeF (V r) - x') * V1 r) (2 * s) s :=
    h2.congr_of_eventuallyEq (by filter_upwards [hopen s hs] with r hr using first r hr)
  have := h1.unique h3
  nlinarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.chart_phase_derivs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_phase_derivs

end

end FormalResearch.ModularBootstrap.FiveTerm
