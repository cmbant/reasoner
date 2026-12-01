module

public import FormalResearch.Analysis.OscIbpArc

/-!
# C11 tail on the arcs in the `s`-chart: exactly cubic phase

C11 (2), `cts:regI-vdC`.  In the chart `v = V(s;a)` the dual phase is exactly cubic,
`c'·phiDual(V(s;a);x') = c'(â s + s³/3)` (`virPhiDualC_virV_eq`), so on the arcs `Γ_arc^±` the double integration by
parts has explicit phase derivatives `φ' = â + s²`, `φ'' = 2s`, `φ''' = 2`.  **Proved, under explicit hypotheses** on the
amplitude (Lemma BC) and on the arc (`Im φ ≥ 0`, `|â + s²| ≥ m`, `|s| ≤ ρ`).  The corner term between this arc and the
real ray `u ≥ u₁` (integrated by parts in the `u`-plane with `upperIbp_tail_arc_ray`, or with the real-line
`phiDual_tail_ibp2`-type lemmas) cancels by `FormalResearch.Analysis.OscIbp.oscBd_chart_value` /
`oscHBd_chart_value` (chart invariance of the boundary functionals, `V'(s₁) ≠ 0`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Analysis.OscIbp

noncomputable section

/-- The `s`-chart phase derivatives along a path are polynomial. -/
theorem cubicPhase_pathData {T : Set ℝ} {γ γ' : ℝ → ℂ} {g g1 g2 : ℂ → ℂ} (ah : ℂ)
    (hγ : ∀ t ∈ T, HasDerivAt γ (γ' t) t) (cγ' : ContinuousOn γ' T)
    (hg : ∀ t ∈ T, HasDerivAt g (g1 (γ t)) (γ t)) (hg1 : ∀ t ∈ T, HasDerivAt g1 (g2 (γ t)) (γ t))
    (cg2 : ContinuousOn (fun t => g2 (γ t)) T) (hne : ∀ t ∈ T, ah + γ t ^ 2 ≠ 0) :
    PathData T γ γ' g g1 g2 (fun s => ah * s + s ^ 3 / 3) (fun s => ah + s ^ 2) (fun s => 2 * s)
      (fun _ => (2 : ℂ)) := by
  refine ⟨hγ, cγ', hg, hg1, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, hne, cg2, continuousOn_const⟩
  · have := ((hasDerivAt_id (γ t)).const_mul ah).add ((hasDerivAt_pow 3 (γ t)).div_const 3)
    refine this.congr_deriv ?_
    norm_num
  · have := (hasDerivAt_const (γ t) ah).add (hasDerivAt_pow 2 (γ t))
    refine this.congr_deriv ?_
    simp
  · have := (hasDerivAt_id (γ t)).const_mul (2 : ℂ)
    simpa using this

/-- **Cubic-phase arc estimate.**  Class: proved under explicit hypotheses.  For `γ : [a,b] → ℂ` a `C¹` arc in the
`s`-plane, `φ(s) = â s + s³/3`, amplitude `g` with `g', g''` data and weight `w` (`‖g^{(j)}‖ ≤ w` along the arc),
`Im φ ≥ 0`, `‖â + s²‖ ≥ m > 0`, `‖s‖ ≤ ρ` on the arc:
`∫_γ g e^{iλφ} ds = (iλ)⁻¹[F_g]_a^b - (iλ)⁻²[F_H]_a^b + R`, `‖R‖ ≤ λ⁻² K ∫ w|ds|`,
`K = m⁻² + 6ρ m⁻³ + 2m⁻³ + 12ρ² m⁻⁴`. -/
theorem upperIbp_cubic_arc {lam : ℝ} (hlam : 0 < lam) (ah : ℂ) {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} {g g1 g2 : ℂ → ℂ} {m ρ : ℝ} {w : ℂ → ℝ}
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t) (cγ' : ContinuousOn γ' (Icc a b))
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g1 (γ t)) (γ t))
    (hg1' : ∀ t ∈ Icc a b, HasDerivAt g1 (g2 (γ t)) (γ t))
    (cg2 : ContinuousOn (fun t => g2 (γ t)) (Icc a b)) (hm : 0 < m)
    (hIm : ∀ t ∈ Icc a b, 0 ≤ (ah * γ t + γ t ^ 3 / 3).im)
    (hφ1 : ∀ t ∈ Icc a b, m ≤ ‖ah + γ t ^ 2‖) (hρ : ∀ t ∈ Icc a b, ‖γ t‖ ≤ ρ)
    (hg0 : ∀ t ∈ Icc a b, ‖g (γ t)‖ ≤ w (γ t)) (hg1 : ∀ t ∈ Icc a b, ‖g1 (γ t)‖ ≤ w (γ t))
    (hg2 : ∀ t ∈ Icc a b, ‖g2 (γ t)‖ ≤ w (γ t))
    (hwi : IntervalIntegrable (fun t => w (γ t) * ‖γ' t‖) volume a b) :
    ∃ R : ℂ,
      (∫ t in a..b, g (γ t) * γ' t *
          Complex.exp (Complex.I * lam * (ah * γ t + γ t ^ 3 / 3))) =
        (1 / (Complex.I * lam)) *
            (oscBd lam g (fun s => ah + s ^ 2) (fun s => ah * s + s ^ 3 / 3) (γ b) -
              oscBd lam g (fun s => ah + s ^ 2) (fun s => ah * s + s ^ 3 / 3) (γ a)) -
          (1 / (Complex.I * lam)) ^ 2 *
            (oscBd lam (oscH g g1 (fun s => ah + s ^ 2) (fun s => 2 * s)) (fun s => ah + s ^ 2)
                (fun s => ah * s + s ^ 3 / 3) (γ b) -
              oscBd lam (oscH g g1 (fun s => ah + s ^ 2) (fun s => 2 * s)) (fun s => ah + s ^ 2)
                (fun s => ah * s + s ^ 3 / 3) (γ a)) + R ∧
      ‖R‖ ≤ (1 / lam ^ 2) * ((1 / m ^ 2 + 3 * (2 * ρ) / m ^ 3 + 2 / m ^ 3 + 3 * (2 * ρ) ^ 2 / m ^ 4) *
        ∫ t in a..b, w (γ t) * ‖γ' t‖) := by
  have hne : ∀ t ∈ Icc a b, ah + γ t ^ 2 ≠ 0 := fun t ht =>
    norm_pos_iff.mp (hm.trans_le (hφ1 t ht))
  have d := cubicPhase_pathData ah hγ cγ' hg hg1' cg2 hne
  refine osc_arc_explicit (m := m) (P₂ := 2 * ρ) (P₃ := 2) hlam hab d hm hIm hφ1 ?_ ?_ hg0 hg1 hg2 hwi
  · intro t ht
    simp only [norm_mul, Complex.norm_ofNat]
    nlinarith only [hρ t ht]
  · intro t ht
    simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_cubic_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_cubic_arc

end

end FormalResearch.ModularBootstrap.FiveTerm
