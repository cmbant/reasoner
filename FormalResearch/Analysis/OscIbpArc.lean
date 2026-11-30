module

public import FormalResearch.Analysis.OscIbpHolomorphic

/-!
# Double integration by parts on one arc, and chart invariance of the boundary terms

Generic helper (C11 tail estimate, `cts:regI-vdC`).  **Proved.**

* `osc_arc_explicit`: one `C¹` path, explicit derivative data (`PathData`), `O(λ⁻²)` remainder from sup bounds.
* `oscBd_chart_value`, `oscHBd_chart_value`: the boundary functionals `gE/φ'` and `(g/φ')'E/φ'` are invariant under
  a holomorphic change of variable `z = V(s)`, `g_s = (g∘V)V'`, `φ_s = φ∘V` (so `φ_s' = (φ'∘V)V'`, …).  Hence the
  corner term between a piece integrated by parts in the `s`-chart (the arc, with exactly cubic phase) and a piece
  integrated by parts in the `u = V(s)`-plane (the real ray) cancels: both pieces produce the same value at the corner.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace FormalResearch.Analysis.OscIbp

noncomputable section

/-- **Double IBP on one arc with remainder bound.**  Class: proved.  With explicit derivative data on a `C¹` path
`γ : [a,b] → ℂ` and `‖E‖ ≤ 1`, `‖φ'‖ ≥ m`, `‖φ''‖ ≤ P₂`, `‖φ'''‖ ≤ P₃`, `‖g^{(j)}‖ ≤ w` (`j ≤ 2`) along `γ`:
`∫_γ gE dz = (iλ)⁻¹[F_g] - (iλ)⁻²[F_H] + R`, `‖R‖ ≤ λ⁻² K ∫ w|dz|`. -/
theorem osc_arc_explicit {lam : ℝ} (hlam : 0 < lam) {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} {g g1 g2 φ φ1 φ2 φ3 : ℂ → ℂ} {m P₂ P₃ : ℝ} {w : ℂ → ℝ}
    (d : PathData (Icc a b) γ γ' g g1 g2 φ φ1 φ2 φ3) (hm : 0 < m)
    (hIm : ∀ t ∈ Icc a b, 0 ≤ (φ (γ t)).im)
    (hφ1 : ∀ t ∈ Icc a b, m ≤ ‖φ1 (γ t)‖) (hφ2 : ∀ t ∈ Icc a b, ‖φ2 (γ t)‖ ≤ P₂)
    (hφ3 : ∀ t ∈ Icc a b, ‖φ3 (γ t)‖ ≤ P₃)
    (hg0 : ∀ t ∈ Icc a b, ‖g (γ t)‖ ≤ w (γ t)) (hg1 : ∀ t ∈ Icc a b, ‖g1 (γ t)‖ ≤ w (γ t))
    (hg2 : ∀ t ∈ Icc a b, ‖g2 (γ t)‖ ≤ w (γ t))
    (hwi : IntervalIntegrable (fun t => w (γ t) * ‖γ' t‖) volume a b) :
    ∃ R : ℂ,
      ∫ t in a..b, g (γ t) * γ' t * oscE lam φ (γ t) =
        (1 / (Complex.I * lam)) * (oscBd lam g φ1 φ (γ b) - oscBd lam g φ1 φ (γ a)) -
          (1 / (Complex.I * lam)) ^ 2 *
            (oscBd lam (oscH g g1 φ1 φ2) φ1 φ (γ b) - oscBd lam (oscH g g1 φ1 φ2) φ1 φ (γ a)) + R ∧
      ‖R‖ ≤ (1 / lam ^ 2) * ((1 / m ^ 2 + 3 * P₂ / m ^ 3 + P₃ / m ^ 3 + 3 * P₂ ^ 2 / m ^ 4) *
        ∫ t in a..b, w (γ t) * ‖γ' t‖) := by
  have hE : ∀ t ∈ Icc a b, ‖oscE lam φ (γ t)‖ ≤ 1 := fun t ht =>
    norm_oscE_le_one hlam.le (hIm t ht)
  refine ⟨(1 / (Complex.I * lam)) ^ 2 *
    ∫ t in a..b, oscQ g g1 g2 φ1 φ2 φ3 (γ t) * γ' t * oscE lam φ (γ t), ?_, ?_⟩
  · exact path_ibp_twice hab hlam.ne' d
  · have hnorm2 : ‖(1 / (Complex.I * (lam : ℂ))) ^ 2‖ = 1 / lam ^ 2 := by
      rw [norm_pow, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hlam.le]
      simp
    rw [norm_mul, hnorm2]
    exact mul_le_mul_of_nonneg_left (norm_integral_oscQ_le hab hm hE hφ1 hφ2 hφ3 hg0 hg1 hg2 hwi)
      (by positivity)

/-- **Chart invariance of the first boundary functional.**  Class: proved.  If `V' ≠ 0` and `φ' ≠ 0`, then
`(g V')/(φ' V') · E = g/φ' · E`. -/
theorem oscBd_chart_value {gv φ1v Vp E : ℂ} (hVp : Vp ≠ 0) (hφ1 : φ1v ≠ 0) :
    gv * Vp / (φ1v * Vp) * E = gv / φ1v * E := by
  field_simp

/-- **Chart invariance of the second boundary functional.**  Class: proved.  With `g_s = (g∘V)V'`,
`g_s' = (g'∘V)V'² + (g∘V)V''`, `φ_s' = (φ'∘V)V'`, `φ_s'' = (φ''∘V)V'² + (φ'∘V)V''` (all at one point):
`H_s/φ_s' · E = H/φ' · E` with `H_s = (g_s'φ_s' - g_sφ_s'')/φ_s'²`, `H = (g'φ' - gφ'')/φ'²`. -/
theorem oscHBd_chart_value {gv g1v φ1v φ2v Vp Vpp E : ℂ} (hVp : Vp ≠ 0) (hφ1 : φ1v ≠ 0) :
    ((g1v * Vp ^ 2 + gv * Vpp) * (φ1v * Vp) - gv * Vp * (φ2v * Vp ^ 2 + φ1v * Vpp)) /
        (φ1v * Vp) ^ 2 / (φ1v * Vp) * E =
      (g1v * φ1v - gv * φ2v) / φ1v ^ 2 / φ1v * E := by
  field_simp
  ring

/-- info: 'FormalResearch.Analysis.OscIbp.osc_arc_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms osc_arc_explicit

/-- info: 'FormalResearch.Analysis.OscIbp.oscBd_chart_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oscBd_chart_value

/-- info: 'FormalResearch.Analysis.OscIbp.oscHBd_chart_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oscHBd_chart_value

end

end FormalResearch.Analysis.OscIbp
