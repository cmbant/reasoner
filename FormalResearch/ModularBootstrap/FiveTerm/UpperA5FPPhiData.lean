module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPhiCalc

/-! # A5 defect: pointwise bounds of `Φ` and `Φ'`

At a window point `w` (`G(s w) > 0`, `τ(G(s w)) = s w`) with `τ' ≥ m > 0`, `|τ''| ≤ M2` at `x = G(s w)` and `F` differentiable at `x` with `|F|, |F'| ≤ F0, F1`:
`deriv Φ w = F' (s/τ')² - F s² τ''/τ'³`, `|Φ| ≤ F0 s/m`, `|Φ'| ≤ F1 (s/m)² + F0 s² M2/m³`.
`langerTau_d2`: `τ'` is differentiable on `(0, ∞)` (so `τ''` makes sense).
Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPhiData

open UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped UpperA5FPChartX UpperA5FPPhiCalc

theorem langerTau_d2 {x : ℝ} (hx : 0 < x) : HasDerivAt (deriv langerTau) (deriv (deriv langerTau) x) x := by
  have hτ2 : ContDiffOn ℝ 2 langerTau (Ioi 0) := contDiffOn_langerTau 2
  have hτ1 : ContDiffOn ℝ 1 (deriv langerTau) (Ioi 0) := hτ2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact ((hτ1.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt

theorem phi_pointwise {F G : ℝ → ℝ} {s w F0 F1 m M2 : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hG : HasDerivAt G (deriv langerTau (G (s * w)))⁻¹ (s * w)) (hx : 0 < G (s * w))
    (hτ : m ≤ deriv langerTau (G (s * w))) (hM : |deriv (deriv langerTau) (G (s * w))| ≤ M2)
    (hF : HasDerivAt F (deriv F (G (s * w))) (G (s * w)))
    (hF0 : |F (G (s * w))| ≤ F0) (hF1 : |deriv F (G (s * w))| ≤ F1) :
    |phiOf F G s w| ≤ F0 * (s / m) ∧
      |deriv (phiOf F G s) w| ≤ F1 * (s / m) ^ 2 + F0 * (s ^ 2 * M2 / m ^ 3) := by
  have hne : deriv langerTau (G (s * w)) ≠ 0 := (lt_of_lt_of_le hm hτ).ne'
  have hd := phi_hasDerivAt hG (langerTau_d2 hx) hF hne
  refine ⟨phi_bound hs hm hτ hF0, ?_⟩
  rw [hd.deriv]
  exact phi_deriv_bound hs.le hm hτ hF0 hF1 hM

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPhiData.phi_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phi_pointwise

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPhiData
