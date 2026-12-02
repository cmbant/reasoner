module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPTipChart
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartX

/-! # A5 defect: calculus of the `I2` density `Φ` in the unshifted chart

For the chart `x(w) = G(s w)` (`G` the inverse of `τ` through the tip) and a density `F` (later `pw C_pre c^{1/3}`), set
`Φ w = F(x w) x'(w)` with `x'(w) = s/τ'(x w)`.  Then `Φ' = F'(x) x'^2 - F(x) s² τ''(x)/τ'(x)³`, so
`|Φ| ≤ F0 s/m` and `|Φ'| ≤ F1 s²/m² + F0 s² M2/m³` for `|F| ≤ F0`, `|F'| ≤ F1`, `τ' ≥ m > 0`, `|τ''| ≤ M2`.
`phiOf_contDiffOn`: `Φ` is `C¹` on `{w : s w > -ε}` when `F` is `C¹` on `(0,∞)`.
Class: proved. -/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPhiCalc

open UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped UpperA5FPChartX

noncomputable def phiOf (F G : ℝ → ℝ) (s w : ℝ) : ℝ :=
  F (G (s * w)) * (s * (deriv langerTau (G (s * w)))⁻¹)

theorem phi_hasDerivAt {F G : ℝ → ℝ} {s w F' : ℝ}
    (hG : HasDerivAt G (deriv langerTau (G (s * w)))⁻¹ (s * w))
    (hτ' : HasDerivAt (deriv langerTau) (deriv (deriv langerTau) (G (s * w))) (G (s * w)))
    (hF : HasDerivAt F F' (G (s * w))) (hne : deriv langerTau (G (s * w)) ≠ 0) :
    HasDerivAt (phiOf F G s)
      (F' * (s * (deriv langerTau (G (s * w)))⁻¹) ^ 2 +
        F (G (s * w)) * (-(s ^ 2 * deriv (deriv langerTau) (G (s * w)) / deriv langerTau (G (s * w)) ^ 3))) w := by
  have hx := x_deriv hG
  have h1 := hF.comp w hx
  have h2 := hτ'.comp w hx
  have h3 := (h2.inv hne).const_mul s
  have h4 := h1.mul h3
  refine h4.congr_deriv ?_
  simp only [Pi.inv_apply, Function.comp_apply]
  field_simp

theorem phi_bound {F G : ℝ → ℝ} {s w F0 m : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hτ : m ≤ deriv langerTau (G (s * w))) (hF0 : |F (G (s * w))| ≤ F0) :
    |phiOf F G s w| ≤ F0 * (s / m) := by
  have hp : 0 < deriv langerTau (G (s * w)) := lt_of_lt_of_le hm hτ
  unfold phiOf
  rw [abs_mul, abs_mul, abs_of_pos hs, abs_inv, abs_of_pos hp]
  have h1 : (deriv langerTau (G (s * w)))⁻¹ ≤ m⁻¹ := inv_anti₀ hm hτ
  have h0 : 0 ≤ F0 := (abs_nonneg _).trans hF0
  calc |F (G (s * w))| * (s * (deriv langerTau (G (s * w)))⁻¹) ≤ F0 * (s * m⁻¹) := by gcongr
    _ = F0 * (s / m) := by rw [div_eq_mul_inv]

theorem phi_deriv_bound {F G : ℝ → ℝ} {s w F0 F1 m M2 F' : ℝ} (_hs : 0 ≤ s) (hm : 0 < m)
    (hτ : m ≤ deriv langerTau (G (s * w))) (hF0 : |F (G (s * w))| ≤ F0) (hF1 : |F'| ≤ F1)
    (hM : |deriv (deriv langerTau) (G (s * w))| ≤ M2) :
    |F' * (s * (deriv langerTau (G (s * w)))⁻¹) ^ 2 +
        F (G (s * w)) * (-(s ^ 2 * deriv (deriv langerTau) (G (s * w)) / deriv langerTau (G (s * w)) ^ 3))| ≤
      F1 * (s / m) ^ 2 + F0 * (s ^ 2 * M2 / m ^ 3) := by
  have hp : 0 < deriv langerTau (G (s * w)) := lt_of_lt_of_le hm hτ
  have h0 : 0 ≤ F0 := (abs_nonneg _).trans hF0
  have h1 : 0 ≤ F1 := (abs_nonneg _).trans hF1
  have hM0 : 0 ≤ M2 := (abs_nonneg _).trans hM
  set t := deriv langerTau (G (s * w)) with ht
  have hi : t⁻¹ ≤ m⁻¹ := inv_anti₀ hm hτ
  have hsq : |(s * t⁻¹) ^ 2| ≤ (s / m) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have : s * t⁻¹ ≤ s / m := by rw [div_eq_mul_inv]; gcongr
    exact pow_le_pow_left₀ (by positivity) this 2
  have hx2 : |-(s ^ 2 * deriv (deriv langerTau) (G (s * w)) / t ^ 3)| ≤ s ^ 2 * M2 / m ^ 3 := by
    rw [abs_neg, abs_div, abs_mul, abs_of_pos (pow_pos hp 3), abs_of_nonneg (sq_nonneg s)]
    have h3 : m ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hm.le hτ 3
    calc s ^ 2 * |deriv (deriv langerTau) (G (s * w))| / t ^ 3 ≤ s ^ 2 * M2 / t ^ 3 := by gcongr
      _ ≤ s ^ 2 * M2 / m ^ 3 := by gcongr
  calc _ ≤ |F' * (s * t⁻¹) ^ 2| + |F (G (s * w)) * (-(s ^ 2 * deriv (deriv langerTau) (G (s * w)) / t ^ 3))| :=
        abs_add_le _ _
    _ ≤ F1 * (s / m) ^ 2 + F0 * (s ^ 2 * M2 / m ^ 3) := by
        rw [abs_mul, abs_mul]
        gcongr

theorem phiOf_contDiffOn {F G : ℝ → ℝ} {s ε : ℝ}
    (hGpos : ∀ t, -ε < t → 0 < G t)
    (hGd : ∀ t, -ε < t → HasDerivAt G (deriv langerTau (G t))⁻¹ t)
    (hFc : ContDiffOn ℝ 1 F (Ioi 0)) :
    ContDiffOn ℝ 1 (phiOf F G s) {w | -ε < s * w} := by
  have hopen : IsOpen {w : ℝ | -ε < s * w} := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hτ2 : ContDiffOn ℝ 2 langerTau (Ioi 0) := contDiffOn_langerTau 2
  have hτ1 : ContDiffOn ℝ 1 (deriv langerTau) (Ioi 0) := hτ2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hτ0 : ContDiffOn ℝ 1 langerTau (Ioi 0) := hτ2.of_le (by norm_num)
  have hτ'pos : ∀ t, -ε < t → deriv langerTau (G t) ≠ 0 := by
    intro t ht
    have hp := hGpos t ht
    have := deriv_langerTau_pos hp
    exact this.ne'
  -- `G` is `C¹` on `(-ε, ∞)`
  have hGdiff : DifferentiableOn ℝ G (Ioi (-ε)) := fun t ht => (hGd t ht).differentiableAt.differentiableWithinAt
  have hGcont : ContinuousOn G (Ioi (-ε)) := hGdiff.continuousOn
  have hderiv : ContinuousOn (deriv G) (Ioi (-ε)) := by
    have h1 : ContinuousOn (fun t => (deriv langerTau (G t))⁻¹) (Ioi (-ε)) := by
      refine ContinuousOn.inv₀ ?_ (fun t ht => hτ'pos t ht)
      exact hτ1.continuousOn.comp hGcont (fun t ht => hGpos t ht)
    exact h1.congr (fun t ht => (hGd t ht).deriv)
  have hGc : ContDiffOn ℝ 1 G (Ioi (-ε)) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num]
    exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).2 ⟨hGdiff, by simp, by simpa using hderiv⟩
  have hx : ContDiffOn ℝ 1 (fun w => G (s * w)) {w | -ε < s * w} := by
    refine hGc.comp (contDiff_const.mul contDiff_id).contDiffOn ?_
    intro w hw; exact hw
  have hxpos : ∀ w ∈ {w : ℝ | -ε < s * w}, G (s * w) ∈ Ioi (0 : ℝ) := fun w hw => hGpos _ hw
  have hA : ContDiffOn ℝ 1 (fun w => F (G (s * w))) {w | -ε < s * w} := hFc.comp hx hxpos
  have hB : ContDiffOn ℝ 1 (fun w => deriv langerTau (G (s * w))) {w | -ε < s * w} := hτ1.comp hx hxpos
  have hC : ContDiffOn ℝ 1 (fun w => (deriv langerTau (G (s * w)))⁻¹) {w | -ε < s * w} :=
    hB.inv (fun w hw => hτ'pos _ hw)
  exact hA.mul (contDiffOn_const.mul hC)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPhiCalc.phiOf_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phiOf_contDiffOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPhiCalc.phi_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phi_hasDerivAt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPhiCalc.phi_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phi_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPhiCalc.phi_deriv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phi_deriv_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPhiCalc
