module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQIdent

/-! # A5 defect, `Q` structure: the tip jets of the chart data

With `Qt''(0) = 7π²/30` (`qt_data`): `q'(0) = Qt''(0)/2` (`q = dslope Qt 0`), `X_h(0) = -7π/(15√2)` (so `|a₁| (λ/κ) X_h(0) = λ c_Sm`) and
`Gτ'(0) = -4π/(15√2) = g₁^{geo}` (at `δ = 0`).  These are the identities that make the fp_matching constants `c₁, c₂` equal to `a Q(0), a Q'(0)`.
Class: proved. -/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQJet

open UpperA5FPQChart UpperA5FPQIdent FormalResearch.ModularBootstrap

theorem q_contDiff {Qt : ℝ → ℝ} {ρ : ℝ} (H : ChartHyp Qt ρ) :
    ContDiffOn ℝ 3 (dslope Qt 0) (Ioo (-ρ) ρ) := by
  have hU : IsOpen (Ioo (-ρ) ρ) := isOpen_Ioo
  have h0U : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith [H.hρ], H.hρ⟩
  have hQ4 : ContDiffOn ℝ (3 + 1 : ℕ) Qt (Ioo (-ρ) ρ) := by exact_mod_cast H.hQ
  have hJ := UpperE7.contDiffOn_dslope_joint hU (convex_Ioo _ _) 3 hQ4
  have := hJ.comp (f := fun τ : ℝ => (τ, (0 : ℝ))) (by fun_prop : ContDiff ℝ 3 _).contDiffOn
    (fun τ hτ => ⟨hτ, h0U⟩)
  exact_mod_cast this

/-- `q'(0) = Qt''(0)/2`. -/
theorem q_deriv_zero {Qt : ℝ → ℝ} {ρ : ℝ} (H : ChartHyp Qt ρ) :
    HasDerivAt (dslope Qt 0) (deriv (deriv Qt) 0 / 2) 0 := by
  have hU : IsOpen (Ioo (-ρ) ρ) := isOpen_Ioo
  have h0U : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith [H.hρ], H.hρ⟩
  have hq3 := q_contDiff H
  have hq2 : ContDiffOn ℝ 2 (dslope Qt 0) (Ioo (-ρ) ρ) := hq3.of_le (by norm_num)
  have hqd1 : ContDiffOn ℝ 2 (deriv (dslope Qt 0)) (Ioo (-ρ) ρ) := hq3.deriv_of_isOpen hU (by norm_cast)
  have hq1 : ∀ τ ∈ Ioo (-ρ) ρ, HasDerivAt (dslope Qt 0) (deriv (dslope Qt 0) τ) τ := fun τ hτ =>
    ((hq3.contDiffAt (hU.mem_nhds hτ)).differentiableAt (by norm_num)).hasDerivAt
  have hq1' : HasDerivAt (deriv (dslope Qt 0)) (deriv (deriv (dslope Qt 0)) 0) 0 :=
    ((hqd1.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by norm_num)).hasDerivAt
  -- Qt = τ q near 0
  have hQeq : ∀ τ ∈ Ioo (-ρ) ρ, Qt τ = τ * dslope Qt 0 τ := fun τ _ => qt_factor H
  have hd1 : deriv Qt =ᶠ[𝓝 0] fun τ => dslope Qt 0 τ + τ * deriv (dslope Qt 0) τ := by
    filter_upwards [hU.mem_nhds h0U] with τ hτ
    have hev : Qt =ᶠ[𝓝 τ] fun τ => τ * dslope Qt 0 τ := by
      filter_upwards [hU.mem_nhds hτ] with σ hσ using hQeq σ hσ
    have := ((hasDerivAt_id τ).mul (hq1 τ hτ)).congr_of_eventuallyEq hev
    rw [this.deriv]; simp
  have h2 : HasDerivAt (fun τ => dslope Qt 0 τ + τ * deriv (dslope Qt 0) τ)
      (deriv (dslope Qt 0) 0 + (1 * deriv (dslope Qt 0) 0 + 0 * deriv (deriv (dslope Qt 0)) 0)) 0 := by
    have := (hq1 0 h0U).add ((hasDerivAt_id (0 : ℝ)).mul hq1')
    refine this.congr_deriv ?_
    simp
  have h3 : deriv (deriv Qt) 0 = 2 * deriv (dslope Qt 0) 0 := by
    rw [hd1.deriv_eq, h2.deriv]; ring
  rw [h3]
  have := hq1 0 h0U
  convert this using 1; ring

theorem Xh_zero {Qt : ℝ → ℝ} {ρ : ℝ} (H : ChartHyp Qt ρ) (hQ2 : deriv (deriv Qt) 0 = 7 * π ^ 2 / 30) :
    Xh Qt 0 = -(7 * π / (15 * √2)) := by
  have hq := q_deriv_zero H
  have hqv : dslope Qt 0 0 = π / (2 * √2) := by rw [dslope_same, H.hder]
  have hdd : dslope (dslope Qt 0) 0 0 = 7 * π ^ 2 / 60 := by
    rw [dslope_same, hq.deriv, hQ2]; ring
  unfold Xh
  rw [hdd, hqv, H.h0]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hπ := Real.pi_pos
  field_simp
  nlinarith only [hsq]

theorem Gt_deriv_zero {Qt : ℝ → ℝ} {ρ : ℝ} (H : ChartHyp Qt ρ) (hQ2 : deriv (deriv Qt) 0 = 7 * π ^ 2 / 30) :
    deriv (Gt Qt) 0 = -(4 * π / (15 * √2)) := by
  have hU : IsOpen (Ioo (-ρ) ρ) := isOpen_Ioo
  have h0U : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith [H.hρ], H.hρ⟩
  have hq := q_deriv_zero H
  have hqv : dslope Qt 0 0 = π / (2 * √2) := by rw [dslope_same, H.hder]
  have hd1 : ContDiffOn ℝ 3 (deriv Qt) (Ioo (-ρ) ρ) := H.hQ.deriv_of_isOpen hU (by norm_cast)
  have hQd : HasDerivAt Qt (deriv Qt 0) 0 :=
    (((H.hQ.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by norm_num))).hasDerivAt
  have hQdd : HasDerivAt (deriv Qt) (deriv (deriv Qt) 0) 0 :=
    (((hd1.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by norm_num))).hasDerivAt
  have hq0 : 0 < dslope Qt 0 0 := by
    rw [hqv]; positivity
  have hsq : HasDerivAt (fun τ => √(dslope Qt 0 τ)) (deriv (dslope Qt 0) 0 / (2 * √(dslope Qt 0 0))) 0 :=
    hq.sqrt hq0.ne' |>.congr_deriv (by rw [hq.deriv])
  have hq' : HasDerivAt (dslope Qt 0) (deriv (deriv Qt) 0 / 2) 0 := hq
  have hNum : HasDerivAt (fun τ => √(π / (2 * √2)) * (1 - Qt τ) * deriv Qt τ)
      (√(π / (2 * √2)) * (-(deriv Qt 0) * deriv Qt 0 + (1 - Qt 0) * deriv (deriv Qt) 0)) 0 := by
    have h1 : HasDerivAt (fun τ => 1 - Qt τ) (-(deriv Qt 0)) 0 := by simpa using hQd.const_sub 1
    have := ((h1.const_mul (√(π / (2 * √2)))).mul hQdd)
    convert this using 1
    ring
  have hDen : HasDerivAt (fun τ => dslope Qt 0 τ * √(dslope Qt 0 τ))
      (deriv (deriv Qt) 0 / 2 * √(dslope Qt 0 0) + dslope Qt 0 0 * (deriv (dslope Qt 0) 0 / (2 * √(dslope Qt 0 0)))) 0 :=
    hq'.mul hsq
  have hG := hNum.div hDen (by positivity)
  have hGt : deriv (Gt Qt) 0 = _ := hG.deriv
  rw [hGt, hq.deriv, hQ2, H.h0, H.hder, hqv]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hπ := Real.pi_pos
  have hq0' : 0 < π / (2 * √2) := by positivity
  set r := √(π / (2 * √2)) with hr
  have hrr : r * r = π / (2 * √2) := Real.mul_self_sqrt hq0'.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hq0'
  have hr2 : r ^ 2 = π / (2 * √2) := by rw [sq]; exact hrr
  have h22 : √2 ^ 2 = 2 := by rw [sq]; exact hs2
  field_simp
  rw [hr2]
  field_simp
  ring_nf
  rw [h22]; norm_num

theorem Gt_zero {Qt : ℝ → ℝ} {ρ : ℝ} (H : ChartHyp Qt ρ) : Gt Qt 0 = 1 := by
  have hqv : dslope Qt 0 0 = π / (2 * √2) := by rw [dslope_same, H.hder]
  unfold Gt
  rw [H.h0, H.hder, hqv]
  have hq0' : 0 < π / (2 * √2) := by positivity
  have hr0 : 0 < √(π / (2 * √2)) := Real.sqrt_pos.2 hq0'
  field_simp
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQJet.q_deriv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms q_deriv_zero

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQJet.Xh_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Xh_zero

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQJet.Gt_deriv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Gt_deriv_zero

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQJet.Gt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Gt_zero

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPQJet
