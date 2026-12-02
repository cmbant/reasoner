module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMacroBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPConst
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPRho

/-! # A5 defect: the `fp_matching` constants are `a Q(0)`, `a Q'(0)`

With the chart amplitude `Au` and `Q` of `Q_defect` (`Q(0) = z (Au(0) - 1)`, `Q'(0) = (Au(0) - 1 - λ c_Sm) + z (Au'(0) - (λ/κ) g₁)`) and the exact Laurent
constants of the slit vacuum primitive (`H0_id`, `H1_id`), the constants of `fp_matching`
`c₁ = A₀ b + (3/2) H₀`, `c₂ = A₀ a + A₁ b + H₁/2` (`A₀ = Au(0)`, `A₁ = Au'(0)`) equal `a Q(0)`, `a Q'(0)` (`a = 1/(2π)`, `b = (-z₁)/(2π)`).
Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMatchData

open FiveTerm.UpperDesign UpperA5FPConst FormalResearch.Special FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Upper.Comb

theorem c12_chart {c : ℝ} (hc : 0 < c) {Q Au : ℝ → ℝ}
    (hQ0 : Q 0 = |airyZero 1| * (Au 0 - 1))
    (hQ1 : deriv Q 0 = (Au 0 - 1 - lam c * cSmTip) +
      |airyZero 1| * (deriv Au 0 - lam c / kappaComb * g1GeoZero)) :
    (Au 0 * ((-airyZero 1) / (2 * π)) + 3 / 2 *
        ((kappaComb / lam c) ^ (3 / 2 : ℝ) * (3 * |airyZero 1| / (16 * c) * (-(1 / 3) * (√q0 * q0)⁻¹)))) =
      1 / (2 * π) * Q 0 ∧
    (Au 0 * (1 / (2 * π)) + deriv Au 0 * ((-airyZero 1) / (2 * π)) + 1 / 2 *
        ((kappaComb / lam c) ^ (1 / 2 : ℝ) *
          (c ^ (-(1 / 3) : ℝ) / cStar * alphaC * (-(√q0)⁻¹) +
            3 * |airyZero 1| / (16 * c) *
              ((√q0 * q0 ^ 2)⁻¹ * (7 * π ^ 2 / 30) / 4 + (√q0)⁻¹)))) =
      1 / (2 * π) * deriv Q 0 := by
  have habs : -airyZero 1 = |airyZero 1| := by rw [abs_of_neg (airyZero_neg 1)]
  rw [habs, H0_id hc, H1_id hc, hQ0, hQ1]
  have hπ := Real.pi_pos.ne'
  have hκ : kappaComb ≠ 0 := by unfold kappaComb; have := Real.pi_pos; positivity
  constructor
  · field_simp; ring
  · field_simp; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMatchData.c12_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c12_chart

/-- Second-order Taylor bound on `[0,1]` of a `C²` function (the constant is irrelevant to `fp_matching`'s conclusion). -/
theorem taylor_C2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ B : ℝ, ∀ v ∈ Icc (0 : ℝ) 1, |f v - f 0 - deriv f 0 * v| ≤ B * v ^ 2 := by
  have hf2 : ContDiff ℝ (1 + 1) f := by norm_num; exact hf
  have hd : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf2).2.2
  have hdd : Continuous (deriv (deriv f)) := by
    have : ContDiff ℝ (0 + 1) (deriv f) := by norm_num; exact hd
    exact ((contDiff_succ_iff_deriv (n := 0)).mp this).2.2.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hdd.continuousOn
  refine ⟨M, fun v hv => ?_⟩
  have := (UpperA5FPRho.taylor_two hf (M := M) (t := v) (fun z hz => by
    rw [uIcc_of_le hv.1] at hz
    have := hM z ⟨hz.1, hz.2.trans hv.2⟩
    rwa [Real.norm_eq_abs] at this)).2
  exact this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMatchData.taylor_C2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms taylor_C2

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPMatchData
