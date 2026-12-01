module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Tred
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA4

/-!
# FIVE-U assembly A4, step A4.1 (window facts): `v = κ σ̂(x) ≥ |a_1| + d` on `[χ'_1, x_split]`

The Airy variable `v = κ σ̂(x)` of `E4`/`E7`/`E8cell` on the Region-I window `x ∈ [χ'_1(d), x_split]` satisfies
`v ≥ |a_1| + d`, and `v ≥ 1` for `|d| ≤ 1`: `σ̂(χ'_1) = (|a_1| + d)/κ` is the first-site relation of `E1`
(`tauHat χ'_1 = λ(|a_1| + d)/κ`, `σ̂ = τ̂/λ`) and `σ̂` is monotone on `[ξ_*, x_split]` (`UpperE7.sigmaHat_strictMonoOn`).
This is the TeX's "for `x ≥ χ'_1` one has `v ≥ |a_1| + d`" (C13 (3)), needed to use `E4` (`1 ≤ v` clauses of `E4b`) and the
cells of `E8cell`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4
open UpperDesign FormalResearch.Special

/-- The first-site relation in the `σ̂` variable: `κ σ̂(χ'_1) = |a_1| + d` (from `tauHat χ'_1 = λ(|a_1| + d)/κ`, `λ > 0`). -/
theorem kappa_sigmaHat_chi1 {P0 : CutoffParams} {c d : ℝ} (hc : 0 < c)
    (h : tauHat P0 c (chi1 P0 c d) = lam c * (|airyZero 1| + d) / kappaComb) :
    kappaComb * sigmaHat P0 c (chi1 P0 c d) = |airyZero 1| + d := by
  have hl : 0 < lam c := UpperE7.lam_pos' hc
  have hk : 0 < kappaComb := kappaComb_pos
  unfold sigmaHat
  rw [h]
  field_simp

/-- **A4.1: `v ≥ |a_1| + d` on the window.**  For `ν_0 ≤ k_tip/10` there is `c_1` such that for `c ≥ c_1`, if
`ξ_* < χ'_1` and `κ σ̂(χ'_1) = |a_1| + d` (both `E1`), then `|a_1| + d ≤ κ σ̂(x)` for `x ∈ [χ'_1, x_split]`. -/
theorem v_ge_first (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, xiStar < chi1 P0 c d →
      kappaComb * sigmaHat P0 c (chi1 P0 c d) = |airyZero 1| + d →
      ∀ x : ℝ, chi1 P0 c d ≤ x → x ≤ xsplit P0 c → |airyZero 1| + d ≤ kappaComb * sigmaHat P0 c x := by
  obtain ⟨r1, hr1, -, c1, hc1, h⟩ := UpperE7.sigmaHat_strictMonoOn P0 hν
  refine ⟨c1, hc1, fun c hc d hξ hκ x hx1 hx2 => ?_⟩
  have hmono := (h c hc xiStar (by linarith)).monotoneOn
  have hle : sigmaHat P0 c (chi1 P0 c d) ≤ sigmaHat P0 c x :=
    hmono ⟨hξ.le, hx1.trans hx2⟩ ⟨hξ.le.trans hx1, hx2⟩ hx1
  rw [← hκ]
  exact mul_le_mul_of_nonneg_left hle kappaComb_pos.le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4.kappa_sigmaHat_chi1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kappa_sigmaHat_chi1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4.v_ge_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v_ge_first

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4
