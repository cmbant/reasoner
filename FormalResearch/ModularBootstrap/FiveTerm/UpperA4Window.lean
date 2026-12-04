module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Tred
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA4

/-!
# FIVE-U assembly A4, step A4.1 (window facts): `v = κ σ̂(x) ≥ |a_1| + d` on `[χ'_1, x_split]`

The Airy variable `v = κ σ̂(x)` of `E4`/`E7`/`E8cell` on the Region-I window `x ∈ [χ'_1(d), x_split]` satisfies
`v ≥ |a_1| + d`, and `v ≥ 1` for `|d| ≤ 1`: `σ̂(χ'_1) = (|a_1| + d)/κ` is the first-site relation of `E1`
(`tauHat χ'_1 = λ(|a_1| + d)/κ`, `σ̂ = τ̂/λ`) and `σ̂` is monotone on `[ξ_*, x_split]` (`UpperE7.sigmaHatOf_strictMonoOn`).
This is the TeX's "for `x ≥ χ'_1` one has `v ≥ |a_1| + d`" (C13 (3)), needed to use `E4` (`1 ≤ v` clauses of `E4b`) and the
cells of `E8cell`.  Only the tip datum `D : OuterTipDatum` enters (so every `UpperDatum` specialises through `toOuterTipDatum`).
The Virasoro declarations are the instances at `P0` with the Virasoro `σ̂`, `χ'_1`, `x_split`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4
open UpperDesign FormalResearch.Special
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip (OuterTipDatum)
open FormalResearch.ModularBootstrap.FiveTerm.UpperE1 (tauHatOf sigmaHatOf chi1Of xsplitOf)

/-- The first-site relation at one value: `t = λ(|a_1| + d)/κ` gives `κ (t/λ) = |a_1| + d`. -/
lemma kappa_div_lam_chi1 {c d t : ℝ} (hc : 0 < c) (h : t = lam c * (|airyZero 1| + d) / kappaComb) :
    kappaComb * (t / lam c) = |airyZero 1| + d := by
  have hl : 0 < lam c := UpperE7.lam_pos' hc
  have hk : 0 < kappaComb := kappaComb_pos
  rw [h]
  field_simp

/-- A monotone `σ` on `[s, t]` keeps `κ σ(x) ≥ |a_1| + d` for `x ∈ [a, t]` once `κ σ(a) = |a_1| + d` at `a ≥ s`. -/
lemma kappa_sigma_ge_of_monotoneOn {σ : ℝ → ℝ} {s t a x d : ℝ} (hm : MonotoneOn σ (Icc s t))
    (ha : s ≤ a) (hax : a ≤ x) (hxt : x ≤ t) (hκ : kappaComb * σ a = |airyZero 1| + d) :
    |airyZero 1| + d ≤ kappaComb * σ x := by
  rw [← hκ]
  exact mul_le_mul_of_nonneg_left (hm ⟨ha, hax.trans hxt⟩ ⟨ha.trans hax, hxt⟩ hax) kappaComb_pos.le

/-! ### Over the tip datum `D` (`FIVE-W` U10) -/

/-- The first-site relation in the `σ̂^{(D)}` variable: `κ σ̂^{(D)}(χ'_1) = |a_1| + d`. -/
theorem kappa_sigmaHatOf_chi1 (D : OuterTipDatum) {P0 : CutoffParams} {c d : ℝ} (hc : 0 < c)
    (h : tauHatOf D P0 c (chi1Of D P0 c d) = lam c * (|airyZero 1| + d) / kappaComb) :
    kappaComb * sigmaHatOf D P0 c (chi1Of D P0 c d) = |airyZero 1| + d := by
  unfold sigmaHatOf
  exact kappa_div_lam_chi1 hc h

/-- **A4.1 over `D`: `v ≥ |a_1| + d` on the window.**  For `ν_0 ≤ k_tip/10` there is `c_1` such that for `c ≥ c_1`, if
`ξ_* < χ'_1` and `κ σ̂(χ'_1) = |a_1| + d` (both `E1`), then `|a_1| + d ≤ κ σ̂(x)` for `x ∈ [χ'_1, x_split]`. -/
theorem v_ge_firstOf (D : OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, xiStar < chi1Of D P0 c d →
      kappaComb * sigmaHatOf D P0 c (chi1Of D P0 c d) = |airyZero 1| + d →
      ∀ x : ℝ, chi1Of D P0 c d ≤ x → x ≤ xsplitOf D P0 c →
        |airyZero 1| + d ≤ kappaComb * sigmaHatOf D P0 c x := by
  obtain ⟨r1, hr1, -, c1, hc1, h⟩ := UpperE7.sigmaHatOf_strictMonoOn D P0 hν
  refine ⟨c1, hc1, fun c hc d hξ hκ x hx1 hx2 => ?_⟩
  exact kappa_sigma_ge_of_monotoneOn ((h c hc xiStar (by linarith)).monotoneOn) hξ.le hx1 hx2 hκ

/-! ### Virasoro instances -/

/-- The first-site relation in the `σ̂` variable: `κ σ̂(χ'_1) = |a_1| + d` (from `tauHat χ'_1 = λ(|a_1| + d)/κ`, `λ > 0`). -/
theorem kappa_sigmaHat_chi1 {P0 : CutoffParams} {c d : ℝ} (hc : 0 < c)
    (h : tauHat P0 c (chi1 P0 c d) = lam c * (|airyZero 1| + d) / kappaComb) :
    kappaComb * sigmaHat P0 c (chi1 P0 c d) = |airyZero 1| + d := by
  unfold sigmaHat
  exact kappa_div_lam_chi1 hc h

/-- **A4.1: `v ≥ |a_1| + d` on the window** (Virasoro instance of `v_ge_firstOf`). -/
theorem v_ge_first (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, xiStar < chi1 P0 c d →
      kappaComb * sigmaHat P0 c (chi1 P0 c d) = |airyZero 1| + d →
      ∀ x : ℝ, chi1 P0 c d ≤ x → x ≤ xsplit P0 c → |airyZero 1| + d ≤ kappaComb * sigmaHat P0 c x := by
  obtain ⟨r1, hr1, -, c1, hc1, h⟩ := UpperE7.sigmaHat_strictMonoOn P0 hν
  refine ⟨c1, hc1, fun c hc d hξ hκ x hx1 hx2 => ?_⟩
  exact kappa_sigma_ge_of_monotoneOn ((h c hc xiStar (by linarith)).monotoneOn) hξ.le hx1 hx2 hκ

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4.kappa_div_lam_chi1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kappa_div_lam_chi1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4.kappa_sigma_ge_of_monotoneOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kappa_sigma_ge_of_monotoneOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4.kappa_sigmaHatOf_chi1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kappa_sigmaHatOf_chi1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4.v_ge_firstOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v_ge_firstOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4.kappa_sigmaHat_chi1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kappa_sigmaHat_chi1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4.v_ge_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v_ge_first

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4
