module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE5Strip

/-!
# FIVE-U package E6, S8: continuity of the real-axis profile

`uProf_continuous`: `x ↦ u(x) = Re h_0(x; d)` is continuous on `ℝ` (strip continuation of `h_0`,
`UpperE5.h0Vir_stripContinuation`), for `0 < δ < 1/10` and `ε'_k ≤ 1/8` (`k ≥ 2`).  Used in the node-continuity step of the
floor clause.  Class: proved.
-/

@[expose] public section

open Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open UpperDesign

/-- Continuity of `x ↦ u^{(D)}(x) = Re h_0^{(D)}(x)` on `ℝ` for any `D : UpperDatum`. -/
theorem uProfOf_continuous (D : OuterStrip.UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c < 1 / 10)
    (hw : ∀ k : ℕ, 2 ≤ k → |OuterStrip.epsPrimeOf D P c k| ≤ 1 / 8) :
    Continuous (OuterStrip.uProfOf D P c d) := by
  have hS := UpperE5.h0Of_stripContinuation D P hc d hδ0 hδ1 hw
  have h1 : ContinuousOn (fun x : ℝ => OuterStrip.h0Of D P c d (x : ℂ)) univ :=
    hS.cont.comp Complex.continuous_ofReal.continuousOn (fun x _ => by
      show |((x : ℝ) : ℂ).im| ≤ 1 / 2; simp)
  have h2 : Continuous (fun x : ℝ => OuterStrip.h0Of D P c d (x : ℂ)) := continuousOn_univ.mp h1
  exact Complex.continuous_re.comp h2

theorem uProf_continuous (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (hδ0 : 0 < delta P.toCutoffParams c) (hδ1 : delta P.toCutoffParams c < 1 / 10)
    (hw : ∀ k : ℕ, 2 ≤ k → |epsPrime P c k| ≤ 1 / 8) : Continuous (uProf P c d) := by
  have hS := UpperE5.h0Vir_stripContinuation P hc d hδ0 hδ1 hw
  have h1 : ContinuousOn (fun x : ℝ => h0Vir P c d (x : ℂ)) univ :=
    hS.cont.comp Complex.continuous_ofReal.continuousOn (fun x _ => by
      show |((x : ℝ) : ℂ).im| ≤ 1 / 2
      simp)
  have h2 : Continuous (fun x : ℝ => h0Vir P c d (x : ℂ)) := continuousOn_univ.mp h1
  exact Complex.continuous_re.comp h2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.uProf_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uProf_continuous

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
