module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref

/-!
# FIVE-U assembly A4, Mid cells: the sharp `E7` window lower bound

`e7_window_lower_sharp`: `(1 - e) PrefA4 Re W ≤ u e^{c'L}` when `|E_sm + Ξ| ≤ e` and `Re W ≥ 0` (`exp t ≥ 1 + t`).  The Mid comparison is
tight (leading terms cancel exactly), so the factor `1/2` of `e7_window_lower` is not available there; `e` is `C(c'^{-1} + λ n^{-1/3})`,
absorbed by the buffer terms.  Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Ramped

theorem e7_window_lower_sharp {P : UpperParams} {c d x Esm Xi e : ℝ} (hc : 0 < c)
    (hid : uProf P c d x * Real.exp (c * Lfun x) =
      (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
        kappaComb * (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
          Fexact P.toCutoffParams c x *
          Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar) + (Esm + Xi)))
    (hE : |Esm + Xi| ≤ e)
    (hW : 0 ≤ (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re) :
    (1 - e) * PrefA4 P.toCutoffParams c x *
        (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re ≤
      uProf P c d x * Real.exp (c * Lfun x) := by
  have hpref := PrefA4_nonneg P.toCutoffParams hc x
  have hexp : 1 - e ≤ Real.exp (Esm + Xi) := by
    have h1 := (abs_le.mp hE).1
    have := Real.add_one_le_exp (Esm + Xi)
    linarith
  rw [hid, Real.exp_add]
  have e' : (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
        kappaComb * (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
          Fexact P.toCutoffParams c x *
          (Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar)) *
            Real.exp (Esm + Xi)) =
      PrefA4 P.toCutoffParams c x * (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
        Real.exp (Esm + Xi) := by
    unfold PrefA4; ring
  rw [e']
  have := mul_nonneg hpref hW
  nlinarith only [mul_le_mul_of_nonneg_left hexp this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref.e7_window_lower_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_window_lower_sharp

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref
