module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Tred
public import FormalResearch.ModularBootstrap.FiveTerm.UpperFexactOf
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8Pos

/-!
# FIVE-U assembly A4, step (β): the window prefactor and `exp(E_win) ≥ 1/2`

`PrefA4` is the explicit positive prefactor of the `E7` identity on the window (everything except `Re W_D^tip` and `e^{E_win}`):
`u(x) e^{c'L(x)} = PrefA4 · Re W(-κσ̂(x); d) · exp(E_sm + Ξ)`.

* `ewin_small`: from the `E7` bound `|E_sm + Ξ| ≤ C(c'^{-1} + λ (1 + |σ̂|)^{-1/2})`: `|E_sm + Ξ| ≤ log 2` for `c' ≥ c_1(C)`.
* `e7_window_lower`: if `|E_sm + Ξ| ≤ log 2` and `Re W ≥ 0` then `u e^{c'L} ≥ (1/2) PrefA4 Re W`.
* `A4PrefLower` (statement; proved in `UpperA4PrefLower`): `PrefA4 ≥ c_* c'` on compact windows in `(ξ_*, ∞)`.

Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- The `E7` prefactor as a function of the value `F` of `F_even^exact` (without `Re W` and `exp(E_win)`). Both
`PrefA4` (Virasoro `Fexact`) and `PrefA4Of` (general `FexactOf`) are instances, so each lemma is proved once. -/
noncomputable def prefOf (c x F : ℝ) : ℝ :=
  (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
    kappaComb * F *
    Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar))

/-- The `E7` prefactor (without `Re W` and `exp(E_win)`), Virasoro `Fexact`. -/
noncomputable def PrefA4 (P0 : CutoffParams) (c x : ℝ) : ℝ := prefOf c x (Fexact P0 c x)

/-- The `E7` prefactor over `D : OuterTipDatum`, with `F_even^exact` the general `FexactOf`. -/
noncomputable def PrefA4Of (D : OuterTipDatum) (P0 : CutoffParams) (c x : ℝ) : ℝ :=
  prefOf c x (UpperE10.FexactOf D P0 c x)

lemma prefOf_nonneg {c : ℝ} (hc : 0 < c) (x F : ℝ) (hF : 0 ≤ F) : 0 ≤ prefOf c x F := by
  have hl : 0 < lam c := UpperE7.lam_pos' hc
  have hk : 0 < kappaComb := kappaComb_pos
  unfold prefOf
  positivity

/-- `F_even^exact` is nonnegative over any outer tip datum (norm times exponential). -/
lemma FexactOf_nonneg (D : OuterTipDatum) (P0 : CutoffParams) (c x : ℝ) : 0 ≤ UpperE10.FexactOf D P0 c x :=
  mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

lemma PrefA4_nonneg (P0 : CutoffParams) {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 ≤ PrefA4 P0 c x := by
  unfold PrefA4
  exact prefOf_nonneg hc x _ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

lemma PrefA4Of_nonneg (D : OuterTipDatum) (P0 : CutoffParams) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    0 ≤ PrefA4Of D P0 c x :=
  prefOf_nonneg hc x _ (FexactOf_nonneg D P0 c x)

/-- **`E_win` is small**: `|E_sm + Ξ| ≤ C(c'^{-1} + λ(1+|σ̂|)^{-1/2}) ≤ log 2` for `c'` large. -/
theorem ewin_small {C : ℝ} (hC : 0 ≤ C) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ s E : ℝ,
    |E| ≤ C * (c⁻¹ + lam c * (1 + |s|) ^ (-(1 / 2) : ℝ)) → |E| ≤ Real.log 2 := by
  obtain ⟨cl, hcl, hL⟩ := UpperE1.lam_le_of_large (ε := Real.log 2 / (2 * (C + 1))) (by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
  refine ⟨max cl (2 * (C + 1) / Real.log 2), le_max_of_le_left hcl, fun c hc s E hE => ?_⟩
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hc1 : cl ≤ c := (le_max_left _ _).trans hc
  have hc2 : 2 * (C + 1) / Real.log 2 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hcl, hc1]
  have hlam := hL c hc1
  have hp : (1 + |s|) ^ (-(1 / 2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [abs_nonneg s]) (by norm_num)
  have hp0 : 0 ≤ (1 + |s|) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith only [abs_nonneg s]) _
  have hci : c⁻¹ ≤ Real.log 2 / (2 * (C + 1)) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hc0 (by positivity)]
    rw [div_le_iff₀ hl2] at hc2
    nlinarith only [hc2]
  have hl0 : 0 ≤ lam c := (UpperE7.lam_pos' hc0).le
  have h1 : lam c * (1 + |s|) ^ (-(1 / 2) : ℝ) ≤ Real.log 2 / (2 * (C + 1)) :=
    (mul_le_of_le_one_right hl0 hp).trans hlam
  have h2 : C * (c⁻¹ + lam c * (1 + |s|) ^ (-(1 / 2) : ℝ)) ≤ C * (2 * (Real.log 2 / (2 * (C + 1)))) :=
    mul_le_mul_of_nonneg_left (by linarith only [hci, h1]) hC
  have h3 : C * (2 * (Real.log 2 / (2 * (C + 1)))) ≤ Real.log 2 := by
    rw [show C * (2 * (Real.log 2 / (2 * (C + 1)))) = Real.log 2 * (C / (C + 1)) by field_simp]
    have : C / (C + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only
    nlinarith only [this, hl2]
  linarith only [hE, h2, h3]

/-- **Window lower bound, value form.** From the `E7` identity with real values `u = uProf`, `W = Re W_tip`,
`F = F_even^exact`, `W ≥ 0`, `F ≥ 0`, `|E_sm + Ξ| ≤ log 2`: `(1/2) prefOf c x F · W ≤ u e^{c'L}`. -/
theorem e7_window_core {c x u W F Esm Xi : ℝ} (hc : 0 < c) (hF : 0 ≤ F)
    (hid : u * Real.exp (c * Lfun x) =
      (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
        kappaComb * W * F *
          Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar) + (Esm + Xi)))
    (hE : |Esm + Xi| ≤ Real.log 2) (hW : 0 ≤ W) :
    1 / 2 * prefOf c x F * W ≤ u * Real.exp (c * Lfun x) := by
  have hpref := prefOf_nonneg hc x F hF
  have hexp : 1 / 2 ≤ Real.exp (Esm + Xi) := by
    have := (abs_le.mp hE).1
    calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      _ ≤ Real.exp (Esm + Xi) := Real.exp_le_exp.mpr this
  rw [hid, Real.exp_add]
  have e : (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
        kappaComb * W * F *
          (Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar)) *
            Real.exp (Esm + Xi)) =
      prefOf c x F * W * Real.exp (Esm + Xi) := by
    unfold prefOf; ring
  rw [e]
  have := mul_nonneg hpref hW
  nlinarith only [mul_le_mul_of_nonneg_left hexp this]

/-- **`u e^{c'L} ≥ (1/2) PrefA4 Re W`** from the `E7` identity, when `Re W ≥ 0` and `|E_sm + Ξ| ≤ log 2`
(Virasoro objects; instance of `e7_window_core`). -/
theorem e7_window_lower {P : UpperParams} {c d x Esm Xi : ℝ} (hc : 0 < c)
    (hid : uProf P c d x * Real.exp (c * Lfun x) =
      (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
        kappaComb * (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
          Fexact P.toCutoffParams c x *
          Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar) + (Esm + Xi)))
    (hE : |Esm + Xi| ≤ Real.log 2)
    (hW : 0 ≤ (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re) :
    1 / 2 * PrefA4 P.toCutoffParams c x *
        (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re ≤
      uProf P c d x * Real.exp (c * Lfun x) :=
  e7_window_core hc (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hid hE hW

/-- **`u e^{c'L} ≥ (1/2) PrefA4Of Re W` over `D : UpperDatum`** (general-weight form of `e7_window_lower`; the `E7Of`
identity). -/
theorem e7_window_lowerOf (D : UpperDatum) {P : UpperParams} {c d x Esm Xi : ℝ} (hc : 0 < c)
    (hid : uProfOf D P c d x * Real.exp (c * Lfun x) =
      (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
        kappaComb * (UpperE8.WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re *
          UpperE10.FexactOf D.toOuterTipDatum P.toCutoffParams c x *
          Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar) + (Esm + Xi)))
    (hE : |Esm + Xi| ≤ Real.log 2)
    (hW : 0 ≤ (UpperE8.WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re) :
    1 / 2 * PrefA4Of D.toOuterTipDatum P.toCutoffParams c x *
        (UpperE8.WtipOf D P c d ((-(kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)).re ≤
      uProfOf D P c d x * Real.exp (c * Lfun x) :=
  e7_window_core hc (FexactOf_nonneg _ _ _ _) hid hE hW

/-- **The window prefactor is `≳ c'`** on every compact window `[lo, hi] ⊂ [ξ_*, ∞)` (this is where the cells
`n ≤ n_0` live: `x ≥ χ'_1 > ξ_*`, `χ'_1 → ξ_*`), uniformly in `δ`.  Proved in `UpperA4PrefLower.a4PrefLower`. -/
def A4PrefLower : Prop :=
  ∀ lo hi : ℝ, xiStar ≤ lo → ∃ cStar : ℝ, 0 < cStar ∧ ∀ P0 : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ x : ℝ, lo ≤ x → x ≤ hi → cStar * c ≤ PrefA4 P0 c x

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref.ewin_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ewin_small

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref.e7_window_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_window_lower

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref.e7_window_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_window_core

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref.e7_window_lowerOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_window_lowerOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref.prefOf_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prefOf_nonneg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref.FexactOf_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FexactOf_nonneg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref.PrefA4_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PrefA4_nonneg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref.PrefA4Of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PrefA4Of_nonneg

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref
