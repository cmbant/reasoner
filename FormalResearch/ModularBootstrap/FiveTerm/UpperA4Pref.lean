module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Tred

/-!
# FIVE-U assembly A4, step (β): the window prefactor and `exp(E_win) ≥ 1/2`

`PrefA4` is the explicit positive prefactor of the `E7` identity on the window (everything except `Re W_D^tip` and `e^{E_win}`):
`u(x) e^{c'L(x)} = PrefA4 · Re W(-κσ̂(x); d) · exp(E_sm + Ξ)`.

* `ewin_small`: from the `E7` bound `|E_sm + Ξ| ≤ C(c'^{-1} + λ (1 + |σ̂|)^{-1/2})`: `|E_sm + Ξ| ≤ log 2` for `c' ≥ c_1(C)`.
* `e7_window_lower`: if `|E_sm + Ξ| ≤ log 2` and `Re W ≥ 0` then `u e^{c'L} ≥ (1/2) PrefA4 Re W`.
* `A4PrefLower`: the remaining window input (not an `E`-clause): `PrefA4 ≥ c_* c'` on the first cells,
  i.e. `F_even^exact`, `e^{-3K_s/2}` and `exp(-(|a_1|λ/κ) ∂_y 𝒦)` are bounded below on `[χ'_1, ξ_* + 1]` uniformly in `δ`.
  (Positivity and continuity of `Fexact` for fixed `δ` are in `UpperE7Fexact`; the `δ`-uniform lower bound is not an `E7` clause.)

Class: proved (`ewin_small`, `e7_window_lower`); `A4PrefLower` is a statement only.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- The `E7` prefactor (without `Re W` and `exp(E_win)`). -/
noncomputable def PrefA4 (P0 : CutoffParams) (c x : ℝ) : ℝ :=
  (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
    kappaComb * Fexact P0 c x *
    Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar))

lemma PrefA4_nonneg (P0 : CutoffParams) {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 ≤ PrefA4 P0 c x := by
  have hl : 0 < lam c := UpperE7.lam_pos' hc
  have hk : 0 < kappaComb := kappaComb_pos
  have hF : 0 ≤ Fexact P0 c x := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  unfold PrefA4
  positivity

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

/-- **`u e^{c'L} ≥ (1/2) PrefA4 Re W`** from the `E7` identity, when `Re W ≥ 0` and `|E_sm + Ξ| ≤ log 2`. -/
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
      uProf P c d x * Real.exp (c * Lfun x) := by
  have hpref := PrefA4_nonneg P.toCutoffParams hc x
  have hexp : 1 / 2 ≤ Real.exp (Esm + Xi) := by
    have := (abs_le.mp hE).1
    calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      _ ≤ Real.exp (Esm + Xi) := Real.exp_le_exp.mpr this
  rw [hid, Real.exp_add]
  have e : (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
        kappaComb * (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
          Fexact P.toCutoffParams c x *
          (Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar)) *
            Real.exp (Esm + Xi)) =
      PrefA4 P.toCutoffParams c x * (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
        Real.exp (Esm + Xi) := by
    unfold PrefA4; ring
  rw [e]
  have := mul_nonneg hpref hW
  nlinarith only [mul_le_mul_of_nonneg_left hexp this]

/-- **The remaining window input**: `Pref/c' ≥ c_* > 0` on the first cells (`x ∈ [χ'_1, ξ_* + 1]`), uniformly in `δ`. -/
def A4PrefLower : Prop :=
  ∃ cStar : ℝ, 0 < cStar ∧ ∀ P0 : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ x : ℝ, xiStar - 1 ≤ x → x ≤ xiStar + 1 → cStar * c ≤ PrefA4 P0 c x

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref.ewin_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ewin_small

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref.e7_window_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e7_window_lower

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref
