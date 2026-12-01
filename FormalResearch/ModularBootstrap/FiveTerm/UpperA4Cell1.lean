module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Pref
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Slope

/-!
# FIVE-U assembly A4, cell 1: the pointwise comparison

The comparison of the TeX proof of C13 (3), cell `n = 1`, as pointwise arithmetic on explicit real inputs, all of which are
instances of proved statements:
* `U = u e^{c'L} ≥ ½ Pref · Re W` (`UpperA4Pref.e7_window_lower`), `Pref ≥ c_* c'` (`a4PrefLower`),
  `Re W ≥ C_w^{-1}(v - |a_1| - d)` (`E8cellFirst`);
* `v - |a_1| - d ≥ κ (x - χ'_1)/(4λ)` (`UpperA4Slope.sigma_slope`), `1/λ = (k_tip c')^{2/3}`;
* `H = -ĥ e^{c'L} ≥ -K(1+V)(c'^{1/3} τ_reg + c'^{-1/3})` (`UpperA4Neg.neg_bdd_pt`), `τ_reg ≤ C_τ c'^{1/3} δ`
  (`ETauReg`, `tauReg = c'^{1/3} σ_δ`), `δ = K_δ c'^{-1} log c'`.
Then `U + H ≥ 0` once `x ≥ χ'_1 + C_1^x c'^{-2} log c'` with `C_1^x = K(1+V)(C_τ K_δ + 1)/q`, `q = c_* κ k_tip^{2/3}/(8 C_w)`.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell1

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped

/-- The cell-1 constant `C_1^x`. -/
noncomputable def c1x (cS Cw κ kT K V Cτ Kδ : ℝ) : ℝ :=
  K * (1 + V) * (Cτ * Kδ + 1) / (cS * κ * kT ^ (2 / 3 : ℝ) / (8 * Cw))

lemma log_ge_one {c : ℝ} (hc : 3 ≤ c) : 1 ≤ Real.log c := by
  have h1 : Real.exp 1 ≤ c := by
    have := Real.exp_one_lt_d9; linarith
  have := Real.log_le_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at this

/-- **Cell 1, pointwise arithmetic.** -/
theorem cell1_arith {cS Cw κ kT K V Cτ Kδ : ℝ} (hcS : 0 < cS) (hCw : 1 ≤ Cw) (hκ : 0 < κ) (hkT : 0 < kT)
    (hK : 0 ≤ K) (hV : 0 ≤ V) (hCτ : 0 ≤ Cτ) (hKδ : 0 ≤ Kδ)
    {c x x1 w W Pref U H τ : ℝ} (hc : 3 ≤ c) (hU : 1 / 2 * Pref * W ≤ U) (hPref : cS * c ≤ Pref)
    (hW : Cw⁻¹ * w ≤ W) (hw0 : 0 ≤ w)
    (hsl : κ * (x - x1) / (4 * (kT ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ))) ≤ w)
    (hH : -(K * (1 + V)) * (c ^ (1 / 3 : ℝ) * τ + c ^ (-(1 / 3) : ℝ)) ≤ H)
    (hτ : τ ≤ Cτ * c ^ (1 / 3 : ℝ) * (Kδ * c ^ (-1 : ℝ) * Real.log c))
    (hx : x1 + c1x cS Cw κ kT K V Cτ Kδ * (c ^ (-2 : ℝ) * Real.log c) ≤ x) :
    0 ≤ U + H := by
  have hc0 : 0 < c := by linarith
  have hlog := log_ge_one hc
  have hCw0 : 0 < Cw := by linarith
  set q : ℝ := cS * κ * kT ^ (2 / 3 : ℝ) / (8 * Cw) with hq
  have hq0 : 0 < q := by positivity
  have hC1 : c1x cS Cw κ kT K V Cτ Kδ = K * (1 + V) * (Cτ * Kδ + 1) / q := rfl
  set N0 : ℝ := K * (1 + V) * (Cτ * Kδ + 1) with hN0
  have hN00 : 0 ≤ N0 := by positivity
  -- power identities
  have hg : 0 < c ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have p1 : c * c ^ (2 / 3 : ℝ) * c ^ (-2 : ℝ) = c ^ (-(1 / 3) : ℝ) := by
    have h : c ^ (1 : ℝ) * c ^ (2 / 3 : ℝ) * c ^ (-2 : ℝ) = c ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
    rwa [Real.rpow_one] at h
  have p2 : c ^ (1 / 3 : ℝ) * (c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ)) = c ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
  have p3 : (kT ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ))⁻¹ = kT ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) := by
    rw [Real.rpow_neg hkT.le, Real.rpow_neg hc0.le]; field_simp
  have hpos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hkp : 0 < kT ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hkT _
  -- lower bound of `w`
  have hw1 : κ * kT ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) / 4 * (x - x1) ≤ w := by
    refine le_trans (le_of_eq ?_) hsl
    rw [div_mul_eq_mul_div, ← inv_inv (kT ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ)), p3]
    field_simp
  have hxx : c1x cS Cw κ kT K V Cτ Kδ * (c ^ (-2 : ℝ) * Real.log c) ≤ x - x1 := by linarith only [hx]
  have hc2 : 0 ≤ c ^ (-2 : ℝ) * Real.log c := mul_nonneg (Real.rpow_nonneg hc0.le _) (by linarith)
  have hC10 : 0 ≤ c1x cS Cw κ kT K V Cτ Kδ := by rw [hC1]; positivity
  have hxx0 : 0 ≤ x - x1 := le_trans (mul_nonneg hC10 hc2) hxx
  have hA1 : 0 ≤ κ * kT ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) / 4 := by positivity
  -- lower bound of `U`
  have hP0 : 0 ≤ Pref := le_trans (by positivity) hPref
  have hWw : Cw⁻¹ * w ≤ W := hW
  have hU1 : 1 / 2 * (cS * c) * (Cw⁻¹ * w) ≤ U := by
    refine le_trans ?_ hU
    have := mul_le_mul hPref hWw (by positivity) hP0
    nlinarith only [this]
  have hw2 : κ * kT ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) / 4 * (c1x cS Cw κ kT K V Cτ Kδ * (c ^ (-2 : ℝ) * Real.log c)) ≤ w :=
    le_trans (mul_le_mul_of_nonneg_left hxx hA1) hw1
  have hU2 : 1 / 2 * (cS * c) * (Cw⁻¹ * (κ * kT ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) / 4 *
      (c1x cS Cw κ kT K V Cτ Kδ * (c ^ (-2 : ℝ) * Real.log c)))) ≤ U :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw2 (by positivity)) (by positivity)) hU1
  have eU : 1 / 2 * (cS * c) * (Cw⁻¹ * (κ * kT ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) / 4 *
      (c1x cS Cw κ kT K V Cτ Kδ * (c ^ (-2 : ℝ) * Real.log c)))) = N0 * (c ^ (-(1 / 3) : ℝ) * Real.log c) := by
    rw [hC1, ← p1]
    simp only [hq]
    field_simp
    ring
  -- upper bound of the negative part
  have hτ1 : c ^ (1 / 3 : ℝ) * τ ≤ Cτ * Kδ * (c ^ (-(1 / 3) : ℝ) * Real.log c) := by
    have h1 := mul_le_mul_of_nonneg_left hτ (Real.rpow_nonneg hc0.le (1 / 3 : ℝ))
    have e : c ^ (1 / 3 : ℝ) * (Cτ * c ^ (1 / 3 : ℝ) * (Kδ * c ^ (-1 : ℝ) * Real.log c)) =
        Cτ * Kδ * (c ^ (1 / 3 : ℝ) * (c ^ (1 / 3 : ℝ) * c ^ (-1 : ℝ)) * Real.log c) := by ring
    rw [e, p2] at h1
    exact h1
  have hKV : 0 ≤ K * (1 + V) := by positivity
  have hneg : K * (1 + V) * (c ^ (1 / 3 : ℝ) * τ + c ^ (-(1 / 3) : ℝ)) ≤ N0 * (c ^ (-(1 / 3) : ℝ) * Real.log c) := by
    have h1 : c ^ (1 / 3 : ℝ) * τ + c ^ (-(1 / 3) : ℝ) ≤
        (Cτ * Kδ + 1) * (c ^ (-(1 / 3) : ℝ) * Real.log c) := by
      nlinarith only [hτ1, mul_le_mul_of_nonneg_left hlog hg.le, hg]
    have := mul_le_mul_of_nonneg_left h1 hKV
    rw [hN0]; nlinarith only [this]
  linarith only [hU2, eU, hneg, hH]

open UpperA4Pref in
/-- **Cell 1, the comparison lemma consumed by `A4Core`** (pointwise in `x`): `ĥ_0(x) ≤ u(x)` from the `E7` window identity
(with `|E_sm + Ξ| ≤ log 2`), `E8cellFirst` (`Re W ≥ C_w^{-1}(v - |a_1| - d)`), `Pref ≥ c_* c'`, the slope bound, the negative-side bound
(`neg_bdd_pt`) with `τ_reg ≤ C_τ c'^{1/3} δ`, and `x ≥ χ'_1 + C_1^x c'^{-2} log c'`. -/
theorem cell1_pt {cS Cw K V Cτ : ℝ} (hcS : 0 < cS) (hCw : 1 ≤ Cw) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hCτ : 0 ≤ Cτ) {P : UpperParams} {c d x Esm Xi τ : ℝ} (hc : 3 ≤ c)
    (hid : uProf P c d x * Real.exp (c * Lfun x) =
      (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) * Real.exp (-(3 / 2 * Ks x)) * (4 * π * Real.sqrt kappaComb) *
        kappaComb * (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re *
          Fexact P.toCutoffParams c x *
          Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar) + (Esm + Xi)))
    (hE : |Esm + Xi| ≤ Real.log 2)
    (hPref : cS * c ≤ PrefA4 P.toCutoffParams c x)
    (hW : Cw⁻¹ * (kappaComb * sigmaHat P.toCutoffParams c x - (|airyZero 1| + d)) ≤
      (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re)
    (hsl : kappaComb * (x - chi1 P.toCutoffParams c d) / (4 * lam c) ≤
      kappaComb * sigmaHat P.toCutoffParams c x - (|airyZero 1| + d))
    (hH : -(K * (1 + V)) * (c ^ (1 / 3 : ℝ) * τ + c ^ (-(1 / 3) : ℝ)) ≤
      -hhatProf P c d x * Real.exp (c * Lfun x))
    (hτ : τ ≤ Cτ * c ^ (1 / 3 : ℝ) * delta P.toCutoffParams c)
    (hx : chi1 P.toCutoffParams c d + c1x cS Cw kappaComb kTip K V Cτ P.Kδ * (c ^ (-2 : ℝ) * Real.log c) ≤ x) :
    hhatProf P c d x ≤ uProf P c d x := by
  have hc0 : 0 < c := by linarith
  have hl : 0 < lam c := UpperE7.lam_pos' hc0
  have hk := kappaComb_pos
  have hlam : lam c = kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ) := UpperE1.lam_eq hc0
  have hc2 : 0 ≤ c ^ (-2 : ℝ) * Real.log c :=
    mul_nonneg (Real.rpow_nonneg hc0.le _) (by linarith [log_ge_one hc])
  have hC10 : 0 ≤ c1x cS Cw kappaComb kTip K V Cτ P.Kδ := by
    unfold c1x
    have := kTip_pos
    have := P.Kδ_pos
    positivity
  have hxx : 0 ≤ x - chi1 P.toCutoffParams c d := by
    have := mul_nonneg hC10 hc2
    linarith only [hx, this]
  have hw0 : 0 ≤ kappaComb * sigmaHat P.toCutoffParams c x - (|airyZero 1| + d) :=
    le_trans (by positivity) hsl
  have hWre : 0 ≤ (Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)).re :=
    le_trans (mul_nonneg (inv_nonneg.2 (by linarith)) hw0) hW
  have hle := e7_window_lower hc0 hid hE hWre
  rw [hlam] at hsl
  have hmain := cell1_arith hcS hCw hk kTip_pos hK hV hCτ P.Kδ_pos.le hc hle hPref hW hw0 hsl hH
    (by simpa [delta] using hτ) hx
  have hexp := Real.exp_pos (c * Lfun x)
  have : 0 ≤ (uProf P c d x - hhatProf P c d x) * Real.exp (c * Lfun x) := by
    have e : (uProf P c d x - hhatProf P c d x) * Real.exp (c * Lfun x) =
        uProf P c d x * Real.exp (c * Lfun x) + -hhatProf P c d x * Real.exp (c * Lfun x) := by ring
    rw [e]; exact hmain
  have := nonneg_of_mul_nonneg_left this hexp
  linarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell1.cell1_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell1_pt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell1.cell1_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell1_arith

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell1
