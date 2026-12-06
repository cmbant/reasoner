module

public import FormalResearch.SignUncertainty.FctCeOriginWarp
public import FormalResearch.SignUncertainty.UctBumpMain
public import FormalResearch.SignUncertainty.FctWarpAdmissCE

/-!
# Origin values of the bumps and the explicit `d = 0` defect (component (E), origin matching)

* `bumpDW_zero_re`: `(bumpDW c B 0).re = c^{-1/3} ∫ B` (the bump mass), and `bumpDW_one_re_abs_le`: for a bump
  supported on `[a, ∞)` and integrable, `|(bumpDW c B 1).re| ≤ c^{-1/3} e^{-c a} ∫|B|`.
* `ceWnegh_zero_defect`: the `d = 0` origin defect `A = (W̃⁰ 0).re - (W̃⁰ 1).re` of `ceWnegh` is the explicit sum of
  the warp corner `-(W̃^{warp} 1).re`, the floor differences `(K₀ + K₂) c^{-4/3}`-terms and the two bump masses with
  their edge corrections (`fct:ce-band`, "Origin matching": `A = c^{-1/3}[(π²/4)|C_Ai| + ∫B_{-h} + ∫B_ĥ] + ...`).
  With `ctWwarpK_ce_one_value` this reduces `CeOriginDefect` to the mass estimates `∫B_{-h}`, `∫B_ĥ` (`FctCeOriginMass`,
  `FctCeOriginHatMass`; assembled in `FctCeOriginAssemble`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The bump transform at the origin is the bump mass: `(bumpDW c B 0).re = c^{-1/3} ∫ B`. -/
lemma bumpDW_zero_re (c : ℝ) (B : ℝ → ℝ) : (bumpDW c B 0).re = c ^ (-(1 / 3 : ℝ)) * ∫ x, B x := by
  unfold bumpDW bumpLaplace
  simp only [mul_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul]
  have : ∫ x : ℝ, (B x : ℂ) = ((∫ x : ℝ, B x : ℝ) : ℂ) := integral_ofReal
  rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The bump transform at `ζ = 1` is negligible for a bump supported on `[a, ∞)`:
`|(bumpDW c B 1).re| ≤ c^{-1/3} e^{-c a} ∫ |B|`. -/
lemma bumpDW_one_re_abs_le {c a : ℝ} (hc : 0 < c) (B : ℝ → ℝ) (hB : Integrable B) (hsupp : ∀ x, x < a → B x = 0) :
    |(bumpDW c B 1).re| ≤ c ^ (-(1 / 3 : ℝ)) * (Real.exp (-(c * a)) * ∫ x, |B x|) := by
  have hnorm : ‖bumpLaplace B ((c : ℂ) * 1)‖ ≤ Real.exp (-(c * a)) * ∫ x, |B x| := by
    unfold bumpLaplace
    rw [← integral_const_mul]
    refine (norm_integral_le_of_norm_le (hB.abs.const_mul _) (Filter.Eventually.of_forall fun x => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_one, Complex.norm_exp]
    rcases lt_or_ge x a with hx | hx
    · rw [hsupp x hx]; simp
    · have : Real.exp (-(c : ℂ) * (x : ℂ)).re ≤ Real.exp (-(c * a)) := by
        apply Real.exp_le_exp.mpr
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero, neg_mul, zero_mul, neg_zero, add_zero]
        nlinarith
      calc Real.exp (-(c : ℂ) * (x : ℂ)).re * |B x| ≤ Real.exp (-(c * a)) * |B x| :=
            mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ = _ := rfl
  calc |(bumpDW c B 1).re| ≤ ‖bumpDW c B 1‖ := Complex.abs_re_le_norm _
    _ = c ^ (-(1 / 3 : ℝ)) * ‖bumpLaplace B ((c : ℂ) * 1)‖ := by
        unfold bumpDW
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by positivity)

/-- **The explicit `d = 0` origin defect of `ceWnegh`** (algebra; `fct:ce-band`, "Origin matching"):
`(W̃⁰ 0).re - (W̃⁰ 1).re = -(W̃^{warp} 1).re + (K₀ + K₂) c^{-4/3} ((W_fl 0).re - (W_fl 1).re)
  + [(bump_{-h} 0).re - (bump_{-h} 1).re] + [(bump_ĥ 0).re - (bump_ĥ 1).re]` where `bump = bumpDW c B`. -/
lemma ceWnegh_zero_defect {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (Wg1 : ℝ → ℂ → ℂ) (B_negh B_hat : ℝ → ℝ)
    (c Kfl K0 K2 : ℝ) :
    (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 0 0).re - (ceWnegh h Wg1 B_negh B_hat c Kfl K0 K2 0 1).re =
      -(ctWwarpK .ce (fctPhiHatK .ce h) (fctDcompK .ce K4 (fctWarpAlphaK .ce h)) (-1) c 1).re +
        (K0 + K2) * c ^ (-(4 / 3 : ℝ)) * ((ctWflMain Kfl c 0).re - (ctWflMain Kfl c 1).re) +
        ((bumpDW c B_negh 0).re - (bumpDW c B_negh 1).re) +
        ((bumpDW c B_hat 0).re - (bumpDW c B_hat 1).re) := by
  unfold ceWnegh ctWflRefl
  simp only [ctWwarpK_ce_zero, sub_zero, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, Complex.zero_re, Complex.zero_im, sub_self, zero_sub]
  norm_num
  ring

/-- info: 'FormalResearch.SignUncertainty.bumpDW_one_re_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bumpDW_one_re_abs_le

/-- info: 'FormalResearch.SignUncertainty.ceWnegh_zero_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceWnegh_zero_defect

end FormalResearch.SignUncertainty
