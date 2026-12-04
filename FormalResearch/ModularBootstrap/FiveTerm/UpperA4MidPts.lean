module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidBridge
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Rder
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Weight
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA5

/-!
# FIVE-U assembly A4, Mid cells: two-point comparisons for the bridge (`x` against `χ̃_n`)

* `abs_logRdel_sub_le`: `|log R_δ(x) - log R_δ(y)| ≤ 3 |x - y| / (min(x,y) - ξ_*)` (mean value theorem with `abs_Dlog_le`);
  `Rdel_ge_mul_exp`, `Rdel_le_mul_exp`: the multiplicative forms.  This is the comparison of `R_δ(x)` (the point of E4's band clause)
  with `R_δ(χ̃_n)` (the point of the heights).  NB `combAmp(x)` needs no regularity: E4's band clause and `PrefA4` both carry
  `combAmp(x)` at the SAME point `x` (`prefA4_eq`), and the heights carry only `R_δ(χ̃_n)`.
* `lip_of_derivWithin_le`, `tauReg_lip`: a function `C²` on a closed interval with `|derivWithin| ≤ M` is `M`-Lipschitz there; in
  particular `x ↦ τ_reg(a(x))` with `M = C c^{-2/3} log c` (the clauses of `ETauReg`).
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPts

open FormalResearch.ModularBootstrap.FiveTerm UpperDesign UpperE6

lemma abs_logRdel_sub_le_of_le {δ x y : ℝ} (hy : xiStar < y) (hyx : y ≤ x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    |Real.log (Rdel δ x) - Real.log (Rdel δ y)| ≤ 3 / (y - xiStar) * |x - y| := by
  have hd : ∀ z ∈ Ici y, HasDerivWithinAt (fun t => Real.log (Rdel δ t)) (Dlog δ z) (Ici y) z := fun z hz =>
    (hasDerivAt_logRdel (lt_of_lt_of_le hy (mem_Ici.mp hz)) hδ0 hδ1).hasDerivWithinAt
  have hb : ∀ z ∈ Ici y, ‖Dlog δ z‖ ≤ 3 / (y - xiStar) := fun z hz => by
    have hz' := mem_Ici.mp hz
    have hzx : xiStar < z := lt_of_lt_of_le hy hz'
    rw [Real.norm_eq_abs]
    refine (abs_Dlog_le hzx hδ0 hδ1).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hy) (by linarith)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Ici y) (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr hyx)
  simpa only [Real.norm_eq_abs] using this

lemma abs_logRdel_sub_le {δ x y : ℝ} (hx : xiStar < x) (hy : xiStar < y) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    |Real.log (Rdel δ x) - Real.log (Rdel δ y)| ≤ 3 / (min x y - xiStar) * |x - y| := by
  rcases le_total y x with h | h
  · rw [min_eq_right h]; exact abs_logRdel_sub_le_of_le hy h hδ0 hδ1
  · rw [min_eq_left h, abs_sub_comm x y, abs_sub_comm]
    exact abs_logRdel_sub_le_of_le hx h hδ0 hδ1

lemma Rdel_ge_mul_exp {δ x y : ℝ} (hx : xiStar < x) (hy : xiStar < y) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    Rdel δ y * Real.exp (-(3 / (min x y - xiStar) * |x - y|)) ≤ Rdel δ x := by
  have hRx := (UpperE1.Rdel_facts hx hδ0 hδ1).1
  have hRy := (UpperE1.Rdel_facts hy hδ0 hδ1).1
  have h := (abs_le.1 (abs_logRdel_sub_le hx hy hδ0 hδ1)).1
  have h2 : Real.log (Rdel δ y) + -(3 / (min x y - xiStar) * |x - y|) ≤ Real.log (Rdel δ x) := by linarith
  calc Rdel δ y * Real.exp (-(3 / (min x y - xiStar) * |x - y|))
      = Real.exp (Real.log (Rdel δ y) + -(3 / (min x y - xiStar) * |x - y|)) := by
        rw [Real.exp_add, Real.exp_log hRy]
    _ ≤ Real.exp (Real.log (Rdel δ x)) := Real.exp_le_exp.2 h2
    _ = Rdel δ x := Real.exp_log hRx

lemma Rdel_le_mul_exp {δ x y : ℝ} (hx : xiStar < x) (hy : xiStar < y) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    Rdel δ x ≤ Rdel δ y * Real.exp (3 / (min x y - xiStar) * |x - y|) := by
  have hRx := (UpperE1.Rdel_facts hx hδ0 hδ1).1
  have hRy := (UpperE1.Rdel_facts hy hδ0 hδ1).1
  have h := (abs_le.1 (abs_logRdel_sub_le hx hy hδ0 hδ1)).2
  have h2 : Real.log (Rdel δ x) ≤ Real.log (Rdel δ y) + 3 / (min x y - xiStar) * |x - y| := by linarith
  calc Rdel δ x = Real.exp (Real.log (Rdel δ x)) := (Real.exp_log hRx).symm
    _ ≤ Real.exp (Real.log (Rdel δ y) + 3 / (min x y - xiStar) * |x - y|) := Real.exp_le_exp.2 h2
    _ = Rdel δ y * Real.exp (3 / (min x y - xiStar) * |x - y|) := by rw [Real.exp_add, Real.exp_log hRy]

lemma lip_of_derivWithin_le {f : ℝ → ℝ} {a b M : ℝ} (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hd : ∀ x ∈ Icc a b, |derivWithin f (Icc a b) x| ≤ M) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ M * |x - y| := by
  have hdiff : DifferentiableOn ℝ f (Icc a b) := hf.differentiableOn (by norm_num)
  have hb : ∀ z ∈ Icc a b, ‖derivWithin f (Icc a b) z‖ ≤ M := fun z hz => by
    rw [Real.norm_eq_abs]; exact hd z hz
  have := Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff hb (convex_Icc a b) hy hx
  simpa only [Real.norm_eq_abs] using this

/-- `x ↦ τ_reg(a(x))` is Lipschitz with constant `M` on the window as soon as `ETauReg`'s two clauses hold there. -/
lemma tauReg_lip (P0 : CutoffParams) (c rs M : ℝ)
    (hf : ContDiffOn ℝ 2 (fun x => tauReg P0 c (aOfX x)) (Icc (xiStar - rs) (xsplit P0 c)))
    (hd : ∀ x ∈ Icc (xiStar - rs) (xsplit P0 c),
      |derivWithin (fun x => tauReg P0 c (aOfX x)) (Icc (xiStar - rs) (xsplit P0 c)) x| ≤ M)
    {x y : ℝ} (hx : x ∈ Icc (xiStar - rs) (xsplit P0 c)) (hy : y ∈ Icc (xiStar - rs) (xsplit P0 c)) :
    |tauReg P0 c (aOfX x) - tauReg P0 c (aOfX y)| ≤ M * |x - y| :=
  lip_of_derivWithin_le hf hd hx hy

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPts.abs_logRdel_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_logRdel_sub_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPts.Rdel_ge_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rdel_ge_mul_exp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPts.Rdel_le_mul_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rdel_le_mul_exp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPts.tauReg_lip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauReg_lip

/-- **The sharp height against a general bound** (core of `etaSharp_sq_le_eta_sq` and its datum form): for any site value `t`
with `0 < coshm1II P c t ≤ r`, `η♯(t)² ≤ η(r)²`, where `η♯(t) = arcosh(1 + coshm1II P c t)/(2π)` and `η(r) = etaOfCoshm1 r`. -/
lemma etaSharp_sq_le_of_coshm1II (P : UpperParams) (c t r : ℝ)
    (hII : coshm1II P c t ≤ r) (hpos : 0 < coshm1II P c t) :
    (Real.arcosh (1 + coshm1II P c t) / (2 * π)) ^ 2 ≤ (etaOfCoshm1 r) ^ 2 := by
  unfold etaOfCoshm1
  have h1 : (1 : ℝ) ≤ 1 + coshm1II P c t := by linarith
  have h2 : (1 : ℝ) ≤ 1 + max r 0 := by
    have := le_max_right r 0
    linarith
  have h3 : Real.arcosh (1 + coshm1II P c t) ≤ Real.arcosh (1 + max r 0) := by
    rw [Real.arcosh_le_arcosh (by linarith) (by linarith)]
    have := le_max_left r 0
    linarith
  have h4 : 0 ≤ Real.arcosh (1 + coshm1II P c t) := Real.arcosh_nonneg h1
  have hπ := Real.pi_pos
  have h5 : Real.arcosh (1 + coshm1II P c t) / (2 * π) ≤ Real.arcosh (1 + max r 0) / (2 * π) :=
    div_le_div_of_nonneg_right h3 (by positivity)
  exact pow_le_pow_left₀ (div_nonneg h4 (by positivity)) h5 2

/-- The sharp (`C_buf`) height lies below the mid height whenever `coshm1_ge_II` applies: `η♯_k ≤ η_k`, hence `η♯_k² ≤ η_k²`
(so the sharp weight `ws = ρ η♯²` is a pointwise MINORANT of the mid heights `ε_k² = ρ η_k²` on `N < 2k, k ≤ N`, with no error term; this is
the exact one-sided input of the monotone comparison that avoids the buffer jump at `N`). -/
lemma etaSharp_sq_le_eta_sq (P : UpperParams) (c : ℝ) (k : ℕ)
    (hII : coshm1II P c (chiTilde P.toCutoffParams c k) ≤ coshm1 P c k)
    (hpos : 0 < coshm1II P c (chiTilde P.toCutoffParams c k)) :
    etaSharp P c (k : ℝ) ^ 2 ≤ eta P c k ^ 2 :=
  etaSharp_sq_le_of_coshm1II P c _ _ hII hpos

/-- The datum form of `etaSharp_sq_le_eta_sq`: `η♯^{(D)}_k² ≤ (η^{(D)}_k)²` over `D : UpperDatum`. -/
lemma etaSharpOf_sq_le_etaOf (D : OuterStrip.UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ)
    (hII : coshm1II P c (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c k) ≤ OuterStrip.coshm1Of D P c k)
    (hpos : 0 < coshm1II P c (UpperE1.chiTildeOf D.toOuterTipDatum P.toCutoffParams c k)) :
    UpperE6.etaSharpOf D.toOuterTipDatum P c (k : ℝ) ^ 2 ≤ OuterStrip.etaOf D P c k ^ 2 :=
  etaSharp_sq_le_of_coshm1II P c _ _ hII hpos

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPts.etaSharp_sq_le_eta_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etaSharp_sq_le_eta_sq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPts.etaSharpOf_sq_le_etaOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms etaSharpOf_sq_le_etaOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPts
