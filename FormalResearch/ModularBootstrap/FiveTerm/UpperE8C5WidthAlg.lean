module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Interp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Wmid

/-!
# FIVE-U package E8, part 70: algebra of the width weight (scaled weights, geometric interpolation)

`weight_ratio_sq`: if `t`, `χ` are `ScaleHyp` and `V` is a `WeightHyp`, then `a ↦ (t'(a)/χ'(a))² V(a)` is a `WeightHyp` (explicit constant).
`geom_between`: the geometric interpolant `exp(b + α(a - b))`, `0 ≤ α ≤ 1`, lies between `exp a` and `exp b`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1 UpperE6

/-- The `LogReg` constant of the logarithm of `(t'/χ')² V`. -/
def wrL (Cv Ct Cc : ℝ) : ℝ := Cv + Cv ^ 2 + |(2 : ℝ)| * (Ct + Ct ^ 2) + |(-2 : ℝ)| * (Cc + Cc ^ 2)

lemma weight_ratio_sq {t t1 t2 t3 χ χ1 χ2 χ3 V V1 V2 : ℝ → ℝ} {Ct Cc Cv : ℝ} (hS : ScaleHyp t t1 t2 t3 Ct)
    (hC : ScaleHyp χ χ1 χ2 χ3 Cc) (hV : WeightHyp V V1 V2 Cv) :
    ∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 (wrL Cv Ct Cc + wrL Cv Ct Cc ^ 2) ∧
      ∀ a : ℝ, 1 ≤ a → w a = (t1 a / χ1 a) ^ 2 * V a := by
  have hVlog := logReg_log (f := V) (f1 := V1) (f2 := V2) (C := Cv) hV.d0 hV.d1 hV.pos hV.b1 hV.b2
  have hlt := logReg_log (f := t1) (f1 := t2) (f2 := t3) (C := Ct) hS.d1 hS.d2 hS.pos hS.b2 hS.b3
  have hlc := logReg_log (f := χ1) (f1 := χ2) (f2 := χ3) (C := Cc) hC.d1 hC.d2 hC.pos hC.b2 hC.b3
  have hLL := (hVlog.add (hlt.const_mul 2)).add (hlc.const_mul (-2))
  refine ⟨_, _, _, hLL.exp_weight, fun a ha => ?_⟩
  have h1 := hS.pos a ha
  have h2 := hC.pos a ha
  have h3 := hV.pos a ha
  show Real.exp (Real.log (V a) + 2 * Real.log (t1 a) + (-2) * Real.log (χ1 a)) = _
  have e : Real.log (V a) + 2 * Real.log (t1 a) + (-2) * Real.log (χ1 a) =
      Real.log ((t1 a / χ1 a) ^ 2 * V a) := by
    rw [Real.log_mul (by positivity) h3.ne', Real.log_pow, Real.log_div h1.ne' h2.ne']
    push_cast
    ring
  rw [e, Real.exp_log (by positivity)]

lemma geom_between {a b α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    |Real.exp (b + α * (a - b)) - Real.exp a| ≤ |Real.exp b - Real.exp a| := by
  rcases le_total a b with h | h
  · have l1 : a ≤ b + α * (a - b) := by nlinarith only [h, h0, h1, mul_nonneg h0 (sub_nonneg.2 h)]
    have l2 : b + α * (a - b) ≤ b := by nlinarith only [h, h0, mul_nonneg h0 (sub_nonneg.2 h)]
    have e1 := Real.exp_le_exp.2 l1
    have e2 := Real.exp_le_exp.2 l2
    rw [abs_of_nonneg (by linarith only [e1]), abs_of_nonneg (by linarith only [e1, e2])]
    linarith only [e2]
  · have l1 : b ≤ b + α * (a - b) := by nlinarith only [h, h0, mul_nonneg h0 (sub_nonneg.2 h)]
    have l2 : b + α * (a - b) ≤ a := by nlinarith only [h, h0, h1, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
    have e1 := Real.exp_le_exp.2 l1
    have e2 := Real.exp_le_exp.2 l2
    rw [abs_of_nonpos (by linarith only [e2]), abs_of_nonpos (by linarith only [e1, e2])]
    linarith only [e1]

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
