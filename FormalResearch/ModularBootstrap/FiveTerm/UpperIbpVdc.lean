module

public import FormalResearch.Analysis.VanDerCorput
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# S7: van der Corput for the cubic phase with a Lipschitz amplitude

C11 (2), `cts:regI-vdC`, remainders (saddle regime `v > 2`).  **Proved.**  On `[a,b] ⊂ (0,∞)` the phase `φ(x) = â x + x³/3` has `φ' = â + x²` increasing and `φ'' = 2x ≥ 2a`; for an
`L`-Lipschitz amplitude `‖h‖ ≤ M`, `‖∫_a^b h e^{iλφ}‖ ≤ 8(M + L(b-a))/√(2λa)` (`vdC_cubic`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval ENNReal NNReal

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-- The variation of an `L`-Lipschitz function on `[a,b]` is at most `L (b - a)`. -/
lemma eVariationOn_lipschitz_le {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) {h : ℝ → ℂ}
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖h x - h y‖ ≤ L * |x - y|) :
    eVariationOn h (Icc a b) ≤ ENNReal.ofReal (L * (b - a)) := by
  have hl : LipschitzOnWith L.toNNReal h (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hL]
    exact hlip x hx y hy
  have h1 := hl.comp_eVariationOn_le (g := id) (s := Icc a b) (fun x hx => hx)
  have h2 : eVariationOn (id : ℝ → ℝ) (Icc a b) ≤ ENNReal.ofReal (b - a) := by
    have := (MonotoneOn.eVariationOn_eq (f := (id : ℝ → ℝ)) (s := Icc a b) (a := a) (b := b) (fun x _ y _ hxy => hxy)
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)).le
    simpa only [inter_self] using this
  calc eVariationOn h (Icc a b) = eVariationOn (h ∘ id) (Icc a b) := rfl
    _ ≤ (L.toNNReal : ℝ≥0∞) * eVariationOn (id : ℝ → ℝ) (Icc a b) := h1
    _ ≤ (L.toNNReal : ℝ≥0∞) * ENNReal.ofReal (b - a) := by gcongr
    _ = ENNReal.ofReal (L * (b - a)) := by
        rw [ENNReal.ofReal_mul hL]; simp [ENNReal.ofReal]

/-- **van der Corput for the cubic phase, Lipschitz amplitude.**  Class: proved. -/
theorem vdC_cubic {a b ah lam L M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hlam : 0 < lam) (hL : 0 ≤ L) {h : ℝ → ℂ}
    (hc : ContinuousOn h (Icc a b)) (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖h x - h y‖ ≤ L * |x - y|)
    (hb : ∀ x ∈ Icc a b, ‖h x‖ ≤ M) :
    ‖∫ x in a..b, h x * Complex.exp (Complex.I * (lam : ℂ) * ((ah * x + x ^ 3 / 3 : ℝ) : ℂ))‖ ≤
      8 * (M + L * (b - a)) / Real.sqrt (lam * (2 * a)) := by
  have hBV : BoundedVariationOn h (Icc a b) := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_lipschitz_le hab hL hlip)
  have hvar : (eVariationOn h (Icc a b)).toReal ≤ L * (b - a) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (eVariationOn_lipschitz_le hab hL hlip)
    rwa [ENNReal.toReal_ofReal (mul_nonneg hL (sub_nonneg.mpr hab))] at this
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb a (left_mem_Icc.mpr hab))
  have key := FormalResearch.Analysis.van_der_corput_second (a := a) (b := b) (c := lam) (lam := 2 * a) (M := M) hab hlam
    (by linarith only [ha]) (φ := fun x => ah * x + x ^ 3 / 3) (φ' := fun x => ah + x ^ 2) (φ'' := fun x => 2 * x)
    (fun y _ => by
      have := ((hasDerivAt_id y).const_mul ah).add ((hasDerivAt_pow 3 y).div_const 3)
      refine this.congr_deriv ?_
      simp)
    (fun y _ => by
      have := (hasDerivAt_const y ah).add (hasDerivAt_pow 2 y)
      refine this.congr_deriv ?_
      simp)
    (Or.inl (fun x hx y hy hxy => by
      have h1 : 0 ≤ x := ha.le.trans hx.1
      simp only
      nlinarith only [hxy, h1, hy.1, ha]))
    (fun y hy => by
      rw [abs_of_nonneg (by linarith only [ha, hy.1])]
      linarith only [hy.1]) hc hBV hb
  refine key.trans ?_
  have hs : 0 < Real.sqrt (lam * (2 * a)) := Real.sqrt_pos.mpr (by positivity)
  gcongr

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.vdC_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vdC_cubic

end

end FormalResearch.ModularBootstrap.FiveTerm
