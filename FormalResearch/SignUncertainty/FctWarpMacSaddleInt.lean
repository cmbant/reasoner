/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacAmpG

/-!
# Macroscopic band `fct:warp-asymp` (3): integrability of the saddle integrand

`saddle_integrable`: the saddle integrand `saddleCut · g · e^{iμp}` is integrable for any (complex) amplitude `g` that is continuous
on the closed saddle window (needed to split the integral of a complex amplitude into real and imaginary parts).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Finset
open scoped ContDiff Nat Real

namespace FormalResearch.SignUncertainty.FctSym

/-- Integrability of the saddle integrand. -/
lemma saddle_integrable (w : ℝ) (hw : 0 < w) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Ioo (-(w / 2)) (w / 2)) {P : ℕ → ℝ} {p : ℝ → ℝ} {m₁ : ℝ} {μ : ℝ}
    (hwP : w = chartW P m₁) (hp : ContDiff ℝ ∞ p) (hpS : SymW win0 (fun _ => (1 : ℝ)) P p) (hm₁ : 0 < m₁)
    (hm : ∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁) {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (1 - w) (1 + w))) :
    Integrable fun y : ℝ => ((saddleCut w χ p y : ℝ) : ℂ) * g y *
      Complex.exp (Complex.I * ((μ * p y : ℝ) : ℂ)) := by
  subst hwP
  set w := chartW P m₁ with hwdef
  obtain ⟨-, hX, -⟩ := chart_symbols hp hpS hm₁ hm
  have hwsub : Icc (1 - w) (1 + w) ⊆ win0 := Icc_sub_win0 (chartW_le_quarter P m₁)
  obtain ⟨Ux, hUx, hSUx, hXU⟩ := hX.smooth
  have hXc : ContinuousOn (XcOf p) (Icc (1 - w) (1 + w)) :=
    hXU.continuousOn.mono (fun y hy => hSUx (hwsub hy))
  have hχc : Continuous χ := hχ.continuous
  have hcs : HasCompactSupport χ :=
    IsCompact.of_isClosed_subset (isCompact_Icc (a := -(w / 2)) (b := w / 2)) (isClosed_tsupport χ)
      (hχs.trans Ioo_subset_Icc_self)
  obtain ⟨Mχ, hMχ⟩ := hcs.exists_bound_of_continuous hχc
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := 1 - w) (b := 1 + w)).exists_bound_of_continuousOn hg
  set f : ℝ → ℂ := fun y => ((saddleCut w χ p y : ℝ) : ℂ) * g y *
      Complex.exp (Complex.I * ((μ * p y : ℝ) : ℂ)) with hf
  have hsupp : Function.support f ⊆ Ioo (1 - w) (1 + w) := by
    intro y hy
    by_contra hn
    apply hy
    have hρ : saddleCut w χ p y = 0 := ite_eq_right hn
    simp [hf, hρ]
  have hcont : ContinuousOn f (Ioo (1 - w) (1 + w)) := by
    have h1 : ContinuousOn (fun y => saddleCut w χ p y) (Ioo (1 - w) (1 + w)) := by
      refine ContinuousOn.congr (f := fun y => χ (XcOf p y)) ?_ (fun y hy => by simp [saddleCut, hy])
      exact hχc.comp_continuousOn (hXc.mono Ioo_subset_Icc_self)
    have h2 : ContinuousOn (fun y => Complex.exp (Complex.I * ((μ * p y : ℝ) : ℂ))) (Ioo (1 - w) (1 + w)) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul hp.continuous)))).continuousOn
    exact ((Complex.continuous_ofReal.comp_continuousOn h1).mul (hg.mono Ioo_subset_Icc_self)).mul h2
  have hbd : ∀ y ∈ Ioo (1 - w) (1 + w), ‖f y‖ ≤ Mχ * Mg := by
    intro y hy
    have hχy : |saddleCut w χ p y| ≤ Mχ := by
      have := hMχ (XcOf p y)
      simpa [saddleCut, hy] using this
    have hgy := hMg y (Ioo_subset_Icc_self hy)
    have he : ‖Complex.exp (Complex.I * ((μ * p y : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [hf]
    simp only [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hχy hgy (norm_nonneg _) ((abs_nonneg _).trans hχy)
  have hio : IntegrableOn f (Ioo (1 - w) (1 + w)) :=
    Integrable.mono' (g := fun _ => Mχ * Mg) (integrableOn_const (by simp))
      (hcont.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hbd))
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hio

/-- info: 'FormalResearch.SignUncertainty.FctSym.saddle_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_integrable

end FormalResearch.SignUncertainty.FctSym
