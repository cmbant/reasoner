module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# C11 Region I: the change of variable `u = V(s; a)` and the rectangle deformation (S1, S2)

C11 (2), `cts:regI-vdC`.  **Proved**, generic:

* `upperIbp_chart_change` (S1): `∫_{[a,b]} B(V s) V'(s) e^{iλ P(s)} ds = ∫_{V a}^{V b} B(u) e^{iλ ϕ(u)} du` when
  `ϕ(V s) = P(s)` on `[a,b]` (`P(s) = â s + s³/3`, `ϕ = phiDual(·; x')`, `virPhiDualC_virV_eq`), for a `C¹` real chart `V`.
* `upperIbp_rect_deform` (S2): for `f` holomorphic on the closed rectangle `[-s₁,s₁] × [0,d]`,
  `∫_{-s₁}^{s₁} f(x) dx = ∫_{-s₁}^{s₁} f(x + id) dx + i ∫_0^d f(-s₁ + iy) dy - i ∫_0^d f(s₁ + iy) dy`:
  the real segment is deformed to `Γ_arc^- ∪ Γ_Ai ∪ Γ_arc^+` with *vertical* arcs `Γ_arc^± = ±s₁ + i[0,d]` and the horizontal
  `Γ_Ai = [-s₁,s₁] + id`.  (The TeX's arcs are polygonal; any contour in the upper half plane with `Im φ ≥ 0` on the arcs
  and `|â + s²| ≥ m` serves, and the vertical segments satisfy both when `-s₁²/2 ≤ â`, `d ≤ s₁/2`, see `UpperIbpTailAssembly`.)
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-- **S1: change of variable `u = V(s)` along a `C¹` real chart.**  Class: proved. -/
theorem upperIbp_chart_change {a b : ℝ} {V V' : ℝ → ℝ} {B : ℝ → ℂ} {ϕ P : ℝ → ℝ} {lam : ℝ}
    (hV : ∀ s ∈ uIcc a b, HasDerivAt V (V' s) s) (hV' : ContinuousOn V' (uIcc a b))
    (hBc : ContinuousOn B (V '' uIcc a b)) (hϕc : ContinuousOn ϕ (V '' uIcc a b))
    (hP : ∀ s ∈ uIcc a b, ϕ (V s) = P s) :
    ∫ s in a..b, B (V s) * (V' s : ℂ) * Complex.exp (Complex.I * lam * (P s : ℂ)) =
      ∫ u in V a..V b, B u * Complex.exp (Complex.I * lam * (ϕ u : ℂ)) := by
  set H : ℝ → ℂ := fun u => B u * Complex.exp (Complex.I * lam * (ϕ u : ℂ)) with hH
  have hHc : ContinuousOn H (V '' uIcc a b) := by
    refine hBc.mul ?_
    refine Complex.continuous_exp.comp_continuousOn ?_
    exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hϕc))
  have := intervalIntegral.integral_deriv_smul_comp' (a := a) (b := b) (f := V) (f' := V') (g := H) hV hV' hHc
  rw [← this]
  refine intervalIntegral.integral_congr fun s hs => ?_
  simp only [hH, Function.comp, hP s hs, Complex.real_smul]
  ring

/-- **S2: rectangle deformation.**  Class: proved. -/
theorem upperIbp_rect_deform {f : ℂ → ℂ} {s₁ d : ℝ}
    (H : DifferentiableOn ℂ f (uIcc (-s₁) s₁ ×ℂ uIcc (0 : ℝ) d)) :
    ∫ x : ℝ in (-s₁)..s₁, f (x : ℂ) =
      (∫ x : ℝ in (-s₁)..s₁, f ((x : ℂ) + d * Complex.I)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..d, f ((-s₁ : ℝ) + y * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..d, f ((s₁ : ℝ) + y * Complex.I)) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ((-s₁ : ℝ) + (0 : ℝ) * Complex.I)
    ((s₁ : ℝ) + (d : ℝ) * Complex.I) (by simpa using H)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add, smul_eq_mul,
    Complex.ofReal_zero, zero_mul] at h
  linear_combination h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_chart_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_chart_change

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_rect_deform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_rect_deform

end

end FormalResearch.ModularBootstrap.FiveTerm
