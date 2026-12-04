module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPwF
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPhiData

/-! # A5 assembly: `c`-free data on the window

* `tau_compact`: on `[ξ_*/2, ξ_* + 1]`, `τ' ≥ m > 0` and `|τ''| ≤ M₂` (compactness; `τ` is `C^∞` on `(0,∞)`, `τ' > 0`).
* `F_cd`: `F = pw C_pre c^{1/3}` is `C^1` on `(0,∞)` for `C^1` `C_pre`.
* `Cpre_bound`: a `C^1` function with `|C_pre'| ≤ C` on `[lo, hi] ∋ ξ_*` and `|C_pre(ξ_*)| ≤ C_b` is bounded by `C_b + C (hi - lo)` there.
Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPConstData

open UpperDesign UpperA5FPPwF UpperA5WindowPhysical UpperA5WindowCardy FormalResearch.ModularBootstrap.Upper.Ramped

theorem tau_compact : ∃ m M2 : ℝ, 0 < m ∧ ∀ x ∈ Icc (xiStar / 2) (xiStar + 1),
    m ≤ deriv langerTau x ∧ |deriv (deriv langerTau) x| ≤ M2 := by
  have hpos := xiStar_pos
  have hsub : Icc (xiStar / 2) (xiStar + 1) ⊆ Ioi 0 := fun x hx => by
    show 0 < x; linarith only [hx.1, hpos]
  have hd1 : ContinuousOn (deriv langerTau) (Ioi 0) :=
    (contDiffOn_langerTau 1).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have h1 : ContDiffOn ℝ 1 (deriv langerTau) (Ioi 0) :=
    (contDiffOn_langerTau 2).deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hd2 : ContinuousOn (deriv (deriv langerTau)) (Ioi 0) :=
    h1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hK : IsCompact (Icc (xiStar / 2) (xiStar + 1)) := isCompact_Icc
  have hne : (Icc (xiStar / 2) (xiStar + 1)).Nonempty := ⟨xiStar, by constructor <;> linarith only [hpos]⟩
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne (hd1.mono hsub)
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn (hd2.mono hsub)
  refine ⟨deriv langerTau x0, M2, deriv_langerTau_pos (show 0 < x0 by linarith only [hx0.1, hpos]), fun x hx => ⟨hmin hx, ?_⟩⟩
  have := hM2 x hx
  rwa [Real.norm_eq_abs] at this

theorem F_cdOf (D : OuterStrip.UpperDatum) {c : ℝ} (hc : 0 < c) {Cpre : ℝ → ℝ} (hCp : ContDiff ℝ 1 Cpre) :
    ContDiffOn ℝ 1 (fun x => windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ)) (Ioi 0) := by
  have h : ContDiffOn ℝ 1 (fun x => gtilOf D x * (1 + windowCardyRelativeOf D c x) * Cpre x) (Ioi 0) :=
    ((gtilOf_contDiffOn D).mul (contDiffOn_const.add (relOf_contDiffOn D hc))).mul hCp.contDiffOn
  exact h.congr (fun x hx => physFOf_eq D hc hx Cpre)

theorem F_cd {c : ℝ} (hc : 0 < c) {Cpre : ℝ → ℝ} (hCp : ContDiff ℝ 1 Cpre) :
    ContDiffOn ℝ 1 (fun x => windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ)) (Ioi 0) := by
  simpa only [windowPhysicalWeightOf_virasoro] using F_cdOf OuterStrip.virasoroUpperDatum hc hCp

theorem Cpre_bound {Cpre : ℝ → ℝ} (hCp : ContDiff ℝ 1 Cpre) {C Cb lo hi : ℝ} (hlo : lo ≤ xiStar) (hhi : xiStar ≤ hi)
    (hder : ∀ x ∈ Icc lo hi, |deriv Cpre x| ≤ C) (hCb : |Cpre xiStar| ≤ Cb) :
    ∀ x ∈ Icc lo hi, |Cpre x| ≤ Cb + C * (hi - lo) := fun x hx => by
  have hdiff : ∀ y ∈ Icc lo hi, DifferentiableAt ℝ Cpre y := fun y _ => (hCp.differentiable (by norm_num)) y
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := Cpre) (s := Icc lo hi) (C := C) hdiff
    (fun y hy => by rw [Real.norm_eq_abs]; exact hder y hy) (convex_Icc lo hi)
    (⟨hlo, hhi⟩ : xiStar ∈ Icc lo hi) hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  have h2 : |x - xiStar| ≤ hi - lo := by
    rw [abs_le]; constructor <;> linarith only [hx.1, hx.2, hlo, hhi]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hder x hx)
  calc |Cpre x| = |(Cpre x - Cpre xiStar) + Cpre xiStar| := by ring_nf
    _ ≤ |Cpre x - Cpre xiStar| + |Cpre xiStar| := abs_add_le _ _
    _ ≤ C * |x - xiStar| + Cb := add_le_add this hCb
    _ ≤ C * (hi - lo) + Cb := by nlinarith only [mul_le_mul_of_nonneg_left h2 hC0]
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPConstData.tau_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tau_compact

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPConstData.F_cdOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms F_cdOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPConstData.F_cd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms F_cd

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPConstData.Cpre_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cpre_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPConstData
