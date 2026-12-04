module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidPts
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidComb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubHolo
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCsubRegOf

/-!
# FIVE-U assembly A4, Mid cells: absolute regularity data used by the node comparison

* `Rdel_upper`: `R_δ(x) ≤ K_R (x - ξ_*)` for `ξ_* < x ≤ ξ_* + 1`, `0 < δ ≤ 1/4` (`Rdel_facts`: `R ≤ 7 y²`, and `y² ≤ C_y (x - ξ_*)`);
* `csub_lip`: `C_sub^up` is Lipschitz on `[ξ_* - r_0, ξ_* + r_0]` (`ecsubReg`, `lip_of_derivWithin_le`);
* `lip_of_deriv`: a `C^1` function with `|f'| ≤ M` on an interval is `M`-Lipschitz there.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidData

open UpperDesign OuterStrip FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped UpperA4MidPts

theorem Rdel_upper : ∃ KR : ℝ, 0 < KR ∧ ∀ δ x : ℝ, 0 < δ → δ ≤ 1 / 4 → xiStar < x → x ≤ xiStar + 1 →
    Rdel δ x ≤ KR * (x - xiStar) := by
  refine ⟨7 * (OuterStrip.C1c * π * (OuterStrip.S1c + 1) / 8) + 1, ?_, fun δ x hδ0 hδ1 hx hx1 => ?_⟩
  · have h1 : 0 < OuterStrip.C1c := Real.cosh_pos _
    have h2 : 0 < OuterStrip.S1c := Real.sinh_pos_iff.2 (by have := xiStar_pos; positivity)
    positivity
  have h1 := (UpperE1.Rdel_facts hx hδ0 hδ1).2.2
  have h2 := UpperE1.yOfX_sq_le' hx (by linarith)
  have hx0 : 0 < x - xiStar := sub_pos.mpr hx
  nlinarith only [h1, h2, hx0]

/-- **`C_sub^{up}` is Lipschitz near `ξ_*` over `D`** (from the unconditional `ecsubRegOf D`). -/
theorem csub_lipOf (D : OuterStrip.UpperDatum) : ∃ r0 L : ℝ, 0 < r0 ∧ 0 ≤ L ∧ ∀ x y : ℝ,
    x ∈ Icc (xiStar - r0) (xiStar + r0) → y ∈ Icc (xiStar - r0) (xiStar + r0) →
    |D.CsubUp x - D.CsubUp y| ≤ L * |x - y| := by
  obtain ⟨r0, C, hr0, hC, hf, hb⟩ := ecsubRegOf D
  refine ⟨r0, C, hr0, hC.le, fun x y hx hy => ?_⟩
  exact lip_of_derivWithin_le hf (fun z hz => (hb z hz).2.1) hx hy

theorem csub_lip : ∃ r0 L : ℝ, 0 < r0 ∧ 0 ≤ L ∧ ∀ x y : ℝ, x ∈ Icc (xiStar - r0) (xiStar + r0) →
    y ∈ Icc (xiStar - r0) (xiStar + r0) → |CsubUp x - CsubUp y| ≤ L * |x - y| :=
  csub_lipOf virasoroUpperDatum

lemma lip_of_deriv {f : ℝ → ℝ} {a b M : ℝ} (hf : ContDiff ℝ 1 f) (hd : ∀ z ∈ Icc a b, |deriv f z| ≤ M)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : |f x - f y| ≤ M * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f) (s := Icc a b) (C := M)
    (fun z _ => (hf.differentiable (by norm_num)).differentiableAt) (fun z hz => by simpa using hd z hz)
    (convex_Icc a b) hy hx
  simpa [Real.norm_eq_abs, abs_sub_comm] using this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidData.Rdel_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rdel_upper

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidData.csub_lip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms csub_lip

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidData
