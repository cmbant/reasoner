module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5WOn
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Weight
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5VReg

/-!
# FIVE-U package E8, part 53: `ε_tip` in the tip gauge (step C5.2d, factor `Υ`)

`ε_tip(x) = A (v^{-1} - v) = A v^{-1} (1 - v²)` (`epsTip_eq`, `A = Acoef c`, `v = vx x`) and `1 - v² = 4√2 cosh(πx)/(cosh(πx) + √2)²` is smooth
and positive on all of `ℝ`: `W1_wOn` (`regX_of_C2`).  Hence `epsTip_wOn`: `s ↦ ε_tip(ξ_* + r/s)` is `WOn A` with a constant independent of `c` and `A`.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE6 FormalResearch.Special

lemma Acoef_pos {c : ℝ} (hc : 0 < c) : 0 < Acoef c := by
  unfold Acoef
  have := betaTip_pos
  have := Real.pi_pos
  have : 0 < |airyZero 1| := abs_pos.2 (airyZero_neg 1).ne
  positivity

lemma W1_contDiffAt {x : ℝ} : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => 4 * √2 * Real.cosh (π * p.1) / (Real.cosh (π * p.1) + √2) ^ 2)
    (x, (0 : ℝ)) := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hc : ContDiff ℝ 2 (fun p : ℝ × ℝ => Real.cosh (π * p.1)) := Real.contDiff_cosh.comp (contDiff_const.mul contDiff_fst)
  refine ContDiffAt.div ((contDiff_const.mul hc).contDiffAt) (((hc.add contDiff_const).pow 2).contDiffAt) ?_
  have := Real.cosh_pos (π * x)
  positivity

/-- `1 - v²` in the variable `s`. -/
theorem W1_wOn {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ,
    WOn A (fun s => 4 * √2 * Real.cosh (π * (xiStar + r / s)) / (Real.cosh (π * (xiStar + r / s)) + √2) ^ 2) C := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨Ch, hCh, hh⟩ := regX_of_C2 (x0 := xiStar) (r := r) (D := {(0 : ℝ)}) hr isCompact_singleton
    ⟨0, rfl⟩ (G := fun p : ℝ × ℝ => 4 * √2 * Real.cosh (π * p.1) / (Real.cosh (π * p.1) + √2) ^ 2)
    (fun p hp => by
      obtain ⟨_, hp2⟩ := hp
      have : p.2 = 0 := hp2
      have h := W1_contDiffAt (x := p.1)
      rwa [← this] at h)
    (fun p _ => by have := Real.cosh_pos (π * p.1); positivity)
  exact ⟨3 * Ch, by positivity, fun A => ⟨_, _, (hh 0 rfl).toWeightOn hr A⟩⟩

/-- **`ε_tip(ξ_* + r/s)` is `WOn`**, constant independent of `c` and `A`. -/
theorem epsTip_wOn {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, 0 < c → ∀ A : ℝ,
    WOn A (fun s => epsTip c (xiStar + r / s)) C := by
  obtain ⟨Cv, hv⟩ := vx_wOn hr
  obtain ⟨Cw, hCw, hw⟩ := W1_wOn hr
  refine ⟨(|(-1 : ℝ)| * Cv + |(-1 : ℝ)| * |(-1 : ℝ) - 1| * Cv ^ 2 + |(-1 : ℝ)| * Cv) + Cw +
    2 * (|(-1 : ℝ)| * Cv + |(-1 : ℝ)| * |(-1 : ℝ) - 1| * Cv ^ 2 + |(-1 : ℝ)| * Cv) * Cw, ?_, fun c hc A => ?_⟩
  · have := (hv 0).c0
    positivity
  have h := (((hv A).inv).mul (hw A)).const_mul (Acoef c) (Acoef_pos hc)
  refine h.congr_pos fun s hs0 => ?_
  have hx : xiStar < xiStar + r / s := by have : 0 < r / s := by positivity
                                          linarith
  set x := xiStar + r / s with hxd
  have h1 := epsTip_eq (c := c) hx
  unfold Psi at h1
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hN : 0 < Real.cosh (π * x) - √2 := by
    have := cosh_sub_ge hx.le
    have : 0 < π * (x - xiStar) := mul_pos Real.pi_pos (sub_pos.2 hx)
    linarith
  have hcp := Real.cosh_pos (π * x)
  have hvx : vx x = (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) := rfl
  have e : epsTip c x = Acoef c * ((vx x)⁻¹ - vx x) := by linarith only [h1]
  rw [e, hvx]
  field_simp
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.epsTip_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms epsTip_wOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
