/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.UctStripIntegrals
public import FormalResearch.SignUncertainty.UctCeBandFarRef
public import FormalResearch.SignUncertainty.FctHhatEndDecomp
public import FormalResearch.SignUncertainty.FctHhatDefs

/-!
# `ĥ` middle band: the compensated dual ratio `(fct:ce-dual-ratio)`

Source: `constant_terms_five.tex`, proof of `fct:ce-band`, display `(fct:ce-dual-ratio)`.  By the exact inner form of `fct_comp_D_part1`
(`v₀ = -log r_CE - K₄ t⁴`, i.e. `e^{v₀} = uctIfl / uctIoscCE`), the leading part of the dual ratio
`I_osc^{ĥ,D}(m(t)) / I_fl^{ĥ}(m(t)) = e^{v(t)} r_ĥ(t;1)` is the explicit function
`G(t) = uctIfl(m) uctIoscH(m) / (uctIoscCE(m) uctIflHhat(m)) = (1/3) y tanh y / ℓ(y)`, `y = π t / 2`, `ℓ = log(y / tanh y) = m(t)`
(`hhatDualG_eq`).  `hhatDualG_le`: `G(t) ≤ 1 - y²/30 ≤ 1 - m(t)/10` for `0 < y ≤ 1/5` (the paper's `1 - 3L/10 + O(L²)`; the series
is `G = 1 - y²/10 + O(y⁴)`, and `r_ĥ = 1 - 19L/20`, `r_CE = 1 - 13L/20`).  The bounds on `tanh` (`tanh_le_quintic`) and on `log` are elementary.

Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- Monotone comparison on `[0, b]` from a derivative sign. -/
lemma le_of_deriv_nonneg_Icc {f f' : ℝ → ℝ} {b : ℝ} (hf : ∀ y, 0 ≤ y → y ≤ b → HasDerivAt f (f' y) y)
    (h : ∀ y, 0 ≤ y → y ≤ b → 0 ≤ f' y) {y : ℝ} (hy : 0 ≤ y) (hyb : y ≤ b) : f 0 ≤ f y := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) b) (f := f)
    (fun y hy => (hf y hy.1 hy.2).continuousAt.continuousWithinAt)
    (fun y hy => by
      rw [interior_Icc] at hy
      exact (hf y hy.1.le hy.2.le).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [interior_Icc] at hy
      rw [(hf y hy.1.le hy.2.le).deriv]; exact h y hy.1.le hy.2.le)
  exact hm ⟨le_rfl, by linarith⟩ ⟨hy, hyb⟩ hy

lemma hasDerivAt_tanh_sq (y : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y := by
  have hc : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  have h1 : HasDerivAt Real.sinh (Real.cosh y) y := Real.hasDerivAt_sinh y
  have h2 : HasDerivAt Real.cosh (Real.sinh y) y := Real.hasDerivAt_cosh y
  have h3 := h1.div h2 hc
  have e : Real.tanh = fun y => Real.sinh y / Real.cosh y := by funext z; exact Real.tanh_eq_sinh_div_cosh z
  rw [e]
  convert h3 using 1
  show 1 - (Real.sinh y / Real.cosh y) ^ 2 = (Real.cosh y * Real.cosh y - Real.sinh y * Real.sinh y) / Real.cosh y ^ 2
  field_simp

lemma tanh_le_self {y : ℝ} (hy : 0 ≤ y) : Real.tanh y ≤ y := by
  have := le_of_deriv_nonneg_Icc (f := fun y => y - Real.tanh y) (f' := fun y => Real.tanh y ^ 2) (b := y)
    (fun y _ _ => by
      have := (hasDerivAt_id' y).sub (hasDerivAt_tanh_sq y)
      convert this using 1; ring) (fun y _ _ => sq_nonneg _) hy le_rfl
  simp at this
  linarith

lemma tanh_nonneg' {y : ℝ} (hy : 0 ≤ y) : 0 ≤ Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hy) (Real.cosh_pos y).le

lemma tanh_ge_cubic {y : ℝ} (hy : 0 ≤ y) : y - y ^ 3 / 3 ≤ Real.tanh y := by
  have := le_of_deriv_nonneg_Icc (f := fun y => Real.tanh y - y + y ^ 3 / 3) (f' := fun y => y ^ 2 - Real.tanh y ^ 2)
    (b := y)
    (fun y _ _ => by
      have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (y ^ 2) y := by
        simpa using (hasDerivAt_pow 3 y).div_const 3
      have := ((hasDerivAt_tanh_sq y).sub (hasDerivAt_id' y)).add h3
      convert this using 1; ring)
    (fun z hz _ => by
      have h1 := tanh_le_self hz
      have h2 := tanh_nonneg' hz
      nlinarith [h1, h2]) hy le_rfl
  simp at this
  linarith

lemma tanh_le_quintic {y : ℝ} (hy : 0 ≤ y) (hy2 : y ^ 2 ≤ 3) :
    Real.tanh y ≤ y - y ^ 3 / 3 + 2 * y ^ 5 / 15 := by
  have := le_of_deriv_nonneg_Icc (f := fun y => y - y ^ 3 / 3 + 2 * y ^ 5 / 15 - Real.tanh y)
    (f' := fun y => Real.tanh y ^ 2 - y ^ 2 + 2 * y ^ 4 / 3) (b := y)
    (fun y _ _ => by
      have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (y ^ 2) y := by
        simpa using (hasDerivAt_pow 3 y).div_const 3
      have h5 : HasDerivAt (fun y : ℝ => 2 * y ^ 5 / 15) (2 * y ^ 4 / 3) y := by
        have := ((hasDerivAt_pow 5 y).const_mul 2).div_const 15
        convert this using 1; push_cast; ring
      have := (((hasDerivAt_id' y).sub h3).add h5).sub (hasDerivAt_tanh_sq y)
      convert this using 1; ring)
    (fun z hz hzy => by
      have h1 := tanh_ge_cubic hz
      have hz2 : z ^ 2 ≤ 3 := by nlinarith [hzy, hz]
      have hz3 : 0 ≤ z - z ^ 3 / 3 := by nlinarith [mul_nonneg hz (sub_nonneg.mpr hz2)]
      have h2 : (z - z ^ 3 / 3) ^ 2 ≤ Real.tanh z ^ 2 := pow_le_pow_left₀ hz3 h1 2
      nlinarith [h2, sq_nonneg (z ^ 3)]) hy le_rfl
  simp at this
  linarith

lemma log_one_add_ge {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  have := le_of_deriv_nonneg_Icc (f := fun x => Real.log (1 + x) - x + x ^ 2 / 2)
    (f' := fun x => x ^ 2 / (1 + x)) (b := x)
    (fun z hz _ => by
      have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 z := by simpa using (hasDerivAt_id z).const_add 1
      have h2 := (h1.log (by linarith)).sub (hasDerivAt_id' z)
      have h3 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) z z := by
        simpa using (hasDerivAt_pow 2 z).div_const 2
      have := h2.add h3
      convert this using 1
      have : (1 + z) ≠ 0 := by linarith
      field_simp; ring)
    (fun z hz _ => by positivity) hx le_rfl
  simp at this
  linarith

/-- `ℓ(y) = log(y / tanh y) ≥ x₀ - x₀²/2`, `x₀ = y²/3 - y⁴/30`, for `0 < y ≤ 1/5`. -/
lemma ceEll_ge_poly {y : ℝ} (hy : 0 < y) (hy5 : y ≤ 1 / 5) :
    (y ^ 2 / 3 - y ^ 4 / 30) - (y ^ 2 / 3 - y ^ 4 / 30) ^ 2 / 2 ≤ ceEll y := by
  have hy2 : y ^ 2 ≤ 1 / 25 := by nlinarith
  have hT0 : 0 < Real.tanh y := tanh_pos_of_pos hy
  have hTp := tanh_le_quintic hy.le (by nlinarith)
  have hTc := tanh_ge_cubic hy.le
  set T := Real.tanh y with hT
  set x0 : ℝ := y ^ 2 / 3 - y ^ 4 / 30 with hx0
  have hx0nn : 0 ≤ x0 := by nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  have hx0le : x0 ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  -- `x₀ ≤ y / T - 1`
  have hx : 1 + x0 ≤ y / T := by
    rw [le_div_iff₀ hT0]
    have h1 : (1 + x0) * T ≤ (1 + x0) * (y - y ^ 3 / 3 + 2 * y ^ 5 / 15) :=
      mul_le_mul_of_nonneg_left hTp (by linarith)
    have h2 : (1 + x0) * (y - y ^ 3 / 3 + 2 * y ^ 5 / 15) ≤ y := by
      have : y - (1 + x0) * (y - y ^ 3 / 3 + 2 * y ^ 5 / 15) =
          y ^ 5 * (1 / 90 - y ^ 2 / 18 + y ^ 4 / 225) := by rw [hx0]; ring
      have h3 : 0 ≤ y ^ 5 * (1 / 90 - y ^ 2 / 18 + y ^ 4 / 225) := by
        refine mul_nonneg (by positivity) ?_
        nlinarith [sq_nonneg (y ^ 2)]
      linarith
    linarith
  -- `y / T - 1 ≤ 1`
  have hxle : y / T ≤ 2 := by
    rw [div_le_iff₀ hT0]
    nlinarith [sq_nonneg y]
  set x : ℝ := y / T - 1 with hxdef
  have hxx0 : x0 ≤ x := by linarith
  have hxnn : 0 ≤ x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hlog : x - x ^ 2 / 2 ≤ Real.log (1 + x) := log_one_add_ge hxnn
  have hmono : x0 - x0 ^ 2 / 2 ≤ x - x ^ 2 / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxx0) (by linarith : (0 : ℝ) ≤ 2 - x - x0)]
  have : ceEll y = Real.log (1 + x) := by
    unfold ceEll; congr 1; rw [hxdef]; ring
  rw [this]; linarith

/-- **The leading dual ratio**: `G = (1/3) y tanh y / ℓ(y) ≤ 1 - y²/30` for `0 < y ≤ 1/5`. -/
lemma hhatDualG_le {y : ℝ} (hy : 0 < y) (hy5 : y ≤ 1 / 5) :
    y * Real.tanh y / (3 * ceEll y) ≤ 1 - y ^ 2 / 30 := by
  have hy2 : y ^ 2 ≤ 1 / 25 := by nlinarith
  have hℓ : 0 < ceEll y := ceEll_pos hy
  have hTp := tanh_le_quintic hy.le (by nlinarith)
  have hlow := ceEll_ge_poly hy hy5
  rw [div_le_iff₀ (by positivity)]
  set x0 : ℝ := y ^ 2 / 3 - y ^ 4 / 30 with hx0
  have h1 : y * Real.tanh y ≤ y * (y - y ^ 3 / 3 + 2 * y ^ 5 / 15) := mul_le_mul_of_nonneg_left hTp hy.le
  have h2 : y * (y - y ^ 3 / 3 + 2 * y ^ 5 / 15) ≤ 3 * (x0 - x0 ^ 2 / 2) * (1 - y ^ 2 / 30) := by
    have : 3 * (x0 - x0 ^ 2 / 2) * (1 - y ^ 2 / 30) - y * (y - y ^ 3 / 3 + 2 * y ^ 5 / 15) =
        y ^ 4 * (1 / 30 - 41 * y ^ 2 / 450 - y ^ 4 / 360 + y ^ 6 / 18000) := by rw [hx0]; ring
    have h3 : 0 ≤ y ^ 4 * (1 / 30 - 41 * y ^ 2 / 450 - y ^ 4 / 360 + y ^ 6 / 18000) := by
      refine mul_nonneg (by positivity) ?_
      nlinarith [sq_nonneg (y ^ 2), pow_nonneg hy.le 6]
    linarith
  have h4 : 0 ≤ 1 - y ^ 2 / 30 := by nlinarith
  have h5 : 3 * (x0 - x0 ^ 2 / 2) * (1 - y ^ 2 / 30) ≤ 3 * ceEll y * (1 - y ^ 2 / 30) := by
    refine mul_le_mul_of_nonneg_right ?_ h4
    linarith
  linarith

/-- The floor coefficients: `α_{ĥ} = 3 α_fl` (`uct:coeffs`). -/
lemma uctAlphaHhat_eq_three_mul_uctAlphaFl : uctAlphaHhat = 3 * uctAlphaFl := by
  have hs : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hcneg : uctCAi < 0 := by
    unfold uctCAi
    have hc : 0 < ceCs ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos ceCs_pos _
    have : 0 < (2 : ℝ) ^ (5 / 3 : ℝ) := by positivity
    exact div_neg_of_neg_of_pos (neg_neg_of_pos this) (by positivity)
  have habs : |uctCAi| = -uctCAi := abs_of_neg hcneg
  have hK : ceK = -uctCAi * ceCs ^ (5 / 2 : ℝ) * Real.sqrt π / 2 := by
    have := uctCAi_mul
    field_simp at this ⊢
    linarith
  have hcs : ceCs ^ (5 / 2 : ℝ) * Real.sqrt ceCs = π ^ 2 / 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ceCs_pos, show (5 / 2 : ℝ) + 1 / 2 = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
    exact ceCs_cube'
  have hpi : π * Real.sqrt π = π ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' Real.pi_pos.le (by norm_num)]; norm_num
  unfold uctAlphaHhat uctAlphaFl
  rw [habs, hK, ← hpi]
  have hπ : 0 < π := Real.pi_pos
  have : (-uctCAi * ceCs ^ (5 / 2 : ℝ) * Real.sqrt π / 2) * Real.sqrt ceCs =
      (-uctCAi) * Real.sqrt π / 2 * (ceCs ^ (5 / 2 : ℝ) * Real.sqrt ceCs) := by ring
  rw [this, hcs]
  field_simp
  ring

/-- **The dual ratio is explicit**: for `t > 0`, `y = π t / 2`,
`uctIfl(m) uctIoscH(m) / (uctIoscCE(m) uctIflHhat(m)) = y tanh y / (3 ℓ(y))` with `m = m(t) = ℓ(y)`. -/
theorem hhatDualG_eq {t : ℝ} (ht : 0 < t) :
    uctIfl (uctM t) * uctIoscH (uctM t) / (uctIoscCE (uctM t) * uctIflHhat (uctM t)) =
      (π * t / 2) * Real.tanh (π * t / 2) / (3 * ceEll (π * t / 2)) := by
  have hy : 0 < π * t / 2 := by positivity
  set y := π * t / 2 with hydef
  have hm : uctM t = ceEll y := rfl
  have hm0 : 0 < ceEll y := ceEll_pos hy
  have hT0 : 0 < Real.tanh y := tanh_pos_of_pos hy
  have hmd := uctMderiv_pos ht
  have hH := uctMderiv_mul_uctIoscH ht
  have hC := uctMderiv_mul_uctIoscCE ht
  have hsh : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have hch : 0 < Real.cosh y := Real.cosh_pos y
  have hao : 0 < uctAlphaOsc := by
    unfold uctAlphaOsc
    have : uctCAi ≠ 0 := uctCAi_ne
    positivity
  have hα : 0 < uctAlphaFl := by
    unfold uctAlphaFl
    have : 0 < ceK := by unfold ceK; positivity
    have := ceCs_pos
    positivity
  have hexp : Real.exp (ceEll y) = y / Real.tanh y := by
    unfold ceEll; exact Real.exp_log (div_pos hy hT0)
  have hH' : uctIoscH (uctM t) = uctAlphaOsc * (π ^ 2 / (4 * Real.cosh y ^ 2)) / uctMderiv t := by
    rw [eq_div_iff hmd.ne', mul_comm]; exact hH
  have hC' : uctIoscCE (uctM t) = uctAlphaOsc * (π ^ 2 / (4 * Real.sinh y ^ 2)) / uctMderiv t := by
    rw [eq_div_iff hmd.ne', mul_comm]; exact hC
  have hfl : uctIfl (uctM t) = uctAlphaFl * (ceEll y) ^ (-(3 / 2 : ℝ)) := rfl
  have hfh : uctIflHhat (uctM t) = uctAlphaHhat * (ceEll y) ^ (-(1 / 2 : ℝ)) * Real.exp (-(ceEll y)) := rfl
  have hr : (ceEll y) ^ (-(3 / 2 : ℝ)) = (ceEll y) ^ (-(1 / 2 : ℝ)) / ceEll y := by
    rw [show (-(3 / 2 : ℝ)) = -(1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hm0, Real.rpow_one]
  have hr0 : 0 < (ceEll y) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hm0 _
  rw [hH', hC', hfl, hfh, hr, uctAlphaHhat_eq_three_mul_uctAlphaFl, Real.exp_neg, hexp]
  have htanh : Real.tanh y = Real.sinh y / Real.cosh y := Real.tanh_eq_sinh_div_cosh y
  rw [htanh]
  have hπ : 0 < π := Real.pi_pos
  field_simp

lemma ceEll_le_half_sq {y : ℝ} (hy : 0 < y) (hy5 : y ≤ 1 / 5) : ceEll y ≤ y ^ 2 / 2 := by
  have hy2 : y ^ 2 ≤ 1 / 25 := by nlinarith
  have hT0 : 0 < Real.tanh y := tanh_pos_of_pos hy
  have hTc := tanh_ge_cubic hy.le
  have hpos : 0 < y - y ^ 3 / 3 := by nlinarith [pow_pos hy 3]
  have h1 : y / Real.tanh y ≤ y / (y - y ^ 3 / 3) := div_le_div_of_nonneg_left hy.le hpos hTc
  have h2 : y / (y - y ^ 3 / 3) ≤ 1 + y ^ 2 / 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [pow_pos hy 3, pow_pos hy 5]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hT0)
  unfold ceEll
  linarith

/-- **`(fct:ce-dual-ratio)`, leading part**: for `0 < t` with `y = π t / 2 ≤ 1/5`, the explicit dual ratio satisfies
`uctIfl(m) uctIoscH(m) / (uctIoscCE(m) uctIflHhat(m)) ≤ 1 - m(t)/15` (the series is `1 - 3m/10 + O(m²)`). -/
theorem hhatDualG_le_t {t : ℝ} (ht : 0 < t) (ht5 : π * t / 2 ≤ 1 / 5) :
    uctIfl (uctM t) * uctIoscH (uctM t) / (uctIoscCE (uctM t) * uctIflHhat (uctM t)) ≤ 1 - uctM t / 15 := by
  have hy : 0 < π * t / 2 := by positivity
  rw [hhatDualG_eq ht]
  have h1 := hhatDualG_le hy ht5
  have h2 := ceEll_le_half_sq hy ht5
  show _ ≤ 1 - ceEll (π * t / 2) / 15
  linarith

/-- **The compensated dual ratio for the actual datum** (`(fct:ce-dual-ratio)`): for `0 < τ ≤ 2 τ₁`,
`I_osc^{ĥ,D}(m(τ)) / I_fl^{ĥ}(m(τ)) = G(τ) e^{-K₄ τ⁴ + v₁(τ) + α τ²}` with the explicit `G` of `hhatDualG_eq`
(`hhatIoscD = e^{v} I_osc^{ĥ}` and `e^{v} = r_CE⁻¹ e^{-K₄ τ⁴ + v₁ + α τ²}`, `exp_vTotal_inner`). -/
theorem hhatIoscD_ratio_eq {K4 c τ : ℝ} (h : FctWarpSolveStmtK .ce K4) (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.ce).choose)
    (hα : |fctWarpAlphaK .ce h (-1) c| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2 * c ^ (-(1 / 4 : ℝ))) :
    hhatIoscD h c (uctM τ) / uctIflHhat (uctM τ) =
      (uctIfl (uctM τ) * uctIoscH (uctM τ) / (uctIoscCE (uctM τ) * uctIflHhat (uctM τ))) *
        Real.exp (-K4 * τ ^ 4 + v1 StripKernelChoice.ce K4 c (c ^ (-(1 / 4 : ℝ))) τ +
          fctWarpAlphaK .ce h (-1) c * τ ^ 2) := by
  have hy : 0 < π * τ / 2 := by positivity
  have hm0 : 0 < uctM τ := uctM_pos hτ0
  have hmd := uctMderiv_pos hτ0
  have hC := uctMderiv_mul_uctIoscCE hτ0
  have hsh : 0 < Real.sinh (π * τ / 2) := Real.sinh_pos_iff.mpr hy
  have hao : 0 < uctAlphaOsc := by
    unfold uctAlphaOsc
    have : uctCAi ≠ 0 := uctCAi_ne
    positivity
  have hCpos : 0 < uctIoscCE (uctM τ) := by
    have : 0 < uctMderiv τ * uctIoscCE (uctM τ) := by rw [hC]; positivity
    exact pos_of_mul_pos_right this hmd.le |> fun h => by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_nonneg hmd.le (neg_nonneg.mpr hcon)]
  have hfl : 0 < uctIfl (uctM τ) := by
    unfold uctIfl uctAlphaFl
    have : 0 < ceK := by unfold ceK; positivity
    have := ceCs_pos
    positivity
  have hfh : 0 < uctIflHhat (uctM τ) := by
    unfold uctIflHhat uctAlphaHhat
    have : uctCAi ≠ 0 := uctCAi_ne
    positivity
  have hexp := exp_vTotal_inner StripKernelChoice.ce hK4 hc hτ₁ hα hτ0 hτ2
  have hr0 : stripR0 StripKernelChoice.ce τ = stripIosc StripKernelChoice.ce (uctM τ) / uctIfl (uctM τ) :=
    stripR0_eq_div hτ0
  have htau : tau0 (uctM τ) = τ := tau0_ceEll hτ0
  unfold hhatIoscD
  rw [htau, hexp, hr0]
  show _ = _
  simp only [stripIosc, inv_div]
  field_simp

/-- **`(fct:ce-dual-ratio)` as an inequality**: for `0 < τ ≤ 2 τ₁` with `π τ / 2 ≤ 1/5`,
`I_osc^{ĥ,D}(m(τ)) / I_fl^{ĥ}(m(τ)) ≤ (1 - m(τ)/15) e^{v₁(τ) + α τ²}` (the factor `e^{-K₄ τ⁴} ≤ 1` is dropped). -/
theorem hhatIoscD_ratio_le {K4 c τ : ℝ} (h : FctWarpSolveStmtK .ce K4) (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτ₁ : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.ce).choose)
    (hα : |fctWarpAlphaK .ce h (-1) c| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2) (hτ0 : 0 < τ) (hτ2 : τ ≤ 2 * c ^ (-(1 / 4 : ℝ)))
    (hy5 : π * τ / 2 ≤ 1 / 5) :
    hhatIoscD h c (uctM τ) / uctIflHhat (uctM τ) ≤
      (1 - uctM τ / 15) * Real.exp (v1 StripKernelChoice.ce K4 c (c ^ (-(1 / 4 : ℝ))) τ +
        fctWarpAlphaK .ce h (-1) c * τ ^ 2) := by
  rw [hhatIoscD_ratio_eq h hK4 hc hτ₁ hα hτ0 hτ2]
  have hG := hhatDualG_le_t hτ0 hy5
  have hy : 0 < π * τ / 2 := by positivity
  have hG0 : 0 ≤ uctIfl (uctM τ) * uctIoscH (uctM τ) / (uctIoscCE (uctM τ) * uctIflHhat (uctM τ)) := by
    rw [hhatDualG_eq hτ0]
    have := tanh_pos_of_pos hy
    have := ceEll_pos hy
    positivity
  have hE : Real.exp (-K4 * τ ^ 4 + v1 StripKernelChoice.ce K4 c (c ^ (-(1 / 4 : ℝ))) τ +
          fctWarpAlphaK .ce h (-1) c * τ ^ 2) ≤
      Real.exp (v1 StripKernelChoice.ce K4 c (c ^ (-(1 / 4 : ℝ))) τ + fctWarpAlphaK .ce h (-1) c * τ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ K4 * τ ^ 4 := by positivity
    linarith
  calc _ ≤ (uctIfl (uctM τ) * uctIoscH (uctM τ) / (uctIoscCE (uctM τ) * uctIflHhat (uctM τ))) *
        Real.exp (v1 StripKernelChoice.ce K4 c (c ^ (-(1 / 4 : ℝ))) τ + fctWarpAlphaK .ce h (-1) c * τ ^ 2) :=
        mul_le_mul_of_nonneg_left hE hG0
    _ ≤ _ := mul_le_mul_of_nonneg_right hG (Real.exp_pos _).le

/-- info: 'FormalResearch.SignUncertainty.hhatDualG_le_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatDualG_le_t

/-- info: 'FormalResearch.SignUncertainty.hhatIoscD_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatIoscD_ratio_le

/-- info: 'FormalResearch.SignUncertainty.hhatDualG_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatDualG_eq

end FormalResearch.SignUncertainty
