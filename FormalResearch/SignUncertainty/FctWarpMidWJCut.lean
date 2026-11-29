/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidWJ
public import FormalResearch.SignUncertainty.FctWarpInnerBridge

/-!
# Middle band: weighted jets of a cut-off product and the model remainder (`fct:newton-rem`)

Leaf module for `fct:warp-asymp` (2).

* `wj_ext_mul`: `δ ∈ C⁴([0,U_c])` with `‖δ^{(r)}(u)‖ ≤ E u^{1-r} max(u,u₀)^q` on `(0, U_c]` and a symbol `W ∈ 𝒮⁰(B_W)`
  on `[0, U_c]` vanishing on `[2.95 c^{1/12}, U_c]` give `WJ u₀ (2⁴ E B_W) q (extUc (δ W))`;
* `wj_model`: for `F` with `WJ u₀ E q F` and the model symbols `G₂ ∈ 𝒮²(B₂)`, `G₁ ∈ 𝒮¹(B₁)`, the model remainder
  `modelRem u₀ F G₂ G₁` is `WJ u₀ (E (1 + 2B₂ + B₁)) q` (the version of `piece_model` for an input already in `WJ`).

These are the two-scale counterparts of `piece_wj`/`piece_model`, needed because the jets of `δJ = J₁ - J₀` on the
whole middle band have the second scale `A ≍ ℓ` (see `wj_chain4`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctSymA

namespace FormalResearch.SignUncertainty
namespace MidWJ

lemma wj_weight_le {u : ℝ} (hu : 0 < u) {r i : ℕ} (hi : i ≤ r) :
    u ^ ((1 : ℝ) - i) * (1 + u) ^ ((0 : ℝ) - ((r - i : ℕ) : ℝ)) ≤ u ^ ((1 : ℝ) - r) := by
  have h1u : 0 < 1 + u := by linarith
  have e1 : u ^ ((1 : ℝ) - i) = u ^ ((1 : ℝ) - r) * u ^ (((r - i : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hu, Nat.cast_sub hi]; congr 1; ring
  have e2 : (1 + u) ^ ((0 : ℝ) - ((r - i : ℕ) : ℝ)) = ((1 + u) ^ (((r - i : ℕ) : ℝ)))⁻¹ := by
    rw [zero_sub, Real.rpow_neg h1u.le]
  have h3 : u ^ (((r - i : ℕ) : ℝ)) ≤ (1 + u) ^ (((r - i : ℕ) : ℝ)) :=
    Real.rpow_le_rpow hu.le (by linarith) (Nat.cast_nonneg _)
  have h4 : 0 < (1 + u) ^ (((r - i : ℕ) : ℝ)) := Real.rpow_pos_of_pos h1u _
  have h5 : 0 < u ^ ((1 : ℝ) - r) := Real.rpow_pos_of_pos hu _
  rw [e1, e2, mul_assoc]
  have : u ^ (((r - i : ℕ) : ℝ)) * ((1 + u) ^ (((r - i : ℕ) : ℝ)))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h4]; exact h3
  calc u ^ ((1 : ℝ) - r) * (u ^ (((r - i : ℕ) : ℝ)) * ((1 + u) ^ (((r - i : ℕ) : ℝ)))⁻¹)
      ≤ u ^ ((1 : ℝ) - r) * 1 := by gcongr
    _ = _ := mul_one _

/-- **Weighted jets of a cut-off product** (see the module docstring). -/
theorem wj_ext_mul {c u0 E BW q : ℝ} {δ W : ℝ → ℂ} (hc : 1 ≤ c) (hE : 0 ≤ E) (hBW : 0 ≤ BW)
    (hδ : ContDiffOn ℝ 4 δ (Icc 0 (fctUc c)))
    (hδb : ∀ r : ℕ, r ≤ 4 → ∀ u ∈ Icc 0 (fctUc c), 0 < u →
      ‖iteratedDerivWithin r δ (Icc 0 (fctUc c)) u‖ ≤ E * u ^ ((1 : ℝ) - r) * max u u0 ^ q)
    (hW : FctSymClsOn (Icc 0 (fctUc c)) 4 0 BW W)
    (hWz : ∀ u ∈ Icc (2.95 * c ^ ((1 : ℝ) / 12)) (fctUc c), W u = 0) :
    WJ u0 (2 ^ 4 * E * BW) q (extUc c (fun u => δ u * W u)) := by
  have hc0 : 0 < c := by linarith
  have hx12 : 0 < c ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hc0 _
  have hUc0 : 0 < fctUc c := fctUc_pos hc0
  have hDu : UniqueDiffOn ℝ (Icc 0 (fctUc c)) := uniqueDiffOn_Icc hUc0
  set ucut : ℝ := 2.95 * c ^ ((1 : ℝ) / 12) with hucut
  have hucut_pos : 0 < ucut := by positivity
  have hucut_lt : ucut < fctUc c := by
    rw [hucut]; unfold fctUc; linarith only [hx12]
  set f : ℝ → ℂ := fun u => δ u * W u with hf
  have hfcd : ContDiffOn ℝ 4 f (Icc 0 (fctUc c)) := hδ.mul hW.1
  have h0_oi : ∀ x ∈ Ioi ucut, extUc c f x = 0 := by
    intro x hx
    rcases le_or_gt x (fctUc c) with hxle | hxgt
    · simp only [extUc, hxle, ↓reduceIte, hf]
      rw [hWz x ⟨hx.out.le, hxle⟩, mul_zero]
    · exact extUc_zero_of_gt f hxgt
  have hext_eq : ∀ x ∈ Iio (fctUc c), extUc c f x = f x := by
    intro x hx; simp [extUc, (mem_Iio.mp hx).le]
  -- smoothness on `Ioi 0`
  have hcd : ContDiffOn ℝ 4 (extUc c f) (Ioi 0) := by
    intro u hu
    rcases lt_or_ge u (fctUc c) with hlt | hge
    · have hmem : u ∈ Ioo (0 : ℝ) (fctUc c) := ⟨hu, hlt⟩
      have hcdat : ContDiffAt ℝ 4 f u :=
        (hfcd.contDiffAt (Icc_mem_nhds hmem.1 hmem.2))
      have hev : f =ᶠ[𝓝 u] extUc c f := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx using (hext_eq x hx).symm
      exact ((hcdat.congr_of_eventuallyEq hev.symm)).contDiffWithinAt
    · have hu_gt : ucut < u := lt_of_lt_of_le hucut_lt hge
      have : ContDiffAt ℝ 4 (extUc c f) u := by
        refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hu_gt] with x hx using h0_oi x hx
      exact this.contDiffWithinAt
  refine ⟨hcd, fun r hr u hu => ?_⟩
  have hm : 0 < max u u0 := lt_of_lt_of_le hu (le_max_left _ _)
  have hmq : 0 ≤ max u u0 ^ q := (Real.rpow_pos_of_pos hm _).le
  have hur : 0 < u ^ ((1 : ℝ) - r) := Real.rpow_pos_of_pos hu _
  rcases le_or_gt u ucut with hle | hgt
  · have hlt : u < fctUc c := lt_of_le_of_lt hle hucut_lt
    have hmem : u ∈ Icc 0 (fctUc c) := ⟨hu.le, hlt.le⟩
    have hcdat : ContDiffAt ℝ 4 f u := hfcd.contDiffAt (Icc_mem_nhds hu hlt)
    have hev : extUc c f =ᶠ[𝓝 u] f := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx using hext_eq x hx
    rw [hev.iteratedDeriv_eq r,
      ← iteratedDerivWithin_eq_iteratedDeriv hDu (hcdat.of_le (by exact_mod_cast hr)) hmem]
    rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    have hle' := norm_iteratedFDerivWithin_mul_le hδ hW.1 hDu hmem (n := r) (by exact_mod_cast hr)
    refine hle'.trans ?_
    calc ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i δ (Icc 0 (fctUc c)) u‖ *
          ‖iteratedFDerivWithin ℝ (r - i) W (Icc 0 (fctUc c)) u‖
        ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (E * BW * max u u0 ^ q * u ^ ((1 : ℝ) - r)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
            norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
          have a1 := hδb i (hir.trans hr) u hmem hu
          have a2 := hW.2 (r - i) (by omega) u hmem
          have w := wj_weight_le hu hir
          have hA1 : 0 ≤ E * u ^ ((1 : ℝ) - i) * max u u0 ^ q := (norm_nonneg _).trans a1
          calc (r.choose i : ℝ) * ‖iteratedDerivWithin i δ (Icc 0 (fctUc c)) u‖ *
                ‖iteratedDerivWithin (r - i) W (Icc 0 (fctUc c)) u‖
              ≤ (r.choose i : ℝ) * (E * u ^ ((1 : ℝ) - i) * max u u0 ^ q) *
                (BW * (1 + u) ^ ((0 : ℝ) - ((r - i : ℕ) : ℝ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg _)) a2 (norm_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg _) hA1)
            _ = (r.choose i : ℝ) * (E * BW * max u u0 ^ q *
                  (u ^ ((1 : ℝ) - i) * (1 + u) ^ ((0 : ℝ) - ((r - i : ℕ) : ℝ)))) := by ring
            _ ≤ (r.choose i : ℝ) * (E * BW * max u u0 ^ q * u ^ ((1 : ℝ) - r)) := by
                gcongr
      _ = 2 ^ r * (E * BW * max u u0 ^ q * u ^ ((1 : ℝ) - r)) := by
          rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose r
      _ ≤ 2 ^ 4 * E * BW * u ^ ((1 : ℝ) - r) * max u u0 ^ q := by
          have h2rn : (2 : ℝ) ^ r ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hr
          have hnn : 0 ≤ E * BW * max u u0 ^ q * u ^ ((1 : ℝ) - r) := by positivity
          calc (2 : ℝ) ^ r * (E * BW * max u u0 ^ q * u ^ ((1 : ℝ) - r))
              ≤ 2 ^ 4 * (E * BW * max u u0 ^ q * u ^ ((1 : ℝ) - r)) := by gcongr
            _ = _ := by ring
  · have hev : extUc c f =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx using h0_oi x hx
    rw [hev.iteratedDeriv_eq r]
    rw [iteratedDeriv_fun_const_zero, norm_zero]
    positivity

/-- The model remainder of a weighted-jet input (`piece_model` for `WJ` data). -/
lemma wj_model {q B₂ B₁ E u0 : ℝ} {F G₂ G₁ : ℝ → ℂ} (hF : WJ u0 E q F) (hq : 1 ≤ q)
    (hG₂ : FctSymCls 4 2 B₂ G₂) (hG₂0 : G₂ 0 = 0)
    (hG₁ : FctSymCls 4 1 B₁ G₁) (hG₁0 : G₁ 0 = 0) (hu0 : 1 ≤ u0) :
    WJ u0 (E * (1 + 2 * B₂ + B₁)) q (modelRem u0 F G₂ G₁) := by
  have hu0p : 0 < u0 := by linarith
  have hW2 := piece_wj hG₂ (by norm_num) hG₂0 hu0
  have hW1 := piece_wj hG₁ le_rfl hG₁0 hu0
  have hE : 0 ≤ E := by
    have := hF.2 0 (by norm_num) 1 one_pos
    have h3 : 0 ≤ ‖iteratedDeriv 0 F 1‖ := norm_nonneg _
    have h4 : 0 < (1 : ℝ) ^ ((1 : ℝ) - ((0 : ℕ) : ℝ)) * max 1 u0 ^ q := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg h4]
  have hB2 : 0 ≤ B₂ := by
    have := hG₂.2 0 (by norm_num) 0 le_rfl
    have h0 : 0 ≤ ‖iteratedDerivWithin 0 G₂ (Ici 0) 0‖ := norm_nonneg _
    have h1 : 0 < (1 + (0 : ℝ)) ^ ((2 : ℝ) - ((0 : ℕ) : ℝ)) := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg h1]
  have hB1 : 0 ≤ B₁ := by
    have := hG₁.2 0 (by norm_num) 0 le_rfl
    have h0 : 0 ≤ ‖iteratedDerivWithin 0 G₁ (Ici 0) 0‖ := norm_nonneg _
    have h1 : 0 < (1 + (0 : ℝ)) ^ ((1 : ℝ) - ((0 : ℕ) : ℝ)) := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg h1]
  have hFu0 : ‖F u0‖ ≤ E * u0 ^ (q + 1) := by
    have h := hF.2 0 (by norm_num) u0 hu0p
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_one, max_self] at h
    refine h.trans (le_of_eq ?_)
    have : u0 * u0 ^ q = u0 ^ (q + 1) := by
      rw [← Real.rpow_one_add' hu0p.le (by linarith)]; congr 1; ring
    rw [mul_assoc, this]
  have hpow2 : u0 ^ (q - 1) * u0 ^ (1 - q) = 1 := by
    rw [← Real.rpow_add hu0p]; simp
  have hpow1 : u0 ^ q * u0 ^ (-q) = 1 := by
    rw [← Real.rpow_add hu0p]; simp
  have hu0sq : u0 ^ 2 = u0 ^ (2 : ℝ) := (Real.rpow_two u0).symm
  set a : ℝ := (F u0).re / u0 ^ 2 with ha
  set g : ℝ := (F u0).im / u0 with hg
  have ha_bd : |a| ≤ E * u0 ^ (q - 1) := by
    rw [ha, abs_div, abs_of_pos (by positivity : (0 : ℝ) < u0 ^ 2), div_le_iff₀ (by positivity)]
    have h1 : |(F u0).re| ≤ ‖F u0‖ := Complex.abs_re_le_norm _
    have h2 : u0 ^ (q - 1) * u0 ^ 2 = u0 ^ (q + 1) := by
      rw [hu0sq, ← Real.rpow_add hu0p]; congr 1; ring
    calc |(F u0).re| ≤ E * u0 ^ (q + 1) := h1.trans hFu0
      _ = E * u0 ^ (q - 1) * u0 ^ 2 := by rw [mul_assoc E, h2]
  have hg_bd : |g| ≤ E * u0 ^ q := by
    rw [hg, abs_div, abs_of_pos hu0p, div_le_iff₀ hu0p]
    have h1 : |(F u0).im| ≤ ‖F u0‖ := Complex.abs_im_le_norm _
    have h2 : u0 ^ q * u0 = u0 ^ (q + 1) := by
      rw [← Real.rpow_add_one hu0p.ne']
    calc |(F u0).im| ≤ E * u0 ^ (q + 1) := h1.trans hFu0
      _ = E * u0 ^ q * u0 := by rw [mul_assoc E, h2]
  have hq2 : (2 : ℝ) - 1 ≤ q := by linarith
  have hq1 : (1 : ℝ) - 1 ≤ q := by linarith
  have hT2 := ((hW2.const_mul (-(a : ℂ))).mono_q hu0p hq2)
  have hT1 := ((hW1.const_mul (-(Complex.I * (g : ℂ)))).mono_q hu0p hq1)
  have hsum := (hF.add hT2).add hT1
  have hfun : modelRem u0 F G₂ G₁ = fun u => F u + (-(a : ℂ)) * G₂ u + (-(Complex.I * (g : ℂ))) * G₁ u := by
    funext u; unfold modelRem; rw [← ha, ← hg]; ring
  rw [hfun]
  refine hsum.mono_E ?_ hu0p
  have e2 : ‖-(a : ℂ)‖ * (2 ^ ((2 : ℝ) - 1) * B₂) * u0 ^ (((2 : ℝ) - 1) - q) ≤ E * (2 * B₂) := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have : ((2 : ℝ) - 1) - q = 1 - q := by ring
    rw [this]
    have h2 : (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by norm_num
    rw [h2]
    calc |a| * (2 * B₂) * u0 ^ (1 - q) ≤ (E * u0 ^ (q - 1)) * (2 * B₂) * u0 ^ (1 - q) := by
          gcongr
      _ = E * (2 * B₂) * (u0 ^ (q - 1) * u0 ^ (1 - q)) := by ring
      _ = _ := by rw [hpow2, mul_one]
  have e1 : ‖-(Complex.I * (g : ℂ))‖ * (2 ^ ((1 : ℝ) - 1) * B₁) * u0 ^ (((1 : ℝ) - 1) - q) ≤
      E * B₁ := by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have : ((1 : ℝ) - 1) - q = -q := by ring
    rw [this]
    have h2 : (2 : ℝ) ^ ((1 : ℝ) - 1) = 1 := by norm_num
    rw [h2]
    calc |g| * (1 * B₁) * u0 ^ (-q) ≤ (E * u0 ^ q) * (1 * B₁) * u0 ^ (-q) := by
          gcongr
      _ = E * B₁ * (u0 ^ q * u0 ^ (-q)) := by ring
      _ = _ := by rw [hpow1, mul_one]
  nlinarith only [e1, e2]

/-- info: 'FormalResearch.SignUncertainty.MidWJ.wj_ext_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wj_ext_mul

/-- info: 'FormalResearch.SignUncertainty.MidWJ.wj_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wj_model

end MidWJ
end FormalResearch.SignUncertainty
