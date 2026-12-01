/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacBId3
public import FormalResearch.SignUncertainty.FctWarpMacIdTheta0
public import FormalResearch.SignUncertainty.BinetSmall

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: the vacuum factors on `[τ_a/2, ∞)`

* `nratio_lip`: `‖ζ‖ ≤ 1/2` and `|‖1 + ζ(x)‖/‖1 + ζ(y)‖ - 1| ≤ C c^{-1/3} |x - y|` for `x, y ≥ τ_a/2`;
* `delta_curv_small`: `|Δ_curv(t)| ≤ C/c` for `t ≥ τ_a/2`;
* `binet_re_small`: `|Re B_c(is)| ≤ (1 + 8 s)/c`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

lemma nratio_lip {τa : ℝ} (hτa : 0 < τa) :
    ∃ Cz c₀ : ℝ, 0 ≤ Cz ∧ 1 ≤ c₀ ∧ ∀ {c L1 x y : ℝ}, c₀ ≤ c → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
      τa / 2 ≤ x → τa / 2 ≤ y →
      (‖zetaM c L1 x‖ ≤ 1 / 2 ∧ ‖zetaM c L1 y‖ ≤ 1 / 2) ∧
      |‖1 + zetaM c L1 x‖ / ‖1 + zetaM c L1 y‖ - 1| ≤ Cz * c ^ (-(1 / 3 : ℝ)) * |x - y| := by
  obtain ⟨K, hK0, hK⟩ := farAmp_pkM_bounds 1
  have ht0 : 0 < τa / 2 := by positivity
  set r : ℝ := min (τa / 2) 1 with hr
  have hr0 : 0 < r := lt_min ht0 one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hK00 := hK0 0
  have hK10 := hK0 1
  obtain ⟨M, -, hM⟩ := FctSym.exists_rpow_neg_le (p := (1 / 3 : ℝ)) (η := 1 / (6 * (K 0 + 1))) (by norm_num)
    (by positivity)
  refine ⟨6 * K 1 / r, max M 1, by positivity, le_max_right _ _, ?_⟩
  intro c L1 x y hc hL1 hx hy
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc1]
  set a : ℝ := c ^ (-(1 / 12 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hc0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have ha2 : (a ^ 2)⁻¹ = c ^ (1 / 6 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg hc0.le]
    norm_num
  obtain ⟨hcd, hb⟩ := hK ha0 ha1
  set g : ℝ → ℂ := fun t => FctPhiKill.phiKill a ((t : ℂ) * Complex.I) / (uctM t : ℂ) with hg
  have hζ : ∀ t, zetaM c L1 t = -((L1 : ℂ) * g t) := fun t => rfl
  have hcc : c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 6 : ℝ) = c ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hc0]; norm_num
  have hedge : ∀ t : ℝ, τa / 2 ≤ t → (edgeW t)⁻¹ ≤ r⁻¹ := by
    intro t ht
    have htp : 0 < t := lt_of_lt_of_le ht0 ht
    have h1 : r ≤ edgeW t := edgeW_ge_r hr1 (by rw [abs_of_pos htp]; exact (min_le_left _ _).trans ht)
    exact inv_anti₀ hr0 h1
  have hg0 : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ K 0 * c ^ (1 / 6 : ℝ) := by
    intro t ht
    have := (hb 0 (by norm_num) t ht)
    simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at this
    rw [← ha2]; exact this
  have hg1 : ∀ t : ℝ, τa / 2 ≤ t → ‖iteratedDeriv 1 g t‖ ≤ K 1 * c ^ (1 / 6 : ℝ) / r := by
    intro t ht
    have htp : 0 < t := lt_of_lt_of_le ht0 ht
    have h := hb 1 le_rfl t htp
    simp only [Nat.cast_one, zpow_neg, zpow_one] at h
    rw [ha2] at h
    refine h.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hedge t ht) (mul_nonneg hK10 (Real.rpow_nonneg hc0.le (1 / 6 : ℝ)))
  have hder : ∀ t : ℝ, 0 < t → HasDerivAt g (iteratedDeriv 1 g t) t := by
    intro t ht
    have := (hcd.contDiffAt (isOpen_Ioi.mem_nhds (show t ∈ Ioi (0 : ℝ) from ht))).differentiableAt (by norm_num)
    rw [iteratedDeriv_one]; exact this.hasDerivAt
  have hζ0 : ∀ t : ℝ, 0 < t → ‖zetaM c L1 t‖ ≤ 3 * K 0 * c ^ (-(1 / 3 : ℝ)) := by
    intro t ht
    rw [hζ, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |L1| * ‖g t‖ ≤ (3 * c ^ (-(1 / 2 : ℝ))) * (K 0 * c ^ (1 / 6 : ℝ)) :=
          mul_le_mul hL1 (hg0 t ht) (norm_nonneg _) (by positivity)
      _ = 3 * K 0 * c ^ (-(1 / 3 : ℝ)) := by rw [← hcc]; ring
  have hcM : c ^ (-(1 / 3 : ℝ)) ≤ 1 / (6 * (K 0 + 1)) := hM c ((le_max_left _ _).trans hc)
  have hsm : 3 * K 0 * c ^ (-(1 / 3 : ℝ)) ≤ 1 / 2 := by
    calc 3 * K 0 * c ^ (-(1 / 3 : ℝ)) ≤ 3 * K 0 * (1 / (6 * (K 0 + 1))) :=
          mul_le_mul_of_nonneg_left hcM (by positivity)
      _ ≤ 1 / 2 := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hK00]
  have hx0 : 0 < x := lt_of_lt_of_le ht0 hx
  have hy0 : 0 < y := lt_of_lt_of_le ht0 hy
  refine ⟨⟨(hζ0 x hx0).trans hsm, (hζ0 y hy0).trans hsm⟩, ?_⟩
  -- the mean value bound for `ζ`
  have hmem : ∀ t : ℝ, t ∈ Icc (min x y) (max x y) → τa / 2 ≤ t := fun t ht => (le_min hx hy).trans ht.1
  have hzd : ∀ t ∈ Icc (min x y) (max x y), HasDerivWithinAt (fun t => zetaM c L1 t)
      (-((L1 : ℂ) * iteratedDeriv 1 g t)) (Icc (min x y) (max x y)) t := by
    intro t ht
    have := ((hder t (lt_of_lt_of_le ht0 (hmem t ht))).const_mul (L1 : ℂ)).neg
    exact (show HasDerivAt (fun t => zetaM c L1 t) _ t from this).hasDerivWithinAt
  have hzb : ∀ t ∈ Icc (min x y) (max x y), ‖-((L1 : ℂ) * iteratedDeriv 1 g t)‖ ≤
      3 * K 1 * c ^ (-(1 / 3 : ℝ)) / r := by
    intro t ht
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |L1| * ‖iteratedDeriv 1 g t‖ ≤ (3 * c ^ (-(1 / 2 : ℝ))) * (K 1 * c ^ (1 / 6 : ℝ) / r) :=
          mul_le_mul hL1 (hg1 t (hmem t ht)) (norm_nonneg _) (by positivity)
      _ = 3 * K 1 * c ^ (-(1 / 3 : ℝ)) / r := by rw [← hcc]; ring
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => zetaM c L1 t)
    (f' := fun t => -((L1 : ℂ) * iteratedDeriv 1 g t)) hzd hzb (convex_Icc (min x y) (max x y))
    (show y ∈ Icc (min x y) (max x y) from ⟨min_le_right _ _, le_max_right _ _⟩)
    (show x ∈ Icc (min x y) (max x y) from ⟨min_le_left _ _, le_max_left _ _⟩)
  have hNy : 1 / 2 ≤ ‖1 + zetaM c L1 y‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖zetaM c L1 y‖ ≤ ‖1 + zetaM c L1 y‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-zetaM c L1 y)
      rw [norm_neg, sub_neg_eq_add] at this; exact this
    have h2 := (hζ0 y hy0).trans hsm
    simp only [norm_one] at h1
    linarith only [h1, hζ0 y hy0, hsm]
  have hNd : |‖1 + zetaM c L1 x‖ - ‖1 + zetaM c L1 y‖| ≤ ‖zetaM c L1 x - zetaM c L1 y‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    simp
  rw [Real.norm_eq_abs] at hlip
  have hmain : |‖1 + zetaM c L1 x‖ / ‖1 + zetaM c L1 y‖ - 1| ≤
      2 * (3 * K 1 * c ^ (-(1 / 3 : ℝ)) / r * |x - y|) := by
    have e : ‖1 + zetaM c L1 x‖ / ‖1 + zetaM c L1 y‖ - 1 =
        (‖1 + zetaM c L1 x‖ - ‖1 + zetaM c L1 y‖) / ‖1 + zetaM c L1 y‖ := by
      field_simp
    have hNy0 : 0 < ‖1 + zetaM c L1 y‖ := lt_of_lt_of_le (by norm_num) hNy
    rw [e, abs_div, abs_of_pos hNy0, div_le_iff₀ hNy0]
    have h3 : 3 * K 1 * c ^ (-(1 / 3 : ℝ)) / r * |x - y| ≥ 0 := by positivity
    calc |‖1 + zetaM c L1 x‖ - ‖1 + zetaM c L1 y‖| ≤ 3 * K 1 * c ^ (-(1 / 3 : ℝ)) / r * |x - y| :=
          hNd.trans hlip
      _ ≤ 2 * (3 * K 1 * c ^ (-(1 / 3 : ℝ)) / r * |x - y|) * ‖1 + zetaM c L1 y‖ := by
          nlinarith only [h3, hNy]
  refine hmain.trans (le_of_eq ?_)
  ring

lemma delta_curv_small {τa : ℝ} (hτa : 0 < τa) {K4 : ℝ} (hK4 : 1 ≤ K4) :
    ∃ Kd : ℝ, 0 ≤ Kd ∧ ∀ {c α t : ℝ}, 0 < c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → τa / 2 ≤ t →
      |stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ))))) t| ≤ Kd / c := by
  obtain ⟨M, hM0, hM⟩ := thetaD0_sharp
  have ht0 : 0 < τa / 2 := by positivity
  have hm0 := uctM_pos ht0
  have hK40 : 0 ≤ K4 := by linarith only [hK4]
  refine ⟨(1 + K4) * (M 2 * (1 / (τa / 2) ^ 3 + 1 / (τa / 2)) + M 1 / ((τa / 2) * uctM (τa / 2))) / 2,
    by have := hM0 1; have := hM0 2; positivity, ?_⟩
  intro c α t hc hτD hK4τ hα ht
  have htp : 0 < t := lt_of_lt_of_le ht0 ht
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc _
  have hτ₁1 : τ₁ ≤ 1 := by
    have := (fct_comp_D_part1 StripKernelChoice.star).choose_spec.2.1
    linarith only [hτD, this, show (1 / 20 : ℝ) ≤ 1 by norm_num]
  have hτ2 : τ₁ ^ 2 ≤ 1 := pow_le_one₀ hτ₁0.le hτ₁1
  have h1 := hM hK4 hc hτD hK4τ hα 1 t htp
  have h2 := hM hK4 hc hτD hK4τ hα 2 t htp
  set θ := fctThetaD (v0 StripKernelChoice.star K4 τ₁) with hθ
  have hMp : t / (1 + t ^ 2) ≤ uctMderiv t := by
    rw [FctSym.uctMderiv_eq_mPrime htp, ← deriv_uctM_eq htp]; exact deriv_uctM_ge htp
  have hMp0 : 0 < uctMderiv t := uctMderiv_pos htp
  have hMm : uctM (τa / 2) ≤ uctM t := uctM_strictMonoOn.monotoneOn ht0 htp ht
  have hMt : 0 < uctM t := uctM_pos htp
  have hK1 : 0 ≤ 1 + K4 := by linarith only [hK40]
  have key : (1 + t ^ 2) / t ^ 3 ≤ 1 / (τa / 2) ^ 3 + 1 / (τa / 2) := by
    have e : (1 + t ^ 2) / t ^ 3 = 1 / t ^ 3 + 1 / t := by field_simp
    rw [e]
    have a1 : 1 / t ^ 3 ≤ 1 / (τa / 2) ^ 3 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ht0.le ht 3)
    have a2 : 1 / t ≤ 1 / (τa / 2) := one_div_le_one_div_of_le ht0 ht
    linarith only [a1, a2]
  have h2' : |iteratedDeriv 2 θ t| ≤ (1 + K4) * M 2 * ((t ^ 2)⁻¹) := by
    refine h2.trans ?_
    have := hM0 2
    have e : M 2 * (1 + K4) * τ₁ ^ 2 * (t ^ 2)⁻¹ = (1 + K4) * M 2 * (τ₁ ^ 2 * (t ^ 2)⁻¹) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc τ₁ ^ 2 * (t ^ 2)⁻¹ ≤ 1 * (t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hτ2 (by positivity)
      _ = _ := one_mul _
  have hA : |iteratedDeriv 2 θ t / uctMderiv t| ≤ (1 + K4) * (M 2 * (1 / (τa / 2) ^ 3 + 1 / (τa / 2))) := by
    have := hM0 2
    rw [abs_div, abs_of_pos hMp0]
    calc |iteratedDeriv 2 θ t| / uctMderiv t ≤ |iteratedDeriv 2 θ t| / (t / (1 + t ^ 2)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hMp
      _ ≤ ((1 + K4) * M 2 * ((t ^ 2)⁻¹)) / (t / (1 + t ^ 2)) :=
          div_le_div_of_nonneg_right h2' (by positivity)
      _ = (1 + K4) * M 2 * ((1 + t ^ 2) / t ^ 3) := by field_simp
      _ ≤ (1 + K4) * M 2 * (1 / (τa / 2) ^ 3 + 1 / (τa / 2)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = _ := by ring
  have hB : |deriv θ t / uctM t| ≤ (1 + K4) * (M 1 / ((τa / 2) * uctM (τa / 2))) := by
    have := hM0 1
    rw [← iteratedDeriv_one, abs_div, abs_of_pos hMt]
    have h1' : |iteratedDeriv 1 θ t| ≤ (1 + K4) * M 1 * (τ₁ ^ 2 * (t ^ 1)⁻¹) := by
      refine h1.trans (le_of_eq ?_); ring
    have h1'' : |iteratedDeriv 1 θ t| ≤ (1 + K4) * M 1 * (1 / (τa / 2)) := by
      refine h1'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc τ₁ ^ 2 * (t ^ 1) ⁻¹ ≤ 1 * (1 / (τa / 2)) := by
            rw [pow_one]
            exact mul_le_mul hτ2 (by rw [one_div]; exact inv_anti₀ ht0 ht) (by positivity) zero_le_one
        _ = _ := one_mul _
    calc |iteratedDeriv 1 θ t| / uctM t ≤ |iteratedDeriv 1 θ t| / uctM (τa / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hm0 hMm
      _ ≤ ((1 + K4) * M 1 * (1 / (τa / 2))) / uctM (τa / 2) := div_le_div_of_nonneg_right h1'' hm0.le
      _ = _ := by field_simp
  unfold stripDeltaCurv
  have hAB := abs_sub (iteratedDeriv 2 θ t / uctMderiv t) (deriv θ t / uctM t)
  have e : 1 / (2 * c) * (iteratedDeriv 2 θ t / uctMderiv t - deriv θ t / uctM t) =
      (iteratedDeriv 2 θ t / uctMderiv t - deriv θ t / uctM t) / (2 * c) := by ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * c), div_le_div_iff₀ (by positivity) hc]
  have hfin : |iteratedDeriv 2 θ t / uctMderiv t - deriv θ t / uctM t| ≤
      (1 + K4) * (M 2 * (1 / (τa / 2) ^ 3 + 1 / (τa / 2)) + M 1 / ((τa / 2) * uctM (τa / 2))) := by
    nlinarith only [hAB, hA, hB]
  nlinarith only [mul_le_mul_of_nonneg_right hfin hc.le]

/-- `|Re B_c(is)| ≤ (1 + 8 s)/c` for `c ≥ 1`. -/
lemma binet_re_small {c s : ℝ} (hc : 1 ≤ c) (hs : 0 ≤ s) :
    |(binetDiff c (Complex.I * (s : ℂ))).re| ≤ (1 + 8 * s) / c := by
  have hc0 : 0 < c := by linarith only [hc]
  have h := BinetDecay.binetDiff_small hc0 s
  set B := binetDiff c (Complex.I * (s : ℂ)) with hB
  set Z : ℂ := Complex.I * (s : ℂ) / (12 * (c : ℂ) * (1 - Complex.I * (s : ℂ))) with hZ
  have hZn : ‖Z‖ ≤ 1 / (12 * c) := by
    have h12 : ‖(12 * (c : ℂ))‖ = 12 * c := by
      have : (12 * (c : ℂ)) = ((12 * c : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hZ, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
      h12]
    have hn : s ≤ ‖1 - Complex.I * (s : ℂ)‖ := by
      have := Complex.abs_im_le_norm (1 - Complex.I * (s : ℂ))
      simpa [abs_of_nonneg hs] using this
    rcases hs.eq_or_lt with h0 | h0
    · rw [← h0]; simp; positivity
    · have hn0 : 0 < ‖1 - Complex.I * (s : ℂ)‖ := lt_of_lt_of_le h0 hn
      rw [div_le_div_iff₀ (mul_pos (by positivity) hn0) (by positivity)]
      nlinarith only [hn, hc0, h0, mul_pos hc0 h0]
  have h1 : |(B - Z).re| ≤ 8 * |s| / c ^ 3 := (Complex.abs_re_le_norm _).trans h
  have h2 : |Z.re| ≤ 1 / (12 * c) := (Complex.abs_re_le_norm _).trans hZn
  have e : B.re = (B - Z).re + Z.re := by simp
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hs] at h1
  have h3 : 8 * s / c ^ 3 ≤ 8 * s / c := by
    apply div_le_div_of_nonneg_left (by positivity) hc0
    nlinarith only [hc, hc0, mul_pos hc0 hc0]
  have h4 : 1 / (12 * c) ≤ 1 / c := by
    apply one_div_le_one_div_of_le hc0; linarith only [hc0]
  calc _ ≤ 8 * s / c ^ 3 + 1 / (12 * c) := add_le_add h1 h2
    _ ≤ 8 * s / c + 1 / c := add_le_add h3 h4
    _ = _ := by ring

end FormalResearch.SignUncertainty
