module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowLaplace

/-! # A5 step (3.2b): chain rule for the variable-`τ` primitive along a curve

`hasDerivAt_pprim_curve`: for `x ↦ (V x, T x)` differentiable at `x`, `V x ≠ 0`, `0 < T x < 1`,
`d/dx P(V x, T x) = ∂_v P · V' + ∂_τ P · T'` (`∂_v P = windowPprimDv`).  This is `hasDerivAt_window_variable_pprim` with the two arguments depending on
a common parameter (the chart `x ↦ v = κ σ̂(x)`, `x ↦ τ_reg(a(x))`), so that the `P` term can be integrated by parts in the physical variable `x`.
The mixed increment is `O(|T y - T x| |V y - V x|)` by the Lipschitz property of `∂_v P` in `τ`.  Class: proved. -/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPprim

open UpperDesign FormalResearch.Special UpperA5WindowLaplace

theorem hasDerivAt_pprim_curve (h : E4cAll) {x V' T' : ℝ} {V T : ℝ → ℝ}
    (hV : HasDerivAt V V' x) (hT : HasDerivAt T T' x) (hv : V x ≠ 0) (hT0 : 0 < T x) (hT1 : T x < 1) :
    HasDerivAt (fun y => Pprim (V y) (T y))
      (windowPprimDv (V x) (T x) * V' + deriv (fun t => Pprim (V x) t) (T x) * T') x := by
  obtain ⟨C, _, hC⟩ := h
  have hpartial {t w : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hw : w ≠ 0) :
      HasDerivAt (fun z => Pprim z t) (windowPprimDv w t) w := (hC t ht0 ht1).2.2.2 w hw
  let a := T x / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hav : a < T x := by dsimp only [a]; linarith only [hT0]
  let B := |V x| + 1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨K, hK, hLip⟩ := pprim_partial_lip ha hB
  let R (y : ℝ) := (Pprim (V y) (T y) - Pprim (V y) (T x)) - (Pprim (V x) (T y) - Pprim (V x) (T x))
  have hR : HasDerivAt R 0 x := by
    apply HasDerivAt.of_isLittleO
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hη : 0 < ε / ((K + 1) * (|V'| + 1)) := by positivity
    have hnear : 0 < min (|V x| / 2) 1 := lt_min (div_pos (abs_pos.mpr hv) (by norm_num)) one_pos
    have hτrange : ∀ᶠ y in 𝓝 x, T y ∈ Ioo a 1 := hT.continuousAt (Ioo_mem_nhds hav hT1)
    have hτnear : ∀ᶠ y in 𝓝 x, |T y - T x| < ε / ((K + 1) * (|V'| + 1)) := by
      have h : ∀ᶠ y in 𝓝 x, T y ∈ Metric.ball (T x) (ε / ((K + 1) * (|V'| + 1))) :=
        hT.continuousAt (Metric.ball_mem_nhds (T x) hη)
      filter_upwards [h] with y hy
      simpa only [Metric.mem_ball, Real.dist_eq] using hy
    have hVlip : ∀ᶠ y in 𝓝 x, |V y - V x| ≤ (|V'| + 1) * |y - x| := by
      have h := (hasDerivAt_iff_isLittleO.mp hV).def (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [h] with y hy
      simp only [smul_eq_mul, Real.norm_eq_abs] at hy
      have : |V y - V x| ≤ |V y - V x - (y - x) * V'| + |(y - x) * V'| := by
        have := abs_add_le (V y - V x - (y - x) * V') ((y - x) * V')
        simpa using this
      rw [abs_mul] at this
      nlinarith only [this, hy, abs_nonneg (y - x), abs_nonneg V']
    have hVnear : ∀ᶠ y in 𝓝 x, |V y - V x| < min (|V x| / 2) 1 := by
      have h : ∀ᶠ y in 𝓝 x, V y ∈ Metric.ball (V x) (min (|V x| / 2) 1) :=
        hV.continuousAt (Metric.ball_mem_nhds _ hnear)
      filter_upwards [h] with y hy
      simpa only [Metric.mem_ball, Real.dist_eq] using hy
    filter_upwards [hτrange, hτnear, hVlip, hVnear] with y hyτ hyτ' hyV hyVn
    have htclose (t : ℝ) (ht : t ∈ uIcc (V x) (V y)) : |t - V x| ≤ |V y - V x| := by
      have hlo : V x - |V y - V x| ≤ t :=
        (le_min (by linarith only [abs_nonneg (V y - V x)]) (by linarith only [neg_abs_le (V y - V x)])).trans ht.1
      have hhi : t ≤ V x + |V y - V x| :=
        ht.2.trans (max_le (by linarith only [abs_nonneg (V y - V x)]) (by linarith only [le_abs_self (V y - V x)]))
      exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
    have htne (t : ℝ) (ht : t ∈ uIcc (V x) (V y)) : t ≠ 0 := by
      rintro rfl
      have hh := htclose 0 ht
      rw [zero_sub, abs_neg] at hh
      have := hyVn.trans_le (min_le_left _ _)
      linarith only [hh, this, abs_pos.mpr hv]
    have htB (t : ℝ) (ht : t ∈ uIcc (V x) (V y)) : |t| ≤ B := by
      have hb := hyVn.trans_le (min_le_right _ _)
      calc
        |t| = |(t - V x) + V x| := by rw [sub_add_cancel]
        _ ≤ |t - V x| + |V x| := abs_add_le _ _
        _ ≤ B := by dsimp only [B]; linarith only [htclose t ht, hb]
    have hh := (convex_uIcc (V x) (V y)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => Pprim z (T y) - Pprim z (T x))
      (f' := fun z => windowPprimDv z (T y) - windowPprimDv z (T x)) (C := K * |T y - T x|)
      (fun t ht => ((hpartial (ha.trans hyτ.1) hyτ.2.le (htne t ht)).sub
        (hpartial hT0 hT1.le (htne t ht))).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hLip t _ _ (htB t ht) hyτ.1.le hav.le)
      left_mem_uIcc right_mem_uIcc
    have hz : R x = 0 := by simp only [R, sub_self]
    rw [smul_zero, hz, sub_zero, sub_zero]
    have hRy : R y = (Pprim (V y) (T y) - Pprim (V y) (T x)) - (Pprim (V x) (T y) - Pprim (V x) (T x)) := rfl
    have hRy' : R y = (fun z => Pprim z (T y) - Pprim z (T x)) (V y) -
        (fun z => Pprim z (T y) - Pprim z (T x)) (V x) := by simp only [hRy]
    rw [hRy', Real.norm_eq_abs] at *
    have hnorm : ‖(fun z => Pprim z (T y) - Pprim z (T x)) (V y) - (fun z => Pprim z (T y) - Pprim z (T x)) (V x)‖ ≤
        K * |T y - T x| * ‖V y - V x‖ := hh
    rw [Real.norm_eq_abs] at hnorm
    have h1 := (lt_div_iff₀ (by positivity : 0 < (K + 1) * (|V'| + 1))).mp hyτ'
    calc _ ≤ K * |T y - T x| * |V y - V x| := hnorm
      _ ≤ K * |T y - T x| * ((|V'| + 1) * |y - x|) :=
          mul_le_mul_of_nonneg_left hyV (by positivity)
      _ ≤ ε * ‖y - x‖ := by
          rw [Real.norm_eq_abs]
          have h2 : K * |T y - T x| * (|V'| + 1) ≤ ε := by
            nlinarith only [h1, abs_nonneg (T y - T x), hK, abs_nonneg V']
          nlinarith only [mul_le_mul_of_nonneg_right h2 (abs_nonneg (y - x))]
  have hd1 : HasDerivAt (fun y => Pprim (V y) (T x)) (windowPprimDv (V x) (T x) * V') x :=
    (hpartial hT0 hT1.le hv).comp x hV
  have htbase := hasDerivAt_pprim (V x) (show -(2 / 3 : ℝ) < T x by linarith only [hT0])
  have hd2 : HasDerivAt (fun y => Pprim (V x) (T y)) (deriv (fun t => Pprim (V x) t) (T x) * T') x :=
    ((htbase.congr_deriv htbase.deriv.symm).comp x hT)
  have hd := ((hd1.add hd2).add hR).sub_const (Pprim (V x) (T x))
  convert hd using 1
  · funext y
    simp only [Pi.add_apply, Function.comp_apply, R]
    ring
  · ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPprim.hasDerivAt_pprim_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_pprim_curve

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPprim
