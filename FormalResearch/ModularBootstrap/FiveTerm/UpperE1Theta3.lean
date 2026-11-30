module

public import FormalResearch.ModularBootstrap.FiveTerm.OuterX

/-!
# FIVE-U package E1, a fourth derivative of `a_rest` and a third derivative of `θ_out` (input of `δφ_δ'''`)

`thetaOutT = ε + F_{a_rest}` (`thetaOutT_eq`) with `F` the boundary transform `bdryF`.  `aRest_deriv_data` stops at the
third derivative of `a_rest`; here the fourth is computed, so that `F_{d_2}' = F_{d_3}` (`hasDerivAt_bdryF_lin`) gives
`Θ''' = ε''' + F_{d_3}`, with `|Θ'''| ≤ C e^{-πτ/2}` on `τ ≥ 0` (`thetaOutT_data3`).

The ODE structure that makes this short: `T = tanh(π v_T)` satisfies `T' = π (1 - T²) v_D` with `v_D = √(2 - T²)/2`, hence
`v_D' = -(π/4) T (1 - T²)` is a polynomial in `T` (`vD2_eq'`), and `W = E/(1 - E)` satisfies `W' = -2π T W (1 + W)`.
Class: proved.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

lemma Tt_eq (t : ℝ) : Tt t = √2 * Real.sinh (π * t / 2) / √(Real.cosh (π * t)) := by
  unfold Tt vT
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.tanh_arsinh, one_add_two_sinh_sq]

/-- `v_D' = -(π/4) T (1 - T²)`. -/
lemma vD2_eq' (t : ℝ) : vD2 t = -(π / 4) * Tt t * (1 - Tt t ^ 2) := by
  have hc : 0 < Real.cosh (π * t) := Real.cosh_pos _
  have hr : 0 < √(Real.cosh (π * t)) := Real.sqrt_pos.mpr hc
  have hr2 : √(Real.cosh (π * t)) ^ 2 = Real.cosh (π * t) := Real.sq_sqrt hc.le
  set r := √(Real.cosh (π * t)) with hrdef
  set sh := Real.sinh (π * t / 2) with hsh
  set ch := Real.cosh (π * t / 2) with hch
  have h1 : 1 + (√2 * sh) ^ 2 = r ^ 2 := by rw [hr2]; exact one_add_two_sinh_sq t
  have h2 : ch ^ 2 = 1 + sh ^ 2 := by rw [hch, hsh]; nlinarith [Real.cosh_sq (π * t / 2)]
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : vD2 t = √2 * π * sh / (4 * r) - √2 * π * sh * ch ^ 2 / (2 * r ^ 3) := by
    unfold vD2
    rw [sinh_double]
    field_simp
    ring
  rw [e, Tt_eq]
  have hq : 1 - (√2 * sh / r) ^ 2 = 1 / r ^ 2 := by
    rw [div_pow, mul_pow, hs2]
    field_simp
    nlinarith only [h1, hs2]
  rw [hq]
  have : r ^ 2 - 2 * ch ^ 2 = -1 := by nlinarith only [h1, h2, hs2]
  rw [show √2 * π * sh / (4 * r) - √2 * π * sh * ch ^ 2 / (2 * r ^ 3) =
    (√2 * π * sh / (4 * r ^ 3)) * (r ^ 2 - 2 * ch ^ 2) by field_simp; ring, this]
  field_simp
  rw [hrdef, hsh]; ring


/-! ### Third derivatives of `T` and `W` -/

noncomputable def vD3 (t : ℝ) : ℝ := -(π / 4) * (1 - 3 * Tt t ^ 2) * Tp t

lemma hasDerivAt_vD2 (t : ℝ) : HasDerivAt vD2 (vD3 t) t := by
  have h : vD2 = fun t => -(π / 4) * (Tt t - Tt t ^ 3) := by
    funext u; rw [vD2_eq']; ring
  rw [h]
  have h1 := ((hasDerivAt_Tt t).sub ((hasDerivAt_Tt t).pow 3)).const_mul (-(π / 4))
  refine h1.congr_deriv ?_
  unfold vD3 Tp
  push_cast
  ring

lemma abs_vD3_le (t : ℝ) : |vD3 t| ≤ π ^ 2 / 2 := by
  have hpi := Real.pi_pos
  have hT := abs_Tt_le t
  have hTp := abs_Tp_le t
  have hq2 : Tt t ^ 2 ≤ 1 := by nlinarith only [abs_le.mp hT]
  have h1 : |1 - 3 * Tt t ^ 2| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith only [hq2, sq_nonneg (Tt t)]
  unfold vD3
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < π / 4)]
  have := mul_le_mul h1 hTp (abs_nonneg _) (by norm_num)
  nlinarith only [this, hpi]

noncomputable def Tppp (t : ℝ) : ℝ :=
  π * (-2 * (Tp t * Tp t + Tt t * Tpp t) * vD t - 2 * Tt t * Tp t * vD2 t - 2 * Tt t * Tp t * vD2 t +
    (1 - Tt t ^ 2) * vD3 t)

lemma hasDerivAt_Tpp (t : ℝ) : HasDerivAt Tpp (Tppp t) t := by
  have hT := hasDerivAt_Tt t
  have hTp := hasDerivAt_Tp t
  have hD := hasDerivAt_vD t
  have hD2 := hasDerivAt_vD2 t
  have hTpdef : Tp t = π * (1 - Tt t ^ 2) * vD t := rfl
  have h1 : HasDerivAt (fun u : ℝ => (-(2 * Tt u * Tp u)) * vD u)
      ((-(2 * (Tp t * Tp t + Tt t * Tpp t))) * vD t + (-(2 * Tt t * Tp t)) * vD2 t) t := by
    have h := (((hT.const_mul 2).mul hTp).neg).mul hD
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, Pi.mul_apply]
    rw [hTpdef]; ring
  have h2 : HasDerivAt (fun u : ℝ => (1 - Tt u ^ 2) * vD2 u)
      ((-(2 * Tt t * Tp t)) * vD2 t + (1 - Tt t ^ 2) * vD3 t) t := by
    have h := ((hT.pow 2).const_sub 1).mul hD2
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply]
    rw [hTpdef]; push_cast; ring
  have h := (h1.add h2).const_mul π
  unfold Tpp Tppp
  refine h.congr_deriv ?_
  ring

lemma abs_Tppp_le (t : ℝ) : |Tppp t| ≤ 13 * π ^ 3 := by
  have hpi := Real.pi_pos
  have hT := abs_Tt_le t
  have hTp := abs_Tp_le t
  have hTpp := abs_Tpp_le t
  have hv := abs_vD_le t
  have hv2 := abs_vD2_le t
  have hv3 := abs_vD3_le t
  have hq := abs_one_sub_Tt_sq_le t
  have p1 : |Tp t * Tp t| ≤ π * π := abs_mul_le' hTp hTp
  have p2 : |Tt t * Tpp t| ≤ 1 * (3 * π ^ 2) := abs_mul_le' hT hTpp
  have s1 : |Tp t * Tp t + Tt t * Tpp t| ≤ π * π + 1 * (3 * π ^ 2) := (abs_add_le _ _).trans (add_le_add p1 p2)
  have hA : |-2 * (Tp t * Tp t + Tt t * Tpp t) * vD t| ≤ 2 * (π * π + 1 * (3 * π ^ 2)) * 1 := by
    rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    exact mul_le_mul (mul_le_mul_of_nonneg_left s1 (by norm_num)) hv (abs_nonneg _) (by positivity)
  have hB : |2 * Tt t * Tp t * vD2 t| ≤ 2 * 1 * π * π := by
    rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 2)) hTp (abs_nonneg _)
      (by positivity)) hv2 (abs_nonneg _) (by positivity)
    linarith only [this]
  have hC : |(1 - Tt t ^ 2) * vD3 t| ≤ 1 * (π ^ 2 / 2) := abs_mul_le' hq hv3
  have hsum : |-2 * (Tp t * Tp t + Tt t * Tpp t) * vD t - 2 * Tt t * Tp t * vD2 t - 2 * Tt t * Tp t * vD2 t +
      (1 - Tt t ^ 2) * vD3 t| ≤ 2 * (π * π + 1 * (3 * π ^ 2)) * 1 + 2 * 1 * π * π + 2 * 1 * π * π +
        1 * (π ^ 2 / 2) := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hA hB)) hB)) hC)
  unfold Tppp
  rw [abs_mul, abs_of_pos hpi]
  calc π * |-2 * (Tp t * Tp t + Tt t * Tpp t) * vD t - 2 * Tt t * Tp t * vD2 t - 2 * Tt t * Tp t * vD2 t +
        (1 - Tt t ^ 2) * vD3 t| ≤ π * (2 * (π * π + 1 * (3 * π ^ 2)) * 1 + 2 * 1 * π * π + 2 * 1 * π * π +
        1 * (π ^ 2 / 2)) := mul_le_mul_of_nonneg_left hsum hpi.le
    _ ≤ 13 * π ^ 3 := by nlinarith only [hpi, pow_pos hpi 3]


lemma prod_le3 {x y z a b c : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) (hz : |z| ≤ c) : |x * y * z| ≤ a * b * c := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)) hz (abs_nonneg _)
    (mul_nonneg ((abs_nonneg _).trans hx) ((abs_nonneg _).trans hy))

noncomputable def K1w : ℝ := 2 * π * Bw
noncomputable def K2w : ℝ := 2 * π * (π * Bw + 2 * π * Bw ^ 2 + 2 * π * Bw * (1 / (1 - Estar)))

lemma K1w_pos : 0 < K1w := by unfold K1w; have := Bw_pos; have := Real.pi_pos; positivity
lemma K2w_pos : 0 < K2w := by
  unfold K2w
  have h1 := Bw_pos
  have h2 := W0_pos
  have h3 := Real.pi_pos
  generalize 1 / (1 - Estar) = w0 at h2 ⊢
  positivity

lemma abs_Wp_le' (t : ℝ) : |Wp t| ≤ K1w * Wt t := by
  have := abs_Wp_le t
  have e : 2 * π * (1 + 1 / (1 - Estar)) * Wt t = K1w * Wt t := by unfold K1w Bw; ring
  linarith only [this, e]

lemma abs_Wpp_le' (t : ℝ) : |Wpp t| ≤ K2w * Wt t := abs_Wpp_le t

noncomputable def Wppp (t : ℝ) : ℝ :=
  -(2 * π) * ((Tpp t * Wt t * (1 + Wt t) + Tp t * Wp t * (1 + Wt t) + Tp t * Wt t * Wp t) +
    (Tp t * Wp t * (1 + Wt t) + Tt t * Wpp t * (1 + Wt t) + Tt t * Wp t * Wp t) +
    (Tp t * Wt t * Wp t + Tt t * Wp t * Wp t + Tt t * Wt t * Wpp t))

lemma hasDerivAt_Wpp (t : ℝ) : HasDerivAt Wpp (Wppp t) t := by
  have hT := hasDerivAt_Tt t
  have hTp := hasDerivAt_Tp t
  have hW : HasDerivAt Wt (Wp t) t := hasDerivAt_Wt t
  have hWp := hasDerivAt_Wp t
  have hTpdef : Tp t = π * (1 - Tt t ^ 2) * vD t := rfl
  have hA := ((hTp.mul hW).mul (hW.const_add 1))
  have hB := ((hT.mul hWp).mul (hW.const_add 1))
  have hC := ((hT.mul hW).mul hWp)
  have h := ((hA.add hB).add hC).const_mul (-(2 * π))
  unfold Wpp Wppp
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [hTpdef]
  unfold Wp
  ring

lemma abs_Wppp_le (t : ℝ) :
    |Wppp t| ≤ 2 * π * (3 * π ^ 2 * Bw + π * K1w * Bw + π * K1w * (1 / (1 - Estar)) + π * K1w * Bw + K2w * Bw +
      K1w ^ 2 * (1 / (1 - Estar)) + π * K1w * (1 / (1 - Estar)) + K1w ^ 2 * (1 / (1 - Estar)) +
      K2w * (1 / (1 - Estar))) * Wt t := by
  have hpi := Real.pi_pos
  have hw := Wt_pos t
  have hW0 := Wt_le_W0 t
  have hBp := Bw_pos
  have hB : |1 + Wt t| ≤ Bw := by rw [abs_of_pos (by linarith)]; unfold Bw; linarith
  have hWabs : |Wt t| ≤ Wt t := (abs_of_pos hw).le
  have hT := abs_Tt_le t
  have hTp := abs_Tp_le t
  have hTpp := abs_Tpp_le t
  have hk1 := abs_Wp_le' t
  have hk2 := abs_Wpp_le' t
  have hK1 := K1w_pos
  have hK2 := K2w_pos
  have t1 := prod_le3 hTpp hWabs hB
  have t2 := prod_le3 hTp hk1 hB
  have t3 := prod_le3 hTp hWabs hk1
  have t4 := prod_le3 hT hk2 hB
  have t5 := prod_le3 hT hk1 hk1
  have t6 := prod_le3 hT hWabs hk2
  have hW2 : Wt t * Wt t ≤ (1 / (1 - Estar)) * Wt t := mul_le_mul_of_nonneg_right hW0 hw.le
  have m3' := mul_le_mul_of_nonneg_left hW2 (by positivity : 0 ≤ π * K1w)
  have m5 := mul_le_mul_of_nonneg_left hW2 (by positivity : 0 ≤ K1w ^ 2)
  have m6 := mul_le_mul_of_nonneg_left hW2 hK2.le
  have hsum := (abs_add_three (Tpp t * Wt t * (1 + Wt t) + Tp t * Wp t * (1 + Wt t) + Tp t * Wt t * Wp t)
      (Tp t * Wp t * (1 + Wt t) + Tt t * Wpp t * (1 + Wt t) + Tt t * Wp t * Wp t)
      (Tp t * Wt t * Wp t + Tt t * Wp t * Wp t + Tt t * Wt t * Wpp t))
  have g1 := abs_add_three (Tpp t * Wt t * (1 + Wt t)) (Tp t * Wp t * (1 + Wt t)) (Tp t * Wt t * Wp t)
  have g2 := abs_add_three (Tp t * Wp t * (1 + Wt t)) (Tt t * Wpp t * (1 + Wt t)) (Tt t * Wp t * Wp t)
  have g3 := abs_add_three (Tp t * Wt t * Wp t) (Tt t * Wp t * Wp t) (Tt t * Wt t * Wpp t)
  unfold Wppp
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * π)]
  have hfin : |(Tpp t * Wt t * (1 + Wt t) + Tp t * Wp t * (1 + Wt t) + Tp t * Wt t * Wp t) +
      (Tp t * Wp t * (1 + Wt t) + Tt t * Wpp t * (1 + Wt t) + Tt t * Wp t * Wp t) +
      (Tp t * Wt t * Wp t + Tt t * Wp t * Wp t + Tt t * Wt t * Wpp t)| ≤
      (3 * π ^ 2 * Bw + π * K1w * Bw + π * K1w * (1 / (1 - Estar)) + π * K1w * Bw + K2w * Bw +
      K1w ^ 2 * (1 / (1 - Estar)) + π * K1w * (1 / (1 - Estar)) + K1w ^ 2 * (1 / (1 - Estar)) +
      K2w * (1 / (1 - Estar))) * Wt t := by
    nlinarith only [hsum, g1, g2, g3, t1, t2, t3, t4, t5, t6, m3', m5, m6]
  exact mul_le_mul_of_nonneg_left hfin (by positivity) |>.trans (le_of_eq (by ring))


noncomputable def K3w : ℝ :=
  2 * π * (3 * π ^ 2 * Bw + π * K1w * Bw + π * K1w * (1 / (1 - Estar)) + π * K1w * Bw + K2w * Bw +
    K1w ^ 2 * (1 / (1 - Estar)) + π * K1w * (1 / (1 - Estar)) + K1w ^ 2 * (1 / (1 - Estar)) +
    K2w * (1 / (1 - Estar)))

lemma abs_Wppp_le' (t : ℝ) : |Wppp t| ≤ K3w * Wt t := abs_Wppp_le t

lemma K3w_pos : 0 < K3w := by
  unfold K3w
  have h1 := Bw_pos
  have h2 := W0_pos
  have h3 := Real.pi_pos
  have h4 := K1w_pos
  have h5 := K2w_pos
  generalize 1 / (1 - Estar) = w0 at h2 ⊢
  positivity

/-- The fourth derivative of `2 log Λ`. -/
noncomputable def m4 (t : ℝ) : ℝ :=
  4 * π * (Tppp t * Wt t + 3 * (Tpp t * Wp t) + 3 * (Tp t * Wpp t) + Tt t * Wppp t)

lemma hasDerivAt_m3 (t : ℝ) : HasDerivAt m3 (m4 t) t := by
  have hT := hasDerivAt_Tt t
  have hTp := hasDerivAt_Tp t
  have hTpp := hasDerivAt_Tpp t
  have hW : HasDerivAt Wt (Wp t) t := hasDerivAt_Wt t
  have hWp := hasDerivAt_Wp t
  have hWpp := hasDerivAt_Wpp t
  have h := ((((hTpp.mul hW).add (hTp.mul hWp)).add ((hTp.mul hWp).add (hT.mul hWpp)))).const_mul (4 * π)
  unfold m3 m4
  have hTpdef : π * (1 - Tt t ^ 2) * vD t = Tp t := rfl
  refine h.congr_deriv ?_
  rw [hTpdef]
  ring


noncomputable def K4w : ℝ := 4 * π * (13 * π ^ 3 + 3 * (3 * π ^ 2 * K1w) + 3 * (π * K2w) + K3w)

lemma abs_m4_le (t : ℝ) :
    |m4 t| ≤ K4w * (1 / (1 - Estar)) * Real.exp (-((π / 2) * |t|)) := by
  have hpi := Real.pi_pos
  have hw := Wt_pos t
  have hWe := (Wt_le t).trans (mul_le_mul_of_nonneg_left (exp_neg_two_pi_le t) W0_pos.le)
  have hT := abs_Tt_le t
  have hTp := abs_Tp_le t
  have hTpp := abs_Tpp_le t
  have hk1 := abs_Wp_le' t
  have hk2 := abs_Wpp_le' t
  have hk3 := abs_Wppp_le' t
  have hWabs : |Wt t| ≤ Wt t := (abs_of_pos hw).le
  have a1 : |Tppp t * Wt t| ≤ 13 * π ^ 3 * Wt t := by
    have := abs_mul_le' (abs_Tppp_le t) hWabs; exact this
  have a2 : |3 * (Tpp t * Wp t)| ≤ 3 * (3 * π ^ 2 * (K1w * Wt t)) := by
    rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]
    exact mul_le_mul_of_nonneg_left (abs_mul_le' hTpp hk1) (by norm_num)
  have a3 : |3 * (Tp t * Wpp t)| ≤ 3 * (π * (K2w * Wt t)) := by
    rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]
    exact mul_le_mul_of_nonneg_left (abs_mul_le' hTp hk2) (by norm_num)
  have a4 : |Tt t * Wppp t| ≤ 1 * (K3w * Wt t) := abs_mul_le' hT hk3
  have hsum : |Tppp t * Wt t + 3 * (Tpp t * Wp t) + 3 * (Tp t * Wpp t) + Tt t * Wppp t| ≤
      13 * π ^ 3 * Wt t + 3 * (3 * π ^ 2 * (K1w * Wt t)) + 3 * (π * (K2w * Wt t)) + 1 * (K3w * Wt t) :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3)) a4)
  unfold m4
  rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * π)]
  have hK4 : 4 * π * (13 * π ^ 3 * Wt t + 3 * (3 * π ^ 2 * (K1w * Wt t)) + 3 * (π * (K2w * Wt t)) + 1 * (K3w * Wt t)) =
      K4w * Wt t := by unfold K4w; ring
  have hK40 : 0 ≤ K4w := by
    unfold K4w; have := K1w_pos; have := K2w_pos; have := K3w_pos; positivity
  calc 4 * π * |Tppp t * Wt t + 3 * (Tpp t * Wp t) + 3 * (Tp t * Wpp t) + Tt t * Wppp t|
      ≤ 4 * π * (13 * π ^ 3 * Wt t + 3 * (3 * π ^ 2 * (K1w * Wt t)) + 3 * (π * (K2w * Wt t)) + 1 * (K3w * Wt t)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = K4w * Wt t := hK4
    _ ≤ K4w * (1 / (1 - Estar) * Real.exp (-((π / 2) * |t|))) := mul_le_mul_of_nonneg_left hWe hK40
    _ = _ := by ring

/-! ### The fourth derivative of the `cosh` part and of `e₂` -/

noncomputable def lc4 (k t : ℝ) : ℝ := -2 * (π / k) ^ 4 * ((1 - Real.tanh (π * t / k) ^ 2) * (1 - 3 * Real.tanh (π * t / k) ^ 2))

lemma hasDerivAt_lc3 (k t : ℝ) : HasDerivAt (lc3 k) (lc4 k t) t := by
  have h : lc3 k = fun t => -2 * (π / k) ^ 3 * (Real.tanh (π * t / k) - Real.tanh (π * t / k) ^ 3) := by
    funext u; unfold lc3; ring
  rw [h]
  have h1 := ((hasDerivAt_tanh_arg k t).sub ((hasDerivAt_tanh_arg k t).pow 3)).const_mul (-2 * (π / k) ^ 3)
  refine h1.congr_deriv ?_
  unfold lc4
  push_cast
  ring

lemma abs_lc4_le {k : ℝ} (hk : 0 < k) (hk4 : k ≤ 4) (t : ℝ) :
    |lc4 k t| ≤ 2 * (π / k) ^ 4 * (4 * (2 * Real.exp (-((π / 2) * |t|)))) := by
  unfold lc4
  have hpi := Real.pi_pos
  have h0 : 0 ≤ 1 - Real.tanh (π * t / k) ^ 2 := by linarith [Real.tanh_sq_lt_one (π * t / k)]
  have h1 := (one_sub_tanh_sq_le (π * t / k)).trans
    (mul_le_mul_of_nonneg_left (exp_two_abs_le hk hk4 t) (by norm_num : (0 : ℝ) ≤ 4))
  have h2 : |1 - 3 * Real.tanh (π * t / k) ^ 2| ≤ 2 := by
    have := Real.tanh_sq_lt_one (π * t / k)
    have := sq_nonneg (Real.tanh (π * t / k))
    rw [abs_le]; constructor <;> nlinarith only [‹Real.tanh (π * t / k) ^ 2 < 1›, ‹0 ≤ Real.tanh (π * t / k) ^ 2›]
  have hE := Real.exp_pos (-((π / 2) * |t|))
  rw [abs_mul (-2 * (π / k) ^ 4), abs_mul (1 - Real.tanh (π * t / k) ^ 2), abs_of_nonneg h0,
    show |(-2 : ℝ) * (π / k) ^ 4| = 2 * (π / k) ^ 4 by
    rw [abs_mul, abs_pow, abs_of_pos (by positivity : 0 < π / k)]; norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  linarith only [this]

noncomputable def ac4 (t : ℝ) : ℝ := (5 / 2) * lc4 4 t + (3 / 4) * lc4 2 t - (1 / 2) * lc4 1 t

lemma hasDerivAt_ac3 (t : ℝ) : HasDerivAt ac3 (ac4 t) t := by
  have h := (((hasDerivAt_lc3 4 t).const_mul (5 / 2)).add ((hasDerivAt_lc3 2 t).const_mul (3 / 4))).sub
    ((hasDerivAt_lc3 1 t).const_mul (1 / 2))
  unfold ac3 ac4
  exact h

lemma abs_ac4_le (t : ℝ) : |ac4 t| ≤ (5 / 2 * (2 * (π / 4) ^ 4 * (4 * 2)) + 3 / 4 * (2 * (π / 2) ^ 4 * (4 * 2)) +
    1 / 2 * (2 * (π / 1) ^ 4 * (4 * 2))) * Real.exp (-((π / 2) * |t|)) := by
  have hpi := Real.pi_pos
  have hE := Real.exp_pos (-((π / 2) * |t|))
  have a := abs_lc4_le (k := 4) (by norm_num) (by norm_num) t
  have b := abs_lc4_le (k := 2) (by norm_num) (by norm_num) t
  have c := abs_lc4_le (k := 1) (by norm_num) (by norm_num) t
  unfold ac4
  have h1 := abs_sub ((5 / 2) * lc4 4 t + (3 / 4) * lc4 2 t) ((1 / 2) * lc4 1 t)
  have h2 := abs_add_le ((5 / 2) * lc4 4 t) ((3 / 4) * lc4 2 t)
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1 h2
  nlinarith only [h1, h2, a, b, c, hE]


/-- `∂_τ(-(sinh(πτ/k)(π/k))/cosh²(πτ/k)) = -(π/k)²(1 - sinh²)/cosh³`. -/
noncomputable def spd (k τ : ℝ) : ℝ :=
  -(π / k) * (π / k) * (1 - Real.sinh (π * τ / k) ^ 2) / Real.cosh (π * τ / k) ^ 3

lemma hasDerivAt_sp {k : ℝ} (hk0 : k ≠ 0) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => -(Real.sinh (π * τ / k) * (π / k)) / Real.cosh (π * τ / k) ^ 2) (spd k τ) τ := by
  have hc := Real.cosh_pos (π * τ / k)
  have hN : HasDerivAt (fun τ : ℝ => -(Real.sinh (π * τ / k) * (π / k)))
      (-(Real.cosh (π * τ / k) * (π / k) * (π / k))) τ := ((hasDerivAt_sinh_arg k τ).mul_const (π / k)).neg
  have hD : HasDerivAt (fun τ : ℝ => Real.cosh (π * τ / k) ^ 2)
      (2 * Real.cosh (π * τ / k) * (Real.sinh (π * τ / k) * (π / k))) τ := by
    simpa using (hasDerivAt_cosh_arg k τ).fun_pow 2
  have h := hN.div hD (by positivity)
  unfold spd
  refine h.congr_deriv ?_
  have hsq : Real.cosh (π * τ / k) ^ 2 = 1 + Real.sinh (π * τ / k) ^ 2 := by
    nlinarith [Real.cosh_sq (π * τ / k)]
  field_simp
  rw [hsq]
  ring

noncomputable def e3 (τ : ℝ) : ℝ := (π / 4) * spd 1 τ - (5 * π / 8) * spd 2 τ

lemma hasDerivAt_e2 (τ : ℝ) : HasDerivAt e2 (e3 τ) τ := by
  have h := ((hasDerivAt_sp (by norm_num : (1 : ℝ) ≠ 0) τ).const_mul (π / 4)).sub ((hasDerivAt_sp (by norm_num : (2 : ℝ) ≠ 0) τ).const_mul (5 * π / 8))
  unfold e2 e3
  exact h

lemma abs_spd_le {k : ℝ} (hk : 0 < k) (hk2 : k ≤ 2) (τ : ℝ) :
    |spd k τ| ≤ (π / k) * (π / k) * (2 * Real.exp (-((π / 2) * |τ|))) := by
  have hpi := Real.pi_pos
  have hc := Real.cosh_pos (π * τ / k)
  have hsq : Real.cosh (π * τ / k) ^ 2 = 1 + Real.sinh (π * τ / k) ^ 2 := by
    nlinarith [Real.cosh_sq (π * τ / k)]
  have h1 : |1 - Real.sinh (π * τ / k) ^ 2| ≤ Real.cosh (π * τ / k) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith only [hsq, sq_nonneg (Real.sinh (π * τ / k))]
  have h2 : 1 / Real.cosh (π * τ / k) ≤ 2 * Real.exp (-((π / 2) * |τ|)) := by
    have := sech_le (π / k) τ (by positivity)
    have e : π / k * τ = π * τ / k := by ring
    rw [e] at this
    refine this.trans ?_
    have : Real.exp (-(π / k * |τ|)) ≤ Real.exp (-((π / 2) * |τ|)) := by
      apply Real.exp_le_exp.mpr
      have : π / 2 ≤ π / k := div_le_div_of_nonneg_left hpi.le hk hk2
      nlinarith [abs_nonneg τ]
    linarith
  unfold spd
  rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < π / k),
    abs_of_pos (by positivity : 0 < Real.cosh (π * τ / k) ^ 3)]
  have h3 : |1 - Real.sinh (π * τ / k) ^ 2| / Real.cosh (π * τ / k) ^ 3 ≤ 1 / Real.cosh (π * τ / k) := by
    rw [div_le_div_iff₀ (by positivity) hc]
    have : Real.cosh (π * τ / k) ^ 3 = Real.cosh (π * τ / k) ^ 2 * Real.cosh (π * τ / k) := by ring
    rw [one_mul, this]
    exact mul_le_mul_of_nonneg_right h1 hc.le
  have e : π / k * (π / k) * |1 - Real.sinh (π * τ / k) ^ 2| / Real.cosh (π * τ / k) ^ 3 =
      π / k * (π / k) * (|1 - Real.sinh (π * τ / k) ^ 2| / Real.cosh (π * τ / k) ^ 3) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity)

lemma abs_e3_le (τ : ℝ) :
    |e3 τ| ≤ ((π / 4) * ((π / 1) * (π / 1) * 2) + (5 * π / 8) * ((π / 2) * (π / 2) * 2)) * Real.exp (-((π / 2) * |τ|)) := by
  have hpi := Real.pi_pos
  have hE := Real.exp_pos (-((π / 2) * |τ|))
  have a := abs_spd_le (k := 1) (by norm_num) (by norm_num) τ
  have b := abs_spd_le (k := 2) (by norm_num) (by norm_num) τ
  unfold e3
  have := abs_sub ((π / 4) * spd 1 τ) ((5 * π / 8) * spd 2 τ)
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < π / 4), abs_of_pos (by positivity : 0 < 5 * π / 8)] at this
  nlinarith only [this, a, b, hE, hpi]


/-- **Three derivatives of `θ_out` in the strip variable, with decay**: there are `Θ₁, Θ₂, Θ₃` with
`Θ_j = Θ_{j-1}'` (`Θ_0 = thetaOutT`) and `|Θ_j(τ)| ≤ C e^{-πτ/2}` for `τ ≥ 0`, `j = 1, 2, 3`.  Class: proved. -/
theorem thetaOutT_data3 : ∃ C : ℝ, 0 < C ∧ ∃ Θ1 Θ2 Θ3 : ℝ → ℝ,
    (∀ τ, HasDerivAt thetaOutT (Θ1 τ) τ) ∧ (∀ τ, HasDerivAt Θ1 (Θ2 τ) τ) ∧ (∀ τ, HasDerivAt Θ2 (Θ3 τ) τ) ∧
    ∀ τ : ℝ, 0 ≤ τ → |Θ1 τ| ≤ C * Real.exp (-((π / 2) * τ)) ∧ |Θ2 τ| ≤ C * Real.exp (-((π / 2) * τ)) ∧
      |Θ3 τ| ≤ C * Real.exp (-((π / 2) * τ)) := by
  have hpi := Real.pi_pos
  obtain ⟨C0, hC0pos, hC0⟩ := StripBdry.abs_bdryF_decay_half
  set d1 : ℝ → ℝ := fun t => ac1 t + m1 t with hd1def
  set d2 : ℝ → ℝ := fun t => ac2 t + m2 t with hd2def
  set d3 : ℝ → ℝ := fun t => ac3 t + m3 t with hd3def
  set d4 : ℝ → ℝ := fun t => ac4 t + m4 t with hd4def
  have h1 : ∀ t, HasDerivAt aRest (d1 t) t := hasDerivAt_aRest'
  have h2 : ∀ t, HasDerivAt d1 (d2 t) t := fun t => (hasDerivAt_ac1 t).add (hasDerivAt_m1 t)
  have h3 : ∀ t, HasDerivAt d2 (d3 t) t := fun t => (hasDerivAt_ac2 t).add (hasDerivAt_m2 t)
  have h4 : ∀ t, HasDerivAt d3 (d4 t) t := fun t => (hasDerivAt_ac3 t).add (hasDerivAt_m3 t)
  obtain ⟨A, hA0, hA⟩ := abs_ac23_le
  set Ee : ℝ → ℝ := fun t => Real.exp (-((π / 2) * |t|)) with hEe
  have hE0 : ∀ t, 0 < Ee t := fun t => Real.exp_pos _
  have hE1 : ∀ t, Ee t ≤ 1 := fun t => by
    show Real.exp _ ≤ 1
    rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr; nlinarith [abs_nonneg t]
  have hw0 := W0_pos
  -- bounds on d1..d4
  set B1 : ℝ := (5 / 2) * (π / 4) + (3 / 4) * (π / 2) + (1 / 2) * (π / 1) + 4 * π * (1 / (1 - Estar)) with hB1
  have hd1b : ∀ t, |d1 t| ≤ B1 := fun t => (abs_add_le _ _).trans (add_le_add (abs_ac1_le t) (abs_m1_le t))
  set A2 : ℝ := A + 4 * π * (π + 2 * π * Bw) * (1 / (1 - Estar)) with hA2
  set A3 : ℝ := A + 4 * π * (3 * π ^ 2 + 2 * (π * (2 * π * Bw)) +
      2 * π * (π * Bw + 2 * π * Bw ^ 2 + 2 * π * Bw * (1 / (1 - Estar)))) * (1 / (1 - Estar)) with hA3
  set A4 : ℝ := (5 / 2 * (2 * (π / 4) ^ 4 * (4 * 2)) + 3 / 4 * (2 * (π / 2) ^ 4 * (4 * 2)) +
      1 / 2 * (2 * (π / 1) ^ 4 * (4 * 2))) + K4w * (1 / (1 - Estar)) with hA4
  have hd2b : ∀ t, |d2 t| ≤ A2 * Ee t := fun t => by
    refine (abs_add_le _ _).trans ?_
    have := (hA t).1
    have h := abs_m2_le t
    show |ac2 t| + |m2 t| ≤ _
    simp only [hA2, hEe]; nlinarith only [this, h]
  have hd3b : ∀ t, |d3 t| ≤ A3 * Ee t := fun t => by
    refine (abs_add_le _ _).trans ?_
    have := (hA t).2
    have h := abs_m3_le t
    show |ac3 t| + |m3 t| ≤ _
    simp only [hA3, hEe]; nlinarith only [this, h]
  have hd4b : ∀ t, |d4 t| ≤ A4 * Ee t := fun t => by
    refine (abs_add_le _ _).trans ?_
    have := abs_ac4_le t
    have h := abs_m4_le t
    show |ac4 t| + |m4 t| ≤ _
    simp only [hA4, hEe]; nlinarith only [this, h]
  have hA2n : 0 ≤ A2 := by
    by_contra hcon
    push Not at hcon
    nlinarith only [hd2b 0, hE0 0, abs_nonneg (d2 0), mul_neg_of_neg_of_pos hcon (hE0 0)]
  have hd2c : ∀ t, |d2 t| ≤ A2 := fun t => (hd2b t).trans (by nlinarith only [hE1 t, hE0 t, hA2n])
  have hd3c : ∀ t, |d3 t| ≤ A3 := fun t => (hd3b t).trans (by
    have : 0 ≤ A3 := by
      have := (abs_nonneg (d3 0)).trans (hd3b 0)
      nlinarith only [this, hE0 0]
    nlinarith only [hE1 t, hE0 t, this])
  have hF1 : ∀ τ, HasDerivAt (bdryF aRest) (bdryF d1 τ) τ :=
    fun τ => StripBdry.hasDerivAt_bdryF_lin h1 h2 hd1b hd2c τ
  have hF2 : ∀ τ, HasDerivAt (bdryF d1) (bdryF d2 τ) τ :=
    fun τ => StripBdry.hasDerivAt_bdryF_lin h2 h3 hd2c hd3c τ
  have hd4c : ∀ t, |d4 t| ≤ A4 := fun t => (hd4b t).trans (by
    have : 0 ≤ A4 := by
      have := (abs_nonneg (d4 0)).trans (hd4b 0)
      nlinarith only [this, hE0 0]
    nlinarith only [hE1 t, hE0 t, this])
  have hF3 : ∀ τ, HasDerivAt (bdryF d2) (bdryF d3 τ) τ :=
    fun τ => StripBdry.hasDerivAt_bdryF_lin h3 h4 hd3c hd4c τ
  have hfun : thetaOutT = fun τ => epsT τ + bdryF aRest τ := by
    funext τ; rw [thetaOutT_eq]; unfold epsT; ring
  have hth : ∀ τ, HasDerivAt thetaOutT (e1 τ + bdryF d1 τ) τ := by
    intro τ; rw [hfun]; exact (hasDerivAt_epsT τ).add (hF1 τ)
  have hth2 : ∀ τ, HasDerivAt (fun τ => e1 τ + bdryF d1 τ) (e2 τ + bdryF d2 τ) τ :=
    fun τ => (hasDerivAt_e1 τ).add (hF2 τ)
  have hth3 : ∀ τ, HasDerivAt (fun τ => e2 τ + bdryF d2 τ) (e3 τ + bdryF d3 τ) τ :=
    fun τ => (hasDerivAt_e2 τ).add (hF3 τ)
  have conv : ∀ {A' : ℝ} {g' : ℝ → ℝ}, (∀ t, |g' t| ≤ A' * Ee t) →
      ∀ t, |g' t| ≤ A' * Real.exp (-(π / 2) * |t|) := fun {A'} {g'} h t => by
    have := h t; simp only [hEe] at this; rw [neg_mul]; exact this
  have b1 : ∀ τ : ℝ, 0 ≤ τ → |bdryF d1 τ| ≤ C0 * (A2 + B1) * Real.exp (-((π / 2) * τ)) := by
    intro τ hτ
    have := hC0 h2 (conv hd2b) hd1b τ hτ
    rwa [neg_mul] at this
  have b2 : ∀ τ : ℝ, 0 ≤ τ → |bdryF d2 τ| ≤ C0 * (A3 + A2) * Real.exp (-((π / 2) * τ)) := by
    intro τ hτ
    have := hC0 h3 (conv hd3b) hd2c τ hτ
    rwa [neg_mul] at this
  have b3 : ∀ τ : ℝ, 0 ≤ τ → |bdryF d3 τ| ≤ C0 * (A4 + A3) * Real.exp (-((π / 2) * τ)) := by
    intro τ hτ
    have := hC0 h4 (conv hd4b) hd3c τ hτ
    rwa [neg_mul] at this
  set K : ℝ := (π / 2 + 5 * π / 4) + C0 * (A2 + B1) + ((π ^ 2 / 2 + 5 * π ^ 2 / 8) + C0 * (A3 + A2)) +
    (((π / 4) * ((π / 1) * (π / 1) * 2) + (5 * π / 8) * ((π / 2) * (π / 2) * 2)) + C0 * (A4 + A3)) + 1 with hK
  have hKpos : 0 < K := by
    have hB1' : 0 ≤ B1 := (abs_nonneg _).trans (hd1b 0)
    have hA3' : 0 ≤ A3 := (abs_nonneg _).trans (hd3c 0)
    have hA4' : 0 ≤ A4 := (abs_nonneg _).trans (hd4c 0)
    rw [hK]; positivity
  refine ⟨K, hKpos, fun τ => e1 τ + bdryF d1 τ, fun τ => e2 τ + bdryF d2 τ, fun τ => e3 τ + bdryF d3 τ,
    hth, hth2, hth3, fun τ hτ => ?_⟩
  have hE := Real.exp_pos (-((π / 2) * τ))
  have hτabs : |τ| = τ := abs_of_nonneg hτ
  have ea := abs_e1_e2_le τ
  have e3b := abs_e3_le τ
  rw [hτabs] at ea e3b
  have hB1' : 0 ≤ B1 := (abs_nonneg _).trans (hd1b 0)
  have hA3' : 0 ≤ A3 := (abs_nonneg _).trans (hd3c 0)
  have hA4' : 0 ≤ A4 := (abs_nonneg _).trans (hd4c 0)
  have hA2' : 0 ≤ A2 := hA2n
  have c1 := b1 τ hτ
  have c2 := b2 τ hτ
  have c3 := b3 τ hτ
  refine ⟨?_, ?_, ?_⟩
  · refine (abs_add_le _ _).trans ?_
    nlinarith only [hK, ea.1, c1, hE, mul_nonneg (mul_nonneg hC0pos.le (add_nonneg hA3' hA2')) hE.le,
      mul_nonneg (mul_nonneg hC0pos.le (add_nonneg hA4' hA3')) hE.le,
      mul_nonneg (by positivity : (0:ℝ) ≤ π ^ 2 / 2 + 5 * π ^ 2 / 8) hE.le,
      mul_nonneg (by positivity : (0:ℝ) ≤ (π / 4) * ((π / 1) * (π / 1) * 2) + (5 * π / 8) * ((π / 2) * (π / 2) * 2)) hE.le]
  · refine (abs_add_le _ _).trans ?_
    nlinarith only [hK, ea.2, c2, hE, mul_nonneg (mul_nonneg hC0pos.le (add_nonneg hA2' hB1')) hE.le,
      mul_nonneg (mul_nonneg hC0pos.le (add_nonneg hA4' hA3')) hE.le,
      mul_nonneg (by positivity : (0:ℝ) ≤ π / 2 + 5 * π / 4) hE.le,
      mul_nonneg (by positivity : (0:ℝ) ≤ (π / 4) * ((π / 1) * (π / 1) * 2) + (5 * π / 8) * ((π / 2) * (π / 2) * 2)) hE.le]
  · refine (abs_add_le _ _).trans ?_
    nlinarith only [hK, e3b, c3, hE, mul_nonneg (mul_nonneg hC0pos.le (add_nonneg hA2' hB1')) hE.le,
      mul_nonneg (mul_nonneg hC0pos.le (add_nonneg hA3' hA2')) hE.le,
      mul_nonneg (by positivity : (0:ℝ) ≤ π / 2 + 5 * π / 4) hE.le,
      mul_nonneg (by positivity : (0:ℝ) ≤ π ^ 2 / 2 + 5 * π ^ 2 / 8) hE.le]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.thetaOutT_data3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thetaOutT_data3

end FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
