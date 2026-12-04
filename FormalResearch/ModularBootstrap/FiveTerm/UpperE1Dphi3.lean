module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Theta3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Dphi
public import FormalResearch.ModularBootstrap.FiveTerm.OuterDphi

/-!
# FIVE-U package E1, the third derivative of `δφ_δ` (input of the `M_c'''` clause, Lemma C11 (1))

`δφ_δ(x) = Φ(τ(x))`, `Φ = -θ_out + g_{1-δ}` (`dphi_eq`).  With `Θ'''` of `UpperE1Theta3` and the explicit `g''' `
(`g_a(τ) = G_a(tanh(πτ/4))`, every derivative of `g_a` carries a factor `t_1 = (π/4)(1 - tanh²) ≲ e^{-πτ/2}`) and
`τ''' = 4π² sinh(πx)(cosh²πx + 1)/D(x)^5`, the chain rule gives
`|δφ_δ'''(x)| ≤ C min(r,1)^{-5/2} e^{-πx}`, uniformly in `δ ∈ [0,1]`, `r = x - ξ_*`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- `τ'''(x) = 4π² sinh(πx)(cosh²(πx) + 1)/D(x)⁵`. -/
noncomputable def txxx (x : ℝ) : ℝ :=
  4 * π ^ 2 * Real.sinh (π * x) * (Real.cosh (π * x) ^ 2 + 1) / Dx x ^ 5

lemma hasDerivAt_txx {x : ℝ} (hx : xiStar < x) : HasDerivAt txx (txxx x) x := by
  have hD := Dx_pos hx
  have hpi := Real.pi_pos
  have hc : HasDerivAt (fun x : ℝ => Real.cosh (π * x)) (Real.sinh (π * x) * π) x := by
    simpa using hasDerivAt_cosh_arg 1 x
  have hN : HasDerivAt (fun x : ℝ => -(2 * π * Real.cosh (π * x))) (-(2 * π * (Real.sinh (π * x) * π))) x :=
    (hc.const_mul (2 * π)).neg
  have hD3 : HasDerivAt (fun x : ℝ => Dx x ^ 3)
      (3 * Dx x ^ 2 * (π * Real.cosh (π * x) * Real.sinh (π * x) / Dx x)) x := by
    simpa using (hasDerivAt_Dx hx).fun_pow 3
  have h := hN.div hD3 (by positivity)
  unfold txx txxx
  refine h.congr_deriv ?_
  have hD2 : Dx x ^ 2 = Real.cosh (π * x) ^ 2 - 2 := by
    unfold Dx; exact Real.sq_sqrt (by have := Dx_sq hx; unfold Dx at this; nlinarith [Real.cosh_sq (π * x), one_lt_sinh_of_gt hx])
  field_simp
  rw [hD2]
  ring


noncomputable def KC : ℝ := 4 * π ^ 2 * S1c * (C1c ^ 2 + 1) / Dlow ^ 5 + 12 * π ^ 2 / kc ^ 5

lemma KC_pos : 0 < KC := by
  unfold KC
  have := Dlow_pos; have := kc_pos; have := one_lt_S1c; have : 0 < C1c := Real.cosh_pos _
  have := Real.pi_pos
  positivity

lemma txxx_nonneg {x : ℝ} (hx : xiStar < x) : 0 ≤ txxx x := by
  unfold txxx
  have := one_lt_sinh_of_gt hx; have := Dx_pos hx; have := Real.pi_pos
  positivity

lemma abs_txxx_le {x : ℝ} (hx : xiStar < x) :
    |txxx x| ≤ KC / (min (x - xiStar) 1 * (min (x - xiStar) 1 * √(min (x - xiStar) 1))) := by
  have hr0 : 0 < x - xiStar := sub_pos.mpr hx
  have hs1 : 1 < Real.sinh (π * x) := one_lt_sinh_of_gt hx
  have hD := Dx_pos hx
  have hc : 0 < Real.cosh (π * x) := Real.cosh_pos _
  have hpi := Real.pi_pos
  have hKC := KC_pos
  rw [abs_of_nonneg (txxx_nonneg hx)]
  unfold txxx
  by_cases hr : x - xiStar ≤ 1
  · rw [min_eq_left hr]
    have hlow := Dx_ge hx
    have hS := sinh_le_S1 hr
    have hC := cosh_le_C1 hx hr
    have hsq : 0 < √(x - xiStar) := Real.sqrt_pos.mpr hr0
    have hDl := Dlow_pos
    have h5 : (Dlow * √(x - xiStar)) ^ 5 = Dlow ^ 5 * ((x - xiStar) * ((x - xiStar) * √(x - xiStar))) := by
      have : √(x - xiStar) ^ 5 = (x - xiStar) * ((x - xiStar) * √(x - xiStar)) := by
        have h2 : √(x - xiStar) ^ 2 = x - xiStar := Real.sq_sqrt hr0.le
        calc √(x - xiStar) ^ 5 = √(x - xiStar) ^ 2 * √(x - xiStar) ^ 2 * √(x - xiStar) := by ring
          _ = _ := by rw [h2]; ring
      rw [mul_pow, this]
    have h1 : 4 * π ^ 2 * Real.sinh (π * x) * (Real.cosh (π * x) ^ 2 + 1) / Dx x ^ 5 ≤
        4 * π ^ 2 * S1c * (C1c ^ 2 + 1) / (Dlow * √(x - xiStar)) ^ 5 := by
      have hC1 : 0 < C1c := Real.cosh_pos _
      have hS1 := one_lt_S1c
      apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ (by positivity) hlow 5)
      have hc2 : Real.cosh (π * x) ^ 2 ≤ C1c ^ 2 := pow_le_pow_left₀ hc.le hC 2
      have := mul_le_mul hS (by linarith : Real.cosh (π * x) ^ 2 + 1 ≤ C1c ^ 2 + 1) (by positivity) (by linarith)
      nlinarith only [this, sq_nonneg π]
    refine h1.trans ?_
    rw [h5]
    unfold KC
    rw [show 4 * π ^ 2 * S1c * (C1c ^ 2 + 1) / (Dlow ^ 5 * ((x - xiStar) * ((x - xiStar) * √(x - xiStar)))) =
      (4 * π ^ 2 * S1c * (C1c ^ 2 + 1) / Dlow ^ 5) / ((x - xiStar) * ((x - xiStar) * √(x - xiStar))) by
        field_simp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ 12 * π ^ 2 / kc ^ 5 := by have := kc_pos; positivity
    linarith
  · push Not at hr
    rw [min_eq_right hr.le, Real.sqrt_one, mul_one, mul_one, div_one]
    have hlarge := Dx_ge_large hx hr.le
    have hk := kc_pos
    have hc2 : Real.cosh (π * x) ^ 2 + 1 ≤ 3 * Real.sinh (π * x) ^ 2 := by
      have : Real.cosh (π * x) ^ 2 = Real.sinh (π * x) ^ 2 + 1 := by nlinarith [Real.cosh_sq (π * x)]
      nlinarith
    have h1 : 4 * π ^ 2 * Real.sinh (π * x) * (Real.cosh (π * x) ^ 2 + 1) / Dx x ^ 5 ≤ 12 * π ^ 2 / kc ^ 5 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (kc * Real.sinh (π * x)) ^ 5 ≤ Dx x ^ 5 := pow_le_pow_left₀ (by positivity) hlarge 5
      have h4 : 4 * π ^ 2 * Real.sinh (π * x) * (Real.cosh (π * x) ^ 2 + 1) ≤
          12 * π ^ 2 * Real.sinh (π * x) ^ 3 := by
        have := mul_le_mul_of_nonneg_left hc2 (by positivity : 0 ≤ 4 * π ^ 2 * Real.sinh (π * x))
        nlinarith only [this]
      have h5 : Real.sinh (π * x) ^ 3 ≤ Real.sinh (π * x) ^ 5 := by
        have : 1 ≤ Real.sinh (π * x) ^ 2 := by nlinarith
        nlinarith [pow_pos (by linarith : (0 : ℝ) < Real.sinh (π * x)) 3]
      calc 4 * π ^ 2 * Real.sinh (π * x) * (Real.cosh (π * x) ^ 2 + 1) * kc ^ 5
          ≤ 12 * π ^ 2 * Real.sinh (π * x) ^ 3 * kc ^ 5 := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ ≤ 12 * π ^ 2 * Real.sinh (π * x) ^ 5 * kc ^ 5 := by
            have : 0 ≤ 12 * π ^ 2 * kc ^ 5 := by positivity
            nlinarith only [h5, this]
        _ = 12 * π ^ 2 * (kc * Real.sinh (π * x)) ^ 5 := by ring
        _ ≤ 12 * π ^ 2 * Dx x ^ 5 := mul_le_mul_of_nonneg_left h3 (by positivity)
    unfold KC
    have : 0 ≤ 4 * π ^ 2 * S1c * (C1c ^ 2 + 1) / Dlow ^ 5 := by
      have := Dlow_pos; have := one_lt_S1c; have : 0 < C1c := Real.cosh_pos _; positivity
    linarith


/-! ### The arctan part: `g_a(τ) = G_a(tanh(πτ/4))` and its third derivative -/

noncomputable def psiT (s : ℝ) : ℝ := (π / 4) * (1 - s ^ 2)
noncomputable def G1f (a s : ℝ) : ℝ := (1 / 2) * (a / (1 + (a * s) ^ 2) - 1 / (1 + s ^ 2))
noncomputable def G2f (a s : ℝ) : ℝ :=
  (1 / 2) * (-(2 * a ^ 3 * s / (1 + (a * s) ^ 2) ^ 2) + 2 * s / (1 + s ^ 2) ^ 2)
noncomputable def G3f (a s : ℝ) : ℝ :=
  (1 / 2) * (-(2 * a ^ 3 / (1 + (a * s) ^ 2) ^ 2) + 8 * a ^ 5 * s ^ 2 / (1 + (a * s) ^ 2) ^ 3 +
    2 / (1 + s ^ 2) ^ 2 - 8 * s ^ 2 / (1 + s ^ 2) ^ 3)

lemma hasDerivAt_G1f (a s : ℝ) : HasDerivAt (G1f a) (G2f a s) s := by
  have hD : HasDerivAt (fun w : ℝ => 1 + (a * w) ^ 2) (2 * a ^ 2 * s) s := by
    have h := (((hasDerivAt_id s).const_mul a).pow 2).const_add 1
    refine h.congr_deriv ?_
    simp; ring
  have hE : HasDerivAt (fun w : ℝ => 1 + w ^ 2) (2 * s) s := by
    have h := ((hasDerivAt_id s).pow 2).const_add 1
    refine h.congr_deriv ?_
    simp
  have hpa : 0 < 1 + (a * s) ^ 2 := by positivity
  have hpe : 0 < 1 + s ^ 2 := by positivity
  have h1 := (hasDerivAt_const s a).div hD hpa.ne'
  have h2 := (hasDerivAt_const s (1 : ℝ)).div hE hpe.ne'
  have h := (h1.sub h2).const_mul (1 / 2)
  unfold G1f G2f
  refine h.congr_deriv ?_
  field_simp
  ring


lemma hasDerivAt_G2f (a s : ℝ) : HasDerivAt (G2f a) (G3f a s) s := by
  have hD : HasDerivAt (fun w : ℝ => 1 + (a * w) ^ 2) (2 * a ^ 2 * s) s := by
    have h := (((hasDerivAt_id s).const_mul a).pow 2).const_add 1
    refine h.congr_deriv ?_
    simp; ring
  have hE : HasDerivAt (fun w : ℝ => 1 + w ^ 2) (2 * s) s := by
    have h := ((hasDerivAt_id s).pow 2).const_add 1
    refine h.congr_deriv ?_
    simp
  have hD2 : HasDerivAt (fun w : ℝ => (1 + (a * w) ^ 2) ^ 2) (2 * (1 + (a * s) ^ 2) * (2 * a ^ 2 * s)) s := by
    simpa using hD.fun_pow 2
  have hE2 : HasDerivAt (fun w : ℝ => (1 + w ^ 2) ^ 2) (2 * (1 + s ^ 2) * (2 * s)) s := by
    simpa using hE.fun_pow 2
  have hpa : 0 < (1 + (a * s) ^ 2) ^ 2 := by positivity
  have hpe : 0 < (1 + s ^ 2) ^ 2 := by positivity
  have hn1 : HasDerivAt (fun w : ℝ => 2 * a ^ 3 * w) (2 * a ^ 3) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * a ^ 3)
  have hn2 : HasDerivAt (fun w : ℝ => 2 * w) 2 s := by
    simpa using (hasDerivAt_id s).const_mul 2
  have h1 := hn1.div hD2 hpa.ne'
  have h2 := hn2.div hE2 hpe.ne'
  have h := (h1.neg.add h2).const_mul (1 / 2)
  unfold G2f G3f
  refine h.congr_deriv ?_
  have hA : (1 + (a * s) ^ 2) ≠ 0 := by positivity
  have hB : (1 + s ^ 2) ≠ 0 := by positivity
  field_simp
  ring

lemma hasDerivAt_psiT (s : ℝ) : HasDerivAt psiT (-(π / 2) * s) s := by
  have h := (((hasDerivAt_id s).pow 2).const_sub 1).const_mul (π / 4)
  unfold psiT
  refine h.congr_deriv ?_
  simp; ring


noncomputable def H2f (a s : ℝ) : ℝ :=
  G2f a s * psiT s * psiT s + G1f a s * (-(π / 2) * s) * psiT s

noncomputable def H2d (a s : ℝ) : ℝ :=
  G3f a s * psiT s ^ 2 + 3 * G2f a s * psiT s * (-(π / 2) * s) + G1f a s * (-(π / 2)) * psiT s +
    G1f a s * (-(π / 2) * s) ^ 2

/-- The third derivative of `g_a(τ) = ½(arctan(a tanh(πτ/4)) - arctan tanh(πτ/4))`. -/
noncomputable def g3 (a τ : ℝ) : ℝ := H2d a (tt τ) * psiT (tt τ)

lemma g2_eq_H2f (a τ : ℝ) : g2 a τ = H2f a (tt τ) := by
  unfold g2 H2f G1f G2f psiT t2 t1 dd ee
  have hA : (1 + (a * tt τ) ^ 2) ≠ 0 := by positivity
  have hB : (1 + tt τ ^ 2) ≠ 0 := by positivity
  field_simp
  ring

lemma hasDerivAt_H2f (a s : ℝ) : HasDerivAt (H2f a) (H2d a s) s := by
  have hid : HasDerivAt (fun w : ℝ => -(π / 2) * w) (-(π / 2)) s := by
    simpa using (hasDerivAt_id s).const_mul (-(π / 2))
  have hp := hasDerivAt_psiT s
  have h := (((hasDerivAt_G2f a s).mul hp).mul hp).add (((hasDerivAt_G1f a s).mul hid).mul hp)
  have hfun : H2f a = G2f a * psiT * psiT + (G1f a * (fun w : ℝ => -(π / 2) * w)) * psiT := by
    funext w; simp [H2f]
  rw [hfun]
  unfold H2d
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

lemma hasDerivAt_g2 (a τ : ℝ) : HasDerivAt (g2 a) (g3 a τ) τ := by
  have hfun : g2 a = fun τ => H2f a (tt τ) := funext (g2_eq_H2f a)
  rw [hfun]
  have h := (hasDerivAt_H2f a (tt τ)).scomp τ (hasDerivAt_tt τ)
  unfold g3
  refine h.congr_deriv ?_
  simp only [smul_eq_mul]
  unfold psiT t1
  ring


lemma G_bounds {a s : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |G1f a s| ≤ 1 ∧ |G2f a s| ≤ 2 ∧ |G3f a s| ≤ 10 := by
  have hD1 : 1 ≤ 1 + (a * s) ^ 2 := by nlinarith [sq_nonneg (a * s)]
  have hE1 : 1 ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg s]
  have hD : ∀ k : ℕ, 1 ≤ (1 + (a * s) ^ 2) ^ k := fun k => one_le_pow₀ hD1
  have hE : ∀ k : ℕ, 1 ≤ (1 + s ^ 2) ^ k := fun k => one_le_pow₀ hE1
  have has : a * s ≤ 1 := by nlinarith
  have has0 : 0 ≤ a * s := mul_nonneg ha0 hs0
  have c1 : |a / (1 + (a * s) ^ 2)| ≤ 1 := by
    have := abs_div_le_self (n := a) hD1
    rw [abs_of_nonneg ha0] at this; linarith
  have c2 : |1 / (1 + s ^ 2)| ≤ 1 := by
    have := abs_div_le_self (n := (1 : ℝ)) hE1
    simpa using this
  have n1 : |2 * a ^ 3 * s| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have : a ^ 3 * s ≤ 1 := by
      have h3 : a ^ 3 ≤ 1 := pow_le_one₀ ha0 ha1
      nlinarith [pow_nonneg ha0 3]
    linarith
  have n2 : |2 * s| ≤ 2 := by rw [abs_of_nonneg (by positivity)]; linarith
  have n3 : |2 * a ^ 3| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]; have := pow_le_one₀ ha0 ha1 (n := 3); linarith
  have n4 : |8 * a ^ 5 * s ^ 2| ≤ 8 := by
    rw [abs_of_nonneg (by positivity)]
    have h5 : a ^ 5 ≤ 1 := pow_le_one₀ ha0 ha1
    have h6 : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [pow_nonneg ha0 5, sq_nonneg s]
  have n5 : |(2 : ℝ)| ≤ 2 := by norm_num
  have n6 : |8 * s ^ 2| ≤ 8 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have q1 := abs_div_le_self (n := 2 * a ^ 3 * s) (hD 2)
  have q2 := abs_div_le_self (n := 2 * s) (hE 2)
  have q3 := abs_div_le_self (n := 2 * a ^ 3) (hD 2)
  have q4 := abs_div_le_self (n := 8 * a ^ 5 * s ^ 2) (hD 3)
  have q5 := abs_div_le_self (n := (2 : ℝ)) (hE 2)
  have q6 := abs_div_le_self (n := 8 * s ^ 2) (hE 3)
  refine ⟨?_, ?_, ?_⟩
  · unfold G1f
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_sub (a / (1 + (a * s) ^ 2)) (1 / (1 + s ^ 2))
    nlinarith only [this, c1, c2]
  · unfold G2f
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_add_le (-(2 * a ^ 3 * s / (1 + (a * s) ^ 2) ^ 2)) (2 * s / (1 + s ^ 2) ^ 2)
    rw [abs_neg] at this
    nlinarith only [this, q1, q2, n1, n2]
  · unfold G3f
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have s1 := abs_sub (-(2 * a ^ 3 / (1 + (a * s) ^ 2) ^ 2) + 8 * a ^ 5 * s ^ 2 / (1 + (a * s) ^ 2) ^ 3 +
      2 / (1 + s ^ 2) ^ 2) (8 * s ^ 2 / (1 + s ^ 2) ^ 3)
    have s2 := abs_add_le (-(2 * a ^ 3 / (1 + (a * s) ^ 2) ^ 2) + 8 * a ^ 5 * s ^ 2 / (1 + (a * s) ^ 2) ^ 3)
      (2 / (1 + s ^ 2) ^ 2)
    have s3 := abs_add_le (-(2 * a ^ 3 / (1 + (a * s) ^ 2) ^ 2)) (8 * a ^ 5 * s ^ 2 / (1 + (a * s) ^ 2) ^ 3)
    rw [abs_neg] at s3
    nlinarith only [s1, s2, s3, q3, q4, q5, q6, n3, n4, n5, n6]

lemma abs_H2d_le {a s : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |H2d a s| ≤ 2 * π ^ 2 := by
  have hpi := Real.pi_pos
  obtain ⟨b1, b2, b3⟩ := G_bounds ha0 ha1 hs0 hs1
  have hp0 : 0 ≤ psiT s := by unfold psiT; exact mul_nonneg (by positivity) (by nlinarith)
  have hp1 : psiT s ≤ π / 4 := by unfold psiT; nlinarith [sq_nonneg s]
  have hq : |-(π / 2) * s| ≤ π / 2 := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < π / 2), abs_of_nonneg hs0]
    nlinarith
  have hp : |psiT s| ≤ π / 4 := by rw [abs_of_nonneg hp0]; exact hp1
  have t1 : |G3f a s * psiT s ^ 2| ≤ 10 * (π / 4) ^ 2 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul b3 (pow_le_pow_left₀ (abs_nonneg _) hp 2) (by positivity) (by norm_num)
  have t2 : |3 * G2f a s * psiT s * (-(π / 2) * s)| ≤ 3 * 2 * (π / 4) * (π / 2) := by
    have := prod_le3 (x := 3 * G2f a s) (y := psiT s) (z := -(π / 2) * s) (a := 3 * 2) (b := π / 4) (c := π / 2)
      (by rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]; exact mul_le_mul_of_nonneg_left b2 (by norm_num)) hp hq
    exact this
  have t3 : |G1f a s * (-(π / 2)) * psiT s| ≤ 1 * (π / 2) * (π / 4) := by
    refine prod_le3 b1 ?_ hp
    rw [abs_neg, abs_of_pos (by positivity)]
  have t4 : |G1f a s * (-(π / 2) * s) ^ 2| ≤ 1 * (π / 2) ^ 2 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul b1 (pow_le_pow_left₀ (abs_nonneg _) hq 2) (by positivity) (by norm_num)
  unfold H2d
  have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)
  nlinarith only [this, hpi, sq_nonneg π]

lemma abs_g3_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    |g3 a τ| ≤ 2 * π ^ 3 * Real.exp (-((π / 2) * τ)) := by
  have hpi := Real.pi_pos
  have h0 := tt_nonneg hτ
  have h1 := (tt_lt_one τ).le
  have hH := abs_H2d_le ha0 ha1 h0 h1
  have ht1 := t1_le hτ
  have ht1n := t1_nonneg τ
  have hE := Real.exp_pos (-((π / 2) * τ))
  unfold g3
  rw [abs_mul]
  have hp : |psiT (tt τ)| ≤ π * Real.exp (-((π / 2) * τ)) := by
    rw [abs_of_nonneg (by unfold psiT; exact mul_nonneg (by positivity) (by nlinarith))]
    exact ht1
  calc |H2d a (tt τ)| * |psiT (tt τ)| ≤ (2 * π ^ 2) * (π * Real.exp (-((π / 2) * τ))) :=
        mul_le_mul hH hp (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma rpow_neg_five_half (m : ℝ) (hm : 0 < m) : m ^ (-(5 : ℝ) / 2) = 1 / (m * (m * √m)) := by
  have : m * (m * √m) = m ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (5 : ℝ) / 2 = 1 + (1 + 1 / 2) by norm_num, Real.rpow_add hm, Real.rpow_add hm,
      Real.rpow_one]
  rw [this, one_div, ← Real.rpow_neg hm.le]; congr 1; ring

/-- **Chain rule, third order, with general decay rates**: `F = Φ ∘ τ` near every `x > ξ_*`, with
`Φ`'s three derivatives `O(e^{-α_τ τ})` on `τ ≥ 0` (`α_τ ≤ π / 2`, `0 < α_x ≤ 2 α_τ`). -/
lemma chain_bounds3_of_rate {ατ αx : ℝ} (hατ_le : ατ ≤ π / 2) (hαx_pos : 0 < αx)
    (hαx_le : αx ≤ 2 * ατ) {F Φ Φ1 Φ2 Φ3 : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
    (h1 : ∀ τ, HasDerivAt Φ (Φ1 τ) τ) (h2 : ∀ τ, HasDerivAt Φ1 (Φ2 τ) τ) (h3 : ∀ τ, HasDerivAt Φ2 (Φ3 τ) τ)
    (hb : ∀ τ : ℝ, 0 ≤ τ → |Φ1 τ| ≤ D * Real.exp (-(ατ * τ)) ∧ |Φ2 τ| ≤ D * Real.exp (-(ατ * τ)) ∧
      |Φ3 τ| ≤ D * Real.exp (-(ατ * τ)))
    (hF : ∀ x : ℝ, xiStar < x → F =ᶠ[𝓝 x] fun w => Φ (tauOfX w)) :
    ∀ x : ℝ, xiStar < x → DifferentiableAt ℝ (deriv (deriv F)) x ∧
      |deriv (deriv (deriv F)) x| ≤
        (3 * D * (KA ^ 3 + 3 * KA * KB + KC)) * ((min (x - xiStar) 1) ^ (-(5 : ℝ) / 2) * Real.exp (-(αx * x))) := by
  have hKA := KA_pos
  have hKB := KB_pos
  have hKC := KC_pos
  have hpi := Real.pi_pos
  have hth : ∀ y, xiStar < y → HasDerivAt (fun w => Φ (tauOfX w)) (Φ1 (tauOfX y) * tx y) y := fun y hy =>
    (h1 (tauOfX y)).scomp y (hasDerivAt_tauOfX hy) |>.congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hFd : ∀ y, xiStar < y → deriv F y = Φ1 (tauOfX y) * tx y := fun y hy =>
    ((hF y hy).deriv_eq).trans (hth y hy).deriv
  have hFdd : ∀ y, xiStar < y →
      HasDerivAt (deriv F) (Φ2 (tauOfX y) * tx y ^ 2 + Φ1 (tauOfX y) * txx y) y := by
    intro y hy
    have hev' : ∀ᶠ w in 𝓝 y, xiStar < w := Ioi_mem_nhds hy
    have heq : deriv F =ᶠ[𝓝 y] fun w => Φ1 (tauOfX w) * tx w := hev'.mono fun w hw => hFd w hw
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have h3' : HasDerivAt (fun w => Φ1 (tauOfX w)) (Φ2 (tauOfX y) * tx y) y :=
      (h2 (tauOfX y)).scomp y (hasDerivAt_tauOfX hy) |>.congr_deriv (by simp [smul_eq_mul, mul_comm])
    exact (h3'.mul (hasDerivAt_tx hy)).congr_deriv (by ring)
  have hFddd : ∀ y, xiStar < y → HasDerivAt (deriv (deriv F))
      (Φ3 (tauOfX y) * tx y ^ 3 + 3 * (Φ2 (tauOfX y) * (tx y * txx y)) + Φ1 (tauOfX y) * txxx y) y := by
    intro y hy
    have hev' : ∀ᶠ w in 𝓝 y, xiStar < w := Ioi_mem_nhds hy
    have heq : deriv (deriv F) =ᶠ[𝓝 y] fun w => Φ2 (tauOfX w) * tx w ^ 2 + Φ1 (tauOfX w) * txx w :=
      hev'.mono fun w hw => (hFdd w hw).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have e3 : HasDerivAt (fun w => Φ2 (tauOfX w)) (Φ3 (tauOfX y) * tx y) y :=
      (h3 (tauOfX y)).scomp y (hasDerivAt_tauOfX hy) |>.congr_deriv (by simp [smul_eq_mul, mul_comm])
    have e2 : HasDerivAt (fun w => Φ1 (tauOfX w)) (Φ2 (tauOfX y) * tx y) y :=
      (h2 (tauOfX y)).scomp y (hasDerivAt_tauOfX hy) |>.congr_deriv (by simp [smul_eq_mul, mul_comm])
    have h := (e3.mul ((hasDerivAt_tx hy).pow 2)).add (e2.mul (hasDerivAt_txx hy))
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Pi.pow_apply]
    ring
  intro x hx
  refine ⟨(hFddd x hx).differentiableAt, ?_⟩
  have hr0 : 0 < x - xiStar := sub_pos.mpr hx
  have hm : 0 < min (x - xiStar) 1 := lt_min hr0 one_pos
  have hm1 : min (x - xiStar) 1 ≤ 1 := min_le_right _ _
  have hτ0 := tauOfX_nonneg hx
  have hbb := hb _ hτ0
  have h2e := exp_tau_le_of_rate hατ_le hαx_pos hαx_le hx
  have h3 := tx_le hx
  have h4 := tx_nonneg hx
  have h5 := abs_txx_le hx
  have h6 := abs_txxx_le hx
  set m := min (x - xiStar) 1 with hmdef
  have hq : 0 < √m := Real.sqrt_pos.mpr hm
  have hq1 : √m ≤ 1 := by rw [Real.sqrt_le_one]; exact hm1
  set q := √m with hqdef
  have hmq : m = q ^ 2 := (Real.sq_sqrt hm.le).symm
  have hE := Real.exp_pos (-(αx * x))
  have hCe : D * Real.exp (-(ατ * tauOfX x)) ≤ D * (3 * Real.exp (-(αx * x))) :=
    mul_le_mul_of_nonneg_left h2e hD.le
  have hmq3 : m * q = q ^ 3 := by rw [hmq]; ring
  have hmq5 : m * (m * q) = q ^ 5 := by rw [hmq]; ring
  rw [hmq3] at h5
  rw [hmq5] at h6
  rw [(hFddd x hx).deriv, rpow_neg_five_half _ hm, hmq5]
  set E := Real.exp (-(αx * x)) with hEdef
  have hq3 : 1 / q ^ 3 ≤ 1 / q ^ 5 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_of_le_one hq.le hq1 (by norm_num)
  have hq4 : 1 / q ^ 4 ≤ 1 / q ^ 5 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_of_le_one hq.le hq1 (by norm_num)
  have htx3 : tx x ^ 3 ≤ KA ^ 3 / q ^ 3 := by
    have := pow_le_pow_left₀ h4 h3 3
    rwa [div_pow] at this
  have hA : |Φ3 (tauOfX x) * tx x ^ 3| ≤ (D * (3 * E)) * (KA ^ 3 * (1 / q ^ 5)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ tx x ^ 3)]
    refine mul_le_mul (hbb.2.2.trans hCe) ?_ (by positivity) (by positivity)
    calc tx x ^ 3 ≤ KA ^ 3 / q ^ 3 := htx3
      _ = KA ^ 3 * (1 / q ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq3 (by positivity)
  have htt : tx x * |txx x| ≤ KA * KB * (1 / q ^ 4) := by
    calc tx x * |txx x| ≤ (KA / q) * (KB / q ^ 3) := mul_le_mul h3 h5 (abs_nonneg _) (by positivity)
      _ = KA * KB * (1 / q ^ 4) := by field_simp
  have hB : |Φ2 (tauOfX x) * (tx x * txx x)| ≤ (D * (3 * E)) * (KA * KB * (1 / q ^ 5)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg h4]
    refine mul_le_mul (hbb.2.1.trans hCe) ?_ (by positivity) (by positivity)
    calc tx x * |txx x| ≤ KA * KB * (1 / q ^ 4) := htt
      _ ≤ _ := mul_le_mul_of_nonneg_left hq4 (by positivity)
  have hC : |Φ1 (tauOfX x) * txxx x| ≤ (D * (3 * E)) * (KC * (1 / q ^ 5)) := by
    rw [abs_mul]
    refine mul_le_mul (hbb.1.trans hCe) ?_ (abs_nonneg _) (by positivity)
    calc |txxx x| ≤ KC / q ^ 5 := h6
      _ = _ := by ring
  have hB3 : |3 * (Φ2 (tauOfX x) * (tx x * txx x))| ≤ 3 * ((D * (3 * E)) * (KA * KB * (1 / q ^ 5))) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hA hB3)) hC)).trans (le_of_eq ?_)
  ring

/-- **Chain rule, third order**: `F = Φ ∘ τ` near every `x > ξ_*`, with `Φ` and its three derivatives `O(e^{-πτ/2})` on `τ ≥ 0`. -/
lemma chain_bounds3 {F Φ Φ1 Φ2 Φ3 : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
    (h1 : ∀ τ, HasDerivAt Φ (Φ1 τ) τ) (h2 : ∀ τ, HasDerivAt Φ1 (Φ2 τ) τ) (h3 : ∀ τ, HasDerivAt Φ2 (Φ3 τ) τ)
    (hb : ∀ τ : ℝ, 0 ≤ τ → |Φ1 τ| ≤ D * Real.exp (-((π / 2) * τ)) ∧ |Φ2 τ| ≤ D * Real.exp (-((π / 2) * τ)) ∧
      |Φ3 τ| ≤ D * Real.exp (-((π / 2) * τ)))
    (hF : ∀ x : ℝ, xiStar < x → F =ᶠ[𝓝 x] fun w => Φ (tauOfX w)) :
    ∀ x : ℝ, xiStar < x → DifferentiableAt ℝ (deriv (deriv F)) x ∧
      |deriv (deriv (deriv F)) x| ≤
        (3 * D * (KA ^ 3 + 3 * KA * KB + KC)) * ((min (x - xiStar) 1) ^ (-(5 : ℝ) / 2) * Real.exp (-(π * x))) :=
  chain_bounds3_of_rate le_rfl Real.pi_pos (by ring_nf; exact le_rfl) hD h1 h2 h3 hb hF

/-- **Third-derivative bound for `D.dphi δ`** (`cts:upper-design` (1), `ctu:piece4-decay`):
for any `D : OuterStripDatum`, `δ ∈ [0, 1]`, and `x > ξ_*`, `deriv (deriv (D.dphi δ))` is
differentiable at `x` and `|(D.dphi δ)'''(x)| ≤ C min(r, 1)^{-5/2} exp (-(D.decayRateX * x))`,
with `C` independent of `δ` and `x`. -/
theorem dphiOf_third (D : OuterStripDatum) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ x : ℝ, xiStar < x →
      DifferentiableAt ℝ (deriv (deriv (D.dphi δ))) x ∧
        |deriv (deriv (deriv (D.dphi δ))) x| ≤
          C * ((min (x - xiStar) 1) ^ (-(5 : ℝ) / 2) * Real.exp (-(D.decayRateX * x))) := by
  obtain ⟨C, hCpos, Θ1, Θ2, Θ3, hd1, hd2, hd3, hb⟩ := D.hThetaDeriv
  have hKA := KA_pos
  have hKB := KB_pos
  have hKC := KC_pos
  have hpi := Real.pi_pos
  set M := C + 3 * π ^ 2 + 2 * π ^ 3 with hM
  have hMpos : 0 < M := by positivity
  refine ⟨3 * M * (KA ^ 3 + 3 * KA * KB + KC), by positivity, ?_⟩
  intro δ hδ0 hδ1 x hx
  have ha0 : 0 ≤ 1 - δ := by linarith
  have ha1 : 1 - δ ≤ 1 := by linarith
  have h2π : 0 ≤ π ^ 2 := by positivity
  have h3π : 0 ≤ π ^ 3 := by positivity
  exact chain_bounds3_of_rate D.hDecayRateTau_le D.hDecayRateX_pos D.hDecayRateX_le
    (F := D.dphi δ) (Φ := fun τ => -D.thetaOutT τ + gfun (1 - δ) τ)
    (Φ1 := fun τ => -Θ1 τ + g1 (1 - δ) τ) (Φ2 := fun τ => -Θ2 τ + g2 (1 - δ) τ)
    (Φ3 := fun τ => -Θ3 τ + g3 (1 - δ) τ) hMpos
    (fun τ => ((hd1 τ).neg.add (hasDerivAt_gfun (1 - δ) τ)))
    (fun τ => ((hd2 τ).neg.add (hasDerivAt_g1 (1 - δ) τ)))
    (fun τ => ((hd3 τ).neg.add (hasDerivAt_g2 (1 - δ) τ)))
    (fun τ hτ => by
      have h1 := hb τ hτ
      have h2 := g_bounds ha0 ha1 hτ
      have h3 := abs_g3_le ha0 ha1 hτ
      have hE := Real.exp_pos (-(D.decayRateTau * τ))
      have hEle : Real.exp (-((π / 2) * τ)) ≤ Real.exp (-(D.decayRateTau * τ)) :=
        Real.exp_le_exp.mpr (by nlinarith [D.hDecayRateTau_le])
      have hg1 : |g1 (1 - δ) τ| ≤ 3 * π ^ 2 * Real.exp (-(D.decayRateTau * τ)) :=
        h2.1.trans (mul_le_mul_of_nonneg_left hEle (by positivity))
      have hg2 : |g2 (1 - δ) τ| ≤ 3 * π ^ 2 * Real.exp (-(D.decayRateTau * τ)) :=
        h2.2.trans (mul_le_mul_of_nonneg_left hEle (by positivity))
      have hg3 : |g3 (1 - δ) τ| ≤ 2 * π ^ 3 * Real.exp (-(D.decayRateTau * τ)) :=
        h3.trans (mul_le_mul_of_nonneg_left hEle (by positivity))
      refine ⟨?_, ?_, ?_⟩
      · calc |-Θ1 τ + g1 (1 - δ) τ| ≤ |-Θ1 τ| + |g1 (1 - δ) τ| := abs_add_le _ _
          _ ≤ _ := by rw [abs_neg]; nlinarith only [h1.1, hg1, hE, h2π, h3π, hCpos]
      · calc |-Θ2 τ + g2 (1 - δ) τ| ≤ |-Θ2 τ| + |g2 (1 - δ) τ| := abs_add_le _ _
          _ ≤ _ := by rw [abs_neg]; nlinarith only [h1.2.1, hg2, hE, h2π, h3π, hCpos]
      · calc |-Θ3 τ + g3 (1 - δ) τ| ≤ |-Θ3 τ| + |g3 (1 - δ) τ| := abs_add_le _ _
          _ ≤ _ := by rw [abs_neg]; nlinarith only [h1.2.2, hg3, hE, h2π, h3π, hCpos])
    (fun y hy => by
      have hev : ∀ᶠ w in 𝓝 y, xiStar < w := Ioi_mem_nhds hy
      exact hev.mono fun w hw => dphiOf_eq D hw) x hx

/-- **Third-derivative bound for `δφ_δ`** (input of the `M_c` third-derivative clause): for `δ ∈ [0,1]` and `x > ξ_*`,
`deriv (deriv (dphi δ))` is differentiable at `x` and `|δφ_δ'''(x)| ≤ C min(r,1)^{-5/2} e^{-πx}`, `r = x - ξ_*`,
with `C` independent of `δ` and `x`.  Class: proved. -/
theorem dphi_third : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ x : ℝ, xiStar < x →
    DifferentiableAt ℝ (deriv (deriv (dphi δ))) x ∧
      |deriv (deriv (deriv (dphi δ))) x| ≤ C * ((min (x - xiStar) 1) ^ (-(5 : ℝ) / 2) * Real.exp (-(π * x))) :=
  dphiOf_third virasoroOuterStripDatum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.dphiOf_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dphiOf_third

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.dphi_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dphi_third

end FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
