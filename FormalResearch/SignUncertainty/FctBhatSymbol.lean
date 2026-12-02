/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatDefs
public import FormalResearch.SignUncertainty.FctQTSym

/-!
# Symbol-class bounds for the `ĥ` bump ingredients (`fct:bump-sym-check` for `B_ĥ`)

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, Lemma FCT.7b (`fct:bump-sym-check`)
(a), (b) and fourth bullet of (c), for the second floor-trimming bump `B_ĥ` of `(fct:Bh-def)`.

* `hhatR τ`: the uncompensated Fourier-side ratio `r_ĥ(τ; 1) = I_osc^{ĥ}(m(|τ|)) / I_fl^{ĥ}(m(|τ|))`
  for `τ ≠ 0`, and `1` at `τ = 0`.
* `hhatR_t_symbol`: `r_ĥ` is `C^∞` on `(0, ∞)` with `|t^j ∂_t^j (r_ĥ - 1)| ≤ P_j min(t², 1)` and
  `|t^j ∂_t^j r_ĥ| ≤ P_j min(1, t^{-8})` (small `t` via `hhatRSmooth` and `even_smooth_target_bounds`;
  large `t` via `e^{m(t)} / cosh²(πt/2) = πt / sinh(πt)` and `symW_comp_expNeg`).
* `hhatR_L_symW`: transferring `r_ĥ` and `e^v` (`expV_symW .ce`) via `tTransfer_usym` gives
  `e^{v(τ₀(L̃))} r_ĥ(τ₀(L̃)) - 1 = I_osc^{ĥ,D^{CE}}(L̃) / I_fl^{ĥ}(L̃) - 1 ∈ SymW [3δ_L/2, ∞) (pw M_R (-1) 0)`
  uniformly in `c ≥ c₀`.
* `hhatF_sym`: `x ↦ I_fl^{ĥ}(x - s) ∈ SymW [x₀, ∞) (pw (2 α_{ĥ}) (1/2) (3/2))` (uniformly for
  `0 < x₀ ≤ 1`, `|s| ≤ x₀ / 2`).
* `hhatFl_sym`: `uctIfl ∈ SymW [x₀, ∞) (pw |α_fl| (3/2) (3/2))`.

Class: proved, no open hypotheses.
-/

@[expose] public section

open Set Finset
open scoped ContDiff Real Nat

namespace FormalResearch.SignUncertainty.FctSym

open FormalResearch.SignUncertainty FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
  FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment

/-! ### 1. The Fourier-side floor `I_fl^{ĥ}(x - s)` and physical floor `I_fl(x)` -/

lemma uctAlphaHhat_eq : uctAlphaHhat = uctAlphaH := rfl

lemma uctIflHhat_eq (L : ℝ) : uctIflHhat L = uctIflH L := rfl

lemma uctIflHhat_pos {L : ℝ} (hL : 0 < L) : 0 < uctIflHhat L := by
  unfold uctIflHhat
  have : 0 < uctAlphaHhat := uctAlphaH_pos
  have := Real.rpow_pos_of_pos hL (-(1 / 2 : ℝ))
  have := Real.exp_pos (-L)
  positivity

/-- `x ↦ e^{-x}` is a symbol of weight `pw 1 0 1` on `(0, ∞)` with constants `(r + 1)!`. -/
lemma exp_neg_symW {x₀ : ℝ} (hx₀ : 0 < x₀) :
    SymW (Ici x₀) (pw 1 0 1) (fun r => ((r + 1).factorial : ℝ)) (fun x => Real.exp (-x)) where
  pos := fun x hx => lt_of_lt_of_le hx₀ hx
  smooth := ⟨univ, isOpen_univ, subset_univ _, (Real.contDiff_exp.comp contDiff_neg).contDiffOn⟩
  K_nonneg := fun r => by positivity
  w_nonneg := fun x hx => pw_nonneg zero_le_one (lt_of_lt_of_le hx₀ hx)
  bound := fun r x hx => by
    have hxp : 0 < x := lt_of_lt_of_le hx₀ hx
    have hderiv : iteratedDeriv r (fun y : ℝ => Real.exp (-y)) x = (-1 : ℝ) ^ r * Real.exp (-x) := by
      have hexp_d : ∀ n : ℕ, iteratedDeriv n Real.exp = Real.exp := by
        intro n
        induction n with
        | zero => exact iteratedDeriv_zero
        | succ n ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
      have h := iteratedDeriv_comp_neg r Real.exp x
      rw [hexp_d] at h
      simpa using h
    rw [hderiv, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hpow_le : ∀ n : ℕ, x ^ n * Real.exp (-x) ≤ (n.factorial : ℝ) := fun n => by
      have h1 := Real.pow_div_factorial_le_exp x hxp.le n
      have hf : (0 : ℝ) < n.factorial := by positivity
      rw [div_le_iff₀ hf] at h1
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
      linarith
    have hxr : 0 < x ^ r := pow_pos hxp r
    by_cases hx1 : x ≤ 1
    · have hpw : pw 1 0 1 x = 1 := by simp [pw, hx1]
      rw [hpw, mul_one, ← div_eq_mul_inv, le_div_iff₀ hxr, mul_comm (Real.exp (-x))]
      refine (hpow_le r).trans ?_
      exact_mod_cast Nat.factorial_le (Nat.le_succ r)
    · have hpw : pw 1 0 1 x = x⁻¹ := by simp [pw, hx1, Real.rpow_neg_one]
      rw [hpw, mul_assoc, ← mul_inv, ← pow_succ', ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos hxp (r + 1)), mul_comm (Real.exp (-x))]
      exact hpow_le (r + 1)

/-- Constants for `x ↦ uctIflHhat (x - s)`. -/
noncomputable def KhhatF : ℕ → ℝ :=
  SymW.Kmul (SymW.Kpow (-(1 / 2))) (fun r => ((r + 1).factorial : ℝ))

/-- `x ↦ I_fl^{ĥ}(x - s) = α_{ĥ} (x - s)^{-1/2} e^{-(x - s)}` is a symbol of class
`pw (2 α_{ĥ}) (1/2) (3/2)` on `[x₀, ∞)` whenever `0 < x₀ ≤ 1` and `|s| ≤ x₀ / 2`. -/
lemma hhatF_sym {x₀ s : ℝ} (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ 1) (hs : |s| ≤ x₀ / 2) :
    SymW (Ici x₀) (pw (2 * uctAlphaHhat) (1 / 2) (3 / 2)) KhhatF (fun x => uctIflHhat (x - s)) := by
  have h1 := SymW.rpow_sub hx₀ uctAlphaHhat (-(1 / 2)) s hs
  have h2 := (exp_neg_symW hx₀).smul (Real.exp s)
  have hprod := h1.mul h2
  have hα0 : 0 < uctAlphaHhat := uctAlphaH_pos
  have hexps : Real.exp s ≤ 2 := by
    have hs1 : s ≤ 1 / 2 := by linarith [(abs_le.mp hs).2, hx₁]
    have hle : Real.exp s ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hs1
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    have h2' : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact hle.trans h2'
  refine (hprod.of_le (w' := pw (2 * uctAlphaHhat) (1 / 2) (3 / 2)) (fun x hx => ?_) (fun _ => le_rfl)).congr
    (U := Ioi s) isOpen_Ioi (fun x hx => by
      have : x₀ ≤ x := hx
      exact Set.mem_Ioi.mpr (by linarith [(abs_le.mp hs).2])) (fun x _ => ?_)
  · have hxp : 0 < x := lt_of_lt_of_le hx₀ hx
    rw [abs_of_pos hα0, abs_of_pos (Real.exp_pos s)]
    have hA : uctAlphaHhat * x ^ (-(1 / 2 : ℝ)) = pw uctAlphaHhat (1 / 2) (1 / 2) x := by
      rw [pw_self]
    have hB : Real.exp s * pw 1 0 1 x ≤ pw 2 0 1 x := by
      have hpw_nn : 0 ≤ pw 1 0 1 x := pw_nonneg zero_le_one hxp
      calc Real.exp s * pw 1 0 1 x ≤ 2 * pw 1 0 1 x := mul_le_mul_of_nonneg_right hexps hpw_nn
        _ = pw 2 0 1 x := by unfold pw; ring
    calc uctAlphaHhat * x ^ (-(1 / 2 : ℝ)) * (Real.exp s * pw 1 0 1 x)
        ≤ pw uctAlphaHhat (1 / 2) (1 / 2) x * pw 2 0 1 x := by
          rw [hA]
          exact mul_le_mul_of_nonneg_left hB (pw_nonneg hα0.le hxp)
      _ = pw (2 * uctAlphaHhat) (1 / 2) (3 / 2) x := by
          rw [pw_mul _ _ _ _ _ _ x hxp]
          rw [mul_comm uctAlphaHhat 2, show (1 / 2 : ℝ) + 0 = 1 / 2 by norm_num,
            show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
  · unfold uctIflHhat
    rw [show -(x - s) = s + -x by ring, Real.exp_add]

/-- `uctIfl(x) = α_fl x^{-3/2}` is a symbol of class `pw |α_fl| (3/2) (3/2)` on `[x₀, ∞)`. -/
lemma hhatFl_sym {x₀ : ℝ} (hx₀ : 0 < x₀) :
    SymW (Ici x₀) (pw |uctAlphaFl| (3 / 2) (3 / 2)) (SymW.Kpow (-(3 / 2))) uctIfl := by
  refine (SymW.rpow0 hx₀ uctAlphaFl (-(3 / 2))).of_le (fun x _ => by rw [pw_self]) (fun _ => le_rfl)

/-! ### 2. The uncompensated dual ratio `r_ĥ(τ)` as a `t`-symbol on `(0, ∞)` -/

/-- The uncompensated Fourier-side ratio `r_ĥ(τ) = I_osc^{ĥ}(m(|τ|)) / I_fl^{ĥ}(m(|τ|))` for `τ ≠ 0`,
and `1` at `τ = 0`. -/
noncomputable def hhatR (τ : ℝ) : ℝ :=
  if τ = 0 then 1
  else (π / Real.sqrt 3) * Real.sqrt (uctM |τ|) * Real.exp (uctM |τ|) *
    (Real.cosh (π * |τ| / 2) ^ 2)⁻¹ / uctMderiv |τ|

lemma hhatR_eq_div {τ : ℝ} (hτ : 0 < τ) :
    hhatR τ = uctIoscH (uctM τ) / uctIflHhat (uctM τ) := by
  unfold hhatR
  rw [ite_eq_right_iff.mpr fun h => absurd h hτ.ne', abs_of_pos hτ]
  have hm0 : 0 < uctM τ := uctM_pos hτ
  have hmd : 0 < uctMderiv τ := uctMderiv_pos hτ
  have htau0 : tau0 (uctM τ) = τ := by
    have h1 : uctM (tau0 (uctM τ)) = uctM τ := ceEll_tau0 hm0
    exact uctM_strictMonoOn.injOn (tau0_pos hm0) hτ h1
  have hH : uctIoscH (uctM τ) = uctAlphaOsc * (π ^ 2 / (4 * Real.cosh (π * τ / 2) ^ 2)) / uctMderiv τ := by
    unfold uctIoscH
    rw [htau0, uctHCE_one_add_imag_re]
  have hCAi : |uctCAi| ≠ 0 := abs_ne_zero.mpr uctCAi_ne
  have hpi : 0 < π := Real.pi_pos
  have hpi32 : π ^ (3 / 2 : ℝ) = π * Real.sqrt π := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hpi.le (by norm_num)]; norm_num
  have hm_inv : (uctM τ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (uctM τ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hm0.le]
  rw [hH]
  unfold uctIflHhat uctAlphaHhat uctAlphaOsc
  rw [hpi32, hm_inv, Real.exp_neg, Real.sqrt_div hpi.le]
  have hch : Real.cosh (π * τ / 2) ^ 2 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsqpi : Real.sqrt π ≠ 0 := by positivity
  have hsqm : Real.sqrt (uctM τ) ≠ 0 := by positivity
  have hexp : Real.exp (uctM τ) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hCAi, hpi.ne', hmd.ne', hch, hsq3, hsqpi, hsqm, hexp]

/-! #### Small `t ∈ (0, 1/8]` -/

/-- Smooth real even extension of `hhatR(t)` on `(-1/4, 1/4)`. -/
noncomputable def hhatRSmooth (t : ℝ) : ℝ :=
  (π / Real.sqrt 3) * Real.sqrt (mQ t) * Real.exp (t ^ 2 * mQ t) *
    (Real.cosh (π * t / 2) ^ 2)⁻¹ / mD t

lemma hhatRSmooth_even {t : ℝ} (ht : |t| < 1 / 4) : hhatRSmooth (-t) = hhatRSmooth t := by
  unfold hhatRSmooth
  have hc : Real.cosh (π * -t / 2) = Real.cosh (π * t / 2) := by
    rw [show π * -t / 2 = -(π * t / 2) by ring, Real.cosh_neg]
  simp only [mQ_even, mD_even ht, neg_sq, hc]

lemma hhatRSmooth_zero : hhatRSmooth 0 = 1 := by
  unfold hhatRSmooth
  have hsq : Real.sqrt (π ^ 2 / 12) = π / (2 * Real.sqrt 3) := by
    have h1 : (π ^ 2 / 12 : ℝ) = (π / (2 * Real.sqrt 3)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    rw [h1, Real.sqrt_sq (by positivity)]
  simp only [mQ_zero, mD_zero, zero_pow two_ne_zero, zero_mul, Real.exp_zero, mul_zero, zero_div, Real.cosh_zero,
    one_pow, inv_one, mul_one, hsq]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hpi, h3]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

lemma hhatRSmooth_eq_hhatR {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 4) :
    hhatRSmooth t = hhatR t := by
  unfold hhatRSmooth hhatR
  rw [ite_eq_right_iff.mpr fun h => absurd h ht0.ne', abs_of_pos ht0]
  rw [uctM_eq_sq_mul_mQ ht0, uctMderiv_eq_mul_mD ht0 ht1]
  have hmQ : 0 ≤ mQ t := (mQ_pos_of_mem (by rw [abs_of_pos ht0]; exact ht1)).le
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le]
  have hmd : mD t ≠ 0 := (mD_pos_of_mem (by rw [abs_of_pos ht0]; exact ht1)).ne'
  field_simp [ht0.ne', hmd]

lemma contDiffOn_hhatRSmooth : ContDiffOn ℝ ∞ hhatRSmooth (Ioo (-1 / 4) (1 / 4)) := by
  unfold hhatRSmooth
  have hsqrt : ContDiffOn ℝ ∞ (fun t => Real.sqrt (mQ t)) (Ioo (-1 / 4) (1 / 4)) := by
    intro t ht
    have hpos : 0 < mQ t := mQ_pos_of_mem (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)
    have h1 : ContDiffAt ℝ ∞ Real.sqrt (mQ t) := by
      have : Real.sqrt = fun y : ℝ => y ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
      rw [this]
      exact Real.contDiffAt_rpow_const_of_ne hpos.ne'
    exact (h1.comp t (contDiffOn_mQ.contDiffAt (isOpen_Ioo.mem_nhds ht))).contDiffWithinAt
  have hexp : ContDiffOn ℝ ∞ (fun t => Real.exp (t ^ 2 * mQ t)) (Ioo (-1 / 4) (1 / 4)) :=
    Real.contDiff_exp.comp_contDiffOn ((contDiffOn_id.pow 2).mul contDiffOn_mQ)
  have hcosh : ContDiffOn ℝ ∞ (fun t => (Real.cosh (π * t / 2) ^ 2)⁻¹) (Ioo (-1 / 4) (1 / 4)) := by
    refine (((Real.contDiff_cosh.comp ((contDiff_const.mul contDiff_id).div_const 2)).pow 2).contDiffOn).inv ?_
    intro t _
    exact (pow_pos (Real.cosh_pos _) 2).ne'
  have hnum : ContDiffOn ℝ ∞
      (fun t => (π / Real.sqrt 3) * Real.sqrt (mQ t) * Real.exp (t ^ 2 * mQ t) * (Real.cosh (π * t / 2) ^ 2)⁻¹)
      (Ioo (-1 / 4) (1 / 4)) :=
    ((contDiffOn_const.mul hsqrt).mul hexp).mul hcosh
  exact hnum.div contDiffOn_mD fun t ht => (mD_pos_of_mem (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)).ne'

/-- `r_ĥ - 1 ∈ SymW (0, 1/8] t²`. -/
lemma hhatR_small_symW :
    ∃ K : ℕ → ℝ, SymW (Ioc (0 : ℝ) (1 / 8)) (fun x => x ^ 2) K (fun x => hhatR x - 1) := by
  have hcd : ContDiffOn ℝ ∞ (fun t => hhatRSmooth t - 1) (Ioo (-1 / 4) (1 / 4)) :=
    contDiffOn_hhatRSmooth.sub contDiffOn_const
  have heven : ∀ t : ℝ, |t| < 1 / 4 → hhatRSmooth (-t) - 1 = hhatRSmooth t - 1 := fun t ht => by
    rw [hhatRSmooth_even ht]
  have hzero : hhatRSmooth 0 - 1 = 0 := by rw [hhatRSmooth_zero, sub_self]
  choose C hC0 hC using even_smooth_target_bounds hcd heven hzero
  have hf : SymW (Ioc (0 : ℝ) (1 / 8)) (fun x => x ^ 2) (fun r => C r * 3 ^ r * 9) (fun x => hhatRSmooth x - 1) :=
  { pos := fun x hx => hx.1
    smooth := ⟨Ioo (-1 / 4) (1 / 4), isOpen_Ioo, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, hcd⟩
    K_nonneg := fun r => by have := hC0 r; positivity
    w_nonneg := fun x _ => sq_nonneg x
    bound := fun r x hx => by
      have hx0 : 0 < x := hx.1
      have hτ : 0 < x / 3 := by positivity
      have h := hC r (τ₁ := x / 3) hτ (by linarith [hx.2]) x ⟨by linarith, by linarith⟩
      refine h.trans ?_
      have e : (x / 3) ^ ((2 : ℤ) - (r : ℤ)) = (x / 3) ^ 2 / (x / 3) ^ r := by
        rw [zpow_sub₀ hτ.ne']; simp
      rw [e, div_pow, div_pow]
      have hx3 : (0 : ℝ) < 3 ^ r := by positivity
      have hxr : 0 < x ^ r := pow_pos hx0 r
      have hC0r := hC0 r
      field_simp
      nlinarith [mul_pos (mul_pos (pow_pos hx0 2) hx3) hxr] }
  refine ⟨_, hf.congr (U := Ioo 0 (1 / 4)) isOpen_Ioo (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) (fun x hx => ?_)⟩
  dsimp only
  rw [hhatRSmooth_eq_hhatR hx.1 hx.2]

/-! #### Large `t ≥ 1/8` -/

/-- `2 y / (1 - y²)` with `y = e^{-π t}` equals `1 / sinh(π t)`. -/
noncomputable def phiSh1 (y : ℝ) : ℝ := 2 * y / (1 - y ^ 2)

lemma phiSh1_eq {t : ℝ} (ht : 0 < t) : (Real.sinh (π * t))⁻¹ = phiSh1 (Real.exp (-π * t)) := by
  set E := Real.exp (π * t) with hE
  have hE1 : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  have hE0 : 0 < E := by linarith
  have hu : Real.exp (-π * t) = E⁻¹ := by
    rw [hE, ← Real.exp_neg]; congr 1; ring
  have hs : Real.sinh (π * t) = (E - E⁻¹) / 2 := by
    rw [Real.sinh_eq, ← Real.exp_neg]
  rw [hu, hs]
  unfold phiSh1
  have h1 : E * E - 1 ≠ 0 := by nlinarith
  have h2 : E ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp

lemma phiSh1_symW : ∃ K : ℕ → ℝ, SymW (Ici (1 / 8 : ℝ)) (fun x => Real.exp (-(π * x / 2))) K
    (fun x => (Real.sinh (π * x))⁻¹) := by
  have hu0 := u0_lt_one
  have hu0_pos : 0 < Real.exp (-π / 8) := Real.exp_pos _
  have hΦ : ContDiffOn ℝ ∞ phiSh1 (Ioo (-1) 1) := by
    unfold phiSh1
    refine (contDiffOn_const.mul contDiffOn_id).div (contDiffOn_const.sub (contDiffOn_id.pow 2)) (fun y hy => ?_)
    have : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
    linarith
  have hden : 0 < 1 - Real.exp (-π / 8) ^ 2 := by nlinarith
  obtain ⟨K, hK⟩ := symW_comp_expNeg (L := 2 / (1 - Real.exp (-π / 8) ^ 2)) hΦ (by positivity) (fun y hy => by
    unfold phiSh1
    have hy0 : 0 ≤ y := hy.1
    have hyu : y ≤ Real.exp (-π / 8) := hy.2
    have hsq : y ^ 2 ≤ Real.exp (-π / 8) ^ 2 := pow_le_pow_left₀ hy0 hyu 2
    have hden' : 1 - Real.exp (-π / 8) ^ 2 ≤ 1 - y ^ 2 := by linarith
    have hden_pos : 0 < 1 - y ^ 2 := by linarith
    rw [abs_of_nonneg (by positivity)]
    calc 2 * y / (1 - y ^ 2) ≤ 2 * y / (1 - Real.exp (-π / 8) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hden hden'
      _ = _ := by ring)
  exact ⟨K, hK.congr (U := Ioi 0) isOpen_Ioi (fun x hx => lt_of_lt_of_le (by norm_num) (show (1 / 8 : ℝ) ≤ x from hx))
    (fun x hx => (phiSh1_eq hx).symm)⟩

lemma hhatR_eq_factors {x : ℝ} (hx : 0 < x) :
    hhatR x = (π ^ 2 / Real.sqrt 3) * ((Real.sinh (π * x))⁻¹ *
      ((uctM x ^ (3 / 2 : ℝ) * (uctM x)⁻¹) * ((1 * x ^ (2 : ℝ)) * tauA x))) := by
  unfold hhatR
  rw [ite_eq_right_iff.mpr fun h => absurd h hx.ne', abs_of_pos hx]
  have hm0 : 0 < uctM x := uctM_pos hx
  have hmd : uctMderiv x = mPrime x := uctMderiv_eq_mPrime hx
  have hmp : 0 < mPrime x := mPrime_pos hx
  have hy : 0 < π * x / 2 := by positivity
  have hexp : Real.exp (uctM x) = (π * x / 2) * Real.cosh (π * x / 2) / Real.sinh (π * x / 2) := by
    exact exp_ceEll hy
  have hsh2 : Real.sinh (π * x) = 2 * Real.sinh (π * x / 2) * Real.cosh (π * x / 2) := by
    have := Real.sinh_two_mul (π * x / 2)
    rw [show 2 * (π * x / 2) = π * x by ring] at this
    exact this
  have hsqrt : uctM x ^ (3 / 2 : ℝ) * (uctM x)⁻¹ = Real.sqrt (uctM x) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hm0]; norm_num
  have hsh_pos : 0 < Real.sinh (π * x / 2) := Real.sinh_pos_iff.mpr hy
  have hch_pos : 0 < Real.cosh (π * x / 2) := Real.cosh_pos _
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  unfold tauA
  rw [hmd, hexp, hsh2, hsqrt, Real.rpow_two]
  field_simp [hx.ne', hmp.ne', hsh_pos.ne', hch_pos.ne', hsq3]

/-- `r_ĥ ∈ SymW [1/8, ∞) (C₀ (1 + x)^{-8})`. -/
lemma hhatR_large_symW :
    ∃ (C₀ : ℝ) (K : ℕ → ℝ), 0 ≤ C₀ ∧ SymW (Ici (1 / 8 : ℝ)) (fun x => C₀ * ((1 + x) ^ 8)⁻¹) K hhatR := by
  obtain ⟨K₁, h₁⟩ := phiSh1_symW
  obtain ⟨K₂, h₂⟩ := mPow32_symW
  obtain ⟨K₂', h₂'⟩ := mInv_symW
  obtain ⟨K₃, h₃⟩ := tauA_symW
  have hpos : ∀ x ∈ Ici (1 / 8 : ℝ), 0 < x := fun x hx => lt_of_lt_of_le (by norm_num) (show (1 / 8 : ℝ) ≤ x from hx)
  have hx2 := SymW.rpow_gen (S := Ici (1 / 8 : ℝ)) hpos 1 (2 : ℝ)
  have h3' := h₃.mono_set (S' := Ici (1 / 8 : ℝ)) (fun x hx => hpos x hx)
  have hm := h₂.mul h₂'
  have hprod := (h₁.mul (hm.mul (hx2.mul h3'))).smul (π ^ 2 / Real.sqrt 3)
  obtain ⟨C, hC, hexp⟩ := pow_le_exp 12
  set a : ℝ := |π ^ 2 / Real.sqrt 3| with ha
  refine ⟨256 * a * C, _, by positivity, (hprod.of_le (w' := fun x => 256 * a * C * ((1 + x) ^ 8)⁻¹)
    (K' := _) (fun x hx => ?_) (fun _ => le_rfl)).congr (U := Ioi 0) isOpen_Ioi (fun x hx => hpos x hx)
    (fun x hx => (hhatR_eq_factors hx).symm)⟩
  have hx' : 1 / 8 ≤ x := hx
  have hx0 : 0 < x := hpos x hx
  have hm0 := uctM_pos hx0
  have hm1 : uctM x ≤ 2 * (1 + x) := by
    have := uctM_le_linear hx0
    nlinarith [Real.pi_lt_four]
  have hm32 : uctM x ^ (3 / 2 : ℝ) ≤ 4 * (1 + x) ^ 2 := by
    calc uctM x ^ (3 / 2 : ℝ) ≤ (2 * (1 + x)) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hm0.le hm1 (by norm_num)
      _ ≤ (2 * (1 + x)) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 4 * (1 + x) ^ 2 := by rw [Real.rpow_two]; ring
  have hwA := wA_le_of_ge hx'
  have hwA0 : 0 ≤ wA x := zero_le_one.trans (le_max_left _ _)
  have hex := hexp x hx0.le
  have hxx : |(1 : ℝ)| * x ^ (2 : ℝ) = x ^ 2 := by rw [Real.rpow_two]; simp
  simp only [hxx, mul_one]
  have hD : 0 < (1 + x) ^ 8 := by positivity
  have e1 : Real.exp (-(π * x / 2)) * Real.exp (π * x / 2) = 1 := by rw [← Real.exp_add]; simp
  have hmain : Real.exp (-(π * x / 2)) * (uctM x ^ (3 / 2 : ℝ) * (x ^ 2 * wA x)) ≤
      256 * C * ((1 + x) ^ 8)⁻¹ := by
    have h4 : uctM x ^ (3 / 2 : ℝ) * (x ^ 2 * wA x) ≤ 4 * (1 + x) ^ 2 * ((1 + x) ^ 2 * 64) := by
      have hxsq : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0.le (by linarith) 2
      have hxw : x ^ 2 * wA x ≤ (1 + x) ^ 2 * 64 := mul_le_mul hxsq hwA hwA0 (by positivity)
      exact mul_le_mul hm32 hxw (mul_nonneg (sq_nonneg x) hwA0) (by positivity)
    have h5 : Real.exp (-(π * x / 2)) * (4 * (1 + x) ^ 2 * ((1 + x) ^ 2 * 64)) ≤ 256 * C * ((1 + x) ^ 8)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hD]
      have e3 : Real.exp (-(π * x / 2)) * (4 * (1 + x) ^ 2 * ((1 + x) ^ 2 * 64)) * (1 + x) ^ 8 =
          256 * (Real.exp (-(π * x / 2)) * (1 + x) ^ 12) := by ring
      rw [e3]
      have e4 : Real.exp (-(π * x / 2)) * (1 + x) ^ 12 ≤ Real.exp (-(π * x / 2)) * (C * Real.exp (π * x / 2)) :=
        mul_le_mul_of_nonneg_left hex (Real.exp_pos _).le
      have e2 : Real.exp (-(π * x / 2)) * (C * Real.exp (π * x / 2)) = C := by rw [mul_left_comm, e1, mul_one]
      nlinarith
    exact (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans h5
  calc a * (Real.exp (-(π * x / 2)) * (uctM x ^ (3 / 2 : ℝ) * (x ^ 2 * wA x)))
      ≤ a * (256 * C * ((1 + x) ^ 8)⁻¹) := mul_le_mul_of_nonneg_left hmain (abs_nonneg _)
    _ = _ := by ring

/-- **`r_ĥ` as a `t`-symbol on `(0, ∞)`**: smooth, `|t^j ∂^j (r_ĥ - 1)| ≤ P_j min(t², 1)`,
`|t^j ∂^j r_ĥ| ≤ P_j min(1, t^{-8})`. -/
theorem hhatR_t_symbol :
    ∃ P : ℕ → ℝ, (∀ j, 0 ≤ P j) ∧ ContDiffOn ℝ ∞ hhatR (Ioi 0) ∧
      (∀ j : ℕ, ∀ t : ℝ, 0 < t → |t ^ j * iteratedDeriv j (fun u => hhatR u - 1) t| ≤ P j * min (t ^ 2) 1) ∧
      (∀ j : ℕ, ∀ t : ℝ, 0 < t → |t ^ j * iteratedDeriv j (fun u => hhatR u - 0) t| ≤ P j * min 1 ((t ^ 8)⁻¹)) := by
  obtain ⟨K₁, h₁⟩ := hhatR_small_symW
  obtain ⟨C₀, K₂, hC₀, h₂⟩ := hhatR_large_symW
  have hIoi : Ioi (0 : ℝ) ⊆ Ioc (0 : ℝ) (1 / 8) ∪ Ici (1 / 8) := fun x hx => by
    rcases le_total x (1 / 8) with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have hpos1 : ∀ x ∈ Ioc (0 : ℝ) (1 / 8), 0 < x := fun x hx => hx.1
  have hpos2 : ∀ x ∈ Ici (1 / 8 : ℝ), 0 < x := fun x hx => lt_of_lt_of_le (by norm_num) (show (1 / 8 : ℝ) ≤ x from hx)
  have hsmall : ∀ x ∈ Ioc (0 : ℝ) (1 / 8), x ^ 2 ≤ 1 / 64 := fun x hx => by nlinarith [hx.1, hx.2]
  have hinv1 : ∀ x ∈ Ici (1 / 8 : ℝ), ((1 + x) ^ 8)⁻¹ ≤ 1 := fun x hx =>
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [hpos2 x hx]))
  -- `r_ĥ - 1`
  have hA1 := h₁.of_le (w' := fun x => 64 * (C₀ + 1) * min (x ^ 2) 1) (K' := K₁) (fun x hx => by
    have : x ^ 2 ≤ 1 := by linarith [hsmall x hx]
    rw [min_eq_left this]; nlinarith [sq_nonneg x]) (fun _ => le_rfl)
  have hc2 : SymW (Ici (1 / 8 : ℝ)) (fun _ => |(-1 : ℝ)|) SymW.Kone (fun _ => (-1 : ℝ)) := SymW.const hpos2 (-1)
  have hA2 := (h₂.of_le (w' := fun _ => C₀ + 1) (K' := K₂) (fun x hx => by
      have := hinv1 x hx; nlinarith) (fun _ => le_rfl)).add
    (hc2.of_le (w' := fun _ => C₀ + 1) (K' := SymW.Kone) (fun x hx => by simp; linarith) (fun _ => le_rfl))
  have hA2' := (hA2.of_le (w' := fun x => 64 * (C₀ + 1) * min (x ^ 2) 1) (K' := fun r => K₂ r + SymW.Kone r) (fun x hx => by
      have hx' : (1 / 8 : ℝ) ≤ x := hx
      have : (1 / 64 : ℝ) ≤ min (x ^ 2) 1 := le_min (by nlinarith) (by norm_num)
      nlinarith) (fun _ => le_rfl)).congr (U := Ioi 0) isOpen_Ioi (fun x hx => hpos2 x hx)
      (g := fun x => hhatR x - 1) (fun x _ => by simp [sub_eq_add_neg])
  have hA := (hA1.union hA2').mono_set hIoi
  -- `r_ĥ`
  have hb1 := (h₁.of_le (w' := fun _ => 2) (K' := K₁) (fun x hx => by linarith [hsmall x hx]) (fun _ => le_rfl)).add
    ((SymW.const hpos1 (1 : ℝ)).of_le (w' := fun _ => 2) (K' := SymW.Kone) (fun x hx => by simp) (fun _ => le_rfl))
  have hb1' := (hb1.of_le (w' := fun x => (2 + C₀) * min 1 ((x ^ 8)⁻¹)) (K' := fun r => K₁ r + SymW.Kone r) (fun x hx => by
      have hx0 := hx.1
      have h8 : (1 : ℝ) ≤ (x ^ 8)⁻¹ := (one_le_inv₀ (pow_pos hx0 8)).mpr (pow_le_one₀ hx0.le (by linarith [hx.2]))
      rw [min_eq_left h8]; nlinarith) (fun _ => le_rfl)).congr (U := Ioi 0) isOpen_Ioi (fun x hx => hx.1)
      (g := hhatR) (fun x _ => by simp)
  have hb2 := h₂.of_le (w' := fun x => (2 + C₀) * min 1 ((x ^ 8)⁻¹)) (K' := K₂) (fun x hx => by
      have hx0 := hpos2 x hx
      have h1 := hinv1 x hx
      have h2' : ((1 + x) ^ 8)⁻¹ ≤ (x ^ 8)⁻¹ :=
        inv_anti₀ (pow_pos hx0 8) (pow_le_pow_left₀ hx0.le (by linarith) 8)
      have h3' : ((1 + x) ^ 8)⁻¹ ≤ min 1 ((x ^ 8)⁻¹) := le_min h1 h2'
      have h4' : 0 ≤ min 1 ((x ^ 8)⁻¹) := le_min zero_le_one (inv_nonneg.mpr (pow_nonneg hx0.le 8))
      nlinarith) (fun _ => le_rfl)
  have hB := (hb1'.union hb2).mono_set hIoi
  refine ⟨fun j => max (max (K₁ j) (K₂ j + SymW.Kone j) * (64 * (C₀ + 1))) (max (K₁ j + SymW.Kone j) (K₂ j) * (2 + C₀)),
    fun j => ?_, ?_, fun j t ht => ?_, fun j t ht => ?_⟩
  · exact le_max_of_le_left (mul_nonneg (le_max_of_le_left (hA1.K_nonneg j)) (by positivity))
  · obtain ⟨U, hU, hSU, hfU⟩ := hB.smooth
    exact hfU.mono hSU
  · have h := hA.raw_bound j (show t ∈ Ioi (0 : ℝ) from ht)
    have hm : 0 ≤ min (t ^ 2) 1 := le_min (sq_nonneg t) zero_le_one
    refine h.trans ?_
    calc _ = (max (K₁ j) (K₂ j + SymW.Kone j) * (64 * (C₀ + 1))) * min (t ^ 2) 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hm
  · have h := hB.raw_bound j (show t ∈ Ioi (0 : ℝ) from ht)
    have hm : 0 ≤ min 1 ((t ^ 8)⁻¹) := le_min zero_le_one (inv_nonneg.mpr (pow_nonneg ht.le 8))
    have e : (fun u => hhatR u - 0) = hhatR := by funext u; simp
    rw [e]
    refine h.trans ?_
    calc _ = (max (K₁ j + SymW.Kone j) (K₂ j) * (2 + C₀)) * min 1 ((t ^ 8)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hm

/-! ### 3. Transfer to `L`-symbol: `I_osc^{ĥ,D^{CE}}(L̃) / I_fl^{ĥ}(L̃) - 1 ∈ SymW [3δ_L/2, ∞) (pw M_R (-1) 0)` -/

lemma hhatIoscD_div_uctIflHhat {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (c : ℝ) {u : ℝ} (hu : 0 < u) :
    hhatIoscD h c u / uctIflHhat u =
      Real.exp (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) (c ^ (-(1 / 4 : ℝ))) (tau0 u)) * hhatR (tau0 u) := by
  have ht : 0 < tau0 u := tau0_pos hu
  have hm : uctM (tau0 u) = u := ceEll_tau0 hu
  have hr := hhatR_eq_div ht
  rw [hm] at hr
  unfold hhatIoscD
  rw [mul_div_assoc, hr]

/-- **`R_ĥ - 1` as a uniform `L`-symbol** (Lemma FCT.7b (c), fourth bullet):
for `K₄ ≥ 1` and `h : FctWarpSolveStmtK .ce K4`,
`L ↦ I_osc^{ĥ,D^{CE}}(L̃) / I_fl^{ĥ}(L̃) - 1 = e^{v(τ₀(L̃))} r_ĥ(τ₀(L̃)) - 1`
obeys `SymW (Ici (3/2 * physDelta c)) (pw M_R (-1) 0) K_R` uniformly for `c ≥ c₀`. -/
theorem hhatR_L_symW {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) :
    ∃ (c₀ MR : ℝ) (KR : ℕ → ℝ), 0 ≤ MR ∧ ∀ {c : ℝ}, c₀ ≤ c →
      SymW (Ici (3 / 2 * physDelta c)) (pw MR (-1) 0) KR
        (fun x => hhatIoscD h c (x - physShift (-1) c) / uctIflHhat (x - physShift (-1) c) - 1) := by
  obtain ⟨PR, hPR0, hRsm, hR2, hR8⟩ := hhatR_t_symbol
  obtain ⟨lam, hlam, hlam1, hlamb⟩ := tau0_three_quarter_ge
  obtain ⟨τV, KV, hτV, hτV20, hKV, hV⟩ := expV_symW .ce K4 hK4
  obtain ⟨Cα, c₁, hwz⟩ := fctWarpZeroK_of_solve .ce h
  obtain ⟨cs, a₀, a₁, hcs, ha₀, hsc⟩ := physDatum_scalesK .ce (fun ε c => ctDelta5 ε c) ⟨0, 0, fun ε c _ _ => by simp⟩
  set δ0 : ℝ := min (min 1 (min τV (1 / 100))) (1 / (|Cα| + 1)) with hδ0def
  have hδ0 : 0 < δ0 := lt_min (lt_min one_pos (lt_min hτV (by norm_num))) (by positivity)
  set P : ℕ → ℝ := fun j => max (PR j) (max (KV j * 256 / lam ^ 2) (KV j * 256)) with hP
  have hP0 : ∀ j, 0 ≤ P j := fun j => le_max_of_le_left (hPR0 j)
  obtain ⟨M, hM0, hT⟩ := tTransfer_usym P hP0 1 zero_le_one
  set c_base : ℝ := max (max cs c₁) ((δ0⁻¹) ^ 12)
  set H : ℝ → Prop := fun c => c_base ≤ c
  have hsc' : ∀ c, H c → 0 < physDelta c ∧ |physShift (-1) c| ≤ 3 / 2 * physDelta c / 2 ∧ 6 * physDelta c ≤ 1 := by
    intro c hc
    have hcs' : cs ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
    obtain ⟨h0, -, hs, -, -, -, -, -, h6⟩ := hsc (-1) c rfl hcs'
    exact ⟨h0, hs, h6⟩
  let tm : ℝ → ℝ := fun c => tau0 (3 / 4 * physDelta c)
  let φR : ℝ → GPar := fun c => ⟨hhatR, 1, 0, physShift (-1) c, 3 / 2 * physDelta c, tm c⟩
  let φE : ℝ → GPar := fun c =>
    ⟨fun t => Real.exp (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) (c ^ (-(1 / 4 : ℝ))) t),
      1, 1, physShift (-1) c, 3 / 2 * physDelta c, tm c⟩
  have hbasic : ∀ c, H c → 0 < 3 / 2 * physDelta c ∧ 3 / 2 * physDelta c ≤ 1 / 2 ∧
      |physShift (-1) c| ≤ 3 / 2 * physDelta c / 2 ∧ tm c ≤ tau0 (3 / 2 * physDelta c / 2) := by
    intro c hc
    obtain ⟨h0, hs, h6⟩ := hsc' c hc
    exact ⟨by linarith, by linarith, hs, le_of_eq (by simp only [tm]; congr 1; ring)⟩
  have hGR : ∀ c, H c → GHyp P 1 (φR c) := by
    intro c hc
    obtain ⟨h1, h2, h3, h4⟩ := hbasic c hc
    refine ⟨hRsm, h1, h2, h3, (by show |(0 : ℝ) - 1| ≤ 1; norm_num), h4, fun j t ht => ?_, fun j t ht => ?_⟩
    · have ht0 : 0 < t := lt_of_lt_of_le (tau0_pos (by linarith [(hsc' c hc).1])) ht
      have hm : 0 ≤ min (t ^ 2) 1 := le_min (sq_nonneg t) zero_le_one
      exact (hR2 j t ht0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)
    · have ht0 : 0 < t := lt_of_lt_of_le (tau0_pos (by linarith [(hsc' c hc).1])) ht
      have hm : 0 ≤ min 1 ((t ^ 8)⁻¹) := le_min zero_le_one (inv_nonneg.mpr (pow_nonneg ht0.le 8))
      exact (hR8 j t ht0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)
  have hGE : ∀ c, H c → GHyp P 1 (φE c) := by
    intro c hc
    obtain ⟨h1, h2, h3, h4⟩ := hbasic c hc
    have hcδ : (δ0⁻¹) ^ 12 ≤ c := (le_max_right _ _).trans hc
    have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hcδ
    have hc₁ : c₁ ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
    obtain ⟨x, hx0, hx12, hτ₁x, hc23⟩ := rpow_scales hc0
    set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁
    have hxδ : x ≤ δ0 := by
      have h1' : x ^ 12 ≤ δ0 ^ 12 := by
        have : x ^ 12 = c⁻¹ := by field_simp; linarith
        rw [this]
        have h2' : 0 < (δ0⁻¹) ^ 12 := by positivity
        calc c⁻¹ ≤ ((δ0⁻¹) ^ 12)⁻¹ := inv_anti₀ h2' hcδ
          _ = δ0 ^ 12 := by rw [inv_pow, inv_inv]
      exact le_of_pow_le_pow_left₀ (by norm_num) hδ0.le h1'
    have hx1 : x ≤ 1 := hxδ.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hxτV : x ≤ τV := hxδ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hx100 : x ≤ 1 / 100 := hxδ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hxK : x ≤ 1 / (|Cα| + 1) := hxδ.trans (min_le_right _ _)
    have hτ₁pos : 0 < τ₁ := by rw [hτ₁x]; positivity
    have hτ₁le_x : τ₁ ≤ x := by rw [hτ₁x]; exact pow_le_of_le_one hx0.le hx1 (by norm_num)
    have hτ₁V : τ₁ ≤ τV := hτ₁le_x.trans hxτV
    have hτ₁1 : τ₁ ≤ 1 := hτ₁le_x.trans hx1
    have hτ₁8 : τ₁ ≤ 1 / 8 := hτ₁le_x.trans (by linarith)
    have hτ₁eq : τ₁ ^ 4 * c = 1 := by rw [hτ₁x, ← pow_mul]; exact hx12
    have hαle : |fctWarpAlphaK .ce h (-1) c| ≤ τ₁ ^ 2 := by
      refine (hwz (-1) c rfl hc₁).2.trans ?_
      rw [hc23, hτ₁x, ← pow_mul]
      have hK1 : |Cα| * x ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hxK
        nlinarith [abs_nonneg Cα]
      have hx6 : 0 < x ^ 6 := by positivity
      calc Cα * x ^ 8 ≤ |Cα| * x ^ 8 := by gcongr; exact le_abs_self _
        _ = (|Cα| * x ^ 2) * x ^ 6 := by ring
        _ ≤ 1 * x ^ 6 := by
            gcongr
            nlinarith [abs_nonneg Cα, pow_pos hx0 2, mul_le_mul_of_nonneg_right hK1 hx0.le]
        _ = x ^ (3 * 2) := by ring
    have htm : lam * τ₁ ≤ tau0 (3 / 4 * physDelta c) := hlamb τ₁ hτ₁pos hτ₁8
    have htm0 : 0 < tau0 (3 / 4 * physDelta c) := lt_of_lt_of_le (by positivity) htm
    have hV0 := hV hc0 hτ₁pos hτ₁V hτ₁eq hαle
    have hVs := hV0.mono_set (S' := Ici (tau0 (3 / 4 * physDelta c))) (fun t ht => lt_of_lt_of_le htm0 ht)
    have hS : ∀ y ∈ Ici (tau0 (3 / 4 * physDelta c)), lam * τ₁ ≤ y := fun y hy => htm.trans hy
    refine ⟨?_, h1, h2, h3, (by show |(1 : ℝ) - 1| ≤ 1; norm_num), h4, fun j t ht => ?_, fun j t ht => ?_⟩
    · obtain ⟨U, hU, hSU, hfU⟩ := hV0.smooth
      exact ((hfU.mono hSU).add (contDiffOn_const (c := (1 : ℝ)))).congr (fun t _ => by ring)
    · have hb := (raw_min_of_symW (le_refl 2) (by norm_num) hτ₁pos hτ₁1 hlam hlam1 hVs hS j
        (show t ∈ Set.Ici _ from ht)).1
      have hm : 0 ≤ min (t ^ 2) 1 := le_min (sq_nonneg t) zero_le_one
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hm)
    · have hb := (raw_min_of_symW (le_refl 2) (by norm_num) hτ₁pos hτ₁1 hlam hlam1 hVs hS j
        (show t ∈ Set.Ici _ from ht)).2
      have hm : 0 ≤ min 1 ((t ^ 8)⁻¹) :=
        le_min zero_le_one (inv_nonneg.mpr (pow_nonneg (le_of_lt (lt_of_lt_of_le htm0 ht)) 8))
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hm)
  set S : ℝ → Set ℝ := fun c => Ici (3 / 2 * physDelta c)
  have hSpos : ∀ c, H c → ∀ x ∈ S c, 0 < x := fun c hc x hx => lt_of_lt_of_le (hbasic c hc).1 hx
  let fR : ℝ → ℝ → ℝ := fun c x => hhatR (tau0 (x - physShift (-1) c))
  let fE : ℝ → ℝ → ℝ := fun c x =>
    Real.exp (vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) (c ^ (-(1 / 4 : ℝ))) (tau0 (x - physShift (-1) c)))
  have XR : USym H S (fun _ => pw M (-1) 0) (fun c x => fR c x - 1) := hT.comap φR hGR
  have XE : USym H S (fun _ => pw M (-1) 0) (fun c x => fE c x - 1) := hT.comap φE hGE
  have fRu : USym H S (fun _ _ => 1 + M) fR := by
    have a1 := (USym.const (H := H) (S := S) hSpos (fun _ => (1 : ℝ))).of_le (w' := fun _ _ => 1 + M)
      (fun c hc x hx => by simp only [abs_one]; linarith)
    have a2 := XR.of_le (w' := fun _ _ => 1 + M) (fun c hc x hx => by
      have := pw_const_le (M := M) (α := -1) (β := 0) hM0 (by norm_num) le_rfl (hSpos c hc x hx)
      linarith)
    exact (a1.add a2).congr (U := fun _ => univ) (fun _ _ => isOpen_univ) (fun _ _ => subset_univ _)
      (fun _ _ _ _ => by simp only; ring)
  set M' : ℝ := M + (1 + M) * M with hM'
  have hM'0 : 0 ≤ M' := by positivity
  have T1 := XR.of_le (w' := fun _ => pw M' (-1) 0) (fun c hc x hx =>
    pw_le_pw (by rw [hM']; nlinarith) hM0 le_rfl le_rfl (hSpos c hc x hx))
  have T2 := (fRu.mul XE).of_le (w' := fun _ => pw M' (-1) 0) (fun c hc x hx => by
    show (1 + M) * pw M (-1) 0 x ≤ pw M' (-1) 0 x
    rw [pw_smul]
    exact pw_le_pw (by rw [hM']; nlinarith) (by positivity) le_rfl le_rfl (hSpos c hc x hx))
  have hsum := T1.add T2
  have hfin := hsum.congr (U := fun c => Ioi (physShift (-1) c)) (fun _ _ => isOpen_Ioi)
    (fun c hc x hx => by
      have := (hsc' c hc).2.1
      have h0 := (hsc' c hc).1
      have hx' : 3 / 2 * physDelta c ≤ x := hx
      show physShift (-1) c < x
      linarith [(abs_le.mp this).2])
    (g := fun c x => hhatIoscD h c (x - physShift (-1) c) / uctIflHhat (x - physShift (-1) c) - 1)
    (fun c hc x hx => by
      have hxs : 0 < x - physShift (-1) c := sub_pos.mpr hx
      simp only [fR, fE]
      rw [hhatIoscD_div_uctIflHhat h c hxs]
      ring)
  obtain ⟨K, hK⟩ := hfin
  exact ⟨c_base, M', K, hM'0, fun {c} hc => hK c hc⟩

/-- info: 'FormalResearch.SignUncertainty.FctSym.hhatR_t_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.FctSym.hhatR_t_symbol

/-- info: 'FormalResearch.SignUncertainty.FctSym.hhatR_L_symW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.FctSym.hhatR_L_symW

/-- info: 'FormalResearch.SignUncertainty.FctSym.hhatF_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.FctSym.hhatF_sym

end FormalResearch.SignUncertainty.FctSym
