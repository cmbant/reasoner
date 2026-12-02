/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatStmtA
public import FormalResearch.SignUncertainty.FctHhatBCore
public import FormalResearch.SignUncertainty.FctHhatRatioB

/-!
# The `ĥ` macroscopic band, regime B: the lower bound in the statement's form (`fct:hhat-mac`; component (D) of `main_ce`)

`hhatStmtB`: there are `C, c₀` such that for `R̃(τ_a) ≤ L ≤ ¼ log c`

`c⁻¹ γ (I_fl^{ĥ}(L̃) - I_osc^{ĥ,D}(L̃)) - C c⁻¹ I_fl^{ĥ}(L)(c⁻² L⁻² + c⁻¹ e^L) ≤ Re h_norm^{ĥ,warp}(L)` (the paper's error).

It combines `hhatBCore` (the saddle estimate with the exact main term `√π (cu)^{-1/2} e^{-u}`), the identification of the saddle modulus with the datum
(`hhatRatioB`, relative error `(1+s)²/c`) and the pure algebra `hhatB_assemble`; the extra terms are absorbed using `L ≤ log(1+πs/2) + D`
(so `L ≲ 1 + s` and `(1+s)^3 I_osc^{ĥ,D} = O(1)` by the decay `e^{-πτ}` of the datum).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Real
open scoped Real
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
  FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- `(1+s)^5 e^{-πs/2} ≤ 120 e`. -/
lemma hhat_poly_exp_le {s : ℝ} (hs : 0 ≤ s) : (1 + s) ^ 5 * Real.exp (-(π * s / 2)) ≤ 120 * Real.exp 1 := by
  have h1 := Real.pow_div_factorial_le_exp (1 + s) (by linarith only [hs]) 5
  have h2 : Real.exp (-(π * s / 2)) ≤ Real.exp (-s) :=
    Real.exp_le_exp.mpr (by nlinarith only [Real.pi_gt_three, hs])
  have h3 : Real.exp (1 + s) * Real.exp (-s) = Real.exp 1 := by rw [← Real.exp_add]; congr 1; ring
  have h4 : (1 + s) ^ 5 ≤ 120 * Real.exp (1 + s) := by
    have : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [this, div_le_iff₀ (by norm_num)] at h1
    linarith only [h1]
  calc (1 + s) ^ 5 * Real.exp (-(π * s / 2)) ≤ (120 * Real.exp (1 + s)) * Real.exp (-s) :=
        mul_le_mul h4 h2 (Real.exp_pos _).le (by positivity)
    _ = 120 * Real.exp 1 := by rw [mul_assoc, h3]

/-- `¼ log c ≤ 5 c^{1/20}` for `c ≥ 1`. -/
lemma log_quarter_le {c : ℝ} (hc : 1 ≤ c) : 1 / 4 * Real.log c ≤ 5 * c ^ (1 / 20 : ℝ) := by
  have := Real.log_le_rpow_div (x := c) (ε := 1 / 20) (by linarith only [hc]) (by norm_num)
  have e : c ^ (1 / 20 : ℝ) / (1 / 20) = 20 * c ^ (1 / 20 : ℝ) := by field_simp
  linarith only [this, e]

/-- The decay of the oscillation datum: `I_osc^{ĥ}(u) ≤ α_osc π² ((1+τ²)/τ) e^{-πτ}`, `τ = τ₀(u)`. -/
lemma uctIoscH_decay {u : ℝ} (hu : 0 < u) :
    uctIoscH u ≤ uctAlphaOsc * π ^ 2 * ((1 + tau0 u ^ 2) / tau0 u) * Real.exp (-(π * tau0 u)) := by
  have hτ := tau0_pos hu
  set τ := tau0 u with hτdef
  have hM : τ / (1 + τ ^ 2) ≤ uctMderiv τ := by
    have h1 := deriv_uctM_ge hτ
    rw [deriv_uctM_eq hτ, ← FctSym.uctMderiv_eq_mPrime hτ] at h1
    exact h1
  have hM0 : 0 < τ / (1 + τ ^ 2) := by positivity
  have hch : Real.exp (π * τ / 2) / 2 ≤ Real.cosh (π * τ / 2) := by
    rw [Real.cosh_eq]
    have := Real.exp_pos (-(π * τ / 2))
    linarith only [this]
  have hc2 : Real.exp (π * τ) ≤ 4 * Real.cosh (π * τ / 2) ^ 2 := by
    have h1 : (Real.exp (π * τ / 2) / 2) ^ 2 ≤ Real.cosh (π * τ / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hch 2
    have h2 : Real.exp (π * τ) = Real.exp (π * τ / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2]; nlinarith only [h1]
  unfold uctIoscH uctAlphaOsc
  rw [← hτdef, uctHCE_one_add_re]
  have hα : 0 ≤ |uctCAi| * Real.sqrt (π / 3) := by positivity
  have hcp : 0 < Real.cosh (π * τ / 2) := Real.cosh_pos _
  calc |uctCAi| * Real.sqrt (π / 3) * (π ^ 2 / (4 * Real.cosh (π * τ / 2) ^ 2)) / uctMderiv τ
      ≤ |uctCAi| * Real.sqrt (π / 3) * (π ^ 2 * (Real.exp (π * τ))⁻¹) / (τ / (1 + τ ^ 2)) := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hc2 (by positivity : 0 ≤ π ^ 2 * (Real.exp (π * τ))⁻¹)
        have e : π ^ 2 * (Real.exp (π * τ))⁻¹ * Real.exp (π * τ) = π ^ 2 := by field_simp
        nlinarith only [this, e]
    _ = _ := by rw [Real.exp_neg]; field_simp

/-- **Algebraic assembly of regime B** (pure algebra). -/
lemma hhatB_assemble {c κ γ I D RJ S X EB Kη w Cb A1 A2 A3 Y t3 : ℝ}
    (hc : 0 < c) (hκ : 0 < κ) (hγ1 : γ ≤ 1) (hI0 : 0 ≤ I) (hD0 : 0 ≤ D)
    (hcore : X - (S + Cb * EB) ≤ RJ) (hX : κ * X = c⁻¹ * I) (hS : κ * S ≤ (1 + Kη * w) * (c⁻¹ * D))
    (h1γ : 1 - γ ≤ A1 * t3) (hP2 : Kη * w * (c⁻¹ * D) ≤ A2 * Y) (hP3 : κ * (Cb * EB) ≤ A3 * Y)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hY : 0 ≤ Y) (ht3 : 0 ≤ t3) :
    c⁻¹ * γ * (I - D) - (A1 + A2 + A3) * (Y + t3 * (c⁻¹ * D)) ≤ κ * RJ := by
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  have h1 : κ * X - κ * (S + Cb * EB) ≤ κ * RJ := by
    have := mul_le_mul_of_nonneg_left hcore hκ.le
    linarith only [this]
  have h2 : c⁻¹ * γ * (I - D) ≤ c⁻¹ * (I - D) + (1 - γ) * (c⁻¹ * D) := by
    have : 0 ≤ (1 - γ) * (c⁻¹ * I) := mul_nonneg (by linarith only [hγ1]) (by positivity)
    nlinarith only [this]
  have h3 : (1 - γ) * (c⁻¹ * D) ≤ A1 * (t3 * (c⁻¹ * D)) := by
    have := mul_le_mul_of_nonneg_right h1γ (by positivity : 0 ≤ c⁻¹ * D)
    linarith only [this]
  have hD1 : 0 ≤ t3 * (c⁻¹ * D) := by positivity
  have hAY : 0 ≤ A1 * Y := mul_nonneg hA1 hY
  have hA2D : 0 ≤ A2 * (t3 * (c⁻¹ * D)) := mul_nonneg hA2 hD1
  have hA3D : 0 ≤ A3 * (t3 * (c⁻¹ * D)) := mul_nonneg hA3 hD1
  nlinarith only [h1, h2, h3, hX, hS, hP2, hP3, hAY, hA2D, hA3D]

/-- The error terms of the saddle estimate, times `c^{-1/2}(1+L)`, are `O(c⁻²)`. -/
lemma hhat_EB_le {c L u s Kl τa : ℝ} (hc : 1 ≤ c) (hL : 0 < L) (hLc : L ≤ 5 * c ^ (1 / 20 : ℝ)) (hu : u ≤ L + 1) (hu0 : 0 < u)
    (hs : τa ≤ s) (hτa : 0 < τa) (hLs : L ≤ Kl * s) (hKl : 0 ≤ Kl) :
    c ^ (-(1 / 2 : ℝ)) * (c ^ (-(8 / 5 : ℝ)) + c ^ (-(2 : ℝ)) * (1 + u) ^ 6 + c ^ (-(3 / 2 : ℝ)) / s) * (1 + L) ≤
      (6 + 6 * 7 ^ 6 + (1 + Kl) * (1 + 1 / τa)) * c ^ (-(2 : ℝ)) := by
  have hc0 : 0 < c := by linarith only [hc]
  have hs0 : 0 < s := lt_of_lt_of_le hτa hs
  set g : ℝ := c ^ (1 / 20 : ℝ) with hg
  have hg1 : 1 ≤ g := Real.one_le_rpow hc (by norm_num)
  have hc2 : 0 < c ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have e1 : c ^ (-(1 / 2 : ℝ)) * c ^ (-(8 / 5 : ℝ)) = c ^ (-(2 : ℝ)) * c ^ (-(1 / 10 : ℝ)) := by
    rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; congr 1; norm_num
  have e3 : c ^ (-(1 / 2 : ℝ)) * c ^ (-(3 / 2 : ℝ)) = c ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hc0]; congr 1; norm_num
  have e2 : c ^ (-(1 / 2 : ℝ)) * c ^ (-(2 : ℝ)) = c ^ (-(2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := mul_comm _ _
  have hL1 : 1 + L ≤ 6 * g := by linarith only [hLc, hg1]
  have hu1 : 1 + u ≤ 7 * g := by linarith only [hu, hLc, hg1]
  have hcn1 : c ^ (-(1 / 10 : ℝ)) * g ≤ 1 := by
    rw [hg, ← Real.rpow_add hc0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hc (by norm_num)
  have hcn2 : c ^ (-(1 / 2 : ℝ)) * g ^ 7 ≤ 1 := by
    rw [hg, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hc (by norm_num)
  have hL0 : 0 ≤ 1 + L := by linarith only [hL]
  -- the three terms
  have t1 : c ^ (-(1 / 2 : ℝ)) * c ^ (-(8 / 5 : ℝ)) * (1 + L) ≤ 6 * c ^ (-(2 : ℝ)) := by
    rw [e1]
    have : c ^ (-(1 / 10 : ℝ)) * (1 + L) ≤ 6 := by
      calc c ^ (-(1 / 10 : ℝ)) * (1 + L) ≤ c ^ (-(1 / 10 : ℝ)) * (6 * g) :=
            mul_le_mul_of_nonneg_left hL1 (Real.rpow_nonneg hc0.le _)
        _ = 6 * (c ^ (-(1 / 10 : ℝ)) * g) := by ring
        _ ≤ 6 * 1 := by gcongr
        _ = 6 := by norm_num
    nlinarith only [this, hc2, mul_le_mul_of_nonneg_left this hc2.le]
  have t2 : c ^ (-(1 / 2 : ℝ)) * (c ^ (-(2 : ℝ)) * (1 + u) ^ 6) * (1 + L) ≤ 6 * 7 ^ 6 * c ^ (-(2 : ℝ)) := by
    have h6 : (1 + u) ^ 6 ≤ (7 * g) ^ 6 := pow_le_pow_left₀ (by linarith only [hu0]) hu1 6
    calc c ^ (-(1 / 2 : ℝ)) * (c ^ (-(2 : ℝ)) * (1 + u) ^ 6) * (1 + L)
        ≤ c ^ (-(1 / 2 : ℝ)) * (c ^ (-(2 : ℝ)) * (7 * g) ^ 6) * (6 * g) := by
          gcongr
      _ = 6 * 7 ^ 6 * c ^ (-(2 : ℝ)) * (c ^ (-(1 / 2 : ℝ)) * g ^ 7) := by ring
      _ ≤ 6 * 7 ^ 6 * c ^ (-(2 : ℝ)) * 1 := by gcongr
      _ = _ := by ring
  have t3 : c ^ (-(1 / 2 : ℝ)) * (c ^ (-(3 / 2 : ℝ)) / s) * (1 + L) ≤ (1 + Kl) * (1 + 1 / τa) * c ^ (-(2 : ℝ)) := by
    have h1 : (1 + L) / s ≤ (1 + Kl) * (1 + 1 / τa) := by
      rw [div_le_iff₀ hs0]
      have : 1 + L ≤ (1 + Kl) * (1 + s) := by nlinarith only [hLs, hKl, hs0]
      have h2 : (1 + Kl) * (1 + s) ≤ (1 + Kl) * (1 + 1 / τa) * s := by
        have : 1 + s ≤ (1 + 1 / τa) * s := by
          have : 1 ≤ s / τa := by rw [le_div_iff₀ hτa]; linarith only [hs]
          have e : (1 + 1 / τa) * s = s + s / τa := by field_simp
          rw [e]; linarith only [this]
        nlinarith only [this, hKl]
      linarith only [this, h2]
    calc c ^ (-(1 / 2 : ℝ)) * (c ^ (-(3 / 2 : ℝ)) / s) * (1 + L) = c ^ (-(2 : ℝ)) * ((1 + L) / s) := by
          rw [← e3]; field_simp
      _ ≤ c ^ (-(2 : ℝ)) * ((1 + Kl) * (1 + 1 / τa)) := mul_le_mul_of_nonneg_left h1 hc2.le
      _ = _ := by ring
  have : c ^ (-(1 / 2 : ℝ)) * (c ^ (-(8 / 5 : ℝ)) + c ^ (-(2 : ℝ)) * (1 + u) ^ 6 + c ^ (-(3 / 2 : ℝ)) / s) * (1 + L) =
      c ^ (-(1 / 2 : ℝ)) * c ^ (-(8 / 5 : ℝ)) * (1 + L) + c ^ (-(1 / 2 : ℝ)) * (c ^ (-(2 : ℝ)) * (1 + u) ^ 6) * (1 + L) +
        c ^ (-(1 / 2 : ℝ)) * (c ^ (-(3 / 2 : ℝ)) / s) * (1 + L) := by ring
  rw [this]
  nlinarith only [t1, t2, t3]

/-- `(1+s)^6 e^{-πs/2} ≤ 720 e`. -/
lemma hhat_poly6_exp_le {s : ℝ} (hs : 0 ≤ s) : (1 + s) ^ 6 * Real.exp (-(π * s / 2)) ≤ 720 * Real.exp 1 := by
  have h1 := Real.pow_div_factorial_le_exp (1 + s) (by linarith only [hs]) 6
  have h2 : Real.exp (-(π * s / 2)) ≤ Real.exp (-s) :=
    Real.exp_le_exp.mpr (by nlinarith only [Real.pi_gt_three, hs])
  have h3 : Real.exp (1 + s) * Real.exp (-s) = Real.exp 1 := by rw [← Real.exp_add]; congr 1; ring
  have h4 : (1 + s) ^ 6 ≤ 720 * Real.exp (1 + s) := by
    have : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [this, div_le_iff₀ (by norm_num)] at h1
    linarith only [h1]
  calc (1 + s) ^ 6 * Real.exp (-(π * s / 2)) ≤ (720 * Real.exp (1 + s)) * Real.exp (-s) :=
        mul_le_mul h4 h2 (Real.exp_pos _).le (by positivity)
    _ = 720 * Real.exp 1 := by rw [mul_assoc, h3]

/-- `¼ log c ≤ 10 c^{1/40}` for `c ≥ 1`. -/
lemma log_quarter_le40 {c : ℝ} (hc : 1 ≤ c) : 1 / 4 * Real.log c ≤ 10 * c ^ (1 / 40 : ℝ) := by
  have := Real.log_le_rpow_div (x := c) (ε := 1 / 40) (by linarith only [hc]) (by norm_num)
  have e : c ^ (1 / 40 : ℝ) / (1 / 40) = 40 * c ^ (1 / 40 : ℝ) := by field_simp
  linarith only [this, e]

/-- Sharp regime-B error absorption: the sharp `hhatBCore_sharp` error, times `c^{-1/2}(1+L) e^L`, is `O(c⁻²)`. -/
lemma hhat_EB_sharp_le {c L u s Kl τa Dg : ℝ} (hc : 1 ≤ c) (hL : 0 < L)
    (hLc : L ≤ 10 * c ^ (1 / 40 : ℝ)) (hExpC : Real.exp L ≤ c ^ (1 / 4 : ℝ))
    (hExpS : Real.exp L ≤ Real.exp Dg * (1 + π / 2) * (1 + s))
    (hu : u ≤ L + 1) (hu0 : 0 < u) (hs : τa ≤ s) (hτa : 0 < τa) (hLs : L ≤ Kl * s) (hKl : 0 ≤ Kl) :
    c ^ (-(1 / 2 : ℝ)) * (c ^ (-(9 / 5 : ℝ)) + c ^ (-(2 : ℝ)) * (1 + u) ^ 6 +
        Real.exp (-(π / 4) * s) * c ^ (-(3 / 2 : ℝ)) / s) * (1 + L) * Real.exp L ≤
      (11 + 11 * 12 ^ 6 + (1 + Kl) * (1 + 1 / τa) * Real.exp Dg * (1 + π / 2) * 2) * c ^ (-(2 : ℝ)) := by
  have hc0 : 0 < c := by linarith only [hc]
  have hs0 : 0 < s := lt_of_lt_of_le hτa hs
  set g : ℝ := c ^ (1 / 40 : ℝ) with hg
  have hg1 : 1 ≤ g := Real.one_le_rpow hc (by norm_num)
  have hc2 : 0 < c ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have e1 : c ^ (-(1 / 2 : ℝ)) * c ^ (-(9 / 5 : ℝ)) = c ^ (-(2 : ℝ)) * c ^ (-(3 / 10 : ℝ)) := by
    rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; congr 1; norm_num
  have e3 : c ^ (-(1 / 2 : ℝ)) * c ^ (-(3 / 2 : ℝ)) = c ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_add hc0]; congr 1; norm_num
  have hL1 : 1 + L ≤ 11 * g := by linarith only [hLc, hg1]
  have hu1 : 1 + u ≤ 12 * g := by linarith only [hu, hLc, hg1]
  have hcn1 : c ^ (-(3 / 10 : ℝ)) * g * c ^ (1 / 4 : ℝ) ≤ 1 := by
    rw [hg, ← Real.rpow_add hc0, ← Real.rpow_add hc0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hc (by norm_num)
  have hcn2 : c ^ (-(1 / 2 : ℝ)) * g ^ 7 * c ^ (1 / 4 : ℝ) ≤ 1 := by
    rw [hg, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0, ← Real.rpow_add hc0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hc (by norm_num)
  have hL0 : 0 ≤ 1 + L := by linarith only [hL]
  have hExpL0 : 0 ≤ Real.exp L := (Real.exp_pos L).le
  -- Term 1: `c^{-1/2} c^{-9/5} (1+L) e^L ≤ 11 c^{-2}`
  have t1 : c ^ (-(1 / 2 : ℝ)) * c ^ (-(9 / 5 : ℝ)) * (1 + L) * Real.exp L ≤ 11 * c ^ (-(2 : ℝ)) := by
    rw [e1]
    have h1 : c ^ (-(3 / 10 : ℝ)) * (1 + L) * Real.exp L ≤ 11 := by
      calc c ^ (-(3 / 10 : ℝ)) * (1 + L) * Real.exp L
          ≤ c ^ (-(3 / 10 : ℝ)) * (11 * g) * c ^ (1 / 4 : ℝ) := by gcongr
        _ = 11 * (c ^ (-(3 / 10 : ℝ)) * g * c ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 11 * 1 := by gcongr
        _ = 11 := by norm_num
    calc c ^ (-(2 : ℝ)) * c ^ (-(3 / 10 : ℝ)) * (1 + L) * Real.exp L
        = c ^ (-(2 : ℝ)) * (c ^ (-(3 / 10 : ℝ)) * (1 + L) * Real.exp L) := by ring
      _ ≤ c ^ (-(2 : ℝ)) * 11 := mul_le_mul_of_nonneg_left h1 hc2.le
      _ = 11 * c ^ (-(2 : ℝ)) := by ring
  -- Term 2: `c^{-1/2} c^{-2} (1+u)^6 (1+L) e^L ≤ 11 * 12^6 c^{-2}`
  have t2 : c ^ (-(1 / 2 : ℝ)) * (c ^ (-(2 : ℝ)) * (1 + u) ^ 6) * (1 + L) * Real.exp L ≤
      11 * 12 ^ 6 * c ^ (-(2 : ℝ)) := by
    have h6 : (1 + u) ^ 6 ≤ (12 * g) ^ 6 := pow_le_pow_left₀ (by linarith only [hu0]) hu1 6
    calc c ^ (-(1 / 2 : ℝ)) * (c ^ (-(2 : ℝ)) * (1 + u) ^ 6) * (1 + L) * Real.exp L
        ≤ c ^ (-(1 / 2 : ℝ)) * (c ^ (-(2 : ℝ)) * (12 * g) ^ 6) * (11 * g) * c ^ (1 / 4 : ℝ) := by gcongr
      _ = 11 * 12 ^ 6 * c ^ (-(2 : ℝ)) * (c ^ (-(1 / 2 : ℝ)) * g ^ 7 * c ^ (1 / 4 : ℝ)) := by ring
      _ ≤ 11 * 12 ^ 6 * c ^ (-(2 : ℝ)) * 1 := by gcongr
      _ = _ := by ring
  -- Term 3: `c^{-1/2} (e^{-(π/4)s} c^{-3/2}/s) (1+L) e^L ≤ ... c^{-2}`
  have t3 : c ^ (-(1 / 2 : ℝ)) * (Real.exp (-(π / 4) * s) * c ^ (-(3 / 2 : ℝ)) / s) * (1 + L) * Real.exp L ≤
      (1 + Kl) * (1 + 1 / τa) * Real.exp Dg * (1 + π / 2) * 2 * c ^ (-(2 : ℝ)) := by
    have h1 : (1 + L) / s ≤ (1 + Kl) * (1 + 1 / τa) := by
      rw [div_le_iff₀ hs0]
      have : 1 + L ≤ (1 + Kl) * (1 + s) := by nlinarith only [hLs, hKl, hs0]
      have h2 : (1 + Kl) * (1 + s) ≤ (1 + Kl) * (1 + 1 / τa) * s := by
        have : 1 + s ≤ (1 + 1 / τa) * s := by
          have : 1 ≤ s / τa := by rw [le_div_iff₀ hτa]; linarith only [hs]
          have e : (1 + 1 / τa) * s = s + s / τa := by field_simp
          rw [e]; linarith only [this]
        nlinarith only [this, hKl]
      linarith only [this, h2]
    have hse : (1 + s) * Real.exp (-(π / 4) * s) ≤ 2 := by
      have ha : 1 + s ≤ 2 * Real.exp (s / 2) := by
        have := Real.add_one_le_exp (s / 2); linarith
      have hb : Real.exp (s / 2) * Real.exp (-(π / 4) * s) ≤ 1 := by
        rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_gt_three, hs0])
      calc (1 + s) * Real.exp (-(π / 4) * s) ≤ 2 * Real.exp (s / 2) * Real.exp (-(π / 4) * s) :=
            mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
        _ = 2 * (Real.exp (s / 2) * Real.exp (-(π / 4) * s)) := by ring
        _ ≤ 2 * 1 := by gcongr
        _ = 2 := by norm_num
    have heS : Real.exp L * Real.exp (-(π / 4) * s) ≤ Real.exp Dg * (1 + π / 2) * 2 := by
      calc Real.exp L * Real.exp (-(π / 4) * s)
          ≤ Real.exp Dg * (1 + π / 2) * (1 + s) * Real.exp (-(π / 4) * s) :=
            mul_le_mul_of_nonneg_right hExpS (Real.exp_pos _).le
        _ = Real.exp Dg * (1 + π / 2) * ((1 + s) * Real.exp (-(π / 4) * s)) := by ring
        _ ≤ Real.exp Dg * (1 + π / 2) * 2 := by gcongr
    have hprod_eq : c ^ (-(1 / 2 : ℝ)) * (Real.exp (-(π / 4) * s) * c ^ (-(3 / 2 : ℝ)) / s) * (1 + L) * Real.exp L =
        c ^ (-(2 : ℝ)) * (((1 + L) / s) * (Real.exp L * Real.exp (-(π / 4) * s))) := by
      rw [← e3]; ring
    rw [hprod_eq]
    calc c ^ (-(2 : ℝ)) * (((1 + L) / s) * (Real.exp L * Real.exp (-(π / 4) * s)))
        ≤ c ^ (-(2 : ℝ)) * (((1 + Kl) * (1 + 1 / τa)) * (Real.exp Dg * (1 + π / 2) * 2)) := by
          gcongr
      _ = _ := by ring
  have hsum : c ^ (-(1 / 2 : ℝ)) * (c ^ (-(9 / 5 : ℝ)) + c ^ (-(2 : ℝ)) * (1 + u) ^ 6 +
        Real.exp (-(π / 4) * s) * c ^ (-(3 / 2 : ℝ)) / s) * (1 + L) * Real.exp L =
      c ^ (-(1 / 2 : ℝ)) * c ^ (-(9 / 5 : ℝ)) * (1 + L) * Real.exp L +
      c ^ (-(1 / 2 : ℝ)) * (c ^ (-(2 : ℝ)) * (1 + u) ^ 6) * (1 + L) * Real.exp L +
      c ^ (-(1 / 2 : ℝ)) * (Real.exp (-(π / 4) * s) * c ^ (-(3 / 2 : ℝ)) / s) * (1 + L) * Real.exp L := by ring
  rw [hsum]
  nlinarith only [t1, t2, t3]

set_option maxHeartbeats 6400000 in
/-- **Sharp regime B of the `ĥ` macroscopic band** (drops the `e^L` factor from `uctIflHhat L * c⁻¹`). -/
private theorem hhatStmtB_sharp_pos {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4) {τa : ℝ} (hτa : 0 < τa)
    (hτa8 : τa ≤ 1 / 8) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 2 ≤ c₀ ∧ ∀ {c L : ℝ}, c₀ ≤ c →
      farRK StripKernelChoice.ce K4 (-1) c (fctWarpAlphaK StripKernelChoice.ce h (-1) c) τa ≤ L → L ≤ 1 / 4 * Real.log c →
      0 < L ∧
      c⁻¹ * physGamma c (physShift (-1) c) L *
          (uctIflHhat (L - physShift (-1) c) - hhatIoscD h c (L - physShift (-1) c)) -
        C * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹)) ≤ (hhatWarpC h c L).re := by
  obtain ⟨KL, cP, hKL0, hcP16, hP⟩ := macPre StripKernelChoice.ce hK4 h (fctNcBoundsK_ce hK4 h) (warpMainStmtK_ce hK4 h)
  obtain ⟨Cb, cb, q, Dg, hCb0, hcb64, hq, hbcore⟩ := hhatBCore_sharp hK4 h hτa hτa8
  obtain ⟨Kη, cr, hKη0, hcr16, hratio⟩ := hhatRatioB hK4 h hτa
  obtain ⟨cB, hcB16, hbasic⟩ := mac_basic StripKernelChoice.ce K4 hK4 KL
  obtain ⟨cW, hcW60, hW⟩ := hhatWarpC_eq_phaseInt hK4 h
  obtain ⟨Kθ, hKθ⟩ := FctSym.ctTheta1_bound
  obtain ⟨τv, hτv0, hvb⟩ := vTotal_bounds StripKernelChoice.ce
  obtain ⟨Mv, hMv0, hvbd⟩ := hvb K4 hK4
  have hα0 := uctAlphaHhat_pos
  have hA : 0 < |uctCAi| := abs_pos.mpr uctCAi_ne
  obtain ⟨M1, -, hM1⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4) (η := min τv (1 / 20)) (by norm_num) (lt_min hτv0 (by norm_num))
  set Kl : ℝ := π / 2 + |Dg| / τa with hKl
  have hKl0 : 0 ≤ Kl := by rw [hKl]; positivity
  set AZ : ℝ := Real.exp Mv * uctAlphaOsc * π ^ 2 * (8 / τa) * (1 + Kl) * (Real.exp Dg * (1 + π / 2)) * (720 * Real.exp 1) with hAZ
  have hAZ0 : 0 ≤ AZ := by
    rw [hAZ]; unfold uctAlphaOsc; positivity
  set A1 : ℝ := 5 * π ^ 2 / 96 * (8 / q) ^ 3 with hA1
  have hA10 : 0 ≤ A1 := by rw [hA1]; positivity
  set A2 : ℝ := Kη * AZ / uctAlphaHhat with hA2
  have hA20 : 0 ≤ A2 := by rw [hA2]; positivity
  set Kt : ℝ := 11 + 11 * 12 ^ 6 + (1 + Kl) * (1 + 1 / τa) * Real.exp Dg * (1 + π / 2) * 2 with hKt
  have hKt0 : 0 ≤ Kt := by rw [hKt]; positivity
  set A3 : ℝ := (π * |uctCAi| / 4) * Cb * Kt / uctAlphaHhat with hA3
  have hA30 : 0 ≤ A3 := by rw [hA3]; positivity
  refine ⟨(A1 + A2 + A3) * (1 + AZ / uctAlphaHhat), max (max (max cP cb) (max cr cB)) (max (max cW M1) (max (|Kθ| + 1) 2)), by positivity, ?_, ?_⟩
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  intro c L hc hRτa hL4
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcP, hcb'⟩, ⟨hcr', hcB'⟩⟩, ⟨hcW', hM1c⟩, hcK, hc2⟩ := hc
  have hc0 : 0 < c := by linarith only [hc2]
  have hc1 : 1 ≤ c := by linarith only [hc2]
  set t : ℝ := c ^ (-(1 / 4 : ℝ)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hc0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  obtain ⟨hr2, hr6, hr8, hci, hr56⟩ := mac_rpow hc0 ht
  have hct : t ^ 4 * c = 1 := by rw [← hci, inv_mul_cancel₀ hc0.ne']
  obtain ⟨hL1b, hαb, -, -, -, -⟩ := hP (ε := -1) (ξ := 1) rfl hcP one_pos
  set L1 : ℝ := fctWarpL1K StripKernelChoice.ce h (-1) c with hL1def
  set α : ℝ := fctWarpAlphaK StripKernelChoice.ce h (-1) c with hαdef
  obtain ⟨hτD, hK4t, hL13, hα2⟩ := hbasic hcB' hL1b hαb
  have hadm : hhatAdm h K4 c L1 α := ⟨rfl, rfl, rfl⟩
  have hZ : Zp StripKernelChoice.ce K4 (-1) c α := ⟨hK4, Or.inr rfl, by linarith only [hc2, hcP, hcP16], hτD, hK4t, hαb⟩
  obtain ⟨s, hsa, hs2, hsL, hR1, hR2, hu8, hLq, hLlog, hbc⟩ := hbcore hZ hcb' hadm hL13 hRτa hL4
  obtain ⟨hu0, hR0, hτ1, hτ2, hrat⟩ := hratio hZ hcr' hadm hsa hs2 hsL
  set u : ℝ := L - ctTheta1 (-1) / c with hu
  have hs0 : 0 < s := lt_of_lt_of_le hτa hsa
  have hLpos : 0 < L := by linarith only [hLq, hq]
  refine ⟨hLpos, ?_⟩
  have hθ1 : |ctTheta1 (-1) / c| ≤ 1 := by
    rw [abs_div, abs_of_pos hc0, div_le_one hc0]
    have := (hKθ (-1)).trans (le_abs_self Kθ)
    linarith only [this, hcK]
  have huL : u ≤ L + 1 := by
    have := (abs_le.mp hθ1).1
    linarith only [this, hu]
  have hLc : L ≤ 10 * c ^ (1 / 40 : ℝ) := hL4.trans (log_quarter_le40 hc1)
  have hExpC : Real.exp L ≤ c ^ (1 / 4 : ℝ) := by
    calc Real.exp L ≤ Real.exp (1 / 4 * Real.log c) := Real.exp_le_exp.mpr hL4
      _ = Real.exp (Real.log c * (1 / 4 : ℝ)) := by ring_nf
      _ = c ^ (1 / 4 : ℝ) := (Real.rpow_def_of_pos hc0 (1 / 4 : ℝ)).symm
  have hExpS : Real.exp L ≤ Real.exp Dg * (1 + π / 2) * (1 + s) := by
    have h1 : Real.exp L ≤ (1 + π * s / 2) * Real.exp Dg := by
      calc Real.exp L ≤ Real.exp (Real.log (1 + π * s / 2) + Dg) := Real.exp_le_exp.mpr hLlog
        _ = Real.exp (Real.log (1 + π * s / 2)) * Real.exp Dg := Real.exp_add _ _
        _ = (1 + π * s / 2) * Real.exp Dg := by rw [Real.exp_log (by positivity)]
    have h2 : 1 + π * s / 2 ≤ (1 + π / 2) * (1 + s) := by nlinarith only [Real.pi_pos, hs0]
    calc Real.exp L ≤ (1 + π * s / 2) * Real.exp Dg := h1
      _ ≤ ((1 + π / 2) * (1 + s)) * Real.exp Dg := mul_le_mul_of_nonneg_right h2 (Real.exp_pos Dg).le
      _ = Real.exp Dg * (1 + π / 2) * (1 + s) := by ring
  have hLs : L ≤ Kl * s := by
    have h1 : Real.log (1 + π * s / 2) ≤ π * s / 2 := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + π * s / 2)
      linarith only [this]
    have h2 : |Dg| ≤ |Dg| / τa * s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hτa]; nlinarith only [abs_nonneg Dg, hsa]
    rw [hKl]; nlinarith only [hLlog, h1, h2, le_abs_self Dg, Real.pi_pos, hs0]
  -- the datum
  set τ : ℝ := tau0 u with hτdef
  have hDdef : hhatIoscD h c u = Real.exp (vTotal StripKernelChoice.ce K4 c α t τ) * uctIoscH u := rfl
  have hIoscnn : 0 ≤ uctIoscH u := by
    unfold uctIoscH
    rw [uctHCE_one_add_re]
    have := uctMderiv_pos (tau0_pos hu0)
    unfold uctAlphaOsc
    positivity
  have hD0 : 0 ≤ hhatIoscD h c u := by rw [hDdef]; positivity
  have hvle : Real.exp (vTotal StripKernelChoice.ce K4 c α t τ) ≤ Real.exp Mv := by
    refine Real.exp_le_exp.mpr ?_
    have := (abs_le.mp ((hvbd hc0 ht0 (hM1 c hM1c |>.trans (min_le_left _ _)) hct hαb).2.1 τ)).2
    have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
    nlinarith only [this, ht2, hMv0, sq_nonneg t]
  have hdec := uctIoscH_decay hu0
  rw [← hτdef] at hdec
  have hτ0 : 0 < τ := tau0_pos hu0
  have hτlb : τa / 2 ≤ τ := by linarith only [hτ1, hsa]
  -- `(1+s)^2 D (1+L) e^L ≤ AZ`
  have hZb : (1 + s) ^ 2 * hhatIoscD h c u * (1 + L) * Real.exp L ≤ AZ := by
    have h1 : (1 + τ ^ 2) / τ ≤ 8 * (1 + s) ^ 2 / τa := by
      rw [div_le_div_iff₀ hτ0 hτa]
      have : τ ≤ 2 * s := hτ2.le
      have h3 : 1 + τ ^ 2 ≤ 4 * (1 + s) ^ 2 := by nlinarith only [this, hτ0, hs0]
      nlinarith only [h3, hτlb, hτa, hτ0, mul_le_mul_of_nonneg_right h3 hτa.le, sq_nonneg (1 + s)]
    have h2 : Real.exp (-(π * τ)) ≤ Real.exp (-(π * s / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hτ1, Real.pi_pos])
    have h3 : 1 + L ≤ (1 + Kl) * (1 + s) := by nlinarith only [hLs, hKl0, hs0]
    have hαo : 0 ≤ uctAlphaOsc := by unfold uctAlphaOsc; positivity
    have hDb : hhatIoscD h c u ≤ Real.exp Mv * (uctAlphaOsc * π ^ 2 * (8 * (1 + s) ^ 2 / τa) * Real.exp (-(π * s / 2))) := by
      rw [hDdef]
      calc Real.exp (vTotal StripKernelChoice.ce K4 c α t τ) * uctIoscH u
          ≤ Real.exp Mv * (uctAlphaOsc * π ^ 2 * ((1 + τ ^ 2) / τ) * Real.exp (-(π * τ))) :=
            mul_le_mul hvle hdec hIoscnn (Real.exp_pos _).le
        _ ≤ _ := by gcongr
    have hp6 := hhat_poly6_exp_le hs0.le
    calc (1 + s) ^ 2 * hhatIoscD h c u * (1 + L) * Real.exp L
        ≤ (1 + s) ^ 2 * (Real.exp Mv * (uctAlphaOsc * π ^ 2 * (8 * (1 + s) ^ 2 / τa) * Real.exp (-(π * s / 2)))) *
            ((1 + Kl) * (1 + s)) * (Real.exp Dg * (1 + π / 2) * (1 + s)) := by
          gcongr
      _ = Real.exp Mv * uctAlphaOsc * π ^ 2 * (8 / τa) * (1 + Kl) * (Real.exp Dg * (1 + π / 2)) *
            ((1 + s) ^ 6 * Real.exp (-(π * s / 2))) := by ring
      _ ≤ _ := by
          rw [hAZ]
          exact mul_le_mul_of_nonneg_left hp6 (by unfold uctAlphaOsc; positivity)
  -- sizes of `L^{-1/2} e^{-L}`
  have hℓ0 : 0 < L ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hLpos _
  have hℓ1 : (1 + L)⁻¹ ≤ L ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hLpos.le, ← Real.sqrt_eq_rpow]
    apply inv_anti₀ (Real.sqrt_pos.mpr hLpos)
    have := Real.sq_sqrt hLpos.le
    nlinarith only [this, Real.sqrt_nonneg L, sq_nonneg (Real.sqrt L - 1)]
  have hIL : uctIflHhat L = uctAlphaHhat * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)) := by unfold uctIflHhat; ring
  set Y : ℝ := c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) with hY
  have hcn : c ^ (-2 : ℝ) = (c⁻¹) ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc0.le, Real.rpow_natCast, inv_pow]
  have hY0 : (c⁻¹) ^ 2 * (uctAlphaHhat * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L))) ≤ Y := by
    have e : c⁻¹ * uctIflHhat L * c⁻¹ = (c⁻¹) ^ 2 * (uctAlphaHhat * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L))) := by
      rw [hIL]; ring
    rw [hY, mul_add]
    have : 0 ≤ c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ)) := by
      unfold uctIflHhat; positivity
    linarith only [e, this]
  have hY00 : 0 ≤ Y := le_trans (by positivity) hY0
  have hdiv_le : ∀ X : ℝ, X * (1 + L) * Real.exp L ≤ AZ → X ≤ AZ * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)) := by
    intro X hX
    have h1 : X ≤ AZ * ((1 + L)⁻¹ * Real.exp (-L)) := by
      rw [Real.exp_neg, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith only [hX]
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hℓ1 (Real.exp_pos _).le) hAZ0)
  -- the three absorptions
  have hP2 : Kη * ((1 + s) ^ 2 / c) * (c⁻¹ * hhatIoscD h c u) ≤ A2 * Y := by
    have e : Kη * ((1 + s) ^ 2 / c) * (c⁻¹ * hhatIoscD h c u) = Kη * (c⁻¹) ^ 2 * ((1 + s) ^ 2 * hhatIoscD h c u) := by
      field_simp
    rw [e]
    have h1 : (1 + s) ^ 2 * hhatIoscD h c u ≤ AZ * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)) := hdiv_le _ hZb
    calc Kη * (c⁻¹) ^ 2 * ((1 + s) ^ 2 * hhatIoscD h c u) ≤ Kη * (c⁻¹) ^ 2 * (AZ * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = A2 * ((c⁻¹) ^ 2 * (uctAlphaHhat * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)))) := by rw [hA2]; field_simp
      _ ≤ A2 * Y := mul_le_mul_of_nonneg_left hY0 hA20
  have hEB := hhat_EB_sharp_le (c := c) (L := L) (u := u) (s := s) (Kl := Kl) (τa := τa) (Dg := Dg)
    hc1 hLpos hLc hExpC hExpS huL hu0 hsa hτa hLs hKl0
  have hP3 : π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) *
      (Cb * (c ^ (-(9 / 5 : ℝ)) + c ^ (-(2 : ℝ)) * (1 + u) ^ 6 + Real.exp (-(π / 4) * s) * c ^ (-(3 / 2 : ℝ)) / s)) ≤
      A3 * Y := by
    set EBx : ℝ := c ^ (-(9 / 5 : ℝ)) + c ^ (-(2 : ℝ)) * (1 + u) ^ 6 + Real.exp (-(π / 4) * s) * c ^ (-(3 / 2 : ℝ)) / s with hEBx
    have h1 : c ^ (-(1 / 2 : ℝ)) * EBx ≤ Kt * c ^ (-(2 : ℝ)) * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)) := by
      have h2 : c ^ (-(1 / 2 : ℝ)) * EBx ≤ Kt * c ^ (-(2 : ℝ)) * ((1 + L)⁻¹ * Real.exp (-L)) := by
        rw [Real.exp_neg, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have : c ^ (-(1 / 2 : ℝ)) * EBx * ((1 + L) * Real.exp L) = c ^ (-(1 / 2 : ℝ)) * EBx * (1 + L) * Real.exp L := by ring
        rw [this]; exact hEB
      exact h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hℓ1 (Real.exp_pos _).le) (by positivity))
    calc π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) * (Cb * EBx)
        = (π * |uctCAi| / 4) * Cb * (c ^ (-(1 / 2 : ℝ)) * EBx) := by ring
      _ ≤ (π * |uctCAi| / 4) * Cb * (Kt * c ^ (-(2 : ℝ)) * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = A3 * ((c⁻¹) ^ 2 * (uctAlphaHhat * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)))) := by rw [hA3, hcn]; field_simp
      _ ≤ A3 * Y := mul_le_mul_of_nonneg_left hY0 hA30
  -- the physical shift and `γ`
  have eγ : physGamma c (physShift (-1) c) L = 1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ := by
    unfold physGamma physShift
    change 1 - 5 * π ^ 2 / 96 * c⁻¹ ^ 2 * u ^ (-3 : ℝ) = _
    rw [Real.rpow_neg hu0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsh : L - physShift (-1) c = u := rfl
  have h1γ : 1 - (1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹) ≤ A1 * c⁻¹ := by
    have hu3 : (q / 8) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hu8 3
    have h5 : (u ^ 3)⁻¹ ≤ (8 / q) ^ 3 := by
      have : ((q / 8) ^ 3)⁻¹ = (8 / q) ^ 3 := by rw [← inv_pow, inv_div]
      rw [← this]; exact inv_anti₀ (by positivity) hu3
    have h6 : (c⁻¹) ^ 2 ≤ c⁻¹ := by
      rw [hci]
      calc (t ^ 4) ^ 2 = t ^ 8 := by ring
        _ ≤ t ^ 4 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
    rw [sub_sub_cancel, hA1]
    have : 0 ≤ 5 * π ^ 2 / 96 := by positivity
    calc 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ = 5 * π ^ 2 / 96 * ((c⁻¹) ^ 2 * (u ^ 3)⁻¹) := by ring
      _ ≤ 5 * π ^ 2 / 96 * (c⁻¹ * (8 / q) ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h6 h5 (by positivity) (by positivity)) this
      _ = _ := by ring
  have hγ1 : 1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ ≤ 1 := by
    have : 0 ≤ 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ := by positivity
    linarith only [this]
  -- the main term
  have hκ : 0 < π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) := by positivity
  have hX : π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) * (Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u))) =
      c⁻¹ * uctIflHhat u := by
    obtain ⟨h1, h2, -⟩ := rpow_helpers hc0 hu0
    have hπ : π ^ (3 / 2 : ℝ) = π * Real.sqrt π := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' Real.pi_pos.le (by norm_num)]; norm_num
    unfold uctIflHhat uctAlphaHhat
    rw [h2, hπ]
    calc π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) * (Real.sqrt π * (c ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) * Real.exp (-u)))
        = π * |uctCAi| / 4 * Real.sqrt π * (c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ))) * u ^ (-(1 / 2 : ℝ)) * Real.exp (-u) := by ring
      _ = _ := by rw [h1]; ring
  have hre : (hhatWarpC h c L).re = π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) * (hhatPhaseInt K4 c L1 α L).re := by
    rw [hW hcW', Complex.ofReal_re]
    field_simp
    rfl
  have hI0 : 0 ≤ uctIflHhat u := by unfold uctIflHhat; positivity
  have hfin := hhatB_assemble (c := c) (κ := π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)))
    (γ := 1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹) (I := uctIflHhat u) (D := hhatIoscD h c u)
    (RJ := (hhatPhaseInt K4 c L1 α L).re)
    (S := Real.sqrt (2 * π / (c * deriv (farRK StripKernelChoice.ce K4 (-1) c α) s)) * ‖hhatMacAmp K4 c L1 α s‖)
    (X := Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u)))
    (EB := c ^ (-(9 / 5 : ℝ)) + c ^ (-(2 : ℝ)) * (1 + u) ^ 6 + Real.exp (-(π / 4) * s) * c ^ (-(3 / 2 : ℝ)) / s) (Kη := Kη)
    (w := (1 + s) ^ 2 / c) (Cb := Cb) (A1 := A1) (A2 := A2) (A3 := A3) (Y := Y) (t3 := c⁻¹)
    hc0 hκ hγ1 hI0 hD0 hbc hX (by rw [hDdef]; exact hrat) h1γ hP2 hP3 hA10 hA20 hA30 hY00 (by positivity)
  have hDY : c⁻¹ * (c⁻¹ * hhatIoscD h c u) ≤ AZ / uctAlphaHhat * Y := by
    have h1 : hhatIoscD h c u ≤ AZ * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)) := by
      have : hhatIoscD h c u ≤ (1 + s) ^ 2 * hhatIoscD h c u := by
        have := mul_le_mul_of_nonneg_right (by nlinarith only [hs0] : (1 : ℝ) ≤ (1 + s) ^ 2) hD0
        linarith only [this]
      exact this.trans (hdiv_le _ hZb)
    have hαh := uctAlphaHhat_pos
    calc c⁻¹ * (c⁻¹ * hhatIoscD h c u) ≤ c⁻¹ * (c⁻¹ * (AZ * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)))) := by gcongr
      _ = AZ / uctAlphaHhat * ((c⁻¹) ^ 2 * (uctAlphaHhat * (L ^ (-(1 / 2 : ℝ)) * Real.exp (-L)))) := by field_simp
      _ ≤ AZ / uctAlphaHhat * Y := mul_le_mul_of_nonneg_left hY0 (by positivity)
  rw [hre, eγ, hsh]
  have hA0 : 0 ≤ A1 + A2 + A3 := by positivity
  have hm := mul_le_mul_of_nonneg_left hDY hA0
  nlinarith only [hfin, hm, hY00, mul_nonneg hA0 hY00]

/-- **Sharp regime B of the `ĥ` macroscopic band** (drops the `e^L` factor from `uctIflHhat L * c⁻¹`). -/
theorem hhatStmtB_sharp {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4) {τa : ℝ} (hτa : 0 < τa)
    (hτa8 : τa ≤ 1 / 8) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 2 ≤ c₀ ∧ ∀ {c L : ℝ}, c₀ ≤ c →
      farRK StripKernelChoice.ce K4 (-1) c (fctWarpAlphaK StripKernelChoice.ce h (-1) c) τa ≤ L → L ≤ 1 / 4 * Real.log c →
      c⁻¹ * physGamma c (physShift (-1) c) L *
          (uctIflHhat (L - physShift (-1) c) - hhatIoscD h c (L - physShift (-1) c)) -
        C * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹)) ≤ (hhatWarpC h c L).re := by
  obtain ⟨C, c₀, hC0, hc₀, H⟩ := hhatStmtB_sharp_pos hK4 h hτa hτa8
  exact ⟨C, c₀, hC0, hc₀, fun hc hR hL => (H hc hR hL).2⟩

/-- info: 'FormalResearch.SignUncertainty.hhatStmtB_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatStmtB_sharp

/-- **The `ĥ` macroscopic band, regime B, in the statement's form** (see the module docstring). -/
theorem hhatStmtB {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4) {τa : ℝ} (hτa : 0 < τa)
    (hτa8 : τa ≤ 1 / 8) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 2 ≤ c₀ ∧ ∀ {c L : ℝ}, c₀ ≤ c →
      farRK StripKernelChoice.ce K4 (-1) c (fctWarpAlphaK StripKernelChoice.ce h (-1) c) τa ≤ L → L ≤ 1 / 4 * Real.log c →
      c⁻¹ * physGamma c (physShift (-1) c) L *
          (uctIflHhat (L - physShift (-1) c) - hhatIoscD h c (L - physShift (-1) c)) -
        C * (c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ * Real.exp L)) ≤ (hhatWarpC h c L).re := by
  obtain ⟨C, c₀, hC0, hc₀, H⟩ := hhatStmtB_sharp_pos hK4 h hτa hτa8
  refine ⟨C, c₀, hC0, hc₀, fun {c L} hc hR hL => ?_⟩
  obtain ⟨hLpos, h1⟩ := H hc hR hL
  have hc0 : 0 < c := by linarith only [hc₀, hc]
  have hexp : 1 ≤ Real.exp L := Real.one_le_exp hLpos.le
  have hI0 : 0 ≤ c⁻¹ * uctIflHhat L := by have := uctAlphaHhat_pos; unfold uctIflHhat; positivity
  have hQ : c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ ≤ c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ * Real.exp L := by
    nlinarith only [hexp, inv_pos.mpr hc0]
  have hM : c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) ≤
      c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹ * Real.exp L) :=
    mul_le_mul_of_nonneg_left hQ hI0
  nlinarith only [h1, hM, hC0]

/-- info: 'FormalResearch.SignUncertainty.hhatStmtB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatStmtB

end FormalResearch.SignUncertainty
