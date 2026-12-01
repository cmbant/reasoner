/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacMQuad
public import FormalResearch.SignUncertainty.FctWarpMacAmpA

/-!
# Macroscopic band `fct:warp-asymp` (3), regime A: the saddle bracket against `γ`

* `quad_rel`: `|m(s) - π²s²/12| ≤ K s⁴`, `|m'(s) - π²s/6| ≤ K s³` on `(0, 1/8]`.
* `gam_lb`: the exact identity `5/(2μ²) = (5π²/96) c⁻² u⁻³ ρ`, `μ = c s² R'`, with `ρ ≥ 1 - 11 e` when
  `u ≈ m`, `R' ≈ m'`, `m ≈ π²s²/12`, `m' ≈ π²s/6` to relative accuracy `e ≤ 1/40`.
* `muB_bound`: the bracket `1 - 5/(2μ²) + K E/μ² + K'/μ⁴ + K'' W/μ` (`W ≤ K_W(s⁶ + c⁻¹s² + (cs)⁻¹)`; `W = (K_L+1)s⁶` in `macCoreA`) is at most
  `γ(u) + C(c⁻¹ + c⁻² L⁻²)`, `γ(u) = 1 - (5π²/96) c⁻² u⁻³`.

Class: proved.
-/

@[expose] public section

open Set
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- `m(s) = π²s²/12 + O(s⁴)`, `m'(s) = π²s/6 + O(s³)` on `(0, 1/8]`. -/
lemma quad_rel : ∃ K : ℝ, 0 ≤ K ∧ ∀ {s : ℝ}, 0 < s → s ≤ 1 / 8 →
    |uctM s - π ^ 2 / 12 * s ^ 2| ≤ K * s ^ 4 ∧ |uctMderiv s - π ^ 2 / 6 * s| ≤ K * s ^ 3 := by
  obtain ⟨Kq, hKq⟩ := mQ_sub_symW
  obtain ⟨Kd, hKd⟩ := even_sub_symW contDiffOn_mD (fun t ht => mD_even ht)
  have hq0 := hKq.K_nonneg 0
  have hd0 := hKd.K_nonneg 0
  refine ⟨Kq 0 + Kd 0, add_nonneg hq0 hd0, fun {s} hs hs8 => ?_⟩
  have hsI : s ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hs, hs8⟩
  have h1 := hKq.bound 0 s hsI
  have h2 := hKd.bound 0 s hsI
  simp only [iteratedDeriv_zero, pow_zero, inv_one, mul_one] at h1 h2
  have hmd0 : mD 0 = π ^ 2 / 6 := mD_zero
  have e1 : uctM s - π ^ 2 / 12 * s ^ 2 = s ^ 2 * (mQ s - π ^ 2 / 12) := by
    rw [uctM_eq_sq_mul_mQ hs]; ring
  have e2 : uctMderiv s - π ^ 2 / 6 * s = s * (mD s - mD 0) := by
    rw [uctMderiv_eq_mul_mD hs (by linarith), hmd0]; ring
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hs4 : 0 ≤ s ^ 4 := by positivity
  have hs3 : 0 ≤ s ^ 3 := by positivity
  constructor
  · rw [e1, abs_mul, abs_of_nonneg hs2]
    nlinarith only [mul_le_mul_of_nonneg_left h1 hs2, mul_nonneg hd0 hs4]
  · rw [e2, abs_mul, abs_of_pos hs]
    nlinarith only [mul_le_mul_of_nonneg_left h2 hs.le, mul_nonneg hq0 hs3]

/-- **`5/(2μ²)` against `(5π²/96) c⁻² u⁻³`.** -/
lemma gam_lb {c s u R' M M' e : ℝ} (hc : 0 < c) (hs : 0 < s) (hu : 0 < u) (hR : 0 < R') (hM : 0 < M)
    (hM' : 0 < M') (he : 0 ≤ e) (he' : e ≤ 1 / 40) (h1 : |u / M - 1| ≤ e)
    (h2 : |M / (π ^ 2 / 12 * s ^ 2) - 1| ≤ e) (h3 : |R' / M' - 1| ≤ e)
    (h4 : |M' / (π ^ 2 / 6 * s) - 1| ≤ e) :
    (1 - 11 * e) * ((5 * π ^ 2 / 96) * (c⁻¹) ^ 2 * (u ^ 3)⁻¹) ≤ 5 / (2 * (c * s ^ 2 * R') ^ 2) := by
  have hpi := Real.pi_pos
  set x1 := u / M with hx1
  set x2 := M / (π ^ 2 / 12 * s ^ 2) with hx2
  set y1 := R' / M' with hy1
  set y2 := M' / (π ^ 2 / 6 * s) with hy2
  have hq : 0 < π ^ 2 / 12 * s ^ 2 := by positivity
  have hq' : 0 < π ^ 2 / 6 * s := by positivity
  have hx1p : 0 < x1 := div_pos hu hM
  have hx2p : 0 < x2 := div_pos hM hq
  have hy1p : 0 < y1 := div_pos hR hM'
  have hy2p : 0 < y2 := div_pos hM' hq'
  have key : 5 / (2 * (c * s ^ 2 * R') ^ 2) =
      ((5 * π ^ 2 / 96) * (c⁻¹) ^ 2 * (u ^ 3)⁻¹) * ((x1 * x2) ^ 3 / (y1 * y2) ^ 2) := by
    rw [hx1, hx2, hy1, hy2]
    field_simp
    ring
  rw [key]
  have hV : 0 ≤ (5 * π ^ 2 / 96) * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ := by positivity
  have ha := abs_le.mp h1
  have hb := abs_le.mp h2
  have hc' := abs_le.mp h3
  have hd := abs_le.mp h4
  have hxx : (1 - e) ^ 2 ≤ x1 * x2 := by
    have := mul_le_mul (show 1 - e ≤ x1 by linarith only [ha.1]) (show 1 - e ≤ x2 by linarith only [hb.1])
      (by linarith only [he']) hx1p.le
    nlinarith only [this]
  have hyy : y1 * y2 ≤ (1 + e) ^ 2 := by
    have := mul_le_mul (show y1 ≤ 1 + e by linarith only [hc'.2]) (show y2 ≤ 1 + e by linarith only [hd.2])
      hy2p.le (by linarith only [he])
    nlinarith only [this]
  have hn : (1 - e) ^ 6 ≤ (x1 * x2) ^ 3 := by
    have := pow_le_pow_left₀ (by nlinarith only [he']) hxx 3
    nlinarith only [this]
  have hd2 : (y1 * y2) ^ 2 ≤ (1 + e) ^ 4 := by
    have := pow_le_pow_left₀ (mul_pos hy1p hy2p).le hyy 2
    nlinarith only [this]
  have hbern : 1 - 6 * e ≤ (1 - e) ^ 6 := by
    have := one_add_mul_le_pow (a := -e) (by linarith only [he']) 6
    push_cast at this
    nlinarith only [this]
  have he2 : e * e ≤ e / 40 := by nlinarith only [he, he']
  have he3 : e * e * e ≤ e / 40 := by nlinarith only [he, he2, mul_nonneg he he]
  have he4 : e * e * e * e ≤ e / 40 := by nlinarith only [he, he3, mul_nonneg he (mul_nonneg he he)]
  have hd5 : (1 + e) ^ 4 ≤ 1 + 5 * e := by nlinarith only [he2, he3, he4]
  have hDpos : 0 < (y1 * y2) ^ 2 := by positivity
  have hrat : 1 - 11 * e ≤ (x1 * x2) ^ 3 / (y1 * y2) ^ 2 := by
    rw [le_div_iff₀ hDpos]
    nlinarith only [hn, hd2, hbern, hd5, he, he', mul_nonneg he he, hDpos]
  rw [mul_comm (1 - 11 * e)]
  exact mul_le_mul_of_nonneg_left hrat hV

/-- **The `macCoreA` bracket against `γ(u)`** (module docstring). -/
lemma muB_bound (K K' K'' K4 KW Ke : ℝ) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hK'' : 0 ≤ K'') (hK4 : 1 ≤ K4)
    (hKW : 0 ≤ KW) (hKe : 0 ≤ Ke) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c s t L u R' M M' μ e W : ℝ}, 0 < c → 0 < t → t ^ 4 * c = 1 → t ≤ 2 * s → s ≤ 1 / 10 →
      π ^ 2 * s ^ 2 / 24 ≤ L → L ≤ π ^ 2 * s ^ 2 / 8 → μ = c * s ^ 2 * R' → π ^ 2 * c * s ^ 3 / 16 ≤ μ →
      0 < u → 0 < R' → 0 < M → 0 < M' → 0 ≤ e → e ≤ 1 / 40 → e ≤ Ke * s ^ 2 →
      |u / M - 1| ≤ e → |M / (π ^ 2 / 12 * s ^ 2) - 1| ≤ e → |R' / M' - 1| ≤ e →
      |M' / (π ^ 2 / 6 * s) - 1| ≤ e → 0 ≤ W → W ≤ KW * (s ^ 6 + t ^ 4 * s ^ 2 + t ^ 4 / s) →
      1 - 5 / (2 * μ ^ 2) + K * ((s ^ 4 + (1 + K4) * (t ^ 4 + t ^ 6 / s)) / L + (s ^ 2 + t ^ 2 + c⁻¹)) / μ ^ 2 +
          K' / μ ^ 4 + K'' * W / μ ≤
        (1 - 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹) + C * (c⁻¹ + (c⁻¹) ^ 2 * (L ^ 2)⁻¹) := by
  refine ⟨2 * (55 * Ke + 280 * K * (1 + K4) + 4096 * K') + 8 * K'' * KW, by positivity, ?_⟩
  intro c s t L u R' M M' μ e W hc ht hct hts hs10 hL1 hL2 hμ hμ16 hu hR hM hM' he he' heK h1 h2 h3 h4 hW0 hW
  have hpi := Real.pi_pos
  have hpi9 : 9 < π ^ 2 := by nlinarith only [Real.pi_gt_three]
  have hpi10 : π ^ 2 < 10 := by nlinarith only [Real.pi_lt_d2, Real.pi_pos]
  have hs0 : 0 < s := by linarith only [ht, hts]
  have hcinv : c⁻¹ = t ^ 4 := (eq_inv_of_mul_eq_one_left hct).symm
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL1
  have hLs : 3 * s ^ 2 / 8 ≤ L := by nlinarith only [hL1, hpi9, sq_nonneg s]
  have hLs' : L ≤ 5 * s ^ 2 / 4 := by nlinarith only [hL2, hpi10, sq_nonneg s]
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ16
  -- `1/μ ≤ 2 t⁴ / s³`
  have hμinv : μ⁻¹ ≤ 2 * t ^ 4 / s ^ 3 := by
    have h0 : μ⁻¹ ≤ (π ^ 2 * c * s ^ 3 / 16)⁻¹ := inv_anti₀ (by positivity) hμ16
    refine h0.trans ?_
    rw [inv_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have e : 2 * t ^ 4 * (π ^ 2 * c * s ^ 3) = 2 * π ^ 2 * s ^ 3 * (t ^ 4 * c) := by ring
    rw [e, hct]
    nlinarith only [hpi9, pow_pos hs0 3]
  have hμ2 : (μ ^ 2)⁻¹ ≤ 4 * t ^ 8 / s ^ 6 := by
    have := pow_le_pow_left₀ (inv_nonneg.mpr hμ0.le) hμinv 2
    rw [← inv_pow]
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  have hμ4 : (μ ^ 4)⁻¹ ≤ 16 * t ^ 16 / s ^ 12 := by
    have := pow_le_pow_left₀ (inv_nonneg.mpr hμ0.le) hμinv 4
    rw [← inv_pow]
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  -- the size of `E`
  have hA : s ^ 4 + (1 + K4) * (t ^ 4 + t ^ 6 / s) ≤ 24 * (1 + K4) * s ^ 4 := by
    have h4 : t ^ 4 ≤ 16 * s ^ 4 := by nlinarith only [pow_le_pow_left₀ ht.le hts 4]
    have h6 : t ^ 6 / s ≤ 64 * s ^ 5 := by
      rw [div_le_iff₀ hs0]
      have := pow_le_pow_left₀ ht.le hts 6
      nlinarith only [this]
    have h5 : s ^ 5 ≤ s ^ 4 / 10 := by
      have : s ^ 5 = s ^ 4 * s := by ring
      rw [this]; nlinarith only [pow_pos hs0 4, hs10]
    have h44 : 0 < s ^ 4 := pow_pos hs0 4
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h4 h6) (by linarith only [hK4] : (0 : ℝ) ≤ 1 + K4), h44, hK4, h5]
  have hAL : (s ^ 4 + (1 + K4) * (t ^ 4 + t ^ 6 / s)) / L ≤ 64 * (1 + K4) * s ^ 2 := by
    rw [div_le_iff₀ hL0]
    have h44 : 0 < s ^ 4 := pow_pos hs0 4
    have : 64 * (1 + K4) * s ^ 2 * (3 * s ^ 2 / 8) ≤ 64 * (1 + K4) * s ^ 2 * L :=
      mul_le_mul_of_nonneg_left hLs (by positivity)
    nlinarith only [hA, this, h44, hK4]
  have hE : (s ^ 4 + (1 + K4) * (t ^ 4 + t ^ 6 / s)) / L + (s ^ 2 + t ^ 2 + c⁻¹) ≤ 70 * (1 + K4) * s ^ 2 := by
    have h2s : t ^ 2 ≤ 4 * s ^ 2 := by nlinarith only [pow_le_pow_left₀ ht.le hts 2]
    have h4s : t ^ 4 ≤ s ^ 2 := by
      have : t ^ 4 ≤ 16 * s ^ 4 := by nlinarith only [pow_le_pow_left₀ ht.le hts 4]
      have hs2le : s ^ 2 ≤ 1 / 100 := by nlinarith only [hs0, hs10]
      have e4 : s ^ 4 = s ^ 2 * s ^ 2 := by ring
      nlinarith only [this, hs2le, e4, pow_pos hs0 2]
    rw [hcinv]
    nlinarith only [hAL, h2s, h4s, hK4, pow_pos hs0 2]
  -- `T3, T4, T5`
  have hT3 : K * ((s ^ 4 + (1 + K4) * (t ^ 4 + t ^ 6 / s)) / L + (s ^ 2 + t ^ 2 + c⁻¹)) / μ ^ 2 ≤
      280 * K * (1 + K4) * (t ^ 8 / s ^ 4) := by
    rw [div_eq_mul_inv]
    have h1' : K * ((s ^ 4 + (1 + K4) * (t ^ 4 + t ^ 6 / s)) / L + (s ^ 2 + t ^ 2 + c⁻¹)) ≤
        K * (70 * (1 + K4) * s ^ 2) := mul_le_mul_of_nonneg_left hE hK
    calc K * ((s ^ 4 + (1 + K4) * (t ^ 4 + t ^ 6 / s)) / L + (s ^ 2 + t ^ 2 + c⁻¹)) * (μ ^ 2)⁻¹
        ≤ K * (70 * (1 + K4) * s ^ 2) * (4 * t ^ 8 / s ^ 6) :=
          mul_le_mul h1' hμ2 (inv_nonneg.mpr (by positivity)) (by positivity)
      _ = 280 * K * (1 + K4) * (t ^ 8 / s ^ 4) := by field_simp; ring
  have hT4 : K' / μ ^ 4 ≤ 4096 * K' * (t ^ 8 / s ^ 4) := by
    rw [div_eq_mul_inv]
    calc K' * (μ ^ 4)⁻¹ ≤ K' * (16 * t ^ 16 / s ^ 12) := mul_le_mul_of_nonneg_left hμ4 hK'
      _ = 16 * K' * (t ^ 8 / s ^ 4) * (t ^ 8 / s ^ 8) := by field_simp
      _ ≤ 16 * K' * (t ^ 8 / s ^ 4) * 256 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          have := pow_le_pow_left₀ ht.le hts 8
          nlinarith only [this]
      _ = _ := by ring
  have hT5 : K'' * W / μ ≤ K'' * KW * (t ^ 4 + 4 * (t ^ 8 / s ^ 4)) := by
    rw [div_eq_mul_inv]
    have h3 : s ^ 3 ≤ 1 / 2 := by
      have : s ^ 3 ≤ (1 / 10) ^ 3 := pow_le_pow_left₀ hs0.le hs10 3
      norm_num at this ⊢; linarith only [this]
    have hs1 : s ≤ 1 := by linarith only [hs10]
    have hts8 : t ^ 8 / s ≤ t ^ 8 / s ^ 4 := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have : s ^ 4 ≤ s := by
        calc s ^ 4 = s * s ^ 3 := by ring
          _ ≤ s * 1 := by nlinarith only [h3, hs0, pow_pos hs0 3]
          _ = s := mul_one _
      exact this
    calc K'' * W * μ⁻¹ ≤ K'' * (KW * (s ^ 6 + t ^ 4 * s ^ 2 + t ^ 4 / s)) * (2 * t ^ 4 / s ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hW hK'') hμinv (inv_nonneg.mpr hμ0.le) (by positivity)
      _ = K'' * KW * (2 * t ^ 4 * s ^ 3 + 2 * (t ^ 8 / s) + 2 * (t ^ 8 / s ^ 4)) := by field_simp
      _ ≤ K'' * KW * (t ^ 4 + 4 * (t ^ 8 / s ^ 4)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith only [mul_le_mul_of_nonneg_left h3 (pow_nonneg ht.le 4), hts8]
  -- the `γ` part
  have hmain := gam_lb hc hs0 hu hR hM hM' he he' h1 h2 h3 h4
  rw [← hμ] at hmain
  have hu2 : s ^ 2 / 2 ≤ u := by
    have a1 := (abs_le.mp h1).1
    have a2 := (abs_le.mp h2).1
    have b1 : (1 - e) * M ≤ u := by
      have : 1 - e ≤ u / M := by linarith only [a1]
      rwa [le_div_iff₀ hM] at this
    have b2 : (1 - e) * (π ^ 2 / 12 * s ^ 2) ≤ M := by
      have : 1 - e ≤ M / (π ^ 2 / 12 * s ^ 2) := by linarith only [a2]
      rwa [le_div_iff₀ (by positivity)] at this
    have b3 : (1 - e) * ((1 - e) * (π ^ 2 / 12 * s ^ 2)) ≤ (1 - e) * M :=
      mul_le_mul_of_nonneg_left b2 (by linarith only [he'])
    have hs2 : 0 < s ^ 2 := pow_pos hs0 2
    have hP : 3 / 4 * s ^ 2 ≤ π ^ 2 / 12 * s ^ 2 := by nlinarith only [hpi9, hs2]
    have hee : 19 / 20 ≤ (1 - e) * (1 - e) := by nlinarith only [he, he']
    have h5 : 19 / 20 * (π ^ 2 / 12 * s ^ 2) ≤ (1 - e) * (1 - e) * (π ^ 2 / 12 * s ^ 2) :=
      mul_le_mul_of_nonneg_right hee (by positivity)
    nlinarith only [b1, b3, hP, h5, hs2]
  have hu3 : (u ^ 3)⁻¹ ≤ 8 / s ^ 6 := by
    have : (s ^ 2 / 2) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hu2 3
    have h' : (u ^ 3)⁻¹ ≤ ((s ^ 2 / 2) ^ 3)⁻¹ := inv_anti₀ (by positivity) this
    refine h'.trans (le_of_eq ?_)
    field_simp
    ring
  have hV : 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ ≤ 5 * (t ^ 8 / s ^ 6) := by
    rw [hcinv]
    calc 5 * π ^ 2 / 96 * (t ^ 4) ^ 2 * (u ^ 3)⁻¹ ≤ 5 * π ^ 2 / 96 * (t ^ 4) ^ 2 * (8 / s ^ 6) :=
          mul_le_mul_of_nonneg_left hu3 (by positivity)
      _ = (5 * π ^ 2 / 12) * (t ^ 8 / s ^ 6) := by field_simp; ring
      _ ≤ 5 * (t ^ 8 / s ^ 6) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith only [hpi10]
  have hV0 : 0 ≤ 5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹ := by positivity
  have h11 : 11 * e * (5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹) ≤ 55 * Ke * (t ^ 8 / s ^ 4) := by
    calc 11 * e * (5 * π ^ 2 / 96 * (c⁻¹) ^ 2 * (u ^ 3)⁻¹) ≤ 11 * (Ke * s ^ 2) * (5 * (t ^ 8 / s ^ 6)) :=
          mul_le_mul (by linarith only [heK]) hV hV0 (by positivity)
      _ = 55 * Ke * (t ^ 8 / s ^ 4) := by field_simp; ring
  -- assembling
  have hX : t ^ 8 / s ^ 4 ≤ 2 * (t ^ 8 * (L ^ 2)⁻¹) := by
    have hL2' : L ^ 2 ≤ 25 / 16 * s ^ 4 := by nlinarith only [hLs', hL0]
    have : (25 / 16 * s ^ 4)⁻¹ ≤ (L ^ 2)⁻¹ := inv_anti₀ (by positivity) hL2'
    calc t ^ 8 / s ^ 4 = (25 / 16) * (t ^ 8 * (25 / 16 * s ^ 4)⁻¹) := by field_simp
      _ ≤ (25 / 16) * (t ^ 8 * (L ^ 2)⁻¹) := by gcongr
      _ ≤ 2 * (t ^ 8 * (L ^ 2)⁻¹) := by
          refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hXn : 0 ≤ t ^ 8 / s ^ 4 := by positivity
  have hYn : 0 ≤ t ^ 8 * (L ^ 2)⁻¹ := by positivity
  have hc8 : (t ^ 4) ^ 2 = t ^ 8 := by ring
  simp only [hcinv, hc8] at hmain h11 hT3 ⊢
  have hC1 : 0 ≤ 55 * Ke + 280 * K * (1 + K4) + 4096 * K' := by positivity
  have hKK : 0 ≤ K'' * KW := mul_nonneg hK'' hKW
  nlinarith only [hmain, hT3, hT4, hT5, h11, hX, hXn, hYn, hC1, mul_nonneg hC1 hYn, mul_le_mul_of_nonneg_left hX hC1,
    mul_le_mul_of_nonneg_left hX hKK, mul_nonneg hKK hYn, hKK, pow_pos ht 4, mul_nonneg hK (by linarith only [hK4] : (0 : ℝ) ≤ 1 + K4)]

/-- info: 'FormalResearch.SignUncertainty.quad_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quad_rel

/-- info: 'FormalResearch.SignUncertainty.gam_lb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gam_lb

/-- info: 'FormalResearch.SignUncertainty.muB_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms muB_bound

end FormalResearch.SignUncertainty
