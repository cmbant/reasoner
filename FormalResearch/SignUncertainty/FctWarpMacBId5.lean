/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacBId4

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: the saddle modulus against the datum

`macB_ratio`: for `τ_a ≤ s ≤ 2 c^{1/4}` with `R(s) = L` and `u = L - θ₁^ε/c`,

`√(2π/(c R'(s))) ‖a(s)‖ ≤ (1 + K_η (1+s)²/c) · (π c^{-1/2}/|C_Ai|) · P(u) ‖u - L₁ Φ(u)‖`,

i.e. the saddle modulus is the oscillation datum up to a relative error `O((1+s)²/c)`.  The proof combines `ratioB`
with the Lipschitz bounds of `BId2`-`BId4` and the sharp error of `R` and `R'`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

lemma hstar_pos {t : ℝ} (ht : 0 < t) : 0 < ‖uctHstar (Complex.I * (t : ℂ))‖ := by
  rw [mul_comm, uctHstar_imag_norm ht]
  have : 0 < Real.sinh (π * t / 2) := Real.sinh_pos_iff.mpr (by positivity)
  positivity

lemma exists_rpow_le {p η : ℝ} (hp : 0 < p) (hη : 0 < η) : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c → c ^ (-p) ≤ η :=
  FctSym.exists_rpow_neg_le hp hη

lemma norm_one_add_pos {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : 1 / 2 ≤ ‖1 + z‖ := by
  have := norm_sub_norm_le (1 : ℂ) (-z)
  simp only [norm_one, norm_neg, sub_neg_eq_add] at this
  linarith only [this, h]

/-- `|m'(s) - R'(s)| ≤ K (1+s)^0 / c` with `K` depending on `τ_a`, for `s ≥ τ_a`. -/
lemma Rp_close (kind : StripKernelChoice) {K4 τa : ℝ} (hK4 : 1 ≤ K4) (hτa : 0 < τa) :
    ∃ K5 : ℝ, 0 ≤ K5 ∧ ∀ {ε c α s : ℝ}, Zp kind K4 ε c α → τa ≤ s →
      |deriv (farRK kind K4 ε c α) s - uctMderiv s| ≤ K5 / c := by
  obtain ⟨D, hD0, hD⟩ := farR_err_sharp kind
  refine ⟨D 1 * (1 + K4) * (1 + 1 / τa ^ 2), by have := hD0 1; positivity, ?_⟩
  intro ε c α s hZ hs
  have hc0 : 0 < c := by linarith only [hZ.hc]
  have hs0 : 0 < s := lt_of_lt_of_le hτa hs
  have h := hD hZ.hK4 hZ.hε hZ.hc hZ.hτD hZ.hK4τ hZ.hα 1 s hs0
  rw [iteratedDeriv_one, iteratedDeriv_one, deriv_uctM_eq hs0] at h
  rw [FctSym.uctMderiv_eq_mPrime hs0]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁1 : τ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hZ.hc]) (by norm_num)
  have hc4 : τ₁ ^ 4 = c⁻¹ := by
    rw [hτ₁, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]; norm_num
  have h6 : τ₁ ^ 6 ≤ τ₁ ^ 4 := pow_le_pow_of_le_one hτ₁0.le hτ₁1 (by norm_num)
  have hsi : (s ^ (1 + 1))⁻¹ ≤ 1 / τa ^ 2 := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by simpa using pow_le_pow_left₀ hτa.le hs 2)
  have : τ₁ ^ 4 + τ₁ ^ 6 * (s ^ (1 + 1))⁻¹ ≤ (1 + 1 / τa ^ 2) * c⁻¹ := by
    rw [← hc4]
    nlinarith only [mul_le_mul h6 hsi (by positivity) (by positivity), pow_pos hτ₁0 4]
  have h0 : 0 ≤ D 1 * (1 + K4) := by have := hD0 1; positivity
  have := mul_le_mul_of_nonneg_left this h0
  calc _ ≤ D 1 * (1 + K4) * (τ₁ ^ 4 + τ₁ ^ 6 * (s ^ (1 + 1))⁻¹) := h
    _ ≤ D 1 * (1 + K4) * ((1 + 1 / τa ^ 2) * c⁻¹) := this
    _ = _ := by field_simp


set_option maxHeartbeats 6400000 in
/-- **The saddle modulus is the oscillation datum, up to a relative error `O((1+s)²/c)`** (regime B). -/
theorem macB_ratio {K4 τa : ℝ} (hK4 : 1 ≤ K4) (hτa : 0 < τa) :
    ∃ Kη c₀ : ℝ, 0 ≤ Kη ∧ 16 ≤ c₀ ∧ ∀ {ε c α L1 L s : ℝ}, Zp StripKernelChoice.star K4 ε c α → c₀ ≤ c →
      |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) → τa ≤ s → s ≤ 2 * c ^ (1 / 4 : ℝ) → farRK StripKernelChoice.star K4 ε c α s = L →
      uctM τa / 2 ≤ L - ctTheta1 ε / c ∧ s / 2 < tau0 (L - ctTheta1 ε / c) ∧ tau0 (L - ctTheta1 ε / c) < 2 * s ∧
      Real.sqrt (2 * π / (c * deriv (farRK StripKernelChoice.star K4 ε c α) s)) * ‖concreteEdgeAmpK StripKernelChoice.star K4 c L1 α s‖ ≤
        (1 + Kη * ((1 + s) ^ 2 / c)) * (π * c ^ (-(1 / 2 : ℝ)) / |uctCAi| *
          (FctSym.vacP StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))) (L - ctTheta1 ε / c) *
            ‖((L - ctTheta1 ε / c : ℝ) : ℂ) - (L1 : ℂ) * FctSym.vacPhi (c ^ (-(1 / 12 : ℝ))) (L - ctTheta1 ε / c)‖)) := by
  obtain ⟨C0, c1, hC0, hc1, hsub⟩ := uctM_sub_u StripKernelChoice.star hK4 hτa
  obtain ⟨K1, δ0, hK1, hδ0, hst⟩ := s_tau_close StripKernelChoice.star hτa
  obtain ⟨Km, hKm0, hKm⟩ := mprime_ratio_lip hτa
  obtain ⟨Kh, hKh0, hKh⟩ := hstar_ratio_lip hτa
  obtain ⟨Cz, c2, hCz0, hc2, hz⟩ := nratio_lip hτa
  obtain ⟨Kd, hKd0, hKd⟩ := delta_curv_small StripKernelChoice.star hτa hK4
  obtain ⟨K5, hK50, hK5⟩ := Rp_close StripKernelChoice.star hK4 hτa
  obtain ⟨τv, hτv0, hvb⟩ := vTotal_bounds StripKernelChoice.star
  obtain ⟨Mv, hMv0, hvbd⟩ := hvb K4 hK4
  have hm0 : 0 < uctM τa := uctM_pos hτa
  set m0 := uctM τa with hm0def
  set KΛ : ℝ := 8 + 2 * (2 * C0 / m0) + 2 * (2 * Km * K1 * C0) + 2 * K5 / τa + 2 * (2 * Kh * K1 * C0) +
    2 * (Cz * K1 * C0) + 2 * Kd with hKΛ
  have hKΛ0 : 0 ≤ KΛ := by positivity
  set Ssum : ℝ := 1 + KΛ + 2 * K5 / τa + Km * K1 * C0 + Kh * K1 * C0 with hSsum
  have hSpos : 0 < Ssum := by positivity
  have hSs1 : Km * K1 * C0 ≤ Ssum := by
    have : 0 ≤ Kh * K1 * C0 := by positivity
    have : 0 ≤ 2 * K5 / τa := by positivity
    linarith only [hSsum, hKΛ0, this, ‹0 ≤ Kh * K1 * C0›]
  have hSs2 : Kh * K1 * C0 ≤ Ssum := by
    have : 0 ≤ Km * K1 * C0 := by positivity
    have : 0 ≤ 2 * K5 / τa := by positivity
    linarith only [hSsum, hKΛ0, this, ‹0 ≤ Km * K1 * C0›]
  obtain ⟨M1, -, hM1⟩ := exists_rpow_le (p := 1 / 2) (η := 1 / (18 * Ssum)) (by norm_num) (by positivity)
  obtain ⟨M2, -, hM2⟩ := exists_rpow_le (p := 1 / 4) (η := min τv (τa / 20)) (by norm_num) (lt_min hτv0 (by positivity))
  refine ⟨2 * KΛ, max (max (max c1 c2) (max 16 M1)) (max M2 (max (2 * C0 / m0 + 1) (C0 / δ0 + 1))), by positivity, ?_, ?_⟩
  · exact le_max_of_le_left (le_max_of_le_right (le_max_left 16 M1))
  intro ε c α L1 L s hZ hc hL1 hs hs2 hsL
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcc1, hcc2⟩, ⟨hc16, hcM1⟩⟩, ⟨hcM2, hcA, hcB⟩⟩ := hc
  have hc0 : 0 < c := by linarith only [hc16]
  have hc1' : 1 ≤ c := by linarith only [hc16]
  have hs0 : 0 < s := lt_of_lt_of_le hτa hs
  -- the closeness of m(s) to u
  have hmd := hsub hZ hcc1 hs hsL
  set u : ℝ := L - ctTheta1 ε / c with hu
  have hC0c : C0 / c ≤ m0 / 2 := by
    rw [div_le_iff₀ hc0]
    have : 2 * C0 / m0 < c := by linarith only [hcA]
    rw [div_lt_iff₀ hm0] at this
    linarith only [this]
  have hms : m0 ≤ uctM s := uctM_strictMonoOn.monotoneOn (mem_Ioi.mpr hτa) (mem_Ioi.mpr hs0) hs
  have hu2 : m0 / 2 ≤ u := by
    have := (abs_le.mp hmd).2
    linarith only [this, hC0c, hms]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu2
  -- the size parameter w
  set w : ℝ := (1 + s) ^ 2 / c with hw
  have hw1 : 1 / c ≤ w := by
    rw [hw]; apply div_le_div_of_nonneg_right _ hc0.le; nlinarith only [hs0]
  set r : ℝ := c ^ (1 / 4 : ℝ) with hr
  have hr1 : 1 ≤ r := Real.one_le_rpow hc1' (by norm_num)
  have hr4 : r ^ 4 = c := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hrc : c ^ (-(1 / 2 : ℝ)) = (r ^ 2)⁻¹ := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one, ← Real.rpow_mul hc0.le]
    norm_num
  have hw9 : w ≤ 9 * c ^ (-(1 / 2 : ℝ)) := by
    rw [hw, hrc, div_le_iff₀ hc0, ← hr4]
    have h1 : 1 + s ≤ 3 * r := by linarith only [hs2, hr1]
    have h2 : (1 + s) ^ 2 ≤ (3 * r) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hrp : 0 < r ^ 2 := by positivity
    have : 9 * (r ^ 2)⁻¹ * r ^ 4 = 9 * r ^ 2 := by field_simp
    rw [this]; nlinarith only [h2]
  have hwS : Ssum * w ≤ 1 / 2 := by
    have h1 := hM1 c hcM1
    have h2 : Ssum * (9 * c ^ (-(1 / 2 : ℝ))) ≤ 1 / 2 := by
      calc Ssum * (9 * c ^ (-(1 / 2 : ℝ))) ≤ Ssum * (9 * (1 / (18 * Ssum))) :=
            mul_le_mul_of_nonneg_left (by linarith only [h1]) hSpos.le
        _ = 1 / 2 := by field_simp; ring
    nlinarith only [mul_le_mul_of_nonneg_left hw9 hSpos.le, h2]
  have hw0 : 0 ≤ w := by positivity
  have hKw : ∀ K : ℝ, 0 ≤ K → K ≤ Ssum → K * w ≤ 1 / 2 := by
    intro K hK0 hKS
    nlinarith only [mul_le_mul_of_nonneg_right hKS hw0, hwS]
  -- s versus tau0 u
  have hδ : C0 / c ≤ δ0 := by
    rw [div_le_iff₀ hc0]
    have : C0 / δ0 < c := by linarith only [hcB]
    rw [div_lt_iff₀ hδ0] at this
    linarith only [this]
  obtain ⟨hτ1, hτ2, hd0⟩ := hst hs hu0 hmd hδ
  set τ : ℝ := tau0 u with hτdef
  have hmτ : uctM τ = u := ceEll_tau0 hu0
  have hτa2 : τa / 2 ≤ τ := by linarith only [hτ1, hs]
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτa2
  have hd : |s - τ| ≤ K1 * C0 * w := by
    refine hd0.trans ?_
    rw [hw]; field_simp; exact le_refl _
  have hKwd : ∀ K : ℝ, 0 ≤ K → K * (K1 * C0) ≤ Ssum → K * |s - τ| ≤ 1 := by
    intro K hK0 hKS
    have := mul_le_mul_of_nonneg_left hd hK0
    nlinarith only [this, hKw (K * (K1 * C0)) (by positivity) hKS]
  -- the ratios
  have e3 : |uctM s / uctM τ - 1| ≤ (2 * C0 / m0) * w := by
    rw [hmτ]
    have : uctM s / u - 1 = (uctM s - u) / u := by field_simp
    rw [this, abs_div, abs_of_pos hu0, div_le_iff₀ hu0]
    have h1 : C0 / c ≤ C0 * w := by
      have := mul_le_mul_of_nonneg_left hw1 hC0
      calc C0 / c = C0 * (1 / c) := by ring
        _ ≤ _ := this
    have h2 : C0 * w ≤ (2 * C0 / m0) * w * u := by
      have : C0 ≤ (2 * C0 / m0) * u := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm0]; nlinarith only [hu2, hC0]
      nlinarith only [mul_le_mul_of_nonneg_right this hw0]
    linarith only [hmd, h1, h2]
  have e4 : |uctMderiv τ / uctMderiv s - 1| ≤ 2 * Km * K1 * C0 * w := by
    have := hKm (x := τ) (y := s) hτa2 (by linarith only [hs, hτa]) (by
      rw [abs_sub_comm]; exact hKwd Km hKm0 (by
        have : Km * (K1 * C0) = Km * K1 * C0 := by ring
        linarith only [this, hSs1]))
    rw [abs_sub_comm] at hd
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_left hd hKm0
    nlinarith only [this]
  have hm'0 : 0 < uctMderiv s := uctMderiv_pos hs0
  have hm'lb : τa / (1 + s) ^ 2 ≤ uctMderiv s := by
    have h1 := deriv_uctM_ge hs0
    rw [deriv_uctM_eq hs0, ← FctSym.uctMderiv_eq_mPrime hs0] at h1
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hs, hτa, hs0, mul_nonneg hs0.le (sq_nonneg s)]
  have hK5w : K5 * w ≤ τa / 4 := by
    have := hKw (2 * K5 / τa) (by positivity) (by
      have a1 : 0 ≤ Km * K1 * C0 := by positivity
      have a2 : 0 ≤ Kh * K1 * C0 := by positivity
      have a3 : 0 ≤ 2 * K5 / τa := by positivity
      have a4 : 0 ≤ Kd := hKd0
      linarith only [hSsum, hKΛ, hKΛ0, a1, a2, a3])
    have h2 : 2 * K5 / τa * w = 2 * (K5 * w) / τa := by ring
    rw [h2, div_le_iff₀ hτa] at this
    linarith only [this]
  have hK5c : K5 / c ≤ τa / (4 * (1 + s) ^ 2) := by
    have : K5 / c = K5 * w / (1 + s) ^ 2 := by rw [hw]; field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hK5w, sq_nonneg (1 + s)]
  have hRp : 3 / 4 * uctMderiv s ≤ deriv (farRK StripKernelChoice.star K4 ε c α) s := by
    have h1 := (abs_le.mp (hK5 hZ hs)).1
    have h2 : τa / (4 * (1 + s) ^ 2) ≤ uctMderiv s / 4 := by
      have : τa / (4 * (1 + s) ^ 2) = τa / (1 + s) ^ 2 / 4 := by field_simp
      rw [this]; linarith only [hm'lb]
    linarith only [h1, hK5c, h2]
  have hRp0 : 0 < deriv (farRK StripKernelChoice.star K4 ε c α) s := by linarith only [hRp, hm'0]
  have e5 : |uctMderiv s / deriv (farRK StripKernelChoice.star K4 ε c α) s - 1| ≤ (2 * K5 / τa) * w := by
    have : uctMderiv s / deriv (farRK StripKernelChoice.star K4 ε c α) s - 1 = (uctMderiv s - deriv (farRK StripKernelChoice.star K4 ε c α) s) /
        deriv (farRK StripKernelChoice.star K4 ε c α) s := by field_simp
    rw [this, abs_div, abs_of_pos hRp0, div_le_iff₀ hRp0, abs_sub_comm]
    have h1 := hK5 hZ hs
    have h4 : 3 / 4 * (τa / (1 + s) ^ 2) ≤ deriv (farRK StripKernelChoice.star K4 ε c α) s := by linarith only [hRp, hm'lb]
    have hkey : 2 * K5 / τa * w * (3 / 4 * (τa / (1 + s) ^ 2)) = 3 / 2 * (K5 / c) := by
      rw [hw]; field_simp; ring
    have h5 : 2 * K5 / τa * w * (3 / 4 * (τa / (1 + s) ^ 2)) ≤ 2 * K5 / τa * w * deriv (farRK StripKernelChoice.star K4 ε c α) s :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : 0 ≤ K5 / c := by positivity
    linarith only [h1, hkey, h5, h6]
  have hNN := hz (x := s) (y := τ) hcc2 hL1 (by linarith only [hs, hτa]) hτa2
  have hHs0 := hstar_pos hs0
  have hHt0 := hstar_pos hτ0
  have e6 : |‖uctHstar (Complex.I * (s : ℂ))‖ / ‖uctHstar (Complex.I * (τ : ℂ))‖ - 1| ≤ (2 * Kh * K1 * C0) * w := by
    have := hKh (x := s) (y := τ) (by linarith only [hs, hτa]) hτa2
      (hKwd Kh hKh0 (by
        have : Kh * (K1 * C0) = Kh * K1 * C0 := by ring
        linarith only [this, hSs2]))
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_left hd hKh0
    nlinarith only [this]
  have e7 : |‖1 + zetaM c L1 s‖ / ‖1 + zetaM c L1 τ‖ - 1| ≤ (Cz * K1 * C0) * w := by
    refine hNN.2.trans ?_
    have hc13 : c ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1' (by norm_num)
    have h1 : Cz * c ^ (-(1 / 3 : ℝ)) ≤ Cz := by nlinarith only [hc13, hCz0]
    have h2 : |s - τ| ≤ K1 * C0 * w := hd
    have h3 : 0 ≤ c ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hc0.le _
    calc Cz * c ^ (-(1 / 3 : ℝ)) * |s - τ| ≤ Cz * (K1 * C0 * w) :=
          mul_le_mul h1 h2 (abs_nonneg _) hCz0
      _ = _ := by ring
  have hNs := norm_one_add_pos hNN.1.1
  have hNt := norm_one_add_pos hNN.1.2
  have hτ1c : c ^ (-(1 / 4 : ℝ)) ≤ min τv (τa / 20) := hM2 c hcM2
  have hτ1pos : 0 < c ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hct : (c ^ (-(1 / 4 : ℝ))) ^ 4 * c = 1 := by
    have : (c ^ (-(1 / 4 : ℝ))) ^ 4 = c⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]; norm_num
    rw [this, inv_mul_cancel₀ hc0.ne']
  have hv0 := (hvbd hc0 hτ1pos (hτ1c.trans (min_le_left _ _)) hct hZ.hα).2.2
  have hvs : vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))) s = 0 :=
    hv0 s (by have := hτ1c.trans (min_le_right _ _); linarith only [this, hs, hτa])
  have hvt : vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))) τ = 0 :=
    hv0 τ (by have := hτ1c.trans (min_le_right _ _); linarith only [this, hτa2])
  have e8 := hKd hc0 hZ.hτD hZ.hK4τ hZ.hα hτa2
  have e8' : |(1 + stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ))))) τ) - 1| ≤ Kd * w := by
    have : 1 + stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ))))) τ - 1 =
        stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ))))) τ := by ring
    rw [this]
    refine e8.trans ?_
    have := mul_le_mul_of_nonneg_left hw1 hKd0
    calc Kd / c = Kd * (1 / c) := by ring
      _ ≤ _ := this
  have e1 : |(binetDiff c (Complex.I * (s : ℂ))).re| ≤ 8 * w := by
    refine (binet_re_small hc1' hs0.le).trans ?_
    have : (1 + 8 * s) / c ≤ 8 * ((1 + s) ^ 2 / c) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hc0.le; nlinarith only [hs0, sq_nonneg s]
    exact this
  -- the smallness
  have hΛ : 8 * w + 0 + 2 * ((2 * C0 / m0) * w) + 2 * (2 * Km * K1 * C0 * w) + (2 * K5 / τa) * w +
      2 * ((2 * Kh * K1 * C0) * w) + 2 * ((Cz * K1 * C0) * w) + 2 * (Kd * w) = KΛ * w := by
    rw [hKΛ]; ring
  have hΛ2 : KΛ * w ≤ 1 / 2 := hKw KΛ hKΛ0 (by
    have a1 : 0 ≤ Km * K1 * C0 := by positivity
    have a2 : 0 ≤ Kh * K1 * C0 := by positivity
    have a3 : 0 ≤ 2 * K5 / τa := by positivity
    linarith only [hSsum, a1, a2, a3])
  have ne1 : 0 ≤ 8 * w := by positivity
  have ne3 : 0 ≤ (2 * C0 / m0) * w := by positivity
  have ne4 : 0 ≤ 2 * Km * K1 * C0 * w := by positivity
  have ne5 : 0 ≤ (2 * K5 / τa) * w := by positivity
  have ne6 : 0 ≤ (2 * Kh * K1 * C0) * w := by positivity
  have ne7 : 0 ≤ (Cz * K1 * C0) * w := by positivity
  have ne8 : 0 ≤ Kd * w := by positivity
  have hd1 : 0 < 1 + stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ))))) τ := by
    have := (abs_le.mp e8').1
    have h9 : Kd * w ≤ 1 / 2 := by linarith only [hΛ, hΛ2, ne1, ne3, ne4, ne5, ne6, ne7, ne8]
    linarith only [this, h9]
  -- ratioB
  have hQeq : Real.sqrt (2 * π / (c * deriv (farRK StripKernelChoice.star K4 ε c α) s)) * ‖concreteEdgeAmpK StripKernelChoice.star K4 c L1 α s‖ =
      Real.sqrt (2 * π / c) * (π / Real.sqrt 6) *
        Real.exp ((binetDiff c (Complex.I * (s : ℂ))).re + vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))) s) *
        (uctM s * ‖uctHstar (Complex.I * (s : ℂ))‖ / (Real.sqrt (uctMderiv s) * Real.sqrt (deriv (farRK StripKernelChoice.star K4 ε c α) s))) *
        ‖1 + zetaM c L1 s‖ := by
    rw [amp_norm_eq hs0]
    have h1 : 2 * π / (c * deriv (farRK StripKernelChoice.star K4 ε c α) s) = (2 * π / c) / deriv (farRK StripKernelChoice.star K4 ε c α) s := by rw [div_div]
    have h2 : Real.sqrt (6 / π ^ 2 * uctMderiv s) = Real.sqrt 6 / π * Real.sqrt (uctMderiv s) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_sq Real.pi_pos.le]
    rw [h1, Real.sqrt_div (by positivity), h2]
    have hs1 : 0 < Real.sqrt (uctMderiv s) := Real.sqrt_pos.mpr hm'0
    have hs2' : 0 < Real.sqrt (deriv (farRK StripKernelChoice.star K4 ε c α) s) := Real.sqrt_pos.mpr hRp0
    have hs6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have hpi := Real.pi_pos
    field_simp
  have hosc := osc_datum_eq' (K4 := K4) (c := c) (α := α) (L1 := L1) hu0
  set T : ℝ := FctSym.vacP StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))) u *
    ‖((u : ℝ) : ℂ) - (L1 : ℂ) * FctSym.vacPhi (c ^ (-(1 / 12 : ℝ))) u‖ with hT
  have hA : 0 < |uctCAi| := abs_pos.mpr uctCAi_ne
  have hXeq : π * c ^ (-(1 / 2 : ℝ)) / |uctCAi| * T =
      π * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (π / 3) *
        Real.exp (vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))) τ) *
        (1 + stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.star K4 (c ^ (-(1 / 4 : ℝ))))) τ) *
        ‖uctHstar (Complex.I * (τ : ℂ))‖ * (uctM τ / uctMderiv τ) * ‖1 + zetaM c L1 τ‖ := by
    rw [hosc, ← hτdef, hmτ]
    have : 0 < uctMderiv τ := uctMderiv_pos hτ0
    field_simp
  have hrat := ratioB (c := c) (hc := hc0) (hMs := uctM_pos hs0) (hMt := uctM_pos hτ0) (hMps := hm'0)
    (hMpt := uctMderiv_pos hτ0) (hRp := hRp0) (hHs := hHs0) (hHt := hHt0) (hNs := by linarith only [hNs])
    (hNt := by linarith only [hNt]) (hd1 := hd1)
    (hQ := hQeq) (hX := rfl) (bb := (binetDiff c (Complex.I * (s : ℂ))).re)
    (vs := vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))) s) (vt := vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))) τ)
    (h1 := e1) (h2 := (by rw [hvs, hvt]; simp : |vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))) s -
      vTotal StripKernelChoice.star K4 c α (c ^ (-(1 / 4 : ℝ))) τ| ≤ 0))
    (h3 := e3) (h4 := e4) (h5 := e5) (h6 := e6) (h7 := e7) (h8 := e8')
    (he3 := by linarith only [hΛ, hΛ2, ne1, ne3, ne4, ne5, ne6, ne7, ne8])
    (he4 := by linarith only [hΛ, hΛ2, ne1, ne3, ne4, ne5, ne6, ne7, ne8])
    (he5 := by linarith only [hΛ, hΛ2, ne1, ne3, ne4, ne5, ne6, ne7, ne8])
    (he6 := by linarith only [hΛ, hΛ2, ne1, ne3, ne4, ne5, ne6, ne7, ne8])
    (he7 := by linarith only [hΛ, hΛ2, ne1, ne3, ne4, ne5, ne6, ne7, ne8])
    (he8 := by linarith only [hΛ, hΛ2, ne1, ne3, ne4, ne5, ne6, ne7, ne8])
    (hΛ := by linarith only [hΛ, hΛ2])
  refine ⟨hu2, hτ1, hτ2, ?_⟩
  rw [hXeq]
  refine hrat.1.trans (le_of_eq ?_)
  congr 1
  linarith only [hΛ]

/-- info: 'FormalResearch.SignUncertainty.macB_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macB_ratio

/-- info: 'FormalResearch.SignUncertainty.Rp_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rp_close

end FormalResearch.SignUncertainty
