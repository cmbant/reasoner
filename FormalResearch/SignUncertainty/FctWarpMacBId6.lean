/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacBId5

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: the oscillation datum decays

`macB_T`: for `τ = τ₀(u) ≥ τ_a/2` the datum `T = P(u) ‖u - L₁ Φ(u)‖` is nonnegative and
`(1 + 2τ)² √u T ≤ K_T`, from `‖H_*(iτ)‖ ≤ 2048/(π⁴ τ⁶)`, `m ≤ π τ/2` and `m' ≥ τ/(1 + τ²)`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

lemma sinh_ge_cube {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 8 ≤ Real.sinh x := by
  have h1 : x / 2 ≤ Real.sinh (x / 2) := Real.self_le_sinh_iff.mpr (by positivity)
  have h2 : x / 4 ≤ Real.sinh (x / 4) := Real.self_le_sinh_iff.mpr (by positivity)
  have hc : Real.cosh (x / 2) = 1 + 2 * Real.sinh (x / 4) ^ 2 := by
    have := Real.cosh_two_mul (x / 4)
    rw [show 2 * (x / 4) = x / 2 by ring] at this
    rw [this, Real.cosh_sq]; ring
  have hc2 : 1 + x ^ 2 / 8 ≤ Real.cosh (x / 2) := by
    rw [hc]; nlinarith only [h2, hx, sq_nonneg (Real.sinh (x / 4) - x / 4)]
  have hs : Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  rw [hs]
  have h3 : 0 ≤ x / 2 := by positivity
  nlinarith only [mul_le_mul h1 hc2 (by positivity) (le_trans h3 h1), hx, sq_nonneg x, mul_nonneg hx (sq_nonneg x)]

lemma hstar_le_star {t : ℝ} (ht : 0 < t) : ‖uctHstar (Complex.I * (t : ℂ))‖ ≤ 2048 / π ^ 4 / t ^ 6 := by
  have hpi := Real.pi_pos
  rw [mul_comm, uctHstar_imag_norm ht]
  set x := π * t / 2 with hx
  have hx0 : 0 < x := by positivity
  have hs := sinh_ge_cube hx0.le
  have hsp : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx0
  have hcs : Real.sinh x ≤ Real.cosh x := by
    have := Real.cosh_sub_sinh x
    have h2 : 0 < Real.exp (-x) := Real.exp_pos _
    linarith only [this, h2]
  have h6 : x ^ 6 / 64 ≤ Real.sinh x ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hs 2
    nlinarith only [this]
  have h7 : π ^ 2 / (4 * Real.cosh x ^ 2) ≤ π ^ 2 / (4 * Real.sinh x ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith only [hcs, hsp]
  have h8 : π ^ 2 / (4 * Real.sinh x ^ 2) ≤ π ^ 2 / (4 * (x ^ 6 / 64)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith only [h6]
  have h9 : π ^ 2 / (4 * (x ^ 6 / 64)) = 1024 / π ^ 4 / t ^ 6 := by
    rw [hx]; field_simp; ring
  have h10 : 2048 / π ^ 4 / t ^ 6 = 2 * (1024 / π ^ 4 / t ^ 6) := by ring
  linarith only [h7, h8, h9, h10]


/-- `‖H₀(it)‖ ≤ 2048/(π⁴ t⁶)`, every kernel (`kindRho ≤ 1`). -/
lemma hstar_le (kind : StripKernelChoice) {t : ℝ} (ht : 0 < t) :
    ‖stripH0 kind (Complex.I * (t : ℂ))‖ ≤ 2048 / π ^ 4 / t ^ 6 := by
  rw [norm_stripH0_eq_mul_kindRho kind ht]
  exact (mul_le_of_le_one_right (norm_nonneg _) (kindRho_le_one kind t)).trans (hstar_le_star ht)

set_option maxHeartbeats 3200000 in
/-- The oscillation datum is nonnegative and decays like `(1 + 2τ)^{-2} u^{-1/2}`. -/
theorem macB_T (kind : StripKernelChoice) [KernelBandFacts kind] {K4 τa : ℝ} (hK4 : 1 ≤ K4) (hτa : 0 < τa) :
    ∃ KT c₀ : ℝ, 0 ≤ KT ∧ 16 ≤ c₀ ∧ ∀ {ε c α L1 u : ℝ}, Zp kind K4 ε c α → c₀ ≤ c → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
      0 < u → τa / 2 ≤ tau0 u →
      0 ≤ FctSym.vacP kind K4 c α (c ^ (-(1 / 4 : ℝ))) u *
          ‖((u : ℝ) : ℂ) - (L1 : ℂ) * FctSym.vacPhi (c ^ (-(1 / 12 : ℝ))) u‖ ∧
      (1 + 2 * tau0 u) ^ 2 * Real.sqrt u * (FctSym.vacP kind K4 c α (c ^ (-(1 / 4 : ℝ))) u *
          ‖((u : ℝ) : ℂ) - (L1 : ℂ) * FctSym.vacPhi (c ^ (-(1 / 12 : ℝ))) u‖) ≤ KT := by
  obtain ⟨Cz, c2, hCz0, hc2, hz⟩ := nratio_lip hτa
  obtain ⟨Kd, hKd0, hKd⟩ := delta_curv_small kind hτa hK4
  obtain ⟨τv, hτv0, hvb⟩ := vTotal_bounds kind
  obtain ⟨Mv, hMv0, hvbd⟩ := hvb K4 hK4
  obtain ⟨M2, -, hM2⟩ := exists_rpow_le (p := 1 / 4) (η := τv) (by norm_num) hτv0
  have hb : 0 < τa / 2 := by positivity
  set b := τa / 2 with hbdef
  set M0 : ℝ := (1 / b + 2) ^ 6 / b with hM0
  have hM00 : 0 ≤ M0 := by positivity
  have hA : 0 < |uctCAi| := abs_pos.mpr uctCAi_ne
  refine ⟨Real.exp Mv * (3 / 2) * (3 / 2) * |uctCAi| * Real.sqrt (π / 3) * (2048 / π ^ 4 * M0),
    max (max 16 c2) (max M2 (2 * Kd + 1)), by positivity, le_max_of_le_left (le_max_left _ _), ?_⟩
  intro ε c α L1 u hZ hc hL1 hu0 hτ
  simp only [max_le_iff] at hc
  obtain ⟨⟨hc16, hcc2⟩, hcM2, hcKd⟩ := hc
  have hc0 : 0 < c := by linarith only [hc16]
  have hc1 : 1 ≤ c := by linarith only [hc16]
  set τ : ℝ := tau0 u with hτdef
  have hτ0 : 0 < τ := lt_of_lt_of_le hb hτ
  have hmτ : uctM τ = u := ceEll_tau0 hu0
  have hosc := osc_datum_eq' kind (K4 := K4) (c := c) (α := α) (L1 := L1) hu0
  set T : ℝ := FctSym.vacP kind K4 c α (c ^ (-(1 / 4 : ℝ))) u *
    ‖((u : ℝ) : ℂ) - (L1 : ℂ) * FctSym.vacPhi (c ^ (-(1 / 12 : ℝ))) u‖ with hT
  have hNN := hz (x := τ) (y := τ) hcc2 hL1 hτ hτ
  have hN3 : ‖1 + zetaM c L1 τ‖ ≤ 3 / 2 := by
    have := norm_add_le (1 : ℂ) (zetaM c L1 τ)
    rw [norm_one] at this; linarith only [this, hNN.1.1]
  have hN0 : 0 ≤ ‖1 + zetaM c L1 τ‖ := norm_nonneg _
  have hΔ := hKd hc0 hZ.hτD hZ.hK4τ hZ.hα hτ
  have hΔ' : |stripDeltaCurv c (fctThetaD (v0 kind K4 (c ^ (-(1 / 4 : ℝ))))) τ| ≤ 1 / 2 := by
    refine hΔ.trans ?_
    rw [div_le_iff₀ hc0]; linarith only [hcKd]
  have hd0 : 0 < 1 + stripDeltaCurv c (fctThetaD (v0 kind K4 (c ^ (-(1 / 4 : ℝ))))) τ := by
    linarith only [(abs_le.mp hΔ').1]
  have hd3 : 1 + stripDeltaCurv c (fctThetaD (v0 kind K4 (c ^ (-(1 / 4 : ℝ))))) τ ≤ 3 / 2 := by
    linarith only [(abs_le.mp hΔ').2]
  have hτ1pos : 0 < c ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hτ11 : c ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hct : (c ^ (-(1 / 4 : ℝ))) ^ 4 * c = 1 := by
    have : (c ^ (-(1 / 4 : ℝ))) ^ 4 = c⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg_one]; norm_num
    rw [this, inv_mul_cancel₀ hc0.ne']
  have hv := (hvbd hc0 hτ1pos (hM2 c hcM2) hct hZ.hα).2.1 τ
  have hE : Real.exp (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) τ) ≤ Real.exp Mv := by
    refine Real.exp_le_exp.mpr ?_
    have := (abs_le.mp hv).2
    nlinarith only [this, hMv0, hτ1pos, hτ11, sq_nonneg (c ^ (-(1 / 4 : ℝ))), mul_le_mul_of_nonneg_left
      (pow_le_one₀ hτ1pos.le hτ11 : (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1) hMv0]
  have hHt0 := hstar_pos hτ0
  have hHt := hstar_le kind hτ0
  have hMp0 := uctMderiv_pos hτ0
  have hMpl : τ / (1 + τ ^ 2) ≤ uctMderiv τ := by
    have h1 := deriv_uctM_ge hτ0
    rwa [deriv_uctM_eq hτ0, ← FctSym.uctMderiv_eq_mPrime hτ0] at h1
  have hu2 : u ≤ 2 * τ := by
    have := uctM_le_linear hτ0
    rw [hmτ] at this; nlinarith only [this, Real.pi_lt_d2, hτ0]
  have hE0 : 0 < Real.exp (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) τ) := Real.exp_pos _
  have hTeq : T = Real.exp (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) τ) *
      (1 + stripDeltaCurv c (fctThetaD (v0 kind K4 (c ^ (-(1 / 4 : ℝ))))) τ) *
      (|uctCAi| * Real.sqrt (π / 3) * ‖stripH0 kind (Complex.I * ((τ : ℝ) : ℂ))‖ / uctMderiv τ * u) *
      ‖1 + zetaM c L1 τ‖ := hosc
  have hT0 : 0 ≤ T := by rw [hTeq]; positivity
  refine ⟨hT0, ?_⟩
  have hsu : Real.sqrt u ≤ 1 + u := by
    have := Real.sqrt_le_sqrt (show u ≤ (1 + u) ^ 2 by nlinarith only [hu0])
    rwa [Real.sqrt_sq (by linarith only [hu0])] at this
  have hsu0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg _
  -- the bracket
  set Br : ℝ := (1 + 2 * τ) ^ 2 * Real.sqrt u * u * (‖stripH0 kind (Complex.I * ((τ : ℝ) : ℂ))‖ / uctMderiv τ) with hBr
  have hBr0 : 0 ≤ Br := by rw [hBr]; positivity
  have hBr1 : Br ≤ (2048 / π ^ 4) * M0 := by
    have h1 : Real.sqrt u * u ≤ (1 + 2 * τ) ^ 2 := by
      have : Real.sqrt u * u ≤ (1 + u) * (1 + u) := mul_le_mul hsu (by linarith only [hu0]) hu0.le (by linarith only [hu0])
      nlinarith only [this, hu2, hu0]
    have h2 : ‖stripH0 kind (Complex.I * ((τ : ℝ) : ℂ))‖ / uctMderiv τ ≤ (2048 / π ^ 4 / τ ^ 6) * ((1 + τ ^ 2) / τ) := by
      rw [div_eq_mul_inv]
      have : (uctMderiv τ)⁻¹ ≤ (1 + τ ^ 2) / τ := by
        have := inv_anti₀ (by positivity) hMpl
        simpa [inv_div] using this
      exact mul_le_mul hHt this (by positivity) (by positivity)
    have h3 : (1 + 2 * τ) ^ 2 * (Real.sqrt u * u) * (‖stripH0 kind (Complex.I * ((τ : ℝ) : ℂ))‖ / uctMderiv τ) ≤
        (1 + 2 * τ) ^ 2 * (1 + 2 * τ) ^ 2 * ((2048 / π ^ 4 / τ ^ 6) * ((1 + τ ^ 2) / τ)) := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity)
      nlinarith only [this, sq_nonneg (1 + 2 * τ), mul_le_mul_of_nonneg_left this (sq_nonneg (1 + 2 * τ))]
    have h4 : (1 + 2 * τ) ^ 2 * (1 + 2 * τ) ^ 2 * ((2048 / π ^ 4 / τ ^ 6) * ((1 + τ ^ 2) / τ)) ≤
        (2048 / π ^ 4) * M0 := by
      have hr1 : (1 + 2 * τ) / τ ≤ 1 / b + 2 := by
        rw [div_le_iff₀ hτ0]
        have : 1 / b ≤ 1 / b := le_rfl
        have h5 : 1 / τ ≤ 1 / b := one_div_le_one_div_of_le hb hτ
        have : (1 + 2 * τ) = (1 / τ + 2) * τ := by field_simp
        nlinarith only [h5, hτ0, this]
      have hr0 : 0 ≤ (1 + 2 * τ) / τ := by positivity
      have hpowr : ((1 + 2 * τ) / τ) ^ 6 ≤ (1 / b + 2) ^ 6 := pow_le_pow_left₀ hr0 hr1 6
      have hinv : 1 / τ ≤ 1 / b := one_div_le_one_div_of_le hb hτ
      have e1 : (1 + 2 * τ) ^ 2 * (1 + 2 * τ) ^ 2 * ((2048 / π ^ 4 / τ ^ 6) * ((1 + τ ^ 2) / τ)) ≤
          (2048 / π ^ 4) * (((1 + 2 * τ) / τ) ^ 6 * (1 / τ)) := by
        have : (1 + τ ^ 2) ≤ (1 + 2 * τ) ^ 2 := by nlinarith only [hτ0]
        have h7 : (1 + 2 * τ) ^ 2 * (1 + 2 * τ) ^ 2 * ((2048 / π ^ 4 / τ ^ 6) * ((1 + τ ^ 2) / τ)) ≤
            (1 + 2 * τ) ^ 2 * (1 + 2 * τ) ^ 2 * ((2048 / π ^ 4 / τ ^ 6) * ((1 + 2 * τ) ^ 2 / τ)) := by
          gcongr
        refine h7.trans (le_of_eq ?_)
        field_simp
      refine e1.trans ?_
      rw [hM0]
      have : (1 / b + 2) ^ 6 / b = (1 / b + 2) ^ 6 * (1 / b) := by ring
      rw [this]
      gcongr
    have h5 : Br = (1 + 2 * τ) ^ 2 * (Real.sqrt u * u) * (‖stripH0 kind (Complex.I * ((τ : ℝ) : ℂ))‖ / uctMderiv τ) := by
      rw [hBr]; ring
    linarith only [h3, h4, h5]
  have hkey : (1 + 2 * τ) ^ 2 * Real.sqrt u * T = (Real.exp (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) τ) *
      (1 + stripDeltaCurv c (fctThetaD (v0 kind K4 (c ^ (-(1 / 4 : ℝ))))) τ) *
      ‖1 + zetaM c L1 τ‖) * (|uctCAi| * Real.sqrt (π / 3)) * Br := by
    rw [hTeq, hBr]; ring
  rw [hkey]
  have hF : Real.exp (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) τ) *
      (1 + stripDeltaCurv c (fctThetaD (v0 kind K4 (c ^ (-(1 / 4 : ℝ))))) τ) *
      ‖1 + zetaM c L1 τ‖ ≤ Real.exp Mv * (3 / 2) * (3 / 2) := by gcongr
  calc _ ≤ (Real.exp Mv * (3 / 2) * (3 / 2)) * (|uctCAi| * Real.sqrt (π / 3)) * ((2048 / π ^ 4) * M0) := by
        gcongr
    _ = _ := by ring

/-- info: 'FormalResearch.SignUncertainty.macB_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macB_T

end FormalResearch.SignUncertainty
