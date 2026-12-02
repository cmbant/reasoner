/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacCoreA
public import FormalResearch.SignUncertainty.FctPhysicalBudgetConcrete

/-!
# Macroscopic band `fct:warp-asymp` (3): exact algebra of the saddle modulus and of the datum `physOscDatum`

With the smooth even profile `zBar(t) = warpG(t) √(mQ(t)/mD(t))` (positive, `zBar 0 = (π²/12)/√2`):

* `sad_mod_eq`: `s · E(s) · ‖1 + ζ(s)‖ · √(2π/μ) = √(2π/c) · zBar(s) · m(s)^{-1/2} · √(m'(s)/R̃'(s)) · e^{X(s)} · ‖1 + ζ(s)‖`
  for `μ = c s² R̃'(s)`;
* `osc_datum_eq`: `|C_Ai| ... P(u) ‖u - L₁ Φ(u)‖ = √(2π/c)-normalised ... zBar(τ₀(u)) u^{-1/2} e^{v(τ₀)} (1 + Δ_curv(τ₀)) ‖1 + ζ(τ₀)‖`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- The smooth even profile `𝒵̃(t) = warpG(t) √(mQ(t)/mD(t))`. -/
noncomputable def zBar (t : ℝ) : ℝ := warpG t * Real.sqrt (mQ t / mD t)

/-- The kind-indexed profile `𝒵̃_K = 𝒵̃ · kindRho kind` (`.star`: `zBar`). -/
noncomputable def zBarK (kind : StripKernelChoice) (t : ℝ) : ℝ := zBar t * kindRho kind t

lemma zBarK_star (t : ℝ) : zBarK .star t = zBar t := mul_one _

lemma warpG_pos {t : ℝ} (ht : 0 < t) (ht4 : t < 1 / 4) : 0 < warpG t := by
  unfold warpG
  have hQ : 0 < mQ t := mQ_pos_of_mem (by rw [abs_of_pos ht]; exact ht4)
  have hD : 0 < mD t := mD_pos_of_mem (by rw [abs_of_pos ht]; exact ht4)
  have hs : 0 < uctSincH (π * t) := by
    rw [uctSincH_eq (by positivity)]
    exact div_pos (by positivity) (Real.sinh_pos_iff.mpr (by positivity))
  have : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  positivity

lemma zBar_pos {t : ℝ} (ht : 0 < t) (ht4 : t < 1 / 4) : 0 < zBar t := by
  unfold zBar
  have hQ : 0 < mQ t := mQ_pos_of_mem (by rw [abs_of_pos ht]; exact ht4)
  have hD : 0 < mD t := mD_pos_of_mem (by rw [abs_of_pos ht]; exact ht4)
  have := warpG_pos ht ht4
  positivity

lemma zBarK_pos (kind : StripKernelChoice) {t : ℝ} (ht : 0 < t) (ht4 : t < 1 / 4) : 0 < zBarK kind t :=
  mul_pos (zBar_pos ht ht4) (kindRho_pos kind t)

lemma ampE_eq (kind : StripKernelChoice) {K4 c α t : ℝ} :
    ampE kind K4 c α t = t ^ (-(1 / 2 : ℝ)) * (warpGK kind t * Real.exp (ampXK kind K4 c α t)) := by
  have hψ : (π ^ 2 / 12) * (1 + ampPsi kind K4 c α t) = warpGK kind t * Real.exp (ampXK kind K4 c α t) := by
    unfold ampPsi
    have : (π ^ 2 / 12 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  unfold ampE; rw [← hψ]; ring

/-- **Exact algebra of the saddle modulus.** -/
lemma sad_mod_eq (kind : StripKernelChoice) {K4 c α L1 s R : ℝ} (hs : 0 < s) (hs4 : s < 1 / 4) (hR : 0 < R) (hc : 0 < c) :
    s * ampE kind K4 c α s * ‖1 + zetaM c L1 s‖ * Real.sqrt (2 * π / (c * s ^ 2 * R)) =
      Real.sqrt (2 * π / c) * zBarK kind s * (Real.sqrt (uctM s))⁻¹ * Real.sqrt (uctMderiv s / R) *
        Real.exp (ampXK kind K4 c α s) * ‖1 + zetaM c L1 s‖ := by
  have hQ : 0 < mQ s := mQ_pos_of_mem (by rw [abs_of_pos hs]; exact hs4)
  have hD : 0 < mD s := mD_pos_of_mem (by rw [abs_of_pos hs]; exact hs4)
  have hm := uctM_eq_sq_mul_mQ hs
  have hm' := uctMderiv_eq_mul_mD hs hs4
  rw [ampE_eq, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  unfold zBarK zBar warpGK
  have e1 : Real.sqrt (uctM s) = s * Real.sqrt (mQ s) := by
    rw [hm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  have e2 : Real.sqrt (2 * π / (c * s ^ 2 * R)) = Real.sqrt (2 * π / c) / (s * Real.sqrt R) := by
    rw [show 2 * π / (c * s ^ 2 * R) = (2 * π / c) / (s ^ 2 * R) by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  have e3 : Real.sqrt (uctMderiv s / R) = Real.sqrt s * Real.sqrt (mD s) / Real.sqrt R := by
    rw [hm', Real.sqrt_div (by positivity), Real.sqrt_mul hs.le]
  have e4 : Real.sqrt (mQ s / mD s) = Real.sqrt (mQ s) / Real.sqrt (mD s) := Real.sqrt_div hQ.le _
  rw [e1, e2, e3, e4]
  have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
  have p1 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have p2 : 0 < Real.sqrt (mQ s) := Real.sqrt_pos.mpr hQ
  have p3 : 0 < Real.sqrt (mD s) := Real.sqrt_pos.mpr hD
  have p4 : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  field_simp
  rw [Real.sq_sqrt hs.le]

/-- `‖H_*(iτ)‖ m(τ) / m'(τ) = (√6/π) zBar(τ) m(τ)^{-1/2}`. -/
lemma hstar_ratio_star {τ : ℝ} (hτ : 0 < τ) (hτ4 : τ < 1 / 4) :
    ‖uctHstar (Complex.I * (τ : ℂ))‖ * uctM τ / uctMderiv τ =
      Real.sqrt 6 / π * zBar τ * (Real.sqrt (uctM τ))⁻¹ := by
  have hQ : 0 < mQ τ := mQ_pos_of_mem (by rw [abs_of_pos hτ]; exact hτ4)
  have hD : 0 < mD τ := mD_pos_of_mem (by rw [abs_of_pos hτ]; exact hτ4)
  have hm := uctM_eq_sq_mul_mQ hτ
  have hm' := uctMderiv_eq_mul_mD hτ hτ4
  have hws : warpAmpScal τ = τ ^ (-(1 / 2 : ℝ)) * warpG τ := by
    rw [warpAmpScal_eq_Ioc hτ hτ4]; unfold warpG; ring
  unfold warpAmpScal at hws
  rw [Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow] at hws
  have e1 : Real.sqrt (uctM τ) = τ * Real.sqrt (mQ τ) := by
    rw [hm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ.le]
  have e5 : Real.sqrt (6 / π ^ 2 * uctMderiv τ) = Real.sqrt 6 / π * (Real.sqrt τ * Real.sqrt (mD τ)) := by
    rw [hm', Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_sq Real.pi_pos.le,
      Real.sqrt_mul hτ.le]
  rw [e5] at hws
  have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
  have p1 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have p2 : 0 < Real.sqrt (mQ τ) := Real.sqrt_pos.mpr hQ
  have p3 : 0 < Real.sqrt (mD τ) := Real.sqrt_pos.mpr hD
  have p6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hpi := Real.pi_pos
  have hH : ‖uctHstar (Complex.I * (τ : ℂ))‖ * uctM τ =
      Real.sqrt 6 / π * warpG τ * Real.sqrt (mD τ) := by
    rw [div_eq_iff (by positivity)] at hws
    calc _ = uctM τ * ‖uctHstar (Complex.I * (τ : ℂ))‖ := mul_comm _ _
      _ = _ := hws
      _ = _ := by field_simp
  unfold zBar
  rw [hH, e1, Real.sqrt_div hQ.le, hm']
  field_simp
  rw [Real.sq_sqrt hD.le]

/-- `‖H₀(iτ)‖ m(τ) / m'(τ) = (√6/π) zBar_K(τ) m(τ)^{-1/2}`, every kernel. -/
lemma hstar_ratio (kind : StripKernelChoice) {τ : ℝ} (hτ : 0 < τ) (hτ4 : τ < 1 / 4) :
    ‖stripH0 kind (Complex.I * (τ : ℂ))‖ * uctM τ / uctMderiv τ =
      Real.sqrt 6 / π * zBarK kind τ * (Real.sqrt (uctM τ))⁻¹ := by
  have h := hstar_ratio_star hτ hτ4
  rw [norm_stripH0_eq_mul_kindRho kind hτ, zBarK]
  calc ‖uctHstar (Complex.I * (τ : ℂ))‖ * kindRho kind τ * uctM τ / uctMderiv τ
      = (‖uctHstar (Complex.I * (τ : ℂ))‖ * uctM τ / uctMderiv τ) * kindRho kind τ := by ring
    _ = _ := by rw [h]; ring

lemma sqrt_const_eq : Real.sqrt (π / 3) * (Real.sqrt 6 / π) = Real.sqrt (2 / π) := by
  have hpi := Real.pi_pos
  have h : (Real.sqrt (π / 3) * (Real.sqrt 6 / π)) ^ 2 = 2 / π := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
    field_simp
    ring
  rw [← h, Real.sqrt_sq (by positivity)]

/-- **Exact algebra of the oscillation datum** `P(u) ‖u - L₁ Φ(u)‖` (`P = vacP`, `Φ = vacPhi`). -/
lemma osc_datum_eq (kind : StripKernelChoice) {K4 c α L1 u : ℝ} (hu : 0 < u) (hτ4 : tau0 u < 1 / 4) :
    FctSym.vacP kind K4 c α (c ^ (-(1 / 4 : ℝ))) u *
        ‖((u : ℝ) : ℂ) - (L1 : ℂ) * FctSym.vacPhi (c ^ (-(1 / 12 : ℝ))) u‖ =
      |uctCAi| * Real.sqrt (2 / π) * zBarK kind (tau0 u) * (Real.sqrt u)⁻¹ *
        Real.exp (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) (tau0 u)) *
        (1 + stripDeltaCurv c (fctThetaD (v0 kind K4 (c ^ (-(1 / 4 : ℝ))))) (tau0 u)) *
        ‖1 + zetaM c L1 (tau0 u)‖ := by
  have hτ := tau0_pos hu
  have hmτ : uctM (tau0 u) = u := ceEll_tau0 hu
  set τ := tau0 u with hτdef
  have hm'pos := uctMderiv_pos hτ
  have hnorm : ‖((u : ℝ) : ℂ) - (L1 : ℂ) * FctSym.vacPhi (c ^ (-(1 / 12 : ℝ))) u‖ = u * ‖1 + zetaM c L1 τ‖ := by
    have : ((u : ℝ) : ℂ) - (L1 : ℂ) * FctSym.vacPhi (c ^ (-(1 / 12 : ℝ))) u = (u : ℂ) * (1 + zetaM c L1 τ) := by
      unfold zetaM FctSym.vacPhi
      have hmc : ((u : ℝ) : ℂ) = (uctM τ : ℂ) := by rw [hmτ]
      have : (uctM τ : ℂ) ≠ 0 := by exact_mod_cast (uctM_pos hτ).ne'
      rw [hmc, ← hτdef, show ((τ : ℝ) : ℂ) * Complex.I = Complex.I * (τ : ℂ) by ring]
      field_simp
      ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
  rw [hnorm]
  have hH := hstar_ratio kind hτ hτ4
  rw [hmτ] at hH
  unfold FctSym.vacP stripIoscD
  have hI : stripIosc kind u = uctAlphaOsc * ‖stripH0 kind ((tau0 u : ℂ) * Complex.I)‖ / uctMderiv (tau0 u) := by
    cases kind <;> simp only [stripIosc, stripH0, uctIoscStar, uctIoscCE]
  rw [hI]
  simp only [uctAlphaOsc]
  rw [← hτdef, show ((τ : ℝ) : ℂ) * Complex.I = Complex.I * (τ : ℂ) by ring]
  have key : |uctCAi| * Real.sqrt (π / 3) * ‖stripH0 kind (Complex.I * (τ : ℂ))‖ / uctMderiv τ * u =
      |uctCAi| * Real.sqrt (2 / π) * zBarK kind τ * (Real.sqrt u)⁻¹ := by
    have h1 : ‖stripH0 kind (Complex.I * (τ : ℂ))‖ / uctMderiv τ * u =
        Real.sqrt 6 / π * zBarK kind τ * (Real.sqrt u)⁻¹ := by
      rw [← hH]; ring
    calc |uctCAi| * Real.sqrt (π / 3) * ‖stripH0 kind (Complex.I * (τ : ℂ))‖ / uctMderiv τ * u
        = |uctCAi| * Real.sqrt (π / 3) * (‖stripH0 kind (Complex.I * (τ : ℂ))‖ / uctMderiv τ * u) := by ring
      _ = |uctCAi| * (Real.sqrt (π / 3) * (Real.sqrt 6 / π)) * zBarK kind τ * (Real.sqrt u)⁻¹ := by rw [h1]; ring
      _ = _ := by rw [sqrt_const_eq]
  calc _ = Real.exp (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) τ) *
        (1 + stripDeltaCurv c (fctThetaD (v0 kind K4 (c ^ (-(1 / 4 : ℝ))))) τ) *
        (|uctCAi| * Real.sqrt (π / 3) * ‖stripH0 kind (Complex.I * (τ : ℂ))‖ / uctMderiv τ * u) *
        ‖1 + zetaM c L1 τ‖ := by ring
    _ = _ := by rw [key]; ring

end FormalResearch.SignUncertainty
