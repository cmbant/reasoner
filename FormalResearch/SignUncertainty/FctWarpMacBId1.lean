/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacStmtA
public import FormalResearch.SignUncertainty.FctWarpMacBCore

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: the saddle modulus against the datum, algebra

* `amp_norm_eq`: `‖a(s)‖ = e^{Re B_c(is) + v(s)} · m(s) ‖H_*(is)‖ / √(6 m'(s)/π²) · ‖1 + ζ(s)‖`;
* `osc_datum_eq'`: the closed form of `P(u) ‖u - L₁ Φ(u)‖` for every `u > 0` (no smallness of `τ₀(u)`);
* `ratioB`: `Q = X e^{ℓ}` with `|ℓ| ≤ Λ` (sum of the individual relative errors), hence `Q ≤ (1 + 2Λ) X`, `X ≤ 3Q` for `Λ ≤ 1`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

lemma amp_norm_eq (kind : StripKernelChoice) {K4 c L1 α s : ℝ} (hs : 0 < s) :
    ‖concreteEdgeAmpK kind K4 c L1 α s‖ =
      Real.exp ((binetDiff c (Complex.I * (s : ℂ))).re + vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) s) *
        (uctM s * ‖stripH0 kind (Complex.I * (s : ℂ))‖ / Real.sqrt (6 / π ^ 2 * uctMderiv s)) *
        ‖1 + zetaM c L1 s‖ := by
  simp only [concreteEdgeAmpK]
  rw [zetaM_eq]
  simp only [norm_mul, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
  congr 2
  exact abs_of_nonneg (by have := uctM_pos hs; positivity)

/-- The closed form of the oscillation datum, for every `u > 0`. -/
lemma osc_datum_eq' (kind : StripKernelChoice) {K4 c α L1 u : ℝ} (hu : 0 < u) :
    FctSym.vacP kind K4 c α (c ^ (-(1 / 4 : ℝ))) u *
        ‖((u : ℝ) : ℂ) - (L1 : ℂ) * FctSym.vacPhi (c ^ (-(1 / 12 : ℝ))) u‖ =
      Real.exp (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) (tau0 u)) *
        (1 + stripDeltaCurv c (fctThetaD (v0 kind K4 (c ^ (-(1 / 4 : ℝ))))) (tau0 u)) *
        (|uctCAi| * Real.sqrt (π / 3) * ‖stripH0 kind (Complex.I * ((tau0 u : ℝ) : ℂ))‖ / uctMderiv (tau0 u) * u) *
        ‖1 + zetaM c L1 (tau0 u)‖ := by
  have hτ := tau0_pos hu
  have hmτ : uctM (tau0 u) = u := ceEll_tau0 hu
  set τ := tau0 u with hτdef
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
  unfold FctSym.vacP stripIoscD
  have hI : stripIosc kind u = uctAlphaOsc * ‖stripH0 kind ((tau0 u : ℂ) * Complex.I)‖ / uctMderiv (tau0 u) := by
    cases kind <;> simp only [stripIosc, stripH0, uctIoscStar, uctIoscCE]
  rw [hI]
  simp only [uctAlphaOsc]
  rw [← hτdef, show ((τ : ℝ) : ℂ) * Complex.I = Complex.I * (τ : ℂ) by ring]
  ring

/-- `log r` is controlled by `|r - 1|`. -/
lemma abs_log_le {r e : ℝ} (hr : 0 < r) (he : e ≤ 1 / 2) (h : |r - 1| ≤ e) : |Real.log r| ≤ 2 * e := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans h
  have h1 := Real.log_le_sub_one_of_pos hr
  have h2 := Real.one_sub_inv_le_log_of_pos hr
  have hab := abs_le.mp h
  rw [abs_le]
  constructor
  · have : 1 - r⁻¹ = (r - 1) / r := by field_simp
    have hr2 : 1 / 2 ≤ r := by linarith only [hab.1, he]
    have h3 : (r - 1) / r ≥ -(2 * e) := by
      rw [ge_iff_le, le_div_iff₀ hr]
      nlinarith only [hab.1, hab.2, hr2, he, hr]
    linarith only [h2, this, h3]
  · linarith only [h1, hab.2, he0]

/-- The ratio of the two closed forms. -/
lemma ratioB {c Q X bb vs vt Ms Mt Mps Mpt Rp Hs Ht Ns Nt d1 : ℝ} {e1 e2 e3 e4 e5 e6 e7 e8 : ℝ}
    (hc : 0 < c) (hMs : 0 < Ms) (hMt : 0 < Mt) (hMps : 0 < Mps) (hMpt : 0 < Mpt) (hRp : 0 < Rp) (hHs : 0 < Hs)
    (hHt : 0 < Ht) (hNs : 0 < Ns) (hNt : 0 < Nt) (hd1 : 0 < d1)
    (hQ : Q = Real.sqrt (2 * π / c) * (π / Real.sqrt 6) * Real.exp (bb + vs) * (Ms * Hs / (Real.sqrt Mps * Real.sqrt Rp)) * Ns)
    (hX : X = π * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (π / 3) * Real.exp vt * d1 * Ht * (Mt / Mpt) * Nt)
    (h1 : |bb| ≤ e1) (h2 : |vs - vt| ≤ e2) (h3 : |Ms / Mt - 1| ≤ e3) (h4 : |Mpt / Mps - 1| ≤ e4)
    (h5 : |Mps / Rp - 1| ≤ e5) (h6 : |Hs / Ht - 1| ≤ e6) (h7 : |Ns / Nt - 1| ≤ e7) (h8 : |d1 - 1| ≤ e8)
    (he3 : e3 ≤ 1 / 2) (he4 : e4 ≤ 1 / 2) (he5 : e5 ≤ 1 / 2) (he6 : e6 ≤ 1 / 2) (he7 : e7 ≤ 1 / 2) (he8 : e8 ≤ 1 / 2)
    (hΛ : e1 + e2 + 2 * e3 + 2 * e4 + e5 + 2 * e6 + 2 * e7 + 2 * e8 ≤ 1 / 2) :
    Q ≤ (1 + 2 * (e1 + e2 + 2 * e3 + 2 * e4 + e5 + 2 * e6 + 2 * e7 + 2 * e8)) * X ∧ X ≤ 3 * Q := by
  set Λ : ℝ := e1 + e2 + 2 * e3 + 2 * e4 + e5 + 2 * e6 + 2 * e7 + 2 * e8 with hΛdef
  have hpi := Real.pi_pos
  have hconst : Real.sqrt (2 * π / c) * (π / Real.sqrt 6) = π * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (π / 3) := by
    have h6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have hcc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    rw [Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow]
    have e : Real.sqrt (2 * π / c) = Real.sqrt (2 * π) / Real.sqrt c := Real.sqrt_div (by positivity) _
    have e2 : Real.sqrt (π / 3) = Real.sqrt (2 * π) / Real.sqrt 6 := by
      rw [← Real.sqrt_div (by positivity)]; congr 1; ring
    rw [e, e2]; field_simp
  set r : ℝ := Real.exp bb * Real.exp (vs - vt) * (Ms / Mt) * (Mpt / Mps) * Real.sqrt (Mps / Rp) * (Hs / Ht) * (Ns / Nt) / d1
    with hr
  have hrpos : 0 < r := by rw [hr]; positivity
  have hQr : Q = X * r := by
    rw [hQ, hX, hr]
    have : Real.exp (bb + vs) = Real.exp bb * Real.exp (vs - vt) * Real.exp vt := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [this]
    have hsq : Real.sqrt (Mps / Rp) = Real.sqrt Mps / Real.sqrt Rp := Real.sqrt_div hMps.le _
    rw [hsq]
    have hs1 : 0 < Real.sqrt Mps := Real.sqrt_pos.mpr hMps
    have hs2 : 0 < Real.sqrt Rp := Real.sqrt_pos.mpr hRp
    have hs3 : Real.sqrt Mps * Real.sqrt Mps = Mps := Real.mul_self_sqrt hMps.le
    have key := hconst
    calc Real.sqrt (2 * π / c) * (π / Real.sqrt 6) * (Real.exp bb * Real.exp (vs - vt) * Real.exp vt) *
          (Ms * Hs / (Real.sqrt Mps * Real.sqrt Rp)) * Ns
        = (Real.sqrt (2 * π / c) * (π / Real.sqrt 6)) * Real.exp vt * (Real.exp bb * Real.exp (vs - vt)) *
          (Ms * Hs / (Real.sqrt Mps * Real.sqrt Rp)) * Ns := by ring
      _ = (π * c ^ (-(1 / 2 : ℝ)) * Real.sqrt (π / 3)) * Real.exp vt * (Real.exp bb * Real.exp (vs - vt)) *
          (Ms * Hs / (Real.sqrt Mps * Real.sqrt Rp)) * Ns := by rw [key]
      _ = _ := by
          field_simp
          rw [Real.sq_sqrt hMps.le]
  -- logs
  have hl1 : Real.log (Real.exp bb) = bb := Real.log_exp bb
  have hl2 : Real.log (Real.exp (vs - vt)) = vs - vt := Real.log_exp _
  have hl3 := abs_log_le (div_pos hMs hMt) he3 h3
  have hl4 := abs_log_le (div_pos hMpt hMps) he4 h4
  have hl5 := abs_log_le (div_pos hMps hRp) he5 h5
  have hl6 := abs_log_le (div_pos hHs hHt) he6 h6
  have hl7 := abs_log_le (div_pos hNs hNt) he7 h7
  have hl8 := abs_log_le hd1 he8 h8
  have hsqrt : Real.log (Real.sqrt (Mps / Rp)) = Real.log (Mps / Rp) / 2 := by
    rw [Real.log_sqrt (div_pos hMps hRp).le]
  have hlogr : Real.log r = bb + (vs - vt) + Real.log (Ms / Mt) + Real.log (Mpt / Mps) +
      Real.log (Mps / Rp) / 2 + Real.log (Hs / Ht) + Real.log (Ns / Nt) - Real.log d1 := by
    rw [hr, Real.log_div (by positivity) hd1.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), hl1, hl2, hsqrt]
  have hlr : |Real.log r| ≤ Λ := by
    rw [hlogr]
    have a1 := abs_le.mp h1
    have a2 := abs_le.mp h2
    have a3 := abs_le.mp hl3
    have a4 := abs_le.mp hl4
    have a5 := abs_le.mp hl5
    have a6 := abs_le.mp hl6
    have a7 := abs_le.mp hl7
    have a8 := abs_le.mp hl8
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2,
      a7.1, a7.2, a8.1, a8.2, hΛdef]
  have hrexp : r = Real.exp (Real.log r) := (Real.exp_log hrpos).symm
  have hX0 : 0 ≤ X := by
    rw [hX]
    have : 0 < Real.sqrt (π / 3) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have he1 : 0 ≤ e1 := (abs_nonneg _).trans h1
  have he2 : 0 ≤ e2 := (abs_nonneg _).trans h2
  have he3' : 0 ≤ e3 := (abs_nonneg _).trans h3
  have he4' : 0 ≤ e4 := (abs_nonneg _).trans h4
  have he5' : 0 ≤ e5 := (abs_nonneg _).trans h5
  have he6' : 0 ≤ e6 := (abs_nonneg _).trans h6
  have he7' : 0 ≤ e7 := (abs_nonneg _).trans h7
  have he8' : 0 ≤ e8 := (abs_nonneg _).trans h8
  have hΛ0 : 0 ≤ Λ := by rw [hΛdef]; linarith only [he1, he2, he3', he4', he5', he6', he7', he8']
  have hlr' := abs_le.mp hlr
  have hEup : Real.exp (Real.log r) ≤ Real.exp Λ := Real.exp_le_exp.mpr hlr'.2
  have hElo : Real.exp (-Λ) ≤ Real.exp (Real.log r) := Real.exp_le_exp.mpr (by linarith only [hlr'.1])
  have hexp1 : 1 - Λ ≤ (Real.exp Λ)⁻¹ := by
    rw [← Real.exp_neg]; linarith only [Real.add_one_le_exp (-Λ)]
  have hEpos := Real.exp_pos Λ
  have hexp2 : Real.exp Λ ≤ 1 + 2 * Λ := by
    have h : (1 - Λ) * Real.exp Λ ≤ 1 := by
      calc (1 - Λ) * Real.exp Λ ≤ (Real.exp Λ)⁻¹ * Real.exp Λ := mul_le_mul_of_nonneg_right hexp1 hEpos.le
        _ = 1 := inv_mul_cancel₀ hEpos.ne'
    nlinarith only [h, hEpos, hΛ0, hΛ, hΛdef]
  have hrup : r ≤ 1 + 2 * Λ := by rw [hrexp]; exact hEup.trans hexp2
  have hrlo : 1 / 2 ≤ r := by
    rw [hrexp]
    refine le_trans ?_ hElo
    rw [Real.exp_neg]
    have : Real.exp Λ ≤ 2 := by nlinarith only [hexp2, hΛ, hΛdef]
    rw [one_div]; exact inv_anti₀ hEpos this
  constructor
  · rw [hQr]; nlinarith only [hrup, hX0]
  · rw [hQr]; nlinarith only [hrlo, hX0]

/-- info: 'FormalResearch.SignUncertainty.ratioB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ratioB

end FormalResearch.SignUncertainty
