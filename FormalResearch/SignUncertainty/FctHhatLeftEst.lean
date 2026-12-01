/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacEndAbs
public import FormalResearch.SignUncertainty.FctHhatLeftModel
public import FormalResearch.SignUncertainty.FctHhatModel
public import FormalResearch.SignUncertainty.FctHhatEndPt

/-!
# `ĥ` macroscopic band: the endpoint comparison for `u ≤ 1` (`fct:hhat-mac`)

`hhatEnd_cut_estimate_lam` is the `ĥ` analogue of `macEnd_cut_estimate_lam`.  For the half-line phase integral `∫_{(0,∞)} a e^{icΦ}` of the
`ĥ` amplitude (`a = e^{-iπ/4} hhatMacAmp` near the origin) with the surgered phase `Φh` (`|Φh'| ≥ λ u/4`), `2c^{-1/2} ≤ u ≤ 1`, the *real part* is

`√π (cu)^{-1/2} e^{-u} (1 - (5π²/96) c (cu)^{-3}) + O(C (1+K₄)(1+A) λ^{-81} (cu)^{-1/2}(c⁻¹ + (cu)^{-2})) + O(Et)`.

Inputs: the abstract comparison `macEnd_cut_abstract` with the cut model `hhatModelAmp` (symbol bound `hhatModelAmp_symbol`, pointwise expansion
`hhatEnd_pointwise`), the half-line reduction `hhatModel_halfline` (conjugate symmetry, `hhatCutMoment_eq`) and the exact moments
`hhatModel_close` (`hhatLim_rec`).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

set_option maxHeartbeats 3200000 in
/-- **Endpoint comparison for the `ĥ` macroscopic band, `u ≤ 1`** (see the module docstring). -/
theorem hhatEnd_cut_estimate_lam {Kφ : ℕ → ℝ} (hKφ : ∀ k, 0 ≤ Kφ k) {M : ℝ} (hM0 : 0 ≤ M) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 1048576 ≤ c₀ ∧
      ∀ {K4 c L1 α L u lam A T Et bF : ℝ} {a : ℝ → ℂ} {Φh : ℝ → ℝ}, 1 ≤ K4 → c₀ ≤ c →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.ce).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → |bF| ≤ M →
        u = L - ctTheta1 (-1) / c → c ^ (-(1 / 2 : ℝ)) / 2 ≤ u → u ≤ 1 → 0 < lam → lam ≤ 1 → 0 ≤ A → 0 ≤ T → 0 ≤ Et →
        (∀ τ : ℝ, 0 < τ → τ ≤ c ^ (-(2 / 5 : ℝ)) →
          ‖fctPhiHatAtK StripKernelChoice.ce K4 (-1) c L1 α (1 - (τ : ℂ) * Complex.I) - (1 + ((bF * τ ^ 2 : ℝ) : ℂ))‖ ≤ M * τ ^ 3) →
        ContDiffOn ℝ ((81 : ℕ) : ℕ) a (Ioi 0) →
        (∀ k ≤ 81, ∀ τ : ℝ, 0 < τ →
          ‖iteratedDeriv k a τ‖ ≤ A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) →
        (∀ τ : ℝ, 0 < τ → τ ≤ 2 * (c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ))) →
          a τ = Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * hhatMacAmp K4 c L1 α τ) →
        ContDiffOn ℝ ((81 + 1 : ℕ) : WithTop ℕ∞) Φh {τ : ℝ | c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) < |τ|} →
        (∀ τ : ℝ, c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) < |τ| → (1 / 4) * (lam * u) ≤ |deriv Φh τ|) →
        (∀ k, 1 ≤ k → k ≤ 81 → ∀ τ : ℝ, c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) < |τ| →
          |iteratedDeriv (k + 1) Φh τ| ≤ Kφ k * edgeW τ ^ (-(k : ℤ)) * |deriv Φh τ|) →
        (∀ t : ℝ, 0 < t → t ≤ T →
          Φh t = concretePhiTildeK StripKernelChoice.ce K4 (-1) c t (L1, α) + (L - L1) * t) →
        ∫ τ in Ioi T, ‖a τ‖ ≤ Et →
        |(∫ τ in Ioi (0 : ℝ), a τ * Complex.exp (Complex.I * ((c *
              (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ))).re -
            Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) * (1 - 5 * π ^ 2 / 96 * c * (c * u) ^ (-3 : ℝ))| ≤
          C * (1 + K4) * (1 + A) * ((lam ^ 81)⁻¹ * ((c * u) ^ (-(1 / 2 : ℝ)) * (c⁻¹ + ((c * u) ^ 2)⁻¹))) + 2 * Et := by
  obtain ⟨Cs, hCs0, habs⟩ := macEnd_cut_abstract StripKernelChoice.ce hKφ
  obtain ⟨Ah, hAh0, hsym⟩ := hhatModelAmp_symbol 81
  obtain ⟨Cp, c0p, hCp0, hc0p, hpt⟩ := hhatEnd_pointwise hM0
  obtain ⟨Km, hKm0, hmod⟩ := hhatModel_close
  obtain ⟨Ch, hCh0, hhalf⟩ := hhatModel_halfline
  obtain ⟨c1, hc1, hcpow⟩ := FctSym.exists_rpow_neg_le (p := 2 / 5) (η := 1 / 4) (by norm_num) (by norm_num)
  set Kb : ℝ := 1 + M + |hhatBS| with hKb
  have hKb1 : 1 ≤ Kb := by rw [hKb]; linarith only [abs_nonneg hhatBS, hM0]
  have hKb0 : 0 ≤ Kb := by linarith only [hKb1]
  refine ⟨1310720 * Cp + 67108864 * Cs * (Ah * Kb + 1) + 67108864 * Ch * Kb + Km * Kb + 1, max (max 1099511627776 c0p) c1, by positivity,
    le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro K4 c L1 α L u lam A T Et bF a Φh hK4 hc hτD hK4τ hα hbF hu hu2 hu1 hlam0 hlam1 hA hT hEt hF ha_cd ha_bd ha_eq hΦh_cd hΦh_lb hΦh_bd
    hΦeq htail
  simp only [max_le_iff] at hc
  obtain ⟨⟨hc1m, hcp⟩, hcc1⟩ := hc
  have hc1 : 1099511627776 ≤ c := hc1m
  have hc0 : 0 < c := by linarith only [hc1m]
  have hc1' : 1 ≤ c := by linarith only [hc1m]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu2
  set r : ℝ := c ^ (-(4 / 5 : ℝ)) * u ^ (-(7 / 10 : ℝ)) with hr
  have hr0 : 0 < r := by positivity
  have hr9 : r ≤ 2 * c ^ (-(9 / 20 : ℝ)) := by
    have h1 := upow_le hc1' hu2 (b := -(7 / 10 : ℝ)) (by norm_num)
    have h2p : (2 : ℝ) ^ (-(-(7 / 10 : ℝ))) ≤ 2 := by
      calc (2 : ℝ) ^ (-(-(7 / 10 : ℝ))) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc r ≤ c ^ (-(4 / 5 : ℝ)) * (2 * c ^ (-(-(7 / 10 : ℝ)) / 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hc0.le _))) (Real.rpow_nonneg hc0.le _)
      _ = 2 * c ^ (-(4 / 5 : ℝ) + -(-(7 / 10 : ℝ)) / 2) := by rw [Real.rpow_add hc0]; ring
      _ = 2 * c ^ (-(9 / 20 : ℝ)) := by congr 2; norm_num
  have hc20 : 4 ≤ c ^ (1 / 20 : ℝ) := by
    have h1 : ((4 : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) ≤ c ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by norm_num; linarith only [hc1]) (by norm_num)
    have h2 : ((4 : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [h1, h2]
  have h2r : 2 * r ≤ c ^ (-(2 / 5 : ℝ)) := by
    have e : c ^ (-(2 / 5 : ℝ)) = c ^ (1 / 20 : ℝ) * c ^ (-(9 / 20 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    rw [e]
    have : 0 ≤ c ^ (-(9 / 20 : ℝ)) := Real.rpow_nonneg hc0.le _
    nlinarith only [hr9, hc20, this]
  have hr1 : r ≤ 1 := by
    have := Real.rpow_le_one_of_one_le_of_nonpos hc1' (show -(2 / 5 : ℝ) ≤ 0 by norm_num)
    linarith only [h2r, this, hr0]
  have h4r : 4 * r ≤ 1 := by
    have := hcpow c hcc1
    linarith only [h2r, this]
  -- the cut model
  set b : ℝ := bF + hhatBS with hbdef
  have hbb : 1 + |b| ≤ Kb := by
    have : |b| ≤ |bF| + |hhatBS| := abs_add_le _ _
    rw [hKb]; linarith only [this, hbF]
  set G : ℝ → ℂ := hhatModelAmp c b (2 * r) with hG
  have hcr : c * (2 * r) ^ 3 ≤ 1 := by
    have e1 : c * r ^ 3 ≤ c * (2 * c ^ (-(9 / 20 : ℝ))) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr9 3) hc0.le
    have e2 : c * (c ^ (-(9 / 20 : ℝ))) ^ 3 = (c ^ (1 / 20 : ℝ))⁻¹ ^ 7 := by
      have a1 : (c ^ (-(9 / 20 : ℝ))) ^ 3 = c ^ (-(27 / 20 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
      have a2 : (c ^ (1 / 20 : ℝ)) ^ 7 = c ^ (7 / 20 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
      rw [inv_pow, a2, a1, ← Real.rpow_neg hc0.le]
      have a3 : c * c ^ (-(27 / 20 : ℝ)) = c ^ (1 + -(27 / 20 : ℝ)) := by
        rw [Real.rpow_add hc0, Real.rpow_one]
      rw [a3]; congr 1; norm_num
    have e3 : (4 : ℝ) ^ 7 ≤ (c ^ (1 / 20 : ℝ)) ^ 7 := pow_le_pow_left₀ (by norm_num) hc20 7
    have e4 : (c ^ (1 / 20 : ℝ))⁻¹ ^ 7 = ((c ^ (1 / 20 : ℝ)) ^ 7)⁻¹ := inv_pow _ _
    have e5 : (((c ^ (1 / 20 : ℝ)) ^ 7)⁻¹) ≤ ((4 : ℝ) ^ 7)⁻¹ := inv_anti₀ (by positivity) e3
    have e1' : c * (2 * c ^ (-(9 / 20 : ℝ))) ^ 3 = 8 * (c * (c ^ (-(9 / 20 : ℝ))) ^ 3) := by ring
    have : c * (2 * r) ^ 3 = 8 * (c * r ^ 3) := by ring
    rw [this]
    norm_num at e5
    linarith only [e1, e1', e2, e4, e5]
  have hsymG := hsym (c := c) (b := b) hc0 (by positivity : 0 < 2 * r) (by linarith only [h4r]) hcr
  have hG_bd : ∀ k ≤ 81, ∀ τ : ℝ, 0 < τ →
      ‖iteratedDeriv k G τ‖ ≤ Ah * Kb * (1 + c ^ 2) * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by
    intro k hk τ hτ
    refine (hsymG.2 k hk τ hτ).trans ?_
    have hE : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ.ne').le _
    have hP : 0 ≤ τ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hτ.le _
    have hQ : 0 ≤ (1 + τ) ^ (-2 : ℤ) := zpow_nonneg (by linarith) _
    have e1 : Ah * (1 + |b|) ≤ Ah * Kb * (1 + c ^ 2) := by
      have h1 : Kb ≤ Kb * (1 + c ^ 2) := by nlinarith only [hKb0, sq_nonneg c, mul_nonneg hKb0 (sq_nonneg c)]
      nlinarith only [mul_le_mul_of_nonneg_left hbb hAh0, mul_le_mul_of_nonneg_left h1 hAh0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e1 hE) hP) hQ
  -- the endpoint zone
  have hpt' : ∀ τ : ℝ, 0 < τ → τ ≤ 2 * r →
      ‖a τ * Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) -
          G τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ))‖ ≤
        τ ^ (-(1 / 2 : ℝ)) * (Cp * ((1 + K4) * τ ^ 3 + c * τ ^ 5 + c ^ 3 * τ ^ 9 + τ / c + c ^ (-(1 / 4 : ℝ)) * τ ^ 2)) := by
    intro τ hτ0 hτR
    have hτc : τ ≤ c ^ (-(2 / 5 : ℝ)) := hτR.trans h2r
    have h := hpt hK4 hcp hτD hK4τ hα hbF τ hτ0 hτc (hF τ hτ0 hτc) (L := L)
    have hψ : hhatPsi0 (τ / (2 * r)) = 1 := by
      apply hhatPsi0_one
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]
      exact hτR
    have e1 : G τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ)) =
        regSqrt (1 / c) τ *
          ((1 - Complex.I * ((π ^ 2 / 36 * c * τ ^ 3 : ℝ) : ℂ) - (((π ^ 2 / 36 * c * τ ^ 3) ^ 2 / 2 : ℝ) : ℂ)) +
            (((bF + hhatBS) * τ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((c * ((L - ctTheta1 (-1) / c) * τ) : ℝ) : ℂ)) := by
      rw [hu]
      simp only [hG, hhatModelAmp, hhatPoly, hψ, Complex.ofReal_one, one_mul, hbdef]
    have e2 : a τ * Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) +
          (L - L1) * τ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
          hhatMacAmp K4 c L1 α τ := by
      have hexp : Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) +
            (L - L1) * τ) - π / 4 : ℝ) : ℂ)) =
          Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((c * (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) +
              (L - L1) * τ) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [ha_eq τ hτ0 hτR, hexp]
      ring
    rw [e1, e2]
    exact h
  have hmain := habs (G := G) (ε := -1) (Cp := Cp) (AGm := Ah * Kb) hK4 hc1m hτD hu2 hu1 hlam0 hlam1 hA hT hEt hCp0
    (by positivity) ha_cd ha_bd hsymG.1 hG_bd hpt' hΦh_cd hΦh_lb hΦh_bd hΦeq htail
  have hy : 0 < c * u := by positivity
  -- sizes
  set y : ℝ := c * u with hydef
  set ym : ℝ := y ^ (-(1 / 2 : ℝ)) with hym
  set y2 : ℝ := y ^ (1 / 2 : ℝ) with hy2
  have hym0 : 0 < ym := Real.rpow_pos_of_pos hy _
  have hy20 : 0 < y2 := Real.rpow_pos_of_pos hy _
  have hymy : ym * y2 = 1 := by
    rw [hym, hy2, ← Real.rpow_add hy]; norm_num
  have hci : 0 < c⁻¹ := inv_pos.mpr hc0
  have hy2i : 0 < (y ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  set Q : ℝ := (1 + K4) * (1 + A) * (ym * (c⁻¹ + (y ^ 2)⁻¹)) with hQ
  have hK0 : 1 ≤ 1 + K4 := by linarith only [hK4]
  have hA1 : 1 ≤ 1 + A := by linarith only [hA]
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  set ℓ : ℝ := (lam ^ 81)⁻¹ with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ]; exact (one_le_inv₀ (pow_pos hlam0 81)).mpr (pow_le_one₀ hlam0.le hlam1)
  have hℓ0 : 0 ≤ ℓ := by linarith only [hℓ1]
  have hQ2 : ym * (c⁻¹ + (y ^ 2)⁻¹) ≤ Q := by
    rw [hQ]
    have h0 : 0 ≤ ym * (c⁻¹ + (y ^ 2)⁻¹) := by positivity
    have h11 : 1 ≤ (1 + K4) * (1 + A) := by nlinarith only [hK0, hA1]
    nlinarith only [h0, h11]
  -- the model transform
  set P := ∫ τ in Ioi (0 : ℝ), a τ * Complex.exp (Complex.I * ((c *
    (concretePhiTildeK StripKernelChoice.ce K4 (-1) c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) with hP
  set N := ∫ τ in Ioi (0 : ℝ), G τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ)) with hN
  have hNeq : N = ∫ τ in Ioi (0 : ℝ), hhatModelAmp c b (2 * r) τ * Complex.exp (Complex.I * (((c * u) * τ : ℝ) : ℂ)) := by
    simp only [hN, hG]; congr 1; ext τ; rw [mul_assoc]
  have hh := hhalf (c := c) (b := b) (ρ := 2 * r) hc0 (by positivity) (by linarith only [h4r]) hy
  rw [← hNeq] at hh
  have hm := hmod (c := c) (u := u) (b := b) (by linarith only [hc1]) hu2 hu1
  set mm : ℂ := hhatLim 0 (1 / c) (c * u) - Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ) * hhatLim 3 (1 / c) (c * u) -
    ((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ) * hhatLim 6 (1 / c) (c * u) + (b : ℂ) * hhatLim 2 (1 / c) (c * u) with hmm
  set M0 : ℝ := Real.sqrt π * (ym * Real.exp (-u)) * (1 - 5 * π ^ 2 / 96 * c * y ^ (-3 : ℝ)) with hM0def
  have h2M : (2 * Real.sqrt π * (ym * Real.exp (-u)) * (1 - 5 * π ^ 2 / 96 * c * y ^ (-3 : ℝ)) : ℝ) = 2 * M0 := by
    rw [hM0def]; ring
  rw [h2M] at hm
  have hre : |mm.re - 2 * M0| ≤ ‖mm - ((2 * M0 : ℝ) : ℂ)‖ := by
    have := Complex.abs_re_le_norm (mm - ((2 * M0 : ℝ) : ℂ))
    simpa using this
  have hbm : (1 + |b|) ≤ Kb := hbb
  have hmodel : |1 / 2 * mm.re - M0| ≤ 1 / 2 * (Km * Kb * Q) := by
    have h1 : |1 / 2 * mm.re - M0| = 1 / 2 * |mm.re - 2 * M0| := by
      rw [show 1 / 2 * mm.re - M0 = 1 / 2 * (mm.re - 2 * M0) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [h1]
    refine mul_le_mul_of_nonneg_left (hre.trans (hm.trans ?_)) (by norm_num)
    have hq : ym * (c⁻¹ + (y ^ 2)⁻¹) ≤ Q := hQ2
    have : Km * (1 + |b|) * (ym * (c⁻¹ + (y ^ 2)⁻¹)) ≤ Km * Kb * Q :=
      mul_le_mul (mul_le_mul_of_nonneg_left hbm hKm0) hq (by positivity) (by positivity)
    exact this
  -- the cut errors
  have hcut : Ch * ((1 + |b|) * (1 + c ^ 2)) * ((y ^ 81)⁻¹ * (2 * r) ^ (1 / 2 - ((81 : ℕ) : ℝ))) ≤ 67108864 * Ch * Kb * Q := by
    have hib := ibp_bound hc1' hu2
    rw [← hr] at hib
    set Y : ℝ := ((c * u) ^ 81)⁻¹ with hY
    set rp : ℝ := r ^ (1 / 2 - ((81 : ℕ) : ℝ)) with hrp
    have hY0 : 0 < Y := by positivity
    have hrp0 : 0 < rp := by positivity
    have h2p : (2 * r) ^ (1 / 2 - ((81 : ℕ) : ℝ)) ≤ rp := by
      rw [Real.mul_rpow (by norm_num) hr0.le]
      have : (2 : ℝ) ^ (1 / 2 - ((81 : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      calc (2 : ℝ) ^ (1 / 2 - ((81 : ℕ) : ℝ)) * r ^ (1 / 2 - ((81 : ℕ) : ℝ)) ≤ 1 * r ^ (1 / 2 - ((81 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right this hrp0.le
        _ = rp := one_mul _
    have hib' : Y * rp * (1 + c ^ 2) ≤ 67108864 * c⁻¹ * ym := by
      have : Y * rp * (1 + c ^ 2) = (Y * rp * (1 + c ^ 2) * y2) * ym := by
        calc Y * rp * (1 + c ^ 2) = Y * rp * (1 + c ^ 2) * (y2 * ym) := by rw [mul_comm y2 ym, hymy, mul_one]
          _ = _ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hib hym0.le
    have hKb' : Ch * ((1 + |b|) * (1 + c ^ 2)) * (Y * (2 * r) ^ (1 / 2 - ((81 : ℕ) : ℝ))) ≤ Ch * Kb * ((1 + c ^ 2) * (Y * rp)) := by
      have e1 : Ch * ((1 + |b|) * (1 + c ^ 2)) ≤ Ch * Kb * (1 + c ^ 2) := by
        have := mul_le_mul_of_nonneg_right hbm (by positivity : (0 : ℝ) ≤ 1 + c ^ 2)
        nlinarith only [mul_le_mul_of_nonneg_left this hCh0]
      calc Ch * ((1 + |b|) * (1 + c ^ 2)) * (Y * (2 * r) ^ (1 / 2 - ((81 : ℕ) : ℝ))) ≤
            Ch * Kb * (1 + c ^ 2) * (Y * (2 * r) ^ (1 / 2 - ((81 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right e1 (by positivity)
        _ ≤ Ch * Kb * (1 + c ^ 2) * (Y * rp) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2p hY0.le) (by positivity)
        _ = Ch * Kb * ((1 + c ^ 2) * (Y * rp)) := by ring
    refine hKb'.trans ?_
    have h3 : (1 + c ^ 2) * (Y * rp) ≤ 67108864 * c⁻¹ * ym := by nlinarith only [hib']
    have h4 : c⁻¹ * ym ≤ Q := by
      refine le_trans ?_ hQ2
      have : c⁻¹ * ym ≤ ym * (c⁻¹ + (y ^ 2)⁻¹) := by nlinarith only [hym0, hy2i, hci, mul_nonneg hym0.le hy2i.le]
      exact this
    have hChKb : 0 ≤ Ch * Kb := mul_nonneg hCh0 hKb0
    nlinarith only [mul_le_mul_of_nonneg_left h3 hChKb, mul_le_mul_of_nonneg_left h4 hChKb]
  -- assembly
  have hPN : |P.re - N.re| ≤ ‖P - N‖ := by
    have := Complex.abs_re_le_norm (P - N)
    simpa using this
  have hmain' : ‖P - N‖ ≤ (1310720 * Cp + 67108864 * Cs * (Ah * Kb + 1) * ℓ) * Q + 2 * Et := hmain
  have htri : |P.re - M0| ≤ |P.re - N.re| + |N.re - 1 / 2 * mm.re| + |1 / 2 * mm.re - M0| := by
    calc |P.re - M0| = |(P.re - N.re) + (N.re - 1 / 2 * mm.re) + (1 / 2 * mm.re - M0)| := by ring_nf
      _ ≤ _ := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
  have hhh : |N.re - 1 / 2 * mm.re| ≤ 67108864 * Ch * Kb * Q := hh.trans hcut
  have hCQ : (1310720 * Cp + 67108864 * Cs * (Ah * Kb + 1) * ℓ + 67108864 * Ch * Kb + Km * Kb) * Q ≤
      (1310720 * Cp + 67108864 * Cs * (Ah * Kb + 1) + 67108864 * Ch * Kb + Km * Kb + 1) * (1 + K4) * (1 + A) *
        (ℓ * (ym * (c⁻¹ + (y ^ 2)⁻¹))) := by
    have h1 : (1310720 * Cp + 67108864 * Cs * (Ah * Kb + 1) + 67108864 * Ch * Kb + Km * Kb + 1) * (1 + K4) * (1 + A) *
        (ℓ * (ym * (c⁻¹ + (y ^ 2)⁻¹))) =
        ((1310720 * Cp + 67108864 * Cs * (Ah * Kb + 1) + 67108864 * Ch * Kb + Km * Kb + 1) * ℓ) * Q := by rw [hQ]; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ hQ0
    have hCs' : 0 ≤ Cs * (Ah * Kb + 1) := mul_nonneg hCs0 (by positivity)
    have hCh' : 0 ≤ Ch * Kb := mul_nonneg hCh0 hKb0
    have hKm' : 0 ≤ Km * Kb := mul_nonneg hKm0 hKb0
    nlinarith only [hCp0, hCs', hCh', hKm', hℓ1, mul_nonneg hCp0 (sub_nonneg.mpr hℓ1), mul_nonneg hCs' (sub_nonneg.mpr hℓ1),
      mul_nonneg hCh' (sub_nonneg.mpr hℓ1), mul_nonneg hKm' (sub_nonneg.mpr hℓ1)]
  have hfin : |P.re - M0| ≤ (1310720 * Cp + 67108864 * Cs * (Ah * Kb + 1) * ℓ + 67108864 * Ch * Kb + Km * Kb) * Q + 2 * Et := by
    have := htri
    nlinarith only [this, hPN, hmain', hhh, hmodel, hQ0, hKm0, hKb0, mul_nonneg hKm0 hKb0]
  exact hfin.trans (by linarith only [hCQ])

/-- info: 'FormalResearch.SignUncertainty.hhatEnd_cut_estimate_lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatEnd_cut_estimate_lam

end FormalResearch.SignUncertainty
