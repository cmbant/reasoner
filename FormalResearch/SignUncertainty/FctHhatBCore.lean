/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacBCore
public import FormalResearch.SignUncertainty.FctHhatLeftB

/-!
# `ĥ` macroscopic band, regime B: the phase integral (`fct:hhat-mac`)

`hhatBCore`: for `R̃(τ_a) ≤ L ≤ ¼ log c` and the saddle `s` (`R̃(s) = L`), the real part of the `ĥ` half-line phase integral satisfies

`√π (cu)^{-1/2} e^{-u} - (√(2π/(c R̃'(s))) ‖hhatMacAmp(s)‖ + C (c^{-8/5} + c^{-2}(1+u)^6 + c^{-3/2}/s)) ≤ Re hhatPhaseInt`,  `u = L - θ₁⁻/c`.

The `ĥ` analogue of `bCore`: the partition of unity `1 = ρ + ρL + ρR`, with `saddle_piece_abs` and `rightPiece` (amplitude-generic, family `hhatEdgeAmpFamily`)
and the real-part left piece `hhatLeftB`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.FctEdgeIbp
open FormalResearch.SignUncertainty.CtOsc

namespace FormalResearch.SignUncertainty

set_option maxHeartbeats 3200000 in
/-- **The sharp `ĥ` regime-B phase integral**: uses `hhatLeftB_sharp` (`c^{-9/5}`) and the local exponential
decay `e^{-(π/4) s}` of `hhatMacAmp` on `[s/2, ∞)` in `saddle_piece_abs_loc`. -/
theorem hhatBCore_sharp {K4 τa : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) (hτa : 0 < τa) (hτa8 : τa ≤ 1 / 8) :
    ∃ C c₀ q D : ℝ, 0 ≤ C ∧ 64 ≤ c₀ ∧ 0 < q ∧ ∀ {c α L L1 : ℝ}, Zp .ce K4 (-1) c α → c₀ ≤ c → hhatAdm h K4 c L1 α →
      |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) → farRK .ce K4 (-1) c α τa ≤ L → L ≤ 1 / 4 * Real.log c →
      ∃ s : ℝ, τa ≤ s ∧ s ≤ 2 * c ^ (1 / 4 : ℝ) ∧ farRK .ce K4 (-1) c α s = L ∧
        q / s ≤ deriv (farRK .ce K4 (-1) c α) s ∧ deriv (farRK .ce K4 (-1) c α) s ≤ 2 / s ∧
        q / 8 ≤ L - ctTheta1 (-1) / c ∧ q / 4 ≤ L ∧ L ≤ Real.log (1 + π * s / 2) + D ∧
        Real.sqrt π * ((c * (L - ctTheta1 (-1) / c)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(L - ctTheta1 (-1) / c))) -
          (Real.sqrt (2 * π / (c * deriv (farRK .ce K4 (-1) c α) s)) * ‖hhatMacAmp K4 c L1 α s‖ +
            C * (c ^ (-(9 / 5 : ℝ)) + c ^ (-(2 : ℝ)) * (1 + (L - ctTheta1 (-1) / c)) ^ 6 +
              Real.exp (-(π / 4) * s) * c ^ (-(3 / 2 : ℝ)) / s)) ≤
          (hhatPhaseInt K4 c L1 α L).re := by
  obtain ⟨q, D, K2, K3, cG, hq, hD, hK2, hK3, hcG16, hgeom⟩ := R_geom .ce hτa hτa8 hK4
  obtain ⟨θ, Ks, hθ0, hθ1, hKs0, hsad⟩ := saddle_piece_abs_loc hτa hτa8 hq hK2 hK3
  set κ : ℝ := min (θ / 4) (1 / 8) with hκdef
  have hκ0 : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκ8 : κ ≤ 1 / 8 := min_le_right _ _
  have hκθ : κ ≤ θ / 4 := min_le_left _ _
  set w : ℝ := κ / 4 with hwdef
  have hw0 : 0 < w := by positivity
  have hwκ : w < κ := by rw [hwdef]; linarith only [hκ0]
  have hw8 : w ≤ 1 / 8 := by rw [hwdef]; linarith only [hκ8]
  obtain ⟨Kρ, hKρ0, hbump⟩ := bump_scaled hw0 hwκ (hκ8.trans (by norm_num))
  obtain ⟨Cl, cl, hCl0, hcl64, hleft⟩ := hhatLeftB_sharp hK4 h hτa hq hD hw0 hw8 hκ8 hKρ0
  obtain ⟨Cr, cr, hCr0, hcr16, hright⟩ := rightPiece .ce hhatMacAmp (hhatAdm h) (hhatEdgeAmpFamily hK4 h 2) hK4 hτa hq hw0 hw8 hκ8 hKρ0
  obtain ⟨Aa, cA, hAa0, hcA1, hAmpExp⟩ := hhatMacAmp_symbol_ce_exp hK4 h 2
  obtain ⟨Kb, cb, hKb0, hcb, hbd⟩ := farR_boundsK .ce 0
  obtain ⟨Kθ, hKθ⟩ := FctSym.ctTheta1_bound
  set KB : ℝ := Aa * (8 + 5 * Kρ 1 + Kρ 2) * (1 / τa) ^ 2 with hKB
  have hKB0 : 0 ≤ KB := by have := hKρ0 1; have := hKρ0 2; simp only [hKB]; positivity
  set Cs : ℝ := 2 * Ks * KB / ((q / 4) * Real.sqrt (q / 4)) with hCs
  have hCs0 : 0 ≤ Cs := by simp only [hCs]; positivity
  refine ⟨Cl + Cr + Cs,
    max cG (max cb (max cl (max cr (max cA (max (4 / (τa * q) + 64) (8 * |Kθ| / q + 64)))))), q, D,
    by positivity, ?_, hq, ?_⟩
  · have h0 : (0 : ℝ) ≤ 4 / (τa * q) := by positivity
    have : (64 : ℝ) ≤ 4 / (τa * q) + 64 := by linarith only [h0]
    exact this.trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))))
  intro c α L L1 hZ hc hadm hL1 hRτa hL
  obtain ⟨hccG, hccb, hccl, hccr, hccA, hcc4, hccK⟩ : cG ≤ c ∧ cb ≤ c ∧ cl ≤ c ∧ cr ≤ c ∧ cA ≤ c ∧
      4 / (τa * q) + 64 ≤ c ∧ 8 * |Kθ| / q + 64 ≤ c := by simpa [max_le_iff] using hc
  have hc16 : 16 ≤ c := hZ.hc
  have hc0 : 0 < c := by linarith only [hc16]
  have hα2 : |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
    have := hZ.hα; nlinarith only [this, sq_nonneg (c ^ (-(1 / 4 : ℝ)))]
  obtain ⟨s, hsa, hs2, hsL, hwin, hgapL, hLq, hgapR, hRabs⟩ := hgeom hZ hccG hRτa hL
  have hs0 : 0 < s := lt_of_lt_of_le hτa hsa
  have hX4 := rpow_quarter_ge_two hc16
  have hs4 : s ≤ 4 * c ^ (1 / 4 : ℝ) := by linarith only [hs2, hX4]
  obtain ⟨hw1, hw2, -, -⟩ := hwin s (by linarith only [hsa, hτa]) hs4
  refine ⟨s, hsa, hs2, hsL, ?_, ?_, ?_, hLq, ?_, ?_⟩
  · simpa [iteratedDeriv_one] using hw1
  · simpa [iteratedDeriv_one] using hw2
  · -- `u ≥ q/8`
    have hθc : |ctTheta1 (-1) / c| ≤ q / 8 := by
      rw [abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
      have h1 := hKθ (-1)
      have h2 : |Kθ| ≤ q / 8 * c := by
        have : 8 * |Kθ| / q ≤ c - 64 := by linarith only [hccK]
        rw [div_le_iff₀ hq] at this
        nlinarith only [this, hq]
      linarith only [h1, le_abs_self Kθ, h2]
    have := (abs_le.mp hθc).2
    linarith only [this, hLq]
  · have := hRabs s hs0 le_rfl
    rw [hsL] at this
    exact (le_abs_self _).trans this
  -- the pieces
  set u : ℝ := L - ctTheta1 (-1) / c with hudef
  have hθc : |ctTheta1 (-1) / c| ≤ q / 8 := by
    rw [abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    have h1 := hKθ (-1)
    have h2 : |Kθ| ≤ q / 8 * c := by
      have : 8 * |Kθ| / q ≤ c - 64 := by linarith only [hccK]
      rw [div_le_iff₀ hq] at this
      nlinarith only [this, hq]
    linarith only [h1, le_abs_self Kθ, h2]
  have hu0' : q / 8 ≤ u := by
    have := (abs_le.mp hθc).2
    linarith only [this, hLq]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu0'
  obtain ⟨ρ, hρcd, hρ01, h1, h0, hρb⟩ := hbump hs0
  have hRcd := (hbd hK4 (Or.inr rfl) hccb hZ.hτD hZ.hK4τ hα2).1
  have hPl := hleft hZ hccl hadm hL1 hsa hρcd hρ01 h1 h0 hρb hgapL hLq hRabs
  have hPr := hright hZ hccr hadm hL1 hsa hρcd hρ01 h1 h0 hρb hgapR
  -- the saddle piece
  have hlam : 1 ≤ c * (s ^ 2 * iteratedDeriv 1 (farRK .ce K4 (-1) c α) s / 4) := by
    have h1' : q / s ≤ iteratedDeriv 1 (farRK .ce K4 (-1) c α) s := hw1
    have h2 : s * q ≤ s ^ 2 * iteratedDeriv 1 (farRK .ce K4 (-1) c α) s := by
      have := mul_le_mul_of_nonneg_left h1' (sq_nonneg s)
      have e : s ^ 2 * (q / s) = s * q := by field_simp
      linarith only [this, e]
    have h3 : 4 / (τa * q) ≤ c := by linarith only [hcc4]
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 : τa * q ≤ s ^ 2 * iteratedDeriv 1 (farRK .ce K4 (-1) c α) s := by nlinarith only [h2, hsa, hq]
    have h5 := mul_le_mul_of_nonneg_left h4 hc0.le
    linarith only [h3, h5]
  have hΦd : ∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 →
      HasDerivAt (fun τ => concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) (L - farRK .ce K4 (-1) c α τ) τ := by
    intro τ h1' h2'
    have hτ0 : 0 < τ := by linarith only [h1', hs0]
    have hΦ_cd : ContDiffOn ℝ ∞ (fun t : ℝ => concretePhiTildeK .ce K4 (-1) c t (L1, α)) (Ioi 0) :=
      concretePhiTilde_contDiffOnK .ce hK4 hc0 hZ.hτD
    have hΦ_hd : HasDerivAt (fun t : ℝ => concretePhiTildeK .ce K4 (-1) c t (L1, α))
        (deriv (fun t : ℝ => concretePhiTildeK .ce K4 (-1) c t (L1, α)) τ) τ :=
      ((hΦ_cd.contDiffAt (isOpen_Ioi.mem_nhds hτ0)).differentiableAt (by simp)).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => (L - L1) * t) (L - L1) τ := by
      simpa using (hasDerivAt_id τ).const_mul (L - L1)
    have hd : HasDerivAt (fun τ => concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ)
        (deriv (fun t : ℝ => concretePhiTildeK .ce K4 (-1) c t (L1, α)) τ + (L - L1)) τ := hΦ_hd.add hlin
    have e := concretePhi_deriv .ce (K4 := K4) (ε := -1) (c := c) (L1 := L1) (α := α) (L := L) hK4 hc0 hZ.hτD hτ0
    rw [hd.deriv] at e
    rw [← e]; exact hd
  obtain ⟨-, hL1eq, hαeq⟩ := hadm
  obtain ⟨haCd', haBdExp'⟩ := hAmpExp hccA
  have haCd : ContDiffOn ℝ (2 : ℕ) (hhatMacAmp K4 c L1 α) (Ioi 0) := by
    rw [hL1eq, hαeq]; exact haCd'
  have haBdExp : ∀ k ≤ 2, ∀ τ : ℝ, 0 < τ →
      ‖iteratedDeriv k (hhatMacAmp K4 c L1 α) τ‖ ≤
        Aa * Real.exp (-(π / 2) * τ) * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by
    rw [hL1eq, hαeq]; exact haBdExp'
  have haBdLoc : ∀ k ≤ 2, ∀ τ : ℝ, s / 2 ≤ τ →
      ‖iteratedDeriv k (hhatMacAmp K4 c L1 α) τ‖ ≤
        (Aa * Real.exp (-(π / 4) * s)) * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by
    intro k hk τ hτs
    have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτs
    refine (haBdExp k hk τ hτ0).trans ?_
    have hexp : Real.exp (-(π / 2) * τ) ≤ Real.exp (-(π / 4) * s) :=
      Real.exp_le_exp.mpr (by nlinarith only [hτs, Real.pi_pos])
    have hew0 : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ0.ne').le _
    have hp0 : 0 ≤ τ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hτ0.le _
    have hq0 : 0 ≤ (1 + τ) ^ (-2 : ℤ) := zpow_nonneg (by linarith) _
    gcongr
  have hρ1 : ∀ τ, |deriv ρ τ| ≤ Kρ 1 / s := by
    intro τ
    have := hρb 1 τ
    rw [iteratedDeriv_one, pow_one, ← div_eq_mul_inv] at this
    exact this
  have hρ2 : ∀ τ, |deriv (deriv ρ) τ| ≤ Kρ 2 / s ^ 2 := by
    intro τ
    have := hρb 2 τ
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← div_eq_mul_inv] at this
    exact this
  set Aa_loc : ℝ := Aa * Real.exp (-(π / 4) * s) with hAaloc
  have hAaloc0 : 0 ≤ Aa_loc := by rw [hAaloc]; positivity
  have hPs := hsad (R := farRK .ce K4 (-1) c α) (R1 := iteratedDeriv 1 (farRK .ce K4 (-1) c α))
    (R2 := iteratedDeriv 2 (farRK .ce K4 (-1) c α)) (R3 := iteratedDeriv 3 (farRK .ce K4 (-1) c α))
    (Φ := fun τ => concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) (ρ := ρ) (a := hhatMacAmp K4 c L1 α)
    (s := s) (c := c) (L := L) (Aa := Aa_loc) (Kρ1 := Kρ 1) (Kρ2 := Kρ 2) hsa hc0 hAaloc0 (hKρ0 1) (hKρ0 2) hlam
    (fun τ h1' h2' => by
      have hτ0 : 0 < τ := by linarith only [h1', hs0]
      simpa using hasDerivAt_iteratedDeriv_Ioi hRcd 0 hτ0)
    (fun τ h1' h2' => by
      have hτ0 : 0 < τ := by linarith only [h1', hs0]
      exact hasDerivAt_iteratedDeriv_Ioi hRcd 1 hτ0)
    (fun τ h1' h2' => by
      have hτ0 : 0 < τ := by linarith only [h1', hs0]
      exact hasDerivAt_iteratedDeriv_Ioi hRcd 2 hτ0)
    (((contDiffOn_iteratedDeriv_Ioi hRcd 3).continuousOn).mono (fun τ hτ => lt_of_lt_of_le (by linarith only [hs0]) hτ.1))
    (fun τ h1' h2' => by
      obtain ⟨a1, a2, a3, a4⟩ := hwin τ (by linarith only [h1', hsa, hτa]) (by linarith only [h2', hs2, hX4])
      exact ⟨a1, a2, a3, a4⟩)
    hΦd hsL haCd haBdLoc hρcd hρ01 (h1 s (by rw [sub_self, abs_zero]; positivity)) (fun τ hτ => h0 τ (by nlinarith only [hτ, hκθ, hs0, hθ0, mul_pos hθ0 hs0, mul_le_mul_of_nonneg_right hκθ hs0.le]))
    hρ1 hρ2
  -- the decomposition `1 = ρ + ρL + ρR`
  set Φ : ℝ → ℝ := fun τ => concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ with hΦdef
  set E : ℂ := Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) with hE
  have hunit : ‖E‖ = 1 := by rw [hE, Complex.norm_exp]; simp
  set F' : ℝ → ℂ := fun τ => hhatMacAmp K4 c L1 α τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) with hF'def
  set F : ℝ → ℂ := fun τ => Complex.exp (Complex.I * ((c * Φ τ - π / 4 : ℝ) : ℂ)) * hhatMacAmp K4 c L1 α τ with hFdef
  have hFE : ∀ τ, F τ = E * F' τ := by
    intro τ
    simp only [hFdef, hF'def]
    rw [show Complex.exp (Complex.I * ((c * Φ τ - π / 4 : ℝ) : ℂ)) = E * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) by
      rw [hE, ← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  have hΦc : ContinuousOn Φ (Ioi 0) := farPhi_continuousOnK .ce (K4 := K4) (ε := -1) (c := c) (L1 := L1) (α := α) (L := L)
    hK4 hc0 hZ.hτD
  have hF'c : ContinuousOn F' (Ioi 0) := by
    refine haCd.continuousOn.mul ?_
    exact Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hΦc)))
  have hF'int : IntegrableOn F' (Ioi 0) := by
    refine Integrable.mono' (integrableOn_cuspDom.const_mul Aa) (hF'c.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun τ hτ => ?_)
    have hb := haBdExp 0 (by norm_num) τ hτ
    simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hb
    simp only [hF'def, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    have hexp : Real.exp (-(π / 2) * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, mem_Ioi.mp hτ])
    have hp0 : 0 ≤ τ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (mem_Ioi.mp hτ).le _
    have hq0 : 0 ≤ (1 + τ) ^ (-2 : ℤ) := zpow_nonneg (by linarith [mem_Ioi.mp hτ]) _
    calc ‖hhatMacAmp K4 c L1 α τ‖
        ≤ Aa * Real.exp (-(π / 2) * τ) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := hb
      _ ≤ Aa * 1 * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by gcongr
      _ = Aa * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) := by ring
  have hFint : IntegrableOn F (Ioi 0) := by
    have := hF'int.const_mul E
    have e : F = fun τ => E * F' τ := funext hFE
    rw [e]; exact this
  have hcl01 : ∀ τ, 0 ≤ cutL s ρ τ ∧ cutL s ρ τ ≤ 1 := by
    intro τ; unfold cutL; split_ifs
    · constructor <;> linarith only [(hρ01 τ).1, (hρ01 τ).2]
    · exact ⟨le_rfl, zero_le_one⟩
  have hcr01 : ∀ τ, 0 ≤ cutR s ρ τ ∧ cutR s ρ τ ≤ 1 := by
    intro τ; unfold cutR; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · constructor <;> linarith only [(hρ01 τ).1, (hρ01 τ).2]
  have hsplit := split_three hFint hρcd.continuous.measurable (cutL_contDiff hρcd hw0 hs0 h1).continuous.measurable
    (cutR_contDiff hρcd hw0 hs0 h1).continuous.measurable
    (fun τ => by rw [abs_of_nonneg (hρ01 τ).1]; exact (hρ01 τ).2)
    (fun τ => by rw [abs_of_nonneg (hcl01 τ).1]; exact (hcl01 τ).2)
    (fun τ => by rw [abs_of_nonneg (hcr01 τ).1]; exact (hcr01 τ).2)
    (fun τ => cutL_add_cutR s ρ τ)
  have hPh : hhatPhaseInt K4 c L1 α L = ∫ τ in Ioi (0 : ℝ), F τ := rfl
  set Pρ : ℂ := ∫ τ in Ioi (0 : ℝ), ((ρ τ : ℝ) : ℂ) * F τ with hPρ
  set Pl : ℂ := ∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) * F τ with hPl'
  set Pr : ℂ := ∫ τ in Ioi (0 : ℝ), ((cutR s ρ τ : ℝ) : ℂ) * F τ with hPr'
  have hPsum : hhatPhaseInt K4 c L1 α L = Pρ + Pl + Pr := by rw [hPh]; exact hsplit
  have hPρn : ‖Pρ‖ = ‖∫ τ in Ioi (0 : ℝ), ((ρ τ : ℝ) : ℂ) * hhatMacAmp K4 c L1 α τ *
      Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ))‖ := by
    rw [hPρ, show (∫ τ in Ioi (0 : ℝ), ((ρ τ : ℝ) : ℂ) * F τ) = ∫ τ in Ioi (0 : ℝ), E *
      (((ρ τ : ℝ) : ℂ) * hhatMacAmp K4 c L1 α τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ))) from
      setIntegral_congr_fun measurableSet_Ioi fun τ _ => by rw [hFE]; simp only [hF'def]; ring,
      integral_const_mul, norm_mul, hunit, one_mul]
  have hPrn : ‖Pr‖ = ‖∫ τ in Ioi (0 : ℝ), ((cutR s ρ τ : ℝ) : ℂ) * hhatMacAmp K4 c L1 α τ *
      Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ))‖ := by
    rw [hPr', show (∫ τ in Ioi (0 : ℝ), ((cutR s ρ τ : ℝ) : ℂ) * F τ) = ∫ τ in Ioi (0 : ℝ), E *
      (((cutR s ρ τ : ℝ) : ℂ) * hhatMacAmp K4 c L1 α τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ))) from
      setIntegral_congr_fun measurableSet_Ioi fun τ _ => by rw [hFE]; simp only [hF'def]; ring,
      integral_const_mul, norm_mul, hunit, one_mul]
  -- the three bounds
  have hR1s : q / s ≤ iteratedDeriv 1 (farRK .ce K4 (-1) c α) s := hw1
  set KB_loc : ℝ := Aa_loc * (8 + 5 * Kρ 1 + Kρ 2) * (1 / τa) ^ 2 with hKBloc
  have hKBloc_eq : KB_loc = Real.exp (-(π / 4) * s) * KB := by rw [hKBloc, hAaloc, hKB]; ring
  have hKBloc0 : 0 ≤ KB_loc := by rw [hKBloc_eq]; positivity
  have hEs := es_bound (s := s) (c := c) (q := q) (Ks := Ks) (KB := KB_loc) (R1 := iteratedDeriv 1 (farRK .ce K4 (-1) c α) s)
    hs0 hc0 hq hKs0 hKBloc0 hR1s
  rw [iteratedDeriv_one] at hPs hEs
  have hPρb : ‖Pρ‖ ≤ Real.sqrt (2 * π / (c * deriv (farRK .ce K4 (-1) c α) s)) * ‖hhatMacAmp K4 c L1 α s‖ +
      Cs * (Real.exp (-(π / 4) * s) * c ^ (-(3 / 2 : ℝ)) / s) := by
    rw [hPρn]
    refine hPs.trans ?_
    have hEs' : (2 * Ks * KB_loc / (q / 4 * Real.sqrt (q / 4))) * c ^ (-(3 / 2 : ℝ)) / s =
        Cs * (Real.exp (-(π / 4) * s) * c ^ (-(3 / 2 : ℝ)) / s) := by
      rw [hKBloc_eq, hCs]; ring
    linarith only [hEs, hEs']
  have hPlb : |Pl.re - Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u))| ≤
      Cl * (c ^ (-(9 / 5 : ℝ)) + c ^ (-(2 : ℝ)) * (1 + u) ^ 6) := hPl.2
  have hPrb : ‖Pr‖ ≤ Cr * (c ^ 2)⁻¹ := by rw [hPrn]; exact hPr
  have hx1 : 0 ≤ c ^ (-(9 / 5 : ℝ)) := Real.rpow_nonneg hc0.le _
  have hT1 : 1 ≤ (1 + u) ^ 6 := one_le_pow₀ (by linarith only [hu0])
  have hcn : c ^ (-(2 : ℝ)) = (c ^ 2)⁻¹ := by
    rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hx2 : 0 ≤ c ^ (-(2 : ℝ)) * (1 + u) ^ 6 := by positivity
  have hx2' : (c ^ 2)⁻¹ ≤ c ^ (-(2 : ℝ)) * (1 + u) ^ 6 := by
    rw [← hcn]; nlinarith only [hT1, Real.rpow_nonneg hc0.le (-(2 : ℝ))]
  have hx4 : 0 ≤ Real.exp (-(π / 4) * s) * c ^ (-(3 / 2 : ℝ)) / s := by positivity
  have hre : (hhatPhaseInt K4 c L1 α L).re = Pρ.re + Pl.re + Pr.re := by
    rw [hPsum, Complex.add_re, Complex.add_re]
  have hρre : -‖Pρ‖ ≤ Pρ.re := by have := Complex.abs_re_le_norm Pρ; linarith only [(abs_le.mp this).1]
  have hrre : -‖Pr‖ ≤ Pr.re := by have := Complex.abs_re_le_norm Pr; linarith only [(abs_le.mp this).1]
  have hlre := (abs_le.mp hPlb).1
  have hCr' : Cr * (c ^ 2)⁻¹ ≤ Cr * (c ^ (-(2 : ℝ)) * (1 + u) ^ 6) := mul_le_mul_of_nonneg_left hx2' hCr0
  rw [hre]
  nlinarith only [hρre, hrre, hlre, hPρb, hPrb, hCr', mul_nonneg hCl0 hx4, mul_nonneg hCr0 hx1, mul_nonneg hCr0 hx4,
    mul_nonneg hCs0 hx1, mul_nonneg hCs0 hx2]

/-- info: 'FormalResearch.SignUncertainty.hhatBCore_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatBCore_sharp

/-- **The `ĥ` regime-B phase integral** (see the module docstring). -/
theorem hhatBCore {K4 τa : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) (hτa : 0 < τa) (hτa8 : τa ≤ 1 / 8) :
    ∃ C c₀ q D : ℝ, 0 ≤ C ∧ 64 ≤ c₀ ∧ 0 < q ∧ ∀ {c α L L1 : ℝ}, Zp .ce K4 (-1) c α → c₀ ≤ c → hhatAdm h K4 c L1 α →
      |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) → farRK .ce K4 (-1) c α τa ≤ L → L ≤ 1 / 4 * Real.log c →
      ∃ s : ℝ, τa ≤ s ∧ s ≤ 2 * c ^ (1 / 4 : ℝ) ∧ farRK .ce K4 (-1) c α s = L ∧
        q / s ≤ deriv (farRK .ce K4 (-1) c α) s ∧ deriv (farRK .ce K4 (-1) c α) s ≤ 2 / s ∧
        q / 8 ≤ L - ctTheta1 (-1) / c ∧ q / 4 ≤ L ∧ L ≤ Real.log (1 + π * s / 2) + D ∧
        Real.sqrt π * ((c * (L - ctTheta1 (-1) / c)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(L - ctTheta1 (-1) / c))) -
          (Real.sqrt (2 * π / (c * deriv (farRK .ce K4 (-1) c α) s)) * ‖hhatMacAmp K4 c L1 α s‖ +
            C * (c ^ (-(8 / 5 : ℝ)) + c ^ (-(2 : ℝ)) * (1 + (L - ctTheta1 (-1) / c)) ^ 6 + c ^ (-(3 / 2 : ℝ)) / s)) ≤
          (hhatPhaseInt K4 c L1 α L).re := by
  obtain ⟨C, c₀, q, D, hC0, hc₀, hq, H⟩ := hhatBCore_sharp hK4 h hτa hτa8
  refine ⟨C, c₀, q, D, hC0, hc₀, hq, fun {c α L L1} hZ hc hadm hL1 hRτa hL => ?_⟩
  obtain ⟨s, hsa, hs2, hsL, hw1, hw2, hu8, hLq, hLlog, hbc⟩ := H hZ hc hadm hL1 hRτa hL
  refine ⟨s, hsa, hs2, hsL, hw1, hw2, hu8, hLq, hLlog, ?_⟩
  have hc0 : 0 < c := by linarith only [hc₀, hc]
  have hs0 : 0 < s := lt_of_lt_of_le hτa hsa
  have h1 : c ^ (-(9 / 5 : ℝ)) ≤ c ^ (-(8 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hc₀, hc]) (by norm_num)
  have h2 : Real.exp (-(π / 4) * s) * c ^ (-(3 / 2 : ℝ)) / s ≤ c ^ (-(3 / 2 : ℝ)) / s := by
    have hexp : Real.exp (-(π / 4) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hs0])
    have hc32 : 0 ≤ c ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hc0.le _
    exact div_le_div_of_nonneg_right (by nlinarith only [hexp, hc32]) hs0.le
  have h3 : C * (c ^ (-(9 / 5 : ℝ)) + c ^ (-(2 : ℝ)) * (1 + (L - ctTheta1 (-1) / c)) ^ 6 +
        Real.exp (-(π / 4) * s) * c ^ (-(3 / 2 : ℝ)) / s) ≤
      C * (c ^ (-(8 / 5 : ℝ)) + c ^ (-(2 : ℝ)) * (1 + (L - ctTheta1 (-1) / c)) ^ 6 + c ^ (-(3 / 2 : ℝ)) / s) :=
    mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hC0
  linarith only [hbc, h3]

/-- info: 'FormalResearch.SignUncertainty.hhatBCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatBCore

end FormalResearch.SignUncertainty
