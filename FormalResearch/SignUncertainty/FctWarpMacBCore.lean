/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacAmpFam
public import FormalResearch.SignUncertainty.FctWarpMacBRight
public import FormalResearch.SignUncertainty.FctWarpMacBGeo2
public import FormalResearch.SignUncertainty.FctWarpMacBSad2

/-!
# Macroscopic band `fct:warp-asymp` (3), regime B: the phase integral

`bCore`: for `R(τ_a) ≤ L ≤ ¼ log c` and the saddle `s` (`R(s) = L`),

`(π²/12) √(π/(c u)) - (√(2π/(c R'(s))) ‖a(s)‖ + C (c^{-8/5} + (c u)^{-3/2} + c^{-2} + c^{-3/2}/s)) ≤ Re J_L`,  `u = L - θ₁^ε/c`.

The proof splits `1 = ρ + ρL + ρR` (bump at the saddle, left and right cutoffs) and combines `saddle_piece_abs`, `leftPiece`, `rightPiece`.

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

lemma contDiffOn_iteratedDeriv_Ioi {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f (Ioi 0)) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv n f) (Ioi 0) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

lemma hasDerivAt_iteratedDeriv_Ioi {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f (Ioi 0)) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f t) t := by
  have := ((contDiffOn_iteratedDeriv_Ioi h n).contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by simp)
  rw [iteratedDeriv_succ]
  exact this.hasDerivAt

/-- Splitting an integral along a partition of unity into three bounded measurable pieces. -/
lemma split_three {F : ℝ → ℂ} (hF : IntegrableOn F (Ioi 0)) {ρ cl cr : ℝ → ℝ}
    (hρ : Measurable ρ) (hcl : Measurable cl) (hcr : Measurable cr)
    (hρb : ∀ τ, |ρ τ| ≤ 1) (hclb : ∀ τ, |cl τ| ≤ 1) (hcrb : ∀ τ, |cr τ| ≤ 1)
    (hsum : ∀ τ, ρ τ + cl τ + cr τ = 1) :
    ∫ τ in Ioi (0 : ℝ), F τ =
      (∫ τ in Ioi (0 : ℝ), ((ρ τ : ℝ) : ℂ) * F τ) + (∫ τ in Ioi (0 : ℝ), ((cl τ : ℝ) : ℂ) * F τ) +
        ∫ τ in Ioi (0 : ℝ), ((cr τ : ℝ) : ℂ) * F τ := by
  have hint : ∀ {g : ℝ → ℝ}, Measurable g → (∀ τ, |g τ| ≤ 1) → IntegrableOn (fun τ => ((g τ : ℝ) : ℂ) * F τ) (Ioi 0) := by
    intro g hg hgb
    refine Integrable.bdd_mul (c := 1) hF (Complex.measurable_ofReal.comp hg).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun τ => by simpa using hgb τ
  have e1 := integral_add (hint hρ hρb) (hint hcl hclb)
  have e2 := integral_add ((hint hρ hρb).add (hint hcl hclb)) (hint hcr hcrb)
  simp only [Pi.add_apply] at e1 e2
  rw [← e1, ← e2]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  have : ((ρ τ : ℝ) : ℂ) + ((cl τ : ℝ) : ℂ) + ((cr τ : ℝ) : ℂ) = 1 := by exact_mod_cast hsum τ
  simp only [← add_mul, this, one_mul]


/-- The saddle-piece error is `O(c^{-3/2}/s)`. -/
lemma es_bound {s c q Ks KB R1 : ℝ} (hs : 0 < s) (hc : 0 < c) (hq : 0 < q) (hKs : 0 ≤ Ks) (hKB : 0 ≤ KB)
    (hR1 : q / s ≤ R1) :
    s / 2 * Nn s * Ks * (4 * KB) / ((c * (s ^ 2 * R1 / 4)) * Real.sqrt (c * (s ^ 2 * R1 / 4))) ≤
      (2 * Ks * KB / ((q / 4) * Real.sqrt (q / 4))) * c ^ (-(3 / 2 : ℝ)) / s := by
  have hsq0 : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hcq0 : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hq4 : 0 < Real.sqrt (q / 4) := Real.sqrt_pos.mpr (by positivity)
  have hR1' : s * q ≤ s ^ 2 * R1 := by
    have := mul_le_mul_of_nonneg_left hR1 (sq_nonneg s)
    have e : s ^ 2 * (q / s) = s * q := by field_simp
    linarith only [this, e]
  set X0 : ℝ := c * (s * q / 4) with hX0
  have hX0pos : 0 < X0 := by positivity
  have hX : X0 ≤ c * (s ^ 2 * R1 / 4) := by
    rw [hX0]; apply mul_le_mul_of_nonneg_left _ hc.le; linarith only [hR1']
  have hXX : X0 * Real.sqrt X0 ≤ (c * (s ^ 2 * R1 / 4)) * Real.sqrt (c * (s ^ 2 * R1 / 4)) :=
    mul_le_mul hX (Real.sqrt_le_sqrt hX) (Real.sqrt_nonneg _) (by linarith only [hX, hX0pos])
  have hNn : Nn s = Real.sqrt s / (1 + s) := by
    unfold Nn; rw [Real.sqrt_eq_rpow]
  have hc32 : c ^ (-(3 / 2 : ℝ)) = (c * Real.sqrt c)⁻¹ := by
    rw [Real.rpow_neg hc.le, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hc.le (by norm_num)]
    norm_num
  have hX0e : X0 * Real.sqrt X0 = (c * Real.sqrt c) * ((s * Real.sqrt s) * ((q / 4) * Real.sqrt (q / 4))) := by
    rw [hX0, show c * (s * q / 4) = c * (s * (q / 4)) by ring, Real.sqrt_mul hc.le, Real.sqrt_mul hs.le]
    ring
  have hpos : 0 < (c * Real.sqrt c) * ((s * Real.sqrt s) * ((q / 4) * Real.sqrt (q / 4))) := by positivity
  have hnum : 0 ≤ s / 2 * Nn s * Ks * (4 * KB) := by
    have : 0 ≤ Nn s := by rw [hNn]; positivity
    positivity
  calc s / 2 * Nn s * Ks * (4 * KB) / ((c * (s ^ 2 * R1 / 4)) * Real.sqrt (c * (s ^ 2 * R1 / 4)))
      ≤ s / 2 * Nn s * Ks * (4 * KB) / (X0 * Real.sqrt X0) :=
        div_le_div_of_nonneg_left hnum (by positivity) hXX
    _ = (2 * Ks * KB / ((q / 4) * Real.sqrt (q / 4))) * (c * Real.sqrt c)⁻¹ / (1 + s) := by
        rw [hX0e, hNn]; field_simp
        ring
    _ ≤ (2 * Ks * KB / ((q / 4) * Real.sqrt (q / 4))) * (c * Real.sqrt c)⁻¹ / s := by
        apply div_le_div_of_nonneg_left (by positivity) hs (by linarith only)
    _ = _ := by rw [hc32]


set_option maxHeartbeats 3200000 in
/-- **The regime-B phase integral** (see the module docstring). -/
theorem bCore (kind : StripKernelChoice) {K4 τa : ℝ} (hK4 : 1 ≤ K4) (hτa : 0 < τa) (hτa8 : τa ≤ 1 / 8) :
    ∃ C c₀ q : ℝ, 0 ≤ C ∧ 64 ≤ c₀ ∧ 0 < q ∧ ∀ {ε c α L L1 : ℝ}, Zp kind K4 ε c α → c₀ ≤ c →
      |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) → farRK kind K4 ε c α τa ≤ L → L ≤ 1 / 4 * Real.log c →
      ∃ s : ℝ, τa ≤ s ∧ s ≤ 2 * c ^ (1 / 4 : ℝ) ∧ farRK kind K4 ε c α s = L ∧
        q / s ≤ deriv (farRK kind K4 ε c α) s ∧ deriv (farRK kind K4 ε c α) s ≤ 2 / s ∧
        q / 8 ≤ L - ctTheta1 ε / c ∧
        (π ^ 2 / 12) * Real.sqrt (π / (c * (L - ctTheta1 ε / c))) -
          (Real.sqrt (2 * π / (c * deriv (farRK kind K4 ε c α) s)) * ‖concreteEdgeAmpK kind K4 c L1 α s‖ +
            C * (c ^ (-(8 / 5 : ℝ)) + (c * (L - ctTheta1 ε / c)) ^ (-(3 / 2 : ℝ)) + (c ^ 2)⁻¹ +
              c ^ (-(3 / 2 : ℝ)) / s)) ≤
          (warpPhaseIntegralK kind K4 ε c L1 α L).re := by
  obtain ⟨q, D, K2, K3, cG, hq, hD, hK2, hK3, hcG16, hgeom⟩ := R_geom kind hτa hτa8 hK4
  obtain ⟨θ, Ks, hθ0, hθ1, hKs0, hsad⟩ := saddle_piece_abs hτa hτa8 hq hK2 hK3
  set κ : ℝ := min (θ / 4) (1 / 8) with hκdef
  have hκ0 : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκ8 : κ ≤ 1 / 8 := min_le_right _ _
  have hκθ : κ ≤ θ / 4 := min_le_left _ _
  set w : ℝ := κ / 4 with hwdef
  have hw0 : 0 < w := by positivity
  have hwκ : w < κ := by rw [hwdef]; linarith only [hκ0]
  have hw8 : w ≤ 1 / 8 := by rw [hwdef]; linarith only [hκ8]
  obtain ⟨Kρ, hKρ0, hbump⟩ := bump_scaled hw0 hwκ (hκ8.trans (by norm_num))
  obtain ⟨Cl, cl, hCl0, hcl64, hleft⟩ := leftPiece kind hK4 hτa hq hD hw0 hw8 hκ8 hKρ0
  obtain ⟨Cr, cr, hCr0, hcr16, hright⟩ := rightPiece kind (concreteEdgeAmpK kind) (fun _ _ _ _ => True) (edgeAmpFamily_concrete kind 2) hK4 hτa hq hw0 hw8 hκ8 hKρ0
  obtain ⟨Aa, cA, hAa0, hcA16, hAmp⟩ := warpEdgeAmp_symbolK kind 2
  obtain ⟨Kb, cb, hKb0, hcb, hbd⟩ := farR_boundsK kind 0
  obtain ⟨Kθ, hKθ⟩ := FctSym.ctTheta1_bound
  set KB : ℝ := Aa * (8 + 5 * Kρ 1 + Kρ 2) * (1 / τa) ^ 2 with hKB
  have hKB0 : 0 ≤ KB := by have := hKρ0 1; have := hKρ0 2; simp only [hKB]; positivity
  set Cs : ℝ := 2 * Ks * KB / ((q / 4) * Real.sqrt (q / 4)) with hCs
  have hCs0 : 0 ≤ Cs := by simp only [hCs]; positivity
  refine ⟨Cl + (π ^ 2 / 6) * Real.sqrt π + Cr + Cs,
    max cG (max cb (max cl (max cr (max cA (max (4 / (τa * q) + 64) (8 * |Kθ| / q + 64)))))), q,
    by positivity, ?_, hq, ?_⟩
  · have h0 : (0 : ℝ) ≤ 4 / (τa * q) := by positivity
    have : (64 : ℝ) ≤ 4 / (τa * q) + 64 := by linarith only [h0]
    exact this.trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))))
  intro ε c α L L1 hZ hc hL1 hRτa hL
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
  refine ⟨s, hsa, hs2, hsL, ?_, ?_, ?_, ?_⟩
  · simpa [iteratedDeriv_one] using hw1
  · simpa [iteratedDeriv_one] using hw2
  · -- `u ≥ q/8`
    have hθc : |ctTheta1 ε / c| ≤ q / 8 := by
      rw [abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
      have h1 := hKθ ε
      have h2 : |Kθ| ≤ q / 8 * c := by
        have : 8 * |Kθ| / q ≤ c - 64 := by linarith only [hccK]
        rw [div_le_iff₀ hq] at this
        nlinarith only [this, hq]
      linarith only [h1, le_abs_self Kθ, h2]
    have := (abs_le.mp hθc).2
    linarith only [this, hLq]
  -- the pieces
  set u : ℝ := L - ctTheta1 ε / c with hudef
  have hθc : |ctTheta1 ε / c| ≤ q / 8 := by
    rw [abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    have h1 := hKθ ε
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
  have hRcd := (hbd hK4 hZ.hε hccb hZ.hτD hZ.hK4τ hα2).1
  have hPl := hleft hZ hccl hL1 hsa hρcd hρ01 h1 h0 hρb hgapL hLq hRabs
  have hPr := hright hZ hccr trivial hL1 hsa hρcd hρ01 h1 h0 hρb hgapR
  -- the saddle piece
  have hlam : 1 ≤ c * (s ^ 2 * iteratedDeriv 1 (farRK kind K4 ε c α) s / 4) := by
    have h1' : q / s ≤ iteratedDeriv 1 (farRK kind K4 ε c α) s := hw1
    have h2 : s * q ≤ s ^ 2 * iteratedDeriv 1 (farRK kind K4 ε c α) s := by
      have := mul_le_mul_of_nonneg_left h1' (sq_nonneg s)
      have e : s ^ 2 * (q / s) = s * q := by field_simp
      linarith only [this, e]
    have h3 : 4 / (τa * q) ≤ c := by linarith only [hcc4]
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 : τa * q ≤ s ^ 2 * iteratedDeriv 1 (farRK kind K4 ε c α) s := by nlinarith only [h2, hsa, hq]
    have h5 := mul_le_mul_of_nonneg_left h4 hc0.le
    linarith only [h3, h5]
  have hΦd : ∀ τ : ℝ, s / 2 ≤ τ → τ ≤ 3 * s / 2 →
      HasDerivAt (fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) (L - farRK kind K4 ε c α τ) τ := by
    intro τ h1' h2'
    have hτ0 : 0 < τ := by linarith only [h1', hs0]
    have hΦ_cd : ContDiffOn ℝ ∞ (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α)) (Ioi 0) :=
      concretePhiTilde_contDiffOnK kind hK4 hc0 hZ.hτD
    have hΦ_hd : HasDerivAt (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α))
        (deriv (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α)) τ) τ :=
      ((hΦ_cd.contDiffAt (isOpen_Ioi.mem_nhds hτ0)).differentiableAt (by simp)).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => (L - L1) * t) (L - L1) τ := by
      simpa using (hasDerivAt_id τ).const_mul (L - L1)
    have hd : HasDerivAt (fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ)
        (deriv (fun t : ℝ => concretePhiTildeK kind K4 ε c t (L1, α)) τ + (L - L1)) τ := hΦ_hd.add hlin
    have e := concretePhi_deriv kind (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) (L := L) hK4 hc0 hZ.hτD hτ0
    rw [hd.deriv] at e
    rw [← e]; exact hd
  obtain ⟨haCd, haBd⟩ := hAmp hK4 hccA hZ.hτD hZ.hK4τ hL1 hα2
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
  have hPs := hsad (R := farRK kind K4 ε c α) (R1 := iteratedDeriv 1 (farRK kind K4 ε c α))
    (R2 := iteratedDeriv 2 (farRK kind K4 ε c α)) (R3 := iteratedDeriv 3 (farRK kind K4 ε c α))
    (Φ := fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) (ρ := ρ) (a := concreteEdgeAmpK kind K4 c L1 α)
    (s := s) (c := c) (L := L) (Aa := Aa) (Kρ1 := Kρ 1) (Kρ2 := Kρ 2) hsa hc0 hAa0 (hKρ0 1) (hKρ0 2) hlam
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
    hΦd hsL haCd haBd hρcd hρ01 (h1 s (by rw [sub_self, abs_zero]; positivity)) (fun τ hτ => h0 τ (by nlinarith only [hτ, hκθ, hs0, hθ0, mul_pos hθ0 hs0, mul_le_mul_of_nonneg_right hκθ hs0.le]))
    hρ1 hρ2
  -- the decomposition `1 = ρ + ρL + ρR`
  set Φ : ℝ → ℝ := fun τ => concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ with hΦdef
  set F : ℝ → ℂ := fun τ => concreteEdgeAmpK kind K4 c L1 α τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) with hFdef
  have hΦc : ContinuousOn Φ (Ioi 0) := farPhi_continuousOnK kind (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) (L := L)
    hK4 hc0 hZ.hτD
  have hFc : ContinuousOn F (Ioi 0) := by
    refine haCd.continuousOn.mul ?_
    exact Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hΦc)))
  have hFint : IntegrableOn F (Ioi 0) := by
    refine Integrable.mono' (integrableOn_cuspDom.const_mul Aa) (hFc.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun τ hτ => ?_)
    have hb := haBd 0 (by norm_num) τ hτ
    simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hb
    simp only [hFdef, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    rw [← mul_assoc]
    exact hb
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
  simp only [hFdef, ← mul_assoc] at hsplit
  -- the phase integral
  set P : ℂ := ∫ τ in Ioi (0 : ℝ), concreteEdgeAmpK kind K4 c L1 α τ * Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) with hP
  have hJ : warpPhaseIntegralK kind K4 ε c L1 α L = Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * P := by
    unfold warpPhaseIntegralK
    rw [hP, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [show Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((c * (concretePhiTildeK kind K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  set Pρ : ℂ := ∫ τ in Ioi (0 : ℝ), ((ρ τ : ℝ) : ℂ) * concreteEdgeAmpK kind K4 c L1 α τ *
    Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) with hPρ
  set Pl : ℂ := ∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) * concreteEdgeAmpK kind K4 c L1 α τ *
    Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) with hPl'
  set Pr : ℂ := ∫ τ in Ioi (0 : ℝ), ((cutR s ρ τ : ℝ) : ℂ) * concreteEdgeAmpK kind K4 c L1 α τ *
    Complex.exp (Complex.I * ((c * Φ τ : ℝ) : ℂ)) with hPr'
  have hPsum : P = Pρ + Pl + Pr := hsplit
  set M0 : ℂ := ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / (c * u)) : ℂ)) with hM0
  have hM0e : Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * M0 = (((π ^ 2 / 12) * Real.sqrt (π / (c * u)) : ℝ) : ℂ) := by
    rw [hM0, Complex.exp_neg]
    have hne : Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    push_cast
    field_simp
  have hdec : warpPhaseIntegralK kind K4 ε c L1 α L =
      (((π ^ 2 / 12) * Real.sqrt (π / (c * u)) : ℝ) : ℂ) +
        Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * ((Pl - M0) + Pρ + Pr) := by
    rw [hJ, hPsum, ← hM0e]; ring
  have hunit : ‖Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hre : (((π ^ 2 / 12) * Real.sqrt (π / (c * u)) : ℝ) : ℂ).re = (π ^ 2 / 12) * Real.sqrt (π / (c * u)) :=
    Complex.ofReal_re _
  have hRe : (π ^ 2 / 12) * Real.sqrt (π / (c * u)) - ‖(Pl - M0) + Pρ + Pr‖ ≤
      (warpPhaseIntegralK kind K4 ε c L1 α L).re := by
    rw [hdec, Complex.add_re, hre]
    have := Complex.abs_re_le_norm (Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * ((Pl - M0) + Pρ + Pr))
    rw [norm_mul, hunit, one_mul] at this
    linarith only [(abs_le.mp this).1]
  have hnorm : ‖(Pl - M0) + Pρ + Pr‖ ≤ ‖Pl - M0‖ + ‖Pρ‖ + ‖Pr‖ := by
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (Pl - M0) Pρ
    linarith only [this]
  -- the three bounds
  have hR1s : q / s ≤ iteratedDeriv 1 (farRK kind K4 ε c α) s := hw1
  have hEs := es_bound (s := s) (c := c) (q := q) (Ks := Ks) (KB := KB) (R1 := iteratedDeriv 1 (farRK kind K4 ε c α) s)
    hs0 hc0 hq hKs0 hKB0 hR1s
  rw [iteratedDeriv_one] at hPs hEs
  have hPρb : ‖Pρ‖ ≤ Real.sqrt (2 * π / (c * deriv (farRK kind K4 ε c α) s)) * ‖concreteEdgeAmpK kind K4 c L1 α s‖ +
      Cs * c ^ (-(3 / 2 : ℝ)) / s := hPs.trans (by linarith only [hEs])
  have hPlb : ‖Pl - M0‖ ≤ Cl * c ^ (-(8 / 5 : ℝ)) + (π ^ 2 / 6) * Real.sqrt π * (c * u) ^ (-(3 / 2 : ℝ)) := hPl
  have hPrb : ‖Pr‖ ≤ Cr * (c ^ 2)⁻¹ := hPr
  have hx1 : 0 ≤ c ^ (-(8 / 5 : ℝ)) := Real.rpow_nonneg hc0.le _
  have hx2 : 0 ≤ (c * u) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (mul_pos hc0 hu0).le _
  have hx3 : 0 ≤ (c ^ 2)⁻¹ := by positivity
  have hx4 : 0 ≤ c ^ (-(3 / 2 : ℝ)) / s := div_nonneg (Real.rpow_nonneg hc0.le _) hs0.le
  have hCl' : 0 ≤ (π ^ 2 / 6) * Real.sqrt π := by positivity
  have hsum : Cl * c ^ (-(8 / 5 : ℝ)) + (π ^ 2 / 6) * Real.sqrt π * (c * u) ^ (-(3 / 2 : ℝ)) +
      Real.sqrt (2 * π / (c * deriv (farRK kind K4 ε c α) s)) * ‖concreteEdgeAmpK kind K4 c L1 α s‖ +
      Cs * c ^ (-(3 / 2 : ℝ)) / s + Cr * (c ^ 2)⁻¹ ≤
      Real.sqrt (2 * π / (c * deriv (farRK kind K4 ε c α) s)) * ‖concreteEdgeAmpK kind K4 c L1 α s‖ +
        (Cl + (π ^ 2 / 6) * Real.sqrt π + Cr + Cs) *
          (c ^ (-(8 / 5 : ℝ)) + (c * u) ^ (-(3 / 2 : ℝ)) + (c ^ 2)⁻¹ + c ^ (-(3 / 2 : ℝ)) / s) := by
    have e : Cs * c ^ (-(3 / 2 : ℝ)) / s = Cs * (c ^ (-(3 / 2 : ℝ)) / s) := by ring
    rw [e]
    nlinarith only [mul_nonneg hCl0 hx2, mul_nonneg hCl0 hx3, mul_nonneg hCl0 hx4, mul_nonneg hCl' hx1,
      mul_nonneg hCl' hx3, mul_nonneg hCl' hx4, mul_nonneg hCr0 hx1, mul_nonneg hCr0 hx2, mul_nonneg hCr0 hx4,
      mul_nonneg hCs0 hx1, mul_nonneg hCs0 hx2, mul_nonneg hCs0 hx3]
  linarith only [hRe, hnorm, hPρb, hPlb, hPrb, hsum]

/-- info: 'FormalResearch.SignUncertainty.bCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bCore

end FormalResearch.SignUncertainty
