/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpFarEndE
public import FormalResearch.SignUncertainty.FctWarpFarTail
public import FormalResearch.SignUncertainty.FctWarpFarArith
public import FormalResearch.SignUncertainty.FctWarpFarCusp
public import FormalResearch.SignUncertainty.FctWarpFarPhase
public import FormalResearch.SignUncertainty.FctWarpFarReduce
public import FormalResearch.SignUncertainty.FctWarpFarModelFourier
public import FormalResearch.SignUncertainty.FctPhysicalBudgetConcrete
public import FormalResearch.SignUncertainty.FctWarpZeroKSize
public import FormalResearch.SignUncertainty.FctKernelBandStar
public import FormalResearch.SignUncertainty.FctKernelCEBand

/-!
# Far band `fct:warp-asymp` (4): the phase integral `J_L`

For the zero pair `(L₁, α)` of `h : FctWarpSolveStmt K4`, `c ≥ c₀`, `L ≥ ¼ log c` and `u = L - θ₁^ε/c`:

`Re J_L ≥ (π²/12) √(π/(c u)) - C c^{-3/2} L⁻¹`,  `J_L = ∫₀^∞ e^{i(cΦ_L - π/4)} a dτ` (`warpPhaseIntegral`).

Proof: `cusp_halfline_estimate` against the model amplitude with the endpoint expansion `farEnd_pointwise`,
the phase `farPhase_bounds`, the amplitude symbol `warpEdgeAmp_symbol`, the tail `farTail`, and the exact
Fourier transform of the model `farModel_integral_close`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

open FormalResearch.SignUncertainty.FctCompD

/-- Continuity of the half-line phase `τ ↦ Φ̃(τ; L₁, α) + (L - L₁) τ` on `(0, ∞)`. -/
lemma farPhi_continuousOnK (kind : StripKernelChoice) {K4 ε c L1 α L : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτ_le : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose) :
    ContinuousOn (fun τ : ℝ => (concretePhiTildeK kind) K4 ε c τ (L1, α) + (L - L1) * τ) (Ioi 0) := by
  have h1 := (concretePhiLambda_contDiffOnK kind (lam := 1) (ε := ε) hK4 hc hτ_le).continuousOn
  have h2 : ContinuousOn (fun τ : ℝ => (τ, (L1, α))) (Ioi 0) := (continuous_id.prodMk continuous_const).continuousOn
  have h3 := h1.comp h2 (fun τ hτ => ⟨hτ, mem_univ _⟩)
  exact h3.add (continuous_const.mul continuous_id).continuousOn


set_option maxHeartbeats 1600000 in

/-- Continuity of the half-line phase `τ ↦ Φ̃(τ; L₁, α) + (L - L₁) τ` on `(0, ∞)`. -/
lemma farPhi_continuousOn {K4 ε c L1 α L : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτ_le : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose) :
    ContinuousOn (fun τ : ℝ => concretePhiTilde K4 ε c τ (L1, α) + (L - L1) * τ) (Ioi 0) :=
  farPhi_continuousOnK StripKernelChoice.star hK4 hc hτ_le

/-- **The far-band phase integral.** -/
theorem farCoreK (kind : StripKernelChoice) [KernelBandFacts kind] {K4 : ℝ} (hK4 : 1 ≤ K4) (h : (FctWarpSolveStmtK kind) K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 64 ≤ c₀ ∧ ∀ {ε c L : ℝ}, kindEps kind ε → c₀ ≤ c → 1 / 4 * Real.log c ≤ L →
      (π ^ 2 / 12) * Real.sqrt (π / (c * (L - ctTheta1 ε / c))) - C * (c ^ (-(3 / 2 : ℝ)) * L⁻¹) ≤
        ((warpPhaseIntegralK kind) K4 ε c ((fctWarpL1K kind) h ε c) ((fctWarpAlphaK kind) h ε c) L).re := by
  obtain ⟨Kφ, cφ, hKφ0, hcφ16, hφ⟩ := (farPhase_boundsK kind) 6
  obtain ⟨A, cA, hA0, hcA16, hAmp⟩ := (warpEdgeAmp_symbolK kind) 6
  obtain ⟨Ce, ce, hCe0, hce64, hpt⟩ := (farEnd_pointwiseK kind)
  obtain ⟨Ct, ct, hCt0, hct1, htail⟩ := (farTailK kind) hK4 h
  obtain ⟨Cs, hCs0, hcusp⟩ := cusp_halfline_estimate (K := Kφ) hKφ0
  obtain ⟨Cz, cz, hz⟩ := (fctWarpZeroK_of_solve kind) h
  obtain ⟨KL, cL, -, hL1b⟩ := (FctSym.physL1_leK kind) ((fctWarpT1K kind) h) ⟨Cz, cz, fun ε c hε hc => (hz ε c hε hc).1⟩
  obtain ⟨Kθ, hKθ⟩ := FctSym.ctTheta1_bound
  have hτD0 : 0 < (fct_comp_D_part1 kind).choose :=
    (fct_comp_D_part1 kind).choose_spec.1
  have hK40 : 0 < K4 := by linarith only [hK4]
  have ev : ∀ {p η : ℝ}, 0 < p → 0 < η → ∀ᶠ c : ℝ in atTop, c ^ (-p) ≤ η := fun {p η} hp hη => by
    obtain ⟨c₀, -, hc₀⟩ := FctSym.exists_rpow_neg_le hp hη
    exact eventually_atTop.mpr ⟨c₀, hc₀⟩
  have hSz : 0 < |Cz| + |KL| + 1 := by positivity
  have hev : ∀ᶠ c : ℝ in atTop, (cφ ≤ c ∧ cA ≤ c ∧ ce ≤ c ∧ ct ≤ c ∧ cz ≤ c ∧ cL ≤ c ∧ 64 ≤ c ∧
        Real.exp 48 ≤ c ∧ |Kθ| + 1 ≤ c) ∧
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose ∧
      c ^ (-(1 / 2 : ℝ)) ≤ 1 / K4 ∧ c ^ (-(1 / 6 : ℝ)) ≤ 1 / (|Cz| + |KL| + 1) ∧
      c ^ (-(3 / 10 : ℝ)) ≤ 1 / 2 := by
    refine ((((eventually_ge_atTop cφ).and (eventually_ge_atTop cA)).and
      ((eventually_ge_atTop ce).and (eventually_ge_atTop ct))).and
      (((eventually_ge_atTop cz).and (eventually_ge_atTop cL)).and
      ((eventually_ge_atTop 64).and ((eventually_ge_atTop (Real.exp 48)).and (eventually_ge_atTop (|Kθ| + 1)))))).and
      ((ev (p := 1 / 4) (by norm_num) hτD0).and ((ev (p := 1 / 2) (η := 1 / K4) (by norm_num) (by positivity)).and
        ((ev (p := 1 / 6) (η := 1 / (|Cz| + |KL| + 1)) (by norm_num) (by positivity)).and
          (ev (p := 3 / 10) (η := 1 / 2) (by norm_num) (by norm_num))))) |>.mono ?_
    rintro c ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8, h9⟩, h10, h11, h12, h13⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12, h13⟩
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hev
  -- the final constant
  set C : ℝ := (π ^ 2 / 3) * Real.sqrt π + (112 * Ce + Cs * (64 * A + 2)) + 8 * Ct * (Nat.factorial 32 : ℝ) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, max c₀ 64, hC0, le_max_right _ _, ?_⟩
  intro ε c L hε hc hL
  have hc' : c₀ ≤ c := (le_max_left _ _).trans hc
  obtain ⟨⟨F1, F2, F3, F4, F5, F6, F7, F8, F9⟩, hτD, F11, F12, F13⟩ := hc₀ c hc'
  have hc0 : 0 < c := by linarith only [F7]
  have hc1 : 1 ≤ c := by linarith only [F7]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτc2 : c ^ (-(1 / 2 : ℝ)) = τ₁ ^ 2 := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hK4τ : K4 * τ₁ ^ 2 ≤ 1 := by
    rw [← hτc2]
    calc K4 * c ^ (-(1 / 2 : ℝ)) ≤ K4 * (1 / K4) := mul_le_mul_of_nonneg_left F11 hK40.le
      _ = 1 := by field_simp
  set L1 := (fctWarpL1K kind) h ε c with hL1def
  set α := (fctWarpAlphaK kind) h ε c with hαdef
  -- sizes of the zero pair
  have hc23 : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 6 : ℝ)) := by
    rw [← Real.rpow_add hc0]; norm_num
  have hcq : 0 ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hc0.le _
  have hS : 0 < |Cz| + |KL| + 1 := hSz
  have hα1 : |α| ≤ c ^ (-(1 / 2 : ℝ)) := by
    have h1 := (hz ε c hε F5).2
    refine h1.trans ?_
    rw [hc23]
    have h2 : Cz * (c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 6 : ℝ))) ≤ |Cz| * (c ^ (-(1 / 2 : ℝ)) * (1 / (|Cz| + |KL| + 1))) :=
      mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left F12 hcq) (by positivity) (abs_nonneg _)
    refine h2.trans ?_
    have h3 : |Cz| * (1 / (|Cz| + |KL| + 1)) ≤ 1 := by
      rw [← div_eq_mul_one_div, div_le_one hS]; linarith only [abs_nonneg KL]
    nlinarith only [h3, hcq]
  have hαb : |α| ≤ τ₁ ^ 2 := by rw [← hτc2]; exact hα1
  have hα2 : |α| ≤ 2 * τ₁ ^ 2 := by nlinarith only [hαb, sq_nonneg τ₁]
  have hL1eq : L1 = physL1 ((fctWarpT1K kind) h) ε c := by
    unfold physL1
    rw [physL1_fctWarpT1K kind h hc0]
  have hL1sz : |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) := by
    have h1 := hL1b ε c hε F6
    rw [← hL1eq, hc23] at h1
    have h2 : KL * (c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 6 : ℝ))) ≤ |KL| * (c ^ (-(1 / 2 : ℝ)) * (1 / (|Cz| + |KL| + 1))) :=
      mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left F12 hcq) (by positivity) (abs_nonneg _)
    have h3 : |KL| * (1 / (|Cz| + |KL| + 1)) ≤ 1 := by
      rw [← div_eq_mul_one_div, div_le_one hS]; linarith only [abs_nonneg Cz]
    have h4 : |KL| * (c ^ (-(1 / 2 : ℝ)) * (1 / (|Cz| + |KL| + 1))) ≤ c ^ (-(1 / 2 : ℝ)) := by
      nlinarith only [h3, hcq]
    linarith only [h1, h2, h4, hcq]
  -- the frequency `u`
  have hL12 : 12 ≤ L := by
    have : (48 : ℝ) ≤ Real.log c := by
      calc (48 : ℝ) = Real.log (Real.exp 48) := (Real.log_exp 48).symm
        _ ≤ Real.log c := Real.log_le_log (Real.exp_pos _) F8
    linarith only [hL, this]
  have hθ : |ctTheta1 ε / c| ≤ 1 := by
    rw [abs_div, abs_of_pos hc0, div_le_one hc0]
    exact (hKθ ε).trans (le_abs_self _) |>.trans (by linarith only [F9])
  set u : ℝ := L - ctTheta1 ε / c with hudef
  have huL : L / 2 ≤ u := by linarith only [(abs_le.mp hθ).2, hL12]
  have huL2 : u ≤ 2 * L := by linarith only [(abs_le.mp hθ).1, hL12]
  have hu1 : 1 ≤ u := by linarith only [huL, hL12]
  have hu0 : 0 < u := by linarith only [hu1]
  have hz0 : 0 < c * u := mul_pos hc0 hu0
  have hz1 : 1 ≤ c * u := by nlinarith only [hc1, hu1]
  set r : ℝ := (c * u) ^ (-(4 / 5 : ℝ)) with hrdef
  have hr0 : 0 < r := Real.rpow_pos_of_pos hz0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz1 (by norm_num)
  have h2r : 2 * r ≤ c ^ (-(1 / 2 : ℝ)) := by
    have h1 : r ≤ c ^ (-(4 / 5 : ℝ)) := by
      rw [hrdef, Real.mul_rpow hc0.le hu0.le]
      have : u ^ (-(4 / 5 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
      calc c ^ (-(4 / 5 : ℝ)) * u ^ (-(4 / 5 : ℝ)) ≤ c ^ (-(4 / 5 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hc0.le _)
        _ = _ := mul_one _
    have h2 : c ^ (-(4 / 5 : ℝ)) = c ^ (-(1 / 2 : ℝ)) * c ^ (-(3 / 10 : ℝ)) := by
      rw [← Real.rpow_add hc0]; norm_num
    rw [h2] at h1
    nlinarith only [h1, F13, hcq]
  set T : ℝ := Real.exp (L / 4) with hTdef
  have hT1 : 1 ≤ T := Real.one_le_exp (by linarith only [hL12])
  -- the ingredients of the cusp estimate
  obtain ⟨hΦcd, hΦeq, hΦlb, hΦbd⟩ := hφ (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) (L := L) hK4 (kindEps_disj kind hε) F1 hτD hK4τ hα2 hL12
  obtain ⟨haCd, haBd⟩ := hAmp (K4 := K4) (c := c) (L1 := L1) (α := α) hK4 F2 hτD hK4τ hL1sz hα2
  have hΦc := farPhi_continuousOnK kind (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) (L := L) hK4 hc0 hτD
  have hend : ∀ τ : ℝ, 0 < τ → τ ≤ 2 * r →
      ‖(concreteEdgeAmpK kind) K4 c L1 α τ *
            Complex.exp (Complex.I * ((c * ((concretePhiTildeK kind) K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) -
          farModelAmp τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ))‖ ≤
        τ ^ (-(1 / 2 : ℝ)) * (Ce * (c * (2 * r) ^ 3 + (2 * r) ^ 2 + 2 * r / c)) := by
    intro τ hτ hτr
    refine (hpt hK4 (kindEps_disj kind hε) F3 hτD hK4τ hL1sz hαb τ hτ (hτr.trans h2r)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hτ.le _)
    apply mul_le_mul_of_nonneg_left _ hCe0
    have : τ ^ 3 ≤ (2 * r) ^ 3 := pow_le_pow_left₀ hτ.le hτr 3
    have : τ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hτ.le hτr 2
    have : τ / c ≤ 2 * r / c := div_le_div_of_nonneg_right hτr hc0.le
    have : c * τ ^ 3 ≤ c * (2 * r) ^ 3 := mul_le_mul_of_nonneg_left (by assumption) hc0.le
    linarith
  have htl : ∫ τ in Ioi T, ‖(concreteEdgeAmpK kind) K4 c L1 α τ‖ ≤ Ct * Real.exp (-T) := htail hε F4 T hT1
  have hLpos : 0 < L := by linarith only [hL12]
  have hcus := hcusp (c := c) (u := u) (u' := L) (r := r) (T := T) (A := A)
    (Ke := Ce * (c * (2 * r) ^ 3 + (2 * r) ^ 2 + 2 * r / c)) (Et := Ct * Real.exp (-T))
    (a := (concreteEdgeAmpK kind) K4 c L1 α)
    (Φ := fun τ => (concretePhiTildeK kind) K4 ε c τ (L1, α) + (L - L1) * τ) (Φh := (farPhatK kind) K4 ε c L1 α L T)
    hc0 hu0 hLpos hr0 hr1 (by positivity) hA0 (by positivity) haCd haBd hΦc
    (hΦcd.mono fun τ hτ => (abs_pos.mp (hr0.trans hτ)))
    (fun τ hτ => by
      have := hΦlb τ (abs_pos.mp (hr0.trans hτ))
      linarith only [this])
    (fun k hk1 hk6 τ hτ => hΦbd k hk1 hk6 τ (abs_pos.mp (hr0.trans hτ)))
    (fun t ht htT => hΦeq t ht htT) hend htl
  have hbound1 := farArith (c := c) (u := u) (L := L) (Ce := Ce) (Cs := Cs) (A := A) hc1 hu1
    (by linarith only [hL12]) huL huL2 hCe0 hCs0 hA0
  rw [← hrdef] at hbound1
  have hbound2 := farTailArith hc1 (by linarith only [hL12]) hL
  -- the model integral
  have hMod := farModel_integral_close (y := c * u) hz0
  have hN : ∫ τ in Ioi (0 : ℝ), farModelAmp τ * Complex.exp (Complex.I * ((c * (u * τ) : ℝ) : ℂ)) =
      ∫ τ in Ioi (0 : ℝ), farModelAmp τ * Complex.exp (Complex.I * (((c * u) * τ : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [mul_assoc]
  rw [hN] at hcus
  -- the phase integral as `e^{-iπ/4}` times the oscillatory integral
  set P : ℂ := ∫ τ in Ioi (0 : ℝ), (concreteEdgeAmpK kind) K4 c L1 α τ *
    Complex.exp (Complex.I * ((c * ((concretePhiTildeK kind) K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) with hP
  set N : ℂ := ∫ τ in Ioi (0 : ℝ), farModelAmp τ * Complex.exp (Complex.I * (((c * u) * τ : ℝ) : ℂ)) with hNdef
  have hJ : (warpPhaseIntegralK kind) K4 ε c L1 α L = Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * P := by
    unfold warpPhaseIntegralK
    rw [hP, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [show Complex.exp (Complex.I * ((c * ((concretePhiTildeK kind) K4 ε c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((c * ((concretePhiTildeK kind) K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  set M0 : ℂ := ((π ^ 2 / 12 : ℝ) : ℂ) * (Complex.exp (Complex.I * (π / 4 : ℝ)) * (Real.sqrt (π / (c * u)) : ℂ)) with hM0
  have hM0e : Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * M0 = (((π ^ 2 / 12) * Real.sqrt (π / (c * u)) : ℝ) : ℂ) := by
    rw [hM0, Complex.exp_neg]
    have hne : Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    push_cast
    field_simp
  have hdec : (warpPhaseIntegralK kind) K4 ε c L1 α L =
      (((π ^ 2 / 12) * Real.sqrt (π / (c * u)) : ℝ) : ℂ) +
        Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * ((N - M0) + (P - N)) := by
    rw [hJ, ← hM0e]; ring
  have hunit : ‖Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hre : (((π ^ 2 / 12) * Real.sqrt (π / (c * u)) : ℝ) : ℂ).re = (π ^ 2 / 12) * Real.sqrt (π / (c * u)) :=
    Complex.ofReal_re _
  have hRe : (π ^ 2 / 12) * Real.sqrt (π / (c * u)) - ‖(N - M0) + (P - N)‖ ≤
      ((warpPhaseIntegralK kind) K4 ε c L1 α L).re := by
    rw [hdec, Complex.add_re, hre]
    have := Complex.abs_re_le_norm (Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) * ((N - M0) + (P - N)))
    rw [norm_mul, hunit, one_mul] at this
    linarith only [(abs_le.mp this).1]
  -- the error budget
  have hLu_aux : L / 2 ≤ u := huL
  have hu_inv : u⁻¹ ≤ 2 * L⁻¹ := by
    rw [inv_eq_one_div, div_le_iff₀ hu0]
    have : L⁻¹ * L = 1 := inv_mul_cancel₀ hLpos.ne'
    nlinarith only [inv_pos.mpr hLpos, this, hu0, hLu_aux]
  have hy32 : (c * u) ^ (-(3 / 2 : ℝ)) ≤ c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹) := by
    rw [Real.mul_rpow hc0.le hu0.le]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hc0.le _)
    calc u ^ (-(3 / 2 : ℝ)) ≤ u ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
      _ = u⁻¹ := Real.rpow_neg_one u
      _ ≤ 2 * L⁻¹ := hu_inv
  have hδ : ‖N - M0‖ ≤ (π ^ 2 / 3) * Real.sqrt π * (c ^ (-(3 / 2 : ℝ)) * L⁻¹) := by
    refine hMod.trans ?_
    calc (π ^ 2 / 6) * Real.sqrt π * (c * u) ^ (-(3 / 2 : ℝ)) ≤
          (π ^ 2 / 6) * Real.sqrt π * (c ^ (-(3 / 2 : ℝ)) * (2 * L⁻¹)) :=
          mul_le_mul_of_nonneg_left hy32 (by positivity)
      _ = (π ^ 2 / 3) * Real.sqrt π * (c ^ (-(3 / 2 : ℝ)) * L⁻¹) := by ring
  have hΔ : ‖P - N‖ ≤ ((112 * Ce + Cs * (64 * A + 2)) + 8 * Ct * (Nat.factorial 32 : ℝ)) *
      (c ^ (-(3 / 2 : ℝ)) * L⁻¹) := by
    refine hcus.trans ?_
    have h3 : 2 * (Ct * Real.exp (-T)) ≤ 8 * Ct * (Nat.factorial 32 : ℝ) * (c ^ (-(3 / 2 : ℝ)) * L⁻¹) := by
      have := mul_le_mul_of_nonneg_left hbound2 hCt0
      nlinarith only [this]
    nlinarith only [hbound1, h3]
  have hsum : ‖(N - M0) + (P - N)‖ ≤ C * (c ^ (-(3 / 2 : ℝ)) * L⁻¹) := by
    refine (norm_add_le _ _).trans ?_
    rw [hC]; nlinarith only [hδ, hΔ]
  have hfinal : (π ^ 2 / 12) * Real.sqrt (π / (c * u)) - C * (c ^ (-(3 / 2 : ℝ)) * L⁻¹) ≤
      ((warpPhaseIntegralK kind) K4 ε c L1 α L).re := by linarith only [hRe, hsum]
  exact hfinal



/-- **The far-band phase integral.** -/
theorem farCore {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmt K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 64 ≤ c₀ ∧ ∀ {ε c L : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c → 1 / 4 * Real.log c ≤ L →
      (π ^ 2 / 12) * Real.sqrt (π / (c * (L - ctTheta1 ε / c))) - C * (c ^ (-(3 / 2 : ℝ)) * L⁻¹) ≤
        (warpPhaseIntegral K4 ε c (fctWarpL1 h ε c) (fctWarpAlpha h ε c) L).re :=
  farCoreK StripKernelChoice.star hK4 h


/-- info: 'FormalResearch.SignUncertainty.farCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farCore
end FormalResearch.SignUncertainty
