/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWg1EdgeBounds
public import FormalResearch.SignUncertainty.FctWg1CEAdmiss
public import FormalResearch.SignUncertainty.FctEJCE

/-!
# Edge amplitude of the CE `g_1` seed and its macroscopic bound (`fct:hg1-ce-mac`)

On the left edge, `mellinK0 c (iτ) ξ · ctWg1K .ce ε c (iτ) = e^{i c edgePhi} · ceAmp c τ · wg1YA (c^{1/3} τ)` with the
amplitude `ceAmp c τ = e^{-iθ_-(τ)} · e^{B_c(iτ)} ρ_CE(τ) q_c(1-iτ) A_*(τ)`, `q_c(z) = z^{1/2} (z + 1/c)^{-1/2}`
(`|q_c| ≤ 1` on `Re z > 0`).  It is `CuspAmplitude (π/8)` uniformly in `c ≥ 1`, so `fct_cusp_edge` gives the macroscopic
bound `|h_norm^{-h,g_1}(L)| ≤ C c^{-5/3} L^{-5/2}`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real ContDiff
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCuspEdge FormalResearch.Asymptotics

namespace FormalResearch.SignUncertainty

/-- `q_c(z) = z^{1/2} (z + 1/c)^{-1/2}`. -/
noncomputable def ceFac (c : ℝ) (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ) * (z + ((1 / c : ℝ) : ℂ)) ^ (-(1 / 2 : ℂ))

/-- The `θ`-free amplitude `M_c^{CE}(τ) = e^{B_c(iτ)} ρ_CE(τ) q_c(1-iτ) A_*(τ)`. -/
noncomputable def ceMc (c τ : ℝ) : ℂ :=
  Complex.exp (binetDiff c ((τ : ℂ) * Complex.I)) * rhoCEc τ * ceFac c (1 - (τ : ℂ) * Complex.I) * (uctAstar τ : ℂ)

/-- Left-edge amplitude of `ctWg1K .ce` (`ε = -1` phase). -/
noncomputable def ceAmp (c τ : ℝ) : ℂ := Complex.exp (-(Complex.I * (outerTheta (-1) τ : ℂ))) * ceMc c τ

lemma ceFac_differentiableOn {c : ℝ} (hc : 0 < c) : DifferentiableOn ℂ (ceFac c) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hzre : 0 < z.re := hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ => w ^ (1 / 2 : ℂ)) z := differentiableAt_id.cpow_const (Or.inl hzre)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (w + ((1 / c : ℝ) : ℂ)) ^ (-(1 / 2 : ℂ))) z :=
    (differentiableAt_id.add_const _).cpow_const (Or.inl (by
      have : 0 < 1 / c := by positivity
      simp only [id, Complex.add_re, Complex.ofReal_re]
      linarith))
  exact (h1.mul h2).differentiableWithinAt

lemma ceFac_norm_le {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) : ‖ceFac c z‖ ≤ 1 := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hc' : 0 < 1 / c := by positivity
  have hw0 : z + ((1 / c : ℝ) : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this; linarith
  have e1 : ‖z ^ (1 / 2 : ℂ)‖ = ‖z‖ ^ (1 / 2 : ℝ) := by rw [Complex.norm_cpow_of_ne_zero hz0]; simp
  have e2 : ‖(z + ((1 / c : ℝ) : ℂ)) ^ (-(1 / 2 : ℂ))‖ = ‖z + ((1 / c : ℝ) : ℂ)‖ ^ (-(1 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_of_ne_zero hw0]; simp
  have hnn : ‖z‖ ≤ ‖z + ((1 / c : ℝ) : ℂ)‖ := by
    have h2 : ‖z‖ ^ 2 ≤ ‖z + ((1 / c : ℝ) : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
      nlinarith [mul_pos hc' hz, mul_pos hc' hc']
    exact le_of_sq_le_sq h2 (norm_nonneg _)
  unfold ceFac
  rw [norm_mul, e1, e2, Real.rpow_neg (norm_nonneg _)]
  have hle : ‖z‖ ^ (1 / 2 : ℝ) ≤ ‖z + ((1 / c : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) hnn (by norm_num)
  have hpos : 0 < ‖z + ((1 / c : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hw0) _
  rw [← div_eq_mul_inv]
  exact (div_le_one hpos).mpr hle

lemma ceFac_right_bdd {c : ℝ} (hc : 0 < c) :
    ContDiff ℝ 3 (fun τ : ℝ => ceFac c (1 - (τ : ℂ) * Complex.I)) ∧
      ∀ j ≤ 3, ∀ τ : ℝ, ‖iteratedDeriv j (fun τ : ℝ => ceFac c (1 - (τ : ℂ) * Complex.I)) τ‖ ≤ 48 * 1 :=
  right_cauchy_bdd zero_le_one (ceFac_differentiableOn hc) fun z hz => ceFac_norm_le hc (by linarith)

lemma rhoCEc_cd_bdd : ∃ M : ℝ, 0 ≤ M ∧ ContDiff ℝ 3 rhoCEc ∧ ∀ j ≤ 3, ∀ τ : ℝ, ‖iteratedDeriv j rhoCEc τ‖ ≤ M := by
  obtain ⟨B0, hB0⟩ := rhoCE_iteratedDeriv_bdd 0
  obtain ⟨B1, hB1⟩ := rhoCE_iteratedDeriv_bdd 1
  obtain ⟨B2, hB2⟩ := rhoCE_iteratedDeriv_bdd 2
  obtain ⟨B3, hB3⟩ := rhoCE_iteratedDeriv_bdd 3
  refine ⟨|B0| + |B1| + |B2| + |B3|, by positivity,
    (Complex.ofRealCLM.contDiff.comp rhoCE_contDiff).of_le (WithTop.coe_le_coe.mpr le_top), fun j hj τ => ?_⟩
  have hid : ‖iteratedDeriv j rhoCEc τ‖ = |iteratedDeriv j rhoCE τ| := by
    unfold rhoCEc; rw [iteratedDeriv_ofReal_eq', Complex.norm_real, Real.norm_eq_abs]
  rw [hid]
  have a0 := le_abs_self B0; have a1 := le_abs_self B1; have a2 := le_abs_self B2; have a3 := le_abs_self B3
  have n0 := abs_nonneg B0; have n1 := abs_nonneg B1; have n2 := abs_nonneg B2; have n3 := abs_nonneg B3
  interval_cases j
  · linarith [hB0 τ]
  · linarith [hB1 τ]
  · linarith [hB2 τ]
  · linarith [hB3 τ]

lemma ceAmp_cuspAmplitude :
    ∃ C_A : ℝ, 0 ≤ C_A ∧ ∀ {c : ℝ}, 1 ≤ c → CuspAmplitude (Real.pi / 8) C_A (ceAmp c) := by
  obtain ⟨CAstar, hCA0, hAstar⟩ := uctAstar_cuspAmplitude
  obtain ⟨Mt, hMt0, htheta⟩ := outerTheta_exp_bdd
  obtain ⟨Mb, hMb0, hbinet⟩ := binet_exp_bdd
  obtain ⟨Mr, hMr0, hrcd, hrb⟩ := rhoCEc_cd_bdd
  refine ⟨8 * (8 * (8 * (8 * CAstar * Mt) * Mb) * Mr) * (48 * 1), by positivity, fun {c} hc => ?_⟩
  have hc0 : 0 < c := by linarith
  have hcd_t := htheta (Or.inr rfl)
  have hcb_c := hbinet c hc
  obtain ⟨hqcd, hqb⟩ := ceFac_right_bdd hc0
  have h1 := cuspAmplitude_mul_bdd hCA0 hMt0 hAstar hcd_t.1 hcd_t.2
  have h2 := cuspAmplitude_mul_bdd (by positivity) hMb0 h1 hcb_c.1 hcb_c.2
  have h3 := cuspAmplitude_mul_bdd (by positivity) hMr0 h2 hrcd hrb
  have h4 := cuspAmplitude_mul_bdd (by positivity) (by norm_num : (0 : ℝ) ≤ 48 * 1) h3 hqcd hqb
  have heq : (fun τ : ℝ => (uctAstar τ : ℂ) * Complex.exp (-(Complex.I * (outerTheta (-1) τ : ℂ))) *
      Complex.exp (binetDiff c ((τ : ℂ) * Complex.I)) * rhoCEc τ * ceFac c (1 - (τ : ℂ) * Complex.I)) = ceAmp c := by
    funext τ; unfold ceAmp ceMc; ring
  rwa [heq] at h4

/-- Edge identity: the CE `g_1` edge integrand is `e^{i c edgePhi} · ceAmp · Y_A`. -/
lemma ceAmp_edge_eq {ε c ξ : ℝ} (_hc : 0 < c) (hξ : 0 < ξ) (τ : ℝ) :
    mellinK0 c ((τ : ℂ) * Complex.I) ξ * ctWg1K .ce ε c ((τ : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((c * edgePhi (Real.log (Real.pi ^ 2 * ξ)) τ : ℝ) : ℂ)) *
        ceAmp c τ * wg1YA (c ^ (1 / 3 : ℝ) * τ) := by
  have hcore : (1 - Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ)) *
      (uctSeedZ (-1) (Complex.I * (τ : ℂ)) * Complex.exp (-outerHbar (Complex.I * (τ : ℂ)))) =
      Complex.exp (-(Complex.I * (outerTheta (-1) τ : ℂ))) * (1 - Complex.I * (τ : ℂ)) ^ (5 / 2 : ℂ) * (uctAstar τ : ℂ) := by
    by_cases hτ : τ = 0
    · subst hτ; exact seedZ_edge_core_zero
    · exact seedZ_edge_core_all (Or.inr rfl) hτ
  have hcomm : (τ : ℂ) * Complex.I = Complex.I * (τ : ℂ) := mul_comm _ _
  have hY : wg1YA (c ^ (1 / 3 : ℝ) * τ) = ctTg1 ((seedScale c : ℂ) * (Complex.I * (τ : ℂ))) := by
    unfold wg1YA seedScale; congr 1; push_cast; ring
  have hw : (1 - Complex.I * (τ : ℂ)) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
  have e5 : (1 - Complex.I * (τ : ℂ)) ^ (5 / 2 : ℂ) * ((1 - Complex.I * (τ : ℂ)) ^ (-2 : ℂ)) =
      (1 - Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) := by
    rw [← Complex.cpow_add _ _ hw]; norm_num
  have e2 : (((1 : ℝ) : ℂ) + (-Complex.I) * (τ : ℂ)) ^ (((-2 : ℝ)) : ℂ) = (1 - Complex.I * (τ : ℂ)) ^ (-2 : ℂ) := by
    push_cast; ring_nf
  have e3 : (((1 / c + 1 : ℝ) : ℂ) + (-Complex.I) * (τ : ℂ)) ^ (((-(1 / 2) : ℝ)) : ℂ) =
      ((1 - Complex.I * (τ : ℂ)) + ((1 / c : ℝ) : ℂ)) ^ (-(1 / 2 : ℂ)) := by
    push_cast; ring_nf
  have e0 : (0 : ℂ) + Complex.I * (τ : ℂ) = Complex.I * (τ : ℂ) := by ring
  rw [mellinK0_imag_outer c ξ τ hξ, ctWg1K_ce_eq, ceR_edge_eq, hY, e2, e3, e0, hcomm]
  unfold ceAmp ceMc ceFac outerK
  rw [show (1 - (τ : ℂ) * Complex.I) = 1 - Complex.I * (τ : ℂ) by ring, show -((1 / 2 : ℝ) : ℂ) = -(1 / 2 : ℂ) by push_cast; ring, hcomm]
  set Ph := Complex.exp (Complex.I * ((c * edgePhi (Real.log (Real.pi ^ 2 * ξ)) τ : ℝ) : ℂ))
  set Bc := Complex.exp (binetDiff c (Complex.I * (τ : ℂ)))
  linear_combination (Bc * Ph * ctTg1 ((seedScale c : ℂ) * (Complex.I * (τ : ℂ))) * rhoCEc τ *
    (1 - Complex.I * (τ : ℂ)) ^ (-2 : ℂ) * ((1 - Complex.I * (τ : ℂ)) + ((1 / c : ℝ) : ℂ)) ^ (-(1 / 2 : ℂ))) * hcore
    + (Complex.exp (-(Complex.I * (outerTheta (-1) τ : ℂ))) * (uctAstar τ : ℂ) * Bc * Ph * ctTg1 ((seedScale c : ℂ) * (Complex.I * (τ : ℂ))) * rhoCEc τ *
    ((1 - Complex.I * (τ : ℂ)) + ((1 / c : ℝ) : ℂ)) ^ (-(1 / 2 : ℂ))) * e5

lemma ctWg1K_ce_normDensity {ε c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    normDensity (ctWg1K .ce ε c) c ξ = (cuspEdgeJ c (Real.log (Real.pi ^ 2 * ξ)) (ceAmp c) wg1YA).re := by
  unfold normDensity cuspEdgeJ
  have hpt : (fun τ : ℝ => mellinK0 c ((τ : ℂ) * Complex.I) ξ * ctWg1K .ce ε c ((τ : ℂ) * Complex.I)) =
      fun τ : ℝ => Complex.exp (Complex.I * ((c * edgePhi (Real.log (Real.pi ^ 2 * ξ)) τ : ℝ) : ℂ)) *
        ceAmp c τ * wg1YA (c ^ (1 / 3 : ℝ) * τ) := funext (ceAmp_edge_eq hc hξ)
  rw [hpt, Complex.re_ofReal_mul]

/-- **`(fct:hg1-ce-mac)`**: `|h_norm^{-h,g_1}(L)| ≤ C` for all `L`, and `≤ C c^{-5/3} L^{-5/2}` for `L > 0`
(in particular for `L ≥ c^{-2/5}`). -/
theorem ctWg1K_ce_mac_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε c ξ : ℝ}, 1 ≤ c → 0 < ξ →
      |normDensity (ctWg1K .ce ε c) c ξ| ≤ C ∧
        (0 < Real.log (Real.pi ^ 2 * ξ) →
          |normDensity (ctWg1K .ce ε c) c ξ| ≤ C * c ^ (-(5 / 3 : ℝ)) * Real.log (Real.pi ^ 2 * ξ) ^ (-(5 / 2 : ℝ))) := by
  obtain ⟨CA, hCA0, hA⟩ := ceAmp_cuspAmplitude
  obtain ⟨CYA, hCYA0, hYA⟩ := wg1YA_cuspProfile
  obtain ⟨K, hK0, hcusp⟩ := fct_cusp_edge (α := 3 / 2) (η := Real.pi / 8) (C_A := CA) (C_Y := CYA)
    (by norm_num) (by norm_num) (by positivity) hCA0 hCYA0
  refine ⟨K, hK0, fun {ε c ξ} hc hξ => ?_⟩
  have hc0 : 0 < c := by linarith
  set L : ℝ := Real.log (Real.pi ^ 2 * ξ)
  have hnd : |normDensity (ctWg1K .ce ε c) c ξ| ≤ ‖cuspEdgeJ c L (ceAmp c) wg1YA‖ := by
    rw [ctWg1K_ce_normDensity hc0 hξ]; exact Complex.abs_re_le_norm _
  have hcJ := hcusp c hc (ceAmp c) wg1YA _ _ (hA hc) hYA
  refine ⟨hnd.trans (hcJ.1 L), fun hL => ?_⟩
  have h2 := hcJ.2 L hL.le
  have hc23 : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hle : (1 + c ^ (2 / 3 : ℝ) * L) ^ (-(3 / 2 : ℝ) - 1) ≤ (c ^ (2 / 3 : ℝ) * L) ^ (-(3 / 2 : ℝ) - 1) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hc23 hL) (by linarith) (by norm_num)
  have heq : (c ^ (2 / 3 : ℝ) * L) ^ (-(3 / 2 : ℝ) - 1) = c ^ (-(5 / 3 : ℝ)) * L ^ (-(5 / 2 : ℝ)) := by
    rw [Real.mul_rpow hc23.le hL.le, ← Real.rpow_mul hc0.le]; norm_num
  calc |normDensity (ctWg1K .ce ε c) c ξ| ≤ ‖cuspEdgeJ c L (ceAmp c) wg1YA‖ := hnd
    _ ≤ K * (1 + c ^ (2 / 3 : ℝ) * L) ^ (-(3 / 2 : ℝ) - 1) := h2
    _ ≤ K * (c ^ (-(5 / 3 : ℝ)) * L ^ (-(5 / 2 : ℝ))) := by rw [← heq]; exact mul_le_mul_of_nonneg_left hle hK0
    _ = K * c ^ (-(5 / 3 : ℝ)) * L ^ (-(5 / 2 : ℝ)) := by ring

/-- info: 'FormalResearch.SignUncertainty.ctWg1K_ce_mac_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctWg1K_ce_mac_bound

end FormalResearch.SignUncertainty
