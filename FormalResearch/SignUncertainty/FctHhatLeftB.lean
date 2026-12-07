/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacBLeft
public import FormalResearch.SignUncertainty.FctHhatLeftEst
public import FormalResearch.SignUncertainty.FctHhatFExp
public import FormalResearch.SignUncertainty.FctHhatMacFamily

/-!
# `ĥ` macroscopic band, regime B: the left piece (`fct:hhat-mac`)

`hhatLeftB`: for `u = L - θ₁⁻/c ≥ q/8` (the large-`u` regime `L ≥ R̃(s_a)`) the *real part* of the left piece
`∫₀^∞ ρL(τ) e^{i(cΦ_L - π/4)} hhatMacAmp dτ` equals `√π (cu)^{-1/2} e^{-u}` up to `C (c^{-8/5} + c^{-2} (1+u)^6)`.  It is the amplitude- and
model-generic `leftPiece_gen` (`FctWarpMacBLeft`) with the amplitude `e^{-iπ/4} hhatMacAmp` and the cut endpoint model `hhatModelAmp` at the
scale `ρ = c^{-1/2}` (so that `c ρ³ ≤ 1` and the symbol constant of `hhatModelAmp_symbol` is uniform), followed by the exact half-line transform
of the model (`hhatModel_halfline`, `hhatLim_zero`, `hhatLim_bound`): the leading moment is exactly `2√π (cu)^{-1/2} e^{-u}`, and the moments of
orders `2, 3, 6` are `O(c^{-2}(1+u)^6)`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctEdgeIbp

namespace FormalResearch.SignUncertainty

/-- The second-order data of the edge trace `Φ̂_c(1 - iτ) = 1 + b_F τ² + O(τ³)` with constant `M`. -/
def HhatBFSpec {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (M c bF : ℝ) : Prop :=
  |bF| ≤ M ∧ ∀ τ : ℝ, |τ| ≤ 1 →
    ‖fctPhiHatAtK .ce K4 (-1) c (fctWarpL1K .ce h (-1) c) (fctWarpAlphaK .ce h (-1) c) (1 - (τ : ℂ) * Complex.I) -
        (1 + ((bF * τ ^ 2 : ℝ) : ℂ))‖ ≤ M * |τ| ^ 3

open Classical in
/-- A chosen coefficient `b_F` (`0` when none exists). -/
noncomputable def hhatBF {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) (M c : ℝ) : ℝ :=
  if H : ∃ bF, HhatBFSpec h M c bF then H.choose else 0

lemma hhatBF_spec {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) {M c : ℝ} (H : ∃ bF, HhatBFSpec h M c bF) :
    HhatBFSpec h M c (hhatBF h M c) := by
  unfold hhatBF; rw [dite_eq_left H]; exact H.choose_spec

lemma hhatBF_abs_le {K4 : ℝ} (h : FctWarpSolveStmtK .ce K4) {M c : ℝ} (hM : 0 ≤ M) : |hhatBF h M c| ≤ M := by
  unfold hhatBF
  by_cases H : ∃ bF, HhatBFSpec h M c bF
  · rw [dite_eq_left H]; exact H.choose_spec.1
  · rw [dite_eq_right H]; simpa using hM

/-- Facts about `r = c^{-1/2}`. -/
lemma hhat_rho_facts {c : ℝ} (hc : 16 ≤ c) :
    0 < c ^ (-(1 / 2 : ℝ)) ∧ (c ^ (-(1 / 2 : ℝ))) ^ 2 = c⁻¹ ∧ c ^ (-(1 / 2 : ℝ)) ≤ 1 / 4 ∧
      c * (c ^ (-(1 / 2 : ℝ))) ^ 3 ≤ 1 ∧ c ^ (-(1 / 2 : ℝ)) ≤ c ^ (-(2 / 5 : ℝ)) := by
  have hc0 : 0 < c := by linarith only [hc]
  have hr0 : 0 < c ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hr2 : (c ^ (-(1 / 2 : ℝ))) ^ 2 = c⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, show (-(1 / 2 : ℝ) * ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have hr4 : c ^ (-(1 / 2 : ℝ)) ≤ 1 / 4 := by
    have h1 : c⁻¹ ≤ 1 / 16 := by
      rw [inv_le_comm₀ hc0 (by norm_num)]; linarith only [hc]
    nlinarith only [hr2, h1, hr0]
  refine ⟨hr0, hr2, hr4, ?_, Real.rpow_le_rpow_of_exponent_le (by linarith only [hc]) (by norm_num)⟩
  have : c * (c ^ (-(1 / 2 : ℝ))) ^ 3 = c ^ (-(1 / 2 : ℝ)) := by
    rw [pow_succ, hr2]; field_simp
  rw [this]; linarith only [hr4]

/-- **Moment bound for large `u`**: `‖L_k(c⁻¹, cu)‖ ≤ B_k (1+8/q)^6 c^{-k} (1+u)^6` for `k ≤ 6`, `u ≥ q/8`, `c ≥ 1`. -/
lemma hhatLim_le_gen {c u q : ℝ} (hc : 1 ≤ c) (hq : 0 < q) (hu : q / 8 ≤ u) (hcq : 1 ≤ c * (q / 8)) {k : ℕ} (hk : k ≤ 6) :
    ‖hhatLim k (1 / c) (c * u)‖ ≤ hhatB k * ((1 + 8 / q) ^ 6 * ((c⁻¹) ^ k * (1 + u) ^ 6)) := by
  have hc0 : 0 < c := by linarith only [hc]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hy : 0 < c * u := by positivity
  have hy1 : 1 ≤ c * u := by nlinarith only [hcq, hu, hc0]
  refine (hhatLim_bound (one_div_pos.mpr hc0) hy k).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (hhatB_nonneg k)
  unfold hhatW
  have e1 : (1 + c * u * (1 / c)) = 1 + u := by field_simp
  rw [e1]
  have h1 : (c * u) ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)
  have h2 : ((c * u) ^ k)⁻¹ ≤ (1 + 8 / q) ^ 6 * (c⁻¹) ^ k := by
    rw [mul_pow, mul_inv, ← inv_pow, ← inv_pow]
    have hu1 : u⁻¹ ≤ 8 / q := by
      rw [inv_le_comm₀ hu0 (by positivity)]; rw [inv_div]; exact hu
    have h18 : (1 : ℝ) ≤ 1 + 8 / q := by
      have : 0 < 8 / q := by positivity
      linarith only [this]
    have hQ : (u⁻¹) ^ k ≤ (1 + 8 / q) ^ 6 := by
      calc (u⁻¹) ^ k ≤ (8 / q) ^ k := pow_le_pow_left₀ (inv_nonneg.mpr hu0.le) hu1 k
        _ ≤ (1 + 8 / q) ^ k := pow_le_pow_left₀ (by positivity) (by linarith only) k
        _ ≤ (1 + 8 / q) ^ 6 := pow_le_pow_right₀ h18 hk
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hQ (by positivity)
  have h3 : (1 + u) ^ k ≤ (1 + u) ^ 6 := pow_le_pow_right₀ (by linarith only [hu0]) hk
  have hp : 0 ≤ (c * u) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hy.le _
  have hi : 0 ≤ ((c * u) ^ k)⁻¹ := by positivity
  calc (c * u) ^ (-(1 / 2 : ℝ)) * ((c * u) ^ k)⁻¹ * (1 + u) ^ k
      ≤ 1 * ((1 + 8 / q) ^ 6 * (c⁻¹) ^ k) * (1 + u) ^ 6 := by
        refine mul_le_mul (mul_le_mul h1 h2 hi zero_le_one) h3 (by positivity) (by positivity)
    _ = (1 + 8 / q) ^ 6 * ((c⁻¹) ^ k * (1 + u) ^ 6) := by ring

/-- The cut error of the half-line transform at scale `c^{-1/2}` is `O(c^{-2})` for `u ≥ q/8`. -/
lemma hhat_cut_err_le {c u q : ℝ} (hc : 16 ≤ c) (hq : 0 < q) (hu : q / 8 ≤ u) :
    (((c * u) ^ 81)⁻¹ * (c ^ (-(1 / 2 : ℝ))) ^ (1 / 2 - ((81 : ℕ) : ℝ))) * (1 + c ^ 2) ≤ 2 * (8 / q) ^ 81 * c ^ (-(2 : ℝ)) := by
  have hc0 : 0 < c := by linarith only [hc]
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  obtain ⟨hr0, hr2, hr4, _, _⟩ := hhat_rho_facts hc
  set r : ℝ := c ^ (-(1 / 2 : ℝ)) with hr
  have hr1 : r ≤ 1 := by linarith only [hr4]
  have hrc : 1 ≤ r * c := by
    have h1 : (r * c) ^ 2 = c := by rw [mul_pow, hr2]; field_simp
    have : 0 < r * c := by positivity
    nlinarith only [h1, this, hc]
  have hrp : r ^ (1 / 2 - ((81 : ℕ) : ℝ)) ≤ c ^ 41 := by
    rw [Real.rpow_sub hr0, Real.rpow_natCast]
    have h1 : r ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by norm_num)
    have h81 : r ^ 81 = r * (c⁻¹) ^ 40 := by
      rw [show (81 : ℕ) = 1 + 2 * 40 by norm_num, pow_add, pow_mul, hr2]; ring
    rw [h81, div_le_iff₀ (by positivity)]
    have : c ^ 41 * (r * (c⁻¹) ^ 40) = r * c := by
      rw [inv_pow]; field_simp
    rw [this]; linarith only [h1, hrc]
  have hu1 : u⁻¹ ≤ 8 / q := by
    rw [inv_le_comm₀ hu0 (by positivity)]; rw [inv_div]; exact hu
  have hpq : (u⁻¹) ^ 81 ≤ (8 / q) ^ 81 := pow_le_pow_left₀ (inv_nonneg.mpr hu0.le) hu1 81
  have hyp : ((c * u) ^ 81)⁻¹ ≤ (8 / q) ^ 81 * (c⁻¹) ^ 81 := by
    have e : ((c * u) ^ 81)⁻¹ = (c⁻¹) ^ 81 * (u⁻¹) ^ 81 := by rw [mul_pow, mul_inv, inv_pow, inv_pow]
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right hpq (pow_nonneg (inv_nonneg.mpr hc0.le) 81)
  have hrnn : 0 ≤ r ^ (1 / 2 - ((81 : ℕ) : ℝ)) := Real.rpow_nonneg hr0.le _
  have h1c : 1 + c ^ 2 ≤ 2 * c ^ 2 := by nlinarith only [hc]
  have hcn : c ^ (-(2 : ℝ)) = (c ^ 2)⁻¹ := by
    rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hx0 : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  have hx1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hc])
  have hxx : (c⁻¹) ^ 81 * c ^ 41 * c ^ 2 ≤ (c⁻¹) ^ 2 := by
    have e : (c⁻¹) ^ 81 * c ^ 41 * c ^ 2 = (c⁻¹) ^ 38 := by
      rw [inv_pow]; field_simp
    rw [e]; exact pow_le_pow_of_le_one hx0 hx1 (by norm_num)
  have hQ0 : 0 ≤ (8 / q) ^ 81 := by positivity
  generalize (8 / q) = Q at hyp hQ0 ⊢
  calc ((c * u) ^ 81)⁻¹ * r ^ (1 / 2 - ((81 : ℕ) : ℝ)) * (1 + c ^ 2)
      ≤ (Q ^ 81 * (c⁻¹) ^ 81) * c ^ 41 * (2 * c ^ 2) :=
        mul_le_mul (mul_le_mul hyp hrp hrnn (by positivity)) h1c (by positivity) (by positivity)
    _ = 2 * Q ^ 81 * ((c⁻¹) ^ 81 * c ^ 41 * c ^ 2) := by ring
    _ ≤ 2 * Q ^ 81 * (c⁻¹) ^ 2 := mul_le_mul_of_nonneg_left hxx (by positivity)
    _ = 2 * Q ^ 81 * c ^ (-(2 : ℝ)) := by rw [hcn, inv_pow]

set_option maxHeartbeats 3200000 in
/-- **The sharp `ĥ` left piece in regime B** (`n = 7` IBPs): gives `C (c^{-9/5} + c^{-2} (1+u)^6)`. -/
theorem hhatLeftB_sharp {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) {τa q D w κ : ℝ} {Kρ : ℕ → ℝ}
    (hτa : 0 < τa) (hq : 0 < q) (hD : 0 ≤ D) (hw : 0 < w) (hw8 : w ≤ 1 / 8) (hκ : κ ≤ 1 / 8) (hKρ : ∀ j, 0 ≤ Kρ j) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 64 ≤ c₀ ∧ ∀ {c α L L1 s : ℝ} {ρ : ℝ → ℝ}, Zp .ce K4 (-1) c α → c₀ ≤ c → hhatAdm h K4 c L1 α →
      |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) → τa ≤ s → ContDiff ℝ ∞ ρ → (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) →
      (∀ τ, |τ - s| ≤ w * s → ρ τ = 1) → (∀ τ, κ * s < |τ - s| → ρ τ = 0) →
      (∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) →
      (∀ t : ℝ, 0 < t → t ≤ s → q * (s - t) / s / 4 ≤ L - farRK .ce K4 (-1) c α t) → q / 4 ≤ L →
      (∀ t : ℝ, 0 < t → t ≤ s → |farRK .ce K4 (-1) c α t| ≤ Real.log (1 + π * s / 2) + D) →
      q / 8 ≤ L - ctTheta1 (-1) / c ∧
      |(∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
              hhatMacAmp K4 c L1 α τ)).re -
          Real.sqrt π * ((c * (L - ctTheta1 (-1) / c)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(L - ctTheta1 (-1) / c)))| ≤
        C * (c ^ (-(9 / 5 : ℝ)) + c ^ (-(2 : ℝ)) * (1 + (L - ctTheta1 (-1) / c)) ^ 6) := by
  obtain ⟨M, cF, hM0, hcF1, hFexp⟩ := hhatF_second_order hK4 h
  obtain ⟨Cp, c0p, hCp0, hc0p, hpt0⟩ := hhatEnd_pointwise hM0
  obtain ⟨A7, hA70, hsym⟩ := hhatModelAmp_symbol 7
  obtain ⟨Ch, hCh0, hhalf⟩ := hhatModel_halfline
  obtain ⟨Aa, ca, hAa0, hca16, hAmpF⟩ := hhatEdgeAmpFamily hK4 h 7
  set E : ℂ := Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) with hE
  have hunit : ‖E‖ = 1 := by rw [hE, Complex.norm_exp]; simp
  -- the amplitude family
  have hamp : EdgeAmpFamily .ce 7 (hhatAdm h) (fun K4' c L1 α τ => E * hhatMacAmp K4' c L1 α τ) := by
    refine ⟨Aa, ca, hAa0, hca16, fun {K4' c L1 α} hadm h1 h2 h3 h4 h5 h6 => ?_⟩
    obtain ⟨hcd, hbd⟩ := hAmpF hadm h1 h2 h3 h4 h5 h6
    refine ⟨contDiffOn_const.mul hcd, fun k hk τ hτ => ?_⟩
    have hcd' : ContDiffAt ℝ k (hhatMacAmp K4' c L1 α) τ :=
      (hcd.contDiffAt (isOpen_Ioi.mem_nhds hτ)).of_le (by exact_mod_cast hk)
    rw [iteratedDeriv_const_mul_field E (hhatMacAmp K4' c L1 α), norm_mul, hunit, one_mul]
    exact hbd k hk τ hτ
  -- the model
  set Gm : ℝ → ℝ → ℝ → ℝ → ℝ → ℂ := fun _ c _ _ => hhatModelAmp c (hhatBF h M c + hhatBS) (c ^ (-(1 / 2 : ℝ))) with hGm
  set AG : ℝ := A7 * (1 + M + |hhatBS|) with hAG
  have hAG0 : 0 ≤ AG := by rw [hAG]; positivity
  have hbb : ∀ c : ℝ, 1 + |hhatBF h M c + hhatBS| ≤ 1 + M + |hhatBS| := fun c => by
    have h1 := abs_add_le (hhatBF h M c) hhatBS
    have h2 := hhatBF_abs_le h (c := c) hM0
    linarith only [h1, h2]
  have hGsym : ∃ cG : ℝ, ∀ {K4' c L1 α : ℝ}, hhatAdm h K4' c L1 α → cG ≤ c →
      ContDiffOn ℝ (7 : ℕ) (Gm K4' c L1 α) (Ioi 0) ∧
      ∀ k ≤ 7, ∀ τ : ℝ, 0 < τ → ‖iteratedDeriv k (Gm K4' c L1 α) τ‖ ≤
        AG * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by
    refine ⟨16, fun {K4' c L1 α} _ hc => ?_⟩
    obtain ⟨hr0, _, hr4, hcr, _⟩ := hhat_rho_facts hc
    have hc0 : 0 < c := by linarith only [hc]
    have hs := hsym (c := c) (b := hhatBF h M c + hhatBS) hc0 hr0 (by linarith only [hr4]) hcr
    refine ⟨hs.1, fun k hk τ hτ => (hs.2 k hk τ hτ).trans ?_⟩
    have hE0 : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ.ne').le _
    have hP : 0 ≤ τ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hτ.le _
    have hQ : 0 ≤ (1 + τ) ^ (-2 : ℤ) := zpow_nonneg (by linarith) _
    have e1 : A7 * (1 + |hhatBF h M c + hhatBS|) ≤ AG := by
      rw [hAG]; exact mul_le_mul_of_nonneg_left (hbb c) hA70
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e1 hE0) hP) hQ
  -- the endpoint expansion
  have hpt : ∃ Ce ce : ℝ, 0 ≤ Ce ∧ 64 ≤ ce ∧ ∀ {ε c L1 α L : ℝ}, hhatAdm h K4 c L1 α → ε = -1 → ce ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 .ce).choose → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → ∀ τ : ℝ, 0 < τ → τ ≤ c ^ (-(1 / 2 : ℝ)) →
        ‖E * hhatMacAmp K4 c L1 α τ *
              Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 ε c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) -
            Gm K4 c L1 α τ * Complex.exp (Complex.I * ((c * ((L - ctTheta1 ε / c) * τ) : ℝ) : ℂ))‖ ≤
          τ ^ (-(1 / 2 : ℝ)) * (Ce * (c * τ ^ 3 + τ ^ 2 + τ / c)) := by
    refine ⟨Cp * (K4 + 2), max (max 64 c0p) cF, by positivity, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
    intro ε c L1 α L hadm hε hc hτD hK4τ hL1 hα τ hτ0 hτr
    subst hε
    simp only [max_le_iff] at hc
    obtain ⟨⟨hc64, hcp⟩, hcF⟩ := hc
    have hc16 : 16 ≤ c := by linarith only [hc64]
    obtain ⟨hr0, hr2, hr4, hcr, hr25⟩ := hhat_rho_facts hc16
    have hc0 : 0 < c := by linarith only [hc16]
    have hc1 : 1 ≤ c := by linarith only [hc16]
    have hτc : τ ≤ c ^ (-(2 / 5 : ℝ)) := hτr.trans hr25
    have hτ1 : τ ≤ 1 := hτr.trans (by linarith only [hr4])
    obtain ⟨bF, hbF1, hbF2⟩ := hFexp hcF
    have hspec := hhatBF_spec h ⟨bF, hbF1, hbF2⟩
    obtain ⟨-, hL1eq, hαeq⟩ := hadm
    have hF : ∀ τ : ℝ, 0 < τ → τ ≤ c ^ (-(2 / 5 : ℝ)) →
        ‖fctPhiHatAtK .ce K4 (-1) c L1 α (1 - (τ : ℂ) * Complex.I) - (1 + ((hhatBF h M c * τ ^ 2 : ℝ) : ℂ))‖ ≤ M * τ ^ 3 := by
      intro τ hτ0 hτc
      have := hspec.2 τ (by rw [abs_of_pos hτ0]; exact hτc.trans (Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)))
      rw [abs_of_pos hτ0] at this
      rw [hL1eq, hαeq]
      exact this
    have hpw := hpt0 hK4 hcp hτD hK4τ hα (hhatBF_abs_le h hM0) τ hτ0 hτc (hF τ hτ0 hτc) (L := L)
    have hψ : hhatPsi0 (τ / c ^ (-(1 / 2 : ℝ))) = 1 := by
      apply hhatPsi0_one
      rw [abs_of_pos (by positivity), div_le_one hr0]
      exact hτr
    have e1 : Gm K4 c L1 α τ * Complex.exp (Complex.I * ((c * ((L - ctTheta1 (-1) / c) * τ) : ℝ) : ℂ)) =
        regSqrt (1 / c) τ *
          ((1 - Complex.I * ((π ^ 2 / 36 * c * τ ^ 3 : ℝ) : ℂ) - (((π ^ 2 / 36 * c * τ ^ 3) ^ 2 / 2 : ℝ) : ℂ)) +
            (((hhatBF h M c + hhatBS) * τ ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((c * ((L - ctTheta1 (-1) / c) * τ) : ℝ) : ℂ)) := by
      simp only [hGm, hhatModelAmp, hhatPoly, hψ, Complex.ofReal_one, one_mul]
    have e2 : E * hhatMacAmp K4 c L1 α τ *
          Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
          hhatMacAmp K4 c L1 α τ := by
      have hexp : Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) +
            (L - L1) * τ) - π / 4 : ℝ) : ℂ)) =
          E * Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) +
              (L - L1) * τ) : ℝ) : ℂ)) := by
        rw [hE, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [e1, e2]
    refine hpw.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hτ0.le _))
    have hK40 : 0 ≤ K4 := by linarith only [hK4]
    have hcτ3 : c * τ ^ 3 ≤ 1 := by
      have : c * τ ^ 3 ≤ c * (c ^ (-(1 / 2 : ℝ))) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ0.le hτr 3) hc0.le
      linarith only [this, hcr]
    have hcτ3' : 0 ≤ c * τ ^ 3 := by positivity
    have f1 : τ ^ 3 ≤ τ ^ 2 := by nlinarith only [hτ0, hτ1, sq_nonneg τ, mul_nonneg hτ0.le (sq_nonneg τ)]
    have f2 : c * τ ^ 5 ≤ c * τ ^ 3 := by
      have : τ ^ 5 ≤ τ ^ 3 := pow_le_pow_of_le_one hτ0.le hτ1 (by norm_num)
      exact mul_le_mul_of_nonneg_left this hc0.le
    have f3 : c ^ 3 * τ ^ 9 ≤ c * τ ^ 3 := by
      have : c ^ 3 * τ ^ 9 = (c * τ ^ 3) * (c * τ ^ 3) ^ 2 := by ring
      rw [this]
      nlinarith only [hcτ3, hcτ3', mul_nonneg hcτ3' (sq_nonneg (c * τ ^ 3))]
    have f4 : c ^ (-(1 / 4 : ℝ)) * τ ^ 2 ≤ τ ^ 2 := by
      have : c ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
      nlinarith only [this, sq_nonneg τ]
    have hτc0 : 0 ≤ τ / c := by positivity
    have hX : (1 + K4) * τ ^ 3 + c * τ ^ 5 + c ^ 3 * τ ^ 9 + τ / c + c ^ (-(1 / 4 : ℝ)) * τ ^ 2 ≤
        (K4 + 2) * (c * τ ^ 3 + τ ^ 2 + τ / c) := by
      nlinarith only [mul_le_mul_of_nonneg_left f1 (by linarith only [hK40] : (0 : ℝ) ≤ 1 + K4), f2, f3, f4,
        mul_nonneg hK40 hcτ3', mul_nonneg hK40 hτc0, sq_nonneg τ, hτc0, hcτ3']
    calc Cp * ((1 + K4) * τ ^ 3 + c * τ ^ 5 + c ^ 3 * τ ^ 9 + τ / c + c ^ (-(1 / 4 : ℝ)) * τ ^ 2)
        ≤ Cp * ((K4 + 2) * (c * τ ^ 3 + τ ^ 2 + τ / c)) := mul_le_mul_of_nonneg_left hX hCp0
      _ = Cp * (K4 + 2) * (c * τ ^ 3 + τ ^ 2 + τ / c) := by ring
  obtain ⟨Cl, c₀', hCl0, hc₀', H⟩ := leftPiece_gen_n .ce 7 (by norm_num) (by norm_num)
    (fun K4' c L1 α τ => E * hhatMacAmp K4' c L1 α τ) (hhatAdm h) hamp Gm hAG0 hGsym
    (K4 := K4) (τa := τa) (q := q) (D := D) (w := w) (κ := κ) (Kρ := Kρ) (fun ε => ε = -1) hpt hK4 hτa hq hD hw hw8 hκ hKρ
  set Kb : ℝ := 1 + M + |hhatBS| with hKb
  have hKb1 : 1 ≤ Kb := by rw [hKb]; linarith only [hM0, abs_nonneg hhatBS]
  set Kq : ℝ := (1 + 8 / q) ^ 6 with hKq
  have hKq0 : 0 ≤ Kq := by rw [hKq]; positivity
  set C2 : ℝ := 2 * Ch * Kb * (8 / q) ^ 81 with hC2
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  set C3 : ℝ := 1 / 2 * (hhatB 3 + hhatB 6 + Kb * hhatB 2) * Kq with hC3
  have hC30 : 0 ≤ C3 := by
    rw [hC3]; have := hhatB_nonneg 3; have := hhatB_nonneg 6; have := hhatB_nonneg 2; positivity
  refine ⟨Cl + C2 + C3, max (max c₀' cF) (8 / q), by positivity, le_trans hc₀' (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro c α L L1 s ρ hZ hc hadm hL1 hτas hρcd hρ01 h1 h0 hρb hgap hLq hRabs
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcc0, hcF⟩, hcq⟩ := hc
  obtain ⟨hu0q, hcl⟩ := H hZ rfl hcc0 hadm hL1 hτas hρcd hρ01 h1 h0 hρb hgap hLq hRabs
  refine ⟨hu0q, ?_⟩
  have hc16 : 16 ≤ c := hZ.hc
  have hc0 : 0 < c := by linarith only [hc16]
  have hc1 : 1 ≤ c := by linarith only [hc16]
  obtain ⟨hr0, hr2, hr4, hcr, _⟩ := hhat_rho_facts hc16
  set u : ℝ := L - ctTheta1 (-1) / c with hu
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu0q
  have hy : 0 < c * u := by positivity
  have hcq1 : 1 ≤ c * (q / 8) := by
    calc (1 : ℝ) = (8 / q) * (q / 8) := by field_simp
      _ ≤ c * (q / 8) := mul_le_mul_of_nonneg_right hcq (by positivity)
  -- identification of the integrals
  have hJ : (∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
                hhatMacAmp K4 c L1 α τ)) =
      ∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) * (E * hhatMacAmp K4 c L1 α τ) *
        Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [show Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) =
      E * Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) by
      rw [hE, ← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  set b : ℝ := hhatBF h M c + hhatBS with hb
  have hbKb : 1 + |b| ≤ Kb := hbb c
  have hNeq : (∫ τ in Ioi (0 : ℝ), Gm K4 c L1 α τ *
        Complex.exp (Complex.I * ((c * ((L - ctTheta1 (-1) / c) * τ) : ℝ) : ℂ))) =
      ∫ τ in Ioi (0 : ℝ), hhatModelAmp c b (c ^ (-(1 / 2 : ℝ))) τ * Complex.exp (Complex.I * (((c * u) * τ : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    simp only [hGm, hb, hu]
    congr 3; ring
  rw [hJ]
  set Jg := ∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) * (E * hhatMacAmp K4 c L1 α τ) *
        Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) : ℝ) : ℂ)) with hJg
  set N := ∫ τ in Ioi (0 : ℝ), hhatModelAmp c b (c ^ (-(1 / 2 : ℝ))) τ * Complex.exp (Complex.I * (((c * u) * τ : ℝ) : ℂ)) with hN
  have hcl' : ‖Jg - N‖ ≤ Cl * c ^ (-(9 / 5 : ℝ)) := by
    rw [← hNeq]
    rw [show -(((7 + 2 : ℕ) : ℝ) / 5) = -(9 / 5 : ℝ) by norm_num] at hcl
    exact hcl
  have b1 : |Jg.re - N.re| ≤ Cl * c ^ (-(9 / 5 : ℝ)) := by
    have := Complex.abs_re_le_norm (Jg - N)
    rw [Complex.sub_re] at this
    exact this.trans hcl'
  -- the half-line transform
  have hh := hhalf (c := c) (b := b) (ρ := c ^ (-(1 / 2 : ℝ))) hc0 hr0 (by linarith only [hr4]) hy
  rw [← hN] at hh
  set L0 := hhatLim 0 (1 / c) (c * u) with hL0
  set L2 := hhatLim 2 (1 / c) (c * u) with hL2
  set L3 := hhatLim 3 (1 / c) (c * u) with hL3
  set L6 := hhatLim 6 (1 / c) (c * u) with hL6
  set R : ℂ := -(Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ) * L3) - ((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ) * L6 + (b : ℂ) * L2 with hR
  have hS : L0 - Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ) * L3 - ((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ) * L6 + (b : ℂ) * L2 = L0 + R := by
    rw [hR]; ring
  rw [hS] at hh
  have hL0' : L0 = ((2 * Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) : ℝ) : ℂ) := by
    rw [hL0, hhatLim_zero (one_div_pos.mpr hc0) hy]
    congr 3
    rw [neg_mul, one_div, inv_mul_eq_div]
    congr 1
    field_simp
  have hre0 : L0.re = 2 * (Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u))) := by
    rw [hL0', Complex.ofReal_re]; ring
  -- cut error
  have hcut := hhat_cut_err_le (u := u) (q := q) hc16 hq hu0q
  have hT1 : 1 ≤ (1 + u) ^ 6 := one_le_pow₀ (by linarith only [hu0])
  have hcn : c ^ (-(2 : ℝ)) = (c⁻¹) ^ 2 := by
    rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  set X2 : ℝ := c ^ (-(2 : ℝ)) * (1 + u) ^ 6 with hX2
  have hX20 : 0 ≤ X2 := by rw [hX2]; positivity
  have b2 : |N.re - 1 / 2 * (L0 + R).re| ≤ C2 * X2 := by
    refine hh.trans ?_
    have hcn0 : 0 ≤ c ^ (-(2 : ℝ)) := Real.rpow_nonneg hc0.le _
    calc Ch * ((1 + |b|) * (1 + c ^ 2)) * (((c * u) ^ 81)⁻¹ * (c ^ (-(1 / 2 : ℝ))) ^ (1 / 2 - ((81 : ℕ) : ℝ)))
        = Ch * (1 + |b|) * ((((c * u) ^ 81)⁻¹ * (c ^ (-(1 / 2 : ℝ))) ^ (1 / 2 - ((81 : ℕ) : ℝ))) * (1 + c ^ 2)) := by ring
      _ ≤ Ch * Kb * (2 * (8 / q) ^ 81 * c ^ (-(2 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbKb hCh0) hcut (by positivity) (by positivity)
      _ ≤ Ch * Kb * (2 * (8 / q) ^ 81 * X2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hX2]; nlinarith only [hT1, hcn0]
      _ = C2 * X2 := by rw [hC2]; ring
  -- the three moments
  have hm : ∀ {k : ℕ}, k ≤ 6 → ‖hhatLim k (1 / c) (c * u)‖ ≤ hhatB k * (Kq * ((c⁻¹) ^ k * (1 + u) ^ 6)) :=
    fun {k} hk => hhatLim_le_gen hc1 hq hu0q hcq1 hk
  have hpi2 : π ^ 2 / 36 ≤ 1 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
  have hpi4 : π ^ 4 / 2592 ≤ 1 := by
    have : π ^ 4 ≤ 4 ^ 4 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 4
    nlinarith only [this]
  have hx0 : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  have hx1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  have hcx3 : c * (c⁻¹) ^ 3 = (c⁻¹) ^ 2 := by field_simp
  have hcx6 : c ^ 2 * (c⁻¹) ^ 6 = (c⁻¹) ^ 4 := by field_simp
  have hx4 : (c⁻¹) ^ 4 ≤ (c⁻¹) ^ 2 := pow_le_pow_of_le_one hx0 hx1 (by norm_num)
  have hT0 : 0 ≤ (1 + u) ^ 6 := by positivity
  have hxx2 : (c⁻¹) ^ 2 * (1 + u) ^ 6 = X2 := by rw [hX2, hcn]
  have n3 : ‖Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ) * L3‖ ≤ hhatB 3 * Kq * X2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := hm (k := 3) (by norm_num)
    calc π ^ 2 / 36 * c * ‖L3‖ ≤ 1 * c * (hhatB 3 * (Kq * ((c⁻¹) ^ 3 * (1 + u) ^ 6))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hpi2 hc0.le) this (norm_nonneg _) (by positivity)
      _ = hhatB 3 * Kq * ((c * (c⁻¹) ^ 3) * (1 + u) ^ 6) := by ring
      _ = hhatB 3 * Kq * X2 := by rw [hcx3, hxx2]
  have n6 : ‖((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ) * L6‖ ≤ hhatB 6 * Kq * X2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := hm (k := 6) (by norm_num)
    calc π ^ 4 / 2592 * c ^ 2 * ‖L6‖ ≤ 1 * c ^ 2 * (hhatB 6 * (Kq * ((c⁻¹) ^ 6 * (1 + u) ^ 6))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hpi4 (by positivity)) this (norm_nonneg _) (by positivity)
      _ = hhatB 6 * Kq * ((c ^ 2 * (c⁻¹) ^ 6) * (1 + u) ^ 6) := by ring
      _ ≤ hhatB 6 * Kq * ((c⁻¹) ^ 2 * (1 + u) ^ 6) := by
          rw [hcx6]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx4 hT0)
            (mul_nonneg (hhatB_nonneg 6) hKq0)
      _ = hhatB 6 * Kq * X2 := by rw [hxx2]
  have n2 : ‖(b : ℂ) * L2‖ ≤ Kb * hhatB 2 * Kq * X2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := hm (k := 2) (by norm_num)
    have hb1 : |b| ≤ Kb := by linarith only [hbKb]
    calc |b| * ‖L2‖ ≤ Kb * (hhatB 2 * (Kq * ((c⁻¹) ^ 2 * (1 + u) ^ 6))) :=
          mul_le_mul hb1 this (norm_nonneg _) (by linarith only [hKb1])
      _ = Kb * hhatB 2 * Kq * X2 := by rw [← hxx2]; ring
  have hRn : ‖R‖ ≤ (hhatB 3 + hhatB 6 + Kb * hhatB 2) * Kq * X2 := by
    have h1 := norm_add_le (-(Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ) * L3) - ((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ) * L6) ((b : ℂ) * L2)
    have h2 := norm_sub_le (-(Complex.I * ((π ^ 2 / 36 * c : ℝ) : ℂ) * L3)) (((π ^ 4 / 2592 * c ^ 2 : ℝ) : ℂ) * L6)
    rw [norm_neg] at h2
    rw [hR]
    nlinarith only [h1, h2, n2, n3, n6]
  have b3 : |1 / 2 * (L0 + R).re - Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u))| ≤ C3 * X2 := by
    have e : 1 / 2 * (L0 + R).re - Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u)) = 1 / 2 * R.re := by
      rw [Complex.add_re, hre0]; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := Complex.abs_re_le_norm R
    calc 1 / 2 * |R.re| ≤ 1 / 2 * ((hhatB 3 + hhatB 6 + Kb * hhatB 2) * Kq * X2) :=
          mul_le_mul_of_nonneg_left (this.trans hRn) (by norm_num)
      _ = C3 * X2 := by rw [hC3]; ring
  -- assemble
  have hA0 : 0 ≤ c ^ (-(9 / 5 : ℝ)) := Real.rpow_nonneg hc0.le _
  have htri : |Jg.re - Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u))| ≤
      Cl * c ^ (-(9 / 5 : ℝ)) + C2 * X2 + C3 * X2 := by
    have := abs_sub_le Jg.re N.re (Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u)))
    have h2 := abs_sub_le N.re (1 / 2 * (L0 + R).re) (Real.sqrt π * ((c * u) ^ (-(1 / 2 : ℝ)) * Real.exp (-u)))
    linarith only [this, h2, b1, b2, b3]
  refine htri.trans ?_
  nlinarith only [mul_nonneg hC20 hA0, mul_nonneg hC30 hA0, mul_nonneg hCl0 hX20]

/-- info: 'FormalResearch.SignUncertainty.hhatLeftB_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatLeftB_sharp

/-- **The `ĥ` left piece in regime B** (see the module docstring). -/
theorem hhatLeftB {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK .ce K4) {τa q D w κ : ℝ} {Kρ : ℕ → ℝ}
    (hτa : 0 < τa) (hq : 0 < q) (hD : 0 ≤ D) (hw : 0 < w) (hw8 : w ≤ 1 / 8) (hκ : κ ≤ 1 / 8) (hKρ : ∀ j, 0 ≤ Kρ j) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 64 ≤ c₀ ∧ ∀ {c α L L1 s : ℝ} {ρ : ℝ → ℝ}, Zp .ce K4 (-1) c α → c₀ ≤ c → hhatAdm h K4 c L1 α →
      |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) → τa ≤ s → ContDiff ℝ ∞ ρ → (∀ τ, 0 ≤ ρ τ ∧ ρ τ ≤ 1) →
      (∀ τ, |τ - s| ≤ w * s → ρ τ = 1) → (∀ τ, κ * s < |τ - s| → ρ τ = 0) →
      (∀ j τ, |iteratedDeriv j ρ τ| ≤ Kρ j * (s ^ j)⁻¹) →
      (∀ t : ℝ, 0 < t → t ≤ s → q * (s - t) / s / 4 ≤ L - farRK .ce K4 (-1) c α t) → q / 4 ≤ L →
      (∀ t : ℝ, 0 < t → t ≤ s → |farRK .ce K4 (-1) c α t| ≤ Real.log (1 + π * s / 2) + D) →
      q / 8 ≤ L - ctTheta1 (-1) / c ∧
      |(∫ τ in Ioi (0 : ℝ), ((cutL s ρ τ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((c * (concretePhiTildeK .ce K4 (-1) c τ (L1, α) + (L - L1) * τ) - π / 4 : ℝ) : ℂ)) *
              hhatMacAmp K4 c L1 α τ)).re -
          Real.sqrt π * ((c * (L - ctTheta1 (-1) / c)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(L - ctTheta1 (-1) / c)))| ≤
        C * (c ^ (-(8 / 5 : ℝ)) + c ^ (-(2 : ℝ)) * (1 + (L - ctTheta1 (-1) / c)) ^ 6) := by
  obtain ⟨C, c₀, hC0, hc₀, H⟩ := hhatLeftB_sharp hK4 h hτa hq hD hw hw8 hκ hKρ
  refine ⟨C, c₀, hC0, hc₀, fun hZ hc hadm hL1 hs hρcd hρ01 h1 h0 hρb hgap hLq hRabs => ?_⟩
  obtain ⟨hu, hb⟩ := H hZ hc hadm hL1 hs hρcd hρ01 h1 h0 hρb hgap hLq hRabs
  refine ⟨hu, hb.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC0)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hc₀, hc]) (by norm_num)

/-- info: 'FormalResearch.SignUncertainty.hhatLeftB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatLeftB

end FormalResearch.SignUncertainty
