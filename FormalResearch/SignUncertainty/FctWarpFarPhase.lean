/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpOuterPhi
public import FormalResearch.SignUncertainty.FctWarpOuterPhiK
public import FormalResearch.SignUncertainty.FctWarpFarAmp
public import FormalResearch.SignUncertainty.FctMainHankel

/-!
# Far band `fct:warp-asymp` (4): the non-stationary phase on `(0, ∞)`

Fix `L ≥ 8` and `T := e^{L/4}`.  For the exact phase `Φ_L(τ) = Φ̃(τ; L₁, α) + (L - L₁) τ`
(`concretePhiTilde`), `Φ_L' = L - R` with `R = m + c^{-1} θ_ε' - c^{-1} ϑ_D'`, and `m(τ) ≤ log(1 + πτ/2)`, so
`Φ_L' ≥ L/4` for `τ ≤ 2T`.  Beyond `2T` the phase has its saddle `τ₀(L) ≍ e^L`; the amplitude is
exponentially small there, but the shoulder IBP lemma `fct_edge_ibp_shoulder` wants `|Φ'| ≥ κ u` on the whole
`{r < |τ|}`.  We therefore modify the phase outside the support of the amplitude cutoff:

`P(t) := Φ_L(t) + ∫₀^t (1 - ν(s)) R(s) ds`, `ν(s) = 1 - χ(s/(2T))`,

so that `P' = L - ν R`, `P = Φ_L` on `[0, T]` and `P' ≥ L/4` everywhere.  `farPhase_bounds` gives, for the even
extension `Φ̂(τ) = P(|τ|)`, the three phase hypotheses of the shoulder lemma
(`ContDiffOn (n+1)`, `L/4 ≤ |Φ̂'|`, `|Φ̂^{(k+1)}| ≤ K_k edgeW^{-k} |Φ̂'|`).

Class: proved (depends only on `K4 ≥ 1`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-! ### 1. Scaled cutoffs -/

/-- `t ↦ fctChi (t / T)` (`0` on `t ≤ T/2`, `1` on `t ≥ T`) has `edgeW`-symbol bounds uniformly in `T ≥ 1`. -/
lemma farCut_bounds (n : ℕ) : ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧ ∀ {T : ℝ}, 1 ≤ T →
    ContDiff ℝ ∞ (fun t : ℝ => fctChi (t / T)) ∧
    ∀ k ≤ n, ∀ t : ℝ, 0 < t → |iteratedDeriv k (fun s : ℝ => fctChi (s / T)) t| ≤ B k * edgeW t ^ (-(k : ℤ)) := by
  obtain ⟨K, hK⟩ := fctChi_isCutoff.exists_bound
  refine ⟨fun k => max (K k) 0, fun k => le_max_right _ _, fun {T} hT => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  refine ⟨fctChi_isCutoff.smooth.comp (contDiff_id.div_const T), fun k _ t ht => ?_⟩
  have e : iteratedDeriv k (fun s : ℝ => fctChi (s / T)) t = (T⁻¹) ^ k * iteratedDeriv k fctChi (T⁻¹ * t) := by
    have := congrFun (iteratedDeriv_comp_const_mul (n := k) (f := fctChi)
      (fctChi_isCutoff.smooth.of_le (by exact_mod_cast le_top)) T⁻¹) t
    simpa [div_eq_inv_mul] using this
  rw [e, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hT0.le) k)]
  have hT1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  have h1 : T⁻¹ ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hT0.le) hT1
  have hw1 : 1 ≤ edgeW t ^ (-(k : ℤ)) := one_le_edgeW_inv ht.ne' k
  calc T⁻¹ ^ k * |iteratedDeriv k fctChi (T⁻¹ * t)| ≤ 1 * max (K k) 0 :=
        mul_le_mul h1 ((hK k _).trans (le_max_left _ _)) (abs_nonneg _) zero_le_one
    _ ≤ max (K k) 0 * edgeW t ^ (-(k : ℤ)) := by
        rw [one_mul]; exact le_mul_of_one_le_right (le_max_right _ _) hw1

/-! ### 2. The dispersion bound `m(τ) ≤ log(1 + πτ/2)` -/

/-- `m(τ) = log((πτ/2) coth(πτ/2)) ≤ log(1 + πτ/2)` for `τ > 0`. -/
lemma uctM_le_log_one_add {τ : ℝ} (hτ : 0 < τ) : uctM τ ≤ Real.log (1 + π * τ / 2) := by
  unfold uctM ceEll
  set x := π * τ / 2 with hx
  have hx0 : 0 < x := by positivity
  have htanh : 0 < Real.tanh x := tanh_pos_of_pos hx0
  have key : x / Real.tanh x ≤ 1 + x := by
    rw [div_le_iff₀ htanh]
    -- tanh x ≥ x / (1 + x)
    have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by
      have := Real.add_one_le_exp (2 * x); linarith
    have hex : 0 < Real.exp (2 * x) := Real.exp_pos _
    have ht : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have e1 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
      have e2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
      have hxe : 0 < Real.exp x := Real.exp_pos x
      rw [e1, e2]; field_simp; ring
    rw [ht]
    have hd : 0 < Real.exp (2 * x) + 1 := by linarith
    have : (1 + x) * (1 - 2 / (Real.exp (2 * x) + 1)) - x = (Real.exp (2 * x) - 1 - 2 * x) / (Real.exp (2 * x) + 1) := by
      field_simp; ring
    have hnn : 0 ≤ (Real.exp (2 * x) - 1 - 2 * x) / (Real.exp (2 * x) + 1) :=
      div_nonneg (by linarith) hd.le
    linarith
  exact Real.log_le_log (div_pos hx0 htanh) key

/-! ### 3. The derivative `R = m + c⁻¹ θ_ε' - c⁻¹ ϑ_D'` of the dispersion part of the phase -/

/-- Derivative bounds of `outerTheta ε` of every order `≥ 1` (uniform in `ε = ±1`). -/
lemma farTheta_deriv_bounds (n : ℕ) : ∃ Cθ : ℕ → ℝ, (∀ k, 0 ≤ Cθ k) ∧
    ∀ k, 1 ≤ k → k ≤ n → ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ τ : ℝ, |iteratedDeriv k (outerTheta ε) τ| ≤ Cθ k := by
  have hex : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ τ : ℝ, |iteratedDeriv (k + 1) (outerTheta ε) τ| ≤ C) := by
    intro k
    obtain ⟨Cp, hCp⟩ := theta_deriv_poly (ε := 1) (Or.inr rfl) (Nat.succ_pos k)
    obtain ⟨Cm, hCm⟩ := theta_deriv_poly (ε := -1) (Or.inl rfl) (Nat.succ_pos k)
    refine ⟨max (max Cp Cm) 0, le_max_right _ _, fun ε hε τ => ?_⟩
    have hden : (1 : ℝ) ≤ (1 + |τ|) ^ (k + 1 + 1) := one_le_pow₀ (by linarith only [abs_nonneg τ])
    rcases hε with rfl | rfl
    · exact (hCp τ).trans ((div_le_self (le_trans (abs_nonneg _) (by simpa using hCp 0)) hden).trans
        ((le_max_left Cp Cm).trans (le_max_left _ _)))
    · exact (hCm τ).trans ((div_le_self (le_trans (abs_nonneg _) (by simpa using hCm 0)) hden).trans
        ((le_max_right Cp Cm).trans (le_max_left _ _)))
  choose Cθs hCθs0 hCθs using hex
  exact ⟨fun k => Cθs (k - 1), fun k => hCθs0 _, fun k hk1 _ ε hε τ => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact hCθs m ε hε τ⟩

/-- `R(t) = m(t) + c⁻¹ θ_ε'(t) - c⁻¹ ϑ_D'(t)`, so that `Φ_L' = L - R`. -/
noncomputable def farRK (kind : StripKernelChoice) (K4 ε c α : ℝ) (t : ℝ) : ℝ :=
  uctM t + c⁻¹ * deriv (outerTheta ε) t -
    c⁻¹ * deriv (fctThetaD (vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))))) t

/-- Smoothness and symbol bounds of `R` on `(0, ∞)`. -/
lemma farR_boundsK (kind : StripKernelChoice) (n : ℕ) : ∃ (K : ℕ → ℝ) (c₀ : ℝ), (∀ k, 0 ≤ K k) ∧ 16 ≤ c₀ ∧
    ∀ {K4 ε c α : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
      ContDiffOn ℝ ∞ ((farRK kind) K4 ε c α) (Ioi 0) ∧
      (∀ t : ℝ, 0 < t → |(farRK kind) K4 ε c α t| ≤ uctM t + 1) ∧
      ∀ i, 1 ≤ i → i ≤ n → ∀ t : ℝ, 0 < t → |iteratedDeriv i ((farRK kind) K4 ε c α) t| ≤ K i * edgeW t ^ (-(i : ℤ)) := by
  obtain ⟨_, _, _, _, C_th_c, _, _, _, _, _, hCthc0, _, hv_th⟩ := (vTotal_thetaD_edge_bounds_posK kind) n
  obtain ⟨Cm, hCm0, hm_bd⟩ := uctM_deriv_edgeW_large
  obtain ⟨Cθ1, hCθ10, hθ1⟩ := ct_outer_theta_deriv_bound
  obtain ⟨Cθk, hCθk0, hθk⟩ := farTheta_deriv_bounds (n + 1)
  refine ⟨fun i => Cm i + Cθk (i + 1) + C_th_c (i + 1), max 16 ((2 * Cθ1 + 2 * C_th_c 1 + 1) ^ 2),
    fun i => add_nonneg (add_nonneg (hCm0 i) (hCθk0 _)) (hCthc0 _), le_max_left _ _, ?_⟩
  intro K4 ε c α hK4 hε hc hτD hK4τ hα
  have hc16 : (16 : ℝ) ≤ c := (le_max_left _ _).trans hc
  have hc1 : 1 ≤ c := by linarith only [hc16]
  have hc0 : 0 < c := by linarith only [hc16]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁1 : τ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hcinv1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  have hsq : 2 * Cθ1 + 2 * C_th_c 1 + 1 ≤ c ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hc)
  have hc12 : c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 2 : ℝ) = 1 := by rw [← Real.rpow_add hc0]; norm_num
  have hc12pos : 0 < c ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hcinv_le : c⁻¹ ≤ c ^ (-(1 / 2 : ℝ)) := by
    have : c⁻¹ = c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one c, ← Real.rpow_add hc0]; norm_num
    rw [this]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hc0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num))
  obtain ⟨hv_cd, hth_cd, _, _, hv_pt⟩ := hv_th hK4 hc1 hτD hK4τ hα
  set v := vTotal kind K4 c α τ₁ with hvdef
  have hϑ_cd : ContDiff ℝ ∞ (fctThetaD v) := hth_cd
  have hθ_cd : ContDiff ℝ ∞ (outerTheta ε) := (contDiff_outerTheta ε).of_le le_top
  have hdθ_cd : ContDiff ℝ ∞ (deriv (outerTheta ε)) := (contDiff_infty_iff_deriv.mp hθ_cd).2
  have hdϑ_cd : ContDiff ℝ ∞ (deriv (fctThetaD v)) := (contDiff_infty_iff_deriv.mp hϑ_cd).2
  have hm_cd : ContDiffOn ℝ ∞ uctM (Ioi 0) := CtMDeriv.contDiffOn_hankelEdgeM
  have hR_eq : (farRK kind) K4 ε c α = (uctM + fun t => c⁻¹ * deriv (outerTheta ε) t) -
      fun t => c⁻¹ * deriv (fctThetaD v) t := rfl
  have hR_cd : ContDiffOn ℝ ∞ ((farRK kind) K4 ε c α) (Ioi 0) := by
    rw [hR_eq]
    exact (hm_cd.add ((contDiff_const.mul hdθ_cd).contDiffOn)).sub ((contDiff_const.mul hdϑ_cd).contDiffOn)
  refine ⟨hR_cd, ?_, ?_⟩
  · intro t ht
    have h1 : |c⁻¹ * deriv (outerTheta ε) t| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hc0)]
      have hb := hθ1 ε (by rcases hε with h | h <;> simp [h]) t
      have hden : (1 : ℝ) ≤ (1 + |t|) ^ 2 := one_le_pow₀ (by linarith only [abs_nonneg t])
      have hb' : |deriv (outerTheta ε) t| ≤ Cθ1 := hb.trans (div_le_self hCθ10 hden)
      calc c⁻¹ * |deriv (outerTheta ε) t| ≤ c ^ (-(1 / 2 : ℝ)) * Cθ1 :=
            mul_le_mul hcinv_le hb' (abs_nonneg _) (Real.rpow_nonneg hc0.le _)
        _ ≤ 1 / 2 := by
            have : Cθ1 ≤ c ^ (1 / 2 : ℝ) / 2 := by linarith only [hsq, hCthc0 1]
            calc c ^ (-(1 / 2 : ℝ)) * Cθ1 ≤ c ^ (-(1 / 2 : ℝ)) * (c ^ (1 / 2 : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hc0.le _)
              _ = 1 / 2 := by rw [← mul_div_assoc, hc12]
    have h2 : |c⁻¹ * deriv (fctThetaD v) t| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hc0), ← iteratedDeriv_one]
      have hb := (hv_pt t ht).2.2.2 1 le_rfl (by omega)
      simp only [Nat.sub_self, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hb
      have hC : C_th_c 1 ≤ c ^ (1 / 2 : ℝ) / 2 := by linarith only [hsq, hCθ10]
      calc c⁻¹ * |iteratedDeriv 1 (fctThetaD v) t|
          ≤ C_th_c 1 * τ₁ * c ^ (-(1 / 2 : ℝ)) := hb
        _ ≤ C_th_c 1 * 1 * c ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ₁1 (hCthc0 1)) (Real.rpow_nonneg hc0.le _)
        _ ≤ (c ^ (1 / 2 : ℝ) / 2) * c ^ (-(1 / 2 : ℝ)) :=
            by rw [mul_one]; exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hc0.le _)
        _ = 1 / 2 := by rw [div_mul_eq_mul_div, mul_comm, hc12]
    have hRt : (farRK kind) K4 ε c α t = uctM t + c⁻¹ * deriv (outerTheta ε) t - c⁻¹ * deriv (fctThetaD v) t := rfl
    rw [hRt]
    have hm0 : 0 ≤ uctM t := (uctM_pos ht).le
    calc |uctM t + c⁻¹ * deriv (outerTheta ε) t - c⁻¹ * deriv (fctThetaD v) t|
        ≤ |uctM t + c⁻¹ * deriv (outerTheta ε) t| + |c⁻¹ * deriv (fctThetaD v) t| := abs_sub _ _
      _ ≤ (|uctM t| + |c⁻¹ * deriv (outerTheta ε) t|) + |c⁻¹ * deriv (fctThetaD v) t| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ uctM t + 1 := by rw [abs_of_nonneg hm0]; linarith only [h1, h2]
  · intro i hi1 hin t ht
    have hτ0 : t ≠ 0 := ht.ne'
    have hw_nn : 0 ≤ edgeW t ^ (-(i : ℤ)) := zpow_nonneg (edgeW_pos hτ0).le _
    have hw1 : 1 ≤ edgeW t ^ (-(i : ℤ)) := one_le_edgeW_inv hτ0 i
    have hcdm : ContDiffAt ℝ i uctM t := (hm_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le
      (WithTop.coe_le_coe.mpr le_top)
    have hcdθ : ContDiffAt ℝ i (fun s => c⁻¹ * deriv (outerTheta ε) s) t :=
      ((contDiff_const.mul hdθ_cd).contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
    have hcdϑ : ContDiffAt ℝ i (fun s => c⁻¹ * deriv (fctThetaD v) s) t :=
      ((contDiff_const.mul hdϑ_cd).contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
    have hcd_add : ContDiffAt ℝ i (uctM + fun s => c⁻¹ * deriv (outerTheta ε) s) t := hcdm.add hcdθ
    rw [hR_eq, iteratedDeriv_sub hcd_add hcdϑ, iteratedDeriv_add hcdm hcdθ,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ', ← iteratedDeriv_succ']
    have b1 := hm_bd i hi1 t ht
    have b2 := hθk (i + 1) (by omega) (by omega) ε hε t
    have b3 := (hv_pt t ht).2.2.2 (i + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at b3
    have b2' : c⁻¹ * |iteratedDeriv (i + 1) (outerTheta ε) t| ≤ Cθk (i + 1) * edgeW t ^ (-(i : ℤ)) :=
      calc c⁻¹ * |iteratedDeriv (i + 1) (outerTheta ε) t| ≤ 1 * Cθk (i + 1) :=
            mul_le_mul hcinv1 b2 (abs_nonneg _) zero_le_one
        _ ≤ Cθk (i + 1) * edgeW t ^ (-(i : ℤ)) := by
            rw [one_mul]; exact le_mul_of_one_le_right (hCθk0 _) hw1
    have b3' : c⁻¹ * |iteratedDeriv (i + 1) (fctThetaD v) t| ≤ C_th_c (i + 1) * edgeW t ^ (-(i : ℤ)) :=
      b3.trans (by
        have : τ₁ * c ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          (mul_le_of_le_one_left (Real.rpow_nonneg hc0.le _) hτ₁1).trans (Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num))
        calc C_th_c (i + 1) * τ₁ * c ^ (-(1 / 2 : ℝ)) * edgeW t ^ (-(i : ℤ))
            = C_th_c (i + 1) * (τ₁ * c ^ (-(1 / 2 : ℝ))) * edgeW t ^ (-(i : ℤ)) := by ring
          _ ≤ C_th_c (i + 1) * 1 * edgeW t ^ (-(i : ℤ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (hCthc0 _)) hw_nn
          _ = C_th_c (i + 1) * edgeW t ^ (-(i : ℤ)) := by ring)
    calc |iteratedDeriv i uctM t + c⁻¹ * iteratedDeriv (i + 1) (outerTheta ε) t -
          c⁻¹ * iteratedDeriv (i + 1) (fctThetaD v) t|
        ≤ |iteratedDeriv i uctM t + c⁻¹ * iteratedDeriv (i + 1) (outerTheta ε) t| +
            |c⁻¹ * iteratedDeriv (i + 1) (fctThetaD v) t| := abs_sub _ _
      _ ≤ (|iteratedDeriv i uctM t| + |c⁻¹ * iteratedDeriv (i + 1) (outerTheta ε) t|) +
            |c⁻¹ * iteratedDeriv (i + 1) (fctThetaD v) t| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (Cm i * edgeW t ^ (-(i : ℤ)) + Cθk (i + 1) * edgeW t ^ (-(i : ℤ))) +
            C_th_c (i + 1) * edgeW t ^ (-(i : ℤ)) := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hc0)] at *
          exact add_le_add (add_le_add b1 b2') b3'
      _ = (Cm i + Cθk (i + 1) + C_th_c (i + 1)) * edgeW t ^ (-(i : ℤ)) := by ring

/-! ### 4. The modified phase `P` -/

/-- The cutoff `Λ_T(s) = χ(s/(2T))` (`0` on `s ≤ T`, `1` on `s ≥ 2T`). -/
noncomputable def farLam (T s : ℝ) : ℝ := fctChi (s / (2 * T))

/-- The modified phase on `t ≥ 0`: `P = Φ̃ + (L - L₁) t + ∫₀^t Λ_T R`, so that `P' = L - (1 - Λ_T) R`. -/
noncomputable def farPK (kind : StripKernelChoice) (K4 ε c L1 α L T : ℝ) (t : ℝ) : ℝ :=
  (concretePhiTildeK kind) K4 ε c t (L1, α) + (L - L1) * t + ∫ s in (0 : ℝ)..t, farLam T s * (farRK kind) K4 ε c α s

lemma farLam_zero {T s : ℝ} (hT : 0 < T) (hs : s ≤ T) : farLam T s = 0 := by
  unfold farLam
  refine fctChi_isCutoff.zero _ ?_
  rw [div_le_iff₀ (by positivity)]; linarith

lemma farLam_one {T s : ℝ} (hT : 0 < T) (hs : 2 * T ≤ s) : farLam T s = 1 := by
  unfold farLam
  refine fctChi_isCutoff.one _ ?_
  rw [le_div_iff₀ (by positivity)]; linarith

set_option maxHeartbeats 800000 in
/-- Properties of `P` on `(0, ∞)`. -/
lemma farP_derivK (kind : StripKernelChoice) {K4 ε c L1 α L T : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose) (hT : 0 < T)
    (hR : ContDiffOn ℝ ∞ ((farRK kind) K4 ε c α) (Ioi 0)) :
    ContDiffOn ℝ ∞ ((farPK kind) K4 ε c L1 α L T) (Ioi 0) ∧
    ∀ t : ℝ, 0 < t → deriv ((farPK kind) K4 ε c L1 α L T) t = L - (1 - farLam T t) * (farRK kind) K4 ε c α t := by
  have hΛ_cd : ContDiff ℝ ∞ (farLam T) :=
    fctChi_isCutoff.smooth.comp (contDiff_id.div_const (2 * T))
  -- the integrand `h = Λ_T R` is smooth on all of `ℝ`
  have hh_cd : ContDiff ℝ ∞ (fun s => farLam T s * (farRK kind) K4 ε c α s) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    rcases lt_or_ge s T with hs | hs
    · have hev : (fun s => farLam T s * (farRK kind) K4 ε c α s) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hs] with u hu
        rw [farLam_zero hT hu.le, zero_mul]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    · have hs0 : 0 < s := lt_of_lt_of_le hT hs
      exact hΛ_cd.contDiffAt.mul (hR.contDiffAt (isOpen_Ioi.mem_nhds hs0))
  have hE_hd : ∀ t : ℝ, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, farLam T s * (farRK kind) K4 ε c α s)
      (farLam T t * (farRK kind) K4 ε c α t) t := fun t =>
    (hh_cd.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hE_cd : ContDiff ℝ ∞ (fun u => ∫ s in (0 : ℝ)..u, farLam T s * (farRK kind) K4 ε c α s) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hE_hd t).differentiableAt, ?_⟩
    have : deriv (fun u => ∫ s in (0 : ℝ)..u, farLam T s * (farRK kind) K4 ε c α s) =
        fun s => farLam T s * (farRK kind) K4 ε c α s := funext fun t => (hE_hd t).deriv
    rw [this]; exact hh_cd
  have hΦ_cd : ContDiffOn ℝ ∞ (fun t : ℝ => (concretePhiTildeK kind) K4 ε c t (L1, α)) (Ioi 0) :=
    (concretePhiTilde_contDiffOnK kind) hK4 hc hτD
  refine ⟨?_, fun t ht => ?_⟩
  · exact (hΦ_cd.add ((contDiff_const.mul contDiff_id).contDiffOn)).add hE_cd.contDiffOn
  · have hΦ_hd : HasDerivAt (fun t : ℝ => (concretePhiTildeK kind) K4 ε c t (L1, α))
        (deriv (fun t : ℝ => (concretePhiTildeK kind) K4 ε c t (L1, α)) t) t :=
      ((hΦ_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => (L - L1) * t) (L - L1) t := by
      simpa using (hasDerivAt_id t).const_mul (L - L1)
    have htot : HasDerivAt ((farPK kind) K4 ε c L1 α L T)
        (deriv (fun t : ℝ => (concretePhiTildeK kind) K4 ε c t (L1, α)) t + (L - L1) +
          farLam T t * (farRK kind) K4 ε c α t) t :=
      (hΦ_hd.add hlin).add (hE_hd t)
    rw [htot.deriv, (concretePhiTilde_deriv_eqK kind) hK4 hc hτD ht]
    unfold farRK
    ring

/-- For `L ≥ 12` and `T = e^{L/4}`: `log(1 + πT) ≤ L/2`. -/
lemma farT_log_le {L : ℝ} (hL : 12 ≤ L) : Real.log (1 + π * Real.exp (L / 4)) ≤ L / 2 := by
  set T := Real.exp (L / 4) with hT
  have hT4 : 4 ≤ T := by
    have := Real.add_one_le_exp (L / 4)
    linarith only [this, hL]
  have hT2 : T ^ 2 = Real.exp (L / 2) := by
    rw [hT, ← Real.exp_nat_mul]; ring_nf
  have hpi : π < 3.15 := Real.pi_lt_d2
  have h1 : 1 + π * T ≤ Real.exp (L / 2) := by
    rw [← hT2]
    have h5 : π * T ≤ 3.15 * T := by nlinarith only [hpi, hT4]
    nlinarith only [h5, hT4]
  calc Real.log (1 + π * T) ≤ Real.log (Real.exp (L / 2)) :=
        Real.log_le_log (by positivity) h1
    _ = L / 2 := Real.log_exp _

/-- Phase bounds for `P` on `(0, ∞)`:
`P = Φ̃ + (L - L₁) t` on `(0, T]`, `L/4 ≤ P'`, and `|P^{(k+1)}| ≤ K_k edgeW^{-k} |P'|` for `1 ≤ k ≤ n`. -/
lemma farP_boundsK (kind : StripKernelChoice) (n : ℕ) : ∃ (K : ℕ → ℝ) (c₀ : ℝ), (∀ k, 0 ≤ K k) ∧ 16 ≤ c₀ ∧
    ∀ {K4 ε c L1 α L : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 → 12 ≤ L →
      ContDiffOn ℝ ∞ ((farPK kind) K4 ε c L1 α L (Real.exp (L / 4))) (Ioi 0) ∧
      (∀ t : ℝ, 0 < t → t ≤ Real.exp (L / 4) →
        (farPK kind) K4 ε c L1 α L (Real.exp (L / 4)) t = (concretePhiTildeK kind) K4 ε c t (L1, α) + (L - L1) * t) ∧
      (∀ t : ℝ, 0 < t → L / 4 ≤ deriv ((farPK kind) K4 ε c L1 α L (Real.exp (L / 4))) t) ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ t : ℝ, 0 < t →
        |iteratedDeriv (k + 1) ((farPK kind) K4 ε c L1 α L (Real.exp (L / 4))) t| ≤
          K k * edgeW t ^ (-(k : ℤ)) * |deriv ((farPK kind) K4 ε c L1 α L (Real.exp (L / 4))) t| := by
  obtain ⟨KR, c₀, hKR0, hc₀, hR⟩ := (farR_boundsK kind) n
  obtain ⟨B, hB0, hcut⟩ := farCut_bounds n
  let S : ℕ → ℝ := fun k => ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * (B j + 1) * (KR (k - j) + 1)
  have hS0 : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hB0 j])) (by linarith only [hKR0 (k - j)])
  refine ⟨fun k => 4 * S k, c₀, fun k => mul_nonneg (by norm_num) (hS0 k), hc₀, ?_⟩
  intro K4 ε c L1 α L hK4 hε hc hτD hK4τ hα hL
  have hc0 : 0 < c := by linarith only [hc₀, hc]
  set T := Real.exp (L / 4) with hTdef
  have hT4 : 4 ≤ T := by
    have := Real.add_one_le_exp (L / 4)
    linarith only [this, hL]
  have hT0 : 0 < T := by linarith only [hT4]
  obtain ⟨hR_cd, hR0, hRi⟩ := hR hK4 hε hc hτD hK4τ hα
  obtain ⟨hP_cd, hP_der⟩ := farP_derivK kind (L1 := L1) (L := L) hK4 hc0 hτD hT0 hR_cd
  -- values for `t ≤ T`
  have hP_eq : ∀ t : ℝ, 0 < t → t ≤ T →
      (farPK kind) K4 ε c L1 α L T t = (concretePhiTildeK kind) K4 ε c t (L1, α) + (L - L1) * t := by
    intro t ht htT
    unfold farPK
    have : ∫ s in (0 : ℝ)..t, farLam T s * (farRK kind) K4 ε c α s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro s hs
        rw [Set.uIcc_of_le ht.le] at hs
        simp only []
        rw [farLam_zero hT0 (hs.2.trans htT), zero_mul]
    rw [this, add_zero]
  -- the cutoff `ν = 1 - Λ_T`
  have hT2 : 1 ≤ 2 * T := by linarith only [hT4]
  obtain ⟨hΛ_cd, hΛ_bd⟩ := hcut hT2
  have hΛ_cd' : ContDiff ℝ ∞ (farLam T) := hΛ_cd
  have hν_cd : ContDiff ℝ ∞ (fun s => 1 - farLam T s) := contDiff_const.sub hΛ_cd'
  -- `W = ν R`, `|W| ≤ L/2 + 1` and `W = 0` for `t > 2T`
  have hW_zero : ∀ t : ℝ, 2 * T < t → (fun s => (1 - farLam T s) * (farRK kind) K4 ε c α s) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    intro t ht
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    rw [farLam_one hT0 (le_of_lt hu), sub_self, zero_mul]
  have hR_le : ∀ t : ℝ, 0 < t → t ≤ 2 * T → |(farRK kind) K4 ε c α t| ≤ L := by
    intro t ht htT
    have h1 := hR0 t ht
    have h2 := uctM_le_log_one_add ht
    have h3 : Real.log (1 + π * t / 2) ≤ Real.log (1 + π * T) :=
      Real.log_le_log (by positivity) (by nlinarith only [htT, Real.pi_pos])
    have h4 := farT_log_le hL
    linarith only [h1, h2, h3, h4, hL]
  have hWbd0 : ∀ t : ℝ, 0 < t → |(1 - farLam T t) * (farRK kind) K4 ε c α t| ≤ L / 2 + 1 := by
    intro t ht
    rcases le_or_gt t (2 * T) with h | h
    · have hν : |1 - farLam T t| ≤ 1 := by
        have hm : 0 ≤ fctChi (t / (2 * T)) ∧ fctChi (t / (2 * T)) ≤ 1 := fctChi_isCutoff.mem _
        unfold farLam; rw [abs_le]; constructor <;> linarith only [hm.1, hm.2]
      have h1 := hR0 t ht
      have h2 := uctM_le_log_one_add ht
      have h3 : Real.log (1 + π * t / 2) ≤ Real.log (1 + π * T) :=
        Real.log_le_log (by positivity) (by nlinarith only [h, Real.pi_pos])
      have h4 := farT_log_le hL
      rw [abs_mul]
      calc |1 - farLam T t| * |(farRK kind) K4 ε c α t| ≤ 1 * (L / 2 + 1) :=
            mul_le_mul hν (by linarith only [h1, h2, h3, h4]) (abs_nonneg _) zero_le_one
        _ = L / 2 + 1 := one_mul _
    · rw [farLam_one hT0 h.le, sub_self, zero_mul, abs_zero]; linarith only [hL]
  refine ⟨hP_cd, hP_eq, fun t ht => ?_, ?_⟩
  · rw [hP_der t ht]
    have := hWbd0 t ht
    have h2 := (abs_le.mp this).2
    linarith only [h2, hL]
  · intro k hk1 hkn t ht
    have hτ0 : t ≠ 0 := ht.ne'
    have hw_nn : 0 ≤ edgeW t ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ0).le _
    -- `P^{(k+1)} = - W^{(k)}`
    have hderiv_ev : deriv ((farPK kind) K4 ε c L1 α L T) =ᶠ[𝓝 t] fun s => L - (1 - farLam T s) * (farRK kind) K4 ε c α s := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact hP_der s hs
    have hWcd : ContDiffAt ℝ k (fun s => (1 - farLam T s) * (farRK kind) K4 ε c α s) t :=
      (hν_cd.contDiffAt.mul (hR_cd.contDiffAt (isOpen_Ioi.mem_nhds ht))).of_le (WithTop.coe_le_coe.mpr le_top)
    have hPk : iteratedDeriv (k + 1) ((farPK kind) K4 ε c L1 α L T) t =
        -iteratedDeriv k (fun s => (1 - farLam T s) * (farRK kind) K4 ε c α s) t := by
      rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq k]
      have hcd0 : ContDiffAt ℝ k (fun _ : ℝ => L) t := contDiffAt_const
      change iteratedDeriv k ((fun _ : ℝ => L) - fun s => (1 - farLam T s) * (farRK kind) K4 ε c α s) t = _
      rw [iteratedDeriv_sub hcd0 hWcd, iteratedDeriv_const]
      simp [show k ≠ 0 by omega]
    have hWk : |iteratedDeriv k (fun s => (1 - farLam T s) * (farRK kind) K4 ε c α s) t| ≤
        L * S k * edgeW t ^ (-(k : ℤ)) := by
      rcases le_or_gt t (2 * T) with h | h
      · -- Leibniz
        have hRcd : ContDiffAt ℝ k ((farRK kind) K4 ε c α) t :=
          (hR_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (WithTop.coe_le_coe.mpr le_top)
        have hνcd : ContDiffAt ℝ k (fun s => 1 - farLam T s) t :=
          hν_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
        rw [show (fun s => (1 - farLam T s) * (farRK kind) K4 ε c α s) =
          (fun s => 1 - farLam T s) * (farRK kind) K4 ε c α from rfl, iteratedDeriv_mul hνcd hRcd]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hjn : j ≤ n := hj_le.trans hkn
        -- bound for `ν^{(j)}`
        have hνj : |iteratedDeriv j (fun s => 1 - farLam T s) t| ≤ (B j + 1) * edgeW t ^ (-(j : ℤ)) := by
          have hw1 : 1 ≤ edgeW t ^ (-(j : ℤ)) := one_le_edgeW_inv hτ0 j
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
            have hm : 0 ≤ fctChi (t / (2 * T)) ∧ fctChi (t / (2 * T)) ≤ 1 := fctChi_isCutoff.mem _
            unfold farLam; rw [abs_le]; constructor <;> linarith only [hm.1, hm.2, hB0 0]
          · have hΛj : ContDiffAt ℝ j (farLam T) t := hΛ_cd'.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
            have : iteratedDeriv j (fun s => 1 - farLam T s) t = -iteratedDeriv j (farLam T) t := by
              change iteratedDeriv j ((fun _ : ℝ => (1 : ℝ)) - farLam T) t = _
              rw [iteratedDeriv_sub contDiffAt_const hΛj, iteratedDeriv_const]
              simp [hjpos.ne']
            rw [this, abs_neg]
            calc |iteratedDeriv j (farLam T) t| ≤ B j * edgeW t ^ (-(j : ℤ)) := hΛ_bd j hjn t ht
              _ ≤ (B j + 1) * edgeW t ^ (-(j : ℤ)) :=
                  mul_le_mul_of_nonneg_right (by linarith only [hB0 j]) (zpow_nonneg (edgeW_pos hτ0).le _)
        -- bound for `R^{(k-j)}`
        have hRj : |iteratedDeriv (k - j) ((farRK kind) K4 ε c α) t| ≤ L * (KR (k - j) + 1) * edgeW t ^ (-((k - j : ℕ) : ℤ)) := by
          have hwj : 0 ≤ edgeW t ^ (-((k - j : ℕ) : ℤ)) := zpow_nonneg (edgeW_pos hτ0).le _
          have hwj1 : 1 ≤ edgeW t ^ (-((k - j : ℕ) : ℤ)) := one_le_edgeW_inv hτ0 _
          rcases Nat.eq_zero_or_pos (k - j) with h0 | hpos
          · rw [h0]; simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
            have := hR_le t ht h
            nlinarith only [this, hKR0 0, hL]
          · have hb := hRi (k - j) hpos (by omega) t ht
            calc |iteratedDeriv (k - j) ((farRK kind) K4 ε c α) t| ≤ KR (k - j) * edgeW t ^ (-((k - j : ℕ) : ℤ)) := hb
              _ ≤ L * (KR (k - j) + 1) * edgeW t ^ (-((k - j : ℕ) : ℤ)) := by
                  refine mul_le_mul_of_nonneg_right ?_ hwj
                  nlinarith only [hKR0 (k - j), hL]
        have hw_eq : edgeW t ^ (-(j : ℤ)) * edgeW t ^ (-((k - j : ℕ) : ℤ)) = edgeW t ^ (-(k : ℤ)) := by
          rw [edgeW_zpow_mul hτ0]; congr 2; omega
        rw [abs_mul, abs_mul, Nat.abs_cast]
        have hch : (0 : ℝ) ≤ (Nat.choose k j : ℝ) := Nat.cast_nonneg _
        calc (Nat.choose k j : ℝ) * |iteratedDeriv j (fun s => 1 - farLam T s) t| *
              |iteratedDeriv (k - j) ((farRK kind) K4 ε c α) t|
            ≤ (Nat.choose k j : ℝ) * ((B j + 1) * edgeW t ^ (-(j : ℤ))) *
                (L * (KR (k - j) + 1) * edgeW t ^ (-((k - j : ℕ) : ℤ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hνj hch) hRj (abs_nonneg _)
                (mul_nonneg hch (mul_nonneg (by linarith only [hB0 j]) (zpow_nonneg (edgeW_pos hτ0).le _)))
          _ = L * ((Nat.choose k j : ℝ) * (B j + 1) * (KR (k - j) + 1)) *
                (edgeW t ^ (-(j : ℤ)) * edgeW t ^ (-((k - j : ℕ) : ℤ))) := by ring
          _ = _ := by rw [hw_eq]
      · rw [(hW_zero t h).iteratedDeriv_eq k]
        have h00 : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) t = 0 := by simp
        rw [h00, abs_zero]
        exact mul_nonneg (mul_nonneg (by linarith only [hL]) (hS0 k)) hw_nn
    rw [hPk, abs_neg]
    have hP'_ge : L / 4 ≤ |deriv ((farPK kind) K4 ε c L1 α L T) t| := by
      rw [hP_der t ht]
      have h2 := (abs_le.mp (hWbd0 t ht)).2
      have : L - (1 - farLam T t) * (farRK kind) K4 ε c α t ≥ L / 4 := by linarith only [h2, hL]
      exact (this).trans (le_abs_self _)
    calc |iteratedDeriv k (fun s => (1 - farLam T s) * (farRK kind) K4 ε c α s) t| ≤ L * S k * edgeW t ^ (-(k : ℤ)) := hWk
      _ = (4 * S k) * edgeW t ^ (-(k : ℤ)) * (L / 4) := by ring
      _ ≤ (4 * S k) * edgeW t ^ (-(k : ℤ)) * |deriv ((farPK kind) K4 ε c L1 α L T) t| :=
          mul_le_mul_of_nonneg_left hP'_ge (mul_nonneg (mul_nonneg (by norm_num) (hS0 k)) hw_nn)

/-! ### 5. Even extension and the shoulder-IBP phase hypotheses -/

/-- The even extension `Φ̂(τ) = P(|τ|)`. -/
noncomputable def farPhatK (kind : StripKernelChoice) (K4 ε c L1 α L T : ℝ) (τ : ℝ) : ℝ :=
  if 0 ≤ τ then (farPK kind) K4 ε c L1 α L T τ else (farPK kind) K4 ε c L1 α L T (-τ)

/-- Derivatives of an even extension: `|Φ̂^{(m)}(τ)| = |P^{(m)}(|τ|)|` for `τ ≠ 0`. -/
lemma farEven_deriv_abs {P : ℝ → ℝ} (m : ℕ) {τ : ℝ} (hτ : τ ≠ 0) :
    |iteratedDeriv m (fun s : ℝ => if 0 ≤ s then P s else P (-s)) τ| = |iteratedDeriv m P (|τ|)| := by
  rcases lt_or_gt_of_ne hτ with hneg | hpos
  · have hev : (fun s : ℝ => if 0 ≤ s then P s else P (-s)) =ᶠ[𝓝 τ] fun s => P (-s) := by
      filter_upwards [isOpen_Iio.mem_nhds hneg] with s hs
      exact ite_eq_right_iff.mpr fun h => absurd (mem_Iio.mp hs) (not_lt_of_ge h)
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_comp_neg_eq P m τ,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_neg hneg]
  · have hev : (fun s : ℝ => if 0 ≤ s then P s else P (-s)) =ᶠ[𝓝 τ] P := by
      filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
      exact ite_eq_left_iff.mpr fun h => absurd (mem_Ioi.mp hs).le h
    rw [hev.iteratedDeriv_eq m, abs_of_pos hpos]

lemma farEven_contDiffOnK (_kind : StripKernelChoice) {P : ℝ → ℝ} {N : WithTop ℕ∞} (hP : ContDiffOn ℝ N P (Ioi 0)) :
    ContDiffOn ℝ N (fun s : ℝ => if 0 ≤ s then P s else P (-s)) {τ : ℝ | τ ≠ 0} := by
  intro τ hτ
  rcases lt_or_gt_of_ne (show τ ≠ 0 from hτ) with hneg | hpos
  · have hev : (fun s : ℝ => if 0 ≤ s then P s else P (-s)) =ᶠ[𝓝 τ] fun s => P (-s) := by
      filter_upwards [isOpen_Iio.mem_nhds hneg] with s hs
      exact ite_eq_right_iff.mpr fun h => absurd (mem_Iio.mp hs) (not_lt_of_ge h)
    have hcd_neg : ContDiffAt ℝ N (fun s => P (-s)) τ :=
      (hP.contDiffAt (isOpen_Ioi.mem_nhds (neg_pos.mpr hneg))).comp τ contDiff_neg.contDiffAt
    exact (hcd_neg.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hev : (fun s : ℝ => if 0 ≤ s then P s else P (-s)) =ᶠ[𝓝 τ] P := by
      filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
      exact ite_eq_left_iff.mpr fun h => absurd (mem_Ioi.mp hs).le h
    exact ((hP.contDiffAt (isOpen_Ioi.mem_nhds hpos)).congr_of_eventuallyEq hev).contDiffWithinAt

/-- **Phase hypotheses of the shoulder IBP lemma for the far band.**  For `L ≥ 12`, `T = e^{L/4}`, the even phase
`Φ̂ = (farPhatK kind)` equals `Φ̃(·; L₁, α) + (L - L₁) t` on `(0, T]` and satisfies, on `{τ ≠ 0}`: `ContDiffOn (n+1)`,
`L/4 ≤ |Φ̂'|`, and `|Φ̂^{(k+1)}| ≤ K_k edgeW^{-k} |Φ̂'|` (`1 ≤ k ≤ n`). -/
theorem farPhase_boundsK (kind : StripKernelChoice) (n : ℕ) : ∃ (K : ℕ → ℝ) (c₀ : ℝ), (∀ k, 0 ≤ K k) ∧ 16 ≤ c₀ ∧
    ∀ {K4 ε c L1 α L : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 → 12 ≤ L →
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) ((farPhatK kind) K4 ε c L1 α L (Real.exp (L / 4))) {τ : ℝ | τ ≠ 0} ∧
      (∀ t : ℝ, 0 < t → t ≤ Real.exp (L / 4) →
        (farPhatK kind) K4 ε c L1 α L (Real.exp (L / 4)) t = (concretePhiTildeK kind) K4 ε c t (L1, α) + (L - L1) * t) ∧
      (∀ τ : ℝ, τ ≠ 0 → L / 4 ≤ |deriv ((farPhatK kind) K4 ε c L1 α L (Real.exp (L / 4))) τ|) ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ τ : ℝ, τ ≠ 0 →
        |iteratedDeriv (k + 1) ((farPhatK kind) K4 ε c L1 α L (Real.exp (L / 4))) τ| ≤
          K k * edgeW τ ^ (-(k : ℤ)) * |deriv ((farPhatK kind) K4 ε c L1 α L (Real.exp (L / 4))) τ| := by
  obtain ⟨K, c₀, hK0, hc₀, hP⟩ := (farP_boundsK kind) n
  refine ⟨K, c₀, hK0, hc₀, fun {K4 ε c L1 α L} hK4 hε hc hτD hK4τ hα hL => ?_⟩
  obtain ⟨hP_cd, hP_eq, hP_lb, hP_rel⟩ := hP hK4 hε hc hτD hK4τ hα hL
  set P := (farPK kind) K4 ε c L1 α L (Real.exp (L / 4)) with hPdef
  have hΦ : (farPhatK kind) K4 ε c L1 α L (Real.exp (L / 4)) = fun s : ℝ => if 0 ≤ s then P s else P (-s) := rfl
  have hw_abs : ∀ τ : ℝ, edgeW |τ| = edgeW τ := fun τ => by
    rcases le_or_gt 0 τ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, edgeW_neg]
  have habs_pos : ∀ τ : ℝ, τ ≠ 0 → 0 < |τ| := fun τ hτ => abs_pos.mpr hτ
  have hd1 : ∀ τ : ℝ, τ ≠ 0 → |deriv ((farPhatK kind) K4 ε c L1 α L (Real.exp (L / 4))) τ| = |deriv P (|τ|)| := by
    intro τ hτ
    have := farEven_deriv_abs (P := P) 1 hτ
    rw [iteratedDeriv_one, iteratedDeriv_one] at this
    rw [hΦ]; exact this
  refine ⟨?_, ?_, fun τ hτ => ?_, fun k hk1 hkn τ hτ => ?_⟩
  · rw [hΦ]
    exact ((farEven_contDiffOnK kind) (hP_cd.of_le (WithTop.coe_le_coe.mpr le_top)))
  · intro t ht htT
    rw [hΦ]
    simp only [ht.le, ite_true]
    exact hP_eq t ht htT
  · rw [hd1 τ hτ]
    exact (hP_lb |τ| (habs_pos τ hτ)).trans (le_abs_self _)
  · rw [hΦ, farEven_deriv_abs (P := P) (k + 1) hτ, ← hΦ, hd1 τ hτ, ← hw_abs τ]
    exact hP_rel k hk1 hkn |τ| (habs_pos τ hτ)




/-- `R(t) = m(t) + c⁻¹ θ_ε'(t) - c⁻¹ ϑ_D'(t)`, so that `Φ_L' = L - R`. -/
noncomputable def farR (K4 ε c α : ℝ) (t : ℝ) : ℝ :=
  farRK StripKernelChoice.star K4 ε c α t


/-- Smoothness and symbol bounds of `R` on `(0, ∞)`. -/
lemma farR_bounds (n : ℕ) : ∃ (K : ℕ → ℝ) (c₀ : ℝ), (∀ k, 0 ≤ K k) ∧ 16 ≤ c₀ ∧
    ∀ {K4 ε c α : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
      ContDiffOn ℝ ∞ (farR K4 ε c α) (Ioi 0) ∧
      (∀ t : ℝ, 0 < t → |farR K4 ε c α t| ≤ uctM t + 1) ∧
      ∀ i, 1 ≤ i → i ≤ n → ∀ t : ℝ, 0 < t → |iteratedDeriv i (farR K4 ε c α) t| ≤ K i * edgeW t ^ (-(i : ℤ)) :=
  farR_boundsK StripKernelChoice.star n


/-- The modified phase on `t ≥ 0`: `P = Φ̃ + (L - L₁) t + ∫₀^t Λ_T R`, so that `P' = L - (1 - Λ_T) R`. -/
noncomputable def farP (K4 ε c L1 α L T : ℝ) (t : ℝ) : ℝ :=
  farPK StripKernelChoice.star K4 ε c L1 α L T t


/-- Properties of `P` on `(0, ∞)`. -/
lemma farP_deriv {K4 ε c L1 α L T : ℝ} (hK4 : 1 ≤ K4) (hc : 0 < c)
    (hτD : c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose) (hT : 0 < T)
    (hR : ContDiffOn ℝ ∞ (farR K4 ε c α) (Ioi 0)) :
    ContDiffOn ℝ ∞ (farP K4 ε c L1 α L T) (Ioi 0) ∧
    ∀ t : ℝ, 0 < t → deriv (farP K4 ε c L1 α L T) t = L - (1 - farLam T t) * farR K4 ε c α t :=
  farP_derivK StripKernelChoice.star hK4 hc hτD hT hR


lemma farP_bounds (n : ℕ) : ∃ (K : ℕ → ℝ) (c₀ : ℝ), (∀ k, 0 ≤ K k) ∧ 16 ≤ c₀ ∧
    ∀ {K4 ε c L1 α L : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 → 12 ≤ L →
      ContDiffOn ℝ ∞ (farP K4 ε c L1 α L (Real.exp (L / 4))) (Ioi 0) ∧
      (∀ t : ℝ, 0 < t → t ≤ Real.exp (L / 4) →
        farP K4 ε c L1 α L (Real.exp (L / 4)) t = concretePhiTilde K4 ε c t (L1, α) + (L - L1) * t) ∧
      (∀ t : ℝ, 0 < t → L / 4 ≤ deriv (farP K4 ε c L1 α L (Real.exp (L / 4))) t) ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ t : ℝ, 0 < t →
        |iteratedDeriv (k + 1) (farP K4 ε c L1 α L (Real.exp (L / 4))) t| ≤
          K k * edgeW t ^ (-(k : ℤ)) * |deriv (farP K4 ε c L1 α L (Real.exp (L / 4))) t| :=
  farP_boundsK StripKernelChoice.star n


/-- The even extension `Φ̂(τ) = P(|τ|)`. -/
noncomputable def farPhat (K4 ε c L1 α L T : ℝ) (τ : ℝ) : ℝ :=
  farPhatK StripKernelChoice.star K4 ε c L1 α L T τ


lemma farEven_contDiffOn {P : ℝ → ℝ} {N : WithTop ℕ∞} (hP : ContDiffOn ℝ N P (Ioi 0)) :
    ContDiffOn ℝ N (fun s : ℝ => if 0 ≤ s then P s else P (-s)) {τ : ℝ | τ ≠ 0} :=
  farEven_contDiffOnK StripKernelChoice.star hP


theorem farPhase_bounds (n : ℕ) : ∃ (K : ℕ → ℝ) (c₀ : ℝ), (∀ k, 0 ≤ K k) ∧ 16 ≤ c₀ ∧
    ∀ {K4 ε c L1 α L : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 → 12 ≤ L →
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (farPhat K4 ε c L1 α L (Real.exp (L / 4))) {τ : ℝ | τ ≠ 0} ∧
      (∀ t : ℝ, 0 < t → t ≤ Real.exp (L / 4) →
        farPhat K4 ε c L1 α L (Real.exp (L / 4)) t = concretePhiTilde K4 ε c t (L1, α) + (L - L1) * t) ∧
      (∀ τ : ℝ, τ ≠ 0 → L / 4 ≤ |deriv (farPhat K4 ε c L1 α L (Real.exp (L / 4))) τ|) ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ τ : ℝ, τ ≠ 0 →
        |iteratedDeriv (k + 1) (farPhat K4 ε c L1 α L (Real.exp (L / 4))) τ| ≤
          K k * edgeW τ ^ (-(k : ℤ)) * |deriv (farPhat K4 ε c L1 α L (Real.exp (L / 4))) τ| :=
  farPhase_boundsK StripKernelChoice.star n


/-- info: 'FormalResearch.SignUncertainty.farPhase_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farPhase_bounds
end FormalResearch.SignUncertainty
