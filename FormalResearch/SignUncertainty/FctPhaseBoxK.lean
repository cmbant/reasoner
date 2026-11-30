/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctConcreteCfu
public import FormalResearch.SignUncertainty.FctInnerCoord
public import FormalResearch.SignUncertainty.FctInnerB1
public import FormalResearch.SignUncertainty.FctWarpZero
public import FormalResearch.SignUncertainty.FctWarpAdmiss
public import FormalResearch.SignUncertainty.FctLeftEdgeBound
public import FormalResearch.SignUncertainty.CtBoasFreeze
public import FormalResearch.SignUncertainty.UctSeedEdgeKW
public import FormalResearch.SignUncertainty.FctPhaseDerivK

/-!
# FctPhaseBoxK: Kind-indexed instantiation of `FctPhaseBox` for `concretePhiTildeK kind` (`fct:warp-asymp`, `fct:inner-symbols` (b1))

`concretePhaseBoxK_exist kind`: the box of `concretePhaseBox_exist` for the compensated phase of kind `kind`. The `.star` instance is `concretePhaseBox_exist` in `FctInnerPhase`.
-/
@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctPhiKill
open FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

set_option maxHeartbeats 400000 in
/-- **Instantiation of `FctPhaseBox` and `(b1)` data** for `concretePhiTildeK kind K4 ε c`,
with all structural constants `(ellMin, τ_lim_box)` independent of `(K4, ε, c)` for `K4 τ₁² ≤ 1`. -/
theorem concretePhaseBoxK_exist (kind : StripKernelChoice) :
    ∃ (M_cfu cV C0 ellMin τ_lim_box : ℝ),
      0 ≤ M_cfu ∧ 0 ≤ cV ∧ 0 ≤ C0 ∧ 0 < ellMin ∧ 0 < τ_lim_box ∧ τ_lim_box ≤ 1 / 20 ∧
      ∀ {K4 ε c : ℝ}, 1 ≤ K4 → (ε = 1 ∨ ε = -1) → 0 < c →
        let τ₁ := c ^ (-(1 / 4 : ℝ))
        τ₁ ≤ τ_lim_box → K4 * τ₁ ^ 2 ≤ 1 →
        ∃ (T : CfuTheta) (B d : ℝ × ℝ × ℝ → ℝ) (R Z : (ℝ × ℝ × ℝ) × ℝ → ℝ) (S : ChartSetup (ℝ × ℝ × ℝ)),
          T.M = M_cfu ∧ T.mt = concreteMt ∧ T.θt = concreteThetaT ε ∧
          S.Ω = OmT τ₁ ∧ S.ℓ = (fun p : ℝ × ℝ × ℝ => p.1) ∧ S.r = T.r τ₁ K4 ∧
          S.ε = C0 * τ₁ ^ 2 ∧ S.cV = cV ∧
          S.B = B ∧ S.d = d ∧ S.R = R ∧ S.Z = Z ∧
          (∀ {lam L1 α x : ℝ}, 0 ≤ x → x ≤ 2.4 →
            τ₁ ^ 3 * (x * ((L1 - ctTheta1 ε / c) / τ₁ ^ 2 - π ^ 2 / 36 * x ^ 2 +
              T.r τ₁ K4 (((L1 - ctTheta1 ε / c) / τ₁ ^ 2, lam, α), x ^ 2))) =
              concretePhiLambdaK kind K4 ε c lam (τ₁ * x) L1 α) ∧
          FctPhaseBox (concretePhiTildeK kind K4 ε c) (concretePhaseDom ellMin ε c) (concreteTau0 ε c S) ∧
          (∀ p ∈ concretePhaseDom ellMin ε c,
            let q := (concreteEll1 ε c p.1, (1 : ℝ), p.2)
            concreteTau0 ε c S p < 2 * τ₁ ∧
            S.A q ∈ Ioo (0 : ℝ) 2.9 ∧
            fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S) p = τ₁ ^ 2 * S.A q ∧
            fderiv ℝ (fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S)) p (1, 0) =
              S.V (q, S.A q) ∧
            fderiv ℝ (fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S)) p (0, 1) =
              c⁻¹ * fctThetaD (vAlpha 1 τ₁) (concreteTau0 ε c S p) /
                Real.sqrt (fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S) p)) := by
  obtain ⟨M_cfu, cB, cd, cR, cD, cZ, cV, C0, τ_lim_cfu, hM0, hcB, hcd, hcR, hcD, hcZ, hcV, hC0,
    hτlim_pos, hτlim_le, hcfu⟩ := concrete_cfu_existK kind
  let τD := (fct_comp_D_part1 kind).choose
  obtain ⟨hτD_pos, hτD_le, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    (fct_comp_D_part1 kind).choose_spec
  obtain ⟨Cθ, hCθ0, hθ'⟩ := ct_outer_theta_deriv_bound
  obtain ⟨Dv, τv, hDv0, hτv0, hv_bd⟩ := concrete_thetaD_deriv_bdK kind
  obtain ⟨δQ, hδQ0, hδQ14, hmQ_ge⟩ := mQ_ge_point8
  set ellMin : ℝ := 2 * (cB * C0 + 1) with hellMin
  have hellMin_pos : 0 < ellMin := by positivity
  set D1 : ℝ := |ctTheta1 1| + |ctTheta1 (-1)| + Cθ + Dv
  have hD1_0 : 0 ≤ D1 := by positivity
  -- Ensure `τ_lim_box` satisfies all smallness conditions cleanly
  set τ_ell : ℝ := (2 * ellMin + 1) ^ (-(1 / 2 : ℝ))
  set τ_D1 : ℝ := (10 * (D1 + 1))⁻¹
  set τ_lim_box : ℝ := min (min τ_lim_cfu (min τD τv)) (min (min (δQ / 2) τ_ell) τ_D1)
  have hτ_ell0 : 0 < τ_ell := Real.rpow_pos_of_pos (by positivity) _
  have hτ_D10 : 0 < τ_D1 := by positivity
  have hτlim_box_pos : 0 < τ_lim_box := by positivity
  have hτlim_box_le : τ_lim_box ≤ 1 / 20 := ((min_le_left _ _).trans (min_le_left _ _)).trans hτlim_le
  refine ⟨M_cfu, cV, C0, ellMin, τ_lim_box, hM0, hcV, hC0, hellMin_pos, hτlim_box_pos, hτlim_box_le, ?_⟩
  intro K4 ε c hK4 hε hc τ₁ hτ₁_box hK4t
  have hτ₁_pos : 0 < τ₁ := Real.rpow_pos_of_pos hc _
  have hτ₁_cfu : τ₁ ≤ τ_lim_cfu := hτ₁_box.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ₁_τD : τ₁ ≤ τD := hτ₁_box.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ₁_τv : τ₁ ≤ τv := hτ₁_box.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hτ₁_δQ : τ₁ ≤ δQ / 2 := hτ₁_box.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hτ₁_ell : τ₁ ≤ τ_ell := hτ₁_box.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hτ₁_D1 : τ₁ ≤ τ_D1 := hτ₁_box.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτ₁_1 : τ₁ ≤ 1 := (hτ₁_cfu.trans hτlim_le).trans (by norm_num)
  have hτsq_eq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hcτ : τ₁ ^ 4 * c = 1 := by
    have : τ₁ ^ 4 = c⁻¹ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num [Real.rpow_neg_one]
    rw [this]; field_simp
  have hcinv : c⁻¹ = τ₁ ^ 4 := by
    calc c⁻¹ = τ₁ ^ 4 * c * c⁻¹ := by rw [hcτ, one_mul]
      _ = τ₁ ^ 4 := by field_simp [hc.ne']
  have hτ₁_sq_ell : ellMin * τ₁ ^ 2 ≤ 1 / 2 := by
    have h1 : τ₁ ^ 2 ≤ τ_ell ^ 2 := pow_le_pow_left₀ hτ₁_pos.le hτ₁_ell 2
    have h2 : τ_ell ^ 2 = (2 * ellMin + 1)⁻¹ := by
      simp only [τ_ell]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num [Real.rpow_neg_one]
    rw [h2] at h1
    have hpos : (0 : ℝ) < 2 * ellMin + 1 := by positivity
    calc ellMin * τ₁ ^ 2 ≤ ellMin * (2 * ellMin + 1)⁻¹ := mul_le_mul_of_nonneg_left h1 hellMin_pos.le
      _ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num)]; linarith
  have hτ₁_D1_10 : D1 * τ₁ ≤ 1 / 10 := by
    have hpos : (0 : ℝ) < 10 * (D1 + 1) := by positivity
    calc D1 * τ₁ ≤ (D1 + 1) * τ_D1 := mul_le_mul (by linarith) hτ₁_D1 hτ₁_pos.le (by positivity)
      _ = 1 / 10 := by simp only [τ_D1]; field_simp [hpos.ne']
  obtain ⟨T, hTM, hTmt, hTθt, hT_id, B, d, R, Z, S, hSΩ, hSℓ, hSr, hSε, hcBs, hcds, hcRs, hcDs, hcZs, hcVs,
    hSB, hSd, hSR, hSZ, hout⟩ := hcfu hK4 hε hc hτ₁_cfu hK4t
  refine ⟨T, B, d, R, Z, S, hTM, hTmt, hTθt, hSΩ, hSℓ, hSr, hSε, hcVs, hSB, hSd, hSR, hSZ, hT_id, ?_⟩
  -- Shared geometric facts for `p ∈ concretePhaseDom ellMin ε c`
  have hp_facts : ∀ p ∈ concretePhaseDom ellMin ε c,
      let q := (concreteEll1 ε c p.1, (1 : ℝ), p.2)
      q ∈ S.Ω ∧ 0 < S.B q ∧ S.B q < 3.2 ∧ S.A q ∈ Ioo (0 : ℝ) 2.9 ∧
        0 < S.Z (q, S.A q) ∧ S.Z (q, S.A q) < 4 ∧
        0 < concreteTau0 ε c S p ∧ concreteTau0 ε c S p < 2 * τ₁ := by
    intro p hp q
    have hqOm : q ∈ OmT τ₁ := concreteEll1_mem_OmT hc hellMin_pos.le hp
    have hqΩ : q ∈ S.Ω := hSΩ ▸ hqOm
    have hB_est : |S.B q - 12 / π ^ 2 * S.ℓ q| ≤ cB * C0 * τ₁ ^ 2 := by
      have h1 := JB.apply_le hout.1.2 hqOm
      rw [← hSB, ← hSℓ] at h1
      exact h1.trans_eq (mul_assoc _ _ _).symm
    have hℓ_eq : S.ℓ q = concreteEll1 ε c p.1 := by simp [hSℓ, q]
    have hB_abs := abs_le.mp (hℓ_eq ▸ hB_est)
    have hℓ_lo : ellMin * τ₁ ^ 2 < concreteEll1 ε c p.1 := by rw [hτsq_eq]; exact hp.1
    have hℓ_hi : concreteEll1 ε c p.1 < 2.55 := hp.2.1
    have hpi_lo : (3.14 : ℝ) < π := Real.pi_gt_d2
    have hpi_hi : π < (3.15 : ℝ) := Real.pi_lt_d2
    have hpi2_hi : π ^ 2 < 10 := by nlinarith only [Real.pi_pos, hpi_hi]
    have hpi2_lo : 9.8 < π ^ 2 := by nlinarith only [hpi_lo]
    have hc12_lo : (1.2 : ℝ) < 12 / π ^ 2 := by
      rw [lt_div_iff₀ (pow_pos Real.pi_pos 2)]; nlinarith only [hpi2_hi]
    have hc12_hi : 12 / π ^ 2 < (1.23 : ℝ) := by
      rw [div_lt_iff₀ (pow_pos Real.pi_pos 2)]; nlinarith only [hpi2_lo]
    have hB_pos : 0 < S.B q := by
      have h1 : 1.2 * (ellMin * τ₁ ^ 2) < 12 / π ^ 2 * concreteEll1 ε c p.1 :=
        mul_lt_mul'' hc12_lo hℓ_lo (by norm_num) (mul_nonneg hellMin_pos.le (sq_nonneg _))
      have h2 : 12 / π ^ 2 * concreteEll1 ε c p.1 - cB * C0 * τ₁ ^ 2 ≤ S.B q := by
        linarith only [hB_abs.1]
      have h3 : cB * C0 * τ₁ ^ 2 < 1.2 * (ellMin * τ₁ ^ 2) := by
        have hsq : 0 < τ₁ ^ 2 := sq_pos_of_pos hτ₁_pos
        have hm0 : 0 ≤ cB * C0 := mul_nonneg hcB hC0
        calc cB * C0 * τ₁ ^ 2 < (1.2 * 2 * (cB * C0 + 1)) * τ₁ ^ 2 :=
            mul_lt_mul_of_pos_right (by linarith only [hm0]) hsq
          _ = 1.2 * (ellMin * τ₁ ^ 2) := by rw [hellMin]; ring
      linarith only [h1, h2, h3]
    have hB_hi : S.B q < 3.2 := by
      have hcB_small : cB * C0 * τ₁ ^ 2 ≤ 1 / 100 := by
        simpa only [hcBs, hSε, ← mul_assoc] using S.hcB
      have hℓ_pos : 0 ≤ concreteEll1 ε c p.1 :=
        (mul_nonneg hellMin_pos.le (sq_nonneg _)).trans hℓ_lo.le
      have h1 : 12 / π ^ 2 * concreteEll1 ε c p.1 < 1.23 * 2.55 :=
        mul_lt_mul'' hc12_hi hℓ_hi (by positivity) hℓ_pos
      linarith only [hB_abs.2, h1, hcB_small]
    have hd_bnd : |S.d q - dStar| ≤ 1 / 100 := by
      have h1 := JB.apply_le hout.2.2.1.2 hqOm
      rw [← hSd] at h1
      have hcd_small : cd * (C0 * τ₁ ^ 2) ≤ 1 / 100 := by
        simpa only [hcds, hSε] using S.hcd
      exact h1.trans hcd_small
    have hd_abs := abs_le.mp hd_bnd
    have hd_lo : (0.92 : ℝ) ≤ S.d q := by
      linarith only [hd_abs.1, dStar_bounds.1]
    have hd_hi : S.d q ≤ (0.95 : ℝ) := by
      linarith only [hd_abs.2, dStar_bounds.2]
    have hA_pos : 0 < S.A q := by
      unfold ChartSetup.A; positivity
    have hA_hi : S.A q < 2.9 := by
      unfold ChartSetup.A
      have hd2 : S.d q ^ 2 ≤ 0.9025 := by nlinarith only [hd_lo, hd_hi]
      nlinarith only [hB_pos, hB_hi, hd2]
    have hAY : (q, S.A q) ∈ S.Ω ×ˢ Yint := ⟨hqΩ, by constructor <;> linarith only [hA_pos, hA_hi]⟩
    have hZ_D : S.Z (q, S.A q) * S.D (q, S.Z (q, S.A q)) ^ 2 = S.A q := S.Z_D hAY
    have hZ_mem : S.Z (q, S.A q) ∈ Ioo (-1 : ℝ) 6 := S.Z_mem hAY
    have hD_bnd := S.D_bounds (q := (q, S.Z (q, S.A q))) ⟨hqΩ, hZ_mem⟩
    have hD_pos : 0 < S.D (q, S.Z (q, S.A q)) := by linarith only [hD_bnd.1]
    have hZ_pos : 0 < S.Z (q, S.A q) := by nlinarith only [sq_pos_of_pos hD_pos, hZ_D, hA_pos]
    have hZ_hi : S.Z (q, S.A q) < 4 := by
      have hD2 : (0.92 : ℝ) ^ 2 ≤ S.D (q, S.Z (q, S.A q)) ^ 2 := by nlinarith only [hD_bnd.1]
      nlinarith only [hZ_pos, hA_hi, hZ_D, hD2]
    have htau0_pos : 0 < concreteTau0 ε c S p := by
      unfold concreteTau0; exact mul_pos hτ₁_pos (Real.sqrt_pos.mpr hZ_pos)
    have htau0_hi : concreteTau0 ε c S p < 2 * τ₁ := by
      unfold concreteTau0
      have hsq : Real.sqrt (S.Z (q, S.A q)) < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num; exact hZ_hi
      nlinarith only [hτ₁_pos, hsq]
    exact ⟨hqΩ, hB_pos, hB_hi, ⟨hA_pos, hA_hi⟩, hZ_pos, hZ_hi, htau0_pos, htau0_hi⟩
  -- Key scaled identity and derivative for `0 < τ ≤ 2.4 τ₁`
  have hPhi_chart : ∀ p ∈ concretePhaseDom ellMin ε c, ∀ {τ : ℝ}, 0 < τ → τ ≤ 2.4 * τ₁ →
      let q := (concreteEll1 ε c p.1, (1 : ℝ), p.2)
      let x := τ / τ₁
      let W := x * S.D (q, x ^ 2)
      concretePhiTildeK kind K4 ε c τ p = τ₁ ^ 3 * (S.A q * W - W ^ 3 / 3) := by
    intro p _ τ hτ0 hτ24 q x W
    have hx0 : 0 ≤ x := (div_pos hτ0 hτ₁_pos).le
    have hx24 : x ≤ 2.4 := (div_le_iff₀ hτ₁_pos).mpr hτ24
    have hqΩ : q ∈ S.Ω := by
      rw [hSΩ]; exact concreteEll1_mem_OmT hc hellMin_pos.le (by assumption)
    have hx2_mem : x ^ 2 ∈ Ioo (-1 : ℝ) 6 := by
      constructor
      · linarith only [sq_nonneg x]
      · have hsq24 : x ^ 2 ≤ 2.4 ^ 2 := by nlinarith only [hx0, hx24]
        linarith only [hsq24]
    have h1 := hT_id (lam := 1) (L1 := p.1) (α := p.2) hx0 hx24
    have hτx : τ₁ * x = τ := mul_div_cancel₀ τ hτ₁_pos.ne'
    have h2 := S.hid (q := (q, x ^ 2)) ⟨hqΩ, hx2_mem⟩
    rw [hSℓ, hSr] at h2
    have h1' : τ₁ ^ 3 * (x * (concreteEll1 ε c p.1 - π ^ 2 / 36 * x ^ 2 + T.r τ₁ K4 (q, x ^ 2))) =
        concretePhiLambdaK kind K4 ε c 1 τ p.1 p.2 := by
      rw [← hτx]
      dsimp only [q]
      unfold concreteEll1
      exact h1
    unfold concretePhiTildeK
    rw [← h1', h2]
    dsimp only [W]
    ring
  -- Formula for `W'(x) ≥ 0.84` on `0 ≤ x ≤ 2`
  have hW_deriv : ∀ p ∈ concretePhaseDom ellMin ε c,
      let q := (concreteEll1 ε c p.1, (1 : ℝ), p.2)
      let W : ℝ → ℝ := fun x => x * S.D (q, x ^ 2)
      ∀ x ∈ Ioo (-0.5 : ℝ) 2.2,
        HasDerivAt W (S.D (q, x ^ 2) + 2 * x ^ 2 * fderiv ℝ S.D (q, x ^ 2) (0, 1)) x ∧
        (0 ≤ x → x ≤ 2 → 0.84 ≤ S.D (q, x ^ 2) + 2 * x ^ 2 * fderiv ℝ S.D (q, x ^ 2) (0, 1)) := by
    intro p hp q W x hx
    have hqΩ : q ∈ S.Ω := (hp_facts p hp).1
    have hx2_mem : x ^ 2 ∈ Ioo (-1 : ℝ) 6 := by
      have habs : |x| < 2.2 := abs_lt.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
      have h1 : x ^ 2 < 4.84 := by nlinarith only [habs, sq_abs x, abs_nonneg x]
      exact ⟨by linarith only [sq_nonneg x], by linarith only [h1]⟩
    have hO : IsOpen (S.Ω ×ˢ Ioo (-1 : ℝ) 6) := S.hΩ.prod isOpen_Ioo
    have hD_at : DifferentiableAt ℝ S.D (q, x ^ 2) :=
      S.D_diff.differentiableAt (hO.mem_nhds ⟨hqΩ, hx2_mem⟩)
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x :=
      (hasDerivAt_pow 2 x).congr_deriv (by simp [pow_one])
    have hpair : HasDerivAt (fun u : ℝ => (q, u ^ 2)) (0, 2 * x) x :=
      (hasDerivAt_const x q).prodMk hsq
    have hcomp : HasDerivAt (fun u : ℝ => S.D (q, u ^ 2)) (fderiv ℝ S.D (q, x ^ 2) (0, 1) * (2 * x)) x :=
      (hD_at.hasFDerivAt.comp_hasDerivAt x hpair).congr_deriv (by
        have hsmul : ((0 : ℝ × ℝ × ℝ), 2 * x) = (2 * x) • ((0 : ℝ × ℝ × ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hsmul, map_smul, smul_eq_mul, mul_comm])
    have hW := (hasDerivAt_id x).mul hcomp
    refine ⟨hW.congr_deriv (by dsimp only [id_eq]; ring), fun hx0 hx2 => ?_⟩
    have hDb := (S.D_bounds (q := (q, x ^ 2)) ⟨hqΩ, hx2_mem⟩).1
    have hDz := abs_le.mp (S.Dz_bound (q := (q, x ^ 2)) ⟨hqΩ, hx2_mem⟩)
    have hx2_4 : x ^ 2 ≤ 4 := by nlinarith only [hx0, hx2]
    have hmul : -(1 / 100 : ℝ) * (2 * 4) ≤ 2 * x ^ 2 * fderiv ℝ S.D (q, x ^ 2) (0, 1) := by
      nlinarith only [sq_nonneg x, hx2_4, hDz.1, hDz.2]
    linarith only [hDb, hmul]
  -- Formula for `fctPhTau` on `(0, 2.1 * τ₁)` via `W(x) = x S.D(q, x²)`
  have hPhTau_chart : ∀ p ∈ concretePhaseDom ellMin ε c, ∀ {τ : ℝ}, 0 < τ → τ < 2.1 * τ₁ →
      let q := (concreteEll1 ε c p.1, (1 : ℝ), p.2)
      let x := τ / τ₁
      fctPhTau (concretePhiTildeK kind K4 ε c) τ p =
        τ₁ ^ 2 * (S.A q - (x * S.D (q, x ^ 2)) ^ 2) *
          (S.D (q, x ^ 2) + 2 * x ^ 2 * fderiv ℝ S.D (q, x ^ 2) (0, 1)) := by
    intro p hp τ hτ0 hτ21 q x
    have hO : IsOpen (Ioo (0 : ℝ) (2.1 * τ₁)) := isOpen_Ioo
    have hev : (fun u : ℝ => concretePhiTildeK kind K4 ε c u p) =ᶠ[𝓝 τ]
        fun u => τ₁ ^ 3 * (S.A q * ((u / τ₁) * S.D (q, (u / τ₁) ^ 2)) -
          ((u / τ₁) * S.D (q, (u / τ₁) ^ 2)) ^ 3 / 3) := by
      filter_upwards [hO.mem_nhds ⟨hτ0, hτ21⟩] with u hu
      exact hPhi_chart p hp hu.1 (by linarith only [hu.2, hτ₁_pos])
    have hx_pos : 0 < x := div_pos hτ0 hτ₁_pos
    have hx_lt21 : x < 2.1 := (div_lt_iff₀ hτ₁_pos).mpr hτ21
    have hx_mem : x ∈ Ioo (-0.5 : ℝ) 2.2 := ⟨by linarith only [hx_pos], by linarith only [hx_lt21]⟩
    have hW_at := (hW_deriv p hp x hx_mem).1
    set Wx := x * S.D (q, x ^ 2)
    set Wx' := S.D (q, x ^ 2) + 2 * x ^ 2 * fderiv ℝ S.D (q, x ^ 2) (0, 1)
    have hW_τ : HasDerivAt (fun u : ℝ => (u / τ₁) * S.D (q, (u / τ₁) ^ 2)) (Wx' * τ₁⁻¹) τ := by
      have hc := hW_at.comp τ ((hasDerivAt_id τ).div_const τ₁)
      dsimp only [Function.comp_def, id_eq] at hc
      exact hc.congr_deriv (by ring)
    have hP_at : HasDerivAt (fun u => τ₁ ^ 3 * (S.A q * ((u / τ₁) * S.D (q, (u / τ₁) ^ 2)) -
        ((u / τ₁) * S.D (q, (u / τ₁) ^ 2)) ^ 3 / 3))
        (τ₁ ^ 3 * (S.A q * (Wx' * τ₁⁻¹) - Wx ^ 2 * (Wx' * τ₁⁻¹))) τ := by
      have hcube : HasDerivAt (fun u => ((u / τ₁) * S.D (q, (u / τ₁) ^ 2)) ^ 3 / 3)
          (3 * Wx ^ 2 * (Wx' * τ₁⁻¹) / 3) τ :=
        ((hW_τ.pow 3).div_const 3).congr_deriv (by dsimp only [Wx]; ring)
      exact (((hW_τ.const_mul (S.A q)).sub hcube).const_mul (τ₁ ^ 3)).congr_deriv (by ring)
    have hd_phi : HasDerivAt (fun u => concretePhiTildeK kind K4 ε c u p)
        (fctPhTau (concretePhiTildeK kind K4 ε c) τ p) τ := by
      have hd_p := concretePhiTildeK_hasFDerivAt kind (ε := ε) hK4 hc hτ₁_τD hτ0 p
      have hτp : HasDerivAt (fun u : ℝ => (u, p)) ((1 : ℝ), (0 : ℝ × ℝ)) τ :=
        (hasDerivAt_id τ).prodMk (hasDerivAt_const τ p)
      have hc' := hd_p.comp_hasDerivAt τ hτp
      unfold fctPhTau
      rw [hd_p.fderiv]
      exact hc'
    rw [(hd_phi.congr_of_eventuallyEq hev.symm).unique hP_at]
    change τ₁ ^ 3 * (S.A q * (Wx' * τ₁⁻¹) - Wx ^ 2 * (Wx' * τ₁⁻¹)) = τ₁ ^ 2 * (S.A q - Wx ^ 2) * Wx'
    field_simp [hτ₁_pos.ne']
  -- Package `box : FctPhaseBox ...`
  have hbox : FctPhaseBox (concretePhiTildeK kind K4 ε c) (concretePhaseDom ellMin ε c) (concreteTau0 ε c S) :=
    { isOpen := isOpen_concretePhaseDom ellMin ε c
      smooth := (concretePhiLambda_contDiffOnK kind hK4 hc hτ₁_τD).mono
        (Set.prod_mono Subset.rfl (Set.subset_univ _))
      dL := fun τ hτ p _ => by
        have hd := concretePhiTildeK_hasFDerivAt kind (ε := ε) hK4 hc hτ₁_τD hτ p
        rw [hd.fderiv]
        change (_ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          τ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
          _ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, (1, 0)) = τ
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
          mul_zero, mul_one, zero_add, add_zero]
      pos := fun p hp => (hp_facts p hp).2.2.2.2.2.2.1
      crit := fun p hp => by
        set q := (concreteEll1 ε c p.1, (1 : ℝ), p.2)
        set τ₀ := concreteTau0 ε c S p
        obtain ⟨hqΩ, _, _, hA_mem, hZ_pos, _, hτ0_pos, hτ0_2⟩ := hp_facts p hp
        rw [hPhTau_chart p hp hτ0_pos (by linarith only [hτ0_2, hτ₁_pos])]
        have hτZ : (τ₀ / τ₁) ^ 2 = S.Z (q, S.A q) := by
          dsimp only [τ₀]; unfold concreteTau0
          rw [mul_div_cancel_left₀ _ hτ₁_pos.ne', Real.sq_sqrt hZ_pos.le]
        have hW0_sq : ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) ^ 2 = S.A q := by
          calc ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) ^ 2
              = (τ₀ / τ₁) ^ 2 * S.D (q, (τ₀ / τ₁) ^ 2) ^ 2 := by ring
            _ = S.Z (q, S.A q) * S.D (q, S.Z (q, S.A q)) ^ 2 := by rw [hτZ]
            _ = S.A q := S.Z_D ⟨hqΩ, by constructor <;> linarith only [hA_mem.1, hA_mem.2]⟩
        rw [hW0_sq, sub_self, mul_zero, zero_mul]
      nondeg := fun p hp => by
        set q := (concreteEll1 ε c p.1, (1 : ℝ), p.2)
        set τ₀ := concreteTau0 ε c S p
        obtain ⟨hqΩ, _, _, hA_mem, hZ_pos, _, hτ0_pos, hτ0_2⟩ := hp_facts p hp
        have hO : IsOpen (Ioo (0 : ℝ) (2.1 * τ₁)) := isOpen_Ioo
        have hmem : τ₀ ∈ Ioo (0 : ℝ) (2.1 * τ₁) := ⟨hτ0_pos, by linarith only [hτ0_2, hτ₁_pos]⟩
        have hx0_mem : τ₀ / τ₁ ∈ Ioo (-0.5 : ℝ) 2.2 :=
          ⟨by have h0x := div_pos hτ0_pos hτ₁_pos; linarith only [h0x],
           by have h2x : τ₀ / τ₁ < 2 := (div_lt_iff₀ hτ₁_pos).mpr hτ0_2; linarith only [h2x]⟩
        have hW_at := (hW_deriv p hp (τ₀ / τ₁) hx0_mem).1
        have hW'_ge := (hW_deriv p hp (τ₀ / τ₁) hx0_mem).2
          (div_pos hτ0_pos hτ₁_pos).le ((div_lt_iff₀ hτ₁_pos).mpr hτ0_2).le
        have hW_τ := hW_at.comp τ₀ ((hasDerivAt_id τ₀).div_const τ₁)
        set W : ℝ → ℝ := fun u => (u / τ₁) * S.D (q, (u / τ₁) ^ 2)
        set W' : ℝ → ℝ := fun u => S.D (q, (u / τ₁) ^ 2) + 2 * (u / τ₁) ^ 2 * fderiv ℝ S.D (q, (u / τ₁) ^ 2) (0, 1)
        have hW'_diff : DifferentiableAt ℝ W' τ₀ := by
          have hOD : IsOpen (S.Ω ×ˢ Ioo (-1 : ℝ) 6) := S.hΩ.prod isOpen_Ioo
          have hD_cd : ContDiffOn ℝ 16 S.D (S.Ω ×ˢ Ioo (-1 : ℝ) 6) :=
            (S.out.2.2.2.2.2.2.1.1.add (contDiffOn_const (c := dStar))).congr
              fun y _ => by simp [ChartSetup.D]
          have hf_cd : ContDiffOn ℝ 15 (fun z : ℝ => fderiv ℝ S.D (q, z) (0, 1)) (Ioo (-1 : ℝ) 6) := by
            have hfd : ContDiffOn ℝ 15 (fun y => fderiv ℝ S.D y) (S.Ω ×ˢ Ioo (-1 : ℝ) 6) :=
              hD_cd.fderiv_of_isOpen hOD (by norm_num)
            have hline : ContDiffOn ℝ 15 (fun z : ℝ => (q, z)) (Ioo (-1 : ℝ) 6) :=
              contDiffOn_const.prodMk contDiffOn_id
            exact (hfd.comp hline fun z hz => ⟨hqΩ, hz⟩).clm_apply contDiffOn_const
          have hz0_mem : (τ₀ / τ₁) ^ 2 ∈ Ioo (-1 : ℝ) 6 := by
            have h0x : 0 < τ₀ / τ₁ := div_pos hτ0_pos hτ₁_pos
            have h2x : τ₀ / τ₁ < 2 := (div_lt_iff₀ hτ₁_pos).mpr hτ0_2
            have h1 : (τ₀ / τ₁) ^ 2 < 4 := by nlinarith only [h0x, h2x]
            exact ⟨by linarith only [sq_nonneg (τ₀ / τ₁)], by linarith only [h1]⟩
          have hDz_at := (hf_cd.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hz0_mem)
          have hD_at := (hD_cd.differentiableOn (by norm_num)).differentiableAt
            (hOD.mem_nhds (show ((q, (τ₀ / τ₁) ^ 2)) ∈ S.Ω ×ˢ Ioo (-1 : ℝ) 6 from ⟨hqΩ, hz0_mem⟩))
          have hq_sq : DifferentiableAt ℝ (fun u : ℝ => (q, (u / τ₁) ^ 2)) τ₀ :=
            (differentiableAt_const _).prodMk ((differentiableAt_id.div_const _).pow 2)
          have hz_sq : DifferentiableAt ℝ (fun u : ℝ => (u / τ₁) ^ 2) τ₀ :=
            (differentiableAt_id.div_const _).pow 2
          have hDz_u : DifferentiableAt ℝ ((fun z : ℝ => fderiv ℝ S.D (q, z) (0, 1)) ∘
              fun u : ℝ => (u / τ₁) ^ 2) τ₀ :=
            hDz_at.comp τ₀ hz_sq
          exact (hD_at.comp τ₀ hq_sq).add ((hz_sq.const_mul 2).mul hDz_u)
        have hA_zero : S.A q - W τ₀ ^ 2 = 0 := by
          have hτZ : (τ₀ / τ₁) ^ 2 = S.Z (q, S.A q) := by
            dsimp only [τ₀]; unfold concreteTau0; rw [mul_div_cancel_left₀ _ hτ₁_pos.ne', Real.sq_sqrt hZ_pos.le]
          calc S.A q - W τ₀ ^ 2 = S.A q - S.Z (q, S.A q) * S.D (q, S.Z (q, S.A q)) ^ 2 := by
                simp only [W]; rw [← hτZ]; ring
            _ = 0 := by rw [S.Z_D ⟨hqΩ, by constructor <;> linarith only [hA_mem.1, hA_mem.2]⟩, sub_self]
        have hAW_der : HasDerivAt (fun u => τ₁ ^ 2 * (S.A q - W u ^ 2))
            (τ₁ ^ 2 * (-(2 * W τ₀ * (W' τ₀ * τ₁⁻¹)))) τ₀ := by
          have hW_τ' : HasDerivAt W (W' τ₀ * τ₁⁻¹) τ₀ := by
            dsimp only [W, W']
            have hc := hW_at.comp τ₀ ((hasDerivAt_id τ₀).div_const τ₁)
            dsimp only [Function.comp_def, id_eq] at hc
            exact hc.congr_deriv (by ring)
          exact (((hW_τ'.pow 2).const_sub (S.A q)).const_mul (τ₁ ^ 2)).congr_deriv (by ring)
        have hprod := hAW_der.mul hW'_diff.hasDerivAt
        have hev : (fun τ => fctPhTau (concretePhiTildeK kind K4 ε c) τ p) =ᶠ[𝓝 τ₀]
            fun u => τ₁ ^ 2 * (S.A q - W u ^ 2) * W' u := by
          filter_upwards [hO.mem_nhds hmem] with u hu using hPhTau_chart p hp hu.1 hu.2
        have hder_0 : deriv (fun τ => fctPhTau (concretePhiTildeK kind K4 ε c) τ p) τ₀ =
            deriv ((fun u => τ₁ ^ 2 * (S.A q - W u ^ 2)) * W') τ₀ := hev.deriv_eq
        rw [hder_0, hprod.deriv, hA_zero, mul_zero, zero_mul, add_zero]
        have hW0_pos : 0 < W τ₀ := by
          have hz0_mem : (τ₀ / τ₁) ^ 2 ∈ Ioo (-1 : ℝ) 6 := by
            have h0x : 0 < τ₀ / τ₁ := div_pos hτ0_pos hτ₁_pos
            have h2x : τ₀ / τ₁ < 2 := (div_lt_iff₀ hτ₁_pos).mpr hτ0_2
            exact ⟨by linarith only [sq_nonneg (τ₀ / τ₁)], by nlinarith only [h0x, h2x]⟩
          have hDb := (S.D_bounds (q := (q, (τ₀ / τ₁) ^ 2)) ⟨hqΩ, hz0_mem⟩).1
          exact mul_pos (div_pos hτ0_pos hτ₁_pos) (by linarith only [hDb])
        have hW'_pos : 0 < W' τ₀ := by linarith only [hW'_ge]
        have hmul_pos : 0 < 2 * W τ₀ * W' τ₀ ^ 2 * τ₁ := by positivity
        calc τ₁ ^ 2 * -(2 * W τ₀ * (W' τ₀ * τ₁⁻¹)) * W' τ₀
            = -(2 * W τ₀ * W' τ₀ ^ 2 * τ₁) := by field_simp [hτ₁_pos.ne']
          _ < 0 := by linarith only [hmul_pos]
      unique := fun p hp τ hτ0 hcrit => by
        set q := (concreteEll1 ε c p.1, (1 : ℝ), p.2)
        set τ₀ := concreteTau0 ε c S p
        obtain ⟨hqΩ, _, _, hA_mem, hZ_pos, _, hτ0_pos, hτ0_2⟩ := hp_facts p hp
        rcases lt_or_ge τ (2 * τ₁) with hlt2 | hge2
        · rw [hPhTau_chart p hp hτ0 (by linarith only [hlt2, hτ₁_pos])] at hcrit
          have hx_pos : 0 < τ / τ₁ := div_pos hτ0 hτ₁_pos
          have hx_lt2 : τ / τ₁ < 2 := (div_lt_iff₀ hτ₁_pos).mpr hlt2
          have hW'_ge := (hW_deriv p hp (τ / τ₁) ⟨by linarith only [hx_pos], by linarith only [hx_lt2]⟩).2 hx_pos.le hx_lt2.le
          have hA_eq : ((τ / τ₁) * S.D (q, (τ / τ₁) ^ 2)) ^ 2 = S.A q := by
            rcases mul_eq_zero.mp hcrit with h1 | h2
            · rcases mul_eq_zero.mp h1 with ht2 | hsub
              · exact absurd ht2 (pow_ne_zero 2 hτ₁_pos.ne')
              · linarith only [hsub]
            · linarith only [h2, hW'_ge]
          have hz_mem : (τ / τ₁) ^ 2 ∈ Ioo (-1 : ℝ) 6 :=
            ⟨by linarith only [sq_nonneg (τ / τ₁)], by nlinarith only [hx_pos, hx_lt2]⟩
          have hW_pos : 0 < (τ / τ₁) * S.D (q, (τ / τ₁) ^ 2) :=
            mul_pos hx_pos (by linarith only [(S.D_bounds (q := (q, (τ / τ₁) ^ 2)) ⟨hqΩ, hz_mem⟩).1])
          have hW0_sq : ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) ^ 2 = S.A q := by
            have hτZ : (τ₀ / τ₁) ^ 2 = S.Z (q, S.A q) := by
              dsimp only [τ₀]; unfold concreteTau0; rw [mul_div_cancel_left₀ _ hτ₁_pos.ne', Real.sq_sqrt hZ_pos.le]
            calc ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) ^ 2
                = (τ₀ / τ₁) ^ 2 * S.D (q, (τ₀ / τ₁) ^ 2) ^ 2 := by ring
              _ = S.Z (q, S.A q) * S.D (q, S.Z (q, S.A q)) ^ 2 := by rw [hτZ]
              _ = S.A q := S.Z_D ⟨hqΩ, by constructor <;> linarith only [hA_mem.1, hA_mem.2]⟩
          have hW0_pos : 0 < (τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2) := by
            have h0x : 0 < τ₀ / τ₁ := div_pos hτ0_pos hτ₁_pos
            have hτ0x := (div_lt_iff₀ hτ₁_pos).mpr hτ0_2
            have hz0_mem : (τ₀ / τ₁) ^ 2 ∈ Ioo (-1 : ℝ) 6 :=
              ⟨by linarith only [sq_nonneg (τ₀ / τ₁)], by nlinarith only [h0x, hτ0x]⟩
            exact mul_pos h0x (by linarith only [(S.D_bounds (q := (q, (τ₀ / τ₁) ^ 2)) ⟨hqΩ, hz0_mem⟩).1])
          have hW_eq : (τ / τ₁) * S.D (q, (τ / τ₁) ^ 2) = (τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2) := by
            have hsq : ((τ / τ₁) * S.D (q, (τ / τ₁) ^ 2)) ^ 2 = ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) ^ 2 := by
              rw [hA_eq, hW0_sq]
            nlinarith only [hsq, hW_pos, hW0_pos]
          have hW_strict : StrictMonoOn (fun x => x * S.D (q, x ^ 2)) (Icc (0 : ℝ) 2) := by
            refine strictMonoOn_of_deriv_pos (convex_Icc 0 2) ?_ ?_
            · exact (continuous_id.continuousOn.mul (S.D_diff.continuousOn.comp
                ((continuous_const.prodMk (continuous_id.pow 2)).continuousOn)
                fun x hx => ⟨hqΩ, by constructor <;> nlinarith only [hx.1, hx.2, sq_nonneg x]⟩))
            · intro x hx
              rw [interior_Icc] at hx
              have hxI : x ∈ Ioo (-0.5 : ℝ) 2.2 := ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
              have hd := (hW_deriv p hp x hxI).1
              have hpos := (hW_deriv p hp x hxI).2 hx.1.le hx.2.le
              rw [hd.deriv]
              linarith only [hpos]
          have hτx_mem : τ / τ₁ ∈ Icc (0 : ℝ) 2 := ⟨hx_pos.le, hx_lt2.le⟩
          have hτ0x_mem : τ₀ / τ₁ ∈ Icc (0 : ℝ) 2 :=
            ⟨(div_pos hτ0_pos hτ₁_pos).le, ((div_lt_iff₀ hτ₁_pos).mpr hτ0_2).le⟩
          have hdiv_eq : τ / τ₁ = τ₀ / τ₁ := hW_strict.injOn hτx_mem hτ0x_mem hW_eq
          exact (div_left_inj₀ hτ₁_pos.ne').mp hdiv_eq
        · -- `τ ≥ 2 τ₁`: `fctPhTau < 0` directly from `p.1 - m(τ) - c⁻¹ θ' + c⁻¹ ϑ_D' < 0`
          have hd := concretePhiTildeK_hasFDerivAt kind (ε := ε) hK4 hc hτ₁_τD hτ0 p
          have hph_tau : fctPhTau (concretePhiTildeK kind K4 ε c) τ p =
              p.1 - hankelEdgeM τ - c⁻¹ * deriv (outerTheta ε) τ +
                c⁻¹ * deriv (fctThetaD (vTotal kind K4 c p.2 τ₁)) τ := by
            unfold fctPhTau
            rw [hd.fderiv]
            simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
              Prod.fst_zero, Prod.snd_zero, mul_one, mul_zero, add_zero]
            rfl
          have hm_ge : (3.2 : ℝ) * τ₁ ^ 2 ≤ hankelEdgeM τ := by
            have hmono : uctM (2 * τ₁) ≤ uctM τ :=
              uctM_strictMonoOn.monotoneOn (by positivity : (0 : ℝ) < 2 * τ₁)
                (by linarith only [hge2, hτ₁_pos] : (0 : ℝ) < τ) hge2
            have hm_eq : hankelEdgeM τ = uctM τ := rfl
            have h2_eq : uctM (2 * τ₁) = (2 * τ₁) ^ 2 * mQ (2 * τ₁) := uctM_eq_sq_mul_mQ (by positivity)
            have hmQ : (0.8 : ℝ) ≤ mQ (2 * τ₁) := hmQ_ge (2 * τ₁) (by positivity) (by linarith only [hτ₁_δQ])
            rw [hm_eq]
            calc (3.2 : ℝ) * τ₁ ^ 2 = (2 * τ₁) ^ 2 * 0.8 := by ring
              _ ≤ (2 * τ₁) ^ 2 * mQ (2 * τ₁) := mul_le_mul_of_nonneg_left hmQ (sq_nonneg _)
              _ = uctM (2 * τ₁) := h2_eq.symm
              _ ≤ uctM τ := hmono
          have hp1_le : p.1 ≤ |ctTheta1 ε| * τ₁ ^ 4 + 2.55 * τ₁ ^ 2 := by
            have hℓ : concreteEll1 ε c p.1 < 2.55 := hp.2.1
            have hp1_eq : p.1 = ctTheta1 ε * c⁻¹ + τ₁ ^ 2 * concreteEll1 ε c p.1 := by
              unfold concreteEll1; field_simp [hτ₁_pos.ne']; ring
            rw [hp1_eq, hcinv]
            have hth1 : ctTheta1 ε * τ₁ ^ 4 ≤ |ctTheta1 ε| * τ₁ ^ 4 :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hτ₁_pos.le 4)
            have hℓ2 := mul_le_mul_of_nonneg_left hℓ.le (sq_nonneg τ₁)
            linarith only [hth1, hℓ2]
          have hθ_bd : c⁻¹ * |deriv (outerTheta ε) τ| ≤ Cθ * τ₁ ^ 4 := by
            rw [hcinv]
            have h1 := hθ' ε (hε.symm) τ
            have hden : 1 ≤ (1 + |τ|) ^ 2 := one_le_pow₀ (by linarith only [abs_nonneg τ])
            have h2 : |deriv (outerTheta ε) τ| ≤ Cθ := h1.trans (div_le_self hCθ0 hden)
            exact (mul_le_mul_of_nonneg_left h2 (pow_nonneg hτ₁_pos.le 4)).trans_eq (mul_comm _ _)
          have hα_bd : |p.2| ≤ 2 * τ₁ ^ 2 := by
            have := hp.2.2; rw [← hτsq_eq] at this; exact this.le
          have hv_bds := hv_bd hK4 hc hτ₁_τv hK4t hα_bd hge2
          have hsum_bd : |ctTheta1 ε| * τ₁ ^ 4 + Cθ * τ₁ ^ 4 + Dv * τ₁ ^ 3 ≤ D1 * τ₁ * τ₁ ^ 2 := by
            have hε_le : |ctTheta1 ε| ≤ |ctTheta1 1| + |ctTheta1 (-1)| := by
              rcases hε with rfl | rfl <;> linarith only [abs_nonneg (ctTheta1 1), abs_nonneg (ctTheta1 (-1))]
            have h43 : τ₁ ^ 4 ≤ τ₁ ^ 3 := by nlinarith only [hτ₁_pos, hτ₁_1, pow_nonneg hτ₁_pos.le 3]
            have hA : |ctTheta1 ε| * τ₁ ^ 4 ≤ (|ctTheta1 1| + |ctTheta1 (-1)|) * τ₁ ^ 3 :=
              mul_le_mul hε_le h43 (pow_nonneg hτ₁_pos.le 4) (by positivity)
            have hB : Cθ * τ₁ ^ 4 ≤ Cθ * τ₁ ^ 3 := mul_le_mul_of_nonneg_left h43 hCθ0
            calc |ctTheta1 ε| * τ₁ ^ 4 + Cθ * τ₁ ^ 4 + Dv * τ₁ ^ 3
                ≤ (|ctTheta1 1| + |ctTheta1 (-1)|) * τ₁ ^ 3 + Cθ * τ₁ ^ 3 + Dv * τ₁ ^ 3 := by
                  linarith only [hA, hB]
              _ = D1 * τ₁ * τ₁ ^ 2 := by ring
          have hneg : fctPhTau (concretePhiTildeK kind K4 ε c) τ p < 0 := by
            have hc1 : -(c⁻¹ * deriv (outerTheta ε) τ) ≤ c⁻¹ * |deriv (outerTheta ε) τ| := by
              calc -(c⁻¹ * deriv (outerTheta ε) τ) = c⁻¹ * (-deriv (outerTheta ε) τ) := by ring
                _ ≤ c⁻¹ * |deriv (outerTheta ε) τ| :=
                  mul_le_mul_of_nonneg_left (neg_le_abs _) (inv_nonneg.mpr hc.le)
            have hc2 : c⁻¹ * deriv (fctThetaD (vTotal kind K4 c p.2 τ₁)) τ ≤
                c⁻¹ * |deriv (fctThetaD (vTotal kind K4 c p.2 τ₁)) τ| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hc.le)
            have hD1_small : D1 * τ₁ * τ₁ ^ 2 ≤ (1 / 10 : ℝ) * τ₁ ^ 2 :=
              mul_le_mul_of_nonneg_right hτ₁_D1_10 (sq_nonneg τ₁)
            have hτ2_pos : 0 < τ₁ ^ 2 := sq_pos_of_pos hτ₁_pos
            linarith only [hph_tau, hm_ge, hp1_le, hθ_bd, hv_bds, hsum_bd, hc1, hc2, hD1_small, hτ2_pos]
          exact absurd hcrit hneg.ne
      val_pos := fun p hp => by
        set q := (concreteEll1 ε c p.1, (1 : ℝ), p.2)
        set τ₀ := concreteTau0 ε c S p
        obtain ⟨hqΩ, _, _, hA_mem, hZ_pos, _, hτ0_pos, hτ0_2⟩ := hp_facts p hp
        rw [hPhi_chart p hp hτ0_pos (by linarith only [hτ0_2, hτ₁_pos])]
        have hτZ : (τ₀ / τ₁) ^ 2 = S.Z (q, S.A q) := by
          dsimp only [τ₀]; unfold concreteTau0; rw [mul_div_cancel_left₀ _ hτ₁_pos.ne', Real.sq_sqrt hZ_pos.le]
        have hD_pos : 0 < S.D (q, (τ₀ / τ₁) ^ 2) := by
          have h0x : 0 < τ₀ / τ₁ := div_pos hτ0_pos hτ₁_pos
          have h2x : τ₀ / τ₁ < 2 := (div_lt_iff₀ hτ₁_pos).mpr hτ0_2
          have hz0_mem : (τ₀ / τ₁) ^ 2 ∈ Ioo (-1 : ℝ) 6 :=
            ⟨by linarith only [sq_nonneg (τ₀ / τ₁)], by nlinarith only [h0x, h2x]⟩
          linarith only [(S.D_bounds (q := (q, (τ₀ / τ₁) ^ 2)) ⟨hqΩ, hz0_mem⟩).1]
        have hW0_pos : 0 < (τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2) := mul_pos (div_pos hτ0_pos hτ₁_pos) hD_pos
        have hW0_sq : ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) ^ 2 = S.A q := by
          calc ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) ^ 2
              = (τ₀ / τ₁) ^ 2 * S.D (q, (τ₀ / τ₁) ^ 2) ^ 2 := by ring
            _ = S.Z (q, S.A q) * S.D (q, S.Z (q, S.A q)) ^ 2 := by rw [hτZ]
            _ = S.A q := S.Z_D ⟨hqΩ, by constructor <;> linarith only [hA_mem.1, hA_mem.2]⟩
        have hval : S.A q * ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) -
            ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) ^ 3 / 3 =
            2 / 3 * S.A q * ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) := by
          have h3 : ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) ^ 3 =
              S.A q * ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) := by
            rw [pow_succ', hW0_sq]; ring
          rw [h3]; ring
        rw [hval]
        exact mul_pos (pow_pos hτ₁_pos 3) (mul_pos (mul_pos (by norm_num) hA_mem.1) hW0_pos) }
  refine ⟨hbox, ?_⟩
  -- `(b1)` properties on `concretePhaseDom ellMin ε c`
  intro p hp
  set q := (concreteEll1 ε c p.1, (1 : ℝ), p.2)
  obtain ⟨hqΩ, _, _, hA_mem, hZ_pos, _, hτ0_pos, hτ0_2⟩ := hp_facts p hp
  have hatil_val : fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S) p = τ₁ ^ 2 * S.A q := by
    set τ₀ := concreteTau0 ε c S p
    have hτZ : (τ₀ / τ₁) ^ 2 = S.Z (q, S.A q) := by
      dsimp only [τ₀]; unfold concreteTau0
      rw [show (c ^ (-(1 / 4 : ℝ))) = τ₁ from rfl, mul_div_cancel_left₀ _ hτ₁_pos.ne', Real.sq_sqrt hZ_pos.le]
    have hW0_sq : ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) ^ 2 = S.A q := by
      calc ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) ^ 2
          = (τ₀ / τ₁) ^ 2 * S.D (q, (τ₀ / τ₁) ^ 2) ^ 2 := by ring
        _ = S.Z (q, S.A q) * S.D (q, S.Z (q, S.A q)) ^ 2 := by rw [hτZ]
        _ = S.A q := S.Z_D ⟨hqΩ, by constructor <;> linarith only [hA_mem.1, hA_mem.2]⟩
    have hD_pos : 0 < S.D (q, (τ₀ / τ₁) ^ 2) := by
      have h0x : 0 < τ₀ / τ₁ := div_pos hτ0_pos hτ₁_pos
      have h2x : τ₀ / τ₁ < 2 := (div_lt_iff₀ hτ₁_pos).mpr hτ0_2
      have hz0_mem : (τ₀ / τ₁) ^ 2 ∈ Ioo (-1 : ℝ) 6 :=
        ⟨by linarith only [sq_nonneg (τ₀ / τ₁)], by nlinarith only [h0x, h2x]⟩
      linarith only [(S.D_bounds (q := (q, (τ₀ / τ₁) ^ 2)) ⟨hqΩ, hz0_mem⟩).1]
    have hW0_pos : 0 < (τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2) := mul_pos (div_pos hτ0_pos hτ₁_pos) hD_pos
    have hPhi_val : concretePhiTildeK kind K4 ε c τ₀ p =
        τ₁ ^ 3 * (2 / 3 * S.A q * ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2))) := by
      rw [hPhi_chart p hp hτ0_pos (by linarith only [hτ0_2, hτ₁_pos])]
      have h3 : ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) ^ 3 =
          S.A q * ((τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2)) := by
        rw [pow_succ', hW0_sq]; ring
      rw [h3]; ring
    have hW0_eq : (τ₀ / τ₁) * S.D (q, (τ₀ / τ₁) ^ 2) = Real.sqrt (S.A q) := by
      rw [← Real.sqrt_sq hW0_pos.le, hW0_sq]
    have h32 : 3 / 2 * concretePhiTildeK kind K4 ε c τ₀ p = (τ₁ * Real.sqrt (S.A q)) ^ 3 := by
      rw [hPhi_val, hW0_eq]
      have hsqA : Real.sqrt (S.A q) ^ 2 = S.A q := Real.sq_sqrt hA_mem.1.le
      calc 3 / 2 * (τ₁ ^ 3 * (2 / 3 * S.A q * Real.sqrt (S.A q)))
          = τ₁ ^ 3 * (S.A q * Real.sqrt (S.A q)) := by ring
        _ = τ₁ ^ 3 * (Real.sqrt (S.A q) ^ 2 * Real.sqrt (S.A q)) := by rw [hsqA]
        _ = (τ₁ * Real.sqrt (S.A q)) ^ 3 := by ring
    unfold fctAtil
    rw [h32, ← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hτ₁_pos.le (Real.sqrt_nonneg _)),
      show ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = 2 by norm_num, Real.rpow_two, mul_pow, Real.sq_sqrt hA_mem.1.le]
  have hdf := hbox.hasFDerivAt_atil hp
  refine ⟨hτ0_2, hA_mem, hatil_val, ?_, ?_⟩
  · have hd10 : fderiv ℝ (fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S)) p (1, 0) =
        concreteTau0 ε c S p / Real.sqrt (fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S) p) := by
      rw [hdf.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, mul_one, mul_zero, add_zero]
    rw [hd10, hatil_val]
    have hAY' : (q, S.A q) ∈ S.Ω ×ˢ Yint := ⟨hqΩ, by constructor <;> linarith only [hA_mem.1, hA_mem.2]⟩
    have hZ_eq : S.Z (q, S.A q) = S.A q * S.V (q, S.A q) ^ 2 := (S.V_eq hAY').symm
    have hV_pos : 0 < S.V (q, S.A q) := by linarith only [(S.V_bounds hAY').1]
    have hsqrt_a : Real.sqrt (τ₁ ^ 2 * S.A q) = τ₁ * Real.sqrt (S.A q) := by
      rw [Real.sqrt_mul (sq_nonneg τ₁), Real.sqrt_sq hτ₁_pos.le]
    have hsqrt_Z : Real.sqrt (S.Z (q, S.A q)) = Real.sqrt (S.A q) * S.V (q, S.A q) := by
      rw [hZ_eq, Real.sqrt_mul hA_mem.1.le, Real.sqrt_sq hV_pos.le]
    have hsqA_ne : Real.sqrt (S.A q) ≠ 0 := (Real.sqrt_pos.mpr hA_mem.1).ne'
    unfold concreteTau0
    rw [show (c ^ (-(1 / 4 : ℝ))) = τ₁ from rfl, hsqrt_a, hsqrt_Z]
    field_simp [hτ₁_pos.ne', hsqA_ne]
  · have hd01 : fderiv ℝ (fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S)) p (0, 1) =
        fderiv ℝ (fctPh (concretePhiTildeK kind K4 ε c)) (concreteTau0 ε c S p, p) (0, (0, 1)) /
          Real.sqrt (fctAtil (concretePhiTildeK kind K4 ε c) (concreteTau0 ε c S) p) := by
      rw [hdf.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, mul_zero, mul_one, zero_add]
      unfold fctPhAlpha
      rfl
    have hd_ph01 := concretePhiTildeK_hasFDerivAt kind (ε := ε) hK4 hc hτ₁_τD hτ0_pos p
    have heq01 : fderiv ℝ (fctPh (concretePhiTildeK kind K4 ε c)) (concreteTau0 ε c S p, p) (0, (0, 1)) =
        c⁻¹ * fctThetaD (vAlpha 1 τ₁) (concreteTau0 ε c S p) := by
      rw [hd_ph01.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        mul_zero, mul_one, zero_add]
      rfl
    rw [hd01, heq01]

/-- info: 'FormalResearch.SignUncertainty.concretePhaseBoxK_exist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePhaseBoxK_exist

end FormalResearch.SignUncertainty
