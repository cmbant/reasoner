module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerCombinedDualR2Base

/-!
# Auxiliary bounds for the two-circle dual pairing (`LowerCombinedDualR2Aux`)

* `virasoroOmega_bdd`, `virasoroOmega_lip`: global bound and global Lipschitz bound
  (`|ω(x) - ω(ξ_*)| ≤ L (x - ξ_*)` for `x ≥ ξ_*`) of the slit weight `ω(x) = V₁(x)/(1-e^{-4πx})²`;
* `virasoroDeltaChart_lip`: `|Δ_c(u) - Δ_c(v)| ≤ C c^{1/3} |u - v|` on the chart interval;
* `virPhiInv_norm_lt'`: small-argument control of `virPhiInv`.
-/

@[expose] public section

open Complex MeasureTheory Metric Set Filter Topology intervalIntegral
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.Upper.Comb

noncomputable section

/-- The slit weight `ω(x) = V₁(x) / (1 - e^{-4πx})²`. -/
def virasoroOmega (x : ℝ) : ℝ := virasoroV1 x / (1 - Real.exp (-4 * π * x)) ^ 2

lemma virasoroOmega_bdd {x : ℝ} (hx : xiStar / 2 ≤ x) : |virasoroOmega x| ≤ 100 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hx1 : (1 : ℝ) / 10 ≤ x := by linarith [Bessel.one_fifth_le_xiStar]
  set y : ℝ := 4 * π * x with hy
  have hy1 : 1 ≤ y := by rw [hy]; nlinarith
  set e : ℝ := Real.exp (-4 * π * x) with he
  have hye : -4 * π * x = -y := by rw [hy]; ring
  have he_eq : e = Real.exp (-y) := by rw [he, hye]
  have he0 : 0 < e := Real.exp_pos _
  have hey : e * (1 + y) ≤ 1 := by
    have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    rw [he_eq, Real.exp_neg]
    calc (Real.exp y)⁻¹ * (1 + y) ≤ (Real.exp y)⁻¹ * Real.exp y :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.exp_pos y).le)
      _ = 1 := inv_mul_cancel₀ (Real.exp_pos y).ne'
  have he_half : e ≤ 1 / 2 := by nlinarith
  have he8 : Real.exp (-8 * π * x) = e ^ 2 := by
    rw [he, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hden : 1 / 4 ≤ (1 - e) ^ 2 := by nlinarith
  have hV : |virasoroV1 x| ≤ 13 := by
    unfold virasoroV1
    rw [he8]
    have hA0 : 0 ≤ 3 / (16 * π * x) * (1 - e) ^ 2 := by positivity
    have hA1 : 3 / (16 * π * x) * (1 - e) ^ 2 ≤ 1 := by
      have h1 : 3 / (16 * π * x) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have h2 : (1 - e) ^ 2 ≤ 1 := by nlinarith
      calc 3 / (16 * π * x) * (1 - e) ^ 2 ≤ 1 * 1 :=
            mul_le_mul h1 h2 (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h12πx : 12 * π * x = 3 * y := by rw [hy]; ring
    have h48πx : 48 * π * x = 12 * y := by rw [hy]; ring
    have hB1 : 2 * e * (3 - 12 * π * x) ≤ 6 := by
      rw [h12πx]; nlinarith
    have hB2 : -6 ≤ 2 * e * (3 - 12 * π * x) := by
      rw [h12πx]; nlinarith
    have hC1 : e ^ 2 * (6 - 48 * π * x) ≤ 6 := by
      rw [h48πx]; nlinarith
    have hC2 : -6 ≤ e ^ 2 * (6 - 48 * π * x) := by
      rw [h48πx]; nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  unfold virasoroOmega
  rw [← he, abs_div, abs_of_pos (by linarith : 0 < (1 - e) ^ 2), div_le_iff₀ (by linarith)]
  linarith

lemma virasoroOmega_lip :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {x : ℝ}, xiStar ≤ x →
      |virasoroOmega x - virasoroOmega xiStar| ≤ L * (x - xiStar) := by
  obtain ⟨L0, hL0, hlip⟩ := virasoro_phi1_lipschitz
  have hxi := xiStar_pos
  refine ⟨max L0 (200 / xiStar), le_max_of_le_left hL0, fun {x} hx => ?_⟩
  rcases le_total x (2 * xiStar) with h2 | h2
  · exact (hlip hx h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hx))
  · have h1 := virasoroOmega_bdd (by linarith : xiStar / 2 ≤ x)
    have h2' := virasoroOmega_bdd (by linarith : xiStar / 2 ≤ xiStar)
    calc |virasoroOmega x - virasoroOmega xiStar| ≤ |virasoroOmega x| + |virasoroOmega xiStar| := abs_sub _ _
      _ ≤ 200 := by linarith
      _ = (200 / xiStar) * xiStar := by field_simp
      _ ≤ (200 / xiStar) * (x - xiStar) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ max L0 (200 / xiStar) * (x - xiStar) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-- `Δ_c` is Lipschitz with constant `C c^{1/3}` on the chart interval `[-A_c², A_c²]`. -/
lemma virasoroDeltaChart_lip :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ {c u v : ℝ}, 0 < c → |u| ≤ virasoroAC c ^ 2 → |v| ≤ virasoroAC c ^ 2 →
      |virasoroDeltaChart c u - virasoroDeltaChart c v| ≤ Cd * c ^ (1 / 3 : ℝ) * |u - v| := by
  refine ⟨ConcreteBootstrap.chartParams.C_dxi, ConcreteBootstrap.chartParams.hCdxi_pos.le, fun {c u v} hc hu hv => ?_⟩
  have hder : ∀ x ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2),
      HasDerivWithinAt (virasoroDeltaChart c)
        (c ^ (1 / 3 : ℝ) * (deriv virasoroXiInf ((x * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)).re)
        (Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)) x := fun x hx =>
    (virasoroDeltaChart_hasDerivAt hc (abs_le.mpr hx)).hasDerivWithinAt
  have hbd : ∀ x ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2),
      ‖c ^ (1 / 3 : ℝ) * (deriv virasoroXiInf ((x * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)).re‖ ≤
        ConcreteBootstrap.chartParams.C_dxi * c ^ (1 / 3 : ℝ) := by
    intro x hx
    have hxb : (((x * c ^ (-(2 / 3 : ℝ)) : ℝ)) : ℂ) ∈ closedBall (0 : ℂ) (2 * virasoroBV ^ 2) := by
      have h1 := virasoro_u_mem_ball hc (u := (x : ℂ))
        (by simpa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] using abs_le.mpr hx)
      rwa [show (x : ℂ) * ((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) = (((x * c ^ (-(2 / 3 : ℝ)) : ℝ)) : ℂ) by
        push_cast; rfl] at h1
    have h2 := ConcreteBootstrap.chartParams.hdxi_bd _ hxb
    have h3 : |(deriv virasoroXiInf ((x * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)).re| ≤ ConcreteBootstrap.chartParams.C_dxi :=
      (Complex.abs_re_le_norm _).trans h2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hc.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hc.le _)
  have key := (convex_Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbd (abs_le.mp hv |> fun h => ⟨h.1, h.2⟩) (abs_le.mp hu |> fun h => ⟨h.1, h.2⟩)
  simpa only [Real.norm_eq_abs] using key

/-- Small-argument control of `virPhiInv` (copy of the private lemma in `LowerKedgeSigned`). -/
lemma virPhiInv_norm_lt' {c R a_bd C_phi : ℝ} (hc_pos : 0 < c)
    (ha_pos : 0 < a_bd)
    (hc_big : 2 ^ (2 / 3 : ℝ) * (C_phi + 1) / (a_bd / 2) ≤ c)
    (hR_le : R ≤ (a_bd / 8) * c ^ (2 / 3 : ℝ))
    {z : ℂ} (hz : ‖z‖ ≤ R)
    (hφ_close : ‖virasoroPhi c z - z‖ ≤ C_phi * c ^ (-(1 / 3 : ℝ))) :
    ‖virPhiInv c z‖ < a_bd := by
  have hscale_pos : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ)) := by positivity
  have htri : ‖virasoroPhi c z‖ ≤ ‖z‖ + C_phi * c ^ (-(1 / 3 : ℝ)) := by
    have h1 := norm_add_le (virasoroPhi c z - z) z
    rw [sub_add_cancel] at h1
    linarith
  have hpow_mul : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hc_pos]; simp
  have hpow_neg1 : c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) = c⁻¹ := by
    rw [← Real.rpow_add hc_pos, show -(2 / 3 : ℝ) + -(1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have h2pow_le : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 := by
    have h1 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    norm_num at h1; exact h1
  have h_inv_bd : (2 : ℝ) ^ (2 / 3 : ℝ) * C_phi * c⁻¹ < a_bd / 2 := by
    have hc_gt : 2 ^ (2 / 3 : ℝ) * C_phi / (a_bd / 2) < c := by
      have h1 : 2 ^ (2 / 3 : ℝ) * C_phi < 2 ^ (2 / 3 : ℝ) * (C_phi + 1) := by
        nlinarith [Real.rpow_pos_of_pos zero_lt_two (2 / 3 : ℝ)]
      have h2 : 2 ^ (2 / 3 : ℝ) * C_phi / (a_bd / 2) < 2 ^ (2 / 3 : ℝ) * (C_phi + 1) / (a_bd / 2) :=
        div_lt_div_of_pos_right h1 (by positivity)
      exact h2.trans_le hc_big
    rw [div_lt_iff₀ (by positivity)] at hc_gt
    rw [← div_eq_mul_inv, div_lt_iff₀ hc_pos]
    linarith
  unfold virPhiInv
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale_pos]
  calc ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) * ‖virasoroPhi c z‖
      ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) * (R + C_phi * c ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (htri.trans (by linarith)) hscale_pos.le
    _ ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) *
          ((a_bd / 8) * c ^ (2 / 3 : ℝ) + C_phi * c ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hscale_pos.le
    _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (a_bd / 8) * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) +
          (2 : ℝ) ^ (2 / 3 : ℝ) * C_phi * (c ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ))) := by ring
    _ = (2 : ℝ) ^ (2 / 3 : ℝ) * (a_bd / 8) + (2 : ℝ) ^ (2 / 3 : ℝ) * C_phi * c⁻¹ := by
        rw [hpow_mul, hpow_neg1, mul_one]
    _ ≤ 4 * (a_bd / 8) + (2 : ℝ) ^ (2 / 3 : ℝ) * C_phi * c⁻¹ := by
        have : (2 : ℝ) ^ (2 / 3 : ℝ) * (a_bd / 8) ≤ 4 * (a_bd / 8) :=
          mul_le_mul_of_nonneg_right h2pow_le (by positivity)
        linarith
    _ < a_bd / 2 + a_bd / 2 := by linarith
    _ = a_bd := by ring

end

end FormalResearch.ModularBootstrap.FiveTerm
