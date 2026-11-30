module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Pot

/-!
# FIVE-U package E2, part 6: the tip term `-(3/2) φ_{ξ_*}`

`∫_{ξ_*}^{χ_1} 2 M_c' φ_y dy = (3/2) φ_{ξ_*} + O(λ)` (`tip_bound`; `2 M_c(χ_1) = 3/2`, `χ_1 - ξ_* ≤ (5/2) λ`,
`‖φ_y - φ_{ξ_*}‖ ≤ C (y - ξ_*)`, `|δφ'| ≤ C r^{-1/2}`), and the change of variables
`∫_1^∞ 2 φ_{χ^sh_a} da = ∫_{χ_1}^∞ 2 M_c' φ_y dy` (`integral_F_eq`).  Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE2
open UpperDesign OuterStrip UpperE1

lemma rpow_neg_half_mul_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r ^ (-(1 : ℝ) / 2) * r ≤ 1 := by
  have h1 : r ^ (-(1 : ℝ) / 2) * r = r ^ ((1 : ℝ) / 2) := by
    have := Real.rpow_add hr0 (-(1 : ℝ) / 2) 1
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  rw [h1]
  exact Real.rpow_le_one hr0.le hr1 (by norm_num)

/-- `∫_{ξ_*}^{χ_1} 2 M_c' = 2 M_c(χ_1)`: FTC for `M_c` on `[ξ_*, x]`. -/
lemma integral_two_deriv_Mc (P : CutoffParams) {c δ x : ℝ} (hδ : δ = delta P c) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hx : xiStar < x) :
    ∫ y in Ioc xiStar x, 2 * deriv (Mc P c) y = 2 * Mc P c x := by
  have hint : IntegrableOn (deriv (Mc P c)) (Ioc xiStar x) := by
    have h0 : IntegrableOn rhoU (Icc xiStar x) :=
      (continuousOn_rhoU.mono (fun y (hy : y ∈ Icc xiStar x) => show y ∈ Ici xiStar from hy.1)).integrableOn_Icc
    have h1a : IntegrableOn (fun y : ℝ => c / 2 * rhoU y) (Ioc xiStar x) :=
      (h0.mono_set Ioc_subset_Icc_self).const_mul (c / 2)
    have h1 : IntegrableOn (fun y : ℝ => c * rhoU y / 2) (Ioc xiStar x) :=
      h1a.congr_fun (fun y _ => by ring) measurableSet_Ioc
    have h2 : IntegrableOn (fun y : ℝ => deriv (dphi δ) y / (2 * π)) (Ioc xiStar x) :=
      ((integrableOn_dphi_deriv hδ0 hδ1).mono_set Ioc_subset_Ioi_self).div_const _
    have h3 := h1.add h2
    refine h3.congr_fun (fun y (hy : y ∈ Ioc xiStar x) => ?_) measurableSet_Ioc
    rw [deriv_Mc P c hy.1, hδ]
    rfl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.le
    ((continuousOn_Mc P c).mono (fun y (hy : y ∈ Icc xiStar x) => show y ∈ Ici xiStar from hy.1))
    (fun y hy => (hasDerivAt_Mc P c hy.1).hasDerivWithinAt.congr_deriv (deriv_Mc P c hy.1).symm)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr hint)
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hx.le, hftc, Mc_xiStar, sub_zero]

lemma integrableOn_deriv_Mc_Ioc (P : CutoffParams) {c δ x : ℝ} (hδ : δ = delta P c) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    IntegrableOn (deriv (Mc P c)) (Ioc xiStar x) := by
  have h0 : IntegrableOn rhoU (Icc xiStar x) :=
    (continuousOn_rhoU.mono (fun y (hy : y ∈ Icc xiStar x) => show y ∈ Ici xiStar from hy.1)).integrableOn_Icc
  have h1a : IntegrableOn (fun y : ℝ => c / 2 * rhoU y) (Ioc xiStar x) :=
    (h0.mono_set Ioc_subset_Icc_self).const_mul (c / 2)
  have h1 : IntegrableOn (fun y : ℝ => c * rhoU y / 2) (Ioc xiStar x) :=
    h1a.congr_fun (fun y _ => by ring) measurableSet_Ioc
  have h2 : IntegrableOn (fun y : ℝ => deriv (dphi δ) y / (2 * π)) (Ioc xiStar x) :=
    ((integrableOn_dphi_deriv hδ0 hδ1).mono_set Ioc_subset_Ioi_self).div_const _
  have h3 := h1.add h2
  refine h3.congr_fun (fun y (hy : y ∈ Ioc xiStar x) => ?_) measurableSet_Ioc
  rw [deriv_Mc P c hy.1, hδ]
  rfl

/-- **The tip integral**: `‖∫_{ξ_*}^{χ_1} 2 M_c' φ_y dy - (3/2) φ_{ξ_*}‖ ≤ C λ`. -/
theorem tip_bound (P : CutoffParams) : ∃ Ct : ℝ, 0 ≤ Ct ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ b : ℂ, |b.im - 1 / 2| ≤ 3 / 32 →
      ‖(∫ y in Ioc xiStar (chiSh P c 1), ((2 * deriv (Mc P c) y : ℝ) : ℂ) * phiZeta (y : ℂ) b) -
        (3 / 2 : ℂ) * phiZeta (xiStar : ℂ) b‖ ≤ Ct * lam c := by
  obtain ⟨K, hK, c1s, hc1s, hsz⟩ := chiSh_sizes P
  obtain ⟨c1q, hc1q, hq⟩ := quantile_N_bounds P
  obtain ⟨C4, hC4, h4⟩ := outerS4a
  obtain ⟨Cs, hCs, hsub⟩ := combPhiDeriv_sub_xiStar_le
  have hk := kTip_pos
  have hpi := Real.pi_pos
  refine ⟨5 / 2 * Cs * (9 / 4 + C4 / π), by positivity,
    max (max c1s c1q) (max (4 / kTip) ((16 * P.Kδ) ^ 2 + 1)), ?_, fun c hc b hb => ?_⟩
  · exact hc1s.trans ((le_max_left c1s c1q).trans (le_max_left _ (max (4 / kTip) ((16 * P.Kδ) ^ 2 + 1))))
  have hc1 : c1s ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hc2 : c1q ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc3 : 4 / kTip ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc4 : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hKd := P.Kδ_pos
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hc4
  have h1c : (1 : ℝ) ≤ kTip / 4 * c := by
    have : 4 / kTip ≤ c := hc3
    rw [div_le_iff₀ hk] at this
    linarith
  obtain ⟨hlt, -, hrR, hr1, -⟩ := hsz c hc1 1 le_rfl h1c
  obtain ⟨-, -, -, hcN⟩ := hq c hc2 1 le_rfl
  obtain ⟨-, hM1, -⟩ := chiSh_spec P hc0 (le_refl (1 : ℝ))
  set x1 := chiSh P c 1 with hx1
  set R := x1 - xiStar with hR
  have hR0 : 0 < R := sub_pos.mpr hlt
  have hepsA : epsA c 1 = lam c := by unfold epsA; simp
  rw [hepsA] at hrR
  have hbN : b ∈ combNMid := by
    have : |b.im - 1 / 2| < 17 / 64 := lt_of_le_of_lt hb (by norm_num)
    exact this
  have hb8 : |b.im - 1 / 2| < 1 / 8 := lt_of_le_of_lt hb (by norm_num)
  have hGint := (integrableOn_two_deriv_Mc_phi P c hδ0 hδ1 hb8).mono_set
    (Ioc_subset_Ioi_self : Ioc xiStar x1 ⊆ Ioi xiStar)
  have hgM : IntegrableOn (fun y : ℝ => 2 * deriv (Mc P c) y) (Ioc xiStar x1) :=
    (integrableOn_deriv_Mc_Ioc P rfl hδ0 hδ1).const_mul 2
  have hgMC : IntegrableOn (fun y : ℝ => ((2 * deriv (Mc P c) y : ℝ) : ℂ)) (Ioc xiStar x1) := hgM.ofReal
  have hA : IntegrableOn (fun y : ℝ => ((2 * deriv (Mc P c) y : ℝ) : ℂ) * phiZeta (xiStar : ℂ) b) (Ioc xiStar x1) :=
    hgMC.mul_const _
  have hint3 : ∫ y in Ioc xiStar x1, ((2 * deriv (Mc P c) y : ℝ) : ℂ) = (3 / 2 : ℂ) := by
    have h := integral_two_deriv_Mc P (c := c) (x := x1) rfl hδ0 hδ1 hlt
    rw [hM1] at h
    rw [integral_complex_ofReal, h]
    push_cast; norm_num
  -- decomposition
  have hdec : (∫ y in Ioc xiStar x1, ((2 * deriv (Mc P c) y : ℝ) : ℂ) * phiZeta (y : ℂ) b) -
      (3 / 2 : ℂ) * phiZeta (xiStar : ℂ) b =
      ∫ y in Ioc xiStar x1, ((2 * deriv (Mc P c) y : ℝ) : ℂ) * (phiZeta (y : ℂ) b - phiZeta (xiStar : ℂ) b) := by
    have h5 : ∫ y in Ioc xiStar x1, ((2 * deriv (Mc P c) y : ℝ) : ℂ) * phiZeta (xiStar : ℂ) b =
        (3 / 2 : ℂ) * phiZeta (xiStar : ℂ) b := by
      rw [integral_mul_const, hint3]
    rw [← h5, ← integral_sub hGint hA]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [mul_sub]
  rw [hdec]
  -- pointwise domination
  set H : ℝ → ℝ := fun y => Cs * R * (c * rhoU y) + C4 * Cs / π with hH
  have hrhoI : IntegrableOn rhoU (Ioc xiStar x1) := by
    have h0 : IntegrableOn rhoU (Icc xiStar x1) :=
      (continuousOn_rhoU.mono (fun y (hy : y ∈ Icc xiStar x1) => show y ∈ Ici xiStar from hy.1)).integrableOn_Icc
    exact h0.mono_set Ioc_subset_Icc_self
  have hHI : IntegrableOn H (Ioc xiStar x1) := by
    have h5 : IntegrableOn (fun y : ℝ => Cs * R * c * rhoU y + C4 * Cs / π) (Ioc xiStar x1) :=
      (hrhoI.const_mul (Cs * R * c)).add (integrableOn_const (by simp))
    exact h5.congr_fun (fun y _ => by simp only [hH]; ring) measurableSet_Ioc
  have hdom : ∀ y ∈ Ioc xiStar x1,
      ‖((2 * deriv (Mc P c) y : ℝ) : ℂ) * (phiZeta (y : ℂ) b - phiZeta (xiStar : ℂ) b)‖ ≤ H y := by
    intro y hy
    have hy1 : xiStar < y := hy.1
    have hyR : y - xiStar ≤ R := by rw [hR]; linarith [hy.2]
    have hr0 : 0 < y - xiStar := sub_pos.mpr hy1
    have hr1' : y - xiStar ≤ 1 := hyR.trans hr1
    have hsb := hsub 0 (by norm_num) (y := y) (b := b) hy1.le hbN
    simp only [combPhiDeriv_zero] at hsb
    have hd4 := (h4 (delta P c) hδ0 hδ1 y hy1).1
    rw [min_eq_left hr1'] at hd4
    have hexp : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := xiStar_pos; nlinarith [Real.pi_pos])
    have hd4' : |deriv (dphi (delta P c)) y| ≤ C4 * (y - xiStar) ^ (-(1 : ℝ) / 2) := by
      calc _ ≤ C4 * (y - xiStar) ^ (-(1 : ℝ) / 2) * Real.exp (-(π * y)) := hd4
        _ ≤ C4 * (y - xiStar) ^ (-(1 : ℝ) / 2) * 1 := by
            apply mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := mul_one _
    have hgM_le : |2 * deriv (Mc P c) y| ≤ c * rhoU y + |deriv (dphi (delta P c)) y| / π := by
      rw [two_deriv_Mc P c hy1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg hc0.le (rhoU_nonneg y)), abs_div, abs_of_pos hpi]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hφ : ‖phiZeta (y : ℂ) b - phiZeta (xiStar : ℂ) b‖ ≤ Cs * (y - xiStar) := hsb
    have hr_le := rpow_neg_half_mul_le_one hr0 hr1'
    calc |2 * deriv (Mc P c) y| * ‖phiZeta (y : ℂ) b - phiZeta (xiStar : ℂ) b‖
        ≤ (c * rhoU y + |deriv (dphi (delta P c)) y| / π) * (Cs * (y - xiStar)) :=
          mul_le_mul hgM_le hφ (norm_nonneg _) (add_nonneg (mul_nonneg hc0.le (rhoU_nonneg y)) (by positivity))
      _ = Cs * (y - xiStar) * (c * rhoU y) + |deriv (dphi (delta P c)) y| * (y - xiStar) / π * Cs := by ring
      _ ≤ Cs * R * (c * rhoU y) + C4 * Cs / π := by
          have t1 : Cs * (y - xiStar) * (c * rhoU y) ≤ Cs * R * (c * rhoU y) := by
            have : 0 ≤ c * rhoU y := mul_nonneg hc0.le (rhoU_nonneg y)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyR hCs.le) this
          have t2 : |deriv (dphi (delta P c)) y| * (y - xiStar) / π * Cs ≤ C4 * Cs / π := by
            have : |deriv (dphi (delta P c)) y| * (y - xiStar) ≤ C4 := by
              calc _ ≤ C4 * (y - xiStar) ^ (-(1 : ℝ) / 2) * (y - xiStar) :=
                    mul_le_mul_of_nonneg_right hd4' hr0.le
                _ = C4 * ((y - xiStar) ^ (-(1 : ℝ) / 2) * (y - xiStar)) := by ring
                _ ≤ C4 * 1 := mul_le_mul_of_nonneg_left hr_le hC4.le
                _ = C4 := mul_one _
            calc _ = (|deriv (dphi (delta P c)) y| * (y - xiStar)) * Cs / π := by ring
              _ ≤ C4 * Cs / π := by gcongr
          linarith only [t1, t2]
  refine (norm_integral_le_of_norm_le hHI (ae_restrict_of_forall_mem measurableSet_Ioc hdom)).trans ?_
  -- evaluate ∫ H
  have hρint : ∫ y in Ioc xiStar x1, rhoU y = 2 * cumulN x1 := by
    unfold cumulN
    rw [← intervalIntegral.integral_of_le hlt.le]; ring
  have hHval : ∫ y in Ioc xiStar x1, H y = Cs * R * (c * (2 * cumulN x1)) + C4 * Cs / π * R := by
    have : ∫ y in Ioc xiStar x1, H y = (Cs * R * c) * (∫ y in Ioc xiStar x1, rhoU y) +
        ∫ y in Ioc xiStar x1, C4 * Cs / π := by
      rw [← integral_const_mul, ← integral_add (hrhoI.const_mul _) (integrableOn_const (by simp))]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hH]; ring
    rw [this, hρint, setIntegral_const]
    simp only [Real.volume_real_Ioc_of_le hlt.le, smul_eq_mul]
    rw [← hR]; ring
  rw [hHval]
  have hcN' : c * cumulN x1 ≤ 9 / 8 := by
    have := hcN
    norm_num at this
    linarith
  calc Cs * R * (c * (2 * cumulN x1)) + C4 * Cs / π * R
      = Cs * R * (2 * (c * cumulN x1)) + C4 * Cs / π * R := by ring
    _ ≤ Cs * R * (2 * (9 / 8)) + C4 * Cs / π * R := by
        have : 0 ≤ Cs * R := by positivity
        have := mul_le_mul_of_nonneg_left (show 2 * (c * cumulN x1) ≤ 2 * (9 / 8) by linarith) this
        linarith
    _ = R * (Cs * (9 / 4 + C4 / π)) := by ring
    _ ≤ (5 / 2 * lam c) * (Cs * (9 / 4 + C4 / π)) := by
        apply mul_le_mul_of_nonneg_right hrR (by positivity)
    _ = 5 / 2 * Cs * (9 / 4 + C4 / π) * lam c := by ring

/-- **Change of variables** `y = χ^sh_a`: `∫_1^∞ 2 φ_{χ^sh_a} da = ∫_{χ_1}^∞ 2 M_c' φ_y dy`, with integrability. -/
theorem integral_F_eq (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ b : ℂ, |b.im - 1 / 2| < 1 / 8 →
    IntegrableOn (fun a : ℝ => (2 : ℂ) * phiZeta (chiSh P c a : ℂ) b) (Ioi 1) ∧
      ∫ a in Ioi 1, (2 : ℂ) * phiZeta (chiSh P c a : ℂ) b =
        ∫ y in Ioi (chiSh P c 1), ((2 * deriv (Mc P c) y : ℝ) : ℂ) * phiZeta (y : ℂ) b := by
  obtain ⟨c1, hc1, hcal⟩ := chiSh_calculus P
  have hKd := P.Kδ_pos
  refine ⟨max c1 ((16 * P.Kδ) ^ 2 + 1), le_trans hc1 (le_max_left _ _), fun c hc b hb => ?_⟩
  have hcc : c1 ≤ c := (le_max_left _ _).trans hc
  have hc4 : (16 * P.Kδ) ^ 2 + 1 ≤ c := (le_max_right _ _).trans hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  have hδ0 := delta_pos P hc1'
  have hδ1 := delta_lt_quarter P hc4
  obtain ⟨hj, hpos⟩ := hcal c hcc
  have hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt (chiSh P c) (xj1 P c a) a := fun a ha => (hj a ha).1
  have hmono := chiSh_strictMonoOn hjet hpos
  have hcont : ∀ a : ℝ, 1 ≤ a → ContinuousAt (chiSh P c) a := fun a ha =>
    (hjet a (by linarith)).continuousAt
  have himg := chiSh_image hmono hcont (chiSh_tendsto_atTop hc0)
  have hder : ∀ a ∈ Ioi (1 : ℝ), HasDerivWithinAt (chiSh P c) (xj1 P c a) (Ioi 1) a := fun a ha =>
    (hjet a (by have := ha.out; linarith)).hasDerivWithinAt
  have hinj : InjOn (chiSh P c) (Ioi 1) := hmono.injOn.mono (fun a ha => le_of_lt ha)
  set G : ℝ → ℂ := fun y => ((2 * deriv (Mc P c) y : ℝ) : ℂ) * phiZeta (y : ℂ) b with hG
  have hGint : IntegrableOn G (chiSh P c '' Ioi 1) := by
    rw [himg]
    obtain ⟨hlt, -, -⟩ := chiSh_spec P hc0 (le_refl (1 : ℝ))
    exact (integrableOn_two_deriv_Mc_phi P c hδ0 hδ1 hb).mono_set (Ioi_subset_Ioi hlt.le)
  have heq : ∀ a ∈ Ioi (1 : ℝ), |xj1 P c a| • G (chiSh P c a) = (2 : ℂ) * phiZeta (chiSh P c a : ℂ) b := by
    intro a ha
    have ha1 : 1 ≤ a := le_of_lt ha
    have hx : 0 < xj1 P c a := hpos a ha1
    have hM : deriv (Mc P c) (chiSh P c a) ≠ 0 := by
      intro h0
      have : xj1 P c a = 0 := by unfold xj1; rw [h0]; simp
      exact hx.ne' this
    rw [abs_of_pos hx, Complex.real_smul]
    simp only [hG]
    have hone : xj1 P c a * deriv (Mc P c) (chiSh P c a) = 1 := by
      unfold xj1; exact inv_mul_cancel₀ hM
    have : ((xj1 P c a : ℝ) : ℂ) * ((2 * deriv (Mc P c) (chiSh P c a) : ℝ) : ℂ) = 2 := by
      have h2 : xj1 P c a * (2 * deriv (Mc P c) (chiSh P c a)) = 2 := by linarith only [hone]
      exact_mod_cast h2
    rw [← mul_assoc, this]
  have hint := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hder hinj G).mp hGint
  refine ⟨hint.congr_fun heq measurableSet_Ioi, ?_⟩
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj G
  rw [himg] at h2
  calc ∫ a in Ioi (1 : ℝ), (2 : ℂ) * phiZeta (chiSh P c a : ℂ) b
      = ∫ a in Ioi (1 : ℝ), |xj1 P c a| • G (chiSh P c a) :=
        (setIntegral_congr_fun measurableSet_Ioi heq).symm
    _ = ∫ y in Ioi (chiSh P c 1), G y := h2.symm

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
