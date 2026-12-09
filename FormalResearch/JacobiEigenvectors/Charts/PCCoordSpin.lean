module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordSpin
public import FormalResearch.JacobiEigenvectors.Charts.PCCoordSoft

/-!
# Paper J, Phase II (WP4, Goal 3): M0 spin-chain satisfiability instance

Instantiates `exists_soft_pc_coord` and `exists_soft_pc_shift_corr` (`Charts/PCCoordSoft.lean`)
on the M0 spin chain `spinFamily` (`G_h = 1`, `B_h = 0`, `L = 1`, `u_c = 1/2`, `X_s^+ = 1`),
and verifies the exact leading shift `μ_0(α) = α / 2` (`0 ≤ α ≤ δ_0`) via the closed-form
action integral `∫_0^1 arccos(X / (2 √(u (1 - u)))) du = π (1 - X) / 2`, as well as
`μ_2(α) = 0` and `B̂_1(α, z) = 0` for the zero first-order forcing `f_2 = 0`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology Real intervalIntegral MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA

/-! ### Exact action integral for the M0 spin chain -/

/-- Exact spin-chain well action: for `0 < X ≤ 1`,
`∫ u in 0..1, arccos (X / (2 √(u (1 - u)))) = π * (1 - X) / 2`. -/
lemma spin_action_integral {X : ℝ} (hX0 : 0 < X) (hX1 : X ≤ 1) :
    ∫ u in (0 : ℝ)..1, Real.arccos (X / (2 * Real.sqrt (u * (1 - u)))) = Real.pi * (1 - X) / 2 := by
  rcases hX1.eq_or_lt with rfl | hXlt
  · rw [sub_self, mul_zero, zero_div]
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hae : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        Real.arccos (1 / (2 * Real.sqrt (u * (1 - u)))) = 0 := by
      have hne1 : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)), u ≠ 1 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton 1)] with u hu _; exact hu
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with u hu h1
      have hpos : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr (lt_of_le_of_ne hu.2 h1))
      have hle : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
      have hsq : Real.sqrt (u * (1 - u)) ≤ 1 / 2 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
      refine Real.arccos_eq_zero.mpr ?_
      rw [one_le_div (by positivity)]; linarith
    rw [integral_congr_ae hae, integral_zero]
  · -- `0 < X < 1`: let `r = √(1 - X^2) ∈ (0, 1)` and reduce via `u = (1 + t) / 2` to `t ∈ (-r, r)`
    set r := Real.sqrt (1 - X ^ 2)
    have h1X2 : 0 < 1 - X ^ 2 := by nlinarith
    have hr_pos : 0 < r := Real.sqrt_pos.mpr h1X2
    have hr_lt1 : r < 1 := by
      dsimp only [r]; rw [Real.sqrt_lt' one_pos]; nlinarith
    have hr2 : r ^ 2 = 1 - X ^ 2 := Real.sq_sqrt h1X2.le
    set uL := (1 - r) / 2
    set uR := (1 + r) / 2
    have huL_pos : 0 < uL := by dsimp only [uL]; linarith
    have huL_lt_uR : uL < uR := by dsimp only [uL, uR]; linarith
    have huR_lt1 : uR < 1 := by dsimp only [uR]; linarith
    set φ : ℝ → ℝ := fun u => Real.arccos (X / (2 * Real.sqrt (u * (1 - u))))
    have hφ_zero : ∀ u ∈ Ioo (0 : ℝ) 1, (u < uL ∨ uR < u) → φ u = 0 := by
      intro u hu hor
      have hpos : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr hu.2)
      have h1 : r ^ 2 < (2 * u - 1) ^ 2 := by
        rcases hor with hL | hR
        · have : r < -(2 * u - 1) := by dsimp only [uL] at hL; linarith
          nlinarith
        · have : r < 2 * u - 1 := by dsimp only [uR] at hR; linarith
          nlinarith
      have h2 : 4 * (u * (1 - u)) < X ^ 2 := by nlinarith [hr2]
      have h3 : 2 * Real.sqrt (u * (1 - u)) < X := by
        have hsq : (2 * Real.sqrt (u * (1 - u))) ^ 2 = 4 * (u * (1 - u)) := by
          rw [mul_pow, Real.sq_sqrt hpos.le]; norm_num
        nlinarith [Real.sqrt_nonneg (u * (1 - u))]
      exact Real.arccos_eq_zero.mpr ((one_le_div (by positivity)).mpr h3.le)
    have hint_L : ∫ u in (0 : ℝ)..uL, φ u = 0 := by
      rw [intervalIntegral.integral_of_le huL_pos.le]
      have hne : ∀ᵐ u ∂(volume.restrict (Ioc 0 uL)), u ≠ uL := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton uL)] with u hu _; exact hu
      have hae : ∀ᵐ u ∂(volume.restrict (Ioc 0 uL)), φ u = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with u hu hune
        exact hφ_zero u ⟨hu.1, lt_of_le_of_lt hu.2 (huL_lt_uR.trans huR_lt1)⟩ (Or.inl (lt_of_le_of_ne hu.2 hune))
      rw [integral_congr_ae hae, integral_zero]
    have hint_R : ∫ u in uR..1, φ u = 0 := by
      rw [intervalIntegral.integral_of_le huR_lt1.le]
      have hne : ∀ᵐ u ∂(volume.restrict (Ioc uR 1)), u ≠ 1 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton 1)] with u hu _; exact hu
      have hae : ∀ᵐ u ∂(volume.restrict (Ioc uR 1)), φ u = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with u hu hune
        exact hφ_zero u ⟨huL_pos.trans (huL_lt_uR.trans hu.1), lt_of_le_of_ne hu.2 hune⟩ (Or.inr hu.1)
      rw [integral_congr_ae hae, integral_zero]
    have hφ_cont : ContinuousOn φ (Icc uL uR) := by
      refine Real.continuous_arccos.comp_continuousOn ?_
      refine continuousOn_const.div (continuousOn_const.mul (by fun_prop)) (fun u hu => ?_)
      have hpos : 0 < u * (1 - u) := mul_pos (lt_of_lt_of_le huL_pos hu.1) (sub_pos.mpr (lt_of_le_of_lt hu.2 huR_lt1))
      positivity
    have hi1 : IntervalIntegrable φ volume 0 uL := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      rw [uIoc_of_le huL_pos.le]
      show ∀ᵐ u ∂(volume.restrict (Ioc 0 uL)), (0 : ℝ) = φ u
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton uL)] with u hune hu
      exact (hφ_zero u ⟨hu.1, lt_of_le_of_lt hu.2 (huL_lt_uR.trans huR_lt1)⟩ (Or.inl (lt_of_le_of_ne hu.2 hune))).symm
    have hi2 : IntervalIntegrable φ volume uL uR :=
      (hφ_cont.mono (by rw [uIcc_of_le huL_lt_uR.le])).intervalIntegrable
    have hi3 : IntervalIntegrable φ volume uR 1 := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      rw [uIoc_of_le huR_lt1.le]
      show ∀ᵐ u ∂(volume.restrict (Ioc uR 1)), (0 : ℝ) = φ u
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton 1)] with u hune hu
      exact (hφ_zero u ⟨huL_pos.trans (huL_lt_uR.trans hu.1), lt_of_le_of_ne hu.2 hune⟩ (Or.inr hu.1)).symm
    have hsplit : ∫ u in (0 : ℝ)..1, φ u = ∫ u in uL..uR, φ u := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
      rw [hint_L, zero_add] at h1; rw [← h1, hint_R, add_zero] at h2; exact h2.symm
    -- Substitute `u = (1 + t) / 2` (`t ∈ [-r, r]`)
    set ψ : ℝ → ℝ := fun t => Real.arccos (X / Real.sqrt (1 - t ^ 2))
    have hsub : ∫ u in uL..uR, φ u = (1 / 2 : ℝ) * ∫ t in (-r)..r, ψ t := by
      have h1 := intervalIntegral.integral_comp_mul_add (a := -r) (b := r) (f := φ) (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2)
      rw [show (1 / 2 : ℝ) * (-r) + 1 / 2 = uL by dsimp only [uL]; ring,
          show (1 / 2 : ℝ) * r + 1 / 2 = uR by dsimp only [uR]; ring, smul_eq_mul] at h1
      have h2 : ∫ u in uL..uR, φ u = (1 / 2 : ℝ) * ∫ t in (-r)..r, φ ((1 / 2 : ℝ) * t + 1 / 2) := by
        linarith
      rw [h2]; congr 1
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [uIcc_of_le (by linarith)] at ht
      dsimp only [φ, ψ]
      have hprod : ((1 / 2 : ℝ) * t + 1 / 2) * (1 - ((1 / 2 : ℝ) * t + 1 / 2)) = (1 - t ^ 2) / 4 := by ring
      rw [hprod, Real.sqrt_div (by nlinarith [ht.1, ht.2, hr_lt1]),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      congr 1; field_simp
    -- Antiderivative `G(t) = t * arccos(X / √(1 - t^2)) + arctan(X * t / √(r^2 - t^2)) - X * arcsin(t / r)` on `(-r, r)`
    set G : ℝ → ℝ := fun t =>
      t * Real.arccos (X / Real.sqrt (1 - t ^ 2)) +
        Real.arctan (X * t / Real.sqrt (r ^ 2 - t ^ 2)) -
        X * Real.arcsin (t / r)
    have hG_deriv : ∀ t ∈ Ioo (-r) r, HasDerivAt G (ψ t) t := by
      intro t ht
      have hrt : 0 < r ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [hr2, hrt]
      have hsq1 : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
      have hsqr : 0 < Real.sqrt (r ^ 2 - t ^ 2) := Real.sqrt_pos.mpr hrt
      have hq_lt1 : X / Real.sqrt (1 - t ^ 2) < 1 := by
        rw [div_lt_one hsq1]
        have : X ^ 2 < 1 - t ^ 2 := by linarith [hr2, hrt]
        rw [← Real.sqrt_sq hX0.le]; exact Real.sqrt_lt_sqrt (sq_nonneg X) this
      have hq_gt : -1 < X / Real.sqrt (1 - t ^ 2) := by
        have : 0 < X / Real.sqrt (1 - t ^ 2) := div_pos hX0 hsq1; linarith
      -- Term 1: `t * arccos(X / √(1 - t^2))`
      have hd_1t : HasDerivAt (fun s => 1 - s ^ 2) (-(2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_sub 1
      have hd_sq1 : HasDerivAt (fun s => Real.sqrt (1 - s ^ 2)) (-(2 * t) / (2 * Real.sqrt (1 - t ^ 2))) t :=
        hd_1t.sqrt h1t.ne'
      have hd_q : HasDerivAt (fun s => X / Real.sqrt (1 - s ^ 2))
          (-(X * (-(2 * t) / (2 * Real.sqrt (1 - t ^ 2)))) / Real.sqrt (1 - t ^ 2) ^ 2) t :=
        ((hasDerivAt_const t X).div hd_sq1 hsq1.ne').congr_deriv (by ring)
      have hd_acos : HasDerivAt (fun s => Real.arccos (X / Real.sqrt (1 - s ^ 2)))
          (-(1 / Real.sqrt (1 - (X / Real.sqrt (1 - t ^ 2)) ^ 2)) *
            (-(X * (-(2 * t) / (2 * Real.sqrt (1 - t ^ 2)))) / Real.sqrt (1 - t ^ 2) ^ 2)) t := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_arccos hq_gt.ne' hq_lt1.ne).comp t hd_q
      have hd_t1 := (hasDerivAt_id t).mul hd_acos
      -- Term 2: `arctan(X * t / √(r^2 - t^2))`
      have hd_rt : HasDerivAt (fun s => r ^ 2 - s ^ 2) (-(2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_sub (r ^ 2)
      have hd_sqr : HasDerivAt (fun s => Real.sqrt (r ^ 2 - s ^ 2)) (-(2 * t) / (2 * Real.sqrt (r ^ 2 - t ^ 2))) t :=
        hd_rt.sqrt hrt.ne'
      have hd_w : HasDerivAt (fun s => X * s / Real.sqrt (r ^ 2 - s ^ 2))
          ((X * Real.sqrt (r ^ 2 - t ^ 2) - X * t * (-(2 * t) / (2 * Real.sqrt (r ^ 2 - t ^ 2)))) /
            Real.sqrt (r ^ 2 - t ^ 2) ^ 2) t :=
        (((hasDerivAt_id t).const_mul X).div hd_sqr hsqr.ne').congr_deriv (by dsimp only [id_eq]; ring)
      have hd_t2 : HasDerivAt (fun s => Real.arctan (X * s / Real.sqrt (r ^ 2 - s ^ 2)))
          ((1 + (X * t / Real.sqrt (r ^ 2 - t ^ 2)) ^ 2)⁻¹ *
            ((X * Real.sqrt (r ^ 2 - t ^ 2) - X * t * (-(2 * t) / (2 * Real.sqrt (r ^ 2 - t ^ 2)))) /
              Real.sqrt (r ^ 2 - t ^ 2) ^ 2)) t :=
        ((Real.hasDerivAt_arctan _).comp t hd_w).congr_deriv (by ring)
      -- Term 3: `X * arcsin(t / r)`
      have htr_lt : t / r < 1 := (div_lt_one hr_pos).mpr ht.2
      have htr_gt : -1 < t / r := by rw [lt_div_iff₀ hr_pos]; linarith [ht.1]
      have hd_tr : HasDerivAt (fun s => s / r) (1 / r) t := by
        simpa using (hasDerivAt_id t).div_const r
      have hd_t3 : HasDerivAt (fun s => X * Real.arcsin (s / r))
          (X * ((1 / Real.sqrt (1 - (t / r) ^ 2)) * (1 / r))) t := by
        have h := (Real.hasDerivAt_arcsin htr_gt.ne' htr_lt.ne).comp t hd_tr
        simpa only [Function.comp_def] using h.const_mul X
      refine ((hd_t1.add hd_t2).sub hd_t3).congr_deriv ?_
      have hsq_1t : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
      have hsq_rt : Real.sqrt (r ^ 2 - t ^ 2) ^ 2 = r ^ 2 - t ^ 2 := Real.sq_sqrt hrt.le
      have hsq_q : Real.sqrt (1 - (X / Real.sqrt (1 - t ^ 2)) ^ 2) = Real.sqrt (r ^ 2 - t ^ 2) / Real.sqrt (1 - t ^ 2) := by
        rw [← Real.sqrt_div hrt.le, div_pow, hsq_1t]
        congr 1; field_simp [h1t.ne']; linarith [hr2]
      have hsq_tr : Real.sqrt (1 - (t / r) ^ 2) = Real.sqrt (r ^ 2 - t ^ 2) / r := by
        rw [div_pow, show 1 - t ^ 2 / r ^ 2 = (r ^ 2 - t ^ 2) / r ^ 2 by field_simp [hr_pos.ne'],
          Real.sqrt_div hrt.le, Real.sqrt_sq hr_pos.le]
      have h1w : 1 + (X * t / Real.sqrt (r ^ 2 - t ^ 2)) ^ 2 = r ^ 2 * (1 - t ^ 2) / (r ^ 2 - t ^ 2) := by
        rw [div_pow, hsq_rt]; field_simp [hrt.ne']; nlinarith only [hr2]
      rw [hsq_q, hsq_tr, h1w, hsq_1t, hsq_rt]
      have hden1 : 1 - t ^ 2 ≠ 0 := h1t.ne'
      have hden2 : r ^ 2 - t ^ 2 ≠ 0 := hrt.ne'
      dsimp only [ψ, id_eq]
      field_simp [hden1, hden2, hsq1.ne', hsqr.ne', hr_pos.ne']
      ring_nf; rw [hsq_rt]; ring
    -- Apply FTC on `[-s, s]` for `s ∈ (0, r)` and take `s → r⁻`
    have hftc_s : ∀ s ∈ Ioo (0 : ℝ) r, ∫ t in (-s)..s, ψ t = G s - G (-s) := by
      intro s hs
      have hsub_s : Icc (-s) s ⊆ Ioo (-r) r := fun t ht => ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.2]⟩
      have hψc : ContinuousOn ψ (Icc (-r) r) := by
        refine Real.continuous_arccos.comp_continuousOn ?_
        refine continuousOn_const.div (by fun_prop) (fun t ht => ?_)
        have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hr_lt1]
        positivity
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hG_deriv t (hsub_s (by rwa [uIcc_of_le (by linarith [hs.1])] at ht)))
        ((hψc.mono (by rw [uIcc_of_le (by linarith [hs.1])]; exact Icc_subset_Icc (by linarith [hs.2]) hs.2.le)).intervalIntegrable)
    -- `lim_{s → r⁻} (G s - G (-s)) = π * (1 - X)`
    have hψ_cont_r : ContinuousOn ψ (Icc (-r) r) := by
      refine Real.continuous_arccos.comp_continuousOn ?_
      refine continuousOn_const.div (by fun_prop) (fun t ht => ?_)
      have : 0 < 1 - t ^ 2 := by nlinarith only [ht.1, ht.2, hr_lt1, hr_pos]
      positivity
    have hlim_int : Tendsto (fun s => ∫ t in (-s)..s, ψ t) (𝓝[<] r) (𝓝 (∫ t in (-r)..r, ψ t)) := by
      have hint_r : IntervalIntegrable ψ volume (-r) r :=
        (hψ_cont_r.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
      have hcont_R : ContinuousWithinAt (fun s => ∫ t in (0 : ℝ)..s, ψ t) (Icc (-r) r) r :=
        (hasDerivWithinAt_integral_right_Icc ⟨by linarith, by linarith⟩ hψ_cont_r (right_mem_Icc.mpr (by linarith))).continuousWithinAt
      have hcont_L : ContinuousWithinAt (fun s => ∫ t in (0 : ℝ)..(-s), ψ t) (Icc (-r) r) r := by
        have h1 : ContinuousWithinAt (fun u => ∫ t in (0 : ℝ)..u, ψ t) (Icc (-r) r) (-r) :=
          (hasDerivWithinAt_integral_right_Icc (a := -r) (b := r) (c := 0) (x := -r)
            ⟨by linarith, by linarith⟩ hψ_cont_r (left_mem_Icc.mpr (by linarith))).continuousWithinAt
        exact h1.comp continuous_neg.continuousWithinAt (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      have hsub_t : Tendsto (fun s => (∫ t in (0 : ℝ)..s, ψ t) - (∫ t in (0 : ℝ)..(-s), ψ t)) (𝓝[<] r)
          (𝓝 ((∫ t in (0 : ℝ)..r, ψ t) - (∫ t in (0 : ℝ)..(-r), ψ t))) := by
        have hnh : Icc (-r) r ∈ 𝓝[<] r :=
          mem_nhdsWithin.mpr ⟨Ioi (-r), isOpen_Ioi, by show -r < r; linarith,
            fun s ⟨hs1, hs2⟩ => ⟨(mem_Ioi.mp hs1).le, (mem_Iio.mp hs2).le⟩⟩
        exact (hcont_R.sub hcont_L).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnh))
      have hlim_eq : (∫ t in (0 : ℝ)..r, ψ t) - (∫ t in (0 : ℝ)..(-r), ψ t) = ∫ t in (-r)..r, ψ t := by
        have hi_a : IntervalIntegrable ψ volume (-r) 0 :=
          (hψ_cont_r.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
        have hi_b : IntervalIntegrable ψ volume 0 r :=
          (hψ_cont_r.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
        rw [intervalIntegral.integral_symm (-r) 0]
        linarith [intervalIntegral.integral_add_adjacent_intervals hi_a hi_b]
      rw [hlim_eq] at hsub_t
      refine hsub_t.congr' ?_
      filter_upwards [mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hr_pos, fun s hs => hs⟩] with s ⟨hs0, hsr⟩
      have hs0' : 0 < s := mem_Ioi.mp hs0
      have hsr' : s < r := mem_Iio.mp hsr
      have hi_a : IntervalIntegrable ψ volume (-s) 0 :=
        (hψ_cont_r.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
      have hi_b : IntervalIntegrable ψ volume 0 s :=
        (hψ_cont_r.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) hsr'.le)).intervalIntegrable
      rw [intervalIntegral.integral_symm (-s) 0]
      linarith [intervalIntegral.integral_add_adjacent_intervals hi_a hi_b]
    have hlim_G : Tendsto (fun s => G s - G (-s)) (𝓝[<] r) (𝓝 (Real.pi * (1 - X))) := by
      -- Since `G` is odd: `G (-s) = -G s`, so `G s - G (-s) = 2 * G s`!
      have hodd : ∀ s ∈ Ioo (0 : ℝ) r, G s - G (-s) = 2 * G s := fun s _ => by
        dsimp only [G]
        rw [neg_sq, mul_neg, neg_div, Real.arctan_neg, neg_div, Real.arcsin_neg]
        ring
      have h1 : Tendsto (fun s => s * Real.arccos (X / Real.sqrt (1 - s ^ 2))) (𝓝[<] r) (𝓝 0) := by
        have hsq : Real.sqrt (1 - r ^ 2) = X := by
          rw [show 1 - r ^ 2 = X ^ 2 by linarith [hr2], Real.sqrt_sq hX0.le]
        have hc : ContinuousAt (fun s => s * Real.arccos (X / Real.sqrt (1 - s ^ 2))) r := by
          refine continuousAt_id.mul (Real.continuous_arccos.continuousAt.comp ?_)
          refine continuousAt_const.div ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt) ?_
          rw [hsq]; exact hX0.ne'
        have hval : r * Real.arccos (X / Real.sqrt (1 - r ^ 2)) = 0 := by
          rw [hsq, div_self hX0.ne', Real.arccos_one, mul_zero]
        rw [← hval]; exact hc.continuousWithinAt
      have h2 : Tendsto (fun s => Real.arctan (X * s / Real.sqrt (r ^ 2 - s ^ 2))) (𝓝[<] r) (𝓝 (Real.pi / 2)) := by
        refine (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_
        -- `X * s / √(r^2 - s^2) → +∞` as `s → r⁻`
        rw [Filter.tendsto_atTop]
        intro M
        have hM_pos : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        set ε := min (r / 2) ((X * (r / 2) / max M 1) ^ 2 / (2 * r))
        have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (by positivity)
        filter_upwards [mem_nhdsWithin.mpr ⟨Ioi (r - ε), isOpen_Ioi, by show r - ε < r; linarith, fun s hs => hs⟩] with s ⟨hs1, hs2⟩
        have hs1' : r - ε < s := mem_Ioi.mp hs1
        have hs2' : s < r := mem_Iio.mp hs2
        have hs_lo : r / 2 < s := by linarith [min_le_left (r / 2) ((X * (r / 2) / max M 1) ^ 2 / (2 * r))]
        have hrt_pos : 0 < r ^ 2 - s ^ 2 := by nlinarith only [hs_lo, hs2', hr_pos]
        have hrt_le : r ^ 2 - s ^ 2 < (X * (r / 2) / max M 1) ^ 2 := by
          have h1' : r - s < (X * (r / 2) / max M 1) ^ 2 / (2 * r) := by
            linarith [min_le_right (r / 2) ((X * (r / 2) / max M 1) ^ 2 / (2 * r))]
          have h2' : r + s < 2 * r := by linarith
          calc r ^ 2 - s ^ 2 = (r - s) * (r + s) := by ring
            _ < ((X * (r / 2) / max M 1) ^ 2 / (2 * r)) * (2 * r) :=
                mul_lt_mul'' h1' h2' (by linarith) (by linarith)
            _ = (X * (r / 2) / max M 1) ^ 2 := by field_simp [hr_pos.ne']
        have hsq_lt : Real.sqrt (r ^ 2 - s ^ 2) < X * (r / 2) / max M 1 := by
          rw [Real.sqrt_lt' (by positivity)]; exact hrt_le
        have hle1 : max M 1 ≤ X * s / Real.sqrt (r ^ 2 - s ^ 2) := by
          rw [le_div_iff₀ (Real.sqrt_pos.mpr hrt_pos)]
          have hmul := mul_le_mul_of_nonneg_left hsq_lt.le hM_pos.le
          rw [mul_div_cancel₀ _ hM_pos.ne'] at hmul
          nlinarith
        exact (le_max_left M 1).trans hle1
      have h3 : Tendsto (fun s => X * Real.arcsin (s / r)) (𝓝[<] r) (𝓝 (X * (Real.pi / 2))) := by
        have hc : ContinuousAt (fun s => X * Real.arcsin (s / r)) r :=
          continuousAt_const.mul (Real.continuous_arcsin.continuousAt.comp (continuousAt_id.div_const r))
        have hval : X * Real.arcsin (r / r) = X * (Real.pi / 2) := by
          rw [div_self hr_pos.ne', Real.arcsin_one]
        rw [← hval]; exact hc.continuousWithinAt
      have h2G : Tendsto (fun s => 2 * G s) (𝓝[<] r) (𝓝 (2 * (0 + Real.pi / 2 - X * (Real.pi / 2)))) :=
        ((h1.add h2).sub h3).const_mul 2
      rw [show 2 * (0 + Real.pi / 2 - X * (Real.pi / 2)) = Real.pi * (1 - X) by ring] at h2G
      refine h2G.congr' ?_
      filter_upwards [mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hr_pos, fun s hs => hs⟩] with s ⟨hs0, hsr⟩
      exact (hodd s ⟨hs0, hsr⟩).symm
    have heq_int : ∫ t in (-r)..r, ψ t = Real.pi * (1 - X) := by
      have hcongr : Tendsto (fun s => ∫ t in (-s)..s, ψ t) (𝓝[<] r) (𝓝 (Real.pi * (1 - X))) :=
        hlim_G.congr' (by
          filter_upwards [mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hr_pos, fun s hs => hs⟩] with s ⟨hs0, hsr⟩
          exact (hftc_s s ⟨hs0, hsr⟩).symm)
      exact tendsto_nhds_unique hlim_int hcongr
    rw [hsplit, hsub, heq_int]; ring

/-! ### M0 spin-chain satisfiability check for WP4 Goals 1 & 2 -/

private lemma spin_hypOn_singleton : HypOn spinFamily ({()} : Set Unit) := by
  -- Directly verify `Hyp` for `spinFamily` at `()`
  refine ⟨1, fun μ _ => ?_⟩
  rcases μ with ⟨⟩
  have h1 : spinFamily.L = 1 := rfl
  have hG0 : spinFamily.G 0 () = fun _ => 1 := rfl
  have hB0 : spinFamily.B 0 () = fun _ => 0 := rfl
  have hfP : ∀ u, fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) u = 2 * Real.sqrt (u * (1 - u)) := by
    intro u; simp [fPlus, E0, spinFamily]
  have hfM : ∀ u, fMinus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) u = -(2 * Real.sqrt (u * (1 - u))) := by
    intro u; simp [fMinus, E0, spinFamily]
  have hXsp : Xsp spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) = 1 := by
    unfold Xsp
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨1, 1 / 2, ⟨by norm_num, by rw [h1]; norm_num⟩, by rw [hfP]; norm_num⟩ ?_
      rintro _ ⟨u, _, rfl⟩; rw [hfP]
      have : Real.sqrt (u * (1 - u)) ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (u - 1 / 2)]⟩
      linarith
    · refine le_csSup ⟨1, by
        rintro _ ⟨u, _, rfl⟩; rw [hfP]
        have : Real.sqrt (u * (1 - u)) ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (u - 1 / 2)]⟩
        linarith⟩ ⟨1 / 2, ⟨by norm_num, by rw [h1]; norm_num⟩, by rw [hfP]; norm_num⟩
  have hXsm : Xsm spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) = -1 := by
    unfold Xsm
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨-1, by
        rintro _ ⟨u, _, rfl⟩; rw [hfM]
        have : Real.sqrt (u * (1 - u)) ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (u - 1 / 2)]⟩
        linarith⟩ ⟨1 / 2, ⟨by norm_num, by rw [h1]; norm_num⟩, by rw [hfM]; norm_num⟩
    · refine le_csInf ⟨-1, 1 / 2, ⟨by norm_num, by rw [h1]; norm_num⟩, by rw [hfM]; norm_num⟩ ?_
      rintro _ ⟨u, _, rfl⟩; rw [hfM]
      have : Real.sqrt (u * (1 - u)) ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (u - 1 / 2)]⟩
      linarith
  have hd2_p : deriv (deriv (fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()))) (1 / 2) = -4 := by
    have hev : deriv (fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ())) =ᶠ[𝓝 (1 / 2 : ℝ)]
        fun t => (1 - 2 * t) / Real.sqrt (t * (1 - t)) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
      have hpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
      have hp : HasDerivAt (fun s => s * (1 - s)) (1 - 2 * t) t := by
        have h := (hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)
        exact h.congr_deriv (by dsimp only [id_eq]; ring)
      have hs := (hp.sqrt hpos.ne').const_mul 2
      have hfeq : fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) = fun s => 2 * Real.sqrt (s * (1 - s)) :=
        funext hfP
      rw [hfeq, hs.deriv]; field_simp
    have hnum : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) (1 / 2) := by
      simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).const_sub 1
    have hpoly : HasDerivAt (fun s : ℝ => s * (1 - s)) 0 (1 / 2) := by
      have h := (hasDerivAt_id (1 / 2 : ℝ)).mul ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)
      exact h.congr_deriv (by norm_num)
    have hden : HasDerivAt (fun s : ℝ => Real.sqrt (s * (1 - s))) 0 (1 / 2) := by
      simpa using hpoly.sqrt (by norm_num : (1 / 2 : ℝ) * (1 - 1 / 2) ≠ 0)
    have hq : HasDerivAt (fun s : ℝ => (1 - 2 * s) / Real.sqrt (s * (1 - s))) (-4) (1 / 2) :=
      (hnum.div hden (by norm_num)).congr_deriv (by norm_num)
    rw [hev.deriv_eq, hq.deriv]
  have hd2_m : deriv (deriv (fMinus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()))) (1 / 2) = 4 := by
    have hfeq : fMinus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) =
        fun s => -fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) s := by
      ext s; rw [hfM, hfP]
    rw [hfeq]
    have h1 : deriv (fun s => -fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) s) =
        fun s => -deriv (fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ())) s := by
      ext s; exact deriv.neg
    rw [h1]
    have h2 : deriv (fun s => -deriv (fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ())) s) (1 / 2) =
        -deriv (deriv (fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()))) (1 / 2) := deriv.neg
    rw [h2, hd2_p]; norm_num
  refine ⟨zero_lt_one, fun _ _ => by simp [spinFamily], ?_, ?_, ?_⟩
  · intro X hlo hhi
    rw [hXsm] at hlo; rw [hXsp] at hhi
    have h1X : 0 < 1 - X ^ 2 := by nlinarith
    have hsq_le : Real.sqrt (1 - X ^ 2) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    set a := (1 - Real.sqrt (1 - X ^ 2)) / 2
    set b := (1 + Real.sqrt (1 - X ^ 2)) / 2
    have hT : ∀ u, Tfun spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) X u = 1 - X ^ 2 - (2 * u - 1) ^ 2 := by
      intro u; simp [Tfun, E0, spinFamily]; ring
    have hdT : ∀ u, deriv (Tfun spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) X) u = 4 - 8 * u := by
      intro u
      rw [show Tfun spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) X = fun t => 1 - X ^ 2 - (2 * t - 1) ^ 2 from funext hT]
      have h1' : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 u := by
        simpa using ((hasDerivAt_id u).const_mul 2).sub_const 1
      have h2' : HasDerivAt (fun t : ℝ => 1 - X ^ 2 - (2 * t - 1) ^ 2) (4 - 8 * u) u :=
        ((h1'.pow 2).const_sub (1 - X ^ 2)).congr_deriv (by ring)
      exact h2'.deriv
    refine ⟨a, b, by dsimp only [a]; linarith, by dsimp only [a, b]; linarith [Real.sqrt_nonneg (1 - X ^ 2)],
      by rw [h1]; dsimp only [b]; linarith, ?_, ?_, ?_, ?_, ?_⟩
    · ext u
      simp only [mem_inter_iff, mem_Icc, mem_setOf_eq]
      rw [hT, h1]
      constructor
      · rintro ⟨_, huT⟩
        have habs : |2 * u - 1| ≤ Real.sqrt (1 - X ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
        have h := abs_le.mp habs
        exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
      · rintro ⟨hua, hub⟩
        have habs : |2 * u - 1| ≤ Real.sqrt (1 - X ^ 2) :=
          abs_le.mpr ⟨by dsimp only [a] at hua; linarith, by dsimp only [b] at hub; linarith⟩
        have hsq' : (2 * u - 1) ^ 2 ≤ 1 - X ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [sq_abs, Real.sq_sqrt h1X.le] at this; exact this
        exact ⟨⟨by dsimp only [a] at hua; linarith, by dsimp only [b] at hub; linarith⟩, by linarith⟩
    · intro _; refine ⟨?_, ?_⟩
      · rw [hT]; dsimp only [a]
        rw [show 2 * ((1 - Real.sqrt (1 - X ^ 2)) / 2) - 1 = -Real.sqrt (1 - X ^ 2) by ring, neg_sq, Real.sq_sqrt h1X.le]; ring
      · rw [hdT]; dsimp only [a]; linarith [Real.sqrt_pos.mpr h1X]
    · intro _; refine ⟨?_, ?_⟩
      · rw [hT]; dsimp only [b]
        rw [show 2 * ((1 + Real.sqrt (1 - X ^ 2)) / 2) - 1 = Real.sqrt (1 - X ^ 2) by ring, Real.sq_sqrt h1X.le]; ring
      · rw [hdT]; dsimp only [b]; linarith [Real.sqrt_pos.mpr h1X]
    · intro ha
      have hsq1 : Real.sqrt (1 - X ^ 2) = 1 := by dsimp only [a] at ha; linarith
      have := congrArg (· ^ 2) hsq1; rw [Real.sq_sqrt h1X.le] at this
      simp only [spinFamily]; nlinarith
    · intro hb
      rw [h1] at hb
      have hsq1 : Real.sqrt (1 - X ^ 2) = 1 := by dsimp only [b] at hb; linarith
      have := congrArg (· ^ 2) hsq1; rw [Real.sq_sqrt h1X.le] at this
      simp only [spinFamily]; nlinarith
  · refine ⟨1 / 2, by norm_num, by rw [h1]; norm_num, fun u hu => ?_, by rw [hd2_p]; norm_num⟩
    rw [hXsp, hfP]
    constructor
    · intro h
      have hsq : Real.sqrt (u * (1 - u)) ^ 2 = (1 / 2) ^ 2 := by rw [show Real.sqrt (u * (1 - u)) = 1 / 2 by linarith]
      rw [Real.sq_sqrt (mul_nonneg hu.1 (by rw [h1] at hu; linarith [hu.2]))] at hsq; nlinarith
    · rintro rfl; norm_num
  · refine ⟨1 / 2, by norm_num, by rw [h1]; norm_num, fun u hu => ?_, by rw [hd2_m]; norm_num⟩
    rw [hXsm, hfM]
    constructor
    · intro h
      have hsq : Real.sqrt (u * (1 - u)) ^ 2 = (1 / 2) ^ 2 := by rw [show Real.sqrt (u * (1 - u)) = 1 / 2 by linarith]
      rw [Real.sq_sqrt (mul_nonneg hu.1 (by rw [h1] at hu; linarith [hu.2]))] at hsq; nlinarith
    · rintro rfl; norm_num

private lemma spin_principalReg8 : PrincipalReg spinFamily ({()} : Set Unit) 8 := by
  have hG : JointC ({()} : Set Unit) 0 spinFamily.L 8 (spinFamily.G 0) :=
    JointC.const spinFamily.L_pos 8 continuousOn_const
  have hB : JointC ({()} : Set Unit) 0 spinFamily.L 8 (spinFamily.B 0) :=
    JointC.const spinFamily.L_pos 8 continuousOn_const
  exact ⟨hG, hB⟩

/-- **WP4 Goal 3 (M0 spin-chain satisfiability check)**: instantiates `exists_soft_pc_coord` and
`exists_soft_pc_shift_corr` on `spinFamily` (`G_h = 1, B_h = 0, L = 1`, `u_c = 1/2`, `η = 1/8`),
verifying the exact identities `μ_0(α) = α / 2`, `μ_2(α) = 0`, and `B̂_1(α, z) = 0` for `0 ≤ α ≤ δ_0`. -/
theorem spinFamily_soft_pc_coord :
    ∃ (δ0 Rz : ℝ) (zeta : Unit → ℝ → ℝ → ℝ) (mu0 mu2 : Unit → ℝ → ℝ) (B1hat : Unit → ℝ → ℝ → ℝ),
      0 < δ0 ∧ 0 < Rz ∧
      (∀ α ∈ Icc 0 δ0, mu0 () α = α / 2) ∧
      (∀ α ∈ Icc 0 δ0, mu2 () α = 0 ∧ ∀ z ∈ Icc (-Rz) Rz, B1hat () α z = 0) ∧
      (∀ α, |α| ≤ δ0 → ContDiffOn ℝ 3 (zeta () α) (Icc (-(1 / 4 : ℝ)) (1 / 4))) := by
  have hbandHi : spinFamily.bandHi () = 1 := by
    unfold SymbolFamily.bandHi Xsp
    have hfP_half : fPlus spinFamily.L (spinFamily.G 0 ()) (spinFamily.B 0 ()) (1 / 2) = 1 := by
      simp only [fPlus, E0, spinFamily, ↓reduceIte, mul_one, zero_add]
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨1, 1 / 2, ⟨by norm_num, by norm_num [spinFamily]⟩, hfP_half⟩ ?_
      rintro _ ⟨u, _, rfl⟩
      simp only [fPlus, E0, spinFamily, ↓reduceIte, mul_one, zero_add]
      have : Real.sqrt (u * (1 - u)) ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (u - 1 / 2)]⟩
      linarith
    · refine le_csSup ⟨1, by
        rintro _ ⟨u, _, rfl⟩
        simp only [fPlus, E0, spinFamily, ↓reduceIte, mul_one, zero_add]
        have : Real.sqrt (u * (1 - u)) ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (u - 1 / 2)]⟩
        linarith⟩ ⟨1 / 2, ⟨by norm_num, by norm_num [spinFamily]⟩, hfP_half⟩
  obtain ⟨δ0, dm, dp, cZ, Cmu, cz1, cmu0, Cmu0, cT, C3, zeta, mu0,
      hδ0_pos, _, _, _, hCmu_nn, _, hcmu0_pos, _, _, _,
      _, _, _, hmu0_bd, _, _, _, hmu0_zero, hmu0_cd, hmu0_slope, hmu0_S0, _, hζ_C3, _, hmu0_cont⟩ :=
    exists_soft_pc_coord spinFamily isCompact_singleton spin_hypOn_singleton spin_principalReg8
      (η := 1 / 8) (by norm_num) (fun _ => 1 / 2)
      (fun μ hμ => by
        rcases mem_singleton_iff.mp hμ with rfl
        refine ⟨by norm_num, by norm_num [spinFamily], ?_⟩
        rw [hbandHi]; simp only [fPlus, E0, spinFamily, ↓reduceIte, mul_one, zero_add]
        rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num)
      (fun μ hμ => by rcases mem_singleton_iff.mp hμ with rfl; norm_num [spinFamily])
  -- Shrink `δ1 = min δ0 (1 / 2)` so `X = 1 - α > 0` for `0 ≤ α ≤ δ1`
  set δ1 := min δ0 (1 / 2)
  have hδ1_pos : 0 < δ1 := lt_min hδ0_pos (by norm_num)
  have hδ1_le : δ1 ≤ δ0 := min_le_left _ _
  have hmu0_nn : ∀ μ ∈ ({()} : Set Unit), ∀ α ∈ Icc 0 δ1, 0 ≤ mu0 μ α := by
    intro μ hμ α hα
    have hsm : StrictMonoOn (mu0 μ) (Icc (-δ0) δ0) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (hmu0_cd μ hμ).1.continuous.continuousOn (fun β hβ => by
        rw [interior_Icc] at hβ
        exact lt_of_lt_of_le hcmu0_pos (hmu0_slope μ hμ β (abs_le.mpr ⟨hβ.1.le, hβ.2.le⟩)).1)
    rw [← hmu0_zero μ hμ]
    exact hsm.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [hα.1], hα.2.trans hδ1_le⟩ hα.1
  set Rz := 4 * Real.sqrt Cmu + 1
  have hRz_pos : 0 < Rz := by positivity
  have h16 : 16 * Cmu ≤ Rz ^ 2 := by
    dsimp only [Rz]; nlinarith [Real.sq_sqrt hCmu_nn, Real.sqrt_nonneg Cmu]
  obtain ⟨mu2, B1hat, Cmu2, CB1, _, _, _, _, _, _, _, _, _, huniq⟩ :=
    exists_soft_pc_shift_corr (K := ({()} : Set Unit)) hδ1_pos hCmu_nn hRz_pos le_rfl h16
      (fun μ hμ α hα => hmu0_bd μ hμ α (hα.trans hδ1_le))
      (hmu0_cont.mono (prod_mono Subset.rfl (Icc_subset_Icc (by linarith) hδ1_le)))
      hmu0_zero hmu0_nn (f2 := fun _ _ _ => 0)
      (fun _ _ _ _ => contDiffOn_const)
      (fun _ _ _ _ j _ z hz => by
        cases j with
        | zero => simp
        | succ k =>
          have h0 : ∀ m, ∀ y ∈ Icc (-Rz) Rz, iteratedDerivWithin (m + 1) (fun _ : ℝ => (0 : ℝ)) (Icc (-Rz) Rz) y = 0 := by
            intro m
            induction m with
            | zero => intro y hy; rw [iteratedDerivWithin_one]; exact (hasDerivWithinAt_const y _ (0 : ℝ)).derivWithin (uniqueDiffOn_Icc (by linarith) y hy)
            | succ m ihm =>
              intro y hy; rw [iteratedDerivWithin_succ]
              rw [derivWithin_congr (fun s hs => ihm s hs) (ihm y hy)]
              exact (hasDerivWithinAt_const y _ (0 : ℝ)).derivWithin (uniqueDiffOn_Icc (by linarith) y hy)
          rw [h0 k z hz, abs_zero])
      continuousOn_const
      (fun j _ => by
        cases j with
        | zero => simp; exact continuousOn_const
        | succ k =>
          refine (continuousOn_const (c := (0 : ℝ))).congr (fun p _ => ?_)
          have h0R : (0 : ℝ) ∈ Icc (-Rz) Rz := ⟨by linarith, by linarith⟩
          have h0 : ∀ m, ∀ y ∈ Icc (-Rz) Rz, iteratedDerivWithin (m + 1) (fun _ : ℝ => (0 : ℝ)) (Icc (-Rz) Rz) y = 0 := by
            intro m
            induction m with
            | zero => intro y hy; rw [iteratedDerivWithin_one]; exact (hasDerivWithinAt_const y _ (0 : ℝ)).derivWithin (uniqueDiffOn_Icc (by linarith) y hy)
            | succ m ihm =>
              intro y hy; rw [iteratedDerivWithin_succ]
              rw [derivWithin_congr (fun z hz => ihm z hz) (ihm y hy)]
              exact (hasDerivWithinAt_const y _ (0 : ℝ)).derivWithin (uniqueDiffOn_Icc (by linarith) y hy)
          exact h0 k 0 h0R)
  refine ⟨δ1, Rz, zeta, mu0, mu2, B1hat, hδ1_pos, hRz_pos, ?_, ?_, ?_⟩
  · -- `mu0 () α = α / 2` for `0 ≤ α ≤ δ1`
    intro α hα
    have hX0 : 0 < 1 - α := by linarith [hα.2, min_le_right δ0 (1 / 2)]
    have hS := hmu0_S0 () (mem_singleton ()) (1 - α) (by rw [hbandHi]; linarith [hα.1])
      (by rw [hbandHi]; linarith [hα.2, hδ1_le])
    rw [hbandHi, show 1 - (1 - α) = α by ring] at hS
    have hact := spin_action_integral hX0 (by linarith [hα.1])
    simp only [spinFamily, ↓reduceIte, sub_zero, E0, mul_one] at hS
    rw [hact, show 1 - (1 - α) = α by ring] at hS
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    nlinarith [Real.pi_pos]
  · -- `mu2 () α = 0` and `B1hat () α z = 0` for `0 ≤ α ≤ δ1`
    intro α hα
    have hu := huniq () (mem_singleton ()) α hα 0 (fun _ => 0) continuousOn_const
      (fun z _ _ => by simpa using hasDerivAt_const z (0 : ℝ))
    exact ⟨hu.1.symm, fun z hz => (hu.2 z hz).symm⟩
  · -- `C^3` regularity on `[-1/4, 1/4]`
    intro α hα
    have h := (hζ_C3 () (mem_singleton ()) α (hα.trans hδ1_le)).1
    simpa only [show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num, show (-2 : ℝ) * (1 / 8) = -(1 / 4) by norm_num] using h

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.spinFamily_soft_pc_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinFamily_soft_pc_coord

end FormalResearch.JacobiEigenvectors.Charts
