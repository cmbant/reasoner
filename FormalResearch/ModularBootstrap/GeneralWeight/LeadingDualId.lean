module

public import FormalResearch.ModularBootstrap.GeneralWeight.LeadingCardyHankel
public import FormalResearch.ModularBootstrap.GeneralWeight.OuterPhaseChart
public import FormalResearch.ModularBootstrap.FiveTerm.LowerDualIdRight

/-!
# Leading General-Weight Cauchy Dual Identity (`cts:dual-id`, `ctu:strip` (2), Step A5)

Proves the leading-order Cauchy dual identity for every `prob : FixedWeightProblem` (without `a₂`
or `K_{edge,1}`), with remainder `O_{w,Q}(c⁻¹ + c⁻¹/² log(2/ε))` (and `O_{w,Q}(c⁻¹/² log c) =
o(c⁻¹/³)` at `ε = c⁻²`), by combining:

* `GoutWA` boundary moduli (`goutWA_modulus`), coupling (`goutWA_coupling`), and global growth
  (`goutWA_near_one`, `goutWA_near_I`) from `Mixtures/JetsAmp` and `Mixtures/JetsOuter`;
* `generalWeight_cardyV_leading`, `generalWeight_strip_bounds`, and
  `generalWeight_edge_hankel_leading` from `GeneralWeight/LeadingCardyHankel`;
* `strip_edge_cauchy` (`FiveTerm/StripCauchy`) and the `v = vT τ`, `x = xT τ` coordinate
  identities from `FiveTerm/LowerDualStrip`, `FiveTerm/LowerDualContour`,
  `FiveTerm/LowerDualIdLeft`, and `FiveTerm/LowerDualIdRight`.

Main headlines:
* `gwKedgeEpsIntegrand`, `gwKedgeEps`: general-weight dual edge kernel `K_edge^{ε,(w,A)}(x'; c)`.
* `generalWeight_leading_dual_id_unnorm`, `generalWeight_leading_dual_id`: uniform-in-`ε ∈ (0, 1/2)`
  leading Cauchy dual identity with remainder `O_{w,Q}(c⁻¹ + c⁻¹/² log(2/ε))`.
* `generalWeight_leading_dual_id_eps`: specialization to `ε = c⁻²` in terms of `lowerSc` with
  remainder `O_{w,Q}(c⁻¹/² log c)`, in the exact shape consumed by Step A7 (`MesoscopicCombined`).
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Bessel
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.PoissonJensen
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Saddle
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.Complex

noncomputable section

/-! ### 1. `GoutWA` conjugation, global bound, polar representation, and slit Jacobian -/

lemma goutWA_conj_closure (w : ℕ) {A : ℝ → ℝ} (hA : JetAmplitude A)
    {z : ℂ} (hz : z ∈ closure halfDisc \ singPts) :
    GoutWA w A (starRingEnd ℂ z) = starRingEnd ℂ (GoutWA w A z) := by
  have hz_bar : starRingEnd ℂ z ∈ closure halfDisc \ singPts := by
    refine ⟨closure_halfDisc_conj hz.1, fun h => ?_⟩
    simp only [singPts, mem_insert_iff, mem_singleton_iff] at h
    rcases h with h | h | h
    · have h1 := congrArg (starRingEnd ℂ) h
      rw [Complex.conj_conj, Complex.conj_I] at h1
      exact hz.2 (by simp [singPts, h1])
    · have h1 := congrArg (starRingEnd ℂ) h
      rw [Complex.conj_conj, map_neg, Complex.conj_I, neg_neg] at h1
      exact hz.2 (by simp [singPts, h1])
    · have h1 := congrArg (starRingEnd ℂ) h
      rw [Complex.conj_conj, map_one] at h1
      exact hz.2 (by simp [singPts, h1])
  have h_mem_diff : ∀ u ∈ halfDisc, u ∈ closure halfDisc \ singPts := fun u hu => by
    refine ⟨subset_closure hu, fun hs => ?_⟩
    simp only [singPts, mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl <;> (have := hu.1; simp at this)
  have hne : (𝓝[halfDisc] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz.1
  have ht1 : Tendsto (GoutWA w A) (𝓝[halfDisc] z) (𝓝 (GoutWA w A z)) :=
    (goutWA_cont w hA z hz).tendsto.mono_left (nhdsWithin_mono z h_mem_diff)
  have ht2 : Tendsto (fun u : ℂ => starRingEnd ℂ (GoutWA w A u)) (𝓝[halfDisc] z)
      (𝓝 (starRingEnd ℂ (GoutWA w A z))) :=
    Complex.continuous_conj.continuousAt.tendsto.comp ht1
  have hmap : Tendsto (starRingEnd ℂ : ℂ → ℂ) (𝓝[halfDisc] z)
      (𝓝[closure halfDisc \ singPts] (starRingEnd ℂ z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu using h_mem_diff _ (halfDisc_conj hu)
  have ht3 : Tendsto (fun u : ℂ => GoutWA w A (starRingEnd ℂ u)) (𝓝[halfDisc] z)
      (𝓝 (GoutWA w A (starRingEnd ℂ z))) :=
    (goutWA_cont w hA (starRingEnd ℂ z) hz_bar).tendsto.comp hmap
  have hev : (fun u : ℂ => GoutWA w A (starRingEnd ℂ u)) =ᶠ[𝓝[halfDisc] z]
      (fun u : ℂ => starRingEnd ℂ (GoutWA w A u)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu using goutWA_conj w hA hu
  exact tendsto_nhds_unique (ht3.congr' hev) ht2

lemma goutWA_global_bound (w : ℕ) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ z ∈ closure halfDisc \ singPts,
      ‖GoutWA w A z‖ ≤ C_G * ‖1 + z ^ 2‖ ^ (-(5 / 4 : ℝ)) := by
  obtain ⟨C1, _, r1, _, hr1, hnear1⟩ := goutWA_near_one w hA
  obtain ⟨CI, _, rI, _, hrI, hnearI⟩ := goutWA_near_I w hA
  let K : Set ℂ := closure halfDisc ∩
    {z : ℂ | rI ≤ ‖z - Complex.I‖ ∧ rI ≤ ‖z + Complex.I‖ ∧ r1 ≤ ‖z - 1‖}
  have hK_cl : IsClosed K :=
    isClosed_closure.inter
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        ((isClosed_le continuous_const (continuous_id.add continuous_const).norm).inter
          (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)))
  have hK_bdd : Bornology.IsBounded K :=
    (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : ℂ) 1)).subset fun z hz => by
      simpa [Metric.mem_closedBall, dist_zero_right] using (closure_halfDisc_subset hz.1).1
  have hK_cmp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_cl hK_bdd
  have hK_sub : K ⊆ closure halfDisc \ singPts := fun z hz => ⟨hz.1, fun hs => by
    simp only [singPts, mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · have : ‖(Complex.I : ℂ) - Complex.I‖ = 0 := by simp
      linarith [hz.2.1]
    · have : ‖-(Complex.I : ℂ) + Complex.I‖ = 0 := by simp
      linarith [hz.2.2.1]
    · have : ‖(1 : ℂ) - 1‖ = 0 := by simp
      linarith [hz.2.2.2]⟩
  obtain ⟨CK, hCK⟩ := hK_cmp.exists_bound_of_continuousOn ((goutWA_cont w hA).mono hK_sub)
  let Cbase : ℝ := max (max (max CI (C1 * √2)) CK) 1
  have hCbase : 0 < Cbase := by positivity
  refine ⟨Cbase * (2 : ℝ) ^ (5 / 4 : ℝ), by positivity, fun z hz => ?_⟩
  have hne_s : z ≠ Complex.I ∧ z ≠ -Complex.I ∧ z ≠ 1 := by
    refine ⟨fun h => hz.2 (by simp [singPts, h]), fun h => hz.2 (by simp [singPts, h]),
      fun h => hz.2 (by simp [singPts, h])⟩
  have h1z2_le : ‖1 + z ^ 2‖ ≤ 2 := by
    calc ‖1 + z ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2‖ := norm_add_le _ _
      _ = 1 + ‖z‖ ^ 2 := by rw [norm_one, norm_pow]
      _ ≤ 1 + 1 ^ 2 := by nlinarith [(closure_halfDisc_subset hz.1).1, norm_nonneg z]
      _ = 2 := by norm_num
  have h1z2_pos : 0 < ‖1 + z ^ 2‖ := by
    have hfac : (1 : ℂ) + z ^ 2 = (z - Complex.I) * (z + Complex.I) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hfac, norm_mul]
    exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_s.1))
      (norm_pos_iff.mpr fun h => hne_s.2.1 (eq_neg_of_add_eq_zero_left h))
  have hpow_ge : 1 ≤ (2 : ℝ) ^ (5 / 4 : ℝ) * ‖1 + z ^ 2‖ ^ (-(5 / 4 : ℝ)) := by
    have hr := Real.rpow_le_rpow h1z2_pos.le h1z2_le (by norm_num : (0 : ℝ) ≤ 5 / 4)
    have hpos54 : 0 < ‖1 + z ^ 2‖ ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos h1z2_pos _
    have h2_pos54 : (0 : ℝ) < (2 : ℝ) ^ (5 / 4 : ℝ) := by positivity
    rw [Real.rpow_neg h1z2_pos.le]
    calc (1 : ℝ) = (2 : ℝ) ^ (5 / 4 : ℝ) * ((2 : ℝ) ^ (5 / 4 : ℝ))⁻¹ := (mul_inv_cancel₀ h2_pos54.ne').symm
      _ ≤ (2 : ℝ) ^ (5 / 4 : ℝ) * (‖1 + z ^ 2‖ ^ (5 / 4 : ℝ))⁻¹ := by gcongr
  by_cases hI : ‖z - Complex.I‖ < rI ∨ ‖z + Complex.I‖ < rI
  · have hb := (hnearI z hz.1 hne_s.1 hne_s.2.1 hI).2
    have hCI : CI ≤ Cbase * (2 : ℝ) ^ (5 / 4 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (5 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      have h2 : CI ≤ Cbase := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
      nlinarith
    exact hb.trans (mul_le_mul_of_nonneg_right hCI (Real.rpow_nonneg h1z2_pos.le _))
  · push Not at hI
    have hgz_le : ‖GoutWA w A z‖ ≤ Cbase := by
      by_cases h1 : ‖z - 1‖ < r1
      · have hb := (hnear1 z hz.1 hne_s.2.2 h1).2
        have hnz1 : ‖z - 1‖ ≤ 2 := by
          calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ 2 := by rw [norm_one]; linarith [(closure_halfDisc_subset hz.1).1]
        have hsq : ‖z - 1‖ ^ (1 / 2 : ℝ) ≤ √2 := by
          rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hnz1
        have hC1 : C1 * ‖z - 1‖ ^ (1 / 2 : ℝ) ≤ Cbase := by
          by_cases hC10 : 0 ≤ C1
          · exact (mul_le_mul_of_nonneg_left hsq hC10).trans
              (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
          · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hC10).le
              (Real.rpow_nonneg (norm_nonneg _) _)).trans hCbase.le
        exact hb.trans hC1
      · exact (hCK z ⟨hz.1, hI.1, hI.2, not_lt.mp h1⟩).trans
          (le_trans (le_max_right _ _) (le_max_left _ _))
    calc ‖GoutWA w A z‖ ≤ Cbase * 1 := by linarith
      _ ≤ Cbase * ((2 : ℝ) ^ (5 / 4 : ℝ) * ‖1 + z ^ 2‖ ^ (-(5 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_ge hCbase.le
      _ = _ := by ring

lemma slit_I_mul_mem_diff {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    Complex.I * (y : ℂ) ∈ closure halfDisc \ singPts := by
  have hy_abs : |y| < 1 := abs_lt.mpr hy
  have hcl : Complex.I * (y : ℂ) ∈ closure halfDisc := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n => (((1 / ((n : ℝ) + 2) * (1 - |y|) : ℝ)) : ℂ) + Complex.I * (y : ℂ), ?_, ?_⟩
    · intro n
      have hε_pos : 0 < 1 / ((n : ℝ) + 2) * (1 - |y|) := by
        have h1 : 0 < 1 - |y| := sub_pos.mpr hy_abs
        positivity
      have hε_lt : 1 / ((n : ℝ) + 2) * (1 - |y|) < 1 - |y| := by
        have h1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith [sub_pos.mpr hy_abs]
      refine ⟨?_, ?_⟩
      · calc ‖(((1 / ((n : ℝ) + 2) * (1 - |y|) : ℝ)) : ℂ) + Complex.I * (y : ℂ)‖
            ≤ ‖(((1 / ((n : ℝ) + 2) * (1 - |y|) : ℝ)) : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
          _ = 1 / ((n : ℝ) + 2) * (1 - |y|) + |y| := by
              rw [Complex.norm_real, Real.norm_of_nonneg hε_pos.le, norm_mul, Complex.norm_I, one_mul,
                Complex.norm_real, Real.norm_eq_abs]
          _ < 1 := by linarith
      · rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im]
        linarith
    · have h0 : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 2) * (1 - |y|) : ℝ)) : ℂ)) atTop (𝓝 0) := by
        have hr1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        have hr : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2) * (1 - |y|)) atTop (𝓝 0) := by
          simpa using hr1.mul_const (1 - |y|)
        exact (Complex.continuous_ofReal.tendsto 0).comp hr
      simpa using h0.add tendsto_const_nhds
  refine ⟨hcl, fun hs => ?_⟩
  simp only [singPts, mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with h | h | h
  · have := congrArg Complex.im h; simp at this; linarith [hy.2]
  · have := congrArg Complex.im h; simp at this; linarith [hy.1]
  · have := congrArg Complex.re h; simp at this

lemma exp_I_arg_goutWA_eq_div (w : ℕ) (A : ℝ → ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    Complex.exp (Complex.I * (Complex.arg (GoutWA w A (Complex.I * (y : ℂ))) : ℂ)) =
      GoutWA w A (Complex.I * (y : ℂ)) / (‖GoutWA w A (Complex.I * (y : ℂ))‖ : ℂ) := by
  have hne : GoutWA w A (Complex.I * (y : ℂ)) ≠ 0 :=
    goutWA_ne_zero w (slit_I_mul_mem_diff hy)
  have hnorm_ne : (‖GoutWA w A (Complex.I * (y : ℂ))‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
  have hpol := Complex.norm_mul_exp_arg_mul_I (GoutWA w A (Complex.I * (y : ℂ)))
  rw [eq_div_iff hnorm_ne, mul_comm _ (‖GoutWA w A (Complex.I * (y : ℂ))‖ : ℂ),
    mul_comm Complex.I (Complex.arg (GoutWA w A (Complex.I * (y : ℂ))) : ℂ)]
  exact hpol

lemma continuousOn_exp_I_arg_goutWA (w : ℕ) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    ContinuousOn (fun y : ℝ =>
      Complex.exp (Complex.I * (Complex.arg (GoutWA w A (Complex.I * (y : ℂ))) : ℂ))) (Ioo (-1) 1) := by
  have hcont_G : ContinuousOn (fun y : ℝ => GoutWA w A (Complex.I * (y : ℂ))) (Ioo (-1) 1) :=
    (goutWA_cont w hA).comp (continuous_const.mul Complex.continuous_ofReal).continuousOn
      fun y hy => slit_I_mul_mem_diff hy
  have hdiv : ContinuousOn (fun y : ℝ =>
      GoutWA w A (Complex.I * (y : ℂ)) / (‖GoutWA w A (Complex.I * (y : ℂ))‖ : ℂ)) (Ioo (-1) 1) :=
    hcont_G.div (Complex.continuous_ofReal.comp_continuousOn hcont_G.norm) fun y hy =>
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (goutWA_ne_zero w (slit_I_mul_mem_diff hy)))
  exact hdiv.congr fun y hy => exp_I_arg_goutWA_eq_div w A hy

/-- General-weight slit Jacobian identity for `y = tanh(π τ / 4)` (`τ > 0`). -/
lemma wslitWA_xD_identity (w : ℕ) (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A)
    {τ : ℝ} (hτ : 0 < τ) :
    Real.tanh (π * τ / 4) * WslitWA w A (Real.tanh (π * τ / 4)) *
        (1 - Real.tanh (π * τ / 4) ^ 2) * (π / 4) =
      (π / (4 * √2 * xiStar ^ (w - 1) * √xiStar * A xiStar)) *
        (xT τ) ^ (w - 1) * √(xT τ) * A (xT τ) * xD τ := by
  set y : ℝ := Real.tanh (π * τ / 4)
  have hbase := wslit_xD_identity hτ
  have hxi := xiStar_pos
  have hxT := xT_pos τ
  have hxOf_eq : xOf y = xT τ := xOf_tanh τ
  have hne_xi : 1 - Real.exp (-(4 * π * xiStar)) ≠ 0 := by
    have : Real.exp (-(4 * π * xiStar)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  have hne_xT : 1 - Real.exp (-(4 * π * xT τ)) ≠ 0 := by
    have : Real.exp (-(4 * π * xT τ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  obtain ⟨lo, hlo, hAlo⟩ := hA.lower
  have hAxi_ne : A xiStar ≠ 0 := (lt_of_lt_of_le hlo (hAlo xiStar le_rfl)).ne'
  have hratio_pow : (xT τ / xiStar) ^ ((w : ℝ) - 1 / 2) =
      (xT τ / xiStar) ^ (w - 1) * √(xT τ / xiStar) := by
    have hexp : ((w : ℝ) - 1 / 2) = ((w - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) := by
      have hw1 : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by rw [Nat.cast_sub hw, Nat.cast_one]
      linarith
    rw [hexp, Real.rpow_add (div_pos hxT hxi), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hW_rel : WslitWA w A y =
      (xT τ / xiStar) ^ (w - 1) * (A (xT τ) / A xiStar) *
        ((1 - Real.exp (-(4 * π * xiStar))) ^ 2 / (1 - Real.exp (-(4 * π * xT τ))) ^ 2) *
        Wslit y := by
    unfold WslitWA Wslit
    rw [hxOf_eq, hratio_pow]
    have h1y_ne : 1 - y ^ 2 ≠ 0 := by
      have hy1 : y ^ 2 < 1 := Real.tanh_sq_lt_one _
      linarith
    have hsq_ne : √(1 + 6 * y ^ 2 + y ^ 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsqx_ne : √(xT τ / xiStar) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hxT hxi)).ne'
    have hne_xi' : 1 - Real.exp (-(xiStar * 4 * π)) ≠ 0 := by convert hne_xi using 3; ring
    have hne_xT' : 1 - Real.exp (-(xT τ * 4 * π)) ≠ 0 := by convert hne_xT using 3; ring
    field_simp [hne_xi, hne_xT, hne_xi', hne_xT', hAxi_ne, h1y_ne, hsq_ne, hsqx_ne]
  have hmul : y * WslitWA w A y * (1 - y ^ 2) * (π / 4) =
      (xT τ / xiStar) ^ (w - 1) * (A (xT τ) / A xiStar) *
        ((1 - Real.exp (-(4 * π * xiStar))) ^ 2 / (1 - Real.exp (-(4 * π * xT τ))) ^ 2) *
        (y * Wslit y * (1 - y ^ 2) * (π / 4)) := by
    rw [hW_rel]; ring
  rw [hmul, hbase, div_pow]
  field_simp [hne_xi, hne_xT, hAxi_ne, (Real.sqrt_pos.mpr zero_lt_two).ne',
    (Real.sqrt_pos.mpr hxi).ne', (pow_pos hxi (w - 1)).ne']

/-! ### 2. General-weight Cauchy strip integrand and `η = 0` contour identity -/

/-- Reality of `hankelContinuationW prob.w c g b` on the real and imaginary axes. -/
lemma hankelContinuationW_im_eq_zero_of_axis (prob : FixedWeightProblem) {c : ℝ}
    (g : ℝ → ℝ) {b : ℂ} (haxis : b.im = 0 ∨ b.re = 0) :
    (hankelContinuationW prob.w c g b).im = 0 := by
  have hb2_real : ∃ r : ℝ, -(c : ℂ) * b ^ 2 / 3 = (r : ℂ) := by
    rcases haxis with him | hre
    · set x : ℝ := b.re
      have hb : b = (x : ℂ) := Complex.ext rfl him
      refine ⟨-(c * x ^ 2 / 3), ?_⟩
      rw [hb]; push_cast; ring
    · set y : ℝ := b.im
      have hb : b = (y : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp [y])
      refine ⟨c * y ^ 2 / 3, ?_⟩
      rw [hb, mul_pow, Complex.I_sq]; push_cast; ring
  obtain ⟨r, hr⟩ := hb2_real
  have hpt : ∀ t : ℝ, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ) =
      ((g t * kernelK prob.w r t : ℝ) : ℂ) := fun t => by
    rw [hr, kernelKC_ofReal prob.w prob.hw r t, Complex.ofReal_mul]
  unfold hankelContinuationW
  have hint_eq : (∫ t in Ioi (0 : ℝ), (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), g t * kernelK prob.w r t : ℝ) : ℂ) := by
    rw [show (fun t : ℝ => (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) =
        fun t : ℝ => ((g t * kernelK prob.w r t : ℝ) : ℂ) from funext hpt]
    exact integral_ofReal
  rw [hint_eq]
  have : -2 * (π : ℂ) * ((∫ t in Ioi (0 : ℝ), g t * kernelK prob.w r t : ℝ) : ℂ) =
      ((-2 * π * ∫ t in Ioi (0 : ℝ), g t * kernelK prob.w r t : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_im]

/-- General-weight unit-strip integrand on `Im s ≤ 0` (`s ∈ unitStripMinusCl \ {0, 1}`). -/
def gwDualPsi (prob : FixedWeightProblem) (c ε η : ℝ) (g : ℝ → ℝ) (s : ℂ) : ℂ :=
  let z := sTan s
  z * hankelContinuationW prob.w c g (dualBStrip s) * Complex.exp (-((c : ℂ) * dualPhi0Strip s)) *
    GoutWA prob.w (nullAmp prob) z * lowerMt ε z ^ 2 * lowerMt η z ^ (Nat.ceil c + 2) *
    (((π / 4 : ℝ) : ℂ) * (1 + z ^ 2))

/-- Schwarz-reflected general-weight integrand on `unitStripCl \ {0, 1}`. -/
def gwDualIntegrand (prob : FixedWeightProblem) (c ε η : ℝ) (g : ℝ → ℝ) (s : ℂ) : ℂ :=
  if s.im ≤ 0 then gwDualPsi prob c ε η g s
  else starRingEnd ℂ (gwDualPsi prob c ε η g (starRingEnd ℂ s))

private lemma gwDualIntegrand_neg_im (prob : FixedWeightProblem) {c ε η : ℝ} (g : ℝ → ℝ)
    {s : ℂ} (hs : s.im ≤ 0) :
    gwDualIntegrand prob c ε η g s = gwDualPsi prob c ε η g s := by
  unfold gwDualIntegrand; simp [hs]

private lemma gwDualIntegrand_pos_im (prob : FixedWeightProblem) {c ε η : ℝ} (g : ℝ → ℝ)
    {s : ℂ} (hs : 0 < s.im) :
    gwDualIntegrand prob c ε η g s = starRingEnd ℂ (gwDualPsi prob c ε η g (starRingEnd ℂ s)) := by
  unfold gwDualIntegrand; simp [not_le.mpr hs]

private lemma gwDualPsi_ofReal_im_zero (prob : FixedWeightProblem) {c ε η : ℝ}
    (g : ℝ → ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (gwDualPsi prob c ε η g (x : ℂ)).im = 0 := by
  have hA := jetAmplitude_nullAmp prob
  have hzt : sTan (x : ℂ) = ((Real.tan (π * x / 4) : ℝ) : ℂ) := by
    unfold sTan
    rw [show (π : ℂ) * (x : ℂ) / 4 = ((π * x / 4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_tan]
  obtain ⟨_, _, hcase, _⟩ := dualBStrip_ofReal_prop hx0 hx1
  have hG_im : (hankelContinuationW prob.w c g (dualBStrip (x : ℂ))).im = 0 :=
    hankelContinuationW_im_eq_zero_of_axis prob g hcase
  have hPhi_im : (Complex.exp (-((c : ℂ) * dualPhi0Strip (x : ℂ)))).im = 0 := by
    have h1 : (dualPhi0Strip (x : ℂ)).im = 0 := dualPhi0Strip_ofReal_im_zero hx0 hx1
    have h2 : (-((c : ℂ) * dualPhi0Strip (x : ℂ))).im = 0 := by simp [h1]
    rw [Complex.exp_im, h2, Real.sin_zero, mul_zero]
  have hz_mem : sTan (x : ℂ) ∈ halfDisc := sTan_mem_halfDisc ⟨hx0, hx1⟩
  have hGout_im : (GoutWA prob.w (nullAmp prob) (sTan (x : ℂ))).im = 0 := by
    have hc := goutWA_conj prob.w hA hz_mem
    rw [hzt, Complex.conj_ofReal] at hc
    rw [hzt]
    exact Complex.conj_eq_iff_im.mp hc.symm
  have hMt_im : ∀ δ : ℝ, (lowerMt δ (sTan (x : ℂ))).im = 0 := fun δ => by
    unfold lowerMt
    rw [hzt]
    have hreal : (1 + (δ : ℂ)) * (1 + ((Real.tan (π * x / 4) : ℝ) : ℂ) ^ 2) /
        (1 + ((Real.tan (π * x / 4) : ℝ) : ℂ) ^ 2 + (δ : ℂ) * (1 + ((Real.tan (π * x / 4) : ℝ) : ℂ))) =
        (((1 + δ) * (1 + Real.tan (π * x / 4) ^ 2) /
          (1 + Real.tan (π * x / 4) ^ 2 + δ * (1 + Real.tan (π * x / 4))) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, Complex.ofReal_im]
  have hprod_im : ∀ u v : ℂ, u.im = 0 → v.im = 0 → (u * v).im = 0 := fun u v hu hv => by
    simp [Complex.mul_im, hu, hv]
  have hpow_im : ∀ (u : ℂ) (n : ℕ), u.im = 0 → (u ^ n).im = 0 := fun u n hu => by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ]; exact hprod_im _ _ ih hu
  unfold gwDualPsi
  dsimp only
  refine hprod_im _ _ (hprod_im _ _ (hprod_im _ _ (hprod_im _ _ (hprod_im _ _ (hprod_im _ _ ?_ hG_im) hPhi_im) hGout_im)
    (hpow_im _ 2 (hMt_im ε))) (hpow_im _ _ (hMt_im η))) ?_
  · rw [hzt, Complex.ofReal_im]
  · rw [hzt, show (((π / 4 : ℝ) : ℂ) * (1 + ((Real.tan (π * x / 4) : ℝ) : ℂ) ^ 2)) =
      (((π / 4) * (1 + Real.tan (π * x / 4) ^ 2) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]

/-- Change of variables `t = c * xT τ ^ 2 / 3` on `Ioi 0`: integrability of `|g| V φ'`. -/
lemma integrableOn_Ioi_comp_xT_gw (prob : FixedWeightProblem) {c : ℝ}
    (hc1 : 1 ≤ c) (hcS : 24 * prob.totalShift ≤ c)
    {g : ℝ → ℝ} (hg : TestClass prob (c / 12) g) :
    IntegrableOn (fun τ : ℝ =>
      |g (c * xT τ ^ 2 / 3)| * prob.cardyV (c / 12) (c * xT τ ^ 2 / 3) *
        (2 * c * xT τ / 3 * xD τ)) (Ioi 0) ∧
    ∫ τ in Ioi (0 : ℝ),
      |g (c * xT τ ^ 2 / 3)| * prob.cardyV (c / 12) (c * xT τ ^ 2 / 3) *
        (2 * c * xT τ / 3 * xD τ) ≤ prob.cardyNorm (c / 12) g := by
  have hc0 : 0 < c := by linarith
  have ha_le : prob.totalShift ≤ c / 12 := by linarith [prob.totalShift_nonneg]
  have hV_cont : Continuous (prob.cardyV (c / 12)) := by
    have heq : prob.cardyV (c / 12) = fun t : ℝ => (cardyVC prob (c / 12) (t : ℂ)).re := by
      ext t; rw [cardyVC_ofReal, Complex.ofReal_re]
    rw [heq]
    exact Complex.continuous_re.comp ((cardyVC_entire prob (c / 12)).continuous.comp Complex.continuous_ofReal)
  let φ : ℝ → ℝ := fun τ => c * xT τ ^ 2 / 3
  let φ' : ℝ → ℝ := fun τ => 2 * c * xT τ / 3 * xD τ
  set t₀ : ℝ := φ 0 with ht₀_def
  have ht₀_pos : 0 < t₀ := by dsimp [t₀, φ]; positivity [xT_pos 0]
  have hφ_cont : Continuous φ := ((continuous_xT_local.pow 2).const_mul c).div_const 3
  have hφ'_cont : Continuous φ' := by
    dsimp [φ']; unfold xD
    have hden : ∀ τ : ℝ, 2 * (√(Real.cosh (π * τ)) * √(1 + Real.cosh (π * τ))) ≠ 0 :=
      fun τ => by positivity [Real.cosh_pos (π * τ)]
    exact ((continuous_xT_local.const_mul (2 * c)).div_const 3).mul
      ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
        (continuous_const.mul ((Real.continuous_sqrt.comp (Real.continuous_cosh.comp
          (continuous_const.mul continuous_id))).mul
          (Real.continuous_sqrt.comp (continuous_const.add (Real.continuous_cosh.comp
            (continuous_const.mul continuous_id)))))) hden)
  have hcont_all : Continuous (fun τ => |g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ) := by
    have hφ_nn : ∀ τ : ℝ, 0 ≤ φ τ := fun τ => by dsimp [φ]; positivity
    exact ((hg.cont.abs.comp_continuous hφ_cont hφ_nn).mul (hV_cont.comp hφ_cont)).mul hφ'_cont
  have h_le_M : ∀ R : ℝ, 0 ≤ R →
      ∫ τ in (0 : ℝ)..R, |g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ ≤
        prob.cardyNorm (c / 12) g := fun R hR => by
    have hd : ∀ τ ∈ uIcc (0 : ℝ) R, HasDerivAt φ (φ' τ) τ := fun τ _ => by
      dsimp [φ, φ']
      exact ((((hasDerivAt_xT τ).pow 2).const_mul c).div_const 3).congr_deriv (by ring)
    have hcont_t : ContinuousOn (fun t => |g t| * prob.cardyV (c / 12) t) (φ '' uIcc 0 R) := by
      have himg : φ '' uIcc 0 R ⊆ Ici 0 := by rintro t ⟨τ, _, rfl⟩; exact show 0 ≤ c * xT τ ^ 2 / 3 by positivity
      exact (hg.cont.abs.mul hV_cont.continuousOn).mono himg
    have hcov := intervalIntegral.integral_comp_mul_deriv' hd hφ'_cont.continuousOn hcont_t
    dsimp only [Function.comp] at hcov
    have ht₀_le : t₀ ≤ φ R := by
      rw [ht₀_def]
      rcases hR.eq_or_lt with rfl | hR_pos
      · rfl
      · have hxlt := xT_strictMonoOn_Ici (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hR) hR_pos
        dsimp [φ]; have := xT_pos 0; gcongr
    rw [hcov, ← ht₀_def, intervalIntegral.integral_of_le ht₀_le]
    refine setIntegral_mono_set hg.int_cardy ?_
      ((Ioc_subset_Ioc_left ht₀_pos.le).trans Ioc_subset_Ioi_self).eventuallySubset
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (abs_nonneg _) (prob.cardyV_nonneg ha_le (mem_Ioi.mp ht).le)
  have hint : IntegrableOn (fun τ => |g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ) (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (prob.cardyNorm (c / 12) g) 0
      (fun R => (hcont_all.intervalIntegrable 0 R).1) tendsto_id ?_
    refine eventually_atTop.mpr ⟨0, fun R hR => ?_⟩
    have hnorm_eq : ∫ τ in (0 : ℝ)..R, ‖|g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ‖ =
        ∫ τ in (0 : ℝ)..R, |g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ := by
      refine intervalIntegral.integral_congr fun τ hτ => Real.norm_of_nonneg ?_
      rw [uIcc_of_le hR] at hτ
      have hφ_nn : 0 ≤ φ τ := by dsimp [φ]; positivity
      have hV0 : 0 ≤ prob.cardyV (c / 12) (φ τ) := prob.cardyV_nonneg ha_le hφ_nn
      have hφ'0 : 0 ≤ φ' τ := by
        rcases hτ.1.eq_or_lt with rfl | hτ_pos
        · dsimp [φ', xD]; simp
        · dsimp [φ']; exact mul_nonneg (by positivity [xT_pos τ]) (xD_pos τ hτ_pos).le
      exact mul_nonneg (mul_nonneg (abs_nonneg _) hV0) hφ'0
    change ∫ τ in (0 : ℝ)..R, ‖|g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ‖ ≤ _
    rw [hnorm_eq]
    exact h_le_M R hR
  refine ⟨hint, ?_⟩
  have hT := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  exact le_of_tendsto hT (eventually_atTop.mpr ⟨0, fun R hR => h_le_M R hR⟩)

private lemma gwDualPsi_differentiableOn (prob : FixedWeightProblem) {c ε η : ℝ}
    {g : ℝ → ℝ} (hH_d : DifferentiableOn ℂ (hankelContinuationW prob.w c g) {b : ℂ | |b.im| < 1 / 2})
    (hε : 0 < ε) (hη : 0 ≤ η) :
    DifferentiableOn ℂ (gwDualPsi prob c ε η g) unitStripMinusOpen := by
  have hA := jetAmplitude_nullAmp prob
  intro s hs
  have hscl : s ∈ unitStripCl := unitStrip_subset_cl ⟨hs.1, hs.2.1⟩
  have hz_d : DifferentiableAt ℂ sTan s :=
    (differentiableOn_sTan.mono unitStrip_subset_cl).differentiableAt (isOpen_unitStrip.mem_nhds ⟨hs.1, hs.2.1⟩)
  have hb_d : DifferentiableAt ℂ dualBStrip s :=
    differentiableOn_dualBStrip.differentiableAt (isOpen_unitStripMinusOpen.mem_nhds hs)
  obtain ⟨hb_mem, _, hbim_pos, hbim_lt⟩ := dualBStrip_mem_slitStrip hs
  have hG_d : DifferentiableAt ℂ (hankelContinuationW prob.w c g) (dualBStrip s) :=
    hH_d.differentiableAt ((isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds
      (show |(dualBStrip s).im| < 1 / 2 by rw [abs_of_pos hbim_pos]; exact hbim_lt))
  have hΦ_d : DifferentiableAt ℂ dualPhi0 (dualBStrip s) :=
    differentiableOn_dualPhi0.differentiableAt (isOpen_slitStrip.mem_nhds hb_mem)
  have hzs : sTan s ∈ halfDisc := sTan_mem_halfDisc ⟨hs.1, hs.2.1⟩
  have hGout_d : DifferentiableAt ℂ (GoutWA prob.w (nullAmp prob)) (sTan s) :=
    (goutWA_diff prob.w hA).differentiableAt (isOpen_halfDisc.mem_nhds hzs)
  have hMε_d : DifferentiableAt ℂ (lowerMt ε) (sTan s) :=
    (differentiableOn_lowerMt hε).differentiableAt (isOpen_halfDisc.mem_nhds hzs)
  have hMη_d : DifferentiableAt ℂ (lowerMt η) (sTan s) := by
    by_cases hη0 : η = 0
    · subst hη0
      have hne : 1 + sTan s ^ 2 ≠ 0 := by
        rw [one_add_sTan_sq hscl]; exact inv_ne_zero (pow_ne_zero 2 (cos_ne_zero_of_cl hscl))
      have hev : lowerMt 0 =ᶠ[𝓝 (sTan s)] fun _ => (1 : ℂ) := by
        filter_upwards [(continuousAt_const.add (continuousAt_id.pow 2)).eventually_ne hne] with u hu
        have hu' : (1 : ℂ) + u ^ 2 ≠ 0 := hu
        unfold lowerMt; simp [hu']
      exact (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq hev
    · exact (differentiableOn_lowerMt (lt_of_le_of_ne hη (Ne.symm hη0))).differentiableAt
        (isOpen_halfDisc.mem_nhds hzs)
  have hev_eq : (fun u => Complex.exp (-((c : ℂ) * dualPhi0Strip u))) =ᶠ[𝓝 s]
      (fun u => Complex.exp (-((c : ℂ) * dualPhi0 (dualBStrip u)))) := by
    filter_upwards [isOpen_unitStripMinusOpen.mem_nhds hs] with u hu
    rw [dualPhi0Strip_of_open hu]
  have hexp_d : DifferentiableAt ℂ (fun u => Complex.exp (-((c : ℂ) * dualPhi0Strip u))) s :=
    ((((hΦ_d.comp s hb_d).const_mul (c : ℂ)).neg).cexp).congr_of_eventuallyEq hev_eq
  exact ((((((hz_d.mul (hG_d.comp s hb_d)).mul hexp_d).mul
    (hGout_d.comp s hz_d)).mul ((hMε_d.comp s hz_d).pow 2)).mul
    ((hMη_d.comp s hz_d).pow (Nat.ceil c + 2))).mul
    (((differentiableAt_const (1 : ℂ)).add (hz_d.pow 2)).const_mul ((π / 4 : ℝ) : ℂ))).differentiableWithinAt

private lemma gwDualPsi_continuousOn (prob : FixedWeightProblem) {c ε η : ℝ}
    {g : ℝ → ℝ} (hH_c : ContinuousOn (hankelContinuationW prob.w c g) {b : ℂ | |b.im| ≤ 1 / 2})
    (hε : 0 < ε) (hη : 0 ≤ η) :
    ContinuousOn (gwDualPsi prob c ε η g) (unitStripMinusCl \ {0, 1}) := by
  have hA := jetAmplitude_nullAmp prob
  have hz_c : ContinuousOn sTan (unitStripMinusCl \ {0, 1}) :=
    continuousOn_sTan.mono (sdiff_subset.trans fun _ h => ⟨h.1, h.2.1⟩)
  have hb_c : ContinuousOn dualBStrip (unitStripMinusCl \ {0, 1}) :=
    continuousOn_dualBStrip.mono sdiff_subset
  have hG_c : ContinuousOn (fun s => hankelContinuationW prob.w c g (dualBStrip s)) (unitStripMinusCl \ {0, 1}) :=
    hH_c.comp hb_c fun s hs => by
      have hm := dualBStrip_im_le_half hs
      show |(dualBStrip s).im| ≤ 1 / 2
      rw [abs_of_nonneg hm.1]; exact hm.2
  have hΦ_c : ContinuousOn (fun s => Complex.exp (-((c : ℂ) * dualPhi0Strip s))) (unitStripMinusCl \ {0, 1}) :=
    (continuousOn_dualPhi0Strip.const_mul (c : ℂ)).neg.cexp
  have hGout_c : ContinuousOn (fun s => GoutWA prob.w (nullAmp prob) (sTan s)) (unitStripMinusCl \ {0, 1}) :=
    (goutWA_cont prob.w hA).comp hz_c fun _ hs => sTan_mem_cl_diff_singPts ⟨⟨hs.1.1, hs.1.2.1⟩, hs.2⟩
  have hMε_c : ContinuousOn (fun s => lowerMt ε (sTan s) ^ 2) (unitStripMinusCl \ {0, 1}) :=
    ((continuousOn_lowerMt hε).comp hz_c fun _ hs =>
      (sTan_mem_cl_diff_singPts ⟨⟨hs.1.1, hs.1.2.1⟩, hs.2⟩).1).pow 2
  have hMη_c : ContinuousOn (fun s => lowerMt η (sTan s) ^ (Nat.ceil c + 2))
      (unitStripMinusCl \ {0, 1}) := by
    by_cases hη0 : η = 0
    · subst hη0
      refine ContinuousOn.congr (f := fun _ : ℂ => (1 : ℂ)) continuousOn_const fun s hs => ?_
      have hne : 1 + sTan s ^ 2 ≠ 0 := by
        rw [one_add_sTan_sq ⟨hs.1.1, hs.1.2.1⟩]
        exact inv_ne_zero (pow_ne_zero 2 (cos_ne_zero_of_cl ⟨hs.1.1, hs.1.2.1⟩))
      unfold lowerMt; simp [hne]
    · exact ((continuousOn_lowerMt (lt_of_le_of_ne hη (Ne.symm hη0))).comp hz_c fun _ hs =>
        (sTan_mem_cl_diff_singPts ⟨⟨hs.1.1, hs.1.2.1⟩, hs.2⟩).1).pow (Nat.ceil c + 2)
  exact (((((hz_c.mul hG_c).mul hΦ_c).mul hGout_c).mul hMε_c).mul hMη_c).mul
    ((continuousOn_const.add (hz_c.pow 2)).const_mul ((π / 4 : ℝ) : ℂ))

private lemma gwDualPsi_decay (prob : FixedWeightProblem) {c ε η C_str C_G : ℝ}
    (hc0 : 0 < c) (hε : 0 < ε) (hη : 0 < η) (hCstr : 0 < C_str) (hCG : 0 < C_G)
    {g : ℝ → ℝ} (hM_nn : 0 ≤ prob.cardyNorm (c / 12) g)
    (hH_sup : ∀ b : ℂ, |b.im| ≤ 1 / 2 → ‖hankelContinuationW prob.w c g b‖ ≤ C_str * prob.cardyNorm (c / 12) g)
    (hG_bd : ∀ z ∈ closure halfDisc \ singPts, ‖GoutWA prob.w (nullAmp prob) z‖ ≤ C_G * ‖1 + z ^ 2‖ ^ (-(5 / 4 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ unitStripMinusOpen,
      ‖gwDualPsi prob c ε η g s‖ ≤ C * Real.exp (-(π / 4 * |s.im|)) := by
  let M : ℝ := prob.cardyNorm (c / 12) g
  let N : ℕ := Nat.ceil c + 2
  have hN_ge : c ≤ (N : ℝ) - 2 := by
    have h1 := Nat.le_ceil c
    have h2 : ((Nat.ceil c : ℕ) : ℝ) + 2 = (N : ℝ) := by simp [N]
    linarith
  let Ctot : ℝ := (C_str * M) *
      Real.exp (-c * majorantU0 + c * (2 * π / 3)) *
      (C_G * (π / 4) * (2 : ℝ) ^ (1 / 4 : ℝ)) * (1 + ε) ^ 2 *
      (((1 + η) / η) * 4) ^ N
  refine ⟨max Ctot 0, le_max_right _ _, fun s hs => ?_⟩
  have hscl : s ∈ unitStripCl := unitStrip_subset_cl ⟨hs.1, hs.2.1⟩
  have hsd : s ∈ unitStripCl \ {0, 1} := ⟨hscl, fun h => by
    simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with h | h <;> have := congrArg Complex.im h <;> simp at this <;> linarith [hs.2.2]⟩
  have hzs : sTan s ∈ halfDisc := sTan_mem_halfDisc ⟨hs.1, hs.2.1⟩
  have hzs_cl : sTan s ∈ closure halfDisc := subset_closure hzs
  have h1 : ‖sTan s‖ ≤ 1 := hzs.1.le
  obtain ⟨_, hb_re, hb_im0, hb_im1⟩ := dualBStrip_mem_slitStrip hs
  have h2 : ‖hankelContinuationW prob.w c g (dualBStrip s)‖ ≤ C_str * M :=
    hH_sup (dualBStrip s) (by rw [abs_of_pos hb_im0]; exact hb_im1.le)
  have h3 : ‖Complex.exp (-((c : ℂ) * dualPhi0Strip s))‖ ≤
      Real.exp (-c * majorantU0 + c * (2 * π / 3)) * Real.exp (c * π / 3 * |s.im|) := by
    rw [dualPhi0Strip_of_open hs, Complex.norm_exp]
    have hre_ge := re_dualPhi0_ge hb_re.le hb_im0 hb_im1
    have hbre_le := dualBStrip_re_le ⟨hs.1.le, hs.2.1.le, hs.2.2.le⟩
    have harg_le : (-((c : ℂ) * dualPhi0 (dualBStrip s))).re ≤
        -c * majorantU0 + c * (2 * π / 3) + c * π / 3 * |s.im| := by
      have h1' := mul_le_mul_of_nonneg_left hre_ge hc0.le
      have h2' := mul_le_mul_of_nonneg_left hbre_le (by positivity : 0 ≤ c * (2 * π / 3))
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith
    calc Real.exp (-((c : ℂ) * dualPhi0 (dualBStrip s))).re
        ≤ Real.exp (-c * majorantU0 + c * (2 * π / 3) + c * π / 3 * |s.im|) := Real.exp_le_exp.mpr harg_le
      _ = Real.exp (-c * majorantU0 + c * (2 * π / 3)) * Real.exp (c * π / 3 * |s.im|) := Real.exp_add _ _
  have h1z2_pos : 0 < ‖1 + sTan s ^ 2‖ := by
    rw [norm_one_add_sTan_sq hscl]; exact inv_pos.mpr (pow_pos (norm_pos_iff.mpr (cos_ne_zero_of_cl hscl)) 2)
  have h4 : ‖GoutWA prob.w (nullAmp prob) (sTan s) * (((π / 4 : ℝ) : ℂ) * (1 + sTan s ^ 2))‖ ≤
      C_G * (π / 4) * (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (π / 8 * |s.im|) := by
    have hgb := hG_bd (sTan s) (sTan_mem_cl_diff_singPts hsd)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hcomb : ‖1 + sTan s ^ 2‖ ^ (-(5 / 4 : ℝ)) * ‖1 + sTan s ^ 2‖ =
        (‖1 + sTan s ^ 2‖⁻¹) ^ (1 / 4 : ℝ) := by
      rw [Real.inv_rpow h1z2_pos.le, ← Real.rpow_neg h1z2_pos.le, ← Real.rpow_add_one h1z2_pos.ne']
      congr 1; norm_num
    have hinv4 : (‖1 + sTan s ^ 2‖⁻¹) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (π / 8 * |s.im|) := by
      calc (‖1 + sTan s ^ 2‖⁻¹) ^ (1 / 4 : ℝ)
          ≤ (2 * Real.exp (π * |s.im| / 2)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (inv_nonneg.mpr h1z2_pos.le) (inv_one_add_sTan_sq_norm_le hscl) (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (π / 8 * |s.im|) := by
            rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
    calc ‖GoutWA prob.w (nullAmp prob) (sTan s)‖ * (π / 4 * ‖1 + sTan s ^ 2‖)
        ≤ (C_G * ‖1 + sTan s ^ 2‖ ^ (-(5 / 4 : ℝ))) * (π / 4 * ‖1 + sTan s ^ 2‖) := by gcongr
      _ = C_G * (π / 4) * (‖1 + sTan s ^ 2‖⁻¹) ^ (1 / 4 : ℝ) := by rw [← hcomb]; ring
      _ ≤ C_G * (π / 4) * ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (π / 8 * |s.im|)) := by gcongr
      _ = _ := by ring
  have h5 : ‖lowerMt ε (sTan s) ^ 2‖ ≤ (1 + ε) ^ 2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_lowerMt_le hε.le hzs_cl) 2
  have h6 : ‖lowerMt η (sTan s) ^ N‖ ≤ (((1 + η) / η) * 4) ^ N * Real.exp (-(N * π / 2 * |s.im|)) := by
    rw [norm_pow]
    have hM := (norm_lowerMt_decay hη hzs_cl).trans
      (mul_le_mul_of_nonneg_left (norm_one_add_sTan_sq_le hscl) (by positivity))
    calc ‖lowerMt η (sTan s)‖ ^ N
        ≤ (((1 + η) / η) * 4 * Real.exp (-(π * |s.im| / 2))) ^ N :=
          pow_le_pow_left₀ (norm_nonneg _) (hM.trans_eq (by ring)) N
      _ = (((1 + η) / η) * 4) ^ N * (Real.exp (-(π * |s.im| / 2))) ^ N := mul_pow _ _ N
      _ = (((1 + η) / η) * 4) ^ N * Real.exp (-(N * π / 2 * |s.im|)) := by
          rw [← Real.exp_nat_mul]; congr 2; ring
  have hexp_sum : Real.exp (c * π / 3 * |s.im|) * Real.exp (π / 8 * |s.im|) *
      Real.exp (-(N * π / 2 * |s.im|)) ≤ Real.exp (-(π / 4 * |s.im|)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hcoef : c * π / 3 + π / 8 - (N : ℝ) * π / 2 ≤ -(π / 4) := by
      have : c * π / 3 - (N : ℝ) * π / 2 ≤ -π := by nlinarith [hN_ge, Real.pi_pos, hc0]
      linarith [Real.pi_pos]
    nlinarith [abs_nonneg s.im]
  have hnorm_all : ‖gwDualPsi prob c ε η g s‖ ≤ Ctot * Real.exp (-(π / 4 * |s.im|)) := by
    unfold gwDualPsi
    simp only [norm_mul]
    calc ‖sTan s‖ * ‖hankelContinuationW prob.w c g (dualBStrip s)‖ *
          ‖Complex.exp (-((c : ℂ) * dualPhi0Strip s))‖ * ‖GoutWA prob.w (nullAmp prob) (sTan s)‖ *
          ‖lowerMt ε (sTan s) ^ 2‖ * ‖lowerMt η (sTan s) ^ N‖ *
          (‖((π / 4 : ℝ) : ℂ)‖ * ‖1 + sTan s ^ 2‖)
        = ‖sTan s‖ * (‖hankelContinuationW prob.w c g (dualBStrip s)‖ *
            (‖Complex.exp (-((c : ℂ) * dualPhi0Strip s))‖ *
              (‖GoutWA prob.w (nullAmp prob) (sTan s) * (((π / 4 : ℝ) : ℂ) * (1 + sTan s ^ 2))‖ *
                (‖lowerMt ε (sTan s) ^ 2‖ * ‖lowerMt η (sTan s) ^ N‖)))) := by
          rw [norm_mul (GoutWA prob.w (nullAmp prob) (sTan s)), norm_mul ((π / 4 : ℝ) : ℂ)]; ring
      _ ≤ 1 * ((C_str * M) *
            ((Real.exp (-c * majorantU0 + c * (2 * π / 3)) * Real.exp (c * π / 3 * |s.im|)) *
              ((C_G * (π / 4) * (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (π / 8 * |s.im|)) *
                ((1 + ε) ^ 2 * ((((1 + η) / η) * 4) ^ N * Real.exp (-(N * π / 2 * |s.im|))))))) := by
          gcongr
      _ = Ctot * (Real.exp (c * π / 3 * |s.im|) * Real.exp (π / 8 * |s.im|) *
            Real.exp (-(N * π / 2 * |s.im|))) := by dsimp [Ctot]; ring
      _ ≤ Ctot * Real.exp (-(π / 4 * |s.im|)) := by gcongr
  exact hnorm_all.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

private lemma gwDual_contour_eq_eta (prob : FixedWeightProblem) {c ε η C_str C_G : ℝ}
    (hc0 : 0 < c) (hε : 0 < ε) (hη : 0 < η) (hCstr : 0 < C_str) (hCG : 0 < C_G)
    {g : ℝ → ℝ} (hM_nn : 0 ≤ prob.cardyNorm (c / 12) g)
    (hH_c : ContinuousOn (hankelContinuationW prob.w c g) {b : ℂ | |b.im| ≤ 1 / 2})
    (hH_d : DifferentiableOn ℂ (hankelContinuationW prob.w c g) {b : ℂ | |b.im| < 1 / 2})
    (hH_sup : ∀ b : ℂ, |b.im| ≤ 1 / 2 → ‖hankelContinuationW prob.w c g b‖ ≤ C_str * prob.cardyNorm (c / 12) g)
    (hG_bd : ∀ z ∈ closure halfDisc \ singPts, ‖GoutWA prob.w (nullAmp prob) z‖ ≤ C_G * ‖1 + z ^ 2‖ ^ (-(5 / 4 : ℝ))) :
    ∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε η g (-((τ : ℂ) * Complex.I))).re =
      ∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε η g (1 - (τ : ℂ) * Complex.I)).re := by
  have hPsi_c := gwDualPsi_continuousOn prob hH_c hε hη.le
  have hPsi_d := gwDualPsi_differentiableOn prob hH_d hε hη.le
  have hInt_cont : ContinuousOn (gwDualIntegrand prob c ε η g) (unitStripCl \ {0, 1}) := by
    let S_lo : Set ℂ := (unitStripCl \ {0, 1}) ∩ {s : ℂ | s.im ≤ 0}
    let S_hi : Set ℂ := (unitStripCl \ {0, 1}) ∩ {s : ℂ | 0 ≤ s.im}
    have hS_lo : S_lo = unitStripMinusCl \ {0, 1} := by
      ext s; simp only [S_lo, unitStripCl, unitStripMinusCl, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hne⟩, h3⟩; exact ⟨⟨h1, h2, h3⟩, hne⟩
      · rintro ⟨⟨h1, h2, h3⟩, hne⟩; exact ⟨⟨⟨h1, h2⟩, hne⟩, h3⟩
    have hlo : ContinuousOn (gwDualIntegrand prob c ε η g) S_lo :=
      (hPsi_c.congr fun s hs => by
        have hsim : s.im ≤ 0 := (by rw [← hS_lo] at hs; exact hs.2)
        exact gwDualIntegrand_neg_im prob g hsim).mono (by rw [hS_lo])
    have hhi : ContinuousOn (gwDualIntegrand prob c ε η g) S_hi := by
      refine ContinuousOn.congr (f := fun s => starRingEnd ℂ (gwDualPsi prob c ε η g (starRingEnd ℂ s))) ?_ ?_
      · refine Complex.continuous_conj.comp_continuousOn (hPsi_c.comp
          Complex.continuous_conj.continuousOn fun s hs => ?_)
        refine ⟨⟨by simpa using hs.1.1.1, by simpa using hs.1.1.2, by simpa using hs.2⟩, fun h => ?_⟩
        simp only [mem_insert_iff, mem_singleton_iff] at h
        rcases h with h | h
        · apply hs.1.2; left; rw [← Complex.conj_conj s, h]; simp
        · apply hs.1.2; right; rw [← Complex.conj_conj s, h]; simp
      · intro s hs
        have him_ge : 0 ≤ s.im := hs.2
        rcases lt_or_eq_of_le him_ge with him | him0
        · exact gwDualIntegrand_pos_im prob g him
        · rw [gwDualIntegrand_neg_im prob g him0.symm.le]
          have hx_mem : s.re ∈ Ioo (0 : ℝ) 1 := by
            rcases hs.1.1.1.eq_or_lt with h0 | h0
            · exfalso; apply hs.1.2; left; exact Complex.ext h0.symm him0.symm
            · rcases hs.1.1.2.eq_or_lt with h2 | h2
              · exfalso; apply hs.1.2; right; exact Complex.ext h2 him0.symm
              · exact ⟨h0, h2⟩
          rw [show s = (s.re : ℂ) from Complex.ext rfl him0.symm]
          dsimp only
          rw [Complex.conj_ofReal]
          exact (Complex.conj_eq_iff_im.mpr (gwDualPsi_ofReal_im_zero prob g hx_mem.1 hx_mem.2)).symm
    have hunion : unitStripCl \ {0, 1} = S_lo ∪ S_hi := by
      ext s; simp only [S_lo, S_hi, mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro h; rcases le_total s.im 0 with hi | hi <;> [exact Or.inl ⟨h, hi⟩; exact Or.inr ⟨h, hi⟩]
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    rw [hunion]
    intro s hs
    rcases hs with h | h
    · have him_le : s.im ≤ 0 := h.2
      rcases lt_or_eq_of_le him_le with him | him0
      · rw [Metric.continuousWithinAt_iff]
        intro δ hδ
        obtain ⟨r, hr, hbd⟩ := Metric.continuousWithinAt_iff.mp (hlo s h) δ hδ
        refine ⟨min r (-s.im), lt_min hr (by linarith), fun u hu hdu => ?_⟩
        have him_u : u.im < 0 := by
          have h1 := (Complex.abs_im_le_norm (u - s)).trans_lt
            (by simpa [dist_eq_norm] using hdu.trans_le (min_le_right _ _))
          rw [Complex.sub_im] at h1; linarith [(abs_lt.mp h1).2]
        exact hbd ⟨hu.elim And.left And.left, him_u.le⟩ (hdu.trans_le (min_le_left _ _))
      · exact (hlo s h).union (hhi s ⟨h.1, (him0.ge : 0 ≤ s.im)⟩)
    · have him_ge : 0 ≤ s.im := h.2
      rcases lt_or_eq_of_le him_ge with him | him0
      · rw [Metric.continuousWithinAt_iff]
        intro δ hδ
        obtain ⟨r, hr, hbd⟩ := Metric.continuousWithinAt_iff.mp (hhi s h) δ hδ
        refine ⟨min r s.im, lt_min hr him, fun u hu hdu => ?_⟩
        have him_u : 0 < u.im := by
          have h1 := (Complex.abs_im_le_norm (u - s)).trans_lt
            (by simpa [dist_eq_norm] using hdu.trans_le (min_le_right _ _))
          rw [Complex.sub_im] at h1; linarith [(abs_lt.mp h1).1]
        exact hbd ⟨hu.elim And.left And.left, him_u.le⟩ (hdu.trans_le (min_le_left _ _))
      · exact (hlo s ⟨h.1, (him0.symm.le : s.im ≤ 0)⟩).union (hhi s h)
  have hInt_diff : DifferentiableOn ℂ (gwDualIntegrand prob c ε η g) unitStrip := by
    refine differentiableOn_of_continuousOn_off_horizLine (a := 0) isOpen_unitStrip ?_ ?_
    · exact hInt_cont.mono fun s hs => ⟨unitStrip_subset_cl hs, fun h => by
        simp only [mem_insert_iff, mem_singleton_iff] at h
        rcases h with h0 | h1
        · have := congrArg Complex.re h0; simp at this; linarith [hs.1]
        · have := congrArg Complex.re h1; simp at this; linarith [hs.2]⟩
    · intro s hs
      rcases lt_or_gt_of_ne hs.2 with him_neg | him_pos
      · have hopen : IsOpen (unitStrip ∩ {u : ℂ | u.im < 0}) :=
          isOpen_unitStrip.inter (isOpen_lt Complex.continuous_im continuous_const)
        have hev : gwDualPsi prob c ε η g =ᶠ[𝓝 s] gwDualIntegrand prob c ε η g := by
          filter_upwards [hopen.mem_nhds ⟨hs.1, him_neg⟩] with u hu
          exact (gwDualIntegrand_neg_im prob g hu.2.le).symm
        exact ((hPsi_d.differentiableAt
          (isOpen_unitStripMinusOpen.mem_nhds ⟨hs.1.1, hs.1.2, him_neg⟩)).congr_of_eventuallyEq
          hev.symm).differentiableWithinAt
      · have hopen : IsOpen (unitStrip ∩ {u : ℂ | 0 < u.im}) :=
          isOpen_unitStrip.inter (isOpen_lt continuous_const Complex.continuous_im)
        have hs_conj : starRingEnd ℂ s ∈ unitStripMinusOpen :=
          ⟨by simpa using hs.1.1, by simpa using hs.1.2, by simpa using him_pos⟩
        have hd_refl := (hasDerivAt_conj_conj_gw (hPsi_d.differentiableAt
          (isOpen_unitStripMinusOpen.mem_nhds hs_conj)).hasDerivAt).differentiableAt
        have hev : (fun u : ℂ => starRingEnd ℂ (gwDualPsi prob c ε η g (starRingEnd ℂ u))) =ᶠ[𝓝 s]
            gwDualIntegrand prob c ε η g := by
          filter_upwards [hopen.mem_nhds ⟨hs.1, him_pos⟩] with u hu
          exact (gwDualIntegrand_pos_im prob g hu.2).symm
        exact (hd_refl.congr_of_eventuallyEq hev.symm).differentiableWithinAt
  obtain ⟨C, hC_nn, hC⟩ := gwDualPsi_decay prob hc0 hε hη hCstr hCG hM_nn hH_sup hG_bd
  have hInt_decay : ∀ s ∈ unitStrip,
      ‖gwDualIntegrand prob c ε η g s‖ ≤ C * Real.exp (-(π / 4 * |s.im|)) := by
    intro s hs
    rcases le_or_gt s.im 0 with him | him
    · rw [gwDualIntegrand_neg_im prob g him]
      rcases him.eq_or_lt with him0 | him_neg
      · have hmem : s ∈ unitStripMinusCl \ {0, 1} := ⟨⟨hs.1.le, hs.2.le, him⟩, fun h => by
          simp only [mem_insert_iff, mem_singleton_iff] at h
          rcases h with h0 | h1
          · have := congrArg Complex.re h0; simp at this; linarith [hs.1]
          · have := congrArg Complex.re h1; simp at this; linarith [hs.2]⟩
        have hs0 : s = (s.re : ℂ) := Complex.ext rfl him0
        have hmap : Tendsto (fun δ : ℝ => (s.re : ℂ) - ((δ : ℝ) : ℂ) * Complex.I) (𝓝[>] 0)
            (𝓝[unitStripMinusCl \ {0, 1}] s) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc' : Continuous fun δ : ℝ => (s.re : ℂ) - ((δ : ℝ) : ℂ) * Complex.I := by fun_prop
            simpa [← hs0] using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
            refine ⟨⟨by simp [hs.1.le], by simp [hs.2.le], by simp [hδ.le]⟩, fun h => ?_⟩
            simp only [mem_insert_iff, mem_singleton_iff] at h
            rcases h with h | h
            · have := congrArg Complex.re h; simp at this; linarith [hs.1]
            · have := congrArg Complex.re h; simp at this; linarith [hs.2]
        refine le_of_tendsto (((hPsi_c s hmem).tendsto.comp hmap).norm) ?_
        filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        have hbd := hC ((s.re : ℂ) - ((δ : ℝ) : ℂ) * Complex.I) ⟨by simp [hs.1], by simp [hs.2], by simp [hδ]⟩
        have him_eq : |((s.re : ℂ) - ((δ : ℝ) : ℂ) * Complex.I).im| = δ := by simp [abs_of_pos hδ]
        rw [him_eq] at hbd
        have hle : Real.exp (-(π / 4 * δ)) ≤ Real.exp (-(π / 4 * |s.im|)) := by
          rw [him0, abs_zero, mul_zero, neg_zero, Real.exp_zero, Real.exp_le_one_iff]
          nlinarith [Real.pi_pos, hδ]
        exact hbd.trans (mul_le_mul_of_nonneg_left hle hC_nn)
      · exact hC s ⟨hs.1, hs.2, him_neg⟩
    · rw [gwDualIntegrand_pos_im prob g him, Complex.norm_conj]
      simpa [abs_neg] using hC (starRingEnd ℂ s) ⟨by simpa using hs.1, by simpa using hs.2, by simpa using him⟩
  have hcau := strip_edge_cauchy hInt_diff (by positivity : 0 < π / 4) hInt_cont hInt_decay
  have hre : ∫ τ : ℝ, (gwDualIntegrand prob c ε η g ((τ : ℂ) * Complex.I)).re =
      ∫ τ : ℝ, (gwDualIntegrand prob c ε η g (1 + (τ : ℂ) * Complex.I)).re := by
    have h := congrArg Complex.re hcau.2.2
    have h1 := Complex.reCLM.integral_comp_comm hcau.1
    have h2 := Complex.reCLM.integral_comp_comm hcau.2.1
    simp only [Complex.reCLM_apply] at h1 h2; linarith
  have hsplit : ∀ (f : ℝ → ℝ), Integrable f → (∀ τ > 0, f (-τ) = f τ) →
      ∫ τ : ℝ, f τ = 2 * ∫ τ in Ioi (0 : ℝ), f τ := fun f hf heven => by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hf.integrableOn hf.integrableOn]
    have hneg : ∫ τ in Iic (0 : ℝ), f τ = ∫ τ in Ioi (0 : ℝ), f τ := by
      have h1 : ∫ τ in Ioi (0 : ℝ), f (-τ) = ∫ τ in Iic (0 : ℝ), f τ := by simp [integral_comp_neg_Ioi (0 : ℝ) f]
      rw [← h1]; exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ => heven τ (mem_Ioi.mp hτ)
    rw [hneg, two_mul]
  have hL := hsplit (fun τ => (gwDualIntegrand prob c ε η g ((τ : ℂ) * Complex.I)).re)
      (Complex.reCLM.integrable_comp hcau.1) fun τ hτ => by
    rw [show ((-τ : ℝ) : ℂ) * Complex.I = -((τ : ℂ) * Complex.I) by push_cast; ring,
      gwDualIntegrand_neg_im prob g (by simp; linarith),
      gwDualIntegrand_pos_im prob g (by simp; linarith)]; simp
  have hR := hsplit (fun τ => (gwDualIntegrand prob c ε η g (1 + (τ : ℂ) * Complex.I)).re)
      (Complex.reCLM.integrable_comp hcau.2.1) fun τ hτ => by
    have hconj : starRingEnd ℂ (1 + (τ : ℂ) * Complex.I) = 1 - (τ : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [show (1 : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I = 1 - (τ : ℂ) * Complex.I by push_cast; ring,
      gwDualIntegrand_neg_im prob g (by simp; linarith),
      gwDualIntegrand_pos_im prob g (by simp; linarith), hconj]; simp
  have hL_eq : ∫ τ in Ioi (0 : ℝ), (gwDualIntegrand prob c ε η g ((τ : ℂ) * Complex.I)).re =
      ∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε η g (-((τ : ℂ) * Complex.I))).re :=
    setIntegral_congr_fun measurableSet_Ioi fun τ hτ => by
      rw [gwDualIntegrand_pos_im prob g (by simp [mem_Ioi.mp hτ])]; simp
  have hR_eq : ∫ τ in Ioi (0 : ℝ), (gwDualIntegrand prob c ε η g (1 + (τ : ℂ) * Complex.I)).re =
      ∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε η g (1 - (τ : ℂ) * Complex.I)).re :=
    setIntegral_congr_fun measurableSet_Ioi fun τ hτ => by
      have hconj : starRingEnd ℂ (1 + (τ : ℂ) * Complex.I) = 1 - (τ : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [gwDualIntegrand_pos_im prob g (by simp [mem_Ioi.mp hτ]), hconj]; simp
  rw [hL, hR, hL_eq, hR_eq] at hre; linarith

/-- **General-weight contour identity at `η = 0`** (`cts:cauchy-dual` Step 1 for `(w, Q)`):
for `c ≥ c₀`, `g ∈ TestClass prob (c / 12)`, and `ε > 0`, the left (`s = -iτ`) and right
(`s = 1 - iτ`) edge real-part integrals of `gwDualPsi` at `η = 0` are equal. -/
theorem gwDual_contour_eq (prob : FixedWeightProblem) :
    ∃ c₀ : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧
      ∀ {c ε : ℝ}, c₀ ≤ c → 0 < ε → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        ∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε 0 g (-((τ : ℂ) * Complex.I))).re =
          ∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε 0 g (1 - (τ : ℂ) * Complex.I)).re := by
  have hA := jetAmplitude_nullAmp prob
  obtain ⟨c_cont, hc_cont, hH_cont⟩ := continuousOn_hankelContinuationW prob
  obtain ⟨c_diff, hc_diff, hH_diff⟩ := differentiableOn_hankelContinuationW prob
  obtain ⟨c_str, C_str, _, hc_str, hCstr, _, hstrip⟩ := generalWeight_strip_bounds prob
  obtain ⟨C_V, hCV_pos, hV_lead⟩ := generalWeight_cardyV_leading prob (x₀ := xiStar) xiStar_pos
  obtain ⟨C_G, hCG, hG_bd⟩ := goutWA_global_bound prob.w hA
  let c₀ : ℝ := max (max (max c_cont c_diff) c_str) (2 * C_V)
  have hc₀_ge : max 1 (24 * prob.totalShift) ≤ c₀ :=
    hc_cont.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨c₀, hc₀_ge, fun {c ε} hc hε {g} hg => ?_⟩
  have hc_cont' : c_cont ≤ c := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hc_diff' : c_diff ≤ c := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hc
  have hc_str' : c_str ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc_2CV : 2 * C_V ≤ c := (le_max_right _ _).trans hc
  have hcm : max 1 (24 * prob.totalShift) ≤ c := hc₀_ge.trans hc
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcm
  have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans hcm
  have hc0 : 0 < c := by linarith
  have ha_le : prob.totalShift ≤ c / 12 := by linarith [prob.totalShift_nonneg]
  set M : ℝ := prob.cardyNorm (c / 12) g
  have hM_nn : 0 ≤ M := prob.cardyNorm_nonneg ha_le g
  have hH_c := hH_cont hc_cont' hg
  have hH_d := hH_diff hc_diff' hg
  have hH_sup := (hstrip hc_str' hg).2.2
  let N : ℕ := Nat.ceil c + 2
  have hL_dom : ∃ FL : ℝ → ℝ, IntegrableOn FL (Ioi 0) ∧ ∀ η ∈ Ioc (0 : ℝ) 1, ∀ τ ∈ Ioi (0 : ℝ),
      ‖(gwDualPsi prob c ε η g (-((τ : ℂ) * Complex.I))).re‖ ≤ FL τ := by
    let C₀ : ℝ := π / (4 * √2 * (2 * xiStar) ^ (prob.w - 1) * √xiStar * nullAmp prob xiStar)
    let K : ℝ := (2 : ℝ) ^ N * (1 + ε) ^ 2 * (2 * C₀ * π * √3 / √c)
    refine ⟨fun τ => K * (|g (c * xT τ ^ 2 / 3)| * prob.cardyV (c / 12) (c * xT τ ^ 2 / 3) *
        (2 * c * xT τ / 3 * xD τ)), (integrableOn_Ioi_comp_xT_gw prob hc1 hcS hg).1.const_mul K, ?_⟩
    intro η hη τ hτ
    have hτ_pos : 0 < τ := mem_Ioi.mp hτ
    let y : ℝ := Real.tanh (π * τ / 4)
    have hy_mem : y ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [y]; rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr (by positivity [Real.pi_pos])) (Real.cosh_pos _),
        Real.tanh_lt_one _⟩
    have hz_eq : sTan (-((τ : ℂ) * Complex.I)) = -Complex.I * (y : ℂ) := by
      rw [show -((τ : ℂ) * Complex.I) = ((-τ : ℝ) : ℂ) * Complex.I by push_cast; ring, sTan_I_mul,
        show π * -τ / 4 = -(π * τ / 4) by ring, Real.tanh_neg]; push_cast; simp [y]
    have hcl : (-((τ : ℂ) * Complex.I)) ∈ unitStripCl \ {0, 1} := ⟨⟨by simp, by norm_num⟩, fun h => by
      simp only [mem_insert_iff, mem_singleton_iff] at h
      rcases h with h | h
      · have := congrArg Complex.im h; simp at this; linarith
      · have := congrArg Complex.re h; simp at this⟩
    have hzs_cl : sTan (-((τ : ℂ) * Complex.I)) ∈ closure halfDisc := (sTan_mem_cl_diff_singPts hcl).1
    have hb_eq : dualBStrip (-((τ : ℂ) * Complex.I)) = (xT τ : ℂ) := dualBStrip_imag_neg hτ_pos
    have hG_eq : hankelContinuationW prob.w c g (xT τ : ℂ) = (g (c * xT τ ^ 2 / 3) : ℂ) :=
      hankelContinuationW_ofReal prob.hw hc0 hg.cont hg.int_lift hg.fourier_odd (xT τ)
    have hΦ_norm : ‖Complex.exp (-((c : ℂ) * dualPhi0Strip (-((τ : ℂ) * Complex.I))))‖ =
        Real.exp (c * Bessel.besselL (xT τ)) := by
      rw [dualPhi0Strip_imag_neg hτ_pos, Complex.norm_exp]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.I_re, mul_zero, sub_zero, zero_mul]
      ring_nf
    have hGout_norm : ‖GoutWA prob.w (nullAmp prob) (-Complex.I * (y : ℂ))‖ =
        WslitWA prob.w (nullAmp prob) y := by
      have hc' := goutWA_conj_closure prob.w hA (slit_mem_diff hy_mem)
      rw [show starRingEnd ℂ (Complex.I * (y : ℂ)) = -Complex.I * (y : ℂ) by
        rw [map_mul, Complex.conj_I, Complex.conj_ofReal]] at hc'
      rw [hc', Complex.norm_conj, goutWA_modulus prob.w prob.hw hA hy_mem]
    have h1z2_norm : ‖((π / 4 : ℝ) : ℂ) * (1 + (-Complex.I * (y : ℂ)) ^ 2)‖ = (π / 4) * (1 - y ^ 2) := by
      rw [mul_pow, neg_sq, Complex.I_sq,
        show (1 : ℂ) + -1 * (y : ℂ) ^ 2 = ((1 - y ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by positivity [Real.pi_pos]) (by nlinarith [hy_mem.1, hy_mem.2]))]
    have hjac := wslitWA_xD_identity prob.w prob.hw hA hτ_pos
    have hx_ge : xiStar ≤ xT τ := (xT_gt_xiStar hτ_pos).le
    have hV_err := hV_lead hcm hx_ge
    have hCV_half : C_V / c ≤ 1 / 2 := by rw [div_le_iff₀ hc0]; linarith
    have hlead_pos : 0 < cardyLeading prob c (xT τ) := cardyLeading_pos prob hc0 (xT_pos τ)
    have hlead_le : cardyLeading prob c (xT τ) ≤ 2 * prob.cardyV (c / 12) (c * xT τ ^ 2 / 3) := by
      have h1 := (abs_le.mp (hV_err.trans hCV_half)).1
      have h2 : 1 / 2 ≤ prob.cardyV (c / 12) (c * xT τ ^ 2 / 3) / cardyLeading prob c (xT τ) := by linarith
      linarith [(le_div_iff₀ hlead_pos).mp h2]
    have hexp_id : (xT τ) ^ (prob.w - 1) * √(xT τ) * nullAmp prob (xT τ) * Real.exp (c * Bessel.besselL (xT τ)) * xD τ =
        (π * √3 / (√c * (2 : ℝ) ^ (prob.w - 1))) * cardyLeading prob c (xT τ) * (2 * c * xT τ / 3 * xD τ) := by
      unfold cardyLeading Bessel.besselAs Bessel.besselL
      have hxT := xT_pos τ
      have hsq : √(2 * π * (c * (2 * π * xT τ / 3))) = 2 * π * √c * √(xT τ) / √3 := by
        rw [show 2 * π * (c * (2 * π * xT τ / 3)) = (2 * π) ^ 2 * c * xT τ / 3 by ring,
          Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
      rw [hsq, mul_pow]
      have hsqx : √(xT τ) * √(xT τ) = xT τ := Real.mul_self_sqrt hxT.le
      have hsqc : √c * √c = c := Real.mul_self_sqrt hc0.le
      have hsq3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp [(Real.sqrt_pos.mpr hc0).ne', (Real.sqrt_pos.mpr hxT).ne',
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne', Real.pi_pos.ne']
      rw [show √(xT τ) ^ 2 = xT τ by rw [sq, hsqx], show √c ^ 2 = c by rw [sq, hsqc],
        show √3 ^ 2 = 3 by rw [sq, hsq3]]
      ring
    have hMε_le : ‖lowerMt ε (sTan (-((τ : ℂ) * Complex.I))) ^ 2‖ ≤ (1 + ε) ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_lowerMt_le hε.le hzs_cl) 2
    have hMη_le : ‖lowerMt η (sTan (-((τ : ℂ) * Complex.I))) ^ N‖ ≤ (2 : ℝ) ^ N := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_lowerMt_le hη.1.le hzs_cl).trans (by linarith [hη.2])) N
    have hC0_pos : 0 < C₀ := by
      obtain ⟨lo, hlo, hAlo⟩ := hA.lower
      have hAxi : 0 < nullAmp prob xiStar := lt_of_lt_of_le hlo (hAlo xiStar le_rfl)
      dsimp [C₀]; have := xiStar_pos; positivity
    have hcomb_real : y * WslitWA prob.w (nullAmp prob) y * ((π / 4) * (1 - y ^ 2)) *
        Real.exp (c * Bessel.besselL (xT τ)) =
        (C₀ * π * √3 / √c) * cardyLeading prob c (xT τ) * (2 * c * xT τ / 3 * xD τ) := by
      have h1 : y * WslitWA prob.w (nullAmp prob) y * ((π / 4) * (1 - y ^ 2)) =
          y * WslitWA prob.w (nullAmp prob) y * (1 - y ^ 2) * (π / 4) := by ring
      rw [h1, hjac]
      calc (π / (4 * √2 * xiStar ^ (prob.w - 1) * √xiStar * nullAmp prob xiStar)) *
            xT τ ^ (prob.w - 1) * √(xT τ) * nullAmp prob (xT τ) * xD τ * Real.exp (c * Bessel.besselL (xT τ))
          = (π / (4 * √2 * xiStar ^ (prob.w - 1) * √xiStar * nullAmp prob xiStar)) *
              (xT τ ^ (prob.w - 1) * √(xT τ) * nullAmp prob (xT τ) * Real.exp (c * Bessel.besselL (xT τ)) * xD τ) := by ring
        _ = (π / (4 * √2 * xiStar ^ (prob.w - 1) * √xiStar * nullAmp prob xiStar)) *
              ((π * √3 / (√c * (2 : ℝ) ^ (prob.w - 1))) * cardyLeading prob c (xT τ) * (2 * c * xT τ / 3 * xD τ)) := by
            rw [hexp_id]
        _ = (C₀ * π * √3 / √c) * cardyLeading prob c (xT τ) * (2 * c * xT τ / 3 * xD τ) := by
            dsimp [C₀]; rw [mul_pow]; ring
    calc ‖(gwDualPsi prob c ε η g (-((τ : ℂ) * Complex.I))).re‖
        ≤ ‖gwDualPsi prob c ε η g (-((τ : ℂ) * Complex.I))‖ := Complex.abs_re_le_norm _
      _ = |g (c * xT τ ^ 2 / 3)| *
            (y * WslitWA prob.w (nullAmp prob) y * ((π / 4) * (1 - y ^ 2)) * Real.exp (c * Bessel.besselL (xT τ))) *
            ‖lowerMt ε (sTan (-((τ : ℂ) * Complex.I))) ^ 2‖ *
            ‖lowerMt η (sTan (-((τ : ℂ) * Complex.I))) ^ N‖ := by
          unfold gwDualPsi
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hb_eq, hG_eq, hΦ_norm,
            Complex.norm_real, Real.norm_eq_abs]
          conv_lhs =>
            rw [hz_eq, hGout_norm, h1z2_norm, norm_mul, norm_neg, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_of_nonneg hy_mem.1.le, ← hz_eq]
          ring
      _ = |g (c * xT τ ^ 2 / 3)| *
            ((C₀ * π * √3 / √c) * cardyLeading prob c (xT τ) * (2 * c * xT τ / 3 * xD τ)) *
            ‖lowerMt ε (sTan (-((τ : ℂ) * Complex.I))) ^ 2‖ *
            ‖lowerMt η (sTan (-((τ : ℂ) * Complex.I))) ^ N‖ := by rw [hcomb_real]
      _ ≤ |g (c * xT τ ^ 2 / 3)| *
            ((C₀ * π * √3 / √c) * (2 * prob.cardyV (c / 12) (c * xT τ ^ 2 / 3)) * (2 * c * xT τ / 3 * xD τ)) *
            (1 + ε) ^ 2 * (2 : ℝ) ^ N := by
          have hdx_nn : 0 ≤ 2 * c * xT τ / 3 * xD τ := by positivity [xT_pos τ, xD_pos τ hτ_pos]
          have hV_nn : 0 ≤ prob.cardyV (c / 12) (c * xT τ ^ 2 / 3) :=
            prob.cardyV_nonneg ha_le (by positivity)
          gcongr
      _ = K * (|g (c * xT τ ^ 2 / 3)| * prob.cardyV (c / 12) (c * xT τ ^ 2 / 3) * (2 * c * xT τ / 3 * xD τ)) := by
          dsimp [K]; ring
  have hR_dom : ∃ FR : ℝ → ℝ, IntegrableOn FR (Ioi 0) ∧ ∀ η ∈ Ioc (0 : ℝ) 1, ∀ τ ∈ Ioi (0 : ℝ),
      ‖(gwDualPsi prob c ε η g (1 - (τ : ℂ) * Complex.I)).re‖ ≤ FR τ := by
    let C_R : ℝ := (C_str * M) * (C_G * (π / 4) * (2 : ℝ) ^ (1 / 4 : ℝ)) *
        (((1 + ε) / ε) * 4) ^ 2 * (2 : ℝ) ^ N
    refine ⟨fun τ => C_R * Real.exp (-(7 * π / 8) * τ),
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -(7 * π / 8) < 0) 0).const_mul C_R, ?_⟩
    intro η hη τ hτ
    have hτ_pos : 0 < τ := mem_Ioi.mp hτ
    set s : ℂ := 1 - (τ : ℂ) * Complex.I with hsdef
    have hscl : s ∈ unitStripCl := ⟨by simp [s], by simp [s]⟩
    have hsd : s ∈ unitStripCl \ {0, 1} := ⟨hscl, fun h => by
      simp only [mem_insert_iff, mem_singleton_iff] at h
      rcases h with h | h
      · have := congrArg Complex.re h; simp [s] at this
      · have := congrArg Complex.im h; simp [s] at this; linarith⟩
    have hzs_cl : sTan s ∈ closure halfDisc := (sTan_mem_cl_diff_singPts hsd).1
    have him_abs : |s.im| = τ := by simp [s, abs_of_pos hτ_pos]
    have h1 : ‖sTan s‖ ≤ 1 := (closure_halfDisc_subset (sTan_mem_closure hscl)).1
    have h2 : ‖hankelContinuationW prob.w c g (dualBStrip s)‖ ≤ C_str * M :=
      hH_sup (dualBStrip s) (by rw [hsdef, dualBStrip_one_add_imag_neg hτ_pos]; simp)
    have h3 : ‖Complex.exp (-((c : ℂ) * dualPhi0Strip s))‖ = 1 := by
      rw [hsdef, dualPhi0Strip_one_add_imag_neg hτ_pos, Complex.norm_exp]
      simp [edgePhi0Blaschke_re_edge]
    have h1z2_pos : 0 < ‖1 + sTan s ^ 2‖ := by
      rw [norm_one_add_sTan_sq hscl]; exact inv_pos.mpr (pow_pos (norm_pos_iff.mpr (cos_ne_zero_of_cl hscl)) 2)
    have h4 : ‖GoutWA prob.w (nullAmp prob) (sTan s) * (((π / 4 : ℝ) : ℂ) * (1 + sTan s ^ 2))‖ ≤
        C_G * (π / 4) * (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (π / 8 * τ) := by
      have hgb := hG_bd (sTan s) (sTan_mem_cl_diff_singPts hsd)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hcomb : ‖1 + sTan s ^ 2‖ ^ (-(5 / 4 : ℝ)) * ‖1 + sTan s ^ 2‖ =
          (‖1 + sTan s ^ 2‖⁻¹) ^ (1 / 4 : ℝ) := by
        rw [Real.inv_rpow h1z2_pos.le, ← Real.rpow_neg h1z2_pos.le, ← Real.rpow_add_one h1z2_pos.ne']
        congr 1; norm_num
      have hinv_le := (inv_one_add_sTan_sq_norm_le hscl).trans_eq (by rw [him_abs])
      have hinv4 : (‖1 + sTan s ^ 2‖⁻¹) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (π / 8 * τ) := by
        calc (‖1 + sTan s ^ 2‖⁻¹) ^ (1 / 4 : ℝ)
            ≤ (2 * Real.exp (π * τ / 2)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (inv_nonneg.mpr h1z2_pos.le) hinv_le (by norm_num)
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (π / 8 * τ) := by
              rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
      calc ‖GoutWA prob.w (nullAmp prob) (sTan s)‖ * (π / 4 * ‖1 + sTan s ^ 2‖)
          ≤ (C_G * ‖1 + sTan s ^ 2‖ ^ (-(5 / 4 : ℝ))) * (π / 4 * ‖1 + sTan s ^ 2‖) := by gcongr
        _ = C_G * (π / 4) * (‖1 + sTan s ^ 2‖⁻¹) ^ (1 / 4 : ℝ) := by rw [← hcomb]; ring
        _ ≤ C_G * (π / 4) * ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (π / 8 * τ)) := by gcongr
        _ = _ := by ring
    have h5 : ‖lowerMt ε (sTan s) ^ 2‖ ≤ (((1 + ε) / ε) * 4) ^ 2 * Real.exp (-(π * τ)) := by
      rw [norm_pow]
      have hM := (norm_lowerMt_decay hε hzs_cl).trans
        (mul_le_mul_of_nonneg_left ((norm_one_add_sTan_sq_le hscl).trans_eq (by rw [him_abs])) (by positivity))
      calc ‖lowerMt ε (sTan s)‖ ^ 2
          ≤ (((1 + ε) / ε) * 4 * Real.exp (-(π * τ / 2))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hM.trans_eq (by ring)) 2
        _ = (((1 + ε) / ε) * 4) ^ 2 * Real.exp (-(π * τ)) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have h6 : ‖lowerMt η (sTan s) ^ N‖ ≤ (2 : ℝ) ^ N := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_lowerMt_le hη.1.le hzs_cl).trans (by linarith [hη.2])) N
    have hexp : Real.exp (π / 8 * τ) * Real.exp (-(π * τ)) = Real.exp (-(7 * π / 8) * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖(gwDualPsi prob c ε η g s).re‖ ≤ ‖gwDualPsi prob c ε η g s‖ := Complex.abs_re_le_norm _
      _ ≤ 1 * ((C_str * M) * (1 * ((C_G * (π / 4) * (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (π / 8 * τ)) *
            ((((1 + ε) / ε) * 4) ^ 2 * Real.exp (-(π * τ)) * (2 : ℝ) ^ N)))) := by
          unfold gwDualPsi; simp only [norm_mul]
          calc ‖sTan s‖ * ‖hankelContinuationW prob.w c g (dualBStrip s)‖ *
                ‖Complex.exp (-((c : ℂ) * dualPhi0Strip s))‖ * ‖GoutWA prob.w (nullAmp prob) (sTan s)‖ *
                ‖lowerMt ε (sTan s) ^ 2‖ * ‖lowerMt η (sTan s) ^ N‖ *
                (‖((π / 4 : ℝ) : ℂ)‖ * ‖1 + sTan s ^ 2‖)
              = ‖sTan s‖ * (‖hankelContinuationW prob.w c g (dualBStrip s)‖ *
                  (‖Complex.exp (-((c : ℂ) * dualPhi0Strip s))‖ *
                    (‖GoutWA prob.w (nullAmp prob) (sTan s) * (((π / 4 : ℝ) : ℂ) * (1 + sTan s ^ 2))‖ *
                      (‖lowerMt ε (sTan s) ^ 2‖ * ‖lowerMt η (sTan s) ^ N‖)))) := by
                rw [norm_mul (GoutWA prob.w (nullAmp prob) (sTan s)), norm_mul ((π / 4 : ℝ) : ℂ)]; ring
            _ ≤ _ := by rw [h3]; gcongr
      _ = C_R * (Real.exp (π / 8 * τ) * Real.exp (-(π * τ))) := by dsimp [C_R]; ring
      _ = C_R * Real.exp (-(7 * π / 8) * τ) := by rw [hexp]
  have htend_edge : ∀ s ∈ unitStripMinusCl \ {0, 1},
      Tendsto (fun η : ℝ => (gwDualPsi prob c ε η g s).re) (𝓝[>] 0) (𝓝 (gwDualPsi prob c ε 0 g s).re) := by
    intro s hs
    have h1z2 : 1 + sTan s ^ 2 ≠ 0 := by
      rw [one_add_sTan_sq ⟨hs.1.1, hs.1.2.1⟩]
      exact inv_ne_zero (pow_ne_zero 2 (cos_ne_zero_of_cl ⟨hs.1.1, hs.1.2.1⟩))
    have hm0 : lowerMt 0 (sTan s) = 1 := by unfold lowerMt; simp [h1z2]
    have hmt : Tendsto (fun η : ℝ => lowerMt η (sTan s)) (𝓝[>] 0) (𝓝 (lowerMt 0 (sTan s))) := by
      rw [hm0]; exact tendsto_lowerMt_eta_zero h1z2
    refine Complex.continuous_re.continuousAt.tendsto.comp ?_
    unfold gwDualPsi
    exact (((tendsto_const_nhds.mul (hmt.pow _)).mul tendsto_const_nhds).congr fun η => by ring)
  obtain ⟨FL, hFL_int, hFL⟩ := hL_dom
  obtain ⟨FR, hFR_int, hFR⟩ := hR_dom
  have hTL : Tendsto (fun η : ℝ => ∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε η g (-((τ : ℂ) * Complex.I))).re)
      (𝓝[>] 0) (𝓝 (∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε 0 g (-((τ : ℂ) * Complex.I))).re)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
      (l := 𝓝[>] 0) FL ?_ ?_ hFL_int ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with η hη
      refine (Complex.continuous_re.comp_continuousOn ((gwDualPsi_continuousOn prob hH_c hε hη.1.le).comp
        (by fun_prop : Continuous fun τ : ℝ => -((τ : ℂ) * Complex.I)).continuousOn fun τ hτ =>
          ⟨⟨by simp, by norm_num, by simp; exact (mem_Ioi.mp hτ).le⟩, fun h => by
            simp only [mem_insert_iff, mem_singleton_iff] at h
            rcases h with h | h
            · have := congrArg Complex.im h; simp at this; linarith [mem_Ioi.mp hτ]
            · have := congrArg Complex.re h; simp at this⟩)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with η hη
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with τ hτ using hFL η hη τ hτ
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with τ hτ
      exact htend_edge _ ⟨⟨by simp, by norm_num, by simp; exact (mem_Ioi.mp hτ).le⟩, fun h => by
        simp only [mem_insert_iff, mem_singleton_iff] at h
        rcases h with h | h
        · have := congrArg Complex.im h; simp at this; linarith [mem_Ioi.mp hτ]
        · have := congrArg Complex.re h; simp at this⟩
  have hTR : Tendsto (fun η : ℝ => ∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε η g (1 - (τ : ℂ) * Complex.I)).re)
      (𝓝[>] 0) (𝓝 (∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε 0 g (1 - (τ : ℂ) * Complex.I)).re)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
      (l := 𝓝[>] 0) FR ?_ ?_ hFR_int ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with η hη
      refine (Complex.continuous_re.comp_continuousOn ((gwDualPsi_continuousOn prob hH_c hε hη.1.le).comp
        (by fun_prop : Continuous fun τ : ℝ => 1 - (τ : ℂ) * Complex.I).continuousOn fun τ hτ =>
          ⟨⟨by simp, by norm_num, by simp; exact (mem_Ioi.mp hτ).le⟩, fun h => by
            simp only [mem_insert_iff, mem_singleton_iff] at h
            rcases h with h | h
            · have := congrArg Complex.re h; simp at this
            · have := congrArg Complex.im h; simp at this; linarith [mem_Ioi.mp hτ]⟩)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with η hη
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with τ hτ using hFR η hη τ hτ
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with τ hτ
      exact htend_edge _ ⟨⟨by simp, by norm_num, by simp; exact (mem_Ioi.mp hτ).le⟩, fun h => by
        simp only [mem_insert_iff, mem_singleton_iff] at h
        rcases h with h | h
        · have := congrArg Complex.re h; simp at this
        · have := congrArg Complex.im h; simp at this; linarith [mem_Ioi.mp hτ]⟩
  have heq : (fun η : ℝ => ∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε η g (-((τ : ℂ) * Complex.I))).re) =ᶠ[𝓝[>] 0]
      (fun η : ℝ => ∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε η g (1 - (τ : ℂ) * Complex.I)).re) := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact gwDual_contour_eq_eta prob hc0 hε hη hCstr hCG hM_nn hH_c hH_d hH_sup hG_bd
  exact tendsto_nhds_unique (hTL.congr' heq) hTR

/-! ### 3. General-weight dual normalization and edge kernel `gwKedgeEps` -/

/-- General-weight dual normalization constant `C_0^{(w,Q)} * π √3 / (2^{w-1} √c)`:
`π² √3 / (4 √2 √c (2 ξ_*)^{w-1} √ξ_* Q(e^{-4π ξ_*}))`. -/
def gwDualPref (prob : FixedWeightProblem) (c : ℝ) : ℝ :=
  π ^ 2 * √3 / (4 * √2 * √c * (2 * xiStar) ^ (prob.w - 1) * √xiStar * nullAmp prob xiStar)

lemma gwDualPref_pos (prob : FixedWeightProblem) {c : ℝ} (hc : 0 < c) :
    0 < gwDualPref prob c := by
  obtain ⟨lo, hlo, hAlo⟩ := (jetAmplitude_nullAmp prob).lower
  have hAxi : 0 < nullAmp prob xiStar := lt_of_lt_of_le hlo (hAlo xiStar le_rfl)
  unfold gwDualPref
  have := xiStar_pos
  positivity

/-- General-weight dual edge kernel integrand (`ctu:main` Step 0, `cts:Kedge-eps`):
`M̃_ε(i y(F(v)))² * exp(i arg(GoutWA w A (i y(F(v))))) * (A(F(v)) / A(x')) * √(F'(v)) * exp(i c φ(v; x'))`. -/
def gwKedgeEpsIntegrand (w : ℕ) (A : ℝ → ℝ) (c ε x' v : ℝ) : ℂ :=
  lowerMt ε (Complex.I * (lowerY (edgeF v) : ℂ)) ^ 2 *
    Complex.exp (Complex.I * (Complex.arg (GoutWA w A (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ)) *
    ((A (edgeF v) / A x' * √(edgeF' v) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ))

/-- General-weight dual edge kernel `K_edge^{ε,(w,A)}(x'; c)` (`ctu:main` Step 0, `cts:Kedge-eps`). -/
def gwKedgeEps (w : ℕ) (A : ℝ → ℝ) (c ε x' : ℝ) : ℝ :=
  -(√(2 * c / 3)) *
    (Complex.exp (Complex.I * (π : ℂ) / 4) *
      ∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand w A c ε x' v).re

lemma gwKedgeEpsIntegrand_vT (w : ℕ) (A : ℝ → ℝ) {c ε x' τ : ℝ} (hτ : 0 ≤ τ) :
    gwKedgeEpsIntegrand w A c ε x' (vT τ) =
      lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2 *
        Complex.exp (Complex.I * (Complex.arg (GoutWA w A (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ)) *
        ((A (xT τ) / A x' * √(edgeF' (vT τ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((c * (4 * π / 3 * (xT τ - x') * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ)) := by
  unfold gwKedgeEpsIntegrand
  rw [edgeF_vT τ, lowerY_xT hτ, phiDual_eq (vT_nonneg hτ), edgeF_vT τ]

lemma continuousOn_gwKedgeEpsIntegrand (w : ℕ) {A : ℝ → ℝ} (hA : JetAmplitude A)
    (c : ℝ) {ε : ℝ} (hε : 0 < ε) (x' : ℝ) :
    ContinuousOn (fun v : ℝ => gwKedgeEpsIntegrand w A c ε x' v) (Ici 0) := by
  have hy_lt1 : ∀ v : ℝ, 0 ≤ v → lowerY (edgeF v) ∈ Ioo (-1 : ℝ) 1 := fun v hv => by
    have hx : xiStar ≤ edgeF v := by rw [← edgeF_zero]; exact edgeF_strictMonoOn.monotoneOn le_rfl hv hv
    have hch : √2 ≤ Real.cosh (π * edgeF v) := by
      rw [← FiveTerm.cosh_pi_xiStar]
      exact Real.cosh_le_cosh.mpr (by
        rw [abs_of_pos (mul_pos Real.pi_pos xiStar_pos), abs_of_pos (mul_pos Real.pi_pos (xiStar_pos.trans_le hx))]
        exact mul_le_mul_of_nonneg_left hx Real.pi_pos.le)
    have hden_pos : 0 < Real.cosh (π * edgeF v) + √2 := by positivity [Real.cosh_pos (π * edgeF v)]
    have hy1 : lowerY (edgeF v) < 1 := by
      unfold lowerY
      rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hden_pos]
      linarith [Real.sqrt_pos.mpr zero_lt_two]
    have hy0 : 0 ≤ lowerY (edgeF v) := by unfold lowerY; positivity
    exact ⟨by linarith, hy1⟩
  have hF_c : Continuous edgeF := continuous_iff_continuousAt.mpr fun v => (hasDerivAt_edgeF v).continuousAt
  have hF'_c : Continuous edgeF' := continuous_iff_continuousAt.mpr fun v => (hasDerivAt_edgeF' v).continuousAt
  have hy_c : ContinuousOn (fun v => lowerY (edgeF v)) (Ici 0) := by
    unfold lowerY
    exact (Real.continuous_sqrt.continuousOn.comp
      (((Real.continuous_cosh.comp (continuous_const.mul hF_c)).sub continuous_const).continuousOn.div
        ((Real.continuous_cosh.comp (continuous_const.mul hF_c)).add continuous_const).continuousOn
        fun _ _ => (add_pos (Real.cosh_pos _) (Real.sqrt_pos.mpr zero_lt_two)).ne')
      fun _ _ => mem_univ _)
  have hmt_c : ContinuousOn (fun v => lowerMt ε (Complex.I * (lowerY (edgeF v) : ℂ)) ^ 2) (Ici 0) := by
    have hmt : ContinuousOn (fun y : ℝ => lowerMt ε (Complex.I * (y : ℂ)) ^ 2) (Ioo (-1) 1) := by
      refine ContinuousOn.pow ?_ 2
      unfold lowerMt
      refine (continuousOn_const.mul (continuousOn_const.add ((continuousOn_const.mul
        Complex.continuous_ofReal.continuousOn).pow 2))).div
        ((continuousOn_const.add ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).pow 2)).add
          (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul Complex.continuous_ofReal.continuousOn))))
        fun y hy => by
          intro h
          rw [show (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (y : ℂ)) =
            ((1 - y ^ 2 + ε : ℝ) : ℂ) + Complex.I * ((ε * y : ℝ) : ℂ) by
            rw [mul_pow, Complex.I_sq]; push_cast; ring] at h
          have hre := congrArg Complex.re h
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hre
          have hy2 : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
          nlinarith
    exact hmt.comp hy_c hy_lt1
  have hth_c : ContinuousOn (fun v =>
      Complex.exp (Complex.I * (Complex.arg (GoutWA w A (Complex.I * (lowerY (edgeF v) : ℂ))) : ℂ))) (Ici 0) :=
    (continuousOn_exp_I_arg_goutWA w hA).comp hy_c hy_lt1
  have hA_c : ContinuousOn (fun v => A (edgeF v)) (Ici 0) :=
    hA.analytic.continuousOn.comp hF_c.continuousOn fun v hv => by
      rw [← edgeF_zero]; exact edgeF_strictMonoOn.monotoneOn le_rfl (mem_Ici.mp hv) (mem_Ici.mp hv)
  have hreal_c : ContinuousOn (fun v => A (edgeF v) / A x' * √(edgeF' v)) (Ici 0) :=
    (hA_c.div_const _).mul (Real.continuous_sqrt.comp hF'_c).continuousOn
  have hphi_c : Continuous fun v : ℝ => phiDual v x' := by
    unfold phiDual
    refine continuous_const.mul (intervalIntegral.continuous_primitive (fun a b => ?_) 0)
    exact (hF_c.sub continuous_const).intervalIntegrable a b
  have hexp_c : Continuous fun v : ℝ => Complex.exp (Complex.I * ((c * phiDual v x' : ℝ) : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul hphi_c)))
  unfold gwKedgeEpsIntegrand
  exact ((hmt_c.mul hth_c).mul (Complex.continuous_ofReal.comp_continuousOn hreal_c)).mul hexp_c.continuousOn

/-- Integrability and `v = vT τ` change of variables for `gwKedgeEpsIntegrand` (`prob.nullAmp`). -/
lemma gwKedgeEps_integrable_and_tau_eq (prob : FixedWeightProblem) (c : ℝ)
    {ε x' : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) (hx' : xiStar / 2 ≤ x') :
    IntegrableOn (fun v : ℝ => gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v) (Ioi 0) ∧
    (∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v =
      ∫ τ in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)) := by
  have hA := jetAmplitude_nullAmp prob
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
  have hqx' : q₀ ≤ nullAmp prob x' := (hq_bds hx').1
  obtain ⟨hW_int, _⟩ := lowerWeps_tanh_Ioi_bound hε
  have hτ_bd : ∀ τ : ℝ, 0 ≤ τ →
      ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)‖ ≤
        (1 / q₀) * lowerWeps ε (Real.tanh (π * τ / 4)) := fun τ hτ => by
    have hv_nn : 0 ≤ vT τ := vT_nonneg hτ
    have hF'_le1 : edgeF' (vT τ) ≤ 1 := by
      unfold edgeF'
      exact div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.cosh_sq (π * vT τ)])) (Real.sqrt_nonneg _)
    have hAxT_le1 : nullAmp prob (xT τ) ≤ 1 := (hq_bds (by linarith [xiStar_le_xT τ, xiStar_pos])).2
    have hAxT_nn : 0 ≤ nullAmp prob (xT τ) := (lt_of_lt_of_le hq0_pos (hq_bds (by linarith [xiStar_le_xT τ, xiStar_pos])).1).le
    have hmt_norm : ‖lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2‖ =
        lowerWeps ε (Real.tanh (π * τ / 4)) := by rw [norm_pow]; rfl
    rw [gwKedgeEpsIntegrand_vT prob.w (nullAmp prob) hτ, norm_mul, norm_mul, norm_mul, norm_mul, hmt_norm,
      show Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ) =
        (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      show Complex.I * ((c * (4 * π / 3 * (xT τ - x') * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ) =
        ((c * (4 * π / 3 * (xT τ - x') * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity [edgeF'_nonneg hv_nn, lt_of_lt_of_le hq0_pos hqx']),
      Complex.norm_real, Real.norm_of_nonneg (vD_pos τ).le]
    have hfac : nullAmp prob (xT τ) / nullAmp prob x' * √(edgeF' (vT τ)) * vD τ ≤ 1 / q₀ := by
      calc nullAmp prob (xT τ) / nullAmp prob x' * √(edgeF' (vT τ)) * vD τ
          ≤ (1 / q₀) * 1 * 1 := mul_le_mul
            (mul_le_mul (div_le_div₀ zero_le_one hAxT_le1 hq0_pos hqx')
              (Real.sqrt_le_one.mpr hF'_le1) (Real.sqrt_nonneg _) (by positivity))
            (vD_le_one τ) (vD_pos τ).le (by positivity)
        _ = 1 / q₀ := by ring
    have hW_nn : 0 ≤ lowerWeps ε (Real.tanh (π * τ / 4)) := sq_nonneg _
    nlinarith
  have hH_c := continuousOn_gwKedgeEpsIntegrand prob.w hA c hε.1 x'
  have hτ_int : IntegrableOn (fun τ => gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)) (Ioi 0) := by
    refine (hW_int.const_mul (1 / q₀)).mono' ?_ ?_
    · exact ((hH_c.comp continuous_vT.continuousOn fun τ hτ => vT_nonneg (mem_Ioi.mp hτ).le).mul
        (Complex.continuous_ofReal.comp continuous_vD).continuousOn).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ using hτ_bd τ (mem_Ioi.mp hτ).le
  have hcov_R : ∀ R : ℝ, 0 ≤ R →
      ∫ v in (0 : ℝ)..(vT R), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v =
        ∫ τ in (0 : ℝ)..R, gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ) := fun R hR => by
    have hd : ∀ τ ∈ uIcc (0 : ℝ) R, HasDerivAt vT (vD τ) τ := fun τ _ => hasDerivAt_vT τ
    have hcont_t : ContinuousOn (gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x') (vT '' uIcc 0 R) :=
      hH_c.mono (by rintro v ⟨τ, hτ, rfl⟩; rw [uIcc_of_le hR] at hτ; exact vT_nonneg hτ.1)
    have hiL : IntervalIntegrable (gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x') volume 0 (vT R) :=
      (hH_c.mono fun x hx => by rw [uIcc_of_le (vT_nonneg hR)] at hx; exact hx.1).intervalIntegrable
    have hiR : IntervalIntegrable (fun τ => gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ))
        volume 0 R :=
      ((hH_c.comp continuous_vT.continuousOn fun τ hτ => by
        rw [uIcc_of_le hR] at hτ; exact vT_nonneg hτ.1).mul
        (Complex.continuous_ofReal.comp continuous_vD).continuousOn).intervalIntegrable
    have hre := intervalIntegral.integral_comp_mul_deriv' hd continuous_vD.continuousOn
      (Complex.continuous_re.comp_continuousOn hcont_t)
    have him := intervalIntegral.integral_comp_mul_deriv' hd continuous_vD.continuousOn
      (Complex.continuous_im.comp_continuousOn hcont_t)
    dsimp only [Function.comp] at hre him
    rw [FiveTerm.vT_zero] at hre him
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hiL,
        ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hiR]
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact hre.symm
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hiL,
        ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hiR]
      simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      exact him.symm
  have hmax_tend : Tendsto (fun R : ℝ => vT (max R 0)) atTop atTop :=
    tendsto_vT_atTop.comp (tendsto_atTop_mono (fun R => le_max_left R 0) tendsto_id)
  have hV_int : IntegrableOn (fun v : ℝ => gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v) (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (∫ τ in Ioi (0 : ℝ), (1 / q₀) * lowerWeps ε (Real.tanh (π * τ / 4))) 0 ?_ hmax_tend ?_
    · intro R
      exact ((hH_c.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · refine eventually_atTop.mpr ⟨0, fun R hR => ?_⟩
      rw [max_eq_left hR]
      have hd : ∀ τ ∈ uIcc (0 : ℝ) R, HasDerivAt vT (vD τ) τ := fun τ _ => hasDerivAt_vT τ
      have hcont_n : ContinuousOn (fun v => ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v‖)
          (vT '' uIcc 0 R) :=
        hH_c.norm.mono (by rintro v ⟨τ, hτ, rfl⟩; rw [uIcc_of_le hR] at hτ; exact vT_nonneg hτ.1)
      have hcov_n := intervalIntegral.integral_comp_mul_deriv' hd continuous_vD.continuousOn hcont_n
      dsimp only [Function.comp] at hcov_n; rw [FiveTerm.vT_zero] at hcov_n
      have hnorm_v : ∫ v in (0 : ℝ)..(vT R), ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v‖ =
          ∫ τ in (0 : ℝ)..R, ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)‖ := by
        rw [← hcov_n]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (vD_pos τ).le]
      rw [hnorm_v, intervalIntegral.integral_of_le hR]
      calc ∫ τ in Ioc (0 : ℝ) R, ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)‖
          ≤ ∫ τ in Ioi (0 : ℝ), ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)‖ :=
            setIntegral_mono_set hτ_int.norm
              (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ => norm_nonneg _)
              Ioc_subset_Ioi_self.eventuallySubset
        _ ≤ ∫ τ in Ioi (0 : ℝ), (1 / q₀) * lowerWeps ε (Real.tanh (π * τ / 4)) :=
            setIntegral_mono_on hτ_int.norm (hW_int.const_mul (1 / q₀)) measurableSet_Ioi
              fun τ hτ => hτ_bd τ (mem_Ioi.mp hτ).le
  refine ⟨hV_int, ?_⟩
  have hL : Tendsto (fun R : ℝ => ∫ v in (0 : ℝ)..(vT R), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v)
      atTop (𝓝 (∫ v in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' v)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hV_int tendsto_id).comp tendsto_vT_atTop
  have hR : Tendsto (fun R : ℝ => ∫ τ in (0 : ℝ)..R, gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ))
      atTop (𝓝 (∫ τ in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hτ_int tendsto_id
  exact tendsto_nhds_unique (hL.congr' (eventually_ge_atTop 0 |>.mono hcov_R)) hR

lemma continuousOn_gwKedgeEps (prob : FixedWeightProblem) {c ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    ContinuousOn (gwKedgeEps prob.w (nullAmp prob) c ε) (Ici (xiStar / 2)) := by
  have hA := jetAmplitude_nullAmp prob
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  obtain ⟨hW_int, _⟩ := lowerWeps_tanh_Ioi_bound hε
  let baseK : ℝ → ℝ → ℂ := fun x' τ =>
    lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2 *
      Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ)) *
      ((nullAmp prob (xT τ) * √(edgeF' (vT τ)) * vD τ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((c * (4 * π / 3 * (xT τ - x') * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ))
  have hbase_bd : ∀ x' : ℝ, ∀ τ ∈ Ioi (0 : ℝ), ‖baseK x' τ‖ ≤ lowerWeps ε (Real.tanh (π * τ / 4)) := fun x' τ hτ => by
    have hτ_nn : 0 ≤ τ := (mem_Ioi.mp hτ).le
    have hmt_n : ‖lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2‖ =
        lowerWeps ε (Real.tanh (π * τ / 4)) := by rw [norm_pow]; rfl
    have hF'_le1 : edgeF' (vT τ) ≤ 1 := by
      unfold edgeF'
      exact div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.cosh_sq (π * vT τ)])) (Real.sqrt_nonneg _)
    have hAxT_le1 : nullAmp prob (xT τ) ≤ 1 := (hq_bds (by linarith [xiStar_le_xT τ, xiStar_pos])).2
    have hAxT_nn : 0 ≤ nullAmp prob (xT τ) := (lt_of_lt_of_le hq0_pos (hq_bds (by linarith [xiStar_le_xT τ, xiStar_pos])).1).le
    dsimp [baseK]
    rw [norm_mul, norm_mul, norm_mul, hmt_n,
      show Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ) =
        (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      show Complex.I * ((c * (4 * π / 3 * (xT τ - x') * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ) =
        ((c * (4 * π / 3 * (xT τ - x') * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity [vD_pos τ])]
    have hfac : nullAmp prob (xT τ) * √(edgeF' (vT τ)) * vD τ ≤ 1 := by
      calc _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hAxT_le1 (Real.sqrt_le_one.mpr hF'_le1) (Real.sqrt_nonneg _) zero_le_one)
            (vD_le_one τ) (vD_pos τ).le (by norm_num)
        _ = 1 := by ring
    have hW_nn : 0 ≤ lowerWeps ε (Real.tanh (π * τ / 4)) := sq_nonneg _
    nlinarith
  have hbase_cont : Continuous fun (p : ℝ × ℝ) => baseK p.1 p.2 := by
    dsimp [baseK]
    have hxT_c : Continuous xT := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_xT t).continuousAt
    have hF'_c : Continuous edgeF' := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_edgeF' t).continuousAt
    have htanh_c : Continuous fun τ : ℝ => Real.tanh (π * τ / 4) := by
      have : (fun τ : ℝ => Real.tanh (π * τ / 4)) = fun τ => Real.sinh (π * τ / 4) / Real.cosh (π * τ / 4) :=
        funext fun τ => Real.tanh_eq_sinh_div_cosh _
      rw [this]; exact (Real.continuous_sinh.comp (by fun_prop)).div (Real.continuous_cosh.comp (by fun_prop))
        fun τ => (Real.cosh_pos _).ne'
    have hmt_c : Continuous fun τ : ℝ => lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2 := by
      refine Continuous.pow ?_ 2
      unfold lowerMt
      refine (continuous_const.mul (continuous_const.add ((continuous_const.mul
        (Complex.continuous_ofReal.comp htanh_c)).pow 2))).div
        ((continuous_const.add ((continuous_const.mul (Complex.continuous_ofReal.comp htanh_c)).pow 2)).add
          (continuous_const.mul (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp htanh_c)))))
        fun τ => by
          intro h; set y := Real.tanh (π * τ / 4)
          rw [show (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (y : ℂ)) =
            ((1 - y ^ 2 + ε : ℝ) : ℂ) + Complex.I * ((ε * y : ℝ) : ℂ) by
            rw [mul_pow, Complex.I_sq]; push_cast; ring] at h
          have hre := congrArg Complex.re h
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hre
          nlinarith [Real.tanh_sq_lt_one (π * τ / 4), hε.1]
    have hth_c : Continuous fun τ : ℝ =>
        Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ)) :=
      (continuousOn_exp_I_arg_goutWA prob.w hA).comp_continuous htanh_c fun τ =>
        ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    have hq_c : Continuous (nullAmp prob) := by
      have : nullAmp prob = fun x => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) :=
        funext (nullAmp_eq_prod prob)
      rw [this]; fun_prop
    have hxN_c : Continuous fun τ : ℝ => cumulN (xT τ) :=
      continuousOn_cumulN.comp_continuous hxT_c fun τ => xiStar_le_xT τ
    have h1_c : Continuous fun p : ℝ × ℝ =>
        lowerMt ε (Complex.I * (Real.tanh (π * p.2 / 4) : ℂ)) ^ 2 := hmt_c.comp continuous_snd
    have h2_c : Continuous fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * p.2 / 4) : ℂ))) : ℂ)) :=
      hth_c.comp continuous_snd
    have h3_c : Continuous fun p : ℝ × ℝ =>
        ((nullAmp prob (xT p.2) * √(edgeF' (vT p.2)) * vD p.2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (((hq_c.comp (hxT_c.comp continuous_snd)).mul
          (Real.continuous_sqrt.comp (hF'_c.comp (continuous_vT.comp continuous_snd)))).mul
          (continuous_vD.comp continuous_snd))
    have h4_c : Continuous fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * ((c * (4 * π / 3 * (xT p.2 - p.1) * vT p.2 - 2 * π * cumulN (xT p.2)) : ℝ) : ℂ)) := by
      have hxT2 : Continuous fun p : ℝ × ℝ => xT p.2 := hxT_c.comp continuous_snd
      have hvT2 : Continuous fun p : ℝ × ℝ => vT p.2 := continuous_vT.comp continuous_snd
      have hxN2 : Continuous fun p : ℝ × ℝ => cumulN (xT p.2) := hxN_c.comp continuous_snd
      have harg : Continuous fun p : ℝ × ℝ =>
          c * (4 * π / 3 * (xT p.2 - p.1) * vT p.2 - 2 * π * cumulN (xT p.2)) := by fun_prop
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp harg))
    exact ((h1_c.mul h2_c).mul h3_c).mul h4_c
  have hI_cont : Continuous fun x' : ℝ => ∫ τ in Ioi (0 : ℝ), baseK x' τ :=
    MeasureTheory.continuous_of_dominated (μ := volume.restrict (Ioi 0))
      (F := baseK) (bound := fun τ => lowerWeps ε (Real.tanh (π * τ / 4)))
      (fun x' => (hbase_cont.comp (continuous_const.prodMk continuous_id : Continuous fun τ : ℝ => (x', τ))).continuousOn.aestronglyMeasurable measurableSet_Ioi)
      (fun x' => ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => hbase_bd x' τ hτ)
      hW_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ => by
        simpa only [Function.comp_def, id_eq] using
          hbase_cont.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => τ)))
  have hq_c : Continuous (nullAmp prob) := by
    have : nullAmp prob = fun x => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) :=
      funext (nullAmp_eq_prod prob)
    rw [this]; fun_prop
  have hrew : Set.EqOn (gwKedgeEps prob.w (nullAmp prob) c ε)
      (fun x' : ℝ => -(√(2 * c / 3)) *
        (Complex.exp (Complex.I * (π : ℂ) / 4) *
          (((nullAmp prob x')⁻¹ : ℝ) : ℂ) * ∫ τ in Ioi (0 : ℝ), baseK x' τ).re)
      (Ici (xiStar / 2)) := by
    intro x' hx'
    have hτ_eq := (gwKedgeEps_integrable_and_tau_eq prob c hε hx').2
    unfold gwKedgeEps
    rw [hτ_eq]
    have hpt : Set.EqOn
        (fun τ : ℝ => gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ))
        (fun τ : ℝ => (((nullAmp prob x')⁻¹ : ℝ) : ℂ) * baseK x' τ) (Ioi 0) := by
      intro τ hτ
      dsimp only
      rw [gwKedgeEpsIntegrand_vT prob.w (nullAmp prob) (mem_Ioi.mp hτ).le]
      dsimp [baseK]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, MeasureTheory.integral_const_mul]
    dsimp only; rw [mul_assoc]
  refine ContinuousOn.congr ?_ hrew
  refine continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
    ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (hq_c.continuousOn.inv₀ fun x' hx' => (lt_of_lt_of_le hq0_pos (hq_bds hx').1).ne'))).mul
      hI_cont.continuousOn))

/-! ### 4. Left-edge reduction (`s = -i τ`) -/

private lemma gwDualPsi_left_re_eq (prob : FixedWeightProblem) {c ε : ℝ} (hc : 0 < c)
    {g : ℝ → ℝ} (hg : TestClass prob (c / 12) g) {τ : ℝ} (hτ : 0 < τ) :
    (gwDualPsi prob c ε 0 g (-((τ : ℂ) * Complex.I))).re =
      -gwDualPref prob c * g (c * xT τ ^ 2 / 3) * cardyLeading prob c (xT τ) *
        lowerWeps ε (lowerY (xT τ)) *
        Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY (xT τ)) -
          2 * π * c * cumulN (xT τ)) *
        (2 * c * xT τ / 3 * xD τ) := by
  have hA := jetAmplitude_nullAmp prob
  let y : ℝ := Real.tanh (π * τ / 4)
  have hy_mem : y ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [y]; rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr (by positivity [Real.pi_pos])) (Real.cosh_pos _),
      Real.tanh_lt_one _⟩
  have hy_eq : lowerY (xT τ) = y := lowerY_xT hτ.le
  have hz_eq : sTan (-((τ : ℂ) * Complex.I)) = -Complex.I * (y : ℂ) := by
    rw [show -((τ : ℂ) * Complex.I) = ((-τ : ℝ) : ℂ) * Complex.I by push_cast; ring, sTan_I_mul,
      show π * -τ / 4 = -(π * τ / 4) by ring, Real.tanh_neg]; push_cast; simp [y]
  have h1z2_ne : (1 : ℂ) + sTan (-((τ : ℂ) * Complex.I)) ^ 2 ≠ 0 := by
    rw [hz_eq, mul_pow, neg_sq, Complex.I_sq]
    intro h; have hre := congrArg Complex.re h
    rw [show (1 : ℂ) + -1 * (y : ℂ) ^ 2 = ((1 - y ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re, Complex.zero_re] at hre
    nlinarith [hy_mem.1, hy_mem.2]
  have hm0 : lowerMt 0 (-Complex.I * (y : ℂ)) = 1 := by
    rw [← hz_eq]; unfold lowerMt; simp [h1z2_ne]
  have hb_eq : dualBStrip (-((τ : ℂ) * Complex.I)) = (xT τ : ℂ) := dualBStrip_imag_neg hτ
  have hG_eq : hankelContinuationW prob.w c g (xT τ : ℂ) = (g (c * xT τ ^ 2 / 3) : ℂ) :=
    hankelContinuationW_ofReal prob.hw hc hg.cont hg.int_lift hg.fourier_odd (xT τ)
  have hΦ_eq : Complex.exp (-((c : ℂ) * dualPhi0Strip (-((τ : ℂ) * Complex.I)))) =
      ((Real.exp (c * Bessel.besselL (xT τ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * π * c * cumulN (xT τ) : ℝ) : ℂ)) := by
    rw [dualPhi0Strip_imag_neg hτ]
    have : -((c : ℂ) * (-((Bessel.besselL (xT τ) : ℝ) : ℂ) -
        Complex.I * ((2 * π * cumulN (xT τ) : ℝ) : ℂ))) =
        ((c * Bessel.besselL (xT τ) : ℝ) : ℂ) +
        Complex.I * ((2 * π * c * cumulN (xT τ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.exp_add, ← Complex.ofReal_exp]
  have hGout_conj : GoutWA prob.w (nullAmp prob) (-Complex.I * (y : ℂ)) =
      ((WslitWA prob.w (nullAmp prob) y : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ)) := by
    set G := GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))
    have hc' := goutWA_conj_closure prob.w hA (slit_mem_diff hy_mem)
    rw [show starRingEnd ℂ (Complex.I * (y : ℂ)) = -Complex.I * (y : ℂ) by
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]] at hc'
    have hpol : G = (‖G‖ : ℂ) * Complex.exp ((Complex.arg G : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I G).symm
    have hmod : ‖G‖ = WslitWA prob.w (nullAmp prob) y := goutWA_modulus prob.w prob.hw hA hy_mem
    rw [hc']
    change starRingEnd ℂ G = _
    conv_lhs => rw [hpol]
    rw [hmod, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 2; ring
  have hMt_conj : lowerMt ε (-Complex.I * (y : ℂ)) ^ 2 =
      ((lowerWeps ε y : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Complex.arg (lowerMt ε (Complex.I * (y : ℂ))) : ℝ) : ℂ)) := by
    set M := lowerMt ε (Complex.I * (y : ℂ))
    have hconj : lowerMt ε (-Complex.I * (y : ℂ)) = starRingEnd ℂ M := by
      dsimp [M]; unfold lowerMt
      simp only [map_div₀, map_mul, map_add, map_pow, Complex.conj_ofReal, map_one, Complex.conj_I]
    have hpol : M = (‖M‖ : ℂ) * Complex.exp ((Complex.arg M : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I M).symm
    rw [hconj]
    conv_lhs => rw [hpol]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    unfold lowerWeps
    congr 1; congr 1; push_cast; ring
  have h1z2_eq : (((π / 4 : ℝ) : ℂ) * (1 + (-Complex.I * (y : ℂ)) ^ 2)) =
      (((π / 4) * (1 - y ^ 2) : ℝ) : ℂ) := by
    rw [mul_pow, neg_sq, Complex.I_sq]; push_cast; ring
  have hjac := wslitWA_xD_identity prob.w prob.hw hA hτ
  have hreal_id : y * Real.exp (c * Bessel.besselL (xT τ)) * WslitWA prob.w (nullAmp prob) y *
      ((π / 4) * (1 - y ^ 2)) =
      gwDualPref prob c * cardyLeading prob c (xT τ) * (2 * c * xT τ / 3 * xD τ) := by
    have h1 : y * Real.exp (c * Bessel.besselL (xT τ)) * WslitWA prob.w (nullAmp prob) y * ((π / 4) * (1 - y ^ 2)) =
        (y * WslitWA prob.w (nullAmp prob) y * (1 - y ^ 2) * (π / 4)) * Real.exp (c * Bessel.besselL (xT τ)) := by ring
    rw [h1, hjac]
    unfold gwDualPref cardyLeading Bessel.besselAs Bessel.besselL
    have hxT := xT_pos τ
    have hsq : √(2 * π * (c * (2 * π * xT τ / 3))) = 2 * π * √c * √(xT τ) / √3 := by
      rw [show 2 * π * (c * (2 * π * xT τ / 3)) = (2 * π) ^ 2 * c * xT τ / 3 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    rw [hsq, mul_pow, mul_pow]
    obtain ⟨lo, hlo, hAlo⟩ := hA.lower
    have hAxi : 0 < nullAmp prob xiStar := lt_of_lt_of_le hlo (hAlo xiStar le_rfl)
    have hsqx : √(xT τ) ^ 2 = xT τ := Real.sq_sqrt hxT.le
    have hsqc : √c ^ 2 = c := Real.sq_sqrt hc.le
    have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr hc).ne', (Real.sqrt_pos.mpr hxT).ne',
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
      (Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr xiStar_pos).ne',
      Real.pi_pos.ne', hAxi.ne', (pow_pos xiStar_pos (prob.w - 1)).ne']
    rw [hsqx, hsqc, hsq3]; ring
  have hθ_eq : -(Complex.I * ((lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε y - 2 * π * c * cumulN (xT τ) : ℝ) : ℂ)) =
      Complex.I * ((2 * π * c * cumulN (xT τ) : ℝ) : ℂ) +
        -Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ) +
        -Complex.I * ((2 * Complex.arg (lowerMt ε (Complex.I * (y : ℂ))) : ℝ) : ℂ) := by
    unfold lowerThetaEps; push_cast; ring
  have hpsi_eq : gwDualPsi prob c ε 0 g (-((τ : ℂ) * Complex.I)) =
      -Complex.I * (((gwDualPref prob c * g (c * xT τ ^ 2 / 3) * cardyLeading prob c (xT τ) *
        lowerWeps ε y * (2 * c * xT τ / 3 * xD τ) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε y -
          2 * π * c * cumulN (xT τ) : ℝ) : ℂ)) := by
    unfold gwDualPsi
    dsimp only
    rw [hz_eq, hb_eq, hG_eq, hΦ_eq, hGout_conj, hMt_conj, hm0, one_pow, mul_one, h1z2_eq]
    calc -Complex.I * (y : ℂ) * (g (c * xT τ ^ 2 / 3) : ℂ) *
          ((Real.exp (c * Bessel.besselL (xT τ)) : ℂ) * Complex.exp (Complex.I * ((2 * π * c * cumulN (xT τ) : ℝ) : ℂ))) *
          ((WslitWA prob.w (nullAmp prob) y : ℂ) *
            Complex.exp (-Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ))) *
          ((lowerWeps ε y : ℂ) * Complex.exp (-Complex.I * ((2 * Complex.arg (lowerMt ε (Complex.I * (y : ℂ))) : ℝ) : ℂ))) *
          (((π / 4) * (1 - y ^ 2) : ℝ) : ℂ)
        = -Complex.I * (((g (c * xT τ ^ 2 / 3) * (y * Real.exp (c * Bessel.besselL (xT τ)) *
              WslitWA prob.w (nullAmp prob) y * ((π / 4) * (1 - y ^ 2))) * lowerWeps ε y : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((2 * π * c * cumulN (xT τ) : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ)) *
              Complex.exp (-Complex.I * ((2 * Complex.arg (lowerMt ε (Complex.I * (y : ℂ))) : ℝ) : ℂ))) := by
          push_cast; ring
      _ = _ := by
          rw [hreal_id, ← Complex.exp_add, ← Complex.exp_add, ← hθ_eq]
          push_cast; ring
  rw [hpsi_eq, hy_eq]
  set R : ℝ := gwDualPref prob c * g (c * xT τ ^ 2 / 3) * cardyLeading prob c (xT τ) *
      lowerWeps ε y * (2 * c * xT τ / 3 * xD τ)
  set θ : ℝ := lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε y - 2 * π * c * cumulN (xT τ)
  have hexp_im : (-Complex.I * (R : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))).re = -R * Real.sin θ := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.neg_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Real.sin_neg]
    ring
  rw [hexp_im]
  dsimp [R]; ring

/-- Left-edge reduction (`s = -i τ`) with leading-order Cardy error `O_{w,Q}(M[g] / c)`. -/
private lemma gwDualPsi_left_integral_eq (prob : FixedWeightProblem) :
    ∃ c₀ C : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧
      ∀ {c ε : ℝ}, c₀ ≤ c → 0 < ε → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        ∃ E : ℝ, |E| ≤ C * prob.cardyNorm (c / 12) g / c ∧
          ∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε 0 g (-((τ : ℂ) * Complex.I))).re =
            -gwDualPref prob c *
              ((∫ t in Ioi (c * xiStar ^ 2 / 3),
                  g t * prob.cardyV (c / 12) t *
                    lowerWeps ε (lowerY (√(3 * t / c))) *
                    Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY (√(3 * t / c))) -
                      2 * π * c * cumulN (√(3 * t / c)))) + E) := by
  have hA := jetAmplitude_nullAmp prob
  obtain ⟨CV, hCV_pos, hV_lead⟩ := generalWeight_cardyV_leading prob (x₀ := xiStar) xiStar_pos
  refine ⟨max (max 1 (24 * prob.totalShift)) (2 * CV), 2 * CV, le_max_left _ _, by positivity, ?_⟩
  intro c ε hc hε g hg
  have hcm : max 1 (24 * prob.totalShift) ≤ c := (le_max_left _ _).trans hc
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcm
  have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans hcm
  have hc_2CV : 2 * CV ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have ha_le : prob.totalShift ≤ c / 12 := by linarith [prob.totalShift_nonneg]
  obtain ⟨hVx_int, hVx_le⟩ := integrableOn_Ioi_comp_xT_gw prob hc1 hcS hg
  let F : ℝ → ℝ := fun x =>
    lowerWeps ε (lowerY x) *
      Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY x) - 2 * π * c * cumulN x)
  have hF_bd : ∀ x : ℝ, xiStar < x → |F x| ≤ 1 := fun x hx => by
    have hW := lowerWeps_mem_Icc hε.le hx
    dsimp [F]
    rw [abs_mul, abs_of_nonneg hW.1]
    exact (mul_le_mul hW.2 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hF_cont : ContinuousOn F (Ioi xiStar) := by
    have hy_mem : ∀ x ∈ Ioi xiStar, lowerY x ∈ Ioo (-1 : ℝ) 1 := fun x hx => by
      have hx' := mem_Ioi.mp hx
      have hch : √2 < Real.cosh (π * x) := by
        rw [← FiveTerm.cosh_pi_xiStar]
        exact Real.cosh_lt_cosh.mpr (by
          rw [abs_of_pos (mul_pos Real.pi_pos xiStar_pos), abs_of_pos (mul_pos Real.pi_pos (xiStar_pos.trans hx'))]
          exact mul_lt_mul_of_pos_left hx' Real.pi_pos)
      have hden : 0 < Real.cosh (π * x) + √2 := by positivity [Real.cosh_pos (π * x)]
      have hy0 : 0 < lowerY x := Real.sqrt_pos.mpr (div_pos (by linarith) hden)
      have hy1 : lowerY x < 1 := by
        unfold lowerY; rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hden]; linarith [Real.sqrt_pos.mpr zero_lt_two]
      exact ⟨by linarith, hy1⟩
    have hy_c : ContinuousOn lowerY (Ioi xiStar) := by
      unfold lowerY
      exact Real.continuous_sqrt.continuousOn.comp
        (((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub continuous_const).continuousOn.div
          ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const).continuousOn
          fun _ _ => (add_pos (Real.cosh_pos _) (Real.sqrt_pos.mpr zero_lt_two)).ne')
        fun _ _ => mem_univ _
    have hmt_c : ContinuousOn (fun y : ℝ => lowerMt ε (Complex.I * (y : ℂ))) (Ioo (-1) 1) := by
      unfold lowerMt
      refine (continuousOn_const.mul (continuousOn_const.add ((continuousOn_const.mul
        Complex.continuous_ofReal.continuousOn).pow 2))).div
        ((continuousOn_const.add ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).pow 2)).add
          (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul Complex.continuous_ofReal.continuousOn))))
        fun y hy => by
          intro h
          rw [show (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (y : ℂ)) =
            ((1 - y ^ 2 + ε : ℝ) : ℂ) + Complex.I * ((ε * y : ℝ) : ℂ) by
            rw [mul_pow, Complex.I_sq]; push_cast; ring] at h
          have hre := congrArg Complex.re h
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hre
          nlinarith [hy.1, hy.2]
    have hF_im_eq : Set.EqOn F (fun x =>
        (lowerWeps ε (lowerY x) : ℝ) *
          (Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY x : ℂ))) : ℂ)) *
            (lowerMt ε (Complex.I * (lowerY x : ℂ)) / (‖lowerMt ε (Complex.I * (lowerY x : ℂ))‖ : ℂ)) ^ 2 *
            Complex.exp (-Complex.I * ((2 * π * c * cumulN x : ℝ) : ℂ))).im) (Ioi xiStar) := by
      intro x hx
      have hyx := hy_mem x hx
      have hmt_ne : lowerMt ε (Complex.I * (lowerY x : ℂ)) ≠ 0 := by
        unfold lowerMt
        have h1 : (1 + (ε : ℂ)) ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith
        have h2 : (1 : ℂ) + (Complex.I * (lowerY x : ℂ)) ^ 2 ≠ 0 := by
          rw [mul_pow, Complex.I_sq]
          intro h; have := congrArg Complex.re h
          rw [show (1 : ℂ) + -1 * (lowerY x : ℂ) ^ 2 = ((1 - lowerY x ^ 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_re, Complex.zero_re] at this
          nlinarith [hyx.1, hyx.2]
        have hden : (1 : ℂ) + (Complex.I * (lowerY x : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (lowerY x : ℂ)) ≠ 0 := by
          intro h
          rw [show (1 : ℂ) + (Complex.I * (lowerY x : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (lowerY x : ℂ)) =
            ((1 - lowerY x ^ 2 + ε : ℝ) : ℂ) + Complex.I * ((ε * lowerY x : ℝ) : ℂ) by
            rw [mul_pow, Complex.I_sq]; push_cast; ring] at h
          have := congrArg Complex.re h
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at this
          nlinarith [hyx.1, hyx.2]
        exact div_ne_zero (mul_ne_zero h1 h2) hden
      have hmt_pol : lowerMt ε (Complex.I * (lowerY x : ℂ)) / (‖lowerMt ε (Complex.I * (lowerY x : ℂ))‖ : ℂ) =
          Complex.exp (Complex.I * (Complex.arg (lowerMt ε (Complex.I * (lowerY x : ℂ))) : ℂ)) := by
        rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hmt_ne)),
          mul_comm _ (‖lowerMt ε (Complex.I * (lowerY x : ℂ))‖ : ℂ),
          mul_comm Complex.I (Complex.arg (lowerMt ε (Complex.I * (lowerY x : ℂ))) : ℂ)]
        exact (Complex.norm_mul_exp_arg_mul_I _).symm
      dsimp only
      rw [hmt_pol, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      have harg : Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (lowerY x : ℂ))) : ℂ) +
          (2 : ℕ) * (Complex.I * (Complex.arg (lowerMt ε (Complex.I * (lowerY x : ℂ))) : ℂ)) +
          -Complex.I * ((2 * π * c * cumulN x : ℝ) : ℂ) =
          ((lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY x) - 2 * π * c * cumulN x : ℝ) : ℂ) * Complex.I := by
        unfold lowerThetaEps; push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      dsimp [F]; ring
    refine ContinuousOn.congr ?_ hF_im_eq
    have hW_c : ContinuousOn (fun x => lowerWeps ε (lowerY x)) (Ioi xiStar) :=
      ((hmt_c.norm.pow 2).comp hy_c hy_mem)
    have hmt_unit_c : ContinuousOn (fun y : ℝ =>
        lowerMt ε (Complex.I * (y : ℂ)) / (‖lowerMt ε (Complex.I * (y : ℂ))‖ : ℂ)) (Ioo (-1) 1) :=
      hmt_c.div (Complex.continuous_ofReal.comp_continuousOn hmt_c.norm) fun y hy => by
        refine Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ?_)
        unfold lowerMt
        have h1 : (1 + (ε : ℂ)) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
        have h2 : (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 ≠ 0 := by
          rw [mul_pow, Complex.I_sq]
          intro h; have := congrArg Complex.re h
          rw [show (1 : ℂ) + -1 * (y : ℂ) ^ 2 = ((1 - y ^ 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_re, Complex.zero_re] at this
          nlinarith [hy.1, hy.2]
        have hden : (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (y : ℂ)) ≠ 0 := by
          intro h
          rw [show (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (y : ℂ)) =
            ((1 - y ^ 2 + ε : ℝ) : ℂ) + Complex.I * ((ε * y : ℝ) : ℂ) by
            rw [mul_pow, Complex.I_sq]; push_cast; ring] at h
          have := congrArg Complex.re h
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at this
          nlinarith [hy.1, hy.2]
        exact div_ne_zero (mul_ne_zero h1 h2) hden
    have hN_c : ContinuousOn (fun x => Complex.exp (-Complex.I * ((2 * π * c * cumulN x : ℝ) : ℂ))) (Ioi xiStar) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.comp
        ((continuousOn_const.mul (continuousOn_cumulN.mono Ioi_subset_Ici_self))) fun _ _ => mem_univ _
    exact hW_c.mul (Complex.continuous_im.comp_continuousOn
      ((((continuousOn_exp_I_arg_goutWA prob.w hA).comp hy_c hy_mem).mul
        ((hmt_unit_c.pow 2).comp hy_c hy_mem)).mul hN_c))
  have hV_cont : Continuous (prob.cardyV (c / 12)) := by
    have heq : prob.cardyV (c / 12) = fun t : ℝ => (cardyVC prob (c / 12) (t : ℂ)).re := by
      ext t; rw [cardyVC_ofReal, Complex.ofReal_re]
    rw [heq]
    exact Complex.continuous_re.comp ((cardyVC_entire prob (c / 12)).continuous.comp Complex.continuous_ofReal)
  let φ : ℝ → ℝ := fun τ => c * xT τ ^ 2 / 3
  let φ' : ℝ → ℝ := fun τ => 2 * c * xT τ / 3 * xD τ
  let mainτ : ℝ → ℝ := fun τ => g (φ τ) * prob.cardyV (c / 12) (φ τ) * F (xT τ) * φ' τ
  let remτ : ℝ → ℝ := fun τ => g (φ τ) * (cardyLeading prob c (xT τ) - prob.cardyV (c / 12) (φ τ)) * F (xT τ) * φ' τ
  have hmain_int : IntegrableOn mainτ (Ioi 0) := by
    refine hVx_int.mono' ?_ ?_
    · have hφ_c : Continuous φ := ((continuous_xT_local.pow 2).const_mul c).div_const 3
      have hφ'_c : Continuous φ' := by
        dsimp [φ']; unfold xD
        exact ((continuous_xT_local.const_mul (2 * c)).div_const 3).mul
          ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
            (continuous_const.mul ((Real.continuous_sqrt.comp (Real.continuous_cosh.comp
              (continuous_const.mul continuous_id))).mul
              (Real.continuous_sqrt.comp (continuous_const.add (Real.continuous_cosh.comp
                (continuous_const.mul continuous_id))))))
            fun τ => by positivity [Real.cosh_pos (π * τ)])
      exact (((((hg.cont.comp_continuous hφ_c fun _ => show 0 ≤ φ _ by dsimp [φ]; positivity).mul
        (hV_cont.comp hφ_c)).continuousOn.mono (subset_univ _)).mul
        (hF_cont.comp continuous_xT_local.continuousOn fun τ hτ => xT_gt_xiStar (mem_Ioi.mp hτ))).mul
        hφ'_c.continuousOn).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ_pos : 0 < τ := mem_Ioi.mp hτ
      have hV_nn : 0 ≤ prob.cardyV (c / 12) (φ τ) := prob.cardyV_nonneg ha_le (by dsimp [φ]; positivity)
      have hφ'_nn : 0 ≤ φ' τ := by dsimp [φ']; positivity [xT_pos τ, xD_pos τ hτ_pos]
      dsimp only [mainτ]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hV_nn, abs_of_nonneg hφ'_nn]
      calc |g (φ τ)| * prob.cardyV (c / 12) (φ τ) * |F (xT τ)| * φ' τ
          ≤ |g (φ τ)| * prob.cardyV (c / 12) (φ τ) * 1 * φ' τ := by
            gcongr; exact hF_bd _ (xT_gt_xiStar hτ_pos)
        _ = |g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ := by ring
  have hrem_pt : ∀ τ ∈ Ioi (0 : ℝ),
      ‖remτ τ‖ ≤ (2 * CV / c) * (|g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ) := by
    intro τ hτ
    have hτ_pos : 0 < τ := mem_Ioi.mp hτ
    have hx_gt : xiStar < xT τ := xT_gt_xiStar hτ_pos
    have hV_err := hV_lead hcm hx_gt.le
    have hCV_half : CV / c ≤ 1 / 2 := by rw [div_le_iff₀ hc0]; linarith
    have hlead_pos : 0 < cardyLeading prob c (xT τ) := cardyLeading_pos prob hc0 (xT_pos τ)
    have hlead_le : cardyLeading prob c (xT τ) ≤ 2 * prob.cardyV (c / 12) (φ τ) := by
      have h1 := (abs_le.mp (hV_err.trans hCV_half)).1
      have h2 : 1 / 2 ≤ prob.cardyV (c / 12) (φ τ) / cardyLeading prob c (xT τ) := by linarith
      linarith [(le_div_iff₀ hlead_pos).mp h2]
    have hdiff_le : |cardyLeading prob c (xT τ) - prob.cardyV (c / 12) (φ τ)| ≤
        (2 * CV / c) * prob.cardyV (c / 12) (φ τ) := by
      have hid : cardyLeading prob c (xT τ) - prob.cardyV (c / 12) (φ τ) =
          -(cardyLeading prob c (xT τ) * (prob.cardyV (c / 12) (φ τ) / cardyLeading prob c (xT τ) - 1)) := by
        field_simp [hlead_pos.ne']; ring
      rw [hid, abs_neg, abs_mul, abs_of_pos hlead_pos]
      have hV_nn : 0 ≤ prob.cardyV (c / 12) (φ τ) :=
        prob.cardyV_nonneg ha_le (by dsimp [φ]; positivity)
      calc cardyLeading prob c (xT τ) * |prob.cardyV (c / 12) (φ τ) / cardyLeading prob c (xT τ) - 1|
          ≤ (2 * prob.cardyV (c / 12) (φ τ)) * (CV / c) := by gcongr
        _ = (2 * CV / c) * prob.cardyV (c / 12) (φ τ) := by ring
    have hφ'_nn : 0 ≤ φ' τ := by dsimp [φ']; positivity [xT_pos τ, xD_pos τ hτ_pos]
    have hV_nn : 0 ≤ prob.cardyV (c / 12) (φ τ) :=
      prob.cardyV_nonneg ha_le (by dsimp [φ]; positivity)
    rw [Real.norm_eq_abs]; dsimp only [remτ]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hφ'_nn]
    calc |g (φ τ)| * |cardyLeading prob c (xT τ) - prob.cardyV (c / 12) (φ τ)| * |F (xT τ)| * φ' τ
        ≤ |g (φ τ)| * ((2 * CV / c) * prob.cardyV (c / 12) (φ τ)) * 1 * φ' τ := by
          gcongr; exact hF_bd _ hx_gt
      _ = (2 * CV / c) * (|g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ) := by ring
  have hrem_int : IntegrableOn remτ (Ioi 0) := by
    refine (hVx_int.const_mul (2 * CV / c)).mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi hrem_pt)
    have hφ_c : Continuous φ := ((continuous_xT_local.pow 2).const_mul c).div_const 3
    have hφ'_c : Continuous φ' := by
      dsimp [φ']; unfold xD
      exact ((continuous_xT_local.const_mul (2 * c)).div_const 3).mul
        ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
          (continuous_const.mul ((Real.continuous_sqrt.comp (Real.continuous_cosh.comp
            (continuous_const.mul continuous_id))).mul
            (Real.continuous_sqrt.comp (continuous_const.add (Real.continuous_cosh.comp
              (continuous_const.mul continuous_id))))))
          fun τ => by positivity [Real.cosh_pos (π * τ)])
    have hq_c : Continuous (nullAmp prob) := by
      have : nullAmp prob = fun x => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) :=
        funext (nullAmp_eq_prod prob)
      rw [this]; fun_prop
    have harg_c : Continuous fun τ : ℝ => c * (2 * π * xT τ / 3) :=
      continuous_const.mul ((continuous_const.mul continuous_xT_local).div_const 3)
    have hlead_c : ContinuousOn (fun τ => cardyLeading prob c (xT τ)) (Ioi 0) := by
      unfold cardyLeading Bessel.besselAs
      refine (((continuousOn_const.mul continuous_xT_local.continuousOn).pow _).mul ?_).mul
        (hq_c.comp continuous_xT_local).continuousOn
      exact (Real.continuous_exp.comp harg_c).continuousOn.div
        (Real.continuous_sqrt.comp (continuous_const.mul harg_c)).continuousOn fun τ _ => by
          have := xT_pos τ; positivity [Real.pi_pos]
    exact (((((hg.cont.comp_continuous hφ_c fun _ => show 0 ≤ φ _ by dsimp [φ]; positivity).continuousOn.mul
      (hlead_c.sub (hV_cont.comp hφ_c).continuousOn)).mul
      (hF_cont.comp continuous_xT_local.continuousOn fun τ hτ => xT_gt_xiStar (mem_Ioi.mp hτ))).mul
      hφ'_c.continuousOn)).aestronglyMeasurable measurableSet_Ioi
  have hcov_main : ∫ τ in Ioi (0 : ℝ), mainτ τ =
      ∫ t in Ioi (c * xiStar ^ 2 / 3), g t * prob.cardyV (c / 12) t * F (√(3 * t / c)) := by
    have hφ_deriv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' τ) (Ioi 0) τ := fun τ _ =>
      ((((hasDerivAt_xT τ).pow 2).const_mul c).div_const 3).congr_deriv (by dsimp [φ']; ring) |>.hasDerivWithinAt
    have hφ_inj : InjOn φ (Ioi 0) := by
      intro a ha b hb hab
      have hsq : xT a ^ 2 = xT b ^ 2 := by dsimp [φ] at hab; nlinarith [hc0]
      have hx_eq : xT a = xT b := by nlinarith [xT_pos a, xT_pos b, hsq]
      exact xT_strictMonoOn_Ici.injOn (mem_Ioi.mp ha).le (mem_Ioi.mp hb).le hx_eq
    have hφ_im : φ '' Ioi (0 : ℝ) = Ioi (c * xiStar ^ 2 / 3) := by
      ext t
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        have hxgt := xT_gt_xiStar (mem_Ioi.mp hτ)
        show c * xiStar ^ 2 / 3 < c * xT τ ^ 2 / 3
        have := xiStar_pos; gcongr
      · intro ht
        have ht_gt : c * xiStar ^ 2 / 3 < t := mem_Ioi.mp ht
        set x : ℝ := √(3 * t / c)
        have hx_gt : xiStar < x := by
          dsimp [x]; rw [Real.lt_sqrt xiStar_pos.le, lt_div_iff₀ hc0]; linarith
        have hsh_gt : 1 < Real.sinh (π * x) ^ 2 := by
          have h1 : 1 < Real.sinh (π * x) := by
            have hsh_xi : Real.sinh (π * xiStar) = 1 := by
              unfold xiStar; rw [mul_div_cancel₀ _ Real.pi_pos.ne', Real.sinh_arsinh]
            rw [← hsh_xi]
            exact Real.sinh_strictMono (mul_lt_mul_of_pos_left hx_gt Real.pi_pos)
          nlinarith
        let τ : ℝ := Real.arcosh (Real.sinh (π * x) ^ 2) / π
        have hτ_pos : 0 < τ := by
          refine div_pos ?_ Real.pi_pos
          have hnn : 0 ≤ Real.arcosh (Real.sinh (π * x) ^ 2) := Real.arcosh_nonneg hsh_gt.le
          rcases hnn.eq_or_lt with h0 | hp
          · exfalso
            have hc1' := Real.cosh_arcosh hsh_gt.le
            rw [← h0, Real.cosh_zero] at hc1'; linarith
          · exact hp
        refine ⟨τ, mem_Ioi.mpr hτ_pos, ?_⟩
        have hxT_eq : xT τ = x := by
          unfold xT; dsimp [τ]
          rw [mul_div_cancel₀ _ Real.pi_pos.ne', Real.cosh_arcosh hsh_gt.le,
            Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (mul_pos Real.pi_pos (xiStar_pos.trans hx_gt)).le),
            Real.arsinh_sinh, mul_div_cancel_left₀ _ Real.pi_pos.ne']
        dsimp [φ]
        rw [hxT_eq]; dsimp [x]
        rw [Real.sq_sqrt (by positivity [lt_trans (by positivity [xiStar_pos]) ht_gt])]
        field_simp [hc0.ne']
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := φ) (f' := φ') (g := fun t => g t * prob.cardyV (c / 12) t * F (√(3 * t / c)))
      measurableSet_Ioi hφ_deriv hφ_inj
    rw [hφ_im] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    have hφ'_pos : 0 < φ' τ := by dsimp [φ']; positivity [xT_pos τ, xD_pos τ (mem_Ioi.mp hτ)]
    have hx_eq : √(3 * φ τ / c) = xT τ := by
      dsimp [φ]
      rw [show 3 * (c * xT τ ^ 2 / 3) / c = xT τ ^ 2 by field_simp [hc0.ne'],
        Real.sqrt_sq (xT_pos τ).le]
    dsimp [mainτ]
    rw [abs_of_pos hφ'_pos, hx_eq]; ring
  refine ⟨∫ τ in Ioi (0 : ℝ), remτ τ, ?_, ?_⟩
  · calc |∫ τ in Ioi (0 : ℝ), remτ τ|
        = ‖∫ τ in Ioi (0 : ℝ), remτ τ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ τ in Ioi (0 : ℝ), ‖remτ τ‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ τ in Ioi (0 : ℝ), (2 * CV / c) * (|g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ) :=
          setIntegral_mono_on hrem_int.norm (hVx_int.const_mul _) measurableSet_Ioi hrem_pt
      _ = (2 * CV / c) * ∫ τ in Ioi (0 : ℝ), |g (φ τ)| * prob.cardyV (c / 12) (φ τ) * φ' τ :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (2 * CV / c) * prob.cardyNorm (c / 12) g := by gcongr
      _ = 2 * CV * prob.cardyNorm (c / 12) g / c := by ring
  · have hpt : Set.EqOn (fun τ : ℝ => (gwDualPsi prob c ε 0 g (-((τ : ℂ) * Complex.I))).re)
        (fun τ : ℝ => -gwDualPref prob c * (mainτ τ + remτ τ)) (Ioi 0) := by
      intro τ hτ
      dsimp only
      rw [gwDualPsi_left_re_eq prob hc0 hg (mem_Ioi.mp hτ)]
      dsimp [mainτ, remτ, F, φ, φ']; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, MeasureTheory.integral_const_mul,
      integral_add hmain_int hrem_int, hcov_main]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    dsimp only [F]; ring

/-! ### 5. Right-edge reduction (`s = 1 - i τ`) via `goutWA_coupling`, `generalWeight_edge_hankel_leading`, and Fubini -/

private lemma gwDualRightCore_def_eq (prob : FixedWeightProblem) {c ε τ : ℝ} (hτ : 0 < τ)
    (g : ℝ → ℝ) :
    gwDualPsi prob c ε 0 g (1 - (τ : ℂ) * Complex.I) =
      (((π / (4 * √2 * xiStar ^ (prob.w - 1) * √xiStar * nullAmp prob xiStar) *
          nullAmp prob (xT τ) * √(edgeF' (vT τ)) * vD τ : ℝ) : ℂ) *
        lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2 *
        Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
          (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ))) *
        (((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) *
          (-Complex.I * ((vT τ : ℂ) + Complex.I / 2)) ^ (prob.w - 1)) *
        hankelContinuationW prob.w c g ((vT τ : ℂ) + Complex.I / 2) *
        Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2))) := by
  have hA := jetAmplitude_nullAmp prob
  let y : ℝ := Real.tanh (π * τ / 4)
  have hy_mem : y ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [y]; rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr (by positivity [Real.pi_pos])) (Real.cosh_pos _),
      Real.tanh_lt_one _⟩
  let z : ℂ := starRingEnd ℂ (wPt y)
  have hz_eq : sTan (1 - (τ : ℂ) * Complex.I) = z := by
    rw [show (1 - (τ : ℂ) * Complex.I) = starRingEnd ℂ (1 + (τ : ℂ) * Complex.I) by
      rw [map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring,
      sTan_conj, sTan_one_add_eq_wPt]
  have hwz : wPt y * z = 1 := wPt_mul_conj y
  have hz_ne : z ≠ 0 := right_ne_zero_of_mul_eq_one hwz
  have hzw : z * wPt y = 1 := by rw [mul_comm]; exact hwz
  have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy_mem.1, hy_mem.2]
  have h1y2_pos : 0 < 1 + y ^ 2 := by positivity
  have h1z2_eq : (1 : ℂ) + z ^ 2 = z * ((2 * (1 - y ^ 2) / (1 + y ^ 2) : ℝ) : ℂ) := by
    have hsum : wPt y + z = ((2 * (1 - y ^ 2) / (1 + y ^ 2) : ℝ) : ℂ) := by
      dsimp [z]; rw [Complex.add_conj, re_wPt]; push_cast; ring
    calc (1 : ℂ) + z ^ 2 = z * (wPt y + z) := by rw [mul_add, hzw, ← sq]
      _ = z * ((2 * (1 - y ^ 2) / (1 + y ^ 2) : ℝ) : ℂ) := by rw [hsum]
  have h1z2_ne : (1 : ℂ) + z ^ 2 ≠ 0 := by
    rw [h1z2_eq]; exact mul_ne_zero hz_ne (Complex.ofReal_ne_zero.mpr (by positivity))
  have hm0 : lowerMt 0 z = 1 := by unfold lowerMt; simp [h1z2_ne]
  have hm_eq : lowerMt ε z = lowerMt ε (Complex.I * (y : ℂ)) := by
    dsimp [z]; rw [conj_wPt]; exact lowerMt_sigma ε (slit_mem_diff hy_mem).1
  have hGout_id : GoutWA prob.w (nullAmp prob) z * wPt y * ((2 * y ^ 2 / (1 + y ^ 2) : ℝ) : ℂ) =
      GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ)) * KedgeW prob.w y :=
    (goutWA_coupling prob.w hA hy_mem).symm
  have hzG : z * GoutWA prob.w (nullAmp prob) z * (((π / 4 : ℝ) : ℂ) * (1 + z ^ 2)) =
      ((π / 4 * (1 - y ^ 2) / y ^ 2 : ℝ) : ℂ) * z ^ 3 *
        GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ)) * KedgeW prob.w y := by
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_mem.1.ne'
    have h2y_ne : ((2 * y ^ 2 / (1 + y ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity [hy_mem.1])
    have h1y2c : (1 : ℂ) + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1y2_pos.ne'
    calc z * GoutWA prob.w (nullAmp prob) z * (((π / 4 : ℝ) : ℂ) * (1 + z ^ 2))
        = (z * GoutWA prob.w (nullAmp prob) z * (((π / 4 : ℝ) : ℂ) * (1 + z ^ 2))) * (wPt y * z) := by
          rw [hwz, mul_one]
      _ = (GoutWA prob.w (nullAmp prob) z * wPt y * ((2 * y ^ 2 / (1 + y ^ 2) : ℝ) : ℂ)) * z ^ 3 *
            (((π / 4 : ℝ) : ℂ) * ((2 * (1 - y ^ 2) / (1 + y ^ 2) : ℝ) : ℂ)) /
            ((2 * y ^ 2 / (1 + y ^ 2) : ℝ) : ℂ) := by rw [h1z2_eq]; field_simp [h2y_ne]
      _ = (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ)) * KedgeW prob.w y) * z ^ 3 *
            (((π / 4 : ℝ) : ℂ) * ((2 * (1 - y ^ 2) / (1 + y ^ 2) : ℝ) : ℂ)) /
            ((2 * y ^ 2 / (1 + y ^ 2) : ℝ) : ℂ) := by rw [hGout_id]
      _ = ((π / 4 * (1 - y ^ 2) / y ^ 2 : ℝ) : ℂ) * z ^ 3 *
            GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ)) * KedgeW prob.w y := by
          push_cast; field_simp [hy0, h1y2c]
  have hx_eq : xOf y = xT τ := xOf_tanh τ
  have hv_eq : vOf y = vT τ := vOf_tanh hτ.le
  have hF'_eq : edgeF' (vT τ) = 2 * y / (1 + y ^ 2) := edgeF'_vT_eq hτ
  have hKedge_eq : z ^ 3 * Kedge y =
      (((y ^ 3 / √(xT τ * edgeF' (vT τ)) : ℝ)) : ℂ) * ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) := by
    unfold Kedge
    rw [hx_eq, hv_eq, ← hF'_eq]
    have hden_pos : 0 < xT τ * edgeF' (vT τ) := mul_pos (xT_pos τ) (edgeF'_pos (vT_pos hτ))
    have hcp : (((vT τ : ℂ) + Complex.I / 2) / ((xT τ * edgeF' (vT τ) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) / ((√(xT τ * edgeF' (vT τ)) : ℝ) : ℂ) := by
      have ha_ne : (vT τ : ℂ) + Complex.I / 2 ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
      have hr_ne : ((xT τ * edgeF' (vT τ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
      have harg_div : (((vT τ : ℂ) + Complex.I / 2) / ((xT τ * edgeF' (vT τ) : ℝ) : ℂ)).arg =
          ((vT τ : ℂ) + Complex.I / 2).arg := by
        rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv,
          Complex.arg_real_mul _ (inv_pos.mpr hden_pos)]
      have hlog : Complex.log (((vT τ : ℂ) + Complex.I / 2) / ((xT τ * edgeF' (vT τ) : ℝ) : ℂ)) =
          Complex.log ((vT τ : ℂ) + Complex.I / 2) - ((Real.log (xT τ * edgeF' (vT τ)) : ℝ) : ℂ) := by
        apply Complex.ext
        · rw [Complex.log_re, Complex.sub_re, Complex.log_re, Complex.ofReal_re, norm_div,
            Complex.norm_real, Real.norm_of_nonneg hden_pos.le,
            Real.log_div (norm_ne_zero_iff.mpr ha_ne) hden_pos.ne']
        · rw [Complex.log_im, Complex.sub_im, Complex.log_im, Complex.ofReal_im, sub_zero, harg_div]
      rw [Complex.cpow_def_of_ne_zero (div_ne_zero ha_ne hr_ne), Complex.cpow_def_of_ne_zero ha_ne,
        hlog, sub_mul, Complex.exp_sub]
      congr 1
      rw [show ((Real.log (xT τ * edgeF' (vT τ)) : ℝ) : ℂ) * (1 / 2 : ℂ) =
          ((Real.log (xT τ * edgeF' (vT τ)) * (1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hden_pos, ← Real.sqrt_eq_rpow]
    rw [hcp]
    calc z ^ 3 * (((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) /
            ((√(xT τ * edgeF' (vT τ)) : ℝ) : ℂ) * (y : ℂ) ^ 3 * (wPt y) ^ 3)
        = (z * wPt y) ^ 3 * (((y : ℂ) ^ 3 / ((√(xT τ * edgeF' (vT τ)) : ℝ) : ℂ)) *
            ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ)) := by ring
      _ = (((y ^ 3 / √(xT τ * edgeF' (vT τ)) : ℝ)) : ℂ) * ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) := by
          rw [hzw, one_pow, one_mul]; push_cast; rfl
  have hslit_eq : slitVal y = (-Complex.I * ((vT τ : ℂ) + Complex.I / 2)) / (xT τ : ℂ) := by
    rw [slitVal_eq hy_mem, hx_eq, hv_eq]
    congr 1
    linear_combination Complex.I_sq / 2
  have hGout_pol : GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ)) =
      ((WslitWA prob.w (nullAmp prob) y : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ)) := by
    rw [← goutWA_modulus prob.w prob.hw hA hy_mem,
      mul_comm Complex.I (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ)]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  have hjac := wslitWA_xD_identity prob.w prob.hw hA hτ
  have hsq_xf : √(xT τ * edgeF' (vT τ)) = √(xT τ) * √(edgeF' (vT τ)) :=
    Real.sqrt_mul (xT_pos τ).le _
  have hr_id : (π / 4 * (1 - y ^ 2) / y ^ 2) * WslitWA prob.w (nullAmp prob) y *
      (y ^ 3 / √(xT τ * edgeF' (vT τ))) / (xT τ) ^ (prob.w - 1) =
      π / (4 * √2 * xiStar ^ (prob.w - 1) * √xiStar * nullAmp prob xiStar) *
        nullAmp prob (xT τ) * √(edgeF' (vT τ)) * vD τ := by
    have hy0 : y ≠ 0 := hy_mem.1.ne'
    have hsqF0 : √(edgeF' (vT τ)) ≠ 0 := (Real.sqrt_pos.mpr (edgeF'_pos (vT_pos hτ))).ne'
    have hsqx0 : √(xT τ) ≠ 0 := (Real.sqrt_pos.mpr (xT_pos τ)).ne'
    have hxp0 : (xT τ) ^ (prob.w - 1) ≠ 0 := (pow_pos (xT_pos τ) _).ne'
    calc (π / 4 * (1 - y ^ 2) / y ^ 2) * WslitWA prob.w (nullAmp prob) y *
          (y ^ 3 / √(xT τ * edgeF' (vT τ))) / (xT τ) ^ (prob.w - 1)
        = (y * WslitWA prob.w (nullAmp prob) y * (1 - y ^ 2) * (π / 4)) /
            ((xT τ) ^ (prob.w - 1) * √(xT τ) * √(edgeF' (vT τ))) := by
          rw [hsq_xf]; field_simp
      _ = ((π / (4 * √2 * xiStar ^ (prob.w - 1) * √xiStar * nullAmp prob xiStar)) *
            (xT τ) ^ (prob.w - 1) * √(xT τ) * nullAmp prob (xT τ) * (edgeF' (vT τ) * vD τ)) /
            ((xT τ) ^ (prob.w - 1) * √(xT τ) * √(edgeF' (vT τ))) := by
          rw [hjac, xD_eq_edgeF'_mul_vD]
      _ = _ := by
          field_simp; rw [Real.sq_sqrt (edgeF'_pos (vT_pos hτ)).le]; ring
  set E_arg : ℂ := Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ))
  have hcast : ((π / 4 * (1 - y ^ 2) / y ^ 2 : ℝ) : ℂ) *
      (((WslitWA prob.w (nullAmp prob) y : ℝ) : ℂ) * E_arg) *
      ((((y ^ 3 / √(xT τ * edgeF' (vT τ)) : ℝ)) : ℂ) * ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ)) *
      ((-Complex.I * ((vT τ : ℂ) + Complex.I / 2)) ^ (prob.w - 1) / (xT τ : ℂ) ^ (prob.w - 1)) =
      (((π / (4 * √2 * xiStar ^ (prob.w - 1) * √xiStar * nullAmp prob xiStar) *
        nullAmp prob (xT τ) * √(edgeF' (vT τ)) * vD τ : ℝ) : ℂ) * E_arg) *
        (((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) *
          (-Complex.I * ((vT τ : ℂ) + Complex.I / 2)) ^ (prob.w - 1)) := by
    have hxp_ne : ((xT τ : ℂ) ^ (prob.w - 1)) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (xT_pos τ).ne')
    have hreal_c : (((π / 4 * (1 - y ^ 2) / y ^ 2 : ℝ) : ℂ) * ((WslitWA prob.w (nullAmp prob) y : ℝ) : ℂ) *
        ((y ^ 3 / √(xT τ * edgeF' (vT τ)) : ℝ) : ℂ) / ((xT τ : ℂ) ^ (prob.w - 1))) =
        ((π / (4 * √2 * xiStar ^ (prob.w - 1) * √xiStar * nullAmp prob xiStar) *
          nullAmp prob (xT τ) * √(edgeF' (vT τ)) * vD τ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, hr_id]
    calc _ = (((π / 4 * (1 - y ^ 2) / y ^ 2 : ℝ) : ℂ) * ((WslitWA prob.w (nullAmp prob) y : ℝ) : ℂ) *
            ((y ^ 3 / √(xT τ * edgeF' (vT τ)) : ℝ) : ℂ) / ((xT τ : ℂ) ^ (prob.w - 1))) * E_arg *
            (((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) *
              (-Complex.I * ((vT τ : ℂ) + Complex.I / 2)) ^ (prob.w - 1)) := by
          field_simp [hxp_ne]
      _ = _ := by rw [hreal_c]
  unfold gwDualPsi
  dsimp only
  rw [hz_eq, hm0, one_pow, mul_one, dualBStrip_one_add_imag_neg hτ,
    dualPhi0Strip_one_add_imag_neg hτ, hm_eq]
  calc z * hankelContinuationW prob.w c g ((vT τ : ℂ) + Complex.I / 2) *
        Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2))) *
        GoutWA prob.w (nullAmp prob) z * lowerMt ε (Complex.I * (y : ℂ)) ^ 2 *
        (((π / 4 : ℝ) : ℂ) * (1 + z ^ 2))
      = (z * GoutWA prob.w (nullAmp prob) z * (((π / 4 : ℝ) : ℂ) * (1 + z ^ 2))) *
          lowerMt ε (Complex.I * (y : ℂ)) ^ 2 *
          hankelContinuationW prob.w c g ((vT τ : ℂ) + Complex.I / 2) *
          Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2))) := by ring
    _ = (((π / 4 * (1 - y ^ 2) / y ^ 2 : ℝ) : ℂ) *
            GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ)) *
            (z ^ 3 * Kedge y) * (slitVal y) ^ (prob.w - 1)) *
          lowerMt ε (Complex.I * (y : ℂ)) ^ 2 *
          hankelContinuationW prob.w c g ((vT τ : ℂ) + Complex.I / 2) *
          Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2))) := by
          rw [hzG]; unfold KedgeW; ring
    _ = _ := by
          rw [hKedge_eq, hGout_pol, hslit_eq, div_pow]
          change (((π / 4 * (1 - y ^ 2) / y ^ 2 : ℝ) : ℂ) *
            (((WslitWA prob.w (nullAmp prob) y : ℝ) : ℂ) * E_arg) *
            ((((y ^ 3 / √(xT τ * edgeF' (vT τ)) : ℝ)) : ℂ) * ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ)) *
            ((-Complex.I * ((vT τ : ℂ) + Complex.I / 2)) ^ (prob.w - 1) / (xT τ : ℂ) ^ (prob.w - 1))) * _ * _ * _ = _
          rw [hcast]; dsimp [E_arg, y]; ring

private def gwDualRightCore (prob : FixedWeightProblem) (ε τ : ℝ) : ℂ :=
  (((π / (4 * √2 * xiStar ^ (prob.w - 1) * √xiStar * nullAmp prob xiStar) *
      nullAmp prob (xT τ) * √(edgeF' (vT τ)) * vD τ : ℝ) : ℂ) *
    lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2 *
    Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob)
      (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ)))

private def gwDualRightBpow (prob : FixedWeightProblem) (τ : ℝ) : ℂ :=
  ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) *
    (-Complex.I * ((vT τ : ℂ) + Complex.I / 2)) ^ (prob.w - 1)

private def gwDualRightFub (prob : FixedWeightProblem) (c ε : ℝ) (g : ℝ → ℝ) (τ x' : ℝ) : ℂ :=
  ((gwDualPref prob c * -(√(2 * c / 3)) : ℝ) : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4) *
    ((g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) * (2 * c * x' / 3) : ℝ) : ℂ) *
    (gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ))

private lemma gwDualRightFub_eq (prob : FixedWeightProblem) {c ε : ℝ} (hc0 : 0 < c)
    (g : ℝ → ℝ) {τ x' : ℝ} (hτ : 0 < τ) (hx' : xiStar / 2 < x') :
    gwDualRightFub prob c ε g τ x' =
      gwDualRightCore prob ε τ * gwDualRightBpow prob τ *
        (edgeLeadingPref prob.w (vT τ) *
          (((g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) / nullAmp prob x' : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((4 * π / 3 * c * vT τ * x' : ℝ) : ℂ)) *
            ((2 * c * x' / 3 : ℝ) : ℂ))) *
        Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2))) := by
  have hA := jetAmplitude_nullAmp prob
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  obtain ⟨lo, hlo, hAlo⟩ := hA.lower
  have hAxi : 0 < nullAmp prob xiStar := lt_of_lt_of_le hlo (hAlo xiStar le_rfl)
  have hqx'_ne : (nullAmp prob x' : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hq0_pos (hq_bds hx'.le).1).ne'
  have hb_ne : (vT τ : ℂ) + Complex.I / 2 ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
  have hcp_ne : ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hb_ne)
  let C_core : ℝ := π / (4 * √2 * xiStar ^ (prob.w - 1) * √xiStar * nullAmp prob xiStar)
  have hcancel : gwDualRightBpow prob τ * edgeLeadingPref prob.w (vT τ) =
      (-((√2 * π / (2 : ℝ) ^ (prob.w - 1) : ℝ) : ℂ)) * Complex.exp (Complex.I * (π : ℂ) / 4) := by
    unfold gwDualRightBpow edgeLeadingPref
    have hpow_c : (-Complex.I * ((vT τ : ℂ) + Complex.I / 2)) ^ (prob.w - 1) *
        (Complex.I / (2 * ((vT τ : ℂ) + Complex.I / 2))) ^ (prob.w - 1) =
        ((1 / (2 : ℝ) ^ (prob.w - 1) : ℝ) : ℂ) := by
      rw [← mul_pow]
      have hbase : (-Complex.I * ((vT τ : ℂ) + Complex.I / 2)) *
          (Complex.I / (2 * ((vT τ : ℂ) + Complex.I / 2))) = (1 / 2 : ℂ) := by
        have h2ne : (2 : ℂ) * ((vT τ : ℂ) + Complex.I / 2) ≠ 0 := mul_ne_zero two_ne_zero hb_ne
        rw [mul_div_assoc', div_eq_iff h2ne]
        linear_combination -((vT τ : ℂ) + Complex.I / 2) * Complex.I_sq
      rw [hbase, div_pow, one_pow]; push_cast; rfl
    calc ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) * (-Complex.I * ((vT τ : ℂ) + Complex.I / 2)) ^ (prob.w - 1) *
          (-(√2 * (π : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4)) /
            ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) *
            (Complex.I / (2 * ((vT τ : ℂ) + Complex.I / 2))) ^ (prob.w - 1))
        = (((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) / ((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ)) *
            ((-Complex.I * ((vT τ : ℂ) + Complex.I / 2)) ^ (prob.w - 1) *
              (Complex.I / (2 * ((vT τ : ℂ) + Complex.I / 2))) ^ (prob.w - 1)) *
            (-(√2 * (π : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4))) := by ring
      _ = 1 * ((1 / (2 : ℝ) ^ (prob.w - 1) : ℝ) : ℂ) *
            (-(√2 * (π : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4))) := by
          rw [div_self hcp_ne, hpow_c]
      _ = _ := by push_cast; ring
  have hpref : (((gwDualPref prob c * -(√(2 * c / 3)) : ℝ) : ℂ)) =
      ((C_core : ℂ)) * (-((√2 * π / (2 : ℝ) ^ (prob.w - 1) : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]
    congr 1
    unfold gwDualPref; dsimp [C_core]
    have hsq23 : √(2 * c / 3) = √2 * √c / √3 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
    rw [hsq23, mul_pow]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
      (Real.sqrt_pos.mpr hc0).ne', (Real.sqrt_pos.mpr xiStar_pos).ne',
      hAxi.ne', (pow_pos xiStar_pos (prob.w - 1)).ne']
  have hexp_split : Complex.exp (-Complex.I * ((4 * π / 3 * c * vT τ * x' : ℝ) : ℂ)) *
      Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2))) =
      Complex.exp (Complex.I * ((c * (4 * π / 3 * (xT τ - x') * vT τ - 2 * π * cumulN (xT τ)) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    have hx_gt : xiStar ≤ xT τ := (xT_gt_xiStar hτ).le
    have hv_tip : vTip (xT τ) = vT τ := vTip_xT hτ.le
    have hb_eq : bTip (xT τ) = (vT τ : ℂ) + Complex.I / 2 := by unfold bTip; rw [hv_tip]
    have hre0 : (edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2)).re = 0 := edgePhi0Blaschke_re_edge (vT τ)
    have hbl_eq : edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2) =
        Complex.I * ((edgePhi0Blaschke (bTip (xT τ))).im : ℂ) := by
      apply Complex.ext <;> simp [hre0, hb_eq]
    have hpl := phaseLock_identity hx_gt
    rw [hv_tip] at hpl
    have him_eq : (edgePhi0Blaschke (bTip (xT τ))).im = 2 * π * cumulN (xT τ) - 4 * π / 3 * xT τ * vT τ := by
      linarith
    rw [hbl_eq, him_eq]; push_cast; ring
  unfold gwDualRightFub
  rw [gwKedgeEpsIntegrand_vT prob.w (nullAmp prob) hτ.le, hpref, ← hexp_split]
  set E1 := lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2
  set E2 := Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ))
  set E3 := Complex.exp (-Complex.I * ((4 * π / 3 * c * vT τ * x' : ℝ) : ℂ))
  set E4 := Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2)))
  have h1 : (C_core : ℂ) * -((√2 * π / (2 : ℝ) ^ (prob.w - 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4) *
        ((g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) * (2 * c * x' / 3) : ℝ) : ℂ) *
        (E1 * E2 * ((nullAmp prob (xT τ) / nullAmp prob x' * √(edgeF' (vT τ)) : ℝ) : ℂ) * (E3 * E4) * (vD τ : ℂ)) =
      gwDualRightCore prob ε τ * (-((√2 * π / (2 : ℝ) ^ (prob.w - 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4)) *
        (((g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) / nullAmp prob x' : ℝ) : ℂ) *
          E3 * ((2 * c * x' / 3 : ℝ) : ℂ)) * E4 := by
    have hcore_eq : gwDualRightCore prob ε τ =
        (C_core : ℂ) * (nullAmp prob (xT τ) : ℂ) * (√(edgeF' (vT τ)) : ℂ) * (vD τ : ℂ) * E1 * E2 := by
      unfold gwDualRightCore; dsimp only [C_core, E1, E2]; push_cast; ring
    have hr1 : ((g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) * (2 * c * x' / 3) : ℝ) : ℂ) *
        ((nullAmp prob (xT τ) / nullAmp prob x' * √(edgeF' (vT τ)) : ℝ) : ℂ) =
        ((g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) / nullAmp prob x' : ℝ) : ℂ) *
        ((2 * c * x' / 3 : ℝ) : ℂ) * (nullAmp prob (xT τ) : ℂ) * (√(edgeF' (vT τ)) : ℂ) := by
      push_cast; field_simp [hqx'_ne]
    rw [hcore_eq]
    linear_combination -((√2 * π / (2 : ℝ) ^ (prob.w - 1) : ℝ) : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4) *
      E1 * E2 * E3 * E4 * (vD τ : ℂ) * (C_core : ℂ) * hr1
  rw [h1, ← hcancel]; ring

private lemma gwDualRightFub_integrable (prob : FixedWeightProblem) {c ε : ℝ}
    (hc1 : 1 ≤ c) (hcS : 24 * prob.totalShift ≤ c) (hε : ε ∈ Ioo (0 : ℝ) (1 / 2))
    {g : ℝ → ℝ} (hg : TestClass prob (c / 12) g) :
    Integrable (Function.uncurry (gwDualRightFub prob c ε g))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (xiStar / 2)))) := by
  have hc0 : 0 < c := by linarith
  have ha_le : prob.totalShift ≤ c / 12 := by linarith [prob.totalShift_nonneg]
  have hA := jetAmplitude_nullAmp prob
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
  obtain ⟨hW_int, _⟩ := lowerWeps_tanh_Ioi_bound hε
  have hC₀ : 0 < gwDualPref prob c := gwDualPref_pos prob hc0
  have hV_cont : Continuous (prob.cardyV (c / 12)) := by
    have heq : prob.cardyV (c / 12) = fun t : ℝ => (cardyVC prob (c / 12) (t : ℂ)).re := by
      ext t; rw [cardyVC_ofReal, Complex.ofReal_re]
    rw [heq]
    exact Complex.continuous_re.comp ((cardyVC_entire prob (c / 12)).continuous.comp Complex.continuous_ofReal)
  let φx : ℝ → ℝ := fun x' => c * x' ^ 2 / 3
  let φx' : ℝ → ℝ := fun x' => 2 * c * x' / 3
  have hVx_int : IntegrableOn (fun x' : ℝ => |g (φx x')| * prob.cardyV (c / 12) (φx x') * φx' x')
      (Ioi (xiStar / 2)) := by
    have hderiv : ∀ x' ∈ Ioi (xiStar / 2), HasDerivWithinAt φx (φx' x') (Ioi (xiStar / 2)) x' := fun x' _ =>
      ((((hasDerivAt_id' x').pow 2).const_mul c).div_const 3).congr_deriv (by dsimp [φx']; ring) |>.hasDerivWithinAt
    have hinj : InjOn φx (Ioi (xiStar / 2)) := by
      intro a ha b hb hab
      have hsq : a ^ 2 = b ^ 2 := by dsimp [φx] at hab; nlinarith [hc0]
      nlinarith [mem_Ioi.mp ha, mem_Ioi.mp hb, xiStar_pos]
    have him : φx '' Ioi (xiStar / 2) = Ioi (c * (xiStar / 2) ^ 2 / 3) := by
      ext t; constructor
      · rintro ⟨x', hx', rfl⟩
        show c * (xiStar / 2) ^ 2 / 3 < c * x' ^ 2 / 3
        have := mem_Ioi.mp hx'; have := xiStar_pos; gcongr
      · intro ht
        have ht_gt : c * (xiStar / 2) ^ 2 / 3 < t := mem_Ioi.mp ht
        refine ⟨√(3 * t / c), mem_Ioi.mpr ?_, ?_⟩
        · rw [Real.lt_sqrt (by positivity [xiStar_pos]), lt_div_iff₀ hc0]; linarith
        · have ht_pos : 0 < t := lt_trans (by positivity [xiStar_pos]) ht_gt
          dsimp [φx]; rw [Real.sq_sqrt (by positivity)]
          field_simp [hc0.ne']
    have h1 := hg.int_cardy.mono_set (Ioi_subset_Ioi (by positivity [xiStar_pos] : 0 ≤ c * (xiStar / 2) ^ 2 / 3))
    rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj] at h1
    refine h1.congr_fun (fun x' hx' => ?_) measurableSet_Ioi
    have hpos : 0 < φx' x' := by
      have hx'_pos : 0 < x' := lt_trans (half_pos xiStar_pos) (mem_Ioi.mp hx')
      dsimp [φx']; positivity
    dsimp only; rw [smul_eq_mul, abs_of_pos hpos]; ring
  let Kf : ℝ := gwDualPref prob c * √(2 * c / 3) * (1 / q₀)
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      (Kf * lowerWeps ε (Real.tanh (π * p.1 / 4))) *
      (|g (φx p.2)| * prob.cardyV (c / 12) (φx p.2) * φx' p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (xiStar / 2)))) :=
    (hW_int.const_mul Kf).mul_prod hVx_int
  refine hprod_int.mono' ?_ ?_
  · have hcont_g : ContinuousOn (fun x' : ℝ => ((g (φx x') * prob.cardyV (c / 12) (φx x') * φx' x' : ℝ) : ℂ))
        (Ioi (xiStar / 2)) :=
      Complex.continuous_ofReal.comp_continuousOn
        (((hg.cont.comp (by dsimp [φx]; fun_prop : Continuous φx).continuousOn
            fun x' _ => mem_Ici.mpr (by dsimp [φx]; positivity)).mul
          (hV_cont.comp (by dsimp [φx]; fun_prop : Continuous φx)).continuousOn).mul
          (by dsimp [φx']; fun_prop : Continuous φx').continuousOn)
    have hxT_c : Continuous xT := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_xT t).continuousAt
    have hF'_c : Continuous edgeF' := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_edgeF' t).continuousAt
    have htanh_c : Continuous fun τ : ℝ => Real.tanh (π * τ / 4) := by
      have : (fun τ : ℝ => Real.tanh (π * τ / 4)) = fun τ => Real.sinh (π * τ / 4) / Real.cosh (π * τ / 4) :=
        funext fun τ => Real.tanh_eq_sinh_div_cosh _
      rw [this]; exact (Real.continuous_sinh.comp (by fun_prop)).div (Real.continuous_cosh.comp (by fun_prop))
        fun τ => (Real.cosh_pos _).ne'
    have hq_c : Continuous (nullAmp prob) := by
      have : nullAmp prob = fun x => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) :=
        funext (nullAmp_eq_prod prob)
      rw [this]; fun_prop
    have hmt_c : Continuous fun τ : ℝ => lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2 := by
      refine Continuous.pow ?_ 2; unfold lowerMt
      refine (continuous_const.mul (continuous_const.add ((continuous_const.mul
        (Complex.continuous_ofReal.comp htanh_c)).pow 2))).div
        ((continuous_const.add ((continuous_const.mul (Complex.continuous_ofReal.comp htanh_c)).pow 2)).add
          (continuous_const.mul (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp htanh_c)))))
        fun τ => by
          intro h; set y := Real.tanh (π * τ / 4)
          rw [show (1 : ℂ) + (Complex.I * (y : ℂ)) ^ 2 + (ε : ℂ) * (1 + Complex.I * (y : ℂ)) =
            ((1 - y ^ 2 + ε : ℝ) : ℂ) + Complex.I * ((ε * y : ℝ) : ℂ) by
            rw [mul_pow, Complex.I_sq]; push_cast; ring] at h
          have hre := congrArg Complex.re h
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hre
          nlinarith [Real.tanh_sq_lt_one (π * τ / 4), hε.1]
    have hth_c : Continuous fun τ : ℝ =>
        Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ)) :=
      (continuousOn_exp_I_arg_goutWA prob.w hA).comp_continuous htanh_c fun τ =>
        ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    have hxN_c : Continuous fun τ : ℝ => cumulN (xT τ) :=
      continuousOn_cumulN.comp_continuous hxT_c fun τ => xiStar_le_xT τ
    have hK_cont : ContinuousOn (fun p : ℝ × ℝ =>
        gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε p.2 (vT p.1) * (vD p.1 : ℂ))
        (Ioi (0 : ℝ) ×ˢ Ioi (xiStar / 2)) := by
      have hrew : Set.EqOn (fun p : ℝ × ℝ =>
          gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε p.2 (vT p.1) * (vD p.1 : ℂ))
          (fun p : ℝ × ℝ =>
            lowerMt ε (Complex.I * (Real.tanh (π * p.1 / 4) : ℂ)) ^ 2 *
              Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * p.1 / 4) : ℂ))) : ℂ)) *
              ((nullAmp prob (xT p.1) / nullAmp prob p.2 * √(edgeF' (vT p.1)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((c * (4 * π / 3 * (xT p.1 - p.2) * vT p.1 - 2 * π * cumulN (xT p.1)) : ℝ) : ℂ)) *
              (vD p.1 : ℂ)) (Ioi (0 : ℝ) ×ˢ Ioi (xiStar / 2)) := fun p hp => by
        dsimp only; rw [gwKedgeEpsIntegrand_vT prob.w (nullAmp prob) (mem_Ioi.mp hp.1).le]
      refine ContinuousOn.congr ?_ hrew
      have h1 : ContinuousOn (fun p : ℝ × ℝ => nullAmp prob (xT p.1) / nullAmp prob p.2)
          (Ioi (0 : ℝ) ×ˢ Ioi (xiStar / 2)) :=
        (hq_c.comp (hxT_c.comp continuous_fst)).continuousOn.div
          (hq_c.comp continuous_snd).continuousOn fun p hp =>
            (lt_of_lt_of_le hq0_pos (hq_bds (mem_Ioi.mp hp.2).le).1).ne'
      have h2 : Continuous fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * ((c * (4 * π / 3 * (xT p.1 - p.2) * vT p.1 - 2 * π * cumulN (xT p.1)) : ℝ) : ℂ)) := by
        have hxT1 : Continuous fun p : ℝ × ℝ => xT p.1 := hxT_c.comp continuous_fst
        have hvT1 : Continuous fun p : ℝ × ℝ => vT p.1 := continuous_vT.comp continuous_fst
        have hxN1 : Continuous fun p : ℝ × ℝ => cumulN (xT p.1) := hxN_c.comp continuous_fst
        have harg : Continuous fun p : ℝ × ℝ =>
            c * (4 * π / 3 * (xT p.1 - p.2) * vT p.1 - 2 * π * cumulN (xT p.1)) := by fun_prop
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp harg))
      exact (((((hmt_c.comp continuous_fst).continuousOn.mul (hth_c.comp continuous_fst).continuousOn).mul
        (Complex.continuous_ofReal.comp_continuousOn
          (h1.mul (Real.continuous_sqrt.comp (hF'_c.comp (continuous_vT.comp continuous_fst))).continuousOn))).mul
        h2.continuousOn).mul (Complex.continuous_ofReal.comp (continuous_vD.comp continuous_fst)).continuousOn)
    have hFub_cont : ContinuousOn (Function.uncurry (gwDualRightFub prob c ε g)) (Ioi (0 : ℝ) ×ˢ Ioi (xiStar / 2)) :=
      ((continuousOn_const.mul (hcont_g.comp (continuous_snd : Continuous fun p : ℝ × ℝ => p.2).continuousOn
        (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (xiStar / 2)) => hp.2))).mul hK_cont)
    rw [Measure.prod_restrict]
    exact hFub_cont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    have hτ_nn : 0 ≤ p.1 := (mem_Ioi.mp hp.1).le
    have hx'_ge : xiStar / 2 ≤ p.2 := (mem_Ioi.mp hp.2).le
    have hqx' : q₀ ≤ nullAmp prob p.2 := (hq_bds hx'_ge).1
    have hF'_le1 : edgeF' (vT p.1) ≤ 1 := by
      unfold edgeF'
      exact div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.cosh_sq (π * vT p.1)])) (Real.sqrt_nonneg _)
    have hAxT_le1 : nullAmp prob (xT p.1) ≤ 1 := (hq_bds (by linarith [xiStar_le_xT p.1, xiStar_pos])).2
    have hAxT_nn : 0 ≤ nullAmp prob (xT p.1) := (lt_of_lt_of_le hq0_pos (hq_bds (by linarith [xiStar_le_xT p.1, xiStar_pos])).1).le
    have hmt_n : ‖lowerMt ε (Complex.I * (Real.tanh (π * p.1 / 4) : ℂ)) ^ 2‖ =
        lowerWeps ε (Real.tanh (π * p.1 / 4)) := by rw [norm_pow]; rfl
    have hK_bd : ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε p.2 (vT p.1) * (vD p.1 : ℂ)‖ ≤
        (1 / q₀) * lowerWeps ε (Real.tanh (π * p.1 / 4)) := by
      rw [gwKedgeEpsIntegrand_vT prob.w (nullAmp prob) hτ_nn, norm_mul, norm_mul, norm_mul, norm_mul, hmt_n,
        show Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * p.1 / 4) : ℂ))) : ℂ) =
          (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * p.1 / 4) : ℂ))) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        show Complex.I * ((c * (4 * π / 3 * (xT p.1 - p.2) * vT p.1 - 2 * π * cumulN (xT p.1)) : ℝ) : ℂ) =
          ((c * (4 * π / 3 * (xT p.1 - p.2) * vT p.1 - 2 * π * cumulN (xT p.1)) : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity [edgeF'_nonneg (vT_nonneg hτ_nn), lt_of_lt_of_le hq0_pos hqx']),
        Complex.norm_real, Real.norm_of_nonneg (vD_pos p.1).le]
      have hfac : nullAmp prob (xT p.1) / nullAmp prob p.2 * √(edgeF' (vT p.1)) * vD p.1 ≤ 1 / q₀ := by
        calc _ ≤ (1 / q₀) * 1 * 1 := mul_le_mul
              (mul_le_mul (div_le_div₀ zero_le_one hAxT_le1 hq0_pos hqx')
                (Real.sqrt_le_one.mpr hF'_le1) (Real.sqrt_nonneg _) (by positivity))
              (vD_le_one p.1) (vD_pos p.1).le (by positivity)
          _ = 1 / q₀ := by ring
      have hW_nn : 0 ≤ lowerWeps ε (Real.tanh (π * p.1 / 4)) := sq_nonneg _
      nlinarith
    have hV_nn : 0 ≤ prob.cardyV (c / 12) (φx p.2) := prob.cardyV_nonneg ha_le (by dsimp [φx]; positivity)
    have hφx'_nn : 0 ≤ φx' p.2 := by
      have hp2_pos : 0 < p.2 := lt_trans (half_pos xiStar_pos) (mem_Ioi.mp hp.2)
      dsimp [φx']; positivity
    dsimp only [Function.uncurry, gwDualRightFub, φx, φx']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos hC₀, abs_of_nonneg (Real.sqrt_nonneg _),
      show Complex.I * (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonneg hV_nn, abs_of_nonneg hφx'_nn]
    calc gwDualPref prob c * √(2 * c / 3) * (|g (c * p.2 ^ 2 / 3)| * prob.cardyV (c / 12) (c * p.2 ^ 2 / 3) * (2 * c * p.2 / 3)) *
          ‖gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε p.2 (vT p.1) * (vD p.1 : ℂ)‖
        ≤ gwDualPref prob c * √(2 * c / 3) * (|g (c * p.2 ^ 2 / 3)| * prob.cardyV (c / 12) (c * p.2 ^ 2 / 3) * (2 * c * p.2 / 3)) *
            ((1 / q₀) * lowerWeps ε (Real.tanh (π * p.1 / 4))) := by gcongr
      _ = (Kf * lowerWeps ε (Real.tanh (π * p.1 / 4))) *
            (|g (c * p.2 ^ 2 / 3)| * prob.cardyV (c / 12) (c * p.2 ^ 2 / 3) * (2 * c * p.2 / 3)) := by dsimp [Kf]; ring

/-- Right-edge reduction (`s = 1 - i τ`) with leading edge Hankel error `O_{w,Q}(M[g] c⁻¹/² log(2/ε))`. -/
private lemma gwDualPsi_right_integral_eq (prob : FixedWeightProblem) :
    ∃ c₀ C : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧
      ∀ {c ε : ℝ}, c₀ ≤ c → ε ∈ Ioo (0 : ℝ) (1 / 2) →
        ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
          ∃ E : ℝ, |E| ≤ C * prob.cardyNorm (c / 12) g * (c ^ (-(1 / 2 : ℝ)) * Real.log (2 / ε)) ∧
            ∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε 0 g (1 - (τ : ℂ) * Complex.I)).re =
              gwDualPref prob c *
                ((∫ t' in Ioi (c * (xiStar / 2) ^ 2 / 3),
                    g t' * prob.cardyV (c / 12) t' *
                      gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c))) + E) := by
  have hA := jetAmplitude_nullAmp prob
  obtain ⟨c_H, C_H, hc_H, hCH, hH_lead⟩ := generalWeight_edge_hankel_leading prob
  obtain ⟨c_cont, hc_cont, hH_cont⟩ := continuousOn_hankelContinuationW prob
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity [xiStar_pos])
  obtain ⟨lo, hlo, hAlo⟩ := hA.lower
  have hAxi : 0 < nullAmp prob xiStar := lt_of_lt_of_le hlo (hAlo xiStar le_rfl)
  let C_out : ℝ := 7 * (2 : ℝ) ^ (prob.w - 1) * C_H / (π * √3)
  refine ⟨max c_H c_cont, C_out, hc_H.trans (le_max_left _ _), by positivity, ?_⟩
  intro c ε hc hε g hg
  have hc_H' : c_H ≤ c := (le_max_left c_H c_cont).trans hc
  have hc_cont' : c_cont ≤ c := (le_max_right c_H c_cont).trans hc
  have hcm : max 1 (24 * prob.totalShift) ≤ c := hc_H.trans hc_H'
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcm
  have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans hcm
  have hc0 : 0 < c := by linarith
  have hC₀ : 0 < gwDualPref prob c := gwDualPref_pos prob hc0
  set M : ℝ := prob.cardyNorm (c / 12) g
  obtain ⟨hW_int, hW_le⟩ := lowerWeps_tanh_Ioi_bound hε
  let PsiR : ℝ → ℂ := fun τ => gwDualPsi prob c ε 0 g (1 - (τ : ℂ) * Complex.I)
  let Mainτ : ℝ → ℂ := fun τ =>
    gwDualRightCore prob ε τ * gwDualRightBpow prob τ * edgeLeadingIntegral prob c g (vT τ) *
      Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2)))
  let C_core : ℝ := π / (4 * √2 * xiStar ^ (prob.w - 1) * √xiStar * nullAmp prob xiStar)
  have hCcore_pos : 0 < C_core := by dsimp [C_core]; have := xiStar_pos; positivity
  have hCore_bd : ∀ τ ∈ Ioi (0 : ℝ), ‖gwDualRightCore prob ε τ‖ ≤ C_core * lowerWeps ε (Real.tanh (π * τ / 4)) := fun τ hτ => by
    have hmt_n : ‖lowerMt ε (Complex.I * (Real.tanh (π * τ / 4) : ℂ)) ^ 2‖ =
        lowerWeps ε (Real.tanh (π * τ / 4)) := by rw [norm_pow]; rfl
    have hF'_le1 : edgeF' (vT τ) ≤ 1 := by
      unfold edgeF'
      exact div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.cosh_sq (π * vT τ)])) (Real.sqrt_nonneg _)
    have hAxT_le1 : nullAmp prob (xT τ) ≤ 1 := (hq_bds (by linarith [xiStar_le_xT τ, xiStar_pos])).2
    have hAxT_nn : 0 ≤ nullAmp prob (xT τ) := (lt_of_lt_of_le hq0_pos (hq_bds (by linarith [xiStar_le_xT τ, xiStar_pos])).1).le
    unfold gwDualRightCore
    rw [norm_mul, norm_mul, hmt_n,
      show Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ) =
        (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (Real.tanh (π * τ / 4) : ℂ))) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity [vD_pos τ, hCcore_pos])]
    have hfac : nullAmp prob (xT τ) * √(edgeF' (vT τ)) * vD τ ≤ 1 := by
      calc _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hAxT_le1 (Real.sqrt_le_one.mpr hF'_le1) (Real.sqrt_nonneg _) zero_le_one)
            (vD_le_one τ) (vD_pos τ).le (by norm_num)
        _ = 1 := by ring
    have hW_nn : 0 ≤ lowerWeps ε (Real.tanh (π * τ / 4)) := sq_nonneg _
    calc C_core * nullAmp prob (xT τ) * √(edgeF' (vT τ)) * vD τ * lowerWeps ε (Real.tanh (π * τ / 4))
        = C_core * (nullAmp prob (xT τ) * √(edgeF' (vT τ)) * vD τ) * lowerWeps ε (Real.tanh (π * τ / 4)) := by ring
      _ ≤ C_core * 1 * lowerWeps ε (Real.tanh (π * τ / 4)) := by gcongr
      _ = C_core * lowerWeps ε (Real.tanh (π * τ / 4)) := by ring
  have hBpow_bd : ∀ τ ∈ Ioi (0 : ℝ),
      ‖gwDualRightBpow prob τ‖ ≤ (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) := fun τ hτ => by
    have hv_nn : 0 ≤ vT τ := vT_nonneg (mem_Ioi.mp hτ).le
    have h1 := norm_cpow_half_v_add_half_I_le hv_nn
    have h2 : ‖-Complex.I * ((vT τ : ℂ) + Complex.I / 2)‖ ≤ 1 + vT τ := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul,
        show (vT τ : ℂ) + Complex.I / 2 = (vT τ : ℝ) + ((1 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_add_mul_I]
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    unfold gwDualRightBpow
    rw [norm_mul, norm_pow, Real.rpow_add (by linarith), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    calc ‖((vT τ : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ)‖ * ‖-Complex.I * ((vT τ : ℂ) + Complex.I / 2)‖ ^ (prob.w - 1)
        ≤ √(1 + vT τ) * (1 + vT τ) ^ (prob.w - 1) := by gcongr
      _ = (1 + vT τ) ^ (prob.w - 1) * √(1 + vT τ) := mul_comm _ _
  have hFub_int := gwDualRightFub_integrable prob hc1 hcS hε hg
  have hMain_eq_Fub : ∀ τ ∈ Ioi (0 : ℝ), Mainτ τ = ∫ x' in Ioi (xiStar / 2), gwDualRightFub prob c ε g τ x' := fun τ hτ => by
    have hcongr : Set.EqOn (gwDualRightFub prob c ε g τ)
        (fun x' => gwDualRightCore prob ε τ * gwDualRightBpow prob τ * edgeLeadingPref prob.w (vT τ) *
          Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2))) *
          (((g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) / nullAmp prob x' : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((4 * π / 3 * c * vT τ * x' : ℝ) : ℂ)) * ((2 * c * x' / 3 : ℝ) : ℂ)))
        (Ioi (xiStar / 2)) := fun x' hx' => by
      dsimp only; rw [gwDualRightFub_eq prob hc0 g (mem_Ioi.mp hτ) (mem_Ioi.mp hx')]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul]
    dsimp [Mainτ]; unfold edgeLeadingIntegral; ring
  have hMain_int : IntegrableOn Mainτ (Ioi 0) :=
    hFub_int.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => (hMain_eq_Fub τ hτ).symm)
  have hMain_eval : ∫ τ in Ioi (0 : ℝ), (Mainτ τ).re =
      gwDualPref prob c *
        ∫ x' in Ioi (xiStar / 2),
          g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) *
            gwKedgeEps prob.w (nullAmp prob) c ε x' * (2 * c * x' / 3) := by
    have hre1 := Complex.reCLM.integral_comp_comm hMain_int
    simp only [Complex.reCLM_apply] at hre1
    rw [hre1]
    have hswap : ∫ τ in Ioi (0 : ℝ), Mainτ τ =
        ∫ x' in Ioi (xiStar / 2), ∫ τ in Ioi (0 : ℝ), gwDualRightFub prob c ε g τ x' := by
      rw [setIntegral_congr_fun measurableSet_Ioi hMain_eq_Fub]
      exact MeasureTheory.integral_integral_swap hFub_int
    rw [hswap]
    have hinner_int : IntegrableOn (fun x' => ∫ τ in Ioi (0 : ℝ), gwDualRightFub prob c ε g τ x') (Ioi (xiStar / 2)) :=
      hFub_int.integral_prod_right
    have hre2 := Complex.reCLM.integral_comp_comm hinner_int
    simp only [Complex.reCLM_apply] at hre2
    rw [← hre2, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x' hx' => ?_
    have hτ_eq := (gwKedgeEps_integrable_and_tau_eq prob c hε (mem_Ioi.mp hx').le).2
    have hpull : ∫ τ in Ioi (0 : ℝ), gwDualRightFub prob c ε g τ x' =
        ((gwDualPref prob c * (g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) * (2 * c * x' / 3)) : ℝ) : ℂ) *
          ((-(√(2 * c / 3)) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (π : ℂ) / 4) *
            ∫ τ in Ioi (0 : ℝ), gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ)) := by
      have hpt : Set.EqOn (fun τ => gwDualRightFub prob c ε g τ x')
          (fun τ => (((gwDualPref prob c * (g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) * (2 * c * x' / 3)) : ℝ) : ℂ) *
            ((-(√(2 * c / 3)) : ℝ) : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4)) *
            (gwKedgeEpsIntegrand prob.w (nullAmp prob) c ε x' (vT τ) * (vD τ : ℂ))) (Ioi 0) := fun τ _ => by
        dsimp only; unfold gwDualRightFub; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hpt, MeasureTheory.integral_const_mul]; ring
    rw [hpull, ← hτ_eq]
    unfold gwKedgeEps
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
    ring
  have hcov_t' : ∫ x' in Ioi (xiStar / 2),
        g (c * x' ^ 2 / 3) * prob.cardyV (c / 12) (c * x' ^ 2 / 3) *
          gwKedgeEps prob.w (nullAmp prob) c ε x' * (2 * c * x' / 3) =
      ∫ t' in Ioi (c * (xiStar / 2) ^ 2 / 3),
        g t' * prob.cardyV (c / 12) t' *
          gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c)) := by
    let φx : ℝ → ℝ := fun x' => c * x' ^ 2 / 3
    let φx' : ℝ → ℝ := fun x' => 2 * c * x' / 3
    have hderiv : ∀ x' ∈ Ioi (xiStar / 2), HasDerivWithinAt φx (φx' x') (Ioi (xiStar / 2)) x' := fun x' _ =>
      ((((hasDerivAt_id' x').pow 2).const_mul c).div_const 3).congr_deriv (by dsimp [φx']; ring) |>.hasDerivWithinAt
    have hinj : InjOn φx (Ioi (xiStar / 2)) := by
      intro a ha b hb hab
      have hsq : a ^ 2 = b ^ 2 := by dsimp [φx] at hab; nlinarith [hc0]
      nlinarith [mem_Ioi.mp ha, mem_Ioi.mp hb, xiStar_pos]
    have him : φx '' Ioi (xiStar / 2) = Ioi (c * (xiStar / 2) ^ 2 / 3) := by
      ext t; constructor
      · rintro ⟨x', hx', rfl⟩
        show c * (xiStar / 2) ^ 2 / 3 < c * x' ^ 2 / 3
        have := mem_Ioi.mp hx'; have := xiStar_pos; gcongr
      · intro ht
        have ht_gt : c * (xiStar / 2) ^ 2 / 3 < t := mem_Ioi.mp ht
        refine ⟨√(3 * t / c), mem_Ioi.mpr ?_, ?_⟩
        · rw [Real.lt_sqrt (by positivity [xiStar_pos]), lt_div_iff₀ hc0]; linarith
        · have ht_pos : 0 < t := lt_trans (by positivity [xiStar_pos]) ht_gt
          dsimp [φx]; rw [Real.sq_sqrt (by positivity)]
          field_simp [hc0.ne']
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := φx) (f' := φx')
      (g := fun t' => g t' * prob.cardyV (c / 12) t' * gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c)))
      measurableSet_Ioi hderiv hinj
    rw [him] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioi fun x' hx' => ?_
    have hpos : 0 < φx' x' := by
      have hx'_pos : 0 < x' := lt_trans (half_pos xiStar_pos) (mem_Ioi.mp hx')
      dsimp [φx']; positivity
    have hx_eq : √(3 * φx x' / c) = x' := by
      dsimp [φx]; rw [show 3 * (c * x' ^ 2 / 3) / c = x' ^ 2 by field_simp [hc0.ne'],
        Real.sqrt_sq (by linarith [mem_Ioi.mp hx', xiStar_pos])]
    rw [smul_eq_mul, abs_of_pos hpos, hx_eq]; dsimp [φx, φx']; ring
  have hrem_pt : ∀ τ ∈ Ioi (0 : ℝ),
      ‖(PsiR τ).re - (Mainτ τ).re‖ ≤ (C_core * (C_H * M / c)) * lowerWeps ε (Real.tanh (π * τ / 4)) := by
    intro τ hτ
    have hτ_pos : 0 < τ := mem_Ioi.mp hτ
    have hPsi_eq : PsiR τ = gwDualRightCore prob ε τ * gwDualRightBpow prob τ *
        hankelContinuationW prob.w c g ((vT τ : ℂ) + Complex.I / 2) *
        Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2))) :=
      gwDualRightCore_def_eq prob hτ_pos g
    have hdiff : PsiR τ - Mainτ τ =
        gwDualRightCore prob ε τ * gwDualRightBpow prob τ *
          (hankelContinuationW prob.w c g ((vT τ : ℂ) + Complex.I / 2) -
            edgeLeadingIntegral prob c g (vT τ)) *
          Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2))) := by
      rw [hPsi_eq]; dsimp [Mainτ]; ring
    have hexp1 : ‖Complex.exp (-((c : ℂ) * edgePhi0Blaschke ((vT τ : ℂ) + Complex.I / 2)))‖ = 1 := by
      rw [Complex.norm_exp]; simp [edgePhi0Blaschke_re_edge]
    have hH_err := hH_lead hc_H' hg (vT_nonneg hτ_pos.le)
    have h1v_pos : 0 < (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (by linarith [vT_nonneg hτ_pos.le]) _
    calc ‖(PsiR τ).re - (Mainτ τ).re‖
        = |(PsiR τ - Mainτ τ).re| := by rw [Real.norm_eq_abs, Complex.sub_re]
      _ ≤ ‖PsiR τ - Mainτ τ‖ := Complex.abs_re_le_norm _
      _ = ‖gwDualRightCore prob ε τ‖ * ‖gwDualRightBpow prob τ‖ *
            ‖hankelContinuationW prob.w c g ((vT τ : ℂ) + Complex.I / 2) - edgeLeadingIntegral prob c g (vT τ)‖ := by
          rw [hdiff, norm_mul, norm_mul, norm_mul, hexp1, mul_one]
      _ ≤ (C_core * lowerWeps ε (Real.tanh (π * τ / 4))) *
            (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) *
            (C_H * M / (c * (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)))) := by
          have hW_nn : 0 ≤ lowerWeps ε (Real.tanh (π * τ / 4)) := sq_nonneg _
          have h12 : ‖gwDualRightCore prob ε τ‖ * ‖gwDualRightBpow prob τ‖ ≤
              (C_core * lowerWeps ε (Real.tanh (π * τ / 4))) *
                (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) :=
            mul_le_mul (hCore_bd τ hτ) (hBpow_bd τ hτ) (norm_nonneg _)
              (mul_nonneg hCcore_pos.le hW_nn)
          exact mul_le_mul h12 hH_err (norm_nonneg _)
            (mul_nonneg (mul_nonneg hCcore_pos.le hW_nn) h1v_pos.le)
      _ = (C_core * (C_H * M / c)) * lowerWeps ε (Real.tanh (π * τ / 4)) := by
          have hdiv : (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) /
              (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) = 1 := div_self h1v_pos.ne'
          calc (C_core * lowerWeps ε (Real.tanh (π * τ / 4))) *
                (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) *
                (C_H * M / (c * (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ))))
              = (C_core * (C_H * M / c)) * lowerWeps ε (Real.tanh (π * τ / 4)) *
                  ((1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ)) /
                    (1 + vT τ) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ))) := by ring
            _ = (C_core * (C_H * M / c)) * lowerWeps ε (Real.tanh (π * τ / 4)) := by rw [hdiv, mul_one]
  have hPsiR_int : IntegrableOn (fun τ => (PsiR τ).re) (Ioi 0) := by
    refine ((hW_int.const_mul (C_core * (C_H * M / c))).add (Complex.reCLM.integrable_comp hMain_int).norm).mono' ?_ ?_
    · have hPsi_c : ContinuousOn PsiR (Ioi 0) :=
        (gwDualPsi_continuousOn prob (hH_cont hc_cont' hg) hε.1 le_rfl).comp
          (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun τ hτ =>
            ⟨⟨by simp, by norm_num, by simp; exact (mem_Ioi.mp hτ).le⟩, fun h => by
              simp only [mem_insert_iff, mem_singleton_iff] at h
              rcases h with h | h
              · have := congrArg Complex.re h; simp at this
              · have := congrArg Complex.im h; simp at this; linarith [mem_Ioi.mp hτ]⟩
      exact (Complex.continuous_re.comp_continuousOn hPsi_c).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have h1 := hrem_pt τ hτ
      have htri : |(PsiR τ).re| ≤ |(PsiR τ).re - (Mainτ τ).re| + |(Mainτ τ).re| := by
        have := abs_add_le ((PsiR τ).re - (Mainτ τ).re) (Mainτ τ).re
        simpa using this
      simpa [Real.norm_eq_abs] using htri.trans (add_le_add h1 le_rfl)
  have hrem_int : IntegrableOn (fun τ => (PsiR τ).re - (Mainτ τ).re) (Ioi 0) :=
    hPsiR_int.sub (Complex.reCLM.integrable_comp hMain_int)
  let E : ℝ := (∫ τ in Ioi (0 : ℝ), ((PsiR τ).re - (Mainτ τ).re)) / gwDualPref prob c
  refine ⟨E, ?_, ?_⟩
  · have hratio : C_core * 7 / gwDualPref prob c = 7 * (2 : ℝ) ^ (prob.w - 1) * √c / (π * √3) := by
      dsimp [C_core]; unfold gwDualPref
      rw [mul_pow]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
        (Real.sqrt_pos.mpr hc0).ne', (Real.sqrt_pos.mpr xiStar_pos).ne',
        hAxi.ne', (pow_pos xiStar_pos (prob.w - 1)).ne', Real.pi_pos.ne']
    have hpow : √c / c = c ^ (-(1 / 2 : ℝ)) := by
      calc √c / c = c ^ (1 / 2 : ℝ) / c ^ (1 : ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_one]
        _ = c ^ ((1 / 2 : ℝ) - 1) := (Real.rpow_sub hc0 _ _).symm
        _ = c ^ (-(1 / 2 : ℝ)) := by norm_num
    have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (abs_nonneg _) (prob.cardyV_nonneg (by linarith [prob.totalShift_nonneg]) (mem_Ioi.mp ht).le)
    have hrem_abs : |∫ τ in Ioi (0 : ℝ), ((PsiR τ).re - (Mainτ τ).re)| ≤
        C_core * (C_H * M / c) * (7 * Real.log (2 / ε)) := by
      calc |∫ τ in Ioi (0 : ℝ), ((PsiR τ).re - (Mainτ τ).re)|
          = ‖∫ τ in Ioi (0 : ℝ), ((PsiR τ).re - (Mainτ τ).re)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ τ in Ioi (0 : ℝ), ‖(PsiR τ).re - (Mainτ τ).re‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ τ in Ioi (0 : ℝ), (C_core * (C_H * M / c)) * lowerWeps ε (Real.tanh (π * τ / 4)) :=
            setIntegral_mono_on hrem_int.norm (hW_int.const_mul _) measurableSet_Ioi hrem_pt
        _ = (C_core * (C_H * M / c)) * ∫ τ in Ioi (0 : ℝ), lowerWeps ε (Real.tanh (π * τ / 4)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (C_core * (C_H * M / c)) * (7 * Real.log (2 / ε)) :=
            mul_le_mul_of_nonneg_left hW_le (by positivity)
    calc |E| = |∫ τ in Ioi (0 : ℝ), ((PsiR τ).re - (Mainτ τ).re)| / gwDualPref prob c := by
          dsimp [E]; rw [abs_div, abs_of_pos hC₀]
      _ ≤ (C_core * (C_H * M / c) * (7 * Real.log (2 / ε))) / gwDualPref prob c :=
          div_le_div_of_nonneg_right hrem_abs hC₀.le
      _ = (C_core * 7 / gwDualPref prob c) * (C_H * M * Real.log (2 / ε) / c) := by ring
      _ = (7 * (2 : ℝ) ^ (prob.w - 1) * √c / (π * √3)) * (C_H * M * Real.log (2 / ε) / c) := by rw [hratio]
      _ = C_out * M * ((√c / c) * Real.log (2 / ε)) := by dsimp [C_out]; ring
      _ = C_out * M * (c ^ (-(1 / 2 : ℝ)) * Real.log (2 / ε)) := by rw [hpow]
  · have hsplit : ∫ τ in Ioi (0 : ℝ), (PsiR τ).re =
        ∫ τ in Ioi (0 : ℝ), ((Mainτ τ).re + ((PsiR τ).re - (Mainτ τ).re)) :=
      setIntegral_congr_fun measurableSet_Ioi fun τ _ => by ring
    have hMain_re_int : IntegrableOn (fun τ => (Mainτ τ).re) (Ioi 0) :=
      Complex.reCLM.integrable_comp hMain_int
    dsimp only [E]
    rw [show (∫ τ in Ioi (0 : ℝ), (gwDualPsi prob c ε 0 g (1 - (τ : ℂ) * Complex.I)).re) =
        ∫ τ in Ioi (0 : ℝ), (PsiR τ).re from rfl, hsplit,
      MeasureTheory.integral_add hMain_re_int hrem_int, hMain_eval, hcov_t', mul_add,
      mul_div_cancel₀ _ hC₀.ne']

/-! ### 6. Main Theorems: `generalWeight_leading_dual_id` and `generalWeight_leading_dual_id_eps` -/

/-- **Un-normalized leading general-weight Cauchy dual identity** (`cts:dual-id`, `ctu:strip` (2)):
uniformly for `c ≥ c₀`, `g ∈ TestClass prob (c / 12)`, and `ε ∈ (0, 1/2)`,
`|∫_{t(ξ_*)}^∞ g V W̃_ε sin(θ̃_ε - 2π c N) + ∫_{t(ξ_*/2)}^∞ g V K_edge^{ε,(w,Q)}| ≤ C M[g] (c⁻¹ + c⁻¹/² log(2/ε))`. -/
theorem generalWeight_leading_dual_id_unnorm (prob : FixedWeightProblem) :
    ∃ c₀ C : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 2) →
        |(∫ t in Ioi (c * xiStar ^ 2 / 3),
            g t * prob.cardyV (c / 12) t *
              lowerWeps ε (lowerY (√(3 * t / c))) *
              Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY (√(3 * t / c))) -
                2 * π * c * cumulN (√(3 * t / c)))) +
         (∫ t' in Ioi (c * (xiStar / 2) ^ 2 / 3),
            g t' * prob.cardyV (c / 12) t' *
              gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c)))| ≤
          C * prob.cardyNorm (c / 12) g * (c ^ (-1 : ℝ) + c ^ (-(1 / 2 : ℝ)) * Real.log (2 / ε)) := by
  obtain ⟨c_C, hc_C, hcontour⟩ := gwDual_contour_eq prob
  obtain ⟨c_L, CL, hc_L, hCL, hL⟩ := gwDualPsi_left_integral_eq prob
  obtain ⟨c_R, CR, hc_R, hCR, hR⟩ := gwDualPsi_right_integral_eq prob
  refine ⟨max (max c_C c_L) c_R, max CL CR,
    hc_C.trans ((le_max_left _ _).trans (le_max_left _ _)), by positivity, ?_⟩
  intro c hc g hg ε hε
  have hcC : c_C ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hcL : c_L ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcR : c_R ≤ c := (le_max_right _ _).trans hc
  have hcm : max 1 (24 * prob.totalShift) ≤ c := hc_C.trans hcC
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hcm)
  have ha_le : prob.totalShift ≤ c / 12 := by
    have := (le_max_right (1 : ℝ) (24 * prob.totalShift)).trans hcm
    linarith [prob.totalShift_nonneg]
  have hC₀ : 0 < gwDualPref prob c := gwDualPref_pos prob hc0
  obtain ⟨EL, hEL_bd, hEL_eq⟩ := hL hcL hε.1 hg
  obtain ⟨ER, hER_bd, hER_eq⟩ := hR hcR hε hg
  have hct := hcontour hcC hε.1 hg
  rw [hEL_eq, hER_eq] at hct
  have hsum_eq :
      (∫ t in Ioi (c * xiStar ^ 2 / 3),
          g t * prob.cardyV (c / 12) t *
            lowerWeps ε (lowerY (√(3 * t / c))) *
            Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY (√(3 * t / c))) -
              2 * π * c * cumulN (√(3 * t / c)))) +
       (∫ t' in Ioi (c * (xiStar / 2) ^ 2 / 3),
          g t' * prob.cardyV (c / 12) t' *
            gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c))) = -(EL + ER) := by
    nlinarith [hC₀]
  rw [hsum_eq, abs_neg]
  have hM_nn : 0 ≤ prob.cardyNorm (c / 12) g := prob.cardyNorm_nonneg ha_le g
  have hlog_nn : 0 ≤ Real.log (2 / ε) := by
    have : 1 < 2 / ε := by rw [lt_div_iff₀ hε.1]; linarith [hε.2]
    exact (Real.log_pos this).le
  have ht1_nn : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg hc0.le _
  have ht2_nn : 0 ≤ c ^ (-(1 / 2 : ℝ)) * Real.log (2 / ε) :=
    mul_nonneg (Real.rpow_nonneg hc0.le _) hlog_nn
  have hc1_inv : (1 : ℝ) / c = c ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  calc |EL + ER| ≤ |EL| + |ER| := abs_add_le EL ER
    _ ≤ CL * prob.cardyNorm (c / 12) g / c +
          CR * prob.cardyNorm (c / 12) g * (c ^ (-(1 / 2 : ℝ)) * Real.log (2 / ε)) :=
        add_le_add hEL_bd hER_bd
    _ = CL * prob.cardyNorm (c / 12) g * c ^ (-1 : ℝ) +
          CR * prob.cardyNorm (c / 12) g * (c ^ (-(1 / 2 : ℝ)) * Real.log (2 / ε)) := by
        rw [← hc1_inv]; ring
    _ ≤ max CL CR * prob.cardyNorm (c / 12) g * c ^ (-1 : ℝ) +
          max CL CR * prob.cardyNorm (c / 12) g * (c ^ (-(1 / 2 : ℝ)) * Real.log (2 / ε)) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hM_nn) ht1_nn)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hM_nn) ht2_nn)
    _ = _ := by ring

/-- **Step A5 (`generalWeight_leading_dual_id`, `cts:dual-id`, `ctu:strip` (2))**:
uniform-in-`ε ∈ (0, 1/2)` leading Cauchy dual identity at general `(w, Q)` (without `a₂` or
`K_{edge,1}`), normalized by `M[g] = prob.cardyNorm (c / 12) g`, with remainder
`C * (c⁻¹ + c⁻¹/² log(2/ε))`. -/
theorem generalWeight_leading_dual_id (prob : FixedWeightProblem) :
    ∃ c₀ C : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        (∃ t : ℝ, 0 ≤ t ∧ g t ≠ 0) →
        ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 2) →
        |(∫ t in Ioi (c * xiStar ^ 2 / 3),
            (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
              lowerWeps ε (lowerY (√(3 * t / c))) *
              Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY (√(3 * t / c))) -
                2 * π * c * cumulN (√(3 * t / c)))) +
         (∫ t' in Ioi (c * (xiStar / 2) ^ 2 / 3),
            (g t' * prob.cardyV (c / 12) t' / prob.cardyNorm (c / 12) g) *
              gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c)))| ≤
          C * (c ^ (-1 : ℝ) + c ^ (-(1 / 2 : ℝ)) * Real.log (2 / ε)) := by
  obtain ⟨c₀, C, hc₀, hC, hu⟩ := generalWeight_leading_dual_id_unnorm prob
  refine ⟨c₀, C, hc₀, hC, fun {c} hc {g} hg hnz {ε} hε => ?_⟩
  have hcm : max 1 (24 * prob.totalShift) ≤ c := hc₀.trans hc
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcm
  have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans hcm
  have ha_le : prob.totalShift ≤ c / 12 := by linarith [prob.totalShift_nonneg]
  have hM_nn : 0 ≤ prob.cardyNorm (c / 12) g := prob.cardyNorm_nonneg ha_le g
  have hM_pos : 0 < prob.cardyNorm (c / 12) g := by
    rcases hM_nn.eq_or_lt with hM0 | hMpos
    · exfalso
      obtain ⟨t, ht0, hgt⟩ := hnz
      rcases ht0.eq_or_lt with rfl | ht_pos
      · have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
          (hg.cont 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        have hlim0 : Tendsto g (𝓝[>] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs =>
            (testClass_eq_zero_of_cardyNorm_zero prob hc1 hcS hg hM0.symm s hs).symm)
        exact hgt (tendsto_nhds_unique hlim hlim0)
      · exact hgt (testClass_eq_zero_of_cardyNorm_zero prob hc1 hcS hg hM0.symm t ht_pos)
    · exact hMpos
  set M := prob.cardyNorm (c / 12) g
  have h1_congr : Set.EqOn
      (fun t : ℝ => (g t * prob.cardyV (c / 12) t / M) *
        lowerWeps ε (lowerY (√(3 * t / c))) *
        Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY (√(3 * t / c))) -
          2 * π * c * cumulN (√(3 * t / c))))
      (fun t : ℝ => M⁻¹ * (g t * prob.cardyV (c / 12) t *
        lowerWeps ε (lowerY (√(3 * t / c))) *
        Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY (√(3 * t / c))) -
          2 * π * c * cumulN (√(3 * t / c))))) (Ioi (c * xiStar ^ 2 / 3)) := fun t _ => by ring
  have h2_congr : Set.EqOn
      (fun t' : ℝ => (g t' * prob.cardyV (c / 12) t' / M) *
        gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c)))
      (fun t' : ℝ => M⁻¹ * (g t' * prob.cardyV (c / 12) t' *
        gwKedgeEps prob.w (nullAmp prob) c ε (√(3 * t' / c))))
      (Ioi (c * (xiStar / 2) ^ 2 / 3)) := fun t' _ => by ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h1_congr, MeasureTheory.integral_const_mul,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h2_congr, MeasureTheory.integral_const_mul,
    ← mul_add, abs_mul, abs_of_pos (inv_pos.mpr hM_pos), ← div_eq_inv_mul, div_le_iff₀ hM_pos]
  exact (hu hc hg hε).trans_eq (by ring)

/-- **Step A5 at `ε = c⁻²` (`generalWeight_leading_dual_id_eps`)**:
in terms of `lowerSc (GoutWA prob.w (nullAmp prob)) c` and `gwKedgeEps` at `ε = c⁻²`,
with remainder `C * c⁻¹/² * log c` (`= o(c⁻¹/³)`), ready for Step A7 (`MesoscopicCombined`). -/
theorem generalWeight_leading_dual_id_eps (prob : FixedWeightProblem) :
    ∃ c₀ C : ℝ, max 4 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧
      ∀ {c T : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, prob.IsWeaklyFeasible (c / 12) T g →
        |(∫ t in Ioi (c * xiStar ^ 2 / 3),
            (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
              lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c))) +
         (∫ t' in Ioi (c * (xiStar / 2) ^ 2 / 3),
            (g t' * prob.cardyV (c / 12) t' / prob.cardyNorm (c / 12) g) *
              gwKedgeEps prob.w (nullAmp prob) c (c ^ (-2 : ℝ)) (√(3 * t' / c)))| ≤
          C * c ^ (-(1 / 2 : ℝ)) * Real.log c := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hdual⟩ := generalWeight_leading_dual_id prob
  refine ⟨max c₁ 4, 4 * C₁,
    max_le (le_max_right c₁ 4)
      ((le_max_right (1 : ℝ) (24 * prob.totalShift)).trans (hc₁.trans (le_max_left c₁ 4))),
    by positivity, ?_⟩
  intro c T hc g hwf
  have hc1' : c₁ ≤ c := (le_max_left c₁ 4).trans hc
  have hc4 : 4 ≤ c := (le_max_right c₁ 4).trans hc
  have hc0 : 0 < c := by linarith
  have hε_mem : c ^ (-2 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨Real.rpow_pos_of_pos hc0 _, ?_⟩
    rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (c ^ 2)⁻¹ ≤ (4 ^ 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
      _ < 1 / 2 := by norm_num
  have hbd := hdual hc1' hwf.1 hwf.2.1 hε_mem
  have hlog2c : Real.log (2 / c ^ (-2 : ℝ)) ≤ 3 * Real.log c := by
    rw [Real.rpow_neg hc0.le, div_inv_eq_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle : 2 * c ^ 2 ≤ c ^ 3 := by nlinarith
    calc Real.log (2 * c ^ 2) ≤ Real.log (c ^ 3) := Real.log_le_log (by positivity) hle
      _ = 3 * Real.log c := by rw [Real.log_pow]; norm_num
  have hlog1 : 1 ≤ Real.log c := by
    have he4 : Real.exp 1 < c := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hc4
    rw [← Real.log_exp 1]; exact (Real.log_lt_log (Real.exp_pos 1) he4).le
  have hm1_le : c ^ (-1 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) * Real.log c := by
    have h1 : c ^ (-1 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc c ^ (-1 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) * 1 := by linarith
      _ ≤ c ^ (-(1 / 2 : ℝ)) * Real.log c :=
          mul_le_mul_of_nonneg_left hlog1 (Real.rpow_nonneg hc0.le _)
  have hsc_eq : (∫ t in Ioi (c * xiStar ^ 2 / 3),
        (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
          lowerSc (GoutWA prob.w (nullAmp prob)) c (√(3 * t / c))) =
      ∫ t in Ioi (c * xiStar ^ 2 / 3),
        (g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) *
          lowerWeps (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) *
          Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) (c ^ (-2 : ℝ)) (lowerY (√(3 * t / c))) -
            2 * π * c * cumulN (√(3 * t / c))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    unfold lowerSc; ring
  rw [hsc_eq]
  calc _ ≤ C₁ * (c ^ (-1 : ℝ) + c ^ (-(1 / 2 : ℝ)) * Real.log (2 / c ^ (-2 : ℝ))) := hbd
    _ ≤ C₁ * (c ^ (-(1 / 2 : ℝ)) * Real.log c + c ^ (-(1 / 2 : ℝ)) * (3 * Real.log c)) := by gcongr
    _ = 4 * C₁ * c ^ (-(1 / 2 : ℝ)) * Real.log c := by ring

end

end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gwDual_contour_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gwDual_contour_eq

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_leading_dual_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_leading_dual_id

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_leading_dual_id_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_leading_dual_id_eps
