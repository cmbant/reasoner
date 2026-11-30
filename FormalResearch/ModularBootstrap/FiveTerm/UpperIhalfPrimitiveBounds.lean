module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIhalfPrimIntegrals
public import FormalResearch.ModularBootstrap.FiveTerm.UpperAiryBCBounds
public import FormalResearch.ModularBootstrap.FiveTerm.UpperAiryPrimitive

/-!
# Uniform bounds for the C14 primitive

The split at X⁻¹ᐟ² separates the integrable singularity of the weight
from the part where one integration by parts uses the second Airy
primitive. Its decay is integrated separately below and above X/2.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open UpperDesign FormalResearch.Special FormalResearch.Special.AiryPrimNeg

private noncomputable def weightDeriv (p τ s : ℝ) : ℝ :=
  p * airyLaplaceWeight (p - 1) τ s - τ * airyLaplaceWeight p τ s

private lemma hasDerivAt_weight {p τ s : ℝ} (hs : 0 < s) :
    HasDerivAt (airyLaplaceWeight p τ) (weightDeriv p τ s) s := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-(τ * x))) (Real.exp (-(τ * s)) * (-(τ * 1))) s :=
    (((hasDerivAt_id' s).const_mul τ).neg).exp
  have hp := Real.hasDerivAt_rpow_const (p := p) (Or.inl hs.ne')
  have h := hp.mul he
  show HasDerivAt (fun x : ℝ => x ^ p * Real.exp (-(τ * x))) _ s
  convert h using 1
  simp only [weightDeriv, airyLaplaceWeight]
  ring

private lemma weight_le {p τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 < s) :
    |airyLaplaceWeight p τ s| ≤ s ^ p := by
  rw [abs_of_nonneg (airyLaplaceWeight_nonneg _ _ hs.le)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hs.le _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hτ hs.le)))

private lemma weightDeriv_le {p τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 < s) :
    |weightDeriv p τ s| ≤ (|p| + 1) * s ^ (p - 1) := by
  have hz : τ * s * Real.exp (-(τ * s)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    have h := Real.add_one_le_exp (τ * s)
    linarith only [h]
  have hpow : s ^ (p - 1) * s = s ^ p := by
    rw [Real.rpow_sub_one hs.ne', div_mul_cancel₀ _ hs.ne']
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hτ,
    abs_of_nonneg (airyLaplaceWeight_nonneg _ _ hs.le),
    abs_of_nonneg (airyLaplaceWeight_nonneg _ _ hs.le)]
  have hp := mul_le_mul_of_nonneg_left (weight_le (p := p - 1) hτ hs) (abs_nonneg p)
  rw [abs_of_nonneg (airyLaplaceWeight_nonneg _ _ hs.le)] at hp
  have ht : τ * airyLaplaceWeight p τ s ≤ s ^ (p - 1) := by
    unfold airyLaplaceWeight
    rw [← hpow]
    calc
      _ = s ^ (p - 1) * (τ * s * Real.exp (-(τ * s))) := by ring
      _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg hs.le _) hz
  linarith only [hp, ht, show (|p| + 1) * s ^ (p - 1) = |p| * s ^ (p - 1) + s ^ (p - 1) by ring]

private lemma abs_setIntegral_le {D : Set ℝ} (hD : MeasurableSet D)
    {f g : ℝ → ℝ} (hg : IntegrableOn g D) (h : ∀ s ∈ D, |f s| ≤ g s) :
    |∫ s in D, f s| ≤ ∫ s in D, g s := by
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hg ?_
  filter_upwards [ae_restrict_mem hD] with s hs
  rw [Real.norm_eq_abs]
  exact h s hs

private lemma integral_Ioi_weight_mul_primB {p τ X h : ℝ}
    (hp : -1 < p) (hτ : 0 < τ) (hh : 0 < h) (hhX : h < X)
    {M : ℝ} (hC : ∀ s, |airyPrimC s| ≤ M) :
    (∫ s in Ioi h, airyLaplaceWeight p τ s * airyPrimB (s - X)) =
      -(airyLaplaceWeight p τ h * airyPrimC (h - X)) -
        ∫ s in Ioi h, weightDeriv p τ s * airyPrimC (s - X) := by
  let w := airyLaplaceWeight p τ
  let Ψ := fun s => w s * airyPrimC (s - X)
  let f := fun s => w s * airyPrimB (s - X)
  let g := fun s => weightDeriv p τ s * airyPrimC (s - X)
  have hwp (s : ℝ) (hs : 0 < s) : HasDerivAt w (weightDeriv p τ s) s := hasDerivAt_weight hs
  have hwc : ContinuousOn w (Ioi 0) := fun s hs => (hwp s hs).continuousAt.continuousWithinAt
  have hΨ : ContinuousOn Ψ (Ioi 0) :=
    hwc.mul (continuous_airyPrimC.comp (continuous_id.sub continuous_const)).continuousOn
  have hderiv (s : ℝ) (hs : 0 < s) (hsX : s ≠ X) : HasDerivAt Ψ (g s + f s) s := by
    have hc := (airyPrimC_hasDerivAt (sub_ne_zero.mpr hsX)).comp_sub_const s X
    exact (hwp s hs).mul hc
  have hf : IntegrableOn f (Ioi h) :=
    (integrableOn_airyLaplaceWeight_mul_airyPrimB hp (by linarith only [hτ]) X).mono_set (Ioi_subset_Ioi hh.le)
  have hg : IntegrableOn g (Ioi h) := by
    let L := (|p| * h⁻¹ + τ) * M
    refine (((integrableOn_airyLaplaceWeight hp hτ).mono_set (Ioi_subset_Ioi hh.le)).const_mul L).mono'
      (((airyLaplaceWeight_measurable _ _).const_mul p).sub
        ((airyLaplaceWeight_measurable _ _).const_mul τ) |>.mul
        (airyPrimC_measurable.comp (measurable_id.sub_const X))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hh.trans hs
    have hw0 : 0 ≤ w s := airyLaplaceWeight_nonneg _ _ hs0.le
    have hw' : airyLaplaceWeight (p - 1) τ s = s⁻¹ * w s := by
      have he : s ^ (p - 1) = s⁻¹ * s ^ p := by
        rw [show p - 1 = -1 + p by ring, Real.rpow_add hs0, Real.rpow_neg_one]
      unfold w airyLaplaceWeight
      rw [he, mul_assoc]
    have hb : |weightDeriv p τ s| ≤ (|p| * h⁻¹ + τ) * w s := by
      unfold weightDeriv
      refine (abs_sub _ _).trans ?_
      rw [hw', abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hs0.le),
        abs_of_nonneg hw0, abs_of_nonneg hτ.le]
      have hi := mul_le_mul_of_nonneg_left (inv_anti₀ hh (le_of_lt hs)) (abs_nonneg p)
      calc
        _ = (|p| * s⁻¹ + τ) * w s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hi]) hw0
    rw [Real.norm_eq_abs]
    change |weightDeriv p τ s * airyPrimC (s - X)| ≤ L * w s
    rw [abs_mul]
    exact (mul_le_mul hb (hC _) (abs_nonneg _) (by positivity)).trans_eq (by dsimp [L]; ring)
  have hlim : Tendsto Ψ atTop (𝓝 0) := by
    have hT := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p τ hτ).const_mul M
    rw [mul_zero] at hT
    apply squeeze_zero_norm' ?_ hT
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
    change ‖w s * airyPrimC (s - X)‖ ≤ M * (s ^ p * Real.exp (-τ * s))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (airyLaplaceWeight_nonneg _ _ (le_of_lt hs)), neg_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hC _) (airyLaplaceWeight_nonneg _ _ (le_of_lt hs))
  have hgi := hg.add hf
  have hfirst : ∫ s in h..X, g s + f s = Ψ X - Ψ h := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hhX.le
      (hΨ.mono (fun s hs => hh.trans_le hs.1)) (fun s hs => hderiv s (hh.trans hs.1) hs.2.ne)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hhX.le).2 (hgi.mono_set Ioc_subset_Ioi_self)
  have hlast : ∫ s in Ioi X, g s + f s = - Ψ X := by
    rw [← zero_sub]
    exact integral_Ioi_of_hasDerivAt_of_tendsto
      ((hΨ X (hh.trans hhX)).mono (fun s hs => (hh.trans hhX).trans_le hs))
      (fun s hs => hderiv s (hh.trans (hhX.trans hs)) (ne_of_gt hs))
      (hgi.mono_set (Ioi_subset_Ioi hhX.le)) hlim
  have hsplit : (∫ s in Ioi h, (g s + f s)) - ∫ s in Ioi X, (g s + f s) = ∫ s in h..X, (g s + f s) :=
    integral_Ioi_sub_Ioi hgi hhX.le
  rw [integral_add hg hf] at hsplit
  change (∫ s in Ioi h, f s) = -Ψ h - ∫ s in Ioi h, g s
  linarith only [hsplit, hfirst, hlast]

private lemma integral_rpow_zero {p h : ℝ} (hp : -1 < p) (hh : 0 < h) :
    (∫ s in Ioc (0 : ℝ) h, s ^ p) = h ^ (p + 1) / (p + 1) := by
  rw [← intervalIntegral.integral_of_le hh.le, integral_rpow (Or.inl hp),
    Real.zero_rpow (by linarith only [hp]), sub_zero]

private lemma rpow_tail_split {X h p M : ℝ} (hX : 0 < X) (hh : 0 < h) (_hhX : h ≤ X / 2)
    (hp : p < 1) (hM : 0 ≤ M)
    (hC : ∀ s, |airyPrimC s| ≤ M * (1 + |s|) ^ (-(5 / 4) : ℝ)) :
    ∃ G : ℝ → ℝ, IntegrableOn G (Ioi h) ∧
      (∀ s ∈ Ioi h, s ^ (p - 1) * |airyPrimC (s - X)| ≤ G s) ∧
      (∫ s in Ioi h, G s) ≤
        M * (X / 2) ^ (-(5 / 4) : ℝ) * (∫ s in Ioc h (X / 2), s ^ (p - 1)) +
          (X / 2) ^ (p - 1) * M * (∫ t : ℝ, (1 + |t|) ^ (-(5 / 4) : ℝ)) := by
  let H := fun t : ℝ => (1 + |t|) ^ (-(5 / 4) : ℝ)
  let g := fun s : ℝ => M * (X / 2) ^ (-(5 / 4) : ℝ) * s ^ (p - 1)
  let j := fun s : ℝ => (X / 2) ^ (p - 1) * M * H (s - X)
  let G := fun s => (Iic (X / 2)).indicator g s + j s
  have hX2 : 0 < X / 2 := by positivity
  have hHg : Integrable H := by
    simpa only [Real.norm_eq_abs] using
      integrable_one_add_norm (μ := volume) (E := ℝ) (r := 5 / 4) (by norm_num)
  have hj : Integrable j := (hHg.comp_sub_right X).const_mul _
  have hg : IntegrableOn g (Ioc h (X / 2)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul ((continuousOn_id.rpow_const (fun s hs => Or.inl
      (ne_of_gt (hh.trans_le hs.1)))))
  have hgi : IntegrableOn ((Iic (X / 2)).indicator g) (Ioi h) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
    exact hg
  refine ⟨G, hgi.add hj.integrableOn, ?_, ?_⟩
  · intro s hs
    have hs0 : 0 < s := hh.trans hs
    have hj0 : 0 ≤ j s := by positivity
    have hg0 : 0 ≤ g s := by positivity
    have hbase := mul_le_mul_of_nonneg_left (hC (s - X)) (Real.rpow_nonneg hs0.le (p - 1))
    by_cases hsX : s ≤ X / 2
    · have hhbase : H (s - X) ≤ (X / 2) ^ (-(5 / 4) : ℝ) := by
        apply Real.rpow_le_rpow_of_nonpos hX2 _ (by norm_num)
        rw [abs_of_nonpos (by linarith only [hsX, hX])]
        linarith only [hsX]
      have hb := hbase.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhbase hM) (Real.rpow_nonneg hs0.le _))
      simp only [G, Set.indicator_of_mem (show s ∈ Iic (X / 2) from hsX)]
      exact (hb.trans_eq (by dsimp [g]; ring)).trans (le_add_of_nonneg_right hj0)
    · have hpow := Real.rpow_le_rpow_of_nonpos hX2 (le_of_not_ge hsX) (by linarith only [hp] : p - 1 ≤ 0)
      simp only [G, Set.indicator_of_notMem (show s ∉ Iic (X / 2) from hsX), zero_add]
      exact hbase.trans (by simpa only [j, mul_assoc, H] using
        mul_le_mul_of_nonneg_right hpow (mul_nonneg hM (by positivity : 0 ≤ H (s - X))))
  · rw [integral_add hgi hj.integrableOn, MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
    have hjb := setIntegral_le_integral (s := Ioi h) hj (Eventually.of_forall fun s => by
      dsimp [j, H]
      positivity)
    have hje : ∫ s, j s = (X / 2) ^ (p - 1) * M * ∫ t, H t := by
      dsimp only [j]
      rw [MeasureTheory.integral_const_mul, integral_sub_right_eq_self]
    rw [hje] at hjb
    rw [show g = _ from rfl, MeasureTheory.integral_const_mul]
    exact add_le_add le_rfl hjb

private lemma half_rpow {X : ℝ} (hX : 0 < X) (a : ℝ) : (X / 2) ^ a = 2 ^ (-a) * X ^ a := by
  rw [Real.div_rpow hX.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_inv_mul]

private lemma splitpt_rpow {X : ℝ} (hX : 0 < X) (b : ℝ) :
    (X ^ (-(1 / 2) : ℝ) / 2) ^ b = 2 ^ (-b) * X ^ (-(b / 2)) := by
  rw [Real.div_rpow (Real.rpow_nonneg hX.le _) (by norm_num), ← Real.rpow_mul hX.le,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_inv_mul,
    show -(1 / 2 : ℝ) * b = -(b / 2) by ring]

/-- The near-field piece: for `s ≤ h ≤ 1/2` and `X ≥ 2` the primitive `B(s - X)` is of size `X^{-3/4}`. -/
private lemma near_field {p X h τ : ℝ} (hp : -1 < p) (hX : 2 ≤ X) (hh : 0 < h) (hh2 : h ≤ 1 / 2)
    (hτ : 0 ≤ τ) :
    |∫ s in Ioc (0 : ℝ) h, airyLaplaceWeight p τ s * airyPrimB (s - X)| ≤
      16 * (X / 2) ^ (-(3 / 4) : ℝ) * (h ^ (p + 1) / (p + 1)) := by
  have hX0 : 0 < X := by linarith only [hX]
  have hint : IntegrableOn (fun s : ℝ => 16 * (X / 2) ^ (-(3 / 4) : ℝ) * s ^ p) (Ioc 0 h) :=
    ((intervalIntegral.intervalIntegrable_rpow' hp (a := 0) (b := h)).1).const_mul _
  rw [← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_of_norm_le hint ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    have hsX : s - X ≤ -1 := by linarith only [hs.2, hh2, hX]
    have hB := (Bneg_decay hsX).1
    rw [← airyPrimB_eq (by linarith only [hsX])] at hB
    have hdist : (-(s - X)) ^ (-(3 / 4) : ℝ) ≤ (X / 2) ^ (-(3 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [hX0]) (by linarith only [hs.2, hh2, hX]) (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (airyLaplaceWeight_nonneg p τ hs0.le)]
    have hw : airyLaplaceWeight p τ s ≤ s ^ p := (le_abs_self _).trans (weight_le hτ hs0)
    calc airyLaplaceWeight p τ s * |airyPrimB (s - X)|
        ≤ s ^ p * (16 * (X / 2) ^ (-(3 / 4) : ℝ)) :=
          mul_le_mul hw (hB.trans (mul_le_mul_of_nonneg_left hdist (by norm_num))) (abs_nonneg _)
            (Real.rpow_nonneg hs0.le _)
      _ = _ := by ring
  · rw [MeasureTheory.integral_const_mul, integral_rpow_zero hp hh]

private lemma far_field {p τ X h M : ℝ} (hp : -1 < p) (hp1 : p < 1) (hτ : 0 < τ) (hX : 0 < X)
    (hh : 0 < h) (hhX : h ≤ X / 2) (hM : 0 ≤ M)
    (hC : ∀ s, |airyPrimC s| ≤ M * (1 + |s|) ^ (-(5 / 4) : ℝ)) :
    |∫ s in Ioi h, airyLaplaceWeight p τ s * airyPrimB (s - X)| ≤
      |airyLaplaceWeight p τ h| * |airyPrimC (h - X)| + (|p| + 1) *
        (M * (X / 2) ^ (-(5 / 4) : ℝ) * (∫ s in Ioc h (X / 2), s ^ (p - 1)) +
          (X / 2) ^ (p - 1) * M * (∫ t : ℝ, (1 + |t|) ^ (-(5 / 4) : ℝ))) := by
  have hC' : ∀ s, |airyPrimC s| ≤ M := fun s =>
    (hC s).trans (mul_le_of_le_one_right hM (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith only [abs_nonneg s]) (by norm_num)))
  rw [integral_Ioi_weight_mul_primB hp hτ hh (by linarith only [hhX, hX]) hC']
  obtain ⟨G, hGi, hGb, hGI⟩ := rpow_tail_split hX hh hhX hp1 hM hC
  have hq : (0 : ℝ) ≤ |p| + 1 := by positivity
  have hI : |∫ s in Ioi h, weightDeriv p τ s * airyPrimC (s - X)| ≤ (|p| + 1) * ∫ s in Ioi h, G s := by
    rw [← MeasureTheory.integral_const_mul, ← Real.norm_eq_abs]
    refine MeasureTheory.norm_integral_le_of_norm_le (hGi.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hh.trans hs
    rw [Real.norm_eq_abs, abs_mul]
    calc |weightDeriv p τ s| * |airyPrimC (s - X)|
        ≤ ((|p| + 1) * s ^ (p - 1)) * |airyPrimC (s - X)| :=
          mul_le_mul_of_nonneg_right (weightDeriv_le hτ.le hs0) (abs_nonneg _)
      _ = (|p| + 1) * (s ^ (p - 1) * |airyPrimC (s - X)|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hGb s hs) hq
  calc _ ≤ |airyLaplaceWeight p τ h * airyPrimC (h - X)| +
        |∫ s in Ioi h, weightDeriv p τ s * airyPrimC (s - X)| := by
          have := abs_sub (-(airyLaplaceWeight p τ h * airyPrimC (h - X)))
            (∫ s in Ioi h, weightDeriv p τ s * airyPrimC (s - X))
          rwa [abs_neg] at this
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add le_rfl (hI.trans (mul_le_mul_of_nonneg_left hGI hq))

private lemma half_rpow_neg {X : ℝ} (hX : 0 < X) (a : ℝ) : (X / 2) ^ (-a) = 2 ^ a * X ^ (-a) := by
  rw [half_rpow hX, neg_neg]

private lemma integral_Ioc_rpow_neg_three_half_le {h b : ℝ} (hh : 0 < h) (hb : h ≤ b) :
    (∫ s in Ioc h b, s ^ (-(3 / 2) : ℝ)) ≤ 2 * h ^ (-(1 / 2) : ℝ) := by
  rw [← intervalIntegral.integral_of_le hb,
    integral_rpow (Or.inr ⟨by norm_num, by
      rw [Set.mem_uIcc]
      intro hm
      rcases hm with hm | hm <;> linarith only [hm.1, hh, hb]⟩)]
  have h2 : 0 < b ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (by linarith only [hh, hb]) _
  have e : (-(3 / 2) + 1 : ℝ) = -(1 / 2) := by norm_num
  rw [e, div_eq_mul_inv, show ((-(1 / 2) : ℝ))⁻¹ = -2 by norm_num]
  nlinarith only [h2]

private lemma pprim_decomp {X τ h p : ℝ} (hp : -1 < p) (hτ : 0 < τ) (hh : 0 < h) :
    (∫ s in Ioi (0 : ℝ), airyLaplaceWeight p τ s * airyPrimB (s - X)) =
      (∫ s in Ioc (0 : ℝ) h, airyLaplaceWeight p τ s * airyPrimB (s - X)) +
        ∫ s in Ioi h, airyLaplaceWeight p τ s * airyPrimB (s - X) := by
  have hI := integrableOn_airyLaplaceWeight_mul_airyPrimB hp
    (show -(2 / 3 : ℝ) < τ by linarith only [hτ]) X
  have hu := Ioc_union_Ioi_eq_Ioi hh.le
  rw [← hu] at hI ⊢
  exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hI.mono_set subset_union_left)
    (hI.mono_set subset_union_right)

private lemma rpow_prod {X : ℝ} (hX : 0 < X) (a b c : ℝ) (h : a + b = c) :
    X ^ a * X ^ b = X ^ c := by
  rw [← Real.rpow_add hX, h]

/-- **C14, `|P(v,τ)| ≤ C/v`, in the variable `X = 2^{2/3} v`.** -/
theorem pprim_X_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ X τ : ℝ, 2 ≤ X → 0 < τ → τ ≤ 1 →
    |∫ s in Ioi (0 : ℝ), airyLaplaceWeight (-(1 / 2)) τ s * airyPrimB (s - X)| ≤
      K * X ^ (-1 : ℝ) := by
  obtain ⟨M, hM0, hCM⟩ := airyBC_primC_dom
  have hI5 : 0 ≤ ∫ t : ℝ, (1 + |t|) ^ (-(5 / 4) : ℝ) :=
    integral_nonneg fun t => Real.rpow_nonneg (by positivity) _
  set I5 := ∫ t : ℝ, (1 + |t|) ^ (-(5 / 4) : ℝ) with hI5def
  have h2a : (0 : ℝ) < 2 ^ (3 / 4 : ℝ) := by positivity
  refine ⟨32 * 2 ^ (3 / 4 : ℝ) * 2 ^ (-(1 / 2) : ℝ) + 2 ^ (1 / 2 : ℝ) * M * 2 ^ (5 / 4 : ℝ) +
      (3 / 2) * (2 * 2 ^ (5 / 4 : ℝ) * 2 ^ (1 / 2 : ℝ) * M + 2 ^ (3 / 2 : ℝ) * M * I5),
    by positivity, fun X τ hX hτ hτ1 => ?_⟩
  have hX0 : 0 < X := by linarith only [hX]
  set h : ℝ := X ^ (-(1 / 2) : ℝ) / 2 with hhdef
  have hXle : X ^ (-(1 / 2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hX]) (by norm_num)
  have hpos : 0 < h := div_pos (Real.rpow_pos_of_pos hX0 _) (by norm_num)
  have hh2 : h ≤ 1 / 2 := by rw [hhdef]; linarith only [hXle]
  have hhX : h ≤ X / 2 := by linarith only [hh2, hX]
  have hp1 : (h) ^ (1 / 2 : ℝ) = 2 ^ (-(1 / 2) : ℝ) * X ^ (-(1 / 4) : ℝ) := by
    rw [hhdef, splitpt_rpow hX0, show -((1 / 2 : ℝ) / 2) = -(1 / 4) by norm_num]
  have hp2 : (h) ^ (-(1 / 2) : ℝ) = 2 ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) := by
    rw [hhdef, splitpt_rpow hX0, neg_neg, show -(-(1 / 2 : ℝ) / 2) = 1 / 4 by norm_num]
  have hh' : (-(1 / 2 : ℝ)) < 1 := by norm_num
  have hnear := near_field (p := -(1 / 2)) (X := X) (h := h) (τ := τ) (by norm_num) hX hpos hh2 hτ.le
  have hfar := far_field (p := -(1 / 2)) (τ := τ) (X := X) (h := h) (M := M) (by norm_num) hh' hτ hX0
    hpos hhX hM0 hCM
  rw [pprim_decomp (by norm_num) hτ hpos]
  -- the three terms
  have e1 : X ^ (-(3 / 4) : ℝ) * X ^ (-(1 / 4) : ℝ) = X ^ (-1 : ℝ) := rpow_prod hX0 _ _ _ (by norm_num)
  have e2 : X ^ (1 / 4 : ℝ) * X ^ (-(5 / 4) : ℝ) = X ^ (-1 : ℝ) := rpow_prod hX0 _ _ _ (by norm_num)
  have hXm : X ^ (-(3 / 2) : ℝ) ≤ X ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hX]) (by norm_num)
  have hnear' : 16 * (X / 2) ^ (-(3 / 4) : ℝ) * (h ^ (-(1 / 2 : ℝ) + 1) / (-(1 / 2 : ℝ) + 1)) =
      (32 * 2 ^ (3 / 4 : ℝ) * 2 ^ (-(1 / 2) : ℝ)) * X ^ (-1 : ℝ) := by
    rw [show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num, hp1, half_rpow_neg hX0 (3 / 4)]
    linear_combination (32 * 2 ^ (3 / 4 : ℝ) * 2 ^ (-(1 / 2) : ℝ)) * e1
  have hw : |airyLaplaceWeight (-(1 / 2)) τ h| * |airyPrimC (h - X)| ≤
      (2 ^ (1 / 2 : ℝ) * M * 2 ^ (5 / 4 : ℝ)) * X ^ (-1 : ℝ) := by
    have hw1 : |airyLaplaceWeight (-(1 / 2)) τ h| ≤ h ^ (-(1 / 2) : ℝ) := weight_le hτ.le hpos
    have hc : |airyPrimC (h - X)| ≤ M * (2 ^ (5 / 4 : ℝ) * X ^ (-(5 / 4) : ℝ)) := by
      refine (hCM (h - X)).trans (mul_le_mul_of_nonneg_left ?_ hM0)
      rw [← half_rpow_neg hX0]
      exact Real.rpow_le_rpow_of_nonpos (by linarith only [hX0])
        (by rw [abs_of_nonpos (by linarith only [hhX, hX0])]; linarith only [hhX]) (by norm_num)
    calc _ ≤ h ^ (-(1 / 2) : ℝ) * (M * (2 ^ (5 / 4 : ℝ) * X ^ (-(5 / 4) : ℝ))) :=
          mul_le_mul hw1 hc (abs_nonneg _) (Real.rpow_nonneg hpos.le _)
      _ = _ := by
        rw [hp2]
        linear_combination (2 ^ (1 / 2 : ℝ) * M * 2 ^ (5 / 4 : ℝ)) * e2
  have hfar' : (|(-(1 / 2 : ℝ))| + 1) *
        (M * (X / 2) ^ (-(5 / 4) : ℝ) * (∫ s in Ioc h (X / 2), s ^ (-(1 / 2 : ℝ) - 1)) +
          (X / 2) ^ (-(1 / 2 : ℝ) - 1) * M * I5) ≤
      ((3 / 2) * (2 * 2 ^ (5 / 4 : ℝ) * 2 ^ (1 / 2 : ℝ) * M + 2 ^ (3 / 2 : ℝ) * M * I5)) *
        X ^ (-1 : ℝ) := by
    have hm1 : (-(1 / 2 : ℝ) - 1) = -(3 / 2) := by norm_num
    rw [hm1, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), half_rpow_neg hX0 (5 / 4),
      half_rpow_neg hX0 (3 / 2)]
    have hint := integral_Ioc_rpow_neg_three_half_le hpos hhX
    rw [hp2] at hint
    have hA : 0 ≤ M * (2 ^ (5 / 4 : ℝ) * X ^ (-(5 / 4) : ℝ)) := by positivity
    have h1 : M * (2 ^ (5 / 4 : ℝ) * X ^ (-(5 / 4) : ℝ)) * (∫ s in Ioc h (X / 2), s ^ (-(3 / 2) : ℝ)) ≤
        M * (2 ^ (5 / 4 : ℝ) * X ^ (-(5 / 4) : ℝ)) * (2 * (2 ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left hint hA
    have h2 : (2 ^ (3 / 2 : ℝ) * X ^ (-(3 / 2) : ℝ)) * M * I5 ≤ (2 ^ (3 / 2 : ℝ) * X ^ (-1 : ℝ)) * M * I5 := by
      have : 0 ≤ 2 ^ (3 / 2 : ℝ) * M * I5 := by positivity
      nlinarith only [hXm, this]
    have e3 : M * (2 ^ (5 / 4 : ℝ) * X ^ (-(5 / 4) : ℝ)) * (2 * (2 ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ))) =
        (2 * 2 ^ (5 / 4 : ℝ) * 2 ^ (1 / 2 : ℝ) * M) * X ^ (-1 : ℝ) := by
      linear_combination (2 * 2 ^ (5 / 4 : ℝ) * 2 ^ (1 / 2 : ℝ) * M) * e2
    nlinarith only [h1, h2, e3]
  have hsum := (abs_add_le _ _).trans (add_le_add hnear hfar)
  linarith only [hsum, hnear', hw, hfar']

private lemma integral_Ioc_rpow_neg_half_le {h b : ℝ} (hh : 0 < h) (hb : h ≤ b) :
    (∫ s in Ioc h b, s ^ (-(1 / 2) : ℝ)) ≤ 2 * b ^ (1 / 2 : ℝ) := by
  have hb0 : 0 < b := hh.trans_le hb
  have hint : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) (Ioc 0 b) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)) (a := 0) (b := b)).1
  calc (∫ s in Ioc h b, s ^ (-(1 / 2) : ℝ)) ≤ ∫ s in Ioc (0 : ℝ) b, s ^ (-(1 / 2) : ℝ) :=
        setIntegral_mono_set hint
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact Real.rpow_nonneg hs.1.le _)
          (Eventually.of_forall (Ioc_subset_Ioc_left hh.le))
    _ = _ := by
      rw [integral_rpow_zero (by norm_num) hb0, show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num]
      ring

/-- **C14, `|∂_τ P(v,τ)| ≤ C v^{-1/2}`, in the variable `X = 2^{2/3} v`:** the derivative integral. -/
theorem pprim_X_deriv_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ X τ : ℝ, 2 ≤ X → 0 < τ → τ ≤ 1 →
    |∫ s in Ioi (0 : ℝ), airyLaplaceWeight (1 / 2) τ s * airyPrimB (s - X)| ≤
      K * X ^ (-(1 / 2) : ℝ) := by
  obtain ⟨M, hM0, hCM⟩ := airyBC_primC_dom
  have hI5 : 0 ≤ ∫ t : ℝ, (1 + |t|) ^ (-(5 / 4) : ℝ) :=
    integral_nonneg fun t => Real.rpow_nonneg (by positivity) _
  set I5 := ∫ t : ℝ, (1 + |t|) ^ (-(5 / 4) : ℝ) with hI5def
  refine ⟨32 * 2 ^ (3 / 4 : ℝ) * 2 ^ (-(3 / 2) : ℝ) / 3 + 2 ^ (-(1 / 2) : ℝ) * M * 2 ^ (5 / 4 : ℝ) +
      (3 / 2) * (2 * 2 ^ (5 / 4 : ℝ) * 2 ^ (-(1 / 2) : ℝ) * M + 2 ^ (1 / 2 : ℝ) * M * I5),
    by positivity, fun X τ hX hτ hτ1 => ?_⟩
  have hX0 : 0 < X := by linarith only [hX]
  set h : ℝ := X ^ (-(1 / 2) : ℝ) / 2 with hhdef
  have hXle : X ^ (-(1 / 2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hX]) (by norm_num)
  have hpos : 0 < h := div_pos (Real.rpow_pos_of_pos hX0 _) (by norm_num)
  have hh2 : h ≤ 1 / 2 := by rw [hhdef]; linarith only [hXle]
  have hhX : h ≤ X / 2 := by linarith only [hh2, hX]
  have hp3 : (h) ^ (3 / 2 : ℝ) = 2 ^ (-(3 / 2) : ℝ) * X ^ (-(3 / 4) : ℝ) := by
    rw [hhdef, splitpt_rpow hX0, show -((3 / 2 : ℝ) / 2) = -(3 / 4) by norm_num]
  have hp1 : (h) ^ (1 / 2 : ℝ) = 2 ^ (-(1 / 2) : ℝ) * X ^ (-(1 / 4) : ℝ) := by
    rw [hhdef, splitpt_rpow hX0, show -((1 / 2 : ℝ) / 2) = -(1 / 4) by norm_num]
  have hh' : (1 / 2 : ℝ) < 1 := by norm_num
  have hnear := near_field (p := 1 / 2) (X := X) (h := h) (τ := τ) (by norm_num) hX hpos hh2 hτ.le
  have hfar := far_field (p := 1 / 2) (τ := τ) (X := X) (h := h) (M := M) (by norm_num) hh' hτ hX0
    hpos hhX hM0 hCM
  rw [pprim_decomp (by norm_num) hτ hpos]
  have e1 : X ^ (-(3 / 4) : ℝ) * X ^ (-(3 / 4) : ℝ) = X ^ (-(3 / 2) : ℝ) :=
    rpow_prod hX0 _ _ _ (by norm_num)
  have e2 : X ^ (-(1 / 4) : ℝ) * X ^ (-(5 / 4) : ℝ) = X ^ (-(3 / 2) : ℝ) :=
    rpow_prod hX0 _ _ _ (by norm_num)
  have e3 : X ^ (-(5 / 4) : ℝ) * X ^ (1 / 2 : ℝ) = X ^ (-(3 / 4) : ℝ) :=
    rpow_prod hX0 _ _ _ (by norm_num)
  have m1 : X ^ (-(3 / 2) : ℝ) ≤ X ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hX]) (by norm_num)
  have m2 : X ^ (-(3 / 4) : ℝ) ≤ X ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hX]) (by norm_num)
  have hnear' : 16 * (X / 2) ^ (-(3 / 4) : ℝ) * (h ^ (1 / 2 + 1 : ℝ) / (1 / 2 + 1)) =
      (32 * 2 ^ (3 / 4 : ℝ) * 2 ^ (-(3 / 2) : ℝ) / 3) * X ^ (-(3 / 2) : ℝ) := by
    rw [show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num, hp3, half_rpow_neg hX0 (3 / 4)]
    linear_combination (32 * 2 ^ (3 / 4 : ℝ) * 2 ^ (-(3 / 2) : ℝ) / 3) * e1
  have hw : |airyLaplaceWeight (1 / 2) τ h| * |airyPrimC (h - X)| ≤
      (2 ^ (-(1 / 2) : ℝ) * M * 2 ^ (5 / 4 : ℝ)) * X ^ (-(3 / 2) : ℝ) := by
    have hw1 : |airyLaplaceWeight (1 / 2) τ h| ≤ h ^ (1 / 2 : ℝ) := weight_le hτ.le hpos
    have hc : |airyPrimC (h - X)| ≤ M * (2 ^ (5 / 4 : ℝ) * X ^ (-(5 / 4) : ℝ)) := by
      refine (hCM (h - X)).trans (mul_le_mul_of_nonneg_left ?_ hM0)
      rw [← half_rpow_neg hX0]
      exact Real.rpow_le_rpow_of_nonpos (by linarith only [hX0])
        (by rw [abs_of_nonpos (by linarith only [hhX, hX0])]; linarith only [hhX]) (by norm_num)
    calc _ ≤ h ^ (1 / 2 : ℝ) * (M * (2 ^ (5 / 4 : ℝ) * X ^ (-(5 / 4) : ℝ))) :=
          mul_le_mul hw1 hc (abs_nonneg _) (Real.rpow_nonneg hpos.le _)
      _ = _ := by
        rw [hp1]
        linear_combination (2 ^ (-(1 / 2) : ℝ) * M * 2 ^ (5 / 4 : ℝ)) * e2
  have hfar' : (|(1 / 2 : ℝ)| + 1) *
        (M * (X / 2) ^ (-(5 / 4) : ℝ) * (∫ s in Ioc h (X / 2), s ^ (1 / 2 - 1 : ℝ)) +
          (X / 2) ^ (1 / 2 - 1 : ℝ) * M * I5) ≤
      ((3 / 2) * (2 * 2 ^ (5 / 4 : ℝ) * 2 ^ (-(1 / 2) : ℝ) * M + 2 ^ (1 / 2 : ℝ) * M * I5)) *
        X ^ (-(1 / 2) : ℝ) := by
    have hm1 : (1 / 2 - 1 : ℝ) = -(1 / 2) := by norm_num
    rw [hm1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), half_rpow_neg hX0 (5 / 4),
      half_rpow_neg hX0 (1 / 2)]
    have hint := integral_Ioc_rpow_neg_half_le hpos hhX
    rw [half_rpow hX0] at hint
    have hA : 0 ≤ M * (2 ^ (5 / 4 : ℝ) * X ^ (-(5 / 4) : ℝ)) := by positivity
    have h1 : M * (2 ^ (5 / 4 : ℝ) * X ^ (-(5 / 4) : ℝ)) * (∫ s in Ioc h (X / 2), s ^ (-(1 / 2) : ℝ)) ≤
        M * (2 ^ (5 / 4 : ℝ) * X ^ (-(5 / 4) : ℝ)) * (2 * (2 ^ (-(1 / 2) : ℝ) * X ^ (1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hint hA
    have e4 : M * (2 ^ (5 / 4 : ℝ) * X ^ (-(5 / 4) : ℝ)) * (2 * (2 ^ (-(1 / 2) : ℝ) * X ^ (1 / 2 : ℝ))) =
        (2 * 2 ^ (5 / 4 : ℝ) * 2 ^ (-(1 / 2) : ℝ) * M) * X ^ (-(3 / 4) : ℝ) := by
      linear_combination (2 * 2 ^ (5 / 4 : ℝ) * 2 ^ (-(1 / 2) : ℝ) * M) * e3
    have h2 : 0 ≤ 2 * 2 ^ (5 / 4 : ℝ) * 2 ^ (-(1 / 2) : ℝ) * M := by positivity
    have h3 : (2 * 2 ^ (5 / 4 : ℝ) * 2 ^ (-(1 / 2) : ℝ) * M) * X ^ (-(3 / 4) : ℝ) ≤
        (2 * 2 ^ (5 / 4 : ℝ) * 2 ^ (-(1 / 2) : ℝ) * M) * X ^ (-(1 / 2) : ℝ) :=
      mul_le_mul_of_nonneg_left m2 h2
    nlinarith only [h1, e4, h3]
  have hsum := (abs_add_le _ _).trans (add_le_add hnear hfar)
  have c1 : (0 : ℝ) ≤ 32 * 2 ^ (3 / 4 : ℝ) * 2 ^ (-(3 / 2) : ℝ) / 3 := by positivity
  have c2 : 0 ≤ 2 ^ (-(1 / 2) : ℝ) * M * 2 ^ (5 / 4 : ℝ) := by positivity
  nlinarith only [hsum, hnear', hw, hfar', m1, mul_le_mul_of_nonneg_left m1 c1,
    mul_le_mul_of_nonneg_left m1 c2]

/-- **`E4c`, the variable-`τ` primitive bound** (C14 proof, TeX lines 1276-1290; `cts:Ihalf-bnds`): for `v ≥ 2`,
`τ ∈ (0, 1]`, `|P(v, τ)| ≤ C/v` and `|∂_τ P(v, τ)| ≤ C v^{-1/2}`.  Proved: one integration by parts against the second
Airy primitive `C = t B - Ai'` (split at `h = X^{-1/2}/2`), the Airy primitive decay `|B| ≤ 16 |t|^{-3/4}`,
`|C(t)| ≤ M (1+|t|)^{-5/4}`, and differentiation under the integral (`hasDerivAt_pprim`). -/
theorem e4c : E4c := by
  obtain ⟨K1, hK1, h1⟩ := pprim_X_bound
  obtain ⟨K2, hK2, h2⟩ := pprim_X_deriv_bound
  have hk : (1 : ℝ) ≤ 2 ^ (2 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hkpos : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := by positivity
  refine ⟨max K1 K2 + 1, by positivity, fun v τ hv hτ hτ1 => ⟨?_, ?_⟩⟩
  · have hv0 : 0 < v := by linarith only [hv]
    have hX : 2 ≤ 2 ^ (2 / 3 : ℝ) * v := by nlinarith only [hk, hv]
    have h := h1 _ τ hX hτ hτ1
    have hinv : ((2 : ℝ) ^ (2 / 3 : ℝ) * v) ^ (-1 : ℝ) ≤ v⁻¹ := by
      rw [Real.rpow_neg_one]
      exact inv_anti₀ hv0 (by nlinarith only [hk, hv0])
    change |∫ s in Ioi (0 : ℝ), airyLaplaceWeight (-(1 / 2)) τ s * airyPrimB (s - 2 ^ (2 / 3 : ℝ) * v)| ≤ _
    refine h.trans ?_
    calc K1 * ((2 : ℝ) ^ (2 / 3 : ℝ) * v) ^ (-1 : ℝ) ≤ (max K1 K2 + 1) * v⁻¹ :=
          mul_le_mul (by linarith only [le_max_left K1 K2]) hinv (by positivity) (by positivity)
      _ = _ := by rw [div_eq_mul_inv]
  · have hv0 : 0 < v := by linarith only [hv]
    have hX : 2 ≤ 2 ^ (2 / 3 : ℝ) * v := by nlinarith only [hk, hv]
    have h := h2 _ τ hX hτ hτ1
    rw [(hasDerivAt_pprim v (show -(2 / 3 : ℝ) < τ by linarith only [hτ])).deriv, abs_neg]
    have hinv : ((2 : ℝ) ^ (2 / 3 : ℝ) * v) ^ (-(1 / 2) : ℝ) ≤ v ^ (-(1 / 2) : ℝ) := by
      rw [Real.mul_rpow hkpos.le hv0.le]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hv0.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num))
    refine h.trans ?_
    calc K2 * ((2 : ℝ) ^ (2 / 3 : ℝ) * v) ^ (-(1 / 2) : ℝ) ≤ (max K1 K2 + 1) * v ^ (-(1 / 2) : ℝ) :=
          mul_le_mul (by linarith only [le_max_right K1 K2]) hinv (by positivity) (by positivity)
      _ = _ := rfl

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.e4c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e4c

end FormalResearch.ModularBootstrap.FiveTerm
