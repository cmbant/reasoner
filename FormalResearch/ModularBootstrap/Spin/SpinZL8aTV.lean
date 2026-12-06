/-
Copyright (c) 2026 FormalResearch Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalResearch Contributors
-/
module

public import FormalResearch.ModularBootstrap.Spin.SpinZL8aNorm
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Corollary L.8a, Part (d): Total-Variation Convergence of Pushforward Measures

This module proves Part (d) of Corollary L.8a (`spinnotes:L8a`, lines 1404–1407 and 1546–1554 of
`CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`): under the rescaled energy map
`ũ(p) = (κ_* a_n - (p.1 + p.2)) / s_{a_n}`, the pushforwards of the signed measures
`Φ_n dμ_+` and the probability measures `|Φ_n| dμ_+` converge in total variation to
`G_Ai(u) du / A_*` and `|G_Ai(u)| du / A_*`, respectively.

## Strategy

1. **Set-indexed 2D-to-1D window dictionary**: using `setIntegral_nuTildeV_weighted_spin_le`
   (which already accepts an arbitrary measurable energy set `S : Set ℝ`) together with the
   affine change of variables `E = κ_* a - s_a u`, we relate the integral of `p_{n,R} H_n`
   (resp. `p_{n,R} |H_n|`) over `airyU a ⁻¹' A ∩ l8aS10 a` to `2 ∫_{A ∩ [-R, R]} (𝓗_n u).re`
   (resp. `2 ∫_{A ∩ [-R, R]} ∑ ω_j ‖H̃_j u‖`), with an error `δ * (M_abs / c_lo)` completely
   independent of `MeasurableSet A`.
2. **Uniform-in-`A` transfer to `Φ_n dμ_+` and `|Φ_n| dμ_+`**: a 5-term telescope bounds the
   difference between `∫_{airyU⁻¹ A} Φ_n dμ_+` and `∫_{airyU⁻¹ A ∩ S10} p_{n,R} H_n dν̃_V`
   (and the absolute analogue) by global error integrals (`B_eff`, `t > 10a`, `diffV`,
   `L.5` shift error `|H_n - Φ_n|`, and omitted mass `(1 - p_{n,R}) |H_n|`), all independent
   of `A`.
3. **Compact `L¹` convergence + Airy tail → total-variation convergence**: combining the
   set-indexed dictionary, Part (b) (`spinZ_L8a_tightness`), Part (c)
   (`spinZ_L8a_norm_and_convergence`), and the integrable tail of `airyExtremal` yields
   uniform convergence over all measurable `A : Set ℝ`, and hence convergence of
   `SignedMeasure.totalVariation Set.univ` to `0` via Jordan decomposition.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set FormalResearch.Special
open scoped ENNReal NNReal BigOperators

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-! ### Section 1: Pushforward and limit signed measures, total variation helper -/

/-- Rescaled Airy energy map `ũ(p) = (κ_* a - (p.1 + p.2)) / s_a` (`spinnotes:L8a`, line 1404). -/
noncomputable def airyU (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  (kappaStar * a - (p.1 + p.2)) / airyScale a

lemma continuous_airyU (a : ℝ) : Continuous (airyU a) := by
  unfold airyU; fun_prop

lemma measurable_airyU (a : ℝ) : Measurable (airyU a) :=
  (continuous_airyU a).measurable

/-- Pushforward of the signed measure `Φ dμ_+` under `ũ = (κ_* a - t) / s_a`
(`spinnotes:L8a`, line 1405). -/
noncomputable def l8aSignedPushforward (a : ℝ) (Φ : ℝ × ℝ → ℝ) : SignedMeasure ℝ :=
  ((muPlus a).withDensityᵥ (spinEvalT Φ)).map (airyU a)

/-- Pushforward of the absolute (probability) measure `|Φ| dμ_+` under `ũ = (κ_* a - t) / s_a`,
as a `SignedMeasure` (`spinnotes:L8a`, line 1406). -/
noncomputable def l8aAbsPushforward (a : ℝ) (Φ : ℝ × ℝ → ℝ) : SignedMeasure ℝ :=
  ((muPlus a).withDensityᵥ (fun p => |spinEvalT Φ p|)).map (airyU a)

/-- Limiting signed Airy measure `G_Ai(u) du / A_*` (`spinnotes:L8a`, line 1407). -/
noncomputable def l8aSignedLimit : SignedMeasure ℝ :=
  volume.withDensityᵥ (fun u : ℝ => (airyExtremal (u : ℂ)).re / airyExtremalL1)

/-- Limiting probability Airy measure `|G_Ai(u)| du / A_*` as a `SignedMeasure`
(`spinnotes:L8a`, line 1407). -/
noncomputable def l8aAbsLimit : SignedMeasure ℝ :=
  volume.withDensityᵥ (fun u : ℝ => ‖airyExtremal (u : ℂ)‖ / airyExtremalL1)

lemma l8aSignedPushforward_apply {a : ℝ} {Φ : ℝ × ℝ → ℝ}
    (hint : Integrable (spinEvalT Φ) (muPlus a)) {A : Set ℝ} (hA : MeasurableSet A) :
    l8aSignedPushforward a Φ A = ∫ p in airyU a ⁻¹' A, spinEvalT Φ p ∂(muPlus a) := by
  unfold l8aSignedPushforward
  rw [VectorMeasure.map_apply _ (measurable_airyU a) hA,
    withDensityᵥ_apply hint ((measurable_airyU a) hA)]

lemma l8aAbsPushforward_apply {a : ℝ} {Φ : ℝ × ℝ → ℝ}
    (hint : Integrable (fun p => |spinEvalT Φ p|) (muPlus a)) {A : Set ℝ} (hA : MeasurableSet A) :
    l8aAbsPushforward a Φ A = ∫ p in airyU a ⁻¹' A, |spinEvalT Φ p| ∂(muPlus a) := by
  unfold l8aAbsPushforward
  rw [VectorMeasure.map_apply _ (measurable_airyU a) hA,
    withDensityᵥ_apply hint ((measurable_airyU a) hA)]

lemma l8aSignedLimit_apply {A : Set ℝ} (hA : MeasurableSet A) :
    l8aSignedLimit A = ∫ u in A, (airyExtremal (u : ℂ)).re / airyExtremalL1 := by
  unfold l8aSignedLimit
  exact withDensityᵥ_apply (integrable_airyExtremal_real.re.div_const airyExtremalL1) hA

lemma l8aAbsLimit_apply {A : Set ℝ} (hA : MeasurableSet A) :
    l8aAbsLimit A = ∫ u in A, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1 := by
  unfold l8aAbsLimit
  exact withDensityᵥ_apply (integrable_airyExtremal_real.norm.div_const airyExtremalL1) hA

/-- Total variation bound from a uniform bound over measurable sets via Jordan decomposition. -/
lemma signedMeasure_totalVariation_univ_le (σ : SignedMeasure ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ A : Set ℝ, MeasurableSet A → |σ A| ≤ ε) :
    σ.totalVariation Set.univ ≤ ENNReal.ofReal (2 * ε) := by
  obtain ⟨i, hi₁, hi₂, hi₃, hpos, hneg⟩ := σ.toJordanDecomposition_spec
  rw [SignedMeasure.totalVariation, add_apply, hpos, hneg,
    SignedMeasure.toMeasureOfZeroLE_apply _ hi₂ hi₁ MeasurableSet.univ,
    SignedMeasure.toMeasureOfLEZero_apply _ hi₃ hi₁.compl MeasurableSet.univ]
  have h1 : σ (i ∩ Set.univ) ≤ ε := by
    rw [Set.inter_univ]; exact (le_abs_self _).trans (h i hi₁)
  have h2 : -σ (iᶜ ∩ Set.univ) ≤ ε := by
    rw [Set.inter_univ]; exact (neg_le_abs _).trans (h iᶜ hi₁.compl)
  calc _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := by
        refine add_le_add ?_ ?_
        · rw [← ENNReal.ofReal_eq_coe_nnreal]; exact ENNReal.ofReal_le_ofReal h1
        · rw [← ENNReal.ofReal_eq_coe_nnreal]; exact ENNReal.ofReal_le_ofReal h2
    _ = ENNReal.ofReal (2 * ε) := by rw [← ENNReal.ofReal_add hε hε, two_mul]

/-- Total variation convergence to `0` from uniform-over-measurable-sets convergence. -/
lemma tendsto_totalVariation_zero_of_uniform {σ : ℕ → SignedMeasure ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ A : Set ℝ, MeasurableSet A → |σ n A| ≤ ε) :
    Tendsto (fun n => (σ n).totalVariation Set.univ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases htop : δ = ⊤
  · subst htop; exact Eventually.of_forall fun _ => le_top
  · set ε : ℝ := δ.toReal / 2
    have hε : 0 < ε := half_pos (ENNReal.toReal_pos hδ.ne' htop)
    filter_upwards [h ε hε] with n hn
    calc (σ n).totalVariation Set.univ
        ≤ ENNReal.ofReal (2 * ε) := signedMeasure_totalVariation_univ_le (σ n) hε.le hn
      _ = ENNReal.ofReal δ.toReal := by congr 1; dsimp only [ε]; ring
      _ = δ := ENNReal.ofReal_toReal htop

/-! ### Section 2: Set-indexed affine energy change of variables and 2D-to-1D window dictionary -/

private lemma continuousOn_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert k s hk ih =>
    have h1 : (fun x => ∑ i ∈ insert k s, f i x) = fun x => f k x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hk
    rw [h1]
    exact (hf k (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {U : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) U) :
    ∫ u in U, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in U, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have h1 : (fun u => ∑ i ∈ insert k s, f i u) = fun u => f k u + ∑ i ∈ s, f i u := by
      ext u; exact Finset.sum_insert hk
    have hrest : IntegrableOn (fun u => ∑ i ∈ s, f i u) U := by
      have hs : ∀ i ∈ s, IntegrableOn (f i) U := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      clear h1 ih hk hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k' s' hk' ih' =>
        have h2 : (fun u => ∑ i ∈ insert k' s', f i u) = fun u => f k' u + ∑ i ∈ s', f i u := by
          ext u; exact Finset.sum_insert hk'
        rw [h2]
        exact (hs k' (Finset.mem_insert_self _ _)).add
          (ih' fun i hi => hs i (Finset.mem_insert_of_mem hi))
    rw [h1, integral_add (hf k (Finset.mem_insert_self _ _)) hrest,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert hk]

private lemma natAbs_round_le_of_abs_le' {x : ℝ} {J : ℕ} (hx : |x| ≤ (J : ℝ)) :
    (round x).natAbs ≤ J := by
  have h1 := abs_le.1 hx
  have hup : round x ≤ (J : ℤ) := by
    rw [round_eq, Int.floor_le_iff]; push_cast; linarith
  have hlo : -(J : ℤ) ≤ round x := by
    rw [round_eq, Int.le_floor]; push_cast; linarith
  have habs : |round x| ≤ (J : ℤ) := abs_le.2 ⟨hlo, hup⟩
  omega

/-- Affine change of variables `E = κ_* a - s_a u` for an arbitrary measurable set `A ⊆ ℝ`
intersected with `Icc (-R) R`, when `(j : ℝ) < κ_* a - s_a R`. -/
private lemma setIntegral_energy_change_inter_Icc {a : ℝ} (ha : 0 < a) {j : ℕ} {R : ℝ}
    (hjR : (j : ℝ) < kappaStar * a - airyScale a * R) {A : Set ℝ} (hA : MeasurableSet A)
    (φ : ℝ → ℝ) :
    ∫ E in Ioi (j : ℝ) ∩ {E : ℝ | (kappaStar * a - E) / airyScale a ∈ A ∩ Icc (-R) R}, φ E =
      airyScale a * ∫ u in A ∩ Icc (-R) R, φ (kappaStar * a - airyScale a * u) := by
  have hs : 0 < airyScale a := airyScale_pos ha
  set U : Set ℝ := A ∩ Icc (-R) R
  have hU : MeasurableSet U := hA.inter measurableSet_Icc
  set S : Set ℝ := {E : ℝ | (kappaStar * a - E) / airyScale a ∈ U}
  have hS : MeasurableSet S := by
    have hm : Measurable (fun E : ℝ => (kappaStar * a - E) / airyScale a) := by fun_prop
    exact hm hU
  have hIS : Ioi (j : ℝ) ∩ S = S := by
    refine Set.inter_eq_right.2 fun E hE => ?_
    have huR : (kappaStar * a - E) / airyScale a ≤ R := hE.2.2
    have hEge : kappaStar * a - airyScale a * R ≤ E := by
      have := (div_le_iff₀ hs).1 huR
      linarith
    exact lt_of_lt_of_le hjR hEge
  rw [hIS, ← MeasureTheory.integral_indicator hS, ← MeasureTheory.integral_indicator hU]
  have h1 : ∫ E : ℝ, S.indicator φ E =
      ∫ t : ℝ, S.indicator φ (kappaStar * a - t) :=
    (MeasureTheory.integral_sub_left_eq_self (S.indicator φ) volume (kappaStar * a)).symm
  have h2 : ∫ u : ℝ, S.indicator φ (kappaStar * a - airyScale a * u) =
      |(airyScale a)⁻¹| • ∫ t : ℝ, S.indicator φ (kappaStar * a - t) :=
    Measure.integral_comp_mul_left (fun t => S.indicator φ (kappaStar * a - t)) (airyScale a)
  have hind : (fun u : ℝ => S.indicator φ (kappaStar * a - airyScale a * u)) =
      U.indicator (fun u => φ (kappaStar * a - airyScale a * u)) := by
    ext u
    have hmem : kappaStar * a - airyScale a * u ∈ S ↔ u ∈ U := by
      change (kappaStar * a - (kappaStar * a - airyScale a * u)) / airyScale a ∈ U ↔ u ∈ U
      have hsimp : (kappaStar * a - (kappaStar * a - airyScale a * u)) / airyScale a = u := by
        field_simp [hs.ne']; ring
      rw [hsimp]
    by_cases hu : u ∈ U
    · rw [Set.indicator_of_mem (hmem.2 hu), Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem (mt hmem.1 hu), Set.indicator_of_notMem hu]
  rw [hind, smul_eq_mul, abs_of_pos (inv_pos.2 hs)] at h2
  rw [h1]
  have h3 : airyScale a * ((airyScale a)⁻¹ * ∫ t : ℝ, S.indicator φ (kappaStar * a - t)) =
      ∫ t : ℝ, S.indicator φ (kappaStar * a - t) := by
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  rw [h2, h3]

/-- **Set-indexed signed window dictionary (`spinnotes:L8a`, lines 1546–1548):**
for any measurable `A : Set ℝ`, the difference between
`∫_{airyU⁻¹ A ∩ l8aWindow} χ * H_n dν̃_V` and `2 ∫_{A ∩ [-R, R]} (rowSum ...).re`
is bounded by `δ * (M_abs / c_lo)`, uniformly in `A`. -/
lemma l8a_slice_window_signed_set_sub_le {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ}
    (hΦ : SpinTestClass a Φ) (N M J₁ : ℕ) {R M_abs c_lo δ : ℝ}
    (hR0 : 0 ≤ R) (hM0 : 0 ≤ M_abs) (hclo : 0 < c_lo) (hδ0 : 0 ≤ δ)
    (hJ1κ : (J₁ : ℝ) ≤ kappaStar * a)
    (hER : (J₁ : ℝ) < kappaStar * a - airyScale a * R)
    (hEhi : kappaStar * a + airyScale a * R ≤ 10 * a)
    {χ : ℕ → ℝ} (hχ0 : ∀ j, 0 ≤ χ j) (hχ_le1 : ∀ j ≤ J₁, χ j ≤ 1)
    (hcardy_R : ∀ j ≤ J₁, ∀ u ∈ Icc (-R) R, c_lo ≤ cardySliceRatio a j u ∧ |cardySliceRatio a j u - 1| ≤ δ)
    (habs : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) ≤ ENNReal.ofReal M_abs)
    {A : Set ℝ} (hA : MeasurableSet A) :
    |∫ p in airyU a ⁻¹' A ∩ l8aWindow a R J₁,
        χ (round (p.1 - p.2)).natAbs * nuTildeHn a (spinEvalT Φ) N M p ∂(nuTildeV a) -
      2 * ∫ u in A ∩ Icc (-R) R,
        (rowSum (J₁ + 1) (fun j => airyW j * χ j) (fun j => airyHShifted a Φ N M j 0) (u : ℂ)).re| ≤
      δ * (M_abs / c_lo) := by
  have ha0 : 0 < a := by linarith
  have hs : 0 < airyScale a := airyScale_pos ha0
  have hR_nn : -R ≤ R := by linarith
  set U : Set ℝ := A ∩ Icc (-R) R
  have hU : MeasurableSet U := hA.inter measurableSet_Icc
  set S : Set ℝ := {E : ℝ | (kappaStar * a - E) / airyScale a ∈ U}
  have hS : MeasurableSet S :=
    (show Measurable (fun E : ℝ => (kappaStar * a - E) / airyScale a) by fun_prop) hU
  have hdom : airyU a ⁻¹' A ∩ l8aWindow a R J₁ =
      {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₁ : ℝ)} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, l8aWindow, Set.mem_ofPred_eq, S, U, airyU,
      Set.mem_Icc]
    constructor
    · rintro ⟨hpA, ⟨hlo, hhi⟩, hsp⟩
      refine ⟨⟨hpA, ?_, ?_⟩, hsp⟩
      · rw [le_div_iff₀ hs]; linarith
      · rw [div_le_iff₀ hs]; linarith
    · rintro ⟨⟨hpA, hlo, hhi⟩, hsp⟩
      refine ⟨hpA, ⟨?_, ?_⟩, hsp⟩
      · have := (div_le_iff₀ hs).1 hhi; linarith
      · have := (le_div_iff₀ hs).1 hlo; linarith
  have hF_meas : Measurable (spinEvalT Φ) := (continuous_spinEvalT hΦ).measurable
  have hH_meas : Measurable (nuTildeHn a (spinEvalT Φ) N M) := measurable_nuTildeHn a N M hF_meas
  have hχ_meas : Measurable (fun p : ℝ × ℝ => χ (round (p.1 - p.2)).natAbs) := by
    have hr : Measurable (fun p : ℝ × ℝ => round (p.1 - p.2)) := by
      simp only [round_eq]
      exact Int.measurable_floor.comp ((measurable_fst.sub measurable_snd).add_const _)
    exact (Measurable.of_discrete (f := fun n : ℤ => χ n.natAbs)).comp hr
  have hint : IntegrableOn (fun p : ℝ × ℝ =>
      χ (round (p.1 - p.2)).natAbs * nuTildeHn a (spinEvalT Φ) N M p)
      {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₁ : ℝ)} (nuTildeV a) := by
    refine ⟨(hχ_meas.mul hH_meas).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hsub10 : {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₁ : ℝ)} ⊆
        {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a} := by
      intro p hp
      rw [← hdom] at hp
      show p.1 + p.2 ≤ 10 * a
      linarith [hp.2.1.2]
    calc ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₁ : ℝ)},
            ‖χ (round (p.1 - p.2)).natAbs * nuTildeHn a (spinEvalT Φ) N M p‖ₑ ∂(nuTildeV a)
        ≤ ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₁ : ℝ)},
            ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) := by
          refine setLIntegral_mono_ae
            (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hH_meas)).aemeasurable ?_
          refine ae_of_all _ fun p hp => ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hχ0 _)]
          have hle1 : χ (round (p.1 - p.2)).natAbs ≤ 1 :=
            hχ_le1 _ (natAbs_round_le_of_abs_le' hp.2)
          exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) hle1)
      _ ≤ ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
            ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) :=
          lintegral_mono_set hsub10
      _ ≤ ENNReal.ofReal M_abs := habs
      _ < ⊤ := ENNReal.ofReal_lt_top
  have h2D_1D : ∫ p in airyU a ⁻¹' A ∩ l8aWindow a R J₁,
        χ (round (p.1 - p.2)).natAbs * nuTildeHn a (spinEvalT Φ) N M p ∂(nuTildeV a) =
      2 * ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
        ∫ u in U, cardySliceRatio a j u * (airyHShifted a Φ N M j 0 (u : ℂ)).re := by
    rw [hdom, (setIntegral_nuTildeV_weighted_spin_le ha hS J₁ hχ0 hH_meas
      (fun J E _ => nuTildeHn_sliceMap_neg a _ N M J E) hint).2]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : (j : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjκ : (j : ℝ) ≤ kappaStar * a := hjle.trans hJ1κ
    have hjR : (j : ℝ) < kappaStar * a - airyScale a * R := lt_of_le_of_lt hjle hER
    congr 1
    rw [setIntegral_energy_change_inter_Icc ha0 hjR hA, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun hU fun u hu => ?_
    have hEu : (j : ℝ) ≤ kappaStar * a - airyScale a * u := by
      have := mul_le_mul_of_nonneg_left hu.2.2 hs.le; linarith
    have h1 := nuTildeHn_sliceMap_mul_dens_eq ha0 hΦ N M j hjκ hEu
    linarith [show airyScale a * (nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u)) *
        nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) =
      nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u)) *
        (airyScale a * nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) by ring]
  have hcont_re : ∀ j ∈ Finset.range (J₁ + 1),
      ContinuousOn (fun u : ℝ => (airyHShifted a Φ N M j 0 (u : ℂ)).re) (Icc (-R) R) := fun j hj => by
    have hjr : (j : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact Complex.continuous_re.comp_continuousOn
      (continuousOn_airyHShifted_real ha0 hΦ N M j (hjr.trans hJ1κ) (lt_of_le_of_lt hjr hER).le)
  have hrow_re : ∫ u in U,
        (rowSum (J₁ + 1) (fun j => airyW j * χ j) (fun j => airyHShifted a Φ N M j 0) (u : ℂ)).re =
      ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
        ∫ u in U, (airyHShifted a Φ N M j 0 (u : ℂ)).re := by
    have hpt_re : ∀ u : ℝ,
        (rowSum (J₁ + 1) (fun j => airyW j * χ j) (fun j => airyHShifted a Φ N M j 0) (u : ℂ)).re =
        ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) * (airyHShifted a Φ N M j 0 (u : ℂ)).re := by
      intro u; unfold rowSum; simp [Complex.re_sum, Complex.mul_re]
    simp_rw [hpt_re]
    rw [setIntegral_finset_sum_aux _ fun j hj =>
      (((hcont_re j hj).integrableOn_Icc).mono_set Set.inter_subset_right).const_mul _]
    refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hl1 := (l8_slice_l1_le ha hΦ N M J₁ hR_nn hM0 hclo hJ1κ hER
    (by linarith : kappaStar * a - airyScale a * (-R) ≤ 10 * a) hχ0 hχ_le1
    (fun j hj u hu => (hcardy_R j hj u hu).1) habs).1
  rw [h2D_1D, hrow_re, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    ← Finset.sum_sub_distrib]
  have hsum_le : |∑ j ∈ Finset.range (J₁ + 1),
        (((airyW j * χ j) * ∫ u in U, cardySliceRatio a j u * (airyHShifted a Φ N M j 0 (u : ℂ)).re) -
          ((airyW j * χ j) * ∫ u in U, (airyHShifted a Φ N M j 0 (u : ℂ)).re))| ≤
      δ * ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
        ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjle : j ≤ J₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjr : (j : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast hjle
    have hcontH := continuousOn_airyHShifted_real (c := -R) ha0 hΦ N M j (hjr.trans hJ1κ)
      (lt_of_le_of_lt hjr hER).le
    have hcontR := continuousOn_cardySliceRatio (c := -R) ha j (lt_of_le_of_lt hjr hER)
    have hI_re : IntegrableOn (fun u : ℝ => (airyHShifted a Φ N M j 0 (u : ℂ)).re) U :=
      (hcont_re j hj).integrableOn_Icc.mono_set Set.inter_subset_right
    have hI_R : IntegrableOn (fun u : ℝ => cardySliceRatio a j u *
        (airyHShifted a Φ N M j 0 (u : ℂ)).re) U :=
      (hcontR.mul (hcont_re j hj)).integrableOn_Icc.mono_set Set.inter_subset_right
    have hI_norm_Icc : IntegrableOn (fun u : ℝ => δ * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) (Icc (-R) R) :=
      (hcontH.norm.integrableOn_Icc).const_mul δ
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (airyW_nonneg j) (hχ0 j)),
      ← integral_sub hI_R hI_re,
      show δ * ((airyW j * χ j) * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) =
        (airyW j * χ j) * (δ * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (airyW_nonneg j) (hχ0 j))
    calc |∫ u in U, (cardySliceRatio a j u * (airyHShifted a Φ N M j 0 (u : ℂ)).re -
            (airyHShifted a Φ N M j 0 (u : ℂ)).re)|
        ≤ ∫ u in U, |cardySliceRatio a j u * (airyHShifted a Φ N M j 0 (u : ℂ)).re -
            (airyHShifted a Φ N M j 0 (u : ℂ)).re| := abs_integral_le_integral_abs
      _ ≤ ∫ u in U, δ * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
          refine setIntegral_mono_on (hI_R.sub hI_re).abs (hI_norm_Icc.mono_set Set.inter_subset_right)
            hU fun u hu => ?_
          rw [show cardySliceRatio a j u * (airyHShifted a Φ N M j 0 (u : ℂ)).re -
              (airyHShifted a Φ N M j 0 (u : ℂ)).re =
              (cardySliceRatio a j u - 1) * (airyHShifted a Φ N M j 0 (u : ℂ)).re by ring, abs_mul]
          exact mul_le_mul (hcardy_R j hjle u hu.2).2 (Complex.abs_re_le_norm _) (abs_nonneg _) hδ0
      _ ≤ ∫ u in Icc (-R) R, δ * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ :=
          setIntegral_mono_set hI_norm_Icc
            (Eventually.of_forall fun _ => mul_nonneg hδ0 (norm_nonneg _))
            (Eventually.of_forall Set.inter_subset_right)
      _ = δ * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
          rw [integral_const_mul, intervalIntegral.integral_of_le hR_nn,
            MeasureTheory.integral_Icc_eq_integral_Ioc]
  calc 2 * |∑ j ∈ Finset.range (J₁ + 1), _|
      ≤ 2 * (δ * ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
          ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ ≤ 2 * (δ * (M_abs / (2 * c_lo))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl1 hδ0) (by norm_num)
    _ = δ * (M_abs / c_lo) := by field_simp [hclo.ne']

/-- **Set-indexed absolute window dictionary (`spinnotes:L8a`, lines 1548–1550):**
for any measurable `A : Set ℝ`, the difference between
`∫_{airyU⁻¹ A ∩ l8aWindow} χ * |H_n| dν̃_V` and
`2 ∫_{A ∩ [-R, R]} ∑_{j ≤ J₁} (airyW j * χ j) * ‖H̃_j u‖`
is bounded by `δ * (M_abs / c_lo)`, uniformly in `A`. -/
lemma l8a_slice_window_abs_set_sub_le {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ}
    (hΦ : SpinTestClass a Φ) (N M J₁ : ℕ) {R M_abs c_lo δ : ℝ}
    (hR0 : 0 ≤ R) (hM0 : 0 ≤ M_abs) (hclo : 0 < c_lo) (hδ0 : 0 ≤ δ)
    (hJ1κ : (J₁ : ℝ) ≤ kappaStar * a)
    (hER : (J₁ : ℝ) < kappaStar * a - airyScale a * R)
    (hEhi : kappaStar * a + airyScale a * R ≤ 10 * a)
    {χ : ℕ → ℝ} (hχ0 : ∀ j, 0 ≤ χ j) (hχ_le1 : ∀ j ≤ J₁, χ j ≤ 1)
    (hcardy_R : ∀ j ≤ J₁, ∀ u ∈ Icc (-R) R, c_lo ≤ cardySliceRatio a j u ∧ |cardySliceRatio a j u - 1| ≤ δ)
    (habs : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) ≤ ENNReal.ofReal M_abs)
    {A : Set ℝ} (hA : MeasurableSet A) :
    |∫ p in airyU a ⁻¹' A ∩ l8aWindow a R J₁,
        χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) -
      2 * ∫ u in A ∩ Icc (-R) R,
        ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖| ≤
      δ * (M_abs / c_lo) := by
  have ha0 : 0 < a := by linarith
  have hs : 0 < airyScale a := airyScale_pos ha0
  have hR_nn : -R ≤ R := by linarith
  set U : Set ℝ := A ∩ Icc (-R) R
  have hU : MeasurableSet U := hA.inter measurableSet_Icc
  set S : Set ℝ := {E : ℝ | (kappaStar * a - E) / airyScale a ∈ U}
  have hS : MeasurableSet S :=
    (show Measurable (fun E : ℝ => (kappaStar * a - E) / airyScale a) by fun_prop) hU
  have hdom : airyU a ⁻¹' A ∩ l8aWindow a R J₁ =
      {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₁ : ℝ)} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, l8aWindow, Set.mem_ofPred_eq, S, U, airyU,
      Set.mem_Icc]
    constructor
    · rintro ⟨hpA, ⟨hlo, hhi⟩, hsp⟩
      refine ⟨⟨hpA, ?_, ?_⟩, hsp⟩
      · rw [le_div_iff₀ hs]; linarith
      · rw [div_le_iff₀ hs]; linarith
    · rintro ⟨⟨hpA, hlo, hhi⟩, hsp⟩
      refine ⟨hpA, ⟨?_, ?_⟩, hsp⟩
      · have := (div_le_iff₀ hs).1 hhi; linarith
      · have := (le_div_iff₀ hs).1 hlo; linarith
  have hF_meas : Measurable (spinEvalT Φ) := (continuous_spinEvalT hΦ).measurable
  have hH_meas : Measurable (nuTildeHn a (spinEvalT Φ) N M) := measurable_nuTildeHn a N M hF_meas
  have hHabs_meas : Measurable (fun p => |nuTildeHn a (spinEvalT Φ) N M p|) :=
    continuous_abs.measurable.comp hH_meas
  have hχ_meas : Measurable (fun p : ℝ × ℝ => χ (round (p.1 - p.2)).natAbs) := by
    have hr : Measurable (fun p : ℝ × ℝ => round (p.1 - p.2)) := by
      simp only [round_eq]
      exact Int.measurable_floor.comp ((measurable_fst.sub measurable_snd).add_const _)
    exact (Measurable.of_discrete (f := fun n : ℤ => χ n.natAbs)).comp hr
  have hint : IntegrableOn (fun p : ℝ × ℝ =>
      χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p|)
      {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₁ : ℝ)} (nuTildeV a) := by
    refine ⟨(hχ_meas.mul hHabs_meas).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hsub10 : {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₁ : ℝ)} ⊆
        {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a} := by
      intro p hp
      rw [← hdom] at hp
      show p.1 + p.2 ≤ 10 * a
      linarith [hp.2.1.2]
    calc ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₁ : ℝ)},
            ‖χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p|‖ₑ ∂(nuTildeV a)
        ≤ ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₁ : ℝ)},
            ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) := by
          refine setLIntegral_mono_ae (ENNReal.measurable_ofReal.comp hHabs_meas).aemeasurable ?_
          refine ae_of_all _ fun p hp => ?_
          rw [Real.eNorm_eq_ofReal (mul_nonneg (hχ0 _) (abs_nonneg _))]
          have hle1 : χ (round (p.1 - p.2)).natAbs ≤ 1 :=
            hχ_le1 _ (natAbs_round_le_of_abs_le' hp.2)
          exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) hle1)
      _ ≤ ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
            ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) :=
          lintegral_mono_set hsub10
      _ ≤ ENNReal.ofReal M_abs := habs
      _ < ⊤ := ENNReal.ofReal_lt_top
  have h2D_1D : ∫ p in airyU a ⁻¹' A ∩ l8aWindow a R J₁,
        χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) =
      2 * ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
        ∫ u in U, cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
    rw [hdom, (setIntegral_nuTildeV_weighted_spin_le ha hS J₁ hχ0 hHabs_meas
      (fun J E _ => by rw [nuTildeHn_sliceMap_neg]) hint).2]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : (j : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjκ : (j : ℝ) ≤ kappaStar * a := hjle.trans hJ1κ
    have hjR : (j : ℝ) < kappaStar * a - airyScale a * R := lt_of_le_of_lt hjle hER
    congr 1
    rw [setIntegral_energy_change_inter_Icc ha0 hjR hA, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun hU fun u hu => ?_
    have hEu : (j : ℝ) ≤ kappaStar * a - airyScale a * u := by
      have := mul_le_mul_of_nonneg_left hu.2.2 hs.le; linarith
    have h1 := abs_nuTildeHn_sliceMap_mul_dens_eq ha0 hΦ N M j hjκ hEu
    linarith [show airyScale a * (|nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))| *
        nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) =
      |nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))| *
        (airyScale a * nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) by ring]
  have hcont_norm : ∀ j ∈ Finset.range (J₁ + 1),
      ContinuousOn (fun u : ℝ => ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) (Icc (-R) R) := fun j hj => by
    have hjr : (j : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (continuousOn_airyHShifted_real ha0 hΦ N M j (hjr.trans hJ1κ) (lt_of_le_of_lt hjr hER).le).norm
  have hrow_abs : ∫ u in U,
        ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ =
      ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
        ∫ u in U, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
    rw [setIntegral_finset_sum_aux _ fun j hj =>
      (((hcont_norm j hj).integrableOn_Icc).mono_set Set.inter_subset_right).const_mul _]
    refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hl1 := (l8_slice_l1_le ha hΦ N M J₁ hR_nn hM0 hclo hJ1κ hER
    (by linarith : kappaStar * a - airyScale a * (-R) ≤ 10 * a) hχ0 hχ_le1
    (fun j hj u hu => (hcardy_R j hj u hu).1) habs).1
  rw [h2D_1D, hrow_abs, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    ← Finset.sum_sub_distrib]
  have hsum_le : |∑ j ∈ Finset.range (J₁ + 1),
        (((airyW j * χ j) * ∫ u in U, cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) -
          ((airyW j * χ j) * ∫ u in U, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖))| ≤
      δ * ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
        ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjle : j ≤ J₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjr : (j : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast hjle
    have hcontR := continuousOn_cardySliceRatio (c := -R) ha j (lt_of_le_of_lt hjr hER)
    have hI_n : IntegrableOn (fun u : ℝ => ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) U :=
      (hcont_norm j hj).integrableOn_Icc.mono_set Set.inter_subset_right
    have hI_R : IntegrableOn (fun u : ℝ => cardySliceRatio a j u *
        ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) U :=
      (hcontR.mul (hcont_norm j hj)).integrableOn_Icc.mono_set Set.inter_subset_right
    have hI_norm_Icc : IntegrableOn (fun u : ℝ => δ * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) (Icc (-R) R) :=
      ((hcont_norm j hj).integrableOn_Icc).const_mul δ
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (airyW_nonneg j) (hχ0 j)),
      ← integral_sub hI_R hI_n,
      show δ * ((airyW j * χ j) * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) =
        (airyW j * χ j) * (δ * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (airyW_nonneg j) (hχ0 j))
    calc |∫ u in U, (cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ -
            ‖airyHShifted a Φ N M j 0 (u : ℂ)‖)|
        ≤ ∫ u in U, |cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ -
            ‖airyHShifted a Φ N M j 0 (u : ℂ)‖| := abs_integral_le_integral_abs
      _ ≤ ∫ u in U, δ * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
          refine setIntegral_mono_on (hI_R.sub hI_n).abs (hI_norm_Icc.mono_set Set.inter_subset_right)
            hU fun u hu => ?_
          rw [show cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ -
              ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ =
              (cardySliceRatio a j u - 1) * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ by ring,
            abs_mul, abs_of_nonneg (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_right (hcardy_R j hjle u hu.2).2 (norm_nonneg _)
      _ ≤ ∫ u in Icc (-R) R, δ * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ :=
          setIntegral_mono_set hI_norm_Icc
            (Eventually.of_forall fun _ => mul_nonneg hδ0 (norm_nonneg _))
            (Eventually.of_forall Set.inter_subset_right)
      _ = δ * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
          rw [integral_const_mul, intervalIntegral.integral_of_le hR_nn,
            MeasureTheory.integral_Icc_eq_integral_Ioc]
  calc 2 * |∑ j ∈ Finset.range (J₁ + 1), _|
      ≤ 2 * (δ * ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
          ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ ≤ 2 * (δ * (M_abs / (2 * c_lo))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl1 hδ0) (by norm_num)
    _ = δ * (M_abs / c_lo) := by field_simp [hclo.ne']

/-! ### Section 3: Unified 5-term transfer from `μ_+` to the retained `ν̃_V` window -/

/-- Unified 5-term transfer bound (`spinnotes:L8a`, lines 1551–1553), holding simultaneously
for `(g, h) = (spinEvalT Φ, H_n)` and `(g, h) = (|spinEvalT Φ|, |H_n|)` uniformly over all
measurable sets `P : Set (ℝ × ℝ)`. -/
private lemma l8a_transfer_set_sub_le {a C₁ R : ℝ} (ha2 : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} {Hn g h : ℝ × ℝ → ℝ}
    (hg_abs : ∀ p, |g p| = |spinEvalT Φ p|)
    (hh_abs : ∀ p, |h p| = |Hn p|)
    (hhg : ∀ p, |h p - g p| ≤ |Hn p - spinEvalT Φ p|)
    (hg_mu : Integrable g (muPlus a))
    (hF_mu : Integrable (fun p => |spinEvalT Φ p|) (muPlus a))
    (hF_diff : Integrable (fun p => |spinEvalT Φ p|) (diffV a))
    (hg_diff : Integrable g (diffV a))
    (hsub_int : IntegrableOn (fun p => |Hn p - spinEvalT Φ p|) (l8aS10 a) (nuTildeV a))
    (hh_int : IntegrableOn h (l8aS10 a) (nuTildeV a))
    (hHn_abs : IntegrableOn (fun p => |Hn p|) (l8aS10 a) (nuTildeV a))
    {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) :
    |∫ p in P, g p ∂(muPlus a) -
      ∫ p in P ∩ l8aS10 a, l8aRetain C₁ a R p * h p ∂(nuTildeV a)| ≤
      (∫ p, |spinEvalT Φ p| ∂(narainBeff a)) +
      (∫ p in (l8aS10 a)ᶜ, |spinEvalT Φ p| ∂(nuV a)) +
      (∫ p, |spinEvalT Φ p| ∂(diffV a)) +
      (∫ p in l8aS10 a, |Hn p - spinEvalT Φ p| ∂(nuTildeV a)) +
      (∫ p in l8aS10 a, (1 - l8aRetain C₁ a R p) * |Hn p| ∂(nuTildeV a)) := by
  have hS10 : MeasurableSet (l8aS10 a) := measurableSet_l8aS10 a
  have hret_m : Measurable (l8aRetain C₁ a R) := measurable_l8aRetain C₁ a R
  -- Measure decompositions: `muPlus = nuV + narainBeff`, `nuTildeV = nuV + diffV`
  have hg_nuV : Integrable g (nuV a) := hg_mu.mono_measure (Measure.le_add_right le_rfl)
  have hg_Beff : Integrable g (narainBeff a) := hg_mu.mono_measure (Measure.le_add_left le_rfl)
  have hF_nuV : Integrable (fun p => |spinEvalT Φ p|) (nuV a) :=
    hF_mu.mono_measure (Measure.le_add_right le_rfl)
  have hF_Beff : Integrable (fun p => |spinEvalT Φ p|) (narainBeff a) :=
    hF_mu.mono_measure (Measure.le_add_left le_rfl)
  have hg_tilde : Integrable g (nuTildeV a) := by
    rw [nuTildeV_eq_add ha2]; exact hg_nuV.add_measure hg_diff
  -- Step 1: `∫_P g dμ_+ - ∫_P g dν_V = ∫_P g dB_eff`
  have h1 : |∫ p in P, g p ∂(muPlus a) - ∫ p in P, g p ∂(nuV a)| ≤
      ∫ p, |spinEvalT Φ p| ∂(narainBeff a) := by
    have hsplit : ∫ p in P, g p ∂(muPlus a) =
        (∫ p in P, g p ∂(nuV a)) + (∫ p in P, g p ∂(narainBeff a)) := by
      rw [show muPlus a = nuV a + narainBeff a from rfl, Measure.restrict_add,
        integral_add_measure hg_nuV.restrict hg_Beff.restrict]
    rw [hsplit, add_sub_cancel_left]
    calc |∫ p in P, g p ∂(narainBeff a)|
        ≤ ∫ p in P, |g p| ∂(narainBeff a) := abs_integral_le_integral_abs
      _ = ∫ p in P, |spinEvalT Φ p| ∂(narainBeff a) := by simp_rw [hg_abs]
      _ ≤ ∫ p, |spinEvalT Φ p| ∂(narainBeff a) :=
          setIntegral_le_integral hF_Beff (Eventually.of_forall fun _ => abs_nonneg _)
  -- Step 2: `∫_P g dν_V - ∫_{P ∩ S10} g dν_V = ∫_{P ∩ S10ᶜ} g dν_V`
  have h2 : |∫ p in P, g p ∂(nuV a) - ∫ p in P ∩ l8aS10 a, g p ∂(nuV a)| ≤
      ∫ p in (l8aS10 a)ᶜ, |spinEvalT Φ p| ∂(nuV a) := by
    have hunion : P = (P ∩ l8aS10 a) ∪ (P ∩ (l8aS10 a)ᶜ) := (Set.inter_union_compl P (l8aS10 a)).symm
    have hdisj : Disjoint (P ∩ l8aS10 a) (P ∩ (l8aS10 a)ᶜ) :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
    have hsplit : ∫ p in P, g p ∂(nuV a) =
        (∫ p in P ∩ l8aS10 a, g p ∂(nuV a)) + (∫ p in P ∩ (l8aS10 a)ᶜ, g p ∂(nuV a)) := by
      conv_lhs => rw [hunion]
      exact setIntegral_union hdisj (hP.inter hS10.compl) hg_nuV.restrict hg_nuV.restrict
    rw [hsplit, add_sub_cancel_left]
    calc |∫ p in P ∩ (l8aS10 a)ᶜ, g p ∂(nuV a)|
        ≤ ∫ p in P ∩ (l8aS10 a)ᶜ, |g p| ∂(nuV a) := abs_integral_le_integral_abs
      _ = ∫ p in P ∩ (l8aS10 a)ᶜ, |spinEvalT Φ p| ∂(nuV a) := by simp_rw [hg_abs]
      _ ≤ ∫ p in (l8aS10 a)ᶜ, |spinEvalT Φ p| ∂(nuV a) :=
          setIntegral_mono_set hF_nuV.restrict
            (Eventually.of_forall fun _ => abs_nonneg _)
            (Eventually.of_forall Set.inter_subset_right)
  -- Step 3: `∫_{P ∩ S10} g dν_V - ∫_{P ∩ S10} g dν̃_V = - ∫_{P ∩ S10} g d(diffV)`
  have h3 : |∫ p in P ∩ l8aS10 a, g p ∂(nuV a) - ∫ p in P ∩ l8aS10 a, g p ∂(nuTildeV a)| ≤
      ∫ p, |spinEvalT Φ p| ∂(diffV a) := by
    have hsplit : ∫ p in P ∩ l8aS10 a, g p ∂(nuTildeV a) =
        (∫ p in P ∩ l8aS10 a, g p ∂(nuV a)) + (∫ p in P ∩ l8aS10 a, g p ∂(diffV a)) := by
      rw [nuTildeV_eq_add ha2, Measure.restrict_add,
        integral_add_measure hg_nuV.restrict hg_diff.restrict]
    rw [hsplit, show (∫ p in P ∩ l8aS10 a, g p ∂(nuV a)) -
        ((∫ p in P ∩ l8aS10 a, g p ∂(nuV a)) + ∫ p in P ∩ l8aS10 a, g p ∂(diffV a)) =
        -(∫ p in P ∩ l8aS10 a, g p ∂(diffV a)) by ring, abs_neg]
    calc |∫ p in P ∩ l8aS10 a, g p ∂(diffV a)|
        ≤ ∫ p in P ∩ l8aS10 a, |g p| ∂(diffV a) := abs_integral_le_integral_abs
      _ = ∫ p in P ∩ l8aS10 a, |spinEvalT Φ p| ∂(diffV a) := by simp_rw [hg_abs]
      _ ≤ ∫ p, |spinEvalT Φ p| ∂(diffV a) :=
          setIntegral_le_integral hF_diff (Eventually.of_forall fun _ => abs_nonneg _)
  -- Step 4: `∫_{P ∩ S10} g dν̃_V - ∫_{P ∩ S10} h dν̃_V`
  have h4 : |∫ p in P ∩ l8aS10 a, g p ∂(nuTildeV a) - ∫ p in P ∩ l8aS10 a, h p ∂(nuTildeV a)| ≤
      ∫ p in l8aS10 a, |Hn p - spinEvalT Φ p| ∂(nuTildeV a) := by
    rw [abs_sub_comm, ← integral_sub (hh_int.mono_set Set.inter_subset_right) hg_tilde.restrict]
    calc |∫ p in P ∩ l8aS10 a, (h p - g p) ∂(nuTildeV a)|
        ≤ ∫ p in P ∩ l8aS10 a, |h p - g p| ∂(nuTildeV a) := abs_integral_le_integral_abs
      _ ≤ ∫ p in P ∩ l8aS10 a, |Hn p - spinEvalT Φ p| ∂(nuTildeV a) :=
          setIntegral_mono_on ((hh_int.mono_set Set.inter_subset_right).sub hg_tilde.restrict).abs
            (hsub_int.mono_set Set.inter_subset_right) (hP.inter hS10) fun p _ => hhg p
      _ ≤ ∫ p in l8aS10 a, |Hn p - spinEvalT Φ p| ∂(nuTildeV a) :=
          setIntegral_mono_set hsub_int
            (Eventually.of_forall fun _ => abs_nonneg _)
            (Eventually.of_forall Set.inter_subset_right)
  -- Step 5: `∫_{P ∩ S10} h dν̃_V - ∫_{P ∩ S10} p_{n,R} h dν̃_V`
  have h5 : |∫ p in P ∩ l8aS10 a, h p ∂(nuTildeV a) -
      ∫ p in P ∩ l8aS10 a, l8aRetain C₁ a R p * h p ∂(nuTildeV a)| ≤
      ∫ p in l8aS10 a, (1 - l8aRetain C₁ a R p) * |Hn p| ∂(nuTildeV a) := by
    have hph_int : IntegrableOn (fun p => l8aRetain C₁ a R p * h p) (P ∩ l8aS10 a) (nuTildeV a) :=
      (hHn_abs.mono_set Set.inter_subset_right).mono'
        (hret_m.aestronglyMeasurable.mul (hh_int.mono_set Set.inter_subset_right).aestronglyMeasurable)
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (l8aRetain_nonneg C₁ a R p), hh_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (l8aRetain_le_one C₁ a R p))
    have hom_int : IntegrableOn (fun p => (1 - l8aRetain C₁ a R p) * |Hn p|) (l8aS10 a) (nuTildeV a) :=
      hHn_abs.mono'
        ((measurable_const.sub hret_m).aestronglyMeasurable.mul hHn_abs.aestronglyMeasurable)
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by linarith [l8aRetain_le_one C₁ a R p]), abs_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [l8aRetain_nonneg C₁ a R p]))
    rw [← integral_sub (hh_int.mono_set Set.inter_subset_right) hph_int]
    calc |∫ p in P ∩ l8aS10 a, (h p - l8aRetain C₁ a R p * h p) ∂(nuTildeV a)|
        ≤ ∫ p in P ∩ l8aS10 a, |h p - l8aRetain C₁ a R p * h p| ∂(nuTildeV a) :=
          abs_integral_le_integral_abs
      _ = ∫ p in P ∩ l8aS10 a, (1 - l8aRetain C₁ a R p) * |Hn p| ∂(nuTildeV a) := by
          refine setIntegral_congr_fun (hP.inter hS10) fun p _ => ?_
          rw [show h p - l8aRetain C₁ a R p * h p = (1 - l8aRetain C₁ a R p) * h p by ring,
            abs_mul, abs_of_nonneg (by linarith [l8aRetain_le_one C₁ a R p]), hh_abs]
      _ ≤ ∫ p in l8aS10 a, (1 - l8aRetain C₁ a R p) * |Hn p| ∂(nuTildeV a) :=
          setIntegral_mono_set hom_int
            (Eventually.of_forall fun p =>
              mul_nonneg (by linarith [l8aRetain_le_one C₁ a R p]) (abs_nonneg _))
            (Eventually.of_forall Set.inter_subset_right)
  -- Combine the 5 telescoping steps by the triangle inequality
  have htel : (∫ p in P, g p ∂(muPlus a)) -
        (∫ p in P ∩ l8aS10 a, l8aRetain C₁ a R p * h p ∂(nuTildeV a)) =
      ((∫ p in P, g p ∂(muPlus a)) - (∫ p in P, g p ∂(nuV a))) +
      ((∫ p in P, g p ∂(nuV a)) - (∫ p in P ∩ l8aS10 a, g p ∂(nuV a))) +
      ((∫ p in P ∩ l8aS10 a, g p ∂(nuV a)) - (∫ p in P ∩ l8aS10 a, g p ∂(nuTildeV a))) +
      ((∫ p in P ∩ l8aS10 a, g p ∂(nuTildeV a)) - (∫ p in P ∩ l8aS10 a, h p ∂(nuTildeV a))) +
      ((∫ p in P ∩ l8aS10 a, h p ∂(nuTildeV a)) -
        (∫ p in P ∩ l8aS10 a, l8aRetain C₁ a R p * h p ∂(nuTildeV a))) := by ring
  rw [htel]
  have t1 := abs_add_le
    ((((∫ p in P, g p ∂(muPlus a)) - (∫ p in P, g p ∂(nuV a))) +
      ((∫ p in P, g p ∂(nuV a)) - (∫ p in P ∩ l8aS10 a, g p ∂(nuV a)))) +
      ((∫ p in P ∩ l8aS10 a, g p ∂(nuV a)) - (∫ p in P ∩ l8aS10 a, g p ∂(nuTildeV a))) +
      ((∫ p in P ∩ l8aS10 a, g p ∂(nuTildeV a)) - (∫ p in P ∩ l8aS10 a, h p ∂(nuTildeV a))))
    ((∫ p in P ∩ l8aS10 a, h p ∂(nuTildeV a)) -
      (∫ p in P ∩ l8aS10 a, l8aRetain C₁ a R p * h p ∂(nuTildeV a)))
  have t2 := abs_add_le
    ((((∫ p in P, g p ∂(muPlus a)) - (∫ p in P, g p ∂(nuV a))) +
      ((∫ p in P, g p ∂(nuV a)) - (∫ p in P ∩ l8aS10 a, g p ∂(nuV a)))) +
      ((∫ p in P ∩ l8aS10 a, g p ∂(nuV a)) - (∫ p in P ∩ l8aS10 a, g p ∂(nuTildeV a))))
    ((∫ p in P ∩ l8aS10 a, g p ∂(nuTildeV a)) - (∫ p in P ∩ l8aS10 a, h p ∂(nuTildeV a)))
  have t3 := abs_add_le
    (((∫ p in P, g p ∂(muPlus a)) - (∫ p in P, g p ∂(nuV a))) +
      ((∫ p in P, g p ∂(nuV a)) - (∫ p in P ∩ l8aS10 a, g p ∂(nuV a))))
    ((∫ p in P ∩ l8aS10 a, g p ∂(nuV a)) - (∫ p in P ∩ l8aS10 a, g p ∂(nuTildeV a)))
  have t4 := abs_add_le
    ((∫ p in P, g p ∂(muPlus a)) - (∫ p in P, g p ∂(nuV a)))
    ((∫ p in P, g p ∂(nuV a)) - (∫ p in P ∩ l8aS10 a, g p ∂(nuV a)))
  linarith

/-! ### Section 4: Tail of `airyExtremal` and concrete total-variation convergence -/

/-- The `L¹` tail `∫_{(Icc (-R) R)ᶜ} ‖airyExtremal u‖ / airyExtremalL1` tends to `0` as `R → ∞`. -/
private lemma tendsto_airyExtremal_tail_zero :
    Tendsto (fun R : ℝ => ∫ u in (Icc (-R) R)ᶜ, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1)
      atTop (𝓝 0) := by
  have hint : Integrable (fun u : ℝ => ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) :=
    integrable_airyExtremal_real.norm.div_const airyExtremalL1
  have hsymm := tendsto_intervalIntegral_symm_of_integrable hint
  have heq : ∀ᶠ R : ℝ in atTop,
      ∫ u in (Icc (-R) R)ᶜ, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1 =
        (∫ u : ℝ, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) -
          (∫ u in (-R)..R, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hsplit : (∫ u in Icc (-R) R, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) +
        (∫ u in (Icc (-R) R)ᶜ, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) =
        ∫ u : ℝ, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1 :=
      integral_add_compl measurableSet_Icc hint
    rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    linarith
  have h0 : Tendsto (fun R : ℝ =>
      (∫ u : ℝ, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) -
        (∫ u in (-R)..R, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∫ u : ℝ, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1)).sub hsymm
  exact h0.congr' (heq.mono fun _ h => h.symm)

/-- **Part (d) of Corollary L.8a (`spinnotes:L8a`, lines 1404–1407 and 1546–1554, concrete
SPIN-Z headline):** from `SpinZAuxEnclosure` and `SpinZEnclosures`, there is `C₁ > 0` such that
for every moving-cutoff feasible sequence `L8MovingFeasible u₁ s` with `u₁ n → a₁` and `C₁ ≤ s.C1`:
1. the pushforward of the signed measure `Φ_n dμ_+` under `ũ = (κ_* a_n - t) / s_{a_n}` converges
   in total variation to `G_Ai(u) du / A_*`;
2. the pushforward of the probability measure `|Φ_n| dμ_+` under `ũ = (κ_* a_n - t) / s_{a_n}`
   converges in total variation to `|G_Ai(u)| du / A_*`;
3. equivalently, both set-measure differences vanish uniformly over all measurable `A : Set ℝ`. -/
theorem spinZ_L8a_totalVariation (E : SpinZAuxEnclosure) (E' : SpinZEnclosures) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (u₁ : ℕ → ℝ) (s : L8Seq), C₁ ≤ s.C1 →
      Tendsto u₁ atTop (𝓝 (airyZero 1)) → L8MovingFeasible u₁ s →
      Tendsto (fun n => (l8aSignedPushforward (s.a n) (s.Φ n) - l8aSignedLimit).totalVariation Set.univ)
        atTop (𝓝 0) ∧
      Tendsto (fun n => (l8aAbsPushforward (s.a n) (s.Φ n) - l8aAbsLimit).totalVariation Set.univ)
        atTop (𝓝 0) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ A : Set ℝ, MeasurableSet A →
        |∫ p in airyU (s.a n) ⁻¹' A, spinEvalT (s.Φ n) p ∂(muPlus (s.a n)) -
          ∫ u in A, (airyExtremal (u : ℂ)).re / airyExtremalL1| ≤ ε) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ A : Set ℝ, MeasurableSet A →
        |∫ p in airyU (s.a n) ⁻¹' A, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n)) -
          ∫ u in A, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1| ≤ ε) := by
  obtain ⟨C₁_t, hC₁_t, htight_all⟩ := spinZ_L8a_tightness E E'
  obtain ⟨C₁_n, hC₁_n, hnorm_all⟩ := spinZ_L8a_norm_and_convergence E E'
  refine ⟨max C₁_t C₁_n, lt_of_lt_of_le hC₁_t (le_max_left _ _), fun u₁ s hC1le hu₁ hfs => ?_⟩
  have hC1_t_le : C₁_t ≤ s.C1 := (le_max_left _ _).trans hC1le
  have hC1_n_le : C₁_n ≤ s.C1 := (le_max_right _ _).trans hC1le
  have hsC1_pos : 0 < s.C1 := lt_of_lt_of_le hC₁_t hC1_t_le
  obtain ⟨htight, -, -, hBeff, hTail, -, -, -, -, -, -⟩ :=
    htight_all u₁ s hC1_t_le hu₁ hfs
  obtain ⟨-, -, hfull, hL1_abs⟩ := hnorm_all u₁ s hC1_n_le hu₁ hfs
  obtain ⟨hshift_0, hdiff_0, -⟩ := l8a_L5_errors hfs
  obtain ⟨a_L5, C_L5, hCL5, -, hL5⟩ := spinZ_L5_eqL28 E
  obtain ⟨a_c, C_c, -, hC_c, hCardy⟩ := cardySliceRatio_window_bounds (C1 := s.C1) (K2 := 1) hsC1_pos one_pos
  obtain ⟨a_sh, _, _, hsh_i⟩ := spinZ_eqL28_shift_integral
  obtain ⟨_, a_d, _, _, hdiff_i⟩ := spinZ_diffV_le
  have hApos : 0 < airyExtremalL1 := airyExtremalL1_pos
  have hint_re : Integrable (fun u : ℝ => (airyExtremal (u : ℂ)).re / airyExtremalL1) :=
    integrable_airyExtremal_real.re.div_const airyExtremalL1
  have hint_abs : Integrable (fun u : ℝ => ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) :=
    integrable_airyExtremal_real.norm.div_const airyExtremalL1
  have hM_u1 : ∀ᶠ n in atTop, |u₁ n| ≤ |airyZero 1| + 1 := by
    filter_upwards [eventually_atTop.2 ((Metric.tendsto_atTop.1 hu₁) 1 one_pos)] with n hn
    rw [Real.dist_eq] at hn
    have := abs_sub_abs_le_abs_sub (u₁ n) (airyZero 1)
    linarith
  -- Common uniform-in-`A` bound builder for both signed and absolute cases
  have hUnif_both :
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ A : Set ℝ, MeasurableSet A →
        |∫ p in airyU (s.a n) ⁻¹' A, spinEvalT (s.Φ n) p ∂(muPlus (s.a n)) -
          ∫ u in A, (airyExtremal (u : ℂ)).re / airyExtremalL1| ≤ ε) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ A : Set ℝ, MeasurableSet A →
        |∫ p in airyU (s.a n) ⁻¹' A, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n)) -
          ∫ u in A, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1| ≤ ε) := by
    have hmaster : ∀ ε > 0, ∀ᶠ n in atTop, ∀ A : Set ℝ, MeasurableSet A →
        |∫ p in airyU (s.a n) ⁻¹' A, spinEvalT (s.Φ n) p ∂(muPlus (s.a n)) -
          ∫ u in A, (airyExtremal (u : ℂ)).re / airyExtremalL1| ≤ ε ∧
        |∫ p in airyU (s.a n) ⁻¹' A, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n)) -
          ∫ u in A, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1| ≤ ε := by
      intro ε hε
      -- Choose `R ≥ 1` large enough so both Airy tail and omitted mass are `≤ ε / 8`
      obtain ⟨R_om, hR_om⟩ := htight (ε / 8) (by linarith)
      obtain ⟨R_tail, hR_tail⟩ := eventually_atTop.1
        (tendsto_airyExtremal_tail_zero.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < ε / 8)))
      set R : ℝ := max (max R_om R_tail) 1
      have hR_ge_om : R_om ≤ R := (le_max_left _ _).trans (le_max_left _ _)
      have hR_ge_tail : R_tail ≤ R := (le_max_right _ _).trans (le_max_left _ _)
      have hR1 : 1 ≤ R := le_max_right _ _
      have hR0 : 0 ≤ R := by linarith
      have htail_R : ∫ u in (Icc (-R) R)ᶜ, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1 ≤ ε / 8 :=
        hR_tail R hR_ge_tail
      -- Compact uniform convergence of `rowSum` on `Icc (-R) R` → signed `L¹` error `≤ ε / 8`
      have hsig_unif : ∀ᶠ n in atTop, ∀ u ∈ Icc (-R) R,
          ‖rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ) -
            ((1 / (2 * airyExtremalL1)) • airyExtremal) (u : ℂ)‖ ≤ ε / (32 * R) := by
        have hcomp : IsCompact ((Complex.ofReal) '' Icc (-R) R) :=
          isCompact_Icc.image Complex.continuous_ofReal
        have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hfull
          ((Complex.ofReal) '' Icc (-R) R) (Set.subset_univ _) hcomp
        have h2 := Metric.tendstoUniformlyOn_iff.1 h1 (ε / (32 * R)) (by positivity)
        filter_upwards [h2] with n hn u hu
        have hdist := hn (u : ℂ) ⟨u, hu, rfl⟩
        rw [dist_comm, Complex.dist_eq] at hdist
        exact hdist.le
      -- Compact `L¹` convergence of `∑ ω_j ‖H̃_j‖` → absolute `L¹` error `≤ ε / 8`
      have habs_L1 : ∀ᶠ n in atTop,
          2 * ∫ u in (-R)..R,
            |(∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
              (1 / (2 * airyExtremalL1)) * ‖airyExtremal (u : ℂ)‖| ≤ ε / 8 := by
        have h1 := (hL1_abs R hR0).eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < ε / 16))
        filter_upwards [h1] with n hn; linarith
      -- Cardy window error `δ_n * (M_abs / (1/2)) ≤ ε / 8`
      have hcardy_err_lim : Tendsto (fun a : ℝ =>
          (C_c * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)) *
            ((1 + C_L5 * (a ^ 42)⁻¹) / (1 / 2 : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun a : ℝ => C_c * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)))
            atTop (𝓝 0) := by
          simpa using (tendsto_rpow_neg_mul_log_rpow (p := 1 / 3) (q := 2 / 3) (by norm_num)).const_mul C_c
        have h2 : Tendsto (fun a : ℝ => (1 + C_L5 * (a ^ 42)⁻¹) / (1 / 2 : ℝ)) atTop (𝓝 2) := by
          have h42 : Tendsto (fun a : ℝ => C_L5 * (a ^ 42)⁻¹) atTop (𝓝 0) := by
            simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 42 ≠ 0))).const_mul C_L5
          have := ((tendsto_const_nhds (x := (1 : ℝ))).add h42).div_const (1 / 2 : ℝ)
          simpa [div_eq_mul_inv] using this
        simpa [mul_assoc] using h1.mul h2
      have hlogR : ∀ᶠ a : ℝ in atTop, R ≤ 1 * (Real.log a) ^ (2 / 3 : ℝ) :=
        eventually_le_log_rpow 1 R one_pos
      have hE_bd : ∀ᶠ a : ℝ in atTop, airyScale a * R ≤ 9 * a := by
        have hsm := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3)
          (airyScaleFactor * R) 9 (by norm_num)
        filter_upwards [eventually_gt_atTop (0 : ℝ), hsm] with a ha h
        have hsc : airyScale a = airyScaleFactor * a ^ (1 / 3 : ℝ) := by
          unfold airyScale airyScaleFactor; rw [Real.mul_rpow (by norm_num) ha.le, mul_assoc]
        rw [hsc]
        have hpow : a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ)) * a := by
          calc a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ) + 1) := by congr 1; norm_num
            _ = a ^ (-(2 / 3 : ℝ)) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
            _ = a ^ (-(2 / 3 : ℝ)) * a := by rw [Real.rpow_one]
        calc airyScaleFactor * a ^ (1 / 3 : ℝ) * R
            = (a ^ (-(2 / 3 : ℝ)) * (airyScaleFactor * R)) * a := by rw [hpow]; ring
          _ ≤ 9 * a := mul_le_mul_of_nonneg_right h ha.le
      have hT_bd : ∀ᶠ a : ℝ in atTop, airyScale a * (|airyZero 1| + 1) ≤ (1 / 100 : ℝ) * a := by
        have hsm := eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3)
          (airyScaleFactor * (|airyZero 1| + 1)) (1 / 100 : ℝ) (by norm_num)
        filter_upwards [eventually_gt_atTop (0 : ℝ), hsm] with a ha h
        have hsc : airyScale a = airyScaleFactor * a ^ (1 / 3 : ℝ) := by
          unfold airyScale airyScaleFactor; rw [Real.mul_rpow (by norm_num) ha.le, mul_assoc]
        rw [hsc]
        have hpow : a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ)) * a := by
          calc a ^ (1 / 3 : ℝ) = a ^ (-(2 / 3 : ℝ) + 1) := by congr 1; norm_num
            _ = a ^ (-(2 / 3 : ℝ)) * a ^ (1 : ℝ) := Real.rpow_add ha _ _
            _ = a ^ (-(2 / 3 : ℝ)) * a := by rw [Real.rpow_one]
        calc airyScaleFactor * a ^ (1 / 3 : ℝ) * (|airyZero 1| + 1)
            = (a ^ (-(2 / 3 : ℝ)) * (airyScaleFactor * (|airyZero 1| + 1))) * a := by rw [hpow]; ring
          _ ≤ (1 / 100 : ℝ) * a := mul_le_mul_of_nonneg_right h ha.le
      -- Combine all `∀ᶠ n` conditions (all independent of `A`!)
      have hev_Beff : ∀ᶠ n in atTop, ∫ p, |spinEvalT (s.Φ n) p| ∂(narainBeff (s.a n)) ≤ ε / 8 :=
        hBeff.eventually (Iic_mem_nhds (by linarith))
      have hev_Tail : ∀ᶠ n in atTop,
          ∫ p in (l8aS10 (s.a n))ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV (s.a n)) ≤ ε / 8 :=
        hTail.eventually (Iic_mem_nhds (by linarith))
      have hev_diff : ∀ᶠ n in atTop, ∫ p, |spinEvalT (s.Φ n) p| ∂(diffV (s.a n)) ≤ ε / 8 :=
        hdiff_0.eventually (Iic_mem_nhds (by linarith))
      have hev_shift : ∀ᶠ n in atTop,
          ∫ p in l8aS10 (s.a n), |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV (s.a n)) ≤ ε / 8 :=
        hshift_0.eventually (Iic_mem_nhds (by linarith))
      have hev_cardy_err : ∀ᶠ n in atTop,
          (C_c * (s.a n) ^ (-(1 / 3 : ℝ)) * (Real.log (s.a n)) ^ (2 / 3 : ℝ)) *
            ((1 + C_L5 * (s.a n ^ 42)⁻¹) / (1 / 2 : ℝ)) ≤ ε / 8 :=
        (hcardy_err_lim.comp hfs.tendsto_a).eventually (Iic_mem_nhds (by linarith))
      have hge_all : ∀ᶠ n in atTop, max (max a_L5 a_c) (max a_sh a_d) ≤ s.a n :=
        hfs.tendsto_a.eventually_ge_atTop _
      filter_upwards [hR_om R hR_ge_om, hev_Beff, hev_Tail, hev_diff, hev_shift, hev_cardy_err,
          hsig_unif, habs_L1, hge_all, hfs.tendsto_a.eventually hlogR, hfs.tendsto_a.eventually hE_bd,
          hfs.tendsto_a.eventually hT_bd, hM_u1] with
          n hom_n hBeff_n hTail_n hdiff_n hshift_n hcardy_n hsig_n habs_n hage hlog hER hT hu1n
      set a := s.a n
      have haL5 : a_L5 ≤ a := (le_max_left _ _).trans ((le_max_left _ _).trans hage)
      have hac : a_c ≤ a := (le_max_right _ _).trans ((le_max_left _ _).trans hage)
      have hash : a_sh ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans hage)
      have had : a_d ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans hage)
      have ha2 : 2 ≤ a := by linarith [hfs.a_ge n]
      have ha0 : 0 < a := by linarith
      have hs_pos : 0 < airyScale a := airyScale_pos ha0
      -- Integrability package for `l8a_transfer_set_sub_le`
      have hF_meas : Measurable (spinEvalT (s.Φ n)) := (continuous_spinEvalT (hfs.test n)).measurable
      have hH_meas : Measurable (l8aHn s n) := measurable_nuTildeHn a (s.N n) (s.μ n) hF_meas
      have hF_mu_abs : Integrable (fun p => |spinEvalT (s.Φ n) p|) (muPlus a) :=
        ((spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)).2.1
      have hF_mu : Integrable (spinEvalT (s.Φ n)) (muPlus a) :=
        hF_mu_abs.mono' hF_meas.aestronglyMeasurable
          (ae_of_all _ fun p => by rw [Real.norm_eq_abs])
      have hdiff_fin : ∫⁻ p, ENNReal.ofReal |spinEvalT (s.Φ n) p| ∂(diffV a) < ⊤ :=
        lt_of_le_of_lt (hdiff_i a had (hfs.test n)) ENNReal.ofReal_lt_top
      have hF_diff_abs : Integrable (fun p => |spinEvalT (s.Φ n) p|) (diffV a) :=
        ⟨(continuous_abs.measurable.comp hF_meas).aestronglyMeasurable, by
          unfold HasFiniteIntegral
          have hcongr : ∀ p, ‖|spinEvalT (s.Φ n) p|‖ₑ = ENNReal.ofReal |spinEvalT (s.Φ n) p| :=
            fun p => Real.eNorm_eq_ofReal (abs_nonneg _)
          simp_rw [hcongr]; exact hdiff_fin⟩
      have hF_diff : Integrable (spinEvalT (s.Φ n)) (diffV a) :=
        hF_diff_abs.mono' hF_meas.aestronglyMeasurable
          (ae_of_all _ fun p => by rw [Real.norm_eq_abs])
      have hF_tilde_abs : Integrable (fun p => |spinEvalT (s.Φ n) p|) (nuTildeV a) := by
        rw [nuTildeV_eq_add ha2]
        exact (hF_mu_abs.mono_measure (Measure.le_add_right le_rfl)).add_measure hF_diff_abs
      have hF_tilde : Integrable (spinEvalT (s.Φ n)) (nuTildeV a) :=
        hF_tilde_abs.mono' hF_meas.aestronglyMeasurable
          (ae_of_all _ fun p => by rw [Real.norm_eq_abs])
      have hsub_int_s : IntegrableOn (fun p => l8aHn s n p - spinEvalT (s.Φ n) p)
          (l8aS10 a) (nuTildeV a) := by
        have h1 := hsh_i a hash (spinEvalT (s.Φ n)) hF_meas
          (fun x y => (spinEvalT_swap (hfs.test n) x y).symm)
        have hEqH : l8aHn s n = nuTildeHn a (spinEvalT (s.Φ n))
            (6 * nuTildeK a) (3 * nuTildeK a) := by
          unfold l8aHn; rw [hfs.N_eq n, hfs.μ_eq n]
        refine ⟨(hH_meas.sub hF_meas).aestronglyMeasurable, ?_⟩
        unfold HasFiniteIntegral
        have hcongr : ∀ p, ‖l8aHn s n p - spinEvalT (s.Φ n) p‖ₑ =
            ENNReal.ofReal |l8aHn s n p - spinEvalT (s.Φ n) p| := fun p => Real.eNorm_eq_ofReal_abs _
        simp_rw [hcongr]
        rw [hEqH]
        exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl)
            (by
              have hfin := hF_tilde_abs.2
              refine lt_of_eq_of_lt ?_ hfin
              refine lintegral_congr fun p => (Real.eNorm_eq_ofReal (abs_nonneg _)).symm)))
      have hsub_int : IntegrableOn (fun p => |l8aHn s n p - spinEvalT (s.Φ n) p|)
          (l8aS10 a) (nuTildeV a) := hsub_int_s.abs
      have hHn_int : IntegrableOn (l8aHn s n) (l8aS10 a) (nuTildeV a) :=
        (hsub_int_s.add hF_tilde.restrict).congr (ae_of_all _ fun p => by simp)
      have hHn_abs : IntegrableOn (fun p => |l8aHn s n p|) (l8aS10 a) (nuTildeV a) := hHn_int.abs
      -- Cardy window setup for this `n`
      have hT_le : kappaStar * a - airyScale a * u₁ n ≤ (kappaStar + 1 / 100) * a := by
        have h1 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hu1n).1] : -u₁ n ≤ |airyZero 1| + 1)
          hs_pos.le
        linarith
      have hEhi : kappaStar * a + airyScale a * R ≤ 10 * a := by have := kappaStar_lt_one; nlinarith
      have habs_L5 := (hL5 a haL5 (kappaStar * a - airyScale a * u₁ n) hT_le
        (hfs.test n) (hfs.feasible n) (hfs.vac n) (hfs.mass_eq n)).1
      set J₁ := 2 * airyJMax s.C1 a
      set δ := C_c * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)
      have hwin := hCardy hac (j := J₁) (u := R) le_rfl (by rw [abs_of_nonneg hR0]; exact hlog)
      have hcardy_R : ∀ j ≤ J₁, ∀ u ∈ Icc (-R) R,
          1 / 2 ≤ cardySliceRatio a j u ∧ |cardySliceRatio a j u - 1| ≤ δ := fun j hj u hu => by
        have hw := hCardy hac hj ((abs_le.2 hu).trans hlog)
        exact ⟨hw.2.2.2.1, hw.2.2.1⟩
      have hδ0 : 0 ≤ δ := by
        dsimp only [δ]
        exact mul_nonneg (mul_nonneg hC_c.le (Real.rpow_nonneg ha0.le _))
          (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
      have hW_sub : l8aWindow a R J₁ ⊆ l8aS10 a := fun p hp => by
        show p.1 + p.2 ≤ 10 * a; linarith [hp.1.2]
      -- Now prove both bounds for any measurable `A : Set ℝ`
      intro A hA
      set P : Set (ℝ × ℝ) := airyU a ⁻¹' A
      have hP : MeasurableSet P := (measurable_airyU a) hA
      set U : Set ℝ := A ∩ Icc (-R) R
      have hU : MeasurableSet U := hA.inter measurableSet_Icc
      -- Rewrite `∫_{P ∩ S10} l8aRetain * g dν̃_V = ∫_{P ∩ l8aWindow} χ * g dν̃_V`
      have hret_eq : ∀ g : ℝ × ℝ → ℝ,
          ∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * g p ∂(nuTildeV a) =
            ∫ p in P ∩ l8aWindow a R J₁,
              airyChi s.C1 a (round (p.1 - p.2)).natAbs * g p ∂(nuTildeV a) := by
        intro g
        rw [← MeasureTheory.integral_indicator (hP.inter (measurableSet_l8aS10 a)),
          ← MeasureTheory.integral_indicator (hP.inter (measurableSet_l8aWindow a R J₁))]
        congr 1; ext p
        unfold l8aRetain
        by_cases hpP : p ∈ P
        · by_cases hpW : p ∈ l8aWindow a R J₁
          · simp [Set.indicator_of_mem, hpP, hpW, hW_sub hpW, J₁]
          · simp [Set.indicator_of_notMem, hpW, J₁]
        · simp [Set.indicator_of_notMem, hpP]
      -- Match `s.J n`, `s.ω n`, `s.H n` with `J₁ + 1`, `airyW * airyChi`, `airyHShifted`
      have hJ_eq : s.J n = J₁ + 1 := rfl
      have hω_eq : s.ω n = fun j => airyW j * airyChi s.C1 a j := rfl
      have hH_eq : s.H n = fun j => airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0 := by
        ext j z; unfold L8Seq.H; rw [hfs.N_eq n, hfs.μ_eq n]
      have hHn_eq : l8aHn s n = nuTildeHn a (spinEvalT (s.Φ n)) (6 * nuTildeK a) (3 * nuTildeK a) := by
        unfold l8aHn; rw [hfs.N_eq n, hfs.μ_eq n]
      -- Common 5-term transfer sum `≤ 5 * (ε / 8)`
      have h5_sum :
          (∫ p, |spinEvalT (s.Φ n) p| ∂(narainBeff a)) +
          (∫ p in (l8aS10 a)ᶜ, |spinEvalT (s.Φ n) p| ∂(nuV a)) +
          (∫ p, |spinEvalT (s.Φ n) p| ∂(diffV a)) +
          (∫ p in l8aS10 a, |l8aHn s n p - spinEvalT (s.Φ n) p| ∂(nuTildeV a)) +
          (∫ p in l8aS10 a, (1 - l8aRetain s.C1 a R p) * |l8aHn s n p| ∂(nuTildeV a)) ≤
          5 * (ε / 8) := by linarith
      constructor
      · -- (1) Signed bound
        have htr := l8a_transfer_set_sub_le (C₁ := s.C1) (R := R) ha2
          (Φ := s.Φ n) (Hn := l8aHn s n) (g := spinEvalT (s.Φ n)) (h := l8aHn s n)
          (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl)
          hF_mu hF_mu_abs hF_diff_abs hF_diff hsub_int hHn_int hHn_abs hP
        have hwin_s := l8a_slice_window_signed_set_sub_le ha2 (hfs.test n)
          (6 * nuTildeK a) (3 * nuTildeK a) J₁ hR0 (by positivity : 0 ≤ 1 + C_L5 * (a ^ 42)⁻¹)
          (by norm_num : (0 : ℝ) < 1 / 2) hδ0 hwin.2.1 hwin.1 hEhi
          (airyChi_nonneg s.C1 a) (fun j _ => airyChi_le_one s.C1 a j) hcardy_R habs_L5 hA
        rw [← hHn_eq, ← hret_eq (l8aHn s n)] at hwin_s
        rw [← hJ_eq, ← hω_eq, ← hH_eq] at hwin_s
        have hwin_s' : |∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * l8aHn s n p ∂(nuTildeV a) -
            2 * ∫ u in U, (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re| ≤
            δ * ((1 + C_L5 * (a ^ 42)⁻¹) / (1 / 2)) := hwin_s
        -- Compact `L¹` error between `2 (rowSum ...).re` and `(airyExtremal).re / A_*` on `U`
        have hcmp_s : |(2 * ∫ u in U, (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re) -
            (∫ u in U, (airyExtremal (u : ℂ)).re / airyExtremalL1)| ≤ ε / 8 := by
          have hrow_cont : ContinuousOn (fun u : ℝ =>
              2 * (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re) (Icc (-R) R) := by
            have hpt : ∀ u : ℝ, (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re =
                ∑ j ∈ Finset.range (J₁ + 1), (airyW j * airyChi s.C1 a j) *
                  (airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0 (u : ℂ)).re := by
              intro u; rw [hJ_eq, hω_eq, hH_eq]; unfold rowSum; simp [Complex.re_sum, Complex.mul_re]
            simp_rw [hpt]
            refine continuousOn_const.mul (continuousOn_finset_sum_aux _ fun j hj => ?_)
            have hjr : (j : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
              (continuousOn_airyHShifted_real ha0 (hfs.test n) (6 * nuTildeK a) (3 * nuTildeK a) j
                (hjr.trans hwin.2.1) (lt_of_le_of_lt hjr hwin.1).le))
          have hI1 : IntegrableOn (fun u : ℝ =>
              2 * (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re) U :=
            hrow_cont.integrableOn_Icc.mono_set Set.inter_subset_right
          rw [show 2 * ∫ u in U, (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re =
              ∫ u in U, 2 * (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re from
                (integral_const_mul 2 _).symm,
            ← integral_sub hI1 hint_re.restrict]
          have hpt_bd : ∀ u ∈ U, |2 * (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re -
              (airyExtremal (u : ℂ)).re / airyExtremalL1| ≤ ε / (16 * R) := by
            intro u hu
            have heq_re : 2 * (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re -
                (airyExtremal (u : ℂ)).re / airyExtremalL1 =
                2 * (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ) -
                  ((1 / (2 * airyExtremalL1)) • airyExtremal) (u : ℂ)).re := by
              simp only [Complex.sub_re, Pi.smul_apply, Complex.real_smul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              field_simp [hApos.ne']
            rw [heq_re, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            calc 2 * |(rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ) -
                    ((1 / (2 * airyExtremalL1)) • airyExtremal) (u : ℂ)).re|
                ≤ 2 * ‖rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ) -
                    ((1 / (2 * airyExtremalL1)) • airyExtremal) (u : ℂ)‖ :=
                  mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
              _ ≤ 2 * (ε / (32 * R)) := mul_le_mul_of_nonneg_left (hsig_n u hu.2) (by norm_num)
              _ = ε / (16 * R) := by field_simp [show R ≠ 0 by linarith]; ring
          calc |∫ u in U, (2 * (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re -
                  (airyExtremal (u : ℂ)).re / airyExtremalL1)|
              ≤ ∫ u in U, |2 * (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re -
                  (airyExtremal (u : ℂ)).re / airyExtremalL1| := abs_integral_le_integral_abs
            _ ≤ ∫ u in U, (ε / (16 * R)) :=
                setIntegral_mono_on (hI1.sub hint_re.restrict).abs
                  ((integrableOn_const measure_Icc_lt_top.ne).mono_set Set.inter_subset_right)
                  hU hpt_bd
            _ ≤ ∫ u in Icc (-R) R, (ε / (16 * R)) :=
                setIntegral_mono_set
                  (integrableOn_const measure_Icc_lt_top.ne)
                  (Eventually.of_forall fun _ => by positivity)
                  (Eventually.of_forall Set.inter_subset_right)
            _ = ε / 8 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                  ENNReal.toReal_ofReal (by linarith)]
                field_simp [show R ≠ 0 by linarith]; ring
        -- Airy tail error on `A \ Icc (-R) R`
        have htail_s : |(∫ u in U, (airyExtremal (u : ℂ)).re / airyExtremalL1) -
            (∫ u in A, (airyExtremal (u : ℂ)).re / airyExtremalL1)| ≤ ε / 8 := by
          have hunion : A = U ∪ (A ∩ (Icc (-R) R)ᶜ) := (Set.inter_union_compl A (Icc (-R) R)).symm
          have hdisj : Disjoint U (A ∩ (Icc (-R) R)ᶜ) :=
            Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
          have hsplit : ∫ u in A, (airyExtremal (u : ℂ)).re / airyExtremalL1 =
              (∫ u in U, (airyExtremal (u : ℂ)).re / airyExtremalL1) +
                (∫ u in A ∩ (Icc (-R) R)ᶜ, (airyExtremal (u : ℂ)).re / airyExtremalL1) := by
            conv_lhs => rw [hunion]
            exact setIntegral_union hdisj (hA.inter measurableSet_Icc.compl)
              hint_re.restrict hint_re.restrict
          have hsub_eq : (∫ u in U, (airyExtremal (u : ℂ)).re / airyExtremalL1) -
              (∫ u in A, (airyExtremal (u : ℂ)).re / airyExtremalL1) =
              -(∫ u in A ∩ (Icc (-R) R)ᶜ, (airyExtremal (u : ℂ)).re / airyExtremalL1) := by linarith
          rw [hsub_eq, abs_neg]
          calc |∫ u in A ∩ (Icc (-R) R)ᶜ, (airyExtremal (u : ℂ)).re / airyExtremalL1|
              ≤ ∫ u in A ∩ (Icc (-R) R)ᶜ, |(airyExtremal (u : ℂ)).re / airyExtremalL1| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ u in A ∩ (Icc (-R) R)ᶜ, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1 := by
                refine setIntegral_mono_on hint_re.restrict.abs hint_abs.restrict
                  (hA.inter measurableSet_Icc.compl) fun u _ => ?_
                rw [abs_div, abs_of_pos hApos]
                exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hApos.le
            _ ≤ ∫ u in (Icc (-R) R)ᶜ, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1 :=
                setIntegral_mono_set hint_abs.restrict
                  (Eventually.of_forall fun _ => div_nonneg (norm_nonneg _) hApos.le)
                  (Eventually.of_forall Set.inter_subset_right)
            _ ≤ ε / 8 := htail_R
        -- Combine 4 pieces: `5/8 + 1/8 + 1/8 + 1/8 = 1`
        have htot : (∫ p in P, spinEvalT (s.Φ n) p ∂(muPlus a)) -
              (∫ u in A, (airyExtremal (u : ℂ)).re / airyExtremalL1) =
            ((∫ p in P, spinEvalT (s.Φ n) p ∂(muPlus a)) -
              (∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * l8aHn s n p ∂(nuTildeV a))) +
            ((∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * l8aHn s n p ∂(nuTildeV a)) -
              (2 * ∫ u in U, (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re)) +
            ((2 * ∫ u in U, (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re) -
              (∫ u in U, (airyExtremal (u : ℂ)).re / airyExtremalL1)) +
            ((∫ u in U, (airyExtremal (u : ℂ)).re / airyExtremalL1) -
              (∫ u in A, (airyExtremal (u : ℂ)).re / airyExtremalL1)) := by ring
        rw [htot]
        have t1 := abs_add_le
          (((∫ p in P, spinEvalT (s.Φ n) p ∂(muPlus a)) -
              (∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * l8aHn s n p ∂(nuTildeV a))) +
            ((∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * l8aHn s n p ∂(nuTildeV a)) -
              (2 * ∫ u in U, (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re)) +
            ((2 * ∫ u in U, (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re) -
              (∫ u in U, (airyExtremal (u : ℂ)).re / airyExtremalL1)))
          ((∫ u in U, (airyExtremal (u : ℂ)).re / airyExtremalL1) -
            (∫ u in A, (airyExtremal (u : ℂ)).re / airyExtremalL1))
        have t2 := abs_add_le
          (((∫ p in P, spinEvalT (s.Φ n) p ∂(muPlus a)) -
              (∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * l8aHn s n p ∂(nuTildeV a))) +
            ((∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * l8aHn s n p ∂(nuTildeV a)) -
              (2 * ∫ u in U, (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re)))
          ((2 * ∫ u in U, (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re) -
            (∫ u in U, (airyExtremal (u : ℂ)).re / airyExtremalL1))
        have t3 := abs_add_le
          ((∫ p in P, spinEvalT (s.Φ n) p ∂(muPlus a)) -
            (∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * l8aHn s n p ∂(nuTildeV a)))
          ((∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * l8aHn s n p ∂(nuTildeV a)) -
            (2 * ∫ u in U, (rowSum (s.J n) (s.ω n) (s.H n) (u : ℂ)).re))
        linarith
      · -- (2) Absolute bound
        have htr := l8a_transfer_set_sub_le (C₁ := s.C1) (R := R) ha2
          (Φ := s.Φ n) (Hn := l8aHn s n)
          (g := fun p => |spinEvalT (s.Φ n) p|) (h := fun p => |l8aHn s n p|)
          (fun p => abs_abs _) (fun p => abs_abs _)
          (fun p => abs_abs_sub_abs_le_abs_sub (l8aHn s n p) (spinEvalT (s.Φ n) p))
          hF_mu_abs hF_mu_abs hF_diff_abs hF_diff_abs hsub_int hHn_abs hHn_abs hP
        have hwin_a := l8a_slice_window_abs_set_sub_le ha2 (hfs.test n)
          (6 * nuTildeK a) (3 * nuTildeK a) J₁ hR0 (by positivity : 0 ≤ 1 + C_L5 * (a ^ 42)⁻¹)
          (by norm_num : (0 : ℝ) < 1 / 2) hδ0 hwin.2.1 hwin.1 hEhi
          (airyChi_nonneg s.C1 a) (fun j _ => airyChi_le_one s.C1 a j) hcardy_R habs_L5 hA
        have hwin_a' : |∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * |l8aHn s n p| ∂(nuTildeV a) -
            2 * ∫ u in U, ∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖| ≤
            δ * ((1 + C_L5 * (a ^ 42)⁻¹) / (1 / 2)) := by
          rw [← hHn_eq, ← hret_eq (fun p => |l8aHn s n p|)] at hwin_a
          have hsum_fn : (fun u : ℝ => ∑ j ∈ Finset.range (J₁ + 1),
                (airyW j * airyChi s.C1 a j) *
                  ‖airyHShifted a (s.Φ n) (6 * nuTildeK a) (3 * nuTildeK a) j 0 (u : ℂ)‖) =
              (fun u : ℝ => ∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) := by
            ext u; rw [hJ_eq, hω_eq, hH_eq]
          rw [hsum_fn] at hwin_a
          exact hwin_a
        -- Compact `L¹` error between `2 ∑ ω_j ‖H̃_j‖` and `‖airyExtremal‖ / A_*` on `U`
        have hcmp_a : |(2 * ∫ u in U, ∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
            (∫ u in U, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1)| ≤ ε / 8 := by
          have hsum_cont : ContinuousOn (fun u : ℝ =>
              ∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) (Icc (-R) R) := by
            rw [hJ_eq, hω_eq, hH_eq]
            refine continuousOn_finset_sum_aux _ fun j hj => ?_
            have hjr : (j : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact continuousOn_const.mul (continuousOn_airyHShifted_real ha0 (hfs.test n)
              (6 * nuTildeK a) (3 * nuTildeK a) j (hjr.trans hwin.2.1) (lt_of_le_of_lt hjr hwin.1).le).norm
          have hI1 : IntegrableOn (fun u : ℝ =>
              2 * ∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) U :=
            (continuousOn_const.mul hsum_cont).integrableOn_Icc.mono_set Set.inter_subset_right
          have hI_diff_Icc : IntegrableOn (fun u : ℝ =>
              |(∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
                (1 / (2 * airyExtremalL1)) * ‖airyExtremal (u : ℂ)‖|) (Icc (-R) R) :=
            (hsum_cont.integrableOn_Icc.sub
              (integrable_airyExtremal_real.norm.const_mul (1 / (2 * airyExtremalL1))).integrableOn).abs
          rw [show 2 * ∫ u in U, (∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) =
              ∫ u in U, 2 * (∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) from
                (integral_const_mul 2 _).symm,
            ← integral_sub hI1 hint_abs.restrict]
          calc |∫ u in U, (2 * (∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
                  ‖airyExtremal (u : ℂ)‖ / airyExtremalL1)|
              ≤ ∫ u in U, |2 * (∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
                  ‖airyExtremal (u : ℂ)‖ / airyExtremalL1| := abs_integral_le_integral_abs
            _ = ∫ u in U, 2 * |(∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
                  (1 / (2 * airyExtremalL1)) * ‖airyExtremal (u : ℂ)‖| := by
                refine setIntegral_congr_fun hU fun u _ => ?_
                have hfac : 2 * (∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
                    ‖airyExtremal (u : ℂ)‖ / airyExtremalL1 =
                    2 * ((∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
                      (1 / (2 * airyExtremalL1)) * ‖airyExtremal (u : ℂ)‖) := by
                  field_simp [hApos.ne']
                rw [hfac, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            _ = 2 * ∫ u in U, |(∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
                  (1 / (2 * airyExtremalL1)) * ‖airyExtremal (u : ℂ)‖| := integral_const_mul _ _
            _ ≤ 2 * ∫ u in Icc (-R) R, |(∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
                  (1 / (2 * airyExtremalL1)) * ‖airyExtremal (u : ℂ)‖| :=
                mul_le_mul_of_nonneg_left (setIntegral_mono_set hI_diff_Icc
                  (Eventually.of_forall fun _ => abs_nonneg _)
                  (Eventually.of_forall Set.inter_subset_right)) (by norm_num)
            _ = 2 * ∫ u in (-R)..R, |(∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
                  (1 / (2 * airyExtremalL1)) * ‖airyExtremal (u : ℂ)‖| := by
                rw [intervalIntegral.integral_of_le (by linarith),
                  MeasureTheory.integral_Icc_eq_integral_Ioc]
            _ ≤ ε / 8 := habs_n
        -- Airy tail error on `A \ Icc (-R) R`
        have htail_a : |(∫ u in U, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) -
            (∫ u in A, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1)| ≤ ε / 8 := by
          have hunion : A = U ∪ (A ∩ (Icc (-R) R)ᶜ) := (Set.inter_union_compl A (Icc (-R) R)).symm
          have hdisj : Disjoint U (A ∩ (Icc (-R) R)ᶜ) :=
            Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
          have hsplit : ∫ u in A, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1 =
              (∫ u in U, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) +
                (∫ u in A ∩ (Icc (-R) R)ᶜ, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) := by
            conv_lhs => rw [hunion]
            exact setIntegral_union hdisj (hA.inter measurableSet_Icc.compl)
              hint_abs.restrict hint_abs.restrict
          have hsub_eq : (∫ u in U, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) -
              (∫ u in A, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) =
              -(∫ u in A ∩ (Icc (-R) R)ᶜ, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) := by linarith
          rw [hsub_eq, abs_neg, abs_of_nonneg (setIntegral_nonneg (hA.inter measurableSet_Icc.compl)
              fun _ _ => div_nonneg (norm_nonneg _) hApos.le)]
          calc ∫ u in A ∩ (Icc (-R) R)ᶜ, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1
              ≤ ∫ u in (Icc (-R) R)ᶜ, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1 :=
                setIntegral_mono_set hint_abs.restrict
                  (Eventually.of_forall fun _ => div_nonneg (norm_nonneg _) hApos.le)
                  (Eventually.of_forall Set.inter_subset_right)
            _ ≤ ε / 8 := htail_R
        -- Combine 4 pieces: `5/8 + 1/8 + 1/8 + 1/8 = 1`
        have htot : (∫ p in P, |spinEvalT (s.Φ n) p| ∂(muPlus a)) -
              (∫ u in A, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) =
            ((∫ p in P, |spinEvalT (s.Φ n) p| ∂(muPlus a)) -
              (∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * |l8aHn s n p| ∂(nuTildeV a))) +
            ((∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * |l8aHn s n p| ∂(nuTildeV a)) -
              (2 * ∫ u in U, ∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖)) +
            ((2 * ∫ u in U, ∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
              (∫ u in U, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1)) +
            ((∫ u in U, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) -
              (∫ u in A, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1)) := by ring
        rw [htot]
        have t1 := abs_add_le
          (((∫ p in P, |spinEvalT (s.Φ n) p| ∂(muPlus a)) -
              (∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * |l8aHn s n p| ∂(nuTildeV a))) +
            ((∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * |l8aHn s n p| ∂(nuTildeV a)) -
              (2 * ∫ u in U, ∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖)) +
            ((2 * ∫ u in U, ∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
              (∫ u in U, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1)))
          ((∫ u in U, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1) -
            (∫ u in A, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1))
        have t2 := abs_add_le
          (((∫ p in P, |spinEvalT (s.Φ n) p| ∂(muPlus a)) -
              (∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * |l8aHn s n p| ∂(nuTildeV a))) +
            ((∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * |l8aHn s n p| ∂(nuTildeV a)) -
              (2 * ∫ u in U, ∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖)))
          ((2 * ∫ u in U, ∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖) -
            (∫ u in U, ‖airyExtremal (u : ℂ)‖ / airyExtremalL1))
        have t3 := abs_add_le
          ((∫ p in P, |spinEvalT (s.Φ n) p| ∂(muPlus a)) -
            (∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * |l8aHn s n p| ∂(nuTildeV a)))
          ((∫ p in P ∩ l8aS10 a, l8aRetain s.C1 a R p * |l8aHn s n p| ∂(nuTildeV a)) -
            (2 * ∫ u in U, ∑ j ∈ Finset.range (s.J n), s.ω n j * ‖s.H n j (u : ℂ)‖))
        linarith
    exact ⟨fun ε hε => (hmaster ε hε).mono fun _ hn A hA => (hn A hA).1,
      fun ε hε => (hmaster ε hε).mono fun _ hn A hA => (hn A hA).2⟩
  -- Deduce `totalVariation Set.univ → 0` for both signed and absolute pushforwards
  have htv_sig : Tendsto (fun n =>
      (l8aSignedPushforward (s.a n) (s.Φ n) - l8aSignedLimit).totalVariation Set.univ) atTop (𝓝 0) := by
    refine tendsto_totalVariation_zero_of_uniform fun ε hε => ?_
    filter_upwards [hUnif_both.1 ε hε] with n hn A hA
    have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
    have hF_abs : Integrable (fun p => |spinEvalT (s.Φ n) p|) (muPlus (s.a n)) :=
      ((spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)).2.1
    have hF_int : Integrable (spinEvalT (s.Φ n)) (muPlus (s.a n)) :=
      hF_abs.mono' (continuous_spinEvalT (hfs.test n)).aestronglyMeasurable
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs])
    rw [sub_apply, l8aSignedPushforward_apply hF_int hA, l8aSignedLimit_apply hA]
    exact hn A hA
  have htv_abs : Tendsto (fun n =>
      (l8aAbsPushforward (s.a n) (s.Φ n) - l8aAbsLimit).totalVariation Set.univ) atTop (𝓝 0) := by
    refine tendsto_totalVariation_zero_of_uniform fun ε hε => ?_
    filter_upwards [hUnif_both.2 ε hε] with n hn A hA
    have ha2 : 2 ≤ s.a n := by linarith [hfs.a_ge n]
    have hF_abs : Integrable (fun p => |spinEvalT (s.Φ n) p|) (muPlus (s.a n)) :=
      ((spinZ_L0b_part1 ha2).choose_spec.2 (hfs.test n)).2.1
    rw [sub_apply, l8aAbsPushforward_apply hF_abs hA, l8aAbsLimit_apply hA]
    exact hn A hA
  exact ⟨htv_sig, htv_abs, hUnif_both.1, hUnif_both.2⟩

/-! ### Dependency checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_L8a_totalVariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinZ_L8a_totalVariation

end FormalResearch.ModularBootstrap.Spin.SpinZ
