module

public import FormalResearch.SignUncertainty.HankelRayVanishing
public import FormalResearch.SignUncertainty.HankelNegFeasibleNonempty
public import FormalResearch.SignUncertainty.HankelAttainment
public import FormalResearch.SignUncertainty.HankelBesselData
public import FormalResearch.SignUncertainty.HardyMellinIntertwiner
public import FormalResearch.SignUncertainty.CtIntroRadii

/-!
# `gt:7.9a` (3): the strict ordering `T_c^{+1} < T_c^{-1}` and `A_sign^+(d) < A_sign^-(d)` (Paper I)

Source: `CFT/sign_uncertainty/paper/general_theorems.tex`, `gt:7.9a` (3), last paragraph of the proof:
"Apply `ℐ_c` to a negative-eigenvalue minimizer at `T = T_c^{-1}`. Its tail integral is strictly positive for every
`Δ ≥ T` ... By continuity `ℐ_c f` is positive on `[T-δ, T]` for some `δ > 0` ... Thus `T_c^{+1} ≤ T - δ < T_c^{-1}`."

Proved here, unconditionally, for every real `c > 1/2`:
* `hankelT_pos_lt_neg`: `T_c^{+1} < T_c^{-1}` (`hankelT 1 c < hankelT (-1) c`).
  Route: nonemptiness of the `(-1)`-feasible class (`hankelFeasible_neg_nonempty`), an attained minimiser
  (`hankelAttainment_proved`, sites `∅`), the intertwiner `ℐ_c f` is `(+1)`-feasible (`intertwiner_feasible`, bridged to
  `IsHankelFeasible` by `HankelKernelData.isFeasible_iff` for `hankelKernelData`), its tail integral at `T` is strictly
  positive (`hankelEigenfn_eq_zero_of_ray`: an eigenfunction vanishing on a ray is zero) and `ℐ_c f` is continuous.
* `aSignPos_lt_aSignNeg`: `A_sign^+(d) < A_sign^-(d)` for every integer `d ≥ 2`, from the dictionary
  `hankel_euclid_dictionary` and `aSignNeg_sq_div_two_eq_hankelT`.

Not restated: `0 < T_c^{+1}` with the explicit lower bound and the finiteness `T_c^{-1} < ∞` of the paper's
`0 < T_c^{+1} < T_c^{-1} < ∞` (finiteness is the nonemptiness lemma; the infimum is attained by `hankelAttainment_proved`).
Axioms: `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped Real

namespace FormalResearch.SignUncertainty

open FormalResearch.Special

/-- The tail integral `∫_Δ^∞ f s^{c/2-1} ds` of a `(-1)`-feasible Hankel function at `T` is strictly positive for
`Δ = T` (`gt:7.9a` (3)): otherwise `f` vanishes on `(T, ∞)` and hence is zero. -/
lemma hankel_neg_tail_integral_pos {c T : ℝ} {f : ℝ → ℝ} (hc : 1 / 2 < c)
    (hf : IsHankelFeasible c (-1) T f) (hT : 0 < T) :
    0 < ∫ s in Ioi T, f s * s ^ (c / 2 - 1) := by
  have hc0 : 0 < c := by linarith
  set K : HankelKernelData c := hankelKernelData hc with hK
  have hKf : IsFeasible c K (-1) T f := (K.isFeasible_iff rfl _ _ _).mpr hf
  have hint0 : IntegrableOn (fun s => f s * s ^ (c / 2 - 1)) (Ioi 0) := by
    refine (intertwiner_integrable hc0 hKf.eigenfn).mono'
      (((hf.cont.mono Ioi_subset_Ici_self).mul
        (ContinuousOn.rpow_const continuousOn_id fun s hs =>
          Or.inl (ne_of_gt (mem_Ioi.mp hs)))).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.le _)]
  have hint : IntegrableOn (fun s => f s * s ^ (c / 2 - 1)) (Ioi T) :=
    hint0.mono_set (Ioi_subset_Ioi hT.le)
  have hnn : ∀ s ∈ Ioi T, 0 ≤ f s * s ^ (c / 2 - 1) := fun s hs =>
    mul_nonneg (hf.tail_nonneg s (le_of_lt hs)) (Real.rpow_nonneg (hT.trans hs).le _)
  have hge : 0 ≤ ∫ s in Ioi T, f s * s ^ (c / 2 - 1) :=
    setIntegral_nonneg measurableSet_Ioi hnn
  refine lt_of_le_of_ne hge fun h0 => ?_
  have hae : (fun s => f s * s ^ (c / 2 - 1)) =ᵐ[volume.restrict (Ioi T)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono hnn) hint).mp h0.symm
  have hcont : ContinuousOn (fun s => f s * s ^ (c / 2 - 1)) (Ioi T) :=
    (hf.cont.mono fun s hs => (hT.trans hs).le).mul
      (ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl (ne_of_gt (hT.trans hs)))
  have heq := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hcont continuousOn_const
  have hzero : ∀ s : ℝ, T + 1 ≤ s → f s = 0 := fun s hs => by
    have hsT : T < s := by linarith
    have := heq (mem_Ioi.mpr hsT)
    simp only [Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_right (Real.rpow_pos_of_pos (hT.trans hsT) _).ne'
  have hall := hankelEigenfn_eq_zero_of_ray hc (by norm_num : (-1 : ℝ) ≠ 0) hf.toIsHankelEigenfn
    (by linarith) hzero
  obtain ⟨Δ, hΔ, hne⟩ := hf.nonzero
  exact hne (hall Δ hΔ)

/-- **`gt:7.9a` (3), strict ordering of the thresholds** (`general_theorems.tex`): for every real `c > 1/2`,
`T_c^{+1} < T_c^{-1}`. Unconditional. -/
theorem hankelT_pos_lt_neg {c : ℝ} (hc : 1 / 2 < c) : hankelT 1 c < hankelT (-1) c := by
  have hc0 : 0 < c := by linarith
  obtain ⟨T₀, f₀, hf₀, -⟩ := hankelFeasible_neg_nonempty hc
  obtain ⟨Tm, fm, hmin⟩ := hankelAttainment_proved c hc (-1) (Or.inr rfl) ∅ (by simp)
    ⟨T₀, f₀, hf₀, by simp⟩
  have hfeas := hmin.feasible
  have hleast : IsLeast {T : ℝ | ∃ f, IsHankelFeasible c (-1) T f} Tm :=
    ⟨⟨fm, hfeas⟩, fun T ⟨f, hf⟩ => hmin.least T f hf (by simp)⟩
  have hneg : hankelT (-1) c = Tm := by
    unfold hankelT; exact hleast.csInf_eq
  rw [hneg]
  set K : HankelKernelData c := hankelKernelData hc with hK
  have hKf : IsFeasible c K (-1) Tm fm := (K.isFeasible_iff rfl _ _ _).mpr hfeas
  have hTm : 0 < Tm := feasible_threshold_pos hc0 hKf
  -- the intertwiner is `(+1)`-feasible at `Tm`
  have hg : IsFeasible c K 1 Tm (intertwiner c fm) := intertwiner_feasible hc0 hKf
  have hgH : IsHankelFeasible c 1 Tm (intertwiner c fm) := (K.isFeasible_iff rfl _ _ _).mp hg
  -- strict positivity at `Tm`
  have hgpos : 0 < intertwiner c fm Tm := by
    unfold intertwiner
    simp only [hTm, ↓reduceIte]
    exact mul_pos (Real.rpow_pos_of_pos hTm _) (hankel_neg_tail_integral_pos hc hfeas hTm)
  have hcont : ContinuousAt (intertwiner c fm) Tm :=
    (intertwiner_continuousOn hc0 hKf.eigenfn).continuousAt (Ici_mem_nhds hTm)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (lt_mem_nhds hgpos))
  set δ' : ℝ := min (δ / 2) (Tm / 2) with hδ'
  have hδ'pos : 0 < δ' := lt_min (by linarith) (by linarith)
  have hδ'le1 : δ' ≤ δ / 2 := min_le_left _ _
  have hδ'le2 : δ' ≤ Tm / 2 := min_le_right _ _
  have hfeas' : IsHankelFeasible c 1 (Tm - δ') (intertwiner c fm) := by
    refine ⟨hgH.toIsHankelEigenfn, hgH.nonzero, hgH.origin_sign, fun Δ hΔ => ?_⟩
    by_cases hΔT : Tm ≤ Δ
    · exact hgH.tail_nonneg Δ hΔT
    · have hd : dist Δ Tm < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      exact (hball hd).le
  have hbdd : BddBelow {T : ℝ | ∃ f, IsHankelFeasible c 1 T f} :=
    ⟨0, fun T ⟨f, hf⟩ => (feasible_threshold_pos hc0 ((K.isFeasible_iff rfl _ _ _).mpr hf)).le⟩
  have : hankelT 1 c ≤ Tm - δ' := csInf_le hbdd ⟨_, hfeas'⟩
  linarith

/-- **`gt:7.9a` (3), integer dimensions**: `A_sign^+(d) < A_sign^-(d)` for every integer `d ≥ 2`. Unconditional.
(`gt:7.9a` (3) last sentence; with the dictionary `gt:7.9`, `hankel_euclid_dictionary`.) -/
theorem aSignPos_lt_aSignNeg (d : ℕ) (hd : 2 ≤ d) : aSignPos d < aSignNeg d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : (1 / 2 : ℝ) < (d : ℝ) / 2 := by linarith
  have h := hankelT_pos_lt_neg hc
  have hp := (hankel_euclid_dictionary d hd).1
  have hn := aSignNeg_sq_div_two_eq_hankelT d hd
  rw [← hp, ← hn] at h
  have hsq : aSignPos d ^ 2 < aSignNeg d ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 (aSignNeg_nonneg d) hsq

/-- info: 'FormalResearch.SignUncertainty.hankelT_pos_lt_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hankelT_pos_lt_neg

/-- info: 'FormalResearch.SignUncertainty.aSignPos_lt_aSignNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aSignPos_lt_aSignNeg

end FormalResearch.SignUncertainty
