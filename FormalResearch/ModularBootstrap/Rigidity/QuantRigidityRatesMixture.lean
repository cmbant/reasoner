module

public import FormalResearch.ModularBootstrap.Rigidity.QuantRigidityRatesSrc
public import FormalResearch.ModularBootstrap.Mixtures.MixtureHB

/-!
# Quantitative Rigidity and Position Rates for Positive Mixtures in Original Parameter `c = n`

Paper sources:
* `CFT/modular_bootstrap/paper/positive_mixtures.tex` (Theorem PM(3), `pmix:main`;
  Lemma PM.1, `pmix:rebase`; Theorem PM.12(a), `pmix:rigidity`).
* `CFT/modular_bootstrap/paper/dual_spectrum.tex` (~190, `ds:primal` proof: rebased parameter
  `c' = c - 12 r_min` for strip continuation, with affine coordinate transport to original `c`).
* `CFT/modular_bootstrap/paper/rigidity.tex` (Theorem R, `rig:R` `(R1)`–`(R3)`).
* `CFT/modular_bootstrap/paper/spectral_rigidity.tex` (Corollary `sr:single-level`(a): stated in
  the original parameter `c = n` for positive finite mixtures `(H_{w,mix})`).

## Main declarations
* `rig_R_rates_mixture`: quantitative Theorem R (`(R1)`–`(R3)` with `E^{1/6}`, `E^{1/12}` rates)
  for every `M : MixtureData` in the **original** parameter `c'` (`tipRescaleSrc M.toSource c' g`,
  `fullLineSrc M.toSource c' g`, `tipTReal c' x`, and original error parameter
  `E = c'^{-1/3} log c' + |s₁(c') - s₁^*|`), proved via the exact holomorphic rebase identity
  `tipRescaleSrc M.toSource c g ζ = α · tipRescaleSrc M.rebase.toSource (c - 12 r_min) g (α ζ + δ)`
  with `α = ((c - 12 r_min)/c)^{1/6} = 1 - O(c⁻¹)` and `δ = O(c^{-1/3})`.
* `sr_single_level_position_rate_mixture`: quantitative `sr:single-level`(a) one-level cluster
  position rates for every `M : MixtureData` in the **original** Airy coordinate `uAiry (c n)`:
  `uAiry (c n) (tStar ⟨0, hK⟩ n) = airyZero 1 + O((c n)^{-1/3})` at `k = 1` and
  `uAiry (c n) (tStar k n) = airyNode k.1 + O_k((c n)^{-1/18} (log (c n))^{1/6})` for `2 ≤ k ≤ K`,
  absorbing the `O((c n)^{-1/3})` rebase shift of Lemma PM.1(c).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval ENNReal

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Blowup
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.TipFront
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure
open FormalResearch.Special
open FormalResearch.ArgPrinciple

/-! ### Section 1: Minimal Rebase Transport Helpers (`c` vs `c - 12 M.rmin`) -/

private lemma rebase_cardyVC (M : MixtureData) (a : ℝ) (z : ℂ) :
    M.rebase.toSource.cardyVC (a - M.rmin) z = M.toSource.cardyVC a z := by
  unfold MixtureData.toSource ShiftSource.cardyVC ShiftSource.ofAtoms cardyVSC
  rw [sIntC_atoms, sIntC_atoms]
  refine Finset.sum_congr rfl fun x _ => ?_
  show ((M.d x.1 * (-1 : ℝ) ^ x.2.card : ℝ) : ℂ) *
      kernelKC M.w ((a - M.rmin - (M.r x.1 - M.rmin + (M.Q x.1).shiftSum x.2) : ℝ) : ℂ) z =
    ((M.d x.1 * (-1 : ℝ) ^ x.2.card : ℝ) : ℂ) *
      kernelKC M.w ((a - (M.r x.1 + (M.Q x.1).shiftSum x.2) : ℝ) : ℂ) z
  congr 2
  push_cast
  ring

private noncomputable def rebaseSlope (c c' : ℝ) : ℝ :=
  (c' / c) ^ (1 / 6 : ℝ)

private noncomputable def rebaseShift (c c' : ℝ) : ℝ :=
  c' ^ (2 / 3 : ℝ) * (Real.sqrt (c / c') - 1) * xiStar

private noncomputable def rebaseAffC (c c' : ℝ) (ζ : ℂ) : ℂ :=
  (rebaseSlope c c' : ℂ) * ζ + (rebaseShift c c' : ℂ)

private lemma bScale_rebaseAffC {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (ζ : ℂ) :
    bScale c' (rebaseAffC c c' ζ) = (Real.sqrt (c / c') : ℂ) * bScale c ζ := by
  have h1 : tipEps c' * rebaseShift c c' = (Real.sqrt (c / c') - 1) * xiStar := by
    unfold tipEps rebaseShift
    have hm : c' ^ (-(2 / 3 : ℝ)) * c' ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc']; norm_num
    calc c' ^ (-(2 / 3 : ℝ)) * (c' ^ (2 / 3 : ℝ) * (Real.sqrt (c / c') - 1) * xiStar)
        = (c' ^ (-(2 / 3 : ℝ)) * c' ^ (2 / 3 : ℝ)) * (Real.sqrt (c / c') - 1) * xiStar := by ring
      _ = (Real.sqrt (c / c') - 1) * xiStar := by rw [hm, one_mul]
  have h2 : tipEps c' * rebaseSlope c c' = Real.sqrt (c / c') * tipEps c := by
    unfold tipEps rebaseSlope
    rw [Real.div_rpow hc'.le hc.le, Real.sqrt_eq_rpow, Real.div_rpow hc.le hc'.le]
    have hp1 : c' ^ (-(2 / 3 : ℝ)) * c' ^ (1 / 6 : ℝ) = (c' ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hc', ← Real.rpow_neg hc'.le]; norm_num
    have hp2 : (c ^ (1 / 6 : ℝ))⁻¹ = c ^ (1 / 2 : ℝ) * c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_neg hc.le, ← Real.rpow_add hc]; norm_num
    calc c' ^ (-(2 / 3 : ℝ)) * (c' ^ (1 / 6 : ℝ) / c ^ (1 / 6 : ℝ))
        = (c' ^ (-(2 / 3 : ℝ)) * c' ^ (1 / 6 : ℝ)) * (c ^ (1 / 6 : ℝ))⁻¹ := by ring
      _ = (c' ^ (1 / 2 : ℝ))⁻¹ * (c ^ (1 / 2 : ℝ) * c ^ (-(2 / 3 : ℝ))) := by rw [hp1, hp2]
      _ = c ^ (1 / 2 : ℝ) / c' ^ (1 / 2 : ℝ) * c ^ (-(2 / 3 : ℝ)) := by ring
  unfold bScale rebaseAffC
  have hexp : (xiStar : ℂ) + ((tipEps c' : ℝ) : ℂ) *
      (((rebaseSlope c c' : ℝ) : ℂ) * ζ + ((rebaseShift c c' : ℝ) : ℂ)) =
      (((xiStar + tipEps c' * rebaseShift c c' : ℝ) : ℂ)) +
        (((tipEps c' * rebaseSlope c c' : ℝ) : ℂ)) * ζ := by
    push_cast; ring
  rw [hexp, h1, h2]
  push_cast; ring

private lemma tipRescaleSrc_mixture_eq_rebase (M : MixtureData) {c : ℝ}
    (hc : 0 < c) (hc' : 0 < c - 12 * M.rmin) (g : ℝ → ℝ) (ζ : ℂ) :
    let c' := c - 12 * M.rmin
    tipRescaleSrc M.toSource c g ζ =
      (rebaseSlope c c' : ℂ) *
        tipRescaleSrc M.rebase.toSource c' g (rebaseAffC c c' ζ) := by
  intro c'
  have hc'_pos : 0 < c' := hc'
  have hb_eq : bScale c' (rebaseAffC c c' ζ) = (Real.sqrt (c / c') : ℂ) * bScale c ζ :=
    bScale_rebaseAffC hc hc'_pos ζ
  have hsq_eq : (c' : ℂ) * (bScale c' (rebaseAffC c c' ζ)) ^ 2 / 3 =
      (c : ℂ) * (bScale c ζ) ^ 2 / 3 := by
    rw [hb_eq]
    have hcr : c' * (Real.sqrt (c / c')) ^ 2 = c := by
      rw [Real.sq_sqrt (div_nonneg hc.le hc'_pos.le), mul_div_cancel₀ _ hc'_pos.ne']
    calc (c' : ℂ) * ((Real.sqrt (c / c') : ℂ) * bScale c ζ) ^ 2 / 3
        = (((c' * (Real.sqrt (c / c')) ^ 2 : ℝ)) : ℂ) * (bScale c ζ) ^ 2 / 3 := by
            push_cast; ring
      _ = (c : ℂ) * (bScale c ζ) ^ 2 / 3 := by rw [hcr]
  have hG_eq : hankelContinuationW M.rebase.toSource.w c' g (bScale c' (rebaseAffC c c' ζ)) =
      hankelContinuationW M.toSource.w c g (bScale c ζ) := by
    rw [M.rebase_toSource_w]
    unfold hankelContinuationW
    have hneg : -(c' : ℂ) * (bScale c' (rebaseAffC c c' ζ)) ^ 2 / 3 =
        -(c : ℂ) * (bScale c ζ) ^ 2 / 3 := by
      linear_combination -hsq_eq
    rw [hneg]
  have hV_eq : M.rebase.toSource.cardyVC (c' / 12)
      ((c' : ℂ) * (bScale c' (rebaseAffC c c' ζ)) ^ 2 / 3) =
      M.toSource.cardyVC (c / 12) ((c : ℂ) * (bScale c ζ) ^ 2 / 3) := by
    rw [hsq_eq, M.rebase_charge c, rebase_cardyVC M (c / 12)]
  have hM_eq : M.rebase.toSource.cardyNorm (c' / 12) g = M.toSource.cardyNorm (c / 12) g := by
    rw [M.rebase_charge c, M.rebase_cardyNorm (c / 12) g]
  have hpref_eq : rebaseSlope c c' * (tipEps c' * (2 * c' / 3) * Real.sqrt (c / c')) =
      tipEps c * (2 * c / 3) := by
    unfold rebaseSlope tipEps
    rw [Real.div_rpow hc'_pos.le hc.le, Real.sqrt_eq_rpow, Real.div_rpow hc.le hc'_pos.le]
    have hp1 : c' ^ (1 / 6 : ℝ) * (c' ^ (-(2 / 3 : ℝ)) * c') = c' ^ (1 / 2 : ℝ) := by
      conv_lhs => arg 2; arg 2; rw [← Real.rpow_one c']
      rw [← Real.rpow_add hc'_pos, ← Real.rpow_add hc'_pos]; norm_num
    have hp2 : c ^ (1 / 2 : ℝ) / c ^ (1 / 6 : ℝ) = c ^ (-(2 / 3 : ℝ)) * c := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]
      conv_rhs => arg 2; rw [← Real.rpow_one c]
      rw [← Real.rpow_add hc]; norm_num
    have hc'12_ne : c' ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc'_pos _).ne'
    calc (c' ^ (1 / 6 : ℝ) / c ^ (1 / 6 : ℝ)) *
          (c' ^ (-(2 / 3 : ℝ)) * (2 * c' / 3) * (c ^ (1 / 2 : ℝ) / c' ^ (1 / 2 : ℝ)))
        = (2 / 3 : ℝ) * ((c' ^ (1 / 6 : ℝ) * (c' ^ (-(2 / 3 : ℝ)) * c')) / c' ^ (1 / 2 : ℝ)) *
            (c ^ (1 / 2 : ℝ) / c ^ (1 / 6 : ℝ)) := by ring
      _ = (2 / 3 : ℝ) * 1 * (c ^ (-(2 / 3 : ℝ)) * c) := by
          rw [hp1, div_self hc'12_ne, hp2]
      _ = c ^ (-(2 / 3 : ℝ)) * (2 * c / 3) := by ring
  unfold tipRescaleSrc W_C_src
  rw [hG_eq, hV_eq, hM_eq, hb_eq]
  have hlhs_rhs :
      (rebaseSlope c c' : ℂ) *
        ((((tipEps c' : ℝ) : ℂ) * ((2 * c' / 3 : ℝ) : ℂ) *
          ((Real.sqrt (c / c') : ℂ) * bScale c ζ) *
          M.toSource.cardyVC (c / 12) ((c : ℂ) * (bScale c ζ) ^ 2 / 3)) *
          hankelContinuationW M.toSource.w c g (bScale c ζ) /
          (M.toSource.cardyNorm (c / 12) g : ℂ)) =
      (((rebaseSlope c c' * (tipEps c' * (2 * c' / 3) * Real.sqrt (c / c')) : ℝ) : ℂ)) *
        bScale c ζ * M.toSource.cardyVC (c / 12) ((c : ℂ) * (bScale c ζ) ^ 2 / 3) *
        hankelContinuationW M.toSource.w c g (bScale c ζ) /
        (M.toSource.cardyNorm (c / 12) g : ℂ) := by
    push_cast; ring
  rw [hlhs_rhs, hpref_eq]
  push_cast; ring

private lemma fullLineSrc_mixture_eq_rebase (M : MixtureData) {c : ℝ}
    (hc : 0 < c) (hc' : 0 < c - 12 * M.rmin) (g : ℝ → ℝ) (s : ℝ) :
    let c' := c - 12 * M.rmin
    fullLineSrc M.toSource c g s =
      (rebaseSlope c c' : ℂ) *
        fullLineSrc M.rebase.toSource c' g (rebaseSlope c c' * s + rebaseShift c c') := by
  intro c'
  rw [← indicator_tipRescaleSrc_eq_fullLineSrc M.toSource hc g s,
    ← indicator_tipRescaleSrc_eq_fullLineSrc M.rebase.toSource hc' g
      (rebaseSlope c c' * s + rebaseShift c c')]
  have hb_real : tipBReal c' (rebaseSlope c c' * s + rebaseShift c c') =
      Real.sqrt (c / c') * tipBReal c s := by
    have hC := congrArg Complex.re (bScale_rebaseAffC hc hc' (s : ℂ))
    have haff_cast : rebaseAffC c c' (s : ℂ) =
        (((rebaseSlope c c' * s + rebaseShift c c' : ℝ) : ℂ)) := by
      unfold rebaseAffC; push_cast; ring
    rw [haff_cast, bScale_ofReal, bScale_ofReal] at hC
    simpa using hC
  have hsqrt_pos : 0 < Real.sqrt (c / c') := Real.sqrt_pos.mpr (div_pos hc hc')
  have hmem_iff : s ∈ Ioi (tipSMin c) ↔
      rebaseSlope c c' * s + rebaseShift c c' ∈ Ioi (tipSMin c') := by
    rw [mem_Ioi, mem_Ioi, ← tipBReal_pos_iff hc, ← tipBReal_pos_iff hc', hb_real]
    exact ⟨fun h => mul_pos hsqrt_pos h, fun h => pos_of_mul_pos_right h hsqrt_pos.le⟩
  by_cases hs : s ∈ Ioi (tipSMin c)
  · have hs' : rebaseSlope c c' * s + rebaseShift c c' ∈ Ioi (tipSMin c') := hmem_iff.mp hs
    rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs',
      tipRescaleSrc_mixture_eq_rebase M hc hc' g (s : ℂ)]
    congr 2
    unfold rebaseAffC; push_cast; ring
  · have hs' : rebaseSlope c c' * s + rebaseShift c c' ∉ Ioi (tipSMin c') :=
      fun h => hs (hmem_iff.mpr h)
    rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs', mul_zero]

private lemma rebase_slope_shift_bounds {c Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hc_two : 2 * Δ ≤ c) (hc_ge2 : 2 ≤ c) :
    let c' := c - Δ
    (1 / 2 ≤ rebaseSlope c c' ∧ rebaseSlope c c' ≤ 1) ∧
    (0 ≤ 1 - rebaseSlope c c' ∧ 1 - rebaseSlope c c' ≤ Δ / c) ∧
    (0 ≤ rebaseShift c c' ∧ rebaseShift c c' ≤ 2 * Δ * xiStar * c ^ (-(1 / 3 : ℝ))) := by
  intro c'
  have hc_pos : 0 < c := by linarith only [hc_ge2]
  have hc'_ge_half : c / 2 ≤ c' := by dsimp [c']; linarith only [hc_two]
  have hc'_pos : 0 < c' := by linarith only [hc_pos, hc'_ge_half]
  have hc'_le_c : c' ≤ c := by dsimp [c']; linarith only [hΔ]
  have hq_pos : 0 < c' / c := div_pos hc'_pos hc_pos
  have hq_le1 : c' / c ≤ 1 := div_le_one_of_le₀ hc'_le_c hc_pos.le
  have hq_ge_half : 1 / 2 ≤ c' / c := by
    rw [div_le_div_iff₀ (by norm_num) hc_pos]; linarith only [hc'_ge_half]
  have hα_pos : 0 < rebaseSlope c c' := Real.rpow_pos_of_pos hq_pos _
  have hα_le1 : rebaseSlope c c' ≤ 1 := by
    unfold rebaseSlope
    calc (c' / c) ^ (1 / 6 : ℝ) ≤ (1 : ℝ) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow hq_pos.le hq_le1 (by norm_num)
      _ = 1 := Real.one_rpow _
  have hα_ge_half : 1 / 2 ≤ rebaseSlope c c' := by
    unfold rebaseSlope
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 2 : ℝ) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ (c' / c) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hq_ge_half (by norm_num)
  have hα_pow6 : (rebaseSlope c c') ^ 6 = c' / c := by
    unfold rebaseSlope
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
  have hα_pow_le : (rebaseSlope c c') ^ 6 ≤ rebaseSlope c c' :=
    pow_le_of_le_one hα_pos.le hα_le1 (by decide)
  have h1_sub_α : 1 - rebaseSlope c c' ≤ Δ / c := by
    have h1 : 1 - (rebaseSlope c c') ^ 6 = Δ / c := by
      rw [hα_pow6]; dsimp [c']; field_simp [hc_pos.ne']; ring
    linarith only [hα_pow_le, h1]
  have hratio_ge1 : 1 ≤ c / c' := (one_le_div hc'_pos).mpr hc'_le_c
  have hsqrt_ge1 : 1 ≤ Real.sqrt (c / c') := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (c / c') := Real.sqrt_le_sqrt hratio_ge1
  have hδ_nn : 0 ≤ rebaseShift c c' := by
    unfold rebaseShift
    have h1 : 0 ≤ Real.sqrt (c / c') - 1 := sub_nonneg.mpr hsqrt_ge1
    have h2 : 0 < xiStar := xiStar_pos
    positivity
  have hsqrt_sub_le : Real.sqrt (c / c') - 1 ≤ Δ / c' := by
    have hprod : (Real.sqrt (c / c') - 1) * (Real.sqrt (c / c') + 1) = Δ / c' := by
      calc (Real.sqrt (c / c') - 1) * (Real.sqrt (c / c') + 1)
          = (Real.sqrt (c / c')) ^ 2 - 1 := by ring
        _ = c / c' - 1 := by rw [Real.sq_sqrt (div_nonneg hc_pos.le hc'_pos.le)]
        _ = Δ / c' := by field_simp [hc'_pos.ne']; dsimp [c']; ring
    have hsum_ge1 : 1 ≤ Real.sqrt (c / c') + 1 := by linarith only [hsqrt_ge1]
    nlinarith only [hprod, hsum_ge1, hsqrt_ge1]
  have hc'_m13_le : c' ^ (-(1 / 3 : ℝ)) ≤ 2 * c ^ (-(1 / 3 : ℝ)) := by
    have hhalf_pos : 0 < c / 2 := half_pos hc_pos
    have h1 : c' ^ (-(1 / 3 : ℝ)) ≤ (c / 2) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hhalf_pos hc'_ge_half (by norm_num)
    have h2 : (c / 2) ^ (-(1 / 3 : ℝ)) = (2 : ℝ) ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ)) := by
      rw [Real.div_rpow hc_pos.le (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
    have h2_le : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hc_pos.le _))
  have hδ_le : rebaseShift c c' ≤ 2 * Δ * xiStar * c ^ (-(1 / 3 : ℝ)) := by
    unfold rebaseShift
    have hξ : 0 < xiStar := xiStar_pos
    have hpow : c' ^ (2 / 3 : ℝ) / c' = c' ^ (-(1 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc'_pos]; norm_num
    calc c' ^ (2 / 3 : ℝ) * (Real.sqrt (c / c') - 1) * xiStar
        ≤ c' ^ (2 / 3 : ℝ) * (Δ / c') * xiStar :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt_sub_le (Real.rpow_nonneg hc'_pos.le _)) hξ.le
      _ = Δ * xiStar * (c' ^ (2 / 3 : ℝ) / c') := by ring
      _ = Δ * xiStar * c' ^ (-(1 / 3 : ℝ)) := by rw [hpow]
      _ ≤ Δ * xiStar * (2 * c ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hc'_m13_le (by positivity)
      _ = 2 * Δ * xiStar * c ^ (-(1 / 3 : ℝ)) := by ring
  exact ⟨⟨hα_ge_half, hα_le1⟩, ⟨sub_nonneg.mpr hα_le1, h1_sub_α⟩, ⟨hδ_nn, hδ_le⟩⟩

private lemma rebase_s1_and_uAiry_eq {c c' t : ℝ} (hc : 0 < c) (hc' : 0 < c') (_ht : 0 ≤ t) :
    let s := (Real.sqrt (3 * t / c) - xiStar) / tipEps c
    let s' := (Real.sqrt (3 * t / c') - xiStar) / tipEps c'
    s' = rebaseSlope c c' * s + rebaseShift c c' ∧
    uAiry c' t = rebaseSlope c c' * uAiry c t - betaTip * rebaseShift c c' := by
  intro s s'
  have hε : tipEps c ≠ 0 := (tipEps_pos hc).ne'
  have hε' : tipEps c' ≠ 0 := (tipEps_pos hc').ne'
  have hbs : bScale c (s : ℂ) = ((Real.sqrt (3 * t / c) : ℝ) : ℂ) := by
    rw [bScale_ofReal]; congr 1; unfold tipBReal; dsimp [s]; field_simp [hε]; ring
  have hbs' : bScale c' (s' : ℂ) = ((Real.sqrt (3 * t / c') : ℝ) : ℂ) := by
    rw [bScale_ofReal]; congr 1; unfold tipBReal; dsimp [s']; field_simp [hε']; ring
  have haff_b := bScale_rebaseAffC hc hc' (s : ℂ)
  rw [hbs] at haff_b
  have hsqrt_mul : Real.sqrt (c / c') * Real.sqrt (3 * t / c) = Real.sqrt (3 * t / c') := by
    rw [← Real.sqrt_mul (div_nonneg hc.le hc'.le)]
    congr 1; field_simp [hc.ne', hc'.ne']
  have haff_re : tipBReal c' (rebaseSlope c c' * s + rebaseShift c c') =
      Real.sqrt (3 * t / c') := by
    have hC := congrArg Complex.re haff_b
    have hcast : rebaseAffC c c' (s : ℂ) =
        (((rebaseSlope c c' * s + rebaseShift c c' : ℝ) : ℂ)) := by
      unfold rebaseAffC; push_cast; ring
    rw [hcast, bScale_ofReal] at hC
    have hmul_re : ((Real.sqrt (c / c') : ℂ) * ((Real.sqrt (3 * t / c) : ℝ) : ℂ)).re =
        Real.sqrt (c / c') * Real.sqrt (3 * t / c) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [Complex.ofReal_re, hmul_re, hsqrt_mul] at hC
    exact hC
  have hs'_b : tipBReal c' s' = Real.sqrt (3 * t / c') := by
    unfold tipBReal; dsimp [s']; field_simp [hε']; ring
  have hs_eq : s' = rebaseSlope c c' * s + rebaseShift c c' := by
    have heq : tipBReal c' s' = tipBReal c' (rebaseSlope c c' * s + rebaseShift c c') :=
      hs'_b.trans haff_re.symm
    unfold tipBReal at heq
    exact mul_left_cancel₀ hε' (by linarith only [heq])
  have hu_of_s : ∀ {x : ℝ}, 0 < x →
      uAiry x t = -betaTip * ((Real.sqrt (3 * t / x) - xiStar) / tipEps x) := fun {x} hx => by
    unfold uAiry tipEps
    rw [Real.rpow_neg hx.le, div_inv_eq_mul]
    ring
  refine ⟨hs_eq, ?_⟩
  rw [hu_of_s hc', hu_of_s hc]
  change -betaTip * s' = rebaseSlope c c' * (-betaTip * s) - betaTip * rebaseShift c c'
  rw [hs_eq]; ring

private lemma uAiry_mixture_sub_le {c Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hc_two : 2 * Δ ≤ c) (hc_ge2 : 2 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    let c' := c - Δ
    |uAiry c t - uAiry c' t| ≤
      (Δ / c) * |uAiry c t| + 2 * betaTip * Δ * xiStar * c ^ (-(1 / 3 : ℝ)) ∧
    |uAiry c t - uAiry c' t| ≤
      2 * ((Δ / c) * |uAiry c' t| + 2 * betaTip * Δ * xiStar * c ^ (-(1 / 3 : ℝ))) := by
  intro c'
  have hc_pos : 0 < c := by linarith only [hc_ge2]
  have hc'_pos : 0 < c' := by dsimp [c']; linarith only [hc_two, hc_ge2]
  obtain ⟨⟨hα_half, hα_le1⟩, ⟨h1α_nn, h1α_le⟩, ⟨hδ_nn, hδ_le⟩⟩ :=
    rebase_slope_shift_bounds hΔ hc_two hc_ge2
  have hu_eq := (rebase_s1_and_uAiry_eq hc_pos hc'_pos ht).2
  have hb_pos : 0 < betaTip := betaTip_pos
  have h1 : |uAiry c t - uAiry c' t| ≤
      (Δ / c) * |uAiry c t| + 2 * betaTip * Δ * xiStar * c ^ (-(1 / 3 : ℝ)) := by
    have hid : uAiry c t - uAiry c' t =
        (1 - rebaseSlope c c') * uAiry c t + betaTip * rebaseShift c c' := by
      linarith only [hu_eq]
    rw [hid]
    have htri := abs_add_le ((1 - rebaseSlope c c') * uAiry c t) (betaTip * rebaseShift c c')
    rw [abs_mul, abs_of_nonneg h1α_nn, abs_mul, abs_of_pos hb_pos, abs_of_nonneg hδ_nn] at htri
    have hm1 := mul_le_mul_of_nonneg_right h1α_le (abs_nonneg (uAiry c t))
    have hm2 := mul_le_mul_of_nonneg_left hδ_le hb_pos.le
    linarith only [htri, hm1, hm2]
  refine ⟨h1, ?_⟩
  have hα_pos : 0 < rebaseSlope c c' := lt_of_lt_of_le (by norm_num) hα_half
  have hid2 : rebaseSlope c c' * (uAiry c t - uAiry c' t) =
      (1 - rebaseSlope c c') * uAiry c' t + betaTip * rebaseShift c c' := by
    linarith only [hu_eq]
  have habs2 := congrArg abs hid2
  rw [abs_mul, abs_of_pos hα_pos] at habs2
  have htri := abs_add_le ((1 - rebaseSlope c c') * uAiry c' t) (betaTip * rebaseShift c c')
  rw [abs_mul, abs_of_nonneg h1α_nn, abs_mul, abs_of_pos hb_pos, abs_of_nonneg hδ_nn] at htri
  have hm1 := mul_le_mul_of_nonneg_right h1α_le (abs_nonneg (uAiry c' t))
  have hm2 := mul_le_mul_of_nonneg_left hδ_le hb_pos.le
  have hprod_le : (1 / 2 : ℝ) * |uAiry c t - uAiry c' t| ≤
      rebaseSlope c c' * |uAiry c t - uAiry c' t| :=
    mul_le_mul_of_nonneg_right hα_half (abs_nonneg _)
  linarith only [habs2, htri, hm1, hm2, hprod_le]

private lemma integral_affine_real_eq {α : ℝ} (hα : 0 < α) (δ : ℝ) (h : ℝ → ℝ) :
    (∫ s : ℝ, α * h (α * s + δ)) = ∫ u : ℝ, h u := by
  have hf' : ∀ x ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun s : ℝ => α * s + δ) α univ x := fun x _ => by
    have hd : HasDerivAt (fun s : ℝ => α * s + δ) α x := by
      simpa using ((hasDerivAt_id x).const_mul α).add_const δ
    exact hd.hasDerivWithinAt
  have hinj : InjOn (fun s : ℝ => α * s + δ) univ := fun x _ y _ hxy =>
    mul_left_cancel₀ hα.ne' (by dsimp only at hxy; linarith only [hxy])
  have himg : (fun s : ℝ => α * s + δ) '' univ = univ := by
    ext u
    refine ⟨fun _ => trivial, fun _ => ⟨(u - δ) / α, trivial, ?_⟩⟩
    field_simp [hα.ne']; ring
  have hcov := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hf' hinj h
  rw [himg, Measure.restrict_univ, abs_of_pos hα] at hcov
  simpa only [smul_eq_mul] using hcov.symm

/-! ### Section 2: Quantitative Theorem R (`rig:R`, `(R1)`–`(R3)`) for Positive Mixtures -/

/-- **Quantitative Theorem R (`rig:R`, `(R1)`–`(R3)`) for positive finite mixtures `(H_{w,mix})`
in the original parameter `c' = n`**
(`CFT/modular_bootstrap/paper/rigidity.tex`, Theorem R and second Remark bullet;
`CFT/modular_bootstrap/paper/positive_mixtures.tex`, Theorem PM(3), Lemma PM.1, Theorem PM.12(a)):
For every `M : MixtureData` and every asymptotic family of weakly feasible mixed tests `g` along
`c' → ∞` satisfying `Att` in the original parameter `c'`
(`(leastThreshold (g j) - ξ̄ (c' j)) / (c' j)^{1/3} → Aopt`), write
`Φ_j := tipRescaleSrc M.toSource (c' j) (g j)`,
`s₁(c' j) := (√(3 leastThreshold (g j) / c' j) - ξ_*) / tipEps (c' j)`,
`γ_j := M.toSource.gVac (c' j / 12) (g j) / (2π M_mix[g j])`, and
`E_j := (c' j)^{-1/3} log (c' j) + |s₁(c' j) - s₁^*|` (`s₁^* = s1 = |a₁| / β`):
* `s₁(c' j) → s₁^*`, `0 < E_j` eventually, and `E_j → 0`;
* **(R1)** for every radius `R₀ > 0` and every derivative order `k : ℕ`,
  `sup_{‖z‖ ≤ R₀} ‖(Φ_j)^{(k)}(z) - Φ_*^{(k)}(z)‖ = O_{R₀, k}(E_j^{1/6})`;
* **(R2)** `∫_ℝ ‖fullLineSrc M.toSource (c' j) (g j) s - Φ_*(s)‖ ds = O(E_j^{1/6})` and
  `0 ≤ γ_j = O(E_j^{1/6})`;
* **(R3)** for each fixed `n ≥ 2`, isolating disc `ball s_n r₀` with Rouché zero count `2`,
  general zero-location rate `O_n(E_j^{1/12})`, complex double-zero rate `O_n(E_j^{1/6})`, and
  automatic real-double-zero rate `O_n(E_j^{1/6})` with exact real `g_j`-zero correspondence
  `Φ_j(x) = 0 ↔ g_j(tipTReal (c' j) x) = 0`. -/
theorem rig_R_rates_mixture (M : MixtureData)
    {ι : Type*} {p : Filter ι}
    {c' : ι → ℝ} (hc' : Tendsto c' p atTop) (g : ι → ℝ → ℝ)
    (hg : ∀ᶠ j in p, ∃ T : ℝ, M.toSource.IsWeaklyFeasible (c' j / 12) T (g j))
    (hAtt : Tendsto (fun j => (leastThreshold (g j) - xiBar * c' j) / (c' j) ^ (1 / 3 : ℝ))
      p (nhds Aopt)) :
    let Φ : ι → ℂ → ℂ := fun j => tipRescaleSrc M.toSource (c' j) (g j)
    let s₁ : ι → ℝ := fun j =>
      (Real.sqrt (3 * leastThreshold (g j) / c' j) - xiStar) / tipEps (c' j)
    let γ : ι → ℝ := fun j =>
      M.toSource.gVac (c' j / 12) (g j) / (2 * Real.pi * M.toSource.cardyNorm (c' j / 12) (g j))
    let E : ι → ℝ := fun j => (c' j) ^ (-(1 / 3 : ℝ)) * Real.log (c' j) + |s₁ j - s1|
    (Tendsto s₁ p (nhds s1) ∧ (∀ᶠ j in p, 0 < E j) ∧ Tendsto E p (nhds 0)) ∧
    (∀ R₀ : ℝ, 0 < R₀ → ∀ k : ℕ, ∃ C_k : ℝ, 0 < C_k ∧
      ∀ᶠ j in p, ∀ z ∈ closedBall (0 : ℂ) R₀,
        ‖iteratedDeriv k (Φ j) z - iteratedDeriv k phiStar z‖ ≤
          C_k * (E j) ^ (1 / 6 : ℝ)) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ j in p,
      (∫ s : ℝ, ‖fullLineSrc M.toSource (c' j) (g j) s - phiStar (s : ℂ)‖) ≤
        C₂ * (E j) ^ (1 / 6 : ℝ) ∧
      0 ≤ γ j ∧ |γ j| ≤ C₂ * (E j) ^ (1 / 6 : ℝ)) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ (r₀ C_n : ℝ), 0 < r₀ ∧ 0 < C_n ∧
      (∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ j in p,
        (∀ z ∈ sphere (sNode n : ℂ) r, Φ j z ≠ 0) ∧
        zeroCount (Φ j) (sNode n : ℂ) r = 2) ∧
      (∀ᶠ j in p,
        (∀ z ∈ ball (sNode n : ℂ) r₀, Φ j z = 0 →
          ‖z - (sNode n : ℂ)‖ ≤ C_n * (E j) ^ (1 / 12 : ℝ)) ∧
        (∀ ζ ∈ ball (sNode n : ℂ) r₀, Φ j ζ = 0 → deriv (Φ j) ζ = 0 →
          ‖ζ - (sNode n : ℂ)‖ ≤ C_n * (E j) ^ (1 / 6 : ℝ)) ∧
        (∀ x : ℝ, |x - sNode n| < r₀ →
          (Φ j (x : ℂ) = 0 ↔ g j (tipTReal (c' j) x) = 0) ∧
          (Φ j (x : ℂ) = 0 →
            deriv (Φ j) (x : ℂ) = 0 ∧ |x - sNode n| ≤ C_n * (E j) ^ (1 / 6 : ℝ))))) := by
  intro Φ s₁ γ E
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  let C : CommonSource := M.rebase.commonSource hi₀
  let Δ : ℝ := 12 * M.rmin
  have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; exact mul_nonneg (by norm_num) M.rmin_nonneg
  let c_reb : ι → ℝ := fun j => c' j - Δ
  have hc_reb : Tendsto c_reb p atTop := by
    have h1 := tendsto_atTop_add_const_right p (-Δ) hc'
    simpa only [c_reb, Function.comp_def, sub_eq_add_neg] using h1
  have hg_reb : ∀ᶠ j in p, ∃ T : ℝ, C.src.IsWeaklyFeasible (c_reb j / 12) T (g j) := by
    refine hg.mono fun j ⟨T, hwf⟩ => ⟨T, ?_⟩
    change M.rebase.toSource.IsWeaklyFeasible ((c' j - 12 * M.rmin) / 12) T (g j)
    rw [M.rebase_charge, M.rebase_isWeaklyFeasible_iff]
    exact hwf
  -- Transport `Att` from original parameter `c'` to rebased parameter `c_reb = c' - 12 r_min`
  have hAtt_reb :
      Tendsto (fun j => (leastThreshold (g j) - xiBar * c_reb j) / (c_reb j) ^ (1 / 3 : ℝ))
        p (nhds Aopt) := by
    have hrat1 : Tendsto (fun j => c' j / c_reb j) p (nhds 1) := by
      have hinv : Tendsto (fun j => 1 - Δ / c' j) p (nhds 1) := by
        simpa only [sub_zero] using
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hc')
      have hinv' := hinv.inv₀ one_ne_zero
      rw [inv_one] at hinv'
      refine hinv'.congr' ?_
      filter_upwards [hc'.eventually (eventually_gt_atTop Δ),
        hc'.eventually (eventually_gt_atTop (0 : ℝ))] with j hj1 hj0
      have hcr : 0 < c' j - Δ := sub_pos.mpr hj1
      dsimp [c_reb]
      field_simp [hj0.ne', hcr.ne']
    have hrat13 : Tendsto (fun j => (c' j / c_reb j) ^ (1 / 3 : ℝ)) p (nhds 1) := by
      have h1 := (Real.continuousAt_rpow_const 1 (1 / 3 : ℝ) (Or.inl one_ne_zero)).tendsto.comp hrat1
      simpa only [Function.comp_def, Real.one_rpow] using h1
    have hshift0 : Tendsto (fun j => (xiBar * Δ) / (c_reb j) ^ (1 / 3 : ℝ)) p (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc_reb)
    have hcomb : Tendsto (fun j =>
        ((leastThreshold (g j) - xiBar * c' j) / (c' j) ^ (1 / 3 : ℝ)) *
          (c' j / c_reb j) ^ (1 / 3 : ℝ) + (xiBar * Δ) / (c_reb j) ^ (1 / 3 : ℝ))
        p (nhds Aopt) := by
      simpa only [mul_one, add_zero] using (hAtt.mul hrat13).add hshift0
    refine hcomb.congr' ?_
    filter_upwards [hc'.eventually (eventually_gt_atTop (0 : ℝ)),
      hc_reb.eventually (eventually_gt_atTop (0 : ℝ))] with j hcp hcrp
    rw [Real.div_rpow hcp.le hcrp.le]
    have hp1 : (c' j) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hcp _).ne'
    have hp2 : (c_reb j) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hcrp _).ne'
    dsimp [c_reb] at hp2 ⊢
    field_simp [hp1, hp2]; ring
  obtain ⟨⟨hs₁_reb_lim, hE_reb_pos, hE_reb_lim⟩, hR1_reb, ⟨C₂_reb, hC₂_reb_pos, hR2_reb⟩, _⟩ :=
    rig_R_rates_src C hc_reb g hg_reb hAtt_reb
  obtain ⟨c₀_H_reb, _, hholo_reb⟩ := tipRescaleSrc_holo_exists C
  -- `s₁ → s1`, `0 < E` eventually, `E → 0` in the original parameter `c'`
  have hs₁_lim : Tendsto s₁ p (nhds s1) := tendsto_tipS1_of_att hc' hAtt
  have hlog_lim : Tendsto (fun j => (c' j) ^ (-(1 / 3 : ℝ)) * Real.log (c' j)) p (nhds 0) :=
    tendsto_rpow_neg_third_mul_log.comp hc'
  have habs_lim : Tendsto (fun j => |s₁ j - s1|) p (nhds 0) := by
    have hsub : Tendsto (fun j => s₁ j - s1) p (nhds 0) := by
      simpa only [sub_self] using hs₁_lim.sub_const s1
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hsub
  have hE_lim : Tendsto E p (nhds 0) := by
    simpa only [add_zero] using hlog_lim.add habs_lim
  have hE_pos : ∀ᶠ j in p, 0 < E j := by
    filter_upwards [hc'.eventually (eventually_ge_atTop (Real.exp 1))] with j hcj
    have hcp : 0 < c' j := lt_of_lt_of_le (Real.exp_pos 1) hcj
    have hlg : 1 ≤ Real.log (c' j) := by
      have h1 := Real.log_le_log (Real.exp_pos 1) hcj
      rwa [Real.log_exp] at h1
    have ht1 : 0 < (c' j) ^ (-(1 / 3 : ℝ)) * Real.log (c' j) :=
      mul_pos (Real.rpow_pos_of_pos hcp _) (lt_of_lt_of_le zero_lt_one hlg)
    have ht2 : 0 ≤ |s₁ j - s1| := abs_nonneg _
    dsimp [E]
    linarith only [ht1, ht2]
  -- Comparison `E_reb j ≤ K_mix * E j` and `c'^{-1/18} ≤ (E j)^{1/6}`
  let s₁_reb : ι → ℝ := fun j =>
    (Real.sqrt (3 * leastThreshold (g j) / c_reb j) - xiStar) / tipEps (c_reb j)
  let E_reb : ι → ℝ := fun j =>
    (c_reb j) ^ (-(1 / 3 : ℝ)) * Real.log (c_reb j) + |s₁_reb j - s1|
  let K_mix : ℝ := 2 + Δ * (|s1| + 2 * xiStar)
  have hKmix_pos : 0 < K_mix := by
    have ha : 0 ≤ |s1| := abs_nonneg _
    have hξ : 0 < xiStar := xiStar_pos
    dsimp [K_mix]; positivity
  have h_mix_ev : ∀ᶠ j in p,
      2 ≤ c' j ∧
      0 < c' j ∧
      0 < c_reb j ∧
      2 * Δ ≤ c' j ∧
      Real.exp 1 ≤ c_reb j ∧
      C.a₀ ≤ c_reb j / 12 ∧
      M.toSource.IsWeaklyFeasible (c' j / 12) (leastThreshold (g j)) (g j) ∧
      C.src.IsWeaklyFeasible (c_reb j / 12) (leastThreshold (g j)) (g j) ∧
      C.src.IsSlackFeasible (c_reb j / 12) (leastThreshold (g j)) 0 (g j) ∧
      0 < E j ∧
      0 < E_reb j ∧
      E_reb j ≤ K_mix * E j ∧
      (E_reb j) ^ (1 / 6 : ℝ) ≤ K_mix ^ (1 / 6 : ℝ) * (E j) ^ (1 / 6 : ℝ) ∧
      (c' j) ^ (-(1 / 18 : ℝ)) ≤ (E j) ^ (1 / 6 : ℝ) := by
    filter_upwards [hc'.eventually (eventually_ge_atTop (max 2 (2 * Δ))),
      hc_reb.eventually (eventually_ge_atTop (max (Real.exp 1) (24 * C.a₀))),
      hg] with j hc_j hcr_j ⟨T, hwf_orig⟩
    have hc_ge2 : 2 ≤ c' j := (le_max_left _ _).trans hc_j
    have hc_2Δ : 2 * Δ ≤ c' j := (le_max_right _ _).trans hc_j
    have hc_pos : 0 < c' j := by linarith only [hc_ge2]
    have hcr_exp : Real.exp 1 ≤ c_reb j := (le_max_left _ _).trans hcr_j
    have hcr_pos : 0 < c_reb j := lt_of_lt_of_le (Real.exp_pos 1) hcr_exp
    have hc_exp : Real.exp 1 ≤ c' j := hcr_exp.trans (by dsimp [c_reb]; linarith only [hΔ_nn])
    have hcr_24 : 24 * C.a₀ ≤ c_reb j := (le_max_right _ _).trans hcr_j
    have ha0 : 0 < C.a₀ := (C.at_ le_rfl).pos
    have hcr_12 : 12 * C.a₀ ≤ c_reb j := by linarith only [hcr_24, ha0]
    have ha_reb : C.a₀ ≤ c_reb j / 12 := by linarith only [hcr_12]
    have hwf_reb_T : C.src.IsWeaklyFeasible (c_reb j / 12) T (g j) := by
      change M.rebase.toSource.IsWeaklyFeasible ((c' j - 12 * M.rmin) / 12) T (g j)
      rw [M.rebase_charge, M.rebase_isWeaklyFeasible_iff]; exact hwf_orig
    obtain ⟨hwf_reb_lt, hsf_reb, _, _⟩ :=
      isSlackFeasible_zero_of_isWeaklyFeasible_src C hcr_12 hwf_reb_T
    have hwf_orig_lt : M.toSource.IsWeaklyFeasible (c' j / 12) (leastThreshold (g j)) (g j) := by
      rw [← M.rebase_isWeaklyFeasible_iff, ← M.rebase_charge]
      exact hwf_reb_lt
    have hlg_c : 1 ≤ Real.log (c' j) := by
      have h1 := Real.log_le_log (Real.exp_pos 1) hc_exp
      rwa [Real.log_exp] at h1
    have hlg_cr : 1 ≤ Real.log (c_reb j) := by
      have h1 := Real.log_le_log (Real.exp_pos 1) hcr_exp
      rwa [Real.log_exp] at h1
    have hlg_le : Real.log (c_reb j) ≤ Real.log (c' j) :=
      Real.log_le_log hcr_pos (by dsimp [c_reb]; linarith only [hΔ_nn])
    have hEj_pos : 0 < E j := by
      have ht1 : 0 < (c' j) ^ (-(1 / 3 : ℝ)) * Real.log (c' j) :=
        mul_pos (Real.rpow_pos_of_pos hc_pos _) (lt_of_lt_of_le zero_lt_one hlg_c)
      have ht2 : 0 ≤ |s₁ j - s1| := abs_nonneg _
      dsimp [E]; linarith only [ht1, ht2]
    have hEreb_pos : 0 < E_reb j := by
      have ht1 : 0 < (c_reb j) ^ (-(1 / 3 : ℝ)) * Real.log (c_reb j) :=
        mul_pos (Real.rpow_pos_of_pos hcr_pos _) (lt_of_lt_of_le zero_lt_one hlg_cr)
      have ht2 : 0 ≤ |s₁_reb j - s1| := abs_nonneg _
      dsimp [E_reb]; linarith only [ht1, ht2]
    have hc_m13_le_E : (c' j) ^ (-(1 / 3 : ℝ)) ≤ E j := by
      have hrp : 0 < (c' j) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc_pos _
      have h1 : (c' j) ^ (-(1 / 3 : ℝ)) ≤ (c' j) ^ (-(1 / 3 : ℝ)) * Real.log (c' j) :=
        le_mul_of_one_le_right hrp.le hlg_c
      have h2 : 0 ≤ |s₁ j - s1| := abs_nonneg _
      dsimp [E]; linarith only [h1, h2]
    have hc18_le : (c' j) ^ (-(1 / 18 : ℝ)) ≤ (E j) ^ (1 / 6 : ℝ) := by
      calc (c' j) ^ (-(1 / 18 : ℝ))
          = ((c' j) ^ (-(1 / 3 : ℝ))) ^ (1 / 6 : ℝ) := by
              rw [← Real.rpow_mul hc_pos.le]; norm_num
        _ ≤ (E j) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hc_pos.le _) hc_m13_le_E (by norm_num)
    obtain ⟨⟨_, hα_le1⟩, ⟨h1α_nn, h1α_le⟩, ⟨hδ_nn, hδ_le⟩⟩ :=
      rebase_slope_shift_bounds hΔ_nn hc_2Δ hc_ge2
    have hs₁_rel : s₁_reb j =
        rebaseSlope (c' j) (c_reb j) * s₁ j + rebaseShift (c' j) (c_reb j) :=
      (rebase_s1_and_uAiry_eq hc_pos hcr_pos (leastThreshold_nonneg (g j))).1
    have hα_pos : 0 < rebaseSlope (c' j) (c_reb j) :=
      Real.rpow_pos_of_pos (div_pos hcr_pos hc_pos) _
    have hs₁_diff : s₁_reb j - s1 =
        rebaseSlope (c' j) (c_reb j) * (s₁ j - s1) -
          (1 - rebaseSlope (c' j) (c_reb j)) * s1 + rebaseShift (c' j) (c_reb j) := by
      rw [hs₁_rel]; ring
    have hc_inv_le : Δ / c' j ≤ Δ * (c' j) ^ (-(1 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      have h1 : (c' j) ^ (-1 : ℝ) ≤ (c' j) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hc_ge2]) (by norm_num)
      exact mul_le_mul_of_nonneg_left h1 hΔ_nn
    have hs₁_sub_bd : |s₁_reb j - s1| ≤
        |s₁ j - s1| + Δ * (|s1| + 2 * xiStar) * (c' j) ^ (-(1 / 3 : ℝ)) := by
      rw [hs₁_diff]
      have htri1 := abs_add_le
        (rebaseSlope (c' j) (c_reb j) * (s₁ j - s1) -
          (1 - rebaseSlope (c' j) (c_reb j)) * s1)
        (rebaseShift (c' j) (c_reb j))
      have htri2 := abs_sub
        (rebaseSlope (c' j) (c_reb j) * (s₁ j - s1))
        ((1 - rebaseSlope (c' j) (c_reb j)) * s1)
      rw [abs_mul, abs_of_pos hα_pos, abs_mul, abs_of_nonneg h1α_nn] at htri2
      rw [abs_of_nonneg hδ_nn] at htri1
      have hm1 : rebaseSlope (c' j) (c_reb j) * |s₁ j - s1| ≤ |s₁ j - s1| :=
        mul_le_of_le_one_left (abs_nonneg _) hα_le1
      have hm2 : (1 - rebaseSlope (c' j) (c_reb j)) * |s1| ≤
          Δ * |s1| * (c' j) ^ (-(1 / 3 : ℝ)) := by
        calc (1 - rebaseSlope (c' j) (c_reb j)) * |s1|
            ≤ (Δ * (c' j) ^ (-(1 / 3 : ℝ))) * |s1| :=
              mul_le_mul_of_nonneg_right (h1α_le.trans hc_inv_le) (abs_nonneg _)
          _ = Δ * |s1| * (c' j) ^ (-(1 / 3 : ℝ)) := by ring
      linarith only [htri1, htri2, hm1, hm2, hδ_le]
    have hcr_m13_le : (c_reb j) ^ (-(1 / 3 : ℝ)) ≤ 2 * (c' j) ^ (-(1 / 3 : ℝ)) := by
      have hc'_half : c' j / 2 ≤ c_reb j := by dsimp [c_reb]; linarith only [hc_2Δ]
      have h1 : (c_reb j) ^ (-(1 / 3 : ℝ)) ≤ (c' j / 2) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hc_pos) hc'_half (by norm_num)
      have h2 : (c' j / 2) ^ (-(1 / 3 : ℝ)) = (2 : ℝ) ^ (1 / 3 : ℝ) * (c' j) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.div_rpow hc_pos.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
      have h2_le : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hc_pos.le _))
    have hL_reb_le : (c_reb j) ^ (-(1 / 3 : ℝ)) * Real.log (c_reb j) ≤
        2 * ((c' j) ^ (-(1 / 3 : ℝ)) * Real.log (c' j)) := by
      calc (c_reb j) ^ (-(1 / 3 : ℝ)) * Real.log (c_reb j)
          ≤ (2 * (c' j) ^ (-(1 / 3 : ℝ))) * Real.log (c' j) :=
            mul_le_mul hcr_m13_le hlg_le (by linarith only [hlg_cr])
              (by positivity)
        _ = 2 * ((c' j) ^ (-(1 / 3 : ℝ)) * Real.log (c' j)) := by ring
    have hEreb_le : E_reb j ≤ K_mix * E j := by
      have hK_fac_nn : 0 ≤ Δ * (|s1| + 2 * xiStar) := by
        have := abs_nonneg s1; have := xiStar_pos; positivity
      have hm_sh : Δ * (|s1| + 2 * xiStar) * (c' j) ^ (-(1 / 3 : ℝ)) ≤
          Δ * (|s1| + 2 * xiStar) * E j :=
        mul_le_mul_of_nonneg_left hc_m13_le_E hK_fac_nn
      have hbase_le : 2 * ((c' j) ^ (-(1 / 3 : ℝ)) * Real.log (c' j)) + |s₁ j - s1| ≤ 2 * E j := by
        have := abs_nonneg (s₁ j - s1)
        dsimp [E]; linarith only [this]
      dsimp [E_reb, K_mix]
      linarith only [hL_reb_le, hs₁_sub_bd, hm_sh, hbase_le]
    have hEreb_sixth : (E_reb j) ^ (1 / 6 : ℝ) ≤
        K_mix ^ (1 / 6 : ℝ) * (E j) ^ (1 / 6 : ℝ) :=
      (Real.rpow_le_rpow hEreb_pos.le hEreb_le (by norm_num)).trans_eq
        (Real.mul_rpow hKmix_pos.le hEj_pos.le)
    exact ⟨hc_ge2, hc_pos, hcr_pos, hc_2Δ, hcr_exp, ha_reb, hwf_orig_lt, hwf_reb_lt, hsf_reb,
      hEj_pos, hEreb_pos, hEreb_le, hEreb_sixth, hc18_le⟩
  -- Disc holomorphy of `Φ j = tipRescaleSrc M.toSource (c' j) (g j)` via `tipRescaleSrc_mixture_eq_rebase`
  have hholo_balls : ∀ R : ℝ, 0 < R → ∀ᶠ j in p,
      DifferentiableOn ℂ (Φ j) (ball (0 : ℂ) R) := fun R hR => by
    have hε0 : Tendsto (fun j => 2 * (R + 1) * tipEps (c_reb j)) p (nhds 0) := by
      have hn23 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hc_reb
      simpa only [Function.comp_def, tipEps, mul_zero] using hn23.const_mul (2 * (R + 1))
    have hδ0 : Tendsto (fun j => 2 * Δ * xiStar * (c' j) ^ (-(1 / 3 : ℝ))) p (nhds 0) := by
      have hn13 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc'
      simpa only [Function.comp_def, mul_zero] using hn13.const_mul (2 * Δ * xiStar)
    filter_upwards [hc_reb.eventually (eventually_ge_atTop c₀_H_reb), h_mix_ev,
      hε0.eventually (eventually_lt_nhds zero_lt_one),
      hδ0.eventually (eventually_lt_nhds zero_lt_one)] with
      j hcr_H ⟨hc_ge2, hc_pos, hcr_pos, hc_2Δ, _, _, _, _, hsf_reb, _⟩ hR1_lt hδ_lt1
    have hreb_ball : DifferentiableOn ℂ (tipRescaleSrc C.src (c_reb j) (g j))
        (ball (0 : ℂ) (R + 1)) :=
      tipRescaleSrc_holo_ball hcr_pos hR1_lt (hholo_reb hcr_H hsf_reb.1)
    obtain ⟨⟨_, hα_le1⟩, _, ⟨hδ_nn, hδ_le⟩⟩ := rebase_slope_shift_bounds hΔ_nn hc_2Δ hc_ge2
    have hα_pos : 0 < rebaseSlope (c' j) (c_reb j) :=
      Real.rpow_pos_of_pos (div_pos hcr_pos hc_pos) _
    have haff_diff : Differentiable ℂ (rebaseAffC (c' j) (c_reb j)) := by
      unfold rebaseAffC
      exact ((differentiable_const _).mul differentiable_id).add (differentiable_const _)
    have hcomp : DifferentiableOn ℂ
        (fun ζ => (rebaseSlope (c' j) (c_reb j) : ℂ) *
          tipRescaleSrc C.src (c_reb j) (g j) (rebaseAffC (c' j) (c_reb j) ζ))
        (ball (0 : ℂ) R) := by
      refine (hreb_ball.comp haff_diff.differentiableOn fun ζ hζ => ?_).const_mul _
      rw [mem_ball_zero_iff] at hζ ⊢
      unfold rebaseAffC
      have htri := norm_add_le ((rebaseSlope (c' j) (c_reb j) : ℂ) * ζ)
        (rebaseShift (c' j) (c_reb j) : ℂ)
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hα_pos, abs_of_nonneg hδ_nn] at htri
      have hm1 : rebaseSlope (c' j) (c_reb j) * ‖ζ‖ < R :=
        lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hα_le1) hζ
      linarith only [htri, hm1, hδ_le, hδ_lt1]
    exact hcomp.congr fun ζ _ => tipRescaleSrc_mixture_eq_rebase M hc_pos hcr_pos (g j) ζ
  -- Clause (R1): sup bound on `closedBall 0 (R₀ + 1)` + `cauchy_all_derivs_of_sup_ball`
  have hR1_all : ∀ R₀ : ℝ, 0 < R₀ → ∀ k : ℕ, ∃ C_k : ℝ, 0 < C_k ∧
      ∀ᶠ j in p, ∀ z ∈ closedBall (0 : ℂ) R₀,
        ‖iteratedDeriv k (Φ j) z - iteratedDeriv k phiStar z‖ ≤
          C_k * (E j) ^ (1 / 6 : ℝ) := by
    intro R₀ hR₀ k
    obtain ⟨C_reb0, hCreb0_pos, hCreb0_ev⟩ :=
      hR1_reb (R₀ + 2) (by linarith only [hR₀]) 0
    have hφ_an : AnalyticOnNhd ℂ phiStar univ :=
      (analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
        differentiable_phiStar_all.differentiableOn
    obtain ⟨M_φ0_raw, hMφ0_raw⟩ :=
      (isCompact_closedBall (0 : ℂ) (R₀ + 2)).exists_bound_of_continuousOn
        differentiable_phiStar_all.continuous.continuousOn
    obtain ⟨M_φ1_raw, hMφ1_raw⟩ :=
      (isCompact_closedBall (0 : ℂ) (R₀ + 2)).exists_bound_of_continuousOn
        (hφ_an.deriv.continuousOn.mono (subset_univ _))
    let M_φ0 : ℝ := max M_φ0_raw 1
    have hMφ0_pos : 0 < M_φ0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let M_φ1 : ℝ := max M_φ1_raw 1
    have hMφ1_pos : 0 < M_φ1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let C_sup : ℝ := C_reb0 * K_mix ^ (1 / 6 : ℝ) + Δ * M_φ0 +
      M_φ1 * Δ * (R₀ + 1 + 2 * xiStar) + 1
    have hCsup_pos : 0 < C_sup := by
      have hξ : 0 < xiStar := xiStar_pos
      dsimp [C_sup]; positivity
    let C_k : ℝ := (k.factorial : ℝ) * C_sup
    have hCk_pos : 0 < C_k := by
      have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      dsimp [C_k]; positivity
    have hδ0 : Tendsto (fun j => 2 * Δ * xiStar * (c' j) ^ (-(1 / 3 : ℝ))) p (nhds 0) := by
      have hn13 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc'
      simpa only [Function.comp_def, mul_zero] using hn13.const_mul (2 * Δ * xiStar)
    refine ⟨C_k, hCk_pos, ?_⟩
    filter_upwards [h_mix_ev, hCreb0_ev,
      hholo_balls (R₀ + 2) (by linarith only [hR₀]),
      hδ0.eventually (eventually_le_nhds zero_lt_one)] with
      j ⟨hc_ge2, hc_pos, hcr_pos, hc_2Δ, _, _, _, _, _, _, _, _, hEreb_sixth, hc18_le⟩
      hreb0_j hholo_j hδ_le1 z hz
    have hc_ge1 : 1 ≤ c' j := by linarith only [hc_ge2]
    have hc3_sixth : (c' j) ^ (-(1 / 3 : ℝ)) ≤ (E j) ^ (1 / 6 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hc_ge1 (by norm_num)).trans hc18_le
    have hc_inv_sixth : (c' j)⁻¹ ≤ (E j) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_le hc_ge1 (by norm_num)).trans hc3_sixth
    obtain ⟨⟨_, hα_le1⟩, ⟨h1α_nn, h1α_le⟩, ⟨hδ_nn, hδ_le⟩⟩ :=
      rebase_slope_shift_bounds hΔ_nn hc_2Δ hc_ge2
    have hα_pos : 0 < rebaseSlope (c' j) (c_reb j) :=
      Real.rpow_pos_of_pos (div_pos hcr_pos hc_pos) _
    let h_err : ℂ → ℂ := fun w => Φ j w - phiStar w
    have hh_diff : DifferentiableOn ℂ h_err (ball (0 : ℂ) (R₀ + 2)) :=
      hholo_j.sub differentiable_phiStar_all.differentiableOn
    have hh_sup : ∀ w ∈ closedBall (0 : ℂ) (R₀ + 1),
        ‖h_err w‖ ≤ C_sup * (E j) ^ (1 / 6 : ℝ) := fun w hw => by
      have hwn : ‖w‖ ≤ R₀ + 1 := mem_closedBall_zero_iff.mp hw
      let w' : ℂ := rebaseAffC (c' j) (c_reb j) w
      have hw'_mem : w' ∈ closedBall (0 : ℂ) (R₀ + 2) := by
        rw [mem_closedBall_zero_iff]
        dsimp [w', rebaseAffC]
        have htri := norm_add_le ((rebaseSlope (c' j) (c_reb j) : ℂ) * w)
          (rebaseShift (c' j) (c_reb j) : ℂ)
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hα_pos, abs_of_nonneg hδ_nn] at htri
        have hm1 : rebaseSlope (c' j) (c_reb j) * ‖w‖ ≤ R₀ + 1 :=
          (mul_le_of_le_one_left (norm_nonneg _) hα_le1).trans hwn
        linarith only [htri, hm1, hδ_le, hδ_le1]
      have hw_mem2 : w ∈ closedBall (0 : ℂ) (R₀ + 2) :=
        mem_closedBall_zero_iff.mpr (by linarith only [hwn])
      have hid : h_err w =
          (rebaseSlope (c' j) (c_reb j) : ℂ) *
            (tipRescaleSrc C.src (c_reb j) (g j) w' - phiStar w') +
          (((rebaseSlope (c' j) (c_reb j) - 1 : ℝ)) : ℂ) * phiStar w' +
          (phiStar w' - phiStar w) := by
        dsimp [h_err, Φ, w', C, c_reb, Δ, MixtureData.commonSource]
        rw [tipRescaleSrc_mixture_eq_rebase M hc_pos hcr_pos (g j) w]
        push_cast; ring
      have ht1 : ‖(rebaseSlope (c' j) (c_reb j) : ℂ) *
          (tipRescaleSrc C.src (c_reb j) (g j) w' - phiStar w')‖ ≤
          C_reb0 * K_mix ^ (1 / 6 : ℝ) * (E j) ^ (1 / 6 : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
        have hr0 : ‖tipRescaleSrc C.src (c_reb j) (g j) w' - phiStar w'‖ ≤
            C_reb0 * (E_reb j) ^ (1 / 6 : ℝ) := by
          simpa only [iteratedDeriv_zero] using hreb0_j w' hw'_mem
        calc rebaseSlope (c' j) (c_reb j) *
              ‖tipRescaleSrc C.src (c_reb j) (g j) w' - phiStar w'‖
            ≤ 1 * (C_reb0 * (K_mix ^ (1 / 6 : ℝ) * (E j) ^ (1 / 6 : ℝ))) :=
              mul_le_mul hα_le1
                (hr0.trans (mul_le_mul_of_nonneg_left hEreb_sixth hCreb0_pos.le))
                (norm_nonneg _) zero_le_one
          _ = C_reb0 * K_mix ^ (1 / 6 : ℝ) * (E j) ^ (1 / 6 : ℝ) := by ring
      have h1α_sixth : 1 - rebaseSlope (c' j) (c_reb j) ≤ Δ * (E j) ^ (1 / 6 : ℝ) := by
        rw [div_eq_mul_inv] at h1α_le
        exact h1α_le.trans (mul_le_mul_of_nonneg_left hc_inv_sixth hΔ_nn)
      have ht2 : ‖(((rebaseSlope (c' j) (c_reb j) - 1 : ℝ)) : ℂ) * phiStar w'‖ ≤
          Δ * M_φ0 * (E j) ^ (1 / 6 : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg h1α_nn]
        have hφ0 : ‖phiStar w'‖ ≤ M_φ0 := (hMφ0_raw w' hw'_mem).trans (le_max_left _ _)
        exact (mul_le_mul h1α_sixth hφ0 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hw'_sub_w : ‖w' - w‖ ≤ Δ * (R₀ + 1 + 2 * xiStar) * (E j) ^ (1 / 6 : ℝ) := by
        have hsub_eq : w' - w =
            (((rebaseSlope (c' j) (c_reb j) - 1 : ℝ)) : ℂ) * w +
              (rebaseShift (c' j) (c_reb j) : ℂ) := by
          dsimp [w', rebaseAffC]; push_cast; ring
        rw [hsub_eq]
        have htri := norm_add_le ((((rebaseSlope (c' j) (c_reb j) - 1 : ℝ)) : ℂ) * w)
          (rebaseShift (c' j) (c_reb j) : ℂ)
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_sub_comm, abs_of_nonneg h1α_nn, abs_of_nonneg hδ_nn] at htri
        have hm1 : (1 - rebaseSlope (c' j) (c_reb j)) * ‖w‖ ≤
            Δ * (R₀ + 1) * (E j) ^ (1 / 6 : ℝ) :=
          (mul_le_mul h1α_sixth hwn (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hm2 : rebaseShift (c' j) (c_reb j) ≤ 2 * Δ * xiStar * (E j) ^ (1 / 6 : ℝ) :=
          hδ_le.trans (mul_le_mul_of_nonneg_left hc3_sixth
            (by have := xiStar_pos; positivity))
        linarith only [htri, hm1, hm2]
      have ht3 : ‖phiStar w' - phiStar w‖ ≤
          M_φ1 * Δ * (R₀ + 1 + 2 * xiStar) * (E j) ^ (1 / 6 : ℝ) := by
        have hmvt := (convex_closedBall (0 : ℂ) (R₀ + 2)).norm_image_sub_le_of_norm_deriv_le
          (f := phiStar) (fun u _ => differentiable_phiStar_all u)
          (fun u hu => (hMφ1_raw u hu).trans (le_max_left M_φ1_raw 1)) hw_mem2 hw'_mem
        exact (hmvt.trans (mul_le_mul_of_nonneg_left hw'_sub_w hMφ1_pos.le)).trans_eq (by ring)
      rw [hid]
      have htri1 := norm_add_le
        ((rebaseSlope (c' j) (c_reb j) : ℂ) *
          (tipRescaleSrc C.src (c_reb j) (g j) w' - phiStar w') +
          (((rebaseSlope (c' j) (c_reb j) - 1 : ℝ)) : ℂ) * phiStar w')
        (phiStar w' - phiStar w)
      have htri2 := norm_add_le
        ((rebaseSlope (c' j) (c_reb j) : ℂ) *
          (tipRescaleSrc C.src (c_reb j) (g j) w' - phiStar w'))
        ((((rebaseSlope (c' j) (c_reb j) - 1 : ℝ)) : ℂ) * phiStar w')
      have hE_sixth_nn : 0 ≤ (E j) ^ (1 / 6 : ℝ) := by positivity
      dsimp only [C_sup]
      linarith only [htri1, htri2, ht1, ht2, ht3, hE_sixth_nn]
    obtain ⟨_, _, hdk⟩ := cauchy_all_derivs_of_sup_ball hh_diff hh_sup hz
    have hz_ball : z ∈ ball (0 : ℂ) (R₀ + 2) :=
      (closedBall_subset_ball (by linarith only)).trans (ball_subset_ball le_rfl) hz
    have hcd1 : ContDiffAt ℂ k (Φ j) z :=
      (hholo_j.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz_ball)
    have hcd2 : ContDiffAt ℂ k phiStar z :=
      (differentiable_phiStar_all.analyticAt z).contDiffAt
    rw [← iteratedDeriv_fun_sub hcd1 hcd2]
    exact (hdk k).trans_eq (by dsimp [C_k]; ring)
  refine ⟨⟨hs₁_lim, hE_pos, hE_lim⟩, hR1_all, ?_, ?_⟩
  · -- Clause (R2): global `L¹(ℝ)` rate via affine substitution + `R_c = (c' j)^{1/6}` model shift, and `γ`
    obtain ⟨H₀, H₁, hH₀_pos, hH₁_pos, hG_c1⟩ := airyProfile_global_c1_bounds
    obtain ⟨K_φ, hK_φ_pos, hφ_tail⟩ := phiStar_tail_rpow_le
    have hb_pos : 0 < betaTip := betaTip_pos
    have hφ_c1 : ∀ x : ℝ, ‖phiStar (x : ℂ)‖ ≤ betaTip * H₀ ∧
        ∀ y : ℝ, ‖phiStar (x : ℂ) - phiStar (y : ℂ)‖ ≤ betaTip ^ 2 * H₁ * |x - y| := by
      have hphi_eq : ∀ t : ℝ, phiStar (t : ℂ) =
          (betaTip : ℂ) * airyProfile (((-betaTip * t : ℝ)) : ℂ) := fun t => by
        rw [← normProfileS_airyExtremal_eq_phiStar_pt]
        unfold normProfileS
        rw [show normProfile airyExtremal = airyProfile from rfl]
        congr 2; push_cast; ring
      have hG_lip : ∀ u v : ℝ, ‖airyProfile (u : ℂ) - airyProfile (v : ℂ)‖ ≤ H₁ * |u - v| :=
        fun u v => by
          let gR : ℝ → ℂ := fun t => airyProfile (t : ℂ)
          have hgR_d : ∀ t : ℝ, HasDerivAt gR (deriv airyProfile (t : ℂ)) t := fun t =>
            (normProfile_differentiable airyExtremalProfile (t : ℂ)).hasDerivAt.comp_ofReal
          have hm := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := gR)
            (fun t _ => (hgR_d t).differentiableAt)
            (fun t _ => by rw [(hgR_d t).deriv]; exact (hG_c1 t).2) (mem_univ v) (mem_univ u)
          simpa only [gR, Real.norm_eq_abs] using hm
      intro x
      refine ⟨?_, fun y => ?_⟩
      · rw [hphi_eq x, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
        exact mul_le_mul_of_nonneg_left (hG_c1 (-betaTip * x)).1 hb_pos.le
      · rw [hphi_eq x, hphi_eq y, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hb_pos]
        have h1 := hG_lip (-betaTip * x) (-betaTip * y)
        rw [show -betaTip * x - (-betaTip * y) = (-betaTip) * (x - y) by ring,
          abs_mul, abs_neg, abs_of_pos hb_pos] at h1
        exact (mul_le_mul_of_nonneg_left h1 hb_pos.le).trans_eq (by ring)
    let C_pt : ℝ := Δ * (betaTip * H₀) + (betaTip ^ 2 * H₁) * (Δ + 2 * Δ * xiStar)
    let C₂ : ℝ := C₂_reb * K_mix ^ (1 / 6 : ℝ) + 4 * C_pt + 2 * K_φ + 1
    have hC₂_pos : 0 < C₂ := by
      have hξ : 0 < xiStar := xiStar_pos
      dsimp [C₂, C_pt]; positivity
    refine ⟨C₂, hC₂_pos, ?_⟩
    filter_upwards [h_mix_ev, hR2_reb,
      hc'.eventually (eventually_ge_atTop ((betaTip⁻¹) ^ (6 : ℝ)))] with
      j ⟨hc_ge2, hc_pos, hcr_pos, hc_2Δ, _, ha_reb, _, _, hsf_reb,
        hEj_pos, _, _, hEreb_sixth, hc18_le⟩
      ⟨hl1_reb, hγ_reb_nn, hγ_reb_bd⟩ hc_tr2
    have hγ_eq : γ j =
        C.src.gVac (c_reb j / 12) (g j) / (2 * Real.pi * C.src.cardyNorm (c_reb j / 12) (g j)) := by
      dsimp [γ, C, c_reb, Δ]
      change _ = M.rebase.toSource.gVac ((c' j - 12 * M.rmin) / 12) (g j) /
        (2 * Real.pi * M.rebase.toSource.cardyNorm ((c' j - 12 * M.rmin) / 12) (g j))
      rw [M.rebase_charge, M.rebase_gVac, M.rebase_cardyNorm]
    have hγ_nn : 0 ≤ γ j := hγ_eq ▸ hγ_reb_nn
    have hγ_bd : |γ j| ≤ C₂ * (E j) ^ (1 / 6 : ℝ) := by
      rw [hγ_eq]
      have h1 : |C.src.gVac (c_reb j / 12) (g j) /
          (2 * Real.pi * C.src.cardyNorm (c_reb j / 12) (g j))| ≤
          C₂_reb * K_mix ^ (1 / 6 : ℝ) * (E j) ^ (1 / 6 : ℝ) :=
        (hγ_reb_bd.trans (mul_le_mul_of_nonneg_left hEreb_sixth hC₂_reb_pos.le)).trans_eq (by ring)
      have hle_C₂ : C₂_reb * K_mix ^ (1 / 6 : ℝ) ≤ C₂ := by
        have hξ : 0 < xiStar := xiStar_pos
        have hcpt : 0 ≤ C_pt := by dsimp [C_pt]; positivity
        dsimp [C₂]; linarith only [hcpt, hK_φ_pos]
      exact h1.trans (mul_le_mul_of_nonneg_right hle_C₂ (Real.rpow_nonneg hEj_pos.le _))
    -- `L¹(ℝ)` triangle split: `fullLineSrc M.toSource` vs `ψ_j` vs `phiStar`
    let α : ℝ := rebaseSlope (c' j) (c_reb j)
    let δ : ℝ := rebaseShift (c' j) (c_reb j)
    obtain ⟨⟨hα_half, hα_le1⟩, ⟨h1α_nn, h1α_le⟩, ⟨hδ_nn, hδ_le⟩⟩ :=
      rebase_slope_shift_bounds hΔ_nn hc_2Δ hc_ge2
    have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα_half
    let ψ : ℝ → ℂ := fun s => (α : ℂ) * phiStar (((α * s + δ : ℝ) : ℂ))
    have hint_φ : Integrable (fun s : ℝ => phiStar (s : ℂ)) := integrable_phiStar_real
    have hint_ψ : Integrable ψ :=
      ((hint_φ.comp_add_right δ).comp_mul_left' hα_pos.ne').const_mul (α : ℂ)
    have hV_orig_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ M.toSource.cardyV (c' j / 12) t := fun {t} ht => by
      rw [← M.rebase_cardyV (c' j / 12) t, ← M.rebase_charge]
      exact (C.at_ ha_reb).nonneg_V ht
    have htc_orig : TestClass M.toSource (c' j / 12) (g j) := by
      rw [← M.rebase_testClass_iff, ← M.rebase_charge]; exact hsf_reb.1
    have hM_orig_pos : 0 < M.toSource.cardyNorm (c' j / 12) (g j) := by
      rw [← M.rebase_cardyNorm, ← M.rebase_charge]; exact hsf_reb.2.1
    have hint_full_orig : Integrable (fullLineSrc M.toSource (c' j) (g j)) :=
      (tipRescaleSrc_norm_integral_of_pos hc_pos hV_orig_nn htc_orig hM_orig_pos).2.1
    have hl1_part1 : (∫ s : ℝ, ‖fullLineSrc M.toSource (c' j) (g j) s - ψ s‖) ≤
        C₂_reb * K_mix ^ (1 / 6 : ℝ) * (E j) ^ (1 / 6 : ℝ) := by
      have hpt : ∀ s : ℝ, ‖fullLineSrc M.toSource (c' j) (g j) s - ψ s‖ =
          α * ‖fullLineSrc C.src (c_reb j) (g j) (α * s + δ) -
            phiStar (((α * s + δ : ℝ) : ℂ))‖ := fun s => by
        have hα_p : 0 < rebaseSlope (c' j) (c' j - 12 * M.rmin) := hα_pos
        dsimp [ψ, α, δ, C, c_reb, Δ, MixtureData.commonSource]
        rw [fullLineSrc_mixture_eq_rebase M hc_pos hcr_pos (g j) s, ← mul_sub,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_p]
      simp_rw [hpt]
      rw [integral_affine_real_eq hα_pos δ
        (fun u => ‖fullLineSrc C.src (c_reb j) (g j) u - phiStar (u : ℂ)‖)]
      exact (hl1_reb.trans (mul_le_mul_of_nonneg_left hEreb_sixth hC₂_reb_pos.le)).trans_eq
        (by ring)
    have hψ_norm1 : ∫ s : ℝ, ‖ψ s‖ = 1 := by
      have hpt : ∀ s : ℝ, ‖ψ s‖ = α * ‖phiStar (((α * s + δ : ℝ) : ℂ))‖ := fun s => by
        dsimp [ψ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
      simp_rw [hpt]
      rw [integral_affine_real_eq hα_pos δ (fun u => ‖phiStar (u : ℂ)‖)]
      simp_rw [← normProfileS_airyExtremal_eq_phiStar_pt]
      exact normProfileS_integral_norm airyExtremalProfile
    have hφ_norm1 : ∫ s : ℝ, ‖phiStar (s : ℂ)‖ = 1 := by
      simp_rw [← normProfileS_airyExtremal_eq_phiStar_pt]
      exact normProfileS_integral_norm airyExtremalProfile
    let R_c : ℝ := (c' j) ^ (1 / 6 : ℝ)
    have hRc_pos : 0 < R_c := Real.rpow_pos_of_pos hc_pos _
    have hc_ge1 : 1 ≤ c' j := by linarith only [hc_ge2]
    have hwin_ψ : (∫ s in (-R_c)..R_c, ‖ψ s - phiStar (s : ℂ)‖) ≤
        2 * C_pt * (E j) ^ (1 / 6 : ℝ) := by
      have hRc_le : -R_c ≤ R_c := by linarith only [hRc_pos]
      have hpt_bd : ∀ s ∈ Icc (-R_c) R_c,
          ‖ψ s - phiStar (s : ℂ)‖ ≤ C_pt * (c' j) ^ (-(1 / 3 : ℝ)) := fun s hs => by
        have habs : |s| ≤ R_c := abs_le.mpr hs
        have hid : ψ s - phiStar (s : ℂ) =
            (((α - 1 : ℝ)) : ℂ) * phiStar (((α * s + δ : ℝ) : ℂ)) +
              (phiStar (((α * s + δ : ℝ) : ℂ)) - phiStar (s : ℂ)) := by
          dsimp [ψ]; push_cast; ring
        have hc_inv_le : Δ / c' j ≤ Δ * (c' j) ^ (-(1 / 3 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hc_ge1 (by norm_num)) hΔ_nn
        have hc_Rc_le : (Δ / c' j) * R_c ≤ Δ * (c' j) ^ (-(1 / 3 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hc_pos]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hc_ge1 (by norm_num)) hΔ_nn
        have ht1 : ‖(((α - 1 : ℝ)) : ℂ) * phiStar (((α * s + δ : ℝ) : ℂ))‖ ≤
            Δ * (betaTip * H₀) * (c' j) ^ (-(1 / 3 : ℝ)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg h1α_nn]
          exact (mul_le_mul (h1α_le.trans hc_inv_le) (hφ_c1 (α * s + δ)).1
            (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have harg_diff : |(α * s + δ) - s| ≤
            (Δ + 2 * Δ * xiStar) * (c' j) ^ (-(1 / 3 : ℝ)) := by
          rw [show (α * s + δ) - s = -(1 - α) * s + δ by ring]
          have htri := abs_add_le (-(1 - α) * s) δ
          rw [abs_mul, abs_neg, abs_of_nonneg h1α_nn, abs_of_nonneg hδ_nn] at htri
          have hm1 : (1 - α) * |s| ≤ Δ * (c' j) ^ (-(1 / 3 : ℝ)) :=
            (mul_le_mul h1α_le habs (abs_nonneg _) (by positivity)).trans hc_Rc_le
          linarith only [htri, hm1, hδ_le]
        have ht2 : ‖phiStar (((α * s + δ : ℝ) : ℂ)) - phiStar (s : ℂ)‖ ≤
            (betaTip ^ 2 * H₁) * (Δ + 2 * Δ * xiStar) * (c' j) ^ (-(1 / 3 : ℝ)) :=
          ((hφ_c1 (α * s + δ)).2 s).trans
            ((mul_le_mul_of_nonneg_left harg_diff (by positivity)).trans_eq (by ring))
        rw [hid]
        have htri := norm_add_le ((((α - 1 : ℝ)) : ℂ) * phiStar (((α * s + δ : ℝ) : ℂ)))
          (phiStar (((α * s + δ : ℝ) : ℂ)) - phiStar (s : ℂ))
        dsimp only [C_pt]
        linarith only [htri, ht1, ht2]
      have hi1 : IntervalIntegrable (fun s => ‖ψ s - phiStar (s : ℂ)‖) volume (-R_c) R_c :=
        (hint_ψ.sub hint_φ).norm.intervalIntegrable
      have hi2 : IntervalIntegrable (fun _ : ℝ => C_pt * (c' j) ^ (-(1 / 3 : ℝ))) volume (-R_c) R_c :=
        intervalIntegrable_const (μ := volume)
      have hm := intervalIntegral.integral_mono_on hRc_le hi1 hi2 hpt_bd
      rw [intervalIntegral.integral_const, smul_eq_mul, show R_c - -R_c = 2 * R_c by ring] at hm
      have hpow : 2 * R_c * (C_pt * (c' j) ^ (-(1 / 3 : ℝ))) =
          2 * C_pt * (c' j) ^ (-(1 / 6 : ℝ)) := by
        have hr : R_c * (c' j) ^ (-(1 / 3 : ℝ)) = (c' j) ^ (-(1 / 6 : ℝ)) := by
          dsimp [R_c]; rw [← Real.rpow_add hc_pos]; norm_num
        calc 2 * R_c * (C_pt * (c' j) ^ (-(1 / 3 : ℝ)))
            = 2 * C_pt * (R_c * (c' j) ^ (-(1 / 3 : ℝ))) := by ring
          _ = 2 * C_pt * (c' j) ^ (-(1 / 6 : ℝ)) := by rw [hr]
      rw [hpow] at hm
      have hc6_le : (c' j) ^ (-(1 / 6 : ℝ)) ≤ (E j) ^ (1 / 6 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hc_ge1 (by norm_num)).trans hc18_le
      have hcpt_nn : 0 ≤ 2 * C_pt := by
        have := xiStar_pos; dsimp [C_pt]; positivity
      exact hm.trans (mul_le_mul_of_nonneg_left hc6_le hcpt_nn)
    have hb_inv_Rc : betaTip⁻¹ ≤ R_c := by
      calc betaTip⁻¹ = ((betaTip⁻¹) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ R_c := Real.rpow_le_rpow (by positivity) hc_tr2 (by norm_num)
    have htail_Rc : 1 - (∫ s in (-R_c)..R_c, ‖phiStar (s : ℂ)‖) ≤
        K_φ * (E j) ^ (1 / 6 : ℝ) := by
      have h1 := hφ_tail hb_inv_Rc
      have hr : R_c ^ (-(1 / 2 : ℝ)) = (c' j) ^ (-(1 / 12 : ℝ)) := by
        dsimp [R_c]; rw [← Real.rpow_mul hc_pos.le]; norm_num
      rw [hr] at h1
      have hc12_le : (c' j) ^ (-(1 / 12 : ℝ)) ≤ (E j) ^ (1 / 6 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hc_ge1 (by norm_num)).trans hc18_le
      exact h1.trans (mul_le_mul_of_nonneg_left hc12_le hK_φ_pos.le)
    have hl1_part2_raw := l1_dist_le_two_window_add_two_tail_of_unit_norm
      hint_ψ hint_φ hψ_norm1 hφ_norm1 hRc_pos.le
    have hl1_part2 : (∫ s : ℝ, ‖ψ s - phiStar (s : ℂ)‖) ≤
        (4 * C_pt + 2 * K_φ) * (E j) ^ (1 / 6 : ℝ) := by
      linarith only [hl1_part2_raw, hwin_ψ, htail_Rc]
    have htri_int : (∫ s : ℝ, ‖fullLineSrc M.toSource (c' j) (g j) s - phiStar (s : ℂ)‖) ≤
        (∫ s : ℝ, ‖fullLineSrc M.toSource (c' j) (g j) s - ψ s‖) +
          ∫ s : ℝ, ‖ψ s - phiStar (s : ℂ)‖ := by
      have hi_lhs : Integrable (fun s => ‖fullLineSrc M.toSource (c' j) (g j) s - phiStar (s : ℂ)‖) :=
        (hint_full_orig.sub hint_φ).norm
      have hi_r1 : Integrable (fun s => ‖fullLineSrc M.toSource (c' j) (g j) s - ψ s‖) :=
        (hint_full_orig.sub hint_ψ).norm
      have hi_r2 : Integrable (fun s => ‖ψ s - phiStar (s : ℂ)‖) :=
        (hint_ψ.sub hint_φ).norm
      rw [← integral_add hi_r1 hi_r2]
      refine integral_mono hi_lhs (hi_r1.add hi_r2) fun s => ?_
      simpa only [sub_add_sub_cancel] using
        norm_add_le (fullLineSrc M.toSource (c' j) (g j) s - ψ s) (ψ s - phiStar (s : ℂ))
    have hl1_tot : (∫ s : ℝ, ‖fullLineSrc M.toSource (c' j) (g j) s - phiStar (s : ℂ)‖) ≤
        C₂ * (E j) ^ (1 / 6 : ℝ) := by
      have hE_sixth_nn : 0 ≤ (E j) ^ (1 / 6 : ℝ) := by positivity
      dsimp only [C₂]
      linarith only [htri_int, hl1_part1, hl1_part2, hE_sixth_nn]
    exact ⟨hl1_tot, hγ_nn, hγ_bd⟩
  · -- Clause (R3): apply `rig_R3_rates_of_profile` directly to `Φ j = tipRescaleSrc M.toSource (c' j) (g j)`
    refine rig_R3_rates_of_profile hc' hs₁_lim hE_pos hE_lim hholo_balls
      (fun R₀ hR₀ => by
        obtain ⟨C₀, hC₀_pos, h0⟩ := hR1_all R₀ hR₀ 0
        exact ⟨C₀, hC₀_pos, h0.mono fun j hj z hz => by simpa only [iteratedDeriv_zero] using hj z hz⟩)
      (h_mix_ev.mono fun j ⟨_, hc_pos, _, _, _, _, hwf_orig_lt, _⟩ y =>
        tipRescaleSrc_im_eq_zero hc_pos hwf_orig_lt.1 y)
      (h_mix_ev.mono fun j ⟨_, hc_pos, _, _, _, ha_reb, hwf_orig_lt, _, hsf_reb, _⟩ y hy => by
        have hM_pos : 0 < M.toSource.cardyNorm (c' j / 12) (g j) := by
          rw [← M.rebase_cardyNorm, ← M.rebase_charge]; exact hsf_reb.2.1
        have hV_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ M.toSource.cardyV (c' j / 12) t := fun {t} ht => by
          rw [← M.rebase_cardyV (c' j / 12) t, ← M.rebase_charge]
          exact (C.at_ ha_reb).nonneg_V ht
        exact tipRescaleSrc_nonneg_tail hc_pos (leastThreshold_nonneg (g j))
          hV_nn hwf_orig_lt.1 hM_pos hwf_orig_lt.2.2.2 hy)
      (h_mix_ev.mono fun j ⟨_, hc_pos, _, _, _, ha_reb, hwf_orig_lt, _, hsf_reb, _⟩ x hb_pos => by
        have hM_pos : 0 < M.toSource.cardyNorm (c' j / 12) (g j) := by
          rw [← M.rebase_cardyNorm, ← M.rebase_charge]; exact hsf_reb.2.1
        have hV_pos : ∀ {t : ℝ}, 0 < t → 0 < M.toSource.cardyV (c' j / 12) t := fun {t} ht => by
          rw [← M.rebase_cardyV (c' j / 12) t, ← M.rebase_charge]
          exact (C.at_ ha_reb).pos_V ht
        exact tipRescaleSrc_real_eq_zero_iff hc_pos hV_pos hwf_orig_lt.1 hM_pos hb_pos)

/-! ### Section 3: Quantitative `sr:single-level`(a) Position Rates for Positive Mixtures -/

/-- **Quantitative cluster position rates of `sr:single-level`(a) for positive finite mixtures
`(H_{w,mix})` in the original parameter `c = n`**
(`CFT/modular_bootstrap/paper/spectral_rigidity.tex`, Corollary `sr:single-level`(a);
`CFT/modular_bootstrap/paper/positive_mixtures.tex`, Theorem PM(3), Lemma PM.1(c),
Theorem PM.12(a)):
For every `M : MixtureData`, integer `K ≥ 1`, `R_K ∈ (|a_K|, |a_{K+1}|)`, and sequence `c_n → ∞`,
the canonical one-level cluster positions `tStar : Fin K → ℕ → ℝ` satisfy, in the **original**
Airy coordinate `uAiry (c n)` and mixed threshold `M.toSource.T_V (c n)`:
* ordering `StrictMono (fun k => tStar k n)`, `tStar ⟨0, hK⟩ n = M.toSource.T_V (c n)`, and
  `0 < tStar k n ∧ |uAiry (c n) (tStar k n)| ≤ R_K`;
* zeros of every mixed weak extremal `IsSourceWeakExtremal M.toSource (c n) gs` (with exact
  order `1` at `k = 0` and `2` for `k ≥ 1` in the rebased Langer chart);
* strictly positive atoms `0 < m.ν {tStar k n}` and exhaustive window support
  `m.ν.support ∩ {t ≥ T_mix(c_n) : |uAiry (c n) t| ≤ R_K} = Set.range (fun k => tStar k n)` for
  every attaining mixed crossing measure `m`;
* **position rate at `k = 1` (`⟨0, hK⟩`)**:
  `|uAiry (c n) (tStar ⟨0, hK⟩ n) - airyZero 1| ≤ C₁ * (c n)^{-1/3}`;
* **position rates for `2 ≤ k ≤ K` (`1 ≤ k.1`)**:
  `|uAiry (c n) (tStar k n) - airyNode k.1| ≤ C_k * (c n)^{-1/18} * (log (c n))^{1/6}`. -/
theorem sr_single_level_position_rate_mixture (M : MixtureData) (K : ℕ) (hK : 1 ≤ K)
    {R_K : ℝ} (hRK_lo : |airyZero K| < R_K) (hRK_hi : R_K < |airyZero (K + 1)|)
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ∃ tStar : Fin K → ℕ → ℝ,
      (∀ᶠ n in atTop,
        StrictMono (fun k => tStar k n) ∧
        tStar ⟨0, hK⟩ n = M.toSource.T_V (c n) ∧
        (∀ k : Fin K, 0 < tStar k n ∧ |uAiry (c n) (tStar k n)| ≤ R_K)) ∧
      (∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
        IsSourceWeakExtremal M.toSource (c n) gs →
        ∀ k : Fin K, gs (tStar k n) = 0 ∧
          analyticOrderNatAt
            (psiTildeSrc M.rebase.toSource (c n - 12 * M.rmin) gs)
            (chartUT (c n - 12 * M.rmin) (tStar k n) : ℂ) =
            if k.1 = 0 then 1 else 2) ∧
      (∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure M.toSource (c n / 12),
        m.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0 →
        (∀ k : Fin K, 0 < m.ν {tStar k n}) ∧
        m.ν.support ∩ {t ∈ Ici (M.toSource.T_V (c n)) | |uAiry (c n) t| ≤ R_K} =
          Set.range (fun k => tStar k n)) ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ n in atTop,
        |uAiry (c n) (tStar ⟨0, hK⟩ n) - airyZero 1| ≤
          C₁ * (c n) ^ (-(1 / 3 : ℝ))) ∧
      (∀ k : Fin K, 1 ≤ k.1 → ∃ C_k : ℝ, 0 < C_k ∧ ∀ᶠ n in atTop,
        |uAiry (c n) (tStar k n) - airyNode k.1| ≤
          C_k * (c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ)) := by
  obtain ⟨i₀, hi₀⟩ := M.rebase_exists_zero
  let C : CommonSource := M.rebase.commonSource hi₀
  let Δ : ℝ := 12 * M.rmin
  have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; exact mul_nonneg (by norm_num) M.rmin_nonneg
  let Rm : ℝ := (|airyZero K| + R_K) / 2
  let Rp : ℝ := (R_K + |airyZero (K + 1)|) / 2
  have hRm_lo : |airyZero K| < Rm := by dsimp [Rm]; linarith only [hRK_lo]
  have hRm_R : Rm < R_K := by dsimp [Rm]; linarith only [hRK_lo]
  have hR_Rp : R_K < Rp := by dsimp [Rp]; linarith only [hRK_hi]
  have hRp_hi : Rp < |airyZero (K + 1)| := by dsimp [Rp]; linarith only [hRK_hi]
  have hRm_Rp : Rm ≤ Rp := (hRm_R.trans hR_Rp).le
  let c' : ℕ → ℝ := fun n => c n - Δ
  have hc' : Tendsto c' atTop atTop := by
    have h1 := tendsto_atTop_add_const_right atTop (-Δ) hc
    simpa only [c', Function.comp_def, sub_eq_add_neg] using h1
  obtain ⟨tm, hm_ord, hm_we, hm_supp, ⟨C₁_reb, hC₁_reb_pos, hm_rate1⟩, hm_rate_k⟩ :=
    sr_single_level_position_rate_src C K hK hRm_lo (hRm_R.trans hRK_hi) hc'
  obtain ⟨tp, hp_ord, _, hp_supp, _, _⟩ :=
    sr_single_level_position_rate_src C K hK (hRm_lo.trans (hRm_R.trans hR_Rp)) hRp_hi hc'
  have hRm_nn : 0 ≤ Rm := (abs_nonneg (airyZero K)).trans hRm_lo.le
  have hRK_nn : 0 ≤ R_K := hRm_nn.trans hRm_R.le
  let C_shift_m : ℝ := 2 * (Δ * Rm + 2 * betaTip * Δ * xiStar)
  let C_shift_p : ℝ := Δ * R_K + 2 * betaTip * Δ * xiStar
  have hsh_m0 : Tendsto (fun n => C_shift_m * (c n) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) := by
    have hn13 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
    simpa only [Function.comp_def, mul_zero] using hn13.const_mul C_shift_m
  have hsh_p0 : Tendsto (fun n => C_shift_p * (c n) ^ (-(1 / 3 : ℝ))) atTop (nhds 0) := by
    have hn13 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hc
    simpa only [Function.comp_def, mul_zero] using hn13.const_mul C_shift_p
  have hev_base : ∀ᶠ n in atTop,
      2 ≤ c n ∧ 2 * Δ ≤ c n ∧ Real.exp 1 ≤ c' n ∧
      C_shift_m * (c n) ^ (-(1 / 3 : ℝ)) < R_K - Rm ∧
      C_shift_p * (c n) ^ (-(1 / 3 : ℝ)) < Rp - R_K := by
    filter_upwards [hc.eventually (eventually_ge_atTop (max 2 (2 * Δ))),
      hc'.eventually (eventually_ge_atTop (Real.exp 1)),
      hsh_m0.eventually (eventually_lt_nhds (sub_pos.mpr hRm_R)),
      hsh_p0.eventually (eventually_lt_nhds (sub_pos.mpr hR_Rp))] with n h1 h2 h3 h4
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2, h3, h4⟩
  have hT_m_to_R : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t →
      |uAiry (c' n) t| ≤ Rm →
      |uAiry (c n) t - uAiry (c' n) t| ≤ C_shift_m * (c n) ^ (-(1 / 3 : ℝ)) ∧
      |uAiry (c n) t| ≤ R_K := by
    filter_upwards [hev_base] with n ⟨hc2, hc2Δ, _, hlt_m, _⟩ t ht hu_m
    have hc1 : 1 ≤ c n := by linarith only [hc2]
    have hc_pos : 0 < c n := by linarith only [hc2]
    have hc_inv_le : Δ / c n ≤ Δ * (c n) ^ (-(1 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)) hΔ_nn
    have hd := (uAiry_mixture_sub_le hΔ_nn hc2Δ hc2 ht).2
    have hd_bd : |uAiry (c n) t - uAiry (c' n) t| ≤ C_shift_m * (c n) ^ (-(1 / 3 : ℝ)) := by
      have hm1 : (Δ / c n) * |uAiry (c' n) t| ≤ Δ * Rm * (c n) ^ (-(1 / 3 : ℝ)) :=
        (mul_le_mul hc_inv_le hu_m (abs_nonneg _) (by positivity)).trans_eq (by ring)
      dsimp [C_shift_m]
      linarith only [hd, hm1]
    have htri := abs_sub_abs_le_abs_sub (uAiry (c n) t) (uAiry (c' n) t)
    exact ⟨hd_bd, by linarith only [htri, hu_m, hd_bd, hlt_m]⟩
  have hT_R_to_p : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t →
      |uAiry (c n) t| ≤ R_K → |uAiry (c' n) t| ≤ Rp := by
    filter_upwards [hev_base] with n ⟨hc2, hc2Δ, _, _, hlt_p⟩ t ht hu_R
    have hc1 : 1 ≤ c n := by linarith only [hc2]
    have hc_inv_le : Δ / c n ≤ Δ * (c n) ^ (-(1 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)) hΔ_nn
    have hd := (uAiry_mixture_sub_le hΔ_nn hc2Δ hc2 ht).1
    have hd_bd : |uAiry (c n) t - uAiry (c' n) t| ≤ C_shift_p * (c n) ^ (-(1 / 3 : ℝ)) := by
      have hm1 : (Δ / c n) * |uAiry (c n) t| ≤ Δ * R_K * (c n) ^ (-(1 / 3 : ℝ)) :=
        (mul_le_mul hc_inv_le hu_R (abs_nonneg _) (by positivity)).trans_eq (by ring)
      dsimp [C_shift_p]
      linarith only [hd, hm1]
    have htri := abs_sub_abs_le_abs_sub (uAiry (c' n) t) (uAiry (c n) t)
    rw [abs_sub_comm] at htri
    linarith only [htri, hu_R, hd_bd, hlt_p]
  have hTc : ∀ n, C.src.T_V (c' n) = M.toSource.T_V (c n) := fun n => M.rebase_T_V (c n)
  -- Conjunct 1: ordering, `tm 0 = M.toSource.T_V`, positivity and `|uAiry (c n)| ≤ R_K`
  have P1 : ∀ᶠ n in atTop,
      StrictMono (fun k => tm k n) ∧
      tm ⟨0, hK⟩ n = M.toSource.T_V (c n) ∧
      (∀ k : Fin K, 0 < tm k n ∧ |uAiry (c n) (tm k n)| ≤ R_K) := by
    filter_upwards [hm_ord, hT_m_to_R] with n ⟨hmono, h0, hk⟩ hT
    exact ⟨hmono, h0.trans (hTc n), fun k => ⟨(hk k).1, (hT (tm k n) (hk k).1.le (hk k).2).2⟩⟩
  -- Conjunct 2: weak-extremal zeros and orders
  have P2 : ∀ᶠ n in atTop, ∀ gs : ℝ → ℝ,
      IsSourceWeakExtremal M.toSource (c n) gs →
      ∀ k : Fin K, gs (tm k n) = 0 ∧
        analyticOrderNatAt (psiTildeSrc M.rebase.toSource (c' n) gs)
          (chartUT (c' n) (tm k n) : ℂ) = if k.1 = 0 then 1 else 2 := by
    refine hm_we.mono fun n hwe gs hgs => hwe gs ?_
    obtain ⟨htc, hM1, hvac, hnn⟩ := hgs
    refine ⟨?_, ?_, ?_, ?_⟩
    · change TestClass M.rebase.toSource ((c n - 12 * M.rmin) / 12) gs
      rwa [M.rebase_charge, M.rebase_testClass_iff]
    · change M.rebase.toSource.cardyNorm ((c n - 12 * M.rmin) / 12) gs = 1
      rwa [M.rebase_charge, M.rebase_cardyNorm]
    · change M.rebase.toSource.gVac ((c n - 12 * M.rmin) / 12) gs = 0
      rwa [M.rebase_charge, M.rebase_gVac]
    · intro t ht
      rw [hTc n] at ht
      exact hnn t ht
  -- Conjunct 3: positive atoms and exhaustive window support in `{t ≥ T_mix : |uAiry (c n) t| ≤ R_K}`
  have P3 : ∀ᶠ n in atTop, ∀ m : SourceCrossingMeasure M.toSource (c n / 12),
      m.ν (Ici (M.toSource.T_V (c n)))ᶜ = 0 →
      (∀ k : Fin K, 0 < m.ν {tm k n}) ∧
      m.ν.support ∩ {t ∈ Ici (M.toSource.T_V (c n)) | |uAiry (c n) t| ≤ R_K} =
        Set.range (fun k => tm k n) := by
    filter_upwards [hm_supp, hp_supp, hm_ord, hp_ord, hT_m_to_R, hT_R_to_p] with
      n hsm hsp ⟨hmonoL, h0L, hkL⟩ ⟨hmonoH, _, _⟩ hTm hTp m hm
    let m' : SourceCrossingMeasure C.src (c' n / 12) := M.crossingRebaseAt m
    have hm' : m'.ν (Ici (C.src.T_V (c' n)))ᶜ = 0 := by rw [hTc n]; exact hm
    obtain ⟨hposL, hsuppL⟩ := hsm m' hm'
    obtain ⟨_, hsuppH⟩ := hsp m' hm'
    rw [hTc n] at hsuppL hsuppH
    change m.ν.support ∩ {t ∈ Ici (M.toSource.T_V (c n)) | |uAiry (c' n) t| ≤ Rm} =
      Set.range (fun k => tm k n) at hsuppL
    change m.ν.support ∩ {t ∈ Ici (M.toSource.T_V (c n)) | |uAiry (c' n) t| ≤ Rp} =
      Set.range (fun k => tp k n) at hsuppH
    have hTV_pos : 0 < M.toSource.T_V (c n) := by
      rw [← hTc n, ← h0L]; exact (hkL ⟨0, hK⟩).1
    have hsub : Set.range (fun k => tm k n) ⊆ Set.range (fun k => tp k n) := by
      rw [← hsuppL, ← hsuppH]
      exact fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans hRm_Rp⟩
    have hcard : (Set.range (fun k => tp k n)).ncard ≤ (Set.range (fun k => tm k n)).ncard := by
      rw [Set.ncard_range_of_injective hmonoH.injective,
        Set.ncard_range_of_injective hmonoL.injective]
    have hEq : Set.range (fun k => tm k n) = Set.range (fun k => tp k n) :=
      Set.eq_of_subset_of_ncard_le hsub hcard (Set.finite_range _)
    refine ⟨hposL, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      have hx_nn : 0 ≤ x := hTV_pos.le.trans hx.2.1
      have hx2 : x ∈ m.ν.support ∩
          {t ∈ Ici (M.toSource.T_V (c n)) | |uAiry (c' n) t| ≤ Rp} :=
        ⟨hx.1, hx.2.1, hTp x hx_nn hx.2.2⟩
      rwa [hsuppH, ← hEq] at hx2
    · intro x hx
      rw [← hsuppL] at hx
      have hx_nn : 0 ≤ x := hTV_pos.le.trans hx.2.1
      exact ⟨hx.1, hx.2.1, (hTm x hx_nn hx.2.2).2⟩
  -- Conjunct 4: `k = 1` position rate `O((c n)^{-1/3})` in original Airy coordinate `uAiry (c n)`
  have P4 : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ n in atTop,
      |uAiry (c n) (tm ⟨0, hK⟩ n) - airyZero 1| ≤ C₁ * (c n) ^ (-(1 / 3 : ℝ)) := by
    let C₁ : ℝ := 2 * C₁_reb + C_shift_m + 1
    have hC₁_pos : 0 < C₁ := by
      have := xiStar_pos; have := betaTip_pos
      dsimp [C₁, C_shift_m]; positivity
    refine ⟨C₁, hC₁_pos, ?_⟩
    filter_upwards [hev_base, hm_ord, hT_m_to_R, hm_rate1] with
      n ⟨hc2, hc2Δ, _, _, _⟩ ⟨_, _, hk⟩ hTm hrate1
    have hc_pos : 0 < c n := by linarith only [hc2]
    have hshift0 := (hTm (tm ⟨0, hK⟩ n) (hk ⟨0, hK⟩).1.le (hk ⟨0, hK⟩).2).1
    have hc'_m13_le : (c' n) ^ (-(1 / 3 : ℝ)) ≤ 2 * (c n) ^ (-(1 / 3 : ℝ)) := by
      have hc_half : c n / 2 ≤ c' n := by dsimp [c']; linarith only [hc2Δ]
      have h1 : (c' n) ^ (-(1 / 3 : ℝ)) ≤ (c n / 2) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hc_pos) hc_half (by norm_num)
      have h2 : (c n / 2) ^ (-(1 / 3 : ℝ)) = (2 : ℝ) ^ (1 / 3 : ℝ) * (c n) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.div_rpow hc_pos.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
      have h2_le : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hc_pos.le _))
    have hreb_bd : |uAiry (c' n) (tm ⟨0, hK⟩ n) - airyZero 1| ≤
        2 * C₁_reb * (c n) ^ (-(1 / 3 : ℝ)) :=
      (hrate1.trans (mul_le_mul_of_nonneg_left hc'_m13_le hC₁_reb_pos.le)).trans_eq (by ring)
    have htri : |uAiry (c n) (tm ⟨0, hK⟩ n) - airyZero 1| ≤
        |uAiry (c n) (tm ⟨0, hK⟩ n) - uAiry (c' n) (tm ⟨0, hK⟩ n)| +
          |uAiry (c' n) (tm ⟨0, hK⟩ n) - airyZero 1| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le (uAiry (c n) (tm ⟨0, hK⟩ n) - uAiry (c' n) (tm ⟨0, hK⟩ n))
          (uAiry (c' n) (tm ⟨0, hK⟩ n) - airyZero 1)
    have hrp_nn : 0 ≤ (c n) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hc_pos.le _
    dsimp only [C₁]
    linarith only [htri, hshift0, hreb_bd, hrp_nn]
  -- Conjunct 5: `2 ≤ k ≤ K` position rates `O_k((c n)^{-1/18} (log (c n))^{1/6})`
  refine ⟨tm, P1, P2, P3, P4, fun k hk1 => ?_⟩
  obtain ⟨C_k_reb, hCk_reb_pos, hrate_k_reb⟩ := hm_rate_k k hk1
  let C_k : ℝ := 2 * C_k_reb + C_shift_m + 1
  have hCk_pos : 0 < C_k := by
    have := xiStar_pos; have := betaTip_pos
    dsimp [C_k, C_shift_m]; positivity
  refine ⟨C_k, hCk_pos, ?_⟩
  filter_upwards [hev_base, hm_ord, hT_m_to_R, hrate_k_reb] with
    n ⟨hc2, hc2Δ, hcr_exp, _, _⟩ ⟨_, _, hk⟩ hTm hrate_k
  have hc_pos : 0 < c n := by linarith only [hc2]
  have hc1 : 1 ≤ c n := by linarith only [hc2]
  have hcr_pos : 0 < c' n := lt_of_lt_of_le (Real.exp_pos 1) hcr_exp
  have hc_exp : Real.exp 1 ≤ c n := hcr_exp.trans (by dsimp [c']; linarith only [hΔ_nn])
  have hlg_c : 1 ≤ Real.log (c n) := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hc_exp
    rwa [Real.log_exp] at h1
  have hlg_cr : 1 ≤ Real.log (c' n) := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hcr_exp
    rwa [Real.log_exp] at h1
  have hlg_sixth_ge1 : 1 ≤ (Real.log (c n)) ^ (1 / 6 : ℝ) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / 6 : ℝ) := (Real.one_rpow _).symm
      _ ≤ (Real.log (c n)) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow zero_le_one hlg_c (by norm_num)
  have hlg_sixth_le : (Real.log (c' n)) ^ (1 / 6 : ℝ) ≤ (Real.log (c n)) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow (by linarith only [hlg_cr])
      (Real.log_le_log hcr_pos (by dsimp [c']; linarith only [hΔ_nn])) (by norm_num)
  have hc'_m18_le : (c' n) ^ (-(1 / 18 : ℝ)) ≤ 2 * (c n) ^ (-(1 / 18 : ℝ)) := by
    have hc_half : c n / 2 ≤ c' n := by dsimp [c']; linarith only [hc2Δ]
    have h1 : (c' n) ^ (-(1 / 18 : ℝ)) ≤ (c n / 2) ^ (-(1 / 18 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hc_pos) hc_half (by norm_num)
    have h2 : (c n / 2) ^ (-(1 / 18 : ℝ)) = (2 : ℝ) ^ (1 / 18 : ℝ) * (c n) ^ (-(1 / 18 : ℝ)) := by
      rw [Real.div_rpow hc_pos.le (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
    have h2_le : (2 : ℝ) ^ (1 / 18 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 18 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hc_pos.le _))
  have hreb_bd : |uAiry (c' n) (tm k n) - airyNode k.1| ≤
      2 * C_k_reb * (c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ) := by
    have hprod_le : (c' n) ^ (-(1 / 18 : ℝ)) * (Real.log (c' n)) ^ (1 / 6 : ℝ) ≤
        (2 * (c n) ^ (-(1 / 18 : ℝ))) * (Real.log (c n)) ^ (1 / 6 : ℝ) :=
      mul_le_mul hc'_m18_le hlg_sixth_le (by positivity) (by positivity)
    have hm := mul_le_mul_of_nonneg_left hprod_le hCk_reb_pos.le
    calc |uAiry (c' n) (tm k n) - airyNode k.1|
        ≤ C_k_reb * (c' n) ^ (-(1 / 18 : ℝ)) * (Real.log (c' n)) ^ (1 / 6 : ℝ) := hrate_k
      _ = C_k_reb * ((c' n) ^ (-(1 / 18 : ℝ)) * (Real.log (c' n)) ^ (1 / 6 : ℝ)) := by ring
      _ ≤ C_k_reb * ((2 * (c n) ^ (-(1 / 18 : ℝ))) * (Real.log (c n)) ^ (1 / 6 : ℝ)) := hm
      _ = 2 * C_k_reb * (c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ) := by ring
  have hshift_raw := (hTm (tm k n) (hk k).1.le (hk k).2).1
  have hc3_to_rate : (c n) ^ (-(1 / 3 : ℝ)) ≤
      (c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ) := by
    calc (c n) ^ (-(1 / 3 : ℝ))
        ≤ (c n) ^ (-(1 / 18 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      _ ≤ (c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ) :=
          le_mul_of_one_le_right (Real.rpow_nonneg hc_pos.le _) hlg_sixth_ge1
  have hshift_bd : |uAiry (c n) (tm k n) - uAiry (c' n) (tm k n)| ≤
      C_shift_m * (c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ) := by
    have hcsh_nn : 0 ≤ C_shift_m := by
      have := xiStar_pos; have := betaTip_pos
      dsimp [C_shift_m]; positivity
    exact (hshift_raw.trans (mul_le_mul_of_nonneg_left hc3_to_rate hcsh_nn)).trans_eq (by ring)
  have htri : |uAiry (c n) (tm k n) - airyNode k.1| ≤
      |uAiry (c n) (tm k n) - uAiry (c' n) (tm k n)| +
        |uAiry (c' n) (tm k n) - airyNode k.1| := by
    simpa only [sub_add_sub_cancel] using
      abs_add_le (uAiry (c n) (tm k n) - uAiry (c' n) (tm k n))
        (uAiry (c' n) (tm k n) - airyNode k.1)
  have hfac_nn : 0 ≤ (c n) ^ (-(1 / 18 : ℝ)) * (Real.log (c n)) ^ (1 / 6 : ℝ) := by positivity
  dsimp only [C_k]
  linarith only [htri, hshift_bd, hreb_bd, hfac_nn]

/-! ### Verification -/

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.rig_R_rates_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rig_R_rates_mixture

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.sr_single_level_position_rate_mixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sr_single_level_position_rate_mixture

end FormalResearch.ModularBootstrap.Rigidity
