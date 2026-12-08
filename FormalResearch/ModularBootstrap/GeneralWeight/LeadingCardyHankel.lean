module

public import FormalResearch.ModularBootstrap.GeneralWeight.BesselLeading
public import FormalResearch.ModularBootstrap.WeightAxioms.HankelContinuation
public import FormalResearch.ModularBootstrap.Mixtures.PmixJetsAmp

/-!
# Leading Cardy Weight and Edge Hankel Asymptotics at General `(w, Q)` (`ctu:weight`, `ctu:strip`, Step A4)

Proves the leading-order (`O(c⁻¹)` relative) general-weight Cardy and edge Hankel asymptotics
consumed by Steps A5 (`LeadingDualId`) and A7 (`MesoscopicCombined`):

* `cardyLeading`, `generalWeight_cardyV_leading` (**`ctu:weight` leading order**):
  uniformly on `x ≥ x₀ > 0` and `c ≥ max 1 (24 S)`,
  `|prob.cardyV (c / 12) (c * x ^ 2 / 3) / cardyLeading prob c x - 1| ≤ C / c`.
* `pointwise_g_exp_small`: for `c ≥ c₀` and `x ∈ [0, ξ_*/2]`,
  `|g (c * x ^ 2 / 3)| * exp(c * (2π/3) * x) ≤ C * exp(-κ * c) * M[g]`.
* `generalWeight_strip_bounds` (**`ctu:strip` (1)**): for `c ≥ c₀` and `g ∈ TestClass prob (c / 12)`,
  exponentially small head `∫₀^{c(ξ_*/2)²/3} |g| K_a^{(w)} ≤ C e^{-κ c} M[g]`,
  uniform `L¹` bound `∫₀^∞ |g| K_a^{(w)} ≤ C M[g]`, and uniform strip bound
  `sup_{|Im b| ≤ 1/2} ‖hankelContinuationW prob.w c g b‖ ≤ C M[g]` with `C` independent of `c`.
* `edgeLeadingPref`, `edgeLeadingIntegral`, `generalWeight_edge_hankel_leading`
  (**`ctu:strip` (2) leading order**): uniformly for `v ≥ 0`, `c ≥ c₀`, and `g ∈ TestClass`,
  `‖hankelContinuationW prob.w c g (v + i/2) - edgeLeadingIntegral prob c g v‖ ≤ C M[g] / (c (1 + v)^{p + 1/2})`.
-/

@[expose] public section

open Complex MeasureTheory intervalIntegral Set Metric Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Bessel
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.PoissonJensen
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.Mixtures

noncomputable section

/-! ### 1. Leading Cardy weight asymptotic (`ctu:weight` leading order) -/

/-- Leading Cardy weight `(2x)^{w-1} as(c L(x)) Q(e^{-4π x})` (`ctu:weight`). -/
def cardyLeading (prob : FixedWeightProblem) (c x : ℝ) : ℝ :=
  (2 * x) ^ (prob.w - 1) * besselAs (c * (2 * π * x / 3)) * nullAmp prob x

lemma cardyLeading_pos (prob : FixedWeightProblem) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    0 < cardyLeading prob c x := by
  unfold cardyLeading nullAmp
  have h1 : 0 < (2 * x) ^ (prob.w - 1) := by positivity
  have h2 : 0 < besselAs (c * (2 * π * x / 3)) := besselAs_pos (by positivity)
  have h3 : 0 < prob.nullPoly (Real.exp (-4 * π * x)) :=
    prob.nullPoly_pos (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  positivity

/-- **`ctu:weight` (leading order, relative `O(c⁻¹)`)**: for every `prob : FixedWeightProblem`
and `x₀ > 0`, uniformly on `c ≥ max 1 (24 S)` and `x ≥ x₀`,
`|prob.cardyV (c / 12) (c * x ^ 2 / 3) / cardyLeading prob c x - 1| ≤ C / c`. -/
theorem generalWeight_cardyV_leading (prob : FixedWeightProblem) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c x : ℝ}, max 1 (24 * prob.totalShift) ≤ c → x₀ ≤ x →
      |prob.cardyV (c / 12) (c * x ^ 2 / 3) / cardyLeading prob c x - 1| ≤ C / c := by
  obtain ⟨CV, hCV_nn, hV⟩ := cardyV_asymptotic_real prob hx₀
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob hx₀
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * x₀))
  refine ⟨(CV + 1) / q₀, by positivity, fun {c x} hc hx => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  have hq_ge : q₀ ≤ nullAmp prob x := (hq_bds hx).1
  have hq_pos : 0 < nullAmp prob x := lt_of_lt_of_le hq0_pos hq_ge
  have h1 := hV hc hx
  have hrew : prob.cardyV (c / 12) (c * x ^ 2 / 3) / cardyLeading prob c x - 1 =
      (prob.cardyV (c / 12) (c * x ^ 2 / 3) /
        ((2 * x) ^ (prob.w - 1) * besselAs (c * (2 * π * x / 3))) -
        prob.nullPoly (Real.exp (-4 * π * x))) / nullAmp prob x := by
    unfold cardyLeading nullAmp
    have hden1 : (2 * x) ^ (prob.w - 1) * besselAs (c * (2 * π * x / 3)) ≠ 0 :=
      (mul_pos (by positivity) (besselAs_pos (by positivity))).ne'
    have hden2 : prob.nullPoly (Real.exp (-4 * π * x)) ≠ 0 := hq_pos.ne'
    rw [← div_div, sub_div, div_self hden2]
  rw [hrew, abs_div, abs_of_pos hq_pos]
  calc |prob.cardyV (c / 12) (c * x ^ 2 / 3) /
          ((2 * x) ^ (prob.w - 1) * besselAs (c * (2 * π * x / 3))) -
          prob.nullPoly (Real.exp (-4 * π * x))| / nullAmp prob x
      ≤ (CV / c) / q₀ := div_le_div₀ (by positivity) h1 hq0_pos hq_ge
    _ ≤ ((CV + 1) / q₀) / c := by
        rw [div_div, div_div, mul_comm c q₀]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Uniform outer kernel comparison `K_{c/12}^{(w)}(t) ≤ C V(t)` for `t ≥ c x₀² / 3` (`x₀ > 0`). -/
theorem kernelK_le_mul_cardyV_of_x0 (prob : FixedWeightProblem) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ c₀ C : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧
      ∀ {c t : ℝ}, c₀ ≤ c → c * x₀ ^ 2 / 3 ≤ t →
        kernelK prob.w (c / 12) t ≤ C * prob.cardyV (c / 12) t := by
  obtain ⟨CV, hCV_pos, hV⟩ := generalWeight_cardyV_leading prob hx₀
  obtain ⟨CI, hCI_nn, hI⟩ := besselI_asymptotic_real (prob.w - 1)
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob hx₀
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * x₀))
  let L₀ : ℝ := 2 * π * x₀ / 3
  have hL0_pos : 0 < L₀ := by positivity
  let c₀ : ℝ := max (max 1 (24 * prob.totalShift)) (max (2 * CV) (CI / L₀))
  refine ⟨c₀, 4 / q₀, le_max_left _ _, by positivity, fun {c t} hc ht => ?_⟩
  have hcm : max 1 (24 * prob.totalShift) ≤ c := (le_max_left _ _).trans hc
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcm
  have hc0 : 0 < c := by linarith
  have hc_2CV : 2 * CV ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc_CI : CI / L₀ ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  let x : ℝ := √(3 * t / c)
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hx_ge : x₀ ≤ x := by
    dsimp [x]
    rw [Real.le_sqrt' (by positivity), le_div_iff₀ hc0]
    nlinarith
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx_ge
  have ht_eq : c * x ^ 2 / 3 = t := by
    dsimp [x]; rw [Real.sq_sqrt (by positivity)]; field_simp [hc0.ne']
  rw [← ht_eq]
  -- Lower bound on `cardyV`: `cardyV ≥ (1/2) cardyLeading ≥ (q₀ / 2) (2x)^p as(c L(x))`
  have hV_err := hV hcm hx_ge
  have hCV_half : CV / c ≤ 1 / 2 := by rw [div_le_iff₀ hc0]; linarith
  have hV_lo : (1 / 2) * cardyLeading prob c x ≤ prob.cardyV (c / 12) (c * x ^ 2 / 3) := by
    have h1 := (abs_le.mp (hV_err.trans hCV_half)).1
    have hlead_pos := cardyLeading_pos prob hc0 hx_pos
    have h2 : 1 / 2 ≤ prob.cardyV (c / 12) (c * x ^ 2 / 3) / cardyLeading prob c x := by linarith
    exact (le_div_iff₀ hlead_pos).mp h2
  -- Express `kernelK` via `besselI`
  let z : ℝ := c * (2 * π * x / 3)
  have hz_pos : 0 < z := by dsimp [z]; positivity
  have hK_eq : kernelK prob.w (c / 12) (c * x ^ 2 / 3) =
      (2 * x) ^ (prob.w - 1) * besselI (prob.w - 1) z := by
    unfold kernelK besselI
    have hs_eq : (∑' j : ℕ, kernelKTerm prob.w (c / 12) (c * x ^ 2 / 3) j) =
        besselS (prob.w - 1) (z ^ 2 / 4) := by
      unfold besselS besselTerm kernelKTerm
      refine tsum_congr fun j => ?_
      have hj : j + prob.w - 1 = j + (prob.w - 1) := by have := prob.hw; omega
      have harg : 4 * π ^ 2 * (c / 12) * (c * x ^ 2 / 3) = z ^ 2 / 4 := by dsimp [z]; ring
      rw [hj, harg]
    rw [hs_eq]
    have hfac : (2 * π * (c * x ^ 2 / 3)) ^ (prob.w - 1) =
        (2 * x) ^ (prob.w - 1) * (z / 2) ^ (prob.w - 1) := by
      rw [← mul_pow]; congr 1; dsimp [z]; ring
    rw [hfac, mul_assoc]
  have hI_err := hI hz_pos
  have hCI_le1 : CI / z ≤ 1 := by
    rw [div_le_one hz_pos]
    have h1 : CI ≤ c * L₀ := (div_le_iff₀ hL0_pos).mp hc_CI
    have h2 : c * L₀ ≤ z := by dsimp [z, L₀]; gcongr
    linarith
  have hI_hi : besselI (prob.w - 1) z ≤ 2 * besselAs z := by
    have h1 := (abs_le.mp (hI_err.trans hCI_le1)).2
    have h2 : besselI (prob.w - 1) z / besselAs z ≤ 2 := by linarith
    exact (div_le_iff₀ (besselAs_pos hz_pos)).mp h2
  have hq_ge : q₀ ≤ nullAmp prob x := (hq_bds hx_ge).1
  rw [hK_eq]
  calc (2 * x) ^ (prob.w - 1) * besselI (prob.w - 1) z
      ≤ (2 * x) ^ (prob.w - 1) * (2 * besselAs z) := by gcongr
    _ = (4 / q₀) * ((1 / 2) * ((2 * x) ^ (prob.w - 1) * besselAs z * q₀)) := by
        field_simp [hq0_pos.ne']; ring
    _ ≤ (4 / q₀) * ((1 / 2) * cardyLeading prob c x) := by
        unfold cardyLeading
        have hAs_nn : 0 ≤ (2 * x) ^ (prob.w - 1) * besselAs z :=
          mul_nonneg (by positivity) (besselAs_pos hz_pos).le
        gcongr
    _ ≤ (4 / q₀) * prob.cardyV (c / 12) (c * x ^ 2 / 3) := by gcongr

/-! ### 2. Pointwise exponential smallness on `[0, ξ_*/2]` and `ctu:strip` (1) -/

/-- If `prob.cardyNorm (c / 12) g = 0` for `g ∈ TestClass prob (c / 12)` with `24 S ≤ c`,
then `g t = 0` for every `t > 0`. -/
lemma testClass_eq_zero_of_cardyNorm_zero (prob : FixedWeightProblem) {c : ℝ}
    (hc1 : 1 ≤ c) (hcS : 24 * prob.totalShift ≤ c) {g : ℝ → ℝ}
    (hg : TestClass prob (c / 12) g) (hM0 : prob.cardyNorm (c / 12) g = 0) :
    ∀ t : ℝ, 0 < t → g t = 0 := by
  have ha_lt : prob.totalShift < c / 12 := by linarith [prob.totalShift_nonneg]
  have ha_le : prob.totalShift ≤ c / 12 := ha_lt.le
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ |g t| * prob.cardyV (c / 12) t := fun t ht =>
    mul_nonneg (abs_nonneg _) (prob.cardyV_nonneg ha_le (mem_Ioi.mp ht).le)
  have hcont_V : Continuous (prob.cardyV (c / 12)) := by
    have heq : prob.cardyV (c / 12) = fun t : ℝ => (cardyVC prob (c / 12) (t : ℂ)).re := by
      ext t; rw [cardyVC_ofReal, Complex.ofReal_re]
    rw [heq]
    exact Complex.continuous_re.comp ((cardyVC_entire prob (c / 12)).continuous.comp Complex.continuous_ofReal)
  have hcont : ContinuousOn (fun t => |g t| * prob.cardyV (c / 12) t) (Ioi 0) :=
    (hg.cont.abs.mono Ioi_subset_Ici_self).mul hcont_V.continuousOn
  have hae : (fun t => |g t| * prob.cardyV (c / 12) t) =ᵐ[volume.restrict (Ioi 0)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnonneg))
      hg.int_cardy).mp hM0
  intro t ht
  by_contra hne
  have hV_pos : 0 < prob.cardyV (c / 12) t := by
    have h1 := cardyV_ge_besselI_shift prob ha_lt ht
    have harg_pos : 0 < 4 * π * √((c / 12 - prob.totalShift) * t) :=
      mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr ha_lt) ht))
    have hI_pos : 0 < besselI (prob.w - 1 + prob.m) (4 * π * √((c / 12 - prob.totalShift) * t)) := by
      unfold besselI
      have hs_pos : 0 < besselS (prob.w - 1 + prob.m) ((4 * π * √((c / 12 - prob.totalShift) * t)) ^ 2 / 4) := by
        unfold besselS
        have hsum := summable_besselTerm (prob.w - 1 + prob.m)
          (by positivity : 0 ≤ (4 * π * √((c / 12 - prob.totalShift) * t)) ^ 2 / 4)
        have h0_pos : 0 < besselTerm (prob.w - 1 + prob.m)
            ((4 * π * √((c / 12 - prob.totalShift) * t)) ^ 2 / 4) 0 := by
          unfold besselTerm; positivity
        exact lt_of_lt_of_le h0_pos (hsum.le_tsum 0 fun k _ => by unfold besselTerm; positivity)
      positivity
    have hprod_pos : 0 < ∏ l, prob.μ l := Finset.prod_pos fun l _ => prob.hμ l
    have hsq_pos : 0 < √(t / (c / 12 - prob.totalShift)) :=
      Real.sqrt_pos.mpr (div_pos ht (sub_pos.mpr ha_lt))
    have hrhs_pos : 0 < (∏ l, prob.μ l) * (2 * π) ^ prob.m *
        √(t / (c / 12 - prob.totalShift)) ^ (prob.w - 1 + prob.m) *
        besselI (prob.w - 1 + prob.m) (4 * π * √((c / 12 - prob.totalShift) * t)) := by positivity
    linarith
  have hf_pos : 0 < |g t| * prob.cardyV (c / 12) t := mul_pos (abs_pos.mpr hne) hV_pos
  have hf_cont_at : ContinuousAt (fun s => |g s| * prob.cardyV (c / 12) s) t :=
    hcont.continuousAt (isOpen_Ioi.mem_nhds ht)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hf_cont_at.eventually (Ioi_mem_nhds (half_lt_self hf_pos)))
  let r : ℝ := min δ (t / 2)
  have hr_pos : 0 < r := lt_min hδ_pos (half_pos ht)
  have hsub : Ioo (t - r) (t + r) ⊆ Ioi 0 := fun s hs => by
    have : r ≤ t / 2 := min_le_right _ _
    exact mem_Ioi.mpr (by linarith [hs.1])
  have hpos_meas : 0 < volume.restrict (Ioi 0) (Ioo (t - r) (t + r)) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hzero_on : ∀ᵐ s ∂(volume.restrict (Ioi 0)), s ∉ Ioo (t - r) (t + r) := by
    filter_upwards [hae] with s hs hmem
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_lt]
      have : r ≤ δ := min_le_left _ _
      constructor <;> linarith [hmem.1, hmem.2]
    have hgt := hδ hdist
    simp only [Pi.zero_apply] at hs
    linarith
  have hmeas0 : volume.restrict (Ioi 0) (Ioo (t - r) (t + r)) = 0 :=
    MeasureTheory.measure_mono_null (fun s hs => by simpa using hs) (MeasureTheory.ae_iff.mp hzero_on)
  exact hpos_meas.ne' hmeas0

/-- **Pointwise exponential smallness on `[0, ξ_*/2]`**: for `c ≥ c₀` and `g ∈ TestClass prob (c / 12)`,
`|g (c * x ^ 2 / 3)| * exp (c * (2π/3) * x) ≤ C * exp (-κ * c) * M[g]` for all `x ∈ [0, ξ_*/2]`. -/
theorem pointwise_g_exp_small (prob : FixedWeightProblem) :
    ∃ c₀ C κ : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧ 0 < κ ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        ∀ {x : ℝ}, 0 ≤ x → x ≤ xiStar / 2 →
          |g (c * x ^ 2 / 3)| * Real.exp (c * (2 * π / 3) * x) ≤
            C * Real.exp (-κ * c) * prob.cardyNorm (c / 12) g := by
  have hξ := xiStar_pos
  obtain ⟨U⟩ := WeightAxioms.fixedWeightAxioms_of_problem prob
  obtain ⟨c_Kw, C_Klo, hcKw8, hCKlo, hPJ_thm⟩ := stripPoissonJensen_general prob
  set δ : ℝ := xiStar / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  let C_PJ : ℝ := pjConstOf U.C_e U.c_band C_Klo (slitL xiStar)
  let c_PJ : ℝ := max (max (max 1 (24 * prob.totalShift)) U.c₀) c_Kw
  have hcPJ1 : 1 ≤ c_PJ :=
    (le_max_left 1 (24 * prob.totalShift)).trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨C_M1, C_M2, hCM1, hpropM⟩ := proposition_M_exp_general realSliceData
    (C_PJ := C_PJ) (p_e := U.p_e) hcPJ1 U.hp_e_nn
  let κ₀ : ℝ := 2.228 * δ ^ ((3 : ℝ) / 2)
  have hκ₀ : 0 < κ₀ := by positivity
  obtain ⟨C₄, _, hC₄le⟩ := Integration.exists_rpow_le_mul_exp (p := C_M1) (κ := κ₀ / 2) (by positivity)
  have hC₄_pos : 0 < C₄ := by
    have h1 := hC₄le 1 le_rfl
    simp only [Real.one_rpow] at h1
    have hexp_pos : 0 < Real.exp (κ₀ / 2 * 1) := Real.exp_pos _
    nlinarith
  refine ⟨c_PJ, Real.exp C_M2 * δ⁻¹ * C₄, κ₀ / 2,
    (le_max_left _ _).trans (le_max_left _ _), by positivity, half_pos hκ₀,
    fun {c} hc {g} hg {x} hx0 hx_le => ?_⟩
  have hcm : max 1 (24 * prob.totalShift) ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcm
  have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans hcm
  have hc0 : 0 < c := by linarith
  have ha_le : prob.totalShift ≤ c / 12 := by linarith [prob.totalShift_nonneg]
  set M : ℝ := prob.cardyNorm (c / 12) g
  have hM_nn : 0 ≤ M := prob.cardyNorm_nonneg ha_le g
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · -- When `M = 0`, `g = 0` on `(0, ∞)` and hence at `0` by continuity
    have hg_zero : ∀ t : ℝ, 0 ≤ t → g t = 0 := fun t ht => by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
          (hg.cont 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        have hlim0 : Tendsto g (𝓝[>] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs =>
            (testClass_eq_zero_of_cardyNorm_zero prob hc1 hcS hg hM0.symm s hs).symm)
        exact tendsto_nhds_unique hlim hlim0
      · exact testClass_eq_zero_of_cardyNorm_zero prob hc1 hcS hg hM0.symm t ht_pos
    rw [hg_zero _ (by positivity), abs_zero, zero_mul, ← hM0, mul_zero]
  · have hcU : U.c₀ ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
    have hcKw' : c_Kw ≤ c := (le_max_right _ _).trans hc
    obtain ⟨P, hPCe, hPpe, hPcb⟩ : ∃ P : PropositionPAxioms prob c,
        P.C_e = U.C_e ∧ P.p_e = U.p_e ∧ P.c_band = U.c_band :=
      ⟨(U.axioms_at hcU).toPropositionPAxioms, U.uniform_C_e hcU, U.uniform_p_e hcU,
        U.uniform_c_band hcU⟩
    have hPJ_at : ∀ y ∈ Ico 0 xiStar, g (c * y ^ 2 / 3) ≠ 0 →
        Real.log |g (c * y ^ 2 / 3)| ≤ c * majorantReal y + Real.log M -
          (1 / 2 : ℝ) * Real.log c +
          (U.p_e + 1 / 2) * (1 - realSliceData.slitMassAt y) * Real.log c +
          realSliceData.slitEntropyAt y + C_PJ := by
      intro y hy hy_ne
      have h := hPJ_thm P hcKw' hg hMpos y hy hy_ne
      rwa [hPCe, hPpe, hPcb] at h
    have hexp_bd := hpropM hc hMpos hPJ_at
    have hx_mem : x ∈ Ico 0 xiStar := ⟨hx0, by linarith⟩
    have hx_pos_δ : δ ≤ xiStar - x := by dsimp [δ]; linarith
    have hMexp := hexp_bd x hx_mem
    have hUdef : majorantReal x + (2 * π / 3) * x ≤ -slitDeficit (xiStar - x) :=
      majorantReal_g_deficit hx_mem
    have hslit_def := slitDeficit_ge (le_trans hδ0.le hx_pos_δ) (by linarith [hx0])
    have hδ_rpow : δ ^ ((3 : ℝ) / 2) ≤ (xiStar - x) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hδ0.le hx_pos_δ (by norm_num)
    have hU_le : majorantReal x + (2 * π / 3) * x ≤ -κ₀ := by
      calc majorantReal x + (2 * π / 3) * x
          ≤ -slitDeficit (xiStar - x) := hUdef
        _ ≤ -(2.228 * (xiStar - x) ^ ((3 : ℝ) / 2)) := neg_le_neg hslit_def
        _ ≤ -(2.228 * δ ^ ((3 : ℝ) / 2)) :=
            neg_le_neg (mul_le_mul_of_nonneg_left hδ_rpow (by norm_num))
        _ = -κ₀ := rfl
    have hsqrt_le : √(xiStar - x) ≤ 1 := by
      have hle1 : xiStar - x ≤ 1 := by linarith [xiStar_lt_one]
      calc √(xiStar - x) ≤ √1 := Real.sqrt_le_sqrt hle1
        _ = 1 := Real.sqrt_one
    have hinv_le : (xiStar - x)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ0 hx_pos_δ
    have hc_m12 : c ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    have hexp_comb :
        Real.exp (c * majorantReal x + C_M1 * √(xiStar - x) * Real.log c) *
          Real.exp (c * (2 * π / 3) * x) ≤
          Real.exp (-κ₀ * c + C_M1 * Real.log c) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : c * (majorantReal x + (2 * π / 3) * x) ≤ c * (-κ₀) :=
        mul_le_mul_of_nonneg_left hU_le hc0.le
      have h2 : C_M1 * √(xiStar - x) * Real.log c ≤ C_M1 * 1 * Real.log c := by
        have hlog : 0 ≤ Real.log c := Real.log_nonneg hc1
        have hCM_log : 0 ≤ C_M1 * Real.log c := mul_nonneg hCM1 hlog
        nlinarith [hsqrt_le]
      linarith
    have hpow_exp : Real.exp (-κ₀ * c + C_M1 * Real.log c) ≤ C₄ * Real.exp (-(κ₀ / 2) * c) := by
      rw [Real.exp_add, mul_comm C_M1, ← Real.rpow_def_of_pos hc0]
      have h4 := hC₄le c hc1
      calc Real.exp (-κ₀ * c) * c ^ C_M1
          ≤ Real.exp (-κ₀ * c) * (C₄ * Real.exp (κ₀ / 2 * c)) :=
            mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
        _ = C₄ * (Real.exp (-κ₀ * c) * Real.exp (κ₀ / 2 * c)) := by ring
        _ = C₄ * Real.exp (-(κ₀ / 2) * c) := by rw [← Real.exp_add]; congr 2; ring
    calc |g (c * x ^ 2 / 3)| * Real.exp (c * (2 * π / 3) * x)
        ≤ (Real.exp C_M2 * M * c ^ (-(1 / 2 : ℝ)) * (xiStar - x)⁻¹ *
            Real.exp (c * majorantReal x + C_M1 * √(xiStar - x) * Real.log c)) *
            Real.exp (c * (2 * π / 3) * x) := by gcongr
      _ = Real.exp C_M2 * M * c ^ (-(1 / 2 : ℝ)) * (xiStar - x)⁻¹ *
            (Real.exp (c * majorantReal x + C_M1 * √(xiStar - x) * Real.log c) *
              Real.exp (c * (2 * π / 3) * x)) := by ring
      _ ≤ Real.exp C_M2 * M * 1 * δ⁻¹ * Real.exp (-κ₀ * c + C_M1 * Real.log c) := by
            have hinv_nn : 0 ≤ (xiStar - x)⁻¹ := inv_nonneg.mpr (by linarith [hx_pos_δ, hδ0])
            gcongr
      _ ≤ Real.exp C_M2 * M * 1 * δ⁻¹ * (C₄ * Real.exp (-(κ₀ / 2) * c)) := by
            gcongr
      _ = (Real.exp C_M2 * δ⁻¹ * C₄) * Real.exp (-(κ₀ / 2) * c) * M := by ring

private lemma norm_besselSC_le_exp_re (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖besselSC n (z ^ 2 / 4)‖ ≤ Real.exp z.re := by
  rw [besselSC_eq_sin_integral n z, norm_mul, norm_inv, Complex.norm_real]
  have hsn : 0 < sinEvenIntegral n := sinEvenIntegral_pos n
  have hfac : 0 < (Nat.factorial n : ℝ) * sinEvenIntegral n := mul_pos (by positivity) hsn
  rw [Real.norm_of_nonneg hfac.le]
  have hpt : ∀ θ ∈ Ioc (0 : ℝ) π,
      ‖Complex.exp (z * (Real.cos θ : ℝ)) * ((Real.sin θ ^ (2 * n) : ℝ) : ℂ)‖ ≤
        Real.exp z.re * Real.sin θ ^ (2 * n) := fun θ _ => by
    rw [norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n),
      mul_comm z, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left hz (Real.cos_le_one θ)))
      (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n)
  have hint := intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le
    (Eventually.of_forall hpt) ((by fun_prop : Continuous fun θ : ℝ =>
      Real.exp z.re * Real.sin θ ^ (2 * n)).intervalIntegrable (μ := volume) 0 π)
  rw [intervalIntegral.integral_const_mul] at hint
  have hle : ((Nat.factorial n : ℝ) * sinEvenIntegral n)⁻¹ * (Real.exp z.re * sinEvenIntegral n) ≤ Real.exp z.re := by
    have h1 : ((Nat.factorial n : ℝ) * sinEvenIntegral n)⁻¹ * (Real.exp z.re * sinEvenIntegral n) =
        Real.exp z.re / (Nat.factorial n : ℝ) := by
      field_simp [hsn.ne', (Nat.factorial_pos n).ne']
    rw [h1]
    exact div_le_self (Real.exp_pos _).le (by exact_mod_cast Nat.factorial_pos n)
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hfac.le)).trans hle

lemma kernelK_le_pow_mul_exp (w : ℕ) (hw : 1 ≤ w) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    kernelK w (c / 12) (c * x ^ 2 / 3) ≤
      (2 * π * (c * x ^ 2 / 3)) ^ (w - 1) * Real.exp (c * (2 * π / 3) * x) := by
  have hK : (kernelK w (c / 12) (c * x ^ 2 / 3) : ℂ) =
      kernelKC w ((c / 12 : ℝ) : ℂ) ((c * x ^ 2 / 3 : ℝ) : ℂ) := (kernelKC_ofReal w hw _ _).symm
  have hK_nn : 0 ≤ kernelK w (c / 12) (c * x ^ 2 / 3) := kernelK_nonneg (by positivity) (by positivity)
  rw [← Real.norm_of_nonneg hK_nn, ← Complex.norm_real, hK]
  unfold kernelKC
  let z : ℂ := ((c * (2 * π / 3) * x : ℝ) : ℂ)
  have harg : 4 * (π : ℂ) ^ 2 * ((c / 12 : ℝ) : ℂ) * ((c * x ^ 2 / 3 : ℝ) : ℂ) = z ^ 2 / 4 := by
    dsimp [z]; push_cast; ring
  rw [harg, norm_mul, norm_pow,
    show 2 * (π : ℂ) * ((c * x ^ 2 / 3 : ℝ) : ℂ) = ((2 * π * (c * x ^ 2 / 3) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hz_re : z.re = c * (2 * π / 3) * x := by simp [z]
  have hsc := norm_besselSC_le_exp_re (w - 1) (by rw [hz_re]; positivity)
  rw [hz_re] at hsc
  exact mul_le_mul_of_nonneg_left hsc (by positivity)

/-- **`ctu:strip` (1) at general `(w, Q)`**: for every `prob : FixedWeightProblem`, there exist
`c₀, C, κ > 0` (independent of `c` and `g`) such that for all `c ≥ c₀` and `g ∈ TestClass prob (c / 12)`:
1. `∫₀^{c(ξ_*/2)²/3} |g t| K_{c/12}^{(w)}(t) dt ≤ C e^{-κ c} M[g]`;
2. `∫₀^∞ |g t| K_{c/12}^{(w)}(t) dt ≤ C M[g]`;
3. `sup_{|Im b| ≤ 1/2} ‖hankelContinuationW prob.w c g b‖ ≤ C M[g]`. -/
theorem generalWeight_strip_bounds (prob : FixedWeightProblem) :
    ∃ c₀ C κ : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧ 0 < κ ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        (∫ t in (0 : ℝ)..(c * (xiStar / 2) ^ 2 / 3), |g t| * kernelK prob.w (c / 12) t ≤
          C * Real.exp (-κ * c) * prob.cardyNorm (c / 12) g) ∧
        (∫ t in Ioi (0 : ℝ), |g t| * kernelK prob.w (c / 12) t ≤
          C * prob.cardyNorm (c / 12) g) ∧
        (∀ b : ℂ, |b.im| ≤ 1 / 2 →
          ‖hankelContinuationW prob.w c g b‖ ≤ C * prob.cardyNorm (c / 12) g) := by
  have hξ := xiStar_pos
  obtain ⟨c₁, C₁, κ₁, hc₁, hC₁, hκ₁, hpt_exp⟩ := pointwise_g_exp_small prob
  obtain ⟨c₂, C₂, hc₂, hC₂, hK_V⟩ := kernelK_le_mul_cardyV_of_x0 prob (x₀ := xiStar / 2) (by positivity)
  obtain ⟨_, c₃, _, _, hK_int_all⟩ := testClass_integral_kernelK_le prob
  obtain ⟨C_pow, _, hpow_le⟩ := Integration.exists_rpow_le_mul_exp
    (p := (prob.w : ℝ)) (κ := κ₁ / 2) (by positivity)
  have hCpow_pos : 0 < C_pow := by
    have h1 := hpow_le 1 le_rfl
    simp only [Real.one_rpow] at h1
    nlinarith [Real.exp_pos (κ₁ / 2 * 1)]
  let A_w : ℝ := (2 * π * ((xiStar / 2) ^ 2 / 3)) ^ (prob.w - 1) * ((xiStar / 2) ^ 2 / 3)
  have hAw_pos : 0 < A_w := by dsimp [A_w]; positivity
  let C_head : ℝ := C₁ * A_w * C_pow
  let C_all : ℝ := (2 * π) * (C_head + C₂)
  have hChall_ge : C_head + C₂ ≤ C_all := by
    dsimp [C_all]
    have : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
    nlinarith [show 0 < C_head + C₂ by positivity]
  refine ⟨max (max c₁ c₂) c₃, C_all, κ₁ / 2,
    hc₁.trans ((le_max_left _ _).trans (le_max_left _ _)), by positivity, half_pos hκ₁,
    fun {c} hc {g} hg => ?_⟩
  have hc1' : c₁ ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc2' : c₂ ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc3' : c₃ ≤ c := (le_max_right _ _).trans hc
  have hcm : max 1 (24 * prob.totalShift) ≤ c := hc₁.trans hc1'
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcm
  have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans hcm
  have hc0 : 0 < c := by linarith
  have ha_le : prob.totalShift ≤ c / 12 := by linarith [prob.totalShift_nonneg]
  set t₀ : ℝ := c * (xiStar / 2) ^ 2 / 3
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  set M : ℝ := prob.cardyNorm (c / 12) g
  have hM_nn : 0 ≤ M := prob.cardyNorm_nonneg ha_le g
  -- (1) Head integral
  have hhead : ∫ t in (0 : ℝ)..t₀, |g t| * kernelK prob.w (c / 12) t ≤
      C_head * Real.exp (-(κ₁ / 2) * c) * M := by
    have hpt_t : ∀ t ∈ Icc (0 : ℝ) t₀,
        |g t| * kernelK prob.w (c / 12) t ≤
          (2 * π * ((xiStar / 2) ^ 2 / 3)) ^ (prob.w - 1) * c ^ (prob.w - 1) *
            (C₁ * Real.exp (-κ₁ * c) * M) := by
      intro t ht
      let x : ℝ := √(3 * t / c)
      have hx0 : 0 ≤ x := Real.sqrt_nonneg _
      have hx_le : x ≤ xiStar / 2 := by
        dsimp [x]
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ hc0]; dsimp [t₀] at ht; linarith [ht.2]
      have ht_nn : 0 ≤ t := ht.1
      have ht_eq : c * x ^ 2 / 3 = t := by
        dsimp [x]; rw [Real.sq_sqrt (by positivity)]; field_simp [hc0.ne']
      rw [← ht_eq]
      have hK := kernelK_le_pow_mul_exp prob.w prob.hw hc0 hx0
      have hge := hpt_exp hc1' hg hx0 hx_le
      have hpow_t : (2 * π * (c * x ^ 2 / 3)) ^ (prob.w - 1) ≤
          (2 * π * ((xiStar / 2) ^ 2 / 3)) ^ (prob.w - 1) * c ^ (prob.w - 1) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have hx2 : x ^ 2 ≤ (xiStar / 2) ^ 2 := pow_le_pow_left₀ hx0 hx_le 2
        have h1 : c * x ^ 2 / 3 ≤ c * (xiStar / 2) ^ 2 / 3 := by gcongr
        nlinarith [Real.pi_pos]
      calc |g (c * x ^ 2 / 3)| * kernelK prob.w (c / 12) (c * x ^ 2 / 3)
          ≤ |g (c * x ^ 2 / 3)| *
              ((2 * π * (c * x ^ 2 / 3)) ^ (prob.w - 1) * Real.exp (c * (2 * π / 3) * x)) :=
            mul_le_mul_of_nonneg_left hK (abs_nonneg _)
        _ = (2 * π * (c * x ^ 2 / 3)) ^ (prob.w - 1) *
              (|g (c * x ^ 2 / 3)| * Real.exp (c * (2 * π / 3) * x)) := by ring
        _ ≤ ((2 * π * ((xiStar / 2) ^ 2 / 3)) ^ (prob.w - 1) * c ^ (prob.w - 1)) *
              (C₁ * Real.exp (-κ₁ * c) * M) := by gcongr
    have hcont : ContinuousOn (fun t => |g t| * kernelK prob.w (c / 12) t) (uIcc 0 t₀) := by
      rw [uIcc_of_le ht₀_pos.le]
      exact (hg.cont.abs.mono fun t (ht : t ∈ Icc 0 t₀) => mem_Ici.mpr ht.1).mul
        (continuous_kernelK prob.hw (c / 12)).continuousOn
    have hint_le := intervalIntegral.integral_mono_on ht₀_pos.le hcont.intervalIntegrable
      (intervalIntegrable_const (μ := volume)) hpt_t
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
    have hc_pow : c * c ^ (prob.w - 1) = c ^ (prob.w : ℝ) := by
      rw [Real.rpow_natCast]
      have hw1 : 1 + (prob.w - 1) = prob.w := by have := prob.hw; omega
      conv_rhs => rw [← hw1, pow_add, pow_one]
    have hcp := hpow_le c hc1
    calc ∫ t in (0 : ℝ)..t₀, |g t| * kernelK prob.w (c / 12) t
        ≤ t₀ * ((2 * π * ((xiStar / 2) ^ 2 / 3)) ^ (prob.w - 1) * c ^ (prob.w - 1) *
            (C₁ * Real.exp (-κ₁ * c) * M)) := hint_le
      _ = C₁ * A_w * (c * c ^ (prob.w - 1)) * Real.exp (-κ₁ * c) * M := by
            dsimp [t₀, A_w]; ring
      _ = C₁ * A_w * c ^ (prob.w : ℝ) * Real.exp (-κ₁ * c) * M := by rw [hc_pow]
      _ ≤ C₁ * A_w * (C_pow * Real.exp (κ₁ / 2 * c)) * Real.exp (-κ₁ * c) * M := by gcongr
      _ = C_head * (Real.exp (κ₁ / 2 * c) * Real.exp (-κ₁ * c)) * M := by dsimp [C_head]; ring
      _ = C_head * Real.exp (-(κ₁ / 2) * c) * M := by
            rw [← Real.exp_add, show κ₁ / 2 * c + -κ₁ * c = -(κ₁ / 2) * c by ring]
  -- (2) Total `L¹` integral
  have hint_all : IntegrableOn (fun t => |g t| * kernelK prob.w (c / 12) t) (Ioi 0) :=
    (hK_int_all hc3' hg).1
  have htotal : ∫ t in Ioi (0 : ℝ), |g t| * kernelK prob.w (c / 12) t ≤ (C_head + C₂) * M := by
    have hsplit : ∫ t in Ioi (0 : ℝ), |g t| * kernelK prob.w (c / 12) t =
        (∫ t in Ioc 0 t₀, |g t| * kernelK prob.w (c / 12) t) +
        (∫ t in Ioi t₀, |g t| * kernelK prob.w (c / 12) t) := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi ht₀_pos.le)),
        Ioc_union_Ioi_eq_Ioi ht₀_pos.le]
    have h1 : ∫ t in Ioc 0 t₀, |g t| * kernelK prob.w (c / 12) t ≤ C_head * M := by
      rw [← intervalIntegral.integral_of_le ht₀_pos.le]
      have hexp1 : Real.exp (-(κ₁ / 2) * c) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hκ₁, hc0])
      calc ∫ t in (0 : ℝ)..t₀, |g t| * kernelK prob.w (c / 12) t
          ≤ C_head * Real.exp (-(κ₁ / 2) * c) * M := hhead
        _ ≤ C_head * 1 * M := by gcongr
        _ = C_head * M := by ring
    have h2 : ∫ t in Ioi t₀, |g t| * kernelK prob.w (c / 12) t ≤ C₂ * M := by
      have hmono : ∫ t in Ioi t₀, |g t| * kernelK prob.w (c / 12) t ≤
          ∫ t in Ioi t₀, C₂ * (|g t| * prob.cardyV (c / 12) t) := by
        refine setIntegral_mono_on (hint_all.mono_set (Ioi_subset_Ioi ht₀_pos.le))
          ((hg.int_cardy.mono_set (Ioi_subset_Ioi ht₀_pos.le)).const_mul C₂)
          measurableSet_Ioi fun t ht => ?_
        calc |g t| * kernelK prob.w (c / 12) t
            ≤ |g t| * (C₂ * prob.cardyV (c / 12) t) :=
              mul_le_mul_of_nonneg_left (hK_V hc2' (mem_Ioi.mp ht).le) (abs_nonneg _)
          _ = C₂ * (|g t| * prob.cardyV (c / 12) t) := by ring
      have hsub : ∫ t in Ioi t₀, C₂ * (|g t| * prob.cardyV (c / 12) t) ≤ C₂ * M := by
        rw [MeasureTheory.integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ hC₂.le
        refine setIntegral_mono_set hg.int_cardy ?_ (Ioi_subset_Ioi ht₀_pos.le).eventuallySubset
        exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
          mul_nonneg (abs_nonneg _) (prob.cardyV_nonneg ha_le (mem_Ioi.mp ht).le))
      exact hmono.trans hsub
    linarith
  -- (3) Strip sup bound
  have hsup : ∀ b : ℂ, |b.im| ≤ 1 / 2 → ‖hankelContinuationW prob.w c g b‖ ≤ C_all * M := by
    intro b hb
    unfold hankelContinuationW
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hdom : ∫ t in Ioi (0 : ℝ), ‖(g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)‖ ≤
        ∫ t in Ioi (0 : ℝ), |g t| * kernelK prob.w (c / 12) t := by
      refine setIntegral_mono_on ?_ hint_all measurableSet_Ioi fun t ht => ?_
      · have hint_b : IntegrableOn (fun t : ℝ => (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) (Ioi 0) := by
          refine hint_all.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_))
          · exact ((Complex.continuous_ofReal.comp_continuousOn (hg.cont.mono Ioi_subset_Ici_self)).mul
              ((kernelKC_entire_t prob.w _).continuous.comp Complex.continuous_ofReal).continuousOn).aestronglyMeasurable
              measurableSet_Ioi
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left
              (norm_kernelKC_strip_le prob.w prob.hw hc0 (mem_Ioi.mp hs).le hb) (abs_nonneg _)
        exact hint_b.norm
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (norm_kernelKC_strip_le prob.w prob.hw hc0 (mem_Ioi.mp ht).le hb) (abs_nonneg _)
    calc 2 * π * ‖∫ t in Ioi (0 : ℝ), (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)‖
        ≤ 2 * π * ∫ t in Ioi (0 : ℝ), ‖(g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ 2 * π * ∫ t in Ioi (0 : ℝ), |g t| * kernelK prob.w (c / 12) t :=
          mul_le_mul_of_nonneg_left hdom (by positivity)
      _ ≤ 2 * π * ((C_head + C₂) * M) := mul_le_mul_of_nonneg_left htotal (by positivity)
      _ = C_all * M := by dsimp [C_all]; ring
  refine ⟨?_, htotal.trans (mul_le_mul_of_nonneg_right hChall_ge hM_nn), hsup⟩
  have h1 : C_head ≤ C_all := (le_add_of_nonneg_right hC₂.le).trans hChall_ge
  exact hhead.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hM_nn)

/-! ### 3. Leading edge Hankel asymptotic on `E_+ = {v + i/2 : v ≥ 0}` (`ctu:strip` (2)) -/

/-- Leading prefactor `-(√2 π e^{iπ/4} / √(v + i/2)) * (i / (2 (v + i/2)))^{w-1}` (`ctu:strip` (2)). -/
def edgeLeadingPref (w : ℕ) (v : ℝ) : ℂ :=
  -(√2 * (π : ℂ) * Complex.exp (Complex.I * (π : ℂ) / 4)) /
    ((v : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) *
    (Complex.I / (2 * ((v : ℂ) + Complex.I / 2))) ^ (w - 1)

/-- Leading edge Hankel integral on `E_+` (`ctu:strip` (2) leading order):
`edgeLeadingPref prob.w v * ∫_{ξ_*/2}^∞ g(c x²/3) V(c x²/3) / Q(e^{-4π x}) e^{-i (4π/3) c v x} (2 c x / 3) dx`. -/
def edgeLeadingIntegral (prob : FixedWeightProblem) (c : ℝ) (g : ℝ → ℝ) (v : ℝ) : ℂ :=
  edgeLeadingPref prob.w v *
    ∫ x in Ioi (xiStar / 2),
      ((g (c * x ^ 2 / 3) * prob.cardyV (c / 12) (c * x ^ 2 / 3) / nullAmp prob x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) *
        ((2 * c * x / 3 : ℝ) : ℂ)

private lemma norm_v_add_I_div_two_ge {v : ℝ} (hv : 0 ≤ v) :
    (1 + v) / 3 ≤ ‖(v : ℂ) + Complex.I / 2‖ := by
  have hnorm : ‖(v : ℂ) + Complex.I / 2‖ = √(v ^ 2 + (1 / 2 : ℝ) ^ 2) := by
    have : (v : ℂ) + Complex.I / 2 = (v : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_add_mul_I]
  rw [hnorm, Real.le_sqrt (by positivity) (by positivity)]
  nlinarith [sq_nonneg (2 * v - 1 / 2)]

private lemma kernelKC_eq_besselIC_edge (w : ℕ) {c x v : ℝ} (hc : 0 < c) (hx : 0 < x) :
    let b : ℂ := (v : ℂ) + Complex.I / 2
    let z : ℂ := ((4 * π / 3 * c * x : ℝ) : ℂ) * (-Complex.I * b)
    kernelKC w (-(c : ℂ) * b ^ 2 / 3) ((c * x ^ 2 / 3 : ℝ) : ℂ) =
      (Complex.I * (x : ℂ) / b) ^ (w - 1) * besselIC (w - 1) z := by
  intro b z
  have hb_ne : b ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp [b] at this
  have hcx_ne : ((c * x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hc hx).ne'
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hz_ne : z / 2 ≠ 0 := by
    dsimp [z]
    have h1 : ((4 * π / 3 * c * x : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    exact div_ne_zero (mul_ne_zero h1 (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hb_ne)) two_ne_zero
  have hz_sq : 4 * (π : ℂ) ^ 2 * (-(c : ℂ) * b ^ 2 / 3) * ((c * x ^ 2 / 3 : ℝ) : ℂ) = z ^ 2 / 4 := by
    dsimp [z]
    push_cast
    linear_combination -16 / 9 * (π : ℂ) ^ 2 * (c : ℂ) ^ 2 * (x : ℂ) ^ 2 * b ^ 2 * Complex.I_sq / 4
  unfold kernelKC besselIC
  rw [hz_sq]
  have hfac : (2 * (π : ℂ) * ((c * x ^ 2 / 3 : ℝ) : ℂ)) ^ (w - 1) =
      (Complex.I * (x : ℂ) / b) ^ (w - 1) * (z / 2) ^ (w - 1) := by
    rw [← mul_pow]
    congr 1
    dsimp [z]
    push_cast
    field_simp [hb_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hfac, mul_assoc]

private lemma besselOneTerm_edge_eq {c x v : ℝ} (hc : 0 < c) (hx : 0 < x) (hv : 0 ≤ v) :
    let b : ℂ := (v : ℂ) + Complex.I / 2
    let z : ℂ := ((4 * π / 3 * c * x : ℝ) : ℂ) * (-Complex.I * b)
    (-2 * (π : ℂ)) * (Complex.I * (x : ℂ) / b) ^ (w - 1) * besselOneTerm z =
      edgeLeadingPref w v *
        (((2 * x) ^ (w - 1) * besselAs (c * (2 * π * x / 3)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) := by
  intro b z
  have hb_ne : b ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp [b] at this
  have hα_pos : 0 < 4 * π / 3 * c * x := by positivity
  have hb_re : 0 ≤ b.re := by simp [b, hv]
  have hb_im : 0 < b.im := by simp [b]
  have hb_arg_pos : 0 < b.arg := by
    have hsin : 0 < Real.sin b.arg := by
      rw [Complex.sin_arg]; exact div_pos hb_im (norm_pos_iff.mpr hb_ne)
    have hmem := Complex.arg_mem_Ioc b
    by_contra hle
    push Not at hle
    have hsin_le : Real.sin b.arg ≤ 0 := by
      have h1 : 0 ≤ -b.arg := by linarith
      have h2 : -b.arg ≤ π := by linarith [hmem.1]
      have h3 : 0 ≤ Real.sin (-b.arg) := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
      rw [Real.sin_neg] at h3; linarith
    linarith
  have hb_arg_le : b.arg ≤ π / 2 := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hb_re)
  have hnegIb : -Complex.I * b = ((1 / 2 : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * Complex.I := by
    dsimp [b]; push_cast; linear_combination -Complex.I_sq / 2
  have hnegIb_re : 0 < (-Complex.I * b).re := by rw [hnegIb]; simp
  have hnegIb_ne : -Complex.I * b ≠ 0 := by
    intro h0; rw [h0] at hnegIb_re; simp at hnegIb_re
  have hnegIb_arg : (-Complex.I * b).arg = b.arg - π / 2 := by
    have h1 : Complex.exp (-(Complex.I * (π / 2 : ℂ))) = -Complex.I := by
      rw [show -(Complex.I * (π / 2 : ℂ)) = ((- (π / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      simp
    have h2 : -Complex.I * b = (‖b‖ : ℂ) * Complex.exp (((b.arg - π / 2 : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← h1, ← Complex.norm_mul_exp_arg_mul_I b]
      have : Complex.exp (-(Complex.I * (π / 2 : ℂ))) * ((‖b‖ : ℂ) * Complex.exp (b.arg * Complex.I)) =
          (‖b‖ : ℂ) * (Complex.exp (-(Complex.I * (π / 2 : ℂ))) * Complex.exp (b.arg * Complex.I)) := by ring
      rw [this, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [h2, Complex.arg_real_mul _ (norm_pos_iff.mpr hb_ne), Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlog_negIb : Complex.log (-Complex.I * b) = Complex.log b - Complex.I * (π / 2 : ℂ) := by
    apply Complex.ext
    · rw [Complex.log_re, Complex.sub_re, Complex.log_re, norm_mul, norm_neg, Complex.norm_I, one_mul]
      simp
    · rw [Complex.log_im, Complex.sub_im, Complex.log_im, hnegIb_arg]
      simp
  have hlog_z : Complex.log z = ((Real.log (4 * π / 3 * c * x) : ℝ) : ℂ) + Complex.log (-Complex.I * b) := by
    dsimp [z]
    rw [Complex.log_mul (Complex.ofReal_ne_zero.mpr hα_pos.ne') hnegIb_ne,
      Complex.ofReal_log hα_pos.le]
    rw [Complex.arg_ofReal_of_nonneg hα_pos.le, zero_add, hnegIb_arg]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hexp_log : Complex.exp (-(1 / 2 : ℂ) * Complex.log z) =
      ((√(4 * π / 3 * c * x) : ℝ) : ℂ)⁻¹ *
        Complex.exp (Complex.I * (π : ℂ) / 4) / b ^ (1 / 2 : ℂ) := by
    rw [hlog_z, hlog_negIb, Complex.cpow_def_of_ne_zero hb_ne]
    rw [show -(1 / 2 : ℂ) * (((Real.log (4 * π / 3 * c * x) : ℝ) : ℂ) +
            (Complex.log b - Complex.I * (π / 2 : ℂ))) =
          ((-(1 / 2 : ℝ) * Real.log (4 * π / 3 * c * x) : ℝ) : ℂ) +
            Complex.I * (π : ℂ) / 4 - Complex.log b * (1 / 2 : ℂ) by push_cast; ring]
    rw [Complex.exp_sub, Complex.exp_add, ← Complex.ofReal_exp]
    have hsqrt : Real.exp (-(1 / 2 : ℝ) * Real.log (4 * π / 3 * c * x)) =
        (√(4 * π / 3 * c * x))⁻¹ := by
      rw [show -(1 / 2 : ℝ) * Real.log (4 * π / 3 * c * x) =
            Real.log (4 * π / 3 * c * x) * (-(1 / 2 : ℝ)) by ring,
        ← Real.rpow_def_of_pos hα_pos, Real.rpow_neg hα_pos.le, ← Real.sqrt_eq_rpow]
    rw [hsqrt, Complex.ofReal_inv]
  have hz_exp : Complex.exp z =
      ((Real.exp (c * (2 * π * x / 3)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) := by
    have hz_split : z = ((c * (2 * π * x / 3) : ℝ) : ℂ) +
        (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) := by
      dsimp [z]; rw [hnegIb]; push_cast; ring
    rw [hz_split, Complex.exp_add, Complex.ofReal_exp]
  unfold besselOneTerm edgeLeadingPref besselAs
  rw [hz_exp, hexp_log]
  have hsq_eq : (√(2 * π) : ℝ) * √(4 * π / 3 * c * x) =
      √2 * √(2 * π * (c * (2 * π * x / 3))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hsq_eqC : ((√(2 * π) : ℝ) : ℂ) * ((√(4 * π / 3 * c * x) : ℝ) : ℂ) =
      (√2 : ℂ) * ((√(2 * π * (c * (2 * π * x / 3))) : ℝ) : ℂ) := by
    exact_mod_cast hsq_eq
  have h2sqC : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hpow_eq : (Complex.I * (x : ℂ) / b) ^ (w - 1) =
      (Complex.I / (2 * b)) ^ (w - 1) * ((2 * x : ℝ) : ℂ) ^ (w - 1) := by
    rw [← mul_pow]; congr 1; push_cast; field_simp [hb_ne]
  have hs1 : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : ((√(4 * π / 3 * c * x) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs3 : ((√(2 * π * (c * (2 * π * x / 3))) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hb12 : b ^ (1 / 2 : ℂ) ≠ 0 := by rw [Complex.cpow_def_of_ne_zero hb_ne]; exact Complex.exp_ne_zero _
  have hcoeff : (-2 * (π : ℂ)) / (((√(2 * π) : ℝ) : ℂ) * ((√(4 * π / 3 * c * x) : ℝ) : ℂ)) =
      -(√2 * (π : ℂ)) / ((√(2 * π * (c * (2 * π * x / 3))) : ℝ) : ℂ) := by
    rw [hsq_eqC]
    have hs2ne : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h2sq' : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [sq, h2sqC]
    field_simp [hs2ne, hs3]
    rw [h2sq']
  rw [hpow_eq]
  calc (-2 * (π : ℂ)) * ((Complex.I / (2 * b)) ^ (w - 1) * ((2 * x : ℝ) : ℂ) ^ (w - 1)) *
        (((Real.exp (c * (2 * π * x / 3)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) /
          ((√(2 * π) : ℝ) : ℂ) *
          (((√(4 * π / 3 * c * x) : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (π : ℂ) / 4) / b ^ (1 / 2 : ℂ)))
      = ((-2 * (π : ℂ)) / (((√(2 * π) : ℝ) : ℂ) * ((√(4 * π / 3 * c * x) : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * (π : ℂ) / 4) / b ^ (1 / 2 : ℂ)) *
          (Complex.I / (2 * b)) ^ (w - 1) * ((2 * x : ℝ) : ℂ) ^ (w - 1) *
          ((Real.exp (c * (2 * π * x / 3)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) := by
        field_simp [hs1, hs2, hb12]
    _ = (-(√2 * (π : ℂ)) / ((√(2 * π * (c * (2 * π * x / 3))) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (π : ℂ) / 4) / b ^ (1 / 2 : ℂ)) *
          (Complex.I / (2 * b)) ^ (w - 1) * ((2 * x : ℝ) : ℂ) ^ (w - 1) *
          ((Real.exp (c * (2 * π * x / 3)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) := by
        rw [hcoeff]
    _ = _ := by
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
        dsimp [b]
        ring

set_option maxHeartbeats 1600000 in
/-- **`ctu:strip` (2) at leading order (`generalWeight_edge_hankel_leading`, Step A4)**:
for every `prob : FixedWeightProblem`, there exist `c₀, C > 0` such that for all `c ≥ c₀`,
all `g ∈ TestClass prob (c / 12)`, and all `v ≥ 0`:
`‖hankelContinuationW prob.w c g (v + i/2) - edgeLeadingIntegral prob c g v‖ ≤ C M[g] / (c (1 + v)^{w - 1/2})`. -/
theorem generalWeight_edge_hankel_leading (prob : FixedWeightProblem) :
    ∃ c₀ C : ℝ, max 1 (24 * prob.totalShift) ≤ c₀ ∧ 0 < C ∧
      ∀ {c : ℝ}, c₀ ≤ c → ∀ {g : ℝ → ℝ}, TestClass prob (c / 12) g →
        ∀ {v : ℝ}, 0 ≤ v →
          ‖hankelContinuationW prob.w c g ((v : ℂ) + Complex.I / 2) -
            edgeLeadingIntegral prob c g v‖ ≤
            C * prob.cardyNorm (c / 12) g / (c * (1 + v) ^ ((prob.w - 1 : ℕ) + (1 / 2 : ℝ))) := by
  have hξ := xiStar_pos
  set p : ℕ := prob.w - 1 with hp_def
  obtain ⟨CB, hCB_pos, hB_lead⟩ := besselIC_leading_sharp p
  obtain ⟨CV, hCV_pos, hV_lead⟩ := generalWeight_cardyV_leading prob (x₀ := xiStar / 2) (by positivity)
  obtain ⟨hq0_pos, hq_bds⟩ := nullPoly_exp_bounds prob (x₀ := xiStar / 2) (by positivity)
  obtain ⟨c_pt, C_pt, κ_pt, hc_pt, hC_pt, hκ_pt, hpt_exp⟩ := pointwise_g_exp_small prob
  obtain ⟨c_int, hc_int, hint_W⟩ := hankelContinuationW_integrable prob
  set q₀ : ℝ := prob.nullPoly (Real.exp (-4 * π * (xiStar / 2)))
  -- Exponential absorption constants
  let κ_tail : ℝ := 2 * π / 3 * (xiStar / 2)
  have hκ_tail_pos : 0 < κ_tail := by dsimp [κ_tail]; positivity
  obtain ⟨C_et, _, het_le⟩ := Integration.exists_rpow_le_mul_exp (p := (1 : ℝ)) (κ := κ_tail) hκ_tail_pos
  have hCet_pos : 0 < C_et := by
    have h1 := het_le 1 le_rfl; simp at h1; nlinarith [Real.exp_pos κ_tail]
  obtain ⟨C_eh, _, heh_le⟩ := Integration.exists_rpow_le_mul_exp (p := (2 : ℝ)) (κ := κ_pt) hκ_pt
  have hCeh_pos : 0 < C_eh := by
    have h1 := heh_le 1 le_rfl; simp at h1; nlinarith [Real.exp_pos κ_pt]
  -- Threshold `c₀` ensuring `w_arg.re ≥ 2`, `‖w_arg‖ ≥ 18`, and `CV / c ≤ 1/2` on `x ≥ ξ_*/2`
  let c₀ : ℝ := max (max (max c_pt c_int) (max 1 (24 * prob.totalShift)))
    (max (2 * CV) (max (36 / (2 * π / 3 * (xiStar / 2))) 1))
  -- Assemble constants for head and tail
  let C_h1 : ℝ := 2 * π * (2 * π * 75) ^ p * 75 * C_pt * C_eh
  let C_h2 : ℝ := 2 * π * (10 + (p : ℝ) * π) * 3 ^ (p + 1) * (xiStar / 2) ^ (p + 1) * C_pt * C_eh
  let C_t1 : ℝ := (2 * π * CB * 3 ^ (p + 2) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (3 / 2 : ℝ)) / (xiStar / 2) +
    2 * π * CB * 3 ^ (p + 1) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) * C_et) * (2 / q₀)
  let C_t2 : ℝ := 2 * √2 * π * 3 ^ (p + 1) / q₀ * CV
  let C_tot : ℝ := C_h1 + C_h2 + C_t1 + C_t2
  refine ⟨c₀, C_tot, (le_max_right _ _).trans (le_max_left _ _), by positivity,
    fun {c} hc {g} hg {v} hv => ?_⟩
  have hc_pt' : c_pt ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hc_int' : c_int ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hc)
  have hcm : max 1 (24 * prob.totalShift) ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hcm
  have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans hcm
  have hc0 : 0 < c := by linarith
  have hc_2CV : 2 * CV ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc_warg : 36 / (2 * π / 3 * (xiStar / 2)) ≤ c :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have ha_le : prob.totalShift ≤ c / 12 := by linarith [prob.totalShift_nonneg]
  set b : ℂ := (v : ℂ) + Complex.I / 2 with hb_def
  have hb_im : |b.im| ≤ 1 / 2 := by simp [b]
  have hb_ge : (1 + v) / 3 ≤ ‖b‖ := norm_v_add_I_div_two_ge hv
  have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le (by positivity) hb_ge
  have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp hb_pos.ne'
  set M : ℝ := prob.cardyNorm (c / 12) g
  have hM_nn : 0 ≤ M := prob.cardyNorm_nonneg ha_le g
  set t₀ : ℝ := c * (xiStar / 2) ^ 2 / 3 with ht₀_def
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  -- Split `hankelContinuationW` into head `(0, t₀]` and tail `(t₀, ∞)`
  have hint_full := hint_W hc_int' hg hb_im
  have hsplit_H : hankelContinuationW prob.w c g b =
      (-2 * (π : ℂ)) * (∫ t in Ioc 0 t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) +
      (-2 * (π : ℂ)) * (∫ t in Ioi t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) := by
    unfold hankelContinuationW
    rw [← mul_add, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi ht₀_pos.le)),
      Ioc_union_Ioi_eq_Ioi ht₀_pos.le]
  -- Useful power inequality `(1 + v)^{p + 1/2}`
  have h1v_pos : 0 < 1 + v := by linarith
  have h1v_ge1 : 1 ≤ 1 + v := by linarith
  have hpow_1v : (1 + v) ^ ((p : ℝ) + 1 / 2) = (1 + v) ^ p * (1 + v) ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_add h1v_pos, Real.rpow_natCast]
  have hpow_b_inv : ‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2) ≤ 3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2) := by
    have h1 : ‖b‖⁻¹ ≤ 3 / (1 + v) := by
      rw [inv_le_comm₀ hb_pos (by positivity)]
      simpa [div_eq_mul_inv] using hb_ge
    have h2 : ‖b‖⁻¹ ^ p ≤ (3 / (1 + v)) ^ p := pow_le_pow_left₀ (inv_nonneg.mpr hb_pos.le) h1 p
    have h3 : ‖b‖ ^ (-(1 : ℝ) / 2) ≤ ((1 + v) / 3) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb_ge (by norm_num)
    have h4 : ((1 + v) / 3) ^ (-(1 : ℝ) / 2) ≤ 3 / (1 + v) ^ (1 / 2 : ℝ) := by
      rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
        Real.div_rpow h1v_pos.le (by norm_num), inv_div]
      have h312 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 := by
        rw [← Real.sqrt_eq_rpow]
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
        nlinarith [Real.sqrt_nonneg 3]
      exact div_le_div_of_nonneg_right h312 (Real.rpow_nonneg h1v_pos.le _)
    calc ‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)
        ≤ (3 / (1 + v)) ^ p * (3 / (1 + v) ^ (1 / 2 : ℝ)) :=
          mul_le_mul h2 (h3.trans h4) (Real.rpow_nonneg hb_pos.le _) (by positivity)
      _ = 3 ^ (p + 1) / ((1 + v) ^ p * (1 + v) ^ (1 / 2 : ℝ)) := by
          rw [div_pow, pow_succ]; ring
      _ = 3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2) := by rw [hpow_1v]
  -- **PART A: Head bound on `Ioc 0 t₀`**, split at `x_cut = min (xiStar / 2) (18 / ((4π/3) c ‖b‖))`
  let x_cut : ℝ := min (xiStar / 2) (18 / ((4 * π / 3) * c * ‖b‖))
  have hxcut_pos : 0 < x_cut := lt_min (by positivity) (by positivity)
  have hxcut_le : x_cut ≤ xiStar / 2 := min_le_left _ _
  have hxcut_ub : x_cut ≤ 18 / ((4 * π / 3) * c * ‖b‖) := min_le_right _ _
  have hhead_bd : ‖(-2 * (π : ℂ)) *
      ∫ t in Ioc 0 t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)‖ ≤
      (C_h1 + C_h2) * M / (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by
    let φ : ℝ → ℝ := fun x => c * x ^ 2 / 3
    let φ' : ℝ → ℝ := fun x => 2 * c * x / 3
    have hsub_head : ∫ t in Ioc 0 t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ) =
        ∫ x in (0 : ℝ)..(xiStar / 2),
          ((φ' x : ℝ) : ℂ) * ((g (φ x) : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ)) := by
      have him : φ '' Ioc 0 (xiStar / 2) = Ioc 0 t₀ := by
        ext t; simp only [mem_image, mem_Ioc]; constructor
        · rintro ⟨x, hx, rfl⟩
          dsimp [φ, t₀]
          have hpos : 0 < x := hx.1
          have hsq : x ^ 2 ≤ (xiStar / 2) ^ 2 := pow_le_pow_left₀ hpos.le hx.2 2
          exact ⟨by positivity, by gcongr⟩
        · intro ht
          have ht_pos : 0 < t := ht.1
          refine ⟨√(3 * t / c), ⟨Real.sqrt_pos.mpr (by positivity), ?_⟩, ?_⟩
          · rw [Real.sqrt_le_iff]
            refine ⟨by positivity, ?_⟩
            rw [div_le_iff₀ hc0]; dsimp [t₀] at ht; linarith [ht.2]
          · dsimp [φ]; rw [Real.sq_sqrt (by positivity)]; field_simp [hc0.ne']
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ xiStar / 2)]
      rw [← him, integral_image_eq_integral_abs_deriv_smul (f' := φ') measurableSet_Ioc
        (fun x _ => ((hasDerivAt_pow 2 x).const_mul c |>.div_const 3).congr_deriv (by ring) |>.hasDerivWithinAt)
        (fun x hx y hy hxy => by
          have hxy' : c * x ^ 2 / 3 = c * y ^ 2 / 3 := hxy
          have hsq : x ^ 2 = y ^ 2 := by nlinarith [hc0]
          have h1 : √(x ^ 2) = √(y ^ 2) := congrArg Real.sqrt hsq
          rwa [Real.sqrt_sq hx.1.le, Real.sqrt_sq hy.1.le] at h1)]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [abs_of_pos (by dsimp [φ']; have : 0 < x := hx.1; positivity), Complex.real_smul]
    rw [hsub_head, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    let integrandH : ℝ → ℂ := fun x =>
      ((φ' x : ℝ) : ℂ) * ((g (φ x) : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ))
    have hintH_cont : ContinuousOn integrandH (uIcc 0 (xiStar / 2)) := by
      rw [uIcc_of_le (by positivity)]
      dsimp [integrandH, φ, φ']
      refine (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.mul ?_
      exact (Complex.continuous_ofReal.comp_continuousOn
        (hg.cont.comp (by fun_prop : Continuous fun x : ℝ => c * x ^ 2 / 3).continuousOn
          fun x _ => mem_Ici.mpr (by positivity))).mul
        ((kernelKC_entire_t prob.w _).continuous.comp
          (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn
    have hsplit_x : ∫ x in (0 : ℝ)..(xiStar / 2), integrandH x =
        (∫ x in (0 : ℝ)..x_cut, integrandH x) + (∫ x in x_cut..(xiStar / 2), integrandH x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hintH_cont.mono (uIcc_subset_uIcc left_mem_uIcc
          (mem_uIcc.mpr (Or.inl ⟨hxcut_pos.le, hxcut_le⟩)))).intervalIntegrable)
        ((hintH_cont.mono (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hxcut_pos.le, hxcut_le⟩))
          right_mem_uIcc)).intervalIntegrable)).symm
    -- Bound on `[0, x_cut]`
    have hexp_c2 : c ^ 2 * Real.exp (-κ_pt * c) ≤ C_eh := by
      have h1 := heh_le c hc1
      rw [Real.rpow_two] at h1
      calc c ^ 2 * Real.exp (-κ_pt * c)
          ≤ (C_eh * Real.exp (κ_pt * c)) * Real.exp (-κ_pt * c) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = C_eh * (Real.exp (κ_pt * c) * Real.exp (-κ_pt * c)) := by ring
        _ = C_eh := by rw [← Real.exp_add, show κ_pt * c + -κ_pt * c = 0 by ring, Real.exp_zero, mul_one]
    have hxcut_sq : c * x_cut ^ 2 / 3 ≤ 75 / (c * (1 + v) ^ 2) := by
      have h1 : x_cut ≤ 15 / (c * (1 + v)) := by
        have hden_ge : 4 / 3 * c * (1 + v) ≤ (4 * π / 3) * c * ‖b‖ := by
          have : (4 * π / 3) * c * ((1 + v) / 3) ≤ (4 * π / 3) * c * ‖b‖ := by gcongr
          have : 4 / 3 * c * (1 + v) ≤ (4 * π / 3) * c * ((1 + v) / 3) := by
            have hcp : 0 < c * (1 + v) := by positivity
            nlinarith [Real.pi_gt_three]
          linarith
        have h2 : 18 / ((4 * π / 3) * c * ‖b‖) ≤ 18 / (4 / 3 * c * (1 + v)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
        have h3 : 18 / (4 / 3 * c * (1 + v)) = (27 / 2) / (c * (1 + v)) := by field_simp; ring
        have h4 : (27 / 2 : ℝ) / (c * (1 + v)) ≤ 15 / (c * (1 + v)) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        exact hxcut_ub.trans (h2.trans (h3.trans_le h4))
      have hsq : x_cut ^ 2 ≤ (15 / (c * (1 + v))) ^ 2 := pow_le_pow_left₀ hxcut_pos.le h1 2
      calc c * x_cut ^ 2 / 3 ≤ c * (15 / (c * (1 + v))) ^ 2 / 3 := by gcongr
        _ = 75 / (c * (1 + v) ^ 2) := by field_simp [hc0.ne', h1v_pos.ne']; ring
    have hseg1 : ‖∫ x in (0 : ℝ)..x_cut, integrandH x‖ ≤
        (2 * π * 75) ^ p * 75 * C_pt * C_eh * M / (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by
      have hpt1 : ∀ x ∈ Ioc (0 : ℝ) x_cut,
          ‖integrandH x‖ ≤ φ' x * ((2 * π * (75 / (c * (1 + v) ^ 2))) ^ p *
            (C_pt * Real.exp (-κ_pt * c) * M)) := by
        intro x hx
        have hx0 : 0 ≤ x := hx.1.le
        have hx_xi : x ≤ xiStar / 2 := hx.2.trans hxcut_le
        dsimp [integrandH]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by dsimp [φ']; positivity),
          Real.norm_eq_abs]
        have hK_bd : ‖kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ)‖ ≤
            (2 * π * (75 / (c * (1 + v) ^ 2))) ^ p * Real.exp (c * (2 * π / 3) * x) := by
          unfold kernelKC
          let z : ℂ := ((4 * π / 3 * c * x : ℝ) : ℂ) * (-Complex.I * b)
          have harg : 4 * (π : ℂ) ^ 2 * (-(c : ℂ) * b ^ 2 / 3) * ((φ x : ℝ) : ℂ) = z ^ 2 / 4 := by
            dsimp [z, φ]; push_cast
            linear_combination -16 / 9 * (π : ℂ) ^ 2 * (c : ℂ) ^ 2 * (x : ℂ) ^ 2 * b ^ 2 * Complex.I_sq / 4
          rw [harg, norm_mul, norm_pow,
            show 2 * (π : ℂ) * ((φ x : ℝ) : ℂ) = ((2 * π * φ x : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by dsimp [φ]; positivity)]
          have hz_re : z.re = c * (2 * π / 3) * x := by
            dsimp [z, b]; simp [Complex.mul_re]; ring
          have hsc := norm_besselSC_le_exp_re p (by rw [hz_re]; positivity)
          rw [hz_re] at hsc
          have hφ_le : φ x ≤ 75 / (c * (1 + v) ^ 2) := by
            have hx2 : x ^ 2 ≤ x_cut ^ 2 := pow_le_pow_left₀ hx0 hx.2 2
            exact (by dsimp [φ]; gcongr : φ x ≤ c * x_cut ^ 2 / 3).trans hxcut_sq
          have hpow_le' : (2 * π * φ x) ^ p ≤ (2 * π * (75 / (c * (1 + v) ^ 2))) ^ p :=
            pow_le_pow_left₀ (by dsimp [φ]; positivity) (by gcongr) p
          exact mul_le_mul hpow_le' hsc (norm_nonneg _) (by positivity)
        have hge := hpt_exp hc_pt' hg hx0 hx_xi
        calc φ' x * (|g (φ x)| * ‖kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ)‖)
            ≤ φ' x * (|g (φ x)| * ((2 * π * (75 / (c * (1 + v) ^ 2))) ^ p *
                Real.exp (c * (2 * π / 3) * x))) := by gcongr
          _ = φ' x * ((2 * π * (75 / (c * (1 + v) ^ 2))) ^ p *
                (|g (φ x)| * Real.exp (c * (2 * π / 3) * x))) := by ring
          _ ≤ φ' x * ((2 * π * (75 / (c * (1 + v) ^ 2))) ^ p *
                (C_pt * Real.exp (-κ_pt * c) * M)) := by gcongr
      have hint1 := intervalIntegral.norm_integral_le_of_norm_le hxcut_pos.le
        (Eventually.of_forall hpt1) ((by dsimp [φ']; fun_prop : Continuous fun x : ℝ =>
          φ' x * ((2 * π * (75 / (c * (1 + v) ^ 2))) ^ p *
            (C_pt * Real.exp (-κ_pt * c) * M))).intervalIntegrable (μ := volume) 0 x_cut)
      rw [intervalIntegral.integral_mul_const] at hint1
      have hφ_int : ∫ x in (0 : ℝ)..x_cut, φ' x = c * x_cut ^ 2 / 3 := by
        have hd : ∀ x ∈ uIcc (0 : ℝ) x_cut, HasDerivAt φ (φ' x) x := fun x _ => by
          dsimp [φ, φ']; exact ((hasDerivAt_pow 2 x).const_mul c |>.div_const 3).congr_deriv (by ring)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by dsimp [φ']; fun_prop : Continuous φ').intervalIntegrable (μ := volume) 0 x_cut)
        simpa [φ] using hftc
      rw [hφ_int] at hint1
      have hpow_le1 : (2 * π * (75 / (c * (1 + v) ^ 2))) ^ p ≤ (2 * π * 75) ^ p / (1 + v) ^ p := by
        rw [show 2 * π * (75 / (c * (1 + v) ^ 2)) = (2 * π * 75) / (c * (1 + v) ^ 2) by ring,
          div_pow]
        have hden_ge : (1 + v) ^ p ≤ (c * (1 + v) ^ 2) ^ p :=
          pow_le_pow_left₀ h1v_pos.le (by nlinarith [hc1, h1v_ge1]) p
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      have h1v2 : (1 + v) ^ (1 / 2 : ℝ) ≤ (1 + v) ^ 2 := by
        rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le h1v_ge1 (by norm_num)
      have hxcut_le' : c * x_cut ^ 2 / 3 ≤ 75 / (c * (1 + v) ^ (1 / 2 : ℝ)) :=
        hxcut_sq.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left h1v2 hc0.le))
      have hexp_le_c : Real.exp (-κ_pt * c) ≤ C_eh := by
        have : Real.exp (-κ_pt * c) ≤ c ^ 2 * Real.exp (-κ_pt * c) :=
          le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith [hc1])
        exact this.trans hexp_c2
      calc ‖∫ x in (0 : ℝ)..x_cut, integrandH x‖
          ≤ (c * x_cut ^ 2 / 3) * ((2 * π * (75 / (c * (1 + v) ^ 2))) ^ p *
              (C_pt * Real.exp (-κ_pt * c) * M)) := hint1
        _ ≤ (75 / (c * (1 + v) ^ (1 / 2 : ℝ))) * (((2 * π * 75) ^ p / (1 + v) ^ p) *
              (C_pt * C_eh * M)) := by gcongr
        _ = (2 * π * 75) ^ p * 75 * C_pt * C_eh * M /
              (c * ((1 + v) ^ p * (1 + v) ^ (1 / 2 : ℝ))) := by ring
        _ = (2 * π * 75) ^ p * 75 * C_pt * C_eh * M / (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by
            rw [hpow_1v]
    -- Bound on `[x_cut, xiStar / 2]`
    have hseg2 : ‖∫ x in x_cut..(xiStar / 2), integrandH x‖ ≤
        (10 + (p : ℝ) * π) * 3 ^ (p + 1) * (xiStar / 2) ^ (p + 1) * C_pt * C_eh * M /
          (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by
      have hpt2 : ∀ x ∈ Ioc x_cut (xiStar / 2),
          ‖integrandH x‖ ≤
            (10 + (p : ℝ) * π) * (xiStar / 2) ^ p * (3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) *
              (c * C_pt * Real.exp (-κ_pt * c) * M) := by
        intro x hx
        have hx_pos : 0 < x := lt_trans hxcut_pos hx.1
        have hx_le : x ≤ xiStar / 2 := hx.2
        have hxcut_eq : x_cut = 18 / ((4 * π / 3) * c * ‖b‖) := by
          have hlt : x_cut < xiStar / 2 := lt_of_lt_of_le hx.1 hx.2
          exact min_eq_right (le_of_not_ge fun hge => by
            dsimp [x_cut] at hlt; rw [min_eq_left hge] at hlt; exact lt_irrefl _ hlt)
        let z : ℂ := ((4 * π / 3 * c * x : ℝ) : ℂ) * (-Complex.I * b)
        have hz_re : z.re = c * (2 * π / 3) * x := by
          dsimp [z, b]; simp [Complex.mul_re]; ring
        have hz_norm : ‖z‖ = (4 * π / 3) * c * x * ‖b‖ := by
          dsimp [z]
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        have hz_ge16 : 16 ≤ ‖z‖ := by
          rw [hz_norm]
          have h1 : 18 ≤ (4 * π / 3) * c * x * ‖b‖ := by
            have := (div_le_iff₀ (by positivity : 0 < (4 * π / 3) * c * ‖b‖)).mp (hxcut_eq ▸ hx.1.le)
            linarith
          linarith
        have hK_eq := kernelKC_eq_besselIC_edge prob.w (v := v) hc0 hx_pos
        dsimp only at hK_eq
        have hstrip := besselIC_strip_decay p (w := z) (by rw [hz_re]; positivity) hz_ge16
        rw [hz_re, hz_norm] at hstrip
        have hK_bd : ‖kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ)‖ ≤
            (10 + (p : ℝ) * π) * x ^ p * (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)) *
              ((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2) * Real.exp (c * (2 * π / 3) * x) := by
          rw [show φ x = c * x ^ 2 / 3 from rfl, hK_eq, norm_mul, norm_pow, norm_div, norm_mul,
            Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
            div_eq_mul_inv, mul_pow]
          have hmul_rpow : ((4 * π / 3) * c * x * ‖b‖) ^ (-(1 : ℝ) / 2) =
              ((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2) * ‖b‖ ^ (-(1 : ℝ) / 2) :=
            Real.mul_rpow (by positivity) hb_pos.le
          rw [hmul_rpow] at hstrip
          calc x ^ p * ‖b‖⁻¹ ^ p * ‖besselIC p z‖
              ≤ x ^ p * ‖b‖⁻¹ ^ p *
                  ((10 + (p : ℝ) * π) * Real.exp (c * (2 * π / 3) * x) *
                    (((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2) * ‖b‖ ^ (-(1 : ℝ) / 2))) := by
                gcongr
            _ = _ := by ring
        have hcx_le : φ' x * ((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2) ≤ c := by
          dsimp [φ']
          have h1 : 4 * c * x ≤ (4 * π / 3) * c * x := by
            have : 3 < π := Real.pi_gt_three; nlinarith [mul_pos hc0 hx_pos]
          have h2 : ((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2) ≤ (4 * c * x) ^ (-(1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
          have h3 : (2 * c * x / 3) * (4 * c * x) ^ (-(1 : ℝ) / 2) = (1 / 3) * √(c * x) := by
            rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
              ← Real.sqrt_eq_rpow, show 4 * c * x = 4 * (c * x) by ring,
              Real.sqrt_mul (by norm_num), show √4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            have hs_ne : √(c * x) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            have hsq : √(c * x) * √(c * x) = c * x := Real.mul_self_sqrt (by positivity)
            field_simp [hs_ne]; linarith
          have h4 : √(c * x) ≤ c := by
            rw [Real.sqrt_le_iff]
            have hx1 : x ≤ 1 := hx_le.trans (by linarith [xiStar_lt_one])
            exact ⟨hc0.le, by nlinarith [hc1]⟩
          calc (2 * c * x / 3) * ((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2)
              ≤ (2 * c * x / 3) * (4 * c * x) ^ (-(1 : ℝ) / 2) := by gcongr
            _ = (1 / 3) * √(c * x) := h3
            _ ≤ c := by linarith [Real.sqrt_nonneg (c * x)]
        dsimp [integrandH]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by dsimp [φ']; positivity), Real.norm_eq_abs]
        have hge := hpt_exp hc_pt' hg hx_pos.le hx_le
        have hxp : x ^ p ≤ (xiStar / 2) ^ p := pow_le_pow_left₀ hx_pos.le hx_le p
        calc φ' x * (|g (φ x)| * ‖kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ)‖)
            ≤ φ' x * (|g (φ x)| * ((10 + (p : ℝ) * π) * x ^ p *
                (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)) *
                ((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2) * Real.exp (c * (2 * π / 3) * x))) := by gcongr
          _ = (10 + (p : ℝ) * π) * x ^ p * (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)) *
                (φ' x * ((4 * π / 3) * c * x) ^ (-(1 : ℝ) / 2)) *
                (|g (φ x)| * Real.exp (c * (2 * π / 3) * x)) := by ring
          _ ≤ (10 + (p : ℝ) * π) * (xiStar / 2) ^ p * (3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) *
                c * (C_pt * Real.exp (-κ_pt * c) * M) := by gcongr
          _ = (10 + (p : ℝ) * π) * (xiStar / 2) ^ p * (3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) *
                (c * C_pt * Real.exp (-κ_pt * c) * M) := by ring
      have hint2 := intervalIntegral.norm_integral_le_of_norm_le hxcut_le
        (Eventually.of_forall hpt2) (intervalIntegrable_const (μ := volume))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint2
      have hlen : xiStar / 2 - x_cut ≤ xiStar / 2 := by linarith
      have hc_exp : c * Real.exp (-κ_pt * c) ≤ C_eh / c := by
        rw [le_div_iff₀ hc0]
        calc c * Real.exp (-κ_pt * c) * c = c ^ 2 * Real.exp (-κ_pt * c) := by ring
          _ ≤ C_eh := hexp_c2
      calc ‖∫ x in x_cut..(xiStar / 2), integrandH x‖
          ≤ (xiStar / 2 - x_cut) * ((10 + (p : ℝ) * π) * (xiStar / 2) ^ p *
              (3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) *
              (c * C_pt * Real.exp (-κ_pt * c) * M)) := hint2
        _ ≤ (xiStar / 2) * ((10 + (p : ℝ) * π) * (xiStar / 2) ^ p *
              (3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) *
              (c * C_pt * Real.exp (-κ_pt * c) * M)) := by gcongr
        _ = (10 + (p : ℝ) * π) * 3 ^ (p + 1) * (xiStar / 2) ^ (p + 1) * C_pt *
              (c * Real.exp (-κ_pt * c)) * M / (1 + v) ^ ((p : ℝ) + 1 / 2) := by
            rw [pow_succ']; ring
        _ ≤ (10 + (p : ℝ) * π) * 3 ^ (p + 1) * (xiStar / 2) ^ (p + 1) * C_pt *
              (C_eh / c) * M / (1 + v) ^ ((p : ℝ) + 1 / 2) := by gcongr
        _ = (10 + (p : ℝ) * π) * 3 ^ (p + 1) * (xiStar / 2) ^ (p + 1) * C_pt * C_eh * M /
              (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by ring
    rw [hsplit_x]
    calc 2 * π * ‖(∫ x in (0 : ℝ)..x_cut, integrandH x) + (∫ x in x_cut..(xiStar / 2), integrandH x)‖
        ≤ 2 * π * (‖∫ x in (0 : ℝ)..x_cut, integrandH x‖ + ‖∫ x in x_cut..(xiStar / 2), integrandH x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ 2 * π * ((2 * π * 75) ^ p * 75 * C_pt * C_eh * M / (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) +
            (10 + (p : ℝ) * π) * 3 ^ (p + 1) * (xiStar / 2) ^ (p + 1) * C_pt * C_eh * M /
              (c * (1 + v) ^ ((p : ℝ) + 1 / 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add hseg1 hseg2) (by positivity)
      _ = (C_h1 + C_h2) * M / (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by dsimp [C_h1, C_h2]; ring
  -- **PART B: Tail bound on `Ioi (xiStar / 2)`**
  let φ : ℝ → ℝ := fun x => c * x ^ 2 / 3
  let φ' : ℝ → ℝ := fun x => 2 * c * x / 3
  have him_tail : φ '' Ioi (xiStar / 2) = Ioi t₀ := by
    ext t; simp only [mem_image, mem_Ioi]; constructor
    · rintro ⟨x, hx, rfl⟩
      dsimp [φ, t₀]
      have : (xiStar / 2) ^ 2 < x ^ 2 := pow_lt_pow_left₀ hx (by positivity) two_ne_zero
      gcongr
    · intro ht
      have ht_pos : 0 < t := lt_trans ht₀_pos ht
      refine ⟨√(3 * t / c), ?_, ?_⟩
      · rw [Real.lt_sqrt (by positivity), lt_div_iff₀ hc0]; dsimp [t₀] at ht; linarith
      · dsimp [φ]; rw [Real.sq_sqrt (by positivity)]; field_simp [hc0.ne']
  have hderiv_tail : ∀ x ∈ Ioi (xiStar / 2), HasDerivWithinAt φ (φ' x) (Ioi (xiStar / 2)) x :=
    fun x _ => ((hasDerivAt_pow 2 x).const_mul c |>.div_const 3).congr_deriv (by ring) |>.hasDerivWithinAt
  have hinj_tail : Set.InjOn φ (Ioi (xiStar / 2)) := fun x hx y hy hxy => by
    have hxy' : c * x ^ 2 / 3 = c * y ^ 2 / 3 := hxy
    have hsq : x ^ 2 = y ^ 2 := by nlinarith [hc0]
    have h1 : √(x ^ 2) = √(y ^ 2) := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (lt_trans (by positivity) hx).le,
      Real.sqrt_sq (lt_trans (by positivity) hy).le] at h1
  have hsub_tail : (-2 * (π : ℂ)) *
        (∫ t in Ioi t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) =
      ∫ x in Ioi (xiStar / 2),
        (-2 * (π : ℂ)) * (g (φ x) : ℂ) *
          kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ) * ((φ' x : ℝ) : ℂ) := by
    have hcov : ∫ t in Ioi t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ) =
        ∫ x in Ioi (xiStar / 2),
          ((φ' x : ℝ) : ℂ) * ((g (φ x) : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ)) := by
      rw [← him_tail, integral_image_eq_integral_abs_deriv_smul (f' := φ') measurableSet_Ioi
        hderiv_tail hinj_tail]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [abs_of_pos (by dsimp [φ']; have : 0 < x := lt_trans (by positivity) hx; positivity),
        Complex.real_smul]
    rw [hcov, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  -- Integrability of the leading integrand on `Ioi (xiStar / 2)`
  have hV_int_x : IntegrableOn (fun x : ℝ => |g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x)
      (Ioi (xiStar / 2)) := by
    have h1 := (hg.int_cardy.mono_set (Ioi_subset_Ioi ht₀_pos.le))
    rw [← him_tail, integrableOn_image_iff_integrableOn_abs_deriv_smul (f' := φ') measurableSet_Ioi
      hderiv_tail hinj_tail] at h1
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only [Function.comp_apply]
    rw [smul_eq_mul, abs_of_pos (by dsimp [φ']; have : 0 < x := lt_trans (by positivity) hx; positivity),
      mul_comm]
  have hV_int_le_M : ∫ x in Ioi (xiStar / 2), |g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x ≤ M := by
    have hcov : ∫ t in Ioi t₀, |g t| * prob.cardyV (c / 12) t =
        ∫ x in Ioi (xiStar / 2), |g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x := by
      rw [← him_tail, integral_image_eq_integral_abs_deriv_smul (f' := φ') measurableSet_Ioi
        hderiv_tail hinj_tail]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [smul_eq_mul, abs_of_pos (by dsimp [φ']; have : 0 < x := lt_trans (by positivity) hx; positivity),
        mul_comm]
    rw [← hcov]
    refine setIntegral_mono_set hg.int_cardy ?_ (Ioi_subset_Ioi ht₀_pos.le).eventuallySubset
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
      mul_nonneg (abs_nonneg _) (prob.cardyV_nonneg ha_le (mem_Ioi.mp ht).le))
  -- Norm of `edgeLeadingPref`
  have hpref_norm : ‖edgeLeadingPref prob.w v‖ ≤ √2 * π * 3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2) := by
    unfold edgeLeadingPref
    have h1 : ‖b ^ (1 / 2 : ℂ)‖ = ‖b‖ ^ (1 / 2 : ℝ) := by
      rw [Complex.cpow_def_of_ne_zero hb_ne, Complex.norm_exp]
      have hre : (Complex.log b * (1 / 2 : ℂ)).re = Real.log ‖b‖ * (1 / 2 : ℝ) := by
        rw [Complex.mul_re, Complex.log_re]; norm_num
      rw [hre, ← Real.rpow_def_of_pos hb_pos]
    have hexp_I : ‖Complex.exp (Complex.I * (π : ℂ) / 4)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, norm_div, norm_neg, norm_mul, norm_mul, hexp_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg Real.pi_pos.le, h1, norm_pow, norm_div, Complex.norm_I,
      norm_mul, Complex.norm_ofNat]
    have h2 : (1 / (2 * ‖b‖)) ^ p ≤ ‖b‖⁻¹ ^ p := by
      refine pow_le_pow_left₀ (by positivity) ?_ p
      rw [div_eq_mul_inv, one_mul, mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hb_pos.le) (by norm_num)
    calc √2 * π / ‖b‖ ^ (1 / 2 : ℝ) * (1 / (2 * ‖b‖)) ^ p
        ≤ √2 * π * (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)) := by
          rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hb_pos.le]
          have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ √2 * π / ‖b‖ ^ (1 / 2 : ℝ) by positivity)
          linarith [show √2 * π / ‖b‖ ^ (1 / 2 : ℝ) * ‖b‖⁻¹ ^ p =
            √2 * π * (‖b‖⁻¹ ^ p * (‖b‖ ^ (1 / 2 : ℝ))⁻¹) by ring]
      _ ≤ √2 * π * (3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) := by gcongr
      _ = √2 * π * 3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2) := by ring
  -- Pointwise kernel difference on `x > xiStar / 2`
  let tailIntegrand : ℝ → ℂ := fun x =>
    (-2 * (π : ℂ)) * (g (φ x) : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ) * ((φ' x : ℝ) : ℂ)
  let leadIntegrand : ℝ → ℂ := fun x =>
    edgeLeadingPref prob.w v *
      (((g (φ x) * prob.cardyV (c / 12) (φ x) / nullAmp prob x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) * ((φ' x : ℝ) : ℂ))
  have htail_diff_pt : ∀ x ∈ Ioi (xiStar / 2),
      ‖tailIntegrand x - leadIntegrand x‖ ≤
        ((C_t1 + C_t2) / (c * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
          (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) := by
    intro x hx
    have hx_ge : xiStar / 2 ≤ x := (mem_Ioi.mp hx).le
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_ge
    let z : ℂ := ((4 * π / 3 * c * x : ℝ) : ℂ) * (-Complex.I * b)
    have hz_re : z.re = c * (2 * π / 3) * x := by
      dsimp [z, b]; simp [Complex.mul_re]; ring
    have hz_norm : ‖z‖ = (4 * π / 3) * c * x * ‖b‖ := by
      dsimp [z]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hz_re_ge2 : 2 ≤ z.re := by
      rw [hz_re]
      have h1 : 36 ≤ c * (2 * π / 3 * (xiStar / 2)) := (div_le_iff₀ (by positivity)).mp hc_warg
      have h2 : c * (2 * π / 3 * (xiStar / 2)) ≤ c * (2 * π / 3) * x := by
        have : c * (2 * π / 3 * (xiStar / 2)) = c * (2 * π / 3) * (xiStar / 2) := by ring
        rw [this]; gcongr
      linarith
    have hz_norm_ge18 : 18 ≤ ‖z‖ := by
      have h1 : 36 ≤ c * (2 * π / 3 * (xiStar / 2)) := (div_le_iff₀ (by positivity)).mp hc_warg
      have h2 : z.re ≤ ‖z‖ := Complex.re_le_norm z
      rw [hz_re] at h2
      have h3 : c * (2 * π / 3 * (xiStar / 2)) ≤ c * (2 * π / 3) * x := by
        have : c * (2 * π / 3 * (xiStar / 2)) = c * (2 * π / 3) * (xiStar / 2) := by ring
        rw [this]; gcongr
      linarith
    -- Rewrite `tailIntegrand x - leadIntegrand x` into Bessel error + Cardy error
    have hK_eq := kernelKC_eq_besselIC_edge prob.w (v := v) hc0 hx_pos
    have h1t_eq := besselOneTerm_edge_eq (w := prob.w) hc0 hx_pos hv
    dsimp only at hK_eq h1t_eq
    have hq_ge : q₀ ≤ nullAmp prob x := (hq_bds hx_ge).1
    have hq_pos : 0 < nullAmp prob x := lt_of_lt_of_le hq0_pos hq_ge
    have hV_err := hV_lead hcm hx_ge
    have hCV_half : CV / c ≤ 1 / 2 := by rw [div_le_iff₀ hc0]; linarith
    have hlead_pos := cardyLeading_pos prob hc0 hx_pos
    have hV_lo : (1 / 2) * cardyLeading prob c x ≤ prob.cardyV (c / 12) (φ x) := by
      have h1 := (abs_le.mp (hV_err.trans hCV_half)).1
      exact (le_div_iff₀ hlead_pos).mp (by linarith)
    have hAs_le_V : (2 * x) ^ p * besselAs (c * (2 * π * x / 3)) ≤ (2 / q₀) * prob.cardyV (c / 12) (φ x) := by
      have hAs_nn : 0 ≤ (2 * x) ^ p * besselAs (c * (2 * π * x / 3)) :=
        mul_nonneg (by positivity) (besselAs_pos (by positivity)).le
      have h1 : (q₀ / 2) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) ≤ prob.cardyV (c / 12) (φ x) := by
        calc (q₀ / 2) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3)))
            = (1 / 2) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3)) * q₀) := by ring
          _ ≤ (1 / 2) * cardyLeading prob c x := by unfold cardyLeading; gcongr
          _ ≤ prob.cardyV (c / 12) (φ x) := hV_lo
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / q₀ by positivity)
      have h3 : (2 / q₀) * ((q₀ / 2) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3)))) =
          (2 * x) ^ p * besselAs (c * (2 * π * x / 3)) := by field_simp [hq0_pos.ne']
      linarith
    -- Split `tailIntegrand x - leadIntegrand x = T1 + T2`
    let T1 : ℂ := (-2 * (π : ℂ)) * (g (φ x) : ℂ) * (Complex.I * (x : ℂ) / b) ^ p *
      (besselIC p z - besselOneTerm z) * ((φ' x : ℝ) : ℂ)
    let T2 : ℂ := edgeLeadingPref prob.w v * (g (φ x) : ℂ) *
      ((((2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
        prob.cardyV (c / 12) (φ x) / nullAmp prob x : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ)) * ((φ' x : ℝ) : ℂ)
    have hdecomp : tailIntegrand x - leadIntegrand x = T1 + T2 := by
      dsimp [tailIntegrand, leadIntegrand, T1, T2]
      rw [show φ x = c * x ^ 2 / 3 from rfl, hK_eq]
      have h1 : -2 * (π : ℂ) * (g (c * x ^ 2 / 3) : ℂ) *
            ((Complex.I * (x : ℂ) / b) ^ p * besselIC p z) * (φ' x : ℂ) =
          -2 * (π : ℂ) * (g (c * x ^ 2 / 3) : ℂ) * (Complex.I * (x : ℂ) / b) ^ p *
            (besselIC p z - besselOneTerm z) * (φ' x : ℂ) +
          ((-2 * (π : ℂ)) * (Complex.I * (x : ℂ) / b) ^ p * besselOneTerm z) *
            (g (c * x ^ 2 / 3) : ℂ) * (φ' x : ℂ) := by ring
      rw [h1, h1t_eq]
      push_cast; ring
    -- Bound `‖T1‖`
    have hT1_bd : ‖T1‖ ≤ (C_t1 / (c * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
        (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) := by
      have hB := hB_lead hz_re_ge2 hz_norm_ge18
      rw [hz_re, hz_norm] at hB
      have hAs_eq : besselAs (c * (2 * π * x / 3)) =
          Real.exp (c * (2 * π / 3) * x) / (√(4 * π ^ 2 / 3) * (c * x) ^ (1 / 2 : ℝ)) := by
        unfold besselAs
        rw [show 2 * π * (c * (2 * π * x / 3)) = (4 * π ^ 2 / 3) * (c * x) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (c * x)]
        congr 1; congr 1; ring
      have hexp_eq : Real.exp (c * (2 * π / 3) * x) =
          √(4 * π ^ 2 / 3) * (c * x) ^ (1 / 2 : ℝ) * besselAs (c * (2 * π * x / 3)) := by
        rw [hAs_eq]
        have hne : √(4 * π ^ 2 / 3) * (c * x) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      have hterm1 : x ^ p * ‖b‖⁻¹ ^ p *
            (Real.exp (c * (2 * π / 3) * x) * ((4 * π / 3) * c * x * ‖b‖) ^ (-(3 : ℝ) / 2)) ≤
          (3 ^ (p + 2) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (3 / 2 : ℝ)) / (xiStar / 2)) /
            (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) := by
        rw [Real.mul_rpow (by positivity) hb_pos.le,
          show (4 * π / 3) * c * x = (4 * π / 3) * (c * x) by ring,
          Real.mul_rpow (by positivity : 0 ≤ 4 * π / 3) (by positivity : 0 ≤ c * x), hexp_eq]
        have hcx_rpow : (c * x) ^ (1 / 2 : ℝ) * (c * x) ^ (-(3 : ℝ) / 2) = (c * x)⁻¹ := by
          rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + -(3 : ℝ) / 2 = -1 by norm_num,
            Real.rpow_neg_one]
        have h2p : x ^ p ≤ (2 * x) ^ p := pow_le_pow_left₀ hx_pos.le (by linarith) p
        have hb32 : ‖b‖⁻¹ ^ p * ‖b‖ ^ (-(3 : ℝ) / 2) ≤ 3 ^ (p + 2) / (1 + v) ^ ((p : ℝ) + 1 / 2) := by
          have hb_32_12 : ‖b‖ ^ (-(3 : ℝ) / 2) ≤ 3 * ‖b‖ ^ (-(1 : ℝ) / 2) := by
            have h1 : ‖b‖ ^ (-(3 : ℝ) / 2) = ‖b‖ ^ (-(1 : ℝ) / 2) * ‖b‖⁻¹ := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hb_pos]; congr 1; norm_num
            rw [h1]
            have hinv3 : ‖b‖⁻¹ ≤ 3 := by
              rw [inv_le_comm₀ hb_pos (by norm_num)]
              have : (1 / 3 : ℝ) ≤ (1 + v) / 3 := by linarith
              linarith
            nlinarith [Real.rpow_nonneg hb_pos.le (-(1 : ℝ) / 2)]
          calc ‖b‖⁻¹ ^ p * ‖b‖ ^ (-(3 : ℝ) / 2)
              ≤ ‖b‖⁻¹ ^ p * (3 * ‖b‖ ^ (-(1 : ℝ) / 2)) := by gcongr
            _ = 3 * (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)) := by ring
            _ ≤ 3 * (3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) := by gcongr
            _ = 3 ^ (p + 2) / (1 + v) ^ ((p : ℝ) + 1 / 2) := by rw [pow_succ]; ring
        have hinv_x : (c * x)⁻¹ ≤ (c * (xiStar / 2))⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hx_ge hc0.le)
        have h43 : (4 * π / 3) ^ (-(3 : ℝ) / 2) = ((4 * π / 3) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [show (-(3 : ℝ) / 2) = -(3 / 2 : ℝ) by ring, Real.rpow_neg (by positivity)]
        rw [h43]
        calc x ^ p * ‖b‖⁻¹ ^ p *
              (√(4 * π ^ 2 / 3) * (c * x) ^ (1 / 2 : ℝ) * besselAs (c * (2 * π * x / 3)) *
                (((4 * π / 3) ^ (3 / 2 : ℝ))⁻¹ * (c * x) ^ (-(3 : ℝ) / 2) * ‖b‖ ^ (-(3 : ℝ) / 2)))
            = (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(3 : ℝ) / 2)) *
                (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (3 / 2 : ℝ)) *
                ((c * x) ^ (1 / 2 : ℝ) * (c * x) ^ (-(3 : ℝ) / 2)) *
                (x ^ p * besselAs (c * (2 * π * x / 3))) := by ring
          _ = (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(3 : ℝ) / 2)) *
                (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (3 / 2 : ℝ)) * (c * x)⁻¹ *
                (x ^ p * besselAs (c * (2 * π * x / 3))) := by rw [hcx_rpow]
          _ ≤ (3 ^ (p + 2) / (1 + v) ^ ((p : ℝ) + 1 / 2)) *
                (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (3 / 2 : ℝ)) * (c * (xiStar / 2))⁻¹ *
                ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) := by
              gcongr
              · exact mul_nonneg (by positivity) (besselAs_pos (by positivity)).le
              · exact (besselAs_pos (by positivity)).le
          _ = (3 ^ (p + 2) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (3 / 2 : ℝ)) / (xiStar / 2)) /
                (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) := by
              rw [mul_inv]; ring
      have hterm2 : x ^ p * ‖b‖⁻¹ ^ p * ((4 * π / 3) * c * x * ‖b‖) ^ (-(1 : ℝ) / 2) ≤
          (3 ^ (p + 1) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) * C_et) /
            (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) := by
        rw [Real.mul_rpow (by positivity) hb_pos.le,
          show (4 * π / 3) * c * x = (4 * π / 3) * (c * x) by ring,
          Real.mul_rpow (by positivity : 0 ≤ 4 * π / 3) (by positivity : 0 ≤ c * x)]
        have h1_eq : (1 : ℝ) = Real.exp (-(c * (2 * π / 3) * x)) *
            (√(4 * π ^ 2 / 3) * (c * x) ^ (1 / 2 : ℝ) * besselAs (c * (2 * π * x / 3))) := by
          rw [← hexp_eq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hcx_1 : (c * x) ^ (1 / 2 : ℝ) * (c * x) ^ (-(1 : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + -(1 : ℝ) / 2 = 0 by norm_num,
            Real.rpow_zero]
        have hexp_c : Real.exp (-(c * (2 * π / 3) * x)) ≤ C_et / c := by
          have h1 := het_le c hc1
          rw [Real.rpow_one] at h1
          have h2 : c * κ_tail ≤ c * (2 * π / 3) * x := by
            dsimp [κ_tail]
            have : c * (2 * π / 3 * (xiStar / 2)) = c * (2 * π / 3) * (xiStar / 2) := by ring
            rw [this]; gcongr
          rw [le_div_iff₀ hc0]
          calc Real.exp (-(c * (2 * π / 3) * x)) * c
              ≤ Real.exp (-(κ_tail * c)) * (C_et * Real.exp (κ_tail * c)) :=
                mul_le_mul (Real.exp_le_exp.mpr (by linarith)) h1 hc0.le (Real.exp_pos _).le
            _ = C_et * (Real.exp (-(κ_tail * c)) * Real.exp (κ_tail * c)) := by ring
            _ = C_et := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        have h2p : x ^ p ≤ (2 * x) ^ p := pow_le_pow_left₀ hx_pos.le (by linarith) p
        have h43 : (4 * π / 3) ^ (-(1 : ℝ) / 2) = ((4 * π / 3) ^ (1 / 2 : ℝ))⁻¹ := by
          rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity)]
        rw [h43]
        calc x ^ p * ‖b‖⁻¹ ^ p * (((4 * π / 3) ^ (1 / 2 : ℝ))⁻¹ * (c * x) ^ (-(1 : ℝ) / 2) * ‖b‖ ^ (-(1 : ℝ) / 2))
            = 1 * (x ^ p * ‖b‖⁻¹ ^ p * (((4 * π / 3) ^ (1 / 2 : ℝ))⁻¹ * (c * x) ^ (-(1 : ℝ) / 2) * ‖b‖ ^ (-(1 : ℝ) / 2))) :=
              (one_mul _).symm
          _ = (Real.exp (-(c * (2 * π / 3) * x)) *
                (√(4 * π ^ 2 / 3) * (c * x) ^ (1 / 2 : ℝ) * besselAs (c * (2 * π * x / 3)))) *
                (x ^ p * ‖b‖⁻¹ ^ p * (((4 * π / 3) ^ (1 / 2 : ℝ))⁻¹ * (c * x) ^ (-(1 : ℝ) / 2) * ‖b‖ ^ (-(1 : ℝ) / 2))) := by
              rw [← h1_eq]
          _ = (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)) *
                (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) *
                Real.exp (-(c * (2 * π / 3) * x)) *
                ((c * x) ^ (1 / 2 : ℝ) * (c * x) ^ (-(1 : ℝ) / 2)) *
                (x ^ p * besselAs (c * (2 * π * x / 3))) := by ring
          _ = (‖b‖⁻¹ ^ p * ‖b‖ ^ (-(1 : ℝ) / 2)) *
                (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) *
                Real.exp (-(c * (2 * π / 3) * x)) *
                (x ^ p * besselAs (c * (2 * π * x / 3))) := by rw [hcx_1, mul_one]
          _ ≤ (3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) *
                (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) * (C_et / c) *
                ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) := by
              gcongr
              · exact mul_nonneg (by positivity) (besselAs_pos (by positivity)).le
              · exact (besselAs_pos (by positivity)).le
          _ = _ := by ring
      dsimp [T1]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
        Real.norm_of_nonneg (by dsimp [φ']; positivity),
        norm_pow, norm_div, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hx_pos.le, div_eq_mul_inv, mul_pow]
      calc 2 * π * |g (φ x)| * (x ^ p * ‖b‖⁻¹ ^ p) * ‖besselIC p z - besselOneTerm z‖ * φ' x
          ≤ 2 * π * |g (φ x)| * (x ^ p * ‖b‖⁻¹ ^ p) *
              (CB * (Real.exp (c * (2 * π / 3) * x) * ((4 * π / 3) * c * x * ‖b‖) ^ (-(3 : ℝ) / 2) +
                ((4 * π / 3) * c * x * ‖b‖) ^ (-(1 : ℝ) / 2))) * φ' x := by gcongr
        _ = 2 * π * CB * |g (φ x)| * φ' x *
              (x ^ p * ‖b‖⁻¹ ^ p * (Real.exp (c * (2 * π / 3) * x) * ((4 * π / 3) * c * x * ‖b‖) ^ (-(3 : ℝ) / 2)) +
               x ^ p * ‖b‖⁻¹ ^ p * ((4 * π / 3) * c * x * ‖b‖) ^ (-(1 : ℝ) / 2)) := by ring
        _ ≤ 2 * π * CB * |g (φ x)| * φ' x *
              ((3 ^ (p + 2) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (3 / 2 : ℝ)) / (xiStar / 2)) /
                  (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) +
               (3 ^ (p + 1) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) * C_et) /
                  (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3)))) := by
              gcongr
        _ = (2 * π * CB * 3 ^ (p + 2) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (3 / 2 : ℝ)) / (xiStar / 2) +
              2 * π * CB * 3 ^ (p + 1) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) * C_et) /
                (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) *
              (|g (φ x)| * ((2 * x) ^ p * besselAs (c * (2 * π * x / 3))) * φ' x) := by ring
        _ ≤ (2 * π * CB * 3 ^ (p + 2) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (3 / 2 : ℝ)) / (xiStar / 2) +
              2 * π * CB * 3 ^ (p + 1) * (√(4 * π ^ 2 / 3) / (4 * π / 3) ^ (1 / 2 : ℝ)) * C_et) /
                (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) *
              (|g (φ x)| * ((2 / q₀) * prob.cardyV (c / 12) (φ x)) * φ' x) := by gcongr
        _ = (C_t1 / (c * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
              (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) := by dsimp [C_t1]; ring
    -- Bound `‖T2‖`
    have hT2_bd : ‖T2‖ ≤ (C_t2 / (c * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
        (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) := by
      dsimp [T2]
      have hexp1 : ‖Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hexp1, mul_one, Complex.norm_real,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_of_nonneg (by dsimp [φ']; positivity)]
      have hcardy_diff : |(2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
            prob.cardyV (c / 12) (φ x) / nullAmp prob x| ≤
          (2 * CV / (c * q₀)) * prob.cardyV (c / 12) (φ x) := by
        have hdiff_eq : (2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
              prob.cardyV (c / 12) (φ x) / nullAmp prob x =
            -(cardyLeading prob c x / nullAmp prob x) *
              (prob.cardyV (c / 12) (φ x) / cardyLeading prob c x - 1) := by
          have h1 : (2 * x) ^ p * besselAs (c * (2 * π * x / 3)) =
              cardyLeading prob c x / nullAmp prob x := by
            unfold cardyLeading; dsimp [p]; field_simp [hq_pos.ne']
          rw [h1]
          field_simp [hq_pos.ne', hlead_pos.ne']
          ring
        rw [hdiff_eq, abs_mul, abs_neg, abs_of_pos (div_pos hlead_pos hq_pos)]
        have hlead_le : cardyLeading prob c x ≤ 2 * prob.cardyV (c / 12) (φ x) := by linarith
        have hV_nn : 0 ≤ prob.cardyV (c / 12) (φ x) := prob.cardyV_nonneg ha_le (by dsimp [φ]; positivity)
        calc cardyLeading prob c x / nullAmp prob x *
              |prob.cardyV (c / 12) (φ x) / cardyLeading prob c x - 1|
            ≤ (2 * prob.cardyV (c / 12) (φ x)) / q₀ * (CV / c) := by
              refine mul_le_mul (div_le_div₀ (by positivity) hlead_le hq0_pos hq_ge) hV_err
                (abs_nonneg _) (by positivity)
          _ = (2 * CV / (c * q₀)) * prob.cardyV (c / 12) (φ x) := by ring
      calc ‖edgeLeadingPref prob.w v‖ * |g (φ x)| *
            |(2 * x) ^ p * besselAs (c * (2 * π * x / 3)) -
              prob.cardyV (c / 12) (φ x) / nullAmp prob x| * φ' x
          ≤ (√2 * π * 3 ^ (p + 1) / (1 + v) ^ ((p : ℝ) + 1 / 2)) * |g (φ x)| *
              ((2 * CV / (c * q₀)) * prob.cardyV (c / 12) (φ x)) * φ' x := by gcongr
        _ = (C_t2 / (c * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
              (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) := by dsimp [C_t2]; ring
    rw [hdecomp]
    calc ‖T1 + T2‖ ≤ ‖T1‖ + ‖T2‖ := norm_add_le _ _
      _ ≤ (C_t1 / (c * (1 + v) ^ ((p : ℝ) + 1 / 2))) * (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) +
          (C_t2 / (c * (1 + v) ^ ((p : ℝ) + 1 / 2))) * (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) :=
            add_le_add hT1_bd hT2_bd
      _ = ((C_t1 + C_t2) / (c * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
            (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) := by ring
  -- Integrate the tail difference on `Ioi (xiStar / 2)`
  have htail_int : IntegrableOn tailIntegrand (Ioi (xiStar / 2)) := by
    have h1 := hint_full.mono_set (Ioi_subset_Ioi ht₀_pos.le)
    rw [← him_tail, integrableOn_image_iff_integrableOn_abs_deriv_smul (f' := φ') measurableSet_Ioi
      hderiv_tail hinj_tail] at h1
    have h1' : IntegrableOn (fun x => (-2 * (π : ℂ)) * (|φ' x| • ((g (φ x) : ℂ) *
        kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) ((φ x : ℝ) : ℂ)))) (Ioi (xiStar / 2)) :=
      h1.const_mul (-2 * (π : ℂ))
    refine h1'.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only [tailIntegrand]
    rw [abs_of_pos (by dsimp [φ']; have : 0 < x := lt_trans (by positivity) hx; positivity),
      Complex.real_smul]
    ring
  have hlead_int : IntegrableOn leadIntegrand (Ioi (xiStar / 2)) := by
    refine (hV_int_x.const_mul (‖edgeLeadingPref prob.w v‖ / q₀)).mono' ?_
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
    · have hcont_V : Continuous (prob.cardyV (c / 12)) := by
        have heq : prob.cardyV (c / 12) = fun t : ℝ => (cardyVC prob (c / 12) (t : ℂ)).re := by
          ext t; rw [cardyVC_ofReal, Complex.ofReal_re]
        rw [heq]
        exact Complex.continuous_re.comp ((cardyVC_entire prob (c / 12)).continuous.comp Complex.continuous_ofReal)
      have hcont_q : ContinuousOn (nullAmp prob) (Ioi (xiStar / 2)) := by
        have : nullAmp prob = fun x => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * prob.μ l * x)) :=
          funext (nullAmp_eq_prod prob)
        rw [this]; fun_prop
      have hq_ne : ∀ x ∈ Ioi (xiStar / 2), nullAmp prob x ≠ 0 := fun x hx =>
        (lt_of_lt_of_le hq0_pos (hq_bds (mem_Ioi.mp hx).le).1).ne'
      have hcont_r : ContinuousOn (fun x => g (φ x) * prob.cardyV (c / 12) (φ x) / nullAmp prob x)
          (Ioi (xiStar / 2)) :=
        ((hg.cont.comp (by dsimp [φ]; fun_prop : Continuous φ).continuousOn
            fun x _ => mem_Ici.mpr (by dsimp [φ]; positivity)).mul
          (hcont_V.comp (by dsimp [φ]; fun_prop : Continuous φ)).continuousOn).div hcont_q hq_ne
      dsimp [leadIntegrand]
      exact (continuousOn_const.mul
        (((Complex.continuous_ofReal.comp_continuousOn hcont_r).mul
          (by fun_prop : Continuous fun x : ℝ => Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ))).continuousOn).mul
          (Complex.continuous_ofReal.comp (by dsimp [φ']; fun_prop)).continuousOn)).aestronglyMeasurable
        measurableSet_Ioi
    · dsimp [leadIntegrand]
      have hexp1 : ‖Complex.exp (-Complex.I * ((4 * π / 3 * c * v * x : ℝ) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      have hq_ge : q₀ ≤ nullAmp prob x := (hq_bds (mem_Ioi.mp hx).le).1
      have hq_pos : 0 < nullAmp prob x := lt_of_lt_of_le hq0_pos hq_ge
      have hV_nn : 0 ≤ prob.cardyV (c / 12) (φ x) := prob.cardyV_nonneg ha_le (by dsimp [φ]; positivity)
      have hφ'_nn : 0 ≤ φ' x := by dsimp [φ']; have : 0 < x := lt_trans (by positivity) hx; positivity
      rw [norm_mul, norm_mul, norm_mul, hexp1, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hV_nn, abs_of_pos hq_pos,
        Real.norm_of_nonneg hφ'_nn]
      calc ‖edgeLeadingPref prob.w v‖ * (|g (φ x)| * prob.cardyV (c / 12) (φ x) / nullAmp prob x * φ' x)
          ≤ ‖edgeLeadingPref prob.w v‖ * (|g (φ x)| * prob.cardyV (c / 12) (φ x) / q₀ * φ' x) := by gcongr
        _ = ‖edgeLeadingPref prob.w v‖ / q₀ * (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) := by ring
  have htail_bd : ‖(-2 * (π : ℂ)) *
        (∫ t in Ioi t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) -
      edgeLeadingIntegral prob c g v‖ ≤
      (C_t1 + C_t2) * M / (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by
    rw [hsub_tail]
    have hlead_eq : edgeLeadingIntegral prob c g v = ∫ x in Ioi (xiStar / 2), leadIntegrand x := by
      unfold edgeLeadingIntegral; rw [← MeasureTheory.integral_const_mul]
    rw [hlead_eq, ← integral_sub htail_int hlead_int]
    calc ‖∫ x in Ioi (xiStar / 2), (tailIntegrand x - leadIntegrand x)‖
        ≤ ∫ x in Ioi (xiStar / 2), ‖tailIntegrand x - leadIntegrand x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (xiStar / 2),
            ((C_t1 + C_t2) / (c * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
              (|g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x) :=
          setIntegral_mono_on (htail_int.sub hlead_int).norm
            (hV_int_x.const_mul _) measurableSet_Ioi htail_diff_pt
      _ = ((C_t1 + C_t2) / (c * (1 + v) ^ ((p : ℝ) + 1 / 2))) *
            ∫ x in Ioi (xiStar / 2), |g (φ x)| * prob.cardyV (c / 12) (φ x) * φ' x :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ ((C_t1 + C_t2) / (c * (1 + v) ^ ((p : ℝ) + 1 / 2))) * M := by gcongr
      _ = (C_t1 + C_t2) * M / (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by ring
  -- Combine head and tail
  rw [hsplit_H, add_sub_assoc]
  calc ‖(-2 * (π : ℂ)) * (∫ t in Ioc 0 t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) +
          ((-2 * (π : ℂ)) * (∫ t in Ioi t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) -
            edgeLeadingIntegral prob c g v)‖
      ≤ ‖(-2 * (π : ℂ)) * (∫ t in Ioc 0 t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ))‖ +
        ‖(-2 * (π : ℂ)) * (∫ t in Ioi t₀, (g t : ℂ) * kernelKC prob.w (-(c : ℂ) * b ^ 2 / 3) (t : ℂ)) -
          edgeLeadingIntegral prob c g v‖ := norm_add_le _ _
    _ ≤ (C_h1 + C_h2) * M / (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) +
        (C_t1 + C_t2) * M / (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) := add_le_add hhead_bd htail_bd
    _ = C_tot * M / (c * (1 + v) ^ ((p : ℝ) + 1 / 2)) := by dsimp [C_tot]; ring

end

end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_cardyV_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_cardyV_leading

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_strip_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_strip_bounds

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_edge_hankel_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.generalWeight_edge_hankel_leading
