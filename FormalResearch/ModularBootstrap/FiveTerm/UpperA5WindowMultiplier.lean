module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysComb
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartD2
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma

/-! The relative Cardy and Jacobian multiplier of the physical window is `O(1/c)` in `C^1`
(`cts:upper-vac`, `ctu:upper-transfer`). -/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMultiplier

open UpperDesign OuterStrip UpperA5WindowCardy UpperA5WindowPhysComb
open FormalResearch.ModularBootstrap.Upper.Ramped

/-- Value and derivative of `windowPhysicalMultiplierOf D` are `O(1/c)` on `[ξ_* - rs, ξ_* + 1]`
over `D : UpperDatum` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem window_multiplier_boundsOf (D : UpperDatum) :
    ∃ ρ K c₀ : ℝ, 0 < ρ ∧ 0 < K ∧ 1 ≤ c₀ ∧ ∀ rs : ℝ, 0 < rs → rs ≤ ρ → ∀ (P : CutoffParams) (c : ℝ),
      c₀ ≤ c → 0 < delta P c → delta P c < 1 / 4 →
      ∀ x ∈ Icc (xiStar - rs) (xiStar + 1),
        DifferentiableAt ℝ (windowPhysicalMultiplierOf D P c) x ∧
        |windowPhysicalMultiplierOf D P c x| ≤ K / c ∧
        |deriv (windowPhysicalMultiplierOf D P c) x| ≤ K / c ∧
        DifferentiableAt ℝ (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c)) (langerTau x) ∧
        DifferentiableAt ℝ langerTau x ∧
        1 + c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c)) (langerTau x) ≠ 0 := by
  obtain ⟨τ0, M, hτ0, hM, hψ⟩ := UpperE7.psiDeltaOf_d2 D.toOuterTipDatum
  obtain ⟨ρ, hρ, hρξ, hnear⟩ := UpperE7.langerTau_near_tip (half_pos hτ0)
  have hξ := xiStar_pos
  have hlo : 0 < xiStar - ρ := by linarith only [hρξ]
  obtain ⟨Cc, c₁, hCc, hc₁, hcar⟩ := window_cardy_c1Of D (a := xiStar - ρ) (b := xiStar + 1) hlo
    (by linarith only [hρ])
  have hcd : ContDiffOn ℝ 2 langerTau (Ioi 0) := contDiffOn_langerTau 2
  have hd1 : ContDiffOn ℝ 1 (deriv langerTau) (Ioi 0) := hcd.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hsub : Icc (xiStar - ρ) (xiStar + 1) ⊆ Ioi 0 := fun y hy => lt_of_lt_of_le hlo hy.1
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := xiStar - ρ) (b := xiStar + 1)).exists_bound_of_continuousOn
    (hd1.continuousOn.mono hsub)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (xiStar - ρ) ⟨le_rfl, by linarith only [hρ]⟩)
  refine ⟨ρ, 4 * (Cc + M) + 8 * M * B + 8 * Cc + 8, max c₁ (2 * (Cc + M + 1)), hρ, by positivity,
    (le_max_left _ _).trans' hc₁, ?_⟩
  intro rs hrs hrsρ P c hc hδ0 hδ1 x hx
  have hc1 : c₁ ≤ c := (le_max_left _ _).trans hc
  have hc2 : 2 * (Cc + M + 1) ≤ c := (le_max_right _ _).trans hc
  have hcpos : 0 < c := by linarith only [hc2, hCc.le, hM.le]
  have hxlo : xiStar - ρ ≤ x := by linarith only [hx.1, hrsρ]
  have hx0 : 0 < x := lt_of_lt_of_le hlo hxlo
  have hxI : x ∈ Icc (xiStar - ρ) (xiStar + 1) := ⟨hxlo, hx.2⟩
  have hτlow : -(τ0 / 4) < langerTau x := by
    by_cases hge : xiStar ≤ x
    · have := UpperE1.langerTau_ge_lin hge
      linarith only [this, hτ0, hge]
    · have := (hnear x (by rw [abs_le]; constructor <;> linarith only [hx.1, hrsρ, hge])).1
      rw [abs_lt] at this
      linarith only [this.1]
  have hψd := hψ (delta P c) hδ0 hδ1 (langerTau x) hτlow
  obtain ⟨hψ0, hψ1, hψb1, hψb2⟩ := hψd
  have hτd : HasDerivAt langerTau (deriv langerTau x) x :=
    (hcd.differentiableOn (by norm_num) x hx0).differentiableAt (Ioi_mem_nhds hx0) |>.hasDerivAt
  have hτb : |deriv langerTau x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x hxI
  have hCr := hcar c hc1 x hxI
  obtain ⟨hCrd, hCrb⟩ := hCr
  have hCr1 : |windowCardyRelativeOf D c x| ≤ Cc / c := by
    have := abs_nonneg (deriv (windowCardyRelativeOf D c) x)
    linarith only [hCrb, this]
  have hCr2 : |deriv (windowCardyRelativeOf D c) x| ≤ Cc / c := by
    have := abs_nonneg (windowCardyRelativeOf D c x)
    linarith only [hCrb, this]
  have hinv : c⁻¹ = 1 / c := one_div c |>.symm
  -- smallness
  have hMc : M / c ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hcpos (by norm_num)]; nlinarith only [hc2, hCc, hM]
  have hCc' : Cc / c ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hcpos (by norm_num)]; nlinarith only [hc2, hCc, hM]
  let q : ℝ → ℝ := fun y => 1 + c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c)) (langerTau y)
  have hqd : HasDerivAt q (c⁻¹ * (deriv (deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c))) (langerTau x) *
      deriv langerTau x)) x := by
    have h1 := hψ1.hasDerivAt.comp x hτd
    exact (h1.const_mul c⁻¹).const_add 1
  have hq0 : |c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c)) (langerTau x)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hcpos), hinv]
    calc 1 / c * |deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c)) (langerTau x)| ≤ 1 / c * M :=
          mul_le_mul_of_nonneg_left hψb1 (by positivity)
      _ = M / c := by ring
      _ ≤ 1 / 2 := hMc
  have hqlo : 1 / 2 ≤ q x := by
    have := neg_abs_le (c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c)) (langerTau x))
    simp only [q]; linarith only [this, hq0]
  have hqhi : q x ≤ 3 / 2 := by
    have := le_abs_self (c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c)) (langerTau x))
    simp only [q]; linarith only [this, hq0]
  have hqpos : 0 < q x := by linarith only [hqlo]
  have hnd : HasDerivAt (fun y => 1 + windowCardyRelativeOf D c y) (deriv (windowCardyRelativeOf D c) x) x :=
    hCrd.hasDerivAt.const_add 1
  have hHd := (hnd.div hqd hqpos.ne').sub_const 1
  have hHd' : HasDerivAt (windowPhysicalMultiplierOf D P c)
      ((deriv (windowCardyRelativeOf D c) x * q x -
        (1 + windowCardyRelativeOf D c x) * (c⁻¹ * (deriv (deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c))) (langerTau x) *
          deriv langerTau x))) / q x ^ 2) x := by
    unfold windowPhysicalMultiplierOf
    exact hHd
  refine ⟨hHd'.differentiableAt, ?_, ?_, hψ0, hτd.differentiableAt, hqpos.ne'⟩
  · -- value
    have hform : windowPhysicalMultiplierOf D P c x =
        (windowCardyRelativeOf D c x - c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c)) (langerTau x)) / q x := by
      unfold windowPhysicalMultiplierOf
      change (1 + windowCardyRelativeOf D c x) / q x - 1 = _
      rw [div_sub_one hqpos.ne']
      congr 1
      simp only [q]; ring
    rw [hform, abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
    have h1 := abs_sub (windowCardyRelativeOf D c x)
      (c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c)) (langerTau x))
    have h2 : |c⁻¹ * deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c)) (langerTau x)| ≤ M / c := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hcpos), hinv]
      calc 1 / c * |deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c)) (langerTau x)| ≤ 1 / c * M :=
            mul_le_mul_of_nonneg_left hψb1 (by positivity)
        _ = M / c := by ring
    have hK : (Cc + M) / c ≤ (4 * (Cc + M) + 8 * M * B + 8 * Cc + 8) / c * q x := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hcpos.le
      have hK0 : 0 ≤ 4 * (Cc + M) + 8 * M * B + 8 * Cc + 8 := by
        nlinarith only [mul_nonneg hM.le hB0, hCc, hM]
      nlinarith only [mul_nonneg (sub_nonneg.2 hqlo) hK0, hCc, hM, mul_nonneg hM.le hB0]
    calc _ ≤ Cc / c + M / c := h1.trans (add_le_add hCr1 h2)
      _ = (Cc + M) / c := by ring
      _ ≤ _ := hK
  · rw [hHd'.deriv]
    set num := deriv (windowCardyRelativeOf D c) x * q x -
      (1 + windowCardyRelativeOf D c x) * (c⁻¹ * (deriv (deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c))) (langerTau x) *
        deriv langerTau x)) with hnum
    have hq2 : 1 / 4 ≤ q x ^ 2 := by nlinarith only [hqlo]
    have hqq : |c⁻¹ * (deriv (deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c))) (langerTau x) * deriv langerTau x)| ≤
        M * B / c := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hcpos), hinv]
      calc 1 / c * (|deriv (deriv (UpperE0.psiDeltaOf D.toOuterTipDatum (delta P c))) (langerTau x)| * |deriv langerTau x|)
          ≤ 1 / c * (M * B) := mul_le_mul_of_nonneg_left
            (mul_le_mul hψb2 hτb (abs_nonneg _) hM.le) (by positivity)
        _ = M * B / c := by ring
    have h1c : |1 + windowCardyRelativeOf D c x| ≤ 3 / 2 := by
      have := abs_add_le (1 : ℝ) (windowCardyRelativeOf D c x)
      rw [abs_one] at this
      linarith only [this, hCr1, hCc']
    have hnb : |num| ≤ (Cc / c) * (3 / 2) + (3 / 2) * (M * B / c) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hqpos]
        exact mul_le_mul hCr2 hqhi hqpos.le (by positivity)
      · rw [abs_mul]
        exact mul_le_mul h1c hqq (abs_nonneg _) (by norm_num)
    rw [abs_div, abs_of_nonneg (sq_nonneg (q x)), div_le_iff₀ (by positivity)]
    have : (Cc / c) * (3 / 2) + (3 / 2) * (M * B / c) ≤
        (4 * (Cc + M) + 8 * M * B + 8 * Cc + 8) / c * q x ^ 2 := by
      have e1 : (Cc / c) * (3 / 2) + (3 / 2) * (M * B / c) = (3 / 2 * (Cc + M * B)) / c := by ring
      have e2 : (4 * (Cc + M) + 8 * M * B + 8 * Cc + 8) / c * q x ^ 2 =
          ((4 * (Cc + M) + 8 * M * B + 8 * Cc + 8) * q x ^ 2) / c := by ring
      rw [e1, e2]
      apply div_le_div_of_nonneg_right _ hcpos.le
      nlinarith only [hq2, hCc, hM, hB0, mul_nonneg hM.le hB0]
    exact hnb.trans this

/-- Value and derivative of `windowPhysicalMultiplier` are `O(1/c)` on `[ξ_* - rs, ξ_* + 1]`
(Virasoro specialization, re-derived from `window_multiplier_boundsOf virasoroUpperDatum`). -/
theorem window_multiplier_bounds :
    ∃ ρ K c₀ : ℝ, 0 < ρ ∧ 0 < K ∧ 1 ≤ c₀ ∧ ∀ rs : ℝ, 0 < rs → rs ≤ ρ → ∀ (P : CutoffParams) (c : ℝ),
      c₀ ≤ c → 0 < delta P c → delta P c < 1 / 4 →
      ∀ x ∈ Icc (xiStar - rs) (xiStar + 1),
        DifferentiableAt ℝ (windowPhysicalMultiplier P c) x ∧
        |windowPhysicalMultiplier P c x| ≤ K / c ∧ |deriv (windowPhysicalMultiplier P c) x| ≤ K / c ∧
        DifferentiableAt ℝ (psiDelta (delta P c)) (langerTau x) ∧ DifferentiableAt ℝ langerTau x ∧
        1 + c⁻¹ * deriv (psiDelta (delta P c)) (langerTau x) ≠ 0 := by
  obtain ⟨ρ, K, c₀, hρ, hK, hc₀, hOf⟩ := window_multiplier_boundsOf virasoroUpperDatum
  obtain ⟨rτ, hrτ, hψeq⟩ := UpperE0.psiDeltaOf_virasoro_eq_near
  obtain ⟨ρn, hρn, hρnξ, hnear⟩ := UpperE7.langerTau_near_tip hrτ
  have hψ_gt : ∀ (δ τ : ℝ), -rτ < τ → UpperE0.psiDeltaOf virasoroOuterTipDatum δ τ = psiDelta δ τ := by
    intro δ τ hτ
    rcases lt_or_ge τ 0 with hlt | hge
    · exact hψeq δ τ (abs_lt.mpr ⟨hτ, hlt.trans hrτ⟩)
    · rcases eq_or_lt_of_le hge with rfl | hpos
      · exact hψeq δ 0 (by simpa using hrτ)
      · unfold UpperE0.psiDeltaOf psiDelta
        simp only [hpos, ↓reduceIte]
        rfl
  refine ⟨min ρ (ρn / 2), K, c₀, lt_min hρ (half_pos hρn), hK, hc₀,
    fun rs hrs hrsr P c hc hδ0 hδ1 x hx => ?_⟩
  have h1 := hOf rs hrs (hrsr.trans (min_le_left _ _)) P c hc hδ0 hδ1 x hx
  have hxρn : xiStar - ρn < x := by
    have : rs ≤ ρn / 2 := hrsr.trans (min_le_right _ _)
    linarith only [hx.1, this, hρn]
  have hτ_gt : ∀ y : ℝ, xiStar - ρn < y → -rτ < langerTau y := fun y hy => by
    by_cases hge : xiStar ≤ y
    · have := UpperE1.langerTau_ge_lin hge
      linarith only [this, hrτ, hge]
    · have hlt := (hnear y (by rw [abs_le]; constructor <;> linarith only [hy, hge])).1
      rw [abs_lt] at hlt
      linarith only [hlt.1, hrτ]
  have hψev : ∀ y : ℝ, xiStar - ρn < y →
      UpperE0.psiDeltaOf virasoroOuterTipDatum (delta P c) =ᶠ[𝓝 (langerTau y)] psiDelta (delta P c) :=
    fun y hy => Filter.eventually_of_mem (Ioi_mem_nhds (hτ_gt y hy)) (fun τ hτ => hψ_gt (delta P c) τ hτ)
  have hmult_eq : windowPhysicalMultiplierOf virasoroUpperDatum P c =ᶠ[𝓝 x]
      windowPhysicalMultiplier P c := by
    filter_upwards [Ioi_mem_nhds hxρn] with y hy
    unfold windowPhysicalMultiplierOf windowPhysicalMultiplier
    rw [virasoroUpperDatum_toOuterTipDatum, windowCardyRelativeOf_virasoro, (hψev y hy).deriv_eq]
  obtain ⟨hd, hv, hdv, hψd, hτd, hden⟩ := h1
  rw [virasoroUpperDatum_toOuterTipDatum] at hψd hden
  have hψevx := hψev x hxρn
  refine ⟨hd.congr_of_eventuallyEq hmult_eq.symm, ?_, ?_,
    hψd.congr_of_eventuallyEq hψevx.symm, hτd, ?_⟩
  · rwa [hmult_eq.eq_of_nhds] at hv
  · rwa [hmult_eq.deriv_eq] at hdv
  · rwa [hψevx.deriv_eq] at hden

/-- Lipschitz variation of `H + Esm` on an interval, from derivative bounds. -/
theorem window_variation_of_deriv {lo hi ℓ : ℝ} {H Esm : ℝ → ℝ}
    (hH : ∀ x ∈ Icc lo hi, DifferentiableAt ℝ H x)
    (hE : ∀ x ∈ Icc lo hi, DifferentiableAt ℝ Esm x)
    (hb : ∀ x ∈ Icc lo hi, |deriv H x| + |deriv Esm x| ≤ ℓ) {x x₀ : ℝ}
    (hx : x ∈ Icc lo hi) (hx₀ : x₀ ∈ Icc lo hi) :
    |H x + Esm x - (H x₀ + Esm x₀)| ≤ ℓ * |x - x₀| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun y => H y + Esm y) (C := ℓ)
    (fun y hy => (hH y hy).add (hE y hy))
    (fun y hy => by
      rw [Real.norm_eq_abs, deriv_fun_add (hH y hy) (hE y hy)]
      exact (abs_add_le _ _).trans (hb y hy))
    (convex_Icc lo hi) hx₀ hx
  simpa only [Real.norm_eq_abs] using h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMultiplier.window_multiplier_boundsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_multiplier_boundsOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMultiplier.window_multiplier_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_multiplier_bounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMultiplier.window_variation_of_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_variation_of_deriv

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowMultiplier
