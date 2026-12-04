module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartK4Reg

/-!
# The smooth endpoint subtractions in E7

The chart-kernel and dipole terms left by the logarithmic comparison in
`ctu:tip-kernel` (1) and (2) are of order `1/c` in `C¹` near the tip.
The physical shifted chart has bounded derivative on the same window.
-/

@[expose] public section

open Set
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap
  FormalResearch.Special

/-- The two smooth kernel terms subtracted from the continuum defect of
`ctu:tip-kernel` (1), with the coefficients in `tauChartCont`. -/
noncomputable def tauChartSubtractions (P : UpperParams) (c x : ℝ) : ℝ :=
  3 / 2 * chartKer P.toCutoffParams c x xiStar +
    |airyZero 1| * lam c / kappaComb * deriv (chartKer P.toCutoffParams c x) xiStar

private theorem chartKer_deriv_y_eq (P : CutoffParams) (c x y : ℝ) :
    deriv (chartKer P c x) y = deriv (fun z => chartKer P c z x) y := by
  congr 1
  funext t
  simp only [chartKer, k3_dslope_comm _ t x]

/-- The smooth endpoint terms in `ctu:tip-kernel` (1) are `O(1/c)` in
`C¹`. For any prescribed radius bound `r > 0`, this gives a common smaller
window. It also supplies joint kernel regularity and a uniform derivative
bound for composition with the physical shifted chart. -/
theorem tauChart_subtractions_reg {r : ℝ} (hr : 0 < r) :
    ∃ w C : ℝ, 0 < w ∧ w ≤ r ∧ w < xiStar ∧ 0 ≤ C ∧
      ∀ P : UpperParams, ∃ c₁ : ℝ, 1 ≤ c₁ ∧ ∀ c : ℝ, c₁ ≤ c →
        ContDiffOn ℝ 3 (fun p : ℝ × ℝ => chartKer P.toCutoffParams c p.1 p.2)
          (Ioo (xiStar - 2 * w) (xiStar + 2 * w) ×ˢ Ioo (xiStar - 2 * w) (xiStar + 2 * w)) ∧
        ContDiffOn ℝ 1 (tauHat P.toCutoffParams c) (Ioo (xiStar - 2 * w) (xiStar + 2 * w)) ∧
        ContDiffOn ℝ 1 (tauChartSubtractions P c) (Ioo (xiStar - 2 * w) (xiStar + 2 * w)) ∧
        ∀ x ∈ Icc (xiStar - w) (xiStar + w),
          |deriv (tauHat P.toCutoffParams c) x| ≤ C ∧
          |tauChartSubtractions P c x| + |deriv (tauChartSubtractions P c) x| ≤ C / c := by
  obtain ⟨ρ, hρ, cK, hcK, Cg, hCg, hK⟩ := k3_chartKer_bounds_full
  obtain ⟨m, hm, Mτ, Mψ, hMτ, hMψ, hτ, _, hτb, hψ, hψb⟩ := k3m_tip_window
  obtain ⟨σ, T, MH, hσ, hσle, _, hσxi, _, _, hT, hτT, hMH⟩ :=
    k4_window (min r (min ρ m)) (lt_min hr (lt_min hρ hm))
  have hσr : σ ≤ r := hσle.trans (min_le_left _ _)
  have hσρ : σ ≤ ρ := hσle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσm : σ ≤ m := hσle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨cL, _, hL⟩ := lam_le_of_large (ε := 1) one_pos
  let B := |airyZero 1| / kappaComb
  let C := max (Mτ + Mψ) (2 * ((3 / 2 + B) * Cg))
  have hκ := kappaComb_pos
  have hB : 0 ≤ B := div_nonneg (abs_nonneg _) hκ.le
  refine ⟨σ / 2, C, by positivity, by linarith only [hσ, hσr], by linarith only [hσ, hσxi],
    (add_nonneg hMτ hMψ).trans (le_max_left _ _), ?_⟩
  intro P
  let Q := P.toCutoffParams
  obtain ⟨cD, hcD, hD⟩ := chartKer_C3_k4 P hσxi hT hτT hMH
  refine ⟨max (max cK cD) (max cL ((16 * P.Kδ) ^ 2 + 1)), ?_, ?_⟩
  · exact hcK.trans ((le_max_left _ _).trans (le_max_left _ _))
  intro c hc
  simp only [max_le_iff] at hc
  obtain ⟨⟨hc1, hc2⟩, hc3, hc4⟩ := hc
  have hc0 : 0 < c := by linarith only [hcD, hc2]
  have hδ0 := delta_pos Q (by linarith only [hcD, hc2] : 1 < c)
  have hδ1 := delta_lt_quarter Q hc4
  let U := Ioo (xiStar - σ) (xiStar + σ)
  have hU : IsOpen U := isOpen_Ioo
  have hξ : xiStar ∈ U := ⟨by linarith only [hσ], by linarith only [hσ]⟩
  have hUm : U ⊆ Ioo (xiStar - m) (xiStar + m) := by
    intro x hx
    exact ⟨by linarith only [hx.1, hσm], by linarith only [hx.2, hσm]⟩
  have hs : (2 : ℝ) * (σ / 2) = σ := by ring
  rw [hs]
  have hker := hD c hc2
  have htau : ContDiffOn ℝ 4 (tauHat Q c) U :=
    (hτ.mono hUm).add (contDiffOn_const.mul ((hψ _ hδ0 hδ1).mono hUm))
  let g : ℝ → ℝ → ℝ := chartKer Q c
  have hg1 : ContDiffOn ℝ 3 (fun x => g x xiStar) U :=
    hker.comp (contDiffOn_id.prodMk contDiffOn_const) (fun x hx => ⟨hx, hξ⟩)
  have hg2 : ContDiffOn ℝ 2 (fun x => deriv (fun s => g s x) xiStar) U := by
    have hFd : ContDiffOn ℝ 2
        (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => g q.1 q.2) p (1, 0)) (U ×ˢ U) :=
      (hker.fderiv_of_isOpen (hU.prod hU) (m := 2) (by norm_num)).clm_apply contDiffOn_const
    refine (hFd.comp ((contDiffOn_const (c := xiStar)).prodMk contDiffOn_id)
      (fun x hx => ⟨hξ, hx⟩)).congr fun x hx => ?_
    exact (fderiv_pair_eq_deriv ((hker.differentiableOn (by norm_num)).differentiableAt
      ((hU.prod hU).mem_nhds ⟨hξ, hx⟩))).symm
  have hg2' : ContDiffOn ℝ 2 (fun x => deriv (g x) xiStar) U :=
    hg2.congr fun x _ => chartKer_deriv_y_eq Q c x xiStar
  refine ⟨hker, htau.of_le (by norm_num), ?_, ?_⟩
  · exact (contDiffOn_const.mul (hg1.of_le (by norm_num))).add
      (contDiffOn_const.mul (hg2'.of_le (by norm_num)))
  · intro x hx
    have hxU : x ∈ U := ⟨by linarith only [hx.1, hσ], by linarith only [hx.2, hσ]⟩
    have hxm := hUm hxU
    have hβ : 0 ≤ |airyZero 1| * lam c / kappaComb := by
      exact div_nonneg (mul_nonneg (abs_nonneg _) (lam_pos7 hc0).le) hκ.le
    have hβB : |airyZero 1| * lam c / kappaComb ≤ B :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (hL c hc3)) hκ.le
    have hdτ := ((hτ.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hxm)).hasDerivAt
    have hdψ := (((hψ _ hδ0 hδ1).differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hxm)).hasDerivAt
    have hdHat : HasDerivAt (tauHat Q c)
        (deriv langerTau x + c⁻¹ * deriv (fun s => psiDelta (delta Q c) (langerTau s)) x) x :=
      hdτ.add (hdψ.const_mul _)
    constructor
    · rw [hdHat.deriv]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hc0.le)]
      have hcinv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hcK.trans hc1)
      calc
        _ ≤ Mτ + Mψ :=
          add_le_add (hτb x hxm).1 (mul_le_of_le_one_left (abs_nonneg _) hcinv |>.trans
            (hψb _ hδ0 hδ1 x hxm).1)
        _ ≤ C := le_max_left _ _
    · have hxρ : x ∈ Icc (xiStar - ρ) (xiStar + ρ) :=
        ⟨by linarith only [hxU.1, hσρ], by linarith only [hxU.2, hσρ]⟩
      have hξρ : xiStar ∈ Icc (xiStar - ρ) (xiStar + ρ) :=
        ⟨by linarith only [hρ], by linarith only [hρ]⟩
      obtain ⟨hval, hdy, _, hdx, _, _⟩ := hK P c hc1 hδ0 hδ1 x hxρ xiStar hξρ
      have hmix := (hK P c hc1 hδ0 hδ1 xiStar hξρ x hxρ).2.2.2.2.1
      have hderiv_eq : (fun t => deriv (g t) xiStar) = fun t => deriv (fun s => g s t) xiStar :=
        funext (fun t => chartKer_deriv_y_eq Q c t xiStar)
      rw [← hderiv_eq] at hmix
      have hg1d := ((hg1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hxU)).hasDerivAt
      have hg2d := ((hg2'.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hxU)).hasDerivAt
      have hdSub : HasDerivAt (tauChartSubtractions P c)
          (3 / 2 * deriv (fun t => g t xiStar) x +
            (|airyZero 1| * lam c / kappaComb) * deriv (fun t => deriv (g t) xiStar) x) x :=
        (hg1d.const_mul _).add (hg2d.const_mul _)
      rw [hdSub.deriv, tauChartSubtractions]
      have hb (a b : ℝ) (ha : |a| ≤ Cg / c) (hb : |b| ≤ Cg / c) :
          |3 / 2 * a + (|airyZero 1| * lam c / kappaComb) * b| ≤ (3 / 2 + B) * (Cg / c) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), abs_of_nonneg hβ, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
          (mul_le_mul hβB hb (abs_nonneg _) hB)
      calc
        _ ≤ (3 / 2 + B) * (Cg / c) + (3 / 2 + B) * (Cg / c) :=
          add_le_add (hb _ _ hval hdy) (hb _ _ hdx hmix)
        _ = (2 * ((3 / 2 + B) * Cg)) / c := by ring
        _ ≤ C / c := div_le_div_of_nonneg_right (le_max_right _ _) hc0.le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChart_subtractions_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChart_subtractions_reg

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The two smooth kernel terms subtracted from the continuum defect of
`ctu:tip-kernel` (1), with the coefficients in `tauChartCont`. -/
noncomputable def tauChartSubtractionsOf (D : OuterTipDatum) (P : UpperParams) (c x : ℝ) : ℝ :=
  3 / 2 * chartKerOf D P.toCutoffParams c x xiStar +
    |airyZero 1| * lam c / kappaComb * deriv (chartKerOf D P.toCutoffParams c x) xiStar


private theorem chartKer_deriv_y_eqOf (D : OuterTipDatum) (P : CutoffParams) (c x y : ℝ) :
    deriv (chartKerOf D P c x) y = deriv (fun z => chartKerOf D P c z x) y := by
  congr 1
  funext t
  simp only [chartKerOf, k3_dslope_comm _ t x]


/-- The smooth endpoint terms in `ctu:tip-kernel` (1) are `O(1/c)` in
`C¹`. For any prescribed radius bound `r > 0`, this gives a common smaller
window. It also supplies joint kernel regularity and a uniform derivative
bound for composition with the physical shifted chart. -/
theorem tauChart_subtractions_regOf (D : OuterTipDatum) {r : ℝ} (hr : 0 < r) :
    ∃ w C : ℝ, 0 < w ∧ w ≤ r ∧ w < xiStar ∧ 0 ≤ C ∧
      ∀ P : UpperParams, ∃ c₁ : ℝ, 1 ≤ c₁ ∧ ∀ c : ℝ, c₁ ≤ c →
        ContDiffOn ℝ 3 (fun p : ℝ × ℝ => chartKerOf D P.toCutoffParams c p.1 p.2)
          (Ioo (xiStar - 2 * w) (xiStar + 2 * w) ×ˢ Ioo (xiStar - 2 * w) (xiStar + 2 * w)) ∧
        ContDiffOn ℝ 1 (tauHatOf D P.toCutoffParams c) (Ioo (xiStar - 2 * w) (xiStar + 2 * w)) ∧
        ContDiffOn ℝ 1 (tauChartSubtractionsOf D P c) (Ioo (xiStar - 2 * w) (xiStar + 2 * w)) ∧
        ∀ x ∈ Icc (xiStar - w) (xiStar + w),
          |deriv (tauHatOf D P.toCutoffParams c) x| ≤ C ∧
          |tauChartSubtractionsOf D P c x| + |deriv (tauChartSubtractionsOf D P c) x| ≤ C / c := by
  obtain ⟨ρ, hρ, cK, hcK, Cg, hCg, hK⟩ := k3_chartKer_bounds_fullOf D
  obtain ⟨m, hm, Mτ, Mψ, hMτ, hMψ, hτ, _, hτb, hψ, hψb⟩ := k3m_tip_windowOf D
  obtain ⟨σ, T, MH, hσ, hσle, _, hσxi, _, _, hT, hτT, hMH⟩ :=
    k4_windowOf D (min r (min ρ m)) (lt_min hr (lt_min hρ hm))
  have hσr : σ ≤ r := hσle.trans (min_le_left _ _)
  have hσρ : σ ≤ ρ := hσle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσm : σ ≤ m := hσle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨cL, _, hL⟩ := lam_le_of_large (ε := 1) one_pos
  let B := |airyZero 1| / kappaComb
  let C := max (Mτ + Mψ) (2 * ((3 / 2 + B) * Cg))
  have hκ := kappaComb_pos
  have hB : 0 ≤ B := div_nonneg (abs_nonneg _) hκ.le
  refine ⟨σ / 2, C, by positivity, by linarith only [hσ, hσr], by linarith only [hσ, hσxi],
    (add_nonneg hMτ hMψ).trans (le_max_left _ _), ?_⟩
  intro P
  let Q := P.toCutoffParams
  obtain ⟨cD, hcD, hD⟩ := chartKer_C3_k4Of D P hσxi hT hτT hMH
  refine ⟨max (max cK cD) (max cL ((16 * P.Kδ) ^ 2 + 1)), ?_, ?_⟩
  · exact hcK.trans ((le_max_left _ _).trans (le_max_left _ _))
  intro c hc
  simp only [max_le_iff] at hc
  obtain ⟨⟨hc1, hc2⟩, hc3, hc4⟩ := hc
  have hc0 : 0 < c := by linarith only [hcD, hc2]
  have hδ0 := delta_pos Q (by linarith only [hcD, hc2] : 1 < c)
  have hδ1 := delta_lt_quarter Q hc4
  let U := Ioo (xiStar - σ) (xiStar + σ)
  have hU : IsOpen U := isOpen_Ioo
  have hξ : xiStar ∈ U := ⟨by linarith only [hσ], by linarith only [hσ]⟩
  have hUm : U ⊆ Ioo (xiStar - m) (xiStar + m) := by
    intro x hx
    exact ⟨by linarith only [hx.1, hσm], by linarith only [hx.2, hσm]⟩
  have hs : (2 : ℝ) * (σ / 2) = σ := by ring
  rw [hs]
  have hker := hD c hc2
  have htau : ContDiffOn ℝ 4 (tauHatOf D Q c) U :=
    (hτ.mono hUm).add (contDiffOn_const.mul ((hψ _ hδ0 hδ1).mono hUm))
  let g : ℝ → ℝ → ℝ := chartKerOf D Q c
  have hg1 : ContDiffOn ℝ 3 (fun x => g x xiStar) U :=
    hker.comp (contDiffOn_id.prodMk contDiffOn_const) (fun x hx => ⟨hx, hξ⟩)
  have hg2 : ContDiffOn ℝ 2 (fun x => deriv (fun s => g s x) xiStar) U := by
    have hFd : ContDiffOn ℝ 2
        (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => g q.1 q.2) p (1, 0)) (U ×ˢ U) :=
      (hker.fderiv_of_isOpen (hU.prod hU) (m := 2) (by norm_num)).clm_apply contDiffOn_const
    refine (hFd.comp ((contDiffOn_const (c := xiStar)).prodMk contDiffOn_id)
      (fun x hx => ⟨hξ, hx⟩)).congr fun x hx => ?_
    exact (fderiv_pair_eq_deriv ((hker.differentiableOn (by norm_num)).differentiableAt
      ((hU.prod hU).mem_nhds ⟨hξ, hx⟩))).symm
  have hg2' : ContDiffOn ℝ 2 (fun x => deriv (g x) xiStar) U :=
    hg2.congr fun x _ => chartKer_deriv_y_eqOf D Q c x xiStar
  refine ⟨hker, htau.of_le (by norm_num), ?_, ?_⟩
  · exact (contDiffOn_const.mul (hg1.of_le (by norm_num))).add
      (contDiffOn_const.mul (hg2'.of_le (by norm_num)))
  · intro x hx
    have hxU : x ∈ U := ⟨by linarith only [hx.1, hσ], by linarith only [hx.2, hσ]⟩
    have hxm := hUm hxU
    have hβ : 0 ≤ |airyZero 1| * lam c / kappaComb := by
      exact div_nonneg (mul_nonneg (abs_nonneg _) (lam_pos7 hc0).le) hκ.le
    have hβB : |airyZero 1| * lam c / kappaComb ≤ B :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (hL c hc3)) hκ.le
    have hdτ := ((hτ.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hxm)).hasDerivAt
    have hdψ := (((hψ _ hδ0 hδ1).differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hxm)).hasDerivAt
    have hdHat : HasDerivAt (tauHatOf D Q c)
        (deriv langerTau x + c⁻¹ * deriv (fun s => UpperE0.psiDeltaOf D (delta Q c) (langerTau s)) x) x :=
      hdτ.add (hdψ.const_mul _)
    constructor
    · rw [hdHat.deriv]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hc0.le)]
      have hcinv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hcK.trans hc1)
      calc
        _ ≤ Mτ + Mψ :=
          add_le_add (hτb x hxm).1 (mul_le_of_le_one_left (abs_nonneg _) hcinv |>.trans
            (hψb _ hδ0 hδ1 x hxm).1)
        _ ≤ C := le_max_left _ _
    · have hxρ : x ∈ Icc (xiStar - ρ) (xiStar + ρ) :=
        ⟨by linarith only [hxU.1, hσρ], by linarith only [hxU.2, hσρ]⟩
      have hξρ : xiStar ∈ Icc (xiStar - ρ) (xiStar + ρ) :=
        ⟨by linarith only [hρ], by linarith only [hρ]⟩
      obtain ⟨hval, hdy, _, hdx, _, _⟩ := hK P c hc1 hδ0 hδ1 x hxρ xiStar hξρ
      have hmix := (hK P c hc1 hδ0 hδ1 xiStar hξρ x hxρ).2.2.2.2.1
      have hderiv_eq : (fun t => deriv (g t) xiStar) = fun t => deriv (fun s => g s t) xiStar :=
        funext (fun t => chartKer_deriv_y_eqOf D Q c t xiStar)
      rw [← hderiv_eq] at hmix
      have hg1d := ((hg1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hxU)).hasDerivAt
      have hg2d := ((hg2'.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hxU)).hasDerivAt
      have hdSub : HasDerivAt (tauChartSubtractionsOf D P c)
          (3 / 2 * deriv (fun t => g t xiStar) x +
            (|airyZero 1| * lam c / kappaComb) * deriv (fun t => deriv (g t) xiStar) x) x :=
        (hg1d.const_mul _).add (hg2d.const_mul _)
      rw [hdSub.deriv, tauChartSubtractionsOf]
      have hb (a b : ℝ) (ha : |a| ≤ Cg / c) (hb : |b| ≤ Cg / c) :
          |3 / 2 * a + (|airyZero 1| * lam c / kappaComb) * b| ≤ (3 / 2 + B) * (Cg / c) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), abs_of_nonneg hβ, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
          (mul_le_mul hβB hb (abs_nonneg _) hB)
      calc
        _ ≤ (3 / 2 + B) * (Cg / c) + (3 / 2 + B) * (Cg / c) :=
          add_le_add (hb _ _ hval hdy) (hb _ _ hdx hmix)
        _ = (2 * ((3 / 2 + B) * Cg)) / c := by ring
        _ ≤ C / c := div_le_div_of_nonneg_right (le_max_right _ _) hc0.le


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauChart_subtractions_regOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauChart_subtractions_regOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
