module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPI2Def

/-! # A5 defect: the density `F = pw C_pre c^{1/3}` is `O(1)` with `O(1)` derivative

`windowCardyDensity c x * c^{1/3} = gtil x` is `c`-free (`FcVir c = FcConst c^{5/6}`, `Lfun x = 2π x/3`) and smooth on `(0,∞)`; with `pw = wCD (1 + rel)`,
`|rel| + |rel'| ≤ C/c` (`window_cardy_c1`) one gets on `[a, b] ⊂ (0,∞)` for `c ≥ c0`: `|F| ≤ K B`, `|F'| ≤ K (B + C')` whenever `|C_pre| ≤ B`, `|C_pre'| ≤ C'`;
`F` is `C¹` on `(0,∞)` for `C¹` `C_pre`.
Class: proved. -/

@[expose] public section

open Set Metric Complex
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPwF

open UpperDesign UpperA5WindowDensity UpperA5WindowCardy UpperA5WindowPhysical UpperE3 FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.ModularBootstrap.Upper.Comb OuterStrip
  WeightAxioms Crossing

/-- General-weight `c`-free density `gtilOf D x = windowCardyDensityOf D c x * c^{1/3}`
(`cts:upper-vac`, `ctu:V-exp`). -/
noncomputable def gtilOf (D : UpperDatum) (x : ℝ) : ℝ :=
  (2 * x) ^ (D.prob.w - 1) * D.prob.nullPoly (Real.exp (-(4 * π * x))) * (2 * x / 3) /
    (Real.sqrt (2 * π * (2 * π * x / 3)) * FcConstOf D)

noncomputable def gtil (x : ℝ) : ℝ :=
  Qfun x * (2 * x / 3) / (Real.sqrt (2 * π * (2 * π * x / 3)) * FcConst)

lemma gtilOf_virasoro : gtilOf virasoroUpperDatum = gtil := by
  ext x
  unfold gtilOf gtil
  rw [FcConstOf_virasoro]
  simp [virasoroUpperDatum, Crossing.virasoroProblem_nullPoly, Qfun]

/-- `windowCardyDensityOf D c x * c^{1/3} = gtilOf D x` is independent of `c` (`cts:upper-vac`,
`ctu:V-exp`). -/
theorem wcd_mul_eqOf (D : UpperDatum) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    windowCardyDensityOf D c x * c ^ (1 / 3 : ℝ) = gtilOf D x := by
  unfold windowCardyDensityOf gtilOf
  rw [FcOf_eq D hc]
  have hL : (0 : ℝ) < 2 * π * (2 * π * x / 3) := by positivity
  have h1 : Real.sqrt (2 * π * (c * Lfun x)) = Real.sqrt c * Real.sqrt (2 * π * (2 * π * x / 3)) := by
    rw [← Real.sqrt_mul hc.le]
    congr 1
    unfold Lfun
    ring
  have h2 : c * c ^ (1 / 3 : ℝ) = c ^ (5 / 6 : ℝ) * Real.sqrt c := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc, ← Real.rpow_one_add' hc.le (by norm_num)]
    ring_nf
  have hs : 0 < Real.sqrt (2 * π * (2 * π * x / 3)) := Real.sqrt_pos.mpr hL
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hp : 0 < c ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hc _
  have hF : 0 < FcConstOf D := FcConstOf_pos D
  rw [h1]
  field_simp
  rw [mul_assoc, h2]
  ring

theorem wcd_mul_eq {c x : ℝ} (hc : 0 < c) (hx : 0 < x) : windowCardyDensity c x * c ^ (1 / 3 : ℝ) = gtil x := by
  rw [← windowCardyDensityOf_virasoro, ← gtilOf_virasoro]
  exact wcd_mul_eqOf virasoroUpperDatum hc hx

/-- `gtilOf D` is `C¹` on `(0, ∞)` (`cts:upper-vac`, `ctu:V-exp`). -/
theorem gtilOf_contDiffOn (D : UpperDatum) : ContDiffOn ℝ 1 (gtilOf D) (Ioi 0) := by
  unfold gtilOf
  have hq : ContDiff ℝ 1 (fun x : ℝ => D.prob.nullPoly (Real.exp (-(4 * π * x)))) :=
    nullPoly_exp_contDiff D.prob 1
  have hp : ContDiff ℝ 1 (fun x : ℝ => (2 * x) ^ (D.prob.w - 1)) := by fun_prop
  refine ContDiffOn.div (((hp.contDiffOn).mul hq.contDiffOn).mul (by fun_prop)) ?_ ?_
  · refine ContDiffOn.mul ?_ contDiffOn_const
    refine ContDiffOn.sqrt (by fun_prop) fun x hx => ?_
    have : (0 : ℝ) < x := hx
    positivity
  · intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hF : FcConstOf D ≠ 0 := (FcConstOf_pos D).ne'
    have : 0 < Real.sqrt (2 * π * (2 * π * x / 3)) := Real.sqrt_pos.mpr (by positivity)
    exact mul_ne_zero this.ne' hF

theorem gtil_contDiffOn : ContDiffOn ℝ 1 gtil (Ioi 0) := by
  rw [← gtilOf_virasoro]
  exact gtilOf_contDiffOn virasoroUpperDatum

/-- `windowCardyRelativeOf D c` is `C¹` on `(0, ∞)` (`cts:upper-vac`, `n1:L4`(f)). -/
theorem relOf_contDiffOn (D : UpperDatum) {c : ℝ} (hc : 0 < c) :
    ContDiffOn ℝ 1 (windowCardyRelativeOf D c) (Ioi 0) := by
  have h1 : ContDiffOn ℂ 1 (cardyErrC D.prob c) {b : ℂ | 0 < b.re} :=
    (cardyErrC_differentiableOn D.prob hc).contDiffOn (isOpen_lt continuous_const Complex.continuous_re)
  have h2 : ContDiffOn ℝ 1 (cardyErrC D.prob c) {b : ℂ | 0 < b.re} := h1.restrict_scalars ℝ
  have h3 : ContDiffOn ℝ 1 (fun x : ℝ => cardyErrC D.prob c (x : ℂ)) (Ioi 0) := by
    refine h2.comp Complex.ofRealCLM.contDiff.contDiffOn ?_
    intro x hx
    change 0 < (x : ℂ).re
    rwa [Complex.ofReal_re]
  have h4 : ContDiffOn ℝ 1 (fun x : ℝ => (cardyErrC D.prob c (x : ℂ)).re) (Ioi 0) :=
    Complex.reCLM.contDiff.comp_contDiffOn h3
  have hq : ContDiff ℝ 1 (fun x : ℝ => D.prob.nullPoly (Real.exp (-(4 * π * x)))) :=
    nullPoly_exp_contDiff D.prob 1
  unfold windowCardyRelativeOf
  refine h4.div hq.contDiffOn fun x hx => (UpperA5WindowCardy.nullPoly_exp_pos D.prob hx).ne'

theorem rel_contDiffOn {c : ℝ} (hc : 0 < c) : ContDiffOn ℝ 1 (windowCardyRelative c) (Ioi 0) := by
  rw [← windowCardyRelativeOf_virasoro]
  exact relOf_contDiffOn virasoroUpperDatum hc

/-- The general-weight physical density times `c^{1/3}`: `F = gtilOf D (1 + relOf D) C_pre`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem physFOf_eq (D : UpperDatum) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (Cpre : ℝ → ℝ) :
    windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ) =
      gtilOf D x * (1 + windowCardyRelativeOf D c x) * Cpre x := by
  unfold windowPhysicalWeightOf
  rw [← wcd_mul_eqOf D hc hx]
  ring

/-- The physical density times `c^{1/3}`: `F = gtil (1 + rel) C_pre`. -/
theorem physF_eq {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (Cpre : ℝ → ℝ) :
    windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ) = gtil x * (1 + windowCardyRelative c x) * Cpre x := by
  rw [← windowPhysicalWeightOf_virasoro, ← gtilOf_virasoro, ← windowCardyRelativeOf_virasoro]
  exact physFOf_eq virasoroUpperDatum hc hx Cpre

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPwF.relOf_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms relOf_contDiffOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPwF.gtilOf_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gtilOf_contDiffOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPwF.rel_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rel_contDiffOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPwF.gtil_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gtil_contDiffOn

/-- General-weight `C¹` bounds on `F = pw C_pre c^{1/3}` on compact `[a, b] ⊂ (0, ∞)`
(`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem F_boundsOf (D : UpperDatum) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ K c0 : ℝ, 0 < K ∧ 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → ∀ {Cpre : ℝ → ℝ}, ContDiff ℝ 1 Cpre → ∀ {B C' : ℝ},
      ∀ x ∈ Icc a b, |Cpre x| ≤ B → |deriv Cpre x| ≤ C' →
        HasDerivAt (fun x => windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ))
          (deriv (fun x => windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ)) x) x ∧
        |windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ)| ≤ K * B ∧
        |deriv (fun x => windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ)) x| ≤ K * (B + C') := by
  obtain ⟨C, cc, hC, hcc, hrel⟩ := window_cardy_c1Of D ha hab
  have hsub : Icc a b ⊆ Ioi 0 := fun x hx => ha.trans_le hx.1
  obtain ⟨G0, hG0⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    ((gtilOf_contDiffOn D).continuousOn.mono hsub)
  have hd1 : ContinuousOn (deriv (gtilOf D)) (Ioi 0) :=
    (gtilOf_contDiffOn D).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  obtain ⟨G1, hG1⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn (hd1.mono hsub)
  have hG0' : 0 ≤ G0 := (norm_nonneg _).trans (hG0 a ⟨le_rfl, hab⟩)
  have hG1' : 0 ≤ G1 := (norm_nonneg _).trans (hG1 a ⟨le_rfl, hab⟩)
  refine ⟨2 * G0 + 2 * G1 + 1, max cc C, by positivity, hcc.trans (le_max_left _ _), ?_⟩
  intro c hc Cpre hCpre B C' x hx hB hC'
  have hcc' : cc ≤ c := (le_max_left _ _).trans hc
  have hCc : C ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := zero_lt_one.trans_le (hcc.trans hcc')
  have hx0 : 0 < x := ha.trans_le hx.1
  obtain ⟨hrd, hrb⟩ := hrel c hcc' x hx
  have hCc1 : C / c ≤ 1 := (div_le_one hc0).2 hCc
  have hr0 : |windowCardyRelativeOf D c x| ≤ 1 := by
    have := abs_nonneg (deriv (windowCardyRelativeOf D c) x); linarith only [hrb, hCc1, this]
  have hr1 : |deriv (windowCardyRelativeOf D c) x| ≤ 1 := by
    have := abs_nonneg (windowCardyRelativeOf D c x); linarith only [hrb, hCc1, this]
  have hgd : HasDerivAt (gtilOf D) (deriv (gtilOf D) x) x :=
    (((gtilOf_contDiffOn D).differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hx0)).hasDerivAt
  have hrd' : HasDerivAt (windowCardyRelativeOf D c) (deriv (windowCardyRelativeOf D c) x) x := hrd.hasDerivAt
  have hCd : HasDerivAt Cpre (deriv Cpre x) x := (hCpre.differentiable (by norm_num) x).hasDerivAt
  have hFd : HasDerivAt (fun x => gtilOf D x * (1 + windowCardyRelativeOf D c x) * Cpre x)
      (deriv (gtilOf D) x * (1 + windowCardyRelativeOf D c x) * Cpre x +
        gtilOf D x * deriv (windowCardyRelativeOf D c) x * Cpre x +
        gtilOf D x * (1 + windowCardyRelativeOf D c x) * deriv Cpre x) x := by
    have := (hgd.mul (hrd'.const_add 1)).mul hCd
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  have hev : (fun x => windowPhysicalWeightOf D c x * Cpre x * c ^ (1 / 3 : ℝ)) =ᶠ[nhds x]
      fun x => gtilOf D x * (1 + windowCardyRelativeOf D c x) * Cpre x := by
    filter_upwards [Ioi_mem_nhds hx0] with y hy using physFOf_eq D hc0 hy Cpre
  have hFd' := hFd.congr_of_eventuallyEq hev
  have hderiv := hFd'.deriv
  refine ⟨hFd'.differentiableAt.hasDerivAt, ?_, ?_⟩
  · rw [physFOf_eq D hc0 hx0, abs_mul, abs_mul]
    have g0 : |gtilOf D x| ≤ G0 := by simpa [Real.norm_eq_abs] using hG0 x hx
    have h1 : |1 + windowCardyRelativeOf D c x| ≤ 2 := by
      calc |1 + windowCardyRelativeOf D c x| ≤ |(1 : ℝ)| + |windowCardyRelativeOf D c x| := abs_add_le _ _
        _ ≤ 2 := by simp; linarith only [hr0]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
    calc |gtilOf D x| * |1 + windowCardyRelativeOf D c x| * |Cpre x| ≤ G0 * 2 * B := by gcongr
      _ ≤ _ := by nlinarith only [hG0', hG1', hB0]
  · rw [hderiv]
    have g0 : |gtilOf D x| ≤ G0 := by simpa [Real.norm_eq_abs] using hG0 x hx
    have g1 : |deriv (gtilOf D) x| ≤ G1 := by simpa [Real.norm_eq_abs] using hG1 x hx
    have h1 : |1 + windowCardyRelativeOf D c x| ≤ 2 := by
      calc |1 + windowCardyRelativeOf D c x| ≤ |(1 : ℝ)| + |windowCardyRelativeOf D c x| := abs_add_le _ _
        _ ≤ 2 := by simp; linarith only [hr0]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
    have hC0 : 0 ≤ C' := (abs_nonneg _).trans hC'
    have t1 : |deriv (gtilOf D) x * (1 + windowCardyRelativeOf D c x) * Cpre x| ≤ G1 * 2 * B := by
      rw [abs_mul, abs_mul]; gcongr
    have t2 : |gtilOf D x * deriv (windowCardyRelativeOf D c) x * Cpre x| ≤ G0 * 1 * B := by
      rw [abs_mul, abs_mul]; gcongr
    have t3 : |gtilOf D x * (1 + windowCardyRelativeOf D c x) * deriv Cpre x| ≤ G0 * 2 * C' := by
      rw [abs_mul, abs_mul]; gcongr
    calc _ ≤ |deriv (gtilOf D) x * (1 + windowCardyRelativeOf D c x) * Cpre x +
        gtilOf D x * deriv (windowCardyRelativeOf D c) x * Cpre x| +
        |gtilOf D x * (1 + windowCardyRelativeOf D c x) * deriv Cpre x| := abs_add_le _ _
      _ ≤ _ := by
        have := abs_add_le (deriv (gtilOf D) x * (1 + windowCardyRelativeOf D c x) * Cpre x)
          (gtilOf D x * deriv (windowCardyRelativeOf D c) x * Cpre x)
        nlinarith only [this, t1, t2, t3, hG0', hG1', hB0, hC0]

theorem F_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ K c0 : ℝ, 0 < K ∧ 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → ∀ {Cpre : ℝ → ℝ}, ContDiff ℝ 1 Cpre → ∀ {B C' : ℝ},
      ∀ x ∈ Icc a b, |Cpre x| ≤ B → |deriv Cpre x| ≤ C' →
        HasDerivAt (fun x => windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ))
          (deriv (fun x => windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ)) x) x ∧
        |windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ)| ≤ K * B ∧
        |deriv (fun x => windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ)) x| ≤ K * (B + C') := by
  simpa only [windowPhysicalWeightOf_virasoro] using F_boundsOf virasoroUpperDatum ha hab

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPwF.F_boundsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms F_boundsOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPwF.F_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms F_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPwF
