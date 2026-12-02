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

noncomputable def gtil (x : ℝ) : ℝ :=
  Qfun x * (2 * x / 3) / (Real.sqrt (2 * π * (2 * π * x / 3)) * FcConst)

theorem wcd_mul_eq {c x : ℝ} (hc : 0 < c) (hx : 0 < x) : windowCardyDensity c x * c ^ (1 / 3 : ℝ) = gtil x := by
  unfold windowCardyDensity gtil
  rw [FcVir_eq hc]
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
  have hF : 0 < FcConst := by
    have := FcVir_pos hc
    rw [FcVir_eq hc] at this
    exact (mul_pos_iff_of_pos_right hp).mp this
  rw [h1]
  field_simp
  rw [mul_assoc, h2]
  ring

theorem gtil_contDiffOn : ContDiffOn ℝ 1 gtil (Ioi 0) := by
  unfold gtil
  have hq : ContDiff ℝ 1 Qfun := by unfold Qfun; fun_prop
  refine ContDiffOn.div ((hq.contDiffOn).mul (by fun_prop)) ?_ ?_
  · refine ContDiffOn.mul ?_ contDiffOn_const
    refine ContDiffOn.sqrt (by fun_prop) fun x hx => ?_
    have : (0 : ℝ) < x := hx
    positivity
  · intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hF : FcConst ≠ 0 := by
      have := FcVir_pos (c := 1) one_pos
      rw [FcVir_eq one_pos] at this
      simpa using this.ne'
    have : 0 < Real.sqrt (2 * π * (2 * π * x / 3)) := Real.sqrt_pos.mpr (by positivity)
    exact mul_ne_zero this.ne' hF

theorem rel_contDiffOn {c : ℝ} (hc : 0 < c) : ContDiffOn ℝ 1 (windowCardyRelative c) (Ioi 0) := by
  have h1 : ContDiffOn ℂ 1 (cardyErrC virasoroProblem c) {b : ℂ | 0 < b.re} :=
    (cardyErrC_differentiableOn virasoroProblem hc).contDiffOn (isOpen_lt continuous_const Complex.continuous_re)
  have h2 : ContDiffOn ℝ 1 (cardyErrC virasoroProblem c) {b : ℂ | 0 < b.re} := h1.restrict_scalars ℝ
  have h3 : ContDiffOn ℝ 1 (fun x : ℝ => cardyErrC virasoroProblem c (x : ℂ)) (Ioi 0) := by
    refine h2.comp Complex.ofRealCLM.contDiff.contDiffOn ?_
    intro x hx
    change 0 < (x : ℂ).re
    rwa [Complex.ofReal_re]
  have h4 : ContDiffOn ℝ 1 (fun x : ℝ => (cardyErrC virasoroProblem c (x : ℂ)).re) (Ioi 0) :=
    Complex.reCLM.contDiff.comp_contDiffOn h3
  have hq : ContDiff ℝ 1 Qfun := by unfold Qfun; fun_prop
  unfold windowCardyRelative
  refine h4.div hq.contDiffOn fun x hx => ?_
  have : (0 : ℝ) < x := hx
  unfold Qfun
  have : Real.exp (-(4 * π * x)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  exact pow_ne_zero 2 (by linarith)

/-- The physical density times `c^{1/3}`: `F = gtil (1 + rel) C_pre`. -/
theorem physF_eq {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (Cpre : ℝ → ℝ) :
    windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ) = gtil x * (1 + windowCardyRelative c x) * Cpre x := by
  unfold windowPhysicalWeight
  rw [← wcd_mul_eq hc hx]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPwF.rel_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rel_contDiffOn

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPwF.gtil_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gtil_contDiffOn


theorem F_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ K c0 : ℝ, 0 < K ∧ 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → ∀ {Cpre : ℝ → ℝ}, ContDiff ℝ 1 Cpre → ∀ {B C' : ℝ},
      ∀ x ∈ Icc a b, |Cpre x| ≤ B → |deriv Cpre x| ≤ C' →
        HasDerivAt (fun x => windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ))
          (deriv (fun x => windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ)) x) x ∧
        |windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ)| ≤ K * B ∧
        |deriv (fun x => windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ)) x| ≤ K * (B + C') := by
  obtain ⟨C, cc, hC, hcc, hrel⟩ := window_cardy_c1 ha hab
  have hsub : Icc a b ⊆ Ioi 0 := fun x hx => ha.trans_le hx.1
  obtain ⟨G0, hG0⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (gtil_contDiffOn.continuousOn.mono hsub)
  have hd1 : ContinuousOn (deriv gtil) (Ioi 0) :=
    gtil_contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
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
  have hr0 : |windowCardyRelative c x| ≤ 1 := by
    have := abs_nonneg (deriv (windowCardyRelative c) x); linarith only [hrb, hCc1, this]
  have hr1 : |deriv (windowCardyRelative c) x| ≤ 1 := by
    have := abs_nonneg (windowCardyRelative c x); linarith only [hrb, hCc1, this]
  have hgd : HasDerivAt gtil (deriv gtil x) x :=
    ((gtil_contDiffOn.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hx0)).hasDerivAt
  have hrd' : HasDerivAt (windowCardyRelative c) (deriv (windowCardyRelative c) x) x := hrd.hasDerivAt
  have hCd : HasDerivAt Cpre (deriv Cpre x) x := (hCpre.differentiable (by norm_num) x).hasDerivAt
  have hFd : HasDerivAt (fun x => gtil x * (1 + windowCardyRelative c x) * Cpre x)
      (deriv gtil x * (1 + windowCardyRelative c x) * Cpre x +
        gtil x * deriv (windowCardyRelative c) x * Cpre x +
        gtil x * (1 + windowCardyRelative c x) * deriv Cpre x) x := by
    have := (hgd.mul (hrd'.const_add 1)).mul hCd
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  have hev : (fun x => windowPhysicalWeight c x * Cpre x * c ^ (1 / 3 : ℝ)) =ᶠ[nhds x]
      fun x => gtil x * (1 + windowCardyRelative c x) * Cpre x := by
    filter_upwards [Ioi_mem_nhds hx0] with y hy using physF_eq hc0 hy Cpre
  have hFd' := hFd.congr_of_eventuallyEq hev
  have hderiv := hFd'.deriv
  refine ⟨hFd'.differentiableAt.hasDerivAt, ?_, ?_⟩
  · rw [physF_eq hc0 hx0, abs_mul, abs_mul]
    have g0 : |gtil x| ≤ G0 := by simpa [Real.norm_eq_abs] using hG0 x hx
    have h1 : |1 + windowCardyRelative c x| ≤ 2 := by
      calc |1 + windowCardyRelative c x| ≤ |(1 : ℝ)| + |windowCardyRelative c x| := abs_add_le _ _
        _ ≤ 2 := by simp; linarith only [hr0]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
    calc |gtil x| * |1 + windowCardyRelative c x| * |Cpre x| ≤ G0 * 2 * B := by gcongr
      _ ≤ _ := by nlinarith only [hG0', hG1', hB0]
  · rw [hderiv]
    have g0 : |gtil x| ≤ G0 := by simpa [Real.norm_eq_abs] using hG0 x hx
    have g1 : |deriv gtil x| ≤ G1 := by simpa [Real.norm_eq_abs] using hG1 x hx
    have h1 : |1 + windowCardyRelative c x| ≤ 2 := by
      calc |1 + windowCardyRelative c x| ≤ |(1 : ℝ)| + |windowCardyRelative c x| := abs_add_le _ _
        _ ≤ 2 := by simp; linarith only [hr0]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
    have hC0 : 0 ≤ C' := (abs_nonneg _).trans hC'
    have t1 : |deriv gtil x * (1 + windowCardyRelative c x) * Cpre x| ≤ G1 * 2 * B := by
      rw [abs_mul, abs_mul]; gcongr
    have t2 : |gtil x * deriv (windowCardyRelative c) x * Cpre x| ≤ G0 * 1 * B := by
      rw [abs_mul, abs_mul]; gcongr
    have t3 : |gtil x * (1 + windowCardyRelative c x) * deriv Cpre x| ≤ G0 * 2 * C' := by
      rw [abs_mul, abs_mul]; gcongr
    calc _ ≤ |deriv gtil x * (1 + windowCardyRelative c x) * Cpre x +
        gtil x * deriv (windowCardyRelative c) x * Cpre x| +
        |gtil x * (1 + windowCardyRelative c x) * deriv Cpre x| := abs_add_le _ _
      _ ≤ _ := by
        have := abs_add_le (deriv gtil x * (1 + windowCardyRelative c x) * Cpre x)
          (gtil x * deriv (windowCardyRelative c) x * Cpre x)
        nlinarith only [this, t1, t2, t3, hG0', hG1', hB0, hC0]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPwF.F_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms F_bounds

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPPwF
