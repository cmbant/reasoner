module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5GxDens
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowCardy
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowPhysical

/-! # A5 step (3.2b): jets of the physical weight

`cd_eq`: `windowCardyDensity c x = c^{-1/3} Q(x) √x / (π √3 F_const)` (`c, x > 0`), so the density is smooth in `x` with `|cd'| <= A' c^{-1/3}`;
`pw_jets`: `pw = cd (1 + r)` (`r = windowCardyRelative`) is differentiable on `[x_0, X]` with `|pw| <= A_pw c^{-1/3}` and `|pw'| <= P_d c^{-1/3}`
for `c` large (`window_cardy_c1`).  These are the `hpw` inputs of `UpperA5HatEodd.eodd_integral` and of the `P`-term.  Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPw

open UpperDesign OuterStrip UpperA5WindowDensity UpperE3 UpperA5WindowCardy UpperA5WindowPhysical

/-- General-weight separated form of `windowCardyDensityOf D` on `c > 0`, `x > 0`
(`cts:upper-vac`, `ctu:V-exp`). -/
theorem cd_eqOf (D : UpperDatum) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    windowCardyDensityOf D c x =
      c ^ (-(1 / 3) : ℝ) *
        ((2 * x) ^ (D.prob.w - 1) * D.prob.nullPoly (Real.exp (-(4 * π * x))) * Real.sqrt x) /
        (π * Real.sqrt 3 * FcConstOf D) := by
  have hF : FcOf D c = FcConstOf D * c ^ (5 / 6 : ℝ) := FcOf_eq D hc
  have hFc := FcConstOf_pos D
  have hpi := Real.pi_pos
  unfold windowCardyDensityOf
  rw [hF]
  have hL : Lfun x = 2 * π * x / 3 := rfl
  have h1 : Real.sqrt (2 * π * (c * Lfun x)) = 2 * π * Real.sqrt (c * x / 3) := by
    rw [hL, show 2 * π * (c * (2 * π * x / 3)) = (2 * π) ^ 2 * (c * x / 3) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h2 : Real.sqrt (c * x / 3) = Real.sqrt c * Real.sqrt x / Real.sqrt 3 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hc.le]
  have h3 : c ^ (-(1 / 3) : ℝ) * c ^ (5 / 6 : ℝ) = Real.sqrt c := by
    rw [← Real.rpow_add hc, Real.sqrt_eq_rpow]; norm_num
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc56 : 0 < c ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hc _
  rw [h1, h2]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have h7 : c ^ (-(1 / 3) : ℝ) = Real.sqrt c / c ^ (5 / 6 : ℝ) := by
    rw [eq_div_iff hc56.ne', h3]
  rw [h7]
  field_simp
  have e3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ec : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have ex : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  rw [e3, ec, ex]; ring

theorem cd_eq {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    windowCardyDensity c x = c ^ (-(1 / 3) : ℝ) * (Qfun x * Real.sqrt x) / (π * Real.sqrt 3 * FcConst) := by
  have h := cd_eqOf virasoroUpperDatum hc hx
  rw [windowCardyDensityOf_virasoro, FcConstOf_virasoro] at h
  simpa [virasoroUpperDatum, Crossing.virasoroProblem_nullPoly, Qfun] using h

theorem qfun_hasDeriv (x : ℝ) : HasDerivAt Qfun (2 * (1 - Real.exp (-(4 * π * x))) * (4 * π * Real.exp (-(4 * π * x)))) x := by
  unfold Qfun
  have h1 : HasDerivAt (fun x : ℝ => -(4 * π * x)) (-(4 * π)) x :=
    ((hasDerivAt_id x).const_mul (4 * π)).neg.congr_deriv (by simp)
  have h2 := h1.exp
  have h3 := (h2.const_sub 1).pow 2
  refine h3.congr_deriv ?_
  push_cast; ring

theorem qfun_deriv_bound {x : ℝ} (hx : 0 ≤ x) :
    |2 * (1 - Real.exp (-(4 * π * x))) * (4 * π * Real.exp (-(4 * π * x)))| ≤ 8 * π := by
  have hpi := Real.pi_pos
  have h0 : 0 < Real.exp (-(4 * π * x)) := Real.exp_pos _
  have h1 : Real.exp (-(4 * π * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hpi, hx])
  have h2 : 0 ≤ 1 - Real.exp (-(4 * π * x)) := by linarith only [h1]
  have h3 : 0 ≤ (1 - Real.exp (-(4 * π * x))) * Real.exp (-(4 * π * x)) := mul_nonneg h2 h0.le
  have h4 : (1 - Real.exp (-(4 * π * x))) * Real.exp (-(4 * π * x)) ≤ 1 := by nlinarith only [h0, h1]
  have e : 2 * (1 - Real.exp (-(4 * π * x))) * (4 * π * Real.exp (-(4 * π * x))) =
      8 * π * ((1 - Real.exp (-(4 * π * x))) * Real.exp (-(4 * π * x))) := by ring
  rw [e, abs_of_nonneg (by positivity)]
  nlinarith only [h4, hpi]

/-- General-weight jets of the physical weight `pw^{(D)} = cd^{(D)} (1 + r^{(D)})` on `[x_0, X]`,
`0 < x_0` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem pw_jetsOf (D : UpperDatum) {x0 X : ℝ} (hx0 : 0 < x0) (hX : x0 ≤ X) :
    ∃ Apw Pd c1 : ℝ, 0 ≤ Apw ∧ 0 ≤ Pd ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc x0 X,
      HasDerivAt (windowPhysicalWeightOf D c) (deriv (windowPhysicalWeightOf D c) x) x ∧
      |windowPhysicalWeightOf D c x| ≤ Apw * c ^ (-(1 / 3) : ℝ) ∧
      |deriv (windowPhysicalWeightOf D c) x| ≤ Pd * c ^ (-(1 / 3) : ℝ) := by
  obtain ⟨A, hA, hcd⟩ := UpperA5GxDens.cd_leOf D hx0 hX
  obtain ⟨Cr, c0, hCr, hc0, hcr⟩ := window_cardy_c1Of D hx0 hX
  have hpi := Real.pi_pos
  have hFc := FcConstOf_pos D
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let g : ℝ → ℝ := fun x =>
    (2 * x) ^ (D.prob.w - 1) * D.prob.nullPoly (Real.exp (-(4 * π * x))) * Real.sqrt x
  have hg_cd : ContDiffOn ℝ 1 g (Ioi 0) := by
    have h1 : ContDiff ℝ 1 (fun x : ℝ => (2 * x) ^ (D.prob.w - 1)) := by fun_prop
    have h2 : ContDiff ℝ 1 (fun x : ℝ => D.prob.nullPoly (Real.exp (-(4 * π * x)))) :=
      nullPoly_exp_contDiff D.prob 1
    have h3 : ContDiffOn ℝ 1 Real.sqrt (Ioi 0) :=
      contDiffOn_id.sqrt fun x (hx : 0 < x) => hx.ne'
    exact (h1.contDiffOn.mul h2.contDiffOn).mul h3
  have hsub : Icc x0 X ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hx0 hx.1
  have hg'_cont : ContinuousOn (deriv g) (Ioi 0) :=
    hg_cd.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := x0) (b := X)).exists_bound_of_continuousOn (hg'_cont.mono hsub)
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg x0 ⟨le_rfl, hX⟩)
  set Dbd : ℝ := Mg / (π * Real.sqrt 3 * FcConstOf D) with hDbd
  have hD0 : 0 ≤ Dbd := by rw [hDbd]; positivity
  refine ⟨2 * A, 2 * Dbd + A, max c0 Cr, by positivity, by positivity, le_trans hc0 (le_max_left _ _), ?_⟩
  intro c hc x hx
  have hcc0 : c0 ≤ c := (le_max_left _ _).trans hc
  have hcCr : Cr ≤ c := (le_max_right _ _).trans hc
  have hc1 : 1 ≤ c := le_trans hc0 hcc0
  have hc0' : 0 < c := by linarith only [hc1]
  have hxp : 0 < x := lt_of_lt_of_le hx0 hx.1
  obtain ⟨hrd, hrb⟩ := hcr c hcc0 x hx
  have hrCr : |windowCardyRelativeOf D c x| ≤ 1 ∧ |deriv (windowCardyRelativeOf D c) x| ≤ 1 := by
    have h1 : Cr / c ≤ 1 := by rw [div_le_one hc0']; exact hcCr
    have h2 := abs_nonneg (windowCardyRelativeOf D c x)
    have h3 := abs_nonneg (deriv (windowCardyRelativeOf D c) x)
    constructor <;> linarith only [hrb, h1, h2, h3]
  have hL : 0 < c ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hc0' _
  set kc : ℝ := c ^ (-(1 / 3) : ℝ) / (π * Real.sqrt 3 * FcConstOf D) with hkc
  have hgd : HasDerivAt g (deriv g x) x :=
    ((hg_cd.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hxp)).hasDerivAt
  have hcdd : HasDerivAt (windowCardyDensityOf D c) (kc * deriv g x) x := by
    have h2 := hgd.const_mul kc
    have heq : windowCardyDensityOf D c =ᶠ[nhds x] fun y => kc * g y := by
      filter_upwards [Ioi_mem_nhds hxp] with y hy
      rw [cd_eqOf D hc0' (show 0 < y from hy), hkc]; ring
    exact h2.congr_of_eventuallyEq heq
  have hcdn : 0 ≤ windowCardyDensityOf D c x := UpperA5GxAlg.cdOf_nonneg D hc0' hxp
  have hcdb : windowCardyDensityOf D c x ≤ A * c ^ (-(1 / 3) : ℝ) := hcd c hc1 x hx.1 hx.2
  have hcd'b : |kc * deriv g x| ≤ Dbd * c ^ (-(1 / 3) : ℝ) := by
    have hkc0 : 0 ≤ kc := by rw [hkc]; positivity
    have hMgx : |deriv g x| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg x hx
    rw [abs_mul, abs_of_nonneg hkc0]
    calc kc * |deriv g x| ≤ kc * Mg := mul_le_mul_of_nonneg_left hMgx hkc0
      _ = Dbd * c ^ (-(1 / 3) : ℝ) := by rw [hkc, hDbd]; ring
  have hpwd : HasDerivAt (windowPhysicalWeightOf D c)
      (kc * deriv g x * (1 + windowCardyRelativeOf D c x) +
        windowCardyDensityOf D c x * deriv (windowCardyRelativeOf D c) x) x := by
    have h1 := hcdd.mul ((hrd.hasDerivAt).const_add 1)
    unfold windowPhysicalWeightOf
    exact h1
  refine ⟨?_, ?_, ?_⟩
  · rw [hpwd.deriv]; exact hpwd
  · unfold windowPhysicalWeightOf
    rw [abs_mul, abs_of_nonneg hcdn]
    have : |1 + windowCardyRelativeOf D c x| ≤ 2 := by
      have := abs_le.mp hrCr.1
      rw [abs_le]; constructor <;> linarith only [this.1, this.2]
    calc windowCardyDensityOf D c x * |1 + windowCardyRelativeOf D c x| ≤ (A * c ^ (-(1 / 3) : ℝ)) * 2 :=
          mul_le_mul hcdb this (abs_nonneg _) (by positivity)
      _ = 2 * A * c ^ (-(1 / 3) : ℝ) := by ring
  · rw [hpwd.deriv]
    have h1 : |kc * deriv g x * (1 + windowCardyRelativeOf D c x)| ≤ (Dbd * c ^ (-(1 / 3) : ℝ)) * 2 := by
      rw [abs_mul]
      have : |1 + windowCardyRelativeOf D c x| ≤ 2 := by
        have := abs_le.mp hrCr.1
        rw [abs_le]; constructor <;> linarith only [this.1, this.2]
      exact mul_le_mul hcd'b this (abs_nonneg _) (by positivity)
    have h2 : |windowCardyDensityOf D c x * deriv (windowCardyRelativeOf D c) x| ≤
        (A * c ^ (-(1 / 3) : ℝ)) * 1 := by
      rw [abs_mul, abs_of_nonneg hcdn]
      exact mul_le_mul hcdb hrCr.2 (abs_nonneg _) (by positivity)
    have := abs_add_le (kc * deriv g x * (1 + windowCardyRelativeOf D c x))
      (windowCardyDensityOf D c x * deriv (windowCardyRelativeOf D c) x)
    nlinarith only [this, h1, h2]

/-- Jets of the physical weight `pw = cd (1 + r)` on `[x_0, X]`, `0 < x_0`. -/
theorem pw_jets {x0 X : ℝ} (hx0 : 0 < x0) (hX : x0 ≤ X) :
    ∃ Apw Pd c1 : ℝ, 0 ≤ Apw ∧ 0 ≤ Pd ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc x0 X,
      HasDerivAt (windowPhysicalWeight c) (deriv (windowPhysicalWeight c) x) x ∧
      |windowPhysicalWeight c x| ≤ Apw * c ^ (-(1 / 3) : ℝ) ∧
      |deriv (windowPhysicalWeight c) x| ≤ Pd * c ^ (-(1 / 3) : ℝ) := by
  simpa only [windowPhysicalWeightOf_virasoro] using pw_jetsOf virasoroUpperDatum hx0 hX

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPw.cd_eqOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cd_eqOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPw.pw_jetsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pw_jetsOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPw.pw_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pw_jets

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPw
