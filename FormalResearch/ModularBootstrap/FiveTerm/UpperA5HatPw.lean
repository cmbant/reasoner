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

open UpperDesign UpperA5WindowDensity UpperE3 UpperA5WindowCardy UpperA5WindowPhysical

theorem cd_eq {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    windowCardyDensity c x = c ^ (-(1 / 3) : ℝ) * (Qfun x * Real.sqrt x) / (π * Real.sqrt 3 * FcConst) := by
  have hF : FcVir c = FcConst * c ^ (5 / 6 : ℝ) := FcVir_eq hc
  have hFc := FcConst_pos
  have hpi := Real.pi_pos
  unfold windowCardyDensity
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
  have h4 : c = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt hc.le).symm
  have h5 : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx.le).symm
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have h6 : c ^ (-(1 / 3) : ℝ) * (c ^ (5 / 6 : ℝ)) = Real.sqrt c := h3
  have h7 : c ^ (-(1 / 3) : ℝ) = Real.sqrt c / c ^ (5 / 6 : ℝ) := by
    rw [eq_div_iff hc56.ne', h6]
  rw [h7]
  field_simp
  have e3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ec : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have ex : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  rw [e3, ec, ex]; ring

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

/-- Jets of the physical weight `pw = cd (1 + r)` on `[x_0, X]`, `0 < x_0`. -/
theorem pw_jets {x0 X : ℝ} (hx0 : 0 < x0) (hX : x0 ≤ X) :
    ∃ Apw Pd c1 : ℝ, 0 ≤ Apw ∧ 0 ≤ Pd ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc x0 X,
      HasDerivAt (windowPhysicalWeight c) (deriv (windowPhysicalWeight c) x) x ∧
      |windowPhysicalWeight c x| ≤ Apw * c ^ (-(1 / 3) : ℝ) ∧
      |deriv (windowPhysicalWeight c) x| ≤ Pd * c ^ (-(1 / 3) : ℝ) := by
  obtain ⟨A, hA, hcd⟩ := UpperA5GxDens.cd_le hx0 hX
  obtain ⟨Cr, c0, hCr, hc0, hcr⟩ := window_cardy_c1 hx0 hX
  have hpi := Real.pi_pos
  have hFc := FcConst_pos
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set D : ℝ := (8 * π * Real.sqrt X + 1 / (2 * Real.sqrt x0)) / (π * Real.sqrt 3 * FcConst) with hD
  have hD0 : 0 ≤ D := by
    have : 0 ≤ X := by linarith only [hx0, hX]
    positivity
  refine ⟨2 * A, 2 * D + A, max c0 Cr, by positivity, by positivity, le_trans hc0 (le_max_left _ _), ?_⟩
  intro c hc x hx
  have hcc0 : c0 ≤ c := (le_max_left _ _).trans hc
  have hcCr : Cr ≤ c := (le_max_right _ _).trans hc
  have hc1 : 1 ≤ c := le_trans hc0 hcc0
  have hc0' : 0 < c := by linarith only [hc1]
  have hxp : 0 < x := lt_of_lt_of_le hx0 hx.1
  obtain ⟨hrd, hrb⟩ := hcr c hcc0 x hx
  have hrCr : |windowCardyRelative c x| ≤ 1 ∧ |deriv (windowCardyRelative c) x| ≤ 1 := by
    have h1 : Cr / c ≤ 1 := by rw [div_le_one hc0']; exact hcCr
    have h2 := abs_nonneg (windowCardyRelative c x)
    have h3 := abs_nonneg (deriv (windowCardyRelative c) x)
    constructor <;> linarith only [hrb, h1, h2, h3]
  have hL : 0 < c ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hc0' _
  -- derivative of the density
  set kc : ℝ := c ^ (-(1 / 3) : ℝ) / (π * Real.sqrt 3 * FcConst) with hkc
  set q' : ℝ := 2 * (1 - Real.exp (-(4 * π * x))) * (4 * π * Real.exp (-(4 * π * x))) with hq'
  have hcdd : HasDerivAt (windowCardyDensity c)
      (kc * (q' * Real.sqrt x + Qfun x * (1 / (2 * Real.sqrt x)))) x := by
    have h1 := (qfun_hasDeriv x).mul (Real.hasDerivAt_sqrt hxp.ne')
    have h2 := h1.const_mul kc
    have heq : windowCardyDensity c =ᶠ[nhds x] fun y => kc * (Qfun y * Real.sqrt y) := by
      filter_upwards [Ioi_mem_nhds hxp] with y hy
      rw [cd_eq hc0' (show 0 < y from hy), hkc]; ring
    refine (h2.congr_of_eventuallyEq heq).congr_deriv ?_
    ring
  have hQ0 : 0 ≤ Qfun x ∧ Qfun x ≤ 1 := by
    have h0 : 0 < Real.exp (-(4 * π * x)) := Real.exp_pos _
    have h1 : Real.exp (-(4 * π * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hpi, hxp])
    unfold Qfun
    exact ⟨sq_nonneg _, by nlinarith only [h0, h1]⟩
  have hcdn : 0 ≤ windowCardyDensity c x := UpperA5GxAlg.cd_nonneg hc0' hxp
  have hcdb : windowCardyDensity c x ≤ A * c ^ (-(1 / 3) : ℝ) := hcd c hc1 x hx.1 hx.2
  have hcd'b : |kc * (q' * Real.sqrt x + Qfun x * (1 / (2 * Real.sqrt x)))| ≤ D * c ^ (-(1 / 3) : ℝ) := by
    have hsx : Real.sqrt x ≤ Real.sqrt X := Real.sqrt_le_sqrt hx.2
    have hsx0 : Real.sqrt x0 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx.1
    have hsx0p : 0 < Real.sqrt x0 := Real.sqrt_pos.mpr hx0
    have hqb := qfun_deriv_bound hxp.le
    have hqn : 0 ≤ q' := by
      have h0 : 0 < Real.exp (-(4 * π * x)) := Real.exp_pos _
      have h1 : Real.exp (-(4 * π * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hpi, hxp])
      have h2 : 0 ≤ 1 - Real.exp (-(4 * π * x)) := by linarith only [h1]
      rw [hq']
      exact mul_nonneg (mul_nonneg (by norm_num) h2) (mul_nonneg (by positivity) h0.le)
    have hkc0 : 0 ≤ kc := by
      rw [hkc]; exact div_nonneg hL.le (mul_pos (mul_pos hpi hs3) hFc).le
    rw [abs_mul, abs_of_nonneg hkc0]
    have h1 : |q' * Real.sqrt x + Qfun x * (1 / (2 * Real.sqrt x))| ≤ 8 * π * Real.sqrt X + 1 / (2 * Real.sqrt x0) := by
      have hsxp : 0 < Real.sqrt x := lt_of_lt_of_le hsx0p hsx0
      rw [abs_of_nonneg (add_nonneg (mul_nonneg hqn (Real.sqrt_nonneg _)) (mul_nonneg hQ0.1 (by positivity)))]
      have e1 : q' * Real.sqrt x ≤ 8 * π * Real.sqrt X := by
        have := abs_le.mp hqb
        calc q' * Real.sqrt x ≤ (8 * π) * Real.sqrt x := mul_le_mul_of_nonneg_right (by rw [hq']; linarith only [this.2]) hsxp.le
          _ ≤ 8 * π * Real.sqrt X := mul_le_mul_of_nonneg_left hsx (by positivity)
      have e2 : Qfun x * (1 / (2 * Real.sqrt x)) ≤ 1 / (2 * Real.sqrt x0) := by
        calc Qfun x * (1 / (2 * Real.sqrt x)) ≤ 1 * (1 / (2 * Real.sqrt x)) :=
              mul_le_mul_of_nonneg_right hQ0.2 (by positivity)
          _ ≤ 1 / (2 * Real.sqrt x0) := by
              rw [one_mul]; exact one_div_le_one_div_of_le (by positivity) (by linarith only [hsx0])
      linarith only [e1, e2]
    calc kc * |q' * Real.sqrt x + Qfun x * (1 / (2 * Real.sqrt x))| ≤ kc * (8 * π * Real.sqrt X + 1 / (2 * Real.sqrt x0)) :=
          mul_le_mul_of_nonneg_left h1 hkc0
      _ = D * c ^ (-(1 / 3) : ℝ) := by rw [hkc, hD]; ring
  -- the product
  have hpwd : HasDerivAt (windowPhysicalWeight c)
      (kc * (q' * Real.sqrt x + Qfun x * (1 / (2 * Real.sqrt x))) * (1 + windowCardyRelative c x) +
        windowCardyDensity c x * deriv (windowCardyRelative c) x) x := by
    have h1 := hcdd.mul ((hrd.hasDerivAt).const_add 1)
    unfold windowPhysicalWeight
    exact h1
  refine ⟨?_, ?_, ?_⟩
  · rw [hpwd.deriv]; exact hpwd
  · unfold windowPhysicalWeight
    rw [abs_mul, abs_of_nonneg hcdn]
    have : |1 + windowCardyRelative c x| ≤ 2 := by
      have := abs_le.mp hrCr.1
      rw [abs_le]; constructor <;> linarith only [this.1, this.2]
    calc windowCardyDensity c x * |1 + windowCardyRelative c x| ≤ (A * c ^ (-(1 / 3) : ℝ)) * 2 :=
          mul_le_mul hcdb this (abs_nonneg _) (by positivity)
      _ = 2 * A * c ^ (-(1 / 3) : ℝ) := by ring
  · rw [hpwd.deriv]
    have h1 : |kc * (q' * Real.sqrt x + Qfun x * (1 / (2 * Real.sqrt x))) * (1 + windowCardyRelative c x)| ≤
        (D * c ^ (-(1 / 3) : ℝ)) * 2 := by
      rw [abs_mul]
      have : |1 + windowCardyRelative c x| ≤ 2 := by
        have := abs_le.mp hrCr.1
        rw [abs_le]; constructor <;> linarith only [this.1, this.2]
      exact mul_le_mul hcd'b this (abs_nonneg _) (by positivity)
    have h2 : |windowCardyDensity c x * deriv (windowCardyRelative c) x| ≤ (A * c ^ (-(1 / 3) : ℝ)) * 1 := by
      rw [abs_mul, abs_of_nonneg hcdn]
      exact mul_le_mul hcdb hrCr.2 (abs_nonneg _) (by positivity)
    have := abs_add_le (kc * (q' * Real.sqrt x + Qfun x * (1 / (2 * Real.sqrt x))) * (1 + windowCardyRelative c x))
      (windowCardyDensity c x * deriv (windowCardyRelative c) x)
    nlinarith only [this, h1, h2]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPw.pw_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pw_jets

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5HatPw
