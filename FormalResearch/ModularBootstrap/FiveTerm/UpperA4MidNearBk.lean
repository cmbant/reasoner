module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Mid0
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4DerivK
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidMono
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidArith

/-!
# FIVE-U assembly A4, Mid cells (near `N`): the height bracket and `Υ`

* `near_Bk` : with `Bk = r_n (1 + C_buf ε_b) - q_n`, `ε_b = c^{-1} log c / 4`, `Υ_n (r_n - q_n) - R/(1+ε_tip) ≤ 6 c^{-1} log c`
  (`mid0_le_II`), `R ≥ R_min`, `C_buf ≥ 12/R_min`, `0 < Υ_n ≤ 2`, `0 ≤ r_n ≤ R`: `Υ_n Bk ≤ coshm1II(χ̃_n) = R/(1+ε_tip) + C_buf R c^{-1} log c`;
* `ups_le_two`: `0 < Υ_k(x) ≤ 2` for `x ∈ [ξ_*, ξ_* + r]`, `c ≥ c_1`.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearBk

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped

theorem near_Bk {Ups rn qn R Rt Cb Rmin cl : ℝ} (hU0 : 0 < Ups) (hU2 : Ups ≤ 2) (hrn0 : 0 ≤ rn) (hrn : rn ≤ R)
    (hRmin : 0 < Rmin) (hR : Rmin ≤ R) (hCb : 12 / Rmin ≤ Cb) (hcl : 0 ≤ cl)
    (hmid : Ups * (rn - qn) - Rt ≤ 6 * cl) :
    Ups * (rn * (1 + Cb * (cl / 4)) - qn) ≤ Rt + Cb * R * cl := by
  have h12 : 12 ≤ Cb * Rmin := by
    rw [div_le_iff₀ hRmin] at hCb; linarith only [hCb]
  have hCb0 : 0 ≤ Cb := by
    by_contra h; push Not at h
    have : 12 / Rmin > 0 := by positivity
    linarith
  have h1 : Ups * (rn * (1 + Cb * (cl / 4)) - qn) = Ups * (rn - qn) + Ups * (Cb * rn * (cl / 4)) := by ring
  have h2 : Ups * (Cb * rn * (cl / 4)) ≤ 2 * (Cb * R * (cl / 4)) := by
    have : Cb * rn * (cl / 4) ≤ Cb * R * (cl / 4) := by
      have := mul_le_mul_of_nonneg_left hrn hCb0
      nlinarith only [this, hcl]
    have h3 := mul_le_mul hU2 this (by positivity) (by norm_num)
    exact h3
  have h4 : 6 * cl ≤ Cb * R * cl / 2 := by
    have : 12 ≤ Cb * R := le_trans h12 (mul_le_mul_of_nonneg_left hR hCb0)
    nlinarith only [this, hcl]
  nlinarith only [h1, h2, h4, hmid, hcl]


theorem ups_le_two : ∃ r : ℝ, 0 < r ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x : ℝ, x ∈ Icc xiStar (xiStar + r) →
    ∀ k : ℕ, 2 ≤ k → 0 < Upsilon c x k ∧ Upsilon c x k ≤ 2 := by
  obtain ⟨r, hr, C, hC, hL⟩ := UpperA4DerivK.derivK_lip
  set Mg : ℝ := |deriv (fun z => langerK xiStar z) xiStar| + C * r with hMg
  have hMg0 : 0 ≤ Mg := by positivity
  have hκ := kappaComb_pos
  have ha1 : 0 < |airyZero 1| := abs_pos.2 (airyZero_neg 1).ne
  obtain ⟨c1, hc1, hl⟩ := UpperE1.lam_le_of_large (show 0 < Real.log 2 / ((|airyZero 1| / kappaComb) * (Mg + 1)) by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity)
  refine ⟨r, hr, c1, hc1, fun c hc x hx k hk => ?_⟩
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 < lam c := UpperE7.lam_pos' hc0
  have hlc := hl c hc
  have hg : |deriv (fun z => langerK x z) xiStar| ≤ Mg := by
    have h1 := hL x hx xiStar ⟨le_rfl, by linarith [hr]⟩
    have h2 : |x - xiStar| ≤ r := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
    have h3 : |deriv (fun z => langerK x z) xiStar - deriv (fun z => langerK xiStar z) xiStar| ≤ C * r :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hC)
    have := abs_sub_abs_le_abs_sub (deriv (fun z => langerK x z) xiStar) (deriv (fun z => langerK xiStar z) xiStar)
    rw [hMg]; linarith only [this, h3]
  have hk1 : |airyZero 1| < |airyZero k| := by
    have h1 : airyZero k < airyZero 1 := airyZero_lt_of_lt le_rfl (by omega)
    rw [abs_of_neg (airyZero_neg 1), abs_of_neg (airyZero_neg k)]; linarith
  have hpos : 0 < 1 - |airyZero 1| / |airyZero k| := by
    rw [sub_pos, div_lt_one (lt_trans ha1 hk1)]; exact hk1
  have hle1 : 1 - |airyZero 1| / |airyZero k| ≤ 1 := by
    have : 0 ≤ |airyZero 1| / |airyZero k| := by positivity
    linarith
  unfold Upsilon
  refine ⟨mul_pos hpos (Real.exp_pos _), ?_⟩
  have hexp : Real.exp (|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar) ≤ 2 := by
    have h1 : |airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar ≤ Real.log 2 := by
      have h2 : |airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar ≤
          |airyZero 1| * lam c / kappaComb * Mg := by
        apply mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hg) (by positivity)
      have h3 : |airyZero 1| * lam c / kappaComb * Mg ≤ Real.log 2 := by
        have h4 : lam c * ((|airyZero 1| / kappaComb) * (Mg + 1)) ≤ Real.log 2 := by
          have := (le_div_iff₀ (by positivity : 0 < (|airyZero 1| / kappaComb) * (Mg + 1))).1 hlc
          exact this
        have h5 : |airyZero 1| * lam c / kappaComb * Mg ≤ lam c * ((|airyZero 1| / kappaComb) * (Mg + 1)) := by
          have e : |airyZero 1| * lam c / kappaComb * Mg = lam c * ((|airyZero 1| / kappaComb) * Mg) := by ring
          rw [e]
          apply mul_le_mul_of_nonneg_left _ hlam0.le
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith only [h4, h5]
      linarith only [h2, h3]
    calc Real.exp _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h1
      _ = 2 := Real.exp_log (by norm_num)
  have := mul_le_mul hle1 hexp (Real.exp_pos _).le (by norm_num)
  linarith only [this]


/-- **`ϑ = Υ_n(χ̃_n)/Υ_n(x)`** is `1 + O(|x - χ̃_n|)`. -/
theorem theta_bound : ∃ r Kθ : ℝ, 0 < r ∧ 0 ≤ Kθ ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x y : ℝ,
    x ∈ Icc xiStar (xiStar + r) → y ∈ Icc xiStar (xiStar + r) → ∀ k : ℕ, 2 ≤ k →
      |Upsilon c y k / Upsilon c x k - 1| ≤ Kθ * |x - y| := by
  obtain ⟨r, hr, C, hC, hL⟩ := UpperA4DerivK.derivK_lip
  have hκ := kappaComb_pos
  have ha1 : 0 < |airyZero 1| := abs_pos.2 (airyZero_neg 1).ne
  obtain ⟨c1, hc1, hl⟩ := UpperE1.lam_le_of_large (show 0 < 1 / ((|airyZero 1| / kappaComb) * (C * r + 1)) by positivity)
  obtain ⟨c2, hc2, hl2⟩ := UpperE1.lam_le_of_large (show (0 : ℝ) < 1 by norm_num)
  refine ⟨r, 3 * (|airyZero 1| / kappaComb * C), hr, by positivity, max c1 c2, le_trans hc1 (le_max_left _ _),
    fun c hc x y hx hy k hk => ?_⟩
  have hc0 : 0 < c := by linarith [le_max_left c1 c2, le_trans hc1 (le_max_left c1 c2)]
  have hlam0 : 0 < lam c := UpperE7.lam_pos' hc0
  have hlc := hl c ((le_max_left _ _).trans hc)
  have hlam1 : lam c ≤ 1 := hl2 c ((le_max_right _ _).trans hc)
  have hk1 : |airyZero 1| < |airyZero k| := by
    have h1 : airyZero k < airyZero 1 := airyZero_lt_of_lt le_rfl (by omega)
    rw [abs_of_neg (airyZero_neg 1), abs_of_neg (airyZero_neg k)]; linarith
  have hpos : 0 < 1 - |airyZero 1| / |airyZero k| := by
    rw [sub_pos, div_lt_one (lt_trans ha1 hk1)]; exact hk1
  set gx := deriv (fun z => langerK x z) xiStar with hgx
  set gy := deriv (fun z => langerK y z) xiStar with hgy
  have hg : |gy - gx| ≤ C * |x - y| := by
    have := hL y hy x hx
    rw [abs_sub_comm y x] at this; exact this
  set t : ℝ := |airyZero 1| * lam c / kappaComb * gy - |airyZero 1| * lam c / kappaComb * gx with ht
  have hxy : |x - y| ≤ r := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have ht1 : |t| ≤ |airyZero 1| / kappaComb * C * |x - y| * lam c := by
    have : t = |airyZero 1| * lam c / kappaComb * (gy - gx) := by rw [ht]; ring
    rw [this, abs_mul, abs_of_pos (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hg (show 0 ≤ |airyZero 1| * lam c / kappaComb by positivity)
    calc |airyZero 1| * lam c / kappaComb * |gy - gx| ≤ |airyZero 1| * lam c / kappaComb * (C * |x - y|) := h1
      _ = _ := by ring
  have ht2 : |t| ≤ 1 := by
    have h1 : lam c * ((|airyZero 1| / kappaComb) * (C * r + 1)) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : 0 < (|airyZero 1| / kappaComb) * (C * r + 1))).1 hlc
      exact this
    have h2 : |airyZero 1| / kappaComb * C * |x - y| * lam c ≤ lam c * ((|airyZero 1| / kappaComb) * (C * r + 1)) := by
      have : C * |x - y| ≤ C * r + 1 := by nlinarith only [mul_le_mul_of_nonneg_left hxy hC]
      have h3 := mul_le_mul_of_nonneg_left this (show 0 ≤ |airyZero 1| / kappaComb by positivity)
      nlinarith only [h3, hlam0]
    linarith only [ht1, h2, h1]
  have hrat : Upsilon c y k / Upsilon c x k = Real.exp t := by
    have e1 : Upsilon c y k = (1 - |airyZero 1| / |airyZero k|) *
        Real.exp (|airyZero 1| * lam c / kappaComb * gy) := rfl
    have e2 : Upsilon c x k = (1 - |airyZero 1| / |airyZero k|) *
        Real.exp (|airyZero 1| * lam c / kappaComb * gx) := rfl
    rw [e1, e2, ht, Real.exp_sub]
    field_simp
  rw [hrat]
  have h3 := UpperA4MidArith.theta_close ht2
  refine h3.trans ?_
  nlinarith only [ht1, hlam1, mul_nonneg (show 0 ≤ |airyZero 1| / kappaComb * C by positivity) (abs_nonneg (x - y)), hlam0]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearBk.near_Bk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms near_Bk

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearBk.ups_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ups_le_two

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearBk.theta_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theta_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNearBk
