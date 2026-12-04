module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPExt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartD4

/-! # A5 step (4a-i): the window chart `v = w + e(w)`

The shift of the hat chart is `e(w) = Ψ_δ(s w)/(c s)` (`s = λ/κ`, so `v̂ = κ σ̂ = w + e(w)` with `w = κ τ/λ`).  `chart_e` (abstract): a `C^2` function `ψ`
on `(-T, T)` with `|ψ|, |ψ'|, |ψ''|` bounded by `B0, B1, B2` on `|τ| < T/4` gives a **globally `C^2`** `e` agreeing with `ψ(s ·)/(c s)` on `|w| < R0 + 1`
(when `s (R0+1) < T/4`) and with `|e| ≤ B0/(c s)`, `|e'| ≤ B1/c`, `|e''| ≤ B2 s/c` on `|w| ≤ R0`.
`chart_e_psi`: the same for `ψ = psiDelta δ`, uniformly in `δ ∈ (0, 1/4)`, with absolute constants.
With `s = λ/κ ~ c^{-2/3}`: `e0 = B0/(c s) ~ c^{-1/3}`, `δ1 = B1/c`, `δ2 = B2 s/c ~ c^{-5/3}`.
Class: proved. -/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartE

open UpperA5FPExt UpperDesign

theorem chart_e {ψ : ℝ → ℝ} {T B0 B1 B2 s c R0 : ℝ} (hT : 0 < T) (hψ : ContDiffOn ℝ 2 ψ (Ioo (-T) T))
    (hb : ∀ τ : ℝ, |τ| < T / 4 → |ψ τ| ≤ B0 ∧ |deriv ψ τ| ≤ B1 ∧ |deriv (deriv ψ) τ| ≤ B2)
    (hs : 0 < s) (hc : 0 < c) (hR0 : 0 < R0) (hsR : s * (R0 + 1) < T / 4) :
    ∃ e : ℝ → ℝ, ContDiff ℝ 2 e ∧ (∀ w : ℝ, |w| < R0 + 1 → e w = ψ (s * w) / (c * s)) ∧
      ∀ w : ℝ, |w| ≤ R0 → |e w| ≤ B0 / (c * s) ∧ |deriv e w| ≤ B1 / c ∧ |deriv (deriv e) w| ≤ B2 * s / c := by
  set f : ℝ → ℝ := fun w => ψ (s * w) / (c * s) with hf
  have hlin : ∀ w : ℝ, |w| < T / s → s * w ∈ Ioo (-T) T := by
    intro w hw
    have : |s * w| < T := by
      rw [abs_mul, abs_of_pos hs]; rwa [lt_div_iff₀ hs, mul_comm] at hw
    exact ⟨(abs_lt.mp this).1, (abs_lt.mp this).2⟩
  have hfC : ContDiffOn ℝ 2 f (Ioo (-(T / s)) (T / s)) := by
    have h1 : ContDiffOn ℝ 2 (fun w => ψ (s * w)) (Ioo (-(T / s)) (T / s)) :=
      hψ.comp (contDiff_const.mul contDiff_id).contDiffOn (fun w hw => hlin w (abs_lt.mpr ⟨hw.1, hw.2⟩))
    exact h1.div_const _
  have hr1R : R0 + 1 < T / s := by
    rw [lt_div_iff₀ hs]; nlinarith only [hsR, hT, hs]
  obtain ⟨e, he, hee⟩ := smooth_ext (by linarith only [hR0] : (0 : ℝ) < R0 + 1) hr1R hfC
  refine ⟨e, he, fun w hw => by rw [hee w hw], fun w hw => ?_⟩
  have hw1 : |w| < R0 + 1 := by linarith only [hw]
  have hτ4 : |s * w| < T / 4 := by
    rw [abs_mul, abs_of_pos hs]; nlinarith only [hsR, hw, hs, abs_nonneg w]
  obtain ⟨ed1, ed2⟩ := ext_deriv hee hw1
  -- derivatives of f
  have hopen : IsOpen {y : ℝ | |y| < T / s} := isOpen_lt continuous_abs continuous_const
  have hdψ : ∀ y : ℝ, |y| < T / s → HasDerivAt ψ (deriv ψ (s * y)) (s * y) := by
    intro y hy
    have := hψ.differentiableOn (by norm_num) (s * y) (hlin y hy)
    exact (this.differentiableAt (Ioo_mem_nhds (hlin y hy).1 (hlin y hy).2)).hasDerivAt
  have hdf : ∀ y : ℝ, |y| < T / s → HasDerivAt f (deriv ψ (s * y) / c) y := by
    intro y hy
    have h1 := (hdψ y hy).comp y ((hasDerivAt_id y).const_mul s)
    have h2 := h1.div_const (c * s)
    refine h2.congr_deriv ?_
    field_simp
  have hdfeq : deriv f =ᶠ[𝓝 w] fun y => deriv ψ (s * y) / c := by
    have hw' : |w| < T / s := by linarith only [hw1, hr1R]
    filter_upwards [hopen.mem_nhds hw'] with y hy using (hdf y hy).deriv
  have hdψ' : HasDerivAt (deriv ψ) (deriv (deriv ψ) (s * w)) (s * w) := by
    have hd1 : ContDiffOn ℝ 1 (deriv ψ) (Ioo (-T) T) := hψ.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hw' : |w| < T / s := by linarith only [hw1, hr1R]
    have := hd1.differentiableOn (by norm_num) (s * w) (hlin w hw')
    exact (this.differentiableAt (Ioo_mem_nhds (hlin w hw').1 (hlin w hw').2)).hasDerivAt
  have hdd : HasDerivAt (fun y => deriv ψ (s * y) / c) (deriv (deriv ψ) (s * w) * s / c) w := by
    have h1 := hdψ'.comp w ((hasDerivAt_id w).const_mul s)
    have h2 := h1.div_const c
    refine h2.congr_deriv ?_
    simp
  have hf1 : deriv f w = deriv ψ (s * w) / c := (hdf w (by linarith only [hw1, hr1R])).deriv
  have hf2 : deriv (deriv f) w = deriv (deriv ψ) (s * w) * s / c := by
    rw [hdfeq.deriv_eq]; exact hdd.deriv
  obtain ⟨b0, b1, b2⟩ := hb (s * w) hτ4
  have hee' : e w = ψ (s * w) / (c * s) := hee w hw1
  refine ⟨?_, ?_, ?_⟩
  · rw [hee', abs_div, abs_of_pos (mul_pos hc hs)]
    exact div_le_div_of_nonneg_right b0 (mul_pos hc hs).le
  · rw [ed1, hf1, abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right b1 hc.le
  · rw [ed2, hf2, abs_div, abs_of_pos hc, abs_mul, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b2 hs.le) hc.le

/-- **The shift `e` for a tip chart `ψ`**, uniformly in `δ ∈ (0, 1/4)` with absolute constants, from the uniform Cauchy
bounds of `ψ δ` (`UpperE7.psiDelta_smooth`, `UpperE7.psiDeltaOf_smooth D`). -/
theorem chart_e_of_smooth {ψ : ℝ → ℝ → ℝ}
    (h : ∃ τ0 C : ℝ, 0 < τ0 ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ContDiffOn ℝ ⊤ (ψ δ) (Ioo (-τ0) τ0) ∧
        ∀ n : ℕ, ∀ τ : ℝ, |τ| < τ0 / 2 ^ n → |iteratedDeriv n (ψ δ) τ| ≤ UpperE7.cauchyConst C τ0 n) :
    ∃ τ0 B0 B1 B2 : ℝ, 0 < τ0 ∧ 0 < B0 ∧ 0 < B1 ∧ 0 < B2 ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    ∀ s c R0 : ℝ, 0 < s → 0 < c → 0 < R0 → s * (R0 + 1) < τ0 / 4 →
      ∃ e : ℝ → ℝ, ContDiff ℝ 2 e ∧ (∀ w : ℝ, |w| < R0 + 1 → e w = ψ δ (s * w) / (c * s)) ∧
        ∀ w : ℝ, |w| ≤ R0 → |e w| ≤ B0 / (c * s) ∧ |deriv e w| ≤ B1 / c ∧ |deriv (deriv e) w| ≤ B2 * s / c := by
  obtain ⟨τ0, C, hτ0, hC, h⟩ := h
  have hc0 : 0 < UpperE7.cauchyConst C τ0 0 := by simpa [UpperE7.cauchyConst] using hC
  have hc1 : 0 < UpperE7.cauchyConst C τ0 1 := by simp only [UpperE7.cauchyConst]; positivity
  have hc2 : 0 < UpperE7.cauchyConst C τ0 2 := by simp only [UpperE7.cauchyConst]; positivity
  refine ⟨τ0, UpperE7.cauchyConst C τ0 0, UpperE7.cauchyConst C τ0 1, UpperE7.cauchyConst C τ0 2, hτ0, hc0, hc1, hc2,
    fun δ hδ0 hδ1 s c R0 hs hc hR0 hsR => ?_⟩
  obtain ⟨hsm, hit⟩ := h δ hδ0 hδ1
  refine chart_e hτ0 (hsm.of_le (by simp)) ?_ hs hc hR0 hsR
  intro τ hτ
  have e0 := hit 0 τ (by simpa using lt_of_lt_of_le hτ (by linarith only [hτ0]))
  have e1 := hit 1 τ (by
    have : τ0 / 4 ≤ τ0 / 2 ^ 1 := by norm_num; linarith only [hτ0]
    exact lt_of_lt_of_le hτ (by simpa using this))
  have e2 := hit 2 τ (by
    have : τ0 / 4 = τ0 / 2 ^ 2 := by norm_num
    exact this ▸ hτ)
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at e0 e1
  have : iteratedDeriv 2 (ψ δ) = deriv (deriv (ψ δ)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [this] at e2
  exact ⟨e0, e1, e2⟩

/-- **The shift `e` for `psiDelta`**, uniformly in `δ ∈ (0, 1/4)` with absolute constants. -/
theorem chart_e_psi : ∃ τ0 B0 B1 B2 : ℝ, 0 < τ0 ∧ 0 < B0 ∧ 0 < B1 ∧ 0 < B2 ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    ∀ s c R0 : ℝ, 0 < s → 0 < c → 0 < R0 → s * (R0 + 1) < τ0 / 4 →
      ∃ e : ℝ → ℝ, ContDiff ℝ 2 e ∧ (∀ w : ℝ, |w| < R0 + 1 → e w = psiDelta δ (s * w) / (c * s)) ∧
        ∀ w : ℝ, |w| ≤ R0 → |e w| ≤ B0 / (c * s) ∧ |deriv e w| ≤ B1 / c ∧ |deriv (deriv e) w| ≤ B2 * s / c :=
  chart_e_of_smooth (ψ := psiDelta) UpperE7.psiDelta_smooth

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartE.chart_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_e

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartE.chart_e_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_e_of_smooth

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartE.chart_e_psi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_e_psi

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartE
