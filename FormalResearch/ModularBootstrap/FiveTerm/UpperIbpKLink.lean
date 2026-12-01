module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperGamma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperAmpLimit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCpreSmooth

/-!
# The `k`-link: `C_pre^{(k_x)}` and `C_pre^{(c)}` differ by `O(1/c)` (`cts:regI-vdC`; `E4`)

**Proved.**  `E4`'s `C_pre` is `cpreExp δ c c F ψt` (the explicit amplitude with Hankel parameter `k = c`), whereas the Hankel
identity of `upperCfu_hankel_of_e1_e2` carries `k_x = 4π c x / 3` inside `1 + ε_H(k b)`.  The parameter `k` enters `ampB` only
through the factor `1 + ε_H(k b̄)`, `b̄ = conj V(s, a) + i/2`, with `‖ε_H(k b̄)‖ ≤ 1/k` (`norm_hankelEps_le`).  Hence

* `ampB_k_close`: `‖ampB δ k F ψ s a - ampB δ k' F ψ s a‖ ≤ C e^{M + Ψ r}(1/k + 1/k')` on `‖s‖, ‖a‖ < r`;
* `gammaFun_k_close`: the same for `Γ(a) = B_e(-â; a)` on `‖a‖ < gammaRad r`;
* `cpreExp_k_close`: `|cpreExp δ k c F ψt x - cpreExp δ k' c F ψt x| ≤ 2√(2/(3x)) C e^{M+Ψ r}(1/k + 1/k')` whenever `a(x)` is real and in the disc.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.EvenOddSplit FormalResearch.ModularBootstrap.Upper.Hankel

/-- **`k` enters `ampB` only through `1 + ε_H`.**  Class: proved. -/
theorem ampB_k_close : ∃ r δ₀ C : ℝ, 0 < r ∧ 0 < δ₀ ∧ 0 < C ∧
    ∀ (δ k k' M Ψ : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k → 0 < k' →
      (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) → (∀ a ∈ ball (0 : ℂ) r, ‖ψ a‖ ≤ Ψ) →
      ∀ s a : ℂ, ‖s‖ < r → ‖a‖ < r →
        ‖ampB δ k F ψ s a - ampB δ k' F ψ s a‖ ≤ C * Real.exp (M + Ψ * r) * (1 / k + 1 / k') := by
  obtain ⟨r₁, δ₁, C₁, hr₁, hδ₁, -, hC₁, hroot⟩ := regRoot_explicit
  obtain ⟨R₂, Dmax, hR₂, hDmax, hchart⟩ := exists_ampChart
  obtain ⟨M0, hM0⟩ := exists_ampFix_bound
  set M0' : ℝ := max M0 1 with hM0'
  have hM0'' : ∀ b ∈ closedBall (Complex.I / 2) (1 / 32), ‖ampFix b‖ ≤ M0' := fun b hb =>
    (hM0 b hb).trans (le_max_left _ _)
  have hM0pos : 0 < M0' := lt_max_of_lt_right one_pos
  refine ⟨min r₁ R₂, δ₁, C₁ * M0' * Dmax, lt_min hr₁ hR₂, hδ₁, by positivity, ?_⟩
  intro δ k k' M Ψ F ψ hδ hδδ hk hk' hFb hψb s a hs ha
  have hsr₁ : ‖s‖ < r₁ := hs.trans_le (min_le_left _ _)
  have har₁ : ‖a‖ < r₁ := ha.trans_le (min_le_left _ _)
  have hsR₂ : ‖s‖ < R₂ := hs.trans_le (min_le_right _ _)
  have haR₂ : ‖a‖ < R₂ := ha.trans_le (min_le_right _ _)
  have hp : ‖(s, a)‖ < R₂ := by rw [Prod.norm_def, max_lt_iff]; exact ⟨hsR₂, haR₂⟩
  obtain ⟨hVn, -, -, hDn⟩ := hchart (s, a) hp
  obtain ⟨-, -, hRC, -, -, -, -⟩ := hroot δ hδ hδδ s a hsr₁ har₁
  have hmemb := mem_ball_of_conj_chart hVn
  set bb : ℂ := starRingEnd ℂ (virV s a) + Complex.I / 2 with hbb
  have hbim : 15 / 32 ≤ bb.im := im_pos_of_mem_ball' hmemb
  have h0b : ‖smoothAmp0 bb‖ ≤ M0' := by
    rw [smoothAmp0, norm_mul]
    calc ‖ampFix bb‖ * ‖bb ^ (1 / 2 : ℂ)‖ ≤ M0' * 1 :=
          mul_le_mul (hM0'' _ (ball_subset_closedBall hmemb)) (norm_cpow_half_le_one' hmemb) (norm_nonneg _) hM0pos.le
      _ = M0' := mul_one _
  have hε : ∀ κ : ℝ, 0 < κ → ‖hankelEps ((κ : ℂ) * bb)‖ ≤ 1 / κ := by
    intro κ hκ
    have hkb : 0 < ((κ : ℂ) * bb).im := by
      rw [Complex.im_ofReal_mul]; exact mul_pos hκ (by linarith)
    refine (norm_hankelEps_le hkb).trans ?_
    have hnb : 15 / 32 ≤ ‖bb‖ := hbim.trans (Complex.im_le_norm _)
    have hkn : ‖(κ : ℂ) * bb‖ = κ * ‖bb‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le]
    rw [hkn, div_le_div_iff₀ (by positivity) hκ]
    nlinarith only [hnb, hκ]
  have hexF : ‖Complex.exp (F bb)‖ ≤ Real.exp M := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hFb bb hmemb))
  have hYY : ‖starRingEnd ℂ (smoothAmp F k bb) - starRingEnd ℂ (smoothAmp F k' bb)‖ ≤
      M0' * Real.exp M * (1 / k + 1 / k') := by
    rw [← map_sub, Complex.norm_conj, smoothAmp_eq_smoothAmp0, smoothAmp_eq_smoothAmp0]
    have e : smoothAmp0 bb * Complex.exp (F bb) * (1 + hankelEps ((k : ℂ) * bb)) -
        smoothAmp0 bb * Complex.exp (F bb) * (1 + hankelEps ((k' : ℂ) * bb)) =
        smoothAmp0 bb * Complex.exp (F bb) * (hankelEps ((k : ℂ) * bb) - hankelEps ((k' : ℂ) * bb)) := by ring
    rw [e, norm_mul, norm_mul]
    have h2 : ‖hankelEps ((k : ℂ) * bb) - hankelEps ((k' : ℂ) * bb)‖ ≤ 1 / k + 1 / k' :=
      (norm_sub_le _ _).trans (add_le_add (hε k hk) (hε k' hk'))
    exact mul_le_mul (mul_le_mul h0b hexF (norm_nonneg _) hM0pos.le) h2 (norm_nonneg _) (by positivity)
  have haball : a ∈ ball (0 : ℂ) (min r₁ R₂) := mem_ball_zero_iff.mpr ha
  have hΨ : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self (lt_min hr₁ hR₂)))
  have hEb : ‖Complex.exp (-(Complex.I * ψ a * s))‖ ≤ Real.exp (Ψ * min r₁ R₂) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc (-(Complex.I * ψ a * s)).re ≤ ‖-(Complex.I * ψ a * s)‖ := Complex.re_le_norm _
      _ = ‖ψ a‖ * ‖s‖ := by rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul]
      _ ≤ Ψ * min r₁ R₂ := mul_le_mul (hψb a haball) hs.le (norm_nonneg _) hΨ
  have hdec : ampB δ k F ψ s a - ampB δ k' F ψ s a = regR δ s a *
      (starRingEnd ℂ (smoothAmp F k bb) - starRingEnd ℂ (smoothAmp F k' bb)) *
        deriv (fun t => virV t a) s * Complex.exp (-(Complex.I * ψ a * s)) := by
    unfold ampB; rw [← hbb]; ring
  have hDv : ‖deriv (fun t => virV t a) s‖ ≤ Dmax := hDn.le
  have hC0 : 0 ≤ C₁ := hC₁.le
  calc ‖ampB δ k F ψ s a - ampB δ k' F ψ s a‖
      = ‖regR δ s a‖ * ‖starRingEnd ℂ (smoothAmp F k bb) - starRingEnd ℂ (smoothAmp F k' bb)‖ *
          ‖deriv (fun t => virV t a) s‖ * ‖Complex.exp (-(Complex.I * ψ a * s))‖ := by
        rw [hdec]; simp only [norm_mul]
    _ ≤ C₁ * (M0' * Real.exp M * (1 / k + 1 / k')) * Dmax * Real.exp (Ψ * min r₁ R₂) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul hRC hYY (norm_nonneg _) hC0) hDv (norm_nonneg _) (by positivity))
          hEb (norm_nonneg _) (by positivity)
    _ = C₁ * M0' * Dmax * Real.exp (M + Ψ * min r₁ R₂) * (1 / k + 1 / k') := by
        rw [Real.exp_add]; ring

/-- **`Γ` depends on `k` only through `O(1/k)`.**  Class: proved. -/
theorem gammaFun_k_close : ∃ r δ₀ C : ℝ, 0 < r ∧ 0 < δ₀ ∧ 0 < C ∧
    ∀ (δ k k' M Ψ c : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k → 0 < k' → 0 < c → Ψ ≤ c * gammaRad r →
      (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
      ∀ a ∈ ball (0 : ℂ) (gammaRad r),
        ‖gammaFun δ k c F ψt a - gammaFun δ k' c F ψt a‖ ≤ C * Real.exp (M + Ψ * r) * (1 / k + 1 / k') := by
  obtain ⟨r, δ₀, C, hr, hδ₀, hC, hcl⟩ := ampB_k_close
  refine ⟨r, δ₀, C, hr, hδ₀, hC, ?_⟩
  intro δ k k' M Ψ c F ψt hδ hδδ hk hk' hc hΨc hFb hψb a ha
  have hra4 : gammaRad r ≤ r / 4 := gammaRad_le_quarter r
  have hra32 : gammaRad r ≤ r ^ 2 / 32 := gammaRad_le_sq r
  have hra0 : 0 < gammaRad r := gammaRad_pos hr
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by rw [hρ]; linarith
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hψb 0 (mem_ball_self hr))
  have ha' : ‖a‖ < gammaRad r := mem_ball_zero_iff.mp ha
  have har : a ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr (by linarith)
  have hq : -(a + ψt a / (c : ℂ)) ∈ ball (0 : ℂ) (ρ ^ 2) := by
    rw [mem_ball_zero_iff]
    have h1 : ‖ψt a / (c : ℂ)‖ ≤ gammaRad r := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
      calc ‖ψt a‖ / c ≤ Ψ / c := div_le_div_of_nonneg_right (hψb a har) hc.le
        _ ≤ gammaRad r := by rw [div_le_iff₀ hc]; linarith
    calc ‖-(a + ψt a / (c : ℂ))‖ = ‖a + ψt a / (c : ℂ)‖ := norm_neg _
      _ ≤ ‖a‖ + ‖ψt a / (c : ℂ)‖ := norm_add_le _ _
      _ < gammaRad r + gammaRad r := add_lt_add_of_lt_of_le ha' h1
      _ ≤ ρ ^ 2 := by rw [hρ]; nlinarith only [hra32]
  have hM : ∀ w ∈ ball (0 : ℂ) ρ, ‖ampB δ k F ψt w a - ampB δ k' F ψt w a‖ ≤
      C * Real.exp (M + Ψ * r) * (1 / k + 1 / k') := fun w hw =>
    hcl δ k k' M Ψ F ψt hδ hδδ hk hk' hFb hψb w a (lt_trans (mem_ball_zero_iff.mp hw) hρr) (by linarith)
  have := norm_evenPart_le (h := fun w => ampB δ k F ψt w a - ampB δ k' F ψt w a) hρ0 hM hq
  have e : evenPart (fun w => ampB δ k F ψt w a - ampB δ k' F ψt w a) (-(a + ψt a / (c : ℂ))) =
      gammaFun δ k c F ψt a - gammaFun δ k' c F ψt a := by
    unfold gammaFun evenPart evenKernel; ring
  rwa [e] at this

/-- **`C_pre^{(k)} - C_pre^{(k')} = O(1/k + 1/k')`.**  Class: proved.  With `a = a(x)` real and in the disc,
`|cpreExp δ k c F ψt x - cpreExp δ k' c F ψt x| ≤ 2√(2/(3x)) C e^{M+Ψ r} (1/k + 1/k')`. -/
theorem cpreExp_k_close : ∃ r δ₀ C : ℝ, 0 < r ∧ 0 < δ₀ ∧ 0 < C ∧
    ∀ (δ k k' M Ψ c x : ℝ) (F ψt : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k → 0 < k' → 0 < c → Ψ ≤ c * gammaRad r →
      (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) → (∀ a ∈ ball (0 : ℂ) r, ‖ψt a‖ ≤ Ψ) →
      |aOfX x| < gammaRad r →
        |cpreExp δ k c F ψt x - cpreExp δ k' c F ψt x| ≤
          cpreScale x * (C * Real.exp (M + Ψ * r) * (1 / k + 1 / k')) := by
  obtain ⟨r, δ₀, C, hr, hδ₀, hC, hcl⟩ := gammaFun_k_close
  refine ⟨r, δ₀, C, hr, hδ₀, hC, fun δ k k' M Ψ c x F ψt hδ hδδ hk hk' hc hΨc hFb hψb hax => ?_⟩
  have h := hcl δ k k' M Ψ c F ψt hδ hδδ hk hk' hc hΨc hFb hψb ((aOfX x : ℝ) : ℂ)
    (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hax)
  unfold cpreExp
  rw [← mul_sub, abs_mul]
  have hs : 0 ≤ cpreScale x := by unfold cpreScale; positivity
  rw [abs_of_nonneg hs]
  refine mul_le_mul_of_nonneg_left ?_ hs
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampB_k_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampB_k_close

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.gammaFun_k_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gammaFun_k_close

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.cpreExp_k_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cpreExp_k_close

end FormalResearch.ModularBootstrap.FiveTerm
