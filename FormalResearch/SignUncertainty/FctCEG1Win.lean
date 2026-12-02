/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWg1Win
public import FormalResearch.SignUncertainty.FctWg1CEAdmiss
public import FormalResearch.SignUncertainty.CtOuterTaylor
public import FormalResearch.SignUncertainty.UctSeedWindowY

/-!
# Fixed Airy window for the CE `g_1` seed (`fct:hg1-ce-win`)

The CE single profile `ctWg1K .ce ε c = T̃_1(c_s c^{1/3} ·) · ceR c` (`ctWg1K_ce_eq`) has line-`ς`-rescaled symbol
`T̃_1(c_s w) · ceR c (ς w)` with `ς = c^{-1/3}`.  The holomorphic factor satisfies
`ceR c ζ = e^{-λ_- ζ} + O(|ζ|² + 1/c)` on `|ζ| ≤ 1/4`, `λ_- = θ_-'(0) + 1/2` (`seedLam (-1)`): the germ `ζ² H_CE` is
even, `H_0'(0) = θ_-'(0) + 1`, and `(1-ζ)^{-1/2}` has log-derivative `1/2`.  Hence the abstract window lemma
`normDensity_window_of_symbol` gives `ctWg1K_ce_win_bound`.

Class: proved.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

/-- The germ `ζ² H_CE` is even. -/
lemma ceGerm_neg (ζ : ℂ) : ceGerm (-ζ) = ceGerm ζ := by
  by_cases h0 : ζ = 0
  · subst h0; simp
  · have h0' : -ζ ≠ 0 := neg_ne_zero.mpr h0
    rw [← sq_mul_uctHCE_eq h0, ← sq_mul_uctHCE_eq h0']
    unfold uctHCE
    have hs : Complex.sin (π * -ζ / 2) = -Complex.sin (π * ζ / 2) := by rw [mul_neg, neg_div, Complex.sin_neg]
    rw [hs, neg_sq, neg_sq]

lemma deriv_ceGerm_zero : deriv ceGerm 0 = 0 := by
  have hd : DifferentiableAt ℂ ceGerm 0 :=
    ceGerm_differentiableOn.differentiableAt (ball_mem_nhds _ one_pos)
  have h1 : deriv (fun z : ℂ => ceGerm (-z)) 0 = -deriv ceGerm (-0) := deriv_comp_neg ceGerm 0
  have h2 : (fun z : ℂ => ceGerm (-z)) = ceGerm := funext ceGerm_neg
  rw [h2, neg_zero] at h1
  linear_combination (1 / 2 : ℂ) * h1

/-- The `c`-free holomorphic factor `F(ζ) = ceGerm(ζ) e^{-H_0(ζ)} (1-ζ)^{-1/2}`. -/
noncomputable def ceF (ζ : ℂ) : ℂ := ceGerm ζ * Complex.exp (-H0 ζ) * (1 - ζ) ^ (-(1 / 2 : ℂ))

lemma ceF_differentiableOn : DifferentiableOn ℂ ceF (ball (0 : ℂ) (1 / 2)) := by
  have hG : DifferentiableOn ℂ ceGerm (ball (0 : ℂ) (1 / 2)) :=
    ceGerm_differentiableOn.mono (ball_subset_ball (by norm_num))
  have hP : DifferentiableOn ℂ (fun ζ : ℂ => (1 - ζ) ^ (-(1 / 2 : ℂ))) (ball (0 : ℂ) (1 / 2)) :=
    DifferentiableOn.cpow (differentiableOn_const _ |>.sub differentiableOn_id) (differentiableOn_const _)
      fun ζ hζ => by
        have h2 : ‖ζ‖ < 1 / 2 := by simpa using hζ
        have := Complex.re_le_norm ζ
        exact Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  exact (hG.mul differentiableOn_H0.neg.cexp).mul hP

lemma ceF_zero : ceF 0 = 1 := by simp [ceF, ceGerm_zero, H0_zero]

lemma deriv_H0_zero_real : deriv H0 0 = (((deriv H0 0).re : ℝ) : ℂ) := by
  rw [deriv_H0_zero, integral_complex_ofReal]
  simp [Complex.ofReal_re]

/-- `F'(0) = -λ_-`, `λ_- = θ_-'(0) + 1/2`. -/
lemma deriv_ceF_zero : deriv ceF 0 = -((seedLam (-1) : ℝ) : ℂ) := by
  have hmem : ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (by norm_num)
  have hG : HasDerivAt ceGerm 0 0 := by
    have := (ceGerm_differentiableOn.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    rwa [deriv_ceGerm_zero] at this
  have hH : HasDerivAt H0 (deriv H0 0) 0 :=
    (differentiableOn_H0.differentiableAt hmem).hasDerivAt
  have hE := (hH.neg).cexp
  have hP : HasDerivAt (fun ζ : ℂ => (1 - ζ) ^ (-(1 / 2 : ℂ))) (1 / 2 : ℂ) 0 := by
    have h1 : HasDerivAt (fun ζ : ℂ => 1 - ζ) (-1) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
    have := h1.cpow_const (c := (-(1 / 2 : ℂ))) (by simp)
    refine this.congr_deriv ?_
    simp
  have hF := (hG.mul hE).mul hP
  have hF' : HasDerivAt ceF _ 0 := hF
  rw [hF'.deriv]
  simp only [Pi.neg_apply, Pi.mul_apply, H0_zero, ceGerm_zero, Complex.exp_zero, neg_zero, mul_one, one_mul,
    Complex.one_cpow, zero_add, sub_zero]
  rw [deriv_H0_zero_real]
  unfold seedLam
  rw [CtOuter.deriv_outerTheta_zero]
  simp only [show ((-1 : ℝ) = 1) = False from by norm_num, ite_false]
  push_cast
  ring


/-- **Expansion of the CE amplitude at the corner**: `ceR c ζ = e^{-λ_- ζ} + O(|ζ|² + 1/c)` on `|ζ| ≤ 1/4`, `Re ζ ≥ 0`,
`λ_- = seedLam (-1)`. -/
lemma ceR_expansion :
    ∃ c₂ C : ℝ, 4 ≤ c₂ ∧ 0 ≤ C ∧ ∀ {c : ℝ}, c₂ ≤ c → ∀ ζ : ℂ, 0 ≤ ζ.re → ‖ζ‖ ≤ 1 / 4 →
      ‖ceR c ζ - Complex.exp (-((seedLam (-1) : ℝ) : ℂ) * ζ)‖ ≤ C * (‖ζ‖ ^ 2 + 1 / c) := by
  set lam : ℂ := ((seedLam (-1) : ℝ) : ℂ) with hlam
  have hD : DifferentiableOn ℂ (fun ζ => ceF ζ - Complex.exp (-lam * ζ)) (ball (0 : ℂ) (1 / 2)) :=
    ceF_differentiableOn.sub (by fun_prop)
  have hder : deriv (fun ζ => ceF ζ - Complex.exp (-lam * ζ)) 0 = 0 := by
    have h1 : HasDerivAt ceF (deriv ceF 0) 0 :=
      (ceF_differentiableOn.differentiableAt (ball_mem_nhds _ (by norm_num))).hasDerivAt
    have h2 : HasDerivAt (fun ζ : ℂ => Complex.exp (-lam * ζ)) (Complex.exp (-lam * 0) * (-lam)) 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).const_mul (-lam)).cexp
      simpa using this
    have h3 : HasDerivAt (fun ζ : ℂ => ceF ζ - Complex.exp (-lam * ζ))
        (deriv ceF 0 - Complex.exp (-lam * 0) * (-lam)) 0 := h1.sub h2
    rw [h3.deriv, deriv_ceF_zero]
    simp only [mul_zero, Complex.exp_zero, one_mul, mul_neg, sub_neg_eq_add, hlam]
    ring
  obtain ⟨C₂, hC₂, hT⟩ := taylor2_of_holo (r := 1 / 2) (ρ := 1 / 4) (by norm_num) (by norm_num) hD
    (by simp [ceF_zero]) hder
  have hGc : ContinuousOn (fun ζ : ℂ => ceGerm ζ * Complex.exp (-H0 ζ)) (closedBall (0 : ℂ) (1 / 4)) := by
    have hG : DifferentiableOn ℂ ceGerm (ball (0 : ℂ) (1 / 2)) :=
      ceGerm_differentiableOn.mono (ball_subset_ball (by norm_num))
    exact ((hG.mul differentiableOn_H0.neg.cexp).continuousOn).mono
      (closedBall_subset_ball (by norm_num))
  obtain ⟨CG, hCG⟩ := (isCompact_closedBall (0 : ℂ) (1 / 4)).exists_bound_of_continuousOn hGc
  have hCG0 : 0 ≤ max CG 0 := le_max_right _ _
  refine ⟨4, C₂ + 2 * max CG 0, le_rfl, by positivity, fun {c} hc ζ h0 hζ => ?_⟩
  have hc0 : 0 < c := by linarith
  have hu : ‖(((1 / c : ℝ) : ℂ))‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_iff₀ hc0]; linarith
  set g : ℂ → ℂ := fun x => (x + 1 - ζ) ^ (-(1 / 2 : ℂ)) with hg
  have hre : ∀ x ∈ closedBall (0 : ℂ) (1 / 4), 1 / 2 ≤ (x + 1 - ζ).re := fun x hx => by
    have h1 := Complex.re_le_norm (-x)
    have h2 := Complex.re_le_norm ζ
    rw [mem_closedBall, dist_zero_right] at hx
    simp only [Complex.neg_re, norm_neg] at h1
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re]; linarith
  have hgd : ∀ x ∈ closedBall (0 : ℂ) (1 / 4), HasDerivAt g (-(1 / 2 : ℂ) * (x + 1 - ζ) ^ (-(1 / 2 : ℂ) - 1) * 1) x :=
    fun x hx => by
      have h1 : HasDerivAt (fun x : ℂ => x + 1 - ζ) 1 x := ((hasDerivAt_id x).add_const 1).sub_const ζ
      exact h1.cpow_const (c := -(1 / 2 : ℂ)) (Or.inl (lt_of_lt_of_le (by norm_num) (hre x hx)))
  have hgb : ∀ x ∈ closedBall (0 : ℂ) (1 / 4), ‖deriv g x‖ ≤ 2 := fun x hx => by
    rw [(hgd x hx).deriv]
    have hz0 : (x + 1 - ζ) ≠ 0 := fun h => by
      have := hre x hx; rw [h] at this; simp at this; linarith
    have hn : ‖(x + 1 - ζ) ^ (-(1 / 2 : ℂ) - 1)‖ ≤ 4 := by
      rw [norm_cpow_neg _ hz0 (-(3 / 2)) (-(1 / 2 : ℂ) - 1) (by push_cast; ring)]
      calc ‖x + 1 - ζ‖ ^ (-(3 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num)
              ((hre x hx).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) (by norm_num)
        _ = (2 : ℝ) ^ (3 / 2 : ℝ) := by
            rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    rw [mul_one, norm_mul]
    have : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by simp
    rw [this]; linarith [norm_nonneg ((x + 1 - ζ) ^ (-(1 / 2 : ℂ) - 1))]
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := closedBall (0 : ℂ) (1 / 4)) (C := 2)
    (fun x hx => (hgd x hx).differentiableAt) hgb (convex_closedBall _ _) (x := 0) (y := (((1 / c : ℝ) : ℂ)))
    (by simp) (by rw [mem_closedBall, dist_zero_right]; exact hu)
  rw [sub_zero] at hlip
  have hcl : ζ ∈ closedStrip := ⟨h0, by have := Complex.re_le_norm ζ; linarith⟩
  have hb : ζ ∈ ball (0 : ℂ) (1 / 2) := by rw [mem_ball_zero_iff]; linarith
  have hR : ceR c ζ = (ceGerm ζ * Complex.exp (-H0 ζ)) * g (((1 / c : ℝ) : ℂ)) := by
    rw [ceR_eq_ceR0 c hcl hb]; rfl
  have hF : ceF ζ = (ceGerm ζ * Complex.exp (-H0 ζ)) * g 0 := by
    simp only [ceF, hg, zero_add]
  have h1 : ‖ceR c ζ - ceF ζ‖ ≤ 2 * max CG 0 * (1 / c) := by
    rw [hR, hF, ← mul_sub, norm_mul]
    have hGn : ‖ceGerm ζ * Complex.exp (-H0 ζ)‖ ≤ max CG 0 :=
      (hCG ζ (by rw [mem_closedBall, dist_zero_right]; exact hζ)).trans (le_max_left _ _)
    have hnu : ‖(((1 / c : ℝ) : ℂ))‖ = 1 / c := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hnu] at hlip
    calc ‖ceGerm ζ * Complex.exp (-H0 ζ)‖ * ‖g (((1 / c : ℝ) : ℂ)) - g 0‖
        ≤ max CG 0 * (2 * (1 / c)) := mul_le_mul hGn hlip (norm_nonneg _) hCG0
      _ = 2 * max CG 0 * (1 / c) := by ring
  have h2 : ‖ceF ζ - Complex.exp (-lam * ζ)‖ ≤ C₂ * ‖ζ‖ ^ 2 := hT ζ hζ
  calc ‖ceR c ζ - Complex.exp (-lam * ζ)‖ = ‖(ceR c ζ - ceF ζ) + (ceF ζ - Complex.exp (-lam * ζ))‖ := by ring_nf
    _ ≤ ‖ceR c ζ - ceF ζ‖ + ‖ceF ζ - Complex.exp (-lam * ζ)‖ := norm_add_le _ _
    _ ≤ 2 * max CG 0 * (1 / c) + C₂ * ‖ζ‖ ^ 2 := add_le_add h1 h2
    _ ≤ _ := by nlinarith [sq_nonneg ‖ζ‖, show (0 : ℝ) ≤ 1 / c by positivity]


private lemma ctTg1_ceCs_bound : ∃ CT : ℝ, 0 ≤ CT ∧ ∀ w : ℂ, 0 ≤ w.re →
    ‖ctTg1 ((ceCs : ℂ) * w)‖ ≤ CT * (1 + |w.im|) ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨CT, hCT, hT⟩ := seedT_unif
  refine ⟨2 * CT, by positivity, fun w hw0 => ?_⟩
  have hre : 0 ≤ ((ceCs : ℂ) * w).re := by rw [re_mul_real]; exact mul_nonneg ceCs_pos.le hw0
  rw [ctTg1_eq_seedT_sub_re hre]
  calc ‖seedT 0 ((ceCs : ℂ) * w) - seedT 1 ((ceCs : ℂ) * w)‖
      ≤ ‖seedT 0 ((ceCs : ℂ) * w)‖ + ‖seedT 1 ((ceCs : ℂ) * w)‖ := norm_sub_le _ _
    _ ≤ CT * (1 + |w.im|) ^ (-(5 / 2 : ℝ)) + CT * (1 + |w.im|) ^ (-(5 / 2 : ℝ)) :=
        add_le_add (hT 0 le_rfl zero_le_one w hw0) (hT 1 zero_le_one le_rfl w hw0)
    _ = 2 * CT * (1 + |w.im|) ^ (-(5 / 2 : ℝ)) := by ring

/-- **`(fct:hg1-ce-win)`, fixed Airy window**: for `ε` arbitrary (the CE seed does not depend on it), `Sw : ℝ`,
`c ≥ c₀(Sw)` and `|hbS c ξ| ≤ Sw`, the normalised density of `ctWg1K .ce ε c` is the Airy profile `ceG1` at
`-β₁ S + β₁ (θ_-'(0)/π²) c^{-1/3}` up to `O(c^{-2/3})`; the prefactor `(1 + 1/c)^{-1/2}` of the corner value is absorbed
in the error. -/
theorem ctWg1K_ce_win_bound (Sw : ℝ) :
    ∃ c₀ C : ℝ, 64 ≤ c₀ ∧ 0 < C ∧ ∀ {ε c ξ : ℝ}, c₀ ≤ c → 0 < ξ → |hbS c ξ| ≤ Sw →
      |normDensity (ctWg1K .ce ε c) c ξ -
          ceK / ceCs * ceG1 (Special.airyZero 1)
            (-(ceBeta1 * hbS c ξ) + ceBeta1 * (deriv (outerTheta (-1)) 0 / Real.pi ^ 2) * liftEps c)| ≤
        C * c ^ (-(2 / 3 : ℝ)) := by
  obtain ⟨CT, hCT, hCTb⟩ := ctTg1_ceCs_bound
  obtain ⟨CR, hCR0, hCR⟩ := ceR_bound_unif
  obtain ⟨c₂, Cq, hc₂, hCq, hexp⟩ := ceR_expansion
  set A : ℝ → ℂ → ℂ := fun c ζ => ctTg1 ((seedScale c : ℂ) * ζ) * ceR c ζ with hA
  have hAeq : ∀ ε c : ℝ, ctWg1K .ce ε c = A c := fun ε c => funext (ctWg1K_ce_eq ε c)
  have hθ : seedLam (-1) - 1 / 2 = deriv (outerTheta (-1)) 0 := by unfold seedLam; ring
  have hsc : ∀ {c : ℝ}, 0 < c → ∀ w : ℂ, (seedScale c : ℂ) * ((liftEps c : ℂ) * w) = (ceCs : ℂ) * w := fun {c} hc w => by
    rw [← mul_assoc, ← Complex.ofReal_mul, seedScale_mul_liftEps hc]
  have hSy : ∃ c₁ CW : ℝ, 64 ≤ c₁ ∧ 0 < CW ∧ ∀ {c : ℝ}, c₁ ≤ c → ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 →
      ‖A c ((liftEps c : ℂ) * w)‖ ≤ CW * (1 + |w.im|) ^ (-(5 / 2 : ℝ)) := by
    refine ⟨64, CT * CR + 1, le_rfl, by positivity, fun {c} hc w hw0 hw1 => ?_⟩
    have hc0 : 0 < c := by linarith
    have hς0 : 0 ≤ liftEps c := (liftEps_pos hc0).le
    have hς14 : liftEps c ≤ 1 / 4 := liftEps_le_quarter hc
    have hre0 : 0 ≤ ((liftEps c : ℂ) * w).re := by rw [re_mul_real]; exact mul_nonneg hς0 hw0
    have hre1 : ((liftEps c : ℂ) * w).re ≤ 1 / 2 := by
      rw [re_mul_real]; nlinarith
    have hR := hCR hc0 _ hre0 hre1
    have hR' : ‖ceR c ((liftEps c : ℂ) * w)‖ ≤ CR := by
      refine hR.trans ?_
      have : (1 : ℝ) ≤ (1 + |((liftEps c : ℂ) * w).im|) ^ (2 : ℝ) := by
        apply Real.one_le_rpow (by linarith [abs_nonneg ((liftEps c : ℂ) * w).im]) (by norm_num)
      calc CR * (1 + |((liftEps c : ℂ) * w).im|) ^ (-(2 : ℝ)) ≤ CR * 1 := by
            gcongr
            rw [Real.rpow_neg (by linarith [abs_nonneg ((liftEps c : ℂ) * w).im])]
            exact inv_le_one_of_one_le₀ this
        _ = CR := mul_one _
    simp only [hA]
    rw [hsc hc0 w, norm_mul]
    calc ‖ctTg1 ((ceCs : ℂ) * w)‖ * ‖ceR c ((liftEps c : ℂ) * w)‖
        ≤ (CT * (1 + |w.im|) ^ (-(5 / 2 : ℝ))) * CR :=
          mul_le_mul (hCTb w hw0) hR' (norm_nonneg _) (by positivity)
      _ = (CT * CR) * (1 + |w.im|) ^ (-(5 / 2 : ℝ)) := by ring
      _ ≤ (CT * CR + 1) * (1 + |w.im|) ^ (-(5 / 2 : ℝ)) := by
          gcongr; linarith
  have hcont : ∀ {c : ℝ}, 0 < c → ContinuousOn (A c) {ζ : ℂ | 0 ≤ ζ.re ∧ ζ.re ≤ 1} := fun {c} hc => by
    have := (ctWg1K_ce_stripM1 0 hc).cont
    rwa [hAeq] at this
  have hdiffble : ∀ {c : ℝ}, 0 < c → DifferentiableOn ℂ (A c) {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 1} := fun {c} hc => by
    have := (ctWg1K_ce_stripM1 0 hc).hol
    rwa [hAeq] at this
  have hdiff : ∃ c₂ CD : ℝ, 32768 ≤ c₂ ∧ 0 ≤ CD ∧ ∀ {c : ℝ}, c₂ ≤ c → ∀ v : ℝ, liftEps c * (1 + |v|) ≤ 1 / 4 →
      ‖A c ((liftEps c : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I)) -
        Complex.exp (-((seedLam (-1) : ℝ) : ℂ) * ((liftEps c : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I))) *
          ctTg1 ((ceCs : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I))‖ ≤ CD * liftEps c ^ 2 := by
    refine ⟨max c₂ 32768, 2 * Cq * CT, le_max_right _ _, by positivity, fun {c} hc v hv => ?_⟩
    have hcc2 : c₂ ≤ c := (le_max_left _ _).trans hc
    have hc32 : 32768 ≤ c := (le_max_right _ _).trans hc
    have hc0 : 0 < c := by linarith
    set ς : ℝ := liftEps c
    have hς : 0 < ς := liftEps_pos hc0
    have hς1 : ς ≤ 1 / 32 := liftEps_le_of_large hc32
    have hcube : c * ς ^ 3 = 1 := by have := liftEps_cube_mul hc0; linarith
    set w : ℂ := (1 : ℂ) + (v : ℂ) * Complex.I with hw
    have hwre : w.re = 1 := by simp [w]
    have hwim : w.im = v := by simp [w]
    have hwn : ‖w‖ ≤ 1 + |v| := by
      calc ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖(v : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 1 + |v| := by simp
    have hζn : ‖(ς : ℂ) * w‖ ≤ ς * (1 + |v|) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hς]
      exact mul_le_mul_of_nonneg_left hwn hς.le
    have hζre : 0 ≤ ((ς : ℂ) * w).re := by rw [re_mul_real, hwre]; positivity
    have hqe := hexp hcc2 ((ς : ℂ) * w) hζre (hζn.trans hv)
    have hinvc : 1 / c = ς ^ 3 := by
      field_simp; linarith
    rw [hinvc] at hqe
    have h1v : 1 ≤ 1 + |v| := le_add_of_nonneg_right (abs_nonneg v)
    have hςn2 : ‖(ς : ℂ) * w‖ ^ 2 + ς ^ 3 ≤ 2 * ς ^ 2 * (1 + |v|) ^ 2 := by
      have h2 : ‖(ς : ℂ) * w‖ ^ 2 ≤ (ς * (1 + |v|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hζn 2
      have h3 : ς ^ 3 ≤ ς ^ 2 * (1 + |v|) ^ 2 := by
        have : ς ^ 3 ≤ ς ^ 2 := by nlinarith [sq_nonneg ς]
        nlinarith [sq_nonneg ς, one_le_pow₀ (n := 2) h1v]
      rw [mul_pow] at h2
      nlinarith
    have hdiff_eq : A c ((ς : ℂ) * w) - Complex.exp (-((seedLam (-1) : ℝ) : ℂ) * ((ς : ℂ) * w)) * ctTg1 ((ceCs : ℂ) * w) =
        (ceR c ((ς : ℂ) * w) - Complex.exp (-((seedLam (-1) : ℝ) : ℂ) * ((ς : ℂ) * w))) * ctTg1 ((ceCs : ℂ) * w) := by
      simp only [hA]; rw [hsc hc0 w]; ring
    have hG1w := hCTb w (by rw [hwre]; norm_num)
    rw [hwim] at hG1w
    show ‖A c ((ς : ℂ) * w) - _‖ ≤ _
    rw [hdiff_eq, norm_mul]
    have hsq := sq_mul_neg_rpow_le h1v
    calc ‖ceR c ((ς : ℂ) * w) - Complex.exp (-((seedLam (-1) : ℝ) : ℂ) * ((ς : ℂ) * w))‖ * ‖ctTg1 ((ceCs : ℂ) * w)‖
        ≤ (Cq * (2 * ς ^ 2 * (1 + |v|) ^ 2)) * (CT * (1 + |v|) ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul (hqe.trans (mul_le_mul_of_nonneg_left hςn2 hCq)) hG1w (norm_nonneg _) (by positivity)
      _ = (2 * Cq * CT) * ς ^ 2 * ((1 + |v|) ^ 2 * (1 + |v|) ^ (-(5 / 2 : ℝ))) := by ring
      _ ≤ (2 * Cq * CT) * ς ^ 2 * 1 := by gcongr
      _ = (2 * Cq * CT) * ς ^ 2 := mul_one _
  obtain ⟨c₀, C, hc₀, hC, h⟩ := normDensity_window_of_symbol A (seedLam (-1)) Sw hSy hcont hdiffble hdiff
  refine ⟨c₀, C, hc₀, hC, fun {ε c ξ} hc hξ hS => ?_⟩
  rw [hAeq, ← hθ]
  exact h hc hξ hS

/-- info: 'FormalResearch.SignUncertainty.ctWg1K_ce_win_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctWg1K_ce_win_bound

end FormalResearch.SignUncertainty
