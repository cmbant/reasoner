/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatRatioNorm
public import FormalResearch.SignUncertainty.FctWarpMacIdRatio
public import FormalResearch.SignUncertainty.FctWarpMacIdLip
public import FormalResearch.SignUncertainty.FctTauA

/-!
# The `ĥ` macroscopic band: the saddle modulus against the datum `I_osc^{ĥ,D}` (`fct:hhat-mac`; component (D) of `main_ce`)

`hhatRatioA`: with `u = R̃(s) - θ₁⁻/c`, `τ = τ₀(u)`, `μ = c s² R̃'(s)` (`R̃ = farRt .ce`),
`(π |C_Ai|/4) c^{-1/2} · s ‖hhatMacAmp(s)‖ √(2π/μ) ≤ (1 + C c⁻¹)(1 + Δ_curv(τ)) c⁻¹ · e^{v(τ)} I_osc^{ĥ}(u)`,
i.e. the saddle modulus of `hhatSaddle` is the datum `hhatIoscD` times the curvature factor, to the sharp relative error `O(c⁻¹)`.  The first-order terms
(`τ/s`, `m'(τ)/m'(s)`, `m(τ)/m(s)`, `R̃'/m'(s)`) are kept as exact ratios (`hhat_Y_alg`, `lip_pair`) and cancel against `Δ_curv` through `macCancel`.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.SignUncertainty

/-- `cosh(a + y) ≤ cosh a · e^{|y|}`. -/
lemma cosh_add_le_mul_exp_abs (a y : ℝ) : Real.cosh (a + y) ≤ Real.cosh a * Real.exp |y| := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (a + y) ≤ Real.exp a * Real.exp |y| := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [le_abs_self y])
  have h2 : Real.exp (-(a + y)) ≤ Real.exp (-a) * Real.exp |y| := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [neg_abs_le y])
  have : (Real.exp a + Real.exp (-a)) / 2 * Real.exp |y| = (Real.exp a * Real.exp |y| + Real.exp (-a) * Real.exp |y|) / 2 := by
    ring
  rw [this]; linarith

/-- `Re uctHCE(1 + iτ) = π²/(4 cosh²(πτ/2))`. -/
lemma uctHCE_one_add_re (τ : ℝ) :
    (uctHCE (1 + (τ : ℂ) * Complex.I)).re = π ^ 2 / (4 * Real.cosh (π * τ / 2) ^ 2) := by
  have hs : Complex.sin (π * (1 + (τ : ℂ) * Complex.I) / 2) = ((Real.cosh (π * τ / 2) : ℝ) : ℂ) := by
    have : (π : ℂ) * (1 + (τ : ℂ) * Complex.I) / 2 = ((π * τ / 2 : ℝ) : ℂ) * Complex.I + (π / 2 : ℂ) := by
      push_cast; ring
    rw [this, Complex.sin_add_pi_div_two, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  unfold uctHCE
  rw [hs]
  have hc : 0 < Real.cosh (π * τ / 2) := Real.cosh_pos _
  have : (π : ℂ) ^ 2 / (4 * ((Real.cosh (π * τ / 2) : ℝ) : ℂ) ^ 2) = ((π ^ 2 / (4 * Real.cosh (π * τ / 2) ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]


/-- A function with a `K b |b - a|` Lipschitz bound on `(0, 1/8]` is `K/8`-Lipschitz there, in either order. -/
lemma lip_pair {f : ℝ → ℝ} {K a b : ℝ} (hK : 0 ≤ K)
    (h : ∀ {a b : ℝ}, a ∈ Ioc (0 : ℝ) (1 / 8) → b ∈ Ioc (0 : ℝ) (1 / 8) → a ≤ b → |f b - f a| ≤ K * b * |b - a|)
    (ha : a ∈ Ioc (0 : ℝ) (1 / 8)) (hb : b ∈ Ioc (0 : ℝ) (1 / 8)) : |f a - f b| ≤ K / 8 * |a - b| := by
  rcases le_total a b with hab | hba
  · have := h ha hb hab
    rw [abs_sub_comm a b, abs_sub_comm (f a) (f b)]
    refine this.trans ?_
    have : K * b * |b - a| ≤ K / 8 * |b - a| := by
      have := mul_le_mul_of_nonneg_left hb.2 hK
      nlinarith only [mul_le_mul_of_nonneg_right this (abs_nonneg (b - a))]
    exact this
  · have := h hb ha hba
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_left ha.2 hK
    nlinarith only [mul_le_mul_of_nonneg_right this (abs_nonneg (a - b))]

/-- `(1 + w)(1 + e₁) / √(1 + ρ) ≤ (1 + Δ)(1 + C t⁴)`: the algebra of the sharp `ĥ` saddle ratio.  `x = m'(τ)/m'(s)`, `y = R̃'/m'(s)`,
`1 + σ = m(τ)/m(s)`, and the first-order cancellation `(σ - ρ)/2 = Δ + O(t⁴)`. -/
lemma hhat_Y_alg {t E w e1 e2 Δ ρ σ x y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hE : 0 ≤ E) (hEs : E * t ^ 3 ≤ 1 / 4)
    (hw : |w| ≤ E * t ^ 3) (he1 : |e1| ≤ E * t ^ 4) (he2 : |e2| ≤ E * t ^ 4)
    (hΔ : |Δ| ≤ E * t ^ 3) (hρ : |ρ| ≤ E * t ^ 3)
    (hx : x = (1 + w) * (1 + e1)) (hσ : 1 + σ = (1 + w) ^ 2 * (1 + e2)) (hy : y = 1 + ρ)
    (hcan : |(σ - ρ) / 2 - Δ| ≤ E * t ^ 4) :
    x / Real.sqrt y ≤ (1 + Δ) * (1 + 3 * (4 * E ^ 2 + 5 * E / 2 + 4 * (3 * E + E ^ 2)) * t ^ 4) := by
  have t4 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
  have t6 : t ^ 6 ≤ t ^ 4 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
  have t3p : 0 ≤ t ^ 3 := by positivity
  have t4p : 0 ≤ t ^ 4 := by positivity
  have hEt4 : E * t ^ 4 ≤ 1 / 4 := by nlinarith only [mul_le_mul_of_nonneg_left t4 hE, hEs]
  obtain ⟨hw1, hw2⟩ := abs_le.mp hw
  obtain ⟨he11, he12⟩ := abs_le.mp he1
  obtain ⟨he21, he22⟩ := abs_le.mp he2
  obtain ⟨hΔ1, hΔ2⟩ := abs_le.mp hΔ
  obtain ⟨hρ1, hρ2⟩ := abs_le.mp hρ
  obtain ⟨hc1, hc2⟩ := abs_le.mp hcan
  set e3 : ℝ := (σ - ρ) / 2 - Δ with he3
  have hσρ : σ - ρ = 2 * Δ + 2 * e3 := by rw [he3]; ring
  set C1 : ℝ := 4 * E ^ 2 + 5 * E / 2 + 4 * (3 * E + E ^ 2) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  set D : ℝ := 1 + Δ with hD
  have hD1 : 3 / 4 ≤ D := by rw [hD]; nlinarith only [hΔ1, hEs]
  have hy1 : 3 / 4 ≤ y := by rw [hy]; nlinarith only [hρ1, hEs]
  have hypos : 0 < y := by linarith only [hy1]
  -- y D^2 = (1+σ) + ρ(σ-ρ) - 2 e3 (1+ρ) + (1+ρ) Δ^2
  have hyD : y * D ^ 2 = (1 + σ) + ρ * (σ - ρ) - 2 * e3 * (1 + ρ) + (1 + ρ) * Δ ^ 2 := by
    rw [hy, hD]
    have : σ = ρ + 2 * Δ + 2 * e3 := by linarith only [hσρ]
    rw [this]; ring
  have hterm1 : -(4 * E ^ 2 * t ^ 4) ≤ ρ * (σ - ρ) := by
    have h1 : |σ - ρ| ≤ 4 * E * t ^ 3 := by
      rw [hσρ]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_two]
      nlinarith only [hΔ, hc1, hc2, mul_le_mul_of_nonneg_left t4 hE, abs_le.mpr ⟨hc1, hc2⟩]
    have h2 : |ρ * (σ - ρ)| ≤ 4 * E ^ 2 * t ^ 4 := by
      rw [abs_mul]
      calc |ρ| * |σ - ρ| ≤ (E * t ^ 3) * (4 * E * t ^ 3) := mul_le_mul hρ h1 (abs_nonneg _) (by positivity)
        _ = 4 * E ^ 2 * t ^ 6 := by ring
        _ ≤ 4 * E ^ 2 * t ^ 4 := by gcongr
    linarith only [(abs_le.mp h2).1]
  have hterm2 : -(5 * E / 2 * t ^ 4) ≤ -2 * e3 * (1 + ρ) := by
    have : |e3| ≤ E * t ^ 4 := abs_le.mpr ⟨hc1, hc2⟩
    nlinarith only [abs_le.mp this, hρ1, hρ2, hEs, mul_nonneg hE t4p, hEt4]
  have hterm3 : 0 ≤ (1 + ρ) * Δ ^ 2 := by nlinarith only [hy, hypos, sq_nonneg Δ]
  have hdiff : -(4 * (3 * E + E ^ 2) * t ^ 4) ≤ (1 + σ) - x ^ 2 := by
    rw [hx, hσ]
    have h1 : (1 + w) ^ 2 * (1 + e2) - ((1 + w) * (1 + e1)) ^ 2 = (1 + w) ^ 2 * (e2 - 2 * e1 - e1 ^ 2) := by ring
    rw [h1]
    have hw4 : (1 + w) ^ 2 ≤ 4 := by nlinarith only [hw1, hw2, hEs]
    have h2 : -((3 * E + E ^ 2) * t ^ 4) ≤ e2 - 2 * e1 - e1 ^ 2 := by
      have : e1 ^ 2 ≤ E ^ 2 * t ^ 4 := by
        have : e1 ^ 2 ≤ (E * t ^ 4) ^ 2 := by nlinarith only [abs_le.mpr ⟨he11, he12⟩, sq_abs e1, abs_nonneg e1]
        calc e1 ^ 2 ≤ (E * t ^ 4) ^ 2 := this
          _ = E ^ 2 * t ^ 8 := by ring
          _ ≤ E ^ 2 * t ^ 4 := by
            have : t ^ 8 ≤ t ^ 4 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
            gcongr
      nlinarith only [this, he11, he12, he21, he22]
    have h3 : 0 ≤ (1 + w) ^ 2 := sq_nonneg _
    by_cases hneg : 0 ≤ e2 - 2 * e1 - e1 ^ 2
    · nlinarith only [mul_nonneg h3 hneg, mul_nonneg hE t4p, mul_nonneg (sq_nonneg E) t4p]
    · have hneg := lt_of_not_ge hneg
      have : (1 + w) ^ 2 * (e2 - 2 * e1 - e1 ^ 2) ≥ 4 * (e2 - 2 * e1 - e1 ^ 2) := by nlinarith only [hw4, hneg]
      nlinarith only [this, h2]
  have hyD2 : x ^ 2 - C1 * t ^ 4 ≤ y * D ^ 2 := by
    rw [hyD, hC1]; nlinarith only [hterm1, hterm2, hterm3, hdiff]
  have hyDpos : 1 / 3 ≤ y * D ^ 2 := by nlinarith only [hD1, hy1, mul_le_mul hy1 (mul_self_le_mul_self (by norm_num) hD1) (by norm_num) hypos.le]
  have hx2 : x ^ 2 ≤ y * D ^ 2 * (1 + 3 * C1 * t ^ 4) ^ 2 := by
    have h1 : (1 + 3 * C1 * t ^ 4) ^ 2 ≥ 1 + 3 * C1 * t ^ 4 := by nlinarith only [mul_nonneg hC10 t4p]
    nlinarith only [hyD2, hyDpos, h1, mul_nonneg hC10 t4p, mul_le_mul_of_nonneg_right hyDpos (mul_nonneg hC10 t4p)]
  have hx0 : 0 ≤ x := by
    rw [hx]; exact mul_nonneg (by linarith only [hw1, hEs]) (by linarith only [he11, hEt4, mul_nonneg hE t4p])
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hypos)]
  have hR : 0 ≤ (1 + Δ) * (1 + 3 * C1 * t ^ 4) * Real.sqrt y := by
    have : 0 ≤ 1 + Δ := by linarith only [hD1, hD]
    positivity
  refine (pow_le_pow_iff_left₀ hx0 hR (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
  rw [mul_pow, Real.sq_sqrt hypos.le, mul_pow, ← hD]
  nlinarith only [hx2]

set_option maxHeartbeats 3200000 in
/-- **The `ĥ` saddle modulus against the datum** (see the module docstring): relative error `1 + O(c⁻¹)` and the curvature factor `1 + Δ_curv(τ)`. -/
theorem hhatRatioA {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 16 ≤ c₀ ∧
      ∀ {c L1 α s u τ R' μ : ℝ}, c₀ ≤ c → hhatAdm h K4 c L1 α →
        c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.ce).choose →
        K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
        c ^ (-(1 / 4 : ℝ)) ≤ 2 * s → s ≤ 1 / 10 →
        u = farRt StripKernelChoice.ce K4 (-1) c α s - ctTheta1 (-1) / c → τ = tau0 u →
        R' = deriv (farRt StripKernelChoice.ce K4 (-1) c α) s → μ = c * s ^ 2 * R' →
        0 < u ∧ 0 < R' ∧
        π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) * (s * ‖hhatMacAmp K4 c L1 α s‖ * Real.sqrt (2 * π / μ)) ≤
          (1 + C * c⁻¹) * ((1 + stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.ce K4 (c ^ (-(1 / 4 : ℝ))))) τ) *
            (c⁻¹ * (Real.exp (vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ) * uctIoscH u))) := by
  obtain ⟨Kc0, cc, hKc00, hcc16, hcancel⟩ := macCancel StripKernelChoice.ce K4 hK4
  set Kc : ℝ := 5 * Kc0 with hKcdef
  have hKc0 : 0 ≤ Kc := by rw [hKcdef]; positivity
  have hKcle : Kc0 ≤ Kc := by rw [hKcdef]; linarith only [hKc00]
  obtain ⟨Kv, hKv0, hsmooth⟩ := theta0_smooth StripKernelChoice.ce
  obtain ⟨Kl, hKl0, hlipD⟩ := lip_mD
  obtain ⟨Kq, hKq0, hlipQ⟩ := lip_mQ
  obtain ⟨m0, B0, hm0, hm0B, hprof⟩ := prof_bounds
  obtain ⟨M, cM, hM0, hcM16, hPhi⟩ := hhatPhi_norm_le hK4 h
  set E : ℝ := 2 * Kc + (Kl + Kq) * Kc / (4 * m0) with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hEm : E * m0 = 2 * Kc * m0 + (Kl + Kq) * Kc / 4 := by rw [hE]; field_simp
  set S : ℝ := 1 / 12 + 2 * Kv * Kc + M + 2 * π * Kc with hS
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  set C1 : ℝ := 4 * E ^ 2 + 5 * E / 2 + 4 * (3 * E + E ^ 2) with hC1
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  set Cp : ℝ := 3 * C1 with hCp
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  set η0 : ℝ := 1 / (4 * E + 4 * S + 4) with hη0
  have hη0p : 0 < η0 := by positivity
  obtain ⟨c3, hc31, hc3⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4) (η := η0) (by norm_num) hη0p
  refine ⟨Cp + 2 * S + 2 * Cp * S, max (max cc cM) (max 16 c3), by positivity, (le_max_left 16 c3).trans (le_max_right _ _), ?_⟩
  intro c L1 α s u τ R' μ hc hadm hτD hK4τ hα hτs hs10 hu hτ hR' hμ
  have hcc : cc ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcM : cM ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc16 : 16 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc3' : c3 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc1 : 1 ≤ c := by linarith only [hc16]
  have hc0 : 0 < c := by linarith only [hc1]
  set t : ℝ := c ^ (-(1 / 4 : ℝ)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hc0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hcτ : t ^ 4 * c = 1 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
    norm_num [Real.rpow_neg_one]
    exact inv_mul_cancel₀ hc0.ne'
  have hcinv : c⁻¹ = t ^ 4 := (eq_inv_of_mul_eq_one_left hcτ).symm
  have htη : t ≤ η0 := hc3 c hc3'
  have ht3 : t ^ 3 ≤ t := pow_le_of_le_one ht0.le ht1 (by norm_num)
  have ht4 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
  have ht5 : t ^ 5 ≤ t ^ 3 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
  have hs0 : 0 < s := by linarith only [ht0, hτs]
  have hs8 : s ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hs0, by linarith only [hs10]⟩
  obtain ⟨⟨hτ1, hτ2, hd⟩, ⟨hu_half, hR_half, hpM, hqM, hΔ⟩, hcan⟩ :=
    hcancel rfl hcc hτD hK4τ hα hτs hs10 hu hτ hR'
  have hMpos : 0 < uctMderiv s := uctMderiv_pos hs0
  have hRM : uctMderiv s / 2 ≤ R' := by linarith only [(abs_le.mp hR_half).1]
  have hRpos : 0 < R' := lt_of_lt_of_le (by positivity) hRM
  have huM : uctM s / 2 ≤ u := by linarith only [(abs_le.mp hu_half).1]
  have hupos : 0 < u := lt_of_lt_of_le (by have := uctM_pos hs0; positivity) huM
  refine ⟨hupos, hRpos, ?_⟩
  have hτ0 : 0 < τ := by linarith only [hτ1, hs0]
  have hτ8 : τ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hτ0, by linarith only [hτ2, hs10]⟩
  have hMτ : 0 < uctMderiv τ := uctMderiv_pos hτ0
  have hd5 : |s - τ| ≤ 5 * Kc0 * t ^ 4 := by
    refine hd.trans ?_
    have h1 : s + t ^ 2 / s ^ 2 ≤ 5 := by
      have : t ^ 2 / s ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [pow_le_pow_left₀ ht0.le hτs 2]
      linarith only [this, hs10]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Kc0 * t ^ 4)]
  have hd2 : |s - τ| ≤ 2 * Kc * t ^ 4 := by
    rw [hKcdef]; nlinarith only [hd5, mul_nonneg hKc00 (pow_nonneg ht0.le 4)]
  have hd3 : |s - τ| ≤ 2 * Kc * t ^ 3 * s := by
    have h1 : t ^ 4 ≤ 2 * t ^ 3 * s := by
      have := mul_le_mul_of_nonneg_left hτs (pow_nonneg ht0.le 3)
      nlinarith only [this]
    rw [hKcdef]; nlinarith only [hd5, mul_le_mul_of_nonneg_left h1 hKc00]
  replace hqM := hqM.trans (mul_le_mul_of_nonneg_right hKcle (by positivity))
  replace hΔ := hΔ.trans (mul_le_mul_of_nonneg_right hKcle (by positivity))
  replace hcan := hcan.trans (mul_le_mul_of_nonneg_right hKcle (by positivity))
  have hEs : E * t ^ 3 ≤ 1 / 4 := by
    have : E * η0 ≤ 1 / 4 := by
      rw [hη0, mul_one_div, div_le_iff₀ (by positivity)]; nlinarith only [hE0, hS0]
    nlinarith only [mul_le_mul_of_nonneg_left (ht3.trans htη) hE0, this]
  have hSs : S * t ^ 4 ≤ 1 / 4 := by
    have : S * η0 ≤ 1 / 4 := by
      rw [hη0, mul_one_div, div_le_iff₀ (by positivity)]; nlinarith only [hE0, hS0]
    nlinarith only [mul_le_mul_of_nonneg_left (((ht4.trans ht3).trans htη)) hS0, this]
  -- (a) the exponent `Re B(is) + v(s) - v(τ)`
  set Λ : ℝ := (binetDiff c (Complex.I * (s : ℂ))).re + vTotal StripKernelChoice.ce K4 c α t s -
    vTotal StripKernelChoice.ce K4 c α t τ with hΛdef
  have hΛ : Λ ≤ (1 / 12 + 2 * Kv * Kc) * t ^ 4 := by
    obtain ⟨-, hv_cd, hvder⟩ := hsmooth hK4 hc0 hτD hK4τ hα
    have hsw : s ∈ Icc (3 * s / 4) (5 * s / 4) := ⟨by linarith only [hs0], by linarith only [hs0]⟩
    have hτw : τ ∈ Icc (3 * s / 4) (5 * s / 4) := ⟨hτ1.le, hτ2.le⟩
    have hv := mvt_iter2 hv_cd 0 hsw hτw (Λ := Kv * t) (fun z _ => by
      rw [iteratedDeriv_one]; exact hvder z)
    simp only [iteratedDeriv_zero] at hv
    have hre : |(binetDiff c (Complex.I * (s : ℂ))).re| ≤ t ^ 4 / 12 := by
      have := (binetRe_symW StripKernelChoice.ce hc1).bound 0 s hs8
      simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, inv_one, mul_one] at this
      rwa [hcinv, one_div, ← div_eq_inv_mul] at this
    have h5 : Kv * t * |s - τ| ≤ 2 * Kv * Kc * t ^ 4 := by
      have := mul_le_mul_of_nonneg_left hd2 (mul_nonneg hKv0 ht0.le)
      have h6 : Kv * t * (2 * Kc * t ^ 4) ≤ 2 * Kv * Kc * t ^ 4 := by
        have : Kv * Kc * t ^ 5 ≤ Kv * Kc * t ^ 4 := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one ht0.le ht1 (by norm_num)) (by positivity)
        nlinarith only [this]
      linarith only [this, h6]
    have h7 := (abs_le.mp hre).2
    have h8 := (abs_le.mp hv).2
    rw [hΛdef]
    nlinarith only [h7, h8, h5]
  -- (b) the modulus of `Φ̂`
  have hPhiN : ‖fctPhiHatAtK StripKernelChoice.ce K4 (-1) c L1 α (1 - (s : ℂ) * Complex.I)‖ ≤ 1 + M * t ^ 4 := by
    refine (hPhi hcM hadm (s := s)).trans ?_
    rw [hcinv]
    have : M * t ^ 4 * s ^ 2 ≤ M * t ^ 4 * 1 := mul_le_mul_of_nonneg_left (by nlinarith only [hs0, hs10]) (by positivity)
    linarith only [this]
  -- (c) the regularised square root
  have hrn : ‖regSqrt (1 / c) s‖ ≤ s ^ (-(1 / 2 : ℝ)) := by
    have := norm_regSqrt_le_abs_rpow (lam := 1 / c) (by positivity) hs0.ne'
    rwa [abs_of_pos hs0] at this
  -- (d) `cosh`
  have hcs : (Real.cosh (π * s / 2) ^ 2)⁻¹ ≤ (Real.cosh (π * τ / 2) ^ 2)⁻¹ * Real.exp (2 * π * Kc * t ^ 4) := by
    have h1 := cosh_add_le_mul_exp_abs (π * s / 2) (π * τ / 2 - π * s / 2)
    rw [show π * s / 2 + (π * τ / 2 - π * s / 2) = π * τ / 2 by ring] at h1
    have e : |π * τ / 2 - π * s / 2| = π / 2 * |s - τ| := by
      rw [show π * τ / 2 - π * s / 2 = -(π / 2 * (s - τ)) by ring, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
    rw [e] at h1
    have h2 : Real.exp (π / 2 * |s - τ|) ≤ Real.exp (π * Kc * t ^ 4) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ π / 2)
      nlinarith only [this]
    have hcs0 : 0 < Real.cosh (π * s / 2) := Real.cosh_pos _
    have hct0 : 0 < Real.cosh (π * τ / 2) := Real.cosh_pos _
    have h3 : Real.cosh (π * τ / 2) ≤ Real.cosh (π * s / 2) * Real.exp (π * Kc * t ^ 4) := h1.trans (by gcongr)
    have h4 : Real.cosh (π * τ / 2) ^ 2 ≤ Real.cosh (π * s / 2) ^ 2 * Real.exp (2 * π * Kc * t ^ 4) := by
      calc Real.cosh (π * τ / 2) ^ 2 ≤ (Real.cosh (π * s / 2) * Real.exp (π * Kc * t ^ 4)) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, _root_.sq (Real.exp _), ← Real.exp_add]; ring_nf
    calc (Real.cosh (π * s / 2) ^ 2)⁻¹ = (Real.cosh (π * τ / 2) ^ 2)⁻¹ * (Real.cosh (π * τ / 2) ^ 2 / Real.cosh (π * s / 2) ^ 2) := by
          field_simp
      _ ≤ (Real.cosh (π * τ / 2) ^ 2)⁻¹ * Real.exp (2 * π * Kc * t ^ 4) := by
          gcongr
          rw [div_le_iff₀ (by positivity)]; linarith only [h4]
  -- (e) the profile algebra: `m'(τ)/m'(s)`, `m(τ)/m(s)` and `R̃'/m'(s)` against the first-order cancellation
  have hs4 : s < 1 / 4 := by linarith only [hs10]
  have hτ4 : τ < 1 / 4 := by linarith only [hτ8.2]
  have hMs_eq : uctMderiv s = s * mD s := uctMderiv_eq_mul_mD hs0 hs4
  have hMt_eq : uctMderiv τ = τ * mD τ := uctMderiv_eq_mul_mD hτ0 hτ4
  have hmτ : uctM τ = u := by rw [hτ]; exact ceEll_tau0 hupos
  have hQs : uctM s = s ^ 2 * mQ s := uctM_eq_sq_mul_mQ hs0
  have hQτ : uctM τ = τ ^ 2 * mQ τ := uctM_eq_sq_mul_mQ hτ0
  have hmDs0 : 0 < mD s := lt_of_lt_of_le hm0 (hprof hs8).2.2.1
  have hmQs0 : 0 < mQ s := lt_of_lt_of_le hm0 (hprof hs8).1
  have hmDt0 : 0 < mD τ := lt_of_lt_of_le hm0 (hprof hτ8).2.2.1
  have hmQt0 : 0 < mQ τ := lt_of_lt_of_le hm0 (hprof hτ8).1
  have hts : |τ - s| ≤ 2 * Kc * t ^ 4 := by rw [abs_sub_comm]; exact hd2
  have hEKc : 2 * Kc ≤ E := by rw [hE]; have : 0 ≤ (Kl + Kq) * Kc / (4 * m0) := by positivity
                               linarith only [this]
  have hw : |τ / s - 1| ≤ E * t ^ 3 := by
    have : τ / s - 1 = (τ - s) / s := by field_simp
    rw [this, abs_div, abs_of_pos hs0, div_le_iff₀ hs0, abs_sub_comm]
    refine hd3.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hEKc (mul_nonneg (pow_nonneg ht0.le 3) hs0.le)]
  have hlipD' := lip_pair hKl0 hlipD hτ8 hs8
  have hlipQ' := lip_pair hKq0 hlipQ hτ8 hs8
  have he1 : |mD τ / mD s - 1| ≤ E * t ^ 4 := by
    have : mD τ / mD s - 1 = (mD τ - mD s) / mD s := by field_simp
    have hmDs : m0 ≤ mD s := (hprof hs8).2.2.1
    rw [this, abs_div, abs_of_pos hmDs0, div_le_iff₀ hmDs0]
    calc |mD τ - mD s| ≤ Kl / 8 * |τ - s| := hlipD'
      _ ≤ Kl / 8 * (2 * Kc * t ^ 4) := by gcongr
      _ ≤ E * t ^ 4 * m0 := by
        have h4 : 0 ≤ t ^ 4 := by positivity
        have : E * t ^ 4 * m0 = (2 * Kc * m0 + (Kl + Kq) * Kc / 4) * t ^ 4 := by rw [← hEm]; ring
        rw [this]
        nlinarith only [mul_nonneg h4 hKc0, mul_nonneg h4 (mul_nonneg hKq0 hKc0), mul_nonneg h4 (mul_nonneg hKc0 hm0.le)]
      _ ≤ E * t ^ 4 * mD s := by gcongr
  have he2 : |mQ τ / mQ s - 1| ≤ E * t ^ 4 := by
    have : mQ τ / mQ s - 1 = (mQ τ - mQ s) / mQ s := by field_simp
    have hmQs : m0 ≤ mQ s := (hprof hs8).1
    rw [this, abs_div, abs_of_pos hmQs0, div_le_iff₀ hmQs0]
    calc |mQ τ - mQ s| ≤ Kq / 8 * |τ - s| := hlipQ'
      _ ≤ Kq / 8 * (2 * Kc * t ^ 4) := by gcongr
      _ ≤ E * t ^ 4 * m0 := by
        have h4 : 0 ≤ t ^ 4 := by positivity
        have : E * t ^ 4 * m0 = (2 * Kc * m0 + (Kl + Kq) * Kc / 4) * t ^ 4 := by rw [← hEm]; ring
        rw [this]
        nlinarith only [mul_nonneg h4 hKc0, mul_nonneg h4 (mul_nonneg hKl0 hKc0), mul_nonneg h4 (mul_nonneg hKc0 hm0.le)]
      _ ≤ E * t ^ 4 * mQ s := by gcongr
  set Δc : ℝ := stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.ce K4 t)) τ with hΔc
  have hKcE : Kc ≤ E := by linarith only [hKc0, hEKc]
  have hΔ' : |Δc| ≤ E * t ^ 3 := hΔ.trans (mul_le_mul_of_nonneg_right hKcE (pow_nonneg ht0.le 3))
  have hρ' : |(R' - uctMderiv s) / uctMderiv s| ≤ E * t ^ 3 :=
    hqM.trans (mul_le_mul_of_nonneg_right hKcE (pow_nonneg ht0.le 3))
  have hcan' : |((u - uctM s) / uctM s - (R' - uctMderiv s) / uctMderiv s) / 2 - Δc| ≤ E * t ^ 4 :=
    hcan.trans (mul_le_mul_of_nonneg_right hKcE (pow_nonneg ht0.le 4))
  have hxe : uctMderiv τ / uctMderiv s = (1 + (τ / s - 1)) * (1 + (mD τ / mD s - 1)) := by
    rw [hMs_eq, hMt_eq]; field_simp; ring
  have hσe : 1 + (u - uctM s) / uctM s = (1 + (τ / s - 1)) ^ 2 * (1 + (mQ τ / mQ s - 1)) := by
    have hu' : u = τ ^ 2 * mQ τ := by rw [← hmτ, hQτ]
    have : uctM s ≠ 0 := by rw [hQs]; positivity
    rw [hu', hQs]; field_simp; ring
  have hye : R' / uctMderiv s = 1 + (R' - uctMderiv s) / uctMderiv s := by field_simp; ring
  have hY := hhat_Y_alg ht0.le ht1 hE0 hEs hw he1 he2 hΔ' hρ' hxe hσe hye hcan'
  -- assembly
  have hsr0 : 0 < s ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hs0 _
  have hpf0 : 0 ≤ hhatSqrtProfile s := by
    unfold hhatSqrtProfile
    split_ifs
    · exact zero_le_one
    · exact Real.sqrt_nonneg _
  have hsrsq : (s ^ (-(1 / 2 : ℝ))) ^ 2 = s⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num [Real.rpow_neg_one]
  have hg2 : (hhatSqrtProfile s * s ^ (-(1 / 2 : ℝ))) ^ 2 = π ^ 2 / (6 * uctMderiv s) := by
    rw [mul_pow, hsrsq, hhatSqrtProfile_sq hs0]; field_simp
  have hμpos : 0 < μ := by rw [hμ]; positivity
  have hcs0 : 0 < (Real.cosh (π * s / 2) ^ 2)⁻¹ := by positivity
  have hcst0 : 0 < (Real.cosh (π * τ / 2) ^ 2)⁻¹ := by positivity
  set Ms := uctMderiv s with hMsdef
  set Mt := uctMderiv τ with hMtdef
  set cs := (Real.cosh (π * s / 2) ^ 2)⁻¹ with hcsdef
  set cst := (Real.cosh (π * τ / 2) ^ 2)⁻¹ with hcstdef
  set Evt := Real.exp (vTotal StripKernelChoice.ce K4 c α t τ) with hEvt
  set pf := hhatSqrtProfile s with hpf
  set q : ℝ := Real.exp Λ * Evt * (1 + M * t ^ 4) * cs with hq
  have hq0 : 0 ≤ q := by positivity
  have hN : ‖hhatMacAmp K4 c L1 α s‖ ≤ q * (pf * s ^ (-(1 / 2 : ℝ))) := by
    rw [hhatMacAmp_norm]
    have hexp : Real.exp ((binetDiff c (Complex.I * (s : ℂ))).re + vTotal StripKernelChoice.ce K4 c α t s) =
        Real.exp Λ * Evt := by
      rw [hEvt, ← Real.exp_add, hΛdef]; congr 1; ring
    rw [hexp]
    calc Real.exp Λ * Evt * ‖fctPhiHatAtK StripKernelChoice.ce K4 (-1) c L1 α (1 - (s : ℂ) * Complex.I)‖ * cs * pf *
          ‖regSqrt (1 / c) s‖ ≤ Real.exp Λ * Evt * (1 + M * t ^ 4) * cs * pf * s ^ (-(1 / 2 : ℝ)) := by
          gcongr
      _ = _ := by rw [hq]; ring
  -- `q ≤ e^{S t⁴} e^v cosh⁻²(πτ/2)`
  have hq' : q ≤ Real.exp (S * t ^ 4) * (Evt * cst) := by
    have a1 : Real.exp Λ ≤ Real.exp ((1 / 12 + 2 * Kv * Kc) * t ^ 4) := Real.exp_le_exp.mpr hΛ
    have a2 : 1 + M * t ^ 4 ≤ Real.exp (M * t ^ 4) := by linarith only [Real.add_one_le_exp (M * t ^ 4)]
    calc q = Real.exp Λ * Evt * (1 + M * t ^ 4) * cs := rfl
      _ ≤ Real.exp ((1 / 12 + 2 * Kv * Kc) * t ^ 4) * Evt * Real.exp (M * t ^ 4) * (cst * Real.exp (2 * π * Kc * t ^ 4)) := by gcongr
      _ = Real.exp (S * t ^ 4) * (Evt * cst) := by
          have : S * t ^ 4 = (1 / 12 + 2 * Kv * Kc) * t ^ 4 + M * t ^ 4 + 2 * π * Kc * t ^ 4 := by rw [hS]; ring
          rw [this, Real.exp_add, Real.exp_add]; ring
  have hexpS : Real.exp (S * t ^ 4) ≤ 1 + 2 * S * t ^ 4 := by
    have h1 : |S * t ^ 4| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; linarith only [hSs]
    have h2 := (abs_le.mp (Real.abs_exp_sub_one_le h1)).2
    rw [abs_of_nonneg (by positivity)] at h2
    linarith only [h2]
  have hZ : s * (pf * s ^ (-(1 / 2 : ℝ))) * Real.sqrt (2 * π / μ) =
      π * Real.sqrt (π / 3) * (Real.sqrt c)⁻¹ * (Real.sqrt (Ms * R'))⁻¹ := by
    have hZ0 : 0 ≤ s * (pf * s ^ (-(1 / 2 : ℝ))) * Real.sqrt (2 * π / μ) := by positivity
    have hR0 : 0 ≤ π * Real.sqrt (π / 3) * (Real.sqrt c)⁻¹ * (Real.sqrt (Ms * R'))⁻¹ := by positivity
    refine (sq_eq_sq₀ hZ0 hR0).mp ?_
    rw [mul_pow, mul_pow, hg2, Real.sq_sqrt (by positivity), mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hμ]
    field_simp
    norm_num
  -- `m'(τ)/√(m'(s) R̃') ≤ (1 + Δ)(1 + C' t⁴)`
  have hY' : Mt * (Real.sqrt (Ms * R'))⁻¹ ≤ (1 + Δc) * (1 + Cp * t ^ 4) := by
    have hsq : Real.sqrt (Ms * R') = Ms * Real.sqrt (R' / Ms) := by
      rw [show Ms * R' = Ms ^ 2 * (R' / Ms) by field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMpos.le]
    have : Mt * (Real.sqrt (Ms * R'))⁻¹ = Mt / Ms / Real.sqrt (R' / Ms) := by
      rw [hsq]; field_simp
    rw [this]; exact hY
  have hfin : Real.exp (S * t ^ 4) * ((1 + Cp * t ^ 4)) ≤ 1 + (Cp + 2 * S + 2 * Cp * S) * c⁻¹ := by
    rw [hcinv]
    have h4 : 0 ≤ t ^ 4 := by positivity
    have h41 : t ^ 4 ≤ 1 := pow_le_one₀ ht0.le ht1
    calc Real.exp (S * t ^ 4) * (1 + Cp * t ^ 4) ≤ (1 + 2 * S * t ^ 4) * (1 + Cp * t ^ 4) := by gcongr
      _ = 1 + (Cp + 2 * S) * t ^ 4 + 2 * S * Cp * t ^ 4 * t ^ 4 := by ring
      _ ≤ 1 + (Cp + 2 * S + 2 * Cp * S) * t ^ 4 := by
          have : 2 * S * Cp * t ^ 4 * t ^ 4 ≤ 2 * S * Cp * t ^ 4 := by
            have := mul_le_mul_of_nonneg_left h41 (by positivity : 0 ≤ 2 * S * Cp * t ^ 4)
            linarith only [this]
          nlinarith only [this]
  have hΔpos : 0 ≤ 1 + Δc := by
    have := (abs_le.mp hΔ').1
    nlinarith only [this, hEs]
  have hT1 : q * (Real.sqrt (Ms * R'))⁻¹ ≤
      (1 + (Cp + 2 * S + 2 * Cp * S) * c⁻¹) * ((1 + Δc) * (Evt * cst / Mt)) := by
    have h1 : q * (Real.sqrt (Ms * R'))⁻¹ = q / Mt * (Mt * (Real.sqrt (Ms * R'))⁻¹) := by field_simp
    rw [h1]
    calc q / Mt * (Mt * (Real.sqrt (Ms * R'))⁻¹) ≤ (Real.exp (S * t ^ 4) * (Evt * cst)) / Mt * ((1 + Δc) * (1 + Cp * t ^ 4)) := by
          gcongr
      _ = (Real.exp (S * t ^ 4) * (1 + Cp * t ^ 4)) * ((1 + Δc) * (Evt * cst / Mt)) := by ring
      _ ≤ _ := by gcongr
  have hu' : uctIoscH u = |uctCAi| * Real.sqrt (π / 3) * (π ^ 2 / 4) * cst / Mt := by
    unfold uctIoscH uctAlphaOsc
    rw [← hτ, uctHCE_one_add_re]
    rw [hcstdef, ← hMtdef]
    field_simp
  have hsq : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ = c⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hc0.le]
  have hcr : c ^ (-(1 / 2 : ℝ)) = (Real.sqrt c)⁻¹ := by rw [Real.sqrt_eq_rpow, Real.rpow_neg hc0.le]
  calc π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) * (s * ‖hhatMacAmp K4 c L1 α s‖ * Real.sqrt (2 * π / μ))
      ≤ π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) * (s * (q * (pf * s ^ (-(1 / 2 : ℝ)))) * Real.sqrt (2 * π / μ)) := by
        gcongr
    _ = π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) * q * (s * (pf * s ^ (-(1 / 2 : ℝ))) * Real.sqrt (2 * π / μ)) := by ring
    _ = π * |uctCAi| / 4 * c ^ (-(1 / 2 : ℝ)) * q *
          (π * Real.sqrt (π / 3) * (Real.sqrt c)⁻¹ * (Real.sqrt (Ms * R'))⁻¹) := by rw [hZ]
    _ = |uctCAi| * (π ^ 2 / 4) * Real.sqrt (π / 3) * c⁻¹ * (q * (Real.sqrt (Ms * R'))⁻¹) := by
        rw [hcr, ← hsq]; ring
    _ ≤ |uctCAi| * (π ^ 2 / 4) * Real.sqrt (π / 3) * c⁻¹ *
          ((1 + (Cp + 2 * S + 2 * Cp * S) * c⁻¹) * ((1 + Δc) * (Evt * cst / Mt))) := by
        gcongr
    _ = _ := by rw [hu']; field_simp

/-- info: 'FormalResearch.SignUncertainty.hhatRatioA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatRatioA

end FormalResearch.SignUncertainty
