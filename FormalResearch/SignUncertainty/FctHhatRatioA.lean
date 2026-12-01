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
`(π |C_Ai|/4) c^{-1/2} · s ‖hhatMacAmp(s)‖ √(2π/μ) ≤ (1 + C c^{-3/4}) c⁻¹ · e^{v(τ)} I_osc^{ĥ}(u)`,
i.e. the saddle modulus of `hhatSaddle` is the datum `hhatIoscD` to the relative error `O(c^{-3/4})`.  (The relative error is `c^{-3/4}`, not `c⁻¹`:
the datum `hhatIoscD` omits the curvature factor `1 + Δ_curv(τ)`, `|Δ_curv| ≲ c^{-3/4}`.)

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

set_option maxHeartbeats 3200000 in
/-- **The `ĥ` saddle modulus against the datum** (see the module docstring). -/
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
          (1 + C * (c ^ (-(1 / 4 : ℝ))) ^ 3) *
            (c⁻¹ * (Real.exp (vTotal StripKernelChoice.ce K4 c α (c ^ (-(1 / 4 : ℝ))) τ) * uctIoscH u)) := by
  obtain ⟨Kc0, cc, hKc00, hcc16, hcancel⟩ := macCancel StripKernelChoice.ce K4 hK4
  set Kc : ℝ := 5 * Kc0 with hKcdef
  have hKc0 : 0 ≤ Kc := by rw [hKcdef]; positivity
  have hKcle : Kc0 ≤ Kc := by rw [hKcdef]; linarith only [hKc00]
  obtain ⟨Kv, hKv0, hsmooth⟩ := theta0_smooth StripKernelChoice.ce
  obtain ⟨Kl, hKl0, hlipD⟩ := lip_mD
  obtain ⟨m0, hm0, hmD⟩ := mD_ge
  obtain ⟨M, cM, hM0, hcM16, hPhi⟩ := hhatPhi_norm_le hK4 h
  set Sg : ℝ := 1 / 12 + 2 * Kv * Kc + M + 2 * π * Kc + 2 * Kc + Kl * Kc / (4 * m0) + Kc with hSg
  have hSg0 : 0 ≤ Sg := by positivity
  have hSgKc : Kc ≤ Sg := by
    have : 0 ≤ 1 / 12 + 2 * Kv * Kc + M + 2 * π * Kc + 2 * Kc + Kl * Kc / (4 * m0) := by positivity
    linarith only [hSg, this]
  set η0 : ℝ := 1 / (2 * Sg + 2) with hη0
  have hη0p : 0 < η0 := by positivity
  obtain ⟨c3, hc31, hc3⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4) (η := η0) (by norm_num) hη0p
  refine ⟨4 * Sg, max (max cc cM) (max 16 c3), by positivity, (le_max_left 16 c3).trans (le_max_right _ _), ?_⟩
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
  have hSgt : Sg * t ^ 3 ≤ 1 / 2 := by
    have : Sg * η0 ≤ 1 / 2 := by
      rw [hη0, mul_one_div, div_le_iff₀ (by positivity)]; nlinarith only [hSg0]
    nlinarith only [mul_le_mul_of_nonneg_left (ht3.trans htη) hSg0, this]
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
  replace hpM := hpM.trans (mul_le_mul_of_nonneg_right hKcle (by positivity))
  replace hqM := hqM.trans (mul_le_mul_of_nonneg_right hKcle (by positivity))
  replace hΔ := hΔ.trans (mul_le_mul_of_nonneg_right hKcle (by positivity))
  replace hcan := hcan.trans (mul_le_mul_of_nonneg_right hKcle (by positivity))
  -- (a) the exponent `Re B(is) + v(s) - v(τ)`
  set Λ : ℝ := (binetDiff c (Complex.I * (s : ℂ))).re + vTotal StripKernelChoice.ce K4 c α t s -
    vTotal StripKernelChoice.ce K4 c α t τ with hΛdef
  have hΛ : Λ ≤ (1 / 12 + 2 * Kv * Kc) * t ^ 3 := by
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
    have h5 : Kv * t * |s - τ| ≤ 2 * Kv * Kc * t ^ 3 := by
      have := mul_le_mul_of_nonneg_left hd2 (mul_nonneg hKv0 ht0.le)
      have h6 : Kv * t * (2 * Kc * t ^ 4) ≤ 2 * Kv * Kc * t ^ 3 := by
        have : Kv * Kc * t ^ 5 ≤ Kv * Kc * t ^ 3 := mul_le_mul_of_nonneg_left ht5 (by positivity)
        nlinarith only [this]
      linarith only [this, h6]
    have h7 : (binetDiff c (Complex.I * (s : ℂ))).re ≤ t ^ 3 / 12 := by
      have := (abs_le.mp hre).2
      linarith only [this, ht4]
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
  have hcs : (Real.cosh (π * s / 2) ^ 2)⁻¹ ≤ (Real.cosh (π * τ / 2) ^ 2)⁻¹ * Real.exp (2 * π * Kc * t ^ 3) := by
    have h1 := cosh_add_le_mul_exp_abs (π * s / 2) (π * τ / 2 - π * s / 2)
    rw [show π * s / 2 + (π * τ / 2 - π * s / 2) = π * τ / 2 by ring] at h1
    have e : |π * τ / 2 - π * s / 2| = π / 2 * |s - τ| := by
      rw [show π * τ / 2 - π * s / 2 = -(π / 2 * (s - τ)) by ring, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
    rw [e] at h1
    have h2 : Real.exp (π / 2 * |s - τ|) ≤ Real.exp (π * Kc * t ^ 3) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ π / 2)
      nlinarith only [this, mul_le_mul_of_nonneg_left ht4 (by positivity : 0 ≤ π * Kc)]
    have hcs0 : 0 < Real.cosh (π * s / 2) := Real.cosh_pos _
    have hct0 : 0 < Real.cosh (π * τ / 2) := Real.cosh_pos _
    have h3 : Real.cosh (π * τ / 2) ≤ Real.cosh (π * s / 2) * Real.exp (π * Kc * t ^ 3) := h1.trans (by gcongr)
    have h4 : Real.cosh (π * τ / 2) ^ 2 ≤ Real.cosh (π * s / 2) ^ 2 * Real.exp (2 * π * Kc * t ^ 3) := by
      calc Real.cosh (π * τ / 2) ^ 2 ≤ (Real.cosh (π * s / 2) * Real.exp (π * Kc * t ^ 3)) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, _root_.sq (Real.exp _), ← Real.exp_add]; ring_nf
    calc (Real.cosh (π * s / 2) ^ 2)⁻¹ = (Real.cosh (π * τ / 2) ^ 2)⁻¹ * (Real.cosh (π * τ / 2) ^ 2 / Real.cosh (π * s / 2) ^ 2) := by
          field_simp
      _ ≤ (Real.cosh (π * τ / 2) ^ 2)⁻¹ * Real.exp (2 * π * Kc * t ^ 3) := by
          gcongr
          rw [div_le_iff₀ (by positivity)]; linarith only [h4]
  -- (e) the profile `m'`
  have hMt : uctMderiv τ ≤ uctMderiv s * Real.exp ((2 * Kc + Kl * Kc / (4 * m0)) * t ^ 3) := by
    have hs4 : s < 1 / 4 := by linarith only [hs10]
    have hτ4 : τ < 1 / 4 := by linarith only [hτ8.2]
    rw [uctMderiv_eq_mul_mD hτ0 hτ4, uctMderiv_eq_mul_mD hs0 hs4]
    have hmDs : m0 ≤ mD s := hmD s hs8
    have hτle : τ ≤ s * (1 + 2 * Kc * t ^ 3) := by
      have h2 := (abs_le.mp hd3).1
      nlinarith only [h2, hKc0]
    have hlip : |mD τ - mD s| ≤ Kl * Kc * t ^ 4 / 4 := by
      have hbound : |mD τ - mD s| ≤ Kl * (1 / 8) * |s - τ| := by
        rcases le_total s τ with hst | hts
        · have := hlipD hs8 hτ8 hst
          rw [abs_sub_comm τ s] at this
          refine this.trans ?_
          have : Kl * τ * |s - τ| ≤ Kl * (1 / 8) * |s - τ| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ8.2 hKl0) (abs_nonneg _)
          exact this
        · have := hlipD hτ8 hs8 hts
          rw [abs_sub_comm (mD τ) (mD s)]
          refine this.trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs8.2 hKl0) (abs_nonneg _)
      refine hbound.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ Kl * (1 / 8))]
    have hmDle : mD τ ≤ mD s * (1 + Kl * Kc * t ^ 3 / (4 * m0)) := by
      have h1 := (abs_le.mp hlip).2
      have h2 : Kl * Kc * t ^ 4 / 4 ≤ mD s * (Kl * Kc * t ^ 3 / (4 * m0)) := by
        have : Kl * Kc * t ^ 4 / 4 ≤ m0 * (Kl * Kc * t ^ 3 / (4 * m0)) := by
          have : m0 * (Kl * Kc * t ^ 3 / (4 * m0)) = Kl * Kc * t ^ 3 / 4 := by field_simp
          rw [this]
          nlinarith only [mul_le_mul_of_nonneg_left ht4 (by positivity : 0 ≤ Kl * Kc)]
        exact this.trans (mul_le_mul_of_nonneg_right hmDs (by positivity))
      nlinarith only [h1, h2]
    have hmDpos : 0 < mD s := lt_of_lt_of_le hm0 hmDs
    calc τ * mD τ ≤ (s * (1 + 2 * Kc * t ^ 3)) * (mD s * (1 + Kl * Kc * t ^ 3 / (4 * m0))) :=
          mul_le_mul hτle hmDle (by have := mD_pos_of_mem (t := τ) (by rw [abs_of_pos hτ0]; exact hτ4); exact this.le)
            (by positivity)
      _ = s * mD s * ((1 + 2 * Kc * t ^ 3) * (1 + Kl * Kc * t ^ 3 / (4 * m0))) := by ring
      _ ≤ s * mD s * (Real.exp (2 * Kc * t ^ 3) * Real.exp (Kl * Kc * t ^ 3 / (4 * m0))) := by
          gcongr
          · linarith only [Real.add_one_le_exp (2 * Kc * t ^ 3)]
          · linarith only [Real.add_one_le_exp (Kl * Kc * t ^ 3 / (4 * m0))]
      _ = s * mD s * Real.exp ((2 * Kc + Kl * Kc / (4 * m0)) * t ^ 3) := by
          rw [← Real.exp_add]; congr 2; ring
  -- (f) `m'(s)` against `R̃'(s)`
  have hx : Kc * t ^ 3 ≤ 1 / 2 := by nlinarith only [mul_le_mul_of_nonneg_right hSgKc (pow_nonneg ht0.le 3), hSgt]
  have hMsR : uctMderiv s ≤ R' * Real.exp (2 * (Kc * t ^ 3)) := by
    have hx0 : 0 ≤ Kc * t ^ 3 := by positivity
    have h1 := (abs_le.mp hqM).1
    have h2 : -(Kc * t ^ 3) * uctMderiv s ≤ R' - uctMderiv s := by
      have := (le_div_iff₀ hMpos).mp h1
      linarith only [this]
    have key : 1 ≤ (1 - Kc * t ^ 3) * (1 + Kc * t ^ 3) ^ 2 := by
      have h3 : 0 ≤ 1 - Kc * t ^ 3 - (Kc * t ^ 3) ^ 2 := by nlinarith only [hx0, hx]
      nlinarith only [mul_nonneg hx0 h3]
    calc uctMderiv s = uctMderiv s * 1 := (mul_one _).symm
      _ ≤ uctMderiv s * ((1 - Kc * t ^ 3) * (1 + Kc * t ^ 3) ^ 2) := mul_le_mul_of_nonneg_left key hMpos.le
      _ = (uctMderiv s * (1 - Kc * t ^ 3)) * (1 + Kc * t ^ 3) ^ 2 := by ring
      _ ≤ R' * (1 + Kc * t ^ 3) ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [h2]) (sq_nonneg _)
      _ ≤ R' * Real.exp (2 * (Kc * t ^ 3)) := by
          gcongr
          calc (1 + Kc * t ^ 3) ^ 2 ≤ (Real.exp (Kc * t ^ 3)) ^ 2 := by
                gcongr; linarith only [Real.add_one_le_exp (Kc * t ^ 3)]
            _ = Real.exp (2 * (Kc * t ^ 3)) := by rw [← Real.exp_nat_mul]; norm_num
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
  -- the product bound
  set Ssum : ℝ := (1 / 12 + 2 * Kv * Kc + M + 2 * π * Kc + 2 * Kc + Kl * Kc / (4 * m0)) * t ^ 3 with hSsum
  have hSgt3 : Sg * t ^ 3 = Ssum + Kc * t ^ 3 := by rw [hSsum, hSg]; ring
  have hb : q * Mt ≤ Evt * cst * Ms * Real.exp Ssum := by
    have a1 : Real.exp Λ ≤ Real.exp ((1 / 12 + 2 * Kv * Kc) * t ^ 3) := Real.exp_le_exp.mpr hΛ
    have a2 : 1 + M * t ^ 4 ≤ Real.exp (M * t ^ 3) := by
      nlinarith only [Real.add_one_le_exp (M * t ^ 3), ht4, hM0, mul_le_mul_of_nonneg_left ht4 hM0]
    calc q * Mt = (Real.exp Λ * Evt * (1 + M * t ^ 4) * cs) * Mt := rfl
      _ ≤ (Real.exp ((1 / 12 + 2 * Kv * Kc) * t ^ 3) * Evt * Real.exp (M * t ^ 3) * (cst * Real.exp (2 * π * Kc * t ^ 3))) *
          (Ms * Real.exp ((2 * Kc + Kl * Kc / (4 * m0)) * t ^ 3)) := by gcongr
      _ = Evt * cst * Ms * Real.exp Ssum := by
          have : Ssum = (1 / 12 + 2 * Kv * Kc) * t ^ 3 + M * t ^ 3 + 2 * π * Kc * t ^ 3 +
              (2 * Kc + Kl * Kc / (4 * m0)) * t ^ 3 := by rw [hSsum]; ring
          rw [this, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  have hexp_bd : Real.exp (2 * (Sg * t ^ 3)) ≤ (1 + 4 * Sg * t ^ 3) ^ 2 := by
    have h1 : |2 * (Sg * t ^ 3)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; linarith only [hSgt]
    have h2 := (abs_le.mp (Real.abs_exp_sub_one_le h1)).2
    rw [abs_of_nonneg (by positivity)] at h2
    have h3 : Real.exp (2 * (Sg * t ^ 3)) ≤ 1 + 4 * Sg * t ^ 3 := by linarith only [h2]
    nlinarith only [h3, mul_nonneg hSg0 (pow_nonneg ht0.le 3)]
  have hkey : q ^ 2 * Mt ^ 2 ≤ ((1 + 4 * Sg * t ^ 3) * Evt * cst) ^ 2 * (Ms * R') := by
    calc q ^ 2 * Mt ^ 2 = (q * Mt) ^ 2 := by ring
      _ ≤ (Evt * cst * Ms * Real.exp Ssum) ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
      _ = Evt ^ 2 * cst ^ 2 * (Ms * Ms) * Real.exp (2 * Ssum) := by
          rw [mul_pow, mul_pow, mul_pow, _root_.sq (Real.exp Ssum), ← Real.exp_add]; ring_nf
      _ ≤ Evt ^ 2 * cst ^ 2 * (Ms * (R' * Real.exp (2 * (Kc * t ^ 3)))) * Real.exp (2 * Ssum) := by
          gcongr
      _ = Evt ^ 2 * cst ^ 2 * (Ms * R') * Real.exp (2 * (Sg * t ^ 3)) := by
          rw [hSgt3, mul_add, Real.exp_add]; ring_nf
      _ ≤ _ := by
          rw [mul_pow, mul_pow]
          have : 0 ≤ Evt ^ 2 * cst ^ 2 * (Ms * R') := by positivity
          nlinarith only [mul_le_mul_of_nonneg_left hexp_bd this]
  have hZ : s * (pf * s ^ (-(1 / 2 : ℝ))) * Real.sqrt (2 * π / μ) =
      π * Real.sqrt (π / 3) * (Real.sqrt c)⁻¹ * (Real.sqrt (Ms * R'))⁻¹ := by
    have hZ0 : 0 ≤ s * (pf * s ^ (-(1 / 2 : ℝ))) * Real.sqrt (2 * π / μ) := by positivity
    have hR0 : 0 ≤ π * Real.sqrt (π / 3) * (Real.sqrt c)⁻¹ * (Real.sqrt (Ms * R'))⁻¹ := by positivity
    refine (sq_eq_sq₀ hZ0 hR0).mp ?_
    rw [mul_pow, mul_pow, hg2, Real.sq_sqrt (by positivity), mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hμ]
    field_simp
    norm_num
  have hT1 : q * (Real.sqrt (Ms * R'))⁻¹ ≤ (1 + 4 * Sg * t ^ 3) * Evt * cst / Mt := by
    have hP0 : 0 ≤ q * (Real.sqrt (Ms * R'))⁻¹ := by positivity
    have hR0 : 0 ≤ (1 + 4 * Sg * t ^ 3) * Evt * cst / Mt := by positivity
    refine (pow_le_pow_iff_left₀ hP0 hR0 (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), div_pow, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact hkey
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
    _ ≤ |uctCAi| * (π ^ 2 / 4) * Real.sqrt (π / 3) * c⁻¹ * ((1 + 4 * Sg * t ^ 3) * Evt * cst / Mt) := by
        gcongr
    _ = _ := by rw [hu']; field_simp

/-- info: 'FormalResearch.SignUncertainty.hhatRatioA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatRatioA

end FormalResearch.SignUncertainty
