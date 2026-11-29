/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidCoeff
public import FormalResearch.SignUncertainty.FctWarpMidLinear
public import FormalResearch.SignUncertainty.FctWarpMidClose
public import FormalResearch.SignUncertainty.FctWarpMidSaddleId
public import FormalResearch.SignUncertainty.FctWarpWinMu

/-!
# Middle band: lower bound for the cut-off amplitude transform (`fct:warp-mid`)

* `MidNewtonBand`: **the one open analytic input of the middle band** (the Newton divided-difference remainder of
  the paper, `fct:newton-rem` with the amplitude classes of `fct:warp-mid`), stated for the *whole* band
  `S_w c^{-2/3} ≤ L ≤ 3δ_L` (`ℓ = c^{1/2} L ≤ 2.54`): for the rescaled saddle value `ρ' = e^{-s₀} ρ₊` and the
  quadratic Bleistein model `midModelS` (equal to `1` at `u = 0` and to `ρ'` at `u₀ = 2√v`), the transform of the
  cut-off remainder `χ (e^{-s₀} μ - M₀)` is `O(Cu c^{-17/12} u₀⁴ + C c^{-4/3} u₀² + C c^{-5/3} u₀⁴)`, with the stiff
  constant `Cu` independent of `K₄` (the compensator class), and `|s₀| ≤ Cu c^{-17/12}` (`μ(0) = e^{s₀}`).
  Its ingredients exist for the Airy window only (`mid_newton_concrete`, `ℓ ≤ S_w c^{-1/6}`); the `ℓ`-uniform
  `J₀`-part is `mid_J0_decomp`, the `δJ` part and the pieces algebra still need the two-scale classes.
* `mid_S_total_lower` (proved from `MidNewtonBand`): `Re 𝒮_û[χ μ] ≥ 2π^{3/2}(½ Ai(û)² + v^{-1/2}(c_g K₄ L² - C_m (c^{-1}L^{1/2} +
  c^{-2/3} L + c^{-2} L^{-1})))` for `K₄ ≥ K₄^{(0)}`: exact Bleistein identity and Airy-energy bound for the quadratic
  model (`mid_model_lower_at`), coefficient bounds (`mid_bleistein_coeff_bounds`), the size calculus `mid_closure`.

Class: proved from the stated input `MidNewtonBand`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctSymA FormalResearch.Special

namespace FormalResearch.SignUncertainty

/-- The saddle value rescaled by `e^{-s₀}`: `ρ' = e^{-s₀} ρ₊`. -/
noncomputable def midRhoScaled (K4 ε c L1 L α s0 : ℝ) : ℂ :=
  ((Real.exp (-s0) : ℝ) : ℂ) * midRhoPlus K4 ε c L1 L α

/-- The quadratic Bleistein model `M₀(u) = 1 + α₁' (2^{-4/3} c^{-2/3} u²) + i γ₁' (2^{-2/3} c^{-1/3} u)` with
`M₀(0) = 1`, `M₀(2√v) = ρ' = e^{-s₀} ρ₊`. -/
noncomputable def midModelS (K4 ε c L1 L α s0 : ℝ) : ℝ → ℂ :=
  midPoly
    ((((midRhoScaled K4 ε c L1 L α s0).re - 1) /
        fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c (concreteBoxS K4 ε c)) (L, α) *
      (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)
    (Complex.I * (((midRhoScaled K4 ε c L1 L α s0).im /
        Real.sqrt (fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c (concreteBoxS K4 ε c)) (L, α)) *
      (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ))

/-- **Open input of the middle band** (Newton remainder of the cut-off amplitude, whole band): see the module
docstring. -/
def MidNewtonBand : Prop :=
  ∃ Cu Cn : ℝ, 0 ≤ Cu ∧ 0 ≤ Cn ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∀ (h : FctWarpSolveStmt K4) {Sw : ℝ},
    900 ≤ Sw → ∃ C c₀ : ℝ, 0 ≤ C ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 * FctSym.physDelta c →
      (let α := fctWarpAlpha h ε c
       let L1 := fctWarpL1 h ε c
       let V := concreteInnerV K4 ε c L α
       let v := -winUhat K4 ε c α L
       ∃ s0 : ℝ, |s0| ≤ Cu * c ^ (-(17 / 12 : ℝ)) ∧
         ‖fctS (winUhat K4 ε c α L) (extUc c (fun u =>
            ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
              (((Real.exp (-s0) : ℝ) : ℂ) * winMuMix K4 ε c L1 L α u -
                midModelS K4 ε c L1 L α s0 u)))‖ ≤
           Cn * (Cu * c ^ (-(17 / 12 : ℝ)) * (2 * Real.sqrt v) ^ (4 : ℝ) +
             C * c ^ (-(4 / 3 : ℝ)) * (2 * Real.sqrt v) ^ (2 : ℝ) +
             C * c ^ (-(5 / 3 : ℝ)) * (2 * Real.sqrt v) ^ (4 : ℝ)))

/-! ### Elementary lemmas -/

/-- `chiExt c V · f = extUc c (χ f)`. -/
lemma chiExt_mul_eq_extUc (c : ℝ) (V : ℝ → ℝ) (f : ℝ → ℂ) :
    (fun u => chiExt c V u * f u) = extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * f u) := by
  funext u
  unfold chiExt extUc
  split_ifs <;> simp

/-- Linearity: `χ μ = e (χ m) + e (χ (e⁻¹ μ - m))`. -/
lemma mid_split_S {c û : ℝ} (hc : 0 < c) {χ μ m : ℝ → ℂ} {e ei : ℂ} (hei : e * ei = 1)
    (hχ : ContinuousOn χ (Icc 0 (fctUc c))) (hμ : ContinuousOn μ (Icc 0 (fctUc c)))
    (hm : ContinuousOn m (Icc 0 (fctUc c))) :
    fctS û (extUc c (fun u => χ u * μ u)) =
      e * (fctS û (extUc c (fun u => χ u * m u)) + fctS û (extUc c (fun u => χ u * (ei * μ u - m u)))) := by
  have h1 : ContinuousOn (fun u => χ u * m u) (Icc 0 (fctUc c)) := hχ.mul hm
  have h2 : ContinuousOn (fun u => χ u * (ei * μ u - m u)) (Icc 0 (fctUc c)) :=
    hχ.mul ((continuousOn_const.mul hμ).sub hm)
  have := fctS_extUc_lin (û := û) hc h1 h2 e e
  have hfun : (fun u => χ u * μ u) = fun u => e * (χ u * m u) + e * (χ u * (ei * μ u - m u)) := by
    funext u; linear_combination (χ u * μ u) * hei.symm
  rw [hfun, this]
  ring

/-- If `W ≥ e (M - N)` with `M ≥ M₀`, `e > 0`, `|e - 1| ≤ 2σ`, then `W ≥ (M₀ - N) - 2σ |M₀ - N|`. -/
lemma mid_scale_mul {W e M M0 N σ : ℝ} (he : 0 < e) (he1 : |e - 1| ≤ 2 * σ) (hM : M0 ≤ M)
    (hW : e * (M - N) ≤ W) : (M0 - N) - 2 * σ * |M0 - N| ≤ W := by
  have h1 : e * (M0 - N) ≤ e * (M - N) := mul_le_mul_of_nonneg_left (by linarith only [hM]) he.le
  obtain ⟨hl, hu⟩ := abs_le.mp he1
  have hσ : 0 ≤ σ := by
    have := abs_nonneg (e - 1); linarith only [this, he1]
  have h2 : (M0 - N) - 2 * σ * |M0 - N| ≤ e * (M0 - N) := by
    rcases le_total 0 (M0 - N) with hp | hp
    · rw [abs_of_nonneg hp]; nlinarith only [mul_nonneg (by linarith only [hl] : 0 ≤ e - (1 - 2 * σ)) hp]
    · rw [abs_of_nonpos hp]
      nlinarith only [mul_nonneg (by linarith only [hu] : 0 ≤ (1 + 2 * σ) - e) (by linarith only [hp] : 0 ≤ -(M0 - N))]
  linarith only [h1, h2, hW]

/-! ### Numerics of the band in the variables `t⁻¹ = c^{-1/12}`, `x = 2√v` -/

/-! ### The final arithmetic -/

/-- The size calculus of the lower bound, in abstract reals (`x = 2√v`, `s = v^{-1/2}`, `σ = Cu t^{17}`). -/
lemma mid_final_arith {π32 cA CA cg K4 L ti x s σ Cu Cm Cmcl Ce K8 Kn Ct Ctl Kb P Eb Bq Ai2 N W : ℝ}
    (hpi : 0 < π32) (hcA : 0 < cA) (hCA : 0 ≤ CA) (hcg : cg = cA / 192)
    (hCu : 0 ≤ Cu) (hti0 : 0 < ti) (hti1 : ti ≤ 1) (hxti : x * ti ≤ 3) (hx20 : 20 ≤ x) (hxs : x * s = 2)
    (hσ : σ = Cu * ti ^ 17) (hCm : Cm = Cmcl / (4 * π32) + CA / 2 * Kb) (hCmcl : 0 ≤ Cmcl)
    (hK8 : K8 = 4 * π32 * (2 * CA + cA)) (hCe : Ce = 3 * Ct * Ctl + 2 * Cu * (K8 + 3 * Ct * Ctl + Kn))
    (hCt : 0 ≤ Ct) (hCtl : 0 ≤ Ctl) (hKn : 0 ≤ Kn)
    (hP : K4 * L ^ 2 / 48 ≤ P) (hP2 : P ≤ 1 / 2) (hP0 : 0 ≤ P)
    (hEb0 : 0 ≤ Eb) (hEb3 : Eb ≤ 3) (hEb : Eb ≤ Kb * Bq) (hBq : ti ^ 8 * L ≤ Bq)
    (hAi0 : 0 ≤ Ai2) (hAi : x * Ai2 ≤ 2 * CA) (hN0 : 0 ≤ N) (hxN : x * N ≤ Kn)
    (hclos : x * (N + Ce * ti ^ 17) ≤ 8 * π32 * cg * K4 * L ^ 2 / 2 + Cmcl * (ti ^ 8 * L))
    (hW : (2 * π32 * (1 / 2 * Ai2 + (cA / 2 * P - CA / 2 * Eb) * s) - Ct * Ctl * ti ^ 20 - N) -
      2 * σ * |2 * π32 * (1 / 2 * Ai2 + (cA / 2 * P - CA / 2 * Eb) * s) - Ct * Ctl * ti ^ 20 - N| ≤ W) :
    2 * π32 * (1 / 2 * Ai2 + s * (cg * K4 * L ^ 2 - Cm * Bq)) ≤ W := by
  have hx0 : 0 < x := by linarith only [hx20]
  have hs0 : 0 < s := by
    by_contra h; have h' := not_lt.mp h; nlinarith only [h', hx0, hxs]
  have hTl0 : 0 ≤ Ct * Ctl * ti ^ 20 := by positivity
  set Tl : ℝ := Ct * Ctl * ti ^ 20 with hTl
  set Q : ℝ := cA / 2 * P - CA / 2 * Eb with hQ
  have hAbs : |2 * π32 * (1 / 2 * Ai2 + Q * s) - Tl - N| ≤ π32 * Ai2 + 2 * π32 * s * |Q| + Tl + N := by
    have h1 : Q ≤ |Q| := le_abs_self Q
    have h2 : -Q ≤ |Q| := neg_le_abs Q
    have hc : 0 ≤ 2 * π32 * s := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    have h4 := mul_le_mul_of_nonneg_left h2 hc
    have hAs : 0 ≤ π32 * Ai2 := by positivity
    rw [abs_le]; constructor <;> nlinarith only [h3, h4, hAs, hTl0, hN0]
  have hAbs' : x * |2 * π32 * (1 / 2 * Ai2 + Q * s) - Tl - N| ≤
      π32 * (x * Ai2) + 4 * π32 * |Q| + x * Tl + x * N := by
    have := mul_le_mul_of_nonneg_left hAbs hx0.le
    calc _ ≤ _ := this
      _ = _ := by linear_combination (2 * π32 * |Q|) * hxs
  have hQabs : |Q| ≤ cA / 4 + 3 * CA / 2 := by
    rw [abs_le]; constructor <;> nlinarith only [hQ, hP2, hP0, hEb0, hEb3, hcA, hCA]
  have hti17 : ti ^ 17 ≤ 1 := pow_le_one₀ hti0.le hti1
  have hti19 : ti ^ 19 ≤ ti ^ 17 := pow_le_pow_of_le_one hti0.le hti1 (by norm_num)
  have hxTl : x * Tl ≤ 3 * Ct * Ctl * ti ^ 17 := by
    have h1 : x * Tl = Ct * Ctl * ((x * ti) * ti ^ 19) := by rw [hTl]; ring
    have h2 : (x * ti) * ti ^ 19 ≤ 3 * ti ^ 17 :=
      calc (x * ti) * ti ^ 19 ≤ 3 * ti ^ 19 := mul_le_mul_of_nonneg_right hxti (by positivity)
        _ ≤ 3 * ti ^ 17 := by linarith only [hti19]
    calc x * Tl = Ct * Ctl * ((x * ti) * ti ^ 19) := h1
      _ ≤ Ct * Ctl * (3 * ti ^ 17) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hxTl1 : x * Tl ≤ 3 * Ct * Ctl := by
    have : 3 * Ct * Ctl * ti ^ 17 ≤ 3 * Ct * Ctl * 1 :=
      mul_le_mul_of_nonneg_left hti17 (by positivity)
    linarith only [hxTl, this]
  set R : ℝ := K8 + 3 * Ct * Ctl + Kn with hR
  have hxM : x * |2 * π32 * (1 / 2 * Ai2 + Q * s) - Tl - N| ≤ R := by
    have h1 : π32 * (x * Ai2) ≤ π32 * (2 * CA) := mul_le_mul_of_nonneg_left hAi hpi.le
    have h2 : 4 * π32 * |Q| ≤ 4 * π32 * (cA / 4 + 3 * CA / 2) :=
      mul_le_mul_of_nonneg_left hQabs (by positivity)
    rw [hR, hK8]
    nlinarith only [hAbs', h1, h2, hxTl1, hxN, hpi, hcA, hCA]
  have hR0 : 0 ≤ R := by rw [hR, hK8]; positivity
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have h2σ : 2 * σ * (x * |2 * π32 * (1 / 2 * Ai2 + Q * s) - Tl - N|) ≤ 2 * σ * R :=
    mul_le_mul_of_nonneg_left hxM (by positivity)
  have hσR : x * Tl + 2 * σ * R ≤ x * (Ce * ti ^ 17) := by
    have h1 : 3 * Ct * Ctl * ti ^ 17 + 2 * σ * R = Ce * ti ^ 17 := by
      rw [hσ, hCe, hR]; ring
    have h2 : Ce * ti ^ 17 ≤ x * (Ce * ti ^ 17) := by
      have : 0 ≤ Ce * ti ^ 17 := by
        rw [hCe]; have : 0 ≤ K8 := by rw [hK8]; positivity
        positivity
      nlinarith only [this, hx20]
    linarith only [hxTl, h1, h2]
  -- the lower bound `4π Q`
  have hQlow : 8 * π32 * cg * K4 * L ^ 2 - 2 * π32 * CA * (Kb * Bq) ≤ 4 * π32 * Q := by
    have h1 : cA / 2 * (K4 * L ^ 2 / 48) ≤ cA / 2 * P := mul_le_mul_of_nonneg_left hP (by positivity)
    have h2 : CA / 2 * Eb ≤ CA / 2 * (Kb * Bq) := mul_le_mul_of_nonneg_left hEb (by positivity)
    have h3 : 8 * π32 * cg * K4 * L ^ 2 = 4 * π32 * (cA / 2 * (K4 * L ^ 2 / 48)) := by rw [hcg]; ring
    have h4 : 4 * π32 * (cA / 2 * (K4 * L ^ 2 / 48) - CA / 2 * (Kb * Bq)) ≤ 4 * π32 * Q := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); rw [hQ]; linarith only [h1, h2]
    nlinarith only [h3, h4]
  have hCmeq : 4 * π32 * Cm * Bq = Cmcl * Bq + 2 * π32 * CA * Kb * Bq := by
    rw [hCm]; field_simp; ring
  -- assemble
  have hBq0 : ti ^ 8 * L ≤ Bq := hBq
  have hmain : 0 ≤ x * (W - 2 * π32 * (1 / 2 * Ai2 + s * (cg * K4 * L ^ 2 - Cm * Bq))) := by
    have e1 : x * (2 * π32 * (1 / 2 * Ai2 + Q * s) - Tl - N) =
        π32 * (x * Ai2) + 4 * π32 * Q - x * Tl - x * N := by linear_combination (2 * π32 * Q) * hxs
    have e2 : x * (2 * π32 * (1 / 2 * Ai2 + s * (cg * K4 * L ^ 2 - Cm * Bq))) =
        π32 * (x * Ai2) + 4 * π32 * (cg * K4 * L ^ 2 - Cm * Bq) := by
      linear_combination (2 * π32 * (cg * K4 * L ^ 2 - Cm * Bq)) * hxs
    have e3 : x * W ≥ x * (2 * π32 * (1 / 2 * Ai2 + Q * s) - Tl - N) -
        2 * σ * (x * |2 * π32 * (1 / 2 * Ai2 + Q * s) - Tl - N|) := by
      have := mul_le_mul_of_nonneg_left hW hx0.le
      nlinarith only [this]
    have hc1 : 0 ≤ Cmcl * (Bq - ti ^ 8 * L) := mul_nonneg hCmcl (by linarith only [hBq0])
    have hxx : x * (N + Ce * ti ^ 17) = x * N + x * (Ce * ti ^ 17) := by ring
    nlinarith only [e1, e2, e3, hQlow, hCmeq, hclos, hσR, h2σ, hxx, hc1]
  have := (mul_nonneg_iff_of_pos_left hx0).mp hmain
  linarith only [this]

lemma mid_geom_numeric {c v L : ℝ} (hc : 1 ≤ c) (hv : 100 ≤ v) (hvhi : v ≤ 1.67 * c ^ (1 / 6 : ℝ))
    (hvc : v ≤ 2 * (100 / 92) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * L) :
    0 < c ^ (-(1 / 12 : ℝ)) ∧ c ^ (-(1 / 12 : ℝ)) ≤ 1 ∧ 20 ≤ 2 * Real.sqrt v ∧
      2 * Real.sqrt v * c ^ (-(1 / 12 : ℝ)) ≤ 3 ∧
      (2 * Real.sqrt v) ^ 2 * (c ^ (-(1 / 12 : ℝ))) ^ 8 ≤
        4 * (2 * (100 / 92) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * L := by
  have hc0 : 0 < c := by linarith
  have hti0 : 0 < c ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  refine ⟨hti0, Real.rpow_le_one_of_one_le_of_nonpos hc (by norm_num), ?_, ?_, ?_⟩
  · have : (10 : ℝ) ≤ Real.sqrt v := by
      rw [show (10 : ℝ) = Real.sqrt 100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hv
    linarith
  · have hs : Real.sqrt v ≤ 1.3 * c ^ (1 / 12 : ℝ) := by
      have h1 : Real.sqrt v ≤ Real.sqrt (1.67 * c ^ (1 / 6 : ℝ)) := Real.sqrt_le_sqrt hvhi
      have h2 : Real.sqrt (1.67 * c ^ (1 / 6 : ℝ)) = Real.sqrt 1.67 * c ^ (1 / 12 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), show c ^ (1 / 6 : ℝ) = (c ^ (1 / 12 : ℝ)) ^ 2 by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num,
          Real.sqrt_sq (Real.rpow_nonneg hc0.le _)]
      have h3 : Real.sqrt 1.67 ≤ 1.3 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc Real.sqrt v ≤ Real.sqrt 1.67 * c ^ (1 / 12 : ℝ) := h1.trans h2.le
        _ ≤ 1.3 * c ^ (1 / 12 : ℝ) := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hc0.le _)
    have hmul : c ^ (1 / 12 : ℝ) * c ^ (-(1 / 12 : ℝ)) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    calc 2 * Real.sqrt v * c ^ (-(1 / 12 : ℝ)) ≤ 2 * (1.3 * c ^ (1 / 12 : ℝ)) * c ^ (-(1 / 12 : ℝ)) := by gcongr
      _ = 2.6 * (c ^ (1 / 12 : ℝ) * c ^ (-(1 / 12 : ℝ))) := by ring
      _ ≤ 3 := by rw [hmul]; norm_num
  · have hv0 : 0 ≤ v := by linarith
    have h8 : (c ^ (-(1 / 12 : ℝ))) ^ 8 = c ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    have hsq : (2 * Real.sqrt v) ^ 2 = 4 * v := by
      rw [mul_pow, Real.sq_sqrt hv0]; ring
    rw [h8, hsq]
    have hm : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    have : 4 * v * c ^ (-(2 / 3 : ℝ)) ≤ 4 * (2 * (100 / 92) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) *
        c ^ (2 / 3 : ℝ) * L) * c ^ (-(2 / 3 : ℝ)) := by gcongr
    calc 4 * v * c ^ (-(2 / 3 : ℝ)) ≤ _ := this
      _ = 4 * (2 * (100 / 92) * (2 : ℝ) ^ (-(2 / 3 : ℝ))) * L * (c ^ (2 / 3 : ℝ) * c ^ (-(2 / 3 : ℝ))) := by ring
      _ = _ := by rw [mul_comm (c ^ (2 / 3 : ℝ)), hm, mul_one]

lemma mid_U_le {c v : ℝ} (hc : 1 ≤ c) (hvhi : v ≤ 1.67 * c ^ (1 / 6 : ℝ)) : 2.1 * Real.sqrt v ≤ fctUc c := by
  have hc0 : 0 < c := by linarith
  have hs : Real.sqrt v ≤ 1.3 * c ^ (1 / 12 : ℝ) := by
    have h1 : Real.sqrt v ≤ Real.sqrt (1.67 * c ^ (1 / 6 : ℝ)) := Real.sqrt_le_sqrt hvhi
    have h2 : Real.sqrt (1.67 * c ^ (1 / 6 : ℝ)) = Real.sqrt 1.67 * c ^ (1 / 12 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), show c ^ (1 / 6 : ℝ) = (c ^ (1 / 12 : ℝ)) ^ 2 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num,
        Real.sqrt_sq (Real.rpow_nonneg hc0.le _)]
    have h3 : Real.sqrt 1.67 ≤ 1.3 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc Real.sqrt v ≤ Real.sqrt 1.67 * c ^ (1 / 12 : ℝ) := h1.trans h2.le
      _ ≤ 1.3 * c ^ (1 / 12 : ℝ) := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hc0.le _)
  unfold fctUc
  have h0 := Real.rpow_nonneg hc0.le ((1 : ℝ) / 12)
  have : (1 : ℝ) / 12 = 1 / 12 := rfl
  nlinarith only [hs, h0]

lemma mid_T_nonneg {c : ℝ} (hc : 1 ≤ c) {V : ℝ → ℝ} (hV : ∀ y ∈ Yint, 0 ≤ V y) {u : ℝ}
    (hu : u ∈ Icc 0 (fctUc c)) : 0 ≤ fctInnerT c V u := by
  have hc0 : 0 < c := by linarith
  have h35 := fctInnerY_mem_35 hc hu
  have hY : fctInnerY c u ∈ Yint := ⟨by linarith [h35.1], by linarith [h35.2]⟩
  have hV0 := hV _ hY
  unfold fctInnerT
  have : 0 ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) * u := by
    have := hu.1; positivity
  exact mul_nonneg this (by simpa [fctInnerY] using hV0)

/-- `χ = 1` on `[0, U]` when `0 ≤ T ≤ 1.84 τ₁` there and `U ≤ U_c`. -/
lemma mid_chi_plateau {c : ℝ} {V : ℝ → ℝ} {U : ℝ} (hc : 0 < c) (hU : U ≤ fctUc c)
    (hT : ∀ u ∈ Icc 0 U, 0 ≤ fctInnerT c V u ∧ fctInnerT c V u ≤ 1.84 * c ^ (-(1 / 4 : ℝ))) :
    ∀ u ∈ Icc 0 U, (1 : ℂ) - chiExt c V u = 0 := by
  intro u hu
  have hle : u ≤ fctUc c := hu.2.trans hU
  have hτ : 0 < c ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hc _
  obtain ⟨h0, h1⟩ := hT u hu
  have hx : |fctInnerT c V u / fctTau1 c| ≤ 1.85 := by
    unfold fctTau1
    rw [abs_of_nonneg (div_nonneg h0 hτ.le), div_le_iff₀ hτ]
    nlinarith only [h1, hτ]
  have hchi : fctInnerChi outerChiIn c V u = 1 := by
    unfold fctInnerChi
    exact outerChiIn_cutoff.one _ hx
  simp [chiExt, extUc, hle, hchi]

/-! ### The lower bound -/

/-- **Lower bound of the cut-off amplitude transform on the middle band** (from `MidNewtonBand`). -/
theorem mid_S_total_lower (hN : MidNewtonBand) :
    ∃ K4z cg : ℝ, 1 ≤ K4z ∧ 0 < cg ∧ ∀ {K4 : ℝ}, K4z ≤ K4 → ∀ (h : FctWarpSolveStmt K4) {Sw : ℝ},
      900 ≤ Sw → ∃ Cm c₀ : ℝ, 0 ≤ Cm ∧ 15000 ≤ c₀ ∧ ∀ {ε c L : ℝ}, (ε = 1 ∨ ε = -1) → c₀ ≤ c →
        Sw * c ^ (-(2 / 3 : ℝ)) ≤ L → L ≤ 3 * FctSym.physDelta c →
        MidBandGeom h ε c L Sw ∧
        (let α := fctWarpAlpha h ε c
         let L1 := fctWarpL1 h ε c
         let v := -winUhat K4 ε c α L
         2 * π ^ (3 / 2 : ℝ) * (1 / 2 * airyAi (winUhat K4 ε c α L) ^ 2 + v ^ (-(1 / 2 : ℝ)) *
            (cg * K4 * L ^ 2 - Cm * (c ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ) + c ^ (-(2 / 3 : ℝ)) * L +
              c ^ (-2 : ℝ) * L⁻¹))) ≤
          (fctS (winUhat K4 ε c α L) (extUc c (fun u =>
            ((fctInnerChi outerChiIn c (concreteInnerV K4 ε c L α) u : ℝ) : ℂ) *
              winMuMix K4 ε c L1 L α u))).re) := by
  obtain ⟨Cu, Cn, hCu, hCn, hNB⟩ := hN
  obtain ⟨K4sec, hK4sec1, hcoef⟩ := mid_bleistein_coeff_bounds
  obtain ⟨cA, CA, hcA, hcACA, hE⟩ := airyEnergy_two_sided
  obtain ⟨Ct, hCt0, hCt⟩ := mid_model_lower_at
  obtain ⟨Cχ, cχ, hB2⟩ := fctInnerB2 outerChiIn_cutoff pbKV_nonneg
  have hπ32 : 0 < π ^ (3 / 2 : ℝ) := by positivity
  set π32 : ℝ := π ^ (3 / 2 : ℝ) with hπ32def
  set m : ℝ := 2 * (100 / 92) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) with hmdef
  have hm : 0 < m := by positivity
  set cg : ℝ := cA / 192 with hcg
  have hcg0 : 0 < cg := by positivity
  have hg0 : 0 < 8 * π32 * cg := by positivity
  obtain ⟨K4cl, hK4cl1, hcl⟩ := mid_closure (m := m) (g0 := 8 * π32 * cg) (Cn := Cn) (Cu := Cu) hm hg0 hCn hCu
  refine ⟨max K4sec K4cl, cg, le_max_of_le_left hK4sec1, hcg0, fun {K4} hK4z h {Sw} hSw => ?_⟩
  have hK4sec : K4sec ≤ K4 := (le_max_left _ _).trans hK4z
  have hK4cl' : K4cl ≤ K4 := (le_max_right _ _).trans hK4z
  have hK41 : 1 ≤ K4 := hK4sec1.trans hK4sec
  obtain ⟨C1, c1, hC10, hc1, hcb⟩ := hcoef hK4sec h hSw
  obtain ⟨C, c2, hC0, hc2, hNband⟩ := hNB hK41 h hSw
  set Bχ1 : ℝ := max (max Cχ 0) 1 with hBχ1
  have hBχ1_1 : 1 ≤ Bχ1 := le_max_right _ _
  set Ctl : ℝ := 3 * 2 ^ 8 * Bχ1 with hCtl
  have hCtl0 : 0 ≤ Ctl := by positivity
  set K8 : ℝ := 4 * π32 * (2 * CA + cA) with hK8
  have hCA0 : 0 ≤ CA := hcA.le.trans hcACA
  have hK80 : 0 ≤ K8 := by positivity
  set Kn : ℝ := Cn * (243 * Cu + 27 * C + 243 * C) with hKn
  have hKn0 : 0 ≤ Kn := by positivity
  set Ce : ℝ := 3 * Ct * Ctl + 2 * Cu * (K8 + 3 * Ct * Ctl + Kn) with hCe
  have hCe0 : 0 ≤ Ce := by positivity
  obtain ⟨Cmcl, hCmcl0, hclos⟩ := hcl hK4cl' hC0 hCe0
  set Kb : ℝ := 3 * C1 + Cu / 100 with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  set Cm : ℝ := Cmcl / (4 * π32) + CA / 2 * Kb with hCm
  have hCm0 : 0 ≤ Cm := by positivity
  obtain ⟨cmu, hcmu15, hmu_cont⟩ := mid_winMuMix_continuousOn hK41
  obtain ⟨c3, hc3, hc3b⟩ := exists_rpow_neg_le (p := 1 / 12) (ε := 1 / (8 * (1 + Cu + C1))) (by norm_num)
    (by have := hCu; have := hC10; positivity)
  refine ⟨Cm, max (max (max 15000 c1) (max c2 cχ)) (max c3 cmu), hCm0, le_max_of_le_left (le_max_of_le_left (le_max_left _ _)),
    fun {ε c L} hε hc hLlo hLhi => ?_⟩
  have hc15 : (15000 : ℝ) ≤ c := le_max_of_le_left (le_max_of_le_left (le_max_left _ _)) |>.trans hc
  have hcc1 : c1 ≤ c := (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))).trans hc
  have hcc2 : c2 ≤ c := (le_max_of_le_left (le_max_of_le_right (le_max_left _ _))).trans hc
  have hccχ : cχ ≤ c := (le_max_of_le_left (le_max_of_le_right (le_max_right _ _))).trans hc
  have hcc3 : c3 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hccmu : cmu ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc1' : 1 ≤ c := by linarith only [hc15]
  have hc0 : 0 < c := by linarith only [hc15]
  set ti : ℝ := c ^ (-(1 / 12 : ℝ)) with hti
  have hti0 : 0 < ti := Real.rpow_pos_of_pos hc0 _
  have hti1 : ti ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1' (by norm_num)
  have htiη : ti ≤ 1 / (8 * (1 + Cu + C1)) := hc3b c hcc3
  have hpow : ∀ n : ℕ, 1 ≤ n → ti ^ n ≤ ti := fun n hn => by
    simpa using pow_le_pow_of_le_one hti0.le hti1 hn
  -- band data
  obtain ⟨hgeom, hrest⟩ := hcb hε hcc1 hLlo hLhi
  obtain ⟨hã, hrho, hlo, hhi, hlo4, hhi4, hE1nn, hγ, hKτ, hτlo, hτhi⟩ := hrest
  refine ⟨hgeom, ?_⟩
  dsimp only
  have hNb := hNband hε hcc2 hLlo hLhi
  dsimp only at hNb
  obtain ⟨s0, hs0, hND⟩ := hNb
  set α := fctWarpAlpha h ε c with hαdef
  set L1 := fctWarpL1 h ε c with hL1def
  set V := concreteInnerV K4 ε c L α with hVdef
  set û := winUhat K4 ε c α L with hûdef
  set v := -û with hvdef
  set ã := fctAtil (concretePhiTilde K4 ε c) (concreteTau0 ε c (concreteBoxS K4 ε c)) (L, α) with hãdef
  set τ₀ := concreteTau0 ε c (concreteBoxS K4 ε c) (L, α) with hτ₀def
  set α₁ := midAlpha1 K4 ε c L1 L α with hα₁def
  set γ₁ := midGamma1 K4 ε c L1 L α with hγ₁def
  set ρ := midRhoPlus K4 ε c L1 L α with hρdef
  have hv_lo : 100 ≤ v := hgeom.hv_lo
  have hv_hi : v ≤ 1.67 * c ^ (1 / 6 : ℝ) := hgeom.hv_hi
  obtain ⟨hti0', hti1', hx20, hx3, hxL⟩ := mid_geom_numeric hc1' hv_lo hv_hi hgeom.hv_comp.2
  set x : ℝ := 2 * Real.sqrt v with hxdef
  have hc17 : c ^ (-(17 / 12 : ℝ)) = ti ^ 17 := by
    rw [hti, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hc16 : c ^ (-(4 / 3 : ℝ)) = ti ^ 16 := by
    rw [hti, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hc20 : c ^ (-(5 / 3 : ℝ)) = ti ^ 20 := by
    rw [hti, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hc8 : c ^ (-(2 / 3 : ℝ)) = ti ^ 8 := by
    rw [hti, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hc6 : c ^ (-(1 / 2 : ℝ)) = ti ^ 6 := by
    rw [hti, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hc24 : c ^ (-2 : ℝ) = ti ^ 24 := by
    rw [hti, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hc12 : c ^ (-1 : ℝ) = ti ^ 12 := by
    rw [hti, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  -- the size of `σ`
  set σ : ℝ := Cu * ti ^ 17 with hσdef
  have hσ0 : 0 ≤ σ := by positivity
  have hCuti : Cu * ti ≤ 1 / 8 := by
    have h1 : Cu * ti ≤ Cu * (1 / (8 * (1 + Cu + C1))) := mul_le_mul_of_nonneg_left htiη hCu
    have h2 : Cu * (1 / (8 * (1 + Cu + C1))) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hCu, hC10]
    linarith only [h1, h2]
  have hC1ti : C1 * ti ≤ 1 / 8 := by
    have h1 : C1 * ti ≤ C1 * (1 / (8 * (1 + Cu + C1))) := mul_le_mul_of_nonneg_left htiη hC10
    have h2 : C1 * (1 / (8 * (1 + Cu + C1))) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hCu, hC10]
    linarith only [h1, h2]
  have hσ8 : σ ≤ 1 / 8 := by
    have : σ ≤ Cu * ti := mul_le_mul_of_nonneg_left (hpow 17 (by norm_num)) hCu
    linarith only [this, hCuti]
  have hs0' : |s0| ≤ σ := by rw [← hc17] at hσdef; rw [hσdef]; exact hs0
  -- `b = √ã`, the coefficients
  set b : ℝ := Real.sqrt ã with hbdef
  have hb0 : 0 < b := Real.sqrt_pos.mpr hã
  have hbsq : b ^ 2 = ã := Real.sq_sqrt hã.le
  have hvb : v = 2 ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) * b ^ 2 := by
    rw [hbsq, hvdef, hûdef]
    unfold winUhat fctKappa
    ring
  have hX : α₁ * ã = ρ.re - 1 := by
    have := congrArg Complex.re hrho
    simp at this
    linarith only [this]
  have hY : γ₁ * b = ρ.im := by
    have := congrArg Complex.im hrho
    simp at this
    linarith only [this]
  have hL_ub : L ≤ 2.468 * ti ^ 6 := by rw [← hc6]; exact hgeom.hL_ub
  have hL_lb : 900 * ti ^ 8 ≤ L := by
    rw [← hc8]; exact le_trans (mul_le_mul_of_nonneg_right hSw (Real.rpow_nonneg hc0.le _)) hLlo
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL_lb
  have hti8L : ti ^ 8 * L ≤ 2.468 * ti := by
    have h1 : ti ^ 8 * L ≤ ti ^ 8 * (2.468 * ti ^ 6) := mul_le_mul_of_nonneg_left hL_ub (by positivity)
    have h2 : ti ^ 8 * (2.468 * ti ^ 6) = 2.468 * ti ^ 14 := by ring
    have h3 : ti ^ 14 ≤ ti := hpow 14 (by norm_num)
    nlinarith only [h1, h2, h3]
  have hti24L : ti ^ 24 * L⁻¹ ≤ ti := by
    have h1 : L⁻¹ ≤ (900 * ti ^ 8)⁻¹ := inv_anti₀ (by positivity) hL_lb
    have h2 : ti ^ 24 * (900 * ti ^ 8)⁻¹ = ti ^ 16 / 900 := by
      field_simp
    have h3 : ti ^ 16 ≤ ti := hpow 16 (by norm_num)
    calc ti ^ 24 * L⁻¹ ≤ ti ^ 24 * (900 * ti ^ 8)⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ti ^ 16 / 900 := h2
      _ ≤ ti := by linarith only [h3, hti0]
  have hE1le : C1 * (c ^ (-(2 / 3 : ℝ)) * L + c ^ (-2 : ℝ) * L⁻¹) ≤ 1 := by
    rw [hc8, hc24]
    have : C1 * (ti ^ 8 * L + ti ^ 24 * L⁻¹) ≤ C1 * (2.468 * ti + ti) :=
      mul_le_mul_of_nonneg_left (by linarith only [hti8L, hti24L]) hC10
    nlinarith only [this, hC1ti, hC10, hti0]
  -- rescaled coefficients
  have hexp_pos : 0 < Real.exp (-s0) := Real.exp_pos _
  set X' : ℝ := Real.exp (-s0) * (1 + α₁ * ã) - 1 with hX'
  have hscale := mid_scale_bounds (X := α₁ * ã) (Y := γ₁ * b) (s := s0) (σ := σ) (P := 1 / 3 * K4 * τ₀ ^ 4)
    (E1 := C1 * (c ^ (-(2 / 3 : ℝ)) * L + c ^ (-2 : ℝ) * L⁻¹)) hs0' hσ8
    (by have := hτlo; positivity) (by nlinarith only [hKτ, hK41]) hE1nn hE1le hhi (abs_le.mpr ⟨hlo4, hhi4⟩)
  obtain ⟨hsc1, hsc2, hsc3⟩ := hscale
  have hρre : (midRhoScaled K4 ε c L1 L α s0).re = Real.exp (-s0) * (1 + α₁ * ã) := by
    unfold midRhoScaled
    rw [Complex.re_ofReal_mul, hX]
    have : ρ.re = ρ.re - 1 + 1 := by ring
    rw [← hX] at this
    simp only [hρdef] at this ⊢
    linarith only [this]
  have hρim : (midRhoScaled K4 ε c L1 L α s0).im = Real.exp (-s0) * (γ₁ * b) := by
    have h1 : (midRhoScaled K4 ε c L1 L α s0).im = Real.exp (-s0) * ρ.im := by
      unfold midRhoScaled; exact Complex.im_ofReal_mul _ _
    rw [h1, hY]
  have hexp1 : |Real.exp s0 - 1| ≤ 2 * σ := by
    have := Real.abs_exp_sub_one_le (x := s0) (by linarith only [hs0', hσ8, abs_le.mp (le_refl |s0|)])
    linarith only [this, hs0']
  have hexp1' : |Real.exp (-s0) - 1| ≤ 2 * σ := by
    have := Real.abs_exp_sub_one_le (x := -s0) (by rw [abs_neg]; linarith only [hs0', hσ8])
    rw [abs_neg] at this
    linarith only [this, hs0']
  -- plateau and cut-off class
  have hU_le : 2.1 * Real.sqrt v ≤ fctUc c := mid_U_le hc1' hv_hi
  have hplat0 : ∀ u ∈ Icc (0 : ℝ) (2.1 * Real.sqrt v), (1 : ℂ) - chiExt c V u = 0 := by
    refine mid_chi_plateau hc0 hU_le (fun u hu => ⟨?_, hgeom.hT_cut u hu⟩)
    exact mid_T_nonneg hc1' (fun y hy => (hgeom.hbd_V y hy).1) ⟨hu.1, hu.2.trans hU_le⟩
  have hb2 := hB2 c hccχ V hgeom.hjets_V
  have hCχle : Cχ ≤ Bχ1 := (le_max_left _ _).trans (le_max_left _ _)
  have hsym := win_one_sub_chi_sym20 (c := c) (V := V) (B_χ := Bχ1) hc1' (by linarith only [hBχ1_1])
    (hb2.2.2.2.1.mono_B Icc_subset_Ici_self hCχle) hb2.1 hb2.2.2.2.2
  have hchi : FctSymCls 8 20 (Bχ1 * ti ^ 20) (fun u => 1 - chiExt c V u) :=
    hsym.1.mono_B Set.Subset.rfl (le_of_eq (by rw [max_eq_left hBχ1_1, hc20]))
  obtain ⟨hAi1, hAi2⟩ := hE (v := v) (by linarith only [hv_lo])
  have hûv : û = -v := by rw [hvdef]; ring
  have hk : (ρ.re - 1 + 0) = ρ.re - 1 := by ring
  have hkb : (midRhoScaled K4 ε c L1 L α s0).re - 1 = Real.exp (-s0) * (1 + α₁ * ã) - 1 := by
    rw [hρre]
  have hα0b : (((midRhoScaled K4 ε c L1 L α s0).re - 1) / ã) * b ^ 2 =
      (midRhoScaled K4 ε c L1 L α s0).re - 1 := by
    rw [hbsq]; exact div_mul_cancel₀ _ hã.ne'
  have hP1 : (1 / 3 * K4 * τ₀ ^ 4) - (C1 * (c ^ (-(2 / 3 : ℝ)) * L + c ^ (-2 : ℝ) * L⁻¹) + 5 * σ) ≤
      -((((midRhoScaled K4 ε c L1 L α s0).re - 1) / ã) * b ^ 2) := by
    rw [hα0b, hkb]; linarith only [hsc1]
  have hα0ge : -(1 / 2 : ℝ) ≤ (((midRhoScaled K4 ε c L1 L α s0).re - 1) / ã) * b ^ 2 := by
    rw [hα0b, hkb]; linarith only [hsc2]
  have hPhi : 1 / 3 * K4 * τ₀ ^ 4 ≤ 1 / 2 := by nlinarith only [hKτ]
  have hPnn : 0 ≤ 1 / 3 * K4 * τ₀ ^ 4 := by have := hτlo; positivity
  have hE5 : 0 ≤ C1 * (c ^ (-(2 / 3 : ℝ)) * L + c ^ (-2 : ℝ) * L⁻¹) + 5 * σ := by
    have := hE1nn; linarith only [this, hσ0]
  have hmodel := hCt (cA := cA) (CA := CA) (c := c) (v := v) (b := b)
    (α₁ := ((midRhoScaled K4 ε c L1 L α s0).re - 1) / ã) (γ₁ := (midRhoScaled K4 ε c L1 L α s0).im / b)
    (P := 1 / 3 * K4 * τ₀ ^ 4) (E₁ := C1 * (c ^ (-(2 / 3 : ℝ)) * L + c ^ (-2 : ℝ) * L⁻¹) + 5 * σ)
    (Bχ := Bχ1 * ti ^ 20) (U := 2.1 * Real.sqrt v) (V := V) hc0 hv_lo hb0 hvb hcA ⟨hAi1, hAi2⟩ hP1 hα0ge
    hPhi hPnn hE5 le_rfl (by positivity) hchi hplat0
  rw [← hûv] at hmodel
  set ρ' := midRhoScaled K4 ε c L1 L α s0 with hρ'def
  set p : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ)) with hpdef
  set q : ℝ := c ^ (2 / 3 : ℝ) with hqdef
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < q := by positivity
  have hp3 : p ^ 3 = 1 / 4 := by
    rw [hpdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (-(2 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -2 by norm_num, Real.rpow_neg (by norm_num)]; norm_num
  have hp2 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) = p ^ 2 := by
    rw [hpdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hq1 : c ^ (-(2 / 3 : ℝ)) = q⁻¹ := by rw [hqdef, Real.rpow_neg hc0.le]
  have hq3 : (c ^ (-(1 / 3 : ℝ))) ^ 2 = q⁻¹ := by
    rw [← hq1, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
  have hvb' : v = p * q * ã := by rw [hvb, hbsq]
  have hv0 : 0 < v := by linarith only [hv_lo]
  have ha_eq : ((ρ'.re - 1) / ã * p ^ 2 * q⁻¹ : ℝ) = (ρ'.re - 1) / (4 * v) := by
    rw [hvb']
    field_simp
    rw [hp3]; ring
  have hw2 : (p * c ^ (-(1 / 3 : ℝ)) / b) ^ 2 = 1 / (4 * v) := by
    rw [div_pow, mul_pow, hq3, hbsq, hvb']
    field_simp
    rw [hp3]; norm_num
  have hw : p * c ^ (-(1 / 3 : ℝ)) / b ≤ 1 / 20 := by
    by_contra h
    have h' := not_le.mp h
    have h1 : (1 / 20 : ℝ) ^ 2 < (p * c ^ (-(1 / 3 : ℝ)) / b) ^ 2 := pow_lt_pow_left₀ h' (by norm_num) (by norm_num)
    rw [hw2] at h1
    have h2 : 1 / (4 * v) ≤ 1 / 400 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hv_lo]
    linarith only [h1, h2]
  have he'5 : Real.exp (-s0) ≤ 5 / 4 := by
    have := abs_le.mp hexp1'; linarith only [this.2, hσ8]
  have hr1 : |ρ'.re - 1| ≤ 1 := by
    have hX4 := hhi4
    have hup : Real.exp (-s0) * (1 + α₁ * ã) ≤ 5 / 4 * (5 / 4) :=
      mul_le_mul he'5 (by linarith only [hX4]) (by linarith only [hlo4]) (by norm_num)
    rw [abs_le]; constructor
    · rw [hρre]; linarith only [hsc2]
    · rw [hρre]; linarith only [hup]
  have hna : ‖((((ρ'.re - 1) / ã * (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) : ℝ)) : ℂ)‖ ≤ 1 / 400 := by
    rw [Complex.norm_real, Real.norm_eq_abs, hp2, hq1, ha_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * v),
      div_le_iff₀ (by positivity)]
    nlinarith only [hr1, hv_lo]
  have hγb : |γ₁ * b| ≤ 2.468 / 8 := by
    have h1 : |γ₁ * b| ≤ C1 * (c ^ (-(2 / 3 : ℝ)) * L) := hγ
    rw [hc8] at h1
    have h2 : C1 * (ti ^ 8 * L) ≤ C1 * (2.468 * ti) := mul_le_mul_of_nonneg_left hti8L hC10
    nlinarith only [h1, h2, hC1ti]
  have hρim_abs : |ρ'.im| ≤ 1 := by
    rw [hρim, abs_mul, abs_of_pos hexp_pos]
    nlinarith only [hγb, he'5, abs_nonneg (γ₁ * b), hexp_pos]
  have hng : ‖Complex.I * ((ρ'.im / b * p * c ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)‖ ≤ 1 / 20 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hw0 : 0 ≤ p * c ^ (-(1 / 3 : ℝ)) / b := by positivity
    have : ρ'.im / b * p * c ^ (-(1 / 3 : ℝ)) = ρ'.im * (p * c ^ (-(1 / 3 : ℝ)) / b) := by ring
    rw [this, abs_mul, abs_of_nonneg hw0]
    nlinarith only [hρim_abs, hw, abs_nonneg ρ'.im, hw0]
  have hUge1 : (1 : ℝ) ≤ 2.1 * Real.sqrt v := by linarith only [hx20, hxdef]
  have hUp : (2.1 * Real.sqrt v) ^ (22 + 1 / 2 - 3 * (8 : ℕ) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hUge1 (by norm_num)
  have hUp0 : 0 ≤ (2.1 * Real.sqrt v) ^ (22 + 1 / 2 - 3 * (8 : ℕ) : ℝ) :=
    Real.rpow_nonneg (by linarith only [hUge1]) _
  have hTlb : ∀ na ng : ℝ, na ≤ 1 / 400 → ng ≤ 1 / 20 → 0 ≤ na → 0 ≤ ng →
      Ct * (2 ^ 8 * (Bχ1 * ti ^ 20) * (1 + na * 2 + ng)) * (2.1 * Real.sqrt v) ^ (22 + 1 / 2 - 3 * (8 : ℕ) : ℝ) ≤
        Ct * Ctl * ti ^ 20 := by
    intro na ng hna' hng' hna0 hng0
    have h1 : 1 + na * 2 + ng ≤ 3 := by linarith only [hna', hng']
    calc _ ≤ Ct * (2 ^ 8 * (Bχ1 * ti ^ 20) * 3) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hCt0) hUp hUp0 (by positivity)
      _ = Ct * Ctl * ti ^ 20 := by rw [hCtl]; ring
  have hTl := hTlb _ _ hna hng (norm_nonneg _) (norm_nonneg _)
  have hgb : ρ'.im / b * b = ρ'.im := div_mul_cancel₀ _ hb0.ne'
  rw [hgb] at hmodel
  -- the identification: `χ μ = e (χ m) + e (χ (e⁻¹ μ - m))`
  have hvalid : concreteBoxValid K4 ε c := ⟨hK41, hε, hc0, hgeom.hτD_lim, hgeom.hK4τ⟩
  obtain ⟨_, _, _, hSΩ, _, _, hSε, hScV, hPB, _⟩ := concreteBox_spec hvalid
  have hqΩ : (concreteEll1 ε c L, (1 : ℝ), α) ∈ (concreteBoxS K4 ε c).Ω := by
    rw [hSΩ]; exact concreteEll1_mem_OmT hc0 pbellMin_pos.le (hgeom.hdom_all L (right_mem_Icc.mpr hgeom.hL1_le))
  have hχc : ContinuousOn (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ)) (Icc 0 (fctUc c)) :=
    hb2.2.2.1.1.continuousOn
  have hμc : ContinuousOn (winMuMix K4 ε c L1 L α) (Icc 0 (fctUc c)) :=
    hmu_cont hε hccmu hgeom.hτD hgeom.hK4τ hqΩ hgeom.hKV_small hgeom.hjets_V
  have hmc : ContinuousOn (midModelS K4 ε c L1 L α s0) (Icc 0 (fctUc c)) :=
    Continuous.continuousOn (by unfold midModelS midPoly; fun_prop)
  have hei : ((Real.exp s0 : ℝ) : ℂ) * ((Real.exp (-s0) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have hsplit : fctS û (extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * winMuMix K4 ε c L1 L α u)) =
      ((Real.exp s0 : ℝ) : ℂ) * (fctS û (extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
          midModelS K4 ε c L1 L α s0 u)) +
        fctS û (extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
          (((Real.exp (-s0) : ℝ) : ℂ) * winMuMix K4 ε c L1 L α u - midModelS K4 ε c L1 L α s0 u)))) :=
    mid_split_S hc0 hei hχc hμc hmc
  -- the model part
  set Eb : ℝ := C1 * (c ^ (-(2 / 3 : ℝ)) * L + c ^ (-2 : ℝ) * L⁻¹) + 5 * σ + |ρ'.im| with hEbdef
  set Sm : ℂ := fctS û (extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
      midModelS K4 ε c L1 L α s0 u)) with hSmdef
  set Sr : ℂ := fctS û (extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) *
      (((Real.exp (-s0) : ℝ) : ℂ) * winMuMix K4 ε c L1 L α u - midModelS K4 ε c L1 L α s0 u))) with hSrdef
  have hMle : 2 * π32 * (1 / 2 * airyAi û ^ 2 + (cA / 2 * (1 / 3 * K4 * τ₀ ^ 4) - CA / 2 * Eb) *
        v ^ (-(1 / 2 : ℝ))) - Ct * Ctl * ti ^ 20 ≤ Sm.re := by
    have h1 : 2 * π32 * (1 / 2 * airyAi û ^ 2 + (cA / 2 * (1 / 3 * K4 * τ₀ ^ 4) - CA / 2 * Eb) *
        v ^ (-(1 / 2 : ℝ))) - Ct * Ctl * ti ^ 20 ≤
        (fctS û (fun u => chiExt c V u * midModelS K4 ε c L1 L α s0 u)).re :=
      le_trans (by linarith only [hTl]) hmodel
    have h2 : (fctS û (fun u => chiExt c V u * midModelS K4 ε c L1 L α s0 u)).re = Sm.re := by
      rw [hSmdef, chiExt_mul_eq_extUc]
    linarith only [h1, h2]
  have hNb' : ‖Sr‖ ≤ Cn * (Cu * ti ^ 17 * x ^ 4 + C * ti ^ 16 * x ^ 2 + C * ti ^ 20 * x ^ 4) := by
    have e4 : x ^ (4 : ℝ) = x ^ 4 := by exact_mod_cast Real.rpow_natCast x 4
    have e2 : x ^ (2 : ℝ) = x ^ 2 := by exact_mod_cast Real.rpow_natCast x 2
    have := hND
    rw [hc17, hc16, hc20, e4, e2] at this
    exact this
  have hWle : Real.exp s0 * (Sm.re - Cn * (Cu * ti ^ 17 * x ^ 4 + C * ti ^ 16 * x ^ 2 + C * ti ^ 20 * x ^ 4)) ≤
      (fctS û (extUc c (fun u => ((fctInnerChi outerChiIn c V u : ℝ) : ℂ) * winMuMix K4 ε c L1 L α u))).re := by
    rw [hsplit, Complex.re_ofReal_mul, Complex.add_re]
    have h1 : -‖Sr‖ ≤ Sr.re := by
      have := Complex.abs_re_le_norm Sr
      linarith only [abs_le.mp this |>.1]
    exact mul_le_mul_of_nonneg_left (by linarith only [h1, hNb']) (Real.exp_pos _).le
  have hscl := mid_scale_mul (Real.exp_pos s0) hexp1 hMle hWle
  have hxs : x * v ^ (-(1 / 2 : ℝ)) = 2 := by
    rw [hxdef, Real.rpow_neg hv0.le, ← Real.sqrt_eq_rpow]
    have : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
    field_simp
  have hP : K4 * L ^ 2 / 48 ≤ 1 / 3 * K4 * τ₀ ^ 4 := by
    have hLh : (L ^ (1 / 2 : ℝ)) ^ 2 = L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    have h1 : (1 / 2 * L ^ (1 / 2 : ℝ)) ^ 4 ≤ τ₀ ^ 4 :=
      pow_le_pow_left₀ (by positivity) hτlo 4
    have h2 : (1 / 2 * L ^ (1 / 2 : ℝ)) ^ 4 = L ^ 2 / 16 := by
      have : (1 / 2 * L ^ (1 / 2 : ℝ)) ^ 4 = 1 / 16 * ((L ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
      rw [this, hLh]; ring
    have : K4 * (L ^ 2 / 16) ≤ K4 * τ₀ ^ 4 := mul_le_mul_of_nonneg_left (h2 ▸ h1) (by linarith only [hK41])
    nlinarith only [this]
  have hEb3 : Eb ≤ 3 := by
    have : C1 * (c ^ (-(2 / 3 : ℝ)) * L + c ^ (-2 : ℝ) * L⁻¹) ≤ 1 := hE1le
    linarith only [this, hσ8, hρim_abs, hEbdef]
  have hρim_C1 : |ρ'.im| ≤ 5 / 4 * (C1 * (c ^ (-(2 / 3 : ℝ)) * L)) := by
    rw [hρim, abs_mul, abs_of_pos hexp_pos]
    have h1 : |γ₁ * b| ≤ C1 * (c ^ (-(2 / 3 : ℝ)) * L) := hγ
    nlinarith only [h1, he'5, abs_nonneg (γ₁ * b), hexp_pos]
  have hBq_a : 0 ≤ c ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ) := by positivity
  have hBq_b : 0 ≤ c ^ (-2 : ℝ) * L⁻¹ := by positivity
  have hBq_c : 0 ≤ c ^ (-(2 / 3 : ℝ)) * L := by positivity
  have hEb' : Eb ≤ (3 * C1 + Cu / 100) * (c ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ) + c ^ (-(2 / 3 : ℝ)) * L +
      c ^ (-2 : ℝ) * L⁻¹) := by
    have h5 : 5 * σ ≤ Cu / 100 * (c ^ (-(2 / 3 : ℝ)) * L) := by
      rw [hc8, hσdef]
      have h1 : 900 * ti ^ 16 ≤ ti ^ 8 * L := by
        have := mul_le_mul_of_nonneg_left hL_lb (by positivity : (0 : ℝ) ≤ ti ^ 8)
        nlinarith only [this]
      have h2 : ti ^ 17 ≤ ti ^ 16 := pow_le_pow_of_le_one hti0.le hti1 (by norm_num)
      have h3 : 0 ≤ Cu / 100 := by positivity
      nlinarith only [mul_nonneg hCu (by positivity : (0 : ℝ) ≤ ti ^ 16), mul_le_mul_of_nonneg_left h2 hCu,
        mul_le_mul_of_nonneg_left h1 h3]
    have hC1a : 0 ≤ C1 * (c ^ (-(2 / 3 : ℝ)) * L) := by positivity
    have hC1b : 0 ≤ C1 * (c ^ (-2 : ℝ) * L⁻¹) := by positivity
    have hC1c : 0 ≤ C1 * (c ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ)) := by positivity
    have hCu0 : 0 ≤ Cu / 100 := by positivity
    have hCu1 : 0 ≤ Cu / 100 * (c ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ)) := by positivity
    have hCu2 : 0 ≤ Cu / 100 * (c ^ (-2 : ℝ) * L⁻¹) := by positivity
    nlinarith only [hEbdef, hρim_C1, h5, hC1a, hC1b, hC1c, hCu1, hCu2]
  have hBq_ge : ti ^ 8 * L ≤ c ^ (-1 : ℝ) * L ^ (1 / 2 : ℝ) + c ^ (-(2 / 3 : ℝ)) * L + c ^ (-2 : ℝ) * L⁻¹ := by
    rw [hc8]; rw [hc8] at hBq_c; linarith only [hBq_a, hBq_b, hBq_c]
  have hAiû : x * airyAi û ^ 2 ≤ 2 * CA := by
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
    have h1 : v * airyAi û ^ 2 ≤ CA * Real.sqrt v := by
      rw [hûv]; nlinarith only [hAi2, sq_nonneg (airyAi' (-v))]
    have h2 : Real.sqrt v * (Real.sqrt v * airyAi û ^ 2) ≤ Real.sqrt v * CA := by
      have := Real.mul_self_sqrt hv0.le
      nlinarith only [h1, this]
    have h3 := le_of_mul_le_mul_left h2 hsv
    rw [hxdef]; linarith only [h3]
  have hN0 : 0 ≤ Cn * (Cu * ti ^ 17 * x ^ 4 + C * ti ^ 16 * x ^ 2 + C * ti ^ 20 * x ^ 4) := by positivity
  have hxN : x * (Cn * (Cu * ti ^ 17 * x ^ 4 + C * ti ^ 16 * x ^ 2 + C * ti ^ 20 * x ^ 4)) ≤ Kn := by
    have hy0 : 0 ≤ x * ti := by positivity
    have hy5 : (x * ti) ^ 5 ≤ 3 ^ 5 := pow_le_pow_left₀ hy0 hx3 5
    have hy3 : (x * ti) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ hy0 hx3 3
    have hp12 : ti ^ 12 ≤ 1 := pow_le_one₀ hti0.le hti1
    have hp13 : ti ^ 13 ≤ 1 := pow_le_one₀ hti0.le hti1
    have hp15 : ti ^ 15 ≤ 1 := pow_le_one₀ hti0.le hti1
    have a1 : x * (Cu * ti ^ 17 * x ^ 4) ≤ 243 * Cu := by
      have : x * (Cu * ti ^ 17 * x ^ 4) = Cu * ((x * ti) ^ 5 * ti ^ 12) := by ring
      rw [this]
      have h : (x * ti) ^ 5 * ti ^ 12 ≤ 3 ^ 5 * 1 :=
        mul_le_mul hy5 hp12 (by positivity) (by norm_num)
      nlinarith only [h, hCu]
    have a2 : x * (C * ti ^ 16 * x ^ 2) ≤ 27 * C := by
      have : x * (C * ti ^ 16 * x ^ 2) = C * ((x * ti) ^ 3 * ti ^ 13) := by ring
      rw [this]
      have h : (x * ti) ^ 3 * ti ^ 13 ≤ 3 ^ 3 * 1 :=
        mul_le_mul hy3 hp13 (by positivity) (by norm_num)
      nlinarith only [h, hC0]
    have a3 : x * (C * ti ^ 20 * x ^ 4) ≤ 243 * C := by
      have : x * (C * ti ^ 20 * x ^ 4) = C * ((x * ti) ^ 5 * ti ^ 15) := by ring
      rw [this]
      have h : (x * ti) ^ 5 * ti ^ 15 ≤ 3 ^ 5 * 1 :=
        mul_le_mul hy5 hp15 (by positivity) (by norm_num)
      nlinarith only [h, hC0]
    have : x * (Cn * (Cu * ti ^ 17 * x ^ 4 + C * ti ^ 16 * x ^ 2 + C * ti ^ 20 * x ^ 4)) =
        Cn * (x * (Cu * ti ^ 17 * x ^ 4) + x * (C * ti ^ 16 * x ^ 2) + x * (C * ti ^ 20 * x ^ 4)) := by ring
    rw [this, hKn]
    exact mul_le_mul_of_nonneg_left (by linarith only [a1, a2, a3]) hCn
  have hclos' := hclos (ti := ti) (x := x) (L := L) hti0 hx20 hx3 hti1 hxL
  have hclos'' : x * (Cn * (Cu * ti ^ 17 * x ^ 4 + C * ti ^ 16 * x ^ 2 + C * ti ^ 20 * x ^ 4) + Ce * ti ^ 17) ≤
      8 * π32 * cg * K4 * L ^ 2 / 2 + Cmcl * (ti ^ 8 * L) := hclos'
  exact mid_final_arith hπ32 hcA hCA0 hcg hCu hti0 hti1 hx3 hx20 hxs hσdef hCm hCmcl0 hK8 hCe hCt0 hCtl0 hKn0
    hP (by linarith only [hPhi]) hPnn (by positivity) hEb3 hEb' hBq_ge (by positivity) hAiû hN0 hxN hclos'' hscl

/-- info: 'FormalResearch.SignUncertainty.mid_S_total_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_S_total_lower

end FormalResearch.SignUncertainty
