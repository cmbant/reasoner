/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMidConcrete
public import FormalResearch.SignUncertainty.FctWarpMidJ1

/-!
# Middle band: two-scale jets of `δJ = J₁ - J₀` (`fct:warp-mid`, `fct:dJ-jets`)

Leaf module for `fct:warp-asymp` (2).  `mid_dJ_jets`: for every `0 ≤ ℓ ≤ 13/5` (the whole middle band) the amplitude
`δJ(u) = J(q₁(ℓ), Y(u)) - J(q₀(ℓ), Y(u))` is `C⁴` on `[0, U_c]`, `δJ(0) = 0`, and for `0 < u ≤ U_c`, `r ≤ 4`

`‖δJ^{(r)}(u)‖ ≤ C c^{-3/4} c^{-1/6} max(max(8 c^{-1/6}, 2ℓ), c^{-1/6} u²)³ u^{2-r}`

with `C` independent of `ℓ` and `K₄`.  This is `ChartSetup.dJ_jets` with `Sw_ell := ℓ c^{1/6}` (so `A_max = max(8c^{-1/6}, 2ℓ)`
instead of the window value) followed by the two-scale chain rule `wj_chain4`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctSymA FormalResearch.SignUncertainty.CtCfu

namespace FormalResearch.SignUncertainty

/-- Kind-indexed **Two-scale jets of `δJ` on the whole middle band** (see the module docstring). -/
theorem mid_dJ_jetsK (kind : StripKernelChoice) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 32 ^ 4 ≤ c₀ ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∀ {ε c α ell : ℝ},
      kindEps kind ε → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLimK kind → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) → 0 ≤ ell → ell ≤ 13 / 5 →
      let S := concreteBoxSK kind K4 ε c
      let τ₁ := c ^ (-(1 / 4 : ℝ))
      let δ : ℝ → ℂ := fun u => ((Jfun S.V fctH (τ₁ ^ 2) ((ell, 1, α), fctInnerY c u) -
          Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), fctInnerY c u) : ℝ) : ℂ)
      ContDiffOn ℝ 4 δ (Icc 0 (fctUc c)) ∧ δ 0 = 0 ∧
      ∀ r : ℕ, r ≤ 4 → ∀ u ∈ Icc 0 (fctUc c), 0 < u →
        ‖iteratedDerivWithin r δ (Icc 0 (fctUc c)) u‖ ≤
          C * c ^ (-(3 / 4 : ℝ)) * c ^ (-(1 / 6 : ℝ)) *
            max (max (8 * c ^ (-(1 / 6 : ℝ))) (2 * ell)) (c ^ (-(1 / 6 : ℝ)) * u ^ 2) ^ 3 *
            u ^ ((2 : ℝ) - r) := by
  obtain ⟨δH, C_H, _, _, _, hH_jc, _⟩ := fctH_spec
  let β : ℝ := winDJBetaK kind C_H
  have hβ4 : 4 ≤ β := le_max_left _ _
  have hβ0 : 0 ≤ β := by linarith only [hβ4]
  let CJmax : ℝ := ∑ n ∈ Finset.range 9, CJ n (Φb^[3] β)
  have hCJ_nn : ∀ n, 0 ≤ CJ n (Φb^[3] β) := fun n => CJ_nonneg n (Φb_iter_nonneg hβ0 3)
  have hCJmax_nn : 0 ≤ CJmax := Finset.sum_nonneg fun n _ => hCJ_nn n
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      (32 : ℝ) ^ 4 ≤ c ∧ (160000 : ℝ) ≤ c ∧ (30 * pbC0K kind + 1) ^ 2 ≤ c ∧
      (c ^ (-(1 / 4 : ℝ))) ^ 2 < δH / 6 := by
    refine Eventually.and (eventually_ge_atTop _) (Eventually.and (eventually_ge_atTop _)
      (Eventually.and (eventually_ge_atTop _) ?_))
    have h0 : Tendsto (fun c : ℝ => (c ^ (-(1 / 4 : ℝ))) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).pow 2
    exact h0.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hc_ev
  refine ⟨76 * CJmax, max (32 ^ 4) c₀, by positivity, le_max_left _ _,
    fun {K4} hK4 {ε c α ell} hε hc hτ_lim hK4t hα hell0 hell13 => ?_⟩
  obtain ⟨hc32, hc160000, hcC0, hτ1_δH⟩ := hc₀ c ((le_max_right _ _).trans hc)
  have hc100 : (100 : ℝ) ≤ c := le_trans (by norm_num) hc32
  have hc0 : 0 < c := by linarith only [hc100]
  have hc1 : 1 ≤ c := by linarith only [hc100]
  dsimp only
  set S := concreteBoxSK kind K4 ε c
  set τ₁ := c ^ (-(1 / 4 : ℝ))
  let θ : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun q => (concreteBoxTK kind K4 ε c).Th τ₁ K4 q.1.2.2 q.2
  have hSw_lt : (ell * c ^ ((1 : ℝ) / 6)) * c ^ (-(1 / 6 : ℝ)) < 27 / 10 := by
    have : (ell * c ^ ((1 : ℝ) / 6)) * c ^ (-(1 / 6 : ℝ)) = ell := by
      rw [mul_assoc, ← Real.rpow_add hc0]; norm_num
    rw [this]; linarith only [hell13]
  have hell_le : ell ≤ (ell * c ^ ((1 : ℝ) / 6)) * c ^ (-(1 / 6 : ℝ)) := by
    have : (ell * c ^ ((1 : ℝ) / 6)) * c ^ (-(1 / 6 : ℝ)) = ell := by
      rw [mul_assoc, ← Real.rpow_add hc0]; norm_num
    rw [this]
  have D := win_dj_propsK kind (Sw_ell := ell * c ^ ((1 : ℝ) / 6)) hK4 hε hc160000 hcC0 hSw_lt hτ_lim hK4t
    hH_jc hτ1_δH hα
  -- the amplitude scale
  set A : ℝ := max (8 * c ^ (-(1 / 6 : ℝ))) (2 * ell) with hAdef
  have hcm : 0 < c ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hMA : max 8 (2 * (ell * c ^ ((1 : ℝ) / 6))) * c ^ (-(1 / 6 : ℝ)) = A := by
    rw [hAdef, max_mul_of_nonneg _ _ hcm.le]
    congr 1
    calc 2 * (ell * c ^ ((1 : ℝ) / 6)) * c ^ (-(1 / 6 : ℝ)) = 2 * ell * (c ^ ((1 : ℝ) / 6) * c ^ (-(1 / 6 : ℝ))) := by ring
      _ = 2 * ell := by rw [← Real.rpow_add hc0]; norm_num
  have hp20_mem : (ell, (0 : ℝ), α) ∈ S.Ω := by
    simpa using D.hseg_pt hell0 hell_le 0 (left_mem_Icc.mpr zero_le_one)
  have hp21_mem : (ell, (1 : ℝ), α) ∈ S.Ω := by
    have hsum : (ell, (0 : ℝ), α) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = (ell, (1 : ℝ), α) := by ext <;> simp
    rw [← hsum]; exact D.hseg_pt hell0 hell_le 1 (right_mem_Icc.mpr zero_le_one)
  set g : ℝ → ℝ := fun s => Jfun S.V fctH (τ₁ ^ 2) ((ell, 1, α), s) -
    Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), s) with hgdef
  have hg_bd : ∀ k : ℕ, k ≤ 4 → ∀ y ∈ Yint, 0 ≤ y →
      |iteratedDeriv k g y| ≤ (τ₁ ^ 3 * CJmax) * max y A ^ (4 - k) := by
    intro k hk y hy hy0
    have hdJ := S.dJ_jets hβ4 (0, 1, 0) θ (τ₁ ^ 3) D.hψ D.hθ_jc isOpen_Ioo D.hH_jcΦ
      (by rw [abs_of_nonneg (sq_nonneg τ₁)]; exact D.hτ₁_sq_le1) D.hHT
      (D.hseg_pt hell0 hell_le)
      (fun t ht => (D.hSA_of hell0 hell_le t ht).1)
      (fun t ht => (D.hSA_of hell0 hell_le t ht).2) hy hy0 (by omega : k ≤ 13)
    have hsum : (ell, (0 : ℝ), α) + ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = (ell, (1 : ℝ), α) := by ext <;> simp
    rw [hsum] at hdJ
    rw [hMA] at hdJ
    have hk15 : ((k : ℕ∞) : WithTop ℕ∞) ≤ 15 := by
      rw [show (15 : WithTop ℕ∞) = (((15 : ℕ) : ℕ∞) : WithTop ℕ∞) by rfl]; exact_mod_cast (by omega : k ≤ 15)
    have hcd1 : ContDiffAt ℝ k (fun s => Jfun S.V fctH (τ₁ ^ 2) ((ell, 1, α), s)) y :=
      ((D.hJcd (ell, 1, α) hp21_mem).contDiffAt (isOpen_Ioo.mem_nhds hy)).of_le (m := (k : ℕ∞)) hk15
    have hcd0 : ContDiffAt ℝ k (fun s => Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), s)) y :=
      ((D.hJcd (ell, 0, α) hp20_mem).contDiffAt (isOpen_Ioo.mem_nhds hy)).of_le (m := (k : ℕ∞)) hk15
    rw [show g = (fun s => Jfun S.V fctH (τ₁ ^ 2) ((ell, 1, α), s)) -
          (fun s => Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), s)) from rfl, iteratedDeriv_sub hcd1 hcd0]
    have hCJ_le : CJ k (Φb^[3] β) ≤ CJmax :=
      Finset.single_le_sum (fun m _ => hCJ_nn m) (Finset.mem_range.mpr (by omega))
    calc |iteratedDeriv k (fun s => Jfun S.V fctH (τ₁ ^ 2) ((ell, 1, α), s)) y -
            iteratedDeriv k (fun s => Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), s)) y|
        ≤ |τ₁ ^ 3| * CJ k (Φb^[3] β) * max y A ^ (4 - k) := hdJ
      _ = τ₁ ^ 3 * CJ k (Φb^[3] β) * max y A ^ (4 - k) := by rw [abs_of_pos (pow_pos D.hτ₁_pos 3)]
      _ ≤ (τ₁ ^ 3 * CJmax) * max y A ^ (4 - k) := by gcongr
  have hg_cd : ContDiffOn ℝ 4 g Yint :=
    ((D.hJcd (ell, 1, α) hp21_mem).of_le (by norm_num)).sub ((D.hJcd (ell, 0, α) hp20_mem).of_le (by norm_num))
  have hg0 : g 0 = 0 := by
    have h1 := MidPieces.Jfun_at_zero (S := S) (τ2 := τ₁ ^ 2) (p := (ell, (1 : ℝ), α))
      (by have := (S.V_bounds (q := ((ell, (1 : ℝ), α), 0)) ⟨hp21_mem, zero_mem_Yint⟩).1; linarith only [this])
    have h0 := MidPieces.Jfun_at_zero (S := S) (τ2 := τ₁ ^ 2) (p := (ell, (0 : ℝ), α))
      (by have := (S.V_bounds (q := ((ell, (0 : ℝ), α), 0)) ⟨hp20_mem, zero_mem_Yint⟩).1; linarith only [this])
    simp only [hgdef, h1, h0, sub_self]
  have hB0 : 0 ≤ τ₁ ^ 3 * CJmax := mul_nonneg (pow_nonneg D.hτ₁_pos.le 3) hCJmax_nn
  set b : ℝ := (2 : ℝ) ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) with hbdef
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ c ^ (-(1 / 6 : ℝ)) := by
    have h243 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    calc b ≤ 1 * c ^ (-(1 / 6 : ℝ)) := by rw [hbdef]; gcongr
      _ = _ := one_mul _
  have hUc0 : 0 < fctUc c := fctUc_pos hc0
  have hDu := uniqueDiffOn_Icc hUc0
  have hY_cd : ContDiff ℝ 4 (fctInnerY c) := by unfold fctInnerY; fun_prop
  have hYm : ∀ u ∈ Icc (0 : ℝ) (fctUc c), fctInnerY c u ∈ Yint := fun u hu => by
    have h35 := fctInnerY_mem_35 hc1 hu
    exact ⟨by linarith [h35.1], by linarith [h35.2]⟩
  have hcd_real : ContDiffOn ℝ 4 (fun u => g (fctInnerY c u)) (Icc 0 (fctUc c)) :=
    hg_cd.comp hY_cd.contDiffOn hYm
  have hδeq : (fun u : ℝ => ((Jfun S.V fctH (τ₁ ^ 2) ((ell, 1, α), fctInnerY c u) -
          Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), fctInnerY c u) : ℝ) : ℂ)) =
      fun u => ((g (fctInnerY c u) : ℝ) : ℂ) := rfl
  rw [hδeq]
  refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hcd_real, ?_, ?_⟩
  · have : fctInnerY c 0 = 0 := by simp [fctInnerY]
    show ((g (fctInnerY c 0) : ℝ) : ℂ) = 0
    rw [this, hg0]; simp
  · intro r hr u hu hu0
    rw [iteratedDerivWithin_ofReal_cast hDu hcd_real hr u hu, Complex.norm_real, Real.norm_eq_abs]
    have hcdat : ContDiffAt ℝ r (fun u => g (fctInnerY c u)) u := by
      have hU : (fctInnerY c) ⁻¹' Yint ∈ 𝓝 u :=
        (isOpen_Ioo.preimage hY_cd.continuous).mem_nhds (hYm u hu)
      exact ((hg_cd.comp hY_cd.contDiffOn (fun x hx => hx)).contDiffAt hU).of_le
        (by exact_mod_cast hr)
    rw [iteratedDerivWithin_eq_iteratedDeriv hDu hcdat hu]
    have hbu : b * u ^ 2 < 36 / 10 := by
      have h35 := fctInnerY_mem_35 hc1 hu
      have : b * u ^ 2 = fctInnerY c u := by simp [hbdef, fctInnerY]
      rw [this]; linarith [h35.2]
    have hch := wj_chain4 hb0 hApos hB0 hg_cd hg0 hg_bd hu0 hbu hr
    refine hch.trans ?_
    -- compare with the stated bound
    have hmax : max A (b * u ^ 2) ≤ max A (c ^ (-(1 / 6 : ℝ)) * u ^ 2) :=
      max_le_max le_rfl (mul_le_mul_of_nonneg_right hb1 (sq_nonneg u))
    have hmax3 : max A (b * u ^ 2) ^ 3 ≤ max A (c ^ (-(1 / 6 : ℝ)) * u ^ 2) ^ 3 :=
      pow_le_pow_left₀ (le_trans hApos.le (le_max_left _ _)) hmax 3
    have hur : 0 ≤ u ^ ((2 : ℝ) - r) := (Real.rpow_pos_of_pos hu0 _).le
    have hτ34 : τ₁ ^ 3 = c ^ (-(3 / 4 : ℝ)) := D.hτ₁_3
    calc 76 * (τ₁ ^ 3 * CJmax) * b * max A (b * u ^ 2) ^ 3 * u ^ ((2 : ℝ) - r)
        ≤ 76 * (τ₁ ^ 3 * CJmax) * c ^ (-(1 / 6 : ℝ)) * max A (c ^ (-(1 / 6 : ℝ)) * u ^ 2) ^ 3 *
          u ^ ((2 : ℝ) - r) := by gcongr
      _ = _ := by rw [hτ34]; ring

/-- **Two-scale jets of `δJ` on the whole middle band** (see the module docstring). -/
theorem mid_dJ_jets :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 32 ^ 4 ≤ c₀ ∧ ∀ {K4 : ℝ}, 1 ≤ K4 → ∀ {ε c α ell : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) → 0 ≤ ell → ell ≤ 13 / 5 →
      let S := concreteBoxS K4 ε c
      let τ₁ := c ^ (-(1 / 4 : ℝ))
      let δ : ℝ → ℂ := fun u => ((Jfun S.V fctH (τ₁ ^ 2) ((ell, 1, α), fctInnerY c u) -
          Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), fctInnerY c u) : ℝ) : ℂ)
      ContDiffOn ℝ 4 δ (Icc 0 (fctUc c)) ∧ δ 0 = 0 ∧
      ∀ r : ℕ, r ≤ 4 → ∀ u ∈ Icc 0 (fctUc c), 0 < u →
        ‖iteratedDerivWithin r δ (Icc 0 (fctUc c)) u‖ ≤
          C * c ^ (-(3 / 4 : ℝ)) * c ^ (-(1 / 6 : ℝ)) *
            max (max (8 * c ^ (-(1 / 6 : ℝ))) (2 * ell)) (c ^ (-(1 / 6 : ℝ)) * u ^ 2) ^ 3 *
            u ^ ((2 : ℝ) - r) :=
  mid_dJ_jetsK .star

/-- info: 'FormalResearch.SignUncertainty.mid_dJ_jetsK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_dJ_jetsK

/-- info: 'FormalResearch.SignUncertainty.mid_dJ_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_dJ_jets

end FormalResearch.SignUncertainty
