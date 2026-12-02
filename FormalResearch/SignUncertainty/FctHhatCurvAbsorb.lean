/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatMacAssemble
public import FormalResearch.SignUncertainty.FctVacuumCancelBounds

/-!
# `ĥ` macroscopic band: curvature absorption `HhatCurvAbsorb` and unconditional `FctHhatMacStmt`

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, `(fct:curv-tail)` and proof of `(fct:hhat-mac)`
("Transition and macroscopic band").

* `stripDeltaCurv_curv_tail`: extends the three-regime bound of `stripDeltaCurv_bounds` to the paper's `(fct:curv-tail)`:
  `|Δ_curv(t)| ≤ C τ₁³` for `0 < t ≤ 12 τ₁`, `|Δ_curv(t)| ≤ C τ₁⁷ / t⁴` for all `t ≥ 12 τ₁`, and `|Δ_curv(t)| ≤ C τ₁⁷`
  for `t ≥ 1/8`.
* `uctIoscH_le_rpow`, `hhatIoscD_le_rpow`: `I_osc^{ĥ}(u) ≤ α_ĥ u^{-1/2}` for `u > 0` (from `uct_strip_split_ratios`) and
  `I_osc^{ĥ,D^{CE}}(u) ≤ C u^{-1/2}` for large `c` and `u > 0` (combining with `vTotal_bounds`).
* `hhatCurvAbsorb_ce`: proves `HhatCurvAbsorb h` for `h : FctWarpSolveStmtK .ce K4` (`1 ≤ K4`), absorbing
  `c⁻¹ I_osc^{ĥ,D}(L̃) |Δ_curv(τ₀(L̃))|` into `c^{-1/4} c^{-2} I_fl(L)` on the full band `¾ δ_L ≤ L ≤ ¼ log c`.
* `fctHhatMac_ce`: unconditional `FctHhatMacStmt h` via `fctHhatMac_of_curvAbsorb`.

Class: proved, unconditional.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctSym
  FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

private lemma one_add_mul_exp_neg_le_one {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * Real.exp (-(π / 2) * t) ≤ 1 := by
  have hpi : (1 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_three]
  have htx : t ≤ (π / 2) * t := by nlinarith
  have hexp : 1 + t ≤ Real.exp ((π / 2) * t) :=
    (by linarith : 1 + t ≤ (π / 2) * t + 1).trans (Real.add_one_le_exp _)
  have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(π / 2) * t)).le
  refine hmul.trans ?_
  rw [← Real.exp_add]
  have hzero : (π / 2) * t + -(π / 2) * t = 0 := by ring
  rw [hzero, Real.exp_zero]

private lemma pow_four_mul_one_add_exp_neg_le {t : ℝ} (ht : 0 ≤ t) :
    t ^ 4 * ((1 + t) * Real.exp (-(π / 2) * t)) ≤ 3381 := by
  set x : ℝ := (π / 2) * t with hxdef
  have hpi : (1 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_three]
  have htx : t ≤ x := by rw [hxdef]; nlinarith
  have hx0 : 0 ≤ x := ht.trans htx
  have hpow : ∀ n : ℕ, 0 < n → x ^ n ≤ (n : ℝ) ^ n * Real.exp x := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : x / (n : ℝ) ≤ Real.exp (x / (n : ℝ)) :=
      (by linarith : x / (n : ℝ) ≤ x / (n : ℝ) + 1).trans (Real.add_one_le_exp _)
    have h2 : (x / (n : ℝ)) ^ n ≤ (Real.exp (x / (n : ℝ))) ^ n :=
      pow_le_pow_left₀ (by positivity) h1 n
    rw [div_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn0.ne'] at h2
    rwa [div_le_iff₀ (pow_pos hn0 n), mul_comm] at h2
  have h4 : t ^ 4 ≤ 256 * Real.exp x := by
    have h4' := hpow 4 (by norm_num)
    norm_num at h4'
    exact (pow_le_pow_left₀ ht htx 4).trans h4'
  have h5 : t ^ 5 ≤ 3125 * Real.exp x := by
    have h5' := hpow 5 (by norm_num)
    norm_num at h5'
    exact (pow_le_pow_left₀ ht htx 5).trans h5'
  have hsum : t ^ 4 * (1 + t) ≤ 3381 * Real.exp x := by
    have : t ^ 4 * (1 + t) = t ^ 4 + t ^ 5 := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.exp_pos (-x)).le
  have hcancel : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hneg : -(π / 2) * t = -x := by rw [hxdef]; ring
  rw [hneg, ← mul_assoc]
  linarith [hmul, hcancel]

/-- **`(fct:curv-tail)`**, extended to all `t > 0`: from `stripDeltaCurv_bounds`,
`|Δ_curv(t)| ≤ C τ₁³` on `(0, 12τ₁]`, `|Δ_curv(t)| ≤ C τ₁⁷ / t⁴` on `[12τ₁, ∞)`, and `|Δ_curv(t)| ≤ C τ₁⁷` on `[1/8, ∞)`. -/
lemma stripDeltaCurv_curv_tail (kind : StripKernelChoice) :
    ∃ τ₀ > 0, τ₀ ≤ 1 / 100 ∧ ∀ K4 : ℝ, 1 ≤ K4 → ∃ C ≥ 0, ∀ {c α τ₁ : ℝ}, 0 < c → 0 < τ₁ → τ₁ ≤ τ₀ →
      τ₁ ^ 4 * c = 1 → |α| ≤ τ₁ ^ 2 →
      (∀ t : ℝ, 0 < t → t ≤ 12 * τ₁ → |stripDeltaCurv c (fctThetaD (v0 kind K4 τ₁)) t| ≤ C * τ₁ ^ 3) ∧
      (∀ t : ℝ, 12 * τ₁ ≤ t → |stripDeltaCurv c (fctThetaD (v0 kind K4 τ₁)) t| ≤ C * τ₁ ^ 7 / t ^ 4) ∧
      (∀ t : ℝ, 1 / 8 ≤ t → |stripDeltaCurv c (fctThetaD (v0 kind K4 τ₁)) t| ≤ C * τ₁ ^ 7) := by
  obtain ⟨τ₀, hτ₀, hτ₀100, hbd⟩ := stripDeltaCurv_bounds kind
  refine ⟨τ₀, hτ₀, hτ₀100, fun K4 hK4 => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hbd K4 hK4
  refine ⟨3381 * C, by positivity, fun {c α τ₁} hc hτ₁ hτ₁_le hc_eq hα_le => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := hC hc hτ₁ hτ₁_le hc_eq hα_le
  refine ⟨fun t ht0 ht12 => ?_, fun t ht12 => ?_, fun t ht18 => ?_⟩
  · refine (h1 t ht0 ht12).trans ?_
    have : 0 ≤ C * τ₁ ^ 3 := by positivity
    linarith
  · rcases le_or_gt t (1 / 8) with ht18 | ht18
    · refine (h2 t ht12 ht18).trans ?_
      rw [div_le_div_iff_of_pos_right (pow_pos (by linarith : 0 < t) 4)]
      have : 0 ≤ C * τ₁ ^ 7 := by positivity
      linarith
    · have ht0 : 0 < t := by linarith
      have h3t := h3 t ht18.le
      have hexp := pow_four_mul_one_add_exp_neg_le ht0.le
      have hdiv : (1 + t) * Real.exp (-(π / 2) * t) ≤ 3381 / t ^ 4 := by
        rw [le_div_iff₀ (pow_pos ht0 4), mul_comm]; exact hexp
      refine h3t.trans ?_
      calc C * τ₁ ^ 7 * ((1 + t) * Real.exp (-(π / 2) * t))
          ≤ C * τ₁ ^ 7 * (3381 / t ^ 4) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 3381 * C * τ₁ ^ 7 / t ^ 4 := by ring
  · have ht0 : 0 ≤ t := by linarith
    refine (h3 t ht18).trans ?_
    have hle1 := one_add_mul_exp_neg_le_one ht0
    have hstep : C * τ₁ ^ 7 * ((1 + t) * Real.exp (-(π / 2) * t)) ≤ C * τ₁ ^ 7 * 1 :=
      mul_le_mul_of_nonneg_left hle1 (by positivity)
    have hnn : 0 ≤ C * τ₁ ^ 7 := by positivity
    linarith

/-- Global envelope upper bound `I_osc^{ĥ}(u) ≤ α_ĥ u^{-1/2}` for all `u > 0`, from `uct_strip_split_ratios`. -/
lemma uctIoscH_le_rpow {u : ℝ} (hu : 0 < u) :
    uctIoscH u ≤ uctAlphaH * u ^ (-(1 / 2 : ℝ)) := by
  have hτ : 0 < tau0 u := tau0_pos hu
  have hce : ceEll (π * tau0 u / 2) = u := ceEll_tau0 hu
  have hrat := (uct_strip_split_ratios.1 (tau0 u) hτ).2
  rw [hce] at hrat
  have hfl_pos : 0 < uctIflH u := by
    unfold uctIflH
    have := uctAlphaH_pos
    positivity
  have hle : uctIoscH u ≤ uctIflH u := ((div_lt_one hfl_pos).mp hrat).le
  refine hle.trans ?_
  unfold uctIflH
  have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hA : 0 ≤ uctAlphaH * u ^ (-(1 / 2 : ℝ)) := by
    have := uctAlphaH_pos; positivity
  calc uctAlphaH * u ^ (-(1 / 2 : ℝ)) * Real.exp (-u)
      ≤ uctAlphaH * u ^ (-(1 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hexp hA
    _ = uctAlphaH * u ^ (-(1 / 2 : ℝ)) := mul_one _

/-- Uniform upper bound `|fctWarpAlphaK .ce h (-1) c| ≤ (c^{-1/4})²` for large `c`. -/
private lemma fctWarpAlphaK_ce_le_tau1_sq {K4 : ℝ} (h : FctWarpSolveStmtK StripKernelChoice.ce K4) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      |fctWarpAlphaK StripKernelChoice.ce h (-1) c| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
  set Ch : ℝ := h.choose
  set ch0 : ℝ := h.choose_spec.choose
  obtain ⟨c1, hc1, hc1b⟩ := FctSym.exists_rpow_neg_le (p := 1 / 6) (η := 1 / (|Ch| + 1)) (by norm_num) (by positivity)
  refine ⟨max (max ch0 c1) 1, le_max_right _ _, fun {c} hc => ?_⟩
  have hch0 : ch0 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcc1 : c1 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc1' : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hα : |fctWarpAlphaK StripKernelChoice.ce h (-1) c| ≤ Ch * c ^ (-(2 / 3 : ℝ)) :=
    (fctWarpPairK_spec StripKernelChoice.ce h (by rfl) hch0).1.2.2
  have hsplit : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * (c ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast (c ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]
    congr 1; norm_num
  have hsmall : Ch * c ^ (-(1 / 6 : ℝ)) ≤ 1 := by
    have hle1 : Ch ≤ |Ch| := le_abs_self Ch
    have hle2 : c ^ (-(1 / 6 : ℝ)) ≤ 1 / (|Ch| + 1) := hc1b c hcc1
    have hpos : 0 ≤ c ^ (-(1 / 6 : ℝ)) := (Real.rpow_pos_of_pos hc0 _).le
    calc Ch * c ^ (-(1 / 6 : ℝ)) ≤ |Ch| * c ^ (-(1 / 6 : ℝ)) := mul_le_mul_of_nonneg_right hle1 hpos
      _ ≤ |Ch| * (1 / (|Ch| + 1)) := mul_le_mul_of_nonneg_left hle2 (abs_nonneg _)
      _ ≤ 1 := by
        rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
        linarith
  rw [hsplit, ← mul_assoc] at hα
  exact hα.trans (by
    have := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (c ^ (-(1 / 4 : ℝ))))
    simpa only [one_mul] using this)

/-- Uniform upper bound on the oscillatory datum: `I_osc^{ĥ,D^{CE}}(u) ≤ C u^{-1/2}` for `u > 0` and large `c`. -/
lemma hhatIoscD_le_rpow {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4) :
    ∃ C c₀ : ℝ, 0 < C ∧ 1 ≤ c₀ ∧ ∀ {c u : ℝ}, c₀ ≤ c → 0 < u →
      hhatIoscD h c u ≤ C * u ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨τv, hτv, hvb⟩ := vTotal_bounds StripKernelChoice.ce
  obtain ⟨Mv, hMv0, hMv⟩ := hvb K4 hK4
  obtain ⟨cα, hcα1, hαb⟩ := fctWarpAlphaK_ce_le_tau1_sq h
  obtain ⟨cv, hcv1, hcvb⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4) (η := τv) (by norm_num) hτv
  refine ⟨Real.exp Mv * uctAlphaH, max (max cα cv) 1, by have := uctAlphaH_pos; positivity,
    le_max_right _ _, fun {c u} hc hu => ?_⟩
  have hcα : cα ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcv : cv ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁pos : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁le1 : τ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have hτ₁4 : τ₁ ^ 4 * c = 1 := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hc0.ne']
  have hv_all := (hMv hc0 hτ₁pos (hcvb c hcv) hτ₁4 (hαb hcα)).2.1
  have hv_le : vTotal StripKernelChoice.ce K4 c (fctWarpAlphaK StripKernelChoice.ce h (-1) c) τ₁ (tau0 u) ≤ Mv := by
    have h1 := (le_abs_self _).trans (hv_all (tau0 u))
    have hsq1 : τ₁ ^ 2 ≤ 1 := pow_le_one₀ hτ₁pos.le hτ₁le1
    exact h1.trans (by nlinarith)
  have hexp : Real.exp (vTotal StripKernelChoice.ce K4 c (fctWarpAlphaK StripKernelChoice.ce h (-1) c) τ₁ (tau0 u)) ≤
      Real.exp Mv := Real.exp_le_exp.mpr hv_le
  have hIosc := uctIoscH_le_rpow hu
  have hIosc_nn : 0 ≤ uctIoscH u := uctIoscH_nonneg hu
  unfold hhatIoscD
  rw [← hτ₁def]
  calc Real.exp (vTotal StripKernelChoice.ce K4 c (fctWarpAlphaK StripKernelChoice.ce h (-1) c) τ₁ (tau0 u)) * uctIoscH u
      ≤ Real.exp Mv * (uctAlphaH * u ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul hexp hIosc hIosc_nn (Real.exp_pos Mv).le
    _ = Real.exp Mv * uctAlphaH * u ^ (-(1 / 2 : ℝ)) := by ring

/-- **`HhatCurvAbsorb` holds unconditionally for `1 ≤ K4`**: on `¾ δ_L ≤ L ≤ ¼ log c` and large `c`,
`c⁻¹ I_osc^{ĥ,D}(L̃) |Δ_curv(τ₀(L̃))|` is absorbed into `c^{-1/4} c^{-2} I_fl(L)` (and hence into the error list of
`(fct:hhat-mac)`). -/
theorem hhatCurvAbsorb_ce {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4) :
    HhatCurvAbsorb h := by
  obtain ⟨CD, cD, hCD0, hcD1, hDbd⟩ := hhatIoscD_le_rpow hK4 h
  obtain ⟨τd, hτd0, _, hcurv_all⟩ := stripDeltaCurv_curv_tail StripKernelChoice.ce
  obtain ⟨CΔ, hCΔ0, hCΔ⟩ := hcurv_all K4 hK4
  obtain ⟨cd, hcd1, hcdb⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4) (η := τd) (by norm_num) hτd0
  obtain ⟨a₀, _, cδ, ha₀, _, hcδ1, hδb⟩ := physDelta_bounds
  obtain ⟨Kθ, hKθ⟩ := ctTheta1_bound
  have hKθ0 : 0 ≤ Kθ := (abs_nonneg _).trans (hKθ (-1))
  obtain ⟨cu, hcu1, hcub⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2) (η := (3 / 8 * a₀) / (Kθ + 1)) (by norm_num) (by positivity)
  have hm18_pos : 0 < uctM (1 / 8) := uctM_pos (by norm_num)
  have hαfl_pos : 0 < uctAlphaFl := uctAlphaFl_pos
  set C1 : ℝ := CD * CΔ * (3 / 8 * a₀) ^ (-(1 / 2 : ℝ)) * (24 * π ^ 2) ^ (3 / 2 : ℝ) / uctAlphaFl with hC1def
  set C2 : ℝ := CD * CΔ * (π ^ 4 / 144) * (8 / (3 * a₀)) * (2 : ℝ) ^ (3 / 2 : ℝ) / uctAlphaFl with hC2def
  set C3 : ℝ := CD * CΔ * (uctM (1 / 8)) ^ (-(1 / 2 : ℝ)) / uctAlphaFl with hC3def
  set Ca : ℝ := max (max C1 C2) C3 with hCadef
  have hC1_nn : 0 ≤ C1 := by rw [hC1def]; positivity
  have hC2_nn : 0 ≤ C2 := by rw [hC2def]; positivity
  have hC3_nn : 0 ≤ C3 := by rw [hC3def]; positivity
  have hCa_nn : 0 ≤ Ca := (le_max_right _ _).trans' hC3_nn
  refine ⟨Ca, max (max (max cD cd) (max cδ cu)) 2, hCa_nn, fun {c L} hc h34 hL4 => ?_⟩
  have hcD : cD ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hcd : cd ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hcδ : cδ ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hc))
  have hcu : cu ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hc))
  have hc2 : 2 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hδ_lo : a₀ * c ^ (-(1 / 2 : ℝ)) ≤ physDelta c := (hδb c hcδ).1
  have hL_lo : (3 / 4 * a₀) * c ^ (-(1 / 2 : ℝ)) ≤ L := by linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_lo
  -- Compare `u = L - physShift (-1) c` with `L` and `c^{-1/2}`.
  set u : ℝ := L - physShift (-1) c with hudef
  have hshift : |physShift (-1) c| ≤ (3 / 8 * a₀) * c ^ (-(1 / 2 : ℝ)) := by
    unfold physShift
    rw [abs_div, abs_of_pos hc0]
    have hsplit : c⁻¹ = c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0, ← Real.rpow_neg_one]; norm_num
    rw [div_eq_mul_inv, hsplit, ← mul_assoc]
    have h1 : |ctTheta1 (-1)| * c ^ (-(1 / 2 : ℝ)) ≤ 3 / 8 * a₀ := by
      calc |ctTheta1 (-1)| * c ^ (-(1 / 2 : ℝ))
          ≤ Kθ * ((3 / 8 * a₀) / (Kθ + 1)) :=
            mul_le_mul (hKθ (-1)) (hcub c hcu) (Real.rpow_pos_of_pos hc0 _).le hKθ0
        _ ≤ 3 / 8 * a₀ := by
            rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
            nlinarith
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hc0 _).le
  have hshift_L : |physShift (-1) c| ≤ (1 / 2) * L := by linarith
  have hu_ge_halfL : (1 / 2) * L ≤ u := by
    have := (abs_le.mp hshift_L).2
    rw [hudef]; linarith
  have hu_lo : (3 / 8 * a₀) * c ^ (-(1 / 2 : ℝ)) ≤ u := by linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
  -- Nonnegativity of the four RHS terms; it suffices to dominate LHS by `Ca * (c^{-1/4} c^{-2} uctIfl L)`.
  have hn1 : 0 ≤ c⁻¹ * uctIflHhat L * (c ^ (-2 : ℝ) * L ^ (-2 : ℝ) + c⁻¹) := by
    have := uctAlphaHhat_pos; unfold uctIflHhat; positivity
  have hn_osc : 0 ≤ c ^ (-2 : ℝ) * Real.exp L * hhatIoscD h c u := by
    have hD0 : 0 ≤ hhatIoscD h c u := mul_nonneg (Real.exp_pos _).le (uctIoscH_nonneg hu_pos)
    positivity
  have hn2 : 0 ≤ c ^ (-(3 / 2 : ℝ)) * (if L ≤ 144 * physDelta c then (1 : ℝ) else 0) := by
    split_ifs <;> positivity
  have hT3_eq : c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L =
      uctAlphaFl * c ^ (-(9 / 4 : ℝ)) * L ^ (-(3 / 2 : ℝ)) := by
    unfold uctIfl
    have hc94 : c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) = c ^ (-(9 / 4 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    rw [hc94]; ring
  suffices hmain : c⁻¹ * hhatIoscD h c u *
      |stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.ce K4 (c ^ (-(1 / 4 : ℝ))))) (tau0 u)| ≤
      Ca * (c ^ (-(1 / 4 : ℝ)) * c ^ (-2 : ℝ) * uctIfl L) by
    refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hCa_nn)
    linarith
  -- Set up `τ₁ = c^{-1/4}` and `t = tau0 u`.
  set τ₁ : ℝ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  set t : ℝ := tau0 u with htdef
  have hτ₁pos : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁4 : τ₁ ^ 4 * c = 1 := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hc0.ne']
  have hα0 : |(0 : ℝ)| ≤ τ₁ ^ 2 := by simp [sq_nonneg]
  obtain ⟨hcurv1, hcurv2, hcurv3⟩ := hCΔ hc0 hτ₁pos (hcdb c hcd) hτ₁4 hα0
  have ht_pos : 0 < t := tau0_pos hu_pos
  have hu_eq_m : uctM t = u := ceEll_tau0 hu_pos
  have hu_le_tsq : u ≤ (π ^ 2 / 12) * t ^ 2 := by
    have hlt := ceEll_lt_sq_div_three (show 0 < π * t / 2 by positivity)
    have heq : (π * t / 2) ^ 2 / 3 = (π ^ 2 / 12) * t ^ 2 := by ring
    rw [← hu_eq_m, uctM]; linarith only [hlt, heq]
  have hD_u : hhatIoscD h c u ≤ CD * u ^ (-(1 / 2 : ℝ)) := hDbd hcD hu_pos
  have hτ₁_3 : τ₁ ^ 3 = c ^ (-(3 / 4 : ℝ)) := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; norm_num
  have hτ₁_7 : τ₁ ^ 7 = c ^ (-(7 / 4 : ℝ)) := by
    rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; norm_num
  have hc_inv_eq : c⁻¹ = c ^ (-1 : ℝ) := (Real.rpow_neg_one c).symm
  -- Split into three ranges of `t = tau0 u`: `t ≤ 12 τ₁`, `12 τ₁ < t < 1/8`, `1/8 ≤ t`.
  rcases le_or_gt t (12 * τ₁) with ht12 | ht12
  · -- Range 1: `0 < t ≤ 12 τ₁`.
    have hΔ := hcurv1 t ht_pos ht12
    rw [hτ₁_3] at hΔ
    have hu_rpow : u ^ (-(1 / 2 : ℝ)) ≤ (3 / 8 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ) := by
      have h1 : u ^ (-(1 / 2 : ℝ)) ≤ ((3 / 8 * a₀) * c ^ (-(1 / 2 : ℝ))) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hu_lo (by norm_num)
      rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hc0 _).le,
        ← Real.rpow_mul hc0.le, show (-(1 / 2 : ℝ)) * (-(1 / 2 : ℝ)) = (1 / 4 : ℝ) by norm_num] at h1
      exact h1
    have hL_hi : L ≤ (24 * π ^ 2) * c ^ (-(1 / 2 : ℝ)) := by
      have htsq : t ^ 2 ≤ 144 * τ₁ ^ 2 := by nlinarith only [ht_pos, ht12]
      have hτ₁sq : τ₁ ^ 2 = c ^ (-(1 / 2 : ℝ)) := by
        rw [hτ₁def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; norm_num
      have hu_hi : u ≤ (12 * π ^ 2) * c ^ (-(1 / 2 : ℝ)) := by
        rw [hτ₁sq] at htsq
        have hmul : (π ^ 2 / 12) * t ^ 2 ≤ (π ^ 2 / 12) * (144 * c ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left htsq (by positivity)
        linarith only [hu_le_tsq, hmul]
      linarith only [hu_ge_halfL, hu_hi]
    have hc32_le : c ^ (-(3 / 2 : ℝ)) ≤ (24 * π ^ 2) ^ (3 / 2 : ℝ) * c ^ (-(9 / 4 : ℝ)) * L ^ (-(3 / 2 : ℝ)) := by
      have h1 : ((24 * π ^ 2) * c ^ (-(1 / 2 : ℝ))) ^ (-(3 / 2 : ℝ)) ≤ L ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hL_pos hL_hi (by norm_num)
      rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hc0 _).le,
        ← Real.rpow_mul hc0.le] at h1
      have hexp1 : (-(1 / 2 : ℝ)) * (-(3 / 2 : ℝ)) = 3 / 4 := by norm_num
      rw [hexp1] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (24 * π ^ 2) ^ (3 / 2 : ℝ) * c ^ (-(9 / 4 : ℝ)) by positivity)
      have hcancel1 : (24 * π ^ 2) ^ (3 / 2 : ℝ) * (24 * π ^ 2) ^ (-(3 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      have hcancel2 : c ^ (-(9 / 4 : ℝ)) * c ^ (3 / 4 : ℝ) = c ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hc0]; congr 1; norm_num
      calc c ^ (-(3 / 2 : ℝ))
          = (24 * π ^ 2) ^ (3 / 2 : ℝ) * c ^ (-(9 / 4 : ℝ)) *
              ((24 * π ^ 2) ^ (-(3 / 2 : ℝ)) * c ^ (3 / 4 : ℝ)) := by
            rw [← hcancel2]; linear_combination -c ^ (-(9 / 4 : ℝ)) * c ^ (3 / 4 : ℝ) * hcancel1
        _ ≤ (24 * π ^ 2) ^ (3 / 2 : ℝ) * c ^ (-(9 / 4 : ℝ)) * L ^ (-(3 / 2 : ℝ)) := hmul
    have hc_prod : c⁻¹ * c ^ (1 / 4 : ℝ) * c ^ (-(3 / 4 : ℝ)) = c ^ (-(3 / 2 : ℝ)) := by
      rw [hc_inv_eq, ← Real.rpow_add hc0, ← Real.rpow_add hc0]; congr 1; norm_num
    have hstep : c⁻¹ * hhatIoscD h c u *
        |stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.ce K4 τ₁)) t| ≤
        CD * CΔ * (3 / 8 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (-(3 / 2 : ℝ)) := by
      have h1 : hhatIoscD h c u ≤ CD * ((3 / 8 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ)) :=
        hD_u.trans (mul_le_mul_of_nonneg_left hu_rpow hCD0.le)
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc0.le)) hΔ
        (abs_nonneg _) (by positivity)
      refine h2.trans_eq ?_
      rw [← hc_prod]; ring
    rw [hT3_eq]
    refine hstep.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hc32_le (show 0 ≤ CD * CΔ * (3 / 8 * a₀) ^ (-(1 / 2 : ℝ)) by positivity)
    have hC1_le : C1 ≤ Ca := (le_max_left _ _).trans (le_max_left _ _)
    calc CD * CΔ * (3 / 8 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (-(3 / 2 : ℝ))
        ≤ CD * CΔ * (3 / 8 * a₀) ^ (-(1 / 2 : ℝ)) *
            ((24 * π ^ 2) ^ (3 / 2 : ℝ) * c ^ (-(9 / 4 : ℝ)) * L ^ (-(3 / 2 : ℝ))) := h1
      _ = C1 * (uctAlphaFl * c ^ (-(9 / 4 : ℝ)) * L ^ (-(3 / 2 : ℝ))) := by
          rw [hC1def]; field_simp [hαfl_pos.ne']
      _ ≤ Ca * (uctAlphaFl * c ^ (-(9 / 4 : ℝ)) * L ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hC1_le (by positivity)
  · rcases lt_or_ge t (1 / 8) with _ | ht18
    · -- Range 2: `12 τ₁ < t < 1/8`.
      have hΔ := hcurv2 t ht12.le
      rw [hτ₁_7] at hΔ
      have ht4_inv : 1 / t ^ 4 ≤ (π ^ 4 / 144) * u ^ (-2 : ℝ) := by
        have hsq : u ^ 2 ≤ (π ^ 4 / 144) * t ^ 4 := by
          have hp := pow_le_pow_left₀ hu_pos.le hu_le_tsq 2
          have heq : ((π ^ 2 / 12) * t ^ 2) ^ 2 = (π ^ 4 / 144) * t ^ 4 := by ring
          linarith only [hp, heq]
        have hu2_eq : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le, Real.rpow_natCast]
        rw [hu2_eq, div_le_iff₀ (pow_pos ht_pos 4)]
        have hpos : 0 < u ^ 2 := pow_pos hu_pos 2
        rw [show (π ^ 4 / 144) * (u ^ 2)⁻¹ * t ^ 4 = ((π ^ 4 / 144) * t ^ 4) / u ^ 2 by ring,
          one_le_div hpos]
        exact hsq
      have hΔ' : |stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.ce K4 τ₁)) t| ≤
          CΔ * (π ^ 4 / 144) * c ^ (-(7 / 4 : ℝ)) * u ^ (-2 : ℝ) := by
        refine hΔ.trans ?_
        rw [div_eq_mul_one_div]
        exact (mul_le_mul_of_nonneg_left ht4_inv (show 0 ≤ CΔ * c ^ (-(7 / 4 : ℝ)) by positivity)).trans_eq (by ring)
      have hcu_ratio : c ^ (-(1 / 2 : ℝ)) * u⁻¹ ≤ 8 / (3 * a₀) := by
        rw [← div_eq_mul_inv, div_le_iff₀ hu_pos]
        have heq : (8 / (3 * a₀)) * ((3 / 8 * a₀) * c ^ (-(1 / 2 : ℝ))) = c ^ (-(1 / 2 : ℝ)) := by
          field_simp [ha₀.ne']
        have hmul := mul_le_mul_of_nonneg_left hu_lo (show 0 ≤ 8 / (3 * a₀) by positivity)
        linarith only [heq, hmul]
      have hu32_le : u ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * L ^ (-(3 / 2 : ℝ)) := by
        have h1 : u ^ (-(3 / 2 : ℝ)) ≤ ((1 / 2) * L) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge_halfL (by norm_num)
        rw [Real.mul_rpow (by norm_num) hL_pos.le] at h1
        have hhalf : (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        rwa [hhalf] at h1
      have hpow_combine :
          c⁻¹ * u ^ (-(1 / 2 : ℝ)) * (c ^ (-(7 / 4 : ℝ)) * u ^ (-2 : ℝ)) =
            (c ^ (-(1 / 2 : ℝ)) * u⁻¹) * c ^ (-(9 / 4 : ℝ)) * u ^ (-(3 / 2 : ℝ)) := by
        have hc_eq : c⁻¹ * c ^ (-(7 / 4 : ℝ)) = c ^ (-(1 / 2 : ℝ)) * c ^ (-(9 / 4 : ℝ)) := by
          rw [hc_inv_eq, ← Real.rpow_add hc0, ← Real.rpow_add hc0]; congr 1; norm_num
        have hu_eq : u ^ (-(1 / 2 : ℝ)) * u ^ (-2 : ℝ) = u⁻¹ * u ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one u, ← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]; congr 1; norm_num
        calc c⁻¹ * u ^ (-(1 / 2 : ℝ)) * (c ^ (-(7 / 4 : ℝ)) * u ^ (-2 : ℝ))
            = (c⁻¹ * c ^ (-(7 / 4 : ℝ))) * (u ^ (-(1 / 2 : ℝ)) * u ^ (-2 : ℝ)) := by ring
          _ = (c ^ (-(1 / 2 : ℝ)) * c ^ (-(9 / 4 : ℝ))) * (u⁻¹ * u ^ (-(3 / 2 : ℝ))) := by rw [hc_eq, hu_eq]
          _ = (c ^ (-(1 / 2 : ℝ)) * u⁻¹) * c ^ (-(9 / 4 : ℝ)) * u ^ (-(3 / 2 : ℝ)) := by ring
      have hstep1 := mul_le_mul (mul_le_mul_of_nonneg_left hD_u (inv_nonneg.mpr hc0.le)) hΔ'
        (abs_nonneg _) (by positivity)
      have hstep2 : (c ^ (-(1 / 2 : ℝ)) * u⁻¹) * c ^ (-(9 / 4 : ℝ)) * u ^ (-(3 / 2 : ℝ)) ≤
          (8 / (3 * a₀)) * (2 : ℝ) ^ (3 / 2 : ℝ) * c ^ (-(9 / 4 : ℝ)) * L ^ (-(3 / 2 : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hcu_ratio (Real.rpow_pos_of_pos hc0 (-(9 / 4 : ℝ))).le
        exact (mul_le_mul h1 hu32_le (Real.rpow_pos_of_pos hu_pos _).le (by positivity)).trans_eq (by ring)
      rw [hT3_eq]
      have hC2_le : C2 ≤ Ca := (le_max_right _ _).trans (le_max_left _ _)
      calc c⁻¹ * hhatIoscD h c u *
            |stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.ce K4 τ₁)) t|
          ≤ c⁻¹ * (CD * u ^ (-(1 / 2 : ℝ))) *
              (CΔ * (π ^ 4 / 144) * c ^ (-(7 / 4 : ℝ)) * u ^ (-2 : ℝ)) := hstep1
        _ = CD * CΔ * (π ^ 4 / 144) *
              (c⁻¹ * u ^ (-(1 / 2 : ℝ)) * (c ^ (-(7 / 4 : ℝ)) * u ^ (-2 : ℝ))) := by ring
        _ = CD * CΔ * (π ^ 4 / 144) *
              ((c ^ (-(1 / 2 : ℝ)) * u⁻¹) * c ^ (-(9 / 4 : ℝ)) * u ^ (-(3 / 2 : ℝ))) := by rw [hpow_combine]
        _ ≤ CD * CΔ * (π ^ 4 / 144) *
              ((8 / (3 * a₀)) * (2 : ℝ) ^ (3 / 2 : ℝ) * c ^ (-(9 / 4 : ℝ)) * L ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep2 (by positivity)
        _ = C2 * (uctAlphaFl * c ^ (-(9 / 4 : ℝ)) * L ^ (-(3 / 2 : ℝ))) := by
            rw [hC2def]; field_simp [hαfl_pos.ne']
        _ ≤ Ca * (uctAlphaFl * c ^ (-(9 / 4 : ℝ)) * L ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hC2_le (by positivity)
    · -- Range 3: `1/8 ≤ t`.
      have hΔ := hcurv3 t ht18
      rw [hτ₁_7] at hΔ
      have hu_ge_m18 : uctM (1 / 8) ≤ u := by
        rw [← hu_eq_m]
        exact uct_m_lower_large.2 t ht18
      have hu_rpow : u ^ (-(1 / 2 : ℝ)) ≤ (uctM (1 / 8)) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hm18_pos hu_ge_m18 (by norm_num)
      have hL_le_c13 : L ≤ c ^ (1 / 3 : ℝ) := by
        have hlog1 : Real.log (c ^ (1 / 3 : ℝ)) ≤ c ^ (1 / 3 : ℝ) := by
          have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ))
          linarith only [hsub]
        rw [Real.log_rpow hc0] at hlog1
        have hpos13 : 0 ≤ c ^ (1 / 3 : ℝ) := (Real.rpow_pos_of_pos hc0 _).le
        linarith only [hL4, hlog1, hpos13]
      have hc114_le : c ^ (-(11 / 4 : ℝ)) ≤ c ^ (-(9 / 4 : ℝ)) * L ^ (-(3 / 2 : ℝ)) := by
        have h1 : (c ^ (1 / 3 : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ L ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hL_pos hL_le_c13 (by norm_num)
        rw [← Real.rpow_mul hc0.le, show (1 / 3 : ℝ) * (-(3 / 2 : ℝ)) = -(1 / 2 : ℝ) by norm_num] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hc0 (-(9 / 4 : ℝ))).le
        have h3 : c ^ (-(9 / 4 : ℝ)) * c ^ (-(1 / 2 : ℝ)) = c ^ (-(11 / 4 : ℝ)) := by
          rw [← Real.rpow_add hc0]; congr 1; norm_num
        linarith only [h2, h3]
      have hc_prod : c⁻¹ * c ^ (-(7 / 4 : ℝ)) = c ^ (-(11 / 4 : ℝ)) := by
        rw [hc_inv_eq, ← Real.rpow_add hc0]; congr 1; norm_num
      have hstep1 := mul_le_mul
        (mul_le_mul_of_nonneg_left (hD_u.trans (mul_le_mul_of_nonneg_left hu_rpow hCD0.le)) (inv_nonneg.mpr hc0.le))
        hΔ (abs_nonneg _) (by positivity)
      rw [hT3_eq]
      have hC3_le : C3 ≤ Ca := le_max_right _ _
      calc c⁻¹ * hhatIoscD h c u *
            |stripDeltaCurv c (fctThetaD (v0 StripKernelChoice.ce K4 τ₁)) t|
          ≤ c⁻¹ * (CD * (uctM (1 / 8)) ^ (-(1 / 2 : ℝ))) * (CΔ * c ^ (-(7 / 4 : ℝ))) := hstep1
        _ = CD * CΔ * (uctM (1 / 8)) ^ (-(1 / 2 : ℝ)) * (c⁻¹ * c ^ (-(7 / 4 : ℝ))) := by ring
        _ = CD * CΔ * (uctM (1 / 8)) ^ (-(1 / 2 : ℝ)) * c ^ (-(11 / 4 : ℝ)) := by rw [hc_prod]
        _ ≤ CD * CΔ * (uctM (1 / 8)) ^ (-(1 / 2 : ℝ)) * (c ^ (-(9 / 4 : ℝ)) * L ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hc114_le (by positivity)
        _ = C3 * (uctAlphaFl * c ^ (-(9 / 4 : ℝ)) * L ^ (-(3 / 2 : ℝ))) := by
            rw [hC3def]; field_simp [hαfl_pos.ne']
        _ ≤ Ca * (uctAlphaFl * c ^ (-(9 / 4 : ℝ)) * L ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hC3_le (by positivity)

/-- **Unconditional `(fct:hhat-mac)` on the transition and macroscopic band `¾ δ_L ≤ L ≤ ¼ log c`**:
for `1 ≤ K4` and a CE zero-pair solution `h : FctWarpSolveStmtK .ce K4`, `FctHhatMacStmt h` holds with no extra
curvature-absorption hypothesis, combining `fctHhatMac_of_curvAbsorb` with `hhatCurvAbsorb_ce`. -/
theorem fctHhatMac_ce {K4 : ℝ} (hK4 : 1 ≤ K4) (h : FctWarpSolveStmtK StripKernelChoice.ce K4) :
    FctHhatMacStmt h :=
  fctHhatMac_of_curvAbsorb hK4 h (hhatCurvAbsorb_ce hK4 h)

/-- info: 'FormalResearch.SignUncertainty.hhatCurvAbsorb_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.hhatCurvAbsorb_ce

/-- info: 'FormalResearch.SignUncertainty.fctHhatMac_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fctHhatMac_ce

end FormalResearch.SignUncertainty
