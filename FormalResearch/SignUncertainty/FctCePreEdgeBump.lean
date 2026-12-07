/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCeHhatPos
public import FormalResearch.SignUncertainty.FctCeOriginEdge
public import FormalResearch.SignUncertainty.FctCeOriginG1
public import FormalResearch.SignUncertainty.FctVacuumPointwise
public import FormalResearch.SignUncertainty.UctStripSplit
public import FormalResearch.SignUncertainty.FctPhiKill
public import FormalResearch.SignUncertainty.FctMomentCore
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Pre-edge bounds for `T₂` (`B_ĥ`), `T₃ = T₃⁻ - T₃⁺` (`B_{-h}`), and `T₅` (`g₁`) (`fct:ce-preedge`)

Source: `CFT/sign_uncertainty/paper/constant_terms_five.tex`, proof of Proposition FCT.9 (`fct:ce-preedge`),
Step 1 (`T₂, T₃, T₅`) and Step 2 (origin-interval bounds for `B_{-h}^±`, `B_ĥ`, `g₁`).

Main results:
* `cePhysBump_pos_neg_bounds`: splitting `B_{-h} = B_{-h}^+ - B_{-h}^-` (`preEdgePosPart` / `preEdgeNegPart`)
  with support in `[3/2 δ_L, ∞)`, strictly absolute upper bound `B_{-h}^-(L) ≤ 4 α_fl L^{-3/2}`,
  `B_{-h}^+(L) = 0` on `[150 δ_L, ∞)`, `B_{-h}^+(L) ≤ C c^{-1/2} L^{-3/2}` on `[3/2 δ_L, 150 δ_L]`,
  and strictly absolute lower bound `B_{-h}^-(L) ≥ (1/200) I_fl(2) > 0` on `[1/2, 2]`.
* `cePreEdge_T2_bounds`: exponential decay and variation bounds for `T₂(ζ) = bumpDW c B_ĥ ζ`
  (both on `Re ζ ≥ σ/2` for Step 1 and at `ζ = 1 - iy/c` for Step 2).
* `cePreEdge_T3_bounds`: `T₃(ζ) = -bumpDW c B_{-h} (1 - ζ) = T₃⁻(ζ) - T₃⁺(ζ)` with strictly absolute
  variation bound for `T₃⁻`, exponential/power-saving bounds for `T₃⁺`, and Step 2 origin bounds.
* `cePreEdge_T5_bounds`: `T₅(ζ) = -d ceWg1Hat (-1) c ζ = d ctWg1K .ce (-1) c (1 - ζ)` satisfies
  `‖T₅(ζ)‖ ≤ C_abs K_d c^{-13/12} (1 + x_-)^{-9/2} σ^{-1/2}` on `Re ζ ≥ σ/2, Re(1-ζ) ≥ (1-σ)/2`,
  plus Cauchy variation bound and Step 2 origin bounds.

Class: proved, unconditional.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-! ### 1. Positive / negative part helpers and elementary Laplace integrals -/

/-- Positive part `max (f x) 0`. -/
noncomputable def preEdgePosPart (f : ℝ → ℝ) (x : ℝ) : ℝ := max (f x) 0

/-- Negative part `max (-f x) 0`. -/
noncomputable def preEdgeNegPart (f : ℝ → ℝ) (x : ℝ) : ℝ := max (-f x) 0

lemma preEdge_eq_pos_sub_neg (f : ℝ → ℝ) (x : ℝ) :
    f x = preEdgePosPart f x - preEdgeNegPart f x := by
  unfold preEdgePosPart preEdgeNegPart
  rcases le_or_gt 0 (f x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring

lemma preEdgePosPart_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ preEdgePosPart f x := le_max_right _ _

lemma preEdgeNegPart_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ preEdgeNegPart f x := le_max_right _ _

lemma preEdgePosPart_le_abs (f : ℝ → ℝ) (x : ℝ) : preEdgePosPart f x ≤ |f x| := by
  unfold preEdgePosPart; exact max_le (le_abs_self _) (abs_nonneg _)

lemma preEdgeNegPart_le_abs (f : ℝ → ℝ) (x : ℝ) : preEdgeNegPart f x ≤ |f x| := by
  unfold preEdgeNegPart; exact max_le (neg_le_abs _) (abs_nonneg _)

/-- Elementary bound `∫_{a}^∞ x^{-1/2} e^{-b x} dx ≤ 3 b^{-1/2}` for `a > 0, b > 0`. -/
lemma integral_rpow_neg_half_mul_exp_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * Real.exp (-(b * x))) (Ici a) ∧
    ∫ x in Ici a, x ^ (-(1 / 2 : ℝ)) * Real.exp (-(b * x)) ≤ 3 * b ^ (-(1 / 2 : ℝ)) := by
  have hint_exp : IntegrableOn (fun x : ℝ => Real.exp (-(b * x))) (Ici (0 : ℝ)) := by
    have h := integrableOn_exp_mul_Ioi (a := -b) (by linarith) 0
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact h.congr_fun (fun x _ => by ring_nf) measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * Real.exp (-(b * x)))
      (volume.restrict (Ici a)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (lt_of_lt_of_le ha hx).ne'
  have hint_a : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * Real.exp (-(b * x))) (Ici a) := by
    refine Integrable.mono' (hint_exp.mono_set (Ici_subset_Ici.mpr ha.le) |>.const_mul (a ^ (-(1 / 2 : ℝ))))
      hmeas (ae_restrict_of_forall_mem measurableSet_Ici fun x hx => ?_)
    have hx0 : 0 < x := lt_of_lt_of_le ha hx
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : x ^ (-(1 / 2 : ℝ)) ≤ a ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ha hx (by norm_num)
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
  refine ⟨hint_a, ?_⟩
  set m : ℝ := max a b⁻¹ with hm_def
  have hm_ge_a : a ≤ m := le_max_left _ _
  have hm_ge_bi : b⁻¹ ≤ m := le_max_right _ _
  have hm_pos : 0 < m := lt_of_lt_of_le ha hm_ge_a
  have hsplit : Ici a = Ico a m ∪ Ici m := (Ico_union_Ici_eq_Ici hm_ge_a).symm
  have hdisj : Disjoint (Ico a m) (Ici m) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx2 hx1.2
  rw [hsplit, setIntegral_union hdisj measurableSet_Ici (hint_a.mono_set Ico_subset_Ici_self)
    (hint_a.mono_set (Ici_subset_Ici.mpr hm_ge_a))]
  have h1 : ∫ x in Ico a m, x ^ (-(1 / 2 : ℝ)) * Real.exp (-(b * x)) ≤ 2 * b ^ (-(1 / 2 : ℝ)) := by
    rcases le_or_gt b⁻¹ a with hba | hba
    · have hm_eq : m = a := max_eq_left hba
      rw [hm_eq, Ico_self, Measure.restrict_empty, integral_zero_measure]
      positivity
    · have hm_eq : m = b⁻¹ := max_eq_right hba.le
      rw [hm_eq, MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hba.le]
      have hint_pow : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 b⁻¹ :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have ha_mem : a ∈ Set.uIcc (0 : ℝ) b⁻¹ := Set.mem_uIcc.mpr (Or.inl ⟨ha.le, hba.le⟩)
      have hle_sub : ∫ x in a..b⁻¹, x ^ (-(1 / 2 : ℝ)) * Real.exp (-(b * x)) ≤
          ∫ x in a..b⁻¹, x ^ (-(1 / 2 : ℝ)) := by
        refine intervalIntegral.integral_mono_on hba.le ?_
          (hint_pow.mono_set (uIcc_subset_uIcc_right ha_mem)) fun x hx => ?_
        · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hba.le]
          exact hint_a.mono_set (fun x hx => hx.1.le)
        · have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
          have hexp : Real.exp (-(b * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          exact mul_le_of_le_one_right (Real.rpow_nonneg hx0.le _) hexp
      have hsub_0 : ∫ x in a..b⁻¹, x ^ (-(1 / 2 : ℝ)) ≤ ∫ x in (0 : ℝ)..b⁻¹, x ^ (-(1 / 2 : ℝ)) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_pow.mono_set (uIcc_subset_uIcc_left ha_mem))
          (hint_pow.mono_set (uIcc_subset_uIcc_right ha_mem))]
        have hnn : 0 ≤ ∫ x in (0 : ℝ)..a, x ^ (-(1 / 2 : ℝ)) :=
          intervalIntegral.integral_nonneg ha.le fun x hx => Real.rpow_nonneg hx.1 _
        linarith
      have heval : ∫ x in (0 : ℝ)..b⁻¹, x ^ (-(1 / 2 : ℝ)) = 2 * b ^ (-(1 / 2 : ℝ)) := by
        rw [integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))]
        have h0 : (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 0 := by norm_num
        rw [h0, sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.inv_rpow hb.le,
          ← Real.rpow_neg hb.le]
        ring
      exact (hle_sub.trans hsub_0).trans_eq heval
  have h2 : ∫ x in Ici m, x ^ (-(1 / 2 : ℝ)) * Real.exp (-(b * x)) ≤ b ^ (-(1 / 2 : ℝ)) := by
    have hpow_le : ∀ x ∈ Ici m, x ^ (-(1 / 2 : ℝ)) * Real.exp (-(b * x)) ≤
        b ^ (1 / 2 : ℝ) * Real.exp (-(b * x)) := fun x hx => by
      have hx_bi : b⁻¹ ≤ x := hm_ge_bi.trans hx
      have h1 : x ^ (-(1 / 2 : ℝ)) ≤ (b⁻¹) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hb) hx_bi (by norm_num)
      rw [Real.inv_rpow hb.le, Real.rpow_neg hb.le, inv_inv] at h1
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h_int_m : ∫ x in Ici m, x ^ (-(1 / 2 : ℝ)) * Real.exp (-(b * x)) ≤
        ∫ x in Ici m, b ^ (1 / 2 : ℝ) * Real.exp (-(b * x)) :=
      setIntegral_mono_on (hint_a.mono_set (Ici_subset_Ici.mpr hm_ge_a))
        ((hint_exp.mono_set (Ici_subset_Ici.mpr hm_pos.le)).const_mul _) measurableSet_Ici hpow_le
    have h_le_0 : ∫ x in Ici m, Real.exp (-(b * x)) ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-(b * x)) := by
      rw [← integral_Ici_eq_integral_Ioi]
      exact setIntegral_mono_set hint_exp (ae_of_all _ fun x => (Real.exp_pos _).le)
        (Eventually.of_forall (Ici_subset_Ici.mpr hm_pos.le))
    have h_eval : ∫ x in Ioi (0 : ℝ), Real.exp (-(b * x)) = b⁻¹ := by
      have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-(b * x)) = ∫ x in Ioi (0 : ℝ), Real.exp ((-b) * x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => by congr 1; ring
      rw [hcongr, integral_exp_mul_Ioi (by linarith : -b < 0) 0]
      simp [neg_div, div_neg]
    have hprod : b ^ (1 / 2 : ℝ) * b⁻¹ = b ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one b, ← Real.rpow_add hb]; congr 1; norm_num
    calc ∫ x in Ici m, x ^ (-(1 / 2 : ℝ)) * Real.exp (-(b * x))
        ≤ ∫ x in Ici m, b ^ (1 / 2 : ℝ) * Real.exp (-(b * x)) := h_int_m
      _ = b ^ (1 / 2 : ℝ) * ∫ x in Ici m, Real.exp (-(b * x)) := integral_const_mul _ _
      _ ≤ b ^ (1 / 2 : ℝ) * b⁻¹ := by
            rw [← h_eval]; exact mul_le_mul_of_nonneg_left h_le_0 (Real.rpow_nonneg hb.le _)
      _ = b ^ (-(1 / 2 : ℝ)) := hprod
  linarith only [h1, h2]

/-- Elementary bound `|e^{i θ} - 1| ≤ |θ|` for real `θ`. -/
lemma norm_exp_I_mul_sub_one_le (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact h1.cexp
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
      simp)
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ θ)
  simpa [sub_zero, Complex.exp_zero, Real.norm_eq_abs] using hmvt

/-- Elementary bound `‖e^{-c (σ + iτ) x} - e^{-c σ x}‖ ≤ c |τ| x e^{-c σ x}` for `c ≥ 0, x ≥ 0`. -/
lemma norm_exp_sub_exp_imag_le {c σ τ x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    ‖Complex.exp (-((c : ℂ) * ((σ : ℂ) + (τ : ℂ) * Complex.I)) * (x : ℂ)) -
      Complex.exp (-((c : ℂ) * (σ : ℂ)) * (x : ℂ))‖ ≤
      c * |τ| * x * Real.exp (-(c * σ * x)) := by
  have hfac : Complex.exp (-((c : ℂ) * ((σ : ℂ) + (τ : ℂ) * Complex.I)) * (x : ℂ)) -
      Complex.exp (-((c : ℂ) * (σ : ℂ)) * (x : ℂ)) =
      Complex.exp (-((c : ℂ) * (σ : ℂ)) * (x : ℂ)) *
        (Complex.exp (((-(c * τ * x) : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp]
  have hre : (-((c : ℂ) * (σ : ℂ)) * (x : ℂ)).re = -(c * σ * x) := by simp [Complex.mul_re]
  rw [hre]
  calc Real.exp (-(c * σ * x)) * ‖Complex.exp (((-(c * τ * x) : ℝ) : ℂ) * Complex.I) - 1‖
      ≤ Real.exp (-(c * σ * x)) * |-(c * τ * x)| :=
        mul_le_mul_of_nonneg_left (norm_exp_I_mul_sub_one_le _) (Real.exp_pos _).le
    _ = c * |τ| * x * Real.exp (-(c * σ * x)) := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hx]; ring

/-- Elementary bound `u * e^{-u/2} ≤ 2` for `u ≥ 0`. -/
lemma mul_exp_neg_half_le_two {u : ℝ} (_hu : 0 ≤ u) : u * Real.exp (-(u / 2)) ≤ 2 := by
  have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(u / 2))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  linarith

/-! ### 2. Pointwise decomposition of `B_{-h} = cePhysBump χ h c K1` (`B_{-h} = B_{-h}^+ - B_{-h}^-`) -/

/-- Upper bound `ceEll y ≤ (17 / 48) * y ^ 2` for `0 < y ≤ 1/2`. -/
private lemma ceEll_le_17_48_sq {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) :
    ceEll y ≤ (17 / 48 : ℝ) * y ^ 2 := by
  have hsh_ge : y ≤ Real.sinh y := Real.self_le_sinh_iff.mpr hy0.le
  have hsh_pos : 0 < Real.sinh y := lt_of_lt_of_le hy0 hsh_ge
  have hsh_ub : ∀ s ∈ Icc (0 : ℝ) (1 / 2), Real.sinh s ≤ (17 / 16 : ℝ) * s := fun s hs => by
    have h1 := FctPhiKill.sinh_taylor5_bound hs.1 (by linarith [hs.2])
    have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
    have hs3 : s ^ 3 ≤ (1 / 4 : ℝ) * s := by nlinarith [hs.1, hs2]
    have hs5 : s ^ 5 ≤ (1 / 16 : ℝ) * s := by nlinarith [hs.1, hs2, hs3]
    have hs7 : s ^ 7 ≤ (1 / 64 : ℝ) * s := by nlinarith [hs.1, hs2, hs5]
    linarith [hs.1, (abs_le.mp h1).2, hs3, hs5, hs7]
  have hnum_le : y * Real.cosh y - Real.sinh y ≤ (17 / 48 : ℝ) * y ^ 3 := by
    let F : ℝ → ℝ := fun t => (17 / 48 : ℝ) * t ^ 3 - (t * Real.cosh t - Real.sinh t)
    have hd : ∀ s : ℝ, HasDerivAt F (s * ((17 / 16 : ℝ) * s - Real.sinh s)) s := fun s => by
      have h1 : HasDerivAt (fun t : ℝ => (17 / 48 : ℝ) * t ^ 3) ((17 / 16 : ℝ) * s ^ 2) s := by
        refine ((hasDerivAt_pow 3 s).const_mul (17 / 48 : ℝ)).congr_deriv ?_; ring
      have h2 : HasDerivAt (fun t : ℝ => t * Real.cosh t - Real.sinh t) (s * Real.sinh s) s := by
        have := ((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)
        exact this.congr_deriv (by dsimp only [id]; ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hF_cont : Continuous F := by
      dsimp only [F]; fun_prop
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) y) hF_cont.continuousOn
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hsm := interior_subset hs
        rw [(hd s).deriv]
        exact mul_nonneg hsm.1 (sub_nonneg.mpr (hsh_ub s ⟨hsm.1, hsm.2.trans hy1⟩)))
    have h0 := hmono (left_mem_Icc.mpr hy0.le) (right_mem_Icc.mpr hy0.le) hy0.le
    have hF0 : F 0 = 0 := by dsimp only [F]; simp
    rw [hF0] at h0
    dsimp only [F] at h0; linarith
  have hquot : y / Real.tanh y - 1 ≤ (17 / 48 : ℝ) * y ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div, div_sub_one hsh_pos.ne']
    calc (y * Real.cosh y - Real.sinh y) / Real.sinh y
        ≤ ((17 / 48 : ℝ) * y ^ 3) / y := div_le_div₀ (by positivity) hnum_le hy0 hsh_ge
      _ = (17 / 48 : ℝ) * y ^ 2 := by field_simp [hy0.ne']
  unfold ceEll
  have hpos_q : 0 < y / Real.tanh y := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hy0 (div_pos hsh_pos (Real.cosh_pos y))
  exact (Real.log_le_sub_one_of_pos hpos_q).trans hquot

/-- `uctM (10 τ) ≤ 120 * uctM τ` for `0 < τ ≤ 1/50`. -/
private lemma uctM_ten_le_120 {τ : ℝ} (hτ : 0 < τ) (hτ50 : τ ≤ 1 / 50) :
    uctM (10 * τ) ≤ 120 * uctM τ := by
  have hx1 : 0 < π * τ / 2 := by positivity
  have hx1_le : π * τ / 2 ≤ 1 / 2 := by nlinarith [Real.pi_lt_four]
  have hx10 : 0 < π * (10 * τ) / 2 := by positivity
  have hx10_le : π * (10 * τ) / 2 ≤ 1 / 2 := by nlinarith [Real.pi_lt_four]
  have h1 := FctPhiKill.ceEll_taylor4 hx1 hx1_le
  rw [abs_le] at h1
  set x : ℝ := π * τ / 2 with hxdef
  have hx_lt : x ≤ 1 / 20 := by rw [hxdef]; nlinarith [Real.pi_lt_four]
  have hx10_eq : π * (10 * τ) / 2 = 10 * x := by rw [hxdef]; ring
  have hx2 : x ^ 2 ≤ 1 / 400 := by
    have := pow_le_pow_left₀ hx1.le hx_lt 2; norm_num at this; exact this
  have hx4 : x ^ 4 ≤ (1 / 400) * x ^ 2 := by
    rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]; exact mul_le_mul_of_nonneg_right hx2 (sq_nonneg x)
  have hx6 : x ^ 6 ≤ (1 / 160000) * x ^ 2 := by
    rw [show x ^ 6 = x ^ 2 * x ^ 4 by ring]
    calc x ^ 2 * x ^ 4 ≤ (1 / 400) * ((1 / 400) * x ^ 2) :=
          mul_le_mul hx2 hx4 (pow_nonneg hx1.le 4) (by norm_num)
      _ = (1 / 160000) * x ^ 2 := by ring
  have hlo : (3 / 10 : ℝ) * x ^ 2 ≤ ceEll x := by nlinarith [h1.1, sq_nonneg x, hx4, hx6]
  have hhi : ceEll (10 * x) ≤ 36 * x ^ 2 := by
    have h10 := ceEll_le_17_48_sq (y := 10 * x) (by linarith) (by linarith)
    nlinarith [sq_nonneg x]
  change ceEll (π * (10 * τ) / 2) ≤ 120 * ceEll (π * τ / 2)
  rw [hx10_eq, ← hxdef]
  linarith only [hlo, hhi]

/-- Elementary lower bound `(3/16) t^2 ≤ uctM t` for `0 < t ≤ 3/10`. -/
private lemma uctM_ge_3_16_sq {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 3 / 10) :
    (3 / 16 : ℝ) * t ^ 2 ≤ uctM t := by
  have hx0 : 0 < π * t / 2 := by positivity
  have hx1 : π * t / 2 ≤ 1 / 2 := by nlinarith [Real.pi_lt_d2]
  set x : ℝ := π * t / 2 with hxdef
  have hsh_ge : x ≤ Real.sinh x := Real.self_le_sinh_iff.mpr hx0.le
  have hsh_pos : 0 < Real.sinh x := lt_of_lt_of_le hx0 hsh_ge
  -- `x cosh x - sinh x ≥ x^3 / 3` by monotonicity of `s ↦ s cosh s - sinh s - s^3 / 3`
  have hnum_ge : x ^ 3 / 3 ≤ x * Real.cosh x - Real.sinh x := by
    let F : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u - u ^ 3 / 3
    have hd : ∀ s : ℝ, HasDerivAt F (s * (Real.sinh s - s)) s := fun s => by
      have h1 : HasDerivAt (fun u : ℝ => u * Real.cosh u - Real.sinh u) (s * Real.sinh s) s := by
        have := ((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)
        exact this.congr_deriv (by dsimp only [id]; ring)
      have h2 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (s ^ 2) s := by
        refine ((hasDerivAt_pow 3 s).div_const 3).congr_deriv ?_; ring
      exact (h1.sub h2).congr_deriv (by ring)
    have hF_cont : Continuous F := by dsimp only [F]; fun_prop
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) x) hF_cont.continuousOn
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hsm := interior_subset hs
        rw [(hd s).deriv]
        exact mul_nonneg hsm.1 (sub_nonneg.mpr (Real.self_le_sinh_iff.mpr hsm.1)))
    have h0 := hmono (left_mem_Icc.mpr hx0.le) (right_mem_Icc.mpr hx0.le) hx0.le
    have hF0 : F 0 = 0 := by dsimp only [F]; simp
    rw [hF0] at h0; dsimp only [F] at h0; linarith
  have hsh_le : Real.sinh x ≤ 2 * x := by
    have h1 := FctPhiKill.sinh_taylor5_bound hx0.le (by linarith)
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
    have hx3 : x ^ 3 ≤ (1 / 4 : ℝ) * x := by nlinarith
    have hx5 : x ^ 5 ≤ (1 / 16 : ℝ) * x := by nlinarith
    have hx7 : x ^ 7 ≤ (1 / 64 : ℝ) * x := by nlinarith
    linarith [(abs_le.mp h1).2, hx3, hx5, hx7]
  have hquot : 1 + x ^ 2 / 6 ≤ x / Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div]
    have h1 : x * Real.cosh x / Real.sinh x - 1 = (x * Real.cosh x - Real.sinh x) / Real.sinh x :=
      div_sub_one hsh_pos.ne'
    have hdiv : x ^ 2 / 6 ≤ (x * Real.cosh x - Real.sinh x) / Real.sinh x := by
      calc x ^ 2 / 6 = (x ^ 3 / 3) / (2 * x) := by field_simp [hx0.ne']; ring
        _ ≤ (x * Real.cosh x - Real.sinh x) / Real.sinh x :=
          div_le_div₀ (le_trans (by positivity) hnum_ge) hnum_ge hsh_pos hsh_le
    linarith
  have hlog : x ^ 2 / 12 ≤ Real.log (x / Real.tanh x) := by
    have h1 : x ^ 2 / 12 ≤ Real.log (1 + x ^ 2 / 6) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have hu0 : 0 ≤ x ^ 2 / 12 := by positivity
      have hu1 : x ^ 2 / 12 ≤ 1 / 4 := by nlinarith
      have hb := Real.exp_bound (x := x ^ 2 / 12) (n := 2) (by rw [abs_of_nonneg hu0]; linarith) (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
        Nat.cast_one, div_one, zero_add, abs_of_nonneg hu0] at hb
      nlinarith [(abs_le.mp hb).2]
    exact h1.trans (Real.log_le_log (by positivity) hquot)
  change (3 / 16 : ℝ) * t ^ 2 ≤ ceEll (π * t / 2)
  rw [← hxdef]; unfold ceEll
  have hpi : 9 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hxsq : (9 / 4 : ℝ) * t ^ 2 ≤ x ^ 2 := by rw [hxdef]; nlinarith [sq_nonneg t]
  nlinarith [hlog, hxsq]

/-- For `0 < u ≤ 1/100`, `tau0 u ≤ 3 * √u`. -/
private lemma tau0_le_three_sqrt {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 100) :
    tau0 u ≤ 3 * Real.sqrt u := by
  have h3s_pos : 0 < 3 * Real.sqrt u := by positivity
  have h3s_le : 3 * Real.sqrt u ≤ 3 / 10 := by
    have hsq : Real.sqrt u ≤ 1 / 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    linarith
  have hm : u ≤ uctM (3 * Real.sqrt u) := by
    have h1 := uctM_ge_3_16_sq h3s_pos h3s_le
    rw [mul_pow, Real.sq_sqrt hu0.le] at h1
    nlinarith
  by_contra hgt
  push Not at hgt
  have hlt := uctM_strictMonoOn h3s_pos (tau0_pos hu0) hgt
  have heq : uctM (tau0 u) = u := ceEll_tau0 hu0
  linarith

/-- Auxiliary setup for `cePhysBump_pos_neg_bounds`: gives `hδ_lo, hδ_hi, h150δ, hs_small, hL1_small, hΔ_small, hγ_bounds, hOF_gap`. -/
private lemma cePhysBump_OF_setup {χ : ℝ → ℝ} (_hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) {K1 : ℝ} (hK1 : 0 ≤ K1)
    {a₀ a₁ c₀_in : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hδ_bds : ∀ {c : ℝ}, c₀_in ≤ c →
      a₀ * c ^ (-(1 / 2 : ℝ)) ≤ physDelta c ∧ physDelta c ≤ a₁ * c ^ (-(1 / 2 : ℝ)) ∧
      0 < physDelta c ∧ |physShift (-1) c| ≤ 3 / 2 * physDelta c / 2) :
    ∃ c₀ : ℝ, max c₀_in 64 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      let δ := physDelta c
      let s := physShift (-1) c
      let L1 := physL1 (fctWarpT1K .ce h) (-1) c
      let τ₁ := c ^ (-(1 / 4 : ℝ))
      150 * δ ≤ 1 / 4 ∧
      |s| ≤ (1 / 20 : ℝ) * (3 / 2 * δ) ∧
      |L1| ≤ (1 / 20 : ℝ) * (3 / 2 * δ) ∧
      (∀ t : ℝ, 0 < t → |stripDeltaCurv c (FctMoment.fctThetaD (v0 .ce K4 τ₁)) t| ≤
        (1 / 100 : ℝ) * min (150 * a₀ * c ^ (-(1 / 2 : ℝ))) 1) ∧
      (∀ x : ℝ, 3 / 2 * δ ≤ x → 1 / 2 ≤ physGamma c s x ∧ physGamma c s x ≤ 1) ∧
      (∀ x : ℝ, 150 * δ ≤ x →
        0 < physF s L1 x ∧
        (1 + physEta c K1 x) * physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x -
          (1 - physEta c K1 x) * physF s L1 x ≤ -((1 / 20 : ℝ) * min (x - s) 1) * physF s L1 x) := by
  have hwz := fctWarpZeroK_of_solve .ce h
  obtain ⟨Cz, cz, hCz⟩ := hwz
  obtain ⟨Kθ, hKθ⟩ := ctTheta1_bound
  have hKθ0 : 0 ≤ Kθ := (abs_nonneg _).trans (hKθ (-1))
  obtain ⟨CL1, cL1, hCL1_0, hcL1_1, hL1_bd⟩ := (zeroPairBoundsK .ce h).L1_le
  obtain ⟨τv, hτv, hvb⟩ := vTotal_bounds StripKernelChoice.ce
  obtain ⟨Mv, hMv0, hvbd⟩ := hvb K4 hK4
  obtain ⟨τd, hτd, _, hΔall⟩ := stripDeltaCurv_le_all StripKernelChoice.ce
  obtain ⟨CΔ, hCΔ0, hΔbd⟩ := hΔall K4 hK4
  obtain ⟨Cpk, hCpk0, hCpk⟩ := FctPhiKill.norm_phiPQ_le 8 8
  obtain ⟨c_τv, _, hcτv⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4) (η := min (min τv τd) (1 / 50))
    (by norm_num) (by positivity)
  obtain ⟨c_α, _, hcα⟩ := FctSym.exists_rpow_neg_le (p := 1 / 6) (η := 1 / (|Cz| + 1)) (by norm_num) (by positivity)
  obtain ⟨c_δ1, _, hcδ1⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2) (η := 1 / (600 * a₁ + 1)) (by norm_num) (by positivity)
  obtain ⟨c_s, _, hcs⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2) (η := (1 / 20) * (3 / 2 * a₀) / (Kθ + 1)) (by norm_num) (by positivity)
  obtain ⟨c_L1, _, hcL1⟩ := FctSym.exists_rpow_neg_le (p := 1 / 6) (η := (1 / 20) * (3 / 2 * a₀) / (CL1 + 1)) (by norm_num) (by positivity)
  obtain ⟨c_Δ, _, hcΔ⟩ := FctSym.exists_rpow_neg_le (p := 1 / 4) (η := (1 / 100) * min (150 * a₀) 1 / (CΔ + 1)) (by norm_num) (by positivity)
  obtain ⟨c_η, _, hcη⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2)
    (η := (1 / 100) * min (150 * a₀) 1 / (K1 * (1 / (150 * a₀) ^ 2 + 1) + 1)) (by norm_num) (by positivity)
  obtain ⟨c_pk, _, hcpk⟩ := FctSym.exists_rpow_neg_le (p := 1 / 6)
    (η := 1 / (100 * (CL1 * Cpk * 3 ^ 8 + CL1 * Cpk + 1))) (by norm_num) (by positivity)
  obtain ⟨c_g, _, hcg⟩ := FctSym.exists_rpow_neg_le (p := 1 / 2)
    (η := (1 / 2) / ((5 * π ^ 2 / 96) * (3 / 4 * a₀) ^ (-3 : ℝ) + 1)) (by norm_num) (by positivity)
  set c₀ : ℝ := max (max (max (max c₀_in cz) (max cL1 c_τv)) (max (max c_α c_δ1) (max c_s c_L1)))
    (max (max (max c_Δ c_η) (max c_pk c_g)) 64)
  refine ⟨c₀, max_le (((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)))
    ((le_max_right _ _).trans (le_max_right _ _)), fun {c} hc => ?_⟩
  have hc_in' : c₀_in ≤ c := (((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc)
  have hcz' : cz ≤ c := (((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc)
  have hcL1_1' : cL1 ≤ c := (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc)
  have hcτv' : c_τv ≤ c := (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hc)
  have hcα' : c_α ≤ c := (((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc)
  have hcδ1' : c_δ1 ≤ c := (((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc)
  have hcs' : c_s ≤ c := (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc)
  have hcL1' : c_L1 ≤ c := (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hc)
  have hcΔ' : c_Δ ≤ c := (((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc)
  have hcη' : c_η ≤ c := (((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc)
  have hcpk' : c_pk ≤ c := (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc)
  have hcg' : c_g ≤ c := (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hc)
  have hc64 : 64 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc64]
  have hc1 : 1 ≤ c := by linarith only [hc64]
  obtain ⟨hδ_lo, hδ_hi, hδ0, hs_half⟩ := hδ_bds hc_in'
  set δ := physDelta c with hδ_def
  set s := physShift (-1) c with hs_def
  set L1 := physL1 (fctWarpT1K .ce h) (-1) c with hL1_def
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁_def
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hτ₁4 : τ₁ ^ 4 * c = 1 := by
    rw [hτ₁_def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hc0.ne']
  have hτ₁_min : τ₁ ≤ min (min τv τd) (1 / 50) := hcτv c hcτv'
  have hτ₁_v : τ₁ ≤ τv := hτ₁_min.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ₁_d : τ₁ ≤ τd := hτ₁_min.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ₁_50 : τ₁ ≤ 1 / 50 := hτ₁_min.trans (min_le_right _ _)
  have hα_le : |fctWarpAlphaK .ce h (-1) c| ≤ τ₁ ^ 2 := by
    have hα1 := (hCz (-1) c rfl hcz').2
    have hsplit : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * τ₁ ^ 2 := by
      rw [hτ₁_def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; congr 1; norm_num
    have hsmall : Cz * c ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      calc Cz * c ^ (-(1 / 6 : ℝ)) ≤ |Cz| * c ^ (-(1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self Cz) (Real.rpow_nonneg hc0.le _)
        _ ≤ |Cz| * (1 / (|Cz| + 1)) := mul_le_mul_of_nonneg_left (hcα c hcα') (abs_nonneg _)
        _ ≤ 1 := by rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]; linarith
    rw [hsplit, ← mul_assoc] at hα1
    exact hα1.trans (mul_le_of_le_one_left (sq_nonneg τ₁) hsmall)
  have h150δ : 150 * δ ≤ 1 / 4 := by
    have h1 := hcδ1 c hcδ1'
    have h2 : a₁ * c ^ (-(1 / 2 : ℝ)) ≤ 1 / 600 := by
      calc a₁ * c ^ (-(1 / 2 : ℝ)) ≤ a₁ * (1 / (600 * a₁ + 1)) := mul_le_mul_of_nonneg_left h1 ha₁.le
        _ ≤ 1 / 600 := by
            rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    linarith only [hδ_hi, h2]
  have hs_small : |s| ≤ (1 / 20 : ℝ) * (3 / 2 * δ) := by
    have hs1 : |s| = |ctTheta1 (-1)| * c⁻¹ := by
      rw [hs_def, physShift, abs_div, abs_of_pos hc0, div_eq_mul_inv]
    have hsplit : c⁻¹ = c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0, ← Real.rpow_neg_one]; norm_num
    rw [hs1, hsplit, ← mul_assoc]
    have h1 : |ctTheta1 (-1)| * c ^ (-(1 / 2 : ℝ)) ≤ (1 / 20) * (3 / 2 * a₀) := by
      calc |ctTheta1 (-1)| * c ^ (-(1 / 2 : ℝ))
          ≤ Kθ * ((1 / 20) * (3 / 2 * a₀) / (Kθ + 1)) :=
            mul_le_mul (hKθ (-1)) (hcs c hcs') (Real.rpow_nonneg hc0.le _) hKθ0
        _ ≤ (1 / 20) * (3 / 2 * a₀) := by
            rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
            have hnn : 0 ≤ (1 / 20 : ℝ) * (3 / 2 * a₀) := by positivity
            linarith only [hnn]
    calc |ctTheta1 (-1)| * c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ))
        ≤ (1 / 20) * (3 / 2 * a₀) * c ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hc0.le _)
      _ = (1 / 20) * (3 / 2 * (a₀ * c ^ (-(1 / 2 : ℝ)))) := by ring
      _ ≤ (1 / 20) * (3 / 2 * δ) := by gcongr
  have hL1_small : |L1| ≤ (1 / 20 : ℝ) * (3 / 2 * δ) := by
    have h1 : |L1| ≤ CL1 * c ^ (-(2 / 3 : ℝ)) := by
      rw [hL1_def]; unfold physL1; rw [physL1_fctWarpT1K .ce h hc0]
      exact hL1_bd (-1) c rfl hcL1_1'
    have hsplit : c ^ (-(2 / 3 : ℝ)) = c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    rw [hsplit, ← mul_assoc] at h1
    have h2 : CL1 * c ^ (-(1 / 6 : ℝ)) ≤ (1 / 20) * (3 / 2 * a₀) := by
      calc CL1 * c ^ (-(1 / 6 : ℝ))
          ≤ CL1 * ((1 / 20) * (3 / 2 * a₀) / (CL1 + 1)) := mul_le_mul_of_nonneg_left (hcL1 c hcL1') hCL1_0
        _ ≤ (1 / 20) * (3 / 2 * a₀) := by
            rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hCL1_0])]
            have hnn : 0 ≤ (1 / 20 : ℝ) * (3 / 2 * a₀) := by linarith only [ha₀]
            linarith only [hnn]
    calc |L1| ≤ CL1 * c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := h1
      _ ≤ (1 / 20) * (3 / 2 * a₀) * c ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hc0.le _)
      _ = (1 / 20) * (3 / 2 * (a₀ * c ^ (-(1 / 2 : ℝ)))) := by ring
      _ ≤ (1 / 20) * (3 / 2 * δ) := by linarith only [hδ_lo]
  have hΔ_small : ∀ t : ℝ, 0 < t → |stripDeltaCurv c (FctMoment.fctThetaD (v0 .ce K4 τ₁)) t| ≤
      (1 / 100 : ℝ) * min (150 * a₀ * c ^ (-(1 / 2 : ℝ))) 1 := by
    intro t ht
    have h1 := hΔbd hc0 hτ₁0 hτ₁_d hτ₁4 hα_le t ht
    have hτ3 : τ₁ ^ 3 = c ^ (-(1 / 4 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
      rw [hτ₁_def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0]; congr 1; norm_num
    have hmin_le : min (150 * a₀) 1 * c ^ (-(1 / 2 : ℝ)) ≤ min (150 * a₀ * c ^ (-(1 / 2 : ℝ))) 1 := by
      apply le_min
      · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hc0.le _)
      · calc min (150 * a₀) 1 * c ^ (-(1 / 2 : ℝ)) ≤ 1 * 1 :=
              mul_le_mul (min_le_right _ _) (Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num))
                (Real.rpow_nonneg hc0.le _) zero_le_one
          _ = 1 := one_mul 1
    have h2 : CΔ * c ^ (-(1 / 4 : ℝ)) ≤ (1 / 100) * min (150 * a₀) 1 := by
      have hmin_nn : 0 ≤ min (150 * a₀) 1 := le_min (by linarith only [ha₀]) zero_le_one
      calc CΔ * c ^ (-(1 / 4 : ℝ))
          ≤ CΔ * ((1 / 100) * min (150 * a₀) 1 / (CΔ + 1)) := mul_le_mul_of_nonneg_left (hcΔ c hcΔ') hCΔ0
        _ ≤ (1 / 100) * min (150 * a₀) 1 := by
            rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hCΔ0])]
            linarith only [hmin_nn]
    calc |stripDeltaCurv c (FctMoment.fctThetaD (v0 .ce K4 τ₁)) t| ≤ CΔ * τ₁ ^ 3 := h1
      _ = (CΔ * c ^ (-(1 / 4 : ℝ))) * c ^ (-(1 / 2 : ℝ)) := by rw [hτ3]; ring
      _ ≤ ((1 / 100) * min (150 * a₀) 1) * c ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hc0.le _)
      _ = (1 / 100) * (min (150 * a₀) 1 * c ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ (1 / 100) * min (150 * a₀ * c ^ (-(1 / 2 : ℝ))) 1 := by linarith only [hmin_le]
  have hγ_bounds : ∀ x : ℝ, 3 / 2 * δ ≤ x → 1 / 2 ≤ physGamma c s x ∧ physGamma c s x ≤ 1 := by
    intro x hx
    have h34a0 : 0 < 3 / 4 * a₀ := by linarith only [ha₀]
    have hcm12_pos : 0 < c ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hc0 _
    have hu_lo : (3 / 4 * a₀) * c ^ (-(1 / 2 : ℝ)) ≤ x - s := by
      have : s ≤ (3 / 4 : ℝ) * δ := by
        have h1 := (abs_le.mp hs_half).2
        linarith only [h1]
      linarith only [this, hx, hδ_lo]
    have hu0 : 0 < x - s := lt_of_lt_of_le (mul_pos h34a0 hcm12_pos) hu_lo
    unfold physGamma
    have hterm_nn : 0 ≤ 5 * π ^ 2 / 96 * c⁻¹ ^ 2 * (x - s) ^ (-3 : ℝ) :=
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg π)) (by norm_num))
        (sq_nonneg c⁻¹)) (Real.rpow_nonneg hu0.le _)
    refine ⟨?_, by linarith only [hterm_nn]⟩
    have hu3 : (x - s) ^ (-3 : ℝ) ≤ ((3 / 4 * a₀) * c ^ (-(1 / 2 : ℝ))) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos h34a0 hcm12_pos) hu_lo (by norm_num)
    rw [Real.mul_rpow h34a0.le hcm12_pos.le, ← Real.rpow_mul hc0.le] at hu3
    have hpow : c⁻¹ ^ 2 * c ^ (-(1 / 2 : ℝ) * -3) = c ^ (-(1 / 2 : ℝ)) := by
      rw [show c⁻¹ ^ 2 = c ^ (-2 : ℝ) by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc0.le, Real.rpow_natCast, inv_pow],
        ← Real.rpow_add hc0]
      congr 1; norm_num
    have hpref_nn : 0 ≤ (5 * π ^ 2 / 96) * c⁻¹ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg π)) (by norm_num)) (sq_nonneg c⁻¹)
    have hprod : (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * (x - s) ^ (-3 : ℝ) ≤
        (5 * π ^ 2 / 96) * (3 / 4 * a₀) ^ (-3 : ℝ) * c ^ (-(1 / 2 : ℝ)) := by
      calc (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * (x - s) ^ (-3 : ℝ)
          ≤ (5 * π ^ 2 / 96) * c⁻¹ ^ 2 * ((3 / 4 * a₀) ^ (-3 : ℝ) * c ^ (-(1 / 2 : ℝ) * -3)) :=
            mul_le_mul_of_nonneg_left hu3 hpref_nn
        _ = (5 * π ^ 2 / 96) * (3 / 4 * a₀) ^ (-3 : ℝ) * (c⁻¹ ^ 2 * c ^ (-(1 / 2 : ℝ) * -3)) := by ring
        _ = (5 * π ^ 2 / 96) * (3 / 4 * a₀) ^ (-3 : ℝ) * c ^ (-(1 / 2 : ℝ)) := by rw [hpow]
    have hsm : (5 * π ^ 2 / 96) * (3 / 4 * a₀) ^ (-3 : ℝ) * c ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      set Gc := (5 * π ^ 2 / 96) * (3 / 4 * a₀) ^ (-3 : ℝ)
      have hGc_nn : 0 ≤ Gc := mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg π)) (by norm_num))
        (Real.rpow_nonneg h34a0.le _)
      calc Gc * c ^ (-(1 / 2 : ℝ)) ≤ Gc * ((1 / 2) / (Gc + 1)) :=
            mul_le_mul_of_nonneg_left (hcg c hcg') hGc_nn
        _ ≤ 1 / 2 := by
            rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hGc_nn])]
            linarith only [hGc_nn]
    linarith only [hprod, hsm]
  -- Shared upper bound on `(1 + η) O - (1 - η) F` for `x ≥ 150 δ`
  have hOF_gap : ∀ x : ℝ, 150 * δ ≤ x →
      let F := physF s L1 x
      let O := physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x
      0 < F ∧ (1 + physEta c K1 x) * O - (1 - physEta c K1 x) * F ≤ -((1 / 20 : ℝ) * min (x - s) 1) * F := by
    intro x hx
    dsimp only
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    have hu_ge149 : 149 * δ ≤ x - s := by linarith [(abs_le.mp hs_small).2]
    have hu0 : 0 < x - s := lt_of_lt_of_le (by positivity) hu_ge149
    have hxL0 : 0 < x - L1 := by linarith [(abs_le.mp hL1_small).2]
    have hF_pos : 0 < physF s L1 x := by unfold physF uctIfl; have := uctAlphaFl_pos; positivity
    refine ⟨hF_pos, ?_⟩
    -- `tau0 (x - s) ≥ 10 * τ₁`, so `vTotal = 0`
    have htau_ge10 : 10 * τ₁ ≤ tau0 (x - s) := by
      have hm10 : uctM (10 * τ₁) < x - s := by
        have h1 := uctM_ten_le_120 hτ₁0 hτ₁_50
        change uctM (10 * τ₁) ≤ 120 * physDelta c at h1
        linarith only [h1, hu_ge149, hδ0]
      by_contra hlt
      push Not at hlt
      have h10τ : 0 < 10 * τ₁ := mul_pos (by norm_num) hτ₁0
      have hmon := uctM_strictMonoOn (Set.mem_Ioi.mpr (tau0_pos hu0)) (Set.mem_Ioi.mpr h10τ) hlt
      have heq : uctM (tau0 (x - s)) = x - s := ceEll_tau0 hu0
      linarith only [hmon, heq, hm10]
    have hv0 : vTotal .ce K4 c (fctWarpAlphaK .ce h (-1) c) τ₁ (tau0 (x - s)) = 0 :=
      (hvbd hc0 hτ₁0 hτ₁_v hτ₁4 hα_le).2.2 _ htau_ge10
    have hgap : (1 / 6 : ℝ) * min (x - s) 1 ≤ 1 - uctIoscCE (x - s) / uctIfl (x - s) :=
      uct_strip_split_ratios.2 (x - s) hu0
    have hmin_ge : min (150 * a₀ * c ^ (-(1 / 2 : ℝ))) 1 / 2 ≤ min (x - s) 1 := by
      apply le_min
      · calc min (150 * a₀ * c ^ (-(1 / 2 : ℝ))) 1 / 2 ≤ (150 * a₀ * c ^ (-(1 / 2 : ℝ))) / 2 :=
              div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
          _ ≤ 149 * δ := by linarith only [hδ_lo, hδ0]
          _ ≤ x - s := hu_ge149
      · exact (div_le_self zero_le_one (by norm_num)).trans' (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    -- `‖L1 * vacPhi (c^{-1/12}) (x - s)‖ / (x - s) ≤ (1/100) * min (x - s) 1`
    have hpk_small : ‖(L1 : ℂ) * vacPhi (c ^ (-(1 / 12 : ℝ))) (x - s)‖ / (x - s) ≤
        (1 / 100 : ℝ) * min (x - s) 1 := by
      have ha0' : 0 < c ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hc0 _
      have hphi := hCpk ha0' (by simp : (0 : ℝ) ≤ (((tau0 (x - s) : ℝ) : ℂ) * Complex.I).re)
      have hnorm_t : ‖((tau0 (x - s) : ℝ) : ℂ) * Complex.I‖ = tau0 (x - s) := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (tau0_pos hu0).le]
      rw [hnorm_t] at hphi
      have hL1_c : |L1| ≤ CL1 * c ^ (-(2 / 3 : ℝ)) := by
        rw [hL1_def]; unfold physL1; rw [physL1_fctWarpT1K .ce h hc0]
        exact hL1_bd (-1) c rfl hcL1_1'
      have hpk_c16 : c ^ (-(1 / 6 : ℝ)) ≤ 1 / (100 * (CL1 * Cpk * 3 ^ 8 + CL1 * Cpk + 1)) := hcpk c hcpk'
      have hpk_100 : c ^ (-(1 / 6 : ℝ)) ≤ 1 / 100 := by
        refine hpk_c16.trans ?_
        have hsum_nn : 0 ≤ CL1 * Cpk * 3 ^ 8 + CL1 * Cpk := by
          have hmul : 0 ≤ CL1 * Cpk := mul_nonneg hCL1_0 hCpk0
          linarith only [hmul]
        rw [div_le_div_iff₀ (by linarith only [hsum_nn]) (by norm_num)]
        linarith only [hsum_nn]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rcases le_or_gt (x - s) (c ^ (-(1 / 6 : ℝ))) with hu_sm | hu_lg
      · have hu_100 : x - s ≤ 1 / 100 := hu_sm.trans hpk_100
        have hmin_eq : min (x - s) 1 = x - s := min_eq_left (by linarith)
        rw [hmin_eq]
        have htau3 : tau0 (x - s) ≤ 3 * Real.sqrt (x - s) := tau0_le_three_sqrt hu0 hu_100
        have hpow8 : (tau0 (x - s) / c ^ (-(1 / 12 : ℝ))) ^ 8 ≤ 3 ^ 8 * (x - s) ^ 4 * c ^ (2 / 3 : ℝ) := by
          have ha8 : (c ^ (-(1 / 12 : ℝ))) ^ 8 = c ^ (-(2 / 3 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; norm_num
          have hsq8 : (Real.sqrt (x - s)) ^ 8 = (x - s) ^ 4 := by
            calc (Real.sqrt (x - s)) ^ 8 = ((Real.sqrt (x - s)) ^ 2) ^ 4 := by ring
              _ = (x - s) ^ 4 := by rw [Real.sq_sqrt hu0.le]
          rw [div_pow, ha8, Real.rpow_neg hc0.le, div_inv_eq_mul]
          calc tau0 (x - s) ^ 8 * c ^ (2 / 3 : ℝ)
              ≤ (3 * Real.sqrt (x - s)) ^ 8 * c ^ (2 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tau0_pos hu0).le htau3 8) (by positivity)
            _ = 3 ^ 8 * (x - s) ^ 4 * c ^ (2 / 3 : ℝ) := by rw [mul_pow, hsq8]
        have hinv : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hc0]; simp
        have hph1 : ‖vacPhi (c ^ (-(1 / 12 : ℝ))) (x - s)‖ ≤ Cpk * (3 ^ 8 * (x - s) ^ 4 * c ^ (2 / 3 : ℝ)) :=
          (hphi.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hCpk0)).trans
            (mul_le_mul_of_nonneg_left hpow8 hCpk0)
        have h1 : |L1| * ‖vacPhi (c ^ (-(1 / 12 : ℝ))) (x - s)‖ / (x - s) ≤
            CL1 * Cpk * 3 ^ 8 * (x - s) ^ 3 := by
          calc |L1| * ‖vacPhi (c ^ (-(1 / 12 : ℝ))) (x - s)‖ / (x - s)
              ≤ (CL1 * c ^ (-(2 / 3 : ℝ))) * (Cpk * (3 ^ 8 * (x - s) ^ 4 * c ^ (2 / 3 : ℝ))) / (x - s) := by gcongr
            _ = CL1 * Cpk * 3 ^ 8 * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) * ((x - s) ^ 4 / (x - s)) := by ring
            _ = CL1 * Cpk * 3 ^ 8 * (x - s) ^ 3 := by
                rw [hinv, mul_one, show (x - s) ^ 4 / (x - s) = (x - s) ^ 3 by field_simp [hu0.ne']]
        have hu2 : (x - s) ^ 2 ≤ c ^ (-(1 / 6 : ℝ)) := by
          calc (x - s) ^ 2 ≤ (c ^ (-(1 / 6 : ℝ))) ^ 2 := pow_le_pow_left₀ hu0.le hu_sm 2
            _ = c ^ (-(1 / 3 : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; norm_num
            _ ≤ c ^ (-(1 / 6 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
        have hcoef : CL1 * Cpk * 3 ^ 8 * c ^ (-(1 / 6 : ℝ)) ≤ 1 / 100 := by
          have hmul_nn : 0 ≤ CL1 * Cpk := mul_nonneg hCL1_0 hCpk0
          calc CL1 * Cpk * 3 ^ 8 * c ^ (-(1 / 6 : ℝ))
              ≤ CL1 * Cpk * 3 ^ 8 * (1 / (100 * (CL1 * Cpk * 3 ^ 8 + CL1 * Cpk + 1))) :=
                mul_le_mul_of_nonneg_left hpk_c16 (by linarith only [hmul_nn])
            _ ≤ 1 / 100 := by
                rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith only [hmul_nn]) (by norm_num)]
                linarith only [hmul_nn]
        calc |L1| * ‖vacPhi (c ^ (-(1 / 12 : ℝ))) (x - s)‖ / (x - s)
            ≤ (CL1 * Cpk * 3 ^ 8 * (x - s) ^ 2) * (x - s) := by
              have hcube : (x - s) ^ 3 = (x - s) ^ 2 * (x - s) := by ring
              linarith only [h1, hcube]
          _ ≤ (CL1 * Cpk * 3 ^ 8 * c ^ (-(1 / 6 : ℝ))) * (x - s) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 (mul_nonneg (mul_nonneg hCL1_0 hCpk0) (by norm_num))) hu0.le
          _ ≤ (1 / 100) * (x - s) := mul_le_mul_of_nonneg_right hcoef hu0.le
      · have hph1 : ‖vacPhi (c ^ (-(1 / 12 : ℝ))) (x - s)‖ ≤ Cpk := by
          unfold vacPhi FctPhiKill.phiKill
          simpa using hphi.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCpk0)
        have hcoef : CL1 * Cpk * c ^ (-(1 / 6 : ℝ)) ≤ 1 / 100 := by
          have hmul_nn : 0 ≤ CL1 * Cpk := mul_nonneg hCL1_0 hCpk0
          calc CL1 * Cpk * c ^ (-(1 / 6 : ℝ))
              ≤ CL1 * Cpk * (1 / (100 * (CL1 * Cpk * 3 ^ 8 + CL1 * Cpk + 1))) :=
                mul_le_mul_of_nonneg_left hpk_c16 hmul_nn
            _ ≤ 1 / 100 := by
                rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith only [hmul_nn]) (by norm_num)]
                linarith only [hmul_nn]
        rcases le_or_gt (x - s) 1 with hu1 | hu1
        · rw [min_eq_left hu1]
          have hpow : c ^ (-(2 / 3 : ℝ)) / (x - s) ≤ c ^ (-(1 / 6 : ℝ)) * (x - s) := by
            rw [div_le_iff₀ hu0]
            have hsq : c ^ (-(1 / 3 : ℝ)) ≤ (x - s) ^ 2 := by
              calc c ^ (-(1 / 3 : ℝ)) = (c ^ (-(1 / 6 : ℝ))) ^ 2 := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; norm_num
                _ ≤ (x - s) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hc0.le _) hu_lg.le 2
            have hc_le : c ^ (-(2 / 3 : ℝ)) ≤ c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := by
              rw [← Real.rpow_add hc0]; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
            calc c ^ (-(2 / 3 : ℝ)) ≤ c ^ (-(1 / 6 : ℝ)) * c ^ (-(1 / 3 : ℝ)) := hc_le
              _ ≤ c ^ (-(1 / 6 : ℝ)) * (x - s) ^ 2 := by gcongr
              _ = c ^ (-(1 / 6 : ℝ)) * (x - s) * (x - s) := by ring
          calc |L1| * ‖vacPhi (c ^ (-(1 / 12 : ℝ))) (x - s)‖ / (x - s)
              ≤ (CL1 * c ^ (-(2 / 3 : ℝ))) * Cpk / (x - s) := by gcongr
            _ = CL1 * Cpk * (c ^ (-(2 / 3 : ℝ)) / (x - s)) := by ring
            _ ≤ CL1 * Cpk * (c ^ (-(1 / 6 : ℝ)) * (x - s)) := by gcongr
            _ = (CL1 * Cpk * c ^ (-(1 / 6 : ℝ))) * (x - s) := by ring
            _ ≤ (1 / 100) * (x - s) := by gcongr
        · rw [min_eq_right hu1.le]
          have hpow : c ^ (-(2 / 3 : ℝ)) / (x - s) ≤ c ^ (-(1 / 6 : ℝ)) := by
            calc c ^ (-(2 / 3 : ℝ)) / (x - s) ≤ c ^ (-(2 / 3 : ℝ)) / 1 :=
                  div_le_div_of_nonneg_left (Real.rpow_nonneg hc0.le _) zero_lt_one hu1.le
              _ = c ^ (-(2 / 3 : ℝ)) := div_one _
              _ ≤ c ^ (-(1 / 6 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
          calc |L1| * ‖vacPhi (c ^ (-(1 / 12 : ℝ))) (x - s)‖ / (x - s)
              ≤ (CL1 * c ^ (-(2 / 3 : ℝ))) * Cpk / (x - s) := by gcongr
            _ = CL1 * Cpk * (c ^ (-(2 / 3 : ℝ)) / (x - s)) := by ring
            _ ≤ CL1 * Cpk * c ^ (-(1 / 6 : ℝ)) := by gcongr
            _ ≤ (1 / 100) * 1 := by linarith
    -- Bound `physEta c K1 x ≤ (1/50) * min (x - s) 1`
    have hη_small : physEta c K1 x ≤ (1 / 50 : ℝ) * min (x - s) 1 := by
      unfold physEta
      have h150a0 : 0 < 150 * a₀ := by linarith only [ha₀]
      have hcm12_pos : 0 < c ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hc0 _
      have hx_lo : 150 * a₀ * c ^ (-(1 / 2 : ℝ)) ≤ x := by linarith only [hδ_lo, hx]
      have hx2 : c⁻¹ ^ 2 * x ^ (-2 : ℝ) ≤ (1 / (150 * a₀) ^ 2) * c⁻¹ := by
        have h1 : x ^ (-2 : ℝ) ≤ (150 * a₀ * c ^ (-(1 / 2 : ℝ))) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos h150a0 hcm12_pos) hx_lo (by norm_num)
        rw [Real.mul_rpow h150a0.le hcm12_pos.le, ← Real.rpow_mul hc0.le,
          show -(1 / 2 : ℝ) * -2 = 1 by norm_num, Real.rpow_one,
          show (150 * a₀) ^ (-2 : ℝ) = 1 / (150 * a₀) ^ 2 by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h150a0.le, Real.rpow_natCast, one_div]] at h1
        calc c⁻¹ ^ 2 * x ^ (-2 : ℝ) ≤ c⁻¹ ^ 2 * (1 / (150 * a₀) ^ 2 * c) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg c⁻¹)
          _ = (1 / (150 * a₀) ^ 2) * c⁻¹ := by field_simp [hc0.ne']
      have hc1_split : c⁻¹ = c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hc0, ← Real.rpow_neg_one]; norm_num
      have hmin_le : min (150 * a₀) 1 * c ^ (-(1 / 2 : ℝ)) ≤ min (150 * a₀ * c ^ (-(1 / 2 : ℝ))) 1 := by
        apply le_min
        · exact mul_le_mul_of_nonneg_right (min_le_left _ _) hcm12_pos.le
        · calc min (150 * a₀) 1 * c ^ (-(1 / 2 : ℝ)) ≤ 1 * 1 :=
                mul_le_mul (min_le_right _ _) (Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num))
                  hcm12_pos.le zero_le_one
            _ = 1 := one_mul 1
      have h1 : K1 * (1 / (150 * a₀) ^ 2 + 1) * c ^ (-(1 / 2 : ℝ)) ≤ (1 / 100) * min (150 * a₀) 1 := by
        have hnn1 : 0 ≤ K1 * (1 / (150 * a₀) ^ 2 + 1) :=
          mul_nonneg hK1 (add_nonneg (div_nonneg zero_le_one (sq_nonneg _)) zero_le_one)
        have hnn2 : 0 ≤ min (150 * a₀) 1 := le_min h150a0.le zero_le_one
        calc K1 * (1 / (150 * a₀) ^ 2 + 1) * c ^ (-(1 / 2 : ℝ))
            ≤ K1 * (1 / (150 * a₀) ^ 2 + 1) * ((1 / 100) * min (150 * a₀) 1 / (K1 * (1 / (150 * a₀) ^ 2 + 1) + 1)) :=
              mul_le_mul_of_nonneg_left (hcη c hcη') hnn1
          _ ≤ (1 / 100) * min (150 * a₀) 1 := by
              rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hnn1])]
              nlinarith only [hnn1, hnn2]
      calc K1 * (c⁻¹ ^ 2 * x ^ (-2 : ℝ) + c⁻¹)
          ≤ K1 * ((1 / (150 * a₀) ^ 2) * c⁻¹ + c⁻¹) := mul_le_mul_of_nonneg_left (add_le_add hx2 le_rfl) hK1
        _ = (K1 * (1 / (150 * a₀) ^ 2 + 1) * c ^ (-(1 / 2 : ℝ))) * c ^ (-(1 / 2 : ℝ)) := by rw [hc1_split]; ring
        _ ≤ ((1 / 100) * min (150 * a₀) 1) * c ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 hcm12_pos.le
        _ = (1 / 100) * (min (150 * a₀) 1 * c ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ (1 / 100) * min (150 * a₀ * c ^ (-(1 / 2 : ℝ))) 1 := by linarith only [hmin_le]
        _ ≤ (1 / 50) * min (x - s) 1 := by linarith only [hmin_ge]
    -- Ratio bound `O / F ≤ (1 - (1/6) m) * (1 + (1/50) m) * (1 + (1/100) m) ≤ 1 - (1/10) m`
    set m : ℝ := min (x - s) 1 with hm_def
    have hm0 : 0 < m := lt_min hu0 zero_lt_one
    have hm1 : m ≤ 1 := min_le_right _ _
    have hΔ_m : stripDeltaCurv c (FctMoment.fctThetaD (v0 .ce K4 τ₁)) (tau0 (x - s)) ≤ (1 / 50 : ℝ) * m := by
      have h1 := (abs_le.mp (hΔ_small (tau0 (x - s)) (tau0_pos hu0))).2
      linarith only [h1, hmin_ge]
    have hnorm_le : ‖((x - s : ℝ) : ℂ) - (L1 : ℂ) * vacPhi (c ^ (-(1 / 12 : ℝ))) (x - s)‖ ≤
        (x - s) * (1 + (1 / 100 : ℝ) * m) := by
      have htri : ‖((x - s : ℝ) : ℂ) - (L1 : ℂ) * vacPhi (c ^ (-(1 / 12 : ℝ))) (x - s)‖ ≤
          (x - s) + ‖(L1 : ℂ) * vacPhi (c ^ (-(1 / 12 : ℝ))) (x - s)‖ := by
        have h := norm_sub_le ((x - s : ℝ) : ℂ) ((L1 : ℂ) * vacPhi (c ^ (-(1 / 12 : ℝ))) (x - s))
        rwa [Complex.norm_real, Real.norm_of_nonneg hu0.le] at h
      have hmul := (div_le_iff₀ hu0).mp hpk_small
      linarith only [htri, hmul]
    have hIfl_pos : 0 < uctIfl (x - s) := by unfold uctIfl; exact mul_pos uctAlphaFl_pos (Real.rpow_pos_of_pos hu0 _)
    have hO_le : physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x ≤
        (1 - (1 / 10 : ℝ) * m) * physF s L1 x := by
      unfold physOscDatum physOsc vacP stripIoscD physF
      rw [hv0, Real.exp_zero, one_mul]
      change uctIoscCE (x - s) * (1 + stripDeltaCurv c (FctMoment.fctThetaD (v0 .ce K4 τ₁)) (tau0 (x - s))) *
          ‖((x - s : ℝ) : ℂ) - (L1 : ℂ) * vacPhi (c ^ (-(1 / 12 : ℝ))) (x - s)‖ / (x - L1) ≤
        (1 - (1 / 10 : ℝ) * m) * ((x - s) / (x - L1) * uctIfl (x - s))
      have hosc_le : uctIoscCE (x - s) ≤ (1 - (1 / 6 : ℝ) * m) * uctIfl (x - s) := by
        have h1 : uctIoscCE (x - s) / uctIfl (x - s) ≤ 1 - (1 / 6 : ℝ) * m := by linarith only [hgap]
        exact (div_le_iff₀ hIfl_pos).mp h1
      have h1Δ_nn : 0 ≤ 1 + stripDeltaCurv c (FctMoment.fctThetaD (v0 .ce K4 τ₁)) (tau0 (x - s)) := by
        have h1 := (abs_le.mp (hΔ_small (tau0 (x - s)) (tau0_pos hu0))).1
        linarith only [h1, min_le_right (150 * a₀ * c ^ (-(1 / 2 : ℝ))) 1]
      have hprod_le : (1 - (1 / 6 : ℝ) * m) * (1 + (1 / 50 : ℝ) * m) * (1 + (1 / 100 : ℝ) * m) ≤
          1 - (1 / 10 : ℝ) * m := by nlinarith only [hm0, hm1, sq_nonneg m]
      have hnum : uctIoscCE (x - s) * (1 + stripDeltaCurv c (FctMoment.fctThetaD (v0 .ce K4 τ₁)) (tau0 (x - s))) *
            ‖((x - s : ℝ) : ℂ) - (L1 : ℂ) * vacPhi (c ^ (-(1 / 12 : ℝ))) (x - s)‖ ≤
          ((1 - (1 / 6 : ℝ) * m) * uctIfl (x - s)) * (1 + (1 / 50 : ℝ) * m) * ((x - s) * (1 + (1 / 100 : ℝ) * m)) := by
        have h16_nn : 0 ≤ (1 - (1 / 6 : ℝ) * m) * uctIfl (x - s) := mul_nonneg (by linarith only [hm1]) hIfl_pos.le
        have h50_nn : 0 ≤ 1 + (1 / 50 : ℝ) * m := by linarith only [hm0]
        exact mul_le_mul (mul_le_mul hosc_le (by linarith only [hΔ_m]) h1Δ_nn h16_nn) hnorm_le (norm_nonneg _)
          (mul_nonneg h16_nn h50_nn)
      rw [div_le_iff₀ hxL0]
      have erhs : (1 - (1 / 10 : ℝ) * m) * ((x - s) / (x - L1) * uctIfl (x - s)) * (x - L1) =
          (1 - (1 / 10 : ℝ) * m) * ((x - s) * uctIfl (x - s)) := by field_simp [hxL0.ne']
      rw [erhs]
      calc uctIoscCE (x - s) * (1 + stripDeltaCurv c (FctMoment.fctThetaD (v0 .ce K4 τ₁)) (tau0 (x - s))) *
            ‖((x - s : ℝ) : ℂ) - (L1 : ℂ) * vacPhi (c ^ (-(1 / 12 : ℝ))) (x - s)‖
          ≤ ((1 - (1 / 6 : ℝ) * m) * (1 + (1 / 50 : ℝ) * m) * (1 + (1 / 100 : ℝ) * m)) * ((x - s) * uctIfl (x - s)) := by
            linarith only [hnum]
        _ ≤ (1 - (1 / 10 : ℝ) * m) * ((x - s) * uctIfl (x - s)) :=
            mul_le_mul_of_nonneg_right hprod_le (mul_nonneg hu0.le hIfl_pos.le)
    have hη0 : 0 ≤ physEta c K1 x := by
      unfold physEta
      exact mul_nonneg hK1 (add_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx0.le _)) (inv_nonneg.mpr hc0.le))
    have hcomb : (1 + physEta c K1 x) * (1 - (1 / 10 : ℝ) * m) - (1 - physEta c K1 x) ≤ -(1 / 20 : ℝ) * m := by
      nlinarith only [hη_small, hη0, hm0, hm1]
    calc (1 + physEta c K1 x) * physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x -
          (1 - physEta c K1 x) * physF s L1 x
        ≤ (1 + physEta c K1 x) * ((1 - (1 / 10 : ℝ) * m) * physF s L1 x) - (1 - physEta c K1 x) * physF s L1 x :=
          sub_le_sub_right (mul_le_mul_of_nonneg_left hO_le (by linarith only [hη0])) _
      _ = ((1 + physEta c K1 x) * (1 - (1 / 10 : ℝ) * m) - (1 - physEta c K1 x)) * physF s L1 x := by ring
      _ ≤ (-(1 / 20 : ℝ) * m) * physF s L1 x := mul_le_mul_of_nonneg_right hcomb hF_pos.le
      _ = -((1 / 20 : ℝ) * m) * physF s L1 x := by ring
  exact ⟨h150δ, hs_small, hL1_small, hΔ_small, hγ_bounds, hOF_gap⟩

/-- **Pointwise splitting properties of `B_{-h} = cePhysBump χ h c K1`** (`fct:ce-preedge` Steps 1 & 2):
for `c ≥ c₀(χ, K₄, h, K₁)` and `B := cePhysBump χ h c K1`:
1. `B` is continuous, integrable on `ℝ`, and supported on `[3/2 δ_L, ∞)`.
2. `preEdgeNegPart B x ≤ 4 * uctAlphaFl * x^{-3/2}` for all `x ≥ 3/2 δ_L` (strictly absolute constant!).
3. `B x ≤ 0` (hence `preEdgePosPart B x = 0`) for all `x ≥ 150 * physDelta c`.
4. `preEdgePosPart B x ≤ C_pos * c^{-1/2} * x^{-3/2}` for all `x ∈ [3/2 δ_L, 150 δ_L]`.
5. `(1 / 200) * uctIfl 2 ≤ preEdgeNegPart B x` for all `x ∈ [1/2, 2]` (strictly absolute lower bound!). -/
theorem cePhysBump_pos_neg_bounds {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) {K1 : ℝ} (hK1 : 0 ≤ K1) :
    ∃ C_pos a₀ a₁ c₀ : ℝ, 0 ≤ C_pos ∧ 0 < a₀ ∧ 0 < a₁ ∧ 64 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      let δ := physDelta c
      let B := cePhysBump χ h c K1
      a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ ∧ δ ≤ a₁ * c ^ (-(1 / 2 : ℝ)) ∧ 0 < δ ∧ 150 * δ ≤ 1 / 4 ∧
      Continuous B ∧ Integrable B ∧
      (∀ x : ℝ, x < 3 / 2 * δ → B x = 0) ∧
      (∀ x : ℝ, 3 / 2 * δ ≤ x → preEdgeNegPart B x ≤ 4 * uctAlphaFl * x ^ (-(3 / 2 : ℝ))) ∧
      (∀ x : ℝ, 150 * δ ≤ x → B x ≤ 0) ∧
      (∀ x : ℝ, 3 / 2 * δ ≤ x → x ≤ 150 * δ → preEdgePosPart B x ≤ C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ))) ∧
      (∀ x : ℝ, 1 / 2 ≤ x → x ≤ 2 → (1 / 640 : ℝ) * uctIfl 2 ≤ preEdgeNegPart B x) := by
  have hwz := fctWarpZeroK_of_solve .ce h
  have hnf := fctNinvK_half_two .ce (fctDescent_uncondK .ce hK4 h)
  obtain ⟨cd, a₀, a₁, M1, M2_0, M3_0, M4, M_B0, M_BK, K1_k, K2_k, K3_k, K4_k, K_B,
    hcd2, ha₀, ha₁, hM1, hM2, hM3, hM4, hMB0, hMBK, hK_nn, hdec⟩ :=
    physBump_decompK .ce hχ hK4 (fctNinvK .ce h) hwz hnf
  obtain ⟨c_of, hc_of_ge, hof⟩ := cePhysBump_OF_setup hχ hK4 h hK1 ha₀ ha₁
    (fun {c} hc => by
      have hd := (hdec K1 (-1) c hK1 rfl hc).1
      exact ⟨hd.1, hd.2.1, hd.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.1⟩)
  set C_pos : ℝ := 2 * (K1_k 0 * M1 * (150 * a₁) + K2_k 0 * M2_0 * K1 * (3 / 2 * a₀) ^ (-2 : ℝ) +
    K3_k 0 * M3_0 * K1 + K4_k 0 * M4 * (150 * a₁) ^ 2) with hCpos_def
  have hCpos0 : 0 ≤ C_pos := by
    have ⟨h1, h2, h3, h4, _⟩ := hK_nn 0
    rw [hCpos_def]; positivity
  refine ⟨C_pos, a₀, a₁, c_of, hCpos0, ha₀, ha₁, (le_max_right _ _).trans hc_of_ge, fun {c} hc => ?_⟩
  have hcd' : cd ≤ c := ((le_max_left _ _).trans hc_of_ge).trans hc
  have hc64 : 64 ≤ c := ((le_max_right _ _).trans hc_of_ge).trans hc
  have hc0 : 0 < c := by linarith only [hc64]
  have hc1 : 1 ≤ c := by linarith only [hc64]
  obtain ⟨⟨hδ_lo, hδ_hi, _, hδ0, hδ1, hδ32, _, hn_lo, hn_hi, hs_half, hL1_half⟩,
    hBeq, hp1, hp2, hp3, hp4, hp4_nn, hp4_zero, hprof⟩ := hdec K1 (-1) c hK1 rfl hcd'
  obtain ⟨h150δ, hs_small, hL1_small, hΔ_small, hγ_bounds, hOF_gap⟩ := hof hc
  set δ := physDelta c with hδ_def
  set s := physShift (-1) c with hs_def
  set L1 := physL1 (fctWarpT1K .ce h) (-1) c with hL1_def
  set n := fctNinvK .ce h (-1) c with hn_def
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁_def
  -- Continuity and integrability
  have hcont : Continuous (cePhysBump χ h c K1) := hprof.smooth.continuous
  have hint : Integrable (cePhysBump χ h c K1) := by
    have h := hprof.integrable_iteratedDeriv hδ32 (by norm_num : (1 : ℝ) < 3 / 2) 0
    rwa [iteratedDeriv_zero] at h
  refine ⟨hδ_lo, hδ_hi, hδ0, h150δ, hcont, hint, hprof.support, ?_, ?_, ?_, ?_⟩
  -- (2) `preEdgeNegPart B x ≤ 4 * uctAlphaFl * x^{-3/2}` for `x ≥ 3/2 δ`
  · intro x hx
    unfold preEdgeNegPart
    have hx0 : 0 < x := lt_of_lt_of_le (by linarith only [hδ0]) hx
    refine max_le ?_ (mul_nonneg (mul_nonneg (by norm_num) uctAlphaFl_pos.le) (Real.rpow_nonneg hx0.le _))
    have hs_x : |s| ≤ (1 / 20 : ℝ) * x := hs_small.trans (by linarith only [hx])
    have hL1_x : |L1| ≤ (1 / 20 : ℝ) * x := hL1_small.trans (by linarith only [hx])
    have hxs_lo : (19 / 20 : ℝ) * x ≤ x - s := by linarith only [(abs_le.mp hs_x).2]
    have hxs_hi : x - s ≤ (21 / 20 : ℝ) * x := by linarith only [(abs_le.mp hs_x).1]
    have hxL_lo : (19 / 20 : ℝ) * x ≤ x - L1 := by linarith only [(abs_le.mp hL1_x).2]
    have hxs0 : 0 < x - s := by linarith only [hxs_lo, hx0]
    have hxL0 : 0 < x - L1 := by linarith only [hxL_lo, hx0]
    have hO_nn : 0 ≤ physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x := by
      unfold physOscDatum physOsc vacP stripIoscD
      have htau0 : 0 < tau0 (x - s) := tau0_pos hxs0
      have hΔ1 : |stripDeltaCurv c (FctMoment.fctThetaD (v0 .ce K4 τ₁)) (tau0 (x - s))| ≤ 1 / 2 :=
        (hΔ_small _ htau0).trans (by linarith only [min_le_right (150 * a₀ * c ^ (-(1 / 2 : ℝ))) 1])
      have h1Δ : 0 ≤ 1 + stripDeltaCurv c (FctMoment.fctThetaD (v0 .ce K4 τ₁)) (tau0 (x - s)) := by
        linarith only [(abs_le.mp hΔ1).1]
      have hosc_nn : 0 ≤ stripIosc .ce (x - s) := by
        change 0 ≤ uctIoscCE (x - s)
        unfold uctIoscCE
        exact div_nonneg (mul_nonneg uctAlphaOsc_pos.le (norm_nonneg _)) (uctMderiv_pos htau0).le
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hosc_nn) h1Δ) (norm_nonneg _)) hxL0.le
    have hF_nn : 0 ≤ physF s L1 x := by
      unfold physF uctIfl
      exact mul_nonneg (div_nonneg hxs0.le hxL0.le) (mul_nonneg uctAlphaFl_pos.le (Real.rpow_nonneg hxs0.le _))
    have hF_le : n * physF s L1 x ≤ 4 * uctAlphaFl * x ^ (-(3 / 2 : ℝ)) := by
      unfold physF uctIfl
      have hrat : (x - s) / (x - L1) ≤ 21 / 19 := by rw [div_le_iff₀ hxL0]; linarith only [hxs_hi, hxL_lo]
      have hpow : (x - s) ^ (-(3 / 2 : ℝ)) ≤ (20 / 19 : ℝ) ^ (3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by
        have h1 : (x - s) ^ (-(3 / 2 : ℝ)) ≤ ((19 / 20 : ℝ) * x) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hx0) hxs_lo (by norm_num)
        rw [Real.mul_rpow (by norm_num) hx0.le,
          show (19 / 20 : ℝ) ^ (-(3 / 2 : ℝ)) = (20 / 19 : ℝ) ^ (3 / 2 : ℝ) by
            rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num] at h1
        exact h1
      have h2019 : (20 / 19 : ℝ) ^ (3 / 2 : ℝ) ≤ (20 / 19 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h2019' : (20 / 19 : ℝ) ^ (3 / 2 : ℝ) ≤ 400 / 361 := by
        have : (20 / 19 : ℝ) ^ (2 : ℝ) = 400 / 361 := by norm_num
        linarith only [h2019, this]
      have hαfl : 0 < uctAlphaFl := uctAlphaFl_pos
      have hx32 : 0 ≤ x ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hx0.le _
      have hpow' : (x - s) ^ (-(3 / 2 : ℝ)) ≤ (400 / 361) * x ^ (-(3 / 2 : ℝ)) :=
        hpow.trans (mul_le_mul_of_nonneg_right h2019' hx32)
      have hn_nn : 0 ≤ n := by linarith only [hn_lo]
      have hinner_le : (x - s) / (x - L1) * (uctAlphaFl * (x - s) ^ (-(3 / 2 : ℝ))) ≤
          (21 / 19) * (uctAlphaFl * ((400 / 361) * x ^ (-(3 / 2 : ℝ)))) :=
        mul_le_mul hrat (mul_le_mul_of_nonneg_left hpow' hαfl.le)
          (mul_nonneg hαfl.le (Real.rpow_nonneg hxs0.le _)) (by norm_num)
      calc n * ((x - s) / (x - L1) * (uctAlphaFl * (x - s) ^ (-(3 / 2 : ℝ))))
          ≤ 2 * ((21 / 19) * (uctAlphaFl * ((400 / 361) * x ^ (-(3 / 2 : ℝ))))) :=
            mul_le_mul hn_hi hinner_le (mul_nonneg (div_nonneg hxs0.le hxL0.le)
              (mul_nonneg hαfl.le (Real.rpow_nonneg hxs0.le _))) (by norm_num)
        _ = (2 * (21 / 19) * (400 / 361)) * (uctAlphaFl * x ^ (-(3 / 2 : ℝ))) := by ring
        _ ≤ 4 * (uctAlphaFl * x ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hαfl.le hx32)
        _ = 4 * uctAlphaFl * x ^ (-(3 / 2 : ℝ)) := by ring
    have hB_ge : -(n * physF s L1 x) ≤ cePhysBump χ h c K1 x := by
      unfold cePhysBump physBump
      have hχ0 : 0 ≤ χ (x / (3 * δ)) := (hχ.mem _).1
      have hχ1 : χ (x / (3 * δ)) ≤ 1 := (hχ.mem _).2
      obtain ⟨hγ0, hγ1⟩ := hγ_bounds x hx
      have hη0 : 0 ≤ physEta c K1 x := by
        unfold physEta
        exact mul_nonneg hK1 (add_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx0.le _)) (inv_nonneg.mpr hc0.le))
      have hp4' : 0 ≤ 2 * K4 * (χ (x / (3 * δ)) * ((1 - χ (x / (6 * δ))) * (tau0 x ^ 4 * uctIfl x))) := by
        have h1χ : 0 ≤ 1 - χ (x / (6 * δ)) := by linarith only [(hχ.mem (x / (6 * δ))).2]
        have hIfl : 0 ≤ uctIfl x := by unfold uctIfl; exact mul_nonneg uctAlphaFl_pos.le (Real.rpow_nonneg hx0.le _)
        exact mul_nonneg (by linarith only [hK4])
          (mul_nonneg hχ0 (mul_nonneg h1χ (mul_nonneg (pow_nonneg (tau0_pos hx0).le 4) hIfl)))
      have hinner : -physF s L1 x ≤ (1 + physEta c K1 x) * physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x -
          (1 - physEta c K1 x) * physF s L1 x := by
        have h1 : 0 ≤ (1 + physEta c K1 x) * physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x :=
          mul_nonneg (by linarith only [hη0]) hO_nn
        have h2 : 0 ≤ physEta c K1 x * physF s L1 x := mul_nonneg hη0 hF_nn
        linarith only [h1, h2]
      have hχγ1 : χ (x / (3 * δ)) * physGamma c s x ≤ 1 := by nlinarith only [hχ0, hχ1, hγ0, hγ1]
      have hχγ0 : 0 ≤ χ (x / (3 * δ)) * physGamma c s x := mul_nonneg hχ0 (by linarith only [hγ0])
      have hterm1 : -physF s L1 x ≤ χ (x / (3 * δ)) * physGamma c s x *
          ((1 + physEta c K1 x) * physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x -
          (1 - physEta c K1 x) * physF s L1 x) := by
        calc -physF s L1 x = 1 * (-physF s L1 x) := by ring
          _ ≤ (χ (x / (3 * δ)) * physGamma c s x) * (-physF s L1 x) := by nlinarith only [hF_nn, hχγ1]
          _ ≤ _ := mul_le_mul_of_nonneg_left hinner hχγ0
      nlinarith only [hn_lo, hp4', hterm1]
    linarith only [hB_ge, hF_le]
  -- (3) `B x ≤ 0` for `x ≥ 150 δ`
  · intro x hx
    obtain ⟨hF_pos, hgap_OF⟩ := hOF_gap x hx
    have hx32 : 3 / 2 * δ ≤ x := by linarith only [hx, hδ0]
    obtain ⟨hγ0, _⟩ := hγ_bounds x hx32
    have hχ0 : 0 ≤ χ (x / (3 * δ)) := (hχ.mem _).1
    have hχ6 : χ (x / (6 * δ)) = 1 := hχ.one _ (by rw [le_div_iff₀ (by linarith only [hδ0])]; linarith only [hx, hδ0])
    have hmin_nn : 0 ≤ min (x - s) 1 := le_min (by linarith only [(abs_le.mp hs_small).2, hx, hδ0]) zero_le_one
    unfold cePhysBump physBump
    rw [hχ6, sub_self, zero_mul, mul_zero, mul_zero, mul_zero, add_zero]
    have h1 : (1 + physEta c K1 x) * physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x -
        (1 - physEta c K1 x) * physF s L1 x ≤ 0 := by nlinarith only [hgap_OF, hmin_nn, hF_pos]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [hn_lo])
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hχ0 (by linarith only [hγ0])) h1)
  -- (4) `preEdgePosPart B x ≤ C_pos * c^{-1/2} * x^{-3/2}` on `[3/2 δ, 150 δ]`
  · intro x hx_lo hx_hi
    have hx0 : 0 < x := lt_of_lt_of_le (by linarith only [hδ0]) hx_lo
    have hx1 : x ≤ 1 := by linarith only [hx_hi, h150δ]
    have hx_le_c : x ≤ 150 * a₁ * c ^ (-(1 / 2 : ℝ)) := hx_hi.trans (by linarith only [hδ_hi])
    have hx_ge_c : (3 / 2 * a₀) * c ^ (-(1 / 2 : ℝ)) ≤ x := by linarith only [hx_lo, hδ_lo]
    have hB_abs : |cePhysBump χ h c K1 x| ≤ C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by
      have hBeq_x := congrFun hBeq x
      change cePhysBump χ h c K1 x = _ at hBeq_x
      rw [hBeq_x, abs_mul, abs_of_nonneg (by linarith only [hn_lo] : 0 ≤ n)]
      have ⟨hk1, hk2, hk3, hk4, _⟩ := hK_nn 0
      have h1 := (hp1.bound 0 x hx_lo).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hk1 hM1))
      have h2 := (hp2.bound 0 x hx_lo).trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (mul_nonneg hk2 (mul_nonneg (mul_nonneg hM2 hK1) (Real.rpow_nonneg hc0.le _))))
      have h3 := (hp3.bound 0 x hx_lo).trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (mul_nonneg hk3 (mul_nonneg (mul_nonneg hM3 hK1) (inv_nonneg.mpr hc0.le))))
      have h4 := (hp4.bound 0 x hx_lo).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hk4 hM4))
      simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero] at h1 h2 h3 h4
      -- Convert each power of `x` to `c^{-1/2} * x^{-3/2}`
      have hp1_le : x ^ (-(1 / 2 : ℝ)) ≤ (150 * a₁) * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by
        have e : x ^ (-(1 / 2 : ℝ)) = x * x ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_one_add' hx0.le (by norm_num)]; congr 1; norm_num
        rw [e]; exact mul_le_mul_of_nonneg_right hx_le_c (Real.rpow_nonneg hx0.le _)
      have hp2_le : c ^ (-2 : ℝ) * x ^ (-(7 / 2 : ℝ)) ≤ (3 / 2 * a₀) ^ (-2 : ℝ) * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by
        have e : x ^ (-(7 / 2 : ℝ)) = x ^ (-2 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add hx0]; congr 1; norm_num
        have h32a0 : 0 < 3 / 2 * a₀ := by linarith only [ha₀]
        have hx2 : x ^ (-2 : ℝ) ≤ (3 / 2 * a₀) ^ (-2 : ℝ) * c := by
          have h' := Real.rpow_le_rpow_of_nonpos (mul_pos h32a0 (Real.rpow_pos_of_pos hc0 _)) hx_ge_c (by norm_num : (-2 : ℝ) ≤ 0)
          rw [Real.mul_rpow h32a0.le (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le,
            show -(1 / 2 : ℝ) * -2 = 1 by norm_num, Real.rpow_one] at h'
          exact h'
        have hc2 : c ^ (-2 : ℝ) * c ≤ c ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add_one hc0.ne']; exact Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
        rw [e, ← mul_assoc]
        calc c ^ (-2 : ℝ) * x ^ (-2 : ℝ) * x ^ (-(3 / 2 : ℝ))
            ≤ c ^ (-2 : ℝ) * ((3 / 2 * a₀) ^ (-2 : ℝ) * c) * x ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 (Real.rpow_nonneg hc0.le _)) (Real.rpow_nonneg hx0.le _)
          _ = (3 / 2 * a₀) ^ (-2 : ℝ) * (c ^ (-2 : ℝ) * c) * x ^ (-(3 / 2 : ℝ)) := by ring
          _ ≤ (3 / 2 * a₀) ^ (-2 : ℝ) * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 (Real.rpow_nonneg h32a0.le _)) (Real.rpow_nonneg hx0.le _)
      have hp3_le : c⁻¹ * x ^ (-(3 / 2 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one c]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)) (Real.rpow_nonneg hx0.le _)
      have hp4_le : x ^ (-(-(1 / 2 : ℝ))) ≤ (150 * a₁) ^ 2 * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by
        have e : x ^ (-(-(1 / 2 : ℝ))) = x ^ 2 * x ^ (-(3 / 2 : ℝ)) := by
          rw [show (-(-(1 / 2 : ℝ))) = 1 / 2 by ring, ← Real.rpow_natCast x 2, ← Real.rpow_add hx0]; congr 1; norm_num
        have hx2 : x ^ 2 ≤ (150 * a₁) ^ 2 * c ^ (-(1 / 2 : ℝ)) := by
          calc x ^ 2 ≤ (150 * a₁ * c ^ (-(1 / 2 : ℝ))) ^ 2 := pow_le_pow_left₀ hx0.le hx_le_c 2
            _ = (150 * a₁) ^ 2 * c⁻¹ := by
                rw [mul_pow, ← Real.rpow_natCast (c ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hc0.le,
                  show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
            _ ≤ (150 * a₁) ^ 2 * c ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.rpow_neg_one c]
                exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)) (sq_nonneg _)
        rw [e]; exact mul_le_mul_of_nonneg_right hx2 (Real.rpow_nonneg hx0.le _)
      have hsum_le : |χ (x / (3 * δ)) * physGamma c s x *
            (physF s L1 x * (physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x / physF s L1 x) -
              physF s L1 x) +
          χ (x / (3 * δ)) * physGamma c s x *
            (K1 * c⁻¹ ^ 2 * x ^ (-2 : ℝ) *
              (physF s L1 x * (physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x / physF s L1 x) +
                physF s L1 x)) +
          χ (x / (3 * δ)) * physGamma c s x *
            (K1 * c⁻¹ *
              (physF s L1 x * (physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x / physF s L1 x) +
                physF s L1 x)) +
          2 * K4 * (χ (x / (3 * δ)) * ((1 - χ (x / (6 * δ))) * (tau0 x ^ 4 * uctIfl x)))| ≤
          (C_pos / 2) * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by
        have htri : ∀ a b c' d : ℝ, |a + b + c' + d| ≤ |a| + |b| + |c'| + |d| := fun a b c' d => by
          calc |a + b + c' + d| ≤ |a + b + c'| + |d| := abs_add_le _ _
            _ ≤ |a + b| + |c'| + |d| := by linarith only [abs_add_le (a + b) c']
            _ ≤ |a| + |b| + |c'| + |d| := by linarith only [abs_add_le a b]
        refine (htri _ _ _ _).trans ?_
        have ha1 : K1_k 0 * M1 * x ^ (-(1 / 2 : ℝ)) ≤ K1_k 0 * M1 * (150 * a₁) * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hp1_le (mul_nonneg hk1 hM1); linarith only [this]
        have ha2 : K2_k 0 * (M2_0 * K1 * c ^ (-2 : ℝ)) * x ^ (-(7 / 2 : ℝ)) ≤
            K2_k 0 * M2_0 * K1 * (3 / 2 * a₀) ^ (-2 : ℝ) * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hp2_le (mul_nonneg (mul_nonneg hk2 hM2) hK1); linarith only [this]
        have ha3 : K3_k 0 * (M3_0 * K1 * c⁻¹) * x ^ (-(3 / 2 : ℝ)) ≤
            K3_k 0 * M3_0 * K1 * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hp3_le (mul_nonneg (mul_nonneg hk3 hM3) hK1); linarith only [this]
        have ha4 : K4_k 0 * M4 * x ^ (-(-(1 / 2 : ℝ))) ≤
            K4_k 0 * M4 * (150 * a₁) ^ 2 * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hp4_le (mul_nonneg hk4 hM4); linarith only [this]
        rw [hCpos_def]
        linarith only [h1, h2, h3, h4, ha1, ha2, ha3, ha4]
      calc n * |_| ≤ 2 * ((C_pos / 2) * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul hn_hi hsum_le (abs_nonneg _) (by norm_num)
        _ = C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by ring
    exact (preEdgePosPart_le_abs _ x).trans hB_abs
  -- (5) `(1/200) * uctIfl 2 ≤ preEdgeNegPart B x` for `x ∈ [1/2, 2]`
  · intro x hx_lo hx_hi
    have hx150 : 150 * δ ≤ x := by linarith only [hx_lo, h150δ]
    obtain ⟨hF_pos, hgap_OF⟩ := hOF_gap x hx150
    obtain ⟨hγ0, _⟩ := hγ_bounds x (by linarith only [hx150, hδ0])
    have hχ3 : χ (x / (3 * δ)) = 1 := hχ.one _ (by rw [le_div_iff₀ (by linarith only [hδ0])]; linarith only [hx150, hδ0])
    have hχ6 : χ (x / (6 * δ)) = 1 := hχ.one _ (by rw [le_div_iff₀ (by linarith only [hδ0])]; linarith only [hx150, hδ0])
    have hmin_ge : (1 / 4 : ℝ) ≤ min (x - s) 1 :=
      le_min (by linarith only [(abs_le.mp hs_small).2, hx_lo, h150δ]) (by norm_num)
    have hF_ge : (1 / 2 : ℝ) * uctIfl 2 ≤ physF s L1 x := by
      unfold physF uctIfl
      have hxs_le : x - s ≤ 2 + 1 / 4 := by linarith only [(abs_le.mp hs_small).1, hx_hi, h150δ]
      have hxs_ge : 1 / 4 ≤ x - s := by linarith only [(abs_le.mp hs_small).2, hx_lo, h150δ]
      have hxL_le : x - L1 ≤ 2 + 1 / 4 := by linarith only [(abs_le.mp hL1_small).1, hx_hi, h150δ]
      have hxL_ge : 1 / 4 ≤ x - L1 := by linarith only [(abs_le.mp hL1_small).2, hx_lo, h150δ]
      have hxs_x : (19 / 20 : ℝ) * x ≤ x - s := by linarith only [(abs_le.mp hs_small).2, hx_lo, h150δ]
      have hxL_x : x - L1 ≤ (21 / 20 : ℝ) * x := by linarith only [(abs_le.mp hL1_small).1, hx_lo, h150δ]
      have hrat : (19 / 21 : ℝ) ≤ (x - s) / (x - L1) := by
        rw [le_div_iff₀ (by linarith only [hxL_ge])]; nlinarith only [hxs_x, hxL_x]
      have hxs_le21 : x - s ≤ (21 / 20 : ℝ) * 2 := by linarith only [(abs_le.mp hs_small).1, hx_hi, h150δ]
      have hpow : (20 / 21 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (x - s) ^ (-(3 / 2 : ℝ)) := by
        have h1 : ((21 / 20 : ℝ) * 2) ^ (-(3 / 2 : ℝ)) ≤ (x - s) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith only [hxs_ge]) hxs_le21 (by norm_num)
        rw [Real.mul_rpow (by norm_num) (by norm_num),
          show (21 / 20 : ℝ) ^ (-(3 / 2 : ℝ)) = (20 / 21 : ℝ) ^ (3 / 2 : ℝ) by
            rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num] at h1
        exact h1
      have h2021 : (400 / 441 : ℝ) ≤ (20 / 21 : ℝ) ^ (3 / 2 : ℝ) := by
        have h1 : (20 / 21 : ℝ) ^ (2 : ℝ) ≤ (20 / 21 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        have h2 : (20 / 21 : ℝ) ^ (2 : ℝ) = 400 / 441 := by norm_num
        linarith only [h1, h2]
      have hαfl : 0 < uctAlphaFl := uctAlphaFl_pos
      have h232 : 0 ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
      have hstep1 : (1 / 2 : ℝ) * (uctAlphaFl * 2 ^ (-(3 / 2 : ℝ))) ≤
          (19 / 21) * (uctAlphaFl * ((400 / 441) * 2 ^ (-(3 / 2 : ℝ)))) := by
        have hnum : (1 / 2 : ℝ) ≤ (19 / 21) * (400 / 441) := by norm_num
        have hnn : 0 ≤ uctAlphaFl * 2 ^ (-(3 / 2 : ℝ)) := mul_nonneg hαfl.le h232
        nlinarith only [hnum, hnn]
      have hstep2 : (19 / 21) * (uctAlphaFl * ((400 / 441) * 2 ^ (-(3 / 2 : ℝ)))) ≤
          ((x - s) / (x - L1)) * (uctAlphaFl * ((20 / 21 : ℝ) ^ (3 / 2 : ℝ) * 2 ^ (-(3 / 2 : ℝ)))) :=
        mul_le_mul hrat
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2021 h232) hαfl.le)
          (mul_nonneg hαfl.le (mul_nonneg (by norm_num) h232)) (div_nonneg (by linarith only [hxs_ge]) (by linarith only [hxL_ge]))
      have hstep3 : ((x - s) / (x - L1)) * (uctAlphaFl * ((20 / 21 : ℝ) ^ (3 / 2 : ℝ) * 2 ^ (-(3 / 2 : ℝ)))) ≤
          ((x - s) / (x - L1)) * (uctAlphaFl * (x - s) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hαfl.le)
          (div_nonneg (by linarith only [hxs_ge]) (by linarith only [hxL_ge]))
      exact hstep1.trans (hstep2.trans hstep3)
    have hB_le : cePhysBump χ h c K1 x ≤ -((1 / 640 : ℝ) * uctIfl 2) := by
      unfold cePhysBump physBump
      rw [hχ3, hχ6, sub_self, zero_mul, mul_zero, mul_zero, mul_zero, add_zero, one_mul]
      have hinner : (1 + physEta c K1 x) * physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x -
          (1 - physEta c K1 x) * physF s L1 x ≤ -((1 / 80 : ℝ) * physF s L1 x) := by
        nlinarith only [hgap_OF, hmin_ge, hF_pos]
      have hγ_inner : physGamma c s x * ((1 + physEta c K1 x) * physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x -
          (1 - physEta c K1 x) * physF s L1 x) ≤ -((1 / 160 : ℝ) * physF s L1 x) := by
        nlinarith only [hγ0, hinner, hF_pos]
      have hn_inner : n * (physGamma c s x * ((1 + physEta c K1 x) * physOscDatum .ce K4 (fctWarpT1K .ce h) (fctWarpAlphaK .ce h) (-1) c x -
          (1 - physEta c K1 x) * physF s L1 x)) ≤ -((1 / 320 : ℝ) * physF s L1 x) := by
        nlinarith only [hn_lo, hγ_inner, hF_pos]
      linarith only [hn_inner, hF_ge]
    unfold preEdgeNegPart
    exact le_max_of_le_left (by linarith only [hB_le])

/-! ### 3. Pre-edge bounds for `T₂` (`B_ĥ`) and `T₃ = T₃⁻ - T₃⁺` (`B_{-h}`) -/

/-- Integrability of `x ↦ exp(-s x) * B x` for `0 ≤ s.re` when `B` is integrable and vanishes on `(-∞, 0)`. -/
lemma bumpLaplace_integrable_of_support {B : ℝ → ℝ} (hB_int : Integrable B)
    (hB_supp : ∀ x : ℝ, x < 0 → B x = 0) {s : ℂ} (hs : 0 ≤ s.re) :
    Integrable (fun x : ℝ => Complex.exp (-s * (x : ℂ)) * (B x : ℂ)) := by
  refine Integrable.mono' hB_int.norm (by
    exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hB_int.aestronglyMeasurable)))
    (ae_of_all _ fun x => ?_)
  by_cases hx : x < 0
  · simp [hB_supp x hx]
  · push Not at hx
    rw [norm_mul, Complex.norm_exp, Complex.norm_real]
    have hre : (-s * (x : ℂ)).re = -(s.re * x) := by simp [Complex.mul_re]
    rw [hre]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- **Step 1 & Step 2 bounds for `T₂(ζ) = bumpDW c (ceHhatBump χ h K1 K3 c) ζ`**:
1. For `σ ≥ c^{-1/3}` and `Re ζ ≥ σ / 2`: `‖T₂(ζ)‖ ≤ C₂ * c^{5/12} * exp(-κ₂ c^{1/6})`;
2. For `σ ∈ (0, 1)` with `σ ≥ c^{-1/3}` and all `τ ∈ ℝ`:
   `‖T₂(σ + iτ) - T₂(σ)‖ ≤ (2 * C₂ / min σ (1 - σ)) * |τ| * c^{5/12} * exp(-κ₂ c^{1/6})`;
3. At the origin (`ζ = 1` and `ζ = 1 - iy/c`):
   `‖T₂(1)‖ ≤ C₂ * c^{5/12} * exp(-κ₂ c^{1/2})` and
   `‖T₂(1 - iy/c) - T₂(1)‖ ≤ 2 * C₂ * |y| * c^{5/12} * exp(-κ₂ c^{1/2})`. -/
theorem cePreEdge_T2_bounds {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) {K1 K3 : ℝ} (hK1 : 0 ≤ K1) (hK3 : 0 ≤ K3) :
    ∃ C₂ κ₂ c₀ : ℝ, 0 ≤ C₂ ∧ 0 < κ₂ ∧ 64 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      (∀ {σ : ℝ} {ζ : ℂ}, c ^ (-(1 / 3 : ℝ)) ≤ σ → σ / 2 ≤ ζ.re →
        ‖bumpDW c (ceHhatBump χ h K1 K3 c) ζ‖ ≤ C₂ * c ^ (5 / 12 : ℝ) * Real.exp (-(κ₂ * c ^ (1 / 6 : ℝ)))) ∧
      (∀ {σ τ : ℝ}, c ^ (-(1 / 3 : ℝ)) ≤ σ → σ < 1 →
        ‖bumpDW c (ceHhatBump χ h K1 K3 c) ((σ : ℂ) + (τ : ℂ) * Complex.I) -
          bumpDW c (ceHhatBump χ h K1 K3 c) (σ : ℂ)‖ ≤
          (2 * C₂ / min σ (1 - σ)) * |τ| * c ^ (5 / 12 : ℝ) * Real.exp (-(κ₂ * c ^ (1 / 6 : ℝ)))) ∧
      ‖bumpDW c (ceHhatBump χ h K1 K3 c) 1‖ ≤ C₂ * c ^ (5 / 12 : ℝ) * Real.exp (-(κ₂ * c ^ (1 / 2 : ℝ))) ∧
      (∀ y : ℝ, ‖bumpDW c (ceHhatBump χ h K1 K3 c) (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) -
          bumpDW c (ceHhatBump χ h K1 K3 c) 1‖ ≤
        2 * C₂ * |y| * c ^ (5 / 12 : ℝ) * Real.exp (-(κ₂ * c ^ (1 / 2 : ℝ)))) := by
  obtain ⟨c_d, a₀, _, M1, M2_0, M3_0, M4_0, _, _, _, _, K_B,
    hcd2, ha₀, _, hM1, hM2, hM3, hM4, hKB_nn, hdec⟩ := ceHhatBump_decomp hχ hK4 h
  set M_u : ℝ := M1 + M2_0 * K1 + M3_0 * K1 + M4_0 * K3 with hMu_def
  have hMu0 : 0 ≤ M_u := by rw [hMu_def]; positivity
  set X_u : ℝ := (3 / 2 * a₀) ^ (-(3 / 2 : ℝ)) / (3 / 2) + 2 with hXu_def
  have hXu0 : 0 ≤ X_u := by rw [hXu_def]; positivity
  set C₂ : ℝ := K_B 0 * M_u * X_u with hC2_def
  set κ₂ : ℝ := 3 / 4 * a₀ with hκ2_def
  refine ⟨C₂, κ₂, max c_d 64, by rw [hC2_def]; have := hKB_nn 0; positivity, by rw [hκ2_def]; positivity,
    le_max_right _ _, fun {c} hc => ?_⟩
  have hcd' : c_d ≤ c := (le_max_left _ _).trans hc
  have hc64 : 64 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith only [hc64]
  have hc1 : 1 ≤ c := by linarith only [hc64]
  obtain ⟨⟨hδ_lo, _, _, hδ0, _, hδ32, _, _, _⟩, _, _, _, _, _, _, _, _, _, _, hprof⟩ := hdec K1 K3 c hcd'
  set δ := physDelta c with hδ_def
  set B := ceHhatBump χ h K1 K3 c with hB_def
  have hint : Integrable B := by simpa using hprof.integrable_iteratedDeriv hδ32 (by norm_num : (1 : ℝ) < 3 / 2) 0
  -- L¹ bound `∫ |B| ≤ C₂ * c^{3/4}`
  have hL1_le : ∫ x : ℝ, |B x| ≤ C₂ * c ^ (3 / 4 : ℝ) := by
    have h1 := hprof.l1_le (by positivity : 0 < 3 / 2 * δ) hδ32 (by norm_num : (1 : ℝ) < 3 / 2) 0
    simp only [iteratedDeriv_zero, Nat.cast_zero, add_zero] at h1
    have hci : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
    have hM_le : M1 + M2_0 * |K1| * c⁻¹ ^ 2 + M3_0 * |K1| * c⁻¹ + M4_0 * |K3| * c⁻¹ ≤ M_u := by
      rw [abs_of_nonneg hK1, abs_of_nonneg hK3, hMu_def]
      have hci2 : c⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hc0.le) hci
      have h2 := mul_le_of_le_one_right (mul_nonneg hM2 hK1) hci2
      have h3 := mul_le_of_le_one_right (mul_nonneg hM3 hK1) hci
      have h4 := mul_le_of_le_one_right (mul_nonneg hM4 hK3) hci
      linarith only [h2, h3, h4]
    have hI := (integral_rpow_neg_bounds (a := 5 / 2) (by positivity : 0 < 3 / 2 * δ) hδ32).1 (by norm_num)
    have hpw : (3 / 2 * δ) ^ (1 - (5 / 2 : ℝ)) ≤ (3 / 2 * a₀) ^ (-(3 / 2 : ℝ)) * c ^ (3 / 4 : ℝ) := by
      rw [show (1 : ℝ) - 5 / 2 = -(3 / 2 : ℝ) by norm_num]
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hδ_lo] : 3 / 2 * (a₀ * c ^ (-(1 / 2 : ℝ))) ≤ 3 / 2 * δ) (by norm_num : -(3 / 2 : ℝ) ≤ 0)
      rw [← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le,
        show -(1 / 2 : ℝ) * -(3 / 2 : ℝ) = 3 / 4 by norm_num] at h2
      exact h2
    have hc34_ge1 : 1 ≤ c ^ (3 / 4 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
    have hbr_le : (∫ x in (3 / 2 * δ)..1, x ^ (-(5 / 2 : ℝ))) + 1 / (3 / 2 - 1) ≤ X_u * c ^ (3 / 4 : ℝ) := by
      have h3 : (∫ x in (3 / 2 * δ)..1, x ^ (-(5 / 2 : ℝ))) ≤ ((3 / 2 * a₀) ^ (-(3 / 2 : ℝ)) / (3 / 2)) * c ^ (3 / 4 : ℝ) := by
        refine hI.trans ?_
        rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]
        calc (3 / 2 * δ) ^ (1 - (5 / 2 : ℝ)) / (3 / 2)
            ≤ ((3 / 2 * a₀) ^ (-(3 / 2 : ℝ)) * c ^ (3 / 4 : ℝ)) / (3 / 2) :=
              div_le_div_of_nonneg_right hpw (by norm_num)
          _ = ((3 / 2 * a₀) ^ (-(3 / 2 : ℝ)) / (3 / 2)) * c ^ (3 / 4 : ℝ) := by ring
      rw [hXu_def]
      nlinarith
    have hKB0 : 0 ≤ K_B 0 := hKB_nn 0
    have hM_nn : 0 ≤ M1 + M2_0 * |K1| * c⁻¹ ^ 2 + M3_0 * |K1| * c⁻¹ + M4_0 * |K3| * c⁻¹ := by positivity
    have hI_nn : 0 ≤ (∫ x in (3 / 2 * δ)..1, x ^ (-(5 / 2 : ℝ))) + 1 / (3 / 2 - 1) := by
      have : 0 ≤ ∫ x in (3 / 2 * δ)..1, x ^ (-(5 / 2 : ℝ)) :=
        intervalIntegral.integral_nonneg hδ32 fun x hx => Real.rpow_nonneg (lt_of_lt_of_le (by positivity) hx.1).le _
      linarith
    calc ∫ x : ℝ, |B x| = ∫ x : ℝ, ‖B x‖ := by simp only [Real.norm_eq_abs]
      _ ≤ K_B 0 * (M1 + M2_0 * |K1| * c⁻¹ ^ 2 + M3_0 * |K1| * c⁻¹ + M4_0 * |K3| * c⁻¹) *
            ((∫ x in (3 / 2 * δ)..1, x ^ (-(5 / 2 : ℝ))) + 1 / (3 / 2 - 1)) := h1
      _ ≤ K_B 0 * M_u * (X_u * c ^ (3 / 4 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM_le hKB0) hbr_le hI_nn (by positivity)
      _ = C₂ * c ^ (3 / 4 : ℝ) := by rw [hC2_def]; ring
  -- Helper: `‖bumpDW c B ζ‖ ≤ c^{-1/3} * exp(-c * r * (3/2 * δ)) * ∫ |B|` whenever `0 ≤ r ≤ ζ.re`
  have hgen : ∀ {r : ℝ} {ζ : ℂ}, 0 ≤ r → r ≤ ζ.re →
      ‖bumpDW c B ζ‖ ≤ C₂ * c ^ (5 / 12 : ℝ) * Real.exp (-(c * r * (3 / 2 * δ))) := by
    intro r ζ hr hrζ
    unfold bumpDW bumpLaplace
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hc0.le _)]
    have hbd : ∀ x : ℝ, ‖Complex.exp (-((c : ℂ) * ζ) * (x : ℂ)) * (B x : ℂ)‖ ≤
        Real.exp (-(c * r * (3 / 2 * δ))) * |B x| := fun x => by
      by_cases hx : x < 3 / 2 * δ
      · simp [hprof.support x hx]
      · push Not at hx
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hre : (-((c : ℂ) * ζ) * (x : ℂ)).re = -(c * ζ.re * x) := by simp [Complex.mul_re]
        rw [hre]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        have h1 : r * (3 / 2 * δ) ≤ ζ.re * x :=
          mul_le_mul hrζ hx (by positivity) (hr.trans hrζ)
        have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
        linarith only [h2]
    have hint_norm : Integrable (fun x : ℝ => Real.exp (-(c * r * (3 / 2 * δ))) * |B x|) :=
      hint.abs.const_mul _
    have h2 : ‖∫ x : ℝ, Complex.exp (-((c : ℂ) * ζ) * (x : ℂ)) * (B x : ℂ)‖ ≤
        Real.exp (-(c * r * (3 / 2 * δ))) * ∫ x : ℝ, |B x| := by
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le hint_norm (ae_of_all _ hbd)
    have hpow : c ^ (-(1 / 3 : ℝ)) * c ^ (3 / 4 : ℝ) = c ^ (5 / 12 : ℝ) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    calc c ^ (-(1 / 3 : ℝ)) * ‖∫ x : ℝ, Complex.exp (-((c : ℂ) * ζ) * (x : ℂ)) * (B x : ℂ)‖
        ≤ c ^ (-(1 / 3 : ℝ)) * (Real.exp (-(c * r * (3 / 2 * δ))) * (C₂ * c ^ (3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hL1_le (Real.exp_pos _).le)) (by positivity)
      _ = C₂ * (c ^ (-(1 / 3 : ℝ)) * c ^ (3 / 4 : ℝ)) * Real.exp (-(c * r * (3 / 2 * δ))) := by ring
      _ = C₂ * c ^ (5 / 12 : ℝ) * Real.exp (-(c * r * (3 / 2 * δ))) := by rw [hpow]
  -- Helper for variation `‖bumpDW c B (σ + iτ) - bumpDW c B σ‖`
  have hvar : ∀ {σ τ : ℝ}, 0 < σ →
      ‖bumpDW c B ((σ : ℂ) + (τ : ℂ) * Complex.I) - bumpDW c B (σ : ℂ)‖ ≤
        (2 * C₂ / σ) * |τ| * c ^ (5 / 12 : ℝ) * Real.exp (-(c * (σ / 2) * (3 / 2 * δ))) := by
    intro σ τ hσ
    unfold bumpDW bumpLaplace
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hc0.le _)]
    have hsupp0 : ∀ x : ℝ, x < 0 → B x = 0 := fun x hx => hprof.support x (by linarith)
    have hint1 := bumpLaplace_integrable_of_support hint hsupp0 (s := (c : ℂ) * ((σ : ℂ) + (τ : ℂ) * Complex.I))
      (by simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, zero_mul]; positivity)
    have hint2 := bumpLaplace_integrable_of_support hint hsupp0 (s := (c : ℂ) * (σ : ℂ))
      (by simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; positivity)
    rw [← integral_sub hint1 hint2]
    have hbd : ∀ x : ℝ, ‖Complex.exp (-((c : ℂ) * ((σ : ℂ) + (τ : ℂ) * Complex.I)) * (x : ℂ)) * (B x : ℂ) -
        Complex.exp (-((c : ℂ) * (σ : ℂ)) * (x : ℂ)) * (B x : ℂ)‖ ≤
        ((2 / σ) * |τ| * Real.exp (-(c * (σ / 2) * (3 / 2 * δ)))) * |B x| := fun x => by
      by_cases hx : x < 3 / 2 * δ
      · simp [hprof.support x hx]
      · push Not at hx
        have hx0 : 0 ≤ x := by linarith
        rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have h1 := norm_exp_sub_exp_imag_le (σ := σ) (τ := τ) hc0.le hx0
        have hu : 0 ≤ c * σ * x := by positivity
        have h2 := mul_exp_neg_half_le_two hu
        have hexp_split : Real.exp (-(c * σ * x)) = Real.exp (-(c * σ * x / 2)) * Real.exp (-(c * σ * x / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp_mon : Real.exp (-(c * σ * x / 2)) ≤ Real.exp (-(c * (σ / 2) * (3 / 2 * δ))) := by
          refine Real.exp_le_exp.mpr ?_; nlinarith
        calc ‖Complex.exp (-((c : ℂ) * ((σ : ℂ) + (τ : ℂ) * Complex.I)) * (x : ℂ)) -
              Complex.exp (-((c : ℂ) * (σ : ℂ)) * (x : ℂ))‖
            ≤ c * |τ| * x * Real.exp (-(c * σ * x)) := h1
          _ = (|τ| / σ) * (c * σ * x * Real.exp (-(c * σ * x / 2))) * Real.exp (-(c * σ * x / 2)) := by
              rw [hexp_split]; field_simp [hσ.ne']
          _ ≤ (|τ| / σ) * 2 * Real.exp (-(c * (σ / 2) * (3 / 2 * δ))) := by gcongr
          _ = (2 / σ) * |τ| * Real.exp (-(c * (σ / 2) * (3 / 2 * δ))) := by ring
    have h2 : ‖∫ x : ℝ, (Complex.exp (-((c : ℂ) * ((σ : ℂ) + (τ : ℂ) * Complex.I)) * (x : ℂ)) * (B x : ℂ) -
        Complex.exp (-((c : ℂ) * (σ : ℂ)) * (x : ℂ)) * (B x : ℂ))‖ ≤
        ((2 / σ) * |τ| * Real.exp (-(c * (σ / 2) * (3 / 2 * δ)))) * ∫ x : ℝ, |B x| := by
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le (hint.abs.const_mul _) (ae_of_all _ hbd)
    have hpow : c ^ (-(1 / 3 : ℝ)) * c ^ (3 / 4 : ℝ) = c ^ (5 / 12 : ℝ) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    calc c ^ (-(1 / 3 : ℝ)) * ‖∫ x : ℝ, _‖
        ≤ c ^ (-(1 / 3 : ℝ)) * (((2 / σ) * |τ| * Real.exp (-(c * (σ / 2) * (3 / 2 * δ)))) * (C₂ * c ^ (3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hL1_le (by positivity))) (by positivity)
      _ = (2 * C₂ / σ) * |τ| * (c ^ (-(1 / 3 : ℝ)) * c ^ (3 / 4 : ℝ)) * Real.exp (-(c * (σ / 2) * (3 / 2 * δ))) := by ring
      _ = (2 * C₂ / σ) * |τ| * c ^ (5 / 12 : ℝ) * Real.exp (-(c * (σ / 2) * (3 / 2 * δ))) := by rw [hpow]
  -- Exponent comparisons
  have hexp_16 : ∀ {σ : ℝ}, c ^ (-(1 / 3 : ℝ)) ≤ σ →
      κ₂ * c ^ (1 / 6 : ℝ) ≤ c * (σ / 2) * (3 / 2 * δ) := by
    intro σ hσ
    have hpow : c * c ^ (-(1 / 3 : ℝ)) * c ^ (-(1 / 2 : ℝ)) = c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_one_add' hc0.le (by norm_num), ← Real.rpow_add hc0]; congr 1; norm_num
    rw [hκ2_def, ← hpow]
    have h1 : c ^ (-(1 / 3 : ℝ)) * (a₀ * c ^ (-(1 / 2 : ℝ))) ≤ σ * δ :=
      mul_le_mul hσ hδ_lo (by positivity) (by linarith [Real.rpow_pos_of_pos hc0 (-(1 / 3 : ℝ))])
    have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
    linarith only [h2]
  have hexp_12 : κ₂ * c ^ (1 / 2 : ℝ) ≤ c * (1 / 2) * (3 / 2 * δ) := by
    have hpow : c * c ^ (-(1 / 2 : ℝ)) = c ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hc0.le (by norm_num)]; congr 1; norm_num
    rw [hκ2_def, ← hpow]
    have h2 := mul_le_mul_of_nonneg_left hδ_lo hc0.le
    linarith only [h2]
  have hC2_nn : 0 ≤ C₂ := by rw [hC2_def]; have := hKB_nn 0; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ ζ hσ hζ
    have hσ0 : 0 < σ := lt_of_lt_of_le (Real.rpow_pos_of_pos hc0 _) hσ
    exact (hgen (by positivity) hζ).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hexp_16 hσ))) (by positivity))
  · intro σ τ hσ hσ1
    have hσ0 : 0 < σ := lt_of_lt_of_le (Real.rpow_pos_of_pos hc0 _) hσ
    have hmin_pos : 0 < min σ (1 - σ) := lt_min hσ0 (sub_pos.mpr hσ1)
    have h2C2_nn : 0 ≤ 2 * C₂ := by linarith only [hC2_nn]
    have hdiv_le : 2 * C₂ / σ ≤ 2 * C₂ / min σ (1 - σ) :=
      div_le_div_of_nonneg_left h2C2_nn hmin_pos (min_le_left _ _)
    refine (hvar hσ0).trans ?_
    have hexp_le := Real.exp_le_exp.mpr (neg_le_neg (hexp_16 hσ))
    have hc_pow_nn : 0 ≤ c ^ (5 / 12 : ℝ) := Real.rpow_nonneg hc0.le _
    have h_lhs_nn : 0 ≤ 2 * C₂ / min σ (1 - σ) * |τ| * c ^ (5 / 12 : ℝ) :=
      mul_nonneg (mul_nonneg (div_nonneg h2C2_nn hmin_pos.le) (abs_nonneg τ)) hc_pow_nn
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg τ)) hc_pow_nn)
      hexp_le (Real.exp_pos _).le h_lhs_nn
  · have h1 := hgen (r := 1 / 2) (ζ := 1) (by norm_num) (by simp; norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hexp_12))
      (mul_nonneg hC2_nn (Real.rpow_nonneg hc0.le _)))
  · intro y
    have harg : (1 : ℂ) - ((y : ℂ) * Complex.I) / (c : ℂ) = ((1 : ℝ) : ℂ) + ((-y / c : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hc0.ne']; ring
    rw [harg]
    have h1 := hvar (σ := 1) (τ := -y / c) one_pos
    rw [div_one, abs_div, abs_neg, abs_of_pos hc0] at h1
    have hyc : |y| / c ≤ |y| := div_le_self (abs_nonneg y) hc1
    refine h1.trans ?_
    have hexp_le := Real.exp_le_exp.mpr (neg_le_neg hexp_12)
    have hc_pow_nn : 0 ≤ c ^ (5 / 12 : ℝ) := Real.rpow_nonneg hc0.le _
    have h2C2_nn : 0 ≤ 2 * C₂ := by linarith only [hC2_nn]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyc h2C2_nn) hc_pow_nn)
      hexp_le (Real.exp_pos _).le (mul_nonneg (mul_nonneg h2C2_nn (abs_nonneg y)) hc_pow_nn)

/-- **Step 1 & Step 2 bounds for `T₃ = -bumpDW c B_{-h} (1 - ·) = T₃⁻ - T₃⁺`** (`fct:ce-preedge`):
with `T₃⁻(ζ) := bumpDW c (preEdgeNegPart B_{-h}) (1 - ζ)` and
`T₃⁺(ζ) := bumpDW c (preEdgePosPart B_{-h}) (1 - ζ)`:
1. `T₃(ζ) = T₃⁻(ζ) - T₃⁺(ζ)` for all `ζ` with `ζ.re ≤ 1`.
2. `T₃⁻(σ)` is real and `≥ 0`, `‖T₃⁻(σ + iτ)‖ ≤ (T₃⁻(σ)).re`, and
   `‖T₃⁻(σ + iτ) - T₃⁻(σ)‖ ≤ (12 * √2 * uctAlphaFl) * (x_-^{1/2} / s) * exp(-(3/4) c s δ) * |τ|`
   (with **strictly absolute** constant `12 * √2 * uctAlphaFl`!).
3. `‖T₃⁺(ζ)‖ ≤ C₃ * c^{-7/12} * exp(-(3/2) c r δ)` whenever `0 ≤ r ≤ (1 - ζ).re`, and
   `‖T₃⁺(σ + iτ) - T₃⁺(σ)‖ ≤ C₃' * c^{-1/2} * (x_-^{1/2} / s) * exp(-(3/4) c s δ) * |τ|`.
4. Step 2 origin bounds: `‖T₃⁺(1)‖ ≤ C₃ * c^{-7/12}` and
   `‖T₃⁺(1 - iy/c) - T₃⁺(1)‖ ≤ C₃'' * c^{-13/12} * |y|`. -/
theorem cePreEdge_T3_bounds {χ : ℝ → ℝ} (hχ : IsCutoff χ) {K4 : ℝ} (hK4 : 1 ≤ K4)
    (h : FctWarpSolveStmtK .ce K4) {K1 : ℝ} (hK1 : 0 ≤ K1) :
    ∃ C₃ C₃' C₃'' a₀ c₀ : ℝ, 0 ≤ C₃ ∧ 0 ≤ C₃' ∧ 0 ≤ C₃'' ∧ 0 < a₀ ∧ 64 ≤ c₀ ∧ ∀ {c : ℝ}, c₀ ≤ c →
      let δ := physDelta c
      let B := cePhysBump χ h c K1
      let T3m : ℂ → ℂ := fun ζ => bumpDW c (preEdgeNegPart B) (1 - ζ)
      let T3p : ℂ → ℂ := fun ζ => bumpDW c (preEdgePosPart B) (1 - ζ)
      a₀ * c ^ (-(1 / 2 : ℝ)) ≤ δ ∧ 0 < δ ∧
      (∀ ζ : ℂ, ζ.re ≤ 1 → -bumpDW c B (1 - ζ) = T3m ζ - T3p ζ) ∧
      (∀ {σ : ℝ}, σ < 1 →
        0 ≤ (T3m (σ : ℂ)).re ∧ (T3m (σ : ℂ)).im = 0 ∧
        (∀ τ : ℝ, ‖T3m ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ (T3m (σ : ℂ)).re) ∧
        (∀ τ : ℝ, ‖T3m ((σ : ℂ) + (τ : ℂ) * Complex.I) - T3m (σ : ℂ)‖ ≤
          (12 * Real.sqrt 2 * uctAlphaFl) * ((c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (1 / 2 : ℝ) / (1 - σ)) *
            Real.exp (-(3 / 4 * c * (1 - σ) * δ)) * |τ|)) ∧
      (∀ {r : ℝ} {ζ : ℂ}, 0 ≤ r → r ≤ (1 - ζ).re →
        ‖T3p ζ‖ ≤ C₃ * c ^ (-(7 / 12 : ℝ)) * Real.exp (-(3 / 2 * c * r * δ))) ∧
      (∀ {σ τ : ℝ}, σ < 1 →
        ‖T3p ((σ : ℂ) + (τ : ℂ) * Complex.I) - T3p (σ : ℂ)‖ ≤
          C₃' * c ^ (-(1 / 2 : ℝ)) * ((c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (1 / 2 : ℝ) / (1 - σ)) *
            Real.exp (-(3 / 4 * c * (1 - σ) * δ)) * |τ|) ∧
      ‖T3p 1‖ ≤ C₃ * c ^ (-(7 / 12 : ℝ)) ∧
      (∀ y : ℝ, ‖T3p (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - T3p 1‖ ≤ C₃'' * c ^ (-(13 / 12 : ℝ)) * |y|) := by
  obtain ⟨C_pos, a₀, a₁, c₀, hCpos0, ha₀, ha₁, hc64, hB⟩ := cePhysBump_pos_neg_bounds hχ hK4 h hK1
  set C₃ : ℝ := 2 * C_pos * (3 / 2 * a₀) ^ (-(1 / 2 : ℝ)) with hC3_def
  set C₃' : ℝ := 3 * Real.sqrt 2 * C_pos with hC3'_def
  set C₃'' : ℝ := 2 * C_pos * (150 * a₁) ^ (1 / 2 : ℝ) with hC3''_def
  refine ⟨C₃, C₃', C₃'', a₀, c₀, by rw [hC3_def]; positivity, by rw [hC3'_def]; positivity,
    by rw [hC3''_def]; positivity, ha₀, hc64, fun {c} hc => ?_⟩
  have hc0 : 0 < c := by linarith [hc64.trans hc]
  obtain ⟨hδ_lo, hδ_hi, hδ0, _, hcont, hint, hsupp, hneg_le, hpos_zero, hpos_le, _⟩ := hB hc
  set δ := physDelta c with hδ_def
  set B := cePhysBump χ h c K1 with hB_def
  have hint_pos : Integrable (preEdgePosPart B) :=
    Integrable.mono' hint.abs (hcont.max continuous_const).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (preEdgePosPart_nonneg _ _)]; exact preEdgePosPart_le_abs _ _)
  have hint_neg : Integrable (preEdgeNegPart B) :=
    Integrable.mono' hint.abs (hcont.neg.max continuous_const).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (preEdgeNegPart_nonneg _ _)]; exact preEdgeNegPart_le_abs _ _)
  have hsupp_pos : ∀ x : ℝ, x < 3 / 2 * δ → preEdgePosPart B x = 0 := fun x hx => by
    unfold preEdgePosPart; rw [hsupp x hx, max_self]
  have hsupp_neg : ∀ x : ℝ, x < 3 / 2 * δ → preEdgeNegPart B x = 0 := fun x hx => by
    unfold preEdgeNegPart; rw [hsupp x hx, neg_zero, max_self]
  have hsupp0_pos : ∀ x : ℝ, x < 0 → preEdgePosPart B x = 0 := fun x hx => hsupp_pos x (by linarith)
  have hsupp0_neg : ∀ x : ℝ, x < 0 → preEdgeNegPart B x = 0 := fun x hx => hsupp_neg x (by linarith)
  refine ⟨hδ_lo, hδ0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) `-bumpDW c B (1 - ζ) = T3m ζ - T3p ζ`
  · intro ζ hζ
    have hre : 0 ≤ ((c : ℂ) * (1 - ζ)).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re,
        zero_mul, sub_zero]; nlinarith
    have hp_int := bumpLaplace_integrable_of_support hint_pos hsupp0_pos hre
    have hn_int := bumpLaplace_integrable_of_support hint_neg hsupp0_neg hre
    unfold bumpDW bumpLaplace
    have hcongr : (fun x : ℝ => Complex.exp (-((c : ℂ) * (1 - ζ)) * (x : ℂ)) * (B x : ℂ)) =
        fun x : ℝ => Complex.exp (-((c : ℂ) * (1 - ζ)) * (x : ℂ)) * (preEdgePosPart B x : ℂ) -
          Complex.exp (-((c : ℂ) * (1 - ζ)) * (x : ℂ)) * (preEdgeNegPart B x : ℂ) := by
      funext x; rw [preEdge_eq_pos_sub_neg B x]; push_cast; ring
    rw [hcongr, integral_sub hp_int hn_int]; ring
  -- (2) `T3m` bounds
  · intro σ hσ1
    set s : ℝ := 1 - σ with hs_def
    have hs0 : 0 < s := sub_pos.mpr hσ1
    have hT3m_real : bumpDW c (preEdgeNegPart B) (1 - (σ : ℂ)) =
        ((c ^ (-(1 / 3 : ℝ)) * ∫ x : ℝ, Real.exp (-(c * s * x)) * preEdgeNegPart B x : ℝ) : ℂ) := by
      unfold bumpDW bumpLaplace
      have hcongr : (fun x : ℝ => Complex.exp (-((c : ℂ) * (1 - (σ : ℂ))) * (x : ℂ)) * (preEdgeNegPart B x : ℂ)) =
          fun x : ℝ => ((Real.exp (-(c * s * x)) * preEdgeNegPart B x : ℝ) : ℂ) := by
        funext x; rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; rw [hs_def]; push_cast; ring
      rw [hcongr, show (∫ x : ℝ, ((Real.exp (-(c * s * x)) * preEdgeNegPart B x : ℝ) : ℂ)) =
          ((∫ x : ℝ, Real.exp (-(c * s * x)) * preEdgeNegPart B x : ℝ) : ℂ) from integral_ofReal]
      push_cast; ring
    have hT3m_re : (bumpDW c (preEdgeNegPart B) (1 - (σ : ℂ))).re =
        c ^ (-(1 / 3 : ℝ)) * ∫ x : ℝ, Real.exp (-(c * s * x)) * preEdgeNegPart B x := by
      rw [hT3m_real, Complex.ofReal_re]
    have hT3m_im : (bumpDW c (preEdgeNegPart B) (1 - (σ : ℂ))).im = 0 := by
      rw [hT3m_real, Complex.ofReal_im]
    have hT3m_nn : 0 ≤ (bumpDW c (preEdgeNegPart B) (1 - (σ : ℂ))).re := by
      rw [hT3m_re]
      exact mul_nonneg (Real.rpow_nonneg hc0.le _)
        (integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (preEdgeNegPart_nonneg _ _))
    refine ⟨hT3m_nn, hT3m_im, fun τ => ?_, fun τ => ?_⟩
    · -- `‖T3m (σ + iτ)‖ ≤ (T3m σ).re`
      rw [hT3m_re]
      unfold bumpDW bumpLaplace
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hc0.le _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hc0.le _)
      have hint_r : Integrable (fun x : ℝ => Real.exp (-(c * s * x)) * preEdgeNegPart B x) := by
        refine Integrable.mono' hint_neg.norm (by
          exact ((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
            hint_neg.aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
        by_cases hx : x < 0
        · simp [hsupp0_neg x hx]
        · push Not at hx
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (preEdgeNegPart_nonneg _ _)),
            Real.norm_of_nonneg (preEdgeNegPart_nonneg _ _)]
          exact mul_le_of_le_one_left (preEdgeNegPart_nonneg _ _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      refine norm_integral_le_of_norm_le hint_r (ae_of_all _ fun x => ?_)
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (preEdgeNegPart_nonneg _ _)]
      have hre : (-((c : ℂ) * (1 - ((σ : ℂ) + (τ : ℂ) * Complex.I))) * (x : ℂ)).re = -(c * s * x) := by
        rw [hs_def]; simp [Complex.mul_re]
      rw [hre]
    · -- Variation bound for `T3m`
      unfold bumpDW bumpLaplace
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hc0.le _)]
      have hre1 : 0 ≤ ((c : ℂ) * (1 - ((σ : ℂ) + (τ : ℂ) * Complex.I))).re := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re,
          Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]; nlinarith
      have hre2 : 0 ≤ ((c : ℂ) * (1 - (σ : ℂ))).re := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re,
          zero_mul, sub_zero]; nlinarith
      rw [← integral_sub (bumpLaplace_integrable_of_support hint_neg hsupp0_neg hre1)
        (bumpLaplace_integrable_of_support hint_neg hsupp0_neg hre2)]
      -- Restrict to `Ici (3/2 * δ)`
      have h1_sub : 1 - ((σ : ℂ) + (τ : ℂ) * Complex.I) = (s : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I := by
        rw [hs_def]; push_cast; ring
      have h1_sub0 : 1 - (σ : ℂ) = (s : ℂ) := by rw [hs_def]; push_cast; ring
      rw [h1_sub, h1_sub0]
      obtain ⟨hint_lap, hlap_le⟩ := integral_rpow_neg_half_mul_exp_le (a := 3 / 2 * δ) (b := c * s / 2)
        (by positivity) (by positivity)
      set K_lap : ℝ := 4 * uctAlphaFl * c * |τ| * Real.exp (-(3 / 4 * c * s * δ)) with hKlap_def
      have hdom : Integrable (fun x : ℝ => if 3 / 2 * δ ≤ x then K_lap * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * s / 2 * x))) else 0) := by
        have := IntegrableOn.integrable_indicator (hint_lap.const_mul K_lap) measurableSet_Ici
        refine this.congr (ae_of_all _ fun x => ?_)
        simp only [Set.indicator, Set.mem_Ici]
      have hpt : ∀ x : ℝ,
          ‖Complex.exp (-((c : ℂ) * ((s : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I)) * (x : ℂ)) * (preEdgeNegPart B x : ℂ) -
            Complex.exp (-((c : ℂ) * (s : ℂ)) * (x : ℂ)) * (preEdgeNegPart B x : ℂ)‖ ≤
          if 3 / 2 * δ ≤ x then K_lap * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * s / 2 * x))) else 0 := fun x => by
        by_cases hx : 3 / 2 * δ ≤ x
        · rw [ite_eq_left hx, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (preEdgeNegPart_nonneg _ _)]
          have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
          have h1 := norm_exp_sub_exp_imag_le (σ := s) (τ := -τ) hc0.le hx0.le
          rw [abs_neg] at h1
          have h2 := hneg_le x hx
          have hexp : Real.exp (-(c * s * x)) ≤ Real.exp (-(3 / 4 * c * s * δ)) * Real.exp (-(c * s / 2 * x)) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have hcs : 0 < c * s := mul_pos hc0 hs0
            have h1 := mul_le_mul_of_nonneg_left hx hcs.le
            linarith only [h1]
          have hxpow : x * x ^ (-(3 / 2 : ℝ)) = x ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_one_add' hx0.le (by norm_num)]; congr 1; norm_num
          calc ‖_‖ * preEdgeNegPart B x
              ≤ (c * |τ| * x * Real.exp (-(c * s * x))) * (4 * uctAlphaFl * x ^ (-(3 / 2 : ℝ))) :=
                mul_le_mul h1 h2 (preEdgeNegPart_nonneg _ _) (by positivity)
            _ = 4 * uctAlphaFl * c * |τ| * (x * x ^ (-(3 / 2 : ℝ))) * Real.exp (-(c * s * x)) := by ring
            _ ≤ 4 * uctAlphaFl * c * |τ| * x ^ (-(1 / 2 : ℝ)) *
                  (Real.exp (-(3 / 4 * c * s * δ)) * Real.exp (-(c * s / 2 * x))) := by
                rw [hxpow]; have := uctAlphaFl_pos; gcongr
            _ = K_lap * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * s / 2 * x))) := by rw [hKlap_def]; ring
        · rw [ite_eq_right hx, hsupp_neg x (not_le.mp hx)]; simp
      have hnorm_le := norm_integral_le_of_norm_le hdom (ae_of_all _ hpt)
      have hint_eq : ∫ x : ℝ, (if 3 / 2 * δ ≤ x then K_lap * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * s / 2 * x))) else 0) =
          K_lap * ∫ x in Ici (3 / 2 * δ), x ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * s / 2 * x)) := by
        have hfun : (fun x : ℝ => if 3 / 2 * δ ≤ x then K_lap * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * s / 2 * x))) else 0) =
            (Ici (3 / 2 * δ)).indicator (fun x : ℝ => K_lap * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * s / 2 * x)))) := by
          ext x; simp [Set.indicator]
        rw [hfun, integral_indicator measurableSet_Ici, integral_const_mul]
      rw [hint_eq] at hnorm_le
      have hcs2 : (c * s / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 * c ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hc0.le hs0.le,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, ← Real.sqrt_eq_rpow]
        ring
      have hpow_comb : c ^ (-(1 / 3 : ℝ)) * c * c ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) =
          (c ^ (1 / 3 : ℝ) * s) ^ (1 / 2 : ℝ) / s := by
        have h1 : c ^ (-(1 / 3 : ℝ)) * c * c ^ (-(1 / 2 : ℝ)) = c ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_add_one hc0.ne', ← Real.rpow_add hc0]; congr 1; norm_num
        have h2 : s ^ (1 / 2 : ℝ) / s = s ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one s, ← Real.rpow_add hs0]; congr 1; norm_num
        rw [h1, Real.mul_rpow (Real.rpow_nonneg hc0.le _) hs0.le, ← Real.rpow_mul hc0.le,
          show (1 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 6 by norm_num, mul_div_assoc, h2]
      have hKlap_nn : 0 ≤ K_lap := by rw [hKlap_def]; have := uctAlphaFl_pos; positivity
      calc c ^ (-(1 / 3 : ℝ)) * ‖∫ x : ℝ, _‖
          ≤ c ^ (-(1 / 3 : ℝ)) * (K_lap * (3 * (c * s / 2) ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hnorm_le.trans (mul_le_mul_of_nonneg_left hlap_le hKlap_nn)) (by positivity)
        _ = (12 * Real.sqrt 2 * uctAlphaFl) * (c ^ (-(1 / 3 : ℝ)) * c * c ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) *
              Real.exp (-(3 / 4 * c * s * δ)) * |τ| := by rw [hKlap_def, hcs2]; ring
        _ = (12 * Real.sqrt 2 * uctAlphaFl) * ((c ^ (1 / 3 : ℝ) * s) ^ (1 / 2 : ℝ) / s) *
              Real.exp (-(3 / 4 * c * s * δ)) * |τ| := by rw [hpow_comb]
  -- (3) `‖T3p ζ‖ ≤ C₃ * c^{-7/12} * exp(-(3/2) c r δ)` for `0 ≤ r ≤ (1 - ζ).re`
  · intro r ζ hr hrζ
    unfold bumpDW bumpLaplace
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hc0.le _)]
    have hL1_p : ∫ x : ℝ, preEdgePosPart B x ≤ C₃ * c ^ (-(1 / 4 : ℝ)) := by
      have hint_Icc : IntegrableOn (fun x : ℝ => C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)))
          (Icc (3 / 2 * δ) (150 * δ)) := by
        refine ContinuousOn.integrableOn_Icc ?_
        refine ContinuousOn.mul continuousOn_const ?_
        exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (lt_of_lt_of_le (by positivity) hx.1).ne'
      have hdom : Integrable (fun x : ℝ => if x ∈ Icc (3 / 2 * δ) (150 * δ) then C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) else 0) := by
        have := hint_Icc.integrable_indicator measurableSet_Icc
        refine this.congr (ae_of_all _ fun x => ?_); simp only [Set.indicator]
      have hpt : ∀ x : ℝ, preEdgePosPart B x ≤
          if x ∈ Icc (3 / 2 * δ) (150 * δ) then C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) else 0 := fun x => by
        by_cases hx1 : x < 3 / 2 * δ
        · have hn : x ∉ Icc (3 / 2 * δ) (150 * δ) := fun h => by linarith [h.1]
          rw [ite_eq_right hn, hsupp_pos x hx1]
        · push Not at hx1
          by_cases hx2 : x ≤ 150 * δ
          · rw [ite_eq_left ⟨hx1, hx2⟩]; exact hpos_le x hx1 hx2
          · push Not at hx2
            have hn : x ∉ Icc (3 / 2 * δ) (150 * δ) := fun h => by linarith [h.2]
            rw [ite_eq_right hn]; unfold preEdgePosPart; exact max_eq_right (hpos_zero x hx2.le) |>.le
      have h1 := integral_mono hint_pos hdom hpt
      have h2 : ∫ x : ℝ, (if x ∈ Icc (3 / 2 * δ) (150 * δ) then C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) else 0) =
          C_pos * c ^ (-(1 / 2 : ℝ)) * ∫ x in (3 / 2 * δ)..(150 * δ), x ^ (-(3 / 2 : ℝ)) := by
        have hfun : (fun x : ℝ => if x ∈ Icc (3 / 2 * δ) (150 * δ) then C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) else 0) =
            (Icc (3 / 2 * δ) (150 * δ)).indicator (fun x : ℝ => C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ))) := by
          ext x; simp [Set.indicator]
        rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : 3 / 2 * δ ≤ 150 * δ),
          intervalIntegral.integral_const_mul]
      rw [h2] at h1
      have heval : ∫ x in (3 / 2 * δ)..(150 * δ), x ^ (-(3 / 2 : ℝ)) ≤ 2 * (3 / 2 * δ) ^ (-(1 / 2 : ℝ)) := by
        rw [integral_rpow (Or.inr ⟨by norm_num, fun h => by
          have : (0 : ℝ) ∈ Icc (3 / 2 * δ) (150 * δ) := by simpa [uIcc_of_le (by linarith : 3 / 2 * δ ≤ 150 * δ)] using h
          linarith [this.1]⟩)]
        have hpos150 : 0 ≤ (150 * δ) ^ (-(1 / 2 : ℝ)) := by positivity
        rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
        linarith
      have hδ_pow : (3 / 2 * δ) ^ (-(1 / 2 : ℝ)) ≤ (3 / 2 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ) := by
        have h3 := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hδ_lo] : 3 / 2 * (a₀ * c ^ (-(1 / 2 : ℝ))) ≤ 3 / 2 * δ) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
        rw [← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le,
          show -(1 / 2 : ℝ) * -(1 / 2 : ℝ) = 1 / 4 by norm_num] at h3
        exact h3
      have hpow : c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ) = c ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hc0]; congr 1; norm_num
      calc ∫ x : ℝ, preEdgePosPart B x
          ≤ C_pos * c ^ (-(1 / 2 : ℝ)) * (2 * ((3 / 2 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ))) :=
            h1.trans (mul_le_mul_of_nonneg_left (heval.trans (mul_le_mul_of_nonneg_left hδ_pow (by norm_num))) (by positivity))
        _ = (2 * C_pos * (3 / 2 * a₀) ^ (-(1 / 2 : ℝ))) * (c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ)) := by ring
        _ = C₃ * c ^ (-(1 / 4 : ℝ)) := by rw [hC3_def, hpow]
    have hbd : ∀ x : ℝ, ‖Complex.exp (-((c : ℂ) * (1 - ζ)) * (x : ℂ)) * (preEdgePosPart B x : ℂ)‖ ≤
        Real.exp (-(3 / 2 * c * r * δ)) * preEdgePosPart B x := fun x => by
      by_cases hx : x < 3 / 2 * δ
      · simp [hsupp_pos x hx]
      · push Not at hx
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (preEdgePosPart_nonneg _ _)]
        have hre : (-((c : ℂ) * (1 - ζ)) * (x : ℂ)).re = -(c * (1 - ζ).re * x) := by simp [Complex.mul_re]
        rw [hre]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (preEdgePosPart_nonneg _ _)
        have h1 : r * (3 / 2 * δ) ≤ (1 - ζ).re * x := mul_le_mul hrζ hx (by positivity) (hr.trans hrζ)
        nlinarith
    have hnorm : ‖∫ x : ℝ, Complex.exp (-((c : ℂ) * (1 - ζ)) * (x : ℂ)) * (preEdgePosPart B x : ℂ)‖ ≤
        Real.exp (-(3 / 2 * c * r * δ)) * ∫ x : ℝ, preEdgePosPart B x := by
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le (hint_pos.const_mul _) (ae_of_all _ hbd)
    have hpow : c ^ (-(1 / 3 : ℝ)) * c ^ (-(1 / 4 : ℝ)) = c ^ (-(7 / 12 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    calc c ^ (-(1 / 3 : ℝ)) * ‖∫ x : ℝ, _‖
        ≤ c ^ (-(1 / 3 : ℝ)) * (Real.exp (-(3 / 2 * c * r * δ)) * (C₃ * c ^ (-(1 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_left hL1_p (Real.exp_pos _).le)) (by positivity)
      _ = C₃ * (c ^ (-(1 / 3 : ℝ)) * c ^ (-(1 / 4 : ℝ))) * Real.exp (-(3 / 2 * c * r * δ)) := by ring
      _ = C₃ * c ^ (-(7 / 12 : ℝ)) * Real.exp (-(3 / 2 * c * r * δ)) := by rw [hpow]
  -- (4) Variation bound for `T3p`
  · intro σ τ hσ1
    set s : ℝ := 1 - σ with hs_def
    have hs0 : 0 < s := sub_pos.mpr hσ1
    unfold bumpDW bumpLaplace
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hc0.le _)]
    have h1_sub : 1 - ((σ : ℂ) + (τ : ℂ) * Complex.I) = (s : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I := by
      rw [hs_def]; push_cast; ring
    have h1_sub0 : 1 - (σ : ℂ) = (s : ℂ) := by rw [hs_def]; push_cast; ring
    rw [h1_sub, h1_sub0]
    have hre1 : 0 ≤ ((c : ℂ) * ((s : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I)).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]; positivity
    have hre2 : 0 ≤ ((c : ℂ) * (s : ℂ)).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; positivity
    rw [← integral_sub (bumpLaplace_integrable_of_support hint_pos hsupp0_pos hre1)
      (bumpLaplace_integrable_of_support hint_pos hsupp0_pos hre2)]
    obtain ⟨hint_lap, hlap_le⟩ := integral_rpow_neg_half_mul_exp_le (a := 3 / 2 * δ) (b := c * s / 2)
      (by positivity) (by positivity)
    set K_lap : ℝ := C_pos * c ^ (-(1 / 2 : ℝ)) * c * |τ| * Real.exp (-(3 / 4 * c * s * δ)) with hKlap_def
    have hdom : Integrable (fun x : ℝ => if 3 / 2 * δ ≤ x then K_lap * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * s / 2 * x))) else 0) := by
      have := IntegrableOn.integrable_indicator (hint_lap.const_mul K_lap) measurableSet_Ici
      refine this.congr (ae_of_all _ fun x => ?_); simp only [Set.indicator, Set.mem_Ici]
    have hpt : ∀ x : ℝ,
        ‖Complex.exp (-((c : ℂ) * ((s : ℂ) + ((-τ : ℝ) : ℂ) * Complex.I)) * (x : ℂ)) * (preEdgePosPart B x : ℂ) -
          Complex.exp (-((c : ℂ) * (s : ℂ)) * (x : ℂ)) * (preEdgePosPart B x : ℂ)‖ ≤
        if 3 / 2 * δ ≤ x then K_lap * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * s / 2 * x))) else 0 := fun x => by
      by_cases hx : 3 / 2 * δ ≤ x
      · rw [ite_eq_left hx, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (preEdgePosPart_nonneg _ _)]
        have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
        have hpos_x : preEdgePosPart B x ≤ C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) := by
          rcases le_or_gt x (150 * δ) with hx150 | hx150
          · exact hpos_le x hx hx150
          · unfold preEdgePosPart; rw [max_eq_right (hpos_zero x hx150.le)]; positivity
        have h1 := norm_exp_sub_exp_imag_le (σ := s) (τ := -τ) hc0.le hx0.le
        rw [abs_neg] at h1
        have hexp : Real.exp (-(c * s * x)) ≤ Real.exp (-(3 / 4 * c * s * δ)) * Real.exp (-(c * s / 2 * x)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hcs : 0 < c * s := mul_pos hc0 hs0
          have h1 := mul_le_mul_of_nonneg_left hx hcs.le
          linarith only [h1]
        have hxpow : x * x ^ (-(3 / 2 : ℝ)) = x ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_one_add' hx0.le (by norm_num)]; congr 1; norm_num
        calc ‖_‖ * preEdgePosPart B x
            ≤ (c * |τ| * x * Real.exp (-(c * s * x))) * (C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul h1 hpos_x (preEdgePosPart_nonneg _ _) (by positivity)
          _ = C_pos * c ^ (-(1 / 2 : ℝ)) * c * |τ| * (x * x ^ (-(3 / 2 : ℝ))) * Real.exp (-(c * s * x)) := by ring
          _ ≤ C_pos * c ^ (-(1 / 2 : ℝ)) * c * |τ| * x ^ (-(1 / 2 : ℝ)) *
                (Real.exp (-(3 / 4 * c * s * δ)) * Real.exp (-(c * s / 2 * x))) := by rw [hxpow]; gcongr
          _ = K_lap * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * s / 2 * x))) := by rw [hKlap_def]; ring
      · rw [ite_eq_right hx, hsupp_pos x (not_le.mp hx)]; simp
    have hnorm_le := norm_integral_le_of_norm_le hdom (ae_of_all _ hpt)
    have hint_eq : ∫ x : ℝ, (if 3 / 2 * δ ≤ x then K_lap * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * s / 2 * x))) else 0) =
        K_lap * ∫ x in Ici (3 / 2 * δ), x ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * s / 2 * x)) := by
      have hfun : (fun x : ℝ => if 3 / 2 * δ ≤ x then K_lap * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * s / 2 * x))) else 0) =
          (Ici (3 / 2 * δ)).indicator (fun x : ℝ => K_lap * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * s / 2 * x)))) := by
        ext x; simp [Set.indicator]
      rw [hfun, integral_indicator measurableSet_Ici, integral_const_mul]
    rw [hint_eq] at hnorm_le
    have hcs2 : (c * s / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 * c ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hc0.le hs0.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, ← Real.sqrt_eq_rpow]
      ring
    have hpow_comb : c ^ (-(1 / 3 : ℝ)) * c * c ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) =
        (c ^ (1 / 3 : ℝ) * s) ^ (1 / 2 : ℝ) / s := by
      have h1 : c ^ (-(1 / 3 : ℝ)) * c * c ^ (-(1 / 2 : ℝ)) = c ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add_one hc0.ne', ← Real.rpow_add hc0]; congr 1; norm_num
      have h2 : s ^ (1 / 2 : ℝ) / s = s ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one s, ← Real.rpow_add hs0]; congr 1; norm_num
      rw [h1, Real.mul_rpow (Real.rpow_nonneg hc0.le _) hs0.le, ← Real.rpow_mul hc0.le,
        show (1 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 6 by norm_num, mul_div_assoc, h2]
    have hKlap_nn : 0 ≤ K_lap := by rw [hKlap_def]; positivity
    calc c ^ (-(1 / 3 : ℝ)) * ‖∫ x : ℝ, _‖
        ≤ c ^ (-(1 / 3 : ℝ)) * (K_lap * (3 * (c * s / 2) ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hnorm_le.trans (mul_le_mul_of_nonneg_left hlap_le hKlap_nn)) (by positivity)
      _ = C₃' * c ^ (-(1 / 2 : ℝ)) * (c ^ (-(1 / 3 : ℝ)) * c * c ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) *
            Real.exp (-(3 / 4 * c * s * δ)) * |τ| := by rw [hC3'_def, hKlap_def, hcs2]; ring
      _ = C₃' * c ^ (-(1 / 2 : ℝ)) * ((c ^ (1 / 3 : ℝ) * s) ^ (1 / 2 : ℝ) / s) *
            Real.exp (-(3 / 4 * c * s * δ)) * |τ| := by rw [hpow_comb]
  -- (5) `‖T3p 1‖ ≤ C₃ * c^{-7/12}` (same proof as (3) at `r = 0, ζ = 1`)
  · unfold bumpDW bumpLaplace
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hc0.le _)]
    have hzero : -((c : ℂ) * (1 - (1 : ℂ))) = 0 := by ring
    have hcongr_1 : (∫ x : ℝ, Complex.exp (-((c : ℂ) * (1 - (1 : ℂ))) * (x : ℂ)) * (preEdgePosPart B x : ℂ)) =
        ((∫ x : ℝ, preEdgePosPart B x : ℝ) : ℂ) := by
      have hfun : (fun x : ℝ => Complex.exp (-((c : ℂ) * (1 - (1 : ℂ))) * (x : ℂ)) * (preEdgePosPart B x : ℂ)) =
          fun x : ℝ => ((preEdgePosPart B x : ℝ) : ℂ) := by
        funext x; simp
      rw [hfun]; exact integral_ofReal
    rw [hcongr_1, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun x => preEdgePosPart_nonneg _ _)]
    have hint_Icc : IntegrableOn (fun x : ℝ => C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)))
        (Icc (3 / 2 * δ) (150 * δ)) := by
      refine ContinuousOn.integrableOn_Icc (ContinuousOn.mul continuousOn_const ?_)
      exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (lt_of_lt_of_le (by positivity) hx.1).ne'
    have hdom : Integrable (fun x : ℝ => if x ∈ Icc (3 / 2 * δ) (150 * δ) then C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) else 0) :=
      (hint_Icc.integrable_indicator measurableSet_Icc).congr (ae_of_all _ fun x => by simp only [Set.indicator])
    have hpt : ∀ x : ℝ, preEdgePosPart B x ≤
        if x ∈ Icc (3 / 2 * δ) (150 * δ) then C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) else 0 := fun x => by
      by_cases hx1 : x < 3 / 2 * δ
      · rw [ite_eq_right (fun h => by linarith [h.1]), hsupp_pos x hx1]
      · push Not at hx1
        by_cases hx2 : x ≤ 150 * δ
        · rw [ite_eq_left ⟨hx1, hx2⟩]; exact hpos_le x hx1 hx2
        · rw [ite_eq_right (fun h => by linarith [h.2])]; unfold preEdgePosPart; exact (max_eq_right (hpos_zero x (not_le.mp hx2).le)).le
    have h1 := integral_mono hint_pos hdom hpt
    have h2 : ∫ x : ℝ, (if x ∈ Icc (3 / 2 * δ) (150 * δ) then C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) else 0) =
        C_pos * c ^ (-(1 / 2 : ℝ)) * ∫ x in (3 / 2 * δ)..(150 * δ), x ^ (-(3 / 2 : ℝ)) := by
      have hfun : (fun x : ℝ => if x ∈ Icc (3 / 2 * δ) (150 * δ) then C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) else 0) =
          (Icc (3 / 2 * δ) (150 * δ)).indicator (fun x : ℝ => C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ))) := by
        ext x; simp [Set.indicator]
      rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : 3 / 2 * δ ≤ 150 * δ), intervalIntegral.integral_const_mul]
    rw [h2] at h1
    have heval : ∫ x in (3 / 2 * δ)..(150 * δ), x ^ (-(3 / 2 : ℝ)) ≤ 2 * (3 / 2 * δ) ^ (-(1 / 2 : ℝ)) := by
      rw [integral_rpow (Or.inr ⟨by norm_num, fun h => by
        have : (0 : ℝ) ∈ Icc (3 / 2 * δ) (150 * δ) := by simpa [uIcc_of_le (by linarith : 3 / 2 * δ ≤ 150 * δ)] using h
        linarith [this.1]⟩)]
      have hpos150 : 0 ≤ (150 * δ) ^ (-(1 / 2 : ℝ)) := by positivity
      rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]; linarith
    have hδ_pow : (3 / 2 * δ) ^ (-(1 / 2 : ℝ)) ≤ (3 / 2 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ) := by
      have h3 := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hδ_lo] : 3 / 2 * (a₀ * c ^ (-(1 / 2 : ℝ))) ≤ 3 / 2 * δ) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rw [← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le,
        show -(1 / 2 : ℝ) * -(1 / 2 : ℝ) = 1 / 4 by norm_num] at h3
      exact h3
    have hpow : c ^ (-(1 / 3 : ℝ)) * c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ) = c ^ (-(7 / 12 : ℝ)) := by
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; congr 1; norm_num
    calc c ^ (-(1 / 3 : ℝ)) * ∫ x : ℝ, preEdgePosPart B x
        ≤ c ^ (-(1 / 3 : ℝ)) * (C_pos * c ^ (-(1 / 2 : ℝ)) * (2 * ((3 / 2 * a₀) ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (heval.trans (mul_le_mul_of_nonneg_left hδ_pow (by norm_num))) (by positivity))) (by positivity)
      _ = C₃ * (c ^ (-(1 / 3 : ℝ)) * c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 4 : ℝ)) := by rw [hC3_def]; ring
      _ = C₃ * c ^ (-(7 / 12 : ℝ)) := by rw [hpow]
  -- (6) Step 2 variation `‖T3p (1 - iy/c) - T3p 1‖ ≤ C₃'' * c^{-13/12} * |y|`
  · intro y
    unfold bumpDW bumpLaplace
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hc0.le _)]
    have hsub1 : (c : ℂ) * (1 - (1 - ((y : ℂ) * Complex.I) / (c : ℂ))) = (y : ℂ) * Complex.I := by
      have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
      field_simp [hc_ne]; ring
    have hsub2 : (c : ℂ) * (1 - (1 : ℂ)) = 0 := by ring
    rw [hsub1, hsub2]
    have hint1 := bumpLaplace_integrable_of_support hint_pos hsupp0_pos (s := (y : ℂ) * Complex.I) (by simp)
    have hint2 := bumpLaplace_integrable_of_support hint_pos hsupp0_pos (s := 0) (by simp)
    rw [← integral_sub hint1 hint2]
    have hint_Icc : IntegrableOn (fun x : ℝ => C_pos * c ^ (-(1 / 2 : ℝ)) * |y| * x ^ (-(1 / 2 : ℝ)))
        (Icc (3 / 2 * δ) (150 * δ)) := by
      refine ContinuousOn.integrableOn_Icc (ContinuousOn.mul continuousOn_const ?_)
      exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (lt_of_lt_of_le (by positivity) hx.1).ne'
    have hdom : Integrable (fun x : ℝ => if x ∈ Icc (3 / 2 * δ) (150 * δ) then C_pos * c ^ (-(1 / 2 : ℝ)) * |y| * x ^ (-(1 / 2 : ℝ)) else 0) :=
      (hint_Icc.integrable_indicator measurableSet_Icc).congr (ae_of_all _ fun x => by simp only [Set.indicator])
    have hpt : ∀ x : ℝ,
        ‖Complex.exp (-((y : ℂ) * Complex.I) * (x : ℂ)) * (preEdgePosPart B x : ℂ) -
          Complex.exp (-(0 : ℂ) * (x : ℂ)) * (preEdgePosPart B x : ℂ)‖ ≤
        if x ∈ Icc (3 / 2 * δ) (150 * δ) then C_pos * c ^ (-(1 / 2 : ℝ)) * |y| * x ^ (-(1 / 2 : ℝ)) else 0 := fun x => by
      by_cases hx1 : x < 3 / 2 * δ
      · rw [ite_eq_right (fun h => by linarith [h.1]), hsupp_pos x hx1]; simp
      · push Not at hx1
        by_cases hx2 : x ≤ 150 * δ
        · rw [ite_eq_left ⟨hx1, hx2⟩, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (preEdgePosPart_nonneg _ _)]
          have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
          have hce : Complex.exp (-((y : ℂ) * Complex.I) * (x : ℂ)) - Complex.exp (-(0 : ℂ) * (x : ℂ)) =
              Complex.exp (((-(y * x) : ℝ) : ℂ) * Complex.I) - 1 := by
            simp only [neg_zero, zero_mul, Complex.exp_zero]; congr 2; push_cast; ring
          rw [hce]
          have h1 : ‖Complex.exp (((-(y * x) : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |y| * x := by
            refine (norm_exp_I_mul_sub_one_le _).trans_eq ?_
            rw [abs_neg, abs_mul, abs_of_pos hx0]
          have hxpow : x * x ^ (-(3 / 2 : ℝ)) = x ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_one_add' hx0.le (by norm_num)]; congr 1; norm_num
          calc ‖_‖ * preEdgePosPart B x
              ≤ (|y| * x) * (C_pos * c ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ))) :=
                mul_le_mul h1 (hpos_le x hx1 hx2) (preEdgePosPart_nonneg _ _) (by positivity)
            _ = C_pos * c ^ (-(1 / 2 : ℝ)) * |y| * (x * x ^ (-(3 / 2 : ℝ))) := by ring
            _ = C_pos * c ^ (-(1 / 2 : ℝ)) * |y| * x ^ (-(1 / 2 : ℝ)) := by rw [hxpow]
        · rw [ite_eq_right (fun h => by linarith [h.2])]
          have h0 : preEdgePosPart B x = 0 := by unfold preEdgePosPart; exact max_eq_right (hpos_zero x (not_le.mp hx2).le)
          simp [h0]
    have hnorm := norm_integral_le_of_norm_le hdom (ae_of_all _ hpt)
    have h2 : ∫ x : ℝ, (if x ∈ Icc (3 / 2 * δ) (150 * δ) then C_pos * c ^ (-(1 / 2 : ℝ)) * |y| * x ^ (-(1 / 2 : ℝ)) else 0) =
        C_pos * c ^ (-(1 / 2 : ℝ)) * |y| * ∫ x in (3 / 2 * δ)..(150 * δ), x ^ (-(1 / 2 : ℝ)) := by
      have hfun : (fun x : ℝ => if x ∈ Icc (3 / 2 * δ) (150 * δ) then C_pos * c ^ (-(1 / 2 : ℝ)) * |y| * x ^ (-(1 / 2 : ℝ)) else 0) =
          (Icc (3 / 2 * δ) (150 * δ)).indicator (fun x : ℝ => C_pos * c ^ (-(1 / 2 : ℝ)) * |y| * x ^ (-(1 / 2 : ℝ))) := by
        ext x; simp [Set.indicator]
      rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : 3 / 2 * δ ≤ 150 * δ), intervalIntegral.integral_const_mul]
    rw [h2] at hnorm
    have heval : ∫ x in (3 / 2 * δ)..(150 * δ), x ^ (-(1 / 2 : ℝ)) ≤ 2 * (150 * δ) ^ (1 / 2 : ℝ) := by
      rw [integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))),
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
      have hnn : 0 ≤ (3 / 2 * δ) ^ (1 / 2 : ℝ) := by positivity
      linarith
    have hδ_pow : (150 * δ) ^ (1 / 2 : ℝ) ≤ (150 * a₁) ^ (1 / 2 : ℝ) * c ^ (-(1 / 4 : ℝ)) := by
      have h3 := Real.rpow_le_rpow (by positivity) (by linarith [hδ_hi] : 150 * δ ≤ (150 * a₁) * c ^ (-(1 / 2 : ℝ))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le,
        show -(1 / 2 : ℝ) * (1 / 2 : ℝ) = -(1 / 4 : ℝ) by norm_num] at h3
      exact h3
    have hpow : c ^ (-(1 / 3 : ℝ)) * c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 4 : ℝ)) = c ^ (-(13 / 12 : ℝ)) := by
      rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; congr 1; norm_num
    calc c ^ (-(1 / 3 : ℝ)) * ‖∫ x : ℝ, _‖
        ≤ c ^ (-(1 / 3 : ℝ)) * (C_pos * c ^ (-(1 / 2 : ℝ)) * |y| * (2 * ((150 * a₁) ^ (1 / 2 : ℝ) * c ^ (-(1 / 4 : ℝ))))) :=
          mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_left (heval.trans (mul_le_mul_of_nonneg_left hδ_pow (by norm_num))) (by positivity))) (by positivity)
      _ = C₃'' * (c ^ (-(1 / 3 : ℝ)) * c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 4 : ℝ))) * |y| := by rw [hC3''_def]; ring
      _ = C₃'' * c ^ (-(13 / 12 : ℝ)) * |y| := by rw [hpow]

/-! ### 4. Pre-edge bounds for `T₅(ζ) = -d ceWg1Hat (-1) c ζ = d ctWg1K .ce (-1) c (1 - ζ)` -/

/-- Uniform bound on `ctTg1 w` on the closed right half-plane `0 ≤ w.re`:
`‖ctTg1 w‖ ≤ C * (1 + w.re)^{-9/2}`. -/
lemma ctTg1_decay_re :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 0 ≤ w.re → ‖ctTg1 w‖ ≤ C * (1 + w.re) ^ (-(9 / 2 : ℝ)) := by
  obtain ⟨B, hB0, hB⟩ := ctTg1_bound
  obtain ⟨K, hK0, hK⟩ := uctG1Ext_sector
  set C : ℝ := max (B * 6 ^ (9 / 2 : ℝ)) (K * 2 ^ (9 / 2 : ℝ)) + 1 with hC_def
  refine ⟨C, by positivity, fun w hw => ?_⟩
  rcases le_or_gt w.re 5 with h5 | h5
  · have h1 : (1 + w.re) ^ (9 / 2 : ℝ) ≤ 6 ^ (9 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have hinv : 6 ^ (-(9 / 2 : ℝ)) ≤ (1 + w.re) ^ (-(9 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have hmul : B = (B * 6 ^ (9 / 2 : ℝ)) * 6 ^ (-(9 / 2 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 6), add_neg_cancel, Real.rpow_zero, mul_one]
    calc ‖ctTg1 w‖ ≤ B := hB w hw
      _ = (B * 6 ^ (9 / 2 : ℝ)) * 6 ^ (-(9 / 2 : ℝ)) := hmul
      _ ≤ C * (1 + w.re) ^ (-(9 / 2 : ℝ)) := by
          refine mul_le_mul ?_ hinv (by positivity) (by positivity)
          rw [hC_def]; linarith [le_max_left (B * 6 ^ (9 / 2 : ℝ)) (K * 2 ^ (9 / 2 : ℝ))]
  · have hnorm5 : 5 ≤ ‖w‖ := h5.le.trans ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))
    have heq : ctTg1 w = uctG1Ext w := uctG1Ext_eq hw
    rw [heq]
    have h1 := hK w (Or.inl hw) hnorm5
    have h2 : ‖w‖ ^ (-(9 / 2 : ℝ)) ≤ w.re ^ (-(9 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) ((le_abs_self w.re).trans (Complex.abs_re_le_norm w)) (by norm_num)
    have h3 : w.re ^ (-(9 / 2 : ℝ)) ≤ 2 ^ (9 / 2 : ℝ) * (1 + w.re) ^ (-(9 / 2 : ℝ)) := by
      have h4 : (1 + w.re) / 2 ≤ w.re := by linarith
      have h5' := Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by norm_num : -(9 / 2 : ℝ) ≤ 0)
      rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm] at h5'
      exact h5'
    calc ‖uctG1Ext w‖ ≤ K * ‖w‖ ^ (-(9 / 2 : ℝ)) := h1
      _ ≤ K * (2 ^ (9 / 2 : ℝ) * (1 + w.re) ^ (-(9 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) hK0.le
      _ = (K * 2 ^ (9 / 2 : ℝ)) * (1 + w.re) ^ (-(9 / 2 : ℝ)) := by ring
      _ ≤ C * (1 + w.re) ^ (-(9 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hC_def]; linarith [le_max_right (B * 6 ^ (9 / 2 : ℝ)) (K * 2 ^ (9 / 2 : ℝ))]

/-- **Step 1 & Step 2 bounds for `T₅(ζ) = -d * ceWg1Hat (-1) c ζ = d * ctWg1K .ce (-1) c (1 - ζ)`**:
there is an absolute constant `C₅ > 0` such that for all `c ≥ 2`:
1. On `ζ ∈ closedStrip` with `σ / 2 ≤ ζ.re` and `(1 - σ) / 2 ≤ (1 - ζ).re` (`σ ∈ (0, 1)`):
   `‖ceWg1Hat (-1) c ζ‖ ≤ C₅ * (1 + c^{1/3} (1 - σ))^{-9/2} * σ^{-1/2}`.
2. For `σ ∈ (0, 1)` and `|τ| ≤ min σ (1 - σ) / 4`:
   `‖ceWg1Hat (-1) c (σ + iτ) - ceWg1Hat (-1) c σ‖ ≤ (4 * C₅ / min σ (1 - σ)) * |τ| * (1 + c^{1/3} (1 - σ))^{-9/2} * σ^{-1/2}`.
3. Step 2 origin bounds: `‖ceWg1Hat (-1) c 1‖ ≤ ceK` and for `|y| ≤ c / 4`,
   `‖ceWg1Hat (-1) c (1 - iy/c) - ceWg1Hat (-1) c 1‖ ≤ C₅ * (c^{-1/3} |y|^{1/2} + c⁻¹ |y|)`. -/
theorem cePreEdge_T5_bounds :
    ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ {c : ℝ}, 2 ≤ c →
      (∀ {σ : ℝ} {ζ : ℂ}, 0 < σ → σ < 1 → σ / 2 ≤ ζ.re → (1 - σ) / 2 ≤ (1 - ζ).re →
        ‖ceWg1Hat (-1) c ζ‖ ≤ C₅ * (1 + c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (-(9 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) ∧
      (∀ {σ τ : ℝ}, 0 < σ → σ < 1 → |τ| ≤ min σ (1 - σ) / 4 →
        ‖ceWg1Hat (-1) c ((σ : ℂ) + (τ : ℂ) * Complex.I) - ceWg1Hat (-1) c (σ : ℂ)‖ ≤
          (4 * C₅ / min σ (1 - σ)) * |τ| * (1 + c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (-(9 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) ∧
      ‖ceWg1Hat (-1) c 1‖ ≤ ceK ∧
      (∀ y : ℝ, |y| ≤ c / 4 →
        ‖ceWg1Hat (-1) c (1 - ((y : ℂ) * Complex.I) / (c : ℂ)) - ceWg1Hat (-1) c 1‖ ≤
          C₅ * (c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ) + c⁻¹ * |y|)) := by
  obtain ⟨CT, hCT, hT⟩ := ctTg1_decay_re
  obtain ⟨AR, hAR0, hAR⟩ := ceR_bound_gen
  obtain ⟨CRu, hCRu0, hCRu⟩ := ceR_bound_unif
  obtain ⟨BT, hBT0, hBT⟩ := ctTg1_bound
  obtain ⟨CH, hCH0, hCH⟩ := ctTg1_holder
  -- Derivative bound for `ceR c` on `closedBall 0 (1/4)` (independent of `c ≥ 2`):
  -- Use Cauchy's estimate on `closedBall w (1/8) ⊆ {0 ≤ Re ≤ 1/2, ...}`? Wait: `0` is on the boundary `Re = 0`!
  -- Actually `ceR c w = ceGerm w * exp(-outerHbar w) * (1/c + 1 - w)^{-1/2}`:
  -- On `|w| ≤ 1/4`, `ceGerm` is holomorphic on `ball 0 1`, `outerHbar w = H0 w` is holomorphic on `ball 0 (1/2)`,
  -- and `(1/c + 1 - w)^{-1/2}` is holomorphic on `ball 0 (1/2)` with `‖1/c + 1 - w‖ ≥ 1/2`!
  -- Wait: `outerHbar` on `closedBall 0 (1/4) ∩ closedStrip` equals `H0` (`outerHbar_eq_H0` or similar)!
  -- Let's check: for `y ∈ ℝ`, `w = iy/c`, `ceR c (iy/c) - ceR c 0`:
  -- We can bound `ceGerm`, `exp(-outerHbar)`, and `(1/c + 1 - w)^{-1/2}` separately, OR use `hasDerivAt` along `i t`!
  -- Actually `ceGerm`, `H0`, and `(1/c + 1 - w)^{-1/2}` are ALL holomorphic on `ball 0 (1/2)` (uniform in `c ≥ 2`)!
  have hceR_lip : ∃ L_R : ℝ, 0 ≤ L_R ∧ ∀ {c : ℝ}, 2 ≤ c → ∀ y : ℝ, |y| ≤ c / 4 →
      ‖ceR c (((y : ℂ) * Complex.I) / (c : ℂ)) - ceR c 0‖ ≤ L_R * (|y| / c) := by
    obtain ⟨MG, hMG⟩ := (isCompact_closedBall (0 : ℂ) (3 / 8)).exists_bound_of_continuousOn
      (ceGerm_differentiableOn.continuousOn.mono (closedBall_subset_ball (by norm_num)))
    have hMG0 : 0 ≤ |MG| := abs_nonneg _
    obtain ⟨MH, hMH⟩ := (isCompact_closedBall (0 : ℂ) (3 / 8)).exists_bound_of_continuousOn
      (differentiableOn_H0.continuousOn.neg.cexp.mono (closedBall_subset_ball (by norm_num)))
    have hMH0 : 0 ≤ |MH| := abs_nonneg _
    set M_R : ℝ := |MG| * |MH| * 2 with hMR_def
    refine ⟨8 * M_R, by positivity, fun {c} hc2 y hy => ?_⟩
    have hc0 : 0 < c := by linarith
    set t : ℝ := y / c with ht_def
    have ht_le : |t| ≤ 1 / 4 := by
      rw [ht_def, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]; linarith
    let F : ℂ → ℂ := fun w => ceGerm w * Complex.exp (-H0 w) * (((1 / c : ℝ) : ℂ) + 1 - w) ^ (-(1 / 2 : ℂ))
    have hF_hol : DifferentiableOn ℂ F (ball (0 : ℂ) (1 / 2)) := by
      have h1 : DifferentiableOn ℂ ceGerm (ball (0 : ℂ) (1 / 2)) :=
        ceGerm_differentiableOn.mono (ball_subset_ball (by norm_num))
      have h2 : DifferentiableOn ℂ (fun w => Complex.exp (-H0 w)) (ball (0 : ℂ) (1 / 2)) :=
        differentiableOn_H0.neg.cexp
      have h3 : DifferentiableOn ℂ (fun w : ℂ => (((1 / c : ℝ) : ℂ) + 1 - w) ^ (-(1 / 2 : ℂ))) (ball (0 : ℂ) (1 / 2)) := by
        refine DifferentiableOn.cpow ((differentiableOn_const _).sub differentiableOn_id) (differentiableOn_const _)
          fun w hw => Or.inl ?_
        have hre : |w.re| < 1 / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm w) (by simpa using hw)
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
        have : (0 : ℝ) < 1 / c := by positivity
        linarith [(abs_lt.mp hre).2]
      exact (h1.mul h2).mul h3
    have hF_bd : ∀ w ∈ closedBall (0 : ℂ) (3 / 8), ‖F w‖ ≤ M_R := fun w hw => by
      have h1 : ‖ceGerm w‖ ≤ |MG| := (hMG w hw).trans (le_abs_self _)
      have h2 : ‖Complex.exp (-H0 w)‖ ≤ |MH| := (hMH w hw).trans (le_abs_self _)
      have hre : 1 / 2 ≤ ((((1 / c : ℝ) : ℂ) + 1 - w)).re := by
        have hre' : |w.re| ≤ 3 / 8 := (Complex.abs_re_le_norm w).trans (by simpa using hw)
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
        have : (0 : ℝ) < 1 / c := by positivity
        linarith [(abs_le.mp hre').2]
      have hne : (((1 / c : ℝ) : ℂ) + 1 - w) ≠ 0 := fun h => by rw [h] at hre; simp at hre; linarith
      have h3 : ‖(((1 / c : ℝ) : ℂ) + 1 - w) ^ (-(1 / 2 : ℂ))‖ ≤ 2 := by
        rw [norm_cpow_neg _ hne (-(1 / 2)) (-(1 / 2 : ℂ)) (by push_cast; ring)]
        calc ‖(((1 / c : ℝ) : ℂ) + 1 - w)‖ ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) (by norm_num)
          _ ≤ 2 := by
              rw [show (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 ^ (1 / 2 : ℝ) by
                rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]]
              calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
      show ‖ceGerm w * Complex.exp (-H0 w) * (((1 / c : ℝ) : ℂ) + 1 - w) ^ (-(1 / 2 : ℂ))‖ ≤ M_R
      rw [norm_mul, norm_mul, hMR_def]
      exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hMG0) h3 (norm_nonneg _) (by positivity)
    have hderiv_bd : ∀ w ∈ closedBall (0 : ℂ) (1 / 4), ‖deriv F w‖ ≤ 8 * M_R := fun w hw => by
      have hsub : closedBall w (1 / 8) ⊆ closedBall (0 : ℂ) (3 / 8) := by
        intro z hz
        simp only [Metric.mem_closedBall, dist_zero_right] at hw hz ⊢
        have : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa using norm_add_le (z - w) w
        rw [dist_eq_norm] at hz; linarith
      have hsub_open : closure (ball w (1 / 8)) ⊆ ball (0 : ℂ) (1 / 2) :=
        (closure_ball_subset_closedBall.trans hsub).trans (closedBall_subset_ball (by norm_num))
      have hdiff : DiffContOnCl ℂ F (ball w (1 / 8)) :=
        ⟨hF_hol.mono (subset_closure.trans hsub_open), hF_hol.continuousOn.mono hsub_open⟩
      have hsph : ∀ z ∈ sphere w (1 / 8), ‖F z‖ ≤ M_R := fun z hz => hF_bd z (hsub (sphere_subset_closedBall hz))
      have hcb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8) hdiff hsph
      linarith
    have hF_lip : ‖F ((t : ℂ) * Complex.I) - F 0‖ ≤ (8 * M_R) * |t| := by
      have hconv : Convex ℝ (closedBall (0 : ℂ) (1 / 4)) := convex_closedBall 0 (1 / 4)
      have hd : ∀ z ∈ closedBall (0 : ℂ) (1 / 4), HasDerivWithinAt F (deriv F z) (closedBall (0 : ℂ) (1 / 4)) z :=
        fun z hz => (hF_hol.differentiableAt (Metric.isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hz))).hasDerivAt.hasDerivWithinAt
      have hmem1 : (0 : ℂ) ∈ closedBall (0 : ℂ) (1 / 4) := mem_closedBall_self (by norm_num)
      have hmem2 : (t : ℂ) * Complex.I ∈ closedBall (0 : ℂ) (1 / 4) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact ht_le
      have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hderiv_bd hmem1 hmem2
      simpa [sub_zero, norm_mul, Complex.norm_I] using hmvt
    have hH0_eq : ∀ w : ℂ, w ∈ closedStrip → ‖w‖ ≤ 1 / 4 → outerHbar w = H0 w := fun w hw hwn =>
      outerHbar_eq_H0 hw (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    have heq_t : ceR c (((y : ℂ) * Complex.I) / (c : ℂ)) = F ((t : ℂ) * Complex.I) := by
      have harg : ((y : ℂ) * Complex.I) / (c : ℂ) = (t : ℂ) * Complex.I := by rw [ht_def]; push_cast; ring
      rw [harg]; unfold ceR; dsimp only [F]
      rw [hH0_eq ((t : ℂ) * Complex.I) ⟨by simp, by simp⟩ (by simpa using ht_le)]
    have heq_0 : ceR c 0 = F 0 := by
      unfold ceR; dsimp only [F]
      rw [hH0_eq 0 ⟨by simp, by simp⟩ (by simp)]
    rw [heq_t, heq_0]
    exact hF_lip.trans_eq (by rw [ht_def, abs_div, abs_of_pos hc0])
  obtain ⟨LR, hLR0, hLR⟩ := hceR_lip
  -- Scale constant for `(1 + c^{1/3} s)^{-9/2}` vs `(1 + ceCs/2 * c^{1/3} s)^{-9/2}`
  have hcs_pos : 0 < ceCs := ceCs_pos
  set κ_s : ℝ := min (ceCs / 2) 1 with hκs_def
  have hκs_pos : 0 < κ_s := lt_min (by positivity) one_pos
  have hκs_le1 : κ_s ≤ 1 := min_le_right _ _
  set C5_a : ℝ := CT * κ_s ^ (-(9 / 2 : ℝ)) * AR * Real.sqrt 2 with hC5a_def
  set C5_b : ℝ := max (CH * ceCs ^ (1 / 2 : ℝ) * CRu) (BT * LR) with hC5b_def
  set C₅ : ℝ := max C5_a C5_b + 1 with hC5_def
  have hC5_pos : 0 < C₅ := by rw [hC5_def]; positivity
  have hC5a_le : C5_a ≤ C₅ := by rw [hC5_def]; linarith [le_max_left C5_a C5_b]
  have hC5b_le : C5_b ≤ C₅ := by rw [hC5_def]; linarith [le_max_right C5_a C5_b]
  refine ⟨C₅, hC5_pos, fun {c} hc2 => ?_⟩
  have hc0 : 0 < c := by linarith
  -- Core pointwise bound (1)
  have hpt : ∀ {σ : ℝ} {ζ : ℂ}, 0 < σ → σ < 1 → σ / 2 ≤ ζ.re → (1 - σ) / 2 ≤ (1 - ζ).re →
      ‖ceWg1Hat (-1) c ζ‖ ≤ C₅ * (1 + c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (-(9 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) := by
    intro σ ζ hσ0 hσ1 hre_lo hre_hi
    set w : ℂ := 1 - ζ with hw_def
    have hw_re0 : 0 ≤ w.re := by linarith
    have hw_re1 : w.re ≤ 1 := by simp only [hw_def, Complex.sub_re, Complex.one_re]; linarith
    have hsw_re : 0 ≤ ((seedScale c : ℂ) * w).re := by
      rw [Complex.re_ofReal_mul]; exact mul_nonneg (by unfold seedScale; positivity) hw_re0
    have hT_bd := hT ((seedScale c : ℂ) * w) hsw_re
    rw [Complex.re_ofReal_mul] at hT_bd
    have hsc_ge : κ_s * (1 + c ^ (1 / 3 : ℝ) * (1 - σ)) ≤ 1 + seedScale c * w.re := by
      have h1 : κ_s * (c ^ (1 / 3 : ℝ) * (1 - σ)) ≤ seedScale c * w.re := by
        unfold seedScale
        have hκ : κ_s ≤ ceCs / 2 := min_le_left _ _
        calc κ_s * (c ^ (1 / 3 : ℝ) * (1 - σ)) ≤ (ceCs / 2) * (c ^ (1 / 3 : ℝ) * (1 - σ)) := by gcongr
          _ = ceCs * c ^ (1 / 3 : ℝ) * ((1 - σ) / 2) := by ring
          _ ≤ ceCs * c ^ (1 / 3 : ℝ) * w.re := by gcongr
      linarith
    have hT_bd' : ‖ctTg1 ((seedScale c : ℂ) * w)‖ ≤
        CT * κ_s ^ (-(9 / 2 : ℝ)) * (1 + c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (-(9 / 2 : ℝ)) := by
      have hpow : (1 + seedScale c * w.re) ^ (-(9 / 2 : ℝ)) ≤
          κ_s ^ (-(9 / 2 : ℝ)) * (1 + c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (-(9 / 2 : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hsc_ge (by norm_num : -(9 / 2 : ℝ) ≤ 0)
        rwa [Real.mul_rpow hκs_pos.le (by positivity)] at h1
      calc ‖ctTg1 ((seedScale c : ℂ) * w)‖ ≤ CT * (1 + seedScale c * w.re) ^ (-(9 / 2 : ℝ)) := hT_bd
        _ ≤ CT * (κ_s ^ (-(9 / 2 : ℝ)) * (1 + c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (-(9 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow hCT.le
        _ = CT * κ_s ^ (-(9 / 2 : ℝ)) * (1 + c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (-(9 / 2 : ℝ)) := by ring
    have hR_bd : ‖ceR c w‖ ≤ AR * Real.sqrt 2 * σ ^ (-(1 / 2 : ℝ)) := by
      have h1 := hAR hc0 w hw_re0 hw_re1
      have hsub : (((1 / c : ℝ) : ℂ) + 1 - w) = ((1 / c : ℝ) : ℂ) + ζ := by rw [hw_def]; ring
      rw [hsub] at h1
      have hre_base : σ / 2 ≤ ((((1 / c : ℝ) : ℂ) + ζ)).re := by
        simp only [Complex.add_re, Complex.ofReal_re]
        have h1c : (0 : ℝ) < 1 / c := one_div_pos.mpr hc0
        linarith
      have hne_base : (((1 / c : ℝ) : ℂ) + ζ) ≠ 0 := fun h => by rw [h] at hre_base; simp at hre_base; linarith
      have hbase_le : ‖(((1 / c : ℝ) : ℂ) + ζ) ^ (-(1 / 2 : ℂ))‖ ≤ Real.sqrt 2 * σ ^ (-(1 / 2 : ℝ)) := by
        rw [norm_cpow_neg _ hne_base (-(1 / 2)) (-(1 / 2 : ℂ)) (by push_cast; ring)]
        have h2 := Real.rpow_le_rpow_of_nonpos (by positivity)
          (hre_base.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
        rw [Real.div_rpow hσ0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, ← Real.sqrt_eq_rpow, mul_comm] at h2
        exact h2
      have him_le : (1 + |w.im|) ^ (-(2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg w.im]) (by norm_num)
      calc ‖ceR c w‖ ≤ AR * ‖(((1 / c : ℝ) : ℂ) + ζ) ^ (-(1 / 2 : ℂ))‖ * (1 + |w.im|) ^ (-(2 : ℝ)) := h1
        _ ≤ AR * (Real.sqrt 2 * σ ^ (-(1 / 2 : ℝ))) * 1 := by gcongr
        _ = AR * Real.sqrt 2 * σ ^ (-(1 / 2 : ℝ)) := by ring
    unfold ceWg1Hat
    rw [norm_neg, ctWg1K_ce_eq, norm_mul, ← hw_def]
    calc ‖ctTg1 ((seedScale c : ℂ) * w)‖ * ‖ceR c w‖
        ≤ (CT * κ_s ^ (-(9 / 2 : ℝ)) * (1 + c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (-(9 / 2 : ℝ))) *
            (AR * Real.sqrt 2 * σ ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul hT_bd' hR_bd (norm_nonneg _) (by positivity)
      _ = C5_a * (1 + c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (-(9 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) := by rw [hC5a_def]; ring
      _ ≤ C₅ * (1 + c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (-(9 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) := by gcongr
  refine ⟨hpt, ?_, ?_, ?_⟩
  -- (2) Cauchy variation bound on `|τ| ≤ min σ (1 - σ) / 4`
  · intro σ τ hσ0 hσ1 hτ
    set r : ℝ := min σ (1 - σ) / 4 with hr_def
    have hr0 : 0 < r := div_pos (lt_min hσ0 (sub_pos.mpr hσ1)) (by norm_num)
    set M_bd : ℝ := C₅ * (1 + c ^ (1 / 3 : ℝ) * (1 - σ)) ^ (-(9 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) with hMbd_def
    have hMbd0 : 0 ≤ M_bd := by rw [hMbd_def]; positivity
    have hhol : DifferentiableOn ℂ (ceWg1Hat (-1) c) strip := by
      have h1 := ((ctWg1K_ce_admissible (-1) hc0).toStripM1.reflect.smul_real (-1)).hol
      have heq : (fun ζ => ((-1 : ℝ) : ℂ) * ctWg1K .ce (-1) c (1 - ζ)) = ceWg1Hat (-1) c := by
        funext ζ; unfold ceWg1Hat; push_cast; ring
      rwa [heq] at h1
    -- For every `y` with `|y| ≤ r`, `closedBall (σ + i y) r ⊆ {z | σ/2 ≤ z.re ∧ (1-σ)/2 ≤ (1-z).re} ⊆ strip`
    have hball_sub : ∀ y : ℝ, closedBall ((σ : ℂ) + (y : ℂ) * Complex.I) r ⊆
        {z : ℂ | σ / 2 ≤ z.re ∧ (1 - σ) / 2 ≤ (1 - z).re} := by
      intro y z hz
      have hre : |z.re - σ| ≤ r := by
        have h1 := Complex.abs_re_le_norm (z - ((σ : ℂ) + (y : ℂ) * Complex.I))
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at h1
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        exact h1.trans hz
      have hr_le1 : r ≤ σ / 4 := by rw [hr_def]; linarith [min_le_left σ (1 - σ)]
      have hr_le2 : r ≤ (1 - σ) / 4 := by rw [hr_def]; linarith [min_le_right σ (1 - σ)]
      simp only [Set.mem_ofPred_eq, Complex.sub_re, Complex.one_re]
      constructor <;> linarith [(abs_le.mp hre).1, (abs_le.mp hre).2]
    have hderiv_bd : ∀ y : ℝ, ‖deriv (ceWg1Hat (-1) c) ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M_bd / r := fun y => by
      have hsub_strip : closedBall ((σ : ℂ) + (y : ℂ) * Complex.I) r ⊆ strip := fun z hz => by
        obtain ⟨h1, h2⟩ := hball_sub y hz
        simp only [Complex.sub_re, Complex.one_re] at h2
        exact ⟨by linarith, by linarith⟩
      have hdiff : DiffContOnCl ℂ (ceWg1Hat (-1) c) (ball ((σ : ℂ) + (y : ℂ) * Complex.I) r) :=
        ⟨hhol.mono ((subset_closure.trans closure_ball_subset_closedBall).trans hsub_strip),
          hhol.continuousOn.mono (closure_ball_subset_closedBall.trans hsub_strip)⟩
      have hsph : ∀ z ∈ sphere ((σ : ℂ) + (y : ℂ) * Complex.I) r, ‖ceWg1Hat (-1) c z‖ ≤ M_bd := fun z hz => by
        obtain ⟨h1, h2⟩ := hball_sub y (sphere_subset_closedBall hz)
        exact hpt hσ0 hσ1 h1 h2
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hdiff hsph
    -- Apply MVT to `y ↦ ceWg1Hat (-1) c (σ + i y)` on `uIcc 0 τ`
    let g : ℝ → ℂ := fun y => ceWg1Hat (-1) c ((σ : ℂ) + (y : ℂ) * Complex.I)
    have hgd : ∀ y : ℝ, HasDerivAt g (Complex.I * deriv (ceWg1Hat (-1) c) ((σ : ℂ) + (y : ℂ) * Complex.I)) y := fun y => by
      have hz_mem : (σ : ℂ) + (y : ℂ) * Complex.I ∈ strip := ⟨by simp [hσ0], by simp [hσ1]⟩
      have hopen : IsOpen strip := isOpen_lt continuous_const Complex.continuous_re |>.inter
        (isOpen_lt Complex.continuous_re continuous_const)
      have hda := (hhol.differentiableAt (hopen.mem_nhds hz_mem)).hasDerivAt
      have hlin : HasDerivAt (fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I) Complex.I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (σ : ℂ)
      have hcomp := (hda.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hlin
      refine hcomp.congr_deriv ?_
      change Complex.I * deriv (ceWg1Hat (-1) c) ((σ : ℂ) + (y : ℂ) * Complex.I) =
        Complex.I * deriv (ceWg1Hat (-1) c) ((σ : ℂ) + (y : ℂ) * Complex.I)
      rfl
    have hmvt : ‖g τ - g 0‖ ≤ (M_bd / r) * |τ| := by
      have hconv : Convex ℝ (Set.univ : Set ℝ) := convex_univ
      have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y _ => (hgd y).hasDerivWithinAt)
        (fun y _ => by rw [norm_mul, Complex.norm_I, one_mul]; exact hderiv_bd y)
        (Set.mem_univ (0 : ℝ)) (Set.mem_univ τ)
      simpa [sub_zero, Real.norm_eq_abs] using h
    have hg0 : g 0 = ceWg1Hat (-1) c (σ : ℂ) := by simp [g]
    rw [← hg0]
    refine hmvt.trans_eq ?_
    rw [hMbd_def, hr_def]; field_simp [hr0.ne']
  -- (3) `‖ceWg1Hat (-1) c 1‖ ≤ ceK`
  · unfold ceWg1Hat
    rw [norm_neg, sub_self, ctWg1K_ce_zero_re hc0 (-1), Complex.norm_real, Real.norm_of_nonneg (by have := ceK_pos; positivity)]
    have hpow : (1 / c + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by have h1c : (0 : ℝ) < 1 / c := one_div_pos.mpr hc0; linarith) (by norm_num)
    exact mul_le_of_le_one_right ceK_pos.le hpow
  -- (4) Step 2 origin variation `‖ceWg1Hat (-1) c (1 - iy/c) - ceWg1Hat (-1) c 1‖`
  · intro y hy
    set w : ℂ := ((y : ℂ) * Complex.I) / (c : ℂ) with hw_def
    have hsub1 : 1 - (1 - w) = w := by ring
    unfold ceWg1Hat
    rw [sub_self, hsub1, neg_sub_neg, norm_sub_rev, ctWg1K_ce_eq, ctWg1K_ce_eq, mul_zero]
    have hsplit : ctTg1 ((seedScale c : ℂ) * w) * ceR c w - ctTg1 0 * ceR c 0 =
        (ctTg1 ((seedScale c : ℂ) * w) - ctTg1 0) * ceR c w + ctTg1 0 * (ceR c w - ceR c 0) := by ring
    rw [hsplit]
    have hw_re : w.re = 0 := by rw [hw_def, Complex.div_ofReal_re]; simp
    have hsw_re : 0 ≤ ((seedScale c : ℂ) * w).re := by rw [Complex.re_ofReal_mul, hw_re, mul_zero]
    have hwn : ‖w‖ = |y| / c := by
      rw [hw_def, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hc0.le]
    have hT_diff : ‖ctTg1 ((seedScale c : ℂ) * w) - ctTg1 0‖ ≤ CH * ceCs ^ (1 / 2 : ℝ) * c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ) := by
      have h1 := hCH ((seedScale c : ℂ) * w) hsw_re
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold seedScale; positivity), hwn] at h1
      have hsc_pow : (seedScale c * (|y| / c)) ^ (1 / 2 : ℝ) =
          ceCs ^ (1 / 2 : ℝ) * c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ) := by
        have harg : seedScale c * (|y| / c) = (ceCs * c ^ (-(2 / 3 : ℝ))) * |y| := by
          unfold seedScale
          have hc_comb : c ^ (1 / 3 : ℝ) * c⁻¹ = c ^ (-(2 / 3 : ℝ)) := by
            rw [← Real.rpow_neg_one c, ← Real.rpow_add hc0]; congr 1; norm_num
          rw [div_eq_mul_inv]
          calc ceCs * c ^ (1 / 3 : ℝ) * (|y| * c⁻¹) = ceCs * (c ^ (1 / 3 : ℝ) * c⁻¹) * |y| := by ring
            _ = (ceCs * c ^ (-(2 / 3 : ℝ))) * |y| := by rw [hc_comb]
        rw [harg, Real.mul_rpow (by positivity) (abs_nonneg y), Real.mul_rpow hcs_pos.le (by positivity),
          ← Real.rpow_mul hc0.le, show -(2 / 3 : ℝ) * (1 / 2 : ℝ) = -(1 / 3 : ℝ) by norm_num]
      rw [hsc_pow] at h1
      linarith
    have hR_w : ‖ceR c w‖ ≤ CRu := by
      have h1 := hCRu hc0 w (by rw [hw_re]) (by rw [hw_re]; norm_num)
      have h2 : (1 + |w.im|) ^ (-(2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg w.im]) (by norm_num)
      exact h1.trans (mul_le_of_le_one_right hCRu0 h2)
    have hT0 : ‖ctTg1 0‖ ≤ BT := hBT 0 (by simp)
    have hR_diff : ‖ceR c w - ceR c 0‖ ≤ LR * (|y| / c) := hLR hc2 y hy
    calc ‖(ctTg1 ((seedScale c : ℂ) * w) - ctTg1 0) * ceR c w + ctTg1 0 * (ceR c w - ceR c 0)‖
        ≤ ‖ctTg1 ((seedScale c : ℂ) * w) - ctTg1 0‖ * ‖ceR c w‖ + ‖ctTg1 0‖ * ‖ceR c w - ceR c 0‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ (CH * ceCs ^ (1 / 2 : ℝ) * c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ)) * CRu + BT * (LR * (|y| / c)) :=
          add_le_add (mul_le_mul hT_diff hR_w (norm_nonneg _) (by positivity))
            (mul_le_mul hT0 hR_diff (norm_nonneg _) hBT0)
      _ = (CH * ceCs ^ (1 / 2 : ℝ) * CRu) * (c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ)) +
            (BT * LR) * (c⁻¹ * |y|) := by rw [div_eq_inv_mul]; ring
      _ ≤ C5_b * (c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ)) + C5_b * (c⁻¹ * |y|) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      _ = C5_b * (c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ) + c⁻¹ * |y|) := by ring
      _ ≤ C₅ * (c ^ (-(1 / 3 : ℝ)) * |y| ^ (1 / 2 : ℝ) + c⁻¹ * |y|) := by gcongr

end FormalResearch.SignUncertainty
