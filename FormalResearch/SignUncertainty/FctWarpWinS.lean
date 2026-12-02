/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpWinJ1
public import FormalResearch.SignUncertainty.FctInnerVJets
public import FormalResearch.SignUncertainty.FctWarpWinSK

/-!
# Window `fctS` parameter shift and `T_L - T_{L_1}` composition helpers (`fct:warp-win`)

Leaf helper module for `FctWarpWinInner.lean`:
* `win_fctS_shift`: `‖fctS b κ - fctS a κ‖ ≤ C B |b - a|` for `κ ∈ 𝒮^8_p(B)` (`0 ≤ p ≤ 13`, `|a|, |b| ≤ M`).
* `win_g_Y_sym_0`: `JC 8 [0, 3.6] g B_g → FctSymClsOn [0, U_c] 8 0 (C B_g) (fun u => g (Y(u)))`.
* `win_V_diff_sym`: `V_{L2}(Y(u)) - V_{L1}(Y(u)) ∈ 𝒮^8_0(C (L2 - L1))` and `T_{L2}(u) - T_{L1}(u) ∈ 𝒮^8_1(C c^{-1/3} (L2 - L1))`.
* `win_comp_T_diff_jc`: `g(T_2 u) - g(T_1 u) ∈ 𝒮^8_1(C C_{g'} c^{-1/3} D)` for smooth `g` on `(-R, R)`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctSymA

namespace FormalResearch.SignUncertainty

/-! ### 1. Parameter shift of `fctS` (`win_fctS_shift`) -/

private lemma win_fctSEps_hasDerivAt {ε p B : ℝ} (hε : 0 < ε) (hp0 : 0 ≤ p)
    {κ : ℝ → ℂ} (hκ : FctSymCls 8 p B κ) (w : ℝ) :
    HasDerivAt (fun w' : ℝ => fctSEps w' ε κ)
      (-Complex.I * fctSEps w ε (fun u => (u : ℂ) * κ u)) w := by
  have hB0 : 0 ≤ B := by
    have h0 := hκ.2 0 (by norm_num) 0 le_rfl
    rw [iteratedDerivWithin_zero, Nat.cast_zero, sub_zero, add_zero, Real.one_rpow, mul_one] at h0
    exact (norm_nonneg (κ 0)).trans h0
  set F : ℝ → ℝ → ℂ := fun w' u => fctRho u * Complex.exp (fctW w' ε u) * κ u with hF
  set F' : ℝ → ℝ → ℂ := fun w' u =>
    fctRho u * (Complex.exp (fctW w' ε u) * (-(Complex.I * (u : ℂ)))) * κ u with hF'
  set μ : Measure ℝ := volume.restrict (Ioi 0)
  have hκ_bd : ∀ u : ℝ, 0 < u → ‖κ u‖ ≤ B * (1 + u) ^ p := fun u hu => by
    have h0 := hκ.2 0 (by norm_num) u hu.le
    rw [iteratedDerivWithin_zero, Nat.cast_zero, sub_zero] at h0
    exact h0
  have hint_fn : ∀ (a : ℝ), -1 < a → IntegrableOn (fun x : ℝ => x ^ a * Real.exp (-ε * x ^ 2)) (Ioi 0) :=
    fun a ha => integrableOn_rpow_mul_exp_neg_mul_sq hε ha
  let hdom_fn : ℝ → ℝ := fun x =>
    B * 2 ^ p * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * x ^ 2) + x ^ (p - 1 / 2) * Real.exp (-ε * x ^ 2))
  let hdom_u_fn : ℝ → ℝ := fun x =>
    B * 2 ^ p * (x ^ (1 / 2 : ℝ) * Real.exp (-ε * x ^ 2) + x ^ (p + 1 / 2) * Real.exp (-ε * x ^ 2))
  have h1p_le : ∀ u : ℝ, 0 < u → (1 + u) ^ p ≤ 2 ^ p * (1 + u ^ p) := fun u hu => by
    by_cases hu1 : u ≤ 1
    · calc (1 + u) ^ p ≤ (1 + 1) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp0
        _ = 2 ^ p * 1 := by norm_num
        _ ≤ 2 ^ p * (1 + u ^ p) := by gcongr; exact le_add_of_nonneg_right (by positivity)
    · have hu1' : 1 ≤ u := le_of_not_ge hu1
      calc (1 + u) ^ p ≤ (u + u) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp0
        _ = 2 ^ p * u ^ p := by rw [← two_mul, Real.mul_rpow (by norm_num) hu.le]
        _ ≤ 2 ^ p * (1 + u ^ p) := by gcongr; linarith
  have hdom0 : Integrable hdom_fn μ := by
    dsimp only [hdom_fn]
    have hi1 := (hint_fn (-(1 / 2 : ℝ)) (by norm_num)).add (hint_fn (p - 1 / 2) (by linarith))
    convert hi1.const_mul (B * 2 ^ p) using 1
  have hdom1 : Integrable hdom_u_fn μ := by
    dsimp only [hdom_u_fn]
    have hi1 := (hint_fn (1 / 2 : ℝ) (by norm_num)).add (hint_fn (p + 1 / 2) (by linarith))
    convert hi1.const_mul (B * 2 ^ p) using 1
  have hcontF : ∀ w' : ℝ, ContinuousOn (F w') (Ioi 0) := fun w' =>
    (((contDiffOn_fctRho 0).continuousOn).mul (continuous_fctW w' ε).cexp.continuousOn).mul
      (hκ.1.continuousOn.mono Ioi_subset_Ici_self)
  have hcontF' : ∀ w' : ℝ, ContinuousOn (F' w') (Ioi 0) := fun w' =>
    (((contDiffOn_fctRho 0).continuousOn).mul
      (((continuous_fctW w' ε).cexp).mul (by fun_prop : Continuous fun u : ℝ => -(Complex.I * (u : ℂ)))).continuousOn).mul
      (hκ.1.continuousOn.mono Ioi_subset_Ici_self)
  have hmeasF : ∀ w' : ℝ, AEStronglyMeasurable (F w') μ := fun w' => (hcontF w').aestronglyMeasurable measurableSet_Ioi
  have hmeasF' : ∀ w' : ℝ, AEStronglyMeasurable (F' w') μ := fun w' => (hcontF' w').aestronglyMeasurable measurableSet_Ioi
  have hnormF_le : ∀ w' u : ℝ, 0 < u → ‖F w' u‖ ≤ hdom_fn u := fun w' u hu => by
    dsimp only [F, hdom_fn]
    rw [norm_mul, norm_mul, norm_fctRho hu, norm_exp_fctW]
    have hmul_e : u ^ (-(1 / 2 : ℝ)) * Real.exp (-(ε * u ^ 2)) * ‖κ u‖ ≤
        u ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * u ^ 2) * (B * (2 ^ p * (1 + u ^ p))) := by
      rw [show -(ε * u ^ 2) = -ε * u ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left ((hκ_bd u hu).trans (mul_le_mul_of_nonneg_left (h1p_le u hu) hB0)) (by positivity)
    refine hmul_e.trans_eq ?_
    have hp_eq : u ^ (-(1 / 2 : ℝ)) * u ^ p = u ^ (p - 1 / 2) := by
      rw [← Real.rpow_add hu]; congr 1; ring
    calc u ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * u ^ 2) * (B * (2 ^ p * (1 + u ^ p)))
        = B * 2 ^ p * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * u ^ 2) +
            (u ^ (-(1 / 2 : ℝ)) * u ^ p) * Real.exp (-ε * u ^ 2)) := by ring
      _ = _ := by rw [hp_eq]
  have hnormF'_le : ∀ w' u : ℝ, 0 < u → ‖F' w' u‖ ≤ hdom_u_fn u := fun w' u hu => by
    dsimp only [F', hdom_u_fn]
    rw [norm_mul, norm_mul, norm_mul, norm_fctRho hu, norm_exp_fctW, norm_neg, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
    have hmul_e : u ^ (-(1 / 2 : ℝ)) * (Real.exp (-(ε * u ^ 2)) * u) * ‖κ u‖ ≤
        u ^ (-(1 / 2 : ℝ)) * (Real.exp (-ε * u ^ 2) * u) * (B * (2 ^ p * (1 + u ^ p))) := by
      rw [show -(ε * u ^ 2) = -ε * u ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left ((hκ_bd u hu).trans (mul_le_mul_of_nonneg_left (h1p_le u hu) hB0)) (by positivity)
    refine hmul_e.trans_eq ?_
    have hu12 : u ^ (-(1 / 2 : ℝ)) * u = u ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add_one hu.ne']; congr 1; norm_num
    have hup12' : u ^ (1 / 2 : ℝ) * u ^ p = u ^ (p + 1 / 2) := by
      rw [← Real.rpow_add hu]; congr 1; ring
    calc u ^ (-(1 / 2 : ℝ)) * (Real.exp (-ε * u ^ 2) * u) * (B * (2 ^ p * (1 + u ^ p)))
        = B * 2 ^ p * ((u ^ (-(1 / 2 : ℝ)) * u) * Real.exp (-ε * u ^ 2) +
            (u ^ (-(1 / 2 : ℝ)) * u) * u ^ p * Real.exp (-ε * u ^ 2)) := by ring
      _ = _ := by rw [hu12, hup12']
  have hFint : Integrable (F w) μ :=
    Integrable.mono' hdom0 (hmeasF w) ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun u hu => hnormF_le w u hu))
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F') (x₀ := w)
    (bound := hdom_u_fn) (s := univ) univ_mem (Eventually.of_forall hmeasF) hFint (hmeasF' w)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu w' _ => hnormF'_le w' u hu))
    hdom1
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu w' _ =>
      (((hasDerivAt_fctW_û w' ε u).cexp).const_mul (fctRho u)).mul_const (κ u)))
  have e1 : (fun w' : ℝ => fctSEps w' ε κ) = fun w' =>
      Complex.exp (((-(π / 4) : ℝ) : ℂ) * Complex.I) * ∫ u, F w' u ∂μ := funext fun w' => fctSEps_eq w' ε κ
  have e2 : -Complex.I * fctSEps w ε (fun u => (u : ℂ) * κ u) =
      Complex.exp (((-(π / 4) : ℝ) : ℂ) * Complex.I) * ∫ u, F' w u ∂μ := by
    rw [fctSEps_eq]
    have hF'eq : ∀ u : ℝ, F' w u = -Complex.I * (fctRho u * Complex.exp (fctW w ε u) * ((u : ℂ) * κ u)) := by
      intro u; dsimp only [F']; ring
    simp_rw [hF'eq, integral_const_mul]; ring
  rw [e1, e2]
  exact hd.const_mul _

/-- Uniform shift bound for `fctS`: `‖fctS b κ - fctS a κ‖ ≤ C * B * |b - a|`
when `|a|, |b| ≤ M` (`M > 0`), `κ ∈ 𝒮^8_p(B)`, `0 ≤ p ≤ 22`. -/

theorem win_fctS_shift {M p : ℝ} (hM : 0 < M) (hp0 : 0 ≤ p) (hp22 : p ≤ 22) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b B : ℝ} {κ : ℝ → ℂ},
      |a| ≤ M → |b| ≤ M → 0 ≤ B → FctSymCls 8 p B κ →
      ‖fctS b κ - fctS a κ‖ ≤ C * B * |b - a| := by
  obtain ⟨C_u, hCu0, hCu⟩ := FctSymA.fctInnerSymbolsA_unif M 8 (p + 1) hM (by norm_num) (by push_cast; linarith)
  obtain ⟨_, _, hLim⟩ := FctSymA.fctInnerSymbolsA M 8 p hM (by norm_num) (by push_cast; linarith)
  refine ⟨C_u * 2 ^ 8, by positivity, fun {a b B κ} ha hb hB0 hκ => ?_⟩
  have hDi := uniqueDiffOn_Ici (0 : ℝ)
  have huκ : FctSymCls 8 (p + 1) (2 ^ 8 * B) (fun u => (u : ℂ) * κ u) :=
    (((id_symCls 8).mul Subset.rfl hDi hκ).mono_B Subset.rfl (le_of_eq (by ring))).mono_p
      Subset.rfl (by linarith) (le_of_eq (add_comm 1 p))
  have h_eps : ∀ ε ∈ Ioo (0 : ℝ) 1, ‖fctSEps b ε κ - fctSEps a ε κ‖ ≤ C_u * 2 ^ 8 * B * |b - a| := by
    intro ε hε
    have hder : ∀ w ∈ uIcc a b, HasDerivWithinAt (fun w' => fctSEps w' ε κ)
        (-Complex.I * fctSEps w ε (fun u => (u : ℂ) * κ u)) (uIcc a b) w := fun w _ =>
      (win_fctSEps_hasDerivAt hε.1 hp0 hκ w).hasDerivWithinAt
    have hbd : ∀ w ∈ uIcc a b,
        ‖-Complex.I * fctSEps w ε (fun u => (u : ℂ) * κ u)‖ ≤ C_u * (2 ^ 8 * B) := fun w hw => by
      have hwM : |w| ≤ M := by
        rcases mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
          constructor <;> linarith only [h1, h2, abs_le.mp ha, abs_le.mp hb]
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact hCu w (2 ^ 8 * B) _ hwM (by positivity) huκ ε hε
    have hmv := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs] at hmv
    calc ‖fctSEps b ε κ - fctSEps a ε κ‖
        ≤ C_u * (2 ^ 8 * B) * |b - a| := hmv
      _ = C_u * 2 ^ 8 * B * |b - a| := by ring
  obtain ⟨La, hLa⟩ := (hLim a B κ ha hB0 hκ).1
  obtain ⟨Lb, hLb⟩ := (hLim b B κ hb hB0 hκ).1
  have hta : Tendsto (fun ε : ℝ => fctSEps a ε κ) (𝓝[>] 0) (𝓝 (fctS a κ)) := by
    rw [hLa.fctS_eq]; exact hLa
  have htb : Tendsto (fun ε : ℝ => fctSEps b ε κ) (𝓝[>] 0) (𝓝 (fctS b κ)) := by
    rw [hLb.fctS_eq]; exact hLb
  have htn : Tendsto (fun ε : ℝ => ‖fctSEps b ε κ - fctSEps a ε κ‖) (𝓝[>] 0) (𝓝 ‖fctS b κ - fctS a κ‖) :=
    (htb.sub hta).norm
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  exact le_of_tendsto htn (mem_of_superset hmem h_eps)

/-! ### 2. Weight-0 composition with `fctInnerY c` (`win_g_Y_sym_0`) -/


lemma win_g_Y_sym_0 {c B_g : ℝ} (hc1 : 1 ≤ c) (hBg0 : 0 ≤ B_g)
    {g : ℝ → ℝ} (hg : JC 8 (Icc (0 : ℝ) 3.5) g B_g) :
    FctSymClsOn (Icc 0 (fctUc c)) 8 0 ((Nat.factorial 8 : ℝ) * 32 ^ 8 * B_g)
      (fun u => ((g (fctInnerY c u) : ℝ) : ℂ)) :=
  win_g_Y_sym_0K .star hc1 hBg0 hg

theorem win_V_diff_sym {K4 Sw_ell : ℝ} (hK4 : 1 ≤ K4) (_hSw : 1 ≤ Sw_ell) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 32 ^ 4 ≤ c₀ ∧ ∀ {ε c α L_lo L_hi : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) →
      0 ≤ concreteEll1 ε c L_lo → L_lo ≤ L_hi →
      concreteEll1 ε c L_hi ≤ Sw_ell * c ^ (-(1 / 6 : ℝ)) →
      let S := concreteBoxS K4 ε c
      let ell1 := concreteEll1 ε c L_lo
      let ell2 := concreteEll1 ε c L_hi
      let V1 : ℝ → ℝ := fun Y => S.V ((ell1, 1, α), Y)
      let V2 : ℝ → ℝ := fun Y => S.V ((ell2, 1, α), Y)
      FctSymClsOn (Icc 0 (fctUc c)) 8 0 (C * (L_hi - L_lo))
        (fun u => ((V2 (fctInnerY c u) - V1 (fctInnerY c u) : ℝ) : ℂ)) ∧
      FctSymClsOn (Icc 0 (fctUc c)) 8 1 (C * c ^ (-(1 / 3 : ℝ)) * (L_hi - L_lo))
        (fun u => ((fctInnerT c V2 u - fctInnerT c V1 u : ℝ) : ℂ)) :=
  win_V_diff_symK .star hK4 _hSw

/-- info: 'FormalResearch.SignUncertainty.win_fctS_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_fctS_shift
/-- info: 'FormalResearch.SignUncertainty.win_g_Y_sym_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_g_Y_sym_0
/-- info: 'FormalResearch.SignUncertainty.win_V_diff_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_V_diff_sym
/-- info: 'FormalResearch.SignUncertainty.win_comp_T_diff_jc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_comp_T_diff_jc

end FormalResearch.SignUncertainty
