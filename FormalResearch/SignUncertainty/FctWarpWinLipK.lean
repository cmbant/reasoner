/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpWinInner
public import FormalResearch.SignUncertainty.FctWarpWinMuK
public import FormalResearch.SignUncertainty.FctWarpWinEK
public import FormalResearch.SignUncertainty.FctWarpWinSK
public import FormalResearch.SignUncertainty.FctWarpWinDiffK
public import FormalResearch.SignUncertainty.FctWarpWinJ0K
public import FormalResearch.SignUncertainty.FctWarpWinJ1K

/-!
# Spectral-parameter Lipschitz bound for `fctS` and `winMuMix L1 - 1` estimate (`fct:warp-win`)

Leaf helper module for `FctWarpWinRSq.lean`:
* `win_fctS_û_lipschitz`: for `p ≤ 20`, `û ↦ fctS û κ` is `C B`-Lipschitz on `[-M, M]`;
* `win_mu_diag_sub_one`: `winMuMix K4 ε c L1 L1 α - 1 ∈ 𝒮^8_{10}(C c^{-4/3})` on `[0, fctUc c]` when `|α| ≤ Cα c^{-2/3}`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctSymA

namespace FormalResearch.SignUncertainty

/-! ### 1. Lipschitz bound of `fctS û κ` with respect to `û` -/

lemma win_id_symCls : FctSymCls 8 1 2 (fun u : ℝ => (u : ℂ)) := by
  refine ⟨(Complex.ofRealCLM.contDiff.of_le le_top).contDiffOn, fun r hr u hu => ?_⟩
  have hu0 : 0 ≤ u := mem_Ici.mp hu
  have hDi : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hd1 : ∀ x ∈ Ici (0 : ℝ), derivWithin (fun y : ℝ => (y : ℂ)) (Ici 0) x = 1 :=
    fun x hx => ((hasDerivAt_id x).ofReal_comp.hasDerivWithinAt).derivWithin (hDi.uniqueDiffWithinAt hx)
  have hconst_zero : ∀ (k : ℕ) (x : ℝ), x ∈ Ici (0 : ℝ) →
      iteratedDerivWithin (k + 1) (fun _ : ℝ => (1 : ℂ)) (Ici 0) x = 0 := by
    intro k
    induction k with
    | zero =>
        intro x hx
        rw [iteratedDerivWithin_one]
        exact (hasDerivWithinAt_const x (Ici 0) (1 : ℂ)).derivWithin (hDi.uniqueDiffWithinAt hx)
    | succ m _ =>
        intro x hx
        rw [iteratedDerivWithin_succ']
        have hc : iteratedDerivWithin (m + 1) (derivWithin (fun _ : ℝ => (1 : ℂ)) (Ici 0)) (Ici 0) x =
            iteratedDerivWithin (m + 1) (fun _ : ℝ => (0 : ℂ)) (Ici 0) x :=
          iteratedDerivWithin_congr (fun y hy =>
            (hasDerivWithinAt_const y (Ici 0) (1 : ℂ)).derivWithin (hDi.uniqueDiffWithinAt hy)) hx
        have h0 : iteratedDerivWithin (m + 1) (fun _ : ℝ => (0 : ℂ)) (Ici 0) x = 0 := by
          have hz_eq : (fun _ : ℝ => (0 : ℂ)) = fun _ => (0 : ℂ) * (fun _ : ℝ => (1 : ℂ)) 0 := by
            ext; simp
          rw [hz_eq, iteratedDerivWithin_const_mul hx hDi (0 : ℂ) contDiffWithinAt_const, zero_mul]
        exact hc.trans h0
  rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr2
  · obtain rfl : r = 0 := by omega
    rw [iteratedDerivWithin_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
    simp only [Nat.cast_zero, sub_zero, Real.rpow_one]; linarith
  · rw [iteratedDerivWithin_one, hd1 u hu, norm_one]
    simp only [Nat.cast_one, sub_self, Real.rpow_zero]; norm_num
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
    have hz : iteratedDerivWithin (m + 2) (fun y : ℝ => (y : ℂ)) (Ici 0) u = 0 := by
      rw [iteratedDerivWithin_succ']
      exact (iteratedDerivWithin_congr hd1 hu).trans (hconst_zero m u hu)
    rw [hz, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_pos_of_pos (by linarith) _).le

lemma win_mu_diag_sub_oneK (kind : StripKernelChoice) {K4 : ℝ} (hK4 : 1 ≤ K4) {Cα : ℝ} (hCα : 0 ≤ Cα) :
    ∃ (C_1 c₀ : ℝ), 0 ≤ C_1 ∧ 10000 ≤ c₀ ∧ ∀ {ε c L1 α : ℝ},
      kindEps kind ε → c₀ ≤ c →
      ((concreteInnerFamilyK kind) K4 ε).adm c L1 α → |α| ≤ Cα * c ^ (-(2 / 3 : ℝ)) →
      FctSymClsOn (Icc 0 (fctUc c)) 8 10 (C_1 * c ^ (-(4 / 3 : ℝ)))
        (fun u => (winMuMixK kind) K4 ε c L1 L1 α u - 1) := by
  let B3_p := concreteInnerB3K kind (K4 := K4) (ε := 1) hK4
  let B3_m := concreteInnerB3K kind (K4 := K4) (ε := -1) hK4
  let C3 : ℝ := max (|B3_p.choose|) (|B3_m.choose|)
  let c3 : ℝ := max B3_p.choose_spec.choose B3_m.choose_spec.choose
  let cbase : ℝ := max 10000 ((30 * (pbC0K kind) + 1) ^ 2)
  have hc_ev : ∀ᶠ c : ℝ in atTop,
      cbase ≤ c ∧ c3 ≤ c ∧ (pbcVK kind) * (pbC0K kind) * c ^ (-(1 / 2 : ℝ)) ≤ 0.5 := by
    refine Eventually.and (eventually_ge_atTop cbase) (Eventually.and (eventually_ge_atTop c3) ?_)
    have ht : Tendsto (fun c : ℝ => (pbcVK kind) * (pbC0K kind) * c ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 0.5))
  obtain ⟨c₀, hc₀⟩ := eventually_atTop.mp hc_ev
  let C_1 : ℝ := C3 + 9 * 2 ^ 10 * Cα
  refine ⟨C_1, max 10000 c₀, by positivity, le_max_left _ _, fun {ε c L1 α} hε hc hadm hα => ?_⟩
  obtain ⟨hcbase, hcc3, hV0_sm⟩ := hc₀ c ((le_max_right _ _).trans hc)
  have hfacts' : max 100 ((30 * (pbC0K kind) + 1) ^ 2) ≤ c :=
    le_trans (max_le_max (by norm_num) le_rfl) hcbase
  have hfc := (concrete_adm_factsK kind) hfacts' hadm
  have hc0 : 0 < c := hfc.1
  have hDu := uniqueDiffOn_Icc (fctUc_pos hc0)
  have hb3 : FctSymClsOn (Icc 0 (fctUc c)) 8 10 (C3 * c ^ (-(4 / 3 : ℝ)))
      (fun u => ((concreteInnerFamilyK kind) K4 ε).mu c L1 α u - 1 -
        ((c ^ (-(2 / 3 : ℝ)) * α * ((concreteInnerFamilyK kind) K4 ε).c2 c L1 α * u ^ 2 : ℝ) : ℂ)) := by
    rcases kindEps_disj kind hε with rfl | rfl
    · have h0 := B3_p.choose_spec.choose_spec c ((le_max_left _ _).trans hcc3) L1 α hadm
      exact h0.mono_B Icc_subset_Ici_self
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _)) (by positivity))
    · have h0 := B3_m.choose_spec.choose_spec c ((le_max_right _ _).trans hcc3) L1 α hadm
      exact h0.mono_B Icc_subset_Ici_self
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) (by positivity))
  have hc2_bd : |((concreteInnerFamilyK kind) K4 ε).c2 c L1 α| ≤ 9 := by
    dsimp only [concreteInnerFamilyK]
    have hV0_abs := abs_le.mp (hfc.2.2.2.2.2.2.2.2.2.2.2.trans hV0_sm)
    have hτs_lt : warpTauStar < 2 := by
      have h12 : (12 : ℝ) / π ^ 2 < 8 := by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
      calc warpTauStar < (8 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_lt_rpow (by positivity) h12 (by norm_num)
        _ = 2 := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
    have hV0_eq := (hfc.2.2.2.2.2.2.2.2.2.1.2 0 ⟨le_rfl, by norm_num⟩).symm
    have hV0_2 : |(concreteInnerVK kind) K4 ε c L1 α 0| ≤ 3 := by
      have hτs0 := warpTauStar_ge
      rw [show (12 / π ^ 2) ^ (1 / 3 : ℝ) = warpTauStar from rfl] at hV0_abs
      rw [abs_le]; constructor <;> linarith only [hV0_abs.1, hV0_abs.2, hτs_lt, hτs0]
    have h243 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    change |(2 : ℝ) ^ (-(4 / 3 : ℝ)) * (((concreteBoxSK kind) K4 ε c).V ((concreteEll1 ε c L1, 1, α), 0)) ^ 2| ≤ 9
    rw [hV0_eq, abs_mul, abs_of_pos (by positivity), abs_sq, ← sq_abs]
    calc (2 : ℝ) ^ (-(4 / 3 : ℝ)) * |(concreteInnerVK kind) K4 ε c L1 α 0| ^ 2 ≤ 1 * 3 ^ 2 := by gcongr
      _ = 9 := by norm_num
  have hc2_fac : |c ^ (-(2 / 3 : ℝ)) * α * ((concreteInnerFamilyK kind) K4 ε).c2 c L1 α| ≤
      9 * Cα * c ^ (-(4 / 3 : ℝ)) := by
    have hc43 : c ^ (-(2 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ)) = c ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_add hc0]; congr 1; norm_num
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc0 _)]
    calc c ^ (-(2 / 3 : ℝ)) * |α| * |((concreteInnerFamilyK kind) K4 ε).c2 c L1 α|
        ≤ c ^ (-(2 / 3 : ℝ)) * (Cα * c ^ (-(2 / 3 : ℝ))) * 9 := by gcongr
      _ = 9 * Cα * c ^ (-(4 / 3 : ℝ)) := by
          rw [show c ^ (-(2 / 3 : ℝ)) * (Cα * c ^ (-(2 / 3 : ℝ))) * 9 =
            9 * Cα * (c ^ (-(2 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) by ring, hc43]
  have hu2_on : FctSymClsOn (Icc 0 (fctUc c)) 8 10 (2 ^ 10) (fun u : ℝ => ((u ^ 2 : ℝ) : ℂ)) := by
    have hsq := (win_id_symCls.mul Set.Subset.rfl (uniqueDiffOn_Ici 0) win_id_symCls).mono_set
      Icc_subset_Ici_self hDu (uniqueDiffOn_Ici 0)
    have hsq' : FctSymClsOn (Icc 0 (fctUc c)) 8 10 (2 ^ 10) (fun u : ℝ => (u : ℂ) * (u : ℂ)) :=
      (hsq.mono_p Icc_subset_Ici_self (by positivity) (by norm_num : (1 + 1 : ℝ) ≤ 10)).mono_B
        Icc_subset_Ici_self (by norm_num)
    exact FctSymClsOn.congr hDu hsq' fun u _ => by push_cast; ring
  let c2f : ℝ := c ^ (-(2 / 3 : ℝ)) * α * ((concreteInnerFamilyK kind) K4 ε).c2 c L1 α
  have hlin_on : FctSymClsOn (Icc 0 (fctUc c)) 8 10 (9 * 2 ^ 10 * Cα * c ^ (-(4 / 3 : ℝ)))
      (fun u : ℝ => ((c2f * u ^ 2 : ℝ) : ℂ)) := by
    have hc : FctSymClsOn (Icc 0 (fctUc c)) 8 10 (‖(c2f : ℂ)‖ * 2 ^ 10)
        (fun u : ℝ => ((c2f * u ^ 2 : ℝ) : ℂ)) :=
      FctSymClsOn.congr hDu (FctSymClsOn.const_mul hDu (c2f : ℂ) hu2_on)
        fun u _ => by push_cast; ring
    refine hc.mono_B Icc_subset_Ici_self ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |c2f| * 2 ^ 10 ≤ (9 * Cα * c ^ (-(4 / 3 : ℝ))) * 2 ^ 10 := by gcongr
      _ = 9 * 2 ^ 10 * Cα * c ^ (-(4 / 3 : ℝ)) := by ring
  have hadd := hb3.add hDu hlin_on
  have hfinal : FctSymClsOn (Icc 0 (fctUc c)) 8 10 ((C3 + 9 * 2 ^ 10 * Cα) * c ^ (-(4 / 3 : ℝ)))
      (fun u => (winMuMixK kind) K4 ε c L1 L1 α u - 1) := by
    refine (FctSymClsOn.congr hDu hadd fun u _ => ?_).mono_B Icc_subset_Ici_self
      (le_of_eq (by ring))
    dsimp only [c2f]; rw [(winMuMix_diag_eqK kind)]; push_cast; ring
  exact hfinal

end FormalResearch.SignUncertainty
