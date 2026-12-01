/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpWinMix
public import FormalResearch.SignUncertainty.FctWarpWinMuK

/-!
# Window symbol and `L`-difference bounds for `J`, `winMuMix`, `χ`, and `1 - χ` (`fct:warp-win`)

Leaf module combining `FctWarpWinJ0`, `FctWarpWinJ1`, and `FctWarpWinMix` to prove:
* `win_J_diff_and_bounds`: `J(L_hi) - J(L_lo) ∈ 𝒮^8_{10} (C c^{-2/3} (L_hi - L_lo))` and `J(L) ∈ 𝒮^8_0 C`;
* `win_muMix_diff_and_bounds`: `winMuMix(L_hi) - winMuMix(L_lo) ∈ 𝒮^8_{10} (C c^{-2/3} (L_hi - L_lo))`
  and `winMuMix(L) ∈ 𝒮^8_0 C`;
* `win_chi_diff_sym`: `χ_2 - χ_1 ∈ 𝒮^8_1 (C c^{-1/12} (L_hi - L_lo))` vanishing on `[0, fctUstar c]` and
  `[2.95 c^{1/12}, fctUc c]`;
* `win_one_sub_chi_sym20`: `1 - chiExt c V ∈ 𝒮^8_{20} ((|C_χ| + 1) c^{-5/3})`, vanishing on `[0, fctUstar c]`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Finset
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctPhiKill FormalResearch.SignUncertainty.FctSymA

namespace FormalResearch.SignUncertainty

/-! ### 1. `J(L)` window difference and `𝒮^8_0` bound -/

theorem win_J_diff_and_bounds {K4 Sw_ell : ℝ} (hK4 : 1 ≤ K4) (hSw : 1 ≤ Sw_ell) :
    ∃ (C_J C_d c₀ : ℝ), 0 ≤ C_J ∧ 0 ≤ C_d ∧ 10000 ≤ c₀ ∧ ∀ {ε c α L_lo L_hi : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) →
      0 ≤ concreteEll1 ε c L_lo → L_lo ≤ L_hi →
      concreteEll1 ε c L_hi ≤ Sw_ell * c ^ (-(1 / 6 : ℝ)) →
      let S := concreteBoxS K4 ε c
      let τ₁ := c ^ (-(1 / 4 : ℝ))
      let J := fun (L u : ℝ) => ((Jfun S.V fctH (τ₁ ^ 2) ((concreteEll1 ε c L, 1, α), fctInnerY c u) : ℝ) : ℂ)
      FctSymClsOn (Icc 0 (fctUc c)) 8 10 (C_d * c ^ (-(2 / 3 : ℝ)) * (L_hi - L_lo))
        (fun u => J L_hi u - J L_lo u) ∧
      FctSymClsOn (Icc 0 (fctUc c)) 8 0 C_J (J L_lo) ∧
      FctSymClsOn (Icc 0 (fctUc c)) 8 0 C_J (J L_hi) :=
  win_J_diff_and_boundsK .star hK4 hSw

theorem win_muMix_diff_and_bounds {K4 Sw_ell : ℝ} (hK4 : 1 ≤ K4) (hSw : 1 ≤ Sw_ell) :
    ∃ (C_μ C_d c₀ : ℝ), 0 ≤ C_μ ∧ 0 ≤ C_d ∧ 10000 ≤ c₀ ∧ ∀ {ε c α L1 L_lo L_hi : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) → |L1| ≤ 1 →
      0 ≤ concreteEll1 ε c L_lo → L_lo ≤ L_hi →
      concreteEll1 ε c L_hi ≤ Sw_ell * c ^ (-(1 / 6 : ℝ)) →
      FctSymClsOn (Icc 0 (fctUc c)) 8 10 (C_d * c ^ (-(2 / 3 : ℝ)) * (L_hi - L_lo))
        (fun u => winMuMix K4 ε c L1 L_hi α u - winMuMix K4 ε c L1 L_lo α u) ∧
      FctSymClsOn (Icc 0 (fctUc c)) 8 0 C_μ (winMuMix K4 ε c L1 L_lo α) ∧
      FctSymClsOn (Icc 0 (fctUc c)) 8 0 C_μ (winMuMix K4 ε c L1 L_hi α) :=
  win_muMix_diff_and_boundsK .star hK4 hSw

theorem win_chi_diff_sym {K4 Sw_ell : ℝ} (hK4 : 1 ≤ K4) (hSw : 1 ≤ Sw_ell) :
    ∃ (C_χd c₀ : ℝ), 0 ≤ C_χd ∧ 15000 ≤ c₀ ∧ ∀ {ε c α L_lo L_hi : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) →
      0 ≤ concreteEll1 ε c L_lo → L_lo ≤ L_hi →
      concreteEll1 ε c L_hi ≤ Sw_ell * c ^ (-(1 / 6 : ℝ)) →
      let V1 := concreteInnerV K4 ε c L_lo α
      let V2 := concreteInnerV K4 ε c L_hi α
      FctSymClsOn (Icc 0 (fctUc c)) 8 1 (C_χd * c ^ (-(1 / 12 : ℝ)) * (L_hi - L_lo))
        (fun u => ((fctInnerChi outerChiIn c V2 u - fctInnerChi outerChiIn c V1 u : ℝ) : ℂ)) ∧
      (∀ u ∈ Icc 0 (fctUstar c), ((fctInnerChi outerChiIn c V2 u - fctInnerChi outerChiIn c V1 u : ℝ) : ℂ) = 0) ∧
      (∀ u ∈ Icc (2.95 * c ^ ((1 : ℝ) / 12)) (fctUc c),
        ((fctInnerChi outerChiIn c V2 u - fctInnerChi outerChiIn c V1 u : ℝ) : ℂ) = 0) :=
  win_chi_diff_symK .star hK4 hSw

lemma win_one_sub_chi_sym20 {c B_χ : ℝ} {V : ℝ → ℝ} (hc1 : 1 ≤ c) (hB0 : 0 ≤ B_χ)
    (h1m : FctSymClsOn (Icc 0 (fctUc c)) 8 0 B_χ (fun u => ((1 - fctInnerChi outerChiIn c V u : ℝ) : ℂ)))
    (hzero : ∀ u ∈ Icc (2.95 * c ^ ((1 : ℝ) / 12)) (fctUc c), fctInnerChi outerChiIn c V u = 0)
    (hplat : ∀ u ∈ Icc 0 (fctUstar c), 1 - fctInnerChi outerChiIn c V u = 0) :
    FctSymCls 8 20 (max B_χ 1 * c ^ (-(5 / 3 : ℝ))) (fun u => 1 - chiExt c V u) ∧
    (∀ u ∈ Icc 0 (fctUstar c), (1 : ℂ) - chiExt c V u = 0) := by
  have hc0 : 0 < c := by linarith only [hc1]
  have hUc0 : 0 < fctUc c := fctUc_pos hc0
  have hDi : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hDu := uniqueDiffOn_Icc hUc0
  have huc : fctUstar c ≤ fctUc c := by
    dsimp only [fctUstar, fctUc]; linarith only [Real.rpow_pos_of_pos hc0 ((1 : ℝ) / 12)]
  have h0s : FctSymCls 8 0 (max B_χ 1) (fun u => 1 - chiExt c V u) :=
    one_sub_chiExt_symCls hc1 hB0 (h1m.mono_set Set.Subset.rfl hDu hDu) hzero
  have hz_ustar : ∀ u ∈ Icc 0 (fctUstar c), (1 : ℂ) - chiExt c V u = 0 := fun u hu => by
    have hcu : u ≤ fctUc c := hu.2.trans huc
    simp only [chiExt, extUc, hcu, ↓reduceIte]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, hplat u hu, Complex.ofReal_zero]
  have hderiv_zero : ∀ r : ℕ, ∀ u ∈ Ico (0 : ℝ) (fctUstar c),
      iteratedDerivWithin r (fun x => 1 - chiExt c V x) (Ici 0) u = 0 := by
    intro r
    induction r with
    | zero =>
      intro u hu
      rw [iteratedDerivWithin_zero]
      exact hz_ustar u ⟨hu.1, hu.2.le⟩
    | succ m ihm =>
      intro u hu
      rw [iteratedDerivWithin_succ]
      have hev : iteratedDerivWithin m (fun x => 1 - chiExt c V x) (Ici 0) =ᶠ[𝓝[Ici 0] u] (fun _ => (0 : ℂ)) := by
        filter_upwards [inter_mem_nhdsWithin (Ici 0) (isOpen_Iio.mem_nhds hu.2)] with x hx
        exact ihm x ⟨hx.1, hx.2⟩
      change derivWithin (iteratedDerivWithin m (fun x => 1 - chiExt c V x) (Ici 0)) (Ici 0) u = 0
      rw [hev.derivWithin_eq (ihm u hu),
        (hasDerivWithinAt_const u (Ici 0) (0 : ℂ)).derivWithin (hDi u (mem_Ici.mpr hu.1))]
  refine ⟨⟨h0s.1, fun r hr u hu => ?_⟩, hz_ustar⟩
  rcases lt_or_ge u (fctUstar c) with hlt | hge
  · have hu1 : 0 ≤ 1 + u := by linarith only [hu.out]
    rw [hderiv_zero r u ⟨hu.out, hlt⟩, norm_zero]
    positivity
  · have h12_pos : 0 < c ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hc0 _
    have h12_ge1 : (1 : ℝ) ≤ c ^ ((1 : ℝ) / 12) := Real.one_le_rpow hc1 (by norm_num)
    have hustar_le : c ^ ((1 : ℝ) / 12) ≤ 1 + u := by
      have : c ^ ((1 : ℝ) / 12) ≤ fctUstar c := by dsimp only [fctUstar]; linarith only [h12_pos]
      linarith only [this, hge]
    have hpow20 : (1 + u) ^ (0 - (r : ℝ)) ≤ c ^ (-(5 / 3 : ℝ)) * (1 + u) ^ (20 - (r : ℝ)) := by
      have hu1 : 0 < 1 + u := by linarith only [hu.out]
      have hsub : (0 - (r : ℝ)) = (-20 : ℝ) + (20 - (r : ℝ)) := by ring
      rw [hsub, Real.rpow_add hu1]
      have hneg20 : (1 + u) ^ (-20 : ℝ) ≤ c ^ (-(5 / 3 : ℝ)) := by
        calc (1 + u) ^ (-20 : ℝ) ≤ (c ^ ((1 : ℝ) / 12)) ^ (-20 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos h12_pos hustar_le (by norm_num)
          _ = c ^ (-(5 / 3 : ℝ)) := by rw [← Real.rpow_mul hc0.le]; norm_num
      exact mul_le_mul_of_nonneg_right hneg20 (Real.rpow_nonneg hu1.le _)
    calc ‖iteratedDerivWithin r (fun x => 1 - chiExt c V x) (Ici 0) u‖
        ≤ max B_χ 1 * (1 + u) ^ (0 - (r : ℝ)) := h0s.2 r hr u hu
      _ ≤ max B_χ 1 * (c ^ (-(5 / 3 : ℝ)) * (1 + u) ^ (20 - (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow20 (by positivity)
      _ = max B_χ 1 * c ^ (-(5 / 3 : ℝ)) * (1 + u) ^ (20 - (r : ℝ)) := by ring





/-- info: 'FormalResearch.SignUncertainty.win_J_diff_and_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_J_diff_and_bounds
/-- info: 'FormalResearch.SignUncertainty.win_muMix_diff_and_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_muMix_diff_and_bounds
/-- info: 'FormalResearch.SignUncertainty.win_chi_diff_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_chi_diff_sym
/-- info: 'FormalResearch.SignUncertainty.win_one_sub_chi_sym20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_one_sub_chi_sym20

end FormalResearch.SignUncertainty
