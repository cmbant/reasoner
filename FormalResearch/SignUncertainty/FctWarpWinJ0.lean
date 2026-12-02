/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpSqOuter
public import FormalResearch.SignUncertainty.FctWarpSolve
public import FormalResearch.SignUncertainty.FctWarpWinJ0K

/-!
# Window `J₀ - 1` and `L`-difference symbol bounds (`fct:warp-win`)

Leaf helper module for `FctWarpWinInner.lean` and `FctWarpAsympWin.lean`:
* `win_dJ_comp_Y_sym`: generalized `Y(u) = 2^{-4/3} c^{-1/6} u²` chain rule on `[0, U_c]` for `max(y, M_A c^{-1/6})^{m - k}` (`m ≤ 4`).
* `win_Q_w_sym_of_jc`: composes a `JC 8` function on `(-1/10, 1)` with `w(u) = lam * fctInnerY c u` into `𝒮^8_0`.
* `win_J0_sub_one_and_diff`: on `[0, Sw_ell c^{-1/6}]`, `J₀(q₀(ell₂), Y(u)) - 1 ∈ 𝒮^{10}(C c^{-4/3})` and
  `J₀(q₀(ell₂), Y(u)) - J₀(q₀(ell₁), Y(u)) ∈ 𝒮^{10}(C c^{-7/6} (ell₂ - ell₁))`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff BigOperators
open FormalResearch.CohnElkies FormalResearch.Special FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.FctMoment
open FormalResearch.SignUncertainty.FctSymA FormalResearch.SignUncertainty.CtCfu

namespace FormalResearch.SignUncertainty

/-! ### 1. Generalized `Y(u)` composition and `w(u)` composition helpers -/

lemma win_dJ_comp_Y_sym {c B M_A : ℝ} {m : ℕ} (hc : 100 ≤ c) (hB : 0 ≤ B) (hMA : 8 ≤ M_A) (hm : m ≤ 4)
    {g : ℝ → ℝ} (hg_cd : ContDiffOn ℝ 8 g Yint)
    (hg_bd : ∀ k : ℕ, k ≤ 8 → ∀ y ∈ Yint, 0 ≤ y →
      |iteratedDeriv k g y| ≤ B * max y (M_A * c ^ (-(1 / 6 : ℝ))) ^ (m - k)) :
    FctSymClsOn (Icc 0 (fctUc c)) 8 8
      ((Nat.factorial 8 : ℝ) * 16 ^ 8 * M_A ^ 4 * 100 ^ 8 * B * c ^ (-((m : ℝ) / 6)))
      (fun u => ((g (fctInnerY c u) : ℝ) : ℂ)) := by
  have hc0 : 0 < c := by linarith
  have hUc0 : 0 < fctUc c := fctUc_pos hc0
  have hDu := uniqueDiffOn_Icc hUc0
  have hY_cd : ContDiff ℝ 8 (fctInnerY c) := by unfold fctInnerY; fun_prop
  have hcd_real : ContDiffOn ℝ 8 (fun u => g (fctInnerY c u)) (Icc 0 (fctUc c)) := by
    refine hg_cd.comp hY_cd.contDiffOn fun u hu => ?_
    have h35 := fctInnerY_mem_35 (by linarith) hu
    exact ⟨by linarith [h35.1], by linarith [h35.2]⟩
  have hgY_cd : ContDiffOn ℝ 8 (fun u => ((g (fctInnerY c u) : ℝ) : ℂ)) (Icc 0 (fctUc c)) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hcd_real
  refine ⟨hgY_cd, fun r hr u₀ hu₀ => ?_⟩
  rw [iteratedDerivWithin_ofReal_cast hDu hcd_real hr u₀ hu₀, Complex.norm_real, Real.norm_eq_abs]
  let r₀ : ℝ := (1 + u₀) / 100
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [hu₀.1]
  let L₀ : ℝ := c ^ (-(1 / 6 : ℝ)) * (1 + u₀) ^ 2
  have h1u_pos : 0 < 1 + u₀ := by linarith [hu₀.1]
  have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; positivity
  have hL₀_16 : L₀ ≤ 16 := by
    have hsq : (1 + u₀) ^ 2 ≤ 16 * c ^ ((1 : ℝ) / 6) := by
      have hu_b : 1 + u₀ ≤ 4 * c ^ ((1 : ℝ) / 12) := by
        have hc12 : 1 ≤ c ^ ((1 : ℝ) / 12) := Real.one_le_rpow (by linarith) (by norm_num)
        have hu2 : u₀ ≤ 2.96 * c ^ ((1 : ℝ) / 12) := hu₀.2
        linarith only [hc12, hu2]
      calc (1 + u₀) ^ 2 ≤ (4 * c ^ ((1 : ℝ) / 12)) ^ 2 := pow_le_pow_left₀ h1u_pos.le hu_b 2
        _ = 16 * (c ^ ((1 : ℝ) / 12)) ^ 2 := by ring
        _ = 16 * c ^ ((1 : ℝ) / 6) := by
            rw [← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc0.le]; norm_num
    have hprod : c ^ (-(1 / 6 : ℝ)) * c ^ ((1 : ℝ) / 6) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    calc L₀ = c ^ (-(1 / 6 : ℝ)) * (1 + u₀) ^ 2 := rfl
      _ ≤ c ^ (-(1 / 6 : ℝ)) * (16 * c ^ ((1 : ℝ) / 6)) := by gcongr
      _ = 16 * (c ^ (-(1 / 6 : ℝ)) * c ^ ((1 : ℝ) / 6)) := by ring
      _ = 16 := by rw [hprod, mul_one]
  have hY35 := fctInnerY_mem_35 (by linarith) hu₀
  have hY_le_L0 : fctInnerY c u₀ ≤ L₀ := by
    have h243 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hsq : u₀ ^ 2 ≤ (1 + u₀) ^ 2 := pow_le_pow_left₀ hu₀.1 (by linarith) 2
    unfold fctInnerY
    calc 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * u₀ ^ 2
        ≤ 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * (1 + u₀) ^ 2 := by gcongr
      _ ≤ 1 * (c ^ (-(1 / 6 : ℝ)) * (1 + u₀) ^ 2) := by rw [mul_assoc]; gcongr
      _ = L₀ := one_mul L₀
  have hY_map : ∀ t ∈ Ioo (-1 : ℝ) 1,
      fctInnerY c (u₀ + r₀ * t) ∈ Yint ∧ 0 ≤ fctInnerY c (u₀ + r₀ * t) := fun t ht => by
    have hy0 : 0 ≤ fctInnerY c (u₀ + r₀ * t) := by unfold fctInnerY; positivity
    have hc12 : 1 ≤ c ^ ((1 : ℝ) / 12) := Real.one_le_rpow (by linarith) (by norm_num)
    have h1 : |u₀ + r₀ * t| ≤ 3 * c ^ ((1 : ℝ) / 12) := by
      have hu2 : u₀ ≤ 2.96 * c ^ ((1 : ℝ) / 12) := hu₀.2
      calc |u₀ + r₀ * t| ≤ u₀ + r₀ := by
            rw [abs_le]; constructor <;> nlinarith [hu₀.1, ht.1, ht.2, hr₀_pos.le]
        _ = 1.01 * u₀ + 0.01 := by dsimp only [r₀]; ring
        _ ≤ 1.01 * (2.96 * c ^ ((1 : ℝ) / 12)) + 0.01 * c ^ ((1 : ℝ) / 12) := by nlinarith [hc12]
        _ ≤ 3 * c ^ ((1 : ℝ) / 12) := by linarith
    have hu_sq : (u₀ + r₀ * t) ^ 2 ≤ 9 * c ^ ((1 : ℝ) / 6) := by
      calc (u₀ + r₀ * t) ^ 2 = |u₀ + r₀ * t| ^ 2 := (sq_abs _).symm
        _ ≤ (3 * c ^ ((1 : ℝ) / 12)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 9 * c ^ ((1 : ℝ) / 6) := by
            rw [mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc0.le]; norm_num
    have hprod : c ^ (-(1 / 6 : ℝ)) * c ^ ((1 : ℝ) / 6) = 1 := by
      rw [← Real.rpow_add hc0]; norm_num
    have hy36 : fctInnerY c (u₀ + r₀ * t) < 3.6 := by
      have hm43 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≤ 0.3969 := fctB2_two_rpow_neg43_le
      unfold fctInnerY
      calc 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * (u₀ + r₀ * t) ^ 2
          ≤ 2 ^ (-(4 / 3 : ℝ)) * c ^ (-(1 / 6 : ℝ)) * (9 * c ^ ((1 : ℝ) / 6)) := by gcongr
        _ = 2 ^ (-(4 / 3 : ℝ)) * 9 := by
            calc _ = 2 ^ (-(4 / 3 : ℝ)) * 9 * (c ^ (-(1 / 6 : ℝ)) * c ^ ((1 : ℝ) / 6)) := by ring
              _ = _ := by rw [hprod, mul_one]
        _ ≤ 0.3969 * 9 := by gcongr
        _ < 3.6 := by norm_num
    exact ⟨⟨by linarith, by linarith⟩, hy0⟩
  let htilde : ℝ → ℝ := fun t => (fctInnerY c (u₀ + r₀ * t) - fctInnerY c u₀) / L₀
  let gtilde : ℝ → ℝ := fun s => g (fctInnerY c u₀ + L₀ * s)
  have hht_cd : ContDiff ℝ ⊤ htilde := by dsimp only [htilde, fctInnerY]; fun_prop
  have hht_range : ∀ t ∈ Ioo (-1 : ℝ) 1, |htilde t| ≤ 1 := fun t ht => by
    have h243 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hdiff : htilde t = 2 ^ (-(4 / 3 : ℝ)) * (2 * u₀ * r₀ * t + r₀ ^ 2 * t ^ 2) / (1 + u₀) ^ 2 := by
      dsimp only [htilde, fctInnerY, L₀]
      have hne : c ^ (-(1 / 6 : ℝ)) ≠ 0 := by positivity
      field_simp [hne, hL₀_pos.ne']; ring
    rw [hdiff, abs_div, abs_of_pos (sq_pos_of_pos h1u_pos),
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (-(4 / 3 : ℝ)))]
    have hnum : |2 * u₀ * r₀ * t + r₀ ^ 2 * t ^ 2| ≤ (1 + u₀) ^ 2 := by
      have ha1 : |2 * u₀ * r₀ * t| ≤ 2 * u₀ * r₀ := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hu₀.1) hr₀_pos.le)]
        exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg zero_le_two hu₀.1) hr₀_pos.le) (abs_lt.mpr ht).le
      have ha2 : |r₀ ^ 2 * t ^ 2| ≤ r₀ ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_sq]
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        exact mul_le_of_le_one_right (sq_nonneg r₀) ht2
      exact ((abs_add_le _ _).trans (add_le_add ha1 ha2)).trans (by dsimp only [r₀]; nlinarith [hu₀.1])
    rw [div_le_one (sq_pos_of_pos h1u_pos)]
    calc (2 : ℝ) ^ (-(4 / 3 : ℝ)) * |2 * u₀ * r₀ * t + r₀ ^ 2 * t ^ 2|
        ≤ 1 * (1 + u₀) ^ 2 := mul_le_mul h243 hnum (abs_nonneg _) zero_le_one
      _ = (1 + u₀) ^ 2 := one_mul _
  have hht_jb : JB 8 (Ioo (-1 : ℝ) 1) htilde 1 := by
    have ha_coeff : ∀ t : ℝ, htilde t = (2 ^ (-(4 / 3 : ℝ)) / (1 + u₀) ^ 2) *
        (2 * u₀ * r₀ * t + r₀ ^ 2 * t ^ 2) := fun t => by
      dsimp only [htilde, fctInnerY, L₀]
      have hne : c ^ (-(1 / 6 : ℝ)) ≠ 0 := by positivity
      have hLne : c ^ (-(1 / 6 : ℝ)) * (1 + u₀) ^ 2 ≠ 0 := by positivity
      field_simp [hne, hLne]; ring
    have hd1fn : iteratedDeriv 1 htilde = fun s =>
        (2 ^ (-(4 / 3 : ℝ)) / (1 + u₀) ^ 2) * (2 * u₀ * r₀ + 2 * r₀ ^ 2 * s) := funext fun s => by
      have hfun : htilde = fun w => (2 ^ (-(4 / 3 : ℝ)) / (1 + u₀) ^ 2) * (2 * u₀ * r₀ * w + r₀ ^ 2 * w ^ 2) :=
        funext ha_coeff
      rw [hfun, iteratedDeriv_one, deriv_const_mul _ (by fun_prop)]
      have hd : HasDerivAt (fun w => 2 * u₀ * r₀ * w + r₀ ^ 2 * w ^ 2) (2 * u₀ * r₀ + 2 * r₀ ^ 2 * s) s :=
        (((hasDerivAt_id s).const_mul (2 * u₀ * r₀)).add ((hasDerivAt_pow 2 s).const_mul (r₀ ^ 2))).congr_deriv (by ring)
      rw [hd.deriv]
    have hd2fn : iteratedDeriv 2 htilde = fun _ => (2 ^ (-(4 / 3 : ℝ)) / (1 + u₀) ^ 2) * (2 * r₀ ^ 2) := funext fun z => by
      rw [iteratedDeriv_succ, hd1fn, deriv_const_mul _ (by fun_prop)]
      have hd : HasDerivAt (fun s => 2 * u₀ * r₀ + 2 * r₀ ^ 2 * s) (2 * r₀ ^ 2) z :=
        ((hasDerivAt_const z (2 * u₀ * r₀)).add ((hasDerivAt_id z).const_mul (2 * r₀ ^ 2))).congr_deriv (by ring)
      rw [hd.deriv]
    have h0_ge3 : ∀ m0 : ℕ, iteratedDeriv (m0 + 3) htilde = 0 := by
      intro m0
      induction m0 with
      | zero => rw [iteratedDeriv_succ, hd2fn]; ext; simp
      | succ m0 ih => rw [show m0 + 1 + 3 = (m0 + 3) + 1 by omega, iteratedDeriv_succ, ih]; simp
    intro k hk t ht
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_of_isOpen isOpen_Ioo ht, Real.norm_eq_abs]
    have h243 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | _
    · have : k = 0 := by omega
      subst this; simpa only [iteratedDeriv_zero] using hht_range t ht
    · subst hk1; rw [hd1fn, abs_mul, abs_div, abs_of_nonneg (by positivity), abs_of_pos (sq_pos_of_pos h1u_pos)]
      have hnum : |2 * u₀ * r₀ + 2 * r₀ ^ 2 * t| ≤ (1 + u₀) ^ 2 := by
        have ha1 : |2 * u₀ * r₀| ≤ 2 * u₀ * r₀ := (abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hu₀.1) hr₀_pos.le)).le
        have ha2 : |2 * r₀ ^ 2 * t| ≤ 2 * r₀ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (abs_lt.mpr ht).le
        exact ((abs_add_le _ _).trans (add_le_add ha1 ha2)).trans (by dsimp only [r₀]; nlinarith [hu₀.1])
      rw [div_mul_eq_mul_div, div_le_one (sq_pos_of_pos h1u_pos)]
      calc (2 : ℝ) ^ (-(4 / 3 : ℝ)) * |2 * u₀ * r₀ + 2 * r₀ ^ 2 * t| ≤ 1 * (1 + u₀) ^ 2 := by gcongr
        _ = (1 + u₀) ^ 2 := one_mul _
    · rcases Nat.lt_trichotomy k 2 with _ | hk2 | _
      · omega
      · subst hk2; rw [hd2fn, abs_mul, abs_div, abs_of_nonneg (by positivity), abs_of_pos (sq_pos_of_pos h1u_pos)]
        have hnum : |2 * r₀ ^ 2| ≤ (1 + u₀) ^ 2 := by
          rw [abs_of_nonneg (by positivity)]; dsimp only [r₀]; nlinarith [hu₀.1]
        rw [div_mul_eq_mul_div, div_le_one (sq_pos_of_pos h1u_pos)]
        calc (2 : ℝ) ^ (-(4 / 3 : ℝ)) * |2 * r₀ ^ 2| ≤ 1 * (1 + u₀) ^ 2 := by gcongr
          _ = (1 + u₀) ^ 2 := one_mul _
      · obtain ⟨m0, rfl⟩ : ∃ m0, k = m0 + 3 := ⟨k - 3, by omega⟩
        rw [h0_ge3 m0, Pi.zero_apply, abs_zero]; exact zero_le_one
  let a_lo : ℝ := max (-1.5 : ℝ) (-fctInnerY c u₀ / L₀)
  let b_hi : ℝ := min (1.5 : ℝ) ((3.6 - fctInnerY c u₀) / L₀)
  have hT_u : UniqueDiffOn ℝ (Ico a_lo b_hi) := uniqueDiffOn_Ico a_lo b_hi
  have hT_map : ∀ s ∈ Ico a_lo b_hi, fctInnerY c u₀ + L₀ * s ∈ Yint ∧ 0 ≤ fctInnerY c u₀ + L₀ * s := fun s hs => by
    have hs_lo : -fctInnerY c u₀ / L₀ ≤ s := (le_max_right _ _).trans hs.1
    have hs_hi : s < (3.6 - fctInnerY c u₀) / L₀ := lt_of_lt_of_le hs.2 (min_le_right _ _)
    have hy0 : 0 ≤ fctInnerY c u₀ + L₀ * s := by have := (div_le_iff₀ hL₀_pos).mp hs_lo; linarith
    have hy36 : fctInnerY c u₀ + L₀ * s < 3.6 := by have := (lt_div_iff₀ hL₀_pos).mp hs_hi; linarith
    exact ⟨⟨by linarith, by linarith⟩, hy0⟩
  have hht_maps : MapsTo htilde (Ioo (-1 : ℝ) 1) (Ico a_lo b_hi) := fun t ht => by
    obtain ⟨hyY, _⟩ := hY_map t ht
    have hbd := abs_le.mp (hht_range t ht)
    refine ⟨max_le (by linarith [hbd.1]) ?_, lt_min (by linarith [hbd.2]) ?_⟩
    · rw [div_le_iff₀ hL₀_pos]; dsimp only [htilde]; rw [div_mul_cancel₀ _ hL₀_pos.ne']; linarith
    · rw [lt_div_iff₀ hL₀_pos]; dsimp only [htilde]; rw [div_mul_cancel₀ _ hL₀_pos.ne']; linarith [hyY.2]
  have hg_cd_m : ∀ (k0 : ℕ), k0 ≤ 8 → ContDiffOn ℝ ((8 - k0 : ℕ) : WithTop ℕ∞) (iteratedDeriv k0 g) Yint := by
    intro k0
    induction k0 with
    | zero => intro _; simpa using hg_cd
    | succ k0 ih =>
      intro hk0
      have hprev := ih (Nat.le_of_succ_le hk0)
      have hsplit : ((8 - k0 : ℕ) : WithTop ℕ∞) = (((8 - (k0 + 1) : ℕ) : ℕ∞) + 1 : ℕ∞) := by
        have hn : 8 - k0 = (8 - (k0 + 1)) + 1 := by omega
        rw [hn]; push_cast; rfl
      rw [hsplit] at hprev
      have hd := hprev.derivWithin (m := ((8 - (k0 + 1) : ℕ) : ℕ∞)) isOpen_Ioo.uniqueDiffOn
        (by rw [← WithTop.coe_one, ← WithTop.coe_add])
      have hcongr : EqOn (derivWithin (iteratedDeriv k0 g) Yint) (iteratedDeriv (k0 + 1) g) Yint :=
        fun z hz => by rw [iteratedDeriv_succ, derivWithin_of_isOpen isOpen_Ioo hz]
      exact (hd.congr fun z hz => (hcongr hz).symm).of_le (by norm_cast)
  have hgt_jc : JC 8 (Ico a_lo b_hi) gtilde (B * (16 ^ 8 * M_A ^ 4) * L₀ ^ m) := by
    have hgt_cd : ContDiffOn ℝ 8 gtilde (Ico a_lo b_hi) :=
      hg_cd.comp (by fun_prop) fun s hs => (hT_map s hs).1
    refine ⟨hgt_cd, fun k hk s hs => ?_⟩
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs]
    have haff_eq : gtilde = fun w => g (L₀ * w + fctInnerY c u₀) := by ext w; dsimp only [gtilde]; rw [add_comm]
    have hd_lin : ∀ (k0 : ℕ), k0 ≤ 8 → ∀ z ∈ Ico a_lo b_hi,
        iteratedDerivWithin k0 (fun w => g (L₀ * w + fctInnerY c u₀)) (Ico a_lo b_hi) z =
          L₀ ^ k0 * iteratedDeriv k0 g (L₀ * z + fctInnerY c u₀) := by
      intro k0
      induction k0 with
      | zero => intro _ z _; simp
      | succ k0 ih =>
        intro hk0 z hz
        have hcongr : EqOn (iteratedDerivWithin k0 (fun w => g (L₀ * w + fctInnerY c u₀)) (Ico a_lo b_hi))
            (fun w => L₀ ^ k0 * iteratedDeriv k0 g (L₀ * w + fctInnerY c u₀)) (Ico a_lo b_hi) :=
          fun w hw => ih (Nat.le_of_succ_le hk0) w hw
        rw [iteratedDerivWithin_succ, derivWithin_congr hcongr (hcongr hz)]
        have hz_in : L₀ * z + fctInnerY c u₀ ∈ Yint := by simpa [add_comm] using (hT_map z hz).1
        have hdg : ContDiffAt ℝ 1 (iteratedDeriv k0 g) (L₀ * z + fctInnerY c u₀) :=
          ((hg_cd_m k0 (Nat.le_of_succ_le hk0)).contDiffAt (isOpen_Ioo.mem_nhds hz_in)).of_le
            (by exact_mod_cast (by omega : 1 ≤ 8 - k0))
        have hda : HasDerivAt (fun w => L₀ ^ k0 * iteratedDeriv k0 g (L₀ * w + fctInnerY c u₀))
            (L₀ ^ k0 * (iteratedDeriv (k0 + 1) g (L₀ * z + fctInnerY c u₀) * L₀)) z := by
          have h1 : HasDerivAt (iteratedDeriv k0 g) (iteratedDeriv (k0 + 1) g (L₀ * z + fctInnerY c u₀))
              (L₀ * z + fctInnerY c u₀) := by
            rw [iteratedDeriv_succ]; exact (hdg.differentiableAt (by norm_num)).hasDerivAt
          have h2 : HasDerivAt (fun w : ℝ => L₀ * w + fctInnerY c u₀) L₀ z := by
            simpa using ((hasDerivAt_id z).const_mul L₀).add_const (fctInnerY c u₀)
          exact (HasDerivAt.comp z h1 h2).const_mul (L₀ ^ k0)
        rw [hda.hasDerivWithinAt.derivWithin (hT_u z hz)]; ring
    rw [haff_eq, hd_lin k hk s hs, abs_mul, abs_pow, abs_of_pos hL₀_pos]
    obtain ⟨hy_int, _⟩ := hT_map s hs
    have hgb := hg_bd k hk (L₀ * s + fctInnerY c u₀) (by simpa [add_comm] using hy_int) (by linarith)
    have hs_15 : s ≤ 1.5 := (lt_of_lt_of_le hs.2 (min_le_left _ _)).le
    have hy_le : L₀ * s + fctInnerY c u₀ ≤ M_A * L₀ := by
      have hLs : L₀ * s ≤ L₀ * 1.5 := mul_le_mul_of_nonneg_left hs_15 hL₀_pos.le
      nlinarith [hY_le_L0, hL₀_pos, hMA]
    have hMAc : M_A * c ^ (-(1 / 6 : ℝ)) ≤ M_A * L₀ := by
      have h1u : 1 ≤ (1 + u₀) ^ 2 := by nlinarith [hu₀.1]
      dsimp only [L₀]; nlinarith [show (0 : ℝ) < c ^ (-(1 / 6 : ℝ)) by positivity, hMA]
    have hmax_le : max (L₀ * s + fctInnerY c u₀) (M_A * c ^ (-(1 / 6 : ℝ))) ≤ M_A * L₀ :=
      max_le hy_le hMAc
    have hMA_pow : M_A ^ (m - k) ≤ M_A ^ 4 := pow_le_pow_right₀ (by linarith) (by omega)
    have hMA4_ge1 : (1 : ℝ) ≤ M_A ^ 4 := one_le_pow₀ (by linarith)
    by_cases hkm : k ≤ m
    · have hpow : max (L₀ * s + fctInnerY c u₀) (M_A * c ^ (-(1 / 6 : ℝ))) ^ (m - k) ≤ (M_A * L₀) ^ (m - k) :=
        pow_le_pow_left₀ (le_max_of_le_left (by linarith)) hmax_le (m - k)
      calc L₀ ^ k * |iteratedDeriv k g (L₀ * s + fctInnerY c u₀)|
          ≤ L₀ ^ k * (B * max (L₀ * s + fctInnerY c u₀) (M_A * c ^ (-(1 / 6 : ℝ))) ^ (m - k)) := by gcongr
        _ ≤ L₀ ^ k * (B * (M_A * L₀) ^ (m - k)) := by gcongr
        _ = B * M_A ^ (m - k) * (L₀ ^ k * L₀ ^ (m - k)) := by rw [mul_pow]; ring
        _ = B * M_A ^ (m - k) * L₀ ^ m := by rw [← pow_add, Nat.add_sub_of_le hkm]
        _ ≤ B * M_A ^ 4 * L₀ ^ m := by gcongr
        _ ≤ B * (16 ^ 8 * M_A ^ 4) * L₀ ^ m := by
            have : (1 : ℝ) ≤ 16 ^ 8 := by norm_num
            nlinarith [mul_nonneg hB (pow_nonneg hL₀_pos.le m), hMA4_ge1]
    · have hkm' : m ≤ k := by omega
      have hsub0 : m - k = 0 := Nat.sub_eq_zero_of_le hkm'
      have hpow_le : L₀ ^ k ≤ 16 ^ 8 * L₀ ^ m := by
        have hsplit : L₀ ^ k = L₀ ^ m * L₀ ^ (k - m) := by rw [← pow_add, Nat.add_sub_of_le hkm']
        rw [hsplit, mul_comm (16 ^ 8)]
        gcongr
        exact (pow_le_pow_left₀ hL₀_pos.le hL₀_16 (k - m)).trans
          (pow_le_pow_right₀ (by norm_num) (by omega : k - m ≤ 8))
      calc L₀ ^ k * |iteratedDeriv k g (L₀ * s + fctInnerY c u₀)|
          ≤ L₀ ^ k * (B * 1) := by simpa [hsub0] using mul_le_mul_of_nonneg_left hgb (pow_nonneg hL₀_pos.le k)
        _ ≤ (16 ^ 8 * L₀ ^ m) * B := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hpow_le hB
        _ ≤ B * (16 ^ 8 * M_A ^ 4) * L₀ ^ m := by
            have : (1 : ℝ) ≤ 16 ^ 8 := by norm_num
            nlinarith [mul_nonneg hB (pow_nonneg hL₀_pos.le m), hMA4_ge1]
  have hjb := JB.comp (k := 8) isOpen_Ioo.uniqueDiffOn hT_u hgt_jc.1
    ((hht_cd.of_le le_top).contDiffOn) hht_maps (by positivity)
    (fun s hs i hi => hgt_jc.2 i hi (htilde s) (hht_maps hs))
    (fun i _ hi8 t ht => hht_jb i hi8 t ht)
  have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcomp_val : gtilde ∘ htilde = fun t => g (fctInnerY c (u₀ + r₀ * t)) := by
    ext t; dsimp only [Function.comp_apply, gtilde, htilde]
    rw [mul_div_cancel₀ _ hL₀_pos.ne', add_sub_cancel]
  have hle := hjb r hr 0 h0_mem
  rw [hcomp_val, norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs, max_self,
    iteratedDerivWithin_of_isOpen isOpen_Ioo h0_mem] at hle
  have haff_rel : iteratedDeriv r (fun t => g (fctInnerY c (u₀ + r₀ * t))) 0 =
      r₀ ^ r * iteratedDerivWithin r (fun u => g (fctInnerY c u)) (Icc 0 (fctUc c)) u₀ := by
    let U_big : Set ℝ := (fctInnerY c) ⁻¹' Yint
    have hU_open : IsOpen U_big := isOpen_Ioo.preimage hY_cd.continuous
    have hU_sub : Icc 0 (fctUc c) ⊆ U_big := fun u hu => by
      have h35 := fctInnerY_mem_35 (by linarith) hu; exact ⟨by linarith [h35.1], by linarith [h35.2]⟩
    have hcd_big : ContDiffOn ℝ 8 (fun u => g (fctInnerY c u)) U_big :=
      hg_cd.comp hY_cd.contDiffOn fun u hu => hu
    have h0_in_big : u₀ ∈ U_big := hU_sub hu₀
    let Pre_U : Set ℝ := (fun w : ℝ => u₀ + r₀ * w) ⁻¹' U_big
    have hPre_open : IsOpen Pre_U := hU_open.preimage (by fun_prop)
    have h0_in_pre : (0 : ℝ) ∈ Pre_U := by simpa [Pre_U] using h0_in_big
    have hcomp_big := iteratedDerivWithin_comp_affine hU_open.uniqueDiffOn hPre_open.uniqueDiffOn
      hcd_big hr (v := 0) (by simpa using h0_in_big)
    change iteratedDerivWithin r (fun t => g (fctInnerY c (u₀ + r₀ * t))) Pre_U 0 = _ at hcomp_big
    rw [iteratedDerivWithin_of_isOpen hPre_open h0_in_pre, mul_zero, add_zero, smul_eq_mul,
      iteratedDerivWithin_of_isOpen hU_open h0_in_big] at hcomp_big
    rw [hcomp_big, iteratedDerivWithin_eq_iteratedDeriv hDu
      ((hcd_big.contDiffAt (hU_open.mem_nhds h0_in_big)).of_le (by exact_mod_cast hr)) hu₀]
  rw [haff_rel, abs_mul, abs_pow, abs_of_pos hr₀_pos] at hle
  have hr₀_inv_le : (r₀ ^ r)⁻¹ ≤ 100 ^ 8 * (1 + u₀) ^ (-(r : ℝ)) := by
    have hpow_le : (100 : ℝ) ^ r ≤ 100 ^ 8 := pow_le_pow_right₀ (by norm_num) hr
    have hr0_inv : r₀⁻¹ = 100 * (1 + u₀)⁻¹ := by dsimp only [r₀]; rw [inv_div]; ring
    rw [← inv_pow, hr0_inv, mul_pow, inv_pow, Real.rpow_neg h1u_pos.le r, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr (pow_nonneg h1u_pos.le r))
  have hL_rpow : L₀ ^ m = c ^ (-((m : ℝ) / 6)) * (1 + u₀) ^ (2 * m : ℝ) := by
    dsimp only [L₀]
    rw [mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc0.le,
      ← Real.rpow_natCast ((1 + u₀) ^ 2), ← Real.rpow_natCast (1 + u₀),
      ← Real.rpow_mul h1u_pos.le]
    congr 1; congr 1; norm_cast; ring
  calc |iteratedDerivWithin r (fun u => g (fctInnerY c u)) (Icc 0 (fctUc c)) u₀|
      ≤ (r₀ ^ r)⁻¹ * ((Nat.factorial 8 : ℝ) * (B * (16 ^ 8 * M_A ^ 4) * L₀ ^ m)) :=
        (le_inv_mul_iff₀ (pow_pos hr₀_pos r)).mpr (by simpa [mul_assoc] using hle)
    _ ≤ (100 ^ 8 * (1 + u₀) ^ (-(r : ℝ))) *
          ((Nat.factorial 8 : ℝ) * (B * (16 ^ 8 * M_A ^ 4) * (c ^ (-((m : ℝ) / 6)) * (1 + u₀) ^ (2 * m : ℝ)))) := by
        rw [← hL_rpow]; gcongr
    _ = (Nat.factorial 8 : ℝ) * 16 ^ 8 * M_A ^ 4 * 100 ^ 8 * B * c ^ (-((m : ℝ) / 6)) *
          ((1 + u₀) ^ (2 * m : ℝ) * (1 + u₀) ^ (-(r : ℝ))) := by ring
    _ ≤ (Nat.factorial 8 : ℝ) * 16 ^ 8 * M_A ^ 4 * 100 ^ 8 * B * c ^ (-((m : ℝ) / 6)) *
          (1 + u₀) ^ ((8 : ℝ) - (r : ℝ)) := by
        gcongr
        rw [← Real.rpow_add h1u_pos]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith [hu₀.1]) ?_
        have h2m : (2 * (m : ℝ)) ≤ 8 := by exact_mod_cast (by omega : 2 * m ≤ 8)
        linarith only [h2m]


theorem win_J0_sub_one_and_diff_p4 {K4 Sw_ell : ℝ} (hK4 : 1 ≤ K4) (hSw : 1 ≤ Sw_ell) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 32 ^ 4 ≤ c₀ ∧ ∀ {ε c α ell1 ell2 : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) →
      0 ≤ ell1 → ell1 ≤ ell2 → ell2 ≤ Sw_ell * c ^ (-(1 / 6 : ℝ)) →
      let S := concreteBoxS K4 ε c
      let τ₁ := c ^ (-(1 / 4 : ℝ))
      let J0 := fun (ell u : ℝ) => ((Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), fctInnerY c u) - 1 : ℝ) : ℂ)
      FctSymClsOn (Icc 0 (fctUc c)) 8 4 (C * c ^ (-(4 / 3 : ℝ))) (J0 ell2) ∧
      FctSymClsOn (Icc 0 (fctUc c)) 8 10 (C * c ^ (-(7 / 6 : ℝ)) * (ell2 - ell1))
        (fun u => J0 ell2 u - J0 ell1 u) :=
  win_J0_sub_one_and_diff_p4K .star hK4 hSw

/-- info: 'FormalResearch.SignUncertainty.win_dJ_comp_Y_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_dJ_comp_Y_sym
/-- info: 'FormalResearch.SignUncertainty.win_Q_w_sym_of_jc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_Q_w_sym_of_jc

theorem win_J0_sub_one_and_diff {K4 Sw_ell : ℝ} (hK4 : 1 ≤ K4) (hSw : 1 ≤ Sw_ell) :
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 32 ^ 4 ≤ c₀ ∧ ∀ {ε c α ell1 ell2 : ℝ},
      (ε = 1 ∨ ε = -1) → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ pbTauLim → K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 →
      |α| ≤ c ^ (-(1 / 2 : ℝ)) →
      0 ≤ ell1 → ell1 ≤ ell2 → ell2 ≤ Sw_ell * c ^ (-(1 / 6 : ℝ)) →
      let S := concreteBoxS K4 ε c
      let τ₁ := c ^ (-(1 / 4 : ℝ))
      let J0 := fun (ell u : ℝ) => ((Jfun S.V fctH (τ₁ ^ 2) ((ell, 0, α), fctInnerY c u) - 1 : ℝ) : ℂ)
      FctSymClsOn (Icc 0 (fctUc c)) 8 10 (C * c ^ (-(4 / 3 : ℝ))) (J0 ell2) ∧
      FctSymClsOn (Icc 0 (fctUc c)) 8 10 (C * c ^ (-(7 / 6 : ℝ)) * (ell2 - ell1))
        (fun u => J0 ell2 u - J0 ell1 u) :=
  win_J0_sub_one_and_diffK .star hK4 hSw

/-- info: 'FormalResearch.SignUncertainty.win_J0_sub_one_and_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms win_J0_sub_one_and_diff

end FormalResearch.SignUncertainty
