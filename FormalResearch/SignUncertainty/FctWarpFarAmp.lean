/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpOuterPhase
public import FormalResearch.SignUncertainty.FctWarpOuterBase
public import FormalResearch.SignUncertainty.FctWarpIntegrand
public import FormalResearch.SignUncertainty.FctWarpOuterAmpK
public import FormalResearch.SignUncertainty.FctWarpOuterPhaseK
public import FormalResearch.SignUncertainty.FctWarpDerivEdgeK
public import FormalResearch.SignUncertainty.FctPhiKillSymbol
public import FormalResearch.SignUncertainty.FctMInvSymbol

/-!
# Far band `fct:warp-asymp` (4): symbol bounds for the edge amplitude on all of `(0, ∞)`

`concreteEdgeAmp K4 c L₁ α` (the exact edge amplitude of `K₀(iτ, ξ₁) A_ε(iτ)`, `(fct:K0A-edge)`) is a symbol of order `-1/2`
at the cusp `τ = 0` that decays like `(1 + τ)^{-2}`, uniformly in `c ≥ c₀`:

`‖∂^k a(τ)‖ ≤ A · edgeW(τ)^{-k} · τ^{-1/2} · (1 + τ)^{-2}`  (`0 < τ`, `k ≤ n`).

This is the amplitude hypothesis of `fct_edge_ibp_shoulder` on the whole half line (the outer-shoulder module
`FctWarpOuterIbp` proves it on `τ > 1.85 τ₁` only).  Inputs: the all-`τ` compensator bounds
`vTotal_thetaD_edge_bounds_pos`, the Binet bounds, `warpAmpScal_edge_bounds`, `phiKill_tsymbol` and `mInv_symW_all`;
the new point is that `L₁ φ_kill / m` is bounded uniformly down to `τ = 0` because `|φ_kill| ≲ min(1, (τ/a)^8)`
cancels the `τ^{-2}` of `1/m` against `a^{-2} = c^{1/6}` and `|L₁| ≲ c^{-1/2}`.

Class: proved (depends only on `K4 ≥ 1`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.CtOuter
open FormalResearch.SignUncertainty.FctEdgeIbp FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-! ### 1. `ℂ`-valued `edgeW` bounds from real ones -/

lemma farAmp_ofReal_iteratedDeriv_eq {S : Set ℝ} (hS : IsOpen S) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g S) :
    ∀ k : ℕ, ∀ t ∈ S, iteratedDeriv k (fun s => ((g s : ℝ) : ℂ)) t = ((iteratedDeriv k g t : ℝ) : ℂ) := by
  intro k t ht
  induction k generalizing t with
  | zero => simp
  | succ m ih =>
    have hev : iteratedDeriv m (fun s => ((g s : ℝ) : ℂ)) =ᶠ[𝓝 t] fun s => ((iteratedDeriv m g s : ℝ) : ℂ) :=
      Filter.eventually_of_mem (hS.mem_nhds ht) fun s hs => ih s hs
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hev.deriv_eq]
    have hd_g : HasDerivAt (iteratedDeriv m g) (deriv (iteratedDeriv m g) t) t :=
      (((FctSym.contDiffOn_iteratedDeriv_gen hS hg m).differentiableOn (by simp)).differentiableAt
        (hS.mem_nhds ht)).hasDerivAt
    exact (hd_g.ofReal_comp).deriv

lemma farAmp_ofReal_edge_bounds {S : Set ℝ} (hS : IsOpen S) {n : ℕ} {g : ℝ → ℝ} {w : ℝ → ℝ} {C : ℕ → ℝ}
    (hg : ContDiffOn ℝ ∞ g S)
    (hbd : ∀ k ≤ n, ∀ τ ∈ S, |iteratedDeriv k g τ| ≤ C k * w τ * edgeW τ ^ (-(k : ℤ))) :
    ∀ k ≤ n, ∀ τ ∈ S, ‖iteratedDeriv k (fun s => ((g s : ℝ) : ℂ)) τ‖ ≤ C k * w τ * edgeW τ ^ (-(k : ℤ)) := by
  intro k hk τ hτ
  rw [farAmp_ofReal_iteratedDeriv_eq hS hg k τ hτ, Complex.norm_real, Real.norm_eq_abs]
  exact hbd k hk τ hτ

/-! ### 2. `φ_kill(iτ; a) / m(τ)` -/

/-- `min(1, (τ/a)^8) · max(1, τ^{-2}) ≤ a^{-2}` for `0 < a ≤ 1`, `τ > 0`. -/
lemma farAmp_min_max_le {a τ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hτ : 0 < τ) :
    min 1 ((τ / a) ^ 8) * max 1 ((τ ^ 2)⁻¹) ≤ (a ^ 2)⁻¹ := by
  have ha2 : 0 < a ^ 2 := by positivity
  rcases le_or_gt a τ with hat | hat
  · have h1 : min 1 ((τ / a) ^ 8) ≤ 1 := min_le_left _ _
    have hmax : max 1 ((τ ^ 2)⁻¹) ≤ (a ^ 2)⁻¹ := by
      refine max_le ?_ ?_
      · rw [one_le_inv₀ ha2]; nlinarith only [ha1, ha]
      · exact inv_anti₀ ha2 (pow_le_pow_left₀ ha.le hat 2)
    calc min 1 ((τ / a) ^ 8) * max 1 ((τ ^ 2)⁻¹) ≤ 1 * max 1 ((τ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right h1 (le_trans zero_le_one (le_max_left _ _))
      _ ≤ (a ^ 2)⁻¹ := by rw [one_mul]; exact hmax
  · have hτ1 : τ < 1 := lt_of_lt_of_le hat ha1
    have hq0 : 0 ≤ τ / a := by positivity
    have hq1 : τ / a ≤ 1 := by rw [div_le_one ha]; exact hat.le
    have hm1 : min 1 ((τ / a) ^ 8) ≤ (τ / a) ^ 2 :=
      (min_le_right _ _).trans (pow_le_pow_of_le_one hq0 hq1 (by norm_num))
    have hmax : max 1 ((τ ^ 2)⁻¹) = (τ ^ 2)⁻¹ := by
      refine max_eq_right ?_
      rw [one_le_inv₀ (by positivity)]; nlinarith only [hτ, hτ1]
    rw [hmax]
    calc min 1 ((τ / a) ^ 8) * (τ ^ 2)⁻¹ ≤ (τ / a) ^ 2 * (τ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hm1 (by positivity)
      _ = (a ^ 2)⁻¹ := by field_simp

/-- Complex `edgeW`-symbol bound for `φ_kill(iτ; a)` with the factor `min(1, (τ/a)^8)`. -/
lemma farAmp_phiKill_edge_bounds : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ {a τ : ℝ}, 0 < a → 0 < τ → ∀ k : ℕ,
    ‖iteratedDeriv k (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I)) τ‖ ≤
      C k * min 1 ((τ / a) ^ 8) * edgeW τ ^ (-(k : ℤ)) := by
  obtain ⟨Cpk, hCpk0, hCpk⟩ := FctSym.phiKill_tsymbol
  refine ⟨fun k => 2 * Cpk k, fun k => mul_nonneg zero_le_two (hCpk0 k), ?_⟩
  intro a τ ha hτ k
  have hcd := FctSym.contDiff_phiKill_imag ha
  have hre_bd := (hCpk a τ ha hτ Complex.reCLM (fun z => Complex.abs_re_le_norm z) k).1
  have him_bd := (hCpk a τ ha hτ Complex.imCLM (fun z => Complex.abs_im_le_norm z) k).1
  have hre_clm : iteratedDeriv k (fun s : ℝ => Complex.reCLM (FctPhiKill.phiKill a ((s : ℂ) * Complex.I))) τ =
      (iteratedDeriv k (fun s : ℝ => FctPhiKill.phiKill a ((s : ℂ) * Complex.I)) τ).re :=
    FctSym.iteratedDeriv_clm_comp isOpen_univ hcd.contDiffOn Complex.reCLM k τ (mem_univ _)
  have him_clm : iteratedDeriv k (fun s : ℝ => Complex.imCLM (FctPhiKill.phiKill a ((s : ℂ) * Complex.I))) τ =
      (iteratedDeriv k (fun s : ℝ => FctPhiKill.phiKill a ((s : ℂ) * Complex.I)) τ).im :=
    FctSym.iteratedDeriv_clm_comp isOpen_univ hcd.contDiffOn Complex.imCLM k τ (mem_univ _)
  rw [hre_clm] at hre_bd
  rw [him_clm] at him_bd
  have hpk : 0 < τ ^ k := pow_pos hτ k
  have hτ_inv : (τ ^ k)⁻¹ ≤ edgeW τ ^ (-(k : ℤ)) := by
    have h1 := abs_inv_le_edgeW_inv hτ.ne' k
    rwa [zpow_neg, zpow_natCast, abs_of_pos hτ] at h1
  have hmin0 : 0 ≤ min 1 ((τ / a) ^ 8) := le_min zero_le_one (by positivity)
  have hre1 : |(iteratedDeriv k (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I)) τ).re| ≤
      Cpk k * min 1 ((τ / a) ^ 8) * edgeW τ ^ (-(k : ℤ)) := by
    rw [abs_mul, abs_of_pos hpk] at hre_bd
    have h1 : |(iteratedDeriv k (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I)) τ).re| ≤
        Cpk k * min 1 ((τ / a) ^ 8) * (τ ^ k)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpk, mul_comm]; exact hre_bd
    exact h1.trans (mul_le_mul_of_nonneg_left hτ_inv (mul_nonneg (hCpk0 k) hmin0))
  have him1 : |(iteratedDeriv k (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I)) τ).im| ≤
      Cpk k * min 1 ((τ / a) ^ 8) * edgeW τ ^ (-(k : ℤ)) := by
    rw [abs_mul, abs_of_pos hpk] at him_bd
    have h1 : |(iteratedDeriv k (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I)) τ).im| ≤
        Cpk k * min 1 ((τ / a) ^ 8) * (τ ^ k)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpk, mul_comm]; exact him_bd
    exact h1.trans (mul_le_mul_of_nonneg_left hτ_inv (mul_nonneg (hCpk0 k) hmin0))
  calc ‖iteratedDeriv k (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I)) τ‖
      ≤ |(iteratedDeriv k (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I)) τ).re| +
          |(iteratedDeriv k (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I)) τ).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ Cpk k * min 1 ((τ / a) ^ 8) * edgeW τ ^ (-(k : ℤ)) + Cpk k * min 1 ((τ / a) ^ 8) * edgeW τ ^ (-(k : ℤ)) :=
        add_le_add hre1 him1
    _ = 2 * Cpk k * min 1 ((τ / a) ^ 8) * edgeW τ ^ (-(k : ℤ)) := by ring

/-- `‖∂^k (φ_kill(iτ; a)/m(τ))‖ ≤ K_k a^{-2} edgeW^{-k}` for `0 < a ≤ 1`, `τ > 0`, `k ≤ n`. -/
lemma farAmp_pkM_bounds (n : ℕ) : ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧ ∀ {a : ℝ}, 0 < a → a ≤ 1 →
    ContDiffOn ℝ n (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I) / (uctM t : ℂ)) (Ioi 0) ∧
    ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
      ‖iteratedDeriv k (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I) / (uctM t : ℂ)) τ‖ ≤
        K k * (a ^ 2)⁻¹ * edgeW τ ^ (-(k : ℤ)) := by
  obtain ⟨Cpk, hCpk0, hCpk⟩ := farAmp_phiKill_edge_bounds
  obtain ⟨Km, hmInv⟩ := FctSym.mInv_symW_all
  obtain ⟨U, hU, hIU, hcdU⟩ := hmInv.smooth
  have hmInv_cd : ContDiffOn ℝ ∞ (fun t : ℝ => (uctM t)⁻¹) (Ioi 0) := hcdU.mono hIU
  refine ⟨fun k => ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * Cpk j * Km (k - j),
    fun k => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCpk0 j)) (hmInv.K_nonneg _), ?_⟩
  intro a ha ha1
  have hS : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hS0 : ∀ τ ∈ Ioi (0 : ℝ), τ ≠ 0 := fun τ hτ => (mem_Ioi.mp hτ).ne'
  have h1 : ContDiffOn ℝ n (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I)) (Ioi 0) :=
    ((FctSym.contDiff_phiKill_imag ha).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)).mono (subset_univ _)
  have h2 : ContDiffOn ℝ n (fun t : ℝ => (((uctM t)⁻¹ : ℝ) : ℂ)) (Ioi 0) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hmInv_cd).of_le (WithTop.coe_le_coe.mpr le_top)
  have heq : (fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I) / (uctM t : ℂ)) =
      fun t : ℝ => FctPhiKill.phiKill a ((t : ℂ) * Complex.I) * (((uctM t)⁻¹ : ℝ) : ℂ) := by
    ext t; rw [Complex.ofReal_inv, div_eq_mul_inv]
  rw [heq]
  refine ⟨h1.mul h2, ?_⟩
  intro k hk τ hτ
  have hmInv_C_bd : ∀ j ≤ n, ∀ t ∈ Ioi (0 : ℝ),
      ‖iteratedDeriv j (fun s : ℝ => (((uctM s)⁻¹ : ℝ) : ℂ)) t‖ ≤ Km j * wA t * edgeW t ^ (-(j : ℤ)) := by
    refine farAmp_ofReal_edge_bounds hS hmInv_cd ?_
    intro j _ t ht
    have hb := hmInv.bound j t ht
    have hτ_inv : (t ^ j)⁻¹ ≤ edgeW t ^ (-(j : ℤ)) := by
      have h1 := abs_inv_le_edgeW_inv (mem_Ioi.mp ht).ne' j
      rwa [zpow_neg, zpow_natCast, abs_of_pos (mem_Ioi.mp ht)] at h1
    exact hb.trans (mul_le_mul_of_nonneg_left hτ_inv (mul_nonneg (hmInv.K_nonneg j) (hmInv.w_nonneg t ht)))
  have hmul := iteratedDeriv_mul_edgeW hS hS0 h1 h2
    (fun t _ => le_min zero_le_one (by positivity))
    (fun t ht => hmInv.w_nonneg t ht) (fun j _ => hCpk0 j) (fun j _ => hmInv.K_nonneg j)
    (fun j _ t ht => hCpk ha (mem_Ioi.mp ht) j) hmInv_C_bd k hk τ hτ
  refine hmul.trans ?_
  have hw : min 1 ((τ / a) ^ 8) * wA τ ≤ (a ^ 2)⁻¹ := by
    unfold wA; exact farAmp_min_max_le ha ha1 (mem_Ioi.mp hτ)
  have hedge : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos (hS0 τ hτ)).le _
  have hsum0 : 0 ≤ ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * Cpk j * Km (k - j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCpk0 j)) (hmInv.K_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hsum0) hedge

/-! ### 3. Symbol bounds for `concreteEdgeAmp` on `(0, ∞)` -/

/-- **Amplitude symbol bounds on all of `(0, ∞)`.**  For `c ≥ c₀`, `|L₁| ≤ 3 c^{-1/2}`, `|α| ≤ 2 τ₁²`,
`‖∂^k a(τ)‖ ≤ A · edgeW(τ)^{-k} · τ^{-1/2} · (1 + τ)^{-2}` for `k ≤ n`, `τ > 0`
(`a = concreteEdgeAmp K4 c L₁ α`; `A` depends only on `n`). -/
theorem warpEdgeAmp_symbolK (kind : StripKernelChoice) (n : ℕ) :
    ∃ A c₀ : ℝ, 0 ≤ A ∧ 16 ≤ c₀ ∧ ∀ {K4 c L1 α : ℝ}, 1 ≤ K4 → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
      |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
      ContDiffOn ℝ n ((concreteEdgeAmpK kind) K4 c L1 α) (Ioi 0) ∧
      ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
        ‖iteratedDeriv k ((concreteEdgeAmpK kind) K4 c L1 α) τ‖ ≤
          A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by
  obtain ⟨B_v, _, C_v, _, _, _, hBv0, _, hCv0, _, _, _, hv_th⟩ := (vTotal_thetaD_edge_bounds_posK kind) n
  obtain ⟨C_w, hCw0, hCw_bd⟩ := (warpAmpScalK_edge_bounds kind) n
  obtain ⟨K_pk, hKpk0, hpk_all⟩ := farAmp_pkM_bounds n
  let Cf_exp : ℕ → ℝ := fun k => (n.factorial : ℝ) / 12 + C_v k
  have hCf_exp0 : ∀ k, 0 ≤ Cf_exp k := fun k => add_nonneg (by positivity) (hCv0 k)
  let B_exp : ℝ := Real.exp (1 / 6 + B_v)
  have hBexp0 : 0 ≤ B_exp := (Real.exp_pos _).le
  have hS : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hS0 : ∀ τ ∈ Ioi (0 : ℝ), τ ≠ 0 := fun τ hτ => (mem_Ioi.mp hτ).ne'
  let D_exp : ℕ → ℝ := expDerivCoeff Cf_exp
  have hD_exp0 : ∀ k, 0 ≤ D_exp k := expDerivCoeff_nonneg hCf_exp0
  let K_base : ℕ → ℝ := fun k => ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * (D_exp j * B_exp) * C_w
  let K_fac : ℕ → ℝ := fun k => 1 + 3 * K_pk k
  let K_amp : ℕ → ℝ := fun k => ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * K_base j * K_fac (k - j)
  have hKbase0 : ∀ k, 0 ≤ K_base k := fun k => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hD_exp0 j) hBexp0)) hCw0
  have hKfac0 : ∀ k, 0 ≤ K_fac k := fun k => add_nonneg zero_le_one (mul_nonneg (by norm_num) (hKpk0 k))
  have hKamp0 : ∀ k, 0 ≤ K_amp k := fun k => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hKbase0 j)) (hKfac0 _)
  let A : ℝ := ∑ k ∈ range (n + 1), K_amp k
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => hKamp0 k
  refine ⟨A, 16, hA0, le_rfl, fun {K4 c L1 α} hK4 hc hτD hK4τ hL1 hα => ?_⟩
  have hc1 : 1 ≤ c := by linarith only [hc]
  have hc0 : 0 < c := by linarith only [hc1]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ₁ : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  obtain ⟨hv_cd, _, _, _, hv_pt⟩ := hv_th hK4 hc1 hτD hK4τ hα
  obtain ⟨hbin_cd, hbin_0, hbin_k⟩ := binetImag_edge_bounds n hc1
  have hc_a : 0 < c ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have ha1 : c ^ (-(1 / 12 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  let f1_exp : ℝ → ℂ := fun t => FormalResearch.Asymptotics.binetDiff c (Complex.I * (t : ℂ))
  let f2_exp : ℝ → ℂ := fun t => ((vTotal kind K4 c α τ₁ t : ℝ) : ℂ)
  let f_exp : ℝ → ℂ := fun t => f1_exp t + f2_exp t
  have hf1_exp_cd : ContDiff ℝ ∞ f1_exp := hbin_cd.of_le le_top
  have hf2_exp_cd : ContDiff ℝ ∞ f2_exp :=
    (Complex.ofRealCLM.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp hv_cd
  have hf_exp_cd : ContDiff ℝ ∞ f_exp := hf1_exp_cd.add hf2_exp_cd
  have h_cexp_cd : ContDiffOn ℝ n (fun t => Complex.exp (f_exp t)) (Ioi 0) :=
    hf_exp_cd.cexp.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
  have h_cexp_bd : ∀ k ≤ n, ∀ τ ∈ Ioi (0 : ℝ),
      ‖iteratedDeriv k (fun t => Complex.exp (f_exp t)) τ‖ ≤ D_exp k * B_exp * edgeW τ ^ (-(k : ℤ)) := by
    refine cexp_iteratedDeriv_bound (Cf := Cf_exp) hS hS0 (hf_exp_cd.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
      hBexp0 hCf_exp0 ?_ ?_
    · intro τ hτ
      have hv0 : |vTotal kind K4 c α τ₁ τ| ≤ B_v := by
        have := (hv_pt τ (mem_Ioi.mp hτ)).1
        linarith only [this, abs_nonneg (fctThetaD (vTotal kind K4 c α τ₁) τ)]
      have hre : (f_exp τ).re ≤ 1 / 6 + B_v := by
        have hr1 : (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))).re ≤ 1 / 6 :=
          (abs_le.mp ((Complex.abs_re_le_norm _).trans (hbin_0 τ))).2
        have hr3 : (f_exp τ).re = (FormalResearch.Asymptotics.binetDiff c (Complex.I * (τ : ℂ))).re +
            vTotal kind K4 c α τ₁ τ := by simp [f_exp, f1_exp, f2_exp]
        linarith only [hr1, hr3, (abs_le.mp hv0).2]
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hre
    · intro k hk1 hkn τ hτ
      have hτ0 : τ ≠ 0 := hS0 τ hτ
      have hcd1 : ContDiffAt ℝ k f1_exp τ := hf1_exp_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      have hcd2 : ContDiffAt ℝ k f2_exp τ := hf2_exp_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      change ‖iteratedDeriv k (f1_exp + f2_exp) τ‖ ≤ _
      rw [iteratedDeriv_add hcd1 hcd2]
      have h1 := hbin_k k hk1 hkn τ hτ0
      have h2 := ((hv_pt τ (mem_Ioi.mp hτ)).2.2.1 k hkn).1
      have h2C : ‖iteratedDeriv k f2_exp τ‖ ≤ C_v k * edgeW τ ^ (-(k : ℤ)) := by
        rw [farAmp_ofReal_iteratedDeriv_eq hS (hv_cd.contDiffOn.mono (subset_univ _)) k τ hτ,
          Complex.norm_real, Real.norm_eq_abs]
        exact h2
      calc ‖iteratedDeriv k f1_exp τ + iteratedDeriv k f2_exp τ‖
          ≤ ‖iteratedDeriv k f1_exp τ‖ + ‖iteratedDeriv k f2_exp τ‖ := norm_add_le _ _
        _ ≤ (n.factorial : ℝ) / 12 * edgeW τ ^ (-(k : ℤ)) + C_v k * edgeW τ ^ (-(k : ℤ)) := add_le_add h1 h2C
        _ = Cf_exp k * edgeW τ ^ (-(k : ℤ)) := by dsimp only [Cf_exp]; ring
  have hw_cd : ContDiffOn ℝ n (fun t : ℝ => (((warpAmpScalK kind) t : ℝ) : ℂ)) (Ioi 0) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_warpAmpScalK kind)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hw_S_bd : ∀ k ≤ n, ∀ τ ∈ Ioi (0 : ℝ),
      ‖iteratedDeriv k (fun t : ℝ => (((warpAmpScalK kind) t : ℝ) : ℂ)) τ‖ ≤
        C_w * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * edgeW τ ^ (-(k : ℤ)) := by
    refine farAmp_ofReal_edge_bounds hS (contDiffOn_warpAmpScalK kind) ?_
    intro k hk τ hτ
    have := hCw_bd k hk τ hτ
    linarith only [this, show C_w * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) * edgeW τ ^ (-(k : ℤ)) =
      C_w * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * edgeW τ ^ (-(k : ℤ)) by ring]
  have hbase_cd : ContDiffOn ℝ n ((concreteEdgeAmpBaseK kind) K4 c α) (Ioi 0) :=
    (h_cexp_cd.mul hw_cd).congr fun t _ => rfl
  have hw_nn : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := fun τ hτ =>
    mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hτ).le _) (zpow_nonneg (by linarith only [mem_Ioi.mp hτ]) _)
  have hbase_bd : ∀ k ≤ n, ∀ τ ∈ Ioi (0 : ℝ),
      ‖iteratedDeriv k ((concreteEdgeAmpBaseK kind) K4 c α) τ‖ ≤
        K_base k * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * edgeW τ ^ (-(k : ℤ)) := by
    intro k hk τ hτ
    have hmul := iteratedDeriv_mul_edgeW hS hS0 h_cexp_cd hw_cd (fun _ _ => zero_le_one) hw_nn
      (fun j _ => mul_nonneg (hD_exp0 j) hBexp0) (fun _ _ => hCw0)
      (fun j hj t ht => by rw [mul_one]; exact h_cexp_bd j hj t ht) hw_S_bd k hk τ hτ
    rw [one_mul] at hmul; exact hmul
  -- the factor `1 - L₁ φ_kill / m`
  obtain ⟨hpk_cd, hpk_bd⟩ := hpk_all hc_a ha1
  let pkM : ℝ → ℂ := fun t => FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ))) ((t : ℂ) * Complex.I) / (uctM t : ℂ)
  let fac : ℝ → ℂ := fun t => (1 : ℂ) - (L1 : ℂ) * pkM t
  have hfac_cd : ContDiffOn ℝ n fac (Ioi 0) := contDiffOn_const.sub (contDiffOn_const.mul hpk_cd)
  have ha2 : ((c ^ (-(1 / 12 : ℝ))) ^ 2)⁻¹ = c ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le, ← Real.rpow_neg hc0.le]; norm_num
  have hL1a : |L1| * ((c ^ (-(1 / 12 : ℝ))) ^ 2)⁻¹ ≤ 3 := by
    rw [ha2]
    have hcc : c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 6 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hc0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
    calc |L1| * c ^ (1 / 6 : ℝ) ≤ 3 * c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right hL1 (by positivity)
      _ = 3 * (c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 6 : ℝ)) := by ring
      _ ≤ 3 * 1 := by linarith only [hcc]
      _ = 3 := by norm_num
  have hfac_bd : ∀ k ≤ n, ∀ τ ∈ Ioi (0 : ℝ),
      ‖iteratedDeriv k fac τ‖ ≤ K_fac k * edgeW τ ^ (-(k : ℤ)) := by
    intro k hk τ hτ
    have hτ0 : τ ≠ 0 := hS0 τ hτ
    have hw_nn' : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ0).le _
    have h1_w : 1 ≤ edgeW τ ^ (-(k : ℤ)) := one_le_edgeW_inv hτ0 k
    have hcd1 : ContDiffAt ℝ k (fun _ : ℝ => (1 : ℂ)) τ := contDiffAt_const
    have hcd2 : ContDiffAt ℝ k (fun t : ℝ => (L1 : ℂ) * pkM t) τ :=
      contDiffAt_const.mul ((hpk_cd.contDiffAt (isOpen_Ioi.mem_nhds hτ)).of_le
        (by exact_mod_cast hk))
    change ‖iteratedDeriv k ((fun _ : ℝ => (1 : ℂ)) - fun t => (L1 : ℂ) * pkM t) τ‖ ≤ _
    rw [iteratedDeriv_sub hcd1 hcd2, iteratedDeriv_const_mul_field]
    have hpk := hpk_bd k hk τ (mem_Ioi.mp hτ)
    have hLpk : ‖(L1 : ℂ) * iteratedDeriv k pkM τ‖ ≤ 3 * K_pk k * edgeW τ ^ (-(k : ℤ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |L1| * ‖iteratedDeriv k pkM τ‖
          ≤ |L1| * (K_pk k * ((c ^ (-(1 / 12 : ℝ))) ^ 2)⁻¹ * edgeW τ ^ (-(k : ℤ))) :=
            mul_le_mul_of_nonneg_left hpk (abs_nonneg _)
        _ = (|L1| * ((c ^ (-(1 / 12 : ℝ))) ^ 2)⁻¹) * K_pk k * edgeW τ ^ (-(k : ℤ)) := by ring
        _ ≤ 3 * K_pk k * edgeW τ ^ (-(k : ℤ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL1a (hKpk0 k)) hw_nn'
    have hc_bd : ‖iteratedDeriv k (fun _ : ℝ => (1 : ℂ)) τ‖ ≤ 1 * edgeW τ ^ (-(k : ℤ)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [iteratedDeriv_zero, norm_one, one_mul]; exact h1_w
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
        rw [iteratedDeriv_succ', deriv_const', show (fun _ : ℝ => (0 : ℂ)) = 0 from rfl,
          iteratedDeriv_const_zero, norm_zero, one_mul]
        exact hw_nn'
    calc ‖iteratedDeriv k (fun _ => (1 : ℂ)) τ - (L1 : ℂ) * iteratedDeriv k pkM τ‖
        ≤ ‖iteratedDeriv k (fun _ => (1 : ℂ)) τ‖ + ‖(L1 : ℂ) * iteratedDeriv k pkM τ‖ := norm_sub_le _ _
      _ ≤ 1 * edgeW τ ^ (-(k : ℤ)) + 3 * K_pk k * edgeW τ ^ (-(k : ℤ)) := add_le_add hc_bd hLpk
      _ = K_fac k * edgeW τ ^ (-(k : ℤ)) := by dsimp only [K_fac]; ring
  have hamp_eq : (concreteEdgeAmpK kind) K4 c L1 α = fun t => (concreteEdgeAmpBaseK kind) K4 c α t * fac t := by
    ext t
    dsimp only [fac, pkM]
    rw [← mul_div_assoc]
    exact (concreteEdgeAmpK_eq_base_mul kind) K4 c L1 α t
  have hamp_cd : ContDiffOn ℝ n ((concreteEdgeAmpK kind) K4 c L1 α) (Ioi 0) := by
    rw [hamp_eq]; exact hbase_cd.mul hfac_cd
  refine ⟨hamp_cd, ?_⟩
  intro k hk τ hτ
  have hτS : τ ∈ Ioi (0 : ℝ) := hτ
  have hmul := iteratedDeriv_mul_edgeW hS hS0 hbase_cd hfac_cd hw_nn (fun _ _ => zero_le_one)
    (fun j _ => hKbase0 j) (fun j _ => hKfac0 j) hbase_bd
    (fun j hj t ht => by rw [mul_one]; exact hfac_bd j hj t ht) k hk τ hτS
  rw [hamp_eq]
  rw [mul_one] at hmul
  refine hmul.trans ?_
  have hKk : K_amp k ≤ A :=
    Finset.single_le_sum (f := K_amp) (fun j _ => hKamp0 j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hw0 := hw_nn τ hτS
  have he0 : 0 ≤ edgeW τ ^ (-(k : ℤ)) := zpow_nonneg (edgeW_pos hτ.ne').le _
  calc K_amp k * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * edgeW τ ^ (-(k : ℤ))
      ≤ A * (τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ)) * edgeW τ ^ (-(k : ℤ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKk hw0) he0
    _ = A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) := by ring




theorem warpEdgeAmp_symbol (n : ℕ) :
    ∃ A c₀ : ℝ, 0 ≤ A ∧ 16 ≤ c₀ ∧ ∀ {K4 c L1 α : ℝ}, 1 ≤ K4 → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |L1| ≤ 3 * c ^ (-(1 / 2 : ℝ)) →
      |α| ≤ 2 * (c ^ (-(1 / 4 : ℝ))) ^ 2 →
      ContDiffOn ℝ n (concreteEdgeAmp K4 c L1 α) (Ioi 0) ∧
      ∀ k ≤ n, ∀ τ : ℝ, 0 < τ →
        ‖iteratedDeriv k (concreteEdgeAmp K4 c L1 α) τ‖ ≤
          A * edgeW τ ^ (-(k : ℤ)) * τ ^ (-(1 / 2 : ℝ)) * (1 + τ) ^ (-2 : ℤ) :=
  warpEdgeAmp_symbolK StripKernelChoice.star n


/-- info: 'FormalResearch.SignUncertainty.warpEdgeAmp_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms warpEdgeAmp_symbol
end FormalResearch.SignUncertainty
