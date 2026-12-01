/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpMacAmpB
public import FormalResearch.SignUncertainty.FctWarpMacAmpA
public import FormalResearch.SignUncertainty.FctSymExpm1
public import FormalResearch.SignUncertainty.FctPhiKillSymbol

/-!
# Macroscopic band `fct:warp-asymp` (3): the real amplitude of the edge integrand near the saddle

`ampPsi K4 c α t = warpG t / (π²/12) · exp(Re binetDiff c (it) + v(t)) - 1` (`v = vTotal`) is the relative deviation of the real
factor `t^{1/2} · exp(Re binetDiff + v) · warpAmpScal(t)` of the edge amplitude from its endpoint value `π²/12`.
`ampPsi_dev`: it is smooth on `(0, 1/4)` and `|ψ^{(j)}(t)| ≤ A_j (s² + τ₁² + c⁻¹) s^{-j}` on `[3s/4, 5s/4]`, `0 < s ≤ 1/10`, `τ₁ = c^{-1/4}`
(the sources: `warpG - π²/12 ∈ SymW (t²)`, `|v^{(k)}| ≲ τ₁² t^{-k}` (`v_sharp`), `|(Re B)^{(k)}| ≲ c⁻¹` (`binetImag_sharp`)).

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Finset
open scoped Real ContDiff Nat
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctMoment FormalResearch.SignUncertainty.FctSym

namespace FormalResearch.SignUncertainty

/-- The exponent `X = Re binetDiff c (it) + v(t)` of the real amplitude factor, for the kernel `kind`. -/
noncomputable def ampXK (kind : StripKernelChoice) (K4 c α t : ℝ) : ℝ :=
  (binetDiff c (Complex.I * (t : ℂ))).re + vTotal kind K4 c α (c ^ (-(1 / 4 : ℝ))) t

/-- The star case of `ampXK`. -/
noncomputable def ampX (K4 c α t : ℝ) : ℝ := ampXK StripKernelChoice.star K4 c α t

/-- The relative deviation of the real amplitude factor from its endpoint value. -/
noncomputable def ampPsi (K4 c α t : ℝ) : ℝ := warpG t / (π ^ 2 / 12) * Real.exp (ampX K4 c α t) - 1

/-- `Re binetDiff c (it) ∈ SymW (0, 1/8] (c⁻¹)`. -/
lemma binetRe_symW (kind : StripKernelChoice) {c : ℝ} (hc : 1 ≤ c) :
    SymW (Ioc (0 : ℝ) (1 / 8)) (fun _ => c⁻¹) (fun r => (r.factorial : ℝ) / 12)
      (fun t => (binetDiff c (Complex.I * (t : ℂ))).re) := by
  obtain ⟨hcd, h0, hk⟩ := binetImag_sharp kind hc
  have hc0 : 0 < c := by linarith
  have hcd' : ContDiff ℝ ∞ (fun t : ℝ => binetDiff c (Complex.I * (t : ℂ))) := hcd.of_le le_top
  refine ⟨fun x hx => hx.1, ⟨univ, isOpen_univ, subset_univ _,
    ((Complex.reCLM.contDiff.comp hcd').contDiffOn)⟩, fun r => by positivity, fun x _ => by positivity, ?_⟩
  intro r x hx
  have hx0 : 0 < x := hx.1
  have hx8 : x ≤ 1 / 8 := hx.2
  have hxr : 1 ≤ (x ^ r)⁻¹ := (one_le_inv₀ (pow_pos hx0 r)).mpr (pow_le_one₀ hx0.le (by linarith))
  change |iteratedDeriv r (fun t : ℝ => Complex.reCLM (binetDiff c (Complex.I * (t : ℂ)))) x| ≤ _
  rw [FctSym.iteratedDeriv_clm_comp isOpen_univ hcd'.contDiffOn Complex.reCLM r x (mem_univ _)]
  simp only [Complex.reCLM_apply]
  refine (Complex.abs_re_le_norm _).trans ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, inv_one, mul_one]
    refine (h0 x hx0.le).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) / 12 * c⁻¹ * (12 * c) = 1 := by field_simp
    nlinarith [inv_pos.mpr hc0]
  · refine (hk r hr x).trans ?_
    calc (r.factorial : ℝ) / (12 * c) = (r.factorial : ℝ) / 12 * c⁻¹ * 1 := by field_simp
      _ ≤ (r.factorial : ℝ) / 12 * c⁻¹ * (x ^ r)⁻¹ :=
          mul_le_mul_of_nonneg_left hxr (by positivity)

/-- `X ∈ SymW (0, 1/8] (τ₁² + c⁻¹)`. -/
lemma ampXK_symW (kind : StripKernelChoice) [KernelBandFacts kind] : ∃ K : ℕ → ℝ, (∀ r, 0 ≤ K r) ∧ ∃ c₀ : ℝ, 16 ≤ c₀ ∧ ∀ {K4 c α : ℝ}, 1 ≤ K4 → c₀ ≤ c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 kind).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
    SymW (Ioc (0 : ℝ) (1 / 8)) (fun _ => (c ^ (-(1 / 4 : ℝ))) ^ 2 + c⁻¹) K (ampXK kind K4 c α) := by
  obtain ⟨Mv, hMv0, hMv⟩ := v_sharp kind
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hv_th⟩ := vTotal_thetaD_edge_bounds_posK kind 0
  refine ⟨fun r => (r.factorial : ℝ) / 12 + Mv r, fun r => add_nonneg (by positivity) (hMv0 r), 16, le_rfl, ?_⟩
  intro K4 c α hK4 hc hτD hK4τ hα
  have hc1 : 1 ≤ c := by linarith only [hc]
  have hc0 : 0 < c := by linarith only [hc]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hα2 : |α| ≤ 2 * τ₁ ^ 2 := by
    have : 0 ≤ τ₁ ^ 2 := sq_nonneg _
    linarith only [hα, this]
  obtain ⟨hv_cd, -, -, -, -⟩ := hv_th hK4 hc1 hτD hK4τ hα2
  have hbin := binetRe_symW kind hc1
  have hv : SymW (Ioc (0 : ℝ) (1 / 8)) (fun _ => τ₁ ^ 2) Mv (vTotal kind K4 c α τ₁) :=
    ⟨fun x hx => hx.1, ⟨univ, isOpen_univ, subset_univ _, hv_cd.contDiffOn⟩, hMv0,
      fun x _ => by positivity, fun r x hx => by
        exact hMv hK4 hc0 hτD hK4τ hα r x hx.1⟩
  have hbin' := hbin.of_le (w' := fun _ => τ₁ ^ 2 + c⁻¹) (fun x _ => by
    have : 0 ≤ τ₁ ^ 2 := sq_nonneg _
    linarith only [this]) (fun r => le_rfl)
  have hv' := hv.of_le (w' := fun _ => τ₁ ^ 2 + c⁻¹) (fun x _ => by
    have : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
    linarith only [this]) (fun r => le_rfl)
  exact (hbin'.add hv')

/-- The star case of `ampXK_symW`. -/
lemma ampX_symW : ∃ K : ℕ → ℝ, (∀ r, 0 ≤ K r) ∧ ∃ c₀ : ℝ, 16 ≤ c₀ ∧ ∀ {K4 c α : ℝ}, 1 ≤ K4 → c₀ ≤ c →
    c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
    K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 →
    SymW (Ioc (0 : ℝ) (1 / 8)) (fun _ => (c ^ (-(1 / 4 : ℝ))) ^ 2 + c⁻¹) K (ampX K4 c α) :=
  ampXK_symW StripKernelChoice.star

/-- **Symbol bounds of the relative real-amplitude deviation on the saddle window** (see the module docstring). -/
theorem ampPsi_dev : ∃ (A : ℕ → ℝ) (c₀ : ℝ), (∀ j, 0 ≤ A j) ∧ 16 ≤ c₀ ∧
    ∀ {K4 c α s : ℝ}, 1 ≤ K4 → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.star).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → 0 < s → s ≤ 1 / 10 →
      ContDiffOn ℝ ∞ (ampPsi K4 c α) (Ioo 0 (1 / 4)) ∧
      ∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4),
        |iteratedDeriv j (ampPsi K4 c α) t| ≤
          (s ^ 2 + (c ^ (-(1 / 4 : ℝ))) ^ 2 + c⁻¹) * A j * (s ^ j)⁻¹ := by
  obtain ⟨Kw, hKw⟩ := warpG_sub_symW
  obtain ⟨KX, hKX0, c₁, hc₁, hX⟩ := ampX_symW
  set KE : ℕ → ℝ := compK (KX 0 * Real.exp (KX 0 * 1)) (fun _ => Real.exp (KX 0 * 1) + 1) (fun k => KX (k + 1)) 1 with hKE
  set Kp : ℕ → ℝ := fun r => Kw r + SymW.Kmul Kw KE r + KE r with hKp
  have hKE0 : ∀ r, 0 ≤ KE r := fun r =>
    compK_nonneg (mul_nonneg (hKX0 0) (Real.exp_pos _).le) (fun _ => by positivity) (fun k => hKX0 (k + 1)) r
  have hKp0 : ∀ r, 0 ≤ Kp r := fun r => by
    have := hKw.K_nonneg r
    have := SymW.Kmul_nonneg hKw.K_nonneg hKE0 r
    have := hKE0 r
    simp only [hKp]; linarith
  refine ⟨fun j => 2 * Kp j * (4 / 3) ^ j, c₁, fun j => by have := hKp0 j; positivity, hc₁, ?_⟩
  intro K4 c α s hK4 hc hτD hK4τ hα hs hs10
  have hc1 : 1 ≤ c := by linarith only [hc, hc₁]
  have hc0 : 0 < c := by linarith only [hc, hc₁]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ1 : τ₁ ≤ 1 / 20 := hτD.trans (fct_comp_D_part1 StripKernelChoice.star).choose_spec.2.1
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hcinv : c⁻¹ ≤ 1 / 16 := by
    rw [inv_le_comm₀ hc0 (by norm_num)]; linarith only [hc, hc₁]
  have hw₀ : τ₁ ^ 2 + c⁻¹ ≤ 1 := by nlinarith only [hτ1, hτ₁0, hcinv]
  have hw₀0 : 0 ≤ τ₁ ^ 2 + c⁻¹ := by have := inv_nonneg.mpr hc0.le; positivity
  have hS8 : ∀ t ∈ Icc (3 * s / 4) (5 * s / 4), t ∈ Ioc (0 : ℝ) (1 / 8) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hXs := hX hK4 hc hτD hK4τ hα
  have hE0 := symW_exp_sub_one (B := 1) hXs (fun x _ => by linarith only [hw₀] : ∀ x ∈ Ioc (0 : ℝ) (1 / 8), τ₁ ^ 2 + c⁻¹ ≤ 1)
  have hu := hKw.smul (12 / π ^ 2)
  have hf2 := hu.mul hE0
  set a : ℝ := |12 / π ^ 2| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  have ha' : a ≤ 32 / 25 := by
    rw [ha, abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_gt_d2]
  set W : ℝ → ℝ := fun x => a * x ^ 2 + (τ₁ ^ 2 + c⁻¹) with hW
  have hsum := ((hu.of_le (w' := W) (fun x _ => by
        show a * x ^ 2 ≤ W x
        simp only [hW]; linarith only [hw₀0]) (fun r => le_rfl)).add
    (hf2.of_le (w' := W) (fun x _ => by
      show a * x ^ 2 * (τ₁ ^ 2 + c⁻¹) ≤ W x
      simp only [hW]
      have : 0 ≤ a * x ^ 2 := by positivity
      nlinarith only [hw₀, this, hw₀0]) (fun r => le_rfl))).add
    (hE0.of_le (w' := W) (fun x _ => by
      show τ₁ ^ 2 + c⁻¹ ≤ W x
      simp only [hW]
      have : 0 ≤ a * x ^ 2 := by positivity
      linarith only [this]) (fun r => le_rfl))
  have hXcd : ContDiff ℝ ∞ (ampX K4 c α) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hv_th⟩ := vTotal_thetaD_edge_bounds_posK StripKernelChoice.star 0
    have hα2 : |α| ≤ 2 * τ₁ ^ 2 := by
      have : 0 ≤ τ₁ ^ 2 := sq_nonneg _
      linarith only [hα, this]
    obtain ⟨hv_cd, -, -, -, -⟩ := hv_th hK4 hc1 hτD hK4τ hα2
    obtain ⟨hbcd, -, -⟩ := binetImag_sharp StripKernelChoice.star hc1
    exact (Complex.reCLM.contDiff.comp (hbcd.of_le le_top)).add hv_cd
  have hψcd : ContDiffOn ℝ ∞ (ampPsi K4 c α) (Ioo 0 (1 / 4)) := by
    unfold ampPsi
    exact (((contDiffOn_warpG.mono (fun x (hx : x ∈ Ioo (0 : ℝ) (1 / 4)) => ⟨by linarith [hx.1], hx.2⟩)).div_const _).mul
      ((Real.contDiff_exp.comp hXcd).contDiffOn)).sub contDiffOn_const
  have hψsym : SymW (Ioc (0 : ℝ) (1 / 8)) W Kp (ampPsi K4 c α) := by
    refine hsum.congr (U := univ) isOpen_univ (subset_univ _) (fun x _ => ?_)
    have hg : (π ^ 2 / 12 : ℝ) ≠ 0 := by positivity
    simp only [ampPsi]
    field_simp
    ring
  refine ⟨hψcd, fun j t ht => ?_⟩
  have hbd := hψsym.bound j t (hS8 t ht)
  have hts : 0 < 3 * s / 4 := by positivity
  have hWt : W t ≤ 2 * (s ^ 2 + τ₁ ^ 2 + c⁻¹) := by
    simp only [hW]
    have ht2 : t ^ 2 ≤ (5 * s / 4) ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) ht.2 2
    have : a * t ^ 2 ≤ 32 / 25 * (5 * s / 4) ^ 2 := mul_le_mul ha' ht2 (by positivity) (by norm_num)
    nlinarith only [this, sq_nonneg s, hw₀0]
  have hinv : (t ^ j)⁻¹ ≤ (4 / 3) ^ j * (s ^ j)⁻¹ := by
    have h1 : ((3 * s / 4) ^ j)⁻¹ = (4 / 3) ^ j * (s ^ j)⁻¹ := by
      rw [div_pow, mul_pow, div_pow]; field_simp
    rw [← h1]
    exact inv_anti₀ (pow_pos hts _) (pow_le_pow_left₀ hts.le ht.1 j)
  have hKp := hKp0 j
  have hWt0 : 0 ≤ W t := by simp only [hW]; exact add_nonneg (by positivity) hw₀0
  calc |iteratedDeriv j (ampPsi K4 c α) t| ≤ Kp j * W t * (t ^ j)⁻¹ := hbd
    _ ≤ Kp j * (2 * (s ^ 2 + τ₁ ^ 2 + c⁻¹)) * ((4 / 3) ^ j * (s ^ j)⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hWt hKp) hinv (inv_nonneg.mpr (pow_nonneg (by linarith [ht.1]) j))
          (mul_nonneg hKp (by nlinarith only [hw₀0, sq_nonneg s]))
    _ = (s ^ 2 + τ₁ ^ 2 + c⁻¹) * (2 * Kp j * (4 / 3) ^ j) * (s ^ j)⁻¹ := by ring

/-- info: 'FormalResearch.SignUncertainty.ampPsi_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampPsi_dev

end FormalResearch.SignUncertainty
