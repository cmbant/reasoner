/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatMacAmp
public import FormalResearch.SignUncertainty.FctHhatProfileSqrt
public import FormalResearch.SignUncertainty.FctWarpMacAmpC
public import FormalResearch.SignUncertainty.FctWarpMacAmpA

/-!
# The `ĥ` amplitude near the saddle: the real part (`fct:ce-band`, `fct:hhat-mac`)

`hhatPsi K4 c α t = e^{X(t)} cosh⁻²(πt/2) · hhatSqrtProfile t - 1` (`X = ampXK .ce`, the real exponent `Re binetDiff + v`) is the relative
deviation of the real factor of `hhatMacAmp` from `t^{-1/2}` (`hhatMacAmp = t^{-1/2}(1 + ψ̂) e^{i binetPhase}(1 + ζ̂)`, see `FctHhatSaddle`).
`hhatPsi_dev` is the analogue of `ampPsi_dev`: smooth on `(0, 1/4)` and `|ψ̂^{(j)}(t)| ≤ A_j (s² + τ₁² + c⁻¹) s^{-j}` on `[3s/4, 5s/4]`,
`0 < s ≤ 1/10`.  Each of the three factors is `1 + SymW`: `e^X - 1` of weight `τ₁² + c⁻¹` (`ampXK_symW`), `cosh⁻² - 1` and
`hhatSqrtProfile - 1` of weight `t²` (even smooth functions, `even_sub_symW`).

Class: proved.
-/

@[expose] public section

open Set Filter Topology Finset
open scoped Real ContDiff
open FormalResearch.Asymptotics FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD
open FormalResearch.SignUncertainty.FctSym FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

/-- `(1 + a)(1 + b) - 1 = a + b + ab`: a product of two `1 + SymW` profiles of the same weight `W ≤ 1`. -/
lemma symW_mul_sub_one {S : Set ℝ} {W : ℝ → ℝ} {K K' : ℕ → ℝ} {f g : ℝ → ℝ}
    (hf : SymW S W K (fun x => f x - 1)) (hg : SymW S W K' (fun x => g x - 1)) (hW : ∀ x ∈ S, W x ≤ 1) :
    SymW S W (fun r => (K r + K' r) + SymW.Kmul K K' r) (fun x => f x * g x - 1) := by
  have h3 := (hf.mul hg).of_le (w' := W) (fun x hx => by
    have h0 := hf.w_nonneg x hx
    have h1 := hW x hx
    nlinarith only [h0, h1]) (fun r => le_refl _)
  have h4 := (hf.add hg).add h3
  refine h4.congr (U := Set.univ) isOpen_univ (Set.subset_univ _) (fun x _ => ?_)
  simp only
  ring

/-- The `cosh⁻²` factor. -/
noncomputable def hhatSech (t : ℝ) : ℝ := (Real.cosh (π * t / 2) ^ 2)⁻¹

lemma hhatSech_contDiff : ContDiff ℝ ∞ hhatSech := by
  unfold hhatSech
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => Real.cosh (π * t / 2) ^ 2) :=
    (Real.contDiff_cosh.comp ((contDiff_const.mul contDiff_id).div_const 2)).pow 2
  exact h1.inv (fun t => by positivity)

lemma hhatSech_even (t : ℝ) : hhatSech (-t) = hhatSech t := by
  unfold hhatSech
  rw [show π * -t / 2 = -(π * t / 2) by ring, Real.cosh_neg]

lemma hhatSech_zero : hhatSech 0 = 1 := by simp [hhatSech]

lemma hhatSqrtProfile_zero : hhatSqrtProfile 0 = 1 := by simp [hhatSqrtProfile]

lemma hhatSqrtProfile_pos {t : ℝ} (ht : 0 < t) : 0 < hhatSqrtProfile t := by
  unfold hhatSqrtProfile
  rw [ite_eq_right ht.ne', Real.sqrt_pos, abs_of_pos ht]
  exact div_pos ht (mul_pos (by positivity) (uctMderiv_pos ht))

lemma hhatSech_pos (t : ℝ) : 0 < hhatSech t := by unfold hhatSech; positivity

/-- `cosh⁻² - 1 ∈ SymW (0, 1/8] (t²)`. -/
lemma hhatSech_sub_symW : ∃ K : ℕ → ℝ, SymW (Ioc (0 : ℝ) (1 / 8)) (fun t => t ^ 2) K (fun t => hhatSech t - 1) := by
  obtain ⟨K, hK⟩ := even_sub_symW (f := hhatSech) hhatSech_contDiff.contDiffOn (fun t _ => hhatSech_even t)
  exact ⟨K, by simpa [hhatSech_zero] using hK⟩

/-- `hhatSqrtProfile - 1 ∈ SymW (0, 1/8] (t²)`. -/
lemma hhatSqrtProfile_sub_symW : ∃ K : ℕ → ℝ, SymW (Ioc (0 : ℝ) (1 / 8)) (fun t => t ^ 2) K (fun t => hhatSqrtProfile t - 1) := by
  obtain ⟨K, hK⟩ := even_sub_symW (f := hhatSqrtProfile) hhatSqrtProfile_contDiffOn_near
    (fun t _ => hhatSqrtProfile_even t)
  exact ⟨K, by simpa [hhatSqrtProfile_zero] using hK⟩

/-- The relative deviation of the real factor of `hhatMacAmp` from `t^{-1/2}`. -/
noncomputable def hhatPsi (K4 c α t : ℝ) : ℝ :=
  Real.exp (ampXK StripKernelChoice.ce K4 c α t) * hhatSech t * hhatSqrtProfile t - 1

lemma hhatPsi_pos (K4 c α : ℝ) {t : ℝ} (ht : 0 < t) : 0 < 1 + hhatPsi K4 c α t := by
  unfold hhatPsi
  have := hhatSech_pos t
  have := hhatSqrtProfile_pos ht
  have := Real.exp_pos (ampXK StripKernelChoice.ce K4 c α t)
  have h : 0 < Real.exp (ampXK StripKernelChoice.ce K4 c α t) * hhatSech t * hhatSqrtProfile t := by positivity
  linarith only [h]

/-- **Window form of a `SymW` bound**: a profile of weight `x² + w₁` on `(0, 1/8]` with constants `K` has window derivative bounds
`(s² + w₁) · 2 K_j (4/3)^j · s^{-j}` on `[3s/4, 5s/4]`, `0 < s ≤ 1/10`. -/
lemma symW_window {ψ : ℝ → ℝ} {K : ℕ → ℝ} {w₁ : ℝ} (hw₁ : 0 ≤ w₁)
    (h : SymW (Ioc (0 : ℝ) (1 / 8)) (fun x => x ^ 2 + w₁) K ψ) {s : ℝ} (hs : 0 < s) (hs10 : s ≤ 1 / 10) (j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (3 * s / 4) (5 * s / 4)) :
    |iteratedDeriv j ψ t| ≤ (s ^ 2 + w₁) * (2 * K j * (4 / 3) ^ j) * (s ^ j)⁻¹ := by
  have hts : 0 < 3 * s / 4 := by positivity
  have hmem : t ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbd := h.bound j t hmem
  have hWt : t ^ 2 + w₁ ≤ 2 * (s ^ 2 + w₁) := by
    have ht2 : t ^ 2 ≤ (5 * s / 4) ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) ht.2 2
    nlinarith only [ht2, sq_nonneg s, hw₁]
  have hinv : (t ^ j)⁻¹ ≤ (4 / 3) ^ j * (s ^ j)⁻¹ := by
    have h1 : ((3 * s / 4) ^ j)⁻¹ = (4 / 3) ^ j * (s ^ j)⁻¹ := by
      rw [div_pow, mul_pow, div_pow]; field_simp
    rw [← h1]
    exact inv_anti₀ (pow_pos hts _) (pow_le_pow_left₀ hts.le ht.1 j)
  have hK := h.K_nonneg j
  calc |iteratedDeriv j ψ t| ≤ K j * (t ^ 2 + w₁) * (t ^ j)⁻¹ := hbd
    _ ≤ K j * (2 * (s ^ 2 + w₁)) * ((4 / 3) ^ j * (s ^ j)⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hWt hK) hinv (inv_nonneg.mpr (pow_nonneg (by linarith [ht.1]) j))
          (mul_nonneg hK (by nlinarith only [hw₁, sq_nonneg s]))
    _ = (s ^ 2 + w₁) * (2 * K j * (4 / 3) ^ j) * (s ^ j)⁻¹ := by ring

set_option maxHeartbeats 800000 in
/-- **Symbol bounds of the relative real-amplitude deviation of `ĥ` on the saddle window** (see the module docstring). -/
theorem hhatPsi_dev : ∃ (A : ℕ → ℝ) (c₀ : ℝ), (∀ j, 0 ≤ A j) ∧ 16 ≤ c₀ ∧
    ∀ {K4 c α s : ℝ}, 1 ≤ K4 → c₀ ≤ c →
      c ^ (-(1 / 4 : ℝ)) ≤ (fct_comp_D_part1 StripKernelChoice.ce).choose →
      K4 * (c ^ (-(1 / 4 : ℝ))) ^ 2 ≤ 1 → |α| ≤ (c ^ (-(1 / 4 : ℝ))) ^ 2 → 0 < s → s ≤ 1 / 10 →
      ContDiffOn ℝ ∞ (hhatPsi K4 c α) (Ioo 0 (1 / 4)) ∧
      ∀ j : ℕ, ∀ t ∈ Icc (3 * s / 4) (5 * s / 4),
        |iteratedDeriv j (hhatPsi K4 c α) t| ≤
          (s ^ 2 + (c ^ (-(1 / 4 : ℝ))) ^ 2 + c⁻¹) * A j * (s ^ j)⁻¹ := by
  obtain ⟨KX, hKX0, c₁, hc₁, hX⟩ := ampXK_symW StripKernelChoice.ce
  obtain ⟨Ks, hKs⟩ := hhatSech_sub_symW
  obtain ⟨Kp, hKp⟩ := hhatSqrtProfile_sub_symW
  -- the constants
  set KE : ℕ → ℝ := compK (KX 0 * Real.exp (KX 0 * 1)) (fun _ => Real.exp (KX 0 * 1) + 1) (fun k => KX (k + 1)) 1 with hKE
  have hKE0 : ∀ r, 0 ≤ KE r := fun r =>
    compK_nonneg (mul_nonneg (hKX0 0) (Real.exp_pos _).le) (fun _ => by positivity) (fun k => hKX0 (k + 1)) r
  set K1 : ℕ → ℝ := fun r => KE r + Ks r with hK1
  set K2 : ℕ → ℝ := fun r => (KE r + Ks r) + SymW.Kmul KE Ks r with hK2
  set K3 : ℕ → ℝ := fun r => (K2 r + Kp r) + SymW.Kmul K2 Kp r with hK3
  have hKs0 : ∀ r, 0 ≤ Ks r := fun r => hKs.K_nonneg r
  have hKp0 : ∀ r, 0 ≤ Kp r := fun r => hKp.K_nonneg r
  have hK20 : ∀ r, 0 ≤ K2 r := fun r => by
    have := SymW.Kmul_nonneg hKE0 hKs0 r
    have := hKE0 r; have := hKs0 r
    simp only [hK2]; linarith
  have hK30 : ∀ r, 0 ≤ K3 r := fun r => by
    have := SymW.Kmul_nonneg hK20 hKp0 r
    have := hK20 r; have := hKp0 r
    simp only [hK3]; linarith
  refine ⟨fun j => 2 * K3 j * (4 / 3) ^ j, c₁, fun j => by have := hK30 j; positivity, hc₁, ?_⟩
  intro K4 c α s hK4 hc hτD hK4τ hα hs hs10
  have hc1 : 1 ≤ c := by linarith only [hc, hc₁]
  have hc0 : 0 < c := by linarith only [hc, hc₁]
  set τ₁ := c ^ (-(1 / 4 : ℝ)) with hτ₁def
  have hτ1 : τ₁ ≤ 1 / 20 := hτD.trans (fct_comp_D_part1 StripKernelChoice.ce).choose_spec.2.1
  have hτ₁0 : 0 < τ₁ := Real.rpow_pos_of_pos hc0 _
  have hcinv : c⁻¹ ≤ 1 / 16 := by
    rw [inv_le_comm₀ hc0 (by norm_num)]; linarith only [hc, hc₁]
  have hw₀ : τ₁ ^ 2 + c⁻¹ ≤ 1 := by nlinarith only [hτ1, hτ₁0, hcinv]
  have hw₀0 : 0 ≤ τ₁ ^ 2 + c⁻¹ := by have := inv_nonneg.mpr hc0.le; positivity
  have hw₀h : τ₁ ^ 2 + c⁻¹ ≤ 1 / 2 := by nlinarith only [hτ1, hτ₁0, hcinv]
  have hXs := hX hK4 hc hτD hK4τ hα
  have hE0 := symW_exp_sub_one (B := 1) hXs (fun x _ => by linarith only [hw₀] : ∀ x ∈ Ioc (0 : ℝ) (1 / 8), τ₁ ^ 2 + c⁻¹ ≤ 1)
  set W : ℝ → ℝ := fun x => x ^ 2 + (τ₁ ^ 2 + c⁻¹) with hW
  have hW1 : ∀ x ∈ Ioc (0 : ℝ) (1 / 8), W x ≤ 1 := fun x hx => by
    simp only [hW]
    have : x ^ 2 ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ hx.1.le hx.2 2
    nlinarith only [this, hw₀h]
  have hE1 : SymW (Ioc (0 : ℝ) (1 / 8)) W KE (fun x => Real.exp (ampXK StripKernelChoice.ce K4 c α x) - 1) :=
    hE0.of_le (fun x _ => by simp only [hW]; nlinarith only [sq_nonneg x]) (fun r => le_refl _)
  have hS1 : SymW (Ioc (0 : ℝ) (1 / 8)) W Ks (fun x => hhatSech x - 1) :=
    hKs.of_le (fun x _ => by simp only [hW]; linarith only [hw₀0]) (fun r => le_refl _)
  have hP1 : SymW (Ioc (0 : ℝ) (1 / 8)) W Kp (fun x => hhatSqrtProfile x - 1) :=
    hKp.of_le (fun x _ => by simp only [hW]; linarith only [hw₀0]) (fun r => le_refl _)
  have hE1' : SymW (Ioc (0 : ℝ) (1 / 8)) W KE (fun x => (Real.exp (ampXK StripKernelChoice.ce K4 c α x)) - 1) := hE1
  have h12 := symW_mul_sub_one (f := fun x => Real.exp (ampXK StripKernelChoice.ce K4 c α x)) (g := hhatSech) hE1' hS1 hW1
  have h123 := symW_mul_sub_one (f := fun x => Real.exp (ampXK StripKernelChoice.ce K4 c α x) * hhatSech x)
    (g := hhatSqrtProfile) h12 hP1 hW1
  have hXcd : ContDiff ℝ ∞ (ampXK StripKernelChoice.ce K4 c α) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hv_th⟩ := vTotal_thetaD_edge_bounds_posK StripKernelChoice.ce 0
    have hα2 : |α| ≤ 2 * τ₁ ^ 2 := by
      have : 0 ≤ τ₁ ^ 2 := sq_nonneg _
      linarith only [hα, this]
    obtain ⟨hv_cd, -, -, -, -⟩ := hv_th hK4 hc1 hτD hK4τ hα2
    obtain ⟨hbcd, -, -⟩ := binetImag_sharp StripKernelChoice.ce hc1
    exact (Complex.reCLM.contDiff.comp (hbcd.of_le le_top)).add hv_cd
  have hψcd : ContDiffOn ℝ ∞ (hhatPsi K4 c α) (Ioo 0 (1 / 4)) := by
    unfold hhatPsi
    have hp : ContDiffOn ℝ ∞ hhatSqrtProfile (Ioo 0 (1 / 4)) :=
      (hhatSqrtProfile_contDiffOn_near.of_le (by exact_mod_cast le_top)).mono
        (fun x (hx : x ∈ Ioo (0 : ℝ) (1 / 4)) => ⟨by linarith [hx.1], hx.2⟩)
    exact ((((Real.contDiff_exp.comp hXcd).mul hhatSech_contDiff).contDiffOn).mul hp).sub contDiffOn_const
  refine ⟨hψcd, fun j t ht => ?_⟩
  have hsym : SymW (Ioc (0 : ℝ) (1 / 8)) W K3 (hhatPsi K4 c α) := h123
  have := symW_window (w₁ := τ₁ ^ 2 + c⁻¹) hw₀0 hsym hs hs10 j ht
  calc |iteratedDeriv j (hhatPsi K4 c α) t| ≤ (s ^ 2 + (τ₁ ^ 2 + c⁻¹)) * (2 * K3 j * (4 / 3) ^ j) * (s ^ j)⁻¹ := this
    _ = (s ^ 2 + τ₁ ^ 2 + c⁻¹) * (2 * K3 j * (4 / 3) ^ j) * (s ^ j)⁻¹ := by ring

/-- info: 'FormalResearch.SignUncertainty.hhatPsi_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hhatPsi_dev

end FormalResearch.SignUncertainty
