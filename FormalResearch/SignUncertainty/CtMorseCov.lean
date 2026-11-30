/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.CtMorseB
public import FormalResearch.SignUncertainty.CtMorseExpansion
public import FormalResearch.SignUncertainty.FctCuspEdgeInner
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The saddle zone in the Morse coordinate: change of variables and `morse_expansion`

Source: `constant_terms_five.tex`, `fct:warp-asymp` (3), saddle zone (exact real Morse change of variable
`Φ̃ - Φ̃(τ̃₀) = -½λ₂σ²`, then `ct:morse-expansion`).

For a phase `p` (`p(1) = p'(1) = 0`, `p''(1) = -1`, `p'' ≤ -m₁`) with Morse coordinate `X = XcOf p`, a symbol amplitude `g`
and a smooth cutoff `χ₀` supported in `(-w/2, w/2)`, `w = chartW P m₁`, the cut-off integral
`∫ ψ g e^{iμp}` with `ψ = χ₀ ∘ X` on the saddle window equals `∫ χ₀ B e^{-iμZ²/2} dZ` with `B = (g/X') ∘ T`, so
`CtMorse.morse_expansion` applies with the explicit jets of `B` of `CtMorseB`.

Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff Nat Real

namespace FormalResearch.SignUncertainty.FctSym

/-- An inverse function with derivative `(Xp ∘ T)⁻¹` is smooth. -/
lemma contDiffOn_inv_chart {T Xp : ℝ → ℝ} {s V : Set ℝ} (hs : IsOpen s)
    (hT : ∀ Z ∈ s, HasDerivAt T (Xp (T Z))⁻¹ Z) (hmaps : ∀ Z ∈ s, T Z ∈ V)
    (hXp : ContDiffOn ℝ ∞ (fun y => (Xp y)⁻¹) V) : ContDiffOn ℝ ∞ T s := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr (fun Z hZ => (hT Z hZ).continuousAt.continuousWithinAt)
  | succ n ih =>
    have hd : DifferentiableOn ℝ T s := fun Z hZ => (hT Z hZ).differentiableAt.differentiableWithinAt
    have hder : ContDiffOn ℝ n (deriv T) s := by
      have h1 : ContDiffOn ℝ n (fun Z => (Xp (T Z))⁻¹) s :=
        ((hXp.of_le (by exact_mod_cast le_top)).comp ih (fun Z hZ => hmaps Z hZ))
      exact h1.congr fun Z hZ => (hT Z hZ).deriv
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨hd, fun h => by simp at h, hder⟩

/-- The cutoff in the variable `y`: `χ ∘ X` on the saddle window `(1 - w, 1 + w)`, zero elsewhere. -/
noncomputable def saddleCut (w : ℝ) (χ p : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ∈ Ioo (1 - w) (1 + w) then χ (XcOf p y) else 0

/-- **Saddle expansion in the Morse chart** (`fct:warp-asymp` (3), saddle zone, with `ct:morse-expansion`).
For the cutoff `χ` supported in `(-w/2, w/2)`, `w = chartW P m₁`, there is `C` (depending only on `w, χ, r`) such that for every
phase `p` (`p(1) = p'(1) = 0`, `p''(1) = -1`, `p'' ≤ -m₁` on `[3/4,5/4]`, `p ∈ SymW`), real symbol amplitude `g` and `μ ≥ 1`:
`∫ (saddleCut χ p) g e^{iμp} = e^{-iπ/4} √(2π/μ) [Σ_{m<r} (D^{2m}(g/X'))(1)/m! (-i/(2μ))^m + R]`,
`‖R‖ ≤ C (Σ_{j ≤ 2r} K_j) μ^{-r}`.  Proved, unconditional. -/
theorem saddle_expansion (w : ℝ) (hw : 0 < w) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Ioo (-(w / 2)) (w / 2)) (hχ1 : ∀ᶠ x in 𝓝 (0 : ℝ), χ x = 1) {r : ℕ} (hr : 1 ≤ r) :
    ∃ C : ℝ, ∀ {P : ℕ → ℝ} {p : ℝ → ℝ} {m₁ : ℝ} {g : ℝ → ℝ} {Kg : ℕ → ℝ}, w = chartW P m₁ →
      ContDiff ℝ ∞ p → SymW win0 (fun _ => (1 : ℝ)) P p → 0 < m₁ → (∀ z ∈ win0, iteratedDeriv 2 p z ≤ -m₁) →
      p 1 = 0 → deriv p 1 = 0 → iteratedDeriv 2 p 1 = -1 → SymW win0 (fun _ => (1 : ℝ)) Kg g →
      ∀ {μ : ℝ}, 1 ≤ μ → ∃ R : ℂ,
        (∫ y : ℝ, ((saddleCut w χ p y * g y : ℝ) : ℂ) * Complex.exp (Complex.I * ((μ * p y : ℝ) : ℂ))) =
          Complex.exp (-((π : ℂ) / 4) * Complex.I) * ((Real.sqrt (2 * π / μ) : ℝ) : ℂ) *
            ((∑ m ∈ Finset.range r,
                ((((Dop (deriv (XcOf p)))^[2 * m] (fun y => g y / deriv (XcOf p) y)) 1 : ℝ) : ℂ) / (m ! : ℂ) *
                  (-Complex.I / (2 * μ)) ^ m) + R) ∧
          ‖R‖ ≤ C * (∑ j ∈ Finset.range (2 * r + 1), chartKB P m₁ Kg j) / μ ^ r := by
  obtain ⟨C, hC⟩ := CtMorse.morse_expansion (a := w / 2) (by positivity) hχ hχs hχ1 hr
  refine ⟨C, ?_⟩
  intro P p m₁ g Kg hwP hp hpS hm₁ hm h0 h1 h2 hg μ hμ
  subst hwP
  set w := chartW P m₁ with hwdef
  have hw : 0 < w := chartW_pos P m₁
  obtain ⟨hs, hX, hXp⟩ := chart_symbols hp hpS hm₁ hm
  have hwsub : Icc (1 - w) (1 + w) ⊆ win0 := Icc_sub_win0 (chartW_le_quarter P m₁)
  have hd : ∀ y ∈ Icc (1 - w) (1 + w), HasDerivAt (XcOf p) (deriv (XcOf p) y) y :=
    fun y hy => hX.hasDerivAt' (hwsub hy)
  obtain ⟨Ux, hUx, hSUx, hXU⟩ := hXp.smooth
  have hcont : ContinuousOn (deriv (XcOf p)) (Icc (1 - w) (1 + w)) :=
    hXU.continuousOn.mono (fun y hy => hSUx (hwsub hy))
  have hlo : ∀ y ∈ Icc (1 - w) (1 + w), 1 / 2 ≤ deriv (XcOf p) y :=
    fun y hy => (chart_deriv_bounds hp hpS hm₁ hm h2 hy).1
  obtain ⟨hX1, hXd1⟩ := chart_at_one hp hpS hm₁ hm h2
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_inv_chart (X := XcOf p) (Xp := deriv (XcOf p)) (w := w) hw hd hcont hlo hX1
  have hsO : IsOpen (Ioo (-(w / 2)) (w / 2)) := isOpen_Ioo
  have hTmem : ∀ Z ∈ Ioo (-(w / 2)) (w / 2), T Z ∈ Ioo (1 - w) (1 + w) := fun Z hZ => (hT1 Z hZ).1
  have hVsub : Ioo (1 - w) (1 + w) ⊆ win0 := fun y hy => hwsub (Ioo_subset_Icc_self hy)
  have hVne : ∀ y ∈ Ioo (1 - w) (1 + w), deriv (XcOf p) y ≠ 0 := fun y hy => by
    have := hlo y (Ioo_subset_Icc_self hy); intro h; rw [h] at this; norm_num at this
  have hXpV : ContDiffOn ℝ ∞ (deriv (XcOf p)) (Ioo (1 - w) (1 + w)) :=
    hXU.mono (fun y hy => hSUx (hVsub hy))
  have hTsm : ContDiffOn ℝ ∞ T (Ioo (-(w / 2)) (w / 2)) :=
    contDiffOn_inv_chart hsO hT3 hTmem (hXpV.inv hVne)
  obtain ⟨Ug, hUg, hSg, hgU⟩ := hg.smooth
  have hGV : ContDiffOn ℝ ∞ (fun y => g y / deriv (XcOf p) y) (Ioo (1 - w) (1 + w)) :=
    (hgU.mono (fun y hy => hSg (hVsub hy))).div hXpV hVne
  have hBsm : ContDiffOn ℝ ∞ (fun Z => (fun y => g y / deriv (XcOf p) y) (T Z)) (Ioo (-(w / 2)) (w / 2)) :=
    hGV.comp hTsm hTmem
  set B : ℝ → ℝ := fun Z => (fun y => g y / deriv (XcOf p) y) (T Z) with hBdef
  have hjet := chart_B_jets hp hpS hm₁ hm h2 hg (fun Z hZ => hT1 Z hZ |>.1) hT3
  have hKnn : ∀ j, 0 ≤ chartKB P m₁ Kg j := fun j =>
    (norm_nonneg _).trans (hjet j 0 ⟨by linarith, by linarith⟩).2
  have hT0 : T 0 = 1 := by
    have := hT2 1 ⟨by linarith, by linarith⟩ (by rw [hX1]; exact ⟨by linarith, by linarith⟩)
    rwa [hX1] at this
  -- morse_expansion for the complexified amplitude
  set B' : ℝ → ℂ := fun Z => ((B Z : ℝ) : ℂ) with hB'def
  have hB'sm : ContDiffOn ℝ (2 * r : ℕ) B' (Ioo (-(w / 2)) (w / 2)) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hBsm.of_le (coe_le_infty _)))
  have hB'jet : ∀ j (Z : ℝ), iteratedDeriv j B' Z = ((iteratedDeriv j B Z : ℝ) : ℂ) := fun j Z =>
    FctCuspEdge.iteratedDeriv_ofReal_eq' j B Z
  have hM : ∀ j ≤ 2 * r, ∀ x ∈ Ioo (-(w / 2)) (w / 2),
      ‖iteratedDeriv j B' x‖ ≤ ∑ j ∈ Finset.range (2 * r + 1), chartKB P m₁ Kg j := by
    intro j hj x hx
    rw [hB'jet, Complex.norm_real]
    refine ((hjet j x hx).2).trans ?_
    exact Finset.single_le_sum (fun i _ => hKnn i) (Finset.mem_range.mpr (by omega))
  obtain ⟨R, hR1, hR2⟩ := hC (σ := -1) (μ := μ) (B := B') (Or.inr rfl) hμ hB'sm hM
  refine ⟨R, ?_, ?_⟩
  · have hint : (∫ y : ℝ, ((saddleCut w χ p y * g y : ℝ) : ℂ) * Complex.exp (Complex.I * ((μ * p y : ℝ) : ℂ))) =
        ∫ Z : ℝ, (χ Z : ℂ) * B' Z * Complex.exp (Complex.I * (((-1 : ℝ) * μ : ℝ) : ℂ) * (Z : ℂ) ^ 2 / 2) := by
      set s := Ioo (-(w / 2)) (w / 2) with hsdef
      have hχ0 : ∀ Z, Z ∉ s → χ Z = 0 := fun Z hZ => image_eq_zero_of_notMem_tsupport (fun h => hZ (hχs h))
      have hinj : InjOn T s := fun Z1 h1 Z2 h2 h => by
        rw [← (hT1 Z1 h1).2, ← (hT1 Z2 h2).2, h]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T '' s) (fun y hy => ?_)]
      · rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
          (f' := fun Z => (deriv (XcOf p) (T Z))⁻¹) (fun Z hZ => (hT3 Z hZ).hasDerivWithinAt) hinj]
        have hR : (∫ Z : ℝ, (χ Z : ℂ) * B' Z * Complex.exp (Complex.I * (((-1 : ℝ) * μ : ℝ) : ℂ) * (Z : ℂ) ^ 2 / 2)) =
            ∫ Z in s, (χ Z : ℂ) * B' Z * Complex.exp (Complex.I * (((-1 : ℝ) * μ : ℝ) : ℂ) * (Z : ℂ) ^ 2 / 2) :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero (fun Z hZ => by simp [hχ0 Z hZ])).symm
        rw [hR]
        refine setIntegral_congr_fun measurableSet_Ioo (fun Z hZ => ?_)
        have hsc : saddleCut w χ p (T Z) = χ Z := by simp [saddleCut, hTmem Z hZ, (hT1 Z hZ).2]
        have hpt : p (T Z) = -Z ^ 2 / 2 := by
          have := phase_eq_chart hp h0 h1 hm₁ hm (hVsub (hTmem Z hZ))
          rw [(hT1 Z hZ).2] at this
          exact this
        have hpos : 0 < deriv (XcOf p) (T Z) :=
          lt_of_lt_of_le (by norm_num) (hlo _ (Ioo_subset_Icc_self (hTmem Z hZ)))
        rw [abs_of_pos (inv_pos.mpr hpos), Complex.real_smul, hsc, hpt]
        have he : Complex.exp (Complex.I * ((μ * (-Z ^ 2 / 2) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (((-1 : ℝ) * μ : ℝ) : ℂ) * (Z : ℂ) ^ 2 / 2) := by
          congr 1; push_cast; ring
        rw [he]
        have hne : ((deriv (XcOf p) (T Z) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        simp only [hB'def, hBdef]
        push_cast
        field_simp
      · by_cases hy1 : y ∈ Ioo (1 - w) (1 + w)
        · by_cases hn : XcOf p y ∈ s
          · exact absurd ⟨XcOf p y, hn, hT2 y hy1 hn⟩ hy
          · simp [saddleCut, hy1, hχ0 _ hn]
        · simp [saddleCut, hy1]
    have hsum : ∀ m, iteratedDeriv (2 * m) B' 0 =
        ((((Dop (deriv (XcOf p)))^[2 * m] (fun y => g y / deriv (XcOf p) y)) 1 : ℝ) : ℂ) := by
      intro m
      rw [hB'jet, (hjet (2 * m) 0 ⟨by linarith, by linarith⟩).1, hT0]
    rw [hint, hR1]
    have he : Complex.exp (((-1 : ℝ) : ℂ) * ((π : ℂ) / 4) * Complex.I) = Complex.exp (-((π : ℂ) / 4) * Complex.I) := by
      congr 1; push_cast; ring
    rw [he]
    have hterm : ∀ m : ℕ, iteratedDeriv (2 * m) B' 0 / (m ! : ℂ) * (Complex.I * ((-1 : ℝ) : ℂ) / (2 * (μ : ℂ))) ^ m =
        ((((Dop (deriv (XcOf p)))^[2 * m] (fun y => g y / deriv (XcOf p) y)) 1 : ℝ) : ℂ) / (m ! : ℂ) *
          (-Complex.I / (2 * μ)) ^ m := fun m => by
      rw [hsum m]; push_cast; ring_nf
    rw [Finset.sum_congr rfl (fun m _ => hterm m)]
  · exact hR2

/-- info: 'FormalResearch.SignUncertainty.FctSym.saddle_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_expansion

end FormalResearch.SignUncertainty.FctSym
