/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctWarpAdmiss
public import FormalResearch.SignUncertainty.FctKernelRho
public import FormalResearch.SignUncertainty.FctKernelCE

/-!
# The CE edge product on the imaginary axis (`ejZE_ce`, `ejZK`)

On the imaginary axis the CE kernel factor is the star seed times the CE modulus:
`ctZK .ce (-1) (τ i) = uctSeedZ (-1) (τ i) · ρ(τ)` for `τ ≠ 0`, with `ρ = rhoCE` (`FctKernelRho`), since
`uctHCE = uctHstar · cos²(πζ/2)/cos(πζ)` and `cos(πτ i) = cosh(πτ)`.
`ρ` has bounded derivatives on `ℝ` (compactness on `[-1, 1]`, the edge bound on `τ ≥ 1`, evenness), so its complex trace is in
`EJ · 0 0 0`, and `EJ.mul` with the star bound `ejZE (-1)` gives `ejZE_ce`.

Class: proved, unconditional (the identity is exact; the derivative bounds are the compactness and edge bounds of `ρ`).
-/
@[expose] public section

open Complex Set Filter Topology
open scoped Real ContDiff
open FormalResearch.SignUncertainty.FctEdgeIbp
open FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

lemma rhoCE_neg (τ : ℝ) : rhoCE (-τ) = rhoCE τ := by
  unfold rhoCE
  rw [show π * -τ / 2 = -(π * τ / 2) by ring, show π * -τ = -(π * τ) by ring, Real.cosh_neg, Real.cosh_neg]

lemma rhoCE_iteratedDeriv_neg (k : ℕ) (τ : ℝ) :
    iteratedDeriv k rhoCE τ = (-1 : ℝ) ^ k * iteratedDeriv k rhoCE (-τ) := by
  have hf : (fun x : ℝ => rhoCE (-x)) = rhoCE := funext fun x => rhoCE_neg x
  have h := iteratedDeriv_comp_neg k rhoCE τ
  rw [hf] at h
  simpa [smul_eq_mul] using h

lemma rhoCE_iteratedDeriv_pos_bound {K : ℕ → ℝ} (hK : FctSym.SymW (Ioi (0 : ℝ)) (fun _ => 1) K rhoCE) (k : ℕ) {τ : ℝ}
    (hτ : 1 ≤ τ) : |iteratedDeriv k rhoCE τ| ≤ |K k| := by
  have h := rhoCE_edge_bound K hK k (by linarith : (0 : ℝ) < τ)
  have he : FctEdgeIbp.edgeW τ = 1 := by
    refine le_antisymm (edgeW_le_one τ) (edgeW_ge_r le_rfl ?_)
    rw [abs_of_pos (by linarith : (0 : ℝ) < τ)]; exact hτ
  rw [he] at h
  calc |iteratedDeriv k rhoCE τ| ≤ K k * 1 * (1 : ℝ) ^ (-(k : ℤ)) := h
    _ = K k := by simp
    _ ≤ |K k| := le_abs_self _

/-- Global bounds of all derivatives of the CE modulus `ρ = rhoCE` on `ℝ`. -/
lemma rhoCE_iteratedDeriv_bdd (k : ℕ) : ∃ B : ℝ, ∀ τ : ℝ, |iteratedDeriv k rhoCE τ| ≤ B := by
  obtain ⟨K, hK⟩ := rhoCE_symW_Ioi
  obtain ⟨Bc, hBc⟩ : ∃ B : ℝ, ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv k rhoCE x| ≤ B :=
    CtMDeriv.bdd_iter_on_compact isOpen_univ rhoCE_contDiff.contDiffOn
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (subset_univ _) k
  refine ⟨|Bc| + |K k|, fun τ => ?_⟩
  rcases lt_or_ge τ (-1) with h1 | h1
  · rw [rhoCE_iteratedDeriv_neg k τ, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have := rhoCE_iteratedDeriv_pos_bound hK k (τ := -τ) (by linarith)
    linarith [abs_nonneg Bc]
  rcases lt_or_ge 1 τ with h2 | h2
  · have := rhoCE_iteratedDeriv_pos_bound hK k (τ := τ) (by linarith)
    linarith [abs_nonneg Bc]
  · have := hBc τ ⟨h1, h2⟩
    linarith [le_abs_self Bc, abs_nonneg (K k)]

lemma rhoCE_deriv_contDiff : ContDiff ℝ ∞ (deriv rhoCE) :=
  (contDiff_infty_iff_deriv.mp rhoCE_contDiff).2

/-- The CE modulus as a complex trace. -/
noncomputable def rhoCEc (τ : ℝ) : ℂ := ((rhoCE τ : ℝ) : ℂ)

lemma cast_deriv_eq {g : ℝ → ℝ} (hg : Differentiable ℝ g) (τ : ℝ) :
    deriv (fun y : ℝ => ((g y : ℝ) : ℂ)) τ = ((deriv g τ : ℝ) : ℂ) :=
  (hg τ).hasDerivAt.ofReal_comp.deriv

lemma rhoCEc_deriv_fun : deriv rhoCEc = fun y : ℝ => ((deriv rhoCE y : ℝ) : ℂ) := by
  funext y
  exact cast_deriv_eq (rhoCE_contDiff.differentiable (by simp)) y

/-- The CE modulus trace `ρ` is `C²` on `ℝ` with a constant `Env2` envelope. -/
lemma rhoCEc_env2 : ∃ M : ℝ, 0 ≤ M ∧ Env2 rhoCEc (fun _ => M) := by
  obtain ⟨B0, hB0⟩ := rhoCE_iteratedDeriv_bdd 0
  obtain ⟨B1, hB1⟩ := rhoCE_iteratedDeriv_bdd 1
  obtain ⟨B2, hB2⟩ := rhoCE_iteratedDeriv_bdd 2
  set M0 : ℝ := 1 + |B1| + |B2| with hM0
  have hM0nn : 0 ≤ M0 := by positivity
  have hcd : ContDiff ℝ 2 rhoCEc :=
    (Complex.ofRealCLM.contDiff.comp rhoCE_contDiff).of_le (WithTop.coe_le_coe.mpr le_top)
  have hd1 : ∀ τ, deriv rhoCEc τ = ((deriv rhoCE τ : ℝ) : ℂ) := fun τ => congrFun rhoCEc_deriv_fun τ
  have hd2 : ∀ τ, deriv (deriv rhoCEc) τ = ((deriv (deriv rhoCE) τ : ℝ) : ℂ) := by
    intro τ
    rw [rhoCEc_deriv_fun]
    exact cast_deriv_eq ((rhoCE_deriv_contDiff).differentiable (by simp)) τ
  have hi1 : ∀ τ, deriv rhoCE τ = iteratedDeriv 1 rhoCE τ := fun τ => by simp
  have hi2 : ∀ τ, deriv (deriv rhoCE) τ = iteratedDeriv 2 rhoCE τ := fun τ => by
    simp [iteratedDeriv_succ]
  refine ⟨M0, hM0nn, hcd, fun τ => ⟨?_, ?_, ?_⟩⟩
  · rw [rhoCEc, Complex.norm_real, Real.norm_eq_abs]
    have := hB0 τ
    simp only [iteratedDeriv_zero] at this
    have h1 : |rhoCE τ| ≤ 1 := rhoCE_abs_le_one τ
    linarith [abs_nonneg B1, abs_nonneg B2]
  · rw [hd1, Complex.norm_real, Real.norm_eq_abs, hi1]
    have := hB1 τ
    linarith [le_abs_self B1, abs_nonneg B2, abs_nonneg (1 : ℝ)]
  · rw [hd2, Complex.norm_real, Real.norm_eq_abs, hi2]
    have := hB2 τ
    linarith [le_abs_self B2, abs_nonneg B1]

lemma rhoCEc_EJ : ∃ M : ℝ, EJ rhoCEc 0 0 0 M := by
  obtain ⟨M0, hM0, h⟩ := rhoCEc_env2
  exact ⟨M0, EJ.of_env2 h hM0 0 (fun τ => by simp)⟩

/-- Congruence of the EJ envelope on the punctured line (both traces are `C²` and agree there). -/
lemma EJ.congr_ne0 {f g : ℝ → ℂ} {a : ℝ} {N : ℕ} {b M : ℝ} (hg : EJ g a N b M)
    (hfg : ∀ τ : ℝ, τ ≠ 0 → f τ = g τ) : EJ f a N b M where
  hM := hg.hM
  c2 := hg.c2.congr (fun x hx => hfg x hx)
  b0 τ hτ := by rw [hfg τ hτ]; exact hg.b0 τ hτ
  b1 τ hτ := by
    have hev : f =ᶠ[𝓝 τ] g := Filter.eventually_of_mem (isOpen_ne.mem_nhds hτ) (fun x hx => hfg x hx)
    rw [hev.deriv_eq]; exact hg.b1 τ hτ
  b2 τ hτ := by
    have hev : f =ᶠ[𝓝 τ] g := Filter.eventually_of_mem (isOpen_ne.mem_nhds hτ) (fun x hx => hfg x hx)
    rw [hev.deriv.deriv_eq]; exact hg.b2 τ hτ

/-- `uctHCE = uctHstar · cos²(πζ/2)/cos(πζ)` where `sin(πζ) ≠ 0` and `cos(πζ) ≠ 0`. -/
lemma uctHCE_eq_mul_ratio (ζ : ℂ) (hs : Complex.sin (π * ζ) ≠ 0) (hc : Complex.cos (π * ζ) ≠ 0) :
    uctHCE ζ = uctHstar ζ * (Complex.cos (π * ζ / 2) ^ 2 / Complex.cos (π * ζ)) := by
  have hsin : Complex.sin (π * ζ) = 2 * Complex.sin (π * ζ / 2) * Complex.cos (π * ζ / 2) := by
    conv_lhs => rw [show π * ζ = 2 * (π * ζ / 2) by ring]
    exact Complex.sin_two_mul _
  have hcx : Complex.cos (π * ζ / 2) ≠ 0 := by
    intro h; apply hs; rw [hsin, h]; ring
  have hsx : Complex.sin (π * ζ / 2) ≠ 0 := by
    intro h; apply hs; rw [hsin, h]; ring
  unfold uctHCE uctHstar
  rw [hsin]
  field_simp
  ring

lemma ctZK_ce_imag (τ : ℝ) (hτ : τ ≠ 0) :
    ctZK .ce (-1) ((τ : ℂ) * Complex.I) = uctSeedZ (-1) ((τ : ℂ) * Complex.I) * ((rhoCE τ : ℝ) : ℂ) := by
  have hpos : Real.sinh (π * τ) ≠ 0 := by
    intro h
    have := Real.sinh_eq_zero.mp h
    exact hτ ((mul_eq_zero.mp this).resolve_left Real.pi_ne_zero)
  have hπz : (π : ℂ) * ((τ : ℂ) * Complex.I) = ((π * τ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hs : Complex.sin (π * ((τ : ℂ) * Complex.I)) ≠ 0 := by
    rw [hπz, Complex.sin_mul_I, ← Complex.ofReal_sinh]
    exact mul_ne_zero (by exact_mod_cast hpos) Complex.I_ne_zero
  have hcosh : Complex.cos (π * ((τ : ℂ) * Complex.I)) = ((Real.cosh (π * τ) : ℝ) : ℂ) := by
    rw [hπz, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hc : Complex.cos (π * ((τ : ℂ) * Complex.I)) ≠ 0 := by
    rw [hcosh]; exact_mod_cast (Real.cosh_pos _).ne'
  have hhalf : Complex.cos (π * ((τ : ℂ) * Complex.I) / 2) = ((Real.cosh (π * τ / 2) : ℝ) : ℂ) := by
    rw [show π * ((τ : ℂ) * Complex.I) / 2 = ((π * τ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cos_mul_I, Complex.ofReal_cosh]
  have hrho : Complex.cos (π * ((τ : ℂ) * Complex.I) / 2) ^ 2 / Complex.cos (π * ((τ : ℂ) * Complex.I)) =
      ((rhoCE τ : ℝ) : ℂ) := by
    rw [hhalf, hcosh]; unfold rhoCE; push_cast; ring
  have key := uctHCE_eq_mul_ratio ((τ : ℂ) * Complex.I) hs hc
  rw [show ctZK .ce (-1) ((τ : ℂ) * Complex.I) = ((τ : ℂ) * Complex.I) ^ 2 * (1 - (τ : ℂ) * Complex.I) ^ 2 *
    uctHCE ((τ : ℂ) * Complex.I) from rfl, uctSeedZ_neg_one_eq hs, key, hrho]
  ring

/-- **The CE edge product**: `ctZK .ce (-1) (τ i) e^{-h} ∈ EJ(0, 10, 1)`, from the star bound `ejZE (-1)`. -/
lemma ejZE_ce : ∃ M : ℝ, EJ (fun τ : ℝ => ctZK .ce (-1) ((τ : ℂ) * Complex.I) *
    Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) 0 (4 + 6) 1 M := by
  obtain ⟨M1, h1⟩ := ejZE (-1)
  obtain ⟨Mr, hr⟩ := rhoCEc_EJ
  have hp := ((h1.mul hr).cast (a' := 0) (b' := 1) (by norm_num) (by norm_num))
  exact ⟨_, EJ.congr_ne0 hp (fun τ hτ => by
    rw [ctZK_ce_imag τ hτ]; unfold rhoCEc; ring)⟩

/-- The kind-indexed EJ envelope of the edge product `ctZK kind ε (τ i) e^{-h}`. -/
lemma ejZK (kind : StripKernelChoice) (ε : ℝ) : ∃ M : ℝ, EJ (fun τ : ℝ => ctZK kind ε ((τ : ℂ) * Complex.I) *
    Complex.exp (-outerHbar ((τ : ℂ) * Complex.I))) 0 (4 + 6) 1 M := by
  cases kind with
  | star => exact ejZE ε
  | ce => exact ejZE_ce

/-- info: 'FormalResearch.SignUncertainty.ctZK_ce_imag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctZK_ce_imag

/-- info: 'FormalResearch.SignUncertainty.ejZE_ce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ejZE_ce

/-- info: 'FormalResearch.SignUncertainty.ejZK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ejZK

/-- info: 'FormalResearch.SignUncertainty.rhoCEc_EJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rhoCEc_EJ

/-- info: 'FormalResearch.SignUncertainty.EJ.congr_ne0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EJ.congr_ne0

/-- info: 'FormalResearch.SignUncertainty.rhoCE_iteratedDeriv_bdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rhoCE_iteratedDeriv_bdd

end FormalResearch.SignUncertainty
