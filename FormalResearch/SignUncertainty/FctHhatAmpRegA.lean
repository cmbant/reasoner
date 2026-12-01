/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctHhatFarWin
public import FormalResearch.SignUncertainty.FctSplittingEdgeDerivK
public import FormalResearch.SignUncertainty.BinetVertical
public import FormalResearch.CohnElkies.PieceCUniform

/-!
# Envelopes of the factors of the combined amplitude `A` of `W̃_ĥ^{warp}` (`fct:ce-band`, "Band and Airy-window positivity of `ĥ_c`")

`Env2` envelopes (`C²` with `‖f‖, ‖f'‖, ‖f''‖ ≤ P`), uniform in `c ≥ 1`, of the Binet factor `τ ↦ e^{B_c(iτ)}` (`binetEnv2`) and of the
compensator `τ ↦ D_{τ₁}(iτ)` (`stripCompD_edge_env2_explicit`, `fctHhatD_env2`).  Class: proved.
-/
@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.FctCompD FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctMoment

namespace FormalResearch.SignUncertainty

open FormalResearch.Asymptotics in
/-- Real-line derivatives of `τ ↦ g(iτ)` for `g` holomorphic on `{Re < 1}`. -/
lemma hasDerivAt_imag_line {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z : ℂ | z.re < 1}) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => g (Complex.I * (t : ℂ))) (Complex.I * deriv g (Complex.I * (τ : ℂ))) τ := by
  have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hmem : Complex.I * (τ : ℂ) ∈ {z : ℂ | z.re < 1} := by simp
  have h1 : HasDerivAt g (deriv g (Complex.I * (τ : ℂ))) (Complex.I * (τ : ℂ)) :=
    (hg.differentiableAt (hopen.mem_nhds hmem)).hasDerivAt
  have h2 : HasDerivAt (fun z : ℂ => Complex.I * z) Complex.I (τ : ℂ) := by
    simpa using (hasDerivAt_id (τ : ℂ)).const_mul Complex.I
  have h3 := (h1.comp (τ : ℂ) h2).comp_ofReal
  simpa [mul_comm] using h3

open FormalResearch.Asymptotics in
/-- The Binet factor `τ ↦ exp(B_c(iτ))` has a `C²` envelope uniform in `c ≥ 1`. -/
theorem binetEnv2 {c : ℝ} (hc : 1 ≤ c) :
    Env2 (fun τ : ℝ => Complex.exp (binetDiff c (Complex.I * (τ : ℂ)))) (fun _ => 4 * Real.exp 1) := by
  have hc0 : 0 < c := by linarith
  have hhol := binetDiff_differentiableOn hc0
  have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hd1 : DifferentiableOn ℂ (deriv (binetDiff c)) {z : ℂ | z.re < 1} := hhol.deriv hopen
  have hcd : ContDiff ℝ 2 (fun t : ℝ => binetDiff c (Complex.I * (t : ℂ))) := by
    have hBc : ContDiffOn ℂ 2 (binetDiff c) {z : ℂ | z.re < 1} := hhol.contDiffOn hopen
    have hline : ContDiff ℝ 2 (fun s : ℝ => Complex.I * (s : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    exact contDiffOn_univ.mp ((hBc.restrict_scalars ℝ).comp hline.contDiffOn (fun s _ => by simp))
  have hG1 : ∀ τ : ℝ, deriv (fun t : ℝ => binetDiff c (Complex.I * (t : ℂ))) τ =
      Complex.I * deriv (binetDiff c) (Complex.I * (τ : ℂ)) := fun τ => (hasDerivAt_imag_line hhol τ).deriv
  have hG2 : ∀ τ : ℝ, deriv (deriv (fun t : ℝ => binetDiff c (Complex.I * (t : ℂ)))) τ =
      Complex.I * (Complex.I * deriv (deriv (binetDiff c)) (Complex.I * (τ : ℂ))) := fun τ => by
    have : deriv (fun t : ℝ => binetDiff c (Complex.I * (t : ℂ))) = fun t : ℝ =>
        Complex.I * deriv (binetDiff c) (Complex.I * (t : ℂ)) := funext hG1
    rw [this]
    exact ((hasDerivAt_imag_line hd1 τ).const_mul Complex.I).deriv
  have hre : ∀ τ : ℝ, (Complex.I * (τ : ℂ)).re ≤ 0 := fun τ => by simp
  have hE : Env2 (fun t : ℝ => binetDiff c (Complex.I * (t : ℂ))) (fun _ => 1) := by
    refine ⟨hcd, fun τ => ⟨?_, ?_, ?_⟩⟩
    · have := binetDiff_norm_le_left hc0 (hre τ)
      have h6 : 1 / (6 * c) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    · rw [hG1, norm_mul, Complex.norm_I, one_mul]
      have := binetDiff_iteratedDeriv_norm_le hc0 (hre τ) (r := 1) le_rfl
      rw [iteratedDeriv_one] at this
      refine this.trans ?_
      norm_num
      have hh := inv_le_one_of_one_le₀ hc
      linarith
    · rw [hG2, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
      have := binetDiff_iteratedDeriv_norm_le hc0 (hre τ) (r := 2) (by norm_num)
      rw [iteratedDeriv_succ, iteratedDeriv_one] at this
      refine this.trans ?_
      have h2 : (2 : ℝ) / (12 * c) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      simpa [Nat.factorial] using h2
  have hb : ∀ τ : ℝ, ‖Complex.exp (binetDiff c (Complex.I * (τ : ℂ)))‖ ≤ Real.exp 1 := fun τ => by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    have := binetDiff_norm_le_left hc0 (hre τ)
    have h6 : 1 / (6 * c) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have := hE.cexp hb
  simpa using this.mono (fun τ => by norm_num; linarith)


/-- `stripCompD_edge_env2` with the envelope constant explicit in `B`, so that it is uniform in `c`:
`P = e^{B₀}(1 + 2S + S²)`, `S = B₀ + B₁ + B₂`. -/
theorem stripCompD_edge_env2_explicit {v : ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hs : HasCompactSupport v) (B : ℕ → ℝ)
    (hB : ∀ r : ℕ, r ≤ 2 → ∀ ζ ∈ closedStrip, ‖stripCompGExt (iteratedDeriv r v) ζ‖ ≤ B r) :
    Env2 (fun τ : ℝ => Complex.exp (stripCompGExt v ((τ : ℂ) * Complex.I)))
      (fun _ => Real.exp (B 0) * (1 + 2 * (B 0 + B 1 + B 2) + (B 0 + B 1 + B 2) ^ 2)) := by
  have hθ : ContDiff ℝ (⊤ : ℕ∞) (fctThetaD v) := contDiff_fctThetaD hv hs
  set G : ℕ → ℝ → ℂ := fun r τ => ((iteratedDeriv r v τ : ℝ) : ℂ) + Complex.I * ((iteratedDeriv r (fctThetaD v) τ : ℝ) : ℂ)
    with hGdef
  have hB0 : ∀ r, r ≤ 2 → 0 ≤ B r := fun r hr =>
    (norm_nonneg _).trans (hB r hr 0 ⟨by simp, by simp⟩)
  have hGn : ∀ r, r ≤ 2 → ∀ τ : ℝ, ‖G r τ‖ ≤ B r := fun r hr τ => by
    have := hB r hr ((τ : ℂ) * Complex.I) ⟨by simp, by simp⟩
    rw [stripCompGExt_left, ← iteratedDeriv_fctThetaD hv hs r] at this
    exact this
  have hGd : ∀ r τ, HasDerivAt (G r) (G (r + 1) τ) τ := fun r τ => by
    have h1 : HasDerivAt (iteratedDeriv r v) (iteratedDeriv (r + 1) v τ) τ := by
      rw [iteratedDeriv_succ]
      exact (((contDiff_iteratedDeriv_infty hv r).differentiable (by simp)) τ).hasDerivAt
    have h2 : HasDerivAt (iteratedDeriv r (fctThetaD v)) (iteratedDeriv (r + 1) (fctThetaD v) τ) τ := by
      rw [iteratedDeriv_succ]
      exact (((contDiff_iteratedDeriv_infty hθ r).differentiable (by simp)) τ).hasDerivAt
    exact h1.ofReal_comp.add (h2.ofReal_comp.const_mul Complex.I)
  have hd0 : deriv (G 0) = G 1 := funext fun τ => (hGd 0 τ).deriv
  have hd1 : deriv (G 1) = G 2 := funext fun τ => (hGd 1 τ).deriv
  have hc : ContDiff ℝ 2 (G 0) := by
    have h1 : ContDiff ℝ 2 (fun τ : ℝ => ((v τ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hv.of_le (by simp))
    have h2 : ContDiff ℝ 2 (fun τ : ℝ => ((fctThetaD v τ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hθ.of_le (by simp))
    simpa [hGdef] using h1.add (contDiff_const.mul h2)
  have hE : Env2 (G 0) (fun _ => B 0 + B 1 + B 2) := by
    refine ⟨hc, fun τ => ?_⟩
    have b0 := hB0 0 (by norm_num); have b1 := hB0 1 (by norm_num); have b2 := hB0 2 (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · linarith [hGn 0 (by norm_num) τ]
    · rw [hd0]; linarith [hGn 1 (by norm_num) τ]
    · rw [hd0, hd1]; linarith [hGn 2 (by norm_num) τ]
  have hb : ∀ τ, ‖Complex.exp (G 0 τ)‖ ≤ Real.exp (B 0) := fun τ => by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hGn 0 (by norm_num) τ))
  have hX := hE.cexp hb
  have hfun : (fun τ : ℝ => Complex.exp (stripCompGExt v ((τ : ℂ) * Complex.I))) = fun τ => Complex.exp (G 0 τ) := by
    funext τ
    rw [stripCompGExt_left]
    simp [hGdef]
  rw [hfun]
  exact hX

/-- **The compensator `τ ↦ D_{τ₁}^{(kind)}(iτ)` has a `C²` envelope uniform in `c ≥ c₀`** (`fct:comp-D` (1)), at the zero value `α = alphaf ε c`,
and `D_{τ₁}(0) = 1` (`g_D(0) = 0`). -/
theorem fctHhatD_env2 (kind : StripKernelChoice) {K4 : ℝ} (hK4 : 1 ≤ K4) {alpha : ℝ → ℝ → ℝ}
    (hα : ∃ Kα c₀ : ℝ, ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c → |alpha ε c| ≤ Kα * c ^ (-(2 / 3 : ℝ))) :
    ∃ (P c₀ : ℝ), ∀ ε c : ℝ, kindEps kind ε → c₀ ≤ c →
      Env2 (fun τ : ℝ => fctDcompAtK kind K4 c (alpha ε c) ((τ : ℂ) * Complex.I)) (fun _ => P) ∧
        fctDcompAtK kind K4 c (alpha ε c) 0 = 1 := by
  obtain ⟨B, c₀, hB⟩ := fctDcomp_vdataK_zero kind hK4 hα
  refine ⟨Real.exp (B 0) * (1 + 2 * (B 0 + B 1 + B 2) + (B 0 + B 1 + B 2) ^ 2), c₀, fun ε c hε hc => ?_⟩
  obtain ⟨v, hv, hs, -, hb, hD, hz⟩ := hB ε c hε hc
  have := stripCompD_edge_env2_explicit hv hs B hb
  have hfun : (fun τ : ℝ => fctDcompAtK kind K4 c (alpha ε c) ((τ : ℂ) * Complex.I)) =
      fun τ : ℝ => Complex.exp (stripCompGExt v ((τ : ℂ) * Complex.I)) := funext fun τ => hD _
  refine ⟨by rw [hfun]; exact this, ?_⟩
  have h0 := hD 0
  simp only [fctDcompK] at h0
  rw [h0, hz, Complex.exp_zero]

/-- info: 'FormalResearch.SignUncertainty.binetEnv2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.binetEnv2

/-- info: 'FormalResearch.SignUncertainty.fctHhatD_env2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.SignUncertainty.fctHhatD_env2

end FormalResearch.SignUncertainty
