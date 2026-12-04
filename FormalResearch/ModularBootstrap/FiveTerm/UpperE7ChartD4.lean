module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartD3

/-!
# FIVE-U package E7, part 99: `Ψ_δ` is `C^∞` on `|τ| < τ_0` with uniform derivative bounds of every order

From the holomorphic extension of `E0 (ii)` (`Ψc` on `ball 0 τ_0`, `‖Ψc‖ ≤ C`):

* `psiDelta_contDiffOn`: `ContDiffOn ℝ ⊤ (psiDelta δ) (Ioo (-τ_0) τ_0)` for every `δ ∈ (0, 1/4)`;
* `psiDelta_iter_bound`: for every `n`, `|iteratedDeriv n (psiDelta δ) τ| ≤ M_n` on `|τ| < τ_0 / 2^n`, `M_n` independent of `δ`
  (Cauchy's estimate `n` times).

Class: proved.
-/

@[expose] public section

open Filter Topology Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- The Cauchy constants: `B_0 = C`, `B_{n+1} = B_n 2^{n+1} / τ_0`. -/
noncomputable def cauchyConst (C τ0 : ℝ) : ℕ → ℝ
  | 0 => C
  | n + 1 => cauchyConst C τ0 n * 2 ^ (n + 1) / τ0

lemma cauchyConst_nonneg {C τ0 : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ0) : ∀ n, 0 ≤ cauchyConst C τ0 n
  | 0 => hC
  | n + 1 => by
    have := cauchyConst_nonneg hC hτ n
    simp only [cauchyConst]; positivity

/-- Iterated Cauchy estimate on shrinking balls. -/
lemma iteratedDeriv_cauchy_bound {f : ℂ → ℂ} {τ0 C : ℝ} (hτ : 0 < τ0) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) τ0))
    (hb : ∀ z ∈ ball (0 : ℂ) τ0, ‖f z‖ ≤ C) :
    ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n f) (ball (0 : ℂ) τ0) ∧
      ∀ z ∈ ball (0 : ℂ) (τ0 / 2 ^ n), ‖iteratedDeriv n f z‖ ≤ cauchyConst C τ0 n := by
  intro n
  induction n with
  | zero => exact ⟨by simpa using hf, fun z hz => by simpa [cauchyConst] using hb z (by simpa using hz)⟩
  | succ n ih =>
    obtain ⟨hd, hbn⟩ := ih
    have hdn : DifferentiableOn ℂ (iteratedDeriv (n + 1) f) (ball (0 : ℂ) τ0) := by
      rw [iteratedDeriv_succ]; exact hd.deriv isOpen_ball
    refine ⟨hdn, fun z hz => ?_⟩
    rw [iteratedDeriv_succ]
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have hr : 0 < τ0 / 2 ^ n := by positivity
    have hdn' : DifferentiableOn ℂ (iteratedDeriv n f) (ball (0 : ℂ) (τ0 / 2 ^ n)) :=
      hd.mono (ball_subset_ball (by
        rw [div_le_iff₀ hp]; nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n)]))
    have hz' : ‖z‖ < τ0 / 2 ^ (n + 1) := by rwa [mem_ball, dist_zero_right] at hz
    have h2 : τ0 / 2 ^ (n + 1) = τ0 / 2 ^ n / 2 := by rw [pow_succ]; field_simp
    have := e7_cauchy_deriv_bound (f := iteratedDeriv n f) (r := τ0 / 2 ^ n) (R := τ0 / 2 ^ n / 2) (C := cauchyConst C τ0 n)
      (z := z) (by positivity) hdn' (by rw [h2] at hz'; linarith) hbn
    refine this.trans (le_of_eq ?_)
    simp only [cauchyConst]
    field_simp
    ring

/-- **Uniform Cauchy bounds, abstract form** (`FIVE-W` U9): from a holomorphic extension `Ψ_c` on `ball 0 τ_0` bounded by `C` agreeing
with `ψ δ` on `|τ| < τ_0`: `ψ δ ∈ C^∞(-τ_0, τ_0)` and `|ψ^{(n)}(τ)| ≤ B_n` on `|τ| < τ_0 / 2^n`.  Instances: `psiDelta_smooth`,
`psiDeltaOf_smooth`. -/
theorem psi_smooth_of_ext {ψ : ℝ → ℝ → ℝ} {τ0 C : ℝ} (hτ0 : 0 < τ0)
    (hext : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∃ Ψc : ℂ → ℂ, DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0) ∧
      (∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (ψ δ τ : ℂ)) ∧ ∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ C) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    ContDiffOn ℝ ⊤ (ψ δ) (Ioo (-τ0) τ0) ∧
      ∀ n : ℕ, ∀ τ : ℝ, |τ| < τ0 / 2 ^ n → |iteratedDeriv n (ψ δ) τ| ≤ cauchyConst C τ0 n := by
  intro δ hδ0 hδ1
  obtain ⟨Ψc, hdiff, hreal, hbd⟩ := hext δ hδ0 hδ1
  have hbd' : ∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ C := hbd
  have hnorm : ∀ s : ℝ, s ∈ Ioo (-τ0) τ0 → (s : ℂ) ∈ ball (0 : ℂ) τ0 := fun s hs => by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hs.1, hs.2⟩
  refine ⟨?_, ?_⟩
  · have h1 : ContDiffOn ℂ ⊤ Ψc (ball (0 : ℂ) τ0) := hdiff.contDiffOn isOpen_ball
    have h2 : ContDiffOn ℝ ⊤ Ψc (ball (0 : ℂ) τ0) := h1.restrict_scalars ℝ
    have h3 : ContDiffOn ℝ ⊤ (fun s : ℝ => Ψc (s : ℂ)) (Ioo (-τ0) τ0) :=
      h2.comp Complex.ofRealCLM.contDiff.contDiffOn hnorm
    have h4 : ContDiffOn ℝ ⊤ (fun s : ℝ => (Ψc (s : ℂ)).re) (Ioo (-τ0) τ0) :=
      Complex.reCLM.contDiff.comp_contDiffOn h3
    refine h4.congr (fun s hs => ?_)
    have : |s| < τ0 := abs_lt.2 ⟨hs.1, hs.2⟩
    rw [hreal s this, Complex.ofReal_re]
  · intro n
    obtain ⟨hdn, hbn⟩ := iteratedDeriv_cauchy_bound hτ0 hdiff hbd' n
    -- real trace of the `n`-th derivative
    have key : ∀ n : ℕ, ∀ s : ℝ, |s| < τ0 / 2 ^ n →
        iteratedDeriv n (ψ δ) s = (iteratedDeriv n Ψc (s : ℂ)).re := by
      intro n
      induction n with
      | zero =>
        intro s hs
        have : |s| < τ0 := by simpa using hs
        simp [hreal s this]
      | succ n ih =>
        intro s hs
        have hr : 0 < τ0 / 2 ^ n := by positivity
        have hlt : τ0 / 2 ^ (n + 1) ≤ τ0 / 2 ^ n := by
          apply div_le_div_of_nonneg_left hτ0.le (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hs' : |s| < τ0 / 2 ^ n := lt_of_lt_of_le hs hlt
        have hev : iteratedDeriv n (ψ δ) =ᶠ[nhds s] fun t : ℝ => (iteratedDeriv n Ψc (t : ℂ)).re := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hs'] with t ht using ih t ht
        have hmem : (s : ℂ) ∈ ball (0 : ℂ) τ0 := by
          rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
          exact lt_of_lt_of_le hs' (div_le_self hτ0.le (one_le_pow₀ (by norm_num)))
        have hd : HasDerivAt (iteratedDeriv n Ψc) (deriv (iteratedDeriv n Ψc) (s : ℂ)) (s : ℂ) :=
          ((iteratedDeriv_cauchy_bound hτ0 hdiff hbd' n).1.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
        rw [iteratedDeriv_succ, iteratedDeriv_succ]
        rw [hev.deriv_eq]
        exact hd.real_of_complex.deriv
    intro τ hτ
    rw [key n τ hτ]
    exact ((Complex.abs_re_le_norm _).trans (hbn _ (by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hτ)))


/-- **Uniform Cauchy bounds for `Ψ_δ^{(D)}`** over `D : OuterTipDatum` (instance of `psi_smooth_of_ext`). -/
theorem psiDeltaOf_smooth (D : OuterTipDatum) : ∃ τ0 C : ℝ, 0 < τ0 ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    ContDiffOn ℝ ⊤ (UpperE0.psiDeltaOf D δ) (Ioo (-τ0) τ0) ∧
      ∀ n : ℕ, ∀ τ : ℝ, |τ| < τ0 / 2 ^ n → |iteratedDeriv n (UpperE0.psiDeltaOf D δ) τ| ≤ cauchyConst C τ0 n := by
  obtain ⟨-, τ0, C, hτ0, hC, h⟩ := UpperE0.e0Of D
  refine ⟨τ0, C, hτ0, hC, psi_smooth_of_ext (ψ := UpperE0.psiDeltaOf D) hτ0 (fun δ hδ0 hδ1 => ?_)⟩
  obtain ⟨⟨Ψc, hdiff, hreal, hbd, -⟩, -⟩ := h δ hδ0 hδ1
  exact ⟨Ψc, hdiff, hreal, hbd⟩

/-- **Uniform Cauchy bounds for `Ψ_δ`**: for all `δ ∈ (0, 1/4)`, `|τ| < τ_0 / 2^n`, `|ψ^{(n)}(τ)| ≤ B_n` and `ψ ∈ C^∞(-τ_0, τ_0)`. -/
theorem psiDelta_smooth : ∃ τ0 C : ℝ, 0 < τ0 ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    ContDiffOn ℝ ⊤ (psiDelta δ) (Ioo (-τ0) τ0) ∧
      ∀ n : ℕ, ∀ τ : ℝ, |τ| < τ0 / 2 ^ n → |iteratedDeriv n (psiDelta δ) τ| ≤ cauchyConst C τ0 n := by
  obtain ⟨-, τ0, C, hτ0, hC, h⟩ := FormalResearch.ModularBootstrap.FiveTerm.UpperE0.e0
  refine ⟨τ0, C, hτ0, hC, psi_smooth_of_ext (ψ := psiDelta) hτ0 (fun δ hδ0 hδ1 => ?_)⟩
  obtain ⟨⟨Ψc, hdiff, hreal, hbd, -⟩, -⟩ := h δ hδ0 hδ1
  exact ⟨Ψc, hdiff, hreal, hbd⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.psiDeltaOf_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psiDeltaOf_smooth

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.psiDelta_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psiDelta_smooth

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
