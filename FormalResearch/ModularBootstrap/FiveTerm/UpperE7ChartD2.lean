module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartPsi
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE0Deriv

/-!
# FIVE-U package E7, part 19: `Ψ_δ` is twice differentiable with bounded jets on `(-τ_0/4, ∞)`

`psiDelta_d2`: uniformly in `δ ∈ (0, 1/4)`, `Ψ_δ` and `Ψ_δ'` are differentiable at every `τ > -τ_0/4` and
`|Ψ_δ'|, |Ψ_δ''| ≤ M` there.  Near `τ = 0` (`|τ| < τ_0/4`) this is Cauchy's estimate twice on the holomorphic extension
`Ψ_c` of `E0 (ii)`; for `τ > 0` it is `E0 (iii)` with `psiDelta_hasDerivAt`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- Cauchy's estimate on a disc contained in a ball where `f` is holomorphic and bounded. -/
lemma e7_cauchy_deriv_bound {f : ℂ → ℂ} {r R C : ℝ} {z : ℂ} (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) r))
    (hz : ‖z‖ + R < r) (hb : ∀ w ∈ ball (0 : ℂ) r, ‖f w‖ ≤ C) : ‖deriv f z‖ ≤ C / R := by
  have hsub : closedBall z R ⊆ ball (0 : ℂ) r := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_zero_right]
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < r := by linarith
  have hdc : DiffContOnCl ℂ f (ball z R) := (hf.mono (by rwa [closure_ball _ hR.ne'])).diffContOnCl
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdc (fun w hw => hb w (hsub (sphere_subset_closedBall hw)))

/-- **`Ψ_δ` has bounded second jets on `(-τ_0/4, ∞)`, abstract form** (`FIVE-W` U9): for a family `ψ δ` with a holomorphic extension
`Ψ_c` on `ball 0 τ_0` bounded by `C` (agreeing with `ψ δ` on `|τ| < τ_0`) and, for `τ > 0`, differentiable `ψ δ`, `deriv (ψ δ)`
with `|ψ δ'| ≤ C (1+τ)^{-3/2}`, `|ψ δ''| ≤ C (1+τ)^{-5/2}`, the real jets `ψ δ'`, `ψ δ''` are bounded by `M` and exist at every
`τ > -τ_0/4`.  Instances: `psiDelta_d2` and `psiDeltaOf_d2`. -/
theorem psi_d2_of_ext {ψ : ℝ → ℝ → ℝ} {τ0 C : ℝ} (hτ0 : 0 < τ0) (hC : 0 < C)
    (hext : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∃ Ψc : ℂ → ℂ, DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0) ∧
      (∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (ψ δ τ : ℂ)) ∧ ∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ C)
    (hfar : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ τ : ℝ, 0 < τ →
      DifferentiableAt ℝ (ψ δ) τ ∧ DifferentiableAt ℝ (deriv (ψ δ)) τ ∧
      |deriv (ψ δ) τ| ≤ C * (1 + τ) ^ (-(3 / 2) : ℝ) ∧ |deriv (deriv (ψ δ)) τ| ≤ C * (1 + τ) ^ (-(5 / 2) : ℝ)) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ τ : ℝ, -(τ0 / 4) < τ →
      DifferentiableAt ℝ (ψ δ) τ ∧ DifferentiableAt ℝ (deriv (ψ δ)) τ ∧
        |deriv (ψ δ) τ| ≤ M ∧ |deriv (deriv (ψ δ)) τ| ≤ M := by
  have hM1 : C ≤ max (8 * C / τ0 ^ 2) (max (2 * C / τ0) C) := (le_max_right _ _).trans' (le_max_right _ _)
  have hM2 : 2 * C / τ0 ≤ max (8 * C / τ0 ^ 2) (max (2 * C / τ0) C) := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : 8 * C / τ0 ^ 2 ≤ max (8 * C / τ0 ^ 2) (max (2 * C / τ0) C) := le_max_left _ _
  refine ⟨max (8 * C / τ0 ^ 2) (max (2 * C / τ0) C), lt_max_of_lt_left (by positivity), fun δ hδ0 hδ1 τ hτ => ?_⟩
  obtain ⟨Ψc, hdiff, hreal, hbd⟩ := hext δ hδ0 hδ1
  by_cases hpos : 0 < τ
  · obtain ⟨hd1, hd2, h1, h2⟩ := hfar δ hδ0 hδ1 τ hpos
    have hn1 : (1 + τ) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hn2 : (1 + τ) ^ (-(5 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    refine ⟨hd1, hd2, ?_, ?_⟩
    · nlinarith only [h1, hn1, hC, hM1]
    · nlinarith only [h2, hn2, hC, hM1]
  · have hτ' : |τ| < τ0 / 4 := by rw [abs_lt]; constructor <;> [linarith; linarith [not_lt.1 hpos]]
    have h1diff : DifferentiableOn ℂ (deriv Ψc) (ball (0 : ℂ) τ0) := hdiff.deriv isOpen_ball
    have hb1 : ∀ w ∈ ball (0 : ℂ) (τ0 / 2), ‖deriv Ψc w‖ ≤ C / (τ0 / 2) := by
      intro w hw
      rw [mem_ball, dist_zero_right] at hw
      exact e7_cauchy_deriv_bound (R := τ0 / 2) (by positivity) hdiff (by linarith) hbd
    have hdiff2 : DifferentiableOn ℂ (deriv Ψc) (ball (0 : ℂ) (τ0 / 2)) :=
      h1diff.mono (ball_subset_ball (by linarith))
    have hz : ‖(τ : ℂ)‖ < τ0 / 4 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hτ'
    have hb2 : ‖deriv (deriv Ψc) (τ : ℂ)‖ ≤ C / (τ0 / 2) / (τ0 / 4) :=
      e7_cauchy_deriv_bound (R := τ0 / 4) (by positivity) hdiff2 (by linarith)
        (fun w hw => hb1 w hw)
    have hb1' : ‖deriv Ψc (τ : ℂ)‖ ≤ C / (τ0 / 2) := hb1 _ (by rw [mem_ball, dist_zero_right]; linarith)
    have hψ : ∀ s : ℝ, |s| < τ0 → HasDerivAt (ψ δ) (deriv Ψc (s : ℂ)).re s := by
      intro s hs
      have hmem : (s : ℂ) ∈ ball (0 : ℂ) τ0 := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hs
      have hd : HasDerivAt Ψc (deriv Ψc (s : ℂ)) (s : ℂ) :=
        (hdiff.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
      have heq : (fun x : ℝ => (Ψc (x : ℂ)).re) =ᶠ[𝓝 s] ψ δ := by
        have : ∀ᶠ x in 𝓝 s, |x| < τ0 :=
          (isOpen_lt continuous_abs continuous_const).mem_nhds hs
        filter_upwards [this] with x hx
        rw [hreal x hx, Complex.ofReal_re]
      exact hd.real_of_complex.congr_of_eventuallyEq heq.symm
    have hτ0' : |τ| < τ0 := by linarith
    have hderEq : deriv (ψ δ) =ᶠ[𝓝 τ] fun s : ℝ => (deriv Ψc (s : ℂ)).re := by
      have : ∀ᶠ x in 𝓝 τ, |x| < τ0 := (isOpen_lt continuous_abs continuous_const).mem_nhds hτ0'
      filter_upwards [this] with x hx using (hψ x hx).deriv
    have hmem : (τ : ℂ) ∈ ball (0 : ℂ) τ0 := by
      rw [mem_ball, dist_zero_right]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hτ0'
    have hd1 : HasDerivAt (deriv Ψc) (deriv (deriv Ψc) (τ : ℂ)) (τ : ℂ) :=
      (h1diff.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
    have hd2 : HasDerivAt (deriv (ψ δ)) (deriv (deriv Ψc) (τ : ℂ)).re τ :=
      hd1.real_of_complex.congr_of_eventuallyEq hderEq
    refine ⟨(hψ τ hτ0').differentiableAt, hd2.differentiableAt, ?_, ?_⟩
    · rw [(hψ τ hτ0').deriv]
      calc |(deriv Ψc (τ : ℂ)).re| ≤ ‖deriv Ψc (τ : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ C / (τ0 / 2) := hb1'
        _ = 2 * C / τ0 := by field_simp
        _ ≤ _ := hM2
    · rw [hd2.deriv]
      calc |(deriv (deriv Ψc) (τ : ℂ)).re| ≤ ‖deriv (deriv Ψc) (τ : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ C / (τ0 / 2) / (τ0 / 4) := hb2
        _ = 8 * C / τ0 ^ 2 := by field_simp; ring
        _ ≤ _ := hM3

/-- **`Ψ_δ^{(D)}` has bounded second jets on `(-τ_0/4, ∞)`** over `D : OuterTipDatum` (instance of `psi_d2_of_ext`). -/
theorem psiDeltaOf_d2 (D : OuterTipDatum) :
    ∃ τ0 M : ℝ, 0 < τ0 ∧ 0 < M ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ τ : ℝ, -(τ0 / 4) < τ →
      DifferentiableAt ℝ (UpperE0.psiDeltaOf D δ) τ ∧ DifferentiableAt ℝ (deriv (UpperE0.psiDeltaOf D δ)) τ ∧
      |deriv (UpperE0.psiDeltaOf D δ) τ| ≤ M ∧ |deriv (deriv (UpperE0.psiDeltaOf D δ)) τ| ≤ M := by
  obtain ⟨-, τ0, C, hτ0, hC, h⟩ := UpperE0.e0Of D
  obtain ⟨M, hM, hjet⟩ := psi_d2_of_ext (ψ := UpperE0.psiDeltaOf D) hτ0 hC
    (fun δ hδ0 hδ1 => by
      obtain ⟨⟨Ψc, hdiff, hreal, hbd, -⟩, -⟩ := h δ hδ0 hδ1
      exact ⟨Ψc, hdiff, hreal, hbd⟩)
    (fun δ hδ0 hδ1 τ hpos => by
      obtain ⟨-, hf1, hf2⟩ := ((h δ hδ0 hδ1).2 τ hpos)
      have hd := UpperE0.psiDeltaOf_hasDerivAt D δ hpos
      refine ⟨hd.1.differentiableAt, ?_, hf1, hf2⟩
      have heq : deriv (UpperE0.psiDeltaOf D δ) =ᶠ[𝓝 τ] UpperE0.Psi1Of D.toOuterStripDatum δ := by
        filter_upwards [Ioi_mem_nhds hpos] with s hs
        exact UpperE0.deriv_psiDeltaOf_eq D hs
      exact heq.differentiableAt_iff.2 hd.2.differentiableAt)
  exact ⟨τ0, M, hτ0, hM, hjet⟩

theorem psiDelta_d2 : ∃ τ0 M : ℝ, 0 < τ0 ∧ 0 < M ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ τ : ℝ, -(τ0 / 4) < τ →
    DifferentiableAt ℝ (psiDelta δ) τ ∧ DifferentiableAt ℝ (deriv (psiDelta δ)) τ ∧
      |deriv (psiDelta δ) τ| ≤ M ∧ |deriv (deriv (psiDelta δ)) τ| ≤ M := by
  obtain ⟨-, τ0, C, hτ0, hC, h⟩ := FormalResearch.ModularBootstrap.FiveTerm.UpperE0.e0
  obtain ⟨M, hM, hjet⟩ := psi_d2_of_ext (ψ := psiDelta) hτ0 hC
    (fun δ hδ0 hδ1 => by
      obtain ⟨⟨Ψc, hdiff, hreal, hbd, -⟩, -⟩ := h δ hδ0 hδ1
      exact ⟨Ψc, hdiff, hreal, hbd⟩)
    (fun δ hδ0 hδ1 τ hpos => by
      obtain ⟨-, hf1, hf2⟩ := ((h δ hδ0 hδ1).2 τ hpos)
      have hd := FormalResearch.ModularBootstrap.FiveTerm.UpperE0.psiDelta_hasDerivAt δ hpos
      refine ⟨hd.1.differentiableAt, ?_, hf1, hf2⟩
      have heq : deriv (psiDelta δ) =ᶠ[𝓝 τ] FormalResearch.ModularBootstrap.FiveTerm.UpperE0.Psi1 δ := by
        filter_upwards [Ioi_mem_nhds hpos] with s hs
        exact FormalResearch.ModularBootstrap.FiveTerm.UpperE0.deriv_psiDelta_eq hs
      exact heq.differentiableAt_iff.2 hd.2.differentiableAt)
  exact ⟨τ0, M, hτ0, hM, hjet⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.psiDeltaOf_d2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psiDeltaOf_d2

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.psiDelta_d2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psiDelta_d2

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
