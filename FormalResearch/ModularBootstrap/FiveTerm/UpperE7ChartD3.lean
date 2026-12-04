module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7ChartD2

/-!
# FIVE-U package E7, part 21: `Ψ_δ` has three bounded derivatives on `|τ| < τ_0/8` (E7.8 input)

`psiDelta_d3`: uniformly in `δ ∈ (0, 1/4)`, for `|τ| < τ_0/8`: `Ψ_δ, Ψ_δ', Ψ_δ''` are differentiable at `τ`
and `|Ψ_δ'|, |Ψ_δ''|, |Ψ_δ'''| ≤ M` (Cauchy's estimate three times on the holomorphic extension of `E0 (ii)`).
Together with `tauHat_jet` away from the tip this gives the Lipschitz bound for `τ̂''` (`UpperE7TauLip2`). Class: proved.
-/

@[expose] public section

open Filter Topology Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-- Real trace of a holomorphic function: a real derivative chain. -/
lemma e7_real_trace {Ψc : ℂ → ℂ} {f : ℝ → ℝ} {r : ℝ} (_hr : 0 < r) (hdiff : DifferentiableOn ℂ Ψc (ball (0 : ℂ) r))
    (hreal : ∀ s : ℝ, |s| < r → Ψc (s : ℂ) = (f s : ℂ)) {s : ℝ} (hs : |s| < r) :
    HasDerivAt f (deriv Ψc (s : ℂ)).re s := by
  have hmem : (s : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hs
  have hd : HasDerivAt Ψc (deriv Ψc (s : ℂ)) (s : ℂ) :=
    (hdiff.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
  have heq : (fun x : ℝ => (Ψc (x : ℂ)).re) =ᶠ[𝓝 s] f := by
    have : ∀ᶠ x in 𝓝 s, |x| < r := (isOpen_lt continuous_abs continuous_const).mem_nhds hs
    filter_upwards [this] with x hx
    rw [hreal x hx, Complex.ofReal_re]
  exact hd.real_of_complex.congr_of_eventuallyEq heq.symm

/-- **`Ψ_δ` has three bounded derivatives on `|τ| < τ_0/8`, abstract form** (`FIVE-W` U9): from a holomorphic extension `Ψ_c` on
`ball 0 τ_0` bounded by `C` agreeing with `ψ δ` on `|τ| < τ_0` (Cauchy's estimate three times).  Instances: `psiDelta_d3`,
`psiDeltaOf_d3`. -/
theorem psi_d3_of_ext {ψ : ℝ → ℝ → ℝ} {τ0 C : ℝ} (hτ0 : 0 < τ0) (hC : 0 < C)
    (hext : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∃ Ψc : ℂ → ℂ, DifferentiableOn ℂ Ψc (ball (0 : ℂ) τ0) ∧
      (∀ τ : ℝ, |τ| < τ0 → Ψc (τ : ℂ) = (ψ δ τ : ℂ)) ∧ ∀ z ∈ ball (0 : ℂ) τ0, ‖Ψc z‖ ≤ C) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ τ : ℝ, |τ| < τ0 / 8 →
    HasDerivAt (ψ δ) (deriv (ψ δ) τ) τ ∧ HasDerivAt (deriv (ψ δ)) (deriv (deriv (ψ δ)) τ) τ ∧
      HasDerivAt (deriv (deriv (ψ δ))) (deriv (deriv (deriv (ψ δ))) τ) τ ∧
      |deriv (ψ δ) τ| ≤ M ∧ |deriv (deriv (ψ δ)) τ| ≤ M ∧
      |deriv (deriv (deriv (ψ δ))) τ| ≤ M := by
  refine ⟨C / (τ0 / 2) + C / (τ0 / 2) / (τ0 / 4) + C / (τ0 / 2) / (τ0 / 4) / (τ0 / 8) + 1,
    by positivity, fun δ hδ0 hδ1 τ hτ => ?_⟩
  obtain ⟨Ψc, hdiff, hreal, hbd⟩ := hext δ hδ0 hδ1
  have p1 : 0 ≤ C / (τ0 / 2) := by positivity
  have p2 : 0 ≤ C / (τ0 / 2) / (τ0 / 4) := by positivity
  have p3 : 0 ≤ C / (τ0 / 2) / (τ0 / 4) / (τ0 / 8) := by positivity
  have hd1 : DifferentiableOn ℂ (deriv Ψc) (ball (0 : ℂ) τ0) := hdiff.deriv isOpen_ball
  have hb1 : ∀ w ∈ ball (0 : ℂ) (τ0 / 2), ‖deriv Ψc w‖ ≤ C / (τ0 / 2) := by
    intro w hw
    rw [mem_ball, dist_zero_right] at hw
    exact e7_cauchy_deriv_bound (R := τ0 / 2) (by positivity) hdiff (by linarith) hbd
  have hd1' : DifferentiableOn ℂ (deriv Ψc) (ball (0 : ℂ) (τ0 / 2)) := hd1.mono (ball_subset_ball (by linarith))
  have hd2 : DifferentiableOn ℂ (deriv (deriv Ψc)) (ball (0 : ℂ) (τ0 / 2)) := hd1'.deriv isOpen_ball
  have hb2 : ∀ w ∈ ball (0 : ℂ) (τ0 / 4), ‖deriv (deriv Ψc) w‖ ≤ C / (τ0 / 2) / (τ0 / 4) := by
    intro w hw
    rw [mem_ball, dist_zero_right] at hw
    exact e7_cauchy_deriv_bound (R := τ0 / 4) (by positivity) hd1' (by linarith) hb1
  have hd2' : DifferentiableOn ℂ (deriv (deriv Ψc)) (ball (0 : ℂ) (τ0 / 4)) := hd2.mono (ball_subset_ball (by linarith))
  have hz : ‖(τ : ℂ)‖ < τ0 / 8 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hτ
  have hb3 : ‖deriv (deriv (deriv Ψc)) (τ : ℂ)‖ ≤ C / (τ0 / 2) / (τ0 / 4) / (τ0 / 8) :=
    e7_cauchy_deriv_bound (R := τ0 / 8) (by positivity) hd2' (by linarith) hb2
  have hb2z : ‖deriv (deriv Ψc) (τ : ℂ)‖ ≤ C / (τ0 / 2) / (τ0 / 4) :=
    hb2 _ (by rw [mem_ball, dist_zero_right]; linarith)
  have hb1z : ‖deriv Ψc (τ : ℂ)‖ ≤ C / (τ0 / 2) :=
    hb1 _ (by rw [mem_ball, dist_zero_right]; linarith)
  have hτ0' : ∀ s : ℝ, |s| < τ0 / 2 → |s| < τ0 := fun s hs => by linarith
  -- real chain
  have e1 : ∀ s : ℝ, |s| < τ0 → HasDerivAt (ψ δ) (deriv Ψc (s : ℂ)).re s :=
    fun s hs => e7_real_trace hτ0 hdiff hreal hs
  have eq1 : ∀ s : ℝ, |s| < τ0 → deriv (ψ δ) s = (deriv Ψc (s : ℂ)).re := fun s hs => (e1 s hs).deriv
  have eq1ev : ∀ s : ℝ, |s| < τ0 → deriv (ψ δ) =ᶠ[𝓝 s] fun t : ℝ => (deriv Ψc (t : ℂ)).re := fun s hs => by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hs] with x hx using eq1 x hx
  have e2 : ∀ s : ℝ, |s| < τ0 / 2 → HasDerivAt (deriv (ψ δ)) (deriv (deriv Ψc) (s : ℂ)).re s := by
    intro s hs
    have hmem : (s : ℂ) ∈ ball (0 : ℂ) (τ0 / 2) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hs
    have hd : HasDerivAt (deriv Ψc) (deriv (deriv Ψc) (s : ℂ)) (s : ℂ) :=
      (hd1'.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
    exact hd.real_of_complex.congr_of_eventuallyEq (eq1ev s (hτ0' s hs))
  have eq2 : ∀ s : ℝ, |s| < τ0 / 2 → deriv (deriv (ψ δ)) s = (deriv (deriv Ψc) (s : ℂ)).re :=
    fun s hs => (e2 s hs).deriv
  have eq2ev : ∀ s : ℝ, |s| < τ0 / 4 → deriv (deriv (ψ δ)) =ᶠ[𝓝 s] fun t : ℝ => (deriv (deriv Ψc) (t : ℂ)).re :=
    fun s hs => by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (show |s| < τ0 / 4 from hs)] with x hx
      exact eq2 x (by linarith)
  have e3 : HasDerivAt (deriv (deriv (ψ δ))) (deriv (deriv (deriv Ψc)) (τ : ℂ)).re τ := by
    have hmem : (τ : ℂ) ∈ ball (0 : ℂ) (τ0 / 4) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hd : HasDerivAt (deriv (deriv Ψc)) (deriv (deriv (deriv Ψc)) (τ : ℂ)) (τ : ℂ) :=
      (hd2'.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
    exact hd.real_of_complex.congr_of_eventuallyEq (eq2ev τ (by linarith))
  have hτ1 : |τ| < τ0 := by linarith
  have hτ2 : |τ| < τ0 / 2 := by linarith
  refine ⟨(e1 τ hτ1).congr_deriv (eq1 τ hτ1).symm, (e2 τ hτ2).congr_deriv (eq2 τ hτ2).symm, ?_, ?_, ?_, ?_⟩
  · exact e3.congr_deriv e3.deriv.symm
  · rw [eq1 τ hτ1]
    exact ((Complex.abs_re_le_norm _).trans hb1z).trans (by linarith)
  · rw [eq2 τ hτ2]
    exact ((Complex.abs_re_le_norm _).trans hb2z).trans (by linarith)
  · rw [e3.deriv]
    exact ((Complex.abs_re_le_norm _).trans hb3).trans (by linarith)


/-- **`Ψ_δ^{(D)}` has three bounded derivatives on `|τ| < τ_0/8`** over `D : OuterTipDatum` (instance of `psi_d3_of_ext`). -/
theorem psiDeltaOf_d3 (D : OuterTipDatum) : ∃ τ0 M : ℝ, 0 < τ0 ∧ 0 < M ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ τ : ℝ, |τ| < τ0 / 8 →
    HasDerivAt (UpperE0.psiDeltaOf D δ) (deriv (UpperE0.psiDeltaOf D δ) τ) τ ∧
      HasDerivAt (deriv (UpperE0.psiDeltaOf D δ)) (deriv (deriv (UpperE0.psiDeltaOf D δ)) τ) τ ∧
      HasDerivAt (deriv (deriv (UpperE0.psiDeltaOf D δ))) (deriv (deriv (deriv (UpperE0.psiDeltaOf D δ))) τ) τ ∧
      |deriv (UpperE0.psiDeltaOf D δ) τ| ≤ M ∧ |deriv (deriv (UpperE0.psiDeltaOf D δ)) τ| ≤ M ∧
      |deriv (deriv (deriv (UpperE0.psiDeltaOf D δ))) τ| ≤ M := by
  obtain ⟨-, τ0, C, hτ0, hC, h⟩ := UpperE0.e0Of D
  obtain ⟨M, hM, hjet⟩ := psi_d3_of_ext (ψ := UpperE0.psiDeltaOf D) hτ0 hC (fun δ hδ0 hδ1 => by
    obtain ⟨⟨Ψc, hdiff, hreal, hbd, -⟩, -⟩ := h δ hδ0 hδ1
    exact ⟨Ψc, hdiff, hreal, hbd⟩)
  exact ⟨τ0, M, hτ0, hM, hjet⟩

theorem psiDelta_d3 : ∃ τ0 M : ℝ, 0 < τ0 ∧ 0 < M ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ τ : ℝ, |τ| < τ0 / 8 →
    HasDerivAt (psiDelta δ) (deriv (psiDelta δ) τ) τ ∧ HasDerivAt (deriv (psiDelta δ)) (deriv (deriv (psiDelta δ)) τ) τ ∧
      HasDerivAt (deriv (deriv (psiDelta δ))) (deriv (deriv (deriv (psiDelta δ))) τ) τ ∧
      |deriv (psiDelta δ) τ| ≤ M ∧ |deriv (deriv (psiDelta δ)) τ| ≤ M ∧
      |deriv (deriv (deriv (psiDelta δ))) τ| ≤ M := by
  obtain ⟨-, τ0, C, hτ0, hC, h⟩ := FormalResearch.ModularBootstrap.FiveTerm.UpperE0.e0
  obtain ⟨M, hM, hjet⟩ := psi_d3_of_ext (ψ := psiDelta) hτ0 hC (fun δ hδ0 hδ1 => by
    obtain ⟨⟨Ψc, hdiff, hreal, hbd, -⟩, -⟩ := h δ hδ0 hδ1
    exact ⟨Ψc, hdiff, hreal, hbd⟩)
  exact ⟨τ0, M, hτ0, hM, hjet⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.psiDeltaOf_d3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psiDeltaOf_d3

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.psiDelta_d3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psiDelta_d3

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
