module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPShift4
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPExt

/-! # A5 step (4a-ii): the `Hyp` instance of `fp_shift` for the window amplitude

`cauchy_second`: Cauchy estimate `‖f''(z0)‖ ≤ 6 C/ρ²` for `f` holomorphic on `ball z0 ρ`, `‖f‖ ≤ C` there.
`trace_second_bound`: for `A` holomorphic on `ball 0 R` with `‖A u - α - β u‖ ≤ D (1+‖u‖²) + η` (the E10 jet clause), the real trace
`f v = Re A(-v)` has `|f''(v)| ≤ 6 (D (1+(2W+1)²) + η)/W²` for `|v| ≤ W+1`, `W+|v| < R` (disc of radius `W`: the `1/c` error of the jet is divided by `W²`).
`hyp_of_trace`: with a `C^2` shift `e` bounded on `[0, W]`, a global `C^2` extension `Ae` of the real trace satisfies `UpperA5FPShift.Hyp Ae e W B δ1 δ2 e0`
with `B = 6 (D (1+(2W+1)²) + η)/W²`; with `D ~ λ²`, `η ~ 1/c`, `W ~ c^{2/3}` this is `O(λ²)`.
Class: proved. -/

@[expose] public section

open Set Filter Topology Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPHypA

open UpperA5FPShift UpperA5FPExt

theorem cauchy_second {f : ℂ → ℂ} {z0 : ℂ} {ρ C : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (ball z0 ρ))
    (hb : ∀ w ∈ ball z0 ρ, ‖f w‖ ≤ C) : ‖deriv (deriv f) z0‖ ≤ 6 * C / ρ ^ 2 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb z0 (mem_ball_self hρ))
  -- first derivative bound on `ball z0 (2ρ/3)`
  have h1 : ∀ w ∈ ball z0 (2 * ρ / 3), ‖deriv f w‖ ≤ C / (ρ / 3) := by
    intro w hw
    have hsub : closedBall w (ρ / 3) ⊆ ball z0 ρ := by
      intro x hx
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [mem_ball, dist_eq_norm]
      rw [mem_ball, dist_eq_norm] at hw
      calc ‖x - z0‖ = ‖(x - w) + (w - z0)‖ := by ring_nf
        _ ≤ ‖x - w‖ + ‖w - z0‖ := norm_add_le _ _
        _ < ρ := by linarith only [hx, hw]
    have hdc : DiffContOnCl ℂ f (ball w (ρ / 3)) :=
      (hf.mono (by rw [closure_ball _ (by positivity)]; exact hsub)).diffContOnCl
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdc
      (fun x hx => hb x (hsub (sphere_subset_closedBall hx)))
  have hd1 : DifferentiableOn ℂ (deriv f) (ball z0 ρ) := hf.deriv isOpen_ball
  have hsub2 : closedBall z0 (ρ / 2) ⊆ ball z0 (2 * ρ / 3) := by
    intro x hx
    rw [mem_closedBall] at hx; rw [mem_ball]; linarith only [hx, hρ]
  have hdc2 : DiffContOnCl ℂ (deriv f) (ball z0 (ρ / 2)) :=
    ((hd1.mono (by rw [closure_ball _ (by positivity)]; exact closedBall_subset_ball (by linarith only [hρ]))).diffContOnCl)
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z0) (R := ρ / 2) (f := deriv f)
    (by positivity) hdc2 (fun x hx => h1 x (hsub2 (sphere_subset_closedBall hx)))
  calc ‖deriv (deriv f) z0‖ ≤ C / (ρ / 3) / (ρ / 2) := this
    _ = 6 * C / ρ ^ 2 := by field_simp; ring

theorem trace_second_bound {A : ℂ → ℂ} {R D η W : ℝ} {α β : ℂ}
    (hA : DifferentiableOn ℂ A (ball 0 R))
    (hE : ∀ u ∈ ball (0 : ℂ) R, ‖A u - α - β * u‖ ≤ D * (1 + ‖u‖ ^ 2) + η)
    (hD : 0 ≤ D) (hW : 0 < W) {v : ℝ} (hv : |v| ≤ W + 1) (hvR : 2 * W + 1 < R) :
    |deriv (deriv (fun x : ℝ => (A ((-x : ℝ) : ℂ)).re)) v| ≤ 6 * (D * (1 + (2 * W + 1) ^ 2) + η) / W ^ 2 := by
  set g : ℂ → ℂ := fun z => A (-z) with hg
  set Eg : ℂ → ℂ := fun z => g z - α + β * z with hEg
  have hball : ∀ z ∈ ball (0 : ℂ) R, -z ∈ ball (0 : ℂ) R := fun z hz => by
    rwa [mem_ball, dist_zero_right, norm_neg, ← dist_zero_right, ← mem_ball]
  have hgd : DifferentiableOn ℂ g (ball 0 R) :=
    hA.comp differentiable_neg.differentiableOn (fun z hz => hball z hz)
  have hEgd : DifferentiableOn ℂ Eg (ball 0 R) :=
    (hgd.sub_const α).add ((differentiableOn_const β).mul differentiableOn_id)
  have hgdA : ∀ z ∈ ball (0 : ℂ) R, DifferentiableAt ℂ g z := fun z hz =>
    hgd.differentiableAt (isOpen_ball.mem_nhds hz)
  have hgd' : DifferentiableOn ℂ (deriv g) (ball 0 R) := hgd.deriv isOpen_ball
  -- Cauchy
  have hsub : ball (v : ℂ) W ⊆ ball (0 : ℂ) R := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_ball, dist_zero_right]
    have : ‖(v : ℂ)‖ = |v| := by rw [Complex.norm_real, Real.norm_eq_abs]
    calc ‖w‖ = ‖(w - v) + (v : ℂ)‖ := by ring_nf
      _ ≤ ‖w - v‖ + ‖(v : ℂ)‖ := norm_add_le _ _
      _ < R := by linarith only [hw, this, hv, hvR]
  have hbd : ∀ w ∈ ball (v : ℂ) W, ‖Eg w‖ ≤ D * (1 + (2 * W + 1) ^ 2) + η := by
    intro w hw
    have hw' := hsub hw
    rw [mem_ball, dist_eq_norm] at hw
    have hv' : ‖(v : ℂ)‖ = |v| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hn : ‖w‖ ≤ 2 * W + 1 := by
      calc ‖w‖ = ‖(w - v) + (v : ℂ)‖ := by ring_nf
        _ ≤ ‖w - v‖ + ‖(v : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 * W + 1 := by linarith only [hw, hv', hv]
    have h1 := hE (-w) (hball w hw')
    have h2 : ‖Eg w‖ = ‖A (-w) - α - β * (-w)‖ := by
      simp only [hEg, hg]; congr 1; ring
    rw [h2]
    refine h1.trans ?_
    rw [norm_neg]
    have : ‖w‖ ^ 2 ≤ (2 * W + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith only [this, hD]
  have hcs := cauchy_second hW (hEgd.mono hsub) hbd
  -- relate `deriv (deriv Eg)` to `deriv (deriv g)`
  have hdEg : ∀ z ∈ ball (0 : ℂ) R, deriv Eg z = deriv g z + β := by
    intro z hz
    have h1 : HasDerivAt Eg (deriv g z - 0 + β * 1) z :=
      (((hgdA z hz).hasDerivAt.sub_const α).add ((hasDerivAt_id z).const_mul β)).congr_deriv (by simp)
    rw [h1.deriv]; ring
  have hv0 : (v : ℂ) ∈ ball (0 : ℂ) R := hsub (mem_ball_self hW)
  have hev : deriv Eg =ᶠ[𝓝 (v : ℂ)] fun z => deriv g z + β := by
    filter_upwards [isOpen_ball.mem_nhds hv0] with z hz using hdEg z hz
  have hgg : HasDerivAt (deriv g) (deriv (deriv g) v) v :=
    (hgd'.differentiableAt (isOpen_ball.mem_nhds hv0)).hasDerivAt
  have hEE : deriv (deriv Eg) v = deriv (deriv g) v := by
    rw [hev.deriv_eq]
    exact (hgg.add_const β).deriv
  -- real trace
  have hreal1 : ∀ x : ℝ, |x| < R → HasDerivAt (fun y : ℝ => (g y).re) (deriv g x).re x := by
    intro x hx
    have hm : (x : ℂ) ∈ ball (0 : ℂ) R := by rwa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact (hgdA _ hm).hasDerivAt.real_of_complex
  have hvR' : |v| < R := by linarith only [hv, hvR, hW]
  have hfeq : (fun x : ℝ => (A ((-x : ℝ) : ℂ)).re) = fun y : ℝ => (g y).re := by
    funext x; simp [hg]
  rw [hfeq]
  have hevf : deriv (fun y : ℝ => (g y).re) =ᶠ[𝓝 v] fun x : ℝ => (deriv g x).re := by
    have : IsOpen {x : ℝ | |x| < R} := isOpen_lt continuous_abs continuous_const
    filter_upwards [this.mem_nhds hvR'] with x hx using (hreal1 x hx).deriv
  rw [hevf.deriv_eq]
  have := hgg.real_of_complex
  rw [this.deriv, ← hEE]
  calc |(deriv (deriv Eg) v).re| ≤ ‖deriv (deriv Eg) v‖ := Complex.abs_re_le_norm _
    _ ≤ _ := hcs

theorem hyp_of_trace {A : ℂ → ℂ} {R D η W e0 δ1 δ2 : ℝ} {α β : ℂ} {e : ℝ → ℝ}
    (hA : DifferentiableOn ℂ A (ball 0 R))
    (hE : ∀ u ∈ ball (0 : ℂ) R, ‖A u - α - β * u‖ ≤ D * (1 + ‖u‖ ^ 2) + η)
    (hD : 0 ≤ D) (hW : 2 ≤ W) (hR : 2 * W + 2 < R) (he : ContDiff ℝ 2 e)
    (he0 : 0 ≤ e0) (he0' : e0 ≤ 1 / 4) (hδ1 : 0 ≤ δ1) (hδ1' : δ1 ≤ 1 / 4) (hδ2 : 0 ≤ δ2)
    (heb : ∀ w ∈ Icc (0 : ℝ) W, |e w| ≤ e0 ∧ |deriv e w| ≤ δ1 ∧ |deriv (deriv e) w| ≤ δ2) :
    ∃ Ae : ℝ → ℝ, Hyp Ae e W (6 * (D * (1 + (2 * W + 1) ^ 2) + η) / W ^ 2) δ1 δ2 e0 ∧
      ∀ v : ℝ, |v| < W + 2 → Ae v = (A ((-v : ℝ) : ℂ)).re := by
  have hW0 : 0 < W := by linarith only [hW]
  have hcd := realTrace_contDiffOn hA 2
  obtain ⟨Ae, hAe, hagree⟩ := smooth_ext (by linarith only [hW] : (0 : ℝ) < W + 2) (by linarith only [hW, hR] : W + 2 < R) hcd
  refine ⟨Ae, ⟨hAe, he, hW, ?_, hδ1, hδ1', hδ2, he0, he0', ?_, heb⟩, hagree⟩
  · have hB : 0 ≤ 6 * (D * (1 + (2 * W + 1) ^ 2) + η) / W ^ 2 := by
      have := trace_second_bound (A := A) (R := R) (D := D) (η := η) (W := W) (α := α) (β := β) hA hE hD hW0
        (v := 0) (by simp; linarith only [hW]) (by linarith only [hR])
      exact (abs_nonneg _).trans this
    exact hB
  · intro v hv
    have hv1 : |v| ≤ W + 1 := by
      exact abs_le.mpr ⟨by linarith only [hv.1, hW], hv.2⟩
    have hv2 : |v| < W + 2 := by linarith only [hv1]
    rw [(ext_deriv hagree hv2).2]
    exact trace_second_bound hA hE hD hW0 hv1 (by linarith only [hR])

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPHypA.hyp_of_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hyp_of_trace

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPHypA.cauchy_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_second

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPHypA.trace_second_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trace_second_bound

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPHypA
