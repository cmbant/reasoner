module

public import FormalResearch.ModularBootstrap.Mixtures.JetsComplexTaylor

/-!
# Complex Taylor expansion of `log G_outer^{(w,A)}` at the tip (`ctu:jets` (b))

`constant_term_universality.tex`, Lemma ctu.2 (b): `log G_outer^{(w,A)}(z) = g₁ z + g₂ z² + g₃ z³ + O(z⁴)` as a complex
`z → 0`, with `g₁ = g1OutWA`, `g₂ = g2OutWA`, `g₃ = g3OutWA` (the real jet `jet_logGoutWAR` along `0⁺` identifies the Taylor
coefficients of a holomorphic logarithm).  Proved.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory Asymptotics
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter

namespace FormalResearch.ModularBootstrap.Mixtures

/-- **`ctu:jets` (b), complex Taylor expansion of `log G_outer^{(w,A)}`**: near the tip there are `ρ > 0` and `L`
holomorphic on `|z| < ρ` with `G_outer^{(w,A)} = exp L` on `closure Ω ∩ {|z| < ρ}` (so `G_outer^{(w,A)}` extends zero-free
across `z = 0`), `L(0) = 0` and `L(z) = g₁ z + g₂ z² + g₃ z³ + O(z⁴)`. -/
theorem exists_log_GoutWA_taylor {w : ℕ} (hw : 1 ≤ w) {A : ℝ → ℝ} (hA : JetAmplitude A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball (0 : ℂ) ρ) ∧
      (∀ z ∈ closure halfDisc, ‖z‖ < ρ → GoutWA w A z = Complex.exp (L z)) ∧ L 0 = 0 ∧
      (fun z : ℂ => L z - (((g1OutWA w hw hA : ℝ) : ℂ) * z + ((g2OutWA w hw hA : ℝ) : ℂ) * z ^ 2 +
        ((g3OutWA w hw hA : ℝ) : ℂ) * z ^ 3)) =O[𝓝 0] fun z => z ^ 4 := by
  obtain ⟨Gl, ρ, hρ, hρ4, hGd, hGl⟩ := goutWA_local w hA
  have h0 : Gl 0 = 1 := by
    rw [← hGl 0 zero_mem_closure_halfDisc (by simpa using hρ)]; exact goutWA_zero w hA
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp
    (hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))) 1 one_pos
  set ρ' : ℝ := min r ρ with hρ'
  have hρ'pos : 0 < ρ' := lt_min hr hρ
  have hslit : ∀ z : ℂ, ‖z‖ < ρ' → Gl z ∈ Complex.slitPlane := by
    intro z hz
    have := hball (x := z) (by rw [dist_zero_right]; exact lt_of_lt_of_le hz (min_le_left _ _))
    rw [h0, dist_eq_norm] at this
    have hre : 0 < (Gl z).re := by
      have := Complex.abs_re_le_norm (Gl z - 1)
      have h2 := (abs_lt.mp (lt_of_le_of_lt this ‹‖Gl z - 1‖ < 1›)).1
      simp at h2; linarith
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hdiff : DifferentiableOn ℂ (fun z => Complex.log (Gl z)) (ball (0 : ℂ) ρ') := by
    intro z hz
    have hzn : ‖z‖ < ρ' := by simpa using hz
    have hzρ : ‖z‖ < ρ := lt_of_lt_of_le hzn (min_le_right _ _)
    exact ((hGd.differentiableAt (isOpen_ball.mem_nhds (by simpa using hzρ))).clog (hslit z hzn)
      ).differentiableWithinAt
  have hreal : ∀ x : ℝ, 0 < x → x < ρ' →
      Complex.log (Gl (x : ℂ)) = ((logGoutWAR w A x : ℝ) : ℂ) := by
    intro x hx0 hxρ
    have hxρ' : ‖(x : ℂ)‖ < ρ' := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact hxρ
    have hxρ0 : ‖(x : ℂ)‖ < ρ := lt_of_lt_of_le hxρ' (min_le_right _ _)
    have hx4 : x < 1 / 4 := by
      have : x < ρ := lt_of_lt_of_le hxρ (min_le_right _ _)
      linarith
    have hxc : (x : ℂ) ∈ closure halfDisc :=
      subset_closure ⟨by simpa [abs_of_pos hx0] using (by linarith : x < 1), by simpa using hx0⟩
    obtain ⟨he, hpos, -⟩ := goutWA_real_eq (w := w) hA hx0 hx4
    rw [← hGl _ hxc hxρ0, he, logGoutWAR, ← Complex.ofReal_log hpos.le]
  obtain ⟨t0, t1, t2, t3⟩ := taylor_of_real_segment hρ'pos hdiff hreal (jet_logGoutWAR hw hA)
  refine ⟨ρ', hρ'pos, fun z => Complex.log (Gl z), hdiff, fun z hz hzn => ?_, ?_, ?_⟩
  · have hzρ : ‖z‖ < ρ := lt_of_lt_of_le hzn (min_le_right _ _)
    rw [hGl z hz hzρ, Complex.exp_log]
    exact (Complex.mem_slitPlane_iff.mp (hslit z hzn)).elim (fun h => by
      intro h'; rw [h'] at h; simp at h) (fun h => by intro h'; rw [h'] at h; simp at h)
  · simp [h0]
  · have h := isBigO_taylor_four hρ'pos hdiff (c0 := 0) (by simpa using t0) t1 t2 t3
    exact h.congr_left (fun z => by ring)

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.exists_log_GoutWA_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_log_GoutWA_taylor

end FormalResearch.ModularBootstrap.Mixtures
