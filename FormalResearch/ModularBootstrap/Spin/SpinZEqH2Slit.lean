module

public import FormalResearch.ModularBootstrap.Spin.SpinZChartDescent

/-!
# SPIN-Z: `isl:eq-H2` for every bounded even real-symmetric holomorphic function on `Omega_{b_t}`

Paper II, `spinning_integer_multipliers.tex`, `isl:H0`, `isl:eq-H2`.  `eq_H2_slit`: let `G` be bounded
and holomorphic on the slit strip `Omega_{b_t}`, even (`G(-b) = G(b)`) and real-symmetric
(`G(conj b) = conj G(b)`).  By `exists_descent`, `G = Ghat o zeta_{b_t}` for a unique `Ghat` on
`{Re zeta > 0}`; if `Ghat` is continuous up to `Re zeta = 0` (the existence of the boundary values
`h_slit`, `h_edge` of the paper), then at every `0 <= b < b_t`

`Re G(b) = (2/pi) int_0^1 Re Ghat(-i v) xi/(xi^2 + v^2) dv + (2/pi) int_0^1 Re Ghat(zeta(u(s) + i/2)) xi/(1 + xi^2 s^2) ds`,

`xi = zeta_{b_t}(b)`.  The boundary values are identified with the limits of `G` from inside `Omega`:
`eq_H2_slit_value` (`h_slit(v) = lim_{eps -> 0+} Re G(x(v) + i eps)`) and `eq_H2_edge_value`
(`h_edge(s) = lim_{eps -> 0+} Re G(u(s) + i(1/2 - eps)) = Re Ghat(-i/s)`).

Scope.  `G` is the real part of nothing here: it is a bounded holomorphic function (the case the
paper applies, `H^{(8)}_{Phi,j}` and `P(e^{-F_*}; zeta)`); a bounded harmonic function is `Re` of a
holomorphic function whose conjugate need not be bounded, and is not covered.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

lemma tendsto_shift {Ghat : ℂ → ℂ} (hc : ContinuousOn Ghat {ζ : ℂ | 0 ≤ ζ.re}) {ζ : ℂ}
    (hζ : 0 ≤ ζ.re) :
    Tendsto (fun ε : ℝ => Ghat (ζ + (ε : ℂ))) (𝓝[>] 0) (𝓝 (Ghat ζ)) := by
  have hct : ContinuousWithinAt Ghat {ζ : ℂ | 0 ≤ ζ.re} ζ := hc ζ hζ
  have h1 : Tendsto (fun ε : ℝ => ζ + (ε : ℂ)) (𝓝[>] 0) (𝓝[{ζ : ℂ | 0 ≤ ζ.re}] ζ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Continuous fun ε : ℝ => ζ + (ε : ℂ) := by fun_prop
      have h := this.tendsto 0
      simp only [Complex.ofReal_zero, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Complex.add_re, Complex.ofReal_re]
      have : (0 : ℝ) < ε := hε
      linarith
  exact hct.tendsto.comp h1

/-- Boundedness on the open half-plane extends to the closed half-plane by continuity. -/
lemma closed_halfPlane_bdd {Ghat : ℂ → ℂ} {C : ℝ} (hc : ContinuousOn Ghat {ζ : ℂ | 0 ≤ ζ.re})
    (hC : ∀ ζ : ℂ, 0 < ζ.re → ‖Ghat ζ‖ ≤ C) : ∀ ζ : ℂ, 0 ≤ ζ.re → ‖Ghat ζ‖ ≤ C := by
  intro ζ hζ
  refine le_of_tendsto (tendsto_shift hc hζ).norm ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply hC
  simp only [Complex.add_re, Complex.ofReal_re]
  have : (0 : ℝ) < ε := hε
  linarith

/-- Real symmetry on the open half-plane extends to the closed half-plane by continuity. -/
lemma closed_halfPlane_symm {Ghat : ℂ → ℂ} (hc : ContinuousOn Ghat {ζ : ℂ | 0 ≤ ζ.re})
    (hs : ∀ ζ : ℂ, 0 < ζ.re → Ghat (starRingEnd ℂ ζ) = starRingEnd ℂ (Ghat ζ)) :
    ∀ ζ : ℂ, 0 ≤ ζ.re → Ghat (starRingEnd ℂ ζ) = starRingEnd ℂ (Ghat ζ) := by
  intro ζ hζ
  have h1 : Tendsto (fun ε : ℝ => Ghat (starRingEnd ℂ ζ + (ε : ℂ))) (𝓝[>] 0) (𝓝 (Ghat (starRingEnd ℂ ζ))) :=
    tendsto_shift hc (by simpa using hζ)
  have h2 : Tendsto (fun ε : ℝ => starRingEnd ℂ (Ghat (ζ + (ε : ℂ)))) (𝓝[>] 0)
      (𝓝 (starRingEnd ℂ (Ghat ζ))) :=
    ((Complex.continuous_conj.tendsto _).comp (tendsto_shift hc hζ))
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  have := hs (ζ + (ε : ℂ)) (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)
  rw [map_add, Complex.conj_ofReal] at this
  exact this.symm

lemma realMem_slitStrip {bt b : ℝ} (hb0 : 0 ≤ b) (hb : b < bt) : (b : ℂ) ∈ slitStrip bt := by
  refine ⟨by simp, ?_⟩
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and, not_le]
  rw [abs_of_nonneg hb0]; exact hb

/-- **`isl:eq-H2`** for every bounded even real-symmetric holomorphic `G` on `Omega_{b_t}`
whose descent `Ghat` is continuous up to the boundary `Re zeta = 0`. -/
theorem eq_H2_slit {bt : ℝ} (hbt : 0 < bt) {G Ghat : ℂ → ℂ} {C : ℝ}
    (hd : DifferentiableOn ℂ G (slitStrip bt)) (hC : ∀ b ∈ slitStrip bt, ‖G b‖ ≤ C)
    (heven : ∀ b ∈ slitStrip bt, G (-b) = G b)
    (hsymm : ∀ b ∈ slitStrip bt, G (starRingEnd ℂ b) = starRingEnd ℂ (G b))
    (hrel : ∀ b ∈ slitStrip bt, Ghat (zetaB (aOfBt bt) b) = G b)
    (hc : ContinuousOn Ghat {ζ : ℂ | 0 ≤ ζ.re})
    {b : ℝ} (hb0 : 0 ≤ b) (hb : b < bt) :
    (G (b : ℂ)).re =
      2 / π * (∫ v in (0 : ℝ)..1, (Ghat (-Complex.I * (v : ℂ))).re *
          (zetaReal bt b / (zetaReal bt b ^ 2 + v ^ 2))) +
      2 / π * (∫ s in (0 : ℝ)..1,
          (Ghat (zetaB (aOfBt bt) ((edgeU (aOfBt bt) s : ℂ) + Complex.I / 2))).re *
          (zetaReal bt b / (1 + zetaReal bt b ^ 2 * s ^ 2))) := by
  obtain ⟨G₁, hG₁d, hG₁C, hG₁s, hG₁r⟩ := exists_descent hbt hd hC heven hsymm
  have hagree : ∀ ζ : ℂ, 0 < ζ.re → Ghat ζ = G₁ ζ := by
    intro ζ hζ
    obtain ⟨b', hb', rfl⟩ := zetaB_surj hbt hζ
    rw [hrel b' hb', hG₁r b' hb']
  have hGd : DifferentiableOn ℂ Ghat {ζ : ℂ | 0 < ζ.re} :=
    hG₁d.congr (fun ζ hζ => hagree ζ hζ)
  have hGC : ∀ ζ : ℂ, 0 < ζ.re → ‖Ghat ζ‖ ≤ C := fun ζ hζ => by rw [hagree ζ hζ]; exact hG₁C ζ hζ
  have hGs : ∀ ζ : ℂ, 0 < ζ.re → Ghat (starRingEnd ℂ ζ) = starRingEnd ℂ (Ghat ζ) := by
    intro ζ hζ
    rw [hagree ζ hζ, hagree _ (by simpa using hζ), hG₁s ζ hζ]
  have key := eq_H2 hbt (Ghat := Ghat) hc hGd (closed_halfPlane_bdd hc hGC)
    (closed_halfPlane_symm hc hGs) hb0 hb
  rw [← key, hrel _ (realMem_slitStrip hb0 hb)]

/-- Slit boundary value of `eq_H2_slit`: `h_slit(v) = lim_{eps -> 0+} Re G(x(v) + i eps) = Re Ghat(-i v)`. -/
theorem eq_H2_slit_value' {bt : ℝ} (hbt : 0 < bt) {G Ghat : ℂ → ℂ}
    (hrel : ∀ b ∈ slitStrip bt, Ghat (zetaB (aOfBt bt) b) = G b)
    (hc : ContinuousOn Ghat {ζ : ℂ | 0 ≤ ζ.re}) {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    Tendsto (fun ε : ℝ => (G ((slitX (aOfBt bt) v : ℂ) + (ε : ℂ) * Complex.I)).re) (𝓝[>] 0)
      (𝓝 (Ghat (-Complex.I * (v : ℂ))).re) := by
  have hA := aOfBt_pos hbt
  have hz := zetaB_slit_tendsto hA hv0 hv1
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 / 2 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)) fun ε hε => hε
  have hct : ContinuousWithinAt Ghat {ζ : ℂ | 0 ≤ ζ.re} (-Complex.I * (v : ℂ)) :=
    hc _ (by simp)
  have h1 : Tendsto (fun ε : ℝ => zetaB (aOfBt bt) ((slitX (aOfBt bt) v : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝[{ζ : ℂ | 0 ≤ ζ.re}] (-Complex.I * (v : ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hz, ?_⟩
    filter_upwards [hmem] with ε hε
    have hb : ((slitX (aOfBt bt) v : ℂ) + (ε : ℂ) * Complex.I) ∈ slitStrip bt := by
      refine ⟨by simp [abs_of_pos hε.1]; linarith [hε.2], ?_⟩
      simp [hε.1.ne']
    exact (zetaB_re_pos hbt hb).le
  have h2 := (Complex.continuous_re.tendsto _).comp (hct.tendsto.comp h1)
  refine h2.congr' ?_
  filter_upwards [hmem] with ε hε
  have hb : ((slitX (aOfBt bt) v : ℂ) + (ε : ℂ) * Complex.I) ∈ slitStrip bt := by
    refine ⟨by simp [abs_of_pos hε.1]; linarith [hε.2], ?_⟩
    simp [hε.1.ne']
  simp only [Function.comp, hrel _ hb]

lemma edgePoint_mem {bt u ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    (u : ℂ) + ((1 / 2 - ε : ℝ) : ℂ) * Complex.I ∈ slitStrip bt := by
  have him : ((u : ℂ) + ((1 / 2 - ε : ℝ) : ℂ) * Complex.I).im = 1 / 2 - ε := by simp
  refine ⟨?_, ?_⟩
  · rw [him, abs_of_pos (by linarith)]; linarith
  · rw [him]; intro h; linarith [h.1]

/-- `zeta_{b_t}` is continuous at the upper strip edge point `u + i/2`, `u != 0`. -/
lemma zetaB_continuousAt_edge {A : ℝ} (hA : 0 ≤ A) {u : ℝ} (hu : u ≠ 0) :
    ContinuousAt (zetaB A) ((u : ℂ) + Complex.I / 2) := by
  have hb : (u : ℂ) + Complex.I / 2 = (u : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hcos : Real.cos (π * (1 / 2)) = 0 := by
    rw [show π * (1 / 2) = π / 2 by ring]; exact Real.cos_pi_div_two
  have hsin : Real.sin (π * (1 / 2)) = 1 := by
    rw [show π * (1 / 2) = π / 2 by ring]; exact Real.sin_pi_div_two
  have hs : Complex.sinh (π * ((u : ℂ) + Complex.I / 2)) = ((Real.cosh (π * u) : ℝ) : ℂ) * Complex.I := by
    rw [hb, sinh_pi_add_I, hcos, hsin]; push_cast; ring
  have hc : Complex.cosh (π * ((u : ℂ) + Complex.I / 2)) = ((Real.sinh (π * u) : ℝ) : ℂ) * Complex.I := by
    rw [hb, cosh_pi_add_I, hcos, hsin]; push_cast; ring
  have hz : (A : ℂ) - Complex.sinh (π * ((u : ℂ) + Complex.I / 2)) ^ 2 ∈ Complex.slitPlane := by
    rw [hs]
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    simp only [Complex.sub_re, Complex.ofReal_re, sq_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    nlinarith [Real.cosh_pos (π * u), hA]
  have hcne : Complex.cosh (π * ((u : ℂ) + Complex.I / 2)) ≠ 0 := by
    rw [hc]
    refine mul_ne_zero ?_ Complex.I_ne_zero
    have : Real.sinh (π * u) ≠ 0 := by
      intro e
      have := Real.sinh_eq_zero.mp e
      rcases mul_eq_zero.mp this with h | h
      · exact Real.pi_ne_zero h
      · exact hu h
    exact_mod_cast this
  unfold zetaB
  exact ((csqrt_differentiableAt (f := fun b => (A : ℂ) - Complex.sinh (π * b) ^ 2)
    (by fun_prop) hz).div (by fun_prop) hcne).continuousAt

/-- Strip-edge boundary value of `eq_H2_slit`:
`h_edge(s) = lim_{eps -> 0+} Re G(u(s) + i(1/2 - eps)) = Re Ghat(-i/s)`. -/
theorem eq_H2_edge_value {bt : ℝ} (hbt : 0 < bt) {G Ghat : ℂ → ℂ}
    (hrel : ∀ b ∈ slitStrip bt, Ghat (zetaB (aOfBt bt) b) = G b)
    (hc : ContinuousOn Ghat {ζ : ℂ | 0 ≤ ζ.re}) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun ε : ℝ => (G ((edgeU (aOfBt bt) s : ℂ) + ((1 / 2 - ε : ℝ) : ℂ) * Complex.I)).re)
      (𝓝[>] 0) (𝓝 (Ghat (-Complex.I / (s : ℂ))).re) := by
  have hA := aOfBt_pos hbt
  set u := edgeU (aOfBt bt) s with hudef
  have hu := sinh_edgeU hA.le hs0 hs1
  have hu0 : u ≠ 0 := by
    intro e
    rw [← hudef, e] at hu
    simp at hu
    have h1 : 0 < √((1 + aOfBt bt) / (1 - s ^ 2)) :=
      Real.sqrt_pos.mpr (div_pos (by linarith) (by nlinarith))
    rcases hu with h | h
    · exact hs0.ne' h
    · exact h1.ne' h
  have hz0 : zetaB (aOfBt bt) ((u : ℂ) + Complex.I / 2) = -Complex.I / (s : ℂ) :=
    zetaB_edge hA.le hs0 hs1 hu
  have hcont := zetaB_continuousAt_edge hA.le hu0
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 / 2 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)) fun ε hε => hε
  have hpath : Tendsto (fun ε : ℝ => (u : ℂ) + ((1 / 2 - ε : ℝ) : ℂ) * Complex.I) (𝓝[>] 0)
      (𝓝 ((u : ℂ) + Complex.I / 2)) := by
    have : Continuous fun ε : ℝ => (u : ℂ) + ((1 / 2 - ε : ℝ) : ℂ) * Complex.I := by fun_prop
    have h := this.tendsto 0
    have e : (u : ℂ) + (((1 / 2 - 0 : ℝ)) : ℂ) * Complex.I = (u : ℂ) + Complex.I / 2 := by
      push_cast; ring
    simp only [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hζ : Tendsto (fun ε : ℝ => zetaB (aOfBt bt) ((u : ℂ) + ((1 / 2 - ε : ℝ) : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝[{ζ : ℂ | 0 ≤ ζ.re}] (-Complex.I / (s : ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← hz0]; exact hcont.tendsto.comp hpath
    · filter_upwards [hmem] with ε hε
      have hb := edgePoint_mem (bt := bt) (u := u) hε.1 hε.2
      exact (zetaB_re_pos hbt hb).le
  have hct : ContinuousWithinAt Ghat {ζ : ℂ | 0 ≤ ζ.re} (-Complex.I / (s : ℂ)) := hc _ (by simp)
  have h2 := (Complex.continuous_re.tendsto _).comp (hct.tendsto.comp hζ)
  refine h2.congr' ?_
  filter_upwards [hmem] with ε hε
  have hb := edgePoint_mem (bt := bt) (u := u) hε.1 hε.2
  simp only [Function.comp, hrel _ hb]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eq_H2_slit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eq_H2_slit

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eq_H2_edge_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eq_H2_edge_value

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.eq_H2_slit_value'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.eq_H2_slit_value'

end FormalResearch.ModularBootstrap.Spin.SpinZ
