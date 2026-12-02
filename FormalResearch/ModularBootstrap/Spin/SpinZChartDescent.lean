module

public import FormalResearch.ModularBootstrap.Spin.SpinZChartCover

/-!
# SPIN-Z: descent of an even function on `Omega_{b_t}` to the right half-plane (`isl:H0`)

`isl:eq-H2` is stated for every bounded even real-symmetric function `h` on the slit strip
`Omega_{b_t}`; `zeta_{b_t}` is a two-to-one branched cover `Omega_{b_t} -> {Re zeta > 0}` with
fibres `{b, -b}` and branch point `b = 0` (`SpinZChartCover`).  This module proves the descent:

`exists_descent`: a bounded holomorphic `G` on `Omega_{b_t}` with `G(-b) = G(b)` and
`G(conj b) = conj G(b)` is `G = Ghat o zeta_{b_t}` for a unique `Ghat` which is holomorphic and
bounded on `{Re zeta > 0}` and satisfies `Ghat(conj zeta) = conj Ghat(zeta)`.  Holomorphy is by the
local inverse of `zeta_{b_t}` at every point other than `zeta_{b_t}(0)`, and by the removable
singularity theorem at `zeta_{b_t}(0)`.
-/

@[expose] public section

open Real Complex Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-- Local descent: if `Ghat o f = G` on an open set `U`, `f` holomorphic on `U` with `f' b_0 != 0`,
then `Ghat` is complex differentiable at `f b_0`. -/
lemma differentiableAt_of_comp_eq {f G Ghat : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hG : DifferentiableOn ℂ G U) {b₀ : ℂ} (hb₀ : b₀ ∈ U)
    (hd : deriv f b₀ ≠ 0) (hrel : ∀ b ∈ U, Ghat (f b) = G b) : DifferentiableAt ℂ Ghat (f b₀) := by
  have hna : U ∈ 𝓝 b₀ := hU.mem_nhds hb₀
  have han : AnalyticAt ℂ f b₀ := hf.analyticAt hna
  have hs : HasStrictDerivAt f (deriv f b₀) b₀ := han.hasStrictDerivAt
  set φ := hs.localInverse f (deriv f b₀) b₀ hd with hφ
  have hφd : HasStrictDerivAt φ (deriv f b₀)⁻¹ (f b₀) := hs.to_localInverse hd
  have hleft : φ (f b₀) = b₀ := (hs.eventually_left_inverse hd).self_of_nhds
  have hright : ∀ᶠ y in 𝓝 (f b₀), f (φ y) = y := hs.eventually_right_inverse hd
  have hcont : ContinuousAt φ (f b₀) := hφd.hasDerivAt.continuousAt
  have hmem : ∀ᶠ y in 𝓝 (f b₀), φ y ∈ U := by
    apply hcont.eventually_mem
    rw [hleft]; exact hna
  have heq : (fun y => G (φ y)) =ᶠ[𝓝 (f b₀)] Ghat := by
    filter_upwards [hright, hmem] with y h1 h2
    rw [← hrel (φ y) h2, h1]
  have hGd : DifferentiableAt ℂ G (φ (f b₀)) := by
    rw [hleft]; exact hG.differentiableAt hna
  exact (hGd.comp (f b₀) hφd.hasDerivAt.differentiableAt).congr_of_eventuallyEq heq.symm

/-- **Descent (`isl:H0`)**. -/
theorem exists_descent {bt : ℝ} (hbt : 0 < bt) {G : ℂ → ℂ} {C : ℝ}
    (hd : DifferentiableOn ℂ G (slitStrip bt)) (hC : ∀ b ∈ slitStrip bt, ‖G b‖ ≤ C)
    (heven : ∀ b ∈ slitStrip bt, G (-b) = G b)
    (hsymm : ∀ b ∈ slitStrip bt, G (starRingEnd ℂ b) = starRingEnd ℂ (G b)) :
    ∃ Ghat : ℂ → ℂ, DifferentiableOn ℂ Ghat {ζ : ℂ | 0 < ζ.re} ∧
      (∀ ζ : ℂ, 0 < ζ.re → ‖Ghat ζ‖ ≤ C) ∧
      (∀ ζ : ℂ, 0 < ζ.re → Ghat (starRingEnd ℂ ζ) = starRingEnd ℂ (Ghat ζ)) ∧
      ∀ b ∈ slitStrip bt, Ghat (zetaB (aOfBt bt) b) = G b := by
  classical
  set A := aOfBt bt with hAdef
  let Ghat : ℂ → ℂ := fun ζ => if h : ∃ b ∈ slitStrip bt, zetaB A b = ζ then G h.choose else 0
  have hrel : ∀ b ∈ slitStrip bt, Ghat (zetaB A b) = G b := by
    intro b hb
    have h : ∃ b' ∈ slitStrip bt, zetaB A b' = zetaB A b := ⟨b, hb, rfl⟩
    simp only [Ghat, h, ↓reduceDIte]
    obtain ⟨hm, he⟩ := h.choose_spec
    rcases zetaB_fiber hbt hb hm he.symm with h1 | h1
    · rw [h1]
    · rw [h1, heven b hb]
  have hT : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
  have hbdd : ∀ ζ : ℂ, 0 < ζ.re → ‖Ghat ζ‖ ≤ C := by
    intro ζ hζ
    obtain ⟨b, hb, rfl⟩ := zetaB_surj hbt hζ
    rw [hrel b hb]; exact hC b hb
  have hconj : ∀ ζ : ℂ, 0 < ζ.re → Ghat (starRingEnd ℂ ζ) = starRingEnd ℂ (Ghat ζ) := by
    intro ζ hζ
    obtain ⟨b, hb, rfl⟩ := zetaB_surj hbt hζ
    rw [← zetaB_conj (sub_sinh_sq_mem_slitPlane hbt hb), hrel b hb,
      hrel _ (slitStrip_conj hb), hsymm b hb]
  refine ⟨Ghat, ?_, hbdd, hconj, hrel⟩
  -- holomorphy away from the branch value
  set pt : ℂ := zetaB A 0 with hpt
  have h0 : (0 : ℂ) ∈ slitStrip bt := zeroMem_slitStrip hbt
  have hdiff : ∀ ζ₀ : ℂ, 0 < ζ₀.re → ζ₀ ≠ pt → DifferentiableAt ℂ Ghat ζ₀ := by
    intro ζ₀ hζ₀ hne
    obtain ⟨b₀, hb₀, rfl⟩ := zetaB_surj hbt hζ₀
    have hb0 : b₀ ≠ 0 := by rintro rfl; exact hne rfl
    exact differentiableAt_of_comp_eq (isOpen_slitStrip bt) (zetaB_differentiableOn_slit hbt) hd hb₀
      (zetaB_deriv_ne_zero_of_ne hbt hb₀ hb0) hrel
  have hptT : 0 < pt.re := zetaB_re_pos hbt h0
  have hptim : pt.im = 0 := by
    have h := zetaB_real (A := A) (b := 0) (by simp; exact (aOfBt_pos hbt).le)
    simp only [Complex.ofReal_zero] at h
    rw [hpt, h]; exact Complex.ofReal_im _
  -- the removable singularity
  have hbd : BddAbove (norm ∘ Ghat '' ({ζ : ℂ | 0 < ζ.re} \ {pt})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hbdd ζ hζ.1
  have hd' : DifferentiableOn ℂ Ghat ({ζ : ℂ | 0 < ζ.re} \ {pt}) := by
    intro ζ hζ
    exact (hdiff ζ hζ.1 hζ.2).differentiableWithinAt
  have hU := Complex.differentiableOn_update_limUnder_of_bddAbove (hT.mem_nhds hptT) hd' hbd
  set L := limUnder (𝓝[≠] pt) Ghat with hL
  -- identify the limit with `G 0`
  have hcontU : ContinuousAt (Function.update Ghat pt L) pt :=
    (hU.differentiableAt (hT.mem_nhds hptT)).continuousAt
  let path : ℝ → ℂ := fun δ => (δ : ℂ) * (1 + Complex.I)
  have hpath0 : Tendsto path (𝓝[>] 0) (𝓝 0) := by
    have : Continuous path := by fun_prop
    have h := this.tendsto 0
    simp only [path, Complex.ofReal_zero, zero_mul] at h ⊢
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < 1 / 4 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)) fun δ hδ => hδ
  have hpathQ : ∀ᶠ δ : ℝ in 𝓝[>] 0, path δ ∈ quarterStrip := by
    filter_upwards [hev] with δ hδ
    simp only [path, quarterStrip, Set.mem_ofPred_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im]
    refine ⟨by linarith [hδ.1], by linarith [hδ.1], by linarith [hδ.2]⟩
  have hζB : ContinuousAt (zetaB A) 0 := (zetaB_differentiableAt_slit hbt h0).continuousAt
  have hζpath : Tendsto (fun δ => zetaB A (path δ)) (𝓝[>] 0) (𝓝 pt) :=
    (hζB.tendsto.comp hpath0)
  have h1 : Tendsto (fun δ => Function.update Ghat pt L (zetaB A (path δ))) (𝓝[>] 0) (𝓝 L) := by
    have := hcontU.tendsto.comp hζpath
    rw [Function.update_self] at this
    exact this
  have h2 : Tendsto (fun δ => G (path δ)) (𝓝[>] 0) (𝓝 (G 0)) := by
    have hG0 : ContinuousAt G 0 := (hd.differentiableAt ((isOpen_slitStrip bt).mem_nhds h0)).continuousAt
    exact hG0.tendsto.comp hpath0
  have h3 : (fun δ => Function.update Ghat pt L (zetaB A (path δ))) =ᶠ[𝓝[>] 0] fun δ => G (path δ) := by
    filter_upwards [hpathQ] with δ hδ
    have hq := zetaB_mem_fourthQuadrant (aOfBt_pos hbt) hδ
    have hne : zetaB A (path δ) ≠ pt := by
      intro e; have := hq.2; rw [e, hptim] at this; exact lt_irrefl _ this
    rw [Function.update_of_ne hne, hrel _ (slitStrip_of_quarter hδ)]
  have hLG : L = G 0 := tendsto_nhds_unique (h1.congr' h3) h2
  have hfun : Function.update Ghat pt L = Ghat := by
    funext ζ
    by_cases h : ζ = pt
    · subst h
      rw [Function.update_self, hLG, hpt, hrel 0 h0]
    · rw [Function.update_of_ne h]
  rwa [hfun] at hU

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.exists_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.exists_descent

end FormalResearch.ModularBootstrap.Spin.SpinZ
