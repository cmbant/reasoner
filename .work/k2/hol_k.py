p='FctSplittingHol.lean'; t=open(p).read()
s=t.index('/-- `K₀(·, ξ₁) A_ε` is holomorphic on `S` when `D_{τ₁}` is')
e=t.index("/-- info: 'FormalResearch.SignUncertainty.ctHG_ne_zero_of_band'")
region=t[s:e]
new = '''/-- `K₀(·, ξ₁) A^{(kind)}_ε` is holomorphic on `S` when `D_{τ₁}` is (`stripG`, `φ_kill`, `H_0/G_ε`, `K₀` are). -/
lemma fctWarpKAK_differentiableOn (kind : StripKernelChoice) {K4 ε c L1 α : ℝ} (hc : 0 < c)
    (hD : DifferentiableOn ℂ (fctDcompAtK kind K4 c α) strip) (hH : DifferentiableOn ℂ (ctHGk kind ε) strip) :
    DifferentiableOn ℂ (fctWarpKAK kind K4 ε c L1 α) strip := by
  have hK0 : DifferentiableOn ℂ (fun t : ℂ => mellinK0 c t (fctXi1 L1)) strip :=
    (differentiableOn_mellinK0 hc _).mono strip_subset_edgeStrip
  have hG : DifferentiableOn ℂ stripG strip := differentiableOn_stripG.mono strip_subset_edgeStrip
  have hP : DifferentiableOn ℂ (FctPhiKill.phiKill (c ^ (-(1 / 12 : ℝ)))) strip := by
    refine (FctPhiKill.differentiableOn_phiPQ 8 8 _).mono fun t ht => ?_
    intro h
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.ofReal_re] at this
    linarith [ht.1, Real.rpow_pos_of_pos hc (-(1 / 12 : ℝ))]
  unfold fctWarpKAK fctWarpAK
  exact hK0.mul (((hG.add (differentiableOn_const _ |>.mul hP)).mul hD).mul hH)

/-- The star case of `fctWarpKAK_differentiableOn`. -/
lemma fctWarpKA_differentiableOn {K4 ε c L1 α : ℝ} (hc : 0 < c) (hD : DifferentiableOn ℂ (fctDcompAt K4 c α) strip) :
    DifferentiableOn ℂ (fctWarpKA K4 ε c L1 α) strip :=
  fctWarpKAK_differentiableOn .star (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) hc hD (ctHG_differentiableOn ε)

/-- **`Ψ_c` is holomorphic on `S = {0 < Re ζ < 1}`**, kind-generic (`(fct:A-Psi-def)`). -/
theorem fctPsiK_differentiableOn (kind : StripKernelChoice) {K4 ε c L1 α : ℝ} (hc : 0 < c)
    (hDh : DifferentiableOn ℂ (fctDcompAtK kind K4 c α) strip)
    (hDc : ContinuousOn (fctDcompAtK kind K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAtK kind K4 c α ζ‖ ≤ B)
    (hH : DifferentiableOn ℂ (ctHGk kind ε) strip)
    (hHc : ContinuousOn (ctHGk kind ε) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1})
    (hHb : ∃ M : ℝ, ∀ᶠ ζ in 𝓝[closedStrip \\ {0}] (0 : ℂ), ‖ctHGk kind ε ζ‖ ≤ M * ‖ζ‖ ^ (-(5 / 2 : ℝ))) :
    DifferentiableOn ℂ (fctPsiK kind K4 ε c L1 α) strip := by
  obtain ⟨r, M, hr, hM, hbd⟩ := fctWarpKAK_near_zero kind (K4 := K4) (ε := ε) (L1 := L1) (α := α) hc hDb hHb
  have hseg := differentiableOn_segIntegral (f := fctWarpKAK kind K4 ε c L1 α)
    (fctWarpKAK_differentiableOn kind hc hDh hH)
    (fun ζ hζ => fctWarpKAK_segment_integrable kind hc hDc hDb hHc hHb hζ.1.le hζ.2) hr hM
    (fun t ht hrt => hbd t ht.1.le ht.2 (fun h => by have := ht.1; rw [h] at this; simp at this) hrt)
  have hK0 : DifferentiableOn ℂ (fun t : ℂ => mellinK0 c t (fctXi1 L1)) strip :=
    (differentiableOn_mellinK0 hc _).mono strip_subset_edgeStrip
  have : fctPsiK kind K4 ε c L1 α = fun ζ : ℂ => (mellinK0 c ζ (fctXi1 L1))⁻¹ *
      (ζ * ∫ s in (0 : ℝ)..1, fctWarpKAK kind K4 ε c L1 α ((s : ℂ) * ζ)) := rfl
  rw [this]
  exact hK0.inv (fun ζ hζ => mellinK0_ne_zero c hζ.2 _) |>.mul hseg

/-- The star case of `fctPsiK_differentiableOn` (`Ψ_c` holomorphic on `S`). -/
theorem fctPsi_differentiableOn {K4 ε c L1 α : ℝ} (hc : 0 < c) (hDh : DifferentiableOn ℂ (fctDcompAt K4 c α) strip)
    (hDc : ContinuousOn (fctDcompAt K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAt K4 c α ζ‖ ≤ B) :
    DifferentiableOn ℂ (fctPsi K4 ε c L1 α) strip :=
  fctPsiK_differentiableOn .star (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) hc hDh hDc hDb
    (ctHG_differentiableOn ε) (ctHG_continuousOn ε) (ctHG_bound ε)

/-- **`F = Φ_c - 1` is holomorphic on `{ζ ∈ S | ctHGk ε ζ ≠ 0}`**, kind-generic (`(fct:F-def)`; `D_{τ₁} = exp(·) ≠ 0`). -/
theorem fctFintK_differentiableOn (kind : StripKernelChoice) {K4 ε c L1 α : ℝ} (hc : 0 < c)
    (hDh : DifferentiableOn ℂ (fctDcompAtK kind K4 c α) strip)
    (hDc : ContinuousOn (fctDcompAtK kind K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAtK kind K4 c α ζ‖ ≤ B)
    (hH : DifferentiableOn ℂ (ctHGk kind ε) strip)
    (hHc : ContinuousOn (ctHGk kind ε) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1})
    (hHb : ∃ M : ℝ, ∀ᶠ ζ in 𝓝[closedStrip \\ {0}] (0 : ℂ), ‖ctHGk kind ε ζ‖ ≤ M * ‖ζ‖ ^ (-(5 / 2 : ℝ))) :
    DifferentiableOn ℂ (fctFintK kind K4 ε c L1 α) {ζ : ℂ | ζ ∈ strip ∧ ctHGk kind ε ζ ≠ 0} := by
  have hΨ := fctPsiK_differentiableOn kind (ε := ε) (L1 := L1) hc hDh hDc hDb hH hHc hHb
  unfold fctFintK fctPhiCK
  refine DifferentiableOn.sub ?_ (differentiableOn_const _)
  have hsub : {ζ : ℂ | ζ ∈ strip ∧ ctHGk kind ε ζ ≠ 0} ⊆ strip := fun ζ hζ => hζ.1
  refine (differentiableOn_const _ |>.mul (hΨ.mono hsub)).div
    ((hDh.mono hsub).mul (hH.mono hsub)) fun ζ hζ => ?_
  exact mul_ne_zero (Complex.exp_ne_zero _) hζ.2

/-- The star case of `fctFintK_differentiableOn`. -/
theorem fctFint_differentiableOn {K4 ε c L1 α : ℝ} (hc : 0 < c) (hDh : DifferentiableOn ℂ (fctDcompAt K4 c α) strip)
    (hDc : ContinuousOn (fctDcompAt K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAt K4 c α ζ‖ ≤ B) :
    DifferentiableOn ℂ (fctFint K4 ε c L1 α) {ζ : ℂ | ζ ∈ strip ∧ ctHG ε ζ ≠ 0} :=
  fctFintK_differentiableOn .star (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) hc hDh hDc hDb
    (ctHG_differentiableOn ε) (ctHG_continuousOn ε) (ctHG_bound ε)

/-- **`F` is holomorphic on `0 < Re ζ < 1/2`**, kind-generic (`fct:splitting` (1)-(2)). -/
theorem fctFintK_differentiableOn_band (kind : StripKernelChoice) {K4 ε c L1 α : ℝ} (hc : 0 < c)
    (hDh : DifferentiableOn ℂ (fctDcompAtK kind K4 c α) strip)
    (hDc : ContinuousOn (fctDcompAtK kind K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAtK kind K4 c α ζ‖ ≤ B)
    (hH : DifferentiableOn ℂ (ctHGk kind ε) strip)
    (hHc : ContinuousOn (ctHGk kind ε) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1})
    (hHb : ∃ M : ℝ, ∀ᶠ ζ in 𝓝[closedStrip \\ {0}] (0 : ℂ), ‖ctHGk kind ε ζ‖ ≤ M * ‖ζ‖ ^ (-(5 / 2 : ℝ)))
    (hne : ∀ ζ : ℂ, 0 < ζ.re → ζ.re < 1 / 2 → ctHGk kind ε ζ ≠ 0) :
    DifferentiableOn ℂ (fctFintK kind K4 ε c L1 α) {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 1 / 2} :=
  (fctFintK_differentiableOn kind hc hDh hDc hDb hH hHc hHb).mono fun ζ hζ =>
    ⟨⟨hζ.1, by linarith [hζ.2]⟩, hne ζ hζ.1 hζ.2⟩

/-- The star case of `fctFintK_differentiableOn_band`. -/
theorem fctFint_differentiableOn_band {K4 ε c L1 α : ℝ} (hc : 0 < c) (hDh : DifferentiableOn ℂ (fctDcompAt K4 c α) strip)
    (hDc : ContinuousOn (fctDcompAt K4 c α) closedStrip)
    (hDb : ∃ B : ℝ, ∀ ζ ∈ closedStrip, ‖fctDcompAt K4 c α ζ‖ ≤ B) :
    DifferentiableOn ℂ (fctFint K4 ε c L1 α) {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 1 / 2} :=
  fctFintK_differentiableOn_band .star (K4 := K4) (ε := ε) (c := c) (L1 := L1) (α := α) hc hDh hDc hDb
    (ctHG_differentiableOn ε) (ctHG_continuousOn ε) (ctHG_bound ε) (fun ζ h0 h1 => ctHG_ne_zero_of_band ε h0 h1)

'''
t=t[:s]+new+t[e:]
open(p,'w').write(t)
print('ok')
