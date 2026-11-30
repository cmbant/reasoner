module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpChartChain
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpCubic
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpDeform

/-!
# C11 right tail: vertical arc in the `s`-chart plus the real ray, corner terms cancel

C11 (2), `cts:regI-vdC`.  The right piece of the deformed contour is the vertical arc `Γ_arc^+ = s₁ + i[0,d]` traversed
downwards from `P₀ = s₁ + id` to the corner `s₁` (integrated by parts in the `s`-chart, where the phase is exactly
`â s + s³/3`, `upperIbp_cubic_arc`), followed by the real ray `u ≥ u₁ = V(s₁)` (integrated by parts in `u`,
`phiDual_tail_ibp2`).  **Proved under explicit hypotheses**: the chart `V` (`C²`, with the phase identity
`phiDual (V s) x' = â s + s³/3`), the real-ray amplitude data `OscAmpBound` (`upperAmp_edge_oscAmpBound`), the `s`-chart
amplitude `g` (holomorphic, `g(s) = B(V s) V'(s)` on the real segment, `C²` bound on the arc: the named
**Lemma-BC hypothesis**).  Conclusion: `-∫_{arc↑} + ∫_{ray} = -(iλ)⁻¹ F_g(P₀) + (iλ)⁻² F_H(P₀) + Rem`, `‖Rem‖ = O(λ⁻²)`
with explicit constant; the corner terms at `s₁ ↔ u₁` cancel exactly (`oscBd_chart_value`, `oscHBd_chart_value`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Analysis.OscIbp
open FormalResearch.SignUncertainty.CtOsc
open FormalResearch.ModularBootstrap.Upper.Saddle

noncomputable section

/-- Imaginary part of the cubic phase on the vertical arc `s₁ + it`. -/
lemma arc_phase_im (ah s₁ t : ℝ) :
    ((ah : ℂ) * ((s₁ : ℂ) + (t : ℂ) * Complex.I) + ((s₁ : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3).im =
      t * (ah + s₁ ^ 2 - t ^ 2 / 3) := by
  simp only [pow_succ, pow_zero, one_mul, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_im]
  ring

/-- Real part of `â + s²` on the vertical arc. -/
lemma arc_deriv_re (ah s₁ t : ℝ) :
    ((ah : ℂ) + ((s₁ : ℂ) + (t : ℂ) * Complex.I) ^ 2).re = ah + s₁ ^ 2 - t ^ 2 := by
  simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
  ring

/-- **Corner cancellation.**  Class: proved.  At the corner `s₁ ↔ u₁ = V(s₁)` the two boundary functionals of the
`s`-chart arc (cubic phase) coincide with those of the real ray in the `u`-variable. -/
theorem corner_cancel {lam ah s₁ x' u₁ V1 V2 : ℝ} {B0 B1 gs gs1 : ℂ} {g : ℂ → ℂ}
    (hg : g (s₁ : ℂ) = gs) (hg1 : deriv g (s₁ : ℂ) = gs1)
    (hgs : gs = B0 * (V1 : ℂ)) (hgs1 : gs1 = B1 * (V1 : ℂ) ^ 2 + B0 * (V2 : ℂ))
    (hV1 : V1 ≠ 0) (hϕ1 : (4 * π / 3) * (edgeF u₁ - x') ≠ 0)
    (hc1 : (4 * π / 3) * (edgeF u₁ - x') * V1 = ah + s₁ ^ 2)
    (hc2 : (4 * π / 3) * edgeF' u₁ * V1 ^ 2 + (4 * π / 3) * (edgeF u₁ - x') * V2 = 2 * s₁)
    (hph : phiDual u₁ x' = ah * s₁ + s₁ ^ 3 / 3) :
    oscBd lam g (fun s => (ah : ℂ) + s ^ 2) (fun s => (ah : ℂ) * s + s ^ 3 / 3) (s₁ : ℂ) =
        B0 / (((4 * π / 3) * (edgeF u₁ - x' ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((lam * phiDual u₁ x' : ℝ) : ℂ)) ∧
    oscBd lam (oscH g (deriv g) (fun s => (ah : ℂ) + s ^ 2) (fun s => 2 * s))
        (fun s => (ah : ℂ) + s ^ 2) (fun s => (ah : ℂ) * s + s ^ 3 / 3) (s₁ : ℂ) =
      ibpH (fun _ => B0) (fun _ => B1) (fun _ => (4 * π / 3) * (edgeF u₁ - x'))
        (fun _ => (4 * π / 3) * edgeF' u₁) 0 / (((4 * π / 3) * (edgeF u₁ - x') : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((lam * phiDual u₁ x' : ℝ) : ℂ)) := by
  have hE : oscE lam (fun s => (ah : ℂ) * s + s ^ 3 / 3) (s₁ : ℂ) =
      Complex.exp (Complex.I * ((lam * phiDual u₁ x' : ℝ) : ℂ)) := by
    unfold oscE
    rw [hph]
    congr 1
    push_cast
    ring
  set p1 : ℝ := (4 * π / 3) * (edgeF u₁ - x') with hp1
  set p2 : ℝ := (4 * π / 3) * edgeF' u₁ with hp2
  have hp1C : (ah : ℂ) + (s₁ : ℂ) ^ 2 = (p1 : ℂ) * (V1 : ℂ) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hc1
    simpa [hp1] using this.symm
  have hp2C : (2 : ℂ) * (s₁ : ℂ) = (p2 : ℂ) * (V1 : ℂ) ^ 2 + (p1 : ℂ) * (V2 : ℂ) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hc2
    simp only [hp1, hp2] at this ⊢
    push_cast at this ⊢
    linear_combination -this
  have hV1C : (V1 : ℂ) ≠ 0 := by exact_mod_cast hV1
  have hp1C0 : (p1 : ℂ) ≠ 0 := by exact_mod_cast hϕ1
  constructor
  · unfold oscBd
    rw [hE, hg, hgs]
    simp only []
    rw [hp1C]
    exact oscBd_chart_value hV1C hp1C0
  · unfold oscBd
    rw [hE]
    simp only [oscH]
    rw [hg, hg1, hgs, hgs1, hp1C]
    have := oscHBd_chart_value (gv := B0) (g1v := B1) (φ1v := (p1 : ℂ)) (φ2v := (p2 : ℂ))
      (Vp := (V1 : ℂ)) (Vpp := (V2 : ℂ))
      (E := Complex.exp (Complex.I * ((lam * phiDual u₁ x' : ℝ) : ℂ))) hV1C hp1C0
    unfold ibpH
    rw [hp2C]
    simpa using this

/-- Integrability of the ray integrand from the weighted pointwise bound (`upperAmp_edge_oscAmpBound`'s last clause)
and continuity of `B` on `[v₀, ∞)` (`OscAmpBound.hd1`). -/
lemma hint_of_bound {v₀ C κ lam x' : ℝ} {B B1 : ℝ → ℂ} (hκ : 0 < κ)
    (hd1 : ∀ v ∈ Ici v₀, HasDerivAt B (B1 v) v) (hb : ∀ v : ℝ, v₀ ≤ v → ‖B v‖ ≤ C * Real.exp (-(κ * v))) :
    IntegrableOn (fun v => B v * Complex.exp (Complex.I * ((lam * phiDual v x' : ℝ) : ℂ))) (Ioi v₀) := by
  have hexp : IntegrableOn (fun v : ℝ => C * Real.exp (-κ * v)) (Ioi v₀) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hκ) v₀).const_mul C
  have hcB : ContinuousOn B (Ioi v₀) := fun v hv =>
    (hd1 v (Set.mem_Ici.mpr (le_of_lt hv))).continuousAt.continuousWithinAt
  have hcϕ : Continuous (fun v : ℝ => phiDual v x') :=
    continuous_iff_continuousAt.mpr fun v => (hasDerivAt_phiDual_real v x').continuousAt
  have hcE : Continuous (fun v : ℝ => Complex.exp (Complex.I * ((lam * phiDual v x' : ℝ) : ℂ))) := by
    fun_prop
  refine Integrable.mono' hexp ((hcB.mul hcE.continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun v hv => ?_)
  have h1 : ‖Complex.exp (Complex.I * ((lam * phiDual v x' : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [norm_mul, h1, mul_one]
  have := hb v (le_of_lt hv)
  rwa [show -(κ * v) = -κ * v by ring] at this

/-- **C11 right tail: vertical arc in the `s`-chart + real ray, corner cancels.**  Class: proved under explicit
hypotheses (the chart `V`, the real-ray amplitude `OscAmpBound`, and the `s`-chart amplitude `g` with its `C²` bound on the
arc, the Lemma-BC hypothesis `hW`).

Notation: `σ(t) = s₁ + it` (`0 ≤ t ≤ d`), `E_s = e^{iλ(â s + s³/3)}`, `ϕ(v) = phiDual v x'`, `u₁ = V(s₁)`,
`ϕ1 = (4π/3)(F - x')`, `δ₁ = ϕ1(u₁)`.  Then
`-∫_0^d g(σ t) i E_s(σ t) dt + ∫_{u₁}^∞ B e^{iλϕ} dv = -(iλ)⁻¹ F_g(σ d) + (iλ)⁻² F_H(σ d) + Rem`
(`F_g = g E/φ_s'`, `F_H = (g/φ_s')' E/φ_s'` with `φ_s = â s + s³/3`), where `-∫_0^d g(σ t) i E_s dt` is the arc `P₀ = σ d → s₁`
traversed downwards, and
`‖Rem‖ ≤ λ⁻² (K_arc Wa d + L2/δ₁² + (3/2) K1/δ₁² + (1/2) K0 (2π/F'(u₁))/δ₁² + (4π/3) K0/δ₁³)`,
`K_arc = m⁻² + 6ρ m⁻³ + 2 m⁻³ + 12 ρ² m⁻⁴`, `m = s₁²/4`, `ρ = 3 s₁/2`.
Arc conditions: `-s₁²/2 ≤ â`, `0 ≤ d ≤ s₁/2` (these give `Im φ_s ≥ 0` and `|â + s²| ≥ m` on the arc). -/
theorem upperIbp_right_tail {lam ah s₁ s₂ d x' Wa : ℝ} {V V1 V2 : ℝ → ℝ} {g : ℂ → ℂ} {U : Set ℂ}
    {B B1 B2 : ℝ → ℂ} (hlam : 0 < lam) (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hd0 : 0 ≤ d) (hd : d ≤ s₁ / 2)
    (hah : -(s₁ ^ 2 / 2) ≤ ah)
    (hVd : ∀ s ∈ Ioo (-s₂) s₂, HasDerivAt V (V1 s) s) (hV1d : ∀ s ∈ Ioo (-s₂) s₂, HasDerivAt V1 (V2 s) s)
    (hph : ∀ s ∈ Ioo (-s₂) s₂, phiDual (V s) x' = ah * s + s ^ 3 / 3) (hV1pos : 0 < V1 s₁)
    (hu₁ : 0 < V s₁) (hx' : x' < edgeF (V s₁)) (hB : OscAmpBound (V s₁) B B1 B2)
    (hint : IntegrableOn (fun v => B v * Complex.exp (Complex.I * ((lam * phiDual v x' : ℝ) : ℂ))) (Ioi (V s₁)))
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (harc : ∀ t ∈ Icc (0 : ℝ) d, ((s₁ : ℂ) + (t : ℂ) * Complex.I) ∈ U)
    (hlink : ∀ s ∈ Ioo (-s₂) s₂, g (s : ℂ) = B (V s) * (V1 s : ℂ))
    (hW : ∀ t ∈ Icc (0 : ℝ) d, ‖g ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧
      ‖deriv g ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧
      ‖deriv (deriv g) ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa) :
    ∃ Rem : ℂ,
      (-(∫ t in (0 : ℝ)..d, g ((s₁ : ℂ) + (t : ℂ) * Complex.I) * Complex.I *
            Complex.exp (Complex.I * lam * ((ah : ℂ) * ((s₁ : ℂ) + (t : ℂ) * Complex.I) +
              ((s₁ : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3))) +
        ∫ v in Ioi (V s₁), B v * Complex.exp (Complex.I * ((lam * phiDual v x' : ℝ) : ℂ))) =
        -(1 / (Complex.I * lam)) *
            oscBd lam g (fun s => (ah : ℂ) + s ^ 2) (fun s => (ah : ℂ) * s + s ^ 3 / 3)
              ((s₁ : ℂ) + (d : ℂ) * Complex.I) +
          (1 / (Complex.I * lam)) ^ 2 *
            oscBd lam (oscH g (deriv g) (fun s => (ah : ℂ) + s ^ 2) (fun s => 2 * s))
              (fun s => (ah : ℂ) + s ^ 2) (fun s => (ah : ℂ) * s + s ^ 3 / 3)
              ((s₁ : ℂ) + (d : ℂ) * Complex.I) + Rem ∧
      ‖Rem‖ ≤ (1 / lam ^ 2) *
        (((1 / (s₁ ^ 2 / 4) ^ 2 + 3 * (2 * (3 * s₁ / 2)) / (s₁ ^ 2 / 4) ^ 3 + 2 / (s₁ ^ 2 / 4) ^ 3 +
            3 * (2 * (3 * s₁ / 2)) ^ 2 / (s₁ ^ 2 / 4) ^ 4) * (Wa * d)) +
          (hB.L2 / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 2 +
            (3 / 2 : ℝ) * hB.K1 / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 2 +
            (1 / 2 : ℝ) * hB.K0 * ((2 * π) / edgeF' (V s₁)) / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 2 +
            (4 * π / 3) * hB.K0 / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 3)) := by
  have hpi := Real.pi_pos
  set σ : ℝ → ℂ := fun t => (s₁ : ℂ) + (t : ℂ) * Complex.I with hσ
  have hs₁mem : s₁ ∈ Ioo (-s₂) s₂ := ⟨by linarith, hs₁₂⟩
  -- the arc
  have hσd : ∀ t : ℝ, HasDerivAt σ Complex.I t := by
    intro t
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have := (h1.mul_const Complex.I).const_add (s₁ : ℂ)
    rw [one_mul] at this
    exact this
  have hσc : Continuous σ := by simp only [hσ]; fun_prop
  have hdU : ∀ t ∈ Icc (0 : ℝ) d, HasDerivAt g (deriv g (σ t)) (σ t) := fun t ht =>
    (hg.differentiableAt (hU.mem_nhds (harc t ht))).hasDerivAt
  have hg1 := hg.deriv hU
  have hg2 := hg1.deriv hU
  have hd1U : ∀ t ∈ Icc (0 : ℝ) d, HasDerivAt (deriv g) (deriv (deriv g) (σ t)) (σ t) := fun t ht =>
    (hg1.differentiableAt (hU.mem_nhds (harc t ht))).hasDerivAt
  have hcg2 : ContinuousOn (fun t => deriv (deriv g) (σ t)) (Icc (0 : ℝ) d) :=
    hg2.continuousOn.comp hσc.continuousOn (fun t ht => harc t ht)
  have hm : 0 < s₁ ^ 2 / 4 := by positivity
  have hIm : ∀ t ∈ Icc (0 : ℝ) d, 0 ≤ ((ah : ℂ) * σ t + σ t ^ 3 / 3).im := by
    intro t ht
    rw [hσ]
    simp only []
    rw [arc_phase_im]
    have ht0 := ht.1
    have htd : t ≤ s₁ / 2 := ht.2.trans hd
    have : 0 ≤ ah + s₁ ^ 2 - t ^ 2 / 3 := by nlinarith only [hah, ht0, htd, hs₁]
    exact mul_nonneg ht0 this
  have hφ1 : ∀ t ∈ Icc (0 : ℝ) d, s₁ ^ 2 / 4 ≤ ‖(ah : ℂ) + σ t ^ 2‖ := by
    intro t ht
    have ht0 := ht.1
    have htd : t ≤ s₁ / 2 := ht.2.trans hd
    have hre := arc_deriv_re ah s₁ t
    have h1 : s₁ ^ 2 / 4 ≤ ((ah : ℂ) + σ t ^ 2).re := by
      rw [hσ]; simp only []; rw [hre]; nlinarith only [hah, ht0, htd, hs₁]
    exact h1.trans (Complex.re_le_norm _)
  have hρ : ∀ t ∈ Icc (0 : ℝ) d, ‖σ t‖ ≤ 3 * s₁ / 2 := by
    intro t ht
    have htd : t ≤ s₁ / 2 := ht.2.trans hd
    have : ‖σ t‖ ≤ ‖(s₁ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
    have h2 : ‖(s₁ : ℂ)‖ = s₁ := by simp [abs_of_pos hs₁]
    have h3 : ‖(t : ℂ) * Complex.I‖ = t := by simp [abs_of_nonneg ht.1]
    rw [h2, h3] at this
    linarith
  obtain ⟨Rarc, hRarc, hRarcb⟩ := upperIbp_cubic_arc (lam := lam) hlam (ah : ℂ) hd0 (γ := σ)
    (γ' := fun _ => Complex.I) (g := g) (g1 := deriv g) (g2 := deriv (deriv g)) (m := s₁ ^ 2 / 4)
    (ρ := 3 * s₁ / 2) (w := fun _ => Wa) (fun t _ => hσd t) continuousOn_const hdU hd1U hcg2 hm hIm hφ1 hρ
    (fun t ht => (hW t ht).1) (fun t ht => (hW t ht).2.1) (fun t ht => (hW t ht).2.2)
    (continuous_const.intervalIntegrable _ _)
  -- the ray
  have hu₁le : V s₁ ≤ V s₁ := le_rfl
  obtain ⟨hray, -, hrayb⟩ := phiDual_tail_ibp2 hu₁ hu₁le hlam hx' hB hint
  -- the corner
  have hBd : HasDerivAt B (B1 (V s₁)) (V s₁) := hB.hd1 (V s₁) (Set.mem_Ici.mpr le_rfl)
  have hdV := hVd s₁ hs₁mem
  have hdV1 := hV1d s₁ hs₁mem
  have hgs1 : deriv g (s₁ : ℂ) = B1 (V s₁) * (V1 s₁ : ℂ) ^ 2 + B (V s₁) * (V2 s₁ : ℂ) := by
    have hgd : HasDerivAt (fun r : ℝ => g (r : ℂ)) (deriv g (s₁ : ℂ)) s₁ :=
      ((hg.differentiableAt (hU.mem_nhds (by simpa [hσ] using harc 0 ⟨le_rfl, hd0⟩))).hasDerivAt).comp_ofReal
    have hB' : HasDerivAt (fun r => B (V r) * (V1 r : ℂ))
        (B1 (V s₁) * (V1 s₁ : ℂ) * (V1 s₁ : ℂ) + B (V s₁) * (V2 s₁ : ℂ)) s₁ := by
      have h1 : HasDerivAt (fun r => B (V r)) (B1 (V s₁) * (V1 s₁ : ℂ)) s₁ := by
        have := HasDerivAt.scomp s₁ hBd hdV
        rw [Complex.real_smul, mul_comm] at this
        exact this
      exact h1.mul hdV1.ofReal_comp
    have heq : (fun r : ℝ => g (r : ℂ)) =ᶠ[𝓝 s₁] fun r => B (V r) * (V1 r : ℂ) := by
      filter_upwards [Ioo_mem_nhds hs₁mem.1 hs₁mem.2] with r hr using hlink r hr
    have := hgd.unique (hB'.congr_of_eventuallyEq heq)
    rw [this]; ring
  obtain ⟨hc1, hc2⟩ := chart_phase_derivs hVd hV1d hph hs₁mem
  have hδpos : 0 < (4 * π / 3) * (edgeF (V s₁) - x') := by
    have : 0 < edgeF (V s₁) - x' := by linarith
    positivity
  have hcorner := corner_cancel (lam := lam) (ah := ah) (s₁ := s₁) (x' := x') (u₁ := V s₁) (V1 := V1 s₁)
    (V2 := V2 s₁) (B0 := B (V s₁)) (B1 := B1 (V s₁)) (gs := g (s₁ : ℂ)) (gs1 := deriv g (s₁ : ℂ)) (g := g)
    rfl rfl (hlink s₁ hs₁mem) (by rw [hgs1]) hV1pos.ne' hδpos.ne' hc1 hc2 (hph s₁ hs₁mem)
  have hσ0 : σ 0 = (s₁ : ℂ) := by simp [hσ]
  have hσd' : σ d = (s₁ : ℂ) + (d : ℂ) * Complex.I := rfl
  have key : ∃ Q : ℂ, (∫ v in Ioi (V s₁), B v * Complex.exp (Complex.I * ((lam * phiDual v x' : ℝ) : ℂ))) =
      -(1 / (Complex.I * (lam : ℂ))) * (B (V s₁) / (((4 * π / 3) * (edgeF (V s₁) - x') : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((lam * phiDual (V s₁) x' : ℝ) : ℂ))) +
        (1 / (Complex.I * (lam : ℂ))) ^ 2 *
          (ibpH B B1 (fun v => (4 * π / 3) * (edgeF v - x')) (fun v => (4 * π / 3) * edgeF' v) (V s₁) /
              (((4 * π / 3) * (edgeF (V s₁) - x') : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((lam * phiDual (V s₁) x' : ℝ) : ℂ))) +
        (1 / (Complex.I * (lam : ℂ))) ^ 2 * Q ∧
      ‖Q‖ ≤ hB.L2 / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 2 +
            (3 / 2 : ℝ) * hB.K1 / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 2 +
            (1 / 2 : ℝ) * hB.K0 * ((2 * π) / edgeF' (V s₁)) / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 2 +
            (4 * π / 3) * hB.K0 / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 3 :=
    ⟨_, hray, hrayb⟩
  obtain ⟨Q, hQ, hQb⟩ := key
  have hnorm2 : ‖(1 / (Complex.I * (lam : ℂ))) ^ 2‖ = 1 / lam ^ 2 := by
    rw [norm_pow, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hlam.le]
    simp
  refine ⟨-Rarc + (1 / (Complex.I * (lam : ℂ))) ^ 2 * Q, ?_, ?_⟩
  · rw [hQ, hRarc, hσ0, hcorner.1, hcorner.2]
    have e1 : ibpH (fun _ : ℝ => B (V s₁)) (fun _ : ℝ => B1 (V s₁)) (fun _ : ℝ => (4 * π / 3) * (edgeF (V s₁) - x'))
        (fun _ : ℝ => (4 * π / 3) * edgeF' (V s₁)) 0 =
        ibpH B B1 (fun v => (4 * π / 3) * (edgeF v - x')) (fun v => (4 * π / 3) * edgeF' v) (V s₁) := rfl
    rw [e1]
    simp only [hσd']
    ring
  · have hint0 : (∫ _t in (0 : ℝ)..d, Wa * ‖Complex.I‖) = Wa * d := by
      rw [Complex.norm_I, mul_one, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    rw [hint0] at hRarcb
    calc ‖-Rarc + (1 / (Complex.I * (lam : ℂ))) ^ 2 * Q‖ ≤ ‖-Rarc‖ + ‖(1 / (Complex.I * (lam : ℂ))) ^ 2 * Q‖ :=
          norm_add_le _ _
      _ = ‖Rarc‖ + (1 / lam ^ 2) * ‖Q‖ := by rw [norm_neg, norm_mul, hnorm2]
      _ ≤ (1 / lam ^ 2) * ((1 / (s₁ ^ 2 / 4) ^ 2 + 3 * (2 * (3 * s₁ / 2)) / (s₁ ^ 2 / 4) ^ 3 + 2 / (s₁ ^ 2 / 4) ^ 3 +
            3 * (2 * (3 * s₁ / 2)) ^ 2 / (s₁ ^ 2 / 4) ^ 4) * (Wa * d)) +
          (1 / lam ^ 2) * (hB.L2 / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 2 +
            (3 / 2 : ℝ) * hB.K1 / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 2 +
            (1 / 2 : ℝ) * hB.K0 * ((2 * π) / edgeF' (V s₁)) / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 2 +
            (4 * π / 3) * hB.K0 / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 3) := by
          refine add_le_add hRarcb (mul_le_mul_of_nonneg_left hQb (by positivity))
      _ = _ := by ring

/-- **Segment deformation (S1 + S2).**  Class: proved under explicit hypotheses.  For a `C¹` real chart `V` with
`phiDual (V s) x' = â s + s³/3` on `[-s₁, s₁]`, `g(s) = B(V s) V'(s)` there and `g` holomorphic on the rectangle
`[-s₁,s₁] × [0,d]`:
`∫_{V(-s₁)}^{V(s₁)} B e^{iλϕ} du = ∫_{[-s₁,s₁]+id} g E_s + i ∫_0^d (gE_s)(-s₁+it) dt - i ∫_0^d (gE_s)(s₁+it) dt`,
`E_s = e^{iλ(â s + s³/3)}`.  The last term is the right arc downwards (`σ' = i`, the form of `upperIbp_right_tail`). -/
theorem upperIbp_segment_deform {lam ah s₁ d x' : ℝ} {V V1 : ℝ → ℝ} {g : ℂ → ℂ} {B : ℝ → ℂ}
    (hVd : ∀ s ∈ uIcc (-s₁) s₁, HasDerivAt V (V1 s) s) (hV1c : ContinuousOn V1 (uIcc (-s₁) s₁))
    (hBc : ContinuousOn B (V '' uIcc (-s₁) s₁))
    (hph : ∀ s ∈ uIcc (-s₁) s₁, phiDual (V s) x' = ah * s + s ^ 3 / 3)
    (hg : DifferentiableOn ℂ g (uIcc (-s₁) s₁ ×ℂ uIcc (0 : ℝ) d))
    (hlink : ∀ s ∈ uIcc (-s₁) s₁, g (s : ℂ) = B (V s) * (V1 s : ℂ)) :
    ∫ u in V (-s₁)..V s₁, B u * Complex.exp (Complex.I * ((lam * phiDual u x' : ℝ) : ℂ)) =
      (∫ x in (-s₁)..s₁, g ((x : ℂ) + (d : ℂ) * Complex.I) *
          Complex.exp (Complex.I * lam * ((ah : ℂ) * ((x : ℂ) + (d : ℂ) * Complex.I) +
            ((x : ℂ) + (d : ℂ) * Complex.I) ^ 3 / 3))) +
        (∫ t in (0 : ℝ)..d, g (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Complex.I *
            Complex.exp (Complex.I * lam * ((ah : ℂ) * (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
              (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3))) -
        (∫ t in (0 : ℝ)..d, g (((s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Complex.I *
            Complex.exp (Complex.I * lam * ((ah : ℂ) * (((s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
              (((s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3))) := by
  have hϕc : ContinuousOn (fun u => phiDual u x') (V '' uIcc (-s₁) s₁) := by
    have hF_c : Continuous edgeF :=
      continuous_iff_continuousAt.mpr fun v => (hasDerivAt_edgeF v).continuousAt
    exact (continuous_iff_continuousAt.mpr fun v => (hasDerivAt_phiDual_real v x').continuousAt).continuousOn
  have S1 := upperIbp_chart_change (lam := lam) (B := B) (ϕ := fun u => phiDual u x')
    (P := fun s => ah * s + s ^ 3 / 3) hVd hV1c hBc hϕc hph
  set E : ℂ → ℂ := fun z => Complex.exp (Complex.I * lam * ((ah : ℂ) * z + z ^ 3 / 3)) with hE
  have hfd : DifferentiableOn ℂ (fun z => g z * E z) (uIcc (-s₁) s₁ ×ℂ uIcc (0 : ℝ) d) := by
    refine hg.mul ?_
    have : Differentiable ℂ E := by simp only [hE]; fun_prop
    exact this.differentiableOn
  have S2 := upperIbp_rect_deform hfd
  have hreal : ∫ x : ℝ in (-s₁)..s₁, g (x : ℂ) * E (x : ℂ) =
      ∫ s in (-s₁)..s₁, B (V s) * (V1 s : ℂ) * Complex.exp (Complex.I * lam * ((ah * s + s ^ 3 / 3 : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : s ∈ uIcc (-s₁) s₁ := hs
    simp only [hE]
    rw [hlink s hs']
    push_cast
    ring_nf
  have hI1 : ∀ y : ℝ, ((∫ t in (0 : ℝ)..d, g (((y : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Complex.I *
        Complex.exp (Complex.I * lam * ((ah : ℂ) * (((y : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
          (((y : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3)))) =
      Complex.I * ∫ t in (0 : ℝ)..d, (g (((y : ℝ) : ℂ) + (t : ℂ) * Complex.I) * E (((y : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    intro y
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hE]
    ring
  rw [hI1, hI1]
  have S1' : ∫ s in (-s₁)..s₁, B (V s) * (V1 s : ℂ) * Complex.exp (Complex.I * lam * ((ah * s + s ^ 3 / 3 : ℝ) : ℂ)) =
      ∫ u in V (-s₁)..V s₁, B u * Complex.exp (Complex.I * ((lam * phiDual u x' : ℝ) : ℂ)) := by
    rw [S1]
    refine intervalIntegral.integral_congr fun u _ => ?_
    push_cast
    ring_nf
  rw [S1'] at hreal
  rw [← hreal]
  rw [S2]

/-- Left ray: substitution `u = -v` and conjugation (`ϕ` is odd). -/
lemma left_ray_conj {lam a x' : ℝ} {BL Bt : ℝ → ℂ} (hBL : ∀ u, BL u = starRingEnd ℂ (Bt (-u))) :
    ∫ u in Iic a, BL u * Complex.exp (Complex.I * ((lam * phiDual u x' : ℝ) : ℂ)) =
      starRingEnd ℂ (∫ v in Ioi (-a), Bt v * Complex.exp (Complex.I * ((lam * phiDual v x' : ℝ) : ℂ))) := by
  set f : ℝ → ℂ := fun v => starRingEnd ℂ (Bt v * Complex.exp (Complex.I * ((lam * phiDual v x' : ℝ) : ℂ))) with hf
  have h1 : ∀ u : ℝ, BL u * Complex.exp (Complex.I * ((lam * phiDual u x' : ℝ) : ℂ)) = f (-u) := by
    intro u
    simp only [hf, map_mul, hBL u]
    have : starRingEnd ℂ (Complex.exp (Complex.I * ((lam * phiDual (-u) x' : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((lam * phiDual u x' : ℝ) : ℂ)) := by
      rw [← Complex.exp_conj, phiDual_neg]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    rw [this]
  simp only [h1]
  rw [integral_comp_neg_Iic a f]
  simp only [hf]
  rw [integral_conj]

/-- Conjugates of the boundary values of the mirrored ray. -/
lemma left_ray_boundary {lam x' uL : ℝ} {BL B1t : ℝ → ℂ} {BLd : ℂ}
    (hBLd : BLd = -starRingEnd ℂ (B1t (-uL))) :
    starRingEnd ℂ (starRingEnd ℂ (BL (-(-uL))) / (((4 * π / 3) * (edgeF (-uL) - x') : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((lam * phiDual (-uL) x' : ℝ) : ℂ))) =
      BL uL / (((4 * π / 3) * (edgeF uL - x') : ℝ) : ℂ) * Complex.exp (Complex.I * ((lam * phiDual uL x' : ℝ) : ℂ)) ∧
    starRingEnd ℂ (ibpH (fun t => starRingEnd ℂ (BL (-t))) B1t (fun v => (4 * π / 3) * (edgeF v - x'))
        (fun v => (4 * π / 3) * edgeF' v) (-uL) /
        (((4 * π / 3) * (edgeF (-uL) - x') : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((lam * phiDual (-uL) x' : ℝ) : ℂ))) =
      -(ibpH (fun _ => BL uL) (fun _ => BLd) (fun _ => (4 * π / 3) * (edgeF uL - x'))
        (fun _ => (4 * π / 3) * edgeF' uL) 0 / (((4 * π / 3) * (edgeF uL - x') : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((lam * phiDual uL x' : ℝ) : ℂ))) := by
  have hE : starRingEnd ℂ (Complex.exp (Complex.I * ((lam * phiDual (-uL) x' : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((lam * phiDual uL x' : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj, phiDual_neg]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have hF : edgeF (-uL) = edgeF uL := edgeF_neg uL
  have hF' : edgeF' (-uL) = -edgeF' uL := upperIbp_edgeF'_neg uL
  have hnn : -(-uL) = uL := neg_neg uL
  constructor
  · rw [map_mul, hE, map_div₀, Complex.conj_conj, Complex.conj_ofReal, hnn, hF]
  · unfold ibpH
    simp only [map_mul, map_div₀, map_sub, map_pow, Complex.conj_ofReal, hE, Complex.conj_conj, hnn, hF, hF',
      hBLd]
    push_cast
    ring

/-- **C11 left tail: vertical arc in the `s`-chart + real ray `(-∞, V(-s₁)]`, corner cancels.**  Class: proved under the
mirror of the hypotheses of `upperIbp_right_tail`.  The amplitude on the real line is `BL = Ã`; the ray data is the
reflection `t ↦ conj (BL (-t))` (`upperAmp_edge_oscAmpBound_left` supplies it for `Ã(u) = conj A(u + i/2)`).
With `σ_L(t) = -s₁ + it`, `v₁ = -V(-s₁) > 0`:
`∫_{-∞}^{V(-s₁)} BL e^{iλϕ} du + ∫_0^d g(σ_L t) i E_s(σ_L t) dt = (iλ)⁻¹ F_g(σ_L d) - (iλ)⁻² F_H(σ_L d) + Rem`
(the arc `-s₁ → P₀^- = -s₁ + id` upwards; the corner `-s₁ ↔ V(-s₁)` cancels exactly), `‖Rem‖ = O(λ⁻²)` with the same
constant as the right tail (`hB` refers to the reflected function). -/
theorem upperIbp_left_tail {lam ah s₁ s₂ d x' Wa : ℝ} {V V1 V2 : ℝ → ℝ} {g : ℂ → ℂ} {U : Set ℂ}
    {BL B1t B2t : ℝ → ℂ} (hlam : 0 < lam) (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hd0 : 0 ≤ d) (hd : d ≤ s₁ / 2)
    (hah : -(s₁ ^ 2 / 2) ≤ ah)
    (hVd : ∀ s ∈ Ioo (-s₂) s₂, HasDerivAt V (V1 s) s) (hV1d : ∀ s ∈ Ioo (-s₂) s₂, HasDerivAt V1 (V2 s) s)
    (hph : ∀ s ∈ Ioo (-s₂) s₂, phiDual (V s) x' = ah * s + s ^ 3 / 3) (hV1pos : 0 < V1 (-s₁))
    (hu₁ : V (-s₁) < 0) (hx' : x' < edgeF (-V (-s₁)))
    (hB : OscAmpBound (-V (-s₁)) (fun t => starRingEnd ℂ (BL (-t))) B1t B2t)
    (hint : IntegrableOn (fun v => starRingEnd ℂ (BL (-v)) *
      Complex.exp (Complex.I * ((lam * phiDual v x' : ℝ) : ℂ))) (Ioi (-V (-s₁))))
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (harc : ∀ t ∈ Icc (0 : ℝ) d, (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ∈ U)
    (hlink : ∀ s ∈ Ioo (-s₂) s₂, g (s : ℂ) = BL (V s) * (V1 s : ℂ))
    (hW : ∀ t ∈ Icc (0 : ℝ) d, ‖g (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧
      ‖deriv g (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧
      ‖deriv (deriv g) (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa) :
    ∃ Rem : ℂ,
      ((∫ u in Iic (V (-s₁)), BL u * Complex.exp (Complex.I * ((lam * phiDual u x' : ℝ) : ℂ))) +
          ∫ t in (0 : ℝ)..d, g (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Complex.I *
            Complex.exp (Complex.I * lam * ((ah : ℂ) * (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
              (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3))) =
        (1 / (Complex.I * lam)) *
            oscBd lam g (fun s => (ah : ℂ) + s ^ 2) (fun s => (ah : ℂ) * s + s ^ 3 / 3)
              (((-s₁ : ℝ) : ℂ) + (d : ℂ) * Complex.I) -
          (1 / (Complex.I * lam)) ^ 2 *
            oscBd lam (oscH g (deriv g) (fun s => (ah : ℂ) + s ^ 2) (fun s => 2 * s))
              (fun s => (ah : ℂ) + s ^ 2) (fun s => (ah : ℂ) * s + s ^ 3 / 3)
              (((-s₁ : ℝ) : ℂ) + (d : ℂ) * Complex.I) + Rem ∧
      ‖Rem‖ ≤ (1 / lam ^ 2) *
        (((1 / (s₁ ^ 2 / 4) ^ 2 + 3 * (2 * (3 * s₁ / 2)) / (s₁ ^ 2 / 4) ^ 3 + 2 / (s₁ ^ 2 / 4) ^ 3 +
            3 * (2 * (3 * s₁ / 2)) ^ 2 / (s₁ ^ 2 / 4) ^ 4) * (Wa * d)) +
          (hB.L2 / ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 2 +
            (3 / 2 : ℝ) * hB.K1 / ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 2 +
            (1 / 2 : ℝ) * hB.K0 * ((2 * π) / edgeF' (-V (-s₁))) / ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 2 +
            (4 * π / 3) * hB.K0 / ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 3)) := by
  have hpi := Real.pi_pos
  set σ : ℝ → ℂ := fun t => ((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I with hσ
  have hcmem : (-s₁) ∈ Ioo (-s₂) s₂ := ⟨by linarith, by linarith⟩
  have hσd : ∀ t : ℝ, HasDerivAt σ Complex.I t := by
    intro t
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have := (h1.mul_const Complex.I).const_add ((-s₁ : ℝ) : ℂ)
    rw [one_mul] at this
    exact this
  have hσc : Continuous σ := by simp only [hσ]; fun_prop
  have hdU : ∀ t ∈ Icc (0 : ℝ) d, HasDerivAt g (deriv g (σ t)) (σ t) := fun t ht =>
    (hg.differentiableAt (hU.mem_nhds (harc t ht))).hasDerivAt
  have hg1 := hg.deriv hU
  have hg2 := hg1.deriv hU
  have hd1U : ∀ t ∈ Icc (0 : ℝ) d, HasDerivAt (deriv g) (deriv (deriv g) (σ t)) (σ t) := fun t ht =>
    (hg1.differentiableAt (hU.mem_nhds (harc t ht))).hasDerivAt
  have hcg2 : ContinuousOn (fun t => deriv (deriv g) (σ t)) (Icc (0 : ℝ) d) :=
    hg2.continuousOn.comp hσc.continuousOn (fun t ht => harc t ht)
  have hm : 0 < s₁ ^ 2 / 4 := by positivity
  have hIm : ∀ t ∈ Icc (0 : ℝ) d, 0 ≤ ((ah : ℂ) * σ t + σ t ^ 3 / 3).im := by
    intro t ht
    rw [hσ]
    simp only []
    rw [arc_phase_im]
    have ht0 := ht.1
    have htd : t ≤ s₁ / 2 := ht.2.trans hd
    have : 0 ≤ ah + (-s₁) ^ 2 - t ^ 2 / 3 := by nlinarith only [hah, ht0, htd, hs₁]
    exact mul_nonneg ht0 this
  have hφ1 : ∀ t ∈ Icc (0 : ℝ) d, s₁ ^ 2 / 4 ≤ ‖(ah : ℂ) + σ t ^ 2‖ := by
    intro t ht
    have ht0 := ht.1
    have htd : t ≤ s₁ / 2 := ht.2.trans hd
    have hre := arc_deriv_re ah (-s₁) t
    have h1 : s₁ ^ 2 / 4 ≤ ((ah : ℂ) + σ t ^ 2).re := by
      rw [hσ]; simp only []; rw [hre]; nlinarith only [hah, ht0, htd, hs₁]
    exact h1.trans (Complex.re_le_norm _)
  have hρ : ∀ t ∈ Icc (0 : ℝ) d, ‖σ t‖ ≤ 3 * s₁ / 2 := by
    intro t ht
    have htd : t ≤ s₁ / 2 := ht.2.trans hd
    have : ‖σ t‖ ≤ ‖((-s₁ : ℝ) : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
    have h2 : ‖((-s₁ : ℝ) : ℂ)‖ = s₁ := by simp [abs_of_pos hs₁]
    have h3 : ‖(t : ℂ) * Complex.I‖ = t := by simp [abs_of_nonneg ht.1]
    rw [h2, h3] at this
    linarith
  obtain ⟨Rarc, hRarc, hRarcb⟩ := upperIbp_cubic_arc (lam := lam) hlam (ah : ℂ) hd0 (γ := σ)
    (γ' := fun _ => Complex.I) (g := g) (g1 := deriv g) (g2 := deriv (deriv g)) (m := s₁ ^ 2 / 4)
    (ρ := 3 * s₁ / 2) (w := fun _ => Wa) (fun t _ => hσd t) continuousOn_const hdU hd1U hcg2 hm hIm hφ1 hρ
    (fun t ht => (hW t ht).1) (fun t ht => (hW t ht).2.1) (fun t ht => (hW t ht).2.2)
    (continuous_const.intervalIntegrable _ _)
  -- the ray (reflected)
  have hv₁pos : 0 < -V (-s₁) := by linarith
  obtain ⟨hray, -, hrayb⟩ := phiDual_tail_ibp2 hv₁pos le_rfl hlam hx' hB hint
  have hLray := left_ray_conj (lam := lam) (a := V (-s₁)) (x' := x') (BL := BL)
    (Bt := fun t => starRingEnd ℂ (BL (-t))) (fun u => by simp)
  -- the corner
  set BLd : ℂ := -starRingEnd ℂ (B1t (-V (-s₁))) with hBLd
  have hBd : HasDerivAt (fun t => starRingEnd ℂ (BL (-t))) (B1t (-V (-s₁))) (-V (-s₁)) :=
    hB.hd1 (-V (-s₁)) (Set.mem_Ici.mpr le_rfl)
  have hBLd' : HasDerivAt BL BLd (V (-s₁)) := by
    have h1 := HasDerivAt.scomp (V (-s₁)) (by simpa using hBd) (hasDerivAt_neg (V (-s₁)))
    have h2 := h1.star
    have e : (fun u => starRingEnd ℂ ((fun t => starRingEnd ℂ (BL (-t))) (-u))) = BL := by
      funext u; simp
    simp only [Function.comp_def, e] at h2
    have hval : BLd = star ((-1 : ℝ) • B1t (-V (-s₁))) := by
      rw [hBLd, neg_smul, one_smul, star_neg]; rfl
    have hfun : (fun x : ℝ => star ((starRingEnd ℂ) (BL (- -x)))) = BL := by
      funext x; simp
    rw [hfun] at h2
    exact h2.congr_deriv hval.symm
  have hdV := hVd (-s₁) hcmem
  have hdV1 := hV1d (-s₁) hcmem
  have hgs1 : deriv g (((-s₁ : ℝ) : ℂ)) = BLd * (V1 (-s₁) : ℂ) ^ 2 + BL (V (-s₁)) * (V2 (-s₁) : ℂ) := by
    have hgd : HasDerivAt (fun r : ℝ => g (r : ℂ)) (deriv g (((-s₁ : ℝ) : ℂ))) (-s₁) :=
      ((hg.differentiableAt (hU.mem_nhds (by simpa [hσ] using harc 0 ⟨le_rfl, hd0⟩))).hasDerivAt).comp_ofReal
    have hB' : HasDerivAt (fun r => BL (V r) * (V1 r : ℂ))
        (BLd * (V1 (-s₁) : ℂ) * (V1 (-s₁) : ℂ) + BL (V (-s₁)) * (V2 (-s₁) : ℂ)) (-s₁) := by
      have h1 : HasDerivAt (fun r => BL (V r)) (BLd * (V1 (-s₁) : ℂ)) (-s₁) := by
        have := HasDerivAt.scomp (-s₁) hBLd' hdV
        rw [Complex.real_smul, mul_comm] at this
        exact this
      exact h1.mul hdV1.ofReal_comp
    have heq : (fun r : ℝ => g (r : ℂ)) =ᶠ[𝓝 (-s₁)] fun r => BL (V r) * (V1 r : ℂ) := by
      filter_upwards [Ioo_mem_nhds hcmem.1 hcmem.2] with r hr using hlink r hr
    have := hgd.unique (hB'.congr_of_eventuallyEq heq)
    rw [this]; ring
  obtain ⟨hc1, hc2⟩ := chart_phase_derivs hVd hV1d hph hcmem
  have hF : edgeF (V (-s₁)) = edgeF (-V (-s₁)) := (edgeF_neg _).symm
  have hδpos : 0 < (4 * π / 3) * (edgeF (V (-s₁)) - x') := by
    have : 0 < edgeF (V (-s₁)) - x' := by rw [hF]; linarith
    positivity
  have hcorner := corner_cancel (lam := lam) (ah := ah) (s₁ := -s₁) (x' := x') (u₁ := V (-s₁))
    (V1 := V1 (-s₁)) (V2 := V2 (-s₁)) (B0 := BL (V (-s₁))) (B1 := BLd) (gs := g (((-s₁ : ℝ)) : ℂ))
    (gs1 := deriv g (((-s₁ : ℝ)) : ℂ)) (g := g) rfl rfl (hlink (-s₁) hcmem) (by rw [hgs1]) hV1pos.ne' hδpos.ne'
    hc1 hc2 (hph (-s₁) hcmem)
  obtain ⟨hX, hY⟩ := left_ray_boundary (lam := lam) (x' := x') (uL := V (-s₁)) (BL := BL) (B1t := B1t) (BLd := BLd) hBLd
  have hσ0 : σ 0 = (((-s₁ : ℝ)) : ℂ) := by simp [hσ]
  have key : ∃ Q : ℂ, (∫ v in Ioi (-V (-s₁)), starRingEnd ℂ (BL (-v)) *
        Complex.exp (Complex.I * ((lam * phiDual v x' : ℝ) : ℂ))) =
      -(1 / (Complex.I * (lam : ℂ))) * (starRingEnd ℂ (BL (-(-V (-s₁)))) /
          (((4 * π / 3) * (edgeF (-V (-s₁)) - x') : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((lam * phiDual (-V (-s₁)) x' : ℝ) : ℂ))) +
        (1 / (Complex.I * (lam : ℂ))) ^ 2 *
          (ibpH (fun t => starRingEnd ℂ (BL (-t))) B1t (fun v => (4 * π / 3) * (edgeF v - x'))
              (fun v => (4 * π / 3) * edgeF' v) (-V (-s₁)) /
              (((4 * π / 3) * (edgeF (-V (-s₁)) - x') : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((lam * phiDual (-V (-s₁)) x' : ℝ) : ℂ))) +
        (1 / (Complex.I * (lam : ℂ))) ^ 2 * Q ∧
      ‖Q‖ ≤ hB.L2 / ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 2 +
            (3 / 2 : ℝ) * hB.K1 / ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 2 +
            (1 / 2 : ℝ) * hB.K0 * ((2 * π) / edgeF' (-V (-s₁))) / ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 2 +
            (4 * π / 3) * hB.K0 / ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 3 :=
    ⟨_, hray, hrayb⟩
  obtain ⟨Q, hQ, hQb⟩ := key
  have hnorm2 : ‖(1 / (Complex.I * (lam : ℂ))) ^ 2‖ = 1 / lam ^ 2 := by
    rw [norm_pow, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hlam.le]
    simp
  have hc1c : starRingEnd ℂ (1 / (Complex.I * (lam : ℂ))) = -(1 / (Complex.I * (lam : ℂ))) := by
    simp only [map_div₀, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal, one_div, neg_mul, inv_neg, map_inv₀]
  have hc2c : starRingEnd ℂ ((1 / (Complex.I * (lam : ℂ))) ^ 2) = (1 / (Complex.I * (lam : ℂ))) ^ 2 := by
    rw [map_pow, hc1c, neg_sq]
  refine ⟨Rarc + (1 / (Complex.I * (lam : ℂ))) ^ 2 * starRingEnd ℂ Q, ?_, ?_⟩
  · rw [hLray, hQ, hRarc, hσ0, hcorner.1, hcorner.2]
    simp only [map_add, map_mul, map_neg, hc1c, hc2c, hX, hY]
    ring
  · calc ‖Rarc + (1 / (Complex.I * (lam : ℂ))) ^ 2 * starRingEnd ℂ Q‖
        ≤ ‖Rarc‖ + ‖(1 / (Complex.I * (lam : ℂ))) ^ 2 * starRingEnd ℂ Q‖ := norm_add_le _ _
      _ = ‖Rarc‖ + (1 / lam ^ 2) * ‖Q‖ := by rw [norm_mul, hnorm2, RCLike.norm_conj]
      _ ≤ (1 / lam ^ 2) * (((1 / (s₁ ^ 2 / 4) ^ 2 + 3 * (2 * (3 * s₁ / 2)) / (s₁ ^ 2 / 4) ^ 3 +
              2 / (s₁ ^ 2 / 4) ^ 3 + 3 * (2 * (3 * s₁ / 2)) ^ 2 / (s₁ ^ 2 / 4) ^ 4) * (Wa * d))) +
          (1 / lam ^ 2) * (hB.L2 / ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 2 +
            (3 / 2 : ℝ) * hB.K1 / ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 2 +
            (1 / 2 : ℝ) * hB.K0 * ((2 * π) / edgeF' (-V (-s₁))) / ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 2 +
            (4 * π / 3) * hB.K0 / ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 3) := by
          have hint0 : (∫ _t in (0 : ℝ)..d, Wa * ‖Complex.I‖) = Wa * d := by
            rw [Complex.norm_I, mul_one, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
          rw [hint0] at hRarcb
          exact add_le_add hRarcb (mul_le_mul_of_nonneg_left hQb (by positivity))
      _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_left_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_left_tail

/-- **C11 two-sided tail identity (S1 + S2 + double IBP).**  Class: proved under explicit hypotheses.  With
`u_L = V(-s₁)`, `u_R = V(s₁)` and the amplitude `B = Ã` on the real line, the three pieces `(-∞, u_L]`, `[u_L, u_R]`,
`[u_R, ∞)` of `∫ B e^{iλϕ}` equal the horizontal piece `Γ_Ai = [-s₁,s₁] + id` of the deformed contour plus the two arc
boundary terms at `P₀^± = ±s₁ + id` plus two remainders of size `O(λ⁻²)`:
`T = Top + (iλ)⁻¹ F_g(P₀^-) - (iλ)⁻² F_H(P₀^-) - (iλ)⁻¹ F_g(P₀^+) + (iλ)⁻² F_H(P₀^+) + Rem_L + Rem_R`
(the corners `±s₁ ↔ u_{R/L}` cancel).  Hypotheses beyond the repository's proved facts: the chart `V` with the phase
identity (`virPhiDualC_virV_eq` on `ℝ`), the amplitude `OscAmpBound` data for `Ã` on both rays
(`upperAmp_edge_oscAmpBound`, `upperAmp_edge_oscAmpBound_left`), and the **Lemma-BC hypotheses** `hg`, `hlink`, `hWL`, `hWR`
(holomorphy of the `s`-chart amplitude `g = (Ã∘V) V'` on the rectangle `[-s₁,s₁] × [0,d]` with `C²` bounds on the vertical
sides). -/
theorem upperIbp_c11_tail {lam ah s₁ s₂ d x' Wa : ℝ} {V V1 V2 : ℝ → ℝ} {g : ℂ → ℂ} {U : Set ℂ}
    {B B1 B2 B1t B2t : ℝ → ℂ} (hlam : 0 < lam) (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hd0 : 0 ≤ d)
    (hd : d ≤ s₁ / 2) (hah : -(s₁ ^ 2 / 2) ≤ ah)
    (hVd : ∀ s ∈ Ioo (-s₂) s₂, HasDerivAt V (V1 s) s) (hV1d : ∀ s ∈ Ioo (-s₂) s₂, HasDerivAt V1 (V2 s) s)
    (hph : ∀ s ∈ Ioo (-s₂) s₂, phiDual (V s) x' = ah * s + s ^ 3 / 3)
    (hV1R : 0 < V1 s₁) (hV1L : 0 < V1 (-s₁)) (huR : 0 < V s₁) (huL : V (-s₁) < 0)
    (hxR : x' < edgeF (V s₁)) (hxL : x' < edgeF (-V (-s₁)))
    (hBc : ContinuousOn B (V '' uIcc (-s₁) s₁))
    (hBR : OscAmpBound (V s₁) B B1 B2)
    (hintR : IntegrableOn (fun v => B v * Complex.exp (Complex.I * ((lam * phiDual v x' : ℝ) : ℂ))) (Ioi (V s₁)))
    (hBL : OscAmpBound (-V (-s₁)) (fun t => starRingEnd ℂ (B (-t))) B1t B2t)
    (hintL : IntegrableOn (fun v => starRingEnd ℂ (B (-v)) *
      Complex.exp (Complex.I * ((lam * phiDual v x' : ℝ) : ℂ))) (Ioi (-V (-s₁))))
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) (hRect : uIcc (-s₁) s₁ ×ℂ uIcc (0 : ℝ) d ⊆ U)
    (hlink : ∀ s ∈ Ioo (-s₂) s₂, g (s : ℂ) = B (V s) * (V1 s : ℂ))
    (hWR : ∀ t ∈ Icc (0 : ℝ) d, ‖g ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧
      ‖deriv g ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧ ‖deriv (deriv g) ((s₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa)
    (hWL : ∀ t ∈ Icc (0 : ℝ) d, ‖g (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧
      ‖deriv g (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa ∧
      ‖deriv (deriv g) (((-s₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Wa) :
    ∃ RemL RemR : ℂ,
      ((∫ u in Iic (V (-s₁)), B u * Complex.exp (Complex.I * ((lam * phiDual u x' : ℝ) : ℂ))) +
          (∫ u in V (-s₁)..V s₁, B u * Complex.exp (Complex.I * ((lam * phiDual u x' : ℝ) : ℂ))) +
          ∫ v in Ioi (V s₁), B v * Complex.exp (Complex.I * ((lam * phiDual v x' : ℝ) : ℂ))) =
        (∫ x in (-s₁)..s₁, g ((x : ℂ) + (d : ℂ) * Complex.I) *
            Complex.exp (Complex.I * lam * ((ah : ℂ) * ((x : ℂ) + (d : ℂ) * Complex.I) +
              ((x : ℂ) + (d : ℂ) * Complex.I) ^ 3 / 3))) +
        ((1 / (Complex.I * lam)) *
            oscBd lam g (fun s => (ah : ℂ) + s ^ 2) (fun s => (ah : ℂ) * s + s ^ 3 / 3)
              (((-s₁ : ℝ) : ℂ) + (d : ℂ) * Complex.I) -
          (1 / (Complex.I * lam)) ^ 2 *
            oscBd lam (oscH g (deriv g) (fun s => (ah : ℂ) + s ^ 2) (fun s => 2 * s))
              (fun s => (ah : ℂ) + s ^ 2) (fun s => (ah : ℂ) * s + s ^ 3 / 3)
              (((-s₁ : ℝ) : ℂ) + (d : ℂ) * Complex.I)) +
        (-(1 / (Complex.I * lam)) *
            oscBd lam g (fun s => (ah : ℂ) + s ^ 2) (fun s => (ah : ℂ) * s + s ^ 3 / 3)
              ((s₁ : ℂ) + (d : ℂ) * Complex.I) +
          (1 / (Complex.I * lam)) ^ 2 *
            oscBd lam (oscH g (deriv g) (fun s => (ah : ℂ) + s ^ 2) (fun s => 2 * s))
              (fun s => (ah : ℂ) + s ^ 2) (fun s => (ah : ℂ) * s + s ^ 3 / 3)
              ((s₁ : ℂ) + (d : ℂ) * Complex.I)) + RemL + RemR ∧
      ‖RemL‖ ≤ (1 / lam ^ 2) *
        (((1 / (s₁ ^ 2 / 4) ^ 2 + 3 * (2 * (3 * s₁ / 2)) / (s₁ ^ 2 / 4) ^ 3 + 2 / (s₁ ^ 2 / 4) ^ 3 +
            3 * (2 * (3 * s₁ / 2)) ^ 2 / (s₁ ^ 2 / 4) ^ 4) * (Wa * d)) +
          (hBL.L2 / ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 2 +
            (3 / 2 : ℝ) * hBL.K1 / ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 2 +
            (1 / 2 : ℝ) * hBL.K0 * ((2 * π) / edgeF' (-V (-s₁))) /
              ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 2 +
            (4 * π / 3) * hBL.K0 / ((4 * π / 3) * (edgeF (-V (-s₁)) - x')) ^ 3)) ∧
      ‖RemR‖ ≤ (1 / lam ^ 2) *
        (((1 / (s₁ ^ 2 / 4) ^ 2 + 3 * (2 * (3 * s₁ / 2)) / (s₁ ^ 2 / 4) ^ 3 + 2 / (s₁ ^ 2 / 4) ^ 3 +
            3 * (2 * (3 * s₁ / 2)) ^ 2 / (s₁ ^ 2 / 4) ^ 4) * (Wa * d)) +
          (hBR.L2 / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 2 +
            (3 / 2 : ℝ) * hBR.K1 / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 2 +
            (1 / 2 : ℝ) * hBR.K0 * ((2 * π) / edgeF' (V s₁)) / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 2 +
            (4 * π / 3) * hBR.K0 / ((4 * π / 3) * (edgeF (V s₁) - x')) ^ 3)) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) d, ∀ y ∈ ({s₁, -s₁} : Set ℝ),
      ((y : ℂ) + (t : ℂ) * Complex.I) ∈ U := by
    intro t ht y hy
    apply hRect
    refine ⟨?_, ?_⟩
    · change (((y : ℂ) + (t : ℂ) * Complex.I).re) ∈ uIcc (-s₁) s₁
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero, mul_one, sub_self, add_zero]
      rw [Set.uIcc_of_le (by linarith)]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with h | h <;> (rw [h]; constructor <;> linarith)
    · change (((y : ℂ) + (t : ℂ) * Complex.I).im) ∈ uIcc (0 : ℝ) d
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero]
      rw [Set.uIcc_of_le hd0]; exact ht
  obtain ⟨RR, hR, hRb⟩ := upperIbp_right_tail (Wa := Wa) (U := U) (B2 := B2) hlam hs₁ hs₁₂ hd0 hd hah hVd hV1d hph
    hV1R huR hxR hBR hintR hU hg (fun t ht => hmem t ht s₁ (by simp)) hlink hWR
  obtain ⟨RL, hL, hLb⟩ := upperIbp_left_tail (Wa := Wa) (U := U) (B2t := B2t) hlam hs₁ hs₁₂ hd0 hd hah hVd hV1d hph
    hV1L huL hxL hBL hintL hU hg (fun t ht => hmem t ht (-s₁) (by simp)) hlink hWL
  have hS := upperIbp_segment_deform (lam := lam) (ah := ah) (s₁ := s₁) (d := d) (x' := x') (V := V) (V1 := V1)
    (g := g) (B := B)
    (fun s hs => hVd s (by rw [Set.uIcc_of_le (by linarith)] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    (fun s hs => (hV1d s (by rw [Set.uIcc_of_le (by linarith)] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)).continuousAt.continuousWithinAt)
    hBc (fun s hs => hph s (by rw [Set.uIcc_of_le (by linarith)] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    (hg.mono hRect)
    (fun s hs => hlink s (by rw [Set.uIcc_of_le (by linarith)] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  refine ⟨RL, RR, ?_, hLb, hRb⟩
  linear_combination hS + hL + hR

/-- **The far-end boundary terms are exponentially small.**  Class: proved.  At `P₀ = y + id` (`y = ±s₁`, `-s₁²/2 ≤ â`,
`0 ≤ d ≤ s₁/2`) the cubic phase has `Im φ_s(P₀) ≥ (5/12) d s₁²` and `|â + P₀²| ≥ s₁²/4 =: m`; so, with `|g|, |g'| ≤ Wa`
at `P₀`: `‖F_g(P₀)‖ ≤ (Wa/m) e^{-λ(5/12) d s₁²}` and
`‖F_H(P₀)‖ ≤ ((Wa/m + 3 s₁ Wa/m²)/m) e^{-λ(5/12) d s₁²}`.  This is the missing size statement for the surviving
boundary terms of `upperIbp_c11_tail`: they are `O(e^{-cλ})` (`c = 5 d s₁²/12`), absorbed in the Airy-contour step. -/
theorem upperIbp_P0_small {lam ah s₁ d y Wa : ℝ} {g g1 : ℂ → ℂ} (hlam : 0 < lam) (hs₁ : 0 < s₁) (hd0 : 0 ≤ d)
    (hd : d ≤ s₁ / 2) (hah : -(s₁ ^ 2 / 2) ≤ ah) (hy : y ^ 2 = s₁ ^ 2)
    (hg0 : ‖g ((y : ℂ) + (d : ℂ) * Complex.I)‖ ≤ Wa) (hg1 : ‖g1 ((y : ℂ) + (d : ℂ) * Complex.I)‖ ≤ Wa) :
    ‖oscBd lam g (fun s => (ah : ℂ) + s ^ 2) (fun s => (ah : ℂ) * s + s ^ 3 / 3)
        ((y : ℂ) + (d : ℂ) * Complex.I)‖ ≤ Wa / (s₁ ^ 2 / 4) * Real.exp (-(lam * (5 / 12 * d * s₁ ^ 2))) ∧
    ‖oscBd lam (oscH g g1 (fun s => (ah : ℂ) + s ^ 2) (fun s => 2 * s)) (fun s => (ah : ℂ) + s ^ 2)
        (fun s => (ah : ℂ) * s + s ^ 3 / 3) ((y : ℂ) + (d : ℂ) * Complex.I)‖ ≤
      ((Wa / (s₁ ^ 2 / 4) + Wa * (3 * s₁) / (s₁ ^ 2 / 4) ^ 2) / (s₁ ^ 2 / 4)) *
        Real.exp (-(lam * (5 / 12 * d * s₁ ^ 2))) := by
  set z : ℂ := (y : ℂ) + (d : ℂ) * Complex.I with hz
  have hm : 0 < s₁ ^ 2 / 4 := by positivity
  have him : 5 / 12 * d * s₁ ^ 2 ≤ ((ah : ℂ) * z + z ^ 3 / 3).im := by
    rw [hz, arc_phase_im]
    have h1 : 0 ≤ ah + y ^ 2 - d ^ 2 / 3 - 5 / 12 * s₁ ^ 2 := by
      nlinarith only [hah, hd0, hd, hs₁, hy]
    nlinarith only [h1, hd0, mul_nonneg hd0 h1]
  have hE : ‖oscE lam (fun s => (ah : ℂ) * s + s ^ 3 / 3) z‖ ≤ Real.exp (-(lam * (5 / 12 * d * s₁ ^ 2))) := by
    unfold oscE
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    refine Real.exp_le_exp.mpr ?_
    nlinarith only [mul_le_mul_of_nonneg_left him hlam.le]
  have hφ1 : s₁ ^ 2 / 4 ≤ ‖(ah : ℂ) + z ^ 2‖ := by
    have hre := arc_deriv_re ah y d
    have h1 : s₁ ^ 2 / 4 ≤ ((ah : ℂ) + z ^ 2).re := by
      rw [hz, hre]; nlinarith only [hah, hd0, hd, hs₁, hy]
    exact h1.trans (Complex.re_le_norm _)
  have hφ2 : ‖(2 : ℂ) * z‖ ≤ 3 * s₁ := by
    have : ‖z‖ ≤ ‖(y : ℂ)‖ + ‖(d : ℂ) * Complex.I‖ := norm_add_le _ _
    have h2 : ‖(y : ℂ)‖ = s₁ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have : |y| = |s₁| := sq_eq_sq_iff_abs_eq_abs _ _ |>.mp hy
      rw [this, abs_of_pos hs₁]
    have h3 : ‖(d : ℂ) * Complex.I‖ = d := by simp [abs_of_nonneg hd0]
    rw [h2, h3] at this
    rw [norm_mul]
    simp only [Complex.norm_ofNat]
    linarith
  have hpos : 0 < ‖(ah : ℂ) + z ^ 2‖ := hm.trans_le hφ1
  constructor
  · unfold oscBd
    rw [norm_mul, norm_div]
    have hW0 : 0 ≤ Wa := (norm_nonneg _).trans hg0
    refine mul_le_mul ?_ hE (norm_nonneg _) (by positivity)
    exact (div_le_div_of_nonneg_right hg0 hpos.le).trans (div_le_div_of_nonneg_left hW0 hm hφ1)
  · have hH := norm_oscH_le (g := g) (g1 := g1) (φ1 := fun s => (ah : ℂ) + s ^ 2) (φ2 := fun s => 2 * s)
      (z := z) hm hφ1 hφ2 hg0 hg1
    unfold oscBd
    rw [norm_mul, norm_div]
    have hW0 : 0 ≤ Wa := (norm_nonneg _).trans hg0
    refine mul_le_mul ?_ hE (norm_nonneg _) (by positivity)
    exact (div_le_div_of_nonneg_right hH hpos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hm hφ1)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_P0_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_P0_small

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.hint_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hint_of_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_c11_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_c11_tail

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_right_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_right_tail

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_segment_deform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_segment_deform

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.corner_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms corner_cancel

end

end FormalResearch.ModularBootstrap.FiveTerm
