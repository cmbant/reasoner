module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpS5
public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpAmpBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuHankel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipLink

/-!
# The Hankel link: the full-line edge integral is the three real-line pieces

C11 (2), `cts:regI-vdC`, line 966.  **Proved.**  `upperCfu_hankel_of_e1_e2` writes `-ĥ_0 e^{c'L}` as
`√(2c/(3x)) e^{iπ/4}` times the integral over all of `ℝ` of `conj A(v + i/2) e^{i c φ(v; x)}`.  The tail theorem of S5 uses the
same integrand split at `V(±s₁)` (`edgePieces`, with `x' = (virXPrime a).re`).  Here:

* `upperAmp_edge_integrable`: the integrand is integrable on `ℝ` (continuity plus the two exponentially decaying tails
  `‖A(±v + i/2)‖ ≤ C e^{-2π v}` of `upperAmp_edge_oscAmpBound{,_left}`);
* `edgePieces_eq_full`: `edgePieces δ k λ a s₁ F = ∫_ℝ conj A(v + i/2) e^{iλφ(v; x')}` (for every split, `Integrable` on `ℝ`);
* `upperIbp_hHank`: the `hHank` hypothesis of `upperIbp_regI_decomp`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

noncomputable section

/-- **The edge integrand is integrable on `ℝ`.**  Class: proved.  For `F` holomorphic on the upper band with
`‖F‖ ≤ M` on `|Im b - 1/2| < 1/16`, `0 < δ < 1/40`, `k > 0`, and any real `lam, x'`. -/
theorem upperAmp_edge_integrable (M : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ40 : δ < 1 / 40) {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F (bandUpper (1 / 8))) (hFb : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M)
    {k : ℝ} (hk : 0 < k) (lam x' : ℝ) :
    Integrable (fun u : ℝ => starRingEnd ℂ (upperAmp δ F k ((u : ℂ) + Complex.I / 2)) *
      Complex.exp (Complex.I * ((lam * phiDual u x' : ℝ) : ℂ))) := by
  have hδ10 : δ < 1 / 10 := by linarith
  obtain ⟨C₂, hC₂, hR⟩ := upperAmp_edge_oscAmpBound (ρ₀ := 1) (M := M) one_pos
  obtain ⟨C₃, hC₃, hL⟩ := upperAmp_edge_oscAmpBound_left (ρ₀ := 1) (M := M) one_pos
  obtain ⟨B1, B2, hBR, -, -, -, -, -, hptR⟩ := hR δ hδ hδ40 F k hk hFd hFb (1 / 64) (by norm_num) le_rfl 3 (by norm_num)
  obtain ⟨B1', B2', hBL, -, -, -, -, -, hptL⟩ := hL δ hδ hδ40 F k hk hFd hFb (1 / 64) (by norm_num) le_rfl 3 (by norm_num)
  set Φ : ℝ → ℂ := fun u : ℝ => starRingEnd ℂ (upperAmp δ F k ((u : ℂ) + Complex.I / 2)) *
      Complex.exp (Complex.I * ((lam * phiDual u x' : ℝ) : ℂ)) with hΦ
  have hcϕ : Continuous (fun v : ℝ => phiDual v x') :=
    continuous_iff_continuousAt.mpr fun v => (hasDerivAt_phiDual_real v x').continuousAt
  have hcΦ : Continuous Φ := by
    refine (continuous_upperAmp_edge hδ hδ10 hFd hk).mul ?_
    fun_prop
  have h1 : ∀ u : ℝ, ‖Complex.exp (Complex.I * ((lam * phiDual u x' : ℝ) : ℂ))‖ = 1 := fun u => by
    rw [Complex.norm_exp]; simp
  have hnorm : ∀ u : ℝ, ‖Φ u‖ = ‖upperAmp δ F k ((u : ℂ) + Complex.I / 2)‖ := fun u => by
    rw [hΦ]; simp only [norm_mul, h1, mul_one, Complex.norm_conj]
  -- right tail
  have hRi : IntegrableOn Φ (Ioi 3) := by
    have hexp : IntegrableOn (fun v : ℝ => C₂ / (1 / 64) ^ 2 * Real.exp (-(2 * π) * v)) (Ioi 3) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 3).const_mul _
    refine Integrable.mono' hexp hcΦ.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun v hv => ?_)
    rw [hnorm]
    have := hptR v (le_of_lt hv)
    rwa [show -(2 * π * v) = -(2 * π) * v by ring] at this
  -- left tail
  have hLi : IntegrableOn Φ (Iic (-3)) := by
    have hexp : IntegrableOn (fun u : ℝ => C₃ / (1 / 64) ^ 2 * Real.exp ((2 * π) * u)) (Iic (-3)) :=
      (integrableOn_exp_mul_Iic (by positivity) (-3)).const_mul _
    refine Integrable.mono' hexp hcΦ.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Iic).mpr (Filter.Eventually.of_forall fun u hu => ?_)
    rw [hnorm]
    have := hptL (-u) (by have : u ≤ -3 := hu; linarith)
    have e : (-((-u : ℝ) : ℂ) + Complex.I / 2) = (u : ℂ) + Complex.I / 2 := by push_cast; ring
    rw [e] at this
    rwa [show -(2 * π * -u) = (2 * π) * u by ring] at this
  have hmid : IntegrableOn Φ (Icc (-3) 3) := hcΦ.integrableOn_Icc
  have hall : IntegrableOn Φ univ := by
    have e : (univ : Set ℝ) = Iic (-3) ∪ Icc (-3) 3 ∪ Ioi 3 := by
      ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ioi, true_iff]
      by_cases h : x ≤ -3
      · exact Or.inl (Or.inl h)
      · by_cases h' : x ≤ 3
        · exact Or.inl (Or.inr ⟨by linarith, h'⟩)
        · exact Or.inr (by linarith)
    rw [e]
    exact (hLi.union hmid).union hRi
  exact integrableOn_univ.mp hall

/-- **The three real-line pieces are the full-line integral** (any split points; integrability on `ℝ`).  Class: proved. -/
theorem edgePieces_eq_full {M : ℝ} {δ k lam a s₁ : ℝ} (hδ : 0 < δ) (hδ40 : δ < 1 / 40) (hk : 0 < k) {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F (bandUpper (1 / 8))) (hFb : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M) :
    edgePieces δ k lam a s₁ F = ∫ u : ℝ, starRingEnd ℂ (upperAmp δ F k ((u : ℂ) + Complex.I / 2)) *
        Complex.exp (Complex.I * ((lam * phiDual u (virXPrime (a : ℂ)).re : ℝ) : ℂ)) := by
  have hI := upperAmp_edge_integrable M hδ hδ40 hFd hFb hk lam (virXPrime (a : ℂ)).re
  unfold edgePieces
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := virVr a (-s₁)) hI.integrableOn hI.integrableOn
  have h2 := intervalIntegral.integral_interval_add_Ioi (a := virVr a (-s₁)) (b := virVr a s₁)
    hI.integrableOn hI.integrableOn
  rw [← h1, ← h2]
  ring

/-- **The `hHank` hypothesis of `upperIbp_regI_decomp`.**  Class: proved from `upperCfu_hankel_of_e1_e2` (via the argument
`hfull`) and the tip chart.  If `H = √(2c/(3x)) e^{iπ/4} ∫_ℝ conj A(v + i/2) e^{i c φ(v; x)}` and `x = (virXPrime a).re`, then
`H = √(2c/(3x)) e^{iπ/4} · edgePieces`. -/
theorem upperIbp_hHank {M δ k c a s₁ x : ℝ} {F : ℂ → ℂ} {Hval : ℝ} (hδ : 0 < δ) (hδ40 : δ < 1 / 40) (hk : 0 < k)
    (hFd : DifferentiableOn ℂ F (bandUpper (1 / 8))) (hFb : ∀ b : ℂ, |b.im - 1 / 2| < 1 / 16 → ‖F b‖ ≤ M)
    (hx : (virXPrime (a : ℂ)).re = x)
    (hfull : (Hval : ℂ) = (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
      ∫ u : ℝ, starRingEnd ℂ (upperAmp δ F k ((u : ℂ) + Complex.I / 2)) *
        Complex.exp (Complex.I * ((c * phiDual u x : ℝ) : ℂ))) :
    (Hval : ℂ) = (Real.sqrt (2 * c / (3 * x)) : ℝ) * Complex.exp ((π : ℂ) * Complex.I / 4) *
      edgePieces δ k c a s₁ F := by
  rw [edgePieces_eq_full hδ hδ40 hk hFd hFb, hx]
  exact hfull

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperAmp_edge_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperAmp_edge_integrable

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.edgePieces_eq_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgePieces_eq_full

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperIbp_hHank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperIbp_hHank

end

end FormalResearch.ModularBootstrap.FiveTerm
