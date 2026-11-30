module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpOscScale

/-!
# S7 (saddle regime): the remainder line integral, abstract amplitude

C11 (2), `cts:regI-vdC`, remainders (`v > 2`).  **Proved**, generic.  For `â = -s₀² ≥ -s₁²/2` with `λ s₀³ ≥ 2`, an amplitude `H` holomorphic near `[-s₁,s₁] × [0,d]` with
`‖H‖, ‖H'‖ ≤ K_v` on the vertical sides and `H'` regular on the real axis (`‖H'(x)‖ ≤ K|x|^{-1/2}`, `‖H''(x)‖ ≤ K|x|^{-3/2}`):
`‖∫_{-s₁}^{s₁} (s² + â) H E (x + id) dx‖ ≤ λ⁻¹ (2 K_v e^{-λ d (5/12) s₁²} + 120 K/(√λ s₀) + 24 K_v/(5 λ s₁²))` (`saddle_line_bound`):
one integration by parts (`line_ibp`), Cauchy shift of `∫ H' E` to the real axis (`rect_shift`, vertical sides `O(λ⁻¹)`), and the real-axis bound `osc_real`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

lemma integral_exp_neg_mul_le {c d : ℝ} (hc : 0 < c) :
    ∫ y in (0 : ℝ)..d, Real.exp (-(c * y)) ≤ 1 / c := by
  have hF : ∀ y ∈ uIcc (0 : ℝ) d, HasDerivAt (fun y : ℝ => -(Real.exp (-(c * y))) / c) (Real.exp (-(c * y))) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => -(c * y)) (-c) y := by
      have := (hasDerivAt_id y).const_mul (-c)
      simpa [neg_mul] using this
    have h2 := (h1.exp).neg.div_const c
    refine h2.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun y : ℝ => Real.exp (-(c * y))).intervalIntegrable _ _)]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  have : 0 < Real.exp (-(c * d)) := Real.exp_pos _
  rw [show -Real.exp (-(c * d)) / c - -1 / c = (1 - Real.exp (-(c * d))) / c by ring, one_div]
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 hc.le) (by linarith only [this])

/-- **The remainder line integral, abstract amplitude.**  Class: proved. -/
theorem saddle_line_bound {lam s₀ s₁ d K Kv : ℝ} (hlam : 0 < lam) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hd : 0 < d)
    (hds : d ≤ s₁ / 2) (hμ : 2 ≤ lam * s₀ ^ 3) (hs₀s₁ : s₀ ^ 2 ≤ s₁ ^ 2 / 2) (hK : 0 ≤ K)
    {H : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHd : DifferentiableOn ℂ H U)
    (hRU : Icc (-s₁) s₁ ×ℂ Icc 0 d ⊆ U)
    (hKv₀ : ∀ s ∈ Icc (-s₁) s₁ ×ℂ Icc 0 d, (s.re = s₁ ∨ s.re = -s₁) → ‖H s‖ ≤ Kv)
    (hKv₁ : ∀ s ∈ Icc (-s₁) s₁ ×ℂ Icc 0 d, (s.re = s₁ ∨ s.re = -s₁) → ‖deriv H s‖ ≤ Kv)
    (hGb : ∀ x ∈ Icc (-s₁) s₁, x ≠ 0 → ‖deriv H (x : ℂ)‖ ≤ K * |x| ^ (-(1 : ℝ) / 2))
    (hG1c : ContinuousOn (fun x : ℝ => deriv (deriv H) (x : ℂ)) (Icc (-s₁) s₁))
    (hG1b : ∀ x ∈ Icc (-s₁) s₁, x ≠ 0 → ‖deriv (deriv H) (x : ℂ)‖ ≤ K * |x| ^ (-(3 : ℝ) / 2)) :
    ‖∫ x in (-s₁)..s₁, (((x : ℂ) + (d : ℂ) * Complex.I) ^ 2 + ((-(s₀ ^ 2) : ℝ) : ℂ)) * H ((x : ℂ) + (d : ℂ) * Complex.I) *
        cubE lam (-(s₀ ^ 2)) ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤
      lam⁻¹ * (2 * (Kv * Real.exp (-(lam * (d * (5 / 12 * s₁ ^ 2))))) + 120 * K / (Real.sqrt lam * s₀) +
        2 * (Kv * (12 / 5 / (lam * s₁ ^ 2)))) := by
  set ah : ℝ := -(s₀ ^ 2) with hah
  have hs : -s₁ ≤ s₁ := by linarith only [hs₁]
  have hX : 5 / 4 * s₀ ≤ s₁ := by
    have : (5 / 4 * s₀) ^ 2 ≤ s₁ ^ 2 := by nlinarith only [hs₀s₁]
    exact (pow_le_pow_iff_left₀ (by positivity) hs₁.le two_ne_zero).mp this
  have hline : ∀ y : ℝ, y ∈ Icc 0 d → ∀ x ∈ Icc (-s₁) s₁, ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Icc (-s₁) s₁ ×ℂ Icc 0 d := by
    intro y hy x hx
    exact ⟨by simpa using hx, by simpa using hy⟩
  have hdiff : ∀ s ∈ U, HasDerivAt H (deriv H s) s := fun s hs => (hHd.differentiableAt (hU.mem_nhds hs)).hasDerivAt
  have hDc : ContinuousOn (deriv H) U := (hHd.deriv hU).continuousOn
  have hlineCont : ∀ y : ℝ, Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I := fun y => by fun_prop
  have hmaps : ∀ y ∈ Icc 0 d, MapsTo (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (Icc (-s₁) s₁) U := fun y hy x hx =>
    hRU (hline y hy x hx)
  have hdy : d ∈ Icc 0 d := ⟨hd.le, le_rfl⟩
  have h0y : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have hI := line_ibp (lam := lam) (ah := ah) (s₁ := s₁) (y := d) hlam (H := H) (H₁ := deriv H)
    (fun x hx => hdiff _ (hmaps d hdy hx))
    (hDc.comp (hlineCont d).continuousOn (hmaps d hdy)) hs
  have hfd : DifferentiableOn ℂ (fun s => deriv H s * cubE lam ah s) (Icc (-s₁) s₁ ×ℂ Icc 0 d) := by
    refine DifferentiableOn.mul ((hHd.deriv hU).mono hRU) ?_
    exact (Differentiable.differentiableOn (fun s => (hasDerivAt_cubE lam ah s).differentiableAt))
  have hJ := rect_shift (f := fun s => deriv H s * cubE lam ah s) hs hd.le hfd
  have hnE : ∀ x y : ℝ, ‖cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I)‖ = Real.exp (-(lam * (y * (ah + x ^ 2 - y ^ 2 / 3)))) :=
    fun x y => norm_cubE_line lam ah x y
  have hc5 : 0 < lam * (5 / 12 * s₁ ^ 2) := by positivity
  -- exponent lower bound on the vertical sides
  have hexp : ∀ y ∈ Icc 0 d, y * (5 / 12 * s₁ ^ 2) ≤ y * (ah + s₁ ^ 2 - y ^ 2 / 3) := by
    intro y hy
    have hy2 : y ^ 2 ≤ s₁ ^ 2 / 4 := by nlinarith only [hy.2, hy.1, hds, hs₁, hd]
    refine mul_le_mul_of_nonneg_left ?_ hy.1
    nlinarith only [hs₀s₁, hy2, hah]
  have hvert : ∀ x : ℝ, (x = s₁ ∨ x = -s₁) → ∀ y ∈ Icc 0 d,
      ‖deriv H ((x : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        Kv * Real.exp (-((lam * (5 / 12 * s₁ ^ 2)) * y)) := by
    intro x hx' y hy
    have hx : x ∈ Icc (-s₁) s₁ := by rcases hx' with rfl | rfl <;> exact ⟨by linarith only [hs₁], by linarith only [hs₁]⟩
    rw [norm_mul, hnE]
    have hx2 : x ^ 2 = s₁ ^ 2 := by rcases hx' with rfl | rfl <;> ring
    refine mul_le_mul (hKv₁ _ (hline y hy x hx) (by simpa using (by rcases hx' with h | h <;> simp [h] : x = s₁ ∨ x = -s₁))) ?_
      (Real.exp_pos _).le ((norm_nonneg _).trans (hKv₁ _ (hline y hy x hx) (by simpa using (by rcases hx' with h | h <;> simp [h] : x = s₁ ∨ x = -s₁))))
    refine Real.exp_le_exp.mpr ?_
    rw [hx2]
    have := hexp y hy
    nlinarith only [this, hlam]
  have hvint : ∀ x : ℝ, (x = s₁ ∨ x = -s₁) →
      ‖∫ y : ℝ in (0 : ℝ)..d, deriv H ((x : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        Kv * (12 / 5 / (lam * s₁ ^ 2)) := by
    intro x hx'
    have hKv : 0 ≤ Kv := by
      have hx : s₁ ∈ Icc (-s₁) s₁ := ⟨hs, le_rfl⟩
      exact (norm_nonneg _).trans (hKv₁ _ (hline d hdy s₁ hx) (by simp))
    refine (intervalIntegral.norm_integral_le_of_norm_le hd.le (Eventually.of_forall fun y hy => ?_)
      (((by fun_prop : Continuous fun y : ℝ => Kv * Real.exp (-((lam * (5 / 12 * s₁ ^ 2)) * y)))).intervalIntegrable _ _)).trans ?_
    · exact hvert x hx' y ⟨hy.1.le, hy.2⟩
    · rw [intervalIntegral.integral_const_mul]
      have := integral_exp_neg_mul_le (d := d) hc5
      have e : 12 / 5 / (lam * s₁ ^ 2) = 1 / (lam * (5 / 12 * s₁ ^ 2)) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left this hKv
  have hv1 := hvint s₁ (Or.inl rfl)
  have hv2 := hvint ((-s₁ : ℝ)) (Or.inr rfl)
  -- the real axis
  have hreal_mem : ∀ x ∈ Icc (-s₁) s₁, (x : ℂ) ∈ U := fun x hx => hRU ⟨by simpa using hx, by simpa using h0y⟩
  have hGc : ContinuousOn (fun x : ℝ => deriv H (x : ℂ)) (Icc (-s₁) s₁) :=
    hDc.comp Complex.continuous_ofReal.continuousOn hreal_mem
  have hGd : ∀ x ∈ Icc (-s₁) s₁, x ≠ 0 → HasDerivAt (fun x : ℝ => deriv H (x : ℂ)) (deriv (deriv H) (x : ℂ)) x := by
    intro x hx _
    exact (((hHd.deriv hU).differentiableAt (hU.mem_nhds (hreal_mem x hx))).hasDerivAt).comp_ofReal
  have hosc := osc_real hlam hs₀ hμ hX hK (G := fun x : ℝ => deriv H (x : ℂ)) (G1 := fun x : ℝ => deriv (deriv H) (x : ℂ))
    hGc hGd (hG1c.mono Set.sdiff_subset) hGb hG1b
  have hRe : ‖∫ x : ℝ in (-s₁)..s₁, deriv H ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) *
      cubE lam ah ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)‖ ≤ 120 * K / (Real.sqrt lam * s₀) := by
    simpa using hosc
  have hnorm_inv : ‖(Complex.I * (lam : ℂ))⁻¹‖ = lam⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  have hEtop : ∀ x : ℝ, (x = s₁ ∨ x = -s₁) → ‖H ((x : ℂ) + (d : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤
      Kv * Real.exp (-(lam * (d * (5 / 12 * s₁ ^ 2)))) := by
    intro x hx'
    have hx : x ∈ Icc (-s₁) s₁ := by rcases hx' with rfl | rfl <;> exact ⟨by linarith only [hs₁], by linarith only [hs₁]⟩
    have hre : (((x : ℂ) + (d : ℂ) * Complex.I).re = s₁ ∨ ((x : ℂ) + (d : ℂ) * Complex.I).re = -s₁) := by
      simpa using hx'
    have hKv : 0 ≤ Kv := (norm_nonneg _).trans (hKv₀ _ (hline d hdy x hx) hre)
    rw [norm_mul, hnE]
    have hx2 : x ^ 2 = s₁ ^ 2 := by rcases hx' with rfl | rfl <;> ring
    refine mul_le_mul (hKv₀ _ (hline d hdy x hx) hre) ?_ (Real.exp_pos _).le hKv
    refine Real.exp_le_exp.mpr ?_
    rw [hx2]
    have := hexp d hdy
    nlinarith only [this, hlam]
  rw [hI, norm_mul, hnorm_inv]
  have hJn : ‖∫ x : ℝ in (-s₁)..s₁, deriv H ((x : ℂ) + (d : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤
      120 * K / (Real.sqrt lam * s₀) + 2 * (Kv * (12 / 5 / (lam * s₁ ^ 2))) := by
    rw [hJ]
    refine (norm_sub_le _ _).trans ?_
    have h2 : ‖Complex.I * ∫ y : ℝ in (0 : ℝ)..d, deriv H (((-s₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        cubE lam ah (((-s₁ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Kv * (12 / 5 / (lam * s₁ ^ 2)) := by
      rw [norm_mul, Complex.norm_I, one_mul]; exact hv2
    refine (add_le_add (norm_add_le _ _) h2).trans ?_
    have h1 : ‖Complex.I * ∫ y : ℝ in (0 : ℝ)..d, deriv H ((s₁ : ℂ) + (y : ℂ) * Complex.I) * cubE lam ah ((s₁ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        Kv * (12 / 5 / (lam * s₁ ^ 2)) := by rw [norm_mul, Complex.norm_I, one_mul]; exact hv1
    linarith only [hRe, h1, hv2]
  have hfin : ‖(H ((s₁ : ℂ) + (d : ℂ) * Complex.I) * cubE lam ah ((s₁ : ℂ) + (d : ℂ) * Complex.I) -
            H ((-s₁ : ℝ) + (d : ℂ) * Complex.I) * cubE lam ah (((-s₁ : ℝ) : ℂ) + (d : ℂ) * Complex.I)) -
          ∫ x in (-s₁)..s₁, deriv H ((x : ℂ) + (d : ℂ) * Complex.I) * cubE lam ah ((x : ℂ) + (d : ℂ) * Complex.I)‖ ≤
      2 * (Kv * Real.exp (-(lam * (d * (5 / 12 * s₁ ^ 2))))) + 120 * K / (Real.sqrt lam * s₀) +
        2 * (Kv * (12 / 5 / (lam * s₁ ^ 2))) := by
    refine (norm_sub_le _ _).trans ?_
    have a1 := (norm_sub_le _ _).trans (add_le_add (hEtop s₁ (Or.inl rfl)) (hEtop (-s₁) (Or.inr rfl)))
    linarith only [a1, hJn]
  exact mul_le_mul_of_nonneg_left hfin (inv_nonneg.mpr hlam.le)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.saddle_line_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_line_bound

end

end FormalResearch.ModularBootstrap.FiveTerm
