module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpModel

/-!
# Splitting the full-line integral of the cutoff amplitude (S5 of the C11 tail estimate)

C11 (2), `cts:regI-vdC`.  **Proved.**  With `G = m + χ (g - m)` from `exists_cutoff_extension` (`m` the global model, `g` the
`s`-chart amplitude), the full-line integral of `G e^{iλ(a s + s³/3)}`, `s = x + i s₁/2`, equals the full-line integral of the model
plus the segment integral `∫_{-s₁}^{s₁} (g - m) e^{iλ(a s + s³/3)} dx`, up to the exponentially small `E₂` supported on
`s₁ ≤ |x| ≤ 3 s₁/2`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

noncomputable section

/-- The cubic phase on the line `Im s = s₁/2`. -/
def linePhase (lam a s₁ : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (lam : ℂ) * ((a : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
    ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3))

lemma continuous_linePhase (lam a s₁ : ℝ) : Continuous (linePhase lam a s₁) := by
  unfold linePhase; fun_prop

/-- `‖e^{iλ(as+s³/3)}‖ ≤ e^{-(5/12) κ s₁²}` on `|x| ≥ s₁` (`κ = λ s₁/2`, `a ≥ -s₁²/2`). -/
lemma norm_linePhase_outer_le {lam a s₁ x : ℝ} (hlam : 0 < lam) (hs : 0 < s₁) (hah : -(s₁ ^ 2 / 2) ≤ a)
    (hx : s₁ ≤ |x|) : ‖linePhase lam a s₁ x‖ ≤ Real.exp (-(lam * ((5 / 12) * (s₁ / 2) * s₁ ^ 2))) := by
  unfold linePhase
  rw [norm_exp_cubic_line]
  refine Real.exp_le_exp.mpr ?_
  have h1 : 5 / 12 * s₁ ^ 2 ≤ a + x ^ 2 - (s₁ / 2) ^ 2 / 3 := by
    have : s₁ ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact sq_le_sq' (by linarith only [hx, hs, abs_nonneg x]) hx
    nlinarith only [hah, this]
  have h2 : lam * ((5 / 12) * (s₁ / 2) * s₁ ^ 2) ≤ lam * (s₁ / 2 * (a + x ^ 2 - (s₁ / 2) ^ 2 / 3)) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ lam * (s₁ / 2))
    nlinarith only [this]
  linarith only [h2]

/-- Gaussian bound for the model times the phase on all of `ℝ`. -/
lemma norm_model_phase_le {lam a s₁ Wm x : ℝ} {mv : ℂ} (hlam : 0 < lam) (hs : 0 < s₁) (hah : -(s₁ ^ 2 / 2) ≤ a)
    (hWm : 0 ≤ Wm) (hm : ‖mv‖ ≤ Wm * (1 + x ^ 2)) :
    ‖mv * linePhase lam a s₁ x‖ ≤
      (Wm * Real.exp (lam * (s₁ / 2) * (7 / 12 * s₁ ^ 2)) * (1 + 4 / (lam * (s₁ / 2)))) *
        Real.exp (-(lam * (s₁ / 2) / 2 * (x - 0) ^ 2)) := by
  have hκ : 0 < lam * (s₁ / 2) := by positivity
  set κ : ℝ := lam * (s₁ / 2) with hκdef
  rw [norm_mul]
  unfold linePhase
  rw [norm_exp_cubic_line]
  have hexp : Real.exp (-(lam * (s₁ / 2 * (a + x ^ 2 - (s₁ / 2) ^ 2 / 3)))) ≤
      Real.exp (κ * (7 / 12 * s₁ ^ 2)) * Real.exp (-(κ * x ^ 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2 : lam * (s₁ / 2 * (a + x ^ 2 - (s₁ / 2) ^ 2 / 3)) = κ * (a + x ^ 2 - (s₁ / 2) ^ 2 / 3) := by
      rw [hκdef]; ring
    rw [h2]
    have h1 : -(7 / 12 * s₁ ^ 2) + x ^ 2 ≤ a + x ^ 2 - (s₁ / 2) ^ 2 / 3 := by nlinarith only [hah]
    nlinarith only [mul_le_mul_of_nonneg_left h1 hκ.le]
  have hx2 : 1 + x ^ 2 ≤ 1 + 2 * 0 ^ 2 + 2 * x ^ 2 := by nlinarith only [sq_nonneg x]
  have hE0 : 0 ≤ Real.exp (κ * (7 / 12 * s₁ ^ 2)) * Real.exp (-(κ * x ^ 2)) := by positivity
  have hg := gauss_aux hκ 0 x
  calc ‖mv‖ * Real.exp (-(lam * (s₁ / 2 * (a + x ^ 2 - (s₁ / 2) ^ 2 / 3))))
      ≤ (Wm * (1 + x ^ 2)) * (Real.exp (κ * (7 / 12 * s₁ ^ 2)) * Real.exp (-(κ * x ^ 2))) :=
        mul_le_mul hm hexp (Real.exp_pos _).le (by positivity)
    _ ≤ (Wm * (1 + 2 * 0 ^ 2 + 2 * x ^ 2)) * (Real.exp (κ * (7 / 12 * s₁ ^ 2)) * Real.exp (-(κ * x ^ 2))) := by
        gcongr
    _ = Wm * Real.exp (κ * (7 / 12 * s₁ ^ 2)) * ((1 + 2 * 0 ^ 2 + 2 * x ^ 2) * Real.exp (-(κ * x ^ 2))) := by ring
    _ ≤ Wm * Real.exp (κ * (7 / 12 * s₁ ^ 2)) * ((1 + 2 * 0 ^ 2 + 4 / κ) * Real.exp (-(κ / 2 * x ^ 2))) := by
        exact mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by simp only [sub_zero]; ring

/-- **Splitting of the cutoff amplitude's full-line integral.**  Class: proved. -/
theorem integral_cutoff_split {m g G : ℂ → ℂ} {lam a s₁ Wm D : ℝ} (hlam : 0 < lam) (hs : 0 < s₁)
    (hah : -(s₁ ^ 2 / 2) ≤ a) (hWm : 0 ≤ Wm)
    (hmc : Continuous fun x : ℝ => m ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I))
    (hmb : ∀ x : ℝ, ‖m ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ Wm * (1 + x ^ 2))
    (hGc : Continuous fun x : ℝ => G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I))
    (hGd : ∀ x : ℝ, ‖G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) - m ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ D)
    (hGm : ∀ x : ℝ, 3 * s₁ / 2 ≤ |x| → G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) = m ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I))
    (hGg : ∀ x : ℝ, |x| ≤ s₁ → G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) = g ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I)) :
    ∃ E₂ : ℂ,
      (∫ x : ℝ, G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x) =
        (∫ x : ℝ, m ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x) +
        (∫ x in (-s₁)..s₁, (g ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) -
          m ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I)) * linePhase lam a s₁ x) + E₂ ∧
      IntegrableOn (fun x : ℝ => m ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x) univ ∧
      ‖E₂‖ ≤ s₁ * D * Real.exp (-(lam * ((5 / 12) * (s₁ / 2) * s₁ ^ 2))) := by
  set b : ℝ := 3 * s₁ / 2 with hb
  have hsb : s₁ < b := by rw [hb]; linarith only [hs]
  set mm : ℝ → ℂ := fun x => m ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) with hmm
  set GG : ℝ → ℂ := fun x => G ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) with hGG
  set gg : ℝ → ℂ := fun x => g ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) with hgg
  set φ : ℝ → ℂ := linePhase lam a s₁ with hφ
  have hφc : Continuous φ := continuous_linePhase lam a s₁
  have hκ : 0 < lam * (s₁ / 2) / 2 := by positivity
  -- integrability of `m φ`
  have hmφ : Integrable (fun x => mm x * φ x) := by
    have h := gauss_majorant (Φ := fun x => mm x * φ x) (S := univ)
      (K := Wm * Real.exp (lam * (s₁ / 2) * (7 / 12 * s₁ ^ 2)) * (1 + 4 / (lam * (s₁ / 2)))) (b := lam * (s₁ / 2) / 2)
      (t := 0) hκ (by positivity) MeasurableSet.univ ((hmc.mul hφc).aestronglyMeasurable.restrict)
      (fun x _ => norm_model_phase_le hlam hs hah hWm (hmb x))
    simpa using h.1
  -- the difference `(G - m) φ`
  set Δφ : ℝ → ℂ := fun x => (GG x - mm x) * φ x with hΔφ
  have hΔc : Continuous Δφ := (hGc.sub hmc).mul hφc
  have hΔz : ∀ x : ℝ, x ∉ Icc (-b) b → Δφ x = 0 := by
    intro x hx
    have : b ≤ |x| := by
      by_contra h
      push Not at h
      exact hx (abs_le.mp h.le |> fun h' => ⟨h'.1, h'.2⟩)
    simp only [hΔφ, hGG, hmm, hGm x this, sub_self, zero_mul]
  have hΔi : Integrable Δφ := by
    refine (hΔc.integrableOn_Icc (a := -b) (b := b)).integrable_of_forall_notMem_eq_zero ?_
    exact fun x hx => hΔz x hx
  have hGsplit : (∫ x, GG x * φ x) = (∫ x, mm x * φ x) + ∫ x, Δφ x := by
    rw [← integral_add hmφ hΔi]
    congr 1; ext x; simp only [hΔφ]; ring
  have hΔb : (∫ x, Δφ x) = ∫ x in (-b)..b, Δφ x := by
    rw [intervalIntegral.integral_of_le (by linarith only [hsb, hs]), ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hΔz).symm
  have hii : ∀ u v : ℝ, IntervalIntegrable Δφ volume u v := fun u v => hΔc.intervalIntegrable u v
  have hadj : (∫ x in (-b)..b, Δφ x) =
      (∫ x in (-b)..(-s₁), Δφ x) + (∫ x in (-s₁)..s₁, Δφ x) + ∫ x in s₁..b, Δφ x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  have hmid : (∫ x in (-s₁)..s₁, Δφ x) = ∫ x in (-s₁)..s₁, (gg x - mm x) * φ x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith only [hs])] at hx
    simp only [hΔφ, hGG, hgg, hmm]
    rw [hGg x (abs_le.mpr hx)]
  -- the outer pieces
  have hout : ∀ x : ℝ, s₁ ≤ |x| → ‖Δφ x‖ ≤ D * Real.exp (-(lam * ((5 / 12) * (s₁ / 2) * s₁ ^ 2))) := by
    intro x hx
    simp only [hΔφ]
    rw [norm_mul]
    exact mul_le_mul (hGd x) (norm_linePhase_outer_le hlam hs hah hx) (norm_nonneg _)
      ((norm_nonneg _).trans (hGd 0))
  set ε : ℝ := D * Real.exp (-(lam * ((5 / 12) * (s₁ / 2) * s₁ ^ 2))) with hε
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hGd 0)
  have hL : ‖∫ x in (-b)..(-s₁), Δφ x‖ ≤ ε * (s₁ / 2) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -b) (b := -s₁) (f := Δφ) (C := ε) (fun x hx => by
      rw [Set.uIoc_of_le (by linarith only [hsb])] at hx
      exact hout x (by rw [abs_of_neg (by linarith only [hx.2, hs])]; linarith only [hx.2]))
    rw [abs_of_nonneg (by rw [hb]; linarith only [hs])] at this
    have e : -s₁ - -b = s₁ / 2 := by rw [hb]; ring
    rw [e] at this; exact this
  have hR : ‖∫ x in s₁..b, Δφ x‖ ≤ ε * (s₁ / 2) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s₁) (b := b) (f := Δφ) (C := ε) (fun x hx => by
      rw [Set.uIoc_of_le hsb.le] at hx
      exact hout x (by rw [abs_of_pos (by linarith only [hx.1, hs])]; exact hx.1.le))
    rw [abs_of_nonneg (by rw [hb]; linarith only [hs])] at this
    have e : b - s₁ = s₁ / 2 := by rw [hb]; ring
    rw [e] at this; exact this
  refine ⟨(∫ x in (-b)..(-s₁), Δφ x) + ∫ x in s₁..b, Δφ x, ?_, hmφ.integrableOn, ?_⟩
  · rw [hGsplit, hΔb, hadj, hmid]; ring
  · calc ‖(∫ x in (-b)..(-s₁), Δφ x) + ∫ x in s₁..b, Δφ x‖ ≤ ε * (s₁ / 2) + ε * (s₁ / 2) :=
          (norm_add_le _ _).trans (add_le_add hL hR)
      _ = s₁ * D * Real.exp (-(lam * ((5 / 12) * (s₁ / 2) * s₁ ^ 2))) := by rw [hε]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.integral_cutoff_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_cutoff_split

end

end FormalResearch.ModularBootstrap.FiveTerm
