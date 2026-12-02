
/-! ### 6. The kind-indexed imaginary-axis facts of `ctHGk kind ε` -/

open scoped ContDiff

/-- `ctHGk .ce (-1) (τ i) = ctHG (-1) (τ i) · ρ(τ)` for `τ ≠ 0` (`ctZK_ce_imag`). -/
lemma ctHGk_ce_imag_eq (τ : ℝ) (hτ : τ ≠ 0) :
    ctHGk .ce (-1) ((τ : ℂ) * Complex.I) = ctHG (-1) ((τ : ℂ) * Complex.I) * ((rhoCE τ : ℝ) : ℂ) := by
  unfold ctHGk ctHG
  rw [ctZK_ce_imag τ hτ]
  ring

lemma rhoCEc_contDiff : ContDiff ℝ ∞ (fun τ : ℝ => ((rhoCE τ : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp rhoCE_contDiff

lemma rhoCE_ge_half (τ : ℝ) : 1 / 2 ≤ rhoCE τ := by
  rw [rhoCE_eq_half_add]
  have h0 : 0 ≤ rhoPhi (Real.exp (-π * τ)) := by unfold rhoPhi; positivity
  linarith

lemma rhoCE_le_one (τ : ℝ) : rhoCE τ ≤ 1 := (le_abs_self _).trans (rhoCE_abs_le_one τ)

/-- The derivative of `ρ` is bounded on `ℝ`. -/
lemma rhoCE_abs_deriv_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, |deriv rhoCE s| ≤ B := by
  obtain ⟨B1, hB1⟩ := rhoCE_iteratedDeriv_bdd 1
  refine ⟨|B1|, abs_nonneg _, fun s => ?_⟩
  have h := hB1 s
  rw [iteratedDeriv_one] at h
  exact h.trans (le_abs_self B1)

/-- The CE factor on the imaginary axis is `C²` off the origin (product of the star `C²` with `ρ`). -/
lemma ctHGk_ce_imag_c2
    (hC : ContDiffOn ℝ 2 (fun t : ℝ => ctHG (-1) ((t : ℂ) * Complex.I)) {t : ℝ | t ≠ 0}) :
    ContDiffOn ℝ 2 (fun t : ℝ => ctHGk .ce (-1) ((t : ℂ) * Complex.I)) {t : ℝ | t ≠ 0} :=
  (hC.mul ((rhoCEc_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn)).congr
    (fun t ht => ctHGk_ce_imag_eq t ht)

/-- The product rule for the CE factor on the imaginary axis, `τ ≠ 0`. -/
lemma ctHGk_ce_imag_deriv
    (hC : ContDiffOn ℝ 2 (fun t : ℝ => ctHG (-1) ((t : ℂ) * Complex.I)) {t : ℝ | t ≠ 0})
    {τ : ℝ} (hτ : τ ≠ 0) :
    deriv (fun s : ℝ => ctHGk .ce (-1) ((s : ℂ) * Complex.I)) τ =
      deriv (fun s : ℝ => ctHG (-1) ((s : ℂ) * Complex.I)) τ * ((rhoCE τ : ℝ) : ℂ) +
        ctHG (-1) ((τ : ℂ) * Complex.I) * ((deriv rhoCE τ : ℝ) : ℂ) := by
  have hev : (fun s : ℝ => ctHGk .ce (-1) ((s : ℂ) * Complex.I)) =ᶠ[nhds τ]
      (fun s : ℝ => ctHG (-1) ((s : ℂ) * Complex.I) * ((rhoCE s : ℝ) : ℂ)) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hτ) (fun s hs => ctHGk_ce_imag_eq s hs)
  have hd1 : DifferentiableAt ℝ (fun s : ℝ => ctHG (-1) ((s : ℂ) * Complex.I)) τ :=
    (hC.differentiableOn (by norm_num)).differentiableAt (isOpen_ne.mem_nhds hτ)
  have hd2 : DifferentiableAt ℝ (fun s : ℝ => ((rhoCE s : ℝ) : ℂ)) τ :=
    (rhoCEc_contDiff.differentiable (by simp)) τ
  rw [hev.deriv_eq, deriv_mul hd1 hd2, cast_deriv_eq (rhoCE_contDiff.differentiable (by simp)) τ]

/-- `τ^{-5/2} ≤ 2 τ^{-7/2}` on `0 < τ ≤ 2`. -/
lemma rpow_neg_five_halves_le_seven_halves {τ : ℝ} (h0 : 0 < τ) (h2 : τ ≤ 2) :
    τ ^ (-(5 / 2 : ℝ)) ≤ 2 * τ ^ (-(7 / 2 : ℝ)) := by
  have hsplit : τ ^ (-(5 / 2 : ℝ)) = τ ^ (-(7 / 2 : ℝ)) * τ := by
    rw [show (-(5 / 2 : ℝ)) = -(7 / 2 : ℝ) + 1 by norm_num, Real.rpow_add h0, Real.rpow_one]
  have hp : 0 ≤ τ ^ (-(7 / 2 : ℝ)) := Real.rpow_nonneg h0.le _
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left h2 hp]

/-- **Far bound of the CE factor** (`fct:splitting` (1), `H_CE` with `ε = -1`): the star far bound with derivative,
transported by the product rule. -/
lemma ctHGk_ce_imag_far_deriv_le : ∃ C_d : ℝ, 0 ≤ C_d ∧
    ContDiffOn ℝ 2 (fun τ : ℝ => ctHGk .ce (-1) ((τ : ℂ) * Complex.I)) {τ : ℝ | τ ≠ 0} ∧
    ∀ τ : ℝ, 1 ≤ |τ| →
      ‖ctHGk .ce (-1) ((τ : ℂ) * Complex.I)‖ ≤ C_d * (1 + |τ|) * Real.exp (-(π * |τ|)) ∧
      ‖deriv (fun s : ℝ => ctHGk .ce (-1) ((s : ℂ) * Complex.I)) τ‖ ≤
        C_d * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
  obtain ⟨Cd, hCd0, hC2, hfar⟩ := ctHG_imag_far_deriv_le (-1 : ℝ)
  obtain ⟨B, hB0, hB⟩ := rhoCE_abs_deriv_le
  refine ⟨Cd * (1 + B), mul_nonneg hCd0 (by linarith), ctHGk_ce_imag_c2 hC2, fun τ hτ => ?_⟩
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    norm_num at hτ
  obtain ⟨hv, hd⟩ := hfar τ hτ
  have hw : 0 ≤ (1 + |τ|) * Real.exp (-(π * |τ|)) := by positivity
  have hρ0 : 0 ≤ rhoCE τ := by linarith [rhoCE_ge_half τ]
  have hρ1 : ‖((rhoCE τ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]; exact rhoCE_le_one τ
  have hρd : ‖((deriv rhoCE τ : ℝ) : ℂ)‖ ≤ B := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hB τ
  constructor
  · rw [ctHGk_ce_imag_eq τ hτ0, norm_mul]
    calc ‖ctHG (-1) ((τ : ℂ) * Complex.I)‖ * ‖((rhoCE τ : ℝ) : ℂ)‖
        ≤ (Cd * (1 + |τ|) * Real.exp (-(π * |τ|))) * 1 :=
          mul_le_mul (hv.trans (by simp)) hρ1 (norm_nonneg _) (by positivity)
      _ ≤ Cd * (1 + B) * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
          rw [mul_one]
          have : Cd * (1 + |τ|) * Real.exp (-(π * |τ|)) ≤
              Cd * (1 + B) * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
            have hC : 0 ≤ Cd * (1 + |τ|) * Real.exp (-(π * |τ|)) := by positivity
            nlinarith
          exact this
  · rw [ctHGk_ce_imag_deriv hC2 hτ0]
    have hA := hd
    calc _ ≤ ‖deriv (fun s : ℝ => ctHG (-1) ((s : ℂ) * Complex.I)) τ * ((rhoCE τ : ℝ) : ℂ)‖ +
          ‖ctHG (-1) ((τ : ℂ) * Complex.I) * ((deriv rhoCE τ : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ Cd * (1 + B) * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
          rw [norm_mul, norm_mul]
          have h1 : ‖deriv (fun s : ℝ => ctHG (-1) ((s : ℂ) * Complex.I)) τ‖ * ‖((rhoCE τ : ℝ) : ℂ)‖ ≤
              Cd * (1 + |τ|) * Real.exp (-(π * |τ|)) := by
            nlinarith [norm_nonneg (deriv (fun s : ℝ => ctHG (-1) ((s : ℂ) * Complex.I)) τ), norm_nonneg ((rhoCE τ : ℝ) : ℂ)]
          have h2 : ‖ctHG (-1) ((τ : ℂ) * Complex.I)‖ * ‖((deriv rhoCE τ : ℝ) : ℂ)‖ ≤
              Cd * (1 + |τ|) * Real.exp (-(π * |τ|)) * B := by
            have := mul_le_mul hv hρd (norm_nonneg _) (by positivity)
            linarith [this]
          have hC : 0 ≤ Cd * (1 + |τ|) * Real.exp (-(π * |τ|)) := by positivity
          nlinarith [hB0, hC]

end FormalResearch.SignUncertainty
