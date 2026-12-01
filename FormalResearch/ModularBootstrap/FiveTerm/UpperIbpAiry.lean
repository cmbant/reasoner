module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperIbpS5
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuAiryTerms

/-!
# S6: the model terms on the line `Im s = d` are the Laplace-Airy kernels

C11 (2), `cts:regI-vdC`.  **Proved.**  With `μ = λ^{-1/3}` (`λ μ³ = 1`), `s = x + i d`, `d' = d/μ`, `τ = σ/μ`, the substitution
`s = μ i L`, `L = d' + i x'` (`x = -μ x'`) turns the three model integrals

`T₀ = ∫ (s + iσ)^{-1/2} e^{iλ(â s + s³/3)} dx`, `T₁ = ∫ (s² + â)(s + iσ)^{-1/2} e^{iλ(â s + s³/3)} dx`,
`T₂ = ∫ i s (s + iσ)^{-1/2} e^{iλ(â s + s³/3)} dx`

(with `λ μ â = -2^{2/3} v`) into `μ^{1/2}`, `μ^{5/2}`, `μ^{3/2}` times the Laplace-Airy integrals of `UpperCfuAiryTerms`:

`e^{iπ/4} T₀ = 2 μ^{1/2} I_half(-v, τ)`, `e^{iπ/4} T₁ = -2√π μ^{5/2} J_{3/2}(v, τ)`,
`e^{iπ/4} T₂ = 2√π μ^{3/2} K₁(v, τ)`, `K₁(v, τ) = ∫_0^∞ t^{-1/2} e^{-τ t} Ai'(t - 2^{2/3} v) dt`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval
open FormalResearch.Special

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign

noncomputable section

/-- Change of variables `x = -μ x'` on the line `Im s = d`: `s = x + i d = μ i (d/μ + i x')`. -/
theorem line_rescale (f : ℂ → ℂ) {μ d : ℝ} (hμ : 0 < μ) :
    ∫ x : ℝ, f ((x : ℂ) + (d : ℂ) * Complex.I) =
      (μ : ℂ) * ∫ x : ℝ, f ((μ : ℂ) * Complex.I * airyLine (d / μ) x) := by
  have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have h1 : ∀ x : ℝ, f ((μ : ℂ) * Complex.I * airyLine (d / μ) x) =
      (fun y : ℝ => f ((y : ℂ) + (d : ℂ) * Complex.I)) (-μ * x) := by
    intro x
    simp only [airyLine]
    congr 1
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [h1]
  rw [Measure.integral_comp_mul_left (fun y : ℝ => f ((y : ℂ) + (d : ℂ) * Complex.I)) (-μ)]
  rw [Complex.real_smul]
  have : ((|(-μ)⁻¹| : ℝ) : ℂ) = (μ : ℂ)⁻¹ := by
    rw [inv_neg, abs_neg, abs_inv, abs_of_pos hμ]; push_cast; rfl
  rw [this, ← mul_assoc, mul_inv_cancel₀ hμ0, one_mul]

/-- The rescaled branch: `(s + iσ)^{-1/2}` (downward-cut root) at `s = μ i L`. -/
theorem sqrtInvDown_rescale {σ μ d : ℝ} (hσ : 0 ≤ σ) (hμ : 0 < μ) (hd : 0 < d) (x : ℝ) :
    sqrtInvDown σ ((μ : ℂ) * Complex.I * airyLine (d / μ) x) =
      ((μ ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.I * airyLine (d / μ) x + ((σ / μ : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) := by
  have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hd' : 0 < d / μ := by positivity
  set L : ℂ := airyLine (d / μ) x with hL
  have hw : 0 < (((σ / μ : ℝ) : ℂ) + L).re := by
    rw [hL]; simp [airyLine]; positivity
  have hw0 : ((σ / μ : ℝ) : ℂ) + L ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h1 : (σ : ℂ) - Complex.I * ((μ : ℂ) * Complex.I * L) = (μ : ℂ) * (((σ / μ : ℝ) : ℂ) + L) := by
    push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
  have h2 : Complex.I * L + ((σ / μ : ℝ) : ℂ) * Complex.I = Complex.I * (((σ / μ : ℝ) : ℂ) + L) := by ring
  unfold sqrtInvDown
  rw [h1, h2, upperCfu_rotated_cpow hw]
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hμ0 hw0), Complex.log_ofReal_mul hμ hw0, add_mul, Complex.exp_add]
  have e1 : ((μ ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) = Complex.exp ((Real.log μ : ℂ) * (-(1 / 2 : ℂ))) := by
    rw [Real.rpow_def_of_pos hμ]; push_cast; ring_nf
  have e2 : Complex.exp ((π / 2 : ℂ) * Complex.I * (-(1 / 2 : ℂ))) = Complex.exp (-(Complex.I * ((π / 4 : ℝ) : ℂ))) := by
    congr 1; push_cast; ring
  rw [e1, e2, Complex.cpow_def_of_ne_zero hw0]
  ring

/-- The line integral `∫ P(s) (s + iσ)^{-1/2} e^{iλ(â s + s³/3)} dx`, `s = x + i d`. -/
def lineT (P : ℂ → ℂ) (lam : ℝ) (ah : ℂ) (σ d : ℝ) : ℂ :=
  ∫ x : ℝ, P ((x : ℂ) + (d : ℂ) * Complex.I) * sqrtInvDown σ ((x : ℂ) + (d : ℂ) * Complex.I) *
    Complex.exp (Complex.I * (lam : ℂ) * (ah * ((x : ℂ) + (d : ℂ) * Complex.I) +
      ((x : ℂ) + (d : ℂ) * Complex.I) ^ 3 / 3))

/-- The cubic phase at `s = μ i L` is the Airy kernel: `i λ (â s + s³/3) = L³/3 - (λ μ â) L` when `λ μ³ = 1`. -/
theorem phase_rescale {lam μ : ℝ} (hlam : lam * μ ^ 3 = 1) (ah L : ℂ) :
    Complex.exp (Complex.I * (lam : ℂ) * (ah * ((μ : ℂ) * Complex.I * L) + ((μ : ℂ) * Complex.I * L) ^ 3 / 3)) =
      Complex.exp (L ^ 3 / 3 - ((lam * μ : ℝ) * ah : ℂ) * L) := by
  congr 1
  have h : (lam : ℂ) * (μ : ℂ) ^ 3 = 1 := by exact_mod_cast hlam
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  linear_combination (L ^ 3 / 3) * h + ((lam : ℂ) * μ * ah * L) * h2 + (L ^ 3 / 3 * lam * μ ^ 3) * h4

/-- The model line integral in the Airy-line variable. -/
theorem lineT_rescaled (P : ℂ → ℂ) {lam μ σ d : ℝ} (hμ : 0 < μ) (hlam : lam * μ ^ 3 = 1) (hσ : 0 ≤ σ) (hd : 0 < d)
    (ah : ℂ) :
    lineT P lam ah σ d = ((μ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∫ x : ℝ, P ((μ : ℂ) * Complex.I * airyLine (d / μ) x) *
      (airyKernel (d / μ) (((lam * μ : ℝ) * ah : ℂ)) x *
        (Complex.I * airyLine (d / μ) x + ((σ / μ : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) := by
  unfold lineT
  rw [line_rescale (fun s => P s * sqrtInvDown σ s *
    Complex.exp (Complex.I * (lam : ℂ) * (ah * s + s ^ 3 / 3))) hμ]
  have hpt : ∀ x : ℝ, P ((μ : ℂ) * Complex.I * airyLine (d / μ) x) *
      sqrtInvDown σ ((μ : ℂ) * Complex.I * airyLine (d / μ) x) *
      Complex.exp (Complex.I * (lam : ℂ) * (ah * ((μ : ℂ) * Complex.I * airyLine (d / μ) x) +
        ((μ : ℂ) * Complex.I * airyLine (d / μ) x) ^ 3 / 3)) =
      ((μ ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * (P ((μ : ℂ) * Complex.I * airyLine (d / μ) x) *
      (airyKernel (d / μ) (((lam * μ : ℝ) * ah : ℂ)) x *
        (Complex.I * airyLine (d / μ) x + ((σ / μ : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))) := by
    intro x
    rw [sqrtInvDown_rescale hσ hμ hd x, phase_rescale hlam, airyKernel]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  have : μ * μ ^ (-(1 : ℝ) / 2) = μ ^ (1 + (-(1 : ℝ) / 2)) := by
    rw [Real.rpow_add hμ, Real.rpow_one]
  rw [this]
  norm_num


/-- The odd Laplace-Airy kernel `K₁(v, τ) = ∫_0^∞ t^{-1/2} e^{-τ t} Ai'(t - 2^{2/3} v) dt`. -/
def K1ker (v τ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) * Real.exp (-(τ * t)) * airyAi' (t - 2 ^ (2 / 3 : ℝ) * v)

private lemma rpow_mul_sq {μ : ℝ} (hμ : 0 < μ) (p : ℝ) : μ ^ p * μ ^ 2 = μ ^ (p + 2) := by
  rw [show (μ ^ 2 : ℝ) = μ ^ (2 : ℝ) from (Real.rpow_natCast μ 2).symm, ← Real.rpow_add hμ]

private lemma rpow_mul_one' {μ : ℝ} (hμ : 0 < μ) (p : ℝ) : μ ^ p * μ = μ ^ (p + 1) := by
  rw [Real.rpow_add hμ, Real.rpow_one]

/-- **`T₀`**: `e^{iπ/4} ∫ (s + iσ)^{-1/2} e^{iλ(â s + s³/3)} dx = 2 μ^{1/2} I_half(u, τ)`, `2^{2/3} u = λ μ â`, `τ = σ/μ`. -/
theorem lineT0_eq {lam μ σ d u ah : ℝ} (hμ : 0 < μ) (hlam : lam * μ ^ 3 = 1) (hσ : 0 ≤ σ) (hd : 0 < d)
    (hah : lam * μ * ah = 2 ^ (2 / 3 : ℝ) * u) :
    Complex.exp ((π : ℂ) * Complex.I / 4) * lineT (fun _ => 1) lam (ah : ℂ) σ d =
      ((μ ^ (1 / 2 : ℝ) * (2 * Ihalf u (σ / μ)) : ℝ) : ℂ) := by
  have hA : (((lam * μ : ℝ) : ℂ) * (ah : ℂ)) = (((2 ^ (2 / 3 : ℝ) * u : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, hah]
  have hd' : 0 < d / μ := by positivity
  have hτd : 0 < σ / μ + d / μ := by positivity
  have h := upperCfu_leading_Ihalf hd' hτd u
  rw [lineT_rescaled _ hμ hlam hσ hd, hA]
  simp only [one_mul]
  rw [mul_left_comm, h]
  exact (Complex.ofReal_mul _ _).symm

/-- **`T₁`**: `e^{iπ/4} ∫ (s² + â)(s + iσ)^{-1/2} e^{iλ(â s + s³/3)} dx = -2√π μ^{5/2} J_{3/2}(v, τ)`, `λ μ â = -2^{2/3} v`. -/
theorem lineT1_eq {lam μ σ d v ah : ℝ} (hμ : 0 < μ) (hlam : lam * μ ^ 3 = 1) (hσ : 0 ≤ σ) (hd : 0 < d)
    (hah : lam * μ * ah = -(2 ^ (2 / 3 : ℝ) * v)) :
    Complex.exp ((π : ℂ) * Complex.I / 4) * lineT (fun s => s ^ 2 + (ah : ℂ)) lam (ah : ℂ) σ d =
      ((μ ^ (5 / 2 : ℝ) * (-2 * Real.sqrt π * J32 v (σ / μ)) : ℝ) : ℂ) := by
  have hA : (((lam * μ : ℝ) : ℂ) * (ah : ℂ)) = -(((2 ^ (2 / 3 : ℝ) * v : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, hah]; push_cast; ring
  have hah2 : ah = (lam * μ * ah) * μ ^ 2 := by
    calc ah = ah * (lam * μ ^ 3) := by rw [hlam, mul_one]
      _ = (lam * μ * ah) * μ ^ 2 := by ring
  have hahc : (ah : ℂ) = (-(((2 ^ (2 / 3 : ℝ) * v : ℝ)) : ℂ)) * (μ : ℂ) ^ 2 := by
    rw [← hA, ← Complex.ofReal_mul]
    have := congrArg (fun r : ℝ => (r : ℂ)) hah2
    simpa using this
  have hd' : 0 < d / μ := by positivity
  have hτd : 0 < σ / μ + d / μ := by positivity
  have h := upperCfu_secant_J32 hd' hτd v
  rw [lineT_rescaled _ hμ hlam hσ hd, hA]
  have hpt : ∀ x : ℝ, (((μ : ℂ) * Complex.I * airyLine (d / μ) x) ^ 2 + (ah : ℂ)) *
      (airyKernel (d / μ) (-(((2 ^ (2 / 3 : ℝ) * v : ℝ)) : ℂ)) x *
        (Complex.I * airyLine (d / μ) x + ((σ / μ : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) =
      (μ : ℂ) ^ 2 * (((Complex.I * airyLine (d / μ) x) ^ 2 - (((2 ^ (2 / 3 : ℝ) * v : ℝ)) : ℂ)) *
        airyKernel (d / μ) (-(((2 ^ (2 / 3 : ℝ) * v : ℝ)) : ℂ)) x *
        (Complex.I * airyLine (d / μ) x + ((σ / μ : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) := by
    intro x
    rw [hahc]; ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have key : ∀ (E W a b : ℂ), E * (a * (b * W)) = a * b * (E * W) := fun _ _ _ _ => by ring
  rw [key, h, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, rpow_mul_sq hμ]
  rw [show (1 / 2 + 2 : ℝ) = 5 / 2 by norm_num]

/-- **`T₂`**: `e^{iπ/4} ∫ i s (s + iσ)^{-1/2} e^{iλ(â s + s³/3)} dx = 2√π μ^{3/2} K₁(v, τ)`, `λ μ â = -2^{2/3} v`. -/
theorem lineT2_eq {lam μ σ d v ah : ℝ} (hμ : 0 < μ) (hlam : lam * μ ^ 3 = 1) (hσ : 0 ≤ σ) (hd : 0 < d)
    (hah : lam * μ * ah = -(2 ^ (2 / 3 : ℝ) * v)) :
    Complex.exp ((π : ℂ) * Complex.I / 4) * lineT (fun s => Complex.I * s) lam (ah : ℂ) σ d =
      ((μ ^ (3 / 2 : ℝ) * (2 * Real.sqrt π * K1ker v (σ / μ)) : ℝ) : ℂ) := by
  have hA : (((lam * μ : ℝ) : ℂ) * (ah : ℂ)) = -(((2 ^ (2 / 3 : ℝ) * v : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, hah]; push_cast; ring
  have hd' : 0 < d / μ := by positivity
  have hτd : 0 < σ / μ + d / μ := by positivity
  have h := upperCfu_odd_airy_deriv hd' hτd v
  rw [lineT_rescaled _ hμ hlam hσ hd, hA]
  have hpt : ∀ x : ℝ, (Complex.I * ((μ : ℂ) * Complex.I * airyLine (d / μ) x)) *
      (airyKernel (d / μ) (-(((2 ^ (2 / 3 : ℝ) * v : ℝ)) : ℂ)) x *
        (Complex.I * airyLine (d / μ) x + ((σ / μ : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) =
      (μ : ℂ) * ((Complex.I * (Complex.I * airyLine (d / μ) x)) *
        airyKernel (d / μ) (-(((2 ^ (2 / 3 : ℝ) * v : ℝ)) : ℂ)) x *
        (Complex.I * airyLine (d / μ) x + ((σ / μ : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) := by
    intro x; ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have key : ∀ (E W a b : ℂ), E * (a * (b * W)) = a * b * (E * W) := fun _ _ _ _ => by ring
  have hmu : μ ^ (1 / 2 : ℝ) * μ = μ ^ (3 / 2 : ℝ) := by
    rw [rpow_mul_one' hμ]; norm_num
  rw [key, h, ← hmu]
  unfold K1ker
  push_cast
  ring

/-- Linearity in the secant coefficients, and the exponent algebra `e^{iψ s} e^{iλ(a s + s³/3)} = e^{iλ(â s + s³/3)}`:
the model integral is `C₀ T₀ + C₁ T₁ + B₁ T₂` (all three integrands are Gaussian-integrable).  Class: proved. -/
theorem modelInt_split {lam a ψ ahr σ s₁ : ℝ} (hlam : 0 < lam) (hs : 0 < s₁) (hah : -(s₁ ^ 2 / 2) ≤ a)
    (hσ : 0 ≤ σ) (hlin : lam * ahr = lam * a + ψ) (C0 C1 B1 : ℂ) :
    (∫ x : ℝ, modelAmp σ ψ (ahr : ℂ) C0 C1 B1 ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x) =
      C0 * lineT (fun _ => 1) lam (ahr : ℂ) σ (s₁ / 2) + C1 * lineT (fun s => s ^ 2 + (ahr : ℂ)) lam (ahr : ℂ) σ (s₁ / 2) +
        B1 * lineT (fun s => Complex.I * s) lam (ahr : ℂ) σ (s₁ / 2) := by
  have hd0 : 0 < s₁ / 2 := by positivity
  have hcast : (lam : ℂ) * (ahr : ℂ) = (lam : ℂ) * (a : ℂ) + (ψ : ℂ) := by exact_mod_cast hlin
  -- the three unit pieces
  set m0 := fun s : ℂ => modelAmp σ ψ (ahr : ℂ) 1 0 0 s with hm0
  set m1 := fun s : ℂ => modelAmp σ ψ (ahr : ℂ) 0 1 0 s with hm1
  set m2 := fun s : ℂ => modelAmp σ ψ (ahr : ℂ) 0 0 1 s with hm2
  have hsum : ∀ s : ℂ, modelAmp σ ψ (ahr : ℂ) C0 C1 B1 s = C0 * m0 s + C1 * m1 s + B1 * m2 s := by
    intro s; simp only [hm0, hm1, hm2, modelAmp]; ring
  have hint : ∀ (c0 c1 c2 : ℂ), IntegrableOn (fun x : ℝ => modelAmp σ ψ (ahr : ℂ) c0 c1 c2
      ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x) univ := by
    intro c0 c1 c2
    obtain ⟨Wm, hWm0, hmb⟩ : ∃ Wm : ℝ, 0 ≤ Wm ∧ ∀ x : ℝ, ‖modelAmp σ ψ (ahr : ℂ) c0 c1 c2
        ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ Wm * (1 + x ^ 2) :=
      ⟨_, by positivity, norm_modelAmp_line_le hσ hd0 (ahr : ℂ) c0 c1 c2⟩
    have hφc := continuous_linePhase lam a s₁
    have hκ : 0 < lam * (s₁ / 2) / 2 := by positivity
    have h := gauss_majorant (Φ := fun x : ℝ => modelAmp σ ψ (ahr : ℂ) c0 c1 c2
        ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x) (S := univ)
      (K := Wm * Real.exp (lam * (s₁ / 2) * (7 / 12 * s₁ ^ 2)) * (1 + 4 / (lam * (s₁ / 2)))) (b := lam * (s₁ / 2) / 2)
      (t := 0) hκ (by positivity) MeasurableSet.univ
      (((continuous_modelAmp_line hσ hd0 (ahr : ℂ) c0 c1 c2).mul hφc).aestronglyMeasurable.restrict)
      (fun x _ => norm_model_phase_le hlam hs hah hWm0 (hmb x))
    exact h.1
  have hi0 := hint 1 0 0
  have hi1 := hint 0 1 0
  have hi2 := hint 0 0 1
  have hpt : ∀ x : ℝ, modelAmp σ ψ (ahr : ℂ) C0 C1 B1 ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x =
      C0 * (m0 ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x) +
      C1 * (m1 ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x) +
      B1 * (m2 ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x) := by
    intro x; rw [hsum]; ring
  have hline : ∀ (P : ℂ → ℂ) (c0 c1 c2 : ℂ), (∀ s : ℂ, modelAmp σ ψ (ahr : ℂ) c0 c1 c2 s =
      (c0 + (s ^ 2 + (ahr : ℂ)) * c1 + Complex.I * s * c2) * sqrtInvDown σ s * Complex.exp (Complex.I * (ψ : ℂ) * s)) →
      ∀ x : ℝ, modelAmp σ ψ (ahr : ℂ) c0 c1 c2 ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x =
        (c0 + (((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 2 + (ahr : ℂ)) * c1 +
          Complex.I * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * c2) *
        sqrtInvDown σ ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * (lam : ℂ) * ((ahr : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
          ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3)) := by
    intro P c0 c1 c2 _ x
    set s : ℂ := (x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I with hs'
    have he : Complex.exp (Complex.I * (ψ : ℂ) * s) * linePhase lam a s₁ x =
        Complex.exp (Complex.I * (lam : ℂ) * ((ahr : ℂ) * s + s ^ 3 / 3)) := by
      unfold linePhase
      rw [← Complex.exp_add]
      congr 1
      linear_combination (Complex.I * s) * (-hcast)
    unfold modelAmp
    calc _ = (c0 + (s ^ 2 + (ahr : ℂ)) * c1 + Complex.I * s * c2) * sqrtInvDown σ s *
          (Complex.exp (Complex.I * (ψ : ℂ) * s) * linePhase lam a s₁ x) := by ring
      _ = _ := by rw [he]
  have e0 := hline (fun _ => 1) 1 0 0 (fun s => rfl)
  have e1 := hline (fun _ => 1) 0 1 0 (fun s => rfl)
  have e2 := hline (fun _ => 1) 0 0 1 (fun s => rfl)
  simp only [hpt]
  have I0 : Integrable (fun x : ℝ => m0 ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x) :=
    integrableOn_univ.mp hi0
  have I1 : Integrable (fun x : ℝ => m1 ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x) :=
    integrableOn_univ.mp hi1
  have I2 : Integrable (fun x : ℝ => m2 ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x) :=
    integrableOn_univ.mp hi2
  have I01 : Integrable (fun x : ℝ => C0 * (m0 ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x) +
      C1 * (m1 ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x)) :=
    (I0.const_mul C0).add (I1.const_mul C1)
  rw [integral_add I01 (I2.const_mul B1),
    integral_add (I0.const_mul C0) (I1.const_mul C1), integral_const_mul, integral_const_mul, integral_const_mul]
  unfold lineT
  have f0 : ∀ x : ℝ, m0 ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x =
      (fun _ : ℂ => (1 : ℂ)) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
        sqrtInvDown σ ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * (lam : ℂ) * ((ahr : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
          ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3)) := fun x => by
    simp only [hm0]; rw [e0 x]; ring
  have f1 : ∀ x : ℝ, m1 ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x =
      (fun s : ℂ => s ^ 2 + (ahr : ℂ)) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
        sqrtInvDown σ ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * (lam : ℂ) * ((ahr : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
          ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3)) := fun x => by
    simp only [hm1]; rw [e1 x]; ring
  have f2 : ∀ x : ℝ, m2 ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) * linePhase lam a s₁ x =
      (fun s : ℂ => Complex.I * s) ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
        sqrtInvDown σ ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * (lam : ℂ) * ((ahr : ℂ) * ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) +
          ((x : ℂ) + ((s₁ / 2 : ℝ) : ℂ) * Complex.I) ^ 3 / 3)) := fun x => by
    simp only [hm2]; rw [e2 x]; ring
  simp_rw [f0, f1, f2]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.line_rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms line_rescale

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.sqrtInvDown_rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sqrtInvDown_rescale

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.phase_rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phase_rescale

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.lineT_rescaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lineT_rescaled

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.lineT0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lineT0_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.lineT1_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lineT1_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.lineT2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lineT2_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.modelInt_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms modelInt_split

end

end FormalResearch.ModularBootstrap.FiveTerm
