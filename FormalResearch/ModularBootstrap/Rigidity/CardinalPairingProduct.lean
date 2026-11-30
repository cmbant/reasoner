module

public import FormalResearch.ModularBootstrap.Rigidity.CardinalPairingWeighted

/-!
# Product exactness for real entire functions with squares in the Airy class (PM-3A)

`paper: positive_mixtures.tex`, proof of Theorem PM.12 (`pmix:rigidity`) (c), Step 4 (`ν` pairs products
of entire functions like Lebesgue measure does).

For `ν` locally finite, carried by `(-∞, B₀]`, with the ideal inequality for every admissible two-zero datum, and
`f, g` entire, real on `ℝ`, with `f², g² ∈ InAiryClass` (`Paper I` `𝒢`):

* `product_exactness`: `f g ∈ L¹(ν)` and `∫ f g dν = ∫ f g du`;
* `product_exactness_weighted`: if moreover `z f², z g² ∈ InAiryClass`, then `u f g ∈ L¹(ν)` and
  `∫ u f g dν = ∫ u f g du`.

Method: by the real Airy-PW converse (`exists_airyCardinalSeries_of_sq`) `f = f_c`, `g = f_d` with `c, d ∈ ℓ²`;
the ordinary and weighted cardinal pairings (`cardinal_series_pairing`, `cardinal_series_weighted_pairing`) give both
sides as `⟪c, d⟫` resp. `Σ a_n c_n d_n`; the Lebesgue side is Dirichlet quadrature (`inAiryClass_quadrature_re`)
for `f g` resp. `z f g`, the latter in the Airy class by `InAiryClass.mul_of_zsq`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.Special FormalResearch.SignUncertainty
open FormalResearch.ModularBootstrap.TwoLevel FormalResearch.ModularBootstrap.Upper.Rigidity

/-! ### `z f₁ f₂` is in the Airy class if `z f₁²` and `z f₂²` are -/

/-- Weighted analogue of `InAiryClass.mul_of_sq`. -/
lemma InAiryClass.mul_of_zsq {f₁ f₂ : ℂ → ℂ}
    (hd₁ : Differentiable ℂ f₁) (hd₂ : Differentiable ℂ f₂)
    (hr₁ : ∀ x : ℝ, (f₁ (x : ℂ)).im = 0) (hr₂ : ∀ x : ℝ, (f₂ (x : ℂ)).im = 0)
    (hsq₁ : InAiryClass (fun z => z * f₁ z ^ 2)) (hsq₂ : InAiryClass (fun z => z * f₂ z ^ 2)) :
    InAiryClass (fun z => z * (f₁ z * f₂ z)) := by
  have hreal : ∀ x : ℝ, ((x : ℂ) * (f₁ (x : ℂ) * f₂ (x : ℂ))).im = 0 := by
    intro x
    simp [Complex.mul_im, hr₁ x, hr₂ x]
  refine ⟨differentiable_id.mul (hd₁.mul hd₂), ?_, ?_, hreal⟩
  · have hdom : Integrable (fun x : ℝ =>
        (‖(x : ℂ) * f₁ (x : ℂ) ^ 2‖ + ‖(x : ℂ) * f₂ (x : ℂ) ^ 2‖) / 2) :=
      (hsq₁.2.1.norm.add hsq₂.2.1.norm).div_const 2
    have hmeas : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) * (f₁ (x : ℂ) * f₂ (x : ℂ))) volume :=
      (Complex.continuous_ofReal.mul ((hd₁.continuous.comp Complex.continuous_ofReal).mul
        (hd₂.continuous.comp Complex.continuous_ofReal))).aestronglyMeasurable
    refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
    have e1 : ‖(x : ℂ) * (f₁ (x : ℂ) * f₂ (x : ℂ))‖ = ‖(x : ℂ)‖ * (‖f₁ (x : ℂ)‖ * ‖f₂ (x : ℂ)‖) := by
      rw [norm_mul, norm_mul]
    rw [e1, norm_mul, norm_mul, norm_pow, norm_pow]
    have h0 : 0 ≤ ‖(x : ℂ)‖ := norm_nonneg _
    nlinarith only [mul_nonneg h0 (sq_nonneg (‖f₁ (x : ℂ)‖ - ‖f₂ (x : ℂ)‖))]
  · obtain ⟨C₁, ν₁, hC₁, hb₁⟩ := hsq₁.2.2.1
    obtain ⟨C₂, ν₂, hC₂, hb₂⟩ := hsq₂.2.2.1
    set C := max C₁ C₂
    set ν := max ν₁ ν₂
    have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
    refine ⟨C, ν, hC, fun z => ?_⟩
    have h1z : 1 ≤ 1 + ‖z‖ := by linarith only [norm_nonneg z]
    have henv_nn : 0 ≤ airyEnv z := (airyEnv_pos z).le
    have hp₁ : (1 + ‖z‖) ^ ν₁ ≤ (1 + ‖z‖) ^ ν :=
      Real.rpow_le_rpow_of_exponent_le h1z (le_max_left _ _)
    have hp₂ : (1 + ‖z‖) ^ ν₂ ≤ (1 + ‖z‖) ^ ν :=
      Real.rpow_le_rpow_of_exponent_le h1z (le_max_right _ _)
    have hu₁ : ‖z * f₁ z ^ 2‖ ≤ C * (1 + ‖z‖) ^ ν * airyEnv z :=
      (hb₁ z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left _ _) hp₁ (Real.rpow_nonneg (by positivity) _) hC) henv_nn)
    have hu₂ : ‖z * f₂ z ^ 2‖ ≤ C * (1 + ‖z‖) ^ ν * airyEnv z :=
      (hb₂ z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) hp₂ (Real.rpow_nonneg (by positivity) _) hC) henv_nn)
    have hnn : 0 ≤ C * (1 + ‖z‖) ^ ν * airyEnv z :=
      mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by positivity) _)) henv_nn
    refine le_of_sq_le_sq ?_ hnn
    have e : ‖z * (f₁ z * f₂ z)‖ ^ 2 = ‖z * f₁ z ^ 2‖ * ‖z * f₂ z ^ 2‖ := by
      simp only [norm_mul, norm_pow]; ring
    rw [e, sq (C * _ * _)]
    exact mul_le_mul hu₁ hu₂ (norm_nonneg _) hnn

/-! ### Lebesgue side -/

/-- Polarised Parseval: `∫ f_c f_d du = ⟪c, d⟫`. -/
lemma integral_airyCardinalSeriesR_mul (c d : lp (fun _ : ℕ => ℝ) 2) :
    Integrable (fun u : ℝ => airyCardinalSeriesR c u * airyCardinalSeriesR d u) ∧
      ∫ u : ℝ, airyCardinalSeriesR c u * airyCardinalSeriesR d u = inner ℝ c d := by
  have i1 := integrable_sq_airyCardinalSeriesR (c + d)
  have i2 := integrable_sq_airyCardinalSeriesR (c - d)
  have e : (fun u : ℝ => airyCardinalSeriesR c u * airyCardinalSeriesR d u) = fun u =>
      (1 / 4 : ℝ) * (airyCardinalSeriesR (c + d) u ^ 2 - airyCardinalSeriesR (c - d) u ^ 2) := by
    funext u; rw [airyCardinalSeriesR_add, airyCardinalSeriesR_sub]; ring
  rw [e]
  refine ⟨(i1.sub i2).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub i1 i2, integral_sq_airyCardinalSeriesR,
    integral_sq_airyCardinalSeriesR, norm_add_sq_real, norm_sub_sq_real]
  ring

/-- The cardinal coefficients of `q = f_c` are `c_n = q(a_n) / Ai'(a_n)`. -/
lemma re_eq_coeff_mul {q : ℂ → ℂ} {c : lp (fun _ : ℕ => ℝ) 2}
    (hc : ∀ n : ℕ, c n = (q (airyZ n : ℂ)).re / airyAi' (airyZ n)) (n : ℕ) :
    (q (airyZ n : ℂ)).re = c n * airyAi' (airyZ n) := by
  rw [hc n]; exact (div_mul_cancel₀ _ (airyAi'_airyZ_ne_zero n)).symm

/-- Weighted Dirichlet quadrature for a product `f g` with `z f g ∈ InAiryClass`:
`Σ a_n c_n d_n = ∫ u f g du`. -/
lemma hasSum_weighted_product {f g : ℂ → ℂ} {c d : lp (fun _ : ℕ => ℝ) 2}
    (hfr : ∀ x : ℝ, (f (x : ℂ)).im = 0) (hgr : ∀ x : ℝ, (g (x : ℂ)).im = 0)
    (hc : ∀ n : ℕ, c n = (f (airyZ n : ℂ)).re / airyAi' (airyZ n))
    (hd : ∀ n : ℕ, d n = (g (airyZ n : ℂ)).re / airyAi' (airyZ n))
    (hF : InAiryClass (fun z => z * (f z * g z))) :
    HasSum (fun n : ℕ => airyZ n * (c n * d n)) (∫ u : ℝ, u * ((f (u : ℂ)).re * (g (u : ℂ)).re)) := by
  have hquad := inAiryClass_quadrature_re hF
  have hre : ∀ u : ℝ, (((u : ℂ) * (f (u : ℂ) * g (u : ℂ)))).re = u * ((f (u : ℂ)).re * (g (u : ℂ)).re) := by
    intro u
    simp [Complex.mul_re, Complex.mul_im, hfr u, hgr u]
  simp_rw [hre] at hquad
  refine hquad.congr_fun fun n => ?_
  have e1 := re_eq_coeff_mul hc n
  have e2 := re_eq_coeff_mul hd n
  rw [e1, e2]
  have hne : airyAi' (airyZ n) ≠ 0 := airyAi'_airyZ_ne_zero n
  field_simp

/-- If `f = f_c` on `ℂ`, the real part of `f` on `ℝ` is `airyCardinalSeriesR c`. -/
lemma airyCardinalSeriesR_eq_re {f : ℂ → ℂ} {c : lp (fun _ : ℕ => ℝ) 2}
    (h : ∀ z : ℂ, f z = airyCardinalSeries c z) (u : ℝ) : (f (u : ℂ)).re = airyCardinalSeriesR c u := by
  rw [h]; rfl

/-! ### Exactness -/

/-- **Product exactness** (`pmix:rigidity`(c)): for real entire `f, g` with `f², g² ∈ InAiryClass`,
`f g ∈ L¹(ν)` and `∫ f g dν = ∫ f g du`. -/
theorem product_exactness {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B₀ : ℝ} (hB₀ : ν (Ioi B₀) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B₀ δ.win δ.q (∫ u, δ.win u))
    {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfr : ∀ x : ℝ, (f (x : ℂ)).im = 0) (hgr : ∀ x : ℝ, (g (x : ℂ)).im = 0)
    (hf2 : InAiryClass (fun z => f z ^ 2)) (hg2 : InAiryClass (fun z => g z ^ 2)) :
    Integrable (fun u : ℝ => (f (u : ℂ)).re * (g (u : ℂ)).re) ν ∧
      ∫ u : ℝ, (f (u : ℂ)).re * (g (u : ℂ)).re ∂ν = ∫ u : ℝ, (f (u : ℂ)).re * (g (u : ℂ)).re := by
  obtain ⟨c, hc, hfc, -⟩ := exists_airyCardinalSeries_of_sq hf hfr hf2
  obtain ⟨d, hd, hgd, -⟩ := exists_airyCardinalSeries_of_sq hg hgr hg2
  have e : (fun u : ℝ => (f (u : ℂ)).re * (g (u : ℂ)).re) =
      fun u => airyCardinalSeriesR c u * airyCardinalSeriesR d u :=
    funext fun u => by rw [airyCardinalSeriesR_eq_re hfc, airyCardinalSeriesR_eq_re hgd]
  rw [e]
  obtain ⟨h1, h2⟩ := cardinal_series_pairing hB₀ hI c d
  exact ⟨h1, h2.trans (integral_airyCardinalSeriesR_mul c d).2.symm⟩

/-- **Weighted product exactness**: if also `z f², z g² ∈ InAiryClass`, then `u f g ∈ L¹(ν)` and
`∫ u f g dν = ∫ u f g du`. -/
theorem product_exactness_weighted {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {B₀ : ℝ}
    (hB₀ : ν (Ioi B₀) = 0)
    (hI : ∀ δ : IdealDatum, δ.Adm → IdealIneq ν B₀ δ.win δ.q (∫ u, δ.win u))
    {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfr : ∀ x : ℝ, (f (x : ℂ)).im = 0) (hgr : ∀ x : ℝ, (g (x : ℂ)).im = 0)
    (hf2 : InAiryClass (fun z => f z ^ 2)) (hg2 : InAiryClass (fun z => g z ^ 2))
    (hzf2 : InAiryClass (fun z => z * f z ^ 2)) (hzg2 : InAiryClass (fun z => z * g z ^ 2)) :
    Integrable (fun u : ℝ => u * ((f (u : ℂ)).re * (g (u : ℂ)).re)) ν ∧
      ∫ u : ℝ, u * ((f (u : ℂ)).re * (g (u : ℂ)).re) ∂ν =
        ∫ u : ℝ, u * ((f (u : ℂ)).re * (g (u : ℂ)).re) := by
  obtain ⟨c, hc, hfc, -⟩ := exists_airyCardinalSeries_of_sq hf hfr hf2
  obtain ⟨d, hd, hgd, -⟩ := exists_airyCardinalSeries_of_sq hg hgr hg2
  have hcs : Summable fun n : ℕ => |airyZ n| * c n ^ 2 :=
    (summable_airyZ_mul_sq_iff c).2 (airyCardinal_coeff_weighted_hasSum hfr hzf2 c hc).summable
  have hds : Summable fun n : ℕ => |airyZ n| * d n ^ 2 :=
    (summable_airyZ_mul_sq_iff d).2 (airyCardinal_coeff_weighted_hasSum hgr hzg2 d hd).summable
  have hF := InAiryClass.mul_of_zsq hf hg hfr hgr hzf2 hzg2
  have hvol := hasSum_weighted_product hfr hgr hc hd hF
  have e : (fun u : ℝ => u * ((f (u : ℂ)).re * (g (u : ℂ)).re)) =
      fun u => -((0 - u) * (airyCardinalSeriesR c u * airyCardinalSeriesR d u)) :=
    funext fun u => by rw [airyCardinalSeriesR_eq_re hfc, airyCardinalSeriesR_eq_re hgd]; ring
  rw [e]
  obtain ⟨h1, h2⟩ := cardinal_series_weighted_pairing hB₀ hI 0 c d hcs hds
  refine ⟨h1.neg, ?_⟩
  rw [integral_neg]
  have h3 := h2.neg
  have e2 : (fun i => -((0 - airyZ i) * (c i * d i))) = fun i => airyZ i * (c i * d i) :=
    funext fun i => by ring
  rw [e2] at h3
  rw [← e]
  exact h3.unique hvol

/-- Lebesgue integrability of `f g` for `f², g² ∈ InAiryClass`. -/
lemma integrable_product {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfr : ∀ x : ℝ, (f (x : ℂ)).im = 0) (hgr : ∀ x : ℝ, (g (x : ℂ)).im = 0)
    (hf2 : InAiryClass (fun z => f z ^ 2)) (hg2 : InAiryClass (fun z => g z ^ 2)) :
    Integrable (fun u : ℝ => (f (u : ℂ)).re * (g (u : ℂ)).re) := by
  obtain ⟨c, hc, hfc, -⟩ := exists_airyCardinalSeries_of_sq hf hfr hf2
  obtain ⟨d, hd, hgd, -⟩ := exists_airyCardinalSeries_of_sq hg hgr hg2
  have e : (fun u : ℝ => (f (u : ℂ)).re * (g (u : ℂ)).re) =
      fun u => airyCardinalSeriesR c u * airyCardinalSeriesR d u :=
    funext fun u => by rw [airyCardinalSeriesR_eq_re hfc, airyCardinalSeriesR_eq_re hgd]
  rw [e]
  exact (integral_airyCardinalSeriesR_mul c d).1

/-- Lebesgue integrability of `u f g` for `z f², z g² ∈ InAiryClass`. -/
lemma integrable_product_weighted {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfr : ∀ x : ℝ, (f (x : ℂ)).im = 0) (hgr : ∀ x : ℝ, (g (x : ℂ)).im = 0)
    (hzf2 : InAiryClass (fun z => z * f z ^ 2)) (hzg2 : InAiryClass (fun z => z * g z ^ 2)) :
    Integrable (fun u : ℝ => u * ((f (u : ℂ)).re * (g (u : ℂ)).re)) := by
  have hF := InAiryClass.mul_of_zsq hf hg hfr hgr hzf2 hzg2
  refine hF.2.1.re.congr (Eventually.of_forall fun u => ?_)
  simp [hfr u, hgr u]

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.product_exactness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_exactness

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.product_exactness_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms product_exactness_weighted

end FormalResearch.ModularBootstrap.Rigidity
