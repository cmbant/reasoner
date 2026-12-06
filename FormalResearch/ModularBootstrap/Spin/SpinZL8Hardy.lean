module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL8Rows

/-!
# SPIN-Z Part L (L11, fourth module): near-slit densities and the Hardy control of Theorem L.8

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, proof of Theorem L.8
(`spinnotes:L8`), paragraph "Hardy control" (with `eq:L41`, `eq:L34`, `eq:airy-band-mass`).

For `E₁(z) = exp(4 i z³/3)` and `z ∈ ℍ`, `ũ = -z²`: `e^{V_j(ũ)} |E₁(z)| ≤ e^{o(1)}` uniformly for
`j ≤ J_2` and `‖z‖² ≤ Z` (`airyPotV_cancel`: `eq:L34` and `-(4/3) Re (csqrt(-z²))³ = (4/3) Im z³`);
`eq:L41` (`spinZ_L7_eqL41`) then bounds `‖z F̃_{n,j}(-z²) E₁(z)‖` by `(1 + o(1))` times the Poisson
extension of `W_{n,j}(t) = |t| ‖F̂_{n,j}(-t²)‖` plus `O(a^{-2} y / √L_n)`. Summing over the
`J = 2 J_max + 1` rows with weights `ω_j ≤ 1` gives the `hardy` field of `L8RowFacts`; the mass of
`W_n = ∑_j ω_j W_{n,j}` is `∑ ω_j B_{j,0} ≤ C M[Φ]` (`spinZ_L7_band_mass`, `W_mass`). The bundle is
`spinZ_L8_rowFacts`.
-/

@[expose] public section

open Real Complex Filter Topology Set Metric MeasureTheory Finset
open scoped Real ENNReal ComplexConjugate

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.Special

/-! ### The Airy potential against `E₁` -/

lemma csqrt_neg_sq_of_im_pos {z : ℂ} (hz : 0 < z.im) : csqrt (-(z ^ 2)) = -I * z := by
  have h : -(z ^ 2) = (-I * z) ^ 2 := by ring_nf; simp [Complex.I_sq]
  rw [h]
  exact csqrt_sq_of_re_pos (by simpa using hz)

/-- `‖E₁(z)‖ = exp (-(4/3) Im z³)` for `E₁(z) = exp(4 i z³/3)`. -/
lemma norm_E1 (z : ℂ) : ‖Complex.exp ((4 / 3 : ℂ) * I * z ^ 3)‖ = Real.exp (-(4 / 3) * (z ^ 3).im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- **`eq:L34` against `E₁`, retaining the spin penalty** (`spinnotes:L8`, `spinnotes:L8a`):
for the critical-slit witnesses of `CriticalSlitWitness` there are `δ₀, ρ₀, C_err > 0` with
`V_j(-z²) - (4/3) Im z³ ≤ -40 a Δ² Re ζ_j(b_j(-z²)) + C_err (a^{1/3} Δ² ‖z‖² + Δ ‖z‖³ + a^{-2/3} ‖z‖⁵)`
for `Im z > 0`, `Δ ≤ δ₀`, `a^{-2/3} ‖z‖² ≤ ρ₀`. -/
theorem airyPotV_cancel_penalty {v₁ Ccap : ℝ} (hv₁ : 0 < v₁) (hv₁h : v₁ ≤ 1 / 2) (hCcap : 0 ≤ Ccap) :
    ∃ δ₀ ρ₀ Cerr : ℝ, 0 < δ₀ ∧ 0 < ρ₀ ∧ 0 < Cerr ∧
      ∀ {a Δ : ℝ}, 0 < a → 0 ≤ Δ → Δ ≤ δ₀ →
      ∀ {E S : ℝ → ℝ}, CriticalSlitWitness Δ v₁ Ccap E S →
      ∀ {z : ℂ}, 0 < z.im → a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 ≤ ρ₀ →
        airyPotV a Δ E S (-z ^ 2) + (-(4 / 3) * (z ^ 3).im) ≤
          -40 * a * Δ ^ 2 * (airyZeta a Δ (-z ^ 2)).re +
          Cerr * (a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖z‖ ^ 2 + Δ * (‖z‖ ^ 2) ^ (3 / 2 : ℝ) +
            a ^ (-(2 / 3 : ℝ)) * (‖z‖ ^ 2) ^ (5 / 2 : ℝ)) := by
  obtain ⟨δ₀, ρ₀, Cerr, hδ₀, hρ₀, hCerr, hPot⟩ := airyPotV_le_of_witness hv₁ hv₁h hCcap
  have hξ := xiStar_pos
  refine ⟨min δ₀ (xiStar ^ 2 / 2), min ρ₀ airyChartRho0, Cerr, lt_min hδ₀ (by positivity),
    lt_min hρ₀ airyChartRho0_pos, hCerr, ?_⟩
  intro a Δ ha hΔ0 hΔ E S hW z hz hzρ
  have hΔ₀ : Δ ≤ δ₀ := hΔ.trans (min_le_left _ _)
  have hu : -z ^ 2 ∈ Complex.slitPlane := L8Limit.neg_sq_mem_slitPlane hz
  have hun : ‖-z ^ 2‖ = ‖z‖ ^ 2 := by rw [norm_neg, norm_pow]
  have hρ1 : a ^ (-(2 / 3 : ℝ)) * ‖-z ^ 2‖ ≤ ρ₀ := by rw [hun]; exact hzρ.trans (min_le_left _ _)
  have h1 := hPot ha hΔ0 hΔ₀ hW hu hρ1
  -- the cubic term cancels `E₁`
  have hcube : -(4 / 3) * (csqrt (-z ^ 2) ^ 3).re + (-(4 / 3) * (z ^ 3).im) = 0 := by
    rw [csqrt_neg_sq_of_im_pos hz]
    have : (-I * z) ^ 3 = I * z ^ 3 := by
      have : (-I * z) ^ 3 = (-I) ^ 3 * z ^ 3 := by ring
      rw [this]; congr 1; simp [pow_succ, Complex.I_mul_I]
    rw [this]
    simp [Complex.mul_re]
  rw [hun] at h1
  linarith

/-- **`eq:L34` against `E₁`** (`spinnotes:L8`, Hardy control): for the critical-slit witnesses of
`CriticalSlitWitness` there are `δ₀, ρ₀, C_err > 0` with
`V_j(-z²) - (4/3) Im z³ ≤ C_err (a^{1/3} Δ² ‖z‖² + Δ ‖z‖³ + a^{-2/3} ‖z‖⁵)`
for `Im z > 0`, `Δ ≤ δ₀`, `a^{-2/3} ‖z‖² ≤ ρ₀`. -/
theorem airyPotV_cancel {v₁ Ccap : ℝ} (hv₁ : 0 < v₁) (hv₁h : v₁ ≤ 1 / 2) (hCcap : 0 ≤ Ccap) :
    ∃ δ₀ ρ₀ Cerr : ℝ, 0 < δ₀ ∧ 0 < ρ₀ ∧ 0 < Cerr ∧
      ∀ {a Δ : ℝ}, 0 < a → 0 ≤ Δ → Δ ≤ δ₀ →
      ∀ {E S : ℝ → ℝ}, CriticalSlitWitness Δ v₁ Ccap E S →
      ∀ {z : ℂ}, 0 < z.im → a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 ≤ ρ₀ →
        airyPotV a Δ E S (-z ^ 2) + (-(4 / 3) * (z ^ 3).im) ≤
          Cerr * (a ^ (1 / 3 : ℝ) * Δ ^ 2 * ‖z‖ ^ 2 + Δ * (‖z‖ ^ 2) ^ (3 / 2 : ℝ) +
            a ^ (-(2 / 3 : ℝ)) * (‖z‖ ^ 2) ^ (5 / 2 : ℝ)) := by
  obtain ⟨δ₀, ρ₀, Cerr, hδ₀, hρ₀, hCerr, hPot⟩ := airyPotV_cancel_penalty hv₁ hv₁h hCcap
  have hξ := xiStar_pos
  refine ⟨min δ₀ (xiStar ^ 2 / 2), min ρ₀ airyChartRho0, Cerr, lt_min hδ₀ (by positivity),
    lt_min hρ₀ airyChartRho0_pos, hCerr, ?_⟩
  intro a Δ ha hΔ0 hΔ E S hW z hz hzρ
  have h1 := hPot ha hΔ0 (hΔ.trans (min_le_left _ _)) hW hz (hzρ.trans (min_le_left _ _))
  have hu : -z ^ 2 ∈ Complex.slitPlane := L8Limit.neg_sq_mem_slitPlane hz
  have hun : ‖-z ^ 2‖ = ‖z‖ ^ 2 := by rw [norm_neg, norm_pow]
  have hρ2 : a ^ (-(2 / 3 : ℝ)) * ‖-z ^ 2‖ ≤ airyChartRho0 := by
    rw [hun]; exact hzρ.trans (min_le_right _ _)
  have hΔξ : Δ ≤ xiStar ^ 2 / 2 := hΔ.trans (min_le_right _ _)
  have hbt : 0 < btOf kappaStar Δ :=
    btOf_pos_of_sub_pos (by unfold kappaStar; nlinarith [xiStar_pos])
  have hζ : 0 ≤ (airyZeta a Δ (-z ^ 2)).re :=
    (zetaB_re_pos hbt (airyB_mem_slitStrip ha hΔ0 hΔξ hρ2 hu)).le
  have hneg : -40 * a * Δ ^ 2 * (airyZeta a Δ (-z ^ 2)).re ≤ 0 := by
    have : 0 ≤ 40 * a * Δ ^ 2 * (airyZeta a Δ (-z ^ 2)).re := by positivity
    linarith
  linarith

/-! ### The error function `Θ(a) → 1` -/

/-- The multiplicative error of the Hardy bound: `(1 + C₁ a^{-1/13}) e^{η(a)}` with
`η(a) = C_err (a^{1/3} Δ_m² Z + Δ_m Z^{3/2} + a^{-2/3} Z^{5/2})`, `Δ_m = C_J a^{-1/3} (log a)^{1/3}`. -/
noncomputable def hardyTheta (C₁ Cerr CJ Z a : ℝ) : ℝ :=
  (1 + C₁ * a ^ (-(1 / 13 : ℝ))) *
    Real.exp (Cerr * (a ^ (1 / 3 : ℝ) * (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) ^ 2 * Z +
      (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) * Z ^ (3 / 2 : ℝ) +
      a ^ (-(2 / 3 : ℝ)) * Z ^ (5 / 2 : ℝ)))

lemma tendsto_hardyTheta (C₁ Cerr CJ Z : ℝ) :
    Tendsto (hardyTheta C₁ Cerr CJ Z) atTop (𝓝 1) := by
  have h13 : Tendsto (fun a : ℝ => a ^ (-(1 / 13 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hΔ : Tendsto (fun a : ℝ => CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    simpa [mul_assoc] using
      (tendsto_rpow_neg_mul_log_rpow (q := 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3)).const_mul CJ
  have hT1 : Tendsto (fun a : ℝ => a ^ (1 / 3 : ℝ) *
      (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_mul_log_rpow (q := 2 / 3) (by norm_num : (0 : ℝ) < 1 / 3)).const_mul (CJ ^ 2)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with a ha
    have ha0 : 0 < a := by linarith
    have hl0 : 0 ≤ Real.log a := Real.log_nonneg ha.le
    have e1 : (a ^ (-(1 / 3 : ℝ))) ^ 2 = a ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
    have e2 : ((Real.log a) ^ (1 / 3 : ℝ)) ^ 2 = (Real.log a) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl0]; norm_num
    have e3 : a ^ (1 / 3 : ℝ) * a ^ (-(2 / 3 : ℝ)) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha0]; norm_num
    calc CJ ^ 2 * (a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ))
        = CJ ^ 2 * ((a ^ (1 / 3 : ℝ) * a ^ (-(2 / 3 : ℝ))) * (Real.log a) ^ (2 / 3 : ℝ)) := by rw [e3]
      _ = a ^ (1 / 3 : ℝ) * (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, e1, e2]; ring
  have hT3 : Tendsto (fun a : ℝ => a ^ (-(2 / 3 : ℝ)) * Z ^ (5 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).mul_const (Z ^ (5 / 2 : ℝ))
  have hin : Tendsto (fun a : ℝ => Cerr * (a ^ (1 / 3 : ℝ) *
      (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) ^ 2 * Z +
      (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) * Z ^ (3 / 2 : ℝ) +
      a ^ (-(2 / 3 : ℝ)) * Z ^ (5 / 2 : ℝ))) atTop (𝓝 0) := by
    have := (((hT1.mul_const Z).add (hΔ.mul_const (Z ^ (3 / 2 : ℝ)))).add hT3).const_mul Cerr
    simpa using this
  have h := ((h13.const_mul C₁).const_add 1).mul ((Real.continuous_exp.tendsto 0).comp hin)
  simp only [mul_zero, add_zero, Real.exp_zero, mul_one] at h
  exact h.congr fun a => rfl

lemma one_le_hardyTheta {C₁ Cerr CJ Z a : ℝ} (hC₁ : 0 ≤ C₁) (hCerr : 0 ≤ Cerr) (hCJ : 0 ≤ CJ)
    (hZ : 0 ≤ Z) (ha : 1 ≤ a) : 1 ≤ hardyTheta C₁ Cerr CJ Z a := by
  have ha0 : 0 < a := by linarith
  have hl : 0 ≤ Real.log a := Real.log_nonneg ha
  unfold hardyTheta
  have h1 : 1 ≤ 1 + C₁ * a ^ (-(1 / 13 : ℝ)) := by
    have : 0 ≤ C₁ * a ^ (-(1 / 13 : ℝ)) := by positivity
    linarith
  have h2 : 1 ≤ Real.exp (Cerr * (a ^ (1 / 3 : ℝ) * (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) ^ 2 * Z +
      (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) * Z ^ (3 / 2 : ℝ) +
      a ^ (-(2 / 3 : ℝ)) * Z ^ (5 / 2 : ℝ))) :=
    Real.one_le_exp (by positivity)
  nlinarith

/-! ### The Hardy bound at finite `a` -/

lemma norm_sq_add_mul_I (x y : ℝ) : ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]

/-- **Per-row Hardy bound at finite `a`, retaining the spin penalty** (`spinnotes:L8`,
`spinnotes:L8a`; `eq:L41` with `eq:L34` against `E₁`): for each `j ≤ 2 J_max`, bounds
`‖z‖ ‖F̃_{n,j}(-z²)‖ ‖E₁(z)‖` by `exp(-40 a Δ_j² Re ζ_j(-z²)) · Θ(a) · (∫ P_y |t| ‖F̂‖ + e₂)`. -/
theorem hardy_finite_row (E_enc : SpinZEnclosures) {C1 : ℝ} (hC1 : 0 < C1) {y Z : ℝ} (hy : 0 < y)
    (_hZ : 0 < Z) :
    ∃ a₀ C₁ C₂ Cerr CJ : ℝ, 100 ≤ a₀ ∧ 0 ≤ C₁ ∧ 0 < C₂ ∧ 0 < Cerr ∧ 0 < CJ ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ x : ℝ, x ^ 2 + y ^ 2 ≤ Z →
      ∀ j ≤ 2 * airyJMax C1 a,
        IntegrableOn
          (fun t : ℝ => poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖)
          (Ioo (-√(airyLn a)) (√(airyLn a))) ∧
        ‖(x : ℂ) + (y : ℂ) * I‖ * ‖airyFTilde a Φ N μ j 0 (-((x : ℂ) + (y : ℂ) * I) ^ 2)‖ *
            ‖Complex.exp ((4 / 3 : ℂ) * I * ((x : ℂ) + (y : ℂ) * I) ^ 3)‖ ≤
          Real.exp (-40 * a * ((j : ℝ) / (2 * a)) ^ 2 *
              (airyZeta a ((j : ℝ) / (2 * a)) (-((x : ℂ) + (y : ℂ) * I) ^ 2)).re) *
            hardyTheta C₁ Cerr CJ Z a *
            ((∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
                poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖) +
              C₂ * a ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
                (y / √(airyLn a))) := by
  obtain ⟨a₁, C₁, C₂, v₁, Ccap, KS, KE, ha₁, hC₁, hC₂, hv₁, hv₁h, hCcap, hKS, hKE, hL41⟩ :=
    spinZ_L7_eqL41 E_enc (K2 := 1) (C1 := C1) (Cstar := 1) one_pos hC1 one_pos
  obtain ⟨δ₀, ρ₀, Cerr, hδ₀, hρ₀, hCerr, hPot⟩ := airyPotV_cancel_penalty hv₁ hv₁h hCcap
  obtain ⟨a₂, CJ, ha₂, hCJ, hJ2⟩ := airyJ2_div_two_a_le hC1 one_pos
  have hΔev : ∀ᶠ a : ℝ in atTop, CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ δ₀ := by
    have h := (tendsto_rpow_neg_mul_log_rpow (q := 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3)).const_mul CJ
    rw [mul_zero] at h
    filter_upwards [h.eventually (ge_mem_nhds hδ₀)] with a ha
    simpa [mul_assoc] using ha
  obtain ⟨a₃, ha₃⟩ := eventually_atTop.1 (hΔev.and
    ((eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3) Z ρ₀ hρ₀).and
      (eventually_le_log_rpow 1 Z one_pos)))
  refine ⟨max (max a₁ a₂) a₃, C₁, C₂, Cerr, CJ, ha₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    hC₁.le, hC₂, hCerr, hCJ, ?_⟩
  intro a ha N μ hN hN1 hμ hNμ Φ hΦ x hx j hj
  have ha1 : a₁ ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha
  have ha2 : a₂ ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
  have ha3 : a₃ ≤ a := (le_max_right _ _).trans ha
  obtain ⟨hΔm, hρ, hlogZ⟩ := ha₃ a ha3
  have ha0 : 0 < a := by linarith [ha₁, ha1, ha₂]
  set z : ℂ := (x : ℂ) + (y : ℂ) * I with hz
  have hzim : 0 < z.im := by simpa [hz] using hy
  have hzre : z.re = x := by simp [hz]
  have hzim' : z.im = y := by simp [hz]
  have hz2 : ‖z‖ ^ 2 ≤ Z := by rw [hz, norm_sq_add_mul_I]; exact hx
  have hz2K : ‖z‖ ^ 2 ≤ 1 * (Real.log a) ^ (2 / 3 : ℝ) := hz2.trans hlogZ
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  set L : ℝ := √(airyLn a) with hL
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  set e₂ : ℝ := C₂ * a ^ (-(2 : ℝ)) * M * (y / L) with he₂
  have he₂0 : 0 ≤ e₂ := by positivity
  have hjJ : j ≤ airyJ2 C1 1 a := hj.trans (airyJMax_two_mul_le_airyJ2 C1 1 a)
  obtain ⟨Em, E, S, hWit, hr⟩ := hL41 ha1 hjJ
  obtain ⟨hint, hbd⟩ := hr hN hN1 hμ hNμ (k := 0) (Nat.zero_le _) hΦ (z := z) hzim
    (by simpa using hz2K)
  rw [hzre, hzim'] at hint hbd
  refine ⟨hint, ?_⟩
  have hΔ0 : (0 : ℝ) ≤ (j : ℝ) / (2 * a) := by positivity
  have hΔm' : (j : ℝ) / (2 * a) ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) := hJ2 ha2 hjJ
  have hρz : a ^ (-(2 / 3 : ℝ)) * ‖z‖ ^ 2 ≤ ρ₀ :=
    (mul_le_mul_of_nonneg_left hz2 (by positivity)).trans hρ
  have hcancel := hPot ha0 hΔ0 (hΔm'.trans hΔm) hWit.crit hzim hρz
  set Δ : ℝ := (j : ℝ) / (2 * a) with hΔ
  set Δm : ℝ := CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) with hΔmdef
  set pen : ℝ := -40 * a * Δ ^ 2 * (airyZeta a Δ (-z ^ 2)).re with hpen
  have hη : airyPotV a Δ E S (-z ^ 2) + (-(4 / 3) * (z ^ 3).im) ≤
      pen + Cerr * (a ^ (1 / 3 : ℝ) * Δm ^ 2 * Z + Δm * Z ^ (3 / 2 : ℝ) + a ^ (-(2 / 3 : ℝ)) * Z ^ (5 / 2 : ℝ)) := by
    refine hcancel.trans ?_
    have hz0 : 0 ≤ ‖z‖ ^ 2 := by positivity
    have hlog0 : 0 ≤ Real.log a := Real.log_nonneg (by linarith [ha₁, ha1])
    have hΔm0 : 0 ≤ Δm := by
      rw [hΔmdef]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hlog0 _)
    gcongr
  have hFhat : ‖airyFHat a Φ N μ j 0 (-z ^ 2)‖ = ‖airyFTilde a Φ N μ j 0 (-z ^ 2)‖ := by
    rw [norm_airyFHat]; simp
  rw [hFhat] at hbd
  have hI0 : 0 ≤ ∫ t in Ioo (-L) L, poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖ :=
    setIntegral_nonneg measurableSet_Ioo fun t _ => by
      have : 0 ≤ poissonKernel x y t := by
        unfold poissonKernel; positivity
      positivity
  have hc0 : 0 ≤ 1 + C₁ * a ^ (-(1 / 13 : ℝ)) := by positivity
  rw [norm_E1]
  calc ‖z‖ * ‖airyFTilde a Φ N μ j 0 (-z ^ 2)‖ * Real.exp (-(4 / 3) * (z ^ 3).im)
      ≤ ((1 + C₁ * a ^ (-(1 / 13 : ℝ))) * Real.exp (airyPotV a Δ E S (-z ^ 2)) *
          ((∫ t in Ioo (-L) L, poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖) +
            C₂ * a ^ (-(2 : ℝ)) * M * (y / L))) * Real.exp (-(4 / 3) * (z ^ 3).im) :=
        mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
    _ = (1 + C₁ * a ^ (-(1 / 13 : ℝ))) * Real.exp (airyPotV a Δ E S (-z ^ 2) + (-(4 / 3) * (z ^ 3).im)) *
          ((∫ t in Ioo (-L) L, poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖) + e₂) := by
        rw [Real.exp_add]; ring
    _ ≤ Real.exp pen * hardyTheta C₁ Cerr CJ Z a *
          ((∫ t in Ioo (-L) L, poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖) + e₂) := by
        unfold hardyTheta
        have hexp : Real.exp (airyPotV a Δ E S (-z ^ 2) + (-(4 / 3) * (z ^ 3).im)) ≤
            Real.exp pen *
              Real.exp (Cerr * (a ^ (1 / 3 : ℝ) * (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) ^ 2 * Z +
                (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) * Z ^ (3 / 2 : ℝ) +
                a ^ (-(2 / 3 : ℝ)) * Z ^ (5 / 2 : ℝ))) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 hη
        have hQ : 0 ≤ (∫ t in Ioo (-L) L, poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖) + e₂ := by
          positivity
        have h1 : (1 + C₁ * a ^ (-(1 / 13 : ℝ))) *
              Real.exp (airyPotV a Δ E S (-z ^ 2) + (-(4 / 3) * (z ^ 3).im)) ≤
            Real.exp pen * ((1 + C₁ * a ^ (-(1 / 13 : ℝ))) *
              Real.exp (Cerr * (a ^ (1 / 3 : ℝ) * (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) ^ 2 * Z +
                (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) * Z ^ (3 / 2 : ℝ) +
                a ^ (-(2 / 3 : ℝ)) * Z ^ (5 / 2 : ℝ)))) := by
          calc (1 + C₁ * a ^ (-(1 / 13 : ℝ))) *
                Real.exp (airyPotV a Δ E S (-z ^ 2) + (-(4 / 3) * (z ^ 3).im))
              ≤ (1 + C₁ * a ^ (-(1 / 13 : ℝ))) * (Real.exp pen *
                  Real.exp (Cerr * (a ^ (1 / 3 : ℝ) * (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) ^ 2 * Z +
                    (CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ)) * Z ^ (3 / 2 : ℝ) +
                    a ^ (-(2 / 3 : ℝ)) * Z ^ (5 / 2 : ℝ)))) :=
                mul_le_mul_of_nonneg_left hexp hc0
            _ = _ := by ring
        exact mul_le_mul_of_nonneg_right h1 hQ

/-- **Weighted Hardy bound at finite `a`** (`spinnotes:L8`, `spinnotes:L8a`): same bound as
`hardy_finite` for any sub-weights `0 ≤ v j ≤ airyOmega C1 a j`. -/
theorem hardy_finite_weights (E_enc : SpinZEnclosures) {C1 : ℝ} (hC1 : 0 < C1) {y Z : ℝ} (hy : 0 < y)
    (hZ : 0 < Z) :
    ∃ a₀ C₁ C₂ Cerr CJ : ℝ, 100 ≤ a₀ ∧ 0 ≤ C₁ ∧ 0 < C₂ ∧ 0 < Cerr ∧ 0 < CJ ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ x : ℝ, x ^ 2 + y ^ 2 ≤ Z →
      ∀ {v : ℕ → ℝ}, (∀ j, 0 ≤ v j) → (∀ j, v j ≤ airyOmega C1 a j) →
        (∀ j ≤ 2 * airyJMax C1 a, IntegrableOn
          (fun t : ℝ => poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖)
          (Ioo (-√(airyLn a)) (√(airyLn a)))) ∧
        ‖airyQG (rowSum (2 * airyJMax C1 a + 1) v
            (fun j => airyFTilde a Φ N μ j 0)) ((x : ℂ) + (y : ℂ) * I)‖ ≤
          hardyTheta C₁ Cerr CJ Z a *
            ((∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), airyOmega C1 a j *
                ∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
                  poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖) +
              ((2 * airyJMax C1 a + 1 : ℕ) : ℝ) *
                (C₂ * a ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
                  (y / √(airyLn a)))) := by
  obtain ⟨a₁, C₁, C₂, Cerr, CJ, ha₁, hC₁, hC₂, hCerr, hCJ, hRow⟩ :=
    hardy_finite_row E_enc hC1 hy hZ
  obtain ⟨a₂, CJ₂, ha₂, hCJ₂, hJ2⟩ := airyJ2_div_two_a_le hC1 one_pos
  have hξ := xiStar_pos
  have hΔev : ∀ᶠ a : ℝ in atTop,
      CJ₂ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) ≤ xiStar ^ 2 / 2 := by
    have h := (tendsto_rpow_neg_mul_log_rpow (q := 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3)).const_mul CJ₂
    rw [mul_zero] at h
    filter_upwards [h.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < xiStar ^ 2 / 2))] with a ha
    simpa [mul_assoc] using ha
  obtain ⟨a₃, ha₃⟩ := eventually_atTop.1 (hΔev.and
    (eventually_rpow_neg_mul_le (by norm_num : (0 : ℝ) < 2 / 3) Z airyChartRho0 airyChartRho0_pos))
  refine ⟨max (max a₁ a₂) a₃, C₁, C₂, Cerr, CJ, ha₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    hC₁, hC₂, hCerr, hCJ, ?_⟩
  intro a ha N μ hN hN1 hμ hNμ Φ hΦ x hx v hv0 hvω
  have ha1 : a₁ ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha
  have ha2 : a₂ ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
  have ha3 : a₃ ≤ a := (le_max_right _ _).trans ha
  obtain ⟨hΔξ_m, hρ_m⟩ := ha₃ a ha3
  have ha0 : 0 < a := by linarith [ha₁, ha1]
  set z : ℂ := (x : ℂ) + (y : ℂ) * I with hz
  have hzim : 0 < z.im := by simpa [hz] using hy
  have hz2 : ‖z‖ ^ 2 ≤ Z := by rw [hz, norm_sq_add_mul_I]; exact hx
  set L : ℝ := √(airyLn a)
  set e₂ : ℝ := C₂ * a ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) * (y / L)
  have he₂0 : 0 ≤ e₂ := by
    have : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := integral_nonneg fun _ => abs_nonneg _
    positivity
  set Θ : ℝ := hardyTheta C₁ Cerr CJ Z a
  have hΘ0 : 0 ≤ Θ := by
    have := one_le_hardyTheta hC₁ hCerr.le hCJ.le hZ.le (by linarith [ha₁, ha1] : (1 : ℝ) ≤ a)
    linarith
  set Ij : ℕ → ℝ := fun j => ∫ t in Ioo (-L) L, poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖
  have hIj0 : ∀ j, 0 ≤ Ij j := fun j => setIntegral_nonneg measurableSet_Ioo fun t _ => by
    have : 0 ≤ poissonKernel x y t := by unfold poissonKernel; positivity
    positivity
  have hrow' : ∀ j ≤ 2 * airyJMax C1 a,
      IntegrableOn (fun t : ℝ => poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖) (Ioo (-L) L) ∧
      ‖z‖ * ‖airyFTilde a Φ N μ j 0 (-z ^ 2)‖ * ‖Complex.exp ((4 / 3 : ℂ) * I * z ^ 3)‖ ≤
        Θ * (Ij j + e₂) := by
    intro j hj
    obtain ⟨hint, hbd⟩ := hRow ha1 hN hN1 hμ hNμ hΦ x hx j hj
    refine ⟨hint, hbd.trans ?_⟩
    have hjJ : j ≤ airyJ2 C1 1 a := hj.trans (airyJMax_two_mul_le_airyJ2 C1 1 a)
    have hΔξ : (j : ℝ) / (2 * a) ≤ xiStar ^ 2 / 2 := (hJ2 ha2 hjJ).trans hΔξ_m
    have hbt : 0 < btOf kappaStar ((j : ℝ) / (2 * a)) :=
      btOf_pos_of_sub_pos (by unfold kappaStar; nlinarith [xiStar_pos])
    have hu : -z ^ 2 ∈ Complex.slitPlane := L8Limit.neg_sq_mem_slitPlane hzim
    have hρz : a ^ (-(2 / 3 : ℝ)) * ‖-z ^ 2‖ ≤ airyChartRho0 := by
      rw [norm_neg, norm_pow]; exact (mul_le_mul_of_nonneg_left hz2 (by positivity)).trans hρ_m
    have hζ : 0 ≤ (airyZeta a ((j : ℝ) / (2 * a)) (-z ^ 2)).re :=
      (zetaB_re_pos hbt (airyB_mem_slitStrip ha0 (by positivity) hΔξ hρz hu)).le
    have hexp1 : Real.exp (-40 * a * ((j : ℝ) / (2 * a)) ^ 2 *
        (airyZeta a ((j : ℝ) / (2 * a)) (-z ^ 2)).re) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      have : 0 ≤ 40 * a * ((j : ℝ) / (2 * a)) ^ 2 * (airyZeta a ((j : ℝ) / (2 * a)) (-z ^ 2)).re := by
        positivity
      linarith
    have hQ : 0 ≤ Θ * (Ij j + e₂) := mul_nonneg hΘ0 (add_nonneg (hIj0 j) he₂0)
    calc Real.exp (-40 * a * ((j : ℝ) / (2 * a)) ^ 2 * (airyZeta a ((j : ℝ) / (2 * a)) (-z ^ 2)).re) *
          Θ * (Ij j + e₂)
        = Real.exp (-40 * a * ((j : ℝ) / (2 * a)) ^ 2 * (airyZeta a ((j : ℝ) / (2 * a)) (-z ^ 2)).re) *
            (Θ * (Ij j + e₂)) := by ring
      _ ≤ 1 * (Θ * (Ij j + e₂)) := mul_le_mul_of_nonneg_right hexp1 hQ
      _ = Θ * (Ij j + e₂) := one_mul _
  refine ⟨fun j hj => (hrow' j hj).1, ?_⟩
  have hmain : ‖airyQG (rowSum (2 * airyJMax C1 a + 1) v (fun j => airyFTilde a Φ N μ j 0)) z‖ ≤
      ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), airyOmega C1 a j * (Θ * (Ij j + e₂)) := by
    unfold airyQG rowSum
    rw [norm_mul, norm_mul]
    calc ‖z‖ * ‖∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
            ((v j : ℝ) : ℂ) * airyFTilde a Φ N μ j 0 (-z ^ 2)‖ *
          ‖Complex.exp ((4 / 3 : ℂ) * I * z ^ 3)‖
        ≤ ‖z‖ * (∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
            v j * ‖airyFTilde a Φ N μ j 0 (-z ^ 2)‖) *
          ‖Complex.exp ((4 / 3 : ℂ) * I * z ^ 3)‖ := by
          gcongr
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv0 j)]
      _ = ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), v j *
            (‖z‖ * ‖airyFTilde a Φ N μ j 0 (-z ^ 2)‖ * ‖Complex.exp ((4 / 3 : ℂ) * I * z ^ 3)‖) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), airyOmega C1 a j * (Θ * (Ij j + e₂)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hle := (hrow' j (by simpa [Nat.lt_succ_iff] using hj)).2
          calc v j * (‖z‖ * ‖airyFTilde a Φ N μ j 0 (-z ^ 2)‖ * ‖Complex.exp ((4 / 3 : ℂ) * I * z ^ 3)‖)
              ≤ v j * (Θ * (Ij j + e₂)) := mul_le_mul_of_nonneg_left hle (hv0 j)
            _ ≤ airyOmega C1 a j * (Θ * (Ij j + e₂)) :=
                mul_le_mul_of_nonneg_right (hvω j) (mul_nonneg hΘ0 (add_nonneg (hIj0 j) he₂0))
  refine hmain.trans ?_
  have hsplit : ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), airyOmega C1 a j * (Θ * (Ij j + e₂)) =
      Θ * ((∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), airyOmega C1 a j * Ij j) +
        (∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), airyOmega C1 a j) * e₂) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  gcongr
  calc ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), airyOmega C1 a j
      ≤ ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => airyOmega_le_one _ _ _
    _ = ((2 * airyJMax C1 a + 1 : ℕ) : ℝ) := by simp

/-- **Hardy bound at finite `a`** (`spinnotes:L8`, "Hardy control"; `eq:L41` summed over the rows with
`e^{V_j}|E₁| ≤ e^{o(1)}`): for `y > 0` and `Z > 0` there are constants such that, for `a ≥ a₀`,
`6 ∣ N`, `1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a`, `Φ ∈ SpinTestClass a` and every `x` with `x² + y² ≤ Z`:
the Poisson-weighted near-slit integrals of the rows `j ≤ J_1 = 2 J_max` are integrable and
`‖airyQG (∑_j ω_j F̃_{n,j}) (x + i y)‖ ≤ Θ(a) (∑_j ω_j ∫ P_y(x-t) |t| ‖F̂_{n,j}(-t²)‖ dt +
(J_1 + 1) C₂ a^{-2} M[Φ] y / √L_n)`, where `Θ = hardyTheta → 1`. -/
theorem hardy_finite (E_enc : SpinZEnclosures) {C1 : ℝ} (hC1 : 0 < C1) {y Z : ℝ} (hy : 0 < y)
    (hZ : 0 < Z) :
    ∃ a₀ C₁ C₂ Cerr CJ : ℝ, 100 ≤ a₀ ∧ 0 ≤ C₁ ∧ 0 < C₂ ∧ 0 < Cerr ∧ 0 < CJ ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {N μ : ℕ}, 6 ∣ N → 1 ≤ N → 1 ≤ μ → (N + μ : ℝ) ≤ a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ x : ℝ, x ^ 2 + y ^ 2 ≤ Z →
        (∀ j ≤ 2 * airyJMax C1 a, IntegrableOn
          (fun t : ℝ => poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖)
          (Ioo (-√(airyLn a)) (√(airyLn a)))) ∧
        ‖airyQG (rowSum (2 * airyJMax C1 a + 1) (airyOmega C1 a)
            (fun j => airyFTilde a Φ N μ j 0)) ((x : ℂ) + (y : ℂ) * I)‖ ≤
          hardyTheta C₁ Cerr CJ Z a *
            ((∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), airyOmega C1 a j *
                ∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
                  poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖) +
              ((2 * airyJMax C1 a + 1 : ℕ) : ℝ) *
                (C₂ * a ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
                  (y / √(airyLn a)))) := by
  obtain ⟨a₀, C₁, C₂, Cerr, CJ, ha₀, hC₁, hC₂, hCerr, hCJ, hW⟩ :=
    hardy_finite_weights E_enc hC1 hy hZ
  exact ⟨a₀, C₁, C₂, Cerr, CJ, ha₀, hC₁, hC₂, hCerr, hCJ,
    fun {_a} ha {_N _μ} hN hN1 hμ hNμ {_Φ} hΦ x hx => hW ha hN hN1 hμ hNμ hΦ x hx
      (airyOmega_nonneg C1 _) (fun _ => le_rfl)⟩

/-! ### The near-slit densities `W_n` -/

/-- Integrability against the Poisson kernel of a function on a bounded interval gives integrability. -/
lemma integrableOn_of_poisson {x y L : ℝ} (hy : 0 < y) {g : ℝ → ℝ}
    (h : IntegrableOn (fun t => poissonKernel x y t * g t) (Ioo (-L) L)) :
    IntegrableOn g (Ioo (-L) L) := by
  have hc : ContinuousOn (fun t : ℝ => π * ((t - x) ^ 2 + y ^ 2) / y) (Icc (-L) L) := by
    fun_prop
  have h2 := h.mul_continuousOn_of_subset hc measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  refine h2.congr_fun (fun t _ => ?_) measurableSet_Ioo
  unfold poissonKernel
  have : π * ((t - x) ^ 2 + y ^ 2) ≠ 0 := by positivity
  field_simp

/-- The near-slit density `|t| ∑_j ω_j ‖F̂_{n,j}(-t²)‖` of `eq:L41` summed over the rows. -/
noncomputable def l8SlitDens (C1 a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ : ℕ) (t : ℝ) : ℝ :=
  |t| * ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
    airyOmega C1 a j * ‖airyFHatSlit a Φ N μ j 0 t‖

/-- The density `W_n(t) = |t| ∑_j ω_j ‖F̂_{n,j}(-t²)‖` on `|t| < √L_n`, extended by zero. -/
noncomputable def l8SlitW (C1 a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ : ℕ) : ℝ → ℝ :=
  (Ioo (-√(airyLn a)) (√(airyLn a))).indicator (l8SlitDens C1 a Φ N μ)

lemma l8SlitDens_eq_sum (C1 a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ : ℕ) (t : ℝ) :
    l8SlitDens C1 a Φ N μ t = ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
      airyOmega C1 a j * (|t| * ‖airyFHatSlit a Φ N μ j 0 t‖) := by
  unfold l8SlitDens
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma l8SlitDens_nonneg (C1 a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ : ℕ) (t : ℝ) :
    0 ≤ l8SlitDens C1 a Φ N μ t := by
  unfold l8SlitDens
  exact mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (airyOmega_nonneg _ _ _) (norm_nonneg _))

lemma l8SlitW_nonneg (C1 a : ℝ) (Φ : ℝ × ℝ → ℝ) (N μ : ℕ) (t : ℝ) : 0 ≤ l8SlitW C1 a Φ N μ t := by
  unfold l8SlitW
  by_cases ht : t ∈ Ioo (-√(airyLn a)) (√(airyLn a))
  · rw [Set.indicator_of_mem ht]; exact l8SlitDens_nonneg _ _ _ _ _ _
  · rw [Set.indicator_of_notMem ht]

/-- Mass of a weighted sum of integrable nonnegative densities restricted to a set. -/
lemma lintegral_indicator_sum {s : Set ℝ} (hs : MeasurableSet s) {J : ℕ} {w : ℕ → ℝ}
    {q : ℕ → ℝ → ℝ} (hw : ∀ j, 0 ≤ w j) (hq0 : ∀ j t, 0 ≤ q j t)
    (hqi : ∀ j ∈ Finset.range J, IntegrableOn (q j) s) :
    ∫⁻ t, ENNReal.ofReal (s.indicator (fun t => ∑ j ∈ Finset.range J, w j * q j t) t) =
      ENNReal.ofReal (∑ j ∈ Finset.range J, w j * ∫ t in s, q j t) := by
  have hpt : ∀ t, ENNReal.ofReal (s.indicator (fun t => ∑ j ∈ Finset.range J, w j * q j t) t) =
      s.indicator (fun t => ENNReal.ofReal (∑ j ∈ Finset.range J, w j * q j t)) t := by
    intro t
    by_cases ht : t ∈ s <;> simp [ht]
  simp_rw [hpt]
  rw [lintegral_indicator hs]
  have hint : IntegrableOn (fun t => ∑ j ∈ Finset.range J, w j * q j t) s :=
    integrable_finsetSum _ fun j hj => (hqi j hj).const_mul (w j)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hq0 j t))]
  congr 1
  rw [integral_finsetSum _ fun j hj => (hqi j hj).const_mul (w j)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

lemma l8SlitW_aemeasurable {C1 a : ℝ} {Φ : ℝ × ℝ → ℝ} {N μ : ℕ}
    (hQ : ∀ j ≤ 2 * airyJMax C1 a, IntegrableOn
      (fun t : ℝ => |t| * ‖airyFHatSlit a Φ N μ j 0 t‖) (Ioo (-√(airyLn a)) (√(airyLn a)))) :
    AEMeasurable (l8SlitW C1 a Φ N μ) volume := by
  unfold l8SlitW
  rw [aemeasurable_indicator_iff measurableSet_Ioo, funext (l8SlitDens_eq_sum C1 a Φ N μ)]
  refine Finset.aemeasurable_fun_sum (Finset.range (2 * airyJMax C1 a + 1))
    (f := fun j t => airyOmega C1 a j * (|t| * ‖airyFHatSlit a Φ N μ j 0 t‖))
    (μ := volume.restrict (Ioo (-√(airyLn a)) (√(airyLn a)))) fun j hj => ?_
  exact ((hQ j (by simpa [Nat.lt_succ_iff] using hj)).aemeasurable).const_mul _

/-- `∫ W_n = ∑_j ω_j B_{j,0}` (`airyBandMass_eq_slit_integral`). -/
lemma lintegral_l8SlitW {C1 a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} {N μ : ℕ}
    (hQ : ∀ j ≤ 2 * airyJMax C1 a, IntegrableOn
      (fun t : ℝ => |t| * ‖airyFHatSlit a Φ N μ j 0 t‖) (Ioo (-√(airyLn a)) (√(airyLn a)))) :
    ∫⁻ t, ENNReal.ofReal (l8SlitW C1 a Φ N μ t) =
      ENNReal.ofReal (∑ j ∈ Finset.range (2 * airyJMax C1 a + 1),
        airyOmega C1 a j * airyBandMass a Φ N μ j 0) := by
  unfold l8SlitW
  rw [funext (l8SlitDens_eq_sum C1 a Φ N μ)]
  rw [lintegral_indicator_sum measurableSet_Ioo (fun j => airyOmega_nonneg _ _ j)
    (fun j t => mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (fun j hj => hQ j (by simpa [Nat.lt_succ_iff] using hj))]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [airyBandMass_eq_slit_integral ha]

/-- The Poisson transform of `W_n`: `∫ P_y(x - t) W_n(t) dt = ∑_j ω_j ∫_{|t|<√L} P_y(x-t)|t|‖F̂_{n,j}‖`. -/
lemma lintegral_poisson_l8SlitW {C1 a : ℝ} {Φ : ℝ × ℝ → ℝ} {N μ : ℕ} {x y : ℝ} (hy : 0 < y)
    (hP : ∀ j ≤ 2 * airyJMax C1 a, IntegrableOn
      (fun t : ℝ => poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖)
      (Ioo (-√(airyLn a)) (√(airyLn a)))) :
    ∫⁻ t, ENNReal.ofReal (poissonKernel x y t) * ENNReal.ofReal (l8SlitW C1 a Φ N μ t) =
      ENNReal.ofReal (∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), airyOmega C1 a j *
        ∫ t in Ioo (-√(airyLn a)) (√(airyLn a)),
          poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖) := by
  have hPnn : ∀ t, 0 ≤ poissonKernel x y t := fun t => by unfold poissonKernel; positivity
  have hpt : ∀ t, ENNReal.ofReal (poissonKernel x y t) * ENNReal.ofReal (l8SlitW C1 a Φ N μ t) =
      ENNReal.ofReal ((Ioo (-√(airyLn a)) (√(airyLn a))).indicator
        (fun t => ∑ j ∈ Finset.range (2 * airyJMax C1 a + 1), airyOmega C1 a j *
          (poissonKernel x y t * |t| * ‖airyFHatSlit a Φ N μ j 0 t‖)) t) := by
    intro t
    rw [← ENNReal.ofReal_mul (hPnn t)]
    congr 1
    unfold l8SlitW
    by_cases ht : t ∈ Ioo (-√(airyLn a)) (√(airyLn a))
    · simp only [Set.indicator_of_mem ht, l8SlitDens_eq_sum]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp [Set.indicator_of_notMem ht]
  simp_rw [hpt]
  rw [lintegral_indicator_sum measurableSet_Ioo (fun j => airyOmega_nonneg _ _ j)
    (fun j t => by have := hPnn t; positivity)
    (fun j hj => hP j (by simpa [Nat.lt_succ_iff] using hj))]

/-! ### The row facts for the contradiction sequence -/

namespace L8Seq

variable {s : L8Seq} {Mb : ℝ}

/-- The near-slit density `W_n` of the sequence. -/
noncomputable def W (s : L8Seq) (n : ℕ) : ℝ → ℝ :=
  l8SlitW s.C1 (s.a n) (s.Φ n) (s.N n) (s.μ n)

/-- The number of rows is eventually at most `a`: `2 J_max + 1 ≤ a`. -/
lemma eventually_J_le (hC1 : 0 < s.C1) :
    ∀ᶠ a : ℝ in atTop, ((2 * airyJMax s.C1 a + 1 : ℕ) : ℝ) ≤ a := by
  filter_upwards [eventually_delta_le hC1 one_pos (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_ge_atTop (2 : ℝ)] with a h4 ha2
  have h := h4 (2 * airyJMax s.C1 a) (airyJMax_two_mul_le_airyJ2 s.C1 1 a)
  have ha0 : 0 < a := by linarith
  rw [div_le_iff₀ (by positivity)] at h
  push_cast
  push_cast at h
  linarith

/-- **Hardy bound for arbitrary sub-weights `0 ≤ v n j ≤ s.ω n j`** (`spinnotes:L8`,
`spinnotes:L8a`): every sub-weight sum `rowSum (s.J n) (v n) (s.F n)` satisfies the same Hardy
control with the same near-slit densities `W` as `L8Seq.rowFacts`. -/
theorem rowFacts_subweight_hardy (E_enc : SpinZEnclosures) (hs : s.Admissible Mb) :
    ∃ W : ℕ → ℝ → ℝ, (∀ᶠ n in atTop, W n = s.W n) ∧
      (∀ n, AEMeasurable (W n) volume) ∧ (∀ n t, 0 ≤ W n t) ∧
      (∃ CW : ℝ, ∀ n, ∫⁻ t, ENNReal.ofReal (W n t) ≤ ENNReal.ofReal CW) ∧
      (∀ (v : ℕ → ℕ → ℝ), (∀ n j, 0 ≤ v n j) → (∀ n j, v n j ≤ s.ω n j) →
        ∀ y : ℝ, 0 < y → ∀ X : ℝ, 0 < X → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Icc (-X) X,
          ENNReal.ofReal ‖airyQG (rowSum (s.J n) (v n) (s.F n)) ((x : ℂ) + (y : ℂ) * I)‖ ≤
            ENNReal.ofReal (1 + ε) *
              (∫⁻ t, ENNReal.ofReal (poissonKernel x y t) * ENNReal.ofReal (W n t)) +
              ENNReal.ofReal ε) := by
  obtain ⟨Cs, C, c5, Cb, hCs, hC, hc5, hCb, hpk⟩ := package E_enc hs
  obtain ⟨a₀', C₁', C₂', Cerr', CJ', ha₀', -, -, -, -, hH1⟩ :=
    hardy_finite E_enc hs.hC1 (y := 1) (Z := 1) one_pos one_pos
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hs.eventually_good a₀').and (hpk 1 le_rfl))
  set M' : ℝ := max Mb 0 with hM'
  have hQ : ∀ n, n₀ ≤ n → ∀ j ≤ 2 * airyJMax s.C1 (s.a n), IntegrableOn
      (fun t : ℝ => |t| * ‖airyFHatSlit (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0 t‖)
      (Ioo (-√(airyLn (s.a n))) (√(airyLn (s.a n)))) := by
    intro n hn j hj
    obtain ⟨⟨ha, hΦ, ⟨hN6, hN1, hμ1, hNμ⟩, hM⟩, -⟩ := hn₀ n hn
    obtain ⟨hint, -⟩ := hH1 ha hN6 hN1 hμ1 hNμ hΦ 0 (by norm_num)
    exact integrableOn_of_poisson (x := 0) (y := 1) one_pos (by
      simpa [mul_assoc] using hint j hj)
  refine ⟨fun n => if n₀ ≤ n then s.W n else 0,
    eventually_atTop.2 ⟨n₀, fun n hn => by simp [hn]⟩, ?_, ?_, ?_, ?_⟩
  · intro n
    by_cases hn : n₀ ≤ n
    · simp only [hn, ite_true]; exact l8SlitW_aemeasurable (hQ n hn)
    · simp only [hn, ite_false]; exact aemeasurable_const
  · intro n t
    by_cases hn : n₀ ≤ n
    · simp only [hn, ite_true]; exact l8SlitW_nonneg _ _ _ _ _ _
    · simp [hn]
  · refine ⟨Cb * M', fun n => ?_⟩
    by_cases hn : n₀ ≤ n
    · simp only [hn, ite_true]
      obtain ⟨⟨ha, hΦ, hsh, hM⟩, hp⟩ := hn₀ n hn
      obtain ⟨-, -, -, -, hband, -⟩ := hp
      have ha0 : 0 < s.a n := by linarith [ha₀', ha]
      show ∫⁻ t, ENNReal.ofReal (l8SlitW s.C1 (s.a n) (s.Φ n) (s.N n) (s.μ n) t) ≤ _
      rw [lintegral_l8SlitW ha0 (hQ n hn)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∑ j ∈ Finset.range (2 * airyJMax s.C1 (s.a n) + 1),
            airyOmega s.C1 (s.a n) j * airyBandMass (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0
          ≤ ∑ j ∈ Finset.range (2 * airyJMax s.C1 (s.a n) + 1),
              airyBandMass (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0 :=
            Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (airyBandMass_nonneg _ _ _ _ _ _)
              (airyOmega_le_one _ _ _)
        _ ≤ Cb * s.mass n := hband
        _ ≤ Cb * M' := by gcongr; exact hM.trans (le_max_left _ _)
    · simp [hn]
  · intro v hv0 hvω y hy X hX ε hε
    obtain ⟨a₀, C₁, C₂, Cerr, CJ, ha₀, hC₁, hC₂, hCerr, hCJ, hHF⟩ :=
      hardy_finite_weights E_enc hs.hC1 hy (Z := X ^ 2 + y ^ 2) (by positivity)
    set ε' : ℝ := min ε 1 with hε'
    have hε'0 : 0 < ε' := lt_min hε one_pos
    have hΘ : ∀ᶠ a : ℝ in atTop, hardyTheta C₁ Cerr CJ (X ^ 2 + y ^ 2) a ≤ 1 + ε' :=
      (tendsto_hardyTheta C₁ Cerr CJ (X ^ 2 + y ^ 2)).eventually (Iic_mem_nhds (by linarith))
    have hsm : ∀ᶠ a : ℝ in atTop, 2 * C₂ * M' * y / a ≤ ε' / 2 := by
      filter_upwards [eventually_ge_atTop (2 * C₂ * M' * y / (ε' / 2)), eventually_gt_atTop 0] with a ha ha0
      rw [div_le_iff₀ ha0]
      rw [div_le_iff₀ (by positivity)] at ha
      linarith
    filter_upwards [eventually_ge_atTop n₀, hs.eventually_good (max a₀ 2),
      hs.tendsto_a.eventually hΘ, hs.tendsto_a.eventually hsm,
      hs.tendsto_a.eventually (eventually_J_le hs.hC1)] with n hn hg hΘn hsmn hJn x hx
    obtain ⟨ha, hΦ, ⟨hN6, hN1, hμ1, hNμ⟩, hM⟩ := hg
    have ha₀n : a₀ ≤ s.a n := (le_max_left _ _).trans ha
    have ha2 : 2 ≤ s.a n := (le_max_right _ _).trans ha
    have ha0 : 0 < s.a n := by linarith
    have hx2 : x ^ 2 + y ^ 2 ≤ X ^ 2 + y ^ 2 := by
      have : x ^ 2 ≤ X ^ 2 := by nlinarith [hx.1, hx.2]
      linarith
    obtain ⟨hP, hbd⟩ := hHF ha₀n hN6 hN1 hμ1 hNμ hΦ x hx2 (hv0 n) (hvω n)
    simp only [hn, ite_true]
    show ENNReal.ofReal ‖airyQG (rowSum (2 * airyJMax s.C1 (s.a n) + 1) (v n)
        (fun j => airyFTilde (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0)) ((x : ℂ) + (y : ℂ) * I)‖ ≤
      ENNReal.ofReal (1 + ε) *
        (∫⁻ t, ENNReal.ofReal (poissonKernel x y t) *
          ENNReal.ofReal (l8SlitW s.C1 (s.a n) (s.Φ n) (s.N n) (s.μ n) t)) + ENNReal.ofReal ε
    rw [lintegral_poisson_l8SlitW hy hP]
    set S : ℝ := ∑ j ∈ Finset.range (2 * airyJMax s.C1 (s.a n) + 1), airyOmega s.C1 (s.a n) j *
      ∫ t in Ioo (-√(airyLn (s.a n))) (√(airyLn (s.a n))),
        poissonKernel x y t * |t| * ‖airyFHatSlit (s.a n) (s.Φ n) (s.N n) (s.μ n) j 0 t‖ with hS
    have hS0 : 0 ≤ S := by
      refine Finset.sum_nonneg fun j _ => mul_nonneg (airyOmega_nonneg _ _ _)
        (setIntegral_nonneg measurableSet_Ioo fun t _ => ?_)
      have : 0 ≤ poissonKernel x y t := by unfold poissonKernel; positivity
      positivity
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) hε.le]
    refine ENNReal.ofReal_le_ofReal (hbd.trans ?_)
    set Θ := hardyTheta C₁ Cerr CJ (X ^ 2 + y ^ 2) (s.a n) with hΘdef
    have hΘ1 : 1 ≤ Θ := one_le_hardyTheta hC₁ hCerr.le hCJ.le (by positivity) (by linarith)
    have hΘε : Θ ≤ 1 + ε := hΘn.trans (by linarith [min_le_left ε 1])
    have hΘ2 : Θ ≤ 2 := hΘn.trans (by linarith [min_le_right ε 1])
    set T : ℝ := ((2 * airyJMax s.C1 (s.a n) + 1 : ℕ) : ℝ) *
      (C₂ * s.a n ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n))) *
        (y / √(airyLn (s.a n)))) with hT
    have hT0 : 0 ≤ T := by
      have : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n)) := integral_nonneg fun _ => abs_nonneg _
      positivity
    have hTε : T ≤ ε' / 2 := by
      have hL1 : 1 ≤ √(airyLn (s.a n)) := by
        rw [Real.one_le_sqrt]
        exact Real.one_le_rpow (by linarith) (by norm_num)
      have hy1 : y / √(airyLn (s.a n)) ≤ y := div_le_self hy.le hL1
      have hMn : (∫ p : ℝ × ℝ, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n))) ≤ M' := hM.trans (le_max_left _ _)
      have hm0 : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n)) :=
        integral_nonneg fun _ => abs_nonneg _
      have hapow : s.a n ^ (-(2 : ℝ)) = ((s.a n) ^ 2)⁻¹ := by
        rw [Real.rpow_neg ha0.le, Real.rpow_two]
      calc T ≤ s.a n * (C₂ * s.a n ^ (-(2 : ℝ)) * M' * y) := by
            rw [hT]
            have hfac : 0 ≤ C₂ * s.a n ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n))) *
                (y / √(airyLn (s.a n))) := by positivity
            calc _ ≤ s.a n * (C₂ * s.a n ^ (-(2 : ℝ)) * (∫ p : ℝ × ℝ, |spinEvalT (s.Φ n) p| ∂(muPlus (s.a n))) *
                    (y / √(airyLn (s.a n)))) := mul_le_mul_of_nonneg_right hJn hfac
              _ ≤ _ := by gcongr
        _ = C₂ * M' * y / s.a n := by rw [hapow]; field_simp
        _ ≤ 2 * C₂ * M' * y / s.a n := by
            have : 0 ≤ C₂ * M' * y := by
              have : 0 ≤ M' := le_max_right _ _
              positivity
            exact div_le_div_of_nonneg_right (by linarith) ha0.le
        _ ≤ ε' / 2 := hsmn
    calc Θ * (S + T) = Θ * S + Θ * T := by ring
      _ ≤ (1 + ε) * S + 2 * (ε' / 2) := by gcongr
      _ ≤ (1 + ε) * S + ε := by
          have : ε' ≤ ε := min_le_left _ _
          nlinarith

/-- **The row facts of Theorem L.8 for the concrete Airy rows** (`spinnotes:L8`): for an admissible
sequence (`a_n → ∞`, `Φ_n` in the test class, admissible shifts, `M[Φ_n] ≤ M_b`; all eventually) the
rows `H̃_j`, `F̃_{n,j}` (`j ≤ J_1 = 2 J_max`), the weights `ω_j` of `spinnotes:L7`(5) and the near-slit
densities `W_n(t) = |t| ∑_j ω_j ‖F̂_{n,j}(-t²)‖` satisfy all the fields of `L8RowFacts`:
holomorphy and real symmetry on fixed discs, the local `ℓ¹` bound, the `L¹(ℝ)` bound, the raw
average `Ψ_n - 𝓗_n → 0` on the slit plane, the bounded `W_n`-mass and the Hardy control
`‖z Ψ_n(-z²) E₁(z)‖ ≤ (1 + ε) P_y * W_n + ε` (`eq:L41`). `W` is the paper's `W_n` for large `n`
(and `0` before, so that the `∀ n` fields hold); it is only a tool of the Hardy step. -/
theorem rowFacts (E_enc : SpinZEnclosures) (hs : s.Admissible Mb) :
    ∃ W : ℕ → ℝ → ℝ, (∀ᶠ n in atTop, W n = s.W n) ∧ L8RowFacts s.J s.H s.F s.ω W := by
  obtain ⟨W, hWev, hWm, hW0, hWmass, hWhardy⟩ := rowFacts_subweight_hardy E_enc hs
  exact ⟨W, hWev, ⟨fun n j => s.ω_nonneg n j, fun n j => s.ω_le_one n j, fun R _ => hol hs R,
    fun R _ => conj_symm hs R, fun R _ => bdd E_enc hs R, l1 E_enc hs,
    fun R _ ε hε => raw E_enc hs R hε, hWm, hW0, hWmass,
    hWhardy s.ω (fun n j => s.ω_nonneg n j) (fun _ _ => le_rfl)⟩⟩

end L8Seq

/-- The shifts `N = 6K`, `μ = 3K`, `K = ⌈10 log a⌉` of `spinnotes:L5` are admissible for large `a`:
`1 ≤ N`, `1 ≤ μ`, `N + μ ≤ a` (and `6 ∣ N` always). -/
lemma eventually_nuTilde_shifts :
    ∀ᶠ a : ℝ in atTop, 1 ≤ 6 * nuTildeK a ∧ 1 ≤ 3 * nuTildeK a ∧
      (((6 * nuTildeK a : ℕ) : ℝ) + ((3 * nuTildeK a : ℕ) : ℝ)) ≤ a := by
  have hlog : ∀ᶠ a : ℝ in atTop, Real.log a ≤ (1 / 180 : ℝ) * a := by
    have := (isLittleO_log_id_atTop).bound (by norm_num : (0 : ℝ) < 1 / 180)
    filter_upwards [this, eventually_gt_atTop 1] with a h ha
    simpa [Real.norm_eq_abs, abs_of_pos (Real.log_pos ha), abs_of_pos (by linarith : 0 < a)] using h
  filter_upwards [hlog, eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (18 : ℝ)] with a h1 h2 h3
  have hl1 : 1 ≤ Real.log a := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) h2
  have hK1 : 1 ≤ nuTildeK a := by
    unfold nuTildeK
    exact Nat.one_le_iff_ne_zero.2 (by
      have : 0 < ⌈10 * Real.log a⌉₊ := Nat.ceil_pos.2 (by linarith)
      omega)
  have hKle : (nuTildeK a : ℝ) ≤ 10 * Real.log a + 1 := by
    unfold nuTildeK
    exact (Nat.ceil_lt_add_one (by linarith)).le
  refine ⟨by omega, by omega, ?_⟩
  push_cast
  nlinarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.L8Seq.rowFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms L8Seq.rowFacts

/-- A `L8Limit` is the row facts together with the three feasible-band facts. -/
theorem L8Limit.ofRows {J : ℕ → ℕ} {H F : ℕ → ℕ → ℂ → ℂ} {ω : ℕ → ℕ → ℝ} {u₁ : ℝ}
    {W : ℕ → ℝ → ℝ} (h : L8RowFacts J H F ω W)
    (neg : ∀ R : ℝ, -R < u₁ → Tendsto (fun n => ∑ j ∈ Finset.range (J n),
      ω n j * ∫ x in (-R)..u₁, max (-(H n j (x : ℂ)).re) 0) atTop (𝓝 0))
    (signed : ∃ C c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R → ∀ ε > 0, ∀ᶠ n in atTop,
      ∫ x in (-R)..R, (rowSum (J n) (ω n) (H n) (x : ℂ)).re ≤ C * Real.exp (-c * R ^ (3 / 2 : ℝ)) + ε)
    (nontriv : ∃ R₁ : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ᶠ n in atTop,
      1 / 16 ≤ ∑ j ∈ Finset.range (J n), ω n j * ∫ x in (-R)..R, ‖H n j (x : ℂ)‖) :
    L8Limit J H F ω u₁ W :=
  { h with neg := neg, signed := signed, nontriv := nontriv }

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.airyPotV_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyPotV_cancel

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.hardy_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hardy_finite

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.L8Limit.ofRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms L8Limit.ofRows

end FormalResearch.ModularBootstrap.Spin.SpinZ
