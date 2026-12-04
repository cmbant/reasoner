module

public import Mathlib
public import FormalResearch.ModularBootstrap.PoissonJensen.HalfPlaneJensen
public import FormalResearch.ModularBootstrap.Spin.SpinZChartDescent
public import FormalResearch.ModularBootstrap.Spin.SpinZRhpPoisson
public import FormalResearch.ModularBootstrap.Spin.Defs

/-!
# SPIN-Z Part L (L2, part i): bounded slit-strip and translated-slit Poisson--Jensen

Paper III, `spinning_integer_liouville.tex`, Lemma `spinnotes:L3`(1) (translated-slit Poisson--Jensen
step entering `eq:L20`--`eq:L21`).

For a bounded holomorphic function `H` on the strip `{|Im b| < 1/2}` that is continuous on the
closed strip `{|Im b| ≤ 1/2}` and real-symmetric (`H(conj b) = conj (H b)`), we form the even
real-symmetric product `G(z) = H(b' + z) * H(b' - z)` on the slit strip `slitStrip δ` (`δ > 0`),
descend `G = Ghat ∘ zetaB (aOfBt δ)` to the right half-plane via `exists_descent`
(`SpinZChartDescent`), and apply `halfPlane_poissonJensen` (`PoissonJensen.HalfPlaneJensen`)
after rotating to the upper half-plane.

Proved:
* `slitMass`: `m(δ) = 1 - (2 / π) arctan(sinh(π δ))` and `setIntegral_poissonKernel_Ioo_zero_one`,
  showing `∫ v in Ioo 0 1, poissonKernel 0 (sinh (π δ)) v = slitMass δ / 2`.
* `psiB_slit_tendsto` and `psiB_edge_tendsto`: boundary limits of the inverse chart `psiB A`
  along `{Re ζ > 0}` at `-i v` (`0 < v < 1`) and `-i σ` (`1 < σ`).
* `slitStrip_poissonJensen_zero`: bounded slit-strip Poisson--Jensen inequality at `b = 0` for
  any even real-symmetric `G` bounded by `M > 0` on `{|Im b| ≤ 1/2}`.
* `translatedSlit_poissonJensen`: symmetrized translated-slit Poisson--Jensen inequality at `b' ∈ ℝ`
  for `H`, together with the a.e. nonvanishing of `H(b' ± slitX (aOfBt δ) v)` on `(0, 1)`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory MeromorphicOn
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen

/-! ### Section 1: Slit harmonic-measure mass `m(δ)` -/

/-- Total slit harmonic-measure mass `m(δ) = 1 - (2 / π) arctan(sinh(π δ))` on `Ω(b'; δ)`
(`spinnotes:L3`(1), `eq:L20`--`eq:L21`). -/
noncomputable def slitMass (δ : ℝ) : ℝ :=
  1 - 2 / π * Real.arctan (Real.sinh (π * δ))

lemma slitMass_pos {δ : ℝ} (_hδ : 0 < δ) : 0 < slitMass δ := by
  unfold slitMass
  have hlt : Real.arctan (Real.sinh (π * δ)) < π / 2 := Real.arctan_lt_pi_div_two _
  have hpi : 0 < π := Real.pi_pos
  have hmul : 2 / π * Real.arctan (Real.sinh (π * δ)) < 2 / π * (π / 2) :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  have heq : 2 / π * (π / 2) = 1 := by field_simp
  linarith

lemma slitMass_lt_one {δ : ℝ} (hδ : 0 < δ) : slitMass δ < 1 := by
  unfold slitMass
  have hs : 0 < Real.sinh (π * δ) := Real.sinh_pos_iff.mpr (by positivity)
  have ha : 0 < Real.arctan (Real.sinh (π * δ)) := by
    simpa [Real.arctan_zero] using Real.arctan_strictMono hs
  have hpi : 0 < π := Real.pi_pos
  have : 0 < 2 / π * Real.arctan (Real.sinh (π * δ)) := by positivity
  linarith

/-- Exact Poisson integral on `(0, 1)`:
`∫ v in Ioo 0 1, poissonKernel 0 (sinh (π δ)) v = slitMass δ / 2`. -/
theorem setIntegral_poissonKernel_Ioo_zero_one {δ : ℝ} (hδ : 0 < δ) :
    ∫ v in Ioo (0 : ℝ) 1, poissonKernel 0 (Real.sinh (π * δ)) v = slitMass δ / 2 := by
  set ξ : ℝ := Real.sinh (π * δ) with hξ_def
  have hξ : 0 < ξ := Real.sinh_pos_iff.mpr (by positivity)
  have hpi : 0 < π := Real.pi_pos
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun v => (1 / π) * Real.arctan (v / ξ)
  have hderiv : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt F (poissonKernel 0 ξ v) v := by
    intro v _
    have h1 : HasDerivAt (fun t : ℝ => t / ξ) (1 / ξ) v := (hasDerivAt_id v).div_const ξ
    have h2 : HasDerivAt (fun t : ℝ => Real.arctan (t / ξ))
        ((1 / (1 + (v / ξ) ^ 2)) * (1 / ξ)) v :=
      HasDerivAt.comp (h₂ := Real.arctan) (h := fun t : ℝ => t / ξ) v
        (Real.hasDerivAt_arctan (v / ξ)) h1
    have h3 : HasDerivAt F ((1 / π) * ((1 / (1 + (v / ξ) ^ 2)) * (1 / ξ))) v :=
      h2.const_mul (1 / π)
    refine h3.congr_deriv ?_
    unfold poissonKernel
    have hden : 0 < v ^ 2 + ξ ^ 2 := by positivity
    field_simp [hξ.ne', hpi.ne', hden.ne']
    ring
  have hint : IntervalIntegrable (poissonKernel 0 ξ) volume 0 1 :=
    (continuous_poissonKernel 0 hξ).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, zero_div, Real.arctan_zero, mul_zero, sub_zero]
  rw [show (1 : ℝ) / ξ = ξ⁻¹ from one_div ξ, Real.arctan_inv_of_pos hξ]
  unfold slitMass
  rw [← hξ_def]
  field_simp [hpi.ne']

/-! ### Section 2: Boundary limits of `psiB A` on the imaginary axis -/

/-- Upper-edge image point of `-i σ` (`σ > 1`) under `psiB A`, lying on `Im b = 1/2`. -/
noncomputable def edgePt (A σ : ℝ) : ℂ :=
  ((Real.log ((√(1 + A) + √(A + σ ^ 2)) / √(σ ^ 2 - 1)) / π : ℝ) : ℂ) + Complex.I / 2

lemma edgePt_im (A σ : ℝ) : (edgePt A σ).im = 1 / 2 := by
  simp [edgePt]

/-- Slit boundary limit of `psiB A`: as `ζ → -i v` (`0 < v < 1`) with `Re ζ > 0`,
`psiB A ζ → slitX A v`. -/
theorem psiB_slit_tendsto {A : ℝ} (hA : 0 < A) {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    Tendsto (psiB A) (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (v : ℂ)))
      (𝓝 ((slitX A v : ℝ) : ℂ)) := by
  set ζ₀ : ℂ := -Complex.I * (v : ℂ) with hζ₀
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have hAv : 0 < A + v ^ 2 := by positivity
  have h1A : 0 < 1 + A := by linarith
  have hsq : ζ₀ ^ 2 = -((v ^ 2 : ℝ) : ℂ) := by
    rw [hζ₀]; push_cast; ring_nf; simp [Complex.I_sq]
  have hN0 : (A : ℂ) - ζ₀ ^ 2 = ((A + v ^ 2 : ℝ) : ℂ) := by
    rw [hsq]; push_cast; ring
  have hD0 : 1 + ζ₀ ^ 2 = ((1 - v ^ 2 : ℝ) : ℂ) := by
    rw [hsq]; push_cast; ring
  have hN_slit : (A : ℂ) - ζ₀ ^ 2 ∈ Complex.slitPlane := by
    rw [hN0]; exact Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.ofReal_re]; exact hAv))
  have hD_slit : 1 + ζ₀ ^ 2 ∈ Complex.slitPlane := by
    rw [hD0]; exact Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.ofReal_re]; exact h1v))
  have hN_cont : ContinuousAt (psiN A) ζ₀ :=
    ContinuousAt.comp (g := csqrt) (f := fun ζ : ℂ => (A : ℂ) - ζ ^ 2)
      (continuousAt_cpow_const hN_slit) (by fun_prop)
  have hD_cont : ContinuousAt psiD ζ₀ :=
    ContinuousAt.comp (g := csqrt) (f := fun ζ : ℂ => (1 : ℂ) + ζ ^ 2)
      (continuousAt_cpow_const hD_slit) (by fun_prop)
  have hN_val : psiN A ζ₀ = ((√(A + v ^ 2) : ℝ) : ℂ) := by
    unfold psiN; rw [hN0, csqrt_ofReal hAv.le]
  have hD_val : psiD ζ₀ = ((√(1 - v ^ 2) : ℝ) : ℂ) := by
    unfold psiD; rw [hD0, csqrt_ofReal h1v.le]
  have hD_ne : psiD ζ₀ ≠ 0 := by
    rw [hD_val]; exact_mod_cast (Real.sqrt_pos.mpr h1v).ne'
  set R : ℝ := (√(1 + A) + √(A + v ^ 2)) / √(1 - v ^ 2) with hR_def
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hQ_cont : ContinuousAt (fun ζ : ℂ => (psiK A + psiN A ζ) / psiD ζ) ζ₀ :=
    (continuousAt_const.add hN_cont).div hD_cont hD_ne
  have hQ_val : (psiK A + psiN A ζ₀) / psiD ζ₀ = (R : ℂ) := by
    rw [hN_val, hD_val]; unfold psiK; rw [hR_def]; push_cast; ring
  have hQ_slit : (psiK A + psiN A ζ₀) / psiD ζ₀ ∈ Complex.slitPlane := by
    rw [hQ_val]; exact Or.inl (by simpa using hR_pos)
  have hpsi_cont : ContinuousAt (psiB A) ζ₀ := by
    unfold psiB
    exact (ContinuousAt.comp (g := Complex.log) (f := fun ζ : ℂ => (psiK A + psiN A ζ) / psiD ζ)
      (Complex.differentiableAt_log hQ_slit).continuousAt hQ_cont).div_const _
  have hR_eq : Real.log R / π = slitX A v := by
    unfold slitX Real.arsinh
    congr 1
    congr 1
    have h1 : √((A + v ^ 2) / (1 - v ^ 2)) = √(A + v ^ 2) / √(1 - v ^ 2) :=
      Real.sqrt_div hAv.le _
    have h2 : 1 + √((A + v ^ 2) / (1 - v ^ 2)) ^ 2 = (1 + A) / (1 - v ^ 2) := by
      rw [Real.sq_sqrt (by positivity)]; field_simp; ring
    have h3 : √(1 + √((A + v ^ 2) / (1 - v ^ 2)) ^ 2) = √(1 + A) / √(1 - v ^ 2) := by
      rw [h2, Real.sqrt_div h1A.le _]
    rw [h3, h1, hR_def]
    ring
  have hpsi_val : psiB A ζ₀ = ((slitX A v : ℝ) : ℂ) := by
    unfold psiB
    rw [hQ_val, ← Complex.ofReal_log hR_pos.le, ← Complex.ofReal_div, hR_eq]
  rw [← hpsi_val]
  exact hpsi_cont.tendsto.mono_left nhdsWithin_le_nhds

/-- Strip-edge boundary limit of `psiB A`: as `ζ → -i σ` (`1 < σ`) with `Re ζ > 0`,
`psiB A ζ → edgePt A σ` (which has `Im = 1/2`). -/
theorem psiB_edge_tendsto {A : ℝ} (hA : 0 < A) {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (psiB A) (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (σ : ℂ)))
      (𝓝 (edgePt A σ)) := by
  set ζ₀ : ℂ := -Complex.I * (σ : ℂ) with hζ₀
  have hσ0 : 0 < σ := by linarith
  have hσ2 : 0 < σ ^ 2 - 1 := by nlinarith
  have hAσ : 0 < A + σ ^ 2 := by positivity
  have h1A : 0 < 1 + A := by linarith
  have hsq : ζ₀ ^ 2 = -((σ ^ 2 : ℝ) : ℂ) := by
    rw [hζ₀]; push_cast; ring_nf; simp [Complex.I_sq]
  have hN0 : (A : ℂ) - ζ₀ ^ 2 = ((A + σ ^ 2 : ℝ) : ℂ) := by
    rw [hsq]; push_cast; ring
  have hM0 : -((1 : ℂ) + ζ₀ ^ 2) = ((σ ^ 2 - 1 : ℝ) : ℂ) := by
    rw [hsq]; push_cast; ring
  have hN_slit : (A : ℂ) - ζ₀ ^ 2 ∈ Complex.slitPlane := by
    rw [hN0]; exact Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.ofReal_re]; exact hAσ))
  have hM_slit : -((1 : ℂ) + ζ₀ ^ 2) ∈ Complex.slitPlane := by
    rw [hM0]; exact Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.ofReal_re]; exact hσ2))
  let D' : ℂ → ℂ := fun ζ => -Complex.I * csqrt (-((1 : ℂ) + ζ ^ 2))
  have hN_cont : ContinuousAt (psiN A) ζ₀ :=
    ContinuousAt.comp (g := csqrt) (f := fun ζ : ℂ => (A : ℂ) - ζ ^ 2)
      (continuousAt_cpow_const hN_slit) (by fun_prop)
  have hD'_cont : ContinuousAt D' ζ₀ :=
    continuousAt_const.mul (ContinuousAt.comp (g := csqrt) (f := fun ζ : ℂ => -((1 : ℂ) + ζ ^ 2))
      (continuousAt_cpow_const hM_slit) (by fun_prop))
  have hN_val : psiN A ζ₀ = ((√(A + σ ^ 2) : ℝ) : ℂ) := by
    unfold psiN; rw [hN0, csqrt_ofReal hAσ.le]
  have hD'_val : D' ζ₀ = -Complex.I * ((√(σ ^ 2 - 1) : ℝ) : ℂ) := by
    simp only [D', hM0, csqrt_ofReal hσ2.le]
  have hD'_ne : D' ζ₀ ≠ 0 := by
    rw [hD'_val]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (by exact_mod_cast (Real.sqrt_pos.mpr hσ2).ne')
  set R : ℝ := (√(1 + A) + √(A + σ ^ 2)) / √(σ ^ 2 - 1) with hR_def
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hQ_cont : ContinuousAt (fun ζ : ℂ => (psiK A + psiN A ζ) / D' ζ) ζ₀ :=
    (continuousAt_const.add hN_cont).div hD'_cont hD'_ne
  have hQ_val : (psiK A + psiN A ζ₀) / D' ζ₀ = (R : ℂ) * Complex.I := by
    rw [hN_val, hD'_val]
    unfold psiK
    rw [hR_def]
    have hsq_ne : ((√(σ ^ 2 - 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hσ2).ne'
    push_cast
    field_simp [hsq_ne, Complex.I_ne_zero]
    simp [Complex.I_sq]
  have hQ_slit : (psiK A + psiN A ζ₀) / D' ζ₀ ∈ Complex.slitPlane := by
    rw [hQ_val]
    exact Or.inr (by simp [hR_pos.ne'])
  let ψ' : ℂ → ℂ := fun ζ => Complex.log ((psiK A + psiN A ζ) / D' ζ) / π
  have hψ'_cont : ContinuousAt ψ' ζ₀ :=
    (ContinuousAt.comp (g := Complex.log) (f := fun ζ : ℂ => (psiK A + psiN A ζ) / D' ζ)
      (Complex.differentiableAt_log hQ_slit).continuousAt hQ_cont).div_const _
  have hlog_val : Complex.log ((R : ℂ) * Complex.I) =
      (Real.log R : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re, abs_of_pos hR_pos]
    · simp [Complex.log_im, Complex.arg_real_mul Complex.I hR_pos, Complex.arg_I]
  have hψ'_val : ψ' ζ₀ = edgePt A σ := by
    simp only [ψ', hQ_val, hlog_val, edgePt]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [← hR_def]
    push_cast
    field_simp [hpi]
  have hev : ∀ᶠ ζ : ℂ in 𝓝[{ζ : ℂ | 0 < ζ.re}] ζ₀, psiB A ζ = ψ' ζ := by
    have him_neg : ∀ᶠ ζ : ℂ in 𝓝 ζ₀, ζ.im < 0 := by
      have hopen : IsOpen {ζ : ℂ | ζ.im < 0} := isOpen_lt Complex.continuous_im continuous_const
      exact hopen.mem_nhds (by simp [hζ₀, hσ0])
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds him_neg] with ζ hre him
    have hre' : 0 < ζ.re := hre
    have him' : ζ.im < 0 := him
    have h1im : ((1 : ℂ) + ζ ^ 2).im < 0 := by
      simp only [Complex.add_im, Complex.one_im, zero_add, sq_im]
      nlinarith
    simp only [psiB, ψ', psiD, D', csqrt_of_im_neg h1im]
  rw [← hψ'_val]
  exact (hψ'_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h => h.symm)

/-! ### Section 3: Bounded slit-strip Poisson--Jensen inequality at `b = 0` -/

/-- **Bounded slit-strip Poisson--Jensen inequality at `b = 0`** (`spinnotes:L3`(1)).
If `G` is holomorphic on `slitStrip δ` (`δ > 0`), continuous and bounded by `M > 0` on
`{|Im b| ≤ 1/2}`, even (`G(-b) = G b`), real-symmetric (`G(conj b) = conj (G b)`), and
`G 0 ≠ 0`, then `v ↦ log(‖G(slitX A v)‖ / M) * poissonKernel 0 (sinh (π δ)) v` is integrable
on `(0, 1)` and
`log(‖G 0‖ / M) ≤ 2 * ∫ v in Ioo 0 1, log(‖G(slitX A v)‖ / M) * poissonKernel 0 (sinh (π δ)) v`. -/
theorem slitStrip_poissonJensen_zero {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G (slitStrip δ))
    (hG_cont : ContinuousOn G {b : ℂ | |b.im| ≤ 1 / 2})
    (hG_bd : ∀ b : ℂ, |b.im| ≤ 1 / 2 → ‖G b‖ ≤ M)
    (hG_even : ∀ b ∈ slitStrip δ, G (-b) = G b)
    (hG_symm : ∀ b ∈ slitStrip δ, G (starRingEnd ℂ b) = starRingEnd ℂ (G b))
    (hG0 : G 0 ≠ 0) :
    IntegrableOn
      (fun v : ℝ => Real.log (‖G (slitX (aOfBt δ) v : ℂ)‖ / M) *
        poissonKernel 0 (Real.sinh (π * δ)) v) (Ioo 0 1) ∧
    Real.log (‖G 0‖ / M) ≤
      2 * ∫ v in Ioo (0 : ℝ) 1,
        Real.log (‖G (slitX (aOfBt δ) v : ℂ)‖ / M) * poissonKernel 0 (Real.sinh (π * δ)) v := by
  set A : ℝ := aOfBt δ with hA_def
  have hA : 0 < A := aOfBt_pos hδ
  set ξ : ℝ := Real.sinh (π * δ) with hξ_def
  have hξ : 0 < ξ := Real.sinh_pos_iff.mpr (by positivity)
  have hξ_sq : √A = ξ := by
    rw [hA_def, aOfBt, Real.sqrt_sq hξ.le]
  -- Descend `G` to `Ghat` on `{Re ζ > 0}`
  obtain ⟨Ghat, hGhat_diff, hGhat_bd, hGhat_symm, hGhat_rel⟩ :=
    exists_descent hδ hG_diff (fun b hb => hG_bd b hb.1.le) hG_even hG_symm
  -- Rotate and normalize onto `{Im w > 0}`
  let F : ℂ → ℂ := fun w => ((M : ℂ)⁻¹) * Ghat (-Complex.I * w)
  have hF_diff : DifferentiableOn ℂ F {w : ℂ | 0 < w.im} := by
    refine DifferentiableOn.const_mul ?_ _
    refine hGhat_diff.comp (differentiableOn_const _ |>.mul differentiableOn_id) ?_
    intro w hw; simpa using hw
  have hF_bd : ∀ w : ℂ, 0 < w.im → ‖F w‖ ≤ 1 := by
    intro w hw
    simp only [F, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    have h1 := hGhat_bd (-Complex.I * w) (by simpa using hw)
    rw [inv_mul_eq_div, div_le_one hM]
    exact h1
  -- Boundary values on `ℝ \ {-1, 0, 1}`
  let F_bdy : ℝ → ℂ := fun σ =>
    if 0 < σ then
      if σ < 1 then ((M : ℂ)⁻¹) * G (slitX A σ : ℂ)
      else ((M : ℂ)⁻¹) * G (edgePt A σ)
    else
      if -1 < σ then ((M : ℂ)⁻¹) * starRingEnd ℂ (G (slitX A (-σ) : ℂ))
      else ((M : ℂ)⁻¹) * starRingEnd ℂ (G (edgePt A (-σ)))
  -- Helper: positive-`σ` boundary limit of `Ghat` along `{Re ζ > 0}`
  have hGhat_lim_pos : ∀ σ : ℝ, 0 < σ → σ ≠ 1 →
      Tendsto Ghat (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (σ : ℂ)))
        (𝓝 (if σ < 1 then G (slitX A σ : ℂ) else G (edgePt A σ))) := by
    intro σ hσ0 hσ1
    have him_neg : ∀ᶠ ζ : ℂ in 𝓝 (-Complex.I * (σ : ℂ)), ζ.im < 0 := by
      have hopen : IsOpen {ζ : ℂ | ζ.im < 0} := isOpen_lt Complex.continuous_im continuous_const
      exact hopen.mem_nhds (by simp [hσ0])
    have hev_eq : ∀ᶠ ζ : ℂ in 𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (σ : ℂ)),
        Ghat ζ = G (psiB A ζ) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds him_neg] with ζ hre him
      have hq : ζ ∈ fourthQuadrant := ⟨hre, him⟩
      have hb : psiB A ζ ∈ slitStrip δ := slitStrip_of_quarter (psiB_mem_quarterStrip hA hq)
      rw [← zetaB_psiB hA hq, hGhat_rel _ hb, zetaB_psiB hA hq]
    have hev_strip : ∀ᶠ ζ : ℂ in 𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (σ : ℂ)),
        psiB A ζ ∈ {b : ℂ | |b.im| ≤ 1 / 2} := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds him_neg] with ζ hre him
      have hq : ζ ∈ fourthQuadrant := ⟨hre, him⟩
      have hb := psiB_mem_quarterStrip hA hq
      exact (slitStrip_of_quarter (bt := δ) hb).1.le
    rcases lt_or_gt_of_ne hσ1 with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      have hpsi : Tendsto (psiB A) (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (σ : ℂ)))
          (𝓝[{b : ℂ | |b.im| ≤ 1 / 2}] ((slitX A σ : ℝ) : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (psiB_slit_tendsto hA hσ0 hlt) hev_strip
      have hG_at : ContinuousWithinAt G {b : ℂ | |b.im| ≤ 1 / 2} ((slitX A σ : ℝ) : ℂ) :=
        hG_cont _ (by simp)
      exact (hG_at.tendsto.comp hpsi).congr' (hev_eq.mono fun _ h => h.symm)
    · simp only [not_lt.mpr hgt.le, ↓reduceIte]
      have hpsi : Tendsto (psiB A) (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (σ : ℂ)))
          (𝓝[{b : ℂ | |b.im| ≤ 1 / 2}] (edgePt A σ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (psiB_edge_tendsto hA hgt) hev_strip
      have hG_at : ContinuousWithinAt G {b : ℂ | |b.im| ≤ 1 / 2} (edgePt A σ) :=
        hG_cont _ (by simp [edgePt_im])
      exact (hG_at.tendsto.comp hpsi).congr' (hev_eq.mono fun _ h => h.symm)
  -- `a.e.` boundary limits of `F` on `ℝ`
  have hF_bdy : ∀ᵐ σ : ℝ ∂volume, Tendsto F (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ)) (𝓝 (F_bdy σ)) := by
    have hbad : volume ({(-1 : ℝ), 0, 1} : Set ℝ) = 0 :=
      (Set.toFinite ({(-1 : ℝ), 0, 1} : Set ℝ)).measure_zero volume
    have hae : ∀ᵐ σ : ℝ ∂volume, σ ∉ ({(-1 : ℝ), 0, 1} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp hbad
    filter_upwards [hae] with σ hσ
    have hσm1 : σ ≠ -1 := fun h => hσ (by simp [h])
    have hσ0 : σ ≠ 0 := fun h => hσ (by simp [h])
    have hσ1 : σ ≠ 1 := fun h => hσ (by simp [h])
    have hrot : Tendsto (fun w : ℂ => -Complex.I * w) (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ))
        (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * (σ : ℂ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((continuous_const.mul continuous_id).tendsto (σ : ℂ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw; simpa using hw
    rcases lt_or_gt_of_ne hσ0 with hneg | hpos
    · -- `σ < 0`: use `Ghat ζ = conj (Ghat (conj ζ))`
      have hpos' : 0 < -σ := by linarith
      have hne1' : -σ ≠ 1 := fun h => hσm1 (by linarith)
      have hrot_conj : Tendsto (fun w : ℂ => starRingEnd ℂ (-Complex.I * w))
          (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ))
          (𝓝[{ζ : ℂ | 0 < ζ.re}] (-Complex.I * ((-σ : ℝ) : ℂ))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun w : ℂ => starRingEnd ℂ (-Complex.I * w)) :=
            Complex.continuous_conj.comp (continuous_const.mul continuous_id)
          have hval : starRingEnd ℂ (-Complex.I * (σ : ℂ)) = -Complex.I * ((-σ : ℝ) : ℂ) := by
            simp [map_mul, Complex.conj_ofReal]
          rw [← hval]
          exact (hc.tendsto (σ : ℂ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw; simpa using hw
      have hG_conj : Tendsto (fun w : ℂ => starRingEnd ℂ (Ghat (starRingEnd ℂ (-Complex.I * w))))
          (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ))
          (𝓝 (starRingEnd ℂ (if -σ < 1 then G (slitX A (-σ) : ℂ) else G (edgePt A (-σ))))) :=
        (Complex.continuous_conj.tendsto _).comp ((hGhat_lim_pos (-σ) hpos' hne1').comp hrot_conj)
      have hev_symm : ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ),
          Ghat (-Complex.I * w) = starRingEnd ℂ (Ghat (starRingEnd ℂ (-Complex.I * w))) := by
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hre : 0 < (-Complex.I * w).re := by simpa using hw
        rw [hGhat_symm _ hre, starRingEnd_self_apply]
      have hG_lim : Tendsto (fun w : ℂ => Ghat (-Complex.I * w)) (𝓝[{w : ℂ | 0 < w.im}] (σ : ℂ))
          (𝓝 (starRingEnd ℂ (if -σ < 1 then G (slitX A (-σ) : ℂ) else G (edgePt A (-σ))))) :=
        hG_conj.congr' (hev_symm.mono fun _ h => h.symm)
      have hFb : F_bdy σ =
          ((M : ℂ)⁻¹) * starRingEnd ℂ (if -σ < 1 then G (slitX A (-σ) : ℂ) else G (edgePt A (-σ))) := by
        simp only [F_bdy, not_lt.mpr hneg.le, ↓reduceIte]
        by_cases h1 : -1 < σ
        · have h2 : -σ < 1 := by linarith
          simp [h1, h2]
        · have h2 : ¬(-σ < 1) := by linarith
          simp [h1, h2]
      rw [hFb]
      exact hG_lim.const_mul _
    · -- `0 < σ`
      have hG_lim := (hGhat_lim_pos σ hpos hσ1).comp hrot
      have hFb : F_bdy σ =
          ((M : ℂ)⁻¹) * (if σ < 1 then G (slitX A σ : ℂ) else G (edgePt A σ)) := by
        simp only [F_bdy, hpos, ↓reduceIte]
        split_ifs <;> rfl
      rw [hFb]
      exact hG_lim.const_mul _
  -- Apply `halfPlane_poissonJensen` at `z₀ = I * ξ`
  set z₀ : ℂ := Complex.I * (ξ : ℂ) with hz₀_def
  have hz₀_re : z₀.re = 0 := by simp [hz₀_def]
  have hz₀_im : z₀.im = ξ := by simp [hz₀_def]
  have hz₀_pos : 0 < z₀.im := by rw [hz₀_im]; exact hξ
  have hFz₀_eq : F z₀ = ((M : ℂ)⁻¹) * G 0 := by
    have he1 : -Complex.I * z₀ = (ξ : ℂ) := by
      rw [hz₀_def]; ring_nf; simp [Complex.I_sq]
    have he2 : zetaB A (0 : ℂ) = (ξ : ℂ) := by
      have h0 := zetaB_real (A := A) (b := 0) (by simp [hA.le])
      simp only [Complex.ofReal_zero, mul_zero, Real.sinh_zero, sq, mul_zero, sub_zero,
        Real.cosh_zero, div_one] at h0
      rw [h0, hξ_sq]
    simp only [F, he1, ← he2, hA_def, hGhat_rel 0 (zeroMem_slitStrip hδ)]
  have hFz₀_ne : F z₀ ≠ 0 := by
    rw [hFz₀_eq]
    exact mul_ne_zero (inv_ne_zero (by exact_mod_cast hM.ne')) hG0
  have hnorm_z0 : ‖F z₀‖ = ‖G 0‖ / M := by
    rw [hFz₀_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM,
      inv_mul_eq_div]
  obtain ⟨hInt_all, hPJ⟩ := halfPlane_poissonJensen zero_lt_one hF_diff hF_bd hF_bdy hz₀_pos hFz₀_ne
  rw [hz₀_re, hz₀_im] at hInt_all hPJ
  rw [hnorm_z0] at hPJ
  -- Bound `‖F_bdy σ‖ ≤ 1` everywhere so `log ‖F_bdy σ‖ ≤ 0` everywhere (including at zeros)
  have hFbdy_le1 : ∀ σ : ℝ, ‖F_bdy σ‖ ≤ 1 := by
    intro σ
    simp only [F_bdy]
    split_ifs <;>
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, inv_mul_eq_div,
        div_le_one hM]
      try rw [Complex.norm_conj]
      exact hG_bd _ (by simp [edgePt_im])
  have hintegrand_nonpos : ∀ σ : ℝ, Real.log ‖F_bdy σ‖ * poissonKernel 0 ξ σ ≤ 0 := by
    intro σ
    have hlog_le : Real.log ‖F_bdy σ‖ ≤ 0 := by
      rcases (norm_nonneg (F_bdy σ)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.log_zero]
      · exact Real.log_nonpos hpos.le (hFbdy_le1 σ)
    exact mul_nonpos_of_nonpos_of_nonneg hlog_le (poissonKernel_nonneg hξ.le σ)
  -- Restrict to `Ioo (-1) 1`, where `F_bdy` is even in norm and equals `G (slitX A v) / M` on `(0, 1)`
  have hInt_Ioo01 : IntegrableOn
      (fun v : ℝ => Real.log (‖G (slitX A v : ℂ)‖ / M) * poissonKernel 0 ξ v) (Ioo 0 1) := by
    refine hInt_all.integrableOn.congr_fun (fun v hv => ?_) measurableSet_Ioo
    simp only [F_bdy, hv.1, hv.2, ↓reduceIte]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, inv_mul_eq_div]
  refine ⟨hInt_Ioo01, ?_⟩
  have hle_Ioo : ∫ σ : ℝ, Real.log ‖F_bdy σ‖ * poissonKernel 0 ξ σ ≤
      ∫ σ in Ioo (-1 : ℝ) 1, Real.log ‖F_bdy σ‖ * poissonKernel 0 ξ σ := by
    have hadd := integral_add_compl (s := Ioo (-1 : ℝ) 1) measurableSet_Ioo hInt_all
    have hcompl_le : ∫ σ in (Ioo (-1 : ℝ) 1)ᶜ, Real.log ‖F_bdy σ‖ * poissonKernel 0 ξ σ ≤ 0 :=
      integral_nonpos hintegrand_nonpos
    linarith
  -- Split `Ioo (-1) 1` into `Ioo (-1) 0` and `Ioo 0 1` (since `{0}` is null)
  have hsplit_Ioo : ∫ σ in Ioo (-1 : ℝ) 1, Real.log ‖F_bdy σ‖ * poissonKernel 0 ξ σ =
      2 * ∫ v in Ioo (0 : ℝ) 1, Real.log (‖G (slitX A v : ℂ)‖ / M) * poissonKernel 0 ξ v := by
    have hunion : Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 =ᵐ[volume] Ioo (-1 : ℝ) 1 := by
      have hdiff : Ioo (-1 : ℝ) 1 \ (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1) = {(0 : ℝ)} := by
        ext x; simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, hnot⟩
          push Not at hnot
          rcases lt_trichotomy x 0 with h | h | h
          · exact absurd h (not_lt.mpr (hnot.1 h1))
          · exact h
          · exact absurd h2 (not_lt.mpr (hnot.2 h))
        · rintro rfl; norm_num
      have hsub : Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := by
        rintro x (hx | hx) <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · rw [sdiff_eq_empty.mpr hsub]; simp
      · rw [hdiff]; exact measure_singleton 0
    rw [← setIntegral_congr_set hunion]
    have hdisj : Disjoint (Ioo (-1 : ℝ) 0) (Ioo (0 : ℝ) 1) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
    rw [setIntegral_union hdisj measurableSet_Ioo hInt_all.integrableOn hInt_all.integrableOn]
    have hpos_eq : ∫ σ in Ioo (0 : ℝ) 1, Real.log ‖F_bdy σ‖ * poissonKernel 0 ξ σ =
        ∫ v in Ioo (0 : ℝ) 1, Real.log (‖G (slitX A v : ℂ)‖ / M) * poissonKernel 0 ξ v := by
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      simp only [F_bdy, hv.1, hv.2, ↓reduceIte]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, inv_mul_eq_div]
    have hneg_eq : ∫ σ in Ioo (-1 : ℝ) 0, Real.log ‖F_bdy σ‖ * poissonKernel 0 ξ σ =
        ∫ v in Ioo (0 : ℝ) 1, Real.log (‖G (slitX A v : ℂ)‖ / M) * poissonKernel 0 ξ v := by
      have himg : Neg.neg '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
        ext x; simp only [mem_image, mem_Ioo]
        constructor
        · rintro ⟨v, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
        · intro ⟨h1, h0⟩; exact ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) (neg_injective.injOn)]
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      have hnv : ¬(0 < -v) := by linarith [hv.1]
      have hnv1 : -1 < -v := by linarith [hv.2]
      have hpk : poissonKernel 0 ξ (-v) = poissonKernel 0 ξ v := by unfold poissonKernel; ring_nf
      simp only [abs_neg, abs_one, one_smul, F_bdy, hnv, hnv1, ↓reduceIte, neg_neg, hpk]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, Complex.norm_conj,
        inv_mul_eq_div]
    rw [hpos_eq, hneg_eq]; ring
  linarith [hPJ, hle_Ioo, hsplit_Ioo]

/-! ### Section 4: Countable zero set on `ℝ` and symmetrized translated-slit Jensen -/

lemma isOpen_spinStrip {θ : ℝ} : IsOpen (spinStrip θ) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma isPreconnected_spinStrip {θ : ℝ} : IsPreconnected (spinStrip θ) := by
  have hconv : Convex ℝ (spinStrip θ) := by
    intro x hx y hy a b ha hb hab
    simp only [spinStrip, mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
    calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * θ + b * θ := by
          rcases ha.eq_or_lt with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; simp [hy]
          · rcases hb.eq_or_lt with rfl | hb'
            · have ha1 : a = 1 := by linarith
              subst ha1; simp [hx]
            · nlinarith
      _ = (a + b) * θ := by ring
      _ = θ := by rw [hab, one_mul]
  exact hconv.isPreconnected

/-- A non-identically-zero holomorphic function on `spinStrip (1 / 2)` has at most countably many
real zeros. -/
theorem countable_real_zeros_of_differentiableOn_strip {H : ℂ → ℂ}
    (hH_diff : DifferentiableOn ℂ H (spinStrip (1 / 2))) {b₀ : ℝ} (hb₀ : H (b₀ : ℂ) ≠ 0) :
    {x : ℝ | H (x : ℂ) = 0}.Countable := by
  have hH_an : AnalyticOnNhd ℂ H (spinStrip (1 / 2)) :=
    hH_diff.analyticOnNhd isOpen_spinStrip
  have hb₀_mem : (b₀ : ℂ) ∈ spinStrip (1 / 2) := by simp [spinStrip]
  have hord_ne : ∀ z ∈ spinStrip (1 / 2), meromorphicOrderAt H z ≠ ⊤ := by
    intro z hz
    refine hH_an.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_spinStrip hb₀_mem hz ?_
    rw [(hH_an _ hb₀_mem).meromorphicOrderAt_eq, (hH_an _ hb₀_mem).analyticOrderAt_eq_zero.2 hb₀]
    simp
  -- Cover `ℝ` by compact intervals `[-n, n]` embedded in `spinStrip (1 / 2)`
  have hsub : {x : ℝ | H (x : ℂ) = 0} ⊆ ⋃ n : ℕ, {x ∈ Icc (-(n : ℝ)) (n : ℝ) | H (x : ℂ) = 0} := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn, hx⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun n => Set.Finite.countable ?_)
  let K : Set ℂ := ((↑) : ℝ → ℂ) '' Icc (-(n : ℝ)) (n : ℝ)
  have hK_comp : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hK_sub : K ⊆ spinStrip (1 / 2) := by
    rintro _ ⟨x, _, rfl⟩; simp [spinStrip]
  have hdiv_fin : (MeromorphicOn.divisor H K).support.Finite :=
    (MeromorphicOn.divisor H K).finiteSupport hK_comp
  refine Set.Finite.of_finite_image (hdiv_fin.subset ?_) (Complex.ofReal_injective.injOn)
  rintro _ ⟨x, ⟨hxI, hx0⟩, rfl⟩
  have hxK : (x : ℂ) ∈ K := ⟨x, hxI, rfl⟩
  have hxS : (x : ℂ) ∈ spinStrip (1 / 2) := hK_sub hxK
  rw [Function.mem_support, divisor_apply (hH_an.mono hK_sub).meromorphicOn hxK,
    (hH_an _ hxS).meromorphicOrderAt_eq]
  have hne_top : analyticOrderAt H (x : ℂ) ≠ ⊤ := by
    have := hord_ne (x : ℂ) hxS
    rw [(hH_an _ hxS).meromorphicOrderAt_eq] at this
    simpa using this
  rcases ENat.ne_top_iff_exists.mp hne_top with ⟨m, hm⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    subst hm0'
    exact ((hH_an _ hxS).analyticOrderAt_eq_zero.mp hm.symm) hx0
  intro h0
  rw [← hm] at h0
  simp at h0
  omega

lemma strictMonoOn_slitX {A : ℝ} (hA : 0 < A) : StrictMonoOn (slitX A) (Ioo 0 1) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have h1 : 0 < 1 - v₁ ^ 2 := by nlinarith [hv₁.1, hv₁.2]
  have h2 : 0 < 1 - v₂ ^ 2 := by nlinarith [hv₂.1, hv₂.2]
  unfold slitX
  refine div_lt_div_of_pos_right
    (Real.arsinh_strictMono (Real.sqrt_lt_sqrt (div_nonneg (by positivity) h1.le) ?_)) Real.pi_pos
  rw [div_lt_div_iff₀ h1 h2]
  have hvsq : v₁ ^ 2 < v₂ ^ 2 := by nlinarith [hv₁.1, hv₂.1]
  nlinarith

/-- **Symmetrized translated-slit Poisson--Jensen inequality** (`spinnotes:L3`(1)).
For `δ > 0`, `M > 0`, `b' ∈ ℝ`, and `H` holomorphic on `spinStrip (1/2)`, continuous and bounded
by `M` on `{|Im b| ≤ 1/2}`, real-symmetric, with `H(b') ≠ 0`:
1. `v ↦ log(‖H(b' + slitX A v) * H(b' - slitX A v)‖ / M²) * poissonKernel 0 (sinh (π δ)) v`
   is integrable on `Ioo 0 1`;
2. `log(‖H b'‖ / M) ≤ ∫ v in Ioo 0 1, log(‖H(b' + u(v)) * H(b' - u(v))‖ / M²) * P_0(sinh(π δ), v)`;
3. for a.e. `v ∈ Ioo 0 1`, both `H(b' + slitX A v) ≠ 0` and `H(b' - slitX A v) ≠ 0`. -/
theorem translatedSlit_poissonJensen {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) (b' : ℝ) {H : ℂ → ℂ}
    (hH_diff : DifferentiableOn ℂ H (spinStrip (1 / 2)))
    (hH_cont : ContinuousOn H {b : ℂ | |b.im| ≤ 1 / 2})
    (hH_bd : ∀ b : ℂ, |b.im| ≤ 1 / 2 → ‖H b‖ ≤ M)
    (hH_symm : ∀ b : ℂ, H (starRingEnd ℂ b) = starRingEnd ℂ (H b))
    (hHb' : H (b' : ℂ) ≠ 0) :
    IntegrableOn
      (fun v : ℝ => Real.log (‖H ((b' + slitX (aOfBt δ) v : ℝ) : ℂ) *
          H ((b' - slitX (aOfBt δ) v : ℝ) : ℂ)‖ / M ^ 2) *
        poissonKernel 0 (Real.sinh (π * δ)) v) (Ioo 0 1) ∧
    Real.log (‖H (b' : ℂ)‖ / M) ≤
      ∫ v in Ioo (0 : ℝ) 1,
        Real.log (‖H ((b' + slitX (aOfBt δ) v : ℝ) : ℂ) *
          H ((b' - slitX (aOfBt δ) v : ℝ) : ℂ)‖ / M ^ 2) *
        poissonKernel 0 (Real.sinh (π * δ)) v ∧
    ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      H ((b' + slitX (aOfBt δ) v : ℝ) : ℂ) ≠ 0 ∧ H ((b' - slitX (aOfBt δ) v : ℝ) : ℂ) ≠ 0 := by
  let G : ℂ → ℂ := fun z => H ((b' : ℂ) + z) * H ((b' : ℂ) - z)
  have hG_diff : DifferentiableOn ℂ G (slitStrip δ) := by
    have hsub1 : MapsTo (fun z : ℂ => (b' : ℂ) + z) (slitStrip δ) (spinStrip (1 / 2)) := by
      intro z hz; simpa [spinStrip] using hz.1
    have hsub2 : MapsTo (fun z : ℂ => (b' : ℂ) - z) (slitStrip δ) (spinStrip (1 / 2)) := by
      intro z hz; simpa [spinStrip, abs_neg] using hz.1
    exact (hH_diff.comp (differentiableOn_const _ |>.add differentiableOn_id) hsub1).mul
      (hH_diff.comp (differentiableOn_const _ |>.sub differentiableOn_id) hsub2)
  have hG_cont : ContinuousOn G {z : ℂ | |z.im| ≤ 1 / 2} := by
    have hsub1 : MapsTo (fun z : ℂ => (b' : ℂ) + z) {z : ℂ | |z.im| ≤ 1 / 2} {z : ℂ | |z.im| ≤ 1 / 2} := by
      intro z hz; simpa using hz
    have hsub2 : MapsTo (fun z : ℂ => (b' : ℂ) - z) {z : ℂ | |z.im| ≤ 1 / 2} {z : ℂ | |z.im| ≤ 1 / 2} := by
      intro z hz; simpa [abs_neg] using hz
    exact (hH_cont.comp (continuousOn_const.add continuousOn_id) hsub1).mul
      (hH_cont.comp (continuousOn_const.sub continuousOn_id) hsub2)
  have hG_bd : ∀ z : ℂ, |z.im| ≤ 1 / 2 → ‖G z‖ ≤ M ^ 2 := by
    intro z hz
    simp only [G, norm_mul, sq]
    exact mul_le_mul (hH_bd _ (by simpa using hz)) (hH_bd _ (by simpa [abs_neg] using hz))
      (norm_nonneg _) hM.le
  have hG_even : ∀ z ∈ slitStrip δ, G (-z) = G z := by
    intro z _; simp only [G, ← sub_eq_add_neg, sub_neg_eq_add, mul_comm]
  have hG_symm : ∀ z ∈ slitStrip δ, G (starRingEnd ℂ z) = starRingEnd ℂ (G z) := by
    intro z _
    have hb' : starRingEnd ℂ (b' : ℂ) = (b' : ℂ) := Complex.conj_ofReal b'
    simp only [G, map_mul, ← hH_symm, map_add, map_sub, hb']
  have hG0 : G 0 ≠ 0 := by
    simp only [G, add_zero, sub_zero]
    exact mul_ne_zero hHb' hHb'
  obtain ⟨hInt, hPJ⟩ := slitStrip_poissonJensen_zero hδ (sq_pos_of_pos hM)
    hG_diff hG_cont hG_bd hG_even hG_symm hG0
  have hG_cast : ∀ v : ℝ, G (slitX (aOfBt δ) v : ℂ) =
      H ((b' + slitX (aOfBt δ) v : ℝ) : ℂ) * H ((b' - slitX (aOfBt δ) v : ℝ) : ℂ) := by
    intro v; simp [G, Complex.ofReal_add, Complex.ofReal_sub]
  simp_rw [hG_cast] at hInt hPJ
  have hlog0 : Real.log (‖G 0‖ / M ^ 2) = 2 * Real.log (‖H (b' : ℂ)‖ / M) := by
    have h1 : ‖G 0‖ / M ^ 2 = (‖H (b' : ℂ)‖ / M) ^ 2 := by
      simp only [G, add_zero, sub_zero, norm_mul, sq]; ring
    rw [h1, Real.log_pow]; ring
  rw [hlog0] at hPJ
  -- A.e. nonvanishing on `Ioo 0 1` from countable zero set of `H` on `ℝ`
  have hae_ne : ∀ᵐ v ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      H ((b' + slitX (aOfBt δ) v : ℝ) : ℂ) ≠ 0 ∧ H ((b' - slitX (aOfBt δ) v : ℝ) : ℂ) ≠ 0 := by
    have hZ : {x : ℝ | H (x : ℂ) = 0}.Countable :=
      countable_real_zeros_of_differentiableOn_strip hH_diff hHb'
    have hA := aOfBt_pos hδ
    have hinj1 : InjOn (fun v : ℝ => b' + slitX (aOfBt δ) v) (Ioo 0 1) := fun v₁ hv₁ v₂ hv₂ heq =>
      (strictMonoOn_slitX hA).injOn hv₁ hv₂ (add_left_cancel heq)
    have hinj2 : InjOn (fun v : ℝ => b' - slitX (aOfBt δ) v) (Ioo 0 1) := fun v₁ hv₁ v₂ hv₂ heq =>
      (strictMonoOn_slitX hA).injOn hv₁ hv₂ (by linarith)
    have hc1 : ({v ∈ Ioo (0 : ℝ) 1 | H ((b' + slitX (aOfBt δ) v : ℝ) : ℂ) = 0}).Countable := by
      have heq : {v ∈ Ioo (0 : ℝ) 1 | H ((b' + slitX (aOfBt δ) v : ℝ) : ℂ) = 0} =
          Subtype.val '' ((fun v : Ioo (0 : ℝ) 1 => b' + slitX (aOfBt δ) v.1) ⁻¹' {x : ℝ | H (x : ℂ) = 0}) := by
        ext v; simp [and_comm]
      rw [heq]
      exact (hZ.preimage (fun v₁ v₂ h => Subtype.ext (hinj1 v₁.2 v₂.2 h))).image Subtype.val
    have hc2 : ({v ∈ Ioo (0 : ℝ) 1 | H ((b' - slitX (aOfBt δ) v : ℝ) : ℂ) = 0}).Countable := by
      have heq : {v ∈ Ioo (0 : ℝ) 1 | H ((b' - slitX (aOfBt δ) v : ℝ) : ℂ) = 0} =
          Subtype.val '' ((fun v : Ioo (0 : ℝ) 1 => b' - slitX (aOfBt δ) v.1) ⁻¹' {x : ℝ | H (x : ℂ) = 0}) := by
        ext v; simp [and_comm]
      rw [heq]
      exact (hZ.preimage (fun v₁ v₂ h => Subtype.ext (hinj2 v₁.2 v₂.2 h))).image Subtype.val
    have hnull1 : volume {v ∈ Ioo (0 : ℝ) 1 | H ((b' + slitX (aOfBt δ) v : ℝ) : ℂ) = 0} = 0 :=
      hc1.measure_zero volume
    have hnull2 : volume {v ∈ Ioo (0 : ℝ) 1 | H ((b' - slitX (aOfBt δ) v : ℝ) : ℂ) = 0} = 0 :=
      hc2.measure_zero volume
    have hae1 : ∀ᵐ v ∂volume, v ∉ {v ∈ Ioo (0 : ℝ) 1 | H ((b' + slitX (aOfBt δ) v : ℝ) : ℂ) = 0} :=
      measure_eq_zero_iff_ae_notMem.mp hnull1
    have hae2 : ∀ᵐ v ∂volume, v ∉ {v ∈ Ioo (0 : ℝ) 1 | H ((b' - slitX (aOfBt δ) v : ℝ) : ℂ) = 0} :=
      measure_eq_zero_iff_ae_notMem.mp hnull2
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae1,
      ae_restrict_of_ae hae2] with v hv h1 h2
    exact ⟨fun h0 => h1 ⟨hv, h0⟩, fun h0 => h2 ⟨hv, h0⟩⟩
  exact ⟨hInt, by linarith, hae_ne⟩

/-! ### Verification checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.setIntegral_poissonKernel_Ioo_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.setIntegral_poissonKernel_Ioo_zero_one

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.slitStrip_poissonJensen_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.slitStrip_poissonJensen_zero

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.translatedSlit_poissonJensen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.translatedSlit_poissonJensen

end FormalResearch.ModularBootstrap.Spin.SpinZ
