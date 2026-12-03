module

public import FormalResearch.ModularBootstrap.Mixtures.JetsG3

/-!
# `G_{A,4}` is the Poisson form `exp L_f(P(z))` (`ctu:jets` (a))

`constant_term_universality.tex`, Lemma ctu.2 (`ctu:jets`) (a): with `f = log (A(x(t))/A(ξ_*))` (`logAmp A`),
`P(z) = 4z(1-z²)/(1+z²)²` (`pCoord`) and `L_f(P) = (2P/π) ∫₀^∞ f(t)/(t²+P²) dt` (`lfPoisson`),
`G_{A,4}(z) = exp L_f(P(z))`.

* `sin_pi_sInv`: `sin(π s(z)) = P(z)` for `s = sInv z` (`P = sin πs` is the half-plane coordinate of the strip).
* `hbarA_aRel_eq_lfPoisson`: `h̄_{a_Rel A}(s(z)) = L_f(P(z))` on `Ω` (substitution `t = sinh πτ`, pairing `±τ`).
* `GA4_eq_exp_lfPoisson`: `G_{A,4} = exp L_f(P(z))` on `Ω` (the paper's definition of `G_{A,4}`).
* `re_pCoord_pos`: `Re P(z) > 0` on `Ω`, so `L_f` is evaluated in its domain.

Proved unconditionally.  The jet statement (`z`, `z²`, `z³` coefficients) is in `JetsPoissonJets`.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter

namespace FormalResearch.ModularBootstrap.Mixtures

/-- The half-plane coordinate `P(z) = 4z(1-z²)/(1+z²)²` of `ctu:jets` (a). -/
noncomputable def pCoord (z : ℂ) : ℂ := 4 * z * (1 - z ^ 2) / (1 + z ^ 2) ^ 2

/-- The Poisson form `L_f(P) = (2P/π) ∫₀^∞ f(t)/(t²+P²) dt` of `ctu:jets` (a) (`Re P > 0`). -/
noncomputable def lfPoisson (f : ℝ → ℝ) (P : ℂ) : ℂ :=
  (2 * P / π) * ∫ t in Ioi (0 : ℝ), (f t : ℂ) / ((t : ℂ) ^ 2 + P ^ 2)

/-- `sin(π s(z)) = P(z)` for `z ∈ Ω`, `s = sInv z`. -/
lemma sin_pi_sInv {z : ℂ} (hz : z ∈ halfDisc) : Complex.sin (π * sInv z) = pCoord z := by
  have hI := halfDisc_ne_pm_I hz
  have htan : sTan (sInv z) = z := sTan_sInv hI.1 hI.2
  set θ : ℂ := (π : ℂ) * sInv z / 4 with hθ
  have h4 : (π : ℂ) * sInv z = 2 * (2 * θ) := by rw [hθ]; ring
  have hz0 : z ≠ 0 := by
    intro h; have := hz.2; rw [h] at this; simp at this
  have hc : Complex.cos θ ≠ 0 := by
    intro h
    have : sTan (sInv z) = 0 := by
      rw [sTan_eq]; simp only [← hθ, h, div_zero]
    exact hz0 (htan ▸ this)
  have hsz : Complex.sin θ = z * Complex.cos θ := by
    have := htan; rw [sTan_eq] at this
    simp only [← hθ] at this
    field_simp at this; linear_combination this
  have h1 : Complex.cos θ ^ 2 * (1 + z ^ 2) = 1 := by
    have := Complex.sin_sq_add_cos_sq θ
    rw [hsz] at this; linear_combination this
  have hne : (1 + z ^ 2) ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact zero_ne_one h1
  have hc2 : Complex.cos θ ^ 2 = 1 / (1 + z ^ 2) := by rw [eq_div_iff hne]; exact h1
  rw [h4, Complex.sin_two_mul, Complex.sin_two_mul, Complex.cos_two_mul, hsz]
  unfold pCoord
  have : 2 * (2 * (z * Complex.cos θ) * Complex.cos θ) * (2 * Complex.cos θ ^ 2 - 1) =
      4 * z * (Complex.cos θ ^ 2) * (2 * Complex.cos θ ^ 2 - 1) := by ring
  rw [this, hc2]
  field_simp
  ring

/-- `sin(π w) ≠ 0` for `0 < Re w < 1`. -/
lemma sin_pi_ne_zero {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) : Complex.sin (π * w) ≠ 0 := by
  intro h
  rw [Complex.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hw : w = k := by
    apply mul_left_cancel₀ hπ
    rw [hk]; ring
  have hr : w.re = k := by rw [hw]; simp
  rw [hr] at h0 h1
  have h0' : (0 : ℤ) < k := by exact_mod_cast h0
  have h1' : k < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- Pairing `±τ` in the strip kernel: `1/sin(π(s-iτ)) + 1/sin(π(s+iτ)) = 2 P C/(S² + P²)`,
`P = sin πs`, `C = cosh πτ`, `S = sinh πτ`. -/
lemma pair_kernel {s : ℂ} (hs : s ∈ strip) (τ : ℝ) :
    1 / Complex.sin (π * (s - Complex.I * (τ : ℂ))) + 1 / Complex.sin (π * (s - Complex.I * ((-τ : ℝ) : ℂ))) =
      2 * Complex.sin (π * s) * ((Real.cosh (π * τ) : ℝ) : ℂ) /
        (((Real.sinh (π * τ) : ℝ) : ℂ) ^ 2 + Complex.sin (π * s) ^ 2) := by
  have key : ∀ σ : ℝ, Complex.sin (π * (s - Complex.I * (σ : ℂ))) =
      Complex.sin (π * s) * ((Real.cosh (π * σ) : ℝ) : ℂ) -
        Complex.I * Complex.cos (π * s) * ((Real.sinh (π * σ) : ℝ) : ℂ) := by
    intro σ
    have : (π : ℂ) * (s - Complex.I * (σ : ℂ)) = (π : ℂ) * s - ((π * σ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.sin_sub, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
    ring
  have k1 := key τ
  have k2 := key (-τ)
  rw [show π * (-τ) = -(π * τ) by ring, Real.cosh_neg, Real.sinh_neg] at k2
  simp only [Complex.ofReal_neg] at k2
  simp only [Complex.ofReal_neg]
  have hn1 : Complex.sin (π * (s - Complex.I * (τ : ℂ))) ≠ 0 := by
    refine sin_pi_ne_zero ?_ ?_ <;> simp [hs.1, hs.2]
  have hn2 : Complex.sin (π * (s - Complex.I * (-(τ : ℂ)))) ≠ 0 := by
    refine sin_pi_ne_zero ?_ ?_ <;> simp [hs.1, hs.2]
  set P := Complex.sin (π * s)
  set c := Complex.cos (π * s)
  set C : ℂ := ((Real.cosh (π * τ) : ℝ) : ℂ)
  set S : ℂ := ((Real.sinh (π * τ) : ℝ) : ℂ)
  have hcs : c ^ 2 - (1 - P ^ 2) = 0 := by
    have := Complex.sin_sq_add_cos_sq (π * s); linear_combination this
  have hCS : C ^ 2 - (S ^ 2 + 1) = 0 := by
    simp only [C, S]
    have := Real.cosh_sq (π * τ)
    have h' : ((Real.cosh (π * τ) : ℝ) : ℂ) ^ 2 = ((Real.sinh (π * τ) : ℝ) : ℂ) ^ 2 + 1 := by
      exact_mod_cast this
    rw [h']; ring
  have hI : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; ring
  have hprod : Complex.sin (π * (s - Complex.I * (τ : ℂ))) *
      Complex.sin (π * (s - Complex.I * (-(τ : ℂ)))) = S ^ 2 + P ^ 2 := by
    rw [k1, k2]
    linear_combination P ^ 2 * hCS + S ^ 2 * hcs - S ^ 2 * c ^ 2 * hI
  have hsum : Complex.sin (π * (s - Complex.I * (τ : ℂ))) +
      Complex.sin (π * (s - Complex.I * (-(τ : ℂ)))) = 2 * P * C := by
    rw [k1, k2]; ring
  rw [div_add_div _ _ hn1 hn2, hprod]
  congr 1
  linear_combination hsum

/-- Change of variables `t = sinh(πτ)` on `(0, ∞)` for a complex-valued function. -/
lemma integral_comp_sinh_pi_cplx (F : ℝ → ℂ) :
    ∫ τ in Ioi (0 : ℝ), F (Real.sinh (π * τ)) * ((π * Real.cosh (π * τ) : ℝ) : ℂ) =
      ∫ t in Ioi (0 : ℝ), F t := by
  have hpi := Real.pi_pos
  have himg : (fun τ : ℝ => Real.sinh (π * τ)) '' Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact Real.sinh_pos_iff.2 (mul_pos hpi hτ)
    · intro ht
      refine ⟨Real.arsinh t / π, ?_, ?_⟩
      · exact div_pos (Real.arsinh_pos_iff.2 ht) hpi
      · show Real.sinh (π * (Real.arsinh t / π)) = t
        rw [mul_div_cancel₀ _ hpi.ne', Real.sinh_arsinh]
  have hinj : InjOn (fun τ : ℝ => Real.sinh (π * τ)) (Ioi 0) := by
    intro a _ b _ hab
    have := Real.sinh_injective hab
    exact (mul_right_injective₀ hpi.ne') this
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun τ : ℝ => Real.sinh (π * τ)) (f' := fun τ => π * Real.cosh (π * τ)) measurableSet_Ioi
    (fun τ _ => (hd_sinh1 τ).hasDerivWithinAt) hinj F
  rw [himg] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  have hpos : 0 < π * Real.cosh (π * τ) := mul_pos hpi (Real.cosh_pos _)
  simp only [abs_of_pos hpos, Complex.real_smul]
  ring

/-- **`ctu:jets` (a), identification of the strip transform with the Poisson form**:
`h̄_{a_Rel A}(s(z)) = L_f(P(z))` for `z ∈ Ω`, `f = log (A(x(t))/A(ξ_*))`. -/
theorem hbarA_aRel_eq_lfPoisson {A : ℝ → ℝ} (hA : JetAmplitude A) {z : ℂ} (hz : z ∈ halfDisc) :
    hbarA (aRel A) (sInv z) = lfPoisson (logAmp A) (pCoord z) := by
  have hs : sInv z ∈ strip := sInv_mem_strip hz
  have hamp := amp_aRel hA
  rw [hbarA_of_mem_strip hamp hs, genH_eq_integral]
  rw [← sin_pi_sInv hz]
  set s := sInv z
  set P := Complex.sin (π * s)
  set g : ℝ → ℂ := fun τ => (aRel A τ : ℂ) / Complex.sin (π * (s - Complex.I * (τ : ℂ))) with hg
  have hgi : Integrable g := integrable_integrandA hamp hs
  -- split the line at 0 and pair `±τ`
  have hsplit : ∫ τ : ℝ, g τ = ∫ τ in Ioi (0 : ℝ), (g τ + g (-τ)) := by
    have h1 : ∫ τ : ℝ, g τ = (∫ τ in Iic (0 : ℝ), g τ) + ∫ τ in Ioi (0 : ℝ), g τ := by
      rw [← setIntegral_union (disjoint_left.2 fun x hx hx' => absurd hx' (not_lt.2 hx))
        measurableSet_Ioi hgi.integrableOn hgi.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have h2 : ∫ τ in Iic (0 : ℝ), g τ = ∫ τ in Ioi (0 : ℝ), g (-τ) := by
      rw [integral_comp_neg_Ioi]; simp
    rw [h1, h2, add_comm, ← integral_add hgi.integrableOn hgi.comp_neg.integrableOn]
  have hpw : ∀ τ : ℝ, g τ + g (-τ) = (2 * P / π) *
      (((logAmp A (Real.sinh (π * τ)) : ℝ) : ℂ) / (((Real.sinh (π * τ) : ℝ) : ℂ) ^ 2 + P ^ 2) *
        ((π * Real.cosh (π * τ) : ℝ) : ℂ)) := by
    intro τ
    have hpair := pair_kernel hs τ
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    show (aRel A τ : ℂ) / Complex.sin (π * (s - Complex.I * (τ : ℂ))) +
      (aRel A (-τ) : ℂ) / Complex.sin (π * (s - Complex.I * ((-τ : ℝ) : ℂ))) = _
    rw [aRel_even, aRel_eq_logAmp_sinh, div_eq_mul_one_div, div_eq_mul_one_div ((logAmp A (Real.sinh (π * τ)) : ℝ) : ℂ),
      ← mul_add, hpair]
    push_cast
    field_simp
    simp only [P]
    ring
  rw [hsplit]
  simp_rw [hpw]
  rw [integral_const_mul]
  unfold lfPoisson
  congr 1
  exact integral_comp_sinh_pi_cplx (fun t => ((logAmp A t : ℝ) : ℂ) / ((t : ℂ) ^ 2 + P ^ 2))

/-- **`ctu:jets` (a)**: `G_{A,4}(z) = exp L_f(P(z))` on `Ω` (`f = log (A(x(t))/A(ξ_*))`). -/
theorem GA4_eq_exp_lfPoisson {A : ℝ → ℝ} (hA : JetAmplitude A) {z : ℂ} (hz : z ∈ halfDisc) :
    GA4 A z = Complex.exp (lfPoisson (logAmp A) (pCoord z)) := by
  unfold GA4
  rw [hbarA_aRel_eq_lfPoisson hA hz]

/-- `Re P(z) > 0` on `Ω`: `P` maps `Ω` into the right half-plane, the domain of `L_f`. -/
lemma re_pCoord_pos {z : ℂ} (hz : z ∈ halfDisc) : 0 < (pCoord z).re := by
  have hs : sInv z ∈ strip := sInv_mem_strip hz
  rw [← sin_pi_sInv hz]
  have h := sin_re' ((π : ℂ) * sInv z)
  have hre : ((π : ℂ) * sInv z).re = π * (sInv z).re := by simp
  have him : 0 < Real.sin (π * (sInv z).re) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1) (by nlinarith [Real.pi_pos, hs.2])
  rw [h, hre]
  exact mul_pos him (Real.cosh_pos _)

end FormalResearch.ModularBootstrap.Mixtures

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.GA4_eq_exp_lfPoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.GA4_eq_exp_lfPoisson

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.hbarA_aRel_eq_lfPoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.hbarA_aRel_eq_lfPoisson
