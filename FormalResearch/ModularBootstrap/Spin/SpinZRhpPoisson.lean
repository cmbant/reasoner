module

public import FormalResearch.ModularBootstrap.PoissonJensen.HalfPlanePoisson

/-!
# SPIN-Z: the folded Poisson formula on the right half-plane (the `zeta`-plane form of `isl:eq-H2`)

Paper II, `spinning_integer_multipliers.tex`, Section `isl:H0`, formula `isl:eq-H2`.  Under the
slit-domain coordinate `zeta_{b_t}` the slit strip `Omega_{b_t}` is folded onto the right half-plane
`{Re zeta > 0}`, the slit and strip edges becoming the imaginary axis `zeta = -i v` (`0 < v < 1`),
`zeta = -i/s` (`0 < s < 1`).  This module proves the half-plane statement:

`rhp_poisson_folded`: `Ghat` continuous and bounded on `{Re zeta >= 0}`, holomorphic on `{Re zeta > 0}`,
real-symmetric (`Ghat (conj zeta) = conj (Ghat zeta)`); then for `xi > 0`
`Re Ghat xi = (2/pi) int_0^1 Re Ghat(-i v) xi/(xi^2 + v^2) dv + (2/pi) int_0^1 Re Ghat(-i/s) xi/(1 + xi^2 s^2) ds`.

It follows from `halfPlane_poisson_re` by the rotation `z = i zeta`, evenness of the boundary values,
and the change of variables `t = 1/s` on `(1, infinity)`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.PoissonJensen

/-- The rotated function `z ↦ Ghat (-i z)` on the upper half-plane. -/
noncomputable def rotG (Ghat : ℂ → ℂ) (z : ℂ) : ℂ := Ghat (-Complex.I * z)

lemma rotG_diffContOnCl {Ghat : ℂ → ℂ} (hc : ContinuousOn Ghat {ζ : ℂ | 0 ≤ ζ.re})
    (hd : DifferentiableOn ℂ Ghat {ζ : ℂ | 0 < ζ.re}) :
    DiffContOnCl ℂ (rotG Ghat) {z : ℂ | 0 < z.im} := by
  have hmap : ∀ z : ℂ, (-Complex.I * z).re = z.im := fun z => by simp
  refine ⟨?_, ?_⟩
  · refine (hd.comp (differentiableOn_const _ |>.mul differentiableOn_id) ?_)
    intro z hz; simpa [hmap] using hz
  · rw [closure_upper]
    refine hc.comp (continuousOn_const.mul continuousOn_id) ?_
    intro z hz; simpa [hmap] using hz

/-- Even boundary values: the Poisson kernel at `i xi` against `Re Ghat(-i t)`. -/
theorem rhp_poisson_line {Ghat : ℂ → ℂ} (hc : ContinuousOn Ghat {ζ : ℂ | 0 ≤ ζ.re})
    (hd : DifferentiableOn ℂ Ghat {ζ : ℂ | 0 < ζ.re}) {C : ℝ}
    (hC : ∀ ζ : ℂ, 0 ≤ ζ.re → ‖Ghat ζ‖ ≤ C) {ξ : ℝ} (hξ : 0 < ξ) :
    (Ghat (ξ : ℂ)).re = ∫ t : ℝ, poissonKernel 0 ξ t * (Ghat (-Complex.I * t)).re := by
  have hG := rotG_diffContOnCl hc hd
  have hb : ∀ z : ℂ, 0 ≤ z.im → ‖rotG Ghat z‖ ≤ C := fun z hz => hC _ (by simpa using hz)
  have hz0 : 0 < ((Complex.I * ξ : ℂ)).im := by simpa using hξ
  have := halfPlane_poisson_re hG hb hz0
  have e0 : rotG Ghat (Complex.I * ξ) = Ghat ξ := by
    unfold rotG; congr 1; rw [← mul_assoc]; simp
  rw [e0] at this
  simpa [rotG] using this


lemma rhp_line_integrand_even {Ghat : ℂ → ℂ}
    (hsymm : ∀ ζ : ℂ, 0 ≤ ζ.re → Ghat (starRingEnd ℂ ζ) = starRingEnd ℂ (Ghat ζ)) (ξ t : ℝ) :
    poissonKernel 0 ξ (-t) * (Ghat (-Complex.I * ((-t : ℝ) : ℂ))).re =
      poissonKernel 0 ξ t * (Ghat (-Complex.I * (t : ℂ))).re := by
  have h1 : poissonKernel 0 ξ (-t) = poissonKernel 0 ξ t := by unfold poissonKernel; ring_nf
  have h2 : (Ghat (-Complex.I * ((-t : ℝ) : ℂ))) = starRingEnd ℂ (Ghat (-Complex.I * (t : ℂ))) := by
    rw [← hsymm (-Complex.I * (t : ℂ)) (by simp)]; congr 1; simp
  rw [h1, h2]; simp

/-- **Folded Poisson formula on the right half-plane** (`isl:eq-H2`, `zeta`-plane form). -/
theorem rhp_poisson_folded {Ghat : ℂ → ℂ} (hc : ContinuousOn Ghat {ζ : ℂ | 0 ≤ ζ.re})
    (hd : DifferentiableOn ℂ Ghat {ζ : ℂ | 0 < ζ.re}) {C : ℝ}
    (hC : ∀ ζ : ℂ, 0 ≤ ζ.re → ‖Ghat ζ‖ ≤ C)
    (hsymm : ∀ ζ : ℂ, 0 ≤ ζ.re → Ghat (starRingEnd ℂ ζ) = starRingEnd ℂ (Ghat ζ)) {ξ : ℝ} (hξ : 0 < ξ) :
    (Ghat (ξ : ℂ)).re =
      2 / π * (∫ v in (0 : ℝ)..1, (Ghat (-Complex.I * (v : ℂ))).re * (ξ / (ξ ^ 2 + v ^ 2))) +
      2 / π * (∫ s in (0 : ℝ)..1, (Ghat (-Complex.I / (s : ℂ))).re * (ξ / (1 + ξ ^ 2 * s ^ 2))) := by
  set g : ℝ → ℝ := fun t => poissonKernel 0 ξ t * (Ghat (-Complex.I * (t : ℂ))).re with hg
  have hline := rhp_poisson_line hc hd hC hξ
  have hgc : Continuous g := by
    have h1 : Continuous (fun t : ℝ => Ghat (-Complex.I * (t : ℂ))) := by
      refine (hc.comp_continuous (continuous_const.mul Complex.continuous_ofReal) ?_)
      intro t; simp
    exact (continuous_poissonKernel _ hξ).mul (Complex.continuous_re.comp h1)
  have hgint : Integrable g := by
    refine Integrable.mono' ((integrable_poissonKernel 0 hξ).mul_const C) hgc.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [hg]; simp only
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_nonneg hξ.le t)]
    refine mul_le_mul_of_nonneg_left ?_ (poissonKernel_nonneg hξ.le t)
    exact (Complex.abs_re_le_norm _).trans (hC _ (by simp))
  have hgeven : ∀ t, g (-t) = g t := fun t => rhp_line_integrand_even hsymm ξ t
  have hall : ∫ t, g t = 2 * ∫ t in Ioi (0 : ℝ), g t := by
    rw [← integral_comp_abs (f := g)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show g t = g |t|
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hgeven]
  have hsplit : ∫ t in Ioi (0 : ℝ), g t = (∫ t in Ioc (0 : ℝ) 1, g t) + ∫ t in Ioi (1 : ℝ), g t := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi hgint.integrableOn hgint.integrableOn,
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  have himg : (fun s : ℝ => s⁻¹) '' Ioo (0 : ℝ) 1 = Ioi 1 := by
    ext y
    constructor
    · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
      exact (one_lt_inv₀ h0).mpr h1
    · intro hy
      have hy0 : 0 < y := lt_trans zero_lt_one hy
      exact ⟨y⁻¹, ⟨inv_pos.mpr hy0, inv_lt_one_of_one_lt₀ hy⟩, inv_inv y⟩
  have hchg : ∫ t in Ioi (1 : ℝ), g t = ∫ s in Ioo (0 : ℝ) 1, |-(s ^ 2)⁻¹| • g (s⁻¹) := by
    rw [← himg]
    refine integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun x hx => ?_)
      (fun x _ y _ h => inv_injective h) g
    exact (hasDerivAt_inv (ne_of_gt hx.1)).hasDerivWithinAt
  have hA : ∫ t in Ioc (0 : ℝ) 1, g t =
      1 / π * ∫ v in (0 : ℝ)..1, (Ghat (-Complex.I * (v : ℂ))).re * (ξ / (ξ ^ 2 + v ^ 2)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
    simp only [hg, poissonKernel]
    have : (v - 0) ^ 2 + ξ ^ 2 = ξ ^ 2 + v ^ 2 := by ring
    rw [this]; field_simp
  have hB : ∫ s in Ioo (0 : ℝ) 1, |-(s ^ 2)⁻¹| • g (s⁻¹) =
      1 / π * ∫ s in (0 : ℝ)..1, (Ghat (-Complex.I / (s : ℂ))).re * (ξ / (1 + ξ ^ 2 * s ^ 2)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hs0 : 0 < s := hs.1
    have e : (-Complex.I * ((s⁻¹ : ℝ) : ℂ)) = -Complex.I / (s : ℂ) := by
      push_cast; ring
    simp only [hg, poissonKernel, smul_eq_mul, e]
    rw [abs_neg, abs_of_pos (by positivity)]
    have hs' : s ≠ 0 := hs0.ne'
    have hp : π ≠ 0 := Real.pi_pos.ne'
    have h3 : ((s⁻¹ - 0) ^ 2 + ξ ^ 2) = (1 + ξ ^ 2 * s ^ 2) / s ^ 2 := by field_simp; ring
    rw [h3]; field_simp
  rw [hline, hall, hsplit, hchg, hA, hB]
  ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.rhp_poisson_folded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.rhp_poisson_folded

end FormalResearch.ModularBootstrap.Spin.SpinZ
