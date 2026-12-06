module

public import FormalResearch.ModularBootstrap.Mixtures.Source
public import FormalResearch.ModularBootstrap.WeightAxioms.HankelContinuation
public import FormalResearch.ModularBootstrap.Constants

/-!
# The full-line blow-up profile of a common source, and its normalisation

Source: `CFT/modular_bootstrap/paper/blowup_limit.tex`, the definition of `Φ_{c̃}` (`bl:T`) and the
normalisation remark "Why this normalization" (a): with `b = ξ_* + ε ζ`, `ε = c^{-2/3}`, `t = c b²/3`,

  `Φ_{c̃}(ζ) = ε (2 c b / 3) V(t) G(b) / M[g]`  for `b > 0`,  and `Φ_{c̃}(ζ) = 0` for `b ≤ 0`,

where `G(b) = hankelContinuationW w c g b` (equal to `g(t)` for real `b`, `hankelContinuationW_ofReal`).

* `fullLineSrc`: this profile for a `ShiftSource` (the paper's `Φ` on the whole real `ζ`-line, extended by `0`).
* `fullLineSrc_integral_norm`: `∫_ℝ ‖fullLineSrc‖ = 1` exactly (the paper's identity `∫_{b>0}|Φ| = 1`), proved
  by the affine change `b = ξ_* + ε ζ` and the substitution `t = c b²/3` on `(0, ∞)`.

The identification of `fullLineSrc` with the Airy-chart profile `psiS (psiTildeSrc C.src)` (the Langer chart
`virasoroDeltaChart` differs from the linear `b`-chart by `O(ε|ζ|)`) and the full-line clause of `rig:R` (R2) are in
`Mixtures/SourceRigidityLangerShift`, `Mixtures/SourceRigidityFullMeasure` and `Mixtures/SourceRigidityFull`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.WeightAxioms

/-- The full-line blow-up profile `Φ_{c̃}` of a shift source at central charge `c` and test `g`
(`blowup_limit.tex`, `bl:T`): `b = ξ_* + c^{-2/3} s`, `Φ = c^{-2/3} (2 c b/3) V(c b²/3) G(b) / M[g]` for `b > 0`,
and `0` for `b ≤ 0`; `V = cardyV (c/12)`, `M[g] = cardyNorm (c/12) g`. -/
noncomputable def fullLineSrc (src : ShiftSource) (c : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℂ :=
  if 0 < xiStar + c ^ (-(2 / 3 : ℝ)) * s then
    (((c ^ (-(2 / 3 : ℝ)) * (2 * c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) / 3) *
        src.cardyV (c / 12) (c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) ^ 2 / 3)) /
          src.cardyNorm (c / 12) g : ℝ) : ℂ) *
      hankelContinuationW src.w c g ((xiStar + c ^ (-(2 / 3 : ℝ)) * s : ℝ) : ℂ)
  else 0

/-- The real profile in the `b`-variable: `F(b) = (2 c b/3) (|g| V)(c b²/3) / M` on `b > 0`. -/
private noncomputable def fullLineB (src : ShiftSource) (c : ℝ) (g : ℝ → ℝ) (b : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator
    (fun b : ℝ => (2 * c * b / 3) * (|g (c * b ^ 2 / 3)| * src.cardyV (c / 12) (c * b ^ 2 / 3))) b /
      src.cardyNorm (c / 12) g

/-- Pointwise: the norm of the profile is `ε · F(ξ_* + ε s)`. -/
private lemma norm_fullLineSrc_eq (src : ShiftSource) {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : TestClass src (c / 12) g) (hV : ∀ t : ℝ, 0 ≤ t → 0 ≤ src.cardyV (c / 12) t)
    (hM : 0 < src.cardyNorm (c / 12) g) (s : ℝ) :
    ‖fullLineSrc src c g s‖ = c ^ (-(2 / 3 : ℝ)) * fullLineB src c g (xiStar + c ^ (-(2 / 3 : ℝ)) * s) := by
  have hε : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc _
  set b := xiStar + c ^ (-(2 / 3 : ℝ)) * s with hb_def
  unfold fullLineSrc fullLineB
  by_cases hb : 0 < b
  · have hbpos : b ∈ Ioi (0 : ℝ) := hb
    rw [ite_eq_left hb, Set.indicator_of_mem hbpos, hankelContinuationW_ofReal src.hw hc hg.cont hg.int_lift
      hg.fourier_odd b]
    have ht : 0 ≤ c * b ^ 2 / 3 := by positivity
    have hVt := hV _ ht
    have hfac : 0 ≤ c ^ (-(2 / 3 : ℝ)) * (2 * c * b / 3) * src.cardyV (c / 12) (c * b ^ 2 / 3) /
        src.cardyNorm (c / 12) g := by
      apply div_nonneg _ hM.le
      have : 0 ≤ 2 * c * b / 3 := by have := hb; positivity
      exact mul_nonneg (mul_nonneg hε.le this) hVt
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hfac, Real.norm_eq_abs]
    ring
  · rw [ite_eq_right hb, Set.indicator_of_notMem (fun h => hb h), norm_zero]
    simp

/-- **Full-line normalisation of the source profile.** `∫_ℝ ‖Φ_{c̃}‖ = 1` exactly, i.e. the paper's
`∫_{b>0} |Φ_{c̃}| dζ = M[g]/M[g] = 1` (`blowup_limit.tex`, normalisation (a)); the proof is the affine change
`b = ξ_* + ε ζ` followed by `t = c b²/3` on `(0, ∞)`. Hypotheses: a test `g` in `TestClass`, `V ≥ 0` on `[0, ∞)`
and `M[g] > 0`. -/
theorem fullLineSrc_integral_norm (src : ShiftSource) {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : TestClass src (c / 12) g) (hV : ∀ t : ℝ, 0 ≤ t → 0 ≤ src.cardyV (c / 12) t)
    (hM : 0 < src.cardyNorm (c / 12) g) :
    ∫ s : ℝ, ‖fullLineSrc src c g s‖ = 1 := by
  have hε : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc _
  -- (1) the affine change `b = ξ_* + ε s` on the whole line
  have haff : ∫ b : ℝ, fullLineB src c g b =
      c ^ (-(2 / 3 : ℝ)) * ∫ s : ℝ, fullLineB src c g (xiStar + c ^ (-(2 / 3 : ℝ)) * s) := by
    have hf' : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (fun s : ℝ => xiStar + c ^ (-(2 / 3 : ℝ)) * s)
        (c ^ (-(2 / 3 : ℝ))) univ x := by
      intro x _
      have h1 : HasDerivAt (fun s : ℝ => xiStar + c ^ (-(2 / 3 : ℝ)) * s) (c ^ (-(2 / 3 : ℝ))) x := by
        have := ((hasDerivAt_id x).const_mul (c ^ (-(2 / 3 : ℝ)))).const_add xiStar
        simpa using this
      exact h1.hasDerivWithinAt
    have hinj : InjOn (fun s : ℝ => xiStar + c ^ (-(2 / 3 : ℝ)) * s) univ := by
      intro x _ y _ hxy
      simp only at hxy
      exact mul_left_cancel₀ hε.ne' (by linarith)
    have himg : (fun s : ℝ => xiStar + c ^ (-(2 / 3 : ℝ)) * s) '' univ = univ := by
      ext b
      refine ⟨fun _ => trivial, fun _ => ⟨(b - xiStar) / c ^ (-(2 / 3 : ℝ)), trivial, ?_⟩⟩
      field_simp
      ring
    have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hf' hinj
      (fullLineB src c g)
    rw [himg, Measure.restrict_univ] at h
    rw [h, abs_of_pos hε]
    simp only [smul_eq_mul]
    rw [integral_const_mul]
  -- (2) the substitution `t = c b²/3` on `(0, ∞)`
  have hsub : ∫ b : ℝ, fullLineB src c g b = 1 := by
    unfold fullLineB
    rw [integral_div, integral_indicator measurableSet_Ioi]
    have hd : ∀ b ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun b : ℝ => c * b ^ 2 / 3) (2 * c * b / 3) (Ioi 0) b := by
      intro b _
      have := ((hasDerivAt_pow 2 b).const_mul c).div_const 3
      convert this.hasDerivWithinAt using 1
      push_cast
      ring
    have hinj2 : InjOn (fun b : ℝ => c * b ^ 2 / 3) (Ioi 0) := by
      intro x hx y hy hxy
      simp only [mem_Ioi] at hx hy
      simp only at hxy
      have h2 : x ^ 2 = y ^ 2 := by
        have h3 : c * (x ^ 2 - y ^ 2) = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact absurd h4 hc.ne'
        · linarith
      nlinarith [h2, hx, hy]
    have himg2 : (fun b : ℝ => c * b ^ 2 / 3) '' Ioi 0 = Ioi 0 := by
      ext t
      constructor
      · rintro ⟨b, hb, rfl⟩
        simp only [mem_Ioi] at hb ⊢
        positivity
      · intro ht
        simp only [mem_Ioi] at ht
        refine ⟨Real.sqrt (3 * t / c), ?_, ?_⟩
        · simp only [mem_Ioi]
          exact Real.sqrt_pos.mpr (by positivity)
        · simp only
          rw [Real.sq_sqrt (by positivity)]
          field_simp
    have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj2
      (fun t : ℝ => |g t| * src.cardyV (c / 12) t)
    rw [himg2] at hch
    have hcongr : ∫ x in Ioi (0 : ℝ), |2 * c * x / 3| • (|g (c * x ^ 2 / 3)| * src.cardyV (c / 12) (c * x ^ 2 / 3)) =
        ∫ x in Ioi (0 : ℝ), (2 * c * x / 3) * (|g (c * x ^ 2 / 3)| * src.cardyV (c / 12) (c * x ^ 2 / 3)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx' : (0 : ℝ) < x := hx
      simp only [smul_eq_mul]
      rw [abs_of_nonneg (by positivity)]
    rw [hcongr] at hch
    rw [← hch]
    exact div_self hM.ne'
  -- (3) assemble
  have hnorm : (fun s : ℝ => ‖fullLineSrc src c g s‖) =
      fun s : ℝ => c ^ (-(2 / 3 : ℝ)) * fullLineB src c g (xiStar + c ^ (-(2 / 3 : ℝ)) * s) :=
    funext fun s => norm_fullLineSrc_eq src hc hg hV hM s
  rw [hnorm, integral_const_mul]
  linarith [haff, hsub]

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.fullLineSrc_integral_norm' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.fullLineSrc_integral_norm

end FormalResearch.ModularBootstrap.Mixtures
