module

public import FormalResearch.ModularBootstrap.Spin.SpinS4Assembly

/-!
# SPIN-Z: bistrip-continuation helpers for the lattice wider cone

Public copies (names unchanged, in namespace `SpinZ`) of the `private` helper lemmas of
`SpinS4Assembly` that `SpinZWider` needs: the separately-holomorphic identity theorem on
`spinStrip (1/2)^2`, the principal-square-root lemmas, the strip membership of the wider-cone
coordinates `b = sqrt(2 t)/(2 sqrt a)`, agreement of `spinEvalWider` with `spinEvalT` on the quadrant,
and the complex Laguerre functions `lagPsiC`.  They are copied rather than exposed so that
`SpinS4Assembly` and its dependents are not rebuilt.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.LP
open FormalResearch.ModularBootstrap.Duality
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.Special
open FormalResearch.ModularBootstrap.Spin

lemma spinStrip_isOpen (θ : ℝ) : IsOpen (spinStrip θ) := by
  unfold spinStrip
  exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma spinStrip_isPreconnected (θ : ℝ) : IsPreconnected (spinStrip θ) := by
  have heq : spinStrip θ = {b : ℂ | -θ < b.im} ∩ {b : ℂ | b.im < θ} := by
    ext b; simp [spinStrip, abs_lt]
  rw [heq]
  exact ((convex_halfSpace_im_gt (-θ)).inter (convex_halfSpace_im_lt θ)).isPreconnected

lemma spin_sep_holo_eq_on_strip {f g : ℂ → ℂ → ℂ}
    (hfL : ∀ bR ∈ spinStrip (1 / 2), DifferentiableOn ℂ (fun bL => f bL bR) (spinStrip (1 / 2)))
    (hfR : ∀ bL ∈ spinStrip (1 / 2), DifferentiableOn ℂ (fun bR => f bL bR) (spinStrip (1 / 2)))
    (hgL : ∀ bR ∈ spinStrip (1 / 2), DifferentiableOn ℂ (fun bL => g bL bR) (spinStrip (1 / 2)))
    (hgR : ∀ bL ∈ spinStrip (1 / 2), DifferentiableOn ℂ (fun bR => g bL bR) (spinStrip (1 / 2)))
    (hreal : ∀ xL xR : ℝ, f (xL : ℂ) (xR : ℂ) = g (xL : ℂ) (xR : ℂ)) :
    ∀ bL ∈ spinStrip (1 / 2), ∀ bR ∈ spinStrip (1 / 2), f bL bR = g bL bR := by
  have hO := spinStrip_isOpen (1 / 2)
  have hP := spinStrip_isPreconnected (1 / 2)
  have h0_mem : (0 : ℂ) ∈ spinStrip (1 / 2) := by simp [spinStrip]
  have hreal_mem : ∀ x : ℝ, (x : ℂ) ∈ spinStrip (1 / 2) := fun x => by simp [spinStrip]
  have htend : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun x hx => Complex.ofReal_ne_zero.mpr hx
  have hstepL : ∀ xR : ℝ, ∀ bL ∈ spinStrip (1 / 2), f bL (xR : ℂ) = g bL (xR : ℂ) := by
    intro xR bL hbL
    have han : AnalyticOnNhd ℂ (fun z => f z (xR : ℂ) - g z (xR : ℂ)) (spinStrip (1 / 2)) :=
      ((hfL (xR : ℂ) (hreal_mem xR)).sub (hgL (xR : ℂ) (hreal_mem xR))).analyticOnNhd hO
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z (xR : ℂ) - g z (xR : ℂ) = 0 := by
      refine htend.frequently (Filter.Eventually.frequently (eventually_nhdsWithin_of_forall fun x _ => ?_))
      rw [hreal x xR, sub_self]
    exact sub_eq_zero.mp (han.eqOn_zero_of_preconnected_of_frequently_eq_zero hP h0_mem hfreq hbL)
  intro bL hbL bR hbR
  have han : AnalyticOnNhd ℂ (fun z => f bL z - g bL z) (spinStrip (1 / 2)) :=
    ((hfR bL hbL).sub (hgR bL hbL)).analyticOnNhd hO
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f bL z - g bL z = 0 := by
    refine htend.frequently (Filter.Eventually.frequently (eventually_nhdsWithin_of_forall fun x _ => ?_))
    rw [hstepL x bL hbL, sub_self]
  exact sub_eq_zero.mp (han.eqOn_zero_of_preconnected_of_frequently_eq_zero hP h0_mem hfreq hbR)

lemma complex_sqrt_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (r : ℂ) = ((Real.sqrt r : ℝ) : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  have h1 : (‖(r : ℂ)‖ + (r : ℂ).re) / 2 = r := by
    simp [abs_of_nonneg hr]
  have h2 : (‖(r : ℂ)‖ - (r : ℂ).re) / 2 = 0 := by
    simp [abs_of_nonneg hr]
  rw [h1, h2]
  simp

lemma complex_sqrt_ofReal_neg {r : ℝ} (hr : r < 0) :
    Complex.sqrt (r : ℂ) = Complex.I * ((Real.sqrt (-r) : ℝ) : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  have h1 : (‖(r : ℂ)‖ + (r : ℂ).re) / 2 = 0 := by
    simp [abs_of_neg hr]
  have h2 : (‖(r : ℂ)‖ - (r : ℂ).re) / 2 = -r := by
    simp [abs_of_neg hr]; ring
  rw [h1, h2]
  simp; ring

lemma complex_sqrt_ofReal_sq (r : ℝ) : (Complex.sqrt (r : ℂ)) ^ 2 = (r : ℂ) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [complex_sqrt_ofReal_neg hr, mul_pow, Complex.I_sq]
    have hsq : ((Real.sqrt (-r) : ℝ) : ℂ) ^ 2 = ((-r : ℝ) : ℂ) := by
      norm_cast; exact Real.sq_sqrt (by linarith)
    rw [hsq]; push_cast; ring
  · rw [complex_sqrt_ofReal_nonneg hr]
    norm_cast; exact Real.sq_sqrt hr

lemma wider_b_mem_spinStrip {a η t : ℝ} (ha : 0 < a) (_hη0 : 0 ≤ η) (hη1 : η < 1 / 2)
    (ht : -(η * a) ≤ t) :
    Complex.sqrt (2 * (t : ℂ)) / (2 * (Real.sqrt a : ℂ)) ∈ spinStrip (1 / 2) := by
  change |(Complex.sqrt (2 * (t : ℂ)) / (2 * (Real.sqrt a : ℂ))).im| < 1 / 2
  by_cases htnn : 0 ≤ t
  · have h2t : 2 * (t : ℂ) = ((2 * t : ℝ) : ℂ) := by push_cast; rfl
    rw [h2t, complex_sqrt_ofReal_nonneg (by linarith)]
    have him : (((Real.sqrt (2 * t) : ℝ) : ℂ) / (2 * (Real.sqrt a : ℂ))).im = 0 := by
      have hdiv : ((Real.sqrt (2 * t) : ℝ) : ℂ) / (2 * (Real.sqrt a : ℂ)) =
          ((Real.sqrt (2 * t) / (2 * Real.sqrt a) : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv, Complex.ofReal_im]
    rw [him, abs_zero]; norm_num
  · have htlt : t < 0 := not_le.mp htnn
    have h2t : 2 * (t : ℂ) = ((2 * t : ℝ) : ℂ) := by push_cast; rfl
    rw [h2t, complex_sqrt_ofReal_neg (by linarith)]
    have h2t' : -(2 * t) = -2 * t := by ring
    rw [h2t']
    have hdiv : Complex.I * ((Real.sqrt (-2 * t) : ℝ) : ℂ) / (2 * (Real.sqrt a : ℂ)) =
        ((Real.sqrt (-2 * t) / (2 * Real.sqrt a) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hdiv]
    have him : (((Real.sqrt (-2 * t) / (2 * Real.sqrt a) : ℝ) : ℂ) * Complex.I).im =
        Real.sqrt (-2 * t) / (2 * Real.sqrt a) := by
      rw [Complex.mul_I_im, Complex.ofReal_re]
    rw [him, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by positivity))]
    have hsqa : 0 < 2 * Real.sqrt a := by positivity
    rw [div_lt_iff₀ hsqa]
    have hlt_sq : -2 * t < a := by nlinarith
    have hsqrt_lt : Real.sqrt (-2 * t) < Real.sqrt a :=
      Real.sqrt_lt_sqrt (by linarith) hlt_sq
    linarith [Real.sqrt_pos.mpr ha]

lemma spinEvalWider_eq_spinEvalT {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ}
    (hΦ : SpinTestClass a Φ) {p : ℝ × ℝ} (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) :
    spinEvalWider a Φ p = spinEvalT Φ p := by
  have hc25 : 25 ≤ 12 * a + 1 := by linarith
  have ha_pos : 0 < a := by linarith
  have hS24 := spinS24.1 hc25 (θ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨_, _, hagree⟩ := hS24
  have hΦ_alg : SpinTestClass (((12 * a + 1) - 1) / 12) Φ := by
    simpa [show ((12 * a + 1) - 1) / 12 = a by ring] using hΦ
  have hreal_eq := (hagree hΦ_alg).2.2.2.2.1
  set xL : ℝ := Real.sqrt (2 * p.1) / (2 * Real.sqrt a)
  set xR : ℝ := Real.sqrt (2 * p.2) / (2 * Real.sqrt a)
  have hbL : Complex.sqrt (2 * (p.1 : ℂ)) / (2 * (Real.sqrt a : ℂ)) = (xL : ℂ) := by
    have h2 : 2 * (p.1 : ℂ) = ((2 * p.1 : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, complex_sqrt_ofReal_nonneg (by linarith)]
    dsimp [xL]; push_cast; rfl
  have hbR : Complex.sqrt (2 * (p.2 : ℂ)) / (2 * (Real.sqrt a : ℂ)) = (xR : ℂ) := by
    have h2 : 2 * (p.2 : ℂ) = ((2 * p.2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, complex_sqrt_ofReal_nonneg (by linarith)]
    dsimp [xR]; push_cast; rfl
  unfold spinEvalWider
  rw [hbL, hbR]
  have hgc := hreal_eq xL xR
  simp only [show ((12 * a + 1) - 1) / 12 = a by ring] at hgc
  rw [hgc, Complex.ofReal_re]
  unfold spinG spinEvalT
  have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
  have hxL : 2 * Real.sqrt a * xL = Real.sqrt (2 * p.1) := by
    dsimp [xL]; field_simp [hsqa]
  have hxR : 2 * Real.sqrt a * xR = Real.sqrt (2 * p.2) := by
    dsimp [xR]; field_simp [hsqa]
  rw [hxL, hxR]

noncomputable def lagPsiC (w : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-2 * π * z) * (Polynomial.map (algebraMap ℝ ℂ) (lagPoly w k)).eval (4 * π * z)

lemma lagPsiC_differentiable (w : ℝ) (k : ℕ) : Differentiable ℂ (lagPsiC w k) := by
  unfold lagPsiC
  exact ((differentiable_id.const_mul (-2 * π : ℂ)).cexp).mul
    ((Polynomial.differentiable _).comp (differentiable_id.const_mul (4 * π : ℂ)))

lemma lagPsiC_ofReal (w : ℝ) (k : ℕ) (t : ℝ) :
    lagPsiC w k (t : ℂ) = ((lagPsi w k t : ℝ) : ℂ) := by
  unfold lagPsiC lagPsi lagL
  have hexp : Complex.exp (-2 * (π : ℂ) * (t : ℂ)) = ((Real.exp (-2 * π * t) : ℝ) : ℂ) := by
    rw [show (-2 * (π : ℂ) * (t : ℂ)) = ((-2 * π * t : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_exp _).symm
  have hpoly : (Polynomial.map (algebraMap ℝ ℂ) (lagPoly w k)).eval (4 * (π : ℂ) * (t : ℂ)) =
      (((lagPoly w k).eval (4 * π * t) : ℝ) : ℂ) := by
    have h4 : 4 * (π : ℂ) * (t : ℂ) = (algebraMap ℝ ℂ) (4 * π * t) := by
      rw [Complex.coe_algebraMap]; push_cast; ring
    rw [h4, Polynomial.eval_map, Polynomial.eval₂_hom]
    rfl
  rw [hexp, hpoly, Complex.ofReal_mul]
