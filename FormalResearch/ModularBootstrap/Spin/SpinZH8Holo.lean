module

public import FormalResearch.ModularBootstrap.Spin.SpinZH8Kernel

/-!
# SPIN-Z: strip holomorphy of the 8-point differences (route 2.1d, `spinnotes:L0b`(2))

Paper II, `spinning_integer_liouville.tex`, Lemma L.0b(2).  For `Phi` in the test class `SpinTestClass a`
(`Phi-hat = -Phi`, `M_2[Phi] < infinity`), `N >= 1`, `M, j in N`, the Fourier form of the 8-point difference

  `H^{(8,N,M)}_{Phi,j}(b) = -int Phi(s) [K_N(b,j;s_L) K_N(b,0;s_R) - K_N(b,j+M;s_L) K_N(b,M;s_R)] ds`

(`h8F`; the paper obtains it from `H^{(8,N,M)}_{Phi,j} = [(1-S_L^N)(1-S_R^N)(1-S_L^M S_R^M)Phi](2ab^2+j, 2ab^2)`
by `Phi-hat = -Phi`) is holomorphic on the open strip `|Im b| < 1/2` (`spinZ_H8_strip`, part (1)), bounded on the closed
strip by `2 (4a + 8 pi^2)^2 N^2 M_2[Phi]` (part (2), the `C_a N^2 M_2` bound of L.0b(2)), and even (part (3)).

Proof of (1): the integrand is entire in `b` (`h8K_differentiable`), dominated on each ball of radius `r = (1/2 - |Im b_0|)/2`
about `b_0` by an integrable multiple of `|Phi| V_1 V_1` (`h8Integrand_norm_le`, Cauchy's estimate
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` on the closed strip), so the parametric integral is differentiable
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`); the derivative is measurable in the parameter by
`measurable_deriv_with_param`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- Integrand of the Fourier form of `H^{(8,N,M)}_{Phi,j}`: `Phi(s) [K_N(b,j;s_L) K_N(b,0;s_R) - K_N(b,j+M;s_L) K_N(b,M;s_R)]`. -/
noncomputable def h8Integrand (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N M j : ℕ) (b : ℂ) (p : ℝ × ℝ) : ℂ :=
  (Φ p : ℂ) * (h8K a N j p.1 b * h8K a N 0 p.2 b - h8K a N (j + M) p.1 b * h8K a N M p.2 b)

/-- The Fourier form of the 8-point difference: `H^{(8,N,M)}_{Phi,j}(b) = -int Phi [K K - K K]`.
This is taken as the definition here. Its identification with the shift form of `eq:L2`,
`[(1 - S_L^N)(1 - S_R^N)(1 - S_L^M S_R^M) Phi](2ab^2 + j, 2ab^2)` (the paper's `Phi-hat = -Phi` step), is not
proved in Lean. -/
noncomputable def h8F (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N M j : ℕ) (b : ℂ) : ℂ :=
  -(∫ p : ℝ × ℝ, h8Integrand a Φ N M j b p)

/-- Composition of the joint continuity of `h8K` with continuous `s(x)`, `b(x)`. -/
lemma continuous_h8K_comp {X : Type*} [TopologicalSpace X] {a : ℝ} {N k : ℕ} {s : X → ℝ}
    {b : X → ℂ} (hs : Continuous s) (hb : Continuous b) :
    Continuous fun x => h8K a N k (s x) (b x) := by
  have h := (h8K_continuous a N k).comp (hs.prodMk hb)
  exact h

/-- Joint continuity of `(p, b) |-> h8Integrand b p` for continuous `Phi`. -/
lemma h8Integrand_continuous_uncurry {a : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : Continuous Φ) (N M j : ℕ) :
    Continuous fun q : (ℝ × ℝ) × ℂ => h8Integrand a Φ N M j q.2 q.1 := by
  have h1 : Continuous fun q : (ℝ × ℝ) × ℂ => h8K a N j q.1.1 q.2 :=
    continuous_h8K_comp (s := fun q : (ℝ × ℝ) × ℂ => q.1.1) (b := fun q => q.2) (by fun_prop) (by fun_prop)
  have h2 : Continuous fun q : (ℝ × ℝ) × ℂ => h8K a N 0 q.1.2 q.2 :=
    continuous_h8K_comp (s := fun q : (ℝ × ℝ) × ℂ => q.1.2) (b := fun q => q.2) (by fun_prop) (by fun_prop)
  have h3 : Continuous fun q : (ℝ × ℝ) × ℂ => h8K a N (j + M) q.1.1 q.2 :=
    continuous_h8K_comp (s := fun q : (ℝ × ℝ) × ℂ => q.1.1) (b := fun q => q.2) (by fun_prop) (by fun_prop)
  have h4 : Continuous fun q : (ℝ × ℝ) × ℂ => h8K a N M q.1.2 q.2 :=
    continuous_h8K_comp (s := fun q : (ℝ × ℝ) × ℂ => q.1.2) (b := fun q => q.2) (by fun_prop) (by fun_prop)
  have hΦc : Continuous fun q : (ℝ × ℝ) × ℂ => (Φ q.1 : ℂ) :=
    Complex.continuous_ofReal.comp (hΦ.comp continuous_fst)
  unfold h8Integrand
  exact hΦc.mul ((h1.mul h2).sub (h3.mul h4))

/-- Pointwise domination: `|h8Integrand b p| <= 2 (C N)^2 |Phi p| V_1(p_1) V_1(p_2)` on the closed strip,
`C = 4 a + 8 pi^2`. -/
lemma h8Integrand_norm_le {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (N M j : ℕ) (hN : 1 ≤ N) {b : ℂ}
    (hb : |b.im| ≤ 1 / 2) (p : ℝ × ℝ) :
    ‖h8Integrand a Φ N M j b p‖ ≤
      2 * ((4 * a + 8 * π ^ 2) * N) ^ 2 * (|Φ p| * spinV1 a p.1 * spinV1 a p.2) := by
  set C : ℝ := (4 * a + 8 * π ^ 2) * N with hC
  have hC0 : 0 ≤ C := mul_nonneg (add_nonneg (by linarith) (by positivity)) (Nat.cast_nonneg N)
  have hV1 := spinV1_nonneg ha p.1
  have hV2 := spinV1_nonneg ha p.2
  have hA1 := h8K_norm_le_V1 ha hN j p.1 hb
  have hA2 := h8K_norm_le_V1 ha hN 0 p.2 hb
  have hA3 := h8K_norm_le_V1 ha hN (j + M) p.1 hb
  have hA4 := h8K_norm_le_V1 ha hN M p.2 hb
  rw [← hC] at hA1 hA2 hA3 hA4
  have hsum : ‖h8K a N j p.1 b * h8K a N 0 p.2 b - h8K a N (j + M) p.1 b * h8K a N M p.2 b‖ ≤
      2 * C ^ 2 * (spinV1 a p.1 * spinV1 a p.2) := by
    calc ‖h8K a N j p.1 b * h8K a N 0 p.2 b - h8K a N (j + M) p.1 b * h8K a N M p.2 b‖
        ≤ ‖h8K a N j p.1 b * h8K a N 0 p.2 b‖ + ‖h8K a N (j + M) p.1 b * h8K a N M p.2 b‖ :=
          norm_sub_le _ _
      _ = ‖h8K a N j p.1 b‖ * ‖h8K a N 0 p.2 b‖ + ‖h8K a N (j + M) p.1 b‖ * ‖h8K a N M p.2 b‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ (C * spinV1 a p.1) * (C * spinV1 a p.2) + (C * spinV1 a p.1) * (C * spinV1 a p.2) := by
          gcongr
      _ = 2 * C ^ 2 * (spinV1 a p.1 * spinV1 a p.2) := by ring
  unfold h8Integrand
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |Φ p| * ‖h8K a N j p.1 b * h8K a N 0 p.2 b - h8K a N (j + M) p.1 b * h8K a N M p.2 b‖
      ≤ |Φ p| * (2 * C ^ 2 * (spinV1 a p.1 * spinV1 a p.2)) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 2 * C ^ 2 * (|Φ p| * spinV1 a p.1 * spinV1 a p.2) := by ring

/-- Each integrand is entire in `b`. -/
lemma h8Integrand_differentiable (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N M j : ℕ) (p : ℝ × ℝ) :
    Differentiable ℂ fun b => h8Integrand a Φ N M j b p := by
  unfold h8Integrand
  exact (differentiable_const _).mul
    (((h8K_differentiable a N j p.1).mul (h8K_differentiable a N 0 p.2)).sub
      ((h8K_differentiable a N (j + M) p.1).mul (h8K_differentiable a N M p.2)))

/-- Continuity in `p` of the integrand at a fixed `b`. -/
lemma h8Integrand_continuous_param {a : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : Continuous Φ) (N M j : ℕ) (b : ℂ) :
    Continuous fun p : ℝ × ℝ => h8Integrand a Φ N M j b p := by
  have hU := h8Integrand_continuous_uncurry (a := a) hΦ N M j
  have h := hU.comp (continuous_id.prodMk (continuous_const (y := b)))
  exact h

/-- Points of the closed sphere of radius `r = (1/2 - |Im x_0|)/2` about `x` with `x` in the ball about `x_0`
stay in the closed strip `|Im z| <= 1/2`. -/
lemma im_le_of_mem_sphere {x₀ x z : ℂ} {r : ℝ} (hr : r = (1 / 2 - |x₀.im|) / 2)
    (hx : x ∈ Metric.ball x₀ r) (hz : z ∈ Metric.sphere x r) : |z.im| ≤ 1 / 2 := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have h1 : |z.im - x.im| ≤ r := by
    have := Complex.abs_im_le_norm (z - x)
    rw [Complex.sub_im] at this
    exact this.trans hz.le
  have h2 : |x.im - x₀.im| ≤ ‖x - x₀‖ := by
    have := Complex.abs_im_le_norm (x - x₀)
    rw [Complex.sub_im] at this
    exact this
  have h3 : |z.im| - |x.im| ≤ |z.im - x.im| := abs_sub_abs_le_abs_sub _ _
  have h4 : |x.im| - |x₀.im| ≤ |x.im - x₀.im| := abs_sub_abs_le_abs_sub _ _
  linarith only [h1, h2, h3, h4, hx, hr]

/-- Holomorphy of the parametric integral `b |-> int h8Integrand b p` at a point of the open strip:
dominated differentiation under the integral, with the Cauchy estimate for the derivative on a ball. -/
lemma h8Integral_hasDerivAt {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    {N : ℕ} (hN : 1 ≤ N) (M j : ℕ) {x₀ : ℂ} (hx₀ : |x₀.im| < 1 / 2) :
    HasDerivAt (fun b => ∫ p : ℝ × ℝ, h8Integrand a Φ N M j b p)
      (∫ p : ℝ × ℝ, deriv (fun b => h8Integrand a Φ N M j b p) x₀) x₀ := by
  set r : ℝ := (1 / 2 - |x₀.im|) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun p => h8Integrand a Φ N M j x p) volume :=
    Filter.Eventually.of_forall fun x => (h8Integrand_continuous_param hΦ.cont N M j x).aestronglyMeasurable
  have hF_int : Integrable (fun p => h8Integrand a Φ N M j x₀ p) := by
    refine Integrable.mono' (hΦ.int_M2.const_mul (2 * ((4 * a + 8 * π ^ 2) * N) ^ 2))
      (h8Integrand_continuous_param hΦ.cont N M j x₀).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    exact h8Integrand_norm_le ha N M j hN hx₀.le p
  have hF'_meas : AEStronglyMeasurable (fun p => deriv (fun b => h8Integrand a Φ N M j b p) x₀) volume := by
    have hf : Continuous (Function.uncurry fun (p : ℝ × ℝ) (b : ℂ) => h8Integrand a Φ N M j b p) :=
      h8Integrand_continuous_uncurry hΦ.cont N M j
    have hm := measurable_deriv_with_param hf
    have h2 : Measurable fun p : ℝ × ℝ => deriv (fun b => h8Integrand a Φ N M j b p) x₀ :=
      hm.comp (measurable_id.prodMk measurable_const)
    exact h2.aestronglyMeasurable
  have hbound : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ∀ x ∈ Metric.ball x₀ r,
      ‖deriv (fun b => h8Integrand a Φ N M j b p) x‖ ≤
        (2 * ((4 * a + 8 * π ^ 2) * N) ^ 2 / r) * (|Φ p| * spinV1 a p.1 * spinV1 a p.2) := by
    refine Filter.Eventually.of_forall fun p x hx => ?_
    have hsph : ∀ z ∈ Metric.sphere x r,
        ‖h8Integrand a Φ N M j z p‖ ≤ 2 * ((4 * a + 8 * π ^ 2) * N) ^ 2 * (|Φ p| * spinV1 a p.1 * spinV1 a p.2) :=
      fun z hz => h8Integrand_norm_le ha N M j hN (im_le_of_mem_sphere hr hx hz) p
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0
      (h8Integrand_differentiable a Φ N M j p).diffContOnCl hsph
    calc ‖deriv (fun b => h8Integrand a Φ N M j b p) x‖
        ≤ 2 * ((4 * a + 8 * π ^ 2) * N) ^ 2 * (|Φ p| * spinV1 a p.1 * spinV1 a p.2) / r := hc
      _ = (2 * ((4 * a + 8 * π ^ 2) * N) ^ 2 / r) * (|Φ p| * spinV1 a p.1 * spinV1 a p.2) := by ring
  have hdiff : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ∀ x ∈ Metric.ball x₀ r,
      HasDerivAt (fun b => h8Integrand a Φ N M j b p)
        (deriv (fun b => h8Integrand a Φ N M j b p) x) x :=
    Filter.Eventually.of_forall fun p x _ => (h8Integrand_differentiable a Φ N M j p x).hasDerivAt
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun b p => h8Integrand a Φ N M j b p) (x₀ := x₀) (s := Metric.ball x₀ r)
    (F' := fun b p => deriv (fun b' => h8Integrand a Φ N M j b' p) b)
    (bound := fun p => (2 * ((4 * a + 8 * π ^ 2) * N) ^ 2 / r) * (|Φ p| * spinV1 a p.1 * spinV1 a p.2))
    (Metric.ball_mem_nhds x₀ hr0) hF_meas hF_int hF'_meas hbound
    (hΦ.int_M2.const_mul _) hdiff
  exact hd.2

/-- **Headline (route 2.1d, `spinnotes:L0b`(2)).** For `a >= 2`, `Phi` in the test class `SpinTestClass a`,
`N >= 1`, `M, j in N`: `H^{(8,N,M)}_{Phi,j}` (`h8F`, the Fourier form) is
(1) holomorphic on the open strip `|Im b| < 1/2`;
(2) bounded on the closed strip by `2 (4a + 8 pi^2)^2 N^2 M_2[Phi]` (`C_a N^2 M_2`, `M_2 = spinM2`);
(3) even: `H(-b) = H(b)`.
The Fourier-odd condition `Phi-hat = -Phi` enters through `SpinTestClass` (the identification of `H` with the
8-point difference of `Phi` is the definition of `h8F`, as in the paper). -/
theorem spinZ_H8_strip {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {N : ℕ}
    (hN : 1 ≤ N) (M j : ℕ) :
    DifferentiableOn ℂ (h8F a Φ N M j) (spinStrip (1 / 2)) ∧
    (∀ b : ℂ, |b.im| ≤ 1 / 2 →
      ‖h8F a Φ N M j b‖ ≤ 2 * ((4 * a + 8 * π ^ 2) * N) ^ 2 * spinM2 a Φ) ∧
    (∀ b : ℂ, h8F a Φ N M j (-b) = h8F a Φ N M j b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x₀ hx₀
    have hx : |x₀.im| < 1 / 2 := hx₀
    exact ((h8Integral_hasDerivAt ha hΦ hN M j hx).neg.differentiableAt).differentiableWithinAt
  · intro b hb
    unfold h8F
    rw [norm_neg]
    have hint := norm_integral_le_of_norm_le (hΦ.int_M2.const_mul (2 * ((4 * a + 8 * π ^ 2) * N) ^ 2))
      (Filter.Eventually.of_forall fun p => h8Integrand_norm_le ha N M j hN hb p)
    rw [integral_const_mul] at hint
    exact hint
  · intro b
    simp only [h8F, h8Integrand, h8K_neg]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_H8_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_H8_strip

/-- `cosSqrt` commutes with complex conjugation: `cosSqrt(conj z) = conj(cosSqrt z)` (`cos` has real Taylor
coefficients, `Complex.cos_conj`). -/
lemma cosSqrt_conj (z : ℂ) : cosSqrt (starRingEnd ℂ z) = starRingEnd ℂ (cosSqrt z) := by
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r ^ 2 = z := ⟨z ^ ((2 : ℂ)⁻¹), Complex.cpow_ofNat_inv_pow _ 2⟩
  rw [← hr, map_pow, cosSqrt_sq, cosSqrt_sq, Complex.cos_conj]

/-- `chiC` at real `t` commutes with conjugation of `A` (`C_c(A,t) = cos((4 pi/c) sqrt(A t))` with real `c`, `t`). -/
lemma chiC_conj_real (c : ℝ) (A : ℂ) (t : ℝ) :
    chiC c (starRingEnd ℂ A) (t : ℂ) = starRingEnd ℂ (chiC c A (t : ℂ)) := by
  rw [chiC_eq_cosSqrt, chiC_eq_cosSqrt, ← cosSqrt_conj]
  congr 1
  simp only [map_mul, map_pow, Complex.conj_ofReal]

/-- `h8K` commutes with conjugation of `b` (`K_N` depends on `b` through `2 a b^2 + k`, with real `a`, `s`). -/
lemma h8K_conj (a : ℝ) (N k : ℕ) (s : ℝ) (b : ℂ) :
    h8K a N k s (starRingEnd ℂ b) = starRingEnd ℂ (h8K a N k s b) := by
  unfold h8K
  have e1 : 2 * (a : ℂ) * (starRingEnd ℂ b) ^ 2 + (k : ℂ) =
      starRingEnd ℂ (2 * (a : ℂ) * b ^ 2 + (k : ℂ)) := by
    simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, map_natCast, map_ofNat]
  have e2 : 2 * (a : ℂ) * (starRingEnd ℂ b) ^ 2 + (k : ℂ) + (N : ℂ) =
      starRingEnd ℂ (2 * (a : ℂ) * b ^ 2 + (k : ℂ) + (N : ℂ)) := by
    simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, map_natCast, map_ofNat]
  rw [map_sub, e2, e1, chiC_conj_real, chiC_conj_real]

/-- The Fourier integrand commutes with conjugation of `b` for real `Phi`. -/
lemma h8Integrand_conj (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N M j : ℕ) (b : ℂ) (p : ℝ × ℝ) :
    h8Integrand a Φ N M j (starRingEnd ℂ b) p = starRingEnd ℂ (h8Integrand a Φ N M j b p) := by
  simp only [h8Integrand, map_mul, map_sub, Complex.conj_ofReal, h8K_conj]

/-- **Real symmetry of `H^{(8,N,M)}_{Phi,j}` (route 2.1d, `spinnotes:L0b`(2)).** For real `Phi`,
`h8F(conj b) = conj(h8F b)` for every `b`. -/
theorem h8F_conj (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N M j : ℕ) (b : ℂ) :
    h8F a Φ N M j (starRingEnd ℂ b) = starRingEnd ℂ (h8F a Φ N M j b) := by
  unfold h8F
  simp only [h8Integrand_conj]
  rw [integral_conj, map_neg]

/-- **Continuity of `H^{(8,N,M)}_{Phi,j}` on the closed strip (route 2.1d).** For `Phi` in the test class,
`N >= 1`, `a >= 2`, `h8F` is continuous on `{b : |Im b| <= 1/2}`: the integrand is dominated there
(`h8Integrand_norm_le`) by an integrable function of `p` and is continuous in `b`, so
`continuousOn_of_dominated` applies. -/
theorem h8F_continuousOn_strip {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) {N : ℕ}
    (hN : 1 ≤ N) (M j : ℕ) :
    ContinuousOn (h8F a Φ N M j) {b : ℂ | |b.im| ≤ 1 / 2} := by
  unfold h8F
  refine ContinuousOn.neg ?_
  refine continuousOn_of_dominated
    (F := fun (b : ℂ) (p : ℝ × ℝ) => h8Integrand a Φ N M j b p)
    (bound := fun p : ℝ × ℝ => 2 * ((4 * a + 8 * π ^ 2) * N) ^ 2 * (|Φ p| * spinV1 a p.1 * spinV1 a p.2))
    ?_ ?_ (hΦ.int_M2.const_mul (2 * ((4 * a + 8 * π ^ 2) * N) ^ 2)) ?_
  · intro b _
    exact (h8Integrand_continuous_param hΦ.cont N M j b).aestronglyMeasurable
  · intro b hb
    exact Filter.Eventually.of_forall fun p => h8Integrand_norm_le ha N M j hN hb p
  · exact Filter.Eventually.of_forall fun p =>
      (h8Integrand_differentiable a Φ N M j p).continuous.continuousOn

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.h8F_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.h8F_conj

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.h8F_continuousOn_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.h8F_continuousOn_strip

end FormalResearch.ModularBootstrap.Spin.SpinZ
