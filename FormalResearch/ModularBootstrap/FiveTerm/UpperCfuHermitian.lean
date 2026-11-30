module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuAmplitude
public import FormalResearch.Complex.ConjSymmetry
public import FormalResearch.Complex.EvenOddSplit

/-!
# Reflection symmetry `b ↦ -conj b` of the pieces of the upper amplitude

C11 (2), `cts:regI-vdC`, line 966: `A(-b̄) = i · conj A(b)` for `A = upperAmp δ F k` on the edge
`Im b = 1/2`, where `F` is Hermitian (`F(-b̄) = conj F(b)`). The pieces are: `φ_y(-b̄) = conj φ_y(b)`,
`ΔΦ_δ(-b̄) = conj ΔΦ_δ(b)` (direct from the integral definitions), `EeExt δ (-b̄) = conj EeExt δ b`
(even, real on `ℝ`, holomorphic on a symmetric strip), `(-b̄)^{1/2} = i conj (b^{1/2})` and
`1 + ε_H(-z̄) = conj (1 + ε_H(z))`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
open FormalResearch.ConjSymmetry

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip
open FormalResearch.ModularBootstrap.Upper.Hankel

lemma sinh_neg_conj_arg (c : ℝ) (z : ℂ) :
    Complex.sinh (c * (-starRingEnd ℂ z)) = -starRingEnd ℂ (Complex.sinh (c * z)) := by
  rw [mul_neg, Complex.sinh_neg, ← Complex.sinh_conj, map_mul, Complex.conj_ofReal]

lemma phiYDeriv_neg_conj (y : ℝ) (z : ℂ) :
    phiYDeriv y (-starRingEnd ℂ z) = -starRingEnd ℂ (phiYDeriv y z) := by
  unfold phiYDeriv
  have e1 : Complex.sinh (π * (-starRingEnd ℂ z - y)) = -starRingEnd ℂ (Complex.sinh (π * (z + y))) := by
    rw [show (π : ℂ) * (-starRingEnd ℂ z - y) = π * (-starRingEnd ℂ (z + y)) by
      rw [map_add, Complex.conj_ofReal]; ring]
    exact sinh_neg_conj_arg π (z + y)
  have e2 : Complex.sinh (π * (-starRingEnd ℂ z + y)) = -starRingEnd ℂ (Complex.sinh (π * (z - y))) := by
    rw [show (π : ℂ) * (-starRingEnd ℂ z + y) = π * (-starRingEnd ℂ (z - y)) by
      rw [map_sub, Complex.conj_ofReal]; ring]
    exact sinh_neg_conj_arg π (z - y)
  rw [show -starRingEnd ℂ z - ((y : ℝ) : ℂ) = -starRingEnd ℂ z - y from rfl, e1, e2]
  simp only [map_mul, map_add, Complex.conj_ofReal, one_div, map_inv₀, inv_neg]
  ring

/-- `φ_y(-b̄) = conj φ_y(b)` for real `y`. -/
lemma phiY_neg_conj (y : ℝ) (b : ℂ) : phiY y (-starRingEnd ℂ b) = starRingEnd ℂ (phiY y b) := by
  unfold phiY
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  have hz : Complex.I / 2 + (t : ℂ) * (-starRingEnd ℂ b - Complex.I / 2) =
      -starRingEnd ℂ (Complex.I / 2 + (t : ℂ) * (b - Complex.I / 2)) := by
    simp only [map_add, map_mul, map_sub, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  rw [hz, phiYDeriv_neg_conj]
  simp only [map_mul, map_sub, map_div₀, Complex.conj_I, map_ofNat]
  ring

/-- `ΔΦ_δ(-b̄) = conj ΔΦ_δ(b)`. -/
lemma DeltaPhi_neg_conj (δ : ℝ) (b : ℂ) :
    DeltaPhi δ (-starRingEnd ℂ b) = starRingEnd ℂ (DeltaPhi δ b) := by
  unfold DeltaPhi
  rw [map_mul, ← integral_conj]
  congr 1
  · simp
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [phiY_neg_conj, map_mul, Complex.conj_ofReal]

private lemma conj_cpow_neg_half {u : ℂ} (hu : u ∈ slitPlane) :
    (starRingEnd ℂ u) ^ (-(1 / 2 : ℂ)) = starRingEnd ℂ (u ^ (-(1 / 2 : ℂ))) := by
  have h12 : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
    rw [map_neg, map_div₀, map_one, map_ofNat]
  have h := Complex.conj_cpow u (-(1 / 2 : ℂ)) (Complex.mem_slitPlane_iff_arg.mp hu).1
  rwa [h12] at h

/-- `R(conj w) = conj R(w)` for `Re w ≥ 0`. -/
lemma hankelR_conj {w : ℂ} (hw : 0 ≤ w.re) : hankelR (starRingEnd ℂ w) = starRingEnd ℂ (hankelR w) := by
  unfold hankelR
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have hslit : (1 + (t : ℂ) / (2 * w)) ∈ slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have := re_div_two_mul_nonneg hw ht0.le
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hslit_t : (t : ℂ) ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ht0))
  have e1 := conj_cpow_neg_half hslit
  have e2 := conj_cpow_neg_half hslit_t
  rw [Complex.conj_ofReal] at e2
  have e3 : starRingEnd ℂ (Complex.exp (-(t : ℂ))) = Complex.exp (-(t : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  have e4 : (1 + (t : ℂ) / (2 * starRingEnd ℂ w)) = starRingEnd ℂ (1 + (t : ℂ) / (2 * w)) := by
    simp only [map_add, map_one, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
  rw [map_mul, map_mul, ← e1, e3, e4, ← e2]

/-- `1 + ε_H(-z̄) = conj (1 + ε_H(z))` for `Im z > 0`. -/
lemma one_add_hankelEps_neg_conj {z : ℂ} (hz : 0 < z.im) :
    1 + hankelEps (-starRingEnd ℂ z) = starRingEnd ℂ (1 + hankelEps z) := by
  unfold hankelEps
  have hw : 0 ≤ (-Complex.I * z).re := by simpa using hz.le
  have h1 : -Complex.I * (-starRingEnd ℂ z) = starRingEnd ℂ (-Complex.I * z) := by
    simp only [map_mul, map_neg, Complex.conj_I]; ring
  rw [h1, hankelR_conj hw]
  simp only [map_add, map_one, map_div₀, map_sub, Complex.conj_ofReal]

private lemma convex_imStrip (c : ℝ) : Convex ℝ {b : ℂ | |b.im| < c} := by
  have : {b : ℂ | |b.im| < c} = Complex.imLm ⁻¹' (Ioo (-c) c) := by
    ext b; simp [abs_lt]
  rw [this]
  exact (convex_Ioo (-c) c).linear_preimage _

/-- `EeExt δ (conj b) = conj (EeExt δ b)` on its strip: real on `ℝ` and holomorphic on a symmetric connected set. -/
theorem EeExt_conj {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) {b : ℂ}
    (hb : |b.im| < 1 / 2 + etaDelta δ) : EeExt δ (starRingEnd ℂ b) = starRingEnd ℂ (EeExt δ b) := by
  set S : Set ℂ := {b : ℂ | |b.im| < 1 / 2 + etaDelta δ} with hS
  have hSo : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have heta : 0 < etaDelta δ := (etaDelta_mem hδ0 (by linarith)).1
  have h0 : (0 : ℂ) ∈ S := by
    change |(0 : ℂ).im| < 1 / 2 + etaDelta δ
    simp only [Complex.zero_im, abs_zero]; linarith
  have hd := differentiableOn_EeExt hδ0 hδ1
  have hsymm : ∀ b ∈ S, starRingEnd ℂ b ∈ S := fun b hb => by simpa [hS] using hb
  have hg : DifferentiableOn ℂ (fun w => starRingEnd ℂ (EeExt δ (starRingEnd ℂ w))) S := by
    intro u hu
    refine (differentiableAt_conj_conj (g := EeExt δ) ?_).differentiableWithinAt
    exact hd.differentiableAt (hSo.mem_nhds (hsymm u hu))
  have heq := eqOn_of_eq_on_real (convex_imStrip _).isPreconnected hSo h0 hd hg
    (fun x _ => by
      have him := (EeExt_real_pos hδ0 (by linarith) x).2
      simp only [Complex.conj_ofReal]
      exact (Complex.conj_eq_iff_im.mpr him).symm)
  have := heq (hsymm b hb)
  simp only [Complex.conj_conj] at this
  rw [this]

/-- `EeExt δ (-conj b) = conj (EeExt δ b)`. -/
theorem EeExt_neg_conj {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) {b : ℂ}
    (hb : |b.im| < 1 / 2 + etaDelta δ) : EeExt δ (-starRingEnd ℂ b) = starRingEnd ℂ (EeExt δ b) := by
  rw [EeExt_neg hδ0 (by linarith), EeExt_conj hδ0 hδ1 hb]

/-- C11 (2), line 966: the reflection law `A(-b̄) = i · conj A(b)` of the Region-I amplitude at a point of the
upper half plane in the strip of `EeExt δ`, for a comb remainder with `F(-b̄) = conj F(b)` there, and real `k > 0`. -/
theorem upperAmp_neg_conj {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) {F : ℂ → ℂ} {k : ℝ} (hk0 : 0 < k) {b : ℂ}
    (hb0 : 0 < b.im) (hb : |b.im| < 1 / 2 + etaDelta δ)
    (hF : F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) :
    upperAmp δ F k (-starRingEnd ℂ b) = Complex.I * starRingEnd ℂ (upperAmp δ F k b) := by
  unfold upperAmp
  have hk : (k : ℂ) * (-starRingEnd ℂ b) = -starRingEnd ℂ ((k : ℂ) * b) := by
    rw [map_mul, Complex.conj_ofReal]; ring
  have hkim : 0 < ((k : ℂ) * b).im := by
    rw [Complex.im_ofReal_mul]; exact mul_pos hk0 hb0
  rw [hk, one_add_hankelEps_neg_conj hkim, EeExt_neg_conj hδ0 hδ1 hb, neg_conj_cpow_half hb0,
    DeltaPhi_neg_conj, phiY_neg_conj, hF]
  simp only [map_mul, map_add, map_sub, map_div₀, map_ofNat, ← Complex.exp_conj, map_one]
  ring

private lemma eq_mul_cpow_half_of {w X Y : ℂ} (hw : w ≠ 0) (h : X * w ^ (-(1 / 2 : ℂ)) = Y) :
    X = Y * w ^ (1 / 2 : ℂ) := by
  rw [← h, mul_assoc, ← Complex.cpow_add _ _ hw]
  norm_num

/-- The Hermitian symmetry on the real segment: if `B` satisfies the real-segment identity of
`upperCfu_amplitude_factor` (with `σ > 0`, a Hermitian `F`, and `V` real with real derivative), then
`B(-x) = conj B(x)`. -/
theorem amplitude_real_hermitian {δ k ψ a σ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) (hk0 : 0 < k)
    (hσ : 0 < σ) {F B : ℂ → ℂ}
    (hFh : ∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b))
    (hid : ∀ s : ℝ, (s : ℂ) ∈ ball (0 : ℂ) r →
      B s * ((s : ℂ) + σ * Complex.I) ^ (-(1 / 2 : ℂ)) =
        starRingEnd ℂ (upperAmp δ F k (virV s (a : ℂ) + Complex.I / 2)) *
          deriv (fun t => virV t (a : ℂ)) s * Complex.exp (-(Complex.I * ψ * s)))
    (hV : ∀ s : ℝ, (s : ℂ) ∈ ball (0 : ℂ) r →
      ‖virV s (a : ℂ)‖ < 1 / 32 ∧ (virV s (a : ℂ)).im = 0 ∧
        (deriv (fun t => virV t (a : ℂ)) s).im = 0)
    {x : ℝ} (hx : (x : ℂ) ∈ ball (0 : ℂ) r) : B (-(x : ℂ)) = starRingEnd ℂ (B x) := by
  have hxn : ((-x : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, norm_neg, ← Complex.norm_real]
    exact mem_ball_zero_iff.mp hx
  obtain ⟨hVn, hVim, hDim⟩ := hV x hx
  have hid1 := hid x hx
  have hid2 := hid (-x) hxn
  push_cast at hid2
  set V := virV (x : ℂ) (a : ℂ) with hVdef
  set D := deriv (fun t => virV t (a : ℂ)) (x : ℂ) with hDdef
  have hVc : starRingEnd ℂ V = V := Complex.conj_eq_iff_im.mpr hVim
  have hDc : starRingEnd ℂ D = D := Complex.conj_eq_iff_im.mpr hDim
  have hVneg : virV (-(x : ℂ)) (a : ℂ) = -V := virV_neg _ _
  have hDneg : deriv (fun t => virV t (a : ℂ)) (-(x : ℂ)) = D := by
    have h1 : deriv (fun t : ℂ => virV (-t) (a : ℂ)) (x : ℂ) =
        -deriv (fun t => virV t (a : ℂ)) (-(x : ℂ)) :=
      deriv_comp_neg (f := fun t => virV t (a : ℂ)) (x := (x : ℂ))
    have h2 : (fun t : ℂ => virV (-t) (a : ℂ)) = -(fun t => virV t (a : ℂ)) :=
      funext fun t => virV_neg _ _
    rw [h2, deriv.neg] at h1
    exact (neg_inj.mp h1).symm
  rw [hVneg, hDneg] at hid2
  set b : ℂ := V + Complex.I / 2 with hb
  have hbim : b.im = 1 / 2 := by simp [hb, hVim]
  have hbneg : -V + Complex.I / 2 = -starRingEnd ℂ b := by
    simp only [hb, map_add, hVc, Complex.conj_I, map_div₀, map_ofNat]; ring
  have hη : 0 < etaDelta δ := (etaDelta_mem hδ0 (by linarith)).1
  have hbball : b ∈ ball (Complex.I / 2) (1 / 32) := by
    rw [mem_ball_iff_norm, hb, add_sub_cancel_right]; exact hVn
  have hA := upperAmp_neg_conj hδ0 hδ1 hk0 (F := F) (b := b) (by rw [hbim]; norm_num)
    (by rw [hbim, abs_of_pos (by norm_num)]; linarith) (hFh b hbball)
  rw [hbneg, hA] at hid2
  have hu : ((x : ℂ) + σ * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hB1 := eq_mul_cpow_half_of hu hid1
  have hu' : -(x : ℂ) + σ * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hB2 := eq_mul_cpow_half_of hu' hid2
  have hneg : -(x : ℂ) + σ * Complex.I = -starRingEnd ℂ ((x : ℂ) + σ * Complex.I) := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hB2, hneg, neg_conj_cpow_half (by simpa using hσ), hB1]
  simp only [map_mul, Complex.conj_conj, hDc, Complex.conj_I]
  have hex : starRingEnd ℂ (Complex.exp (-(Complex.I * ψ * x))) = Complex.exp (-(Complex.I * ψ * -(x : ℂ))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hex]
  linear_combination (-(upperAmp δ F k b * D * Complex.exp (-(Complex.I * ψ * -(x : ℂ))) *
    starRingEnd ℂ (((x : ℂ) + σ * Complex.I) ^ (1 / 2 : ℂ)))) * Complex.I_mul_I

private lemma convex_ball_preconnected (r : ℝ) : IsPreconnected (ball (0 : ℂ) r) :=
  (convex_ball (0 : ℂ) r).isPreconnected

/-- C11 (2), `cts:regI-vdC`, lines 966-975 (Step 1, complete): the Region-I amplitude factor of
`upperCfu_amplitude_factor` is Hermitian, `B(-s̄) = conj B(s)`, hence `B(s) = B_e(s²) + i s B_o(s²)` with `B_e`, `B_o`
holomorphic on `ball 0 (r²)`, real on real arguments, `‖B_e‖ ≤ K` there and `‖B_o‖ ≤ K/ρ` on `‖q‖ ≤ ρ²`
(`0 < ρ < r`, `K = C e^{M+Ψ r}`): this is the input form of `upperCfu_secant`.

Scope: the comb remainder `F` is assumed Hermitian on the disc, `F(-b̄) = conj F(b)` (not part of `E2`; it is a
property of the concrete comb and its normalised logarithm `F(i/2) = 0`, not derived here). The phase `ψ` is an
arbitrary real number: the identification `ψ = ψ^up_δ(a)` is a separate step. -/
theorem upperCfu_amplitude_split :
    ∃ r m δ₀ C : ℝ, 0 < r ∧ 0 < m ∧ 0 < δ₀ ∧ 0 < C ∧
      ∀ (a δ k ψ M Ψ : ℝ) (F : ℂ → ℂ), |a| < r → 0 < δ → δ < δ₀ → etaDelta δ < m * r → 0 < k →
        |ψ| ≤ Ψ → DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), F (-starRingEnd ℂ b) = starRingEnd ℂ (F b)) →
        let σ := sigmaDelta δ a
        0 < σ ∧ ∃ B Be Bo : ℂ → ℂ, DifferentiableOn ℂ B (ball (0 : ℂ) r) ∧
          DifferentiableOn ℂ Be (ball (0 : ℂ) (r ^ 2)) ∧ DifferentiableOn ℂ Bo (ball (0 : ℂ) (r ^ 2)) ∧
          (∀ s ∈ ball (0 : ℂ) r, B (-starRingEnd ℂ s) = starRingEnd ℂ (B s)) ∧
          (∀ s : ℂ, B s = Be (s ^ 2) + Complex.I * s * Bo (s ^ 2)) ∧
          (∀ q ∈ ball (0 : ℂ) (r ^ 2), Be (starRingEnd ℂ q) = starRingEnd ℂ (Be q)) ∧
          (∀ q ∈ ball (0 : ℂ) (r ^ 2), Bo (starRingEnd ℂ q) = starRingEnd ℂ (Bo q)) ∧
          (∀ q ∈ ball (0 : ℂ) (r ^ 2), ‖Be q‖ ≤ C * Real.exp (M + Ψ * r)) ∧
          (∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ q : ℂ, ‖q‖ ≤ ρ ^ 2 → ‖Bo q‖ ≤ C * Real.exp (M + Ψ * r) / ρ) ∧
          ∀ s : ℝ, (s : ℂ) ∈ ball (0 : ℂ) r →
            B s * ((s : ℂ) + σ * Complex.I) ^ (-(1 / 2 : ℂ)) =
              starRingEnd ℂ (upperAmp δ F k (virV s (a : ℂ) + Complex.I / 2)) *
                deriv (fun t => virV t (a : ℂ)) s * Complex.exp (-(Complex.I * ψ * s)) := by
  obtain ⟨r, m, δ₀, C, hr, hm, hδ₀, hC, hfac⟩ := upperCfu_amplitude_factor
  refine ⟨r, m, min δ₀ (1 / 20), C, hr, hm, lt_min hδ₀ (by norm_num), hC, ?_⟩
  intro a δ k ψ M Ψ F ha hδ hδδ hη hk hψ hFd hFb hFh σ
  obtain ⟨hσ, B, hBd, hBb, hid, hV⟩ :=
    hfac a δ k ψ M Ψ F ha hδ (hδδ.trans_le (min_le_left _ _)) hη hk hψ hFd hFb
  have hδ10 : δ < 1 / 10 := by
    have := hδδ.trans_le (min_le_right _ _)
    linarith
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) r → B (-(x : ℂ)) = starRingEnd ℂ (B x) := fun x hx =>
    amplitude_real_hermitian hδ hδ10 hk hσ hFh hid hV hx
  have hSo : IsOpen (ball (0 : ℂ) r) := isOpen_ball
  have hg : DifferentiableOn ℂ (fun w => starRingEnd ℂ (B (-starRingEnd ℂ w))) (ball (0 : ℂ) r) := by
    intro u hu
    have hmem : -starRingEnd ℂ u ∈ ball (0 : ℂ) r := by simpa using hu
    have hB : DifferentiableAt ℂ B (-starRingEnd ℂ u) := hBd.differentiableAt (hSo.mem_nhds hmem)
    have h1 : DifferentiableAt ℂ (fun w => B (-w)) (starRingEnd ℂ u) :=
      DifferentiableAt.comp (g := B) (f := fun w : ℂ => -w) (starRingEnd ℂ u) hB differentiableAt_id.neg
    exact (differentiableAt_conj_conj h1).differentiableWithinAt
  have heq := eqOn_of_eq_on_real (convex_ball_preconnected r) hSo (mem_ball_self hr) hBd hg
    (fun x hx => by
      simp only [Complex.conj_ofReal]
      rw [hreal x hx, Complex.conj_conj])
  have hH : ∀ s ∈ ball (0 : ℂ) r, B (-starRingEnd ℂ s) = starRingEnd ℂ (B s) := by
    intro s hs
    have hs' : -starRingEnd ℂ s ∈ ball (0 : ℂ) r := by simpa using hs
    have := heq hs'
    simp only [map_neg, Complex.conj_conj, neg_neg] at this
    rw [this]
  obtain ⟨E, O, hEd, hOd, hsplit, hEc, hOc, hEb, hOb⟩ :=
    EvenOddSplit.exists_even_odd_split_real hr hBd hH hBb
  exact ⟨hσ, B, E, O, hBd, hEd, hOd, hH, hsplit, hEc, hOc, hEb, hOb, hid⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.EeExt_neg_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EeExt_neg_conj

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperAmp_neg_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperAmp_neg_conj

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.amplitude_real_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms amplitude_real_hermitian

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_amplitude_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_amplitude_split

end FormalResearch.ModularBootstrap.FiveTerm
