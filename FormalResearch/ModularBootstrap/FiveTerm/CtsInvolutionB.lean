module

public import FormalResearch.ModularBootstrap.FiveTerm.CtsInvolutionStatement

/-!
# `cts:involution` (2) in the paper's `b`-form (`cts:R-id`)

`constant_term_slit_strip.tex`, Lemma C3 (2): `G_outer(σ z)/G_outer(z) = R(z)` with
`R(z) = (2√2)⁻¹ (-b(σ z)²/b(z)²)^{1/4} z^{1/2}(1+z)^{7/2}(1-z)^{-1/2}`, `b(z)² = (π⁻¹ arccosh w(z))²`.

Here `w(z) = √2 (1 - z²)/(1 + z²)` (`wC`; on `z = iy` this is `√2 (1+y²)/(1-y²)`), and the single-valued
function `w ↦ (arccosh w)²` on `ℂ ∖ (-∞,-1]` is `bSqW w = 2 (w-1) S((w-1)/2)²`, `S = sInt` the Schwarz
integral (`arccosh w = 2 arsinh √((w-1)/2)`, `arsinh(t)² = t² S(t²)²`); `bSqW_real` checks it equals the real
`(arccosh w)²` for `w > 1`.  `bSq z = π⁻² bSqW (wC z)`.

* `wC_sigma`: `w(σ z) = 2√2 z/(1+z²)`; `wC_sq`: `w² = 1 + u`.
* `bSqW_eq_of_re_pos`: for `Re w > 0`, `bSqW w = (w²-1) S(w²-1)²` (identity theorem from the real case).
* `neg_bSq_sigma`: `-b(σ z)² = qHat(z)² b(z)²` on `Ω`; `bSq_ne_zero`: `b²` vanishes on `Ω` only at `z₀`,
  and `bSq_simple_zero`: simply there.
* `cts_involution_paper`: the paper's `R` with the fourth root `Q` (any continuous fourth root of the
  quotient, positive on `(0,1)`; it is `qHat^{1/2}`).

All results are proved unconditionally.
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.CtOuter

namespace FormalResearch.ModularBootstrap.FiveTerm

/-- `w(z) = √2 (1 - z²)/(1 + z²)`, so that `w² = 1 + u(z)`. -/
noncomputable def wC (z : ℂ) : ℂ := ((√2 : ℝ) : ℂ) * ((1 - z ^ 2) / (1 + z ^ 2))

/-- The single-valued `(arccosh w)²` on `ℂ ∖ (-∞,-1]`: `2 (w-1) S((w-1)/2)²`. -/
noncomputable def bSqW (w : ℂ) : ℂ := 2 * (w - 1) * sInt ((w - 1) / 2) ^ 2

/-- `b(z)² = (π⁻¹ arccosh w(z))²`. -/
noncomputable def bSq (z : ℂ) : ℂ := (π : ℂ)⁻¹ ^ 2 * bSqW (wC z)

private lemma sqrt2_sq_C : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma wC_sq {z : ℂ} (hz : 1 + z ^ 2 ≠ 0) : wC z ^ 2 = 1 + uC z := by
  rw [one_add_uC hz]; unfold wC; rw [mul_pow, sqrt2_sq_C]

lemma re_wC_pos {z : ℂ} (hz : z ∈ halfDisc) : 0 < (wC z).re := by
  unfold wC
  have h := re_one_sub_sq_div_pos hz.1 (one_add_sq_ne_zero_of_halfDisc hz)
  rw [Complex.re_ofReal_mul]; exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) h

lemma wC_sigma {z : ℂ} (hz : z ∈ halfDisc) : wC (sigmaHD z) = mC z := by
  have h1 : 1 + z ^ 2 ≠ 0 := one_add_sq_ne_zero_of_halfDisc hz
  have h2 : 1 + z ≠ 0 := one_add_ne_zero hz.2
  have h3 : 1 + sigmaHD z ^ 2 ≠ 0 := one_add_sq_ne_zero_of_halfDisc (sigmaHD_mem hz)
  unfold wC mC sigmaHD at *
  have e1 : 1 + ((1 - z) / (1 + z)) ^ 2 = 2 * (1 + z ^ 2) / (1 + z) ^ 2 := by field_simp; ring
  have e2 : 1 - ((1 - z) / (1 + z)) ^ 2 = 4 * z / (1 + z) ^ 2 := by field_simp; ring
  rw [e1, e2]
  have : (2 : ℂ) * (1 + z ^ 2) / (1 + z) ^ 2 ≠ 0 := by
    exact div_ne_zero (mul_ne_zero two_ne_zero h1) (pow_ne_zero 2 h2)
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := sqrt2_sq_C
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
  field_simp
  ring

/-! ### The identity `bSqW w = (w²-1) S(w²-1)²` for `Re w > 0` -/

lemma sInt_zero : sInt 0 = 1 := by simp [sInt]

private lemma bSqW_dom {w : ℂ} (hw : 0 < w.re) : (w - 1) / 2 ∈ sDom := by
  rintro ⟨-, h⟩
  simp at h
  linarith only [h, hw]

private lemma sq_sub_one_dom {w : ℂ} (hw : 0 < w.re) : w ^ 2 - 1 ∈ sDom := by
  rintro ⟨h1, h2⟩
  exact not_sq_nonpos hw ⟨by simpa using h1, by simp at h2; linarith only [h2]⟩

lemma differentiableAt_bSqW {w : ℂ} (hw : (w - 1) / 2 ∈ sDom) : DifferentiableAt ℂ bSqW w := by
  unfold bSqW
  have h : DifferentiableAt ℂ sInt ((w - 1) / 2) :=
    differentiableOn_sInt.differentiableAt (isOpen_sDom.mem_nhds hw)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => sInt ((w - 1) / 2)) w :=
    DifferentiableAt.comp (g := sInt) (f := fun w : ℂ => (w - 1) / 2) w h (by fun_prop)
  exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => 2 * (w - 1)) w).mul (h2.pow 2)

private lemma bSqW_real_eq {w : ℝ} (hw : 1 < w) :
    bSqW (w : ℂ) = (((w : ℂ) ^ 2 - 1) * sInt ((w : ℂ) ^ 2 - 1) ^ 2) := by
  have hc : 0 < (w - 1) / 2 := by linarith
  have hw2 : 0 < w ^ 2 - 1 := by nlinarith
  have e1 : ((w : ℂ) - 1) / 2 = (((w - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (w : ℂ) ^ 2 - 1 = ((w ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
  unfold bSqW
  rw [e1, e2, sInt_pos_real hc, sInt_pos_real hw2]
  set c : ℝ := (w - 1) / 2 with hcdef
  have hsc : 0 < √c := Real.sqrt_pos.mpr hc
  have hsw : 0 < √(w ^ 2 - 1) := Real.sqrt_pos.mpr hw2
  have hkey : Real.arsinh (√(w ^ 2 - 1)) = 2 * Real.arsinh (√c) := by
    have h1 : Real.sinh (Real.arsinh (√c)) = √c := Real.sinh_arsinh _
    have h2 : Real.cosh (Real.arsinh (√c)) = √(1 + c) := by
      rw [Real.cosh_arsinh, Real.sq_sqrt hc.le]
    have h3 : √(w ^ 2 - 1) = Real.sinh (2 * Real.arsinh (√c)) := by
      rw [Real.sinh_two_mul, h1, h2]
      have : w ^ 2 - 1 = (2 * √c * √(1 + c)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt (by linarith)]
        rw [hcdef]; ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [h3, Real.arsinh_sinh]
  have hcw : w - 1 = 2 * c := by rw [hcdef]; ring
  rw [hkey]
  have hq : √c ^ 2 = c := Real.sq_sqrt hc.le
  have hq2 : √(w ^ 2 - 1) ^ 2 = w ^ 2 - 1 := Real.sq_sqrt hw2.le
  have hne : (w ^ 2 - 1) ≠ 0 := hw2.ne'
  have hcne : c ≠ 0 := hc.ne'
  have : (2 * ((w : ℝ) - 1) * (Real.arsinh (√c) / √c) ^ 2 : ℝ) =
      (w ^ 2 - 1) * (2 * Real.arsinh (√c) / √(w ^ 2 - 1)) ^ 2 := by
    rw [div_pow, div_pow, hq, hq2, hcw]
    field_simp
  exact_mod_cast this

lemma bSqW_eq_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    bSqW w = (w ^ 2 - 1) * sInt (w ^ 2 - 1) ^ 2 := by
  set RH : Set ℂ := {w : ℂ | 0 < w.re} with hRH
  have hopen : IsOpen RH := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ RH := convex_halfSpace_re_gt 0
  have hf : AnalyticOnNhd ℂ bSqW RH := by
    refine DifferentiableOn.analyticOnNhd (fun x hx => ?_) hopen
    exact (differentiableAt_bSqW (bSqW_dom hx)).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (fun w : ℂ => (w ^ 2 - 1) * sInt (w ^ 2 - 1) ^ 2) RH := by
    refine DifferentiableOn.analyticOnNhd (fun x hx => ?_) hopen
    have h : DifferentiableAt ℂ sInt (x ^ 2 - 1) :=
      differentiableOn_sInt.differentiableAt (isOpen_sDom.mem_nhds (sq_sub_one_dom hx))
    have h2 : DifferentiableAt ℂ (fun w : ℂ => sInt (w ^ 2 - 1)) x :=
      DifferentiableAt.comp (g := sInt) (f := fun w : ℂ => w ^ 2 - 1) x h (by fun_prop)
    exact ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w ^ 2 - 1) x).mul (h2.pow 2)).differentiableWithinAt
  have h2mem : (2 : ℂ) ∈ RH := by simp [hRH]
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), bSqW z = (z ^ 2 - 1) * sInt (z ^ 2 - 1) ^ 2 := by
    have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 2 _ (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        intro h; exact hx (by simp only [mem_singleton_iff] at h ⊢; exact_mod_cast h)
    have h2 : ∀ᶠ x : ℝ in 𝓝[≠] (2 : ℝ), bSqW (x : ℂ) = ((x : ℂ) ^ 2 - 1) * sInt ((x : ℂ) ^ 2 - 1) ^ 2 := by
      have : ∀ᶠ x in 𝓝 (2 : ℝ), 1 < x := lt_mem_nhds (by norm_num)
      filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds this] with x hx using bSqW_real_eq hx
    refine Filter.Tendsto.frequently (p := fun z : ℂ => bSqW z = (z ^ 2 - 1) * sInt (z ^ 2 - 1) ^ 2) h1 ?_
    exact h2.frequently
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hconv.isPreconnected h2mem hfreq hw

/-- For real `w > 1`, `bSqW w = (arccosh w)²`. -/
lemma bSqW_real {w : ℝ} (hw : 1 < w) :
    bSqW (w : ℂ) = (((Real.log (w + √(w ^ 2 - 1))) ^ 2 : ℝ) : ℂ) := by
  have hlog : Real.log (w + √(w ^ 2 - 1)) = Real.arsinh (√(w ^ 2 - 1)) := by
    unfold Real.arsinh
    have hw2 : 0 ≤ w ^ 2 - 1 := by nlinarith
    rw [Real.sq_sqrt hw2, show 1 + (w ^ 2 - 1) = w ^ 2 by ring, Real.sqrt_sq (by linarith)]
    rw [add_comm]
  rw [hlog]

  have hw2 : 0 < w ^ 2 - 1 := by nlinarith
  rw [bSqW_real_eq hw]
  have e2 : (w : ℂ) ^ 2 - 1 = ((w ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e2, sInt_pos_real hw2]
  have hsw : 0 < √(w ^ 2 - 1) := Real.sqrt_pos.mpr hw2
  have hq2 : √(w ^ 2 - 1) ^ 2 = w ^ 2 - 1 := Real.sq_sqrt hw2.le
  have : (w ^ 2 - 1) * (Real.arsinh (√(w ^ 2 - 1)) / √(w ^ 2 - 1)) ^ 2 =
      Real.arsinh (√(w ^ 2 - 1)) ^ 2 := by
    rw [div_pow, hq2]; field_simp
  exact_mod_cast this


/-! ### The identity `-b(σ z)² = qHat(z)² b(z)²` -/

lemma bSq_eq_u {z : ℂ} (hz : z ∈ halfDisc) :
    bSq z = (π : ℂ)⁻¹ ^ 2 * (uC z * sInt (uC z) ^ 2) := by
  unfold bSq
  rw [bSqW_eq_of_re_pos (re_wC_pos hz), wC_sq (one_add_sq_ne_zero_of_halfDisc hz)]
  ring_nf

lemma uC_sigmaHD {z : ℂ} (hz : z ∈ halfDisc) : uC (sigmaHD z) = -uC z :=
  uC_sigma (one_add_sq_ne_zero_of_halfDisc hz) (one_add_ne_zero hz.2)

/-- `-b(σ z)² = qHat(z)² b(z)²` on `Ω`. -/
theorem neg_bSq_sigma {z : ℂ} (hz : z ∈ halfDisc) :
    -bSq (sigmaHD z) = qHat z ^ 2 * bSq z := by
  rw [bSq_eq_u (sigmaHD_mem hz), bSq_eq_u hz, uC_sigmaHD hz]
  have hu : sInt (uC z) ≠ 0 := sInt_ne_zero (uC_mem_sHatDom hz).1
  have hq : qHat z = sInt (-uC z) / sInt (uC z) := rfl
  rw [hq, div_pow]
  field_simp

/-- `z₀ = √2 - 1`. -/
noncomputable def z0C : ℂ := ((√2 - 1 : ℝ) : ℂ)

lemma z0C_mem : z0C ∈ halfDisc := by
  have h1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : √2 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · unfold z0C; rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  · unfold z0C; simp only [Complex.ofReal_re]; linarith

private lemma wC_z0 : wC z0C = 1 := by
  have hs := sqrt2_sq_C
  have hne := one_add_sq_ne_zero_of_halfDisc z0C_mem
  unfold wC
  rw [mul_div_assoc', div_eq_one_iff_eq hne]
  unfold z0C at hne ⊢
  push_cast
  linear_combination (1 - ((√2 : ℝ) : ℂ)) * hs


/-! ### Holomorphy and the simple zero at `z₀` -/

lemma differentiableOn_bSq : DifferentiableOn ℂ bSq halfDisc := by
  intro z hz
  have h1 : 1 + z ^ 2 ≠ 0 := one_add_sq_ne_zero_of_halfDisc hz
  have hw : DifferentiableAt ℂ wC z := by
    unfold wC
    exact (differentiableAt_const _).mul (DifferentiableAt.div (by fun_prop) (by fun_prop) h1)
  have hb : DifferentiableAt ℂ bSqW (wC z) :=
    differentiableAt_bSqW (bSqW_dom (re_wC_pos hz))
  exact ((differentiableAt_const _).mul (hb.comp z hw)).differentiableWithinAt

lemma bSq_z0 : bSq z0C = 0 := by
  unfold bSq bSqW; rw [wC_z0]; simp

lemma bSq_eq_zero {z : ℂ} (hz : z ∈ halfDisc) (h : bSq z = 0) : z = z0C := by
  have hs := sqrt2_sq_C
  rw [bSq_eq_u hz] at h
  have hpi : (π : ℂ)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
  have hu : sInt (uC z) ≠ 0 := sInt_ne_zero (uC_mem_sHatDom hz).1
  have hu0 : uC z = 0 := by
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hpi
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd (pow_eq_zero_iff (two_ne_zero)|>.1 h) hu
  have h1 : 1 + z ^ 2 ≠ 0 := one_add_sq_ne_zero_of_halfDisc hz
  have hpoly : 1 - 6 * z ^ 2 + z ^ 4 = 0 := by
    unfold uC at hu0
    rcases div_eq_zero_iff.1 hu0 with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) h1
  have hfac : (z ^ 2 - (3 - 2 * ((√2 : ℝ) : ℂ))) * (z ^ 2 - (3 + 2 * ((√2 : ℝ) : ℂ))) = 0 := by
    linear_combination hpoly + (-4) * hs
  rcases mul_eq_zero.1 hfac with h | h
  · have h' : (z - z0C) * (z + z0C) = 0 := by
      unfold z0C; push_cast
      linear_combination h + (-1) * hs
    rcases mul_eq_zero.1 h' with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      have e : z = -z0C := eq_neg_of_add_eq_zero_left h
      have := z0C_mem.2
      have h2 := hz.2
      rw [e] at h2; simp at h2; linarith
  · exfalso
    have hn : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz.1 (by norm_num)
    have e : z ^ 2 = ((3 + 2 * √2 : ℝ) : ℂ) := by push_cast; linear_combination h
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hn
    have := Real.sqrt_nonneg 2
    linarith

lemma bSq_ne_zero {z : ℂ} (hz : z ∈ halfDisc) (hne : z ≠ z0C) : bSq z ≠ 0 :=
  fun h => hne (bSq_eq_zero hz h)

/-- `b²` has a simple zero at `z₀`. -/
lemma bSq_simple_zero : ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt bSq c z0C := by
  have hs := sqrt2_sq_C
  have hz := z0C_mem
  have h1 : 1 + z0C ^ 2 ≠ 0 := one_add_sq_ne_zero_of_halfDisc hz
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hz0 : z0C ≠ 0 := fun h => by have := hz.2; rw [h] at this; simp at this
  have hq : HasDerivAt (fun z : ℂ => (1 - z ^ 2) / (1 + z ^ 2))
      ((-(2 * z0C) * (1 + z0C ^ 2) - (1 - z0C ^ 2) * (2 * z0C)) / (1 + z0C ^ 2) ^ 2) z0C := by
    have a : HasDerivAt (fun z : ℂ => 1 - z ^ 2) (-(2 * z0C)) z0C := by
      simpa using ((hasDerivAt_pow 2 z0C).const_sub 1)
    have b : HasDerivAt (fun z : ℂ => 1 + z ^ 2) (2 * z0C) z0C := by
      simpa using ((hasDerivAt_pow 2 z0C).const_add 1)
    exact a.div b h1
  have hw : HasDerivAt wC (((√2 : ℝ) : ℂ) *
      ((-(2 * z0C) * (1 + z0C ^ 2) - (1 - z0C ^ 2) * (2 * z0C)) / (1 + z0C ^ 2) ^ 2)) z0C :=
    hq.const_mul _
  set w' := ((√2 : ℝ) : ℂ) *
      ((-(2 * z0C) * (1 + z0C ^ 2) - (1 - z0C ^ 2) * (2 * z0C)) / (1 + z0C ^ 2) ^ 2) with hw'
  have hw'ne : w' ≠ 0 := by
    rw [hw']
    refine mul_ne_zero hs0 (div_ne_zero ?_ (pow_ne_zero 2 h1))
    have : -(2 * z0C) * (1 + z0C ^ 2) - (1 - z0C ^ 2) * (2 * z0C) = -4 * z0C := by ring
    rw [this]; exact mul_ne_zero (by norm_num) hz0
  have hdiff : DifferentiableAt ℂ (fun z => sInt ((wC z - 1) / 2) ^ 2) z0C := by
    have h : DifferentiableAt ℂ sInt ((wC z0C - 1) / 2) :=
      differentiableOn_sInt.differentiableAt (isOpen_sDom.mem_nhds (bSqW_dom (re_wC_pos hz)))
    have hd : DifferentiableAt ℂ (fun z => (wC z - 1) / 2) z0C := (hw.differentiableAt.sub_const 1).div_const 2
    exact (DifferentiableAt.comp (g := sInt) (f := fun z => (wC z - 1) / 2) z0C h hd).pow 2
  have hg' := hdiff.hasDerivAt
  generalize deriv (fun z => sInt ((wC z - 1) / 2) ^ 2) z0C = g' at hg'
  have hg1 : HasDerivAt (fun z => 2 * (wC z - 1)) (2 * w') z0C := (hw.sub_const 1).const_mul 2
  have hprod := (hg1.mul hg').const_mul ((π : ℂ)⁻¹ ^ 2)
  have hfun : bSq = fun z => (π : ℂ)⁻¹ ^ 2 * ((fun z => 2 * (wC z - 1)) z * (fun z => sInt ((wC z - 1) / 2) ^ 2) z) := by
    funext z; unfold bSq bSqW; ring
  refine ⟨(π : ℂ)⁻¹ ^ 2 * (2 * w' * sInt ((wC z0C - 1) / 2) ^ 2 + 2 * (wC z0C - 1) * g'), ?_, ?_⟩
  · rw [wC_z0]
    have : ((1 : ℂ) - 1) / 2 = 0 := by norm_num
    rw [this, sInt_zero]
    simp only [sub_self, mul_zero, zero_mul, add_zero, one_pow, mul_one]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)))
      (mul_ne_zero two_ne_zero hw'ne)
  · rw [hfun]; exact hprod


/-! ### The fourth root `Q` -/

lemma ofReal_mem_halfDisc {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : (x : ℂ) ∈ halfDisc := by
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  · simpa using hx.1

/-- On `(0,1)`, `qHat` is real and positive. -/
lemma qHat_real_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ p : ℝ, 0 < p ∧ qHat (x : ℂ) = p := by
  have hm := ofReal_mem_halfDisc hx
  have hc := qHat_conj hm
  rw [Complex.conj_ofReal] at hc
  have him : (qHat (x : ℂ)).im = 0 := by
    have := congrArg Complex.im hc
    simp at this; linarith
  have hre : 0 < (qHat (x : ℂ)).re := by
    rcases Complex.mem_slitPlane_iff.1 (qHat_mem_slit hm) with h | h
    · exact h
    · exact absurd him h
  exact ⟨(qHat (x : ℂ)).re, hre, Complex.ext (by simp) (by simpa using him)⟩

lemma qHat_sqrt_pow_four (z : ℂ) (hz : z ∈ halfDisc) :
    ((qHat z) ^ (1 / 2 : ℂ)) ^ 4 = qHat z ^ 2 := by
  have h0 := qHat_ne_zero hz
  rw [← Complex.cpow_nat_mul]
  norm_num [Complex.cpow_two]

lemma exists_Q :
    ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q halfDisc ∧
      (∀ z ∈ halfDisc, z ≠ z0C → Q z ^ 4 = -bSq (sigmaHD z) / bSq z) ∧
      (∀ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → ∃ q : ℝ, 0 < q ∧ Q x = q) := by
  refine ⟨fun z => qHat z ^ (1 / 2 : ℂ), ?_, ?_, ?_⟩
  · intro z hz
    exact (((differentiableOn_qHat z hz).differentiableAt (isOpen_halfDisc.mem_nhds hz)).cpow_const
      (qHat_mem_slit hz)).differentiableWithinAt
  · intro z hz hne
    simp only
    rw [qHat_sqrt_pow_four z hz, neg_bSq_sigma hz, mul_div_assoc,
      div_self (bSq_ne_zero hz hne), mul_one]
  · intro x hx
    obtain ⟨p, hp, hq⟩ := qHat_real_pos hx
    refine ⟨p ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hp _, ?_⟩
    simp only
    rw [hq, Complex.ofReal_cpow hp.le]; norm_num

/-- Any continuous fourth root `Q` of `-b(σ z)²/b(z)²`, positive at one point of `(0,1)` other than `z₀`,
is `qHat^{1/2}`. -/
theorem Q_eq_sqrt_qHat {Q : ℂ → ℂ} (hQ : ContinuousOn Q halfDisc)
    (h4 : ∀ z ∈ halfDisc, z ≠ z0C → Q z ^ 4 = -bSq (sigmaHD z) / bSq z)
    (hpos : ∀ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → ∃ q : ℝ, 0 < q ∧ Q x = q) :
    ∀ z ∈ halfDisc, Q z = qHat z ^ (1 / 2 : ℂ) := by
  have hq4 : ∀ z ∈ halfDisc, z ≠ z0C → Q z ^ 4 = qHat z ^ 2 := by
    intro z hz hne
    rw [h4 z hz hne, neg_bSq_sigma hz, mul_div_assoc, div_self (bSq_ne_zero hz hne), mul_one]
  have hq4' : ∀ z ∈ halfDisc, Q z ^ 4 = qHat z ^ 2 := by
    intro z hz
    by_cases hne : z = z0C
    · subst hne
      have hQc : ContinuousAt Q z0C := hQ.continuousAt (isOpen_halfDisc.mem_nhds z0C_mem)
      have hqc : ContinuousAt qHat z0C :=
        (differentiableOn_qHat.differentiableAt (isOpen_halfDisc.mem_nhds z0C_mem)).continuousAt
      have e : ∀ᶠ z in 𝓝[≠] z0C, Q z ^ 4 = qHat z ^ 2 := by
        have : ∀ᶠ z in 𝓝 z0C, z ∈ halfDisc := isOpen_halfDisc.mem_nhds z0C_mem
        filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with z hz hne
        exact hq4 z hz hne
      have t1 : Tendsto (fun z => Q z ^ 4) (𝓝[≠] z0C) (𝓝 (Q z0C ^ 4)) :=
        ((hQc.pow 4).tendsto).mono_left nhdsWithin_le_nhds
      have t2 : Tendsto (fun z => Q z ^ 4) (𝓝[≠] z0C) (𝓝 (qHat z0C ^ 2)) :=
        (((hqc.pow 2).tendsto).mono_left nhdsWithin_le_nhds).congr' (e.mono fun z h => h.symm)
      exact tendsto_nhds_unique t1 t2
    · exact hq4 z hz hne
  have hP : ∀ z ∈ halfDisc, qHat z ^ (1 / 2 : ℂ) ≠ 0 := fun z hz => by
    rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, -⟩; exact qHat_ne_zero hz h
  have hPc : ContinuousOn (fun z => qHat z ^ (1 / 2 : ℂ)) halfDisc := fun z hz =>
    ((((differentiableOn_qHat z hz).differentiableAt (isOpen_halfDisc.mem_nhds hz)).cpow_const
      (qHat_mem_slit hz)).continuousAt).continuousWithinAt
  set r : ℂ → ℂ := fun z => Q z / qHat z ^ (1 / 2 : ℂ) with hr
  have hrc : ContinuousOn r halfDisc := hQ.div hPc hP
  have hr4 : ∀ z ∈ halfDisc, r z ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) := by
    intro z hz
    have h : r z ^ 4 = 1 := by
      simp only [hr]; rw [div_pow, hq4' z hz, ← qHat_sqrt_pow_four z hz]
      exact div_self (pow_ne_zero 4 (hP z hz))
    have hf : (r z - 1) * (r z + 1) * (r z - Complex.I) * (r z + Complex.I) = 0 := by
      linear_combination h + (-(r z ^ 2 - 1)) * Complex.I_sq
    rcases mul_eq_zero.1 hf with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · simp [sub_eq_zero.1 h]
        · simp [eq_neg_of_add_eq_zero_left h]
      · simp [sub_eq_zero.1 h]
    · simp [eq_neg_of_add_eq_zero_left h]
  have hconv : Convex ℝ halfDisc := by
    have : halfDisc = ball (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.re} := by ext z; simp [halfDisc]
    rw [this]; exact (convex_ball 0 1).inter (convex_halfSpace_re_gt 0)
  have hconst : ∀ x ∈ halfDisc, ∀ y ∈ halfDisc, r x = r y := fun x hx y hy =>
    hconv.isPreconnected.constant_of_mapsTo (Set.toFinite ({1, -1, Complex.I, -Complex.I} : Set ℂ)).isDiscrete hrc (fun z hz => hr4 z hz) hx hy
  have hx0 : ((1 / 2 : ℝ) : ℂ) ∈ halfDisc := ofReal_mem_halfDisc ⟨by norm_num, by norm_num⟩
  have hr1 : r ((1 / 2 : ℝ) : ℂ) = 1 := by
    obtain ⟨q, hq, hQx⟩ := hpos (1 / 2) ⟨by norm_num, by norm_num⟩
    obtain ⟨p, hp, hpx⟩ := qHat_real_pos (x := 1 / 2) ⟨by norm_num, by norm_num⟩
    have h4 := hq4' _ hx0
    rw [hQx, hpx] at h4
    have h4' : q ^ 4 = p ^ 2 := by exact_mod_cast h4
    have hq2 : q ^ 2 = p := by
      have : (q ^ 2) ^ 2 = p ^ 2 := by rw [← pow_mul]; exact h4'
      exact (sq_eq_sq₀ (by positivity) hp.le).1 this
    have hqs : q = p ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← hq2, Real.sqrt_sq hq.le]
    simp only [hr]
    have e : ((p : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((p ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hp.le]; norm_num
    rw [hQx, hpx, e, ← hqs]
    exact div_self (by exact_mod_cast hq.ne')
  intro z hz
  have : r z = 1 := by
    rw [← hr1]; exact hconst _ hz _ hx0
  simp only [hr] at this
  exact (div_eq_one_iff_eq (hP z hz)).1 this


/-! ### The paper's form of `cts:involution` (2) -/

/-- **`cts:involution` (2) in the paper's `b`-form** (`cts:R-id`, Lemma C3 of
`constant_term_slit_strip.tex`), with `w(z) = √2 (1-z²)/(1+z²)`, `b(z)² = (π⁻¹ arccosh w(z))²` (`bSq`):
* `b²` is holomorphic on `Ω`, vanishes there only at `z₀ = √2 - 1`, and simply;
* on `(0,1)`, `b(z)² = (π⁻¹ arccosh w)²` for `w > 1` (`bSqW_real`);
* `-b(σ z)² = qHat(z)² b(z)²` on `Ω`, so `-b(σ z)²/b(z)² = qHat(z)²` for `z ≠ z₀`;
* the fourth root `Q` (any continuous fourth root of `-b(σ z)²/b(z)²` on `Ω ∖ {z₀}`, positive on `(0,1)`)
  exists, is `qHat^{1/2}`, and
  `G_outer(σ z)/G_outer(z) = (2√2)⁻¹ Q(z) z^{1/2}(1+z)^{7/2}/(1-z)^{1/2}` on `Ω`. -/
theorem cts_involution_paper :
    DifferentiableOn ℂ bSq halfDisc ∧
    (bSq z0C = 0 ∧ ∀ z ∈ halfDisc, bSq z = 0 → z = z0C) ∧
    (∃ c : ℂ, c ≠ 0 ∧ HasDerivAt bSq c z0C) ∧
    (∀ w : ℝ, 1 < w → bSqW (w : ℂ) = (((Real.log (w + √(w ^ 2 - 1))) ^ 2 : ℝ) : ℂ)) ∧
    (∀ z ∈ halfDisc, -bSq (sigmaHD z) = qHat z ^ 2 * bSq z) ∧
    (∀ z ∈ halfDisc, z ≠ z0C → -bSq (sigmaHD z) / bSq z = qHat z ^ 2) ∧
    (∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q halfDisc ∧
      (∀ z ∈ halfDisc, z ≠ z0C → Q z ^ 4 = -bSq (sigmaHD z) / bSq z) ∧
      (∀ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → ∃ q : ℝ, 0 < q ∧ Q x = q)) ∧
    (∀ Q : ℂ → ℂ, ContinuousOn Q halfDisc →
      (∀ z ∈ halfDisc, z ≠ z0C → Q z ^ 4 = -bSq (sigmaHD z) / bSq z) →
      (∀ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → ∃ q : ℝ, 0 < q ∧ Q x = q) →
      ∀ z ∈ halfDisc, Gout (sigmaHD z) / Gout z =
        (1 / (2 * (√2 : ℝ) : ℂ)) * Q z *
          (z ^ (1 / 2 : ℂ) * (1 + z) ^ (7 / 2 : ℂ) / (1 - z) ^ (1 / 2 : ℂ))) := by
  refine ⟨differentiableOn_bSq, ⟨bSq_z0, fun z hz h => bSq_eq_zero hz h⟩, bSq_simple_zero,
    fun w hw => bSqW_real hw, fun z hz => neg_bSq_sigma hz, ?_, exists_Q, ?_⟩
  · intro z hz hne
    rw [neg_bSq_sigma hz, mul_div_assoc, div_self (bSq_ne_zero hz hne), mul_one]
  · intro Q hQ h4 hpos z hz
    rw [gout_sigma_formula hz, Q_eq_sqrt_qHat hQ h4 hpos z hz, cpow_neg]
    ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.cts_involution_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cts_involution_paper

end FormalResearch.ModularBootstrap.FiveTerm
