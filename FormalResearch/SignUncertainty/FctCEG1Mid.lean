/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctCEG1Edge
public import FormalResearch.SignUncertainty.FctWg1Mid

/-!
# Intermediate band of the CE `g_1` seed (`fct:hg1-ce-mid`)

The CE amplitude `ceAmp c = e^{-iθ_-} e^{B_c} ρ_CE q_c(1-iτ) A_*` has `ceAmp c 0 = q_c(1) = (1+1/c)^{-1/2} ≠ 1`
(corner value `k (1+1/c)^{-1/2}`).  After the normalisation `Amp' = Amp / q_c(1)` the amplitude is `CuspAmplitude (π/8)`
with `M' - 1 = O(c^{-2/3}|τ| + τ²)` on `|τ| ≤ 1/5` (`SmallBd`: `smallBd_binet`, the even `ρ_CE`, `A_*`, and
`q_c(1-iτ)/q_c(1)`, whose logarithmic derivative is `O(1/c)`), so the abstract `normDensity_mid_of_amp` applies; the
factor `q_c(1) = 1 + O(1/c)` is restored at the end.

Class: proved.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real ContDiff
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctSym
open FormalResearch.SignUncertainty.FctCuspEdge FormalResearch.Asymptotics

namespace FormalResearch.SignUncertainty

lemma cuspEdgeJ_const_mul (k : ℝ) (c L : ℝ) (A Y : ℝ → ℂ) :
    cuspEdgeJ c L (fun τ => (k : ℂ) * A τ) Y = (k : ℂ) * cuspEdgeJ c L A Y := by
  unfold cuspEdgeJ
  have : (fun τ : ℝ => Complex.exp (Complex.I * ((c * edgePhi L τ : ℝ) : ℂ)) * ((k : ℂ) * A τ) *
      Y (c ^ ((1 : ℝ) / 3) * τ)) = fun τ => (k : ℂ) * (Complex.exp (Complex.I * ((c * edgePhi L τ : ℝ) : ℂ)) * A τ *
      Y (c ^ ((1 : ℝ) / 3) * τ)) := funext fun τ => by ring
  rw [this, integral_const_mul]; ring

/-- `q_c(1) = (1+1/c)^{-1/2}`. -/
noncomputable def ceQ (c : ℝ) : ℝ := (1 + 1 / c) ^ (-(1 / 2 : ℝ))

lemma ceFac_one {c : ℝ} (hc : 0 < c) : ceFac c 1 = ((ceQ c : ℝ) : ℂ) := by
  have hx : 0 ≤ 1 + 1 / c := by positivity
  unfold ceFac ceQ
  rw [Complex.one_cpow, one_mul, show (1 : ℂ) + ((1 / c : ℝ) : ℂ) = ((1 + 1 / c : ℝ) : ℂ) by push_cast; ring,
    show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hx]

lemma ceQ_bounds {c : ℝ} (hc : 1 ≤ c) : 1 / 2 ≤ ceQ c ∧ ceQ c ≤ 1 ∧ |ceQ c - 1| ≤ 1 / c := by
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < 1 / c := by positivity
  have hx1 : 1 / c ≤ 1 := by rw [div_le_one hc0]; exact hc
  have hq : 0 < ceQ c := Real.rpow_pos_of_pos (by linarith) _
  have hsq : ceQ c ^ 2 * (1 + 1 / c) = 1 := by
    unfold ceQ
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have : (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [this, Real.rpow_neg_one]; field_simp
  have hq1 : ceQ c ≤ 1 := by
    by_contra h; push Not at h; nlinarith [mul_pos hq hq]
  have hq2 : 1 / 2 ≤ ceQ c := by
    by_contra h; push Not at h; nlinarith [mul_pos hq hq]
  refine ⟨hq2, hq1, ?_⟩
  rw [abs_of_nonpos (by linarith)]
  nlinarith [hsq, mul_nonneg hx0.le (sub_nonneg.2 (pow_le_one₀ (n := 2) hq.le hq1)), mul_nonneg hq.le (sub_nonneg.2 hq1)]

/-- Logarithm of `q_c`. -/
noncomputable def cePsi (c : ℝ) (w : ℂ) : ℂ := (1 / 2 : ℂ) * (Complex.log w - Complex.log (w + ((1 / c : ℝ) : ℂ)))

lemma ceFac_eq_exp {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : 0 < w.re) : ceFac c w = Complex.exp (cePsi c w) := by
  have hc' : 0 < 1 / c := by positivity
  have hz0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hw0 : w + ((1 / c : ℝ) : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this; linarith
  unfold ceFac cePsi
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.cpow_def_of_ne_zero hw0, ← Complex.exp_add]
  congr 1; ring

lemma cePsi_hasDerivAt {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (cePsi c) ((1 / 2 : ℂ) * (1 / w - 1 / (w + ((1 / c : ℝ) : ℂ)))) w := by
  have hc' : 0 < 1 / c := by positivity
  have h1 : w ∈ Complex.slitPlane := Or.inl hw
  have h2 : w + ((1 / c : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith)
  have hl1 := (hasDerivAt_id w).clog (by simpa using h1)
  have hl2 := ((hasDerivAt_id w).add_const ((1 / c : ℝ) : ℂ)).clog (by simpa using h2)
  have := (hl1.sub hl2).const_mul (1 / 2 : ℂ)
  have e : cePsi c = fun y => (1 / 2 : ℂ) * ((fun t => Complex.log (id t)) - fun t => Complex.log (id t + ((1 / c : ℝ) : ℂ))) y :=
    rfl
  rw [e]
  simpa only [id] using this

/-- `SmallBd` for the normalised factor `q_c(1-iτ)/q_c(1)`: its logarithmic derivative is `O(1/c)`. -/
theorem smallBd_ceFacQuot : ∃ K : ℝ, 0 ≤ K ∧ ∀ {c : ℝ}, 1 ≤ c →
    SmallBd (fun τ : ℝ => ((ceQ c : ℝ) : ℂ)⁻¹ * ceFac c (1 - (τ : ℂ) * Complex.I)) (c ^ (-(2 / 3 : ℝ))) K := by
  refine ⟨96, by norm_num, fun {c} hc => ?_⟩
  have hc0 : 0 < c := by linarith
  obtain ⟨hq2, hq1, -⟩ := ceQ_bounds hc
  have hqpos : 0 < ceQ c := by linarith
  set q : ℂ := ((ceQ c : ℝ) : ℂ) with hqdef
  have hq0 : q ≠ 0 := Complex.ofReal_ne_zero.mpr hqpos.ne'
  have hqinv : ‖q⁻¹‖ ≤ 2 := by
    rw [norm_inv, hqdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqpos]
    rw [inv_le_comm₀ hqpos (by norm_num)]; linarith
  set p : ℝ := c ^ (-(2 / 3 : ℝ)) with hp
  have hp1 : 1 / c ≤ p := one_div_le_rpow hc
  set f : ℝ → ℂ := fun τ => q⁻¹ * ceFac c (1 - (τ : ℂ) * Complex.I) with hf
  have hG_bd : ∀ z : ℂ, 0 < z.re → ‖q⁻¹ * ceFac c z‖ ≤ 2 := fun z hz => by
    rw [norm_mul]
    calc ‖q⁻¹‖ * ‖ceFac c z‖ ≤ 2 * 1 := mul_le_mul hqinv (ceFac_norm_le hc0 hz) (norm_nonneg _) (by norm_num)
      _ = 2 := mul_one 2
  have hGd : DifferentiableOn ℂ (fun z => q⁻¹ * ceFac c z) {z : ℂ | 0 < z.re} :=
    (ceFac_differentiableOn hc0).const_mul _
  obtain ⟨hcd, hb⟩ := right_cauchy_bdd (M := 2) (by norm_num) hGd fun z hz => hG_bd z (by linarith)
  have hlin : ∀ τ : ℝ, HasDerivAt (fun t : ℝ => (1 : ℂ) - (t : ℂ) * Complex.I) (-Complex.I) τ := fun τ => by
    simpa using ((hasDerivAt_id τ).ofReal_comp.mul_const Complex.I).const_sub 1
  have hre : ∀ τ : ℝ, 0 < (1 - (τ : ℂ) * Complex.I).re := fun τ => by simp
  have hfe : f = fun τ : ℝ => q⁻¹ * Complex.exp (cePsi c (1 - (τ : ℂ) * Complex.I)) :=
    funext fun τ => by simp only [hf]; rw [ceFac_eq_exp hc0 (hre τ)]
  have hfd : ∀ τ : ℝ, HasDerivAt f (q⁻¹ * (Complex.exp (cePsi c (1 - (τ : ℂ) * Complex.I)) *
      (((1 / 2 : ℂ) * (1 / (1 - (τ : ℂ) * Complex.I) - 1 / ((1 - (τ : ℂ) * Complex.I) + ((1 / c : ℝ) : ℂ)))) * (-Complex.I)))) τ := fun τ => by
    rw [hfe]
    have h1 := (cePsi_hasDerivAt hc0 (hre τ)).scomp τ (hlin τ)
    have h2 := (h1.cexp).const_mul q⁻¹
    exact (show HasDerivAt (fun τ : ℝ => q⁻¹ * Complex.exp (cePsi c (1 - (τ : ℂ) * Complex.I))) _ τ from h2).congr_deriv
      (by simp only [Function.comp, smul_eq_mul]; ring)
  have hf'b : ∀ τ : ℝ, ‖deriv f τ‖ ≤ p := fun τ => by
    rw [(hfd τ).deriv]
    set w : ℂ := 1 - (τ : ℂ) * Complex.I with hw
    have hGw : ‖q⁻¹ * Complex.exp (cePsi c w)‖ ≤ 2 := by
      rw [← ceFac_eq_exp hc0 (hre τ)]; exact hG_bd w (hre τ)
    have hwn : 1 ≤ ‖w‖ := by
      have := Complex.re_le_norm w; have h1 : w.re = 1 := by simp [hw]
      linarith
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hwa : 1 ≤ ‖w + ((1 / c : ℝ) : ℂ)‖ := by
      have := Complex.re_le_norm (w + ((1 / c : ℝ) : ℂ))
      have h1 : (w + ((1 / c : ℝ) : ℂ)).re = 1 + 1 / c := by simp [hw]
      have : 0 < 1 / c := by positivity
      linarith
    have hwa0 : w + ((1 / c : ℝ) : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
    have hdiff : ‖1 / w - 1 / (w + ((1 / c : ℝ) : ℂ))‖ ≤ 1 / c := by
      rw [show 1 / w - 1 / (w + ((1 / c : ℝ) : ℂ)) = ((1 / c : ℝ) : ℂ) / (w * (w + ((1 / c : ℝ) : ℂ))) by
        field_simp; ring]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), norm_mul]
      have hprod : 1 ≤ ‖w‖ * ‖w + ((1 / c : ℝ) : ℂ)‖ := by nlinarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith [(by positivity : (0 : ℝ) ≤ 1 / c)]
    have e : q⁻¹ * (Complex.exp (cePsi c w) * (((1 / 2 : ℂ) * (1 / w - 1 / (w + ((1 / c : ℝ) : ℂ)))) * (-Complex.I))) =
        (q⁻¹ * Complex.exp (cePsi c w)) * ((1 / 2 : ℂ) * (1 / w - 1 / (w + ((1 / c : ℝ) : ℂ)))) * (-Complex.I) := by ring
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    set A : ℂ := q⁻¹ * Complex.exp (cePsi c w) with hA
    set D : ℂ := 1 / w - 1 / (w + ((1 / c : ℝ) : ℂ)) with hD
    rw [e, norm_mul, norm_mul A, norm_mul (1 / 2 : ℂ), norm_neg, Complex.norm_I, mul_one, h12]
    calc ‖A‖ * (1 / 2 * ‖1 / w - 1 / (w + ((1 / c : ℝ) : ℂ))‖) ≤ 2 * (1 / 2 * (1 / c)) :=
          mul_le_mul hGw (mul_le_mul_of_nonneg_left hdiff (by norm_num)) (by positivity) (by norm_num)
      _ = 1 / c := by ring
      _ ≤ p := hp1
  have hdiffble : ∀ x : ℝ, DifferentiableAt ℝ f x := fun x => (hfd x).differentiableAt
  have hcd' : ContDiff ℝ 3 f := by
    have : f = fun τ : ℝ => (fun z => q⁻¹ * ceFac c z) (1 - (τ : ℂ) * Complex.I) := rfl
    rw [this]; exact hcd
  refine ⟨hcd', fun τ hτ => ?_⟩
  have hp0 : 0 ≤ p := (Real.rpow_pos_of_pos hc0 _).le
  have hτ0 := abs_nonneg τ
  have h2 : deriv (deriv f) = iteratedDeriv 2 f := by simp [iteratedDeriv_succ]
  have h3 : deriv (deriv (deriv f)) = iteratedDeriv 3 f := by simp [iteratedDeriv_succ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hf0 : f 0 = 1 := by
      simp only [hf, Complex.ofReal_zero, zero_mul, sub_zero]
      rw [ceFac_one hc0, ← hqdef, inv_mul_cancel₀ hq0]
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := univ) (C := p)
      (fun x _ => hdiffble x) (fun x _ => hf'b x) convex_univ (mem_univ 0) (mem_univ τ)
    rw [sub_zero, Real.norm_eq_abs, hf0] at hmv
    have : ‖f τ - 1‖ ≤ p * |τ| := hmv
    nlinarith [mul_nonneg hp0 hτ0, sq_nonneg τ]
  · nlinarith [hf'b τ]
  · rw [h2]; exact (hb 2 (by norm_num) τ).trans (by norm_num)
  · rw [h3]; exact (hb 3 le_rfl τ).trans (by norm_num)

lemma rhoCE_contDiff_top : ContDiff ℝ ⊤ rhoCE := by
  unfold rhoCE
  refine ContDiff.div ?_ ?_ (fun τ => (Real.cosh_pos _).ne')
  · exact (Real.contDiff_cosh.comp ((contDiff_const.mul contDiff_id).div_const (2 : ℝ))).pow 2
  · exact Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)

lemma rhoCE_zero : rhoCE 0 = 1 := by simp [rhoCE]

/-- `SmallBd` of the normalised CE amplitude `M'_c = M_c^{CE} / q_c(1)`. -/
theorem smallBd_ceMc_norm : ∃ K : ℝ, 0 ≤ K ∧ ∀ {c : ℝ}, 2 ≤ c →
    SmallBd (fun τ : ℝ => (((ceQ c)⁻¹ : ℝ) : ℂ) * ceMc c τ) (c ^ (-(2 / 3 : ℝ))) K := by
  obtain ⟨KE, hKE0, hE⟩ := smallBd_binet
  obtain ⟨KQ, hKQ0, hQ⟩ := smallBd_ceFacQuot
  obtain ⟨KR, hKR0, hR⟩ := smallBd_of_even_real rhoCE_contDiff_top rhoCE_zero rhoCE_neg
  obtain ⟨KA, hKA0, hA⟩ := smallBd_of_even_real contDiff_uctAstar uctAstar_zero uctAstar_neg
  refine ⟨20 * (20 * (20 * (KE + 1) * (KR + 1) + 1) * (KQ + 1) + 1) * (KA + 1), by positivity, fun {c} hc => ?_⟩
  have hc0 : 0 < c := by linarith
  have hp0 : 0 ≤ c ^ (-(2 / 3 : ℝ)) := (Real.rpow_pos_of_pos hc0 _).le
  have hp1 : c ^ (-(2 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hEc := hE c hc _ (one_div_le_rpow (by linarith))
  have hRc := hR _ hp0
  have hQc := hQ (by linarith : 1 ≤ c)
  have hAc := hA _ hp0
  have h1 := SmallBd.mul hp0 hp1 hEc hRc
  have h2 := SmallBd.mul hp0 hp1 h1 hQc
  have h3 := SmallBd.mul hp0 hp1 h2 hAc
  have hfun : (fun τ : ℝ => (((ceQ c)⁻¹ : ℝ) : ℂ) * ceMc c τ) =
      fun τ : ℝ => ((Complex.exp (binetDiff c ((τ : ℂ) * Complex.I)) * (rhoCE τ : ℂ)) *
        (((ceQ c : ℝ) : ℂ)⁻¹ * ceFac c (1 - (τ : ℂ) * Complex.I))) * (uctAstar τ : ℂ) := by
    funext τ; unfold ceMc rhoCEc; rw [Complex.ofReal_inv]; ring
  rw [hfun]
  exact h3

lemma cuspAmplitude_mono {η C C' : ℝ} {A : ℝ → ℂ} (h : CuspAmplitude η C A) (hle : C ≤ C') : CuspAmplitude η C' A where
  contDiff := h.contDiff
  deriv_bound j hj τ := (h.deriv_bound j hj τ).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)

/-- **`(fct:hg1-ce-mid)`, star-shaped form**: intermediate-band Airy expansion of the CE `g_1` density
`h_norm^{-h,g_1}(L) = normDensity (ctWg1K .ce ε c) c ξ` on `S_w ≤ hbS c ξ`, `L = log(π² ξ) ≤ 3 physDelta c`:
`|h - (ceK/ceCs) g_1(-β₁ S + β₁ θ_-'(0)/π² ς)| ≤ C (c^{-13/24} + c^{-1/6} L^{3/4})`.  This is the weaker error and
unscaled argument of the `H_*` statement `ctWg1_mid_bound`; the paper's `κ₀(L)`-form with `O(c^{-1} L^{-1/2})` is not proved. -/
theorem ctWg1K_ce_mid_bound (Sw : ℝ) (hSw : 1 ≤ Sw) :
    ∃ c₀ C : ℝ, 64 ≤ c₀ ∧ 0 < C ∧ ∀ {ε c ξ : ℝ}, c₀ ≤ c → 0 < ξ →
      Sw ≤ hbS c ξ → Real.log (Real.pi ^ 2 * ξ) ≤ 3 * physDelta c →
      |normDensity (ctWg1K .ce ε c) c ξ -
          ceK / ceCs * ceG1 (Special.airyZero 1)
            (-(ceBeta1 * hbS c ξ) + ceBeta1 * (deriv (outerTheta (-1)) 0 / Real.pi ^ 2) * liftEps c)| ≤
        C * (c ^ (-(13 / 24 : ℝ)) + c ^ (-(1 / 6 : ℝ)) * Real.log (Real.pi ^ 2 * ξ) ^ (3 / 4 : ℝ)) := by
  obtain ⟨CA, hCA0, hA⟩ := ceAmp_cuspAmplitude
  obtain ⟨KM, hKM0, hM⟩ := smallBd_ceMc_norm
  obtain ⟨Cab, hCab0, hab⟩ := ctWg1K_ce_mac_bound
  have hAeq : ∀ ε c : ℝ, ctWg1K .ce ε c = ctWg1K .ce 0 c := fun ε c => by
    rw [show ctWg1K .ce ε c = _ from funext (ctWg1K_ce_eq ε c), show ctWg1K .ce 0 c = _ from funext (ctWg1K_ce_eq 0 c)]
  have hqbd : ∀ {c : ℝ}, 1 ≤ c → ((ceQ c)⁻¹ : ℝ) ≤ 2 := fun {c} hc => by
    obtain ⟨h2, -, -⟩ := ceQ_bounds hc
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  obtain ⟨c₀, C, hc₀, hC, h⟩ := normDensity_mid_of_amp (-1) Sw hSw
    (fun c ξ => ((ceQ c)⁻¹ : ℝ) * normDensity (ctWg1K .ce 0 c) c ξ)
    (fun c τ => (((ceQ c)⁻¹ : ℝ) : ℂ) * ceAmp c τ) (fun c τ => (((ceQ c)⁻¹ : ℝ) : ℂ) * ceMc c τ)
    (cA := 64) (CA := 2 * CA) (cmc := 64) (Kmc := KM) le_rfl (by positivity)
    (fun {c} hc => by
      have hc1 : 1 ≤ c := by linarith
      exact cuspAmplitude_mono (cuspAmplitude_const_mul (((ceQ c)⁻¹ : ℝ) : ℂ) (hA hc1)) (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by obtain ⟨h2, -, -⟩ := ceQ_bounds hc1; linarith))]
        nlinarith [hqbd hc1]))
    (fun c τ => by unfold ceAmp; ring) hKM0
    (fun {c} hc τ hτ => ((hM (by linarith)).2 τ hτ).1)
    (fun {c ξ} hc hξ => by
      have hc0 : 0 < c := by linarith
      show ((ceQ c)⁻¹ : ℝ) * normDensity (ctWg1K .ce 0 c) c ξ = _
      rw [ctWg1K_ce_normDensity hc0 hξ, show (fun τ => (((ceQ c)⁻¹ : ℝ) : ℂ) * ceAmp c τ) = _ from rfl,
        cuspEdgeJ_const_mul, Complex.re_ofReal_mul])
  refine ⟨max c₀ 64, 2 * C + 2 * Cab, le_max_of_le_right le_rfl, by positivity,
    fun {ε c ξ} hc hξ hS hL => ?_⟩
  have hcc₀ : c₀ ≤ c := (le_max_left _ _).trans hc
  have hc64 : 64 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  rw [hAeq ε c]
  have hmain := h hcc₀ hξ hS hL
  set L : ℝ := Real.log (Real.pi ^ 2 * ξ)
  set G : ℝ := ceK / ceCs * ceG1 (Special.airyZero 1)
    (-(ceBeta1 * hbS c ξ) + ceBeta1 * (deriv (outerTheta (-1)) 0 / Real.pi ^ 2) * liftEps c)
  set nd : ℝ := normDensity (ctWg1K .ce 0 c) c ξ
  set q : ℝ := ceQ c
  obtain ⟨hq2, hq1, hq3⟩ := ceQ_bounds hc1
  have hqpos : 0 < q := by linarith
  have hL0 : 0 ≤ L := by
    have h1S : 0 < hbS c ξ := by linarith only [hSw, hS]
    have hL_eq : L = Real.pi ^ 2 * (liftEps c) ^ 2 * hbS c ξ := hb_L_eq hc0
    rw [hL_eq]; positivity
  set S : ℝ := c ^ (-(13 / 24 : ℝ)) + c ^ (-(1 / 6 : ℝ)) * L ^ (3 / 4 : ℝ) with hS_def
  have hc1324 : 1 / c ≤ c ^ (-(13 / 24 : ℝ)) := by
    rw [Real.rpow_neg hc0.le, one_div]
    refine inv_anti₀ (Real.rpow_pos_of_pos hc0 _) ?_
    calc c ^ (13 / 24 : ℝ) ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      _ = c := Real.rpow_one c
  have hSge : c ^ (-(13 / 24 : ℝ)) ≤ S := by
    have : 0 ≤ c ^ (-(1 / 6 : ℝ)) * L ^ (3 / 4 : ℝ) := by positivity
    linarith
  have hS0 : 0 ≤ S := le_trans (by positivity) hSge
  have hndb : |((q⁻¹ : ℝ)) * nd| ≤ 2 * Cab := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hqpos.le)]
    have := (hab (ε := 0) hc1 hξ).1
    exact mul_le_mul (hqbd hc1) this (abs_nonneg _) (by norm_num)
  have hE : |q⁻¹ * nd - G| ≤ C * S := hmain
  have hdecomp : nd - G = q * (q⁻¹ * nd - G) + (q - 1) * G := by
    field_simp; ring
  have hG : |G| ≤ 2 * Cab + C * S := by
    have : G = q⁻¹ * nd - (q⁻¹ * nd - G) := by ring
    rw [this]
    calc |q⁻¹ * nd - (q⁻¹ * nd - G)| ≤ |q⁻¹ * nd| + |q⁻¹ * nd - G| := abs_sub _ _
      _ ≤ 2 * Cab + C * S := add_le_add hndb hE
  have hq1' : |q - 1| ≤ 1 / c := hq3
  have step1 : |nd - G| ≤ |q * (q⁻¹ * nd - G)| + |(q - 1) * G| := by
    rw [hdecomp]; exact abs_add_le _ _
  have step2 : |q * (q⁻¹ * nd - G)| ≤ C * S := by
    rw [abs_mul, abs_of_pos hqpos]
    exact (mul_le_mul hq1 hE (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have step3 : |(q - 1) * G| ≤ (1 / c) * (2 * Cab + C * S) := by
    rw [abs_mul]; exact mul_le_mul hq1' hG (abs_nonneg _) (by positivity)
  have h1c : 1 / c ≤ 1 := by rw [div_le_one hc0]; exact hc1
  have hCS : 0 ≤ C * S := by positivity
  have step4 : (1 / c) * (2 * Cab + C * S) ≤ 2 * Cab * S + C * S := by
    have e1 : 1 / c * (2 * Cab) ≤ S * (2 * Cab) :=
      mul_le_mul_of_nonneg_right (hc1324.trans hSge) (by positivity)
    have e2 : 1 / c * (C * S) ≤ C * S := (mul_le_mul_of_nonneg_right h1c hCS).trans_eq (one_mul _)
    nlinarith [e1, e2]
  nlinarith [step1, step2, step3, step4]

/-- info: 'FormalResearch.SignUncertainty.ctWg1K_ce_mid_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ctWg1K_ce_mid_bound

end FormalResearch.SignUncertainty
