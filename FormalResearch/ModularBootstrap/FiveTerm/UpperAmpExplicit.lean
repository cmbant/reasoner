module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperRegRoot
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuHermitian

/-!
# The explicit Region-I amplitude `B(s, a)` jointly smooth in `(s, a)` (C11 (2), `cts:regI-vdC`; `E4`)

`upperCfu_amplitude_factor` constructs `B` by `Classical.choose`-style existence for each real `a`.  Here
`ampB δ k F ψ s a = R(s, a) · conj(smoothAmp F k (conj V(s, a) + i/2)) · ∂_sV(s, a) · e^{-i ψ(a) s}`
with the explicit root `R = regR δ` of `UpperRegRoot` and a holomorphic phase function `ψ`.  It is jointly `C¹` on a
complex polydisc, uniformly bounded there, and for real `a` coincides with the existing `B` (identity theorem).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.ConjSymmetry

/-- The explicit Region-I amplitude. -/
noncomputable def ampB (δ k : ℝ) (F ψ : ℂ → ℂ) (s a : ℂ) : ℂ :=
  regR δ s a * starRingEnd ℂ (smoothAmp F k (starRingEnd ℂ (virV s a) + Complex.I / 2)) *
    deriv (fun t => virV t a) s * Complex.exp (-(Complex.I * ψ a * s))

lemma exists_ampChart : ∃ R₂ Dmax : ℝ, 0 < R₂ ∧ 0 < Dmax ∧ ∀ p : ℂ × ℂ, ‖p‖ < R₂ →
    ‖virV p.1 p.2‖ < 1 / 32 ∧ ContDiffAt ℂ 1 (fun q : ℂ × ℂ => virV q.1 q.2) p ∧
      ContDiffAt ℂ 1 (fun q : ℂ × ℂ => deriv (fun σ => virV σ q.2) q.1) p ∧
      ‖deriv (fun σ => virV σ p.2) p.1‖ < Dmax := by
  have hVev1 : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ‖virV p.1 p.2‖ < 1 / 32 := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => ‖virV p.1 p.2‖) (0, 0) := contDiffAt_virV.continuousAt.norm
    refine hc.eventually_lt continuousAt_const ?_
    change ‖virV 0 0‖ < 1 / 32
    rw [virV_zero_zero]; norm_num
  have hDc : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => deriv (fun σ => virV σ p.2) p.1) (0, 0) :=
    contDiffAt_virDerivS
  have hDev : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)),
      ContDiffAt ℂ 1 (fun p : ℂ × ℂ => deriv (fun σ => virV σ p.2) p.1) p :=
    (hDc.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hDbd : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)),
      ‖deriv (fun σ => virV σ p.2) p.1‖ < ‖deriv (fun σ => virV σ (0 : ℂ)) 0‖ + 1 := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => ‖deriv (fun σ => virV σ p.2) p.1‖) (0, 0) :=
      hDc.continuousAt.norm
    exact hc.eventually_lt continuousAt_const (lt_add_one _)
  have hV1 : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ContDiffAt ℂ 1 (fun q : ℂ × ℂ => virV q.1 q.2) p :=
    (contDiffAt_virV.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  obtain ⟨R2, hR2, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hVev1.and (hV1.and (hDev.and hDbd)))
  refine ⟨R2, ‖deriv (fun σ => virV σ (0 : ℂ)) 0‖ + 1, hR2, by positivity, fun p hp => ?_⟩
  have := hball p (by rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl]; exact mem_ball_zero_iff.mpr hp)
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩

/-- The reflected smooth factor `w ↦ conj (smoothAmp F k (conj w + i/2))` is holomorphic on `‖w‖ < 1/32`. -/
lemma differentiableOn_smoothAmpRefl {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)))
    {k : ℝ} (hk : 0 < k) :
    DifferentiableOn ℂ (fun w : ℂ => starRingEnd ℂ (smoothAmp F k (starRingEnd ℂ w + Complex.I / 2)))
      (ball (0 : ℂ) (1 / 32)) := by
  intro u hu
  have hu' : ‖u‖ < 1 / 32 := mem_ball_zero_iff.mp hu
  have hmemb : starRingEnd ℂ u + Complex.I / 2 ∈ ball (Complex.I / 2) (1 / 32) := by
    rw [mem_ball_iff_norm, add_sub_cancel_right, Complex.norm_conj]; exact hu'
  have h1 : DifferentiableAt ℂ (smoothAmp F k) (starRingEnd ℂ u + Complex.I / 2) :=
    (differentiableOn_smoothAmp hF hk).differentiableAt (isOpen_ball.mem_nhds hmemb)
  exact (differentiableAt_conj_conj (g := fun w => smoothAmp F k (w + Complex.I / 2))
    (h1.comp (starRingEnd ℂ u) (differentiableAt_id.add_const _))).differentiableWithinAt

/-- **Joint smoothness and bound of the explicit amplitude, on every smaller polydisc.**  Uniformly for the parameters, on
`‖s‖, ‖a‖ < r'` for every `0 < r' ≤ r`: `ampB` is `C¹` jointly in `(s, a)` and `‖ampB‖ ≤ C e^{M + Ψ r'}`, for a holomorphic phase
`ψ` on `ball 0 r'` with `‖ψ‖ ≤ Ψ` there and a comb remainder `F` with `‖F‖ ≤ M` near `i/2`.  (The phase need only live on the smaller
disc `ball 0 r'`, which is what the `E0 (ii)` chart disc `ball 0 (K τ_0)` provides.)  Class: proved. -/
theorem ampB_smooth_le : ∃ r δ₀ C : ℝ, 0 < r ∧ 0 < δ₀ ∧ 0 < C ∧ ∀ r' : ℝ, 0 < r' → r' ≤ r →
    ∀ (δ k M Ψ : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψ (ball (0 : ℂ) r') → (∀ a ∈ ball (0 : ℂ) r', ‖ψ a‖ ≤ Ψ) →
      ∀ s a : ℂ, ‖s‖ < r' → ‖a‖ < r' →
        ‖ampB δ k F ψ s a‖ ≤ C * Real.exp (M + Ψ * r') ∧
        ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampB δ k F ψ p.1 p.2) (s, a) := by
  obtain ⟨r₁, δ₁, C₁, hr₁, hδ₁, -, hC₁, hroot⟩ := regRoot_explicit
  obtain ⟨R₂, Dmax, hR₂, hDmax, hchart⟩ := exists_ampChart
  obtain ⟨M0, hM0⟩ := exists_ampFix_bound
  set M0' : ℝ := max M0 1 with hM0'
  have hM0'' : ∀ b ∈ closedBall (Complex.I / 2) (1 / 32), ‖ampFix b‖ ≤ M0' := fun b hb =>
    (hM0 b hb).trans (le_max_left _ _)
  have hM0pos : 0 < M0' := lt_max_of_lt_right one_pos
  refine ⟨min r₁ R₂, δ₁, C₁ * M0' * Dmax, lt_min hr₁ hR₂, hδ₁, by positivity, ?_⟩
  intro r' hr' hr'le δ k M Ψ F ψ hδ hδδ hk hFd hFb hψd hψb s a hs ha
  have hsr₁ : ‖s‖ < r₁ := hs.trans_le (hr'le.trans (min_le_left _ _))
  have har₁ : ‖a‖ < r₁ := ha.trans_le (hr'le.trans (min_le_left _ _))
  have hsR₂ : ‖s‖ < R₂ := hs.trans_le (hr'le.trans (min_le_right _ _))
  have haR₂ : ‖a‖ < R₂ := ha.trans_le (hr'le.trans (min_le_right _ _))
  have hp : ‖(s, a)‖ < R₂ := by rw [Prod.norm_def, max_lt_iff]; exact ⟨hsR₂, haR₂⟩
  obtain ⟨hVn, hVcd, hDcd, hDn⟩ := hchart (s, a) hp
  obtain ⟨-, -, hRC, hR0, -, -, hRcd⟩ := hroot δ hδ hδδ s a hsr₁ har₁
  have hmemb : starRingEnd ℂ (virV s a) + Complex.I / 2 ∈ ball (Complex.I / 2) (1 / 32) := by
    rw [mem_ball_iff_norm, add_sub_cancel_right, Complex.norm_conj]; exact hVn
  have hGb : ‖starRingEnd ℂ (smoothAmp F k (starRingEnd ℂ (virV s a) + Complex.I / 2))‖ ≤ M0' * Real.exp M := by
    rw [Complex.norm_conj]; exact norm_smoothAmp_le hM0'' hk hFb hmemb
  have haball : a ∈ ball (0 : ℂ) r' := mem_ball_zero_iff.mpr ha
  have hEb : ‖Complex.exp (-(Complex.I * ψ a * s))‖ ≤ Real.exp (Ψ * r') := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-(Complex.I * ψ a * s)).re ≤ ‖ψ a‖ * ‖s‖ := by
      calc (-(Complex.I * ψ a * s)).re ≤ ‖-(Complex.I * ψ a * s)‖ := Complex.re_le_norm _
        _ = ‖ψ a‖ * ‖s‖ := by rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul]
    have hΨ : 0 ≤ Ψ := (norm_nonneg _).trans (hψb a haball)
    calc (-(Complex.I * ψ a * s)).re ≤ ‖ψ a‖ * ‖s‖ := hre
      _ ≤ Ψ * r' := mul_le_mul (hψb a haball) hs.le (norm_nonneg _) hΨ
  refine ⟨?_, ?_⟩
  · unfold ampB
    rw [norm_mul, norm_mul, norm_mul, show C₁ * M0' * Dmax * Real.exp (M + Ψ * r') =
      C₁ * (M0' * Real.exp M) * Dmax * Real.exp (Ψ * r') by rw [Real.exp_add]; ring]
    gcongr
  · -- joint smoothness
    have hGd := differentiableOn_smoothAmpRefl hFd hk
    have hGan : AnalyticAt ℂ (fun w : ℂ => starRingEnd ℂ (smoothAmp F k (starRingEnd ℂ w + Complex.I / 2)))
        (virV s a) :=
      (hGd.analyticOnNhd isOpen_ball) _ (mem_ball_zero_iff.mpr hVn)
    have hGcd : ContDiffAt ℂ 1 (fun p : ℂ × ℂ =>
        starRingEnd ℂ (smoothAmp F k (starRingEnd ℂ (virV p.1 p.2) + Complex.I / 2))) (s, a) :=
      ContDiffAt.comp (g := fun w : ℂ => starRingEnd ℂ (smoothAmp F k (starRingEnd ℂ w + Complex.I / 2)))
        (f := fun p : ℂ × ℂ => virV p.1 p.2) (s, a) hGan.contDiffAt hVcd
    have hψan : AnalyticAt ℂ ψ a := (hψd.analyticOnNhd isOpen_ball) a haball
    have hψcd : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ψ p.2) (s, a) :=
      ContDiffAt.comp (g := ψ) (f := fun p : ℂ × ℂ => p.2) (s, a) hψan.contDiffAt contDiff_snd.contDiffAt
    have hE : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => Complex.exp (-(Complex.I * ψ p.2 * p.1))) (s, a) :=
      ((contDiffAt_const.mul hψcd).mul contDiff_fst.contDiffAt).neg.cexp
    exact ((hRcd.mul hGcd).mul hDcd).mul hE

/-- **Joint smoothness and bound of the explicit amplitude.**  Uniformly for the parameters, on `‖s‖, ‖a‖ < r`: `ampB` is
`C¹` jointly in `(s, a)` and `‖ampB‖ ≤ C e^{M + Ψ r}`, for a holomorphic phase `ψ` with `‖ψ‖ ≤ Ψ` and a comb remainder
`F` with `‖F‖ ≤ M` near `i/2`.  Class: proved (the case `r' = r` of `ampB_smooth_le`). -/
theorem ampB_smooth : ∃ r δ₀ C : ℝ, 0 < r ∧ 0 < δ₀ ∧ 0 < C ∧
    ∀ (δ k M Ψ : ℝ) (F ψ : ℂ → ℂ), 0 < δ → δ < δ₀ → 0 < k →
      DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) → (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
      DifferentiableOn ℂ ψ (ball (0 : ℂ) r) → (∀ a ∈ ball (0 : ℂ) r, ‖ψ a‖ ≤ Ψ) →
      ∀ s a : ℂ, ‖s‖ < r → ‖a‖ < r →
        ‖ampB δ k F ψ s a‖ ≤ C * Real.exp (M + Ψ * r) ∧
        ContDiffAt ℂ 1 (fun p : ℂ × ℂ => ampB δ k F ψ p.1 p.2) (s, a) := by
  obtain ⟨r, δ₀, C, hr, hδ, hC, h⟩ := ampB_smooth_le
  exact ⟨r, δ₀, C, hr, hδ, hC, h r hr le_rfl⟩

/-- **The explicit amplitude is the edge amplitude** for real `(s, a)`: with `σ = σ_δ(a)` and a phase `ψ` real at `a`,
`ampB · (s + iσ)^{-1/2} = conj(upperAmp δ F k (V(s; a) + i/2)) · ∂_sV(s; a) · e^{-iψ s}`.  Class: proved. -/
theorem ampB_edge : ∃ r m δ₀ : ℝ, 0 < r ∧ 0 < m ∧ 0 < δ₀ ∧
    ∀ (a δ k ψ : ℝ) (F ψt : ℂ → ℂ), |a| < r → 0 < δ → δ < δ₀ → etaDelta δ < m * r → 0 < k → ψt (a : ℂ) = (ψ : ℂ) →
      ∀ s : ℝ, |s| < r →
        ampB δ k F ψt (s : ℂ) (a : ℂ) * ((s : ℂ) + (sigmaDelta δ a : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) =
          starRingEnd ℂ (upperAmp δ F k (virV (s : ℂ) (a : ℂ) + Complex.I / 2)) *
            deriv (fun t => virV t (a : ℂ)) (s : ℂ) * Complex.exp (-(Complex.I * ψ * s)) := by
  obtain ⟨r₁, δ₁, C₁, hr₁, hδ₁, hδ₁1, hC₁, hroot⟩ := regRoot_explicit
  obtain ⟨R₂, Dmax, hR₂, hDmax, hchart⟩ := exists_ampChart
  obtain ⟨r₃, m₃, δ₃, hr₃, hm₃, hδ₃, hσ⟩ := sigmaDelta_eq_sigmaHol
  obtain ⟨r₅, m₅, M₅, hr₅, hm₅, hM₅, hpre⟩ := sigmaDelta_virV_preimage
  obtain ⟨R₄, hR₄, hconj⟩ := Metric.eventually_nhds_iff_ball.mp virV_conj
  set rr : ℝ := min (min r₁ R₂) (min (min r₃ R₄) r₅) with hrr
  have hrrpos : 0 < rr := lt_min (lt_min hr₁ hR₂) (lt_min (lt_min hr₃ hR₄) hr₅)
  have hrr₁ : rr ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrrR₂ : rr ≤ R₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hrr₃ : rr ≤ r₃ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hrrR₄ : rr ≤ R₄ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hrr₅ : rr ≤ r₅ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨rr, min m₃ m₅, min (min δ₁ δ₃) (1 / 20), hrrpos, lt_min hm₃ hm₅,
    lt_min (lt_min hδ₁ hδ₃) (by norm_num), ?_⟩
  intro a δ k ψ F ψt ha hδ hδδ hη hk hψ s hs
  have hδ1 : δ < δ₁ := lt_of_lt_of_le hδδ ((min_le_left _ _).trans (min_le_left _ _))
  have hδ3 : δ < δ₃ := lt_of_lt_of_le hδδ ((min_le_left _ _).trans (min_le_right _ _))
  have hδ20 : δ < 1 / 20 := lt_of_lt_of_le hδδ (min_le_right _ _)
  have hsC : ‖(s : ℂ)‖ < rr := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have haC : ‖(a : ℂ)‖ < rr := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hpR₂ : ‖((s : ℂ), (a : ℂ))‖ < R₂ := by
    rw [Prod.norm_def, max_lt_iff]; exact ⟨hsC.trans_le hrrR₂, haC.trans_le hrrR₂⟩
  have hpR₄ : ((s : ℂ), (a : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) R₄ := by
    rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl]
    exact mem_ball_zero_iff.mpr (by rw [Prod.norm_def, max_lt_iff]; exact ⟨hsC.trans_le hrrR₄, haC.trans_le hrrR₄⟩)
  obtain ⟨hVn, -, -, -⟩ := hchart _ hpR₂
  have hVcj := hconj _ hpR₄
  simp only [Complex.conj_ofReal] at hVcj
  have hVim : (virV (s : ℂ) (a : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hVcj.symm
  have hVc : starRingEnd ℂ (virV (s : ℂ) (a : ℂ)) = virV (s : ℂ) (a : ℂ) := hVcj.symm
  have hη₃ : etaDelta δ < m₃ * r₃ := lt_of_lt_of_le hη
    (mul_le_mul (min_le_left _ _) hrr₃ hrrpos.le hm₃.le)
  have hη₅ : etaDelta δ < m₅ * r₅ := lt_of_lt_of_le hη
    (mul_le_mul (min_le_right _ _) hrr₅ hrrpos.le hm₅.le)
  have hσeq := hσ a δ (ha.trans_le hrr₃) hδ hδ3 hη₃
  have hδ4 : δ < 1 / 4 := by linarith
  have hδ10 : δ < 1 / 10 := by linarith
  have hη0 : 0 < etaDelta δ := (etaDelta_mem hδ hδ4).1
  obtain ⟨hσpos, -, -, -, -⟩ := hpre a δ (ha.trans_le hrr₅) hη0 hη₅
  obtain ⟨hqs, hqim, -, -, hz1, -, -⟩ := hroot δ hδ hδ1 (s : ℂ) (a : ℂ) (hsC.trans_le hrr₁) (haC.trans_le hrr₁)
  rw [← hσeq] at hz1
  have hfac := regR_factor (σ := sigmaDelta δ a) (δ := δ) (s := (s : ℂ)) (a := (a : ℂ))
    (by simpa using neg_lt_zero.mpr hσpos |>.trans_le le_rfl) hqim hz1
  set V := virV (s : ℂ) (a : ℂ) with hVdef
  have hb16 : V + Complex.I / 2 ∈ bandUpper (1 / 16) := by
    change |(V + Complex.I / 2).im - 1 / 2| < 1 / 16
    simp [hVim]
  have hb0 : 0 < (V + Complex.I / 2).im := by simp [hVim]
  have hbη : (V + Complex.I / 2).im < 1 / 2 + etaDelta δ := by simp [hVim]; linarith
  have hup : upperAmp δ F k (V + Complex.I / 2) =
      (1 - ((1 - δ : ℝ) : ℂ) * zetaD (V + Complex.I / 2)) ^ (-(1 / 2 : ℂ)) *
        smoothAmp F k (V + Complex.I / 2) := upperAmp_eq hδ hδ10 F k hb16 hbη
  have hslit := one_sub_one_sub_delta_zetaD_mem_slitPlane hδ hδ4 hb0 hbη
  have hconjp : starRingEnd ℂ ((1 - ((1 - δ : ℝ) : ℂ) * zetaD (V + Complex.I / 2)) ^ (-(1 / 2 : ℂ))) =
      (1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl V) ^ (-(1 / 2 : ℂ)) := by
    have h12 : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
      rw [map_neg, map_div₀, map_one, map_ofNat]
    have h := Complex.cpow_conj _ (-(1 / 2 : ℂ)) (Complex.mem_slitPlane_iff_arg.mp hslit).1
    rw [h12] at h
    rw [h, Complex.conj_conj]
    congr 1
    unfold zetaDRefl
    rw [hVc]
    simp only [map_sub, map_one, map_mul, Complex.conj_ofReal]
  unfold ampB
  rw [hψ, hVc, hup, map_mul, hconjp, hfac]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampB_smooth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampB_smooth_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampB_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampB_smooth

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampB_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampB_edge

end FormalResearch.ModularBootstrap.FiveTerm
