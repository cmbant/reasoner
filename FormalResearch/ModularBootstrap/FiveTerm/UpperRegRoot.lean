module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperSigmaHol
public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuRegulariser

/-!
# The regulariser root as an explicit jointly smooth function of `(s, a)` (C11 (2), `cts:regI-vdC`; `E4`)

`upperCfu_regulariser_root` produces, for each real `(a, δ)`, an *existential* `R` with `(1 - (1-δ) ζ_D^refl(V(s; a))) R² = s + iσ_δ(a)`.
For `C¹` dependence of `C_pre` on `x` through `a(x)` we need `R` as an explicit function of `(s, a)`:

`D(s, a) = s f(s, a) + iβ`  (`f = slitSlope`, `β = δ/(2-δ)`),  `D(-iσ̃, a) = 0` (`σ̃ = sigmaHol (a, β)`),
`D = (s + iσ̃) Dq` with the divided difference `Dq(s, a) = ∫_0^1 ∂_s D(z₀ + t(s - z₀), a) dt`, `z₀ = -iσ̃`,
`q(s, a) = -i(2-δ) Dq(s, a)/(1 - i s f(s, a))`, `R = q^{-1/2}`.

Here: the definitions and local smoothness (`regDq`, `regQ`, `regR` are `C¹` jointly in `(s, a)` on a polydisc).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip FormalResearch.SignUncertainty.CtChart

/-- `∂_s (s f(s, a))`, `f = slitSlope`. -/
noncomputable def regDp (p : ℂ × ℂ) : ℂ := slitSlope p + p.1 * (fderiv ℂ slitSlope p) (1, 0)

/-- The zero `z₀ = -iσ̃(a, β)` of `D(·, a)`. -/
noncomputable def regZ0 (β a : ℂ) : ℂ := -(Complex.I * sigmaHol (a, β))

/-- The divided difference `Dq(s, a) = D(s, a)/(s - z₀)`, `D = s f + iβ`, as a segment integral of `∂_s D`. -/
noncomputable def regDq (β : ℂ) (s a : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, regDp (regZ0 β a + (t : ℂ) * (s - regZ0 β a), a)

/-- `q(s, a) = -i(2-δ) Dq(s, a)/(1 - i s f(s, a))` (`β = δ/(2-δ)`). -/
noncomputable def regQ (δ : ℝ) (s a : ℂ) : ℂ :=
  -(Complex.I * ((2 - δ : ℝ) : ℂ)) * regDq (((δ / (2 - δ) : ℝ)) : ℂ) s a /
    (1 - Complex.I * (s * slitSlope (s, a)))

/-- The explicit regulariser root `R = q^{-1/2}`. -/
noncomputable def regR (δ : ℝ) (s a : ℂ) : ℂ := (regQ δ s a) ^ (-(1 / 2 : ℂ))

lemma contDiffAt_regDp : ContDiffAt ℂ ∞ regDp (0, 0) := by
  have h1 := contDiffAt_slitSlope
  have h2 : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => (fderiv ℂ slitSlope p) (1, 0)) (0, 0) :=
    (h1.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const
  exact h1.add (contDiff_fst.contDiffAt.mul h2)

lemma eventually_contDiffAt_one_slitSlope : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ContDiffAt ℂ 1 slitSlope p :=
  (contDiffAt_slitSlope.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)

lemma eventually_contDiffAt_one_regDp : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ContDiffAt ℂ 1 regDp p :=
  (contDiffAt_regDp.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)

/-- The slope `κ = f(0, 0) = (1/D_0) π/(2√2)`. -/
noncomputable abbrev regKappa : ℝ := 1 / virD0 * (π / (2 * √2))

lemma regKappa_pos : 0 < regKappa := by
  unfold regKappa; positivity [virD0_pos, Real.pi_pos]

lemma regDp_zero : regDp (0, 0) = (regKappa : ℂ) := by
  unfold regDp
  simp [slitSlope_zero]

/-- A polydisc `‖(s, a)‖ < R₀` on which `f = slitSlope` and `∂_s(s f)` are `C¹`, `∂_s (s f)` is within `κ/32` of `κ`, and
the chart `V(s; a)` stays in the ball of `exists_chart_ball`. -/
lemma exists_regChart : ∃ R₀ ρ : ℝ, 0 < R₀ ∧ 0 < ρ ∧ (∀ v : ℂ, ‖v‖ < ρ →
      |v.im| < 1 / 2 ∧ ‖Complex.sinh ((π : ℂ) * v)‖ < 1 / 2 ∧ ‖yVirC v‖ < 1 / 16) ∧
    ∀ p : ℂ × ℂ, ‖p‖ < R₀ → ContDiffAt ℂ 1 slitSlope p ∧ ContDiffAt ℂ 1 regDp p ∧
      ‖regDp p - (regKappa : ℂ)‖ < regKappa / 32 ∧ ‖virV p.1 p.2‖ < ρ := by
  obtain ⟨ρ, hρ, hchart⟩ := exists_chart_ball
  have hκ := regKappa_pos
  have h1 : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ‖regDp p - (regKappa : ℂ)‖ < regKappa / 32 := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => ‖regDp p - (regKappa : ℂ)‖) (0, 0) :=
      (contDiffAt_regDp.continuousAt.sub continuousAt_const).norm
    refine hc.eventually_lt continuousAt_const ?_
    change ‖regDp (0, 0) - (regKappa : ℂ)‖ < regKappa / 32
    rw [regDp_zero, sub_self, norm_zero]; positivity
  have h2 : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ‖virV p.1 p.2‖ < ρ := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => ‖virV p.1 p.2‖) (0, 0) := contDiffAt_virV.continuousAt.norm
    refine hc.eventually_lt continuousAt_const ?_
    change ‖virV 0 0‖ < ρ
    rw [virV_zero_zero]; simpa using hρ
  obtain ⟨R₀, hR₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_contDiffAt_one_slitSlope.and (eventually_contDiffAt_one_regDp.and (h1.and h2)))
  refine ⟨R₀, ρ, hR₀, hρ, hchart, fun p hp => ?_⟩
  have := hball p (by rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl]; exact mem_ball_zero_iff.mpr hp)
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩

/-- `w ↦ w f(w, a)` has derivative `regDp (w, a)` where `f = slitSlope` is `C¹` at `(w, a)`. -/
lemma hasDerivAt_mul_slitSlope {w a : ℂ} (h : ContDiffAt ℂ 1 slitSlope (w, a)) :
    HasDerivAt (fun w : ℂ => w * slitSlope (w, a)) (regDp (w, a)) w := by
  have hd : HasFDerivAt slitSlope (fderiv ℂ slitSlope (w, a)) (w, a) :=
    (h.differentiableAt (by simp)).hasFDerivAt
  have hw : HasDerivAt (fun w : ℂ => (w, a)) ((1 : ℂ), (0 : ℂ)) w :=
    (hasDerivAt_id w).prodMk (hasDerivAt_const w a)
  have hg : HasDerivAt (fun w : ℂ => slitSlope (w, a)) ((fderiv ℂ slitSlope (w, a)) (1, 0)) w :=
    HasFDerivAt.comp_hasDerivAt (l := slitSlope) (f := fun w : ℂ => (w, a)) w hd hw
  have := (hasDerivAt_id w).mul hg
  refine this.congr_deriv ?_
  simp [regDp]

/-- A point of the segment `[z₀, s]` stays in the polydisc. -/
lemma norm_segment_lt {R₀ : ℝ} {s z₀ a : ℂ} (hs : ‖(s, a)‖ < R₀) (hz : ‖(z₀, a)‖ < R₀) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖(z₀ + (t : ℂ) * (s - z₀), a)‖ < R₀ := by
  have hz' : ‖z₀‖ < R₀ := lt_of_le_of_lt (norm_fst_le (z₀, a)) hz
  have hs' : ‖s‖ < R₀ := lt_of_le_of_lt (norm_fst_le (s, a)) hs
  have ha : ‖a‖ < R₀ := lt_of_le_of_lt (norm_snd_le (z₀, a)) hz
  rw [Prod.norm_def, max_lt_iff]
  refine ⟨?_, ha⟩
  have h : z₀ + (t : ℂ) * (s - z₀) = ((1 - t : ℝ) : ℂ) * z₀ + ((t : ℝ) : ℂ) * s := by push_cast; ring
  dsimp only
  rw [h]
  calc ‖((1 - t : ℝ) : ℂ) * z₀ + ((t : ℝ) : ℂ) * s‖
      ≤ ‖((1 - t : ℝ) : ℂ) * z₀‖ + ‖((t : ℝ) : ℂ) * s‖ := norm_add_le _ _
    _ = (1 - t) * ‖z₀‖ + t * ‖s‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2]),
          Real.norm_of_nonneg ht.1]
    _ < R₀ := by
        have hm : max ‖z₀‖ ‖s‖ < R₀ := max_lt hz' hs'
        have h1 := le_max_left ‖z₀‖ ‖s‖
        have h2 := le_max_right ‖z₀‖ ‖s‖
        nlinarith only [hm, h1, h2, ht.1, ht.2, mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h1),
          mul_nonneg ht.1 (sub_nonneg.mpr h2)]

/-- Segment identity: `s f(s, a) - z₀ f(z₀, a) = (s - z₀) ∫_0^1 ∂_s D (z₀ + t(s - z₀), a) dt`. -/
lemma regDq_ftc {R₀ : ℝ}
    (hch : ∀ p : ℂ × ℂ, ‖p‖ < R₀ → ContDiffAt ℂ 1 slitSlope p ∧ ContDiffAt ℂ 1 regDp p)
    {s z₀ a : ℂ} (hs : ‖(s, a)‖ < R₀) (hz : ‖(z₀, a)‖ < R₀) :
    s * slitSlope (s, a) - z₀ * slitSlope (z₀, a) =
      (s - z₀) * ∫ t in (0 : ℝ)..1, regDp (z₀ + (t : ℂ) * (s - z₀), a) := by
  have hseg := fun t (ht : t ∈ Icc (0 : ℝ) 1) => norm_segment_lt hs hz ht
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (z₀ + (t : ℂ) * (s - z₀)) *
      slitSlope (z₀ + (t : ℂ) * (s - z₀), a)) (regDp (z₀ + (t : ℂ) * (s - z₀), a) * (s - z₀)) t := by
    intro t ht
    have h1 := hasDerivAt_mul_slitSlope (hch _ (hseg t ht)).1
    have hw : HasDerivAt (fun τ : ℂ => z₀ + τ * (s - z₀)) (s - z₀) (t : ℂ) := by
      have := ((hasDerivAt_id (t : ℂ)).mul_const (s - z₀)).const_add z₀
      simpa using this
    have h2 := h1.comp (t : ℂ) hw
    exact h2.comp_ofReal
  have hcont : ContinuousOn (fun t : ℝ => regDp (z₀ + (t : ℂ) * (s - z₀), a) * (s - z₀)) (Icc (0 : ℝ) 1) := by
    intro t ht
    have h1 : ContinuousAt regDp (z₀ + (t : ℂ) * (s - z₀), a) := (hch _ (hseg t ht)).2.continuousAt
    have h2 : ContinuousAt (fun t : ℝ => (z₀ + (t : ℂ) * (s - z₀), a)) t :=
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).prodMk continuous_const).continuousAt
    exact ((ContinuousAt.comp (g := regDp) (f := fun t : ℝ => (z₀ + (t : ℂ) * (s - z₀), a)) h1 h2).mul
      continuousAt_const).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun t : ℝ => (z₀ + (t : ℂ) * (s - z₀)) * slitSlope (z₀ + (t : ℂ) * (s - z₀), a))
    (f' := fun t : ℝ => regDp (z₀ + (t : ℂ) * (s - z₀), a) * (s - z₀))
    (fun t ht => hder t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero, add_sub_cancel] at hftc
  rw [intervalIntegral.integral_mul_const] at hftc
  rw [← hftc]; ring

lemma regDp_segment_integrable {R₀ : ℝ}
    (hch : ∀ p : ℂ × ℂ, ‖p‖ < R₀ → ContDiffAt ℂ 1 regDp p)
    {s z₀ a : ℂ} (hs : ‖(s, a)‖ < R₀) (hz : ‖(z₀, a)‖ < R₀) :
    IntervalIntegrable (fun t : ℝ => regDp (z₀ + (t : ℂ) * (s - z₀), a)) volume 0 1 := by
  have hcont : ContinuousOn (fun t : ℝ => regDp (z₀ + (t : ℂ) * (s - z₀), a)) (Icc (0 : ℝ) 1) := by
    intro t ht
    have h1 : ContinuousAt regDp (z₀ + (t : ℂ) * (s - z₀), a) := (hch _ (norm_segment_lt hs hz ht)).continuousAt
    have h2 : ContinuousAt (fun t : ℝ => (z₀ + (t : ℂ) * (s - z₀), a)) t :=
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).prodMk continuous_const).continuousAt
    exact (ContinuousAt.comp (g := regDp) (f := fun t : ℝ => (z₀ + (t : ℂ) * (s - z₀), a)) h1 h2).continuousWithinAt
  exact hcont.intervalIntegrable_of_Icc zero_le_one

/-- `‖Dq - κ‖ ≤ κ/32` when `∂_s D` is within `κ/32` of `κ` on the segment. -/
lemma regDq_sub_kappa_le {R₀ : ℝ}
    (hch : ∀ p : ℂ × ℂ, ‖p‖ < R₀ → ContDiffAt ℂ 1 regDp p ∧ ‖regDp p - (regKappa : ℂ)‖ < regKappa / 32)
    (β : ℂ) {s a : ℂ} (hs : ‖(s, a)‖ < R₀) (hz : ‖(regZ0 β a, a)‖ < R₀) :
    ‖regDq β s a - (regKappa : ℂ)‖ ≤ regKappa / 32 := by
  have hint := regDp_segment_integrable (fun p hp => (hch p hp).1) hs hz
  have h1 : regDq β s a - (regKappa : ℂ) =
      ∫ t in (0 : ℝ)..1, (regDp (regZ0 β a + (t : ℂ) * (s - regZ0 β a), a) - (regKappa : ℂ)) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const]
    simp [regDq]
  rw [h1]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t : ℝ => regDp (regZ0 β a + (t : ℂ) * (s - regZ0 β a), a) - (regKappa : ℂ)) (C := regKappa / 32)
    (fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact (hch _ (norm_segment_lt hs hz ⟨ht.1.le, ht.2⟩)).2.le)
  simpa using this

lemma exists_sigmaHol_small {R : ℝ} (hR : 0 < R) : ∃ ε : ℝ, 0 < ε ∧ ∀ a β : ℂ, ‖a‖ < ε → ‖β‖ < ε →
    ‖sigmaHol (a, β)‖ < R ∧ ContDiffAt ℂ 1 sigmaHol (a, β) ∧ sigmaEq (sigmaHol (a, β), (a, β)) = 0 := by
  have h1 : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ‖sigmaHol p‖ < R := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => ‖sigmaHol p‖) (0, 0) := contDiffAt_sigmaHol.continuousAt.norm
    refine hc.eventually_lt continuousAt_const ?_
    change ‖sigmaHol (0, 0)‖ < R
    rw [sigmaHol_zero]; simpa using hR
  have h2 : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ContDiffAt ℂ 1 sigmaHol p :=
    (contDiffAt_sigmaHol.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and (h2.and sigmaHol_eq))
  refine ⟨ε, hε, fun a β ha hβ => ?_⟩
  have := hball (a, β) (by
    rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl]
    exact mem_ball_zero_iff.mpr (by rw [Prod.norm_def, max_lt_iff]; exact ⟨ha, hβ⟩))
  exact ⟨this.1, this.2.1, this.2.2⟩

lemma contDiffAt_regZ0 {β a : ℂ} (h : ContDiffAt ℂ 1 sigmaHol (a, β)) :
    ContDiffAt ℂ 1 (fun a : ℂ => regZ0 β a) a := by
  unfold regZ0
  have h2 : ContDiffAt ℂ 1 sigmaHol ((fun a : ℂ => (a, β)) a) := h
  exact (contDiffAt_const.mul (ContDiffAt.comp (g := sigmaHol) (f := fun a : ℂ => (a, β)) a h2
    (contDiff_id.prodMk contDiff_const).contDiffAt)).neg

/-- `Dq` is `C¹` jointly in `(s, a)` on the polydisc. -/
lemma contDiffAt_regDq {R₀ : ℝ} (hch : ∀ p : ℂ × ℂ, ‖p‖ < R₀ → ContDiffAt ℂ 1 regDp p)
    {β s a : ℂ} (hσ : ContDiffAt ℂ 1 sigmaHol (a, β)) (hs : ‖(s, a)‖ < R₀) (hz : ‖(regZ0 β a, a)‖ < R₀) :
    ContDiffAt ℂ 1 (fun u : ℂ × ℂ => regDq β u.1 u.2) (s, a) := by
  have hz0 : ContDiffAt ℂ 1 (fun p : (ℂ × ℂ) × ℂ => regZ0 β p.1.2) ((s, a), (0 : ℂ)) :=
    ContDiffAt.comp (g := fun a : ℂ => regZ0 β a) (f := fun p : (ℂ × ℂ) × ℂ => p.1.2) ((s, a), (0 : ℂ))
      (contDiffAt_regZ0 hσ) (contDiff_snd.comp contDiff_fst).contDiffAt
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℂ ((((1 : ℕ) : ℕ∞)) : WithTop ℕ∞)
      (fun p : (ℂ × ℂ) × ℂ => regDp (regZ0 β p.1.2 + p.2 * (p.1.1 - regZ0 β p.1.2), p.1.2)) ((s, a), (t : ℂ)) := by
    intro t ht
    have hz1 : ContDiffAt ℂ 1 (fun p : (ℂ × ℂ) × ℂ => regZ0 β p.1.2) ((s, a), (t : ℂ)) :=
      ContDiffAt.comp (g := fun a : ℂ => regZ0 β a) (f := fun p : (ℂ × ℂ) × ℂ => p.1.2) ((s, a), (t : ℂ))
        (contDiffAt_regZ0 hσ) (contDiff_snd.comp contDiff_fst).contDiffAt
    have hm : ContDiffAt ℂ 1 (fun p : (ℂ × ℂ) × ℂ =>
        (regZ0 β p.1.2 + p.2 * (p.1.1 - regZ0 β p.1.2), p.1.2)) ((s, a), (t : ℂ)) :=
      (hz1.add (contDiff_snd.contDiffAt.mul ((contDiff_fst.comp contDiff_fst).contDiffAt.sub hz1))).prodMk
        (contDiff_snd.comp contDiff_fst).contDiffAt
    have hd := hch _ (norm_segment_lt hs hz ht)
    have := ContDiffAt.comp (g := regDp) (f := fun p : (ℂ × ℂ) × ℂ =>
        (regZ0 β p.1.2 + p.2 * (p.1.1 - regZ0 β p.1.2), p.1.2)) ((s, a), (t : ℂ)) hd hm
    exact this
  have := contDiffAt_segInt_nat (E := ℂ × ℂ) (u0 := (s, a))
    (F := fun u τ => regDp (regZ0 β u.2 + τ * (u.1 - regZ0 β u.2), u.2)) 1 hn
  simpa [regDq] using this

/-- **The explicit regulariser root.**  There are `r, δ₀, C > 0` such that for `0 < δ < δ₀` and all complex `(s, a)` with
`‖s‖, ‖a‖ < r`: `q(s, a)` lies in the lower half plane, `R = q^{-1/2}` is `C¹` jointly in `(s, a)`, `0 ≠ ‖R‖ ≤ C`, and
`(1 - (1-δ) ζ_D^refl(V(s; a))) R² = s + iσ̃(a)` with `σ̃(a) = sigmaHol (a, δ/(2-δ))` (equal to `sigmaDelta δ a` for real `a`,
`sigmaDelta_eq_sigmaHol`).  Class: proved. -/
theorem regRoot_explicit : ∃ r δ₀ C : ℝ, 0 < r ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ s a : ℂ, ‖s‖ < r → ‖a‖ < r →
      regQ δ s a ∈ slitPlane ∧ (regQ δ s a).im < 0 ∧ ‖regR δ s a‖ ≤ C ∧ regR δ s a ≠ 0 ∧
      1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s a) =
        (s + sigmaHol (a, (((δ / (2 - δ) : ℝ)) : ℂ)) * Complex.I) * regQ δ s a ∧
      (1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s a)) * regR δ s a ^ 2 =
        s + sigmaHol (a, (((δ / (2 - δ) : ℝ)) : ℂ)) * Complex.I ∧
      ContDiffAt ℂ 1 (fun p : ℂ × ℂ => regR δ p.1 p.2) (s, a) := by
  obtain ⟨R₀, ρ, hR₀, hρ, hchart, hR⟩ := exists_regChart
  obtain ⟨ε, hε, hσs⟩ := exists_sigmaHol_small (R := R₀ / 2) (half_pos hR₀)
  have hκ := regKappa_pos
  set r : ℝ := min (R₀ / 2) ε with hr
  have hrpos : 0 < r := lt_min (half_pos hR₀) hε
  refine ⟨r, min 1 ε, (regKappa / 2) ^ (-(1 / 2 : ℝ)), hrpos, lt_min one_pos hε, min_le_left _ _,
    Real.rpow_pos_of_pos (half_pos hκ) _, ?_⟩
  intro δ hδ hδ0 s a hs ha
  have hδ1 : δ < 1 := hδ0.trans_le (min_le_left _ _)
  have hδε : δ < ε := hδ0.trans_le (min_le_right _ _)
  set β : ℂ := (((δ / (2 - δ) : ℝ)) : ℂ) with hβ
  have h2δ : 0 < 2 - δ := by linarith
  have hβ0 : 0 < δ / (2 - δ) := by positivity
  have hβδ : δ / (2 - δ) < ε := by
    rw [div_lt_iff₀ h2δ]; nlinarith only [hδε, hδ1, hδ, hε]
  have hβn : ‖β‖ < ε := by
    rw [hβ, Complex.norm_real, Real.norm_of_nonneg hβ0.le]; exact hβδ
  have hrR : r ≤ R₀ / 2 := min_le_left _ _
  have hrε : r ≤ ε := min_le_right _ _
  have han : ‖a‖ < ε := lt_of_lt_of_le ha hrε
  obtain ⟨hσn, hσcd, hσeq⟩ := hσs a β han hβn
  set σ : ℂ := sigmaHol (a, β) with hσ
  have hz0 : ‖(regZ0 β a, a)‖ < R₀ := by
    rw [Prod.norm_def, max_lt_iff]
    refine ⟨?_, by linarith⟩
    change ‖-(Complex.I * σ)‖ < R₀
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul]; linarith
  have hsa : ‖(s, a)‖ < R₀ := by
    rw [Prod.norm_def, max_lt_iff]; exact ⟨by linarith, by linarith⟩
  have hch1 : ∀ p : ℂ × ℂ, ‖p‖ < R₀ → ContDiffAt ℂ 1 slitSlope p ∧ ContDiffAt ℂ 1 regDp p :=
    fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩
  have hch2 : ∀ p : ℂ × ℂ, ‖p‖ < R₀ → ContDiffAt ℂ 1 regDp p ∧ ‖regDp p - (regKappa : ℂ)‖ < regKappa / 32 :=
    fun p hp => ⟨(hR p hp).2.1, (hR p hp).2.2.1⟩
  -- the chart data at `(s, a)`
  have hV := hchart _ (hR (s, a) hsa).2.2.2
  have hyfs : yVirC (virV s a) = s * slitSlope (s, a) := (slitSlope_mul s a).symm
  have hy16 : ‖s * slitSlope (s, a)‖ < 1 / 16 := by rw [← hyfs]; exact hV.2.2
  -- `D = s f + iβ = (s - z₀) Dq`
  have hD0 : regZ0 β a * slitSlope (regZ0 β a, a) = -(Complex.I * β) := by
    have h := hσeq
    unfold sigmaEq at h
    simp only at h
    have h' : σ * slitSlope (-(Complex.I * σ), a) = β := sub_eq_zero.mp h
    unfold regZ0
    rw [← hσ]
    linear_combination (-Complex.I) * h'
  have hftc := regDq_ftc hch1 hsa hz0
  rw [hD0] at hftc
  -- bounds for `Dq`
  have hDq := regDq_sub_kappa_le hch2 β hsa hz0
  have hDq16 : ‖regDq β s a - (regKappa : ℂ)‖ < regKappa / 16 := by
    have : regKappa / 32 < regKappa / 16 := by linarith
    linarith
  obtain ⟨hne, hre, hnorm⟩ := regulariser_quotient_bounds hκ (W := 1) hDq16 (by simp) hy16
  rw [one_mul] at hne hre hnorm
  -- the quotient `q`
  set X : ℂ := regDq β s a / (1 - Complex.I * (s * slitSlope (s, a))) with hX
  have hq_eq : regQ δ s a = -(Complex.I * ((2 - δ : ℝ) : ℂ)) * X := by
    unfold regQ
    rw [← hβ, hX]; ring
  have hq_im : (regQ δ s a).im < 0 := by
    rw [hq_eq]
    have : (-(Complex.I * ((2 - δ : ℝ) : ℂ)) * X).im = -(2 - δ) * X.re := by
      simp [Complex.mul_im, Complex.mul_re]; ring
    rw [this]
    nlinarith only [hre, h2δ, hκ]
  have hq_slit : regQ δ s a ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hq_im.ne)
  have hq_ne : regQ δ s a ≠ 0 := slitPlane_ne_zero hq_slit
  have hq_norm : regKappa / 2 < ‖regQ δ s a‖ := by
    rw [hq_eq, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg h2δ.le]
    nlinarith only [hnorm, h2δ, hδ1, norm_nonneg X]
  -- the regulariser identity
  have hz1 : 1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s a) = (s - regZ0 β a) * regQ δ s a := by
    have hftc' : s * slitSlope (s, a) + Complex.I * β = (s - regZ0 β a) * regDq β s a := by
      unfold regDq; linear_combination hftc
    have h2c : (2 - (δ : ℂ)) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at this
      norm_num at this
      linarith
    have hβ2 : (2 - (δ : ℂ)) * β = (δ : ℂ) := by
      rw [hβ]; push_cast; field_simp
    rw [zetaDRefl_chart hV.1 hV.2.1 (by linarith [hV.2.2]), hyfs]
    unfold regQ
    rw [← hβ]
    push_cast
    generalize s * slitSlope (s, a) = y at hftc' hne ⊢
    field_simp
    linear_combination (-(Complex.I * (2 - (δ : ℂ)))) * hftc' - hβ2 + ((2 - (δ : ℂ)) * β) * Complex.I_sq
  have hRsq : regR δ s a ^ 2 = (regQ δ s a)⁻¹ := by
    have h := Complex.cpow_nat_mul (regQ δ s a) 2 (-(1 / 2 : ℂ))
    rw [show ((2 : ℕ) : ℂ) * (-(1 / 2 : ℂ)) = -1 by norm_num, Complex.cpow_neg_one] at h
    exact h.symm
  have hz1' : 1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s a) = (s + σ * Complex.I) * regQ δ s a := by
    rw [hz1]; unfold regZ0; rw [← hσ]; ring
  refine ⟨hq_slit, hq_im, ?_, ?_, hz1', ?_, ?_⟩
  · unfold regR
    rw [Complex.norm_cpow_of_ne_zero hq_ne]
    have hre : (-(1 / 2 : ℂ)).re = -(1 / 2) := by norm_num
    have him : (-(1 / 2 : ℂ)).im = 0 := by norm_num
    rw [hre, him, mul_zero, Real.exp_zero, div_one]
    exact Real.rpow_le_rpow_of_nonpos (half_pos hκ) hq_norm.le (by norm_num)
  · exact fun h => hq_ne ((Complex.cpow_eq_zero_iff _ _).mp h).1
  · rw [hz1', hRsq, mul_assoc, mul_inv_cancel₀ hq_ne, mul_one]
  · have hdq := contDiffAt_regDq (fun p hp => (hch1 p hp).2) hσcd hsa hz0
    have hsl : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => slitSlope p) (s, a) := (hch1 _ hsa).1
    have hden : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => 1 - Complex.I * (p.1 * slitSlope p)) (s, a) :=
      contDiffAt_const.sub (contDiffAt_const.mul (contDiff_fst.contDiffAt.mul hsl))
    have hQ : ContDiffAt ℂ 1 (fun p : ℂ × ℂ => regQ δ p.1 p.2) (s, a) := by
      unfold regQ
      rw [← hβ]
      exact (contDiffAt_const.mul hdq).div hden hne
    have hG : ContDiffAt ℂ 1 (fun z : ℂ => z ^ (-(1 / 2 : ℂ))) (regQ δ s a) :=
      ((analyticAt_id (𝕜 := ℂ)).cpow (analyticAt_const (v := (-(1 / 2 : ℂ)))) hq_slit).contDiffAt
    exact ContDiffAt.comp (g := fun z : ℂ => z ^ (-(1 / 2 : ℂ))) (f := fun p : ℂ × ℂ => regQ δ p.1 p.2) (s, a) hG hQ

/-- **Principal-root factorisation** for real `a`: if `σ̃(a) = σ > 0` and `Im s > -σ`, then
`(1 - (1-δ) ζ_D^refl(V(s; a)))^{-1/2} = (s + iσ)^{-1/2} R(s, a)`. -/
lemma regR_factor {δ : ℝ} {s a : ℂ} {σ : ℝ} (hs : -σ < s.im)
    (hq_im : (regQ δ s a).im < 0)
    (hz : 1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s a) = (s + (σ : ℂ) * Complex.I) * regQ δ s a) :
    (1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl (virV s a)) ^ (-(1 / 2 : ℂ)) =
      (s + (σ : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * regR δ s a := by
  have hp_im : 0 < (s + (σ : ℂ) * Complex.I).im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      Complex.I_re, mul_one, mul_zero, add_zero]
    linarith
  have harg1 : (regQ δ s a).arg < 0 := Complex.arg_neg_iff.mpr hq_im
  have harg2 : 0 ≤ (s + (σ : ℂ) * Complex.I).arg := Complex.arg_nonneg_iff.mpr hp_im.le
  rw [hz, Complex.mul_cpow ⟨by linarith [Complex.neg_pi_lt_arg (regQ δ s a)],
    by linarith [Complex.arg_le_pi (s + (σ : ℂ) * Complex.I)]⟩]
  rfl

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.regRoot_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regRoot_explicit

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.regR_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regR_factor

end FormalResearch.ModularBootstrap.FiveTerm
