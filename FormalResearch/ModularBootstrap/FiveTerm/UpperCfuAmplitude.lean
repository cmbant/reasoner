module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCfuRegulariser
public import FormalResearch.ModularBootstrap.FiveTerm.OuterS3Assembly
public import FormalResearch.ModularBootstrap.Upper.Hankel.EdgeRepresentation

/-!
# The reflected Region-I amplitude in the exact CFU chart

C11 (2), `cts:regI-vdC`, lines 966-975. The conjugated Hankel amplitude splits as
`(1 - (1-δ) ζ_D)^{-1/2} · Ĝ` with `Ĝ` holomorphic and bounded near `b = i/2`
(the smooth part of the stripped envelope, the comb remainder `e^F`, `e^{-3/2 φ_{ξ_*}}`
and the Hankel factor); the first factor is the regulariser of `UpperCfuRegulariser`.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip
open FormalResearch.ModularBootstrap.Upper.Hankel

/-- Reflection principle for differentiability: `u ↦ conj (g (conj u))`. -/
lemma differentiableAt_conj_conj {g : ℂ → ℂ} {u : ℂ} (hg : DifferentiableAt ℂ g (starRingEnd ℂ u)) :
    DifferentiableAt ℂ (fun w => starRingEnd ℂ (g (starRingEnd ℂ w))) u := by
  have h := hg.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at h
  have hc : Tendsto (fun w : ℂ => starRingEnd ℂ w) (𝓝[≠] u) (𝓝[≠] (starRingEnd ℂ u)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun h => hw (by simpa using congrArg (starRingEnd ℂ) h)
  have h2 := (Complex.continuous_conj.continuousAt.tendsto.comp (h.comp hc))
  refine (hasDerivAt_iff_tendsto_slope.mpr (h2.congr' ?_)).differentiableAt
  filter_upwards with w
  simp only [Function.comp, slope_def_field, map_div₀, map_sub, Complex.conj_conj]

/-- A complex-differentiable function which is real on a real neighbourhood has real derivative there. -/
lemma deriv_im_eq_zero_of_real {g : ℂ → ℂ} {s : ℝ} (hd : DifferentiableAt ℂ g (s : ℂ))
    (hev : ∀ᶠ t : ℝ in 𝓝 s, (g (t : ℂ)).im = 0) : (deriv g (s : ℂ)).im = 0 := by
  have hc : HasDerivAt (fun t : ℝ => g (t : ℂ)) (deriv g (s : ℂ)) s := hd.hasDerivAt.comp_ofReal
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hc
  have h0 : HasDerivAt (fun t : ℝ => (g (t : ℂ)).im) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun t ht => ht)
  exact hi.unique h0

lemma differentiableOn_hankelEps : DifferentiableOn ℂ hankelEps {z : ℂ | 0 < z.im} := by
  intro z hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ => hankelR (-Complex.I * w)) z := by
    refine (differentiableOn_hankelR.differentiableAt ?_).comp z (by fun_prop)
    exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hz)
  unfold hankelEps
  exact ((h1.sub (differentiableAt_const _)).div_const _).differentiableWithinAt

/-- The Region-I amplitude whose conjugate enters the Hankel formula `upperCfu_hankel_of_edgeHyp`. -/
noncomputable def upperAmp (δ : ℝ) (F : ℂ → ℂ) (k : ℝ) (b : ℂ) : ℂ :=
  EeExt δ b * Complex.exp (DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b) *
    b ^ (1 / 2 : ℂ) * (1 + hankelEps ((k : ℂ) * b))

/-- The `δ`-independent smooth part of the stripped envelope together with the nominal comb phase. -/
noncomputable def ampFix (b : ℂ) : ℂ :=
  (1 + zetaD b ^ 2) ^ 2 / (R4cStrip b * Complex.exp (logGhatRefl b)) *
    Complex.exp (-((3 / 2 : ℂ) * phiY xiStar b))

private lemma ball_half_subset_band {ρ : ℝ} (hρ : ρ ≤ 1 / 32) :
    closedBall (Complex.I / 2) ρ ⊆ bandUpper (1 / 8) := by
  intro b hb
  have h1 : ‖b - Complex.I / 2‖ ≤ ρ := by simpa [dist_eq_norm] using hb
  have h2 : |(b - Complex.I / 2).im| ≤ ‖b - Complex.I / 2‖ := Complex.abs_im_le_norm _
  have h3 : (b - Complex.I / 2).im = b.im - 1 / 2 := by simp
  rw [h3] at h2
  change |b.im - 1 / 2| < 1 / 8
  linarith

private lemma band_subset_imStrip' : bandUpper (1 / 8) ⊆ imStrip := fun b hb => by
  have := abs_lt.mp (show |b.im - 1 / 2| < 1 / 8 from hb)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma ampFix_eq (δ : ℝ) (b : ℂ) :
    ampFix b = EsmExt δ b * Complex.exp (DeltaPhi δ b) * Complex.exp (-((3 / 2 : ℂ) * phiY xiStar b)) := by
  unfold ampFix EsmExt
  have : Complex.exp (-DeltaPhi δ b) * Complex.exp (DeltaPhi δ b) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (-((1 + zetaD b ^ 2) ^ 2 / (R4cStrip b * Complex.exp (logGhatRefl b)) *
    Complex.exp (-((3 / 2 : ℂ) * phiY xiStar b)))) * this

lemma differentiableOn_ampFix : DifferentiableOn ℂ ampFix (bandUpper (1 / 8)) := by
  have hδ0 : (0 : ℝ) < 1 / 20 := by norm_num
  have hδ1 : (1 / 20 : ℝ) < 1 / 4 := by norm_num
  have h1 := differentiableOn_EsmExt hδ0 hδ1
  have h2 := (differentiableOn_DeltaPhi_imStrip hδ0 hδ1).mono band_subset_imStrip'
  have h3 : DifferentiableOn ℂ (fun b => phiY xiStar b) (bandUpper (1 / 8)) := fun b hb =>
    (hasDerivAt_phiY (band_subset_imStrip' hb)).differentiableAt.differentiableWithinAt
  refine DifferentiableOn.congr ((h1.mul h2.cexp).mul ((differentiableOn_const _).mul h3).neg.cexp)
    fun b _ => ampFix_eq (1 / 20) b

lemma exists_ampFix_bound : ∃ M : ℝ, ∀ b ∈ closedBall (Complex.I / 2) (1 / 32), ‖ampFix b‖ ≤ M :=
  (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (differentiableOn_ampFix.continuousOn.mono (ball_half_subset_band le_rfl))

/-- Factorisation of the amplitude: regulariser times a smooth factor. -/
lemma upperAmp_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) (F : ℂ → ℂ) (k : ℝ) {b : ℂ}
    (hb : b ∈ bandUpper (1 / 16)) (hlt : b.im < 1 / 2 + etaDelta δ) :
    upperAmp δ F k b = (1 - ((1 - δ : ℝ) : ℂ) * zetaD b) ^ (-(1 / 2 : ℂ)) *
      (ampFix b * Complex.exp (F b) * b ^ (1 / 2 : ℂ) * (1 + hankelEps ((k : ℂ) * b))) := by
  obtain ⟨_, _, hfac⟩ := EeExt_factor_EsmExt hδ0 hδ1
  unfold upperAmp
  rw [hfac b hb hlt, ampFix_eq δ b]
  have e : DeltaPhi δ b - (3 / 2 : ℂ) * phiY xiStar b + F b =
      DeltaPhi δ b + (-((3 / 2 : ℂ) * phiY xiStar b)) + F b := by ring
  rw [e, Complex.exp_add, Complex.exp_add]
  ring

/-- The smooth factor of `upperAmp`. -/
noncomputable def smoothAmp (F : ℂ → ℂ) (k : ℝ) (b : ℂ) : ℂ :=
  ampFix b * Complex.exp (F b) * b ^ (1 / 2 : ℂ) * (1 + hankelEps ((k : ℂ) * b))

private lemma im_pos_of_mem_ball {b : ℂ} (hb : b ∈ ball (Complex.I / 2) (1 / 32)) : 0 < b.im := by
  have h1 : ‖b - Complex.I / 2‖ < 1 / 32 := by simpa [dist_eq_norm] using hb
  have h2 : |(b - Complex.I / 2).im| ≤ ‖b - Complex.I / 2‖ := Complex.abs_im_le_norm _
  have h3 : (b - Complex.I / 2).im = b.im - 1 / 2 := by simp
  rw [h3] at h2
  have := (abs_le.mp h2).1
  linarith

lemma differentiableOn_smoothAmp {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)))
    {k : ℝ} (hk : 0 < k) : DifferentiableOn ℂ (smoothAmp F k) (ball (Complex.I / 2) (1 / 32)) := by
  intro b hb
  have hb0 := im_pos_of_mem_ball hb
  have hop : ball (Complex.I / 2) (1 / 32) ∈ 𝓝 b := isOpen_ball.mem_nhds hb
  have h1 : DifferentiableAt ℂ ampFix b :=
    (differentiableOn_ampFix.differentiableAt
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const))
        continuous_const |>.mem_nhds (by
          change |b.im - 1 / 2| < 1 / 8
          have h1 : ‖b - Complex.I / 2‖ < 1 / 32 := by simpa [dist_eq_norm] using hb
          have h2 : |(b - Complex.I / 2).im| ≤ ‖b - Complex.I / 2‖ := Complex.abs_im_le_norm _
          have h3 : (b - Complex.I / 2).im = b.im - 1 / 2 := by simp
          rw [h3] at h2
          linarith)))
  have h2 : DifferentiableAt ℂ F b := hF.differentiableAt hop
  have h3 : DifferentiableAt ℂ (fun w : ℂ => w ^ (1 / 2 : ℂ)) b :=
    differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inr hb0.ne'))
  have h4 : DifferentiableAt ℂ (fun w : ℂ => hankelEps ((k : ℂ) * w)) b := by
    refine (differentiableOn_hankelEps.differentiableAt ?_).comp b (by fun_prop)
    refine (isOpen_lt continuous_const Complex.continuous_im).mem_nhds ?_
    show 0 < ((k : ℂ) * b).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hk hb0
  exact ((h1.mul h2.cexp).mul h3 |>.mul ((differentiableAt_const _).add h4)).differentiableWithinAt

lemma norm_smoothAmp_le {M0 M : ℝ} (hM0 : ∀ b ∈ closedBall (Complex.I / 2) (1 / 32), ‖ampFix b‖ ≤ M0)
    {F : ℂ → ℂ} {k : ℝ} (hk : 0 < k) (hF : ∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M)
    {b : ℂ} (hb : b ∈ ball (Complex.I / 2) (1 / 32)) : ‖smoothAmp F k b‖ ≤ M0 * Real.exp M := by
  have hb0 := im_pos_of_mem_ball hb
  have hb1 : ‖b‖ ≤ 1 := by
    have h1 : ‖b - Complex.I / 2‖ < 1 / 32 := by simpa [dist_eq_norm] using hb
    have := norm_le_norm_add_norm_sub' b (Complex.I / 2)
    have h2 : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
    have h3 := norm_sub_rev b (Complex.I / 2)
    linarith [norm_add_le (b - Complex.I / 2) (Complex.I / 2), sub_add_cancel b (Complex.I / 2)]
  have hA := hM0 b (ball_subset_closedBall hb)
  have hexp : ‖Complex.exp (F b)‖ ≤ Real.exp M := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hF b hb))
  have hpow : ‖b ^ (1 / 2 : ℂ)‖ ≤ 1 := by
    have hbne : b ≠ 0 := fun h => by rw [h] at hb0; simp at hb0
    rw [Complex.norm_cpow_of_ne_zero hbne]
    have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have him : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [hre, him, mul_zero, Real.exp_zero, div_one]
    exact Real.rpow_le_one (norm_nonneg _) hb1 (by norm_num)
  have hhk : ‖1 + hankelEps ((k : ℂ) * b)‖ ≤ 1 := by
    refine norm_one_add_hankelEps_le ?_
    show 0 < ((k : ℂ) * b).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hk hb0
  unfold smoothAmp
  rw [norm_mul, norm_mul, norm_mul]
  have hM0nn : 0 ≤ M0 := (norm_nonneg _).trans hA
  calc ‖ampFix b‖ * ‖Complex.exp (F b)‖ * ‖b ^ (1 / 2 : ℂ)‖ * ‖1 + hankelEps ((k : ℂ) * b)‖
      ≤ M0 * Real.exp M * 1 * 1 := by
        gcongr
    _ = M0 * Real.exp M := by ring

/-- C11 (2), `cts:regI-vdC`, lines 966-975. Step 1 of the Region-I representation, holomorphic part: after the
change of variable `v = V(s; a)` the conjugated Hankel amplitude times the Jacobian and the linear phase
`e^{-iψ s}` equals `B(s) (s + iσ_δ)^{-1/2}` on the real segment, with `B` holomorphic on a fixed disc and
uniformly bounded by `C e^{M + Ψ r}` where `‖F‖ ≤ M` is the comb-remainder bound near `b = i/2` and `|ψ| ≤ Ψ`.
The first clause is `σ_δ(a) > 0`; the last clause records that on the real segment `V(s; a)` is real, of norm `< 1/32`, with real derivative.
It does not yet contain the Hermitian symmetry of `B` (see `UpperCfuHermitian`), the even/odd split, or the
identification of `ψ` with the saddle-linear coefficient `ψ^up_δ(a)`. -/
theorem upperCfu_amplitude_factor :
    ∃ r m δ₀ C : ℝ, 0 < r ∧ 0 < m ∧ 0 < δ₀ ∧ 0 < C ∧
      ∀ (a δ k ψ M Ψ : ℝ) (F : ℂ → ℂ), |a| < r → 0 < δ → δ < δ₀ → etaDelta δ < m * r → 0 < k →
        |ψ| ≤ Ψ → DifferentiableOn ℂ F (ball (Complex.I / 2) (1 / 32)) →
        (∀ b ∈ ball (Complex.I / 2) (1 / 32), ‖F b‖ ≤ M) →
        let σ := sigmaDelta δ a
        0 < σ ∧ ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (ball (0 : ℂ) r) ∧
          (∀ s ∈ ball (0 : ℂ) r, ‖B s‖ ≤ C * Real.exp (M + Ψ * r)) ∧
          (∀ s : ℝ, (s : ℂ) ∈ ball (0 : ℂ) r →
            B s * ((s : ℂ) + σ * Complex.I) ^ (-(1 / 2 : ℂ)) =
              starRingEnd ℂ (upperAmp δ F k (virV s (a : ℂ) + Complex.I / 2)) *
                deriv (fun t => virV t (a : ℂ)) s * Complex.exp (-(Complex.I * ψ * s))) ∧
          ∀ s : ℝ, (s : ℂ) ∈ ball (0 : ℂ) r →
            ‖virV s (a : ℂ)‖ < 1 / 32 ∧ (virV s (a : ℂ)).im = 0 ∧
              (deriv (fun t => virV t (a : ℂ)) s).im = 0 := by
  obtain ⟨r1, m1, δ1, C1, hr1, hm1, hδ1, hC1, hroot⟩ := upperCfu_regulariser_root
  obtain ⟨M0, hM0⟩ := exists_ampFix_bound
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
  obtain ⟨R2, hR2, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hVev1.and (hDev.and (hDbd.and (contDiffAt2_virV.and virV_conj))))
  set Dmax : ℝ := ‖deriv (fun σ => virV σ (0 : ℂ)) 0‖ + 1 with hDmax
  have hDmax0 : 0 < Dmax := by positivity
  set M0' : ℝ := max M0 1 with hM0'
  have hM0'' : ∀ b ∈ closedBall (Complex.I / 2) (1 / 32), ‖ampFix b‖ ≤ M0' := fun b hb =>
    (hM0 b hb).trans (le_max_left _ _)
  refine ⟨min r1 R2, m1, min δ1 (1 / 20), C1 * M0' * Dmax, lt_min hr1 hR2, hm1,
    lt_min hδ1 (by norm_num), mul_pos (mul_pos hC1 (lt_max_of_lt_right one_pos)) hDmax0, ?_⟩
  intro a δ k ψ M Ψ F ha hδ hlt hη hk hψ hFd hFb σ
  have hr_le1 : min r1 R2 ≤ r1 := min_le_left _ _
  have hr_leR : min r1 R2 ≤ R2 := min_le_right _ _
  have hlt1 : δ < 1 / 20 := hlt.trans_le (min_le_right _ _)
  obtain ⟨hσ, R, hRd, hR⟩ := hroot a δ (ha.trans_le hr_le1) hδ (hlt.trans_le (min_le_left _ _))
    (hη.trans_le (mul_le_mul_of_nonneg_left hr_le1 hm1.le))
  have hmem : ∀ s ∈ ball (0 : ℂ) (min r1 R2), (s, (a : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) R2 := by
    intro s hs
    change (s, (a : ℂ)) ∈ ball (0 : ℂ × ℂ) R2
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Complex.norm_real, Real.norm_eq_abs]
    exact ⟨(mem_ball_zero_iff.mp hs).trans_le hr_leR, ha.trans_le hr_leR⟩
  have hVs : ∀ s ∈ ball (0 : ℂ) (min r1 R2), ‖virV s (a : ℂ)‖ < 1 / 32 := fun s hs =>
    (hball _ (hmem s hs)).1
  have hVd : ∀ s ∈ ball (0 : ℂ) (min r1 R2), DifferentiableAt ℂ (fun t => virV t (a : ℂ)) s := by
    intro s hs
    exact (contDiffAt2_virV_slice (hball _ (hmem s hs)).2.2.2.1).differentiableAt (by norm_num)
  have hDd : ∀ s ∈ ball (0 : ℂ) (min r1 R2),
      DifferentiableAt ℂ (fun t => deriv (fun u => virV u (a : ℂ)) t) s := by
    intro s hs
    have hi : DifferentiableAt ℂ (fun t : ℂ => (t, (a : ℂ))) s :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact ((hball _ (hmem s hs)).2.1.differentiableAt (by norm_num)).comp s hi
  have hDb : ∀ s ∈ ball (0 : ℂ) (min r1 R2), ‖deriv (fun t => virV t (a : ℂ)) s‖ ≤ Dmax := fun s hs =>
    (hball _ (hmem s hs)).2.2.1.le
  have hFd' : DifferentiableOn ℂ (smoothAmp F k) (ball (Complex.I / 2) (1 / 32)) :=
    differentiableOn_smoothAmp hFd hk
  have hGc : ∀ u : ℂ, ‖u‖ < 1 / 32 →
      DifferentiableAt ℂ (fun w => starRingEnd ℂ (smoothAmp F k (starRingEnd ℂ w + Complex.I / 2))) u := by
    intro u hu
    have hmemb : starRingEnd ℂ u + Complex.I / 2 ∈ ball (Complex.I / 2) (1 / 32) := by
      rw [mem_ball_iff_norm, add_sub_cancel_right, Complex.norm_conj]; exact hu
    have h1 : DifferentiableAt ℂ (smoothAmp F k) (starRingEnd ℂ u + Complex.I / 2) :=
      hFd'.differentiableAt (isOpen_ball.mem_nhds hmemb)
    exact differentiableAt_conj_conj (g := fun w => smoothAmp F k (w + Complex.I / 2))
      (h1.comp (starRingEnd ℂ u) (differentiableAt_id.add_const _))
  let B : ℂ → ℂ := fun s => R s * starRingEnd ℂ (smoothAmp F k (starRingEnd ℂ (virV s (a : ℂ)) + Complex.I / 2)) *
    deriv (fun t => virV t (a : ℂ)) s * Complex.exp (-(Complex.I * ψ * s))
  have hreal : ∀ s : ℝ, (s : ℂ) ∈ ball (0 : ℂ) (min r1 R2) → (virV (s : ℂ) (a : ℂ)).im = 0 := by
    intro s hs
    have h := (hball _ (hmem _ hs)).2.2.2.2
    simp only [Complex.conj_ofReal] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  refine ⟨hσ, B, ?_, ?_, ?_, ?_⟩
  · intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    have hRs : DifferentiableAt ℂ R s := hRd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hr_le1 hs))
    have hG := (hGc (virV s (a : ℂ)) (hVs s hs)).comp s (hVd s hs)
    have hE : DifferentiableAt ℂ (fun t : ℂ => Complex.exp (-(Complex.I * ψ * t))) s :=
      ((differentiableAt_const _).mul differentiableAt_id).neg.cexp
    exact ((hRs.mul hG).mul (hDd s hs)).mul hE
  · intro s hs
    have hRb := (hR s (ball_subset_ball hr_le1 hs)).1
    have hmemb : starRingEnd ℂ (virV s (a : ℂ)) + Complex.I / 2 ∈ ball (Complex.I / 2) (1 / 32) := by
      rw [mem_ball_iff_norm, add_sub_cancel_right, Complex.norm_conj]; exact hVs s hs
    have hGb : ‖starRingEnd ℂ (smoothAmp F k (starRingEnd ℂ (virV s (a : ℂ)) + Complex.I / 2))‖ ≤
        M0' * Real.exp M := by
      rw [Complex.norm_conj]; exact norm_smoothAmp_le hM0'' hk hFb hmemb
    have hEb : ‖Complex.exp (-(Complex.I * ψ * s))‖ ≤ Real.exp (Ψ * min r1 R2) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre : (-(Complex.I * ψ * s)).re = ψ * s.im := by simp
      rw [hre]
      have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
      have h2 : ‖s‖ < min r1 R2 := mem_ball_zero_iff.mp hs
      have hΨ : 0 ≤ Ψ := (abs_nonneg ψ).trans hψ
      calc ψ * s.im ≤ |ψ * s.im| := le_abs_self _
        _ = |ψ| * |s.im| := abs_mul _ _
        _ ≤ Ψ * min r1 R2 := mul_le_mul hψ (h1.trans h2.le) (abs_nonneg _) hΨ
    have hn : ‖B s‖ = ‖R s‖ * ‖starRingEnd ℂ (smoothAmp F k (starRingEnd ℂ (virV s (a : ℂ)) + Complex.I / 2))‖ *
        ‖deriv (fun t => virV t (a : ℂ)) s‖ * ‖Complex.exp (-(Complex.I * ψ * s))‖ := by
      simp only [B, norm_mul]
    rw [hn, show C1 * M0' * Dmax * Real.exp (M + Ψ * min r1 R2) =
      C1 * (M0' * Real.exp M) * Dmax * Real.exp (Ψ * min r1 R2) by rw [Real.exp_add]; ring]
    have hM0'pos : 0 ≤ M0' := (lt_max_of_lt_right one_pos).le
    gcongr
    exact hDb s hs
  · intro s hs
    have hs' : (s : ℂ) ∈ ball (0 : ℂ) (min r1 R2) := hs
    have hcj : starRingEnd ℂ (virV (s : ℂ) (a : ℂ)) = virV (s : ℂ) (a : ℂ) := by
      have h := (hball _ (hmem _ hs')).2.2.2.2
      simp only [Complex.conj_ofReal] at h
      exact h.symm
    have hVim : (virV (s : ℂ) (a : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hcj
    set V := virV (s : ℂ) (a : ℂ) with hV
    have hδ4 : δ < 1 / 4 := by linarith
    have hδ10 : δ < 1 / 10 := by linarith
    have hb16 : V + Complex.I / 2 ∈ bandUpper (1 / 16) := by
      change |(V + Complex.I / 2).im - 1 / 2| < 1 / 16
      simp [hVim]
    have hη0 : 0 < etaDelta δ := (etaDelta_mem hδ hδ4).1
    have hb0 : 0 < (V + Complex.I / 2).im := by simp [hVim]
    have hbη : (V + Complex.I / 2).im < 1 / 2 + etaDelta δ := by simp [hVim]; linarith
    have hup : upperAmp δ F k (V + Complex.I / 2) =
        (1 - ((1 - δ : ℝ) : ℂ) * zetaD (V + Complex.I / 2)) ^ (-(1 / 2 : ℂ)) *
          smoothAmp F k (V + Complex.I / 2) := upperAmp_eq hδ hδ10 F k hb16 hbη
    have hslit := one_sub_one_sub_delta_zetaD_mem_slitPlane hδ hδ4 hb0 hbη
    have hconj : starRingEnd ℂ ((1 - ((1 - δ : ℝ) : ℂ) * zetaD (V + Complex.I / 2)) ^ (-(1 / 2 : ℂ))) =
        (1 - ((1 - δ : ℝ) : ℂ) * zetaDRefl V) ^ (-(1 / 2 : ℂ)) := by
      have h12 : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
        rw [map_neg, map_div₀, map_one, map_ofNat]
      have h := Complex.cpow_conj _ (-(1 / 2 : ℂ)) (Complex.mem_slitPlane_iff_arg.mp hslit).1
      rw [h12] at h
      rw [h, Complex.conj_conj]
      congr 1
      unfold zetaDRefl
      rw [hcj]
      simp only [map_sub, map_one, map_mul, Complex.conj_ofReal]
    have hR3 := (hR (s : ℂ) (ball_subset_ball hr_le1 hs')).2.2.2 (by simpa using hσ)
    change R s * starRingEnd ℂ (smoothAmp F k (starRingEnd ℂ V + Complex.I / 2)) *
      deriv (fun t => virV t (a : ℂ)) s * Complex.exp (-(Complex.I * ψ * s)) *
        ((s : ℂ) + σ * Complex.I) ^ (-(1 / 2 : ℂ)) = _
    rw [hcj, hup, map_mul, hconj, hR3]
    ring
  · intro s hs
    have hs' : (s : ℂ) ∈ ball (0 : ℂ) (min r1 R2) := hs
    refine ⟨hVs _ hs', hreal s hs', ?_⟩
    refine deriv_im_eq_zero_of_real (hVd _ hs') ?_
    filter_upwards [Complex.continuous_ofReal.continuousAt.tendsto.eventually
      (isOpen_ball.mem_nhds hs')] with t ht
    exact hreal t ht

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperAmp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperAmp_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperCfu_amplitude_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperCfu_amplitude_factor

end FormalResearch.ModularBootstrap.FiveTerm
