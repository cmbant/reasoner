module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperB0Limit

/-!
# `B0raw` is holomorphic in `s` on a punctured polydisc (`cts:regI-vdC`; Lemma BC, step L3a)

`B0raw(s; a)` of `UpperDesign` is an explicit expression in `V(s; a)`, `y`, `F`, `F'`, `θ_out`, `V_s`, `ψ_0(a)` with three principal
powers.  Near `(0, 0)`, `s ≠ 0`: `s F F'/y² → T₀ > 0` (the removable-singularity computation of `UpperB0Limit`, whose helper
limits are private there and are repeated here), `F/ξ_* → 1`, `1 + 6y² + y⁴ → 1`, `W → 1`: so all the radicands lie in the slit plane,
`W ≠ 0`, and `s ↦ B0raw(s; a)` is complex differentiable on `{0 < ‖s‖ < r}` for every `‖a‖ < r`.  Class: proved.
(This is what lets the identity theorem identify `B0raw` with the explicit limit amplitude `ampB0` from the real edge.)
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real ContDiff
open FormalResearch.ModularBootstrap.Upper.Saddle

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- `sinh(π v)/s → π U₀`. -/
lemma hl_sinh_div :
    Tendsto (fun p : ℂ × ℂ => Complex.sinh ((π : ℂ) * virV p.1 p.2) / p.1) sNeZeroNhds
      (𝓝 ((π : ℂ) * ((virU0 : ℝ) : ℂ))) := by
  have hv' : Tendsto (fun p : ℂ × ℂ => virV p.1 p.2) sNeZeroNhds (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_virV_nhds, eventually_virV_ne⟩
  have h1 : HasDerivAt (fun z : ℂ => (π : ℂ) * z) (π : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)
  have hd : HasDerivAt (fun z : ℂ => Complex.sinh ((π : ℂ) * z)) (π : ℂ) 0 := by
    have := h1.csinh
    simpa using this
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).comp hv'
  have hprod := hsl.mul tendsto_virU_nhds
  refine hprod.congr' ?_
  filter_upwards [eventually_ne_zero_sNeZero, eventually_virV_ne] with p hs hv
  simp only [Function.comp, slope_def_field, sub_zero, Complex.sinh_zero, mul_zero]
  rw [virV_eq_mul_virU] at hv ⊢
  have hU : virU (p.1 ^ 2) p.2 ≠ 0 := right_ne_zero_of_mul hv
  field_simp

lemma hl_ofReal_cpow_half {x : ℝ} (hx : 0 ≤ x) : ((x : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := by
  have h := Complex.ofReal_cpow hx (1 / 2 : ℝ)
  push_cast at h
  rw [← h, ← Real.sqrt_eq_rpow]

lemma hl_two_cpow_half : (2 : ℂ) ^ (1 / 2 : ℂ) = ((√2 : ℝ) : ℂ) := by
  have := hl_ofReal_cpow_half (x := 2) (by norm_num)
  simpa using this

lemma hl_R : Tendsto (fun p : ℂ × ℂ =>
    (1 + Complex.cosh ((π : ℂ) * virV p.1 p.2) ^ 2) ^ (1 / 2 : ℂ)) sNeZeroNhds (𝓝 ((√2 : ℝ) : ℂ)) := by
  have hcosh : Tendsto (fun p : ℂ × ℂ => Complex.cosh ((π : ℂ) * virV p.1 p.2)) sNeZeroNhds (𝓝 1) := by
    have hc : Continuous fun z : ℂ => Complex.cosh ((π : ℂ) * z) := by fun_prop
    have := hc.continuousAt (x := (0 : ℂ)) |>.tendsto
    simp only [mul_zero, Complex.cosh_zero] at this
    exact this.comp tendsto_virV_nhds
  have h2 : Tendsto (fun p : ℂ × ℂ => 1 + Complex.cosh ((π : ℂ) * virV p.1 p.2) ^ 2) sNeZeroNhds (𝓝 2) := by
    have := (hcosh.pow 2).const_add 1
    norm_num at this
    exact this
  have hslit : (2 : ℂ) ∈ slitPlane := by simp
  have hc := (continuousAt_cpow_const (b := (1 / 2 : ℂ)) hslit).tendsto
  rw [hl_two_cpow_half] at hc
  exact hc.comp h2

lemma hl_y : Tendsto (fun p : ℂ × ℂ => yVirC (virV p.1 p.2)) sNeZeroNhds (𝓝 0) := by
  have hc : ContinuousAt yVirC 0 :=
    (differentiableOn_yVirC.differentiableAt (isOpen_virStrip.mem_nhds (by simp))).continuousAt
  have := hc.tendsto
  rw [yVirC_zero] at this
  exact this.comp tendsto_virV_nhds

lemma hl_FC0 : virEdgeFC 0 = (xiStar : ℂ) := by
  have := virEdgeFC_ofReal 0
  simpa [edgeF_zero] using this

lemma hl_F :
    Tendsto (fun p : ℂ × ℂ => virEdgeFC (virV p.1 p.2)) sNeZeroNhds (𝓝 (xiStar : ℂ)) := by
  have hc : ContinuousAt virEdgeFC 0 :=
    (differentiableOn_virEdgeFC.differentiableAt (isOpen_virStrip.mem_nhds (by simp))).continuousAt
  have := hc.tendsto
  rw [hl_FC0] at this
  exact this.comp tendsto_virV_nhds

/-- `s F F'/y²` has the positive limit `T₀ = 4√2 ξ_*/(π U₀)`. -/
lemma hl_T : Tendsto (fun p : ℂ × ℂ =>
    p.1 * virEdgeFC (virV p.1 p.2) * virEdgeFC' (virV p.1 p.2) / yVirC (virV p.1 p.2) ^ 2)
    sNeZeroNhds (𝓝 ((4 * √2 * xiStar / (π * virU0) : ℝ) : ℂ)) := by
  have hu0 := virU0_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2c : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2.ne'
  have hlim0 : (π : ℂ) * ((virU0 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (Complex.ofReal_ne_zero.mpr hu0.ne')
  have hsinh := hl_sinh_div
  have hR := hl_R
  have h1 : Tendsto (fun p : ℂ × ℂ => (Complex.sinh ((π : ℂ) * virV p.1 p.2) / p.1)⁻¹) sNeZeroNhds
      (𝓝 (((π : ℂ) * ((virU0 : ℝ) : ℂ))⁻¹)) := hsinh.inv₀ hlim0
  have h2 : Tendsto (fun p : ℂ × ℂ =>
      ((1 + Complex.cosh ((π : ℂ) * virV p.1 p.2) ^ 2) ^ (1 / 2 : ℂ) + ((√2 : ℝ) : ℂ)) ^ 2 /
        (1 + Complex.cosh ((π : ℂ) * virV p.1 p.2) ^ 2) ^ (1 / 2 : ℂ)) sNeZeroNhds
      (𝓝 ((((√2 : ℝ) : ℂ) + ((√2 : ℝ) : ℂ)) ^ 2 / ((√2 : ℝ) : ℂ))) :=
    ((hR.add_const _).pow 2).div hR hs2c
  have h3 := (hl_F.mul h2).mul h1
  have hval : (xiStar : ℂ) * ((((√2 : ℝ) : ℂ) + ((√2 : ℝ) : ℂ)) ^ 2 / ((√2 : ℝ) : ℂ)) *
      ((π : ℂ) * ((virU0 : ℝ) : ℂ))⁻¹ = ((4 * √2 * xiStar / (π * virU0) : ℝ) : ℂ) := by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hu : ((virU0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    push_cast
    field_simp
    ring
  rw [hval] at h3
  refine h3.congr' ?_
  have hsne : ∀ᶠ p : ℂ × ℂ in sNeZeroNhds, Complex.sinh ((π : ℂ) * virV p.1 p.2) / p.1 ≠ 0 :=
    hsinh.eventually_ne hlim0
  have hRne : ∀ᶠ p : ℂ × ℂ in sNeZeroNhds,
      (1 + Complex.cosh ((π : ℂ) * virV p.1 p.2) ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := hR.eventually_ne hs2c
  have hR2ne : ∀ᶠ p : ℂ × ℂ in sNeZeroNhds,
      (1 + Complex.cosh ((π : ℂ) * virV p.1 p.2) ^ 2) ^ (1 / 2 : ℂ) + ((√2 : ℝ) : ℂ) ≠ 0 := by
    have := (hR.add_const ((√2 : ℝ) : ℂ))
    refine this.eventually_ne ?_
    intro h
    have : ((√2 : ℝ) : ℂ) + ((√2 : ℝ) : ℂ) = ((2 * √2 : ℝ) : ℂ) := by push_cast; ring
    rw [this] at h
    exact (Complex.ofReal_ne_zero.mpr (by positivity)) h
  filter_upwards [hsne, hRne, hR2ne, eventually_ne_zero_sNeZero] with p h1 h2 h3 h4
  have hsinh0 : Complex.sinh ((π : ℂ) * virV p.1 p.2) ≠ 0 := by
    intro h; apply h1; rw [h, zero_div]
  simp only [yVirC, virEdgeFC']
  rw [inv_div]
  field_simp


/-- The denominator `W` of `B0raw`, as a function of `(F, y)`. -/
noncomputable def b0W (F y : ℂ) : ℂ :=
  (F / (xiStar : ℂ)) ^ (1 / 2 : ℂ) *
    ((1 - Complex.exp (-(4 * π : ℂ) * F)) / (1 - Complex.exp (-(4 * π : ℂ) * (xiStar : ℂ)))) ^ 2 /
      ((1 - y ^ 2) * (1 + 6 * y ^ 2 + y ^ 4) ^ (1 / 2 : ℂ))

/-- Near `(0, 0)` with `s ≠ 0`: the radicands of `B0raw` are in the slit plane and `W ≠ 0`, `1 + y² ≠ 0`. -/
lemma b0raw_eventually_good : ∀ᶠ p : ℂ × ℂ in sNeZeroNhds,
    (p.1 * virEdgeFC (virV p.1 p.2) * virEdgeFC' (virV p.1 p.2) / yVirC (virV p.1 p.2) ^ 2) ∈ slitPlane ∧
    (virEdgeFC (virV p.1 p.2) / (xiStar : ℂ)) ∈ slitPlane ∧
    (1 + 6 * yVirC (virV p.1 p.2) ^ 2 + yVirC (virV p.1 p.2) ^ 4) ∈ slitPlane ∧
    b0W (virEdgeFC (virV p.1 p.2)) (yVirC (virV p.1 p.2)) ≠ 0 ∧ 1 + yVirC (virV p.1 p.2) ^ 2 ≠ 0 := by
  have hu0 := virU0_pos
  have hξ := xiStar_pos
  set T0 : ℝ := 4 * √2 * xiStar / (π * virU0) with hT0def
  have hT0 : 0 < T0 := by positivity
  have hy := hl_y
  have hF := hl_F
  have hT := hl_T
  have hξc : (xiStar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  have e1 : ∀ᶠ p : ℂ × ℂ in sNeZeroNhds, (p.1 * virEdgeFC (virV p.1 p.2) * virEdgeFC' (virV p.1 p.2) /
      yVirC (virV p.1 p.2) ^ 2) ∈ slitPlane := by
    have hs : {z : ℂ | z ∈ slitPlane} ∈ 𝓝 ((T0 : ℝ) : ℂ) :=
      Complex.isOpen_slitPlane.mem_nhds (Complex.ofReal_mem_slitPlane.mpr hT0)
    exact hT.eventually hs
  have hW1 : Tendsto (fun p : ℂ × ℂ => (virEdgeFC (virV p.1 p.2) / (xiStar : ℂ))) sNeZeroNhds (𝓝 1) := by
    have := hF.div_const (xiStar : ℂ)
    rwa [div_self hξc] at this
  have e2 : ∀ᶠ p : ℂ × ℂ in sNeZeroNhds, (virEdgeFC (virV p.1 p.2) / (xiStar : ℂ)) ∈ slitPlane :=
    hW1.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  have hy2 : Tendsto (fun p : ℂ × ℂ => 1 + 6 * yVirC (virV p.1 p.2) ^ 2 + yVirC (virV p.1 p.2) ^ 4)
      sNeZeroNhds (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℂ))).add ((hy.pow 2).const_mul 6)).add (hy.pow 4)
    simpa using this
  have e3 : ∀ᶠ p : ℂ × ℂ in sNeZeroNhds, (1 + 6 * yVirC (virV p.1 p.2) ^ 2 + yVirC (virV p.1 p.2) ^ 4) ∈ slitPlane :=
    hy2.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  have hden : (1 - Complex.exp (-(4 * π : ℂ) * (xiStar : ℂ))) ≠ 0 := by
    have := virExpDen_zero_ne
    rwa [virXPrime_zero] at this
  have hW2 : Tendsto (fun p : ℂ × ℂ =>
      ((1 - Complex.exp (-(4 * π : ℂ) * virEdgeFC (virV p.1 p.2))) /
        (1 - Complex.exp (-(4 * π : ℂ) * (xiStar : ℂ)))) ^ 2) sNeZeroNhds (𝓝 1) := by
    have h1 := (Complex.continuous_exp.tendsto _).comp (hF.const_mul (-(4 * π : ℂ)))
    have h2 := ((tendsto_const_nhds (x := (1 : ℂ))).sub h1).div_const (1 - Complex.exp (-(4 * π : ℂ) * (xiStar : ℂ)))
    have := h2.pow 2
    rw [div_self hden, one_pow] at this
    exact this
  have hW1' : Tendsto (fun p : ℂ × ℂ => (virEdgeFC (virV p.1 p.2) / (xiStar : ℂ)) ^ (1 / 2 : ℂ)) sNeZeroNhds
      (𝓝 1) := by
    have h := hW1.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ))) Complex.one_mem_slitPlane
    simpa using h
  have hW3 : Tendsto (fun p : ℂ × ℂ => (1 - yVirC (virV p.1 p.2) ^ 2) *
      (1 + 6 * yVirC (virV p.1 p.2) ^ 2 + yVirC (virV p.1 p.2) ^ 4) ^ (1 / 2 : ℂ)) sNeZeroNhds (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℂ))).sub (hy.pow 2)
    have h3 := hy2.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ))) Complex.one_mem_slitPlane
    have := h1.mul h3
    simpa using this
  have hW : Tendsto (fun p : ℂ × ℂ => b0W (virEdgeFC (virV p.1 p.2)) (yVirC (virV p.1 p.2))) sNeZeroNhds (𝓝 1) := by
    have := (hW1'.mul hW2).div hW3 one_ne_zero
    rw [show (1 : ℂ) * 1 / 1 = 1 by norm_num] at this
    exact this
  have e4 : ∀ᶠ p : ℂ × ℂ in sNeZeroNhds, b0W (virEdgeFC (virV p.1 p.2)) (yVirC (virV p.1 p.2)) ≠ 0 :=
    hW.eventually_ne one_ne_zero
  have hy1 : Tendsto (fun p : ℂ × ℂ => 1 + yVirC (virV p.1 p.2) ^ 2) sNeZeroNhds (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℂ))).add (hy.pow 2)
    simpa using this
  have e5 : ∀ᶠ p : ℂ × ℂ in sNeZeroNhds, 1 + yVirC (virV p.1 p.2) ^ 2 ≠ 0 := hy1.eventually_ne one_ne_zero
  filter_upwards [e1, e2, e3, e4, e5] with p h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

lemma slitPlane_ne_zero' {z : ℂ} (hz : z ∈ slitPlane) : z ≠ 0 := Complex.slitPlane_ne_zero hz

/-- **`s ↦ B0raw(s; a)` is complex differentiable on the punctured polydisc.**  Class: proved. -/
theorem B0raw_diffAt_s : ∃ r : ℝ, 0 < r ∧ ∀ s a : ℂ, ‖s‖ < r → ‖a‖ < r → s ≠ 0 →
    DifferentiableAt ℂ (fun s' => B0raw s' a) s := by
  -- the plain-neighbourhood facts
  have hV1 : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ContDiffAt ℂ 1 (fun q : ℂ × ℂ => virV q.1 q.2) p :=
    (contDiffAt_virV.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hD1 : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ContDiffAt ℂ 1 (fun q : ℂ × ℂ => deriv (fun σ => virV σ q.2) q.1) p :=
    (contDiffAt_virDerivS.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hVs : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), |(virV p.1 p.2).im| < 1 / 2 := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => |(virV p.1 p.2).im|) (0, 0) :=
      continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp contDiffAt_virV.continuousAt)
    refine hc.eventually_lt continuousAt_const ?_
    change |(virV 0 0).im| < 1 / 2
    rw [virV_zero_zero]; norm_num
  have hθ : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), DifferentiableAt ℂ virThetaOutC (virV p.1 p.2) := by
    have h1 : ∀ᶠ v in 𝓝 (0 : ℂ), AnalyticAt ℂ virThetaOutC v := virThetaOutC_analyticAt.eventually_analyticAt
    have h2 := contDiffAt_virV.continuousAt.tendsto
    rw [virV_zero_zero] at h2
    filter_upwards [h2.eventually h1] with p hp using hp.differentiableAt
  have hgood : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), p.1 ≠ 0 → _ :=
    (eventually_nhdsWithin_iff.mp b0raw_eventually_good)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hV1.and (hD1.and (hVs.and (hθ.and hgood))))
  refine ⟨R, hR, fun s a hs ha hs0 => ?_⟩
  have hp : (s, a) ∈ ball ((0 : ℂ), (0 : ℂ)) R := by
    rw [show ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) from rfl, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨hs, ha⟩
  obtain ⟨hv1, hd1, hvs, hth, hg⟩ := hball (s, a) hp
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg hs0
  simp only at hv1 hd1 hvs hth g1 g2 g3 g4 g5
  have hi : DifferentiableAt ℂ (fun t : ℂ => (t, a)) s := differentiableAt_id.prodMk (differentiableAt_const _)
  have hVd : DifferentiableAt ℂ (fun t : ℂ => virV t a) s :=
    DifferentiableAt.comp (g := fun q : ℂ × ℂ => virV q.1 q.2) (f := fun t : ℂ => (t, a)) s
      (hv1.differentiableAt (by simp)) hi
  have hDd : DifferentiableAt ℂ (fun t : ℂ => deriv (fun σ => virV σ a) t) s :=
    DifferentiableAt.comp (g := fun q : ℂ × ℂ => deriv (fun σ => virV σ q.2) q.1) (f := fun t : ℂ => (t, a)) s
      (hd1.differentiableAt (by simp)) hi
  have hstrip : (virV s a) ∈ {z : ℂ | |z.im| < 1 / 2} := hvs
  have hopen : {z : ℂ | |z.im| < 1 / 2} ∈ 𝓝 (virV s a) := isOpen_virStrip.mem_nhds hvs
  have hyd : DifferentiableAt ℂ (fun t : ℂ => yVirC (virV t a)) s :=
    (differentiableOn_yVirC.differentiableAt hopen).comp (g := yVirC) s hVd
  have hFd : DifferentiableAt ℂ (fun t : ℂ => virEdgeFC (virV t a)) s :=
    (differentiableOn_virEdgeFC.differentiableAt hopen).comp (g := virEdgeFC) s hVd
  have hFd' : DifferentiableAt ℂ (fun t : ℂ => virEdgeFC' (virV t a)) s :=
    (differentiableOn_virEdgeFC'.differentiableAt hopen).comp (g := virEdgeFC') s hVd
  have hθd : DifferentiableAt ℂ (fun t : ℂ => virThetaOutC (virV t a)) s := hth.comp (g := virThetaOutC) s hVd
  have hψ0 : DifferentiableAt ℂ (fun t : ℂ => virPsi 0 a) s := differentiableAt_const _
  -- assemble `B0raw`
  unfold B0raw
  have hy2 : yVirC (virV s a) ^ 2 ≠ 0 := by
    intro h0
    apply slitPlane_ne_zero' g1
    rw [h0, div_zero]
  have hradd : DifferentiableAt ℂ (fun t : ℂ => t * virEdgeFC (virV t a) * virEdgeFC' (virV t a) /
      yVirC (virV t a) ^ 2) s :=
    (((differentiableAt_id.mul hFd).mul hFd').div (hyd.pow 2) hy2)
  have hrad : DifferentiableAt ℂ (fun t : ℂ => (t * virEdgeFC (virV t a) * virEdgeFC' (virV t a) /
      yVirC (virV t a) ^ 2) ^ (1 / 2 : ℂ)) s := hradd.cpow_const g1
  have hq4 : DifferentiableAt ℂ (fun t : ℂ => (1 + 6 * yVirC (virV t a) ^ 2 + yVirC (virV t a) ^ 4) ^ (1 / 2 : ℂ)) s :=
    (((differentiableAt_const _).add ((hyd.pow 2).const_mul 6)).add (hyd.pow 4)).cpow_const g3
  have hFx : DifferentiableAt ℂ (fun t : ℂ => (virEdgeFC (virV t a) / (xiStar : ℂ)) ^ (1 / 2 : ℂ)) s :=
    (hFd.div_const _).cpow_const g2
  have hex : DifferentiableAt ℂ (fun t : ℂ => ((1 - Complex.exp (-(4 * π : ℂ) * virEdgeFC (virV t a))) /
      (1 - Complex.exp (-(4 * π : ℂ) * (xiStar : ℂ)))) ^ 2) s :=
    ((((differentiableAt_const _).sub ((hFd.const_mul _).cexp)).div_const _).pow 2)
  have hden1 : (1 - yVirC (virV s a) ^ 2) ≠ 0 := by
    intro h0
    apply g4
    unfold b0W
    rw [h0, zero_mul, div_zero]
  have hden2 : (1 + 6 * yVirC (virV s a) ^ 2 + yVirC (virV s a) ^ 4) ^ (1 / 2 : ℂ) ≠ 0 :=
    fun h0 => slitPlane_ne_zero' g3 ((Complex.cpow_eq_zero_iff _ _).mp h0).1
  have hWd : DifferentiableAt ℂ (fun t : ℂ => (virEdgeFC (virV t a) / (xiStar : ℂ)) ^ (1 / 2 : ℂ) *
      ((1 - Complex.exp (-(4 * π : ℂ) * virEdgeFC (virV t a))) /
        (1 - Complex.exp (-(4 * π : ℂ) * (xiStar : ℂ)))) ^ 2 /
      ((1 - yVirC (virV t a) ^ 2) * (1 + 6 * yVirC (virV t a) ^ 2 + yVirC (virV t a) ^ 4) ^ (1 / 2 : ℂ))) s :=
    (hFx.mul hex).div (((differentiableAt_const _).sub (hyd.pow 2)).mul hq4) (mul_ne_zero hden1 hden2)
  have hnum : DifferentiableAt ℂ (fun t : ℂ => 4 * (1 - yVirC (virV t a) ^ 2) / (1 + yVirC (virV t a) ^ 2) ^ 2 *
      (t * virEdgeFC (virV t a) * virEdgeFC' (virV t a) / yVirC (virV t a) ^ 2) ^ (1 / 2 : ℂ) *
      deriv (fun σ => virV σ a) t *
      Complex.exp (Complex.I * (virThetaOutC (virV t a) - t * virPsi 0 a))) s := by
    refine (((((differentiableAt_const _).mul ((differentiableAt_const _).sub (hyd.pow 2))).div
      (((differentiableAt_const _).add (hyd.pow 2)).pow 2) (pow_ne_zero 2 g5)).mul hrad).mul hDd).mul ?_
    exact ((differentiableAt_const _).mul (hθd.sub (differentiableAt_id.mul hψ0))).cexp
  exact hnum.div hWd g4

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.B0raw_diffAt_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0raw_diffAt_s

end FormalResearch.ModularBootstrap.FiveTerm
