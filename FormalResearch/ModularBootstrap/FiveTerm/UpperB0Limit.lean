module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperPsiUp

/-!
# The removable singularity of `B0raw` at `(s, a) = (0, 0)` and its positive limit (C11 (2), `cts:regI-vdC`)

`B0raw(s; a)` of `UpperDesign` is `0/0` at `s = 0`.  With `v = V(s; a) = s U(s², a)`, `y = y(v)`, `F = F(v)`:

`s F F'/y² = F · ((R + √2)²/R) · (s / sinh(π v))`, `R = (1 + cosh²(π v))^{1/2}`,

and `sinh(π v)/s → π U(0,0)`, `U(0,0) = 1/D₀ > 0`.  Hence `B0raw(s; a) → L = 4 (4√2 ξ_*/(π U₀))^{1/2} U₀ > 0` as
`(s, a) → (0, 0)` with `s ≠ 0` (`B0raw_tendsto`); in particular `B_0(0; 0) = L` (`B0_zero_zero`), `B0ev(0; 0) = L`, and
`‖B0ev(-a; a)‖ ≥ L/2` for `a < 0` small (`B0ev_saddle_norm_lower`).  Class: proved.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Saddle

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- `U₀ = U(0,0) = 1/D₀`. -/
noncomputable def virU0 : ℝ := 1 / virD0

lemma virU0_pos : 0 < virU0 := by unfold virU0; exact one_div_pos.mpr virD0_pos

lemma virU0_cast : ((virU0 : ℝ) : ℂ) = 1 / ((virD0 : ℝ) : ℂ) := by
  unfold virU0; push_cast; ring

/-- The punctured filter `s ≠ 0` at `(0,0)`. -/
noncomputable abbrev sNeZeroNhds : Filter (ℂ × ℂ) := 𝓝[{p : ℂ × ℂ | p.1 ≠ 0}] ((0 : ℂ), (0 : ℂ))

lemma tendsto_virV_nhds : Tendsto (fun p : ℂ × ℂ => virV p.1 p.2) sNeZeroNhds (𝓝 0) := by
  have := contDiffAt_virV.continuousAt.tendsto
  rw [virV_zero_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma tendsto_virU_nhds : Tendsto (fun p : ℂ × ℂ => virU (p.1 ^ 2) p.2) sNeZeroNhds (𝓝 ((virU0 : ℝ) : ℂ)) := by
  have h1 := contDiffAt_virU.continuousAt.tendsto
  rw [virU_zero_zero, ← virU0_cast] at h1
  have h2 : Tendsto (fun p : ℂ × ℂ => ((p.1 ^ 2, p.2) : ℂ × ℂ)) (𝓝 ((0 : ℂ), (0 : ℂ))) (𝓝 ((0 : ℂ), (0 : ℂ))) := by
    have hc : Continuous fun p : ℂ × ℂ => ((p.1 ^ 2, p.2) : ℂ × ℂ) := by fun_prop
    have := (hc.continuousAt (x := ((0 : ℂ), (0 : ℂ)))).tendsto
    simpa using this
  exact (h1.comp h2).mono_left nhdsWithin_le_nhds

lemma eventually_ne_zero_sNeZero : ∀ᶠ p : ℂ × ℂ in sNeZeroNhds, p.1 ≠ 0 := by
  filter_upwards [eventually_mem_nhdsWithin] with p hp
  exact hp

lemma eventually_virV_ne : ∀ᶠ p : ℂ × ℂ in sNeZeroNhds, virV p.1 p.2 ≠ 0 := by
  have hUne : ∀ᶠ p : ℂ × ℂ in sNeZeroNhds, virU (p.1 ^ 2) p.2 ≠ 0 :=
    tendsto_virU_nhds.eventually_ne (Complex.ofReal_ne_zero.mpr virU0_pos.ne')
  filter_upwards [hUne, eventually_ne_zero_sNeZero] with p h1 h2
  rw [virV_eq_mul_virU]; exact mul_ne_zero h2 h1

/-- `sinh(π v)/s → π U₀`. -/
private lemma tendsto_sinh_div :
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

private lemma ofReal_cpow_half {x : ℝ} (hx : 0 ≤ x) : ((x : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := by
  have h := Complex.ofReal_cpow hx (1 / 2 : ℝ)
  push_cast at h
  rw [← h, ← Real.sqrt_eq_rpow]

private lemma two_cpow_half : (2 : ℂ) ^ (1 / 2 : ℂ) = ((√2 : ℝ) : ℂ) := by
  have := ofReal_cpow_half (x := 2) (by norm_num)
  simpa using this

private lemma tendsto_R : Tendsto (fun p : ℂ × ℂ =>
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
  rw [two_cpow_half] at hc
  exact hc.comp h2

private lemma tendsto_y : Tendsto (fun p : ℂ × ℂ => yVirC (virV p.1 p.2)) sNeZeroNhds (𝓝 0) := by
  have hc : ContinuousAt yVirC 0 :=
    (differentiableOn_yVirC.differentiableAt (isOpen_virStrip.mem_nhds (by simp))).continuousAt
  have := hc.tendsto
  rw [yVirC_zero] at this
  exact this.comp tendsto_virV_nhds

private lemma virEdgeFC_zero' : virEdgeFC 0 = (xiStar : ℂ) := by
  have := virEdgeFC_ofReal 0
  simpa [edgeF_zero] using this

private lemma tendsto_F :
    Tendsto (fun p : ℂ × ℂ => virEdgeFC (virV p.1 p.2)) sNeZeroNhds (𝓝 (xiStar : ℂ)) := by
  have hc : ContinuousAt virEdgeFC 0 :=
    (differentiableOn_virEdgeFC.differentiableAt (isOpen_virStrip.mem_nhds (by simp))).continuousAt
  have := hc.tendsto
  rw [virEdgeFC_zero'] at this
  exact this.comp tendsto_virV_nhds

private lemma tendsto_theta :
    Tendsto (fun p : ℂ × ℂ => virThetaOutC (virV p.1 p.2)) sNeZeroNhds (𝓝 0) := by
  have hc : ContinuousAt virThetaOutC 0 := virThetaOutC_analyticAt.continuousAt
  have h0 : virThetaOutC 0 = 0 := by unfold virThetaOutC; rw [yVirC_zero, zero_mul]
  have := hc.tendsto
  rw [h0] at this
  exact this.comp tendsto_virV_nhds

private lemma tendsto_sPsi :
    Tendsto (fun p : ℂ × ℂ => p.1 * virPsi 0 p.2) sNeZeroNhds (𝓝 0) := by
  have h1 : ContinuousAt (fun p : ℂ × ℂ => p.1 * virPsi 0 p.2) ((0 : ℂ), (0 : ℂ)) :=
    continuous_fst.continuousAt.mul (virPsi0_continuousAt.comp_of_eq continuous_snd.continuousAt rfl)
  have := h1.tendsto
  simp only [zero_mul] at this
  exact this.mono_left nhdsWithin_le_nhds

private lemma deriv_virV_zero : deriv (fun σ => virV σ (0 : ℂ)) 0 = ((virU0 : ℝ) : ℂ) := by
  have hU : DifferentiableAt ℂ (fun p : ℂ × ℂ => virU p.1 p.2) (0, 0) :=
    contDiffAt_virU.differentiableAt (by simp)
  have hU' : DifferentiableAt ℂ (fun p : ℂ × ℂ => virU p.1 p.2) (((0 : ℂ) ^ 2, (0 : ℂ))) := by simpa using hU
  have hmap : DifferentiableAt ℂ (fun σ : ℂ => ((σ ^ 2, (0 : ℂ)) : ℂ × ℂ)) 0 := by fun_prop
  have hg : DifferentiableAt ℂ (fun σ : ℂ => virU (σ ^ 2) 0) 0 :=
    DifferentiableAt.comp (g := fun p : ℂ × ℂ => virU p.1 p.2) (f := fun σ : ℂ => ((σ ^ 2, (0 : ℂ)) : ℂ × ℂ))
      (0 : ℂ) hU' hmap
  have hd := (hasDerivAt_id (0 : ℂ)).mul hg.hasDerivAt
  have hfun : (fun σ : ℂ => virV σ (0 : ℂ)) = fun σ => id σ * virU (σ ^ 2) 0 :=
    funext fun σ => virV_eq_mul_virU σ 0
  have hd2 : HasDerivAt (fun σ : ℂ => virV σ (0 : ℂ))
      (1 * virU ((0 : ℂ) ^ 2) 0 + id 0 * deriv (fun σ : ℂ => virU (σ ^ 2) 0) 0) 0 := by
    rw [hfun]; exact hd
  rw [hd2.deriv]
  simp [virU_zero_zero, virU0_cast]

private lemma tendsto_D : Tendsto (fun p : ℂ × ℂ => deriv (fun σ => virV σ p.2) p.1) sNeZeroNhds
    (𝓝 ((virU0 : ℝ) : ℂ)) := by
  have := contDiffAt_virDerivS.continuousAt.tendsto
  have h0 : deriv (fun σ => virV σ (0, 0).2) (0, 0).1 = ((virU0 : ℝ) : ℂ) := by
    simpa using deriv_virV_zero
  rw [h0] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- `s F F'/y²` has the positive limit `T₀ = 4√2 ξ_*/(π U₀)`. -/
private lemma tendsto_T : Tendsto (fun p : ℂ × ℂ =>
    p.1 * virEdgeFC (virV p.1 p.2) * virEdgeFC' (virV p.1 p.2) / yVirC (virV p.1 p.2) ^ 2)
    sNeZeroNhds (𝓝 ((4 * √2 * xiStar / (π * virU0) : ℝ) : ℂ)) := by
  have hu0 := virU0_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2c : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2.ne'
  have hlim0 : (π : ℂ) * ((virU0 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (Complex.ofReal_ne_zero.mpr hu0.ne')
  have hsinh := tendsto_sinh_div
  have hR := tendsto_R
  have h1 : Tendsto (fun p : ℂ × ℂ => (Complex.sinh ((π : ℂ) * virV p.1 p.2) / p.1)⁻¹) sNeZeroNhds
      (𝓝 (((π : ℂ) * ((virU0 : ℝ) : ℂ))⁻¹)) := hsinh.inv₀ hlim0
  have h2 : Tendsto (fun p : ℂ × ℂ =>
      ((1 + Complex.cosh ((π : ℂ) * virV p.1 p.2) ^ 2) ^ (1 / 2 : ℂ) + ((√2 : ℝ) : ℂ)) ^ 2 /
        (1 + Complex.cosh ((π : ℂ) * virV p.1 p.2) ^ 2) ^ (1 / 2 : ℂ)) sNeZeroNhds
      (𝓝 ((((√2 : ℝ) : ℂ) + ((√2 : ℝ) : ℂ)) ^ 2 / ((√2 : ℝ) : ℂ))) :=
    ((hR.add_const _).pow 2).div hR hs2c
  have h3 := (tendsto_F.mul h2).mul h1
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

/-- **The removable singularity of `B0raw`** (C11 (2), `cts:regI-vdC`; `UpperDesign.B0`): as `(s, a) → (0, 0)` with
`s ≠ 0`, `B0raw(s; a) → L = 4 √(4√2 ξ_*/(π U₀)) U₀ > 0`, `U₀ = 1/D₀`.  Class: proved. -/
theorem B0raw_tendsto : ∃ L : ℝ, 0 < L ∧
    Tendsto (fun p : ℂ × ℂ => B0raw p.1 p.2) sNeZeroNhds (𝓝 (L : ℂ)) := by
  have hu0 := virU0_pos
  have hξ := xiStar_pos
  set T0 : ℝ := 4 * √2 * xiStar / (π * virU0) with hT0def
  have hT0 : 0 < T0 := by positivity
  refine ⟨4 * √T0 * virU0, by positivity, ?_⟩
  have hy := tendsto_y
  have hF := tendsto_F
  have hθ := tendsto_theta
  have hsψ := tendsto_sPsi
  have hD := tendsto_D
  have hT := tendsto_T
  have hξc : (xiStar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  -- the radical factor
  have hslitT : ((T0 : ℝ) : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.mpr hT0
  have hTpow := hT.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ))) hslitT
  -- the phase factor
  have hE : Tendsto (fun p : ℂ × ℂ => Complex.exp (Complex.I * (virThetaOutC (virV p.1 p.2) - p.1 * virPsi 0 p.2)))
      sNeZeroNhds (𝓝 1) := by
    have h := (hθ.sub hsψ).const_mul Complex.I
    have := (Complex.continuous_exp.tendsto _).comp h
    have h0 : Complex.exp (Complex.I * (0 - 0)) = 1 := by simp
    rw [h0] at this
    exact this
  -- the explicit factor `4 (1 - y²)/(1 + y²)²`
  have hA : Tendsto (fun p : ℂ × ℂ => 4 * (1 - yVirC (virV p.1 p.2) ^ 2) / (1 + yVirC (virV p.1 p.2) ^ 2) ^ 2)
      sNeZeroNhds (𝓝 4) := by
    have h1 := (tendsto_const_nhds (x := (4 : ℂ))).mul ((tendsto_const_nhds (x := (1 : ℂ))).sub (hy.pow 2))
    have h2 := ((tendsto_const_nhds (x := (1 : ℂ))).add (hy.pow 2)).pow 2
    have := h1.div h2 (by norm_num)
    have h0 : (4 : ℂ) * (1 - 0 ^ 2) / (1 + 0 ^ 2) ^ 2 = 4 := by norm_num
    rw [h0] at this
    exact this
  -- the regulariser quotient `W`
  have hW1 : Tendsto (fun p : ℂ × ℂ => (virEdgeFC (virV p.1 p.2) / (xiStar : ℂ)) ^ (1 / 2 : ℂ)) sNeZeroNhds
      (𝓝 1) := by
    have h := (hF.div_const (xiStar : ℂ)).cpow (tendsto_const_nhds (x := (1 / 2 : ℂ)))
      (by rw [div_self hξc]; exact Complex.one_mem_slitPlane)
    simpa [div_self hξc] using h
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
  have hW3 : Tendsto (fun p : ℂ × ℂ => (1 - yVirC (virV p.1 p.2) ^ 2) *
      (1 + 6 * yVirC (virV p.1 p.2) ^ 2 + yVirC (virV p.1 p.2) ^ 4) ^ (1 / 2 : ℂ)) sNeZeroNhds (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℂ))).sub (hy.pow 2)
    have h2 : Tendsto (fun p : ℂ × ℂ => 1 + 6 * yVirC (virV p.1 p.2) ^ 2 + yVirC (virV p.1 p.2) ^ 4)
        sNeZeroNhds (𝓝 1) := by
      have := ((tendsto_const_nhds (x := (1 : ℂ))).add ((hy.pow 2).const_mul 6)).add (hy.pow 4)
      simpa using this
    have h3 := h2.cpow (tendsto_const_nhds (x := (1 / 2 : ℂ))) Complex.one_mem_slitPlane
    have := h1.mul h3
    simpa using this
  have hW : Tendsto (fun p : ℂ × ℂ =>
      (virEdgeFC (virV p.1 p.2) / (xiStar : ℂ)) ^ (1 / 2 : ℂ) *
        ((1 - Complex.exp (-(4 * π : ℂ) * virEdgeFC (virV p.1 p.2))) /
          (1 - Complex.exp (-(4 * π : ℂ) * (xiStar : ℂ)))) ^ 2 /
        ((1 - yVirC (virV p.1 p.2) ^ 2) *
          (1 + 6 * yVirC (virV p.1 p.2) ^ 2 + yVirC (virV p.1 p.2) ^ 4) ^ (1 / 2 : ℂ)))
      sNeZeroNhds (𝓝 1) := by
    have := (hW1.mul hW2).div hW3 one_ne_zero
    rw [show (1 : ℂ) * 1 / 1 = 1 by norm_num] at this
    exact this
  have hmain := (((hA.mul hTpow).mul hD).mul hE).div hW one_ne_zero
  have hval : (4 : ℂ) * ((T0 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((virU0 : ℝ) : ℂ) * 1 / 1 =
      ((4 * √T0 * virU0 : ℝ) : ℂ) := by
    rw [ofReal_cpow_half hT0.le]; push_cast; ring
  rw [hval] at hmain
  exact hmain

/-- The positive real ray `s ↦ (s, 0)` enters `s ≠ 0` at `(0,0)`. -/
lemma tendsto_real_ray : Tendsto (fun s : ℝ => ((s : ℂ), (0 : ℂ))) (𝓝[>] (0 : ℝ)) sNeZeroNhds := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Tendsto (fun s : ℝ => ((s : ℂ), (0 : ℂ))) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℂ), (0 : ℂ))) := by
      have hc : Continuous fun s : ℝ => ((s : ℂ), (0 : ℂ)) :=
        Complex.continuous_ofReal.prodMk continuous_const
      have := (hc.continuousAt (x := (0 : ℝ))).tendsto
      rwa [Complex.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    show (s : ℂ) ≠ 0
    exact_mod_cast hs'.ne'

/-- **`B_0(0; 0) = L > 0`** (`UpperDesign.B0` is the removable limit; `B0ev(0; 0) = B_0(0; 0)`).  Class: proved. -/
theorem B0_zero_zero_pos : ∃ L : ℝ, 0 < L ∧ B0 0 0 = (L : ℂ) ∧ B0ev 0 0 = (L : ℂ) ∧
    Tendsto (fun p : ℂ × ℂ => B0raw p.1 p.2) sNeZeroNhds (𝓝 (L : ℂ)) := by
  obtain ⟨L, hL, ht⟩ := B0raw_tendsto
  have hmap : Tendsto (fun s : ℂ => (s, (0 : ℂ))) (𝓝[≠] (0 : ℂ)) sNeZeroNhds := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℂ => (s, (0 : ℂ))) (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ), (0 : ℂ))) :=
        (continuous_id.prodMk continuous_const).continuousAt.tendsto
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hs
  have hlim : Tendsto (fun s : ℂ => B0raw s 0) (𝓝[≠] (0 : ℂ)) (𝓝 (L : ℂ)) := by
    have := ht.comp hmap
    simpa only [Function.comp_def] using this
  have hB0 : B0 0 0 = (L : ℂ) := by
    simp only [B0, ↓reduceIte]
    exact hlim.limUnder_eq
  refine ⟨L, hL, hB0, ?_, ht⟩
  unfold B0ev
  rw [Complex.zero_cpow (by norm_num), neg_zero, hB0]
  ring

/-- **Lower bound at the band saddle**: `‖B_{0,ev}(-a; a)‖ ≥ b₀ > 0` for `a < 0` small (`B0ev(-a;a) = B0raw(s_*; a)` and
`B0raw → L > 0`).  Class: proved. -/
theorem B0ev_saddle_norm_lower : ∃ b₀ ε : ℝ, 0 < b₀ ∧ 0 < ε ∧ ∀ a : ℝ, a < 0 → |a| < ε →
    b₀ ≤ ‖B0ev (-(a : ℂ)) (a : ℂ)‖ := by
  obtain ⟨L, hL, -, -, ht⟩ := B0_zero_zero_pos
  have hmap : Tendsto (fun a : ℝ => (((√(-a) : ℝ) : ℂ), (a : ℂ))) (𝓝[<] (0 : ℝ)) sNeZeroNhds := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hts : Tendsto (fun a : ℝ => ((√(-a) : ℝ) : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
        have hc : Continuous fun a : ℝ => ((√(-a) : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp (continuous_neg.sqrt)
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
      have hta : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
      exact (hts.prodMk_nhds hta).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have ha' : a < 0 := ha
      have : 0 < √(-a) := Real.sqrt_pos.mpr (by linarith)
      exact_mod_cast this.ne'
  have hball : ∀ᶠ a : ℝ in 𝓝[<] (0 : ℝ),
      dist (B0raw (((√(-a) : ℝ) : ℂ)) (a : ℂ)) (L : ℂ) < L / 2 := by
    have := (ht.comp hmap).eventually (Metric.ball_mem_nhds (L : ℂ) (half_pos hL))
    simpa only [Function.comp_def] using this
  have h1 := (eventually_nhdsWithin_iff).mp hball
  have h2 : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), a < 0 → L / 2 ≤ ‖B0ev (-(a : ℂ)) (a : ℂ)‖ := by
    filter_upwards [h1, saddle_data] with a hb hsd ha
    obtain ⟨v, hv, hV, hθ, hexp, hψim⟩ := hsd ha
    rw [B0ev_eq_B0raw_saddle ha hV hexp]
    have hd := hb (Set.mem_Iio.mpr ha)
    rw [dist_eq_norm] at hd
    have hn := norm_sub_norm_le (L : ℂ) (B0raw (((√(-a) : ℝ) : ℂ)) (a : ℂ))
    rw [norm_sub_rev] at hn
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL] at hn
    linarith
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp h2
  refine ⟨L / 2, ε, half_pos hL, hε, fun a ha haε => H ?_ ha⟩
  rw [Real.dist_eq, sub_zero]; exact haε

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.B0raw_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0raw_tendsto

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.B0_zero_zero_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0_zero_zero_pos

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.B0ev_saddle_norm_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0ev_saddle_norm_lower

end FormalResearch.ModularBootstrap.FiveTerm
