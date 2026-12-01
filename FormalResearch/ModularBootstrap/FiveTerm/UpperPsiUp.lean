module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeSaddleData

/-!
# The saddle-linear phase `ψ^up_δ(a)` and its comparison with the `δ = 0` phase `ψ_0(a)` (C11 (2), `cts:regI-vdC`)

TeX, line 966-ish: the residual phase of the conjugated amplitude is `-δφ_δ(F(v)) = s h_δ(s², a)` and its saddle-linear part
`ψ^up_δ(a) := h_δ(-a, a)` is moved into the exponent via `â = a + c'^{-1} ψ^up_δ(a)`.  At the real band saddle
`s_* = √(-a)` (`a < 0`) the value is `-δφ_δ(x)/s_*` with `x = x'(a) = F(V(s_*; a))`, which is the definition
`psiUp δ a := -dphi δ (virXPrime a).re / √(-a)` below (`dphi δ = δφ_δ` of `OuterStrip`).  Only `a < 0` is covered: the
continuation to `a ≥ 0` is the analytic function `h_δ(-a, a)` and is not defined here.

Comparison with the `δ = 0` phase `ψ_0(a) = virPsi 0 a`: `s_* ψ_0(a) = θ_out(y(x'(a)))` exactly
(`virPhaseFactor_saddle_one` fixes it modulo `2π`; both sides tend to `0` as `a → 0⁻`, which removes the ambiguity), hence

`ψ^up_δ(a) - ψ_0(a) = (arctan y - arctan((1-δ) y)) / (2 s_*)`, `y = y(x'(a)) ≤ Y s_*`,
`0 ≤ ψ^up_δ(a) - ψ_0(a) ≤ (Y/2) δ`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Saddle

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- **`ψ^up_δ(a)`** (C11 (2), `cts:regI-vdC`; `a < 0`): the saddle-linear coefficient `-δφ_δ(x'(a))/√(-a)` of the
residual phase, `x'(a) = virXPrime a`.  Matches `Ψ_δ(τ) = -ψ^up_δ(a)/(2^{2/3} β_tip)` of `psiDelta` for `τ > 0`
(`a = -2^{2/3} β_tip τ`). -/
noncomputable def psiUp (δ a : ℝ) : ℝ := -dphi δ (virXPrime (a : ℂ)).re / √(-a)

/-- `0 ≤ arctan y - arctan z ≤ y - z` for `0 ≤ z ≤ y`. -/
lemma arctan_sub_arctan_bounds {y z : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y) :
    0 ≤ Real.arctan y - Real.arctan z ∧ Real.arctan y - Real.arctan z ≤ y - z := by
  have hmono : Real.arctan z ≤ Real.arctan y := Real.arctan_strictMono.monotone hzy
  refine ⟨by linarith, ?_⟩
  have hlt : y * (-z) < 1 := by nlinarith [hz, hzy]
  have hadd := Real.arctan_add hlt
  rw [Real.arctan_neg] at hadd
  have hden : 0 < 1 - y * (-z) := by linarith
  have hnum : 0 ≤ (y + -z) / (1 - y * (-z)) := by
    apply div_nonneg <;> linarith
  have hle : (y + -z) / (1 - y * (-z)) ≤ y - z := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hzy), hz, hzy]
  have := Real.arctan_le_self hnum
  linarith

/-- `ψ_0 = virPsi 0` is continuous at `0`. -/
lemma virPsi0_continuousAt : ContinuousAt (virPsi 0) 0 := by
  have hspec := (chartParams.hψ_spec 0 le_rfl (by norm_num)).1
  have hρψ_pos : 0 < chartParams.ρ_ψ := lt_trans chartParams.hrψ_pos chartParams.hrψ_lt
  have hd : DifferentiableAt ℂ (virasoroPsiEps 0)
      ((((((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip)⁻¹ : ℝ) : ℂ) * 0)) :=
    hspec.differentiableAt (isOpen_ball.mem_nhds (by simpa using hρψ_pos))
  have hcomp : DifferentiableAt ℂ (fun z : ℂ => (((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip : ℝ) : ℂ) *
      virasoroPsiEps 0 (((((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip)⁻¹ : ℝ) : ℂ) * z)) 0 :=
    (hd.comp 0 ((differentiableAt_const _).mul differentiableAt_id)).const_mul _
  have heq : virPsi 0 = fun z => (((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip : ℝ) : ℂ) *
      virasoroPsiEps 0 (((((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip)⁻¹ : ℝ) : ℂ) * z) := by
    ext z; unfold virPsi; rw [Real.zero_rpow (by norm_num)]
  rw [heq]
  exact hcomp.continuousAt

/-- `yVirC` is Lipschitz near `0`. -/
lemma yVirC_lipschitz_near : ∃ L : ℝ, 0 < L ∧ ∀ᶠ z : ℂ in 𝓝 0, ‖yVirC z‖ ≤ L * ‖z‖ := by
  have hd : DifferentiableAt ℂ yVirC 0 :=
    differentiableOn_yVirC.differentiableAt (isOpen_virStrip.mem_nhds (by simp))
  have hcd : ContDiffAt ℂ 1 yVirC 0 :=
    (differentiableOn_yVirC.contDiffOn isOpen_virStrip).contDiffAt (isOpen_virStrip.mem_nhds (by simp))
  obtain ⟨K, t, ht, hK⟩ := hcd.exists_lipschitzOnWith
  refine ⟨max (K : ℝ) 1, lt_max_of_lt_right one_pos, ?_⟩
  filter_upwards [ht] with z hz
  have h0t : (0 : ℂ) ∈ t := mem_of_mem_nhds ht
  have := hK.norm_sub_le hz h0t
  have hy0 : yVirC 0 = 0 := yVirC_zero
  simp only [hy0, sub_zero] at this ⊢
  calc ‖yVirC z‖ ≤ K * ‖z‖ := by simpa [dist_eq_norm] using this
    _ ≤ max (K : ℝ) 1 * ‖z‖ := by gcongr; exact le_max_left _ _

/-- Small-`a` data at the band saddle `s_* = √(-a)`: `v_* = V(s_*; a) > 0`, `x'(a) = F(v_*)`, `y(v_*) ≤ Y s_*`, and the
exact identity `s_* ψ_0(a) = θ_out(y(v_*))`. -/
lemma saddle_phase_data : ∃ Y : ℝ, 0 < Y ∧ ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), a < 0 →
    ∃ v : ℝ, 0 < v ∧ (virXPrime (a : ℂ)).re = edgeF v ∧ lowerY (edgeF v) ≤ Y * √(-a) ∧
      √(-a) * (virPsi 0 (a : ℂ)).re = thetaOut (lowerY (edgeF v)) := by
  obtain ⟨L, hL, hLip⟩ := yVirC_lipschitz_near
  set U0 : ℝ := ‖virU 0 0‖ with hU0
  refine ⟨L * (U0 + 1), by positivity, ?_⟩
  -- continuity of the saddle parameters at `a = 0`
  have hta : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  have hts : Tendsto (fun a : ℝ => ((√(-a) : ℝ) : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hc : Continuous fun a : ℝ => ((√(-a) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_neg.sqrt)
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hpair : Tendsto (fun a : ℝ => (((√(-a) : ℝ) : ℂ), (a : ℂ))) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℂ), (0 : ℂ))) :=
    hts.prodMk_nhds hta
  have hV0 : Tendsto (fun a : ℝ => virV ((√(-a) : ℝ) : ℂ) (a : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have := contDiffAt_virV.continuousAt.tendsto
    rw [virV_zero_zero] at this
    exact this.comp hpair
  -- `θ` small
  have hθ0 : Tendsto (fun a : ℝ => virThetaOutC (virV ((√(-a) : ℝ) : ℂ) (a : ℂ))) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hc : ContinuousAt virThetaOutC 0 := virThetaOutC_analyticAt.continuousAt
    have h0 : virThetaOutC 0 = 0 := by
      unfold virThetaOutC; rw [yVirC_zero, zero_mul]
    have := hc.tendsto
    rw [h0] at this
    exact this.comp hV0
  have hθsmall : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), |(virThetaOutC (virV ((√(-a) : ℝ) : ℂ) (a : ℂ))).re| < 1 := by
    have hre : Tendsto (fun a : ℝ => (virThetaOutC (virV ((√(-a) : ℝ) : ℂ) (a : ℂ))).re) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have := Complex.continuous_re.continuousAt.tendsto.comp hθ0
      simpa [Function.comp_def] using this
    exact (hre.abs).eventually (gt_mem_nhds (by simp))
  -- `s ψ_0` small
  have hψsmall : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), |√(-a) * (virPsi 0 (a : ℂ)).re| < 1 := by
    have hψ : Tendsto (fun a : ℝ => (virPsi 0 (a : ℂ)).re) (𝓝 (0 : ℝ)) (𝓝 ((virPsi 0 0).re)) := by
      have := virPsi0_continuousAt.tendsto
      exact (Complex.continuous_re.continuousAt.tendsto.comp (this.comp hta))
    have hs : Tendsto (fun a : ℝ => √(-a)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous fun a : ℝ => √(-a) := continuous_neg.sqrt
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    have := (hs.mul hψ)
    rw [zero_mul] at this
    exact (this.abs).eventually (gt_mem_nhds (by simp))
  -- `U` bounded
  have hUb : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), ‖virU (((√(-a) : ℝ) : ℂ) ^ 2) (a : ℂ)‖ < U0 + 1 := by
    have hpair' : Tendsto (fun a : ℝ => ((((√(-a) : ℝ) : ℂ) ^ 2), (a : ℂ))) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℂ), (0 : ℂ))) := by
      have : Tendsto (fun a : ℝ => (((√(-a) : ℝ) : ℂ) ^ 2)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
        simpa using hts.pow 2
      exact this.prodMk_nhds hta
    have hc : ContinuousAt (fun p : ℂ × ℂ => ‖virU p.1 p.2‖) (0, 0) := contDiffAt_virU.continuousAt.norm
    have hlt : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), ‖virU p.1 p.2‖ < U0 + 1 := by
      refine hc.eventually_lt continuousAt_const ?_
      change ‖virU 0 0‖ < U0 + 1
      rw [hU0]; linarith
    exact hpair'.eventually hlt
  -- `y`-Lipschitz along the saddle
  have hyL : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ),
      ‖yVirC (virV ((√(-a) : ℝ) : ℂ) (a : ℂ))‖ ≤ L * ‖virV ((√(-a) : ℝ) : ℂ) (a : ℂ)‖ :=
    hV0.eventually hLip
  filter_upwards [saddle_data, virV_saddle_real, hθsmall, hψsmall, hUb, hyL] with
    a hsd hsad hθs hψs hU hy ha0
  obtain ⟨v, hv0, hV, hθ, hexp, hψim⟩ := hsd ha0
  obtain ⟨hβ, hVβ, hedge, -⟩ := hsad ha0
  refine ⟨v, hv0, ?_, ?_, ?_⟩
  · -- `x'(a) = F(v)`
    have hvβ : v = √(virBetaOfA (a : ℂ)).re := by exact_mod_cast hV.symm.trans hVβ
    rw [← hedge, hvβ, virEdgeFC_ofReal, Complex.ofReal_re]
  · -- `y ≤ Y s`
    have hs0 : 0 < √(-a) := Real.sqrt_pos.mpr (by linarith)
    have hyc : yVirC (v : ℂ) = (lowerY (edgeF v) : ℂ) := yVirC_ofReal_nonneg hv0.le
    rw [hV, hyc, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hy
    have hyp : 0 < lowerY (edgeF v) := (lowerY_edgeF_mem hv0).1
    rw [abs_of_pos hyp, abs_of_pos hv0] at hy
    have hvle : v ≤ (U0 + 1) * √(-a) := by
      have h1 : virV ((√(-a) : ℝ) : ℂ) (a : ℂ) = ((√(-a) : ℝ) : ℂ) * virU (((√(-a) : ℝ) : ℂ) ^ 2) (a : ℂ) :=
        virV_eq_mul_virU _ _
      rw [hV] at h1
      have h2 := congrArg norm h1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv0, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs0] at h2
      rw [h2]
      nlinarith only [mul_le_mul_of_nonneg_left hU.le hs0.le]
    calc lowerY (edgeF v) ≤ L * v := hy
      _ ≤ L * ((U0 + 1) * √(-a)) := by gcongr
      _ = L * (U0 + 1) * √(-a) := by ring
  · -- exactness
    have hθre : (virThetaOutC (v : ℂ)) = (thetaOut (lowerY (edgeF v)) : ℂ) := hθ
    have hθs' : |thetaOut (lowerY (edgeF v))| < 1 := by
      rw [hV] at hθs
      rw [hθre, Complex.ofReal_re] at hθs
      exact hθs
    have hψc : virPsi 0 (a : ℂ) = (((virPsi 0 (a : ℂ)).re : ℝ) : ℂ) :=
      (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hψim)).symm
    rw [hθre, hψc] at hexp
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
    have hD : thetaOut (lowerY (edgeF v)) - √(-a) * (virPsi 0 (a : ℂ)).re = 2 * π * n := by
      have h1 : Complex.I * (((thetaOut (lowerY (edgeF v)) : ℝ) : ℂ) -
          ((√(-a) : ℝ) : ℂ) * (((virPsi 0 (a : ℂ)).re : ℝ) : ℂ)) =
          ((thetaOut (lowerY (edgeF v)) - √(-a) * (virPsi 0 (a : ℂ)).re : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1] at hn
      have h2 : ((thetaOut (lowerY (edgeF v)) - √(-a) * (virPsi 0 (a : ℂ)).re : ℝ) : ℂ) =
          ((2 * π * n : ℝ) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        rw [hn]; push_cast; ring
      exact_mod_cast h2
    have hn0 : n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h2 : |thetaOut (lowerY (edgeF v)) - √(-a) * (virPsi 0 (a : ℂ)).re| < 2 := by
        calc _ ≤ |thetaOut (lowerY (edgeF v))| + |√(-a) * (virPsi 0 (a : ℂ)).re| := abs_sub _ _
          _ < 2 := by linarith
      rw [hD, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h2
      nlinarith [Real.pi_gt_three]
    rw [hn0] at hD
    simp only [Int.cast_zero, mul_zero] at hD
    linarith

/-- **`ψ^up_δ(a)` against `ψ_0(a)`** (C11 (2), `cts:regI-vdC`).  For `a < 0` small and `δ ∈ (0,1)`:
`ψ^up_δ(a) = ψ_0(a) + (arctan y - arctan((1-δ) y))/(2√(-a))`, `y = y(x'(a)) = yOfX x'(a)`, and
`0 ≤ ψ^up_δ(a) - ψ_0(a) ≤ C δ`.  In particular `|ψ^up_δ(a) - ψ_0(a)| ≤ C δ` uniformly in `a`.  Class: proved.
Scope: the real saddle side `a < 0` (`x > ξ_*`) only; the identity `s_* ψ_0 = θ_out(y)` is the exact (not only mod `2π`)
phase matching used. -/
theorem psiUp_spec : ∃ a₁ C : ℝ, 0 < a₁ ∧ 0 < C ∧ ∀ δ a : ℝ, 0 < δ → δ < 1 → -a₁ < a → a < 0 →
    psiUp δ a = (virPsi 0 (a : ℂ)).re +
        (Real.arctan (yOfX (virXPrime (a : ℂ)).re) -
          Real.arctan ((1 - δ) * yOfX (virXPrime (a : ℂ)).re)) / (2 * √(-a)) ∧
      0 ≤ psiUp δ a - (virPsi 0 (a : ℂ)).re ∧ psiUp δ a - (virPsi 0 (a : ℂ)).re ≤ C * δ := by
  obtain ⟨Y, hY, hev⟩ := saddle_phase_data
  obtain ⟨ε, hε, hεa⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, Y / 2, hε, by positivity, ?_⟩
  intro δ a hδ0 hδ1 haε ha
  have hsa : dist a 0 < ε := by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨haε, by linarith⟩
  obtain ⟨v, hv0, hx, hyY, hψ⟩ := hεa hsa ha
  have hs0 : 0 < √(-a) := Real.sqrt_pos.mpr (by linarith)
  have hxξ : xiStar < edgeF v := by
    rw [← edgeF_zero]; exact edgeF_strictMonoOn le_rfl hv0.le hv0
  have hyx : yOfX (virXPrime (a : ℂ)).re = lowerY (edgeF v) := by rw [hx]; rfl
  have hy0 : 0 < lowerY (edgeF v) := (lowerY_edgeF_mem hv0).1
  have hth : thetaOutX (virXPrime (a : ℂ)).re = √(-a) * (virPsi 0 (a : ℂ)).re := by
    rw [hx, ← thetaOut_yOfX hxξ, hψ]; rfl
  have hphi : -dphi δ (virXPrime (a : ℂ)).re = √(-a) * (virPsi 0 (a : ℂ)).re +
      (Real.arctan (yOfX (virXPrime (a : ℂ)).re) -
        Real.arctan ((1 - δ) * yOfX (virXPrime (a : ℂ)).re)) / 2 := by
    unfold dphi; rw [hth]; ring
  have hexp : psiUp δ a = (virPsi 0 (a : ℂ)).re +
      (Real.arctan (yOfX (virXPrime (a : ℂ)).re) -
        Real.arctan ((1 - δ) * yOfX (virXPrime (a : ℂ)).re)) / (2 * √(-a)) := by
    unfold psiUp
    rw [hphi]
    field_simp
  refine ⟨hexp, ?_⟩
  rw [hexp, add_sub_cancel_left]
  set y := yOfX (virXPrime (a : ℂ)).re with hydef
  have hy1 : (1 - δ) * y ≤ y := by nlinarith [hy0.le, hyx ▸ hy0]
  have hz : 0 ≤ (1 - δ) * y := by
    have : 0 < y := hyx ▸ hy0
    exact mul_nonneg (by linarith) this.le
  obtain ⟨h1, h2⟩ := arctan_sub_arctan_bounds hz hy1
  have hyle : y ≤ Y * √(-a) := hyx ▸ hyY
  refine ⟨div_nonneg h1 (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have : y - (1 - δ) * y = δ * y := by ring
  nlinarith [mul_le_mul_of_nonneg_left hyle hδ0.le]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.psiUp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psiUp_spec

end FormalResearch.ModularBootstrap.FiveTerm
