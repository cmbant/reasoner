module

public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidityAtt
public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidityFullLine
public import FormalResearch.ModularBootstrap.Mixtures.SourceRigidityLangerShift

/-!
# The full-line source profile against the Airy profile, on compact intervals (`rig:R`, `(R2)`)

Source: `rigidity.tex`, Theorem R `(R2)`; `blowup_limit.tex`, `bl:T` and normalisation (a).

* `psiS_eq_deriv_mul_fullLine`: the chart blow-up is the linear-chart profile up to the Jacobian of the
  reparametrisation `σ_c` (`Mixtures/SourceRigidityLangerShift`): `psiS(s) = σ_c'(s) Φ_c(σ_c(s))`, exactly.
* `measurable_fullLineSrc`: the full-line profile is measurable (it is real-valued and built from `g` on `[0,∞)`).
* `fullLineSrc_L1_Icc`: `∫_{[-R,R]} |Φ_c - Φ_*| → 0` for every fixed `R`, along any filter on which `c → ∞`,
  `psiS → Φ_*` locally uniformly and the profiles are integrable. Route: change variables by `σ_c` on
  `σ_c([-R-1,R+1]) ⊇ [-R,R]` (the image contains `[-R,R]` by the intermediate value theorem since `|σ_c(s) - s| ≤ 1/2`),
  then compare `psiS` with `Φ_*` and `Φ_*∘σ_c` with `Φ_*`, using `σ_c' → 1` uniformly.

Classes: all statements are proved in Lean for `CommonSource`-free shift sources; the inputs are the Airy-chart
local uniform convergence (`rig_R1_src`) and the test-class conditions, supplied as hypotheses.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.ConcreteBootstrap
  FormalResearch.ModularBootstrap.WeightAxioms FormalResearch.ModularBootstrap.Blowup

/-- On the chart window, the `ℂ`-derivative of the Langer chart at a real point is the real derivative. -/
lemma deltaChartC_deriv_real {c u : ℝ} (hc : 0 < c)
    (hu : |u| ≤ virasoroAC c ^ 2) :
    deriv (virasoroDeltaChartC c) (u : ℂ) = ((deriv (virasoroDeltaChart c) u : ℝ) : ℂ) := by
  let R : ℝ := virasoroRUInf * c ^ (2 / 3 : ℝ)
  have hu_ball : (u : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hu.trans_lt (virasoroAC_sq_lt_domain hc)
  have h_diff_C : DifferentiableAt ℂ (virasoroDeltaChartC c) (u : ℂ) :=
    (virasoroDeltaChartC_analyticOnNhd hc (u : ℂ) hu_ball).differentiableAt
  have h_eq_R : ∀ᶠ x : ℝ in 𝓝 u, virasoroDeltaChartC c (x : ℂ) = (virasoroDeltaChart c x : ℂ) := by
    have hlt : |u| < R := hu.trans_lt (virasoroAC_sq_lt_domain hc)
    filter_upwards [Ioo_mem_nhds (show u - (R - |u|) < u by linarith)
      (show u < u + (R - |u|) by linarith)] with x hx
    have hx_abs : |x| < R := abs_lt.mpr
      ⟨by have := (abs_lt.mp hlt).1; linarith [hx.1, le_abs_self u, neg_le_abs u],
       by have := (abs_lt.mp hlt).2; linarith [hx.2, le_abs_self u, neg_le_abs u]⟩
    have hx_ru : |x * c ^ (-(2 / 3 : ℝ))| < virasoroRUInf := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc _)]
      have hmul : R * c ^ (-(2 / 3 : ℝ)) = virasoroRUInf := by
        dsimp [R]; rw [mul_assoc, ← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero, mul_one]
      calc |x| * c ^ (-(2 / 3 : ℝ)) < R * c ^ (-(2 / 3 : ℝ)) :=
            mul_lt_mul_of_pos_right hx_abs (Real.rpow_pos_of_pos hc _)
        _ = virasoroRUInf := hmul
    unfold virasoroDeltaChart virasoroDeltaChartC virasoroXiChartC
    have hw : ((x : ℂ) * ((c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)) =
        (((x * c ^ (-(2 / 3 : ℝ)) : ℝ)) : ℂ) := by push_cast; rfl
    rw [hw]
    have him := virasoroXiInf_ofReal_im hx_ru
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, Complex.ofReal_re]
    · rw [Complex.im_ofReal_mul, him, mul_zero, Complex.ofReal_im]
  have hd_C_R : HasDerivAt (fun x : ℝ => virasoroDeltaChartC c (x : ℂ))
      (deriv (virasoroDeltaChartC c) (u : ℂ)) u := h_diff_C.hasDerivAt.comp_ofReal
  have hd_R : HasDerivAt (fun x : ℝ => (virasoroDeltaChart c x : ℂ))
      ((deriv (virasoroDeltaChart c) u : ℝ) : ℂ) u := by
    have hd_real := virasoroDeltaChart_hasDerivAt hc hu
    exact hd_real.deriv ▸ hd_real.ofReal_comp
  exact (hd_C_R.congr_of_eventuallyEq (EventuallyEq.symm h_eq_R)).unique hd_R

/-- On the chart window the `ℂ`-derivative of the Langer chart is the real derivative. -/
lemma psiS_chart_window_eventually (R : ℝ) (hR : 0 < R) :
    ∀ᶠ c in atTop, 0 < c ∧ ∀ s ∈ Icc (-R) R,
      |betaTip * s| ≤ virasoroAC c ^ 2 ∧ c ^ (-(2 / 3 : ℝ)) * |s| ≤ xiStar / 4 := by
  have hβ := betaTip_pos
  have hξ := xiStar_pos
  have e1 := langer_ac_sq_tendsto.eventually (eventually_ge_atTop (betaTip * R))
  have hεR : Tendsto (fun c : ℝ => c ^ (-(2 / 3 : ℝ)) * R) atTop (𝓝 0) := by
    simpa using eps_tendsto_zero.mul_const R
  have e2 := hεR.eventually (gt_mem_nhds (show (0 : ℝ) < xiStar / 4 by positivity))
  filter_upwards [eventually_ge_atTop (1 : ℝ), e1, e2] with c hc1 hc2 hc3
  refine ⟨by linarith, fun s hs => ⟨?_, ?_⟩⟩
  · have hsabs : |s| ≤ R := abs_le.mpr ⟨hs.1, hs.2⟩
    rw [abs_mul, abs_of_pos hβ]
    have : betaTip * |s| ≤ betaTip * R := mul_le_mul_of_nonneg_left hsabs hβ.le
    linarith
  · have hsabs : |s| ≤ R := abs_le.mpr ⟨hs.1, hs.2⟩
    have hεpos : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have h1 : c ^ (-(2 / 3 : ℝ)) * |s| ≤ c ^ (-(2 / 3 : ℝ)) * R :=
      mul_le_mul_of_nonneg_left hsabs hεpos.le
    have h2 : c ^ (-(2 / 3 : ℝ)) * R < xiStar / 4 := hc3
    linarith

/-- `psiS` on the chart window is the Jacobian times the linear-chart profile at the reparametrised point. -/
lemma psiS_eq_deriv_mul_fullLine {src : ShiftSource} {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : TestClass src (c / 12) g) {s : ℝ} (hs : |betaTip * s| ≤ virasoroAC c ^ 2) :
    psiS (psiTildeSrc src) c g (s : ℂ) =
      ((-(3 * betaTip) / (2 * langerPos c s * c * c ^ (-(2 / 3 : ℝ))) *
          deriv (virasoroDeltaChart c) (-(betaTip * s)) : ℝ) : ℂ) *
        fullLineSrc src c g (langerShift c s : ℝ) := by
  have hu := chart_window_neg hs
  have hb := langerPos_pos hc hs
  have hΔ : 0 < virasoroDeltaChart c (-(betaTip * s)) := virasoroDeltaChart_pos hc hu
  have hbC := virasoroBChart_ofReal hc hu
  have hcb : c * (langerPos c s) ^ 2 / 3 = virasoroDeltaChart c (-(betaTip * s)) := by
    unfold langerPos
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hΔ.le) hc.le)]
    field_simp
  have hcb2 : c * (Real.sqrt (3 * virasoroDeltaChart c (-(betaTip * s)) / c)) ^ 2 / 3 =
      virasoroDeltaChart c (-(betaTip * s)) := by
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hΔ.le) hc.le)]
    field_simp
  have hεpos : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc _
  have hσb : xiStar + c ^ (-(2 / 3 : ℝ)) * langerShift c s = langerPos c s := by
    unfold langerShift
    rw [mul_div_cancel₀ _ hεpos.ne']
    ring
  have harg : -((betaTip : ℝ) : ℂ) * (s : ℂ) = ((-(betaTip * s) : ℝ) : ℂ) := by
    push_cast; ring
  unfold psiS
  rw [harg]
  unfold psiTildeSrc
  rw [hbC.2.2.1, virasoroDeltaChartC_ofReal hc hu, deltaChartC_deriv_real hc hu,
    ShiftSource.cardyVC_ofReal, hankelContinuationW_ofReal src.hw hc hg.cont hg.int_lift hg.fourier_odd,
    hcb2]
  unfold fullLineSrc
  have hpos : 0 < xiStar + c ^ (-(2 / 3 : ℝ)) * langerShift c s := by rw [hσb]; exact hb
  rw [if_pos hpos, hσb, hankelContinuationW_ofReal src.hw hc hg.cont hg.int_lift hg.fourier_odd,
    hcb]
  set Δ' := deriv (virasoroDeltaChart c) (-(betaTip * s)) with hΔ'def
  set b := langerPos c s with hbdef
  set ε := c ^ (-(2 / 3 : ℝ)) with hεdef
  set V := src.cardyV (c / 12) (virasoroDeltaChart c (-(betaTip * s))) with hVdef
  set M := src.cardyNorm (c / 12) g with hMdef
  set G := g (virasoroDeltaChart c (-(betaTip * s))) with hGdef
  have hbne : b ≠ 0 := hb.ne'
  have key : (-(3 * betaTip) / (2 * b * c * ε) * Δ') * (ε * (2 * c * b / 3) * V / M) =
      betaTip * (-(M⁻¹) * V * Δ') := by
    rw [div_eq_mul_inv]
    field_simp
  have keyC : ((-(3 * betaTip) / (2 * b * c * ε) * Δ' : ℝ) : ℂ) *
      ((ε * (2 * c * b / 3) * V / M : ℝ) : ℂ) =
      (betaTip : ℂ) * (-((M : ℂ)⁻¹) * (V : ℂ) * (Δ' : ℂ)) := by
    exact_mod_cast key
  linear_combination (-((G : ℝ) : ℂ)) * keyC

/-- The full-line profile is measurable: it is real-valued and built from `g` on `(0, ∞)`, where `g` is
continuous (`TestClass.cont`). -/
lemma measurable_fullLineSrc {src : ShiftSource} {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : TestClass src (c / 12) g) : Measurable (fullLineSrc src c g) := by
  have hĝm : Measurable (Set.piecewise (Ici (0 : ℝ)) g (fun _ => (0 : ℝ))) :=
    ContinuousOn.measurable_piecewise hg.cont continuousOn_const measurableSet_Ici
  have hT : Continuous (fun s : ℝ => c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) ^ 2 / 3) := by fun_prop
  have hVc : Continuous (fun s : ℝ => src.cardyV (c / 12) (c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) ^ 2 / 3)) :=
    (src.continuous_cardyV (c / 12)).comp hT
  have hKc : Continuous (fun s : ℝ => c ^ (-(2 / 3 : ℝ)) * (2 * c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) / 3) *
      src.cardyV (c / 12) (c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) ^ 2 / 3) / src.cardyNorm (c / 12) g) := by
    fun_prop
  have hHm : Measurable (fun s : ℝ => if 0 < xiStar + c ^ (-(2 / 3 : ℝ)) * s then
      (c ^ (-(2 / 3 : ℝ)) * (2 * c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) / 3) *
        src.cardyV (c / 12) (c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) ^ 2 / 3) / src.cardyNorm (c / 12) g) *
        Set.piecewise (Ici (0 : ℝ)) g (fun _ => (0 : ℝ)) (c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) ^ 2 / 3)
      else 0) := by
    refine Measurable.ite ?_ (hKc.measurable.mul (hĝm.comp hT.measurable)) measurable_const
    exact measurableSet_lt measurable_const (by fun_prop)
  have hfun : fullLineSrc src c g = fun s : ℝ => ((if 0 < xiStar + c ^ (-(2 / 3 : ℝ)) * s then
      (c ^ (-(2 / 3 : ℝ)) * (2 * c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) / 3) *
        src.cardyV (c / 12) (c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) ^ 2 / 3) / src.cardyNorm (c / 12) g) *
        Set.piecewise (Ici (0 : ℝ)) g (fun _ => (0 : ℝ)) (c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) ^ 2 / 3)
      else 0 : ℝ) : ℂ) := by
    funext s
    unfold fullLineSrc
    by_cases h : 0 < xiStar + c ^ (-(2 / 3 : ℝ)) * s
    · have hT0 : 0 ≤ c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) ^ 2 / 3 := by positivity
      have hpw : Set.piecewise (Ici (0 : ℝ)) g (fun _ => (0 : ℝ)) (c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) ^ 2 / 3) =
          g (c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) ^ 2 / 3) :=
        Set.piecewise_eq_of_mem _ _ _ hT0
      rw [if_pos h, if_pos h, hpw, hankelContinuationW_ofReal src.hw hc hg.cont hg.int_lift hg.fourier_odd]
      push_cast
      ring
    · rw [if_neg h, if_neg h]
      simp
  rw [hfun]
  exact Complex.measurable_ofReal.comp hHm

/-- The normalised Airy profile `Φ_*` has total mass one in absolute value. -/
lemma phiStar_norm_integral : ∫ s : ℝ, ‖phiStar (s : ℂ)‖ = 1 := by
  have h := normProfileS_integral_norm airyExtremalProfile
  rw [normProfileS_airyExtremal_eq_phiStar] at h
  exact h

lemma phiStar_norm_integrable : Integrable (fun s : ℝ => ‖phiStar (s : ℂ)‖) :=
  phiStar_integrable.norm

/-- **`(R2)` on compact intervals, full-line profile** (`rigidity.tex`, Theorem R `(R2)`). Along a filter `l` on
which `c → ∞`, with the chart blow-up `psiS (psiTildeSrc src) (c n) (g n)` converging to `Φ_* = phiStar` locally
uniformly on `ℂ`, the full-line profiles satisfy `∫_{[-R,R]} |Φ_{c_n}(g_n) - Φ_*| → 0` for every `R > 0`.
Hypotheses: test classes `g_n` (`hg`) and integrability of `|Φ_{c_n}|` (`hint`, supplied by
`fullLineSrc_integral_norm`). Proof: change variables by the reparametrisation `σ_c` of the Langer chart,
which is a `C¹` increasing bijection of `σ_c([-R-1,R+1]) ⊇ [-R,R]` close to the identity. -/
theorem fullLineSrc_L1_Icc {ι : Type*} {l : Filter ι} {src : ShiftSource} {c : ι → ℝ} {g : ι → ℝ → ℝ}
    (hc : Tendsto c l atTop)
    (hF : TendstoLocallyUniformlyOn (fun n (s : ℂ) => psiS (psiTildeSrc src) (c n) (g n) s) phiStar l univ)
    (hg : ∀ᶠ n in l, TestClass src (c n / 12) (g n))
    (hint : ∀ᶠ n in l, Integrable (fun s : ℝ => ‖fullLineSrc src (c n) (g n) s‖))
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n => ∫ s in Icc (-R) R,
      ‖fullLineSrc src (c n) (g n) s - phiStar (s : ℂ)‖) l (𝓝 0) := by
  set R' : ℝ := R + 1 with hR'def
  have hR'pos : 0 < R' := by linarith
  set J : Set ℝ := Icc (-R') R' with hJdef
  set K : Set ℝ := Icc (-(R' + 1)) (R' + 1) with hKdef
  have hφc : Continuous (fun x : ℝ => phiStar (x : ℂ)) :=
    differentiable_phiStar.continuous.comp Complex.continuous_ofReal
  obtain ⟨Mφ0, hMφ0⟩ := (isCompact_Icc (a := -(R' + 1)) (b := R' + 1)).exists_bound_of_continuousOn
    hφc.continuousOn
  set Mφ : ℝ := max Mφ0 0 with hMφdef
  have hMφ : ∀ x ∈ K, ‖phiStar (x : ℂ)‖ ≤ Mφ := fun x hx => (hMφ0 x hx).trans (le_max_left _ _)
  have hMφnn : 0 ≤ Mφ := le_max_right _ _
  have hunif : UniformContinuousOn (fun x : ℝ => phiStar (x : ℂ)) K :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφc.continuousOn
  have hwinL : ∀ᶠ n in l, (0 < c n ∧ ∀ s ∈ J, |betaTip * s| ≤ virasoroAC (c n) ^ 2 ∧
      c n ^ (-(2 / 3 : ℝ)) * |s| ≤ xiStar / 4) := hc.eventually (psiS_chart_window_eventually R' hR'pos)
  have hUn : TendstoUniformlyOn (fun n (s : ℂ) => psiS (psiTildeSrc src) (c n) (g n) s) phiStar l
      (closedBall (0 : ℂ) R') :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).mp
      (hF.mono (subset_univ _))
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  set e : ℝ := η / (6 * R' + 3) with hedef
  have he : 0 < e := div_pos hη (by linarith)
  have he6 : 6 * R' * e < η := by
    rw [hedef, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨δφ, hδφ, hφδ⟩ := Metric.uniformContinuousOn_iff.mp hunif e he
  set θ : ℝ := min δφ (1 / 2) with hθdef
  have hθpos : 0 < θ := lt_min hδφ (by norm_num)
  set Kc : ℝ := 4 * (|chartParams.C_xi| * betaTip ^ 2 + 1 / 3) / xiStar with hKcdef
  have hεK : ∀ᶠ c' in atTop, c' ^ (-(2 / 3 : ℝ)) * (Kc * R' ^ 2) < θ := by
    have h := (eps_tendsto_zero.mul_const (Kc * R' ^ 2))
    simp only [zero_mul] at h
    exact h.eventually (gt_mem_nhds hθpos)
  have hsd := langerShift_deriv_close (R := R') hR'pos
    (show (0 : ℝ) < min (1 / 2) (e / (Mφ + 1)) from lt_min (by norm_num) (div_pos he (by linarith)))
  have hpsi_close : ∀ᶠ n in l, ∀ s ∈ J,
      dist (phiStar (s : ℂ)) (psiS (psiTildeSrc src) (c n) (g n) (s : ℂ)) < e := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hUn) e he] with n hn
    intro s hs
    refine hn (s : ℂ) ?_
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨hs.1, hs.2⟩
  filter_upwards [hwinL, hc.eventually hsd, hc.eventually hεK, hpsi_close, hg, hint] with n hwn hdn hεn hpn hgn hin
  obtain ⟨hcn, hwin⟩ := hwn
  set F : ℝ → ℂ := fun s => fullLineSrc src (c n) (g n) s - phiStar (s : ℂ) with hFdef
  set σ : ℝ → ℝ := langerShift (c n) with hσdef
  set d : ℝ → ℝ := fun s => -(3 * betaTip / (2 * langerPos (c n) s)) *
    (deriv virasoroXiInf ((((-(betaTip * s)) * c n ^ (-(2 / 3 : ℝ))) : ℝ) : ℂ)).re with hddef
  have hd : ∀ s ∈ J, HasDerivAt σ (d s) s := fun s hs =>
    (langerShift_hasDerivAt hcn (hwin s hs).1).congr_deriv (langerShift_deriv_eq hcn (hwin s hs).1)
  have hd_half : ∀ s ∈ J, |d s - 1| < 1 / 2 := fun s hs =>
    lt_of_lt_of_le (hdn s hs) (min_le_left _ _)
  have hd_pos : ∀ s ∈ J, 0 < d s := fun s hs => by
    have := abs_lt.mp (hd_half s hs)
    linarith [this.1]
  have hd_phi : ∀ s ∈ J, |d s - 1| * Mφ < e := by
    intro s hs
    have h1 : |d s - 1| < e / (Mφ + 1) := lt_of_lt_of_le (hdn s hs) (min_le_right _ _)
    have h2 : |d s - 1| * (Mφ + 1) < e := (lt_div_iff₀ (by linarith)).mp h1
    have h3 : |d s - 1| * Mφ ≤ |d s - 1| * (Mφ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have hθ_δ : θ ≤ δφ := min_le_left _ _
  have hθ_half : θ ≤ 1 / 2 := min_le_right _ _
  have hσ_close : ∀ s ∈ J, |σ s - s| < θ := by
    intro s hs
    have hs2 : s ^ 2 ≤ R' ^ 2 := sq_le_sq' (by linarith [hs.1]) hs.2
    have h1 := langerShift_close hcn (hwin s hs).1 (hwin s hs).2
    have hKc0 : 0 ≤ Kc := by
      rw [hKcdef]
      have := xiStar_pos
      positivity
    have h2 : Kc * c n ^ (-(2 / 3 : ℝ)) * s ^ 2 ≤ Kc * c n ^ (-(2 / 3 : ℝ)) * R' ^ 2 :=
      mul_le_mul_of_nonneg_left hs2 (mul_nonneg hKc0 (Real.rpow_nonneg hcn.le _))
    calc |σ s - s| ≤ Kc * c n ^ (-(2 / 3 : ℝ)) * s ^ 2 := h1
      _ ≤ Kc * c n ^ (-(2 / 3 : ℝ)) * R' ^ 2 := h2
      _ = c n ^ (-(2 / 3 : ℝ)) * (Kc * R' ^ 2) := by ring
      _ < θ := hεn
  have hσR : R ≤ σ R' := by
    have h := abs_le.mp (le_of_lt (lt_of_lt_of_le (hσ_close R' ⟨by linarith, le_rfl⟩) hθ_half))
    linarith [h.1]
  have hσL : σ (-R') ≤ -R := by
    have h := abs_le.mp (le_of_lt (lt_of_lt_of_le (hσ_close (-R') ⟨le_rfl, by linarith⟩) hθ_half))
    linarith [h.2]
  have hσcont : ContinuousOn σ J := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hsub : Icc (-R) R ⊆ σ '' J := fun x hx =>
    intermediate_value_Icc (show -R' ≤ R' by linarith) hσcont ⟨hσL.trans hx.1, hx.2.trans hσR⟩
  have hmono : StrictMonoOn σ J :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := d) (convex_Icc _ _) hσcont
      (fun x hx => ((hd x (interior_subset hx)).hasDerivWithinAt).mono interior_subset)
      (fun x hx => hd_pos x (interior_subset hx))
  have hinj : InjOn σ J := hmono.injOn
  have hFm : Measurable F := (measurable_fullLineSrc hcn hgn).sub hφc.measurable
  have hFi : Integrable (fun s : ℝ => ‖F s‖) :=
    Integrable.mono' (hin.add phiStar_norm_integrable) hFm.norm.aestronglyMeasurable
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact norm_sub_le _ _)
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun x hx => (hd x hx).hasDerivWithinAt) hinj (fun s : ℝ => ‖F s‖)
  have hpt : ∀ x ∈ J, ‖|d x| • ‖F (σ x)‖‖ ≤ 3 * e := by
    intro x hx
    have hσx_abs : |σ x| ≤ R' + 1 := by
      have := hσ_close x hx
      have h2 : |σ x| ≤ |σ x - x| + |x| := by
        calc |σ x| = |(σ x - x) + x| := by ring_nf
          _ ≤ |σ x - x| + |x| := abs_add_le _ _
      have hxR : |x| ≤ R' := abs_le.mpr ⟨hx.1, hx.2⟩
      linarith [hθ_half]
    have hσK : σ x ∈ K := abs_le.mp hσx_abs
    have hxK : x ∈ K := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hpsi : psiS (psiTildeSrc src) (c n) (g n) (x : ℂ) = (d x : ℂ) * fullLineSrc src (c n) (g n) (σ x) := by
      rw [psiS_eq_deriv_mul_fullLine hcn hgn (hwin x hx).1, langerShift_deriv_eq hcn (hwin x hx).1]
    have hnorm : ‖|d x| • ‖F (σ x)‖‖ = ‖psiS (psiTildeSrc src) (c n) (g n) (x : ℂ) -
        (d x : ℂ) * phiStar ((σ x : ℝ) : ℂ)‖ := by
      rw [Real.norm_of_nonneg (smul_nonneg (abs_nonneg _) (norm_nonneg _)), smul_eq_mul]
      have e1 : psiS (psiTildeSrc src) (c n) (g n) (x : ℂ) - (d x : ℂ) * phiStar ((σ x : ℝ) : ℂ) =
          (d x : ℂ) * F (σ x) := by
        rw [hpsi, hFdef]
        ring
      rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hdec : psiS (psiTildeSrc src) (c n) (g n) (x : ℂ) - (d x : ℂ) * phiStar ((σ x : ℝ) : ℂ) =
        (psiS (psiTildeSrc src) (c n) (g n) (x : ℂ) - phiStar (x : ℂ)) +
          (phiStar (x : ℂ) - phiStar ((σ x : ℝ) : ℂ)) +
          ((1 - (d x : ℂ)) * phiStar ((σ x : ℝ) : ℂ)) := by ring
    have h1 : ‖psiS (psiTildeSrc src) (c n) (g n) (x : ℂ) - phiStar (x : ℂ)‖ < e := by
      rw [← dist_eq_norm, dist_comm]
      exact hpn x hx
    have hdist : dist x (σ x) < δφ := by
      rw [Real.dist_eq, abs_sub_comm]
      exact lt_of_lt_of_le (hσ_close x hx) hθ_δ
    have h2 : ‖phiStar (x : ℂ) - phiStar ((σ x : ℝ) : ℂ)‖ < e := by
      rw [← dist_eq_norm]
      exact hφδ x hxK (σ x) hσK hdist
    have h3 : ‖(1 - (d x : ℂ)) * phiStar ((σ x : ℝ) : ℂ)‖ < e := by
      have e3 : (1 - (d x : ℂ)) = ((1 - d x : ℝ) : ℂ) := by push_cast; ring
      rw [e3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      calc |d x - 1| * ‖phiStar ((σ x : ℝ) : ℂ)‖ ≤ |d x - 1| * Mφ :=
            mul_le_mul_of_nonneg_left (hMφ _ hσK) (abs_nonneg _)
        _ < e := hd_phi x hx
    have hsum : ‖psiS (psiTildeSrc src) (c n) (g n) (x : ℂ) - (d x : ℂ) * phiStar ((σ x : ℝ) : ℂ)‖ < 3 * e := by
      rw [hdec]
      have t1 := norm_add_le
        ((psiS (psiTildeSrc src) (c n) (g n) (x : ℂ) - phiStar (x : ℂ)) +
          (phiStar (x : ℂ) - phiStar ((σ x : ℝ) : ℂ)))
        ((1 - (d x : ℂ)) * phiStar ((σ x : ℝ) : ℂ))
      have t2 := norm_add_le (psiS (psiTildeSrc src) (c n) (g n) (x : ℂ) - phiStar (x : ℂ))
        (phiStar (x : ℂ) - phiStar ((σ x : ℝ) : ℂ))
      linarith
    rw [hnorm]
    exact hsum.le
  have hint3 : ∫ x in J, |d x| • ‖F (σ x)‖ ≤ 6 * R' * e := by
    have hb := norm_setIntegral_le_of_norm_le_const_ae' (μ := volume) (s := J)
      (f := fun x => |d x| • ‖F (σ x)‖) (C := 3 * e) measure_Icc_lt_top
      (Eventually.of_forall fun x hx => hpt x hx)
    have hvol : volume.real J = 2 * R' := by
      rw [hJdef, Real.volume_real_Icc_of_le (by linarith)]
      ring
    rw [hvol] at hb
    calc ∫ x in J, |d x| • ‖F (σ x)‖ ≤ |∫ x in J, |d x| • ‖F (σ x)‖| := le_abs_self _
      _ = ‖∫ x in J, |d x| • ‖F (σ x)‖‖ := (Real.norm_eq_abs _).symm
      _ ≤ 3 * e * (2 * R') := hb
      _ = 6 * R' * e := by ring
  have hmain : ∫ s in Icc (-R) R, ‖F s‖ ≤ ∫ x in σ '' J, ‖F x‖ :=
    setIntegral_mono_set hFi.integrableOn (Eventually.of_forall fun x => norm_nonneg _)
      (Eventually.of_forall fun x hx => hsub hx)
  rw [hcov] at hmain
  have hfin : ∫ s in Icc (-R) R, ‖F s‖ < η := lt_of_le_of_lt (hmain.trans hint3) he6
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun x _ => norm_nonneg _)]
  exact hfin

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.fullLineSrc_L1_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Mixtures.fullLineSrc_L1_Icc

end FormalResearch.ModularBootstrap.Mixtures
