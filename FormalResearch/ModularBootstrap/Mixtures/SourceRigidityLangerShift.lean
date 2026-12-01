module

public import FormalResearch.ModularBootstrap.ConcreteBootstrap.LangerChart
public import FormalResearch.ModularBootstrap.Constants

/-!
# The Langer chart against the linear `b`-chart (full-line clause of `rig:R`, `(R2)`)

Source: `CFT/modular_bootstrap/paper/blowup_limit.tex`, the normalisation remark (a) for `Φ_{c̃}`, and
`rigidity.tex`, Theorem R `(R2)`. The full-line profile `fullLineSrc` (`Mixtures/SourceRigidityFullLine`) is
written in the linear variable `b = ξ_* + ε s`, `ε = c^{-2/3}`, while the chart blow-up `psiS` is written in the
Langer variable `u = -β s`. Here `Δ_c = virasoroDeltaChart c` is the Langer chart, `langerPos c s = √(3Δ_c(-βs)/c)`
is its `b`-coordinate, and `langerShift c s = (langerPos c s - ξ_*)/ε` is the reparametrised linear variable.

* `deltaChart_lin_bound`: `|Δ_c(-βs) - c(ξ_* + ε s)²/3| ≤ K c^{-1/3} s²`, `K = |C_ξ| β² + 1/3`, from the Langer
  error bound `virasoro_deltaChart_err`, the identities `ξ̄ = ξ_*²/3`, `c_* β = 2ξ_*/3`, and `c = q³`, `q = c^{1/3}`.
* `langerShift_close`: `|σ_c(s) - s| ≤ (4K/ξ_*) ε s²`.
* `langerShift_hasDerivAt`, `langerShift_deriv_eq`: `σ_c'(s) = -(3β/(2 b)) Re ξ_Inf'(-β s ε)`.
* `langerShift_deriv_close`: `σ_c' → 1` uniformly on compacts (continuity of `ξ_Inf'` at `0`, `ξ_Inf'(0) = -c_*`).

Scope: real chart identities only; no measure theory. The chart window is `|β s| ≤ AC(c)²`.
-/

@[expose] public section

open Filter Topology Set Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.ConcreteBootstrap

/-- Cube-root bookkeeping: with `q = c^{1/3}`, `c = q³`, `c^{-2/3} = (q²)⁻¹`, `c^{-1/3} = q⁻¹`. -/
lemma cube_root_facts {c : ℝ} (hc : 0 < c) :
    c = (c ^ (1 / 3 : ℝ)) ^ 3 ∧ c ^ (-(2 / 3 : ℝ)) = ((c ^ (1 / 3 : ℝ)) ^ 2)⁻¹ ∧
      c ^ (-(1 / 3 : ℝ)) = (c ^ (1 / 3 : ℝ))⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  · rw [Real.rpow_neg hc.le, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  · rw [Real.rpow_neg hc.le]

lemma langer_ac_sq_tendsto : Tendsto (fun c : ℝ => virasoroAC c ^ 2) atTop atTop := by
  have h : Tendsto (fun c : ℝ => 2 * virasoroBV ^ 2 * c ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by have := virasoroBV_pos; positivity)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
  exact (virasoroAC_sq c hc).symm

lemma eps_tendsto_zero : Tendsto (fun c : ℝ => c ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).inv_tendsto_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
  show (c ^ ((2 : ℝ) / 3))⁻¹ = c ^ (-(2 / 3 : ℝ))
  rw [Real.rpow_neg hc]

/-- The `b`-coordinate of the Langer chart at `s`: `√(3Δ_c(-β s)/c)`. -/
noncomputable def langerPos (c s : ℝ) : ℝ :=
  Real.sqrt (3 * virasoroDeltaChart c (-(betaTip * s)) / c)

/-- The reparametrised linear variable `σ_c(s) = (b_c(s) - ξ_*)/ε`, `ε = c^{-2/3}`. -/
noncomputable def langerShift (c s : ℝ) : ℝ :=
  (langerPos c s - xiStar) / c ^ (-(2 / 3 : ℝ))

lemma chart_window_neg {c s : ℝ} (hs : |betaTip * s| ≤ virasoroAC c ^ 2) :
    |-(betaTip * s)| ≤ virasoroAC c ^ 2 := by rwa [abs_neg]

/-- **Langer against linear, pointwise.** With `K = |C_ξ| β² + 1/3`, for `|β s| ≤ AC(c)²`:
`|Δ_c(-β s) - c(ξ_* + c^{-2/3} s)²/3| ≤ K c^{-1/3} s²`. -/
lemma deltaChart_lin_bound {c : ℝ} (hc : 0 < c) {s : ℝ} (hs : |betaTip * s| ≤ virasoroAC c ^ 2) :
    |virasoroDeltaChart c (-(betaTip * s)) - c * (xiStar + c ^ (-(2 / 3 : ℝ)) * s) ^ 2 / 3| ≤
      (|chartParams.C_xi| * betaTip ^ 2 + 1 / 3) * (c ^ (-(1 / 3 : ℝ)) * s ^ 2) := by
  have herr := virasoro_deltaChart_err hc (chart_window_neg hs)
  obtain ⟨hc3, hε, hq⟩ := cube_root_facts hc
  have hβ : betaTip ≠ 0 := betaTip_pos.ne'
  have hqpos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  have alg : ∀ q : ℝ, 0 < q → ∀ D : ℝ,
      D - q ^ 3 * (xiStar + (q ^ 2)⁻¹ * s) ^ 2 / 3 =
        (D - (xiBar * q ^ 3 - cStar * q * (-(betaTip * s)))) - q⁻¹ * s ^ 2 / 3 := by
    intro q hq0 D
    have hcs : cStar = 2 * xiStar / (3 * betaTip) := rfl
    have hxb : xiBar = xiStar ^ 2 / 3 := rfl
    rw [hxb, hcs]
    field_simp
    ring
  have key := alg _ hqpos (virasoroDeltaChart c (-(betaTip * s)))
  rw [← hc3] at key
  rw [hε]
  rw [← hq] at key
  rw [key]
  set E := virasoroDeltaChart c (-(betaTip * s)) - (xiBar * c - cStar * c ^ (1 / 3 : ℝ) * (-(betaTip * s)))
    with hE_def
  have hEb : |E| ≤ |chartParams.C_xi| * betaTip ^ 2 * (c ^ (-(1 / 3 : ℝ)) * s ^ 2) := by
    have h1 : chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * (-(betaTip * s)) ^ 2 ≤
        |chartParams.C_xi| * (c ^ (-(1 / 3 : ℝ)) * s ^ 2 * betaTip ^ 2) := by
      have h0 : chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * (-(betaTip * s)) ^ 2 =
          chartParams.C_xi * (c ^ (-(1 / 3 : ℝ)) * s ^ 2 * betaTip ^ 2) := by ring
      rw [h0]
      exact mul_le_mul_of_nonneg_right (le_abs_self _)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _) (sq_nonneg _)) (sq_nonneg _))
    calc |E| ≤ chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * (-(betaTip * s)) ^ 2 := herr
      _ ≤ |chartParams.C_xi| * (c ^ (-(1 / 3 : ℝ)) * s ^ 2 * betaTip ^ 2) := h1
      _ = |chartParams.C_xi| * betaTip ^ 2 * (c ^ (-(1 / 3 : ℝ)) * s ^ 2) := by ring
  have hX : 0 ≤ c ^ (-(1 / 3 : ℝ)) * s ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hc.le _) (sq_nonneg _)
  have habs : |E - c ^ (-(1 / 3 : ℝ)) * s ^ 2 / 3| ≤ |E| + c ^ (-(1 / 3 : ℝ)) * s ^ 2 / 3 := by
    have h3' : 0 ≤ c ^ (-(1 / 3 : ℝ)) * s ^ 2 / 3 := by linarith
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h3']
  have hK : (|chartParams.C_xi| * betaTip ^ 2 + 1 / 3) * (c ^ (-(1 / 3 : ℝ)) * s ^ 2) =
      |chartParams.C_xi| * betaTip ^ 2 * (c ^ (-(1 / 3 : ℝ)) * s ^ 2) +
        c ^ (-(1 / 3 : ℝ)) * s ^ 2 / 3 := by ring
  rw [hK]
  linarith

/-- **Shift bound.** For `|β s| ≤ AC(c)²` and `ε|s| ≤ ξ_*/4`:
`|σ_c(s) - s| ≤ (4K/ξ_*) ε s²`, `K = |C_ξ| β² + 1/3`, `ε = c^{-2/3}`. -/
lemma langerShift_close {c : ℝ} (hc : 0 < c) {s : ℝ} (hs : |betaTip * s| ≤ virasoroAC c ^ 2)
    (hsmall : c ^ (-(2 / 3 : ℝ)) * |s| ≤ xiStar / 4) :
    |langerShift c s - s| ≤ 4 * (|chartParams.C_xi| * betaTip ^ 2 + 1 / 3) / xiStar *
      c ^ (-(2 / 3 : ℝ)) * s ^ 2 := by
  have hK := deltaChart_lin_bound hc hs
  have hΔ : 0 < virasoroDeltaChart c (-(betaTip * s)) := virasoroDeltaChart_pos hc (chart_window_neg hs)
  have hεpos : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc _
  have hXε : (c ^ (-(1 / 3 : ℝ)) * s ^ 2) / (c * c ^ (-(2 / 3 : ℝ))) = c ^ (-(2 / 3 : ℝ)) * s ^ 2 := by
    obtain ⟨hc3, hε, hq⟩ := cube_root_facts hc
    have hqpos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
    rw [hε, hq]
    nth_rewrite 2 [hc3]
    field_simp
  have hbL : 3 * xiStar / 4 ≤ xiStar + c ^ (-(2 / 3 : ℝ)) * s := by
    have h1 : c ^ (-(2 / 3 : ℝ)) * (-|s|) ≤ c ^ (-(2 / 3 : ℝ)) * s :=
      mul_le_mul_of_nonneg_left (neg_abs_le s) hεpos.le
    linarith
  set ε := c ^ (-(2 / 3 : ℝ)) with hεdef
  set X := c ^ (-(1 / 3 : ℝ)) * s ^ 2 with hXdef
  set D := virasoroDeltaChart c (-(betaTip * s)) with hDdef
  set K := |chartParams.C_xi| * betaTip ^ 2 + 1 / 3 with hKdef
  set bL := xiStar + ε * s with hbLdef
  set b := langerPos c s with hbdef
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = 3 * D / c := by
    rw [hbdef, langerPos]
    exact Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hΔ.le) hc.le)
  have hdiff : (b - bL) * (b + bL) = 3 / c * (D - c * bL ^ 2 / 3) := by
    have e : (b - bL) * (b + bL) = b ^ 2 - bL ^ 2 := by ring
    rw [e, hb2]
    field_simp
  have hbLpos : 3 * xiStar / 4 ≤ bL := hbL
  have h2 : |b - bL| * (b + bL) ≤ 3 / c * (K * X) := by
    have hbL' : 0 ≤ b + bL := by linarith [xiStar_pos]
    have : |b - bL| * (b + bL) = |(b - bL) * (b + bL)| := by
      rw [abs_mul, abs_of_nonneg hbL']
    rw [this, hdiff, abs_mul, abs_of_pos (show (0 : ℝ) < 3 / c by positivity)]
    exact mul_le_mul_of_nonneg_left hK (by positivity)
  have h3 : |b - bL| * (3 * xiStar / 4) ≤ 3 / c * (K * X) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) h2
  have hσ : langerShift c s - s = (b - bL) / ε := by
    show (b - xiStar) / ε - s = (b - bL) / ε
    rw [hbLdef]
    field_simp
    ring
  rw [hσ, abs_div, abs_of_pos hεpos]
  have h4 : |b - bL| ≤ 4 * K / xiStar * X / c := by
    have h5 := (le_div_iff₀ (show (0 : ℝ) < 3 * xiStar / 4 by linarith [xiStar_pos])).mpr h3
    calc |b - bL| ≤ 3 / c * (K * X) / (3 * xiStar / 4) := h5
      _ = 4 * K / xiStar * X / c := by field_simp
  calc |b - bL| / ε ≤ 4 * K / xiStar * X / c / ε :=
        div_le_div_of_nonneg_right h4 hεpos.le
    _ = 4 * K / xiStar * (X / (c * ε)) := by
        field_simp
    _ = 4 * (|chartParams.C_xi| * betaTip ^ 2 + 1 / 3) / xiStar * ε * s ^ 2 := by
        rw [hXε, hKdef]
        ring

/-- The `b`-coordinate is positive on the chart window. -/
lemma langerPos_pos {c : ℝ} (hc : 0 < c) {s : ℝ} (hs : |betaTip * s| ≤ virasoroAC c ^ 2) :
    0 < langerPos c s := by
  have hΔ : 0 < virasoroDeltaChart c (-(betaTip * s)) := virasoroDeltaChart_pos hc (chart_window_neg hs)
  unfold langerPos
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hΔ) hc)

/-- **Derivative of the reparametrisation.** On the chart window, with `b = langerPos c s > 0`. -/
lemma langerShift_hasDerivAt {c : ℝ} (hc : 0 < c) {s : ℝ} (hs : |betaTip * s| ≤ virasoroAC c ^ 2) :
    HasDerivAt (langerShift c)
      (-(3 * betaTip) / (2 * langerPos c s * c * c ^ (-(2 / 3 : ℝ))) *
        deriv (virasoroDeltaChart c) (-(betaTip * s))) s := by
  have hu := chart_window_neg hs
  have hΔ : 0 < virasoroDeltaChart c (-(betaTip * s)) := virasoroDeltaChart_pos hc hu
  have hΔd : HasDerivAt (virasoroDeltaChart c) (deriv (virasoroDeltaChart c) (-(betaTip * s)))
      (-(betaTip * s)) := (virasoroDeltaChart_hasDerivAt hc hu).differentiableAt.hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ => -(betaTip * t)) (-(betaTip * 1)) s :=
    ((hasDerivAt_id s).const_mul betaTip).neg
  have hcomp := hΔd.comp s hlin
  have hf := (hcomp.const_mul 3).div_const c
  have hne : 3 * virasoroDeltaChart c (-(betaTip * s)) / c ≠ 0 :=
    (div_pos (mul_pos (by norm_num) hΔ) hc).ne'
  have hsq := hf.sqrt hne
  have hfin := (hsq.sub_const xiStar).div_const (c ^ (-(2 / 3 : ℝ)))
  have hb : 0 < langerPos c s := langerPos_pos hc hs
  have hεpos : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc _
  simp only [Function.comp_apply] at hfin
  refine HasDerivAt.congr_deriv hfin ?_
  unfold langerPos at hb ⊢
  field_simp

/-- **Derivative in the Airy variable.** `σ_c'(s) = -(3β/(2b)) Re ξ_Inf'(-β s ε)`. -/
lemma langerShift_deriv_eq {c : ℝ} (hc : 0 < c) {s : ℝ} (hs : |betaTip * s| ≤ virasoroAC c ^ 2) :
    -(3 * betaTip) / (2 * langerPos c s * c * c ^ (-(2 / 3 : ℝ))) *
        deriv (virasoroDeltaChart c) (-(betaTip * s)) =
      -(3 * betaTip / (2 * langerPos c s)) *
        (deriv virasoroXiInf (((-(betaTip * s)) * c ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)).re := by
  have hu := chart_window_neg hs
  rw [(virasoroDeltaChart_hasDerivAt hc hu).deriv]
  have hb : 0 < langerPos c s := langerPos_pos hc hs
  have hqpos : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  have hcε : c * c ^ (-(2 / 3 : ℝ)) = c ^ (1 / 3 : ℝ) := by
    obtain ⟨hc3, hε, -⟩ := cube_root_facts hc
    rw [hε]
    nth_rewrite 1 [hc3]
    field_simp
  rw [← hcε]
  have hεpos : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hc _
  field_simp

/-- Continuity of `ξ_Inf'` at `0`: `Re ξ_Inf'` is close to `-c_*` near `0` (real arguments). -/
lemma xiInf_deriv_re_near_zero {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x : ℝ, |x| < δ → |(deriv virasoroXiInf (x : ℂ)).re + cStar| < η := by
  have hcont : ContinuousAt (deriv virasoroXiInf) 0 :=
    (virasoroXiInf_an.deriv 0 (mem_ball_self virasoroRUInf_pos)).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont η hη
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hd : dist (x : ℂ) 0 < δ := by
    rw [Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs]; exact hx
  have h := hball hd
  rw [virasoroXiInf_deriv_zero, dist_eq_norm] at h
  have h2 : |(deriv virasoroXiInf (x : ℂ)).re + cStar| ≤
      ‖deriv virasoroXiInf (x : ℂ) - -(cStar : ℂ)‖ := by
    have e : (deriv virasoroXiInf (x : ℂ)).re + cStar =
        (deriv virasoroXiInf (x : ℂ) - -(cStar : ℂ)).re := by
      simp
    rw [e, ← Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  linarith

/-- **Uniform Jacobian limit.** On `|s| ≤ R`, `σ_c'(s) → 1` uniformly as `c → ∞`; the derivative is written
in the Airy form `-(3β/(2b)) Re ξ_Inf'(-β s ε)` of `langerShift_deriv_eq`. -/
lemma langerShift_deriv_close {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∀ᶠ c in atTop, ∀ s ∈ Icc (-R) R,
      |-(3 * betaTip / (2 * langerPos c s)) *
          (deriv virasoroXiInf ((((-(betaTip * s)) * c ^ (-(2 / 3 : ℝ)) : ℝ)) : ℂ)).re - 1| < η := by
  have hβ := betaTip_pos
  have hξ := xiStar_pos
  have hcs : 3 * betaTip * cStar = 2 * xiStar := by
    unfold cStar; field_simp
  obtain ⟨δ, hδ, hnear⟩ := xiInf_deriv_re_near_zero
    (show (0 : ℝ) < η * xiStar / (12 * (betaTip + 1)) by positivity)
  have hK0 : 0 ≤ 4 * (|chartParams.C_xi| * betaTip ^ 2 + 1 / 3) / xiStar := by positivity
  have hε_R : Tendsto (fun c : ℝ => c ^ (-(2 / 3 : ℝ)) * (betaTip * R)) atTop (𝓝 0) := by
    simpa using eps_tendsto_zero.mul_const (betaTip * R)
  have hε_R1 : Tendsto (fun c : ℝ => c ^ (-(2 / 3 : ℝ)) * (R + 1)) atTop (𝓝 0) := by
    simpa using eps_tendsto_zero.mul_const (R + 1)
  have hε_R2 : Tendsto (fun c : ℝ => c ^ (-(2 / 3 : ℝ)) * R ^ 2) atTop (𝓝 0) := by
    simpa using eps_tendsto_zero.mul_const (R ^ 2)
  have e1 := hε_R.eventually (gt_mem_nhds hδ)
  have e2 := hε_R1.eventually (gt_mem_nhds (show 0 < xiStar * η / 8 by positivity))
  have e2' := hε_R1.eventually (gt_mem_nhds (show 0 < xiStar / 2 by positivity))
  have e3 := hε_R2.eventually (gt_mem_nhds (show
    (0 : ℝ) < 1 / (4 * (|chartParams.C_xi| * betaTip ^ 2 + 1 / 3) / xiStar + 1) by positivity))
  have e4 := eps_tendsto_zero.eventually (gt_mem_nhds (show (0 : ℝ) < xiStar / (4 * R) by
    have := xiStar_pos; positivity))
  have e4' : ∀ᶠ c : ℝ in atTop, c ^ (-(2 / 3 : ℝ)) * (4 * R) < xiStar := by
    filter_upwards [e4] with c hc4
    exact (lt_div_iff₀ (by positivity)).mp hc4
  have e5 := langer_ac_sq_tendsto.eventually (eventually_ge_atTop (betaTip * R))
  have e6 := eventually_ge_atTop (1 : ℝ)
  filter_upwards [e1, e2, e2', e3, e4', e5, e6] with c h1 h2 h2' h3 h4 h5 h6
  intro s hs
  have hcpos : 0 < c := by linarith
  have hεpos : 0 < c ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hcpos _
  have hsabs : |s| ≤ R := abs_le.mpr ⟨hs.1, hs.2⟩
  have hwin : |betaTip * s| ≤ virasoroAC c ^ 2 := by
    rw [abs_mul, abs_of_pos hβ]
    have : betaTip * |s| ≤ betaTip * R := mul_le_mul_of_nonneg_left hsabs hβ.le
    linarith
  have hsmall : c ^ (-(2 / 3 : ℝ)) * |s| ≤ xiStar / 4 := by
    have h1 : c ^ (-(2 / 3 : ℝ)) * |s| ≤ c ^ (-(2 / 3 : ℝ)) * R :=
      mul_le_mul_of_nonneg_left hsabs hεpos.le
    linarith
  have hclose := langerShift_close hcpos hwin hsmall
  -- the shift is within 1 of `s`
  have hs2 : s ^ 2 ≤ R ^ 2 := by
    calc s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      _ ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg s) hsabs 2
  set ε := c ^ (-(2 / 3 : ℝ)) with hεdef
  set M := 4 * (|chartParams.C_xi| * betaTip ^ 2 + 1 / 3) / xiStar with hMdef
  have hMε : 0 ≤ M * ε := mul_nonneg hK0 hεpos.le
  have hM1 : M * ε * s ^ 2 ≤ 1 := by
    have A : M * (ε * s ^ 2) ≤ M * (ε * R ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs2 hεpos.le) hK0
    have B : M * (ε * R ^ 2) ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left h3.le hK0
    have C : M * (1 / (M + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by linarith)]
      linarith
    rw [mul_assoc]
    linarith
  have hσ1 : |langerShift c s - s| ≤ 1 := hclose.trans hM1
  have hσabs : |langerShift c s| ≤ R + 1 := by
    have : |langerShift c s| ≤ |s| + |langerShift c s - s| := by
      calc |langerShift c s| = |s + (langerShift c s - s)| := by ring_nf
        _ ≤ |s| + |langerShift c s - s| := abs_add_le _ _
    linarith
  have hbσ : langerShift c s * ε = langerPos c s - xiStar := by
    unfold langerShift
    exact div_mul_cancel₀ _ hεpos.ne'
  have hbdev : |langerPos c s - xiStar| ≤ (R + 1) * ε := by
    rw [← hbσ, abs_mul, abs_of_pos hεpos]
    exact mul_le_mul_of_nonneg_right hσabs hεpos.le
  have hbdev' : |langerPos c s - xiStar| < xiStar * η / 8 := by
    have : (R + 1) * ε < xiStar * η / 8 := by linarith [h2]
    linarith
  have hb_lo : xiStar / 2 ≤ langerPos c s := by
    have := (abs_le.mp (show |langerPos c s - xiStar| ≤ xiStar / 2 by
      have : (R + 1) * ε < xiStar / 2 := by linarith [h2']
      linarith))
    linarith [this.1]
  have hb_pos : 0 < langerPos c s := by linarith
  -- the Airy argument
  set x : ℝ := (-(betaTip * s)) * c ^ (-(2 / 3 : ℝ)) with hxdef
  have hx : |x| < δ := by
    rw [hxdef, abs_mul, abs_neg, abs_mul, abs_of_pos hβ, abs_of_pos hεpos]
    have : betaTip * |s| ≤ betaTip * R := mul_le_mul_of_nonneg_left hsabs hβ.le
    have : betaTip * |s| * ε ≤ betaTip * R * ε :=
      mul_le_mul_of_nonneg_right (by linarith) hεpos.le
    linarith [h1]
  have hRp := hnear x hx
  set Rp := (deriv virasoroXiInf (x : ℂ)).re with hRp_def
  set b := langerPos c s with hb_def
  have iden : -(3 * betaTip / (2 * b)) * Rp - 1 =
      -(3 * betaTip / (2 * b)) * (Rp + cStar) + (xiStar - b) / b := by
    field_simp
    linear_combination hcs
  have hk : 3 * betaTip / (2 * b) ≤ 3 * betaTip / xiStar := by
    rw [div_le_div_iff₀ (by linarith) hξ]
    have := mul_le_mul_of_nonneg_left hb_lo hβ.le
    linarith
  have hterm1 : 3 * betaTip / (2 * b) * |Rp + cStar| ≤ 3 * betaTip / xiStar * (η * xiStar / (12 * (betaTip + 1))) :=
    mul_le_mul hk hRp.le (abs_nonneg _) (div_pos (by linarith) hξ).le
  have hterm1' : 3 * betaTip / xiStar * (η * xiStar / (12 * (betaTip + 1))) ≤ η / 4 := by
    have e : 3 * betaTip / xiStar * (η * xiStar / (12 * (betaTip + 1))) =
        3 * betaTip * η / (12 * (betaTip + 1)) := by
      field_simp
    have e2 : η / 4 * (12 * (betaTip + 1)) = 3 * betaTip * η + 3 * η := by ring
    rw [e, div_le_iff₀ (by positivity), e2]
    linarith
  have hterm2 : |xiStar - b| / b ≤ η / 4 := by
    rw [div_le_iff₀ (by linarith), abs_sub_comm]
    have : η / 4 * (xiStar / 2) ≤ η / 4 * b := mul_le_mul_of_nonneg_left hb_lo (by linarith)
    linarith [hbdev']
  have hfinal : |-(3 * betaTip / (2 * b)) * (Rp + cStar) + (xiStar - b) / b| < η := by
    calc |-(3 * betaTip / (2 * b)) * (Rp + cStar) + (xiStar - b) / b|
        ≤ |-(3 * betaTip / (2 * b)) * (Rp + cStar)| + |(xiStar - b) / b| := abs_add_le _ _
      _ = 3 * betaTip / (2 * b) * |Rp + cStar| + |xiStar - b| / b := by
        rw [abs_mul, abs_neg, abs_of_pos (div_pos (by linarith) (by linarith)), abs_div,
          abs_of_pos hb_pos]
      _ < η := by linarith
  rw [iden]
  exact hfinal

end FormalResearch.ModularBootstrap.Mixtures
