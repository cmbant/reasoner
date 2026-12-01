module

public import FormalResearch.ModularBootstrap.Upper.Ramped.LangerTau

/-! # A5 step R4: the first derivative of the Langer integral `J` at the tip

`J(r) = ∫₀¹ 2 t² H(r t²) dt` has `J'(0) = (2/5) H'(0)` (differentiation under the integral sign, `H ∈ C¹` near `0`).
Also: `langerQ_hasDerivAt_zero` (`Q'(0) = π²/2`), `langerH_hasDerivAt_zero` (`H'(0) = H(0)π/(12√2)`), `langerG_hasDerivAt_zero`
(`G = (J/(2k))^{2/3}`, `G'(0) = π/(30√2)`) and **`langerTau_deriv2_xiStar`: `τ''(ξ_*) = π/(15√2)`**.  This is the only chart input of the A5 finite-part
cancellation `c₂ = 0` (`s₁ = 7√2π/30`, see the A5 notes).  Class: proved. -/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartJet

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Ramped

theorem langerJ_hasDerivAt_zero :
    HasDerivAt langerJ ((2 / 5 : ℝ) * deriv langerH 0) 0 := by
  have hξ := xiStar_pos
  have hH : ContDiffOn ℝ 1 langerH (ball (0 : ℝ) xiStar) := contDiffOn_langerH 1
  have hopen : IsOpen (ball (0 : ℝ) xiStar) := isOpen_ball
  have hHd : ∀ s ∈ ball (0 : ℝ) xiStar, HasDerivAt langerH (deriv langerH s) s := fun s hs =>
    ((hH.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hs)).hasDerivAt
  have hdc : ContinuousOn (deriv langerH) (ball (0 : ℝ) xiStar) :=
    hH.continuousOn_deriv_of_isOpen hopen le_rfl
  have hHc : ContinuousOn langerH (ball (0 : ℝ) xiStar) := hH.continuousOn
  set ε : ℝ := xiStar / 2 with hε
  have hεpos : 0 < ε := by positivity
  have hsub : closedBall (0 : ℝ) ε ⊆ ball (0 : ℝ) xiStar := closedBall_subset_ball (by rw [hε]; linarith)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℝ) ε).exists_bound_of_continuousOn (hdc.mono hsub)
  have hmem : ∀ x ∈ ball (0 : ℝ) ε, ∀ t ∈ Ioc (0 : ℝ) 1, x * t ^ 2 ∈ closedBall (0 : ℝ) ε := by
    intro x hx t ht
    have h1 := mem_ball_zero_iff.1 hx
    rw [Real.norm_eq_abs] at h1
    rw [mem_closedBall_zero_iff, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht.1]
    have : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have h0 := abs_nonneg x
    nlinarith only [h1, this, h0, ht.1, mul_le_mul_of_nonneg_left this h0]
  have hmemc : ∀ x ∈ ball (0 : ℝ) ε, ∀ t ∈ Icc (0 : ℝ) 1, x * t ^ 2 ∈ ball (0 : ℝ) xiStar := by
    intro x hx t ht
    have h1 := mem_ball_zero_iff.1 hx
    rw [Real.norm_eq_abs] at h1
    rw [mem_ball_zero_iff, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
    have h0 := abs_nonneg x
    have hεx : ε < xiStar := by rw [hε]; linarith
    nlinarith only [h1, this, h0, ht.1, hεx, mul_le_mul_of_nonneg_left this h0]
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (x₀ := (0 : ℝ))
    (F := fun r t => 2 * t ^ 2 * langerH (r * t ^ 2))
    (F' := fun r t => 2 * t ^ 2 * (deriv langerH (r * t ^ 2) * t ^ 2))
    (s := ball (0 : ℝ) ε) (bound := fun t => 2 * t ^ 2 * (K * t ^ 2)) (ball_mem_nhds (0 : ℝ) hεpos) ?_ ?_ ?_ ?_ ?_ ?_
  · have hF'0 : (∫ t in (0 : ℝ)..1, 2 * t ^ 2 * (deriv langerH (0 * t ^ 2) * t ^ 2)) =
        (2 / 5 : ℝ) * deriv langerH 0 := by
      simp only [zero_mul]
      have : ∀ t : ℝ, 2 * t ^ 2 * (deriv langerH 0 * t ^ 2) = (2 * deriv langerH 0) * t ^ 4 := fun t => by ring
      simp_rw [this]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring
    rw [hF'0] at hres
    exact hres.2
  · -- measurability of `F x` for `x ∈ ball 0 ε`
    have hmeas : ∀ x ∈ ball (0 : ℝ) ε, AEStronglyMeasurable (fun t : ℝ => 2 * t ^ 2 * langerH (x * t ^ 2))
        (volume.restrict (Ι (0 : ℝ) 1)) := by
      intro x hx
      refine ContinuousOn.aestronglyMeasurable ?_ (by rw [Set.uIoc_of_le zero_le_one]; exact measurableSet_Ioc)
      rw [Set.uIoc_of_le zero_le_one]
      refine (continuousOn_const.mul (continuous_pow 2).continuousOn).mul ?_
      exact hHc.comp ((continuous_const.mul (continuous_pow 2)).continuousOn)
        (fun t ht => hmemc x hx t ⟨ht.1.le, ht.2⟩)
    exact Filter.eventually_of_mem (ball_mem_nhds (0 : ℝ) hεpos) hmeas
  · refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_const.mul (continuous_pow 2).continuousOn).mul ?_
    exact hHc.comp ((continuous_const.mul (continuous_pow 2)).continuousOn)
      (fun t ht => hmemc 0 (mem_ball_self hεpos) t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
  · refine ContinuousOn.aestronglyMeasurable ?_ (by rw [Set.uIoc_of_le zero_le_one]; exact measurableSet_Ioc)
    rw [Set.uIoc_of_le zero_le_one]
    refine (continuousOn_const.mul (continuous_pow 2).continuousOn).mul ?_
    refine ContinuousOn.mul ?_ (continuous_pow 2).continuousOn
    exact hdc.comp ((continuous_const.mul (continuous_pow 2)).continuousOn)
      (fun t ht => hmemc 0 (mem_ball_self hεpos) t ⟨ht.1.le, ht.2⟩)
  · refine Filter.Eventually.of_forall fun t ht x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hk := hK _ (hmem x hx t ht)
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    rw [Real.norm_eq_abs, abs_mul (2 * t ^ 2), abs_of_nonneg (by positivity : 0 ≤ 2 * t ^ 2), abs_mul, abs_of_nonneg ht2]
    rw [Real.norm_eq_abs] at hk
    have h2 : 0 ≤ 2 * t ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk ht2) h2
  · refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  · refine Filter.Eventually.of_forall fun t ht x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hxm := hmemc x hx t ⟨ht.1.le, ht.2⟩
    have h1 : HasDerivAt (fun y : ℝ => y * t ^ 2) (t ^ 2) x := by
      simpa using (hasDerivAt_id x).mul_const (t ^ 2)
    have h2 := (hHd _ hxm).comp x h1
    have h3 := h2.const_mul (2 * t ^ 2)
    exact h3

theorem cosh_pi_xiStar : Real.cosh (π * xiStar) = √2 := by
  have := Real.cosh_sq (π * xiStar)
  rw [sinh_pi_mul_xiStar] at this
  have hpos := Real.cosh_pos (π * xiStar)
  rw [← Real.sqrt_sq hpos.le, this]; norm_num

theorem langerPsi_zero : langerPsi 0 = √2 := by
  unfold langerPsi
  simp only [zero_mul, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linarith only [this]

/-- `ψ'(0) = -1/(6√2)`. -/
theorem langerPsi_hasDerivAt_zero : HasDerivAt langerPsi (-(1 / (6 * √2))) 0 := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : ∀ u ∈ ball (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ 2 + u * t ^ 2 := by
    intro u hu t ht
    have h1 := mem_ball_zero_iff.1 hu
    rw [Real.norm_eq_abs] at h1
    have hu' := (abs_lt.1 h1).1
    have : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
    nlinarith only [hu', this, sq_nonneg t, h1, abs_nonneg u, abs_lt.1 h1]
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (x₀ := (0 : ℝ))
    (F := fun u t => 2 / √(2 + u * t ^ 2))
    (F' := fun u t => -(t ^ 2 * (2 + u * t ^ 2) ^ (-(3 / 2 : ℝ))))
    (s := ball (0 : ℝ) 1) (bound := fun t => t ^ 2) (ball_mem_nhds (0 : ℝ) one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · have hF'0 : (∫ t in (0 : ℝ)..1, -(t ^ 2 * (2 + 0 * t ^ 2) ^ (-(3 / 2 : ℝ)))) = -(1 / (6 * √2)) := by
      simp only [zero_mul, add_zero]
      have hc : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (2 * √2) := by
        rw [Real.rpow_neg (by norm_num), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
        field_simp
      simp_rw [hc]
      have : ∀ t : ℝ, -(t ^ 2 * (1 / (2 * √2))) = (-(1 / (2 * √2))) * t ^ 2 := fun t => by ring
      simp_rw [this]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      field_simp
      norm_num
    rw [hF'0] at hres
    exact hres.2
  · refine Filter.eventually_of_mem (ball_mem_nhds (0 : ℝ) one_pos) fun u hu => ?_
    refine ContinuousOn.aestronglyMeasurable ?_ (by rw [Set.uIoc_of_le zero_le_one]; exact measurableSet_Ioc)
    rw [Set.uIoc_of_le zero_le_one]
    refine continuousOn_const.div ?_ ?_
    · exact (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (continuous_pow 2)))).continuousOn
    · intro t ht
      have := hpos u hu t ⟨ht.1.le, ht.2⟩
      exact (Real.sqrt_pos.2 (by linarith only [this])).ne'
  · refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.div (Real.continuous_sqrt.comp (by fun_prop)) fun t => ?_
    simp only [zero_mul, add_zero]; positivity
  · have hc : Continuous fun t : ℝ => -(t ^ 2 * (2 + 0 * t ^ 2) ^ (-(3 / 2 : ℝ))) := by
      simp only [zero_mul, add_zero]; fun_prop
    exact hc.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ht u hu => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h1 := hpos u hu t ⟨ht.1.le, ht.2⟩
    have hr : (2 + u * t ^ 2) ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have hr0 : 0 ≤ (2 + u * t ^ 2) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith only [h1]) _
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith only [hr, hr0, sq_nonneg t]
  · refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  · refine Filter.Eventually.of_forall fun t ht u hu => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h1 := hpos u hu t ⟨ht.1.le, ht.2⟩
    have hp : 0 < 2 + u * t ^ 2 := by linarith only [h1]
    have hin : HasDerivAt (fun u : ℝ => 2 + u * t ^ 2) (t ^ 2) u := by
      simpa using ((hasDerivAt_id u).mul_const (t ^ 2)).const_add 2
    have hsqrt := hin.sqrt hp.ne'
    have hdiv := (hasDerivAt_const u (2 : ℝ)).div hsqrt (Real.sqrt_pos.2 hp).ne'
    convert hdiv using 1
    have hs0 : (0 : ℝ) < √(2 + u * t ^ 2) := Real.sqrt_pos.2 hp
    have hrp : (2 + u * t ^ 2) ^ (-(3 / 2 : ℝ)) = 1 / (√(2 + u * t ^ 2) * (2 + u * t ^ 2)) := by
      rw [Real.rpow_neg hp.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      field_simp
    rw [hrp]
    have hss : √(2 + u * t ^ 2) * √(2 + u * t ^ 2) = 2 + u * t ^ 2 := Real.mul_self_sqrt hp.le
    generalize √(2 + u * t ^ 2) = S at hs0 hss ⊢
    rw [← hss]
    field_simp
    ring

theorem langerQ_zero : langerQ 0 = π * √2 := by
  unfold langerQ
  rw [dslope_same, (langerU_hasDerivAt 0).deriv, add_zero, cosh_pi_xiStar]

/-- `Q'(0) = u''(0)/2 = π²/2`. -/
theorem langerQ_hasDerivAt_zero : HasDerivAt langerQ (π ^ 2 / 2) 0 := by
  have hξ := xiStar_pos
  have hopen : IsOpen (ball (0 : ℝ) xiStar) := isOpen_ball
  have h2 : ContDiffOn ℝ 2 langerQ (ball (0 : ℝ) xiStar) := contDiffOn_langerQ 2
  have hmem0 : (0 : ℝ) ∈ ball (0 : ℝ) xiStar := mem_ball_self hξ
  have hdiffQ : ∀ r ∈ ball (0 : ℝ) xiStar, HasDerivAt langerQ (deriv langerQ r) r := fun r hr =>
    ((h2.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hr)).hasDerivAt
  have hE : ∀ r ∈ ball (0 : ℝ) xiStar, deriv langerQ r * r + langerQ r = π * Real.cosh (π * (xiStar + r)) := by
    intro r hr
    have h := (hdiffQ r hr).mul (hasDerivAt_id r)
    have hu : HasDerivAt (fun s => langerQ s * id s) (π * Real.cosh (π * (xiStar + r))) r := by
      have : (fun s => langerQ s * id s) = langerU := funext fun s => langerQ_mul s
      rw [this]; exact langerU_hasDerivAt r
    have := h.unique hu
    simpa using this
  have hcd : ContDiffAt ℝ 2 langerQ 0 := h2.contDiffAt (hopen.mem_nhds hmem0)
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ langerQ) 0 := hcd.fderiv_right (by norm_num)
  have hdd : DifferentiableAt ℝ (deriv langerQ) 0 :=
    (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (1 : ℝ))
  have hQ0 := hdiffQ 0 hmem0
  have hEd : HasDerivAt (fun r => deriv langerQ r * r + langerQ r)
      (deriv (deriv langerQ) 0 * 0 + deriv langerQ 0 * 1 + deriv langerQ 0) 0 := by
    have := (hdd.hasDerivAt.mul (hasDerivAt_id (0 : ℝ))).add hQ0
    exact this
  have hcosh : HasDerivAt (fun r : ℝ => π * Real.cosh (π * (xiStar + r))) (π * (π * Real.sinh (π * (xiStar + 0)))) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => π * (xiStar + r)) π 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add xiStar).const_mul π
    simpa [mul_comm] using h1.cosh.const_mul π
  have heq : (fun r => deriv langerQ r * r + langerQ r) =ᶠ[nhds 0] fun r : ℝ => π * Real.cosh (π * (xiStar + r)) :=
    Filter.eventually_of_mem (hopen.mem_nhds hmem0) hE
  have hu := hEd.unique (hcosh.congr_of_eventuallyEq heq)
  rw [add_zero, sinh_pi_mul_xiStar] at hu
  have : deriv langerQ 0 = π ^ 2 / 2 := by nlinarith only [hu]
  rw [← this]; exact hQ0

/-- `H'(0) = H(0) π / (12 √2)`. -/
theorem langerH_hasDerivAt_zero : HasDerivAt langerH (langerH 0 * (π / (12 * √2))) 0 := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hπ := Real.pi_pos
  have hQ0 : 0 < langerQ 0 := langerQ_pos 0
  have hu : HasDerivAt langerU (π * √2) 0 := by
    simpa [cosh_pi_xiStar] using langerU_hasDerivAt 0
  have hψ : HasDerivAt langerPsi (-(1 / (6 * √2))) (langerU 0) := by
    rw [langerU_zero]; exact langerPsi_hasDerivAt_zero
  have hψu := hψ.comp 0 hu
  have hsqrtQ := langerQ_hasDerivAt_zero.sqrt hQ0.ne'
  have hH := (hsqrtQ.mul hψu).const_mul (4 / (3 * π))
  have heq : langerH = fun r => (4 / (3 * π)) * (√(langerQ r) * langerPsi (langerU r)) := by
    funext r; unfold langerH; ring
  rw [heq]
  refine HasDerivAt.congr_deriv hH ?_
  simp only [Function.comp, langerQ_zero, langerU_zero, langerPsi_zero]
  have hs0 : 0 < √(π * √2) := Real.sqrt_pos.2 (by positivity)
  have hss : √(π * √2) * √(π * √2) = π * √2 := Real.mul_self_sqrt (by positivity)
  generalize √(π * √2) = S at hs0 hss ⊢
  field_simp
  nlinarith only [hss, hsq]

/-- The Langer ratio `G(r) = (J(r)/(2 k_tip))^{2/3}` has `G(0) = 1` and `G'(0) = π/(30√2)`. -/
theorem langerG_hasDerivAt_zero :
    HasDerivAt (fun r => (langerJ r / (2 * kTip)) ^ (2 / 3 : ℝ)) (π / (30 * √2)) 0 := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hk : 0 < kTip := kTip_pos
  have hJ := langerJ_hasDerivAt_zero
  have hH0 : deriv langerH 0 = langerH 0 * (π / (12 * √2)) := langerH_hasDerivAt_zero.deriv
  have hone : langerJ 0 / (2 * kTip) = 1 := by rw [langerJ_zero]; field_simp
  have := ((hJ.div_const (2 * kTip)).rpow_const (p := (2 / 3 : ℝ)) (Or.inl (by rw [hone]; norm_num)))
  refine HasDerivAt.congr_deriv this ?_
  rw [hone, hH0, langerH_zero_eq, Real.one_rpow]
  field_simp
  ring

/-- `τ''(ξ_*) = π/(15√2) = √2 π/30`. -/
theorem langerTau_deriv2_xiStar : HasDerivAt (deriv langerTau) (π / (15 * √2)) xiStar := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hk : 0 < kTip := kTip_pos
  have hξ := xiStar_pos
  set G : ℝ → ℝ := fun r => (langerJ r / (2 * kTip)) ^ (2 / 3 : ℝ) with hGdef
  have hmem0 : (0 : ℝ) ∈ ball (0 : ℝ) xiStar := mem_ball_self hξ
  have hJ2 : ContDiffAt ℝ 2 langerJ 0 := (contDiffOn_langerJ 2).contDiffAt (isOpen_ball.mem_nhds hmem0)
  have hJ0 : langerJ 0 / (2 * kTip) ≠ 0 := by rw [langerJ_zero]; field_simp; norm_num
  have hG2 : ContDiffAt ℝ 2 G 0 := (hJ2.div_const (2 * kTip)).rpow_const_of_ne hJ0
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ G) 0 := hG2.fderiv_right (by norm_num)
  have hdd : DifferentiableAt ℝ (deriv G) 0 :=
    (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (1 : ℝ))
  have hG0 : HasDerivAt G (π / (30 * √2)) 0 := langerG_hasDerivAt_zero
  have hGd : ∀ r ∈ ball (0 : ℝ) xiStar, DifferentiableAt ℝ G r := by
    intro r hr
    have hJd : DifferentiableAt ℝ langerJ r :=
      ((contDiffOn_langerJ 1).differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hr)
    exact (hJd.div_const (2 * kTip)).rpow_const (Or.inl (div_pos (langerJ_pos_ball hr) (by positivity)).ne')
  have heq : deriv langerTau =ᶠ[nhds xiStar] fun x => G (x - xiStar) + (x - xiStar) * deriv G (x - xiStar) := by
    have hnb : ball xiStar xiStar ∈ nhds xiStar := ball_mem_nhds xiStar hξ
    refine Filter.eventually_of_mem hnb fun x hx => ?_
    have hr : x - xiStar ∈ ball (0 : ℝ) xiStar := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]; simpa [Real.dist_eq] using hx
    have hτ : langerTau = fun y => (y - xiStar) * G (y - xiStar) := by
      funext y; unfold langerTau; rfl
    rw [hτ]
    have hd1 : HasDerivAt (fun y : ℝ => y - xiStar) 1 x := (hasDerivAt_id x).sub_const xiStar
    have hd2 : HasDerivAt (fun y : ℝ => G (y - xiStar)) (deriv G (x - xiStar)) x :=
      HasDerivAt.comp_sub_const x xiStar (hGd _ hr).hasDerivAt
    have hp : HasDerivAt (fun y : ℝ => (y - xiStar) * G (y - xiStar))
        (1 * G (x - xiStar) + (x - xiStar) * deriv G (x - xiStar)) x := hd1.mul hd2
    rw [hp.deriv]; ring
  have hA : HasDerivAt (fun x => G (x - xiStar)) (π / (30 * √2)) xiStar := by
    have hG0' : HasDerivAt G (π / (30 * √2)) (xiStar - xiStar) := by rw [sub_self]; exact hG0
    exact HasDerivAt.comp_sub_const xiStar xiStar hG0'
  have hB : HasDerivAt (fun x => (x - xiStar) * deriv G (x - xiStar)) (deriv G 0) xiStar := by
    have h1 : HasDerivAt (fun y : ℝ => y - xiStar) 1 xiStar := (hasDerivAt_id xiStar).sub_const xiStar
    have hdd' : HasDerivAt (deriv G) (deriv (deriv G) 0) (xiStar - xiStar) := by
      rw [sub_self]; exact hdd.hasDerivAt
    have h3 := HasDerivAt.comp_sub_const xiStar xiStar hdd'
    have h4 : HasDerivAt (fun y : ℝ => (y - xiStar) * deriv G (y - xiStar))
        (1 * deriv G (xiStar - xiStar) + (xiStar - xiStar) * deriv (deriv G) 0) xiStar := h1.mul h3
    rw [sub_self, zero_mul, add_zero, one_mul] at h4
    exact h4
  have hsum := hA.add hB
  rw [hG0.deriv] at hsum
  refine (hsum.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartJet.langerJ_hasDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms langerJ_hasDerivAt_zero

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartJet.langerPsi_hasDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms langerPsi_hasDerivAt_zero

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartJet.langerQ_hasDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms langerQ_hasDerivAt_zero

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartJet.langerH_hasDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms langerH_hasDerivAt_zero

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartJet.langerG_hasDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms langerG_hasDerivAt_zero

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartJet.langerTau_deriv2_xiStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms langerTau_deriv2_xiStar

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPChartJet
