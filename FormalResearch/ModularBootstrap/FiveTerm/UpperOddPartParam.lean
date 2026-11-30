module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEvenPartParam

/-!
# The odd part of a holomorphic function as a parametric Cauchy integral (`B_1` of `E4`)

For `H` holomorphic on `ball 0 R`, `0 < ρ < R`, `‖q‖ < ρ²`: `oddPart H q = ∫_0^1 H(w_t) w_t/(w_t² - q) dt`, `w_t = ρ e^{2πit}`
(`cauchyOdd_eq`; the odd part is `O` in `H s = E(s²) + s O(s²)`).  The kernel `w/(w² - q)` is `C¹` jointly in the parameters, so the odd part of
a family `H(·, u)` is `C¹` jointly in `(q, u)` (`contDiffAt_cauchyOddP`), like `contDiffAt_cauchyEvenP`.  This is the `a`-regularity of
`B_1(a) = B_odd(-â; a)`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.EvenPartParam
open FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.CtChart

/-- The Cauchy-type integral `∫_0^1 H(w_t) w_t/(w_t² - q) dt`. -/
noncomputable def cauchyOdd (ρ : ℝ) (H : ℂ → ℂ) (q : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, H (cpt ρ (t : ℂ)) * ((cpt ρ (t : ℂ)) / ((cpt ρ (t : ℂ)) ^ 2 - q))

/-- **Joint smoothness of the parametric odd part.**  Class: proved. -/
theorem contDiffAt_cauchyOddP {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {H : ℂ × P → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) {q₀ : ℂ} (hq₀ : ‖q₀‖ < ρ ^ 2) {u₀ : P}
    (hH : ∀ t : ℝ, ContDiffAt ℂ 1 H (cpt ρ (t : ℂ), u₀)) :
    ContDiffAt ℂ 1 (fun v : ℂ × P => ∫ t in (0 : ℝ)..1,
      H (cpt ρ (t : ℂ), v.2) * ((cpt ρ (t : ℂ)) / ((cpt ρ (t : ℂ)) ^ 2 - v.1))) (q₀, u₀) := by
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℂ (((1 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun p : (ℂ × P) × ℂ => H (cpt ρ p.2, p.1.2) * ((cpt ρ p.2) / ((cpt ρ p.2) ^ 2 - p.1.1)))
      ((q₀, u₀), (t : ℂ)) := by
    intro t _
    have hcpt : ContDiffAt ℂ 1 (fun p : (ℂ × P) × ℂ => cpt ρ p.2) ((q₀, u₀), (t : ℂ)) :=
      ((contDiff_cpt ρ).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp _ contDiff_snd.contDiffAt
    have hm : ContDiffAt ℂ 1 (fun p : (ℂ × P) × ℂ => (cpt ρ p.2, p.1.2)) ((q₀, u₀), (t : ℂ)) :=
      hcpt.prodMk (contDiff_snd.comp contDiff_fst).contDiffAt
    have h1 : ContDiffAt ℂ 1 (fun p : (ℂ × P) × ℂ => H (cpt ρ p.2, p.1.2)) ((q₀, u₀), (t : ℂ)) :=
      ContDiffAt.comp (g := H) (f := fun p : (ℂ × P) × ℂ => (cpt ρ p.2, p.1.2)) ((q₀, u₀), (t : ℂ)) (hH t) hm
    have hne : (cpt ρ (t : ℂ)) ^ 2 - q₀ ≠ 0 := by
      intro h
      have h1 : (cpt ρ (t : ℂ)) ^ 2 = q₀ := sub_eq_zero.mp h
      have h2 : ‖(cpt ρ (t : ℂ)) ^ 2‖ = ρ ^ 2 := by rw [norm_pow, norm_cpt ρ hρ.le]
      rw [h1] at h2
      linarith
    have h2 : ContDiffAt ℂ 1 (fun p : (ℂ × P) × ℂ => (cpt ρ p.2) ^ 2) ((q₀, u₀), (t : ℂ)) := hcpt.pow 2
    have h3 : ContDiffAt ℂ 1 (fun p : (ℂ × P) × ℂ => (cpt ρ p.2) ^ 2 - p.1.1) ((q₀, u₀), (t : ℂ)) :=
      h2.sub (contDiff_fst.comp contDiff_fst).contDiffAt
    exact h1.mul (hcpt.div h3 hne)
  have := contDiffAt_segInt_nat (E := ℂ × P) (u0 := (q₀, u₀))
    (F := fun v τ => H (cpt ρ τ, v.2) * ((cpt ρ τ) / ((cpt ρ τ) ^ 2 - v.1))) 1 hn
  simpa using this

/-- For `q ≠ 0`: the odd part as a Cauchy integral.  Class: proved. -/
theorem cauchyOdd_eq_of_ne {H : ℂ → ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ < R) (hH : DifferentiableOn ℂ H (ball 0 R))
    {q : ℂ} (hq : ‖q‖ < ρ ^ 2) (hq0 : q ≠ 0) : cauchyOdd ρ H q = oddPart H q := by
  have hqb : q ∈ ball (0 : ℂ) (ρ ^ 2) := mem_ball_zero_iff.mpr hq
  set s : ℂ := q ^ (2⁻¹ : ℂ) with hsdef
  have hsb : s ∈ ball (0 : ℂ) ρ := norm_cpow_inv_two_lt hρ.le hqb
  have hs2 : s ^ 2 = q := sq_cpow_inv_two q
  have hsn : ‖s‖ < ρ := mem_ball_zero_iff.mp hsb
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs2; exact hq0 (by rw [← hs2]; ring)
  have hcont : ContinuousOn H (closedBall 0 ρ) := hH.continuousOn.mono (closedBall_subset_ball hR)
  have hd : ∀ x ∈ ball (0 : ℂ) ρ \ (∅ : Set ℂ), DifferentiableAt ℂ H x := fun x hx =>
    hH.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hx.1))
  have C1 := circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (c := 0) (R := ρ) (w := s)
    countable_empty hsb hcont hd
  have hsb' : -s ∈ ball (0 : ℂ) ρ := by simpa using hsb
  have C2 := circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (c := 0) (R := ρ) (w := -s)
    countable_empty hsb' hcont hd
  have hI1 := circleIntegrable_inv_smul hρ hsn hcont
  have hI2 := circleIntegrable_inv_smul hρ (w := -s) (by simpa using hsn) hcont
  set g : ℂ → ℂ := fun z => H z * (1 / (z ^ 2 - q)) with hg
  have hpf : EqOn g (fun z => (1 / (2 * s) : ℂ) • ((z - s)⁻¹ • H z - (z - -s)⁻¹ • H z)) (sphere (0 : ℂ) ρ) := by
    intro z hz
    have hz' : ‖z‖ = ρ := by simpa using hz
    have h1 : z - s ≠ 0 := by
      intro h; have : z = s := sub_eq_zero.mp h; rw [this] at hz'; linarith
    have h2 : z - -s ≠ 0 := by
      intro h; have : z = -s := sub_eq_zero.mp h; rw [this, norm_neg] at hz'; linarith
    have h3 : z ^ 2 - q ≠ 0 := by
      rw [← hs2, sq_sub_sq]
      exact mul_ne_zero (by rwa [sub_neg_eq_add] at h2) h1
    simp only [hg, smul_eq_mul]
    have h2' : z + s ≠ 0 := by rwa [sub_neg_eq_add] at h2
    rw [← hs2] at h3 ⊢
    field_simp
    ring
  have hint1 : (∮ z in C(0, ρ), g z) = (2 * π * I : ℂ) * ((H s - H (-s)) / (2 * s)) := by
    rw [circleIntegral.integral_congr hρ.le hpf, circleIntegral.integral_smul,
      circleIntegral.integral_sub hI1 hI2, C1, C2]
    simp only [smul_eq_mul]
    field_simp
  have hg_circ : (∮ z in C(0, ρ), g z) = (2 * π * I : ℂ) * cauchyOdd ρ H q := by
    unfold circleIntegral cauchyOdd
    have e1 : ∀ θ : ℝ, deriv (circleMap 0 ρ) θ • g (circleMap 0 ρ θ) =
        I * (H (circleMap 0 ρ θ) * ((circleMap 0 ρ θ) / ((circleMap 0 ρ θ) ^ 2 - q))) := by
      intro θ
      rw [deriv_circleMap]
      simp only [hg, smul_eq_mul]; ring
    rw [intervalIntegral.integral_congr (fun θ _ => e1 θ), intervalIntegral.integral_const_mul]
    have e3 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun θ : ℝ => H (circleMap 0 ρ θ) * ((circleMap 0 ρ θ) / ((circleMap 0 ρ θ) ^ 2 - q)))
      (by positivity : (2 * π : ℝ) ≠ 0)
    simp only [mul_zero, mul_one] at e3
    have e4 : ∫ t in (0 : ℝ)..1, H (cpt ρ (t : ℂ)) * ((cpt ρ (t : ℂ)) / ((cpt ρ (t : ℂ)) ^ 2 - q)) =
        ∫ t in (0 : ℝ)..1, H (circleMap 0 ρ (2 * π * t)) *
          ((circleMap 0 ρ (2 * π * t)) / ((circleMap 0 ρ (2 * π * t)) ^ 2 - q)) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [cpt_real]
    rw [e4, e3, real_smul]
    have : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    push_cast at this ⊢
    field_simp
  have hfin : cauchyOdd ρ H q = (H s - H (-s)) / (2 * s) := by
    have h := hint1.symm.trans hg_circ
    have hne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    exact (mul_left_cancel₀ hne h).symm
  rw [hfin]
  unfold oddPart
  rw [oddKernel_of_ne H hs0]

/-- **The odd part as a Cauchy integral** (all `‖q‖ < ρ²`, including `q = 0`, by continuity of both sides).  Class: proved. -/
theorem cauchyOdd_eq {H : ℂ → ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ < R) (hH : DifferentiableOn ℂ H (ball 0 R))
    {q : ℂ} (hq : ‖q‖ < ρ ^ 2) : cauchyOdd ρ H q = oddPart H q := by
  by_cases hq0 : q = 0
  · subst hq0
    have hR0 : 0 < R := hρ.trans hR
    -- `q ↦ cauchyOdd ρ H q` is continuous at `0`
    have hH1 : ∀ t : ℝ, ContDiffAt ℂ 1 (fun p : ℂ × ℂ => H p.1) (cpt ρ (t : ℂ), (0 : ℂ)) := by
      intro t
      have hmem : cpt ρ (t : ℂ) ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, norm_cpt ρ hρ.le]; exact hR
      have han : AnalyticAt ℂ H (cpt ρ (t : ℂ)) := (hH.analyticOnNhd isOpen_ball) _ hmem
      exact han.contDiffAt.comp (cpt ρ (t : ℂ), (0 : ℂ)) contDiff_fst.contDiffAt
    have hfd := contDiffAt_cauchyOddP (H := fun p : ℂ × ℂ => H p.1) (ρ := ρ) hρ
      (q₀ := 0) (by rw [norm_zero]; positivity) (u₀ := (0 : ℂ)) hH1
    have hfc : ContinuousAt (cauchyOdd ρ H) 0 := by
      have h1 : ContinuousAt (fun v : ℂ × ℂ => ∫ t in (0 : ℝ)..1,
          H (cpt ρ (t : ℂ)) * ((cpt ρ (t : ℂ)) / ((cpt ρ (t : ℂ)) ^ 2 - v.1))) (0, 0) := hfd.continuousAt
      have h2 : ContinuousAt (fun q : ℂ => (q, (0 : ℂ))) 0 := continuousAt_id.prodMk continuousAt_const
      exact ContinuousAt.comp (f := fun q : ℂ => (q, (0 : ℂ))) h1 h2
    have hgc : ContinuousAt (oddPart H) 0 := continuousAt_oddPart_zero hR0 hH
    have hev : ∀ᶠ q : ℂ in 𝓝[≠] (0 : ℂ), cauchyOdd ρ H q = oddPart H q := by
      have : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ), ‖q‖ < ρ ^ 2 := by
        have := Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < ρ ^ 2)
        filter_upwards [this] with q hq using by simpa using hq
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with q hq hq0
      exact cauchyOdd_eq_of_ne hρ hR hH hq hq0
    have t1 : Tendsto (cauchyOdd ρ H) (𝓝[≠] (0 : ℂ)) (𝓝 (cauchyOdd ρ H 0)) :=
      hfc.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (cauchyOdd ρ H) (𝓝[≠] (0 : ℂ)) (𝓝 (oddPart H 0)) :=
      (hgc.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun q hq => hq.symm)
    exact tendsto_nhds_unique t1 t2
  · exact cauchyOdd_eq_of_ne hρ hR hH hq hq0

/-- info: 'FormalResearch.EvenPartParam.cauchyOdd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyOdd_eq

/-- info: 'FormalResearch.EvenPartParam.contDiffAt_cauchyOddP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiffAt_cauchyOddP

end FormalResearch.EvenPartParam
