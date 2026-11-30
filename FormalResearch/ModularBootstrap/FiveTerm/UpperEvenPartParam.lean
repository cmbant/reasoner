module

public import FormalResearch.Complex.EvenOddSplit
public import FormalResearch.SignUncertainty.CtChartIntegral
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# The even part of a holomorphic function as a parametric Cauchy integral

For `H` holomorphic on `ball 0 R` and `0 < ρ < R`, `‖q‖ < ρ²`:
`evenPart H q = ∫_0^1 H(w_t) w_t²/(w_t² - q) dt`, `w_t = ρ e^{2πit}` (`cauchyEven_eq`).
The right side is a segment integral of a function that is `C¹` jointly in the parameters, so the even part of a family
`H(·, u)` is `C¹` jointly in `(q, u)` (`contDiffAt_cauchyEven`), which `evenPart` itself (defined through principal roots)
does not give directly.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real ContDiff

namespace FormalResearch.EvenPartParam
open FormalResearch.EvenOddSplit FormalResearch.SignUncertainty.CtChart

/-- The circle point `w_t = ρ e^{2πit}`. -/
noncomputable def cpt (ρ : ℝ) (t : ℂ) : ℂ := (ρ : ℂ) * Complex.exp (2 * (π : ℂ) * Complex.I * t)

/-- The Cauchy-type integral `∫_0^1 H(w_t) w_t²/(w_t² - q) dt`. -/
noncomputable def cauchyEven (ρ : ℝ) (H : ℂ → ℂ) (q : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, H (cpt ρ (t : ℂ)) * ((cpt ρ (t : ℂ)) ^ 2 / ((cpt ρ (t : ℂ)) ^ 2 - q))

lemma cpt_real (ρ t : ℝ) : cpt ρ (t : ℂ) = circleMap 0 ρ (2 * π * t) := by
  simp only [cpt, circleMap, zero_add]
  congr 2
  push_cast; ring

lemma norm_cpt (ρ : ℝ) (hρ : 0 ≤ ρ) (t : ℝ) : ‖cpt ρ (t : ℂ)‖ = ρ := by
  rw [cpt_real, norm_circleMap_zero, abs_of_nonneg hρ]

lemma circleIntegrable_inv_smul {H : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) {w : ℂ} (hw : ‖w‖ < ρ)
    (hcont : ContinuousOn H (closedBall 0 ρ)) : CircleIntegrable (fun z => (z - w)⁻¹ • H z) 0 ρ := by
  refine ContinuousOn.circleIntegrable hρ.le (ContinuousOn.smul (ContinuousOn.inv₀
    (continuousOn_id.sub continuousOn_const) ?_) (hcont.mono sphere_subset_closedBall))
  intro z hz h
  have hz' : ‖z‖ = ρ := by simpa using hz
  have : z = w := sub_eq_zero.mp h
  rw [this] at hz'
  linarith

/-- **The even part as a Cauchy integral.**  Class: proved. -/
theorem cauchyEven_eq {H : ℂ → ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ < R) (hH : DifferentiableOn ℂ H (ball 0 R))
    {q : ℂ} (hq : ‖q‖ < ρ ^ 2) : cauchyEven ρ H q = evenPart H q := by
  have hqb : q ∈ ball (0 : ℂ) (ρ ^ 2) := mem_ball_zero_iff.mpr hq
  set s : ℂ := q ^ (2⁻¹ : ℂ) with hsdef
  have hsb : s ∈ ball (0 : ℂ) ρ := norm_cpow_inv_two_lt hρ.le hqb
  have hs2 : s ^ 2 = q := sq_cpow_inv_two q
  have hsn : ‖s‖ < ρ := mem_ball_zero_iff.mp hsb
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
  -- partial fractions on the circle
  set g : ℂ → ℂ := fun z => H z * (z / (z ^ 2 - q)) with hg
  have hpf : EqOn g (fun z => (1 / 2 : ℂ) • ((z - s)⁻¹ • H z + (z - -s)⁻¹ • H z)) (sphere (0 : ℂ) ρ) := by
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
    field_simp
    rw [← hs2]; ring
  have hint1 : (∮ z in C(0, ρ), g z) = (2 * π * I : ℂ) * ((H s + H (-s)) / 2) := by
    rw [circleIntegral.integral_congr hρ.le hpf, circleIntegral.integral_smul, circleIntegral.integral_add hI1 hI2,
      C1, C2]
    simp only [smul_eq_mul]; ring
  have hg_circ : (∮ z in C(0, ρ), g z) = (2 * π * I : ℂ) * cauchyEven ρ H q := by
    unfold circleIntegral cauchyEven
    have e1 : ∀ θ : ℝ, deriv (circleMap 0 ρ) θ • g (circleMap 0 ρ θ) =
        I * (H (circleMap 0 ρ θ) * ((circleMap 0 ρ θ) ^ 2 / ((circleMap 0 ρ θ) ^ 2 - q))) := by
      intro θ
      rw [deriv_circleMap]
      simp only [hg, smul_eq_mul]; ring
    have e2 : ∀ θ : ℝ, deriv (circleMap 0 ρ) θ • g (circleMap 0 ρ θ) = deriv (circleMap 0 ρ) θ • g (circleMap 0 ρ θ) := fun _ => rfl
    rw [intervalIntegral.integral_congr (fun θ _ => e1 θ), intervalIntegral.integral_const_mul]
    have e3 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun θ : ℝ => H (circleMap 0 ρ θ) * ((circleMap 0 ρ θ) ^ 2 / ((circleMap 0 ρ θ) ^ 2 - q)))
      (by positivity : (2 * π : ℝ) ≠ 0)
    simp only [mul_zero, mul_one] at e3
    have e4 : ∫ t in (0 : ℝ)..1, H (cpt ρ (t : ℂ)) * ((cpt ρ (t : ℂ)) ^ 2 / ((cpt ρ (t : ℂ)) ^ 2 - q)) =
        ∫ t in (0 : ℝ)..1, H (circleMap 0 ρ (2 * π * t)) *
          ((circleMap 0 ρ (2 * π * t)) ^ 2 / ((circleMap 0 ρ (2 * π * t)) ^ 2 - q)) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [cpt_real]
    rw [e4, e3, real_smul]
    have : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    push_cast at this ⊢
    field_simp
  have hfin : cauchyEven ρ H q = (H s + H (-s)) / 2 := by
    have h := hint1.symm.trans hg_circ
    have hne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    exact (mul_left_cancel₀ hne h).symm
  rw [hfin]
  rfl

/-- info: 'FormalResearch.EvenPartParam.cauchyEven_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cauchyEven_eq

lemma contDiff_cpt (ρ : ℝ) : ContDiff ℂ ∞ (cpt ρ) := by
  unfold cpt
  exact contDiff_const.mul ((contDiff_const.mul contDiff_id).cexp)

/-- **Joint smoothness of the parametric even part.**  If `H` is `C¹` at `(w, u₀)` for every `w` on the circle `|w| = ρ`,
then `(q, u) ↦ ∫_0^1 H(w_t, u) w_t²/(w_t² - q) dt` is `C¹` at `(q₀, u₀)` for `‖q₀‖ < ρ²`.  Class: proved. -/
theorem contDiffAt_cauchyEvenP {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {H : ℂ × P → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) {q₀ : ℂ} (hq₀ : ‖q₀‖ < ρ ^ 2) {u₀ : P}
    (hH : ∀ t : ℝ, ContDiffAt ℂ 1 H (cpt ρ (t : ℂ), u₀)) :
    ContDiffAt ℂ 1 (fun v : ℂ × P => ∫ t in (0 : ℝ)..1,
      H (cpt ρ (t : ℂ), v.2) * ((cpt ρ (t : ℂ)) ^ 2 / ((cpt ρ (t : ℂ)) ^ 2 - v.1))) (q₀, u₀) := by
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℂ (((1 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun p : (ℂ × P) × ℂ => H (cpt ρ p.2, p.1.2) * ((cpt ρ p.2) ^ 2 / ((cpt ρ p.2) ^ 2 - p.1.1)))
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
    exact h1.mul (h2.div h3 hne)
  have := contDiffAt_segInt_nat (E := ℂ × P) (u0 := (q₀, u₀))
    (F := fun v τ => H (cpt ρ τ, v.2) * ((cpt ρ τ) ^ 2 / ((cpt ρ τ) ^ 2 - v.1))) 1 hn
  simpa using this

/-- info: 'FormalResearch.EvenPartParam.contDiffAt_cauchyEvenP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiffAt_cauchyEvenP

end FormalResearch.EvenPartParam
