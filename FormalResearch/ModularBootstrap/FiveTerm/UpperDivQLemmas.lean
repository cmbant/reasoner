module

public import FormalResearch.SignUncertainty.FineOrderSignedDiv

/-!
# Elementary calculus of the circle divided difference `divQ` (`cts:regI-vdC`, C11 (2); support for `E4`)

`divQ h R c q = (2πi)⁻¹ ∮_{|ζ| = R} h(ζ) / ((ζ - q)(ζ - c)) dζ` is the holomorphic divided difference `[c, q] h`
(`FineOrderSignedDiv`).  Here: linearity in `h` (`divQ_sub`), symmetry in the nodes (`divQ_comm`), the Lipschitz bound in a node
(`norm_divQ_sub_le`) and the confluent value `divQ h R c c = h'(c)` (`divQ_self`).  Class: proved.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.SignUncertainty.FineOrderSigned

/-- The integrand of `divQ` is continuous on the circle when both nodes are inside. -/
lemma continuousOn_divQ_integrand {h : ℂ → ℂ} {R : ℝ} (hh : ContinuousOn h (sphere (0 : ℂ) R)) {c q : ℂ}
    (hc : ‖c‖ < R) (hq : ‖q‖ < R) :
    ContinuousOn (fun ζ => h ζ / ((ζ - q) * (ζ - c))) (sphere (0 : ℂ) R) := by
  refine hh.div ((continuousOn_id.sub continuousOn_const).mul (continuousOn_id.sub continuousOn_const)) fun ζ hζ => ?_
  have hζR : ‖ζ‖ = R := mem_sphere_zero_iff_norm.1 hζ
  have h1 : ζ - q ≠ 0 := by
    intro h0; have : ‖ζ‖ = ‖q‖ := by rw [sub_eq_zero.1 h0]
    linarith
  have h2 : ζ - c ≠ 0 := by
    intro h0; have : ‖ζ‖ = ‖c‖ := by rw [sub_eq_zero.1 h0]
    linarith
  exact mul_ne_zero h1 h2

/-- `divQ` is symmetric in its nodes. -/
lemma divQ_comm (h : ℂ → ℂ) (R : ℝ) (c q : ℂ) : divQ h R c q = divQ h R q c := by
  unfold divQ
  simp only [mul_comm (_ - q) (_ - c)]

/-- Linearity of `divQ` in `h` (difference). -/
lemma divQ_sub {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hf : ContinuousOn f (sphere (0 : ℂ) R))
    (hg : ContinuousOn g (sphere (0 : ℂ) R)) {c q : ℂ} (hc : ‖c‖ < R) (hq : ‖q‖ < R) :
    divQ (fun z => f z - g z) R c q = divQ f R c q - divQ g R c q := by
  unfold divQ
  rw [← smul_sub, ← circleIntegral.integral_sub
    ((continuousOn_divQ_integrand hf hc hq).circleIntegrable hR.le)
    ((continuousOn_divQ_integrand hg hc hq).circleIntegrable hR.le)]
  simp only [sub_div]

/-- Lipschitz bound of `divQ` in the first node: for `‖c‖, ‖c'‖, ‖q‖ ≤ r < R` and `‖h‖ ≤ M` on `‖ζ‖ = R`,
`‖[c, q] h - [c', q] h‖ ≤ ‖c - c'‖ R M / (R - r)³`. -/
theorem norm_divQ_sub_le {h : ℂ → ℂ} {R r M : ℝ} (hR : 0 < R) (hrR : r < R) (hh : ContinuousOn h (sphere (0 : ℂ) R))
    (hM : ∀ ζ ∈ sphere (0 : ℂ) R, ‖h ζ‖ ≤ M) {c c' q : ℂ} (hc : ‖c‖ ≤ r) (hc' : ‖c'‖ ≤ r) (hq : ‖q‖ ≤ r) :
    ‖divQ h R c q - divQ h R c' q‖ ≤ ‖c - c'‖ * (R * M / (R - r) ^ 3) := by
  have hpos : 0 < R - r := sub_pos.2 hrR
  have hM0 : 0 ≤ M := (norm_nonneg (h (R : ℂ))).trans (hM R (by simp [abs_of_pos hR]))
  have hcR : ‖c‖ < R := hc.trans_lt hrR
  have hc'R : ‖c'‖ < R := hc'.trans_lt hrR
  have hqR : ‖q‖ < R := hq.trans_lt hrR
  have hne : ∀ w : ℂ, ‖w‖ ≤ r → ∀ ζ : ℂ, ‖ζ‖ = R → ζ - w ≠ 0 := by
    intro w hw ζ hζR h0
    have : ‖ζ‖ = ‖w‖ := by rw [sub_eq_zero.1 h0]
    linarith
  have aux : ∀ ζ ∈ sphere (0 : ℂ) R, ‖h ζ / ((ζ - q) * (ζ - c) * (ζ - c'))‖ ≤ M / (R - r) ^ 3 := by
    intro ζ hζ
    have hζR : ‖ζ‖ = R := mem_sphere_zero_iff_norm.1 hζ
    have hq_d : R - r ≤ ‖ζ - q‖ := by linarith only [norm_sub_norm_le ζ q, hζR, hq]
    have hc_d : R - r ≤ ‖ζ - c‖ := by linarith only [norm_sub_norm_le ζ c, hζR, hc]
    have hc'_d : R - r ≤ ‖ζ - c'‖ := by linarith only [norm_sub_norm_le ζ c', hζR, hc']
    rw [norm_div, norm_mul, norm_mul]
    refine div_le_div₀ hM0 (hM ζ hζ) (pow_pos hpos 3) ?_
    have e : (R - r) ^ 3 = (R - r) * (R - r) * (R - r) := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul hq_d hc_d hpos.le (hpos.le.trans hq_d)) hc'_d hpos.le
      (mul_nonneg (hpos.le.trans hq_d) (hpos.le.trans hc_d))
  have hid : divQ h R c q - divQ h R c' q =
      (c - c') * ((2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, R), h ζ / ((ζ - q) * (ζ - c) * (ζ - c'))) := by
    unfold divQ
    rw [← smul_sub, ← circleIntegral.integral_sub
      ((continuousOn_divQ_integrand hh hcR hqR).circleIntegrable hR.le)
      ((continuousOn_divQ_integrand hh hc'R hqR).circleIntegrable hR.le), mul_smul_comm,
      ← circleIntegral.integral_const_mul]
    have hcongr : ∮ ζ in C(0, R), (h ζ / ((ζ - q) * (ζ - c)) - h ζ / ((ζ - q) * (ζ - c'))) =
        ∮ ζ in C(0, R), (c - c') * (h ζ / ((ζ - q) * (ζ - c) * (ζ - c'))) := by
      refine circleIntegral.integral_congr hR.le fun ζ hζ => ?_
      have hζR : ‖ζ‖ = R := mem_sphere_zero_iff_norm.1 hζ
      have h1 := hne q hq ζ hζR
      have h2 := hne c hc ζ hζR
      have h3 := hne c' hc' ζ hζR
      field_simp
      ring
    rw [hcongr]
  rw [hid, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have key : ‖(2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, R), h ζ / ((ζ - q) * (ζ - c) * (ζ - c'))‖ ≤ R * (M / (R - r) ^ 3) :=
    circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le (C := M / (R - r) ^ 3) aux
  calc _ ≤ R * (M / (R - r) ^ 3) := key
    _ = R * M / (R - r) ^ 3 := by ring

/-- The confluent divided difference is the derivative: `[c, c] h = h'(c)`. -/
theorem divQ_self {h : ℂ → ℂ} {R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ) (hh : DifferentiableOn ℂ h (ball 0 ρ)) {c : ℂ}
    (hc : ‖c‖ < R) : divQ h R c c = deriv h c := by
  rw [cauchy_deriv_formula hR hRρ hh hc]
  unfold divQ
  have hcongr : ∮ ζ in C(0, R), h ζ / ((ζ - c) * (ζ - c)) = ∮ ζ in C(0, R), (ζ - c) ^ (-2 : ℤ) • h ζ := by
    refine circleIntegral.integral_congr hR.le fun ζ _ => ?_
    simp only [smul_eq_mul, zpow_neg, zpow_two, div_eq_inv_mul, mul_inv]
  rw [hcongr]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.norm_divQ_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_divQ_sub_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.divQ_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms divQ_self

end FormalResearch.ModularBootstrap.FiveTerm
