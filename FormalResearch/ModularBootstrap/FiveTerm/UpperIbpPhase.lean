module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerKedgeTailIBP
public import FormalResearch.ModularBootstrap.FiveTerm.LowerKedgeBase

/-!
# C11 tail beyond `±u₁`: the dual phase on the real ray

C11 (2), `cts:regI-vdC`, hypothesis (ii) of the tail double integration by parts: for the real dual phase
`φ(u; x') = phiDual u x' = (4π/3) ∫_0^u (F - x')` (`F = edgeF`; its complexification `virPhiDualC` agrees on `ℝ`,
`virPhiDualC_ofReal`) one has, for `|u| ≥ u₁` with `x' < F(u₁)`,

* `φ'(u) = (4π/3)(F(u) - x') ≥ c (1 + |u|)` with `c = (4π/3) min(1/2, (F(u₁) - x')/(3 + 2|x'|))`;
* `|φ''| ≤ 4π/3` and `|φ'''| ≤ (4π/3) 8π e^{-2π|u|}`;
* `Im φ = 0` on `ℝ` (so `|e^{icφ}| = 1`) and `φ` is odd.

**Proved.**  The real ray is all that the tail estimate needs (the arcs are integrated by parts in the `s`-chart where the
phase is exactly cubic, `UpperIbpCubic`), so no half-strip phase bound is required.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.ModularBootstrap.Upper.Saddle

noncomputable section

lemma upperIbp_edgeF'_neg (v : ℝ) : edgeF' (-v) = -edgeF' v := by
  unfold edgeF'
  simp only [mul_neg, Real.sinh_neg, Real.cosh_neg, neg_div]

lemma upperIbp_edgeF''_neg (v : ℝ) : edgeF'' (-v) = edgeF'' v := by
  unfold edgeF''
  simp only [mul_neg, Real.cosh_neg]

lemma upperIbp_neg_one_lt_edgeF' (v : ℝ) : -1 < edgeF' v := by
  have h := edgeF'_lt_one (-v)
  rw [upperIbp_edgeF'_neg] at h
  linarith

lemma upperIbp_edgeF_abs (u : ℝ) : edgeF |u| = edgeF u := by
  rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, edgeF_neg]

/-- **Phase lower bound on the real ray.**  Class: proved.  If `u₁ > 0` and `x' < F(u₁)`, then for all real `u` with
`|u| ≥ u₁`, `φ'(u) = (4π/3)(F(u) - x') ≥ c (1 + |u|)`, `c = (4π/3) min(1/2, (F(u₁) - x')/(3 + 2|x'|)) > 0`. -/
theorem upperPhase_deriv_ge {u₁ x' : ℝ} (hu₁ : 0 < u₁) (hx : x' < edgeF u₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, u₁ ≤ |u| →
      c * (1 + |u|) ≤ (4 * π / 3) * (edgeF u - x') := by
  have hpi := Real.pi_pos
  set D : ℝ := edgeF u₁ - x' with hD
  have hDpos : 0 < D := by rw [hD]; linarith
  set U₀ : ℝ := 2 * |x'| + 2 with hU₀
  have hU₀pos : 0 < 1 + U₀ := by positivity
  set θ : ℝ := min (1 / 2) (D / (1 + U₀)) with hθ
  have hθpos : 0 < θ := lt_min (by norm_num) (div_pos hDpos hU₀pos)
  refine ⟨(4 * π / 3) * θ, by positivity, fun u hu => ?_⟩
  have hF : edgeF u = edgeF |u| := (upperIbp_edgeF_abs u).symm
  have hmono : edgeF u₁ ≤ edgeF |u| := by
    rcases hu.eq_or_lt with h | h
    · rw [← h]
    · exact (edgeF_strictMonoOn (Set.mem_Ici.mpr hu₁.le) (Set.mem_Ici.mpr (hu₁.le.trans hu)) h).le
  have hgt : |u| < edgeF |u| := v_lt_edgeF _
  have key : θ * (1 + |u|) ≤ edgeF u - x' := by
    rw [hF]
    by_cases hcase : |u| ≤ U₀
    · have h1 : θ * (1 + U₀) ≤ D := by
        have := min_le_right (1 / 2 : ℝ) (D / (1 + U₀))
        rw [← hθ] at this
        calc θ * (1 + U₀) ≤ D / (1 + U₀) * (1 + U₀) :=
              mul_le_mul_of_nonneg_right this hU₀pos.le
          _ = D := div_mul_cancel₀ _ hU₀pos.ne'
      have h2 : θ * (1 + |u|) ≤ θ * (1 + U₀) :=
        mul_le_mul_of_nonneg_left (by linarith) hθpos.le
      rw [hD] at h1
      linarith
    · replace hcase := not_le.mp hcase
      have hθ2 : θ ≤ 1 / 2 := min_le_left _ _
      have hab := le_abs_self x'
      have h3 : (1 + |u|) / 2 ≤ |u| - x' := by
        rw [hU₀] at hcase
        linarith
      have h4 : θ * (1 + |u|) ≤ (1 / 2) * (1 + |u|) :=
        mul_le_mul_of_nonneg_right hθ2 (by positivity)
      linarith
  calc (4 * π / 3 * θ) * (1 + |u|) = (4 * π / 3) * (θ * (1 + |u|)) := by ring
    _ ≤ (4 * π / 3) * (edgeF u - x') := mul_le_mul_of_nonneg_left key (by positivity)

/-- **Second and third phase derivatives on `ℝ`.**  Class: proved.  `φ'' = (4π/3) F'`, `φ''' = (4π/3) F''`:
`|φ''| ≤ 4π/3` and `|φ'''(u)| ≤ (4π/3) · 8π e^{-2π|u|}`. -/
theorem upperPhase_deriv_bounds (u : ℝ) :
    |(4 * π / 3) * edgeF' u| ≤ 4 * π / 3 ∧
      |(4 * π / 3) * edgeF'' u| ≤ (4 * π / 3) * (8 * π * Real.exp (-(2 * π * |u|))) := by
  have hpi := Real.pi_pos
  constructor
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * π / 3)]
    have : |edgeF' u| ≤ 1 := abs_le.mpr ⟨(upperIbp_neg_one_lt_edgeF' u).le, (edgeF'_lt_one u).le⟩
    nlinarith only [this, hpi]
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * π / 3)]
    have h := (edgeF''_bound (abs_nonneg u)).2
    have h2 : edgeF'' |u| = edgeF'' u := by
      rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, upperIbp_edgeF''_neg]
    rw [h2] at h
    have h3 : |edgeF'' u| = edgeF'' u := abs_of_pos (edgeF''_pos u)
    rw [h3]
    exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The dual phase is odd. -/
theorem phiDual_neg (v x' : ℝ) : phiDual (-v) x' = -phiDual v x' := by
  unfold phiDual
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := v)
    (fun u : ℝ => edgeF u - x')
  have e : ∀ x : ℝ, edgeF (-x) - x' = edgeF x - x' := fun x => by rw [edgeF_neg]
  simp only [e] at h
  rw [neg_zero] at h
  rw [h, intervalIntegral.integral_symm (-v) 0]
  ring

/-- The complexified dual phase is real on `ℝ`: `Im virPhiDualC (u) x' = 0`, so `|e^{icφ}| = 1` on the ray. -/
theorem im_virPhiDualC_ofReal (u x' : ℝ) : (virPhiDualC (u : ℂ) (x' : ℂ)).im = 0 := by
  rw [virPhiDualC_ofReal]; exact Complex.ofReal_im _

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperPhase_deriv_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperPhase_deriv_ge

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.upperPhase_deriv_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperPhase_deriv_bounds

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.phiDual_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phiDual_neg

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.im_virPhiDualC_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms im_virPhiDualC_ofReal

end

end FormalResearch.ModularBootstrap.FiveTerm
