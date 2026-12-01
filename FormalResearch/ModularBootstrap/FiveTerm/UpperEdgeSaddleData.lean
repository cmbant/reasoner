module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeSaddle

/-!
# `B0raw` at the band saddle `s_* = √(-a)`: reality and `B0ev(-a; a) = B0raw(s_*; a)`

For `a < 0` small, `V(s_*; a) = v_* = √β > 0` is real, and `virPhaseFactor (±s_*) a = 1`
(`LowerKedgeHalfCubic`) gives `e^{i(θ_out(y(v_*)) - s_* ψ_0(a))} = 1`.  Together with the oddness of the
Virasoro chart (`V(-s; a) = -V(s; a)`, `y`, `θ_out`, `V_s` odd/odd/even) this shows that `B0raw(s_*; a)` and
`B0raw(-s_*; a)` coincide and are real, so `B0ev(-a; a) = B0raw(s_*; a)` (`UpperDesign.B0ev`).
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Saddle

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

lemma virEdgeFC'_neg (z : ℂ) : virEdgeFC' (-z) = -virEdgeFC' z := by
  unfold virEdgeFC'
  rw [mul_neg, Complex.sinh_neg, Complex.cosh_neg, neg_div]

lemma deriv_virV_neg (s a : ℂ) :
    deriv (fun σ => virV σ a) (-s) = deriv (fun σ => virV σ a) s := by
  have h : (fun x : ℂ => virV (-x) a) = fun x => -virV x a := funext fun x => virV_neg x a
  have h1 := deriv_comp_neg (f := fun σ => virV σ a) (x := s)
  have h2 : deriv (fun x : ℂ => -virV x a) s = -deriv (fun σ => virV σ a) s :=
    deriv.neg (f := fun σ => virV σ a) (x := s)
  rw [h, h2] at h1
  exact neg_injective h1.symm

/-- `B0raw(-s; a) = B0raw(s; a) · e^{-2i(θ_out(V) - s ψ_0)}` (parity of the chart). -/
lemma B0raw_neg_eq (s a : ℂ) :
    B0raw (-s) a * Complex.exp (Complex.I * (virThetaOutC (virV s a) - s * virPsi 0 a)) =
      B0raw s a * Complex.exp (-(Complex.I * (virThetaOutC (virV s a) - s * virPsi 0 a))) := by
  unfold B0raw
  simp only [virV_neg, yVirC_neg, virEdgeFC_neg, virEdgeFC'_neg, deriv_virV_neg, virThetaOutC_neg]
  set y := yVirC (virV s a)
  set F := virEdgeFC (virV s a)
  set F' := virEdgeFC' (virV s a)
  set θ := virThetaOutC (virV s a)
  set D := deriv (fun σ => virV σ a) s
  set ψ := virPsi 0 a
  have e1 : (-s * F * -F' / (-y) ^ 2) = s * F * F' / y ^ 2 := by ring
  have e2 : (-y) ^ 2 = y ^ 2 := by ring
  have e4 : (-y) ^ 4 = y ^ 4 := by ring
  rw [e1, e2, e4]
  have e5 : Complex.exp (Complex.I * (-θ - -s * ψ)) =
      Complex.exp (-(Complex.I * (θ - s * ψ))) := by congr 1; ring
  rw [e5]
  ring


/-- The saddle data for small `a < 0`: `V(s_*; a) = v_* > 0` real, `θ_out` matches on the real edge,
`e^{i(θ_out - s_* ψ_0)} = 1`, and `ψ_0(a)` is real. -/
lemma saddle_data : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), a < 0 →
    ∃ v : ℝ, 0 < v ∧ virV (√(-a) : ℂ) (a : ℂ) = (v : ℂ) ∧
      virThetaOutC (v : ℂ) = (thetaOut (lowerY (edgeF v)) : ℂ) ∧
      Complex.exp (Complex.I * (virThetaOutC (v : ℂ) - (√(-a) : ℂ) * virPsi 0 (a : ℂ))) = 1 ∧
      (virPsi 0 (a : ℂ)).im = 0 := by
  have hta : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  have hV_real_to_0 : Tendsto (fun a : ℝ => √(max (virBetaOfA (a : ℂ)).re 0)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcr : ContinuousAt (fun a : ℝ => (virBetaOfA (a : ℂ)).re) (0 : ℝ) :=
      Complex.continuous_re.continuousAt.comp
        (contDiffAt_virBetaOfA.continuousAt.comp_of_eq
          (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))) Complex.ofReal_zero)
    have hcm : ContinuousAt (fun a : ℝ => √(max (virBetaOfA (a : ℂ)).re 0)) (0 : ℝ) :=
      Real.continuous_sqrt.continuousAt.comp (hcr.max continuousAt_const)
    simpa [virBetaOfA_zero] using hcm.tendsto
  filter_upwards [virV_saddle_real, virMGeo_saddle_one, virPhaseFactor_saddle_one,
    hV_real_to_0.eventually virThetaOutC_ofReal_nonneg, hta.eventually virPsi_conj_zero] with
    a hsad hmgeo hpf hth hψ_c ha0
  obtain ⟨hβ_pos, hV_val, -, -⟩ := hsad ha0
  have hβ_max : max (virBetaOfA (a : ℂ)).re 0 = (virBetaOfA (a : ℂ)).re := max_eq_left hβ_pos.le
  set v0 : ℝ := √(virBetaOfA (a : ℂ)).re with hv0
  have hv0_pos : 0 < v0 := Real.sqrt_pos.mpr hβ_pos
  have hth_v0 : virThetaOutC (v0 : ℂ) = (thetaOut (lowerY (edgeF v0)) : ℂ) := by
    have hth' := hth (Real.sqrt_nonneg _)
    simp only [hβ_max] at hth'
    exact hth'
  refine ⟨v0, hv0_pos, hV_val, hth_v0, ?_, ?_⟩
  · have hm := (hmgeo ha0).1
    have hp := (hpf ha0).1
    unfold virPhaseFactor at hp
    rw [hm, one_mul, hV_val] at hp
    exact hp
  · have hc := hψ_c
    rw [Complex.conj_ofReal] at hc
    exact Complex.conj_eq_iff_im.mp hc.symm


/-- `B0raw(s; a)` is real at a real-edge point where the phase `e^{i(θ_out - sψ_0)}` is `1` and `V_s` is real. -/
lemma B0raw_real_of_phase_one {s v a : ℝ} (hs : 0 < s) (hv : 0 < v) (hV : virV (s : ℂ) (a : ℂ) = (v : ℂ))
    (hθ : virThetaOutC (v : ℂ) = (thetaOut (lowerY (edgeF v)) : ℂ))
    (hexp : Complex.exp (Complex.I * (virThetaOutC (v : ℂ) - (s : ℂ) * virPsi 0 (a : ℂ))) = 1)
    (hVs : (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).im = 0) : (B0raw (s : ℂ) (a : ℂ)).im = 0 := by
  rw [B0raw_eq_of_edge hs hv hV hθ, ampFix_edge_identity_v hv]
  set R : ℝ := 4 * (1 - lowerY (edgeF v) ^ 2) / (1 + lowerY (edgeF v) ^ 2) ^ 2 *
    √(edgeF v * edgeF' v) / (lowerY (edgeF v) * Wslit (lowerY (edgeF v))) with hR
  have hconj : starRingEnd ℂ ((R : ℂ) * Complex.exp (-(Complex.I * (thetaOut (lowerY (edgeF v)) : ℂ)))) =
      (R : ℂ) * Complex.exp (Complex.I * (thetaOut (lowerY (edgeF v)) : ℂ)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; simp
  rw [hconj]
  rw [hθ] at hexp
  have h1 : Complex.exp (Complex.I * (thetaOut (lowerY (edgeF v)) : ℂ)) *
      Complex.exp (-(Complex.I * (s : ℂ) * virPsi 0 (a : ℂ))) = 1 := by
    rw [← Complex.exp_add, ← hexp]; congr 1; ring
  have e : (R : ℂ) * Complex.exp (Complex.I * (thetaOut (lowerY (edgeF v)) : ℂ)) * ((√s : ℝ) : ℂ) *
      deriv (fun σ => virV σ (a : ℂ)) (s : ℂ) * Complex.exp (-(Complex.I * (s : ℂ) * virPsi 0 (a : ℂ))) =
      ((R * √s : ℝ) : ℂ) * deriv (fun σ => virV σ (a : ℂ)) (s : ℂ) := by
    push_cast
    linear_combination ((R : ℂ) * ((√s : ℝ) : ℂ) * deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)) * h1
  rw [e, Complex.im_ofReal_mul, hVs, mul_zero]

/-- At the saddle: `B0(-s_*) = B0(s_*)`, and `B0ev(-a; a) = B0raw(s_*; a)` (real). -/
theorem B0ev_eq_B0raw_saddle {v a : ℝ} (ha : a < 0)
    (hV : virV (√(-a) : ℂ) (a : ℂ) = (v : ℂ))
    (hexp : Complex.exp (Complex.I * (virThetaOutC (v : ℂ) - (√(-a) : ℂ) * virPsi 0 (a : ℂ))) = 1) :
    B0ev (-(a : ℂ)) (a : ℂ) = B0raw (√(-a) : ℂ) (a : ℂ) := by
  have hs : 0 < √(-a) := Real.sqrt_pos.mpr (by linarith)
  have hne : (√(-a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hq : (-(a : ℂ)) ^ (1 / 2 : ℂ) = (√(-a) : ℂ) := by
    rw [show -(a : ℂ) = ((-a : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by linarith), ← Real.sqrt_eq_rpow]
  unfold B0ev
  rw [hq]
  have h1 := B0raw_neg_eq (√(-a) : ℂ) (a : ℂ)
  rw [hV, hexp, mul_one] at h1
  have h2 : Complex.exp (-(Complex.I * (virThetaOutC (v : ℂ) - (√(-a) : ℂ) * virPsi 0 (a : ℂ)))) = 1 := by
    rw [Complex.exp_neg]
    have := hexp
    rw [this]; simp
  rw [h2, mul_one] at h1
  unfold B0
  have hne' : -(√(-a) : ℂ) ≠ 0 := neg_ne_zero.mpr hne
  simp only [hne, hne', ↓reduceIte]
  rw [h1]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.B0ev_eq_B0raw_saddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0ev_eq_B0raw_saddle

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.saddle_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_data

end FormalResearch.ModularBootstrap.FiveTerm
