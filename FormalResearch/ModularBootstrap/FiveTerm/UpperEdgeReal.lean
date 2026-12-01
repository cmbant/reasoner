module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeIdentity
public import FormalResearch.ModularBootstrap.FiveTerm.LowerKedgeHalfCubic
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

/-!
# The real-edge identity in the frequency chart `v` (`cts:coupling`, TeX line 966)

`UpperEdgeIdentity` parametrises the edge `b = v + i/2` by `y ∈ (0,1)` with `v = vOf y`.  Here the edge is
parametrised by the real frequency `v > 0` itself, `y = yVirC v = lowerY (edgeF v)`, `x = F(v) = edgeF v`,
`F'(v) = edgeF' v = 2y/(1+y²)`, which is the form used by `B0raw` of `UpperDesign`:

* `vOf (lowerY (edgeF v)) = v`, `xOf (lowerY (edgeF v)) = edgeF v`, `edgeF' v = 2 y/(1+y²)`;
* `ampFix_edge_identity_v`: the identity of `UpperEdgeIdentity` for `v > 0`;
* `B0raw_eq_of_edge`: for real `s > 0` with `V(s; a) = v > 0` real and `virThetaOutC v = θ_out(y)`,
  `B0raw s a = conj(ampFix(b) b^{1/2} (1-ζ_D(b))^{-1/2}) · s^{1/2} · V_s(s; a) · e^{-i s ψ_0(a)}`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap.Upper.Saddle

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-! ### 1. The chart `v ↦ y` on the real edge -/

/-- `y(v) = sinh πv / (√(1 + cosh² πv) + √2)` for `v ≥ 0`. -/
lemma lowerY_edgeF_eq {v : ℝ} (hv : 0 ≤ v) :
    lowerY (edgeF v) = Real.sinh (π * v) / (√(1 + Real.cosh (π * v) ^ 2) + √2) := by
  unfold lowerY
  have hcoshF : Real.cosh (π * edgeF v) = √(1 + Real.cosh (π * v) ^ 2) := by
    unfold edgeF
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cosh_arsinh]
  rw [hcoshF]
  set R : ℝ := √(1 + Real.cosh (π * v) ^ 2) with hRdef
  have hR_sq : R ^ 2 = 1 + Real.cosh (π * v) ^ 2 := Real.sq_sqrt (by positivity)
  have hsh_sq : Real.sinh (π * v) ^ 2 = R ^ 2 - 2 := by
    have := Real.cosh_sq_sub_sinh_sq (π * v)
    linarith only [hR_sq, this]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < R + √2 := by positivity
  have hdiv_eq : (R - √2) / (R + √2) = (Real.sinh (π * v) / (R + √2)) ^ 2 := by
    calc (R - √2) / (R + √2)
        = ((R - √2) * (R + √2)) / (R + √2) ^ 2 := by field_simp [hp.ne']
      _ = (R ^ 2 - √2 ^ 2) / (R + √2) ^ 2 := by ring
      _ = Real.sinh (π * v) ^ 2 / (R + √2) ^ 2 := by rw [h2, hsh_sq]
      _ = (Real.sinh (π * v) / (R + √2)) ^ 2 := (div_pow _ _ 2).symm
  rw [hdiv_eq, Real.sqrt_sq (div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg Real.pi_pos.le hv)) hp.le)]

lemma lowerY_edgeF_mem {v : ℝ} (hv : 0 < v) : lowerY (edgeF v) ∈ Ioo (0 : ℝ) 1 := by
  have hx_gt : xiStar < edgeF v := by
    rw [← edgeF_zero]; exact edgeF_strictMonoOn le_rfl hv.le hv
  exact yOfX_mem hx_gt

/-- The slit coordinate `y = lowerY (edgeF v)` of a real frequency `v > 0` satisfies
`vOf y = v`, `xOf y = F(v)` and `F'(v) = 2y/(1+y²)`. -/
lemma edge_chart_real {v : ℝ} (hv : 0 < v) :
    vOf (lowerY (edgeF v)) = v ∧ xOf (lowerY (edgeF v)) = edgeF v ∧
      edgeF' v = 2 * lowerY (edgeF v) / (1 + lowerY (edgeF v) ^ 2) := by
  have hy := lowerY_edgeF_mem hv
  have hy_eq := lowerY_edgeF_eq hv.le
  set y := lowerY (edgeF v) with hydef
  set S : ℝ := Real.sinh (π * v) with hS
  set R : ℝ := √(1 + Real.cosh (π * v) ^ 2) with hRdef
  have hR_sq : R ^ 2 = 1 + Real.cosh (π * v) ^ 2 := Real.sq_sqrt (by positivity)
  have hsh_sq : S ^ 2 = R ^ 2 - 2 := by
    have := Real.cosh_sq_sub_sinh_sq (π * v)
    linarith only [hR_sq, this]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hR0 : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hp : 0 < R + √2 := by positivity
  have hS0 : 0 < S := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hv)
  have h1y : 1 - y ^ 2 = 2 * √2 / (R + √2) := by
    rw [hy_eq]; field_simp; nlinarith only [hsh_sq, h2]
  have h1py : 1 + y ^ 2 = 2 * R / (R + √2) := by
    rw [hy_eq]; field_simp; nlinarith only [hsh_sq, h2]
  have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hu1 : uSlit y - 1 = S ^ 2 := by
    have hu : uSlit y - 1 = (2 * √2 * y / (1 - y ^ 2)) ^ 2 := by
      unfold uSlit
      field_simp
      nlinarith only [h2]
    rw [hu, h1y, hy_eq]
    field_simp
  have hcoshsq : Real.cosh (π * v) ^ 2 = 1 + S ^ 2 := by
    have := Real.cosh_sq_sub_sinh_sq (π * v)
    linarith only [this]
  refine ⟨?_, ?_, ?_⟩
  · unfold vOf
    rw [hu1, Real.sqrt_sq hS0.le, hS, Real.arsinh_sinh]
    field_simp
  · unfold xOf
    have : uSlit y = Real.cosh (π * v) ^ 2 := by linarith only [hu1, hcoshsq]
    rw [this, Real.sqrt_sq (Real.cosh_pos _).le]
    unfold edgeF; rfl
  · unfold edgeF'
    rw [h1py, hy_eq]
    field_simp
    ring

/-! ### 2. The edge identity in the frequency chart -/

/-- **`ampFix_edge_identity` in the frequency chart** (`v > 0` real; `y = lowerY (edgeF v)`):
`ampFix(b) b^{1/2} (1-ζ_D(b))^{-1/2} = 4(1-y²)/(1+y²)² (F(v) F'(v)/y²)^{1/2}/W_slit(y) · e^{-iθ_out(y)}`,
`b = v + i/2`.  Class: proved. -/
theorem ampFix_edge_identity_v {v : ℝ} (hv : 0 < v) :
    ampFix ((v : ℂ) + Complex.I / 2) * ((v : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) *
        (1 - zetaD ((v : ℂ) + Complex.I / 2)) ^ (-(1 / 2 : ℂ)) =
      ((4 * (1 - lowerY (edgeF v) ^ 2) / (1 + lowerY (edgeF v) ^ 2) ^ 2 *
          √(edgeF v * edgeF' v) / (lowerY (edgeF v) * Wslit (lowerY (edgeF v))) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (thetaOut (lowerY (edgeF v)) : ℂ))) := by
  obtain ⟨hvOf, hxOf, hF'⟩ := edge_chart_real hv
  have h := ampFix_edge_identity (lowerY_edgeF_mem hv)
  rw [hvOf] at h
  rw [h, hxOf, ← hF']

/-! ### 3. `B0raw` on the real edge -/

/-- `B0raw` of `UpperDesign` on the real edge: for real `s > 0` with `V(s; a) = v > 0` real and
`virThetaOutC v = θ_out(y)`,
`B_0(s; a) = conj(ampFix(b) b^{1/2} (1-ζ_D(b))^{-1/2}) · s^{1/2} · V_s(s; a) · e^{-i s ψ_0(a)}`, `b = v + i/2`.
(`virThetaOutC (v : ℂ) = θ_out (y v)` holds for small `v ≥ 0` by `virThetaOutC_ofReal_nonneg`.)  Class: proved. -/
theorem B0raw_eq_of_edge {s v : ℝ} {a : ℂ} (hs : 0 < s) (hv : 0 < v) (hV : virV (s : ℂ) a = (v : ℂ))
    (hθ : virThetaOutC (v : ℂ) = (thetaOut (lowerY (edgeF v)) : ℂ)) :
    B0raw (s : ℂ) a =
      starRingEnd ℂ (ampFix ((v : ℂ) + Complex.I / 2) * ((v : ℂ) + Complex.I / 2) ^ (1 / 2 : ℂ) *
          (1 - zetaD ((v : ℂ) + Complex.I / 2)) ^ (-(1 / 2 : ℂ))) *
        ((√s : ℝ) : ℂ) * deriv (fun σ => virV σ a) (s : ℂ) *
        Complex.exp (-(Complex.I * (s : ℂ) * virPsi 0 a)) := by
  obtain ⟨hvOf, hxOf, hF'⟩ := edge_chart_real hv
  have hy := lowerY_edgeF_mem hv
  set y := lowerY (edgeF v) with hydef
  have hy0 := hy.1
  have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  have hx := xOf_pos hy
  rw [hxOf] at hx
  have hF'pos : 0 < edgeF' v := by rw [hF']; positivity
  have hW := Wslit_pos hy
  rw [ampFix_edge_identity_v hv]
  have hconj : starRingEnd ℂ (Complex.exp (-(Complex.I * (thetaOut y : ℂ)))) =
      Complex.exp (Complex.I * (thetaOut y : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  rw [map_mul, Complex.conj_ofReal, hconj]
  have hy_c : yVirC (v : ℂ) = (y : ℂ) := yVirC_ofReal_nonneg hv.le
  have hF_c : virEdgeFC (v : ℂ) = (edgeF v : ℂ) := virEdgeFC_ofReal v
  have hF'_c : virEdgeFC' (v : ℂ) = (edgeF' v : ℂ) := virEdgeFC'_ofReal v
  unfold B0raw
  simp only [hV, hy_c, hF_c, hF'_c, hθ]
  -- the weight `W` and the radicand are positive reals
  have hxi : 0 < xiStar := xiStar_pos
  have hWc : ((edgeF v : ℂ) / (xiStar : ℂ)) ^ (1 / 2 : ℂ) *
      ((1 - Complex.exp (-(4 * π : ℂ) * (edgeF v : ℂ))) / (1 - Complex.exp (-(4 * π : ℂ) * (xiStar : ℂ)))) ^ 2 /
        ((1 - (y : ℂ) ^ 2) * (1 + 6 * (y : ℂ) ^ 2 + (y : ℂ) ^ 4) ^ (1 / 2 : ℂ)) = (Wslit y : ℂ) := by
    unfold Wslit
    rw [hxOf]
    have e1 : ((edgeF v : ℂ) / (xiStar : ℂ)) ^ (1 / 2 : ℂ) = ((√(edgeF v / xiStar) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (div_nonneg hx.le hxi.le), ← Real.sqrt_eq_rpow]
    have e2 : (1 + 6 * (y : ℂ) ^ 2 + (y : ℂ) ^ 4) ^ (1 / 2 : ℂ) = ((√(1 + 6 * y ^ 2 + y ^ 4) : ℝ) : ℂ) := by
      rw [show (1 + 6 * (y : ℂ) ^ 2 + (y : ℂ) ^ 4) = ((1 + 6 * y ^ 2 + y ^ 4 : ℝ) : ℂ) by push_cast; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    rw [e1, e2]
    push_cast
    simp only [neg_mul]
  have hrad : ((s : ℂ) * (edgeF v : ℂ) * (edgeF' v : ℂ) / (y : ℂ) ^ 2) ^ (1 / 2 : ℂ) =
      ((√s * (√(edgeF v * edgeF' v) / y) : ℝ) : ℂ) := by
    have hpos : 0 < s * edgeF v * edgeF' v / y ^ 2 := by positivity
    rw [show (s : ℂ) * (edgeF v : ℂ) * (edgeF' v : ℂ) / (y : ℂ) ^ 2 = ((s * edgeF v * edgeF' v / y ^ 2 : ℝ) : ℂ) by
        push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hpos.le, ← Real.sqrt_eq_rpow]
    congr 1
    rw [show s * edgeF v * edgeF' v / y ^ 2 = s * (edgeF v * edgeF' v) / y ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul hs.le, Real.sqrt_sq hy0.le]
    ring
  rw [hWc, hrad]
  have hy0c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  have hW0 : (Wslit y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW.ne'
  have hy2c : (1 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hy2.ne'
  have e3 : Complex.exp (Complex.I * ((thetaOut y : ℂ) - (s : ℂ) * virPsi 0 a)) =
      Complex.exp (Complex.I * (thetaOut y : ℂ)) * Complex.exp (-(Complex.I * (s : ℂ) * virPsi 0 a)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e3]
  push_cast
  simp only [← hydef]
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.ampFix_edge_identity_v' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ampFix_edge_identity_v

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.B0raw_eq_of_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0raw_eq_of_edge

end FormalResearch.ModularBootstrap.FiveTerm
