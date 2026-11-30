module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEdgeSaddleData
public import FormalResearch.ModularBootstrap.FiveTerm.UpperBandModulus

/-!
# The band identity at the saddle (`E4` band clause, ingredient B3; `cts:regI-vdC`)

At the real saddle `s_* = √(-a)`, `a < 0` small, with `v = V(s_*; a) > 0` and `F(v) = x'(a)`:

* `saddle_Vs_sq`: `V_s(s_*; a)` is real, positive and `2π F'(v) V_s(s_*; a)² = 3 s_*` (twice differentiating the chart identity
  `φ(V(s; a); x'(a)) = a s + s³/3` in `s` at the critical point `φ_v = (4π/3)(F(V) - x') = 0`);
* `B0raw_saddle_eq`: `B0raw(s_*; a) = R(v) √s_* V_s` (real, positive), `R = 4(1-y²)/(1+y²)² √(F F')/(y W_slit(y))`;
* `band_identity`: `2 √(2π/(3x)) B0raw(s_*; a)/s_* = 8 (1 - y²)/(y (1 + y²)² W_slit(y))`, `x = F(v) = x'(a)`, `y = y(x)`.
-/

@[expose] public section

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Saddle

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip

/-- `∂_v φ(v; x') = (4π/3)(F(v) - x')` (copy of `phiDual_deriv` of `LowerKedgeOuterRegions`, which is not imported here). -/
lemma phiDual_hasDerivAt (x' v : ℝ) :
    HasDerivAt (fun u => phiDual u x') ((4 * π / 3) * (edgeF v - x')) v := by
  have hFc : Continuous edgeF := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_edgeF t).continuousAt
  have hi : IntervalIntegrable (fun u => edgeF u - x') volume 0 v :=
    (hFc.sub continuous_const).intervalIntegrable 0 v
  unfold phiDual
  exact (intervalIntegral.integral_hasDerivAt_right hi
    ((hFc.sub continuous_const).stronglyMeasurableAtFilter _ _)
    (hFc.sub continuous_const).continuousAt).const_mul (4 * π / 3)

/-- **The saddle value of `V_s`** (`a < 0` small): with `s_* = √(-a)` and `v = V(s_*; a)`,
`V_s(s_*; a)` is real and positive, `F(v) = x'(a)` and `2π F'(v) V_s² = 3 s_*`.  Class: proved. -/
lemma saddle_Vs_sq : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), a < 0 →
    ∃ v : ℝ, 0 < v ∧ virV (√(-a) : ℂ) (a : ℂ) = (v : ℂ) ∧ edgeF v = (virXPrime (a : ℂ)).re ∧
      (deriv (fun σ => virV σ (a : ℂ)) (√(-a) : ℂ)).im = 0 ∧
      0 < (deriv (fun σ => virV σ (a : ℂ)) (√(-a) : ℂ)).re ∧
      2 * π * edgeF' v * (deriv (fun σ => virV σ (a : ℂ)) (√(-a) : ℂ)).re ^ 2 = 3 * √(-a) := by
  have hcD : ContinuousAt (fun q : ℂ × ℂ => (deriv (fun σ => virV σ q.2) q.1).re) ((0 : ℂ), (0 : ℂ)) :=
    Complex.continuous_re.continuousAt.comp contDiffAt_virDerivS.continuousAt
  have h0D : (deriv (fun σ => virV σ 0) 0).re = virD0⁻¹ := by
    rw [virDerivS_zero_zero, one_div, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hposD : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), 0 < (deriv (fun σ => virV σ p.2) p.1).re :=
    hcD.eventually (isOpen_Ioi.mem_nhds (by
      show 0 < (deriv (fun σ => virV σ 0) 0).re
      rw [h0D]; exact inv_pos.mpr virD0_pos))
  have hcd1 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      ContDiffAt ℂ 1 (fun q : ℂ × ℂ => deriv (fun σ => virV σ q.2) q.1) p :=
    (contDiffAt_virDerivS.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).eventually (by simp)
  have hP : ∀ᶠ p : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)),
      (virPhiDualC (virV p.1 p.2) (virXPrime p.2) = p.2 * p.1 + p.1 ^ 3 / 3) ∧
      ContDiffAt ℂ 2 (fun q : ℂ × ℂ => virV q.1 q.2) p ∧
      ContDiffAt ℂ 1 (fun q : ℂ × ℂ => deriv (fun σ => virV σ q.2) q.1) p ∧
      virV (starRingEnd ℂ p.1) (starRingEnd ℂ p.2) = starRingEnd ℂ (virV p.1 p.2) ∧
      0 < (deriv (fun σ => virV σ p.2) p.1).re :=
    virPhiDualC_virV_eq.and (contDiffAt2_virV.and (hcd1.and (virV_conj.and hposD)))
  obtain ⟨R, hR, hRball⟩ := Metric.eventually_nhds_iff_ball.mp hP
  have hta : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  have hsmall : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), |a| < R ∧ |a| < R ^ 2 := by
    have hm : Metric.ball (0 : ℝ) (min R (R ^ 2)) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ (lt_min hR (by positivity))
    filter_upwards [hm] with a ha
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ha
    exact ⟨ha.trans_le (min_le_left _ _), ha.trans_le (min_le_right _ _)⟩
  filter_upwards [virV_saddle_real, hsmall, hta.eventually virXPrime_conj] with a hsad hsm hxc ha
  obtain ⟨hβ, hV, hedge, -⟩ := hsad ha
  obtain ⟨haR, haR2⟩ := hsm
  set s0 : ℝ := √(-a) with hs0
  have hs0pos : 0 < s0 := Real.sqrt_pos.mpr (by linarith)
  have hs0R : s0 < R := by
    rw [hs0, Real.sqrt_lt' hR]; rw [abs_of_neg ha] at haR2; exact haR2
  have hpair0 : ((s0 : ℂ), (a : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) R := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs0pos]
    exact max_lt hs0R haR
  set β : ℝ := (virBetaOfA (a : ℂ)).re with hβdef
  set v : ℝ := √β with hvdef
  have hvpos : 0 < v := Real.sqrt_pos.mpr hβ
  have hVc : virV (s0 : ℂ) (a : ℂ) = (v : ℂ) := hV
  have hx_im : (virXPrime (a : ℂ)).im = 0 := by
    rw [← Complex.conj_eq_iff_im]; simpa [Complex.conj_ofReal] using hxc.symm
  have hx_c : virXPrime (a : ℂ) = (((virXPrime (a : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl hx_im
  have hFv : edgeF v = (virXPrime (a : ℂ)).re := by
    rw [← hedge, virEdgeFC_ofReal, Complex.ofReal_re]
  set x' : ℝ := (virXPrime (a : ℂ)).re with hx'
  -- the open set of good `s`
  set U : Set ℝ := {s : ℝ | ((s : ℂ), (a : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) R} with hU
  have hUopen : IsOpen U := by
    have hc : Continuous fun s : ℝ => ((s : ℂ), (a : ℂ)) := by fun_prop
    exact isOpen_ball.preimage hc
  have hs0U : s0 ∈ U := hpair0
  set T : ℝ → ℝ := fun s => (virV (s : ℂ) (a : ℂ)).re with hT
  set T1 : ℝ → ℝ := fun s => (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).re with hT1
  have key : ∀ s ∈ U, HasDerivAt T (T1 s) s ∧ virV (s : ℂ) (a : ℂ) = (T s : ℂ) ∧
      phiDual (T s) x' = a * s + s ^ 3 / 3 ∧ 0 < T1 s ∧ (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).im = 0 := by
    intro s hs
    obtain ⟨hph, hcd2, hcd1, hconj, hDpos⟩ := hRball _ hs
    have hV_im : (virV (s : ℂ) (a : ℂ)).im = 0 := by
      rw [← Complex.conj_eq_iff_im]; simpa [Complex.conj_ofReal] using hconj.symm
    have hV_c : virV (s : ℂ) (a : ℂ) = (T s : ℂ) := Complex.ext rfl hV_im
    have hd_r : HasDerivAt (fun σ : ℝ => virV (σ : ℂ) (a : ℂ))
        (deriv (fun σ : ℂ => virV σ (a : ℂ)) (s : ℂ)) s :=
      ((contDiffAt2_virV_slice hcd2).differentiableAt (by simp)).hasDerivAt.comp_ofReal
    have hT_d : HasDerivAt T (T1 s) s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd_r
    have hd_im : (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).im = 0 := by
      have him_d : HasDerivAt (fun σ : ℝ => (virV (σ : ℂ) (a : ℂ)).im)
          (deriv (fun σ : ℂ => virV σ (a : ℂ)) (s : ℂ)).im s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hd_r
      have him_ev : (fun σ : ℝ => (virV (σ : ℂ) (a : ℂ)).im) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [hUopen.mem_nhds hs] with σ hσ
        have hc := (hRball _ hσ).2.2.2.1
        rw [← Complex.conj_eq_iff_im]; simpa [Complex.conj_ofReal] using hc.symm
      exact him_d.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq him_ev)
    have hph' := hph
    rw [hV_c, hx_c, virPhiDualC_ofReal] at hph'
    have hre := congrArg Complex.re hph'
    have hphi : phiDual (T s) x' = a * s + s ^ 3 / 3 := by
      simpa only [Complex.ofReal_re, show ((a : ℂ) * (s : ℂ) + (s : ℂ) ^ 3 / 3).re = a * s + s ^ 3 / 3 by norm_cast]
        using hre
    exact ⟨hT_d, hV_c, hphi, hDpos, hd_im⟩
  -- first derivative of the chart identity
  have hphi_d : ∀ s ∈ U, (4 * π / 3) * (edgeF (T s) - x') * T1 s = a + s ^ 2 := by
    intro s hs
    obtain ⟨hTd, -, -, -, -⟩ := key s hs
    have hd1 : HasDerivAt (fun w : ℝ => phiDual (T w) x') (((4 * π / 3) * (edgeF (T s) - x')) * T1 s) s :=
      (phiDual_hasDerivAt x' (T s)).comp s hTd
    have hd2 : HasDerivAt (fun w : ℝ => a * w + w ^ 3 / 3) (a + s ^ 2) s := by
      have h1 := ((hasDerivAt_id s).const_mul a).add ((hasDerivAt_pow 3 s).div_const 3)
      refine h1.congr_deriv ?_; norm_num
    have hev : (fun w : ℝ => phiDual (T w) x') =ᶠ[𝓝 s] fun w : ℝ => a * w + w ^ 3 / 3 := by
      filter_upwards [hUopen.mem_nhds hs] with w hw
      exact (key w hw).2.2.1
    exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  -- second derivative at `s0`
  obtain ⟨hTd0, hVc0, -, hT1pos, hVs_im⟩ := key s0 hs0U
  have hT1_d : HasDerivAt T1 (deriv (fun z : ℂ => deriv (fun σ : ℂ => virV σ (a : ℂ)) z) (s0 : ℂ)).re s0 := by
    have hcd1' := (hRball _ hs0U).2.2.1
    have hg : ContDiffAt ℂ 1 (fun z : ℂ => deriv (fun σ : ℂ => virV σ (a : ℂ)) z) (s0 : ℂ) :=
      ContDiffAt.comp (g := fun q : ℂ × ℂ => deriv (fun σ => virV σ q.2) q.1) (f := fun σ : ℂ => (σ, (a : ℂ)))
        (s0 : ℂ) hcd1' (contDiff_id.prodMk contDiff_const).contDiffAt
    have hgd : HasDerivAt (fun σ : ℝ => deriv (fun τ : ℂ => virV τ (a : ℂ)) (σ : ℂ))
        (deriv (fun z : ℂ => deriv (fun σ : ℂ => virV σ (a : ℂ)) z) (s0 : ℂ)) s0 :=
      (hg.differentiableAt (by simp)).hasDerivAt.comp_ofReal
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s0 hgd
  set T2 : ℝ := (deriv (fun z : ℂ => deriv (fun σ : ℂ => virV σ (a : ℂ)) z) (s0 : ℂ)).re with hT2
  have hTv : T s0 = v := by
    show (virV (s0 : ℂ) (a : ℂ)).re = v
    rw [hVc]; exact Complex.ofReal_re v
  have hell : HasDerivAt (fun s : ℝ => (4 * π / 3) * (edgeF (T s) - x') * T1 s)
      ((4 * π / 3) * (edgeF' (T s0) * T1 s0) * T1 s0 + (4 * π / 3) * (edgeF (T s0) - x') * T2) s0 := by
    have hF : HasDerivAt (fun s : ℝ => edgeF (T s)) (edgeF' (T s0) * T1 s0) s0 :=
      (hasDerivAt_edgeF (T s0)).comp s0 hTd0
    have h1 : HasDerivAt (fun s : ℝ => (4 * π / 3) * (edgeF (T s) - x')) ((4 * π / 3) * (edgeF' (T s0) * T1 s0)) s0 :=
      (hF.sub_const x').const_mul (4 * π / 3)
    exact h1.mul hT1_d
  have hrhs : HasDerivAt (fun s : ℝ => a + s ^ 2) (2 * s0) s0 := by
    have := (hasDerivAt_pow 2 s0).const_add a
    refine this.congr_deriv ?_; norm_num
  have hev2 : (fun s : ℝ => (4 * π / 3) * (edgeF (T s) - x') * T1 s) =ᶠ[𝓝 s0] fun s : ℝ => a + s ^ 2 := by
    filter_upwards [hUopen.mem_nhds hs0U] with s hs
    exact hphi_d s hs
  have hfin := (hell.congr_of_eventuallyEq hev2.symm).unique hrhs
  rw [hTv, hFv, sub_self, mul_zero, zero_mul, add_zero] at hfin
  refine ⟨v, hvpos, hVc, hFv, hVs_im, hT1pos, ?_⟩
  have hT1v : T1 s0 = (deriv (fun σ => virV σ (a : ℂ)) (s0 : ℂ)).re := rfl
  rw [← hT1v]
  have hfin' : (4 * π / 3) * (edgeF' v * T1 s0) * T1 s0 = 2 * s0 := hfin
  nlinarith only [hfin']

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.saddle_Vs_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms saddle_Vs_sq

/-- `B0raw` at the saddle in closed form: if `V(s_*; a) = v > 0`, `e^{i(θ_out - s_* ψ_0)} = 1` and `V_s` is real, then
`B0raw(s_*; a) = R(v) √s_* V_s` with `R = 4(1-y²)/(1+y²)² √(F F')/(y W_slit(y))`, `y = y(F(v))`.  Class: proved. -/
lemma B0raw_saddle_eq {s v a : ℝ} (hs : 0 < s) (hv : 0 < v) (hV : virV (s : ℂ) (a : ℂ) = (v : ℂ))
    (hθ : virThetaOutC (v : ℂ) = (thetaOut (lowerY (edgeF v)) : ℂ))
    (hexp : Complex.exp (Complex.I * (virThetaOutC (v : ℂ) - (s : ℂ) * virPsi 0 (a : ℂ))) = 1)
    (hVs : (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).im = 0) :
    B0raw (s : ℂ) (a : ℂ) =
      ((4 * (1 - lowerY (edgeF v) ^ 2) / (1 + lowerY (edgeF v) ^ 2) ^ 2 *
          √(edgeF v * edgeF' v) / (lowerY (edgeF v) * Wslit (lowerY (edgeF v))) * √s *
          (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).re : ℝ) : ℂ) := by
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
  have hVc : deriv (fun σ => virV σ (a : ℂ)) (s : ℂ) =
      (((deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hVs)
  rw [hVc]
  push_cast
  linear_combination ((R : ℂ) * ((√s : ℝ) : ℂ) * ((deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).re : ℂ)) * h1

/-- **The band identity** (`E4` band clause, B3).  With `s_* = s`, `v = V(s; a) > 0`, `x = F(v)`, `y = y(x)`, `V_s = V_s(s; a) > 0`
real, `2π F'(v) V_s² = 3 s` and `e^{i(θ_out - s ψ_0)} = 1`:
`B0raw(s; a)` is real, positive, and `2 √(2π/(3x)) B0raw(s; a)/s = 8 (1 - y²)/(y (1 + y²)² W_slit(y))`
(the value `A_0(y)` of `combAmp_mul_Rdel` at `‖m_δ‖ = 1`).  Class: proved (exact). -/
theorem band_identity {s v a : ℝ} (hs : 0 < s) (hv : 0 < v) (hV : virV (s : ℂ) (a : ℂ) = (v : ℂ))
    (hθ : virThetaOutC (v : ℂ) = (thetaOut (lowerY (edgeF v)) : ℂ))
    (hexp : Complex.exp (Complex.I * (virThetaOutC (v : ℂ) - (s : ℂ) * virPsi 0 (a : ℂ))) = 1)
    (hVs : (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).im = 0)
    (hVpos : 0 < (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).re)
    (hsq : 2 * π * edgeF' v * (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).re ^ 2 = 3 * s) :
    (B0raw (s : ℂ) (a : ℂ)).im = 0 ∧ 0 < (B0raw (s : ℂ) (a : ℂ)).re ∧
      2 * √(2 * π / (3 * edgeF v)) * (B0raw (s : ℂ) (a : ℂ)).re / s =
        8 * (1 - yOfX (edgeF v) ^ 2) / (yOfX (edgeF v) * (1 + yOfX (edgeF v) ^ 2) ^ 2 * Wslit (yOfX (edgeF v))) := by
  rw [B0raw_saddle_eq hs hv hV hθ hexp hVs]
  obtain ⟨-, hxOf, hF'⟩ := edge_chart_real hv
  have hy := lowerY_edgeF_mem hv
  set y : ℝ := lowerY (edgeF v) with hydef
  have hy0 := hy.1
  have hy1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hy2 : 0 < 1 + y ^ 2 := by positivity
  have hx : 0 < edgeF v := by
    have := xOf_pos hy
    rwa [hxOf] at this
  have hF'pos : 0 < edgeF' v := by rw [hF']; positivity
  have hW := Wslit_pos hy
  set w : ℝ := (deriv (fun σ => virV σ (a : ℂ)) (s : ℂ)).re with hw
  set x : ℝ := edgeF v with hxdef
  set F' : ℝ := edgeF' v with hF'def
  have hxF : 0 < x * F' := mul_pos hx hF'pos
  have hkey : √(2 * π / (3 * x)) * √(x * F') * w = √s := by
    rw [← Real.sqrt_mul (by positivity), show w = √(w ^ 2) from (Real.sqrt_sq hVpos.le).symm,
      ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    nlinarith only [hsq]
  have hs2 : √s * √s = s := Real.mul_self_sqrt hs.le
  have hpos : 0 < 4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 * √(x * F') / (y * Wslit y) * √s * w := by
    have : 0 < √(x * F') := Real.sqrt_pos.mpr hxF
    have : 0 < √s := Real.sqrt_pos.mpr hs
    positivity
  refine ⟨Complex.ofReal_im _, by rwa [Complex.ofReal_re], ?_⟩
  rw [Complex.ofReal_re]
  have hsy : yOfX x = y := rfl
  rw [hsy]
  have e1 : 2 * √(2 * π / (3 * x)) * (4 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 * √(x * F') / (y * Wslit y) * √s * w) / s =
      8 * (1 - y ^ 2) / (y * (1 + y ^ 2) ^ 2 * Wslit y) * ((√(2 * π / (3 * x)) * √(x * F') * w) * √s) / s := by
    field_simp
    ring
  rw [e1, hkey, hs2]
  field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.B0raw_saddle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0raw_saddle_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.band_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_identity

end FormalResearch.ModularBootstrap.FiveTerm
