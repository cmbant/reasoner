module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Axis

/-!
# Slit two-saddle descent (`E3`, `cts:SDV-upper`): the abstract theorem

Paper I's `lemma_SD_V_prime` for an amplitude with a branch point inside the strip.  Hypotheses are semantic:
`A` analytic on a strip of height `h` around the edge (the dip strip: below the branch point), analytic on the right
half-region near the saddle, a global growth bound `‖A w‖ ≤ K ‖A(b_x)‖ e^{M ‖w - b_x‖}` on the contour region, and the
local zero-free/log-derivative bounds on a convex set around `b_x`.  The conclusion is Paper I's
`e^{-iπ/4} 𝒥_A = 2 ‖A(b_x)‖ √(2π/(nα_x)) (cos Θ + err)` with `|err|` bounded by Paper I's local term plus an explicit
non-local term, exponentially small once `n u_d m_x ≫ 1`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle

/-- `∫_ℝ f(v + i/2) = 2 Re ∫_0^∞ f(v + i/2)` under edge reflection. -/
lemma edgeIntegral_eq_two_re {f : ℂ → ℂ}
    (hint : Integrable (fun v : ℝ => f ((v : ℂ) + Complex.I / 2)))
    (hrefl : ∀ v : ℝ, f ((-v : ℂ) + Complex.I / 2) = starRingEnd ℂ (f ((v : ℂ) + Complex.I / 2))) :
    (∫ v : ℝ, f ((v : ℂ) + Complex.I / 2)) =
      ((2 * (∫ v in Ioi (0 : ℝ), f ((v : ℂ) + Complex.I / 2)).re : ℝ) : ℂ) := by
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hint.integrableOn hint.integrableOn
  have h2 : ∫ v in Iic (0 : ℝ), f ((v : ℂ) + Complex.I / 2) =
      starRingEnd ℂ (∫ v in Ioi (0 : ℝ), f ((v : ℂ) + Complex.I / 2)) := by
    have h0 := integral_comp_neg_Iic (c := (0 : ℝ)) (fun w : ℝ => f (((-w : ℝ) : ℂ) + Complex.I / 2))
    have h3 : ∫ v in Iic (0 : ℝ), f ((v : ℂ) + Complex.I / 2) =
        ∫ v in Iic (0 : ℝ), f (((-(-v) : ℝ) : ℂ) + Complex.I / 2) := by
      refine setIntegral_congr_fun measurableSet_Iic fun v _ => ?_
      simp
    rw [h3, h0, neg_zero, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    rw [← hrefl w]
    push_cast
    rfl
  rw [← h1, h2]
  apply Complex.ext
  · simp [Complex.add_re, Complex.conj_re]; ring
  · simp [Complex.add_im, Complex.conj_im]


lemma saddleU₀_le_edgeV_half {δ C₃ M M' x : ℝ} (hδ : 0 < δ) (hx : xiStar < x) :
    saddleU₀ δ C₃ M M' x ≤ edgeV x / 2 := by
  have hv := edgeV_pos hx
  have hd : saddleScaleD δ C₃ M M' ≤ 1 / 2 := saddleScaleD_le_half δ C₃ M M'
  have hm : mX x ≤ edgeV x := mX_le_edgeV x
  have hd0 := (saddleScaleD_pos C₃ M M' hδ).le
  have hm0 := (mX_pos hx).le
  have h1 : saddleLength δ C₃ M M' x ≤ edgeV x / 2 := by
    unfold saddleLength
    calc saddleScaleD δ C₃ M M' * mX x ≤ (1 / 2) * edgeV x := mul_le_mul hd hm hm0 (by norm_num)
      _ = edgeV x / 2 := by ring
  have hs : 1 ≤ √2 := (Real.lt_sqrt_of_sq_lt (by norm_num)).le
  have hu := saddleU₀_pos (C₃ := C₃) (M := M) (M' := M') hδ hx
  rw [saddleLength_eq] at h1
  nlinarith

lemma analyticAt_saddleIntegrand {δ C₃ C₄ : ℝ} {Φ₀ : ℂ → ℂ} (hΦ : EdgePhaseData δ C₃ C₄ Φ₀)
    {x n : ℝ} {A : ℂ → ℂ} {z : ℂ} (hz : |z.im - 1 / 2| ≤ δ) (hA : AnalyticAt ℂ A z) :
    AnalyticAt ℂ (saddleIntegrand Φ₀ x n A) z :=
  (analyticAt_const.mul hA).mul ((analyticAt_const.mul (phiX_analyticOnNhd hΦ x z hz)).cexp)

/-- **Slit two-saddle descent** (the abstract form of `cts:SDV-upper`). -/
theorem slit_two_saddle {δ C₃ C₄ M M' : ℝ} (hδ : 0 < δ) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hM : 0 ≤ M) (hM' : 0 ≤ M') :
    ∃ N₀ C : ℝ, 1 ≤ N₀ ∧ 0 ≤ C ∧
      ∀ {Φ₀ : ℂ → ℂ} {x n K ud h : ℝ} {A : ℂ → ℂ} {S : Set ℂ},
        xiStar < x → 0 < n → N₀ ≤ n * mX x ^ 3 → EdgePhaseData δ C₃ C₄ Φ₀ →
        0 < ud → ud ≤ saddleU₀ δ C₃ M M' x → ud < h → h ≤ δ → 8 * M ≤ n * ud * mX x →
        (∀ z : ℂ, |z.im - 1 / 2| < h → AnalyticAt ℂ A z) →
        (∀ z : ℂ, edgeV x / 2 ≤ z.re → |z.im - 1 / 2| ≤ saddleU₀ δ C₃ M M' x → AnalyticAt ℂ A z) →
        GrowthHyp δ C₃ M M' K x ud A →
        Integrable (fun v : ℝ => saddleIntegrand Φ₀ x n A ((v : ℂ) + Complex.I / 2)) →
        Tendsto (fun R : ℝ => ∫ t in (1 / 2 - saddleU₀ δ C₃ M M' x : ℝ)..(1 / 2),
          saddleIntegrand Φ₀ x n A ((R : ℂ) + (t : ℂ) * Complex.I)) atTop (𝓝 0) →
        (∀ v : ℝ, saddleIntegrand Φ₀ x n A ((-v : ℂ) + Complex.I / 2) =
          starRingEnd ℂ (saddleIntegrand Φ₀ x n A ((v : ℂ) + Complex.I / 2))) →
        Convex ℝ S → bX x ∈ S →
        (∀ r : ℝ, |r| ≤ saddleLength δ C₃ M M' x →
          bX x + (r : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) ∈ S) →
        LocalAmp S M M' A →
        let k : ℝ := 4 * Real.pi * n * x / 3
        let Θ : ℝ := n * (Φ₀ (bX x)).im + k * edgeV x - Real.pi / 2 + Complex.arg (A (bX x))
        ∃ err : ℝ,
          |err| ≤ C / (n * mX x ^ 3) +
            K * (2 * (Real.exp (-(Real.pi / 2 * n * ud * slopeX x) * saddleU₀ δ C₃ M M' x) /
                (Real.pi / 2 * n * ud * slopeX x)) + saddleU₀ δ C₃ M M' x *
                Real.exp (-(Real.pi / 2 * n * ud * slopeX x) * saddleU₀ δ C₃ M M' x) +
              Real.exp (-(1 / 2 * n * alphaX x * saddleU₀ δ C₃ M M' x) * saddleU₀ δ C₃ M M' x) /
                (1 / 2 * n * alphaX x * saddleU₀ δ C₃ M M' x)) /
              √(2 * Real.pi / (n * alphaX x)) ∧
          edgeIntegral Φ₀ x n A =
            ((2 * ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) * (Real.cos Θ + err) : ℝ) : ℂ) := by
  obtain ⟨N_loc, C_loc, hN_loc, hC_loc, hloc⟩ := localPosIntegral_asymp_S hδ hC₃ hC₄ hM hM'
  refine ⟨N_loc, C_loc, hN_loc, hC_loc, fun {Φ₀ x n K ud h A S} hx hn hnm hΦ hud hudu hudh hhδ
    hlarge hdip hright hG hint hvert hrefl hSc hbS hdiag hA => ?_⟩
  intro k Θ
  set u₀ := saddleU₀ δ C₃ M M' x with hu₀
  set f := saddleIntegrand Φ₀ x n A with hf
  have hu₀pos : 0 < u₀ := saddleU₀_pos hδ hx
  have hu₀δ : u₀ ≤ δ := saddleU₀_le_delta hδ hx
  have hvx : 0 < edgeV x := edgeV_pos hx
  have hu₀v : u₀ ≤ edgeV x / 2 := saddleU₀_le_edgeV_half hδ hx
  have hα : 0 < alphaX x := alphaX_pos hx
  have hs_pos : 0 < slopeX x := slopeX_pos hx
  have hm_pos : 0 < mX x := mX_pos hx
  have hfdip : ∀ z : ℂ, |z.im - 1 / 2| < h → AnalyticAt ℂ f z := fun z hz =>
    analyticAt_saddleIntegrand hΦ (hz.le.trans hhδ) (hdip z hz)
  have hfright : ∀ z : ℂ, edgeV x / 2 ≤ z.re → |z.im - 1 / 2| ≤ u₀ → AnalyticAt ℂ f z :=
    fun z h1 h2 => analyticAt_saddleIntegrand hΦ (h2.trans hu₀δ) (hright z h1 h2)
  -- the pieces
  set Ad : ℝ := Real.pi / 2 * n * ud * slopeX x with hAd
  set Ao : ℝ := 1 / 2 * n * alphaX x * u₀ with hAo
  have hAd_pos : 0 < Ad := by positivity
  have hAo_pos : 0 < Ao := by positivity
  have hKA : 0 ≤ K * ‖A (bX x)‖ := by
    have := hG (bX x) (by simp [bX, hvx.le]) (by simp [bX]; exact hu₀pos.le) (Or.inr (by simp [bX]; linarith))
    have hK : 0 ≤ K * ‖A (bX x)‖ * Real.exp (M * ‖bX x - bX x‖) := (norm_nonneg _).trans this
    simpa using hK
  have hlargeo : 8 * M ≤ n * u₀ * mX x := by
    have := mul_le_mul_of_nonneg_left hudu (by positivity : 0 ≤ n * mX x)
    nlinarith [this]
  -- integrability of the lower ray
  have hOutInt : IntegrableOn (fun v : ℝ => f ((v : ℂ) + Complex.I * ((1 / 2 - u₀ : ℝ) : ℂ)))
      (Ioi (edgeV x + u₀)) := by
    have hexp : IntegrableOn (fun v : ℝ => K * ‖A (bX x)‖ * Real.exp (-Ao * (v - edgeV x)))
        (Ioi (edgeV x + u₀)) := by
      have h1 := (integrableOn_exp_mul_Ioi (a := -Ao) (by linarith) (edgeV x + u₀)).const_mul
        (K * ‖A (bX x)‖ * Real.exp (Ao * edgeV x))
      refine IntegrableOn.congr_fun h1 (fun v _ => ?_) measurableSet_Ioi
      show _ = _
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    refine Integrable.mono' hexp ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro v hv
      have hz := hfright ((v : ℂ) + Complex.I * ((1 / 2 - u₀ : ℝ) : ℂ))
        (by simp; linarith [mem_Ioi.mp hv]) (by simp [abs_of_pos hu₀pos])
      have hc : Continuous fun v : ℝ => (v : ℂ) + Complex.I * ((1 / 2 - u₀ : ℝ) : ℂ) := by fun_prop
      exact (ContinuousAt.comp (f := fun v : ℝ => (v : ℂ) + Complex.I * ((1 / 2 - u₀ : ℝ) : ℂ))
        hz.continuousAt hc.continuousAt).continuousWithinAt
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
      exact out_point (ud := ud) hδ hC₃ hM hx hn hΦ hG hlargeo (le_of_lt hv)
  have hOutT := intervalIntegral_tendsto_integral_Ioi (edgeV x + u₀) hOutInt tendsto_id
  have hEdgeT := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint.integrableOn tendsto_id
  set V0 := Complex.I * ∫ t in (1 / 2 : ℝ)..(1 / 2 + ud), f (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) with hV0
  set Hd := ∫ v in (0 : ℝ)..(edgeV x / 2), f ((v : ℂ) + Complex.I * ((1 / 2 + ud : ℝ) : ℂ)) with hHd
  set V1 := Complex.I * ∫ t in (1 / 2 + ud : ℝ)..(1 / 2 + u₀), f (((edgeV x / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) with hV1
  set Hu := ∫ v in (edgeV x / 2)..(edgeV x - u₀), f ((v : ℂ) + Complex.I * ((1 / 2 + u₀ : ℝ) : ℂ)) with hHu
  set Loc := localPosIntegral Φ₀ x n δ C₃ M M' A with hLoc
  set OutInf := ∫ v in Ioi (edgeV x + u₀), f ((v : ℂ) + Complex.I * ((1 / 2 - u₀ : ℝ) : ℂ)) with hOutInf
  have hcont : ∀ R : ℝ, edgeV x + u₀ ≤ R →
      (∫ v in (0 : ℝ)..R, f ((v : ℂ) + Complex.I / 2)) =
        V0 + Hd + V1 + Hu + Loc +
          (∫ v in (edgeV x + u₀)..R, f ((v : ℂ) + Complex.I * ((1 / 2 - u₀ : ℝ) : ℂ))) +
          Complex.I * ∫ t in (1 / 2 - u₀ : ℝ)..(1 / 2), f ((R : ℂ) + (t : ℂ) * Complex.I) := by
    intro R hR
    have := contour_identity (f := f) (ud := ud) (u₀ := u₀) (v₁ := edgeV x / 2) (vx := edgeV x) (R := R)
      hud (hudu) (by positivity) (by linarith) hu₀pos hR
      (fun z h1 h2 h3 h4 => hfdip z (by rw [abs_lt]; constructor <;> linarith))
      (fun z h1 h2 h3 h4 => hfright z h1 (by rw [abs_le]; constructor <;> linarith))
    rw [this]
    have hLoc' : Loc = ∫ r in (-(√2 * u₀))..(√2 * u₀),
        f (((edgeV x : ℂ) + Complex.I / 2) + (r : ℂ) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))) *
          Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) := by
      simp only [hLoc, localPosIntegral, saddleLength_eq, bX]
      rfl
    rw [hLoc']
  -- limit R → ∞
  have hAx_ne : A (bX x) ≠ 0 := hA.nonzero (bX x) hbS
  have hNorm_pos : 0 < ‖A (bX x)‖ := norm_pos_iff.mpr hAx_ne
  have hsq_pos : 0 < √(2 * Real.pi / (n * alphaX x)) := Real.sqrt_pos.mpr (by positivity)
  set J := ∫ v in Ioi (0 : ℝ), f ((v : ℂ) + Complex.I / 2) with hJ
  have hRHS : Tendsto (fun R : ℝ => V0 + Hd + V1 + Hu + Loc +
        (∫ v in (edgeV x + u₀)..R, f ((v : ℂ) + Complex.I * ((1 / 2 - u₀ : ℝ) : ℂ))) +
        Complex.I * ∫ t in (1 / 2 - u₀ : ℝ)..(1 / 2), f ((R : ℂ) + (t : ℂ) * Complex.I)) atTop
      (𝓝 (V0 + Hd + V1 + Hu + Loc + OutInf + Complex.I * 0)) :=
    (tendsto_const_nhds.add hOutT).add (hvert.const_mul Complex.I)
  have hLHS : Tendsto (fun R : ℝ => ∫ v in (0 : ℝ)..R, f ((v : ℂ) + Complex.I / 2)) atTop (𝓝 J) := hEdgeT
  have hJeq : J = V0 + Hd + V1 + Hu + Loc + OutInf := by
    have h1 : Tendsto (fun R : ℝ => ∫ v in (0 : ℝ)..R, f ((v : ℂ) + Complex.I / 2)) atTop
        (𝓝 (V0 + Hd + V1 + Hu + Loc + OutInf + Complex.I * 0)) :=
      hRHS.congr' (by
        filter_upwards [eventually_ge_atTop (edgeV x + u₀)] with R hR
        exact (hcont R hR).symm)
    have := tendsto_nhds_unique hLHS h1
    rw [this]; ring
  -- bounds
  have hV0re : V0.re = 0 := re_vert_axis (f := f) (h := h) (hud.trans hudh) hudh hfdip hrefl hud.le
  have hHd : ‖Hd‖ ≤ K * ‖A (bX x)‖ * (Real.exp (-Ad * u₀) / Ad) :=
    horiz_bound hδ hC₃ hM hx hn hΦ hG hud hlarge le_rfl hudu le_rfl (by positivity) (by linarith) (Or.inl le_rfl)
  have hHu : ‖Hu‖ ≤ K * ‖A (bX x)‖ * (Real.exp (-Ad * u₀) / Ad) :=
    horiz_bound hδ hC₃ hM hx hn hΦ hG hud hlarge hudu le_rfl (by positivity) (by linarith) le_rfl (Or.inr le_rfl)
  have hV1 : ‖V1‖ ≤ u₀ * (K * ‖A (bX x)‖ * Real.exp (-Ad * u₀)) :=
    vert_bound hδ hC₃ hM hx hn hΦ hG hud hlarge (by positivity) (by linarith) hudu le_rfl
  have hOut : ‖OutInf‖ ≤ K * ‖A (bX x)‖ * (Real.exp (-Ao * u₀) / Ao) := by
    refine le_of_tendsto hOutT.norm ?_
    filter_upwards [eventually_ge_atTop (edgeV x + u₀)] with R hR
    exact out_bound hδ hC₃ hM hx hn hΦ hG hlargeo hR
  -- final algebra
  set P : ℝ := ‖A (bX x)‖ * √(2 * Real.pi / (n * alphaX x)) with hP
  have hP_pos : 0 < P := mul_pos hNorm_pos hsq_pos
  have hS₀ := saddle_prefactor_polar (A := A) (n := n) (x := x) hΦ
  have hS₀_re : ((Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * A (bX x) *
      Complex.exp ((n : ℂ) * phiX Φ₀ x (bX x)) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))) *
        (√(2 * Real.pi / (n * alphaX x)) : ℂ)).re = P * Real.cos Θ := by
    rw [hS₀]
    have heq : ((‖A (bX x)‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (Θ : ℂ)) *
          (√(2 * Real.pi / (n * alphaX x)) : ℂ) =
        (P : ℂ) * Complex.exp (((Θ : ℝ) : ℂ) * Complex.I) := by
      dsimp [P]; push_cast; rw [mul_comm Complex.I (Θ : ℂ)]; ring
    rw [heq, Complex.exp_ofReal_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hlocb := hloc hx hn hnm hΦ hSc hbS hdiag hA
  set S₀r : ℂ := (Complex.exp (-Complex.I * (Real.pi / 4 : ℂ)) * A (bX x) *
      Complex.exp ((n : ℂ) * phiX Φ₀ x (bX x)) * Complex.exp (-Complex.I * (Real.pi / 4 : ℂ))) *
        (√(2 * Real.pi / (n * alphaX x)) : ℂ) with hS₀r
  have hre : J.re - P * Real.cos Θ =
      (Hd + V1 + Hu + OutInf + (Loc - S₀r)).re := by
    rw [hJeq, ← hS₀_re]
    simp only [Complex.add_re, Complex.sub_re]
    rw [hV0re]; ring
  have hb : |J.re - P * Real.cos Θ| ≤
      P * (C_loc / (n * mX x ^ 3)) + K * ‖A (bX x)‖ * (2 * (Real.exp (-Ad * u₀) / Ad) +
        u₀ * Real.exp (-Ad * u₀) + Real.exp (-Ao * u₀) / Ao) := by
    rw [hre]
    refine (Complex.abs_re_le_norm _).trans ?_
    calc ‖Hd + V1 + Hu + OutInf + (Loc - S₀r)‖
        ≤ ‖Hd‖ + ‖V1‖ + ‖Hu‖ + ‖OutInf‖ + ‖Loc - S₀r‖ := by
          refine (norm_add_le _ _).trans ?_
          refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
          refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
          exact add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by
          have h1 : ‖Loc - S₀r‖ ≤ P * (C_loc / (n * mX x ^ 3)) := hlocb
          nlinarith [hHd, hHu, hV1, hOut, h1]
  have hedge : edgeIntegral Φ₀ x n A = ((2 * J.re : ℝ) : ℂ) :=
    edgeIntegral_eq_two_re hint hrefl
  refine ⟨(J.re - P * Real.cos Θ) / P, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos]
    refine hb.trans (le_of_eq ?_)
    dsimp [P]
    field_simp
  · rw [hedge]
    congr 1
    have herr : P * (Real.cos Θ + (J.re - P * Real.cos Θ) / P) = J.re := by
      field_simp; ring
    calc 2 * J.re = 2 * (P * (Real.cos Θ + (J.re - P * Real.cos Θ) / P)) := by rw [herr]
      _ = _ := by dsimp [P]; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE3.slit_two_saddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.UpperE3.slit_two_saddle

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
