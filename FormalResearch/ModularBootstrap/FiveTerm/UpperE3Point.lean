module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Phase
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Rep

/-!
# Pointwise form of the Region-II descent (`E3`, `cts:SDV-upper`, first clause)

For one `x > ξ_*`: the descent output `edgeIntegral = 2‖A(b_x)‖ √(2π/(c'α_x)) (cos Ψ + err)` and the conjugated Hankel
representation give `ĥ_0 e^{c'L} = hankelAmp · (cos(2π M_c + π/2 + Δφ_δ + θ) + e)` with `θ = Im F(b_x) + arg (1 + ε_H(k b_x))`
and `|e| ≤ 1/(2k) + |err|`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.Upper.Hankel
  FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Comb

lemma edgeF'_edgeV_pos {x : ℝ} (hx : xiStar < x) : 0 < edgeF' (edgeV x) := by
  obtain ⟨hy, -, h3⟩ := edge_data hx
  rw [h3]
  have := hy.1
  positivity

/-- `‖A(b_x)‖ = ‖F_δ(ζ)‖ ‖b_x‖^{1/2} ‖1 + ε_H(k b_x)‖` when `Re F(b_x) = 0`. -/
lemma norm_Aamp_bX {δ k : ℝ} {F : ℂ → ℂ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x : ℝ} (hx : xiStar < x)
    (hFre : (F (bX x)).re = 0) :
    ‖Aamp δ F k (bX x)‖ = ‖fDelta Gout δ (starRingEnd ℂ (wPt (yOfX x)))‖ * ‖bX x‖ ^ (1 / 2 : ℝ) *
      ‖1 + hankelEps ((k : ℂ) * bX x)‖ := by
  obtain ⟨hy, hv, -⟩ := edge_data hx
  have hb : bX x = (vOf (yOfX x) : ℂ) + Complex.I / 2 := by simp [bX, hv]
  rw [hb, Aamp_edge_eq hδ0 hδ1 hy, norm_mul, norm_mul, norm_mul, bracket_norm hy]
  have hF1 : ‖Complex.exp (F ((vOf (yOfX x) : ℂ) + Complex.I / 2))‖ = 1 := by
    rw [Complex.norm_exp]
    rw [hb] at hFre
    rw [hFre, Real.exp_zero]
  rw [hF1]
  unfold fDelta
  rw [norm_mul]
  ring

/-- `hankelAmp` through `bX`. -/
lemma hankelAmp_eq {δ x : ℝ} (hx : xiStar < x) :
    hankelAmp δ x = 2 * ‖fDelta Gout δ (starRingEnd ℂ (wPt (yOfX x)))‖ *
      (‖bX x‖ / (x * edgeF' (edgeV x))) ^ (1 / 2 : ℝ) := by
  unfold hankelAmp
  rw [bx_eq_bX hx, (edge_data hx).2.1]

/-- The prefactor identity: `√(2c/(3x)) · (2 ‖A‖ √(2π/(c α_x))) = 2 ‖A‖ / √(x F'(v_x))`. -/
lemma prefactor_eq {c x a : ℝ} (hx : xiStar < x) (hc : 0 < c) :
    Real.sqrt (2 * c / (3 * x)) * (2 * a * √(2 * π / (c * alphaX x))) =
      2 * a / √(x * edgeF' (edgeV x)) := by
  have hx0 : 0 < x := lt_trans xiStar_pos hx
  have hF := edgeF'_edgeV_pos hx
  unfold alphaX
  have hpi := Real.pi_pos
  rw [mul_left_comm, ← Real.sqrt_mul (by positivity)]
  have : 2 * c / (3 * x) * (2 * π / (c * (4 * π / 3 * edgeF' (edgeV x)))) = 1 / (x * edgeF' (edgeV x)) := by
    field_simp
    ring
  rw [this, Real.sqrt_div (by norm_num), Real.sqrt_one]
  ring

lemma cos_eq_of_exp_eq {a b : ℝ} (h : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) :
    Real.cos a = Real.cos b := by
  have := congrArg Complex.re h
  rwa [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at this

/-- The saddle phase on the edge: `c' Im Φ_0(b_x) + k v_x = 2π c' N(x)` (`k = 4π c' x/3`). -/
lemma saddle_phase {C₃ C₄ c x : ℝ} (hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke) (hx : xiStar < x) :
    c * (edgePhi0Blaschke (bX x)).im + (4 * π * c * x / 3) * edgeV x = 2 * π * c * cumulN x := by
  have h := phiX_edge hΦ (by norm_num) x (edgeV x)
  have hb : ((edgeV x : ℂ) + Complex.I / 2) = bX x := rfl
  rw [hb] at h
  have him := congrArg Complex.im h
  have hbv : bX x - Complex.I / 2 = ((edgeV x : ℝ) : ℂ) := by simp [bX]
  have hpx : phiX edgePhi0Blaschke x (bX x) = edgePhi0Blaschke (bX x) +
      (((4 * π / 3 * x * edgeV x : ℝ) : ℂ)) * Complex.I := by
    unfold phiX
    rw [hbv]
    push_cast
    ring
  rw [hpx] at him
  have hd := phiDual_eq (x' := x) (edgeV_pos hx).le
  rw [edgeF_edgeV hx] at hd
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_add, Complex.neg_im] at him
  have hd' : phiDual (edgeV x) x = -(2 * π * cumulN x) := by rw [hd]; ring
  rw [hd'] at him
  have : (edgePhi0Blaschke (bX x)).im + 4 * π / 3 * x * edgeV x = 2 * π * cumulN x := by
    linarith
  calc c * (edgePhi0Blaschke (bX x)).im + 4 * π * c * x / 3 * edgeV x
      = c * ((edgePhi0Blaschke (bX x)).im + 4 * π / 3 * x * edgeV x) := by ring
    _ = 2 * π * c * cumulN x := by rw [this]; ring

/-- The correction `θ(x) = Im F(b_x) + arg (1 + ε_H(k b_x))` of the phase. -/
noncomputable def thetaPh (F : ℂ → ℂ) (c x : ℝ) : ℝ :=
  (F (bX x)).im + Complex.arg (1 + hankelEps (((4 * π * c * x / 3 : ℝ) : ℂ) * bX x))

/-- **Pointwise Region-II descent.** -/
theorem clause1_point {δ c x r err H : ℝ} {F : ℂ → ℂ} {C₃ C₄ : ℝ}
    (hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) (hx : xiStar < x) (hc : 0 < c) (hk1 : 1 ≤ 4 * π * c * x / 3)
    (hFre : (F (bX x)).re = 0)
    (hH : -H = Real.sqrt (2 * c / (3 * x)) * r)
    (hr : r = 2 * ‖Aamp δ F (4 * π * c * x / 3) (bX x)‖ * √(2 * π / (c * alphaX x)) *
      (Real.cos (c * (edgePhi0Blaschke (bX x)).im + (4 * π * c * x / 3) * edgeV x - π / 2 +
        Complex.arg (Aamp δ F (4 * π * c * x / 3) (bX x))) + err)) :
    ∃ e : ℝ, |e| ≤ 1 / (2 * (4 * π * c * x / 3)) + |err| ∧
      H = hankelAmp δ x * (Real.cos (2 * π * (c * cumulN x + OuterStrip.dphi δ x / (2 * π)) + π / 2 + DphiPh δ x +
        thetaPh F c x) + e) := by
  set k : ℝ := 4 * π * c * x / 3 with hkdef
  have hk0 : 0 < k := by linarith
  set A := Aamp δ F k (bX x) with hAdef
  set ε := hankelEps ((k : ℂ) * bX x) with hεdef
  set η := ‖1 + ε‖ with hηdef
  have hb : bX x = (edgeV x : ℂ) + Complex.I / 2 := rfl
  have hε := norm_hankelEps_edge_le hk0 (edgeV x)
  rw [← hb] at hε
  have hη1 : η ≤ 1 := hε.2
  have hη2 : 1 - 1 / (2 * k) ≤ η := by
    have := norm_sub_norm_le (1 : ℂ) (-ε)
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith [hε.1]
  have hnorm := norm_Aamp_bX (k := k) (F := F) hδ0 (by linarith) hx hFre
  rw [← hεdef, ← hηdef] at hnorm
  have hpref := prefactor_eq (a := ‖A‖) hx hc
  have hF := edgeF'_edgeV_pos hx
  have hsq : 0 < √(x * edgeF' (edgeV x)) := Real.sqrt_pos.mpr (mul_pos (lt_trans xiStar_pos hx) hF)
  have hAmp := hankelAmp_eq (δ := δ) hx
  -- the amplitude identity
  have hprod : Real.sqrt (2 * c / (3 * x)) * (2 * ‖A‖ * √(2 * π / (c * alphaX x))) = η * hankelAmp δ x := by
    rw [hpref, hnorm, hAmp, Real.div_rpow (norm_nonneg _) (mul_pos (lt_trans xiStar_pos hx) hF).le,
      ← Real.sqrt_eq_rpow (x * edgeF' (edgeV x))]
    field_simp
  -- the phase identity
  have hsat := saddle_phase (c := c) hΦ hx
  have hph : Real.cos (c * (edgePhi0Blaschke (bX x)).im + k * edgeV x - π / 2 + Complex.arg A) =
      -Real.cos (2 * π * (c * cumulN x + OuterStrip.dphi δ x / (2 * π)) + π / 2 + DphiPh δ x + thetaPh F c x) := by
    have e1 : c * (edgePhi0Blaschke (bX x)).im + k * edgeV x - π / 2 + Complex.arg A =
        (2 * π * c * cumulN x + Complex.arg A) - π / 2 := by rw [← hsat]; ring
    rw [e1, Real.cos_sub_pi_div_two]
    have e2 : Real.cos (2 * π * (c * cumulN x + OuterStrip.dphi δ x / (2 * π)) + π / 2 + DphiPh δ x + thetaPh F c x) =
        Real.cos ((2 * π * c * cumulN x + Complex.arg A) + π / 2) := by
      apply cos_eq_of_exp_eq
      have hA := exp_arg_Aamp (F := F) hδ0 (by linarith) (by linarith : 1 ≤ k) hx
      rw [← hAdef] at hA
      have hth : thetaOut (yOfX x) = thetaOutX x := thetaOut_yOfX hx
      have hdphi : OuterStrip.dphi δ x = -thetaOut (yOfX x) + (1 / 2 : ℝ) * (Real.arctan ((1 - δ) * yOfX x) - Real.arctan (yOfX x)) := by
        unfold OuterStrip.dphi; rw [hth]
      have e3 : ((2 * π * c * cumulN x + Complex.arg A) + π / 2 : ℝ) =
          (2 * π * c * cumulN x + π / 2 : ℝ) + Complex.arg A := by ring
      have e4 : (2 * π * (c * cumulN x + OuterStrip.dphi δ x / (2 * π)) + π / 2 + DphiPh δ x + thetaPh F c x : ℝ) =
          (2 * π * c * cumulN x + π / 2 : ℝ) + (-thetaOut (yOfX x) + (1 / 2 : ℝ) * (Real.arctan ((1 - δ) * yOfX x) -
            Real.arctan (yOfX x)) + DphiPh δ x + (F (bX x)).im + Complex.arg (1 + hankelEps ((k : ℂ) * bX x))) := by
        have hθ : thetaPh F c x = (F (bX x)).im + Complex.arg (1 + hankelEps ((k : ℂ) * bX x)) := rfl
        rw [hθ, mul_add, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0), hdphi]
        ring
      rw [show (((2 * π * c * cumulN x + Complex.arg A) + π / 2 : ℝ) : ℂ) =
        ((2 * π * c * cumulN x + π / 2 : ℝ) : ℂ) + (Complex.arg A : ℂ) by push_cast; ring,
        show ((2 * π * (c * cumulN x + OuterStrip.dphi δ x / (2 * π)) + π / 2 + DphiPh δ x + thetaPh F c x : ℝ) : ℂ) =
          ((2 * π * c * cumulN x + π / 2 : ℝ) : ℂ) + ((-thetaOut (yOfX x) + (1 / 2 : ℝ) * (Real.arctan ((1 - δ) * yOfX x) -
            Real.arctan (yOfX x)) + DphiPh δ x + (F (bX x)).im + Complex.arg (1 + hankelEps ((k : ℂ) * bX x)) : ℝ) : ℂ) by
          rw [← Complex.ofReal_add, ← e4],
        add_mul, add_mul, Complex.exp_add, Complex.exp_add, hA]
    rw [e2, Real.cos_add_pi_div_two]
    ring
  set T : ℝ := 2 * π * (c * cumulN x + OuterStrip.dphi δ x / (2 * π)) + π / 2 + DphiPh δ x + thetaPh F c x with hT
  have hcosT := Real.abs_cos_le_one T
  refine ⟨(η - 1) * Real.cos T - η * err, ?_, ?_⟩
  · have h1 : |(η - 1) * Real.cos T| ≤ 1 / (2 * k) := by
      rw [abs_mul]
      have : |η - 1| ≤ 1 / (2 * k) := by rw [abs_of_nonpos (by linarith)]; linarith
      calc |η - 1| * |Real.cos T| ≤ |η - 1| * 1 := by gcongr
        _ ≤ _ := by linarith
    have h2 : |η * err| ≤ |err| := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      calc η * |err| ≤ 1 * |err| := by gcongr
        _ = |err| := one_mul _
    calc |(η - 1) * Real.cos T - η * err| ≤ |(η - 1) * Real.cos T| + |η * err| := abs_sub _ _
      _ ≤ _ := by linarith
  · have hr' : -H = η * hankelAmp δ x * (-Real.cos T + err) := by
      rw [hH, hr, hph, ← hprod]; ring
    linear_combination (-1 : ℝ) * hr'

/-! ### General-weight pointwise descent (`D : UpperDatum`) -/

lemma thetaOutOf_yOfX (D : OuterStripDatum) {x : ℝ} (hx : xiStar < x) :
    D.thetaOut (yOfX x) = D.thetaOutX x := by
  unfold OuterStripDatum.thetaOut OuterStripDatum.thetaOutX
  rw [yOfX_eq hx]
  congr 1
  unfold tt
  rw [Real.artanh_tanh]
  field_simp

/-- `‖AampOf D δ F k (b_x)‖ = ‖fDelta D.Gout δ ζ‖ ‖b_x‖^{w-1} ‖b_x‖^{1/2} ‖1 + ε_{w-1}(k b_x)‖`
when `Re F(b_x) = 0`. -/
lemma norm_AampOf_bX (D : UpperDatum) {δ k : ℝ} {F : ℂ → ℂ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x : ℝ}
    (hx : xiStar < x) (hFre : (F (bX x)).re = 0) :
    ‖AampOf D δ F k (bX x)‖ =
      ‖fDelta D.Gout δ (starRingEnd ℂ (wPt (yOfX x)))‖ * ‖bX x‖ ^ (D.prob.w - 1) *
        ‖bX x‖ ^ (1 / 2 : ℝ) * ‖ampF4Ord (D.prob.w - 1) k (bX x)‖ := by
  obtain ⟨hy, hv, -⟩ := edge_data hx
  have hb : bX x = (vOf (yOfX x) : ℂ) + Complex.I / 2 := by simp [bX, hv]
  rw [hb, AampOf_edge_eq D hδ0 hδ1 hy, norm_mul, norm_mul, norm_mul, bracket_normOf D hy]
  have hF1 : ‖Complex.exp (F ((vOf (yOfX x) : ℂ) + Complex.I / 2))‖ = 1 := by
    rw [Complex.norm_exp]; rw [hb] at hFre; rw [hFre, Real.exp_zero]
  rw [hF1]
  unfold fDelta
  rw [norm_mul]
  ring

/-- `hankelAmpOf D` through `bX`. -/
lemma hankelAmpOf_eq (D : UpperDatum) {δ x : ℝ} (hx : xiStar < x) :
    hankelAmpOf D δ x = 2 * ‖fDelta D.Gout δ (starRingEnd ℂ (wPt (yOfX x)))‖ *
      (‖bX x‖ / x) ^ (D.prob.w - 1) * (‖bX x‖ / (x * edgeF' (edgeV x))) ^ (1 / 2 : ℝ) := by
  unfold hankelAmpOf
  rw [bx_eq_bX hx, (edge_data hx).2.1]

/-- General-weight phase correction `θ_p(x) = Im F(b_x) + arg (1 + ε_p(k b_x))`. -/
noncomputable def thetaPhOf (p : ℕ) (F : ℂ → ℂ) (c x : ℝ) : ℝ :=
  (F (bX x)).im + Complex.arg (ampF4Ord p (4 * π * c * x / 3) (bX x))

/-- **General-weight pointwise Region-II descent** (`cts:SDV-upper`, `ctu:upper-transfer`). -/
theorem clause1_pointOf (D : UpperDatum) {δ c x r err H Cε : ℝ} {F : ℂ → ℂ} {C₃ C₄ : ℝ}
    (hΦ : EdgePhaseData (1 / 32) C₃ C₄ edgePhi0Blaschke)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) (hx : xiStar < x) (hc : 0 < c) (_hCε : 0 ≤ Cε)
    (hε_le : ‖hankelEpsOrd (D.prob.w - 1) (((4 * π * c * x / 3 : ℝ) : ℂ) * bX x)‖ ≤
      Cε / (4 * π * c * x / 3))
    (hε_half : ‖hankelEpsOrd (D.prob.w - 1) (((4 * π * c * x / 3 : ℝ) : ℂ) * bX x)‖ ≤ 1 / 2)
    (hFre : (F (bX x)).re = 0)
    (hH : -H = (Real.sqrt (2 * c / (3 * x)) / x ^ (D.prob.w - 1)) * r)
    (hr : r = 2 * ‖AampOf D δ F (4 * π * c * x / 3) (bX x)‖ * √(2 * π / (c * alphaX x)) *
      (Real.cos (c * (edgePhi0Blaschke (bX x)).im + (4 * π * c * x / 3) * edgeV x - π / 2 +
        Complex.arg (AampOf D δ F (4 * π * c * x / 3) (bX x))) + err)) :
    ∃ e : ℝ, |e| ≤ Cε / (4 * π * c * x / 3) + (3 / 2) * |err| ∧
      H = hankelAmpOf D δ x *
        (Real.cos (2 * π * (c * cumulN x + D.dphi δ x / (2 * π)) + π / 2 + DphiPh δ x +
          thetaPhOf (D.prob.w - 1) F c x) + e) := by
  set p : ℕ := D.prob.w - 1 with hp
  set k : ℝ := 4 * π * c * x / 3 with hkdef
  have hx0 : 0 < x := lt_trans xiStar_pos hx
  have hk0 : 0 < k := by dsimp [k]; positivity
  set A := AampOf D δ F k (bX x) with hAdef
  set ε := hankelEpsOrd p ((k : ℂ) * bX x) with hεdef
  set η := ‖1 + ε‖ with hηdef
  have hη_ge : 1 / 2 ≤ η := by
    have := norm_sub_norm_le (1 : ℂ) (-ε)
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have hη_le : η ≤ 3 / 2 := by
    have := norm_add_le (1 : ℂ) ε
    rw [norm_one] at this
    linarith
  have hη_diff : |η - 1| ≤ ‖ε‖ := by
    rw [hηdef]
    have h1 := abs_norm_sub_norm_le (1 + ε) (1 : ℂ)
    rw [add_sub_cancel_left, norm_one] at h1
    exact h1
  have hO : ampF4Ord p k (bX x) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hη_ge)
  have hnorm := norm_AampOf_bX D (k := k) (F := F) hδ0 (by linarith) hx hFre
  change ‖A‖ = ‖fDelta D.Gout δ (starRingEnd ℂ (wPt (yOfX x)))‖ * ‖bX x‖ ^ p *
      ‖bX x‖ ^ (1 / 2 : ℝ) * η at hnorm
  have hpref := prefactor_eq (a := ‖A‖) hx hc
  have hF := edgeF'_edgeV_pos hx
  have hsq : 0 < √(x * edgeF' (edgeV x)) := Real.sqrt_pos.mpr (mul_pos hx0 hF)
  have hAmp := hankelAmpOf_eq D (δ := δ) hx
  have hprod : (Real.sqrt (2 * c / (3 * x)) / x ^ p) * (2 * ‖A‖ * √(2 * π / (c * alphaX x))) =
      η * hankelAmpOf D δ x := by
    rw [div_mul_eq_mul_div, hpref, hnorm, hAmp,
      Real.div_rpow (norm_nonneg _) (mul_pos hx0 hF).le,
      ← Real.sqrt_eq_rpow (x * edgeF' (edgeV x)), div_pow, ← hp]
    field_simp
  have hsat := saddle_phase (c := c) hΦ hx
  have hph : Real.cos (c * (edgePhi0Blaschke (bX x)).im + k * edgeV x - π / 2 + Complex.arg A) =
      -Real.cos (2 * π * (c * cumulN x + D.dphi δ x / (2 * π)) + π / 2 + DphiPh δ x + thetaPhOf p F c x) := by
    have e1 : c * (edgePhi0Blaschke (bX x)).im + k * edgeV x - π / 2 + Complex.arg A =
        (2 * π * c * cumulN x + Complex.arg A) - π / 2 := by rw [← hsat]; ring
    rw [e1, Real.cos_sub_pi_div_two]
    have e2 : Real.cos (2 * π * (c * cumulN x + D.dphi δ x / (2 * π)) + π / 2 + DphiPh δ x + thetaPhOf p F c x) =
        Real.cos ((2 * π * c * cumulN x + Complex.arg A) + π / 2) := by
      apply cos_eq_of_exp_eq
      have hA := exp_arg_AampOf D (F := F) hδ0 (by linarith) hx hO
      rw [← hAdef] at hA
      have hth : D.thetaOut (yOfX x) = D.thetaOutX x := thetaOutOf_yOfX D.toOuterStripDatum hx
      have hdphi : D.dphi δ x = -D.thetaOut (yOfX x) +
          (1 / 2 : ℝ) * (Real.arctan ((1 - δ) * yOfX x) - Real.arctan (yOfX x)) := by
        unfold OuterStripDatum.dphi; rw [hth]
      have e4 : (2 * π * (c * cumulN x + D.dphi δ x / (2 * π)) + π / 2 + DphiPh δ x + thetaPhOf p F c x : ℝ) =
          (2 * π * c * cumulN x + π / 2 : ℝ) +
          (-D.thetaOut (yOfX x) + (1 / 2 : ℝ) * (Real.arctan ((1 - δ) * yOfX x) - Real.arctan (yOfX x)) +
            DphiPh δ x + (F (bX x)).im + Complex.arg (ampF4Ord p k (bX x))) := by
        have hθ : thetaPhOf p F c x = (F (bX x)).im + Complex.arg (ampF4Ord p k (bX x)) := rfl
        rw [hθ, mul_add, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0), hdphi]; ring
      rw [show (((2 * π * c * cumulN x + Complex.arg A) + π / 2 : ℝ) : ℂ) =
          ((2 * π * c * cumulN x + π / 2 : ℝ) : ℂ) + (Complex.arg A : ℂ) by push_cast; ring,
        show ((2 * π * (c * cumulN x + D.dphi δ x / (2 * π)) + π / 2 + DphiPh δ x + thetaPhOf p F c x : ℝ) : ℂ) =
          ((2 * π * c * cumulN x + π / 2 : ℝ) : ℂ) +
            ((-D.thetaOut (yOfX x) + (1 / 2 : ℝ) * (Real.arctan ((1 - δ) * yOfX x) - Real.arctan (yOfX x)) +
              DphiPh δ x + (F (bX x)).im + Complex.arg (ampF4Ord p k (bX x)) : ℝ) : ℂ) by
          rw [← Complex.ofReal_add, ← e4],
        add_mul, add_mul, Complex.exp_add, Complex.exp_add, hA]
    rw [e2, Real.cos_add_pi_div_two]
    ring
  set T : ℝ := 2 * π * (c * cumulN x + D.dphi δ x / (2 * π)) + π / 2 + DphiPh δ x + thetaPhOf p F c x with hT
  have hcosT := Real.abs_cos_le_one T
  refine ⟨(η - 1) * Real.cos T - η * err, ?_, ?_⟩
  · have h1 : |(η - 1) * Real.cos T| ≤ Cε / k := by
      rw [abs_mul]
      calc |η - 1| * |Real.cos T| ≤ |η - 1| * 1 := by gcongr
        _ = |η - 1| := mul_one _
        _ ≤ ‖ε‖ := hη_diff
        _ ≤ Cε / k := hε_le
    have h2 : |η * err| ≤ (3 / 2) * |err| := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      gcongr
    calc |(η - 1) * Real.cos T - η * err| ≤ |(η - 1) * Real.cos T| + |η * err| := abs_sub _ _
      _ ≤ Cε / k + (3 / 2) * |err| := add_le_add h1 h2
  · have hr' : -H = η * hankelAmpOf D δ x * (-Real.cos T + err) := by
      rw [hH, hr, hph, ← hprod]; ring
    linear_combination (-1 : ℝ) * hr'

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
