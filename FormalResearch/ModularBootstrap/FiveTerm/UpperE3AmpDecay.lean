module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE3Err

/-!
# Exponential decay of the Hankel amplitude (`E3`, integrability clause)

`hankelAmp δ x ≤ K δ^{-1/2} e^{-2πx}` for `x ≥ ξ_* + r`, from the exact identity `η · hankelAmp = 2‖A(b_x)‖/√(x F'(v_x))`
and the decay `‖A(b)‖ ≤ C δ^{-1/2} e^{-2π|Re b|}` of the amplitude on the edge.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE3

open FormalResearch.ModularBootstrap.Upper.Saddle FormalResearch.ModularBootstrap.Upper.Hankel
  FormalResearch.ModularBootstrap.FiveTerm
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
  FormalResearch.ModularBootstrap.Upper.Design FormalResearch.ModularBootstrap.Upper.Comb

/-- `v_x ≥ x - log 3/π`. -/
lemma edgeV_ge {x : ℝ} (hx : xiStar < x) : x - Real.log 3 / π ≤ edgeV x := by
  have hpi := Real.pi_pos
  have hv := edgeV_pos hx
  have h := edgeF_edgeV hx
  unfold edgeF at h
  set v := edgeV x
  have hc1 : 1 ≤ Real.cosh (π * v) := Real.one_le_cosh _
  have hce : Real.cosh (π * v) ≤ Real.exp (π * v) := by
    rw [Real.cosh_eq]
    have : Real.exp (-(π * v)) ≤ Real.exp (π * v) := Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have he1 : 1 ≤ Real.exp (π * v) := Real.one_le_exp (by nlinarith)
  have hs : √(Real.cosh (π * v) ^ 2 + 1) ≤ Real.cosh (π * v) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hlog : Real.arsinh (Real.cosh (π * v)) ≤ Real.log 3 + π * v := by
    rw [Real.arsinh]
    calc Real.log (Real.cosh (π * v) + √(1 + Real.cosh (π * v) ^ 2))
        ≤ Real.log (3 * Real.exp (π * v)) := by
          apply Real.log_le_log (by positivity)
          have : √(1 + Real.cosh (π * v) ^ 2) ≤ Real.cosh (π * v) + 1 := by
            rw [add_comm]; exact hs
          linarith
      _ = Real.log 3 + π * v := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hx' : x * π = Real.arsinh (Real.cosh (π * v)) := by rw [← h]; field_simp
  have : x * π ≤ Real.log 3 + π * v := by rw [hx']; exact hlog
  have h2 : x ≤ v + Real.log 3 / π := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hpi]
    nlinarith
  linarith

/-- **Decay of the Hankel amplitude**: `hankelAmp δ x ≤ K δ^{-1/2} e^{-2πx}` for `x ≥ ξ_* + r`. -/
lemma hankelAmp_le (r B : ℝ) (hr : 0 < r) :
    ∃ Kd : ℝ, 0 < Kd ∧ ∀ {δ x k : ℝ} {F : ℂ → ℂ}, 0 < δ → δ < 1 / 40 → xiStar + r ≤ x → 1 ≤ k →
      (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 → ‖F b‖ ≤ B) → (F (bX x)).re = 0 →
      hankelAmp δ x ≤ Kd * δ ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * π * x)) := by
  obtain ⟨c₀, hc₀, hdipall⟩ := norm_one_sub_one_sub_delta_zetaD_ge
  obtain ⟨K₀, hK₀pos, hK₀⟩ := norm_smoothAmp_le
  obtain ⟨cm, hcm, hmcube⟩ := sdv_uniform_mX_cubed
  set cr : ℝ := cm * min 1 (r ^ (3 / 2 : ℝ)) with hcrdef
  have hcr : 0 < cr := mul_pos hcm (lt_min one_pos (Real.rpow_pos_of_pos hr _))
  have hpi := Real.pi_pos
  have hξ := xiStar_pos
  set q : ℝ := xiStar * (3 * cr / (4 * π)) with hq
  have hq0 : 0 < q := by positivity
  refine ⟨4 * c₀ ^ (-(1 / 2 : ℝ)) * (K₀ * Real.exp B) * 9 / √q, by positivity, ?_⟩
  intro δ x k F hδ0 hδ1 hrx hk1 hFB hFre
  have hxs : xiStar < x := by linarith
  have hk0 : 0 < k := by linarith
  have hmX : cr ≤ mX x := mX_ge hr hcm.le hmcube hrx
  have hF' := edgeF'_edgeV_pos hxs
  have hα := alphaX_ge hmX
  have hα' : alphaX x = 4 * π / 3 * edgeF' (edgeV x) := rfl
  have hxF : q ≤ x * edgeF' (edgeV x) := by
    have h1 : 3 * cr / (4 * π) ≤ edgeF' (edgeV x) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc q = xiStar * (3 * cr / (4 * π)) := rfl
      _ ≤ x * edgeF' (edgeV x) := mul_le_mul (by linarith) h1 (by positivity) (by linarith)
  have hsq : √q ≤ √(x * edgeF' (edgeV x)) := Real.sqrt_le_sqrt hxF
  have hsqpos : 0 < √q := Real.sqrt_pos.mpr hq0
  -- modulus of the amplitude
  have hε := norm_hankelEps_edge_le hk0 (edgeV x)
  have hbX : bX x = (edgeV x : ℂ) + Complex.I / 2 := rfl
  rw [← hbX] at hε
  have hη : 1 / 2 ≤ ‖1 + hankelEps ((k : ℂ) * bX x)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(hankelEps ((k : ℂ) * bX x)))
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    have h2 : 1 / (2 * k) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith [hε.1]
  have hnorm := norm_Aamp_bX (k := k) (F := F) hδ0 (by linarith) hxs hFre
  have hAmp := hankelAmp_eq (δ := δ) hxs
  have hdip : ∀ b : ℂ, 7 / 16 < b.im → b.im ≤ 1 / 2 + etaDelta δ / 2 →
      c₀ * (min 1 ‖b - Complex.I / 2‖ + δ) ≤ ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b‖ :=
    fun b h1 h2 => hdipall δ hδ0 hδ1 b h1 h2
  have hAdec := norm_Aamp_decay hδ0 hδ1 hc₀ hdip hk0 hFB hK₀ (b := bX x) (by simp [bX]) (by simp [bX])
  have hre : |(bX x).re| = edgeV x := by
    have h : (bX x).re = edgeV x := by simp [bX]
    rw [h, abs_of_pos (edgeV_pos hxs)]
  rw [hre] at hAdec
  have hve : Real.exp (-(2 * π * edgeV x)) ≤ 9 * Real.exp (-(2 * π * x)) := by
    have h1 := edgeV_ge hxs
    have h2 : -(2 * π * edgeV x) ≤ -(2 * π * x) + 2 * Real.log 3 := by
      have : 2 * π * (x - Real.log 3 / π) ≤ 2 * π * edgeV x := by
        apply mul_le_mul_of_nonneg_left h1; positivity
      have e : 2 * π * (x - Real.log 3 / π) = 2 * π * x - 2 * Real.log 3 := by field_simp
      linarith
    calc Real.exp (-(2 * π * edgeV x)) ≤ Real.exp (-(2 * π * x) + 2 * Real.log 3) := Real.exp_le_exp.mpr h2
      _ = 9 * Real.exp (-(2 * π * x)) := by
          rw [Real.exp_add, show (2 : ℝ) * Real.log 3 = Real.log 9 by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
          ring
  -- assemble
  have hb0 : 0 < ‖bX x‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr (by
    intro h; have := congrArg Complex.im h; simp [bX] at this)) _
  set Af : ℝ := ‖fDelta Gout δ (starRingEnd ℂ (wPt (yOfX x)))‖ * ‖bX x‖ ^ (1 / 2 : ℝ) with hAf
  have hAf0 : 0 ≤ Af := by positivity
  have hAeq : ‖Aamp δ F k (bX x)‖ = Af * ‖1 + hankelEps ((k : ℂ) * bX x)‖ := hnorm
  have hAmp' : hankelAmp δ x = 2 * Af / √(x * edgeF' (edgeV x)) := by
    rw [hAmp, Real.div_rpow (norm_nonneg _) (mul_pos (lt_trans xiStar_pos hxs) hF').le,
      ← Real.sqrt_eq_rpow (x * edgeF' (edgeV x))]
    rw [hAf]; ring
  have hAfle : Af ≤ 2 * ‖Aamp δ F k (bX x)‖ := by
    rw [hAeq]; nlinarith
  have hsqx : 0 < √(x * edgeF' (edgeV x)) := lt_of_lt_of_le hsqpos hsq
  have hc0' : (c₀ * δ) ^ (-(1 / 2 : ℝ)) = c₀ ^ (-(1 / 2 : ℝ)) * δ ^ (-(1 / 2 : ℝ)) :=
    Real.mul_rpow hc₀.le hδ0.le
  rw [hc0'] at hAdec
  calc hankelAmp δ x = 2 * Af / √(x * edgeF' (edgeV x)) := hAmp'
    _ ≤ 2 * Af / √q := by
        apply div_le_div_of_nonneg_left (by positivity) hsqpos hsq
    _ ≤ 2 * (2 * ‖Aamp δ F k (bX x)‖) / √q := by gcongr
    _ ≤ 4 * (c₀ ^ (-(1 / 2 : ℝ)) * δ ^ (-(1 / 2 : ℝ)) * (K₀ * Real.exp B) * (9 * Real.exp (-(2 * π * x)))) / √q := by
        have : ‖Aamp δ F k (bX x)‖ ≤ c₀ ^ (-(1 / 2 : ℝ)) * δ ^ (-(1 / 2 : ℝ)) * (K₀ * Real.exp B) *
            (9 * Real.exp (-(2 * π * x))) :=
          hAdec.trans (by gcongr)
        have h2 : 2 * (2 * ‖Aamp δ F k (bX x)‖) ≤ 4 * (c₀ ^ (-(1 / 2 : ℝ)) * δ ^ (-(1 / 2 : ℝ)) * (K₀ * Real.exp B) *
            (9 * Real.exp (-(2 * π * x)))) := by linarith
        exact div_le_div_of_nonneg_right h2 hsqpos.le
    _ = _ := by ring

/-! ### General-weight exponential decay of `hankelAmpOf D` -/

/-- **General-weight decay of the Hankel amplitude**: `hankelAmpOf D δ x ≤ Kd δ^{-1/2} e^{-2π x}`
for `x ≥ ξ_* + r` (`cts:SDV-upper`, `ctu:upper-transfer`). -/
lemma hankelAmpOf_le (D : UpperDatum) (r B : ℝ) (hr : 0 < r) :
    ∃ k₀ Kd : ℝ, 8 ≤ k₀ ∧ 0 < Kd ∧ ∀ {δ x k : ℝ} {F : ℂ → ℂ}, 0 < δ → δ < 1 / 40 →
      xiStar + r ≤ x → k₀ ≤ k → (∀ b : ℂ, |b.im - 1 / 2| ≤ 1 / 16 → ‖F b‖ ≤ B) → (F (bX x)).re = 0 →
      hankelAmpOf D δ x ≤ Kd * δ ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * π * x)) := by
  obtain ⟨c₀, hc₀, hdipall⟩ := norm_one_sub_one_sub_delta_zetaD_ge
  obtain ⟨k₁, K₀, hk₁, hK₀pos, hK₀⟩ := norm_smoothAmpOf_le D
  set p : ℕ := D.prob.w - 1 with hp
  obtain ⟨k₂, hk₂, hF4⟩ := ampF4Ord_norm_bounds p
  obtain ⟨cm, hcm, hmcube⟩ := sdv_uniform_mX_cubed
  set cr : ℝ := cm * min 1 (r ^ (3 / 2 : ℝ)) with hcrdef
  have hcr : 0 < cr := mul_pos hcm (lt_min one_pos (Real.rpow_pos_of_pos hr _))
  have hpi := Real.pi_pos
  have hξ := xiStar_pos
  set q : ℝ := xiStar * (3 * cr / (4 * π)) with hq
  have hq0 : 0 < q := by positivity
  refine ⟨max k₁ k₂, 4 * c₀ ^ (-(1 / 2 : ℝ)) * (K₀ * Real.exp B) * 9 / (xiStar ^ p * √q),
    hk₁.trans (le_max_left _ _), by positivity, ?_⟩
  intro δ x k F hδ0 hδ1 hrx hk hFB hFre
  have hxs : xiStar < x := by linarith
  have hx0 : 0 < x := lt_trans xiStar_pos hxs
  have hk_1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk_2 : k₂ ≤ k := (le_max_right _ _).trans hk
  have hmX : cr ≤ mX x := mX_ge hr hcm.le hmcube hrx
  have hF' := edgeF'_edgeV_pos hxs
  have hα := alphaX_ge hmX
  have hxF : q ≤ x * edgeF' (edgeV x) := by
    have h1 : 3 * cr / (4 * π) ≤ edgeF' (edgeV x) := by
      rw [div_le_iff₀ (by positivity)]
      have hα' : alphaX x = 4 * π / 3 * edgeF' (edgeV x) := rfl
      nlinarith
    calc q = xiStar * (3 * cr / (4 * π)) := rfl
      _ ≤ x * edgeF' (edgeV x) := mul_le_mul (by linarith) h1 (by positivity) (by linarith)
  have hsq : √q ≤ √(x * edgeF' (edgeV x)) := Real.sqrt_le_sqrt hxF
  have hsqpos : 0 < √q := Real.sqrt_pos.mpr hq0
  have hxp_le : xiStar ^ p ≤ x ^ p := pow_le_pow_left₀ hξ.le hxs.le p
  have hden_le : xiStar ^ p * √q ≤ x ^ p * √(x * edgeF' (edgeV x)) :=
    mul_le_mul hxp_le hsq hsqpos.le (pow_nonneg hx0.le p)
  have hb16 : bX x ∈ bandUpper (1 / 16) := by change |(bX x).im - 1 / 2| < 1 / 16; simp [bX]
  have hη : 1 / 2 ≤ ‖ampF4Ord p k (bX x)‖ := (hF4 hk_2 (bX x) hb16).1
  have hnorm := norm_AampOf_bX D (k := k) (F := F) hδ0 (by linarith) hxs hFre
  have hAmp := hankelAmpOf_eq D (δ := δ) hxs
  have hdip : ∀ b : ℂ, 7 / 16 < b.im → b.im ≤ 1 / 2 + etaDelta δ / 2 →
      c₀ * (min 1 ‖b - Complex.I / 2‖ + δ) ≤ ‖1 - ((1 - δ : ℝ) : ℂ) * zetaD b‖ :=
    fun b h1 h2 => hdipall δ hδ0 hδ1 b h1 h2
  have hAdec := norm_AampOf_decay D hδ0 hδ1 hc₀ hdip hk_1 hFB hK₀ (b := bX x) (by simp [bX]) (by simp [bX])
  have hre : |(bX x).re| = edgeV x := by
    have h : (bX x).re = edgeV x := by simp [bX]
    rw [h, abs_of_pos (edgeV_pos hxs)]
  rw [hre] at hAdec
  have hve : Real.exp (-(2 * π * edgeV x)) ≤ 9 * Real.exp (-(2 * π * x)) := by
    have h1 := edgeV_ge hxs
    have h2 : -(2 * π * edgeV x) ≤ -(2 * π * x) + 2 * Real.log 3 := by
      have : 2 * π * (x - Real.log 3 / π) ≤ 2 * π * edgeV x := by
        apply mul_le_mul_of_nonneg_left h1; positivity
      have e : 2 * π * (x - Real.log 3 / π) = 2 * π * x - 2 * Real.log 3 := by field_simp
      linarith
    calc Real.exp (-(2 * π * edgeV x)) ≤ Real.exp (-(2 * π * x) + 2 * Real.log 3) := Real.exp_le_exp.mpr h2
      _ = 9 * Real.exp (-(2 * π * x)) := by
          rw [Real.exp_add, show (2 : ℝ) * Real.log 3 = Real.log 9 by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
          ring
  set Af : ℝ := ‖fDelta D.Gout δ (starRingEnd ℂ (wPt (yOfX x)))‖ * ‖bX x‖ ^ p * ‖bX x‖ ^ (1 / 2 : ℝ) with hAf
  have hAf0 : 0 ≤ Af := by positivity
  have hAeq : ‖AampOf D δ F k (bX x)‖ = Af * ‖ampF4Ord p k (bX x)‖ := hnorm
  have hAmp' : hankelAmpOf D δ x = 2 * Af / (x ^ p * √(x * edgeF' (edgeV x))) := by
    rw [hAmp, Real.div_rpow (norm_nonneg _) (mul_pos hx0 hF').le,
      ← Real.sqrt_eq_rpow (x * edgeF' (edgeV x)), div_pow, hAf]
    ring
  have hAfle : Af ≤ 2 * ‖AampOf D δ F k (bX x)‖ := by rw [hAeq]; nlinarith
  have hc0' : (c₀ * δ) ^ (-(1 / 2 : ℝ)) = c₀ ^ (-(1 / 2 : ℝ)) * δ ^ (-(1 / 2 : ℝ)) :=
    Real.mul_rpow hc₀.le hδ0.le
  rw [hc0'] at hAdec
  calc hankelAmpOf D δ x = 2 * Af / (x ^ p * √(x * edgeF' (edgeV x))) := hAmp'
    _ ≤ 2 * Af / (xiStar ^ p * √q) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    _ ≤ 2 * (2 * ‖AampOf D δ F k (bX x)‖) / (xiStar ^ p * √q) := by gcongr
    _ ≤ 4 * (c₀ ^ (-(1 / 2 : ℝ)) * δ ^ (-(1 / 2 : ℝ)) * (K₀ * Real.exp B) * (9 * Real.exp (-(2 * π * x)))) /
          (xiStar ^ p * √q) := by
        have : ‖AampOf D δ F k (bX x)‖ ≤ c₀ ^ (-(1 / 2 : ℝ)) * δ ^ (-(1 / 2 : ℝ)) * (K₀ * Real.exp B) *
            (9 * Real.exp (-(2 * π * x))) := hAdec.trans (by gcongr)
        have h2 : 2 * (2 * ‖AampOf D δ F k (bX x)‖) ≤
            4 * (c₀ ^ (-(1 / 2 : ℝ)) * δ ^ (-(1 / 2 : ℝ)) * (K₀ * Real.exp B) * (9 * Real.exp (-(2 * π * x)))) := by
          linarith
        exact div_le_div_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE3
