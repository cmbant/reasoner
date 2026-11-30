module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.UpperMainInputs

@[expose] public section

open Real Filter Topology Set MeasureTheory

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Mixtures

/-! ### 1. Pointwise shape checks between the heights (`qSub`), `E4` and `E4b` -/

/-- **Heights against the `J_{3/2}` term of `E4`** (C14 (d), the `q_sub` bookkeeping): the secant height correction
`q_sub(x)`, multiplied by the comb amplitude `2|F_δ(iy)| T_{ξ_*}^{-3/2}`, is *literally* the comparator
`C^up_sub(x) c'^{-1/3} (2^{2/3} v)^{1/2} e^{-2^{2/3} τ_reg v}` of `E4b` (4th line) for `v = κ σ̂(x)`, with the same
`C^up_sub` and `τ_reg` as in `E4`.  So the cancellation of `E4`'s `C^up_sub c'^{-1/3} J_{3/2}` against the heights needs no
precision on `C^up_sub` beyond boundedness: only `|J_{3/2} - comparator| ≤ C/v` (`E4b`). -/
theorem qSub_mul_combAmp (P : CutoffParams) (c x : ℝ) (h : combAmp (delta P c) x ≠ 0) :
    qSub P c x * combAmp (delta P c) x =
      CsubUp x * c ^ (-(1 / 3) : ℝ) *
        ((2 ^ (2 / 3 : ℝ) * (kappaComb * sigmaHat P c x)) ^ (1 / 2 : ℝ) *
          Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) * (kappaComb * sigmaHat P c x)))) := by
  unfold qSub
  have e : combAmp (delta P c) x =
      2 * ‖fDelta Gout (delta P c) (Complex.I * (yOfX x : ℂ))‖ * (TXi x) ^ (-(3 / 2) : ℝ) := rfl
  rw [e] at h ⊢
  rw [div_mul_cancel₀ _ h]
  rw [mul_assoc (2 ^ (2 / 3 : ℝ)) kappaComb, mul_assoc (2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x)) kappaComb]
  ring_nf

/-- `M(v, τ) + √π (2^{2/3} v)^{-1/2} e^{-2^{2/3} τ v} = √π (2^{2/3} v)^{-1/2}`: the identity that merges the surviving
leading transform integral with `∫ F_1` (C14 (d), last line before "Finally"). -/
theorem Mker_add_main {v τ : ℝ} (hv : 0 < v) :
    Mker v τ + Real.sqrt π * (2 ^ (2 / 3 : ℝ) * v) ^ (-(1 / 2) : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) =
      Real.sqrt π * (2 ^ (2 / 3 : ℝ) * v) ^ (-(1 / 2) : ℝ) := by
  have h2 : (2 ^ (2 / 3 : ℝ) * v) ^ (-(1 / 2) : ℝ) = 2 ^ (-(1 / 3) : ℝ) * v ^ (-(1 / 2) : ℝ) := by
    rw [Real.mul_rpow (by positivity) hv.le, ← Real.rpow_mul (by norm_num)]
    norm_num
  unfold Mker
  rw [h2]
  ring

/-- `C_pre c'^{1/3} M(v,τ) = [C_pre c'^{1/3} 2^{-1/3} √π v^{-1/2}] (1 - e^{-2^{2/3} τ v})`: the bracket is exactly the left
side of the `E4` band clause, so `F_1 = D_c C_pre c'^{1/3} M` is `D_c (comb amplitude · R_δ)(1 - e^{-2^{2/3} τ v})`
up to the clause's relative error. -/
theorem Cpre_mul_Mker (Cpre c v τ : ℝ) :
    Cpre * c ^ (1 / 3 : ℝ) * Mker v τ =
      (Cpre * c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ))) *
        (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) := by
  unfold Mker; ring

/-! ### 2. The height factor `Υ_k` cancels the tip factor and `v_k/(v_k - |a_1|)` exactly -/

theorem upsilon_cancel (c x : ℝ) (k : ℕ) (hk : 2 ≤ k) :
    Upsilon c x k *
        Real.exp (-(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar)) /
      (|airyZero k| - |airyZero 1|) = 1 / |airyZero k| := by
  have h1 : airyZero k < airyZero 1 := airyZero_lt_of_lt le_rfl (by omega)
  have h0 : airyZero 1 < 0 := airyZero_neg 1
  have hk0 : airyZero k < 0 := airyZero_neg k
  rw [abs_of_neg h0, abs_of_neg hk0]
  have hne : -airyZero k - -airyZero 1 ≠ 0 := by linarith
  have hk' : airyZero k ≠ 0 := hk0.ne
  have hne' : airyZero k - airyZero 1 ≠ 0 := by linarith
  unfold Upsilon
  rw [abs_of_neg h0, abs_of_neg hk0, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  field_simp
  ring

/-! ### 3. The tip factor of `E7` against `ε_tip` (the identity behind the `x_split` cancellation) -/

lemma yOfX_sq {x : ℝ} (hx : xiStar ≤ x) :
    yOfX x ^ 2 = (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2) := by
  unfold yOfX
  have h : √2 ≤ Real.cosh (π * x) := by
    rw [← cosh_pi_xiStar]
    have h1 : 0 < π * xiStar := mul_pos Real.pi_pos xiStar_pos
    exact Real.cosh_le_cosh.2 (by
      rw [abs_of_pos h1, abs_of_pos (lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hx Real.pi_pos.le))]
      exact mul_le_mul_of_nonneg_left hx Real.pi_pos.le)
  exact Real.sq_sqrt (div_nonneg (by linarith) (by positivity))

/-- `-π/sinh(π(x-ξ_*)) + π/sinh(π(x+ξ_*)) = -(π/(2√2)) (y^{-2} - y^2)`, `y = y(x)`. -/
theorem sinh_tip_identity {x : ℝ} (hx : xiStar < x) :
    -π / Real.sinh (π * (x - xiStar)) + π / Real.sinh (π * (x + xiStar)) =
      -(π / (2 * √2)) * ((yOfX x) ^ (-2 : ℤ) - (yOfX x) ^ 2) := by
  have hξ := xiStar_pos
  have hC : √2 < Real.cosh (π * x) := by
    rw [← cosh_pi_xiStar]
    have h1 : 0 < π * xiStar := mul_pos Real.pi_pos hξ
    exact Real.cosh_lt_cosh.2 (by
      rw [abs_of_pos h1, abs_of_pos (lt_trans h1 (mul_lt_mul_of_pos_left hx Real.pi_pos))]
      exact mul_lt_mul_of_pos_left hx Real.pi_pos)
  set C := Real.cosh (π * x) with hCdef
  set s := Real.sinh (π * x) with hs
  have hs2 : s ^ 2 = C ^ 2 - 1 := by
    have := Real.cosh_sq (π * x); rw [hCdef, hs]; linarith
  have e1 : Real.sinh (π * (x - xiStar)) = √2 * s - C := by
    rw [mul_sub, Real.sinh_sub, cosh_pi_xiStar, sinh_pi_mul_xiStar]; ring
  have e2 : Real.sinh (π * (x + xiStar)) = √2 * s + C := by
    rw [mul_add, Real.sinh_add, cosh_pi_xiStar, sinh_pi_mul_xiStar]; ring
  have ha : 0 < Real.sinh (π * (x - xiStar)) := Real.sinh_pos_iff.2 (by nlinarith [Real.pi_pos])
  have hb : 0 < Real.sinh (π * (x + xiStar)) := Real.sinh_pos_iff.2 (by nlinarith [Real.pi_pos])
  have hy := yOfX_sq hx.le
  rw [← hCdef] at hy
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hCm : 0 < C - √2 := by linarith
  have hCp : 0 < C + √2 := by linarith
  have hy2 : (yOfX x) ^ (-2 : ℤ) = (C + √2) / (C - √2) := by
    rw [zpow_neg, zpow_two, ← sq, hy]; field_simp
  rw [hy2, hy]
  rw [e1] at ha
  rw [e2] at hb
  rw [e1, e2]
  have hab : (√2 * s - C) * (√2 * s + C) = C ^ 2 - 2 := by nlinarith [hs2, h22]
  have hC2 : C ^ 2 - 2 = (C - √2) * (C + √2) := by nlinarith [h22]
  field_simp
  nlinarith [hs2, h22, hab]

/-- `∂_y 𝒦(x, ξ_*) = 1/τ(x) - π/sinh(π(x-ξ_*)) + π/sinh(π(x+ξ_*))` for `x > ξ_*` (`𝒦 = langerK`). -/
theorem deriv_langerK_xiStar {x : ℝ} (hx : xiStar < x) :
    deriv (fun y => langerK x y) xiStar =
      1 / langerTau x + (-π / Real.sinh (π * (x - xiStar)) + π / Real.sinh (π * (x + xiStar))) := by
  have hξ := xiStar_pos
  have hτ : 0 < langerTau x := by
    have := langerTau_strictMonoOn (Set.mem_Ioi.2 hξ) (Set.mem_Ioi.2 (lt_trans hξ hx)) hx
    rwa [langerTau_xiStar] at this
  have hd1 : HasDerivAt (fun t => combH (x - t)) (-combHDeriv (x - xiStar)) xiStar := by
    have := (hasDerivAt_combH (sub_pos.2 hx)).comp xiStar ((hasDerivAt_id xiStar).const_sub x)
    simpa [Function.comp_def] using this
  have hd2 : HasDerivAt (fun t => combH (x + t)) (combHDeriv (x + xiStar)) xiStar := by
    have := (hasDerivAt_combH (by linarith : 0 < x + xiStar)).comp xiStar
      ((hasDerivAt_id xiStar).const_add x)
    simpa [Function.comp_def] using this
  have hd3 : HasDerivAt (fun t => langerTau x - langerTau t) (-1) xiStar := by
    have := (hasDerivAt_langerTau_xiStar).const_sub (langerTau x)
    simpa using this
  have hd4 := (hd3.log (by rw [langerTau_xiStar]; simpa using hτ.ne'))
  have hall : HasDerivAt (fun t => combH (x - t) + combH (x + t) - Real.log (langerTau x - langerTau t))
      (-combHDeriv (x - xiStar) + combHDeriv (x + xiStar) - -1 / (langerTau x - langerTau xiStar)) xiStar :=
    (hd1.add hd2).sub hd4
  have heq : (fun y => langerK x y) =ᶠ[𝓝 xiStar]
      fun t => combH (x - t) + combH (x + t) - Real.log (langerTau x - langerTau t) := by
    have hm : Ioo (0 : ℝ) x ∈ 𝓝 xiStar := Ioo_mem_nhds hξ hx
    filter_upwards [hm] with t ht
    exact langerK_lt ht.1 ht.2
  rw [heq.deriv_eq, hall.deriv]
  simp only [combHDeriv, langerTau_xiStar, sub_zero]
  ring

theorem betaTip_mul_rpow {c : ℝ} (hc : 0 < c) : betaTip * c ^ (2 / 3 : ℝ) = kappaComb / lam c := by
  have hk := kTip_pos
  have hkc : 0 < kTip * c := mul_pos hk hc
  unfold betaTip KTip kappaComb lam lambdaComb
  rw [Real.rpow_neg hkc.le, div_inv_eq_mul, ← Real.mul_rpow (by positivity) hkc.le,
    ← Real.mul_rpow (by positivity) hc.le]
  congr 1
  ring

/-- **The `E7` tip factor is `ε_tip` minus the Hadamard counterterm** (TeX, line 1213):
`-(|a_1| λ/κ) ∂_y 𝒦(x, ξ_*) = ε_tip(x) - |a_1|/(κ σ(x))`, `σ = τ/λ` (here `|a_1| λ/(κ τ(x))`), for `x > ξ_*`.
This is the identity that makes the window counterterms (`E7`, `G_geo^full`) match the band's `ε_tip` integral. -/
theorem tip_exponent_eq {c x : ℝ} (hc : 0 < c) (hx : xiStar < x) :
    -(|airyZero 1| * lam c / kappaComb * deriv (fun y => langerK x y) xiStar) =
      epsTip c x - |airyZero 1| * lam c / (kappaComb * langerTau x) := by
  have hξ := xiStar_pos
  have hτ : 0 < langerTau x := by
    have := langerTau_strictMonoOn (Set.mem_Ioi.2 hξ) (Set.mem_Ioi.2 (lt_trans hξ hx)) hx
    rwa [langerTau_xiStar] at this
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hb := betaTip_mul_rpow hc
  have hl : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos (mul_pos kTip_pos hc) _
  rw [deriv_langerK_xiStar hx, sinh_tip_identity hx]
  unfold epsTip
  rw [hb]
  field_simp
  ring

/-! ### 4. The normalisation `F K_c^{(1)} C_*` is `const · c'^{5/6}` -/

/-- The constant: `FcVir c = FcConst * c^{5/6}`. -/
noncomputable def FcConst : ℝ :=
  (2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * kTip ^ (1 / 3 : ℝ) / (Real.sqrt 3 * π) * Real.sqrt xiStar *
    (1 - Real.exp (-(4 * π * xiStar))) ^ 2 * (4 * π * Real.sqrt kappaComb)

theorem FcVir_eq {c : ℝ} (hc : 0 < c) : FcVir c = FcConst * c ^ (5 / 6 : ℝ) := by
  have hk := kTip_pos
  have hkc : 0 < kTip * c := mul_pos hk hc
  have hL : 0 < lam c := by unfold lam lambdaComb; exact Real.rpow_pos_of_pos hkc _
  have hL32 : (lam c) ^ (3 / 2 : ℝ) = (kTip * c)⁻¹ := by
    unfold lam lambdaComb
    rw [← Real.rpow_mul hkc.le, show (-(2 / 3 : ℝ)) * (3 / 2) = -1 by norm_num, Real.rpow_neg_one]
  have h1 : (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) =
      (2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * (kTip * c) := by
    rw [show 2 * Real.sqrt 2 / (π * lam c) = (2 * Real.sqrt 2 / π) / lam c by field_simp,
      Real.div_rpow (by positivity) hL.le, hL32]
    field_simp
  have h2 : lam c * (kTip * c) = (kTip * c) ^ (1 / 3 : ℝ) := by
    unfold lam lambdaComb
    conv_rhs => rw [show (1 / 3 : ℝ) = (-(2 / 3) : ℝ) + 1 by norm_num, Real.rpow_add hkc, Real.rpow_one]
  have h3 : (kTip * c) ^ (1 / 3 : ℝ) * Real.sqrt c = kTip ^ (1 / 3 : ℝ) * c ^ (5 / 6 : ℝ) := by
    rw [Real.mul_rpow hk.le hc.le, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hc]
    norm_num
  unfold FcVir FcConst
  rw [h1]
  have : (2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * (kTip * c) * (Real.sqrt c * lam c / (Real.sqrt 3 * π)) =
      (2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * ((kTip * c) ^ (1 / 3 : ℝ) * Real.sqrt c) / (Real.sqrt 3 * π) := by
    rw [← h2]; ring
  calc _ = ((2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * (kTip * c) * (Real.sqrt c * lam c / (Real.sqrt 3 * π))) *
        Real.sqrt xiStar * (1 - Real.exp (-(4 * π * xiStar))) ^ 2 * (4 * π * Real.sqrt kappaComb) := by ring
    _ = _ := by rw [this, h3]; ring

theorem FcVir_pos {c : ℝ} (hc : 0 < c) : 0 < FcVir c := by
  rw [FcVir_eq hc]
  have h1 : 0 < 1 - Real.exp (-(4 * π * xiStar)) := by
    have h0 : -(4 * π * xiStar) < 0 := by have := xiStar_pos; have := Real.pi_pos; nlinarith
    have := Real.exp_lt_exp.2 h0
    rw [Real.exp_zero] at this
    linarith
  have hk := kTip_pos
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have := xiStar_pos
  unfold FcConst
  positivity

/-! ### 5. The vacuum pairing as an integral of the comb and its transform -/

/-- `-g_vac/π = ∫_0^∞ (h_0 - ĥ_0) V dt` for the test `g = ½ (u - 𝓗_w u)`: the bridge from `c14_vacuum` to the
integral `V_c^tot(d)` of Lemma C14.  Needs `IntegrableOn` of both pieces (supplied by `E5`, `E3`, `E4`, `E9`). -/
theorem neg_gVac_div_pi (src : ShiftSource) (h : ℂ → ℂ) (c : ℝ)
    (hu : IntegrableOn (fun t => envProfile c h t * src.cardyV (c / 12) t) (Ioi 0))
    (hh : IntegrableOn (fun t => hankelTransform src.w (envProfile c h) t * src.cardyV (c / 12) t) (Ioi 0)) :
    -(src.gVac (c / 12) (upperTest src h c)) / π =
      ∫ t in Ioi (0 : ℝ), (envProfile c h t - hankelTransform src.w (envProfile c h) t) *
        src.cardyV (c / 12) t := by
  unfold ShiftSource.gVac upperTest Upper.Membership.pairOdd
  have e : ∀ t : ℝ, (envProfile c h t - hankelTransform src.w (envProfile c h) t) / 2 * src.cardyV (c / 12) t =
      (1 / 2 : ℝ) * (envProfile c h t * src.cardyV (c / 12) t -
        hankelTransform src.w (envProfile c h) t * src.cardyV (c / 12) t) := fun t => by ring
  have e2 : ∀ t : ℝ, (envProfile c h t - hankelTransform src.w (envProfile c h) t) * src.cardyV (c / 12) t =
      envProfile c h t * src.cardyV (c / 12) t - hankelTransform src.w (envProfile c h) t * src.cardyV (c / 12) t :=
    fun t => by ring
  simp only [e, e2]
  rw [integral_const_mul, integral_sub hu hh]
  field_simp

/-- Splitting `(0, ∞)` at `a ≤ b` (lobe / Airy window / band). -/
theorem integral_Ioi_split3 {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hf : IntegrableOn f (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), f t =
      (∫ t in Ioc 0 a, f t) + (∫ t in Ioc a b, f t) + ∫ t in Ioi b, f t := by
  have hb : 0 ≤ b := ha.trans hab
  have h1 : IntegrableOn f (Ioc 0 b) := hf.mono_set (fun t ht => ht.1)
  have h2 : IntegrableOn f (Ioi b) := hf.mono_set (Ioi_subset_Ioi hb)
  have h3 : IntegrableOn f (Ioc 0 a) := h1.mono_set (Ioc_subset_Ioc_right hab)
  have h4 : IntegrableOn f (Ioc a b) := h1.mono_set (Ioc_subset_Ioc_left ha)
  rw [← Ioc_union_Ioi_eq_Ioi hb, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2,
    ← Ioc_union_Ioc_eq_Ioc ha hab,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h3 h4]

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
