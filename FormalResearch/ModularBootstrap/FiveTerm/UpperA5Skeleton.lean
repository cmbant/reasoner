module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.UpperMainInputs
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum

/-!
# FIVE-U package A5 (`c14_vacuum`): prototype skeleton against the current `E_i` statements

Source: `constant_term_slit_strip.tex`, Lemma C14 (`cts:upper-vac`) and its proof; design `FIVEU_DESIGN.md` 4.5; derivation and
findings in the session notes `a5_prototype.md`.  **This is a prototype, not the assembly**: it proves the purely algebraic
and shape-exposing steps of the C14 proof from the *definitions* of `UpperDesign`/`UpperEstimates`, and states the analytic
steps as named hypotheses of `c14_assembly` (none restates the conclusion).

Proved here (all `[propext, Classical.choice, Quot.sound]`):
* `qSub_mul_combAmp`, `Mker_add_main`, `Cpre_mul_Mker`, `upsilon_cancel`: the `q_sub` heights, the `J_{3/2}` term of `E4`, the `E4`
  band clause and `E4b`'s comparators fit together literally (the `F_1`, `F_2` cancellation of C14 (d));
* `deriv_langerK_xiStar`, `sinh_tip_identity`, `tip_exponent_eq`: the tip factor of `E7`,
  `-(|a_1|λ/κ) ∂_y 𝒦(x,ξ_*) = ε_tip(x) - |a_1|/(κσ(x))`, exactly (TeX line 1213), which is what lets the window counterterms
  of `G_geo^full` meet the band's `ε_tip` integral;
* `FcVir_eq`, `lobe_over_Fc`: `FcVir = const · c'^{5/6}`, and `E9` is negligible against it;
* `neg_gVac_div_pi`, `integral_Ioi_split3`: the bridge `-g_vac/π = ∫(h_0 - ĥ_0)V` and the lobe/window/band split;
* `window_hat_decomp`: the integral-level bookkeeping of C14 (d);
* `c14_assembly`: the final triangle inequality, in the exact shape of `UpperMainInputs.c14_vacuum`, from the five named
  pieces (lobe, band transform, band comb, window, `x_split` finite-part identity).
-/

@[expose] public section

open Real Filter Topology Set MeasureTheory

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Upper.Membership
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.Mixtures

/-! ### 1. Pointwise shape checks between the heights (`qSub`), `E4` and `E4b` -/

/-- **General-weight heights against the `J_{3/2}` term of `E4`** (`cts:upper-vac`, `ctu:upper-transfer`):
`qSubOf D P c x * combAmpOf D δ x` equals `D.CsubUp x * c^{-1/3} * (2^{2/3} v)^{1/2} e^{-2^{2/3} τ_reg v}`
for `v = κ σ̂^{(D)}(x)` literally. -/
theorem qSubOf_mul_combAmpOf (D : UpperDatum) (P : CutoffParams) (c x : ℝ)
    (h : combAmpOf D.toOuterStripDatum (delta P c) x ≠ 0) :
    qSubOf D P c x * combAmpOf D.toOuterStripDatum (delta P c) x =
      D.CsubUp x * c ^ (-(1 / 3) : ℝ) *
        ((2 ^ (2 / 3 : ℝ) * (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c x)) ^ (1 / 2 : ℝ) *
          Real.exp (-(2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x) *
            (kappaComb * UpperE1.sigmaHatOf D.toOuterTipDatum P c x)))) := by
  unfold qSubOf
  rw [div_mul_cancel₀ _ h]
  rw [mul_assoc (2 ^ (2 / 3 : ℝ)) kappaComb,
    mul_assoc (2 ^ (2 / 3 : ℝ) * tauReg P c (aOfX x)) kappaComb]
  ring_nf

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

/-! ### 4. The normalisation `F K_c^{(w,Q)} C_*` is `const · c'^{5/6}` -/

/-- The constant: `FcVir c = FcConst * c^{5/6}`. -/
noncomputable def FcConst : ℝ :=
  (2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * kTip ^ (1 / 3 : ℝ) / (Real.sqrt 3 * π) * Real.sqrt xiStar *
    (1 - Real.exp (-(4 * π * xiStar))) ^ 2 * (4 * π * Real.sqrt kappaComb)

/-- Virasoro specialisation `FcConstOf virasoroUpperDatum = FcConst`. -/
lemma FcConstOf_virasoro : FcConstOf virasoroUpperDatum = FcConst := by
  unfold FcConstOf FcConst
  simp [virasoroUpperDatum, Crossing.virasoroProblem_nullPoly]

/-- General-weight normalisation scaling `FcOf D c = FcConstOf D * c^{5/6}` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem FcOf_eq (D : UpperDatum) {c : ℝ} (hc : 0 < c) :
    FcOf D c = FcConstOf D * c ^ (5 / 6 : ℝ) := by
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
    rw [Real.mul_rpow hk.le hc.le, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hc]; norm_num
  unfold FcOf FcConstOf
  rw [h1]
  have : (2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * (kTip * c) * (Real.sqrt c * lam c / (Real.sqrt 3 * π)) =
      (2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * ((kTip * c) ^ (1 / 3 : ℝ) * Real.sqrt c) / (Real.sqrt 3 * π) := by
    rw [← h2]; ring
  calc _ = ((2 * Real.sqrt 2 / π) ^ (3 / 2 : ℝ) * (kTip * c) * (Real.sqrt c * lam c / (Real.sqrt 3 * π))) *
        (2 * xiStar) ^ (D.prob.w - 1) * Real.sqrt xiStar *
        D.prob.nullPoly (Real.exp (-(4 * π * xiStar))) * (4 * π * Real.sqrt kappaComb) := by ring
    _ = _ := by rw [this, h3]; ring

/-- Positivity of the general-weight normalisation constant `FcConstOf D > 0` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem FcConstOf_pos (D : UpperDatum) : 0 < FcConstOf D := by
  have hk := kTip_pos
  have hξ := xiStar_pos
  have hπ := Real.pi_pos
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hQ : 0 < D.prob.nullPoly (Real.exp (-(4 * π * xiStar))) :=
    D.prob.nullPoly_pos (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith))
  unfold FcConstOf
  positivity

/-- Positivity of the general-weight normalisation `FcOf D c > 0` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem FcOf_pos (D : UpperDatum) {c : ℝ} (hc : 0 < c) : 0 < FcOf D c := by
  rw [FcOf_eq D hc]
  exact mul_pos (FcConstOf_pos D) (Real.rpow_pos_of_pos hc _)

theorem FcVir_eq {c : ℝ} (hc : 0 < c) : FcVir c = FcConst * c ^ (5 / 6 : ℝ) := by
  rw [← FcOf_virasoro, ← FcConstOf_virasoro]
  exact FcOf_eq virasoroUpperDatum hc

theorem FcVir_pos {c : ℝ} (hc : 0 < c) : 0 < FcVir c := by
  rw [← FcOf_virasoro]
  exact FcOf_pos virasoroUpperDatum hc

theorem FcConst_pos : 0 < FcConst := by
  rw [← FcConstOf_virasoro]
  exact FcConstOf_pos virasoroUpperDatum

/-- General-weight `E9` against the normalisation (`cts:upper-vac`, `ctu:upper-transfer`):
`C e^{-c'/C} / FcOf D c' ≤ (6 C^4 / FcConstOf D) c'^{-4/3}` for `C ≥ 1`, `c' ≥ 1`. -/
theorem lobe_over_FcOf (D : UpperDatum) {C c : ℝ} (hC : 1 ≤ C) (hc : 1 ≤ c) :
    C * Real.exp (-(c / C)) / FcOf D c ≤ (6 * C ^ 4 / FcConstOf D) * c ^ (-(4 / 3) : ℝ) := by
  have hc0 : 0 < c := by linarith
  have hC0 : 0 < C := by linarith
  rw [FcOf_eq D hc0]
  have hex : (c / C) ^ 3 / 6 ≤ Real.exp (c / C) := by
    have := Real.pow_div_factorial_le_exp (c / C) (by positivity) 3
    simpa [Nat.factorial] using this
  have h1 : Real.exp (-(c / C)) ≤ 6 * C ^ 3 / c ^ 3 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have : (c / C) ^ 3 / 6 * (6 * C ^ 3) = c ^ 3 := by field_simp
    nlinarith [hex, Real.exp_pos (c / C), pow_pos hC0 3]
  have h2 : c ^ (-(23 / 6) : ℝ) ≤ c ^ (-(4 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
  have hFc := FcConstOf_pos D
  have h3 : c ^ 3 * c ^ (5 / 6 : ℝ) = c ^ (23 / 6 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hc0]; norm_num
  have h4 : (c ^ (23 / 6 : ℝ))⁻¹ = c ^ (-(23 / 6) : ℝ) := (Real.rpow_neg hc0.le _).symm
  calc C * Real.exp (-(c / C)) / (FcConstOf D * c ^ (5 / 6 : ℝ))
      ≤ C * (6 * C ^ 3 / c ^ 3) / (FcConstOf D * c ^ (5 / 6 : ℝ)) := by
        gcongr
    _ = (6 * C ^ 4 / FcConstOf D) * (c ^ (23 / 6 : ℝ))⁻¹ := by
        rw [← h3]; field_simp
    _ ≤ (6 * C ^ 4 / FcConstOf D) * c ^ (-(4 / 3) : ℝ) := by
        rw [h4]; exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `E9` against the normalisation: `C e^{-c'/C} / FcVir c' ≤ (6 C^4/FcConst) c'^{-4/3}` for `C ≥ 1`, `c' ≥ 1`, so the
fixed-gap lobe is negligible at the `O(c'^{-4/3})` scale of C14. -/
theorem lobe_over_Fc {C c : ℝ} (hC : 1 ≤ C) (hc : 1 ≤ c) :
    C * Real.exp (-(c / C)) / FcVir c ≤ (6 * C ^ 4 / FcConst) * c ^ (-(4 / 3) : ℝ) := by
  rw [← FcOf_virasoro, ← FcConstOf_virasoro]
  exact lobe_over_FcOf virasoroUpperDatum hC hc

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

/-! ### 6. The window: `F_1`, `F_2` cancel exactly between the comb sum and the transform (C14 (d)) -/

/-- **Bookkeeping of C14 (d).**  In the normalised variable `v`, with `L = D_c C_pre c'^{1/3}`, `M = Mker(·, τ_v)`
(`F_1 = L M`), the comparator `comp = (2^{2/3} v)^{1/2} e^{-2^{2/3} τ_v v}` (`F_2 = D_c C^up_sub c'^{-1/3} comp`),
`main = √π (2^{2/3} v)^{-1/2} e^{-2^{2/3}τ_v v}` and `g = √π (2^{2/3} v)^{-1/2}` (all extended by `0` for `v ≤ 0`),
the integrated `E4` representation `D_c (-ĥ_0) e^{c'L} = L I + D_c C^up_sub c'^{-1/3} J + E_o + E_t` splits as
`∫ L g - ∫ F_1 + ∫ F_2 + (P-term) + (J-term) + ∫ E_o + ∫ E_t`.  Adding the comb side
`Σ = ∫(F_1 - F_2) + e_2` (`E8 (iii)` + midpoint rule) leaves `∫ L g` and the four error integrals: `F_1, F_2` cancel
*exactly* (this is why `q_sub` must carry the same `C^up_sub` as `E4`, `qSub_mul_combAmp`) and the `x_split`-dependent
smooth main term is the single integral `∫ L g`. -/
theorem window_hat_decomp {s : Set ℝ} (hs : MeasurableSet s)
    (L D Cs I J M main g comp Eo Et : ℝ → ℝ) (c13 : ℝ)
    (hMg : ∀ v ∈ s, M v + main v = g v)
    (hI1 : IntegrableOn (fun v => L v * M v) s)
    (hI2 : IntegrableOn (fun v => D v * Cs v * c13 * comp v) s)
    (hG : IntegrableOn (fun v => L v * g v) s)
    (hP : IntegrableOn (fun v => L v * (I v - main v)) s)
    (hJ : IntegrableOn (fun v => D v * Cs v * c13 * (J v - comp v)) s)
    (hEo : IntegrableOn Eo s) (hEt : IntegrableOn Et s) :
    ∫ v in s, (L v * I v + D v * Cs v * c13 * J v + Eo v + Et v) =
      (∫ v in s, L v * g v) - (∫ v in s, L v * M v) + (∫ v in s, D v * Cs v * c13 * comp v) +
        (∫ v in s, L v * (I v - main v)) + (∫ v in s, D v * Cs v * c13 * (J v - comp v)) +
        (∫ v in s, Eo v) + ∫ v in s, Et v := by
  have hpt : ∀ v ∈ s, L v * I v + D v * Cs v * c13 * J v + Eo v + Et v =
      L v * g v - L v * M v + D v * Cs v * c13 * comp v + L v * (I v - main v) +
        D v * Cs v * c13 * (J v - comp v) + Eo v + Et v := by
    intro v hv
    have := hMg v hv
    have h' : g v = M v + main v := this.symm
    rw [h']; ring
  rw [setIntegral_congr_fun hs hpt]
  have h1 : IntegrableOn (fun v => L v * g v - L v * M v) s := hG.sub hI1
  have h2 : IntegrableOn (fun v => L v * g v - L v * M v + D v * Cs v * c13 * comp v) s := h1.add hI2
  have h3 : IntegrableOn (fun v => L v * g v - L v * M v + D v * Cs v * c13 * comp v +
      L v * (I v - main v)) s := h2.add hP
  have h4 : IntegrableOn (fun v => L v * g v - L v * M v + D v * Cs v * c13 * comp v +
      L v * (I v - main v) + D v * Cs v * c13 * (J v - comp v)) s := h3.add hJ
  have h5 : IntegrableOn (fun v => L v * g v - L v * M v + D v * Cs v * c13 * comp v +
      L v * (I v - main v) + D v * Cs v * c13 * (J v - comp v) + Eo v) s := h4.add hEo
  rw [integral_add h5 hEt, integral_add h4 hEo, integral_add h3 hJ, integral_add h2 hP,
    integral_add h1 hI2, integral_sub hG hI1]

/-! ### 7. The assembly of `c14_vacuum` from its named pieces -/

/-- Generic A5 assembly triangle inequality for any shift source `src`, envelope `h`, and positive
normalisation `Fc` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem c14_assembly_gen (src : ShiftSource) (h : ℂ → ℂ) {Fc c d : ℝ} (hF : 0 < Fc) (hc : 0 < c)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : IntegrableOn (fun t => envProfile c h t * src.cardyV (c / 12) t) (Ioi 0))
    (hh : IntegrableOn
      (fun t => hankelTransform src.w (envProfile c h) t * src.cardyV (c / 12) t) (Ioi 0))
    (Mband Wwin B eL eH eB eW eF : ℝ)
    (H_lobe : |∫ t in Ioc 0 a, (envProfile c h t -
        hankelTransform src.w (envProfile c h) t) * src.cardyV (c / 12) t| ≤ eL)
    (H_hband : |∫ t in Ioi b, hankelTransform src.w (envProfile c h) t * src.cardyV (c / 12) t| ≤ eH)
    (H_uband : |(∫ t in Ioi b, envProfile c h t * src.cardyV (c / 12) t) / Fc -
        c ^ (-(1 / 3) : ℝ) / cStar * Mband| ≤ eB)
    (H_win : |(∫ t in Ioc a b, (envProfile c h t -
        hankelTransform src.w (envProfile c h) t) * src.cardyV (c / 12) t) / Fc + d -
        c ^ (-(1 / 3) : ℝ) / cStar * Wwin| ≤ eW)
    (H_fp : |Wwin + Mband - B| ≤ eF) :
    |(-(src.gVac (c / 12) (upperTest src h c)) / π) / Fc + d -
        c ^ (-(1 / 3) : ℝ) / cStar * B| ≤
      eL / Fc + eH / Fc + eB + eW + c ^ (-(1 / 3) : ℝ) / cStar * eF := by
  have hK : 0 ≤ c ^ (-(1 / 3) : ℝ) / cStar := div_nonneg (Real.rpow_nonneg hc.le _) cStar_pos.le
  have hfun : IntegrableOn (fun t => (envProfile c h t -
      hankelTransform src.w (envProfile c h) t) * src.cardyV (c / 12) t) (Ioi 0) := by
    have := hu.sub hh
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]; ring
  have hbr : (-(src.gVac (c / 12) (upperTest src h c)) / π) =
      ∫ t in Ioi (0 : ℝ), (envProfile c h t -
        hankelTransform src.w (envProfile c h) t) * src.cardyV (c / 12) t :=
    neg_gVac_div_pi src _ c hu hh
  rw [hbr]
  rw [integral_Ioi_split3 ha hab hfun]
  have hb : 0 ≤ b := ha.trans hab
  have hu' : IntegrableOn (fun t => envProfile c h t * src.cardyV (c / 12) t) (Ioi b) :=
    hu.mono_set (Ioi_subset_Ioi hb)
  have hh' : IntegrableOn
      (fun t => hankelTransform src.w (envProfile c h) t * src.cardyV (c / 12) t) (Ioi b) :=
    hh.mono_set (Ioi_subset_Ioi hb)
  have hsplit : (∫ t in Ioi b, (envProfile c h t -
        hankelTransform src.w (envProfile c h) t) * src.cardyV (c / 12) t) =
      (∫ t in Ioi b, envProfile c h t * src.cardyV (c / 12) t) -
        ∫ t in Ioi b, hankelTransform src.w (envProfile c h) t * src.cardyV (c / 12) t := by
    rw [← integral_sub hu' hh']
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  rw [hsplit]
  set Lb := ∫ t in Ioc 0 a, (envProfile c h t -
    hankelTransform src.w (envProfile c h) t) * src.cardyV (c / 12) t with hLb
  set Wn := ∫ t in Ioc a b, (envProfile c h t -
    hankelTransform src.w (envProfile c h) t) * src.cardyV (c / 12) t with hWn
  set Ub := ∫ t in Ioi b, envProfile c h t * src.cardyV (c / 12) t with hUb
  set Hb := ∫ t in Ioi b, hankelTransform src.w (envProfile c h) t * src.cardyV (c / 12) t with hHb
  have e1 : |Lb / Fc| ≤ eL / Fc := by
    rw [abs_div, abs_of_pos hF]; exact div_le_div_of_nonneg_right H_lobe hF.le
  have e2 : |Hb / Fc| ≤ eH / Fc := by
    rw [abs_div, abs_of_pos hF]; exact div_le_div_of_nonneg_right H_hband hF.le
  have e5 : |c ^ (-(1 / 3) : ℝ) / cStar * (Wwin + Mband - B)| ≤ c ^ (-(1 / 3) : ℝ) / cStar * eF := by
    rw [abs_mul, abs_of_nonneg hK]; exact mul_le_mul_of_nonneg_left H_fp hK
  have key : (Lb + Wn + (Ub - Hb)) / Fc + d - c ^ (-(1 / 3) : ℝ) / cStar * B =
      Lb / Fc - Hb / Fc +
        ((Ub / Fc - c ^ (-(1 / 3) : ℝ) / cStar * Mband) +
          (Wn / Fc + d - c ^ (-(1 / 3) : ℝ) / cStar * Wwin) +
          c ^ (-(1 / 3) : ℝ) / cStar * (Wwin + Mband - B)) := by
    field_simp
    ring
  rw [key]
  have t1 := abs_sub (Lb / Fc) (Hb / Fc)
  have t2 := abs_add_three (Ub / Fc - c ^ (-(1 / 3) : ℝ) / cStar * Mband)
    (Wn / Fc + d - c ^ (-(1 / 3) : ℝ) / cStar * Wwin)
    (c ^ (-(1 / 3) : ℝ) / cStar * (Wwin + Mband - B))
  have t3 := abs_add_le (Lb / Fc - Hb / Fc)
    ((Ub / Fc - c ^ (-(1 / 3) : ℝ) / cStar * Mband) +
      (Wn / Fc + d - c ^ (-(1 / 3) : ℝ) / cStar * Wwin) +
      c ^ (-(1 / 3) : ℝ) / cStar * (Wwin + Mband - B))
  linarith

/-- **General-weight A5 assembly** (`cts:upper-vac`, `ctu:upper-transfer`) over `D : UpperDatum`. -/
theorem c14_assemblyOf (D : UpperDatum) (P : UpperParams) {c d : ℝ} (hc : 0 < c) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : IntegrableOn (fun t => envProfile c (h0Of D P c d) t * VkerOf D c t) (Ioi 0))
    (hh : IntegrableOn
      (fun t => hankelTransform (srcOf D).w (envProfile c (h0Of D P c d)) t * VkerOf D c t) (Ioi 0))
    (Mband Wwin B eL eH eB eW eF : ℝ)
    (H_lobe : |∫ t in Ioc 0 a, (envProfile c (h0Of D P c d) t -
        hankelTransform (srcOf D).w (envProfile c (h0Of D P c d)) t) * VkerOf D c t| ≤ eL)
    (H_hband : |∫ t in Ioi b,
        hankelTransform (srcOf D).w (envProfile c (h0Of D P c d)) t * VkerOf D c t| ≤ eH)
    (H_uband : |(∫ t in Ioi b, envProfile c (h0Of D P c d) t * VkerOf D c t) / FcOf D c -
        c ^ (-(1 / 3) : ℝ) / cStar * Mband| ≤ eB)
    (H_win : |(∫ t in Ioc a b, (envProfile c (h0Of D P c d) t -
        hankelTransform (srcOf D).w (envProfile c (h0Of D P c d)) t) * VkerOf D c t) / FcOf D c + d -
        c ^ (-(1 / 3) : ℝ) / cStar * Wwin| ≤ eW)
    (H_fp : |Wwin + Mband - B| ≤ eF) :
    |(-((srcOf D).gVac (c / 12) (upperTest (srcOf D) (h0Of D P c d) c)) / π) / FcOf D c + d -
        c ^ (-(1 / 3) : ℝ) / cStar * B| ≤
      eL / FcOf D c + eH / FcOf D c + eB + eW + c ^ (-(1 / 3) : ℝ) / cStar * eF :=
  by
  have e : ∀ t, VkerOf D c t = (srcOf D).cardyV (c / 12) t := fun t =>
    (Mixtures.ofProblem_cardyV D.prob (c / 12) t).symm
  simp only [e] at hu hh H_lobe H_hband H_uband H_win
  exact c14_assembly_gen (srcOf D) (h0Of D P c d) (FcOf_pos D hc) hc ha hab hu hh
    Mband Wwin B eL eH eB eW eF H_lobe H_hband H_uband H_win H_fp

/-- **A5, assembly (the shape of `c14_vacuum`).**  For the concrete comb `h_0 = ℰ_δ B_D` (`h0Vir P`), `u = envProfile`,
`ĥ = hankelTransform`, `V = Vker`, normalisation `F = FcVir`, and split points `a = t(x_-)`, `b = t(x_split)`
(`0 ≤ a ≤ b`), the five named hypotheses are the unproved intermediate steps (none restates the conclusion):

* `H_lobe` (`E9`): `|∫_{(0,a]} (u - ĥ) V| ≤ eL`; with `FcVir c = FcConst c^{5/6}` (`FcVir_eq`) this is `O(c^{-4/3})`
  after normalisation (`eL/FcVir ≤ C c^{-4/3}`);
* `H_hband` (`E3`): `|∫_{(b,∞)} ĥ V| ≤ eH`, `eH = C c^{-4/3} FcVir`;
* `H_uband` (`E6`, Cardy `V`, one IBP in `cos(2π M_c + π/2)` with `E1`'s `M_c'` bounds): the comb on the band equals
  `c'^{-1/3}/c_* · M_band` with `M_band = α_C ∫_{y_split}^1 W_slit |F_δ(iy)| (1 + ε_tip + R_δ) dy/y²`;
* `H_win` (`E4, E4b, E4c, E7, E8, E10`, `tipShared_d`; the exact `F_1`/`F_2` cancellation `window_hat_decomp`): the window
  integral is `-d + c'^{-1/3}/c_* · W_win` where `W_win` is the window's smooth main functional (`Fp ∫ f_* (G_geo+H_tip)`
  plus `∫ L_c g`, of C14 (a)-(d));
* `H_fp` (`pm:tip-match` in the Hadamard limit, `cts:Jpf`): `W_win + M_band = 𝖡[F_δ]` -- the **`x_split`
  cancellation**, `x_split`-independent at fixed `c', δ`.

The error bookkeeping is then the triangle inequality, with the `-d` entering only through `H_win`. -/
theorem c14_assembly (P : UpperParams) {c d : ℝ} (hc : 0 < c) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : IntegrableOn (fun t => envProfile c (h0Vir P c d) t * Vker c t) (Ioi 0))
    (hh : IntegrableOn
      (fun t => hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t) (Ioi 0))
    (Mband Wwin B eL eH eB eW eF : ℝ)
    (H_lobe : |∫ t in Ioc 0 a, (envProfile c (h0Vir P c d) t -
        hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t) * Vker c t| ≤ eL)
    (H_hband : |∫ t in Ioi b, hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t * Vker c t| ≤ eH)
    (H_uband : |(∫ t in Ioi b, envProfile c (h0Vir P c d) t * Vker c t) / FcVir c -
        c ^ (-(1 / 3) : ℝ) / cStar * Mband| ≤ eB)
    (H_win : |(∫ t in Ioc a b, (envProfile c (h0Vir P c d) t -
        hankelTransform srcVir.w (envProfile c (h0Vir P c d)) t) * Vker c t) / FcVir c + d -
        c ^ (-(1 / 3) : ℝ) / cStar * Wwin| ≤ eW)
    (H_fp : |Wwin + Mband - B| ≤ eF) :
    |(-(srcVir.gVac (c / 12) (upperTest srcVir (h0Vir P c d) c)) / π) / FcVir c + d -
        c ^ (-(1 / 3) : ℝ) / cStar * B| ≤
      eL / FcVir c + eH / FcVir c + eB + eW + c ^ (-(1 / 3) : ℝ) / cStar * eF :=
  c14_assembly_gen srcVir (h0Vir P c d) (FcVir_pos hc) hc ha hab hu hh
    Mband Wwin B eL eH eB eW eF H_lobe H_hband H_uband H_win H_fp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.qSubOf_mul_combAmpOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qSubOf_mul_combAmpOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.FcOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FcOf_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.FcConstOf_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FcConstOf_pos

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.FcOf_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FcOf_pos

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.lobe_over_FcOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lobe_over_FcOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.c14_assemblyOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_assemblyOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.qSub_mul_combAmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qSub_mul_combAmp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.upsilon_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upsilon_cancel

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.tip_exponent_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tip_exponent_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.FcVir_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FcVir_eq

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.lobe_over_Fc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lobe_over_Fc

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.window_hat_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_hat_decomp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.c14_assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c14_assembly

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
