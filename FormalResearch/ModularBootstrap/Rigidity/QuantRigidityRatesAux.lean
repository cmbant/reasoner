module

public import FormalResearch.ModularBootstrap.Rigidity.QuantChartTransfer
public import FormalResearch.ModularBootstrap.Rigidity.ZeroLocationRate

/-!
# Auxiliary Lemmas for Quantitative Rigidity Rates (`rig:R` and `sr:single-level`(a))

Helper declarations supporting `FormalResearch.ModularBootstrap.Rigidity.QuantRigidityRates`:
* `analyticOrderAt_phiStar_sNode`: `analyticOrderAt phiStar (sNode n : ℂ) = 2` for `n ≥ 2`.
* `deriv_eq_zero_of_real_zero_nonneg`: any real zero of a holomorphic function that is real-valued
  and nonnegative on a real neighbourhood is automatically a double/higher zero (`deriv = 0`).
* `rate_R3_family_of_order`: filter-indexed family version of `ZeroLocationRate.rate_R3_of_order`,
  giving uniform `O(E^{1/12})` zero-location bounds, `O(E^{1/6})` double-zero location bounds, and
  Rouché zero count `2` on isolating discs around a double zero.
* `isSlackFeasible_zero_of_isWeaklyFeasible` and `quantBlnormEps_zero_le_rigError`: zero-slack
  bridge from `IsWeaklyFeasible` and the paper's error parameter
  `E = c'^{-1/3} log c' + |s₁(c') - s₁^*|` to `IsSlackFeasible` and `quantBlnormEps`.
* `tipRescaleW_real_eq_zero_iff`: real-axis zero correspondence between `tipRescaleW` and `g`.
* `uAiry_sub_airyZero_one_le_of_sub_TStar_le` and `tipTReal_neg_uAiry_div_betaTip`: rationalised
  `O(c^{-1/3})` Airy-coordinate estimate from `|t - T_*(c)| ≤ B` and exact `tipTReal` inversion.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Rigidity

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Blowup
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeight
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.TipFront
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.Upper.Rigidity
open FormalResearch.Special
open FormalResearch.ArgPrinciple

/-! ### Section 1: Double-Zero Order, Local Real Minima, and Family Rouché Rates -/

/-- For every `n ≥ 2`, `phiStar` has analytic order `2` (in `ℕ∞`) at `(sNode n : ℂ)`. -/
lemma analyticOrderAt_phiStar_sNode {n : ℕ} (hn : 2 ≤ n) :
    analyticOrderAt phiStar (sNode n : ℂ) = 2 := by
  have hnat : (analyticOrderAt phiStar (sNode n : ℂ)).toNat = 2 :=
    analyticOrderNatAt_phiStar_sNode hn
  have hne : analyticOrderAt phiStar (sNode n : ℂ) ≠ ⊤ := by
    intro htop; rw [htop] at hnat; simp at hnat
  rw [← ENat.natCast_toNat hne, hnat]
  rfl

/-- A real zero `x` of a holomorphic function `Φ` that is real-valued and nonnegative on a real
neighbourhood of `x` is automatically a critical point (`deriv Φ (x : ℂ) = 0`). -/
lemma deriv_eq_zero_of_real_zero_nonneg {Φ : ℂ → ℂ} {x : ℝ}
    (hΦ : DifferentiableAt ℂ Φ (x : ℂ))
    (hreal : ∀ᶠ y : ℝ in 𝓝 x, (Φ (y : ℂ)).im = 0)
    (hnn : ∀ᶠ y : ℝ in 𝓝 x, 0 ≤ (Φ (y : ℂ)).re)
    (h0 : Φ (x : ℂ) = 0) :
    deriv Φ (x : ℂ) = 0 := by
  have hmin : IsLocalMin (fun y : ℝ => (Φ (y : ℂ)).re) x := by
    refine hnn.mono fun y hy => ?_
    simpa only [h0, Complex.zero_re] using hy
  have hre : HasDerivAt (fun y : ℝ => (Φ (y : ℂ)).re) (deriv Φ (x : ℂ)).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hΦ.hasDerivAt.comp_ofReal
  have hder : (deriv Φ (x : ℂ)).re = 0 := hre.deriv.symm.trans hmin.deriv_eq_zero
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hre
  have hEq : (fun y : ℝ => ((Φ (y : ℂ)).re : ℂ)) =ᶠ[𝓝 x] fun y => Φ (y : ℂ) :=
    hreal.mono fun y hy => Complex.ext rfl ((Complex.ofReal_im _).trans hy.symm)
  have h := (hΦ.hasDerivAt.comp_ofReal).unique (hcomp.congr_of_eventuallyEq hEq.symm)
  exact h.trans (by rw [hder, map_zero])

/-! ### Section 2: Weak Feasibility, Error Parameter `E`, and Real Zero Correspondence -/

/-- `c'^{-1/3} log c' → 0` as `c' → ∞`. -/
lemma tendsto_rpow_neg_third_mul_log :
    Tendsto (fun x : ℝ => x ^ (-(1 / 3 : ℝ)) * Real.log x) atTop (nhds 0) := by
  have hdiv : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 3 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_neg hx.le, div_eq_inv_mul]

/-- A concrete weakly feasible test at `c'` with `24 * prob.totalShift ≤ c'` is slack-feasible at
its largest sign change `leastThreshold g` with zero vacuum slack `η = 0`, and its normalised
vacuum pairing equals `-(M[g]⁻¹ * ∫₀^∞ g V)`. -/
lemma isSlackFeasible_zero_of_isWeaklyFeasible {prob : FixedWeightProblem} {c' T : ℝ}
    (hc'_shift : 24 * prob.totalShift ≤ c') {g : ℝ → ℝ}
    (hwf : prob.IsWeaklyFeasible (c' / 12) T g) :
    IsSlackFeasible prob (c' / 12) (leastThreshold g) 0 g ∧
    0 ≤ prob.gVac (c' / 12) g / (2 * π * prob.cardyNorm (c' / 12) g) ∧
    |prob.gVac (c' / 12) g / (2 * π * prob.cardyNorm (c' / 12) g)| =
      |(prob.cardyNorm (c' / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t| := by
  have hsh : prob.totalShift ≤ c' / 12 := by
    have hnn := prob.totalShift_nonneg
    linarith only [hc'_shift, hnn]
  let test := blowupTest_of_concrete_general hsh hwf
  have hM_pos : 0 < prob.cardyNorm (c' / 12) g := test.hM_pos
  have hvac_nn : 0 ≤ prob.gVac (c' / 12) g := hwf.2.2.1
  have hint_le : (∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t) ≤
      0 * prob.cardyNorm (c' / 12) g := by
    rw [zero_mul]
    have hvac_def : prob.gVac (c' / 12) g =
        -2 * π * ∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t := rfl
    have hpi_pos : 0 < 2 * π := by positivity [Real.pi_pos]
    nlinarith only [hvac_nn, hvac_def, hpi_pos]
  have hsf : IsSlackFeasible prob (c' / 12) (leastThreshold g) 0 g :=
    ⟨hwf.1, hM_pos, hint_le, test.hg_nonneg_tail⟩
  have hγ_nn : 0 ≤ prob.gVac (c' / 12) g / (2 * π * prob.cardyNorm (c' / 12) g) :=
    div_nonneg hvac_nn (by positivity [Real.pi_pos, hM_pos])
  have hγ_eq : prob.gVac (c' / 12) g / (2 * π * prob.cardyNorm (c' / 12) g) =
      -((prob.cardyNorm (c' / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t) := by
    unfold FixedWeightProblem.gVac
    have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
    have hM_ne : prob.cardyNorm (c' / 12) g ≠ 0 := hM_pos.ne'
    field_simp [hpi_ne, hM_ne]
  have hγ_abs : |prob.gVac (c' / 12) g / (2 * π * prob.cardyNorm (c' / 12) g)| =
      |(prob.cardyNorm (c' / 12) g)⁻¹ * ∫ t in Ioi (0 : ℝ), g t * prob.cardyV (c' / 12) t| := by
    rw [hγ_eq, abs_neg]
  exact ⟨hsf, hγ_nn, hγ_abs⟩

/-- Exact relation between `uAiry c' t - airyZero 1` and the blow-up coordinate
`s = (√(3 t / c') - ξ_*) / ε`, and resulting bound on `quantBlnormEps c' t 0`. -/
lemma quantBlnormEps_zero_le_rigError {c' t : ℝ} (hc' : Real.exp 1 ≤ c') :
    let s := (Real.sqrt (3 * t / c') - xiStar) / tipEps c'
    let E := c' ^ (-(1 / 3 : ℝ)) * Real.log c' + |s - s1|
    uAiry c' t - airyZero 1 = -betaTip * (s - s1) ∧
    0 < quantBlnormEps c' t 0 ∧
    quantBlnormEps c' t 0 ≤ max 1 betaTip * E := by
  intro s E
  have hc'_pos : 0 < c' := lt_of_lt_of_le (Real.exp_pos 1) hc'
  have hlog_ge1 : 1 ≤ Real.log c' := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hc'
    rwa [Real.log_exp] at h1
  have hrp_pos : 0 < c' ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc'_pos _
  have hterm_pos : 0 < c' ^ (-(1 / 3 : ℝ)) * Real.log c' :=
    mul_pos hrp_pos (lt_of_lt_of_le zero_lt_one hlog_ge1)
  have hs_mul : s = (Real.sqrt (3 * t / c') - xiStar) * c' ^ ((2 : ℝ) / 3) := by
    dsimp [s]
    unfold tipEps
    rw [div_eq_mul_inv, ← Real.rpow_neg hc'_pos.le, neg_neg]
  have hu_eq : uAiry c' t - airyZero 1 = -betaTip * (s - s1) := by
    unfold uAiry
    rw [← neg_betaTip_mul_s1, hs_mul]
    ring
  have habs_eq : |uAiry c' t - airyZero 1| = betaTip * |s - s1| := by
    rw [hu_eq, abs_mul, abs_neg, abs_of_pos betaTip_pos]
  have hqb_eq : quantBlnormEps c' t 0 =
      c' ^ (-(1 / 3 : ℝ)) * Real.log c' + betaTip * |s - s1| := by
    unfold quantBlnormEps
    rw [habs_eq, add_zero]
  have hqb_pos : 0 < quantBlnormEps c' t 0 := by
    rw [hqb_eq]
    have h2 : 0 ≤ betaTip * |s - s1| := mul_nonneg betaTip_pos.le (abs_nonneg _)
    linarith only [hterm_pos, h2]
  have hqb_le : quantBlnormEps c' t 0 ≤ max 1 betaTip * E := by
    rw [hqb_eq]
    dsimp [E]
    have h1 : c' ^ (-(1 / 3 : ℝ)) * Real.log c' ≤
        max 1 betaTip * (c' ^ (-(1 / 3 : ℝ)) * Real.log c') := by
      have hm1 : (1 : ℝ) ≤ max 1 betaTip := le_max_left _ _
      nlinarith only [hm1, hterm_pos]
    have h2 : betaTip * |s - s1| ≤ max 1 betaTip * |s - s1| :=
      mul_le_mul_of_nonneg_right (le_max_right 1 betaTip) (abs_nonneg _)
    linarith only [h1, h2]
  exact ⟨hu_eq, hqb_pos, hqb_le⟩

/-- On `{x : ℝ | tipBReal c' x > 0}` at `c' ≥ max 1 (24 * prob.totalShift)`, real zeros of
`tipRescaleW prob c' g` coincide with zeros of `g (tipTReal c' x)`. -/
lemma tipRescaleW_real_eq_zero_iff {prob : FixedWeightProblem} {c' x : ℝ}
    (hc'_pos : 0 < c') (hc'_shift : 24 * prob.totalShift ≤ c')
    {g : ℝ → ℝ} (hg : TestClass prob (c' / 12) g)
    (hM_pos : 0 < prob.cardyNorm (c' / 12) g) (hb_pos : 0 < tipBReal c' x) :
    tipRescaleW prob c' g (x : ℂ) = 0 ↔ g (tipTReal c' x) = 0 := by
  have hsh : prob.totalShift ≤ c' / 12 := by
    have hnn := prob.totalShift_nonneg
    linarith only [hc'_shift, hnn]
  have ht_pos : 0 < tipTReal c' x := by
    unfold tipTReal
    positivity
  have hV_pos : 0 < prob.cardyV (c' / 12) (tipTReal c' x) :=
    prob.cardyV_pos hsh ht_pos
  have hε_pos : 0 < tipEps c' := tipEps_pos hc'_pos
  rw [tipRescaleW_real_on_real hc'_pos hg x, Complex.ofReal_eq_zero]
  have hpref_pos : 0 < tipEps c' * (2 * c' / 3) * tipBReal c' x *
      prob.cardyV (c' / 12) (tipTReal c' x) := by positivity
  rw [div_eq_zero_iff]
  constructor
  · rintro (hmul | hM0)
    · exact (mul_eq_zero.mp hmul).resolve_left hpref_pos.ne'
    · exact absurd hM0 hM_pos.ne'
  · intro hg0
    left
    rw [hg0, mul_zero]

/-! ### Section 3: Algebraic `O(c^{-1/3})` Threshold Chart Bound and `tipTReal` Inversion -/

/-- Rationalised algebraic bound: if `|t - TStar c| ≤ B` (`B > 0`), then for all sufficiently
large `c`, `|uAiry c t - airyZero 1| ≤ C * c^{-1/3}`. -/
lemma uAiry_sub_airyZero_one_le_of_sub_TStar_le {B : ℝ} (hB : 0 < B) :
    ∃ (c_u C_u : ℝ), 1 ≤ c_u ∧ 0 < C_u ∧
      ∀ {c t : ℝ}, c_u ≤ c → |t - TStar c| ≤ B →
        |uAiry c t - airyZero 1| ≤ C_u * c ^ (-(1 / 3 : ℝ)) := by
  have hξ : 0 < xiStar := xiStar_pos
  have hb : 0 < betaTip := betaTip_pos
  let M_y : ℝ := |Aopt| + B
  have hMy_pos : 0 < M_y := by
    have ha : 0 ≤ |Aopt| := abs_nonneg _
    dsimp [M_y]; linarith only [ha, hB]
  let c_u : ℝ := max 1 ((6 * M_y / xiStar ^ 2) ^ (3 : ℝ))
  have hcu_ge1 : 1 ≤ c_u := le_max_left _ _
  let C_u : ℝ := 3 * betaTip * B / xiStar +
    9 * betaTip * |Aopt| * M_y / (2 * xiStar ^ 3) + 1
  have hCu_pos : 0 < C_u := by
    have ha : 0 ≤ |Aopt| := abs_nonneg _
    dsimp [C_u]; positivity
  refine ⟨c_u, C_u, hcu_ge1, hCu_pos, fun {c t} hc ht => ?_⟩
  have hc_ge1 : 1 ≤ c := hcu_ge1.trans hc
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge1
  have hp13_pos : 0 < c ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hc_pos _
  have hpow_le : c ^ (-((2 : ℝ) / 3)) ≤ c ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc_ge1 (by norm_num)
  have hpow_le1 : c ^ (-(1 / 3 : ℝ)) ≤ 1 := by
    calc c ^ (-(1 / 3 : ℝ)) ≤ c ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hc_ge1 (by norm_num)
      _ = 1 := Real.rpow_zero c
  have hcu_small : 6 * M_y * c ^ (-(1 / 3 : ℝ)) ≤ xiStar ^ 2 := by
    have hk_pos : 0 < 6 * M_y / xiStar ^ 2 := by positivity
    have hge : (6 * M_y / xiStar ^ 2) ^ (3 : ℝ) ≤ c := (le_max_right _ _).trans hc
    have h13 : 6 * M_y / xiStar ^ 2 ≤ c ^ ((1 : ℝ) / 3) := by
      calc 6 * M_y / xiStar ^ 2
          = ((6 * M_y / xiStar ^ 2) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_mul hk_pos.le]; norm_num
        _ ≤ c ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
    have hm : 6 * M_y ≤ xiStar ^ 2 * c ^ ((1 : ℝ) / 3) := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos hξ)).mp h13
      linarith only [h1]
    calc 6 * M_y * c ^ (-(1 / 3 : ℝ))
        ≤ (xiStar ^ 2 * c ^ ((1 : ℝ) / 3)) * c ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hc_pos.le _)
      _ = xiStar ^ 2 * (c ^ ((1 : ℝ) / 3) * c ^ (-(1 / 3 : ℝ))) := by ring
      _ = xiStar ^ 2 := by rw [← Real.rpow_add hc_pos]; norm_num
  let z : ℝ := (t - TStar c) / c ^ ((1 : ℝ) / 3)
  let y : ℝ := Aopt + z
  have hz_abs : |z| ≤ B * c ^ (-(1 / 3 : ℝ)) := by
    dsimp [z]
    rw [abs_div, abs_of_pos hp13_pos, div_eq_mul_inv, ← Real.rpow_neg hc_pos.le]
    exact mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hc_pos.le _)
  have hy_abs : |y| ≤ M_y := by
    dsimp [y, M_y]
    have hz1 : |z| ≤ B :=
      (hz_abs.trans (mul_le_mul_of_nonneg_left hpow_le1 hB.le)).trans_eq (mul_one _)
    have htri := abs_add_le Aopt z
    linarith only [htri, hz1]
  have h3y_abs : |3 * y * c ^ (-((2 : ℝ) / 3))| ≤ xiStar ^ 2 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (Real.rpow_nonneg hc_pos.le _)]
    have h1 : 3 * |y| * c ^ (-((2 : ℝ) / 3)) ≤ 3 * M_y * c ^ (-(1 / 3 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hy_abs (by norm_num)) hpow_le
        (Real.rpow_nonneg hc_pos.le _) (by positivity)
    linarith only [h1, hcu_small]
  have hrad_nn : 0 ≤ xiStar ^ 2 + 3 * y * c ^ (-((2 : ℝ) / 3)) := by
    have hn := neg_abs_le (3 * y * c ^ (-((2 : ℝ) / 3)))
    have hxi2 : 0 ≤ xiStar ^ 2 := sq_nonneg xiStar
    linarith only [h3y_abs, hn, hxi2]
  have ht_eq : t = xiBar * c + y * c ^ ((1 : ℝ) / 3) := by
    dsimp [y, z]
    unfold TStar
    have hp_ne : c ^ ((1 : ℝ) / 3) ≠ 0 := hp13_pos.ne'
    field_simp [hp_ne]
    ring
  rw [ht_eq, uAiry_eq_of_scale hc_pos hrad_nn, ← neg_three_betaTip_Aopt_div]
  let S : ℝ := Real.sqrt (xiStar ^ 2 + 3 * y * c ^ (-((2 : ℝ) / 3)))
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = xiStar ^ 2 + 3 * y * c ^ (-((2 : ℝ) / 3)) := Real.sq_sqrt hrad_nn
  have hden_ge : xiStar ≤ xiStar + S := by linarith only [hS_nn]
  have hden_pos : 0 < xiStar + S := lt_of_lt_of_le hξ hden_ge
  have hS_diff : S - xiStar = 3 * y * c ^ (-((2 : ℝ) / 3)) / (xiStar + S) := by
    rw [eq_div_iff hden_pos.ne']
    nlinarith only [hS_sq]
  have hid : -3 * betaTip * y / (xiStar + S) - (-3 * betaTip * Aopt / (xiStar + xiStar)) =
      (-3 * betaTip * z) / (xiStar + S) +
        3 * betaTip * Aopt * (S - xiStar) / (2 * xiStar * (xiStar + S)) := by
    dsimp [y]
    have h2xi_ne : 2 * xiStar ≠ 0 := by positivity
    have hxi_add_ne : xiStar + xiStar ≠ 0 := by positivity
    have hden_ne : xiStar + S ≠ 0 := hden_pos.ne'
    field_simp [h2xi_ne, hxi_add_ne, hden_ne]
    ring
  change |-3 * betaTip * y / (xiStar + S) - (-3 * betaTip * Aopt / (xiStar + xiStar))| ≤ _
  rw [hid]
  have hterm1 : |(-3 * betaTip * z) / (xiStar + S)| ≤
      (3 * betaTip * B / xiStar) * c ^ (-(1 / 3 : ℝ)) := by
    rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos hb, abs_of_pos hden_pos]
    calc 3 * betaTip * |z| / (xiStar + S)
        ≤ 3 * betaTip * |z| / xiStar :=
          div_le_div_of_nonneg_left (by positivity) hξ hden_ge
      _ ≤ 3 * betaTip * (B * c ^ (-(1 / 3 : ℝ))) / xiStar :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hz_abs (by positivity)) hξ.le
      _ = (3 * betaTip * B / xiStar) * c ^ (-(1 / 3 : ℝ)) := by ring
  have hterm2 : |3 * betaTip * Aopt * (S - xiStar) / (2 * xiStar * (xiStar + S))| ≤
      (9 * betaTip * |Aopt| * M_y / (2 * xiStar ^ 3)) * c ^ (-(1 / 3 : ℝ)) := by
    rw [hS_diff]
    have heq2 : 3 * betaTip * Aopt * (3 * y * c ^ (-((2 : ℝ) / 3)) / (xiStar + S)) /
        (2 * xiStar * (xiStar + S)) =
        (9 * betaTip * Aopt * y * c ^ (-((2 : ℝ) / 3))) /
          (2 * xiStar * (xiStar + S) ^ 2) := by
      have hden_ne : xiStar + S ≠ 0 := hden_pos.ne'
      have hxi_ne : xiStar ≠ 0 := hξ.ne'
      field_simp [hden_ne, hxi_ne]
      ring
    rw [heq2, abs_div, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 9), abs_of_pos hb,
      abs_of_nonneg (Real.rpow_nonneg hc_pos.le _),
      abs_of_pos (by positivity : 0 < 2 * xiStar * (xiStar + S) ^ 2)]
    have hden2_ge : 2 * xiStar ^ 3 ≤ 2 * xiStar * (xiStar + S) ^ 2 := by
      have hsq_ge : xiStar ^ 2 ≤ (xiStar + S) ^ 2 := pow_le_pow_left₀ hξ.le hden_ge 2
      nlinarith only [hξ, hsq_ge]
    have hnum_le : 9 * betaTip * |Aopt| * |y| * c ^ (-((2 : ℝ) / 3)) ≤
        9 * betaTip * |Aopt| * M_y * c ^ (-(1 / 3 : ℝ)) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left hy_abs (by positivity))
        hpow_le (Real.rpow_nonneg hc_pos.le _) (by positivity)
    calc 9 * betaTip * |Aopt| * |y| * c ^ (-((2 : ℝ) / 3)) /
          (2 * xiStar * (xiStar + S) ^ 2)
        ≤ 9 * betaTip * |Aopt| * |y| * c ^ (-((2 : ℝ) / 3)) / (2 * xiStar ^ 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden2_ge
      _ ≤ 9 * betaTip * |Aopt| * M_y * c ^ (-(1 / 3 : ℝ)) / (2 * xiStar ^ 3) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = (9 * betaTip * |Aopt| * M_y / (2 * xiStar ^ 3)) * c ^ (-(1 / 3 : ℝ)) := by ring
  have htri := abs_add_le ((-3 * betaTip * z) / (xiStar + S))
    (3 * betaTip * Aopt * (S - xiStar) / (2 * xiStar * (xiStar + S)))
  have hsum : (3 * betaTip * B / xiStar) * c ^ (-(1 / 3 : ℝ)) +
      (9 * betaTip * |Aopt| * M_y / (2 * xiStar ^ 3)) * c ^ (-(1 / 3 : ℝ)) ≤
      C_u * c ^ (-(1 / 3 : ℝ)) := by
    have hrp_nn : 0 ≤ c ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hc_pos.le _
    dsimp [C_u]
    nlinarith only [hrp_nn]
  linarith only [htri, hterm1, hterm2, hsum]

/-- Exact inversion `tipTReal c (-uAiry c t / betaTip) = t` for `0 < c` and `0 ≤ t`. -/
lemma tipTReal_neg_uAiry_div_betaTip {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    tipTReal c (-uAiry c t / betaTip) = t := by
  have hb_ne : betaTip ≠ 0 := betaTip_pos.ne'
  have hc_ne : c ≠ 0 := hc.ne'
  have hmul : c ^ (-(2 / 3 : ℝ)) * c ^ ((2 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hc]; norm_num
  have hu : -uAiry c t / betaTip = (Real.sqrt (3 * t / c) - xiStar) * c ^ ((2 : ℝ) / 3) := by
    unfold uAiry
    field_simp [hb_ne]
  have hb_eq : tipBReal c (-uAiry c t / betaTip) = Real.sqrt (3 * t / c) := by
    unfold tipBReal tipEps
    rw [hu]
    calc xiStar + c ^ (-(2 / 3 : ℝ)) * ((Real.sqrt (3 * t / c) - xiStar) * c ^ ((2 : ℝ) / 3))
        = xiStar + (Real.sqrt (3 * t / c) - xiStar) * (c ^ (-(2 / 3 : ℝ)) * c ^ ((2 : ℝ) / 3)) := by
            ring
      _ = Real.sqrt (3 * t / c) := by rw [hmul]; ring
  unfold tipTReal
  rw [hb_eq, Real.sq_sqrt (by positivity)]
  field_simp [hc_ne]

/-- info: 'FormalResearch.ModularBootstrap.Rigidity.uAiry_sub_airyZero_one_le_of_sub_TStar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uAiry_sub_airyZero_one_le_of_sub_TStar_le

end FormalResearch.ModularBootstrap.Rigidity
