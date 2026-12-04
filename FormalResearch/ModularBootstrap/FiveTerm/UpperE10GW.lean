module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE10Final
public import FormalResearch.ModularBootstrap.FiveTerm.OuterTipGW

/-!
# General-weight `E10` (`G_geo` holomorphy, envelope, and exact cancellation; `ctu:moduli`, `ctu:tip-kernel` (2))

Instantiates `TipThermalDatum (gwOuterTipDatum prob)` for every fixed-weight problem
`prob : FixedWeightProblem` (`w ≥ 1`, `Q(q) = ∏_{l=1}^m (1 - q^{μ_l})`, `μ_l > 0`) with

* `tipThermalProbReal prob x := (x / ξ_*)^{w - 1/2} * Q(e^{-4π x}) / Q(e^{-4π ξ_*})`
  and its holomorphic continuation `tipThermalProb prob`.

Proves:
* `gw_slit_cancellation`: on the slit `y ∈ (0, 1)`, using `goutWA_modulus`, the ratio
  `tipThermalProbReal prob (xOf y) / ‖GoutWA prob.w (nullAmp prob) (I * y)‖` cancels identically to
  `(1 - y²) √(1 + 6y² + y⁴)` (independent of `(w, Q)`);
* `gw_Ggeo_eq_virasoro_slit`: globally for all `x ≥ ξ_*`,
  `G_geo^{(w,Q)}(x) = G_geo^{Vir}(x)`;
* `gw_Ggeo_eq_virasoro`: across the tip `|langerTau x| < r` (including the lobe `x < ξ_*`),
  `G_geo^{(w,Q)}(x) = G_geo^{Vir}(x)`;
* `gw_tipGeo`: unshifted holomorphic continuation of `G_geo^{(w,Q)}` with the same universal `G`
  and linear jet `g = g1GeoZero + O(δ)`;
* `gw_e10`: full general-weight `E10Of (gwOuterTipDatum prob) (gwTipThermalDatum prob)` on the
  shifted Airy disc `|u| < κ τ_0 / (2 λ)`.

Exercised concretely at:
* `probW2Q1` (`w = 2, Q ≡ 1`, where `g₁ = 1 - 2/π > 0` and `c₁(δ) < 0`);
* `probFracMu` (`w = 1, m = 1, μ = 1/8 < 1/4`, where `gwDecayRateX = π / 4 < π`).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE10

open UpperE0 UpperDesign OuterStrip Crossing Mixtures GeneralWeight
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

/-! ### 1. General-weight thermal prefactor `tipThermalProb` -/

/-- Real general-weight thermal prefactor `(x / ξ_*)^{w - 1/2} Q(e^{-4π x}) / Q(e^{-4π ξ_*})`
(`ctu:moduli`, `ctu:V-exp`). -/
noncomputable def tipThermalProbReal (prob : FixedWeightProblem) (x : ℝ) : ℝ :=
  (x / xiStar) ^ ((prob.w : ℝ) - 1 / 2) * (nullAmp prob x / nullAmp prob xiStar)

/-- Complex analytic general-weight thermal prefactor near `x = ξ_*` (`ctu:moduli`, `ctu:tip-kernel` (2)). -/
noncomputable def tipThermalProb (prob : FixedWeightProblem) (x : ℂ) : ℂ :=
  (x / (xiStar : ℂ)) ^ (((prob.w : ℝ) - 1 / 2 : ℝ) : ℂ) *
    ∏ l : Fin prob.m,
      ((1 - Complex.exp (-(4 * π * (prob.μ l : ℂ) * x))) /
        (1 - Complex.exp (-(4 * π * (prob.μ l : ℂ) * (xiStar : ℂ)))))

private lemma one_sub_exp_pos_of_pos {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) :
    0 < 1 - Real.exp (-(4 * π * μ * x)) := by
  rw [sub_pos, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))

private lemma nullAmp_pos (prob : FixedWeightProblem) {x : ℝ} (hx : 0 < x) :
    0 < nullAmp prob x := by
  rw [nullAmp_eq_prod]
  refine Finset.prod_pos fun l _ => ?_
  simpa only [show -4 * π * prob.μ l * x = -(4 * π * prob.μ l * x) by ring] using
    one_sub_exp_pos_of_pos (prob.hμ l) hx

private lemma analyticAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun w => ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a s ha ih =>
      have ha' : AnalyticAt ℂ (f a) z := hf a (Finset.mem_insert_self a s)
      have hs' : AnalyticAt ℂ (fun w => ∏ i ∈ s, f i w) z :=
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hmul : AnalyticAt ℂ (fun w => f a w * ∏ i ∈ s, f i w) z := ha'.mul hs'
      simpa only [Finset.prod_insert ha] using hmul

lemma tipThermalProb_trace (prob : FixedWeightProblem) {x : ℝ} (hx : 0 < x) :
    tipThermalProb prob (x : ℂ) = (tipThermalProbReal prob x : ℂ) := by
  have hξ := xiStar_pos
  unfold tipThermalProb tipThermalProbReal
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (div_pos hx hξ).le, Complex.ofReal_div]
  congr 1
  rw [nullAmp_eq_prod prob x, nullAmp_eq_prod prob xiStar, ← Finset.prod_div_distrib,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_exp, Complex.ofReal_exp]
  have h1 : ((-4 * π * prob.μ l * x : ℝ) : ℂ) = -(4 * (π : ℂ) * (prob.μ l : ℂ) * (x : ℂ)) := by
    push_cast; ring
  have h2 : ((-4 * π * prob.μ l * xiStar : ℝ) : ℂ) = -(4 * (π : ℂ) * (prob.μ l : ℂ) * (xiStar : ℂ)) := by
    push_cast; ring
  rw [h1, h2]

lemma tipThermalProb_analytic (prob : FixedWeightProblem) :
    AnalyticAt ℂ (tipThermalProb prob) (xiStar : ℂ) := by
  have hξ : (xiStar : ℂ) ≠ 0 := by exact_mod_cast xiStar_pos.ne'
  have hu : AnalyticAt ℂ (fun x : ℂ => x / (xiStar : ℂ)) (xiStar : ℂ) :=
    analyticAt_id.div_const
  have hs : (xiStar : ℂ) / (xiStar : ℂ) ∈ slitPlane := by
    rw [div_self hξ]; exact one_mem_slitPlane
  have hpow : AnalyticAt ℂ
      (fun x : ℂ => (x / (xiStar : ℂ)) ^ (((prob.w : ℝ) - 1 / 2 : ℝ) : ℂ)) (xiStar : ℂ) :=
    hu.cpow analyticAt_const hs
  have hprod : AnalyticAt ℂ
      (fun x : ℂ => ∏ l : Fin prob.m,
        ((1 - Complex.exp (-(4 * π * (prob.μ l : ℂ) * x))) /
          (1 - Complex.exp (-(4 * π * (prob.μ l : ℂ) * (xiStar : ℂ)))))) (xiStar : ℂ) := by
    refine analyticAt_finset_prod Finset.univ _ (xiStar : ℂ) fun l _ => ?_
    have hb : 0 < 1 - Real.exp (-(4 * π * prob.μ l * xiStar)) :=
      one_sub_exp_pos_of_pos (prob.hμ l) xiStar_pos
    have hb' : (1 : ℂ) - Complex.exp (-(4 * π * (prob.μ l : ℂ) * (xiStar : ℂ))) ≠ 0 := by
      have hcast : ((1 - Real.exp (-(4 * π * prob.μ l * xiStar)) : ℝ) : ℂ) =
          1 - Complex.exp (-(4 * π * (prob.μ l : ℂ) * (xiStar : ℂ))) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
        push_cast; ring
      rw [← hcast]
      exact_mod_cast hb.ne'
    have he : AnalyticAt ℂ (fun x : ℂ => Complex.exp (-(4 * π * (prob.μ l : ℂ) * x))) (xiStar : ℂ) :=
      ((analyticAt_const.mul analyticAt_id).neg).cexp
    exact (analyticAt_const.sub he).div analyticAt_const hb'
  exact hpow.mul hprod

lemma tipThermalProb_pos (prob : FixedWeightProblem) {x : ℝ} (hx : 0 < x) :
    0 < tipThermalProbReal prob x := by
  unfold tipThermalProbReal
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hx xiStar_pos) _)
    (div_pos (nullAmp_pos prob hx) (nullAmp_pos prob xiStar_pos))

lemma tipThermalProb_xiStar (prob : FixedWeightProblem) :
    tipThermalProbReal prob xiStar = 1 := by
  unfold tipThermalProbReal
  rw [div_self xiStar_pos.ne', Real.one_rpow, div_self (nullAmp_pos prob xiStar_pos).ne', one_mul]

/-- General-weight `TipThermalDatum` paired with `gwOuterTipDatum prob` for every
`prob : FixedWeightProblem` (`ctu:moduli`, `ctu:tip-kernel` (2)). -/
noncomputable def gwTipThermalDatum (prob : FixedWeightProblem) :
    TipThermalDatum (gwOuterTipDatum prob) where
  thermC := tipThermalProb prob
  thermReal := tipThermalProbReal prob
  hTrace := tipThermalProb_trace prob
  hAnalytic := tipThermalProb_analytic prob
  hPos := tipThermalProb_pos prob
  hXiStar := tipThermalProb_xiStar prob
  hWslit := fun _ => rfl

/-! ### 2. Slit cancellation, exact `G_geo^{(w,Q)} = G_geo^{Vir}` identity, and general-weight `E10` -/

/-- Exact slit cancellation using `goutWA_modulus` (`ctu:moduli`, `ctu:tip-kernel` (2)):
`tipThermalProbReal prob (xOf y) / ‖GoutWA prob.w (nullAmp prob) (i y)‖ = (1 - y²) √(1 + 6y² + y⁴)`. -/
theorem gw_slit_cancellation (prob : FixedWeightProblem) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    tipThermalProbReal prob (xOf y) /
      ‖GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))‖ =
      (1 - y ^ 2) * √(1 + 6 * y ^ 2 + y ^ 4) := by
  rw [goutWA_modulus prob.w prob.hw (jetAmplitude_nullAmp prob) hy]
  exact tipThermal_div_Wslit_eq (gwOuterTipDatum prob) (gwTipThermalDatum prob) hy

/-- Global exact slit identity (`ctu:moduli`, `ctu:tip-kernel` (2), paper Step 3): for every
`prob : FixedWeightProblem` and every `x ≥ ξ_*`,
`tipThermalProbReal prob x * F_even^{exact,(w,Q)}(x) = tipThermalReal x * F_even^{exact,Vir}(x)`
and `G_geo^{(w,Q)}(x) = G_geo^{Vir}(x)`. -/
theorem gw_Ggeo_eq_virasoro_slit (prob : FixedWeightProblem) (P : CutoffParams) (c : ℝ)
    {x : ℝ} (hx : xiStar ≤ x) :
    tipThermalProbReal prob x * FexactOf (gwOuterTipDatum prob) P c x =
      tipThermalReal x * Fexact P c x ∧
      GgeoOf (gwOuterTipDatum prob) (gwTipThermalDatum prob) P c x = Ggeo P c x :=
  GgeoOf_eq_virasoro_slit (gwOuterTipDatum prob) (gwTipThermalDatum prob) P c hx

/-- Exact across-the-tip identity (`ctu:tip-kernel` (2), paper Step 3): on a neighbourhood
`|langerTau x| < r` of `ξ_*` (including the lobe `x < ξ_*`), `G_geo^{(w,Q)}(x) = G_geo^{Vir}(x)`. -/
theorem gw_Ggeo_eq_virasoro (prob : FixedWeightProblem) :
    ∃ r : ℝ, 0 < r ∧ ∀ (P : CutoffParams) (c x : ℝ), 0 < delta P c → delta P c < 1 / 4 →
      0 < x → |langerTau x| < r →
      tipThermalProbReal prob x * FexactOf (gwOuterTipDatum prob) P c x =
        tipThermalReal x * Fexact P c x ∧
        GgeoOf (gwOuterTipDatum prob) (gwTipThermalDatum prob) P c x = Ggeo P c x :=
  GgeoOf_eq_virasoro (gwOuterTipDatum prob) (gwTipThermalDatum prob)

/-- General-weight unshifted geometric factor `tipGeoOf` for every `prob : FixedWeightProblem`
(`ctu:tip-kernel` (2)). -/
theorem gw_tipGeo (prob : FixedWeightProblem) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∃ (G : ℂ → ℂ) (g : ℝ), DifferentiableOn ℂ G (ball 0 r) ∧ G 0 = 1 ∧
        deriv G 0 = (g : ℂ) ∧ |g - g1GeoZero| ≤ C * δ ∧
        (∀ z ∈ ball 0 r, ‖G z‖ ≤ C) ∧
        ∀ (P : CutoffParams) (c x : ℝ), delta P c = δ → 0 < x →
          |langerTau x| < r →
          G (langerTau x : ℂ) = (GgeoOf (gwOuterTipDatum prob) (gwTipThermalDatum prob) P c x : ℂ) :=
  tipGeoOf (gwOuterTipDatum prob) (gwTipThermalDatum prob)

/-- General-weight `E10` (`E10Of (gwOuterTipDatum prob) (gwTipThermalDatum prob)`) for every
`prob : FixedWeightProblem` (`cts:upper-vac`, `ctu:tip-kernel` (2)). -/
theorem gw_e10 (prob : FixedWeightProblem) :
    E10Of (gwOuterTipDatum prob) (gwTipThermalDatum prob) :=
  e10Of (gwOuterTipDatum prob) (gwTipThermalDatum prob)

/-! ### 3. Worked exercises: `w = 2, Q = 1` (`c₁(δ) < 0`) and `μ = 1 / 8 < 1 / 4` -/

/-- Explicit thermal factor at `w = 2, Q ≡ 1`: `(x / ξ_*)^{3/2}`. -/
lemma tipThermalProbReal_probW2Q1 (x : ℝ) :
    tipThermalProbReal probW2Q1 x = (x / xiStar) ^ ((3 : ℝ) / 2) := by
  unfold tipThermalProbReal
  rw [nullAmp_eq_prod probW2Q1 x, nullAmp_eq_prod probW2Q1 xiStar]
  have hemp : ∀ f : Fin probW2Q1.m → ℝ, (∏ l : Fin probW2Q1.m, f l) = 1 := fun f => by
    change (∏ l : Fin 0, f l) = 1
    exact Finset.prod_empty
  rw [hemp, hemp, div_one, mul_one]
  dsimp [probW2Q1]
  norm_num

theorem probW2Q1_Ggeo_eq_virasoro_slit (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar ≤ x) :
    (x / xiStar) ^ ((3 : ℝ) / 2) * FexactOf (gwOuterTipDatum probW2Q1) P c x =
      tipThermalReal x * Fexact P c x ∧
      GgeoOf (gwOuterTipDatum probW2Q1) (gwTipThermalDatum probW2Q1) P c x = Ggeo P c x := by
  simpa only [tipThermalProbReal_probW2Q1] using gw_Ggeo_eq_virasoro_slit probW2Q1 P c hx

theorem probW2Q1_Ggeo_eq_virasoro :
    ∃ r : ℝ, 0 < r ∧ ∀ (P : CutoffParams) (c x : ℝ), 0 < delta P c → delta P c < 1 / 4 →
      0 < x → |langerTau x| < r →
      (x / xiStar) ^ ((3 : ℝ) / 2) * FexactOf (gwOuterTipDatum probW2Q1) P c x =
        tipThermalReal x * Fexact P c x ∧
        GgeoOf (gwOuterTipDatum probW2Q1) (gwTipThermalDatum probW2Q1) P c x = Ggeo P c x := by
  simpa only [tipThermalProbReal_probW2Q1] using gw_Ggeo_eq_virasoro probW2Q1

/-- General-weight `E10` exercised at `w = 2, Q ≡ 1` (where `c₁(δ) < 0`, opposite sign to Virasoro). -/
theorem probW2Q1_e10 :
    E10Of (gwOuterTipDatum probW2Q1) (gwTipThermalDatum probW2Q1) :=
  gw_e10 probW2Q1

/-- Explicit thermal factor at `w = 1, m = 1, μ = 1/8`:
`√(x / ξ_*) * (1 - e^{-(π/2) x}) / (1 - e^{-(π/2) ξ_*})`. -/
lemma tipThermalProbReal_probFracMu (x : ℝ) :
    tipThermalProbReal probFracMu x =
      √(x / xiStar) * ((1 - Real.exp (-(π / 2 * x))) / (1 - Real.exp (-(π / 2 * xiStar)))) := by
  unfold tipThermalProbReal
  rw [nullAmp_eq_prod probFracMu x, nullAmp_eq_prod probFracMu xiStar]
  have hprod : ∀ y : ℝ,
      (∏ l : Fin probFracMu.m, (1 - Real.exp (-4 * π * probFracMu.μ l * y))) =
        1 - Real.exp (-(π / 2 * y)) := fun y => by
    change (∏ l : Fin 1, (1 - Real.exp (-4 * π * ((1 : ℝ) / 8) * y))) = _
    rw [Fin.prod_univ_one]
    congr 2
    ring
  rw [hprod x, hprod xiStar, Real.sqrt_eq_rpow]
  dsimp [probFracMu]
  norm_num

theorem probFracMu_Ggeo_eq_virasoro_slit (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar ≤ x) :
    tipThermalProbReal probFracMu x * FexactOf (gwOuterTipDatum probFracMu) P c x =
      tipThermalReal x * Fexact P c x ∧
      GgeoOf (gwOuterTipDatum probFracMu) (gwTipThermalDatum probFracMu) P c x = Ggeo P c x :=
  gw_Ggeo_eq_virasoro_slit probFracMu P c hx

theorem probFracMu_Ggeo_eq_virasoro :
    ∃ r : ℝ, 0 < r ∧ ∀ (P : CutoffParams) (c x : ℝ), 0 < delta P c → delta P c < 1 / 4 →
      0 < x → |langerTau x| < r →
      tipThermalProbReal probFracMu x * FexactOf (gwOuterTipDatum probFracMu) P c x =
        tipThermalReal x * Fexact P c x ∧
        GgeoOf (gwOuterTipDatum probFracMu) (gwTipThermalDatum probFracMu) P c x = Ggeo P c x :=
  gw_Ggeo_eq_virasoro probFracMu

/-- General-weight `E10` exercised at `w = 1, m = 1, μ = 1/8 < 1/4`
(where `gwDecayRateX probFracMu = π / 4 < π`). -/
theorem probFracMu_e10 :
    E10Of (gwOuterTipDatum probFracMu) (gwTipThermalDatum probFracMu) :=
  gw_e10 probFracMu

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.gwTipThermalDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gwTipThermalDatum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.gw_slit_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_slit_cancellation

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.gw_Ggeo_eq_virasoro_slit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_Ggeo_eq_virasoro_slit

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.gw_Ggeo_eq_virasoro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_Ggeo_eq_virasoro

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.gw_tipGeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_tipGeo

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.gw_e10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gw_e10

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.probW2Q1_e10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probW2Q1_e10

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE10.probFracMu_e10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probFracMu_e10

end FormalResearch.ModularBootstrap.FiveTerm.UpperE10
