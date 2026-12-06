module

public import FormalResearch.ModularBootstrap.GeneralWeight.MesoscopicBoasGrowth
public import FormalResearch.ModularBootstrap.GeneralWeight.OuterPhaseChart
public import FormalResearch.ModularBootstrap.GeneralWeight.KedgeOuter
public import FormalResearch.ModularBootstrap.GeneralWeight.Assembly
public import FormalResearch.ModularBootstrap.FiveTerm.LowerBoasFreezeGlobal
public import FormalResearch.ModularBootstrap.FiveTerm.LowerBoasBandBridge

/-!
# General-Weight Mesoscopic Boas First-Derivative Freezing and `t ↔ ζ` Bridge (`ctl:freeze`, Step A8b)

Provides the general-weight mesoscopic analogues of `LowerBoasFreeze*` and `LowerBoasBandBridge`
at the mesoscopic cutoff `gwZetaMin c = (2 / (3π)) c^{1/2}` (`v₀ = c^{1/3}`) and mesoscopic radius
`R ∈ MesoscopicRadiusRange c` (`c^{1/2}/100 ≤ R ≤ (9/400) c^{1/2}`), using **first-derivative
freezing only** (`O(c^{-1/2} log c) = o(c^{-1/3})`):

* `gwP0`, `gwZetaR`, `gwTaperV`, `gwTaperWζ`, `gwPζ`: general-weight leading density and taper in `ζ`.
* `gwUnwrappedTheta`, `gwPhi0`, `gwBoasA`, `gwBoasFrozenInt`, `gwZetaStar`: unwrapped general-weight
  phase (from `thetaOutWAT prob` in `KedgeOuter.lean`) and frozen window integral.
* `gwP0_deriv1_bound`, `gwTaperWζ_properties`, `gwPζ_properties`: `C¹` regularity, relative
  derivative bound `|P'(ζ)| ≤ C_P P(ζ) / ζ`, and window comparability `P(ζ₁) ≤ 2 P(ζ₂)`.
* `gwUnwrappedTheta_deriv1_bound` and `sin_lowerThetaEps_gw_eq`: `|θ'(ζ)| ≤ C_θ (ζ⁻¹ + c⁻¹)` and
  exact sine identity.
* `gwBoasA_local_error` and `gwBoas_freezing_estimate`: first-derivative local freezing and global
  Fubini estimate with `O(c^{-1/2} log c)` error plus an early layer on `[gwZetaMin c, 2 gwZetaMin c]`.
* `gwBoas_zeta_to_band`: bridges `mesoscopicBand` to `∫_{gwZetaMin c}^∞ gwBoasA * Re(gwBoasH)` with
  `O(c⁻¹)` error, `O(1)` total `P h` mass, and `O(c⁻²)` early-layer mass (from `lowerTaper ≤ C c⁻²`).
-/

@[expose] public section

open Real Complex MeasureTheory Filter Topology Set intervalIntegral Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.GeneralWeight

open FormalResearch.Special
open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip
open FormalResearch.ModularBootstrap.WeightAxioms
open FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.FiveTerm
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
open FormalResearch.ModularBootstrap.Mixtures
open FormalResearch.ModularBootstrap.Bessel
open FormalResearch.SignUncertainty.CtOuter

noncomputable section

/-! ### 1. Definitions -/

/-- General-weight leading density prefactor in `ζ`:
`P₀^{(w,Q)}(ζ) = (2 x)^{w - 1} Q(e^{-4π x}) * (2 / (π √3)) * √x / (√c ρ_U(x))`. -/
def gwP0 (prob : FixedWeightProblem) (c ζ : ℝ) : ℝ :=
  let x := xOfZeta c ζ
  (2 * x) ^ (prob.w - 1) * nullAmp prob x *
    (2 * Real.sqrt x / (Real.sqrt 3 * π * Real.sqrt c * rhoU x))

/-- Upper taper edge in `ζ` for the general-weight shifted chart `gwPhi`. -/
def gwZetaR (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) (c R : ℝ) : ℝ :=
  zetaOfV (-(gwPhi prob.w hw (jetAmplitude_nullAmp prob) c ((-R : ℝ) : ℂ)).re)

/-- Shifted taper argument `v(ζ) = -gwUhat c (-vOfZeta ζ)`. -/
def gwTaperV (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) (c ζ : ℝ) : ℝ :=
  -gwUhat prob.w hw (jetAmplitude_nullAmp prob) c (-vOfZeta ζ)

/-- Piecewise taper formula in `ζ` for general `(w, Q)`. -/
def gwTaperWζ (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) (c R ζ : ℝ) : ℝ :=
  if ζ ≤ gwZetaR prob hw c R then 1 - lowerW6 R (gwTaperV prob hw c ζ) else 1

/-- Tapered general-weight leading density `P(ζ) = gwTaperWζ(ζ) * gwP0(ζ)`. -/
def gwPζ (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) (c R ζ : ℝ) : ℝ :=
  gwTaperWζ prob hw c R ζ * gwP0 prob c ζ

/-- Unwrapped general-weight outer + regularizer phase `θ_out^{(w,Q)}(y(x)) - 2 arctan(ε y / (a + ε))`. -/
def gwUnwrappedTheta (prob : FixedWeightProblem) (ε x : ℝ) : ℝ :=
  thetaOutWAT prob (slitTau (lowerY x)) - 2 * Real.arctan (ε * lowerY x / (slitA x + ε))

/-- Lower centre cutoff `ζ_* = gwZetaMin c + 8 log c + 1`. -/
def gwZetaStar (c : ℝ) : ℝ := gwZetaMin c + 8 * Real.log c + 1

/-- Measurable centre phase `φ₀(z) = gwUnwrappedTheta (c⁻²) (x(z)) / (2π) - 1/4` for `z > 0`. -/
def gwPhi0 (prob : FixedWeightProblem) (c z : ℝ) : ℝ :=
  if 0 < z then gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c z) / (2 * π) - 1 / 4 else 0

/-- Frozen general-weight integrand factor `A_ζ(z) = P(z) [1 - 2 W₁(z) sin(2πζ - θ(z))]`. -/
def gwBoasA (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) (c R ζ z : ℝ) : ℝ :=
  gwPζ prob hw c R z *
    (1 - 2 * lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c z)) *
      Real.sin (2 * π * ζ - gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c z)))

/-- Frozen local Gaussian-windowed integral over `[z - L₀(z), z + L₀(z)]`. -/
def gwBoasFrozenInt (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) (c R : ℝ)
    (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ ζ in (z - goodL0 c (gwPhi0 prob c) z)..(z + goodL0 c (gwPhi0 prob c) z),
    gaussW c (z - ζ) * gwBoasA prob hw c R ζ z * h ζ

lemma gwBoasA_eq_cos (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) (c R ζ z : ℝ) (hz : 0 < z) :
    gwBoasA prob hw c R ζ z =
      gwPζ prob hw c R z *
        ((1 - lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c z))) +
          lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c z)) *
            (1 + 2 * Real.cos (2 * π * (ζ - gwPhi0 prob c z)))) := by
  unfold gwBoasA gwPhi0
  simp only [hz, ↓reduceIte]
  set θ₀ := gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c z)
  have harg : 2 * π * (ζ - (θ₀ / (2 * π) - 1 / 4)) = (2 * π * ζ - θ₀) + π / 2 := by
    field_simp [Real.pi_pos.ne']; ring
  rw [harg, Real.cos_add_pi_div_two]
  ring

lemma abs_gwBoasA_le (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) {c R ζ z : ℝ}
    (hc0 : 0 < c) (hz : 0 < z) (hP : 0 ≤ gwPζ prob hw c R z) :
    |gwBoasA prob hw c R ζ z| ≤ 3 * gwPζ prob hw c R z := by
  have hW := lowerWeps_mem_Icc (Real.rpow_nonneg hc0.le (-2)) (xOfZeta_spec hc0 hz).1
  have hsin := Real.abs_sin_le_one (2 * π * ζ - gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c z))
  have hfac : |1 - 2 * lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c z)) *
      Real.sin (2 * π * ζ - gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c z))| ≤ 3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hW.1]
    have hmul : lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c z)) *
        |Real.sin (2 * π * ζ - gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c z))| ≤ 1 :=
      (mul_le_mul hW.2 hsin (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    linarith only [hmul]
  unfold gwBoasA
  rw [abs_mul, abs_of_nonneg hP, mul_comm (gwPζ prob hw c R z)]
  exact mul_le_mul_of_nonneg_right hfac hP

/-! ### 2. `gwP0` positivity and relative first-derivative bound -/

lemma gwP0_pos (prob : FixedWeightProblem) {c ζ : ℝ} (hc0 : 0 < c) (hζ : 0 < ζ) :
    0 < gwP0 prob c ζ := by
  have hx := (xOfZeta_spec hc0 hζ).1
  have hx0 : 0 < xOfZeta c ζ := xiStar_pos.trans hx
  have hq : 0 < nullAmp prob (xOfZeta c ζ) :=
    prob.nullPoly_pos (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  have hρ := rhoU_pos hx
  unfold gwP0
  positivity

private lemma nullAmp_hasDerivAt_bound (prob : FixedWeightProblem) :
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧ ∃ q1 : ℝ → ℝ, ∀ {x : ℝ}, xiStar < x →
      HasDerivAt (nullAmp prob) (q1 x) x ∧ |q1 x| ≤ C_Q * nullAmp prob x / x := by
  let f : Fin prob.m → ℝ → ℝ := fun l x => 1 - Real.exp (-(4 * π * prob.μ l * x))
  let f' : Fin prob.m → ℝ → ℝ := fun l x => 4 * π * prob.μ l * Real.exp (-(4 * π * prob.μ l * x))
  have hf_eq : nullAmp prob = fun x => ∏ l : Fin prob.m, f l x := by
    ext x; unfold nullAmp FixedWeightProblem.nullPoly
    refine Finset.prod_congr rfl fun l _ => ?_
    dsimp [f]; rw [← Real.exp_mul]; congr 2; ring
  have hf_hd : ∀ (l : Fin prob.m) (x : ℝ), HasDerivAt (f l) (f' l x) x := fun l x => by
    dsimp [f, f']
    have hlin : HasDerivAt (fun t : ℝ => -(4 * π * prob.μ l * t)) (-(4 * π * prob.μ l)) x := by
      have h1 := ((hasDerivAt_id x).const_mul (4 * π * prob.μ l)).neg
      exact h1.congr_deriv (by ring)
    have h2 := hlin.exp
    exact ((hasDerivAt_const x (1 : ℝ)).sub h2).congr_deriv (by ring)
  have hf_pos : ∀ (l : Fin prob.m) {x : ℝ}, 0 < x → 0 < f l x := fun l {x} hx => by
    dsimp [f]
    have h1 : Real.exp (-(4 * π * prob.μ l * x)) < 1 :=
      Real.exp_lt_one_iff.mpr (by have := prob.hμ l; have := Real.pi_pos; nlinarith [mul_pos this hx])
    linarith
  let q1 : ℝ → ℝ := fun x => ∑ l : Fin prob.m, (∏ j ∈ Finset.univ.erase l, f j x) * f' l x
  let C_Q : ℝ := ∑ l : Fin prob.m, (f l xiStar)⁻¹
  refine ⟨C_Q, Finset.sum_nonneg fun l _ => inv_nonneg.mpr (hf_pos l xiStar_pos).le, q1, fun {x} hx => ?_⟩
  have hx0 : 0 < x := xiStar_pos.trans hx
  have hd : HasDerivAt (nullAmp prob) (q1 x) x := by
    rw [hf_eq]
    have hd_prod : ∀ s : Finset (Fin prob.m),
        HasDerivAt (fun t => ∏ l ∈ s, f l t)
          (∑ l ∈ s, (∏ j ∈ s.erase l, f j x) * f' l x) x := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using hasDerivAt_const x (1 : ℝ)
      | @insert a s ha ih =>
        have h1 : (fun t => ∏ l ∈ insert a s, f l t) = fun t => f a t * ∏ l ∈ s, f l t := by
          ext t; exact Finset.prod_insert ha
        rw [h1]
        refine ((hf_hd a x).mul ih).congr_deriv ?_
        rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, mul_comm (f' a x)]
        congr 1
        refine Finset.sum_congr rfl fun l hl => ?_
        have hne : a ≠ l := fun h => ha (h ▸ hl)
        rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
        ring
    exact hd_prod Finset.univ
  refine ⟨hd, ?_⟩
  have hq1_eq : q1 x = nullAmp prob x * ∑ l : Fin prob.m, f' l x / f l x := by
    rw [hf_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hfl : f l x ≠ 0 := (hf_pos l hx0).ne'
    have hprod : f l x * ∏ j ∈ Finset.univ.erase l, f j x = ∏ j : Fin prob.m, f j x :=
      Finset.mul_prod_erase Finset.univ (fun j => f j x) (Finset.mem_univ l)
    dsimp only; rw [← hprod]; field_simp [hfl]
  have hterm_le : ∀ l : Fin prob.m, f' l x / f l x ≤ (f l xiStar)⁻¹ / x := fun l => by
    have hμ : 0 < prob.μ l := prob.hμ l
    have hfl_ge : f l xiStar ≤ f l x := by
      dsimp [f]
      have : -(4 * π * prob.μ l * x) ≤ -(4 * π * prob.μ l * xiStar) := by
        have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos) hμ
        nlinarith only [hx, this]
      linarith [Real.exp_le_exp.mpr this]
    have hexp_le : 4 * π * prob.μ l * Real.exp (-(4 * π * prob.μ l * x)) ≤ 1 / x := by
      have h1 : 4 * π * prob.μ l * x ≤ Real.exp (4 * π * prob.μ l * x) := by
        linarith [Real.add_one_le_exp (4 * π * prob.μ l * x)]
      rw [Real.exp_neg, le_div_iff₀ hx0]
      calc 4 * π * prob.μ l * (Real.exp (4 * π * prob.μ l * x))⁻¹ * x
          = (4 * π * prob.μ l * x) * (Real.exp (4 * π * prob.μ l * x))⁻¹ := by ring
        _ ≤ Real.exp (4 * π * prob.μ l * x) * (Real.exp (4 * π * prob.μ l * x))⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    calc f' l x / f l x ≤ (1 / x) / f l xiStar :=
          div_le_div₀ (by positivity) hexp_le (hf_pos l xiStar_pos) hfl_ge
      _ = (f l xiStar)⁻¹ / x := by rw [div_eq_mul_inv, one_div, mul_comm, ← div_eq_mul_inv]
  have hsum_nn : 0 ≤ ∑ l : Fin prob.m, f' l x / f l x :=
    Finset.sum_nonneg fun l _ => div_nonneg (by dsimp [f']; have := prob.hμ l; positivity) (hf_pos l hx0).le
  have hq_nn : 0 ≤ nullAmp prob x := by
    rw [hf_eq]; exact Finset.prod_nonneg fun l _ => (hf_pos l hx0).le
  rw [hq1_eq, abs_mul, abs_of_nonneg hq_nn, abs_of_nonneg hsum_nn]
  have hsum_le : ∑ l : Fin prob.m, f' l x / f l x ≤ C_Q / x := by
    calc ∑ l : Fin prob.m, f' l x / f l x ≤ ∑ l : Fin prob.m, (f l xiStar)⁻¹ / x :=
          Finset.sum_le_sum fun l _ => hterm_le l
      _ = C_Q / x := by rw [← Finset.sum_div]
  calc nullAmp prob x * ∑ l : Fin prob.m, f' l x / f l x
      ≤ nullAmp prob x * (C_Q / x) := mul_le_mul_of_nonneg_left hsum_le hq_nn
    _ = C_Q * nullAmp prob x / x := by ring

lemma gwP0_deriv1_bound (prob : FixedWeightProblem) :
    ∃ C_P0 : ℝ, 0 < C_P0 ∧ ∀ {c : ℝ}, 0 < c →
      ∃ P0' : ℝ → ℝ, ∀ {ζ : ℝ}, 0 < ζ →
        HasDerivAt (gwP0 prob c) (P0' ζ) ζ ∧ |P0' ζ| ≤ C_P0 * gwP0 prob c ζ / ζ := by
  obtain ⟨C_ρ, hCρ_pos, hρ_ratio⟩ := rhoU_deriv_ratio_bounds
  obtain ⟨C_x, _, hx_bounds⟩ := xOfZeta_deriv_bounds
  obtain ⟨C_Q, hCQ_nn, q1, hq_deriv⟩ := nullAmp_hasDerivAt_bound prob
  let C_P0 : ℝ := (prob.w : ℝ) + C_Q + 1 / 2 + C_ρ + 1
  refine ⟨C_P0, by positivity, fun {c} hc0 => ?_⟩
  let g_x : ℝ → ℝ := fun x => (2 * x) ^ (prob.w - 1) * nullAmp prob x * (Real.sqrt x / rhoU x)
  let g_x' : ℝ → ℝ := fun x =>
    ((prob.w - 1 : ℕ) * 2 * (2 * x) ^ (prob.w - 2) * nullAmp prob x +
      (2 * x) ^ (prob.w - 1) * q1 x) * (Real.sqrt x / rhoU x) +
    ((2 * x) ^ (prob.w - 1) * nullAmp prob x) *
      ((1 / (2 * Real.sqrt x) * rhoU x - Real.sqrt x * rhoUDeriv x) / rhoU x ^ 2)
  let fac : ℝ := 2 / (Real.sqrt 3 * π * Real.sqrt c)
  have hfac_pos : 0 < fac := by dsimp [fac]; positivity
  refine ⟨fun ζ => fac * g_x' (xOfZeta c ζ) * (2 / (c * rhoU (xOfZeta c ζ))), fun {ζ} hζ => ?_⟩
  obtain ⟨hx_gt, _, _⟩ := xOfZeta_spec hc0 hζ
  set x := xOfZeta c ζ
  have hx0 : 0 < x := xiStar_pos.trans hx_gt
  have hρ_pos : 0 < rhoU x := rhoU_pos hx_gt
  have hq_pos : 0 < nullAmp prob x :=
    prob.nullPoly_pos (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  have hgx_pos : 0 < g_x x := by dsimp [g_x]; positivity
  have hgwP0_eq : gwP0 prob c = fun t => fac * g_x (xOfZeta c t) := by
    ext t; unfold gwP0; dsimp [fac, g_x]; ring
  have hd_pow : HasDerivAt (fun t : ℝ => (2 * t) ^ (prob.w - 1))
      ((prob.w - 1 : ℕ) * 2 * (2 * x) ^ (prob.w - 2)) x := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have h2 := h1.pow (prob.w - 1)
    refine h2.congr_deriv ?_
    cases h : prob.w - 1 with
    | zero => simp
    | succ k =>
      have hk : prob.w - 2 = k := by omega
      have hk1 : 1 + k - 1 = k := by omega
      rw [hk, show k + 1 - 1 = k by omega]; simp only [Nat.cast_add, Nat.cast_one]; ring
  have hd_sr : HasDerivAt (fun t : ℝ => Real.sqrt t / rhoU t)
      ((1 / (2 * Real.sqrt x) * rhoU x - Real.sqrt x * rhoUDeriv x) / rhoU x ^ 2) x :=
    (Real.hasDerivAt_sqrt hx0.ne').div (hasDerivAt_rhoU hx_gt) hρ_pos.ne'
  have hd_gx : HasDerivAt g_x (g_x' x) x :=
    (hd_pow.mul (hq_deriv hx_gt).1).mul hd_sr
  have hd_ζ : HasDerivAt (gwP0 prob c) (fac * g_x' x * (2 / (c * rhoU x))) ζ := by
    rw [hgwP0_eq]
    have h1 := (hd_gx.comp ζ (hasDerivAt_xOfZeta hc0 hζ)).const_mul fac
    exact h1.congr_deriv (by ring)
  refine ⟨hd_ζ, ?_⟩
  -- Bound `|g_x' x * x'(ζ)| ≤ C_P0 * g_x x / ζ`
  obtain ⟨hx1_pos, hx1_le, _, _⟩ := hx_bounds hc0 hζ
  have hx1_le_x : 2 / (c * rhoU x) ≤ x / ζ :=
    hx1_le.trans (div_le_div_of_nonneg_right (by linarith [xiStar_pos]) hζ.le)
  have hpow_rat : (prob.w - 1 : ℕ) * 2 * (2 * x) ^ (prob.w - 2) ≤ ((prob.w : ℝ) / x) * (2 * x) ^ (prob.w - 1) := by
    cases h : prob.w - 1 with
    | zero => simp; positivity
    | succ k =>
      have hk_eq : prob.w - 2 = k := by omega
      have hkw : ((k + 1 : ℕ) : ℝ) ≤ (prob.w : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ prob.w)
      rw [hk_eq, pow_succ]
      have : (↑(k + 1) : ℝ) * 2 * (2 * x) ^ k = (↑(k + 1) : ℝ) / x * ((2 * x) ^ k * (2 * x)) := by
        field_simp [hx0.ne']
      rw [this]; gcongr
  have h1_bd : |(prob.w - 1 : ℕ) * 2 * (2 * x) ^ (prob.w - 2) * nullAmp prob x * (Real.sqrt x / rhoU x)| ≤
      (prob.w : ℝ) * g_x x / x := by
    rw [abs_of_nonneg (by positivity)]
    calc (prob.w - 1 : ℕ) * 2 * (2 * x) ^ (prob.w - 2) * nullAmp prob x * (Real.sqrt x / rhoU x)
        ≤ ((prob.w : ℝ) / x * (2 * x) ^ (prob.w - 1)) * nullAmp prob x * (Real.sqrt x / rhoU x) := by gcongr
      _ = (prob.w : ℝ) * g_x x / x := by dsimp [g_x]; ring
  have h2_bd : |(2 * x) ^ (prob.w - 1) * q1 x * (Real.sqrt x / rhoU x)| ≤ C_Q * g_x x / x := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * x) ^ (prob.w - 1)),
      abs_of_nonneg (by positivity : 0 ≤ Real.sqrt x / rhoU x)]
    calc (2 * x) ^ (prob.w - 1) * |q1 x| * (Real.sqrt x / rhoU x)
        ≤ (2 * x) ^ (prob.w - 1) * (C_Q * nullAmp prob x / x) * (Real.sqrt x / rhoU x) := by
          gcongr; exact (hq_deriv hx_gt).2
      _ = C_Q * g_x x / x := by dsimp [g_x]; ring
  have h3_bd : |((2 * x) ^ (prob.w - 1) * nullAmp prob x) * (1 / (2 * Real.sqrt x) * rhoU x / rhoU x ^ 2)| ≤
      (1 / 2 : ℝ) * g_x x / x := by
    rw [abs_of_nonneg (by positivity)]
    have heq : 1 / (2 * Real.sqrt x) * rhoU x / rhoU x ^ 2 = (1 / (2 * x)) * (Real.sqrt x / rhoU x) := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      field_simp [hρ_pos.ne', (Real.sqrt_pos.mpr hx0).ne', hx0.ne']
      linarith [hsq]
    rw [heq]; dsimp [g_x]; ring_nf; exact le_rfl
  have h4_bd : |((2 * x) ^ (prob.w - 1) * nullAmp prob x) * (Real.sqrt x * rhoUDeriv x / rhoU x ^ 2)| *
        (2 / (c * rhoU x)) ≤ C_ρ * g_x x / ζ := by
    have hρ1 := (hρ_ratio hx_gt).1
    have hρd_pos : 0 < rhoUDeriv x := by linarith [rhoUDeriv_ge hx_gt]
    rw [abs_of_nonneg (by positivity)]
    have hsimp : ((2 * x) ^ (prob.w - 1) * nullAmp prob x) * (Real.sqrt x * rhoUDeriv x / rhoU x ^ 2) =
        g_x x * (rhoUDeriv x / rhoU x) := by
      dsimp [g_x]; field_simp [hρ_pos.ne']
    rw [hsimp]
    calc g_x x * (rhoUDeriv x / rhoU x) * (2 / (c * rhoU x))
        ≤ g_x x * (rhoUDeriv x / rhoU x) * ((x - xiStar) / ζ) := by gcongr
      _ = g_x x * ((rhoUDeriv x * (x - xiStar)) / rhoU x) / ζ := by ring
      _ ≤ g_x x * (C_ρ * rhoU x / rhoU x) / ζ := by gcongr
      _ = C_ρ * g_x x / ζ := by field_simp [hρ_pos.ne']
  have hgx'_split : g_x' x =
      ((prob.w - 1 : ℕ) * 2 * (2 * x) ^ (prob.w - 2) * nullAmp prob x * (Real.sqrt x / rhoU x) +
       (2 * x) ^ (prob.w - 1) * q1 x * (Real.sqrt x / rhoU x) +
       ((2 * x) ^ (prob.w - 1) * nullAmp prob x) * (1 / (2 * Real.sqrt x) * rhoU x / rhoU x ^ 2)) -
      ((2 * x) ^ (prob.w - 1) * nullAmp prob x) * (Real.sqrt x * rhoUDeriv x / rhoU x ^ 2) := by
    dsimp [g_x']; ring
  have hgx'_tri : |g_x' x| * (2 / (c * rhoU x)) ≤ C_P0 * g_x x / ζ := by
    rw [hgx'_split]
    let t1 := (prob.w - 1 : ℕ) * 2 * (2 * x) ^ (prob.w - 2) * nullAmp prob x * (Real.sqrt x / rhoU x)
    let t2 := (2 * x) ^ (prob.w - 1) * q1 x * (Real.sqrt x / rhoU x)
    let t3 := ((2 * x) ^ (prob.w - 1) * nullAmp prob x) * (1 / (2 * Real.sqrt x) * rhoU x / rhoU x ^ 2)
    let t4 := ((2 * x) ^ (prob.w - 1) * nullAmp prob x) * (Real.sqrt x * rhoUDeriv x / rhoU x ^ 2)
    have htri : |(t1 + t2 + t3) - t4| ≤ (|t1| + |t2| + |t3|) + |t4| :=
      (abs_sub _ _).trans (add_le_add
        ((abs_add_le (t1 + t2) t3).trans (add_le_add (abs_add_le t1 t2) le_rfl)) le_rfl)
    have h123 : (|t1| + |t2| + |t3|) * (2 / (c * rhoU x)) ≤ ((prob.w : ℝ) + C_Q + 1 / 2) * g_x x / ζ := by
      have hsum : |t1| + |t2| + |t3| ≤ ((prob.w : ℝ) + C_Q + 1 / 2) * g_x x / x := by
        dsimp only [t1, t2, t3]
        have hrew : ((prob.w : ℝ) + C_Q + 1 / 2) * g_x x / x =
            (prob.w : ℝ) * g_x x / x + C_Q * g_x x / x + (1 / 2 : ℝ) * g_x x / x := by ring
        rw [hrew]; linarith only [h1_bd, h2_bd, h3_bd]
      calc (|t1| + |t2| + |t3|) * (2 / (c * rhoU x))
          ≤ (((prob.w : ℝ) + C_Q + 1 / 2) * g_x x / x) * (x / ζ) :=
            mul_le_mul hsum hx1_le_x hx1_pos.le (by positivity)
        _ = ((prob.w : ℝ) + C_Q + 1 / 2) * g_x x / ζ := by field_simp [hx0.ne', hζ.ne']
    have htot : |(t1 + t2 + t3) - t4| * (2 / (c * rhoU x)) ≤
        ((prob.w : ℝ) + C_Q + 1 / 2) * g_x x / ζ + C_ρ * g_x x / ζ :=
      (mul_le_mul_of_nonneg_right htri hx1_pos.le).trans
        (by rw [add_mul]; exact add_le_add h123 h4_bd)
    have hCP0 : ((prob.w : ℝ) + C_Q + 1 / 2) * g_x x / ζ + C_ρ * g_x x / ζ ≤ C_P0 * g_x x / ζ := by
      rw [← add_div, ← add_mul]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [C_P0]; linarith) hgx_pos.le) hζ.le
    exact htot.trans hCP0
  rw [abs_mul, abs_mul, abs_of_pos hfac_pos, abs_of_pos hx1_pos, mul_assoc]
  calc fac * (|g_x' x| * (2 / (c * rhoU x))) ≤ fac * (C_P0 * g_x x / ζ) := by gcongr
    _ = C_P0 * gwP0 prob c ζ / ζ := by rw [hgwP0_eq]; ring

/-! ### 3. General-weight taper `gwTaperWζ` and `gwPζ` first-derivative properties -/

set_option maxHeartbeats 800000 in
lemma gwTaperWζ_properties (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    let phi := gwPhi prob.w hw (jetAmplitude_nullAmp prob)
    let uhat := gwUhat prob.w hw (jetAmplitude_nullAmp prob)
    ∃ c_T : ℝ, max 10000 (24 * prob.totalShift) ≤ c_T ∧
      ∀ {c R : ℝ}, c_T ≤ c → MesoscopicRadiusRange c R →
        gwZetaMin c ≤ gwZetaR prob hw c R ∧
        (∀ {ζ : ℝ}, gwZetaMin c / 2 ≤ ζ →
          lowerTaper phi uhat c R (boasT c ζ) = gwTaperWζ prob hw c R ζ ∧
          0 < gwTaperWζ prob hw c R ζ ∧ gwTaperWζ prob hw c R ζ ≤ 1) ∧
        (∀ {ζ : ℝ}, gwZetaMin c ≤ ζ → ζ ≤ 2 * gwZetaMin c →
          gwTaperWζ prob hw c R ζ ≤ 2 * (400 : ℝ) ^ 12 * c ^ (-2 : ℝ)) ∧
        (∃ W1 : ℝ → ℝ, ∀ {ζ : ℝ}, gwZetaMin c / 2 ≤ ζ →
          HasDerivAt (gwTaperWζ prob hw c R) (W1 ζ) ζ ∧
          |W1 ζ| ≤ 48 * gwTaperWζ prob hw c R ζ / ζ) := by
  intro phi uhat
  have hA := jetAmplitude_nullAmp prob
  obtain ⟨ρ_ψ, r_ψ, M_ψ, C_ψ, _, hrψ_pos, hrψ_lt, hMψ_nn, _, _, _, hψ_spec, _⟩ :=
    gwPsiEps_spec prob.w hw hA
  obtain ⟨cc_ch, Cφ, hCφ_nn, hch⟩ := generalWeight_lowerChart_WA prob.w hw hA
  set c1 := gwC1 prob.w hw hA
  have hc1_pos : 0 < c1 := gwC1_pos prob.w hw hA
  have hev : ∀ᶠ c : ℝ in atTop,
      max 10000 (24 * prob.totalShift) ≤ c ∧ cc_ch ≤ c ∧
      2 * M_ψ + 1 ≤ c ∧
      (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) ≤ lowerRmax c1 c ∧
      (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) ∧
      (9 / 400 : ℝ) * c ^ (1 / 2 : ℝ) + Cφ * c ^ (-(1 / 3 : ℝ)) ≤ (r_ψ / 2) * betaTip * c ^ (2 / 3 : ℝ) ∧
      Cφ * c ^ (-(1 / 3 : ℝ)) ≤ c ^ (1 / 2 : ℝ) / 200 ∧
      virasoroLam c * M_ψ ≤ (1 / 4 : ℝ) * c ^ (1 / 3 : ℝ) ∧
      2 * c ^ (1 / 3 : ℝ) ≤ c ^ (1 / 2 : ℝ) / 200 ∧
      c ^ (1 / 3 : ℝ) ≤ 5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
    have h16 : Tendsto (fun c : ℝ => c ^ (1 / 6 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
    have h13 : Tendsto (fun c : ℝ => c ^ (1 / 3 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)
    have hm13 : Tendsto (fun c : ℝ => Cφ * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul Cφ
    have hlam : Tendsto (fun c : ℝ => virasoroLam c * M_ψ) atTop (𝓝 0) := by
      unfold virasoroLam
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul betaTip).mul_const M_ψ
    have h_const : 0 < min (min (4 * c1 ^ 2) (5 * virasoroC1 ^ 2)) ((r_ψ / 2) * betaTip) := by
      have := virasoroC1_pos; have := betaTip_pos; positivity
    filter_upwards [eventually_ge_atTop (max (max 10000 (24 * prob.totalShift)) (max cc_ch (2 * M_ψ + 1))),
      h16.eventually_ge_atTop (max 400 (1 / min (min (4 * c1 ^ 2) (5 * virasoroC1 ^ 2)) ((r_ψ / 2) * betaTip))),
      h13.eventually_ge_atTop (max 1 (1 / (5 * virasoroC1 ^ 2))),
      hm13.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 200)),
      hlam.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with c hc h16g h13g hCφ_sm hlam_sm
    have hc10 : 10000 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
    have hc0 : 0 < c := by linarith
    have hc1 : 1 ≤ c := by linarith
    have hc12_ge1 : 1 ≤ c ^ (1 / 2 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
    have hc13_ge1 : 1 ≤ c ^ (1 / 3 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
    have hrp23 : c ^ (2 / 3 : ℝ) = c ^ (1 / 2 : ℝ) * c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hrp12 : c ^ (1 / 2 : ℝ) = c ^ (1 / 3 : ℝ) * c ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hrp23_13 : c ^ (2 / 3 : ℝ) = c ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hc0]; norm_num
    have hm_ge : 1 ≤ min (min (4 * c1 ^ 2) (5 * virasoroC1 ^ 2)) ((r_ψ / 2) * betaTip) * c ^ (1 / 6 : ℝ) := by
      have := (div_le_iff₀ h_const).mp ((le_max_right _ _).trans h16g); linarith
    have h4c1 : 1 ≤ 4 * c1 ^ 2 * c ^ (1 / 6 : ℝ) := by
      have hmin : min (min (4 * c1 ^ 2) (5 * virasoroC1 ^ 2)) ((r_ψ / 2) * betaTip) ≤ 4 * c1 ^ 2 :=
        (min_le_left _ _).trans (min_le_left _ _)
      nlinarith only [hm_ge, hmin, Real.rpow_nonneg hc0.le (1 / 6 : ℝ)]
    have h5v : 1 ≤ 5 * virasoroC1 ^ 2 * c ^ (1 / 6 : ℝ) := by
      have hmin : min (min (4 * c1 ^ 2) (5 * virasoroC1 ^ 2)) ((r_ψ / 2) * betaTip) ≤ 5 * virasoroC1 ^ 2 :=
        (min_le_left _ _).trans (min_le_right _ _)
      nlinarith only [hm_ge, hmin, Real.rpow_nonneg hc0.le (1 / 6 : ℝ)]
    have hrψb : 1 ≤ (r_ψ / 2) * betaTip * c ^ (1 / 6 : ℝ) := by
      have hmin : min (min (4 * c1 ^ 2) (5 * virasoroC1 ^ 2)) ((r_ψ / 2) * betaTip) ≤ (r_ψ / 2) * betaTip :=
        min_le_right _ _
      nlinarith only [hm_ge, hmin, Real.rpow_nonneg hc0.le (1 / 6 : ℝ)]
    have h400 : 400 ≤ c ^ (1 / 6 : ℝ) := (le_max_left _ _).trans h16g
    have hCφ_c12 : Cφ * c ^ (-(1 / 3 : ℝ)) ≤ c ^ (1 / 2 : ℝ) / 200 := by linarith only [hCφ_sm, hc12_ge1]
    refine ⟨(le_max_left _ _).trans hc, (le_max_left _ _).trans ((le_max_right _ _).trans hc),
      (le_max_right _ _).trans ((le_max_right _ _).trans hc), ?_, ?_, ?_, hCφ_c12, ?_, ?_, ?_⟩
    · unfold lowerRmax; rw [hrp23]; nlinarith only [h4c1, Real.rpow_nonneg hc0.le (1 / 2 : ℝ)]
    · rw [hrp23]; nlinarith only [h5v, hCφ_c12, Real.rpow_nonneg hc0.le (1 / 2 : ℝ)]
    · rw [hrp23]; nlinarith only [hrψb, hCφ_c12, Real.rpow_nonneg hc0.le (1 / 2 : ℝ)]
    · linarith only [hlam_sm, hc13_ge1]
    · rw [hrp12]; nlinarith only [h400, Real.rpow_nonneg hc0.le (1 / 3 : ℝ)]
    · rw [hrp23_13]
      have h1 : 1 ≤ 5 * virasoroC1 ^ 2 * c ^ (1 / 3 : ℝ) := by
        have := (div_le_iff₀ (by have := virasoroC1_pos; positivity)).mp ((le_max_right _ _).trans h13g)
        linarith
      nlinarith only [h1, Real.rpow_nonneg hc0.le (1 / 3 : ℝ)]
  obtain ⟨c_T0, hc_T0⟩ := eventually_atTop.mp hev
  refine ⟨max c_T0 (max 10000 (24 * prob.totalShift)), le_max_right _ _, fun {c R} hc hR => ?_⟩
  obtain ⟨hc10S, hc_ch, hc_M, hR_rmax, hR_5v, hR_rψ, hCφ_c12, hlam_c13, h2c13_c12, hc13_5v⟩ :=
    hc_T0 c ((le_max_left _ _).trans hc)
  have hc10 : 10000 ≤ c := (le_max_left _ _).trans hc10S
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR.1
  have hR_le_rmax : R ≤ lowerRmax c1 c := hR.2.trans hR_rmax
  obtain ⟨_, him_phi, hcl_phi, hinv_phi, _⟩ := hch c hc_ch
  -- Bounds on `u_R := -(phi c (-R)).re`
  set uR : ℝ := -(phi c ((-R : ℝ) : ℂ)).re
  have huR_close : |uR - R| ≤ Cφ * c ^ (-(1 / 3 : ℝ)) := by
    have h1 := (hcl_phi ((-R : ℝ) : ℂ) (by simpa [abs_of_pos hR_pos] using hR_le_rmax)).1
    have h2 : |uR - R| = |(phi c ((-R : ℝ) : ℂ) - ((-R : ℝ) : ℂ)).re| := by
      dsimp [uR]; rw [← abs_neg]; congr 1; ring
    exact h2 ▸ (Complex.abs_re_le_norm _).trans h1
  have huR_lo : c ^ (1 / 2 : ℝ) / 200 ≤ uR := by
    have := (abs_le.mp huR_close).1; linarith [hR.1]
  have huR_hi_5v : uR ≤ 5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
    have := (abs_le.mp huR_close).2; linarith [hR.2]
  have huR_hi_rψ : uR ≤ (r_ψ / 2) * betaTip * c ^ (2 / 3 : ℝ) := by
    have := (abs_le.mp huR_close).2; linarith [hR.2]
  have hv_zmin : vOfZeta (gwZetaMin c) = c ^ (1 / 3 : ℝ) := by
    unfold vOfZeta gwZetaMin
    rw [show 3 * π * (2 / (3 * π) * c ^ (1 / 2 : ℝ)) / 2 = c ^ (1 / 2 : ℝ) by field_simp [Real.pi_pos.ne'],
      ← Real.rpow_mul hc0.le]; norm_num
  have hζmin_le_ζR : gwZetaMin c ≤ gwZetaR prob hw c R := by
    rw [← zetaOfV_vOfZeta (gwZetaMin_pos hc0).le, hv_zmin]
    unfold gwZetaR
    exact (zetaOfV_le_iff (by positivity) (by linarith [Real.rpow_pos_of_pos hc0 (1 / 2 : ℝ)])).mpr
      (by linarith [Real.rpow_nonneg hc0.le (1 / 3 : ℝ)])
  have hv_zmin_half : (1 / 2 : ℝ) * c ^ (1 / 3 : ℝ) ≤ vOfZeta (gwZetaMin c / 2) := by
    have hsplit : vOfZeta (gwZetaMin c / 2) = vOfZeta (gwZetaMin c) * (1 / 2 : ℝ) ^ (2 / 3 : ℝ) := by
      unfold vOfZeta; rw [show 3 * π * (gwZetaMin c / 2) / 2 = (3 * π * gwZetaMin c / 2) * (1 / 2) by ring,
        Real.mul_rpow (by positivity [gwZetaMin_pos hc0]) (by norm_num)]
    rw [hsplit, hv_zmin]
    have h12 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) := by
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    nlinarith [Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)]
  -- `gwTaperV` derivative and bounds on `[gwZetaMin c / 2, gwZetaR]`
  have hε0 : 0 ≤ c ^ (-2 : ℝ) := Real.rpow_nonneg hc0.le _
  have hε1 : c ^ (-2 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (c ^ 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
      _ = 1 / 4 := by norm_num
  obtain ⟨hψ_diff, _, hψ_bd, _, _⟩ := hψ_spec (c ^ (-2 : ℝ)) hε0 hε1
  let s : ℝ := betaTip⁻¹ * c ^ (-(2 / 3 : ℝ))
  have hs_pos : 0 < s := by dsimp [s]; have := betaTip_pos; positivity
  have hs_lam : virasoroLam c * s = c⁻¹ := by
    dsimp [s, virasoroLam]
    calc betaTip * c ^ (-(1 / 3 : ℝ)) * (betaTip⁻¹ * c ^ (-(2 / 3 : ℝ)))
        = (betaTip * betaTip⁻¹) * (c ^ (-(1 / 3 : ℝ)) * c ^ (-(2 / 3 : ℝ))) := by ring
      _ = 1 * c ^ (-1 : ℝ) := by rw [mul_inv_cancel₀ betaTip_pos.ne', ← Real.rpow_add hc0]; congr 2; norm_num
      _ = c⁻¹ := by rw [one_mul, Real.rpow_neg_one]
  let v01 : ℝ → ℝ := fun ζ => (2 / 3 : ℝ) * vOfZeta ζ / ζ
  let ψ1 : ℝ → ℝ := fun w => (deriv (gwPsiEps prob.w hw hA (c ^ (-2 : ℝ))) (w : ℂ)).re
  let v1 : ℝ → ℝ := fun ζ => v01 ζ * (1 + c⁻¹ * ψ1 (-s * vOfZeta ζ))
  have hv_props : ∀ {ζ : ℝ}, gwZetaMin c / 2 ≤ ζ → ζ ≤ gwZetaR prob hw c R →
      HasDerivAt (gwTaperV prob hw c) (v1 ζ) ζ ∧
      (1 / 2 : ℝ) * vOfZeta ζ ≤ gwTaperV prob hw c ζ ∧
      gwTaperV prob hw c ζ ≤ (3 / 2 : ℝ) * vOfZeta ζ ∧
      0 < v1 ζ ∧ |v1 ζ| ≤ 2 * gwTaperV prob hw c ζ / ζ ∧
      gwTaperV prob hw c ζ ≤ R := by
    intro ζ hζ_lo hζ_hi
    have hζ_pos : 0 < ζ := lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) hζ_lo
    have hvζ_le_uR : vOfZeta ζ ≤ uR := by
      have h1 := vOfZeta_mono hζ_pos.le hζ_hi
      rwa [show vOfZeta (gwZetaR prob hw c R) = uR from vOfZeta_zetaOfV (by linarith [Real.rpow_pos_of_pos hc0 (1 / 2 : ℝ)])] at h1
    have hw_le_r : |-s * vOfZeta ζ| ≤ r_ψ / 2 := by
      have hnn : 0 ≤ s * vOfZeta ζ := mul_nonneg hs_pos.le (vOfZeta_pos hζ_pos).le
      rw [neg_mul, abs_neg, abs_of_nonneg hnn]
      have hprod : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hc0]; simp
      calc s * vOfZeta ζ ≤ s * ((r_ψ / 2) * betaTip * c ^ (2 / 3 : ℝ)) := by gcongr; exact hvζ_le_uR.trans huR_hi_rψ
        _ = (r_ψ / 2) * (betaTip⁻¹ * betaTip) * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) := by dsimp [s]; ring
        _ = r_ψ / 2 := by rw [inv_mul_cancel₀ betaTip_pos.ne', hprod, mul_one, mul_one]
    have hw_ball : ((-s * vOfZeta ζ : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ_ψ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hw_cb : ((-s * vOfZeta ζ : ℝ) : ℂ) ∈ closedBall (0 : ℂ) r_ψ := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hd_ψ : HasDerivAt (fun w : ℝ => (gwPsiEps prob.w hw hA (c ^ (-2 : ℝ)) (w : ℂ)).re) (ψ1 (-s * vOfZeta ζ)) (-s * vOfZeta ζ) := by
      have hf := (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hw_ball)).hasDerivAt
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (-s * vOfZeta ζ) hf.comp_ofReal).congr_deriv (by simp [ψ1])
    have hd_v0 := (vOfZeta_derivs hζ_pos).1
    have htaper_eq : gwTaperV prob hw c = fun t =>
        vOfZeta t - virasoroLam c * (gwPsiEps prob.w hw hA (c ^ (-2 : ℝ)) ((-s * vOfZeta t : ℝ) : ℂ)).re := by
      ext t; unfold gwTaperV gwUhat fjUhat gwPsiChart virasoroMu; dsimp [s]; ring_nf
    have hd_v : HasDerivAt (gwTaperV prob hw c) (v1 ζ) ζ := by
      rw [htaper_eq]
      have hcomp := hd_ψ.comp ζ (hd_v0.const_mul (-s))
      refine (hd_v0.sub (hcomp.const_mul (virasoroLam c))).congr_deriv ?_
      dsimp [v1, v01]
      calc 2 / 3 * vOfZeta ζ / ζ - virasoroLam c * (ψ1 (-s * vOfZeta ζ) * (-s * (2 / 3 * vOfZeta ζ / ζ)))
          = 2 / 3 * vOfZeta ζ / ζ * (1 + (virasoroLam c * s) * ψ1 (-s * vOfZeta ζ)) := by ring
        _ = 2 / 3 * vOfZeta ζ / ζ * (1 + c⁻¹ * ψ1 (-s * vOfZeta ζ)) := by rw [hs_lam]
    have hψ0_bd : |(gwPsiEps prob.w hw hA (c ^ (-2 : ℝ)) ((-s * vOfZeta ζ : ℝ) : ℂ)).re| ≤ M_ψ :=
      (Complex.abs_re_le_norm _).trans (hψ_bd _ hw_cb).1
    have hψ1_bd : |ψ1 (-s * vOfZeta ζ)| ≤ M_ψ :=
      (Complex.abs_re_le_norm _).trans (hψ_bd _ hw_cb).2
    have hlam_v : virasoroLam c * |(gwPsiEps prob.w hw hA (c ^ (-2 : ℝ)) ((-s * vOfZeta ζ : ℝ) : ℂ)).re| ≤
        (1 / 2 : ℝ) * vOfZeta ζ := by
      have hv_ge : (1 / 2 : ℝ) * c ^ (1 / 3 : ℝ) ≤ vOfZeta ζ :=
        hv_zmin_half.trans (vOfZeta_mono (half_pos (gwZetaMin_pos hc0)).le hζ_lo)
      have h1 : virasoroLam c * |(gwPsiEps prob.w hw hA (c ^ (-2 : ℝ)) ((-s * vOfZeta ζ : ℝ) : ℂ)).re| ≤
          virasoroLam c * M_ψ := mul_le_mul_of_nonneg_left hψ0_bd (by unfold virasoroLam; have := betaTip_pos; positivity)
      linarith only [h1, hlam_c13, hv_ge]
    have htv_lo : (1 / 2 : ℝ) * vOfZeta ζ ≤ gwTaperV prob hw c ζ := by
      rw [htaper_eq]
      have h1 := le_abs_self (gwPsiEps prob.w hw hA (c ^ (-2 : ℝ)) ((-s * vOfZeta ζ : ℝ) : ℂ)).re
      have hlam_nn : 0 ≤ virasoroLam c := by unfold virasoroLam; have := betaTip_pos; positivity
      nlinarith only [h1, hlam_v, hlam_nn]
    have htv_hi : gwTaperV prob hw c ζ ≤ (3 / 2 : ℝ) * vOfZeta ζ := by
      rw [htaper_eq]
      have h1 := neg_abs_le (gwPsiEps prob.w hw hA (c ^ (-2 : ℝ)) ((-s * vOfZeta ζ : ℝ) : ℂ)).re
      have hlam_nn : 0 ≤ virasoroLam c := by unfold virasoroLam; have := betaTip_pos; positivity
      nlinarith only [h1, hlam_v, hlam_nn]
    have hcψ : |c⁻¹ * ψ1 (-s * vOfZeta ζ)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hc0)]
      calc c⁻¹ * |ψ1 (-s * vOfZeta ζ)| ≤ c⁻¹ * M_ψ := by gcongr
        _ = M_ψ / c := by ring
        _ ≤ 1 / 2 := by rw [div_le_iff₀ hc0]; linarith
    have hv01_pos : 0 < v01 ζ := by dsimp [v01]; exact div_pos (mul_pos (by norm_num) (vOfZeta_pos hζ_pos)) hζ_pos
    have hv1_pos : 0 < v1 ζ := by
      dsimp [v1]; exact mul_pos hv01_pos (by linarith [(abs_le.mp hcψ).1])
    have hv1_le : |v1 ζ| ≤ 2 * gwTaperV prob hw c ζ / ζ := by
      rw [abs_of_pos hv1_pos]; dsimp [v1, v01]
      have h1 : 1 + c⁻¹ * ψ1 (-s * vOfZeta ζ) ≤ 3 / 2 := by linarith [(abs_le.mp hcψ).2]
      calc (2 / 3 : ℝ) * vOfZeta ζ / ζ * (1 + c⁻¹ * ψ1 (-s * vOfZeta ζ))
          ≤ (2 / 3 : ℝ) * vOfZeta ζ / ζ * (3 / 2) := by gcongr
        _ = vOfZeta ζ / ζ := by ring
        _ ≤ 2 * gwTaperV prob hw c ζ / ζ := by gcongr; linarith
    have hv_le_R : gwTaperV prob hw c ζ ≤ R := by
      have hv_at_R : gwTaperV prob hw c (gwZetaR prob hw c R) = R := by
        unfold gwTaperV gwZetaR
        have huR_nn : 0 ≤ -(gwPhi prob.w hw hA c ((-R : ℝ) : ℂ)).re := by
          change 0 ≤ uR; linarith only [huR_lo, Real.rpow_pos_of_pos hc0 (1 / 2 : ℝ)]
        rw [vOfZeta_zetaOfV huR_nn]
        simp only [neg_neg]
        rw [hinv_phi (-R) (by simpa [abs_of_pos hR_pos] using hR_le_rmax), neg_neg]
      rcases hζ_hi.eq_or_lt with rfl | hlt
      · exact hv_at_R.le
      · -- `gwTaperV` is strictly increasing on `[ζ, gwZetaR]` since its derivative `v1 > 0`
        have hmono : StrictMonoOn (gwTaperV prob hw c) (Icc ζ (gwZetaR prob hw c R)) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
          · intro t ht
            have ht_pos : 0 < t := lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) (hζ_lo.trans ht.1)
            have ht_v : vOfZeta t ≤ uR := by
              have h1 := vOfZeta_mono ht_pos.le ht.2
              rwa [show vOfZeta (gwZetaR prob hw c R) = uR from vOfZeta_zetaOfV (by linarith [Real.rpow_pos_of_pos hc0 (1 / 2 : ℝ)])] at h1
            have hwt : |-s * vOfZeta t| ≤ r_ψ / 2 := by
              have hnn : 0 ≤ s * vOfZeta t := mul_nonneg hs_pos.le (vOfZeta_pos ht_pos).le
              rw [neg_mul, abs_neg, abs_of_nonneg hnn]
              have hprod : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hc0]; simp
              calc s * vOfZeta t ≤ s * ((r_ψ / 2) * betaTip * c ^ (2 / 3 : ℝ)) := by gcongr; exact ht_v.trans huR_hi_rψ
                _ = (r_ψ / 2) * (betaTip⁻¹ * betaTip) * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) := by dsimp [s]; ring
                _ = r_ψ / 2 := by rw [inv_mul_cancel₀ betaTip_pos.ne', hprod, mul_one, mul_one]
            have hwb : ((-s * vOfZeta t : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ_ψ := by
              rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
            rw [htaper_eq]
            have hf := (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hwb)).hasDerivAt
            have hd_ψt := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (-s * vOfZeta t) hf.comp_ofReal)
            have hd_t := (vOfZeta_derivs ht_pos).1
            exact (hd_t.sub ((hd_ψt.comp t (hd_t.const_mul (-s))).const_mul _)).continuousAt.continuousWithinAt
          · intro t ht
            have ht' := interior_subset ht
            have ht_pos : 0 < t := lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) (hζ_lo.trans ht'.1)
            have ht_v : vOfZeta t ≤ uR := by
              have h1 := vOfZeta_mono ht_pos.le ht'.2
              rwa [show vOfZeta (gwZetaR prob hw c R) = uR from vOfZeta_zetaOfV (by linarith [Real.rpow_pos_of_pos hc0 (1 / 2 : ℝ)])] at h1
            have hwt : |-s * vOfZeta t| ≤ r_ψ / 2 := by
              have hnn : 0 ≤ s * vOfZeta t := mul_nonneg hs_pos.le (vOfZeta_pos ht_pos).le
              rw [neg_mul, abs_neg, abs_of_nonneg hnn]
              have hprod : c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hc0]; simp
              calc s * vOfZeta t ≤ s * ((r_ψ / 2) * betaTip * c ^ (2 / 3 : ℝ)) := by gcongr; exact ht_v.trans huR_hi_rψ
                _ = (r_ψ / 2) * (betaTip⁻¹ * betaTip) * (c ^ (-(2 / 3 : ℝ)) * c ^ (2 / 3 : ℝ)) := by dsimp [s]; ring
                _ = r_ψ / 2 := by rw [inv_mul_cancel₀ betaTip_pos.ne', hprod, mul_one, mul_one]
            have hwb : ((-s * vOfZeta t : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ_ψ := by
              rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
            have hwcb : ((-s * vOfZeta t : ℝ) : ℂ) ∈ closedBall (0 : ℂ) r_ψ := by
              rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
            have hf := (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hwb)).hasDerivAt
            have hd_ψt : HasDerivAt (fun w : ℝ => (gwPsiEps prob.w hw hA (c ^ (-2 : ℝ)) (w : ℂ)).re)
                (ψ1 (-s * vOfZeta t)) (-s * vOfZeta t) :=
              (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (-s * vOfZeta t) hf.comp_ofReal).congr_deriv (by simp [ψ1])
            have hd_v0t := (vOfZeta_derivs ht_pos).1
            have hd_vt : HasDerivAt (gwTaperV prob hw c) (v1 t) t := by
              rw [htaper_eq]
              have hcomp := hd_ψt.comp t (hd_v0t.const_mul (-s))
              refine (hd_v0t.sub (hcomp.const_mul (virasoroLam c))).congr_deriv ?_
              dsimp [v1, v01]
              calc 2 / 3 * vOfZeta t / t - virasoroLam c * (ψ1 (-s * vOfZeta t) * (-s * (2 / 3 * vOfZeta t / t)))
                  = 2 / 3 * vOfZeta t / t * (1 + (virasoroLam c * s) * ψ1 (-s * vOfZeta t)) := by ring
                _ = 2 / 3 * vOfZeta t / t * (1 + c⁻¹ * ψ1 (-s * vOfZeta t)) := by rw [hs_lam]
            rw [hd_vt.deriv]
            have hψ1t : |ψ1 (-s * vOfZeta t)| ≤ M_ψ := (Complex.abs_re_le_norm _).trans (hψ_bd _ hwcb).2
            have hcψt : |c⁻¹ * ψ1 (-s * vOfZeta t)| ≤ 1 / 2 := by
              rw [abs_mul, abs_of_pos (inv_pos.mpr hc0)]
              calc c⁻¹ * |ψ1 (-s * vOfZeta t)| ≤ c⁻¹ * M_ψ := by gcongr
                _ = M_ψ / c := by ring
                _ ≤ 1 / 2 := by rw [div_le_iff₀ hc0]; linarith
            exact mul_pos (div_pos (mul_pos (by norm_num) (vOfZeta_pos ht_pos)) ht_pos)
              (by linarith [(abs_le.mp hcψt).1])
        exact (hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt).le.trans_eq hv_at_R
    exact ⟨hd_v, htv_lo, htv_hi, hv1_pos, hv1_le, hv_le_R⟩
  -- Matching `lowerTaper` with `gwTaperWζ`
  have hboasT_uR : boasT c (gwZetaR prob hw c R) = virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re := by
    have hv_eq : vOfZeta (gwZetaR prob hw c R) = uR :=
      vOfZeta_zetaOfV (by linarith [Real.rpow_pos_of_pos hc0 (1 / 2 : ℝ)])
    have hζR_pos : 0 < gwZetaR prob hw c R := (gwZetaMin_pos hc0).trans_le hζmin_le_ζR
    obtain ⟨hx_gt, hcum_eq, _⟩ := xOfZeta_spec hc0 hζR_pos
    obtain ⟨htau, _, hx'_gt⟩ := lowerLangerPhase_band hc0 (u := -uR)
      (by linarith only [huR_hi_5v]) (by linarith only [huR_lo, Real.rpow_pos_of_pos hc0 (1 / 2 : ℝ)])
    set x' := √(3 * virasoroDeltaChart c (-uR) / c)
    have htau_eq : tauPhase x' = tauPhase (xOfZeta c (gwZetaR prob hw c R)) := by
      rw [htau, neg_neg, ← hv_eq]
      unfold vOfZeta tauPhase
      have hβ_eq : betaTip = (3 * π * kTip / 2) ^ (2 / 3 : ℝ) := by unfold betaTip KTip; congr 1; ring
      have hmul : betaTip * c ^ (2 / 3 : ℝ) = (3 * π * kTip / 2 * c) ^ (2 / 3 : ℝ) := by
        rw [hβ_eq]; exact (@Real.mul_rpow (3 * π * kTip / 2) c (2 / 3 : ℝ) (by positivity [kTip_pos]) hc0.le).symm
      rw [hmul, ← Real.div_rpow (by positivity) (by positivity [kTip_pos])]
      congr 1
      calc (3 * π * gwZetaR prob hw c R / 2) / (3 * π * kTip / 2 * c)
          = (gwZetaR prob hw c R / c) / kTip := by field_simp [kTip_pos.ne', hc0.ne', Real.pi_pos.ne']
        _ = cumulN (xOfZeta c (gwZetaR prob hw c R)) / kTip := by
            congr 1; rw [div_eq_iff hc0.ne']; linarith only [hcum_eq]
    have hx'_eq : x' = xOfZeta c (gwZetaR prob hw c R) :=
      tauPhase_strictMonoOn.injOn hx'_gt.le hx_gt.le htau_eq
    have hΔ_nn : 0 ≤ 3 * virasoroDeltaChart c (-uR) / c := by
      by_contra h
      have h0 : x' = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)
      linarith only [h0, hx'_gt, xiStar_pos]
    have hsq : 3 * virasoroDeltaChart c (-uR) / c = xOfZeta c (gwZetaR prob hw c R) ^ 2 := by
      rw [← hx'_eq]; exact (Real.sq_sqrt hΔ_nn).symm
    have hneg_uR : -uR = (phi c ((-R : ℝ) : ℂ)).re := by dsimp [uR]; ring
    rw [← hneg_uR]; unfold boasT
    field_simp [hc0.ne'] at hsq ⊢; linarith only [hsq]
  refine ⟨hζmin_le_ζR, ?_, ?_, ?_⟩
  · intro ζ hζ_lo
    have hζ_pos : 0 < ζ := lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) hζ_lo
    have hζR_pos : 0 < gwZetaR prob hw c R := (gwZetaMin_pos hc0).trans_le hζmin_le_ζR
    have ht_ge0 : virasoroDeltaChart c 0 ≤ boasT c ζ := by
      rw [virasoroDeltaChart_zero]; unfold boasT xiBar
      have hx_gt := (xOfZeta_spec hc0 hζ_pos).1
      have hsq : xiStar ^ 2 < xOfZeta c ζ ^ 2 := sq_lt_sq' (by linarith [xiStar_pos]) hx_gt
      nlinarith
    have ht_le_iff : boasT c ζ ≤ virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re ↔ ζ ≤ gwZetaR prob hw c R := by
      rw [← hboasT_uR]
      exact (boasT_deriv_and_image hc0).2.1.le_iff_le hζ_pos hζR_pos
    have heq_taper : lowerTaper phi uhat c R (boasT c ζ) = gwTaperWζ prob hw c R ζ := by
      unfold lowerTaper gwTaperWζ
      by_cases hle : ζ ≤ gwZetaR prob hw c R
      · have hle_t := ht_le_iff.mpr hle
        simp only [ht_ge0, hle_t, hle, and_self, ↓reduceIte]
        -- Show `virasoroUChart c (boasT c ζ / c) = -vOfZeta ζ`
        have hv_le_5v : vOfZeta ζ ≤ 5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) :=
          (vOfZeta_mono hζ_pos.le hle).trans (by
            rw [show vOfZeta (gwZetaR prob hw c R) = uR from vOfZeta_zetaOfV (by linarith [Real.rpow_pos_of_pos hc0 (1 / 2 : ℝ)])]
            exact huR_hi_5v)
        have hboas_eq : boasT c ζ = virasoroDeltaChart c (-vOfZeta ζ) := by
          obtain ⟨hx_gt, hcum_eq, _⟩ := xOfZeta_spec hc0 hζ_pos
          obtain ⟨htau, _, hx'_gt⟩ := lowerLangerPhase_band hc0 (u := -vOfZeta ζ)
            (by linarith only [hv_le_5v]) (by linarith only [vOfZeta_pos hζ_pos])
          set x' := √(3 * virasoroDeltaChart c (-vOfZeta ζ) / c)
          have htau_eq : tauPhase x' = tauPhase (xOfZeta c ζ) := by
            rw [htau, neg_neg]; unfold vOfZeta tauPhase
            have hβ_eq : betaTip = (3 * π * kTip / 2) ^ (2 / 3 : ℝ) := by unfold betaTip KTip; congr 1; ring
            have hmul : betaTip * c ^ (2 / 3 : ℝ) = (3 * π * kTip / 2 * c) ^ (2 / 3 : ℝ) := by
              rw [hβ_eq]; exact (@Real.mul_rpow (3 * π * kTip / 2) c (2 / 3 : ℝ) (by positivity [kTip_pos]) hc0.le).symm
            rw [hmul, ← Real.div_rpow (by positivity) (by positivity [kTip_pos])]
            congr 1
            calc (3 * π * ζ / 2) / (3 * π * kTip / 2 * c) = (ζ / c) / kTip := by field_simp [kTip_pos.ne', hc0.ne', Real.pi_pos.ne']
              _ = cumulN (xOfZeta c ζ) / kTip := by congr 1; rw [div_eq_iff hc0.ne']; linarith only [hcum_eq]
          have hx'_eq : x' = xOfZeta c ζ := tauPhase_strictMonoOn.injOn hx'_gt.le hx_gt.le htau_eq
          have hΔ_nn : 0 ≤ 3 * virasoroDeltaChart c (-vOfZeta ζ) / c := by
            by_contra h
            have h0 : x' = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)
            linarith only [h0, hx'_gt, xiStar_pos]
          have hsq : 3 * virasoroDeltaChart c (-vOfZeta ζ) / c = xOfZeta c ζ ^ 2 := by
            rw [← hx'_eq]; exact (Real.sq_sqrt hΔ_nn).symm
          unfold boasT; field_simp [hc0.ne'] at hsq ⊢; linarith only [hsq]
        have hu_abs : |-vOfZeta ζ| ≤ virasoroAC c ^ 2 := by
          rw [abs_neg, abs_of_pos (vOfZeta_pos hζ_pos), virasoroAC_sq c hc0.le]
          have hbv : 10 * virasoroC1 ≤ virasoroBV := virasoroC1_small.trans Contour.virasoroBVChoice_le
          have hsq : (10 * virasoroC1) ^ 2 ≤ virasoroBV ^ 2 := pow_le_pow_left₀ (by have := virasoroC1_pos; positivity) hbv 2
          have h5bv : 5 * virasoroC1 ^ 2 ≤ 2 * virasoroBV ^ 2 := by nlinarith only [hsq]
          have hv_5v : vOfZeta ζ ≤ 5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
            have h1 := vOfZeta_mono hζ_pos.le hle
            have huR_nn : 0 ≤ uR := by linarith only [huR_lo, Real.rpow_pos_of_pos hc0 (1 / 2 : ℝ)]
            rw [show vOfZeta (gwZetaR prob hw c R) = uR from vOfZeta_zetaOfV huR_nn] at h1
            exact h1.trans huR_hi_5v
          exact hv_5v.trans (mul_le_mul_of_nonneg_right h5bv (Real.rpow_nonneg hc0.le (2 / 3 : ℝ)))
        have hU_eq : virasoroUChart c (boasT c ζ / c) = -vOfZeta ζ := by
          rw [hboas_eq]; exact virasoroUChart_deltaChart hc0 hu_abs
        rw [hU_eq]
        unfold lowerWR lowerW6 gwTaperV
        dsimp only [uhat]
        have h12 : (- -gwUhat prob.w hw hA c (-vOfZeta ζ) / R) ^ 12 =
            (-gwUhat prob.w hw hA c (-vOfZeta ζ) / R) ^ 12 := by ring
        rw [h12]
      · have hnot_t : ¬ (virasoroDeltaChart c 0 ≤ boasT c ζ ∧ boasT c ζ ≤ virasoroDeltaChart c (phi c ((-R : ℝ) : ℂ)).re) :=
          fun h => hle (ht_le_iff.mp h.2)
        simp only [hnot_t, hle, ↓reduceIte]
    refine ⟨heq_taper, ?_, ?_⟩
    · unfold gwTaperWζ; split_ifs with hle
      · obtain ⟨_, htv_lo, _, _, _, htv_le⟩ := hv_props hζ_lo hle
        have hv_pos : 0 < gwTaperV prob hw c ζ := lt_of_lt_of_le (by have := vOfZeta_pos hζ_pos; positivity) htv_lo
        have ht_pos : 0 < (gwTaperV prob hw c ζ / R) ^ 12 := by positivity
        have ht_le1 : (gwTaperV prob hw c ζ / R) ^ 12 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hR_pos).mpr htv_le)
        unfold lowerW6; nlinarith only [ht_pos, ht_le1]
      · exact zero_lt_one
    · unfold gwTaperWζ; split_ifs with hle
      · unfold lowerW6; linarith only [sq_nonneg (1 - (gwTaperV prob hw c ζ / R) ^ 12)]
      · exact le_rfl
  · -- Early layer bound: `gwTaperWζ ≤ 2 * 400^{12} * c^{-2}` on `[gwZetaMin c, 2 * gwZetaMin c]`
    intro ζ hζ_lo hζ_hi
    have hζ_pos : 0 < ζ := (gwZetaMin_pos hc0).trans_le hζ_lo
    have hζ_half : gwZetaMin c / 2 ≤ ζ := (half_le_self (gwZetaMin_pos hc0).le).trans hζ_lo
    have hv_le : vOfZeta ζ ≤ 2 * c ^ (1 / 3 : ℝ) := by
      have h1 := vOfZeta_mono hζ_pos.le hζ_hi
      have h2 : vOfZeta (2 * gwZetaMin c) = 2 ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := by
        unfold vOfZeta
        rw [show 3 * π * (2 * gwZetaMin c) / 2 = 2 * (3 * π * gwZetaMin c / 2) by ring,
          Real.mul_rpow (by norm_num) (by positivity [gwZetaMin_pos hc0])]
        have : (3 * π * gwZetaMin c / 2) ^ (2 / 3 : ℝ) = c ^ (1 / 3 : ℝ) := hv_zmin
        rw [this]
      have h2_le : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hc0.le _))
    have hζ_le_R : ζ ≤ gwZetaR prob hw c R := by
      rw [← zetaOfV_vOfZeta hζ_pos.le]; unfold gwZetaR
      exact (zetaOfV_le_iff (vOfZeta_pos hζ_pos).le (by linarith [Real.rpow_pos_of_pos hc0 (1 / 2 : ℝ)])).mpr
        (hv_le.trans (h2c13_c12.trans huR_lo))
    obtain ⟨_, htv_lo, htv_hi, _, _, htv_le⟩ := hv_props hζ_half hζ_le_R
    have hv_pos : 0 < gwTaperV prob hw c ζ := lt_of_lt_of_le (by have := vOfZeta_pos hζ_pos; positivity) htv_lo
    unfold gwTaperWζ; rw [ite_eq_left hζ_le_R]
    have hwr : 1 - lowerW6 R (gwTaperV prob hw c ζ) ≤ 2 * (gwTaperV prob hw c ζ / R) ^ 12 := by
      unfold lowerW6; nlinarith [sq_nonneg ((gwTaperV prob hw c ζ / R) ^ 12)]
    have hrat : gwTaperV prob hw c ζ / R ≤ 400 * c ^ (-(1 / 6 : ℝ)) := by
      have htv3 : gwTaperV prob hw c ζ ≤ 4 * c ^ (1 / 3 : ℝ) := by linarith
      have hrp : c ^ (1 / 3 : ℝ) / c ^ (1 / 2 : ℝ) = c ^ (-(1 / 6 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hc0.le, ← Real.rpow_add hc0]; norm_num
      calc gwTaperV prob hw c ζ / R ≤ (4 * c ^ (1 / 3 : ℝ)) / (c ^ (1 / 2 : ℝ) / 100) := by
            exact div_le_div₀ (by positivity) htv3 (by positivity) hR.1
        _ = 400 * (c ^ (1 / 3 : ℝ) / c ^ (1 / 2 : ℝ)) := by ring
        _ = 400 * c ^ (-(1 / 6 : ℝ)) := by rw [hrp]
    have hpow12 : (gwTaperV prob hw c ζ / R) ^ 12 ≤ (400 : ℝ) ^ 12 * c ^ (-2 : ℝ) := by
      calc (gwTaperV prob hw c ζ / R) ^ 12 ≤ (400 * c ^ (-(1 / 6 : ℝ))) ^ 12 :=
            pow_le_pow_left₀ (by positivity) hrat 12
        _ = (400 : ℝ) ^ 12 * (c ^ (-(1 / 6 : ℝ))) ^ (12 : ℕ) := by rw [mul_pow]
        _ = (400 : ℝ) ^ 12 * c ^ (-2 : ℝ) := by
            rw [← Real.rpow_natCast (c ^ (-(1 / 6 : ℝ))) 12, ← Real.rpow_mul hc0.le]; norm_num
    exact (hwr.trans (mul_le_mul_of_nonneg_left hpow12 zero_le_two)).trans_eq (by ring)
  · -- First derivative of `gwTaperWζ`: globally `C¹` on `[gwZetaMin c / 2, ∞)` with `|W1| ≤ 48 W / ζ`
    let W1 : ℝ → ℝ := fun ζ =>
      if ζ ≤ gwZetaR prob hw c R then
        24 * (1 - (gwTaperV prob hw c ζ / R) ^ 12) * (gwTaperV prob hw c ζ / R) ^ 11 * (v1 ζ / R)
      else 0
    refine ⟨W1, fun {ζ} hζ_lo => ?_⟩
    have hζ_pos : 0 < ζ := lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) hζ_lo
    rcases lt_trichotomy ζ (gwZetaR prob hw c R) with hlt | rfl | hgt
    · obtain ⟨hd_v, htv_lo, _, hv1_pos, hv1_le, htv_le⟩ := hv_props hζ_lo hlt.le
      have hv_pos : 0 < gwTaperV prob hw c ζ := lt_of_lt_of_le (by have := vOfZeta_pos hζ_pos; positivity) htv_lo
      have hev_W : gwTaperWζ prob hw c R =ᶠ[𝓝 ζ] fun t => 1 - lowerW6 R (gwTaperV prob hw c t) := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        unfold gwTaperWζ; simp only [ht.le, ↓reduceIte]
      have hd_poly : HasDerivAt (fun t => 1 - lowerW6 R (gwTaperV prob hw c t)) (W1 ζ) ζ := by
        have h1 : HasDerivAt (fun t => (gwTaperV prob hw c t / R) ^ 12)
            (12 * (gwTaperV prob hw c ζ / R) ^ 11 * (v1 ζ / R)) ζ :=
          ((hd_v.div_const R).pow 12).congr_deriv (by norm_num)
        have h2 : HasDerivAt (fun t => (1 - (gwTaperV prob hw c t / R) ^ 12) ^ 2)
            (2 * (1 - (gwTaperV prob hw c ζ / R) ^ 12) * (-(12 * (gwTaperV prob hw c ζ / R) ^ 11 * (v1 ζ / R)))) ζ :=
          (((hasDerivAt_const ζ (1 : ℝ)).sub h1).pow 2).congr_deriv (by simp only [Pi.sub_apply]; ring)
        have h3 := (hasDerivAt_const ζ (1 : ℝ)).sub h2
        refine h3.congr_deriv ?_
        dsimp [W1]; simp only [hlt.le, ↓reduceIte]; ring
      refine ⟨hd_poly.congr_of_eventuallyEq hev_W, ?_⟩
      dsimp [W1]; simp only [hlt.le, ↓reduceIte]
      set t := (gwTaperV prob hw c ζ / R) ^ 12
      have ht_nn : 0 ≤ t := by positivity
      have ht_le1 : t ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hR_pos).mpr htv_le)
      have hW_eq : gwTaperWζ prob hw c R ζ = t * (2 - t) := by
        unfold gwTaperWζ lowerW6; simp only [hlt.le, ↓reduceIte]; dsimp [t]; ring
      have hW1_nn : 0 ≤ 24 * (1 - t) * (gwTaperV prob hw c ζ / R) ^ 11 * (v1 ζ / R) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)) (div_nonneg hv1_pos.le hR_pos.le)
      rw [abs_of_nonneg hW1_nn, hW_eq]
      have hfac : (gwTaperV prob hw c ζ / R) ^ 11 * (v1 ζ / R) = t * (v1 ζ / gwTaperV prob hw c ζ) := by
        dsimp [t]; field_simp [hR_pos.ne', hv_pos.ne']
      rw [mul_assoc, hfac]
      have hv1_rat : v1 ζ / gwTaperV prob hw c ζ ≤ 2 / ζ := by
        rw [div_le_iff₀ hv_pos]
        calc v1 ζ = |v1 ζ| := (abs_of_pos hv1_pos).symm
          _ ≤ 2 * gwTaperV prob hw c ζ / ζ := hv1_le
          _ = 2 / ζ * gwTaperV prob hw c ζ := by ring
      calc 24 * (1 - t) * (t * (v1 ζ / gwTaperV prob hw c ζ))
          ≤ 24 * 1 * (t * (2 / ζ)) := by gcongr; linarith
        _ = 48 * t / ζ := by ring
        _ ≤ 48 * (t * (2 - t)) / ζ := by gcongr; nlinarith
    · -- At `ζ = gwZetaR`: `gwTaperV = R`, so both left and right derivatives equal `0 = W1 (gwZetaR)`!
      obtain ⟨hd_v, htv_lo, _, _, _, _⟩ := hv_props hζ_lo le_rfl
      have hv_at_R : gwTaperV prob hw c (gwZetaR prob hw c R) = R := by
        unfold gwTaperV gwZetaR
        have huR_nn : 0 ≤ -(gwPhi prob.w hw hA c ((-R : ℝ) : ℂ)).re := by
          change 0 ≤ uR; linarith only [huR_lo, Real.rpow_pos_of_pos hc0 (1 / 2 : ℝ)]
        rw [vOfZeta_zetaOfV huR_nn]
        simp only [neg_neg]
        rw [hinv_phi (-R) (by simpa [abs_of_pos hR_pos] using hR_le_rmax), neg_neg]
      have hW1_zero : W1 (gwZetaR prob hw c R) = 0 := by
        dsimp [W1]; simp only [le_rfl, ↓reduceIte]
        rw [hv_at_R, div_self hR_pos.ne', one_pow, sub_self, mul_zero, zero_mul, zero_mul]
      rw [hW1_zero]
      have hd_left : HasDerivWithinAt (gwTaperWζ prob hw c R) 0 (Iic (gwZetaR prob hw c R)) (gwZetaR prob hw c R) := by
        have h1 : HasDerivAt (fun t => (gwTaperV prob hw c t / R) ^ 12)
            (12 * (gwTaperV prob hw c (gwZetaR prob hw c R) / R) ^ 11 * (v1 (gwZetaR prob hw c R) / R))
            (gwZetaR prob hw c R) :=
          ((hd_v.div_const R).pow 12).congr_deriv (by norm_num)
        have h2 : HasDerivAt (fun t => 1 - lowerW6 R (gwTaperV prob hw c t)) 0 (gwZetaR prob hw c R) := by
          have ha := ((hasDerivAt_const (gwZetaR prob hw c R) (1 : ℝ)).sub h1).pow 2
          have hb := (hasDerivAt_const (gwZetaR prob hw c R) (1 : ℝ)).sub ha
          refine hb.congr_deriv ?_
          simp only [Pi.sub_apply]
          rw [hv_at_R, div_self hR_pos.ne', one_pow, sub_self]; ring
        exact h2.hasDerivWithinAt.congr (fun t ht => by unfold gwTaperWζ; simp only [mem_Iic.mp ht, ↓reduceIte])
          (by unfold gwTaperWζ; simp only [le_rfl, ↓reduceIte])
      have hd_right : HasDerivWithinAt (gwTaperWζ prob hw c R) 0 (Ici (gwZetaR prob hw c R)) (gwZetaR prob hw c R) := by
        refine (hasDerivWithinAt_const (gwZetaR prob hw c R) _ (1 : ℝ)).congr (fun t ht => ?_)
          (by unfold gwTaperWζ lowerW6; simp only [le_rfl, ↓reduceIte]; rw [hv_at_R, div_self hR_pos.ne']; ring)
        rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt'
        · unfold gwTaperWζ lowerW6; simp only [le_rfl, ↓reduceIte]; rw [hv_at_R, div_self hR_pos.ne']; ring
        · unfold gwTaperWζ; simp only [not_le.mpr hgt', ↓reduceIte]
      have hd_tot : HasDerivAt (gwTaperWζ prob hw c R) 0 (gwZetaR prob hw c R) := by
        have hunion := hd_left.union hd_right
        rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      refine ⟨hd_tot, ?_⟩
      rw [abs_zero]
      have hW_nn : 0 ≤ gwTaperWζ prob hw c R (gwZetaR prob hw c R) := by
        unfold gwTaperWζ lowerW6; simp only [le_rfl, ↓reduceIte]; rw [hv_at_R, div_self hR_pos.ne']; norm_num
      positivity
    · have hev_1 : gwTaperWζ prob hw c R =ᶠ[𝓝 ζ] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with t ht
        unfold gwTaperWζ; simp only [not_le.mpr ht, ↓reduceIte]
      have hd_0 : HasDerivAt (gwTaperWζ prob hw c R) 0 ζ :=
        (hasDerivAt_const ζ (1 : ℝ)).congr_of_eventuallyEq hev_1
      dsimp [W1]; simp only [not_le.mpr hgt, ↓reduceIte]
      refine ⟨hd_0, ?_⟩
      rw [abs_zero]; unfold gwTaperWζ; simp only [not_le.mpr hgt, ↓reduceIte]; positivity

/-- Combined `C¹` regularity, relative derivative bound `|P'| ≤ C_P P / ζ`, and Gaussian-window
comparability `P(ζ₁) ≤ 2 P(ζ₂)` for `gwPζ`. -/
lemma gwPζ_properties (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∃ c_P C_P : ℝ, max 10000 (24 * prob.totalShift) ≤ c_P ∧ 0 < C_P ∧
      ∀ {c R : ℝ}, c_P ≤ c → MesoscopicRadiusRange c R →
        ∃ P1 : ℝ → ℝ,
          (∀ {ζ : ℝ}, gwZetaMin c / 2 ≤ ζ →
            0 < gwPζ prob hw c R ζ ∧
            HasDerivAt (gwPζ prob hw c R) (P1 ζ) ζ ∧
            |P1 ζ| ≤ C_P * gwPζ prob hw c R ζ / ζ) ∧
          (∀ {ζ₁ ζ₂ : ℝ}, gwZetaMin c / 2 ≤ ζ₁ → gwZetaMin c / 2 ≤ ζ₂ →
            |ζ₁ - ζ₂| ≤ 8 * Real.log c + 1 →
            gwPζ prob hw c R ζ₁ ≤ 2 * gwPζ prob hw c R ζ₂) := by
  obtain ⟨C_P0, hCP0, hP0⟩ := gwP0_deriv1_bound prob
  obtain ⟨c_T, hcT, hT⟩ := gwTaperWζ_properties prob hw
  let C_P : ℝ := 48 + C_P0
  have hev : ∀ᶠ c : ℝ in atTop, C_P * (8 * Real.log c + 1) / (gwZetaMin c / 2) ≤ Real.log 2 := by
    have ht : Tendsto (fun c : ℝ => C_P * (8 * Real.log c + 1) / (gwZetaMin c / 2)) atTop (𝓝 0) := by
      have h1 : ∀ᶠ c : ℝ in atTop,
          0 ≤ C_P * (8 * Real.log c + 1) / (gwZetaMin c / 2) ∧
          C_P * (8 * Real.log c + 1) / (gwZetaMin c / 2) ≤ C_P * (99 * π) * c ^ (-(1 / 4 : ℝ)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
        have hc0 : 0 < c := by linarith
        have hlog : Real.log c ≤ 4 * c ^ (1 / 4 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hc0 (1 / 4 : ℝ))
          rw [Real.log_rpow hc0] at h; linarith only [h]
        have h14 : 1 ≤ c ^ (1 / 4 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
        refine ⟨by have := Real.log_nonneg hc1; have := gwZetaMin_pos hc0; positivity, ?_⟩
        have hpow : c ^ (1 / 4 : ℝ) * c ^ (-(1 / 2 : ℝ)) = c ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hc0]; congr 1; norm_num
        calc C_P * (8 * Real.log c + 1) / (gwZetaMin c / 2)
            ≤ C_P * (33 * c ^ (1 / 4 : ℝ)) / ((1 / (3 * π)) * c ^ (1 / 2 : ℝ)) := by
              unfold gwZetaMin; gcongr
              · linarith only [hlog, h14]
              · exact le_of_eq (by ring)
          _ = C_P * (99 * π) * (c ^ (1 / 4 : ℝ) * c ^ (-(1 / 2 : ℝ))) := by
              rw [Real.rpow_neg hc0.le]; field_simp [Real.pi_ne_zero]; ring
          _ = C_P * (99 * π) * c ^ (-(1 / 4 : ℝ)) := by rw [hpow]
      have h0 : Tendsto (fun c : ℝ => C_P * (99 * π) * c ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (C_P * (99 * π))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.mono h1 fun _ h => h.1) (Eventually.mono h1 fun _ h => h.2)
    exact ht.eventually (Iic_mem_nhds (Real.log_pos one_lt_two))
  obtain ⟨c_cmp, hc_cmp⟩ := eventually_atTop.mp hev
  refine ⟨max c_T c_cmp, C_P, hcT.trans (le_max_left _ _), by dsimp [C_P]; positivity,
    fun {c R} hc hR => ?_⟩
  have hcT' : c_T ≤ c := (le_max_left _ _).trans hc
  have hc_cmp' : c_cmp ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [(le_max_left _ _).trans (hcT.trans hcT')]
  obtain ⟨P0', hP0'⟩ := hP0 hc0
  obtain ⟨_, hW_bds, _, ⟨W1, hW1⟩⟩ := hT hcT' hR
  let P1 : ℝ → ℝ := fun ζ => W1 ζ * gwP0 prob c ζ + gwTaperWζ prob hw c R ζ * P0' ζ
  have hP_pt : ∀ {ζ : ℝ}, gwZetaMin c / 2 ≤ ζ →
      0 < gwPζ prob hw c R ζ ∧ HasDerivAt (gwPζ prob hw c R) (P1 ζ) ζ ∧
      |P1 ζ| ≤ C_P * gwPζ prob hw c R ζ / ζ := fun {ζ} hζ => by
    have hζ_pos : 0 < ζ := lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) hζ
    have hP0_pos : 0 < gwP0 prob c ζ := gwP0_pos prob hc0 hζ_pos
    obtain ⟨_, hW_pos, _⟩ := hW_bds hζ
    obtain ⟨hd_P0, hP0_bd⟩ := hP0' hζ_pos
    obtain ⟨hd_W, hW_bd⟩ := hW1 hζ
    refine ⟨mul_pos hW_pos hP0_pos, hd_W.mul hd_P0, ?_⟩
    dsimp [P1]
    calc |W1 ζ * gwP0 prob c ζ + gwTaperWζ prob hw c R ζ * P0' ζ|
        ≤ |W1 ζ| * gwP0 prob c ζ + gwTaperWζ prob hw c R ζ * |P0' ζ| := by
          have := abs_add_le (W1 ζ * gwP0 prob c ζ) (gwTaperWζ prob hw c R ζ * P0' ζ)
          rwa [abs_mul, abs_mul, abs_of_pos hP0_pos, abs_of_pos hW_pos] at this
      _ ≤ (48 * gwTaperWζ prob hw c R ζ / ζ) * gwP0 prob c ζ +
            gwTaperWζ prob hw c R ζ * (C_P0 * gwP0 prob c ζ / ζ) := add_le_add
          (mul_le_mul_of_nonneg_right hW_bd hP0_pos.le) (mul_le_mul_of_nonneg_left hP0_bd hW_pos.le)
      _ = C_P * gwPζ prob hw c R ζ / ζ := by unfold gwPζ; dsimp [C_P]; ring
  refine ⟨P1, hP_pt, fun {ζ₁ ζ₂} h1 h2 hdist => ?_⟩
  -- MVT on `log (gwPζ)` gives `|log P(ζ₁) - log P(ζ₂)| ≤ C_P * |ζ₁ - ζ₂| / (gwZetaMin c / 2) ≤ log 2`
  have hlog_le : |Real.log (gwPζ prob hw c R ζ₁) - Real.log (gwPζ prob hw c R ζ₂)| ≤ Real.log 2 := by
    rcases eq_or_ne ζ₁ ζ₂ with rfl | hne
    · simp [Real.log_nonneg one_le_two]
    · set a := min ζ₁ ζ₂; set b := max ζ₁ ζ₂
      have hab : a < b := min_lt_max.mpr hne
      have ha_ge : gwZetaMin c / 2 ≤ a := le_min h1 h2
      have hlog_hd : ∀ t ∈ Icc a b, HasDerivAt (fun u => Real.log (gwPζ prob hw c R u))
          (P1 t / gwPζ prob hw c R t) t := fun t ht =>
        (hP_pt (ha_ge.trans ht.1)).2.1.log (hP_pt (ha_ge.trans ht.1)).1.ne'
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => Real.log (gwPζ prob hw c R u))
        (fun t => P1 t / gwPζ prob hw c R t) hab
        (fun t ht => (hlog_hd t ht).continuousAt.continuousWithinAt)
        (fun t ht => hlog_hd t ⟨ht.1.le, ht.2.le⟩)
      have hξ_ge : gwZetaMin c / 2 ≤ ξ := ha_ge.trans hξ.1.le
      have hdiff_ab : b - a = |ζ₁ - ζ₂| := by
        dsimp [a, b]
        rcases le_total ζ₁ ζ₂ with h | h
        · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      have hlog_ab : |Real.log (gwPζ prob hw c R ζ₁) - Real.log (gwPζ prob hw c R ζ₂)| =
          |Real.log (gwPζ prob hw c R b) - Real.log (gwPζ prob hw c R a)| := by
        dsimp [a, b]
        rcases le_total ζ₁ ζ₂ with h | h
        · rw [min_eq_left h, max_eq_right h, abs_sub_comm]
        · rw [min_eq_right h, max_eq_left h]
      rw [hlog_ab, show Real.log (gwPζ prob hw c R b) - Real.log (gwPζ prob hw c R a) =
          (P1 ξ / gwPζ prob hw c R ξ) * (b - a) by rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hab).ne'],
        abs_mul, abs_of_pos (sub_pos.mpr hab), hdiff_ab]
      have hrat : |P1 ξ / gwPζ prob hw c R ξ| ≤ C_P / (gwZetaMin c / 2) := by
        have hPξ := (hP_pt hξ_ge).1
        rw [abs_div, abs_of_pos hPξ]
        calc |P1 ξ| / gwPζ prob hw c R ξ ≤ (C_P * gwPζ prob hw c R ξ / ξ) / gwPζ prob hw c R ξ := by
              gcongr; exact (hP_pt hξ_ge).2.2
          _ = C_P / ξ := by field_simp [hPξ.ne']
          _ ≤ C_P / (gwZetaMin c / 2) := div_le_div_of_nonneg_left (by dsimp [C_P]; positivity) (half_pos (gwZetaMin_pos hc0)) hξ_ge
      calc |P1 ξ / gwPζ prob hw c R ξ| * |ζ₁ - ζ₂|
          ≤ (C_P / (gwZetaMin c / 2)) * (8 * Real.log c + 1) :=
            mul_le_mul hrat hdist (abs_nonneg _) (by have := gwZetaMin_pos hc0; dsimp [C_P]; positivity)
        _ = C_P * (8 * Real.log c + 1) / (gwZetaMin c / 2) := by ring
        _ ≤ Real.log 2 := hc_cmp c hc_cmp'
  have h1_pos := (hP_pt h1).1
  have h2_pos := (hP_pt h2).1
  have hsub : Real.log (gwPζ prob hw c R ζ₁) ≤ Real.log (2 * gwPζ prob hw c R ζ₂) := by
    rw [Real.log_mul two_ne_zero h2_pos.ne']
    linarith [(abs_le.mp hlog_le).2]
  exact (Real.log_le_log_iff h1_pos (mul_pos two_pos h2_pos)).mp hsub

/-! ### 4. General-weight unwrapped phase `gwUnwrappedTheta`: sine identity & `C¹` derivative bound -/

lemma sin_lowerThetaEps_gw_eq (prob : FixedWeightProblem) {ε c x : ℝ} (hε : 0 ≤ ε) (hx : xiStar < x) :
    Real.sin (lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε (lowerY x) - 2 * π * c * cumulN x) =
      Real.sin (gwUnwrappedTheta prob ε x - 2 * π * c * cumulN x) := by
  set y := lowerY x
  have hy_mem : y ∈ Ioo (0 : ℝ) 1 := yOfX_mem hx
  set τ := slitTau y
  have hτ_pos : 0 < τ := by
    dsimp [τ]; unfold slitTau
    have h1 : 0 < Real.artanh y := by
      rw [Real.artanh_eq_half_log ⟨by linarith [hy_mem.1], hy_mem.2.le⟩]
      have hlog : 0 < Real.log ((1 + y) / (1 - y)) :=
        Real.log_pos ((one_lt_div (by linarith [hy_mem.2])).mpr (by linarith [hy_mem.1]))
      linarith
    positivity [Real.pi_pos]
  have htanh : Real.tanh (π * τ / 4) = y := tanh_slitTau hy_mem
  have hexp_G : Complex.exp (Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ)) =
      Complex.exp (Complex.I * (thetaOutWAT prob τ : ℂ)) := by
    have h := exp_I_arg_goutWA_eq_thetaOutWAT prob hτ_pos
    rwa [htanh] at h
  -- Regularizer factor `2 arg (M̃_ε(iy)) = -2 arctan (ε y / (a + ε))` (reuses `sin_lowerThetaEps_eq` logic)
  have hmt_arg : Complex.arg (lowerMt ε (Complex.I * (y : ℂ))) =
      -Real.arctan (ε * y / (slitA x + ε)) := by
    set a := slitA x
    have ha0 : 0 < a := slitA_pos x
    have h1y : 1 - y ^ 2 = a := one_sub_lowerY_sq hx
    have hmt : lowerMt ε (Complex.I * (y : ℂ)) =
        (((1 + ε) * a : ℝ) : ℂ) * (((a + ε : ℝ) : ℂ) + Complex.I * ((ε * y : ℝ) : ℂ))⁻¹ := by
      unfold lowerMt
      have e1 : 1 + (Complex.I * (y : ℂ)) ^ 2 = ((a : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq, ← h1y]; push_cast; ring
      rw [e1, div_eq_mul_inv]; congr 1 <;> (push_cast; ring)
    have hden_re : 0 < ((((a + ε : ℝ) : ℂ) + Complex.I * ((ε * y : ℝ) : ℂ))).re := by simp; linarith
    have hden_arg : Complex.arg ((((a + ε : ℝ) : ℂ) + Complex.I * ((ε * y : ℝ) : ℂ))) =
        Real.arctan (ε * y / (a + ε)) := by
      set z := (((a + ε : ℝ) : ℂ) + Complex.I * ((ε * y : ℝ) : ℂ))
      have hz_ne : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hden_re; exact lt_irrefl 0 hden_re
      have harg_lt : |z.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hden_re)
      have htan : Real.tan z.arg = z.im / z.re := by
        rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz_ne]
        field_simp [norm_ne_zero_iff.mpr hz_ne]
      have hre : z.re = a + ε := by simp [z]
      have him : z.im = ε * y := by simp [z]
      rw [hre, him] at htan
      rw [← htan, Real.arctan_tan (abs_lt.mp harg_lt).1 (abs_lt.mp harg_lt).2]
    have harg_ne_pi : ((((a + ε : ℝ) : ℂ) + Complex.I * ((ε * y : ℝ) : ℂ))).arg ≠ π := by
      have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hden_re)
      linarith [(abs_lt.mp hlt).2, Real.pi_pos]
    rw [hmt, Complex.arg_real_mul _ (mul_pos (by linarith) ha0),
      Complex.arg_inv, ite_eq_right_iff.mpr (fun h => absurd h harg_ne_pi), hden_arg]
  have hexp_all :
      Complex.exp (((lowerThetaEps (GoutWA prob.w (nullAmp prob)) ε y - 2 * π * c * cumulN x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((gwUnwrappedTheta prob ε x - 2 * π * c * cumulN x : ℝ) : ℂ) * Complex.I) := by
    unfold lowerThetaEps gwUnwrappedTheta
    rw [hmt_arg]
    have h1 : (((Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) +
        2 * -Real.arctan (ε * y / (slitA x + ε)) - 2 * π * c * cumulN x : ℝ) : ℂ) * Complex.I) =
      Complex.I * (Complex.arg (GoutWA prob.w (nullAmp prob) (Complex.I * (y : ℂ))) : ℂ) +
      (((-2 * Real.arctan (ε * y / (slitA x + ε)) - 2 * π * c * cumulN x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have h2 : (((thetaOutWAT prob τ - 2 * Real.arctan (ε * y / (slitA x + ε)) - 2 * π * c * cumulN x : ℝ) : ℂ) * Complex.I) =
      Complex.I * (thetaOutWAT prob τ : ℂ) +
      (((-2 * Real.arctan (ε * y / (slitA x + ε)) - 2 * π * c * cumulN x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2, Complex.exp_add, Complex.exp_add, hexp_G]
  have him := congrArg Complex.im hexp_all
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at him
  exact him

/-- First-derivative bound `|W₁'(ζ)| + |θ'(ζ)| ≤ C_osc (ζ⁻¹ + c⁻¹)` for general-weight
`gwUnwrappedTheta` and `lowerWeps` on `ζ > 0` and `c ≥ 10000`. -/
lemma gwWeps_theta_deriv1_bounds (prob : FixedWeightProblem) :
    ∃ C_osc : ℝ, 0 < C_osc ∧ ∀ {c : ℝ}, 10000 ≤ c →
      let W1 := fun ζ => lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c ζ))
      let θ := fun ζ => gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c ζ)
      ∃ W1' θ' : ℝ → ℝ, ∀ {ζ : ℝ}, 0 < ζ →
        HasDerivAt W1 (W1' ζ) ζ ∧ HasDerivAt θ (θ' ζ) ζ ∧
        |W1' ζ| ≤ C_osc * (ζ⁻¹ + c⁻¹) ∧ |θ' ζ| ≤ C_osc * (ζ⁻¹ + c⁻¹) := by
  obtain ⟨C_W, hCW, hW_vir⟩ := lowerWeps_unwrappedTheta_deriv_bounds
  obtain ⟨M_θ, hMθ_nn, hmt_x⟩ := thetaMt_x_deriv_bounds
  obtain ⟨M_Y, hMY_pos, hy_data⟩ := lowerY_deriv_bounds
  obtain ⟨C_th, hCth_pos, Θ1, _, hd_Θ1, _, _, hΘ_bd⟩ := continuous_thetaOutWA_data prob
  obtain ⟨C_x, hCx_pos, hx_bounds⟩ := xOfZeta_deriv_bounds
  -- Lower bound `lowerY x ≥ c_min * √(min (x - xiStar) 1)` via `lowerY_deriv_bounds` is simpler directly:
  -- Actually `d/dx (slitTau (lowerY x)) = 4/(π slitA x) * y'(x) = 2 sinh(π x) / ((cosh(π x) + √2) * lowerY x)`
  -- and we already have `|y'(x)| ≤ M_Y * m^{-1/2}`! Wait: `slitA x` cancels in `y'(x) / slitA x`!
  -- Specifically, `|y'(x) / slitA x| = π sinh(π x) / ((cosh(π x) + √2) * 2 * lowerY x)`.
  -- Better: use `lowerY x ≥ c_y * √(min (x - xiStar) 1)` directly (10 lines)!
  let D_ch : ℝ := Real.cosh (π * (xiStar + 1)) + Real.sqrt 2
  let c_min : ℝ := min (Real.sqrt (π / D_ch)) (Real.sqrt (1 - slitA (xiStar + 1)))
  have hcmin_pos : 0 < c_min := by
    have hD : 0 < D_ch := by dsimp [D_ch]; have := Real.cosh_pos (π * (xiStar + 1)); positivity
    have h1 : 0 < 1 - slitA (xiStar + 1) := by linarith [slitA_lt_one (by linarith : xiStar < xiStar + 1)]
    exact lt_min (Real.sqrt_pos.mpr (div_pos Real.pi_pos hD)) (Real.sqrt_pos.mpr h1)
  have hy_lb : ∀ {x : ℝ}, xiStar < x → c_min * Real.sqrt (min (x - xiStar) 1) ≤ lowerY x := by
    intro x hx
    have h1y : 1 - slitA x = lowerY x ^ 2 := by linarith [one_sub_lowerY_sq hx]
    have hy_pos : 0 < lowerY x := (yOfX_mem hx).1
    rcases le_or_gt x (xiStar + 1) with hx1 | hx1
    · rw [min_eq_left (by linarith)]
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => Real.cosh (π * t))
        (fun t => π * Real.sinh (π * t)) hx
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn
        (fun t _ => ((Real.hasDerivAt_cosh (π * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul π)).congr_deriv (by ring))
      have hch_xi : Real.cosh (π * xiStar) = Real.sqrt 2 := by
        have h := Real.cosh_sq_sub_sinh_sq (π * xiStar)
        rw [sinh_pi_mul_xiStar, one_pow] at h
        rw [← Real.sqrt_sq (Real.cosh_pos _).le]; congr 1; linarith
      have hsh_ge1 : 1 ≤ Real.sinh (π * ξ) := by
        rw [← sinh_pi_mul_xiStar]
        exact (Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hξ.1 Real.pi_pos)).le
      have hnum_ge : π * (x - xiStar) ≤ Real.cosh (π * x) - Real.sqrt 2 := by
        rw [hch_xi, eq_div_iff (sub_pos.mpr hx).ne'] at hslope
        have : π * 1 * (x - xiStar) ≤ π * Real.sinh (π * ξ) * (x - xiStar) := by
          have := sub_pos.mpr hx; have := Real.pi_pos; gcongr
        linarith
      have hden_le : Real.cosh (π * x) + Real.sqrt 2 ≤ D_ch := by
        have hx0 := xiStar_pos.trans hx
        have hch_le : Real.cosh (π * x) ≤ Real.cosh (π * (xiStar + 1)) := Real.cosh_le_cosh.mpr (by
          rw [abs_of_nonneg (mul_pos Real.pi_pos hx0).le,
            abs_of_nonneg (mul_pos Real.pi_pos (by linarith [xiStar_pos] : (0 : ℝ) < xiStar + 1)).le]
          exact mul_le_mul_of_nonneg_left hx1 Real.pi_pos.le)
        dsimp [D_ch]; linarith
      have hsq_ge : (π / D_ch) * (x - xiStar) ≤ lowerY x ^ 2 := by
        rw [← h1y]; unfold slitA
        have hden_x : 0 < Real.cosh (π * x) + Real.sqrt 2 := by have := Real.cosh_pos (π * x); positivity
        rw [show 1 - 2 * Real.sqrt 2 / (Real.cosh (π * x) + Real.sqrt 2) =
            (Real.cosh (π * x) - Real.sqrt 2) / (Real.cosh (π * x) + Real.sqrt 2) by field_simp [hden_x.ne']; ring]
        calc (π / D_ch) * (x - xiStar) = (π * (x - xiStar)) / D_ch := by ring
          _ ≤ (Real.cosh (π * x) - Real.sqrt 2) / D_ch := by gcongr
          _ ≤ (Real.cosh (π * x) - Real.sqrt 2) / (Real.cosh (π * x) + Real.sqrt 2) := by
              have hnn : 0 ≤ Real.cosh (π * x) - Real.sqrt 2 := by have := mul_pos Real.pi_pos (sub_pos.mpr hx); linarith
              gcongr
      have hcy : Real.sqrt (π / D_ch) * Real.sqrt (x - xiStar) ≤ lowerY x := by
        rw [← Real.sqrt_mul (by dsimp [D_ch]; have := Real.cosh_pos (π * (xiStar + 1)); positivity)]
        exact Real.sqrt_le_iff.mpr ⟨hy_pos.le, hsq_ge⟩
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans hcy
    · rw [min_eq_right (by linarith), Real.sqrt_one, mul_one]
      have hx0 := xiStar_pos.trans hx
      have hch_le : Real.cosh (π * (xiStar + 1)) ≤ Real.cosh (π * x) := Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (mul_pos Real.pi_pos (by linarith [xiStar_pos] : (0 : ℝ) < xiStar + 1)).le,
          abs_of_nonneg (mul_pos Real.pi_pos hx0).le]
        exact mul_le_mul_of_nonneg_left hx1.le Real.pi_pos.le)
      have ha_le : slitA x ≤ slitA (xiStar + 1) := by
        unfold slitA
        have h1 : 0 < Real.cosh (π * (xiStar + 1)) + Real.sqrt 2 := by
          have := Real.cosh_pos (π * (xiStar + 1)); positivity
        gcongr
      exact (min_le_right _ _).trans (Real.sqrt_le_iff.mpr ⟨hy_pos.le, by linarith⟩)
  let M_tot : ℝ := C_th * (2 / c_min) + M_θ
  let C_osc : ℝ := max C_W (M_tot * max 1 C_x) + 1
  refine ⟨C_osc, by positivity, fun {c} hc => ?_⟩
  have hc0 : 0 < c := by linarith
  have hε0 : 0 ≤ c ^ (-2 : ℝ) := Real.rpow_nonneg hc0.le _
  have hε1 : c ^ (-2 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg hc0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (c ^ 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
      _ = 1 / 4 := by norm_num
  obtain ⟨W1', _, _, _, hW_spec⟩ := hW_vir hc
  obtain ⟨t1, _, ht_spec⟩ := hmt_x hε0 hε1
  let τ1 : ℝ → ℝ := fun x => 2 * Real.sinh (π * x) / ((Real.cosh (π * x) + Real.sqrt 2) * lowerY x)
  let θx' : ℝ → ℝ := fun x => Θ1 (slitTau (lowerY x)) * τ1 x + t1 x
  refine ⟨W1', fun ζ => θx' (xOfZeta c ζ) * (2 / (c * rhoU (xOfZeta c ζ))), fun {ζ} hζ => ?_⟩
  obtain ⟨hx_gt, _, _⟩ := xOfZeta_spec hc0 hζ
  set x := xOfZeta c ζ
  have hx0 : 0 < x := xiStar_pos.trans hx_gt
  have hy_mem : lowerY x ∈ Ioo (0 : ℝ) 1 := yOfX_mem hx_gt
  have hy_pos : 0 < lowerY x := hy_mem.1
  have h1y : 1 - lowerY x ^ 2 = slitA x := one_sub_lowerY_sq hx_gt
  -- Derivative of `slitTau (lowerY x)`
  have hd_artanh : HasDerivAt Real.artanh (1 / (1 - lowerY x ^ 2)) (lowerY x) := by
    have h1p : 0 < 1 + lowerY x := by linarith [hy_mem.1]
    have h1m : 0 < 1 - lowerY x := by linarith [hy_mem.2]
    have hq : HasDerivAt (fun y : ℝ => (1 + y) / (1 - y))
        ((1 * (1 - lowerY x) - (1 + lowerY x) * (-1)) / (1 - lowerY x) ^ 2) (lowerY x) :=
      ((hasDerivAt_const (lowerY x) (1 : ℝ)).add (hasDerivAt_id (lowerY x)) |>.congr_deriv (by simp)).div
        ((hasDerivAt_const (lowerY x) (1 : ℝ)).sub (hasDerivAt_id (lowerY x)) |>.congr_deriv (by simp)) h1m.ne'
    have hlog := (hq.log (div_pos h1p h1m).ne').const_mul (1 / 2 : ℝ)
    have hlog' : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * Real.log ((1 + y) / (1 - y)))
        (1 / (1 - lowerY x ^ 2)) (lowerY x) := by
      have h1y_ne : 1 - lowerY x ^ 2 ≠ 0 := by nlinarith only [h1p, h1m]
      refine hlog.congr_deriv ?_; field_simp [h1p.ne', h1m.ne', h1y_ne]; ring
    refine hlog'.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by linarith [hy_mem.1] : (-1 : ℝ) < lowerY x) hy_mem.2] with y hy
    exact Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩
  have hd_slitTau : HasDerivAt slitTau (4 / (π * slitA x)) (lowerY x) := by
    have h := hd_artanh.const_mul (4 / π)
    refine h.congr_deriv ?_; rw [h1y]; ring
  have hd_y := (hy_data hx_gt).2.1
  have hd_τx : HasDerivAt (fun t => slitTau (lowerY t)) (τ1 x) x := by
    have h := hd_slitTau.comp x hd_y
    refine h.congr_deriv ?_
    dsimp [τ1]
    have ha0 := (slitA_pos x).ne'
    have hdn : Real.cosh (π * x) + Real.sqrt 2 ≠ 0 := by have := Real.cosh_pos (π * x); positivity
    field_simp [Real.pi_pos.ne', ha0, hy_pos.ne', hdn]; ring
  have hd_θx : HasDerivAt (gwUnwrappedTheta prob (c ^ (-2 : ℝ))) (θx' x) x := by
    have h1 : HasDerivAt (fun t => thetaOutWAT prob (slitTau (lowerY t))) (Θ1 (slitTau (lowerY x)) * τ1 x) x :=
      show HasDerivAt (thetaOutWAT prob ∘ fun t => slitTau (lowerY t)) _ x from
        (hd_Θ1 (slitTau (lowerY x))).comp x hd_τx
    have h2 := (ht_spec hx_gt).1
    have heq : gwUnwrappedTheta prob (c ^ (-2 : ℝ)) = fun t =>
        thetaOutWAT prob (slitTau (lowerY t)) + (-2 * Real.arctan (c ^ (-2 : ℝ) * lowerY t / (slitA t + c ^ (-2 : ℝ)))) := by
      ext t; unfold gwUnwrappedTheta; ring
    rw [heq]; exact h1.add h2
  have hd_θζ : HasDerivAt (fun ζ => gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c ζ))
      (θx' x * (2 / (c * rhoU x))) ζ :=
    show HasDerivAt (gwUnwrappedTheta prob (c ^ (-2 : ℝ)) ∘ xOfZeta c) _ ζ from
      hd_θx.comp ζ (hasDerivAt_xOfZeta hc0 hζ)
  -- Bound `|θx' x| ≤ M_tot * (min (x - xiStar) 1)^{-1/2}`
  set m := min (x - xiStar) 1
  have hm_pos : 0 < m := lt_min (sub_pos.mpr hx_gt) one_pos
  have hτ_nn : 0 ≤ slitTau (lowerY x) := by
    unfold slitTau; exact mul_nonneg (by positivity) (Real.artanh_nonneg hy_mem.1.le)
  have hΘ1_bd : |Θ1 (slitTau (lowerY x))| ≤ C_th :=
    ((hΘ_bd _ hτ_nn).1).trans (div_le_self hCth_pos.le (by nlinarith))
  have hτ1_bd : |τ1 x| ≤ (2 / c_min) * m ^ (-(1 / 2 : ℝ)) := by
    have hsh_le : Real.sinh (π * x) ≤ Real.cosh (π * x) + Real.sqrt 2 := by
      have h1 : Real.sinh (π * x) < Real.cosh (π * x) := Real.sinh_lt_cosh (π * x)
      linarith [Real.sqrt_nonneg 2]
    have hsh_nn : 0 ≤ Real.sinh (π * x) := Real.sinh_nonneg_iff.mpr (mul_pos Real.pi_pos hx0).le
    have hdn_pos : 0 < Real.cosh (π * x) + Real.sqrt 2 := by have := Real.cosh_pos (π * x); positivity
    dsimp [τ1]; rw [abs_of_nonneg (by positivity)]
    have h1 : Real.sinh (π * x) / (Real.cosh (π * x) + Real.sqrt 2) ≤ 1 := (div_le_one hdn_pos).mpr hsh_le
    rw [Real.rpow_neg hm_pos.le, ← Real.sqrt_eq_rpow]
    calc 2 * Real.sinh (π * x) / ((Real.cosh (π * x) + Real.sqrt 2) * lowerY x)
        = (Real.sinh (π * x) / (Real.cosh (π * x) + Real.sqrt 2)) * (2 / lowerY x) := by
            field_simp [hdn_pos.ne', hy_pos.ne']
      _ ≤ 1 * (2 / (c_min * Real.sqrt m)) := by
          have hcm_pos : 0 < c_min * Real.sqrt m := mul_pos hcmin_pos (Real.sqrt_pos.mpr hm_pos)
          have hdiv : 2 / lowerY x ≤ 2 / (c_min * Real.sqrt m) :=
            div_le_div_of_nonneg_left zero_le_two hcm_pos (hy_lb hx_gt)
          exact mul_le_mul h1 hdiv (div_nonneg zero_le_two hy_pos.le) zero_le_one
      _ = (2 / c_min) * (Real.sqrt m)⁻¹ := by ring
  have hθx'_bd : |θx' x| ≤ M_tot * m ^ (-(1 / 2 : ℝ)) := by
    dsimp [θx', M_tot]
    have h1 : |Θ1 (slitTau (lowerY x)) * τ1 x| ≤ C_th * (2 / c_min) * m ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul]
      calc |Θ1 (slitTau (lowerY x))| * |τ1 x| ≤ C_th * ((2 / c_min) * m ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul hΘ1_bd hτ1_bd (abs_nonneg _) hCth_pos.le
        _ = C_th * (2 / c_min) * m ^ (-(1 / 2 : ℝ)) := by ring
    linarith [abs_add_le (Θ1 (slitTau (lowerY x)) * τ1 x) (t1 x), h1, (ht_spec hx_gt).2.2.1]
  -- Chain rule bound on `|θx' x * x'(ζ)|`
  obtain ⟨hx1_pos, hx1_le, _, hx1_far⟩ := hx_bounds hc0 hζ
  have hθζ_bd : |θx' x * (2 / (c * rhoU x))| ≤ M_tot * max 1 C_x * (ζ⁻¹ + c⁻¹) := by
    rw [abs_mul, abs_of_pos hx1_pos]
    rcases le_or_gt (x - xiStar) 1 with hsmall | hbig
    · have hm_eq : m = x - xiStar := min_eq_left hsmall
      have hr_pow : m ^ (-(1 / 2 : ℝ)) * (x - xiStar) ≤ 1 := by
        rw [hm_eq]
        calc (x - xiStar) ^ (-(1 / 2 : ℝ)) * (x - xiStar)
            = (x - xiStar) ^ (-(1 / 2 : ℝ)) * (x - xiStar) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (x - xiStar) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add (sub_pos.mpr hx_gt)]; norm_num
          _ ≤ 1 := Real.rpow_le_one (sub_pos.mpr hx_gt).le hsmall (by norm_num)
      calc |θx' x| * (2 / (c * rhoU x))
          ≤ (M_tot * m ^ (-(1 / 2 : ℝ))) * ((x - xiStar) / ζ) := by gcongr
        _ = M_tot * (m ^ (-(1 / 2 : ℝ)) * (x - xiStar)) * ζ⁻¹ := by ring
        _ ≤ M_tot * 1 * ζ⁻¹ := by gcongr
        _ ≤ M_tot * max 1 C_x * (ζ⁻¹ + c⁻¹) := by
            have h1 : (1 : ℝ) ≤ max 1 C_x := le_max_left _ _
            have h2 : ζ⁻¹ ≤ ζ⁻¹ + c⁻¹ := by linarith [inv_pos.mpr hc0]
            have hM : 0 ≤ M_tot := by dsimp [M_tot]; positivity
            have hζi : 0 ≤ ζ⁻¹ := inv_nonneg.mpr hζ.le
            calc M_tot * 1 * ζ⁻¹ ≤ M_tot * max 1 C_x * ζ⁻¹ := by gcongr
              _ ≤ M_tot * max 1 C_x * (ζ⁻¹ + c⁻¹) := by gcongr
    · have hm_eq : m = 1 := min_eq_right hbig.le
      have hx_far := (hx1_far (by linarith)).1
      rw [hm_eq, Real.one_rpow, mul_one] at hθx'_bd
      calc |θx' x| * (2 / (c * rhoU x))
          ≤ M_tot * (C_x / c) := by gcongr
        _ = M_tot * C_x * c⁻¹ := by ring
        _ ≤ M_tot * max 1 C_x * (ζ⁻¹ + c⁻¹) := by
            have h1 : C_x ≤ max 1 C_x := le_max_right _ _
            have h2 : c⁻¹ ≤ ζ⁻¹ + c⁻¹ := by linarith [inv_pos.mpr hζ]
            have hM : 0 ≤ M_tot := by dsimp [M_tot]; positivity
            have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
            calc M_tot * C_x * c⁻¹ ≤ M_tot * max 1 C_x * c⁻¹ := by gcongr
              _ ≤ M_tot * max 1 C_x * (ζ⁻¹ + c⁻¹) := by gcongr
  have hW_bd := (hW_spec hζ).2.2.2.2.1
  refine ⟨(hW_spec hζ).1, hd_θζ, hW_bd.trans ?_, hθζ_bd.trans ?_⟩
  · gcongr; dsimp [C_osc]; linarith [le_max_left C_W (M_tot * max 1 C_x)]
  · gcongr; dsimp [C_osc]; linarith [le_max_right C_W (M_tot * max 1 C_x)]

/-! ### 5. First-derivative local freezing and global Fubini estimate -/

lemma measurable_gwPhi0 (prob : FixedWeightProblem) {c : ℝ} (hc : 10000 ≤ c) :
    Measurable (gwPhi0 prob c) := by
  obtain ⟨_, _, hWθ⟩ := gwWeps_theta_deriv1_bounds prob
  obtain ⟨_, _, hspec⟩ := hWθ hc
  have hθ : ContinuousOn (fun z => gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c z)) (Ioi 0) :=
    fun z hz => (hspec hz).2.1.continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c z) / (2 * π) - 1 / 4) (Ioi 0) :=
    (hθ.div_const _).sub continuousOn_const
  have heq : gwPhi0 prob c =
      (Ioi (0 : ℝ)).piecewise (fun z => gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c z) / (2 * π) - 1 / 4) 0 := by
    ext z; unfold gwPhi0 Set.piecewise; simp [mem_Ioi]
  rw [heq]; exact hcont.measurable_piecewise continuousOn_const measurableSet_Ioi

/-- First-derivative local freezing error on `ζ ≥ gwZetaStar c + 8 log c + 1/2`:
`|(∫_{z ∈ Iζ} gaussW c (z - ζ) * gwBoasA ζ z) - gwBoasA ζ ζ| ≤ K_loc * gwPζ ζ * (c^{-1/2} * log c)`. -/
lemma gwBoasA_local_error (prob : FixedWeightProblem) (hw : 1 ≤ prob.w)
    {c R C_P C_osc : ℝ} (hc10000 : 10000 ≤ c) (hCP : 0 < C_P) (hCosc : 0 < C_osc)
    (hP_spec : ∃ P1 : ℝ → ℝ,
      (∀ {ζ : ℝ}, gwZetaMin c / 2 ≤ ζ →
        0 < gwPζ prob hw c R ζ ∧ HasDerivAt (gwPζ prob hw c R) (P1 ζ) ζ ∧
        |P1 ζ| ≤ C_P * gwPζ prob hw c R ζ / ζ) ∧
      (∀ {ζ₁ ζ₂ : ℝ}, gwZetaMin c / 2 ≤ ζ₁ → gwZetaMin c / 2 ≤ ζ₂ →
        |ζ₁ - ζ₂| ≤ 8 * Real.log c + 1 → gwPζ prob hw c R ζ₁ ≤ 2 * gwPζ prob hw c R ζ₂))
    (hT_spec : let W1 := fun z => lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c z))
      let θ := fun z => gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c z)
      ∃ W1' θ' : ℝ → ℝ, ∀ {z : ℝ}, 0 < z →
        HasDerivAt W1 (W1' z) z ∧ HasDerivAt θ (θ' z) z ∧
        |W1' z| ≤ C_osc * (z⁻¹ + c⁻¹) ∧ |θ' z| ≤ C_osc * (z⁻¹ + c⁻¹)) :
    let K_loc : ℝ := 16 * (15 * π * C_P + 8 * C_osc * (3 * π + 1)) + 18
    ∀ {ζ : ℝ}, gwZetaStar c + 8 * Real.log c + 1 / 2 ≤ ζ →
      |(∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - goodL0 c (gwPhi0 prob c) z < ζ ∧
            ζ ≤ z + goodL0 c (gwPhi0 prob c) z},
          gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) - gwBoasA prob hw c R ζ ζ| ≤
        K_loc * gwPζ prob hw c R ζ * (c ^ (-(1 / 2 : ℝ)) * Real.log c) := by
  intro K_loc ζ hζ
  have hc0 : 0 < c := by linarith
  have hc1 : 1 < c := by linarith
  have hlog_ge1 : 1 ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc0]; linarith [Real.exp_one_lt_d9]
  have hl_pos : 0 < Real.log c := by linarith
  set L : ℝ := 8 * Real.log c
  have hL_pos : 0 < L := by positivity
  set φ₀ := gwPhi0 prob c
  set L₀ := goodL0 c φ₀
  set Iζ : Set ℝ := {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z}
  obtain ⟨P1, hP_pt, hP_cmp⟩ := hP_spec
  obtain ⟨W1', θ', hT_pt⟩ := hT_spec
  let a : ℝ := ζ - L
  let b : ℝ := ζ + L
  have ha_ge : gwZetaMin c / 2 ≤ a := by
    unfold gwZetaStar at hζ; dsimp [a, L]; linarith [gwZetaMin_pos hc0]
  have hζ_min : gwZetaMin c / 2 ≤ ζ := ha_ge.trans (by dsimp [a]; linarith)
  have hPζ_pos : 0 < gwPζ prob hw c R ζ := (hP_pt hζ_min).1
  -- First-derivative Lipschitz bound on `z ↦ gwBoasA prob hw c R ζ z` on `[a, b]`
  let W1 := fun z => lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c z))
  let θ := fun z => gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c z)
  let A_z : ℝ → ℝ := fun z => gwBoasA prob hw c R ζ z
  let A_z' : ℝ → ℝ := fun z =>
    P1 z * (1 - 2 * W1 z * Real.sin (2 * π * ζ - θ z)) +
    gwPζ prob hw c R z * (-2 * (W1' z * Real.sin (2 * π * ζ - θ z) + W1 z * (Real.cos (2 * π * ζ - θ z) * (-θ' z))))
  have hAz_hd : ∀ t ∈ Icc a b, HasDerivAt A_z (A_z' t) t := fun t ht => by
    have ht_ge : gwZetaMin c / 2 ≤ t := ha_ge.trans ht.1
    have ht_pos : 0 < t := lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) ht_ge
    obtain ⟨hdW, hdθ, _, _⟩ := hT_pt ht_pos
    have hsin : HasDerivAt (fun u => Real.sin (2 * π * ζ - θ u)) (Real.cos (2 * π * ζ - θ t) * (-θ' t)) t := by
      have h1 : HasDerivAt (Real.sin ∘ fun u => 2 * π * ζ - θ u) (Real.cos (2 * π * ζ - θ t) * (-θ' t)) t :=
        (Real.hasDerivAt_sin (2 * π * ζ - θ t)).comp t
          ((hasDerivAt_const t (2 * π * ζ)).sub hdθ |>.congr_deriv (by ring))
      exact h1
    have hfac : HasDerivAt (fun u => 1 - 2 * W1 u * Real.sin (2 * π * ζ - θ u))
        (-2 * (W1' t * Real.sin (2 * π * ζ - θ t) + W1 t * (Real.cos (2 * π * ζ - θ t) * (-θ' t)))) t := by
      have h1 := ((hdW.const_mul 2).mul hsin)
      exact ((hasDerivAt_const t (1 : ℝ)).sub h1).congr_deriv (by ring)
    exact (hP_pt ht_ge).2.1.mul hfac
  let M1 : ℝ := 2 * (15 * π * C_P + 8 * C_osc * (3 * π + 1)) * gwPζ prob hw c R ζ * c ^ (-(1 / 2 : ℝ))
  have hAz'_bd : ∀ t ∈ Icc a b, |A_z' t| ≤ M1 := fun t ht => by
    have ht_ge : gwZetaMin c / 2 ≤ t := ha_ge.trans ht.1
    have ht_pos : 0 < t := lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) ht_ge
    have hPt_pos := (hP_pt ht_ge).1
    have hP1_bd := (hP_pt ht_ge).2.2
    obtain ⟨_, _, hW1_bd, hθ1_bd⟩ := hT_pt ht_pos
    have hW_mem := lowerWeps_mem_Icc (Real.rpow_nonneg hc0.le (-2)) (xOfZeta_spec hc0 ht_pos).1
    have hW_abs : |W1 t| ≤ 1 := abs_le.mpr ⟨by linarith [hW_mem.1], hW_mem.2⟩
    have ht_inv : t⁻¹ ≤ (3 * π) * c ^ (-(1 / 2 : ℝ)) := by
      have ha_eq : gwZetaMin c / 2 = (1 / (3 * π)) * c ^ (1 / 2 : ℝ) := by unfold gwZetaMin; ring
      calc t⁻¹ ≤ (gwZetaMin c / 2)⁻¹ := inv_anti₀ (half_pos (gwZetaMin_pos hc0)) ht_ge
        _ = (3 * π) * c ^ (-(1 / 2 : ℝ)) := by rw [ha_eq, mul_inv, one_div, inv_inv, Real.rpow_neg hc0.le]
    have hc_inv : c⁻¹ ≤ c ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one c]; exact Real.rpow_le_rpow_of_exponent_le hc1.le (by norm_num)
    have hfac_bd : |1 - 2 * W1 t * Real.sin (2 * π * ζ - θ t)| ≤ 3 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_mul, abs_mul, abs_two, abs_of_nonneg hW_mem.1]
      have hmul : W1 t * |Real.sin (2 * π * ζ - θ t)| ≤ 1 :=
        (mul_le_mul hW_mem.2 (Real.abs_sin_le_one (2 * π * ζ - θ t)) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      linarith
    have hterm1 : |P1 t * (1 - 2 * W1 t * Real.sin (2 * π * ζ - θ t))| ≤
        9 * π * C_P * gwPζ prob hw c R t * c ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul]
      calc |P1 t| * |1 - 2 * W1 t * Real.sin (2 * π * ζ - θ t)|
          ≤ (C_P * gwPζ prob hw c R t * t⁻¹) * 3 := mul_le_mul (by rwa [div_eq_mul_inv] at hP1_bd) hfac_bd (abs_nonneg _) (by positivity)
        _ ≤ (C_P * gwPζ prob hw c R t * ((3 * π) * c ^ (-(1 / 2 : ℝ)))) * 3 := by gcongr
        _ = 9 * π * C_P * gwPζ prob hw c R t * c ^ (-(1 / 2 : ℝ)) := by ring
    have hterm2 : |gwPζ prob hw c R t * (-2 * (W1' t * Real.sin (2 * π * ζ - θ t) +
          W1 t * (Real.cos (2 * π * ζ - θ t) * (-θ' t))))| ≤
        4 * C_osc * (3 * π + 1) * gwPζ prob hw c R t * c ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_pos hPt_pos, abs_mul, abs_neg, abs_two]
      have h1 : |W1' t * Real.sin (2 * π * ζ - θ t)| ≤ C_osc * (3 * π + 1) * c ^ (-(1 / 2 : ℝ)) := by
        rw [abs_mul]
        calc |W1' t| * |Real.sin _| ≤ (C_osc * (t⁻¹ + c⁻¹)) * 1 := mul_le_mul hW1_bd (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          _ ≤ C_osc * ((3 * π + 1) * c ^ (-(1 / 2 : ℝ))) * 1 := by gcongr; linarith
          _ = C_osc * (3 * π + 1) * c ^ (-(1 / 2 : ℝ)) := by ring
      have h2 : |W1 t * (Real.cos (2 * π * ζ - θ t) * (-θ' t))| ≤ C_osc * (3 * π + 1) * c ^ (-(1 / 2 : ℝ)) := by
        rw [abs_mul, abs_mul, abs_neg]
        calc |W1 t| * (|Real.cos _| * |θ' t|) ≤ 1 * (1 * (C_osc * (t⁻¹ + c⁻¹))) :=
              mul_le_mul hW_abs (mul_le_mul (Real.abs_cos_le_one _) hθ1_bd (abs_nonneg _) zero_le_one) (by positivity) zero_le_one
          _ ≤ C_osc * ((3 * π + 1) * c ^ (-(1 / 2 : ℝ))) := by linarith [mul_le_mul_of_nonneg_left (show t⁻¹ + c⁻¹ ≤ (3 * π + 1) * c ^ (-(1 / 2 : ℝ)) by linarith) hCosc.le]
          _ = C_osc * (3 * π + 1) * c ^ (-(1 / 2 : ℝ)) := by ring
      have hsum : |W1' t * Real.sin (2 * π * ζ - θ t) + W1 t * (Real.cos (2 * π * ζ - θ t) * (-θ' t))| ≤
          2 * C_osc * (3 * π + 1) * c ^ (-(1 / 2 : ℝ)) := by linarith [abs_add_le (W1' t * Real.sin (2 * π * ζ - θ t)) (W1 t * (Real.cos (2 * π * ζ - θ t) * (-θ' t)))]
      calc gwPζ prob hw c R t * (2 * |W1' t * Real.sin (2 * π * ζ - θ t) + W1 t * (Real.cos (2 * π * ζ - θ t) * (-θ' t))|)
          ≤ gwPζ prob hw c R t * (2 * (2 * C_osc * (3 * π + 1) * c ^ (-(1 / 2 : ℝ)))) := by gcongr
        _ = 4 * C_osc * (3 * π + 1) * gwPζ prob hw c R t * c ^ (-(1 / 2 : ℝ)) := by ring
    have hdist : |t - ζ| ≤ 8 * Real.log c + 1 := by
      dsimp [a, b, L] at ht; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hcmp : gwPζ prob hw c R t ≤ 2 * gwPζ prob hw c R ζ := hP_cmp ht_ge hζ_min hdist
    have hsum := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hpi : 0 < π := Real.pi_pos
    have h1 : (9 * π * C_P + 4 * C_osc * (3 * π + 1)) * gwPζ prob hw c R t * c ^ (-(1 / 2 : ℝ)) ≤ M1 := by
      dsimp [M1]
      have hle : 9 * π * C_P + 4 * C_osc * (3 * π + 1) ≤ 15 * π * C_P + 8 * C_osc * (3 * π + 1) := by nlinarith
      calc (9 * π * C_P + 4 * C_osc * (3 * π + 1)) * gwPζ prob hw c R t * c ^ (-(1 / 2 : ℝ))
          ≤ (15 * π * C_P + 8 * C_osc * (3 * π + 1)) * (2 * gwPζ prob hw c R ζ) * c ^ (-(1 / 2 : ℝ)) := by gcongr
        _ = 2 * (15 * π * C_P + 8 * C_osc * (3 * π + 1)) * gwPζ prob hw c R ζ * c ^ (-(1 / 2 : ℝ)) := by ring
    linarith
  have hAz_lip : ∀ z ∈ Icc a b, |A_z z - A_z ζ| ≤ M1 * L := fun z hz => by
    have hζ_ab : ζ ∈ Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hcont : ContinuousOn A_z (Icc a b) := fun t ht => (hAz_hd t ht).continuousAt.continuousWithinAt
    have hdiff_le : |z - ζ| ≤ L := by dsimp [a, b] at hz; rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
    rcases lt_trichotomy z ζ with hlt | rfl | hlt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope A_z A_z' hlt
        (hcont.mono fun t ht => ⟨hz.1.trans ht.1, ht.2.trans hζ_ab.2⟩)
        (fun t ht => hAz_hd t ⟨hz.1.trans ht.1.le, ht.2.le.trans hζ_ab.2⟩)
      rw [abs_sub_comm, show A_z ζ - A_z z = A_z' ξ * (ζ - z) by rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'],
        abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul (hAz'_bd ξ ⟨hz.1.trans hξ.1.le, hξ.2.le.trans hζ_ab.2⟩)
        (by rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hdiff_le) (sub_pos.mpr hlt).le (by dsimp [M1]; positivity)
    · simp; dsimp [M1]; positivity
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope A_z A_z' hlt
        (hcont.mono fun t ht => ⟨hζ_ab.1.trans ht.1, ht.2.trans hz.2⟩)
        (fun t ht => hAz_hd t ⟨hζ_ab.1.trans ht.1.le, ht.2.le.trans hz.2⟩)
      rw [show A_z z - A_z ζ = A_z' ξ * (z - ζ) by rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'],
        abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul (hAz'_bd ξ ⟨hζ_ab.1.trans hξ.1.le, hξ.2.le.trans hz.2⟩)
        (by rwa [abs_of_pos (sub_pos.mpr hlt)] at hdiff_le) (sub_pos.mpr hlt).le (by dsimp [M1]; positivity)
  -- Split `Iζ = Ioo a b ∪ (Iζ \ Ioo a b)`
  have hsub_core : Ioo a b ⊆ Iζ := fun z hz => by
    have hL0 := goodL0_bounds_and_poles c φ₀ z
    refine ⟨?_, ?_, ?_⟩
    · dsimp [a, L] at hz ⊢; linarith [hζ, hz.1]
    · dsimp [b, L₀, L] at hz ⊢; linarith [hz.2, hL0.1]
    · dsimp [a, L₀, L] at hz ⊢; linarith [hz.1, hL0.1]
  have hIζ_meas : MeasurableSet Iζ := by
    have hL0m : Measurable L₀ := measurable_goodL0 c (measurable_gwPhi0 prob hc10000)
    exact measurableSet_Ici.inter ((measurableSet_lt (measurable_id.sub hL0m) measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add hL0m)))
  have hIζ_sub : Iζ ⊆ Ici (gwZetaMin c / 2) := fun z hz => by
    have hz1 : gwZetaStar c ≤ z := hz.1
    unfold gwZetaStar at hz1
    exact (half_le_self (gwZetaMin_pos hc0).le).trans (by linarith [hz1, hl_pos])
  have hIζ_bd : ∀ z ∈ Iζ, |A_z z| ≤ 6 * gwPζ prob hw c R ζ := fun z hz => by
    have hz_ge := hIζ_sub hz
    have hz_pos : 0 < z := lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) hz_ge
    have hL0 := goodL0_bounds_and_poles c φ₀ z
    have hdist : |z - ζ| ≤ 8 * Real.log c + 1 := by
      rw [abs_le]; constructor <;> (dsimp [Iζ, L₀] at hz; linarith [hz.2.1, hz.2.2, hL0.2.1])
    have hA := abs_gwBoasA_le prob hw (ζ := ζ) hc0 hz_pos (hP_pt hz_ge).1.le
    have hcmp := hP_cmp hz_ge hζ_min hdist
    linarith
  have hg_shift_int : Integrable (fun z => gaussW c (z - ζ)) := (integrable_gaussW hc1).comp_sub_right ζ
  have hAz_cont : ContinuousOn A_z (Ici (gwZetaMin c / 2)) := by
    have hP_c : ContinuousOn (gwPζ prob hw c R) (Ici (gwZetaMin c / 2)) :=
      fun z hz => (hP_pt hz).2.1.continuousAt.continuousWithinAt
    have hW_c : ContinuousOn W1 (Ici (gwZetaMin c / 2)) :=
      fun z hz => (hT_pt (lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) hz)).1.continuousAt.continuousWithinAt
    have hθ_c : ContinuousOn θ (Ici (gwZetaMin c / 2)) :=
      fun z hz => (hT_pt (lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) hz)).2.1.continuousAt.continuousWithinAt
    exact hP_c.mul (continuousOn_const.sub ((hW_c.const_mul 2).mul
      (Real.continuous_sin.comp_continuousOn (continuousOn_const.sub hθ_c))))
  have hIζ_int : IntegrableOn (fun z => gaussW c (z - ζ) * A_z z) Iζ := by
    refine ((hg_shift_int.const_mul (6 * gwPζ prob hw c R ζ)).integrableOn).mono'
      ((((by unfold gaussW; fun_prop : Continuous fun z => gaussW c (z - ζ)).continuousOn.mul hAz_cont).mono hIζ_sub).aestronglyMeasurable hIζ_meas) ?_
    filter_upwards [ae_restrict_mem hIζ_meas] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussW_nonneg _ _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hIζ_bd z hz) (gaussW_nonneg _ _)
  have hsplit_int : ∫ z in Iζ, gaussW c (z - ζ) * A_z z =
      (∫ z in Ioo a b, gaussW c (z - ζ) * A_z z) + ∫ z in Iζ \ Ioo a b, gaussW c (z - ζ) * A_z z := by
    nth_rewrite 1 [(union_sdiff_cancel hsub_core).symm]
    exact setIntegral_union disjoint_sdiff_self_right (hIζ_meas.diff measurableSet_Ioo)
      (hIζ_int.mono_set hsub_core) (hIζ_int.mono_set sdiff_subset)
  -- Core integral error: `|∫_{a}^{b} gaussW (z - ζ) * A_z z - A_z ζ| ≤ M1 * L + 6 * P(ζ) * c^{-8}`
  have h1_sub : |(∫ z in Ioo a b, gaussW c (z - ζ)) - 1| ≤ 2 * c ^ (-8 : ℝ) := by
    have hfull : ∫ z : ℝ, gaussW c (z - ζ) = 1 := by
      rw [integral_sub_right_eq_self (gaussW c) ζ, integral_gaussW hc1]
    have hcompl : (∫ z in Ioo a b, gaussW c (z - ζ)) - 1 =
        -(∫ z in (Ioo a b)ᶜ, gaussW c (z - ζ)) := by
      have hadd := integral_add_compl (measurableSet_Ioo (a := a) (b := b)) hg_shift_int
      linarith
    rw [hcompl, abs_neg, abs_of_nonneg (integral_nonneg fun _ => gaussW_nonneg _ _)]
    have hsub_c : (Ioo a b)ᶜ ⊆ {z : ℝ | L ≤ |z - ζ|} := fun z hz => by
      simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hz
      rw [mem_ofPred_eq, le_abs]; rcases hz with h | h <;> [right; left] <;> (dsimp [a, b] at h; linarith)
    have hle := setIntegral_mono_set hg_shift_int.integrableOn (Eventually.of_forall fun _ => gaussW_nonneg _ _)
      (Eventually.of_forall hsub_c)
    have heq_t : ∫ z in {z : ℝ | L ≤ |z - ζ|}, gaussW c (z - ζ) = ∫ q in {q : ℝ | L < |q|}, gaussW c q := by
      have hae : ({z : ℝ | L < |z - ζ|} : Set ℝ) =ᵐ[volume] {z : ℝ | L ≤ |z - ζ|} := by
        have hnull : volume ({ζ - L, ζ + L} : Set ℝ) = 0 :=
          Set.Finite.measure_zero ((Set.finite_singleton _).insert _) volume
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
        exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h fun heq => by
          rcases (abs_eq hL_pos.le).mp heq.symm with h1 | h2
          · exact hz.2 (by linarith)
          · exact hz.1 (by linarith)⟩
      rw [setIntegral_congr_set hae.symm]
      let φ : ℝ → ℝ := fun q => if L < |q| then gaussW c q else 0
      have hm1 : MeasurableSet {z : ℝ | L < |z - ζ|} :=
        measurableSet_lt measurable_const (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
      have hm2 : MeasurableSet {q : ℝ | L < |q|} := measurableSet_lt measurable_const continuous_abs.measurable
      rw [← MeasureTheory.integral_indicator hm1, ← MeasureTheory.integral_indicator hm2]
      exact integral_sub_right_eq_self φ ζ
    exact hle.trans (by rw [heq_t]; exact gaussW_tail_le hc1)
  have hcore_err : |(∫ z in Ioo a b, gaussW c (z - ζ) * A_z z) - A_z ζ| ≤
      M1 * L + 6 * gwPζ prob hw c R ζ * c ^ (-8 : ℝ) := by
    have h_int_const : IntegrableOn (fun z => gaussW c (z - ζ) * A_z ζ) (Ioo a b) :=
      (hg_shift_int.mul_const _).integrableOn
    have hsplit_c : (∫ z in Ioo a b, gaussW c (z - ζ) * A_z z) - A_z ζ =
        (∫ z in Ioo a b, gaussW c (z - ζ) * (A_z z - A_z ζ)) +
          ((∫ z in Ioo a b, gaussW c (z - ζ)) - 1) * A_z ζ := by
      have hsub := integral_sub (hIζ_int.mono_set hsub_core) h_int_const
      rw [MeasureTheory.integral_mul_const] at hsub
      have hcon : ∫ z in Ioo a b, (gaussW c (z - ζ) * A_z z - gaussW c (z - ζ) * A_z ζ) =
          ∫ z in Ioo a b, gaussW c (z - ζ) * (A_z z - A_z ζ) :=
        setIntegral_congr_fun measurableSet_Ioo fun z _ => by ring
      linarith
    have hrem1 : |∫ z in Ioo a b, gaussW c (z - ζ) * (A_z z - A_z ζ)| ≤ M1 * L := by
      have h1 := MeasureTheory.norm_integral_le_integral_norm
        (f := fun z => gaussW c (z - ζ) * (A_z z - A_z ζ)) (μ := volume.restrict (Ioo a b))
      have h2 : ∫ z in Ioo a b, ‖gaussW c (z - ζ) * (A_z z - A_z ζ)‖ ≤
          ∫ z in Ioo a b, gaussW c (z - ζ) * (M1 * L) := by
        refine setIntegral_mono_on (((hIζ_int.mono_set hsub_core).sub h_int_const).congr_fun
          (fun z _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioo).norm (hg_shift_int.mul_const _).integrableOn measurableSet_Ioo
          fun z hz => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussW_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hAz_lip z ⟨hz.1.le, hz.2.le⟩) (gaussW_nonneg _ _)
      have h3 : ∫ z in Ioo a b, gaussW c (z - ζ) * (M1 * L) ≤ M1 * L := by
        rw [MeasureTheory.integral_mul_const]
        have hle1 : ∫ z in Ioo a b, gaussW c (z - ζ) ≤ 1 := by
          calc ∫ z in Ioo a b, gaussW c (z - ζ) ≤ ∫ z : ℝ, gaussW c (z - ζ) :=
                setIntegral_le_integral hg_shift_int (Eventually.of_forall fun _ => gaussW_nonneg _ _)
            _ = 1 := by rw [integral_sub_right_eq_self (gaussW c) ζ, integral_gaussW hc1]
        have hML_nn : 0 ≤ M1 * L := by dsimp [M1]; positivity
        nlinarith
      exact (Real.norm_eq_abs _).symm.trans_le (h1.trans (h2.trans h3))
    have hrem2 : |((∫ z in Ioo a b, gaussW c (z - ζ)) - 1) * A_z ζ| ≤ 6 * gwPζ prob hw c R ζ * c ^ (-8 : ℝ) := by
      rw [abs_mul]
      have hAζ : |A_z ζ| ≤ 3 * gwPζ prob hw c R ζ :=
        abs_gwBoasA_le prob hw hc0 (lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) hζ_min) hPζ_pos.le
      calc |(∫ z in Ioo a b, gaussW c (z - ζ)) - 1| * |A_z ζ|
          ≤ (2 * c ^ (-8 : ℝ)) * (3 * gwPζ prob hw c R ζ) := mul_le_mul h1_sub hAζ (abs_nonneg _) (by positivity)
        _ = 6 * gwPζ prob hw c R ζ * c ^ (-8 : ℝ) := by ring
    rw [hsplit_c]; exact (abs_add_le _ _).trans (add_le_add hrem1 hrem2)
  -- Tail error on `Iζ \ Ioo a b`: `≤ 12 * P(ζ) * c^{-8}`
  have htail_err : |∫ z in Iζ \ Ioo a b, gaussW c (z - ζ) * A_z z| ≤ 12 * gwPζ prob hw c R ζ * c ^ (-8 : ℝ) := by
    have h1 := MeasureTheory.norm_integral_le_integral_norm
      (f := fun z => gaussW c (z - ζ) * A_z z) (μ := volume.restrict (Iζ \ Ioo a b))
    have h2 : ∫ z in Iζ \ Ioo a b, ‖gaussW c (z - ζ) * A_z z‖ ≤
        ∫ z in Iζ \ Ioo a b, 6 * gwPζ prob hw c R ζ * gaussW c (z - ζ) := by
      refine setIntegral_mono_on (hIζ_int.mono_set sdiff_subset).norm (hg_shift_int.const_mul _).integrableOn
        (hIζ_meas.diff measurableSet_Ioo) fun z hz => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussW_nonneg _ _), mul_comm (gaussW c (z - ζ))]
      exact mul_le_mul_of_nonneg_right (hIζ_bd z hz.1) (gaussW_nonneg _ _)
    have hsub_t : Iζ \ Ioo a b ⊆ {z : ℝ | L ≤ |z - ζ|} := fun z hz => by
      have hz2 : ¬ (a < z ∧ z < b) := hz.2
      rw [not_and_or, not_lt, not_lt] at hz2; rw [mem_ofPred_eq, le_abs]
      rcases hz2 with h | h <;> [right; left] <;> (dsimp [a, b] at h; linarith)
    have h3 : ∫ z in Iζ \ Ioo a b, 6 * gwPζ prob hw c R ζ * gaussW c (z - ζ) ≤
        6 * gwPζ prob hw c R ζ * (2 * c ^ (-8 : ℝ)) := by
      have hle := setIntegral_mono_set (hg_shift_int.const_mul (6 * gwPζ prob hw c R ζ)).integrableOn
        (Eventually.of_forall fun _ => mul_nonneg (by positivity) (gaussW_nonneg _ _)) (Eventually.of_forall hsub_t)
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hle
      have heq_t : ∫ z in {z : ℝ | L ≤ |z - ζ|}, gaussW c (z - ζ) = ∫ q in {q : ℝ | L < |q|}, gaussW c q := by
        have hae : ({z : ℝ | L < |z - ζ|} : Set ℝ) =ᵐ[volume] {z : ℝ | L ≤ |z - ζ|} := by
          have hnull : volume ({ζ - L, ζ + L} : Set ℝ) = 0 :=
            Set.Finite.measure_zero ((Set.finite_singleton _).insert _) volume
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz
          simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
          exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h fun heq => by
            rcases (abs_eq hL_pos.le).mp heq.symm with h1 | h2
            · exact hz.2 (by linarith)
            · exact hz.1 (by linarith)⟩
        rw [setIntegral_congr_set hae.symm]
        let φ : ℝ → ℝ := fun q => if L < |q| then gaussW c q else 0
        have hm1 : MeasurableSet {z : ℝ | L < |z - ζ|} :=
          measurableSet_lt measurable_const (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
        have hm2 : MeasurableSet {q : ℝ | L < |q|} := measurableSet_lt measurable_const continuous_abs.measurable
        rw [← MeasureTheory.integral_indicator hm1, ← MeasureTheory.integral_indicator hm2]
        exact integral_sub_right_eq_self φ ζ
      rw [MeasureTheory.integral_const_mul]
      have htail_le : ∫ z in {z : ℝ | L ≤ |z - ζ|}, gaussW c (z - ζ) ≤ 2 * c ^ (-8 : ℝ) := by
        rw [heq_t]; exact gaussW_tail_le hc1
      exact hle.trans (mul_le_mul_of_nonneg_left htail_le (by positivity))
    exact ((Real.norm_eq_abs _).symm.trans_le (h1.trans (h2.trans h3))).trans_eq (by ring)
  have hc8_le : c ^ (-8 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) * Real.log c := by
    have h1 : c ^ (-8 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc1.le (by norm_num)
    have h2 : 0 ≤ c ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hc0.le _
    nlinarith
  show |(∫ z in Iζ, gaussW c (z - ζ) * A_z z) - A_z ζ| ≤ _
  rw [hsplit_int, show (∫ z in Ioo a b, gaussW c (z - ζ) * A_z z) + (∫ z in Iζ \ Ioo a b, gaussW c (z - ζ) * A_z z) - A_z ζ =
      ((∫ z in Ioo a b, gaussW c (z - ζ) * A_z z) - A_z ζ) + ∫ z in Iζ \ Ioo a b, gaussW c (z - ζ) * A_z z by ring]
  have htot := (abs_add_le _ _).trans (add_le_add hcore_err htail_err)
  have hML_eq : M1 * L = 16 * (15 * π * C_P + 8 * C_osc * (3 * π + 1)) * gwPζ prob hw c R ζ *
      (c ^ (-(1 / 2 : ℝ)) * Real.log c) := by dsimp [M1, L]; ring
  have h18_le : 18 * gwPζ prob hw c R ζ * c ^ (-8 : ℝ) ≤
      18 * gwPζ prob hw c R ζ * (c ^ (-(1 / 2 : ℝ)) * Real.log c) := by gcongr
  dsimp [K_loc]; linarith

/-- **Global centre-averaged freezing for general `(w, Q)` (`ctl:freeze`, first-derivative version)**:
compares `∫_{gwZetaMin c}^∞ gwBoasA ζ ζ * h ζ` against `∫_{gwZetaStar c}^∞ gwBoasFrozenInt h z`
with `O(c^{-1/2} log c)` global error plus an early-layer term on `[gwZetaMin c, 2 gwZetaMin c]`. -/
theorem gwBoas_freezing_estimate (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    ∃ c_F C_F : ℝ, max 10000 (24 * prob.totalShift) ≤ c_F ∧ 0 < C_F ∧
      ∀ {c R : ℝ}, c_F ≤ c → MesoscopicRadiusRange c R →
        ∀ {h : ℝ → ℝ}, AEStronglyMeasurable h (volume.restrict (Ici (gwZetaMin c))) →
          (∀ {ζ : ℝ}, gwZetaMin c ≤ ζ → 0 ≤ h ζ) →
          IntegrableOn (fun ζ => gwPζ prob hw c R ζ * h ζ) (Ici (gwZetaMin c)) →
          IntegrableOn (gwBoasFrozenInt prob hw c R h) (Ici (gwZetaStar c)) ∧
          |(∫ z in Ici (gwZetaStar c), gwBoasFrozenInt prob hw c R h z) -
              ∫ ζ in Ici (gwZetaMin c), gwBoasA prob hw c R ζ ζ * h ζ| ≤
            C_F * (c ^ (-(1 / 2 : ℝ)) * Real.log c) * (∫ ζ in Ici (gwZetaMin c), gwPζ prob hw c R ζ * h ζ) +
              9 * ∫ ζ in Icc (gwZetaMin c) (2 * gwZetaMin c), gwPζ prob hw c R ζ * h ζ := by
  obtain ⟨c_P, C_P, hcP, hCP, hP_all⟩ := gwPζ_properties prob hw
  obtain ⟨C_osc, hCosc, hT_all⟩ := gwWeps_theta_deriv1_bounds prob
  let K_loc : ℝ := 16 * (15 * π * C_P + 8 * C_osc * (3 * π + 1)) + 18
  have hKloc_pos : 0 < K_loc := by have := Real.pi_pos; positivity
  have hev_sm : ∀ᶠ c : ℝ in atTop, 16 * Real.log c + 2 ≤ gwZetaMin c := by
    have ht : Tendsto (fun c : ℝ => (16 * Real.log c + 2) / gwZetaMin c) atTop (𝓝 0) := by
      have h1 : ∀ᶠ c : ℝ in atTop,
          0 ≤ (16 * Real.log c + 2) / gwZetaMin c ∧
          (16 * Real.log c + 2) / gwZetaMin c ≤ (99 * π) * c ^ (-(1 / 4 : ℝ)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
        have hc0 : 0 < c := by linarith
        have hlog : Real.log c ≤ 4 * c ^ (1 / 4 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hc0 (1 / 4 : ℝ))
          rw [Real.log_rpow hc0] at h; linarith
        have h14 : 1 ≤ c ^ (1 / 4 : ℝ) := Real.one_le_rpow hc1 (by norm_num)
        refine ⟨by have := Real.log_nonneg hc1; have := gwZetaMin_pos hc0; positivity, ?_⟩
        have hpow : c ^ (1 / 4 : ℝ) * c ^ (-(1 / 2 : ℝ)) = c ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hc0]; congr 1; norm_num
        calc (16 * Real.log c + 2) / gwZetaMin c
            ≤ (66 * c ^ (1 / 4 : ℝ)) / ((2 / (3 * π)) * c ^ (1 / 2 : ℝ)) := by
              unfold gwZetaMin; gcongr; linarith
          _ = (99 * π) * (c ^ (1 / 4 : ℝ) * c ^ (-(1 / 2 : ℝ))) := by
              rw [Real.rpow_neg hc0.le]; field_simp [Real.pi_ne_zero]; ring
          _ = (99 * π) * c ^ (-(1 / 4 : ℝ)) := by rw [hpow]
      have h0 : Tendsto (fun c : ℝ => (99 * π) * c ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (99 * π)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.mono h1 fun _ h => h.1) (Eventually.mono h1 fun _ h => h.2)
    filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (Iic_mem_nhds zero_lt_one)] with c hc0 hdiv
    exact (div_le_one (gwZetaMin_pos hc0)).mp hdiv
  obtain ⟨c_ev, hc_ev⟩ := eventually_atTop.mp hev_sm
  refine ⟨max c_P c_ev, K_loc, hcP.trans (le_max_left _ _), hKloc_pos,
    fun {c R} hc hR {h} hh_meas hh_nn hh_int => ?_⟩
  have hcP' : c_P ≤ c := (le_max_left _ _).trans hc
  have hc_ev' : c_ev ≤ c := (le_max_right _ _).trans hc
  have hc10000 : 10000 ≤ c := (le_max_left _ _).trans (hcP.trans hcP')
  have hc0 : 0 < c := by linarith
  have hc1 : 1 < c := by linarith
  have hsmall := hc_ev c hc_ev'
  obtain ⟨P1, hP_pt, hP_cmp⟩ := hP_all hcP' hR
  obtain ⟨W1', θ', hT_pt⟩ := hT_all hc10000
  have hP_cont : ContinuousOn (gwPζ prob hw c R) (Ici (gwZetaMin c / 2)) :=
    fun z hz => (hP_pt hz).2.1.continuousAt.continuousWithinAt
  have hloc : ∀ {ζ : ℝ}, gwZetaStar c + 8 * Real.log c + 1 / 2 ≤ ζ →
      |(∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - goodL0 c (gwPhi0 prob c) z < ζ ∧
            ζ ≤ z + goodL0 c (gwPhi0 prob c) z},
          gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) - gwBoasA prob hw c R ζ ζ| ≤
        K_loc * gwPζ prob hw c R ζ * (c ^ (-(1 / 2 : ℝ)) * Real.log c) := fun {ζ} hζ =>
    gwBoasA_local_error prob hw hc10000 hCP hCosc ⟨P1, hP_pt, hP_cmp⟩ ⟨W1', θ', hT_pt⟩ hζ
  let μ : Measure ℝ := volume.restrict (Ici (gwZetaMin c))
  let ν : Measure ℝ := volume.restrict (Ici (gwZetaStar c))
  let φ₀ := gwPhi0 prob c
  let L₀ := goodL0 c φ₀
  let F : ℝ × ℝ → ℝ := fun p =>
    if p.2 - L₀ p.2 < p.1 ∧ p.1 ≤ p.2 + L₀ p.2 then gaussW c (p.2 - p.1) * gwBoasA prob hw c R p.1 p.2 * h p.1 else 0
  let M : ℝ × ℝ → ℝ := fun p => 6 * gaussW c (p.2 - p.1) * (gwPζ prob hw c R p.1 * h p.1)
  have hL0m : Measurable L₀ := measurable_goodL0 c (measurable_gwPhi0 prob hc10000)
  have hS_win : MeasurableSet {p : ℝ × ℝ | p.2 - L₀ p.2 < p.1 ∧ p.1 ≤ p.2 + L₀ p.2} :=
    (measurableSet_lt (measurable_snd.sub (hL0m.comp measurable_snd)) measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_snd.add (hL0m.comp measurable_snd)))
  have hM_int : Integrable M (μ.prod ν) := by
    have hM_meas : AEStronglyMeasurable M (μ.prod ν) := by
      have hg : Measurable fun p : ℝ × ℝ => 6 * gaussW c (p.2 - p.1) :=
        (by unfold gaussW; fun_prop : Continuous fun p : ℝ × ℝ => 6 * gaussW c (p.2 - p.1)).measurable
      exact (hg.aestronglyMeasurable.mul hh_int.aestronglyMeasurable.comp_fst).congr
        (Eventually.of_forall fun p => by dsimp [M])
    refine (integrable_prod_iff hM_meas).mpr ⟨?_, ?_⟩
    · refine ae_restrict_of_forall_mem measurableSet_Ici fun ζ _ => ?_
      exact (((integrable_gaussW hc1).comp_sub_right ζ).integrableOn.const_mul
        (6 * (gwPζ prob hw c R ζ * h ζ))).congr (Eventually.of_forall fun z => by dsimp [M]; ring)
    · refine (hh_int.integrable.const_mul 6).mono' hM_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with ζ hζ
      have hPnn : 0 ≤ gwPζ prob hw c R ζ := (hP_pt ((half_le_self (gwZetaMin_pos hc0).le).trans hζ)).1.le
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have heq_n : (fun z => ‖M (ζ, z)‖) = fun z => 6 * (gwPζ prob hw c R ζ * h ζ) * gaussW c (z - ζ) := by
        ext z; dsimp [M]
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (gaussW_nonneg _ _)) (mul_nonneg hPnn (hh_nn hζ)))]; ring
      rw [heq_n, MeasureTheory.integral_const_mul]
      have hle1 : (∫ z, gaussW c (z - ζ) ∂ν) ≤ 1 :=
        (setIntegral_le_integral ((integrable_gaussW hc1).comp_sub_right ζ)
          (Eventually.of_forall fun _ => gaussW_nonneg _ _)).trans_eq
          (by rw [integral_sub_right_eq_self (gaussW c) ζ, integral_gaussW hc1])
      exact (mul_le_mul_of_nonneg_left hle1 (by positivity [hh_nn hζ])).trans_eq (mul_one _)
  have hA_cut : Measurable fun p : ℝ × ℝ => if gwZetaStar c ≤ p.2 then gwBoasA prob hw c R p.1 p.2 else 0 := by
    have hsub : Ici (gwZetaStar c) ⊆ Ici (gwZetaMin c / 2) := fun z hz => by
      have hz1 : gwZetaStar c ≤ z := hz; unfold gwZetaStar at hz1
      exact (half_le_self (gwZetaMin_pos hc0).le).trans (by linarith [hz1, Real.log_pos hc1])
    have hpos : Ici (gwZetaStar c) ⊆ Ioi 0 := fun z hz => lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) (hsub hz)
    let Pc := (Ici (gwZetaStar c)).piecewise (gwPζ prob hw c R) 0
    let Wc := (Ici (gwZetaStar c)).piecewise (fun z => lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c z))) 0
    let θc := (Ici (gwZetaStar c)).piecewise (fun z => gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c z)) 0
    have hPc : Measurable Pc := (hP_cont.mono hsub).measurable_piecewise continuousOn_const measurableSet_Ici
    have hWc : Measurable Wc := ContinuousOn.measurable_piecewise
      (fun z hz => (hT_pt (hpos hz)).1.continuousAt.continuousWithinAt) continuousOn_const measurableSet_Ici
    have hθc : Measurable θc := ContinuousOn.measurable_piecewise
      (fun z hz => (hT_pt (hpos hz)).2.1.continuousAt.continuousWithinAt) continuousOn_const measurableSet_Ici
    have hfull : Measurable fun p : ℝ × ℝ =>
        if gwZetaStar c ≤ p.2 then Pc p.2 * (1 - 2 * Wc p.2 * Real.sin (2 * π * p.1 - θc p.2)) else 0 :=
      Measurable.ite (measurableSet_Ici.preimage measurable_snd)
        ((hPc.comp measurable_snd).mul (measurable_const.sub ((measurable_const.mul (hWc.comp measurable_snd)).mul
          (Real.continuous_sin.measurable.comp ((measurable_const.mul measurable_fst).sub (hθc.comp measurable_snd))))))
        measurable_const
    have heq_f : (fun p : ℝ × ℝ => if gwZetaStar c ≤ p.2 then Pc p.2 * (1 - 2 * Wc p.2 * Real.sin (2 * π * p.1 - θc p.2)) else 0) =
        fun p : ℝ × ℝ => if gwZetaStar c ≤ p.2 then gwBoasA prob hw c R p.1 p.2 else 0 := by
      ext p; by_cases hz : gwZetaStar c ≤ p.2
      · simp only [hz, ↓reduceIte, Pc, Wc, θc, Set.piecewise_eq_of_mem _ _ _ (mem_Ici.mpr hz), gwBoasA]
      · simp only [hz, ↓reduceIte]
    exact heq_f ▸ hfull
  have hF_int : Integrable F (μ.prod ν) := by
    have hF_meas : AEStronglyMeasurable F (μ.prod ν) := by
      have hg : Measurable fun p : ℝ × ℝ => gaussW c (p.2 - p.1) :=
        (by unfold gaussW; fun_prop : Continuous fun p : ℝ × ℝ => gaussW c (p.2 - p.1)).measurable
      have hleft : Measurable fun p : ℝ × ℝ =>
          if p.2 - L₀ p.2 < p.1 ∧ p.1 ≤ p.2 + L₀ p.2 then
            gaussW c (p.2 - p.1) * (if gwZetaStar c ≤ p.2 then gwBoasA prob hw c R p.1 p.2 else 0)
          else 0 :=
        Measurable.ite hS_win (hg.mul hA_cut) measurable_const
      refine (hleft.aestronglyMeasurable.mul hh_meas.comp_fst).congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ici)] with p hp2
      have hbz : gwZetaStar c ≤ p.2 := hp2
      dsimp [F]; by_cases hwin : p.2 - L₀ p.2 < p.1 ∧ p.1 ≤ p.2 + L₀ p.2 <;> simp [hwin, hbz]
    refine hM_int.mono' hF_meas ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ici)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ici))] with p ⟨hp1, hp2⟩
    have h1_min : gwZetaMin c / 2 ≤ p.1 := (half_le_self (gwZetaMin_pos hc0).le).trans hp1
    have h2_min : gwZetaMin c / 2 ≤ p.2 := by
      have hbz : gwZetaStar c ≤ p.2 := hp2; unfold gwZetaStar at hbz
      exact (half_le_self (gwZetaMin_pos hc0).le).trans (by linarith [hbz, Real.log_pos hc1])
    dsimp [F, M]
    split_ifs with hwin
    · have hL0 := goodL0_bounds_and_poles c φ₀ p.2
      have hdist : |p.2 - p.1| ≤ 8 * Real.log c + 1 := by
        rw [abs_le]; constructor <;> (dsimp [L₀] at hwin; linarith [hwin.1, hwin.2, hL0.2.1])
      have hA_bd : |gwBoasA prob hw c R p.1 p.2| ≤ 6 * gwPζ prob hw c R p.1 := by
        have h1 := abs_gwBoasA_le prob hw (ζ := p.1) hc0 (lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) h2_min) (hP_pt h2_min).1.le
        have h2 := hP_cmp h2_min h1_min hdist
        linarith
      rw [abs_mul, abs_mul, abs_of_nonneg (gaussW_nonneg _ _), abs_of_nonneg (hh_nn hp1)]
      calc gaussW c (p.2 - p.1) * |gwBoasA prob hw c R p.1 p.2| * h p.1
          ≤ gaussW c (p.2 - p.1) * (6 * gwPζ prob hw c R p.1) * h p.1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_bd (gaussW_nonneg _ _)) (hh_nn hp1)
        _ = 6 * gaussW c (p.2 - p.1) * (gwPζ prob hw c R p.1 * h p.1) := by ring
    · rw [abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (gaussW_nonneg _ _)) (mul_nonneg (hP_pt h1_min).1.le (hh_nn hp1))
  have hfrozen_eq : ∀ z ∈ Ici (gwZetaStar c), (∫ ζ, F (ζ, z) ∂μ) = gwBoasFrozenInt prob hw c R h z := fun z hz => by
    have hz1 : gwZetaStar c ≤ z := hz
    have hL0 := goodL0_bounds_and_poles c φ₀ z
    have hlo : gwZetaMin c ≤ z - L₀ z := by unfold gwZetaStar at hz1; dsimp [L₀]; linarith [hz1, hL0.2.1]
    have hle : z - L₀ z ≤ z + L₀ z := by dsimp [L₀]; linarith [hL0.1, Real.log_pos hc1]
    have heq_fun : (fun ζ => F (ζ, z)) =
        (Ioc (z - L₀ z) (z + L₀ z)).indicator (fun ζ => gaussW c (z - ζ) * gwBoasA prob hw c R ζ z * h ζ) := by
      ext ζ; dsimp [F, Set.indicator, L₀]; simp [mem_Ioc]
    dsimp [μ]
    rw [heq_fun, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (fun ζ hζ => hlo.trans (mem_Ioc.mp hζ).1.le),
      ← intervalIntegral.integral_of_le hle]; rfl
  have hFrozen_int : IntegrableOn (gwBoasFrozenInt prob hw c R h) (Ici (gwZetaStar c)) :=
    hF_int.integral_prod_right.congr (by filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz; exact hfrozen_eq z hz)
  have hrhs_in : ∀ ζ ∈ Ici (gwZetaMin c),
      (∫ z, F (ζ, z) ∂ν) = (∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
        gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) * h ζ := fun ζ _ => by
    have hm_win : MeasurableSet {z : ℝ | z - L₀ z < ζ ∧ ζ ≤ z + L₀ z} :=
      (measurableSet_lt (measurable_id.sub hL0m) measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add hL0m))
    have heq_f : (fun z => F (ζ, z)) = fun z => ({z : ℝ | z - L₀ z < ζ ∧ ζ ≤ z + L₀ z}.indicator
        (fun z => gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) z) * h ζ := by
      ext z; dsimp [F, Set.indicator]; split_ifs <;> simp [*]
    rw [heq_f, MeasureTheory.integral_mul_const]; congr 1; dsimp [ν]; rw [setIntegral_indicator hm_win]; congr 1
  have hswap_eq : (∫ z in Ici (gwZetaStar c), gwBoasFrozenInt prob hw c R h z) =
      ∫ ζ in Ici (gwZetaMin c), (∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
        gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) * h ζ := by
    have hlhs : (∫ z in Ici (gwZetaStar c), gwBoasFrozenInt prob hw c R h z) = ∫ z, (∫ ζ, F (ζ, z) ∂μ) ∂ν :=
      setIntegral_congr_ae measurableSet_Ici (Eventually.of_forall fun z hz => (hfrozen_eq z hz).symm)
    rw [hlhs, ← integral_integral_swap hF_int]
    exact setIntegral_congr_ae measurableSet_Ici (Eventually.of_forall fun ζ hζ => hrhs_in ζ hζ)
  have hAζ_int : IntegrableOn (fun ζ => gwBoasA prob hw c R ζ ζ * h ζ) (Ici (gwZetaMin c)) := by
    have hW_c : ContinuousOn (fun ζ => lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c ζ))) (Ici (gwZetaMin c)) :=
      fun ζ hζ => (hT_pt ((gwZetaMin_pos hc0).trans_le hζ)).1.continuousAt.continuousWithinAt
    have hθ_c : ContinuousOn (fun ζ => gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c ζ)) (Ici (gwZetaMin c)) :=
      fun ζ hζ => (hT_pt ((gwZetaMin_pos hc0).trans_le hζ)).2.1.continuousAt.continuousWithinAt
    have hA_c : ContinuousOn (fun ζ => gwBoasA prob hw c R ζ ζ) (Ici (gwZetaMin c)) :=
      (hP_cont.mono fun ζ hζ => (half_le_self (gwZetaMin_pos hc0).le).trans hζ).mul
        (continuousOn_const.sub ((hW_c.const_mul 2).mul
          (Real.continuous_sin.comp_continuousOn ((continuousOn_const.mul continuousOn_id).sub hθ_c))))
    refine (hh_int.const_mul 3).mono' ((hA_c.aestronglyMeasurable measurableSet_Ici).mul hh_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with ζ hζ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn hζ)]
    have hA := abs_gwBoasA_le prob hw (ζ := ζ) hc0 ((gwZetaMin_pos hc0).trans_le hζ)
      (hP_pt ((half_le_self (gwZetaMin_pos hc0).le).trans hζ)).1.le
    calc |gwBoasA prob hw c R ζ ζ| * h ζ ≤ (3 * gwPζ prob hw c R ζ) * h ζ := mul_le_mul_of_nonneg_right hA (hh_nn hζ)
      _ = 3 * (gwPζ prob hw c R ζ * h ζ) := by ring
  have hswap_int : IntegrableOn (fun ζ => (∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
      gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) * h ζ) (Ici (gwZetaMin c)) :=
    hF_int.integral_prod_left.congr (by filter_upwards [ae_restrict_mem measurableSet_Ici] with ζ hζ; exact hrhs_in ζ hζ)
  let ζ₁ : ℝ := gwZetaStar c + 8 * Real.log c + 1 / 2
  have hζ₁_ge : gwZetaMin c ≤ ζ₁ := by dsimp [ζ₁]; unfold gwZetaStar; linarith [Real.log_pos hc1]
  have hζ₁_le : ζ₁ ≤ 2 * gwZetaMin c := by dsimp [ζ₁]; unfold gwZetaStar; linarith
  refine ⟨hFrozen_int, ?_⟩
  rw [hswap_eq, ← integral_sub hswap_int hAζ_int]
  have hnorm_int : IntegrableOn (fun ζ => ‖(∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
        gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) * h ζ - gwBoasA prob hw c R ζ ζ * h ζ‖) (Ici (gwZetaMin c)) :=
    (hswap_int.sub hAζ_int).norm
  have hsplit_norm :
      ∫ ζ in Ici (gwZetaMin c), ‖(∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
        gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) * h ζ - gwBoasA prob hw c R ζ ζ * h ζ‖ =
      (∫ ζ in Ico (gwZetaMin c) ζ₁, ‖(∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
        gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) * h ζ - gwBoasA prob hw c R ζ ζ * h ζ‖) +
      ∫ ζ in Ici ζ₁, ‖(∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
        gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) * h ζ - gwBoasA prob hw c R ζ ζ * h ζ‖ := by
    nth_rewrite 1 [(Ico_union_Ici_eq_Ici hζ₁_ge).symm]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2 h1.2) measurableSet_Ici
      (hnorm_int.mono_set Ico_subset_Ici_self) (hnorm_int.mono_set (Ici_subset_Ici.mpr hζ₁_ge))
  have htail_bd :
      ∫ ζ in Ici ζ₁, ‖(∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
        gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) * h ζ - gwBoasA prob hw c R ζ ζ * h ζ‖ ≤
      K_loc * (c ^ (-(1 / 2 : ℝ)) * Real.log c) * ∫ ζ in Ici (gwZetaMin c), gwPζ prob hw c R ζ * h ζ := by
    have h1 : ∫ ζ in Ici ζ₁, ‖(∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
          gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) * h ζ - gwBoasA prob hw c R ζ ζ * h ζ‖ ≤
        ∫ ζ in Ici ζ₁, K_loc * (c ^ (-(1 / 2 : ℝ)) * Real.log c) * (gwPζ prob hw c R ζ * h ζ) := by
      refine setIntegral_mono_on (hnorm_int.mono_set (Ici_subset_Ici.mpr hζ₁_ge))
        ((hh_int.mono_set (Ici_subset_Ici.mpr hζ₁_ge)).const_mul _) measurableSet_Ici fun ζ hζ => ?_
      have hh_nonneg := hh_nn (hζ₁_ge.trans hζ)
      rw [Real.norm_eq_abs, show (∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
            gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) * h ζ - gwBoasA prob hw c R ζ ζ * h ζ =
          ((∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
            gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) - gwBoasA prob hw c R ζ ζ) * h ζ by ring,
        abs_mul, abs_of_nonneg hh_nonneg]
      calc _ ≤ (K_loc * gwPζ prob hw c R ζ * (c ^ (-(1 / 2 : ℝ)) * Real.log c)) * h ζ :=
            mul_le_mul_of_nonneg_right (hloc hζ) hh_nonneg
        _ = K_loc * (c ^ (-(1 / 2 : ℝ)) * Real.log c) * (gwPζ prob hw c R ζ * h ζ) := by ring
    have h2 : ∫ ζ in Ici ζ₁, K_loc * (c ^ (-(1 / 2 : ℝ)) * Real.log c) * (gwPζ prob hw c R ζ * h ζ) ≤
        ∫ ζ in Ici (gwZetaMin c), K_loc * (c ^ (-(1 / 2 : ℝ)) * Real.log c) * (gwPζ prob hw c R ζ * h ζ) := by
      refine setIntegral_mono_set (hh_int.const_mul _) ?_ (Eventually.of_forall (Ici_subset_Ici.mpr hζ₁_ge))
      filter_upwards [ae_restrict_mem measurableSet_Ici] with ζ hζ
      exact mul_nonneg (by have := Real.log_pos hc1; positivity)
        (mul_nonneg (hP_pt ((half_le_self (gwZetaMin_pos hc0).le).trans hζ)).1.le (hh_nn hζ))
    exact (h1.trans h2).trans_eq (integral_const_mul _ _)
  have hearly_bd :
      ∫ ζ in Ico (gwZetaMin c) ζ₁, ‖(∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
        gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) * h ζ - gwBoasA prob hw c R ζ ζ * h ζ‖ ≤
      9 * ∫ ζ in Icc (gwZetaMin c) (2 * gwZetaMin c), gwPζ prob hw c R ζ * h ζ := by
    have h1 : ∫ ζ in Ico (gwZetaMin c) ζ₁, ‖(∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
          gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) * h ζ - gwBoasA prob hw c R ζ ζ * h ζ‖ ≤
        ∫ ζ in Ico (gwZetaMin c) ζ₁, 9 * (gwPζ prob hw c R ζ * h ζ) := by
      refine setIntegral_mono_on (hnorm_int.mono_set Ico_subset_Ici_self)
        ((hh_int.mono_set Ico_subset_Ici_self).const_mul 9) measurableSet_Ico fun ζ hζ => ?_
      have hζ_min : gwZetaMin c ≤ ζ := hζ.1
      have hPnn := (hP_pt ((half_le_self (gwZetaMin_pos hc0).le).trans hζ_min)).1.le
      have hA_pt := abs_gwBoasA_le prob hw (ζ := ζ) hc0 ((gwZetaMin_pos hc0).trans_le hζ_min) hPnn
      have hI_pt : |∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
          gaussW c (z - ζ) * gwBoasA prob hw c R ζ z| ≤ 6 * gwPζ prob hw c R ζ := by
        set Sζ : Set ℝ := {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z}
        have hSζ_m : MeasurableSet Sζ := measurableSet_Ici.inter
          ((measurableSet_lt (measurable_id.sub hL0m) measurable_const).inter
            (measurableSet_le measurable_const (measurable_id.add hL0m)))
        have hg_s : Integrable (fun z => gaussW c (z - ζ)) := (integrable_gaussW hc1).comp_sub_right ζ
        have hSζ_sub : Sζ ⊆ Ici (gwZetaMin c / 2) := fun z hz => by
          have hbz : gwZetaStar c ≤ z := hz.1; unfold gwZetaStar at hbz
          exact (half_le_self (gwZetaMin_pos hc0).le).trans (by linarith [hbz, Real.log_pos hc1])
        have hSζ_c : ContinuousOn (fun z => gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) Sζ := by
          have hW_c : ContinuousOn (fun z => lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c z))) (Ici (gwZetaMin c / 2)) :=
            fun z hz => (hT_pt (lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) hz)).1.continuousAt.continuousWithinAt
          have hθ_c : ContinuousOn (fun z => gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c z)) (Ici (gwZetaMin c / 2)) :=
            fun z hz => (hT_pt (lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) hz)).2.1.continuousAt.continuousWithinAt
          have hA_c : ContinuousOn (fun z => gwBoasA prob hw c R ζ z) (Ici (gwZetaMin c / 2)) :=
            hP_cont.mul (continuousOn_const.sub ((hW_c.const_mul 2).mul
              (Real.continuous_sin.comp_continuousOn (continuousOn_const.sub hθ_c))))
          exact ((by unfold gaussW; fun_prop : Continuous fun z => gaussW c (z - ζ)).continuousOn.mul hA_c).mono hSζ_sub
        have hpt_S : ∀ z ∈ Sζ, ‖gaussW c (z - ζ) * gwBoasA prob hw c R ζ z‖ ≤
            6 * gwPζ prob hw c R ζ * gaussW c (z - ζ) := fun z hz => by
          have hz_min := hSζ_sub hz
          have hL0 := goodL0_bounds_and_poles c φ₀ z
          have hdist : |z - ζ| ≤ 8 * Real.log c + 1 := by
            rw [abs_le]; constructor <;> (dsimp [Sζ, L₀] at hz; linarith [hz.2.1, hz.2.2, hL0.2.1])
          have hA := abs_gwBoasA_le prob hw (ζ := ζ) hc0 (lt_of_lt_of_le (half_pos (gwZetaMin_pos hc0)) hz_min) (hP_pt hz_min).1.le
          have hcmp := hP_cmp hz_min ((half_le_self (gwZetaMin_pos hc0).le).trans hζ_min) hdist
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussW_nonneg _ _), mul_comm (gaussW c (z - ζ))]
          exact mul_le_mul_of_nonneg_right (by linarith) (gaussW_nonneg _ _)
        have hSζ_int : IntegrableOn (fun z => gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) Sζ :=
          (hg_s.const_mul (6 * gwPζ prob hw c R ζ)).integrableOn.mono'
            (hSζ_c.aestronglyMeasurable hSζ_m) (ae_restrict_of_forall_mem hSζ_m hpt_S)
        have hm := (MeasureTheory.norm_integral_le_integral_norm _).trans (setIntegral_mono_on hSζ_int.norm
          (hg_s.const_mul (6 * gwPζ prob hw c R ζ)).integrableOn hSζ_m hpt_S)
        have hfull : ∫ z in Sζ, 6 * gwPζ prob hw c R ζ * gaussW c (z - ζ) ≤ 6 * gwPζ prob hw c R ζ := by
          rw [MeasureTheory.integral_const_mul]
          have hle1 : ∫ z in Sζ, gaussW c (z - ζ) ≤ 1 :=
            (setIntegral_le_integral hg_s (Eventually.of_forall fun _ => gaussW_nonneg _ _)).trans_eq
              (by rw [integral_sub_right_eq_self (gaussW c) ζ, integral_gaussW hc1])
          exact (mul_le_mul_of_nonneg_left hle1 (by positivity)).trans_eq (mul_one _)
        exact (Real.norm_eq_abs _).symm.trans_le (hm.trans hfull)
      rw [Real.norm_eq_abs, show (∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
            gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) * h ζ - gwBoasA prob hw c R ζ ζ * h ζ =
          ((∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
            gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) - gwBoasA prob hw c R ζ ζ) * h ζ by ring,
        abs_mul, abs_of_nonneg (hh_nn hζ_min)]
      have hsub_pt : |(∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
            gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) - gwBoasA prob hw c R ζ ζ| ≤ 9 * gwPζ prob hw c R ζ :=
        (abs_sub _ _).trans (by linarith)
      calc _ ≤ (9 * gwPζ prob hw c R ζ) * h ζ := mul_le_mul_of_nonneg_right hsub_pt (hh_nn hζ_min)
        _ = 9 * (gwPζ prob hw c R ζ * h ζ) := by ring
    have h2 : ∫ ζ in Ico (gwZetaMin c) ζ₁, 9 * (gwPζ prob hw c R ζ * h ζ) ≤
        ∫ ζ in Icc (gwZetaMin c) (2 * gwZetaMin c), 9 * (gwPζ prob hw c R ζ * h ζ) := by
      refine setIntegral_mono_set ((hh_int.mono_set Icc_subset_Ici_self).const_mul 9) ?_
        (Eventually.of_forall fun ζ hζ => ⟨hζ.1, hζ.2.le.trans hζ₁_le⟩)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ζ hζ
      exact mul_nonneg (by norm_num) (mul_nonneg (hP_pt ((half_le_self (gwZetaMin_pos hc0).le).trans hζ.1)).1.le (hh_nn hζ.1))
    exact (h1.trans h2).trans_eq (integral_const_mul _ _)
  calc |∫ ζ in Ici (gwZetaMin c), (∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
          gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) * h ζ - gwBoasA prob hw c R ζ ζ * h ζ|
      ≤ ∫ ζ in Ici (gwZetaMin c), ‖(∫ z in {z : ℝ | gwZetaStar c ≤ z ∧ z - L₀ z < ζ ∧ ζ ≤ z + L₀ z},
          gaussW c (z - ζ) * gwBoasA prob hw c R ζ z) * h ζ - gwBoasA prob hw c R ζ ζ * h ζ‖ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ = _ := hsplit_norm
    _ ≤ 9 * (∫ ζ in Icc (gwZetaMin c) (2 * gwZetaMin c), gwPζ prob hw c R ζ * h ζ) +
          K_loc * (c ^ (-(1 / 2 : ℝ)) * Real.log c) * (∫ ζ in Ici (gwZetaMin c), gwPζ prob hw c R ζ * h ζ) :=
        add_le_add hearly_bd htail_bd
    _ = K_loc * (c ^ (-(1 / 2 : ℝ)) * Real.log c) * (∫ ζ in Ici (gwZetaMin c), gwPζ prob hw c R ζ * h ζ) +
          9 * ∫ ζ in Icc (gwZetaMin c) (2 * gwZetaMin c), gwPζ prob hw c R ζ * h ζ := by ring

/-! ### 6. `t ↔ ζ` density bridge from `mesoscopicBand` to `gwBoasA * Re(gwBoasH)` -/

/-- Exact threshold match `virasoroDeltaChart c (-c^{1/3}) = boasT c (gwZetaMin c)`. -/
lemma gwBoasThreshold_eq_boasT (c : ℝ) (hc0 : 0 < c)
    (hc13 : c ^ (1 / 3 : ℝ) ≤ 5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ)) :
    virasoroDeltaChart c (-(c ^ (1 / 3 : ℝ))) = boasT c (gwZetaMin c) := by
  have hv_eq : vOfZeta (gwZetaMin c) = c ^ (1 / 3 : ℝ) := by
    unfold vOfZeta gwZetaMin
    rw [show 3 * π * (2 / (3 * π) * c ^ (1 / 2 : ℝ)) / 2 = c ^ (1 / 2 : ℝ) by field_simp [Real.pi_pos.ne'],
      ← Real.rpow_mul hc0.le]; norm_num
  have hζ_pos := gwZetaMin_pos hc0
  obtain ⟨hx_gt, hcum_eq, _⟩ := xOfZeta_spec hc0 hζ_pos
  obtain ⟨htau, _, hx'_gt⟩ := lowerLangerPhase_band hc0 (u := -(c ^ (1 / 3 : ℝ)))
    (by linarith) (by linarith [Real.rpow_pos_of_pos hc0 (1 / 3 : ℝ)])
  set x' := √(3 * virasoroDeltaChart c (-(c ^ (1 / 3 : ℝ))) / c)
  have htau_eq : tauPhase x' = tauPhase (xOfZeta c (gwZetaMin c)) := by
    rw [htau, neg_neg, ← hv_eq]; unfold vOfZeta tauPhase
    have hβ_eq : betaTip = (3 * π * kTip / 2) ^ (2 / 3 : ℝ) := by unfold betaTip KTip; congr 1; ring
    have hmul : betaTip * c ^ (2 / 3 : ℝ) = (3 * π * kTip / 2 * c) ^ (2 / 3 : ℝ) := by
      rw [hβ_eq]; exact (@Real.mul_rpow (3 * π * kTip / 2) c (2 / 3 : ℝ) (by positivity [kTip_pos]) hc0.le).symm
    rw [hmul, ← Real.div_rpow (by positivity) (by positivity [kTip_pos])]
    congr 1
    calc (3 * π * gwZetaMin c / 2) / (3 * π * kTip / 2 * c)
        = (gwZetaMin c / c) / kTip := by field_simp [kTip_pos.ne', hc0.ne', Real.pi_pos.ne']
      _ = cumulN (xOfZeta c (gwZetaMin c)) / kTip := by congr 1; rw [div_eq_iff hc0.ne']; linarith
  have hx'_eq : x' = xOfZeta c (gwZetaMin c) := tauPhase_strictMonoOn.injOn hx'_gt.le hx_gt.le htau_eq
  have hΔ_nn : 0 ≤ 3 * virasoroDeltaChart c (-(c ^ (1 / 3 : ℝ))) / c := by
    by_contra h
    have h0 : x' = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)
    linarith [h0, hx'_gt, xiStar_pos]
  have hsq : 3 * virasoroDeltaChart c (-(c ^ (1 / 3 : ℝ))) / c = xOfZeta c (gwZetaMin c) ^ 2 := by
    rw [← hx'_eq]; exact (Real.sq_sqrt hΔ_nn).symm
  unfold boasT; field_simp [hc0.ne'] at hsq ⊢; linarith

/-- **Bridge from `mesoscopicBand` to the `ζ`-integral**:
1. `gwPζ * Re(gwBoasH)` is integrable on `Ici (gwZetaMin c)` with total mass `≤ 2`;
2. Early-layer mass `∫_{Icc (gwZetaMin c) (2 * gwZetaMin c)} gwPζ * Re(gwBoasH) ≤ K_E * c^{-2}`;
3. `|(∫ ζ in Ici (gwZetaMin c), gwBoasA ζ ζ * Re(gwBoasH ζ)) - mesoscopicBand| ≤ K_B * c^{-1}`. -/
theorem gwBoas_zeta_to_band (prob : FixedWeightProblem) (hw : 1 ≤ prob.w) :
    let Gout := GoutWA prob.w (nullAmp prob)
    let phi := gwPhi prob.w hw (jetAmplitude_nullAmp prob)
    let uhat := gwUhat prob.w hw (jetAmplitude_nullAmp prob)
    ∃ c_B K_B : ℝ, max 10000 (24 * prob.totalShift) ≤ c_B ∧ 0 < K_B ∧
      ∀ {c T R : ℝ} {g : ℝ → ℝ}, c_B ≤ c →
        prob.IsWeaklyFeasible (c / 12) T g →
        T ≤ virasoroDeltaChart c (airyZero 1 - quantC1DeltaStar) →
        MesoscopicRadiusRange c R →
        let h : ℝ → ℝ := fun ζ => (gwBoasH prob c g (ζ : ℂ)).re
        IntegrableOn (fun ζ => gwPζ prob hw c R ζ * h ζ) (Ici (gwZetaMin c)) ∧
        (∫ ζ in Ici (gwZetaMin c), gwPζ prob hw c R ζ * h ζ) ≤ 2 ∧
        (∫ ζ in Icc (gwZetaMin c) (2 * gwZetaMin c), gwPζ prob hw c R ζ * h ζ) ≤ K_B * c ^ (-2 : ℝ) ∧
        |(∫ ζ in Ici (gwZetaMin c), gwBoasA prob hw c R ζ ζ * h ζ) -
            mesoscopicBand prob Gout phi uhat c R g| ≤ K_B * c ^ (-1 : ℝ) := by
  intro Gout phi uhat
  obtain ⟨CV, hCV, hV_lead⟩ := generalWeight_cardyV_leading prob xiStar_pos
  obtain ⟨c_T, hcT, hT⟩ := gwTaperWζ_properties prob hw
  obtain ⟨c_hr, hchr, hhr⟩ := gwBoasH_ofReal_nonneg prob
  obtain ⟨c_dh, _, hdiff_H⟩ := differentiableOn_gwBoasH prob
  have hev_c13 : ∀ᶠ c : ℝ in atTop, c ^ (1 / 3 : ℝ) ≤ 5 * virasoroC1 ^ 2 * c ^ (2 / 3 : ℝ) := by
    have h13 : Tendsto (fun c : ℝ => c ^ (1 / 3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      h13.eventually_ge_atTop (1 / (5 * virasoroC1 ^ 2))] with c hc0 hge
    have hrp : c ^ (2 / 3 : ℝ) = c ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hc0]; norm_num
    rw [hrp]
    have h1 : 1 ≤ 5 * virasoroC1 ^ 2 * c ^ (1 / 3 : ℝ) := by
      have := (div_le_iff₀ (by have := virasoroC1_pos; positivity)).mp hge; linarith
    nlinarith [Real.rpow_nonneg hc0.le (1 / 3 : ℝ)]
  obtain ⟨c_13, hc_13⟩ := eventually_atTop.mp hev_c13
  let c_B : ℝ := max (max c_T c_hr) (max (max c_dh c_13) (2 * CV + 1))
  let K_B : ℝ := max (4 * (400 : ℝ) ^ 12) (6 * CV) + 1
  refine ⟨c_B, K_B, (hcT.trans (le_max_left _ _)).trans (le_max_left _ _), by positivity,
    fun {c T R g} hc hwf hT_hi hR => ?_⟩
  intro h
  have hcT' : c_T ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hchr' : c_hr ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcdh' : c_dh ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hc))
  have hc13' : c_13 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hc))
  have hc2CV : 2 * CV + 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc10S : max 10000 (24 * prob.totalShift) ≤ c := hcT.trans hcT'
  have hc10 : 10000 ≤ c := (le_max_left _ _).trans hc10S
  have hcS : 24 * prob.totalShift ≤ c := (le_max_right _ _).trans hc10S
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hcm : max 1 (24 * prob.totalShift) ≤ c := max_le hc1 hcS
  -- Positive Cardy norm
  have hM_pos : 0 < prob.cardyNorm (c / 12) g := by
    have hα : prob.totalShift ≤ c / 12 := by linarith [prob.totalShift_nonneg, hcS]
    have hnn := prob.cardyNorm_nonneg hα g
    rcases hnn.eq_or_lt with h0 | hpos
    · exfalso; obtain ⟨t, ht0, hgt⟩ := hwf.2.1
      rcases ht0.eq_or_lt with rfl | ht_pos
      · have hlim := (hwf.1.cont 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        have hlim0 : Tendsto g (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun s hs => (testClass_eq_zero_of_cardyNorm_zero prob hc1 hcS hwf.1 h0.symm s hs).symm)
        exact hgt (tendsto_nhds_unique hlim hlim0)
      · exact hgt (testClass_eq_zero_of_cardyNorm_zero prob hc1 hcS hwf.1 h0.symm t ht_pos)
    · exact hpos
  obtain ⟨_, hW_bds, hW_early, _⟩ := hT hcT' hR
  -- Exact identity `gwP0 prob c ζ * h ζ = boasT' c ζ * (g (boasT c ζ) * cardyLeading prob c (xOfZeta c ζ) / M)`
  have hP0h_eq : ∀ {ζ : ℝ}, 0 < ζ →
      gwP0 prob c ζ * h ζ =
        boasT' c ζ * (g (boasT c ζ) * cardyLeading prob c (xOfZeta c ζ) / prob.cardyNorm (c / 12) g) := fun {ζ} hζ => by
    obtain ⟨hx_gt, _, hb_eq⟩ := xOfZeta_spec hc0 hζ
    set x := xOfZeta c ζ
    have hx0 : 0 < x := xiStar_pos.trans hx_gt
    have hh_eq : h ζ = (prob.cardyNorm (c / 12) g)⁻¹ * g (boasT c ζ) * Real.exp ((2 * π / 3) * c * x) := by
      dsimp [h]; unfold gwBoasH boasT
      rw [hb_eq, hankelContinuationW_ofReal prob.hw hc0 hwf.1.cont hwf.1.int_lift hwf.1.fourier_odd x]
      have hexp_eq : Complex.exp (((2 * π / 3 : ℝ) : ℂ) * (c : ℂ) * (x : ℂ)) =
          ((Real.exp ((2 * π / 3) * c * x) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexp_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hh_eq]
    unfold gwP0 boasT' cardyLeading besselAs
    have hsqrt_eq : Real.sqrt (2 * π * (c * (2 * π * x / 3))) = (2 * π / Real.sqrt 3) * Real.sqrt c * Real.sqrt x := by
      have harg : 2 * π * (c * (2 * π * x / 3)) = (2 * π / Real.sqrt 3) ^ 2 * c * x := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    rw [hsqrt_eq]
    have hρ_ne : rhoU x ≠ 0 := (rhoU_pos hx_gt).ne'
    have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hexp_eq : Real.exp ((2 * π / 3) * c * x) = Real.exp (c * (2 * π * x / 3)) := by congr 1; ring
    rw [hexp_eq]
    have hcoeff : (2 * Real.sqrt x / (Real.sqrt 3 * π * Real.sqrt c * rhoU x)) =
        (4 / 3 * x / rhoU x) * (1 / ((2 * π / Real.sqrt 3) * Real.sqrt c * Real.sqrt x)) := by
      field_simp [hc0.ne', hρ_ne, Real.pi_pos.ne', (Real.sqrt_pos.mpr hc0).ne',
        (Real.sqrt_pos.mpr hx0).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
      rw [hsqx, hsq3]; ring
    change ((2 * x) ^ (prob.w - 1) * nullAmp prob x * (2 * Real.sqrt x / (Real.sqrt 3 * π * Real.sqrt c * rhoU x))) *
        ((prob.cardyNorm (c / 12) g)⁻¹ * g (boasT c ζ) * Real.exp (c * (2 * π * x / 3))) =
      (4 / 3 * x / rhoU x) *
        (g (boasT c ζ) * ((2 * x) ^ (prob.w - 1) *
          (Real.exp (c * (2 * π * x / 3)) / ((2 * π / Real.sqrt 3) * Real.sqrt c * Real.sqrt x)) *
          nullAmp prob x) / prob.cardyNorm (c / 12) g)
    calc ((2 * x) ^ (prob.w - 1) * nullAmp prob x * (2 * Real.sqrt x / (Real.sqrt 3 * π * Real.sqrt c * rhoU x))) *
          ((prob.cardyNorm (c / 12) g)⁻¹ * g (boasT c ζ) * Real.exp (c * (2 * π * x / 3)))
        = (2 * Real.sqrt x / (Real.sqrt 3 * π * Real.sqrt c * rhoU x)) *
            ((2 * x) ^ (prob.w - 1) * nullAmp prob x * g (boasT c ζ) * Real.exp (c * (2 * π * x / 3)) /
              prob.cardyNorm (c / 12) g) := by ring
      _ = ((4 / 3 * x / rhoU x) * (1 / ((2 * π / Real.sqrt 3) * Real.sqrt c * Real.sqrt x))) *
            ((2 * x) ^ (prob.w - 1) * nullAmp prob x * g (boasT c ζ) * Real.exp (c * (2 * π * x / 3)) /
              prob.cardyNorm (c / 12) g) := by rw [hcoeff]
      _ = _ := by ring
  -- Pointwise comparison between `gwP0 * h` and `boasT' * dm` (with `dm t = g t * V(t) / M ≥ 0` on `ζ ≥ gwZetaMin c`)
  let dm : ℝ → ℝ := fun t => g t * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g
  have hdm_nn_ζ : ∀ {ζ : ℝ}, gwZetaMin c ≤ ζ → 0 ≤ dm (boasT c ζ) := fun {ζ} hζ => by
    have hq : (1 / 4 : ℝ) * gwZetaMin c ≤ ζ := by linarith [gwZetaMin_pos hc0]
    have hhn := (hhr hchr' hwf hT_hi hq).2
    have hζ_pos : 0 < ζ := (gwZetaMin_pos hc0).trans_le hζ
    have hP0_pos := gwP0_pos prob hc0 hζ_pos
    have hcl_pos := cardyLeading_pos prob hc0 (xiStar_pos.trans (xOfZeta_spec hc0 hζ_pos).1)
    have hbt_pos := ((boasT_deriv_and_image hc0).1 hζ_pos).2
    have hg_nn : 0 ≤ g (boasT c ζ) := by
      have h1 := hP0h_eq hζ_pos
      have hprod_nn : 0 ≤ gwP0 prob c ζ * h ζ := mul_nonneg hP0_pos.le hhn
      rw [h1] at hprod_nn
      by_contra hneg; push Not at hneg
      have : boasT' c ζ * (g (boasT c ζ) * cardyLeading prob c (xOfZeta c ζ) / prob.cardyNorm (c / 12) g) < 0 :=
        mul_neg_of_pos_of_neg hbt_pos (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hcl_pos) hM_pos)
      linarith
    have hV_nn : 0 ≤ prob.cardyV (c / 12) (boasT c ζ) :=
      prob.cardyV_nonneg (by linarith [prob.totalShift_nonneg, hcS] : prob.totalShift ≤ c / 12)
        (by unfold boasT; positivity)
    exact div_nonneg (mul_nonneg hg_nn hV_nn) hM_pos.le
  have hrel_err : ∀ {ζ : ℝ}, gwZetaMin c ≤ ζ →
      |gwP0 prob c ζ * h ζ - boasT' c ζ * dm (boasT c ζ)| ≤ (2 * CV / c) * (boasT' c ζ * dm (boasT c ζ)) ∧
      gwP0 prob c ζ * h ζ ≤ 2 * (boasT' c ζ * dm (boasT c ζ)) := fun {ζ} hζ => by
    have hζ_pos : 0 < ζ := (gwZetaMin_pos hc0).trans_le hζ
    set x := xOfZeta c ζ
    have hx_gt := (xOfZeta_spec hc0 hζ_pos).1
    have hcl_pos := cardyLeading_pos prob hc0 (xiStar_pos.trans hx_gt)
    have hV_err : |prob.cardyV (c / 12) (boasT c ζ) / cardyLeading prob c x - 1| ≤ CV / c :=
      hV_lead hcm hx_gt.le
    have hCV_half : CV / c ≤ 1 / 2 := by rw [div_le_iff₀ hc0]; linarith
    have hV_lo : (1 / 2) * cardyLeading prob c x ≤ prob.cardyV (c / 12) (boasT c ζ) := by
      have h1 := (abs_le.mp (hV_err.trans hCV_half)).1
      exact (le_div_iff₀ hcl_pos).mp (by linarith)
    have hdiff_V : |cardyLeading prob c x - prob.cardyV (c / 12) (boasT c ζ)| ≤
        (2 * CV / c) * prob.cardyV (c / 12) (boasT c ζ) := by
      have h1 : |prob.cardyV (c / 12) (boasT c ζ) - cardyLeading prob c x| ≤ (CV / c) * cardyLeading prob c x := by
        have h2 : prob.cardyV (c / 12) (boasT c ζ) / cardyLeading prob c x - 1 =
            (prob.cardyV (c / 12) (boasT c ζ) - cardyLeading prob c x) / cardyLeading prob c x := by
          rw [sub_div, div_self hcl_pos.ne']
        rw [h2, abs_div, abs_of_pos hcl_pos, div_le_iff₀ hcl_pos] at hV_err
        exact hV_err
      rw [abs_sub_comm]
      calc |prob.cardyV (c / 12) (boasT c ζ) - cardyLeading prob c x|
          ≤ (CV / c) * cardyLeading prob c x := h1
        _ ≤ (CV / c) * (2 * prob.cardyV (c / 12) (boasT c ζ)) := by gcongr; linarith
        _ = (2 * CV / c) * prob.cardyV (c / 12) (boasT c ζ) := by ring
    have hbt_pos := ((boasT_deriv_and_image hc0).1 hζ_pos).2
    have hdm_nn := hdm_nn_ζ hζ
    have hV_pos : 0 < prob.cardyV (c / 12) (boasT c ζ) := lt_of_lt_of_le (by positivity) hV_lo
    have hg_nn : 0 ≤ g (boasT c ζ) := by
      by_contra hneg; push Not at hneg
      have : dm (boasT c ζ) < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hV_pos) hM_pos
      linarith
    rw [hP0h_eq hζ_pos]
    have hrew : boasT' c ζ * (g (boasT c ζ) * cardyLeading prob c x / prob.cardyNorm (c / 12) g) -
        boasT' c ζ * dm (boasT c ζ) =
        boasT' c ζ * (g (boasT c ζ) / prob.cardyNorm (c / 12) g) *
          (cardyLeading prob c x - prob.cardyV (c / 12) (boasT c ζ)) := by dsimp [dm]; ring
    have herr1 : |boasT' c ζ * (g (boasT c ζ) * cardyLeading prob c x / prob.cardyNorm (c / 12) g) -
        boasT' c ζ * dm (boasT c ζ)| ≤ (2 * CV / c) * (boasT' c ζ * dm (boasT c ζ)) := by
      rw [hrew, abs_mul, abs_of_nonneg (mul_nonneg hbt_pos.le (div_nonneg hg_nn hM_pos.le))]
      calc _ ≤ boasT' c ζ * (g (boasT c ζ) / prob.cardyNorm (c / 12) g) *
              ((2 * CV / c) * prob.cardyV (c / 12) (boasT c ζ)) := by gcongr
        _ = (2 * CV / c) * (boasT' c ζ * dm (boasT c ζ)) := by dsimp [dm]; ring
    refine ⟨herr1, ?_⟩
    have h2CV1 : 2 * CV / c ≤ 1 := (div_le_one hc0).mpr (by linarith)
    have hle := (abs_le.mp herr1).2
    nlinarith [mul_nonneg hbt_pos.le hdm_nn]
  -- Change of variables `t = boasT c ζ` on `Ioi (gwZetaMin c)`
  have hboas_deriv : ∀ ζ ∈ Ioi (gwZetaMin c), HasDerivWithinAt (boasT c) (boasT' c ζ) (Ioi (gwZetaMin c)) ζ :=
    fun ζ hζ => ((boasT_deriv_and_image hc0).1 ((gwZetaMin_pos hc0).trans hζ)).1.hasDerivWithinAt
  have hboas_inj : InjOn (boasT c) (Ioi (gwZetaMin c)) :=
    (boasT_deriv_and_image hc0).2.1.injOn.mono (Ioi_subset_Ioi (gwZetaMin_pos hc0).le)
  have hboas_img : boasT c '' Ioi (gwZetaMin c) = Ioi (boasT c (gwZetaMin c)) := by
    ext t; constructor
    · rintro ⟨ζ, hζ, rfl⟩
      exact (boasT_deriv_and_image hc0).2.1 (gwZetaMin_pos hc0) ((gwZetaMin_pos hc0).trans hζ) hζ
    · intro ht
      have hzmin_pos := gwZetaMin_pos hc0
      obtain ⟨hx0_gt, hcum0, _⟩ := xOfZeta_spec hc0 hzmin_pos
      set x0 := xOfZeta c (gwZetaMin c)
      have hx0_pos : 0 < x0 := xiStar_pos.trans hx0_gt
      have ht_gt : c * x0 ^ 2 / 3 < t := ht
      have ht_pos : 0 < 3 * t / c := by
        have h1 : 0 < c * x0 ^ 2 / 3 := by positivity
        exact div_pos (by linarith) hc0
      set x := √(3 * t / c)
      have hx0_lt_x : x0 < x := by rw [Real.lt_sqrt hx0_pos.le, lt_div_iff₀ hc0]; linarith
      have hx_gt : xiStar < x := hx0_gt.trans hx0_lt_x
      set ζ := c * cumulN x
      have hζ_gt : gwZetaMin c < ζ := by
        have hcum_lt := cumulN_strictMonoOn (Set.mem_Ici.mpr hx0_gt.le) (Set.mem_Ici.mpr hx_gt.le) hx0_lt_x
        have : c * cumulN x0 < c * cumulN x := mul_lt_mul_of_pos_left hcum_lt hc0
        linarith
      obtain ⟨hxζ_gt, hcumζ, _⟩ := xOfZeta_spec hc0 (hzmin_pos.trans hζ_gt)
      have hxζ_eq : xOfZeta c ζ = x := cumulN_strictMonoOn.injOn (Set.mem_Ici.mpr hxζ_gt.le)
        (Set.mem_Ici.mpr hx_gt.le) (mul_left_cancel₀ hc0.ne' hcumζ)
      refine ⟨ζ, hζ_gt, ?_⟩
      unfold boasT; rw [hxζ_eq, Real.sq_sqrt ht_pos.le]; field_simp [hc0.ne']
  have ht0_eq : virasoroDeltaChart c (-(c ^ (1 / 3 : ℝ))) = boasT c (gwZetaMin c) :=
    gwBoasThreshold_eq_boasT c hc0 (hc_13 c hc13')
  have hboas_t0_pos : 0 < boasT c (gwZetaMin c) := by
    unfold boasT; have := xiStar_pos.trans (xOfZeta_spec hc0 (gwZetaMin_pos hc0)).1; positivity
  have hdm_int_t : IntegrableOn dm (Ioi (boasT c (gwZetaMin c))) := by
    have h1 : IntegrableOn (fun t => |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g) (Ioi (boasT c (gwZetaMin c))) :=
      IntegrableOn.mono_set (hwf.1.int_cardy.div_const _) (Ioi_subset_Ioi hboas_t0_pos.le)
    have hcont_V : Continuous (prob.cardyV (c / 12)) := by
      have heq : prob.cardyV (c / 12) = fun t : ℝ => (cardyVC prob (c / 12) (t : ℂ)).re := by
        ext t; rw [cardyVC_ofReal, Complex.ofReal_re]
      rw [heq]; exact Complex.continuous_re.comp ((cardyVC_entire prob (c / 12)).continuous.comp Complex.continuous_ofReal)
    have hmeas : AEStronglyMeasurable dm (volume.restrict (Ioi (boasT c (gwZetaMin c)))) :=
      (((hwf.1.cont.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hboas_t0_pos.le))).mul
        hcont_V.continuousOn).div_const _).aestronglyMeasurable measurableSet_Ioi
    refine h1.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    rw [Real.norm_eq_abs]; dsimp [dm]
    rw [abs_div, abs_mul, abs_of_pos hM_pos, abs_of_nonneg (prob.cardyV_nonneg (by linarith [prob.totalShift_nonneg]) (hboas_t0_pos.le.trans ht.le))]
  have hdm_pull_int : IntegrableOn (fun ζ => boasT' c ζ * dm (boasT c ζ)) (Ioi (gwZetaMin c)) := by
    have h := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hboas_deriv hboas_inj (g := dm)).mp (hboas_img ▸ hdm_int_t)
    refine h.congr_fun (fun ζ hζ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul, abs_of_pos ((boasT_deriv_and_image hc0).1 ((gwZetaMin_pos hc0).trans hζ)).2]
  have hdm_pull_le1 : ∫ ζ in Ioi (gwZetaMin c), boasT' c ζ * dm (boasT c ζ) ≤ 1 := by
    have hcov : ∫ ζ in Ioi (gwZetaMin c), boasT' c ζ * dm (boasT c ζ) =
        ∫ t in Ioi (boasT c (gwZetaMin c)), dm t := by
      rw [← hboas_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hboas_deriv hboas_inj]
      refine setIntegral_congr_fun measurableSet_Ioi fun ζ hζ => ?_
      simp only [smul_eq_mul, abs_of_pos ((boasT_deriv_and_image hc0).1 ((gwZetaMin_pos hc0).trans hζ)).2]
    rw [hcov]
    have hle_abs : ∫ t in Ioi (boasT c (gwZetaMin c)), dm t ≤
        ∫ t in Ioi (0 : ℝ), |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g := by
      have h1 : ∫ t in Ioi (boasT c (gwZetaMin c)), dm t ≤
          ∫ t in Ioi (boasT c (gwZetaMin c)), |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g :=
        setIntegral_mono_on hdm_int_t (IntegrableOn.mono_set (hwf.1.int_cardy.div_const _) (Ioi_subset_Ioi hboas_t0_pos.le))
          measurableSet_Ioi fun t ht => by
            dsimp [dm]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
              (prob.cardyV_nonneg (by linarith [prob.totalShift_nonneg]) (hboas_t0_pos.le.trans ht.le))) hM_pos.le
      have h2 := setIntegral_mono_set (hwf.1.int_cardy.div_const _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
          div_nonneg (mul_nonneg (abs_nonneg _) (prob.cardyV_nonneg (by linarith [prob.totalShift_nonneg]) (mem_Ioi.mp ht).le)) hM_pos.le)
        (Ioi_subset_Ioi hboas_t0_pos.le).eventuallySubset
      exact h1.trans h2
    have heq1 : ∫ t in Ioi (0 : ℝ), |g t| * prob.cardyV (c / 12) t / prob.cardyNorm (c / 12) g = 1 := by
      rw [MeasureTheory.integral_div]; exact div_self hM_pos.ne'
    exact hle_abs.trans_eq heq1
  -- Integrability and mass bounds for `gwPζ * h`
  have hP_cont : ContinuousOn (gwPζ prob hw c R) (Ici (gwZetaMin c)) := by
    obtain ⟨c_P, _, _, _, hP_all⟩ := gwPζ_properties prob hw
    -- Simpler: use continuity of `gwTaperWζ` and `gwP0` directly via `hT` and `gwP0_deriv1_bound`
    obtain ⟨_, _, hP0'⟩ := gwP0_deriv1_bound prob
    obtain ⟨P0', hP0_d⟩ := hP0' hc0
    obtain ⟨_, _, _, ⟨W1, hW1⟩⟩ := hT hcT' hR
    intro ζ hζ
    have hζ_h : gwZetaMin c / 2 ≤ ζ := (half_le_self (gwZetaMin_pos hc0).le).trans hζ
    exact ((hW1 hζ_h).1.mul (hP0_d ((gwZetaMin_pos hc0).trans_le hζ)).1).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Ici (gwZetaMin c)) := by
    have hdiff := hdiff_H hcdh' hwf.1
    refine Complex.continuous_re.comp_continuousOn (hdiff.continuousOn.comp
      (Complex.continuous_ofReal.continuousOn : ContinuousOn (fun ζ : ℝ => (ζ : ℂ)) (Ici (gwZetaMin c)))
      fun ζ hζ => mem_zetaStrip_of_log_im hc10 (by simpa using (gwZetaMin_pos hc0).trans_le hζ)
        (by simp; exact Real.log_nonneg hc1))
  have hPh_int_oi : IntegrableOn (fun ζ => gwPζ prob hw c R ζ * h ζ) (Ioi (gwZetaMin c)) := by
    refine (hdm_pull_int.const_mul 2).mono' ((hP_cont.mul hh_cont).mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
    have hζ_le := (mem_Ioi.mp hζ).le
    have hζ_h : gwZetaMin c / 2 ≤ ζ := (half_le_self (gwZetaMin_pos hc0).le).trans hζ_le
    obtain ⟨_, hW_pos, hW_le1⟩ := hW_bds hζ_h
    have hhn := (hhr hchr' hwf hT_hi (u := ζ) (by linarith [gwZetaMin_pos hc0, hζ_le])).2
    have hP0_pos := gwP0_pos prob hc0 ((gwZetaMin_pos hc0).trans hζ)
    have hPh_nn : 0 ≤ gwPζ prob hw c R ζ * h ζ :=
      mul_nonneg (mul_nonneg hW_pos.le hP0_pos.le) hhn
    rw [Real.norm_of_nonneg hPh_nn]
    calc gwPζ prob hw c R ζ * h ζ = gwTaperWζ prob hw c R ζ * (gwP0 prob c ζ * h ζ) := by unfold gwPζ; ring
      _ ≤ 1 * (gwP0 prob c ζ * h ζ) := mul_le_mul_of_nonneg_right hW_le1 (mul_nonneg hP0_pos.le hhn)
      _ = gwP0 prob c ζ * h ζ := one_mul _
      _ ≤ 2 * (boasT' c ζ * dm (boasT c ζ)) := (hrel_err hζ_le).2
  have hPh_int : IntegrableOn (fun ζ => gwPζ prob hw c R ζ * h ζ) (Ici (gwZetaMin c)) :=
    hPh_int_oi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hPh_mass : ∫ ζ in Ici (gwZetaMin c), gwPζ prob hw c R ζ * h ζ ≤ 2 := by
    rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
    have hmono := setIntegral_mono_on hPh_int_oi (hdm_pull_int.const_mul 2) measurableSet_Ioi fun ζ hζ => by
      have hζ_le := (mem_Ioi.mp hζ).le
      obtain ⟨_, hW_pos, hW_le1⟩ := hW_bds ((half_le_self (gwZetaMin_pos hc0).le).trans hζ_le)
      have hhn := (hhr hchr' hwf hT_hi (u := ζ) (by linarith [gwZetaMin_pos hc0, hζ_le])).2
      calc gwPζ prob hw c R ζ * h ζ = gwTaperWζ prob hw c R ζ * (gwP0 prob c ζ * h ζ) := by unfold gwPζ; ring
        _ ≤ 1 * (gwP0 prob c ζ * h ζ) := mul_le_mul_of_nonneg_right hW_le1 (mul_nonneg (gwP0_pos prob hc0 ((gwZetaMin_pos hc0).trans hζ)).le hhn)
        _ ≤ 2 * (boasT' c ζ * dm (boasT c ζ)) := by rw [one_mul]; exact (hrel_err hζ_le).2
    rw [MeasureTheory.integral_const_mul] at hmono
    exact hmono.trans (by linarith [hdm_pull_le1])
  -- Early-layer mass `≤ 4 * 400^{12} * c^{-2} ≤ K_B * c^{-2}`
  have hearly_mass : ∫ ζ in Icc (gwZetaMin c) (2 * gwZetaMin c), gwPζ prob hw c R ζ * h ζ ≤ K_B * c ^ (-2 : ℝ) := by
    have hsub : Ioc (gwZetaMin c) (2 * gwZetaMin c) ⊆ Ioi (gwZetaMin c) := fun _ hz => hz.1
    have hIoc_eq : (∫ ζ in Ioc (gwZetaMin c) (2 * gwZetaMin c), gwPζ prob hw c R ζ * h ζ) =
        ∫ ζ in Icc (gwZetaMin c) (2 * gwZetaMin c), gwPζ prob hw c R ζ * h ζ :=
      setIntegral_congr_set Ioc_ae_eq_Icc
    rw [← hIoc_eq]
    have h1 : ∫ ζ in Ioc (gwZetaMin c) (2 * gwZetaMin c), gwPζ prob hw c R ζ * h ζ ≤
        ∫ ζ in Ioc (gwZetaMin c) (2 * gwZetaMin c), (4 * (400 : ℝ) ^ 12 * c ^ (-2 : ℝ)) * (boasT' c ζ * dm (boasT c ζ)) := by
      refine setIntegral_mono_on (hPh_int_oi.mono_set hsub) ((hdm_pull_int.mono_set hsub).const_mul _) measurableSet_Ioc fun ζ hζ => ?_
      have hW_e := hW_early hζ.1.le hζ.2
      have hP0_pos := gwP0_pos prob hc0 ((gwZetaMin_pos hc0).trans hζ.1)
      have hhn := (hhr hchr' hwf hT_hi (u := ζ) (by linarith [gwZetaMin_pos hc0, hζ.1])).2
      calc gwPζ prob hw c R ζ * h ζ = gwTaperWζ prob hw c R ζ * (gwP0 prob c ζ * h ζ) := by unfold gwPζ; ring
        _ ≤ (2 * (400 : ℝ) ^ 12 * c ^ (-2 : ℝ)) * (2 * (boasT' c ζ * dm (boasT c ζ))) :=
            mul_le_mul hW_e (hrel_err hζ.1.le).2 (mul_nonneg hP0_pos.le hhn) (by positivity)
        _ = (4 * (400 : ℝ) ^ 12 * c ^ (-2 : ℝ)) * (boasT' c ζ * dm (boasT c ζ)) := by ring
    have h2 : ∫ ζ in Ioc (gwZetaMin c) (2 * gwZetaMin c), boasT' c ζ * dm (boasT c ζ) ≤ 1 := by
      have hm := setIntegral_mono_set hdm_pull_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun ζ hζ =>
          mul_nonneg ((boasT_deriv_and_image hc0).1 ((gwZetaMin_pos hc0).trans hζ)).2.le (hdm_nn_ζ (mem_Ioi.mp hζ).le))
        hsub.eventuallySubset
      exact hm.trans hdm_pull_le1
    rw [MeasureTheory.integral_const_mul] at h1
    have h3 : (4 * (400 : ℝ) ^ 12 * c ^ (-2 : ℝ)) * ∫ ζ in Ioc (gwZetaMin c) (2 * gwZetaMin c), boasT' c ζ * dm (boasT c ζ) ≤
        4 * (400 : ℝ) ^ 12 * c ^ (-2 : ℝ) := by
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_one _)
    have hKB : 4 * (400 : ℝ) ^ 12 ≤ K_B := by dsimp [K_B]; linarith [le_max_left (4 * (400 : ℝ) ^ 12) (6 * CV)]
    exact (h1.trans h3).trans (mul_le_mul_of_nonneg_right hKB (Real.rpow_nonneg hc0.le _))
  -- Bridge `mesoscopicBand` to `∫_{gwZetaMin c}^∞ gwBoasA ζ ζ * h ζ`
  have hband_cov : mesoscopicBand prob Gout phi uhat c R g =
      ∫ ζ in Ioi (gwZetaMin c), gwTaperWζ prob hw c R ζ * (boasT' c ζ * dm (boasT c ζ)) *
        (1 - 2 * lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c ζ)) *
          Real.sin (2 * π * ζ - gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c ζ))) := by
    unfold mesoscopicBand
    rw [ht0_eq, ← hboas_img,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hboas_deriv hboas_inj]
    refine setIntegral_congr_fun measurableSet_Ioi fun ζ hζ => ?_
    have hζ_pos : 0 < ζ := (gwZetaMin_pos hc0).trans hζ
    have hζ_h : gwZetaMin c / 2 ≤ ζ := (half_le_self (gwZetaMin_pos hc0).le).trans (mem_Ioi.mp hζ).le
    obtain ⟨hx_gt, hcum_eq, _⟩ := xOfZeta_spec hc0 hζ_pos
    have hbt_pos := ((boasT_deriv_and_image hc0).1 hζ_pos).2
    have hsqrt_x : √(3 * boasT c ζ / c) = xOfZeta c ζ := by
      unfold boasT; rw [show 3 * (c * xOfZeta c ζ ^ 2 / 3) / c = xOfZeta c ζ ^ 2 by field_simp [hc0.ne'],
        Real.sqrt_sq (xiStar_pos.trans hx_gt).le]
    have hsc_eq : 1 + 2 * lowerSc Gout c (xOfZeta c ζ) =
        1 - 2 * lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c ζ)) *
          Real.sin (2 * π * ζ - gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c ζ)) := by
      unfold lowerSc
      rw [sin_lowerThetaEps_gw_eq prob (Real.rpow_nonneg hc0.le _) hx_gt]
      have hcum2 : 2 * π * c * cumulN (xOfZeta c ζ) = 2 * π * ζ := by
        calc 2 * π * c * cumulN (xOfZeta c ζ) = 2 * π * (c * cumulN (xOfZeta c ζ)) := by ring
          _ = 2 * π * ζ := by rw [hcum_eq]
      rw [hcum2, ← neg_sub (2 * π * ζ), Real.sin_neg]; ring
    simp only [smul_eq_mul, abs_of_pos hbt_pos]
    rw [(hW_bds hζ_h).1, hsqrt_x, hsc_eq]
    dsimp [dm]; ring
  -- Integrability of both sides and difference bound `≤ 6 CV c⁻¹ ≤ K_B c⁻¹`
  have hosc_meas : AEStronglyMeasurable
      (fun ζ => 1 - 2 * lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c ζ)) *
        Real.sin (2 * π * ζ - gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c ζ)))
      (volume.restrict (Ioi (gwZetaMin c))) := by
    obtain ⟨_, _, hWθ⟩ := gwWeps_theta_deriv1_bounds prob
    obtain ⟨_, _, hspec⟩ := hWθ hc10
    have hW_c : ContinuousOn (fun ζ => lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c ζ))) (Ioi (gwZetaMin c)) :=
      fun ζ hζ => (hspec ((gwZetaMin_pos hc0).trans hζ)).1.continuousAt.continuousWithinAt
    have hθ_c : ContinuousOn (fun ζ => gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c ζ)) (Ioi (gwZetaMin c)) :=
      fun ζ hζ => (hspec ((gwZetaMin_pos hc0).trans hζ)).2.1.continuousAt.continuousWithinAt
    exact (continuousOn_const.sub ((hW_c.const_mul 2).mul
      (Real.continuous_sin.comp_continuousOn ((continuousOn_const.mul continuousOn_id).sub hθ_c)))).aestronglyMeasurable measurableSet_Ioi
  have hosc_le3 : ∀ {ζ : ℝ}, gwZetaMin c < ζ →
      |1 - 2 * lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c ζ)) *
        Real.sin (2 * π * ζ - gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c ζ))| ≤ 3 := fun {ζ} hζ => by
    have hW := lowerWeps_mem_Icc (Real.rpow_nonneg hc0.le (-2)) (xOfZeta_spec hc0 ((gwZetaMin_pos hc0).trans hζ)).1
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_mul, abs_mul, abs_two, abs_of_nonneg hW.1]
    have hmul : lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c ζ)) *
        |Real.sin (2 * π * ζ - gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c ζ))| ≤ 1 :=
      (mul_le_mul hW.2 (Real.abs_sin_le_one (2 * π * ζ - gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c ζ)))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    linarith
  have hAζ_int_oi : IntegrableOn (fun ζ => gwBoasA prob hw c R ζ ζ * h ζ) (Ioi (gwZetaMin c)) := by
    refine (hPh_int_oi.const_mul 3).mono' ((hPh_int_oi.aestronglyMeasurable.mul hosc_meas).congr
      (Eventually.of_forall fun ζ => by simp only [Pi.mul_apply]; unfold gwBoasA; ring)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
    have hζ_h : gwZetaMin c / 2 ≤ ζ := (half_le_self (gwZetaMin_pos hc0).le).trans (mem_Ioi.mp hζ).le
    have hPnn : 0 ≤ gwPζ prob hw c R ζ := mul_nonneg (hW_bds hζ_h).2.1.le (gwP0_pos prob hc0 ((gwZetaMin_pos hc0).trans hζ)).le
    have hhn := (hhr hchr' hwf hT_hi (u := ζ) (by linarith [gwZetaMin_pos hc0, mem_Ioi.mp hζ])).2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hhn]
    calc |gwBoasA prob hw c R ζ ζ| * h ζ ≤ (3 * gwPζ prob hw c R ζ) * h ζ :=
          mul_le_mul_of_nonneg_right (abs_gwBoasA_le prob hw hc0 ((gwZetaMin_pos hc0).trans hζ) hPnn) hhn
      _ = 3 * (gwPζ prob hw c R ζ * h ζ) := by ring
  have hband_int_oi : IntegrableOn (fun ζ => gwTaperWζ prob hw c R ζ * (boasT' c ζ * dm (boasT c ζ)) *
      (1 - 2 * lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c ζ)) *
        Real.sin (2 * π * ζ - gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c ζ)))) (Ioi (gwZetaMin c)) := by
    obtain ⟨_, _, _, ⟨W1, hW1⟩⟩ := hT hcT' hR
    have hW_m : AEStronglyMeasurable (gwTaperWζ prob hw c R) (volume.restrict (Ioi (gwZetaMin c))) :=
      ContinuousOn.aestronglyMeasurable
        (fun ζ hζ => (hW1 ((half_le_self (gwZetaMin_pos hc0).le).trans (mem_Ioi.mp hζ).le)).1.continuousAt.continuousWithinAt)
        measurableSet_Ioi
    refine (hdm_pull_int.const_mul 3).mono' ((hW_m.mul hdm_pull_int.aestronglyMeasurable).mul hosc_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
    have hζ_h : gwZetaMin c / 2 ≤ ζ := (half_le_self (gwZetaMin_pos hc0).le).trans (mem_Ioi.mp hζ).le
    obtain ⟨_, hW_pos, hW_le1⟩ := hW_bds hζ_h
    have hbt_nn := ((boasT_deriv_and_image hc0).1 ((gwZetaMin_pos hc0).trans hζ)).2.le
    have hdm_nn := hdm_nn_ζ (mem_Ioi.mp hζ).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hW_pos, abs_of_nonneg (mul_nonneg hbt_nn hdm_nn)]
    calc gwTaperWζ prob hw c R ζ * (boasT' c ζ * dm (boasT c ζ)) * |1 - _|
        ≤ 1 * (boasT' c ζ * dm (boasT c ζ)) * 3 := mul_le_mul (mul_le_mul_of_nonneg_right hW_le1 (mul_nonneg hbt_nn hdm_nn))
          (hosc_le3 hζ) (abs_nonneg _) (mul_nonneg zero_le_one (mul_nonneg hbt_nn hdm_nn))
      _ = 3 * (boasT' c ζ * dm (boasT c ζ)) := by ring
  have hbridge_err : |(∫ ζ in Ici (gwZetaMin c), gwBoasA prob hw c R ζ ζ * h ζ) -
      mesoscopicBand prob Gout phi uhat c R g| ≤ K_B * c ^ (-1 : ℝ) := by
    rw [← setIntegral_congr_set Ioi_ae_eq_Ici, hband_cov, ← integral_sub hAζ_int_oi hband_int_oi]
    have h1 := MeasureTheory.norm_integral_le_integral_norm
      (f := fun ζ => gwBoasA prob hw c R ζ ζ * h ζ - gwTaperWζ prob hw c R ζ * (boasT' c ζ * dm (boasT c ζ)) *
        (1 - 2 * lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c ζ)) *
          Real.sin (2 * π * ζ - gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c ζ))))
      (μ := volume.restrict (Ioi (gwZetaMin c)))
    have h2 : ∫ ζ in Ioi (gwZetaMin c), ‖gwBoasA prob hw c R ζ ζ * h ζ -
          gwTaperWζ prob hw c R ζ * (boasT' c ζ * dm (boasT c ζ)) *
            (1 - 2 * lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c ζ)) *
              Real.sin (2 * π * ζ - gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c ζ)))‖ ≤
        ∫ ζ in Ioi (gwZetaMin c), (6 * CV / c) * (boasT' c ζ * dm (boasT c ζ)) := by
      refine setIntegral_mono_on (hAζ_int_oi.sub hband_int_oi).norm (hdm_pull_int.const_mul _) measurableSet_Ioi fun ζ hζ => ?_
      have hζ_h : gwZetaMin c / 2 ≤ ζ := (half_le_self (gwZetaMin_pos hc0).le).trans (mem_Ioi.mp hζ).le
      obtain ⟨_, hW_pos, hW_le1⟩ := hW_bds hζ_h
      have hfact : gwBoasA prob hw c R ζ ζ * h ζ - gwTaperWζ prob hw c R ζ * (boasT' c ζ * dm (boasT c ζ)) *
            (1 - 2 * lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c ζ)) *
              Real.sin (2 * π * ζ - gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c ζ))) =
          gwTaperWζ prob hw c R ζ * (gwP0 prob c ζ * h ζ - boasT' c ζ * dm (boasT c ζ)) *
            (1 - 2 * lowerWeps (c ^ (-2 : ℝ)) (lowerY (xOfZeta c ζ)) *
              Real.sin (2 * π * ζ - gwUnwrappedTheta prob (c ^ (-2 : ℝ)) (xOfZeta c ζ))) := by
        unfold gwBoasA gwPζ; ring
      rw [Real.norm_eq_abs, hfact, abs_mul, abs_mul, abs_of_pos hW_pos]
      calc gwTaperWζ prob hw c R ζ * |gwP0 prob c ζ * h ζ - boasT' c ζ * dm (boasT c ζ)| * |1 - _|
          ≤ 1 * ((2 * CV / c) * (boasT' c ζ * dm (boasT c ζ))) * 3 :=
            mul_le_mul (mul_le_mul hW_le1 (hrel_err (mem_Ioi.mp hζ).le).1 (abs_nonneg _) zero_le_one)
              (hosc_le3 hζ) (abs_nonneg _) (mul_nonneg zero_le_one (mul_nonneg (by positivity)
                (mul_nonneg ((boasT_deriv_and_image hc0).1 ((gwZetaMin_pos hc0).trans hζ)).2.le (hdm_nn_ζ (mem_Ioi.mp hζ).le))))
        _ = (6 * CV / c) * (boasT' c ζ * dm (boasT c ζ)) := by ring
    rw [MeasureTheory.integral_const_mul] at h2
    have h3 : (6 * CV / c) * ∫ ζ in Ioi (gwZetaMin c), boasT' c ζ * dm (boasT c ζ) ≤ 6 * CV * c ^ (-1 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one c]
      exact (mul_le_mul_of_nonneg_left hdm_pull_le1 (by positivity)).trans_eq (mul_one _)
    have hKB : 6 * CV ≤ K_B := by dsimp [K_B]; linarith [le_max_right (4 * (400 : ℝ) ^ 12) (6 * CV)]
    exact ((Real.norm_eq_abs _).symm.trans_le (h1.trans (h2.trans h3))).trans
      (mul_le_mul_of_nonneg_right hKB (Real.rpow_nonneg hc0.le _))
  exact ⟨hPh_int, hPh_mass, hearly_mass, hbridge_err⟩

end

end FormalResearch.ModularBootstrap.GeneralWeight

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gwBoas_freezing_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gwBoas_freezing_estimate

/-- info: 'FormalResearch.ModularBootstrap.GeneralWeight.gwBoas_zeta_to_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.GeneralWeight.gwBoas_zeta_to_band
