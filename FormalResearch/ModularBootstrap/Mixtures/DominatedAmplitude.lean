module

public import FormalResearch.ModularBootstrap.Duality.Primal.DominatedBridge
public import FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure
public import FormalResearch.ModularBootstrap.Mixtures.FloorNecessity

/-!
# Cardy amplitude and PM-S0 necessity for general dominated sources `(H_{w, λ})`
(`positive_mixtures.tex`, `pmix:weight` (b), Proposition PM-S0 `pmix:floor-criterion`;
`dual_spectrum.tex`, `ds:source-floor`)

For any general dominated source `D : DominatedSource` (a finite real signed Borel measure `λ`
supported on `[0, D.S]` satisfying the fixed-charge Cardy floor `D.d * V_{w, Q₀}(a, t) ≤ V(t)` at
one admissible charge `a ≥ max D.S Q₀.totalShift`), this module defines and analyses the Cardy
amplitude `A_D(x) = ∫_{[0, S]} e^{-4π r x} dλ(r)` and its complex extension `A_{D,ℂ}(b)`:

* `DominatedSource.ampl`, `DominatedSource.amplC`, `DominatedSource.zeroMass` (`λ({0})`), reusing
  `CtuWeightMeasure.ampA` and `CtuWeightComplexMeasure.ampAC` on the Jordan pair `(λ⁺, λ⁻)`.
* Entire holomorphy of `amplC`, real-analyticity of `ampl` on `ℝ` (`analyticAt_ampl`; the
  `srcFun` form is `LP.analyticOnNhd_srcFun_dom`), uniform upper bounds `|A_D(x)| ≤ ‖λ‖_TV` and
  `|A_D'(x)| ≤ 4π S ‖λ‖_TV` on `x ≥ 0`, and Lipschitz continuity on `[0, ∞)`.
* **Fixed-charge Laplace amplitude floor (`ampl_ge_nullPoly`)**: integrating the fixed-charge floor
  against `2π e^{-2π β t}` at `β = (2x)⁻¹` yields `D.d * Q₀(e^{-4π x}) ≤ A_D(x)` for all `x > 0`
  without taking `n → ∞` or invoking Bessel asymptotics.
* **PM-S0 necessity for general signed Borel measures (`zeroMass_ge`, `pmix_floor_necessity_dom`)**:
  `A_D(x) → λ({0})` as `x → ∞`, hence `λ({0}) ≥ D.d > 0` and `A_D(x) > 0` for all `x > 0`.
* Bridge to atomic sources via `DominatedSource.ofFloorAt` (`ofFloorAt_ampl`).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Duality.DominatedSource

open FormalResearch.ModularBootstrap
open FormalResearch.ModularBootstrap.Crossing
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightMeasure
open FormalResearch.ModularBootstrap.FiveTerm.CtuWeightComplexMeasure
open FormalResearch.ModularBootstrap.Mixtures

variable (D : DominatedSource)

/-! ### 1. Definitions and basic identities -/

/-- Support witness `Supp D.S D.posPart D.negPart` for `CtuWeightMeasure`. -/
lemma supp : Supp D.S D.posPart D.negPart :=
  ⟨D.ae_mem_Icc_posPart, D.ae_mem_Icc_negPart⟩

/-- Real Cardy amplitude `A_D(x) = ∫_{[0, S]} e^{-4π r x} dλ(r)` (`positive_mixtures.tex`,
`pmix:weight` (b); `constant_term_universality.tex`, `ctu:weight`), reusing `ampA` on `(λ⁺, λ⁻)`. -/
noncomputable def ampl (x : ℝ) : ℝ :=
  ampA D.posPart D.negPart x

/-- Complex Cardy amplitude `A_{D,ℂ}(b) = ∫_{[0, S]} e^{-4π r b} dλ(r)`, reusing `ampAC`. -/
noncomputable def amplC (b : ℂ) : ℂ :=
  ampAC D.posPart D.negPart b

/-- Point mass `λ({0})` of the signed shift measure at zero (`pmix:floor-criterion`). -/
noncomputable def zeroMass : ℝ :=
  D.lam {0}

lemma ampl_eq_signedInt (x : ℝ) :
    D.ampl x = D.signedInt fun r => Real.exp (-4 * π * r * x) := rfl

lemma zeroMass_eq :
    D.zeroMass = D.posPart.real {0} - D.negPart.real {0} :=
  SignedMeasure.apply_eq_posPart_real_sub_negPart_real D.lam (measurableSet_singleton (0 : ℝ))

lemma srcFun_eq_exp_mul_ampl (b : ℝ) :
    D.srcFun b = Real.exp (2 * π * D.a * b) * D.ampl (b / 2) := by
  rw [← D.toShiftSource_srcFun]
  exact D.toShiftSource.srcFun_eq_exp_mul_ampl D.a b

lemma srcFun_two_mul (x : ℝ) :
    D.srcFun (2 * x) = Real.exp (4 * π * D.a * x) * D.ampl x := by
  rw [D.srcFun_eq_exp_mul_ampl (2 * x)]
  have h1 : 2 * π * D.a * (2 * x) = 4 * π * D.a * x := by ring
  have h2 : 2 * x / 2 = x := by ring
  rw [h1, h2]

/-! ### 2. Entire holomorphy, real-analyticity, and derivative bounds -/

lemma amplC_ofReal (x : ℝ) : D.amplC (x : ℂ) = (D.ampl x : ℂ) :=
  D.toShiftSource.amplC_ofReal x

lemma ampl_eq_re_amplC (x : ℝ) : D.ampl x = (D.amplC (x : ℂ)).re :=
  D.toShiftSource.ampl_eq_re_amplC x

/-- `A_{D,ℂ}` is entire on `ℂ`. -/
lemma amplC_entire : Differentiable ℂ D.amplC := D.toShiftSource.amplC_entire

/-- `A_D` is real-analytic at every `x : ℝ`. -/
lemma analyticAt_ampl (x : ℝ) : AnalyticAt ℝ D.ampl x := D.toShiftSource.analyticAt_ampl x

lemma analyticOnNhd_ampl (s : Set ℝ) : AnalyticOnNhd ℝ D.ampl s :=
  fun x _ => D.analyticAt_ampl x

/-- Uniform amplitude bound `|A_D(x)| ≤ ‖λ‖_TV` for `x ≥ 0`. -/
lemma abs_ampl_le {x : ℝ} (hx : 0 ≤ x) : |D.ampl x| ≤ D.tv := by
  have h := D.toShiftSource.abs_ampl_le hx
  rw [D.toShiftSource_tv] at h
  exact h

lemma ampl_le_tv {x : ℝ} (hx : 0 ≤ x) : D.ampl x ≤ D.tv :=
  (le_abs_self _).trans (D.abs_ampl_le hx)

/-- Complex right half-plane bound `‖A_{D,ℂ}(b)‖ ≤ ‖λ‖_TV` for `Re b ≥ 0`. -/
lemma norm_amplC_le {b : ℂ} (hb : 0 ≤ b.re) : ‖D.amplC b‖ ≤ D.tv := by
  unfold amplC ampAC
  have h := norm_sIntC_le D.supp
    (f := fun r => Complex.exp (-(4 * (π : ℂ) * (r : ℂ) * b))) (ε := 1) fun r hr => by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (-(4 * (π : ℂ) * (r : ℂ) * b)).re = -4 * π * r * b.re := by
        have h1 : -(4 * (π : ℂ) * (r : ℂ) * b) = ((-4 * π * r : ℝ) : ℂ) * b := by push_cast; ring
        rw [h1, Complex.re_ofReal_mul]
      rw [hre]
      have hrb : 0 ≤ r * b.re := mul_nonneg hr.1 hb
      nlinarith only [Real.pi_pos, hrb]
  rw [one_mul, ← D.tv_eq] at h
  exact h

/-- Derivative bound `|A_D'(x)| ≤ 4π S ‖λ‖_TV` on `x ≥ 0`. -/
lemma abs_deriv_ampl_le {x : ℝ} (hx : 0 ≤ x) :
    |deriv D.ampl x| ≤ 4 * π * D.S * D.tv := by
  have h := D.toShiftSource.abs_deriv_ampl_le hx
  rw [D.toShiftSource_tv] at h
  exact h

/-- Lipschitz bound `|A_D(x) - A_D(y)| ≤ 4π S ‖λ‖_TV |x - y|` for `x, y ≥ 0`. -/
lemma abs_ampl_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |D.ampl x - D.ampl y| ≤ 4 * π * D.S * D.tv * |x - y| := by
  have h := D.toShiftSource.abs_ampl_sub_le hx hy
  rw [D.toShiftSource_tv] at h
  exact h

/-! ### 3. Limit at infinity and fixed-charge Laplace floor (PM-S0 necessity) -/

/-- `A_D(x) → λ({0})` as `x → ∞`. -/
theorem tendsto_ampl_atTop : Tendsto D.ampl atTop (𝓝 D.zeroMass) := by
  have h := D.toShiftSource.tendsto_ampl_atTop
  rw [D.zeroMass_eq]
  exact h

/-- **Fixed-charge amplitude floor** (`positive_mixtures.tex`, `pmix:weight` (b) & Proposition PM-S0
`pmix:floor-criterion`, necessity): under the fixed-charge floor `(H_{w, λ})` at a single charge
`D.a`, `D.d * Q₀(e^{-4π x}) ≤ A_D(x)` for every `x > 0`. -/
theorem ampl_ge_nullPoly {x : ℝ} (hx : 0 < x) :
    D.d * D.Q₀.nullPoly (Real.exp (-4 * π * x)) ≤ D.ampl x := by
  set β : ℝ := (2 * x)⁻¹ with hβdef
  have hβ : 0 < β := inv_pos.mpr (by linarith only [hx])
  have hβinv : β⁻¹ = 2 * x := by rw [hβdef, inv_inv]
  obtain ⟨hID, hLD⟩ := D.cardyV_laplace hβ
  obtain ⟨hIQ, hLQ⟩ := D.Q₀.cardyV_laplace D.a hβ
  rw [D.hQ₀_w] at hLQ
  have hmono : D.d * ∫ t in Ioi (0 : ℝ), D.Q₀.cardyV D.a t * Real.exp (-2 * π * β * t) ≤
      ∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * β * t) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hIQ.const_mul D.d) hID measurableSet_Ioi fun t ht => ?_
    have hfl := mul_le_mul_of_nonneg_right (D.cardyV_floor ht) (Real.exp_pos (-2 * π * β * t)).le
    linarith only [hfl]
  have h2 : 2 * π * (D.d * ∫ t in Ioi (0 : ℝ), D.Q₀.cardyV D.a t * Real.exp (-2 * π * β * t)) ≤
      2 * π * ∫ t in Ioi (0 : ℝ), D.cardyV t * Real.exp (-2 * π * β * t) :=
    mul_le_mul_of_nonneg_left hmono (by positivity [Real.pi_pos])
  rw [mul_left_comm (2 * π) D.d, hLQ, hLD, hβinv, D.srcFun_two_mul] at h2
  have hdiv1 : 2 * π * D.a / β = 4 * π * D.a * x := by
    rw [div_eq_mul_inv, hβinv]; ring
  have hdiv2 : -2 * π / β = -4 * π * x := by
    rw [div_eq_mul_inv, hβinv]; ring
  rw [hdiv1, hdiv2] at h2
  have hpos : 0 < β ^ (-(D.w : ℝ)) * Real.exp (4 * π * D.a * x) :=
    mul_pos (Real.rpow_pos_of_pos hβ _) (Real.exp_pos _)
  refine le_of_mul_le_mul_left ?_ hpos
  linarith only [h2]

private lemma tendsto_nullPoly_exp_atTop (prob : FixedWeightProblem) :
    Tendsto (fun x : ℝ => prob.nullPoly (Real.exp (-4 * π * x))) atTop (𝓝 1) := by
  unfold FixedWeightProblem.nullPoly
  have key : Tendsto (fun x : ℝ => ∏ l : Fin prob.m, (1 - Real.exp (-4 * π * x) ^ prob.μ l))
      atTop (𝓝 (∏ _l : Fin prob.m, (1 - (0 : ℝ)))) := by
    refine tendsto_finsetProd _ fun l _ => ?_
    refine Filter.Tendsto.const_sub (1 : ℝ) ?_
    have hμ : 0 < prob.μ l := prob.hμ l
    have hneg : -4 * π * prob.μ l < 0 := by
      have h1 := mul_pos Real.pi_pos hμ
      linarith only [h1]
    refine (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)).congr fun x => ?_
    simp only [Function.comp, id_eq]
    rw [← Real.exp_mul]; congr 1; ring
  simpa using key

/-- **PM-S0 necessity (point mass at zero)** (`positive_mixtures.tex`, `pmix:floor-criterion`):
under fixed-charge `(H_{w, λ})`, `λ({0}) ≥ D.d`. -/
theorem zeroMass_ge : D.d ≤ D.zeroMass := by
  have h1 : Tendsto (fun x : ℝ => D.d * D.Q₀.nullPoly (Real.exp (-4 * π * x))) atTop
      (𝓝 (D.d * 1)) := (tendsto_nullPoly_exp_atTop D.Q₀).const_mul D.d
  have h2 := le_of_tendsto_of_tendsto h1 D.tendsto_ampl_atTop
    (eventually_atTop.mpr ⟨1, fun x hx => D.ampl_ge_nullPoly (by linarith only [hx])⟩)
  simpa only [mul_one] using h2

/-- **PM-S0 necessity for general signed Borel measures** (`positive_mixtures.tex`,
Proposition PM-S0 `pmix:floor-criterion`, `(ds:uniform-floor)`): under fixed-charge `(H_{w, λ})`,
`λ({0}) > 0` and `A_D(x) > 0` for all `x > 0`. -/
theorem pmix_floor_necessity_dom :
    0 < D.zeroMass ∧ ∀ x : ℝ, 0 < x → 0 < D.ampl x := by
  refine ⟨lt_of_lt_of_le D.hd D.zeroMass_ge, fun x hx => ?_⟩
  have hq1 : Real.exp (-4 * π * x) < 1 := by
    rw [Real.exp_lt_one_iff]
    have h1 := mul_pos Real.pi_pos hx
    linarith only [h1]
  exact lt_of_lt_of_le
    (mul_pos D.hd (nullPoly_pos_of_lt_one D.Q₀ (Real.exp_pos _) hq1))
    (D.ampl_ge_nullPoly hx)

/-! ### 4. Bridge to atomic sources via `DominatedSource.ofFloorAt` -/

section AtomicBridge

variable {src : ShiftSource} {Fl : FloorData src} {a : ℝ} {h : Fl.At a}

lemma ofFloorAt_ampl (x : ℝ) : (ofFloorAt Fl h).ampl x = src.ampl x :=
  src.integral_sub_eq (f := fun r => Real.exp (-4 * π * r * x)) (by fun_prop)

end AtomicBridge

end FormalResearch.ModularBootstrap.Duality.DominatedSource

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.ampl_ge_nullPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.ampl_ge_nullPoly

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.zeroMass_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.zeroMass_ge

/-- info: 'FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_floor_necessity_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Duality.DominatedSource.pmix_floor_necessity_dom
