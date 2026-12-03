module

public import FormalResearch.ModularBootstrap.FiveTerm.LowerMainDefs
public import FormalResearch.ModularBootstrap.FiveTerm.LowerPhaseSharp
public import FormalResearch.ModularBootstrap.FiveTerm.LowerLangerBridge
public import FormalResearch.ModularBootstrap.FiveTerm.LowerChartMain
public import FormalResearch.ModularBootstrap.FiveTerm.LowerSign
public import FormalResearch.ModularBootstrap.ConcreteBootstrap.QuadratureBounds
public import FormalResearch.ModularBootstrap.Contour.VirasoroScaleChoice
public import FormalResearch.ModularBootstrap.FixedWeightBand.BootstrapWMain
public import FormalResearch.ModularBootstrap.FixedWeightBand.BootstrapWYV
public import FormalResearch.ModularBootstrap.GeneralWeight.NearThresholdDerivBound
public import FormalResearch.ModularBootstrap.GeneralWeight.NearThresholdC1

/-!
# Sign-free skeleton of `cts:lower-main`: the sharp log-free lower bound from its inputs (FIVE-W / FIVE-L, Theorem C9)

Source: `CFT/modular_bootstrap/paper/constant_term_slit_strip.tex`, Theorem C9 (`cts:lower-main`) and its
one-pass log-free proof, with Lemma C6 (`cts:cauchy-dual`), Lemma C7 (`cts:rosc-uncond`), Lemma C7b (`ctl:pass2`),
Lemma C8 (`cts:boas`), Proposition C1 (`cts:langer`), and the sign-free near-threshold `C¹` / first-node
framework of `CFT/modular_bootstrap/paper/constant_term_universality.tex` (`ctu:main`, Step A1) and
`CFT/common/two_edge_bootstrap.tex` (`teb:quant_c1_near`).

* `fixedWeight_lowerPhase_of_inputs` (**the general sign-free skeleton**): parametrised over
  `(prob : FixedWeightProblem) (Q : LemmaQData prob)` and chart data `(c0 γ0 c1, G_out, phi, uhat, LowerChart ...)`,
  with **no sign hypothesis on `c0`** and **no `LowerPrelim`**.  It replaces `rem:corL`(b) and `hc0 : c0 < 0`
  by passing from a violating test `(T, g)` to `t₁ := leastThreshold g`, applying the uniform near-threshold
  `C¹` slope bound `nearThreshold_deriv_uniform_bound` (`teb:quant_c1_near`), and invoking the sign-free
  first-node lower bound `generalWeight_nodes_lower` (`ctu:main` Step A1) together with `theoremFTLFW_W_of_YVFor`
  and `lowerLangerPhase_holds`.
* `lowerPhase_of_inputs`: the Virasoro-chart specialization re-derived directly from
  `fixedWeight_lowerPhase_of_inputs` via `LemmaQData.nonempty prob`, preserving the exact downstream signature.
* `lowerUstar_eventually_near`: sign-free near-threshold containment of `lowerUstar c0 γ0 K c` inside
  `[a_1 - δ_*, a_1 + δ_*]` (re-deriving `lowerUstar_eventually` for `c0 < 0`).

The Virasoro corollary (`spinless_lower_of_inputs`, first display of `cts:lower-main`) is in `LowerMainVirasoro`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set Complex Metric intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm

open FormalResearch.Special FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Crossing FormalResearch.ModularBootstrap.ConcreteBootstrap
open FormalResearch.ModularBootstrap.FixedWeightTip FormalResearch.ModularBootstrap.FixedWeightBand
open FormalResearch.ModularBootstrap.Contour FormalResearch.ModularBootstrap.GeneralWeight
open FormalResearch.ModularBootstrap.Mixtures FormalResearch.ModularBootstrap.TipFront

noncomputable section

/-! ### Objects of the proof of `cts:lower-main` (shared definitions live in `LowerMainDefs`) -/

/-! ### The open lemmas (hypotheses of the skeleton) -/

/-- **`ctl:pass2` (`cts:rosc-uncond` (1))**: unconditional good Airy circle `R ∈ [c_1² c^{2/3}, 4 c_1² c^{2/3}]`
with `η(R) ≤ C c^{-1/3}` on the band `T ≤ Δ(-virasoroAThr)`. -/
def LowerPass2 (prob : FixedWeightProblem) (c1 : ℝ) (phi : ℝ → ℂ → ℂ) : Prop :=
  ∃ cc C : ℝ, ∀ c : ℝ, cc ≤ c → ∀ (T : ℝ) (g : ℝ → ℝ),
    prob.IsWeaklyFeasible (c / 12) T g → LowerViolator phi c T →
    T ≤ virasoroDeltaChart c (-virasoroAThr) →
    ∃ (N : ℕ) (R : ℝ), LowerGoodCircle N R ∧ LowerRadiusRange c1 c R ∧
      lowerEta prob phi c g R ≤ C * c ^ (-(1 / 3 : ℝ))

/-- **`cts:boas`** (local strip Boas positivity): the band integral is `≥ -C c^{-4/3}`
at every good radius on the band `T ≤ Δ(-virasoroAThr)`. -/
def LowerBoas (prob : FixedWeightProblem) (Gout : ℂ → ℂ) (c1 : ℝ) (phi : ℝ → ℂ → ℂ)
    (uhat : ℝ → ℝ → ℝ) : Prop :=
  ∃ cc C : ℝ, ∀ c : ℝ, cc ≤ c → ∀ (T : ℝ) (g : ℝ → ℝ), prob.IsWeaklyFeasible (c / 12) T g →
    LowerViolator phi c T → T ≤ virasoroDeltaChart c (-virasoroAThr) →
    ∀ (N : ℕ) (R : ℝ), LowerGoodCircle N R → LowerRadiusRange c1 c R →
      -(C * c ^ (-(4 / 3 : ℝ))) ≤ lowerBand prob Gout phi uhat c R g

/-- The chart point of the reference phase minus `K c^{-2}`:
`u_* = a_1 - (c_0/c_*) c^{-1/3} - γ_0 a_1 c^{-1} + β K c^{-4/3}`. -/
def lowerUstar (c0 γ0 K c : ℝ) : ℝ :=
  airyZero 1 - c0 / cStar * c ^ (-(1 / 3 : ℝ)) - γ0 * airyZero 1 * c ^ (-1 : ℝ) +
    betaTip * K * c ^ (-(4 / 3 : ℝ))

private lemma rpow_third_pows {c : ℝ} (hc : 0 < c) :
    c ^ (-(2 / 3 : ℝ)) = (c ^ (-(1 / 3 : ℝ))) ^ 2 ∧ c ^ (-1 : ℝ) = (c ^ (-(1 / 3 : ℝ))) ^ 3 ∧
    c ^ (-(4 / 3 : ℝ)) = (c ^ (-(1 / 3 : ℝ))) ^ 4 ∧ c ^ (-2 : ℝ) = (c ^ (-(1 / 3 : ℝ))) ^ 6 ∧
    c ^ (-(5 / 3 : ℝ)) = (c ^ (-(1 / 3 : ℝ))) ^ 5 ∧ c ^ (2 / 3 : ℝ) = ((c ^ (-(1 / 3 : ℝ))) ^ 2)⁻¹ := by
  have key : ∀ (k : ℕ) (e : ℝ), e = -(1 / 3 : ℝ) * k → c ^ e = (c ^ (-(1 / 3 : ℝ))) ^ k := by
    intro k e he
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, he]
  refine ⟨key 2 (-(2 / 3)) (by norm_num), key 3 (-1) (by norm_num), key 4 (-(4 / 3)) (by norm_num),
    key 6 (-2) (by norm_num), key 5 (-(5 / 3)) (by norm_num), ?_⟩
  rw [← key 2 (-(2 / 3)) (by norm_num), ← Real.rpow_neg hc.le]; norm_num

/-- The phase of the chart point `u_*` is `τ_*(c) - K c^{-2}` (exact algebra). -/
lemma lowerUstar_phase (c0 γ0 K : ℝ) {c : ℝ} (hc : 0 < c) :
    -lowerUstar c0 γ0 K c / (betaTip * c ^ (2 / 3 : ℝ)) =
      tauStar c0 γ0 c - K * c ^ (-2 : ℝ) := by
  obtain ⟨h2, h3, h4, h6, h5, h23⟩ := rpow_third_pows hc
  have hp : 0 < c ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc _
  have hβ := betaTip_pos
  have hξ := xiStar_pos
  have ha : airyZero 1 < 0 := airyZero_neg 1
  have hcs : cStar = 2 * xiStar / (3 * betaTip) := rfl
  unfold lowerUstar tauStar sLanger
  rw [h2, h3, h4, h6, h5, h23, hcs, abs_of_neg ha]
  set p := c ^ (-(1 / 3 : ℝ))
  field_simp
  ring

/-- `u_* = a_1 + c^{-1/3} b(c)` with `b(c) → -c_0/c_*`. -/
private lemma ustar_eq_bracket (c0 γ0 K : ℝ) {c : ℝ} (hc : 0 < c) :
    lowerUstar c0 γ0 K c = airyZero 1 + c ^ (-(1 / 3 : ℝ)) *
      (-c0 / cStar - γ0 * airyZero 1 * c ^ (-(2 / 3) : ℝ) + betaTip * K * c ^ (-1 : ℝ)) := by
  obtain ⟨h2, h3, h4, -, -, -⟩ := rpow_third_pows hc
  unfold lowerUstar
  rw [h2, h3, h4] at *
  ring

/-- Sign-free near-threshold containment of `lowerUstar` (`cts:lower-main`, `ctu:main`):
for arbitrary `c0, γ0, K : ℝ` (either sign of `c0`) and all sufficiently large `c`,
`u_* ∈ [a_1 - δ_*, a_1 + δ_*]`, `u_* < 0`, and `-(|a_1| + 1) ≤ u_*`. -/
lemma lowerUstar_eventually_near (c0 γ0 K : ℝ) :
    ∀ᶠ c : ℝ in atTop,
      lowerUstar c0 γ0 K c ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar) ∧
      lowerUstar c0 γ0 K c < 0 ∧
      -(|airyZero 1| + 1) ≤ lowerUstar c0 γ0 K c := by
  have ha := airyZero_neg 1
  have hδ := quantC1DeltaStar_pos
  have hδ_le := quantC1DeltaStar_le
  have ha1_lt : airyZero 1 < -2.33 := airyZero_one.2
  have hb : Tendsto (fun c : ℝ => -c0 / cStar - γ0 * airyZero 1 * c ^ (-(2 / 3) : ℝ) +
      betaTip * K * c ^ (-1 : ℝ)) atTop (𝓝 (-c0 / cStar)) := by
    have h1 : Tendsto (fun c : ℝ => -c0 / cStar - γ0 * airyZero 1 * c ^ (-(2 / 3) : ℝ) +
        betaTip * K * c ^ (-1 : ℝ)) atTop (𝓝 (-c0 / cStar - γ0 * airyZero 1 * 0 + betaTip * K * 0)) :=
      ((tendsto_const_nhds (x := -c0 / cStar)).sub
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul (γ0 * airyZero 1))).add
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul (betaTip * K))
    simpa only [mul_zero, sub_zero, add_zero] using h1
  have hcm : Tendsto (fun c : ℝ => c ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hprod : Tendsto (fun c : ℝ => c ^ (-(1 / 3) : ℝ) *
      (-c0 / cStar - γ0 * airyZero 1 * c ^ (-(2 / 3) : ℝ) + betaTip * K * c ^ (-1 : ℝ))) atTop (𝓝 0) := by
    simpa only [zero_mul] using hcm.mul hb
  filter_upwards [hprod.eventually (Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ),
    eventually_gt_atTop (0 : ℝ)] with c hmem hc
  rw [ustar_eq_bracket c0 γ0 K hc]
  refine ⟨⟨by linarith only [hmem.1], by linarith only [hmem.2]⟩, by linarith only [hmem.2, ha1_lt, hδ_le], ?_⟩
  rw [abs_of_neg ha]
  linarith only [hmem.1, hδ_le]

/-- For `c_0 < 0` and `c` large, `a_1 < u_* < 0` and `u_* ≥ -(|a_1| + 1)`; `u_* → a_1`.
Re-derived from `lowerUstar_eventually_near`. -/
lemma lowerUstar_eventually {c0 : ℝ} (hc0 : c0 < 0) (γ0 K : ℝ) :
    ∀ᶠ c : ℝ in atTop, airyZero 1 < lowerUstar c0 γ0 K c ∧ lowerUstar c0 γ0 K c < 0 ∧
      -(|airyZero 1| + 1) ≤ lowerUstar c0 γ0 K c := by
  have hpos : 0 < -c0 / cStar := div_pos (by linarith) cStar_pos
  have hb : Tendsto (fun c : ℝ => -c0 / cStar - γ0 * airyZero 1 * c ^ (-(2 / 3) : ℝ) +
      betaTip * K * c ^ (-1 : ℝ)) atTop (𝓝 (-c0 / cStar)) := by
    have h1 : Tendsto (fun c : ℝ => -c0 / cStar - γ0 * airyZero 1 * c ^ (-(2 / 3) : ℝ) +
        betaTip * K * c ^ (-1 : ℝ)) atTop (𝓝 (-c0 / cStar - γ0 * airyZero 1 * 0 + betaTip * K * 0)) :=
      ((tendsto_const_nhds (x := -c0 / cStar)).sub
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul (γ0 * airyZero 1))).add
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul (betaTip * K))
    simpa only [mul_zero, sub_zero, add_zero] using h1
  filter_upwards [lowerUstar_eventually_near c0 γ0 K, hb.eventually (lt_mem_nhds hpos),
    eventually_gt_atTop (0 : ℝ)] with c hnear hb_pos hc
  refine ⟨?_, hnear.2.1, hnear.2.2⟩
  rw [ustar_eq_bracket c0 γ0 K hc]
  have hp : 0 < c ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc _
  linarith only [mul_pos hp hb_pos]

/-- **Already-proved facts about `Ψ̃` at a violating test** (legacy Virasoro bundle, retained for
downstream compatibility): for `c ≥ c_P` and every weakly feasible `g` with `T < Δ(a_1)`:
`a_1 < ũ_T`, `ũ_T` lies in the Langer disc with `Δ(ũ_T) = T`; `Ψ̃` is real and `≥ 0` on the real
axis below `ũ_T`; and the slope bound `Re Ψ̃(a_1 + θ x̃) ≥ 2κ(1-θ) x̃` of `rem:corL`(b).
At Virasoro they are `corL_virasoro`, `lemmaQ_part3` (`lowerPrelim_virasoro`).
Note that the sign-free `fixedWeight_lowerPhase_of_inputs` no longer requires `LowerPrelim`. -/
def LowerPrelim (prob : FixedWeightProblem) : Prop :=
  ∃ cP κ : ℝ, 0 < κ ∧ ∀ c : ℝ, cP ≤ c → ∀ (T : ℝ) (g : ℝ → ℝ), prob.IsWeaklyFeasible (c / 12) T g →
    T < virasoroDeltaChart c (airyZero 1) →
      (airyZero 1 < virasoroUT c T ∧
        virasoroUT c T ∈ Icc (-(virasoroAC c ^ 2)) (virasoroAC c ^ 2) ∧
        virasoroDeltaChart c (virasoroUT c T) = T) ∧
      (∀ x : ℝ, |x| ≤ virasoroAC c ^ 2 → (psiTilde prob c g (x : ℂ)).im = 0) ∧
      (∀ x : ℝ, |x| ≤ virasoroAC c ^ 2 → x ≤ virasoroUT c T → 0 ≤ (psiTilde prob c g (x : ℂ)).re) ∧
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → 2 * κ * (1 - θ) * (virasoroUT c T - airyZero 1) ≤
        (psiTilde prob c g ((airyZero 1 + θ * (virasoroUT c T - airyZero 1) : ℝ) : ℂ)).re)

private lemma rpow_neg_one_mul {c : ℝ} (hc : 0 < c) :
    c ^ (-1 : ℝ) * c ^ (-(1 / 3 : ℝ)) = c ^ (-(4 / 3 : ℝ)) := by
  rw [← Real.rpow_add hc]; norm_num

/-- **One-pass upper bound on the node sum in `cts:lower-main`.** For every violating test there is
a good radius with `P_R(H) + g_vac/(2π M) ≤ C_0 c^{-4/3}`, `C_0` independent of the test and of `K`.
Parametrised over general `(prob, G_out, c1, phi, uhat)`. -/
private lemma lower_pass_bound (prob : FixedWeightProblem) {G_out : ℂ → ℂ} {c1 : ℝ}
    {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
    (hcomb : ∃ cc C : ℝ, ∀ c : ℝ, cc ≤ c → ∀ (T : ℝ) (g : ℝ → ℝ), prob.IsWeaklyFeasible (c / 12) T g →
      LowerViolator phi c T → T ≤ virasoroDeltaChart c (-virasoroAThr) →
      ∀ (N : ℕ) (R : ℝ), LowerGoodCircle N R → LowerRadiusRange c1 c R →
        |lowerPNodes N (lowerH prob phi c g R) +
            prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
            lowerBand prob G_out phi uhat c R g| ≤
          C * (c ^ (-1 : ℝ) * lowerEta prob phi c g R + c ^ (-(4 / 3 : ℝ))))
    (hpass : LowerPass2 prob c1 phi)
    (hboas : LowerBoas prob G_out c1 phi uhat) :
    ∃ cc C₀ : ℝ, ∀ c : ℝ, cc ≤ c → ∀ (T : ℝ) (g : ℝ → ℝ), prob.IsWeaklyFeasible (c / 12) T g →
      LowerViolator phi c T → T ≤ virasoroDeltaChart c (-virasoroAThr) →
      ∃ (N : ℕ) (R : ℝ), LowerGoodCircle N R ∧ LowerRadiusRange c1 c R ∧
        lowerPNodes N (lowerH prob phi c g R) +
            prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) ≤
          C₀ * c ^ (-(4 / 3 : ℝ)) := by
  obtain ⟨cc4, C4, h4⟩ := hcomb
  obtain ⟨cc2, Cp, hp2⟩ := hpass
  obtain ⟨cc8, C8, h8⟩ := hboas
  set C4' := max C4 0 with hC4'
  set Cp' := max Cp 0 with hCp'
  set C8' := max C8 0 with hC8'
  have hC40 : 0 ≤ C4' := le_max_right _ _
  refine ⟨max (max cc4 cc2) (max cc8 1), C4' * (Cp' + 1) + C8', ?_⟩
  intro c hc T g hg hviol hT_hi
  have hc1 : 1 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith
  have hcc4 : cc4 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcc2 : cc2 ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hcc8 : cc8 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hm1 : 0 ≤ c ^ (-1 : ℝ) := Real.rpow_nonneg hc0.le _
  have hd0 : 0 ≤ c ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg hc0.le _
  obtain ⟨N, R, hgood, hrange, hη⟩ := hp2 c hcc2 T g hg hviol hT_hi
  have hR0 : 0 ≤ R := by
    have : 0 ≤ lowerRmin c1 c := by unfold lowerRmin; positivity
    linarith [hrange.1]
  refine ⟨N, R, hgood, hrange, ?_⟩
  have hP2 := h4 c hcc4 T g hg hviol hT_hi N R hgood hrange
  have hB2 := h8 c hcc8 T g hg hviol hT_hi N R hgood hrange
  have habs2 := (abs_le.1 hP2).2
  have hη0 : 0 ≤ lowerEta prob phi c g R :=
    intervalIntegral.integral_nonneg (by positivity) (fun θ _ =>
      div_nonneg (mul_nonneg hR0 (add_nonneg (norm_nonneg _) (norm_nonneg _))) (airyEnv_pos _).le)
  have hE0 := mul_nonneg hm1 hη0
  have hηb : c ^ (-1 : ℝ) * lowerEta prob phi c g R ≤ Cp' * c ^ (-(4 / 3 : ℝ)) := by
    calc c ^ (-1 : ℝ) * lowerEta prob phi c g R
        ≤ c ^ (-1 : ℝ) * (Cp * c ^ (-(1 / 3 : ℝ))) := mul_le_mul_of_nonneg_left hη hm1
      _ = Cp * (c ^ (-1 : ℝ) * c ^ (-(1 / 3 : ℝ))) := by ring
      _ = Cp * c ^ (-(4 / 3 : ℝ)) := by rw [rpow_neg_one_mul hc0]
      _ ≤ Cp' * c ^ (-(4 / 3 : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hd0
  have hS : C4 * (c ^ (-1 : ℝ) * lowerEta prob phi c g R + c ^ (-(4 / 3 : ℝ))) ≤
      C4' * ((Cp' + 1) * c ^ (-(4 / 3 : ℝ))) := by
    have hS0 : 0 ≤ c ^ (-1 : ℝ) * lowerEta prob phi c g R + c ^ (-(4 / 3 : ℝ)) := by linarith
    calc _ ≤ C4' * (c ^ (-1 : ℝ) * lowerEta prob phi c g R + c ^ (-(4 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC40
  have hC8b : C8 * c ^ (-(4 / 3 : ℝ)) ≤ C8' * c ^ (-(4 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hd0
  nlinarith [hS, hC8b, hB2, habs2]

/-- Sign-free core contradiction step of `cts:lower-main`: passes from any hypothetical violator
`(T, g)` with `T < Δ(u_*)` to `t₁ := leastThreshold g`, applies `nearThreshold_deriv_uniform_bound`
and `generalWeight_nodes_lower`, and contradicts the one-pass upper bound `hpass_c` at `(t₁, g)`. -/
private lemma fixedWeight_lowerPhase_claim_delta_le (prob : FixedWeightProblem) (Q : LemmaQData prob)
    {c0 γ0 c1 C₀ K L₀ Cφ M c T u A2 : ℝ} {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hc0 : 0 < c) (hc1 : 1 ≤ c) (hcQ : Q.cQ ≤ c)
    (hCφ : 0 ≤ Cφ)
    (hL₀ : L₀ = (1 / 4) * gwSlopeKappa / airyAi' (airyZero 1) ^ 2) (hL₀pos : 0 < L₀)
    (hβK : betaTip * K = max C₀ 0 / L₀ + Cφ + betaTip)
    (hu : u = lowerUstar c0 γ0 K c)
    (hu_near : u ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar))
    (hu3 : -(|airyZero 1| + 1) ≤ u)
    (hphi_lo_c : (|c0 / cStar| + |γ0 * airyZero 1| + Cφ) * c ^ (-(1 / 3 : ℝ)) ≤ quantC1DeltaStar)
    (hφ1 : Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1) (hφ2 : Cφ * c ^ (-1 : ℝ) ≤ 1 / 2)
    (hA2 : A2 = virasoroAC c ^ 2) (hRA : lowerRmax c1 c + 1 ≤ A2)
    (hQAC : |airyZero 1| + quantC1DeltaStar ≤ Q.AC c ^ 2)
    (hRa : 2 * |airyZero 1| ≤ c1 ^ 2 * c ^ (2 / 3 : ℝ))
    (hAmem : ∀ x : ℝ, -(|airyZero 1| + 1) ≤ x → x ≤ 0 → x ∈ Icc (-A2) A2)
    (hsA : StrictAntiOn (virasoroDeltaChart c) (Icc (-A2) A2))
    (hu_mem : u ∈ Icc (-A2) A2)
    (hΔ_u_le : virasoroDeltaChart c u ≤ xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + M)
    (hΔ_hi_le_J : ∀ {T' : ℝ} {g' : ℝ → ℝ}, prob.IsWeaklyFeasible (c / 12) T' g' →
      virasoroDeltaChart c (airyZero 1 + quantC1DeltaStar) ≤ T')
    (hder_c : ∀ {T' : ℝ} {g' : ℝ → ℝ}, prob.IsWeaklyFeasible (c / 12) T' g' →
      T' ≤ xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + M →
      ∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
        (deriv (psiTilde prob c g') (x : ℂ)).re ≤ -gwSlopeKappa)
    (hg : prob.IsWeaklyFeasible (c / 12) T g)
    (hch_c : (∃ ρ : ℝ, lowerRmax c1 c < ρ ∧ DifferentiableOn ℂ (phi c) (ball 0 ρ)) ∧
      (∀ x : ℝ, |x| ≤ lowerRmax c1 c → (phi c (x : ℂ)).im = 0) ∧
      (∀ w : ℂ, ‖w‖ ≤ lowerRmax c1 c →
        ‖phi c w - w‖ ≤ Cφ * c ^ (-(1 / 3 : ℝ)) ∧ ‖deriv (phi c) w - 1‖ ≤ Cφ * c ^ (-1 : ℝ)) ∧
      (∀ x : ℝ, |x| ≤ lowerRmax c1 c → uhat c (phi c (x : ℂ)).re = x) ∧
      |(phi c (airyZero 1 : ℂ)).re -
          (airyZero 1 - c0 / cStar * c ^ (-(1 / 3 : ℝ)) - γ0 * airyZero 1 * c ^ (-1 : ℝ))| ≤
        Cφ * c ^ (-(4 / 3 : ℝ)))
    (hpass_c : ∀ T' g', prob.IsWeaklyFeasible (c / 12) T' g' → LowerViolator phi c T' →
      T' ≤ virasoroDeltaChart c (-virasoroAThr) →
      ∃ N R, LowerGoodCircle N R ∧ LowerRadiusRange c1 c R ∧
        lowerPNodes N (lowerH prob phi c g' R) +
            prob.gVac (c / 12) g' / (2 * π * prob.cardyNorm (c / 12) g') ≤
          C₀ * c ^ (-(4 / 3 : ℝ))) :
    virasoroDeltaChart c u ≤ T := by
  by_contra hT
  have hT' : T < virasoroDeltaChart c u := not_le.1 hT
  have ha1_neg : airyZero 1 < 0 := airyZero_neg 1
  have ha1_lt : airyZero 1 < -2.33 := airyZero_one.2
  have hδ_pos : 0 < quantC1DeltaStar := quantC1DeltaStar_pos
  have hδ_le : quantC1DeltaStar ≤ 1 / 2 := quantC1DeltaStar_le
  have hhi_neg : airyZero 1 + quantC1DeltaStar < 0 := by linarith only [ha1_lt, hδ_le]
  have hhi_mem : airyZero 1 + quantC1DeltaStar ∈ Icc (-A2) A2 :=
    hAmem _ (by rw [abs_of_neg ha1_neg]; linarith only [hδ_pos]) hhi_neg.le
  have h0_mem : (0 : ℝ) ∈ Icc (-A2) A2 :=
    hAmem 0 (by linarith only [abs_nonneg (airyZero 1)]) le_rfl
  have hΔ0_lt_hi : virasoroDeltaChart c 0 < virasoroDeltaChart c (airyZero 1 + quantC1DeltaStar) :=
    hsA hhi_mem h0_mem hhi_neg
  have hΔ0_pos : 0 < virasoroDeltaChart c 0 := by
    rw [virasoroDeltaChart_zero]; unfold xiBar; have := xiStar_pos; positivity
  have hT_pos : 0 < T := lt_of_lt_of_le (lt_trans hΔ0_pos hΔ0_lt_hi) (hΔ_hi_le_J hg)
  -- Pass from `(T, g)` to `t₁ := leastThreshold g`
  let t₁ : ℝ := leastThreshold g
  have hwf_src : (ShiftSource.ofProblem prob).IsWeaklyFeasible (c / 12) T g :=
    (ofProblem_isWeaklyFeasible_iff prob).mpr hg
  have hwf_t1 : prob.IsWeaklyFeasible (c / 12) t₁ g :=
    (ofProblem_isWeaklyFeasible_iff prob).mp
      (isWeaklyFeasible_leastThreshold (CommonSource.ofProblem prob) hwf_src)
  have ht1_le_T : t₁ ≤ T := leastThreshold_le hT_pos.le hg.2.2.2
  have ht1_ge_hi : virasoroDeltaChart c (airyZero 1 + quantC1DeltaStar) ≤ t₁ := hΔ_hi_le_J hwf_t1
  have ht1_pos : 0 < t₁ := lt_of_lt_of_le (lt_trans hΔ0_pos hΔ0_lt_hi) ht1_ge_hi
  have ht1_lt_u : t₁ < virasoroDeltaChart c u := lt_of_le_of_lt ht1_le_T hT'
  have ht1_up : t₁ ≤ xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + M := ht1_lt_u.le.trans hΔ_u_le
  -- Locate `u₁ := virasoroUT c t₁` inside `(u, a₁ + δ_*] ⊆ [a₁ - δ_*, a₁ + δ_*]`
  have hu1_spec := virasoroUT_between hc0 (a := u) (b := airyZero 1 + quantC1DeltaStar)
    (hA2 ▸ hu_mem.1) (hA2 ▸ hhi_mem.2) hu_near.2 ht1_ge_hi ht1_lt_u.le
  set u₁ : ℝ := virasoroUT c t₁ with hu1_def
  have hu1_mem : u₁ ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar) :=
    ⟨hu_near.1.trans hu1_spec.1.1, hu1_spec.1.2⟩
  have hu1_in_A2 : u₁ ∈ Icc (-A2) A2 :=
    ⟨hu_mem.1.trans hu1_spec.1.1, hu1_spec.1.2.trans hhi_mem.2⟩
  have hu1_abs : |u₁| ≤ virasoroAC c ^ 2 := by rw [← hA2]; exact abs_le.mpr hu1_in_A2
  have hlt : u < u₁ := by
    by_contra hle
    have := hsA.antitoneOn hu1_in_A2 hu_mem (not_lt.1 hle)
    rw [hu1_spec.2] at this
    linarith only [this, ht1_lt_u]
  -- Chart bounds at `a₁`: `a₁ - δ_* ≤ (phi c a₁).re` and `u - (phi c a₁).re ≥ (max C₀ 0 / L₀ + β) c^{-4/3}`
  obtain ⟨⟨ρ, hρ, hdiff⟩, him, hcl, -, hexp⟩ := hch_c
  have hclose : ∀ w : ℂ, ‖w‖ ≤ lowerRmax c1 c →
      ‖phi c w - w‖ ≤ 1 ∧ ‖deriv (phi c) w - 1‖ ≤ 1 / 2 :=
    fun w hw => ⟨(hcl w hw).1.trans hφ1, (hcl w hw).2.trans hφ2⟩
  have hexp' := abs_le.1 hexp
  have hp13 : 0 < c ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hphi_lo : airyZero 1 - quantC1DeltaStar ≤ (phi c (airyZero 1 : ℂ)).re := by
    have h1 : |-(c0 / cStar * c ^ (-(1 / 3 : ℝ)))| = |c0 / cStar| * c ^ (-(1 / 3 : ℝ)) := by
      rw [abs_neg, abs_mul, abs_of_nonneg hp13.le]
    have h2 : |γ0 * airyZero 1 * c ^ (-1 : ℝ)| ≤ |γ0 * airyZero 1| * c ^ (-(1 / 3 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hc0.le _)]
      have : c ^ (-1 : ℝ) ≤ c ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      gcongr
    have h3 : Cφ * c ^ (-(4 / 3 : ℝ)) ≤ Cφ * c ^ (-(1 / 3 : ℝ)) := by
      have : c ^ (-(4 / 3 : ℝ)) ≤ c ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      gcongr
    linarith [neg_abs_le (-(c0 / cStar * c ^ (-(1 / 3 : ℝ)))),
      le_abs_self (γ0 * airyZero 1 * c ^ (-1 : ℝ)), h1, h2, h3, hexp'.1, hphi_lo_c]
  have hdpos : 0 < c ^ (-(4 / 3 : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hdiffu : (max C₀ 0 / L₀ + betaTip) * c ^ (-(4 / 3 : ℝ)) ≤
      u - (phi c (airyZero 1 : ℂ)).re := by
    have hu' : u = (airyZero 1 - c0 / cStar * c ^ (-(1 / 3 : ℝ)) - γ0 * airyZero 1 * c ^ (-1 : ℝ)) +
        betaTip * K * c ^ (-(4 / 3 : ℝ)) := by
      rw [hu]; unfold lowerUstar; ring
    have h2 : betaTip * K * c ^ (-(4 / 3 : ℝ)) =
        (max C₀ 0 / L₀ + Cφ + betaTip) * c ^ (-(4 / 3 : ℝ)) := by
      rw [← hβK]
    linarith [hexp'.2, h2, hu']
  have hdiff_pos : 0 < (max C₀ 0 / L₀ + betaTip) * c ^ (-(4 / 3 : ℝ)) := by
    have : 0 ≤ max C₀ 0 / L₀ := div_nonneg (le_max_right _ _) hL₀pos.le
    have := betaTip_pos
    positivity
  have hviol_t1 : LowerViolator phi c t₁ := by
    unfold LowerViolator
    linarith only [hdiffu, hdiff_pos, hlt]
  have hthr_mem : -virasoroAThr ∈ Icc (-A2) A2 := by
    unfold virasoroAThr
    exact hAmem (-(|airyZero 1| + 1)) le_rfl (by linarith only [abs_nonneg (airyZero 1)])
  have ht1_hi : t₁ ≤ virasoroDeltaChart c (-virasoroAThr) := by
    have hle : virasoroDeltaChart c u ≤ virasoroDeltaChart c (-virasoroAThr) :=
      hsA.antitoneOn hthr_mem hu_mem hu3
    linarith only [ht1_lt_u, hle]
  -- Apply the one-pass upper bound at `(t₁, g)`
  obtain ⟨N, R, hgood, hrange, hPb⟩ := hpass_c t₁ g hwf_t1 hviol_t1 ht1_hi
  -- Verify inputs for the sign-free first-node lower bound `generalWeight_nodes_lower`
  have hM_pos : 0 < prob.cardyNorm (c / 12) g := Q.cardyNorm_pos hcQ hwf_t1
  have hdiff_psi : ∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
      DifferentiableAt ℂ (psiTilde prob c g) (x : ℂ) := by
    intro x hx
    have han := Q.analytic hcQ hwf_t1.1
    have hx_mem : (x : ℂ) ∈ closedBall (0 : ℂ) (Q.AC c ^ 2) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |x| ≤ |airyZero 1| + quantC1DeltaStar := by
        rw [abs_le]; constructor <;>
          linarith [hx.1, hx.2, neg_abs_le (airyZero 1), le_abs_self (airyZero 1)]
      exact h1.trans hQAC
    exact (han (x : ℂ) (Q.closedBall_subset_psiDom hc0 hx_mem)).differentiableAt
  have hder_slope := hder_c hwf_t1 ht1_up
  have hg_zero : g t₁ = 0 := leastThreshold_apply_eq_zero hwf_t1.1.cont hwf_t1.2.2.2 ht1_pos
  have hpsi_u1 : (psiTilde prob c g (u₁ : ℂ)).re = 0 := by
    rw [FixedWeightTip.psiTilde_re_ofReal prob hc0 hwf_t1.1 hu1_abs,
      hu1_spec.2, hg_zero, zero_mul, mul_zero]
  have hpsi_im : ∀ x : ℝ, |x| ≤ virasoroAC c ^ 2 → (psiTilde prob c g (x : ℂ)).im = 0 :=
    fun x hx => FixedWeightTip.psiTilde_im_ofReal prob hc0 hwf_t1.1 hx
  have hpsi_nn : ∀ x : ℝ, |x| ≤ virasoroAC c ^ 2 → x ≤ u₁ →
      0 ≤ (psiTilde prob c g (x : ℂ)).re := by
    intro x hx hxu
    rw [FixedWeightTip.psiTilde_re_ofReal prob hc0 hwf_t1.1 hx]
    have hΔ_ge : t₁ ≤ virasoroDeltaChart c x := by
      rw [← hu1_spec.2]
      exact (virasoroDeltaChart_strictAnti hc0).antitoneOn (abs_le.mp hx) (abs_le.mp hu1_abs) hxu
    have hg_nn : 0 ≤ g (virasoroDeltaChart c x) := hwf_t1.2.2.2 _ hΔ_ge
    have hderiv_neg : deriv (virasoroDeltaChart c) x < 0 := by
      have h1 := virasoroDeltaChart_deriv_le hc0 (abs_le.mp hx)
      have h2 : 0 < (cStar / 2) * c ^ (1 / 3 : ℝ) :=
        mul_pos (half_pos cStar_pos) (Real.rpow_pos_of_pos hc0 _)
      linarith
    have hV_nn : 0 ≤ prob.cardyV (c / 12) (virasoroDeltaChart c x) := by
      have hΔ_pos : 0 < virasoroDeltaChart c x := lt_of_lt_of_le ht1_pos hΔ_ge
      have hshift : prob.totalShift ≤ c / 12 := by
        have h1 : 12 * prob.totalShift ≤ c := Q.hcQ_shift.trans hcQ
        linarith only [h1]
      exact prob.cardyV_nonneg hshift hΔ_pos.le
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hM_pos.le) (by linarith)) (mul_nonneg hg_nn hV_nn)
  have hlow := generalWeight_nodes_lower prob phi (Rm := lowerRmax c1 c) (R := R) (u₁ := u₁)
    ⟨ρ, hρ, hdiff⟩ him hclose (hA2 ▸ hRA) hdiff_psi hder_slope hu1_mem hpsi_u1 hpsi_im hpsi_nn
    hphi_lo hviol_t1.le hgood.2 hrange.2 (by
      have := hrange.1; unfold lowerRmin at this; linarith)
  have hgv : 0 ≤ prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) :=
    div_nonneg hwf_t1.2.2.1 (mul_nonneg (by positivity) hM_pos.le)
  have hLeq : (1 / 4) * gwSlopeKappa * (u₁ - (phi c (airyZero 1 : ℂ)).re) / airyAi' (airyZero 1) ^ 2 =
      L₀ * (u₁ - (phi c (airyZero 1 : ℂ)).re) := by
    rw [hL₀]; ring
  rw [hLeq] at hlow
  have hfin : L₀ * ((max C₀ 0 / L₀ + betaTip) * c ^ (-(4 / 3 : ℝ))) ≤
      C₀ * c ^ (-(4 / 3 : ℝ)) := by
    have : L₀ * (u - (phi c (airyZero 1 : ℂ)).re) ≤ L₀ * (u₁ - (phi c (airyZero 1 : ℂ)).re) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlt]) hL₀pos.le
    have h3 := mul_le_mul_of_nonneg_left hdiffu hL₀pos.le
    linarith only [h3, this, hlow, hgv, hPb]
  have hfac : L₀ * ((max C₀ 0 / L₀ + betaTip) * c ^ (-(4 / 3 : ℝ))) =
      (max C₀ 0 + L₀ * betaTip) * c ^ (-(4 / 3 : ℝ)) := by
    field_simp
  rw [hfac] at hfin
  have h5 := le_of_mul_le_mul_right hfin hdpos
  have hLβ : 0 < L₀ * betaTip := mul_pos hL₀pos betaTip_pos
  linarith only [h5, hLβ, le_max_left C₀ 0]

/-- **Sign-free `cts:lower-main` at general fixed weight `(w, Q)` and general shifted Airy chart**
(`cts:lower-main` Theorem C9, `ctu:main` Step A1): parametrised over `(prob : FixedWeightProblem)`,
`(Q : LemmaQData prob)`, chart constants `(c0 γ0 c1 : ℝ)` with **no sign hypothesis on `c0`**,
outer function `G_out`, chart `(phi, uhat)` satisfying `LowerChart c0 γ0 c1 phi uhat`, combined
dual identity `hcomb`, good Airy circle `LowerPass2 prob c1 phi`, and local strip Boas positivity
`LowerBoas prob G_out c1 phi uhat`.  Produces `C ≥ 0` with `LowerPhaseStatementSharp prob c0 γ0 C`. -/
theorem fixedWeight_lowerPhase_of_inputs (prob : FixedWeightProblem) (Q : LemmaQData prob)
    {c0 γ0 c1 : ℝ} {G_out : ℂ → ℂ} {phi : ℝ → ℂ → ℂ} {uhat : ℝ → ℝ → ℝ}
    (hc1_pos : 0 < c1) (hc1_bv : 2 * c1 ≤ virasoroBV)
    (hchart : LowerChart c0 γ0 c1 phi uhat)
    (hcomb : ∃ cc C : ℝ, ∀ c : ℝ, cc ≤ c → ∀ (T : ℝ) (g : ℝ → ℝ), prob.IsWeaklyFeasible (c / 12) T g →
      LowerViolator phi c T → T ≤ virasoroDeltaChart c (-virasoroAThr) →
      ∀ (N : ℕ) (R : ℝ), LowerGoodCircle N R → LowerRadiusRange c1 c R →
        |lowerPNodes N (lowerH prob phi c g R) +
            prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
            lowerBand prob G_out phi uhat c R g| ≤
          C * (c ^ (-1 : ℝ) * lowerEta prob phi c g R + c ^ (-(4 / 3 : ℝ))))
    (hpass : LowerPass2 prob c1 phi)
    (hboas : LowerBoas prob G_out c1 phi uhat) :
    ∃ C : ℝ, 0 ≤ C ∧ LowerPhaseStatementSharp prob c0 γ0 C := by
  obtain ⟨ccp, C₀, hpass⟩ := lower_pass_bound prob hcomb hpass hboas
  obtain ⟨cc_ch, Cφ, hCφ, hch⟩ := hchart
  obtain ⟨cb, hlang⟩ := lowerLangerPhase_holds
  obtain ⟨c_J, C_J, _, hCJ_nn, hJ⟩ :=
    theoremFTLFW_W_of_YVFor Q Q.bvChoice_pos Q.bvChoice_le Q.yvInputForW_bvChoice
  have hAi : 0 < airyAi' (airyZero 1) ^ 2 := by have := airyAi'_first_pos; positivity
  have hβ := betaTip_pos
  have hκ := gwSlopeKappa_pos
  set L₀ : ℝ := (1 / 4) * gwSlopeKappa / airyAi' (airyZero 1) ^ 2 with hL₀
  have hL₀pos : 0 < L₀ := by positivity
  set K : ℝ := (max C₀ 0 / L₀ + Cφ) / betaTip + 1 with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ max C₀ 0 / L₀ := div_nonneg (le_max_right _ _) hL₀pos.le
    positivity
  set M : ℝ := |c0| + cStar * |γ0 * airyZero 1| + 1 with hM_def
  obtain ⟨c_der, _, hder_all⟩ := nearThreshold_deriv_uniform_bound prob M
  refine ⟨K, hK0, ?_⟩
  have hβK : betaTip * K = max C₀ 0 / L₀ + Cφ + betaTip := by
    rw [hK]; field_simp
  have ha1 : airyZero 1 < 0 := airyZero_neg 1
  have hBV := virasoroBV_pos
  have hdiff2 : 0 < 2 * virasoroBV ^ 2 - 4 * c1 ^ 2 := by
    nlinarith only [sq_nonneg c1, sq_nonneg virasoroBV, hc1_pos, hc1_bv, hBV]
  have hQ_bV : 0 < 2 * Q.bV ^ 2 := by
    have := Q.bvChoice_pos.trans_le Q.bvChoice_le; positivity
  have hc13 : Tendsto (fun c : ℝ => c ^ (1 / 3 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hc23 : Tendsto (fun c : ℝ => c ^ (2 / 3 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hcm3 : Tendsto (fun c : ℝ => c ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hcm1 : Tendsto (fun c : ℝ => c ^ (-1 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hδ_pos := quantC1DeltaStar_pos
  have hev : ∀ᶠ c : ℝ in atTop,
      (lowerUstar c0 γ0 K c ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar) ∧
        lowerUstar c0 γ0 K c < 0 ∧ -(|airyZero 1| + 1) ≤ lowerUstar c0 γ0 K c) ∧
      (|c0 / cStar| + |γ0 * airyZero 1| + Cφ) * c ^ (-(1 / 3 : ℝ)) ≤ quantC1DeltaStar ∧
      Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 ∧ Cφ * c ^ (-1 : ℝ) ≤ 1 / 2 ∧
      1 ≤ (2 * virasoroBV ^ 2 - 4 * c1 ^ 2) * c ^ (2 / 3 : ℝ) ∧
      2 * |airyZero 1| ≤ c1 ^ 2 * c ^ (2 / 3 : ℝ) ∧
      |airyZero 1| + quantC1DeltaStar ≤ 2 * Q.bV ^ 2 * c ^ (2 / 3 : ℝ) ∧
      ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * (|airyZero 1| + 1) ^ 2 ≤ 1 ∧
      C_J + ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * (airyZero 1 + quantC1DeltaStar) ^ 2 ≤
        cStar * quantC1DeltaStar * c ^ (1 / 3 : ℝ) ∧
      max (max (max cc_ch c_der) (max cb ccp)) (max (max Q.cQ c_J) 3) ≤ c := by
    have h1 := lowerUstar_eventually_near c0 γ0 K
    have h2 : ∀ᶠ c : ℝ in atTop,
        (|c0 / cStar| + |γ0 * airyZero 1| + Cφ) * c ^ (-(1 / 3 : ℝ)) ≤ quantC1DeltaStar := by
      have ht : Tendsto (fun c : ℝ => (|c0 / cStar| + |γ0 * airyZero 1| + Cφ) * c ^ (-(1 / 3 : ℝ)))
          atTop (𝓝 0) := by simpa only [mul_zero] using hcm3.const_mul (|c0 / cStar| + |γ0 * airyZero 1| + Cφ)
      exact ht.eventually (Iic_mem_nhds hδ_pos)
    have h3 : ∀ᶠ c : ℝ in atTop, Cφ * c ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      have ht : Tendsto (fun c : ℝ => Cφ * c ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using hcm3.const_mul Cφ
      exact ht.eventually (Iic_mem_nhds zero_lt_one)
    have h4 : ∀ᶠ c : ℝ in atTop, Cφ * c ^ (-1 : ℝ) ≤ 1 / 2 := by
      have ht : Tendsto (fun c : ℝ => Cφ * c ^ (-1 : ℝ)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hcm1.const_mul Cφ
      exact ht.eventually (Iic_mem_nhds (by norm_num))
    have h5 := (hc23.const_mul_atTop hdiff2).eventually_ge_atTop 1
    have h6 := (hc23.const_mul_atTop (by positivity : 0 < c1 ^ 2)).eventually_ge_atTop (2 * |airyZero 1|)
    have h7 := (hc23.const_mul_atTop hQ_bV).eventually_ge_atTop (|airyZero 1| + quantC1DeltaStar)
    have h8 : ∀ᶠ c : ℝ in atTop, ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * (|airyZero 1| + 1) ^ 2 ≤ 1 := by
      have ht : Tendsto (fun c : ℝ => (ConcreteBootstrap.chartParams.C_xi * (|airyZero 1| + 1) ^ 2) * c ^ (-(1 / 3 : ℝ)))
          atTop (𝓝 0) := by simpa only [mul_zero] using hcm3.const_mul _
      filter_upwards [ht.eventually (Iic_mem_nhds zero_lt_one)] with c hc; linarith only [hc]
    have h9 : ∀ᶠ c : ℝ in atTop,
        C_J + ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * (airyZero 1 + quantC1DeltaStar) ^ 2 ≤
          cStar * quantC1DeltaStar * c ^ (1 / 3 : ℝ) := by
      have ht : Tendsto (fun c : ℝ => (ConcreteBootstrap.chartParams.C_xi * (airyZero 1 + quantC1DeltaStar) ^ 2) * c ^ (-(1 / 3 : ℝ)))
          atTop (𝓝 0) := by simpa only [mul_zero] using hcm3.const_mul _
      filter_upwards [ht.eventually (Iic_mem_nhds zero_lt_one),
        (hc13.const_mul_atTop (mul_pos cStar_pos hδ_pos)).eventually_ge_atTop (C_J + 1)] with c ha hb
      linarith only [ha, hb]
    have h10 := eventually_ge_atTop (max (max (max cc_ch c_der) (max cb ccp)) (max (max Q.cQ c_J) 3))
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] with c a b c' d e f g h i j
    exact ⟨a, b, c', d, e, f, g, h, i, j⟩
  obtain ⟨c₂, hc₂⟩ := eventually_atTop.1 hev
  refine ⟨c₂, fun c hc T g hg => ?_⟩
  obtain ⟨⟨hu_near, hu2, hu3⟩, hphi_lo_c, hφ1, hφ2, hA1, hRa, hQAC_raw, hCxi_u, hCxi_hi, hcmax⟩ := hc₂ c hc
  have hc3 : 3 ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hcmax)
  have hc1 : 1 ≤ c := by linarith only [hc3]
  have hc0 : 0 < c := by linarith only [hc3]
  have hcch : cc_ch ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans
    ((le_max_left _ _).trans hcmax)
  have hcder : c_der ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans
    ((le_max_left _ _).trans hcmax)
  have hcb : cb ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans
    ((le_max_left _ _).trans hcmax)
  have hccp : ccp ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans
    ((le_max_left _ _).trans hcmax)
  have hcQ : Q.cQ ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hcmax))
  have hcJ : c_J ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hcmax))
  set u := lowerUstar c0 γ0 K c with hu
  set A2 := virasoroAC c ^ 2 with hA2
  have hA2eq : A2 = 2 * virasoroBV ^ 2 * c ^ (2 / 3 : ℝ) := virasoroAC_sq c hc0.le
  have hc23pos : 0 < c ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hRmax : lowerRmax c1 c = 4 * c1 ^ 2 * c ^ (2 / 3 : ℝ) := rfl
  have hRA : lowerRmax c1 c + 1 ≤ A2 := by rw [hA2eq, hRmax]; nlinarith only [hA1]
  have hRmax_ge : 2 * |airyZero 1| ≤ lowerRmax c1 c := by
    rw [hRmax]; nlinarith only [hRa, sq_nonneg c1, hc23pos]
  have hQAC : |airyZero 1| + quantC1DeltaStar ≤ Q.AC c ^ 2 := by
    rw [Q.AC_sq c hc0.le]; exact hQAC_raw
  have habs_a : |airyZero 1| = -airyZero 1 := abs_of_neg ha1
  have hAmem : ∀ x : ℝ, -(|airyZero 1| + 1) ≤ x → x ≤ 0 → x ∈ Icc (-A2) A2 := by
    intro x hx1 hx2
    have hA2_ge : |airyZero 1| + 1 ≤ A2 := by
      have := abs_nonneg (airyZero 1)
      linarith only [hRA, hRmax_ge, this]
    refine ⟨by linarith only [hx1, hA2_ge], by linarith only [hx2, hA2_ge, abs_nonneg (airyZero 1)]⟩
  have hsA : StrictAntiOn (virasoroDeltaChart c) (Icc (-A2) A2) := virasoroDeltaChart_strictAnti hc0
  have hu_mem : u ∈ Icc (-A2) A2 := hAmem u hu3 hu2.le
  have h0_mem : (0 : ℝ) ∈ Icc (-A2) A2 :=
    hAmem 0 (by linarith only [abs_nonneg (airyZero 1)]) le_rfl
  -- Upper bound `Δ(u) ≤ ξ̄ c + A_opt c^{1/3} + M`
  have hΔ_u_le : virasoroDeltaChart c u ≤ xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + M := by
    have hu_abs : |u| ≤ virasoroAC c ^ 2 := by rw [← hA2]; exact abs_le.mpr hu_mem
    have herr := (abs_le.mp (virasoro_deltaChart_err hc0 hu_abs)).2
    have hu_sq_le : u ^ 2 ≤ (|airyZero 1| + 1) ^ 2 := by
      have h1 : |u| ≤ |airyZero 1| + 1 := abs_le.mpr ⟨hu3, hu2.le.trans (by positivity)⟩
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) h1 2
    have hCxi_nn : 0 ≤ ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) :=
      mul_nonneg ConcreteBootstrap.chartParams.hCxi_nn (Real.rpow_nonneg hc0.le _)
    have hquad : ConcreteBootstrap.chartParams.C_xi * c ^ (-(1 / 3 : ℝ)) * u ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left hu_sq_le hCxi_nn).trans hCxi_u
    have hu_lb : airyZero 1 - (|c0| / cStar + |γ0 * airyZero 1|) * c ^ (-(1 / 3 : ℝ)) ≤ u := by
      rw [hu]; unfold lowerUstar
      have hK_nn : 0 ≤ betaTip * K * c ^ (-(4 / 3 : ℝ)) := by positivity
      have h1 : -(c0 / cStar * c ^ (-(1 / 3 : ℝ))) ≥ -(|c0| / cStar * c ^ (-(1 / 3 : ℝ))) := by
        have hdiv : c0 / cStar ≤ |c0| / cStar := div_le_div_of_nonneg_right (le_abs_self c0) cStar_pos.le
        have hm := mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hc0.le (-(1 / 3 : ℝ)))
        linarith only [hm]
      have h2 : -(γ0 * airyZero 1 * c ^ (-1 : ℝ)) ≥ -(|γ0 * airyZero 1| * c ^ (-(1 / 3 : ℝ))) := by
        have hp_le : c ^ (-1 : ℝ) ≤ c ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
        have h3 : γ0 * airyZero 1 * c ^ (-1 : ℝ) ≤ |γ0 * airyZero 1| * c ^ (-(1 / 3 : ℝ)) := by
          calc γ0 * airyZero 1 * c ^ (-1 : ℝ)
              ≤ |γ0 * airyZero 1| * c ^ (-1 : ℝ) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hc0.le _)
            _ ≤ |γ0 * airyZero 1| * c ^ (-(1 / 3 : ℝ)) :=
                mul_le_mul_of_nonneg_left hp_le (abs_nonneg _)
        linarith only [h3]
      linarith only [hK_nn, h1, h2]
    have hc13_cancel : c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add hc0, add_neg_cancel, Real.rpow_zero]
    have hlin : -cStar * c ^ (1 / 3 : ℝ) * u ≤ Aopt * c ^ (1 / 3 : ℝ) + |c0| + cStar * |γ0 * airyZero 1| := by
      have hcs := cStar_pos
      have hc13_nn : 0 ≤ c ^ (1 / 3 : ℝ) := Real.rpow_nonneg hc0.le _
      have hmul : cStar * c ^ (1 / 3 : ℝ) * (airyZero 1 - (|c0| / cStar + |γ0 * airyZero 1|) * c ^ (-(1 / 3 : ℝ))) ≤
          cStar * c ^ (1 / 3 : ℝ) * u :=
        mul_le_mul_of_nonneg_left hu_lb (mul_nonneg hcs.le hc13_nn)
      have hA_eq : -cStar * airyZero 1 = Aopt := by unfold Aopt; rw [abs_of_neg ha1]; ring
      have heq : -(cStar * c ^ (1 / 3 : ℝ) *
          (airyZero 1 - (|c0| / cStar + |γ0 * airyZero 1|) * c ^ (-(1 / 3 : ℝ)))) =
          (-cStar * airyZero 1) * c ^ (1 / 3 : ℝ) +
          (cStar * (|c0| / cStar) + cStar * |γ0 * airyZero 1|) * (c ^ (1 / 3 : ℝ) * c ^ (-(1 / 3 : ℝ))) := by ring
      rw [hA_eq, hc13_cancel, mul_one, mul_div_cancel₀ _ hcs.ne'] at heq
      linarith only [hmul, heq]
    rw [hM_def]
    linarith only [herr, hquad, hlin]
  -- Lower bound `Δ(a₁ + δ_*) ≤ T'` for every weakly feasible `(T', g')`
  have hΔ_hi_le_J : ∀ {T' : ℝ} {g' : ℝ → ℝ}, prob.IsWeaklyFeasible (c / 12) T' g' →
      virasoroDeltaChart c (airyZero 1 + quantC1DeltaStar) ≤ T' := by
    intro T' g' hwf'
    have hhi_neg : airyZero 1 + quantC1DeltaStar < 0 := by
      have h1 := airyZero_one.2; have h2 := quantC1DeltaStar_le; linarith only [h1, h2]
    have hhi_mem : airyZero 1 + quantC1DeltaStar ∈ Icc (-A2) A2 :=
      hAmem _ (by rw [abs_of_neg ha1]; linarith only [hδ_pos]) hhi_neg.le
    have hhi_abs : |airyZero 1 + quantC1DeltaStar| ≤ virasoroAC c ^ 2 := by
      rw [← hA2]; exact abs_le.mpr hhi_mem
    have herr := (abs_le.mp (virasoro_deltaChart_err hc0 hhi_abs)).2
    have hA_eq : -cStar * airyZero 1 = Aopt := by unfold Aopt; rw [abs_of_neg ha1]; ring
    have hrew : xiBar * c - cStar * c ^ (1 / 3 : ℝ) * (airyZero 1 + quantC1DeltaStar) =
        xiBar * c + Aopt * c ^ (1 / 3 : ℝ) - cStar * quantC1DeltaStar * c ^ (1 / 3 : ℝ) := by
      rw [← hA_eq]; ring
    have hJc := hJ hcJ hwf'
    linarith only [herr, hrew, hCxi_hi, hJc]
  -- Derivative slope bound at `c`
  have hder_c : ∀ {T' : ℝ} {g' : ℝ → ℝ}, prob.IsWeaklyFeasible (c / 12) T' g' →
      T' ≤ xiBar * c + Aopt * c ^ (1 / 3 : ℝ) + M →
      ∀ x ∈ Icc (airyZero 1 - quantC1DeltaStar) (airyZero 1 + quantC1DeltaStar),
        (deriv (psiTilde prob c g') (x : ℂ)).re ≤ -gwSlopeKappa :=
    fun hwf' hT' => (hder_all hcder hwf' hT').2
  -- The core claim `Δ(u_*) ≤ T`
  have hclaim : virasoroDeltaChart c u ≤ T :=
    fixedWeight_lowerPhase_claim_delta_le prob Q hc0 hc1 hcQ hCφ hL₀ hL₀pos hβK hu hu_near hu3
      hphi_lo_c hφ1 hφ2 hA2 hRA hQAC hRa hAmem hsA hu_mem hΔ_u_le hΔ_hi_le_J hder_c hg
      (hch c hcch) (hpass c hccp)
  -- Phase conclusion via `LowerLangerPhase`
  have hΔ0 : virasoroDeltaChart c 0 < virasoroDeltaChart c u := hsA hu_mem h0_mem hu2
  rw [virasoroDeltaChart_zero] at hΔ0
  have hxiBar : xiBar = xiStar ^ 2 / 3 := rfl
  have hξ := xiStar_pos
  have hΔpos : 0 < virasoroDeltaChart c u := by
    have h1 : 0 < xiBar * c := by rw [hxiBar]; positivity
    linarith only [h1, hΔ0]
  have hΔnn : 0 ≤ 3 * virasoroDeltaChart c u / c := div_nonneg (by linarith only [hΔpos]) hc0.le
  refine ⟨√(3 * virasoroDeltaChart c u / c), ?_, ?_, ?_⟩
  · rw [Real.lt_sqrt hξ.le, lt_div_iff₀ hc0]
    rw [hxiBar] at hΔ0
    linarith only [hΔ0]
  · have h1 := hlang c hcb u hu3 hu2
    have h2 : -u / (betaTip * c ^ (2 / 3 : ℝ)) = tauStar c0 γ0 c - K * c ^ (-2 : ℝ) :=
      lowerUstar_phase c0 γ0 K hc0
    exact (h1.trans h2).ge
  · rw [Real.sq_sqrt hΔnn]
    have h1 : c / 3 * (3 * virasoroDeltaChart c u / c) = virasoroDeltaChart c u := by field_simp
    linarith only [h1, hclaim]

/-- **`cts:lower-main` from its inputs** (`cts:rosc-uncond` (4) as `hcomb`, `ctl:pass2`, `cts:boas`,
legacy `LowerPrelim` and `0 ≤ M[g]`): there is `C ≥ 0` with `LowerPhaseStatementSharp prob c0Star gamma0 C`,
i.e. every weakly feasible test has first-site phase at least `τ_*(c) - C c^{-2}`.
Re-derived directly from the sign-free `fixedWeight_lowerPhase_of_inputs` without using `c0Star_neg`,
`hP`, or `hMnn`.  At Virasoro every hypothesis is discharged (`lowerPhase_virasoro`). -/
theorem lowerPhase_of_inputs {prob : FixedWeightProblem}
    (_hP : LowerPrelim prob)
    (hcomb : ∃ cc C : ℝ, ∀ c : ℝ, cc ≤ c → ∀ (T : ℝ) (g : ℝ → ℝ), prob.IsWeaklyFeasible (c / 12) T g →
      LowerViolator virasoroPhi c T → T ≤ virasoroDeltaChart c (-virasoroAThr) →
      ∀ (N : ℕ) (R : ℝ), LowerGoodCircle N R → LowerRadiusRange virasoroC1 c R →
        |lowerPNodes N (lowerH prob virasoroPhi c g R) +
            prob.gVac (c / 12) g / (2 * π * prob.cardyNorm (c / 12) g) +
            lowerBand prob Gout virasoroPhi virasoroUhat c R g| ≤
          C * (c ^ (-1 : ℝ) * lowerEta prob virasoroPhi c g R + c ^ (-(4 / 3 : ℝ))))
    (_hMnn : ∃ cM : ℝ, ∀ c : ℝ, cM ≤ c → ∀ (T : ℝ) (g : ℝ → ℝ), prob.IsWeaklyFeasible (c / 12) T g →
      0 ≤ prob.cardyNorm (c / 12) g)
    (hpass : LowerPass2 prob virasoroC1 virasoroPhi)
    (hboas : LowerBoas prob Gout virasoroC1 virasoroPhi virasoroUhat) :
    ∃ C : ℝ, 0 ≤ C ∧ LowerPhaseStatementSharp prob c0Star gamma0 C := by
  obtain ⟨Q⟩ := LemmaQData.nonempty prob
  have hc1_bv : 2 * virasoroC1 ≤ virasoroBV := by
    have h1 := virasoroC1_small.trans virasoroBVChoice_le
    have h2 := virasoroC1_pos
    linarith only [h1, h2]
  exact fixedWeight_lowerPhase_of_inputs prob Q virasoroC1_pos hc1_bv
    virasoroChart_holds hcomb hpass hboas

end

end FormalResearch.ModularBootstrap.FiveTerm

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_lowerPhase_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.fixedWeight_lowerPhase_of_inputs

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.lowerPhase_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.lowerPhase_of_inputs

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.lowerUstar_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.lowerUstar_phase

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.lowerUstar_eventually_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.FiveTerm.lowerUstar_eventually_near
