module

public import FormalResearch.ModularBootstrap.Spin.SpinZL4Edge
public import FormalResearch.ModularBootstrap.Spin.SpinZL6CircleBox

/-!
# SPIN-Z Part L (L7): the monotone-in-`κ̃` step of Lemma L.4(b), the box slope

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Theorem L.4 (`spinnotes:L4`),
Part I against `dν_V`, case (b) "medium spin" (`Δ' ∈ [5·10⁻⁵, 0.072]`), `κ' ∈ (0.24, κ_*)`.
There the paper defines, for `κ̃ ∈ [0.24, κ_*]`,

  `12 C₁^eff(κ̃, Δ') = 12 C₁^orig(κ̃, Δ') + (2/π)∫ S̃_eff/v² + (2/π)∫ Ẽ_eff`,

certifies `12 C₁^eff(κ_*, Δ') ≤ -c_box` (`K.4`(2)-(3), `k2_*_clamped`/`k3_cover_clamped`), and
shows that `12 C₁^eff` is nondecreasing in `κ̃`.  The three items of the paper are:

* (i) plain slope: `∂_κ̃ (12 C₁^orig) = (2 - I) coth(π b_t)/b_t > 0.9 coth(π b_t)/b_t`;
* (ii) slit: the slit majorant is monotone in `κ̃` (`isSlitMajCauchy_mono`);
* (iii) edge: the edge loss per unit `κ̃`, in units of `coth(π b_t)/b_t`, is below `0.9`.

Hence `12 C₁^eff(κ') ≤ 12 C₁^eff(κ_*) ≤ -c_box`.

## What is proved here

Let `G(κ) = ∫_{1/5}^{κ} coth(π b_t(t,Δ'))/b_t(t,Δ') dt` (the integrated plain weight).

* `plain_gain_integrated` (item (i), proved): `9/10 (G κ₂ - G κ₁) ≤ 12 C₁^orig(κ₂) - 12 C₁^orig(κ₁)`
  for `κ₁ ≤ κ₂` in `[0.24, κ_*]`, `0 ≤ Δ' ≤ 0.072`.  Uses `hasDerivAt_szF12_kappa`, `plain_slope_gain`,
  the fundamental theorem of calculus for `G`, and monotonicity from a nonnegative derivative.
* `monotone_gain_loss` (proved from the edge hypothesis below): the sum `12 C₁^orig + E` is
  nondecreasing on `[0.24, κ_*]` whenever the edge functional `E` loses at most `λ < 9/10`
  times `G`-increments (`EdgeLossInG`).  The constant `λ` is `edge_loss_k4b`'s `70(4Δ'+(4/3)√Δ')/8`
  (`Δ' ≤ 0.0038`) or `edge_loss_k4c`'s `0.38(4·0.925+(4/3)·9.25)/8` (`Δ' ∈ [0.0038, 0.072]`);
  `edge_losses_lt_gain` gives `λ < 0.9` in both cases.
* `effLinearCoeff_le_of_cert` (the step, assembled): for `κ' ∈ [0.24, κ_*]`,
  `12 C₁^eff(κ', Δ') ≤ -c` for the certified constant `c` of the endpoint certificate
  (`c ≥ 83·10⁻⁷` by `k3_cover_clamped`).

## Named hypotheses (not on master, stated as `Prop`s)

* `EdgeLossInG Ed G λ`: the integrated edge loss (paper item (iii)): for `κ₁ ≤ κ₂` in
  `[0.24, κ_*]`, `Ed(κ₂) - Ed(κ₁) ≥ -λ (G κ₂ - G κ₁)`.  The pointwise-in-`s` Lipschitz input is
  `lEdgeD_envelope_lipschitz` (wrapped as `edge_envelope_kappa_lipschitz` below) and `lEdgeC`
  is its constant `C_{Δ'}`.  Not formalised: the bridge `∂_κ̃ u_A = (1/8)tanh(π u_A)tanh(π b_t)/b_t`
  (`u_A` is the Bromwich edge coordinate of `K.4`, not yet on master), the bound
  `tanh(π b_t) ≤ ½ coth(π b_t)` (needs `sinh(π b_t) ≤ 1`), the identification of the
  component-defined `lEdgeB` with `bL`, and the integration over `s` of the pointwise bounds.
* `SlitIntegralBound` and `EdgeEndBound` are hypotheses of `effLinearCoeff_le_of_cert`: the exact
  slit and edge integrals are dominated by the certified majorant integrals
  (`IsSlitMajCauchy` at `κ` gives the slit bound; the endpoint is the certificate `k3_cover_clamped`).

Numerical constants are checked against `edge_loss_k4b`, `edge_loss_k4c`, `edge_losses_lt_gain`,
`plain_slope_gain`, `szF_I_lt_82_75`.  No placeholder proofs and no new axioms.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The lower end `κ̃ = 0.24` of the medium-spin interval of `spinnotes:L4`(b). -/
noncomputable def kLo : ℝ := 24 / 100

/-- The plain weight `coth(π b_t)/b_t` of `plain_slope_gain`. -/
noncomputable def boxWeight (κ Δ : ℝ) : ℝ :=
  Real.cosh (π * btOf κ Δ) / Real.sinh (π * btOf κ Δ) / btOf κ Δ

/-- The antiderivative `G(κ) = ∫_{1/5}^{κ} boxWeight(t, Δ) dt` of the plain weight. -/
noncomputable def boxWeightInt (Δ κ : ℝ) : ℝ := ∫ t in (1 / 5 : ℝ)..κ, boxWeight t Δ

/-- The effective linear coefficient `12 C₁^eff(κ, Δ) = 12 C₁^orig(κ, Δ) + S + E`, with the slit
and edge integrals `S = (2/π)∫ S̃_eff/v²` and `E = (2/π)∫ Ẽ_eff` passed as functions of `κ`. -/
noncomputable def effLinearCoeff (Δ κ : ℝ) (Sl Ed : ℝ → ℝ) : ℝ :=
  szF12 κ Δ + Sl κ + Ed κ

/-- **Named hypothesis (paper `spinnotes:L4`(b)(iii), integrated edge loss).** The edge functional
`Ed` loses at most `λ` times the increment of `G` on `[0.24, κ_*]`: `Ed(κ₂) - Ed(κ₁) ≥ -λ(G κ₂ - G κ₁)`
for `κ₁ ≤ κ₂`.  See the module header for what is not formalised. -/
def EdgeLossInG (Ed G : ℝ → ℝ) (lam : ℝ) : Prop :=
  ∀ k1 ∈ Icc kLo kappaStar, ∀ k2 ∈ Icc kLo kappaStar, k1 ≤ k2 →
    -(lam * (G k2 - G k1)) ≤ Ed k2 - Ed k1

/-! ### Elementary facts about `btOf` and the plain weight -/

lemma boxBtOf_cont (Δ : ℝ) : Continuous fun κ => btOf κ Δ := by
  unfold btOf
  exact Real.continuous_sqrt.comp ((continuous_const.max (continuous_id.sub continuous_const)).div_const 4)

lemma boxBtOf_pos {κ Δ : ℝ} (h : 2 * Δ < κ) : 0 < btOf κ Δ := by
  unfold btOf
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ κ - 2 * Δ)]
  exact Real.sqrt_pos.2 (div_pos (by linarith) (by norm_num))

/-- `b_t > 3/20` on `κ ≥ 0.24`, `0 ≤ Δ ≤ 0.072` (`(0.24 - 0.144)/4 = 0.024 > (3/20)²`). -/
lemma boxBtOf_gt_three_twentieths {κ Δ : ℝ} (hκ : kLo ≤ κ) (hΔ : Δ ≤ 0.072) :
    3 / 20 < btOf κ Δ := by
  unfold kLo at hκ
  unfold btOf
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ κ - 2 * Δ), Real.lt_sqrt (by norm_num)]
  norm_num
  linarith

lemma boxWeight_nonneg {κ Δ : ℝ} (h : 2 * Δ < κ) : 0 ≤ boxWeight κ Δ := by
  have hb := boxBtOf_pos h
  have hs : 0 < Real.sinh (π * btOf κ Δ) := Real.sinh_pos_iff.2 (by positivity)
  unfold boxWeight
  exact div_nonneg (div_nonneg (Real.cosh_pos _).le hs.le) hb.le

lemma boxWeight_continuousAt {κ Δ : ℝ} (h : 2 * Δ < κ) :
    ContinuousAt (fun t => boxWeight t Δ) κ := by
  have hb := boxBtOf_pos h
  have hs : 0 < Real.sinh (π * btOf κ Δ) := Real.sinh_pos_iff.2 (by positivity)
  have hbc := boxBtOf_cont Δ
  unfold boxWeight
  refine ContinuousAt.div (ContinuousAt.div ?_ ?_ hs.ne') hbc.continuousAt hb.ne'
  · exact (Real.continuous_cosh.comp (continuous_const.mul hbc)).continuousAt
  · exact (Real.continuous_sinh.comp (continuous_const.mul hbc)).continuousAt

/-- The integrated plain weight has derivative `boxWeight` at every `κ > 3/20`. -/
lemma hasDerivAt_boxWeightInt {Δ κ : ℝ} (hΔ : Δ ≤ 0.072) (hκ : 3 / 20 < κ) :
    HasDerivAt (boxWeightInt Δ) (boxWeight κ Δ) κ := by
  have hU : ∀ t ∈ Ioi (3 / 20 : ℝ), 2 * Δ < t := fun t ht => by
    simp only [mem_Ioi] at ht; linarith
  have hcont : ContinuousOn (fun t => boxWeight t Δ) (Ioi (3 / 20 : ℝ)) :=
    fun t ht => (boxWeight_continuousAt (hU t ht)).continuousWithinAt
  have hsub : uIcc (1 / 5 : ℝ) κ ⊆ Ioi (3 / 20 : ℝ) := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    simp only [mem_Ioi]
    rcases ht with h | h <;> linarith [h.1, h.2]
  have hint : IntervalIntegrable (fun t => boxWeight t Δ) volume (1 / 5 : ℝ) κ :=
    (hcont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun t => boxWeight t Δ) (𝓝 κ) volume :=
    hcont.stronglyMeasurableAtFilter isOpen_Ioi κ hκ
  have hcA : ContinuousAt (fun t => boxWeight t Δ) κ := boxWeight_continuousAt (hU κ hκ)
  unfold boxWeightInt
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcA

/-- A function with nonnegative derivative on `[a, b]` is monotone there. -/
lemma monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Icc a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_)
  rw [(hd x (interior_subset hx)).deriv]
  exact hnn x (interior_subset hx)

/-! ### Item (i): the plain gain, integrated -/

/-- `G` is nondecreasing on `[0.24, κ_*]`. -/
lemma boxWeightInt_monotoneOn {Δ : ℝ} (hΔ : Δ ≤ 0.072) :
    MonotoneOn (boxWeightInt Δ) (Icc kLo kappaStar) := by
  refine monotoneOn_of_hasDerivAt_nonneg (f' := fun k => boxWeight k Δ) ?_ ?_
  · intro k hk
    have hk' : kLo ≤ k := hk.1
    exact hasDerivAt_boxWeightInt hΔ (by unfold kLo at hk'; linarith)
  · intro k hk
    have hk' : kLo ≤ k := hk.1
    exact boxWeight_nonneg (by unfold kLo at hk'; linarith)

/-- **Item (i), integrated** (`spinnotes:L4`(b)(i)): `9/10 (G κ₂ - G κ₁) ≤ 12 C₁^orig(κ₂) - 12 C₁^orig(κ₁)`
for `0.24 ≤ κ₁ ≤ κ₂ ≤ κ_*`, `0 ≤ Δ' ≤ 0.072`.  The derivative of `12 C₁^orig` in `κ` is
`szF12Kappa`, and `plain_slope_gain` bounds it below by `9/10 · coth(π b_t)/b_t`. -/
theorem plain_gain_integrated {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 0.072)
    {k1 k2 : ℝ} (hk1 : k1 ∈ Icc kLo kappaStar) (hk2 : k2 ∈ Icc kLo kappaStar) (h12 : k1 ≤ k2) :
    9 / 10 * (boxWeightInt Δ k2 - boxWeightInt Δ k1) ≤ szF12 k2 Δ - szF12 k1 Δ := by
  have hmono : MonotoneOn (fun k => szF12 k Δ - 9 / 10 * boxWeightInt Δ k) (Icc kLo kappaStar) := by
    refine monotoneOn_of_hasDerivAt_nonneg
      (f' := fun k => szF12Kappa k Δ - 9 / 10 * boxWeight k Δ) ?_ ?_
    · intro k hk
      have hk' : kLo ≤ k := hk.1
      have h2 : 2 * Δ < k := by unfold kLo at hk'; linarith
      exact (hasDerivAt_szF12_kappa hΔ0 h2).sub
        ((hasDerivAt_boxWeightInt hΔ (by unfold kLo at hk'; linarith)).const_mul (9 / 10))
    · intro k hk
      have hk' : kLo ≤ k := hk.1
      have hb := boxBtOf_gt_three_twentieths hk' hΔ
      have hg := plain_slope_gain (κ := k) hΔ0 hΔ hb
      unfold boxWeight
      linarith
  have h := hmono hk1 hk2 h12
  dsimp only at h
  linarith

/-! ### Assembly of items (i) and (iii): the monotone step -/

/-- **Monotone step** (`spinnotes:L4`(b), items (i) and (iii)): if the edge functional loses at most
`λ ≤ 9/10` times the `G`-increment, then `12 C₁^orig + Ed` is nondecreasing on `[0.24, κ_*]`. -/
theorem monotone_gain_loss {Δ lam : ℝ} {Ed : ℝ → ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 0.072)
    (hlam : lam ≤ 9 / 10) (hEd : EdgeLossInG Ed (boxWeightInt Δ) lam)
    {k1 k2 : ℝ} (hk1 : k1 ∈ Icc kLo kappaStar) (hk2 : k2 ∈ Icc kLo kappaStar) (h12 : k1 ≤ k2) :
    szF12 k1 Δ + Ed k1 ≤ szF12 k2 Δ + Ed k2 := by
  have hP := plain_gain_integrated hΔ0 hΔ hk1 hk2 h12
  have hE := hEd k1 hk1 k2 hk2 h12
  have hG : 0 ≤ boxWeightInt Δ k2 - boxWeightInt Δ k1 :=
    sub_nonneg.2 ((boxWeightInt_monotoneOn hΔ) hk1 hk2 h12)
  have hkey : 0 ≤ (9 / 10 - lam) * (boxWeightInt Δ k2 - boxWeightInt Δ k1) :=
    mul_nonneg (sub_nonneg.2 hlam) hG
  nlinarith

/-- The edge loss constants of `K.4`(2) and `K.4`(3) are below the plain gain `9/10`
(`edge_losses_lt_gain`).  They are the admissible values of `λ` in `EdgeLossInG`. -/
lemma edge_loss_consts_le {Δ : ℝ} (h : Δ ≤ 0.0038) :
    70 * (4 * Δ + 4 / 3 * √Δ) / 8 ≤ 9 / 10 ∧
      (0.38 : ℝ) * (4 * 0.925 + 4 / 3 * 9.25) / 8 ≤ 9 / 10 := by
  have h' := edge_losses_lt_gain h
  exact ⟨by linarith [h'.1], by linarith [h'.2]⟩

/-- Pointwise Lipschitz bound of one edge envelope in `u`: the `s`-slice of the edge loss
(`spinnotes:L4`(b)(iii)); a direct consumer of `lEdgeD_envelope_lipschitz`. -/
theorem edge_envelope_kappa_lipschitz {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) {ι : Type*}
    {Rv ρ θ : ι → ℝ} {W u u' E E' : ℝ} (hW : 0 ≤ W) (hR : ∀ i, Rv i ≤ W) (hρ : ∀ i, 0 ≤ ρ i)
    (hE : IsLUB (range fun i => Rv i - ρ i * lEdgeD Δ u (θ i)) E)
    (hE' : IsLUB (range fun i => Rv i - ρ i * lEdgeD Δ u' (θ i)) E')
    (h0 : ∃ i, ρ i = 0 ∧ -W ≤ Rv i) :
    |E - E'| ≤ 2 * W * lEdgeC Δ * |u - u'| :=
  lEdgeD_envelope_lipschitz hΔ hΔ1 hW hR hρ hE hE' h0

/-! ### The endpoint certificate and the conclusion -/

/-- **Lemma L.4(b), the monotone-in-`κ̃` step and the box slope** (`spinnotes:L4`(b), items (i)-(iii)).
For `κ' ∈ [0.24, κ_*]` and `0 ≤ Δ' ≤ 0.072`, given the endpoint certificate
`12 C₁^eff(κ_*, Δ') ≤ -c` (`c = cbox`, which `k3_cover_clamped` gives with `83·10⁻⁷ ≤ c`):

`12 C₁^eff(κ', Δ') ≤ -c`.

The inputs are the named hypotheses: the integrated edge loss `EdgeLossInG` with `λ ≤ 9/10`,
the slit bound `SlitIntegralBound` (the exact slit integral is at most any majorant that is a
majorant at `κ`, so the certified `Sm` of `IsSlitMajCauchy` at `κ_*` transports by
`isSlitMajCauchy_mono`), and the endpoint edge bound `EdgeEndBound`. -/
theorem effLinearCoeff_le_of_cert {Δ lam cbox SlMaj EdMaj : ℝ} {Sl Ed : ℝ → ℝ} {F : Fam}
    {Sm : ℝ → ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 0.072) (hlam : lam ≤ 9 / 10)
    (hEd : EdgeLossInG Ed (boxWeightInt Δ) lam)
    (hSm : IsSlitMajCauchy F kappaStar Δ Sm)
    -- `SlitIntegralBound`: the exact slit integral at `κ` is at most the majorant integral
    (hSlit : ∀ k ∈ Icc kLo kappaStar, IsSlitMajCauchy F k Δ Sm → Sl k ≤ SlMaj)
    -- `EdgeEndBound`: the exact edge integral at `κ_*` is at most the certified edge integral
    (hEdEnd : Ed kappaStar ≤ EdMaj)
    -- the endpoint certificate `12 C₁^eff(κ_*, Δ') ≤ -cbox` of `k3_cover_clamped`
    (hcert : szF12 kappaStar Δ + EdMaj + SlMaj ≤ -cbox)
    {κ' : ℝ} (hκ' : κ' ∈ Icc kLo kappaStar) :
    effLinearCoeff Δ κ' Sl Ed ≤ -cbox := by
  have hend : kappaStar ∈ Icc kLo kappaStar := ⟨hκ'.1.trans hκ'.2, le_rfl⟩
  have hsl : Sl κ' ≤ SlMaj := by
    refine hSlit κ' hκ' ?_
    exact isSlitMajCauchy_mono F hΔ0 hκ'.2 hSm
  have hmono := monotone_gain_loss hΔ0 hΔ hlam hEd hκ' hend hκ'.2
  unfold effLinearCoeff
  linarith

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.plain_gain_integrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.plain_gain_integrated

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.monotone_gain_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.monotone_gain_loss

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.effLinearCoeff_le_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.effLinearCoeff_le_of_cert

end FormalResearch.ModularBootstrap.Spin.SpinZ
