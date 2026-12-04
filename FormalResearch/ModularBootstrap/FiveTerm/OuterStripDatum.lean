module

public import FormalResearch.ModularBootstrap.FiveTerm.OuterBridge
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Theta3

/-!
# Minimal outer-phase strip datum (`cts:smooth-env` (3), `ctu:strip` (1)–(3), `ctu:piece4-decay`)

Minimal record `OuterStripDatum` capturing exactly what `OuterDphi`, `OuterS4b`, the `OuterS4a`
consumers, and the upper slice `E0 → E1` require from the outer function `G_outer` and its
continuous odd slit phase `θ_out` normalised at `0`:

* the outer function `Gout` and its slit modulus `Wslit`;
* the strip-variable phase `thetaOutT : ℝ → ℝ`, odd with `thetaOutT 0 = 0`, matching the polar
  phase of `Gout (I * y)` on `(0, 1)` via `y = tanh(π τ / 4)`;
* two positive decay rates `decayRateTau` (in `τ`, with `decayRateTau ≤ π / 2`) and
  `decayRateX` (in `x`, with `decayRateX ≤ 2 * decayRateTau`);
* three derivatives `Θ₁, Θ₂, Θ₃` of `thetaOutT` on `ℝ` with `O(exp (-decayRateTau * τ))`
  decay on `τ ≥ 0`.

Derived objects `D.thetaOut`, `D.thetaOutX`, `D.dphi`, `D.DeltaPhi` and contracts
`OuterS2Of D`, `OuterS4aOf D`, `OuterS4bOf D` agree definitionally with the existing Virasoro
definitions when instantiated at `virasoroOuterStripDatum` (built bottom-up from
`OuterBridge.gout_polar`, `OuterTheta.thetaOutT_zero`/`thetaOutT_neg`, and
`UpperE1Theta3.thetaOutT_data3`, with no import cycle).
-/

@[expose] public section

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real
open FormalResearch.SignUncertainty.CtOuter
open FormalResearch.ModularBootstrap.FiveTerm.StripOuter

namespace FormalResearch.ModularBootstrap.FiveTerm.OuterStrip

/-! ### Minimal outer-phase strip datum -/

/-- Minimal record holding the outer-phase contract shared by `OuterDphi`, `OuterS4b`, the
`OuterS4a` consumers, and the upper slice `E0 → E1` (`cts:smooth-env` (3), `ctu:strip` (1)–(3),
`ctu:piece4-decay`).

Two decay rates are carried explicitly: `decayRateTau` in the strip variable `τ` (`≤ π / 2`) and
`decayRateX` in the physical coordinate `x` (`≤ 2 * decayRateTau`), since `τ(x) = 2 x + O(1)`. -/
structure OuterStripDatum where
  /-- Outer function `G_outer` on the closed half-disc away from singularities. -/
  Gout : ℂ → ℂ
  /-- Slit modulus `W_slit(y) = |G_outer(i y)|` on `y ∈ (0, 1)`. -/
  Wslit : ℝ → ℝ
  /-- Continuous odd slit phase `θ_out` in the strip variable `τ` (`y = tanh(π τ / 4)`). -/
  thetaOutT : ℝ → ℝ
  /-- Positive exponential decay rate in the strip coordinate `τ` (at most `π / 2`). -/
  decayRateTau : ℝ
  /-- Positive exponential decay rate in the physical coordinate `x` (at most `2 * decayRateTau`). -/
  decayRateX : ℝ
  hDecayRateTau_pos : 0 < decayRateTau
  hDecayRateTau_le : decayRateTau ≤ π / 2
  hDecayRateX_pos : 0 < decayRateX
  hDecayRateX_le : decayRateX ≤ 2 * decayRateTau
  /-- Normalisation at `0` (`θ_out(0) = 0`). -/
  thetaOutT_zero : thetaOutT 0 = 0
  /-- Oddness in the strip coordinate (`θ_out(-τ) = -θ_out(τ)`). -/
  thetaOutT_neg : ∀ τ : ℝ, thetaOutT (-τ) = -thetaOutT τ
  /-- Continuous slit-branch polar representation `G_outer(i y) = W_slit(y) exp(i θ_out(y))`. -/
  gout_polar : ∀ y ∈ Ioo (0 : ℝ) 1,
    Gout (Complex.I * (y : ℂ)) =
      (Wslit y : ℂ) * Complex.exp (Complex.I * (thetaOutT (slitTau y) : ℂ))
  /-- Three derivatives of `thetaOutT` on `ℝ` with `O(exp (-decayRateTau * τ))` decay on `τ ≥ 0`. -/
  hThetaDeriv : ∃ C : ℝ, 0 < C ∧ ∃ Θ1 Θ2 Θ3 : ℝ → ℝ,
    (∀ τ : ℝ, HasDerivAt thetaOutT (Θ1 τ) τ) ∧
    (∀ τ : ℝ, HasDerivAt Θ1 (Θ2 τ) τ) ∧
    (∀ τ : ℝ, HasDerivAt Θ2 (Θ3 τ) τ) ∧
    ∀ τ : ℝ, 0 ≤ τ →
      |Θ1 τ| ≤ C * Real.exp (-(decayRateTau * τ)) ∧
      |Θ2 τ| ≤ C * Real.exp (-(decayRateTau * τ)) ∧
      |Θ3 τ| ≤ C * Real.exp (-(decayRateTau * τ))

namespace OuterStripDatum

/-- `θ_out(y)`, `y ∈ (-1, 1)` (`θ_out(y) = arg G_outer(i y)`, continuous, odd, `θ_out(0) = 0`). -/
noncomputable def thetaOut (D : OuterStripDatum) (y : ℝ) : ℝ :=
  D.thetaOutT ((4 / π) * Real.artanh y)

/-- `x ↦ θ_out(y(x))` for `x ≥ ξ_*`. -/
noncomputable def thetaOutX (D : OuterStripDatum) (x : ℝ) : ℝ :=
  D.thetaOutT (tauOfX x)

/-- The slit phase `δφ_δ(x) = -θ_out(y(x)) + ½ (arctan((1 - δ) y(x)) - arctan(y(x)))`. -/
noncomputable def dphi (D : OuterStripDatum) (δ x : ℝ) : ℝ :=
  -D.thetaOutX x + (1 / 2) * (Real.arctan ((1 - δ) * yOfX x) - Real.arctan (yOfX x))

/-- The strip phase potential `ΔΦ_δ(b) = (1 / π) ∫_{ξ_*}^∞ δφ_δ'(y) φ_y(b) dy`. -/
noncomputable def DeltaPhi (D : OuterStripDatum) (δ : ℝ) (b : ℂ) : ℂ :=
  (1 / (π : ℂ)) * ∫ y in Ioi xiStar, ((deriv (D.dphi δ) y : ℝ) : ℂ) * phiY y b

end OuterStripDatum

/-! ### Parametrised strip contracts `OuterS2Of`, `OuterS4aOf`, `OuterS4bOf` -/

/-- Parametrised `OuterS2` (`cts:cauchy-dual` Step 2, `ctu:piece4-decay`) with decay rate
`D.decayRateX` in `x`. -/
def OuterS2Of (D : OuterStripDatum) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ x : ℝ, xiStar < x → x ≤ xiStar + 1 → |D.thetaOutX x| ≤ C * (x - xiStar) ^ ((1 : ℝ) / 2)) ∧
    (∀ x : ℝ, xiStar < x → DifferentiableAt ℝ D.thetaOutX x ∧ DifferentiableAt ℝ (deriv D.thetaOutX) x) ∧
    (∀ x : ℝ, xiStar < x →
      |deriv D.thetaOutX x| ≤ C * (min (x - xiStar) 1) ^ (-(1 : ℝ) / 2) * Real.exp (-(D.decayRateX * x))) ∧
    (∀ x : ℝ, xiStar < x →
      |deriv (deriv D.thetaOutX) x| ≤ C * (min (x - xiStar) 1) ^ (-(3 : ℝ) / 2) * Real.exp (-(D.decayRateX * x))) ∧
    ∃ L : ℝ, ∀ x : ℝ, xiStar < x → |D.thetaOutX x - L| ≤ C * Real.exp (-(D.decayRateX * x))

/-- Parametrised `OuterS4a` (`cts:smooth-env` (3), `ctu:piece4-decay`) with decay rate
`D.decayRateX` in `x`. -/
def OuterS4aOf (D : OuterStripDatum) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ x : ℝ, xiStar < x →
    |deriv (D.dphi δ) x| ≤ C * (min (x - xiStar) 1) ^ (-(1 : ℝ) / 2) * Real.exp (-(D.decayRateX * x)) ∧
    |deriv (deriv (D.dphi δ)) x| ≤ C * (min (x - xiStar) 1) ^ (-(3 : ℝ) / 2) * Real.exp (-(D.decayRateX * x))

/-- Parametrised `OuterS4b` (`cts:smooth-env` (3), potential) for `D.DeltaPhi`. -/
def OuterS4bOf (D : OuterStripDatum) : Prop :=
  ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 < 1 / 4 ∧ etaDelta δ0 < 1 / 16 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ < δ0 →
      DifferentiableOn ℂ (D.DeltaPhi δ) (bandUpper (1 / 4)) ∧
      (∀ v : ℝ, (D.DeltaPhi δ ((v : ℂ) + Complex.I / 2)).re = 0) ∧
      (∀ b ∈ bandUpper (1 / 4),
        ‖D.DeltaPhi δ b‖ ≤ C ∧ ‖deriv (D.DeltaPhi δ) b‖ ≤ C ∧ ‖deriv (deriv (D.DeltaPhi δ)) b‖ ≤ C)

/-! ### Generic rate-conversion and phase consequences -/

/-- Rate conversion `exp (-α_τ τ(x)) ≤ 3 exp (-α_x x)` for any positive rates satisfying
`α_τ ≤ π / 2` and `α_x ≤ 2 α_τ` (generalises `OuterX.exp_tau_le`). -/
lemma exp_tau_le_of_rate {ατ αx : ℝ} (hατ_le : ατ ≤ π / 2) (hαx_pos : 0 < αx)
    (hαx_le : αx ≤ 2 * ατ) {x : ℝ} (hx : xiStar < x) :
    Real.exp (-(ατ * tauOfX x)) ≤ 3 * Real.exp (-(αx * x)) := by
  have h := xT_le (tauOfX x)
  have hτ0 := tauOfX_nonneg hx
  rw [xT_tauOfX hx, abs_of_nonneg hτ0] at h
  have hpi := Real.pi_pos
  have hαx_pi : αx / π ≤ 1 := (div_le_one hpi).mpr (by linarith)
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h1 : αx * x ≤ αx * (Real.log 3 / π + tauOfX x / 2) :=
    mul_le_mul_of_nonneg_left h hαx_pos.le
  have h2 : αx * (Real.log 3 / π) ≤ Real.log 3 := by
    have : αx * (Real.log 3 / π) = (αx / π) * Real.log 3 := by ring
    rw [this]
    nlinarith
  have h3 : αx * (tauOfX x / 2) ≤ ατ * tauOfX x := by nlinarith
  have h4 : αx * x ≤ Real.log 3 + ατ * tauOfX x := by linarith
  calc Real.exp (-(ατ * tauOfX x))
      = Real.exp (-(αx * x)) * Real.exp (αx * x - ατ * tauOfX x) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(αx * x)) * 3 := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        calc Real.exp (αx * x - ατ * tauOfX x) ≤ Real.exp (Real.log 3) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = 3 := Real.exp_log (by norm_num)
    _ = 3 * Real.exp (-(αx * x)) := by ring

/-- A `C¹` function whose derivative is `O(exp (-α τ))` (`α > 0`) on `[0, ∞)` converges
exponentially to a finite limit (generalises `OuterTheta.exists_limit_of_decay`). -/
lemma exists_limit_of_decay_rate {α : ℝ} (hα : 0 < α) {f f' : ℝ → ℝ}
    (hd : ∀ τ, HasDerivAt f (f' τ) τ) {C : ℝ}
    (hC : ∀ τ : ℝ, 0 ≤ τ → |f' τ| ≤ C * Real.exp (-(α * τ))) :
    ∃ L : ℝ, ∀ τ : ℝ, 0 ≤ τ → |f τ - L| ≤ C / α * Real.exp (-(α * τ)) := by
  have hC0 : 0 ≤ C := by
    have := hC 0 le_rfl
    simp at this
    exact (abs_nonneg _).trans this
  set c : ℝ := C / α with hc
  have hc0 : 0 ≤ c := div_nonneg hC0 hα.le
  have hE : ∀ τ : ℝ, HasDerivAt (fun τ => Real.exp (-(α * τ))) (-α * Real.exp (-(α * τ))) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => -(α * τ)) (-α) τ :=
      (((hasDerivAt_id τ).const_mul α).neg).congr_deriv (by simp)
    exact h1.exp.congr_deriv (by ring)
  have hcα : c * α = C := div_mul_cancel₀ C hα.ne'
  set u : ℝ → ℝ := fun τ => f τ + c * Real.exp (-(α * τ)) with hu
  set v : ℝ → ℝ := fun τ => f τ - c * Real.exp (-(α * τ)) with hv
  have hu' : ∀ τ, HasDerivAt u (f' τ + c * (-α * Real.exp (-(α * τ)))) τ :=
    fun τ => (hd τ).add ((hE τ).const_mul c)
  have hv' : ∀ τ, HasDerivAt v (f' τ - c * (-α * Real.exp (-(α * τ)))) τ :=
    fun τ => (hd τ).sub ((hE τ).const_mul c)
  have hanti : AntitoneOn u (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun τ _ => (hu' τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hu' τ).differentiableAt.differentiableWithinAt) (fun τ hτ => ?_)
    rw [(hu' τ).deriv]
    have hτ0 : 0 ≤ τ := le_of_lt (by simpa using hτ)
    have h2 := (abs_le.mp (hC τ hτ0)).2
    have : c * (-α * Real.exp (-(α * τ))) = -(C * Real.exp (-(α * τ))) := by rw [← hcα]; ring
    rw [this]; linarith
  have hmono : MonotoneOn v (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun τ _ => (hv' τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hv' τ).differentiableAt.differentiableWithinAt) (fun τ hτ => ?_)
    rw [(hv' τ).deriv]
    have hτ0 : 0 ≤ τ := le_of_lt (by simpa using hτ)
    have h2 := (abs_le.mp (hC τ hτ0)).1
    have : c * (-α * Real.exp (-(α * τ))) = -(C * Real.exp (-(α * τ))) := by rw [← hcα]; ring
    rw [this]; linarith
  have hvu : ∀ τ, v τ ≤ u τ := fun τ => by
    simp only [hu, hv]; nlinarith [mul_nonneg hc0 (Real.exp_pos (-(α * τ))).le]
  have hbdd : BddAbove (v '' Ici 0) := by
    refine ⟨u 0, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    exact (hvu τ).trans (hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) hτ hτ)
  refine ⟨sSup (v '' Ici 0), fun τ hτ => ?_⟩
  have hne : (v '' Ici 0).Nonempty := ⟨v 0, 0, le_rfl, rfl⟩
  have h1 : v τ ≤ sSup (v '' Ici 0) := le_csSup hbdd ⟨τ, hτ, rfl⟩
  have h2 : sSup (v '' Ici 0) ≤ u τ := by
    refine csSup_le hne ?_
    rintro _ ⟨τ', hτ', rfl⟩
    rcases le_total τ' τ with h | h
    · exact (hmono hτ' hτ h).trans (hvu τ)
    · exact (hvu τ').trans (hanti hτ hτ' h)
  rw [abs_le]
  simp only [hu, hv] at h1 h2
  constructor <;> linarith

lemma OuterStripDatum.continuous_thetaOutT (D : OuterStripDatum) : Continuous D.thetaOutT := by
  obtain ⟨_, _, Θ1, _, _, hd1, -⟩ := D.hThetaDeriv
  exact continuous_iff_continuousAt.mpr fun τ => (hd1 τ).continuousAt

/-- Soft properties of the continuous slit branch `D.thetaOut`: vanishes at `0`, odd, and
continuous on `(-1, 1)`. -/
theorem OuterStripDatum.thetaOut_soft (D : OuterStripDatum) :
    D.thetaOut 0 = 0 ∧ (∀ y, D.thetaOut (-y) = -D.thetaOut y) ∧
      ContinuousOn D.thetaOut (Ioo (-1 : ℝ) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold OuterStripDatum.thetaOut
    rw [Real.artanh_zero, mul_zero]
    exact D.thetaOutT_zero
  · intro y
    unfold OuterStripDatum.thetaOut
    have hodd : Real.artanh (-y) = -Real.artanh y := by
      by_cases hy : y ∈ Ioo (-1 : ℝ) 1
      · have h1 : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        rw [Real.artanh_eq_half_log h1, Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩]
        have : (1 + -y) / (1 - -y) = ((1 + y) / (1 - y))⁻¹ := by rw [inv_div]; ring_nf
        rw [this, Real.log_inv]; ring
      · have h0 : Real.artanh y = 0 := by
          rw [Real.artanh_eq_zero_iff]
          simp only [mem_Ioo, not_and_or, not_lt] at hy
          rcases hy with h | h
          · left; exact h
          · right; right; exact h
        have h0' : Real.artanh (-y) = 0 := by
          rw [Real.artanh_eq_zero_iff]
          simp only [mem_Ioo, not_and_or, not_lt] at hy
          rcases hy with h | h
          · right; right; linarith
          · left; linarith
        rw [h0, h0']; simp
    rw [hodd, mul_neg]
    exact D.thetaOutT_neg _
  · have hcont_artanh : ContinuousOn Real.artanh (Ioo (-1 : ℝ) 1) := by
      intro x hx
      have h1 : 0 < 1 - x := by linarith [hx.2]
      have h2 : 0 < (1 + x) / (1 - x) := div_pos (by linarith [hx.1]) h1
      unfold Real.artanh
      exact ((continuousAt_const.add continuousAt_id |>.div (continuousAt_const.sub continuousAt_id)
        h1.ne').sqrt.log (Real.sqrt_pos.mpr h2).ne').continuousWithinAt
    exact D.continuous_thetaOutT.comp_continuousOn (hcont_artanh.const_smul (4 / π))

/-- Strip-variable phase data (derivatives of orders 1 and 2 plus exponential approach to a limit)
derived from `D : OuterStripDatum` (generalises `OuterTheta.thetaOutT_data`). -/
theorem OuterStripDatum.thetaOutT_data (D : OuterStripDatum) :
    ∃ C : ℝ, 0 < C ∧ ∃ Θ1 Θ2 : ℝ → ℝ,
      (∀ τ, HasDerivAt D.thetaOutT (Θ1 τ) τ) ∧ (∀ τ, HasDerivAt Θ1 (Θ2 τ) τ) ∧
      (∀ τ : ℝ, 0 ≤ τ →
        |Θ1 τ| ≤ C * Real.exp (-(D.decayRateTau * τ)) ∧
        |Θ2 τ| ≤ C * Real.exp (-(D.decayRateTau * τ))) ∧
      D.thetaOutT 0 = 0 ∧ (∀ τ, D.thetaOutT (-τ) = -D.thetaOutT τ) ∧
      ∃ L : ℝ, ∀ τ : ℝ, 0 ≤ τ → |D.thetaOutT τ - L| ≤ C * Real.exp (-(D.decayRateTau * τ)) := by
  obtain ⟨K, hKpos, Θ1, Θ2, _, hd1, hd2, _, hb⟩ := D.hThetaDeriv
  obtain ⟨L, hL⟩ := exists_limit_of_decay_rate D.hDecayRateTau_pos hd1 (fun τ hτ => (hb τ hτ).1)
  have hα := D.hDecayRateTau_pos
  refine ⟨K + K / D.decayRateTau, by positivity, Θ1, Θ2, hd1, hd2, fun τ hτ => ⟨?_, ?_⟩,
    D.thetaOutT_zero, D.thetaOutT_neg, L, fun τ hτ => ?_⟩
  · have hE := (Real.exp_pos (-(D.decayRateTau * τ))).le
    have := (hb τ hτ).1
    nlinarith [mul_nonneg (div_nonneg hKpos.le hα.le) hE]
  · have hE := (Real.exp_pos (-(D.decayRateTau * τ))).le
    have := (hb τ hτ).2.1
    nlinarith [mul_nonneg (div_nonneg hKpos.le hα.le) hE]
  · have hE := (Real.exp_pos (-(D.decayRateTau * τ))).le
    have := hL τ hτ
    nlinarith [mul_nonneg hKpos.le hE]

/-- Parametrised `OuterS2` (`cts:cauchy-dual` Step 2, `ctu:piece4-decay`) for any
`D : OuterStripDatum`. -/
theorem outerS2Of (D : OuterStripDatum) : OuterS2Of D := by
  obtain ⟨C, hCpos, Θ1, Θ2, hd1, hd2, hb, h0, -, L, hL⟩ := D.thetaOutT_data
  have hKA := KA_pos
  have hKB := KB_pos
  have hpi := Real.pi_pos
  have hατ := D.hDecayRateTau_pos
  have hexpb : ∀ τ : ℝ, 0 ≤ τ → Real.exp (-(D.decayRateTau * τ)) ≤ 1 := fun τ hτ =>
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hb1 : ∀ τ : ℝ, 0 ≤ τ → |Θ1 τ| ≤ C := fun τ hτ =>
    (hb τ hτ).1.trans (by nlinarith [hexpb τ hτ])
  set Ds := √(C1c * π * (S1c + 1)) with hDs
  have hDs0 : 0 ≤ Ds := Real.sqrt_nonneg _
  have hth : ∀ y, xiStar < y → HasDerivAt D.thetaOutX (Θ1 (tauOfX y) * tx y) y := fun y hy =>
    (hd1 (tauOfX y)).scomp y (hasDerivAt_tauOfX hy) |>.congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hth' : ∀ y, xiStar < y → HasDerivAt (deriv D.thetaOutX)
      (Θ2 (tauOfX y) * tx y ^ 2 + Θ1 (tauOfX y) * txx y) y := by
    intro y hy
    have hev' : ∀ᶠ w in 𝓝 y, xiStar < w := Ioi_mem_nhds hy
    have heq : deriv D.thetaOutX =ᶠ[𝓝 y] fun w => Θ1 (tauOfX w) * tx w :=
      hev'.mono fun w hw => (hth w hw).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have h1 : HasDerivAt (fun w => Θ1 (tauOfX w)) (Θ2 (tauOfX y) * tx y) y :=
      (hd2 (tauOfX y)).scomp y (hasDerivAt_tauOfX hy) |>.congr_deriv (by simp [smul_eq_mul, mul_comm])
    exact (h1.mul (hasDerivAt_tx hy)).congr_deriv (by ring)
  have habs : ∀ τ : ℝ, 0 ≤ τ → |D.thetaOutT τ| ≤ C * τ := fun τ hτ => by
    have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le (f := D.thetaOutT) (C := C)
      (fun y _ => (hd1 y).differentiableAt) (fun y hy => by
        rw [(hd1 y).deriv, Real.norm_eq_abs]; exact hb1 y hy)
      (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show τ ∈ Ici (0 : ℝ) from hτ)
    rwa [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ] at h
  refine ⟨C * (√2 * Ds / π) + 3 * C * KA + 3 * C * (KA ^ 2 + KB) + 3 * C + 1, by positivity,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hr
    have hτ0 := tauOfX_nonneg hx
    have h1 := habs _ hτ0
    have h2 := tauOfX_le hx
    have h3 := Dx_le_sqrt hx (by linarith)
    have hsq : (x - xiStar) ^ ((1 : ℝ) / 2) = √(x - xiStar) := by
      rw [Real.sqrt_eq_rpow]
    rw [hsq]
    show |D.thetaOutT (tauOfX x)| ≤ _
    have h4 : tauOfX x ≤ √2 * Ds / π * √(x - xiStar) := by
      calc tauOfX x ≤ √2 * Dx x / π := h2
        _ ≤ √2 * (Ds * √(x - xiStar)) / π := by
            apply div_le_div_of_nonneg_right _ hpi.le
            exact mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = _ := by ring
    have hsq0 : 0 ≤ √(x - xiStar) := Real.sqrt_nonneg _
    calc |D.thetaOutT (tauOfX x)| ≤ C * tauOfX x := h1
      _ ≤ C * (√2 * Ds / π * √(x - xiStar)) := mul_le_mul_of_nonneg_left h4 hCpos.le
      _ = C * (√2 * Ds / π) * √(x - xiStar) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hsq0
        have : 0 ≤ 3 * C * KA := by positivity
        have : 0 ≤ 3 * C * (KA ^ 2 + KB) := by positivity
        linarith
  · intro x hx
    exact ⟨(hth x hx).differentiableAt, (hth' x hx).differentiableAt⟩
  · intro x hx
    have hr0 : 0 < x - xiStar := sub_pos.mpr hx
    have hm : 0 < min (x - xiStar) 1 := lt_min hr0 one_pos
    have hτ0 := tauOfX_nonneg hx
    rw [(hth x hx).deriv, rpow_neg_half _ hm, abs_mul]
    have h1 := (hb _ hτ0).1
    have h2 := exp_tau_le_of_rate D.hDecayRateTau_le D.hDecayRateX_pos D.hDecayRateX_le hx
    have h3 := tx_le hx
    have h4 := tx_nonneg hx
    rw [abs_of_nonneg h4]
    have hsm : 0 < √(min (x - xiStar) 1) := Real.sqrt_pos.mpr hm
    have hE := Real.exp_pos (-(D.decayRateX * x))
    calc |Θ1 (tauOfX x)| * tx x
        ≤ (C * (3 * Real.exp (-(D.decayRateX * x)))) * (KA / √(min (x - xiStar) 1)) :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 hCpos.le)) h3 h4 (by positivity)
      _ = 3 * C * KA * (1 / √(min (x - xiStar) 1)) * Real.exp (-(D.decayRateX * x)) := by ring
      _ ≤ _ := by
        have : 0 ≤ 1 / √(min (x - xiStar) 1) * Real.exp (-(D.decayRateX * x)) := by positivity
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * C * KA) this,
          mul_nonneg (by positivity : (0 : ℝ) ≤ C * (√2 * Ds / π) + 3 * C * (KA ^ 2 + KB) + 3 * C + 1) this]
  · intro x hx
    have hr0 : 0 < x - xiStar := sub_pos.mpr hx
    have hm : 0 < min (x - xiStar) 1 := lt_min hr0 one_pos
    have hm1 : min (x - xiStar) 1 ≤ 1 := min_le_right _ _
    have hτ0 := tauOfX_nonneg hx
    rw [(hth' x hx).deriv, rpow_neg_three_half _ hm]
    have hbb := hb _ hτ0
    have h2 := exp_tau_le_of_rate D.hDecayRateTau_le D.hDecayRateX_pos D.hDecayRateX_le hx
    have h3 := tx_le hx
    have h4 := tx_nonneg hx
    have h5 := abs_txx_le hx
    set m := min (x - xiStar) 1 with hmdef
    have hsm : 0 < √m := Real.sqrt_pos.mpr hm
    have hsm1 : √m ≤ 1 := by rw [Real.sqrt_le_one]; exact hm1
    have hE := Real.exp_pos (-(D.decayRateX * x))
    have hCe : C * Real.exp (-(D.decayRateTau * tauOfX x)) ≤ C * (3 * Real.exp (-(D.decayRateX * x))) :=
      mul_le_mul_of_nonneg_left h2 hCpos.le
    have htx2 : tx x ^ 2 ≤ KA ^ 2 / (m * √m) := by
      have : tx x ^ 2 ≤ (KA / √m) ^ 2 := pow_le_pow_left₀ h4 h3 2
      refine this.trans ?_
      rw [div_pow, Real.sq_sqrt hm.le, div_le_div_iff₀ hm (by positivity)]
      have : 0 ≤ KA ^ 2 * m := by positivity
      nlinarith
    have hA : |Θ2 (tauOfX x) * tx x ^ 2| ≤ (C * (3 * Real.exp (-(D.decayRateX * x)))) * (KA ^ 2 / (m * √m)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ tx x ^ 2)]
      exact mul_le_mul (hbb.2.trans hCe) htx2 (by positivity) (by positivity)
    have hB : |Θ1 (tauOfX x) * txx x| ≤ (C * (3 * Real.exp (-(D.decayRateX * x)))) * (KB / (m * √m)) := by
      rw [abs_mul]
      exact mul_le_mul (hbb.1.trans hCe) h5 (abs_nonneg _) (by positivity)
    have hsum := (abs_add_le _ _).trans (add_le_add hA hB)
    refine hsum.trans ?_
    have hq : 0 ≤ 1 / (m * √m) * Real.exp (-(D.decayRateX * x)) := by positivity
    have e : (C * (3 * Real.exp (-(D.decayRateX * x)))) * (KA ^ 2 / (m * √m)) +
        (C * (3 * Real.exp (-(D.decayRateX * x)))) * (KB / (m * √m)) =
        3 * C * (KA ^ 2 + KB) * (1 / (m * √m) * Real.exp (-(D.decayRateX * x))) := by ring
    rw [e]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * C * (KA ^ 2 + KB)) hq,
      mul_nonneg (by positivity : (0 : ℝ) ≤ C * (√2 * Ds / π) + 3 * C * KA + 3 * C + 1) hq]
  · refine ⟨L, fun x hx => ?_⟩
    have hτ0 := tauOfX_nonneg hx
    have h1 := hL _ hτ0
    have h2 := exp_tau_le_of_rate D.hDecayRateTau_le D.hDecayRateX_pos D.hDecayRateX_le hx
    show |D.thetaOutT (tauOfX x) - L| ≤ _
    have hE := Real.exp_pos (-(D.decayRateX * x))
    have hCe : C * Real.exp (-(D.decayRateTau * tauOfX x)) ≤ C * (3 * Real.exp (-(D.decayRateX * x))) :=
      mul_le_mul_of_nonneg_left h2 hCpos.le
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ C * (√2 * Ds / π) + 3 * C * KA + 3 * C * (KA ^ 2 + KB) + 1) hE.le]

/-! ### Virasoro instance (bottom-up, no import cycle) -/

/-- The Virasoro `OuterStripDatum` (`w = 1`, `Q(q) = (1 - q)²`), with exact decay rates
`decayRateTau = π / 2` and `decayRateX = π`. Built bottom-up from `OuterBridge.gout_polar`,
`OuterTheta.thetaOutT_zero`/`thetaOutT_neg`, and `UpperE1Theta3.thetaOutT_data3`. -/
noncomputable def virasoroOuterStripDatum : OuterStripDatum where
  Gout := Gout
  Wslit := Wslit
  thetaOutT := thetaOutT
  decayRateTau := π / 2
  decayRateX := π
  hDecayRateTau_pos := by positivity
  hDecayRateTau_le := le_rfl
  hDecayRateX_pos := Real.pi_pos
  hDecayRateX_le := by ring_nf; exact le_rfl
  thetaOutT_zero := thetaOutT_zero
  thetaOutT_neg := thetaOutT_neg
  gout_polar := fun _ hy => gout_polar hy
  hThetaDeriv := thetaOutT_data3

lemma virasoroOuterStripDatum_thetaOut : virasoroOuterStripDatum.thetaOut = thetaOut := rfl
lemma virasoroOuterStripDatum_thetaOutX : virasoroOuterStripDatum.thetaOutX = thetaOutX := rfl
lemma virasoroOuterStripDatum_dphi : virasoroOuterStripDatum.dphi = dphi := rfl
lemma virasoroOuterStripDatum_DeltaPhi : virasoroOuterStripDatum.DeltaPhi = DeltaPhi := rfl
lemma OuterS2Of_virasoro : OuterS2Of virasoroOuterStripDatum = OuterS2 := rfl
lemma OuterS4aOf_virasoro : OuterS4aOf virasoroOuterStripDatum = OuterS4a := rfl
lemma OuterS4bOf_virasoro : OuterS4bOf virasoroOuterStripDatum = OuterS4b := rfl

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.virasoroOuterStripDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms virasoroOuterStripDatum

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.OuterStrip.outerS2Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerS2Of

end FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
