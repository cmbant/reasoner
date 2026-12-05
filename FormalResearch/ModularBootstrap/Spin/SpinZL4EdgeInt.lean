module

public import FormalResearch.ModularBootstrap.Spin.SpinZL4EdgeLoss

/-!
# SPIN-Z Part L (L7c): the closed form of `tanh(π u_0)` and the K.4(3) edge constant

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Theorem L.4 case (b)(iii), the
`K.4`(3) edge loss.  The paper quotes `(2/π)∫_0^1 tanh(π u_0(s)) ds = (4 - 2√2)/π < 0.38`.

## What is proved here

* `tanh_pi_edgeU0_eq`: for `0 ≤ s < 1`, `tanh(π u_0(s)) = √2 s / √(1 + s²)` (since
  `sinh(π u_0) = √2 s/√(1-s²)`).  At `s = 1` the Lean value `u_0(1) = 0` differs (a null set).
* `integral_tanh_pi_edgeU0`: `∫_0^1 tanh(π u_0(s)) ds = 2 - √2`, so `(2/π)∫ = (4-2√2)/π`
  (`edge_loss_k4c.2` gives `< 0.38`).
* `intervalIntegrable_envelope`: the integrand `lEdgeC·W·tanh(π u_0)` is interval integrable from
  `W` being a.e. strongly measurable on `(0,1]` and the pointwise bound `lEdgeC·W ≤ M`.  No continuity of
  `W` is needed; `aestronglyMeasurable_of_continuousOn` gives the measurability when `W` is continuous.
* `edgeLoss_K43_inG`: the K.4(3) edge loss.  The hypothesis `hY` of `edgeLoss_envelope_inG` is
  **derived** from the pointwise bounds `W ≤ 0.925`, `W/√Δ ≤ 9.25` (the paper's "common bounds"), using
  `lEdgeC·W = 4W + (4/3)(W/√Δ)`, so `Y = 0.38(4·0.925 + (4/3)·9.25)`.

## Named inputs

The Bromwich data `Rv, ρ, θ, W, shift` and their envelope bounds, the pointwise paper bounds
`W ≤ 0.925` and `W/√Δ ≤ 9.25` on `[0,1]`, the measurability of `W` (or its continuity on `[0,1]`), and
`hInt` (integrability in `s` of the edge integrand; the measurability of the supremum over the
Bromwich family is not formalised).
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `tanh(π u_0(s)) = √2 s/√(1+s²)` for `0 ≤ s < 1`. -/
lemma tanh_pi_edgeU0_eq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Real.tanh (π * edgeU0 s) = √2 * s / √(1 + s ^ 2) := by
  have hsinh : Real.sinh (π * edgeU0 s) = √2 * s / √(1 - s ^ 2) := by
    have h : π * edgeU0 s = Real.arsinh (√2 * s / √(1 - s ^ 2)) := by
      unfold edgeU0; exact edgePi_mul_div _
    rw [h, Real.sinh_arsinh]
  have hq : 0 < 1 - s ^ 2 := by nlinarith
  have ha : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 hq
  have hb : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hkey : 1 + (√2 * s / √(1 - s ^ 2)) ^ 2 = (√(1 + s ^ 2) / √(1 - s ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sq_sqrt hq.le, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [tanh_eq_sinh_div_sqrt, hsinh, hkey, Real.sqrt_sq (div_nonneg hb.le ha.le)]
  field_simp

lemma tanh_pi_edgeU0_nonneg {s : ℝ} (hs0 : 0 ≤ s) : 0 ≤ Real.tanh (π * edgeU0 s) := by
  rw [tanh_eq_sinh_div_sqrt]
  exact div_nonneg (sinh_pi_edgeU0_nonneg hs0) (Real.sqrt_nonneg _)

/-- Almost everywhere on `(0,1]` the closed form holds (the single point `s = 1` is null). -/
lemma tanh_pi_edgeU0_ae :
    ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.uIoc (0 : ℝ) 1 →
      Real.tanh (π * edgeU0 s) = √2 * s / √(1 + s ^ 2) := by
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s hs1 hsI
  rw [uIoc_of_le zero_le_one] at hsI
  exact tanh_pi_edgeU0_eq hsI.1.le (lt_of_le_of_ne hsI.2 hs1)

lemma continuous_sqrt_two_mul_div :
    Continuous fun s : ℝ => √2 * s / √(1 + s ^ 2) := by
  refine Continuous.div (continuous_const.mul continuous_id)
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))) ?_
  intro s
  exact (Real.sqrt_pos.2 (by positivity)).ne'

/-- `∫_0^1 √2 s/√(1+s²) ds = 2 - √2`. -/
lemma integral_sqrt_two_mul_div :
    ∫ s in (0 : ℝ)..1, √2 * s / √(1 + s ^ 2) = 2 - √2 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => √2 * √(1 + s ^ 2)) (√2 * x / √(1 + x ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * x) x := by
      have := (hasDerivAt_pow 2 x).const_add 1
      convert this using 1
      norm_num
    have h2 := (h1.sqrt (by positivity)).const_mul (√2)
    convert h2 using 1
    have hx : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_sqrt_two_mul_div.intervalIntegrable 0 1)]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  norm_num [h2]

/-- `∫_0^1 tanh(π u_0(s)) ds = 2 - √2` (the paper's `(2/π)∫ tanh(πu_0) = (4-2√2)/π`). -/
lemma integral_tanh_pi_edgeU0 :
    ∫ s in (0 : ℝ)..1, Real.tanh (π * edgeU0 s) = 2 - √2 := by
  rw [intervalIntegral.integral_congr_ae tanh_pi_edgeU0_ae, integral_sqrt_two_mul_div]

lemma intervalIntegrable_tanh_pi_edgeU0 :
    IntervalIntegrable (fun s => Real.tanh (π * edgeU0 s)) volume 0 1 := by
  refine (continuous_sqrt_two_mul_div.intervalIntegrable 0 1).congr_ae ?_
  exact ((ae_restrict_iff' measurableSet_uIoc).2 tanh_pi_edgeU0_ae).mono fun x hx => hx.symm

/-- `W` is a.e. strongly measurable on `(0,1]` when it is continuous on `[0,1]`. -/
lemma aestronglyMeasurable_of_continuousOn {W : ℝ → ℝ} (hWc : ContinuousOn W (Icc 0 1)) :
    AEStronglyMeasurable W (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
  rw [uIoc_of_le zero_le_one]
  exact (hWc.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self

/-- The envelope integrand `lEdgeC·W·tanh(π u_0)` is interval integrable, given `W` a.e. strongly
measurable on `(0,1]` and `0 ≤ W`, `lEdgeC·W ≤ M` on `[0,1]`.  Derived from the closed form of
`tanh(π u_0)`; no continuity of `W` is assumed. -/
lemma intervalIntegrable_envelope {Δ M : ℝ} {W : ℝ → ℝ} (hΔ : 0 < Δ)
    (hWm : AEStronglyMeasurable W (volume.restrict (Set.uIoc (0 : ℝ) 1)))
    (hWb : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ W s ∧ lEdgeC Δ * W s ≤ M) :
    IntervalIntegrable (fun s => lEdgeC Δ * W s * Real.tanh (π * edgeU0 s)) volume 0 1 := by
  have hC : 0 < lEdgeC Δ := by
    unfold lEdgeC
    have : 0 ≤ 4 / (3 * √Δ) := by positivity
    linarith
  refine (intervalIntegrable_tanh_pi_edgeU0.const_mul M).mono_fun ?_ ?_
  · rw [uIoc_of_le zero_le_one] at hWm ⊢
    exact ((hWm.const_mul (lEdgeC Δ)).mul intervalIntegrable_tanh_pi_edgeU0.1.aestronglyMeasurable)
  · rw [uIoc_of_le zero_le_one]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_)
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    obtain ⟨hW0, hWM⟩ := hWb s hs'
    have hT0 := tanh_pi_edgeU0_nonneg hs'.1
    have hCW : 0 ≤ lEdgeC Δ * W s := mul_nonneg hC.le hW0
    have hM0 : 0 ≤ M := le_trans hCW hWM
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hCW hT0),
      abs_of_nonneg (mul_nonneg hM0 hT0)]
    exact mul_le_mul_of_nonneg_right hWM hT0

/-- **K.4(3) edge loss** (`spinnotes:L4`(b)(iii)): with the paper's common bounds `W ≤ 0.925`,
`W/√Δ ≤ 9.25` on `[0,1]` (for `Δ ∈ (0, 0.072]`), the edge functional has loss constant
`Y/8`, `Y = 0.38 (4·0.925 + (4/3)·9.25)`; the constant `hY` of `edgeLoss_envelope_inG` is derived,
not assumed.  `Y/8 < 9/10` is `edge_lam_K43`. -/
theorem edgeLoss_K43_inG {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) {ι : Type*}
    {Rv : ℝ → ι → ℝ} {ρ θ : ι → ℝ} {W shift : ℝ → ℝ}
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ W s)
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, Rv s i ≤ W s)
    (hρ : ∀ i, 0 ≤ ρ i)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∃ i, ρ i = 0 ∧ -W s ≤ Rv s i)
    (hW1 : ∀ s ∈ Icc (0 : ℝ) 1, W s ≤ 0.925)
    (hW2 : ∀ s ∈ Icc (0 : ℝ) 1, W s / √Δ ≤ 9.25)
    (hWm : AEStronglyMeasurable W (volume.restrict (Set.uIoc (0 : ℝ) 1)))
    (hInt : ∀ κ ∈ Icc kLo kappaStar,
      IntervalIntegrable (fun s => edgeIntegrand Δ Rv ρ θ W shift κ s) volume 0 1) :
    EdgeLossInG (edgeLossFun Δ Rv ρ θ W shift) (boxWeightInt Δ)
      (0.38 * (4 * 0.925 + 4 / 3 * 9.25) / 8) := by
  have hC : ∀ s ∈ Icc (0 : ℝ) 1, lEdgeC Δ * W s = 4 * W s + 4 / 3 * (W s / √Δ) := by
    intro s _
    have hs : √Δ ≠ 0 := (Real.sqrt_pos.2 hΔ).ne'
    unfold lEdgeC
    field_simp
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, lEdgeC Δ * W s ≤ 4 * 0.925 + 4 / 3 * 9.25 := by
    intro s hs
    rw [hC s hs]
    linarith [hW1 s hs, hW2 s hs]
  have hWb : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ W s ∧ lEdgeC Δ * W s ≤ 4 * 0.925 + 4 / 3 * 9.25 :=
    fun s hs => ⟨hW s hs, hpt s hs⟩
  have hWint := intervalIntegrable_envelope hΔ hWm hWb
  have hY : 2 / π * ∫ s in (0 : ℝ)..1, lEdgeC Δ * W s * Real.tanh (π * edgeU0 s) ≤
      0.38 * (4 * 0.925 + 4 / 3 * 9.25) := by
    have hmono : ∫ s in (0 : ℝ)..1, lEdgeC Δ * W s * Real.tanh (π * edgeU0 s) ≤
        ∫ s in (0 : ℝ)..1, (4 * 0.925 + 4 / 3 * 9.25) * Real.tanh (π * edgeU0 s) := by
      refine intervalIntegral.integral_mono_on zero_le_one hWint
        (intervalIntegrable_tanh_pi_edgeU0.const_mul _) ?_
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := hs
      exact mul_le_mul_of_nonneg_right (hpt s hs') (tanh_pi_edgeU0_nonneg hs'.1)
    rw [intervalIntegral.integral_const_mul, integral_tanh_pi_edgeU0] at hmono
    have hk := edge_loss_k4c.2
    have hMpos : (0 : ℝ) ≤ 4 * 0.925 + 4 / 3 * 9.25 := by norm_num
    have hpi : (2 / π) * ((4 * 0.925 + 4 / 3 * 9.25) * (2 - √2)) =
        (4 * 0.925 + 4 / 3 * 9.25) * ((4 - 2 * √2) / π) := by
      field_simp
      ring
    calc 2 / π * ∫ s in (0 : ℝ)..1, lEdgeC Δ * W s * Real.tanh (π * edgeU0 s)
        ≤ 2 / π * ((4 * 0.925 + 4 / 3 * 9.25) * (2 - √2)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = (4 * 0.925 + 4 / 3 * 9.25) * ((4 - 2 * √2) / π) := hpi
      _ ≤ (4 * 0.925 + 4 / 3 * 9.25) * 0.38 := mul_le_mul_of_nonneg_left hk.le hMpos
      _ = 0.38 * (4 * 0.925 + 4 / 3 * 9.25) := by ring
  exact edgeLoss_envelope_inG hΔ hΔ1 hW hR hρ h0 hWint hInt hY

/-- The K.4(3) edge loss with the measurability of `W` replaced by continuity of `W` on `[0,1]`. -/
theorem edgeLoss_K43_inG_of_continuousOn {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 0.072) {ι : Type*}
    {Rv : ℝ → ι → ℝ} {ρ θ : ι → ℝ} {W shift : ℝ → ℝ}
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ W s)
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, Rv s i ≤ W s)
    (hρ : ∀ i, 0 ≤ ρ i)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∃ i, ρ i = 0 ∧ -W s ≤ Rv s i)
    (hW1 : ∀ s ∈ Icc (0 : ℝ) 1, W s ≤ 0.925)
    (hW2 : ∀ s ∈ Icc (0 : ℝ) 1, W s / √Δ ≤ 9.25)
    (hWc : ContinuousOn W (Icc 0 1))
    (hInt : ∀ κ ∈ Icc kLo kappaStar,
      IntervalIntegrable (fun s => edgeIntegrand Δ Rv ρ θ W shift κ s) volume 0 1) :
    EdgeLossInG (edgeLossFun Δ Rv ρ θ W shift) (boxWeightInt Δ)
      (0.38 * (4 * 0.925 + 4 / 3 * 9.25) / 8) :=
  edgeLoss_K43_inG hΔ hΔ1 hW hR hρ h0 hW1 hW2 (aestronglyMeasurable_of_continuousOn hWc) hInt

/-! ### Axiom checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.integral_tanh_pi_edgeU0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.integral_tanh_pi_edgeU0

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.intervalIntegrable_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.intervalIntegrable_envelope

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.edgeLoss_K43_inG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.edgeLoss_K43_inG

end FormalResearch.ModularBootstrap.Spin.SpinZ
