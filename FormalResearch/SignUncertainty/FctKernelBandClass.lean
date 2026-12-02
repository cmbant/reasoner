/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctKernelCE

/-!
# The kernel-factor facts of the splitting layer (a bundle, for every kernel)

The splitting layer (`fct:splitting`, `fct:F-38-bnd`, the ray estimates of `fct:splitting` (1)) uses the kernel factor
`ctHGk kind ε = H_0/G_ε` only through finitely many facts: continuity, holomorphy on the strip, conjugation symmetry, the norm
formula, nonvanishing on the band, the near and far bounds, the two-sided band bound and the inverse near-zero bound.

`KernelBandFacts kind` bundles them, for all `ε` (`ctZK .ce` does not depend on `ε`; for `.star` the facts hold for all `ε`).
The star instance is built from the star lemmas (`ctHG_*`) and the CE instance from `FctKernelCEBand`; a kind-generic lemma takes
the bundle as an explicit argument, so the star names are wrappers that pass the star bundle.

Class: definitions (no mathematical content).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

/-- The facts about the strip kernel factor `ctHGk kind ε = H_0/G_ε` used by the splitting layer, for every `ε`. -/
class KernelBandFacts (kind : StripKernelChoice) : Prop where
  /-- Continuity on `closedStrip ∖ {0, 1}`. -/
  cont : ∀ ε : ℝ, ContinuousOn (ctHGk kind ε) {ζ : ℂ | ζ ∈ closedStrip ∧ ζ ≠ 0 ∧ ζ ≠ 1}
  /-- Holomorphy on the open strip. -/
  diff : ∀ ε : ℝ, DifferentiableOn ℂ (ctHGk kind ε) strip
  /-- Conjugation symmetry on the closed strip. -/
  conj : ∀ ε : ℝ, ∀ {ζ : ℂ}, ζ ∈ closedStrip → ctHGk kind ε (starRingEnd ℂ ζ) = starRingEnd ℂ (ctHGk kind ε ζ)
  /-- The norm formula through the regularised factor `ctZK`. -/
  norm_eq : ∀ ε : ℝ, ∀ {ζ : ℂ}, ζ ≠ 0 → 1 - ζ ≠ 0 →
    ‖ctHGk kind ε ζ‖ = ‖ctZK kind ε ζ * Complex.exp (-outerHbar ζ)‖ / (‖ζ‖ ^ (5 / 2 : ℝ) * ‖1 - ζ‖ ^ (5 / 2 : ℝ))
  /-- Nonvanishing on the open band `0 < Re ζ < 1/2`. -/
  ne_band : ∀ ε : ℝ, ∀ {ζ : ℂ}, 0 < ζ.re → ζ.re < 1 / 2 → ctHGk kind ε ζ ≠ 0
  /-- Nonvanishing on `0 ≤ Re ζ < 1/2`, `ζ ≠ 0`. -/
  ne_closed : ∀ ε : ℝ, ∀ {ζ : ℂ}, 0 ≤ ζ.re → ζ.re < 1 / 2 → ζ ≠ 0 → ctHGk kind ε ζ ≠ 0
  /-- The near bound at `0`. -/
  near : ∀ ε : ℝ, ∃ MH : ℝ, 0 ≤ MH ∧ ∀ ζ ∈ closedStrip, ζ ≠ 0 → ‖ζ‖ ≤ 1 / 2 →
    ‖ctHGk kind ε ζ‖ ≤ MH * ‖ζ‖ ^ (-(5 / 2 : ℝ))
  /-- The far bound. -/
  far : ∀ ε : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ ζ ∈ closedStrip, 1 / 2 ≤ |ζ.im| →
    ‖ctHGk kind ε ζ‖ ≤ K * ((1 + |ζ.im|) ^ 6 * Real.exp (-(π * |ζ.im|)))
  /-- The two-sided band bound (the two clauses of `ctHG_band_two_sided`), with constants uniform in `ε`. -/
  band : ∃ cHG CHG : ℝ, 0 < cHG ∧ 0 < CHG ∧
    (∀ ε : ℝ, ∀ t : ℂ, t ∈ closedStrip → 1 / 4 ≤ t.re → t.re ≤ 15 / 32 →
      cHG * (1 + |t.im|) * Real.exp (-(π * |t.im|)) ≤ ‖ctHGk kind ε t‖ ∧
        ‖ctHGk kind ε t‖ ≤ CHG * (1 + |t.im|) * Real.exp (-(π * |t.im|))) ∧
    (∀ ε : ℝ, ∀ t : ℂ, t ∈ closedStrip → t.re ≤ 15 / 32 → 1 ≤ |t.im| →
      cHG * (1 + |t.im|) * Real.exp (-(π * |t.im|)) ≤ ‖ctHGk kind ε t‖ ∧
        ‖ctHGk kind ε t‖ ≤ CHG * (1 + |t.im|) * Real.exp (-(π * |t.im|)))
  /-- The inverse near-zero bound. -/
  inv_near : ∀ ε : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ ∈ closedStrip, ζ ≠ 0 → ‖ζ‖ ≤ 1 / 4 →
    ‖(ctHGk kind ε ζ)⁻¹‖ ≤ M * ‖ζ‖ ^ (5 / 2 : ℝ)


/-- The imaginary-axis bound `‖ctHGk kind ε (τ i)‖ ≤ Cn τ^{-5/2}` for `0 < τ ≤ 2`, from the near bound (`τ ≤ 1/2`) and the far bound
(`1/2 ≤ τ ≤ 2`, where `(1+τ)^6 e^{-πτ} ≤ 3^6 ≤ 3^6 2^{5/2} τ^{-5/2}`). -/
theorem KernelBandFacts.imag_near_axis (kind : StripKernelChoice) [KernelBandFacts kind] (ε : ℝ) :
    ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 2 →
      ‖ctHGk kind ε ((τ : ℂ) * Complex.I)‖ ≤ Cn * τ ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨MH, hMH0, hnear⟩ := KernelBandFacts.near (kind := kind) ε
  obtain ⟨K, hK0, hfar⟩ := KernelBandFacts.far (kind := kind) ε
  refine ⟨MH + K * (3 ^ 6 * 2 ^ (5 / 2 : ℝ)), by positivity, ?_⟩
  intro τ hτ0 hτ2
  have hmem : (τ : ℂ) * Complex.I ∈ closedStrip := by simp [closedStrip]
  have hnorm : ‖(τ : ℂ) * Complex.I‖ = τ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hτ0.le]
  have him : |((τ : ℂ) * Complex.I).im| = τ := by
    simp [abs_of_pos hτ0]
  have hpow : 0 ≤ τ ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg hτ0.le _
  have hlow : (2 : ℝ) ^ (-(5 / 2 : ℝ)) ≤ τ ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hτ0 hτ2 (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ (5 / 2 : ℝ) * τ ^ (-(5 / 2 : ℝ)) := by
    have : (2 : ℝ) ^ (5 / 2 : ℝ) * (2 : ℝ) ^ (-(5 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (5 / 2 : ℝ)]
  rcases le_total τ (1 / 2) with h | h
  · have hne : (τ : ℂ) * Complex.I ≠ 0 := by
      intro h0; rw [h0] at hnorm; simp at hnorm; linarith
    have := hnear _ hmem hne (by rw [hnorm]; exact h)
    rw [hnorm] at this
    have hMK : 0 ≤ K * (3 ^ 6 * 2 ^ (5 / 2 : ℝ)) * τ ^ (-(5 / 2 : ℝ)) := by positivity
    nlinarith [mul_nonneg hMH0 hpow]
  · have := hfar _ hmem (by rw [him]; exact h)
    rw [him] at this
    have hb : (1 + τ) ^ 6 * Real.exp (-(π * τ)) ≤ 3 ^ 6 := by
      have h1 : (1 + τ) ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
      have h2' : Real.exp (-(π * τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      calc (1 + τ) ^ 6 * Real.exp (-(π * τ)) ≤ 3 ^ 6 * 1 :=
            mul_le_mul h1 h2' (Real.exp_pos _).le (by positivity)
        _ = 3 ^ 6 := by ring
    have hK3 : ‖ctHGk kind ε ((τ : ℂ) * Complex.I)‖ ≤ K * 3 ^ 6 :=
      this.trans (by nlinarith [mul_le_mul_of_nonneg_left hb hK0])
    have hMH' : 0 ≤ MH * τ ^ (-(5 / 2 : ℝ)) := by positivity
    have hK2 : K * 3 ^ 6 ≤ K * (3 ^ 6 * 2 ^ (5 / 2 : ℝ)) * τ ^ (-(5 / 2 : ℝ)) := by
      have : K * (3 ^ 6 * 2 ^ (5 / 2 : ℝ)) * τ ^ (-(5 / 2 : ℝ)) =
          K * 3 ^ 6 * (2 ^ (5 / 2 : ℝ) * τ ^ (-(5 / 2 : ℝ))) := by ring
      rw [this]
      exact le_mul_of_one_le_right (by positivity) h2
    have hfin : 0 ≤ K * (3 ^ 6 * 2 ^ (5 / 2 : ℝ)) * τ ^ (-(5 / 2 : ℝ)) := by positivity
    nlinarith

/-- info: 'FormalResearch.SignUncertainty.KernelBandFacts.imag_near_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelBandFacts.imag_near_axis


/-- The closed-band nonvanishing of the kernel `ctHGk kind ε` (the field `KernelBandFacts.ne_closed`, as a function of `kind`). -/
theorem ctHGk_ne_zero_of_closed_band (kind : StripKernelChoice) [KernelBandFacts kind] (ε : ℝ) {ζ : ℂ}
    (h0 : 0 ≤ ζ.re) (h1 : ζ.re < 1 / 2) (h2 : ζ ≠ 0) : ctHGk kind ε ζ ≠ 0 :=
  KernelBandFacts.ne_closed ε h0 h1 h2
/-- The eventual `ζ → 0` form of the kernel bound `‖H_0/G_ε(ζ)‖ ≤ M ‖ζ‖^{-5/2}` (from the uniform near bound of `KernelBandFacts`). -/
lemma kernelBand_hHb (kind : StripKernelChoice) [KernelBandFacts kind] (ε : ℝ) :
    ∃ M : ℝ, ∀ᶠ ζ in 𝓝[closedStrip \ {0}] (0 : ℂ), ‖ctHGk kind ε ζ‖ ≤ M * ‖ζ‖ ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨MH, -, hMH⟩ := KernelBandFacts.near (kind := kind) ε
  refine ⟨MH, ?_⟩
  have hball : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖ζ‖ ≤ 1 / 2 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with ζ hζ
    simpa using hζ
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hball, self_mem_nhdsWithin] with ζ h1 h2
  exact hMH ζ h2.1 h2.2 h1

/-- The near bound of `KernelBandFacts` in the eventual form used by the kind-indexed corner lemmas (`ctHG_bound`). -/
theorem KernelBandFacts.near_evt (kind : StripKernelChoice) [KernelBandFacts kind] (ε : ℝ) :
    ∃ M : ℝ, ∀ᶠ (ζ : ℂ) in 𝓝[closedStrip \ {0}] (0 : ℂ), ‖ctHGk kind ε ζ‖ ≤ M * ‖ζ‖ ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨MH, _, hMH⟩ := KernelBandFacts.near (kind := kind) ε
  refine ⟨MH, ?_⟩
  have hb : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ (by norm_num)
  have hball0 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖ζ‖ ≤ 1 / 2 := by
    filter_upwards [hb] with ζ hζ
    exact (mem_ball_zero_iff.mp hζ).le
  have hball : ∀ᶠ ζ in 𝓝[closedStrip \ {0}] (0 : ℂ), ‖ζ‖ ≤ 1 / 2 :=
    eventually_nhdsWithin_of_eventually_nhds hball0
  filter_upwards [hball, self_mem_nhdsWithin] with ζ hζ hζS
  exact hMH ζ hζS.1 (by simpa using hζS.2) hζ

/-- info: 'FormalResearch.SignUncertainty.KernelBandFacts.near_evt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms KernelBandFacts.near_evt

end FormalResearch.SignUncertainty
