module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZL4PartIc
public import FormalResearch.ModularBootstrap.Spin.SpinZF3LowEnergy

/-!
# SPIN-Z Part L (L7): Part I against `dν_V`, case (b), `κ' ≤ 0.24`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Lemma L.4 (`spinnotes:L4`),
Part I against `dν_V`, "(b) Medium spin": "If `κ' ≤ 0.24`, placing the plain slit tip at
`b_t(1/4, Δ') > b'` gives `e^{-c_3 a}` by Section `isl:F3`(2)--(3) and compactness."

**Route.**  With `κ = 1/4` the tip data satisfy `4 b_t² + 2Δ = 1/4`, so the analytic low-energy range
of `isl:F3`(3) (`szC1_low_energy_neg`) gives `12 C₁^orig(b_t, Δ) ≤ -γ` for every `Δ ≥ 0`.  The
uniform deficit bound `tip_deficit_uniform` (`SpinZL4TipNeg`; no compactness is needed) and
`partITerm_le_of_deficit` with `ε₀ = 4·10⁻³` (`T_cut = 0.24 a`) give the bound.

**Proved** (guards `[propext, Classical.choice, Quot.sound]`):
* `quarter_le_xiStar`: `1/4 ≤ ξ_*`.
* `l4PartISlice_b1`: for `a ≥ 100`, `Δ' ≤ 0.072` and `t' < 0.24 a`,
  `partITerm ≤ C a^q e^{-ca} M[Φ] e^{-2Y(x')}`.
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

lemma quarter_le_xiStar : (1 / 4 : ℝ) ≤ xiStar := by
  have hars : Real.arsinh 1 = Real.log (1 + Real.sqrt 2) := by
    unfold Real.arsinh; norm_num
  have h08 : (0.8 : ℝ) < Real.arsinh 1 := by
    rw [hars, Real.lt_log_iff_exp_lt (by positivity)]
    have hbd := Real.exp_bound (x := (0.8 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hbd
    norm_num at hbd
    have hsq : (1.41 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have := (abs_sub_le_iff.mp hbd).1
    linarith
  unfold xiStar
  rw [le_div_iff₀ Real.pi_pos]
  have := Real.pi_lt_d2
  linarith

lemma quarter_le_kappaStar : (1 / 4 : ℝ) ≤ kappaStar := by
  have h := quarter_le_xiStar
  unfold kappaStar
  nlinarith

/-- **Part I slice bound, case (b), `κ' ≤ 0.24`**: there are `C, c > 0`, `q ∈ ℕ` such that for
`a ≥ 100`, every cut `T_cut`, `x ∈ Ω_0^ℤ` and shift `n` with `Δ' ≤ 0.072` and `t' < 0.24 a`,
`partITerm ≤ C a^q e^{-ca} M[Φ] e^{-2Y(x')}`. -/
theorem l4PartISlice_b1 : ∃ C c : ℝ, ∃ q : ℕ, 0 < C ∧ 0 < c ∧
    ∀ {a Tcut : ℝ}, 100 ≤ a → ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ → ∀ {x : ℝ × ℝ},
      x ∈ narOmega → ∀ n : ℕ × ℕ × ℕ, partIDelta a x n ≤ 72 / 1000 →
      (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) <
        24 / 100 * a →
      partITerm Φ Tcut x n ≤
        C * a ^ q * Real.exp (-(c * a)) * (∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a)) *
          Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
            √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) := by
  obtain ⟨C0, P0, hC0, hP0, hdefl⟩ := partITerm_le_of_deficit
  set κb : ℝ := 1 / 4 with hκb
  set ε0 : ℝ := 4 / 1000 with hε0
  have hneg : 2 / (3 * π) * Real.log (5 / (3 * Real.sqrt 3)) < 0 :=
    (szC1_low_energy_neg (bt := 1 / 4) (Δ := 0) (by norm_num) le_rfl (by norm_num)).2
  set γ : ℝ := -(12 * (2 / (3 * π) * Real.log (5 / (3 * Real.sqrt 3)))) with hγ
  have hγpos : 0 < γ := by rw [hγ]; linarith
  set A₁ : ℝ := Real.sinh (π * (4 / 25)) ^ 2 with hA₁
  have hA₁pos : 0 < A₁ := by
    have := Real.sinh_pos_iff.2 (by positivity : 0 < π * (4 / 25))
    positivity
  have hA₁le : A₁ ≤ 1 := by
    have h1 : Real.sinh (π * (4 / 25)) ≤ Real.sinh (π * xiStar) :=
      Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left (by have := quarter_le_xiStar; linarith)
        Real.pi_pos.le)
    rw [sinh_pi_mul_xiStar] at h1
    have h0 : 0 ≤ Real.sinh (π * (4 / 25)) := Real.sinh_nonneg_iff.mpr (by positivity)
    rw [hA₁]; nlinarith
  obtain ⟨ξ₀, θ, hξ₀, hξ₀1, hθ, htip⟩ := tip_deficit_uniform (A₁ := A₁) (A₂ := 1)
    (Δ₂ := 9 / 125) (γ := γ) hA₁pos hA₁le (by norm_num) hγpos
  have hε0pos : 0 < ε0 := by rw [hε0]; norm_num
  have hsqε : 0 < √ε0 := Real.sqrt_pos.2 hε0pos
  set μ : ℝ := min (√ε0) ξ₀ with hμ
  have hμpos : 0 < μ := lt_min hsqε hξ₀
  have hdef : ∀ {Δ b : ℝ}, Δ ∈ Iic (72 / 1000 : ℝ) → 0 ≤ Δ → 2 * Δ < κb → 0 ≤ b →
      b < btOf κb Δ →
      12 * (uOrig (btOf κb Δ) Δ (b : ℂ) + spinL Δ b) ≤ -θ * min (xiChart (btOf κb Δ) b) ξ₀ := by
    intro Δ b hΔS hΔ0 hΔκ hb0 hb
    have hΔS' : Δ ≤ 72 / 1000 := hΔS
    have hsq : btOf κb Δ ^ 2 = (κb - 2 * Δ) / 4 := by
      unfold btOf
      rw [max_eq_right (by rw [hκb]; linarith), Real.sq_sqrt (by rw [hκb]; linarith)]
    have hbt0 : 0 < btOf κb Δ := by
      unfold btOf
      exact Real.sqrt_pos.2 (by rw [max_eq_right (by rw [hκb]; linarith)]; rw [hκb]; linarith)
    have hbt16 : 4 / 25 ≤ btOf κb Δ := by
      by_contra h
      rw [not_le] at h
      rw [hκb] at hsq
      nlinarith
    have hbtq : btOf κb Δ ≤ 1 / 4 := by
      by_contra h
      rw [not_le] at h
      rw [hκb] at hsq
      nlinarith
    have hA1 : A₁ ≤ aOfBt (btOf κb Δ) := by
      have h0 : 0 ≤ Real.sinh (π * (4 / 25)) := Real.sinh_nonneg_iff.mpr (by positivity)
      have h1 : Real.sinh (π * (4 / 25)) ≤ Real.sinh (π * btOf κb Δ) :=
        Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hbt16 Real.pi_pos.le)
      exact pow_le_pow_left₀ h0 h1 2
    have hA2 : aOfBt (btOf κb Δ) ≤ 1 := by
      have h1 : Real.sinh (π * btOf κb Δ) ≤ Real.sinh (π * xiStar) :=
        Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left (hbtq.trans quarter_le_xiStar)
          Real.pi_pos.le)
      rw [sinh_pi_mul_xiStar] at h1
      have h0 : 0 ≤ Real.sinh (π * btOf κb Δ) := Real.sinh_nonneg_iff.mpr (by positivity)
      unfold aOfBt
      nlinarith
    have hc1 : 12 * szC1 (btOf κb Δ) Δ ≤ -γ := by
      have h := (szC1_low_energy_neg hbt0 hΔ0 (by rw [hκb] at hsq; nlinarith)).1
      rw [hγ]; linarith
    exact htip hbt0 hA1 hA2 hΔ0 (by linarith) hc1 hb0 hb
  refine ⟨C0 * (1 + (√ε0)⁻¹) ^ P0 * 2, θ * μ, 3, by positivity, by positivity, ?_⟩
  intro a Tcut ha Φ hΦ x hx n hΔ hlt
  have ha0 : 0 < a := by linarith
  set M : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hT2 : (κb - 5 / 2 * ε0) * a = 24 / 100 * a := by rw [hκb, hε0]; ring
  have hlt2 : (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) <
      (κb - 5 / 2 * ε0) * a := by rw [hT2]; exact hlt
  have hmono := partITerm_le_of_lt (Φ := Φ) (T₁ := Tcut) (x := x) (n := n) hlt2
  have hbound := hdefl (a := a) (ε0 := ε0) (κ := κb) (Tcut := (κb - 5 / 2 * ε0) * a)
    (θ := θ) (ξ₀ := ξ₀) (S := Iic (72 / 1000 : ℝ)) ha hε0pos quarter_le_kappaStar le_rfl hθ.le
    hdef hΦ hx n hΔ
  have hlog : Real.log (2 + a) ≤ 2 * a := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + a)
    linarith
  have hlog0 : 0 ≤ Real.log (2 + a) := Real.log_nonneg (by linarith)
  set Ye : ℝ := Real.exp (-(2 * (π * (√(2 * a * (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))) +
    √(2 * a * (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))))))) with hYe
  have hYe0 : 0 < Ye := Real.exp_pos _
  have hpow0 : 0 ≤ (1 + (√ε0)⁻¹) ^ P0 := Real.rpow_nonneg (by positivity) _
  have hexp : Real.exp (-(a * θ * min (√ε0) ξ₀)) = Real.exp (-(θ * μ * a)) := by
    rw [hμ]; congr 1; ring
  rw [hexp] at hbound
  have hE0 := (Real.exp_pos (-(θ * μ * a))).le
  calc partITerm Φ Tcut x n ≤ partITerm Φ ((κb - 5 / 2 * ε0) * a) x n := hmono
    _ ≤ C0 * (1 + (√ε0)⁻¹) ^ P0 * (a ^ 2 * Real.log (2 + a) * M) *
          Real.exp (-(θ * μ * a)) * Ye := hbound
    _ ≤ C0 * (1 + (√ε0)⁻¹) ^ P0 * (a ^ 2 * (2 * a) * M) * Real.exp (-(θ * μ * a)) * Ye := by
        have hX : a ^ 2 * Real.log (2 + a) * M ≤ a ^ 2 * (2 * a) * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) hM0
        have h1 := mul_le_mul_of_nonneg_left hX (mul_nonneg hC0.le hpow0)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hE0) hYe0.le
    _ = C0 * (1 + (√ε0)⁻¹) ^ P0 * 2 * a ^ 3 * Real.exp (-(θ * μ * a)) * M * Ye := by ring

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.quarter_le_xiStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.quarter_le_xiStar

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartISlice_b1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l4PartISlice_b1

end FormalResearch.ModularBootstrap.Spin.SpinZ
