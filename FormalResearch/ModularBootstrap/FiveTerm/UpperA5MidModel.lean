module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Low
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5VPrime
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Site
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1AiryJ

/-! # A5 step (2): the continuous model weight

`mt a = (κ/(2π²)) s'(a)² s(a)⁻¹ gt(a)⁻¹` (`s = airySite`, `gt` the `WOn` extension of `1 - s(1)/s`) is `WOn A` with an absolute constant,
and for integers `k ≥ max(2a_0, n_a)` it satisfies `|m_k - mt(k)| ≤ C_a k^{-2} · 2 mt(k)` where
`m_k = (1/Ai'(a_k)²)² / (2π²(|a_k| - |a_1|))` is the E8 (iii) model weight.  Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.Special

/-- `s' = airySite1` is `WOn`. -/
theorem airySite1_wOn (A : ℝ) : WOn A airySite1 400000 :=
  ⟨airySite2, airySite3, ⟨by norm_num, fun a ha _ => airySite_scaleHyp.d1 a ha,
    fun a ha _ => airySite_scaleHyp.d2 a ha, fun a ha _ => airySite_scaleHyp.pos a ha,
    fun a ha _ => airySite_scaleHyp.b2 a ha, fun a ha _ => airySite_scaleHyp.b3 a ha⟩⟩

/-- **The continuous model weight is `WOn`** with an absolute constant; it equals
`κ s'(a)² / (2π² (s(a) - s(1)))` for `a ≥ 2 a_0`. -/
theorem mt_wOn : ∃ a0 K : ℝ, 1 ≤ a0 ∧ 0 ≤ K ∧ ∀ A : ℝ, a0 ≤ A → ∃ mt : ℝ → ℝ, WOn A mt K ∧
    ∀ a : ℝ, 2 * a0 ≤ a → mt a = kappaComb * airySite1 a ^ 2 / (2 * π ^ 2) / (airySite a - airySite 1) := by
  obtain ⟨a0, K0, ha0, hK0, hgt⟩ := upsFactor_wOn
  obtain ⟨Cs, hCs⟩ := airySite_wOn
  have hk := kappaComb_pos
  have hpi := Real.pi_pos
  have hCs0 := (hCs 0).c0
  set Kp : ℝ := |((2 : ℕ) : ℝ)| * 400000 + |((2 : ℕ) : ℝ)| * |((2 : ℕ) : ℝ) - 1| * 400000 ^ 2 + |((2 : ℕ) : ℝ)| * 400000
    with hKp
  set Ki1 : ℝ := |(-1 : ℝ)| * Cs + |(-1 : ℝ)| * |(-1 : ℝ) - 1| * Cs ^ 2 + |(-1 : ℝ)| * Cs with hKi1
  set Ki2 : ℝ := |(-1 : ℝ)| * K0 + |(-1 : ℝ)| * |(-1 : ℝ) - 1| * K0 ^ 2 + |(-1 : ℝ)| * K0 with hKi2
  refine ⟨a0, (Kp + Ki1 + 2 * Kp * Ki1) + Ki2 + 2 * (Kp + Ki1 + 2 * Kp * Ki1) * Ki2, ha0, by positivity,
    fun A hA => ?_⟩
  · obtain ⟨gt, hgtw, hgte⟩ := hgt A hA
    have hw := ((((airySite1_wOn A).pow 2).mul (hCs A).inv).mul hgtw.inv).const_mul (kappaComb / (2 * π ^ 2))
      (by positivity)
    refine ⟨_, hw, fun a ha => ?_⟩
    have ha1 : 1 ≤ a := by linarith
    have hs0 : airySite a ≠ 0 := (by linarith [UpperE1.airySite_gt ha1] : (0 : ℝ) < airySite a).ne'
    show kappaComb / (2 * π ^ 2) * (airySite1 a ^ 2 * (airySite a)⁻¹ * (gt a)⁻¹) = _
    rw [hgte a ha, show 1 - airySite 1 / airySite a = (airySite a - airySite 1) / airySite a by field_simp, inv_div]
    field_simp

/-- **The model weight at the integers**: `m_k = M(k) (1 + O(k^{-2}))` and `M(k) ≤ 2 m_k`, with
`M(a) = κ s'(a)²/(2π²(s(a) - s(1)))`. -/
theorem model_close : ∃ Cm : ℝ, 0 ≤ Cm ∧ ∃ nb : ℕ, 2 ≤ nb ∧ ∀ k : ℕ, nb ≤ k →
    |(1 / airyAi' (airyZero k) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero k| - |airyZero 1|)) -
        kappaComb * airySite1 k ^ 2 / (2 * π ^ 2) / (airySite k - airySite 1)| ≤
      Cm * (k : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 k ^ 2 / (2 * π ^ 2) / (airySite k - airySite 1)) ∧
    kappaComb * airySite1 k ^ 2 / (2 * π ^ 2) / (airySite k - airySite 1) ≤
      2 * ((1 / airyAi' (airyZero k) ^ 2) ^ 2 / (2 * π ^ 2 * (|airyZero k| - |airyZero 1|))) := by
  obtain ⟨Ca, hCa, na, hna⟩ := inv_airyAi'_sq_close
  have hk := kappaComb_pos
  have hpi := Real.pi_pos
  refine ⟨3 * Ca, by positivity, max (max na 2) ⌈6 * Ca⌉₊ + 1, by omega, fun k hk' => ?_⟩
  have hk2 : 2 ≤ k := by omega
  have hkna : na ≤ k := by omega
  have hkCa : 6 * Ca ≤ (k : ℝ) := by
    have : ⌈6 * Ca⌉₊ ≤ k := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hcl := hna k hkna
  set v := 1 / airyAi' (airyZero k) ^ 2 with hv
  set w := kappaComb * airySite1 k with hw
  have hs1 : 0 < airySite1 k := airySite_scaleHyp.pos k hk1
  have hw0 : 0 < w := by positivity
  set ε := Ca * (k : ℝ) ^ (-2 : ℝ) with hε
  have hkk : (k : ℝ) ^ (-2 : ℝ) = 1 / (k : ℝ) ^ 2 := by
    rw [Real.rpow_neg hk0.le, Real.rpow_two, one_div]
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : 6 * ε ≤ 1 := by
    rw [hε, hkk]
    have : Ca * 6 ≤ (k : ℝ) ^ 2 := by nlinarith only [hkCa, hk1, hCa]
    rw [mul_one_div, ← mul_div_assoc, div_le_one (by positivity)]
    linarith only [this]
  have hvw : |v - w| ≤ ε * w := hcl
  have hlt : airyZero k < airyZero 1 := airyZero_lt_of_lt le_rfl (by omega)
  have hneg1 := airyZero_neg 1
  have hnodek := airySite_nodes (k := k) (by omega)
  have hnode1 : airySite 1 = |airyZero 1| / kappaComb := by
    have := airySite_nodes (k := 1) le_rfl
    simpa using this
  have hkabs : |airyZero k| - |airyZero 1| = kappaComb * (airySite k - airySite 1) := by
    rw [hnodek, hnode1]; field_simp
  have hd : 0 < airySite k - airySite 1 := by
    rw [hnodek, hnode1, ← sub_div]
    refine div_pos ?_ hk
    rw [abs_of_neg (airyZero_neg k), abs_of_neg hneg1]
    linarith
  set D := airySite k - airySite 1 with hD
  have hmk : v ^ 2 / (2 * π ^ 2 * (|airyZero k| - |airyZero 1|)) = v ^ 2 / (2 * π ^ 2 * kappaComb * D) := by
    rw [hkabs]; ring_nf
  have hMk : kappaComb * airySite1 k ^ 2 / (2 * π ^ 2) / D = w ^ 2 / (2 * π ^ 2 * kappaComb * D) := by
    rw [hw]; field_simp
  rw [hmk, hMk]
  have hden : 0 < 2 * π ^ 2 * kappaComb * D := by positivity
  have hvw' := abs_le.mp hvw
  have hv0 : 5 / 6 * w ≤ v := by nlinarith only [hvw'.1, hε1, hw0]
  have hv1 : v ≤ 7 / 6 * w := by nlinarith only [hvw'.2, hε1, hw0]
  have hq : |v ^ 2 - w ^ 2| ≤ 3 * ε * w ^ 2 := by
    have : v ^ 2 - w ^ 2 = (v - w) * (v + w) := by ring
    rw [this, abs_mul]
    have hvp : |v + w| ≤ 3 * w := by
      rw [abs_of_nonneg (by linarith)]; linarith
    calc |v - w| * |v + w| ≤ (ε * w) * (3 * w) :=
          mul_le_mul hvw hvp (abs_nonneg _) (by positivity)
      _ = 3 * ε * w ^ 2 := by ring
  constructor
  · rw [← sub_div, abs_div, abs_of_pos hden]
    calc |v ^ 2 - w ^ 2| / (2 * π ^ 2 * kappaComb * D) ≤ 3 * ε * w ^ 2 / (2 * π ^ 2 * kappaComb * D) :=
          div_le_div_of_nonneg_right hq hden.le
      _ = 3 * Ca * (k : ℝ) ^ (-2 : ℝ) * (w ^ 2 / (2 * π ^ 2 * kappaComb * D)) := by rw [hε]; ring
  · have h2 : w ^ 2 ≤ 2 * v ^ 2 := by nlinarith only [hv0, hw0]
    calc w ^ 2 / (2 * π ^ 2 * kappaComb * D) ≤ 2 * v ^ 2 / (2 * π ^ 2 * kappaComb * D) :=
          div_le_div_of_nonneg_right h2 hden.le
      _ = 2 * (v ^ 2 / (2 * π ^ 2 * kappaComb * D)) := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.model_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms model_close

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.mt_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mt_wOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
