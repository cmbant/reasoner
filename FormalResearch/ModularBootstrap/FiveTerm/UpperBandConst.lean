module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperCpreSmooth
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipMatch

/-!
# Constant bookkeeping of the `E4` band clause (`cts:regI-vdC`; `E4`, `chi1 ≤ x`)

* `betaTip_eq_kappa_mul`: `β_tip = κ_comb k_tip^{2/3}`;
* `lam_mul`: `c^{2/3} λ(c) = k_tip^{-2/3}`;
* `scale_identity`: with `v = κ_comb τ̂/λ`, `K = 2^{2/3} β_tip`: `c^{1/3} 2^{-1/3} v^{-1/2} √(K τ) = √(τ/τ̂)`;
* `sqrt_ratio_sub_one`: `|√(τ/τ̂) - 1| ≤ |τ̂ - τ|/τ̂`;
* `band_core`: the pure algebra turning `|G - N m| ≤ N m E + K_c` and `2√(2π/(3x)) N/s = A_0` into
  `|C_pre c^{1/3} (2^{-1/3} √π v^{-1/2}) - A_0 m| ≤ A_0 m (2 (E + K_c/n_0) + η)`.
-/

@[expose] public section

open Complex Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign

/-- `β_tip = κ_comb k_tip^{2/3}`.  Class: proved. -/
lemma betaTip_eq_kappa_mul : betaTip = kappaComb * kTip ^ (2 / 3 : ℝ) := by
  unfold betaTip kappaComb KTip
  have hk : 0 < kTip := by unfold kTip; have := Real.pi_pos; positivity
  rw [← Real.mul_rpow (by have := Real.pi_pos; positivity) hk.le]
  congr 1; ring

/-- `c^{2/3} λ(c) = k_tip^{-2/3}` for `c > 0`.  Class: proved. -/
lemma lam_mul {c : ℝ} (hc : 0 < c) : c ^ (2 / 3 : ℝ) * lam c = kTip ^ (-(2 / 3) : ℝ) := by
  have hk : 0 < kTip := by unfold kTip; have := Real.pi_pos; positivity
  show c ^ (2 / 3 : ℝ) * (kTip * c) ^ (-(2 / 3) : ℝ) = _
  rw [Real.mul_rpow hk.le hc.le, Real.rpow_neg hc.le, Real.rpow_neg hk.le]
  field_simp

/-- **The scale identity** (`E4` band clause, B5): for `c, τ, τ̂ > 0`, `v = κ_comb (τ̂/λ(c))` and `K = 2^{2/3} β_tip`,
`c^{1/3} (2^{-1/3} v^{-1/2}) √(K τ) = √(τ/τ̂)`.  Class: proved. -/
lemma scale_identity {c τ τ' : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hτ' : 0 < τ') :
    c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * (kappaComb * (τ' / lam c)) ^ (-(1 / 2) : ℝ)) *
        √((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip * τ) = √(τ / τ') := by
  have hk : 0 < kTip := by unfold kTip; have := Real.pi_pos; positivity
  have hκ := kappaComb_pos
  have hβ := betaTip_pos
  have hlam : 0 < lam c := by show 0 < (kTip * c) ^ (-(2 / 3) : ℝ); positivity
  have hv : 0 < kappaComb * (τ' / lam c) := by positivity
  set v : ℝ := kappaComb * (τ' / lam c) with hvdef
  have hK : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip * τ := by positivity
  have hA0 : 0 ≤ c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * v ^ (-(1 / 2) : ℝ)) *
      √((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip * τ) := by positivity
  have e1 : (c ^ (1 / 3 : ℝ)) ^ 2 = c ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have e2 : ((2 : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 * (2 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
  have e3 : (v ^ (-(1 / 2) : ℝ)) ^ 2 = v⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le, show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have e4 : √((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip * τ) ^ 2 = (2 : ℝ) ^ (2 / 3 : ℝ) * betaTip * τ := Real.sq_sqrt hK.le
  rw [← Real.sqrt_sq hA0]
  congr 1
  have hsq : (c ^ (1 / 3 : ℝ) * (2 ^ (-(1 / 3) : ℝ) * v ^ (-(1 / 2) : ℝ)) *
      √((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip * τ)) ^ 2 =
      (c ^ (1 / 3 : ℝ)) ^ 2 * (((2 : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 * (v ^ (-(1 / 2) : ℝ)) ^ 2) *
        √((2 : ℝ) ^ (2 / 3 : ℝ) * betaTip * τ) ^ 2 := by ring
  rw [hsq, e1, e3, e4]
  have hcl : c ^ (2 / 3 : ℝ) = kTip ^ (-(2 / 3) : ℝ) / lam c := by
    rw [eq_div_iff hlam.ne', lam_mul hc]
  have hkk : kTip ^ (-(2 / 3) : ℝ) = (kTip ^ (2 / 3 : ℝ))⁻¹ := Real.rpow_neg hk.le _
  have hbk := betaTip_eq_kappa_mul
  have hkp : 0 < kTip ^ (2 / 3 : ℝ) := by positivity
  have h2' : (2 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := by positivity
  have e2' : ((2 : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 = ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by
    exact eq_inv_of_mul_eq_one_left e2
  rw [e2', hvdef, hcl, hkk, hbk]
  field_simp

/-- `|√(τ/τ̂) - 1| ≤ |τ̂ - τ|/τ̂` for `τ ≥ 0`, `τ̂ > 0`.  Class: proved. -/
lemma sqrt_ratio_sub_one {τ τ' : ℝ} (hτ : 0 ≤ τ) (hτ' : 0 < τ') : |√(τ / τ') - 1| ≤ |τ' - τ| / τ' := by
  have ht : 0 ≤ τ / τ' := div_nonneg hτ hτ'.le
  have h1 : √(τ / τ') - 1 = (τ / τ' - 1) / (√(τ / τ') + 1) := by
    have hs : √(τ / τ') ^ 2 = τ / τ' := Real.sq_sqrt ht
    have hp : 0 < √(τ / τ') + 1 := by positivity
    rw [eq_div_iff hp.ne']
    nlinarith only [hs]
  have hp : 1 ≤ √(τ / τ') + 1 := by linarith [Real.sqrt_nonneg (τ / τ')]
  rw [h1, abs_div, abs_of_pos (by linarith : 0 < √(τ / τ') + 1)]
  have h2 : |τ / τ' - 1| = |τ' - τ| / τ' := by
    rw [show τ / τ' - 1 = (τ - τ') / τ' by field_simp, abs_div, abs_of_pos hτ', abs_sub_comm]
  rw [h2]
  exact div_le_self (div_nonneg (abs_nonneg _) hτ'.le) hp

/-- **The algebra of the band clause** (`E4`, `chi1 ≤ x`).  With `C_pre = cpreScale x · G` (`cpreScale x = 2√(2/(3x))`),
`2√(2π/(3x)) N/s = A_0` (the band identity), `w s = ρ` (`w = c^{1/3} 2^{-1/3} v^{-1/2}`, `ρ = √(τ/τ̂)`), `|ρ - 1| ≤ η`,
`|G - N m| ≤ N m E + K_c` and `N m ≥ n_0 > 0`:
`|C_pre c^{1/3} (2^{-1/3} √π v^{-1/2}) - A_0 m| ≤ A_0 m (2 (E + K_c/n_0) + η)`.  Class: proved. -/
lemma band_core {x s N m G A0 ρ w E Kc n₀ η Cp ep : ℝ} (hx : 0 < x) (hs : 0 < s) (hN : 0 < N) (hm : 0 ≤ m)
    (hCp : Cp = cpreScale x * G) (hB3 : 2 * √(2 * π / (3 * x)) * N / s = A0) (hw : w * s = ρ)
    (hep : ep = w * √π) (hρ : |ρ - 1| ≤ η) (hη : η ≤ 1) (hG : |G - N * m| ≤ N * m * E + Kc)
    (hKc : 0 ≤ Kc) (hn : n₀ ≤ N * m) (hn0 : 0 < n₀) :
    |Cp * ep - A0 * m| ≤ A0 * m * (2 * (E + Kc / n₀) + η) := by
  have hA0 : 0 ≤ A0 := by rw [← hB3]; positivity
  have hπ : 0 < π := Real.pi_pos
  have hcs : cpreScale x * √π = 2 * √(2 * π / (3 * x)) := by
    unfold cpreScale
    have : √(2 / (3 * x)) * √π = √(2 * π / (3 * x)) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    rw [mul_assoc, this]
  have hs0 : 2 * √(2 * π / (3 * x)) = A0 * s / N := by
    rw [← hB3]; field_simp
  have hLHS : Cp * ep = A0 / N * (ρ * G) := by
    rw [hCp, hep, ← hw]
    have h1 : cpreScale x * G * (w * √π) = (cpreScale x * √π) * G * w := by ring
    rw [h1, hcs, hs0]
    field_simp
  have hNm : 0 < N * m := lt_of_lt_of_le hn0 hn
  have hm' : 0 < m := by
    rcases hm.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hNm; exact absurd hNm (lt_irrefl _)
  have hρ2 : |ρ| ≤ 2 := by
    have := abs_le.mp hρ
    rw [abs_le]; constructor <;> linarith
  have hkey : |ρ * G - N * m| ≤ 2 * (N * m * E + Kc) + η * (N * m) := by
    have e : ρ * G - N * m = ρ * (G - N * m) + (ρ - 1) * (N * m) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hNm]
    have h1 : |ρ| * |G - N * m| ≤ 2 * (N * m * E + Kc) :=
      mul_le_mul hρ2 hG (abs_nonneg _) (by norm_num)
    have h2 : |ρ - 1| * (N * m) ≤ η * (N * m) := mul_le_mul_of_nonneg_right hρ hNm.le
    linarith only [h1, h2]
  have hdiff : Cp * ep - A0 * m = A0 / N * (ρ * G - N * m) := by
    rw [hLHS]; field_simp
  rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg hA0 hN.le)]
  have hKN : Kc / N ≤ m * Kc / n₀ := by
    rw [div_le_div_iff₀ hN hn0]
    have := mul_le_mul_of_nonneg_left hn hKc
    nlinarith only [this]
  have hfin : A0 / N * (2 * (N * m * E + Kc) + η * (N * m)) = A0 * m * (2 * E + η) + 2 * A0 * (Kc / N) := by
    field_simp
    ring
  calc A0 / N * |ρ * G - N * m| ≤ A0 / N * (2 * (N * m * E + Kc) + η * (N * m)) :=
        mul_le_mul_of_nonneg_left hkey (div_nonneg hA0 hN.le)
    _ = A0 * m * (2 * E + η) + 2 * A0 * (Kc / N) := hfin
    _ ≤ A0 * m * (2 * E + η) + 2 * A0 * (m * Kc / n₀) := by
        have := mul_le_mul_of_nonneg_left hKN (by positivity : 0 ≤ 2 * A0)
        linarith only [this]
    _ = A0 * m * (2 * (E + Kc / n₀) + η) := by field_simp; ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.scale_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scale_identity

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.band_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_core

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.betaTip_eq_kappa_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms betaTip_eq_kappa_mul

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.lam_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lam_mul

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.sqrt_ratio_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_ratio_sub_one

end FormalResearch.ModularBootstrap.FiveTerm
