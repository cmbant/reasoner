module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelJac
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5AiryJacobian

/-! # A5 step (3.1c): `Jraw` is a product of three near-one factors

`Jraw = (τ/τ̂)^{3/2} (τ̂'/τ') (κ s' √(κ s)/π)` for `τ̂ = λ s`: the shift factor, the derivative ratio of the shifted chart and the Airy-site Jacobian.
If their deviations from `1` are `α, β, γ ≤ 1`-controlled, `|Jraw - 1| ≤ 20 η + 2 β + γ` with `η = |τ̂ - τ|/τ̂ ≤ 1/5`.  Class: proved. -/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5JrawBound

open UpperDesign UpperA5ModelJac FormalResearch.Special

theorem rpow32_sub_one {u η : ℝ} (hu : |u - 1| ≤ η) (hη : η ≤ 1 / 2) : |u ^ (3 / 2 : ℝ) - 1| ≤ 5 * η := by
  have hu0 : 0 ≤ u := by have := (abs_le.1 hu).1; linarith only [this, hη]
  set S := √u with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = u := Real.sq_sqrt hu0
  have h32 : u ^ (3 / 2 : ℝ) = S ^ 3 := by
    rw [hS, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu0]; norm_num
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hu
  have hSm : |S - 1| ≤ η := by
    have h1 : (S - 1) * (S + 1) = u - 1 := by nlinarith only [hS2]
    have h2 : |S - 1| * (S + 1) = |u - 1| := by
      rw [← h1, abs_mul, abs_of_pos (show 0 < S + 1 by linarith only [hS0])]
    nlinarith only [h2, hu, abs_nonneg (S - 1), hS0]
  have hS1 : S ≤ 3 / 2 := by have := (abs_le.1 hSm).2; linarith only [this, hη]
  rw [h32]
  have : S ^ 3 - 1 = (S - 1) * (S ^ 2 + S + 1) := by ring
  rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ S ^ 2 + S + 1)]
  have hq : S ^ 2 + S + 1 ≤ 5 := by nlinarith only [hS1, hS0]
  calc |S - 1| * (S ^ 2 + S + 1) ≤ η * 5 := mul_le_mul hSm hq (by positivity) hη0
    _ = 5 * η := by ring

theorem jraw_decomp {c τ τ' τh' s s' : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hs : 0 < s) (hτ' : τ' ≠ 0) :
    Jraw c τ τ' τh' s s' =
      (τ / (lam c * s)) ^ (3 / 2 : ℝ) * (τh' / τ') * (kappaComb * s' * √(kappaComb * s) / π) := by
  have hκ := kappaComb_pos
  have hla := UpperE7.lam_pos' hc
  have hp := Real.pi_pos
  unfold Jraw
  have e1 : kappaComb * τ / lam c = (kappaComb * s) * (τ / (lam c * s)) := by field_simp
  rw [e1, Real.mul_rpow (by positivity) (by positivity)]
  have e2 : (kappaComb * s) ^ (3 / 2 : ℝ) = (kappaComb * s) * √(kappaComb * s) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity) (by norm_num)]; norm_num
  rw [e2]
  field_simp

theorem prod_close {a b J α β γ : ℝ} (ha : |a - 1| ≤ α) (hb : |b - 1| ≤ β) (hJ : |J - 1| ≤ γ)
    (_hα : α ≤ 1) (hβ : β ≤ 1) (hγ : γ ≤ 1) : |a * b * J - 1| ≤ 4 * α + 2 * β + γ := by
  have hb2 : |b| ≤ 2 := by
    have := abs_le.1 (hb.trans hβ); rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have hJ2 : |J| ≤ 2 := by
    have := abs_le.1 (hJ.trans hγ); rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have e : a * b * J - 1 = (a - 1) * (b * J) + (b - 1) * J + (J - 1) := by ring
  rw [e]
  have h1 : |(a - 1) * (b * J)| ≤ α * (2 * 2) := by
    rw [abs_mul, abs_mul]
    have h0 : 0 ≤ α := (abs_nonneg _).trans ha
    exact mul_le_mul ha (mul_le_mul hb2 hJ2 (abs_nonneg _) (by norm_num)) (by positivity) h0
  have h2 : |(b - 1) * J| ≤ β * 2 := by
    rw [abs_mul]; exact mul_le_mul hb hJ2 (abs_nonneg _) ((abs_nonneg _).trans hb)
  calc _ ≤ |(a - 1) * (b * J)| + |(b - 1) * J| + |J - 1| := abs_add_three _ _ _
    _ ≤ _ := by linarith only [h1, h2, hJ]

theorem jraw_close {c τ τ' τh' s s' η β γ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hs : 0 < s) (hτ' : τ' ≠ 0)
    (hη : |τ - lam c * s| ≤ η * (lam c * s)) (hη5 : η ≤ 1 / 5)
    (hb : |τh' / τ' - 1| ≤ β) (hβ : β ≤ 1)
    (hJ : |kappaComb * s' * √(kappaComb * s) / π - 1| ≤ γ) (hγ : γ ≤ 1) :
    |Jraw c τ τ' τh' s s' - 1| ≤ 20 * η + 2 * β + γ := by
  have hla := UpperE7.lam_pos' hc
  have hls : 0 < lam c * s := by positivity
  rw [jraw_decomp hc hτ hs hτ']
  have hu : |τ / (lam c * s) - 1| ≤ η := by
    have : τ / (lam c * s) - 1 = (τ - lam c * s) / (lam c * s) := by field_simp
    rw [this, abs_div, abs_of_pos hls, div_le_iff₀ hls]; exact hη
  have ha := rpow32_sub_one hu (by linarith only [hη5])
  have := prod_close ha hb hJ (by linarith only [hη5]) hβ hγ
  linarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5JrawBound.rpow32_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rpow32_sub_one

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5JrawBound.jraw_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jraw_decomp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5JrawBound.jraw_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jraw_close

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5JrawBound
