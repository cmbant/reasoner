module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Hole
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# FIVE-U package E6, step F4 (linear model): the equispaced zero comb against its integral
(Lemma C12 (1), `cts:regII-fl`; "Euler's product then gives `cos(2πu')`", TeX lines 1017-1027)

For the linear site curve `s(a) - x = s'(a - n + ς)` the zero comb over the hole `|m| ≤ M` satisfies
`log ∏_{|m|≤M} (m + ς)² - 2 ∫_{-(M+1/2)}^{M+1/2} log |t + ς| dt = log(4 sin²(πς)) + O(1/M)` for `|ς| ≤ 3/4`
(`lin_euler`).  The proof combines Euler's sine product (`euler_hole` at `s = 0`) with Stirling's formula with rate
(`stirling_rate`, from Robbins' step bound `Stirling.log_stirlingSeq_sdiff_le`) and the convexity bound
`0 ≤ (A+ς)log(A+ς) + (A-ς)log(A-ς) - 2A log A ≤ 2ς²/A` (`psi_bound`).  Class: proved.
-/

@[expose] public section

open Filter Topology Finset Nat
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

lemma stirling_telescope (M : ℕ) (hM : 1 ≤ M) (N : ℕ) (hN : M ≤ N) :
    Real.log (Stirling.stirlingSeq M) - Real.log (Stirling.stirlingSeq N) ≤ 1 / (12 * (M : ℝ)) - 1 / (12 * (N : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h := Stirling.log_stirlingSeq_sdiff_le k
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have : 1 / (12 * (k : ℝ) * (k + 1)) = 1 / (12 * (k : ℝ)) - 1 / (12 * ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    linarith

/-- **Stirling with rate**: `0 ≤ log M! - (½ log 2π + ½ log M + M log M - M) ≤ 1/(12 M)` for `M ≥ 1`. -/
lemma stirling_rate (M : ℕ) (hM : 1 ≤ M) :
    0 ≤ Real.log (M ! : ℝ) - (1 / 2 * Real.log (2 * π) + 1 / 2 * Real.log M + M * Real.log M - M) ∧
      Real.log (M ! : ℝ) - (1 / 2 * Real.log (2 * π) + 1 / 2 * Real.log M + M * Real.log M - M) ≤
        1 / (12 * (M : ℝ)) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hform := Stirling.log_stirlingSeq_formula M
  have hlogM : Real.log ((M : ℝ) / Real.exp 1) = Real.log M - 1 := by
    rw [Real.log_div hM0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have h2M : Real.log (2 * (M : ℝ)) = Real.log 2 + Real.log M := Real.log_mul (by norm_num) hM0.ne'
  have h2pi : Real.log (2 * π) = Real.log 2 + Real.log π := Real.log_mul (by norm_num) Real.pi_pos.ne'
  have hsq : Real.log (√π) = 1 / 2 * Real.log π := by
    rw [Real.log_sqrt Real.pi_pos.le]; ring
  have hlow : √π ≤ Stirling.stirlingSeq M := Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hpos : 0 < Stirling.stirlingSeq M := lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) hlow
  have hlo : Real.log (√π) ≤ Real.log (Stirling.stirlingSeq M) :=
    Real.log_le_log (Real.sqrt_pos.mpr Real.pi_pos) hlow
  have hup : Real.log (Stirling.stirlingSeq M) - Real.log (√π) ≤ 1 / (12 * (M : ℝ)) := by
    have hlim : Tendsto (fun N : ℕ => Real.log (Stirling.stirlingSeq M) - Real.log (Stirling.stirlingSeq N)) atTop
        (𝓝 (Real.log (Stirling.stirlingSeq M) - Real.log (√π))) :=
      tendsto_const_nhds.sub ((Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
        Stirling.tendsto_stirlingSeq_sqrt_pi)
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop M] with N hN
    have := stirling_telescope M hM N hN
    have hN0 : 0 ≤ 1 / (12 * (N : ℝ)) := by positivity
    linarith
  rw [hlogM, h2M] at hform
  rw [h2pi]
  constructor <;> nlinarith only [hform, hsq, hlo, hup, h2M, h2pi]

lemma psi_bound {A ς : ℝ} (hA : 3 / 2 ≤ A) (hς : |ς| ≤ 3 / 4) :
    0 ≤ (A + ς) * Real.log (A + ς) + (A - ς) * Real.log (A - ς) - 2 * (A * Real.log A) ∧
      (A + ς) * Real.log (A + ς) + (A - ς) * Real.log (A - ς) - 2 * (A * Real.log A) ≤ 2 * ς ^ 2 / A := by
  have hA0 : 0 < A := by linarith
  have hς' := abs_le.mp hς
  have hp : 0 < A + ς := by linarith
  have hm : 0 < A - ς := by linarith
  set r := ς / A with hr
  have hr1 : -1 < r := by rw [hr, lt_div_iff₀ hA0]; linarith
  have hr2 : r < 1 := by rw [hr, div_lt_iff₀ hA0]; linarith
  have e1 : Real.log (A + ς) = Real.log A + Real.log (1 + r) := by
    rw [← Real.log_mul hA0.ne' (by linarith)]; congr 1; rw [hr]; field_simp
  have e2 : Real.log (A - ς) = Real.log A + Real.log (1 - r) := by
    rw [← Real.log_mul hA0.ne' (by linarith)]; congr 1; rw [hr]; field_simp
  have l1 := Real.log_le_sub_one_of_pos (show 0 < 1 + r by linarith)
  have l2 := Real.log_le_sub_one_of_pos (show 0 < 1 - r by linarith)
  have l3 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + r by linarith)
  have l4 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - r by linarith)
  have hAr : A * r = ς := by rw [hr]; field_simp
  have k1 : (A + ς) * Real.log (1 + r) ≤ (A + ς) * r := mul_le_mul_of_nonneg_left (by linarith) hp.le
  have k2 : (A - ς) * Real.log (1 - r) ≤ (A - ς) * (-r) := mul_le_mul_of_nonneg_left (by linarith) hm.le
  have h1r : (1 + r) ≠ 0 := by linarith
  have h2r : (1 - r) ≠ 0 := by linarith
  have inv1 : 1 - (1 + r)⁻¹ = r / (1 + r) := by field_simp; ring
  have inv2 : 1 - (1 - r)⁻¹ = -r / (1 - r) := by field_simp; ring
  have k3 : (A + ς) * (r / (1 + r)) ≤ (A + ς) * Real.log (1 + r) :=
    mul_le_mul_of_nonneg_left (by rw [← inv1]; exact l3) hp.le
  have k4 : (A - ς) * (-r / (1 - r)) ≤ (A - ς) * Real.log (1 - r) :=
    mul_le_mul_of_nonneg_left (by rw [← inv2]; exact l4) hm.le
  have c1 : (A + ς) * (r / (1 + r)) = ς := by
    have : A + ς = A * (1 + r) := by rw [← hAr]; ring
    rw [this]; field_simp; linarith
  have c2 : (A - ς) * (-r / (1 - r)) = -ς := by
    have : A - ς = A * (1 - r) := by rw [← hAr]; ring
    rw [this]; field_simp; linarith
  have hexp : (A + ς) * Real.log (A + ς) + (A - ς) * Real.log (A - ς) - 2 * (A * Real.log A) =
      (A + ς) * Real.log (1 + r) + (A - ς) * Real.log (1 - r) := by
    rw [e1, e2]; ring
  rw [hexp]
  have hup : (A + ς) * r + (A - ς) * (-r) = 2 * ς ^ 2 / A := by rw [hr]; field_simp; ring
  constructor <;> linarith

lemma integral_log_shift (A ς : ℝ) :
    ∫ t in (-A)..A, Real.log (t + ς) =
      (A + ς) * Real.log (A + ς) + (A - ς) * Real.log (A - ς) - 2 * A := by
  rw [intervalIntegral.integral_comp_add_right (fun u => Real.log u) ς, integral_log]
  have : -A + ς = -(A - ς) := by ring
  rw [this, Real.log_neg_eq_log]
  ring

lemma holeD_eq (M : ℕ) : holeD M = ((M ! : ℕ) : ℝ) ^ 4 := by
  unfold holeD
  have : ∀ m ∈ range M, (((m : ℝ) + 1) ^ 2) ^ 2 = ((m : ℝ) + 1) ^ 4 := fun m _ => by ring
  rw [Finset.prod_congr rfl this, Finset.prod_pow]
  congr 1
  rw [← Finset.prod_range_add_one_eq_factorial M]
  push_cast
  rfl

lemma sin_sq_eq (ς : ℝ) : (Real.cosh (2 * π * 0) - Real.cos (2 * π * ς)) / 2 = Real.sin (π * ς) ^ 2 := by
  have := Real.cos_sq' (π * ς)
  have h2 := Real.cos_two_mul (π * ς)
  rw [show 2 * π * ς = 2 * (π * ς) by ring, h2]
  simp
  nlinarith [Real.sin_sq_add_cos_sq (π * ς)]

/-- **The equispaced zero comb against its integral** (`cts:regII-fl`, Euler's product):
`log ∏_{|m|≤M}(m+ς)² - 2∫_{-(M+1/2)}^{M+1/2} log|t+ς| dt = log(4 sin²πς) + O(1/M)`. -/
theorem lin_euler (M : ℕ) (hM : 3 ≤ M) (ς : ℝ) (hς : |ς| ≤ 3 / 4) (hcos : Real.cos (2 * π * ς) ≠ 1) :
    |Real.log (holeG M ς 0) -
        2 * (∫ t in (-((M : ℝ) + 1 / 2))..((M : ℝ) + 1 / 2), Real.log (t + ς)) -
        Real.log (4 * Real.sin (π * ς) ^ 2)| ≤ 12 / M := by
  have hM0 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hM1 : (0 : ℝ) < M := by linarith
  set A : ℝ := (M : ℝ) + 1 / 2 with hA
  have hA32 : 3 / 2 ≤ A := by rw [hA]; linarith
  have hς2 : ς ^ 2 ≤ 9 / 16 := by
    have := abs_le.mp hς
    nlinarith only [this.1, this.2]
  set u : ℝ := ς ^ 2 / M with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 9 / 16 / M := by rw [hu]; exact div_le_div_of_nonneg_right hς2 hM1.le
  have hu2 : u ≤ 3 / 16 := by
    rw [hu, div_le_iff₀ hM1]; nlinarith only [hς2, hM0]
  have hE : Real.exp ((ς ^ 2 + 0 ^ 2) / M) < 2 := by
    have : (ς ^ 2 + 0 ^ 2) / M = u := by rw [hu]; ring
    rw [this]
    have := Real.exp_bound_div_one_sub_of_interval (x := u) hu0 (by linarith)
    have h1 : (1 : ℝ) / (1 - u) ≤ 16 / 13 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  obtain ⟨he1, he2⟩ := euler_hole ς 0 M (by omega) hE
  have hu' : (ς ^ 2 + 0 ^ 2) / M = u := by rw [hu]; ring
  rw [hu', sin_sq_eq] at he1 he2
  have hGpos := holeG_pos hcos M 0
  have hDpos := holeD_pos M
  have hsin : 0 < Real.sin (π * ς) ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (π * ς)
    have hs : Real.sin (π * ς) ≠ 0 := by
      intro h0
      apply hcos
      have := Real.cos_two_mul (π * ς)
      rw [show 2 * π * ς = 2 * (π * ς) by ring, this]
      have h1 := Real.sin_sq_add_cos_sq (π * ς)
      rw [h0] at h1
      nlinarith
    positivity
  set Q := π ^ 2 * holeG M ς 0 / holeD M with hQ
  have hQpos : 0 < Q := by positivity
  have hEp : 0 < Real.exp u := Real.exp_pos _
  have hE1 : Real.exp u ≤ 1 + 2 * u := by
    have := Real.exp_bound_div_one_sub_of_interval (x := u) hu0 (by linarith)
    have h1 : 1 / (1 - u) ≤ 1 + 2 * u := by
      rw [div_le_iff₀ (by linarith)]; nlinarith only [hu0, hu2]
    linarith
  have hE2 : 0 < 2 - Real.exp u := by linarith
  -- logarithms
  have lg1 : Real.log (Real.sin (π * ς) ^ 2) ≤ 2 * u + Real.log Q := by
    have := Real.log_le_log hsin he1
    have hl : Real.log (Real.exp u ^ 2 * Q) = 2 * u + Real.log Q := by
      rw [Real.log_mul (by positivity) hQpos.ne', Real.log_pow, Real.log_exp]; push_cast; ring
    rw [hl] at this
    exact this
  have lg2 : Real.log Q ≤ Real.log (Real.sin (π * ς) ^ 2) - 2 * Real.log (2 - Real.exp u) := by
    have := Real.log_le_log hQpos he2
    have hp2 : Real.log ((2 - Real.exp u) ^ 2) = 2 * Real.log (2 - Real.exp u) := by
      rw [Real.log_pow]; push_cast; ring
    rw [Real.log_div hsin.ne' (by positivity), hp2] at this
    exact this
  have lg3 : -Real.log (2 - Real.exp u) ≤ 4 * u := by
    have h1 : 1 - 2 * u ≤ 2 - Real.exp u := by linarith
    have h2 : 0 < 1 - 2 * u := by linarith
    have h3 := Real.log_le_log h2 h1
    have h4 := Real.one_sub_inv_le_log_of_pos h2
    have h5 : (1 - 2 * u)⁻¹ ≤ 1 + 4 * u := by
      rw [inv_le_iff_one_le_mul₀ h2]; nlinarith only [hu0, hu2]
    linarith
  have hQlog : Real.log Q = 2 * Real.log π + Real.log (holeG M ς 0) - 4 * Real.log ((M ! : ℕ) : ℝ) := by
    rw [hQ, Real.log_div (by positivity) hDpos.ne', Real.log_mul (by positivity) hGpos.ne', Real.log_pow,
      holeD_eq, Real.log_pow]
    push_cast; ring
  obtain ⟨s1, s2⟩ := stirling_rate M (by omega)
  obtain ⟨p1, p2⟩ := psi_bound hA32 hς
  rw [integral_log_shift]
  -- the Stirling shift
  have hlogA : Real.log A = Real.log M + Real.log (1 + 1 / (2 * M)) := by
    rw [← Real.log_mul hM1.ne' (by positivity)]; congr 1; rw [hA]; field_simp
  have hv0 : (0 : ℝ) < 1 + 1 / (2 * M) := by positivity
  have w1 := Real.log_le_sub_one_of_pos hv0
  have w2 := Real.one_sub_inv_le_log_of_pos hv0
  have hinv : 1 - (1 + 1 / (2 * (M : ℝ)))⁻¹ = 1 / (2 * M + 1) := by field_simp; ring
  have hAw1 : A * Real.log (1 + 1 / (2 * M)) ≤ 1 / 2 + 1 / (4 * M) := by
    have := mul_le_mul_of_nonneg_left (show Real.log (1 + 1 / (2 * (M : ℝ))) ≤ 1 / (2 * M) by linarith) (by linarith : 0 ≤ A)
    have e : A * (1 / (2 * (M : ℝ))) = 1 / 2 + 1 / (4 * M) := by rw [hA]; field_simp; ring
    linarith
  have hAw2 : 1 / 2 ≤ A * Real.log (1 + 1 / (2 * M)) := by
    have := mul_le_mul_of_nonneg_left (show 1 / (2 * (M : ℝ) + 1) ≤ Real.log (1 + 1 / (2 * M)) by linarith) (by linarith : 0 ≤ A)
    have e : A * (1 / (2 * (M : ℝ) + 1)) = 1 / 2 := by rw [hA]; field_simp
    linarith
  have hlogA2 : A * Real.log A = A * Real.log M + A * Real.log (1 + 1 / (2 * M)) := by rw [hlogA]; ring
  have hMA : (M : ℝ) ≤ A := by rw [hA]; linarith
  have hq1 : 1 / (4 * (M : ℝ)) ≤ 1 / (4 * M) := le_rfl
  have hψ : 2 * ς ^ 2 / A ≤ 2 * (9 / 16) / M := by
    rw [div_le_div_iff₀ (by linarith) hM1]
    nlinarith only [hς2, hMA, sq_nonneg ς, hM1]
  have hth : 0 ≤ 1 / (12 * (M : ℝ)) := by positivity
  have hu3 : 4 * u ≤ 4 * (9 / 16 / M) := by linarith
  have key : (1 / (4 * (M : ℝ))) = (1 / 4) * (1 / M) := by field_simp
  have key2 : 1 / (12 * (M : ℝ)) = (1 / 12) * (1 / M) := by field_simp
  have key3 : 2 * (9 / 16) / (M : ℝ) = (9 / 8) * (1 / M) := by field_simp; ring
  have key4 : 4 * (9 / 16 / (M : ℝ)) = (9 / 4) * (1 / M) := by field_simp; ring
  have key5 : (12 : ℝ) / M = 12 * (1 / M) := by ring
  have hM1' : 0 ≤ 1 / (M : ℝ) := by positivity
  have hAl : A * Real.log M = M * Real.log M + 1 / 2 * Real.log M := by rw [hA]; ring
  have l4 := Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hsin.ne'
  have l2pi := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne'
  have l22 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [abs_le]
  constructor <;> linarith [lg1, lg2, lg3, hQlog, s1, s2, p1, p2, hAw1, hAw2, hlogA2, hψ, key, key2, key3, key4, key5,
    hM1', hu3, hu0, hth, hAl, l4, l2pi, l22]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.stirling_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stirling_rate

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.lin_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lin_euler

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
