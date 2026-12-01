module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelCut

/-! # A5 step (3.1g): the elementary integral and size bounds for the Jacobian error

`∫_T^N (A1 t^{-2/3} + A2 + A3 t^{-2}) dt ≤ 3 A1 N^{1/3} + A2 (N - T) + A3 / T`, the identity `k_tip² c² λ³ = 1`, and the consequence of the radius
clause `|a_{N+1}| < κ τ0/(2λ)`: `N^{1/3} ≤ k_tip √(50 τ0) c λ`.  Class: proved. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelErr

open UpperDesign UpperE1 FormalResearch.Special

/-- The error profile `A1 t^{-2/3} + A2 + A3 t^{-2}`. -/
noncomputable def errProf (A1 A2 A3 t : ℝ) : ℝ := A1 * t ^ (-(2 / 3) : ℝ) + A2 + A3 * t ^ (-2 : ℝ)

theorem e_integral {A1 A2 A3 T N : ℝ} (hA1 : 0 ≤ A1) (hA3 : 0 ≤ A3) (hT : 0 < T) (hTN : T ≤ N) :
    IntervalIntegrable (errProf A1 A2 A3) volume T N ∧
      ∫ t in T..N, errProf A1 A2 A3 t ≤ 3 * A1 * N ^ (1 / 3 : ℝ) + A2 * (N - T) + A3 / T := by
  have h0 : (0 : ℝ) ∉ Set.uIcc T N := by
    rw [uIcc_of_le hTN]; intro h; linarith only [h.1, hT]
  have i1 : IntervalIntegrable (fun t : ℝ => t ^ (-(2 / 3) : ℝ)) volume T N :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  have i3 : IntervalIntegrable (fun t : ℝ => t ^ (-2 : ℝ)) volume T N :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  have hint : IntervalIntegrable (errProf A1 A2 A3) volume T N :=
    ((i1.const_mul A1).add intervalIntegrable_const).add (i3.const_mul A3)
  refine ⟨hint, ?_⟩
  have e1 : ∫ t in T..N, t ^ (-(2 / 3) : ℝ) = (N ^ (1 / 3 : ℝ) - T ^ (1 / 3 : ℝ)) / (1 / 3) := by
    rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]; norm_num
  have e3 : ∫ t in T..N, t ^ (-2 : ℝ) = T⁻¹ - N⁻¹ := by
    rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
    have : ∀ x : ℝ, x ^ (-2 + 1 : ℝ) = x⁻¹ := fun x => by norm_num [Real.rpow_neg_one]
    rw [this, this]; ring
  have hN0 : 0 < N := hT.trans_le hTN
  have hTc : 0 ≤ T ^ (1 / 3 : ℝ) := (Real.rpow_pos_of_pos hT _).le
  have hNi : 0 ≤ N⁻¹ := by positivity
  have hTi : T⁻¹ = 1 / T := one_div T |>.symm
  unfold errProf
  rw [intervalIntegral.integral_add (((i1.const_mul A1).add intervalIntegrable_const)) (i3.const_mul A3),
    intervalIntegral.integral_add (i1.const_mul A1) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, e1, e3]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  rw [hTi]
  have : A3 * (1 / T - N⁻¹) ≤ A3 / T := by
    have : A3 * (1 / T - N⁻¹) = A3 / T - A3 * N⁻¹ := by ring
    rw [this]; nlinarith only [mul_nonneg hA3 hNi]
  have h2 : A1 * ((N ^ (1 / 3 : ℝ) - T ^ (1 / 3 : ℝ)) / (1 / 3)) ≤ 3 * A1 * N ^ (1 / 3 : ℝ) := by
    have : A1 * ((N ^ (1 / 3 : ℝ) - T ^ (1 / 3 : ℝ)) / (1 / 3)) =
      3 * A1 * N ^ (1 / 3 : ℝ) - 3 * A1 * T ^ (1 / 3 : ℝ) := by ring
    rw [this]; nlinarith only [mul_nonneg hA1 hTc]
  nlinarith only [this, h2]

theorem lam_cube {c : ℝ} (hc : 0 < c) : kTip ^ 2 * c ^ 2 * lam c ^ 3 = 1 := by
  have hk := kTip_pos
  rw [lam_eq hc]
  have h1 : (kTip ^ (-(2 / 3) : ℝ) * c ^ (-(2 / 3) : ℝ)) ^ 3 = kTip ^ (-2 : ℝ) * c ^ (-2 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (c ^ (-(2 / 3) : ℝ)), ← Real.rpow_mul hk.le,
      ← Real.rpow_mul hc.le]
    norm_num
  rw [h1]
  have h2 : kTip ^ (-2 : ℝ) = (kTip ^ 2)⁻¹ := by
    rw [Real.rpow_neg hk.le]; norm_cast
  have h3 : c ^ (-2 : ℝ) = (c ^ 2)⁻¹ := by
    rw [Real.rpow_neg hc.le]; norm_cast
  rw [h2, h3]
  field_simp

theorem cube_root_bound {c N τ0 : ℝ} (hc : 0 < c) (hN : 0 ≤ N) (hτ0 : 0 ≤ τ0)
    (h : lam c * N ^ (2 / 3 : ℝ) ≤ 50 * τ0) : N ^ (1 / 3 : ℝ) ≤ kTip * √(50 * τ0) * (c * lam c) := by
  have hk := kTip_pos
  have hla := UpperE7.lam_pos' hc
  have hu : (N ^ (1 / 3 : ℝ)) ^ 2 = N ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN]; norm_num
  have hu0 : 0 ≤ N ^ (1 / 3 : ℝ) := Real.rpow_nonneg hN _
  have hcl : 0 < c * lam c := by positivity
  have hcube := lam_cube hc
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hτ0]), hu]
  -- N^{2/3} ≤ 50 τ0 k² (cλ)² since k² c² λ³ = 1
  have : N ^ (2 / 3 : ℝ) = N ^ (2 / 3 : ℝ) * (kTip ^ 2 * c ^ 2 * lam c ^ 3) := by rw [hcube]; ring
  rw [this]
  have h2 : N ^ (2 / 3 : ℝ) * (kTip ^ 2 * c ^ 2 * lam c ^ 3) =
      (lam c * N ^ (2 / 3 : ℝ)) * (kTip ^ 2 * (c * lam c) ^ 2) := by ring
  rw [h2]
  have h3 : (lam c * N ^ (2 / 3 : ℝ)) * (kTip ^ 2 * (c * lam c) ^ 2) ≤ 50 * τ0 * (kTip ^ 2 * (c * lam c) ^ 2) :=
    mul_le_mul_of_nonneg_right h (by positivity)
  nlinarith only [h3]

theorem radius_to_N {c N τ0 : ℝ} {n : ℕ} (hc : 0 < c) (hn : N = n)
    (hR : |airyZero (n + 1)| < kappaComb * τ0 / (2 * lam c)) : lam c * N ^ (2 / 3 : ℝ) ≤ 50 * τ0 := by
  have hk := kappaComb_pos
  have hla := UpperE7.lam_pos' hc
  have hN0 : (0 : ℝ) ≤ N := by rw [hn]; exact Nat.cast_nonneg _
  have hnode := airySite_nodes (k := n + 1) (by omega)
  have hge := airySite_ge_rpow (a := ((n + 1 : ℕ) : ℝ)) (by push_cast; linarith only [hN0, hn])
  rw [hnode] at hge
  have hz : |airyZero (n + 1)| / kappaComb < τ0 / (2 * lam c) := by
    rw [div_lt_iff₀ hk]; calc _ < _ := hR
      _ = τ0 / (2 * lam c) * kappaComb := by ring
  have hmono : N ^ (2 / 3 : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hN0 (by push_cast; linarith only [hn]) (by norm_num)
  have h2 : N ^ (2 / 3 : ℝ) < 50 * (τ0 / lam c) := by
    have : τ0 / (2 * lam c) = τ0 / lam c / 2 := by field_simp
    rw [this] at hz
    linarith only [hge, hz, hmono]
  have : lam c * N ^ (2 / 3 : ℝ) ≤ lam c * (50 * (τ0 / lam c)) := mul_le_mul_of_nonneg_left h2.le hla.le
  calc _ ≤ _ := this
    _ = 50 * τ0 := by field_simp

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelErr.e_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e_integral

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelErr.cube_root_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cube_root_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelErr.radius_to_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radius_to_N

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5ModelErr
