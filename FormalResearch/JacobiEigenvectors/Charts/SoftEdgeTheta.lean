module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.SoftEdgeChain
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberChainCore

/-!
# Paper J, charts: soft-edge modulus sums (`theta_leW`, `theta_le`)

Source: Paper J `charts.tex` `thm:cha-PC`; `app_thmA.tex` Steps 1 and 5 (`prop:tha-W2`).

Proves the uniform modulus-sum bounds `Θ_h ≤ C_sum` (`Lm = 1`) for:
* `softChainW_theta_le`: the Step-1 Weber chain `chainW` on `[0, u_c - η/2]`;
* `sum_y_div_sqrt_turn` and `softChain_theta_le`: the three-patch soft chain `softChain` with
  odd-order weights `ρ_k = |ζ_k^2 - 4 μ̃| + |ζ_k| + h`, by an elementary algebraic telescoping sum.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Engine

/-! ## Section 1: Modulus sums (`theta_leW`, `theta_le`) -/

/-- For a Weber site with `Y^2 - 4 u ≥ c_F > 0`, `Mbal (-(k+1/2)) (Y / √h)^2 ≤ 2 √h / √c_F`. -/
lemma mbal_sq_le_weber {h Y cF : ℝ} {k : ℤ} (hh : 0 < h) (hcF : 0 < cF)
    (hforb : 4 * uNode h k + cF ≤ Y ^ 2) :
    Mbal (-((k : ℝ) + 1 / 2)) (Y / Real.sqrt h) ^ 2 ≤ 2 * Real.sqrt h / Real.sqrt cF := by
  have hk2_pos : 0 < k2 (-((k : ℝ) + 1 / 2)) (Y / Real.sqrt h) := k2_pos _ _
  have hsq : Mbal (-((k : ℝ) + 1 / 2)) (Y / Real.sqrt h) ^ 2 =
      (k2 (-((k : ℝ) + 1 / 2)) (Y / Real.sqrt h)) ^ (-(1 : ℝ) / 2) := by
    unfold Mbal
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk2_pos.le]
    norm_num
  rw [hsq, show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hk2_pos.le,
    ← Real.sqrt_eq_rpow]
  have hk2_ge : cF / (4 * h) ≤ k2 (-((k : ℝ) + 1 / 2)) (Y / Real.sqrt h) := by
    have h1 : |(Y / Real.sqrt h) ^ 2 / 4 + -((k : ℝ) + 1 / 2)| ≤
        k2 (-((k : ℝ) + 1 / 2)) (Y / Real.sqrt h) := le_max_left _ _
    have h2 : (Y / Real.sqrt h) ^ 2 / 4 + -((k : ℝ) + 1 / 2) = (Y ^ 2 - 4 * uNode h k) / (4 * h) := by
      rw [div_pow, Real.sq_sqrt hh.le]
      unfold uNode
      field_simp [hh.ne']
      ring
    rw [h2] at h1
    have hnum : cF ≤ Y ^ 2 - 4 * uNode h k := by linarith
    have hpos : 0 ≤ (Y ^ 2 - 4 * uNode h k) / (4 * h) := div_nonneg (by linarith) (by positivity)
    rw [abs_of_nonneg hpos] at h1
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans h1
  have hsqrt_le : Real.sqrt (cF / (4 * h)) ≤ Real.sqrt (k2 (-((k : ℝ) + 1 / 2)) (Y / Real.sqrt h)) :=
    Real.sqrt_le_sqrt hk2_ge
  have hsqrt_pos : 0 < Real.sqrt (cF / (4 * h)) := Real.sqrt_pos.mpr (by positivity)
  have hinv := inv_anti₀ hsqrt_pos hsqrt_le
  have hrhs : (Real.sqrt (cF / (4 * h)))⁻¹ = 2 * Real.sqrt h / Real.sqrt cF := by
    rw [Real.sqrt_div hcF.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num, inv_div]
  exact hinv.trans_eq hrhs

/-- Sum of `Mbal^2` on a forbidden Weber range `[0, m]`:
`√h * ∑_{k=0}^m Mbal(-(k+1/2), Y(u_k)/√h)^2 ≤ 2 * (((m : ℝ) + 1) * h) / √c_F`. -/
lemma sqrt_mul_sum_weber_mbal_sq {h cF : ℝ} {Yf : ℝ → ℝ} {m : ℤ}
    (hh : 0 < h) (hcF : 0 < cF) (hm : 0 ≤ m)
    (hforb : ∀ k ∈ Finset.Icc (0 : ℤ) m, 4 * uNode h k + cF ≤ Yf (uNode h k) ^ 2) :
    Real.sqrt h * ∑ k ∈ Finset.Icc (0 : ℤ) m,
        Mbal (-((k : ℝ) + 1 / 2)) (Yf (uNode h k) / Real.sqrt h) ^ 2
      ≤ 2 * (((m : ℝ) + 1) * h) / Real.sqrt cF := by
  have hsum : ∑ k ∈ Finset.Icc (0 : ℤ) m,
      Mbal (-((k : ℝ) + 1 / 2)) (Yf (uNode h k) / Real.sqrt h) ^ 2
      ≤ ((m : ℝ) + 1) * (2 * Real.sqrt h / Real.sqrt cF) := by
    calc ∑ k ∈ Finset.Icc (0 : ℤ) m,
          Mbal (-((k : ℝ) + 1 / 2)) (Yf (uNode h k) / Real.sqrt h) ^ 2
        ≤ ∑ _k ∈ Finset.Icc (0 : ℤ) m, (2 * Real.sqrt h / Real.sqrt cF) :=
          Finset.sum_le_sum fun k hk => mbal_sq_le_weber hh hcF (hforb k hk)
      _ = ((Finset.Icc (0 : ℤ) m).card : ℝ) * (2 * Real.sqrt h / Real.sqrt cF) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((m : ℝ) + 1) * (2 * Real.sqrt h / Real.sqrt cF) := by
          congr 1
          rw [Int.card_Icc, sub_zero]
          have h1 : (0 : ℤ) ≤ m + 1 := by omega
          have h2 : ((m + 1).toNat : ℤ) = m + 1 := Int.toNat_of_nonneg h1
          exact_mod_cast h2
  calc Real.sqrt h * ∑ k ∈ Finset.Icc (0 : ℤ) m,
        Mbal (-((k : ℝ) + 1 / 2)) (Yf (uNode h k) / Real.sqrt h) ^ 2
      ≤ Real.sqrt h * (((m : ℝ) + 1) * (2 * Real.sqrt h / Real.sqrt cF)) :=
        mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
    _ = 2 * (((m : ℝ) + 1) * (Real.sqrt h * Real.sqrt h)) / Real.sqrt cF := by ring
    _ = 2 * (((m : ℝ) + 1) * h) / Real.sqrt cF := by rw [Real.mul_self_sqrt hh.le]

/-- **Modulus sum `theta_leW`** for `weberChain` on `[0, u_c - η/2]`:
`Θ_h ≤ 2 * F.L / √c_F`. -/
theorem softChainW_theta_le {Par : Type*} (F : SymbolFamily Par) {c cF : ℝ}
    (Yf g0W : ℝ → ℝ) (pp qq : ℝ → ℝ → ℝ) (μ : Par) (X : ℝ) (N : ℕ)
    (hcF : 0 < cF) (hcL : c ≤ F.L)
    (hNR0 : 0 ≤ weberNR c (F.step N))
    (hforb : ∀ k ∈ Finset.Icc (0 : ℤ) (weberNR c (F.step N)),
      4 * uNode (F.step N) k + cF ≤ Yf (uNode (F.step N) k) ^ 2) :
    (weberChain F c Yf g0W pp qq μ X N).theta (F.step N) ≤ 2 * F.L / Real.sqrt cF := by
  set h := F.step N
  have hh : 0 < h := FormalResearch.JB.stepSize_pos F.L_pos N
  have hω : |(weberChain F c Yf g0W pp qq μ X N).ω 1 h| = Real.sqrt h := by
    simp [weberChain, omegaWeb, abs_of_pos (Real.sqrt_pos.mpr hh)]
  have hdiv : h / Real.sqrt h = Real.sqrt h := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hh).ne', Real.mul_self_sqrt hh.le]
  unfold LadderData.theta volTheta
  rw [hω, hdiv]
  simp only [weberChain, eqLo_one, Finset.Icc_self, Finset.sum_singleton, one_mul, one_ne_zero, ↓reduceIte]
  set nr := weberNR c h
  have hstep_eq : F.step N = h := rfl
  simp only [hstep_eq]
  rcases eq_or_lt_of_le hNR0 with hnr0 | hnr_pos
  · have hemp : Finset.Icc (0 : ℤ) (nr - 1) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]; omega
    rw [hemp, Finset.sum_empty, mul_zero]
    exact div_nonneg (by linarith [F.L_pos]) (Real.sqrt_nonneg _)
  · have hbound := sqrt_mul_sum_weber_mbal_sq hh hcF (m := nr - 1) (by omega)
      (fun k hk => hforb k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩))
    have hnr_le : (((nr - 1 : ℤ) : ℝ) + 1) * h ≤ F.L := by
      have hu := uNode_weberNR_le (c := c) hh
      unfold uNode at hu
      push_cast
      linarith
    calc Real.sqrt h * ∑ k ∈ Finset.Icc (0 : ℤ) (nr - 1),
          Mbal (-((k : ℝ) + 1 / 2)) (Yf (uNode h k) / Real.sqrt h) ^ 2
        ≤ 2 * ((((nr - 1 : ℤ) : ℝ) + 1) * h) / Real.sqrt cF := hbound
      _ ≤ 2 * F.L / Real.sqrt cF :=
          div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-! ### Algebraic telescoping bound for `h ∑ y_k / √d_k` -/

private lemma single_y_div_sqrt_le {y μt h M : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    h * (y / Real.sqrt (Real.sqrt ((y ^ 2 / 4 - μt) ^ 2 + h ^ 2))) ≤ M := by
  have hd_ge : h ≤ Real.sqrt ((y ^ 2 / 4 - μt) ^ 2 + h ^ 2) := by
    calc h = Real.sqrt (h ^ 2) := (Real.sqrt_sq hh.le).symm
      _ ≤ Real.sqrt ((y ^ 2 / 4 - μt) ^ 2 + h ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y ^ 2 / 4 - μt)])
  have hs_ge : Real.sqrt h ≤ Real.sqrt (Real.sqrt ((y ^ 2 / 4 - μt) ^ 2 + h ^ 2)) :=
    Real.sqrt_le_sqrt hd_ge
  have hs_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have h1 : y / Real.sqrt (Real.sqrt ((y ^ 2 / 4 - μt) ^ 2 + h ^ 2)) ≤ M / Real.sqrt h :=
    div_le_div₀ (by linarith) hyM hs_pos hs_ge
  calc h * (y / Real.sqrt (Real.sqrt ((y ^ 2 / 4 - μt) ^ 2 + h ^ 2)))
      ≤ h * (M / Real.sqrt h) := mul_le_mul_of_nonneg_left h1 hh.le
    _ = Real.sqrt h * M := by
        rw [← mul_div_assoc, mul_comm h M, mul_div_assoc]
        have : h / Real.sqrt h = Real.sqrt h := by
          rw [div_eq_iff hs_pos.ne', Real.mul_self_sqrt hh.le]
        rw [this, mul_comm]
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hh1) (by linarith)
    _ = M := one_mul M

private lemma y_div_sqrt_inner_telescope {y0 y1 δ μt h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (hy0 : 0 ≤ y0) (hstep : δ * h ≤ y1 - y0) (hy1_le : y1 ^ 2 / 4 ≤ μt) :
    h * (y0 / Real.sqrt (Real.sqrt ((y0 ^ 2 / 4 - μt) ^ 2 + h ^ 2)))
      ≤ (8 / δ) * (Real.sqrt (max (μt - y0 ^ 2 / 4) 0) - Real.sqrt (max (μt - y1 ^ 2 / 4) 0)) := by
  have hy0_lt : y0 < y1 := by nlinarith
  have hgap0 : 0 < μt - y0 ^ 2 / 4 := by nlinarith
  have hgap1 : 0 ≤ μt - y1 ^ 2 / 4 := by linarith
  rw [max_eq_left hgap0.le, max_eq_left hgap1]
  have hs0 : 0 < Real.sqrt (μt - y0 ^ 2 / 4) := Real.sqrt_pos.mpr hgap0
  have hs1 : 0 ≤ Real.sqrt (μt - y1 ^ 2 / 4) := Real.sqrt_nonneg _
  have hs1_le : Real.sqrt (μt - y1 ^ 2 / 4) ≤ Real.sqrt (μt - y0 ^ 2 / 4) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hdiff_id : (Real.sqrt (μt - y0 ^ 2 / 4) - Real.sqrt (μt - y1 ^ 2 / 4)) *
      (Real.sqrt (μt - y0 ^ 2 / 4) + Real.sqrt (μt - y1 ^ 2 / 4)) = (y1 ^ 2 - y0 ^ 2) / 4 := by
    have e : (Real.sqrt (μt - y0 ^ 2 / 4) - Real.sqrt (μt - y1 ^ 2 / 4)) *
        (Real.sqrt (μt - y0 ^ 2 / 4) + Real.sqrt (μt - y1 ^ 2 / 4)) =
        Real.sqrt (μt - y0 ^ 2 / 4) ^ 2 - Real.sqrt (μt - y1 ^ 2 / 4) ^ 2 := by ring
    rw [e, Real.sq_sqrt hgap0.le, Real.sq_sqrt hgap1]; ring
  have hdiff_ge : (y1 - y0) * y0 / (8 * Real.sqrt (μt - y0 ^ 2 / 4))
      ≤ Real.sqrt (μt - y0 ^ 2 / 4) - Real.sqrt (μt - y1 ^ 2 / 4) := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : (Real.sqrt (μt - y0 ^ 2 / 4) - Real.sqrt (μt - y1 ^ 2 / 4)) * (8 * Real.sqrt (μt - y0 ^ 2 / 4))
        ≥ (Real.sqrt (μt - y0 ^ 2 / 4) - Real.sqrt (μt - y1 ^ 2 / 4)) *
          (4 * (Real.sqrt (μt - y0 ^ 2 / 4) + Real.sqrt (μt - y1 ^ 2 / 4))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hprod : (Real.sqrt (μt - y0 ^ 2 / 4) - Real.sqrt (μt - y1 ^ 2 / 4)) *
        (4 * (Real.sqrt (μt - y0 ^ 2 / 4) + Real.sqrt (μt - y1 ^ 2 / 4))) = y1 ^ 2 - y0 ^ 2 := by
      linear_combination 4 * hdiff_id
    nlinarith [sq_nonneg (y1 - y0)]
  have hd_ge : μt - y0 ^ 2 / 4 ≤ Real.sqrt ((y0 ^ 2 / 4 - μt) ^ 2 + h ^ 2) := by
    calc μt - y0 ^ 2 / 4 = Real.sqrt ((μt - y0 ^ 2 / 4) ^ 2) := (Real.sqrt_sq hgap0.le).symm
      _ ≤ Real.sqrt ((y0 ^ 2 / 4 - μt) ^ 2 + h ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h])
  have hsd_ge : Real.sqrt (μt - y0 ^ 2 / 4) ≤ Real.sqrt (Real.sqrt ((y0 ^ 2 / 4 - μt) ^ 2 + h ^ 2)) :=
    Real.sqrt_le_sqrt hd_ge
  have h1 : h * (y0 / Real.sqrt (Real.sqrt ((y0 ^ 2 / 4 - μt) ^ 2 + h ^ 2)))
      ≤ h * (y0 / Real.sqrt (μt - y0 ^ 2 / 4)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hy0 hs0 hsd_ge) hh.le
  have h2 : h * (y0 / Real.sqrt (μt - y0 ^ 2 / 4))
      ≤ (8 / δ) * ((y1 - y0) * y0 / (8 * Real.sqrt (μt - y0 ^ 2 / 4))) := by
    have e : (8 / δ) * ((y1 - y0) * y0 / (8 * Real.sqrt (μt - y0 ^ 2 / 4)))
        = ((y1 - y0) / δ) * (y0 / Real.sqrt (μt - y0 ^ 2 / 4)) := by
      field_simp [hδ.ne', hs0.ne']
    rw [e]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hδ).mpr (by linarith)) (div_nonneg hy0 hs0.le)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hdiff_ge (by positivity)))

private lemma y_div_sqrt_outer_telescope {y0 y1 δ μt h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (hy0 : 0 ≤ y0) (hstep : δ * h ≤ y1 - y0) (hy0_ge : μt ≤ y0 ^ 2 / 4) :
    h * (y1 / Real.sqrt (Real.sqrt ((y1 ^ 2 / 4 - μt) ^ 2 + h ^ 2)))
      ≤ (8 / δ) * (Real.sqrt (max (y1 ^ 2 / 4 - μt) 0) - Real.sqrt (max (y0 ^ 2 / 4 - μt) 0)) := by
  have hy0_lt : y0 < y1 := by nlinarith
  have hgap1 : 0 < y1 ^ 2 / 4 - μt := by nlinarith
  have hgap0 : 0 ≤ y0 ^ 2 / 4 - μt := by linarith
  rw [max_eq_left hgap1.le, max_eq_left hgap0]
  have hs1 : 0 < Real.sqrt (y1 ^ 2 / 4 - μt) := Real.sqrt_pos.mpr hgap1
  have hs0 : 0 ≤ Real.sqrt (y0 ^ 2 / 4 - μt) := Real.sqrt_nonneg _
  have hs0_le : Real.sqrt (y0 ^ 2 / 4 - μt) ≤ Real.sqrt (y1 ^ 2 / 4 - μt) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hdiff_id : (Real.sqrt (y1 ^ 2 / 4 - μt) - Real.sqrt (y0 ^ 2 / 4 - μt)) *
      (Real.sqrt (y1 ^ 2 / 4 - μt) + Real.sqrt (y0 ^ 2 / 4 - μt)) = (y1 ^ 2 - y0 ^ 2) / 4 := by
    have e : (Real.sqrt (y1 ^ 2 / 4 - μt) - Real.sqrt (y0 ^ 2 / 4 - μt)) *
        (Real.sqrt (y1 ^ 2 / 4 - μt) + Real.sqrt (y0 ^ 2 / 4 - μt)) =
        Real.sqrt (y1 ^ 2 / 4 - μt) ^ 2 - Real.sqrt (y0 ^ 2 / 4 - μt) ^ 2 := by ring
    rw [e, Real.sq_sqrt hgap1.le, Real.sq_sqrt hgap0]; ring
  have hdiff_ge : (y1 - y0) * y1 / (8 * Real.sqrt (y1 ^ 2 / 4 - μt))
      ≤ Real.sqrt (y1 ^ 2 / 4 - μt) - Real.sqrt (y0 ^ 2 / 4 - μt) := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : (Real.sqrt (y1 ^ 2 / 4 - μt) - Real.sqrt (y0 ^ 2 / 4 - μt)) * (8 * Real.sqrt (y1 ^ 2 / 4 - μt))
        ≥ (Real.sqrt (y1 ^ 2 / 4 - μt) - Real.sqrt (y0 ^ 2 / 4 - μt)) *
          (4 * (Real.sqrt (y1 ^ 2 / 4 - μt) + Real.sqrt (y0 ^ 2 / 4 - μt))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hprod : (Real.sqrt (y1 ^ 2 / 4 - μt) - Real.sqrt (y0 ^ 2 / 4 - μt)) *
        (4 * (Real.sqrt (y1 ^ 2 / 4 - μt) + Real.sqrt (y0 ^ 2 / 4 - μt))) = y1 ^ 2 - y0 ^ 2 := by
      linear_combination 4 * hdiff_id
    nlinarith
  have hd_ge : y1 ^ 2 / 4 - μt ≤ Real.sqrt ((y1 ^ 2 / 4 - μt) ^ 2 + h ^ 2) := by
    calc y1 ^ 2 / 4 - μt = Real.sqrt ((y1 ^ 2 / 4 - μt) ^ 2) := (Real.sqrt_sq hgap1.le).symm
      _ ≤ Real.sqrt ((y1 ^ 2 / 4 - μt) ^ 2 + h ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h])
  have hsd_ge : Real.sqrt (y1 ^ 2 / 4 - μt) ≤ Real.sqrt (Real.sqrt ((y1 ^ 2 / 4 - μt) ^ 2 + h ^ 2)) :=
    Real.sqrt_le_sqrt hd_ge
  have h1 : h * (y1 / Real.sqrt (Real.sqrt ((y1 ^ 2 / 4 - μt) ^ 2 + h ^ 2)))
      ≤ h * (y1 / Real.sqrt (y1 ^ 2 / 4 - μt)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith) hs1 hsd_ge) hh.le
  have h2 : h * (y1 / Real.sqrt (y1 ^ 2 / 4 - μt))
      ≤ (8 / δ) * ((y1 - y0) * y1 / (8 * Real.sqrt (y1 ^ 2 / 4 - μt))) := by
    have e : (8 / δ) * ((y1 - y0) * y1 / (8 * Real.sqrt (y1 ^ 2 / 4 - μt)))
        = ((y1 - y0) / δ) * (y1 / Real.sqrt (y1 ^ 2 / 4 - μt)) := by
      field_simp [hδ.ne', hs1.ne']
    rw [e]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hδ).mpr (by linarith)) (div_nonneg (by linarith) hs1.le)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hdiff_ge (by positivity)))

/-- Telescoping sum over `Finset.Icc a b` for `ℤ`:
`∑ k ∈ Icc a b, (f (k + 1) - f k) = f (b + 1) - f a` when `a ≤ b`. -/
private lemma sum_Icc_int_sub {a b : ℤ} (hab : a ≤ b) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc a b, (f (k + 1) - f k) = f (b + 1) - f a := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb : b = a + n := by omega
  subst hb
  clear hab hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc a (a + ↑(n + 1)) = insert (a + ↑n + 1) (Finset.Icc a (a + ↑n)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    push_cast
    ring

/-- Monotonicity on `Icc a b` from step lower bound `f k ≤ f (k + 1)`. -/
private lemma int_mono_of_step {a b : ℤ} {f : ℤ → ℝ}
    (hstep : ∀ k ∈ Finset.Icc a (b - 1), f k ≤ f (k + 1)) :
    ∀ ⦃i j : ℤ⦄, a ≤ i → i ≤ j → j ≤ b → f i ≤ f j := by
  intro i j hai hij hjb
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hij)
  have hj : j = i + n := by omega
  subst hj
  clear hij hn
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := hstep (i + ↑n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have e : i + ↑(n + 1) = i + ↑n + 1 := by omega
    rw [e]
    exact h1.trans h2

/-- **Elementary integral-free bound for `h ∑ y_k / √d_k`**:
for a non-negative sequence `0 ≤ y_k ≤ M` on `Icc a b` with uniform step `y_{k+1} - y_k ≥ δ h`,
`h ∑_{k ∈ Icc a b} y_k / √(√((y_k^2/4 - μ̃)^2 + h^2))` is uniformly bounded in `(h, μ̃)`. -/
lemma sum_y_div_sqrt_turn {a b : ℤ} {y : ℤ → ℝ} {δ μt h M : ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hh1 : h ≤ 1) (hM : 0 ≤ M)
    (hy0 : ∀ k ∈ Finset.Icc a b, 0 ≤ y k)
    (hyM : ∀ k ∈ Finset.Icc a b, y k ≤ M)
    (hstep : ∀ k ∈ Finset.Icc a (b - 1), δ * h ≤ y (k + 1) - y k) :
    h * ∑ k ∈ Finset.Icc a b, y k / Real.sqrt (Real.sqrt ((y k ^ 2 / 4 - μt) ^ 2 + h ^ 2))
      ≤ max (2 * (M / δ + 1)) ((8 / δ) * (Real.sqrt (max μt 0) + M / 2) + 4 * M) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty_of_lt hab, Finset.sum_empty, mul_zero]
    exact le_max_of_le_left (by positivity)
  push Not at hab
  by_cases hμt : μt ≤ 0
  · refine le_max_of_le_left ?_
    have hterm : ∀ k ∈ Finset.Icc a b,
        y k / Real.sqrt (Real.sqrt ((y k ^ 2 / 4 - μt) ^ 2 + h ^ 2)) ≤ 2 := by
      intro k hk
      have hyk := hy0 k hk
      have hd_ge : y k ^ 2 / 4 ≤ Real.sqrt ((y k ^ 2 / 4 - μt) ^ 2 + h ^ 2) := by
        have hnn : 0 ≤ y k ^ 2 / 4 - μt := by nlinarith
        calc y k ^ 2 / 4 ≤ y k ^ 2 / 4 - μt := by linarith
          _ = Real.sqrt ((y k ^ 2 / 4 - μt) ^ 2) := (Real.sqrt_sq hnn).symm
          _ ≤ Real.sqrt ((y k ^ 2 / 4 - μt) ^ 2 + h ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h])
      have hsd_ge : y k / 2 ≤ Real.sqrt (Real.sqrt ((y k ^ 2 / 4 - μt) ^ 2 + h ^ 2)) := by
        have e : Real.sqrt (y k ^ 2 / 4) = y k / 2 := by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hyk, show Real.sqrt 4 = 2 by norm_num]
        rw [← e]
        exact Real.sqrt_le_sqrt hd_ge
      have hsd_pos : 0 < Real.sqrt (Real.sqrt ((y k ^ 2 / 4 - μt) ^ 2 + h ^ 2)) :=
        Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      rw [div_le_iff₀ hsd_pos]
      linarith
    have hcard_bound : ((Finset.Icc a b).card : ℝ) * h ≤ M / δ + 1 := by
      have htel : ∑ k ∈ Finset.Icc a (b - 1), (δ * h) ≤ y b - y a := by
        by_cases hba : a = b
        · subst hba
          rw [Finset.Icc_eq_empty_of_lt (by omega : a - 1 < a), Finset.sum_empty, sub_self]
        · have h1 := Finset.sum_le_sum hstep
          rw [sum_Icc_int_sub (by omega : a ≤ b - 1) y, sub_add_cancel] at h1
          exact h1
      have hcard_eq : ((Finset.Icc a b).card : ℝ) = ((Finset.Icc a (b - 1)).card : ℝ) + 1 := by
        rw [Int.card_Icc, Int.card_Icc]
        have h1 : (0 : ℤ) ≤ b + 1 - a := by omega
        have h2 : (0 : ℤ) ≤ b - 1 + 1 - a := by omega
        have e1 : ((b + 1 - a).toNat : ℤ) = b + 1 - a := Int.toNat_of_nonneg h1
        have e2 : ((b - 1 + 1 - a).toNat : ℤ) = b - 1 + 1 - a := Int.toNat_of_nonneg h2
        have e3 : ((b + 1 - a).toNat : ℤ) = ((b - 1 + 1 - a).toNat : ℤ) + 1 := by omega
        exact_mod_cast e3
      rw [Finset.sum_const, nsmul_eq_mul] at htel
      have hya := hy0 a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
      have hyb := hyM b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
      have hleM : ((Finset.Icc a (b - 1)).card : ℝ) * h ≤ M / δ := by
        rw [le_div_iff₀ hδ]; nlinarith
      rw [hcard_eq, add_mul, one_mul]
      linarith
    calc h * ∑ k ∈ Finset.Icc a b, y k / Real.sqrt (Real.sqrt ((y k ^ 2 / 4 - μt) ^ 2 + h ^ 2))
        ≤ h * ∑ _k ∈ Finset.Icc a b, (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hh.le
      _ = 2 * (((Finset.Icc a b).card : ℝ) * h) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * (M / δ + 1) := by linarith
  · push Not at hμt
    refine le_max_of_le_right ?_
    rw [Finset.mul_sum]
    by_cases hsmall : b ≤ a + 1
    · have hcard : ((Finset.Icc a b).card : ℝ) ≤ 2 := by
        rw [Int.card_Icc]
        have : (b + 1 - a).toNat ≤ 2 := by omega
        exact_mod_cast this
      calc ∑ k ∈ Finset.Icc a b, h * (y k / Real.sqrt (Real.sqrt ((y k ^ 2 / 4 - μt) ^ 2 + h ^ 2)))
          ≤ ∑ _k ∈ Finset.Icc a b, M :=
            Finset.sum_le_sum fun k hk => single_y_div_sqrt_le hh hh1 (hy0 k hk) (hyM k hk)
        _ = ((Finset.Icc a b).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * M := by nlinarith
        _ ≤ (8 / δ) * (Real.sqrt (max μt 0) + M / 2) + 4 * M := by
            have : 0 ≤ (8 / δ) * (Real.sqrt (max μt 0) + M / 2) := by positivity
            linarith
    · push Not at hsmall
      have hsplit : ∑ k ∈ Finset.Icc a b,
            h * (y k / Real.sqrt (Real.sqrt ((y k ^ 2 / 4 - μt) ^ 2 + h ^ 2)))
          = h * (y a / Real.sqrt (Real.sqrt ((y a ^ 2 / 4 - μt) ^ 2 + h ^ 2)))
            + h * (y b / Real.sqrt (Real.sqrt ((y b ^ 2 / 4 - μt) ^ 2 + h ^ 2)))
            + ∑ k ∈ Finset.Icc (a + 1) (b - 1),
                h * (y k / Real.sqrt (Real.sqrt ((y k ^ 2 / 4 - μt) ^ 2 + h ^ 2))) := by
        have h1 : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h2 : Finset.Icc (a + 1) b = insert b (Finset.Icc (a + 1) (b - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        ring
      rw [hsplit]
      have ha_bd := single_y_div_sqrt_le (μt := μt) hh hh1
        (hy0 a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)) (hyM a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
      have hb_bd := single_y_div_sqrt_le (μt := μt) hh hh1
        (hy0 b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)) (hyM b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))
      have hy_mono : ∀ ⦃i j : ℤ⦄, a ≤ i → i ≤ j → j ≤ b → y i ≤ y j :=
        int_mono_of_step fun k hk => by linarith [hstep k hk, mul_pos hδ hh]
      let FinP : ℤ → ℝ := fun k => Real.sqrt (max (μt - y k ^ 2 / 4) 0)
      let FoutP : ℤ → ℝ := fun k => Real.sqrt (max (y k ^ 2 / 4 - μt) 0)
      have hFin_nonneg : ∀ k ∈ Finset.Icc (a + 1) (b - 1), 0 ≤ FinP k - FinP (k + 1) := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        have hyk := hy0 k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hyk1 := hy_mono (by omega) (by omega : k ≤ k + 1) (by omega)
        dsimp [FinP]
        have : max (μt - y (k + 1) ^ 2 / 4) 0 ≤ max (μt - y k ^ 2 / 4) 0 :=
          max_le_max (by nlinarith) le_rfl
        linarith [Real.sqrt_le_sqrt this]
      have hFout_nonneg : ∀ k ∈ Finset.Icc (a + 1) (b - 1), 0 ≤ FoutP k - FoutP (k - 1) := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        have hyk0 := hy0 (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hyk := hy_mono (by omega) (by omega : k - 1 ≤ k) (by omega)
        dsimp [FoutP]
        have : max (y (k - 1) ^ 2 / 4 - μt) 0 ≤ max (y k ^ 2 / 4 - μt) 0 :=
          max_le_max (by nlinarith) le_rfl
        linarith [Real.sqrt_le_sqrt this]
      let E : Finset ℤ := (Finset.Icc (a + 1) (b - 1)).filter
        (fun k => y (k - 1) ^ 2 / 4 < μt ∧ μt < y (k + 1) ^ 2 / 4)
      have hE_card : E.card ≤ 2 := by
        by_contra hgt
        push Not at hgt
        have hmin_mem : E.min' (Finset.card_pos.mp (by omega)) ∈ E := Finset.min'_mem E _
        have hmax_mem : E.max' (Finset.card_pos.mp (by omega)) ∈ E := Finset.max'_mem E _
        set k1 := E.min' (Finset.card_pos.mp (by omega))
        set k3 := E.max' (Finset.card_pos.mp (by omega))
        have hk13 : k1 + 2 ≤ k3 := by
          have hsub : E ⊆ Finset.Icc k1 k3 := fun x hx =>
            Finset.mem_Icc.mpr ⟨Finset.min'_le E x hx, Finset.le_max' E x hx⟩
          have hc := Finset.card_le_card hsub
          rw [Int.card_Icc] at hc
          omega
        have hk1E := (Finset.mem_filter.mp hmin_mem)
        have hk3E := (Finset.mem_filter.mp hmax_mem)
        have h1m := Finset.mem_Icc.mp hk1E.1
        have h3m := Finset.mem_Icc.mp hk3E.1
        have hy_le := hy_mono (by omega : a ≤ k1 + 1) (by omega : k1 + 1 ≤ k3 - 1) (by omega : k3 - 1 ≤ b)
        have hy1_nn := hy0 (k1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        nlinarith [hk1E.2.2, hk3E.2.1]
      have hterm_int : ∀ k ∈ Finset.Icc (a + 1) (b - 1),
          h * (y k / Real.sqrt (Real.sqrt ((y k ^ 2 / 4 - μt) ^ 2 + h ^ 2)))
            ≤ (8 / δ) * (FinP k - FinP (k + 1)) + (8 / δ) * (FoutP k - FoutP (k - 1))
              + if k ∈ E then M else 0 := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        have hnn1 : 0 ≤ (8 / δ) * (FinP k - FinP (k + 1)) :=
          mul_nonneg (by positivity) (hFin_nonneg k hk)
        have hnn2 : 0 ≤ (8 / δ) * (FoutP k - FoutP (k - 1)) :=
          mul_nonneg (by positivity) (hFout_nonneg k hk)
        have hnn3 : 0 ≤ if k ∈ E then M else 0 := by split_ifs <;> linarith
        by_cases h1 : y (k + 1) ^ 2 / 4 ≤ μt
        · have hb := y_div_sqrt_inner_telescope hδ hh
            (hy0 k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
            (hstep k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) h1
          linarith
        · by_cases h2 : μt ≤ y (k - 1) ^ 2 / 4
          · have hb := y_div_sqrt_outer_telescope hδ hh
              (hy0 (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
              (by simpa [sub_add_cancel] using hstep (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) h2
            linarith
          · push Not at h1 h2
            have hkE : k ∈ E := Finset.mem_filter.mpr ⟨hk, h2, h1⟩
            rw [ite_eq_left hkE]
            have hb := single_y_div_sqrt_le (μt := μt) hh hh1
              (hy0 k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
              (hyM k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
            linarith
      have hsum_int : ∑ k ∈ Finset.Icc (a + 1) (b - 1),
            h * (y k / Real.sqrt (Real.sqrt ((y k ^ 2 / 4 - μt) ^ 2 + h ^ 2)))
          ≤ (8 / δ) * (∑ k ∈ Finset.Icc (a + 1) (b - 1), (FinP k - FinP (k + 1)))
            + (8 / δ) * (∑ k ∈ Finset.Icc (a + 1) (b - 1), (FoutP k - FoutP (k - 1)))
            + ∑ k ∈ Finset.Icc (a + 1) (b - 1), (if k ∈ E then M else 0) := by
        calc ∑ k ∈ Finset.Icc (a + 1) (b - 1),
              h * (y k / Real.sqrt (Real.sqrt ((y k ^ 2 / 4 - μt) ^ 2 + h ^ 2)))
            ≤ ∑ k ∈ Finset.Icc (a + 1) (b - 1),
                ((8 / δ) * (FinP k - FinP (k + 1)) + (8 / δ) * (FoutP k - FoutP (k - 1))
                  + if k ∈ E then M else 0) := Finset.sum_le_sum hterm_int
          _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have htel1 : ∑ k ∈ Finset.Icc (a + 1) (b - 1), (FinP k - FinP (k + 1)) ≤ Real.sqrt (max μt 0) := by
        have hneg : ∑ k ∈ Finset.Icc (a + 1) (b - 1), (FinP k - FinP (k + 1))
            = -(∑ k ∈ Finset.Icc (a + 1) (b - 1), (FinP (k + 1) - FinP k)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hneg, sum_Icc_int_sub (by omega : a + 1 ≤ b - 1) FinP, sub_add_cancel]
        have hF_nn : 0 ≤ FinP b := Real.sqrt_nonneg _
        have hF_le : FinP (a + 1) ≤ Real.sqrt (max μt 0) := by
          dsimp [FinP]
          exact Real.sqrt_le_sqrt (max_le_max (by nlinarith) le_rfl)
        linarith
      have htel2 : ∑ k ∈ Finset.Icc (a + 1) (b - 1), (FoutP k - FoutP (k - 1)) ≤ M / 2 := by
        have hshift : ∑ k ∈ Finset.Icc (a + 1) (b - 1), (FoutP k - FoutP (k - 1))
            = ∑ k ∈ Finset.Icc a (b - 2), (FoutP (k + 1) - FoutP k) := by
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
          · intro k1 _ k2 _ h; omega
          · intro j hj; refine ⟨j + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro k _; simp [sub_add_cancel]
        rw [hshift, sum_Icc_int_sub (by omega : a ≤ b - 2) FoutP]
        have hF_nn : 0 ≤ FoutP a := Real.sqrt_nonneg _
        have hF_le : FoutP (b - 2 + 1) ≤ M / 2 := by
          dsimp [FoutP]
          have hyb1 := hy0 (b - 2 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hyb1M := hyM (b - 2 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hsq : max (y (b - 2 + 1) ^ 2 / 4 - μt) 0 ≤ (M / 2) ^ 2 := by
            rw [max_le_iff]
            exact ⟨by nlinarith, sq_nonneg _⟩
          calc Real.sqrt (max (y (b - 2 + 1) ^ 2 / 4 - μt) 0)
              ≤ Real.sqrt ((M / 2) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = M / 2 := Real.sqrt_sq (by linarith)
        linarith
      have hexcept : ∑ k ∈ Finset.Icc (a + 1) (b - 1), (if k ∈ E then M else 0) ≤ 2 * M := by
        rw [Finset.sum_ite_mem]
        have hinter : Finset.Icc (a + 1) (b - 1) ∩ E = E :=
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
        rw [hinter, Finset.sum_const, nsmul_eq_mul]
        have hEc : (E.card : ℝ) ≤ 2 := by exact_mod_cast hE_card
        nlinarith
      have h8 : 0 < 8 / δ := by positivity
      calc h * (y a / Real.sqrt (Real.sqrt ((y a ^ 2 / 4 - μt) ^ 2 + h ^ 2)))
            + h * (y b / Real.sqrt (Real.sqrt ((y b ^ 2 / 4 - μt) ^ 2 + h ^ 2)))
            + ∑ k ∈ Finset.Icc (a + 1) (b - 1),
                h * (y k / Real.sqrt (Real.sqrt ((y k ^ 2 / 4 - μt) ^ 2 + h ^ 2)))
          ≤ M + M + ((8 / δ) * Real.sqrt (max μt 0) + (8 / δ) * (M / 2) + 2 * M) := by
            have h1 := mul_le_mul_of_nonneg_left htel1 h8.le
            have h2 := mul_le_mul_of_nonneg_left htel2 h8.le
            linarith
        _ = (8 / δ) * (Real.sqrt (max μt 0) + M / 2) + 4 * M := by ring

/-- Explicit uniform constant `C_sum` for `softChain_theta_le` and `softChainW_theta_le`. -/
def softThetaCsum (L η dm cF CZ Cmu : ℝ) : ℝ :=
  2 * (L + 1) / Real.sqrt cF
    + 2 * (4 * (4 * η + 2) * Real.sqrt (CZ ^ 2 / 4 + 2 * Cmu)
      + (4 * η + 2)
      + 2 * max (2 * (CZ / dm + 1)) ((8 / dm) * (Real.sqrt (2 * Cmu) + CZ / 2) + 4 * CZ))

lemma softThetaCsum_nonneg {L η dm cF CZ Cmu : ℝ}
    (hL : 0 < L) (hη : 0 < η) (hdm : 0 < dm) (hcF : 0 < cF) (hCZ : 0 ≤ CZ) (_hCmu : 0 ≤ Cmu) :
    0 ≤ softThetaCsum L η dm cF CZ Cmu := by
  unfold softThetaCsum
  have h1 : 0 ≤ 2 * (L + 1) / Real.sqrt cF := by positivity
  have h2 : 0 ≤ 4 * (4 * η + 2) * Real.sqrt (CZ ^ 2 / 4 + 2 * Cmu) := by positivity
  have h3 : 0 ≤ 4 * η + 2 := by positivity
  have h4 : 0 ≤ max (2 * (CZ / dm + 1)) ((8 / dm) * (Real.sqrt (2 * Cmu) + CZ / 2) + 4 * CZ) :=
    le_max_of_le_left (by positivity)
  linarith

/-- **Modulus sum `theta_le`** for the three-patch `softChain` with odd-order weights `softRho`:
`Θ_h ≤ softThetaCsum F.L η dm cF CZ Cmu` (`Lm = 1`). -/
theorem softChain_theta_le {Par : Type*} (F : SymbolFamily Par) {uc η dm cF CZ Cmu : ℝ}
    (Yf g0W ζf : ℝ → ℝ) (muS : ℕ → ℝ) (g0PC : ℝ → ℝ) (μ : Par) (X : ℝ) (N : ℕ)
    (hη : 0 < η) (hdm : 0 < dm) (hcF : 0 < cF) (hCZ : 0 ≤ CZ) (hCmu : 0 ≤ Cmu)
    (hh1 : F.step N ≤ 1) (hucL : uc + 2 * η < F.L)
    (hj1_pos : 0 < weberNR (uc - η) (F.step N))
    (hj12 : weberNR (uc - η) (F.step N) < softJ2 ζf uc η (F.step N))
    (hj2_nr : softJ2 ζf uc η (F.step N) + 2 ≤ weberNR (uc + 2 * η) (F.step N))
    (hforb : ∀ k ∈ Finset.Icc (0 : ℤ) (weberNR (uc - η) (F.step N)),
      4 * uNode (F.step N) k + cF ≤ Yf (uNode (F.step N) k) ^ 2)
    (hζ_bd : ∀ k ∈ Finset.Icc (weberNR (uc - η) (F.step N) + 1) (weberNR (uc + 2 * η) (F.step N) - 1),
      |ζf (uNode (F.step N) k - uc)| ≤ CZ)
    (hζ_step : ∀ k ∈ Finset.Icc (weberNR (uc - η) (F.step N) + 1) (weberNR (uc + 2 * η) (F.step N) - 2),
      dm * F.step N ≤ ζf (uNode (F.step N) (k + 1) - uc) - ζf (uNode (F.step N) k - uc))
    (hζ_j2_le : ζf (uNode (F.step N) (softJ2 ζf uc η (F.step N)) - uc) ≤ 0)
    (hζ_j2_gt : 0 < ζf (uNode (F.step N) (softJ2 ζf uc η (F.step N) + 1) - uc))
    (hmu0 : |muS 0| ≤ Cmu) (hmu1 : |muS 1| ≤ Cmu) :
    (softChain F uc η Yf g0W ζf muS g0PC μ X N).theta (F.step N)
      ≤ softThetaCsum F.L η dm cF CZ Cmu := by
  set h := F.step N
  have hh : 0 < h := FormalResearch.JB.stepSize_pos F.L_pos N
  set j1 := weberNR (uc - η) h
  set j2 := softJ2 ζf uc η h
  set nr := weberNR (uc + 2 * η) h
  set μt := muEvenPoly muS 2 h
  set a := -(μt / h)
  have hμt_eq : μt = muS 0 + h ^ 2 * muS 1 := by
    dsimp only [μt, muEvenPoly]
    have e : Finset.Icc 1 (2 / 2) = {1} := by decide
    rw [e, Finset.sum_singleton, mul_one]
  have hμt_abs : |μt| ≤ 2 * Cmu := by
    rw [hμt_eq]
    have hsq1 : h ^ 2 ≤ 1 := by nlinarith
    calc |muS 0 + h ^ 2 * muS 1|
        ≤ |muS 0| + |h ^ 2 * muS 1| := abs_add_le _ _
      _ = |muS 0| + h ^ 2 * |muS 1| := by rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
      _ ≤ Cmu + 1 * Cmu := by nlinarith
      _ = 2 * Cmu := by ring
  have hω : |(softChain F uc η Yf g0W ζf muS g0PC μ X N).ω 1 h| = Real.sqrt h := by
    simp [softChain, omegaWeb, abs_of_pos (Real.sqrt_pos.mpr hh)]
  have hdiv : h / Real.sqrt h = Real.sqrt h := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hh).ne', Real.mul_self_sqrt hh.le]
  unfold LadderData.theta volTheta
  rw [hω, hdiv]
  have hP3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  change Real.sqrt h * ∑ p ∈ Finset.Icc 1 3,
      ∑ k ∈ Finset.Icc (eqLo 0 (softChain F uc η Yf g0W ζf muS g0PC μ X N).jj p)
        ((softChain F uc η Yf g0W ζf muS g0PC μ X N).jj p),
      (softChain F uc η Yf g0W ζf muS g0PC μ X N).ρ k *
        (softChain F uc η Yf g0W ζf muS g0PC μ X N).M k ^ 2 ≤ _
  rw [hP3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hjj1 : (softChain F uc η Yf g0W ζf muS g0PC μ X N).jj 1 = j1 := rfl
  have hjj2 : (softChain F uc η Yf g0W ζf muS g0PC μ X N).jj 2 = j2 := rfl
  have hjj3 : (softChain F uc η Yf g0W ζf muS g0PC μ X N).jj 3 = nr - 1 := rfl
  rw [eqLo_one, eqLo_succ _ _ 1 le_rfl, eqLo_succ _ _ 2 (by norm_num), hjj1, hjj2, hjj3,
    mul_add, mul_add]
  have hP1 : Real.sqrt h * ∑ k ∈ Finset.Icc (0 : ℤ) j1,
      (softChain F uc η Yf g0W ζf muS g0PC μ X N).ρ k *
        (softChain F uc η Yf g0W ζf muS g0PC μ X N).M k ^ 2
      ≤ 2 * (F.L + 1) / Real.sqrt cF := by
    have hcongr : ∑ k ∈ Finset.Icc (0 : ℤ) j1,
        (softChain F uc η Yf g0W ζf muS g0PC μ X N).ρ k *
          (softChain F uc η Yf g0W ζf muS g0PC μ X N).M k ^ 2
        = ∑ k ∈ Finset.Icc (0 : ℤ) j1,
          Mbal (-((k : ℝ) + 1 / 2)) (Yf (uNode h k) / Real.sqrt h) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj1 : k ≤ j1 := (Finset.mem_Icc.mp hk).2
      change softRho ζf uc μt h j1 k * (if k ≤ j1 then _ else _) ^ 2 = _
      simp only [softRho, hkj1, ↓reduceIte, one_mul]
      rfl
    rw [hcongr]
    have hb := sqrt_mul_sum_weber_mbal_sq hh hcF hj1_pos.le hforb
    have hj1_le : (((j1 : ℝ) + 1) * h) ≤ F.L + 1 := by
      have hu := uNode_weberNR_le (c := uc - η) hh
      unfold uNode at hu
      linarith
    exact hb.trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  let z : ℤ → ℝ := fun k => ζf (uNode h k - uc)
  let dk : ℤ → ℝ := fun k => Real.sqrt ((z k ^ 2 / 4 - μt) ^ 2 + h ^ 2)
  have hpc_term : ∀ k : ℤ, j1 + 1 ≤ k →
      Real.sqrt h * ((softChain F uc η Yf g0W ζf muS g0PC μ X N).ρ k *
        (softChain F uc η Yf g0W ζf muS g0PC μ X N).M k ^ 2)
      ≤ 2 * (h * (4 * |z k ^ 2 / 4 - μt| / Real.sqrt (dk k))
        + h * (|z k| / Real.sqrt (dk k))
        + h * (h / Real.sqrt (dk k))) := by
    intro k hk
    have hkj1 : ¬ k ≤ j1 := by omega
    change Real.sqrt h * (softRho ζf uc μt h j1 k * (if k ≤ j1 then _ else _) ^ 2) ≤ _
    simp only [softRho, hkj1, ↓reduceIte]
    have hk2_pos : 0 < k2 a (z k / Real.sqrt h) := k2_pos _ _
    have hMsq : Mbal a (z k / Real.sqrt h) ^ 2 = (Real.sqrt (k2 a (z k / Real.sqrt h)))⁻¹ := by
      unfold Mbal
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk2_pos.le]
      norm_num
      rw [Real.rpow_neg hk2_pos.le, ← Real.sqrt_eq_rpow]
    have hhk2_ge : max |z k ^ 2 / 4 - μt| h ≤ h * k2 a (z k / Real.sqrt h) := by
      unfold k2
      rw [mul_max_of_nonneg _ _ hh.le]
      have e : (z k / Real.sqrt h) ^ 2 / 4 + a = (z k ^ 2 / 4 - μt) / h := by
        rw [div_pow, Real.sq_sqrt hh.le]
        dsimp only [a]
        field_simp [hh.ne']
        ring
      rw [e, abs_div, abs_of_pos hh, mul_div_cancel₀ _ hh.ne']
      refine max_le_max le_rfl ?_
      have hge1 : (1 : ℝ) ≤ max |a| 1 ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow (le_max_right _ _) (by norm_num)
      exact le_mul_of_one_le_right hh.le hge1
    have hdk_le : dk k ≤ 2 * (h * k2 a (z k / Real.sqrt h)) := by
      dsimp only [dk]
      have hsq : (z k ^ 2 / 4 - μt) ^ 2 + h ^ 2 ≤ (2 * max |z k ^ 2 / 4 - μt| h) ^ 2 := by
        have h1 : |z k ^ 2 / 4 - μt| ≤ max |z k ^ 2 / 4 - μt| h := le_max_left _ _
        have h2 : h ≤ max |z k ^ 2 / 4 - μt| h := le_max_right _ _
        have hm : 0 ≤ max |z k ^ 2 / 4 - μt| h := le_trans hh.le h2
        rw [← sq_abs (z k ^ 2 / 4 - μt)]
        nlinarith only [h1, h2, hm, abs_nonneg (z k ^ 2 / 4 - μt), hh]
      calc Real.sqrt ((z k ^ 2 / 4 - μt) ^ 2 + h ^ 2)
          ≤ Real.sqrt ((2 * max |z k ^ 2 / 4 - μt| h) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * max |z k ^ 2 / 4 - μt| h := Real.sqrt_sq (by positivity)
        _ ≤ 2 * (h * k2 a (z k / Real.sqrt h)) := by linarith only [hhk2_ge]
    have hsqrt_le : Real.sqrt (dk k) ≤ 2 * Real.sqrt (h * k2 a (z k / Real.sqrt h)) := by
      have h1 : dk k ≤ 4 * (h * k2 a (z k / Real.sqrt h)) := by
        have hp := mul_pos hh hk2_pos
        linarith only [hdk_le, hp]
      calc Real.sqrt (dk k) ≤ Real.sqrt (4 * (h * k2 a (z k / Real.sqrt h))) := Real.sqrt_le_sqrt h1
        _ = 2 * Real.sqrt (h * k2 a (z k / Real.sqrt h)) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    have hinv_le : Real.sqrt h / Real.sqrt (h * k2 a (z k / Real.sqrt h))
        ≤ 2 * (Real.sqrt h / Real.sqrt (dk k)) := by
      have hs1 : 0 < Real.sqrt (h * k2 a (z k / Real.sqrt h)) := Real.sqrt_pos.mpr (mul_pos hh hk2_pos)
      have hs2 : 0 < Real.sqrt (dk k) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      rw [show 2 * (Real.sqrt h / Real.sqrt (dk k)) = (2 * Real.sqrt h) / Real.sqrt (dk k) by ring,
        div_le_div_iff₀ hs1 hs2]
      have := mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg h)
      linarith
    have hsqrt_rel : (Real.sqrt (k2 a (z k / Real.sqrt h)))⁻¹
        = Real.sqrt h / Real.sqrt (h * k2 a (z k / Real.sqrt h)) := by
      rw [Real.sqrt_mul hh.le]
      have hs : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
      have hk2s : Real.sqrt (k2 a (z k / Real.sqrt h)) ≠ 0 := (Real.sqrt_pos.mpr hk2_pos).ne'
      field_simp [hs, hk2s]
    have habs_eq : |z k ^ 2 - 4 * μt| = 4 * |z k ^ 2 / 4 - μt| := by
      have e : z k ^ 2 - 4 * μt = 4 * (z k ^ 2 / 4 - μt) := by ring
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hzk : ζf (uNode h k - uc) = z k := rfl
    rw [hzk, habs_eq, hMsq, hsqrt_rel]
    have hρ_nn : 0 ≤ 4 * |z k ^ 2 / 4 - μt| + |z k| + h := by positivity
    have hhs : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
    calc Real.sqrt h * ((4 * |z k ^ 2 / 4 - μt| + |z k| + h) * (Real.sqrt h / Real.sqrt (h * k2 a (z k / Real.sqrt h))))
        ≤ Real.sqrt h * ((4 * |z k ^ 2 / 4 - μt| + |z k| + h) * (2 * (Real.sqrt h / Real.sqrt (dk k)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le hρ_nn) (Real.sqrt_nonneg _)
      _ = 2 * ((Real.sqrt h * Real.sqrt h) * ((4 * |z k ^ 2 / 4 - μt| + |z k| + h) / Real.sqrt (dk k))) := by ring
      _ = 2 * (h * ((4 * |z k ^ 2 / 4 - μt| + |z k| + h) / Real.sqrt (dk k))) := by rw [hhs]
      _ = _ := by ring
  have hsum_P23 : Real.sqrt h * ∑ k ∈ Finset.Icc (j1 + 1) j2,
        (softChain F uc η Yf g0W ζf muS g0PC μ X N).ρ k *
          (softChain F uc η Yf g0W ζf muS g0PC μ X N).M k ^ 2
      + Real.sqrt h * ∑ k ∈ Finset.Icc (j2 + 1) (nr - 1),
        (softChain F uc η Yf g0W ζf muS g0PC μ X N).ρ k *
          (softChain F uc η Yf g0W ζf muS g0PC μ X N).M k ^ 2
      ≤ 2 * ((∑ k ∈ Finset.Icc (j1 + 1) (nr - 1), h * (4 * |z k ^ 2 / 4 - μt| / Real.sqrt (dk k)))
        + (∑ k ∈ Finset.Icc (j1 + 1) (nr - 1), h * (h / Real.sqrt (dk k)))
        + (h * ∑ k ∈ Finset.Icc (j1 + 1) j2, |z k| / Real.sqrt (dk k))
        + (h * ∑ k ∈ Finset.Icc (j2 + 1) (nr - 1), |z k| / Real.sqrt (dk k))) := by
    have hc2 : Real.sqrt h * ∑ k ∈ Finset.Icc (j1 + 1) j2,
        (softChain F uc η Yf g0W ζf muS g0PC μ X N).ρ k *
          (softChain F uc η Yf g0W ζf muS g0PC μ X N).M k ^ 2
        ≤ 2 * (∑ k ∈ Finset.Icc (j1 + 1) j2, h * (4 * |z k ^ 2 / 4 - μt| / Real.sqrt (dk k))
          + ∑ k ∈ Finset.Icc (j1 + 1) j2, h * (|z k| / Real.sqrt (dk k))
          + ∑ k ∈ Finset.Icc (j1 + 1) j2, h * (h / Real.sqrt (dk k))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => hpc_term k (Finset.mem_Icc.mp hk).1
    have hc3 : Real.sqrt h * ∑ k ∈ Finset.Icc (j2 + 1) (nr - 1),
        (softChain F uc η Yf g0W ζf muS g0PC μ X N).ρ k *
          (softChain F uc η Yf g0W ζf muS g0PC μ X N).M k ^ 2
        ≤ 2 * (∑ k ∈ Finset.Icc (j2 + 1) (nr - 1), h * (4 * |z k ^ 2 / 4 - μt| / Real.sqrt (dk k))
          + ∑ k ∈ Finset.Icc (j2 + 1) (nr - 1), h * (|z k| / Real.sqrt (dk k))
          + ∑ k ∈ Finset.Icc (j2 + 1) (nr - 1), h * (h / Real.sqrt (dk k))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => hpc_term k (by have := (Finset.mem_Icc.mp hk).1; omega)
    have hunion : ∀ f : ℤ → ℝ,
        ∑ k ∈ Finset.Icc (j1 + 1) j2, f k + ∑ k ∈ Finset.Icc (j2 + 1) (nr - 1), f k
          = ∑ k ∈ Finset.Icc (j1 + 1) (nr - 1), f k := fun f => by
      have hdisj : Disjoint (Finset.Icc (j1 + 1) j2) (Finset.Icc (j2 + 1) (nr - 1)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2
        omega
      have hu : Finset.Icc (j1 + 1) j2 ∪ Finset.Icc (j2 + 1) (nr - 1) = Finset.Icc (j1 + 1) (nr - 1) := by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rw [← Finset.sum_union hdisj, hu]
    have hA := hunion (fun k => h * (4 * |z k ^ 2 / 4 - μt| / Real.sqrt (dk k)))
    have hC := hunion (fun k => h * (h / Real.sqrt (dk k)))
    have hB2 : ∑ k ∈ Finset.Icc (j1 + 1) j2, h * (|z k| / Real.sqrt (dk k))
        = h * ∑ k ∈ Finset.Icc (j1 + 1) j2, |z k| / Real.sqrt (dk k) := (Finset.mul_sum _ _ _).symm
    have hB3 : ∑ k ∈ Finset.Icc (j2 + 1) (nr - 1), h * (|z k| / Real.sqrt (dk k))
        = h * ∑ k ∈ Finset.Icc (j2 + 1) (nr - 1), |z k| / Real.sqrt (dk k) := (Finset.mul_sum _ _ _).symm
    linarith only [hc2, hc3, hA, hC, hB2, hB3]
  have hlen : ((Finset.Icc (j1 + 1) (nr - 1)).card : ℝ) * h ≤ 4 * η + 2 := by
    rw [Int.card_Icc]
    have hnn : (0 : ℤ) ≤ nr - 1 + 1 - (j1 + 1) := by omega
    rw [show (((nr - 1 + 1 - (j1 + 1)).toNat : ℕ) : ℝ) = ((nr - 1 + 1 - (j1 + 1) : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg hnn]
    have hu1 := lt_uNode_weberNR_succ (c := uc - η) hh
    have hu2 := uNode_weberNR_le (c := uc + 2 * η) hh
    unfold uNode at hu1 hu2
    push_cast at hu1 hu2 ⊢
    nlinarith
  have hT1 : ∑ k ∈ Finset.Icc (j1 + 1) (nr - 1), h * (4 * |z k ^ 2 / 4 - μt| / Real.sqrt (dk k))
      ≤ 4 * (4 * η + 2) * Real.sqrt (CZ ^ 2 / 4 + 2 * Cmu) := by
    have hterm : ∀ k ∈ Finset.Icc (j1 + 1) (nr - 1),
        h * (4 * |z k ^ 2 / 4 - μt| / Real.sqrt (dk k))
          ≤ h * (4 * Real.sqrt (CZ ^ 2 / 4 + 2 * Cmu)) := by
      intro k hk
      have hzk := hζ_bd k hk
      have hd_ge : |z k ^ 2 / 4 - μt| ≤ dk k := by
        dsimp only [dk]
        calc |z k ^ 2 / 4 - μt| = Real.sqrt ((z k ^ 2 / 4 - μt) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt ((z k ^ 2 / 4 - μt) ^ 2 + h ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h])
      have hsd_pos : 0 < Real.sqrt (dk k) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      have hquot : |z k ^ 2 / 4 - μt| / Real.sqrt (dk k) ≤ Real.sqrt |z k ^ 2 / 4 - μt| := by
        rw [div_le_iff₀ hsd_pos]
        calc |z k ^ 2 / 4 - μt| = Real.sqrt |z k ^ 2 / 4 - μt| * Real.sqrt |z k ^ 2 / 4 - μt| :=
              (Real.mul_self_sqrt (abs_nonneg _)).symm
          _ ≤ Real.sqrt |z k ^ 2 / 4 - μt| * Real.sqrt (dk k) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd_ge) (Real.sqrt_nonneg _)
      have habs_le : |z k ^ 2 / 4 - μt| ≤ CZ ^ 2 / 4 + 2 * Cmu := by
        have hsq : z k ^ 2 ≤ CZ ^ 2 := by
          rw [← sq_abs (z k)]; exact pow_le_pow_left₀ (abs_nonneg _) hzk 2
        calc |z k ^ 2 / 4 - μt| ≤ |z k ^ 2 / 4| + |μt| := abs_sub _ _
          _ = z k ^ 2 / 4 + |μt| := by rw [abs_of_nonneg (by positivity)]
          _ ≤ CZ ^ 2 / 4 + 2 * Cmu := by linarith
      have hsr := hquot.trans (Real.sqrt_le_sqrt habs_le)
      have h4 : 4 * |z k ^ 2 / 4 - μt| / Real.sqrt (dk k) ≤ 4 * Real.sqrt (CZ ^ 2 / 4 + 2 * Cmu) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hsr (by norm_num)
      exact mul_le_mul_of_nonneg_left h4 hh.le
    calc ∑ k ∈ Finset.Icc (j1 + 1) (nr - 1), h * (4 * |z k ^ 2 / 4 - μt| / Real.sqrt (dk k))
        ≤ ∑ _k ∈ Finset.Icc (j1 + 1) (nr - 1), h * (4 * Real.sqrt (CZ ^ 2 / 4 + 2 * Cmu)) :=
          Finset.sum_le_sum hterm
      _ = (((Finset.Icc (j1 + 1) (nr - 1)).card : ℝ) * h) * (4 * Real.sqrt (CZ ^ 2 / 4 + 2 * Cmu)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (4 * η + 2) * (4 * Real.sqrt (CZ ^ 2 / 4 + 2 * Cmu)) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = 4 * (4 * η + 2) * Real.sqrt (CZ ^ 2 / 4 + 2 * Cmu) := by ring
  have hT3 : ∑ k ∈ Finset.Icc (j1 + 1) (nr - 1), h * (h / Real.sqrt (dk k)) ≤ 4 * η + 2 := by
    have hterm : ∀ k ∈ Finset.Icc (j1 + 1) (nr - 1), h * (h / Real.sqrt (dk k)) ≤ h := by
      intro k _
      have hd_ge : h ≤ dk k := by
        dsimp only [dk]
        calc h = Real.sqrt (h ^ 2) := (Real.sqrt_sq hh.le).symm
          _ ≤ Real.sqrt ((z k ^ 2 / 4 - μt) ^ 2 + h ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z k ^ 2 / 4 - μt)])
      have hquot : h / Real.sqrt (dk k) ≤ 1 := by
        have hsd_pos : 0 < Real.sqrt (dk k) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
        rw [div_le_one hsd_pos]
        have hle_s : h ≤ Real.sqrt h := by
          have h1 : h ^ 2 ≤ h := by nlinarith only [hh, hh1]
          calc h = Real.sqrt (h ^ 2) := (Real.sqrt_sq hh.le).symm
            _ ≤ Real.sqrt h := Real.sqrt_le_sqrt h1
        exact hle_s.trans (Real.sqrt_le_sqrt hd_ge)
      nlinarith only [hh, hquot]
    calc ∑ k ∈ Finset.Icc (j1 + 1) (nr - 1), h * (h / Real.sqrt (dk k))
        ≤ ∑ _k ∈ Finset.Icc (j1 + 1) (nr - 1), h := Finset.sum_le_sum hterm
      _ = ((Finset.Icc (j1 + 1) (nr - 1)).card : ℝ) * h := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * η + 2 := hlen
  have hz_mono : ∀ ⦃i j : ℤ⦄, j1 + 1 ≤ i → i ≤ j → j ≤ nr - 1 → z i ≤ z j :=
    int_mono_of_step fun k hk => by
      have h2 := hζ_step k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩)
      dsimp only [z]
      linarith [mul_pos hdm hh]
  have hmax_le : Real.sqrt (max μt 0) ≤ Real.sqrt (2 * Cmu) :=
    Real.sqrt_le_sqrt (max_le ((abs_le.mp hμt_abs).2) (by linarith))
  have hT2_P3 : h * ∑ k ∈ Finset.Icc (j2 + 1) (nr - 1), |z k| / Real.sqrt (dk k)
      ≤ max (2 * (CZ / dm + 1)) ((8 / dm) * (Real.sqrt (2 * Cmu) + CZ / 2) + 4 * CZ) := by
    have hpos3 : ∀ k ∈ Finset.Icc (j2 + 1) (nr - 1), 0 ≤ z k := fun k hk => by
      have hm := Finset.mem_Icc.mp hk
      exact hζ_j2_gt.le.trans (hz_mono (by omega) hm.1 hm.2)
    have hcongr : ∑ k ∈ Finset.Icc (j2 + 1) (nr - 1), |z k| / Real.sqrt (dk k)
        = ∑ k ∈ Finset.Icc (j2 + 1) (nr - 1), z k / Real.sqrt (dk k) :=
      Finset.sum_congr rfl fun k hk => by rw [abs_of_nonneg (hpos3 k hk)]
    rw [hcongr]
    have hb := sum_y_div_sqrt_turn (a := j2 + 1) (b := nr - 1) (y := z) (μt := μt) hdm hh hh1 hCZ
      hpos3
      (fun k hk => (abs_le.mp (hζ_bd k (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        (Finset.mem_Icc.mp hk).2⟩))).2)
      (fun k hk => hζ_step k (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩))
    have hle_m : (8 / dm) * (Real.sqrt (max μt 0) + CZ / 2) + 4 * CZ
        ≤ (8 / dm) * (Real.sqrt (2 * Cmu) + CZ / 2) + 4 * CZ := by
      have h8 : 0 ≤ 8 / dm := by positivity
      linarith only [mul_le_mul_of_nonneg_left hmax_le h8]
    exact hb.trans (max_le_max le_rfl hle_m)
  have hT2_P2 : h * ∑ k ∈ Finset.Icc (j1 + 1) j2, |z k| / Real.sqrt (dk k)
      ≤ max (2 * (CZ / dm + 1)) ((8 / dm) * (Real.sqrt (2 * Cmu) + CZ / 2) + 4 * CZ) := by
    let y : ℤ → ℝ := fun i => -z (j2 + (j1 + 1) - i)
    have hneg2 : ∀ k ∈ Finset.Icc (j1 + 1) j2, z k ≤ 0 := fun k hk => by
      have hm := Finset.mem_Icc.mp hk
      exact (hz_mono hm.1 hm.2 (by omega)).trans hζ_j2_le
    have hbij : ∑ k ∈ Finset.Icc (j1 + 1) j2, |z k| / Real.sqrt (dk k)
        = ∑ i ∈ Finset.Icc (j1 + 1) j2, y i / Real.sqrt (Real.sqrt ((y i ^ 2 / 4 - μt) ^ 2 + h ^ 2)) := by
      refine Finset.sum_bij (fun k _ => j2 + (j1 + 1) - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k1 _ k2 _ h; omega
      · intro i hi; refine ⟨j2 + (j1 + 1) - i, ?_, by omega⟩; simp only [Finset.mem_Icc] at hi ⊢; omega
      · intro k hk
        have e : j2 + (j1 + 1) - (j2 + (j1 + 1) - k) = k := by omega
        dsimp only [y, dk]
        rw [e, abs_of_nonpos (hneg2 k hk), neg_sq]
    rw [hbij]
    have hb := sum_y_div_sqrt_turn (a := j1 + 1) (b := j2) (y := y) (μt := μt) hdm hh hh1 hCZ
      (fun i hi => by
        dsimp only [y]
        have hm := Finset.mem_Icc.mp hi
        linarith [hneg2 (j2 + (j1 + 1) - i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)])
      (fun i hi => by
        dsimp only [y]
        have hm := Finset.mem_Icc.mp hi
        have hb0 := hζ_bd (j2 + (j1 + 1) - i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        linarith [(abs_le.mp hb0).1])
      (fun i hi => by
        dsimp only [y]
        have hm := Finset.mem_Icc.mp hi
        have hs := hζ_step (j2 + (j1 + 1) - (i + 1)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have e : j2 + (j1 + 1) - (i + 1) + 1 = j2 + (j1 + 1) - i := by omega
        rw [e] at hs
        dsimp only [z]
        linarith)
    have hle_m : (8 / dm) * (Real.sqrt (max μt 0) + CZ / 2) + 4 * CZ
        ≤ (8 / dm) * (Real.sqrt (2 * Cmu) + CZ / 2) + 4 * CZ := by
      have h8 : 0 ≤ 8 / dm := by positivity
      linarith only [mul_le_mul_of_nonneg_left hmax_le h8]
    exact hb.trans (max_le_max le_rfl hle_m)
  unfold softThetaCsum
  linarith

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.softChain_theta_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms softChain_theta_le

end FormalResearch.JacobiEigenvectors.Charts
