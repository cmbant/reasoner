module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermPaper

/-! # FIVE-U: the physical-`c` form of the spinless Virasoro expansion

Paper II `modular_bootstrap_gap_proof.tex`, `thm:spinless-expansion` (the `c`-centred sentence) and the second display of
`cts:lower-main`.  The paper's physical charge is `c = n + 1`, where `n` is Lean's variable of
`UpperFiveTermPaper.spinless_expansion_paper` and `virasoroProblem.Delta_best n` is the paper's `Δ_best(c)` at `c = n+1`.
Hence `Δ_best(c)` is `virasoroProblem.Delta_best (c - 1)` in Lean, and the expansion is in `c` with
`P5phys c = c/Λ_V + A_opt c^{1/3} + (c₀* - 1/Λ_V) + c₁^Langer c^{-1/3} + (d₂* - A_opt/3) c^{-2/3}`.

The proof: `P5 (c-1) - P5phys c` is a sum of three Taylor remainders, each `O(1/c)`, proved with the mean value theorem
(`mvt_abs_le`) on `x ↦ x^p`; the `c^{1/3}` remainder needs two mean-value steps (second order).  Then
`spinless_expansion_paper` at `n = c - 1` and `1/(c-1) ≤ 2/c`, `log(c-1) ≤ log c` give the statement.

Class: proved. -/

@[expose] public section

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermPhysical

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.Crossing
  FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermPaper

/-- The five-term expression in the physical charge `c = n + 1` (paper's `c`-centred form). -/
noncomputable def P5phys (c : ℝ) : ℝ :=
  c / lambdaV + Aopt * c ^ (1 / 3 : ℝ) + (c0Star - 1 / lambdaV) + c1Langer * c ^ (-(1 / 3) : ℝ) +
    (d2Star - Aopt / 3) * c ^ (-(2 / 3) : ℝ)

/-- Mean value bound: if `|f'| ≤ M` on `(a, b)` then `|f b - f a| ≤ M (b - a)`. -/
lemma mvt_abs_le {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (hM : ∀ x ∈ Set.Ioo a b, |f' x| ≤ M) :
    |f b - f a| ≤ M * (b - a) := by
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope f f' hab hf hd
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hEq : f b - f a = f' ξ * (b - a) := by
    rw [h, div_mul_cancel₀ _ hba]
  rw [hEq, abs_mul, abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right (hM ξ hξ) (sub_pos.mpr hab).le

/-- For `c ≥ 2` and `x ∈ [c-1, c]`, `x^(p-1) ≤ 2/c` when `p ≤ 0`. -/
lemma rpow_sub_one_le {c x p : ℝ} (hc : 2 ≤ c) (hx : c - 1 ≤ x) (hp : p ≤ 0) :
    x ^ (p - 1) ≤ 2 / c := by
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  rw [Real.rpow_sub_one hxpos.ne']
  have h1 : x ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 hp
  have h2 : x ^ p / x ≤ 1 / x := by gcongr
  have h3 : 1 / x ≤ 2 / c := by
    have h := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < c / 2) (by linarith : c / 2 ≤ x)
    calc 1 / x ≤ 1 / (c / 2) := h
      _ = 2 / c := by field_simp
  exact h2.trans h3

/-- Continuity of `x ↦ x^p` on `[c-1, c]` for `c ≥ 2`. -/
lemma continuousOn_rpow_Icc {c p : ℝ} (hc : 2 ≤ c) :
    ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc (c - 1) c) :=
  continuousOn_id.rpow_const fun x hx => Or.inl (show x ≠ 0 from (by linarith [hx.1] : (0 : ℝ) < x).ne')

/-- First-order remainder: `|c^p - (c-1)^p| ≤ |p| · 2/c` for `c ≥ 2`, `p ≤ 0`. -/
lemma rpow_first_order {c p : ℝ} (hc : 2 ≤ c) (hp : p ≤ 0) :
    |c ^ p - (c - 1) ^ p| ≤ |p| * (2 / c) := by
  have hd : ∀ x ∈ Set.Ioo (c - 1) c, HasDerivAt (fun x : ℝ => x ^ p) (p * x ^ (p - 1)) x :=
    fun x hx => Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (by linarith [hx.1])))
  have hM : ∀ x ∈ Set.Ioo (c - 1) c, |p * x ^ (p - 1)| ≤ |p| * (2 / c) := by
    intro x hx
    have hy := rpow_sub_one_le hc hx.1.le hp
    have hy0 : 0 < x ^ (p - 1) := Real.rpow_pos_of_pos (by linarith [hx.1]) _
    rw [abs_mul, abs_of_pos hy0]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg p)
  have h := mvt_abs_le (f := fun x : ℝ => x ^ p) (f' := fun x : ℝ => p * x ^ (p - 1))
    (a := c - 1) (b := c) (M := |p| * (2 / c)) (by linarith) (continuousOn_rpow_Icc hc) hd hM
  have e : c - (c - 1) = 1 := by ring
  rw [e, mul_one] at h
  exact h

/-- Second-order remainder for `c^{1/3}`:
`|(c-1)^{1/3} - c^{1/3} + (1/3) c^{-2/3}| ≤ (2/9)(2/c)` for `c ≥ 2`. -/
lemma rpow_second_order {c : ℝ} (hc : 2 ≤ c) :
    |(c - 1) ^ (1 / 3 : ℝ) - c ^ (1 / 3 : ℝ) + (1 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ)| ≤ (2 / 9) * (2 / c) := by
  -- derivative of `x^{1/3}` and of `x^{-2/3}`
  have hf_d : ∀ x ∈ Set.Ioo (c - 1) c,
      HasDerivAt (fun x : ℝ => x ^ (1 / 3 : ℝ)) ((1 / 3 : ℝ) * x ^ (-(2 / 3) : ℝ)) x := by
    intro x hx
    have h := Real.hasDerivAt_rpow_const (x := x) (p := (1 / 3 : ℝ))
      (Or.inl (show x ≠ 0 from (by linarith [hx.1] : (0 : ℝ) < x).ne'))
    rwa [show (1 / 3 : ℝ) - 1 = -(2 / 3) by norm_num] at h
  have hf'_d : ∀ x ∈ Set.Ioo (c - 1) c,
      HasDerivAt (fun x : ℝ => (1 / 3 : ℝ) * x ^ (-(2 / 3) : ℝ))
        ((1 / 3 : ℝ) * ((-(2 / 3) : ℝ) * x ^ (-(2 / 3) - 1 : ℝ))) x := fun x hx =>
    ((Real.hasDerivAt_rpow_const (x := x) (p := (-(2 / 3) : ℝ))
      (Or.inl (show x ≠ 0 from (by linarith [hx.1] : (0 : ℝ) < x).ne'))).const_mul (1 / 3 : ℝ))
  have hf''_M : ∀ x ∈ Set.Ioo (c - 1) c,
      |(1 / 3 : ℝ) * ((-(2 / 3) : ℝ) * x ^ (-(2 / 3) - 1 : ℝ))| ≤ (2 / 9) * (2 / c) := by
    intro x hx
    have hy := rpow_sub_one_le hc hx.1.le (p := -(2 / 3)) (by norm_num)
    have hy0 : 0 < x ^ (-(2 / 3) - 1 : ℝ) := Real.rpow_pos_of_pos (by linarith [hx.1]) _
    rw [abs_le]
    constructor <;> linarith
  have hcont : ∀ p : ℝ, p ≤ 0 → ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc (c - 1) c) :=
    fun p hp => continuousOn_rpow_Icc hc
  -- Step A: `|f'(c) - f'(x)| ≤ (2/9)(2/c)` for `x ∈ (c-1, c)`
  have hA : ∀ x ∈ Set.Ioo (c - 1) c,
      |(1 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) - (1 / 3 : ℝ) * x ^ (-(2 / 3) : ℝ)| ≤ (2 / 9) * (2 / c) := by
    intro x hx
    have h := mvt_abs_le (f := fun x : ℝ => (1 / 3 : ℝ) * x ^ (-(2 / 3) : ℝ))
      (f' := fun x : ℝ => (1 / 3 : ℝ) * ((-(2 / 3) : ℝ) * x ^ (-(2 / 3) - 1 : ℝ)))
      (a := x) (b := c) (M := (2 / 9) * (2 / c)) hx.2
      (((hcont (-(2 / 3)) (by norm_num)).const_smul (1 / 3 : ℝ)) |>.mono (Set.Icc_subset_Icc hx.1.le le_rfl))
      (fun y hy => hf'_d y ⟨lt_of_lt_of_le hx.1 hy.1.le, hy.2⟩)
      (fun y hy => hf''_M y ⟨lt_of_lt_of_le hx.1 hy.1.le, hy.2⟩)
    have hxc : c - x ≤ 1 := by linarith [hx.1]
    have hM0 : 0 ≤ (2 / 9 : ℝ) * (2 / c) := by
      have : 0 < c := by linarith
      positivity
    calc _ ≤ (2 / 9 : ℝ) * (2 / c) * (c - x) := h
      _ ≤ (2 / 9 : ℝ) * (2 / c) * 1 := mul_le_mul_of_nonneg_left hxc hM0
      _ = (2 / 9) * (2 / c) := mul_one _
  -- Step B: MVT for `g(y) = y^{1/3} - k y` on `[c-1, c]`, with `k = f'(c)`
  set k : ℝ := (1 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ) with hk
  have hB := mvt_abs_le (f := fun y : ℝ => y ^ (1 / 3 : ℝ) - k * y)
    (f' := fun y : ℝ => (1 / 3 : ℝ) * y ^ (-(2 / 3) : ℝ) - k * 1)
    (a := c - 1) (b := c) (M := (2 / 9) * (2 / c)) (by linarith)
    ((continuousOn_rpow_Icc (p := (1 / 3 : ℝ)) hc).sub
      (Continuous.continuousOn (continuous_const.mul continuous_id)))
    (fun y hy => (hf_d y hy).sub (by
      simpa using (hasDerivAt_id' y).const_mul k))
    (fun y hy => by
      have h := hA y hy
      rw [mul_one, hk]
      rw [abs_sub_comm] at h
      exact h)
  have e : (c ^ (1 / 3 : ℝ) - k * c) - ((c - 1) ^ (1 / 3 : ℝ) - k * (c - 1)) =
      -((c - 1) ^ (1 / 3 : ℝ) - c ^ (1 / 3 : ℝ) + (1 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ)) := by
    rw [hk]; ring
  have e2 : c - (c - 1) = (1 : ℝ) := by ring
  rw [e2, mul_one] at hB
  rw [e, abs_neg] at hB
  exact hB

/-- The three Taylor remainders of `P5 (c-1) - P5phys c`: `O(1/c)` for `c ≥ 2`. -/
lemma remainder_bound : ∃ K : ℝ, 0 < K ∧ ∀ c : ℝ, 2 ≤ c →
    |P5 (c - 1) - P5phys c| ≤ K / c := by
  refine ⟨|Aopt| * (4 / 9) + |c1Langer| * (2 / 3) + |d2Star| * (4 / 3) + 1, by positivity, ?_⟩
  intro c hc
  have hc0 : 0 < c := by linarith
  have e : P5 (c - 1) - P5phys c =
      Aopt * ((c - 1) ^ (1 / 3 : ℝ) - c ^ (1 / 3 : ℝ) + (1 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ)) +
        c1Langer * ((c - 1) ^ (-(1 / 3) : ℝ) - c ^ (-(1 / 3) : ℝ)) +
        d2Star * ((c - 1) ^ (-(2 / 3) : ℝ) - c ^ (-(2 / 3) : ℝ)) := by
    unfold P5 P5phys
    ring
  have hT := rpow_second_order hc
  have hB : |(c - 1) ^ (-(1 / 3) : ℝ) - c ^ (-(1 / 3) : ℝ)| ≤ (1 / 3) * (2 / c) := by
    have h := rpow_first_order (c := c) (p := -(1 / 3)) hc (by norm_num)
    rw [show |(-(1 / 3) : ℝ)| = 1 / 3 by norm_num, abs_sub_comm] at h
    exact h
  have hC : |(c - 1) ^ (-(2 / 3) : ℝ) - c ^ (-(2 / 3) : ℝ)| ≤ (2 / 3) * (2 / c) := by
    have h := rpow_first_order (c := c) (p := -(2 / 3)) hc (by norm_num)
    rw [show |(-(2 / 3) : ℝ)| = 2 / 3 by norm_num, abs_sub_comm] at h
    exact h
  have hA' : |Aopt * ((c - 1) ^ (1 / 3 : ℝ) - c ^ (1 / 3 : ℝ) + (1 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ))| ≤
      |Aopt| * ((2 / 9) * (2 / c)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hT (abs_nonneg _)
  have hB' : |c1Langer * ((c - 1) ^ (-(1 / 3) : ℝ) - c ^ (-(1 / 3) : ℝ))| ≤
      |c1Langer| * ((1 / 3) * (2 / c)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)
  have hC' : |d2Star * ((c - 1) ^ (-(2 / 3) : ℝ) - c ^ (-(2 / 3) : ℝ))| ≤
      |d2Star| * ((2 / 3) * (2 / c)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hC (abs_nonneg _)
  have hsplit : |P5 (c - 1) - P5phys c| ≤
      |Aopt * ((c - 1) ^ (1 / 3 : ℝ) - c ^ (1 / 3 : ℝ) + (1 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ))| +
        |c1Langer * ((c - 1) ^ (-(1 / 3) : ℝ) - c ^ (-(1 / 3) : ℝ))| +
        |d2Star * ((c - 1) ^ (-(2 / 3) : ℝ) - c ^ (-(2 / 3) : ℝ))| := by
    rw [e]
    have h1 := abs_add_le
      (Aopt * ((c - 1) ^ (1 / 3 : ℝ) - c ^ (1 / 3 : ℝ) + (1 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ)) +
        c1Langer * ((c - 1) ^ (-(1 / 3) : ℝ) - c ^ (-(1 / 3) : ℝ)))
      (d2Star * ((c - 1) ^ (-(2 / 3) : ℝ) - c ^ (-(2 / 3) : ℝ)))
    have h2 := abs_add_le
      (Aopt * ((c - 1) ^ (1 / 3 : ℝ) - c ^ (1 / 3 : ℝ) + (1 / 3 : ℝ) * c ^ (-(2 / 3) : ℝ)))
      (c1Langer * ((c - 1) ^ (-(1 / 3) : ℝ) - c ^ (-(1 / 3) : ℝ)))
    linarith only [h1, h2]
  have hK : (|Aopt| * (4 / 9) + |c1Langer| * (2 / 3) + |d2Star| * (4 / 3) + 1) / c =
      |Aopt| * ((2 / 9) * (2 / c)) + |c1Langer| * ((1 / 3) * (2 / c)) +
        |d2Star| * ((2 / 3) * (2 / c)) + 1 / c := by
    ring
  have h1c : 0 < 1 / c := by positivity
  rw [hK]
  linarith only [hsplit, hA', hB', hC', h1c]

/-- **`thm:spinless-expansion`, physical charge** (Paper II): with `c = n + 1`, for `c ≥ c₀`,
`-C₋ / c ≤ Δ_best(c) - P5phys c ≤ C₊ log c / c`, where `Δ_best(c) = virasoroProblem.Delta_best (c - 1)`.
Proof: `spinless_expansion_paper` at `n = c - 1` plus `remainder_bound`; `1/(c-1) ≤ 2/c` and
`0 ≤ log(c-1) ≤ log c`, `1 ≤ log c` for `c ≥ 3`. -/
theorem spinless_expansion_physical : ∃ Cm Cp c₀ : ℝ, 0 < Cm ∧ 0 < Cp ∧ ∀ c : ℝ, c₀ ≤ c →
    -Cm / c ≤ virasoroProblem.Delta_best (c - 1) - P5phys c ∧
      virasoroProblem.Delta_best (c - 1) - P5phys c ≤ Cp / c * Real.log c := by
  obtain ⟨Cm, Cp, n₀, hCm, hCp, hn₀, hexp⟩ := spinless_expansion_paper
  obtain ⟨K, hK, hR⟩ := remainder_bound
  refine ⟨2 * Cm + K, 2 * Cp + K, max (n₀ + 1) 3, by positivity, by positivity, ?_⟩
  intro c hc
  have hc1 : n₀ + 1 ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : (3 : ℝ) ≤ c := le_trans (le_max_right _ _) hc
  have hc2 : (2 : ℝ) ≤ c := by linarith
  have hcpos : 0 < c := by linarith
  have hn : n₀ ≤ c - 1 := by linarith
  have hn24 : (24 : ℝ) ≤ c - 1 := by linarith
  obtain ⟨hL, hU⟩ := hexp (c - 1) hn
  have hRc := hR c hc2
  have hRabs := abs_le.mp hRc
  -- `1/(c-1) ≤ 2/c`
  have hi : 1 / (c - 1) ≤ 2 / c := by
    have h := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < c / 2) (by linarith : c / 2 ≤ c - 1)
    calc 1 / (c - 1) ≤ 1 / (c / 2) := h
      _ = 2 / c := by field_simp
  have hlogc : 0 < Real.log (c - 1) := Real.log_pos (by linarith)
  have hLL : Real.log (c - 1) ≤ Real.log c := Real.log_le_log (by linarith) (by linarith)
  have hexp1 : (1 : ℝ) ≤ Real.log c := by
    have h3 : Real.exp 1 ≤ c := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  constructor
  · -- lower bound
    have e1 : -Cm / (c - 1) = -(Cm * (1 / (c - 1))) := by ring
    have m1 : Cm * (1 / (c - 1)) ≤ Cm * (2 / c) := mul_le_mul_of_nonneg_left hi hCm.le
    have e2 : -(2 * Cm + K) / c = -(Cm * (2 / c)) - K * (1 / c) := by ring
    have e3 : K / c = K * (1 / c) := by ring
    have hK1 : 0 ≤ K * (1 / c) := by positivity
    rw [e2]
    linarith only [hL, hRabs.1, e1, m1, e3, hK1]
  · -- upper bound
    have e3 : Cp / (c - 1) * Real.log (c - 1) = Cp * (1 / (c - 1)) * Real.log (c - 1) := by ring
    have m1 : Cp * (1 / (c - 1)) * Real.log (c - 1) ≤ Cp * (2 / c) * Real.log (c - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hCp.le) hlogc.le
    have m2 : Cp * (2 / c) * Real.log (c - 1) ≤ Cp * (2 / c) * Real.log c :=
      mul_le_mul_of_nonneg_left hLL (by positivity)
    have e4 : (2 * Cp + K) / c * Real.log c = Cp * (2 / c) * Real.log c + K * (1 / c) * Real.log c := by
      ring
    have m3 : K * (1 / c) ≤ K * (1 / c) * Real.log c :=
      le_mul_of_one_le_right (by positivity) hexp1
    have e5 : K / c = K * (1 / c) := by ring
    rw [e4]
    linarith only [hU, hRabs.2, e3, m1, m2, m3, e5]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermPhysical.spinless_expansion_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spinless_expansion_physical


end FormalResearch.ModularBootstrap.FiveTerm.UpperFiveTermPhysical
