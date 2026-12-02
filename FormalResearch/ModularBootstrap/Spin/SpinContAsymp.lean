module

public import FormalResearch.ModularBootstrap.Spin.SpinContHelpers

/-!
# Asymptotic Shell Bounds for `int:cont-spin`

Uniform-in-shell lower and upper estimates (`a ≥ a_4`) for Theorem INT-7 (`int:cont-spin`,
`CFT/modular_bootstrap/paper/integrality_spin.tex`):
1. Unconditional rational bounds `1/10 ≤ 12 * xiBar ≤ 1`.
2. Shell radii `spinShellR`, widths `spinShellH`, repair radii `spinTildeR`, and moment orders
   `spinMk`.
3. Uniform Chebyshev floor `W_0 ≥ 32 (M_k + 1)^{13/2}` (with `1/2` headroom for swap-invariant
   half-source splitting) and uniform exterior repair bounds (`int:r2d-bound`) against
   `2^{-(j+4)} δ(a) W_{1/8}`.
-/

@[expose] public section

open Real Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin

open FormalResearch.ModularBootstrap

/-! ### Section 1: Bounds on `xiBar` and elementary exponential/logarithmic inequalities -/

lemma twelve_mul_xiBar_ge : (1 / 10 : ℝ) ≤ 12 * xiBar := by
  rw [xiBar_eq_inv_lambdaV_sub]
  unfold lambdaV
  have hpi0 : 0 < π := Real.pi_pos
  have hpi_ub : π < 3.15 := Real.pi_lt_d2
  have hars : (1 / 2 : ℝ) ≤ Real.arsinh 1 := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_eq]
    have he1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have he2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, one_div]
      have he1' : Real.exp (2 : ℝ)⁻¹ ≤ 2 := by simpa [one_div] using he1
      exact inv_anti₀ (Real.exp_pos _) he1'
    linarith
  have heq : 12 * (1 / (12 * π ^ 2 / (π ^ 2 + 4 * Real.arsinh 1 ^ 2)) - 1 / 12) =
      4 * Real.arsinh 1 ^ 2 / π ^ 2 := by
    field_simp [hpi0.ne']
    ring
  rw [heq, le_div_iff₀ (sq_pos_of_pos hpi0)]
  nlinarith [sq_nonneg π]

lemma twelve_mul_xiBar_le : 12 * xiBar ≤ 1 := by
  rw [xiBar_eq_inv_lambdaV_sub]
  unfold lambdaV
  have hpi0 : 0 < π := Real.pi_pos
  have hpi_lb : 3.14 < π := Real.pi_gt_d2
  have hars_nn : 0 ≤ Real.arsinh 1 := by
    rw [← Real.sinh_le_sinh, Real.sinh_zero, Real.sinh_arsinh]; exact zero_le_one
  have hars_ub : Real.arsinh 1 ≤ Real.sqrt 2 := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_eq]
    have hs2 : 1.4 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have he1 : 3.4 ≤ Real.exp (Real.sqrt 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (Real.sqrt_nonneg 2) 3
      have h3 : (3.4 : ℝ) ≤ ∑ i ∈ Finset.range 3, (Real.sqrt 2) ^ i / i.factorial := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num [Real.sq_sqrt zero_le_two]
        linarith
      exact h3.trans hsum
    have he2 : Real.exp (-Real.sqrt 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.sqrt_nonneg 2])
    linarith
  have heq : 12 * (1 / (12 * π ^ 2 / (π ^ 2 + 4 * Real.arsinh 1 ^ 2)) - 1 / 12) =
      4 * Real.arsinh 1 ^ 2 / π ^ 2 := by
    field_simp [hpi0.ne']
    ring
  rw [heq, div_le_one (sq_pos_of_pos hpi0)]
  have hsq : Real.arsinh 1 ^ 2 ≤ 2 := by
    calc Real.arsinh 1 ^ 2 ≤ Real.sqrt 2 ^ 2 := pow_le_pow_left₀ hars_nn hars_ub 2
      _ = 2 := Real.sq_sqrt zero_le_two
  nlinarith

/-- Pointwise weighted power bound `(2π e r / m)^m ≤ (4 / √a)^m exp((π/2) √a r)` for `r ≥ 0`. -/
lemma spin_weighted_power_le {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) {m : ℕ} (hm : 1 ≤ m) :
    (2 * π * Real.exp 1 * r / (m : ℝ)) ^ m ≤
      (4 / Real.sqrt a) ^ m * Real.exp (π / 2 * Real.sqrt a * r) := by
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let y : ℝ := π / 2 * Real.sqrt a * r
  have hy : 0 ≤ y := by positivity
  have h1d : (Real.exp 1 * (y / (m : ℝ))) ^ m ≤ Real.exp y := by
    have hlin : y / (m : ℝ) ≤ Real.exp (y / (m : ℝ) - 1) := by
      linarith [Real.add_one_le_exp (y / (m : ℝ) - 1)]
    have hmul : Real.exp 1 * (y / (m : ℝ)) ≤ Real.exp (y / (m : ℝ)) := by
      calc Real.exp 1 * (y / (m : ℝ))
          ≤ Real.exp 1 * Real.exp (y / (m : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hlin (Real.exp_pos 1).le
        _ = Real.exp (y / (m : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hpow := pow_le_pow_left₀ (by positivity) hmul m
    refine hpow.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1; field_simp
  have hsplit : 2 * π * Real.exp 1 * r / (m : ℝ) = (4 / Real.sqrt a) * (Real.exp 1 * (y / (m : ℝ))) := by
    dsimp [y]; field_simp [hsqa.ne', hm0.ne']; ring
  rw [hsplit, mul_pow]
  exact mul_le_mul_of_nonneg_left h1d (by positivity)

/-! ### Section 2: Shell parameters (`r_k`, `h_k`, `\widetilde R_k`, `M_k`) -/

/-- Fine-to-coarse transition index `K₀ = N₀ R_* - p₀`. -/
noncomputable def spinK0 (T_log : ℝ) : ℕ := spinN0 T_log * spinRStar T_log - spinP0 T_log

/-- Shell radius `r_k` (`k = 0, 1, ...`). -/
noncomputable def spinShellR (T_log : ℝ) (k : ℕ) : ℝ :=
  if k ≤ spinK0 T_log then ((spinP0 T_log + k : ℕ) : ℝ) * spinH0 T_log
  else (spinRStar T_log : ℝ) + ((k - spinK0 T_log : ℕ) : ℝ)

/-- Cell side width `h_k` for shell `L_k` (`k ≥ 1`). -/
noncomputable def spinShellH (T_log : ℝ) (k : ℕ) : ℝ :=
  if k ≤ spinK0 T_log then spinH0 T_log else 1

/-- Repair radius `\widetilde R_k = max(R_* + 1, r_{k+1})`. -/
noncomputable def spinTildeR (T_log : ℝ) (k : ℕ) : ℝ :=
  max ((spinRStar T_log : ℝ) + 1) (spinShellR T_log (k + 1))

/-- Shell Chebyshev moment order `M_k = ⌈300 (a + R^2) / log(a + R^2)⌉`. -/
noncomputable def spinMk (a R : ℝ) : ℕ :=
  Nat.ceil (300 * (a + R ^ 2) / Real.log (a + R ^ 2))

lemma spinP0_le_prod {T_log : ℝ} (hT : 1 ≤ T_log) :
    spinP0 T_log + 1 ≤ spinN0 T_log * spinRStar T_log := by
  have hfl : (Nat.floor ((spinN0 T_log : ℝ) * Real.sqrt T_log) : ℝ) ≤
      (spinN0 T_log : ℝ) * Real.sqrt T_log := Nat.floor_le (by positivity)
  have hR_ge : Real.sqrt T_log ≤ (spinRStar T_log : ℝ) := by
    unfold spinRStar
    have hs1 : Real.sqrt T_log ≤ Real.sqrt (2 * T_log) := Real.sqrt_le_sqrt (by linarith)
    have hceil : Real.sqrt (2 * T_log) ≤ (Nat.ceil (Real.sqrt (2 * T_log)) : ℝ) := Nat.le_ceil _
    push_cast; linarith
  have hprod : (Nat.floor ((spinN0 T_log : ℝ) * Real.sqrt T_log) : ℝ) ≤
      (spinN0 T_log : ℝ) * (spinRStar T_log : ℝ) :=
    hfl.trans (mul_le_mul_of_nonneg_left hR_ge (Nat.cast_nonneg _))
  have hnat : Nat.floor ((spinN0 T_log : ℝ) * Real.sqrt T_log) ≤ spinN0 T_log * spinRStar T_log := by
    exact_mod_cast hprod
  have hfl1 : 1 ≤ Nat.floor ((spinN0 T_log : ℝ) * Real.sqrt T_log) := by
    rw [Nat.one_le_floor_iff]
    have hN : 4 * Real.sqrt (2 * T_log) ≤ (spinN0 T_log : ℝ) := Nat.le_ceil _
    have hs1 : 1 ≤ Real.sqrt T_log := Real.one_le_sqrt.mpr hT
    have hs2 : 1 ≤ Real.sqrt (2 * T_log) := Real.one_le_sqrt.mpr (by linarith)
    nlinarith
  unfold spinP0
  omega

lemma spinK0_pos {T_log : ℝ} (hT : 1 ≤ T_log) : 1 ≤ spinK0 T_log := by
  unfold spinK0
  have hle := spinP0_le_prod hT
  omega

lemma spinShellR_zero (T_log : ℝ) :
    spinShellR T_log 0 = (spinP0 T_log : ℝ) * spinH0 T_log := by
  unfold spinShellR
  simp

lemma spinShellR_k0 {T_log : ℝ} (hT : 1 ≤ T_log) :
    spinShellR T_log (spinK0 T_log) = (spinRStar T_log : ℝ) := by
  have hT0 : 0 < T_log := by linarith
  unfold spinShellR
  split_ifs with h
  · have hle := spinP0_le_prod hT
    have hsum : spinP0 T_log + spinK0 T_log = spinN0 T_log * spinRStar T_log := by
      unfold spinK0; omega
    rw [hsum, Nat.cast_mul, show spinH0 T_log = 1 / (spinN0 T_log : ℝ) from rfl]
    have hNpos : (spinN0 T_log : ℝ) ≠ 0 := (Nat.cast_pos.mpr (spinN0_pos hT0)).ne'
    field_simp [hNpos]
  · exact absurd le_rfl h

lemma spinShellR_strictMono {T_log : ℝ} (hT : 1 ≤ T_log) :
    StrictMono (spinShellR T_log) := by
  have hT0 : 0 < T_log := by linarith
  have hh0 := spinH0_pos hT0
  refine strictMono_nat_of_lt_succ fun k => ?_
  by_cases hk : k < spinK0 T_log
  · have hk0 : k ≤ spinK0 T_log := hk.le
    have hk1 : k + 1 ≤ spinK0 T_log := hk
    unfold spinShellR
    split_ifs
    push_cast; linarith
  · push Not at hk
    rcases eq_or_lt_of_le hk with hEq | hGt
    · rw [← hEq, spinShellR_k0 hT]
      unfold spinShellR
      split_ifs
      · omega
      · have hsub : spinK0 T_log + 1 - spinK0 T_log = 1 := by omega
        rw [hsub]; norm_num
    · unfold spinShellR
      split_ifs
      · omega
      · omega
      · omega
      · have hs : k + 1 - spinK0 T_log = (k - spinK0 T_log) + 1 := by omega
        rw [hs, Nat.cast_add, Nat.cast_one]
        linarith

lemma spinShellR_step_le {T_log : ℝ} (hT : 1 ≤ T_log) (k : ℕ) :
    spinShellR T_log k + spinShellH T_log (k + 1) ≤ spinShellR T_log (k + 1) := by
  have hT0 : 0 < T_log := by linarith
  have hh0 := spinH0_pos hT0
  by_cases hk1 : k + 1 ≤ spinK0 T_log
  · have hk : k ≤ spinK0 T_log := by omega
    unfold spinShellR spinShellH
    split_ifs
    push_cast; linarith
  · have hk0 : spinK0 T_log ≤ k := by omega
    rcases eq_or_lt_of_le hk0 with rfl | _
    · rw [spinShellR_k0 hT]
      unfold spinShellR spinShellH
      split_ifs
      have hsub : spinK0 T_log + 1 - spinK0 T_log = 1 := by omega
      rw [hsub, Nat.cast_one]
    · unfold spinShellR spinShellH
      split_ifs <;> try omega
      have hs : k + 1 - spinK0 T_log = k - spinK0 T_log + 1 := by omega
      rw [hs, Nat.cast_add, Nat.cast_one]; ring_nf; exact le_rfl

lemma spinShellR_sub_eq_shellH {T_log : ℝ} (hT : 1 ≤ T_log) {k : ℕ} (hk : 1 ≤ k) :
    spinShellR T_log k - spinShellR T_log (k - 1) = spinShellH T_log k := by
  have hT0 : 0 < T_log := by linarith
  have hh0 := spinH0_pos hT0
  by_cases hk0 : k ≤ spinK0 T_log
  · have hkm1 : k - 1 ≤ spinK0 T_log := by omega
    unfold spinShellR spinShellH
    split_ifs
    have hs : spinP0 T_log + k = (spinP0 T_log + (k - 1)) + 1 := by omega
    rw [hs, Nat.cast_add, Nat.cast_one]; ring
  · have hgt : spinK0 T_log ≤ k - 1 := by omega
    rcases eq_or_lt_of_le hgt with heq | _
    · have hk_eq : k = spinK0 T_log + 1 := by omega
      rw [hk_eq, Nat.add_sub_cancel, spinShellR_k0 hT]
      unfold spinShellR spinShellH
      split_ifs <;> try omega
      rw [show spinK0 T_log + 1 - spinK0 T_log = 1 by omega, Nat.cast_one]
      ring
    · unfold spinShellR spinShellH
      split_ifs <;> try omega
      have hs : k - spinK0 T_log = (k - 1 - spinK0 T_log) + 1 := by omega
      rw [hs, Nat.cast_add, Nat.cast_one]; ring

lemma spinShellH_pos {T_log : ℝ} (hT : 0 < T_log) (k : ℕ) : 0 < spinShellH T_log k := by
  unfold spinShellH
  split_ifs
  · exact spinH0_pos hT
  · exact one_pos

lemma spinShellH_le_one {T_log : ℝ} (hT : 1 ≤ T_log) (k : ℕ) : spinShellH T_log k ≤ 1 := by
  unfold spinShellH
  split_ifs
  · exact (spinH0_le (by linarith)).trans (by
      rw [div_le_one (by positivity)]
      have : 1 ≤ Real.sqrt (2 * T_log) := Real.one_le_sqrt.mpr (by linarith)
      linarith)
  · exact le_rfl

lemma spinShellR_div_shellH {T_log : ℝ} (hT : 1 ≤ T_log) {k : ℕ} (hk : 1 ≤ k) :
    spinShellR T_log (k - 1) =
      (if k ≤ spinK0 T_log then ((spinP0 T_log + (k - 1) : ℕ) : ℝ)
       else ((spinRStar T_log + (k - 1 - spinK0 T_log) : ℕ) : ℝ)) * spinShellH T_log k := by
  unfold spinShellH
  split_ifs with h
  · have hkm1 : k - 1 ≤ spinK0 T_log := by omega
    unfold spinShellR
    split_ifs
    rfl
  · have hgt : spinK0 T_log ≤ k - 1 := by omega
    rcases eq_or_lt_of_le hgt with heq | _
    · have hk1 : k = spinK0 T_log + 1 := by omega
      rw [hk1, Nat.add_sub_cancel, spinShellR_k0 hT]
      simp
    · unfold spinShellR
      split_ifs <;> try omega
      push_cast; ring

lemma spinTildeR_ge_two {T_log : ℝ} (hT : 1 ≤ T_log) (k : ℕ) : 2 ≤ spinTildeR T_log k := by
  have h1 : (2 : ℝ) ≤ (spinRStar T_log : ℝ) + 1 := by
    unfold spinRStar
    have : 1 ≤ Nat.ceil (Real.sqrt (2 * T_log)) := Nat.ceil_pos.mpr (by positivity)
    have : (1 : ℝ) ≤ Nat.ceil (Real.sqrt (2 * T_log)) := by exact_mod_cast this
    push_cast; linarith
  exact h1.trans (le_max_left _ _)

/-! ### Section 3: Uniform asymptotic bounds (`spinCont_shell_asymp`) -/

private lemma rpow_le_exp_of_large {p c C : ℝ} (_hp : 0 ≤ p) (hc : 0 < c) (hC : 0 < C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ z : ℝ, A ≤ z → C * z ^ p ≤ Real.exp (c * z) := by
  let m : ℕ := Nat.ceil p + 1
  have hmp : p ≤ ((m - 1 : ℕ) : ℝ) := by
    have : (m - 1 : ℕ) = Nat.ceil p := by omega
    rw [this]; exact Nat.le_ceil p
  refine ⟨max 1 (C * (m.factorial : ℝ) / c ^ m), le_max_left _ _, fun z hz => ?_⟩
  have hz1 : 1 ≤ z := (le_max_left _ _).trans hz
  have hz_bd : C * (m.factorial : ℝ) / c ^ m ≤ z := (le_max_right _ _).trans hz
  have hp_le : z ^ p ≤ z ^ (m - 1) := by
    rw [← Real.rpow_natCast z (m - 1)]
    exact Real.rpow_le_rpow_of_exponent_le hz1 hmp
  have hexp := Real.pow_div_factorial_le_exp (c * z) (by positivity) m
  have hfac_pos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hmul : C * z ^ (m - 1) ≤ (c * z) ^ m / (m.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_pow]
    have hcm : C * (m.factorial : ℝ) ≤ c ^ m * z := by
      linarith [(div_le_iff₀ (pow_pos hc m)).mp hz_bd]
    have hpow : z * z ^ (m - 1) = z ^ m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, pow_succ']
    calc C * z ^ (m - 1) * (m.factorial : ℝ)
        = (C * (m.factorial : ℝ)) * z ^ (m - 1) := by ring
      _ ≤ (c ^ m * z) * z ^ (m - 1) := by gcongr
      _ = c ^ m * (z * z ^ (m - 1)) := by ring
      _ = c ^ m * z ^ m := by rw [hpow]
  exact (mul_le_mul_of_nonneg_left hp_le hC.le).trans (hmul.trans hexp)

private lemma mul_log_le_rpow_of_large {q C : ℝ} (hq : 0 < q) (hC : 0 < C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ S : ℝ, A ≤ S → C * Real.log S ≤ S ^ (2 * q) := by
  let B := max 1 ((C / q) ^ (1 / q))
  refine ⟨B, le_max_left _ _, fun S hS => ?_⟩
  have hS1 : 1 ≤ S := (le_max_left _ _).trans hS
  have hS0 : 0 < S := by linarith
  have hSq : C / q ≤ S ^ q := by
    have hB : (C / q) ^ (1 / q) ≤ S := (le_max_right _ _).trans hS
    calc C / q = ((C / q) ^ (1 / q)) ^ q := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one]
      _ ≤ S ^ q := Real.rpow_le_rpow (by positivity) hB hq.le
  have hlog : Real.log S ≤ (1 / q) * S ^ q := by
    have hqlog : q * Real.log S = Real.log (S ^ q) := by rw [Real.log_rpow hS0]
    have h1 : Real.log (S ^ q) ≤ S ^ q - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hS0 _)
    have hq_pos : 0 < 1 / q := one_div_pos.mpr hq
    calc Real.log S = (1 / q) * (q * Real.log S) := by field_simp [hq.ne']
      _ = (1 / q) * Real.log (S ^ q) := by rw [hqlog]
      _ ≤ (1 / q) * S ^ q := mul_le_mul_of_nonneg_left (by linarith) hq_pos.le
  calc C * Real.log S ≤ C * ((1 / q) * S ^ q) := by gcongr
    _ = (C / q) * S ^ q := by ring
    _ ≤ S ^ q * S ^ q := by gcongr
    _ = S ^ (2 * q) := by rw [← Real.rpow_add hS0]; ring_nf

private lemma spinCont_floor_asymp {A_floor a T_log : ℝ}
    (ha4096 : 4096 ≤ a) (haAf : A_floor ≤ a)
    (hAf : ∀ z : ℝ, A_floor ≤ z → 4 * 940800 * 32 * (3002 : ℝ) ^ 7 * z ^ (16 : ℝ) ≤ Real.exp (π / 6 * z))
    (hT_lo : (1 / 10 : ℝ) * a ≤ T_log) (hT1 : 1 ≤ T_log)
    (hRStar_le : (spinRStar T_log : ℝ) ≤ 2 * Real.sqrt a)
    (hh0_ge : 1 / (7 * Real.sqrt a) ≤ spinH0 T_log)
    {k : ℕ} (hk : 1 ≤ k) :
    let R := spinTildeR T_log k
    let M := spinMk a R
    let h := spinShellH T_log k
    let r_prev := spinShellR T_log (k - 1)
    ∀ r : ℝ × ℝ, r_prev ≤ max r.1 r.2 → 2 * T_log - 1 ≤ r.1 ^ 2 + r.2 ^ 2 →
      0 ≤ r.1 → 0 ≤ r.2 →
      32 * ((M : ℝ) + 1) ^ 6 * Real.sqrt ((M : ℝ) + 1) ≤
        (1 / 2 : ℝ) * (spinDelta a * h ^ 2 / 16) * spinW18 a r := by
  intro R M h r_prev r hr_max hr_sq hr1 hr2
  have ha0 : 0 < a := by linarith only [ha4096]
  have hsqa : 64 ≤ Real.sqrt a := by
    calc (64 : ℝ) = Real.sqrt 4096 := by norm_num
      _ ≤ Real.sqrt a := Real.sqrt_le_sqrt ha4096
  have hR2 : 2 ≤ R := spinTildeR_ge_two hT1 k
  have hR0 : 0 < R := by linarith only [hR2]
  set S : ℝ := a + R ^ 2
  have hS_ge_4096 : 4096 ≤ S := by dsimp [S]; linarith only [ha4096, sq_nonneg R]
  have hlogS_ge : 3 ≤ Real.log S := by
    have he3 : Real.exp 3 ≤ S := by
      have hup : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le hup 3
        _ ≤ 4096 := by norm_num
        _ ≤ S := hS_ge_4096
    exact (le_of_eq (Real.log_exp 3).symm).trans (Real.log_le_log (Real.exp_pos 3) he3)
  have hm_le : ((M : ℝ) + 1) ≤ 300 * S + 2 := by
    have hlt : (M : ℝ) < 300 * S / Real.log S + 1 := Nat.ceil_lt_add_one (by positivity)
    have hdiv : 300 * S / Real.log S ≤ 300 * S := div_le_self (by positivity) (by linarith only [hlogS_ge])
    linarith only [hlt, hdiv]
  have hh_ge : 1 / (7 * Real.sqrt a) ≤ h := by
    dsimp [h]; unfold spinShellH; split_ifs
    · exact hh0_ge
    · exact (div_le_one (by positivity)).mpr (by linarith only [hsqa])
  set Y : ℝ := max (Real.sqrt a) r_prev
  have hYa : Real.sqrt a ≤ Y := le_max_left _ _
  have hYr : r_prev ≤ Y := le_max_right _ _
  have haY2 : a ≤ Y ^ 2 := by rw [← Real.sq_sqrt ha0.le]; exact pow_le_pow_left₀ (by positivity) hYa 2
  have hR_le_3Y : R ≤ 3 * Y := by
    have h1 : (spinRStar T_log : ℝ) + 1 ≤ 3 * Y := by linarith only [hRStar_le, hsqa, hYa]
    have h2 : spinShellR T_log (k + 1) ≤ 3 * Y := by
      have hstep1 : spinShellR T_log k - r_prev = spinShellH T_log k :=
        spinShellR_sub_eq_shellH hT1 hk
      have hstep2 : spinShellR T_log (k + 1) - spinShellR T_log k = spinShellH T_log (k + 1) :=
        spinShellR_sub_eq_shellH hT1 (by omega)
      have hh1 := spinShellH_le_one hT1 k
      have hh2 := spinShellH_le_one hT1 (k + 1)
      have hstep_le : spinShellR T_log (k + 1) ≤ r_prev + 2 := by linarith only [hstep1, hstep2, hh1, hh2]
      linarith only [hstep_le, hsqa, hYa, hYr]
    exact max_le h1 h2
  have hS_le_10Y2 : S ≤ 10 * Y ^ 2 := by
    have hR2' : R ^ 2 ≤ (3 * Y) ^ 2 := pow_le_pow_left₀ hR0.le hR_le_3Y 2
    dsimp [S]; linarith only [haY2, hR2']
  have hMp1_le : (M : ℝ) + 1 ≤ 3002 * Y ^ 2 := by
    have hY1 : 1 ≤ Y := le_trans (by norm_num) (le_trans hsqa hYa)
    have hY2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY1
    linarith only [hm_le, hS_le_10Y2, hY2]
  have hr_sum_ge : (1 / 3 : ℝ) * Y ≤ r.1 + r.2 := by
    have hsum1 : r_prev ≤ r.1 + r.2 := hr_max.trans (max_le (by linarith only [hr2]) (by linarith only [hr1]))
    have hsum2 : Real.sqrt a / 3 ≤ r.1 + r.2 := by
      have ha9 : a / 9 ≤ 2 * T_log - 1 := by linarith only [hT_lo, ha4096]
      have hsq_le : a / 9 ≤ (r.1 + r.2) ^ 2 := by nlinarith only [hr_sq, ha9, hr1, hr2]
      have h1 : Real.sqrt (a / 9) ≤ r.1 + r.2 := Real.sqrt_le_iff.mpr ⟨by linarith only [hr1, hr2], hsq_le⟩
      rw [show a / 9 = a / 3 ^ 2 by ring, Real.sqrt_div ha0.le, Real.sqrt_sq (by norm_num)] at h1
      exact h1
    rcases le_total (Real.sqrt a) r_prev with hc | hc
    · have hYeq : Y = r_prev := max_eq_right hc
      rw [hYeq]; linarith only [hsum1, hr1, hr2]
    · have hYeq : Y = Real.sqrt a := max_eq_left hc
      rw [hYeq]; linarith only [hsum2]
  have hW_ge : (1 / 4 : ℝ) * Real.exp (π / 6 * (Real.sqrt a * Y)) ≤ spinW18 a r := by
    unfold spinW18
    have hc1 : (1 / 2 : ℝ) * Real.exp (π / 2 * Real.sqrt a * r.1) ≤ Real.cosh (π / 2 * Real.sqrt a * r.1) := by
      rw [Real.cosh_eq]; linarith only [(Real.exp_pos (-(π / 2 * Real.sqrt a * r.1))).le]
    have hc2 : (1 / 2 : ℝ) * Real.exp (π / 2 * Real.sqrt a * r.2) ≤ Real.cosh (π / 2 * Real.sqrt a * r.2) := by
      rw [Real.cosh_eq]; linarith only [(Real.exp_pos (-(π / 2 * Real.sqrt a * r.2))).le]
    have hexp : π / 6 * (Real.sqrt a * Y) ≤ π / 2 * Real.sqrt a * r.1 + π / 2 * Real.sqrt a * r.2 := by
      calc π / 6 * (Real.sqrt a * Y) = (π / 2 * Real.sqrt a) * ((1 / 3 : ℝ) * Y) := by ring
        _ ≤ (π / 2 * Real.sqrt a) * (r.1 + r.2) := mul_le_mul_of_nonneg_left hr_sum_ge (by positivity)
        _ = π / 2 * Real.sqrt a * r.1 + π / 2 * Real.sqrt a * r.2 := by ring
    calc (1 / 4 : ℝ) * Real.exp (π / 6 * (Real.sqrt a * Y))
        ≤ (1 / 4 : ℝ) * Real.exp (π / 2 * Real.sqrt a * r.1 + π / 2 * Real.sqrt a * r.2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
      _ = ((1 / 2 : ℝ) * Real.exp (π / 2 * Real.sqrt a * r.1)) *
          ((1 / 2 : ℝ) * Real.exp (π / 2 * Real.sqrt a * r.2)) := by rw [Real.exp_add]; ring
      _ ≤ Real.cosh (π / 2 * Real.sqrt a * r.1) * Real.cosh (π / 2 * Real.sqrt a * r.2) :=
          mul_le_mul hc1 hc2 (by positivity) (Real.cosh_pos _).le
  set z : ℝ := Real.sqrt a * Y
  have hz_ge : a ≤ z := by
    calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha0.le).symm
      _ ≤ Real.sqrt a * Y := mul_le_mul_of_nonneg_left hYa (Real.sqrt_nonneg a)
  have hY_le_z : Y ≤ z := by
    calc Y = 1 * Y := (one_mul Y).symm
      _ ≤ Real.sqrt a * Y := mul_le_mul_of_nonneg_right (by linarith only [hsqa]) (by positivity)
  have hM_rpow : 32 * ((M : ℝ) + 1) ^ 6 * Real.sqrt ((M : ℝ) + 1) ≤ 32 * 3002 ^ 7 * z ^ 14 := by
    have hMp1_nn : 0 ≤ (M : ℝ) + 1 := by positivity
    have hsr : Real.sqrt ((M : ℝ) + 1) ≤ (M : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨hMp1_nn, by nlinarith only [show (1 : ℝ) ≤ (M : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) M]]⟩
    have h7 : ((M : ℝ) + 1) ^ 6 * Real.sqrt ((M : ℝ) + 1) ≤ ((M : ℝ) + 1) ^ 7 := by
      calc ((M : ℝ) + 1) ^ 6 * Real.sqrt ((M : ℝ) + 1) ≤ ((M : ℝ) + 1) ^ 6 * ((M : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hsr (pow_nonneg hMp1_nn 6)
        _ = ((M : ℝ) + 1) ^ 7 := by ring
    have hp7 : ((M : ℝ) + 1) ^ 7 ≤ (3002 * z ^ 2) ^ 7 := by
      refine pow_le_pow_left₀ hMp1_nn ?_ 7
      have hYz : Y ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by positivity) hY_le_z 2
      linarith only [hMp1_le, hYz]
    calc 32 * ((M : ℝ) + 1) ^ 6 * Real.sqrt ((M : ℝ) + 1)
        ≤ 32 * ((M : ℝ) + 1) ^ 7 := by linarith only [h7]
      _ ≤ 32 * (3002 * z ^ 2) ^ 7 := mul_le_mul_of_nonneg_left hp7 (by norm_num)
      _ = 32 * 3002 ^ 7 * z ^ 14 := by ring
  have ha13 : a ^ (13 / 7 : ℝ) ≤ z ^ 2 := by
    have h2 : a ^ (13 / 7 : ℝ) ≤ a ^ ((2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [ha4096]) (by norm_num)
    rw [Real.rpow_natCast] at h2
    exact h2.trans (pow_le_pow_left₀ ha0.le hz_ge 2)
  have hδh : 1 / (600 * a ^ (6 / 7 : ℝ)) * (1 / (49 * a)) ≤ spinDelta a * h ^ 2 := by
    unfold spinDelta
    have hh2 : 1 / (49 * a) ≤ h ^ 2 := by
      have : (1 / (7 * Real.sqrt a)) ^ 2 = 1 / (49 * a) := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt ha0.le]; norm_num
      rw [← this]
      exact pow_le_pow_left₀ (by positivity) hh_ge 2
    exact mul_le_mul_of_nonneg_left hh2 (by positivity)
  have ha_pow : a ^ (6 / 7 : ℝ) * a = a ^ (13 / 7 : ℝ) := by
    have h1 := Real.rpow_add ha0 (6 / 7 : ℝ) (1 : ℝ)
    rw [Real.rpow_one] at h1
    rw [← h1]; norm_num
  have hcoeff : 1 / (4 * 940800 * a ^ (13 / 7 : ℝ)) ≤ (1 / 2 : ℝ) * (spinDelta a * h ^ 2 / 16) * (1 / 4) := by
    calc 1 / (4 * 940800 * a ^ (13 / 7 : ℝ))
        = (1 / 2) * ((1 / (600 * a ^ (6 / 7 : ℝ)) * (1 / (49 * a))) / 16) * (1 / 4) := by
          rw [← ha_pow]; ring
      _ ≤ (1 / 2) * (spinDelta a * h ^ 2 / 16) * (1 / 4) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hδh (by norm_num)) (by norm_num))
            (by norm_num)
  have hfin := hAf z (haAf.trans hz_ge)
  have hz16 : z ^ 16 = z ^ (16 : ℝ) := by
    rw [← Real.rpow_natCast z 16]; norm_num
  rw [← hz16] at hfin
  calc 32 * ((M : ℝ) + 1) ^ 6 * Real.sqrt ((M : ℝ) + 1)
      ≤ 32 * 3002 ^ 7 * z ^ 14 := hM_rpow
    _ = (4 * 940800 * 32 * 3002 ^ 7 * z ^ 16) / (4 * 940800 * z ^ 2) := by
        have hz0 : z ≠ 0 := by linarith only [hz_ge, ha0]
        field_simp [hz0]
    _ ≤ Real.exp (π / 6 * z) / (4 * 940800 * a ^ (13 / 7 : ℝ)) :=
        div_le_div₀ (Real.exp_pos _).le hfin (by positivity) (mul_le_mul_of_nonneg_left ha13 (by norm_num))
    _ = ((1 / (4 * 940800 * a ^ (13 / 7 : ℝ))) * 4) * ((1 / 4) * Real.exp (π / 6 * z)) := by ring
    _ ≤ ((1 / 2 : ℝ) * (spinDelta a * h ^ 2 / 16)) * ((1 / 4) * Real.exp (π / 6 * z)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hcoeff]) (by positivity)
    _ ≤ (1 / 2 : ℝ) * (spinDelta a * h ^ 2 / 16) * spinW18 a r :=
        mul_le_mul_of_nonneg_left hW_ge (by have := spinDelta_pos ha0; positivity)

private lemma spinCont_interior_asymp {A_log6 A_int a T_log : ℝ}
    (ha4096 : 4096 ≤ a) (haAl6 : A_log6 ≤ a) (haAi : A_int ≤ a)
    (hAl6_bd : ∀ S : ℝ, A_log6 ≤ S → 2 * π * Real.exp 1 / 300 * Real.log S ≤ S ^ (2 * (1 / 12 : ℝ)))
    (hAi_bd : ∀ z : ℝ, A_int ≤ z → 4 * 96 * 27 * 256 * π ^ 2 * z ^ (7 / 2 : ℝ) ≤ Real.exp (1 * z))
    (hT1 : 1 ≤ T_log)
    {k : ℕ}
    (h2k_bd : 4 * (2 : ℝ) ^ (k + 3) / spinDelta a ≤ Real.exp (12 * (a + Real.sqrt a * spinTildeR T_log k))) :
    let R := spinTildeR T_log k
    let M := spinMk a R
    96 * R ^ 2 * max 2 (256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2)) *
        (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) *
        (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1) ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 3) * spinDelta a := by
  intro R M
  have ha0 : 0 < a := by linarith only [ha4096]
  have hR2 : 2 ≤ R := spinTildeR_ge_two hT1 k
  have hR0 : 0 < R := by linarith only [hR2]
  set S : ℝ := a + R ^ 2
  set H : ℝ := a + Real.sqrt a * R
  have hS_ge_a : a ≤ S := by dsimp [S]; linarith only [sq_nonneg R]
  have hS_ge_4096 : 4096 ≤ S := ha4096.trans hS_ge_a
  have hS0 : 0 < S := by linarith only [hS_ge_4096]
  have hlogS_ge : 3 ≤ Real.log S := by
    have he3 : Real.exp 3 ≤ S := by
      have hup : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le hup 3
        _ ≤ 4096 := by norm_num
        _ ≤ S := hS_ge_4096
    exact (le_of_eq (Real.log_exp 3).symm).trans (Real.log_le_log (Real.exp_pos 3) he3)
  have hm_ge : 300 * S / Real.log S ≤ ((M : ℝ) + 1) := by
    have hc : 300 * S / Real.log S ≤ (M : ℝ) := Nat.le_ceil _
    linarith only [hc]
  have h12H_le_18S : 12 * H ≤ 18 * S := by
    have ham : 2 * Real.sqrt a * R ≤ a + R ^ 2 := by
      have := sq_nonneg (Real.sqrt a - R)
      nlinarith only [this, Real.sq_sqrt ha0.le]
    dsimp [H, S]; linarith only [ham, sq_nonneg R]
  have h64_exp : Real.exp (6 * π * a + 4 * π * Real.sqrt a * R + 8 * π * R ^ 2) ≤ Real.exp (32 * S) := by
    refine Real.exp_le_exp.mpr ?_
    have hpi : π ≤ 3.15 := Real.pi_lt_d2.le
    have ham : 2 * Real.sqrt a * R ≤ a + R ^ 2 := by
      have := sq_nonneg (Real.sqrt a - R)
      nlinarith only [this, Real.sq_sqrt ha0.le]
    have h1 : 8 * π * R ^ 2 + 6 * π * a ≤ 8 * π * S := by
      dsimp [S]; nlinarith only [Real.pi_pos, ha0]
    have h2 : 4 * π * Real.sqrt a * R ≤ 2 * π * S := by
      dsimp [S]; nlinarith only [Real.pi_pos, ham]
    nlinarith only [h1, h2, hpi, hS0]
  have hmax_eq : max 2 (256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2)) =
      256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2) := by
    refine max_eq_right ?_
    have h1 : 1 ≤ Real.exp (8 * π * R ^ 2) := Real.one_le_exp (by positivity)
    have hpi3 : 3 ≤ π := by linarith only [Real.pi_gt_three]
    have hpi2 : 9 ≤ π ^ 2 := by nlinarith only [hpi3]
    have hR4 : 16 ≤ R ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ R ^ 4 := pow_le_pow_left₀ (by norm_num) hR2 4
    calc (2 : ℝ) ≤ 256 * 9 * 16 * 1 := by norm_num
      _ ≤ 256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2) := by gcongr
  rw [hmax_eq]
  have hpoly_bd : 4 * 96 * 27 * 256 * π ^ 2 * R ^ 7 ≤ Real.exp S := by
    have hR7 : R ^ 7 ≤ S ^ (7 / 2 : ℝ) := by
      have hR2S : R ^ 2 ≤ S := by dsimp [S]; linarith only [ha0]
      have hrp := Real.rpow_le_rpow (sq_nonneg R) hR2S (by norm_num : (0 : ℝ) ≤ 7 / 2)
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le] at hrp
      have h7eq : ((2 : ℕ) : ℝ) * (7 / 2 : ℝ) = ((7 : ℕ) : ℝ) := by norm_num
      rw [h7eq, Real.rpow_natCast] at hrp
      exact hrp
    have hAi := hAi_bd S (haAi.trans hS_ge_a)
    calc 4 * 96 * 27 * 256 * π ^ 2 * R ^ 7
        ≤ 4 * 96 * 27 * 256 * π ^ 2 * S ^ (7 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hR7 (by positivity)
      _ ≤ Real.exp (1 * S) := hAi
      _ = Real.exp S := by rw [one_mul]
  have hpow_bd : (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1) ≤ Real.exp (-100 * S) := by
    have hl_bd := hAl6_bd S (haAl6.trans hS_ge_a)
    have h216 : (2 * (1 / 12 : ℝ)) = 1 / 6 := by norm_num
    rw [h216] at hl_bd
    have hRS : R ≤ S ^ (1 / 2 : ℝ) := by
      have hR2S : R ^ 2 ≤ S := by dsimp [S]; linarith only [ha0]
      calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR0.le).symm
        _ ≤ Real.sqrt S := Real.sqrt_le_sqrt hR2S
        _ = S ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow S
    have hbase_le : 2 * π * Real.exp 1 * R / ((M : ℝ) + 1) ≤ S ^ (-(1 / 3 : ℝ)) := by
      calc 2 * π * Real.exp 1 * R / ((M : ℝ) + 1)
          ≤ 2 * π * Real.exp 1 * R / (300 * S / Real.log S) :=
            div_le_div_of_nonneg_left (by positivity) (div_pos (by positivity) (by linarith only [hlogS_ge])) hm_ge
        _ = ((2 * π * Real.exp 1 / 300) * Real.log S) * (R / S) := by
            field_simp [hS0.ne', (by linarith only [hlogS_ge] : Real.log S ≠ 0)]
        _ ≤ S ^ (1 / 6 : ℝ) * (S ^ (1 / 2 : ℝ) / S) :=
            mul_le_mul hl_bd (div_le_div_of_nonneg_right hRS hS0.le)
              (div_nonneg hR0.le hS0.le) (Real.rpow_nonneg hS0.le _)
        _ = S ^ (1 / 6 : ℝ) * (S ^ (1 / 2 : ℝ) * S ^ (-1 : ℝ)) := by
            rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
        _ = S ^ (-(1 / 3 : ℝ)) := by
            rw [← Real.rpow_add hS0, ← Real.rpow_add hS0]; congr 1; norm_num
    have hpow_rpow : (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1) ≤
        (S ^ (-(1 / 3 : ℝ))) ^ ((M : ℝ) + 1) := by
      rw [← Real.rpow_natCast (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) (M + 1)]
      have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      exact Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
    refine hpow_rpow.trans ?_
    rw [← Real.rpow_mul hS0.le, Real.rpow_def_of_pos hS0]
    refine Real.exp_le_exp.mpr ?_
    have h1 := (div_le_iff₀ (by linarith only [hlogS_ge] : 0 < Real.log S)).mp hm_ge
    linarith only [h1]
  have hprod_le_one :
      (4 * (2 : ℝ) ^ (k + 3) / spinDelta a) *
        (96 * R ^ 2 * (256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2)) *
          (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) *
          (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1)) ≤ 1 := by
    have hrearr :
        (4 * (2 : ℝ) ^ (k + 3) / spinDelta a) *
          (96 * R ^ 2 * (256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2)) *
            (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) *
            (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1)) =
          (4 * (2 : ℝ) ^ (k + 3) / spinDelta a) *
            (4 * 96 * 27 * 256 * π ^ 2 * R ^ 7) *
            Real.exp (6 * π * a + 4 * π * Real.sqrt a * R + 8 * π * R ^ 2) *
            (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1) / 4 := by
      have hexp : Real.exp (6 * π * a + 4 * π * Real.sqrt a * R) * Real.exp (8 * π * R ^ 2) =
          Real.exp (6 * π * a + 4 * π * Real.sqrt a * R + 8 * π * R ^ 2) := (Real.exp_add _ _).symm
      calc _ = (4 * (2 : ℝ) ^ (k + 3) / spinDelta a) * (4 * 96 * 27 * 256 * π ^ 2 * R ^ 7) *
            (Real.exp (6 * π * a + 4 * π * Real.sqrt a * R) * Real.exp (8 * π * R ^ 2)) *
            (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1) / 4 := by ring
        _ = _ := by rw [hexp]
    rw [hrearr]
    have hm1 : (4 * (2 : ℝ) ^ (k + 3) / spinDelta a) * (4 * 96 * 27 * 256 * π ^ 2 * R ^ 7) ≤
        Real.exp (12 * H) * Real.exp S :=
      mul_le_mul h2k_bd hpoly_bd (by positivity) (Real.exp_pos _).le
    have hm2 : ((4 * (2 : ℝ) ^ (k + 3) / spinDelta a) * (4 * 96 * 27 * 256 * π ^ 2 * R ^ 7)) *
        Real.exp (6 * π * a + 4 * π * Real.sqrt a * R + 8 * π * R ^ 2) ≤
        (Real.exp (12 * H) * Real.exp S) * Real.exp (32 * S) :=
      mul_le_mul hm1 h64_exp (Real.exp_pos _).le (by positivity)
    have hm3 : ((4 * (2 : ℝ) ^ (k + 3) / spinDelta a) * (4 * 96 * 27 * 256 * π ^ 2 * R ^ 7) *
        Real.exp (6 * π * a + 4 * π * Real.sqrt a * R + 8 * π * R ^ 2)) *
        (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1) ≤
        (Real.exp (12 * H) * Real.exp S * Real.exp (32 * S)) * Real.exp (-100 * S) :=
      mul_le_mul hm2 hpow_bd (by positivity) (by positivity)
    calc ((4 * (2 : ℝ) ^ (k + 3) / spinDelta a) * (4 * 96 * 27 * 256 * π ^ 2 * R ^ 7) *
            Real.exp (6 * π * a + 4 * π * Real.sqrt a * R + 8 * π * R ^ 2) *
            (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1)) / 4
        ≤ (Real.exp (12 * H) * Real.exp S * Real.exp (32 * S) * Real.exp (-100 * S)) / 1 :=
          div_le_div₀ (by positivity) hm3 one_pos (by norm_num)
      _ ≤ (Real.exp (18 * S) * Real.exp S * Real.exp (32 * S) * Real.exp (-100 * S)) := by
          rw [div_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr h12H_le_18S) (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (-49 * S) := by simp_rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hS0])
      _ = 1 := Real.exp_zero
  have hfac_pos : 0 < 4 * (2 : ℝ) ^ (k + 3) / spinDelta a := by
    have := spinDelta_pos ha0; positivity
  have hdiv : 96 * R ^ 2 * (256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2)) *
      (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) *
      (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1) ≤
      1 / (4 * (2 : ℝ) ^ (k + 3) / spinDelta a) :=
    (le_div_iff₀' hfac_pos).mpr hprod_le_one
  refine hdiv.trans_eq ?_
  rw [one_div_div, div_pow, one_pow]; ring

private lemma spinCont_direct_asymp {a T_log : ℝ} (ha4096 : 4096 ≤ a) (hT1 : 1 ≤ T_log)
    (h5a : 5 * a ≤ a ^ (6 / 5 : ℝ)) (h2a2 : 2 * a ^ 2 ≤ a ^ (11 / 5 : ℝ))
    (h4sqa : 4 / Real.sqrt a ≤ a ^ (-(1 / 3 : ℝ)))
    {k : ℕ}
    (h2k_bd : 4 * (2 : ℝ) ^ (k + 3) / spinDelta a ≤ Real.exp (12 * (a + Real.sqrt a * spinTildeR T_log k))) :
    let R := spinTildeR T_log k
    let M := spinMk a R
    48 * (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) *
        (4 / Real.sqrt a) ^ (M + 1) ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 3) * spinDelta a := by
  intro R M
  have ha0 : 0 < a := by linarith only [ha4096]
  have hsqa : 64 ≤ Real.sqrt a := by
    calc (64 : ℝ) = Real.sqrt 4096 := by norm_num
      _ ≤ Real.sqrt a := Real.sqrt_le_sqrt ha4096
  have hR2 : 2 ≤ R := spinTildeR_ge_two hT1 k
  have hR0 : 0 < R := by linarith only [hR2]
  set S : ℝ := a + R ^ 2
  set H : ℝ := a + Real.sqrt a * R
  have hS_ge_4096 : 4096 ≤ S := by dsimp [S]; linarith only [ha4096, sq_nonneg R]
  have hS0 : 0 < S := by linarith only [hS_ge_4096]
  have hlogS_ge : 3 ≤ Real.log S := by
    have he3 : Real.exp 3 ≤ S := by
      have hup : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le hup 3
        _ ≤ 4096 := by norm_num
        _ ≤ S := hS_ge_4096
    exact (le_of_eq (Real.log_exp 3).symm).trans (Real.log_le_log (Real.exp_pos 3) he3)
  have hm_ge : 300 * S / Real.log S ≤ ((M : ℝ) + 1) := by
    have hc : 300 * S / Real.log S ≤ (M : ℝ) := Nat.le_ceil _
    linarith only [hc]
  have hm_loga : 150 * H ≤ ((M : ℝ) + 1) * Real.log a := by
    have hla : 1 ≤ Real.log a := by
      have he1 : Real.exp 1 ≤ a := Real.exp_one_lt_d9.le.trans (by linarith only [ha4096])
      exact (le_of_eq (Real.log_exp 1).symm).trans (Real.log_le_log (Real.exp_pos 1) he1)
    have hla0 : 0 < Real.log a := by linarith only [hla]
    have hlogS0 : 0 < Real.log S := by linarith only [hlogS_ge]
    rcases le_or_gt R (2 * Real.sqrt a) with hR_small | hR_mid
    · have hS_le : S ≤ 5 * a := by
        have hR2' : R ^ 2 ≤ (2 * Real.sqrt a) ^ 2 := pow_le_pow_left₀ hR0.le hR_small 2
        rw [mul_pow, Real.sq_sqrt ha0.le] at hR2'
        dsimp [S]; linarith only [hR2']
      have hlogS : Real.log S ≤ (6 / 5 : ℝ) * Real.log a := by
        calc Real.log S ≤ Real.log (a ^ (6 / 5 : ℝ)) := Real.log_le_log hS0 (hS_le.trans h5a)
          _ = (6 / 5 : ℝ) * Real.log a := Real.log_rpow ha0 _
      have hSH : (2 / 3 : ℝ) * H ≤ S := by
        have hsq : 0 ≤ (Real.sqrt a - R) ^ 2 := sq_nonneg _
        dsimp [H, S]; nlinarith only [hsq, Real.sq_sqrt ha0.le]
      have hH_nn : 0 ≤ H := by dsimp [H]; positivity
      have h1 : 300 * S ≤ ((M : ℝ) + 1) * Real.log S := (div_le_iff₀ hlogS0).mp hm_ge
      have h2 : ((M : ℝ) + 1) * Real.log S ≤ ((M : ℝ) + 1) * ((6 / 5 : ℝ) * Real.log a) :=
        mul_le_mul_of_nonneg_left hlogS (by positivity)
      linarith only [hSH, h1, h2, hH_nn]
    · rcases le_or_gt R a with hR_le_a | hR_gt_a
      · have hS_le : S ≤ 2 * a ^ 2 := by
          have hR2' : R ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hR0.le hR_le_a 2
          have haa2 : a ≤ a ^ 2 := by nlinarith only [ha4096]
          dsimp [S]; linarith only [hR2', haa2]
        have hlogS : Real.log S ≤ (11 / 5 : ℝ) * Real.log a := by
          calc Real.log S ≤ Real.log (a ^ (11 / 5 : ℝ)) := Real.log_le_log hS0 (hS_le.trans h2a2)
            _ = (11 / 5 : ℝ) * Real.log a := Real.log_rpow ha0 _
        have hSH : (4 / 3 : ℝ) * H ≤ S := by
          have ha_le : a ≤ (1 / 2 : ℝ) * Real.sqrt a * R := by
            nlinarith only [hR_mid, Real.sq_sqrt ha0.le, Real.sqrt_nonneg a]
          have hSR2 : 2 * Real.sqrt a * R ≤ S := by
            have h1 : 2 * Real.sqrt a * R ≤ R ^ 2 := by nlinarith only [hR_mid, hR0]
            dsimp [S]; linarith only [ha0, h1]
          dsimp [H]; linarith only [ha_le, hSR2]
        have hH_nn : 0 ≤ H := by dsimp [H]; positivity
        have h1 : 300 * S ≤ ((M : ℝ) + 1) * Real.log S := (div_le_iff₀ hlogS0).mp hm_ge
        have h2 : ((M : ℝ) + 1) * Real.log S ≤ ((M : ℝ) + 1) * ((11 / 5 : ℝ) * Real.log a) :=
          mul_le_mul_of_nonneg_left hlogS (by positivity)
        linarith only [hSH, h1, h2, hH_nn]
      · have hS_le : S ≤ R ^ 3 := by
          have h1 : S ≤ 2 * R ^ 2 := by
            have haR2 : a ≤ R ^ 2 := by nlinarith only [hR_gt_a, hR2]
            dsimp [S]; linarith only [haR2]
          have h2 : 2 * R ^ 2 ≤ R ^ 3 := by nlinarith only [hR2, sq_nonneg R]
          exact h1.trans h2
        have hlogS : Real.log S ≤ 3 * Real.log R := by
          have heq : R ^ 3 = R ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast R 3).symm
          calc Real.log S ≤ Real.log (R ^ 3) := Real.log_le_log hS0 hS_le
            _ = Real.log (R ^ ((3 : ℕ) : ℝ)) := by rw [heq]
            _ = 3 * Real.log R := by rw [Real.log_rpow hR0]; norm_num
        have halogR : a * Real.log R ≤ R * Real.log a := by
          have hlin : Real.log (R / a) ≤ R / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
          rw [Real.log_div hR0.ne' ha0.ne'] at hlin
          have hmul : a * (Real.log R - Real.log a) ≤ R - a := by
            have := mul_le_mul_of_nonneg_left hlin ha0.le
            have heq1 : a * (R / a - 1) = R - a := by field_simp [ha0.ne']
            linarith only [this, heq1]
          have hRa : R - a ≤ (R - a) * Real.log a :=
            le_mul_of_one_le_right (by linarith only [hR_gt_a]) hla
          linarith only [hmul, hRa]
        have haR_le : a * R * Real.log R ≤ R ^ 2 * Real.log a := by
          calc a * R * Real.log R = R * (a * Real.log R) := by ring
            _ ≤ R * (R * Real.log a) := mul_le_mul_of_nonneg_left halogR hR0.le
            _ = R ^ 2 * Real.log a := by ring
        have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith only [hR2])
        have hSR2 : R ^ 2 ≤ S := by dsimp [S]; linarith only [ha0]
        have hH_le_aR : H ≤ (1 / 32 : ℝ) * (a * R) := by
          have haR_a : a ≤ (1 / 64 : ℝ) * (a * R) := by nlinarith only [ha4096, hR_gt_a]
          have hsqR_aR : Real.sqrt a * R ≤ (1 / 64 : ℝ) * (a * R) := by
            calc Real.sqrt a * R ≤ (Real.sqrt a / 64) * (Real.sqrt a * R) := by
                  nlinarith only [hsqa, mul_nonneg (Real.sqrt_nonneg a) hR0.le]
              _ = (1 / 64 : ℝ) * ((Real.sqrt a * Real.sqrt a) * R) := by ring
              _ = (1 / 64 : ℝ) * (a * R) := by rw [Real.mul_self_sqrt ha0.le]
          dsimp [H]; linarith only [haR_a, hsqR_aR]
        have h1 : 300 * S ≤ ((M : ℝ) + 1) * Real.log S := (div_le_iff₀ hlogS0).mp hm_ge
        have hM_mul : 300 * (a * R) * Real.log R ≤ ((M : ℝ) + 1) * Real.log a * (3 * Real.log R) := by
          have hR2log : 300 * (a * R) * Real.log R ≤ 300 * R ^ 2 * Real.log a := by
            have := mul_le_mul_of_nonneg_left haR_le (by norm_num : (0 : ℝ) ≤ 300)
            linarith only [this]
          have hRSlog : 300 * R ^ 2 * Real.log a ≤ 300 * S * Real.log a :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSR2 (by norm_num)) hla0.le
          have h1log : 300 * S * Real.log a ≤ ((M : ℝ) + 1) * Real.log S * Real.log a :=
            mul_le_mul_of_nonneg_right h1 hla0.le
          have hMSlog : ((M : ℝ) + 1) * Real.log S * Real.log a ≤
              ((M : ℝ) + 1) * Real.log a * (3 * Real.log R) := by
            have := mul_le_mul_of_nonneg_left hlogS (by positivity : 0 ≤ ((M : ℝ) + 1) * Real.log a)
            linarith only [this]
          linarith only [hR2log, hRSlog, h1log, hMSlog]
        have hdivR : 100 * (a * R) ≤ ((M : ℝ) + 1) * Real.log a :=
          (mul_le_mul_iff_left₀ hlogR_pos).mp (by linarith only [hM_mul])
        have haR_nn : 0 ≤ a * R := mul_nonneg ha0.le hR0.le
        linarith only [hH_le_aR, hdivR, haR_nn]
  have hpow_dir : (4 / Real.sqrt a) ^ (M + 1) ≤ Real.exp (-50 * H) := by
    have hp1 : (4 / Real.sqrt a) ^ (M + 1) ≤ (a ^ (-(1 / 3 : ℝ))) ^ ((M : ℝ) + 1) := by
      rw [← Real.rpow_natCast (4 / Real.sqrt a) (M + 1)]
      have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      exact Real.rpow_le_rpow (by positivity) h4sqa (by positivity)
    refine hp1.trans ?_
    rw [← Real.rpow_mul ha0.le, Real.rpow_def_of_pos ha0]
    exact Real.exp_le_exp.mpr (by linarith only [hm_loga])
  have hconst_bd : 4 * 48 * 27 * R ≤ Real.exp (3 * H) := by
    have hlog5184 : Real.log (4 * 48 * 27 * R) ≤ 3 * H := by
      rw [Real.log_mul (by norm_num) hR0.ne']
      have h1 : Real.log (4 * 48 * 27) ≤ 2 * a := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 * 48 * 27), ha4096]
      have h2 : Real.log R ≤ R := by linarith only [Real.log_le_sub_one_of_pos hR0]
      have hRa : R ≤ H := by
        dsimp [H]; nlinarith only [hsqa, hR0, ha0]
      have hH_ge_a : a ≤ H := by
        dsimp [H]; linarith only [mul_nonneg (Real.sqrt_nonneg a) hR0.le]
      linarith only [h1, h2, hRa, hH_ge_a]
    exact (Real.log_le_iff_le_exp (by positivity)).mp hlog5184
  have hmid_exp : Real.exp (6 * π * a + 4 * π * Real.sqrt a * R) ≤ Real.exp (19 * H) := by
    refine Real.exp_le_exp.mpr ?_
    have hpi : π ≤ 3.15 := Real.pi_lt_d2.le
    dsimp [H]; nlinarith only [Real.pi_pos, hpi, ha0, mul_nonneg (Real.sqrt_nonneg a) hR0.le]
  have hprod_dir :
      (4 * (2 : ℝ) ^ (k + 3) / spinDelta a) *
        (48 * (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) *
          (4 / Real.sqrt a) ^ (M + 1)) ≤ 1 := by
    have hrearr :
        (4 * (2 : ℝ) ^ (k + 3) / spinDelta a) *
          (48 * (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) *
            (4 / Real.sqrt a) ^ (M + 1)) =
          (4 * (2 : ℝ) ^ (k + 3) / spinDelta a) *
            (4 * 48 * 27 * R) *
            Real.exp (6 * π * a + 4 * π * Real.sqrt a * R) *
            (4 / Real.sqrt a) ^ (M + 1) / 4 := by ring
    rw [hrearr]
    have hm1 : (4 * (2 : ℝ) ^ (k + 3) / spinDelta a) * (4 * 48 * 27 * R) ≤ Real.exp (12 * H) * Real.exp (3 * H) :=
      mul_le_mul h2k_bd hconst_bd (by positivity) (Real.exp_pos _).le
    have hm2 : ((4 * (2 : ℝ) ^ (k + 3) / spinDelta a) * (4 * 48 * 27 * R)) *
        Real.exp (6 * π * a + 4 * π * Real.sqrt a * R) ≤
        (Real.exp (12 * H) * Real.exp (3 * H)) * Real.exp (19 * H) :=
      mul_le_mul hm1 hmid_exp (Real.exp_pos _).le (by positivity)
    have hm3 : ((4 * (2 : ℝ) ^ (k + 3) / spinDelta a) * (4 * 48 * 27 * R) *
        Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) * (4 / Real.sqrt a) ^ (M + 1) ≤
        (Real.exp (12 * H) * Real.exp (3 * H) * Real.exp (19 * H)) * Real.exp (-50 * H) :=
      mul_le_mul hm2 hpow_dir (by positivity) (by positivity)
    calc ((4 * (2 : ℝ) ^ (k + 3) / spinDelta a) * (4 * 48 * 27 * R) *
            Real.exp (6 * π * a + 4 * π * Real.sqrt a * R) * (4 / Real.sqrt a) ^ (M + 1)) / 4
        ≤ (Real.exp (12 * H) * Real.exp (3 * H) * Real.exp (19 * H) * Real.exp (-50 * H)) / 1 :=
          div_le_div₀ (by positivity) hm3 one_pos (by norm_num)
      _ = Real.exp (-16 * H) := by rw [div_one]; simp_rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [ha0, mul_nonneg (Real.sqrt_nonneg a) hR0.le])
      _ = 1 := Real.exp_zero
  have hfac_pos : 0 < 4 * (2 : ℝ) ^ (k + 3) / spinDelta a := by
    have := spinDelta_pos ha0; positivity
  have hdiv : 48 * (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) *
      (4 / Real.sqrt a) ^ (M + 1) ≤ 1 / (4 * (2 : ℝ) ^ (k + 3) / spinDelta a) :=
    (le_div_iff₀' hfac_pos).mpr hprod_dir
  refine hdiv.trans_eq ?_
  rw [one_div_div, div_pow, one_pow]; ring

lemma spinCont_shell_asymp :
    ∃ a₄ : ℝ, 4096 ≤ a₄ ∧
      ∀ {a T_log : ℝ}, a₄ ≤ a → (1 / 10 : ℝ) * a ≤ T_log → T_log ≤ a →
        (3 / 2 : ℝ) ≤ T_log ∧
        (∀ (k : ℕ), 1 ≤ k →
          let R := spinTildeR T_log k
          let M := spinMk a R
          let h := spinShellH T_log k
          let r_prev := spinShellR T_log (k - 1)
          1 ≤ M ∧
          (∀ r : ℝ × ℝ, r_prev ≤ max r.1 r.2 → 2 * T_log - 1 ≤ r.1 ^ 2 + r.2 ^ 2 →
            0 ≤ r.1 → 0 ≤ r.2 →
            32 * ((M : ℝ) + 1) ^ 6 * Real.sqrt ((M : ℝ) + 1) ≤
              (1 / 2 : ℝ) * (spinDelta a * h ^ 2 / 16) * spinW18 a r) ∧
          96 * R ^ 2 * max 2 (256 * π ^ 2 * R ^ 4 * Real.exp (8 * π * R ^ 2)) *
              (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) *
              (2 * π * Real.exp 1 * R / ((M : ℝ) + 1)) ^ (M + 1) ≤
            (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 3) * spinDelta a ∧
          48 * (27 * R * Real.exp (6 * π * a + 4 * π * Real.sqrt a * R)) *
              (4 / Real.sqrt a) ^ (M + 1) ≤
            (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 3) * spinDelta a) := by
  obtain ⟨A_floor, _, hAf⟩ :=
    rpow_le_exp_of_large (p := 16) (c := π / 6) (C := 4 * 940800 * 32 * (3002 : ℝ) ^ 7)
      (by norm_num) (by positivity) (by positivity)
  obtain ⟨A_log6, _, hAl6_bd⟩ :=
    mul_log_le_rpow_of_large (q := (1 / 12 : ℝ)) (C := 2 * π * Real.exp 1 / 300)
      (by norm_num) (by positivity)
  obtain ⟨A_int, _, hAi_bd⟩ :=
    rpow_le_exp_of_large (p := (7 / 2 : ℝ)) (c := 1) (C := 4 * 96 * 27 * 256 * π ^ 2)
      (by norm_num) one_pos (by positivity)
  let a₄ : ℝ := max 4096 (max A_floor (max A_log6 A_int))
  refine ⟨a₄, le_max_left _ _, fun {a T_log} ha hT_lo hT_hi => ?_⟩
  have ha4096 : 4096 ≤ a := (le_max_left _ _).trans ha
  have haAf : A_floor ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have haAl6 : A_log6 ≤ a :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha
  have haAi : A_int ≤ a :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha
  have ha0 : 0 < a := by linarith only [ha4096]
  have hsqa : 64 ≤ Real.sqrt a := by
    calc (64 : ℝ) = Real.sqrt 4096 := by norm_num
      _ ≤ Real.sqrt a := Real.sqrt_le_sqrt ha4096
  have hT32 : (3 / 2 : ℝ) ≤ T_log := by linarith only [hT_lo, ha4096]
  have hT1 : 1 ≤ T_log := by linarith only [hT32]
  have h5a : 5 * a ≤ a ^ (6 / 5 : ℝ) := by
    have hp : (5 : ℝ) ≤ a ^ (1 / 5 : ℝ) := by
      calc (5 : ℝ) = ((3125 : ℝ) ^ (1 / 5 : ℝ)) := by norm_num
        _ ≤ a ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith only [ha4096]) (by norm_num)
    calc 5 * a ≤ a ^ (1 / 5 : ℝ) * a := mul_le_mul_of_nonneg_right hp ha0.le
      _ = a ^ (1 / 5 : ℝ) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = a ^ (6 / 5 : ℝ) := by rw [← Real.rpow_add ha0]; norm_num
  have h2a2 : 2 * a ^ 2 ≤ a ^ (11 / 5 : ℝ) := by
    have hp : (2 : ℝ) ≤ a ^ (1 / 5 : ℝ) := by
      calc (2 : ℝ) = ((32 : ℝ) ^ (1 / 5 : ℝ)) := by norm_num
        _ ≤ a ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith only [ha4096]) (by norm_num)
    calc 2 * a ^ 2 ≤ a ^ (1 / 5 : ℝ) * a ^ 2 := mul_le_mul_of_nonneg_right hp (sq_nonneg a)
      _ = a ^ (1 / 5 : ℝ) * a ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ = a ^ (11 / 5 : ℝ) := by rw [← Real.rpow_add ha0]; norm_num
  have h4sqa : 4 / Real.sqrt a ≤ a ^ (-(1 / 3 : ℝ)) := by
    have hp : (4 : ℝ) ≤ a ^ (1 / 6 : ℝ) := by
      calc (4 : ℝ) = ((4096 : ℝ) ^ (1 / 6 : ℝ)) := by norm_num
        _ ≤ a ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) ha4096 (by norm_num)
    rw [Real.sqrt_eq_rpow, div_le_iff₀ (Real.rpow_pos_of_pos ha0 _)]
    calc (4 : ℝ) ≤ a ^ (1 / 6 : ℝ) := hp
      _ = a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add ha0]; norm_num
  have hlog2_le : Real.log 2 ≤ 3 / 4 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num) 3
    have h2 : (2 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by
      have : (2 : ℝ) ≤ ∑ i ∈ Finset.range 3, (3 / 4 : ℝ) ^ i / i.factorial := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      exact this.trans hsum
    exact (Real.log_le_log zero_lt_two h2).trans_eq (Real.log_exp _)
  have hlogδ : Real.log (1 / spinDelta a) ≤ a := by
    have heq : 1 / spinDelta a = 600 * a ^ (6 / 7 : ℝ) := by unfold spinDelta; rw [one_div_one_div]
    rw [heq, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos ha0 _).ne', Real.log_rpow ha0]
    have hl600 : Real.log 600 ≤ 600 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 600)]
    have hla : Real.log a ≤ 2 * Real.sqrt a := by
      have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ha0)
      have ha_eq : Real.log a = 2 * Real.log (Real.sqrt a) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow ha0]; ring
      linarith only [hsq, ha_eq]
    have hsq_le : 64 * Real.sqrt a ≤ a := by nlinarith only [hsqa, Real.mul_self_sqrt ha0.le]
    linarith only [hl600, hla, hsq_le, ha4096]
  have hRStar_le : (spinRStar T_log : ℝ) ≤ 2 * Real.sqrt a := by
    unfold spinRStar
    have h1 : (Nat.ceil (Real.sqrt (2 * T_log)) : ℝ) < Real.sqrt (2 * T_log) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.sqrt (2 * T_log) ≤ Real.sqrt (2 * a) := Real.sqrt_le_sqrt (by linarith only [hT_hi])
    have hs2 : Real.sqrt (2 * a) = Real.sqrt 2 * Real.sqrt a := Real.sqrt_mul zero_le_two a
    have hs2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    push_cast; nlinarith only [h1, h2, hs2, hs2_le, hsqa]
  have hh0_ge : 1 / (7 * Real.sqrt a) ≤ spinH0 T_log := by
    unfold spinH0 spinN0
    refine one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))) ?_
    have h1 : (Nat.ceil (4 * Real.sqrt (2 * T_log)) : ℝ) < 4 * Real.sqrt (2 * T_log) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.sqrt (2 * T_log) ≤ Real.sqrt (2 * a) := Real.sqrt_le_sqrt (by linarith only [hT_hi])
    have hs2 : Real.sqrt (2 * a) = Real.sqrt 2 * Real.sqrt a := Real.sqrt_mul zero_le_two a
    have hs2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    nlinarith only [h1, h2, hs2, hs2_le, hsqa]
  have hK0_le : (spinK0 T_log : ℝ) ≤ 14 * a := by
    have hN : (spinN0 T_log : ℝ) ≤ 7 * Real.sqrt a := by
      unfold spinN0
      have h1 : (Nat.ceil (4 * Real.sqrt (2 * T_log)) : ℝ) < 4 * Real.sqrt (2 * T_log) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : Real.sqrt (2 * T_log) ≤ Real.sqrt (2 * a) := Real.sqrt_le_sqrt (by linarith only [hT_hi])
      have hs2 : Real.sqrt (2 * a) = Real.sqrt 2 * Real.sqrt a := Real.sqrt_mul zero_le_two a
      have hs2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith only [h1, h2, hs2, hs2_le, hsqa]
    have hKle : spinK0 T_log ≤ spinN0 T_log * spinRStar T_log := by unfold spinK0; omega
    calc (spinK0 T_log : ℝ) ≤ (spinN0 T_log : ℝ) * (spinRStar T_log : ℝ) := by exact_mod_cast hKle
      _ ≤ (7 * Real.sqrt a) * (2 * Real.sqrt a) :=
          mul_le_mul hN hRStar_le (Nat.cast_nonneg _) (by positivity)
      _ = 14 * Real.sqrt a ^ 2 := by ring
      _ = 14 * a := by rw [Real.sq_sqrt ha0.le]
  refine ⟨hT32, fun k hk => ?_⟩
  intro R M h r_prev
  have hR2 : 2 ≤ R := spinTildeR_ge_two hT1 k
  have hS_ge_4096 : 4096 ≤ a + R ^ 2 := by linarith only [ha4096, sq_nonneg R]
  have hlogS_ge : 3 ≤ Real.log (a + R ^ 2) := by
    have he3 : Real.exp 3 ≤ a + R ^ 2 := by
      have hup : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le hup 3
        _ ≤ 4096 := by norm_num
        _ ≤ a + R ^ 2 := hS_ge_4096
    exact (le_of_eq (Real.log_exp 3).symm).trans (Real.log_le_log (Real.exp_pos 3) he3)
  have hM1 : 1 ≤ M := by
    unfold M spinMk
    exact Nat.one_le_ceil_iff.mpr (div_pos (by positivity) (by linarith only [hlogS_ge]))
  have hk_le : (k : ℝ) - 1 ≤ 14 * a + R := by
    have hk_sub : ((k - 1 : ℕ) : ℝ) ≤ 14 * a + R := by
      by_cases hkm : k - 1 ≤ spinK0 T_log
      · calc ((k - 1 : ℕ) : ℝ) ≤ (spinK0 T_log : ℝ) := by exact_mod_cast hkm
          _ ≤ 14 * a := hK0_le
          _ ≤ 14 * a + R := by linarith only [hR2]
      · have hr_ge : ((k - 1 - spinK0 T_log : ℕ) : ℝ) ≤ spinShellR T_log (k - 1) := by
          unfold spinShellR
          split_ifs
          linarith only [Nat.cast_nonneg (α := ℝ) (spinRStar T_log)]
        have hr_le_R : spinShellR T_log (k - 1) ≤ R :=
          ((spinShellR_strictMono hT1).monotone (by omega : k - 1 ≤ k + 1)).trans (le_max_right _ _)
        have hsum : (k - 1 : ℕ) = spinK0 T_log + (k - 1 - spinK0 T_log) := by omega
        rw [hsum, Nat.cast_add]
        linarith only [hK0_le, hr_ge, hr_le_R]
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
    linarith only [hk_sub, hk1_cast]
  have h2k_bd : 4 * (2 : ℝ) ^ (k + 3) / spinDelta a ≤ Real.exp (12 * (a + Real.sqrt a * R)) := by
    have hδ0 : 0 < spinDelta a := spinDelta_pos ha0
    have h2_pow : (2 : ℝ) ^ (k + 5) ≤ Real.exp ((3 / 4 : ℝ) * ((k : ℝ) + 5)) := by
      have hexp2 : (2 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := (Real.log_le_iff_le_exp zero_lt_two).mp hlog2_le
      calc (2 : ℝ) ^ (k + 5) ≤ (Real.exp (3 / 4 : ℝ)) ^ (k + 5) :=
            pow_le_pow_left₀ zero_le_two hexp2 (k + 5)
        _ = Real.exp (((k + 5 : ℕ) : ℝ) * (3 / 4 : ℝ)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp ((3 / 4 : ℝ) * ((k : ℝ) + 5)) := by push_cast; ring_nf
    have hinvδ : 1 / spinDelta a ≤ Real.exp a :=
      (Real.log_le_iff_le_exp (one_div_pos.mpr hδ0)).mp hlogδ
    have hRa : R ≤ Real.sqrt a * R := by nlinarith only [hsqa, hR2]
    have hexp_sum : (3 / 4 : ℝ) * ((k : ℝ) + 5) + a ≤ 12 * (a + Real.sqrt a * R) := by
      linarith only [hk_le, ha4096, hRa, hR2]
    calc 4 * (2 : ℝ) ^ (k + 3) / spinDelta a
        = (2 : ℝ) ^ (k + 5) * (1 / spinDelta a) := by
          rw [show k + 5 = (k + 3) + 2 by omega, pow_add]; ring
      _ ≤ Real.exp ((3 / 4 : ℝ) * ((k : ℝ) + 5)) * Real.exp a :=
          mul_le_mul h2_pow hinvδ (by positivity) (by positivity)
      _ = Real.exp ((3 / 4 : ℝ) * ((k : ℝ) + 5) + a) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (12 * (a + Real.sqrt a * R)) := Real.exp_le_exp.mpr hexp_sum
  exact ⟨hM1,
    spinCont_floor_asymp ha4096 haAf hAf hT_lo hT1 hRStar_le hh0_ge hk,
    spinCont_interior_asymp ha4096 haAl6 haAi hAl6_bd hAi_bd hT1 h2k_bd,
    spinCont_direct_asymp ha4096 hT1 h5a h2a2 h4sqa h2k_bd⟩


/-! ### Axiom guards -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinCont_shell_asymp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinCont_shell_asymp

/-- info: 'FormalResearch.ModularBootstrap.Spin.twelve_mul_xiBar_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.twelve_mul_xiBar_ge

/-- info: 'FormalResearch.ModularBootstrap.Spin.twelve_mul_xiBar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.twelve_mul_xiBar_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.spin_weighted_power_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spin_weighted_power_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinP0_le_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinP0_le_prod

/-- info: 'FormalResearch.ModularBootstrap.Spin.spinK0_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.spinK0_pos

end FormalResearch.ModularBootstrap.Spin
