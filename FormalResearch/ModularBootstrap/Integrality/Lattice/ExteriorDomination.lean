module

public import FormalResearch.ModularBootstrap.Integrality.Lattice.ExteriorBounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Ratio form and reserve domination for INT-6 exterior repairs (`int:int-spin`, `int:amgm-floor`)

Paper: `CFT/modular_bootstrap/paper/integrality_lattice.tex`, proof of Theorem INT-6
(`int:int-spin`), lines 201--220, using the chiral-boundary reserve floor of Lemma INT-5B
(`int:amgm-floor`, `int:amgm-eq`) and the summed exterior composite-repair bounds from
`Integrality/Lattice/ExteriorBounds.lean`.
Design: `CFT/modular_bootstrap/notes/INT6_LEAN_PATH.md`, package 5.

Every absolute constant (`int6Kappa`, `int6C1`, `int6C2`, `int6D`, `int6C3`, `int6C4`, `int6K`,
`int6PolyConst`, `int6AThreshold`) is given explicitly (no existential constants):
1. **Counting bound to `exp(C_1 H)`** (`int6_counting_to_exp`, line 202):
   `(9 / 4) * (2 √B exp(6 π a + 4 π H)) ≤ exp(int6C1 * H)` with `int6C1 = 16 π + 3`.
2. **Pure real-analysis ratio bounds against `int:amgm-floor`** (lines 207--220), taking the
   floor `c_5 a⁻¹ (1 + E)^{-25/14} exp(κ √(a E)) ≤ ρ` and budget bounds `1 / (8 B²) ≤ b_k`,
   `c_δ a^{-42} ≤ δ` as hypotheses (`c_δ = 1` for regular INT-6, `c_δ = 1/2` for swap-invariant):
   - Far direct ratio (`int6_far_direct_ratio_le`, `int6_far_direct_ratio_le_half`):
     `≤ exp(C_2 H - (1/2) κ √(a E))`, and `≤ exp(-H) ≤ 1/2` on `E ≥ D B`.
   - Near direct ratio (`int6_near_direct_ratio_le`, `int6_near_direct_ratio_le_half`):
     `≤ exp(C_3 B - 2 m)`, and `≤ exp(-B) ≤ 1/2` for `2 m ≥ (C_3 + 1) B`.
   - Inversion ratio (`int6_inversion_ratio_le`, `int6_inversion_ratio_le_half`):
     `≤ exp(C_4 B - 2 m)` for all `E > B`, and `≤ exp(-B) ≤ 1/2` for `2 m ≥ (C_4 + 1) B`.
   - Combined domination (`int6_exterior_budget_domination_of_split`):
     `directTerm + inversionTerm ≤ b_k * δ * ρ` for all `E > B`.
3. **End-to-end summed exterior density domination**
   (`sum_abs_compositeRepairOmegaDensity_le_reserve_budget`,
   `LatticePreRepairStep.sum_abs_compositeRepairOmegaDensity_le_reserve_budget`):
   connects `ExteriorBounds` and `LatticePreRepairStep` directly to the pointwise exterior
   domination `∑ |compositeRepairOmegaDensity ...| ≤ int6Budget j * δ * ρ` needed to discharge
   `ShellSetup.CellStep.R_le` in the Theorem INT-6 assembly.
-/

@[expose] public section

open Real MeasureTheory Set Finset
open scoped BigOperators ENNReal Nat

namespace FormalResearch.ModularBootstrap.Integrality.Lattice

open FormalResearch.ModularBootstrap.Integrality
open FormalResearch.ModularBootstrap.Integrality.BandInverse

/-! ## Section 1: Explicit absolute constants for Theorem INT-6 -/

/-- The AM--GM reserve exponent `κ = 4 π √2 / 7` from Lemma INT-5B (`int:amgm-floor`, line 108). -/
noncomputable def int6Kappa : ℝ := 4 * π * Real.sqrt 2 / 7

/-- Explicit exponent `C₁ = 16 π + 3` in `N_k ≤ exp(C₁ H)` (`integrality_lattice.tex`, line 202). -/
noncomputable def int6C1 : ℝ := 16 * π + 3

/-- Explicit far-direct exponent `C₂(C₁) = C₁ + 1` (`integrality_lattice.tex`, line 213). -/
noncomputable def int6C2 (C1 : ℝ) : ℝ := C1 + 1

/-- Explicit near/far split ratio `D(C₁) = (C₂(C₁) + 1)² > 1` (`integrality_lattice.tex`, line 215),
satisfying `(1 / 2) κ √D ≥ C₂ + 1` since `κ ≥ 2`. -/
noncomputable def int6D (C1 : ℝ) : ℝ := (int6C2 C1 + 1) ^ 2

/-- Explicit near-direct exponent `C₃(C₁, D) = 2 C₂(C₁) + 4 π e √D`
(`integrality_lattice.tex`, line 215), independent of `K`. -/
noncomputable def int6C3 (C1 D : ℝ) : ℝ :=
  2 * int6C2 C1 + 4 * π * Real.exp 1 * Real.sqrt D

/-- Explicit inversion exponent `C₄(C₁, D) = C₃(C₁, D) + bandInverseC`
(`integrality_lattice.tex`, line 220), independent of `K`. -/
noncomputable def int6C4 (C1 D : ℝ) : ℝ :=
  int6C3 C1 D + bandInverseC

/-- Explicit moment-degree slope `K(C₁, D) = (C₄(C₁, D) + 1) / 2`
(`integrality_lattice.tex`, line 220), satisfying `2 K ≥ max(C₃, C₄) + 1`. -/
noncomputable def int6K (C1 D : ℝ) : ℝ := (int6C4 C1 D + 1) / 2

/-- Explicit polynomial-absorption constant in `M_poly ≤ exp(H / 2)` for the ratio bounds,
parameterized by the floor constant `c₅ > 0` and reserve-coefficient factor `c_δ > 0`
(`c_δ = 1` for regular INT-6, `c_δ = 1 / 2` for swap-invariant INT-6). -/
noncomputable def int6PolyConst (c5 cδ : ℝ) : ℝ :=
  (c5 * cδ)⁻¹ * 128 * π * Real.sqrt 2 * 2880 * (2 : ℝ) ^ 43 * (98 : ℝ) ^ 49

/-- Explicit threshold on `a` (`a ≥ int6AThreshold c5 cδ`) guaranteeing `1 ≤ a`, `2 ≤ B`
(when `(3 / 10) * a ≤ B`), and `int6PolyConst c5 cδ ≤ exp(H / 2)`. -/
noncomputable def int6AThreshold (c5 cδ : ℝ) : ℝ :=
  max 7 (4 * Real.log (int6PolyConst c5 cδ))

/-! ## Section 2: Elementary constant and scaling inequalities -/

/-- `κ = 4 π √2 / 7 ≥ 2` (in fact `κ ≈ 2.5388`). -/
theorem int6Kappa_ge_two : 2 ≤ int6Kappa := by
  unfold int6Kappa
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h7_le : (7 : ℝ) ≤ 6 * Real.sqrt 2 := by
    have hsq : (7 : ℝ) ^ 2 ≤ (6 * Real.sqrt 2) ^ 2 := by nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hprod : 6 * Real.sqrt 2 ≤ 2 * π * Real.sqrt 2 := by nlinarith
  linarith

lemma int6C1_nonneg : 0 ≤ int6C1 := by
  unfold int6C1; positivity

lemma bandInverseC_pos : 0 < bandInverseC := by
  unfold bandInverseC bandK0; positivity

lemma int6D_ge_one {C1 : ℝ} (hC1 : 0 ≤ C1) : 1 ≤ int6D C1 := by
  unfold int6D int6C2
  nlinarith

lemma int6D_spec {C1 : ℝ} (hC1 : 0 ≤ C1) :
    int6C2 C1 + 1 ≤ (1 / 2) * int6Kappa * Real.sqrt (int6D C1) := by
  unfold int6D
  have hnn : 0 ≤ int6C2 C1 + 1 := by unfold int6C2; linarith
  rw [Real.sqrt_sq hnn]
  have hκ : (1 : ℝ) ≤ (1 / 2) * int6Kappa := by linarith [int6Kappa_ge_two]
  nlinarith

lemma int6C3_le_int6C4 (C1 D : ℝ) : int6C3 C1 D ≤ int6C4 C1 D := by
  unfold int6C4; linarith [bandInverseC_pos]

lemma int6K_pos {C1 D : ℝ} (hC1 : 0 ≤ C1) : 0 < int6K C1 D := by
  unfold int6K int6C4 int6C3 int6C2
  have h1 : 0 < bandInverseC := bandInverseC_pos
  have h2 : 0 ≤ 4 * π * Real.exp 1 * Real.sqrt D := by positivity
  linarith

lemma int6PolyConst_pos {c5 cδ : ℝ} (hc5 : 0 < c5) (hcδ : 0 < cδ) :
    0 < int6PolyConst c5 cδ := by
  unfold int6PolyConst
  have hpi : 0 < π := Real.pi_pos
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  positivity

/-- `exp (-x) ≤ 1 / 2` for `x ≥ 1`. -/
lemma exp_neg_le_half_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.exp (-x) ≤ 1 / 2 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc Real.exp (-x)
      ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
    _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2e
    _ = 1 / 2 := by norm_num

/-- Budget lower bound for `int6Budget`: whenever `j + 2 ≤ B` (`0 < B`),
`1 / (8 * B ^ 2) ≤ int6Budget j`. -/
theorem int6Budget_ge {B : ℝ} (hB : 0 < B) {j : ℕ} (hjB : ((j + 2 : ℕ) : ℝ) ≤ B) :
    1 / (8 * B ^ 2) ≤ int6Budget j := by
  unfold int6Budget
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hj2 : (j : ℝ) + 2 ≤ B := by simpa [Nat.cast_add] using hjB
  have hj1 : (j : ℝ) + 1 ≤ B := by linarith
  have hden : 8 * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ 8 * B ^ 2 := by nlinarith
  exact one_div_le_one_div_of_le (by positivity) hden

/-- Basic scaling relations for `H = √(a B)` when `1 ≤ a`, `2 ≤ B`, and `(3 / 10) * a ≤ B`. -/
lemma scaling_H_bounds {a B : ℝ} (ha : 1 ≤ a) (hB : 2 ≤ B) (haB : (3 / 10 : ℝ) * a ≤ B) :
    let H := Real.sqrt (a * B)
    1 ≤ H ∧ a ≤ 2 * H ∧ H ≤ 2 * B ∧ Real.sqrt B ≤ H ∧ B ≤ H ^ 2 ∧ (1 / 2 : ℝ) * a ≤ H := by
  intro H
  have ha_nn : 0 ≤ a := by linarith
  have hB_nn : 0 ≤ B := by linarith
  have haB_nn : 0 ≤ a * B := mul_nonneg ha_nn hB_nn
  have hH_nn : 0 ≤ H := Real.sqrt_nonneg _
  have hH_sq : H ^ 2 = a * B := Real.sq_sqrt haB_nn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) ^ 2 ≤ H ^ 2 := by nlinarith
    exact le_of_sq_le_sq h1 hH_nn
  · have h2 : a ^ 2 ≤ (2 * H) ^ 2 := by nlinarith
    exact le_of_sq_le_sq h2 (by positivity)
  · have h3 : H ^ 2 ≤ (2 * B) ^ 2 := by nlinarith
    exact le_of_sq_le_sq h3 (by positivity)
  · exact Real.sqrt_le_sqrt (by nlinarith)
  · nlinarith
  · have h6 : ((1 / 2 : ℝ) * a) ^ 2 ≤ H ^ 2 := by nlinarith
    exact le_of_sq_le_sq h6 hH_nn

/-- Threshold verification: `a ≥ int6AThreshold c5 cδ` and `(3 / 10) * a ≤ B` imply
`1 ≤ a`, `2 ≤ B`, and `int6PolyConst c5 cδ ≤ exp(√(a B) / 2)`. -/
theorem int6PolyConst_le_exp_half_of_ge_threshold {a B c5 cδ : ℝ}
    (hc5 : 0 < c5) (hcδ : 0 < cδ) (ha_thr : int6AThreshold c5 cδ ≤ a)
    (haB : (3 / 10 : ℝ) * a ≤ B) :
    1 ≤ a ∧ 2 ≤ B ∧ int6PolyConst c5 cδ ≤ Real.exp (Real.sqrt (a * B) / 2) := by
  have ha7 : 7 ≤ a := le_trans (le_max_left _ _) ha_thr
  have ha_log : 4 * Real.log (int6PolyConst c5 cδ) ≤ a := le_trans (le_max_right _ _) ha_thr
  have ha1 : 1 ≤ a := by linarith
  have hB2 : 2 ≤ B := by linarith
  have hsc := scaling_H_bounds ha1 hB2 haB
  refine ⟨ha1, hB2, ?_⟩
  have hMpos : 0 < int6PolyConst c5 cδ := int6PolyConst_pos hc5 hcδ
  calc int6PolyConst c5 cδ
      = Real.exp (Real.log (int6PolyConst c5 cδ)) := (Real.exp_log hMpos).symm
    _ ≤ Real.exp (Real.sqrt (a * B) / 2) := Real.exp_le_exp.mpr (by linarith [hsc.2.2.2.2.2])

/-- **Counting bound to `exp(C₁ H)`** (`integrality_lattice.tex`, line 202):
for `1 ≤ a`, `2 ≤ B`, `(3 / 10) * a ≤ B`,
`(9 / 4) * (2 √B exp(6 π a + 4 π √(a B))) ≤ exp(int6C1 * √(a B))` with `int6C1 = 16 π + 3`. -/
theorem int6_counting_to_exp {a B N : ℝ} (ha : 1 ≤ a) (hB : 2 ≤ B) (haB : (3 / 10 : ℝ) * a ≤ B)
    (hN : N ≤ (9 / 4 : ℝ) * (2 * Real.sqrt B * Real.exp (6 * π * a + 4 * π * Real.sqrt (a * B)))) :
    N ≤ Real.exp (int6C1 * Real.sqrt (a * B)) := by
  set H : ℝ := Real.sqrt (a * B) with hH_def
  have hsc := scaling_H_bounds ha hB haB
  have hH_nn : 0 ≤ H := by linarith [hsc.1]
  -- `(9 / 2) * √B ≤ (9 / 2) * H ≤ 1 + 3 H + (9 / 2) H² ≤ exp(3 H)`.
  have h92 : (9 / 2 : ℝ) * Real.sqrt B ≤ Real.exp (3 * H) := by
    have htaylor := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * H) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at htaylor
    have hpoly : (9 / 2 : ℝ) * H ≤ 1 + 3 * H + (3 * H) ^ 2 / 2 := by nlinarith
    have hsqrtH : (9 / 2 : ℝ) * Real.sqrt B ≤ (9 / 2 : ℝ) * H := by linarith [hsc.2.2.2.1]
    exact hsqrtH.trans (hpoly.trans htaylor)
  have hexp_le : 3 * H + (6 * π * a + 4 * π * H) ≤ int6C1 * H := by
    unfold int6C1
    have hpi : 0 < π := Real.pi_pos
    have haH : a ≤ 2 * H := hsc.2.1
    nlinarith
  calc N
      ≤ (9 / 4 : ℝ) * (2 * Real.sqrt B * Real.exp (6 * π * a + 4 * π * H)) := hN
    _ = ((9 / 2 : ℝ) * Real.sqrt B) * Real.exp (6 * π * a + 4 * π * H) := by ring
    _ ≤ Real.exp (3 * H) * Real.exp (6 * π * a + 4 * π * H) :=
        mul_le_mul_of_nonneg_right h92 (Real.exp_pos _).le
    _ = Real.exp (3 * H + (6 * π * a + 4 * π * H)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (int6C1 * H) := Real.exp_le_exp.mpr hexp_le

/-! ## Section 3: Absorption of `E`-factors and `(a, B, k)` polynomial factors -/

/-- **Absorption of `E`-polynomial factors by half the reserve exponential**
(`integrality_lattice.tex`, line 211): for all `a ≥ 1` and `E ≥ 1`,
`√E * (1 + E)^{25/14} ≤ 2880 * exp((1 / 2) * int6Kappa * √(a E))`. -/
theorem sqrt_mul_one_add_rpow_le_exp_half_kappa {a E : ℝ} (ha : 1 ≤ a) (hE : 1 ≤ E) :
    Real.sqrt E * (1 + E) ^ (25 / 14 : ℝ) ≤
      2880 * Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E)) := by
  have hE_nn : 0 ≤ E := by linarith
  have h1E_ge1 : 1 ≤ 1 + E := by linarith
  have hpow : (1 + E) ^ (25 / 14 : ℝ) ≤ 4 * E ^ 2 := by
    calc (1 + E) ^ (25 / 14 : ℝ)
        ≤ (1 + E) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1E_ge1 (by norm_num)
      _ = (1 + E) ^ 2 := Real.rpow_two (1 + E)
      _ ≤ (2 * E) ^ 2 := by nlinarith
      _ = 4 * E ^ 2 := by ring
  have hsqrtE_le : Real.sqrt E ≤ E := by
    rw [Real.sqrt_le_iff]
    exact ⟨hE_nn, by nlinarith⟩
  have hE3 : Real.sqrt E * (1 + E) ^ (25 / 14 : ℝ) ≤ 4 * (Real.sqrt E) ^ 6 := by
    have hsq : (Real.sqrt E) ^ 6 = E ^ 3 := by
      have h6 : (6 : ℕ) = 2 * 3 := rfl
      rw [h6, pow_mul, Real.sq_sqrt hE_nn]
    rw [hsq]
    have hrpow_nn : 0 ≤ (1 + E) ^ (25 / 14 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc Real.sqrt E * (1 + E) ^ (25 / 14 : ℝ)
        ≤ E * (4 * E ^ 2) := mul_le_mul hsqrtE_le hpow hrpow_nn hE_nn
      _ = 4 * E ^ 3 := by ring
  set u : ℝ := (1 / 2) * int6Kappa * Real.sqrt (a * E) with hu_def
  have hsqrt_le_u : Real.sqrt E ≤ u := by
    have h1 : Real.sqrt E ≤ Real.sqrt (a * E) := Real.sqrt_le_sqrt (by nlinarith)
    have h2 : (1 : ℝ) ≤ (1 / 2) * int6Kappa := by linarith [int6Kappa_ge_two]
    nlinarith [Real.sqrt_nonneg (a * E)]
  have hu_nn : 0 ≤ u := (Real.sqrt_nonneg E).trans hsqrt_le_u
  have htaylor := Real.pow_div_factorial_le_exp u hu_nn 6
  have hfac6 : ((6 : ℕ) ! : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfac6] at htaylor
  have hu6 : (Real.sqrt E) ^ 6 ≤ 720 * Real.exp u := by
    calc (Real.sqrt E) ^ 6
        ≤ u ^ 6 := pow_le_pow_left₀ (Real.sqrt_nonneg E) hsqrt_le_u 6
      _ ≤ 720 * Real.exp u := by linarith
  calc Real.sqrt E * (1 + E) ^ (25 / 14 : ℝ)
      ≤ 4 * (Real.sqrt E) ^ 6 := hE3
    _ ≤ 4 * (720 * Real.exp u) := by linarith
    _ = 2880 * Real.exp u := by ring

/-- Corollary for `(1 + E)^{25/14}` without the `√E` factor (`a ≥ 1`, `E ≥ 1`). -/
lemma one_add_rpow_le_exp_half_kappa {a E : ℝ} (ha : 1 ≤ a) (hE : 1 ≤ E) :
    (1 + E) ^ (25 / 14 : ℝ) ≤
      2880 * Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E)) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt E := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hrpow_nn : 0 ≤ (1 + E) ^ (25 / 14 : ℝ) := Real.rpow_nonneg (by linarith) _
  calc (1 + E) ^ (25 / 14 : ℝ)
      = 1 * (1 + E) ^ (25 / 14 : ℝ) := (one_mul _).symm
    _ ≤ Real.sqrt E * (1 + E) ^ (25 / 14 : ℝ) := mul_le_mul_of_nonneg_right h1 hrpow_nn
    _ ≤ 2880 * Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E)) :=
        sqrt_mul_one_add_rpow_le_exp_half_kappa ha hE

/-- Elementary power-vs-exponential bound: `H ^ 49 ≤ 98 ^ 49 * exp(H / 2)` for `0 ≤ H`. -/
lemma pow_49_le_exp_half {H : ℝ} (hH : 0 ≤ H) :
    H ^ 49 ≤ (98 : ℝ) ^ 49 * Real.exp (H / 2) := by
  have h1 : H / 98 ≤ Real.exp (H / 98) := by linarith [Real.add_one_le_exp (H / 98)]
  have hpow : (H / 98) ^ 49 ≤ Real.exp (H / 2) := by
    calc (H / 98) ^ 49
        ≤ (Real.exp (H / 98)) ^ 49 := pow_le_pow_left₀ (by positivity) h1 49
      _ = Real.exp ((49 : ℕ) * (H / 98)) := (Real.exp_nat_mul (H / 98) 49).symm
      _ = Real.exp (H / 2) := by congr 1; push_cast; ring
  rw [div_pow] at hpow
  have h98pos : (0 : ℝ) < (98 : ℝ) ^ 49 := by positivity
  exact (div_le_iff₀ h98pos).mp hpow |>.trans_eq (mul_comm _ _)

/-- Unified absorption of the `(a, B, k)` polynomial prefactor into `exp(H)` for all three ratios:
`(c₅ c_δ)⁻¹ * (128 π √2 * 2880) * (B³ a⁴³) ≤ exp(H)` whenever `int6PolyConst c5 cδ ≤ exp(H / 2)`. -/
lemma poly_prefactor_B3_le_exp {a B c5 cδ : ℝ}
    (ha : 1 ≤ a) (hB : 2 ≤ B) (haB : (3 / 10 : ℝ) * a ≤ B)
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (hM : int6PolyConst c5 cδ ≤ Real.exp (Real.sqrt (a * B) / 2)) :
    (c5 * cδ)⁻¹ * (128 * π * Real.sqrt 2 * 2880) * (B ^ 3 * a ^ 43) ≤
      Real.exp (Real.sqrt (a * B)) := by
  set H : ℝ := Real.sqrt (a * B) with hH_def
  have hsc := scaling_H_bounds ha hB haB
  have hH_nn : 0 ≤ H := by linarith [hsc.1]
  have hB3 : B ^ 3 ≤ H ^ 6 := by
    have : B ^ 3 ≤ (H ^ 2) ^ 3 := pow_le_pow_left₀ (by linarith) hsc.2.2.2.2.1 3
    simpa [← pow_mul] using this
  have ha43 : a ^ 43 ≤ (2 : ℝ) ^ 43 * H ^ 43 := by
    calc a ^ 43 ≤ (2 * H) ^ 43 := pow_le_pow_left₀ (by linarith) hsc.2.1 43
      _ = (2 : ℝ) ^ 43 * H ^ 43 := mul_pow 2 H 43
  have hB3a43 : B ^ 3 * a ^ 43 ≤ (2 : ℝ) ^ 43 * H ^ 49 := by
    calc B ^ 3 * a ^ 43
        ≤ H ^ 6 * ((2 : ℝ) ^ 43 * H ^ 43) :=
          mul_le_mul hB3 ha43 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ 43 * H ^ 49 := by ring
  have hcoef_nn : 0 ≤ (c5 * cδ)⁻¹ * (128 * π * Real.sqrt 2 * 2880) := by
    have hpi : 0 < π := Real.pi_pos
    have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    positivity
  calc (c5 * cδ)⁻¹ * (128 * π * Real.sqrt 2 * 2880) * (B ^ 3 * a ^ 43)
      ≤ (c5 * cδ)⁻¹ * (128 * π * Real.sqrt 2 * 2880) * ((2 : ℝ) ^ 43 * H ^ 49) :=
        mul_le_mul_of_nonneg_left hB3a43 hcoef_nn
    _ ≤ (c5 * cδ)⁻¹ * (128 * π * Real.sqrt 2 * 2880) *
          ((2 : ℝ) ^ 43 * ((98 : ℝ) ^ 49 * Real.exp (H / 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_49_le_exp_half hH_nn) (by positivity)) hcoef_nn
    _ = int6PolyConst c5 cδ * Real.exp (H / 2) := by unfold int6PolyConst; ring
    _ ≤ Real.exp (H / 2) * Real.exp (H / 2) :=
        mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le
    _ = Real.exp H := by rw [← Real.exp_add]; congr 1; ring

/-- Common reserve-budget lower bound from `b_k`, `δ`, and the `int:amgm-floor` hypothesis:
`b_k * δ * ρ ≥ (c₅ c_δ) / (8 B² a⁴³ (1 + E)^{25/14}) * exp(κ √(a E))` and positivity. -/
lemma reserve_budget_lower_bound {a B E c5 cδ b_k δ ρ : ℝ}
    (ha : 1 ≤ a) (hB : 2 ≤ B) (hBE : B < E)
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (hbk : 1 / (8 * B ^ 2) ≤ b_k)
    (hδ : cδ * a ^ (-42 : ℝ) ≤ δ)
    (hfloor : c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
      Real.exp (int6Kappa * Real.sqrt (a * E)) ≤ ρ) :
    0 < b_k * δ * ρ ∧
      (b_k * δ * ρ)⁻¹ ≤
        (c5 * cδ)⁻¹ * 8 * B ^ 2 * a ^ 43 * (1 + E) ^ (25 / 14 : ℝ) *
          Real.exp (-(int6Kappa * Real.sqrt (a * E))) := by
  have ha_pos : 0 < a := by linarith
  have hB_pos : 0 < B := by linarith
  have h1E_pos : 0 < 1 + E := by linarith
  have ha42_eq : a ^ (-42 : ℝ) = (a ^ 42)⁻¹ := by
    rw [Real.rpow_neg ha_pos.le]
    norm_cast
  have hlow_pos :
      0 < (1 / (8 * B ^ 2)) * (cδ * a ^ (-42 : ℝ)) *
        (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) * Real.exp (int6Kappa * Real.sqrt (a * E))) := by
    have hr1 : 0 < a ^ (-42 : ℝ) := Real.rpow_pos_of_pos ha_pos _
    have hr2 : 0 < (1 + E) ^ (-(25 / 14 : ℝ)) := Real.rpow_pos_of_pos h1E_pos _
    positivity
  have hprod :
      (1 / (8 * B ^ 2)) * (cδ * a ^ (-42 : ℝ)) *
        (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) * Real.exp (int6Kappa * Real.sqrt (a * E))) ≤
      b_k * δ * ρ := by
    have h1 : (1 / (8 * B ^ 2)) * (cδ * a ^ (-42 : ℝ)) ≤ b_k * δ :=
      mul_le_mul hbk hδ (by have := Real.rpow_pos_of_pos ha_pos (-42 : ℝ); positivity)
        (by linarith [show (0 : ℝ) < 1 / (8 * B ^ 2) by positivity])
    exact mul_le_mul h1 hfloor
      (by have := Real.rpow_pos_of_pos h1E_pos (-(25 / 14 : ℝ)); positivity)
      (by have := Real.rpow_pos_of_pos ha_pos (-42 : ℝ); linarith [mul_pos (show (0 : ℝ) < 1 / (8 * B ^ 2) by positivity) (mul_pos hcδ this)])
  refine ⟨lt_of_lt_of_le hlow_pos hprod, ?_⟩
  have hinv := inv_anti₀ hlow_pos hprod
  refine hinv.trans_eq ?_
  rw [ha42_eq, Real.rpow_neg h1E_pos.le, Real.exp_neg]
  have hpow43 : a ^ 43 = a ^ 42 * a := by ring
  rw [hpow43]
  field_simp [hc5.ne', hcδ.ne', ha_pos.ne', hB_pos.ne',
    (Real.rpow_pos_of_pos h1E_pos (25 / 14 : ℝ)).ne', (Real.exp_pos _).ne']

/-! ## Section 4: Pure real-analysis ratio bounds (Item 3) -/

/-- **Far direct ratio bound (Item 3a)** (Theorem INT-6, `int:int-spin`, line 213):
dividing the `int:K-bound` direct sum `16 π √(2 B E) N` by the reserve budget `b_k δ ρ` gives
at most `exp(C₂ H - (1 / 2) κ √(a E))`, with explicit `C₂ = C₁ + 1`. -/
theorem int6_far_direct_ratio_le {a B E C1 N c5 cδ b_k δ ρ : ℝ}
    (ha : 1 ≤ a) (hB : 2 ≤ B) (haB : (3 / 10 : ℝ) * a ≤ B) (hBE : B < E)
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (hM : int6PolyConst c5 cδ ≤ Real.exp (Real.sqrt (a * B) / 2))
    (hbk : 1 / (8 * B ^ 2) ≤ b_k) (hδ : cδ * a ^ (-42 : ℝ) ≤ δ)
    (hfloor : c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
      Real.exp (int6Kappa * Real.sqrt (a * E)) ≤ ρ)
    (hN_nn : 0 ≤ N) (hN : N ≤ Real.exp (C1 * Real.sqrt (a * B))) :
    (16 * π * Real.sqrt (2 * B * E) * N) / (b_k * δ * ρ) ≤
      Real.exp (int6C2 C1 * Real.sqrt (a * B) - (1 / 2) * int6Kappa * Real.sqrt (a * E)) := by
  set H : ℝ := Real.sqrt (a * B) with hH_def
  have hres := reserve_budget_lower_bound ha hB hBE hc5 hcδ hbk hδ hfloor
  have hE1 : 1 ≤ E := by linarith
  have hB_nn : 0 ≤ B := by linarith
  have hE_nn : 0 ≤ E := by linarith
  have hsqrt_split : Real.sqrt (2 * B * E) = Real.sqrt 2 * Real.sqrt B * Real.sqrt E := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * B), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hE_abs := sqrt_mul_one_add_rpow_le_exp_half_kappa ha hE1
  have hpoly := poly_prefactor_B3_le_exp ha hB haB hc5 hcδ hM
  have hBsqrt_le : B ^ 2 * Real.sqrt B ≤ B ^ 3 := by
    have hs : Real.sqrt B ≤ B := (Real.sqrt_le_iff).mpr ⟨hB_nn, by nlinarith⟩
    nlinarith
  have hpref_le :
      (c5 * cδ)⁻¹ * (128 * π * Real.sqrt 2 * 2880) * (B ^ 2 * Real.sqrt B * a ^ 43) ≤
        Real.exp H := by
    have h1 : B ^ 2 * Real.sqrt B * a ^ 43 ≤ B ^ 3 * a ^ 43 :=
      mul_le_mul_of_nonneg_right hBsqrt_le (by positivity)
    have hpi : 0 < π := Real.pi_pos
    have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hpoly
  have hnum_nn : 0 ≤ 16 * π * Real.sqrt (2 * B * E) * N := by positivity
  rw [div_eq_mul_inv]
  calc (16 * π * Real.sqrt (2 * B * E) * N) * (b_k * δ * ρ)⁻¹
      ≤ (16 * π * Real.sqrt (2 * B * E) * N) *
          ((c5 * cδ)⁻¹ * 8 * B ^ 2 * a ^ 43 * (1 + E) ^ (25 / 14 : ℝ) *
            Real.exp (-(int6Kappa * Real.sqrt (a * E)))) :=
        mul_le_mul_of_nonneg_left hres.2 hnum_nn
    _ = ((c5 * cδ)⁻¹ * (128 * π * Real.sqrt 2) * (B ^ 2 * Real.sqrt B * a ^ 43)) *
          (Real.sqrt E * (1 + E) ^ (25 / 14 : ℝ)) *
          (N * Real.exp (-(int6Kappa * Real.sqrt (a * E)))) := by
        rw [hsqrt_split]; ring
    _ ≤ ((c5 * cδ)⁻¹ * (128 * π * Real.sqrt 2) * (B ^ 2 * Real.sqrt B * a ^ 43)) *
          (2880 * Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E))) *
          (Real.exp (C1 * H) * Real.exp (-(int6Kappa * Real.sqrt (a * E)))) := by
        have hc1 : 0 ≤ (c5 * cδ)⁻¹ * (128 * π * Real.sqrt 2) * (B ^ 2 * Real.sqrt B * a ^ 43) := by
          have hpi : 0 < π := Real.pi_pos; positivity
        have hpart1 :
            ((c5 * cδ)⁻¹ * (128 * π * Real.sqrt 2) * (B ^ 2 * Real.sqrt B * a ^ 43)) *
              (Real.sqrt E * (1 + E) ^ (25 / 14 : ℝ)) ≤
            ((c5 * cδ)⁻¹ * (128 * π * Real.sqrt 2) * (B ^ 2 * Real.sqrt B * a ^ 43)) *
              (2880 * Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E))) :=
          mul_le_mul_of_nonneg_left hE_abs hc1
        have hpart2 :
            N * Real.exp (-(int6Kappa * Real.sqrt (a * E))) ≤
              Real.exp (C1 * H) * Real.exp (-(int6Kappa * Real.sqrt (a * E))) :=
          mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
        exact mul_le_mul hpart1 hpart2 (mul_nonneg hN_nn (Real.exp_pos _).le) (by positivity)
    _ = ((c5 * cδ)⁻¹ * (128 * π * Real.sqrt 2 * 2880) * (B ^ 2 * Real.sqrt B * a ^ 43)) *
          (Real.exp (C1 * H) * Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E)) *
            Real.exp (-(int6Kappa * Real.sqrt (a * E)))) := by ring
    _ ≤ Real.exp H *
          (Real.exp (C1 * H) * Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E)) *
            Real.exp (-(int6Kappa * Real.sqrt (a * E)))) :=
        mul_le_mul_of_nonneg_right hpref_le (by positivity)
    _ = Real.exp (int6C2 C1 * H - (1 / 2) * int6Kappa * Real.sqrt (a * E)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; unfold int6C2; ring

/-- **Far direct ratio `≤ exp(-H) ≤ 1 / 2`** on `E ≥ D * B` when `C₂ + 1 ≤ (1 / 2) κ √D`
(`integrality_lattice.tex`, lines 215, 220). -/
theorem int6_far_direct_ratio_le_half {a B D E C1 N c5 cδ b_k δ ρ : ℝ}
    (ha : 1 ≤ a) (hB : 2 ≤ B) (haB : (3 / 10 : ℝ) * a ≤ B)
    (hD : 1 ≤ D) (hDBE : D * B ≤ E)
    (hD_spec : int6C2 C1 + 1 ≤ (1 / 2) * int6Kappa * Real.sqrt D)
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (hM : int6PolyConst c5 cδ ≤ Real.exp (Real.sqrt (a * B) / 2))
    (hbk : 1 / (8 * B ^ 2) ≤ b_k) (hδ : cδ * a ^ (-42 : ℝ) ≤ δ)
    (hfloor : c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
      Real.exp (int6Kappa * Real.sqrt (a * E)) ≤ ρ)
    (hN_nn : 0 ≤ N) (hN : N ≤ Real.exp (C1 * Real.sqrt (a * B)))
    (hBE : B < E) :
    (16 * π * Real.sqrt (2 * B * E) * N) / (b_k * δ * ρ) ≤
      Real.exp (-Real.sqrt (a * B)) ∧
      Real.exp (-Real.sqrt (a * B)) ≤ 1 / 2 := by
  have hfar := int6_far_direct_ratio_le ha hB haB hBE hc5 hcδ hM hbk hδ hfloor hN_nn hN
  set H : ℝ := Real.sqrt (a * B) with hH_def
  have hsc := scaling_H_bounds ha hB haB
  have hH1 : 1 ≤ H := hsc.1
  have hsqrt_ge : Real.sqrt D * H ≤ Real.sqrt (a * E) := by
    have hD_nn : 0 ≤ D := by linarith
    have haB_nn : 0 ≤ a * B := by positivity
    rw [← Real.sqrt_mul hD_nn]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hκ_pos : 0 ≤ (1 / 2 : ℝ) * int6Kappa := by linarith [int6Kappa_ge_two]
  have hexp_le : int6C2 C1 * H - (1 / 2) * int6Kappa * Real.sqrt (a * E) ≤ -H := by
    have h1 : (1 / 2) * int6Kappa * (Real.sqrt D * H) ≤
        (1 / 2) * int6Kappa * Real.sqrt (a * E) :=
      mul_le_mul_of_nonneg_left hsqrt_ge hκ_pos
    nlinarith
  exact ⟨hfar.trans (Real.exp_le_exp.mpr hexp_le), exp_neg_le_half_of_one_le hH1⟩

/-- **Near direct ratio bound (Item 3b)** (Theorem INT-6, `int:int-spin`, line 215):
dividing the `int:K-bound2` near direct sum `4 exp(4 π e √D B - 2 m) N` by `b_k δ ρ` gives
at most `exp(C₃ B - 2 m)`, with explicit `C₃ = 2 C₂ + 4 π e √D` independent of `K`. -/
theorem int6_near_direct_ratio_le {a B D E C1 N c5 cδ b_k δ ρ : ℝ} {m : ℕ}
    (ha : 1 ≤ a) (hB : 2 ≤ B) (haB : (3 / 10 : ℝ) * a ≤ B) (hBE : B < E)
    (hC1 : 0 ≤ C1)
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (hM : int6PolyConst c5 cδ ≤ Real.exp (Real.sqrt (a * B) / 2))
    (hbk : 1 / (8 * B ^ 2) ≤ b_k) (hδ : cδ * a ^ (-42 : ℝ) ≤ δ)
    (hfloor : c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
      Real.exp (int6Kappa * Real.sqrt (a * E)) ≤ ρ)
    (hN_nn : 0 ≤ N) (hN : N ≤ Real.exp (C1 * Real.sqrt (a * B))) :
    (4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) * N) / (b_k * δ * ρ) ≤
      Real.exp (int6C3 C1 D * B - 2 * (m : ℝ)) := by
  set H : ℝ := Real.sqrt (a * B) with hH_def
  have hsc := scaling_H_bounds ha hB haB
  have hres := reserve_budget_lower_bound ha hB hBE hc5 hcδ hbk hδ hfloor
  have hE1 : 1 ≤ E := by linarith
  have hE_abs := one_add_rpow_le_exp_half_kappa ha hE1
  have hpoly := poly_prefactor_B3_le_exp ha hB haB hc5 hcδ hM
  have h32_le : (32 : ℝ) ≤ 128 * π * Real.sqrt 2 := by
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith
  have hpref_le : (c5 * cδ)⁻¹ * (32 * 2880) * (B ^ 2 * a ^ 43) ≤ Real.exp H := by
    have h1 : (32 * 2880 : ℝ) * (B ^ 2 * a ^ 43) ≤
        (128 * π * Real.sqrt 2 * 2880) * (B ^ 3 * a ^ 43) := by
      have hB23 : B ^ 2 ≤ B ^ 3 := by nlinarith
      have h1a : (32 * 2880 : ℝ) ≤ 128 * π * Real.sqrt 2 * 2880 := by linarith
      exact mul_le_mul h1a (mul_le_mul_of_nonneg_right hB23 (by positivity))
        (by positivity) (by positivity)
    calc (c5 * cδ)⁻¹ * (32 * 2880) * (B ^ 2 * a ^ 43)
        = (c5 * cδ)⁻¹ * ((32 * 2880) * (B ^ 2 * a ^ 43)) := by ring
      _ ≤ (c5 * cδ)⁻¹ * ((128 * π * Real.sqrt 2 * 2880) * (B ^ 3 * a ^ 43)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (c5 * cδ)⁻¹ * (128 * π * Real.sqrt 2 * 2880) * (B ^ 3 * a ^ 43) := by ring
      _ ≤ Real.exp H := hpoly
  have hneg_exp :
      Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E)) *
        Real.exp (-(int6Kappa * Real.sqrt (a * E))) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by
      have hκ : 0 ≤ int6Kappa := by linarith [int6Kappa_ge_two]
      have hs : 0 ≤ Real.sqrt (a * E) := Real.sqrt_nonneg _
      nlinarith)
  have hnum_nn :
      0 ≤ 4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) * N := by positivity
  rw [div_eq_mul_inv]
  calc (4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) * N) *
          (b_k * δ * ρ)⁻¹
      ≤ (4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) * N) *
          ((c5 * cδ)⁻¹ * 8 * B ^ 2 * a ^ 43 * (1 + E) ^ (25 / 14 : ℝ) *
            Real.exp (-(int6Kappa * Real.sqrt (a * E)))) :=
        mul_le_mul_of_nonneg_left hres.2 hnum_nn
    _ = ((c5 * cδ)⁻¹ * 32 * (B ^ 2 * a ^ 43)) * (1 + E) ^ (25 / 14 : ℝ) *
          (N * Real.exp (-(int6Kappa * Real.sqrt (a * E))) *
            Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ))) := by ring
    _ ≤ ((c5 * cδ)⁻¹ * 32 * (B ^ 2 * a ^ 43)) *
          (2880 * Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E))) *
          (Real.exp (C1 * H) * Real.exp (-(int6Kappa * Real.sqrt (a * E))) *
            Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ))) := by
        have hpart1 :
            ((c5 * cδ)⁻¹ * 32 * (B ^ 2 * a ^ 43)) * (1 + E) ^ (25 / 14 : ℝ) ≤
            ((c5 * cδ)⁻¹ * 32 * (B ^ 2 * a ^ 43)) *
              (2880 * Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E))) :=
          mul_le_mul_of_nonneg_left hE_abs (by positivity)
        have hpart2 :
            N * Real.exp (-(int6Kappa * Real.sqrt (a * E))) *
              Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) ≤
            Real.exp (C1 * H) * Real.exp (-(int6Kappa * Real.sqrt (a * E))) *
              Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le) (Real.exp_pos _).le
        exact mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
    _ = ((c5 * cδ)⁻¹ * (32 * 2880) * (B ^ 2 * a ^ 43)) *
          (Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E)) *
            Real.exp (-(int6Kappa * Real.sqrt (a * E)))) *
          (Real.exp (C1 * H) *
            Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ))) := by ring
    _ ≤ (Real.exp H * 1) *
          (Real.exp (C1 * H) *
            Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ))) := by
        have h1 : ((c5 * cδ)⁻¹ * (32 * 2880) * (B ^ 2 * a ^ 43)) *
            (Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E)) *
              Real.exp (-(int6Kappa * Real.sqrt (a * E)))) ≤ Real.exp H * 1 :=
          mul_le_mul hpref_le hneg_exp (by positivity) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.exp (int6C2 C1 * H + 4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) := by
        rw [mul_one, ← Real.exp_add, ← Real.exp_add]
        congr 1; unfold int6C2; ring
    _ ≤ Real.exp (int6C3 C1 D * B - 2 * (m : ℝ)) := by
        apply Real.exp_le_exp.mpr
        unfold int6C3
        have hC2_nn : 0 ≤ int6C2 C1 := by unfold int6C2; linarith
        have hHB : H ≤ 2 * B := hsc.2.2.1
        nlinarith

/-- **Near direct ratio `≤ exp(-B) ≤ 1 / 2`** when `(C₃ + 1) * B ≤ 2 * m`
(`integrality_lattice.tex`, line 220). -/
theorem int6_near_direct_ratio_le_half {a B D E C1 N c5 cδ b_k δ ρ : ℝ} {m : ℕ}
    (ha : 1 ≤ a) (hB : 2 ≤ B) (haB : (3 / 10 : ℝ) * a ≤ B) (hBE : B < E)
    (hC1 : 0 ≤ C1) (hm_ge : (int6C3 C1 D + 1) * B ≤ 2 * (m : ℝ))
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (hM : int6PolyConst c5 cδ ≤ Real.exp (Real.sqrt (a * B) / 2))
    (hbk : 1 / (8 * B ^ 2) ≤ b_k) (hδ : cδ * a ^ (-42 : ℝ) ≤ δ)
    (hfloor : c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
      Real.exp (int6Kappa * Real.sqrt (a * E)) ≤ ρ)
    (hN_nn : 0 ≤ N) (hN : N ≤ Real.exp (C1 * Real.sqrt (a * B))) :
    (4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) * N) / (b_k * δ * ρ) ≤
      Real.exp (-B) ∧ Real.exp (-B) ≤ 1 / 2 := by
  have hnear := int6_near_direct_ratio_le (D := D) (m := m) ha hB haB hBE hC1 hc5 hcδ hM hbk hδ hfloor hN_nn hN
  exact ⟨hnear.trans (Real.exp_le_exp.mpr (by linarith)),
    exp_neg_le_half_of_one_le (by linarith)⟩

/-- **Inversion ratio bound (Item 3c)** (Theorem INT-6, `int:int-spin`, line 220):
for every `E > B`, dividing the `int:band-inverse` exterior inversion bound by `b_k δ ρ` gives
at most `exp(C₄ B - 2 m)`, with explicit `C₄ = C₃ + bandInverseC` independent of `K`. -/
theorem int6_inversion_ratio_le {a B D E C1 N c5 cδ b_k δ ρ : ℝ} {m : ℕ}
    (ha : 1 ≤ a) (hB : 2 ≤ B) (haB : (3 / 10 : ℝ) * a ≤ B) (hBE : B < E)
    (hC1 : 0 ≤ C1)
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (hM : int6PolyConst c5 cδ ≤ Real.exp (Real.sqrt (a * B) / 2))
    (hbk : 1 / (8 * B ^ 2) ≤ b_k) (hδ : cδ * a ^ (-42 : ℝ) ≤ δ)
    (hfloor : c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
      Real.exp (int6Kappa * Real.sqrt (a * E)) ≤ ρ)
    (hN_nn : 0 ≤ N) (hN : N ≤ Real.exp (C1 * Real.sqrt (a * B))) :
    (Real.exp (bandInverseC * B) * Real.sqrt E *
        (4 * (2 * B + 1) * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) * N)) /
      (b_k * δ * ρ) ≤
      Real.exp (int6C4 C1 D * B - 2 * (m : ℝ)) := by
  set H : ℝ := Real.sqrt (a * B) with hH_def
  have hsc := scaling_H_bounds ha hB haB
  have hres := reserve_budget_lower_bound ha hB hBE hc5 hcδ hbk hδ hfloor
  have hE1 : 1 ≤ E := by linarith
  have hE_abs := sqrt_mul_one_add_rpow_le_exp_half_kappa ha hE1
  have hpoly := poly_prefactor_B3_le_exp ha hB haB hc5 hcδ hM
  have h96_le : (96 : ℝ) ≤ 128 * π * Real.sqrt 2 := by
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    nlinarith
  have hpref_le :
      (c5 * cδ)⁻¹ * (32 * 2880) * ((2 * B + 1) * B ^ 2 * a ^ 43) ≤ Real.exp H := by
    have h2B1 : (2 * B + 1) * B ^ 2 ≤ 3 * B ^ 3 := by nlinarith
    have h1 : (32 * 2880 : ℝ) * ((2 * B + 1) * B ^ 2 * a ^ 43) ≤
        (128 * π * Real.sqrt 2 * 2880) * (B ^ 3 * a ^ 43) := by
      calc (32 * 2880 : ℝ) * ((2 * B + 1) * B ^ 2 * a ^ 43)
          ≤ (32 * 2880 : ℝ) * (3 * B ^ 3 * a ^ 43) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2B1 (by positivity)) (by positivity)
        _ = (96 * 2880 : ℝ) * (B ^ 3 * a ^ 43) := by ring
        _ ≤ (128 * π * Real.sqrt 2 * 2880) * (B ^ 3 * a ^ 43) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (c5 * cδ)⁻¹ * (32 * 2880) * ((2 * B + 1) * B ^ 2 * a ^ 43)
        = (c5 * cδ)⁻¹ * ((32 * 2880) * ((2 * B + 1) * B ^ 2 * a ^ 43)) := by ring
      _ ≤ (c5 * cδ)⁻¹ * ((128 * π * Real.sqrt 2 * 2880) * (B ^ 3 * a ^ 43)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (c5 * cδ)⁻¹ * (128 * π * Real.sqrt 2 * 2880) * (B ^ 3 * a ^ 43) := by ring
      _ ≤ Real.exp H := hpoly
  have hneg_exp :
      Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E)) *
        Real.exp (-(int6Kappa * Real.sqrt (a * E))) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by
      have hκ : 0 ≤ int6Kappa := by linarith [int6Kappa_ge_two]
      have hs : 0 ≤ Real.sqrt (a * E) := Real.sqrt_nonneg _
      nlinarith)
  have hnum_nn :
      0 ≤ Real.exp (bandInverseC * B) * Real.sqrt E *
        (4 * (2 * B + 1) * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) * N) := by
    positivity
  rw [div_eq_mul_inv]
  calc (Real.exp (bandInverseC * B) * Real.sqrt E *
          (4 * (2 * B + 1) * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) * N)) *
          (b_k * δ * ρ)⁻¹
      ≤ (Real.exp (bandInverseC * B) * Real.sqrt E *
          (4 * (2 * B + 1) * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) * N)) *
          ((c5 * cδ)⁻¹ * 8 * B ^ 2 * a ^ 43 * (1 + E) ^ (25 / 14 : ℝ) *
            Real.exp (-(int6Kappa * Real.sqrt (a * E)))) :=
        mul_le_mul_of_nonneg_left hres.2 hnum_nn
    _ = ((c5 * cδ)⁻¹ * 32 * ((2 * B + 1) * B ^ 2 * a ^ 43)) *
          (Real.sqrt E * (1 + E) ^ (25 / 14 : ℝ)) *
          (N * Real.exp (-(int6Kappa * Real.sqrt (a * E))) *
            (Real.exp (bandInverseC * B) *
              Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)))) := by ring
    _ ≤ ((c5 * cδ)⁻¹ * 32 * ((2 * B + 1) * B ^ 2 * a ^ 43)) *
          (2880 * Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E))) *
          (Real.exp (C1 * H) * Real.exp (-(int6Kappa * Real.sqrt (a * E))) *
            (Real.exp (bandInverseC * B) *
              Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)))) := by
        have hpart1 :
            ((c5 * cδ)⁻¹ * 32 * ((2 * B + 1) * B ^ 2 * a ^ 43)) *
              (Real.sqrt E * (1 + E) ^ (25 / 14 : ℝ)) ≤
            ((c5 * cδ)⁻¹ * 32 * ((2 * B + 1) * B ^ 2 * a ^ 43)) *
              (2880 * Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E))) :=
          mul_le_mul_of_nonneg_left hE_abs (by positivity)
        have hpart2 :
            N * Real.exp (-(int6Kappa * Real.sqrt (a * E))) *
              (Real.exp (bandInverseC * B) *
                Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ))) ≤
            Real.exp (C1 * H) * Real.exp (-(int6Kappa * Real.sqrt (a * E))) *
              (Real.exp (bandInverseC * B) *
                Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le) (by positivity)
        exact mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
    _ = ((c5 * cδ)⁻¹ * (32 * 2880) * ((2 * B + 1) * B ^ 2 * a ^ 43)) *
          (Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E)) *
            Real.exp (-(int6Kappa * Real.sqrt (a * E)))) *
          (Real.exp (C1 * H) * Real.exp (bandInverseC * B) *
            Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ))) := by ring
    _ ≤ (Real.exp H * 1) *
          (Real.exp (C1 * H) * Real.exp (bandInverseC * B) *
            Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ))) := by
        have h1 : ((c5 * cδ)⁻¹ * (32 * 2880) * ((2 * B + 1) * B ^ 2 * a ^ 43)) *
            (Real.exp ((1 / 2) * int6Kappa * Real.sqrt (a * E)) *
              Real.exp (-(int6Kappa * Real.sqrt (a * E)))) ≤ Real.exp H * 1 :=
          mul_le_mul hpref_le hneg_exp (by positivity) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.exp (int6C2 C1 * H + (bandInverseC + 4 * π * Real.exp 1 * Real.sqrt D) * B -
          2 * (m : ℝ)) := by
        rw [mul_one, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; unfold int6C2; ring
    _ ≤ Real.exp (int6C4 C1 D * B - 2 * (m : ℝ)) := by
        apply Real.exp_le_exp.mpr
        unfold int6C4 int6C3
        have hC2_nn : 0 ≤ int6C2 C1 := by unfold int6C2; linarith
        have hHB : H ≤ 2 * B := hsc.2.2.1
        nlinarith

/-- **Inversion ratio `≤ exp(-B) ≤ 1 / 2`** for every `E > B` when `(C₄ + 1) * B ≤ 2 * m`
(`integrality_lattice.tex`, line 220). -/
theorem int6_inversion_ratio_le_half {a B D E C1 N c5 cδ b_k δ ρ : ℝ} {m : ℕ}
    (ha : 1 ≤ a) (hB : 2 ≤ B) (haB : (3 / 10 : ℝ) * a ≤ B) (hBE : B < E)
    (hC1 : 0 ≤ C1) (hm_ge : (int6C4 C1 D + 1) * B ≤ 2 * (m : ℝ))
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (hM : int6PolyConst c5 cδ ≤ Real.exp (Real.sqrt (a * B) / 2))
    (hbk : 1 / (8 * B ^ 2) ≤ b_k) (hδ : cδ * a ^ (-42 : ℝ) ≤ δ)
    (hfloor : c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
      Real.exp (int6Kappa * Real.sqrt (a * E)) ≤ ρ)
    (hN_nn : 0 ≤ N) (hN : N ≤ Real.exp (C1 * Real.sqrt (a * B))) :
    (Real.exp (bandInverseC * B) * Real.sqrt E *
        (4 * (2 * B + 1) * Real.exp (4 * π * Real.exp 1 * Real.sqrt D * B - 2 * (m : ℝ)) * N)) /
      (b_k * δ * ρ) ≤
      Real.exp (-B) ∧ Real.exp (-B) ≤ 1 / 2 := by
  have hinv := int6_inversion_ratio_le (D := D) (m := m) ha hB haB hBE hC1 hc5 hcδ hM hbk hδ hfloor hN_nn hN
  exact ⟨hinv.trans (Real.exp_le_exp.mpr (by linarith)),
    exp_neg_le_half_of_one_le (by linarith)⟩

/-! ## Section 5: Combined domination and connection to `ExteriorBounds` -/

/-- **Combined pure real-analysis exterior domination** (`integrality_lattice.tex`, line 220):
for any `E > B`, with explicit `D = int6D C1`, `K = int6K C1 D`, `m ≥ K B`, and
`a ≥ int6AThreshold c5 cδ`, the split near/far direct term plus the inversion term is at most
`b_k * δ * ρ`. -/
theorem int6_exterior_budget_domination_of_split {a B E C1 N c5 cδ b_k δ ρ : ℝ} {m : ℕ}
    (hC1 : 0 ≤ C1) (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (ha_thr : int6AThreshold c5 cδ ≤ a) (haB : (3 / 10 : ℝ) * a ≤ B) (hBE : B < E)
    (hm_ge : int6K C1 (int6D C1) * B ≤ (m : ℝ))
    (hbk : 1 / (8 * B ^ 2) ≤ b_k) (hδ : cδ * a ^ (-42 : ℝ) ≤ δ)
    (hfloor : c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
      Real.exp (int6Kappa * Real.sqrt (a * E)) ≤ ρ)
    (hN_nn : 0 ≤ N) (hN : N ≤ Real.exp (C1 * Real.sqrt (a * B))) :
    (if E ≤ int6D C1 * B then
        4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt (int6D C1) * B - 2 * (m : ℝ)) * N
      else
        16 * π * Real.sqrt (2 * B * E) * N) +
      Real.exp (bandInverseC * B) * Real.sqrt E *
        (4 * (2 * B + 1) *
          Real.exp (4 * π * Real.exp 1 * Real.sqrt (int6D C1) * B - 2 * (m : ℝ)) * N) ≤
      b_k * δ * ρ := by
  have ⟨ha1, hB2, hM⟩ := int6PolyConst_le_exp_half_of_ge_threshold hc5 hcδ ha_thr haB
  have hres := reserve_budget_lower_bound ha1 hB2 hBE hc5 hcδ hbk hδ hfloor
  have hpos : 0 < b_k * δ * ρ := hres.1
  have hm4 : (int6C4 C1 (int6D C1) + 1) * B ≤ 2 * (m : ℝ) := by
    unfold int6K at hm_ge; linarith
  have hm3 : (int6C3 C1 (int6D C1) + 1) * B ≤ 2 * (m : ℝ) := by
    have h34 := int6C3_le_int6C4 C1 (int6D C1)
    nlinarith
  have hinv_half :
      (Real.exp (bandInverseC * B) * Real.sqrt E *
          (4 * (2 * B + 1) *
            Real.exp (4 * π * Real.exp 1 * Real.sqrt (int6D C1) * B - 2 * (m : ℝ)) * N)) /
        (b_k * δ * ρ) ≤ 1 / 2 := by
    have h := int6_inversion_ratio_le_half ha1 hB2 haB hBE hC1 hm4 hc5 hcδ hM hbk hδ hfloor hN_nn hN
    exact h.1.trans h.2
  have hdir_half :
      (if E ≤ int6D C1 * B then
          4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt (int6D C1) * B - 2 * (m : ℝ)) * N
        else
          16 * π * Real.sqrt (2 * B * E) * N) / (b_k * δ * ρ) ≤ 1 / 2 := by
    split_ifs with hnear
    · have h := int6_near_direct_ratio_le_half ha1 hB2 haB hBE hC1 hm3 hc5 hcδ hM hbk hδ hfloor hN_nn hN
      exact h.1.trans h.2
    · have hfar_ge : int6D C1 * B ≤ E := le_of_not_ge hnear
      have h := int6_far_direct_ratio_le_half ha1 hB2 haB (int6D_ge_one hC1) hfar_ge
        (int6D_spec hC1) hc5 hcδ hM hbk hδ hfloor hN_nn hN hBE
      exact h.1.trans h.2
  have hsum_le :
      ((if E ≤ int6D C1 * B then
          4 * Real.exp (4 * π * Real.exp 1 * Real.sqrt (int6D C1) * B - 2 * (m : ℝ)) * N
        else
          16 * π * Real.sqrt (2 * B * E) * N) +
        Real.exp (bandInverseC * B) * Real.sqrt E *
          (4 * (2 * B + 1) *
            Real.exp (4 * π * Real.exp 1 * Real.sqrt (int6D C1) * B - 2 * (m : ℝ)) * N)) /
        (b_k * δ * ρ) ≤ 1 := by
    rw [add_div]
    linarith
  exact (div_le_one hpos).mp hsum_le

/-- **End-to-end summed exterior composite-repair domination** (Theorem INT-6, `int:int-spin`,
lines 206--220): for any finite family of row seeds `(rows, σ, μ)` supported a.e. in `[|J₀|, B]`
with `m ≥ K B` (`K = int6K C1 (int6D C1)`) matching moments and `rowFamilyTV rows σ μ ≤ exp(C1 H)`,
at every `E > B`, `|J| < E` where `ρ` satisfies the `int:amgm-floor` reserve floor:
`∑_{J₀ ∈ rows} |compositeRepairOmegaDensity B J₀ (σ J₀) (μ J₀) E J| ≤ b_k * δ * ρ`. -/
theorem sum_abs_compositeRepairOmegaDensity_le_reserve_budget
    {a B E C1 c5 cδ b_k δ ρ : ℝ} {J : ℤ} {m : ℕ}
    (hC1 : 0 ≤ C1) (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (ha_thr : int6AThreshold c5 cδ ≤ a) (haB : (3 / 10 : ℝ) * a ≤ B)
    (hBE : B < E) (hEJ : |(J : ℝ)| < E)
    (hm_ge : int6K C1 (int6D C1) * B ≤ (m : ℝ))
    (hbk : 1 / (8 * B ^ 2) ≤ b_k) (hδ : cδ * a ^ (-42 : ℝ) ≤ δ)
    (hfloor : c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
      Real.exp (int6Kappa * Real.sqrt (a * E)) ≤ ρ)
    (rows : Finset ℤ) (σ μ : ℤ → Measure ℝ)
    (hσ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (σ J0))
    (hμ_fin : ∀ J0 ∈ rows, IsFiniteMeasure (μ J0))
    (hsp : ∀ J0 ∈ rows, ∀ᵐ E' ∂(σ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hsm : ∀ J0 ∈ rows, ∀ᵐ E' ∂(μ J0), |(J0 : ℝ)| ≤ E' ∧ E' ≤ B)
    (hmom : ∀ J0 ∈ rows, ∀ j : ℕ, j < m → ∫ E', E' ^ j ∂(σ J0) = ∫ E', E' ^ j ∂(μ J0))
    (hN : rowFamilyTV rows σ μ ≤ Real.exp (C1 * Real.sqrt (a * B))) :
    ∑ J0 ∈ rows, |compositeRepairOmegaDensity B J0 (σ J0) (μ J0) E J| ≤ b_k * δ * ρ := by
  have ⟨_, hB2, _⟩ := int6PolyConst_le_exp_half_of_ge_threshold hc5 hcδ ha_thr haB
  have hm1 : 1 ≤ m := by
    have hK_pos : 0 < int6K C1 (int6D C1) := int6K_pos hC1
    have hpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (mul_pos hK_pos (by linarith)) hm_ge
    exact Nat.pos_of_ne_zero (by intro h0; simp [h0] at hpos)
  have hsplit := sum_abs_compositeRepairOmegaDensity_exterior_split_le hB2 (int6D_ge_one hC1)
    rows σ μ hσ_fin hμ_fin hsp hsm hm1 hmom hBE hEJ
  have hdom := int6_exterior_budget_domination_of_split hC1 hc5 hcδ ha_thr haB hBE hm_ge hbk hδ
    hfloor (rowFamilyTV_nonneg rows σ μ) hN
  exact hsplit.trans hdom

/-- **Specialization to `LatticePreRepairStep` with `int6Budget` and the counting bound**
(`integrality_lattice.tex`, lines 185--220): directly produces the pointwise exterior density
domination `∑_{J₀ ∈ activeRows T j} |compositeRepairOmegaDensity B J₀ ... E J| ≤ int6Budget j * δ * ρ`
at stage `j` (`B = T + (j + 2)`). -/
theorem LatticePreRepairStep.sum_abs_compositeRepairOmegaDensity_le_reserve_budget
    {a T δ c5 cδ E ρ : ℝ} {j m : ℕ} {J : ℤ}
    {lam ρm ν0 : Measure (LatticeCone T)}
    (P : LatticePreRepairStep T δ j m lam ρm ν0)
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (ha_thr : int6AThreshold c5 cδ ≤ a)
    (hTa : (3 / 10 : ℝ) * a ≤ T)
    (hBE : T + ((j + 2 : ℕ) : ℝ) < E) (hEJ : |(J : ℝ)| < E)
    (hm_ge : int6K int6C1 (int6D int6C1) * (T + ((j + 2 : ℕ) : ℝ)) ≤ (m : ℝ))
    (hδ : cδ * a ^ (-42 : ℝ) ≤ δ)
    (hfloor : c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
      Real.exp (int6Kappa * Real.sqrt (a * E)) ≤ ρ)
    (hcount : ν0.real {x : LatticeCone T | x.1.1 ≤ T + ((j + 2 : ℕ) : ℝ)} ≤
      2 * Real.sqrt (T + ((j + 2 : ℕ) : ℝ)) *
        Real.exp (6 * π * a + 4 * π * Real.sqrt (a * (T + ((j + 2 : ℕ) : ℝ))))) :
    ∑ J0 ∈ activeRows T j,
        |compositeRepairOmegaDensity (T + ((j + 2 : ℕ) : ℝ)) J0 (P.σ_row J0) (P.μ_row J0) E J| ≤
      int6Budget j * δ * ρ := by
  set B : ℝ := T + ((j + 2 : ℕ) : ℝ) with hB_def
  have haB : (3 / 10 : ℝ) * a ≤ B := by
    have hj_nn : (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by positivity
    linarith
  have ⟨ha1, hB2, _⟩ := int6PolyConst_le_exp_half_of_ge_threshold hc5 hcδ ha_thr haB
  have hT_nn : 0 ≤ T := by linarith
  have hbk : 1 / (8 * B ^ 2) ≤ int6Budget j := int6Budget_ge (by linarith) (by linarith)
  have hN : rowFamilyTV (activeRows T j) P.σ_row P.μ_row ≤
      Real.exp (int6C1 * Real.sqrt (a * B)) := by
    refine int6_counting_to_exp ha1 hB2 haB ?_
    have htv : rowFamilyTV (activeRows T j) P.σ_row P.μ_row ≤
        (9 / 4 : ℝ) * ν0.real {x : LatticeCone T | x.1.1 ≤ B} := P.sum_tv_le
    exact htv.trans (mul_le_mul_of_nonneg_left hcount (by norm_num))
  exact Lattice.sum_abs_compositeRepairOmegaDensity_le_reserve_budget
    int6C1_nonneg hc5 hcδ ha_thr haB hBE hEJ hm_ge hbk hδ hfloor
    (activeRows T j) P.σ_row P.μ_row P.σ_row_fin P.μ_row_fin
    P.row_ae_band_σ P.row_ae_band_μ P.row_power_moments hN

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_counting_to_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_counting_to_exp

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_far_direct_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_far_direct_ratio_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_far_direct_ratio_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_far_direct_ratio_le_half

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_near_direct_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_near_direct_ratio_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_near_direct_ratio_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_near_direct_ratio_le_half

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_inversion_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_inversion_ratio_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_inversion_ratio_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_inversion_ratio_le_half

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_exterior_budget_domination_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_exterior_budget_domination_of_split

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.sum_abs_compositeRepairOmegaDensity_le_reserve_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.sum_abs_compositeRepairOmegaDensity_le_reserve_budget

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.sum_abs_compositeRepairOmegaDensity_le_reserve_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.LatticePreRepairStep.sum_abs_compositeRepairOmegaDensity_le_reserve_budget

end FormalResearch.ModularBootstrap.Integrality.Lattice
