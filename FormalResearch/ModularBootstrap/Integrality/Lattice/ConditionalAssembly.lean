module

public import FormalResearch.ModularBootstrap.Integrality.Lattice.RepairLift
public import FormalResearch.ModularBootstrap.Spin.SpinContIntSum
public import FormalResearch.ModularBootstrap.Spin.SpinDDefs

/-!
# Conditional Theorem INT-6 assembly on `Ω_0^ℤ(T)` (`int:int-spin`, `int:shell-inv`)

Paper: `CFT/modular_bootstrap/paper/integrality_lattice.tex`, proof of Theorem INT-6
(`int:int-spin`, lines 185--225), and `CFT/modular_bootstrap/paper/integrality.tex`,
Proposition INT-S (`int:shell-inv`).
Design: `CFT/modular_bootstrap/notes/INT6_LEAN_PATH.md`, package 5.

This module completes the conditional INT-6 shell-atomisation assembly from the per-shell
`ShellSetup.CellStep` construction in `Integrality/Lattice/RepairLift.lean`:

1. **Uniform cell atomisation floor (`640 m² ≤ W₀`)** (`integrality_lattice.tex`, lines 189--194):
   with `K = int6K int6C1 (int6D int6C1)` and `m = ⌈K B⌉`, establishes an explicit threshold
   `int6AFloorThreshold c5 cδ` such that `640 m² ≤ int6W0 c5 cδ a B` holds uniformly for all
   `B ≥ (3 / 10) a` (`int6_W0_ge_640_m_sq`), and converts a single global `int:amgm-floor`
   lower bound on `rowMeasure ρ J` over `Ioi T` into the rescaled `dx`-density floor on `[-1, 1]`
   required by `lattice_pre_repair_step` (`int6_rescaled_cell_floor`).
2. **`ShellSetup (LatticeCone T)` instance and `ShellSetup.shell_inv`** (`int6ShellSetup`,
   `int6_conditional_shell_inv`, `int6_conditional_assembly`): packages `Ω = latticeΩ T`,
   crossing tests `Spin.spinThermalX`, envelopes `latticeEnv`, budget `int6Budget`, and
   reserve coefficient `δ = c_δ a^{-42}`, discharges `hcells` at every stage via
   `lattice_pre_repair_step` + `LatticePreRepairStep.toCellStepWithRepair_of_latticeEnv`,
   invokes `ShellSetup.shell_inv`, and pushes the resulting shell-atomic sum forward along
   `toChiral` to an explicit integer-counting (`IsIntegerCounting`) crossing spectrum supported
   on `Spin.integerSpinCone T = Ω_0^ℤ(T)`.
3. **Virasoro counting bound (`int:counting`), Virasoro specialization, and swap-invariant
   corollary** (`lattice_virasoro_counting_bound`, `int6_conditional_virasoro`,
   `int6_conditional_virasoro_swap`): derives the exact Virasoro counting bound
   `ν⁰({E ≤ R}) ≤ 2 √R exp(6 π a + 4 π √(a R))` from Virasoro diagonal crossing alone,
   produces a `Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone T)` with `IsIntegerCounting`
   assuming only `int:lat-reserve` and `int:amgm-floor`, and proves the swap-invariant
   corollary (`integrality_lattice.tex`, line 224) via the half-source construction plus
   spin-flip symmetrisation `μ + μ.map Prod.swap`.

All statements are **proved**.
-/

@[expose] public section

open Real MeasureTheory Set Finset Filter Topology
open scoped BigOperators ENNReal

namespace FormalResearch.ModularBootstrap.Integrality.Lattice

open FormalResearch.ModularBootstrap.Integrality
open FormalResearch.ModularBootstrap.Integrality.Kernel
open FormalResearch.ModularBootstrap.Integrality.BandInverse

/-! ## Section 1: Explicit atomisation floor `640 m² ≤ W₀` (`integrality_lattice.tex`, lines 189--194) -/

/-- The fixed INT-6 moment-order slope `K = int6K int6C1 (int6D int6C1)`. -/
noncomputable def int6KConst : ℝ := int6K int6C1 (int6D int6C1)

/-- Moment order `m(B) = ⌈K B⌉` used at shell upper energy `B = T + (j + 2)`. -/
noncomputable def int6M (B : ℝ) : ℕ := Nat.ceil (int6KConst * B)

/-- Explicit uniform rescaled density floor on `[-1, 1]` from Lemma INT-5B (`int:amgm-floor`)
with reserve factor `δ = c_δ a^{-42}` (`integrality_lattice.tex`, line 191):
`W₀(c₅, c_δ, a, B) = (c₅ c_δ / 16) a^{-43} (1 + B)^{-3} exp(κ √(a (B - 2)))`. -/
noncomputable def int6W0 (c5 cδ a B : ℝ) : ℝ :=
  (c5 * cδ / 16) * a ^ (-43 : ℝ) * (1 + B) ^ (-3 : ℝ) *
    Real.exp (int6Kappa * Real.sqrt (a * (B - 2)))

/-- Explicit polynomial-absorption constant for the atomisation floor `640 m² ≤ W₀`:
`81920 = 640 * 16 * 8`, absorbing `(m²)(a^{43})((1+B)³)` into `exp(H / 2)`. -/
noncomputable def int6FloorPolyConst (c5 cδ : ℝ) : ℝ :=
  (c5 * cδ)⁻¹ * 81920 * (2 : ℝ) ^ 43 * (int6KConst + 1) ^ 2 * (106 : ℝ) ^ 53

/-- Explicit threshold on `a` ensuring `14 ≤ a` (hence `4 ≤ B` for `B ≥ (3/10) a`) and
`640 (⌈K B⌉)² ≤ int6W0 c5 cδ a B` uniformly for all `B ≥ (3 / 10) a`. -/
noncomputable def int6AFloorThreshold (c5 cδ : ℝ) : ℝ :=
  max 14 (4 * Real.log (int6FloorPolyConst c5 cδ))

/-- Combined explicit threshold on `a` for the full conditional INT-6 assembly, ensuring:
- exterior repair domination (`int6AThreshold c5 cδ ≤ a`),
- atomisation density floor (`int6AFloorThreshold c5 cδ ≤ a`), and
- `c_δ a^{-42} ≤ 1` (via `cδ ≤ a` and `1 ≤ a`). -/
noncomputable def int6FullAThreshold (c5 cδ : ℝ) : ℝ :=
  max (max (int6AThreshold c5 cδ) (int6AFloorThreshold c5 cδ)) cδ

lemma int6KConst_pos : 0 < int6KConst := int6K_pos int6C1_nonneg

lemma int6FloorPolyConst_pos {c5 cδ : ℝ} (hc5 : 0 < c5) (hcδ : 0 < cδ) :
    0 < int6FloorPolyConst c5 cδ := by
  unfold int6FloorPolyConst
  have hK : 0 < int6KConst := int6KConst_pos
  positivity

lemma int6M_ge {B : ℝ} : int6KConst * B ≤ (int6M B : ℝ) :=
  Nat.le_ceil _

lemma int6M_pos {B : ℝ} (hB : 0 < B) : 1 ≤ int6M B := by
  have hpos : (0 : ℝ) < (int6M B : ℝ) :=
    lt_of_lt_of_le (mul_pos int6KConst_pos hB) int6M_ge
  exact Nat.pos_of_ne_zero (by intro h0; simp [h0] at hpos)

/-- Elementary power-vs-exponential bound: `H ^ 53 ≤ 106 ^ 53 * exp(H / 2)` for `0 ≤ H`. -/
private lemma pow_53_le_exp_half {H : ℝ} (hH : 0 ≤ H) :
    H ^ 53 ≤ (106 : ℝ) ^ 53 * Real.exp (H / 2) := by
  have h1 : H / 106 ≤ Real.exp (H / 106) := by linarith [Real.add_one_le_exp (H / 106)]
  have hpow : (H / 106) ^ 53 ≤ Real.exp (H / 2) := by
    calc (H / 106) ^ 53
        ≤ (Real.exp (H / 106)) ^ 53 := pow_le_pow_left₀ (by positivity) h1 53
      _ = Real.exp ((53 : ℕ) * (H / 106)) := (Real.exp_nat_mul (H / 106) 53).symm
      _ = Real.exp (H / 2) := by congr 1; push_cast; ring
  rw [div_pow] at hpow
  have h106pos : (0 : ℝ) < (106 : ℝ) ^ 53 := by positivity
  exact (div_le_iff₀ h106pos).mp hpow |>.trans_eq (mul_comm _ _)

/-- **Uniform atomisation density floor** (`integrality_lattice.tex`, lines 189--194):
for any `c₅ > 0`, `c_δ > 0`, `a ≥ int6AFloorThreshold c5 cδ`, and `B ≥ (3 / 10) a`,
with `m = ⌈int6KConst * B⌉`, we have `640 m² ≤ int6W0 c5 cδ a B`. -/
theorem int6_W0_ge_640_m_sq {a B c5 cδ : ℝ}
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (ha_thr : int6AFloorThreshold c5 cδ ≤ a)
    (haB : (3 / 10 : ℝ) * a ≤ B) :
    640 * (int6M B : ℝ) ^ 2 ≤ int6W0 c5 cδ a B := by
  have ha14 : 14 ≤ a := le_trans (le_max_left _ _) ha_thr
  have ha_log : 4 * Real.log (int6FloorPolyConst c5 cδ) ≤ a :=
    le_trans (le_max_right _ _) ha_thr
  have ha1 : 1 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have hB4 : 4 ≤ B := by linarith
  have hB2 : 2 ≤ B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have h1B_pos : 0 < 1 + B := by linarith
  set H : ℝ := Real.sqrt (a * B) with hH_def
  have hsc := scaling_H_bounds ha1 hB2 haB
  have hH_nn : 0 ≤ H := by linarith [hsc.1]
  -- Step 1: `H ≤ int6Kappa * √(a (B - 2))` because `B - 2 ≥ B / 2` and `int6Kappa / √2 = 4π/7 ≥ 1`.
  have hexp_ge : Real.exp H ≤ Real.exp (int6Kappa * Real.sqrt (a * (B - 2))) := by
    apply Real.exp_le_exp.mpr
    have hBhalf : B / 2 ≤ B - 2 := by linarith
    have hmul_le : a * B / 2 ≤ a * (B - 2) := by nlinarith
    have hsqrt_le : H / Real.sqrt 2 ≤ Real.sqrt (a * (B - 2)) := by
      have hdiv : Real.sqrt (a * B / 2) = H / Real.sqrt 2 := by
        rw [Real.sqrt_div (by positivity), hH_def]
      rw [← hdiv]
      exact Real.sqrt_le_sqrt hmul_le
    have hκ_pos : 0 < int6Kappa := by linarith [int6Kappa_ge_two]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hκ_div : int6Kappa * (H / Real.sqrt 2) = (4 * π / 7) * H := by
      unfold int6Kappa
      field_simp [hsqrt2_ne]
    have h4pi7 : (1 : ℝ) ≤ 4 * π / 7 := by
      have := Real.pi_gt_three
      linarith
    calc H = 1 * H := (one_mul H).symm
      _ ≤ (4 * π / 7) * H := mul_le_mul_of_nonneg_right h4pi7 hH_nn
      _ = int6Kappa * (H / Real.sqrt 2) := hκ_div.symm
      _ ≤ int6Kappa * Real.sqrt (a * (B - 2)) := mul_le_mul_of_nonneg_left hsqrt_le hκ_pos.le
  -- Step 2: Bound `(int6M B)²`, `a^{43}`, `(1 + B)³` in terms of `H`.
  have hm_le : (int6M B : ℝ) ≤ (int6KConst + 1) * H ^ 2 := by
    have hKB_nn : 0 ≤ int6KConst * B := mul_nonneg int6KConst_pos.le (by linarith)
    have hceil : (int6M B : ℝ) < int6KConst * B + 1 := Nat.ceil_lt_add_one hKB_nn
    have hB_le : B ≤ H ^ 2 := hsc.2.2.2.2.1
    have hK1_pos : 0 < int6KConst + 1 := by linarith [int6KConst_pos]
    calc (int6M B : ℝ)
        ≤ int6KConst * B + 1 := hceil.le
      _ ≤ (int6KConst + 1) * B := by nlinarith
      _ ≤ (int6KConst + 1) * H ^ 2 := mul_le_mul_of_nonneg_left hB_le hK1_pos.le
  have hm2_le : (int6M B : ℝ) ^ 2 ≤ (int6KConst + 1) ^ 2 * H ^ 4 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 2
    calc (int6M B : ℝ) ^ 2 ≤ ((int6KConst + 1) * H ^ 2) ^ 2 := h1
      _ = (int6KConst + 1) ^ 2 * H ^ 4 := by ring
  have ha43_le : a ^ 43 ≤ (2 : ℝ) ^ 43 * H ^ 43 := by
    calc a ^ 43 ≤ (2 * H) ^ 43 := pow_le_pow_left₀ ha_pos.le hsc.2.1 43
      _ = (2 : ℝ) ^ 43 * H ^ 43 := mul_pow 2 H 43
  have h1B3_le : (1 + B) ^ 3 ≤ 8 * H ^ 6 := by
    have h1B_le : 1 + B ≤ 2 * H ^ 2 := by linarith [hsc.2.2.2.2.1]
    calc (1 + B) ^ 3 ≤ (2 * H ^ 2) ^ 3 := pow_le_pow_left₀ h1B_pos.le h1B_le 3
      _ = 8 * H ^ 6 := by ring
  -- Step 3: Combine and absorb into `exp H`.
  have hM_le : int6FloorPolyConst c5 cδ ≤ Real.exp (H / 2) := by
    have hMpos := int6FloorPolyConst_pos hc5 hcδ
    calc int6FloorPolyConst c5 cδ
        = Real.exp (Real.log (int6FloorPolyConst c5 cδ)) := (Real.exp_log hMpos).symm
      _ ≤ Real.exp (H / 2) := Real.exp_le_exp.mpr (by linarith [hsc.2.2.2.2.2])
  have hmain : (c5 * cδ)⁻¹ * 10240 * ((int6M B : ℝ) ^ 2 * a ^ 43 * (1 + B) ^ 3) ≤ Real.exp H := by
    have hprod_le : (int6M B : ℝ) ^ 2 * a ^ 43 * (1 + B) ^ 3 ≤
        8 * (2 : ℝ) ^ 43 * (int6KConst + 1) ^ 2 * H ^ 53 := by
      have h1 : (int6M B : ℝ) ^ 2 * a ^ 43 ≤
          ((int6KConst + 1) ^ 2 * H ^ 4) * ((2 : ℝ) ^ 43 * H ^ 43) :=
        mul_le_mul hm2_le ha43_le (by positivity) (by positivity)
      have h2 : (int6M B : ℝ) ^ 2 * a ^ 43 * (1 + B) ^ 3 ≤
          (((int6KConst + 1) ^ 2 * H ^ 4) * ((2 : ℝ) ^ 43 * H ^ 43)) * (8 * H ^ 6) :=
        mul_le_mul h1 h1B3_le (by positivity) (by positivity)
      linarith
    have h53 := pow_53_le_exp_half hH_nn
    have hcoef_nn : 0 ≤ (c5 * cδ)⁻¹ * 10240 := by positivity
    calc (c5 * cδ)⁻¹ * 10240 * ((int6M B : ℝ) ^ 2 * a ^ 43 * (1 + B) ^ 3)
        ≤ (c5 * cδ)⁻¹ * 10240 * (8 * (2 : ℝ) ^ 43 * (int6KConst + 1) ^ 2 * H ^ 53) :=
          mul_le_mul_of_nonneg_left hprod_le hcoef_nn
      _ ≤ (c5 * cδ)⁻¹ * 10240 *
            (8 * (2 : ℝ) ^ 43 * (int6KConst + 1) ^ 2 * ((106 : ℝ) ^ 53 * Real.exp (H / 2))) := by
          gcongr
      _ = int6FloorPolyConst c5 cδ * Real.exp (H / 2) := by
          unfold int6FloorPolyConst; ring
      _ ≤ Real.exp (H / 2) * Real.exp (H / 2) :=
          mul_le_mul_of_nonneg_right hM_le (Real.exp_pos _).le
      _ = Real.exp H := by rw [← Real.exp_add]; congr 1; ring
  -- Step 4: Rearrange negative powers into `int6W0`.
  unfold int6W0
  have ha43_inv : a ^ (-43 : ℝ) = (a ^ 43)⁻¹ := by
    rw [show (-43 : ℝ) = -((43 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha_pos.le, Real.rpow_natCast]
  have h1B3_inv : (1 + B) ^ (-3 : ℝ) = ((1 + B) ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1B_pos.le, Real.rpow_natCast]
  rw [ha43_inv, h1B3_inv]
  have hden_pos : 0 < (c5 * cδ / 16) * (a ^ 43)⁻¹ * ((1 + B) ^ 3)⁻¹ := by positivity
  have hrewrite : 640 * (int6M B : ℝ) ^ 2 =
      ((c5 * cδ / 16) * (a ^ 43)⁻¹ * ((1 + B) ^ 3)⁻¹) *
        ((c5 * cδ)⁻¹ * 10240 * ((int6M B : ℝ) ^ 2 * a ^ 43 * (1 + B) ^ 3)) := by
    have hc5_ne : c5 ≠ 0 := hc5.ne'
    have hcδ_ne : cδ ≠ 0 := hcδ.ne'
    have ha43_ne : a ^ 43 ≠ 0 := pow_ne_zero 43 ha_pos.ne'
    have h1B3_ne : (1 + B) ^ 3 ≠ 0 := pow_ne_zero 3 h1B_pos.ne'
    field_simp [hc5_ne, hcδ_ne, ha43_ne, h1B3_ne]
    ring
  rw [hrewrite]
  exact mul_le_mul_of_nonneg_left (hmain.trans hexp_ge) hden_pos.le

/-- Convert a global `int:amgm-floor` reserve floor on `Set.Ioi T` into the per-cell rescaled
Lebesgue density floor on `[-1, 1]` required by `lattice_pre_repair_step`
(`integrality_lattice.tex`, lines 189--194). Uses `RowAtom.int6_W0_floor_algebra`,
`RowAtom.rescaled_floor_of_omega_floor_len_ge_one`, and `nullSingletonClass_omegaMeasure`. -/
theorem int6_rescaled_cell_floor {a T δ c5 cδ : ℝ} {j : ℕ} {ρ : Measure (LatticeCone T)}
    (ha : 0 < a) (hB2 : 2 ≤ T + ((j + 2 : ℕ) : ℝ))
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (hδ : cδ * a ^ (-42 : ℝ) ≤ δ)
    (hρ_floor : ∀ J : ℤ,
      ((omegaMeasure J).restrict (Set.Ioi T)).withDensity
        (fun E => ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (int6Kappa * Real.sqrt (a * E)))) ≤ rowMeasure ρ J)
    {J : ℤ} (hJ : J ∈ activeRows T j) :
    ENNReal.ofReal (int6W0 c5 cδ a (T + ((j + 2 : ℕ) : ℝ))) •
        volume.restrict (Set.Icc (-1 : ℝ) 1) ≤
      ((ENNReal.ofReal ((1 / 8) * δ) • rowMeasure ρ J).restrict
        (Set.Ico (rowLower T j J) (T + ((j + 2 : ℕ) : ℝ)))).map
          (toUnit (rowLower T j J) (T + ((j + 2 : ℕ) : ℝ))) := by
  set B : ℝ := T + ((j + 2 : ℕ) : ℝ) with hB_def
  set L : ℝ := rowLower T j J with hL_def
  set W0 : ℝ := int6W0 c5 cδ a B with hW0_def
  have hB_pos : 0 < B := by linarith
  have hW0_nn : 0 ≤ W0 := by
    dsimp [W0, int6W0]
    have h1 : 0 ≤ a ^ (-43 : ℝ) := Real.rpow_nonneg ha.le _
    have h2 : 0 ≤ (1 + B) ^ (-3 : ℝ) := Real.rpow_nonneg (by linarith) _
    positivity
  have hJL : |(J : ℝ)| ≤ L := rowLower_ge_abs T j J
  have hlen : 1 ≤ B - L := (cell_len_gt_one hJ).le
  have hTL : T ≤ L := rowLower_ge_T T j J
  have hB2L : B - 2 ≤ L := by
    have := cell_len_le_two T j J
    linarith
  -- Step 1: Establish the `dω_J`-floor with constant `cω = 2 * B * W0` on `[L, B]`.
  set cω : ℝ := 2 * B * W0 with hcω_def
  have hcω_nn : 0 ≤ cω := mul_nonneg (by positivity) hW0_nn
  have homega_floor :
      ENNReal.ofReal cω • (omegaRowMeasure J).restrict (Set.Icc L B) ≤
        (ENNReal.ofReal ((1 / 8) * δ) • rowMeasure ρ J).restrict (Set.Ico L B) := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hA, Measure.restrict_apply hA,
      smul_apply, smul_eq_mul, ← omegaMeasure_eq_omegaRowMeasure J]
    -- Replace `A ∩ Icc L B` by `A ∩ Ioo L B` using `NullSingletonClass (omegaMeasure J)`.
    have hIcc_eq_Ioo : omegaMeasure J (A ∩ Set.Icc L B) = omegaMeasure J (A ∩ Set.Ioo L B) := by
      have hdiff_sub : (A ∩ Set.Icc L B) \ (A ∩ Set.Ioo L B) ⊆ ({L} : Set ℝ) ∪ {B} := by
        intro E ⟨⟨hEA, hlo, hhi⟩, hnot⟩
        rcases eq_or_lt_of_le hlo with rfl | hlt1
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le hhi with rfl | hlt2
          · exact Or.inr rfl
          · exact absurd ⟨hEA, hlt1, hlt2⟩ hnot
      have hnull_LB : omegaMeasure J (({L} : Set ℝ) ∪ {B}) = 0 :=
        measure_union_null ((nullSingletonClass_omegaMeasure J).measure_singleton L)
          ((nullSingletonClass_omegaMeasure J).measure_singleton B)
      have hnull : omegaMeasure J ((A ∩ Set.Icc L B) \ (A ∩ Set.Ioo L B)) = 0 :=
        measure_mono_null hdiff_sub hnull_LB
      have hmeas_oo : MeasurableSet (A ∩ Set.Ioo L B) := hA.inter measurableSet_Ioo
      have hsplit := measure_inter_add_sdiff (A ∩ Set.Icc L B) hmeas_oo (μ := omegaMeasure J)
      have hinter : (A ∩ Set.Icc L B) ∩ (A ∩ Set.Ioo L B) = A ∩ Set.Ioo L B := by
        ext E; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioo]
        exact ⟨fun h => h.2, fun h => ⟨⟨h.1, h.2.1.le, h.2.2.le⟩, h⟩⟩
      rw [hinter, hnull, add_zero] at hsplit
      exact hsplit.symm
    rw [hIcc_eq_Ioo]
    have hmeas_oo : MeasurableSet (A ∩ Set.Ioo L B) := hA.inter measurableSet_Ioo
    have hsub_Ioi : A ∩ Set.Ioo L B ⊆ Set.Ioi T := fun E hE => lt_of_le_of_lt hTL hE.2.1
    have hsub_Ico : A ∩ Set.Ioo L B ⊆ A ∩ Set.Ico L B :=
      fun E ⟨hEA, hlo, hhi⟩ => ⟨hEA, hlo.le, hhi⟩
    have hδ_pos : 0 < δ := lt_of_lt_of_le (mul_pos hcδ (Real.rpow_pos_of_pos ha _)) hδ
    have hpt : ∀ E ∈ A ∩ Set.Ioo L B,
        cω ≤ ((1 / 8) * δ) *
          (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) * Real.exp (int6Kappa * Real.sqrt (a * E))) := by
      intro E ⟨_, hlo, hhi⟩
      have hE_lo : B - 2 ≤ E := le_trans hB2L hlo.le
      have hE_hi : E ≤ B := hhi.le
      have halg := int6_W0_floor_algebra ha hB2 hE_lo hE_hi hc5.le
        (by linarith [int6Kappa_ge_two] : 0 ≤ int6Kappa) le_rfl
      simp only [mul_zero, zero_mul, add_zero] at halg
      have hscaled : W0 ≤ (cδ * a ^ (-42 : ℝ) / 8) * (1 / (2 * B)) *
          (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) * Real.exp (int6Kappa * Real.sqrt (a * E))) := by
        have hmul := mul_le_mul_of_nonneg_left halg hcδ.le
        have hl : cδ * ((c5 / 16) * a ^ (-43 : ℝ) * (1 + B) ^ (-3 : ℝ) *
            Real.exp (int6Kappa * Real.sqrt (a * (B - 2)))) = W0 := by
          dsimp [W0, int6W0]; ring
        have hr : cδ * ((a ^ (-42 : ℝ) / 8) * (1 / (2 * B)) *
            (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) * Real.exp (int6Kappa * Real.sqrt (a * E)))) =
            (cδ * a ^ (-42 : ℝ) / 8) * (1 / (2 * B)) *
              (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) * Real.exp (int6Kappa * Real.sqrt (a * E))) := by
          ring
        linarith
      have hfl_nn : 0 ≤ c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (int6Kappa * Real.sqrt (a * E)) := by
        have : 0 ≤ (1 + E) ^ (-(25 / 14 : ℝ)) := Real.rpow_nonneg (by linarith) _
        positivity
      have hscaled2 : W0 ≤ (δ / 8) * (1 / (2 * B)) *
          (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) * Real.exp (int6Kappa * Real.sqrt (a * E))) := by
        refine hscaled.trans ?_
        gcongr
      have hmul2B := mul_le_mul_of_nonneg_left hscaled2 (by positivity : 0 ≤ 2 * B)
      have h2B_ne : 2 * B ≠ 0 := by positivity
      have hr2 : 2 * B * ((δ / 8) * (1 / (2 * B)) *
          (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) * Real.exp (int6Kappa * Real.sqrt (a * E)))) =
          ((1 / 8) * δ) *
            (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) * Real.exp (int6Kappa * Real.sqrt (a * E))) := by
        field_simp [h2B_ne]
      linarith
    calc ENNReal.ofReal cω * omegaMeasure J (A ∩ Set.Ioo L B)
        = ∫⁻ _ in A ∩ Set.Ioo L B, ENNReal.ofReal cω ∂(omegaMeasure J) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ E in A ∩ Set.Ioo L B,
            ENNReal.ofReal ((1 / 8) * δ) *
              ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
                Real.exp (int6Kappa * Real.sqrt (a * E))) ∂(omegaMeasure J) := by
          refine setLIntegral_mono' hmeas_oo fun E hE => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt E hE)
      _ = ENNReal.ofReal ((1 / 8) * δ) *
            ∫⁻ E in A ∩ Set.Ioo L B,
              ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
                Real.exp (int6Kappa * Real.sqrt (a * E))) ∂(omegaMeasure J) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal ((1 / 8) * δ) *
            (((omegaMeasure J).restrict (Set.Ioi T)).withDensity
              (fun E => ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
                Real.exp (int6Kappa * Real.sqrt (a * E))))) (A ∩ Set.Ioo L B) := by
          rw [withDensity_apply _ hmeas_oo, Measure.restrict_restrict hmeas_oo,
            Set.inter_eq_left.mpr hsub_Ioi]
      _ ≤ ENNReal.ofReal ((1 / 8) * δ) * rowMeasure ρ J (A ∩ Set.Ioo L B) :=
          mul_le_mul_of_nonneg_left (hρ_floor J (A ∩ Set.Ioo L B)) zero_le
      _ ≤ ENNReal.ofReal ((1 / 8) * δ) * rowMeasure ρ J (A ∩ Set.Ico L B) :=
          mul_le_mul_of_nonneg_left (measure_mono hsub_Ico) zero_le
  -- Step 2: Apply `rescaled_floor_of_omega_floor_len_ge_one` and simplify `cω / (2 * B) = W0`.
  have hres := rescaled_floor_of_omega_floor_len_ge_one hJL hlen hB_pos hcω_nn homega_floor
  have hsimp : cω / (2 * B) = W0 := by
    dsimp [cω]
    have h2B_ne : 2 * B ≠ 0 := by positivity
    field_simp [h2B_ne]
  rwa [hsimp] at hres

/-! ## Section 2: `ShellSetup (LatticeCone T)` instance and stage-`j` `CellStep` -/

/-- Index type `{(β_L, β_R) : β_L > 0, β_R > 0}` for crossing tests `K_α` and envelopes `e_γ`. -/
abbrev LatticePosPair : Type := {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2}

lemma continuous_latticeEnv {T : ℝ} (βL βR : ℝ) :
    Continuous (latticeEnv βL βR (T := T)) := by
  unfold latticeEnv
  have h1 : Continuous (fun x : LatticeCone T => (toChiral x.1).1) :=
    continuous_fst.comp (continuous_toChiral.comp continuous_subtype_val)
  have h2 : Continuous (fun x : LatticeCone T => (toChiral x.1).2) :=
    continuous_snd.comp (continuous_toChiral.comp continuous_subtype_val)
  exact Real.continuous_exp.comp
    (continuous_const.mul ((continuous_const.mul h1).add (continuous_const.mul h2)))

lemma continuous_spinThermalX_cone {T : ℝ} (βL βR : ℝ) :
    Continuous (fun x : LatticeCone T =>
      Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2) := by
  unfold Spin.spinThermalX
  have h1 : Continuous (fun x : LatticeCone T => (toChiral x.1).1) :=
    continuous_fst.comp (continuous_toChiral.comp continuous_subtype_val)
  have h2 : Continuous (fun x : LatticeCone T => (toChiral x.1).2) :=
    continuous_snd.comp (continuous_toChiral.comp continuous_subtype_val)
  exact (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_const.mul h1).add (continuous_const.mul h2)))).sub
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul ((h1.div_const βL).add (h2.div_const βR)))))

/-- Diagonal Laplace finiteness on `LatticeCone T` implies joint Laplace finiteness against
`latticeEnv βL βR` for all `β_L, β_R > 0`. -/
lemma integrable_latticeEnv_of_diag {T : ℝ} {ν : Measure (LatticeCone T)}
    (hlap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun x : LatticeCone T => Real.exp (-2 * π * β * x.1.1)) ν)
    {βL βR : ℝ} (hL : 0 < βL) (hR : 0 < βR) :
    Integrable (latticeEnv βL βR) ν := by
  set β : ℝ := min βL βR
  have hβ : 0 < β := lt_min hL hR
  refine (hlap hβ).mono' (continuous_latticeEnv βL βR).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  unfold latticeEnv
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hnn := toChiral_nonneg x
  have hsum := toChiral_sum x.1
  have h1 : β * (toChiral x.1).1 ≤ βL * (toChiral x.1).1 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hnn.1
  have h2 : β * (toChiral x.1).2 ≤ βR * (toChiral x.1).2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hnn.2
  have h3 : β * x.1.1 ≤ βL * (toChiral x.1).1 + βR * (toChiral x.1).2 := by
    rw [← hsum, mul_add]; linarith
  have hpi : 0 < π := Real.pi_pos
  nlinarith

/-- Diagonal Laplace finiteness on `LatticeCone T` implies finite mass on every bounded-energy
region `{x : LatticeCone T | x.1.1 ≤ R}`. -/
lemma measure_Iic_lt_top_of_diag_laplace {T : ℝ} {ν : Measure (LatticeCone T)}
    (hlap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun x : LatticeCone T => Real.exp (-2 * π * β * x.1.1)) ν)
    (R : ℝ) :
    ν {x : LatticeCone T | x.1.1 ≤ R} < ∞ := by
  have hint := hlap one_pos
  set S : Set (LatticeCone T) := {x : LatticeCone T | x.1.1 ≤ R}
  have hSm : MeasurableSet S := measurableSet_le (measurable_energy T) measurable_const
  set c : ℝ := Real.exp (-2 * π * R)
  have hc_pos : 0 < c := Real.exp_pos _
  have hmul_lt : ENNReal.ofReal c * ν S < ∞ := by
    calc ENNReal.ofReal c * ν S
        = ∫⁻ _ in S, ENNReal.ofReal c ∂ν := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in S, ‖Real.exp (-2 * π * 1 * x.1.1)‖ₑ ∂ν := by
          refine setLIntegral_mono' hSm fun x hx => ?_
          rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hxR : x.1.1 ≤ R := hx
          nlinarith [Real.pi_pos]
      _ ≤ ∫⁻ x, ‖Real.exp (-2 * π * 1 * x.1.1)‖ₑ ∂ν :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ < ∞ := hint.hasFiniteIntegral
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hmul_lt
  exact lt_irrefl ∞ hmul_lt

/-- Diagonal Laplace finiteness on `LatticeCone T` implies `SigmaFinite ν`. -/
lemma sigmaFinite_of_diag_laplace {T : ℝ} {ν : Measure (LatticeCone T)}
    (hlap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun x : LatticeCone T => Real.exp (-2 * π * β * x.1.1)) ν) :
    SigmaFinite ν := by
  refine ⟨⟨{
    set := fun n : ℕ => {x : LatticeCone T | x.1.1 ≤ T + (n : ℝ)}
    set_mem := fun _ => trivial
    finite := fun n => measure_Iic_lt_top_of_diag_laplace hlap (T + (n : ℝ))
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (x.1.1 - T)
      exact ⟨n, by linarith⟩
  }⟩⟩

/-- **The `ShellSetup (LatticeCone T)` instance for Theorem INT-6** (`integrality_lattice.tex`,
line 187; `int:shell-inv`):
- exhaustion `Ω_k = latticeΩ T k = {E < T + k}`,
- crossing tests `K_{β_L, β_R}(E, J) = Spin.spinThermalX β_L β_R t_L t_R`,
- envelopes `e_{β_L, β_R}(E, J) = latticeEnv β_L β_R (E, J)` with `γ' = id`,
  `C(β_L, β_R) = exp(2π (β_L + β_R))`,
- telescoping budget `b_j = int6Budget j = 1 / (8 (j + 1) (j + 2))`,
- reserve coefficient `δ = c_δ a^{-42}`. -/
noncomputable def int6ShellSetup {a T cδ : ℝ}
    (ha1 : 1 ≤ a) (hcδ : 0 < cδ) (hcδ_le : cδ ≤ a)
    (c_target : ℝ → ℝ → ℝ)
    (ρ ν0 : Measure (LatticeCone T))
    (hν0_lap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun x : LatticeCone T => Real.exp (-2 * π * β * x.1.1)) ν0)
    (hν0_K : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂ν0 = c_target βL βR)
    (hres : ENNReal.ofReal (cδ * a ^ (-42 : ℝ)) • ρ ≤ ν0) :
    ShellSetup (LatticeCone T) := by
  have ha_pos : 0 < a := by linarith
  have hδ_pos : 0 < cδ * a ^ (-42 : ℝ) := mul_pos hcδ (Real.rpow_pos_of_pos ha_pos _)
  have hδ_le : cδ * a ^ (-42 : ℝ) ≤ 1 := by
    have hpow : a ^ (-42 : ℝ) = (a ^ 42)⁻¹ := by
      rw [show (-42 : ℝ) = -((42 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha_pos.le, Real.rpow_natCast]
    rw [hpow, ← div_eq_mul_inv, div_le_one (pow_pos ha_pos 42)]
    have ha_le_pow : a ≤ a ^ 42 := by
      calc a = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ 42 := pow_le_pow_right₀ ha1 (by norm_num)
    exact hcδ_le.trans ha_le_pow
  have hν0_int : ∀ γ : LatticePosPair, Integrable (latticeEnv γ.1.1 γ.1.2) ν0 :=
    fun γ => integrable_latticeEnv_of_diag hν0_lap γ.2.1 γ.2.2
  have hρ_le_ν0 : ρ ≤ ENNReal.ofReal (cδ * a ^ (-42 : ℝ))⁻¹ • ν0 := by
    have h := smul_measure_mono (ENNReal.ofReal (cδ * a ^ (-42 : ℝ))⁻¹) hres
    rwa [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ_pos.le),
      inv_mul_cancel₀ hδ_pos.ne', ENNReal.ofReal_one, one_smul] at h
  have hρ_int : ∀ γ : LatticePosPair, Integrable (latticeEnv γ.1.1 γ.1.2) ρ := fun γ =>
    ((hν0_int γ).smul_measure ENNReal.ofReal_ne_top).mono_measure hρ_le_ν0
  refine {
    Ω := latticeΩ T
    I := LatticePosPair
    Γ := LatticePosPair
    K := fun α x => Spin.spinThermalX α.1.1 α.1.2 (toChiral x.1).1 (toChiral x.1).2
    c := fun α => c_target α.1.1 α.1.2
    e := fun γ x => latticeEnv γ.1.1 γ.1.2 x
    ρ := ρ
    ν0 := ν0
    δ := cδ * a ^ (-42 : ℝ)
    γ' := id
    C := fun γ => Real.exp (2 * π * (γ.1.1 + γ.1.2))
    Ω_open := isOpen_latticeΩ T
    Ω_mono := latticeΩ_mono T
    Ω_zero := latticeΩ_zero T
    Ω_cover := latticeΩ_cover T
    K_cont := fun α => continuous_spinThermalX_cone α.1.1 α.1.2
    e_cont := fun γ => continuous_latticeEnv γ.1.1 γ.1.2
    e_pos := fun _ _ => Real.exp_pos _
    K_dom := fun α => by
      classical
      let α' : LatticePosPair := ⟨(α.1.1⁻¹, α.1.2⁻¹), inv_pos.mpr α.2.1, inv_pos.mpr α.2.2⟩
      let w : ℝ := (α.1.1 * α.1.2) ^ (-(1 / 2 : ℝ))
      have hw_nn : 0 ≤ w := Real.rpow_nonneg (mul_pos α.2.1 α.2.2).le _
      let coef : LatticePosPair → ℝ := fun γ =>
        (if γ = α then 1 else 0) + (if γ = α' then w else 0)
      refine ⟨{α, α'}, coef, fun γ => by dsimp [coef]; split_ifs <;> linarith, fun x => ?_⟩
      have hK_eq : Spin.spinThermalX α.1.1 α.1.2 (toChiral x.1).1 (toChiral x.1).2 =
          latticeEnv α.1.1 α.1.2 x - w * latticeEnv α'.1.1 α'.1.2 x := by
        unfold Spin.spinThermalX latticeEnv
        dsimp [w, α']
        congr 2
        congr 1
        ring
      have habs : |Spin.spinThermalX α.1.1 α.1.2 (toChiral x.1).1 (toChiral x.1).2| ≤
          latticeEnv α.1.1 α.1.2 x + w * latticeEnv α'.1.1 α'.1.2 x := by
        rw [hK_eq]
        calc |latticeEnv α.1.1 α.1.2 x - w * latticeEnv α'.1.1 α'.1.2 x|
            ≤ |latticeEnv α.1.1 α.1.2 x| + |w * latticeEnv α'.1.1 α'.1.2 x| := abs_sub _ _
          _ = latticeEnv α.1.1 α.1.2 x + w * latticeEnv α'.1.1 α'.1.2 x := by
              have hp1 : 0 < latticeEnv α.1.1 α.1.2 x := Real.exp_pos _
              have hp2 : 0 < latticeEnv α'.1.1 α'.1.2 x := Real.exp_pos _
              rw [abs_of_pos hp1, abs_mul, abs_of_nonneg hw_nn, abs_of_pos hp2]
      have hsum_eq : ∑ γ ∈ ({α, α'} : Finset LatticePosPair),
            coef γ * latticeEnv γ.1.1 γ.1.2 x =
          latticeEnv α.1.1 α.1.2 x + w * latticeEnv α'.1.1 α'.1.2 x := by
        by_cases hEq : α = α'
        · rw [hEq, Finset.pair_eq_singleton, Finset.sum_singleton]
          simp only [coef, hEq, ↓reduceIte]
          ring
        · rw [Finset.sum_pair hEq]
          simp only [coef, ↓reduceIte, hEq, Ne.symm hEq]
          ring
      linarith
    δ_pos := hδ_pos
    δ_le := hδ_le
    ρ_int := hρ_int
    ν0_int := hν0_int
    ν0_K := fun α => hν0_K α.2.1 α.2.2
    reserve_le := hres
    C_nonneg := fun _ => (Real.exp_pos _).le
    b := int6Budget
    b_nonneg := int6Budget_nonneg
    b_sum_le := int6Budget_sum_le
  }

/-- **Stage-`j` `ShellSetup.CellStep` for INT-6**: given the stage-`j` invariant `S.Inv j Sg lam`
for `S = int6ShellSetup ...`, assembles `lattice_pre_repair_step` (with `m = int6M (T + (j + 2))`
and `W₀ = int6W0 c5 cδ a (T + (j + 2))`) and `LatticePreRepairStep.toCellStepWithRepair_of_latticeEnv`. -/
theorem int6_shell_cell_step {a T c5 cδ : ℝ}
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (ha_thr : int6FullAThreshold c5 cδ ≤ a)
    (hTa : (3 / 10 : ℝ) * a ≤ T)
    (c_target : ℝ → ℝ → ℝ)
    (ρ ν0 : Measure (LatticeCone T))
    (hν0_lap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun x : LatticeCone T => Real.exp (-2 * π * β * x.1.1)) ν0)
    (hν0_K : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂ν0 = c_target βL βR)
    (hres : ENNReal.ofReal (cδ * a ^ (-42 : ℝ)) • ρ ≤ ν0)
    (hρ_floor : ∀ J : ℤ,
      ((omegaMeasure J).restrict (Set.Ioi T)).withDensity
        (fun E => ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (int6Kappa * Real.sqrt (a * E)))) ≤ rowMeasure ρ J)
    (hcount : ∀ B : ℝ, T ≤ B →
      ν0.real {x : LatticeCone T | x.1.1 ≤ B} ≤
        2 * Real.sqrt B * Real.exp (6 * π * a + 4 * π * Real.sqrt (a * B)))
    (j : ℕ) (Sg lam : Measure (LatticeCone T)) :
    let ha_fl : int6AFloorThreshold c5 cδ ≤ a :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ha_thr)
    let ha1 : 1 ≤ a := by
      have : 14 ≤ a := le_trans (le_max_left _ _) ha_fl
      linarith
    let hcδ_le : cδ ≤ a := le_trans (le_max_right _ _) ha_thr
    let S := int6ShellSetup ha1 hcδ hcδ_le c_target ρ ν0 hν0_lap hν0_K hres
    S.Inv j Sg lam →
      ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set (LatticeCone T))
        (μ σ Rp Rm : ι → Measure (LatticeCone T)),
        S.CellStep j lam U μ σ Rp Rm := by
  intro ha_fl ha1 hcδ_le S hInv
  have ha_ext : int6AThreshold c5 cδ ≤ a :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ha_thr)
  set B : ℝ := T + ((j + 2 : ℕ) : ℝ) with hB_def
  have hTB : T ≤ B := by
    have : (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by positivity
    linarith
  have haB : (3 / 10 : ℝ) * a ≤ B := hTa.trans hTB
  have ha14 : 14 ≤ a := le_trans (le_max_left _ _) ha_fl
  have ha_pos : 0 < a := by linarith
  have hB2 : 2 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  set m : ℕ := int6M B with hm_def
  have hm1 : 1 ≤ m := int6M_pos hB_pos
  have hm_ge : int6K int6C1 (int6D int6C1) * B ≤ (m : ℝ) := int6M_ge
  have hW0_ge : 640 * (m : ℝ) ^ 2 ≤ int6W0 c5 cδ a B :=
    int6_W0_ge_640_m_sq hc5 hcδ ha_fl haB
  have hν0_fin : ν0 {x : LatticeCone T | x.1.1 ≤ B} < ∞ :=
    measure_Iic_lt_top_of_diag_laplace hν0_lap B
  have hcell_floor : ∀ J ∈ activeRows T j,
      ENNReal.ofReal (int6W0 c5 cδ a B) • volume.restrict (Set.Icc (-1 : ℝ) 1) ≤
        ((ENNReal.ofReal ((1 / 8) * (cδ * a ^ (-42 : ℝ))) • rowMeasure ρ J).restrict
          (Set.Ico (rowLower T j J) B)).map (toUnit (rowLower T j J) B) :=
    fun J hJ => int6_rescaled_cell_floor ha_pos hB2 hc5 hcδ le_rfl hρ_floor hJ
  have hP_nonempty : Nonempty (LatticePreRepairStep T (cδ * a ^ (-42 : ℝ)) j m lam ρ ν0) :=
    lattice_pre_repair_step S.δ_pos (S.theta_le j) hm1 hW0_ge hres hν0_fin
      hInv.2.2.1 hInv.2.2.2.1 hInv.2.2.2.2.1 hcell_floor
  obtain ⟨P⟩ := hP_nonempty
  refine ⟨{J0 : ℤ // J0 ∈ activeRows T j}, inferInstance,
    fun r => rowCell T j r.1, fun r => P.μ_cell r.1, fun r => P.σ_cell r.1,
    fun r => P.repairPos r.1, fun r => P.repairNeg r.1, ?_⟩
  exact P.toCellStepWithRepair_of_latticeEnv S rfl rfl rfl le_rfl
    (fun α => ⟨α.1.1, α.1.2, α.2.1, α.2.2, fun _ => rfl⟩)
    (fun γ => ⟨γ.1.1, γ.1.2, γ.2.1, γ.2.2, rfl, rfl, fun _ => rfl⟩)
    hc5 hcδ ha_ext hTa hm_ge le_rfl
    (fun J => rowMeasure_ge_omegaDensity_of_Ioi_le hTB hρ_floor J)
    (hcount B hTB)

/-! ## Section 3: Conditional Theorem INT-6 via `ShellSetup.shell_inv` and pushforward to `Ω_0^ℤ(T)` -/

/-- **Conditional Theorem INT-6 (`ShellSetup.shell_inv` form on `LatticeCone T`)**
(`integrality_lattice.tex`, Theorem INT-6 `int:int-spin`, Proposition INT-S `int:shell-inv`):
given a positive measure `ν0` on `LatticeCone T` with diagonal Laplace finiteness, crossing
target `c_target`, reserve domination `c_δ a^{-42} ρ ≤ ν0` (`int:lat-reserve`), the
AM--GM reserve floor on `ρ` (`int:amgm-floor`), and the counting bound (`int:counting`),
for `a ≥ int6FullAThreshold c5 cδ` and `T ≥ (3 / 10) a`, `ShellSetup.shell_inv` produces
shell-by-shell finite positive integer-weighted atomic measures `σ : ℕ → Measure (LatticeCone T)`
whose sum `ν_ℤ = Measure.sum σ` is locally finite on `LatticeCone T`, satisfies the envelope
bounds and integrability for all `β_L, β_R > 0`, and satisfies all `PSL(2, ℤ)` crossing
equations `∫ X_{β_L, β_R} dν_ℤ = c_target β_L β_R`. -/
theorem int6_conditional_shell_inv {a T c5 cδ : ℝ}
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (ha_thr : int6FullAThreshold c5 cδ ≤ a)
    (hTa : (3 / 10 : ℝ) * a ≤ T)
    (c_target : ℝ → ℝ → ℝ)
    (ρ ν0 : Measure (LatticeCone T))
    (hν0_lap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun x : LatticeCone T => Real.exp (-2 * π * β * x.1.1)) ν0)
    (hν0_K : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂ν0 = c_target βL βR)
    (hres : ENNReal.ofReal (cδ * a ^ (-42 : ℝ)) • ρ ≤ ν0)
    (hρ_floor : ∀ J : ℤ,
      ((omegaMeasure J).restrict (Set.Ioi T)).withDensity
        (fun E => ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (int6Kappa * Real.sqrt (a * E)))) ≤ rowMeasure ρ J)
    (hcount : ∀ B : ℝ, T ≤ B →
      ν0.real {x : LatticeCone T | x.1.1 ≤ B} ≤
        2 * Real.sqrt B * Real.exp (6 * π * a + 4 * π * Real.sqrt (a * B))) :
    ∃ σ : ℕ → Measure (LatticeCone T),
      (∀ j, ShellSetup.IsIntAtomicOn (closure (latticeΩ T (j + 2)) \ latticeΩ T j) (σ j)) ∧
      (∀ K : Set (LatticeCone T), IsCompact K → Measure.sum σ K < ∞) ∧
      (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
        ∫⁻ x, ENNReal.ofReal (latticeEnv βL βR x) ∂Measure.sum σ ≤
          ENNReal.ofReal (9 / 4 * Real.exp (2 * π * (βL + βR))) *
            ∫⁻ x, ENNReal.ofReal (latticeEnv βL βR x) ∂ν0) ∧
      (∀ {βL βR : ℝ}, 0 < βL → 0 < βR → Integrable (latticeEnv βL βR) (Measure.sum σ)) ∧
      (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
        ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂Measure.sum σ =
          c_target βL βR) := by
  have ha_fl : int6AFloorThreshold c5 cδ ≤ a :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ha_thr)
  have ha1 : 1 ≤ a := by
    have : 14 ≤ a := le_trans (le_max_left _ _) ha_fl
    linarith
  have hcδ_le : cδ ≤ a := le_trans (le_max_right _ _) ha_thr
  let S := int6ShellSetup ha1 hcδ hcδ_le c_target ρ ν0 hν0_lap hν0_K hres
  have : SigmaFinite S.ν0 := sigmaFinite_of_diag_laplace hν0_lap
  obtain ⟨σ, hatom, hcomp, henv, hint, hcross⟩ :=
    S.shell_inv (fun j Sg lam hInv =>
      int6_shell_cell_step hc5 hcδ ha_thr hTa c_target ρ ν0 hν0_lap hν0_K hres hρ_floor hcount
        j Sg lam hInv)
  exact ⟨σ, hatom, hcomp,
    fun {βL βR} hL hR => henv ⟨(βL, βR), hL, hR⟩,
    fun {βL βR} hL hR => hint ⟨(βL, βR), hL, hR⟩,
    fun {βL βR} hL hR => hcross ⟨(βL, βR), hL, hR⟩⟩

/-- Map `(E, J) ∈ LatticeCone T` to chiral weights `(t_L, t_R) = ((E + J)/2, (E - J)/2) ∈ ℝ × ℝ`. -/
noncomputable def toChiralCone (T : ℝ) : LatticeCone T → ℝ × ℝ :=
  fun x => toChiral x.1

lemma continuous_toChiralCone (T : ℝ) : Continuous (toChiralCone T) :=
  continuous_toChiral.comp continuous_subtype_val

lemma measurable_toChiralCone (T : ℝ) : Measurable (toChiralCone T) :=
  (continuous_toChiralCone T).measurable

lemma toChiralCone_mem_integerSpinCone {T : ℝ} (x : LatticeCone T) :
    toChiralCone T x ∈ Spin.integerSpinCone T := by
  refine ⟨⟨(toChiral_nonneg x).1, (toChiral_nonneg x).2, ?_⟩, x.1.2, toChiral_sub x.1⟩
  unfold toChiralCone
  rw [toChiral_sum x.1]
  exact x.2.2

lemma integerSpinCone_eq_spinConeSlice (T : ℝ) :
    Spin.integerSpinCone T = Spin.spinConeSlice (Spin.integerSpinCone 0) T := by
  ext p
  simp only [Spin.integerSpinCone, Spin.spinConeSlice, Spin.liouvilleCone,
    Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hJ⟩
    exact ⟨⟨⟨h1, h2, by linarith⟩, hJ⟩, h3⟩
  · rintro ⟨⟨⟨h1, h2, _⟩, hJ⟩, h3⟩
    exact ⟨⟨h1, h2, h3⟩, hJ⟩

lemma measurableSet_integerSpinCone (T : ℝ) : MeasurableSet (Spin.integerSpinCone T) := by
  have heq : Spin.integerSpinCone T =
      Spin.liouvilleCone T ∩ ⋃ J : ℤ, {p : ℝ × ℝ | p.1 - p.2 = (J : ℝ)} := by
    ext p
    simp [Spin.integerSpinCone, Set.mem_iUnion]
  rw [heq]
  have hliouv : IsClosed (Spin.liouvilleCone T) := by
    have h : Spin.liouvilleCone T = {p : ℝ × ℝ | 0 ≤ p.1} ∩
        ({p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | T ≤ p.1 + p.2}) := by
      ext p; simp [Spin.liouvilleCone]
    rw [h]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_const (continuous_fst.add continuous_snd)))
  refine hliouv.measurableSet.inter (MeasurableSet.iUnion fun J => ?_)
  exact (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet

/-- Pushing a shell-by-shell integer-atomic sequence on `LatticeCone T` forward along
`toChiralCone T` produces a locally finite integer-counting measure (`IsIntegerCounting`) on
`ℝ × ℝ` supported in `Spin.integerSpinCone T`, together with its explicit shell-atom
presentation for symmetrisation. -/
lemma pushforward_shell_atoms_isIntegerCounting {T : ℝ} {σ : ℕ → Measure (LatticeCone T)}
    (hatom : ∀ j, ShellSetup.IsIntAtomicOn (closure (latticeΩ T (j + 2)) \ latticeΩ T j) (σ j)) :
    let νZ : Measure (ℝ × ℝ) := (Measure.sum σ).map (toChiralCone T)
    IsIntegerCounting νZ ∧
    νZ (Spin.integerSpinCone T)ᶜ = 0 ∧
    (∃ (ι : ℕ → Type) (_ : ∀ j, Fintype (ι j)) (x : ∀ j, ι j → ℝ × ℝ) (d : ∀ j, ι j → ℕ),
      (∀ j i, 1 ≤ d j i) ∧ νZ = Measure.sum (fun j => Spin.atomMeasure (x j) (d j))) := by
  classical
  intro νZ
  have hatom' := hatom
  choose ι hfin x_c d hxd hσ_eq using hatom'
  let _ := hfin
  let x : ∀ j, ι j → ℝ × ℝ := fun j i => toChiralCone T (x_c j i)
  have hνZ_eq : νZ = Measure.sum (fun j => Spin.atomMeasure (x j) (d j)) := by
    dsimp [νZ]
    rw [Measure.map_sum (measurable_toChiralCone T).aemeasurable]
    congr 1
    funext j
    rw [hσ_eq j]
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply (measurable_toChiralCone T) hA, Spin.atomMeasure_apply _ _ hA]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ ((measurable_toChiralCone T) hA)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  -- Every compact set `K ⊆ ℝ × ℝ` has bounded `p.1 + p.2`, so its preimage lies inside `latticeΩ T N`.
  have hloc : ∀ K : Set (ℝ × ℝ), IsCompact K → νZ K < ∞ := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · have hsum_comp : IsCompact ((fun p : ℝ × ℝ => p.1 + p.2) '' K) :=
        hK.image (continuous_fst.add continuous_snd)
      obtain ⟨R, hR⟩ := hsum_comp.bddAbove
      obtain ⟨N, hN⟩ := exists_nat_gt (R - T)
      have hsub : (toChiralCone T) ⁻¹' K ⊆ latticeΩ T N := by
        intro y hy
        have hmem : (toChiralCone T y).1 + (toChiralCone T y).2 ∈
            (fun p : ℝ × ℝ => p.1 + p.2) '' K := ⟨toChiralCone T y, hy, rfl⟩
        have hleR : y.1.1 ≤ R := by
          have := hR hmem
          rwa [toChiralCone, toChiral_sum y.1] at this
        change y.1.1 < T + (N : ℝ)
        linarith
      have hΩ_fin : Measure.sum σ (latticeΩ T N) < ∞ := by
        rw [Measure.sum_apply _ (measurableSet_latticeΩ T N)]
        have hz : ∀ j, N ≤ j → σ j (latticeΩ T N) = 0 := fun j hj =>
          (hatom j).measure_eq_zero (measurableSet_latticeΩ T N)
            (Set.disjoint_left.2 fun y hy hy' => hy'.2 (latticeΩ_mono T hj hy))
        rw [tsum_eq_sum (s := Finset.range N) fun j hj => hz j (by simpa using hj)]
        refine ENNReal.sum_lt_top.2 fun j _ => ?_
        have := (hatom j).isFiniteMeasure
        exact measure_lt_top _ _
      rw [show νZ K = Measure.sum σ ((toChiralCone T) ⁻¹' K) from
        Measure.map_apply (measurable_toChiralCone T) hK.isClosed.measurableSet]
      exact lt_of_le_of_lt (measure_mono hsub) hΩ_fin
  have hIC : IsIntegerCounting νZ := by
    rw [hνZ_eq]
    exact Spin.isIntegerCounting_tsum_atoms x d (fun j i => (hxd j i).1)
      (fun K hK => by rw [← hνZ_eq]; exact hloc K hK)
  have hsupp : νZ (Spin.integerSpinCone T)ᶜ = 0 := by
    rw [show νZ (Spin.integerSpinCone T)ᶜ =
        Measure.sum σ ((toChiralCone T) ⁻¹' (Spin.integerSpinCone T)ᶜ) from
      Measure.map_apply (measurable_toChiralCone T) (measurableSet_integerSpinCone T).compl]
    have hemp : (toChiralCone T) ⁻¹' (Spin.integerSpinCone T)ᶜ = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y hy => hy (toChiralCone_mem_integerSpinCone y)
    rw [hemp, measure_empty]
  exact ⟨hIC, hsupp, ι, hfin, x, d, fun j i => (hxd j i).1, hνZ_eq⟩

/-- **Conditional Theorem INT-6 (explicit integer-counting spectrum on `Ω_0^ℤ(T) ⊆ ℝ × ℝ`)**
(`integrality_lattice.tex`, Theorem INT-6 `int:int-spin`, Proposition INT-S `int:shell-inv`):
under the `int:lat-reserve` domination `c_δ a^{-42} ρ ≤ ν0`, the `int:amgm-floor` reserve floor
on `ρ`, and the `int:counting` bound on `ν0`, for `a ≥ int6FullAThreshold c5 cδ` and
`T ≥ (3 / 10) a`, there exists a locally finite positive integer-weighted atomic measure
`ν_ℤ` on `ℝ × ℝ` (`IsIntegerCounting ν_ℤ`) supported in `Spin.integerSpinCone T = Ω_0^ℤ(T)`,
with finite joint Laplace transforms obeying the `(9/4) exp(2π (β_L + β_R))` envelope bound
and satisfying every `PSL(2, ℤ)` crossing equation `∫ X_{β_L, β_R} dν_ℤ = c_target β_L β_R`. -/
theorem int6_conditional_assembly {a T c5 cδ : ℝ}
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (ha_thr : int6FullAThreshold c5 cδ ≤ a)
    (hTa : (3 / 10 : ℝ) * a ≤ T)
    (c_target : ℝ → ℝ → ℝ)
    (ρ ν0 : Measure (LatticeCone T))
    (hν0_lap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun x : LatticeCone T => Real.exp (-2 * π * β * x.1.1)) ν0)
    (hν0_K : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂ν0 = c_target βL βR)
    (hres : ENNReal.ofReal (cδ * a ^ (-42 : ℝ)) • ρ ≤ ν0)
    (hρ_floor : ∀ J : ℤ,
      ((omegaMeasure J).restrict (Set.Ioi T)).withDensity
        (fun E => ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (int6Kappa * Real.sqrt (a * E)))) ≤ rowMeasure ρ J)
    (hcount : ∀ B : ℝ, T ≤ B →
      ν0.real {x : LatticeCone T | x.1.1 ≤ B} ≤
        2 * Real.sqrt B * Real.exp (6 * π * a + 4 * π * Real.sqrt (a * B))) :
    ∃ νZ : Measure (ℝ × ℝ),
      IsIntegerCounting νZ ∧
      νZ (Spin.integerSpinCone T)ᶜ = 0 ∧
      (∃ (ι : ℕ → Type) (_ : ∀ j, Fintype (ι j)) (x : ∀ j, ι j → ℝ × ℝ) (d : ∀ j, ι j → ℕ),
        (∀ j i, 1 ≤ d j i) ∧ νZ = Measure.sum (fun j => Spin.atomMeasure (x j) (d j))) ∧
      (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
        Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2))) νZ) ∧
      (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-2 * π * (βL * p.1 + βR * p.2))) ∂νZ ≤
          ENNReal.ofReal (9 / 4 * Real.exp (2 * π * (βL + βR))) *
            ∫⁻ x, ENNReal.ofReal (latticeEnv βL βR x) ∂ν0) ∧
      (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
        ∫ p : ℝ × ℝ, Spin.spinThermalX βL βR p.1 p.2 ∂νZ = c_target βL βR) := by
  obtain ⟨σ, hatom, _, henv, hint, hcross⟩ :=
    int6_conditional_shell_inv hc5 hcδ ha_thr hTa c_target ρ ν0 hν0_lap hν0_K hres hρ_floor hcount
  obtain ⟨hIC, hsupp, hdecomp⟩ := pushforward_shell_atoms_isIntegerCounting hatom
  refine ⟨(Measure.sum σ).map (toChiralCone T), hIC, hsupp, hdecomp, ?_, ?_, ?_⟩
  · intro βL βR hL hR
    have hcont : Continuous (fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2))) := by
      fun_prop
    rw [integrable_map_measure hcont.aestronglyMeasurable (measurable_toChiralCone T).aemeasurable]
    exact hint hL hR
  · intro βL βR hL hR
    have hmeas : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp (-2 * π * (βL * p.1 + βR * p.2)))) := by
      fun_prop
    rw [lintegral_map hmeas (measurable_toChiralCone T)]
    exact henv hL hR
  · intro βL βR hL hR
    have hcont : Continuous (fun p : ℝ × ℝ => Spin.spinThermalX βL βR p.1 p.2) := by
      unfold Spin.spinThermalX; fun_prop
    rw [integral_map (measurable_toChiralCone T).aemeasurable hcont.aestronglyMeasurable]
    exact hcross hL hR

/-! ## Section 4: Virasoro counting bound (`int:counting`), Virasoro INT-6, and swap-invariant corollary -/

/-- **Virasoro counting bound on `LatticeCone T` (`int:counting`, `integrality_lattice.tex`,
line 185)**: for any `a ≥ 1`, `T ≥ 1`, and positive measure `ν0` on `LatticeCone T` satisfying
the diagonal Virasoro crossing equation `∫ X_{β,β} dν0 = -X_{β,β,vac}(a)` (`β > 0`),
`ν0.real {E ≤ R} ≤ 2 √R exp(6 π a + 4 π √(a R))` for every `R ≥ 1`.

This proves the exact constant-`2` Virasoro counting bound directly from positivity of the
Virasoro vacuum `0 < v(β) ≤ exp(2π a β)`, closing the `int:counting` input for Virasoro
automatically. -/
theorem lattice_virasoro_counting_bound {a T : ℝ} (ha : 1 ≤ a) (hT : 1 ≤ T)
    (ν0 : Measure (LatticeCone T))
    (hν0_lap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun x : LatticeCone T => Real.exp (-2 * π * β * x.1.1)) ν0)
    (hν0_diag : ∀ {β : ℝ}, 0 < β →
      ∫ x, Spin.spinThermalX β β (toChiral x.1).1 (toChiral x.1).2 ∂ν0 =
        -Spin.spinThermalXVac a β β) :
    ∀ R : ℝ, 1 ≤ R →
      ν0.real {x : LatticeCone T | x.1.1 ≤ R} ≤
        2 * Real.sqrt R * Real.exp (6 * π * a + 4 * π * Real.sqrt (a * R)) := by
  let Z : ℝ → ℝ := fun β => ∫ x, Real.exp (-2 * π * β * x.1.1) ∂ν0
  have hvac_bounds : ∀ {β : ℝ}, 0 < β →
      0 < Spin.spinVacuumV a β β ∧ Spin.spinVacuumV a β β ≤ Real.exp (2 * π * a * β) := by
    intro β hβ
    unfold Spin.spinVacuumV Spin.spinVacuumQ
    have hexp_lt : Real.exp (-2 * π * β) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hfac_pos : 0 < 1 - Real.exp (-2 * π * β) := by linarith
    have hfac_le : 1 - Real.exp (-2 * π * β) ≤ 1 := by linarith [Real.exp_pos (-2 * π * β)]
    have hq_pos : 0 < Real.exp (π * a * β) * (1 - Real.exp (-2 * π * β)) :=
      mul_pos (Real.exp_pos _) hfac_pos
    have hq_le : Real.exp (π * a * β) * (1 - Real.exp (-2 * π * β)) ≤ Real.exp (π * a * β) :=
      mul_le_of_le_one_right (Real.exp_pos _).le hfac_le
    refine ⟨mul_pos hq_pos hq_pos, ?_⟩
    calc (Real.exp (π * a * β) * (1 - Real.exp (-2 * π * β))) *
          (Real.exp (π * a * β) * (1 - Real.exp (-2 * π * β)))
        ≤ Real.exp (π * a * β) * Real.exp (π * a * β) :=
          mul_le_mul hq_le hq_le hq_pos.le (Real.exp_pos _).le
      _ = Real.exp (2 * π * a * β) := by rw [← Real.exp_add]; congr 1; ring
  have hpow_diag : ∀ {β : ℝ}, 0 < β → (β * β) ^ (-(1 / 2 : ℝ)) = β⁻¹ := by
    intro β hβ
    rw [← sq, ← Real.rpow_two, ← Real.rpow_mul hβ.le,
      show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hcross_Z : ∀ {β : ℝ}, 0 < β →
      Z β - β⁻¹ * Z β⁻¹ = β⁻¹ * Spin.spinVacuumV a β⁻¹ β⁻¹ - Spin.spinVacuumV a β β := by
    intro β hβ
    have hfun : (fun x : LatticeCone T =>
          Spin.spinThermalX β β (toChiral x.1).1 (toChiral x.1).2) =
        fun x : LatticeCone T =>
          Real.exp (-2 * π * β * x.1.1) - β⁻¹ * Real.exp (-2 * π * β⁻¹ * x.1.1) := by
      ext x
      unfold Spin.spinThermalX
      rw [hpow_diag hβ]
      have hsum := toChiral_sum x.1
      have h1 : β * (toChiral x.1).1 + β * (toChiral x.1).2 = β * x.1.1 := by
        rw [← mul_add, hsum]
      have h2 : (toChiral x.1).1 / β + (toChiral x.1).2 / β = β⁻¹ * x.1.1 := by
        rw [← add_div, hsum, div_eq_inv_mul]
      rw [h1, h2]
      have he1 : -2 * π * (β * x.1.1) = -2 * π * β * x.1.1 := by ring
      have he2 : -2 * π * (β⁻¹ * x.1.1) = -2 * π * β⁻¹ * x.1.1 := by ring
      rw [he1, he2]
    have hcr := hν0_diag hβ
    rw [hfun, integral_sub (hν0_lap hβ) ((hν0_lap (inv_pos.mpr hβ)).const_mul _),
      integral_const_mul] at hcr
    unfold Spin.spinThermalXVac at hcr
    rw [hpow_diag hβ] at hcr
    dsimp [Z]
    linarith
  have hZ_mono : ∀ {β₁ β₂ : ℝ}, 0 < β₁ → β₁ ≤ β₂ → Z β₂ ≤ Z β₁ := by
    intro β₁ β₂ hβ₁ hble
    refine integral_mono (hν0_lap (hβ₁.trans_le hble)) (hν0_lap hβ₁) fun x => ?_
    apply Real.exp_le_exp.mpr
    have hx0 : 0 ≤ x.1.1 := by linarith [x.2.2]
    have hmul : 2 * π * β₁ * x.1.1 ≤ 2 * π * β₂ * x.1.1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hble (by positivity)) hx0
    linarith
  -- Step 1: Bound `Z 1 ≤ exp(4 π a)` using `β = 1 / 2`.
  have hZ1_le : Z 1 ≤ Real.exp (4 * π * a) := by
    have hZ_half_lb : Real.exp (π * T) * Z 1 ≤ Z (1 / 2) := by
      calc Real.exp (π * T) * Z 1
          = ∫ x, Real.exp (π * T) * Real.exp (-2 * π * 1 * x.1.1) ∂ν0 :=
            (integral_const_mul _ _).symm
        _ ≤ Z (1 / 2) :=
            integral_mono ((hν0_lap one_pos).const_mul _) (hν0_lap (by norm_num)) fun x => by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              nlinarith [x.2.2, Real.pi_pos]
    have hZ_two_ub : Z 2 ≤ Real.exp (-2 * π * T) * Z 1 := by
      calc Z 2 ≤ ∫ x, Real.exp (-2 * π * T) * Real.exp (-2 * π * 1 * x.1.1) ∂ν0 :=
            integral_mono (hν0_lap two_pos) ((hν0_lap one_pos).const_mul _) fun x => by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              nlinarith [x.2.2, Real.pi_pos]
        _ = Real.exp (-2 * π * T) * Z 1 := integral_const_mul _ _
    have hcr := hcross_Z (β := 1 / 2) (by norm_num)
    have hinv2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [hinv2] at hcr
    have hv2 := (hvac_bounds two_pos).2
    have hvh := (hvac_bounds (by norm_num : (0 : ℝ) < 1 / 2)).1
    have hv2' : Spin.spinVacuumV a 2 2 ≤ Real.exp (4 * π * a) := by
      rwa [show 2 * π * a * 2 = 4 * π * a by ring] at hv2
    have hZ1_nn : 0 ≤ Z 1 := integral_nonneg fun _ => (Real.exp_pos _).le
    have hgap : (2 : ℝ) ≤ Real.exp (π * T) - 2 * Real.exp (-2 * π * T) := by
      have hpiT : 3 ≤ π * T := by nlinarith [Real.pi_gt_three]
      have hexp3 : (4 : ℝ) ≤ Real.exp (π * T) := by
        have h1 := Real.add_one_le_exp (π * T)
        linarith
      have hneg : Real.exp (-2 * π * T) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      linarith
    have hineq : 2 * Z 1 ≤ 2 * Real.exp (4 * π * a) := by
      calc 2 * Z 1
          ≤ (Real.exp (π * T) - 2 * Real.exp (-2 * π * T)) * Z 1 :=
            mul_le_mul_of_nonneg_right hgap hZ1_nn
        _ = Real.exp (π * T) * Z 1 - 2 * (Real.exp (-2 * π * T) * Z 1) := by ring
        _ ≤ Z (1 / 2) - 2 * Z 2 := by linarith
        _ = 2 * Spin.spinVacuumV a 2 2 - Spin.spinVacuumV a (1 / 2) (1 / 2) := hcr
        _ ≤ 2 * Real.exp (4 * π * a) := by linarith
    linarith
  -- Step 2: Markov inequality `ν0.real {E ≤ R} ≤ exp(2 π β R) * Z β` for any `β > 0`.
  have hmarkov : ∀ (R β : ℝ), 0 < β →
      ν0.real {x : LatticeCone T | x.1.1 ≤ R} ≤ Real.exp (2 * π * β * R) * Z β := by
    intro R β hβ
    set A : Set (LatticeCone T) := {x : LatticeCone T | x.1.1 ≤ R}
    have hAm : MeasurableSet A := measurableSet_le (measurable_energy T) measurable_const
    have hAfin : ν0 A < ∞ := measure_Iic_lt_top_of_diag_laplace hν0_lap R
    have h1 : Real.exp (-2 * π * β * R) * ν0.real A ≤ Z β := by
      calc Real.exp (-2 * π * β * R) * ν0.real A
          = ∫ _ in A, Real.exp (-2 * π * β * R) ∂ν0 := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in A, Real.exp (-2 * π * β * x.1.1) ∂ν0 := by
            refine setIntegral_mono_on (integrableOn_const hAfin.ne) (hν0_lap hβ).integrableOn hAm
              fun x hx => Real.exp_le_exp.mpr ?_
            have hxR : x.1.1 ≤ R := hx
            have hmul : 2 * π * β * x.1.1 ≤ 2 * π * β * R :=
              mul_le_mul_of_nonneg_left hxR (by positivity)
            linarith
        _ ≤ Z β := setIntegral_le_integral (hν0_lap hβ)
            (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * π * β * R)).le
    have hcancel : Real.exp (2 * π * β * R) * (Real.exp (-2 * π * β * R) * ν0.real A) = ν0.real A := by
      rw [← mul_assoc, ← Real.exp_add, show 2 * π * β * R + -2 * π * β * R = 0 by ring,
        Real.exp_zero, one_mul]
    linarith
  -- Step 3: Optimize `β = min 1 √(a / R)`.
  intro R hR
  have hR_pos : 0 < R := by linarith
  have ha_pos : 0 < a := by linarith
  have hsqrtR_ge1 : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR
  by_cases hRa : R < a
  · -- Take `β = 1`.
    have h1 := hmarkov R 1 one_pos
    rw [mul_one] at h1
    have h2 : Real.exp (2 * π * R) * Z 1 ≤ Real.exp (6 * π * a) := by
      calc Real.exp (2 * π * R) * Z 1
          ≤ Real.exp (2 * π * a) * Real.exp (4 * π * a) :=
            mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) hZ1_le
              (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (6 * π * a) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (6 * π * a) ≤
        2 * Real.sqrt R * Real.exp (6 * π * a + 4 * π * Real.sqrt (a * R)) := by
      have hexp : Real.exp (6 * π * a) ≤ Real.exp (6 * π * a + 4 * π * Real.sqrt (a * R)) :=
        Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ 4 * π * Real.sqrt (a * R) by positivity])
      nlinarith [Real.exp_pos (6 * π * a + 4 * π * Real.sqrt (a * R))]
    exact h1.trans (h2.trans h3)
  · -- `a ≤ R`: take `β = √(a / R) ∈ (0, 1]`.
    have haR : a ≤ R := not_lt.mp hRa
    set β : ℝ := Real.sqrt (a / R) with hβ_def
    have hβ_pos : 0 < β := Real.sqrt_pos.mpr (div_pos ha_pos hR_pos)
    have hβ_le1 : β ≤ 1 := by
      rw [hβ_def, Real.sqrt_le_one]
      exact (div_le_one hR_pos).mpr haR
    have h1_le_inv : 1 ≤ β⁻¹ := (one_le_inv₀ hβ_pos).mpr hβ_le1
    have hβinv_eq : β⁻¹ = Real.sqrt (R / a) := by
      rw [hβ_def, ← Real.sqrt_inv, inv_div]
    have hβinv_le : β⁻¹ ≤ Real.sqrt R := by
      rw [hβinv_eq]
      exact Real.sqrt_le_sqrt (div_le_self hR_pos.le ha)
    have hβR : β * R = Real.sqrt (a * R) := by
      rw [hβ_def, Real.sqrt_div ha_pos.le, div_mul_eq_mul_div,
        show Real.sqrt a * R = Real.sqrt a * (Real.sqrt R * Real.sqrt R) by
          rw [Real.mul_self_sqrt hR_pos.le],
        mul_div_assoc, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hR_pos).ne',
        ← Real.sqrt_mul ha_pos.le]
    have haβinv : a * β⁻¹ = Real.sqrt (a * R) := by
      rw [hβinv_eq, Real.sqrt_div hR_pos.le, ← mul_div_assoc,
        show a * Real.sqrt R = Real.sqrt a * Real.sqrt R * Real.sqrt a by
          rw [mul_right_comm, Real.mul_self_sqrt ha_pos.le],
        mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr ha_pos).ne',
        ← Real.sqrt_mul ha_pos.le]
    have hcr := hcross_Z hβ_pos
    have hZinv : Z β⁻¹ ≤ Real.exp (4 * π * a) := (hZ_mono one_pos h1_le_inv).trans hZ1_le
    have hvinv : Spin.spinVacuumV a β⁻¹ β⁻¹ ≤ Real.exp (2 * π * Real.sqrt (a * R)) := by
      have h := (hvac_bounds (inv_pos.mpr hβ_pos)).2
      rwa [show 2 * π * a * β⁻¹ = 2 * π * (a * β⁻¹) by ring, haβinv] at h
    have hv_pos : 0 < Spin.spinVacuumV a β β := (hvac_bounds hβ_pos).1
    have hZβ : Z β ≤ Real.sqrt R * (Real.exp (4 * π * a) + Real.exp (2 * π * Real.sqrt (a * R))) := by
      have h1 : Z β ≤ β⁻¹ * (Z β⁻¹ + Spin.spinVacuumV a β⁻¹ β⁻¹) := by linarith
      calc Z β ≤ β⁻¹ * (Z β⁻¹ + Spin.spinVacuumV a β⁻¹ β⁻¹) := h1
        _ ≤ Real.sqrt R * (Real.exp (4 * π * a) + Real.exp (2 * π * Real.sqrt (a * R))) :=
            mul_le_mul hβinv_le (add_le_add hZinv hvinv)
              (add_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)
                (hvac_bounds (inv_pos.mpr hβ_pos)).1.le)
              (Real.sqrt_nonneg R)
    have hm := hmarkov R β hβ_pos
    have h2piβR : 2 * π * β * R = 2 * π * Real.sqrt (a * R) := by
      rw [mul_assoc, hβR]
    rw [h2piβR] at hm
    have hexp1 : Real.exp (2 * π * Real.sqrt (a * R)) * Real.exp (4 * π * a) ≤
        Real.exp (6 * π * a + 4 * π * Real.sqrt (a * R)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, Real.sqrt_nonneg (a * R)])
    have hexp2 : Real.exp (2 * π * Real.sqrt (a * R)) * Real.exp (2 * π * Real.sqrt (a * R)) ≤
        Real.exp (6 * π * a + 4 * π * Real.sqrt (a * R)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    calc ν0.real {x : LatticeCone T | x.1.1 ≤ R}
        ≤ Real.exp (2 * π * Real.sqrt (a * R)) * Z β := hm
      _ ≤ Real.exp (2 * π * Real.sqrt (a * R)) *
            (Real.sqrt R * (Real.exp (4 * π * a) + Real.exp (2 * π * Real.sqrt (a * R)))) :=
          mul_le_mul_of_nonneg_left hZβ (Real.exp_pos _).le
      _ = Real.sqrt R * (Real.exp (2 * π * Real.sqrt (a * R)) * Real.exp (4 * π * a) +
            Real.exp (2 * π * Real.sqrt (a * R)) * Real.exp (2 * π * Real.sqrt (a * R))) := by
          ring
      _ ≤ Real.sqrt R * (Real.exp (6 * π * a + 4 * π * Real.sqrt (a * R)) +
            Real.exp (6 * π * a + 4 * π * Real.sqrt (a * R))) :=
          mul_le_mul_of_nonneg_left (add_le_add hexp1 hexp2) (Real.sqrt_nonneg R)
      _ = 2 * Real.sqrt R * Real.exp (6 * π * a + 4 * π * Real.sqrt (a * R)) := by ring

/-- **Conditional Theorem INT-6 (Virasoro vacuum form)** (`integrality_lattice.tex`,
Theorem INT-6 `int:int-spin`): given a positive Virasoro crossing measure `ν0` on
`LatticeCone T` carrying the `int:lat-reserve` reserve `c_δ a^{-42} ρ ≤ ν0` and the
`int:amgm-floor` lower bound on `ρ`, for `a ≥ int6FullAThreshold c5 cδ` and `T ≥ (3 / 10) a`
there exists a `Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone T)` which is an integer
counting measure (`IsIntegerCounting meas.ν`, locally finite positive integer degeneracies on
`Ω_0^ℤ(T)`). The counting bound `int:counting` is discharged automatically by
`lattice_virasoro_counting_bound`. -/
theorem int6_conditional_virasoro {a T c5 cδ : ℝ}
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (ha_thr : int6FullAThreshold c5 cδ ≤ a)
    (hTa : (3 / 10 : ℝ) * a ≤ T)
    (ρ ν0 : Measure (LatticeCone T))
    (hν0_lap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun x : LatticeCone T => Real.exp (-2 * π * β * x.1.1)) ν0)
    (hν0_K : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂ν0 =
        -Spin.spinThermalXVac a βL βR)
    (hres : ENNReal.ofReal (cδ * a ^ (-42 : ℝ)) • ρ ≤ ν0)
    (hρ_floor : ∀ J : ℤ,
      ((omegaMeasure J).restrict (Set.Ioi T)).withDensity
        (fun E => ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (int6Kappa * Real.sqrt (a * E)))) ≤ rowMeasure ρ J) :
    ∃ meas : Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone T),
      IsIntegerCounting meas.ν ∧
      (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
        Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2))) meas.ν) := by
  have ha_fl : int6AFloorThreshold c5 cδ ≤ a :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ha_thr)
  have ha14 : 14 ≤ a := le_trans (le_max_left _ _) ha_fl
  have ha1 : 1 ≤ a := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hcount : ∀ B : ℝ, T ≤ B →
      ν0.real {x : LatticeCone T | x.1.1 ≤ B} ≤
        2 * Real.sqrt B * Real.exp (6 * π * a + 4 * π * Real.sqrt (a * B)) :=
    fun B hTB => lattice_virasoro_counting_bound ha1 hT1 ν0 hν0_lap
      (fun {β} hβ => hν0_K hβ hβ) B (hT1.trans hTB)
  obtain ⟨νZ, hIC, hsupp, _, hlap, _, hcross⟩ :=
    int6_conditional_assembly hc5 hcδ ha_thr hTa (fun βL βR => -Spin.spinThermalXVac a βL βR)
      ρ ν0 hν0_lap hν0_K hres hρ_floor hcount
  refine ⟨{
    ν := νZ
    supp := hsupp
    finite_laplace := fun {β} hβ =>
      (hlap hβ hβ).congr (Filter.Eventually.of_forall fun p => by
        show Real.exp (-2 * π * (β * p.1 + β * p.2)) = Real.exp (-2 * π * β * (p.1 + p.2))
        congr 1; ring)
    crossing := hcross
  }, hIC, hlap⟩

private lemma integerSpinCone_swap_iff (T : ℝ) (p : ℝ × ℝ) :
    p.swap ∈ Spin.integerSpinCone T ↔ p ∈ Spin.integerSpinCone T := by
  simp only [Spin.integerSpinCone, Spin.liouvilleCone, Set.mem_ofPred_eq,
    Prod.fst_swap, Prod.snd_swap]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, J, hJ⟩
    exact ⟨⟨h2, h1, by linarith⟩, -J, by push_cast; linarith⟩
  · rintro ⟨⟨h1, h2, h3⟩, J, hJ⟩
    exact ⟨⟨h2, h1, by linarith⟩, -J, by push_cast; linarith⟩

private lemma spinThermalX_swap (βL βR : ℝ) (p : ℝ × ℝ) :
    Spin.spinThermalX βL βR p.2 p.1 = Spin.spinThermalX βR βL p.1 p.2 := by
  unfold Spin.spinThermalX
  ring_nf

private lemma spinThermalXVac_swap (a βL βR : ℝ) :
    Spin.spinThermalXVac a βR βL = Spin.spinThermalXVac a βL βR := by
  unfold Spin.spinThermalXVac Spin.spinVacuumV
  ring_nf

/-- **Swap-invariant conditional Theorem INT-6** (`integrality_lattice.tex`, line 224):
running the conditional INT-6 construction with half the starting measure `(1 / 2) • ν0`,
half the crossing source, and half the reserve coefficient `(c_δ / 2) a^{-42}`, and adding
the spin-flip image under `Prod.swap` (`J ↦ -J`), yields a swap-invariant integer-counting
`PSL(2, ℤ)` crossing spectrum on `Spin.integerSpinCone T = Ω_0^ℤ(T)` (retaining positive
integer weights, including doubled even weights on the fixed row `J = 0`). -/
theorem int6_conditional_virasoro_swap {a T c5 cδ : ℝ}
    (hc5 : 0 < c5) (hcδ : 0 < cδ)
    (ha_thr : int6FullAThreshold c5 (cδ / 2) ≤ a)
    (hTa : (3 / 10 : ℝ) * a ≤ T)
    (ρ ν0 : Measure (LatticeCone T))
    (hν0_lap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun x : LatticeCone T => Real.exp (-2 * π * β * x.1.1)) ν0)
    (hν0_K : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂ν0 =
        -Spin.spinThermalXVac a βL βR)
    (hres : ENNReal.ofReal (cδ * a ^ (-42 : ℝ)) • ρ ≤ ν0)
    (hρ_floor : ∀ J : ℤ,
      ((omegaMeasure J).restrict (Set.Ioi T)).withDensity
        (fun E => ENNReal.ofReal (c5 * a⁻¹ * (1 + E) ^ (-(25 / 14 : ℝ)) *
          Real.exp (int6Kappa * Real.sqrt (a * E)))) ≤ rowMeasure ρ J) :
    ∃ meas : Spin.SpinCrossingMeasureOn a (Spin.integerSpinCone T),
      IsIntegerCounting meas.ν ∧ Spin.IsSwapInvariantMeasure meas.ν ∧
      (∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
        Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2))) meas.ν) := by
  classical
  have hcδ2 : 0 < cδ / 2 := half_pos hcδ
  have ha_fl : int6AFloorThreshold c5 (cδ / 2) ≤ a :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ha_thr)
  have ha14 : 14 ≤ a := le_trans (le_max_left _ _) ha_fl
  have ha1 : 1 ≤ a := by linarith
  have hT1 : 1 ≤ T := by linarith
  set ν0_half : Measure (LatticeCone T) := ENNReal.ofReal (1 / 2 : ℝ) • ν0 with hν0_half_def
  have hν0_half_lap : ∀ {β : ℝ}, 0 < β →
      Integrable (fun x : LatticeCone T => Real.exp (-2 * π * β * x.1.1)) ν0_half :=
    fun {β} hβ => (hν0_lap hβ).smul_measure ENNReal.ofReal_ne_top
  have hν0_half_K : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      ∫ x, Spin.spinThermalX βL βR (toChiral x.1).1 (toChiral x.1).2 ∂ν0_half =
        -(1 / 2 : ℝ) * Spin.spinThermalXVac a βL βR := by
    intro βL βR hL hR
    rw [hν0_half_def, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
      hν0_K hL hR]
    ring
  have hres_half : ENNReal.ofReal ((cδ / 2) * a ^ (-42 : ℝ)) • ρ ≤ ν0_half := by
    have heq : (cδ / 2) * a ^ (-42 : ℝ) = (1 / 2 : ℝ) * (cδ * a ^ (-42 : ℝ)) := by ring
    rw [heq, ENNReal.ofReal_mul (by norm_num), ← smul_smul]
    exact smul_measure_mono _ hres
  have hcount_full := lattice_virasoro_counting_bound ha1 hT1 ν0 hν0_lap
    (fun {β} hβ => hν0_K hβ hβ)
  have hcount_half : ∀ B : ℝ, T ≤ B →
      ν0_half.real {x : LatticeCone T | x.1.1 ≤ B} ≤
        2 * Real.sqrt B * Real.exp (6 * π * a + 4 * π * Real.sqrt (a * B)) := by
    intro B hTB
    have hle : ν0_half.real {x : LatticeCone T | x.1.1 ≤ B} ≤
        ν0.real {x : LatticeCone T | x.1.1 ≤ B} := by
      simp only [ν0_half, Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [ENNReal.toReal_nonneg (a := ν0 {x : LatticeCone T | x.1.1 ≤ B})]
    exact hle.trans (hcount_full B (hT1.trans hTB))
  obtain ⟨μ, hμIC, hμsupp, ⟨ι, hfin, x, d, hd, hμ_eq⟩, hμlap, _, hμcross⟩ :=
    int6_conditional_assembly hc5 hcδ2 ha_thr hTa
      (fun βL βR => -(1 / 2 : ℝ) * Spin.spinThermalXVac a βL βR)
      ρ ν0_half hν0_half_lap hν0_half_K hres_half hρ_floor hcount_half
  let _ := hfin
  -- Symmetrize `ν := μ + μ.map Prod.swap`.
  let ν : Measure (ℝ × ℝ) := μ + μ.map Prod.swap
  have hfin_comp : ∀ K : Set (ℝ × ℝ), IsCompact K → μ K < ∞ := fun K hK => by
    obtain ⟨n, hn⟩ := hμIC.exists_nat hK.isClosed.measurableSet
      (by rw [hK.isClosed.closure_eq]; exact hK)
    rw [hn]
    exact ENNReal.natCast_lt_top n
  have hmap_eq : μ.map Prod.swap = Measure.sum (fun j => Spin.atomMeasure (Prod.swap ∘ x j) (d j)) := by
    rw [hμ_eq, Measure.map_sum measurable_swap.aemeasurable]
    congr 1; funext j
    exact Spin.atomMeasure_map measurable_swap (x j) (d j)
  have hν_eq : ν = Measure.sum (fun j =>
      Spin.atomMeasure (Sum.elim (x j) (Prod.swap ∘ x j)) (Sum.elim (d j) (d j))) := by
    dsimp [ν]
    rw [hmap_eq]
    refine Measure.ext fun A hA => ?_
    rw [add_apply, hμ_eq, Measure.sum_apply _ hA, Measure.sum_apply _ hA,
      Measure.sum_apply _ hA, ← tsum_add]
    refine tsum_congr fun j => ?_
    rw [Spin.atomMeasure_sum_type, add_apply]
  have hIC : IsIntegerCounting ν := by
    rw [hν_eq]
    refine Spin.isIntegerCounting_tsum_atoms _ _ (fun j i => ?_) (fun K hK => ?_)
    · rcases i with i | i <;> simp [hd j i]
    · rw [← hν_eq]
      dsimp [ν]
      rw [add_apply, Measure.map_apply measurable_swap hK.isClosed.measurableSet]
      have hpre : Prod.swap ⁻¹' K = Prod.swap '' K := by
        ext p
        simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hp => ⟨p.swap, hp, Prod.swap_swap p⟩, fun ⟨q, hq, hqp⟩ => hqp ▸ by simpa using hq⟩
      rw [hpre]
      exact ENNReal.add_lt_top.2 ⟨hfin_comp K hK, hfin_comp _ (hK.image continuous_swap)⟩
  have hswap : Spin.IsSwapInvariantMeasure ν := by
    unfold Spin.IsSwapInvariantMeasure
    dsimp [ν]
    rw [Measure.map_add _ _ measurable_swap, Measure.map_map measurable_swap measurable_swap,
      show (Prod.swap ∘ Prod.swap : ℝ × ℝ → ℝ × ℝ) = id from funext Prod.swap_swap,
      Measure.map_id, add_comm]
  have hsupp : ν (Spin.integerSpinCone T)ᶜ = 0 := by
    have hpre : Prod.swap ⁻¹' (Spin.integerSpinCone T)ᶜ = (Spin.integerSpinCone T)ᶜ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_compl_iff]
      exact not_congr (integerSpinCone_swap_iff T p)
    dsimp [ν]
    rw [add_apply, Measure.map_apply measurable_swap (measurableSet_integerSpinCone T).compl,
      hpre, hμsupp, add_zero]
  have hlap : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      Integrable (fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2))) ν := by
    intro βL βR hL hR
    have hcont : Continuous (fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2))) := by
      fun_prop
    refine (hμlap hL hR).add_measure ?_
    rw [integrable_map_measure hcont.aestronglyMeasurable measurable_swap.aemeasurable]
    refine (hμlap hR hL).congr (Filter.Eventually.of_forall fun p => ?_)
    show Real.exp (-2 * π * (βR * p.1 + βL * p.2)) = Real.exp (-2 * π * (βL * p.2 + βR * p.1))
    congr 1; ring
  have hXint_μ : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      Integrable (fun p : ℝ × ℝ => Spin.spinThermalX βL βR p.1 p.2) μ := by
    intro βL βR hL hR
    have h1 := hμlap hL hR
    have h2 := (hμlap (inv_pos.mpr hL) (inv_pos.mpr hR)).const_mul
      ((βL * βR) ^ (-(1 / 2 : ℝ)))
    have hfun : (fun p : ℝ × ℝ => Spin.spinThermalX βL βR p.1 p.2) =
        fun p : ℝ × ℝ => Real.exp (-2 * π * (βL * p.1 + βR * p.2)) -
          (βL * βR) ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * π * (βL⁻¹ * p.1 + βR⁻¹ * p.2)) := by
      ext p; unfold Spin.spinThermalX; congr 2; congr 1; ring
    rw [hfun]
    exact h1.sub h2
  have hcross : ∀ {βL βR : ℝ}, 0 < βL → 0 < βR →
      ∫ p : ℝ × ℝ, Spin.spinThermalX βL βR p.1 p.2 ∂ν = -Spin.spinThermalXVac a βL βR := by
    intro βL βR hL hR
    have hcontX : Continuous (fun p : ℝ × ℝ => Spin.spinThermalX βL βR p.1 p.2) := by
      unfold Spin.spinThermalX; fun_prop
    have hXswap : Integrable (fun p : ℝ × ℝ => Spin.spinThermalX βL βR p.1 p.2) (μ.map Prod.swap) := by
      rw [integrable_map_measure hcontX.aestronglyMeasurable measurable_swap.aemeasurable]
      refine (hXint_μ hR hL).congr (Filter.Eventually.of_forall fun p => ?_)
      exact (spinThermalX_swap βL βR p).symm
    dsimp [ν]
    rw [integral_add_measure (hXint_μ hL hR) hXswap,
      integral_map measurable_swap.aemeasurable hcontX.aestronglyMeasurable]
    have hsw : ∫ p : ℝ × ℝ, Spin.spinThermalX βL βR (Prod.swap p).1 (Prod.swap p).2 ∂μ =
        ∫ p : ℝ × ℝ, Spin.spinThermalX βR βL p.1 p.2 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun p => spinThermalX_swap βL βR p)
    rw [hsw, hμcross hL hR, hμcross hR hL, spinThermalXVac_swap]
    ring
  refine ⟨{
    ν := ν
    supp := hsupp
    finite_laplace := fun {β} hβ =>
      (hlap hβ hβ).congr (Filter.Eventually.of_forall fun p => by
        show Real.exp (-2 * π * (β * p.1 + β * p.2)) = Real.exp (-2 * π * β * (p.1 + p.2))
        congr 1; ring)
    crossing := hcross
  }, hIC, hswap, hlap⟩

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_W0_ge_640_m_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_W0_ge_640_m_sq

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_rescaled_cell_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_rescaled_cell_floor

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6ShellSetup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6ShellSetup

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_shell_cell_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_shell_cell_step

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_conditional_shell_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_conditional_shell_inv

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_conditional_assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_conditional_assembly

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.lattice_virasoro_counting_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.lattice_virasoro_counting_bound

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_conditional_virasoro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_conditional_virasoro

/-- info: 'FormalResearch.ModularBootstrap.Integrality.Lattice.int6_conditional_virasoro_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.Lattice.int6_conditional_virasoro_swap

end FormalResearch.ModularBootstrap.Integrality.Lattice
