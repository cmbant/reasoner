module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZNuTildeIntegral
public import FormalResearch.ModularBootstrap.Spin.SpinZL7Average
public import FormalResearch.ModularBootstrap.Spin.SpinZL8NoCancel

/-!
# SPIN-Z Part L (L11): the 2D-to-1D slice dictionary for Theorem L.8

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, Theorem L.8 (`spinnotes:L8`)
and its proof, together with Lemma L.5 (`spinnotes:L5`, `eq:L28`), Lemma L.6 (`spinnotes:L6`,
`eq:L29`), and the definitions of `\widetilde H_j` (`eq:L32`), `\omega_j = w_j \chi_j`
(`w_0 = 1/2`, `spinnotes:L7`(5)), and the scaled energy variable `\tilde u`
(`E = \kappa_* a - s_a \tilde u`, `eq:L31`).

This module provides the exact bookkeeping dictionary turning 2D integrals of
`nuTildeHn a (spinEvalT Φ) N M` against `nuTildeV a` over regions of the `(t_L, t_R)` plane into
weighted sums over spin slices `j : ℕ` of 1D integrals in `E` and in `\tilde u`, ready for the
`l1`, `neg`, `signed`, and `nontriv` fields of `L8Limit` (`SpinZL8Limit`):

1. **2D-to-1D `nuTildeV` slice disintegration and swap symmetry**:
   - `nuTildeDens_sliceMap_neg`, `nuTildeHn_sliceMap_neg`, `nuTildeHn_sliceMap_nat`;
   - exact `ℤ → ℕ` reduction with `2 * airyW j` (`airyW 0 = 1/2`, `airyW j = 1` for `j > 0`);
   - `setLIntegral_nuTildeV_energy`, `setLIntegral_nuTildeV_energy_spin_le`,
     `setLIntegral_nuTildeV_weighted_spin_le`, `setLIntegral_nuTildeV_energy_spin_gt`,
     `setLIntegral_nuTildeV_lt_eq_box_add_compl` (box `{t < T} ∩ {|t_L - t_R| ≤ J₀, E_lo ≤ t}`
     plus complement matching `SpinZL6Localisation`);
   - `setIntegral_nuTildeV_weighted_spin_le` (signed Bochner integral on `{E ∈ S, |t_L - t_R| ≤ J₀}`).
2. **Airy energy change of variables `E = κ_* a - s_a u`** (`eq:L31`):
   - `intervalIntegral_energy_change`, `integral_energy_change_Icc`, `integral_energy_change_Ico`.
3. **Real-axis identification of `nuTildeHn` with `h8Shift` and `airyHShifted`** (`eq:L26`, `eq:L32`):
   - `airyB_real_eq_sqrt`, `airyHShifted_real_eq` (covering both slit `u ≤ 0` and real lobe
     `0 < u` up to `j ≤ κ_* a - s_a u`), `airyHShifted_real_re`, `norm_airyHShifted_real`,
     `max_neg_airyHShifted_real`, `continuousOn_airyHShifted_real`;
   - `cardySliceRatio` and exact pointwise identities `nuTildeHn_sliceMap_mul_dens_eq`,
     `abs_nuTildeHn_sliceMap_mul_dens_eq`, `max_neg_nuTildeHn_sliceMap_mul_dens_eq`.
4. **Local Cardy density ratio**:
   - `cardySliceRatio_eq` (exact factored form via `nuTildeG_two_mul_sq_eq`),
   - `cardySliceRatio_sub_one_le` (`|ρ - 1| ≤ C (Δ + a^{-2/3}|u| + a^{-1})`),
   - `cardySliceRatio_window_bounds` and `cardySliceRatio_tendsto_one` on the full Airy window
     `j ≤ 2 J_max`, `|u| ≤ K₂ (log a)^{2/3}`.
5. **Exact box dictionary in `\tilde u`-coordinates** (absolute value, negative part, signed):
   - `setLIntegral_nuTildeV_abs_airyHShifted_Icc` / `_Ico`,
   - `setLIntegral_nuTildeV_neg_airyHShifted_Icc` / `_Ico`,
   - `setIntegral_nuTildeV_signed_airyHShifted_Icc`.
6. **Direct `L8Limit` consumer theorems** (taking `spinZ_L5_eqL28` and `SpinZL6Localisation` bounds):
   - `l8_slice_l1_le` (serves `L8Limit.l1`),
   - `l8_slice_neg_le` (serves `L8Limit.neg`),
   - `l8_slice_eqL29_and_nontriv` (serves `eq:L29` and `L8Limit.nontriv`),
   - `l8_slice_signed_le` (serves `L8Limit.signed`).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory Finset
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: Slice symmetry and 2D-to-1D `nuTildeV` disintegration -/

lemma sliceMap_add (J : ℤ) (E : ℝ) : (sliceMap J E).1 + (sliceMap J E).2 = E := by
  unfold sliceMap; ring

lemma sliceMap_sub (J : ℤ) (E : ℝ) : (sliceMap J E).1 - (sliceMap J E).2 = (J : ℝ) := by
  unfold sliceMap; ring

lemma sliceMap_neg (J : ℤ) (E : ℝ) : sliceMap (-J) E = Prod.swap (sliceMap J E) := by
  unfold sliceMap; ext <;> (dsimp; push_cast; ring)

lemma nuTildeDens_swap (a : ℝ) (p : ℝ × ℝ) : nuTildeDens a (Prod.swap p) = nuTildeDens a p := by
  unfold nuTildeDens; simp [mul_comm]

lemma nuTildeDens_sliceMap_neg (a : ℝ) (J : ℤ) (E : ℝ) :
    nuTildeDens a (sliceMap (-J) E) = nuTildeDens a (sliceMap J E) := by
  rw [sliceMap_neg, nuTildeDens_swap]

lemma nuTildeDens_nonneg {a : ℝ} (ha : 2 ≤ a) (p : ℝ × ℝ) : 0 ≤ nuTildeDens a p :=
  mul_nonneg (nuTildeG_nonneg ha p.1) (nuTildeG_nonneg ha p.2)

/-- `nuTildeHn` is even in the integer spin index `J` on every slice `sliceMap J E`. -/
lemma nuTildeHn_sliceMap_neg (a : ℝ) (F : ℝ × ℝ → ℝ) (N M : ℕ) (J : ℤ) (E : ℝ) :
    nuTildeHn a F N M (sliceMap (-J) E) = nuTildeHn a F N M (sliceMap J E) := by
  unfold nuTildeHn
  have hmin : min (sliceMap (-J) E).1 (sliceMap (-J) E).2 =
      min (sliceMap J E).1 (sliceMap J E).2 := by
    rw [sliceMap_neg]; exact min_comm _ _
  have hd1 : (sliceMap (-J) E).1 - (sliceMap (-J) E).2 = ((-J : ℤ) : ℝ) := sliceMap_sub (-J) E
  have hd2 : (sliceMap J E).1 - (sliceMap J E).2 = (J : ℝ) := sliceMap_sub J E
  rw [hmin, hd1, hd2, round_intCast, round_intCast, Int.natAbs_neg]

/-- On a nonnegative spin slice `J = (j : ℤ)`, `nuTildeHn a (spinEvalT Φ) N M` equals
`h8Shift a Φ N M j (√((E - j)/(4 a)))` (`eq:L26`). -/
lemma nuTildeHn_sliceMap_nat (a : ℝ) (Φ : ℝ × ℝ → ℝ) (N M j : ℕ) (E : ℝ) :
    nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) E) =
      h8Shift a Φ N M j (Real.sqrt ((E - (j : ℝ)) / (4 * a))) := by
  rw [nuTildeHn_spinEvalT]
  have hd : (sliceMap (j : ℤ) E).1 - (sliceMap (j : ℤ) E).2 = ((j : ℤ) : ℝ) := sliceMap_sub (j : ℤ) E
  have hmin : min (sliceMap (j : ℤ) E).1 (sliceMap (j : ℤ) E).2 = (E - (j : ℝ)) / 2 := by
    unfold sliceMap
    push_cast
    exact min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [hd, round_intCast, Int.natAbs_natCast, hmin]
  congr 2
  ring

private lemma two_mul_ofReal_airyW_zero : (2 : ENNReal) * ENNReal.ofReal (airyW 0) = 1 := by
  rw [airyW_zero]
  have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma two_mul_ofReal_airyW_pos {j : ℕ} (hj : 0 < j) :
    (2 : ENNReal) * ENNReal.ofReal (airyW j) = 2 := by
  rw [airyW_of_pos hj, ENNReal.ofReal_one, mul_one]

/-- Exact even `ℤ → ℕ` `tsum` reduction in `ENNReal` with half-weight `airyW 0 = 1/2`. -/
lemma ennreal_tsum_int_eq_two_mul_nat (g : ℤ → ENNReal) (hg : ∀ J : ℤ, g (-J) = g J) :
    (∑' J : ℤ, g J) = 2 * ∑' j : ℕ, ENNReal.ofReal (airyW j) * g (j : ℤ) := by
  have hsplit : (∑' J : ℤ, g J) = (∑' n : ℕ, g ((n : ℤ) + 1)) +
      (g 0 + ∑' n : ℕ, g (-1 + -(n : ℤ))) := by
    have h1 := tsum_of_add_one_of_neg_add_one (f := g)
      CompleteLattice.summable CompleteLattice.summable
    simpa [add_comm, add_left_comm, add_assoc] using h1
  have hneg : (∑' n : ℕ, g (-1 + -(n : ℤ))) = ∑' n : ℕ, g ((n : ℤ) + 1) := by
    congr 1; ext n
    have : (-1 + -(n : ℤ)) = -((n : ℤ) + 1) := by ring
    rw [this, hg]
  have hnat : (∑' j : ℕ, ENNReal.ofReal (airyW j) * g (j : ℤ)) =
      ENNReal.ofReal (airyW 0) * g 0 + ∑' n : ℕ, ENNReal.ofReal (airyW (n + 1)) * g ((n + 1 : ℕ) : ℤ) :=
    ennreal_tsum_zero_add (fun j : ℕ => ENNReal.ofReal (airyW j) * g (j : ℤ))
  have hpos : (∑' n : ℕ, ENNReal.ofReal (airyW (n + 1)) * g ((n + 1 : ℕ) : ℤ)) =
      ∑' n : ℕ, g ((n : ℤ) + 1) := by
    congr 1; ext n
    rw [airyW_of_pos (Nat.succ_pos n), ENNReal.ofReal_one, one_mul, Nat.cast_succ]
  rw [hsplit, hneg, hnat, hpos, mul_add, ← mul_assoc, two_mul_ofReal_airyW_zero, one_mul, two_mul]
  ac_rfl

/-- Exact even finite-spin reduction (`|J| ≤ J₀`) in `ENNReal`. -/
lemma ennreal_tsum_int_abs_le_eq_two_mul_range (g : ℤ → ENNReal) (hg : ∀ J : ℤ, g (-J) = g J)
    (J₀ : ℕ) :
    (∑' J : ℤ, if |(J : ℝ)| ≤ (J₀ : ℝ) then g J else 0) =
      2 * ∑ j ∈ Finset.range (J₀ + 1), ENNReal.ofReal (airyW j) * g (j : ℤ) := by
  let h : ℤ → ENNReal := fun J => if |(J : ℝ)| ≤ (J₀ : ℝ) then g J else 0
  have hh_even : ∀ J : ℤ, h (-J) = h J := by
    intro J; dsimp only [h]; push_cast; rw [abs_neg, hg]
  rw [ennreal_tsum_int_eq_two_mul_nat h hh_even]
  congr 1
  rw [tsum_eq_sum (s := Finset.range (J₀ + 1))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ J₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcond : |((j : ℤ) : ℝ)| ≤ (J₀ : ℝ) := by
      push_cast; rw [abs_of_nonneg (Nat.cast_nonneg j)]; exact_mod_cast hjle
    simp only [h, hcond, ↓reduceIte]
  · intro j hj
    have hjgt : J₀ < j := not_le.mp (fun hle => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
    have hcond : ¬ (|((j : ℤ) : ℝ)| ≤ (J₀ : ℝ)) := by
      push_cast; rw [abs_of_nonneg (Nat.cast_nonneg j)]; exact not_le.mpr (by exact_mod_cast hjgt)
    simp only [h, hcond, ↓reduceIte, mul_zero]

/-- Exact even high-spin tail reduction (`|J| > J₀`) in `ENNReal`. -/
lemma ennreal_tsum_int_abs_gt_eq_two_mul_tail (g : ℤ → ENNReal) (hg : ∀ J : ℤ, g (-J) = g J)
    (J₀ : ℕ) :
    (∑' J : ℤ, if (J₀ : ℝ) < |(J : ℝ)| then g J else 0) =
      2 * ∑' k : ℕ, g ((J₀ + 1 + k : ℕ) : ℤ) := by
  let h : ℤ → ENNReal := fun J => if (J₀ : ℝ) < |(J : ℝ)| then g J else 0
  have hh_even : ∀ J : ℤ, h (-J) = h J := by
    intro J; dsimp only [h]; push_cast; rw [abs_neg, hg]
  rw [ennreal_tsum_int_eq_two_mul_nat h hh_even]
  congr 1
  have hshift : ∀ n : ℕ, ∀ u : ℕ → ENNReal,
      (∑' j : ℕ, u j) = (∑ j ∈ Finset.range n, u j) + ∑' k : ℕ, u (k + n) := by
    intro n
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      rw [ennreal_tsum_zero_add u, ih (fun k => u (k + 1)), Finset.sum_range_succ',
        add_comm (∑ k ∈ Finset.range n, u (k + 1)) (u 0), add_assoc]
      simp only [add_assoc]
  rw [hshift (J₀ + 1) (fun j : ℕ => ENNReal.ofReal (airyW j) * h (j : ℤ))]
  have hzero : ∑ j ∈ Finset.range (J₀ + 1), ENNReal.ofReal (airyW j) * h (j : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjle : j ≤ J₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcond : ¬ ((J₀ : ℝ) < |((j : ℤ) : ℝ)|) := by
      push_cast; rw [abs_of_nonneg (Nat.cast_nonneg j)]; exact not_lt.mpr (by exact_mod_cast hjle)
    simp only [h, hcond, ↓reduceIte, mul_zero]
  rw [hzero, zero_add]
  refine tsum_congr fun k => ?_
  have hpos : 0 < k + (J₀ + 1) := by omega
  have hgt : (J₀ : ℝ) < |(((k + (J₀ + 1) : ℕ) : ℤ) : ℝ)| := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    have : (J₀ : ℝ) < (k : ℝ) + ((J₀ : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact this
  rw [airyW_of_pos hpos, ENNReal.ofReal_one, one_mul]
  simp only [h, hgt, ↓reduceIte]
  congr 2; omega

/-- Helper: rewriting `∫⁻ p in A, f p ∂(nuTildeV a)` via `lintegral_nuTildeV`. -/
lemma setLIntegral_nuTildeV (a : ℝ) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    {f : ℝ × ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ p in A, f p ∂(nuTildeV a) =
      ∑' J : ℤ, ∫⁻ E in Ioi |(J : ℝ)| ∩ sliceMap J ⁻¹' A,
        f (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E)) := by
  rw [← lintegral_indicator hA, lintegral_nuTildeV a (hf.indicator hA)]
  refine tsum_congr fun J => ?_
  have hpre : MeasurableSet (sliceMap J ⁻¹' A) := (measurable_sliceMap J) hA
  have hpt : ∀ E : ℝ, A.indicator f (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E)) =
      (sliceMap J ⁻¹' A).indicator
        (fun E => f (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E))) E := by
    intro E
    by_cases hE : sliceMap J E ∈ A
    · have hE' : E ∈ sliceMap J ⁻¹' A := hE
      simp [Set.indicator_of_mem hE, Set.indicator_of_mem hE']
    · have hE' : E ∉ sliceMap J ⁻¹' A := hE
      simp [Set.indicator_of_notMem hE, Set.indicator_of_notMem hE']
  calc ∫⁻ E in Ioi |(J : ℝ)|, A.indicator f (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E))
      = ∫⁻ E in Ioi |(J : ℝ)|, (sliceMap J ⁻¹' A).indicator
          (fun E => f (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E))) E :=
        setLIntegral_congr_fun measurableSet_Ioi fun E _ => hpt E
    _ = ∫⁻ E in (sliceMap J ⁻¹' A) ∩ Ioi |(J : ℝ)|,
          f (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E)) :=
        setLIntegral_indicator hpre _
    _ = ∫⁻ E in Ioi |(J : ℝ)| ∩ sliceMap J ⁻¹' A,
          f (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E)) := by
        rw [Set.inter_comm]

/-- **2D-to-1D `nuTildeV` slice formula on `{t ∈ S}`** (swap-symmetric `f`, full spin sum):
`∫⁻_{t ∈ S} f dν̃_V = 2 ∑'_{j ≥ 0} airyW j ∫⁻_{E ∈ (j, ∞) ∩ S} f(sliceMap j E) nuTildeDens dE`. -/
theorem setLIntegral_nuTildeV_energy (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    {f : ℝ × ℝ → ENNReal} (hf : Measurable f)
    (hsym : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → f (sliceMap (-J) E) = f (sliceMap J E)) :
    ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ S}, f p ∂(nuTildeV a) =
      2 * ∑' j : ℕ, ENNReal.ofReal (airyW j) *
        ∫⁻ E in Ioi (j : ℝ) ∩ S,
          f (sliceMap (j : ℤ) E) * ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E)) := by
  have hA : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ S} :=
    (measurable_fst.add measurable_snd) hS
  rw [setLIntegral_nuTildeV a hA hf]
  have hpre : ∀ J : ℤ, sliceMap J ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ S} = S := fun J => by
    ext E; simp [sliceMap_add]
  simp_rw [hpre]
  set φ : ℤ → ENNReal := fun J =>
    ∫⁻ E in Ioi |(J : ℝ)| ∩ S, f (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E))
  have hφ_even : ∀ J : ℤ, φ (-J) = φ J := by
    intro J
    dsimp only [φ]
    have habs : |((-J : ℤ) : ℝ)| = |(J : ℝ)| := by push_cast; exact abs_neg _
    rw [habs]
    refine setLIntegral_congr_fun (measurableSet_Ioi.inter hS) fun E hE => ?_
    rw [hsym J E hE.1, nuTildeDens_sliceMap_neg]
  rw [ennreal_tsum_int_eq_two_mul_nat φ hφ_even]
  congr 1
  refine tsum_congr fun j => ?_
  simp [φ]

/-- **2D-to-1D `nuTildeV` slice formula on `{t ∈ S ∧ |t_L - t_R| ≤ J₀}`** (weighted by `w : ℕ → ℝ`
with `0 ≤ w j`, swap-symmetric `f`):
`∫⁻_{t ∈ S, |t_L-t_R| ≤ J₀} w(|J|) f dν̃_V = 2 ∑_{j ≤ J₀} (airyW j * w j) ∫⁻_{E ∈ (j,∞) ∩ S} f(sliceMap j E) nuTildeDens dE`. -/
theorem setLIntegral_nuTildeV_weighted_spin_le (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (J₀ : ℕ) {w : ℕ → ℝ} (_hw : ∀ j, 0 ≤ w j)
    {f : ℝ × ℝ → ENNReal} (hf : Measurable f)
    (hsym : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → f (sliceMap (-J) E) = f (sliceMap J E)) :
    ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₀ : ℝ)},
        ENNReal.ofReal (w (round (p.1 - p.2)).natAbs) * f p ∂(nuTildeV a) =
      2 * ∑ j ∈ Finset.range (J₀ + 1), ENNReal.ofReal (airyW j * w j) *
        ∫⁻ E in Ioi (j : ℝ) ∩ S,
          f (sliceMap (j : ℤ) E) * ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E)) := by
  have hA : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₀ : ℝ)} :=
    ((measurable_fst.add measurable_snd) hS).inter
      (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)) measurable_const)
  have hw_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (w (round (p.1 - p.2)).natAbs)) := by
    have hr : Measurable (fun p : ℝ × ℝ => round (p.1 - p.2)) := by
      simp only [round_eq]
      exact Int.measurable_floor.comp ((measurable_fst.sub measurable_snd).add_const _)
    exact (Measurable.of_discrete (f := fun n : ℤ => ENNReal.ofReal (w n.natAbs))).comp hr
  have hmul_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (w (round (p.1 - p.2)).natAbs) * f p) :=
    hw_meas.mul hf
  rw [setLIntegral_nuTildeV a hA hmul_meas]
  set φ : ℤ → ENNReal := fun J =>
    ENNReal.ofReal (w J.natAbs) *
      ∫⁻ E in Ioi |(J : ℝ)| ∩ S, f (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E))
  have hterm : ∀ J : ℤ,
      (∫⁻ E in Ioi |(J : ℝ)| ∩ sliceMap J ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₀ : ℝ)},
        (ENNReal.ofReal (w (round ((sliceMap J E).1 - (sliceMap J E).2)).natAbs) * f (sliceMap J E)) *
          ENNReal.ofReal (nuTildeDens a (sliceMap J E))) =
      if |(J : ℝ)| ≤ (J₀ : ℝ) then φ J else 0 := by
    intro J
    by_cases hJ : |(J : ℝ)| ≤ (J₀ : ℝ)
    · simp only [hJ, ↓reduceIte]
      have hpre : sliceMap J ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₀ : ℝ)} = S := by
        ext E; simp [sliceMap_add, sliceMap_sub, hJ]
      rw [hpre]
      have hcongr : ∀ E : ℝ,
          (ENNReal.ofReal (w (round ((sliceMap J E).1 - (sliceMap J E).2)).natAbs) * f (sliceMap J E)) *
            ENNReal.ofReal (nuTildeDens a (sliceMap J E)) =
          ENNReal.ofReal (w J.natAbs) * (f (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E))) := by
        intro E; rw [sliceMap_sub, round_intCast, mul_assoc]
      simp_rw [hcongr]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    · simp only [hJ, ↓reduceIte]
      have hpre : sliceMap J ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₀ : ℝ)} = ∅ := by
        ext E; simp [sliceMap_sub, hJ]
      rw [hpre, Set.inter_empty, Measure.restrict_empty, lintegral_zero_measure]
  rw [tsum_congr hterm]
  have hφ_even : ∀ J : ℤ, φ (-J) = φ J := by
    intro J
    dsimp only [φ]
    have habs : |((-J : ℤ) : ℝ)| = |(J : ℝ)| := by push_cast; exact abs_neg _
    rw [Int.natAbs_neg, habs]
    congr 1
    refine setLIntegral_congr_fun (measurableSet_Ioi.inter hS) fun E hE => ?_
    rw [hsym J E hE.1, nuTildeDens_sliceMap_neg]
  rw [ennreal_tsum_int_abs_le_eq_two_mul_range φ hφ_even J₀]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have habs : |((j : ℤ) : ℝ)| = (j : ℝ) := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg j)
  dsimp only [φ]
  rw [Int.natAbs_natCast, habs, ← mul_assoc, ENNReal.ofReal_mul (airyW_nonneg j)]

/-- Unweighted special case (`w ≡ 1`) of `setLIntegral_nuTildeV_weighted_spin_le`. -/
theorem setLIntegral_nuTildeV_energy_spin_le (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (J₀ : ℕ) {f : ℝ × ℝ → ENNReal} (hf : Measurable f)
    (hsym : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → f (sliceMap (-J) E) = f (sliceMap J E)) :
    ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₀ : ℝ)}, f p ∂(nuTildeV a) =
      2 * ∑ j ∈ Finset.range (J₀ + 1), ENNReal.ofReal (airyW j) *
        ∫⁻ E in Ioi (j : ℝ) ∩ S,
          f (sliceMap (j : ℤ) E) * ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E)) := by
  have h := setLIntegral_nuTildeV_weighted_spin_le a hS J₀ (w := fun _ => 1) (fun _ => zero_le_one) hf hsym
  simpa using h

/-- **High-spin complement formula** on `{t ∈ S ∧ J₀ < |t_L - t_R|}` (swap-symmetric `f`). -/
theorem setLIntegral_nuTildeV_energy_spin_gt (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (J₀ : ℕ) {f : ℝ × ℝ → ENNReal} (hf : Measurable f)
    (hsym : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → f (sliceMap (-J) E) = f (sliceMap J E)) :
    ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ (J₀ : ℝ) < |p.1 - p.2|}, f p ∂(nuTildeV a) =
      2 * ∑' k : ℕ,
        ∫⁻ E in Ioi ((J₀ + 1 + k : ℕ) : ℝ) ∩ S,
          f (sliceMap ((J₀ + 1 + k : ℕ) : ℤ) E) *
            ENNReal.ofReal (nuTildeDens a (sliceMap ((J₀ + 1 + k : ℕ) : ℤ) E)) := by
  have hA : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ (J₀ : ℝ) < |p.1 - p.2|} :=
    ((measurable_fst.add measurable_snd) hS).inter
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)))
  rw [setLIntegral_nuTildeV a hA hf]
  set φ : ℤ → ENNReal := fun J =>
    ∫⁻ E in Ioi |(J : ℝ)| ∩ S, f (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E))
  have hterm : ∀ J : ℤ,
      (∫⁻ E in Ioi |(J : ℝ)| ∩ sliceMap J ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ (J₀ : ℝ) < |p.1 - p.2|},
        f (sliceMap J E) * ENNReal.ofReal (nuTildeDens a (sliceMap J E))) =
      if (J₀ : ℝ) < |(J : ℝ)| then φ J else 0 := by
    intro J
    by_cases hJ : (J₀ : ℝ) < |(J : ℝ)|
    · simp only [hJ, ↓reduceIte]
      have hpre : sliceMap J ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ (J₀ : ℝ) < |p.1 - p.2|} = S := by
        ext E; simp [sliceMap_add, sliceMap_sub, hJ]
      rw [hpre]
    · simp only [hJ, ↓reduceIte]
      have hpre : sliceMap J ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ (J₀ : ℝ) < |p.1 - p.2|} = ∅ := by
        ext E; simp [sliceMap_sub, hJ]
      rw [hpre, Set.inter_empty, Measure.restrict_empty, lintegral_zero_measure]
  rw [tsum_congr hterm]
  have hφ_even : ∀ J : ℤ, φ (-J) = φ J := by
    intro J
    dsimp only [φ]
    have habs : |((-J : ℤ) : ℝ)| = |(J : ℝ)| := by push_cast; exact abs_neg _
    rw [habs]
    refine setLIntegral_congr_fun (measurableSet_Ioi.inter hS) fun E hE => ?_
    rw [hsym J E hE.1, nuTildeDens_sliceMap_neg]
  rw [ennreal_tsum_int_abs_gt_eq_two_mul_tail φ hφ_even J₀]
  congr 1
  refine tsum_congr fun k => ?_
  dsimp only [φ]
  have habs : |(((J₀ + 1 + k : ℕ) : ℤ) : ℝ)| = ((J₀ + 1 + k : ℕ) : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [habs]

/-- **Box-plus-complement decomposition of `{t < T}`** (`spinnotes:L6`, `eq:L29`):
splits `∫⁻_{t < T} f dν̃_V` into the finite-spin box `{E_lo ≤ t < T, |t_L - t_R| ≤ J₀}`
(disintegrated into `2 ∑_{j ≤ J₀} airyW j ∫⁻`) plus the exact complement region of
`SpinZL6Localisation`. -/
theorem setLIntegral_nuTildeV_lt_eq_box_add_compl (a T E_lo : ℝ) (J₀ : ℕ)
    {f : ℝ × ℝ → ENNReal} (hf : Measurable f)
    (hsym : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → f (sliceMap (-J) E) = f (sliceMap J E)) :
    ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T}, f p ∂(nuTildeV a) =
      (2 * ∑ j ∈ Finset.range (J₀ + 1), ENNReal.ofReal (airyW j) *
        ∫⁻ E in Ioi (j : ℝ) ∩ Ico E_lo T,
          f (sliceMap (j : ℤ) E) * ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E))) +
      ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T ∧ ¬ (|p.1 - p.2| ≤ (J₀ : ℝ) ∧ E_lo ≤ p.1 + p.2)},
        f p ∂(nuTildeV a) := by
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ∈ Ico E_lo T ∧ |p.1 - p.2| ≤ (J₀ : ℝ)}
  let C : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 < T ∧ ¬ (|p.1 - p.2| ≤ (J₀ : ℝ) ∧ E_lo ≤ p.1 + p.2)}
  have hCm : MeasurableSet C :=
    (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)) measurable_const).inter
        (measurableSet_le measurable_const (measurable_fst.add measurable_snd))).compl
  have hunion : {p : ℝ × ℝ | p.1 + p.2 < T} = B ∪ C := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, B, C]
    tauto
  have hdisj : Disjoint B C := by
    rw [Set.disjoint_left]
    intro p hpB hpC
    exact hpC.2 ⟨hpB.2, hpB.1.1⟩
  rw [hunion, lintegral_union hCm hdisj]
  dsimp only [B, C]
  rw [setLIntegral_nuTildeV_energy_spin_le a measurableSet_Ico J₀ hf hsym]

/-- **Signed 2D-to-1D Bochner integral formula on `{t ∈ S ∧ |t_L - t_R| ≤ J₀}`** (weighted by
`w : ℕ → ℝ` with `0 ≤ w j`, swap-symmetric measurable `g`):
if `w(|round(p₁ - p₂)|) * g` is `nuTildeV`-integrable on the region, then each slice `j ≤ J₀` is
integrable on `(j, ∞) ∩ S` and the 2D integral equals
`2 ∑_{j ≤ J₀} (airyW j * w j) ∫_{E ∈ (j,∞) ∩ S} g(sliceMap j E) nuTildeDens dE`. -/
theorem setIntegral_nuTildeV_weighted_spin_le {a : ℝ} (ha : 2 ≤ a) {S : Set ℝ} (hS : MeasurableSet S)
    (J₀ : ℕ) {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hsym : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → g (sliceMap (-J) E) = g (sliceMap J E))
    (hint : IntegrableOn (fun p : ℝ × ℝ => w (round (p.1 - p.2)).natAbs * g p)
      {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₀ : ℝ)} (nuTildeV a)) :
    (∀ j ≤ J₀, IntegrableOn (fun E : ℝ =>
        w j * (g (sliceMap (j : ℤ) E) * nuTildeDens a (sliceMap (j : ℤ) E))) (Ioi (j : ℝ) ∩ S)) ∧
    ∫ p in {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₀ : ℝ)},
        w (round (p.1 - p.2)).natAbs * g p ∂(nuTildeV a) =
      2 * ∑ j ∈ Finset.range (J₀ + 1), (airyW j * w j) *
        ∫ E in Ioi (j : ℝ) ∩ S, g (sliceMap (j : ℤ) E) * nuTildeDens a (sliceMap (j : ℤ) E) := by
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ∈ S ∧ |p.1 - p.2| ≤ (J₀ : ℝ)}
  let gp : ℝ × ℝ → ℝ := fun p => max (g p) 0
  let gm : ℝ × ℝ → ℝ := fun p => max (-g p) 0
  have hgp_m : Measurable gp := hg.max measurable_const
  have hgm_m : Measurable gm := hg.neg.max measurable_const
  have hgp_sym : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E →
      ENNReal.ofReal (gp (sliceMap (-J) E)) = ENNReal.ofReal (gp (sliceMap J E)) := fun J E hE => by
    simp [gp, hsym J E hE]
  have hgm_sym : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E →
      ENNReal.ofReal (gm (sliceMap (-J) E)) = ENNReal.ofReal (gm (sliceMap J E)) := fun J E hE => by
    simp [gm, hsym J E hE]
  have habs_sym : ∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E →
      ENNReal.ofReal |g (sliceMap (-J) E)| = ENNReal.ofReal |g (sliceMap J E)| := fun J E hE => by
    simp [hsym J E hE]
  have habs_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal |g p|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hg)
  have hlin_abs := setLIntegral_nuTildeV_weighted_spin_le a hS J₀ hw habs_meas habs_sym
  -- `∫⁻_A ofReal |w * g| < ⊤` from `hint`
  have habs_lt_top : ∫⁻ p in A, ENNReal.ofReal (w (round (p.1 - p.2)).natAbs) *
      ENNReal.ofReal |g p| ∂(nuTildeV a) < ⊤ := by
    have hfin := hint.2
    refine lt_of_eq_of_lt ?_ hfin
    refine lintegral_congr fun p => ?_
    rw [← ENNReal.ofReal_mul (hw _), ← abs_of_nonneg (hw (round (p.1 - p.2)).natAbs), ← abs_mul,
      Real.eNorm_eq_ofReal_abs]
  rw [hlin_abs] at habs_lt_top
  -- Each slice `j ≤ J₀` is integrable on `Ioi j ∩ S`
  have hslice_int : ∀ j ≤ J₀, IntegrableOn (fun E : ℝ =>
      w j * (g (sliceMap (j : ℤ) E) * nuTildeDens a (sliceMap (j : ℤ) E))) (Ioi (j : ℝ) ∩ S) := by
    intro j hj
    have hmeas_j : Measurable (fun E : ℝ =>
        w j * (g (sliceMap (j : ℤ) E) * nuTildeDens a (sliceMap (j : ℤ) E))) := by
      have hd : Measurable (fun E : ℝ => nuTildeDens a (sliceMap (j : ℤ) E)) := by
        unfold nuTildeDens
        exact ((measurable_nuTildeG a).comp (measurable_fst.comp (measurable_sliceMap (j : ℤ)))).mul
          ((measurable_nuTildeG a).comp (measurable_snd.comp (measurable_sliceMap (j : ℤ))))
      exact measurable_const.mul ((hg.comp (measurable_sliceMap (j : ℤ))).mul hd)
    refine ⟨hmeas_j.aestronglyMeasurable, ?_⟩
    have hjmem : j ∈ Finset.range (J₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hterm_lt : ENNReal.ofReal (airyW j * w j) *
        (∫⁻ E in Ioi (j : ℝ) ∩ S, ENNReal.ofReal |g (sliceMap (j : ℤ) E)| *
          ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E))) < ⊤ := by
      have h1 : ENNReal.ofReal (airyW j * w j) *
          (∫⁻ E in Ioi (j : ℝ) ∩ S, ENNReal.ofReal |g (sliceMap (j : ℤ) E)| *
            ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E))) ≤
          ∑ k ∈ Finset.range (J₀ + 1), ENNReal.ofReal (airyW k * w k) *
            ∫⁻ E in Ioi (k : ℝ) ∩ S, ENNReal.ofReal |g (sliceMap (k : ℤ) E)| *
              ENNReal.ofReal (nuTildeDens a (sliceMap (k : ℤ) E)) :=
        Finset.single_le_sum (f := fun k => ENNReal.ofReal (airyW k * w k) *
          ∫⁻ E in Ioi (k : ℝ) ∩ S, ENNReal.ofReal |g (sliceMap (k : ℤ) E)| *
            ENNReal.ofReal (nuTildeDens a (sliceMap (k : ℤ) E))) (fun _ _ => bot_le) hjmem
      have h2 : ∑ k ∈ Finset.range (J₀ + 1), ENNReal.ofReal (airyW k * w k) *
            ∫⁻ E in Ioi (k : ℝ) ∩ S, ENNReal.ofReal |g (sliceMap (k : ℤ) E)| *
              ENNReal.ofReal (nuTildeDens a (sliceMap (k : ℤ) E)) < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top (by norm_num)] at habs_lt_top
        exact lt_irrefl ⊤ habs_lt_top
      exact lt_of_le_of_lt h1 h2
    have haw_pos : 0 < airyW j := by
      unfold airyW; split_ifs <;> norm_num
    have hmul_lt : ENNReal.ofReal (w j) *
        (∫⁻ E in Ioi (j : ℝ) ∩ S, ENNReal.ofReal |g (sliceMap (j : ℤ) E)| *
          ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E))) < ⊤ := by
      rw [ENNReal.ofReal_mul (airyW_nonneg j), mul_assoc] at hterm_lt
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 haw_pos).ne'] at hterm_lt
      exact lt_irrefl ⊤ hterm_lt
    unfold HasFiniteIntegral
    refine lt_of_eq_of_lt ?_ hmul_lt
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun E => ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_of_nonneg (hw j),
      abs_of_nonneg (nuTildeDens_nonneg ha _),
      ENNReal.ofReal_mul (hw j), ENNReal.ofReal_mul (abs_nonneg _)]
  refine ⟨hslice_int, ?_⟩
  -- Decompose `w * g = w * gp - w * gm` on `A` and on each slice
  have hgp_int : IntegrableOn (fun p : ℝ × ℝ => w (round (p.1 - p.2)).natAbs * gp p) A (nuTildeV a) := by
    refine hint.abs.mono' ?_ (ae_of_all _ fun p => ?_)
    · have hw_m : Measurable (fun p : ℝ × ℝ => w (round (p.1 - p.2)).natAbs) := by
        have hr : Measurable (fun p : ℝ × ℝ => round (p.1 - p.2)) := by
          simp only [round_eq]
          exact Int.measurable_floor.comp ((measurable_fst.sub measurable_snd).add_const _)
        exact (Measurable.of_discrete (f := fun n : ℤ => w n.natAbs)).comp hr
      exact (hw_m.mul hgp_m).aestronglyMeasurable
    · simp only [Real.norm_eq_abs]
      rw [abs_mul, abs_mul, abs_of_nonneg (hw _), abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (hw _)
  have hgm_int : IntegrableOn (fun p : ℝ × ℝ => w (round (p.1 - p.2)).natAbs * gm p) A (nuTildeV a) := by
    refine hint.abs.mono' ?_ (ae_of_all _ fun p => ?_)
    · have hw_m : Measurable (fun p : ℝ × ℝ => w (round (p.1 - p.2)).natAbs) := by
        have hr : Measurable (fun p : ℝ × ℝ => round (p.1 - p.2)) := by
          simp only [round_eq]
          exact Int.measurable_floor.comp ((measurable_fst.sub measurable_snd).add_const _)
        exact (Measurable.of_discrete (f := fun n : ℤ => w n.natAbs)).comp hr
      exact (hw_m.mul hgm_m).aestronglyMeasurable
    · simp only [Real.norm_eq_abs]
      rw [abs_mul, abs_mul, abs_of_nonneg (hw _), abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (hw _)
  have hdecomp_A : ∫ p in A, w (round (p.1 - p.2)).natAbs * g p ∂(nuTildeV a) =
      (∫ p in A, w (round (p.1 - p.2)).natAbs * gp p ∂(nuTildeV a)) -
        ∫ p in A, w (round (p.1 - p.2)).natAbs * gm p ∂(nuTildeV a) := by
    rw [← integral_sub hgp_int hgm_int]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have hsplit : g p = gp p - gm p := by
      dsimp only [gp, gm]
      rcases le_total 0 (g p) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    rw [hsplit]; ring
  -- Convert each nonnegative 2D integral to the 1D sum via `ofReal_integral_eq_lintegral_ofReal`
  have hnonneg_eq : ∀ (h : ℝ × ℝ → ℝ), Measurable h → (∀ p, 0 ≤ h p) →
      (∀ (J : ℤ) (E : ℝ), |(J : ℝ)| < E → h (sliceMap (-J) E) = h (sliceMap J E)) →
      IntegrableOn (fun p : ℝ × ℝ => w (round (p.1 - p.2)).natAbs * h p) A (nuTildeV a) →
      (∀ j ≤ J₀, IntegrableOn (fun E : ℝ =>
        w j * (h (sliceMap (j : ℤ) E) * nuTildeDens a (sliceMap (j : ℤ) E))) (Ioi (j : ℝ) ∩ S)) →
      ∫ p in A, w (round (p.1 - p.2)).natAbs * h p ∂(nuTildeV a) =
        2 * ∑ j ∈ Finset.range (J₀ + 1), (airyW j * w j) *
          ∫ E in Ioi (j : ℝ) ∩ S, h (sliceMap (j : ℤ) E) * nuTildeDens a (sliceMap (j : ℤ) E) := by
    intro h hm hnn hsym' hint_h hslice_h
    have hm_ofReal : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (h p)) :=
      ENNReal.measurable_ofReal.comp hm
    have hlin := setLIntegral_nuTildeV_weighted_spin_le a hS J₀ hw hm_ofReal
      (fun J E hE => by simp [hsym' J E hE])
    have hLHS : ENNReal.ofReal (∫ p in A, w (round (p.1 - p.2)).natAbs * h p ∂(nuTildeV a)) =
        ∫⁻ p in A, ENNReal.ofReal (w (round (p.1 - p.2)).natAbs) * ENNReal.ofReal (h p) ∂(nuTildeV a) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_h (ae_of_all _ fun p => mul_nonneg (hw _) (hnn p))]
      refine lintegral_congr fun p => ENNReal.ofReal_mul (hw _)
    have hRHS : ENNReal.ofReal (2 * ∑ j ∈ Finset.range (J₀ + 1), (airyW j * w j) *
          ∫ E in Ioi (j : ℝ) ∩ S, h (sliceMap (j : ℤ) E) * nuTildeDens a (sliceMap (j : ℤ) E)) =
        2 * ∑ j ∈ Finset.range (J₀ + 1), ENNReal.ofReal (airyW j * w j) *
          ∫⁻ E in Ioi (j : ℝ) ∩ S, ENNReal.ofReal (h (sliceMap (j : ℤ) E)) *
            ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (mul_nonneg (airyW_nonneg j) (hw j))
          (integral_nonneg fun E => mul_nonneg (hnn _) (nuTildeDens_nonneg ha _)))]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ J₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hw0 : w j = 0
      · simp [hw0]
      · have hwpos : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm hw0)
        have hint_j : IntegrableOn (fun E : ℝ =>
            h (sliceMap (j : ℤ) E) * nuTildeDens a (sliceMap (j : ℤ) E)) (Ioi (j : ℝ) ∩ S) := by
          have h1 := (hslice_h j hjle).const_mul (w j)⁻¹
          exact h1.congr (ae_of_all _ fun E => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hwpos.ne', one_mul])
        rw [ENNReal.ofReal_mul (mul_nonneg (airyW_nonneg j) (hw j)),
          ofReal_integral_eq_lintegral_ofReal hint_j
            (ae_of_all _ fun E => mul_nonneg (hnn _) (nuTildeDens_nonneg ha _))]
        congr 1
        refine lintegral_congr fun E => ENNReal.ofReal_mul (hnn _)
    have hnonnegL : 0 ≤ ∫ p in A, w (round (p.1 - p.2)).natAbs * h p ∂(nuTildeV a) :=
      integral_nonneg fun p => mul_nonneg (hw _) (hnn p)
    have hnonnegR : 0 ≤ 2 * ∑ j ∈ Finset.range (J₀ + 1), (airyW j * w j) *
        ∫ E in Ioi (j : ℝ) ∩ S, h (sliceMap (j : ℤ) E) * nuTildeDens a (sliceMap (j : ℤ) E) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (airyW_nonneg j) (hw j))
          (integral_nonneg fun E => mul_nonneg (hnn _) (nuTildeDens_nonneg ha _)))
    exact (ENNReal.ofReal_eq_ofReal_iff hnonnegL hnonnegR).1 (hLHS.trans (hlin.trans hRHS.symm))
  have hslice_gp : ∀ j ≤ J₀, IntegrableOn (fun E : ℝ =>
      w j * (gp (sliceMap (j : ℤ) E) * nuTildeDens a (sliceMap (j : ℤ) E))) (Ioi (j : ℝ) ∩ S) := by
    intro j hj
    refine (hslice_int j hj).abs.mono' ?_ (ae_of_all _ fun E => ?_)
    · have hd : Measurable (fun E : ℝ => nuTildeDens a (sliceMap (j : ℤ) E)) := by
        unfold nuTildeDens
        exact ((measurable_nuTildeG a).comp (measurable_fst.comp (measurable_sliceMap (j : ℤ)))).mul
          ((measurable_nuTildeG a).comp (measurable_snd.comp (measurable_sliceMap (j : ℤ))))
      exact (measurable_const.mul ((hgp_m.comp (measurable_sliceMap (j : ℤ))).mul hd)).aestronglyMeasurable
    · simp only [Real.norm_eq_abs]
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hw j), abs_of_nonneg (nuTildeDens_nonneg ha _), abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (max_le (le_abs_self _) (abs_nonneg _)) (nuTildeDens_nonneg ha _)) (hw j)
  have hslice_gm : ∀ j ≤ J₀, IntegrableOn (fun E : ℝ =>
      w j * (gm (sliceMap (j : ℤ) E) * nuTildeDens a (sliceMap (j : ℤ) E))) (Ioi (j : ℝ) ∩ S) := by
    intro j hj
    refine (hslice_int j hj).abs.mono' ?_ (ae_of_all _ fun E => ?_)
    · have hd : Measurable (fun E : ℝ => nuTildeDens a (sliceMap (j : ℤ) E)) := by
        unfold nuTildeDens
        exact ((measurable_nuTildeG a).comp (measurable_fst.comp (measurable_sliceMap (j : ℤ)))).mul
          ((measurable_nuTildeG a).comp (measurable_snd.comp (measurable_sliceMap (j : ℤ))))
      exact (measurable_const.mul ((hgm_m.comp (measurable_sliceMap (j : ℤ))).mul hd)).aestronglyMeasurable
    · simp only [Real.norm_eq_abs]
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hw j), abs_of_nonneg (nuTildeDens_nonneg ha _), abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (max_le (neg_le_abs _) (abs_nonneg _)) (nuTildeDens_nonneg ha _)) (hw j)
  have hp_eq := hnonneg_eq gp hgp_m (fun _ => le_max_right _ _) (fun J E hE => by simp [gp, hsym J E hE])
    hgp_int hslice_gp
  have hm_eq := hnonneg_eq gm hgm_m (fun _ => le_max_right _ _) (fun J E hE => by simp [gm, hsym J E hE])
    hgm_int hslice_gm
  rw [hdecomp_A, hp_eq, hm_eq, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ J₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hw0 : w j = 0
  · simp [hw0]
  · have hwpos : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm hw0)
    have hjp : IntegrableOn (fun E : ℝ =>
        gp (sliceMap (j : ℤ) E) * nuTildeDens a (sliceMap (j : ℤ) E)) (Ioi (j : ℝ) ∩ S) := by
      have h1 := (hslice_gp j hjle).const_mul (w j)⁻¹
      exact h1.congr (ae_of_all _ fun E => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hwpos.ne', one_mul])
    have hjm : IntegrableOn (fun E : ℝ =>
        gm (sliceMap (j : ℤ) E) * nuTildeDens a (sliceMap (j : ℤ) E)) (Ioi (j : ℝ) ∩ S) := by
      have h1 := (hslice_gm j hjle).const_mul (w j)⁻¹
      exact h1.congr (ae_of_all _ fun E => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hwpos.ne', one_mul])
    rw [← mul_sub, ← integral_sub hjp hjm]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun E => ?_)
    dsimp only
    have hsplit : g (sliceMap (j : ℤ) E) = gp (sliceMap (j : ℤ) E) - gm (sliceMap (j : ℤ) E) := by
      dsimp only [gp, gm]
      rcases le_total 0 (g (sliceMap (j : ℤ) E)) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    rw [hsplit]; ring

/-! ### Section 2: Airy energy change of variables `E = κ_* a - s_a u` (`eq:L31`) -/

/-- Exact affine change of variables `E = κ_* a - s_a u` for `intervalIntegral`:
`∫ E in (κ_* a - s_a d)..(κ_* a - s_a c), φ E = airyScale a * ∫ u in c..d, φ (κ_* a - s_a u)`. -/
theorem intervalIntegral_energy_change {a : ℝ} (ha : 0 < a) (c d : ℝ) (φ : ℝ → ℝ) :
    ∫ E in (kappaStar * a - airyScale a * d)..(kappaStar * a - airyScale a * c), φ E =
      airyScale a * ∫ u in c..d, φ (kappaStar * a - airyScale a * u) := by
  have hs : airyScale a ≠ 0 := (airyScale_pos ha).ne'
  have h1 := intervalIntegral.integral_comp_sub_mul (f := φ) (a := c) (b := d)
    (c := airyScale a) (d := kappaStar * a) hs
  -- `∫ u in c..d, φ (κ_* a - s_a * u) = s_a⁻¹ * ∫ E in (κ_* a - s_a * d)..(κ_* a - s_a * c), φ E`
  have h2 : ∫ u in c..d, φ (kappaStar * a - airyScale a * u) =
      (airyScale a)⁻¹ * ∫ E in (kappaStar * a - airyScale a * d)..(kappaStar * a - airyScale a * c), φ E := by
    simpa [smul_eq_mul, mul_comm] using h1
  rw [h2, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- Change of variables `E = κ_* a - s_a u` on `Ioi (j : ℝ) ∩ Icc E_lo E_hi` when `j ≤ E_lo`. -/
lemma integral_energy_change_Icc {a : ℝ} (ha : 0 < a) {j : ℕ} {c d : ℝ} (hcd : c ≤ d)
    (hj : (j : ℝ) ≤ kappaStar * a - airyScale a * d) (φ : ℝ → ℝ) :
    ∫ E in Ioi (j : ℝ) ∩ Icc (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c), φ E =
      airyScale a * ∫ u in c..d, φ (kappaStar * a - airyScale a * u) := by
  set E_lo := kappaStar * a - airyScale a * d
  set E_hi := kappaStar * a - airyScale a * c
  have hE : E_lo ≤ E_hi := by
    have := mul_le_mul_of_nonneg_left hcd (airyScale_pos ha).le
    dsimp only [E_lo, E_hi]; linarith
  have hae : (Ioi (j : ℝ) ∩ Icc E_lo E_hi : Set ℝ) =ᵐ[volume] Ioc E_lo E_hi := by
    have hsub1 : Ioc E_lo E_hi ⊆ Ioi (j : ℝ) ∩ Icc E_lo E_hi := fun E hE =>
      ⟨lt_of_le_of_lt hj hE.1, hE.1.le, hE.2⟩
    have hsub2 : Ioi (j : ℝ) ∩ Icc E_lo E_hi ⊆ Icc E_lo E_hi := Set.inter_subset_right
    have hcc : (Icc E_lo E_hi : Set ℝ) =ᵐ[volume] Ioc E_lo E_hi := Ioc_ae_eq_Icc.symm
    exact MeasureTheory.ae_eq_set.2
      ⟨measure_mono_null (Set.sdiff_subset_sdiff_left hsub2) (MeasureTheory.ae_eq_set.1 hcc).1,
       measure_mono_null (Set.sdiff_subset_sdiff_right hsub1) (by simp)⟩
  rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hE]
  exact intervalIntegral_energy_change ha c d φ

/-- Change of variables `E = κ_* a - s_a u` on `Ioi (j : ℝ) ∩ Ico E_lo E_hi` when `j ≤ E_lo`. -/
lemma integral_energy_change_Ico {a : ℝ} (ha : 0 < a) {j : ℕ} {c d : ℝ} (hcd : c ≤ d)
    (hj : (j : ℝ) ≤ kappaStar * a - airyScale a * d) (φ : ℝ → ℝ) :
    ∫ E in Ioi (j : ℝ) ∩ Ico (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c), φ E =
      airyScale a * ∫ u in c..d, φ (kappaStar * a - airyScale a * u) := by
  set E_lo := kappaStar * a - airyScale a * d
  set E_hi := kappaStar * a - airyScale a * c
  have hE : E_lo ≤ E_hi := by
    have := mul_le_mul_of_nonneg_left hcd (airyScale_pos ha).le
    dsimp only [E_lo, E_hi]; linarith
  have hae : (Ioi (j : ℝ) ∩ Ico E_lo E_hi : Set ℝ) =ᵐ[volume] Ioc E_lo E_hi := by
    have hsub1 : Ioo E_lo E_hi ⊆ Ioi (j : ℝ) ∩ Ico E_lo E_hi := fun E hE =>
      ⟨lt_of_le_of_lt hj hE.1, hE.1.le, hE.2⟩
    have hsub2 : Ioi (j : ℝ) ∩ Ico E_lo E_hi ⊆ Icc E_lo E_hi :=
      Set.inter_subset_right.trans Ico_subset_Icc_self
    have hoo : (Ioo E_lo E_hi : Set ℝ) =ᵐ[volume] Ioc E_lo E_hi := Ioo_ae_eq_Ioc
    have hcc : (Icc E_lo E_hi : Set ℝ) =ᵐ[volume] Ioc E_lo E_hi := Ioc_ae_eq_Icc.symm
    exact MeasureTheory.ae_eq_set.2
      ⟨measure_mono_null (Set.sdiff_subset_sdiff_left hsub2) (MeasureTheory.ae_eq_set.1 hcc).1,
       measure_mono_null (Set.sdiff_subset_sdiff_right hsub1) (MeasureTheory.ae_eq_set.1 hoo.symm).1⟩
  rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hE]
  exact intervalIntegral_energy_change ha c d φ

/-! ### Section 3: Real-axis identification of `nuTildeHn` with `h8Shift` and `airyHShifted` -/

/-- For real `u` with `j ≤ κ_* a - s_a u` (covering both the slit `u ≤ 0` and the real lobe
`0 < u`), `b_j(u) = airyB a Δ u` is real and equals `√((κ_* a - s_a u - j)/(4 a))` (`eq:L31`). -/
lemma airyB_real_eq_sqrt {a : ℝ} (ha : 0 < a) {j : ℕ} {u : ℝ}
    (hjκ : (j : ℝ) ≤ kappaStar * a) (hE : (j : ℝ) ≤ kappaStar * a - airyScale a * u) :
    let Δ := (j : ℝ) / (2 * a)
    btOf kappaStar Δ ^ 2 - (airyScale a / (4 * a)) * u =
      (kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a) ∧
    airyB a Δ (u : ℂ) =
      ((Real.sqrt ((kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a)) : ℝ) : ℂ) := by
  intro Δ
  have h2Δ : 2 * Δ ≤ kappaStar := by
    dsimp only [Δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  have hbt_sq : btOf kappaStar Δ ^ 2 = (kappaStar - 2 * Δ) / 4 := by
    unfold btOf
    rw [max_eq_right (by linarith : 0 ≤ kappaStar - 2 * Δ), Real.sq_sqrt (by linarith)]
  have harg : btOf kappaStar Δ ^ 2 - (airyScale a / (4 * a)) * u =
      (kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a) := by
    rw [hbt_sq]
    dsimp only [Δ]
    field_simp [ha.ne']
    ring
  refine ⟨harg, ?_⟩
  unfold airyB
  have hC : (btOf kappaStar Δ : ℂ) ^ 2 - ((airyScale a / (4 * a) : ℝ) : ℂ) * (u : ℂ) =
      (((kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a) : ℝ) : ℂ) := by
    rw [← harg]; push_cast; ring
  rw [hC, csqrt_ofReal (div_nonneg (by linarith) (by positivity))]

/-- **Exact real-axis formula for `airyHShifted` (`eq:L32`):** for `a > 0`, `Φ ∈ SpinTestClass a`,
`j : ℕ` with `j ≤ κ_* a` and real `u` with `j ≤ κ_* a - s_a u` (both slit and real lobe),
`airyHShifted a Φ N M j 0 (u : ℂ)` is real and equals
`airyPrefactor a * exp (12 a spinL Δ b) * h8Shift a Φ N M j b` with
`b = √((κ_* a - s_a u - j)/(4 a))`. -/
theorem airyHShifted_real_eq {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M j : ℕ) {u : ℝ} (hjκ : (j : ℝ) ≤ kappaStar * a)
    (hE : (j : ℝ) ≤ kappaStar * a - airyScale a * u) :
    let Δ := (j : ℝ) / (2 * a)
    let b := Real.sqrt ((kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a))
    airyHShifted a Φ N M j 0 (u : ℂ) =
      ((airyPrefactor a * Real.exp (12 * a * spinL Δ b) * h8Shift a Φ N M j b : ℝ) : ℂ) := by
  intro Δ b
  have hB := (airyB_real_eq_sqrt ha hjκ hE).2
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hΔ0 : 0 ≤ Δ := by positivity
  have hspinL : spinLC Δ (b : ℂ) = ((spinL Δ b : ℝ) : ℂ) := by
    unfold spinLC spinL
    have harg : (b : ℂ) ^ 2 + (Δ : ℂ) = ((b ^ 2 + Δ : ℝ) : ℂ) := by push_cast; ring
    rw [harg, csqrt_ofReal (by positivity), abs_of_nonneg hb0]
    push_cast; ring
  unfold airyHShifted
  dsimp only
  rw [hB, hspinL, add_zero, h8F_eq_shift_real ha hΦ N M j b]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]

lemma airyHShifted_real_re {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M j : ℕ) {u : ℝ} (hjκ : (j : ℝ) ≤ kappaStar * a)
    (hE : (j : ℝ) ≤ kappaStar * a - airyScale a * u) :
    let Δ := (j : ℝ) / (2 * a)
    let b := Real.sqrt ((kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a))
    (airyHShifted a Φ N M j 0 (u : ℂ)).re =
      airyPrefactor a * Real.exp (12 * a * spinL Δ b) * h8Shift a Φ N M j b := by
  rw [airyHShifted_real_eq ha hΦ N M j hjκ hE, Complex.ofReal_re]

lemma norm_airyHShifted_real {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M j : ℕ) {u : ℝ} (hjκ : (j : ℝ) ≤ kappaStar * a)
    (hE : (j : ℝ) ≤ kappaStar * a - airyScale a * u) :
    let Δ := (j : ℝ) / (2 * a)
    let b := Real.sqrt ((kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a))
    ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ =
      airyPrefactor a * Real.exp (12 * a * spinL Δ b) * |h8Shift a Φ N M j b| := by
  rw [airyHShifted_real_eq ha hΦ N M j hjκ hE, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (mul_pos (airyPrefactor_pos ha) (Real.exp_pos _))]

lemma max_neg_airyHShifted_real {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M j : ℕ) {u : ℝ} (hjκ : (j : ℝ) ≤ kappaStar * a)
    (hE : (j : ℝ) ≤ kappaStar * a - airyScale a * u) :
    let Δ := (j : ℝ) / (2 * a)
    let b := Real.sqrt ((kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a))
    max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0 =
      airyPrefactor a * Real.exp (12 * a * spinL Δ b) * max (-h8Shift a Φ N M j b) 0 := by
  intro Δ b
  rw [airyHShifted_real_re ha hΦ N M j hjκ hE]
  have hc : 0 ≤ airyPrefactor a * Real.exp (12 * a * spinL Δ b) :=
    (mul_pos (airyPrefactor_pos ha) (Real.exp_pos _)).le
  rw [show -(airyPrefactor a * Real.exp (12 * a * spinL Δ b) * h8Shift a Φ N M j b) =
      airyPrefactor a * Real.exp (12 * a * spinL Δ b) * (-h8Shift a Φ N M j b) by ring,
    mul_max_of_nonneg _ _ hc, mul_zero]

/-- Continuity of `u ↦ airyHShifted a Φ N M j 0 (u : ℂ)` on `Icc c d` whenever
`j ≤ κ_* a` and `j ≤ κ_* a - s_a d`. -/
lemma continuousOn_airyHShifted_real {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M j : ℕ) {c d : ℝ} (hjκ : (j : ℝ) ≤ kappaStar * a)
    (hEd : (j : ℝ) ≤ kappaStar * a - airyScale a * d) :
    ContinuousOn (fun u : ℝ => airyHShifted a Φ N M j 0 (u : ℂ)) (Icc c d) := by
  set Δ := (j : ℝ) / (2 * a)
  have hcont_b : Continuous (fun u : ℝ =>
      Real.sqrt ((kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a))) := by fun_prop
  have hcont_eval : Continuous (spinEvalT Φ) := continuous_spinEvalT hΦ
  have hcont_shift : Continuous (fun b : ℝ => h8Shift a Φ N M j b) := by
    have heq : (fun b : ℝ => h8Shift a Φ N M j b) = fun b =>
        spinEvalT Φ (2 * a * b ^ 2 + j, 2 * a * b ^ 2)
        - spinEvalT Φ (2 * a * b ^ 2 + j + N, 2 * a * b ^ 2)
        - spinEvalT Φ (2 * a * b ^ 2 + j, 2 * a * b ^ 2 + N)
        + spinEvalT Φ (2 * a * b ^ 2 + j + N, 2 * a * b ^ 2 + N)
        - spinEvalT Φ (2 * a * b ^ 2 + j + M, 2 * a * b ^ 2 + M)
        + spinEvalT Φ (2 * a * b ^ 2 + j + M + N, 2 * a * b ^ 2 + M)
        + spinEvalT Φ (2 * a * b ^ 2 + j + M, 2 * a * b ^ 2 + M + N)
        - spinEvalT Φ (2 * a * b ^ 2 + j + M + N, 2 * a * b ^ 2 + M + N) := by
      ext b; exact h8Shift_eq a Φ N M j b
    rw [heq]; fun_prop
  have hcont_rhs : Continuous (fun u : ℝ =>
      ((airyPrefactor a * Real.exp (12 * a * spinL Δ
          (Real.sqrt ((kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a)))) *
        h8Shift a Φ N M j (Real.sqrt ((kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a))) : ℝ) : ℂ)) := by
    unfold spinL; fun_prop
  refine hcont_rhs.continuousOn.congr fun u hu => ?_
  have hEu : (j : ℝ) ≤ kappaStar * a - airyScale a * u := by
    have := mul_le_mul_of_nonneg_left hu.2 (airyScale_pos ha).le
    linarith
  exact airyHShifted_real_eq ha hΦ N M j hjκ hEu

/-- **Local Cardy slice density ratio (`spinnotes:L8`):** the exact ratio between the `ν̃_V` slice
measure density in `\tilde u`-coordinates (`s_a g((E+j)/2) g((E-j)/2)`) and the Airy row
normalization (`airyPrefactor a * exp(12 a L_{Δ_j}(b_j(\tilde u)))`), with
`E = κ_* a - s_a \tilde u`. -/
noncomputable def cardySliceRatio (a : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  let E := kappaStar * a - airyScale a * u
  let Δ := (j : ℝ) / (2 * a)
  let b := Real.sqrt ((E - (j : ℝ)) / (4 * a))
  (airyScale a * nuTildeDens a (sliceMap (j : ℤ) E)) /
    (airyPrefactor a * Real.exp (12 * a * spinL Δ b))

lemma cardySliceRatio_nonneg {a : ℝ} (ha : 2 ≤ a) (j : ℕ) (u : ℝ) :
    0 ≤ cardySliceRatio a j u := by
  unfold cardySliceRatio
  exact div_nonneg (mul_nonneg (airyScale_pos (by linarith)).le (nuTildeDens_nonneg ha _))
    (mul_pos (airyPrefactor_pos (by linarith)) (Real.exp_pos _)).le

/-- Pointwise dictionary (signed): on slice `j` at `E = κ_* a - s_a u`,
`H_n(sliceMap j E) * (s_a * nuTildeDens) = cardySliceRatio a j u * (airyHShifted ... u).re`. -/
lemma nuTildeHn_sliceMap_mul_dens_eq {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M j : ℕ) {u : ℝ} (hjκ : (j : ℝ) ≤ kappaStar * a)
    (hE : (j : ℝ) ≤ kappaStar * a - airyScale a * u) :
    nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u)) *
        (airyScale a * nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) =
      cardySliceRatio a j u * (airyHShifted a Φ N M j 0 (u : ℂ)).re := by
  rw [nuTildeHn_sliceMap_nat, airyHShifted_real_re ha hΦ N M j hjκ hE]
  unfold cardySliceRatio
  have hpre_ne : airyPrefactor a ≠ 0 := (airyPrefactor_pos ha).ne'
  have hexp_ne : Real.exp (12 * a * spinL ((j : ℝ) / (2 * a))
      (Real.sqrt ((kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a)))) ≠ 0 := (Real.exp_pos _).ne'
  dsimp only
  field_simp [hpre_ne, hexp_ne]

/-- Pointwise dictionary (absolute value): on slice `j` at `E = κ_* a - s_a u`,
`|H_n(sliceMap j E)| * (s_a * nuTildeDens) = cardySliceRatio a j u * ‖airyHShifted ... u‖`. -/
lemma abs_nuTildeHn_sliceMap_mul_dens_eq {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M j : ℕ) {u : ℝ} (hjκ : (j : ℝ) ≤ kappaStar * a)
    (hE : (j : ℝ) ≤ kappaStar * a - airyScale a * u) :
    |nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))| *
        (airyScale a * nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) =
      cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
  rw [nuTildeHn_sliceMap_nat, norm_airyHShifted_real ha hΦ N M j hjκ hE]
  unfold cardySliceRatio
  have hpre_ne : airyPrefactor a ≠ 0 := (airyPrefactor_pos ha).ne'
  have hexp_ne : Real.exp (12 * a * spinL ((j : ℝ) / (2 * a))
      (Real.sqrt ((kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a)))) ≠ 0 := (Real.exp_pos _).ne'
  dsimp only
  field_simp [hpre_ne, hexp_ne]

/-- Pointwise dictionary (negative part): on slice `j` at `E = κ_* a - s_a u`,
`(H_n(sliceMap j E))_- * (s_a * nuTildeDens) = cardySliceRatio a j u * max (-(airyHShifted ... u).re) 0`. -/
lemma max_neg_nuTildeHn_sliceMap_mul_dens_eq {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M j : ℕ) {u : ℝ} (hjκ : (j : ℝ) ≤ kappaStar * a)
    (hE : (j : ℝ) ≤ kappaStar * a - airyScale a * u) :
    max (-nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) 0 *
        (airyScale a * nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) =
      cardySliceRatio a j u * max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0 := by
  rw [nuTildeHn_sliceMap_nat, max_neg_airyHShifted_real ha hΦ N M j hjκ hE]
  unfold cardySliceRatio
  have hpre_ne : airyPrefactor a ≠ 0 := (airyPrefactor_pos ha).ne'
  have hexp_ne : Real.exp (12 * a * spinL ((j : ℝ) / (2 * a))
      (Real.sqrt ((kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a)))) ≠ 0 := (Real.exp_pos _).ne'
  dsimp only
  field_simp [hpre_ne, hexp_ne]

/-! ### Section 4: Exact Cardy slice ratio and uniform convergence to `1` -/

/-- One chiral factor of `cardySliceRatio`. -/
noncomputable def cardyFactor (a t : ℝ) : ℝ :=
  (xiStar / t) *
    ((1 - Real.exp (-(4 * π * t * (a - Real.sqrt (a * (a - 2)))))) /
      (1 - Real.exp (-4 * π * xiStar))) *
    (1 - Real.exp (-(4 * π * t * (a + Real.sqrt (a * (a - 2))))))

/-- **Exact factored formula for `cardySliceRatio`** (via `nuTildeG_two_mul_sq_eq`):
for `a ≥ 2` and `E = κ_* a - s_a u > j`, `cardySliceRatio a j u = cardyFactor a bL * cardyFactor a b`. -/
lemma cardySliceRatio_eq {a : ℝ} (ha : 2 ≤ a) (j : ℕ) {u : ℝ}
    (hE : (j : ℝ) < kappaStar * a - airyScale a * u) :
    let E := kappaStar * a - airyScale a * u
    let b := Real.sqrt ((E - (j : ℝ)) / (4 * a))
    let bL := Real.sqrt ((E + (j : ℝ)) / (4 * a))
    cardySliceRatio a j u = cardyFactor a bL * cardyFactor a b := by
  intro E b bL
  have ha0 : 0 < a := by linarith
  have hb_pos : 0 < b := Real.sqrt_pos.2 (div_pos (by linarith) (by positivity))
  have hbL_pos : 0 < bL := Real.sqrt_pos.2 (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity))
  have hb_sq : b ^ 2 = (E - (j : ℝ)) / (4 * a) := Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
  have hbL_sq : bL ^ 2 = (E + (j : ℝ)) / (4 * a) :=
    Real.sq_sqrt (div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity))
  have htL : (sliceMap (j : ℤ) E).1 = 2 * a * bL ^ 2 := by
    unfold sliceMap; push_cast; rw [hbL_sq]; field_simp [ha0.ne']; ring
  have htR : (sliceMap (j : ℤ) E).2 = 2 * a * b ^ 2 := by
    unfold sliceMap; push_cast; rw [hb_sq]; field_simp [ha0.ne']; ring
  have hbL_eq : Real.sqrt (b ^ 2 + (j : ℝ) / (2 * a)) = bL := by
    have h1 : b ^ 2 + (j : ℝ) / (2 * a) = (E + (j : ℝ)) / (4 * a) := by
      rw [hb_sq]; field_simp [ha0.ne']; ring
    rw [h1]
  have h12L : 12 * a * spinL ((j : ℝ) / (2 * a)) b = 4 * π * a * bL + 4 * π * a * b := by
    unfold spinL; rw [hbL_eq, abs_of_pos hb_pos]; ring
  have hpref : airyPrefactor a =
      (airyScale a / (8 * a)) * ((1 - Real.exp (-4 * π * xiStar)) ^ 2 / xiStar ^ 2) := by
    have hsc : airyScale a / (8 * a) = xiStar / (betaTip * (12 * a) ^ (2 / 3 : ℝ)) := by
      have h := airyScale_div_four_a ha0
      calc airyScale a / (8 * a) = (airyScale a / (4 * a)) / 2 := by ring
        _ = (2 * xiStar / (betaTip * (12 * a) ^ (2 / 3 : ℝ))) / 2 := by rw [h]
        _ = xiStar / (betaTip * (12 * a) ^ (2 / 3 : ℝ)) := by ring
    unfold airyPrefactor airyCV
    rw [hsc]
    have h12ne : (12 * a) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [xiStar_pos.ne', betaTip_pos.ne', h12ne]
  have h1m_ne : 1 - Real.exp (-4 * π * xiStar) ≠ 0 := by
    have : Real.exp (-4 * π * xiStar) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos, xiStar_pos])
    linarith
  have hsq2a : Real.sqrt (2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hsq2a_ne : Real.sqrt (2 * a) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  unfold cardySliceRatio nuTildeDens cardyFactor
  dsimp only
  rw [htL, htR, nuTildeG_two_mul_sq_eq ha hbL_pos, nuTildeG_two_mul_sq_eq ha hb_pos,
    h12L, Real.exp_add, hpref]
  have he1 : Real.exp (4 * π * a * bL) ≠ 0 := (Real.exp_pos _).ne'
  have he2 : Real.exp (4 * π * a * b) ≠ 0 := (Real.exp_pos _).ne'
  have hs_ne : airyScale a ≠ 0 := (airyScale_pos ha0).ne'
  field_simp [ha0.ne', hb_pos.ne', hbL_pos.ne', hsq2a_ne, xiStar_pos.ne', h1m_ne, he1, he2, hs_ne]
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Continuity of `u ↦ cardySliceRatio a j u` on `Icc c d` when `2 ≤ a` and `j < κ_* a - s_a d`. -/
lemma continuousOn_cardySliceRatio {a : ℝ} (ha : 2 ≤ a) (j : ℕ) {c d : ℝ}
    (hEd : (j : ℝ) < kappaStar * a - airyScale a * d) :
    ContinuousOn (fun u : ℝ => cardySliceRatio a j u) (Icc c d) := by
  have ha0 : 0 < a := by linarith
  have hcont_rhs : ContinuousOn (fun u : ℝ =>
      cardyFactor a (Real.sqrt ((kappaStar * a - airyScale a * u + (j : ℝ)) / (4 * a))) *
      cardyFactor a (Real.sqrt ((kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a)))) (Icc c d) := by
    have hpos_m : ∀ u ∈ Icc c d, 0 < Real.sqrt ((kappaStar * a - airyScale a * u - (j : ℝ)) / (4 * a)) := by
      intro u hu
      have := mul_le_mul_of_nonneg_left hu.2 (airyScale_pos ha0).le
      exact Real.sqrt_pos.2 (div_pos (by linarith) (by positivity))
    have hpos_p : ∀ u ∈ Icc c d, 0 < Real.sqrt ((kappaStar * a - airyScale a * u + (j : ℝ)) / (4 * a)) := by
      intro u hu
      have := mul_le_mul_of_nonneg_left hu.2 (airyScale_pos ha0).le
      exact Real.sqrt_pos.2 (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity))
    have hcF : ∀ (g : ℝ → ℝ), Continuous g → (∀ u ∈ Icc c d, g u ≠ 0) →
        ContinuousOn (fun u => cardyFactor a (g u)) (Icc c d) := by
      intro g hg hgnz
      unfold cardyFactor
      refine ((continuousOn_const.div hg.continuousOn hgnz).mul ?_).mul ?_
      · refine Continuous.continuousOn (by fun_prop)
      · refine Continuous.continuousOn (by fun_prop)
    exact (hcF _ (by fun_prop) fun u hu => (hpos_p u hu).ne').mul
      (hcF _ (by fun_prop) fun u hu => (hpos_m u hu).ne')
  refine hcont_rhs.congr fun u hu => ?_
  have hEu : (j : ℝ) < kappaStar * a - airyScale a * u := by
    have := mul_le_mul_of_nonneg_left hu.2 (airyScale_pos ha0).le
    linarith
  exact cardySliceRatio_eq ha j hEu

private lemma abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hxy)
  have hexp_le : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (sub_nonneg.2 hexp_le), abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]
  have hfac : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  rw [hfac]
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 1 - Real.exp (-(y - x)) ≤ y - x := by linarith [Real.add_one_le_exp (-(y - x))]
  have h3 : 0 ≤ 1 - Real.exp (-(y - x)) := by
    have : Real.exp (-(y - x)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  calc Real.exp (-x) * (1 - Real.exp (-(y - x))) ≤ 1 * (y - x) := mul_le_mul h1 h2 h3 zero_le_one
    _ = y - x := one_mul _

private lemma cardyFactor_bounds {a t : ℝ} (ha : 100 ≤ a)
    (ht_lo : xiStar / 2 ≤ t) (ht_hi : t ≤ 2 * xiStar) :
    let mStar := 1 - Real.exp (-4 * π * xiStar)
    |cardyFactor a t| ≤ 2 / mStar ∧
    |cardyFactor a t - 1| ≤
      (2 / (xiStar * mStar) + 4 * π / mStar) * |t - xiStar| +
        (16 * π * xiStar / mStar + 1 / (2 * π * xiStar)) * a⁻¹ := by
  intro mStar
  have hξ := xiStar_pos
  have hπ := Real.pi_pos
  have ht_pos : 0 < t := by linarith
  have hm_pos : 0 < mStar := by
    dsimp only [mStar]
    have : Real.exp (-4 * π * xiStar) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  set αm := a - Real.sqrt (a * (a - 2))
  set αp := a + Real.sqrt (a * (a - 2))
  have hαm_ge : 1 ≤ αm := by
    have hsq : Real.sqrt (a * (a - 2)) ≤ a - 1 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ a - 1)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    dsimp only [αm]; linarith
  have hαm_le : αm ≤ 1 + 2 * a⁻¹ := by
    have hprod : (a - 1 - Real.sqrt (a * (a - 2))) * (a - 1 + Real.sqrt (a * (a - 2))) = 1 := by
      have hsq : Real.sqrt (a * (a - 2)) ^ 2 = a * (a - 2) := Real.sq_sqrt (by nlinarith)
      nlinarith
    have hden_ge : a / 2 ≤ a - 1 + Real.sqrt (a * (a - 2)) := by
      linarith [Real.sqrt_nonneg (a * (a - 2))]
    have hsub : a - 1 - Real.sqrt (a * (a - 2)) ≤ 2 * a⁻¹ := by
      have hpos : 0 < a - 1 + Real.sqrt (a * (a - 2)) := by linarith
      have h1 : a - 1 - Real.sqrt (a * (a - 2)) = (a - 1 + Real.sqrt (a * (a - 2)))⁻¹ :=
        eq_inv_of_mul_eq_one_left hprod
      rw [h1, show 2 * a⁻¹ = (a / 2)⁻¹ by field_simp [show a ≠ 0 by linarith]]
      exact inv_anti₀ (by linarith) hden_ge
    dsimp only [αm]; linarith
  have hαp_ge : a ≤ αp := by dsimp only [αp]; linarith [Real.sqrt_nonneg (a * (a - 2))]
  set fA := xiStar / t
  set fB := (1 - Real.exp (-(4 * π * t * αm))) / mStar
  set fC := 1 - Real.exp (-(4 * π * t * αp))
  have hfA_nn : 0 ≤ fA := by positivity
  have hfA_le : fA ≤ 2 := by
    dsimp only [fA]; rw [div_le_iff₀ ht_pos]; linarith
  have hfA_sub : |fA - 1| ≤ (2 / xiStar) * |t - xiStar| := by
    have heq : fA - 1 = -(t - xiStar) / t := by dsimp only [fA]; field_simp [ht_pos.ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_pos ht_pos, div_mul_eq_mul_div,
      div_le_div_iff₀ ht_pos hξ]
    have := abs_nonneg (t - xiStar)
    nlinarith
  have h4m_nn : 0 ≤ 4 * π * t * αm := by positivity
  have h4p_nn : 0 ≤ 4 * π * t * αp := by positivity
  have hfB_nn : 0 ≤ fB := by
    dsimp only [fB]
    have : Real.exp (-(4 * π * t * αm)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    exact div_nonneg (by linarith) hm_pos.le
  have hfB_le : fB ≤ 1 / mStar := by
    dsimp only [fB]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(4 * π * t * αm))]) hm_pos.le
  have hfB_sub : |fB - 1| ≤ (4 * π / mStar) * (|t - xiStar| + 4 * xiStar * a⁻¹) := by
    have heq : fB - 1 = (Real.exp (-4 * π * xiStar) - Real.exp (-(4 * π * t * αm))) / mStar := by
      have h0 : fB - 1 = (1 - Real.exp (-(4 * π * t * αm)) - mStar) / mStar := by
        dsimp only [fB]; field_simp [hm_pos.ne']
      rw [h0]; dsimp only [mStar]; ring
    rw [heq, abs_div, abs_of_pos hm_pos]
    have h1 : |Real.exp (-(4 * π * xiStar)) - Real.exp (-(4 * π * t * αm))| ≤
        |4 * π * xiStar - 4 * π * t * αm| :=
      abs_exp_neg_sub_exp_neg_le (by positivity) h4m_nn
    have h2 : |4 * π * xiStar - 4 * π * t * αm| = 4 * π * |t * αm - xiStar| := by
      rw [show 4 * π * xiStar - 4 * π * t * αm = -(4 * π * (t * αm - xiStar)) by ring,
        abs_neg, abs_mul, abs_of_pos (by positivity)]
    have h3 : |t * αm - xiStar| ≤ |t - xiStar| + 4 * xiStar * a⁻¹ := by
      have hsp : t * αm - xiStar = (t - xiStar) + t * (αm - 1) := by ring
      rw [hsp]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_pos ht_pos, abs_of_nonneg (by linarith)]
      have hmul : t * (αm - 1) ≤ (2 * xiStar) * (2 * a⁻¹) :=
        mul_le_mul ht_hi (by linarith) (by linarith) (by positivity)
      linarith
    have hnum : |Real.exp (-4 * π * xiStar) - Real.exp (-(4 * π * t * αm))| ≤
        4 * π * (|t - xiStar| + 4 * xiStar * a⁻¹) := by
      rw [show -4 * π * xiStar = -(4 * π * xiStar) by ring]
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnum hm_pos.le
  have hfC_nn : 0 ≤ fC := by
    dsimp only [fC]
    have : Real.exp (-(4 * π * t * αp)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hfC_le : fC ≤ 1 := by
    dsimp only [fC]; linarith [Real.exp_pos (-(4 * π * t * αp))]
  have hfC_sub : |fC - 1| ≤ (1 / (2 * π * xiStar)) * a⁻¹ := by
    have heq : fC - 1 = -Real.exp (-(4 * π * t * αp)) := by dsimp only [fC]; ring
    rw [heq, abs_neg, abs_of_pos (Real.exp_pos _)]
    have harg : 2 * π * xiStar * a ≤ 4 * π * t * αp := by
      have h1 : 2 * π * xiStar ≤ 4 * π * t := by nlinarith
      exact mul_le_mul h1 hαp_ge (by linarith) (by positivity)
    have hexp1 : Real.exp (-(4 * π * t * αp)) ≤ Real.exp (-(2 * π * xiStar * a)) :=
      Real.exp_le_exp.2 (by linarith)
    have hexp2 : Real.exp (-(2 * π * xiStar * a)) ≤ (2 * π * xiStar * a)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * π * xiStar * a)])
    refine hexp1.trans (hexp2.trans_eq ?_)
    field_simp [hπ.ne', hξ.ne', show a ≠ 0 by linarith]
  have hF_eq : cardyFactor a t = fA * fB * fC := rfl
  constructor
  · rw [hF_eq, abs_of_nonneg (mul_nonneg (mul_nonneg hfA_nn hfB_nn) hfC_nn)]
    calc fA * fB * fC ≤ 2 * (1 / mStar) * 1 :=
          mul_le_mul (mul_le_mul hfA_le hfB_le hfB_nn (by norm_num)) hfC_le hfC_nn (by positivity)
      _ = 2 / mStar := by ring
  · rw [hF_eq]
    have htel : fA * fB * fC - 1 = (fA - 1) * (fB * fC) + (fB - 1) * fC + (fC - 1) := by ring
    rw [htel]
    have h1 : |(fA - 1) * (fB * fC)| ≤ (2 / (xiStar * mStar)) * |t - xiStar| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hfB_nn hfC_nn)]
      have hBC : fB * fC ≤ 1 / mStar := by
        calc fB * fC ≤ (1 / mStar) * 1 := mul_le_mul hfB_le hfC_le hfC_nn (by positivity)
          _ = 1 / mStar := mul_one _
      calc |fA - 1| * (fB * fC) ≤ ((2 / xiStar) * |t - xiStar|) * (1 / mStar) :=
            mul_le_mul hfA_sub hBC (mul_nonneg hfB_nn hfC_nn) (by positivity)
        _ = (2 / (xiStar * mStar)) * |t - xiStar| := by field_simp
    have h2 : |(fB - 1) * fC| ≤ (4 * π / mStar) * |t - xiStar| + (16 * π * xiStar / mStar) * a⁻¹ := by
      rw [abs_mul, abs_of_nonneg hfC_nn]
      calc |fB - 1| * fC ≤ |fB - 1| * 1 := mul_le_mul_of_nonneg_left hfC_le (abs_nonneg _)
        _ = |fB - 1| := mul_one _
        _ ≤ (4 * π / mStar) * (|t - xiStar| + 4 * xiStar * a⁻¹) := hfB_sub
        _ = (4 * π / mStar) * |t - xiStar| + (16 * π * xiStar / mStar) * a⁻¹ := by ring
    calc |(fA - 1) * (fB * fC) + (fB - 1) * fC + (fC - 1)|
        ≤ |(fA - 1) * (fB * fC) + (fB - 1) * fC| + |fC - 1| := abs_add_le _ _
      _ ≤ |(fA - 1) * (fB * fC)| + |(fB - 1) * fC| + |fC - 1| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := by linarith [h1, h2, hfC_sub]

/-- **Quantitative Cardy slice ratio bound (`spinnotes:L8`):** there is a universal constant `C > 0`
such that for all `a ≥ 100`, `j : ℕ`, `u : ℝ` with `Δ = j/(2a) ≤ ξ_*²/4` and
`(s_a/(4a)) |u| ≤ ξ_*²/4`, we have `(j : ℝ) < κ_* a - s_a u` and
`|cardySliceRatio a j u - 1| ≤ C * (Δ + a^{-2/3} |u| + a⁻¹)`. -/
theorem cardySliceRatio_sub_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 100 ≤ a → ∀ {j : ℕ} {u : ℝ},
      (j : ℝ) / (2 * a) ≤ xiStar ^ 2 / 4 →
      (airyScale a / (4 * a)) * |u| ≤ xiStar ^ 2 / 4 →
      (j : ℝ) < kappaStar * a - airyScale a * u ∧
      |cardySliceRatio a j u - 1| ≤ C * ((j : ℝ) / (2 * a) + a ^ (-(2 / 3 : ℝ)) * |u| + a⁻¹) := by
  have hξ := xiStar_pos
  have hπ := Real.pi_pos
  have hsc := airyScaleConst_pos
  set mStar := 1 - Real.exp (-4 * π * xiStar)
  have hm_pos : 0 < mStar := by
    dsimp only [mStar]
    have : Real.exp (-4 * π * xiStar) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  set A1 := 2 / (xiStar * mStar) + 4 * π / mStar
  set A2 := 16 * π * xiStar / mStar + 1 / (2 * π * xiStar)
  set M := 2 / mStar
  set C := (M + 1) * (A1 * (1 / xiStar) * max 1 airyScaleConst + A2)
  have hC_pos : 0 < C := by
    have hA1 : 0 < A1 := by positivity
    have hA2 : 0 < A2 := by positivity
    have hM : 0 < M := by positivity
    have hm1 : (0 : ℝ) < max 1 airyScaleConst := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  refine ⟨C, hC_pos, fun {a} ha {j u} hΔ hu => ?_⟩
  have ha0 : 0 < a := by linarith
  set Δ := (j : ℝ) / (2 * a)
  set E := kappaStar * a - airyScale a * u
  have h4a_u : (airyScale a / (4 * a)) * u ≤ xiStar ^ 2 / 4 := by
    have : u ≤ |u| := le_abs_self u
    have hnn : 0 ≤ airyScale a / (4 * a) := div_nonneg (airyScale_pos ha0).le (by positivity)
    exact (mul_le_mul_of_nonneg_left this hnn).trans hu
  have h4a_neg : -(xiStar ^ 2 / 4) ≤ (airyScale a / (4 * a)) * u := by
    have : -|u| ≤ u := neg_abs_le u
    have hnn : 0 ≤ airyScale a / (4 * a) := div_nonneg (airyScale_pos ha0).le (by positivity)
    have h1 := mul_le_mul_of_nonneg_left this hnn
    linarith
  have hbm_sq : (E - (j : ℝ)) / (4 * a) = xiStar ^ 2 - Δ / 2 - (airyScale a / (4 * a)) * u := by
    dsimp only [E, Δ]; unfold kappaStar; field_simp [ha0.ne']; ring
  have hbp_sq : (E + (j : ℝ)) / (4 * a) = xiStar ^ 2 + Δ / 2 - (airyScale a / (4 * a)) * u := by
    dsimp only [E, Δ]; unfold kappaStar; field_simp [ha0.ne']; ring
  have hE_gt : (j : ℝ) < E := by
    have hpos : 0 < (E - (j : ℝ)) / (4 * a) := by
      rw [hbm_sq]; nlinarith
    rw [div_pos_iff_of_pos_right (by positivity)] at hpos
    linarith
  refine ⟨hE_gt, ?_⟩
  set b := Real.sqrt ((E - (j : ℝ)) / (4 * a))
  set bL := Real.sqrt ((E + (j : ℝ)) / (4 * a))
  have hΔ0 : 0 ≤ Δ := by positivity
  have hdist : ∀ t : ℝ, t ^ 2 = xiStar ^ 2 - Δ / 2 - (airyScale a / (4 * a)) * u ∨
      t ^ 2 = xiStar ^ 2 + Δ / 2 - (airyScale a / (4 * a)) * u →
      0 ≤ t →
      xiStar / 2 ≤ t ∧ t ≤ 2 * xiStar ∧
        |t - xiStar| ≤ (1 / xiStar) * (Δ + (airyScale a / (4 * a)) * |u|) := by
    intro t ht ht0
    have hsq_diff : |t ^ 2 - xiStar ^ 2| ≤ Δ / 2 + (airyScale a / (4 * a)) * |u| := by
      rcases ht with h | h <;> rw [h]
      · have h1 : xiStar ^ 2 - Δ / 2 - (airyScale a / (4 * a)) * u - xiStar ^ 2 =
            -(Δ / 2) + -((airyScale a / (4 * a)) * u) := by ring
        rw [h1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_neg, abs_of_nonneg (by positivity), abs_mul,
          abs_of_pos (div_pos (airyScale_pos ha0) (by positivity))]
      · have h1 : xiStar ^ 2 + Δ / 2 - (airyScale a / (4 * a)) * u - xiStar ^ 2 =
            Δ / 2 + -((airyScale a / (4 * a)) * u) := by ring
        rw [h1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_of_nonneg (by positivity), abs_mul,
          abs_of_pos (div_pos (airyScale_pos ha0) (by positivity))]
    have ht_sq_lo : (xiStar / 2) ^ 2 ≤ t ^ 2 := by
      rcases ht with h | h <;> rw [h] <;> nlinarith
    have ht_sq_hi : t ^ 2 ≤ (2 * xiStar) ^ 2 := by
      rcases ht with h | h <;> rw [h] <;> nlinarith
    have ht_lo : xiStar / 2 ≤ t := le_of_sq_le_sq ht_sq_lo ht0
    have ht_hi : t ≤ 2 * xiStar := le_of_sq_le_sq ht_sq_hi (by positivity)
    refine ⟨ht_lo, ht_hi, ?_⟩
    have hsum : xiStar ≤ t + xiStar := by linarith
    have hfac : |t ^ 2 - xiStar ^ 2| = |t - xiStar| * (t + xiStar) := by
      rw [show t ^ 2 - xiStar ^ 2 = (t - xiStar) * (t + xiStar) by ring, abs_mul,
        abs_of_pos (show 0 < t + xiStar by linarith)]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hξ]
    calc |t - xiStar| * xiStar ≤ |t - xiStar| * (t + xiStar) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = |t ^ 2 - xiStar ^ 2| := hfac.symm
      _ ≤ Δ / 2 + (airyScale a / (4 * a)) * |u| := hsq_diff
      _ ≤ Δ + (airyScale a / (4 * a)) * |u| := by linarith
  have hb_info := hdist b (Or.inl (by rw [Real.sq_sqrt (div_nonneg (by linarith) (by positivity)), hbm_sq]))
    (Real.sqrt_nonneg _)
  have hbL_info := hdist bL (Or.inr (by rw [Real.sq_sqrt (div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
    (by positivity)), hbp_sq])) (Real.sqrt_nonneg _)
  have hF_b := cardyFactor_bounds ha hb_info.1 hb_info.2.1
  have hF_bL := cardyFactor_bounds ha hbL_info.1 hbL_info.2.1
  have hsc_u : Δ + (airyScale a / (4 * a)) * |u| ≤ max 1 airyScaleConst * (Δ + a ^ (-(2 / 3 : ℝ)) * |u|) := by
    rw [airyScale_div_four_a_eq_const ha0]
    have h1 : (1 : ℝ) ≤ max 1 airyScaleConst := le_max_left _ _
    have h2 : airyScaleConst ≤ max 1 airyScaleConst := le_max_right _ _
    have hu0 : 0 ≤ a ^ (-(2 / 3 : ℝ)) * |u| := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 hΔ0, mul_le_mul_of_nonneg_right h2 hu0]
  have hE_b : |cardyFactor a b - 1| ≤
      (A1 * (1 / xiStar) * max 1 airyScaleConst + A2) * (Δ + a ^ (-(2 / 3 : ℝ)) * |u| + a⁻¹) := by
    have hA1nn : 0 ≤ A1 := by positivity
    have hA2nn : 0 ≤ A2 := by positivity
    have h1 : A1 * |b - xiStar| ≤ A1 * (1 / xiStar) * max 1 airyScaleConst * (Δ + a ^ (-(2 / 3 : ℝ)) * |u|) := by
      calc A1 * |b - xiStar| ≤ A1 * ((1 / xiStar) * (Δ + (airyScale a / (4 * a)) * |u|)) :=
            mul_le_mul_of_nonneg_left hb_info.2.2 hA1nn
        _ ≤ A1 * ((1 / xiStar) * (max 1 airyScaleConst * (Δ + a ^ (-(2 / 3 : ℝ)) * |u|))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc_u (by positivity)) hA1nn
        _ = _ := by ring
    have hnn_sum : 0 ≤ Δ + a ^ (-(2 / 3 : ℝ)) * |u| := by positivity
    have hnn_inv : 0 ≤ a⁻¹ := by positivity
    have hC1 : 0 ≤ A1 * (1 / xiStar) * max 1 airyScaleConst := by positivity
    have hcomb : A1 * (1 / xiStar) * max 1 airyScaleConst * (Δ + a ^ (-(2 / 3 : ℝ)) * |u|) + A2 * a⁻¹ ≤
        (A1 * (1 / xiStar) * max 1 airyScaleConst + A2) * (Δ + a ^ (-(2 / 3 : ℝ)) * |u| + a⁻¹) := by
      have hx1 : 0 ≤ A1 * (1 / xiStar) * max 1 airyScaleConst * a⁻¹ := mul_nonneg hC1 hnn_inv
      have hx2 : 0 ≤ A2 * (Δ + a ^ (-(2 / 3 : ℝ)) * |u|) := mul_nonneg hA2nn hnn_sum
      linarith
    exact hF_b.2.trans ((add_le_add h1 le_rfl).trans hcomb)
  have hE_bL : |cardyFactor a bL - 1| ≤
      (A1 * (1 / xiStar) * max 1 airyScaleConst + A2) * (Δ + a ^ (-(2 / 3 : ℝ)) * |u| + a⁻¹) := by
    have hA1nn : 0 ≤ A1 := by positivity
    have hA2nn : 0 ≤ A2 := by positivity
    have h1 : A1 * |bL - xiStar| ≤ A1 * (1 / xiStar) * max 1 airyScaleConst * (Δ + a ^ (-(2 / 3 : ℝ)) * |u|) := by
      calc A1 * |bL - xiStar| ≤ A1 * ((1 / xiStar) * (Δ + (airyScale a / (4 * a)) * |u|)) :=
            mul_le_mul_of_nonneg_left hbL_info.2.2 hA1nn
        _ ≤ A1 * ((1 / xiStar) * (max 1 airyScaleConst * (Δ + a ^ (-(2 / 3 : ℝ)) * |u|))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc_u (by positivity)) hA1nn
        _ = _ := by ring
    have hnn_sum : 0 ≤ Δ + a ^ (-(2 / 3 : ℝ)) * |u| := by positivity
    have hnn_inv : 0 ≤ a⁻¹ := by positivity
    have hC1 : 0 ≤ A1 * (1 / xiStar) * max 1 airyScaleConst := by positivity
    have hcomb : A1 * (1 / xiStar) * max 1 airyScaleConst * (Δ + a ^ (-(2 / 3 : ℝ)) * |u|) + A2 * a⁻¹ ≤
        (A1 * (1 / xiStar) * max 1 airyScaleConst + A2) * (Δ + a ^ (-(2 / 3 : ℝ)) * |u| + a⁻¹) := by
      have hx1 : 0 ≤ A1 * (1 / xiStar) * max 1 airyScaleConst * a⁻¹ := mul_nonneg hC1 hnn_inv
      have hx2 : 0 ≤ A2 * (Δ + a ^ (-(2 / 3 : ℝ)) * |u|) := mul_nonneg hA2nn hnn_sum
      linarith
    exact hF_bL.2.trans ((add_le_add h1 le_rfl).trans hcomb)
  rw [cardySliceRatio_eq (by linarith) j hE_gt]
  have htel : cardyFactor a bL * cardyFactor a b - 1 =
      (cardyFactor a bL - 1) * cardyFactor a b + (cardyFactor a b - 1) := by ring
  rw [htel]
  calc |(cardyFactor a bL - 1) * cardyFactor a b + (cardyFactor a b - 1)|
      ≤ |(cardyFactor a bL - 1) * cardyFactor a b| + |cardyFactor a b - 1| := abs_add_le _ _
    _ = |cardyFactor a bL - 1| * |cardyFactor a b| + |cardyFactor a b - 1| := by rw [abs_mul]
    _ ≤ ((A1 * (1 / xiStar) * max 1 airyScaleConst + A2) * (Δ + a ^ (-(2 / 3 : ℝ)) * |u| + a⁻¹)) * M +
          (A1 * (1 / xiStar) * max 1 airyScaleConst + A2) * (Δ + a ^ (-(2 / 3 : ℝ)) * |u| + a⁻¹) := by
        refine add_le_add (mul_le_mul hE_bL hF_b.1 (abs_nonneg _) (by positivity)) hE_b
    _ = C * (Δ + a ^ (-(2 / 3 : ℝ)) * |u| + a⁻¹) := by dsimp only [C]; ring

/-- **Uniform Cardy slice ratio bounds on the full Airy window (`spinnotes:L8`):**
for any `C₁, K₂ > 0`, there exist `a₀ ≥ 100` and `C_cardy > 0` such that for all `a ≥ a₀`,
`j ≤ 2 * airyJMax C₁ a`, and `|u| ≤ K₂ (log a)^{2/3}`:
1. `(j : ℝ) < κ_* a - s_a u` and `(j : ℝ) ≤ κ_* a`;
2. `|cardySliceRatio a j u - 1| ≤ C_cardy * a^{-1/3} * (log a)^{2/3}`;
3. `1 / 2 ≤ cardySliceRatio a j u ∧ cardySliceRatio a j u ≤ 2`. -/
theorem cardySliceRatio_window_bounds {C1 K2 : ℝ} (hC1 : 0 < C1) (hK2 : 0 < K2) :
    ∃ a₀ C_cardy : ℝ, 100 ≤ a₀ ∧ 0 < C_cardy ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {j : ℕ} {u : ℝ},
        j ≤ 2 * airyJMax C1 a → |u| ≤ K2 * (Real.log a) ^ (2 / 3 : ℝ) →
        (j : ℝ) < kappaStar * a - airyScale a * u ∧
        (j : ℝ) ≤ kappaStar * a ∧
        |cardySliceRatio a j u - 1| ≤ C_cardy * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) ∧
        1 / 2 ≤ cardySliceRatio a j u ∧ cardySliceRatio a j u ≤ 2 := by
  obtain ⟨C0, hC0, hCardy⟩ := cardySliceRatio_sub_one_le
  obtain ⟨a₁, CJ, _, hCJ, hJ2⟩ := airyJ2_div_two_a_le hC1 zero_lt_one
  have hξ := xiStar_pos
  have hsc := airyScaleConst_pos
  set C_cardy := C0 * (CJ + K2 + 1)
  have hCc_pos : 0 < C_cardy := by positivity
  set a_d1 : ℝ := (8 * CJ / xiStar ^ 2) ^ 6
  set a_d2 : ℝ := (16 * airyScaleConst * K2 / xiStar ^ 2) ^ 3
  set a_d3 : ℝ := (8 * C_cardy) ^ 6
  set a₀ : ℝ := max (max (max 100 a₁) (Real.exp 1)) (max (max a_d1 a_d2) a_d3)
  have ha₀100 : 100 ≤ a₀ :=
    (le_max_left 100 a₁).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨a₀, C_cardy, ha₀100, hCc_pos, fun {a} ha {j u} hj hu => ?_⟩
  have ha100 : 100 ≤ a := ha₀100.trans ha
  have ha₁ : a₁ ≤ a :=
    ((le_max_right 100 a₁).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ha
  have hae : Real.exp 1 ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
  have had1 : a_d1 ≤ a := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans ha
  have had2 : a_d2 ≤ a := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans ha
  have had3 : a_d3 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hlog1 : 1 ≤ Real.log a := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hae
  have hlog0 : 0 ≤ Real.log a := by linarith
  have hlog_quarter : Real.log a ≤ 4 * a ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div ha0.le (by norm_num : (0 : ℝ) < 1 / 4); linarith
  have hlog_half : Real.log a ≤ 2 * a ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div ha0.le (by norm_num : (0 : ℝ) < 1 / 2); linarith
  have hlog13 : (Real.log a) ^ (1 / 3 : ℝ) ≤ 2 * a ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 hlog_half (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha0.le] at h1
    norm_num at h1
    have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hlog23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 4 * a ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 hlog_quarter (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha0.le] at h1
    norm_num at h1
    have h4 : (4 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 := by
      calc (4 : ℝ) ^ (2 / 3 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := Real.rpow_one 4
    exact h1.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  have hlog23_le_a13 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 4 * a ^ (1 / 3 : ℝ) := by
    refine hlog23.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  have hj2 : j ≤ airyJ2 C1 1 a := hj.trans (by unfold airyJ2; omega)
  have hΔ_bd : (j : ℝ) / (2 * a) ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (1 / 3 : ℝ) :=
    hJ2 ha₁ hj2
  have hΔ_xi : (j : ℝ) / (2 * a) ≤ xiStar ^ 2 / 4 := by
    have hbase : 8 * CJ / xiStar ^ 2 ≤ a ^ (1 / 6 : ℝ) := by
      calc 8 * CJ / xiStar ^ 2 = ((8 * CJ / xiStar ^ 2) ^ 6) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) had1 (by norm_num)
    have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
      rw [← Real.rpow_add ha0]; norm_num
    have h1 : 2 * CJ * a ^ (-(1 / 6 : ℝ)) ≤ xiStar ^ 2 / 4 := by
      rw [Real.rpow_neg ha0.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha0 _)]
      rw [div_le_iff₀ (by positivity)] at hbase; linarith
    calc (j : ℝ) / (2 * a) ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (2 * a ^ (1 / 6 : ℝ)) :=
          hΔ_bd.trans (mul_le_mul_of_nonneg_left hlog13 (by positivity))
      _ = 2 * CJ * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
      _ = 2 * CJ * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
      _ ≤ xiStar ^ 2 / 4 := h1
  have hu_xi : (airyScale a / (4 * a)) * |u| ≤ xiStar ^ 2 / 4 := by
    rw [airyScale_div_four_a_eq_const ha0]
    have hbase : 16 * airyScaleConst * K2 / xiStar ^ 2 ≤ a ^ (1 / 3 : ℝ) := by
      calc 16 * airyScaleConst * K2 / xiStar ^ 2 =
            ((16 * airyScaleConst * K2 / xiStar ^ 2) ^ 3) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) had2 (by norm_num)
    have hp : a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_add ha0]; norm_num
    have h1 : 4 * airyScaleConst * K2 * a ^ (-(1 / 3 : ℝ)) ≤ xiStar ^ 2 / 4 := by
      rw [Real.rpow_neg ha0.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha0 _)]
      rw [div_le_iff₀ (by positivity)] at hbase; linarith
    calc airyScaleConst * a ^ (-(2 / 3 : ℝ)) * |u|
        ≤ airyScaleConst * a ^ (-(2 / 3 : ℝ)) * (K2 * (4 * a ^ (1 / 3 : ℝ))) := by
          have := hu.trans (mul_le_mul_of_nonneg_left hlog23_le_a13 hK2.le)
          gcongr
      _ = 4 * airyScaleConst * K2 * (a ^ (-(2 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) := by ring
      _ = 4 * airyScaleConst * K2 * a ^ (-(1 / 3 : ℝ)) := by rw [hp]
      _ ≤ xiStar ^ 2 / 4 := h1
  obtain ⟨hE_gt, hCbd⟩ := hCardy ha100 hΔ_xi hu_xi
  have hjκ : (j : ℝ) ≤ kappaStar * a := by
    unfold kappaStar
    rw [div_le_iff₀ (by positivity)] at hΔ_xi
    nlinarith
  have hlog13_le_23 : (Real.log a) ^ (1 / 3 : ℝ) ≤ (Real.log a) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
  have h1_le_log23 : (1 : ℝ) ≤ (Real.log a) ^ (2 / 3 : ℝ) :=
    Real.one_le_rpow hlog1 (by norm_num)
  have ha23_le_13 : a ^ (-(2 / 3 : ℝ)) ≤ a ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
  have ha_inv_le : a⁻¹ ≤ a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) := by
    have h1 : a⁻¹ ≤ a ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one a]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    exact h1.trans (le_mul_of_one_le_right (by positivity) h1_le_log23)
  have herr_sum : (j : ℝ) / (2 * a) + a ^ (-(2 / 3 : ℝ)) * |u| + a⁻¹ ≤
      (CJ + K2 + 1) * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) := by
    have hA : (j : ℝ) / (2 * a) ≤ CJ * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) :=
      hΔ_bd.trans (mul_le_mul_of_nonneg_left hlog13_le_23 (by positivity))
    have hB : a ^ (-(2 / 3 : ℝ)) * |u| ≤ K2 * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) := by
      calc a ^ (-(2 / 3 : ℝ)) * |u|
          ≤ a ^ (-(1 / 3 : ℝ)) * (K2 * (Real.log a) ^ (2 / 3 : ℝ)) :=
            mul_le_mul ha23_le_13 hu (abs_nonneg u) (by positivity)
        _ = K2 * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) := by ring
    linarith
  have hrate : |cardySliceRatio a j u - 1| ≤ C_cardy * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) := by
    calc |cardySliceRatio a j u - 1|
        ≤ C0 * ((j : ℝ) / (2 * a) + a ^ (-(2 / 3 : ℝ)) * |u| + a⁻¹) := hCbd
      _ ≤ C0 * ((CJ + K2 + 1) * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left herr_sum hC0.le
      _ = C_cardy * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) := by dsimp only [C_cardy]; ring
  have hhalf : C_cardy * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) ≤ 1 / 2 := by
    have hbase : 8 * C_cardy ≤ a ^ (1 / 6 : ℝ) := by
      calc 8 * C_cardy = ((8 * C_cardy) ^ 6) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ a ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) had3 (by norm_num)
    have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
      rw [← Real.rpow_add ha0]; norm_num
    have h1 : 4 * C_cardy * a ^ (-(1 / 6 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg ha0.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha0 _)]
      linarith
    calc C_cardy * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ)
        ≤ C_cardy * a ^ (-(1 / 3 : ℝ)) * (4 * a ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog23 (by positivity)
      _ = 4 * C_cardy * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
      _ = 4 * C_cardy * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
      _ ≤ 1 / 2 := h1
  have habs_half : |cardySliceRatio a j u - 1| ≤ 1 / 2 := hrate.trans hhalf
  have hbounds := abs_le.1 habs_half
  exact ⟨hE_gt, hjκ, hrate, by linarith, by linarith⟩

/-- Uniform convergence `cardySliceRatio a j u → 1` on `j ≤ 2 * airyJMax C₁ a` and
`|u| ≤ K₂ (log a)^{2/3}` (`spinnotes:L8`). -/
theorem cardySliceRatio_tendsto_one {C1 K2 : ℝ} (hC1 : 0 < C1) (hK2 : 0 < K2) :
    ∀ ε : ℝ, 0 < ε → ∃ a₀ : ℝ, 100 ≤ a₀ ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ {j : ℕ} {u : ℝ},
        j ≤ 2 * airyJMax C1 a → |u| ≤ K2 * (Real.log a) ^ (2 / 3 : ℝ) →
        |cardySliceRatio a j u - 1| ≤ ε := by
  obtain ⟨a₁, Cc, ha₁100, hCc, hwin⟩ := cardySliceRatio_window_bounds hC1 hK2
  intro ε hε
  set a₂ : ℝ := (4 * Cc / ε) ^ 6
  set a₀ : ℝ := max (max a₁ (Real.exp 1)) a₂
  refine ⟨a₀, ha₁100.trans ((le_max_left _ _).trans (le_max_left _ _)), fun {a} ha {j u} hj hu => ?_⟩
  have ha₁ : a₁ ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha
  have hae : Real.exp 1 ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
  have ha₂ : a₂ ≤ a := (le_max_right _ _).trans ha
  have ha0 : 0 < a := by linarith [ha₁100.trans ha₁]
  have hlog0 : 0 ≤ Real.log a := by
    have : 1 ≤ Real.log a := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hae
    linarith
  have hlog_quarter : Real.log a ≤ 4 * a ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div ha0.le (by norm_num : (0 : ℝ) < 1 / 4); linarith
  have hlog23 : (Real.log a) ^ (2 / 3 : ℝ) ≤ 4 * a ^ (1 / 6 : ℝ) := by
    have h1 := Real.rpow_le_rpow hlog0 hlog_quarter (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ha0.le] at h1
    norm_num at h1
    have h4 : (4 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 := by
      calc (4 : ℝ) ^ (2 / 3 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := Real.rpow_one 4
    exact h1.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  have hbase : 4 * Cc / ε ≤ a ^ (1 / 6 : ℝ) := by
    calc 4 * Cc / ε = ((4 * Cc / ε) ^ 6) ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ a ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) ha₂ (by norm_num)
  have hp : a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ) = a ^ (-(1 / 6 : ℝ)) := by
    rw [← Real.rpow_add ha0]; norm_num
  have h1 : 4 * Cc * a ^ (-(1 / 6 : ℝ)) ≤ ε := by
    rw [Real.rpow_neg ha0.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ha0 _)]
    rw [div_le_iff₀ hε] at hbase; linarith
  have hrate := (hwin ha₁ hj hu).2.2.1
  calc |cardySliceRatio a j u - 1|
      ≤ Cc * a ^ (-(1 / 3 : ℝ)) * (Real.log a) ^ (2 / 3 : ℝ) := hrate
    _ ≤ Cc * a ^ (-(1 / 3 : ℝ)) * (4 * a ^ (1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog23 (by positivity)
    _ = 4 * Cc * (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 6 : ℝ)) := by ring
    _ = 4 * Cc * a ^ (-(1 / 6 : ℝ)) := by rw [hp]
    _ ≤ ε := h1

/-! ### Section 5: Exact 2D-to-1D box dictionary in `\tilde u`-coordinates -/

/-- Helper: on a single slice `j` with `j < κ_* a - s_a d`, converting the `ENNReal` `E`-integral
on `Ioi j ∩ S` (`S = Icc` or `Ico`) into `ENNReal.ofReal` of the `u`-interval integral on `c..d`. -/
private lemma slice_lintegral_to_intervalIntegral_Icc {a : ℝ} (ha : 2 ≤ a) {j : ℕ} {c d : ℝ}
    (hcd : c ≤ d) (hEd : (j : ℝ) < kappaStar * a - airyScale a * d)
    {φ ψ : ℝ → ℝ} (hφ_nn : ∀ E, 0 ≤ φ E)
    (hψ_cont : ContinuousOn ψ (Icc c d)) (_hψ_nn : ∀ u ∈ Icc c d, 0 ≤ ψ u)
    (hmatch : ∀ u ∈ Icc c d, φ (kappaStar * a - airyScale a * u) *
      (airyScale a * nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) = ψ u) :
    ∫⁻ E in Ioi (j : ℝ) ∩ Icc (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c),
        ENNReal.ofReal (φ E) * ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E)) =
      ENNReal.ofReal (∫ u in c..d, ψ u) := by
  have ha0 : 0 < a := by linarith
  have hs_pos : 0 < airyScale a := airyScale_pos ha0
  set E_lo := kappaStar * a - airyScale a * d
  set E_hi := kappaStar * a - airyScale a * c
  have hE_le : E_lo ≤ E_hi := by
    have := mul_le_mul_of_nonneg_left hcd hs_pos.le
    dsimp only [E_lo, E_hi]; linarith
  have hsub : Icc E_lo E_hi ⊆ Ioi (j : ℝ) := fun E hE => lt_of_lt_of_le hEd hE.1
  have hinter : Ioi (j : ℝ) ∩ Icc E_lo E_hi = Icc E_lo E_hi := Set.inter_eq_right.2 hsub
  rw [hinter]
  -- Continuity of `E ↦ φ E * nuTildeDens a (sliceMap j E)` on `Icc E_lo E_hi` via `u(E) = (κ_* a - E)/s_a`
  let uOf : ℝ → ℝ := fun E => (kappaStar * a - E) / airyScale a
  have huOf_maps : MapsTo uOf (Icc E_lo E_hi) (Icc c d) := by
    intro E hE
    dsimp only [uOf, E_lo, E_hi] at hE ⊢
    constructor
    · rw [le_div_iff₀ hs_pos]; linarith [hE.2]
    · rw [div_le_iff₀ hs_pos]; linarith [hE.1]
  have hEq : ∀ E ∈ Icc E_lo E_hi, φ E * nuTildeDens a (sliceMap (j : ℤ) E) =
      (airyScale a)⁻¹ * ψ (uOf E) := by
    intro E hE
    have hE_eq : kappaStar * a - airyScale a * uOf E = E := by
      dsimp only [uOf]; field_simp [hs_pos.ne']; ring
    have hm := hmatch (uOf E) (huOf_maps hE)
    rw [hE_eq] at hm
    have h1 : airyScale a * (φ E * nuTildeDens a (sliceMap (j : ℤ) E)) = ψ (uOf E) := by
      linarith [show φ E * (airyScale a * nuTildeDens a (sliceMap (j : ℤ) E)) =
        airyScale a * (φ E * nuTildeDens a (sliceMap (j : ℤ) E)) by ring]
    rw [← h1, ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
  have hcontE : ContinuousOn (fun E => φ E * nuTildeDens a (sliceMap (j : ℤ) E)) (Icc E_lo E_hi) := by
    have hcu : Continuous uOf := by unfold uOf; fun_prop
    exact (continuousOn_const.mul (hψ_cont.comp hcu.continuousOn huOf_maps)).congr hEq
  have hintE : IntegrableOn (fun E => φ E * nuTildeDens a (sliceMap (j : ℤ) E)) (Icc E_lo E_hi) :=
    hcontE.integrableOn_Icc
  have hnnE : ∀ E, 0 ≤ φ E * nuTildeDens a (sliceMap (j : ℤ) E) :=
    fun E => mul_nonneg (hφ_nn E) (nuTildeDens_nonneg ha _)
  have hlint_eq : ∫⁻ E in Icc E_lo E_hi, ENNReal.ofReal (φ E) * ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E)) =
      ENNReal.ofReal (∫ E in Icc E_lo E_hi, φ E * nuTildeDens a (sliceMap (j : ℤ) E)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hintE (ae_of_all _ hnnE)]
    refine lintegral_congr fun E => (ENNReal.ofReal_mul (hφ_nn E)).symm
  rw [hlint_eq]
  congr 1
  rw [← hinter, integral_energy_change_Icc ha0 hcd hEd.le, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le hcd] at hu
  have h1 := hmatch u hu
  linarith [show airyScale a * (φ (kappaStar * a - airyScale a * u) *
      nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) =
    φ (kappaStar * a - airyScale a * u) *
      (airyScale a * nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) by ring]

private lemma slice_lintegral_to_intervalIntegral_Ico {a : ℝ} (ha : 2 ≤ a) {j : ℕ} {c d : ℝ}
    (hcd : c ≤ d) (hEd : (j : ℝ) < kappaStar * a - airyScale a * d)
    {φ ψ : ℝ → ℝ} (hφ_nn : ∀ E, 0 ≤ φ E)
    (hψ_cont : ContinuousOn ψ (Icc c d)) (hψ_nn : ∀ u ∈ Icc c d, 0 ≤ ψ u)
    (hmatch : ∀ u ∈ Icc c d, φ (kappaStar * a - airyScale a * u) *
      (airyScale a * nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) = ψ u) :
    ∫⁻ E in Ioi (j : ℝ) ∩ Ico (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c),
        ENNReal.ofReal (φ E) * ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E)) =
      ENNReal.ofReal (∫ u in c..d, ψ u) := by
  set E_lo := kappaStar * a - airyScale a * d
  set E_hi := kappaStar * a - airyScale a * c
  have hsub1 : Ico E_lo E_hi ⊆ Ioi (j : ℝ) := fun E hE => lt_of_lt_of_le hEd hE.1
  have hsub2 : Icc E_lo E_hi ⊆ Ioi (j : ℝ) := fun E hE => lt_of_lt_of_le hEd hE.1
  have hae : (Ioi (j : ℝ) ∩ Ico E_lo E_hi : Set ℝ) =ᵐ[volume] Ioi (j : ℝ) ∩ Icc E_lo E_hi := by
    rw [Set.inter_eq_right.2 hsub1, Set.inter_eq_right.2 hsub2]
    exact Ico_ae_eq_Icc
  rw [MeasureTheory.setLIntegral_congr hae]
  exact slice_lintegral_to_intervalIntegral_Icc ha hcd hEd hφ_nn hψ_cont hψ_nn hmatch

/-- **Exact 2D-to-1D box dictionary (absolute value, closed energy interval `Icc`, weighted):**
turns `∫⁻_{E ∈ [E(d), E(c)], |t_L - t_R| ≤ J₀} χ(|J|) |H_n| dν̃_V` into
`ENNReal.ofReal (2 ∑_{j ≤ J₀} airyW j * χ j * ∫_c^d cardySliceRatio a j u * ‖airyHShifted ... u‖ du)`. -/
theorem setLIntegral_nuTildeV_abs_airyHShifted_Icc {a : ℝ} (ha : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) (N M J₀ : ℕ) {c d : ℝ} (hcd : c ≤ d)
    (hJκ : (J₀ : ℝ) ≤ kappaStar * a) (hEd : (J₀ : ℝ) < kappaStar * a - airyScale a * d)
    {χ : ℕ → ℝ} (hχ : ∀ j, 0 ≤ χ j) :
    ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ Icc (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c) ∧
        |p.1 - p.2| ≤ (J₀ : ℝ)},
      ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p|) ∂(nuTildeV a) =
    ENNReal.ofReal (2 * ∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) *
      ∫ u in c..d, cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) := by
  have ha0 : 0 < a := by linarith
  have hF_meas : Measurable (spinEvalT Φ) := (continuous_spinEvalT hΦ).measurable
  have hH_meas : Measurable (nuTildeHn a (spinEvalT Φ) N M) := measurable_nuTildeHn a N M hF_meas
  have hsplit : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p|) =
      ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs) *
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| :=
    fun p => ENNReal.ofReal_mul (hχ _)
  simp_rw [hsplit]
  have habs_m : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hH_meas)
  rw [setLIntegral_nuTildeV_weighted_spin_le a measurableSet_Icc J₀ hχ habs_m
    (fun J E _ => by rw [nuTildeHn_sliceMap_neg])]
  have hterm : ∀ j ∈ Finset.range (J₀ + 1),
      ENNReal.ofReal (airyW j * χ j) *
        (∫⁻ E in Ioi (j : ℝ) ∩ Icc (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c),
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) E)| *
            ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E))) =
      ENNReal.ofReal ((airyW j * χ j) *
        ∫ u in c..d, cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) := by
    intro j hj
    have hjle : (j : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjκ : (j : ℝ) ≤ kappaStar * a := hjle.trans hJκ
    have hjEd : (j : ℝ) < kappaStar * a - airyScale a * d := lt_of_le_of_lt hjle hEd
    have hψ_cont : ContinuousOn (fun u : ℝ => cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖)
        (Icc c d) :=
      (continuousOn_cardySliceRatio ha j hjEd).mul
        (continuousOn_airyHShifted_real ha0 hΦ N M j hjκ hjEd.le).norm
    have hψ_nn : ∀ u ∈ Icc c d, 0 ≤ cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ :=
      fun u _ => mul_nonneg (cardySliceRatio_nonneg ha j u) (norm_nonneg _)
    have hmatch : ∀ u ∈ Icc c d,
        |nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))| *
          (airyScale a * nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) =
        cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
      intro u hu
      have hEu : (j : ℝ) ≤ kappaStar * a - airyScale a * u := by
        have := mul_le_mul_of_nonneg_left hu.2 (airyScale_pos ha0).le; linarith
      exact abs_nuTildeHn_sliceMap_mul_dens_eq ha0 hΦ N M j hjκ hEu
    rw [slice_lintegral_to_intervalIntegral_Icc ha hcd hjEd (fun _ => abs_nonneg _) hψ_cont hψ_nn hmatch,
      ← ENNReal.ofReal_mul (mul_nonneg (airyW_nonneg j) (hχ j))]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  intro j hj
  exact mul_nonneg (mul_nonneg (airyW_nonneg j) (hχ j))
    (intervalIntegral.integral_nonneg hcd fun u _ =>
      mul_nonneg (cardySliceRatio_nonneg ha j u) (norm_nonneg _))

/-- **Exact 2D-to-1D box dictionary (absolute value, half-open energy interval `Ico`, weighted).** -/
theorem setLIntegral_nuTildeV_abs_airyHShifted_Ico {a : ℝ} (ha : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) (N M J₀ : ℕ) {c d : ℝ} (hcd : c ≤ d)
    (hJκ : (J₀ : ℝ) ≤ kappaStar * a) (hEd : (J₀ : ℝ) < kappaStar * a - airyScale a * d)
    {χ : ℕ → ℝ} (hχ : ∀ j, 0 ≤ χ j) :
    ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ Ico (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c) ∧
        |p.1 - p.2| ≤ (J₀ : ℝ)},
      ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p|) ∂(nuTildeV a) =
    ENNReal.ofReal (2 * ∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) *
      ∫ u in c..d, cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) := by
  have ha0 : 0 < a := by linarith
  have hF_meas : Measurable (spinEvalT Φ) := (continuous_spinEvalT hΦ).measurable
  have hH_meas : Measurable (nuTildeHn a (spinEvalT Φ) N M) := measurable_nuTildeHn a N M hF_meas
  have hsplit : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p|) =
      ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs) *
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| :=
    fun p => ENNReal.ofReal_mul (hχ _)
  simp_rw [hsplit]
  have habs_m : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hH_meas)
  rw [setLIntegral_nuTildeV_weighted_spin_le a measurableSet_Ico J₀ hχ habs_m
    (fun J E _ => by rw [nuTildeHn_sliceMap_neg])]
  have hterm : ∀ j ∈ Finset.range (J₀ + 1),
      ENNReal.ofReal (airyW j * χ j) *
        (∫⁻ E in Ioi (j : ℝ) ∩ Ico (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c),
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) E)| *
            ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E))) =
      ENNReal.ofReal ((airyW j * χ j) *
        ∫ u in c..d, cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) := by
    intro j hj
    have hjle : (j : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjκ : (j : ℝ) ≤ kappaStar * a := hjle.trans hJκ
    have hjEd : (j : ℝ) < kappaStar * a - airyScale a * d := lt_of_le_of_lt hjle hEd
    have hψ_cont : ContinuousOn (fun u : ℝ => cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖)
        (Icc c d) :=
      (continuousOn_cardySliceRatio ha j hjEd).mul
        (continuousOn_airyHShifted_real ha0 hΦ N M j hjκ hjEd.le).norm
    have hψ_nn : ∀ u ∈ Icc c d, 0 ≤ cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ :=
      fun u _ => mul_nonneg (cardySliceRatio_nonneg ha j u) (norm_nonneg _)
    have hmatch : ∀ u ∈ Icc c d,
        |nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))| *
          (airyScale a * nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) =
        cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
      intro u hu
      have hEu : (j : ℝ) ≤ kappaStar * a - airyScale a * u := by
        have := mul_le_mul_of_nonneg_left hu.2 (airyScale_pos ha0).le; linarith
      exact abs_nuTildeHn_sliceMap_mul_dens_eq ha0 hΦ N M j hjκ hEu
    rw [slice_lintegral_to_intervalIntegral_Ico ha hcd hjEd (fun _ => abs_nonneg _) hψ_cont hψ_nn hmatch,
      ← ENNReal.ofReal_mul (mul_nonneg (airyW_nonneg j) (hχ j))]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  intro j _
  exact mul_nonneg (mul_nonneg (airyW_nonneg j) (hχ j))
    (intervalIntegral.integral_nonneg hcd fun u _ =>
      mul_nonneg (cardySliceRatio_nonneg ha j u) (norm_nonneg _))

/-- **Exact 2D-to-1D box dictionary (negative part, closed energy interval `Icc`, weighted):**
turns `∫⁻_{E ∈ [E(d), E(c)], |t_L - t_R| ≤ J₀} χ(|J|) (H_n)_- dν̃_V` into
`ENNReal.ofReal (2 ∑_{j ≤ J₀} airyW j * χ j * ∫_c^d cardySliceRatio a j u * max (-(airyHShifted ... u).re) 0 du)`. -/
theorem setLIntegral_nuTildeV_neg_airyHShifted_Icc {a : ℝ} (ha : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) (N M J₀ : ℕ) {c d : ℝ} (hcd : c ≤ d)
    (hJκ : (J₀ : ℝ) ≤ kappaStar * a) (hEd : (J₀ : ℝ) < kappaStar * a - airyScale a * d)
    {χ : ℕ → ℝ} (hχ : ∀ j, 0 ≤ χ j) :
    ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ Icc (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c) ∧
        |p.1 - p.2| ≤ (J₀ : ℝ)},
      ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs * max (-nuTildeHn a (spinEvalT Φ) N M p) 0) ∂(nuTildeV a) =
    ENNReal.ofReal (2 * ∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) *
      ∫ u in c..d, cardySliceRatio a j u * max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0) := by
  have ha0 : 0 < a := by linarith
  have hF_meas : Measurable (spinEvalT Φ) := (continuous_spinEvalT hΦ).measurable
  have hH_meas : Measurable (nuTildeHn a (spinEvalT Φ) N M) := measurable_nuTildeHn a N M hF_meas
  have hsplit : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs * max (-nuTildeHn a (spinEvalT Φ) N M p) 0) =
      ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs) *
        ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M p) 0) :=
    fun p => ENNReal.ofReal_mul (hχ _)
  simp_rw [hsplit]
  have hneg_m : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M p) 0)) :=
    ENNReal.measurable_ofReal.comp (hH_meas.neg.max measurable_const)
  rw [setLIntegral_nuTildeV_weighted_spin_le a measurableSet_Icc J₀ hχ hneg_m
    (fun J E _ => by rw [nuTildeHn_sliceMap_neg])]
  have hterm : ∀ j ∈ Finset.range (J₀ + 1),
      ENNReal.ofReal (airyW j * χ j) *
        (∫⁻ E in Ioi (j : ℝ) ∩ Icc (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c),
          ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) E)) 0) *
            ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E))) =
      ENNReal.ofReal ((airyW j * χ j) *
        ∫ u in c..d, cardySliceRatio a j u * max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0) := by
    intro j hj
    have hjle : (j : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjκ : (j : ℝ) ≤ kappaStar * a := hjle.trans hJκ
    have hjEd : (j : ℝ) < kappaStar * a - airyScale a * d := lt_of_le_of_lt hjle hEd
    have hψ_cont : ContinuousOn (fun u : ℝ => cardySliceRatio a j u *
        max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0) (Icc c d) := by
      have hre : ContinuousOn (fun u : ℝ => (airyHShifted a Φ N M j 0 (u : ℂ)).re) (Icc c d) :=
        Complex.continuous_re.comp_continuousOn (continuousOn_airyHShifted_real ha0 hΦ N M j hjκ hjEd.le)
      exact (continuousOn_cardySliceRatio ha j hjEd).mul
        ((continuous_id.max continuous_const).comp_continuousOn hre.neg)
    have hψ_nn : ∀ u ∈ Icc c d, 0 ≤ cardySliceRatio a j u * max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0 :=
      fun u _ => mul_nonneg (cardySliceRatio_nonneg ha j u) (le_max_right _ _)
    have hmatch : ∀ u ∈ Icc c d,
        max (-nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) 0 *
          (airyScale a * nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) =
        cardySliceRatio a j u * max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0 := by
      intro u hu
      have hEu : (j : ℝ) ≤ kappaStar * a - airyScale a * u := by
        have := mul_le_mul_of_nonneg_left hu.2 (airyScale_pos ha0).le; linarith
      exact max_neg_nuTildeHn_sliceMap_mul_dens_eq ha0 hΦ N M j hjκ hEu
    rw [slice_lintegral_to_intervalIntegral_Icc ha hcd hjEd (fun _ => le_max_right _ _) hψ_cont hψ_nn hmatch,
      ← ENNReal.ofReal_mul (mul_nonneg (airyW_nonneg j) (hχ j))]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  intro j _
  exact mul_nonneg (mul_nonneg (airyW_nonneg j) (hχ j))
    (intervalIntegral.integral_nonneg hcd fun u _ =>
      mul_nonneg (cardySliceRatio_nonneg ha j u) (le_max_right _ _))

/-- **Exact 2D-to-1D box dictionary (negative part, half-open energy interval `Ico`, weighted):**
serves `eq:L29` on `{E_lo ≤ t < T, |t_L - t_R| ≤ J_max}`. -/
theorem setLIntegral_nuTildeV_neg_airyHShifted_Ico {a : ℝ} (ha : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) (N M J₀ : ℕ) {c d : ℝ} (hcd : c ≤ d)
    (hJκ : (J₀ : ℝ) ≤ kappaStar * a) (hEd : (J₀ : ℝ) < kappaStar * a - airyScale a * d)
    {χ : ℕ → ℝ} (hχ : ∀ j, 0 ≤ χ j) :
    ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ Ico (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c) ∧
        |p.1 - p.2| ≤ (J₀ : ℝ)},
      ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs * max (-nuTildeHn a (spinEvalT Φ) N M p) 0) ∂(nuTildeV a) =
    ENNReal.ofReal (2 * ∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) *
      ∫ u in c..d, cardySliceRatio a j u * max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0) := by
  have ha0 : 0 < a := by linarith
  have hF_meas : Measurable (spinEvalT Φ) := (continuous_spinEvalT hΦ).measurable
  have hH_meas : Measurable (nuTildeHn a (spinEvalT Φ) N M) := measurable_nuTildeHn a N M hF_meas
  have hsplit : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs * max (-nuTildeHn a (spinEvalT Φ) N M p) 0) =
      ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs) *
        ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M p) 0) :=
    fun p => ENNReal.ofReal_mul (hχ _)
  simp_rw [hsplit]
  have hneg_m : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M p) 0)) :=
    ENNReal.measurable_ofReal.comp (hH_meas.neg.max measurable_const)
  rw [setLIntegral_nuTildeV_weighted_spin_le a measurableSet_Ico J₀ hχ hneg_m
    (fun J E _ => by rw [nuTildeHn_sliceMap_neg])]
  have hterm : ∀ j ∈ Finset.range (J₀ + 1),
      ENNReal.ofReal (airyW j * χ j) *
        (∫⁻ E in Ioi (j : ℝ) ∩ Ico (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c),
          ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) E)) 0) *
            ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E))) =
      ENNReal.ofReal ((airyW j * χ j) *
        ∫ u in c..d, cardySliceRatio a j u * max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0) := by
    intro j hj
    have hjle : (j : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjκ : (j : ℝ) ≤ kappaStar * a := hjle.trans hJκ
    have hjEd : (j : ℝ) < kappaStar * a - airyScale a * d := lt_of_le_of_lt hjle hEd
    have hψ_cont : ContinuousOn (fun u : ℝ => cardySliceRatio a j u *
        max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0) (Icc c d) := by
      have hre : ContinuousOn (fun u : ℝ => (airyHShifted a Φ N M j 0 (u : ℂ)).re) (Icc c d) :=
        Complex.continuous_re.comp_continuousOn (continuousOn_airyHShifted_real ha0 hΦ N M j hjκ hjEd.le)
      exact (continuousOn_cardySliceRatio ha j hjEd).mul
        ((continuous_id.max continuous_const).comp_continuousOn hre.neg)
    have hψ_nn : ∀ u ∈ Icc c d, 0 ≤ cardySliceRatio a j u * max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0 :=
      fun u _ => mul_nonneg (cardySliceRatio_nonneg ha j u) (le_max_right _ _)
    have hmatch : ∀ u ∈ Icc c d,
        max (-nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) 0 *
          (airyScale a * nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) =
        cardySliceRatio a j u * max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0 := by
      intro u hu
      have hEu : (j : ℝ) ≤ kappaStar * a - airyScale a * u := by
        have := mul_le_mul_of_nonneg_left hu.2 (airyScale_pos ha0).le; linarith
      exact max_neg_nuTildeHn_sliceMap_mul_dens_eq ha0 hΦ N M j hjκ hEu
    rw [slice_lintegral_to_intervalIntegral_Ico ha hcd hjEd (fun _ => le_max_right _ _) hψ_cont hψ_nn hmatch,
      ← ENNReal.ofReal_mul (mul_nonneg (airyW_nonneg j) (hχ j))]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  intro j _
  exact mul_nonneg (mul_nonneg (airyW_nonneg j) (hχ j))
    (intervalIntegral.integral_nonneg hcd fun u _ =>
      mul_nonneg (cardySliceRatio_nonneg ha j u) (le_max_right _ _))

/-- **Exact 2D-to-1D box dictionary (signed Bochner integral, closed energy interval `Icc`, weighted):**
integrability on the finite-spin compact energy box is automatic; turns
`∫_{E ∈ [E(d), E(c)], |t_L - t_R| ≤ J₀} χ(|J|) H_n dν̃_V` into
`2 ∑_{j ≤ J₀} airyW j * χ j * ∫_c^d cardySliceRatio a j u * (airyHShifted ... u).re du`. -/
theorem setIntegral_nuTildeV_signed_airyHShifted_Icc {a : ℝ} (ha : 2 ≤ a)
    {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) (N M J₀ : ℕ) {c d : ℝ} (hcd : c ≤ d)
    (hJκ : (J₀ : ℝ) ≤ kappaStar * a) (hEd : (J₀ : ℝ) < kappaStar * a - airyScale a * d)
    {χ : ℕ → ℝ} (hχ : ∀ j, 0 ≤ χ j) :
    ∫ p in {p : ℝ × ℝ | p.1 + p.2 ∈ Icc (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c) ∧
        |p.1 - p.2| ≤ (J₀ : ℝ)},
      χ (round (p.1 - p.2)).natAbs * nuTildeHn a (spinEvalT Φ) N M p ∂(nuTildeV a) =
    2 * ∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) *
      ∫ u in c..d, cardySliceRatio a j u * (airyHShifted a Φ N M j 0 (u : ℂ)).re := by
  have ha0 : 0 < a := by linarith
  have hF_meas : Measurable (spinEvalT Φ) := (continuous_spinEvalT hΦ).measurable
  have hH_meas : Measurable (nuTildeHn a (spinEvalT Φ) N M) := measurable_nuTildeHn a N M hF_meas
  have hχ_meas : Measurable (fun p : ℝ × ℝ => χ (round (p.1 - p.2)).natAbs) := by
    have hr : Measurable (fun p : ℝ × ℝ => round (p.1 - p.2)) := by
      simp only [round_eq]
      exact Int.measurable_floor.comp ((measurable_fst.sub measurable_snd).add_const _)
    exact (Measurable.of_discrete (f := fun n : ℤ => χ n.natAbs)).comp hr
  have hint : IntegrableOn (fun p : ℝ × ℝ =>
      χ (round (p.1 - p.2)).natAbs * nuTildeHn a (spinEvalT Φ) N M p)
      {p : ℝ × ℝ | p.1 + p.2 ∈ Icc (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c) ∧
        |p.1 - p.2| ≤ (J₀ : ℝ)} (nuTildeV a) := by
    refine ⟨(hχ_meas.mul hH_meas).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hcongr : ∀ p : ℝ × ℝ, ‖χ (round (p.1 - p.2)).natAbs * nuTildeHn a (spinEvalT Φ) N M p‖ₑ =
        ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p|) := by
      intro p
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hχ _)]
    simp_rw [hcongr]
    rw [setLIntegral_nuTildeV_abs_airyHShifted_Icc ha hΦ N M J₀ hcd hJκ hEd hχ]
    exact ENNReal.ofReal_lt_top
  rw [(setIntegral_nuTildeV_weighted_spin_le ha measurableSet_Icc J₀ hχ hH_meas
    (fun J E _ => nuTildeHn_sliceMap_neg a _ N M J E) hint).2]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : (j : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjκ : (j : ℝ) ≤ kappaStar * a := hjle.trans hJκ
  have hjEd : (j : ℝ) < kappaStar * a - airyScale a * d := lt_of_le_of_lt hjle hEd
  congr 1
  rw [integral_energy_change_Icc ha0 hcd hjEd.le, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le hcd] at hu
  have hEu : (j : ℝ) ≤ kappaStar * a - airyScale a * u := by
    have := mul_le_mul_of_nonneg_left hu.2 (airyScale_pos ha0).le; linarith
  have h1 := nuTildeHn_sliceMap_mul_dens_eq ha0 hΦ N M j hjκ hEu
  linarith [show airyScale a * (nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u)) *
      nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) =
    nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u)) *
      (airyScale a * nuTildeDens a (sliceMap (j : ℤ) (kappaStar * a - airyScale a * u))) by ring]

/-! ### Section 6: Headline consumer theorems for `L8Limit` (`l1`, `neg`, `nontriv`, `signed`) -/

private lemma natAbs_round_le_of_abs_le {x : ℝ} {J : ℕ} (hx : |x| ≤ (J : ℝ)) :
    (round x).natAbs ≤ J := by
  have h1 := abs_le.1 hx
  have hup : round x ≤ (J : ℤ) := by
    rw [round_eq, Int.floor_le_iff]
    push_cast; linarith
  have hlo : -(J : ℤ) ≤ round x := by
    rw [round_eq, Int.le_floor]
    push_cast; linarith
  have habs : |round x| ≤ (J : ℤ) := abs_le.2 ⟨hlo, hup⟩
  omega

private lemma continuousOn_sum_local {α ι β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : (fun x => ∑ k ∈ insert i s, f k x) = fun x => f i x + ∑ k ∈ s, f k x := by
      ext x; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma intervalIntegral_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : (fun x => ∑ k ∈ insert i s, f k x) = fun x => f i x + ∑ k ∈ s, f k x := by
      ext x; exact Finset.sum_insert hi
    rw [h1, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_sum_local s fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)), Finset.sum_insert hi]

/-- **Headline (`spinnotes:L8`, serves `L8Limit.l1` and the Cardy-error control in `L8Limit.signed`):**
from the `eq:L28`(1) absolute-mass bound `∫⁻_{t ≤ 10 a} |H_n| dν̃_V ≤ ofReal M_abs` and a uniform
lower bound `c_lo ≤ cardySliceRatio a j u` on `j ≤ J₀`, `u ∈ [c, d]` (with `E(d) > J₀` and
`E(c) ≤ 10 a`), both the summed slice `L¹` mass and the `L¹` norm of `rowSum` are at most
`M_abs / (2 * c_lo)`. -/
theorem l8_slice_l1_le {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M J₀ : ℕ) {c d M_abs c_lo : ℝ} (hcd : c ≤ d) (hM0 : 0 ≤ M_abs) (hclo : 0 < c_lo)
    (hJκ : (J₀ : ℝ) ≤ kappaStar * a) (hEd : (J₀ : ℝ) < kappaStar * a - airyScale a * d)
    (hEc : kappaStar * a - airyScale a * c ≤ 10 * a)
    {χ : ℕ → ℝ} (hχ0 : ∀ j, 0 ≤ χ j) (hχ1 : ∀ j ≤ J₀, χ j ≤ 1)
    (hcardy : ∀ j ≤ J₀, ∀ u ∈ Icc c d, c_lo ≤ cardySliceRatio a j u)
    (habs : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) ≤ ENNReal.ofReal M_abs) :
    (∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) *
      ∫ u in c..d, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ ≤ M_abs / (2 * c_lo)) ∧
    (∫ u in c..d, ‖rowSum (J₀ + 1) (fun j => airyW j * χ j)
        (fun j => airyHShifted a Φ N M j 0) (u : ℂ)‖ ≤ M_abs / (2 * c_lo)) := by
  have ha0 : 0 < a := by linarith
  -- Compare `2 * c_lo * ∑ ≤ 2 * ∑ cardySliceRatio * ‖H_j‖ = ∫⁻_{box} χ |H_n| ≤ ∫⁻_{t ≤ 10a} |H_n| ≤ M_abs`
  have hbox_le : ENNReal.ofReal (2 * ∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) *
        ∫ u in c..d, cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) ≤
      ENNReal.ofReal M_abs := by
    rw [← setLIntegral_nuTildeV_abs_airyHShifted_Icc ha hΦ N M J₀ hcd hJκ hEd hχ0]
    calc ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ Icc (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c) ∧
            |p.1 - p.2| ≤ (J₀ : ℝ)},
          ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p|) ∂(nuTildeV a)
        ≤ ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ Icc (kappaStar * a - airyScale a * d) (kappaStar * a - airyScale a * c) ∧
            |p.1 - p.2| ≤ (J₀ : ℝ)},
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) := by
            refine setLIntegral_mono' ?_ fun p hp => ENNReal.ofReal_le_ofReal ?_
            · exact ((measurable_fst.add measurable_snd) measurableSet_Icc).inter
                (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)) measurable_const)
            · have hle : χ (round (p.1 - p.2)).natAbs ≤ 1 := hχ1 _ (natAbs_round_le_of_abs_le hp.2)
              exact mul_le_of_le_one_left (abs_nonneg _) hle
      _ ≤ ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
          ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) :=
          lintegral_mono_set fun p hp => hp.1.2.trans hEc
      _ ≤ ENNReal.ofReal M_abs := habs
  have hreal_box : 2 * ∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) *
        ∫ u in c..d, cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ ≤ M_abs :=
    (ENNReal.ofReal_le_ofReal_iff hM0).1 hbox_le
  have hsum_le : 2 * c_lo * ∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) *
        ∫ u in c..d, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ ≤ M_abs := by
    refine le_trans ?_ hreal_box
    rw [mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by norm_num)
    have hjle : j ≤ J₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjr : (j : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hjle
    have hcontH : ContinuousOn (fun u : ℝ => ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) (Icc c d) :=
      (continuousOn_airyHShifted_real ha0 hΦ N M j (hjr.trans hJκ) (lt_of_le_of_lt hjr hEd).le).norm
    have hcontR : ContinuousOn (fun u : ℝ => cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖)
        (Icc c d) :=
      (continuousOn_cardySliceRatio ha j (lt_of_le_of_lt hjr hEd)).mul hcontH
    rw [show c_lo * ((airyW j * χ j) * ∫ u in c..d, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) =
        (airyW j * χ j) * (c_lo * ∫ u in c..d, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (airyW_nonneg j) (hχ0 j))
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hcd
      (hcontH.intervalIntegrable_of_Icc hcd |>.const_mul c_lo)
      (hcontR.intervalIntegrable_of_Icc hcd)
      fun u hu => mul_le_mul_of_nonneg_right (hcardy j hjle u hu) (norm_nonneg _)
  have h1 : ∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) *
      ∫ u in c..d, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ ≤ M_abs / (2 * c_lo) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  refine ⟨h1, ?_⟩
  have hcont_j : ∀ j ∈ Finset.range (J₀ + 1),
      ContinuousOn (fun u : ℝ => airyHShifted a Φ N M j 0 (u : ℂ)) (Icc c d) := fun j hj => by
    have hjr : (j : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact continuousOn_airyHShifted_real ha0 hΦ N M j (hjr.trans hJκ) (lt_of_le_of_lt hjr hEd).le
  have hcont_row : ContinuousOn (fun u : ℝ =>
      ‖rowSum (J₀ + 1) (fun j => airyW j * χ j) (fun j => airyHShifted a Φ N M j 0) (u : ℂ)‖) (Icc c d) := by
    unfold rowSum
    exact (continuousOn_sum_local _ fun j hj => continuousOn_const.mul (hcont_j j hj)).norm
  have hcont_sum : ContinuousOn (fun u : ℝ =>
      ∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) (Icc c d) :=
    continuousOn_sum_local _ fun j hj => continuousOn_const.mul (hcont_j j hj).norm
  calc ∫ u in c..d, ‖rowSum (J₀ + 1) (fun j => airyW j * χ j)
          (fun j => airyHShifted a Φ N M j 0) (u : ℂ)‖
      ≤ ∫ u in c..d, ∑ j ∈ Finset.range (J₀ + 1),
          (airyW j * χ j) * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
        refine intervalIntegral.integral_mono_on hcd (hcont_row.intervalIntegrable_of_Icc hcd)
          (hcont_sum.intervalIntegrable_of_Icc hcd) fun u _ => ?_
        unfold rowSum
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (airyW_nonneg j) (hχ0 j))]
    _ = ∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) *
          ∫ u in c..d, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
        rw [intervalIntegral_sum_local _ fun j hj =>
          ((hcont_j j hj).norm.intervalIntegrable_of_Icc hcd).const_mul _]
        refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
    _ ≤ M_abs / (2 * c_lo) := h1

/-- **Headline (`spinnotes:L8`, serves `L8Limit.neg`):**
from the `eq:L28`(3) feasible-band negative-mass bound
`∫⁻_{T ≤ t ≤ 10 a} (H_n)_- dν̃_V ≤ ofReal B_neg` (with `T = κ_* a - s_a u₁`) and a uniform
lower bound `c_lo ≤ cardySliceRatio a j u` on `j ≤ J₀`, `u ∈ [c, u₁]` (with `J₀ < T` and
`κ_* a - s_a c ≤ 10 a`), the weighted negative-part integral satisfies
`∑_{j ≤ J₀} (airyW j * χ j) * ∫_c^{u₁} max (-(airyHShifted ... u).re) 0 ≤ B_neg / (2 * c_lo)`. -/
theorem l8_slice_neg_le {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M J₀ : ℕ) {c u₁ B_neg c_lo : ℝ} (hcu : c ≤ u₁) (hB0 : 0 ≤ B_neg) (hclo : 0 < c_lo)
    (hJκ : (J₀ : ℝ) ≤ kappaStar * a) (hET : (J₀ : ℝ) < kappaStar * a - airyScale a * u₁)
    (hEc : kappaStar * a - airyScale a * c ≤ 10 * a)
    {χ : ℕ → ℝ} (hχ0 : ∀ j, 0 ≤ χ j) (hχ1 : ∀ j ≤ J₀, χ j ≤ 1)
    (hcardy : ∀ j ≤ J₀, ∀ u ∈ Icc c u₁, c_lo ≤ cardySliceRatio a j u)
    (hneg : ∫⁻ p in {p : ℝ × ℝ | kappaStar * a - airyScale a * u₁ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 10 * a},
        ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M p) 0) ∂(nuTildeV a) ≤ ENNReal.ofReal B_neg) :
    ∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) *
      ∫ u in c..u₁, max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0 ≤ B_neg / (2 * c_lo) := by
  have ha0 : 0 < a := by linarith
  have hbox_le : ENNReal.ofReal (2 * ∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) *
        ∫ u in c..u₁, cardySliceRatio a j u * max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0) ≤
      ENNReal.ofReal B_neg := by
    rw [← setLIntegral_nuTildeV_neg_airyHShifted_Icc ha hΦ N M J₀ hcu hJκ hET hχ0]
    calc ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ Icc (kappaStar * a - airyScale a * u₁) (kappaStar * a - airyScale a * c) ∧
            |p.1 - p.2| ≤ (J₀ : ℝ)},
          ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs * max (-nuTildeHn a (spinEvalT Φ) N M p) 0) ∂(nuTildeV a)
        ≤ ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ∈ Icc (kappaStar * a - airyScale a * u₁) (kappaStar * a - airyScale a * c) ∧
            |p.1 - p.2| ≤ (J₀ : ℝ)},
          ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M p) 0) ∂(nuTildeV a) := by
            refine setLIntegral_mono' ?_ fun p hp => ENNReal.ofReal_le_ofReal ?_
            · exact ((measurable_fst.add measurable_snd) measurableSet_Icc).inter
                (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)) measurable_const)
            · exact mul_le_of_le_one_left (le_max_right _ _) (hχ1 _ (natAbs_round_le_of_abs_le hp.2))
      _ ≤ ∫⁻ p in {p : ℝ × ℝ | kappaStar * a - airyScale a * u₁ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 10 * a},
          ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M p) 0) ∂(nuTildeV a) :=
          lintegral_mono_set fun p hp => ⟨hp.1.1, hp.1.2.trans hEc⟩
      _ ≤ ENNReal.ofReal B_neg := hneg
  have hreal_box : 2 * ∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) *
        ∫ u in c..u₁, cardySliceRatio a j u * max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0 ≤ B_neg :=
    (ENNReal.ofReal_le_ofReal_iff hB0).1 hbox_le
  have hsum_le : 2 * c_lo * ∑ j ∈ Finset.range (J₀ + 1), (airyW j * χ j) *
        ∫ u in c..u₁, max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0 ≤ B_neg := by
    refine le_trans ?_ hreal_box
    rw [mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by norm_num)
    have hjle : j ≤ J₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjr : (j : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hjle
    have hcontN : ContinuousOn (fun u : ℝ => max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0) (Icc c u₁) :=
      (continuous_id.max continuous_const).comp_continuousOn
        (Complex.continuous_re.comp_continuousOn
          (continuousOn_airyHShifted_real ha0 hΦ N M j (hjr.trans hJκ) (lt_of_le_of_lt hjr hET).le)).neg
    have hcontR : ContinuousOn (fun u : ℝ => cardySliceRatio a j u *
        max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0) (Icc c u₁) :=
      (continuousOn_cardySliceRatio ha j (lt_of_le_of_lt hjr hET)).mul hcontN
    rw [show c_lo * ((airyW j * χ j) * ∫ u in c..u₁, max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0) =
        (airyW j * χ j) * (c_lo * ∫ u in c..u₁, max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (airyW_nonneg j) (hχ0 j))
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hcu
      (hcontN.intervalIntegrable_of_Icc hcu |>.const_mul c_lo)
      (hcontR.intervalIntegrable_of_Icc hcu)
      fun u hu => mul_le_mul_of_nonneg_right (hcardy j hjle u hu) (le_max_right _ _)
  rw [le_div_iff₀ (by positivity)]; linarith

/-- **Headline (`eq:L29`, `spinnotes:L8`, serves `L8Limit.nontriv`):**
from the `eq:L28`(4) gap-mass lower bound `ofReal m_lo ≤ ∫⁻_{t < T} (H_n)_- dν̃_V` and the
`SpinZL6Localisation` complement bound `∫⁻_{{t < T} \ Box} |H_n| dν̃_V ≤ ofReal B_out` (with
`T = κ_* a - s_a u₁`, `E_lo = κ_* a - s_a u_hi`, `u₁ ≤ u_hi`, `J_max < E_lo`, and
`cardySliceRatio ≤ c_hi` on `j ≤ J_max`, `u ∈ [u₁, u_hi]`):
1. (`eq:L29`, weighted negative mass in the box):
   `(m_lo - B_out) / 2 ≤ ∑_{j ≤ J_max} airyW j * ∫_{u₁}^{u_hi} cardySliceRatio a j u * max (-(H̃_j u).re) 0`;
2. (absolute mass in the box):
   `(m_lo - B_out) / (2 * c_hi) ≤ ∑_{j ≤ J_max} airyW j * ∫_{u₁}^{u_hi} ‖H̃_j u‖`;
3. (`L8Limit.nontriv` split at `R`, for any `-R ≤ u₁ ≤ R ≤ u_hi`, `J_max ≤ J₁`, and taper `χ`
   with `0 ≤ χ j` and `χ j = 1` for `j ≤ J_max`):
   `(m_lo - B_out) / (2 * c_hi) - ∑_{j ≤ J_max} airyW j * ∫_R^{u_hi} ‖H̃_j u‖ ≤ ∑_{j ≤ J₁} (airyW j * χ j) * ∫_{-R}^R ‖H̃_j u‖`. -/
theorem l8_slice_eqL29_and_nontriv {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M J_max J₁ : ℕ) (hJ : J_max ≤ J₁) {u₁ u_hi R m_lo B_out c_hi : ℝ}
    (hRu1 : -R ≤ u₁) (hu1R : u₁ ≤ R) (hRhi : R ≤ u_hi) (hBout : 0 ≤ B_out) (hchi : 0 < c_hi)
    (hJκ : (J_max : ℝ) ≤ kappaStar * a) (hElo : (J_max : ℝ) < kappaStar * a - airyScale a * u_hi)
    {χ : ℕ → ℝ} (hχ0 : ∀ j, 0 ≤ χ j) (hχ1 : ∀ j ≤ J_max, χ j = 1)
    (hcardy : ∀ j ≤ J_max, ∀ u ∈ Icc u₁ u_hi, cardySliceRatio a j u ≤ c_hi)
    (hneg_lo : ENNReal.ofReal m_lo ≤
      ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < kappaStar * a - airyScale a * u₁},
        ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M p) 0) ∂(nuTildeV a))
    (hout : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < kappaStar * a - airyScale a * u₁ ∧
        ¬ (|p.1 - p.2| ≤ (J_max : ℝ) ∧ kappaStar * a - airyScale a * u_hi ≤ p.1 + p.2)},
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) ≤ ENNReal.ofReal B_out) :
    ((m_lo - B_out) / 2 ≤ ∑ j ∈ Finset.range (J_max + 1), airyW j *
      ∫ u in u₁..u_hi, cardySliceRatio a j u * max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0) ∧
    ((m_lo - B_out) / (2 * c_hi) ≤ ∑ j ∈ Finset.range (J_max + 1), airyW j *
      ∫ u in u₁..u_hi, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) ∧
    ((m_lo - B_out) / (2 * c_hi) -
        ∑ j ∈ Finset.range (J_max + 1), airyW j * ∫ u in R..u_hi, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ ≤
      ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) := by
  have ha0 : 0 < a := by linarith
  have hu1hi : u₁ ≤ u_hi := hu1R.trans hRhi
  have hF_meas : Measurable (spinEvalT Φ) := (continuous_spinEvalT hΦ).measurable
  have hH_meas : Measurable (nuTildeHn a (spinEvalT Φ) N M) := measurable_nuTildeHn a N M hF_meas
  set T := kappaStar * a - airyScale a * u₁
  set E_lo := kappaStar * a - airyScale a * u_hi
  have hneg_m : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M p) 0)) :=
    ENNReal.measurable_ofReal.comp (hH_meas.neg.max measurable_const)
  -- Step 1: box + complement split of `{t < T}`
  have hsplit := setLIntegral_nuTildeV_lt_eq_box_add_compl a T E_lo J_max hneg_m
    (fun J E _ => by rw [nuTildeHn_sliceMap_neg])
  have hbox_eq : 2 * ∑ j ∈ Finset.range (J_max + 1), ENNReal.ofReal (airyW j) *
        (∫⁻ E in Ioi (j : ℝ) ∩ Ico E_lo T,
          ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M (sliceMap (j : ℤ) E)) 0) *
            ENNReal.ofReal (nuTildeDens a (sliceMap (j : ℤ) E))) =
      ENNReal.ofReal (2 * ∑ j ∈ Finset.range (J_max + 1), airyW j *
        ∫ u in u₁..u_hi, cardySliceRatio a j u * max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0) := by
    have h1 := setLIntegral_nuTildeV_neg_airyHShifted_Ico ha hΦ N M J_max hu1hi hJκ hElo
      (χ := fun _ => 1) (fun _ => zero_le_one)
    simp only [one_mul, mul_one] at h1
    have h2 := setLIntegral_nuTildeV_energy_spin_le a (S := Ico E_lo T) measurableSet_Ico J_max hneg_m
      (fun J E _ => by rw [nuTildeHn_sliceMap_neg])
    exact h2.symm.trans h1
  have hcompl_le : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T ∧ ¬ (|p.1 - p.2| ≤ (J_max : ℝ) ∧ E_lo ≤ p.1 + p.2)},
        ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M p) 0) ∂(nuTildeV a) ≤ ENNReal.ofReal B_out := by
    refine le_trans (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_) hout
    exact max_le (neg_le_abs _) (abs_nonneg _)
  set S_neg := ∑ j ∈ Finset.range (J_max + 1), airyW j *
      ∫ u in u₁..u_hi, cardySliceRatio a j u * max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0
  have hS_neg_nn : 0 ≤ S_neg := Finset.sum_nonneg fun j _ =>
    mul_nonneg (airyW_nonneg j) (intervalIntegral.integral_nonneg hu1hi fun u _ =>
      mul_nonneg (cardySliceRatio_nonneg ha j u) (le_max_right _ _))
  have hmlo_le : m_lo ≤ 2 * S_neg + B_out := by
    have hENN : ENNReal.ofReal m_lo ≤ ENNReal.ofReal (2 * S_neg + B_out) := by
      rw [ENNReal.ofReal_add (by positivity) hBout]
      calc ENNReal.ofReal m_lo
          ≤ ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T},
              ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M p) 0) ∂(nuTildeV a) := hneg_lo
        _ = ENNReal.ofReal (2 * S_neg) +
              ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < T ∧ ¬ (|p.1 - p.2| ≤ (J_max : ℝ) ∧ E_lo ≤ p.1 + p.2)},
                ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M p) 0) ∂(nuTildeV a) := by
            rw [hsplit, hbox_eq]
        _ ≤ ENNReal.ofReal (2 * S_neg) + ENNReal.ofReal B_out := add_le_add le_rfl hcompl_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hENN
  have hpart1 : (m_lo - B_out) / 2 ≤ S_neg := by linarith
  -- Step 2: bound `cardySliceRatio * max (-(H̃_j).re) 0 ≤ c_hi * ‖H̃_j‖`
  have hS_le_abs : S_neg ≤ c_hi * ∑ j ∈ Finset.range (J_max + 1), airyW j *
      ∫ u in u₁..u_hi, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjle : j ≤ J_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjr : (j : ℝ) ≤ (J_max : ℝ) := by exact_mod_cast hjle
    have hcontH := continuousOn_airyHShifted_real (c := u₁) ha0 hΦ N M j (hjr.trans hJκ)
      (lt_of_le_of_lt hjr hElo).le
    have hcontN : ContinuousOn (fun u : ℝ => cardySliceRatio a j u *
        max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0) (Icc u₁ u_hi) :=
      (continuousOn_cardySliceRatio ha j (lt_of_le_of_lt hjr hElo)).mul
        ((continuous_id.max continuous_const).comp_continuousOn
          (Complex.continuous_re.comp_continuousOn hcontH).neg)
    rw [show c_hi * (airyW j * ∫ u in u₁..u_hi, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) =
        airyW j * (c_hi * ∫ u in u₁..u_hi, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (airyW_nonneg j)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hu1hi (hcontN.intervalIntegrable_of_Icc hu1hi)
      ((hcontH.norm.intervalIntegrable_of_Icc hu1hi).const_mul c_hi) fun u hu => ?_
    have hmax_le : max (-(airyHShifted a Φ N M j 0 (u : ℂ)).re) 0 ≤ ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ :=
      max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _)
    exact mul_le_mul (hcardy j hjle u hu) hmax_le (le_max_right _ _) hchi.le
  have hpart2 : (m_lo - B_out) / (2 * c_hi) ≤ ∑ j ∈ Finset.range (J_max + 1), airyW j *
      ∫ u in u₁..u_hi, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
    rw [div_le_iff₀ (by positivity)]
    have : m_lo - B_out ≤ 2 * S_neg := by linarith
    nlinarith
  -- Step 3: split `[u₁, u_hi]` into `[u₁, R] ⊆ [-R, R]` and `[R, u_hi]`, then enlarge `J_max` to `J₁`
  have hsplit_R : ∑ j ∈ Finset.range (J_max + 1), airyW j *
        ∫ u in u₁..u_hi, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ ≤
      (∑ j ∈ Finset.range (J_max + 1), airyW j * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) +
      (∑ j ∈ Finset.range (J_max + 1), airyW j * ∫ u in R..u_hi, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjle : j ≤ J_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjr : (j : ℝ) ≤ (J_max : ℝ) := by exact_mod_cast hjle
    have hcont_full : ContinuousOn (fun u : ℝ => ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) (Icc (-R) u_hi) :=
      (continuousOn_airyHShifted_real ha0 hΦ N M j (hjr.trans hJκ) (lt_of_le_of_lt hjr hElo).le).norm
    have hI1 : IntervalIntegrable (fun u : ℝ => ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) volume u₁ R :=
      (hcont_full.mono (Icc_subset_Icc hRu1 hRhi)).intervalIntegrable_of_Icc hu1R
    have hI2 : IntervalIntegrable (fun u : ℝ => ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) volume R u_hi :=
      (hcont_full.mono (Icc_subset_Icc (hRu1.trans hu1R) le_rfl)).intervalIntegrable_of_Icc hRhi
    have hI3 : IntervalIntegrable (fun u : ℝ => ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) volume (-R) u₁ :=
      (hcont_full.mono (Icc_subset_Icc le_rfl hu1hi)).intervalIntegrable_of_Icc hRu1
    rw [← mul_add, ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (airyW_nonneg j)
    rw [← intervalIntegral.integral_add_adjacent_intervals hI3 hI1]
    have hnn : 0 ≤ ∫ u in (-R)..u₁, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ :=
      intervalIntegral.integral_nonneg hRu1 fun _ _ => norm_nonneg _
    linarith
  have hsub_sum : ∑ j ∈ Finset.range (J_max + 1), airyW j *
        ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ ≤
      ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
        ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
    have hsub : Finset.range (J_max + 1) ⊆ Finset.range (J₁ + 1) :=
      Finset.range_mono (Nat.succ_le_succ hJ)
    calc ∑ j ∈ Finset.range (J_max + 1), airyW j * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖
        = ∑ j ∈ Finset.range (J_max + 1), (airyW j * χ j) * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ :=
          Finset.sum_congr rfl fun j hj => by rw [hχ1 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_one]
      _ ≤ ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
            mul_nonneg (mul_nonneg (airyW_nonneg j) (hχ0 j))
              (intervalIntegral.integral_nonneg (hRu1.trans hu1R) fun _ _ => norm_nonneg _)
  exact ⟨hpart1, hpart2, by linarith⟩

/-- **Omitted negative-mass bound on `{t ≤ 10 a}` (`spinnotes:L8`, `spinnotes:L8a`):**
with `W = {p | p.1 + p.2 ∈ [κ_* a - s_a R, κ_* a + s_a R] ∧ |p.1 - p.2| ≤ J₁}` and retention
weight `α = W.indicator (fun p => χ (round (p.1 - p.2)).natAbs)` (`0 ≤ χ ≤ 1` on `j ≤ J₁`,
`χ = 1` on `j ≤ J_max`), the omitted negative mass satisfies
```
∫_{t ≤ 10 a} (1 - α) * max (-H_n) 0 dν̃_V
  ≤ B_neg + B_out + 2 * c_hi * ∑_{j ≤ J_max} airyW j * ∫_R^{u_hi} ‖H̃_j‖.
``` -/
theorem l8_slice_omitted_neg_le {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M J_max J₁ : ℕ) (hJ : J_max ≤ J₁) {R u₁ u_hi M_abs B_neg B_out c_hi : ℝ}
    (hRu1 : -R ≤ u₁) (hRhi : R ≤ u_hi)
    (hBneg0 : 0 ≤ B_neg) (hBout0 : 0 ≤ B_out) (hchi : 0 < c_hi)
    (hJ1κ : (J₁ : ℝ) ≤ kappaStar * a)
    (hElo : (J_max : ℝ) < kappaStar * a - airyScale a * u_hi)
    {χ : ℕ → ℝ} (hχ0 : ∀ j, 0 ≤ χ j) (hχ_le1 : ∀ j ≤ J₁, χ j ≤ 1) (hχ_eq1 : ∀ j ≤ J_max, χ j = 1)
    (hcardy_lobe : ∀ j ≤ J_max, ∀ u ∈ Icc R u_hi, cardySliceRatio a j u ≤ c_hi)
    (habs : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) ≤ ENNReal.ofReal M_abs)
    (hneg_hi : ∫⁻ p in {p : ℝ × ℝ | kappaStar * a - airyScale a * u₁ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 10 * a},
        ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M p) 0) ∂(nuTildeV a) ≤ ENNReal.ofReal B_neg)
    (hout : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < kappaStar * a - airyScale a * u₁ ∧
        ¬ (|p.1 - p.2| ≤ (J_max : ℝ) ∧ kappaStar * a - airyScale a * u_hi ≤ p.1 + p.2)},
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) ≤ ENNReal.ofReal B_out) :
    ∫ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
        (1 - {p : ℝ × ℝ | p.1 + p.2 ∈ Icc (kappaStar * a - airyScale a * R)
            (kappaStar * a - airyScale a * (-R)) ∧ |p.1 - p.2| ≤ (J₁ : ℝ)}.indicator
          (fun p => χ (round (p.1 - p.2)).natAbs) p) *
          max (-nuTildeHn a (spinEvalT Φ) N M p) 0 ∂(nuTildeV a) ≤
      B_neg + B_out +
        2 * c_hi * ∑ j ∈ Finset.range (J_max + 1), airyW j *
          ∫ u in R..u_hi, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
  have ha0 : 0 < a := by linarith
  have hs_pos : 0 < airyScale a := airyScale_pos ha0
  have hF_meas : Measurable (spinEvalT Φ) := (continuous_spinEvalT hΦ).measurable
  have hH_meas : Measurable (nuTildeHn a (spinEvalT Φ) N M) := measurable_nuTildeHn a N M hF_meas
  set Hn := nuTildeHn a (spinEvalT Φ) N M
  set S10 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a}
  set T := kappaStar * a - airyScale a * u₁
  set E_lo := kappaStar * a - airyScale a * u_hi
  set E_Rlo := kappaStar * a - airyScale a * R
  set E_Rhi := kappaStar * a - airyScale a * (-R)
  set W : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ∈ Icc E_Rlo E_Rhi ∧ |p.1 - p.2| ≤ (J₁ : ℝ)}
  have hS10m : MeasurableSet S10 := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hWm : MeasurableSet W :=
    ((measurable_fst.add measurable_snd) measurableSet_Icc).inter
      (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)) measurable_const)
  let α : ℝ × ℝ → ℝ := W.indicator (fun p => χ (round (p.1 - p.2)).natAbs)
  have hχ_meas : Measurable (fun p : ℝ × ℝ => χ (round (p.1 - p.2)).natAbs) := by
    have hr : Measurable (fun p : ℝ × ℝ => round (p.1 - p.2)) := by
      simp only [round_eq]
      exact Int.measurable_floor.comp ((measurable_fst.sub measurable_snd).add_const _)
    exact (Measurable.of_discrete (f := fun n : ℤ => χ n.natAbs)).comp hr
  have hα_meas : Measurable α := hχ_meas.indicator hWm
  have hα01 : ∀ p, 0 ≤ α p ∧ α p ≤ 1 := by
    intro p
    by_cases hp : p ∈ W
    · simp only [α, Set.indicator_of_mem hp]
      exact ⟨hχ0 _, hχ_le1 _ (natAbs_round_le_of_abs_le hp.2)⟩
    · simp only [α, Set.indicator_of_notMem hp]; exact ⟨le_rfl, zero_le_one⟩
  have hHn_int : IntegrableOn Hn S10 (nuTildeV a) := by
    refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hcongr : ∀ p, ‖Hn p‖ₑ = ENNReal.ofReal |Hn p| := fun p => Real.eNorm_eq_ofReal_abs _
    simp_rw [hcongr]
    exact lt_of_le_of_lt habs ENNReal.ofReal_lt_top
  have hrem_int : IntegrableOn (fun p => (1 - α p) * max (-Hn p) 0) S10 (nuTildeV a) := by
    refine hHn_int.abs.mono' ((measurable_const.sub hα_meas).mul (hH_meas.neg.max measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg (by linarith [(hα01 p).2]), abs_of_nonneg (le_max_right _ _)]
    calc (1 - α p) * max (-Hn p) 0 ≤ 1 * |Hn p| :=
          mul_le_mul (by linarith [(hα01 p).1]) (max_le (neg_le_abs _) (abs_nonneg _)) (le_max_right _ _) zero_le_one
      _ = |Hn p| := one_mul _
  set A1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | T ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 10 * a}
  set A2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 < T ∧ ¬ (|p.1 - p.2| ≤ (J_max : ℝ) ∧ E_lo ≤ p.1 + p.2)}
  set A3 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ∈ Ico E_lo E_Rlo ∧ |p.1 - p.2| ≤ (J_max : ℝ)}
  have hA1m : MeasurableSet A1 :=
    (measurableSet_le measurable_const (measurable_fst.add measurable_snd)).inter hS10m
  have hA2m : MeasurableSet A2 :=
    (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)) measurable_const).inter
        (measurableSet_le measurable_const (measurable_fst.add measurable_snd))).compl
  have hA3m : MeasurableSet A3 :=
    ((measurable_fst.add measurable_snd) measurableSet_Ico).inter
      (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)) measurable_const)
  have hpt_rem : ∀ p ∈ S10,
      ENNReal.ofReal ((1 - α p) * max (-Hn p) 0) ≤
        A1.indicator (fun q => ENNReal.ofReal (max (-Hn q) 0)) p +
        A2.indicator (fun q => ENNReal.ofReal |Hn q|) p +
        A3.indicator (fun q => ENNReal.ofReal |Hn q|) p := by
    intro p hpS
    have h1sub : 0 ≤ 1 - α p := by linarith [(hα01 p).2]
    have h1le : 1 - α p ≤ 1 := by linarith [(hα01 p).1]
    by_cases hT : T ≤ p.1 + p.2
    · have hp1 : p ∈ A1 := ⟨hT, hpS⟩
      rw [Set.indicator_of_mem hp1]
      refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (le_max_right _ _) h1le)) ?_
      exact le_add_right le_self_add
    · push Not at hT
      by_cases hbox : |p.1 - p.2| ≤ (J_max : ℝ) ∧ E_lo ≤ p.1 + p.2
      · by_cases hRcut : p.1 + p.2 < E_Rlo
        · have hp3 : p ∈ A3 := ⟨⟨hbox.2, hRcut⟩, hbox.1⟩
          rw [Set.indicator_of_mem hp3]
          have hle : (1 - α p) * max (-Hn p) 0 ≤ |Hn p| :=
            (mul_le_of_le_one_left (le_max_right _ _) h1le).trans (max_le (neg_le_abs _) (abs_nonneg _))
          exact (ENNReal.ofReal_le_ofReal hle).trans le_add_self
        · push Not at hRcut
          have hpW : p ∈ W := by
            refine ⟨⟨hRcut, ?_⟩, hbox.1.trans (by exact_mod_cast hJ)⟩
            have hT_le : T ≤ E_Rhi := by
              have := mul_le_mul_of_nonneg_left hRu1 hs_pos.le
              dsimp only [T, E_Rhi]; linarith
            linarith
          have hα1 : α p = 1 := by
            simp only [α, Set.indicator_of_mem hpW]
            exact hχ_eq1 _ (natAbs_round_le_of_abs_le hbox.1)
          rw [hα1, sub_self, zero_mul, ENNReal.ofReal_zero]
          exact bot_le
      · have hp2 : p ∈ A2 := ⟨hT, hbox⟩
        rw [Set.indicator_of_mem hp2]
        have hle : (1 - α p) * max (-Hn p) 0 ≤ |Hn p| :=
          (mul_le_of_le_one_left (le_max_right _ _) h1le).trans (max_le (neg_le_abs _) (abs_nonneg _))
        exact (ENNReal.ofReal_le_ofReal hle).trans (le_trans le_add_self le_self_add)
  set S_lobe := ∑ j ∈ Finset.range (J_max + 1), airyW j *
      ∫ u in R..u_hi, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖
  have hS_lobe_nn : 0 ≤ S_lobe := Finset.sum_nonneg fun j _ =>
    mul_nonneg (airyW_nonneg j) (intervalIntegral.integral_nonneg hRhi fun _ _ => norm_nonneg _)
  have hA3_le : ∫⁻ p in A3, ENNReal.ofReal |Hn p| ∂(nuTildeV a) ≤
      ENNReal.ofReal (2 * c_hi * S_lobe) := by
    have hJmaxκ : (J_max : ℝ) ≤ kappaStar * a := (show (J_max : ℝ) ≤ (J₁ : ℝ) by exact_mod_cast hJ).trans hJ1κ
    have hA3_eq := setLIntegral_nuTildeV_abs_airyHShifted_Ico ha hΦ N M J_max hRhi hJmaxκ hElo
      (χ := fun _ => 1) (fun _ => zero_le_one)
    have hA3_eq' : ∫⁻ p in A3, ENNReal.ofReal |Hn p| ∂(nuTildeV a) =
        ENNReal.ofReal (2 * ∑ j ∈ Finset.range (J_max + 1), airyW j *
          ∫ u in R..u_hi, cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) := by
      simpa [A3, Hn, E_lo, E_Rlo] using hA3_eq
    rw [hA3_eq']
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show 2 * c_hi * S_lobe = 2 * (c_hi * S_lobe) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    dsimp only [S_lobe]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjle : j ≤ J_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjr : (j : ℝ) ≤ (J_max : ℝ) := by exact_mod_cast hjle
    have hcontH : ContinuousOn (fun u : ℝ => ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) (Icc R u_hi) :=
      (continuousOn_airyHShifted_real ha0 hΦ N M j (hjr.trans hJmaxκ) (lt_of_le_of_lt hjr hElo).le).norm
    have hcontR : ContinuousOn (fun u : ℝ => cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖)
        (Icc R u_hi) :=
      (continuousOn_cardySliceRatio ha j (lt_of_le_of_lt hjr hElo)).mul hcontH
    rw [show c_hi * (airyW j * ∫ u in R..u_hi, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) =
        airyW j * (c_hi * ∫ u in R..u_hi, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (airyW_nonneg j)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hRhi (hcontR.intervalIntegrable_of_Icc hRhi)
      ((hcontH.intervalIntegrable_of_Icc hRhi).const_mul c_hi)
      fun u hu => mul_le_mul_of_nonneg_right (hcardy_lobe j hjle u hu) (norm_nonneg _)
  have hnn_rhs : 0 ≤ B_neg + B_out + 2 * c_hi * S_lobe := by positivity
  refine (ENNReal.ofReal_le_ofReal_iff hnn_rhs).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal hrem_int
    (ae_of_all _ fun p => mul_nonneg (by linarith [(hα01 p).2]) (le_max_right _ _))]
  have hm1 : Measurable (A1.indicator (fun q => ENNReal.ofReal (max (-Hn q) 0))) :=
    (ENNReal.measurable_ofReal.comp (hH_meas.neg.max measurable_const)).indicator hA1m
  have hm2 : Measurable (A2.indicator (fun q => ENNReal.ofReal |Hn q|)) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hH_meas)).indicator hA2m
  have hm12 : Measurable (fun p => A1.indicator (fun q => ENNReal.ofReal (max (-Hn q) 0)) p +
      A2.indicator (fun q => ENNReal.ofReal |Hn q|) p) := hm1.add hm2
  calc ∫⁻ p in S10, ENNReal.ofReal ((1 - α p) * max (-Hn p) 0) ∂(nuTildeV a)
      ≤ ∫⁻ p in S10, (A1.indicator (fun q => ENNReal.ofReal (max (-Hn q) 0)) p +
          A2.indicator (fun q => ENNReal.ofReal |Hn q|) p +
          A3.indicator (fun q => ENNReal.ofReal |Hn q|) p) ∂(nuTildeV a) :=
        setLIntegral_mono' hS10m hpt_rem
    _ = (∫⁻ p in S10, A1.indicator (fun q => ENNReal.ofReal (max (-Hn q) 0)) p ∂(nuTildeV a)) +
        (∫⁻ p in S10, A2.indicator (fun q => ENNReal.ofReal |Hn q|) p ∂(nuTildeV a)) +
        (∫⁻ p in S10, A3.indicator (fun q => ENNReal.ofReal |Hn q|) p ∂(nuTildeV a)) := by
          rw [lintegral_add_left hm12, lintegral_add_left hm1]
    _ ≤ (∫⁻ p in A1, ENNReal.ofReal (max (-Hn p) 0) ∂(nuTildeV a)) +
        (∫⁻ p in A2, ENNReal.ofReal |Hn p| ∂(nuTildeV a)) +
        (∫⁻ p in A3, ENNReal.ofReal |Hn p| ∂(nuTildeV a)) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · rw [← lintegral_indicator hA1m]; exact lintegral_mono' Measure.restrict_le_self le_rfl
          · rw [← lintegral_indicator hA2m]; exact lintegral_mono' Measure.restrict_le_self le_rfl
          · rw [← lintegral_indicator hA3m]; exact lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ ENNReal.ofReal B_neg + ENNReal.ofReal B_out + ENNReal.ofReal (2 * c_hi * S_lobe) :=
          add_le_add (add_le_add hneg_hi hout) hA3_le
    _ = ENNReal.ofReal (B_neg + B_out + 2 * c_hi * S_lobe) := by
          rw [← ENNReal.ofReal_add hBneg0 hBout0, ← ENNReal.ofReal_add (by linarith) (by positivity)]

/-- **Signed window integral vs `2 ∫_{-R}^R (rowSum ...).re` (`spinnotes:L8`, `spinnotes:L8a`):**
with `|cardySliceRatio a j u - 1| ≤ δ` and `c_lo ≤ cardySliceRatio a j u` on `j ≤ J₁, u ∈ [-R, R]`,
`|∫_W χ * H_n dν̃_V - 2 ∫_{-R}^R (rowSum ...).re| ≤ δ * (M_abs / c_lo)`. -/
theorem l8_slice_window_signed_sub_le {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M J₁ : ℕ) {R M_abs c_lo δ : ℝ}
    (hR0 : 0 ≤ R) (hM0 : 0 ≤ M_abs) (hclo : 0 < c_lo) (hδ0 : 0 ≤ δ)
    (hJ1κ : (J₁ : ℝ) ≤ kappaStar * a)
    (hER : (J₁ : ℝ) < kappaStar * a - airyScale a * R)
    (hEhi : kappaStar * a + airyScale a * R ≤ 10 * a)
    {χ : ℕ → ℝ} (hχ0 : ∀ j, 0 ≤ χ j) (hχ_le1 : ∀ j ≤ J₁, χ j ≤ 1)
    (hcardy_R : ∀ j ≤ J₁, ∀ u ∈ Icc (-R) R, c_lo ≤ cardySliceRatio a j u ∧ |cardySliceRatio a j u - 1| ≤ δ)
    (habs : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) ≤ ENNReal.ofReal M_abs) :
    |∫ p in {p : ℝ × ℝ | p.1 + p.2 ∈ Icc (kappaStar * a - airyScale a * R)
          (kappaStar * a - airyScale a * (-R)) ∧ |p.1 - p.2| ≤ (J₁ : ℝ)},
        χ (round (p.1 - p.2)).natAbs * nuTildeHn a (spinEvalT Φ) N M p ∂(nuTildeV a) -
      2 * ∫ u in (-R)..R,
        (rowSum (J₁ + 1) (fun j => airyW j * χ j) (fun j => airyHShifted a Φ N M j 0) (u : ℂ)).re| ≤
      δ * (M_abs / c_lo) := by
  have ha0 : 0 < a := by linarith
  have hR_nn : -R ≤ R := by linarith
  have hW_1D := setIntegral_nuTildeV_signed_airyHShifted_Icc ha hΦ N M J₁ hR_nn hJ1κ hER hχ0
  have hl1 := (l8_slice_l1_le ha hΦ N M J₁ hR_nn hM0 hclo hJ1κ hER
    (by linarith : kappaStar * a - airyScale a * (-R) ≤ 10 * a) hχ0 hχ_le1
    (fun j hj u hu => (hcardy_R j hj u hu).1) habs).1
  have hcont_re : ∀ j ∈ Finset.range (J₁ + 1),
      ContinuousOn (fun u : ℝ => (airyHShifted a Φ N M j 0 (u : ℂ)).re) (Icc (-R) R) := fun j hj => by
    have hjr : (j : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact Complex.continuous_re.comp_continuousOn
      (continuousOn_airyHShifted_real ha0 hΦ N M j (hjr.trans hJ1κ) (lt_of_le_of_lt hjr hER).le)
  have hrow_re : ∫ u in (-R)..R,
        (rowSum (J₁ + 1) (fun j => airyW j * χ j) (fun j => airyHShifted a Φ N M j 0) (u : ℂ)).re =
      ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
        ∫ u in (-R)..R, (airyHShifted a Φ N M j 0 (u : ℂ)).re := by
    have hpt_re : ∀ u : ℝ,
        (rowSum (J₁ + 1) (fun j => airyW j * χ j) (fun j => airyHShifted a Φ N M j 0) (u : ℂ)).re =
        ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) * (airyHShifted a Φ N M j 0 (u : ℂ)).re := by
      intro u; unfold rowSum; simp [Complex.re_sum, Complex.mul_re]
    simp_rw [hpt_re]
    rw [intervalIntegral_sum_local _ fun j hj =>
      ((hcont_re j hj).intervalIntegrable_of_Icc hR_nn).const_mul _]
    refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  rw [hW_1D, hrow_re, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    ← Finset.sum_sub_distrib]
  have hsum_le : |∑ j ∈ Finset.range (J₁ + 1),
        (((airyW j * χ j) * ∫ u in (-R)..R, cardySliceRatio a j u * (airyHShifted a Φ N M j 0 (u : ℂ)).re) -
          ((airyW j * χ j) * ∫ u in (-R)..R, (airyHShifted a Φ N M j 0 (u : ℂ)).re))| ≤
      δ * ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
        ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjle : j ≤ J₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjr : (j : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast hjle
    have hcontH := continuousOn_airyHShifted_real (c := -R) ha0 hΦ N M j (hjr.trans hJ1κ)
      (lt_of_le_of_lt hjr hER).le
    have hcontR := continuousOn_cardySliceRatio (c := -R) ha j (lt_of_le_of_lt hjr hER)
    have hI_re : IntervalIntegrable (fun u : ℝ => (airyHShifted a Φ N M j 0 (u : ℂ)).re) volume (-R) R :=
      (hcont_re j hj).intervalIntegrable_of_Icc hR_nn
    have hI_R : IntervalIntegrable (fun u : ℝ => cardySliceRatio a j u *
        (airyHShifted a Φ N M j 0 (u : ℂ)).re) volume (-R) R :=
      (hcontR.mul (hcont_re j hj)).intervalIntegrable_of_Icc hR_nn
    have hI_norm : IntervalIntegrable (fun u : ℝ => δ * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) volume (-R) R :=
      (hcontH.norm.intervalIntegrable_of_Icc hR_nn).const_mul δ
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (airyW_nonneg j) (hχ0 j)),
      ← intervalIntegral.integral_sub hI_R hI_re,
      show δ * ((airyW j * χ j) * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) =
        (airyW j * χ j) * (δ * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (airyW_nonneg j) (hχ0 j))
    rw [← intervalIntegral.integral_const_mul]
    calc |∫ u in (-R)..R, (cardySliceRatio a j u * (airyHShifted a Φ N M j 0 (u : ℂ)).re -
            (airyHShifted a Φ N M j 0 (u : ℂ)).re)|
        ≤ ∫ u in (-R)..R, |cardySliceRatio a j u * (airyHShifted a Φ N M j 0 (u : ℂ)).re -
            (airyHShifted a Φ N M j 0 (u : ℂ)).re| :=
          intervalIntegral.abs_integral_le_integral_abs hR_nn
      _ ≤ ∫ u in (-R)..R, δ * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
          refine intervalIntegral.integral_mono_on hR_nn (hI_R.sub hI_re).abs hI_norm fun u hu => ?_
          rw [show cardySliceRatio a j u * (airyHShifted a Φ N M j 0 (u : ℂ)).re -
              (airyHShifted a Φ N M j 0 (u : ℂ)).re =
              (cardySliceRatio a j u - 1) * (airyHShifted a Φ N M j 0 (u : ℂ)).re by ring, abs_mul]
          exact mul_le_mul (hcardy_R j hjle u hu).2 (Complex.abs_re_le_norm _) (abs_nonneg _) hδ0
  calc 2 * |∑ j ∈ Finset.range (J₁ + 1),
          (((airyW j * χ j) * ∫ u in (-R)..R, cardySliceRatio a j u * (airyHShifted a Φ N M j 0 (u : ℂ)).re) -
            ((airyW j * χ j) * ∫ u in (-R)..R, (airyHShifted a Φ N M j 0 (u : ℂ)).re))|
      ≤ 2 * (δ * ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
          ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ ≤ 2 * (δ * (M_abs / (2 * c_lo))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl1 hδ0) (by norm_num)
    _ = δ * (M_abs / c_lo) := by field_simp [hclo.ne']

/-- **Absolute window integral vs `2 ∑ ω_j ∫_{-R}^R ‖H̃_j‖` (`spinnotes:L8a`):**
with `|cardySliceRatio a j u - 1| ≤ δ` and `c_lo ≤ cardySliceRatio a j u` on `j ≤ J₁, u ∈ [-R, R]`,
`|∫_W χ * |H_n| dν̃_V - 2 ∑_{j ≤ J₁} (airyW j * χ j) ∫_{-R}^R ‖H̃_j‖| ≤ δ * (M_abs / c_lo)`. -/
theorem l8_slice_window_abs_sub_le {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M J₁ : ℕ) {R M_abs c_lo δ : ℝ}
    (hR0 : 0 ≤ R) (hM0 : 0 ≤ M_abs) (hclo : 0 < c_lo) (hδ0 : 0 ≤ δ)
    (hJ1κ : (J₁ : ℝ) ≤ kappaStar * a)
    (hER : (J₁ : ℝ) < kappaStar * a - airyScale a * R)
    (hEhi : kappaStar * a + airyScale a * R ≤ 10 * a)
    {χ : ℕ → ℝ} (hχ0 : ∀ j, 0 ≤ χ j) (hχ_le1 : ∀ j ≤ J₁, χ j ≤ 1)
    (hcardy_R : ∀ j ≤ J₁, ∀ u ∈ Icc (-R) R, c_lo ≤ cardySliceRatio a j u ∧ |cardySliceRatio a j u - 1| ≤ δ)
    (habs : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) ≤ ENNReal.ofReal M_abs) :
    |∫ p in {p : ℝ × ℝ | p.1 + p.2 ∈ Icc (kappaStar * a - airyScale a * R)
          (kappaStar * a - airyScale a * (-R)) ∧ |p.1 - p.2| ≤ (J₁ : ℝ)},
        χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) -
      2 * ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
        ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖| ≤
      δ * (M_abs / c_lo) := by
  have ha0 : 0 < a := by linarith
  have hR_nn : -R ≤ R := by linarith
  set W : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ∈ Icc (kappaStar * a - airyScale a * R)
      (kappaStar * a - airyScale a * (-R)) ∧ |p.1 - p.2| ≤ (J₁ : ℝ)}
  have hW_lint := setLIntegral_nuTildeV_abs_airyHShifted_Icc ha hΦ N M J₁ hR_nn hJ1κ hER hχ0
  have hW_int : IntegrableOn (fun p => χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p|)
      W (nuTildeV a) := by
    have hF_meas : Measurable (spinEvalT Φ) := (continuous_spinEvalT hΦ).measurable
    have hH_meas : Measurable (nuTildeHn a (spinEvalT Φ) N M) := measurable_nuTildeHn a N M hF_meas
    have hχ_meas : Measurable (fun p : ℝ × ℝ => χ (round (p.1 - p.2)).natAbs) := by
      have hr : Measurable (fun p : ℝ × ℝ => round (p.1 - p.2)) := by
        simp only [round_eq]
        exact Int.measurable_floor.comp ((measurable_fst.sub measurable_snd).add_const _)
      exact (Measurable.of_discrete (f := fun n : ℤ => χ n.natAbs)).comp hr
    refine ⟨(hχ_meas.mul (continuous_abs.measurable.comp hH_meas)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hcongr : ∀ p, ‖χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p|‖ₑ =
        ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p|) := fun p => by
      rw [Real.eNorm_eq_ofReal (mul_nonneg (hχ0 _) (abs_nonneg _))]
    simp_rw [hcongr]
    rw [show ∫⁻ p in W, ENNReal.ofReal (χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p|)
          ∂(nuTildeV a) = _ from hW_lint]
    exact ENNReal.ofReal_lt_top
  have hW_1D : ∫ p in W, χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) =
      2 * ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
        ∫ u in (-R)..R, cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
    have hnn_rhs : 0 ≤ 2 * ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
        ∫ u in (-R)..R, cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j hj => ?_)
      have hjle : j ≤ J₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine mul_nonneg (mul_nonneg (airyW_nonneg j) (hχ0 j)) ?_
      exact intervalIntegral.integral_nonneg hR_nn fun u hu =>
        mul_nonneg (le_trans hclo.le (hcardy_R j hjle u hu).1) (norm_nonneg _)
    have hnn_lhs : 0 ≤ ∫ p in W, χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p|
        ∂(nuTildeV a) :=
      integral_nonneg fun _ => mul_nonneg (hχ0 _) (abs_nonneg _)
    have hof : ENNReal.ofReal (∫ p in W, χ (round (p.1 - p.2)).natAbs * |nuTildeHn a (spinEvalT Φ) N M p|
          ∂(nuTildeV a)) =
        ENNReal.ofReal (2 * ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
          ∫ u in (-R)..R, cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hW_int
        (ae_of_all _ fun _ => mul_nonneg (hχ0 _) (abs_nonneg _))]
      exact hW_lint
    exact (ENNReal.ofReal_eq_ofReal_iff hnn_lhs hnn_rhs).1 hof
  have hl1 := (l8_slice_l1_le ha hΦ N M J₁ hR_nn hM0 hclo hJ1κ hER
    (by linarith : kappaStar * a - airyScale a * (-R) ≤ 10 * a) hχ0 hχ_le1
    (fun j hj u hu => (hcardy_R j hj u hu).1) habs).1
  rw [hW_1D, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← Finset.sum_sub_distrib]
  have hsum_le : |∑ j ∈ Finset.range (J₁ + 1),
        (((airyW j * χ j) * ∫ u in (-R)..R, cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) -
          ((airyW j * χ j) * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖))| ≤
      δ * ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
        ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjle : j ≤ J₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjr : (j : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast hjle
    have hcontH := (continuousOn_airyHShifted_real (c := -R) ha0 hΦ N M j (hjr.trans hJ1κ)
      (lt_of_le_of_lt hjr hER).le).norm
    have hcontR := continuousOn_cardySliceRatio (c := -R) ha j (lt_of_le_of_lt hjr hER)
    have hI_H : IntervalIntegrable (fun u : ℝ => ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) volume (-R) R :=
      hcontH.intervalIntegrable_of_Icc hR_nn
    have hI_R : IntervalIntegrable (fun u : ℝ => cardySliceRatio a j u *
        ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) volume (-R) R :=
      (hcontR.mul hcontH).intervalIntegrable_of_Icc hR_nn
    have hI_norm : IntervalIntegrable (fun u : ℝ => δ * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) volume (-R) R :=
      hI_H.const_mul δ
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (airyW_nonneg j) (hχ0 j)),
      ← intervalIntegral.integral_sub hI_R hI_H,
      show δ * ((airyW j * χ j) * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) =
        (airyW j * χ j) * (δ * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (airyW_nonneg j) (hχ0 j))
    rw [← intervalIntegral.integral_const_mul]
    calc |∫ u in (-R)..R, (cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ -
            ‖airyHShifted a Φ N M j 0 (u : ℂ)‖)|
        ≤ ∫ u in (-R)..R, |cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ -
            ‖airyHShifted a Φ N M j 0 (u : ℂ)‖| :=
          intervalIntegral.abs_integral_le_integral_abs hR_nn
      _ ≤ ∫ u in (-R)..R, δ * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ := by
          refine intervalIntegral.integral_mono_on hR_nn (hI_R.sub hI_H).abs hI_norm fun u hu => ?_
          rw [show cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ -
              ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ =
              (cardySliceRatio a j u - 1) * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖ by ring, abs_mul,
            abs_of_nonneg (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_right (hcardy_R j hjle u hu).2 (norm_nonneg _)
  calc 2 * |∑ j ∈ Finset.range (J₁ + 1),
          (((airyW j * χ j) * ∫ u in (-R)..R, cardySliceRatio a j u * ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) -
            ((airyW j * χ j) * ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖))|
      ≤ 2 * (δ * ∑ j ∈ Finset.range (J₁ + 1), (airyW j * χ j) *
          ∫ u in (-R)..R, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ ≤ 2 * (δ * (M_abs / (2 * c_lo))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl1 hδ0) (by norm_num)
    _ = δ * (M_abs / c_lo) := by field_simp [hclo.ne']

/-- **Headline (`spinnotes:L8`, serves `L8Limit.signed`):**
from the `eq:L28`(1)–(3) bounds on `{t ≤ 10 a}` and the `SpinZL6Localisation` complement bound on
`{t < T} \ Box`, with `T = κ_* a - s_a u₁`, `E_lo = κ_* a - s_a u_hi`, `-R ≤ u₁ ≤ R ≤ u_hi`,
`J_max ≤ J₁`, `J₁ < κ_* a - s_a R`, `J_max < E_lo`, `κ_* a + s_a R ≤ 10 a`, taper `χ` satisfying
`0 ≤ χ j ≤ 1` (`j ≤ J₁`) and `χ j = 1` (`j ≤ J_max`), and Cardy bounds `c_lo ≤ ρ`, `|ρ - 1| ≤ δ`
on `j ≤ J₁, u ∈ [-R, R]` and `ρ ≤ c_hi` on `j ≤ J_max, u ∈ [R, u_hi]`:
```
∫ u in (-R)..R, (rowSum (J₁ + 1) (fun j => airyW j * χ j) (fun j => airyHShifted a Φ N M j 0) (u : ℂ)).re
  ≤ (B_signed + B_neg + B_out) / 2
    + c_hi * ∑ j ∈ Finset.range (J_max + 1), airyW j * ∫ u in R..u_hi, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖
    + δ * (M_abs / (2 * c_lo)).
``` -/
theorem l8_slice_signed_le {a : ℝ} (ha : 2 ≤ a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (N M J_max J₁ : ℕ) (hJ : J_max ≤ J₁) {R u₁ u_hi M_abs B_signed B_neg B_out c_lo c_hi δ : ℝ}
    (hRu1 : -R ≤ u₁) (hu1R : u₁ ≤ R) (hRhi : R ≤ u_hi)
    (hM0 : 0 ≤ M_abs) (hBneg0 : 0 ≤ B_neg) (hBout0 : 0 ≤ B_out)
    (hclo : 0 < c_lo) (hchi : 0 < c_hi) (hδ0 : 0 ≤ δ)
    (hJ1κ : (J₁ : ℝ) ≤ kappaStar * a)
    (hER : (J₁ : ℝ) < kappaStar * a - airyScale a * R)
    (hElo : (J_max : ℝ) < kappaStar * a - airyScale a * u_hi)
    (hEhi : kappaStar * a + airyScale a * R ≤ 10 * a)
    {χ : ℕ → ℝ} (hχ0 : ∀ j, 0 ≤ χ j) (hχ_le1 : ∀ j ≤ J₁, χ j ≤ 1) (hχ_eq1 : ∀ j ≤ J_max, χ j = 1)
    (hcardy_R : ∀ j ≤ J₁, ∀ u ∈ Icc (-R) R, c_lo ≤ cardySliceRatio a j u ∧ |cardySliceRatio a j u - 1| ≤ δ)
    (hcardy_lobe : ∀ j ≤ J_max, ∀ u ∈ Icc R u_hi, cardySliceRatio a j u ≤ c_hi)
    (habs : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) ≤ ENNReal.ofReal M_abs)
    (hsigned : ∫ p in {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a},
        nuTildeHn a (spinEvalT Φ) N M p ∂(nuTildeV a) ≤ B_signed)
    (hneg_hi : ∫⁻ p in {p : ℝ × ℝ | kappaStar * a - airyScale a * u₁ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 10 * a},
        ENNReal.ofReal (max (-nuTildeHn a (spinEvalT Φ) N M p) 0) ∂(nuTildeV a) ≤ ENNReal.ofReal B_neg)
    (hout : ∫⁻ p in {p : ℝ × ℝ | p.1 + p.2 < kappaStar * a - airyScale a * u₁ ∧
        ¬ (|p.1 - p.2| ≤ (J_max : ℝ) ∧ kappaStar * a - airyScale a * u_hi ≤ p.1 + p.2)},
        ENNReal.ofReal |nuTildeHn a (spinEvalT Φ) N M p| ∂(nuTildeV a) ≤ ENNReal.ofReal B_out) :
    ∫ u in (-R)..R,
        (rowSum (J₁ + 1) (fun j => airyW j * χ j) (fun j => airyHShifted a Φ N M j 0) (u : ℂ)).re ≤
      (B_signed + B_neg + B_out) / 2 +
        (c_hi * ∑ j ∈ Finset.range (J_max + 1), airyW j *
          ∫ u in R..u_hi, ‖airyHShifted a Φ N M j 0 (u : ℂ)‖) +
        δ * (M_abs / (2 * c_lo)) := by
  have hR0 : 0 ≤ R := by linarith
  have hF_meas : Measurable (spinEvalT Φ) := (continuous_spinEvalT hΦ).measurable
  have hH_meas : Measurable (nuTildeHn a (spinEvalT Φ) N M) := measurable_nuTildeHn a N M hF_meas
  set Hn := nuTildeHn a (spinEvalT Φ) N M
  set S10 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ≤ 10 * a}
  set W : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ∈ Icc (kappaStar * a - airyScale a * R)
      (kappaStar * a - airyScale a * (-R)) ∧ |p.1 - p.2| ≤ (J₁ : ℝ)}
  have hS10m : MeasurableSet S10 := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hWm : MeasurableSet W :=
    ((measurable_fst.add measurable_snd) measurableSet_Icc).inter
      (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)) measurable_const)
  have hW_sub : W ⊆ S10 := fun p hp => by show p.1 + p.2 ≤ 10 * a; linarith [hp.1.2]
  let α : ℝ × ℝ → ℝ := W.indicator (fun p => χ (round (p.1 - p.2)).natAbs)
  have hχ_meas : Measurable (fun p : ℝ × ℝ => χ (round (p.1 - p.2)).natAbs) := by
    have hr : Measurable (fun p : ℝ × ℝ => round (p.1 - p.2)) := by
      simp only [round_eq]
      exact Int.measurable_floor.comp ((measurable_fst.sub measurable_snd).add_const _)
    exact (Measurable.of_discrete (f := fun n : ℤ => χ n.natAbs)).comp hr
  have hα_meas : Measurable α := hχ_meas.indicator hWm
  have hα01 : ∀ p, 0 ≤ α p ∧ α p ≤ 1 := by
    intro p
    by_cases hp : p ∈ W
    · simp only [α, Set.indicator_of_mem hp]
      exact ⟨hχ0 _, hχ_le1 _ (natAbs_round_le_of_abs_le hp.2)⟩
    · simp only [α, Set.indicator_of_notMem hp]; exact ⟨le_rfl, zero_le_one⟩
  have hHn_int : IntegrableOn Hn S10 (nuTildeV a) := by
    refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hcongr : ∀ p, ‖Hn p‖ₑ = ENNReal.ofReal |Hn p| := fun p => Real.eNorm_eq_ofReal_abs _
    simp_rw [hcongr]
    exact lt_of_le_of_lt habs ENNReal.ofReal_lt_top
  have hαH_int : IntegrableOn (fun p => α p * Hn p) S10 (nuTildeV a) := by
    refine hHn_int.abs.mono' (hα_meas.mul hH_meas).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg (hα01 p).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hα01 p).2
  have hrem_int : IntegrableOn (fun p => (1 - α p) * max (-Hn p) 0) S10 (nuTildeV a) := by
    refine hHn_int.abs.mono' ((measurable_const.sub hα_meas).mul (hH_meas.neg.max measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg (by linarith [(hα01 p).2]), abs_of_nonneg (le_max_right _ _)]
    calc (1 - α p) * max (-Hn p) 0 ≤ 1 * |Hn p| :=
          mul_le_mul (by linarith [(hα01 p).1]) (max_le (neg_le_abs _) (abs_nonneg _)) (le_max_right _ _) zero_le_one
      _ = |Hn p| := one_mul _
  have hW_eq_S10 : ∫ p in W, χ (round (p.1 - p.2)).natAbs * Hn p ∂(nuTildeV a) =
      ∫ p in S10, α p * Hn p ∂(nuTildeV a) := by
    rw [← MeasureTheory.integral_indicator hWm, ← MeasureTheory.integral_indicator hS10m]
    congr 1; ext p
    by_cases hpW : p ∈ W
    · simp [α, Set.indicator_of_mem hpW, Set.indicator_of_mem (hW_sub hpW)]
    · by_cases hpS : p ∈ S10
      · simp [α, Set.indicator_of_notMem hpW, Set.indicator_of_mem hpS]
      · simp [α, Set.indicator_of_notMem hpW, Set.indicator_of_notMem hpS]
  have hmain_2D : ∫ p in W, χ (round (p.1 - p.2)).natAbs * Hn p ∂(nuTildeV a) ≤
      B_signed + ∫ p in S10, (1 - α p) * max (-Hn p) 0 ∂(nuTildeV a) := by
    rw [hW_eq_S10]
    calc ∫ p in S10, α p * Hn p ∂(nuTildeV a)
        ≤ ∫ p in S10, (Hn p + (1 - α p) * max (-Hn p) 0) ∂(nuTildeV a) :=
          integral_mono hαH_int (hHn_int.add hrem_int) fun p => by
            have h3 : (1 - α p) * (-Hn p) ≤ (1 - α p) * max (-Hn p) 0 :=
              mul_le_mul_of_nonneg_left (le_max_left (-Hn p) 0) (by linarith [(hα01 p).2])
            linarith
      _ = (∫ p in S10, Hn p ∂(nuTildeV a)) + ∫ p in S10, (1 - α p) * max (-Hn p) 0 ∂(nuTildeV a) :=
          integral_add hHn_int hrem_int
      _ ≤ B_signed + ∫ p in S10, (1 - α p) * max (-Hn p) 0 ∂(nuTildeV a) :=
          add_le_add hsigned le_rfl
  have hrem_le := l8_slice_omitted_neg_le ha hΦ N M J_max J₁ hJ hRu1 hRhi hBneg0 hBout0 hchi
    hJ1κ hElo hχ0 hχ_le1 hχ_eq1 hcardy_lobe habs hneg_hi hout
  have hwin_sub := l8_slice_window_signed_sub_le ha hΦ N M J₁ hR0 hM0 hclo hδ0 hJ1κ hER hEhi
    hχ0 hχ_le1 hcardy_R habs
  have hsub_ge : (2 * ∫ u in (-R)..R,
        (rowSum (J₁ + 1) (fun j => airyW j * χ j) (fun j => airyHShifted a Φ N M j 0) (u : ℂ)).re) -
      (∫ p in W, χ (round (p.1 - p.2)).natAbs * Hn p ∂(nuTildeV a)) ≤ δ * (M_abs / c_lo) := by
    have := (abs_le.1 hwin_sub).1
    dsimp only [W, Hn]
    linarith
  have hdiv : δ * (M_abs / c_lo) / 2 = δ * (M_abs / (2 * c_lo)) := by ring
  dsimp only [W, Hn, S10, α] at hmain_2D hsub_ge
  linarith [hmain_2D, hrem_le, hsub_ge, hdiv]

/-! ### Dependency checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.setLIntegral_nuTildeV_weighted_spin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.setLIntegral_nuTildeV_weighted_spin_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.setLIntegral_nuTildeV_lt_eq_box_add_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.setLIntegral_nuTildeV_lt_eq_box_add_compl

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.setIntegral_nuTildeV_weighted_spin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.setIntegral_nuTildeV_weighted_spin_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.airyHShifted_real_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.airyHShifted_real_eq

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.cardySliceRatio_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.cardySliceRatio_sub_one_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.cardySliceRatio_window_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.cardySliceRatio_window_bounds

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.cardySliceRatio_tendsto_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.cardySliceRatio_tendsto_one

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.setLIntegral_nuTildeV_abs_airyHShifted_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.setLIntegral_nuTildeV_abs_airyHShifted_Icc

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.setLIntegral_nuTildeV_neg_airyHShifted_Ico' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.setLIntegral_nuTildeV_neg_airyHShifted_Ico

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.setIntegral_nuTildeV_signed_airyHShifted_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.setIntegral_nuTildeV_signed_airyHShifted_Icc

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l8_slice_l1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l8_slice_l1_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l8_slice_neg_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l8_slice_neg_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l8_slice_eqL29_and_nontriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l8_slice_eqL29_and_nontriv

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.l8_slice_signed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.l8_slice_signed_le

end FormalResearch.ModularBootstrap.Spin.SpinZ
