module

public import FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Averaged Lagrange buffer on one spin row

Formalisation of the averaged Lagrange buffer `H_B` from Lemma INT-5C (`int:lat-repair`) in
`CFT/modular_bootstrap/paper/integrality_lattice.tex` (lines 137–155) and
`CFT/modular_bootstrap/notes/INT6_LEAN_PATH.md` ("Smaller Lean target: bounded densities on a
finite band measure").

For `B > 0` and integer `m ≥ 1`, the interval `[B, 2B)` is partitioned into the `m` half-open
subintervals `I_i = [B(1 + i/m), B(1 + (i+1)/m))` (`0 ≤ i < m`). On `I_i`, with
`θ = m(s/B - 1) - i ∈ [0, 1)` and scaled input coordinate `v = E'/B - 1` (for `E' ∈ [0, B]`,
`v ∈ [-1, 0] ⊆ [-1, 1]`), the buffer kernel is
`bufferKernel B m s E' = -(m / B) * ℓ_i(E'/B - 1, θ)`,
and `0` outside `[B, 2B)`. Here `ℓ_i(v, θ) = (latBasis m θ i).eval v` is the Lagrange basis on
the shifted nodes `latNode m θ j = (j + θ)/m` from `FiniteAlgebra.Lagrange`.

Proved here at three levels (kernel, weighted measure `h · μ`, and finite measure `ν` / signed
difference `νp - νm`):
1. **Moment cancellation:** for every real polynomial `p` with `p.degree < m`,
   `∫ p dν + ∫_{s ∈ [B, 2B)} p(s) (H_B ν)(s) ds = 0` (and likewise for `h · μ` and `νp - νm`).
2. **Pointwise Lebesgue density bound:**
   `|(H_B ν)(s)| ≤ (m / B) * exp(4m) * ν.real univ` (and with `∫ |h| ∂μ` for `h · μ`), plus the
   converted `dω_J`-density bound `√(s² - J²) |(H_B (h μ))(s)| ≤ 2m exp(4m) ∫ |h| ∂μ`.
3. **Total-variation (`L¹`) bound:**
   `∫_{s ∈ [B, 2B)} |(H_B ν)(s)| ds ≤ exp(4m) * ν.real univ` (and with `∫ |h| ∂μ` for `h · μ`).
-/

@[expose] public section

open MeasureTheory Set Polynomial Filter
open scoped ENNReal
open FormalResearch.ModularBootstrap.Integrality.FiniteAlgebra

namespace FormalResearch.ModularBootstrap.Integrality.BandRepair

/-! ## Subinterval geometry and affine change of variable -/

/-- The `i`-th subinterval `[B(1 + i/m), B(1 + (i+1)/m))` of `[B, 2B)` (`0 ≤ i < m`). -/
noncomputable def bufferSubinterval (B : ℝ) (m i : ℕ) : Set ℝ :=
  Ico (B * (1 + (i : ℝ) / m)) (B * (1 + ((i : ℝ) + 1) / m))

/-- The local interpolation parameter `θ = m(s/B - 1) - i` on the `i`-th subinterval. -/
noncomputable def bufferTheta (B : ℝ) (m i : ℕ) (s : ℝ) : ℝ :=
  (m : ℝ) * (s / B - 1) - i

/-- The inverse affine map `θ ↦ B(1 + (i + θ)/m) = B(1 + latNode m θ i)`. -/
noncomputable def bufferPoint (B : ℝ) (m i : ℕ) (θ : ℝ) : ℝ :=
  B * (1 + latNode m θ i)

lemma scaled_abs_le_one_of_mem_Icc {B E' : ℝ} (hB : 0 < B) (hE : E' ∈ Icc 0 (2 * B)) :
    |E' / B - 1| ≤ 1 := by
  rw [abs_le]
  have h0 : 0 ≤ E' / B := div_nonneg hE.1 hB.le
  have h2 : E' / B ≤ 2 := (div_le_iff₀ hB).mpr (by linarith [hE.2])
  constructor <;> linarith

lemma scaled_abs_le_one_of_mem_band {B E' : ℝ} (hB : 0 < B) (hE : E' ∈ Icc 0 B) :
    |E' / B - 1| ≤ 1 :=
  scaled_abs_le_one_of_mem_Icc hB ⟨hE.1, hE.2.trans (by linarith)⟩

lemma mem_Icc_of_scaled_abs_le_one {B E' : ℝ} (hB : 0 < B) (hv : |E' / B - 1| ≤ 1) :
    E' ∈ Icc 0 (2 * B) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hv
  constructor
  · have : 0 ≤ E' / B := by linarith
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hB))
  · have : E' / B ≤ 2 := by linarith
    have := (div_le_iff₀ hB).mp this
    linarith

lemma bufferPoint_eq_add_mul (B : ℝ) (m i : ℕ) (θ : ℝ) :
    bufferPoint B m i θ = B * (1 + (i : ℝ) / m) + (B / m) * θ := by
  unfold bufferPoint latNode
  ring

lemma bufferTheta_bufferPoint {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) (θ : ℝ) :
    bufferTheta B m i (bufferPoint B m i θ) = θ := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hB0 : B ≠ 0 := hB.ne'
  unfold bufferTheta bufferPoint latNode
  field_simp
  ring

lemma bufferPoint_bufferTheta {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) (s : ℝ) :
    bufferPoint B m i (bufferTheta B m i s) = s := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hB0 : B ≠ 0 := hB.ne'
  unfold bufferPoint bufferTheta latNode
  field_simp
  ring

lemma mem_bufferSubinterval_iff {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) (s : ℝ) :
    s ∈ bufferSubinterval B m i ↔ bufferTheta B m i s ∈ Ico (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hB0 : B ≠ 0 := hB.ne'
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  unfold bufferSubinterval bufferTheta
  simp only [mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (1 : ℝ) + (i : ℝ) / m ≤ s / B := (le_div_iff₀ hB).mpr (by linarith)
    have h2' : s / B < 1 + ((i : ℝ) + 1) / m := (div_lt_iff₀ hB).mpr (by linarith)
    have h1'' : (i : ℝ) / m ≤ s / B - 1 := by linarith
    have h2'' : s / B - 1 < ((i : ℝ) + 1) / m := by linarith
    have h1''' : (i : ℝ) ≤ (m : ℝ) * (s / B - 1) := by
      have := mul_le_mul_of_nonneg_left h1'' hm_pos.le
      rwa [mul_div_cancel₀ _ hm0] at this
    have h2''' : (m : ℝ) * (s / B - 1) < (i : ℝ) + 1 := by
      have := mul_lt_mul_of_pos_left h2'' hm_pos
      rwa [mul_div_cancel₀ _ hm0] at this
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have h1' : (i : ℝ) / m ≤ s / B - 1 := (div_le_iff₀ hm_pos).mpr (by linarith)
    have h2' : s / B - 1 < ((i : ℝ) + 1) / m := (lt_div_iff₀ hm_pos).mpr (by linarith)
    have h1'' : (1 : ℝ) + (i : ℝ) / m ≤ s / B := by linarith
    have h2'' : s / B < 1 + ((i : ℝ) + 1) / m := by linarith
    exact ⟨by linarith [(le_div_iff₀ hB).mp h1''], by linarith [(div_lt_iff₀ hB).mp h2'']⟩

lemma bufferSubinterval_disjoint {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m) {i j : ℕ}
    (hij : i ≠ j) : Disjoint (bufferSubinterval B m i) (bufferSubinterval B m j) := by
  rw [Set.disjoint_left]
  intro s hi hj
  rw [mem_bufferSubinterval_iff hB hm] at hi hj
  unfold bufferTheta at hi hj
  have h1 : (i : ℝ) < (j : ℝ) + 1 := by linarith [hi.1, hj.2]
  have h2 : (j : ℝ) < (i : ℝ) + 1 := by linarith [hj.1, hi.2]
  have hi' : i < j + 1 := by exact_mod_cast h1
  have hj' : j < i + 1 := by exact_mod_cast h2
  omega

lemma biUnion_bufferSubinterval {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m) :
    (⋃ i ∈ Finset.range m, bufferSubinterval B m i) = Ico B (2 * B) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  ext s
  simp only [mem_iUnion, Finset.mem_range, exists_prop, Set.mem_Ico]
  constructor
  · rintro ⟨i, hi, hs⟩
    rw [mem_bufferSubinterval_iff hB hm] at hs
    unfold bufferTheta at hs
    have hi_le : (i : ℝ) + 1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hi)
    have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h0 : 0 ≤ (m : ℝ) * (s / B - 1) := by linarith [hs.1]
    have h1 : (m : ℝ) * (s / B - 1) < m := by linarith [hs.2]
    have hs0 : 0 ≤ s / B - 1 := nonneg_of_mul_nonneg_right h0 hm_pos
    have hs1 : s / B - 1 < 1 := by nlinarith
    have hlow : B ≤ s := by
      have : (1 : ℝ) ≤ s / B := by linarith
      linarith [(le_div_iff₀ hB).mp this]
    have hhigh : s < 2 * B := by
      have : s / B < 2 := by linarith
      linarith [(div_lt_iff₀ hB).mp this]
    exact ⟨hlow, hhigh⟩
  · rintro ⟨hlow, hhigh⟩
    have h0 : 0 ≤ (m : ℝ) * (s / B - 1) := by
      apply mul_nonneg hm_pos.le
      have : (1 : ℝ) ≤ s / B := (le_div_iff₀ hB).mpr (by linarith)
      linarith
    have h1 : (m : ℝ) * (s / B - 1) < m := by
      have : s / B < 2 := (div_lt_iff₀ hB).mpr (by linarith)
      nlinarith
    refine ⟨Nat.floor ((m : ℝ) * (s / B - 1)), ?_, ?_⟩
    · exact (Nat.floor_lt h0).mpr h1
    · rw [mem_bufferSubinterval_iff hB hm]
      unfold bufferTheta
      exact ⟨sub_nonneg.mpr (Nat.floor_le h0), sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

lemma setIntegral_bufferSubinterval {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m) (i : ℕ)
    (f : ℝ → ℝ) :
    ∫ s in bufferSubinterval B m i, f s =
      (B / m) * ∫ θ in Ico (0 : ℝ) 1, f (bufferPoint B m i θ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hle : B * (1 + (i : ℝ) / m) ≤ B * (1 + ((i : ℝ) + 1) / m) := by
    apply mul_le_mul_of_nonneg_left _ hB.le
    have : (i : ℝ) / m ≤ ((i : ℝ) + 1) / m :=
      div_le_div_of_nonneg_right (by linarith) hm_pos.le
    linarith
  unfold bufferSubinterval
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hcomp := intervalIntegral.smul_integral_comp_add_mul (f := f) (a := (0 : ℝ)) (b := 1)
    (B / m) (B * (1 + (i : ℝ) / m))
  have ha : B * (1 + (i : ℝ) / m) + (B / m) * 0 = B * (1 + (i : ℝ) / m) := by ring
  have hb : B * (1 + (i : ℝ) / m) + (B / m) * 1 = B * (1 + ((i : ℝ) + 1) / m) := by ring
  rw [ha, hb, smul_eq_mul] at hcomp
  rw [← hcomp]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [bufferPoint_eq_add_mul]

/-! ## Buffer kernel -/

/-- The averaged Lagrange buffer kernel of Lemma INT-5C (`int:lat-repair`): on the `i`-th
subinterval `I_i = [B(1 + i/m), B(1 + (i+1)/m))`,
`bufferKernel B m s E' = -(m / B) * ℓ_i(E'/B - 1, m(s/B - 1) - i)`, and `0` outside `[B, 2B)`. -/
noncomputable def bufferKernel (B : ℝ) (m : ℕ) (s E' : ℝ) : ℝ :=
  -((m : ℝ) / B) * ∑ i ∈ Finset.range m,
    (bufferSubinterval B m i).indicator
      (fun s => (latBasis m (bufferTheta B m i s) i).eval (E' / B - 1)) s

lemma bufferKernel_eq_of_mem_subinterval {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {i : ℕ} (hi : i ∈ Finset.range m) {s : ℝ} (hs : s ∈ bufferSubinterval B m i) (E' : ℝ) :
    bufferKernel B m s E' =
      -((m : ℝ) / B) * (latBasis m (bufferTheta B m i s) i).eval (E' / B - 1) := by
  unfold bufferKernel
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hs]
  · intro j _ hji
    have hnot : s ∉ bufferSubinterval B m j :=
      Set.disjoint_left.mp (bufferSubinterval_disjoint hB hm hji.symm) hs
    simp [Set.indicator_of_notMem hnot]
  · intro h; exact absurd hi h

lemma bufferKernel_eq_zero_of_notMem {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {s : ℝ} (hs : s ∉ Ico B (2 * B)) (E' : ℝ) :
    bufferKernel B m s E' = 0 := by
  unfold bufferKernel
  have hsum : ∑ i ∈ Finset.range m,
      (bufferSubinterval B m i).indicator
        (fun s => (latBasis m (bufferTheta B m i s) i).eval (E' / B - 1)) s = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hnot : s ∉ bufferSubinterval B m i := by
      intro hmem
      apply hs
      rw [← biUnion_bufferSubinterval hB hm]
      exact mem_biUnion hi hmem
    simp [Set.indicator_of_notMem hnot]
  rw [hsum, mul_zero]

lemma continuous_latBasis_eval_pair {m : ℕ} (hm : 1 ≤ m) {i : ℕ} (hi : i ∈ Finset.range m) :
    Continuous (fun p : ℝ × ℝ => (latBasis m p.1 i).eval p.2) := by
  have heq : (fun p : ℝ × ℝ => (latBasis m p.1 i).eval p.2) =
      fun p : ℝ × ℝ => ∏ j ∈ (Finset.range m).erase i, ((m : ℝ) * p.2 - j - p.1) / ((i : ℝ) - j) := by
    ext ⟨θ, v⟩
    exact latBasis_eval hm θ v hi
  rw [heq]
  have hterm : ∀ j ∈ (Finset.range m).erase i,
      Continuous (fun p : ℝ × ℝ => ((m : ℝ) * p.2 - j - p.1) / ((i : ℝ) - j)) := fun j _ =>
    (((continuous_const.mul continuous_snd).sub continuous_const).sub continuous_fst).div_const _
  generalize (Finset.range m).erase i = S at hterm ⊢
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hterm a (Finset.mem_insert_self a s)).mul
      (ih fun j hj => hterm j (Finset.mem_insert_of_mem hj))

/-- Joint measurability of `bufferKernel B m` as a function of `(s, E')`. -/
lemma bufferKernel_measurable (B : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    Measurable (Function.uncurry (bufferKernel B m)) := by
  have hrew : Function.uncurry (bufferKernel B m) =
      fun p : ℝ × ℝ => -((m : ℝ) / B) * ∑ i ∈ Finset.range m,
        (bufferSubinterval B m i ×ˢ Set.univ).indicator
          (fun p : ℝ × ℝ => (latBasis m (bufferTheta B m i p.1) i).eval (p.2 / B - 1)) p := by
    ext ⟨s, E'⟩
    unfold Function.uncurry bufferKernel
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hs : s ∈ bufferSubinterval B m i
    · have hmem : (s, E') ∈ bufferSubinterval B m i ×ˢ (Set.univ : Set ℝ) := ⟨hs, mem_univ _⟩
      simp [Set.indicator_of_mem hs, Set.indicator_of_mem hmem]
    · have hmem : (s, E') ∉ bufferSubinterval B m i ×ˢ (Set.univ : Set ℝ) := fun h => hs h.1
      simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hmem]
  rw [hrew]
  refine measurable_const.mul (Finset.measurable_sum _ fun i hi => ?_)
  have hset : MeasurableSet (bufferSubinterval B m i ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ico.prod MeasurableSet.univ
  have hcont : Continuous (fun p : ℝ × ℝ =>
      (latBasis m (bufferTheta B m i p.1) i).eval (p.2 / B - 1)) := by
    have hθ : Continuous (fun p : ℝ × ℝ => bufferTheta B m i p.1) := by
      unfold bufferTheta
      exact (continuous_const.mul ((continuous_fst.div_const B).sub continuous_const)).sub
        continuous_const
    have hv : Continuous (fun p : ℝ × ℝ => p.2 / B - 1) :=
      (continuous_snd.div_const B).sub continuous_const
    exact (continuous_latBasis_eval_pair hm hi).comp (hθ.prodMk hv)
  exact hcont.measurable.indicator hset

/-- **Pointwise kernel bound** (Lemma INT-5C, `int:lat-repair`): for `|E'/B - 1| ≤ 1` and every
`s : ℝ`, `|bufferKernel B m s E'| ≤ (m / B) * exp(4m)`. -/
theorem bufferKernel_abs_le {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {E' : ℝ} (hv : |E' / B - 1| ≤ 1) (s : ℝ) :
    |bufferKernel B m s E'| ≤ (m : ℝ) / B * Real.exp (4 * (m : ℝ)) := by
  have hmB : 0 ≤ (m : ℝ) / B := div_nonneg (Nat.cast_nonneg m) hB.le
  by_cases hs : s ∈ Ico B (2 * B)
  · rw [← biUnion_bufferSubinterval hB hm] at hs
    simp only [mem_iUnion, exists_prop] at hs
    obtain ⟨i, hi, hsi⟩ := hs
    rw [bufferKernel_eq_of_mem_subinterval hB hm hi hsi, abs_mul, abs_neg, abs_of_nonneg hmB]
    have hθ := (mem_bufferSubinterval_iff hB hm i s).mp hsi
    have hsum := latBasis_abs_sum_le_exp hm (bufferTheta B m i s) hθ.1 hθ.2.le (E' / B - 1) hv
    have hsingle : |(latBasis m (bufferTheta B m i s) i).eval (E' / B - 1)| ≤
        ∑ j ∈ Finset.range m, |(latBasis m (bufferTheta B m i s) j).eval (E' / B - 1)| :=
      Finset.single_le_sum (f := fun j => |(latBasis m (bufferTheta B m i s) j).eval (E' / B - 1)|)
        (fun j _ => abs_nonneg _) hi
    exact mul_le_mul_of_nonneg_left (hsingle.trans hsum) hmB
  · rw [bufferKernel_eq_zero_of_notMem hB hm hs, abs_zero]
    positivity

private lemma integrableOn_buffer_poly_term {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    (p : ℝ[X]) (E' : ℝ) {i : ℕ} (hi : i ∈ Finset.range m) :
    IntegrableOn
      (fun s => p.eval s * bufferKernel B m s E') (bufferSubinterval B m i) volume := by
  have hcongr : EqOn (fun s => p.eval s * bufferKernel B m s E')
      (fun s => p.eval s * (-((m : ℝ) / B) *
        (latBasis m (bufferTheta B m i s) i).eval (E' / B - 1)))
      (bufferSubinterval B m i) := by
    intro s hs
    dsimp only
    rw [bufferKernel_eq_of_mem_subinterval hB hm hi hs]
  refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ico
  have hθ : Continuous (fun s => bufferTheta B m i s) := by
    unfold bufferTheta
    exact (continuous_const.mul ((continuous_id.div_const B).sub continuous_const)).sub
      continuous_const
  have hcont : Continuous (fun s => p.eval s * (-((m : ℝ) / B) *
      (latBasis m (bufferTheta B m i s) i).eval (E' / B - 1))) :=
    p.continuous.mul (continuous_const.mul
      ((continuous_latBasis_eval_pair hm hi).comp (hθ.prodMk continuous_const)))
  exact hcont.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self

private lemma setIntegral_biUnion_range_aux {m : ℕ} {S : ℕ → Set ℝ} {f : ℝ → ℝ}
    (hS_meas : ∀ i ∈ Finset.range m, MeasurableSet (S i))
    (hS_disj : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≠ j → Disjoint (S i) (S j))
    (hf : ∀ i ∈ Finset.range m, IntegrableOn f (S i) volume) :
    ∫ s in ⋃ i ∈ Finset.range m, S i, f s = ∑ i ∈ Finset.range m, ∫ s in S i, f s := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (⋃ i ∈ Finset.range (m + 1), S i) = (⋃ i ∈ Finset.range m, S i) ∪ S m := by
      ext s
      simp only [mem_iUnion, Finset.mem_range, exists_prop, mem_union]
      constructor
      · rintro ⟨i, hi, hs⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact Or.inl ⟨i, h, hs⟩
        · exact Or.inr hs
      · rintro (⟨i, hi, hs⟩ | hs)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hs⟩
        · exact ⟨m, Nat.lt_succ_self m, hs⟩
    have hdisj_union : Disjoint (⋃ i ∈ Finset.range m, S i) (S m) := by
      rw [Set.disjoint_left]
      intro s hs1 hs2
      simp only [mem_iUnion, Finset.mem_range, exists_prop] at hs1
      obtain ⟨i, hi, hsi⟩ := hs1
      exact Set.disjoint_left.mp
        (hS_disj i (Finset.mem_range.mpr (Nat.lt_succ_of_lt hi)) m
          (Finset.mem_range.mpr (Nat.lt_succ_self m)) (Nat.ne_of_lt hi)) hsi hs2
    have hmeas_m : MeasurableSet (S m) := hS_meas m (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hint_union : IntegrableOn f (⋃ i ∈ Finset.range m, S i) volume := by
      refine integrableOn_finset_iUnion.mpr fun i hi =>
        hf i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have hint_m : IntegrableOn f (S m) volume := hf m (Finset.mem_range.mpr (Nat.lt_succ_self m))
    rw [hsplit, setIntegral_union hdisj_union hmeas_m hint_union hint_m, Finset.sum_range_succ]
    congr 1
    exact ih
      (fun i hi => hS_meas i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
      (fun i hi j hj hij => hS_disj i
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
        j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) hij)
      (fun i hi => hf i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))

private lemma integrableOn_finset_sum_Ico_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ico (0 : ℝ) 1) volume) :
    IntegrableOn (fun θ => ∑ i ∈ s, f i θ) (Ico (0 : ℝ) 1) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_Ico_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ico (0 : ℝ) 1) volume) :
    ∫ θ in Ico (0 : ℝ) 1, (∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in Ico (0 : ℝ) 1, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum := integrableOn_finset_sum_Ico_aux s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hsum,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Kernel total-variation bound** (Lemma INT-5C, `int:lat-repair`): for `|E'/B - 1| ≤ 1`,
`∫_{s ∈ [B, 2B)} |bufferKernel B m s E'| ds ≤ exp(4m)`. -/
theorem bufferKernel_integral_abs_le {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {E' : ℝ} (hv : |E' / B - 1| ≤ 1) :
    ∫ s in Ico B (2 * B), |bufferKernel B m s E'| ≤ Real.exp (4 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hB0 : B ≠ 0 := hB.ne'
  have hmB : 0 ≤ (m : ℝ) / B := div_nonneg hm_pos.le hB.le
  rw [← biUnion_bufferSubinterval hB hm]
  have hint_sub : ∀ i ∈ Finset.range m,
      IntegrableOn (fun s => |bufferKernel B m s E'|) (bufferSubinterval B m i) volume := by
    intro i hi
    have h1 := (integrableOn_buffer_poly_term hB hm 1 E' hi).abs
    simpa only [IntegrableOn, Polynomial.eval_one, one_mul] using h1
  rw [setIntegral_biUnion_range_aux (S := bufferSubinterval B m) (fun _ _ => measurableSet_Ico)
    (fun _ _ _ _ hij => bufferSubinterval_disjoint hB hm hij) hint_sub]
  have hterm : ∀ i ∈ Finset.range m,
      ∫ s in bufferSubinterval B m i, |bufferKernel B m s E'| =
        ∫ θ in Ico (0 : ℝ) 1, |(latBasis m θ i).eval (E' / B - 1)| := by
    intro i hi
    have hcongr : ∫ s in bufferSubinterval B m i, |bufferKernel B m s E'| =
        ∫ s in bufferSubinterval B m i,
          ((m : ℝ) / B) * |(latBasis m (bufferTheta B m i s) i).eval (E' / B - 1)| := by
      refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
      rw [bufferKernel_eq_of_mem_subinterval hB hm hi hs, abs_mul, abs_neg, abs_of_nonneg hmB]
    rw [hcongr, setIntegral_bufferSubinterval hB hm i]
    have hsimp : (fun θ => ((m : ℝ) / B) *
        |(latBasis m (bufferTheta B m i (bufferPoint B m i θ)) i).eval (E' / B - 1)|) =
        (fun θ => ((m : ℝ) / B) * |(latBasis m θ i).eval (E' / B - 1)|) := by
      ext θ
      rw [bufferTheta_bufferPoint hB hm]
    rw [hsimp, integral_const_mul, ← mul_assoc]
    have hcancel : (B / m) * ((m : ℝ) / B) = 1 := by field_simp
    rw [hcancel, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hint_θ : ∀ i ∈ Finset.range m,
      IntegrableOn (fun θ => |(latBasis m θ i).eval (E' / B - 1)|) (Ico (0 : ℝ) 1) volume := by
    intro i hi
    have hcont : Continuous (fun θ => |(latBasis m θ i).eval (E' / B - 1)|) :=
      continuous_abs.comp ((continuous_latBasis_eval_pair hm hi).comp
        (continuous_id.prodMk continuous_const))
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [← integral_finset_sum_Ico_aux (Finset.range m) _ hint_θ]
  have hsum_int : IntegrableOn
      (fun θ => ∑ i ∈ Finset.range m, |(latBasis m θ i).eval (E' / B - 1)|) (Ico (0 : ℝ) 1) volume :=
    integrableOn_finset_sum_Ico_aux (Finset.range m) _ hint_θ
  have hle : ∫ θ in Ico (0 : ℝ) 1, (∑ i ∈ Finset.range m, |(latBasis m θ i).eval (E' / B - 1)|) ≤
      ∫ _θ in Ico (0 : ℝ) 1, Real.exp (4 * (m : ℝ)) := by
    refine setIntegral_mono_on hsum_int (integrableOn_const (by simp)) measurableSet_Ico ?_
    intro θ hθ
    exact latBasis_abs_sum_le_exp hm θ hθ.1 hθ.2.le (E' / B - 1) hv
  simpa [Real.volume_real_Ico_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hle

/-- **Kernel moment cancellation** (Lemma INT-5C, `int:lat-repair`): for every real polynomial `p`
of degree `< m` and every `E' : ℝ`,
`p.eval E' + ∫_{s ∈ [B, 2B)} p(s) * bufferKernel B m s E' ds = 0`. -/
theorem bufferKernel_moment {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    (p : ℝ[X]) (hp : p.degree < m) (E' : ℝ) :
    p.eval E' + ∫ s in Ico B (2 * B), p.eval s * bufferKernel B m s E' = 0 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hB0 : B ≠ 0 := hB.ne'
  rw [← biUnion_bufferSubinterval hB hm]
  rw [setIntegral_biUnion_range_aux (S := bufferSubinterval B m) (fun _ _ => measurableSet_Ico)
    (fun _ _ _ _ hij => bufferSubinterval_disjoint hB hm hij)
    (fun i hi => integrableOn_buffer_poly_term hB hm p E' hi)]
  have hterm : ∀ i ∈ Finset.range m,
      ∫ s in bufferSubinterval B m i, p.eval s * bufferKernel B m s E' =
        -(∫ θ in Ico (0 : ℝ) 1,
          (latBasis m θ i).eval (E' / B - 1) * p.eval (bufferPoint B m i θ)) := by
    intro i hi
    have hcongr : ∫ s in bufferSubinterval B m i, p.eval s * bufferKernel B m s E' =
        ∫ s in bufferSubinterval B m i,
          (-((m : ℝ) / B)) *
            ((latBasis m (bufferTheta B m i s) i).eval (E' / B - 1) * p.eval s) := by
      refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
      rw [bufferKernel_eq_of_mem_subinterval hB hm hi hs]
      ring
    rw [hcongr, setIntegral_bufferSubinterval hB hm i]
    have hsimp : (fun θ => (-((m : ℝ) / B)) *
        ((latBasis m (bufferTheta B m i (bufferPoint B m i θ)) i).eval (E' / B - 1) *
          p.eval (bufferPoint B m i θ))) =
        (fun θ => (-((m : ℝ) / B)) *
          ((latBasis m θ i).eval (E' / B - 1) * p.eval (bufferPoint B m i θ))) := by
      ext θ
      rw [bufferTheta_bufferPoint hB hm]
    rw [hsimp, integral_const_mul, ← mul_assoc]
    have hcancel : (B / m) * (-((m : ℝ) / B)) = -1 := by field_simp
    rw [hcancel, neg_one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  have hint_θ : ∀ i ∈ Finset.range m,
      IntegrableOn
        (fun θ => (latBasis m θ i).eval (E' / B - 1) * p.eval (bufferPoint B m i θ))
        (Ico (0 : ℝ) 1) volume := by
    intro i hi
    have hpt : Continuous (fun θ => bufferPoint B m i θ) := by
      simp_rw [bufferPoint_eq_add_mul]
      exact continuous_const.add (continuous_const.mul continuous_id)
    have hcont : Continuous
        (fun θ => (latBasis m θ i).eval (E' / B - 1) * p.eval (bufferPoint B m i θ)) :=
      ((continuous_latBasis_eval_pair hm hi).comp
        (continuous_id.prodMk continuous_const)).mul (p.continuous.comp hpt)
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [← integral_finset_sum_Ico_aux (Finset.range m) _ hint_θ]
  -- Affine reparametrisation `q(x) = p(B(1 + x))` has `q.degree < m`.
  let q : ℝ[X] := p.comp (Polynomial.C B * (1 + Polynomial.X))
  have hlin_deg : (Polynomial.C B * (1 + Polynomial.X)).natDegree = 1 := by
    have h1 : (1 + Polynomial.X : ℝ[X]) = Polynomial.X + Polynomial.C 1 := by
      rw [map_one, add_comm]
    rw [h1, Polynomial.natDegree_C_mul hB0, Polynomial.natDegree_X_add_C]
  have hq_deg : q.degree < m := by
    by_cases hp0 : p = 0
    · simp [q, hp0]
    · have hq_nat : q.natDegree = p.natDegree := by
        simp [q, Polynomial.natDegree_comp, hlin_deg]
      have hp_nat : p.natDegree < m := by
        rw [Polynomial.degree_eq_natDegree hp0] at hp
        exact_mod_cast hp
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hq_nat.le.trans_lt hp_nat)
  have hpointwise : ∀ θ : ℝ,
      (∑ i ∈ Finset.range m, (latBasis m θ i).eval (E' / B - 1) * p.eval (bufferPoint B m i θ)) =
        p.eval E' := by
    intro θ
    have hrew : ∀ i ∈ Finset.range m,
        p.eval (bufferPoint B m i θ) = q.eval (latNode m θ i) := by
      intro i _
      simp [q, Polynomial.eval_comp, bufferPoint]
    calc ∑ i ∈ Finset.range m, (latBasis m θ i).eval (E' / B - 1) * p.eval (bufferPoint B m i θ)
        = ∑ i ∈ Finset.range m, (latBasis m θ i).eval (E' / B - 1) * q.eval (latNode m θ i) :=
          Finset.sum_congr rfl fun i hi => by rw [hrew i hi]
      _ = q.eval (E' / B - 1) := latBasis_moment hm θ q hq_deg (E' / B - 1)
      _ = p.eval (B * (1 + (E' / B - 1))) := by simp [q, Polynomial.eval_comp]
      _ = p.eval E' := by congr 1; field_simp; ring
  simp_rw [hpointwise]
  have hint_const : ∫ _θ in Ico (0 : ℝ) 1, p.eval E' = p.eval E' := by
    simp [Real.volume_real_Ico_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [hint_const]
  ring

/-! ## Buffer density of a weighted measure `h · μ` (bounded-density route) -/

/-- The averaged Lagrange buffer Lebesgue density `H_B(h μ)` for a density `h` against a measure `μ`
on one row (Lemma INT-5C, `int:lat-repair`, and `INT6_LEAN_PATH.md`). -/
noncomputable def bufferDensityOfFunc (B : ℝ) (m : ℕ) (μ : Measure ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ E', bufferKernel B m s E' * h E' ∂μ

lemma bufferDensityOfFunc_eq_zero_of_notMem {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    (μ : Measure ℝ) (h : ℝ → ℝ) {s : ℝ} (hs : s ∉ Ico B (2 * B)) :
    bufferDensityOfFunc B m μ h s = 0 := by
  unfold bufferDensityOfFunc
  simp [bufferKernel_eq_zero_of_notMem hB hm hs]

lemma bufferDensityOfFunc_eq_on_subinterval {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    (μ : Measure ℝ) (h : ℝ → ℝ) {i : ℕ} (hi : i ∈ Finset.range m)
    {s : ℝ} (hs : s ∈ bufferSubinterval B m i) :
    bufferDensityOfFunc B m μ h s =
      -((m : ℝ) / B) * ∫ E', (latBasis m (bufferTheta B m i s) i).eval (E' / B - 1) * h E' ∂μ := by
  unfold bufferDensityOfFunc
  have hrew : (fun E' => bufferKernel B m s E' * h E') =
      fun E' => -((m : ℝ) / B) * ((latBasis m (bufferTheta B m i s) i).eval (E' / B - 1) * h E') := by
    ext E'
    rw [bufferKernel_eq_of_mem_subinterval hB hm hi hs, mul_assoc]
  rw [hrew, integral_const_mul]

lemma bufferDensityOfFunc_measurable (B : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (μ : Measure ℝ) [SFinite μ] {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (bufferDensityOfFunc B m μ h) := by
  have hprod : Measurable (fun p : ℝ × ℝ => bufferKernel B m p.1 p.2 * h p.2) :=
    (bufferKernel_measurable B hm).mul (hh.comp measurable_snd)
  exact hprod.stronglyMeasurable.integral_prod_right.measurable

private lemma integrable_bufferKernel_mul {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {μ : Measure ℝ} {h : ℝ → ℝ} (hh : Integrable h μ)
    (hsupp : ∀ᵐ E' ∂μ, |E' / B - 1| ≤ 1) (s : ℝ) :
    Integrable (fun E' => bufferKernel B m s E' * h E') μ := by
  set C : ℝ := (m : ℝ) / B * Real.exp (4 * (m : ℝ))
  have hmeas_s : Measurable (fun E' => bufferKernel B m s E') :=
    (bufferKernel_measurable B hm).comp (measurable_const.prodMk measurable_id)
  refine (hh.abs.const_mul C).mono' (hmeas_s.aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
  filter_upwards [hsupp] with E' hE'
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (bufferKernel_abs_le hB hm hE' s) (abs_nonneg _)

lemma bufferDensityOfFunc_add {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {μ : Measure ℝ} {h₁ h₂ : ℝ → ℝ} (hh₁ : Integrable h₁ μ) (hh₂ : Integrable h₂ μ)
    (hsupp : ∀ᵐ E' ∂μ, |E' / B - 1| ≤ 1) (s : ℝ) :
    bufferDensityOfFunc B m μ (h₁ + h₂) s =
      bufferDensityOfFunc B m μ h₁ s + bufferDensityOfFunc B m μ h₂ s := by
  unfold bufferDensityOfFunc
  have hrew : (fun E' => bufferKernel B m s E' * (h₁ + h₂) E') =
      fun E' => bufferKernel B m s E' * h₁ E' + bufferKernel B m s E' * h₂ E' := by
    ext E'; simp [Pi.add_apply, mul_add]
  rw [hrew, integral_add (integrable_bufferKernel_mul hB hm hh₁ hsupp s)
    (integrable_bufferKernel_mul hB hm hh₂ hsupp s)]

lemma bufferDensityOfFunc_neg (B : ℝ) (m : ℕ) (μ : Measure ℝ) (h : ℝ → ℝ) (s : ℝ) :
    bufferDensityOfFunc B m μ (-h) s = -bufferDensityOfFunc B m μ h s := by
  unfold bufferDensityOfFunc
  have hrew : (fun E' => bufferKernel B m s E' * (-h) E') =
      fun E' => -(bufferKernel B m s E' * h E') := by
    ext E'; simp [Pi.neg_apply]
  rw [hrew, integral_neg]

lemma bufferDensityOfFunc_const_mul (B : ℝ) (m : ℕ) (μ : Measure ℝ) (c : ℝ) (h : ℝ → ℝ) (s : ℝ) :
    bufferDensityOfFunc B m μ (fun E' => c * h E') s = c * bufferDensityOfFunc B m μ h s := by
  unfold bufferDensityOfFunc
  have hrew : (fun E' => bufferKernel B m s E' * (c * h E')) =
      fun E' => c * (bufferKernel B m s E' * h E') := by
    ext E'; ring
  rw [hrew, integral_const_mul]

/-- **Pointwise Lebesgue density bound for `H_B(h μ)`** (Lemma INT-5C, `int:lat-repair`):
`|(H_B(h μ))(s)| ≤ (m / B) * exp(4m) * ∫ |h| ∂μ`. -/
theorem bufferDensityOfFunc_abs_le {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {μ : Measure ℝ} {h : ℝ → ℝ} (hh : Integrable h μ)
    (hsupp : ∀ᵐ E' ∂μ, |E' / B - 1| ≤ 1) (s : ℝ) :
    |bufferDensityOfFunc B m μ h s| ≤
      (m : ℝ) / B * Real.exp (4 * (m : ℝ)) * ∫ E', |h E'| ∂μ := by
  set C : ℝ := (m : ℝ) / B * Real.exp (4 * (m : ℝ))
  have hmeas_s : Measurable (fun E' => bufferKernel B m s E') :=
    (bufferKernel_measurable B hm).comp (measurable_const.prodMk measurable_id)
  have hint_prod : Integrable (fun E' => bufferKernel B m s E' * h E') μ := by
    refine (hh.abs.const_mul C).mono' (hmeas_s.aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
    filter_upwards [hsupp] with E' hE'
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (bufferKernel_abs_le hB hm hE' s) (abs_nonneg _)
  calc |bufferDensityOfFunc B m μ h s|
      ≤ ∫ E', |bufferKernel B m s E' * h E'| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ E', C * |h E'| ∂μ := by
        refine integral_mono_ae hint_prod.abs (hh.abs.const_mul C) ?_
        filter_upwards [hsupp] with E' hE'
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (bufferKernel_abs_le hB hm hE' s) (abs_nonneg _)
    _ = C * ∫ E', |h E'| ∂μ := integral_const_mul C _

/-- **Converted `dω_J`-density bound for `H_B(h μ)`** (Lemma INT-5C, `int:lat-repair`, line 170;
`INT6_LEAN_PATH.md`): multiplying the Lebesgue density by `√(s² - J²)` gives
`√(s² - J²) * |(H_B(h μ))(s)| ≤ 2m * exp(4m) * ∫ |h| ∂μ` for every `s, J : ℝ`. -/
theorem bufferDensityOfFunc_omega_abs_le {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {μ : Measure ℝ} {h : ℝ → ℝ} (hh : Integrable h μ)
    (hsupp : ∀ᵐ E' ∂μ, |E' / B - 1| ≤ 1) (J s : ℝ) :
    Real.sqrt (s ^ 2 - J ^ 2) * |bufferDensityOfFunc B m μ h s| ≤
      2 * (m : ℝ) * Real.exp (4 * (m : ℝ)) * ∫ E', |h E'| ∂μ := by
  by_cases hs : s ∈ Ico B (2 * B)
  · have hsqrt : Real.sqrt (s ^ 2 - J ^ 2) ≤ 2 * B := by
      have hle : s ^ 2 - J ^ 2 ≤ (2 * B) ^ 2 := by
        have hs0 : 0 ≤ s := hB.le.trans hs.1
        have hsq : s ^ 2 ≤ (2 * B) ^ 2 := by nlinarith [hs.2]
        nlinarith [sq_nonneg J]
      calc Real.sqrt (s ^ 2 - J ^ 2)
          ≤ Real.sqrt ((2 * B) ^ 2) := Real.sqrt_le_sqrt hle
        _ = 2 * B := Real.sqrt_sq (by linarith)
    have hd := bufferDensityOfFunc_abs_le hB hm hh hsupp s
    have hB0 : B ≠ 0 := hB.ne'
    calc Real.sqrt (s ^ 2 - J ^ 2) * |bufferDensityOfFunc B m μ h s|
        ≤ (2 * B) * ((m : ℝ) / B * Real.exp (4 * (m : ℝ)) * ∫ E', |h E'| ∂μ) :=
          mul_le_mul hsqrt hd (abs_nonneg _) (by linarith)
      _ = 2 * (m : ℝ) * Real.exp (4 * (m : ℝ)) * ∫ E', |h E'| ∂μ := by field_simp
  · rw [bufferDensityOfFunc_eq_zero_of_notMem hB hm μ h hs, abs_zero, mul_zero]
    have hint_nn : 0 ≤ ∫ E', |h E'| ∂μ := integral_nonneg fun _ => abs_nonneg _
    positivity

/-- **Total-variation (`L¹`) bound for `H_B(h μ)`** (Lemma INT-5C, `int:lat-repair`):
`∫_{s ∈ [B, 2B)} |(H_B(h μ))(s)| ds ≤ exp(4m) * ∫ |h| ∂μ`. -/
theorem bufferDensityOfFunc_integral_abs_le {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {μ : Measure ℝ} [SFinite μ] {h : ℝ → ℝ} (hh : Integrable h μ)
    (hsupp : ∀ᵐ E' ∂μ, |E' / B - 1| ≤ 1) :
    ∫ s in Ico B (2 * B), |bufferDensityOfFunc B m μ h s| ≤
      Real.exp (4 * (m : ℝ)) * ∫ E', |h E'| ∂μ := by
  let νs : Measure ℝ := volume.restrict (Ico B (2 * B))
  have : IsFiniteMeasure νs := ⟨by
    simp only [νs, Measure.restrict_apply_univ, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top⟩
  set C : ℝ := (m : ℝ) / B * Real.exp (4 * (m : ℝ))
  have hprod_int : Integrable (fun p : ℝ × ℝ => |bufferKernel B m p.1 p.2| * |h p.2|) (νs.prod μ) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => |bufferKernel B m p.1 p.2| * |h p.2|)
        (νs.prod μ) :=
      (continuous_abs.measurable.comp (bufferKernel_measurable B hm)).aestronglyMeasurable.mul
        (hh.aestronglyMeasurable.norm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hdom : Integrable (fun p : ℝ × ℝ => C * |h p.2|) (νs.prod μ) := by
      have hc : Integrable (fun _ : ℝ => C) νs := integrable_const C
      simpa using hc.mul_prod hh.abs
    refine hdom.mono' hmeas ?_
    have hsupp_prod : ∀ᵐ p : ℝ × ℝ ∂(νs.prod μ), |p.2 / B - 1| ≤ 1 :=
      Measure.ae_prod_iff_ae_ae (measurableSet_le
        (continuous_abs.measurable.comp ((measurable_snd.div_const B).sub measurable_const))
        measurable_const) |>.mpr (Eventually.of_forall fun _ => hsupp)
    filter_upwards [hsupp_prod] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (bufferKernel_abs_le hB hm hp p.1) (abs_nonneg _)
  have hstep1 : ∀ s : ℝ, |bufferDensityOfFunc B m μ h s| ≤
      ∫ E', |bufferKernel B m s E'| * |h E'| ∂μ := by
    intro s
    calc |bufferDensityOfFunc B m μ h s|
        ≤ ∫ E', |bufferKernel B m s E' * h E'| ∂μ := abs_integral_le_integral_abs
      _ = ∫ E', |bufferKernel B m s E'| * |h E'| ∂μ := by simp_rw [abs_mul]
  have hmeas_lhs : AEStronglyMeasurable (fun s => |bufferDensityOfFunc B m μ h s|) νs := by
    have hprod_m : AEStronglyMeasurable (fun p : ℝ × ℝ => bufferKernel B m p.1 p.2 * h p.2)
        (νs.prod μ) :=
      (bufferKernel_measurable B hm).aestronglyMeasurable.mul
        (hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact hprod_m.integral_prod_right'.norm
  have hint_lhs : Integrable (fun s => |bufferDensityOfFunc B m μ h s|) νs := by
    refine (integrable_const (C * ∫ E', |h E'| ∂μ)).mono' hmeas_lhs ?_
    exact Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_abs]
      exact bufferDensityOfFunc_abs_le hB hm hh hsupp s
  calc ∫ s in Ico B (2 * B), |bufferDensityOfFunc B m μ h s|
      ≤ ∫ s, (∫ E', |bufferKernel B m s E'| * |h E'| ∂μ) ∂νs :=
        integral_mono hint_lhs hprod_int.integral_prod_left hstep1
    _ = ∫ E', (∫ s, |bufferKernel B m s E'| * |h E'| ∂νs) ∂μ :=
        integral_integral_swap hprod_int
    _ = ∫ E', (∫ s in Ico B (2 * B), |bufferKernel B m s E'|) * |h E'| ∂μ := by
        congr 1; ext E'; exact integral_mul_const _ _
    _ ≤ ∫ E', Real.exp (4 * (m : ℝ)) * |h E'| ∂μ := by
        have hint_mid : Integrable
            (fun E' => (∫ s in Ico B (2 * B), |bufferKernel B m s E'|) * |h E'|) μ := by
          have h := hprod_int.integral_prod_right
          simpa only [integral_mul_const] using h
        refine integral_mono_ae hint_mid (hh.abs.const_mul (Real.exp (4 * (m : ℝ)))) ?_
        filter_upwards [hsupp] with E' hE'
        exact mul_le_mul_of_nonneg_right (bufferKernel_integral_abs_le hB hm hE') (abs_nonneg _)
    _ = Real.exp (4 * (m : ℝ)) * ∫ E', |h E'| ∂μ := integral_const_mul _ _

/-- **Total-variation (`L¹`) bound over all of `ℝ` for `H_B(h μ)`** (since `H_B(h μ)` vanishes
outside `[B, 2B)`). -/
theorem bufferDensityOfFunc_integral_abs_univ_le {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {μ : Measure ℝ} [SFinite μ] {h : ℝ → ℝ} (hh : Integrable h μ)
    (hsupp : ∀ᵐ E' ∂μ, |E' / B - 1| ≤ 1) :
    ∫ s, |bufferDensityOfFunc B m μ h s| ≤ Real.exp (4 * (m : ℝ)) * ∫ E', |h E'| ∂μ := by
  have hEq : ∫ s, |bufferDensityOfFunc B m μ h s| =
      ∫ s in Ico B (2 * B), |bufferDensityOfFunc B m μ h s| := by
    rw [← integral_indicator measurableSet_Ico]
    congr 1; ext s
    by_cases hs : s ∈ Ico B (2 * B)
    · simp [Set.indicator_of_mem hs]
    · simp [Set.indicator_of_notMem hs, bufferDensityOfFunc_eq_zero_of_notMem hB hm μ h hs]
  rw [hEq]
  exact bufferDensityOfFunc_integral_abs_le hB hm hh hsupp

/-- **Combined total-variation bound for `R_B(h μ) = h μ + H_B(h μ)`** (Lemma INT-5C,
`int:lat-repair`, line 154: `‖R_B ν‖_TV ≤ 2 e^{4m} ‖ν‖_TV`). -/
theorem bufferDensityOfFunc_total_tv_le {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {μ : Measure ℝ} [SFinite μ] {h : ℝ → ℝ} (hh : Integrable h μ)
    (hsupp : ∀ᵐ E' ∂μ, |E' / B - 1| ≤ 1) :
    (∫ E', |h E'| ∂μ) + (∫ s in Ico B (2 * B), |bufferDensityOfFunc B m μ h s|) ≤
      2 * Real.exp (4 * (m : ℝ)) * ∫ E', |h E'| ∂μ := by
  have h1 := bufferDensityOfFunc_integral_abs_le hB hm hh hsupp
  have hexp : (1 : ℝ) ≤ Real.exp (4 * (m : ℝ)) := Real.one_le_exp (by positivity)
  have hint_nn : 0 ≤ ∫ E', |h E'| ∂μ := integral_nonneg fun _ => abs_nonneg _
  nlinarith

/-- Lebesgue integrability of `H_B(h μ)` on all of `ℝ`. -/
lemma bufferDensityOfFunc_integrable {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {μ : Measure ℝ} [SFinite μ] {h : ℝ → ℝ} (hh : Integrable h μ)
    (hsupp : ∀ᵐ E' ∂μ, |E' / B - 1| ≤ 1) :
    Integrable (bufferDensityOfFunc B m μ h) volume := by
  let νs : Measure ℝ := volume.restrict (Ico B (2 * B))
  have : IsFiniteMeasure νs := ⟨by
    simp only [νs, Measure.restrict_apply_univ, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top⟩
  have hprod_m : AEStronglyMeasurable (fun p : ℝ × ℝ => bufferKernel B m p.1 p.2 * h p.2)
      (νs.prod μ) :=
    (bufferKernel_measurable B hm).aestronglyMeasurable.mul
      (hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hint_on : IntegrableOn (bufferDensityOfFunc B m μ h) (Ico B (2 * B)) volume := by
    refine (integrable_const ((m : ℝ) / B * Real.exp (4 * (m : ℝ)) * ∫ E', |h E'| ∂μ)).mono'
      hprod_m.integral_prod_right' (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs]
    exact bufferDensityOfFunc_abs_le hB hm hh hsupp s
  have hEq : (Ico B (2 * B)).indicator (bufferDensityOfFunc B m μ h) =
      bufferDensityOfFunc B m μ h := by
    ext s
    by_cases hs : s ∈ Ico B (2 * B)
    · simp [Set.indicator_of_mem hs]
    · simp [Set.indicator_of_notMem hs, bufferDensityOfFunc_eq_zero_of_notMem hB hm μ h hs]
  rw [← hEq]
  exact (integrable_indicator_iff measurableSet_Ico).mpr hint_on

/-- **Moment cancellation for `H_B(h μ)`** (Lemma INT-5C, `int:lat-repair`, and
`INT6_LEAN_PATH.md`): for every real polynomial `p` with `p.degree < m`,
`∫ E', p(E') h(E') ∂μ + ∫_{s ∈ [B, 2B)} p(s) (H_B(h μ))(s) ds = 0`. -/
theorem bufferDensityOfFunc_moment {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {μ : Measure ℝ} [SFinite μ] {h : ℝ → ℝ} (hh : Integrable h μ)
    (hsupp : ∀ᵐ E' ∂μ, |E' / B - 1| ≤ 1)
    (p : ℝ[X]) (hp : p.degree < m) :
    ∫ E', p.eval E' * h E' ∂μ +
      ∫ s in Ico B (2 * B), p.eval s * bufferDensityOfFunc B m μ h s = 0 := by
  let νs : Measure ℝ := volume.restrict (Ico B (2 * B))
  have : IsFiniteMeasure νs := ⟨by
    simp only [νs, Measure.restrict_apply_univ, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top⟩
  -- Bound `|p.eval s|` on the compact interval `[B, 2B]`.
  obtain ⟨P, hP⟩ := (isCompact_Icc (a := B) (b := 2 * B)).exists_bound_of_continuousOn
    (f := fun s => p.eval s) p.continuous.continuousOn
  set P₀ : ℝ := max P 0
  have hP₀_nn : 0 ≤ P₀ := le_max_right _ _
  have hP₀ : ∀ s ∈ Ico B (2 * B), |p.eval s| ≤ P₀ := fun s hs => by
    have := hP s (Ico_subset_Icc_self hs)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  set C : ℝ := (m : ℝ) / B * Real.exp (4 * (m : ℝ))
  have hprod_int : Integrable
      (fun q : ℝ × ℝ => p.eval q.1 * (bufferKernel B m q.1 q.2 * h q.2)) (νs.prod μ) := by
    have hmeas : AEStronglyMeasurable
        (fun q : ℝ × ℝ => p.eval q.1 * (bufferKernel B m q.1 q.2 * h q.2)) (νs.prod μ) :=
      (p.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
        ((bufferKernel_measurable B hm).aestronglyMeasurable.mul
          (hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    have hdom : Integrable (fun q : ℝ × ℝ => (P₀ * C) * |h q.2|) (νs.prod μ) := by
      have hc : Integrable (fun _ : ℝ => P₀ * C) νs := integrable_const _
      simpa using hc.mul_prod hh.abs
    refine hdom.mono' hmeas ?_
    have hs_ae : ∀ᵐ q : ℝ × ℝ ∂(νs.prod μ), q.1 ∈ Ico B (2 * B) := by
      have h1 : ∀ᵐ s ∂νs, s ∈ Ico B (2 * B) := ae_restrict_mem measurableSet_Ico
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ico.preimage measurable_fst)).mpr
        (h1.mono fun s hs => Eventually.of_forall fun _ => hs)
    have hE_ae : ∀ᵐ q : ℝ × ℝ ∂(νs.prod μ), |q.2 / B - 1| ≤ 1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_le
        (continuous_abs.measurable.comp ((measurable_snd.div_const B).sub measurable_const))
        measurable_const)).mpr (Eventually.of_forall fun _ => hsupp)
    filter_upwards [hs_ae, hE_ae] with q hq1 hq2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hP₀ q.1 hq1) (bufferKernel_abs_le hB hm hq2 q.1) (abs_nonneg _) hP₀_nn)
      (abs_nonneg _)
  have hinner : ∫ s in Ico B (2 * B), p.eval s * bufferDensityOfFunc B m μ h s =
      ∫ s, (∫ E', p.eval s * (bufferKernel B m s E' * h E') ∂μ) ∂νs := by
    congr 1; ext s
    exact (integral_const_mul (p.eval s) _).symm
  rw [hinner, integral_integral_swap hprod_int]
  have houter : ∀ E' : ℝ,
      ∫ s, p.eval s * (bufferKernel B m s E' * h E') ∂νs = -(p.eval E' * h E') := by
    intro E'
    have hrew : (fun s => p.eval s * (bufferKernel B m s E' * h E')) =
        fun s => (p.eval s * bufferKernel B m s E') * h E' := by
      ext s; ring
    rw [hrew, integral_mul_const]
    have hmom := bufferKernel_moment hB hm p hp E'
    have hval : ∫ s in Ico B (2 * B), p.eval s * bufferKernel B m s E' = -p.eval E' := by linarith
    change (∫ s in Ico B (2 * B), p.eval s * bufferKernel B m s E') * h E' = -(p.eval E' * h E')
    rw [hval]
    ring
  simp_rw [houter, integral_neg]
  ring

/-- **Moment cancellation over all of `ℝ`** for `H_B(h μ)` (since `H_B(h μ)` vanishes outside
`[B, 2B)`). -/
theorem bufferDensityOfFunc_moment_univ {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {μ : Measure ℝ} [SFinite μ] {h : ℝ → ℝ} (hh : Integrable h μ)
    (hsupp : ∀ᵐ E' ∂μ, |E' / B - 1| ≤ 1)
    (p : ℝ[X]) (hp : p.degree < m) :
    ∫ E', p.eval E' * h E' ∂μ + ∫ s, p.eval s * bufferDensityOfFunc B m μ h s = 0 := by
  have hEq : ∫ s, p.eval s * bufferDensityOfFunc B m μ h s =
      ∫ s in Ico B (2 * B), p.eval s * bufferDensityOfFunc B m μ h s := by
    rw [← integral_indicator measurableSet_Ico]
    congr 1; ext s
    by_cases hs : s ∈ Ico B (2 * B)
    · simp [Set.indicator_of_mem hs]
    · simp [Set.indicator_of_notMem hs, bufferDensityOfFunc_eq_zero_of_notMem hB hm μ h hs]
  rw [hEq]
  exact bufferDensityOfFunc_moment hB hm hh hsupp p hp

/-! ## Specializations to a finite measure `ν` and a signed difference `νp - νm` -/

/-- The averaged Lagrange buffer Lebesgue density `H_B ν` for a finite measure `ν` on one row
(Lemma INT-5C, `int:lat-repair`). -/
noncomputable def bufferDensity (B : ℝ) (m : ℕ) (ν : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ E', bufferKernel B m s E' ∂ν

lemma bufferDensity_eq_ofFunc (B : ℝ) (m : ℕ) (ν : Measure ℝ) (s : ℝ) :
    bufferDensity B m ν s = bufferDensityOfFunc B m ν (fun _ => 1) s := by
  simp [bufferDensity, bufferDensityOfFunc]

lemma bufferDensity_eq_zero_of_notMem {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    (ν : Measure ℝ) {s : ℝ} (hs : s ∉ Ico B (2 * B)) :
    bufferDensity B m ν s = 0 := by
  rw [bufferDensity_eq_ofFunc]
  exact bufferDensityOfFunc_eq_zero_of_notMem hB hm ν _ hs

lemma bufferDensity_eq_on_subinterval {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    (ν : Measure ℝ) {i : ℕ} (hi : i ∈ Finset.range m) {s : ℝ} (hs : s ∈ bufferSubinterval B m i) :
    bufferDensity B m ν s =
      -((m : ℝ) / B) * ∫ E', (latBasis m (bufferTheta B m i s) i).eval (E' / B - 1) ∂ν := by
  rw [bufferDensity_eq_ofFunc, bufferDensityOfFunc_eq_on_subinterval hB hm ν _ hi hs]
  simp

lemma bufferDensity_measurable (B : ℝ) {m : ℕ} (hm : 1 ≤ m) (ν : Measure ℝ) [SFinite ν] :
    Measurable (bufferDensity B m ν) := by
  have heq : bufferDensity B m ν = bufferDensityOfFunc B m ν (fun _ => 1) :=
    funext (bufferDensity_eq_ofFunc B m ν)
  rw [heq]
  exact bufferDensityOfFunc_measurable B hm ν measurable_const

/-- **Pointwise density bound for `H_B ν`** (Lemma INT-5C, `int:lat-repair`):
`|(H_B ν)(s)| ≤ (m / B) * exp(4m) * ν.real univ`. -/
theorem bufferDensity_abs_le {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ∀ᵐ E' ∂ν, |E' / B - 1| ≤ 1) (s : ℝ) :
    |bufferDensity B m ν s| ≤ (m : ℝ) / B * Real.exp (4 * (m : ℝ)) * ν.real Set.univ := by
  rw [bufferDensity_eq_ofFunc]
  simpa using bufferDensityOfFunc_abs_le hB hm (integrable_const (1 : ℝ)) hsupp s

/-- **Total-variation (`L¹`) bound for `H_B ν`** (Lemma INT-5C, `int:lat-repair`):
`∫_{s ∈ [B, 2B)} |(H_B ν)(s)| ds ≤ exp(4m) * ν.real univ`. -/
theorem bufferDensity_integral_abs_le {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ∀ᵐ E' ∂ν, |E' / B - 1| ≤ 1) :
    ∫ s in Ico B (2 * B), |bufferDensity B m ν s| ≤ Real.exp (4 * (m : ℝ)) * ν.real Set.univ := by
  have heq : (fun s => |bufferDensity B m ν s|) =
      fun s => |bufferDensityOfFunc B m ν (fun _ => 1) s| := by
    ext s; rw [bufferDensity_eq_ofFunc]
  rw [heq]
  simpa using bufferDensityOfFunc_integral_abs_le hB hm (integrable_const (1 : ℝ)) hsupp

/-- **Moment cancellation for `H_B ν`** (Lemma INT-5C, `int:lat-repair`): for every real
polynomial `p` of degree `< m`,
`∫ E', p(E') ∂ν + ∫_{s ∈ [B, 2B)} p(s) (H_B ν)(s) ds = 0`. -/
theorem bufferDensity_moment {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ∀ᵐ E' ∂ν, |E' / B - 1| ≤ 1)
    (p : ℝ[X]) (hp : p.degree < m) :
    ∫ E', p.eval E' ∂ν + ∫ s in Ico B (2 * B), p.eval s * bufferDensity B m ν s = 0 := by
  have heq : (fun s => p.eval s * bufferDensity B m ν s) =
      fun s => p.eval s * bufferDensityOfFunc B m ν (fun _ => 1) s := by
    ext s; rw [bufferDensity_eq_ofFunc]
  rw [heq]
  simpa using bufferDensityOfFunc_moment hB hm (integrable_const (1 : ℝ)) hsupp p hp

/-- The buffer Lebesgue density of a finite signed measure represented as `νp - νm`
(matching `RepairIdentity.lean`'s `η = ηp - ηm` convention). -/
noncomputable def bufferDensitySigned (B : ℝ) (m : ℕ) (νp νm : Measure ℝ) (s : ℝ) : ℝ :=
  bufferDensity B m νp s - bufferDensity B m νm s

/-- **Pointwise density bound for `H_B(νp - νm)`** (Lemma INT-5C, `int:lat-repair`). -/
theorem bufferDensitySigned_abs_le {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {νp νm : Measure ℝ} [IsFiniteMeasure νp] [IsFiniteMeasure νm]
    (hsp : ∀ᵐ E' ∂νp, |E' / B - 1| ≤ 1) (hsm : ∀ᵐ E' ∂νm, |E' / B - 1| ≤ 1) (s : ℝ) :
    |bufferDensitySigned B m νp νm s| ≤
      (m : ℝ) / B * Real.exp (4 * (m : ℝ)) * (νp.real Set.univ + νm.real Set.univ) := by
  unfold bufferDensitySigned
  calc |bufferDensity B m νp s - bufferDensity B m νm s|
      ≤ |bufferDensity B m νp s| + |bufferDensity B m νm s| := abs_sub _ _
    _ ≤ (m : ℝ) / B * Real.exp (4 * (m : ℝ)) * νp.real Set.univ +
          (m : ℝ) / B * Real.exp (4 * (m : ℝ)) * νm.real Set.univ :=
        add_le_add (bufferDensity_abs_le hB hm hsp s) (bufferDensity_abs_le hB hm hsm s)
    _ = (m : ℝ) / B * Real.exp (4 * (m : ℝ)) * (νp.real Set.univ + νm.real Set.univ) := by ring

/-- **Total-variation (`L¹`) bound for `H_B(νp - νm)`** (Lemma INT-5C, `int:lat-repair`). -/
theorem bufferDensitySigned_integral_abs_le {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {νp νm : Measure ℝ} [IsFiniteMeasure νp] [IsFiniteMeasure νm]
    (hsp : ∀ᵐ E' ∂νp, |E' / B - 1| ≤ 1) (hsm : ∀ᵐ E' ∂νm, |E' / B - 1| ≤ 1) :
    ∫ s in Ico B (2 * B), |bufferDensitySigned B m νp νm s| ≤
      Real.exp (4 * (m : ℝ)) * (νp.real Set.univ + νm.real Set.univ) := by
  let νs : Measure ℝ := volume.restrict (Ico B (2 * B))
  have : IsFiniteMeasure νs := ⟨by
    simp only [νs, Measure.restrict_apply_univ, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top⟩
  have hint : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], (∀ᵐ E' ∂ν, |E' / B - 1| ≤ 1) →
      Integrable (fun s => |bufferDensity B m ν s|) νs := fun ν _ hsupp =>
    (integrable_const ((m : ℝ) / B * Real.exp (4 * (m : ℝ)) * ν.real Set.univ)).mono'
      (continuous_abs.measurable.comp (bufferDensity_measurable B hm ν)).aestronglyMeasurable
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_abs]
        exact bufferDensity_abs_le hB hm hsupp s)
  have hint_s : Integrable (fun s => |bufferDensitySigned B m νp νm s|) νs :=
    (integrable_const ((m : ℝ) / B * Real.exp (4 * (m : ℝ)) *
      (νp.real Set.univ + νm.real Set.univ))).mono'
      (continuous_abs.measurable.comp
        ((bufferDensity_measurable B hm νp).sub (bufferDensity_measurable B hm νm))).aestronglyMeasurable
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_abs]
        exact bufferDensitySigned_abs_le hB hm hsp hsm s)
  calc ∫ s in Ico B (2 * B), |bufferDensitySigned B m νp νm s|
      ≤ ∫ s in Ico B (2 * B), (|bufferDensity B m νp s| + |bufferDensity B m νm s|) :=
        integral_mono hint_s ((hint νp hsp).add (hint νm hsm)) (fun s => abs_sub _ _)
    _ = (∫ s in Ico B (2 * B), |bufferDensity B m νp s|) +
          (∫ s in Ico B (2 * B), |bufferDensity B m νm s|) :=
        integral_add (hint νp hsp) (hint νm hsm)
    _ ≤ Real.exp (4 * (m : ℝ)) * νp.real Set.univ + Real.exp (4 * (m : ℝ)) * νm.real Set.univ :=
        add_le_add (bufferDensity_integral_abs_le hB hm hsp)
          (bufferDensity_integral_abs_le hB hm hsm)
    _ = Real.exp (4 * (m : ℝ)) * (νp.real Set.univ + νm.real Set.univ) := by ring

/-- **Moment cancellation for `H_B(νp - νm)`** (Lemma INT-5C, `int:lat-repair`). -/
theorem bufferDensitySigned_moment {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 1 ≤ m)
    {νp νm : Measure ℝ} [IsFiniteMeasure νp] [IsFiniteMeasure νm]
    (hsp : ∀ᵐ E' ∂νp, |E' / B - 1| ≤ 1) (hsm : ∀ᵐ E' ∂νm, |E' / B - 1| ≤ 1)
    (p : ℝ[X]) (hp : p.degree < m) :
    (∫ E', p.eval E' ∂νp - ∫ E', p.eval E' ∂νm) +
      ∫ s in Ico B (2 * B), p.eval s * bufferDensitySigned B m νp νm s = 0 := by
  let νs : Measure ℝ := volume.restrict (Ico B (2 * B))
  have : IsFiniteMeasure νs := ⟨by
    simp only [νs, Measure.restrict_apply_univ, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top⟩
  obtain ⟨P, hP⟩ := (isCompact_Icc (a := B) (b := 2 * B)).exists_bound_of_continuousOn
    (f := fun s => p.eval s) p.continuous.continuousOn
  set P₀ : ℝ := max P 0
  have hint : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], (∀ᵐ E' ∂ν, |E' / B - 1| ≤ 1) →
      Integrable (fun s => p.eval s * bufferDensity B m ν s) νs := fun ν _ hsupp => by
    refine (integrable_const
      (P₀ * ((m : ℝ) / B * Real.exp (4 * (m : ℝ)) * ν.real Set.univ))).mono'
      (p.continuous.measurable.mul (bufferDensity_measurable B hm ν)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    have hPs : |p.eval s| ≤ P₀ := by
      have := hP s (Ico_subset_Icc_self hs)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    exact mul_le_mul hPs (bufferDensity_abs_le hB hm hsupp s) (abs_nonneg _) (le_max_right _ _)
  have hsub : (fun s => p.eval s * bufferDensitySigned B m νp νm s) =
      fun s => p.eval s * bufferDensity B m νp s - p.eval s * bufferDensity B m νm s := by
    ext s; simp [bufferDensitySigned, mul_sub]
  rw [hsub, integral_sub (hint νp hsp) (hint νm hsm)]
  have h1 := bufferDensity_moment hB hm hsp p hp
  have h2 := bufferDensity_moment hB hm hsm p hp
  linarith

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferKernel_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferKernel_moment

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferKernel_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferKernel_abs_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferKernel_integral_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferKernel_integral_abs_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensityOfFunc_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensityOfFunc_moment

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensityOfFunc_moment_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensityOfFunc_moment_univ

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensityOfFunc_total_tv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensityOfFunc_total_tv_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensityOfFunc_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensityOfFunc_abs_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensityOfFunc_omega_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensityOfFunc_omega_abs_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensityOfFunc_integral_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensityOfFunc_integral_abs_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensityOfFunc_integral_abs_univ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensityOfFunc_integral_abs_univ_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensity_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensity_moment

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensity_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensity_abs_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensity_integral_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensity_integral_abs_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensitySigned_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensitySigned_moment

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensitySigned_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensitySigned_abs_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensitySigned_integral_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.bufferDensitySigned_integral_abs_le

end FormalResearch.ModularBootstrap.Integrality.BandRepair
