module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Bounded Neumann series for contractions and bounded-kernel integral operators

Abstract bounded-density Neumann inversion for Lemma INT-5C (`int:lat-repair`) in
`CFT/modular_bootstrap/paper/integrality_lattice.tex`, following the bounded-density design of
`CFT/modular_bootstrap/notes/INT6_LEAN_PATH.md` ("Smaller Lean target: bounded densities on a
finite band measure").

We provide two layers:
1. `BoundedContraction`: an abstract linear operator `T` on bounded measurable real-valued
   functions on a measurable space `X` with sup-norm contraction factor `0 ≤ q < 1`. For any
   bounded measurable `f` with `|f x| ≤ M`, the Neumann series `g = ∑' n, (-T)^n f` converges
   uniformly, is bounded measurable with `|g x| ≤ M / (1 - q)`, solves `g + T g = f` pointwise,
   and is the unique bounded measurable solution. Under an additional `L¹` (or `L¹ → L∞`)
   contraction bound against a finite measure `μ`, the `L¹(μ)` total-variation bound
   `∫ |g| ∂μ ≤ (∫ |f| ∂μ) / (1 - q)` also holds.
2. `kernelOp` / `kernelContraction` / `kernelOp_neumann`: specialization to an integral operator
   `T h x = ∫ y, k x y * h y ∂μ` on a finite measure space `(X, μ)` with jointly measurable kernel
   `|k x y| ≤ κ` and `κ * μ.real univ ≤ q < 1`. This directly matches
   `T h = (B / E) * K(R_B(h λ_B))` on the weighted band measure `λ_B` in INT-5C.
-/

@[expose] public section

open MeasureTheory Filter Finset Topology
open scoped ENNReal

namespace FormalResearch.ModularBootstrap.Integrality.BandRepair

variable {X : Type*} [MeasurableSpace X]

/-- A real-valued function on `X` that is measurable and globally bounded in absolute value. -/
def IsBoundedMeasurable (h : X → ℝ) : Prop :=
  Measurable h ∧ ∃ M : ℝ, ∀ x, |h x| ≤ M

namespace IsBoundedMeasurable

lemma of_bound {h : X → ℝ} {M : ℝ} (hm : Measurable h) (hb : ∀ x, |h x| ≤ M) :
    IsBoundedMeasurable h :=
  ⟨hm, M, hb⟩

lemma exists_nonneg_bound {h : X → ℝ} (hh : IsBoundedMeasurable h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |h x| ≤ M := by
  obtain ⟨_, M, hM⟩ := hh
  exact ⟨max M 0, le_max_right _ _, fun x => (hM x).trans (le_max_left _ _)⟩

lemma zero : IsBoundedMeasurable (0 : X → ℝ) :=
  ⟨measurable_const, 0, fun _ => by simp⟩

lemma add {h₁ h₂ : X → ℝ} (hh₁ : IsBoundedMeasurable h₁) (hh₂ : IsBoundedMeasurable h₂) :
    IsBoundedMeasurable (h₁ + h₂) := by
  obtain ⟨hm₁, M₁, hM₁⟩ := hh₁
  obtain ⟨hm₂, M₂, hM₂⟩ := hh₂
  refine ⟨hm₁.add hm₂, M₁ + M₂, fun x => ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (hM₁ x) (hM₂ x))

lemma neg {h : X → ℝ} (hh : IsBoundedMeasurable h) : IsBoundedMeasurable (-h) := by
  obtain ⟨hm, M, hM⟩ := hh
  exact ⟨hm.neg, M, fun x => by simpa using hM x⟩

lemma sub {h₁ h₂ : X → ℝ} (hh₁ : IsBoundedMeasurable h₁) (hh₂ : IsBoundedMeasurable h₂) :
    IsBoundedMeasurable (h₁ - h₂) := by
  rw [sub_eq_add_neg]
  exact hh₁.add hh₂.neg

lemma finset_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, IsBoundedMeasurable (f i)) :
    IsBoundedMeasurable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨measurable_const, 0, fun _ => by simp⟩
  | insert a s ha ih =>
    have hfa := hf a (mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = f a + (fun x => ∑ i ∈ s, f i x) := by
      ext x
      simp [sum_insert ha]
    rw [hsum]
    exact hfa.add hfs

lemma integrable {μ : Measure X} [IsFiniteMeasure μ] {h : X → ℝ} (hh : IsBoundedMeasurable h) :
    Integrable h μ := by
  obtain ⟨hm, M, hM⟩ := hh
  exact (integrable_const M).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hM x)

end IsBoundedMeasurable

/-! ## Layer 1: Abstract bounded linear contraction -/

/-- A linear contraction `T` on bounded measurable functions `X → ℝ` with sup-norm contraction
factor `0 ≤ q < 1`. -/
structure BoundedContraction (X : Type*) [MeasurableSpace X] where
  /-- The underlying linear operator. -/
  T : (X → ℝ) → (X → ℝ)
  /-- Contraction factor in `[0, 1)`. -/
  q : ℝ
  q_nonneg : 0 ≤ q
  q_lt_one : q < 1
  measurable_apply : ∀ {h}, IsBoundedMeasurable h → Measurable (T h)
  map_add : ∀ {h₁ h₂}, IsBoundedMeasurable h₁ → IsBoundedMeasurable h₂ →
    ∀ x, T (h₁ + h₂) x = T h₁ x + T h₂ x
  map_neg : ∀ {h}, IsBoundedMeasurable h → ∀ x, T (-h) x = -T h x
  abs_apply_le : ∀ {h M}, Measurable h → 0 ≤ M → (∀ x, |h x| ≤ M) → ∀ x, |T h x| ≤ q * M

/-- The `n`-th Neumann iterate `(-T)^n f`, defined recursively by `h_0 = f` and `h_{n+1} = -T h_n`. -/
noncomputable def neumannTerm (T : (X → ℝ) → (X → ℝ)) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => f
  | n + 1 => fun x => -(T (neumannTerm T f n) x)

/-- The `N`-th partial sum `∑_{n < N} (-T)^n f`. -/
noncomputable def neumannPartialSum (T : (X → ℝ) → (X → ℝ)) (f : X → ℝ) (N : ℕ) (x : X) : ℝ :=
  ∑ n ∈ range N, neumannTerm T f n x

/-- The pointwise Neumann series `g(x) = ∑' n, (-T)^n f(x)`. -/
noncomputable def neumannSum (T : (X → ℝ) → (X → ℝ)) (f : X → ℝ) (x : X) : ℝ :=
  ∑' n : ℕ, neumannTerm T f n x

namespace BoundedContraction

variable (C : BoundedContraction X)

lemma isBoundedMeasurable_apply {h : X → ℝ} (hh : IsBoundedMeasurable h) :
    IsBoundedMeasurable (C.T h) := by
  obtain ⟨M, hM0, hM⟩ := hh.exists_nonneg_bound
  exact ⟨C.measurable_apply hh, C.q * M, C.abs_apply_le hh.1 hM0 hM⟩

lemma map_zero (x : X) : C.T 0 x = 0 := by
  have h0 := C.abs_apply_le (h := 0) measurable_const le_rfl (fun _ => by simp) x
  simpa using h0

lemma map_sub {h₁ h₂ : X → ℝ} (hh₁ : IsBoundedMeasurable h₁) (hh₂ : IsBoundedMeasurable h₂)
    (x : X) : C.T (h₁ - h₂) x = C.T h₁ x - C.T h₂ x := by
  rw [sub_eq_add_neg, C.map_add hh₁ hh₂.neg x, C.map_neg hh₂ x, sub_eq_add_neg]

lemma map_finset_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, IsBoundedMeasurable (f i)) (x : X) :
    C.T (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, C.T (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [Pi.zero_def] using C.map_zero x
  | insert a s ha ih =>
    have hfa := hf a (mem_insert_self a s)
    have hfs := IsBoundedMeasurable.finset_sum s (fun i hi => hf i (mem_insert_of_mem hi))
    have hsum : (fun y => ∑ i ∈ insert a s, f i y) = f a + (fun y => ∑ i ∈ s, f i y) := by
      ext y
      simp [sum_insert ha]
    rw [hsum, C.map_add hfa hfs x, ih (fun i hi => hf i (mem_insert_of_mem hi)), sum_insert ha]

lemma neumannTerm_isBoundedMeasurable {f : X → ℝ} (hf : IsBoundedMeasurable f) :
    ∀ n, IsBoundedMeasurable (neumannTerm C.T f n)
  | 0 => hf
  | n + 1 => (C.isBoundedMeasurable_apply (neumannTerm_isBoundedMeasurable hf n)).neg

lemma neumannTerm_measurable {f : X → ℝ} (hf : IsBoundedMeasurable f) (n : ℕ) :
    Measurable (neumannTerm C.T f n) :=
  (C.neumannTerm_isBoundedMeasurable hf n).1

lemma neumannTerm_abs_le {f : X → ℝ} {M : ℝ} (hf_meas : Measurable f) (hM : 0 ≤ M)
    (hf_bound : ∀ x, |f x| ≤ M) :
    ∀ n x, |neumannTerm C.T f n x| ≤ M * C.q ^ n
  | 0, x => by simpa [neumannTerm] using hf_bound x
  | n + 1, x => by
    have ih := neumannTerm_abs_le hf_meas hM hf_bound n
    have hm := C.neumannTerm_measurable (IsBoundedMeasurable.of_bound hf_meas hf_bound) n
    have hMq : 0 ≤ M * C.q ^ n := mul_nonneg hM (pow_nonneg C.q_nonneg n)
    have hstep := C.abs_apply_le hm hMq ih x
    simpa [neumannTerm, abs_neg, pow_succ, mul_comm, mul_left_comm, mul_assoc] using hstep

lemma neumannSum_summable {f : X → ℝ} (hf : IsBoundedMeasurable f) (x : X) :
    Summable (fun n => neumannTerm C.T f n x) := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_nonneg_bound
  refine Summable.of_norm_bounded (g := fun n => M * C.q ^ n)
    ((summable_geometric_of_lt_one C.q_nonneg C.q_lt_one).mul_left M) fun n => ?_
  simpa [Real.norm_eq_abs] using C.neumannTerm_abs_le hf.1 hM0 hM n x

lemma neumannPartialSum_isBoundedMeasurable {f : X → ℝ} (hf : IsBoundedMeasurable f) (N : ℕ) :
    IsBoundedMeasurable (neumannPartialSum C.T f N) :=
  IsBoundedMeasurable.finset_sum (range N) (fun n _ => C.neumannTerm_isBoundedMeasurable hf n)

/-- Quantitative uniform tail bound for the Neumann partial sums:
`|g x - ∑_{n < N} (-T)^n f x| ≤ M * q^N / (1 - q)`. -/
theorem neumannSum_sub_partialSum_abs_le {f : X → ℝ} {M : ℝ} (hf_meas : Measurable f)
    (hM : 0 ≤ M) (hf_bound : ∀ x, |f x| ≤ M) (N : ℕ) (x : X) :
    |neumannSum C.T f x - neumannPartialSum C.T f N x| ≤ M * C.q ^ N / (1 - C.q) := by
  have hf : IsBoundedMeasurable f := IsBoundedMeasurable.of_bound hf_meas hf_bound
  have hs : Summable (fun n => neumannTerm C.T f n x) := C.neumannSum_summable hf x
  have hsplit : neumannSum C.T f x - neumannPartialSum C.T f N x =
      ∑' k : ℕ, neumannTerm C.T f (k + N) x := by
    unfold neumannSum neumannPartialSum
    rw [← hs.sum_add_tsum_nat_add N]
    ring
  rw [hsplit]
  have hgeom : HasSum (fun k : ℕ => M * C.q ^ N * C.q ^ k) (M * C.q ^ N * (1 - C.q)⁻¹) :=
    (hasSum_geometric_of_lt_one C.q_nonneg C.q_lt_one).mul_left (M * C.q ^ N)
  have hbound : ∀ k : ℕ, ‖neumannTerm C.T f (k + N) x‖ ≤ M * C.q ^ N * C.q ^ k := by
    intro k
    rw [Real.norm_eq_abs]
    calc |neumannTerm C.T f (k + N) x|
        ≤ M * C.q ^ (k + N) := C.neumannTerm_abs_le hf_meas hM hf_bound (k + N) x
      _ = M * C.q ^ N * C.q ^ k := by rw [pow_add]; ring
  have hnorm := norm_tsum_le_tsum_norm (hs.comp_injective (add_left_injective N)).norm
  have htsum_le := (hs.comp_injective (add_left_injective N)).norm.tsum_le_tsum hbound hgeom.summable
  rw [hgeom.tsum_eq, ← div_eq_mul_inv] at htsum_le
  simpa [Real.norm_eq_abs] using hnorm.trans htsum_le

/-- **Uniform convergence** of the Neumann partial sums `∑_{n < N} (-T)^n f → g`
(Lemma INT-5C, `int:lat-repair`). -/
theorem neumannSum_tendstoUniformly {f : X → ℝ} (hf : IsBoundedMeasurable f) :
    TendstoUniformly (neumannPartialSum C.T f) (neumannSum C.T f) atTop := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_nonneg_bound
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim : Tendsto (fun N : ℕ => M * C.q ^ N / (1 - C.q)) atTop (𝓝 0) := by
    have hq : Tendsto (fun N : ℕ => C.q ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one C.q_nonneg C.q_lt_one
    simpa using (hq.const_mul M).div_const (1 - C.q)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN x
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (C.neumannSum_sub_partialSum_abs_le hf.1 hM0 hM N x) hN

/-- **Measurability** of the Neumann sum `g = ∑' n, (-T)^n f`. -/
theorem neumannSum_measurable {f : X → ℝ} (hf : IsBoundedMeasurable f) :
    Measurable (neumannSum C.T f) :=
  measurable_of_tendsto_metrizable
    (fun N => (C.neumannPartialSum_isBoundedMeasurable hf N).1)
    (tendsto_pi_nhds.mpr fun x => (C.neumannSum_tendstoUniformly hf).tendsto_at x)

/-- **Sup-norm bound** `|g x| ≤ M / (1 - q)` for the Neumann sum (Lemma INT-5C, `int:lat-repair`). -/
theorem neumannSum_abs_le {f : X → ℝ} {M : ℝ} (hf_meas : Measurable f) (hM : 0 ≤ M)
    (hf_bound : ∀ x, |f x| ≤ M) (x : X) :
    |neumannSum C.T f x| ≤ M / (1 - C.q) := by
  have h0 := C.neumannSum_sub_partialSum_abs_le hf_meas hM hf_bound 0 x
  simpa [neumannPartialSum] using h0

lemma neumannSum_isBoundedMeasurable {f : X → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (neumannSum C.T f) := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_nonneg_bound
  exact ⟨C.neumannSum_measurable hf, M / (1 - C.q), C.neumannSum_abs_le hf.1 hM0 hM⟩

/-- Telescoping identity for finite Neumann partial sums:
`S_N x + T (S_N) x = f x - (-T)^N f x`. -/
lemma neumannPartialSum_add_apply {f : X → ℝ} (hf : IsBoundedMeasurable f) (N : ℕ) (x : X) :
    neumannPartialSum C.T f N x + C.T (neumannPartialSum C.T f N) x =
      f x - neumannTerm C.T f N x := by
  have hT : C.T (neumannPartialSum C.T f N) x =
      ∑ n ∈ range N, C.T (neumannTerm C.T f n) x :=
    C.map_finset_sum (range N) (fun n _ => C.neumannTerm_isBoundedMeasurable hf n) x
  rw [hT]
  clear hT
  unfold neumannPartialSum
  induction N with
  | zero =>
    simp [neumannTerm]
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ]
    have hstep : neumannTerm C.T f (N + 1) x = -C.T (neumannTerm C.T f N) x := rfl
    linarith

/-- **Neumann fixed-point equation** `g + T g = f` pointwise (Lemma INT-5C, `int:lat-repair`). -/
theorem neumannSum_solve {f : X → ℝ} (hf : IsBoundedMeasurable f) (x : X) :
    neumannSum C.T f x + C.T (neumannSum C.T f) x = f x := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_nonneg_bound
  have hg : IsBoundedMeasurable (neumannSum C.T f) := C.neumannSum_isBoundedMeasurable hf
  have hSN : Tendsto (fun N => neumannPartialSum C.T f N x) atTop (𝓝 (neumannSum C.T f x)) :=
    (C.neumannSum_tendstoUniformly hf).tendsto_at x
  have hTSN : Tendsto (fun N => C.T (neumannPartialSum C.T f N) x) atTop
      (𝓝 (C.T (neumannSum C.T f) x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim : Tendsto (fun N : ℕ => C.q * (M * C.q ^ N / (1 - C.q))) atTop (𝓝 0) := by
      have hq : Tendsto (fun N : ℕ => C.q ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one C.q_nonneg C.q_lt_one
      simpa using ((hq.const_mul M).div_const (1 - C.q)).const_mul C.q
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    have hS : IsBoundedMeasurable (neumannPartialSum C.T f N) :=
      C.neumannPartialSum_isBoundedMeasurable hf N
    have hdiff_meas : Measurable (neumannSum C.T f - neumannPartialSum C.T f N) :=
      hg.1.sub hS.1
    have htail_nn : 0 ≤ M * C.q ^ N / (1 - C.q) :=
      div_nonneg (mul_nonneg hM0 (pow_nonneg C.q_nonneg N)) (sub_pos.mpr C.q_lt_one).le
    have hdiff_bound : ∀ y, |(neumannSum C.T f - neumannPartialSum C.T f N) y| ≤
        M * C.q ^ N / (1 - C.q) :=
      fun y => C.neumannSum_sub_partialSum_abs_le hf.1 hM0 hM N y
    have hTdiff := C.abs_apply_le hdiff_meas htail_nn hdiff_bound x
    rw [C.map_sub hg hS x] at hTdiff
    rw [Real.dist_eq, abs_sub_comm]
    have hεN := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg C.q_nonneg htail_nn)] at hεN
    exact lt_of_le_of_lt hTdiff hεN
  have hlhs : Tendsto (fun N => neumannPartialSum C.T f N x + C.T (neumannPartialSum C.T f N) x)
      atTop (𝓝 (neumannSum C.T f x + C.T (neumannSum C.T f) x)) :=
    hSN.add hTSN
  have hterm : Tendsto (fun N => neumannTerm C.T f N x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N => M * C.q ^ N) (fun N => ?_) ?_
    · simpa [Real.norm_eq_abs] using C.neumannTerm_abs_le hf.1 hM0 hM N x
    · have hq : Tendsto (fun N : ℕ => C.q ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one C.q_nonneg C.q_lt_one
      simpa using hq.const_mul M
  have hrhs : Tendsto (fun N => f x - neumannTerm C.T f N x) atTop (𝓝 (f x)) := by
    simpa using tendsto_const_nhds.sub hterm
  have heq : (fun N => neumannPartialSum C.T f N x + C.T (neumannPartialSum C.T f N) x) =
      (fun N => f x - neumannTerm C.T f N x) :=
    funext fun N => C.neumannPartialSum_add_apply hf N x
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- **Uniqueness** of bounded measurable solutions to `g + T g = f`. -/
theorem neumannSum_unique {f g : X → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g)
    (hsol : ∀ x, g x + C.T g x = f x) : g = neumannSum C.T f := by
  have hg₀ : IsBoundedMeasurable (neumannSum C.T f) := C.neumannSum_isBoundedMeasurable hf
  set d : X → ℝ := g - neumannSum C.T f with hd_def
  have hd : IsBoundedMeasurable d := hg.sub hg₀
  obtain ⟨D, hD0, hD⟩ := hd.exists_nonneg_bound
  have hfix : ∀ x, d x = -C.T d x := by
    intro x
    have h1 := hsol x
    have h2 := C.neumannSum_solve hf x
    have h3 := C.map_sub hg hg₀ x
    change g x - neumannSum C.T f x = -C.T (g - neumannSum C.T f) x
    linarith
  have hiter : ∀ n x, |d x| ≤ D * C.q ^ n := by
    intro n
    induction n with
    | zero => simpa using hD
    | succ n ih =>
      intro x
      have hDq : 0 ≤ D * C.q ^ n := mul_nonneg hD0 (pow_nonneg C.q_nonneg n)
      have hstep := C.abs_apply_le hd.1 hDq ih x
      rw [hfix x, abs_neg]
      simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hstep
  ext x
  have h0 : |d x| ≤ 0 := by
    have hlim : Tendsto (fun n : ℕ => D * C.q ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one C.q_nonneg C.q_lt_one).const_mul D
    exact ge_of_tendsto' hlim (fun n => hiter n x)
  have hdx : d x = 0 := abs_nonpos_iff.mp h0
  exact sub_eq_zero.mp hdx

private lemma integrable_finset_sum_aux {ι : Type*} {μ : Measure X}
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {ι : Type*} {μ : Measure X}
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum := integrable_finset_sum_aux s f fun i hi => hf i (mem_insert_of_mem hi)
    rw [integral_add (hf a (mem_insert_self a s)) hsum,
      ih fun i hi => hf i (mem_insert_of_mem hi)]

/-- **L¹ (total-variation) bound** for the Neumann sum when `T` also contracts `L¹(μ)`:
`∫ |g| ∂μ ≤ (∫ |f| ∂μ) / (1 - q)` (Lemma INT-5C, `int:lat-repair`, `‖w‖_TV ≤ 2 ‖ν‖_TV`). -/
theorem neumannSum_integral_abs_le {μ : Measure X} [IsFiniteMeasure μ]
    (hL1 : ∀ {h}, IsBoundedMeasurable h → ∫ x, |C.T h x| ∂μ ≤ C.q * ∫ x, |h x| ∂μ)
    {f : X → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ x, |neumannSum C.T f x| ∂μ ≤ (∫ x, |f x| ∂μ) / (1 - C.q) := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_nonneg_bound
  have hterm_L1 : ∀ n, ∫ x, |neumannTerm C.T f n x| ∂μ ≤ C.q ^ n * ∫ x, |f x| ∂μ := by
    intro n
    induction n with
    | zero => simp [neumannTerm]
    | succ n ih =>
      have hbm := C.neumannTerm_isBoundedMeasurable hf n
      have hstep := hL1 hbm
      have hrew : (fun x => |neumannTerm C.T f (n + 1) x|) = (fun x => |C.T (neumannTerm C.T f n) x|) := by
        ext x; simp [neumannTerm, abs_neg]
      rw [hrew]
      calc ∫ x, |C.T (neumannTerm C.T f n) x| ∂μ
          ≤ C.q * ∫ x, |neumannTerm C.T f n x| ∂μ := hstep
        _ ≤ C.q * (C.q ^ n * ∫ x, |f x| ∂μ) := mul_le_mul_of_nonneg_left ih C.q_nonneg
        _ = C.q ^ (n + 1) * ∫ x, |f x| ∂μ := by rw [pow_succ]; ring
  have hpart_le : ∀ N, ∫ x, |neumannPartialSum C.T f N x| ∂μ ≤
      (∑ n ∈ range N, C.q ^ n) * ∫ x, |f x| ∂μ := by
    intro N
    have htri : ∀ x, |neumannPartialSum C.T f N x| ≤ ∑ n ∈ range N, |neumannTerm C.T f n x| :=
      fun x => abs_sum_le_sum_abs _ _
    have hint_part : Integrable (fun x => |neumannPartialSum C.T f N x|) μ :=
      (C.neumannPartialSum_isBoundedMeasurable hf N).integrable.abs
    have hint_term : ∀ n ∈ range N, Integrable (fun x => |neumannTerm C.T f n x|) μ :=
      fun n _ => (C.neumannTerm_isBoundedMeasurable hf n).integrable.abs
    calc ∫ x, |neumannPartialSum C.T f N x| ∂μ
        ≤ ∫ x, (∑ n ∈ range N, |neumannTerm C.T f n x|) ∂μ :=
          integral_mono hint_part (integrable_finset_sum_aux _ _ hint_term) htri
      _ = ∑ n ∈ range N, ∫ x, |neumannTerm C.T f n x| ∂μ :=
          integral_finset_sum_aux _ _ hint_term
      _ ≤ ∑ n ∈ range N, C.q ^ n * ∫ x, |f x| ∂μ :=
          sum_le_sum fun n _ => hterm_L1 n
      _ = (∑ n ∈ range N, C.q ^ n) * ∫ x, |f x| ∂μ := (sum_mul _ _ _).symm
  have hpart_abs_bound : ∀ N x, |neumannPartialSum C.T f N x| ≤ M / (1 - C.q) := by
    intro N x
    have h1 : |neumannPartialSum C.T f N x| ≤ ∑ n ∈ range N, M * C.q ^ n :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => C.neumannTerm_abs_le hf.1 hM0 hM n x)
    have hgeom := (hasSum_geometric_of_lt_one C.q_nonneg C.q_lt_one).mul_left M
    have h2 : ∑ n ∈ range N, M * C.q ^ n ≤ M * (1 - C.q)⁻¹ :=
      hgeom.summable.sum_le_tsum (range N)
        (fun n _ => mul_nonneg hM0 (pow_nonneg C.q_nonneg n)) |>.trans_eq hgeom.tsum_eq
    simpa [div_eq_mul_inv] using h1.trans h2
  have hdom : Tendsto (fun N => ∫ x, |neumannPartialSum C.T f N x| ∂μ) atTop
      (𝓝 (∫ x, |neumannSum C.T f x| ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M / (1 - C.q)) ?_
      (integrable_const _) ?_ ?_
    · intro N
      exact (continuous_abs.measurable.comp
        (C.neumannPartialSum_isBoundedMeasurable hf N).1).aestronglyMeasurable
    · intro N
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_abs]
        exact hpart_abs_bound N x
    · exact Eventually.of_forall fun x =>
        ((C.neumannSum_tendstoUniformly hf).tendsto_at x).abs
  have hrhs : Tendsto (fun N => (∑ n ∈ range N, C.q ^ n) * ∫ x, |f x| ∂μ) atTop
      (𝓝 ((∫ x, |f x| ∂μ) / (1 - C.q))) := by
    have hgeom := (hasSum_geometric_of_lt_one C.q_nonneg C.q_lt_one).tendsto_sum_nat
    simpa [div_eq_mul_inv, mul_comm] using hgeom.mul_const (∫ x, |f x| ∂μ)
  exact le_of_tendsto_of_tendsto hdom hrhs (Eventually.of_forall hpart_le)

/-- Sharper pointwise bound on the higher Neumann iterates `n ≥ 1` under an `L¹ → L∞` bound
`|T h x| ≤ κ ∫ |h| ∂μ`: `|(-T)^{n+1} f x| ≤ κ q^n ∫ |f| ∂μ`
(Lemma INT-5C, `int:lat-repair`, density bound `q_B 2^{1-n} ‖ν‖_TV`). -/
theorem neumannTerm_succ_abs_le_of_L1ToLinf {μ : Measure X} [IsFiniteMeasure μ] {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hT_L1 : ∀ {h}, IsBoundedMeasurable h → ∀ x, |C.T h x| ≤ κ * ∫ y, |h y| ∂μ)
    (hκq : κ * μ.real Set.univ ≤ C.q)
    {f : X → ℝ} (hf : IsBoundedMeasurable f) (n : ℕ) (x : X) :
    |neumannTerm C.T f (n + 1) x| ≤ κ * C.q ^ n * ∫ y, |f y| ∂μ := by
  have hL1 : ∀ {h}, IsBoundedMeasurable h → ∫ z, |C.T h z| ∂μ ≤ C.q * ∫ y, |h y| ∂μ := by
    intro h hh
    have hbm := C.isBoundedMeasurable_apply hh
    have hle : ∫ z, |C.T h z| ∂μ ≤ ∫ _z, (κ * ∫ y, |h y| ∂μ) ∂μ :=
      integral_mono hbm.integrable.abs (integrable_const _) (hT_L1 hh)
    rw [integral_const, smul_eq_mul] at hle
    have hint_nn : 0 ≤ ∫ y, |h y| ∂μ := integral_nonneg fun y => abs_nonneg _
    calc ∫ z, |C.T h z| ∂μ
        ≤ μ.real Set.univ * (κ * ∫ y, |h y| ∂μ) := hle
      _ = (κ * μ.real Set.univ) * ∫ y, |h y| ∂μ := by ring
      _ ≤ C.q * ∫ y, |h y| ∂μ := mul_le_mul_of_nonneg_right hκq hint_nn
  have hterm_L1 : ∀ k, ∫ y, |neumannTerm C.T f k y| ∂μ ≤ C.q ^ k * ∫ y, |f y| ∂μ := by
    intro k
    induction k with
    | zero => simp [neumannTerm]
    | succ k ih =>
      have hrew : (fun y => |neumannTerm C.T f (k + 1) y|) =
          (fun y => |C.T (neumannTerm C.T f k) y|) := by
        ext y; simp [neumannTerm, abs_neg]
      rw [hrew]
      calc ∫ y, |C.T (neumannTerm C.T f k) y| ∂μ
          ≤ C.q * ∫ y, |neumannTerm C.T f k y| ∂μ :=
            hL1 (C.neumannTerm_isBoundedMeasurable hf k)
        _ ≤ C.q * (C.q ^ k * ∫ y, |f y| ∂μ) := mul_le_mul_of_nonneg_left ih C.q_nonneg
        _ = C.q ^ (k + 1) * ∫ y, |f y| ∂μ := by rw [pow_succ]; ring
  have hbm := C.neumannTerm_isBoundedMeasurable hf n
  calc |neumannTerm C.T f (n + 1) x|
      = |C.T (neumannTerm C.T f n) x| := by simp [neumannTerm, abs_neg]
    _ ≤ κ * ∫ y, |neumannTerm C.T f n y| ∂μ := hT_L1 hbm x
    _ ≤ κ * (C.q ^ n * ∫ y, |f y| ∂μ) := mul_le_mul_of_nonneg_left (hterm_L1 n) hκ
    _ = κ * C.q ^ n * ∫ y, |f y| ∂μ := by ring

/-- Construct a `BoundedContraction` from a linear measurable operator satisfying an `L¹ → L∞`
bound `|T h x| ≤ κ ∫ |h| ∂μ` against a finite measure `μ` with `κ * μ.real univ ≤ q < 1`.
This directly matches `T h = (B / E) * K(R_B(h λ_B))` in `INT6_LEAN_PATH.md` even when `K` is
supplied abstractly without unpacking an explicit kernel `k(x, y)`. -/
noncomputable def ofL1ToLinf (μ : Measure X) [IsFiniteMeasure μ]
    (T : (X → ℝ) → (X → ℝ)) (κ q : ℝ) (hκ : 0 ≤ κ)
    (hq : κ * μ.real Set.univ ≤ q) (hq1 : q < 1)
    (hmeas : ∀ {h}, IsBoundedMeasurable h → Measurable (T h))
    (hadd : ∀ {h₁ h₂}, IsBoundedMeasurable h₁ → IsBoundedMeasurable h₂ →
      ∀ x, T (h₁ + h₂) x = T h₁ x + T h₂ x)
    (hneg : ∀ {h}, IsBoundedMeasurable h → ∀ x, T (-h) x = -T h x)
    (hL1ToLinf : ∀ {h}, IsBoundedMeasurable h → ∀ x, |T h x| ≤ κ * ∫ y, |h y| ∂μ) :
    BoundedContraction X where
  T := T
  q := q
  q_nonneg := (mul_nonneg hκ measureReal_nonneg).trans hq
  q_lt_one := hq1
  measurable_apply := hmeas
  map_add := hadd
  map_neg := hneg
  abs_apply_le := fun {h M} hh_meas hM hh_bound x => by
    have hh : IsBoundedMeasurable h := IsBoundedMeasurable.of_bound hh_meas hh_bound
    have h2 : ∫ y, |h y| ∂μ ≤ M * μ.real Set.univ := by
      calc ∫ y, |h y| ∂μ
          ≤ ∫ _y, M ∂μ := integral_mono hh.integrable.abs (integrable_const M) hh_bound
        _ = μ.real Set.univ * M := by rw [integral_const, smul_eq_mul]
        _ = M * μ.real Set.univ := mul_comm _ _
    calc |T h x|
        ≤ κ * ∫ y, |h y| ∂μ := hL1ToLinf hh x
      _ ≤ κ * (M * μ.real Set.univ) := mul_le_mul_of_nonneg_left h2 hκ
      _ = (κ * μ.real Set.univ) * M := by ring
      _ ≤ q * M := mul_le_mul_of_nonneg_right hq hM

/-- **Abstract `L¹ → L∞` Neumann inversion** (Lemma INT-5C, `int:lat-repair`, and
`INT6_LEAN_PATH.md`). For a linear measurable operator `T` on bounded measurable functions on a
finite measure space `(X, μ)` satisfying `|T h x| ≤ κ ∫ |h| ∂μ` with `κ * μ.real univ ≤ q < 1`,
and any bounded measurable `f` with `|f x| ≤ M`, the Neumann series `g = neumannSum T f`:
1. is the uniform limit of its partial sums `∑_{n < N} (-T)^n f`,
2. is measurable,
3. satisfies the sup bound `|g x| ≤ M / (1 - q)`,
4. satisfies the `L¹(μ)` total-variation bound `∫ |g| ∂μ ≤ (∫ |f| ∂μ) / (1 - q)`,
5. solves `g x + T g x = f x` for every `x`, and
6. is the unique bounded measurable solution of that equation. -/
theorem neumann_ofL1ToLinf (μ : Measure X) [IsFiniteMeasure μ]
    (T : (X → ℝ) → (X → ℝ)) {κ q M : ℝ} (hκ : 0 ≤ κ)
    (hq : κ * μ.real Set.univ ≤ q) (hq1 : q < 1)
    (hmeas : ∀ {h}, IsBoundedMeasurable h → Measurable (T h))
    (hadd : ∀ {h₁ h₂}, IsBoundedMeasurable h₁ → IsBoundedMeasurable h₂ →
      ∀ x, T (h₁ + h₂) x = T h₁ x + T h₂ x)
    (hneg : ∀ {h}, IsBoundedMeasurable h → ∀ x, T (-h) x = -T h x)
    (hL1ToLinf : ∀ {h}, IsBoundedMeasurable h → ∀ x, |T h x| ≤ κ * ∫ y, |h y| ∂μ)
    {f : X → ℝ} (hf_meas : Measurable f) (hM : 0 ≤ M) (hf_bound : ∀ x, |f x| ≤ M) :
    let g := neumannSum T f
    TendstoUniformly (neumannPartialSum T f) g atTop ∧
    Measurable g ∧
    (∀ x, |g x| ≤ M / (1 - q)) ∧
    (∫ x, |g x| ∂μ ≤ (∫ x, |f x| ∂μ) / (1 - q)) ∧
    (∀ x, g x + T g x = f x) ∧
    (∀ g' : X → ℝ, IsBoundedMeasurable g' → (∀ x, g' x + T g' x = f x) → g' = g) := by
  let C := ofL1ToLinf μ T κ q hκ hq hq1 hmeas hadd hneg hL1ToLinf
  have hf : IsBoundedMeasurable f := IsBoundedMeasurable.of_bound hf_meas hf_bound
  have hL1 : ∀ {h}, IsBoundedMeasurable h → ∫ x, |C.T h x| ∂μ ≤ C.q * ∫ y, |h y| ∂μ := by
    intro h hh
    have hbm := C.isBoundedMeasurable_apply hh
    have hle : ∫ x, |T h x| ∂μ ≤ ∫ _x, (κ * ∫ y, |h y| ∂μ) ∂μ :=
      integral_mono hbm.integrable.abs (integrable_const _) (hL1ToLinf hh)
    rw [integral_const, smul_eq_mul] at hle
    have hint_nn : 0 ≤ ∫ y, |h y| ∂μ := integral_nonneg fun y => abs_nonneg _
    calc ∫ x, |T h x| ∂μ
        ≤ μ.real Set.univ * (κ * ∫ y, |h y| ∂μ) := hle
      _ = (κ * μ.real Set.univ) * ∫ y, |h y| ∂μ := by ring
      _ ≤ q * ∫ y, |h y| ∂μ := mul_le_mul_of_nonneg_right hq hint_nn
  exact ⟨C.neumannSum_tendstoUniformly hf,
    C.neumannSum_measurable hf,
    C.neumannSum_abs_le hf_meas hM hf_bound,
    C.neumannSum_integral_abs_le hL1 hf,
    C.neumannSum_solve hf,
    fun g' hg' hsol => C.neumannSum_unique hf hg' hsol⟩

end BoundedContraction

/-! ## Layer 2: Bounded-kernel integral operator -/

/-- Integral operator `T h x = ∫ y, k x y * h y ∂μ` with kernel `k` against a measure `μ`. -/
noncomputable def kernelOp (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ) (x : X) : ℝ :=
  ∫ y, k x y * h y ∂μ

lemma kernelOp_measurable (μ : Measure X) [SFinite μ] {k : X → X → ℝ}
    (hk_meas : Measurable (Function.uncurry k)) {h : X → ℝ} (hh_meas : Measurable h) :
    Measurable (kernelOp μ k h) := by
  have hprod : Measurable (fun p : X × X => k p.1 p.2 * h p.2) :=
    hk_meas.mul (hh_meas.comp measurable_snd)
  exact hprod.stronglyMeasurable.integral_prod_right.measurable

lemma kernelOp_integrable_slice (μ : Measure X) [IsFiniteMeasure μ] {k : X → X → ℝ} {κ : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hk_bound : ∀ x y, |k x y| ≤ κ)
    {h : X → ℝ} (hh : IsBoundedMeasurable h) (x : X) :
    Integrable (fun y => k x y * h y) μ := by
  obtain ⟨M, _, hM⟩ := hh.exists_nonneg_bound
  have hkx : Measurable (fun y => k x y) := hk_meas.comp (measurable_const.prodMk measurable_id)
  refine (integrable_const (κ * M)).mono' (hkx.mul hh.1).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hk_bound x y) (hM y) (abs_nonneg _)
    ((abs_nonneg (k x y)).trans (hk_bound x y))

lemma kernelOp_abs_le_integral_abs (μ : Measure X) [IsFiniteMeasure μ] {k : X → X → ℝ} {κ : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hk_bound : ∀ x y, |k x y| ≤ κ)
    {h : X → ℝ} (hh : IsBoundedMeasurable h) (x : X) :
    |kernelOp μ k h x| ≤ κ * ∫ y, |h y| ∂μ := by
  have hint := kernelOp_integrable_slice μ hk_meas hk_bound hh x
  calc |kernelOp μ k h x|
      ≤ ∫ y, |k x y * h y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, κ * |h y| ∂μ := by
        refine integral_mono hint.abs (hh.integrable.abs.const_mul κ) fun y => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hk_bound x y) (abs_nonneg _)
    _ = κ * ∫ y, |h y| ∂μ := integral_const_mul κ _

lemma kernelOp_abs_le (μ : Measure X) [IsFiniteMeasure μ] {k : X → X → ℝ} {κ q : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hκ : 0 ≤ κ) (hk_bound : ∀ x y, |k x y| ≤ κ)
    (hq : κ * μ.real Set.univ ≤ q)
    {h : X → ℝ} {M : ℝ} (hh_meas : Measurable h) (hM : 0 ≤ M) (hh_bound : ∀ y, |h y| ≤ M)
    (x : X) :
    |kernelOp μ k h x| ≤ q * M := by
  have hh : IsBoundedMeasurable h := IsBoundedMeasurable.of_bound hh_meas hh_bound
  have h1 := kernelOp_abs_le_integral_abs μ hk_meas hk_bound hh x
  have h2 : ∫ y, |h y| ∂μ ≤ M * μ.real Set.univ := by
    calc ∫ y, |h y| ∂μ
        ≤ ∫ _y, M ∂μ := integral_mono hh.integrable.abs (integrable_const M) hh_bound
      _ = μ.real Set.univ * M := by rw [integral_const, smul_eq_mul]
      _ = M * μ.real Set.univ := mul_comm _ _
  calc |kernelOp μ k h x|
      ≤ κ * ∫ y, |h y| ∂μ := h1
    _ ≤ κ * (M * μ.real Set.univ) := mul_le_mul_of_nonneg_left h2 hκ
    _ = (κ * μ.real Set.univ) * M := by ring
    _ ≤ q * M := mul_le_mul_of_nonneg_right hq hM

lemma kernelOp_integral_abs_le (μ : Measure X) [IsFiniteMeasure μ] {k : X → X → ℝ} {κ q : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hκ : 0 ≤ κ) (hk_bound : ∀ x y, |k x y| ≤ κ)
    (hq : κ * μ.real Set.univ ≤ q)
    {h : X → ℝ} (hh : IsBoundedMeasurable h) :
    ∫ x, |kernelOp μ k h x| ∂μ ≤ q * ∫ y, |h y| ∂μ := by
  have hmeas : Measurable (kernelOp μ k h) := kernelOp_measurable μ hk_meas hh.1
  obtain ⟨M, hM0, hM⟩ := hh.exists_nonneg_bound
  have hint : Integrable (fun x => |kernelOp μ k h x|) μ :=
    (IsBoundedMeasurable.of_bound hmeas
      (kernelOp_abs_le μ hk_meas hκ hk_bound hq hh.1 hM0 hM)).integrable.abs
  have hle : ∫ x, |kernelOp μ k h x| ∂μ ≤ ∫ _x, (κ * ∫ y, |h y| ∂μ) ∂μ :=
    integral_mono hint (integrable_const _) (kernelOp_abs_le_integral_abs μ hk_meas hk_bound hh)
  rw [integral_const, smul_eq_mul] at hle
  have hint_nn : 0 ≤ ∫ y, |h y| ∂μ := integral_nonneg fun y => abs_nonneg _
  calc ∫ x, |kernelOp μ k h x| ∂μ
      ≤ μ.real Set.univ * (κ * ∫ y, |h y| ∂μ) := hle
    _ = (κ * μ.real Set.univ) * ∫ y, |h y| ∂μ := by ring
    _ ≤ q * ∫ y, |h y| ∂μ := mul_le_mul_of_nonneg_right hq hint_nn

/-- A bounded-kernel integral operator with `|k x y| ≤ κ` and `κ * μ.real univ ≤ q < 1` defines a
`BoundedContraction`. -/
noncomputable def kernelContraction (μ : Measure X) [IsFiniteMeasure μ]
    {k : X → X → ℝ} {κ q : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hκ : 0 ≤ κ) (hk_bound : ∀ x y, |k x y| ≤ κ)
    (hq : κ * μ.real Set.univ ≤ q) (hq1 : q < 1) : BoundedContraction X where
  T := kernelOp μ k
  q := q
  q_nonneg := (mul_nonneg hκ measureReal_nonneg).trans hq
  q_lt_one := hq1
  measurable_apply := fun hh => kernelOp_measurable μ hk_meas hh.1
  map_add := fun {h₁ h₂} hh₁ hh₂ x => by
    unfold kernelOp
    have h1 := kernelOp_integrable_slice μ hk_meas hk_bound hh₁ x
    have h2 := kernelOp_integrable_slice μ hk_meas hk_bound hh₂ x
    have hrew : (fun y => k x y * (h₁ + h₂) y) = (fun y => k x y * h₁ y + k x y * h₂ y) := by
      ext y; simp [Pi.add_apply, mul_add]
    rw [hrew, integral_add h1 h2]
  map_neg := fun {h} _ x => by
    unfold kernelOp
    have hrew : (fun y => k x y * (-h) y) = (fun y => -(k x y * h y)) := by
      ext y; simp [Pi.neg_apply]
    rw [hrew, integral_neg]
  abs_apply_le := fun hh_meas hM hh_bound x =>
    kernelOp_abs_le μ hk_meas hκ hk_bound hq hh_meas hM hh_bound x

/-- **Bounded-kernel Neumann inversion** (Lemma INT-5C, `int:lat-repair`, and
`INT6_LEAN_PATH.md`). For a finite measure `μ`, a jointly measurable kernel `k` with `|k x y| ≤ κ`
and `κ * μ.real univ ≤ q < 1`, and a bounded measurable function `f` with `|f x| ≤ M`, the
Neumann series `g = neumannSum (kernelOp μ k) f`:
1. is the uniform limit of its partial sums `∑_{n < N} (-T)^n f`,
2. is measurable,
3. satisfies the sup bound `|g x| ≤ M / (1 - q)`,
4. satisfies the `L¹(μ)` total-variation bound `∫ |g| ∂μ ≤ (∫ |f| ∂μ) / (1 - q)`,
5. solves `g x + ∫ y, k x y * g y ∂μ = f x` for every `x`, and
6. is the unique bounded measurable solution of that equation. -/
theorem kernelOp_neumann (μ : Measure X) [IsFiniteMeasure μ]
    {k : X → X → ℝ} {κ q M : ℝ}
    (hk_meas : Measurable (Function.uncurry k)) (hκ : 0 ≤ κ) (hk_bound : ∀ x y, |k x y| ≤ κ)
    (hq : κ * μ.real Set.univ ≤ q) (hq1 : q < 1)
    {f : X → ℝ} (hf_meas : Measurable f) (hM : 0 ≤ M) (hf_bound : ∀ x, |f x| ≤ M) :
    let g := neumannSum (kernelOp μ k) f
    TendstoUniformly (neumannPartialSum (kernelOp μ k) f) g atTop ∧
    Measurable g ∧
    (∀ x, |g x| ≤ M / (1 - q)) ∧
    (∫ x, |g x| ∂μ ≤ (∫ x, |f x| ∂μ) / (1 - q)) ∧
    (∀ x, g x + kernelOp μ k g x = f x) ∧
    (∀ g' : X → ℝ, IsBoundedMeasurable g' → (∀ x, g' x + kernelOp μ k g' x = f x) → g' = g) := by
  let C := kernelContraction μ hk_meas hκ hk_bound hq hq1
  have hf : IsBoundedMeasurable f := IsBoundedMeasurable.of_bound hf_meas hf_bound
  exact ⟨C.neumannSum_tendstoUniformly hf,
    C.neumannSum_measurable hf,
    C.neumannSum_abs_le hf_meas hM hf_bound,
    C.neumannSum_integral_abs_le
      (fun hh => kernelOp_integral_abs_le μ hk_meas hκ hk_bound hq hh) hf,
    C.neumannSum_solve hf,
    fun g' hg' hsol => C.neumannSum_unique hf hg' hsol⟩

/-! ## Dependency guards -/

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.BoundedContraction.neumannSum_tendstoUniformly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.BoundedContraction.neumannSum_tendstoUniformly

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.BoundedContraction.neumannSum_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.BoundedContraction.neumannSum_measurable

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.BoundedContraction.neumannSum_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.BoundedContraction.neumannSum_abs_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.BoundedContraction.neumannSum_solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.BoundedContraction.neumannSum_solve

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.BoundedContraction.neumannSum_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.BoundedContraction.neumannSum_unique

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.BoundedContraction.neumannSum_integral_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.BoundedContraction.neumannSum_integral_abs_le

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.BoundedContraction.neumann_ofL1ToLinf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.BoundedContraction.neumann_ofL1ToLinf

/-- info: 'FormalResearch.ModularBootstrap.Integrality.BandRepair.kernelOp_neumann' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Integrality.BandRepair.kernelOp_neumann

end FormalResearch.ModularBootstrap.Integrality.BandRepair
