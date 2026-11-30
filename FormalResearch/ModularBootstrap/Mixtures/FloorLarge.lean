module

public import FormalResearch.ModularBootstrap.Mixtures.FloorSmall
public import Mathlib.Topology.Order.Compact

/-!
# PM-S0 sufficiency, middle and large range (`positive_mixtures.tex` Proposition PM-S0, `pmix:floor-criterion`)

Generic real analysis for a finite atomic family `λ = ∑_i c_i δ_{r_i}` with `r_i ∈ [0, R]`
(see `FloorSmall`), with `Z = λ({0}) = ∑_{r_i = 0} c_i` (`zmass`) and the amplitude profile
`g(y) = ∑ c_i e^{-r_i y}` (`gfun`; `A(x) = g(4π x)`):

* `U_ge_large`: for `a ≥ R`, `U_{a,k} ≥ Z - TV e^{-ρ k/a}` (`ρ` the smallest positive shift): the zero-shift
  coefficient dominates the positive shifts.
* `U_sub_g`: `|U_{a,k} - g(k/a)| ≤ TV k R²/a²` for `a ≥ R` (via `|x^k - y^k| ≤ k |x - y|` on `[0,1]`).
* `large_lower`: if `Z > 0` and `g > 0` on `(0,∞)`, then for every `δ > 0` there are `c > 0`, `a₀` with
  `U_{a,k} ≥ c` for all `a ≥ a₀`, `k ≥ δ a`.
* `U_le_tv`: `U_{a,k} ≤ TV` for `a ≥ R`.

All proved; atomic scope.
-/

@[expose] public section

open Finset Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.Mixtures.FloorCriterion

variable {ι : Type*} [Fintype ι]

/-- `λ({0})`: total coefficient of the atoms at shift `0`. -/
noncomputable def zmass (c r : ι → ℝ) : ℝ := ∑ i ∈ univ.filter fun i => r i = 0, c i

/-- The amplitude profile `g(y) = ∑ c_i e^{-r_i y}`. -/
noncomputable def gfun (c r : ι → ℝ) (y : ℝ) : ℝ := ∑ i, c i * Real.exp (-r i * y)

lemma continuous_gfun (c r : ι → ℝ) : Continuous (gfun c r) := by
  unfold gfun; fun_prop

lemma exists_rho {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, r i = 0 ∨ ρ ≤ r i := by
  by_cases hS : (univ.filter fun i => r i ≠ 0).Nonempty
  · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image _ r hS
    have hi₀' : r i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
    refine ⟨r i₀, lt_of_le_of_ne (hr i₀) (Ne.symm hi₀'), fun i => ?_⟩
    by_cases h : r i = 0
    · exact Or.inl h
    · exact Or.inr (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  · refine ⟨1, one_pos, fun i => Or.inl ?_⟩
    by_contra h
    exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

lemma abs_one_sub_div_le {r R a : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) (ha : R ≤ a) (ha0 : 0 < a) :
    0 ≤ 1 - r / a ∧ 1 - r / a ≤ 1 := by
  have h1 : r / a ≤ 1 := by rw [div_le_one ha0]; linarith
  exact ⟨by linarith, by have := div_nonneg hr0 ha0.le; linarith⟩

/-- `U ≤ TV` for `a ≥ R`. -/
lemma abs_U_le {c r : ι → ℝ} {R : ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ R) {a : ℝ} (ha : R ≤ a)
    (ha0 : 0 < a) (k : ℕ) : |U c r a k| ≤ tvOf c := by
  unfold U tvOf
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨h0, h1⟩ := abs_one_sub_div_le (hr i).1 (hr i).2 ha ha0
  rw [abs_mul, abs_pow, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0 h1)

/-- **Large range**: `U_{a,k} ≥ Z - TV e^{-ρ k/a}`. -/
lemma U_ge_large {c r : ι → ℝ} {R ρ : ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ R) (hρ : ∀ i, r i = 0 ∨ ρ ≤ r i)
    {a : ℝ} (ha : R ≤ a) (ha0 : 0 < a) (k : ℕ) :
    zmass c r - tvOf c * Real.exp (-ρ * k / a) ≤ U c r a k := by
  unfold U zmass
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => r i = 0)]
  have hz : ∑ i ∈ univ.filter fun i => r i = 0, c i * (1 - r i / a) ^ k =
      ∑ i ∈ univ.filter fun i => r i = 0, c i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (Finset.mem_filter.mp hi).2
    simp [this]
  rw [hz]
  have hnz : -(tvOf c * Real.exp (-ρ * k / a)) ≤
      ∑ i ∈ univ.filter fun i => ¬ r i = 0, c i * (1 - r i / a) ^ k := by
    have hb : ∀ i ∈ univ.filter fun i => ¬ r i = 0,
        |c i * (1 - r i / a) ^ k| ≤ |c i| * Real.exp (-ρ * k / a) := by
      intro i hi
      have hne := (Finset.mem_filter.mp hi).2
      have hρi : ρ ≤ r i := (hρ i).resolve_left hne
      obtain ⟨h0, h1⟩ := abs_one_sub_div_le (hr i).1 (hr i).2 ha ha0
      rw [abs_mul, abs_pow, abs_of_nonneg h0]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc (1 - r i / a) ^ k ≤ (Real.exp (-(r i / a))) ^ k :=
            pow_le_pow_left₀ h0 (by have := Real.add_one_le_exp (-(r i / a)); linarith) k
        _ = Real.exp (-(r i) * k / a) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-ρ * k / a) := by
            apply Real.exp_le_exp.mpr
            rw [div_le_div_iff_of_pos_right ha0]
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hsum : |∑ i ∈ univ.filter fun i => ¬ r i = 0, c i * (1 - r i / a) ^ k| ≤
        tvOf c * Real.exp (-ρ * k / a) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ univ.filter fun i => ¬ r i = 0, |c i * (1 - r i / a) ^ k|
          ≤ ∑ i ∈ univ.filter fun i => ¬ r i = 0, |c i| * Real.exp (-ρ * k / a) :=
            Finset.sum_le_sum hb
        _ ≤ ∑ i, |c i| * Real.exp (-ρ * k / a) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun i _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        _ = tvOf c * Real.exp (-ρ * k / a) := by unfold tvOf; rw [Finset.sum_mul]
    linarith [neg_abs_le (∑ i ∈ univ.filter fun i => ¬ r i = 0, c i * (1 - r i / a) ^ k)]
  linarith

/-- **Middle range**: `|U_{a,k} - g(k/a)| ≤ TV k R²/a²` for `a ≥ R`. -/
lemma U_sub_g {c r : ι → ℝ} {R : ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ R) {a : ℝ} (ha : R ≤ a)
    (ha0 : 0 < a) (k : ℕ) :
    |U c r a k - gfun c r (k / a)| ≤ tvOf c * (k * R ^ 2 / a ^ 2) := by
  unfold U gfun
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold tvOf
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  obtain ⟨h0, h1⟩ := abs_one_sub_div_le (hr i).1 (hr i).2 ha ha0
  set u : ℝ := r i / a with hu
  have hu0 : 0 ≤ u := div_nonneg (hr i).1 ha0.le
  have hu1 : u ≤ 1 := by rw [hu, div_le_one ha0]; linarith [(hr i).2]
  have hy : Real.exp (-r i * (k / a)) = (Real.exp (-u)) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; rw [hu]; ring
  rw [hy]
  have hx0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hy1 : Real.exp (-u) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hdiff : |(1 - u) - Real.exp (-u)| ≤ u ^ 2 := by
    have hb := Real.exp_bound (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu1)
      (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add] at hb
    rw [abs_neg, abs_of_nonneg hu0] at hb
    have h3 : |(1 - u) - Real.exp (-u)| = |Real.exp (-u) - (1 + -u)| := by
      rw [abs_sub_comm]; congr 1
    rw [h3]
    refine hb.trans ?_
    norm_num [Nat.factorial]
    nlinarith [sq_nonneg u]
  have hpow := abs_pow_sub_pow_le (1 - u) (Real.exp (-u)) k
  have hmax : max |1 - u| |Real.exp (-u)| ^ (k - 1) ≤ 1 := by
    refine pow_le_one₀ (le_max_iff.mpr (Or.inl (abs_nonneg _))) ?_
    refine max_le ?_ ?_
    · rw [abs_of_nonneg h0]; exact h1
    · rw [abs_of_nonneg hx0]; exact hy1
  calc |(1 - r i / a) ^ k - Real.exp (-u) ^ k|
      ≤ |(1 - u) - Real.exp (-u)| * k * max |1 - u| |Real.exp (-u)| ^ (k - 1) := hpow
    _ ≤ u ^ 2 * k * 1 := by
        gcongr
    _ = (r i) ^ 2 / a ^ 2 * k := by rw [hu]; ring
    _ ≤ R ^ 2 / a ^ 2 * k := by
        have := (hr i).1
        have := (hr i).2
        gcongr
    _ = _ := by ring

/-- **Middle and large range** (PM-S0): if `λ({0}) > 0` and `g > 0` on `(0, ∞)`, then for every `δ > 0`
there are `c₀ > 0` and `a₀` with `U_{a,k} ≥ c₀` whenever `a ≥ a₀` and `k ≥ δ a`. -/
theorem large_lower {c r : ι → ℝ} {R : ℝ} (hR : 0 ≤ R) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ R)
    (hZ : 0 < zmass c r) (hg : ∀ y : ℝ, 0 < y → 0 < gfun c r y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ {a : ℝ}, a₀ ≤ a → ∀ k : ℕ, δ * a ≤ k → c₀ ≤ U c r a k := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_rho (fun i => (hr i).1)
  set TV := tvOf c with hTVdef
  have hTV : 0 ≤ TV := tvOf_nonneg c
  have hL0 : ∃ L₀ : ℝ, TV * Real.exp (-ρ * L₀) ≤ zmass c r / 2 := by
    have hlim : Tendsto (fun L : ℝ => TV * Real.exp (-ρ * L)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℝ => -ρ * L) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul TV
    obtain ⟨L₀, hL₀⟩ :=
      (hlim.eventually (gt_mem_nhds (show 0 < zmass c r / 2 by linarith))).exists
    exact ⟨L₀, hL₀.le⟩
  obtain ⟨L₀, hL₀⟩ := hL0
  set L : ℝ := max L₀ δ with hLdef
  have hδL : δ ≤ L := le_max_right _ _
  have hL₀L : L₀ ≤ L := le_max_left _ _
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_Icc (a := δ) (b := L)).exists_isMinOn
    ⟨δ, Set.left_mem_Icc.mpr hδL⟩ (continuous_gfun c r).continuousOn
  set γ : ℝ := gfun c r y₀ with hγdef
  have hγ : 0 < γ := hg y₀ (lt_of_lt_of_le hδ hy₀.1)
  have hLpos : 0 < L := lt_of_lt_of_le hδ hδL
  refine ⟨min (γ / 2) (zmass c r / 2), lt_min (by linarith) (by linarith),
    max (R + 1) (2 * TV * L * R ^ 2 / γ + 1), lt_max_of_lt_left (by linarith), ?_⟩
  intro a ha k hk
  have haR : R + 1 ≤ a := (le_max_left _ _).trans ha
  have haR' : 2 * TV * L * R ^ 2 / γ + 1 ≤ a := (le_max_right _ _).trans ha
  have ha0 : 0 < a := by linarith
  have haR0 : R ≤ a := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_cases hkL : L * a ≤ k
  · have h1 := U_ge_large (c := c) hr hρ haR0 ha0 k
    have hk1 : L₀ * a ≤ k := le_trans (by nlinarith) hkL
    have h2 : -ρ * k / a ≤ -ρ * L₀ := by
      rw [div_le_iff₀ ha0]; nlinarith [mul_le_mul_of_nonneg_left hk1 hρ0.le]
    have h3 : TV * Real.exp (-ρ * k / a) ≤ TV * Real.exp (-ρ * L₀) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hTV
    have h4 : min (γ / 2) (zmass c r / 2) ≤ zmass c r / 2 := min_le_right _ _
    linarith
  · push Not at hkL
    have hy1 : δ ≤ k / a := by rw [le_div_iff₀ ha0]; linarith
    have hy2 : k / a ≤ L := by rw [div_le_iff₀ ha0]; linarith
    have hgy : γ ≤ gfun c r (k / a) := hmin ⟨hy1, hy2⟩
    have hsub := U_sub_g (c := c) hr haR0 ha0 k
    have hbd : TV * ((k : ℝ) * R ^ 2 / a ^ 2) ≤ γ / 2 := by
      have e1 : (k : ℝ) * R ^ 2 / a ^ 2 ≤ L * R ^ 2 / a := by
        rw [div_le_div_iff₀ (by positivity) ha0]
        have : (k : ℝ) ≤ L * a := hkL.le
        nlinarith [sq_nonneg R, mul_le_mul_of_nonneg_right this (sq_nonneg R)]
      have e2 : TV * (L * R ^ 2 / a) ≤ γ / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ ha0]
        have : 2 * TV * L * R ^ 2 / γ ≤ a := by linarith
        rw [div_le_iff₀ hγ] at this
        nlinarith
      exact (mul_le_mul_of_nonneg_left e1 hTV).trans e2
    have h4 : min (γ / 2) (zmass c r / 2) ≤ γ / 2 := min_le_left _ _
    have := (abs_le.mp hsub).1
    linarith

/-- info: 'FormalResearch.ModularBootstrap.Mixtures.FloorCriterion.large_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FloorCriterion.large_lower

end FormalResearch.ModularBootstrap.Mixtures.FloorCriterion
