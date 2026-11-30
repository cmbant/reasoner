module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# FIVE-U package E2, part 2: the trapezoid (Euler--Maclaurin) comparison of a sum with an integral

For a `C²` function `F : ℝ → ℂ` on `[a, ∞)` with `F`, `F''` integrable on `(a, ∞)` and `∑ F(a+n)` summable,
`‖∑_{n ≥ 0} F(a+n) - ∫_a^∞ F - F(a)/2‖ ≤ (1/8) ∫_a^∞ ‖F''‖` (`trapezoid_tsum`).  Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE2

/-- Trapezoid rule on one unit interval with the Peano kernel `((t-m)^2 - 1/4)/2`, `|kernel| ≤ 1/8`. -/
theorem trapezoid_interval {F F1 F2 : ℝ → ℂ} {a : ℝ}
    (hF : ∀ t ∈ Icc a (a + 1), HasDerivAt F (F1 t) t)
    (hF1 : ∀ t ∈ Icc a (a + 1), HasDerivAt F1 (F2 t) t)
    (hF2c : ContinuousOn F2 (Icc a (a + 1))) :
    ‖(∫ t in a..a + 1, F t) - (F a + F (a + 1)) / 2‖ ≤ (1 / 8) * ∫ t in a..a + 1, ‖F2 t‖ := by
  have hab : a ≤ a + 1 := by linarith
  have hu : ∀ x ∈ Set.uIcc a (a + 1), HasDerivAt F (F1 x) x := by
    rw [Set.uIcc_of_le hab]; exact hF
  have hu1 : ∀ x ∈ Set.uIcc a (a + 1), HasDerivAt F1 (F2 x) x := by
    rw [Set.uIcc_of_le hab]; exact hF1
  have hF1c : ContinuousOn F1 (Icc a (a + 1)) := fun t ht => (hF1 t ht).continuousAt.continuousWithinAt
  have hF2i : IntervalIntegrable F2 volume a (a + 1) := hF2c.intervalIntegrable_of_Icc hab
  have hF1i : IntervalIntegrable F1 volume a (a + 1) := hF1c.intervalIntegrable_of_Icc hab
  set m : ℝ := a + 1 / 2 with hm
  -- first integration by parts
  have hv : ∀ x ∈ Set.uIcc a (a + 1), HasDerivAt (fun t : ℝ => ((t - m : ℝ) : ℂ)) (1 : ℂ) x := by
    intro x _
    have := ((hasDerivAt_id x).sub_const m).ofReal_comp
    simpa using this
  have hI1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := a + 1) (u := F) (u' := F1)
    (v := fun t : ℝ => ((t - m : ℝ) : ℂ)) (v' := fun _ => (1 : ℂ)) hu hv hF1i
    (intervalIntegrable_const)
  -- second integration by parts
  have hw : ∀ x ∈ Set.uIcc a (a + 1),
      HasDerivAt (fun t : ℝ => ((((t - m) ^ 2 - 1 / 4) / 2 : ℝ) : ℂ)) (((x - m : ℝ)) : ℂ) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => ((t - m) ^ 2 - 1 / 4) / 2) (x - m) x := by
      have := ((((hasDerivAt_id x).sub_const m).pow 2).sub_const (1 / 4)).div_const 2
      refine this.congr_deriv ?_
      simp only [id, Nat.cast_ofNat]; ring
    have := h1.ofReal_comp
    simpa using this
  have hmi : IntervalIntegrable (fun t : ℝ => ((t - m : ℝ) : ℂ)) volume a (a + 1) :=
    (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hI2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := a + 1) (u := F1) (u' := F2)
    (v := fun t : ℝ => ((((t - m) ^ 2 - 1 / 4) / 2 : ℝ) : ℂ)) (v' := fun t => ((t - m : ℝ) : ℂ)) hu1 hw hF2i hmi
  have hw0 : (((((a - m) ^ 2 - 1 / 4) / 2 : ℝ)) : ℂ) = 0 := by
    have : ((a - m) ^ 2 - 1 / 4) / 2 = 0 := by rw [hm]; ring
    rw [this]; simp
  have hw1 : (((((a + 1 - m) ^ 2 - 1 / 4) / 2 : ℝ)) : ℂ) = 0 := by
    have : ((a + 1 - m) ^ 2 - 1 / 4) / 2 = 0 := by rw [hm]; ring
    rw [this]; simp
  have hva : ((a - m : ℝ) : ℂ) = -(1 / 2 : ℂ) := by
    rw [hm]; push_cast; ring
  have hvb : ((a + 1 - m : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [hm]; push_cast; ring
  simp only [mul_one] at hI1
  rw [hw0, hw1] at hI2
  simp only [mul_zero, zero_sub, sub_self] at hI2
  rw [hva, hvb] at hI1
  -- combine: ∫ F = (F a + F b)/2 + ∫ F2 w
  have hcomb : (∫ t in a..a + 1, F t) - (F a + F (a + 1)) / 2 =
      ∫ t in a..a + 1, F2 t * ((((t - m) ^ 2 - 1 / 4) / 2 : ℝ) : ℂ) := by
    have h3 : ∫ t in a..a + 1, F1 t * ((t - m : ℝ) : ℂ) =
        -∫ t in a..a + 1, F2 t * ((((t - m) ^ 2 - 1 / 4) / 2 : ℝ) : ℂ) := by
      rw [hI2]
    rw [hI1, h3]
    ring
  rw [hcomb]
  have hFw : ContinuousOn (fun t : ℝ => F2 t * ((((t - m) ^ 2 - 1 / 4) / 2 : ℝ) : ℂ)) (Icc a (a + 1)) :=
    hF2c.mul (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab ?_ ?_ ?_
  · exact (hFw.norm.intervalIntegrable_of_Icc hab)
  · exact (hF2c.norm.intervalIntegrable_of_Icc hab).const_mul _
  · intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hk : |((t - m) ^ 2 - 1 / 4) / 2| ≤ 1 / 8 := by
      have h1 := ht.1; have h2 := ht.2
      rw [abs_le]; constructor <;> nlinarith [hm]
    calc ‖F2 t‖ * |((t - m) ^ 2 - 1 / 4) / 2| ≤ ‖F2 t‖ * (1 / 8) :=
          mul_le_mul_of_nonneg_left hk (norm_nonneg _)
      _ = 1 / 8 * ‖F2 t‖ := by ring

lemma iUnion_Ioc_add_nat (a : ℝ) : (⋃ n : ℕ, Ioc (a + n) (a + n + 1)) = Ioi a := by
  ext x
  simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨n, h1, _⟩
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · intro hx
    have hx0 : 0 < x - a := by linarith
    refine ⟨⌈x - a⌉₊ - 1, ?_, ?_⟩
    · have h1 : (0 : ℝ) < ⌈x - a⌉₊ := Nat.cast_pos.mpr (Nat.ceil_pos.mpr hx0)
      have h2 : ((⌈x - a⌉₊ - 1 : ℕ) : ℝ) = (⌈x - a⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.ceil_pos.mpr hx0)]; simp
      rw [h2]
      have := Nat.ceil_lt_add_one hx0.le
      linarith
    · have h1 : 1 ≤ ⌈x - a⌉₊ := Nat.ceil_pos.mpr hx0
      have h2 : ((⌈x - a⌉₊ - 1 : ℕ) : ℝ) = (⌈x - a⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub h1]; simp
      rw [h2]
      have := Nat.le_ceil (x - a)
      linarith

lemma pairwise_disjoint_Ioc_add_nat (a : ℝ) :
    Pairwise (Function.onFun Disjoint fun n : ℕ => Ioc (a + n) (a + n + 1)) := by
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have := hx.2; have := hx'.1
    linarith
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have := hx.1; have := hx'.2
    linarith

lemma hasSum_integral_Ioi_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a : ℝ}
    (hf : IntegrableOn f (Ioi a)) :
    HasSum (fun n : ℕ => ∫ x in (a + n)..(a + n + 1), f x) (∫ x in Ioi a, f x) := by
  have h := hasSum_integral_iUnion (μ := volume) (f := f) (s := fun n : ℕ => Ioc (a + n) (a + n + 1))
    (fun i => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_nat a) (by rw [iUnion_Ioc_add_nat]; exact hf)
  rw [iUnion_Ioc_add_nat] at h
  convert h using 2 with n
  exact intervalIntegral.integral_of_le (by linarith)

/-- **Trapezoid Euler--Maclaurin comparison**:
`‖∑_{n≥0} F(a+n) - ∫_a^∞ F - F(a)/2‖ ≤ (1/8) ∫_a^∞ ‖F''‖`. -/
theorem trapezoid_tsum {F F1 F2 : ℝ → ℂ} {a : ℝ}
    (hF : ∀ t, a ≤ t → HasDerivAt F (F1 t) t) (hF1 : ∀ t, a ≤ t → HasDerivAt F1 (F2 t) t)
    (hF2c : ContinuousOn F2 (Ici a)) (hFs : Summable fun n : ℕ => F (a + n))
    (hFi : IntegrableOn F (Ioi a)) (hF2i : IntegrableOn (fun t => ‖F2 t‖) (Ioi a)) :
    ‖(∑' n : ℕ, F (a + n)) - (∫ t in Ioi a, F t) - F a / 2‖ ≤ (1 / 8) * ∫ t in Ioi a, ‖F2 t‖ := by
  have hS1 := hasSum_integral_Ioi_nat hFi
  have hS2 := hasSum_integral_Ioi_nat hF2i
  have hFs1 : Summable fun n : ℕ => F (a + ((n + 1 : ℕ) : ℝ)) :=
    (summable_nat_add_iff 1).mpr hFs
  have hT : HasSum (fun n : ℕ => (F (a + n) + F (a + ((n + 1 : ℕ) : ℝ))) / 2)
      (((∑' n : ℕ, F (a + n)) + ((∑' n : ℕ, F (a + n)) - F (a + ((0 : ℕ) : ℝ)))) / 2) := by
    have h0 := (hFs.hasSum.add hFs1.hasSum).div_const 2
    have h1 : (∑' n : ℕ, F (a + ((n + 1 : ℕ) : ℝ))) = (∑' n : ℕ, F (a + n)) - F (a + ((0 : ℕ) : ℝ)) := by
      rw [hFs.tsum_eq_zero_add, add_sub_cancel_left]
    rw [← h1]
    convert h0 using 2
  have he : HasSum (fun n : ℕ => (∫ x in (a + n)..(a + n + 1), F x) - (F (a + n) + F (a + ((n + 1 : ℕ) : ℝ))) / 2)
      ((∫ t in Ioi a, F t) - (((∑' n : ℕ, F (a + n)) + ((∑' n : ℕ, F (a + n)) - F (a + ((0 : ℕ) : ℝ)))) / 2)) :=
    hS1.sub hT
  have hbound := he.norm_le_of_bounded (hS2.mul_left (1 / 8 : ℝ)) (fun n => by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have := trapezoid_interval (F := F) (F1 := F1) (F2 := F2) (a := a + n)
        (fun t ht => hF t (by linarith [ht.1])) (fun t ht => hF1 t (by linarith [ht.1]))
        (hF2c.mono (fun t ht => by simp only [mem_Ici]; linarith [ht.1]))
      rw [show a + ((n + 1 : ℕ) : ℝ) = a + n + 1 by push_cast; ring]
      exact this)
  refine le_of_eq_of_le ?_ hbound
  simp only [Nat.cast_zero, add_zero]
  rw [← norm_neg]
  congr 1
  ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
