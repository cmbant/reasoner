module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Reg

/-!
# FIVE-U package E8, part 37: powers and perturbations of positive regular functions (step C5.2d)

* `WeightOn.rpow`: `f ^ p` is a `WeightOn` function when `f` is (constant `|p| C + |p| |p-1| C² + |p| C`);
* `WeightOn.perturb`: `P + q` is a `WeightOn` function when `P` is, `|q| ≤ P/2` and `|q'| ≤ D P/a`, `|q''| ≤ D P/a²`
  (the signed term `-q_sub` of the middle-band height is absorbed this way).

Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperE6

/-- Real powers. -/
lemma WeightOn.rpow {A : ℝ} {f f1 f2 : ℝ → ℝ} {C : ℝ} (hf : WeightOn A f f1 f2 C) (p : ℝ) :
    WeightOn A (fun a => f a ^ p) (fun a => p * f a ^ p * (f1 a / f a))
      (fun a => p * f a ^ p * ((p - 1) * (f1 a / f a) ^ 2 + f2 a / f a))
      (|p| * C + |p| * |p - 1| * C ^ 2 + |p| * C) := by
  have hC := hf.c0
  have hr1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |f1 a / f a| ≤ C / a := fun a ha haA => by
    have hp := hf.pos a ha haA
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    calc |f1 a| ≤ C * f a / a := hf.b1 a ha haA
      _ = C / a * f a := by ring
  have hr2 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |f2 a / f a| ≤ C / a ^ 2 := fun a ha haA => by
    have hp := hf.pos a ha haA
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    calc |f2 a| ≤ C * f a / a ^ 2 := hf.b2 a ha haA
      _ = C / a ^ 2 * f a := by ring
  have hD0 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt (fun a => f a ^ p) (p * f a ^ p * (f1 a / f a)) a :=
    fun a ha haA => by
    have hp := hf.pos a ha haA
    have := (hf.d0 a ha haA).rpow_const (p := p) (Or.inl hp.ne')
    refine this.congr_deriv ?_
    rw [Real.rpow_sub_one hp.ne']
    field_simp
  refine ⟨by positivity, hD0, fun a ha haA => ?_, fun a ha haA => Real.rpow_pos_of_pos (hf.pos a ha haA) p,
    fun a ha haA => ?_, fun a ha haA => ?_⟩
  · have hp := hf.pos a ha haA
    have h1 := ((hD0 a ha haA).const_mul 1)
    have hq : HasDerivAt (fun a => f1 a / f a) ((f2 a * f a - f1 a * f1 a) / f a ^ 2) a :=
      ((hf.d1 a ha haA).div (hf.d0 a ha haA) hp.ne')
    have := ((hD0 a ha haA).const_mul p).mul hq
    refine this.congr_deriv ?_
    field_simp
    ring
  · have ha0 : 0 < a := by linarith
    have hp := hf.pos a ha haA
    have hpp := Real.rpow_pos_of_pos hp p
    have e := hr1 a ha haA
    rw [le_div_iff₀ ha0]
    rw [abs_mul, abs_mul, abs_of_pos hpp]
    have : |p| * f a ^ p * (|f1 a / f a| * a) ≤ |p| * f a ^ p * C := by gcongr; rwa [le_div_iff₀ ha0] at e
    have h2 : (|p| * C) * f a ^ p ≤ (|p| * C + |p| * |p - 1| * C ^ 2 + |p| * C) * f a ^ p := by
      gcongr
      have := mul_nonneg (mul_nonneg (abs_nonneg p) (abs_nonneg (p - 1))) (sq_nonneg C)
      have := mul_nonneg (abs_nonneg p) hC
      linarith only [this, ‹0 ≤ |p| * |p - 1| * C ^ 2›]
    nlinarith only [this, h2]
  · have ha0 : 0 < a := by linarith
    have hp := hf.pos a ha haA
    have hpp := Real.rpow_pos_of_pos hp p
    have e1 := hr1 a ha haA
    have e2 := hr2 a ha haA
    rw [le_div_iff₀ (by positivity)]
    have hsq : |f1 a / f a| ^ 2 * a ^ 2 ≤ C ^ 2 := by
      have := mul_le_mul e1 e1 (abs_nonneg _) (by positivity)
      rw [le_div_iff₀ ha0] at e1
      have h3 : |f1 a / f a| * a ≤ C := e1
      calc |f1 a / f a| ^ 2 * a ^ 2 = (|f1 a / f a| * a) ^ 2 := by ring
        _ ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    have h4 : |f2 a / f a| * a ^ 2 ≤ C := by rwa [le_div_iff₀ (by positivity)] at e2
    have hin : |(p - 1) * (f1 a / f a) ^ 2 + f2 a / f a| * a ^ 2 ≤ |p - 1| * C ^ 2 + C := by
      calc |(p - 1) * (f1 a / f a) ^ 2 + f2 a / f a| * a ^ 2
          ≤ (|p - 1| * |f1 a / f a| ^ 2 + |f2 a / f a|) * a ^ 2 := by
            gcongr
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_pow]
        _ = |p - 1| * (|f1 a / f a| ^ 2 * a ^ 2) + |f2 a / f a| * a ^ 2 := by ring
        _ ≤ |p - 1| * C ^ 2 + C := by gcongr
    rw [abs_mul, abs_mul, abs_of_pos hpp]
    calc |p| * f a ^ p * |(p - 1) * (f1 a / f a) ^ 2 + f2 a / f a| * a ^ 2
        = |p| * f a ^ p * (|(p - 1) * (f1 a / f a) ^ 2 + f2 a / f a| * a ^ 2) := by ring
      _ ≤ |p| * f a ^ p * (|p - 1| * C ^ 2 + C) := by gcongr
      _ = (|p| * |p - 1| * C ^ 2 + |p| * C) * f a ^ p := by ring
      _ ≤ (|p| * C + |p| * |p - 1| * C ^ 2 + |p| * C) * f a ^ p := by
        gcongr
        have := mul_nonneg (abs_nonneg p) hC
        linarith only [this]

/-- **Perturbation.**  `P + q` with `|q| ≤ P/2`, `|q'| ≤ D P/a`, `|q''| ≤ D P/a²`. -/
lemma WeightOn.perturb {A : ℝ} {P P1 P2 q q1 q2 : ℝ → ℝ} {C D : ℝ} (hP : WeightOn A P P1 P2 C) (hD : 0 ≤ D)
    (hd0 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt q (q1 a) a)
    (hd1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt q1 (q2 a) a)
    (hq : ∀ a : ℝ, 1 ≤ a → a ≤ A → |q a| ≤ P a / 2)
    (hq1 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |q1 a| ≤ D * P a / a)
    (hq2 : ∀ a : ℝ, 1 ≤ a → a ≤ A → |q2 a| ≤ D * P a / a ^ 2) :
    WeightOn A (fun a => P a + q a) (fun a => P1 a + q1 a) (fun a => P2 a + q2 a) (2 * (C + D)) := by
  have hC := hP.c0
  have lo : ∀ a : ℝ, 1 ≤ a → a ≤ A → P a / 2 ≤ P a + q a := fun a ha haA => by
    have := (abs_le.mp (hq a ha haA)).1
    linarith only [this]
  refine ⟨by positivity, fun a ha haA => (hP.d0 a ha haA).add (hd0 a ha haA),
    fun a ha haA => (hP.d1 a ha haA).add (hd1 a ha haA),
    fun a ha haA => lt_of_lt_of_le (by have := hP.pos a ha haA; positivity) (lo a ha haA),
    fun a ha haA => ?_, fun a ha haA => ?_⟩
  · have ha0 : 0 < a := by linarith
    have hp := hP.pos a ha haA
    have e1 := hP.b1 a ha haA
    have e2 := hq1 a ha haA
    have e3 := lo a ha haA
    have : |P1 a + q1 a| ≤ (C + D) * P a / a := by
      calc |P1 a + q1 a| ≤ |P1 a| + |q1 a| := abs_add_le _ _
        _ ≤ C * P a / a + D * P a / a := add_le_add e1 e2
        _ = (C + D) * P a / a := by ring
    refine this.trans ?_
    rw [div_le_div_iff_of_pos_right ha0]
    nlinarith only [mul_le_mul_of_nonneg_left e3 (add_nonneg hC hD)]
  · have ha0 : 0 < a := by linarith
    have hp := hP.pos a ha haA
    have e1 := hP.b2 a ha haA
    have e2 := hq2 a ha haA
    have e3 := lo a ha haA
    have : |P2 a + q2 a| ≤ (C + D) * P a / a ^ 2 := by
      calc |P2 a + q2 a| ≤ |P2 a| + |q2 a| := abs_add_le _ _
        _ ≤ C * P a / a ^ 2 + D * P a / a ^ 2 := add_le_add e1 e2
        _ = (C + D) * P a / a ^ 2 := by ring
    refine this.trans ?_
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left e3 (add_nonneg hC hD)]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.WeightOn.rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightOn.rpow

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.WeightOn.perturb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightOn.perturb

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
