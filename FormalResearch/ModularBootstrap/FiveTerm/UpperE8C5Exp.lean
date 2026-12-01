module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Tht

/-!
# FIVE-U package E8, part 54: `exp(g - f)` of bounded `WOn` functions (step C5.2d, factor `Υ`)

`WOn.exp_sub`: if `f, g` are `WOn A` with constant `C` and `f, g ≤ M` on `[1, A]`, then `exp(g - f)` is `WOn A` with constant `2CM + (2CM)²`
(`(e^L)' = L' e^L`, `|L'| ≤ C (f + g)/a ≤ 2CM/a`, `|L''| + L'² ≤ (2CM + (2CM)²)/a²`).  This is the exponential factor of `Υ`
(`L = -ε_tip + |a_1| λ/(κ τ)`: `f = ε_tip(χ̃_a)`, `g = |a_1| λ/(κ τ(χ̃_a))`, both positive `WOn`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

lemma WOn.exp_sub {A : ℝ} {f g : ℝ → ℝ} {C M : ℝ} (hM0' : 0 ≤ M) (hf : WOn A f C) (hg : WOn A g C)
    (hM : ∀ a : ℝ, 1 ≤ a → a ≤ A → f a ≤ M ∧ g a ≤ M) :
    WOn A (fun a => Real.exp (g a - f a)) (2 * C * M + (2 * C * M) ^ 2) := by
  obtain ⟨f1, f2, hf⟩ := hf
  obtain ⟨g1, g2, hg⟩ := hg
  have hC := hf.c0
  set L1 : ℝ → ℝ := fun a => g1 a - f1 a with hL1
  set L2 : ℝ → ℝ := fun a => g2 a - f2 a with hL2
  have hL1b : ∀ a : ℝ, 1 ≤ a → a ≤ A → |L1 a| ≤ 2 * C * M / a := fun a ha haA => by
    have ha0 : 0 < a := by linarith
    have h1 := hf.b1 a ha haA
    have h2 := hg.b1 a ha haA
    obtain ⟨m1, m2⟩ := hM a ha haA
    have : |L1 a| ≤ |g1 a| + |f1 a| := abs_sub _ _
    have e1 : C * f a / a ≤ C * M / a := by gcongr
    have e2 : C * g a / a ≤ C * M / a := by gcongr
    have : 2 * C * M / a = C * M / a + C * M / a := by ring
    linarith only [‹|L1 a| ≤ |g1 a| + |f1 a|›, h1, h2, e1, e2, this]
  have hL2b : ∀ a : ℝ, 1 ≤ a → a ≤ A → |L2 a| ≤ 2 * C * M / a ^ 2 := fun a ha haA => by
    have ha0 : 0 < a := by linarith
    have h1 := hf.b2 a ha haA
    have h2 := hg.b2 a ha haA
    obtain ⟨m1, m2⟩ := hM a ha haA
    have : |L2 a| ≤ |g2 a| + |f2 a| := abs_sub _ _
    have e1 : C * f a / a ^ 2 ≤ C * M / a ^ 2 := by gcongr
    have e2 : C * g a / a ^ 2 ≤ C * M / a ^ 2 := by gcongr
    have : 2 * C * M / a ^ 2 = C * M / a ^ 2 + C * M / a ^ 2 := by ring
    linarith only [‹|L2 a| ≤ |g2 a| + |f2 a|›, h1, h2, e1, e2, this]
  have hd0 : ∀ a : ℝ, 1 ≤ a → a ≤ A → HasDerivAt (fun a => Real.exp (g a - f a)) (L1 a * Real.exp (g a - f a)) a :=
    fun a ha haA => by
    have := ((hg.d0 a ha haA).sub (hf.d0 a ha haA)).exp
    refine this.congr_deriv ?_
    simp only [hL1, Pi.sub_apply]; ring
  have hK0 : 0 ≤ 2 * C * M + (2 * C * M) ^ 2 := by positivity
  refine ⟨fun a => L1 a * Real.exp (g a - f a), fun a => (L2 a + L1 a ^ 2) * Real.exp (g a - f a),
    ⟨hK0, hd0, fun a ha haA => ?_, fun a ha haA => Real.exp_pos _, fun a ha haA => ?_, fun a ha haA => ?_⟩⟩
  · have h1 : HasDerivAt L1 (L2 a) a := (hg.d1 a ha haA).sub (hf.d1 a ha haA)
    have h2 := (hg.d0 a ha haA).sub (hf.d0 a ha haA) |>.exp
    have := h1.mul h2
    refine this.congr_deriv ?_
    simp only [hL1, Pi.sub_apply]; ring
  · have ha0 : 0 < a := by linarith
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have := hL1b a ha haA
    have hE := (Real.exp_pos (g a - f a)).le
    calc |L1 a| * Real.exp (g a - f a) ≤ 2 * C * M / a * Real.exp (g a - f a) := by gcongr
      _ ≤ (2 * C * M + (2 * C * M) ^ 2) * Real.exp (g a - f a) / a := by
          rw [← mul_div_right_comm]
          gcongr
          nlinarith only [sq_nonneg (2 * C * M)]
  · have ha0 : 0 < a := by linarith
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := hL1b a ha haA
    have h2 := hL2b a ha haA
    have hE := (Real.exp_pos (g a - f a)).le
    have h3 : |L2 a + L1 a ^ 2| ≤ (2 * C * M + (2 * C * M) ^ 2) / a ^ 2 := by
      have h4 : |L1 a| ^ 2 ≤ (2 * C * M / a) ^ 2 := by gcongr
      calc |L2 a + L1 a ^ 2| ≤ |L2 a| + |L1 a ^ 2| := abs_add_le _ _
        _ ≤ 2 * C * M / a ^ 2 + (2 * C * M) ^ 2 / a ^ 2 := by
            rw [abs_pow]; rw [div_pow] at h4; exact add_le_add h2 h4
        _ = _ := by ring
    calc |L2 a + L1 a ^ 2| * Real.exp (g a - f a) ≤ (2 * C * M + (2 * C * M) ^ 2) / a ^ 2 * Real.exp (g a - f a) := by gcongr
      _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.WOn.exp_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WOn.exp_sub

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
