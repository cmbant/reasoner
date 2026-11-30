module

public import Mathlib

/-!
# A one-sided Duhamel comparison

For `E' + X E = S` with `S ≤ a₀ + a₁ u + a₂ u²` (`a₁, a₂ ≥ 0`, `X > 0`) one has
`E ≤ b`, `b(u) = e^{-uX} E(0) + a₀ (1 - e^{-uX})/X + (a₁ u + a₂ u²)/X`, and then, for `G' = c E` (`c ≥ 0`), `G(0) = 0`,
`G(τ) ≤ c (E(0) (1 - e^{-τX})/X + a₀ (τ - (1 - e^{-τX})/X)/X + (a₁ τ²/2 + a₂ τ³/3)/X)`.
Both steps are monotonicity of an explicit function (`e^{uX}(E - b)`, resp. `G - c B`), so no integration is needed.
-/

@[expose] public section

open Set

namespace FormalResearch.ModularBootstrap.FiveTerm

/-- A function continuous on `[0, τ]` and differentiable with derivative `≤ 0` inside is antitone. -/
private lemma antitoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {τ : ℝ}
    (hf : ∀ u ∈ Icc 0 τ, HasDerivAt f (f' u) u) (hf' : ∀ u ∈ Ioo 0 τ, f' u ≤ 0) :
    AntitoneOn f (Icc 0 τ) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
    (fun u hu => (hf u hu).continuousAt.continuousWithinAt) ?_ ?_
  · intro u hu
    rw [interior_Icc] at hu
    exact (hf u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hf u (Ioo_subset_Icc_self hu)).deriv]
    exact hf' u hu

theorem duhamel_upper {E E' S G : ℝ → ℝ} {X a0 a1 a2 c τ : ℝ} (hX : 0 < X) (ha1 : 0 ≤ a1)
    (ha2 : 0 ≤ a2) (hc : 0 ≤ c) (hτ : 0 ≤ τ)
    (hE : ∀ u ∈ Icc 0 τ, HasDerivAt E (E' u) u)
    (hode : ∀ u ∈ Icc 0 τ, E' u + X * E u = S u)
    (hS : ∀ u ∈ Ioo 0 τ, S u ≤ a0 + a1 * u + a2 * u ^ 2)
    (hG : ∀ u ∈ Icc 0 τ, HasDerivAt G (c * E u) u) (hG0 : G 0 = 0) :
    G τ ≤ c * (E 0 * ((1 - Real.exp (-(τ * X))) / X) +
      a0 * ((τ - (1 - Real.exp (-(τ * X))) / X) / X) + (a1 * τ ^ 2 / 2 + a2 * τ ^ 3 / 3) / X) := by
  -- the supersolution `b` and its primitive `B`
  let b : ℝ → ℝ := fun u => Real.exp (-(u * X)) * E 0 + a0 * ((1 - Real.exp (-(u * X))) / X) +
    (a1 * u + a2 * u ^ 2) / X
  let b' : ℝ → ℝ := fun u => -(X * Real.exp (-(u * X))) * E 0 + a0 * Real.exp (-(u * X)) +
    (a1 + 2 * a2 * u) / X
  have hexp : ∀ u : ℝ, HasDerivAt (fun u => Real.exp (-(u * X))) (-(X * Real.exp (-(u * X)))) u := by
    intro u
    have h := (((hasDerivAt_id' u).mul_const X).neg).exp
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hb : ∀ u, HasDerivAt b (b' u) u := by
    intro u
    have h1 := (hexp u).mul_const (E 0)
    have h2 := ((((hexp u).const_sub 1).div_const X).const_mul a0)
    have h3 := ((((hasDerivAt_id' u).const_mul a1).add ((hasDerivAt_pow 2 u).const_mul a2)).div_const X)
    have h := (h1.add h2).add h3
    refine HasDerivAt.congr_deriv (f := b) h ?_
    simp only [b']
    field_simp
    ring
  -- step 1: `E ≤ b` on `[0, τ]`
  have hφ : AntitoneOn (fun u => Real.exp (u * X) * (E u - b u)) (Icc 0 τ) := by
    refine antitoneOn_Icc_of_hasDerivAt (f' := fun u => Real.exp (u * X) * ((E' u - b' u) + X * (E u - b u)))
      (fun u hu => ?_) (fun u hu => ?_)
    · have he : HasDerivAt (fun u => Real.exp (u * X)) (Real.exp (u * X) * X) u := by
        have h := ((hasDerivAt_id' u).mul_const X).exp
        refine h.congr_deriv ?_
        ring
      have h := he.mul ((hE u hu).sub (hb u))
      refine h.congr_deriv ?_
      simp only [Pi.sub_apply]
      ring
    · have hu' : u ∈ Icc 0 τ := Ioo_subset_Icc_self hu
      have hSu := hS u hu
      have hodeu := hode u hu'
      have hbb : b' u + X * b u = a0 + (a1 + 2 * a2 * u) / X + a1 * u + a2 * u ^ 2 := by
        simp only [b, b']
        field_simp
        ring
      have hpos : 0 ≤ (a1 + 2 * a2 * u) / X := by
        have : 0 ≤ u := hu.1.le
        positivity
      have : (E' u - b' u) + X * (E u - b u) ≤ 0 := by
        nlinarith only [hSu, hodeu, hbb, hpos]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le this
  have hEb : ∀ u ∈ Icc 0 τ, E u ≤ b u := by
    intro u hu
    have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ⟩
    have := hφ h0 hu hu.1
    have hb0 : b 0 = E 0 := by simp [b]
    simp only [zero_mul, Real.exp_zero, hb0, sub_self, mul_zero] at this
    have hpos := Real.exp_pos (u * X)
    by_contra hcon
    replace hcon := not_le.mp hcon
    have := mul_pos hpos (sub_pos.mpr hcon)
    linarith only [this, ‹Real.exp (u * X) * (E u - b u) ≤ 0›]
  -- step 2: integrate
  let B : ℝ → ℝ := fun u => E 0 * ((1 - Real.exp (-(u * X))) / X) +
    a0 * ((u - (1 - Real.exp (-(u * X))) / X) / X) + (a1 * u ^ 2 / 2 + a2 * u ^ 3 / 3) / X
  have hB : ∀ u, HasDerivAt B (b u) u := by
    intro u
    have h1 := (((hexp u).const_sub 1).div_const X).const_mul (E 0)
    have h2 := (((hasDerivAt_id' u).sub (((hexp u).const_sub 1).div_const X)).div_const X).const_mul a0
    have h3 := ((((hasDerivAt_pow 2 u).const_mul a1).div_const 2).add
      (((hasDerivAt_pow 3 u).const_mul a2).div_const 3)).div_const X
    have h := (h1.add h2).add h3
    refine HasDerivAt.congr_deriv (f := B) h ?_
    simp only [b]
    field_simp
    ring
  have hΓ : AntitoneOn (fun u => G u - c * B u) (Icc 0 τ) := by
    refine antitoneOn_Icc_of_hasDerivAt (f' := fun u => c * (E u - b u)) (fun u hu => ?_) (fun u hu => ?_)
    · exact (hG u hu).sub ((hB u).const_mul c) |>.congr_deriv (by ring)
    · have := hEb u (Ioo_subset_Icc_self hu)
      nlinarith only [this, hc]
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ⟩
  have := hΓ h0 ⟨hτ, le_rfl⟩ hτ
  have hB0 : B 0 = 0 := by simp [B]
  simp only [hG0, hB0, mul_zero, sub_zero] at this
  simp only [B] at this
  linarith only [this]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.duhamel_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms duhamel_upper

end FormalResearch.ModularBootstrap.FiveTerm
