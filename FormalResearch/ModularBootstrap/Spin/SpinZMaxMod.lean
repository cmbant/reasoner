module

public import Mathlib

/-!
# SPIN-Z Part L (L6): the maximum-modulus bound `eq:L-MM`

Paper: `CFT/modular_bootstrap/paper/spinning_integer_liouville.tex`, the paragraph
"A maximum-modulus bound" (display `eq:L-MM`), the last step of each circle-to-disc estimate.
`max_modulus_bound` is the unit-disc statement; `max_modulus_bound_disc` is its rescaled form on a
disc of centre `c` and radius `R > 0`, with `x = (b - c)/R`, as used on `|b - b_t| = r`.

Class: **proved, unconditional**. Relative to the paper's wording:
* `F` is required only to be differentiable on the closed disc (`DifferentiableOn ℂ F
  (closedBall 0 1)`), not holomorphic on a neighbourhood of it. The proof needs only
  `DiffContOnCl ℂ G (ball 0 1)`, which this hypothesis gives.
* `e` is any complex number with `‖e‖ = 1`. The singular point of the circle bound is `e * x = 1`;
  for the paper's `e = ±1` this is `x ≠ e`, the paper's hypothesis.
* `P` is real and the power is `Real.rpow`. The paper's `P ≥ 0` is not used: only `P ≤ m` is.
* The conclusion is pointwise on `‖x‖ ≤ θ`, which gives the paper's supremum bound.

No logarithmic mean and no nonvanishing of `F` is used.
-/

@[expose] public section

open Real Complex Set Metric

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- Elementary factor bound: `s ^ m * (1 + y⁻¹) ^ P ≤ (2 + η⁻¹) ^ m` for `0 < s ≤ 2`, `η s ≤ y`
and `P ≤ m`. -/
lemma mm_factor_bound {s y η P : ℝ} {m : ℕ} (hs : 0 < s) (hs2 : s ≤ 2) (hη : 0 < η)
    (hy : η * s ≤ y) (hm : P ≤ (m : ℝ)) :
    s ^ m * (1 + y⁻¹) ^ P ≤ (2 + η⁻¹) ^ m := by
  have ypos : 0 < y := lt_of_lt_of_le (mul_pos hη hs) hy
  have hinv : 0 ≤ y⁻¹ := inv_nonneg.2 ypos.le
  have hbase : 1 ≤ 1 + y⁻¹ := by linarith
  have hP : (1 + y⁻¹) ^ P ≤ (1 + y⁻¹) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hbase hm
  have hsy : s * y⁻¹ ≤ η⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ ypos]
    calc s = η⁻¹ * (η * s) := by rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]
      _ ≤ η⁻¹ * y := mul_le_mul_of_nonneg_left hy (inv_nonneg.2 hη.le)
  have hsb : s * (1 + y⁻¹) ≤ 2 + η⁻¹ := by
    calc s * (1 + y⁻¹) = s + s * y⁻¹ := by ring
      _ ≤ 2 + η⁻¹ := by linarith
  calc s ^ m * (1 + y⁻¹) ^ P ≤ s ^ m * (1 + y⁻¹) ^ m :=
        mul_le_mul_of_nonneg_left hP (pow_nonneg hs.le m)
    _ = (s * (1 + y⁻¹)) ^ m := by rw [mul_pow]
    _ ≤ (2 + η⁻¹) ^ m := pow_le_pow_left₀ (mul_nonneg hs.le (by linarith)) hsb m

/-- **`eq:L-MM`, the maximum-modulus bound on the unit disc.** Let `F` be differentiable on the
closed unit disc, `‖e‖ = 1`, `B, D ≥ 0`, `η > 0`, `U ∈ ℝ`, `P ∈ ℝ`, and `m : ℕ` with
`max 1 P ≤ m`. Let `y : ℂ → ℝ` satisfy, for every `x` with `‖x‖ = 1` and `e * x ≠ 1`,
`η ‖1 - e x‖ ≤ y x` and `‖F x‖ ≤ B (1 + (y x)⁻¹)^P exp(U - D y x)`. Then for `0 < θ < 1` and
every `x` with `‖x‖ ≤ θ`,
`‖F x‖ ≤ B ((2 + η⁻¹)/(1 - θ))^m exp(U - D η (1 - θ))`.

Proof: `G x = (1 - e x)^m exp(D η (1 - e x)) F x` vanishes at the singular point, is bounded by
`B (2 + η⁻¹)^m e^U` on the circle, hence on the closed disc by the maximum principle; on
`‖x‖ ≤ θ` the two factors `|1 - e x|^m` and `exp(D η Re(1 - e x))` are bounded below. -/
theorem max_modulus_bound {F : ℂ → ℂ} {e : ℂ} {B D P η U : ℝ} {y : ℂ → ℝ} {m : ℕ}
    (he : ‖e‖ = 1) (hF : DifferentiableOn ℂ F (closedBall 0 1))
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hη : 0 < η) (hm : max 1 P ≤ (m : ℝ))
    (hbd : ∀ x : ℂ, ‖x‖ = 1 → e * x ≠ 1 →
      η * ‖1 - e * x‖ ≤ y x ∧
        ‖F x‖ ≤ B * (1 + (y x)⁻¹) ^ P * Real.exp (U - D * y x))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ x : ℂ, ‖x‖ ≤ θ →
      ‖F x‖ ≤ B * ((2 + η⁻¹) / (1 - θ)) ^ m * Real.exp (U - D * η * (1 - θ)) := by
  have hm1 : 1 ≤ m := by exact_mod_cast (le_max_left 1 P).trans hm
  have hPm : P ≤ (m : ℝ) := (le_max_right 1 P).trans hm
  have hc : 0 ≤ 2 + η⁻¹ := by have := inv_nonneg.2 hη.le; linarith
  -- the auxiliary function `G`, holomorphic on the closed disc
  obtain ⟨G, hGdef⟩ : ∃ G : ℂ → ℂ, G = fun z =>
      (1 - e * z) ^ m * Complex.exp (((D * η : ℝ) : ℂ) * (1 - e * z)) * F z := ⟨_, rfl⟩
  have hGz : ∀ z, G z =
      (1 - e * z) ^ m * Complex.exp (((D * η : ℝ) : ℂ) * (1 - e * z)) * F z :=
    fun z => by rw [hGdef]
  have hG : DifferentiableOn ℂ G (closedBall 0 1) := by
    rw [hGdef]; fun_prop
  have hdiff : DiffContOnCl ℂ G (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hG
  -- the bound on the circle (the singular point `e * z = 1` is a zero of `G`)
  have hsph : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖G z‖ ≤ B * (2 + η⁻¹) ^ m * Real.exp U := by
    intro z hz
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hz
    have hM0 : 0 ≤ B * (2 + η⁻¹) ^ m * Real.exp U :=
      mul_nonneg (mul_nonneg hB (pow_nonneg hc m)) (Real.exp_pos U).le
    by_cases hez : e * z = 1
    · have h0 : (1 - e * z) ^ m = 0 := by rw [hez, sub_self, zero_pow (by omega)]
      rw [hGz, h0, zero_mul, zero_mul, norm_zero]
      exact hM0
    · have hs : 0 < ‖1 - e * z‖ := norm_pos_iff.2 (sub_ne_zero.2 (fun h => hez h.symm))
      obtain ⟨hy, hFz⟩ := hbd z hz hez
      have hs2 : ‖1 - e * z‖ ≤ 2 := by
        calc ‖1 - e * z‖ ≤ ‖(1 : ℂ)‖ + ‖e * z‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_mul, he, hz, norm_one]; norm_num
      have hexpb : D * η * (1 - e * z).re ≤ D * y z := by
        calc D * η * (1 - e * z).re ≤ D * η * ‖1 - e * z‖ :=
              mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (mul_nonneg hD hη.le)
          _ = D * (η * ‖1 - e * z‖) := by ring
          _ ≤ D * y z := mul_le_mul_of_nonneg_left hy hD
      have hnorm : ‖G z‖ = ‖1 - e * z‖ ^ m * Real.exp (D * η * (1 - e * z).re) * ‖F z‖ := by
        rw [hGz, norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.re_ofReal_mul]
      have hsum : Real.exp (D * y z) * Real.exp (U - D * y z) = Real.exp U := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hnorm]
      calc ‖1 - e * z‖ ^ m * Real.exp (D * η * (1 - e * z).re) * ‖F z‖
          ≤ ‖1 - e * z‖ ^ m * Real.exp (D * y z) *
              (B * (1 + (y z)⁻¹) ^ P * Real.exp (U - D * y z)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexpb)
              (pow_nonneg hs.le m)) hFz (norm_nonneg _)
              (mul_nonneg (pow_nonneg hs.le m) (Real.exp_pos _).le)
        _ = B * (‖1 - e * z‖ ^ m * (1 + (y z)⁻¹) ^ P) *
              (Real.exp (D * y z) * Real.exp (U - D * y z)) := by ring
        _ = B * (‖1 - e * z‖ ^ m * (1 + (y z)⁻¹) ^ P) * Real.exp U := by rw [hsum]
        _ ≤ B * (2 + η⁻¹) ^ m * Real.exp U := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos U).le
            exact mul_le_mul_of_nonneg_left (mm_factor_bound hs hs2 hη hy hPm) hB
  -- maximum principle on the closed disc
  have hGbd : ∀ x : ℂ, ‖x‖ ≤ θ → ‖G x‖ ≤ B * (2 + η⁻¹) ^ m * Real.exp U := by
    intro x hx
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1)
      isBounded_ball hdiff hsph ?_
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact mem_closedBall_zero_iff.2 (hx.trans hθ1.le)
  -- on `‖x‖ ≤ θ`, the factor `(1 - e x)^m exp(D η Re(1 - e x))` is bounded below
  intro x hx
  have ha : 0 < 1 - θ := by linarith
  have hnx : ‖e * x‖ = ‖x‖ := by rw [norm_mul, he, one_mul]
  have hlow1 : 1 - θ ≤ ‖1 - e * x‖ := by
    have := norm_sub_norm_le (1 : ℂ) (e * x)
    rw [norm_one, hnx] at this
    linarith
  have hlow2 : 1 - θ ≤ (1 - e * x).re := by
    have := Complex.re_le_norm (e * x)
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hnG : ‖G x‖ = ‖1 - e * x‖ ^ m * Real.exp (D * η * (1 - e * x).re) * ‖F x‖ := by
    rw [hGz, norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.re_ofReal_mul]
  have hlowG : (1 - θ) ^ m * Real.exp (D * η * (1 - θ)) * ‖F x‖ ≤ ‖G x‖ := by
    rw [hnG]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine mul_le_mul (pow_le_pow_left₀ ha.le hlow1 m) ?_ (Real.exp_pos _).le
      (pow_nonneg (norm_nonneg _) m)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlow2 (mul_nonneg hD hη.le))
  have hK : 0 < (1 - θ) ^ m * Real.exp (D * η * (1 - θ)) :=
    mul_pos (pow_pos ha m) (Real.exp_pos _)
  have hTeq : (1 - θ) ^ m * Real.exp (D * η * (1 - θ)) *
      (B * ((2 + η⁻¹) / (1 - θ)) ^ m * Real.exp (U - D * η * (1 - θ)))
      = B * (2 + η⁻¹) ^ m * Real.exp U := by
    have hdiv : ((2 + η⁻¹) / (1 - θ)) ^ m * (1 - θ) ^ m = (2 + η⁻¹) ^ m := by
      rw [← mul_pow, div_mul_cancel₀ _ ha.ne']
    have hexp : Real.exp (D * η * (1 - θ)) * Real.exp (U - D * η * (1 - θ)) = Real.exp U := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 - θ) ^ m * Real.exp (D * η * (1 - θ)) *
          (B * ((2 + η⁻¹) / (1 - θ)) ^ m * Real.exp (U - D * η * (1 - θ)))
        = B * (((2 + η⁻¹) / (1 - θ)) ^ m * (1 - θ) ^ m) *
            (Real.exp (D * η * (1 - θ)) * Real.exp (U - D * η * (1 - θ))) := by ring
      _ = B * (2 + η⁻¹) ^ m * Real.exp U := by rw [hdiv, hexp]
  refine le_of_mul_le_mul_left ?_ hK
  rw [hTeq]
  exact hlowG.trans (hGbd x hx)

/-- **`eq:L-MM` on a disc** (the rescaled form, `x = (b - c)/R`). Let `f` be differentiable on
the closed disc `closedBall c R` with `R > 0`, and let `y : ℂ → ℝ` satisfy, for every `b` with
`‖b - c‖ = R` and `e * ((b - c)/R) ≠ 1`, `η ‖1 - e (b - c)/R‖ ≤ y b` and
`‖f b‖ ≤ B (1 + (y b)⁻¹)^P exp(U - D y b)`. Then for `0 < θ < 1` and every `b` with
`‖b - c‖ ≤ θ R`, `‖f b‖ ≤ B ((2 + η⁻¹)/(1 - θ))^m exp(U - D η (1 - θ))`. -/
theorem max_modulus_bound_disc {f : ℂ → ℂ} {c e : ℂ} {R B D P η U : ℝ} {y : ℂ → ℝ} {m : ℕ}
    (hR : 0 < R) (he : ‖e‖ = 1) (hf : DifferentiableOn ℂ f (closedBall c R))
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hη : 0 < η) (hm : max 1 P ≤ (m : ℝ))
    (hbd : ∀ b : ℂ, ‖b - c‖ = R → e * ((b - c) / R) ≠ 1 →
      η * ‖1 - e * ((b - c) / R)‖ ≤ y b ∧
        ‖f b‖ ≤ B * (1 + (y b)⁻¹) ^ P * Real.exp (U - D * y b))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ b : ℂ, ‖b - c‖ ≤ θ * R →
      ‖f b‖ ≤ B * ((2 + η⁻¹) / (1 - θ)) ^ m * Real.exp (U - D * η * (1 - θ)) := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hmaps : MapsTo (fun x : ℂ => c + (R : ℂ) * x) (closedBall 0 1) (closedBall c R) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hRn]
    exact mul_le_of_le_one_right hR.le hx
  have hF : DifferentiableOn ℂ (fun x : ℂ => f (c + (R : ℂ) * x)) (closedBall 0 1) :=
    hf.comp (by fun_prop) hmaps
  have hbd' : ∀ x : ℂ, ‖x‖ = 1 → e * x ≠ 1 →
      η * ‖1 - e * x‖ ≤ y (c + (R : ℂ) * x) ∧
        ‖f (c + (R : ℂ) * x)‖ ≤
          B * (1 + (y (c + (R : ℂ) * x))⁻¹) ^ P * Real.exp (U - D * y (c + (R : ℂ) * x)) := by
    intro x hx1 hex
    have hnb : ‖c + (R : ℂ) * x - c‖ = R := by
      rw [add_sub_cancel_left, norm_mul, hRn, hx1, mul_one]
    have hdiv : (c + (R : ℂ) * x - c) / R = x := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hRc]
    have h := hbd (c + (R : ℂ) * x) hnb (by rw [hdiv]; exact hex)
    rw [hdiv] at h
    exact h
  intro b hb
  have hbR : ‖b - c‖ / R ≤ θ := (div_le_iff₀ hR).2 hb
  have key := max_modulus_bound (F := fun x : ℂ => f (c + (R : ℂ) * x))
    (y := fun x : ℂ => y (c + (R : ℂ) * x)) he hF hB hD hη hm hbd' hθ0 hθ1 ((b - c) / R)
    (by rw [norm_div, hRn]; exact hbR)
  have hb' : c + (R : ℂ) * ((b - c) / R) = b := by
    field_simp
    ring
  simpa only [hb'] using key

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.max_modulus_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms max_modulus_bound

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.max_modulus_bound_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms max_modulus_bound_disc

end FormalResearch.ModularBootstrap.Spin.SpinZ
