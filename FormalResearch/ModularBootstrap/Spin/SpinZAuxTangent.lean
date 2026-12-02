module

public import FormalResearch.ModularBootstrap.Spin.SpinZEnclosures

/-!
# SPIN-Z: the slit-edge lower bound and tangent-line estimate of the auxiliary measure (`eq:K-aux1`)

Paper II `spinning_integer_exact_slope.tex`, Section K ("Auxiliary measure").  With
`sinh(pi x(v)) = sqrt((A + v^2)/(1 - v^2))`, `A = sinh^2(pi b)` (`slitX`, `eq:K2`):

* `slitX_sub_ge`: `x(v) - b >= -log(1 - v^2)/(2 pi) >= v^2/(2 pi)` (`0 <= b`, `0 <= v < 1`).  The paper
  differentiates `eq:K2`; here the identity `cosh(pi x) = cosh(pi b)/sqrt(1 - v^2)` gives it directly.
* `aux_tangent_bound`: `4 pi (x + sqrt(x^2 + Delta)) >= d_0(b) + d_2(b) v^2` whenever
  `l_- <= sqrt(b^2 + Delta) <= l_+` (`eq:K-aux1`): the supporting tangent of the convex
  increasing `x + sqrt(x^2 + Delta)` at `b`, via Cauchy-Schwarz.
-/

@[expose] public section

open Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `cosh(pi x(v; sinh^2 pi b)) = cosh(pi b)/sqrt(1 - v^2)`. -/
lemma cosh_slitX_sq {b v : ℝ} (hv : v ^ 2 < 1) :
    Real.cosh (π * slitX (Real.sinh (π * b) ^ 2) v) ^ 2 =
      Real.cosh (π * b) ^ 2 / (1 - v ^ 2) := by
  have h1 : 0 < 1 - v ^ 2 := by linarith
  unfold slitX
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cosh_sq, Real.sinh_arsinh,
    Real.sq_sqrt (by positivity)]
  have : Real.sinh (π * b) ^ 2 = Real.cosh (π * b) ^ 2 - 1 := by rw [Real.cosh_sq]; ring
  rw [this]
  field_simp
  ring

/-- `x(v) - b >= -log(1 - v^2)/(2 pi)` on the slit edge (`b >= 0`, `0 <= v < 1`). -/
theorem slitX_sub_ge_log {b v : ℝ} (hb : 0 ≤ b) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    -Real.log (1 - v ^ 2) / (2 * π) ≤ slitX (Real.sinh (π * b) ^ 2) v - b := by
  have hv : v ^ 2 < 1 := by nlinarith
  have h1 : 0 < 1 - v ^ 2 := by linarith
  set X := π * slitX (Real.sinh (π * b) ^ 2) v with hX
  set B := π * b with hB
  have hX0 : 0 ≤ X := by
    have : 0 ≤ slitX (Real.sinh (π * b) ^ 2) v := by
      unfold slitX
      exact div_nonneg (Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg _)) Real.pi_pos.le
    positivity
  have hB0 : 0 ≤ B := by positivity
  set L := -Real.log (1 - v ^ 2) / 2 with hL
  have hexpL : Real.exp L = 1 / Real.sqrt (1 - v ^ 2) := by
    rw [hL, show -Real.log (1 - v ^ 2) / 2 = -(Real.log (1 - v ^ 2) / 2) by ring,
      Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h1, mul_comm, one_div]
    congr 2; ring_nf
  have hL0 : 0 ≤ L := by
    have := Real.log_nonpos h1.le (by nlinarith)
    rw [hL]; linarith
  set s := Real.sqrt (1 - v ^ 2) with hs
  have hspos : 0 < s := Real.sqrt_pos.2 h1
  have hs2 : s ^ 2 = 1 - v ^ 2 := Real.sq_sqrt h1.le
  have hs1 : s ≤ 1 := by nlinarith
  -- cosh X = cosh B / s
  have hcX : Real.cosh X ^ 2 = Real.cosh B ^ 2 / s ^ 2 := by
    rw [hs2]; exact cosh_slitX_sq hv
  have hcX' : Real.cosh X = Real.cosh B / s := by
    have h0 : 0 ≤ Real.cosh B / s := by have := Real.cosh_pos B; positivity
    have := (sq_eq_sq₀ (Real.cosh_pos X).le h0).1 (by rw [hcX, div_pow])
    exact this
  -- cosh (B + L) ≤ cosh X
  have hle : Real.cosh (B + L) ≤ Real.cosh X := by
    have hp1 : 1 ≤ Real.exp L := Real.one_le_exp hL0
    have hu : 0 < Real.exp B := Real.exp_pos B
    have hexpB : Real.cosh B = (Real.exp B + (Real.exp B)⁻¹) / 2 := by
      rw [Real.cosh_eq, Real.exp_neg]
    have hcb : Real.cosh (B + L) = (Real.exp B * Real.exp L + (Real.exp B * Real.exp L)⁻¹) / 2 := by
      rw [Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg, mul_inv]
    have hs' : s = (Real.exp L)⁻¹ := by rw [hexpL]; simp
    rw [hcX', hcb, hexpB, hs']
    set u := Real.exp B
    set p := Real.exp L
    have hp0 : 0 < p := by linarith
    rw [div_inv_eq_mul]
    have key : u * p + (u * p)⁻¹ ≤ (u + u⁻¹) * p := by
      have : (u + u⁻¹) * p - (u * p + (u * p)⁻¹) = (p ^ 2 - 1) / (u * p) := by
        field_simp; ring
      have h2 : 0 ≤ (p ^ 2 - 1) / (u * p) := div_nonneg (by nlinarith) (by positivity)
      linarith
    linarith
  have hmono : B + L ≤ X := by
    by_contra h
    have h' := not_le.mp h
    have : Real.cosh X < Real.cosh (B + L) :=
      Real.cosh_lt_cosh.2 (by rw [abs_of_nonneg hX0, abs_of_nonneg (by linarith)]; exact h')
    linarith
  rw [hL] at hmono
  have h2π : 0 < 2 * π := by positivity
  rw [div_le_iff₀ h2π]
  have : slitX (Real.sinh (π * b) ^ 2) v * π = X := by rw [hX, mul_comm]
  nlinarith [Real.pi_pos]

/-- `x(v) - b >= v^2/(2 pi)` (`b >= 0`, `0 <= v < 1`). -/
theorem slitX_sub_ge {b v : ℝ} (hb : 0 ≤ b) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    v ^ 2 / (2 * π) ≤ slitX (Real.sinh (π * b) ^ 2) v - b := by
  refine le_trans ?_ (slitX_sub_ge_log hb hv0 hv1)
  have h1 : 0 < 1 - v ^ 2 := by nlinarith
  have := Real.log_le_sub_one_of_pos h1
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

/-- Supporting tangent of `x + sqrt(x^2 + Delta)` at `b`: for `x >= b >= 0`, `Delta >= 0`,
`sqrt(b^2 + Delta) <= lp`: `sqrt(b^2 + Delta) + (b/lp)(x - b) <= sqrt(x^2 + Delta)`. -/
lemma sqrt_tangent {b x Δ lp : ℝ} (hb : 0 ≤ b) (hΔ : 0 ≤ Δ) (hbx : b ≤ x)
    (hlp : √(b ^ 2 + Δ) ≤ lp) :
    √(b ^ 2 + Δ) + b / lp * (x - b) ≤ √(x ^ 2 + Δ) := by
  set r := √(b ^ 2 + Δ) with hr
  have hx : 0 ≤ x - b := by linarith
  rcases (Real.sqrt_nonneg (b ^ 2 + Δ)).eq_or_lt with h0 | hpos
  · have hb0 : b = 0 := by
      have : b ^ 2 + Δ = 0 := by
        have := (Real.sqrt_eq_zero (by positivity)).1 h0.symm
        exact this
      nlinarith [sq_nonneg b]
    have hr0 : r = 0 := h0.symm
    rw [hr0, hb0]; simp [Real.sqrt_nonneg]
  · have hlp0 : 0 < lp := lt_of_lt_of_le hpos hlp
    have hbl : b / lp ≤ b / r := div_le_div_of_nonneg_left hb hpos hlp
    have h1 : b / lp * (x - b) ≤ b / r * (x - b) := mul_le_mul_of_nonneg_right hbl hx
    have hr2 : r ^ 2 = b ^ 2 + Δ := Real.sq_sqrt (by positivity)
    have h2 : r + b / r * (x - b) ≤ √(x ^ 2 + Δ) := by
      have hcs : b * x + Δ ≤ r * √(x ^ 2 + Δ) := by
        rw [hr, ← Real.sqrt_mul (by positivity)]
        refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
        nlinarith [sq_nonneg (x - b), hΔ]
      have : r + b / r * (x - b) = (r ^ 2 + b * (x - b)) / r := by field_simp
      rw [this, div_le_iff₀ hpos]
      nlinarith
    linarith

/-- `eq:K-aux1`: `4 pi (x(v) + sqrt(x(v)^2 + Delta)) >= d_0(b) + d_2(b) v^2`, with
`d_0 = 4 pi (b + lm)`, `d_2 = 2 (1 + b/lp)`, whenever `lm <= sqrt(b^2 + Delta)` and (`b = 0` or `sqrt(b^2 + Delta) <= lp`). -/
theorem aux_tangent_bound {b v Δ lm lp : ℝ} (hb : 0 ≤ b) (hΔ : 0 ≤ Δ) (hv0 : 0 ≤ v) (hv1 : v < 1)
    (hlm : lm ≤ √(b ^ 2 + Δ)) (hlp : b = 0 ∨ √(b ^ 2 + Δ) ≤ lp) :
    4 * π * (b + lm) + 2 * (1 + b / lp) * v ^ 2 ≤
      4 * π * (slitX (Real.sinh (π * b) ^ 2) v +
        √(slitX (Real.sinh (π * b) ^ 2) v ^ 2 + Δ)) := by
  set x := slitX (Real.sinh (π * b) ^ 2) v with hx
  have hge := slitX_sub_ge hb hv0 hv1
  have hbx : b ≤ x := by
    have : 0 ≤ v ^ 2 / (2 * π) := by positivity
    linarith
  have ht : √(b ^ 2 + Δ) + b / lp * (x - b) ≤ √(x ^ 2 + Δ) := by
    rcases hlp with hb0 | hlp
    · subst hb0
      simpa using sqrt_tangent (lp := √(0 ^ 2 + Δ)) hb hΔ hbx le_rfl
    · exact sqrt_tangent hb hΔ hbx hlp
  have hb0 : 0 ≤ b / lp := by
    rcases hlp with hb0 | hlp
    · simp [hb0]
    · exact div_nonneg hb (le_trans (Real.sqrt_nonneg _) hlp)
  have h2 : b / lp * (v ^ 2 / (2 * π)) ≤ b / lp * (x - b) := mul_le_mul_of_nonneg_left hge hb0
  have hπ := Real.pi_pos
  have h3 : 2 * (1 + b / lp) * v ^ 2 = 4 * π * ((v ^ 2 / (2 * π)) + b / lp * (v ^ 2 / (2 * π))) := by
    field_simp
    ring
  have h4 : v ^ 2 / (2 * π) ≤ x - b := hge
  rw [h3]
  have hin : (b + lm) + (v ^ 2 / (2 * π) + b / lp * (v ^ 2 / (2 * π))) ≤
      x + √(x ^ 2 + Δ) := by linarith
  have := mul_le_mul_of_nonneg_left hin (by positivity : (0:ℝ) ≤ 4 * π)
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.aux_tangent_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aux_tangent_bound

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.slitX_sub_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slitX_sub_ge

end FormalResearch.ModularBootstrap.Spin.SpinZ
