module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import FormalResearch.ModularBootstrap.Spin.Defs
public import FormalResearch.ModularBootstrap.Spin.SpinZNarainMeasure

/-!
# SPIN-Z Part A: the joint crossing identity for the Narain measure (real temperatures)

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L2`(3) ("Narain shortcut"): for real
`β_L, β_R > 0`, `∫ X_{β_L, β_R} dB = 0` (`spinThermalX`), proved directly by Poisson summation, with no
modular forms on `ℍ`.

* `gauss_poisson`: `∑_n e^{-π a n² + 2π t n} = a^{-1/2} e^{π t²/a} ∑_k e^{-π k²/a - 2π i k t/a}` for `a > 0`,
  `t ∈ ℂ` (Mathlib's `jacobiTheta₂_functional_equation` at `z = -i t`, `τ = i a`).
* `theta2_inversion`: `∑_{ℤ²} e^{-π Q(n)} = (det Q)^{-1/2} ∑_{ℤ²} e^{-π Q^{-1}(n)}` for `Q = [[a, b], [b, c]]`
  positive definite (inner Poisson sum with a complex linear term, outer with its modulation phase).
* **`narain_theta_inversion`** (fixed `R > 0`): with `Q = Lᵀ diag(β_L, β_R) L`, `L(m,w) = (m/R + wR/2, m/R - wR/2)`
  (`narTL = L₁²/2`, `narTR = L₂²/2`): `det Q = β_L β_R` and `Q^{-1}` is `Q(β_L^{-1}, β_R^{-1})` with the
  lattice indices swapped, giving
  `∑ e^{-2π(β_L t_L + β_R t_R)} = (β_L β_R)^{-1/2} ∑ e^{-2π(t_L/β_L + t_R/β_R)}`.
* `narain_theta_le`: `Θ_R(β_L, β_R) ≤ (1 + 1/min β) Θ_R(1)` (diagonal inversion at `min β`, monotonicity),
  hence by `lintegral_W_gSing_lt_top` (via `CSingE_lt_top`) `lintegral_narainB_two_temp`: the `B`-integrals
  are finite and related by `(β_L β_R)^{1/2}`.
* **`narain_crossing`**: `X_{β_L, β_R}` is `B`-integrable and `∫ X dB = 0`.
-/

@[expose] public section

open scoped Real
open Complex MeasureTheory Set

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- One-dimensional Gaussian Poisson summation with a complex linear term (Jacobi theta functional
equation at `z = -i t`, `τ = i a`). -/
theorem gauss_poisson (a : ℝ) (ha : 0 < a) (t : ℂ) :
    ∑' n : ℤ, cexp (-(π * a * (n : ℂ) ^ 2) + 2 * π * t * n) =
      ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * cexp (π * t ^ 2 / a) *
        ∑' k : ℤ, cexp (-(π * (k : ℂ) ^ 2 / a) - 2 * π * I * k * t / a) := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h1 := jacobiTheta₂_functional_equation (-I * t) (I * a)
  have e1 : (-I * (I * (a : ℂ))) = (a : ℂ) := by
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have e2 : (1 : ℂ) / (-I * (I * (a : ℂ))) ^ (1 / 2 : ℂ) = ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [e1, Complex.ofReal_cpow ha.le]
    rw [one_div, ← Complex.cpow_neg]
    push_cast; norm_num
  have e3 : -(π : ℂ) * I * (-I * t) ^ 2 / (I * a) = π * t ^ 2 / a := by
    field_simp
    ring_nf
    rw [I_sq]; ring
  have e4 : -I * t / (I * (a : ℂ)) = -t / a := by
    field_simp
  have e5 : -1 / (I * (a : ℂ)) = I / a := by
    field_simp
    ring_nf
    rw [I_sq]
  rw [e2, e3, e4, e5] at h1
  unfold jacobiTheta₂ jacobiTheta₂_term at h1
  have hL : ∀ n : ℤ, cexp (2 * π * I * n * (-I * t) + π * I * n ^ 2 * (I * a)) =
      cexp (-(π * a * (n : ℂ) ^ 2) + 2 * π * t * n) := fun n => by
    congr 1; ring_nf; rw [I_sq]; ring
  have hR : ∀ k : ℤ, cexp (2 * π * I * k * (-t / a) + π * I * k ^ 2 * (I / a)) =
      cexp (-(π * (k : ℂ) ^ 2 / a) - 2 * π * I * k * t / a) := fun k => by
    congr 1; field_simp; ring_nf; rw [I_sq]; ring
  simp only [hL, hR] at h1
  exact h1

/-- One-dimensional real Gaussian summability. -/
lemma summable_gauss1 (a : ℝ) (ha : 0 < a) : Summable (fun n : ℤ => Real.exp (-(π * a * (n : ℝ) ^ 2))) := by
  have h := ((summable_jacobiTheta₂_term_iff 0 (I * a)).mpr (by simpa using ha)).norm
  refine h.congr (fun n => ?_)
  rw [norm_jacobiTheta₂_term]
  simp only [Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
    Complex.zero_im, Complex.mul_im]
  congr 1
  simp; ring

/-- Two-dimensional positive-definite real Gaussian summability on `ℤ²`. -/
lemma summable_gauss2 (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) (hD : 0 < a * c - b ^ 2) :
    Summable (fun p : ℤ × ℤ =>
      Real.exp (-(π * (a * (p.1 : ℝ) ^ 2 + 2 * b * p.1 * p.2 + c * (p.2 : ℝ) ^ 2)))) := by
  set ε := (a * c - b ^ 2) / (a + c) with hε
  have hac : 0 < a + c := by linarith
  have hε0 : 0 < ε := div_pos hD hac
  have hεac : ε * (a + c) = a * c - b ^ 2 := by rw [hε]; field_simp
  have hs := summable_gauss1 ε hε0
  have hprod := hs.mul_of_nonneg hs (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_) hprod
  show Real.exp _ ≤ Real.exp _ * Real.exp _
  rw [← Real.exp_add, Real.exp_le_exp]
  set x : ℝ := (p.1 : ℝ)
  set y : ℝ := (p.2 : ℝ)
  have key : ε * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
    have h1 : 0 < a - ε := by
      by_contra hneg
      have : (a - ε) * (a + c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hac.le
      nlinarith only [this, hεac, sq_nonneg b, ha]
    have h2 : (a - ε) * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2 - ε * (x ^ 2 + y ^ 2)) =
        ((a - ε) * x + b * y) ^ 2 + ε ^ 2 * y ^ 2 := by
      linear_combination (-(y ^ 2)) * hεac
    have h3 : 0 ≤ (a - ε) * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2 - ε * (x ^ 2 + y ^ 2)) := by
      rw [h2]; positivity
    have := nonneg_of_mul_nonneg_right h3 h1
    linarith
  nlinarith only [key, Real.pi_pos]

/-- Two-dimensional Gaussian Poisson summation (Jacobi inversion for the integer lattice `ℤ²` with the
positive-definite form `Q = [[a, b], [b, c]]`):
`∑ e^{-π Q(n)} = (det Q)^{-1/2} ∑ e^{-π Q^{-1}(n)}` with `Q^{-1} = [[c, -b], [-b, a]]/det Q`. -/
theorem theta2_inversion (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) (hD : 0 < a * c - b ^ 2) :
    ∑' p : ℤ × ℤ, Real.exp (-(π * (a * (p.1 : ℝ) ^ 2 + 2 * b * p.1 * p.2 + c * (p.2 : ℝ) ^ 2))) =
      (a * c - b ^ 2) ^ (-(1 / 2 : ℝ)) *
        ∑' p : ℤ × ℤ, Real.exp (-(π * (c / (a * c - b ^ 2) * (p.1 : ℝ) ^ 2 +
          2 * (-b / (a * c - b ^ 2)) * p.1 * p.2 + a / (a * c - b ^ 2) * (p.2 : ℝ) ^ 2))) := by
  set D := a * c - b ^ 2 with hDdef
  have hDc : 0 < D / c := div_pos hD hc
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha' : (a : ℂ) = ((D : ℂ) + (b : ℂ) ^ 2) / c := by
    rw [eq_div_iff hc0, hDdef]; push_cast; ring
  -- the intermediate summand
  let G : ℤ × ℤ → ℂ := fun q =>
    cexp (-(π * ((D / c : ℝ) : ℂ) * (q.1 : ℂ) ^ 2) + 2 * π * (I * b * q.2 / c) * q.1) *
      cexp (-(π * (q.2 : ℂ) ^ 2 / c))
  -- fibrewise Poisson summation in `y`
  have hy : ∀ x : ℤ, ∑' y : ℤ, ((Real.exp (-(π * (a * (x : ℝ) ^ 2 + 2 * b * x * y +
      c * (y : ℝ) ^ 2))) : ℝ) : ℂ) = ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑' k : ℤ, G (x, k) := by
    intro x
    have h1 : ∀ y : ℤ, ((Real.exp (-(π * (a * (x : ℝ) ^ 2 + 2 * b * x * y +
        c * (y : ℝ) ^ 2))) : ℝ) : ℂ) = cexp (-(π * a * (x : ℂ) ^ 2)) *
          cexp (-(π * (c : ℂ) * (y : ℂ) ^ 2) + 2 * π * (-(b * x : ℂ)) * y) := by
      intro y
      rw [← Complex.exp_add]; push_cast; congr 1; ring
    simp_rw [h1]
    have key : ∀ (A r e S : ℂ), A * (r * e * S) = r * (A * (e * S)) := fun _ _ _ _ => by ring
    rw [tsum_mul_left, gauss_poisson c hc, key]
    congr 1
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr (fun k => ?_)
    simp only [G]
    rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    rw [hDdef]; push_cast; ring
  -- the final summand
  let H : ℤ × ℤ → ℂ := fun q => ((Real.exp (-(π * (c / D * (q.1 : ℝ) ^ 2 +
    2 * (-b / D) * q.1 * q.2 + a / D * (q.2 : ℝ) ^ 2))) : ℝ) : ℂ)
  -- fibrewise Poisson summation in `x`
  have hx : ∀ k : ℤ, ∑' x : ℤ, G (x, k) = (((D / c) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑' l : ℤ, H (l, k) := by
    intro k
    have h1 : ∀ x : ℤ, G (x, k) = cexp (-(π * (k : ℂ) ^ 2 / c)) *
        cexp (-(π * ((D / c : ℝ) : ℂ) * (x : ℂ) ^ 2) + 2 * π * (I * b * k / c) * x) := fun x => by
      simp only [G]; rw [mul_comm]
    simp_rw [h1]
    have key : ∀ (A r e S : ℂ), A * (r * e * S) = r * (A * (e * S)) := fun _ _ _ _ => by ring
    rw [tsum_mul_left, gauss_poisson (D / c) hDc, key]
    congr 1
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr (fun l => ?_)
    simp only [H]
    rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    rw [ha']
    field_simp
    ring_nf
    simp only [I_sq]
    ring_nf
  -- summability of `G` and `H`
  have hre : ∀ n : ℤ, ((n : ℂ) ^ 2).re = (n : ℝ) ^ 2 := fun n => by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hGnorm : ∀ q : ℤ × ℤ, ‖G q‖ = Real.exp (-(π * (D / c) * (q.1 : ℝ) ^ 2)) *
      Real.exp (-(π * (1 / c) * (q.2 : ℝ) ^ 2)) := by
    intro q
    simp only [G]
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    congr 2
    · simp [Complex.mul_re, Complex.mul_im, Complex.div_re, hre]
      field_simp
      simp
    · simp [Complex.mul_re, Complex.mul_im, Complex.div_re, hre]
      field_simp
  have hGs : Summable G := by
    refine Summable.of_norm ?_
    simp_rw [hGnorm]
    exact (summable_gauss1 (D / c) hDc).mul_of_nonneg (summable_gauss1 (1 / c) (by positivity))
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hHs : Summable H := by
    have := summable_gauss2 (c / D) (-b / D) (a / D) (by positivity) (by positivity) (by
      have : c / D * (a / D) - (-b / D) ^ 2 = 1 / D := by
        rw [hDdef]; field_simp
      rw [this]; positivity)
    exact Complex.summable_ofReal.mpr this
  have hFs : Summable (fun p : ℤ × ℤ => ((Real.exp (-(π * (a * (p.1 : ℝ) ^ 2 +
      2 * b * p.1 * p.2 + c * (p.2 : ℝ) ^ 2))) : ℝ) : ℂ)) :=
    Complex.summable_ofReal.mpr (summable_gauss2 a b c ha hc hD)
  have hGx : ∀ x : ℤ, Summable (fun k : ℤ => G (x, k)) := fun x => hGs.prod_factor x
  have hGk : ∀ k : ℤ, Summable (fun x : ℤ => G (x, k)) := fun k => hGs.prod_symm.prod_factor k
  have hHl : ∀ l : ℤ, Summable (fun k : ℤ => H (l, k)) := fun l => hHs.prod_factor l
  have hHk : ∀ k : ℤ, Summable (fun l : ℤ => H (l, k)) := fun k => hHs.prod_symm.prod_factor k
  have hrr : (c ^ (-(1 / 2 : ℝ))) * ((D / c) ^ (-(1 / 2 : ℝ))) = D ^ (-(1 / 2 : ℝ)) := by
    rw [Real.div_rpow hD.le hc.le, ← mul_div_assoc, mul_comm, mul_div_assoc,
      div_self (Real.rpow_pos_of_pos hc _).ne', mul_one]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_tsum]
  rw [hFs.tsum_prod' (fun x => hFs.prod_factor x)]
  simp_rw [hy]
  rw [tsum_mul_left, ← Summable.tsum_comm' (f := fun x k => G (x, k)) hGs hGx hGk]
  simp_rw [hx]
  rw [tsum_mul_left, ← mul_assoc, ← Complex.ofReal_mul, hrr]
  congr 1
  exact (Summable.tsum_comm' (f := fun l k => H (l, k)) hHs hHl hHk).trans
    (hHs.tsum_prod' (fun l => hHl l)).symm

/-- **Two-temperature Narain theta inversion** (`spinnotes:L2`(3)), fixed radius `R > 0`:
`∑_{m,w} e^{-2π(β_L t_L + β_R t_R)} = (β_L β_R)^{-1/2} ∑_{m,w} e^{-2π(t_L/β_L + t_R/β_R)}`,
with `(t_L, t_R) = (narTL, narTR)(R, m, w)`. -/
theorem narain_theta_inversion {R βL βR : ℝ} (hR : 0 < R) (hL : 0 < βL) (hRr : 0 < βR) :
    ∑' mw : ℤ × ℤ, Real.exp (-(2 * π * (βL * narTL R mw.1 mw.2 + βR * narTR R mw.1 mw.2))) =
      (βL * βR) ^ (-(1 / 2 : ℝ)) *
        ∑' mw : ℤ × ℤ, Real.exp (-(2 * π * (narTL R mw.1 mw.2 / βL + narTR R mw.1 mw.2 / βR))) := by
  set a : ℝ := (βL + βR) / R ^ 2 with ha
  set b : ℝ := (βL - βR) / 2 with hb
  set c : ℝ := (βL + βR) * R ^ 2 / 4 with hc
  have ha0 : 0 < a := by positivity
  have hc0 : 0 < c := by positivity
  have hD : a * c - b ^ 2 = βL * βR := by
    rw [ha, hb, hc]; field_simp; ring
  have hD0 : 0 < a * c - b ^ 2 := by rw [hD]; positivity
  have h := theta2_inversion a b c ha0 hc0 hD0
  rw [hD] at h
  have e1 : ∀ m w : ℤ, 2 * (βL * narTL R m w + βR * narTR R m w) =
      a * (m : ℝ) ^ 2 + 2 * b * m * w + c * (w : ℝ) ^ 2 := by
    intro m w; unfold narTL narTR; rw [ha, hb, hc]; field_simp; ring
  have e2 : ∀ m w : ℤ, 2 * (narTL R m w / βL + narTR R m w / βR) =
      a / (βL * βR) * (m : ℝ) ^ 2 + 2 * (-b / (βL * βR)) * m * w +
        c / (βL * βR) * (w : ℝ) ^ 2 := by
    intro m w; unfold narTL narTR; rw [ha, hb, hc]; field_simp; ring
  have lhs : ∀ mw : ℤ × ℤ, Real.exp (-(2 * π * (βL * narTL R mw.1 mw.2 + βR * narTR R mw.1 mw.2))) =
      Real.exp (-(π * (a * (mw.1 : ℝ) ^ 2 + 2 * b * mw.1 * mw.2 + c * (mw.2 : ℝ) ^ 2))) := by
    intro mw; congr 1; rw [← e1]; ring
  have rhs : ∀ mw : ℤ × ℤ, Real.exp (-(2 * π * (narTL R mw.1 mw.2 / βL + narTR R mw.1 mw.2 / βR))) =
      Real.exp (-(π * (a / (βL * βR) * (mw.1 : ℝ) ^ 2 + 2 * (-b / (βL * βR)) * mw.1 * mw.2 +
        c / (βL * βR) * (mw.2 : ℝ) ^ 2))) := by
    intro mw; congr 1; rw [mul_assoc, ← e2]; ring
  simp_rw [lhs, rhs]
  rw [h, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  congr 1
  refine tsum_congr (fun p => ?_)
  congr 2; ring

lemma narTL_nonneg (R : ℝ) (m w : ℤ) : 0 ≤ narTL R m w := by unfold narTL; positivity

lemma narTR_nonneg (R : ℝ) (m w : ℤ) : 0 ≤ narTR R m w := by unfold narTR; positivity

/-- Summability of the two-temperature Narain theta series at fixed `R > 0`. -/
lemma narain_summable {R βL βR : ℝ} (hR : 0 < R) (hL : 0 < βL) (hRr : 0 < βR) :
    Summable (fun mw : ℤ × ℤ =>
      Real.exp (-(2 * π * (βL * narTL R mw.1 mw.2 + βR * narTR R mw.1 mw.2)))) := by
  have h := summable_gauss2 ((βL + βR) / R ^ 2) ((βL - βR) / 2) ((βL + βR) * R ^ 2 / 4)
    (by positivity) (by positivity) (by
      have : (βL + βR) / R ^ 2 * ((βL + βR) * R ^ 2 / 4) - ((βL - βR) / 2) ^ 2 = βL * βR := by
        field_simp; ring
      rw [this]; positivity)
  refine h.congr (fun mw => ?_)
  congr 1
  unfold narTL narTR
  field_simp
  ring

lemma narain_summable_inv {R βL βR : ℝ} (hR : 0 < R) (hL : 0 < βL) (hRr : 0 < βR) :
    Summable (fun mw : ℤ × ℤ =>
      Real.exp (-(2 * π * (narTL R mw.1 mw.2 / βL + narTR R mw.1 mw.2 / βR)))) := by
  have := narain_summable hR (inv_pos.mpr hL) (inv_pos.mpr hRr)
  simpa only [div_eq_inv_mul] using this

lemma thetaR_nonneg (R : ℝ) : 0 ≤ thetaR R := tsum_nonneg (fun _ => (Real.exp_pos _).le)

/-- Comparison of the two-temperature theta series with the diagonal one at `β = 1`:
`Θ_R(β_L, β_R) ≤ (1 + 1/min(β_L, β_R)) Θ_R(1)`. -/
lemma narain_theta_le {R βL βR : ℝ} (hR : 0 < R) (hL : 0 < βL) (hRr : 0 < βR) :
    ∑' mw : ℤ × ℤ, Real.exp (-(2 * π * (βL * narTL R mw.1 mw.2 + βR * narTR R mw.1 mw.2))) ≤
      (1 + (min βL βR)⁻¹) * thetaR R := by
  set m := min βL βR with hm
  have hm0 : 0 < m := lt_min hL hRr
  have hp := Real.pi_pos
  have h1 : ∑' mw : ℤ × ℤ, Real.exp (-(2 * π * (βL * narTL R mw.1 mw.2 + βR * narTR R mw.1 mw.2))) ≤
      ∑' mw : ℤ × ℤ, Real.exp (-(2 * π * (m * narTL R mw.1 mw.2 + m * narTR R mw.1 mw.2))) := by
    refine Summable.tsum_le_tsum (fun mw => ?_) (narain_summable hR hL hRr)
      (narain_summable hR hm0 hm0)
    rw [Real.exp_le_exp]
    have := narTL_nonneg R mw.1 mw.2
    have := narTR_nonneg R mw.1 mw.2
    have h3 : m ≤ βL := min_le_left _ _
    have h4 : m ≤ βR := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h3 (narTL_nonneg R mw.1 mw.2),
      mul_le_mul_of_nonneg_right h4 (narTR_nonneg R mw.1 mw.2)]
  refine h1.trans ?_
  have hth := thetaR_nonneg R
  rcases le_total 1 m with h | h
  · have : ∑' mw : ℤ × ℤ, Real.exp (-(2 * π * (m * narTL R mw.1 mw.2 + m * narTR R mw.1 mw.2))) ≤
        thetaR R := by
      refine Summable.tsum_le_tsum (fun mw => ?_) (narain_summable hR hm0 hm0)
        (summable_theta_terms hR)
      rw [Real.exp_le_exp]
      have := narTL_nonneg R mw.1 mw.2
      have := narTR_nonneg R mw.1 mw.2
      nlinarith [mul_le_mul_of_nonneg_right h (narTL_nonneg R mw.1 mw.2),
        mul_le_mul_of_nonneg_right h (narTR_nonneg R mw.1 mw.2)]
    refine this.trans ?_
    nlinarith [inv_pos.mpr hm0]
  · have hinv := narain_theta_inversion hR hm0 hm0
    have e : (m * m) ^ (-(1 / 2 : ℝ)) = m⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul_self hm0.le]
    rw [e] at hinv
    have h5 : ∑' mw : ℤ × ℤ, Real.exp (-(2 * π * (narTL R mw.1 mw.2 / m +
        narTR R mw.1 mw.2 / m))) ≤ thetaR R := by
      refine Summable.tsum_le_tsum (fun mw => ?_) (narain_summable_inv hR hm0 hm0)
        (summable_theta_terms hR)
      rw [Real.exp_le_exp]
      have a1 : narTL R mw.1 mw.2 ≤ narTL R mw.1 mw.2 / m :=
        le_div_self (narTL_nonneg R _ _) hm0 h
      have a2 : narTR R mw.1 mw.2 ≤ narTR R mw.1 mw.2 / m :=
        le_div_self (narTR_nonneg R _ _) hm0 h
      nlinarith
    have hh : ∑' mw : ℤ × ℤ, Real.exp (-(2 * π * (m * narTL R mw.1 mw.2 + m * narTR R mw.1 mw.2))) ≤
        m⁻¹ * thetaR R := by
      rw [hinv]; exact mul_le_mul_of_nonneg_left h5 (inv_pos.mpr hm0).le
    refine hh.trans ?_
    nlinarith

/-- `∫⁻ e^{-2π(β_L t_L + β_R t_R)} dB < ∞`, and the `(β_L^{-1}, β_R^{-1})` integral is `(β_L β_R)^{1/2}`
times it (the fixed-`R` identity integrated in `R`). -/
theorem lintegral_narainB_two_temp (a : ℝ) {βL βR : ℝ} (hL : 0 < βL) (hRr : 0 < βR) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (-(2 * π * (βL * p.1 + βR * p.2)))) ∂(narainB a) < ⊤ ∧
    ∫⁻ p, ENNReal.ofReal (Real.exp (-(2 * π * (p.1 / βL + p.2 / βR)))) ∂(narainB a) =
      ENNReal.ofReal ((βL * βR) ^ (1 / 2 : ℝ)) *
        ∫⁻ p, ENNReal.ofReal (Real.exp (-(2 * π * (βL * p.1 + βR * p.2)))) ∂(narainB a) := by
  have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(2 * π * (βL * p.1 + βR * p.2))))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hm2 : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (-(2 * π * (p.1 / βL + p.2 / βR))))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hD : 0 < βL * βR := mul_pos hL hRr
  have hmul : (βL * βR) ^ (1 / 2 : ℝ) * (βL * βR) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hD]; norm_num
  -- pointwise in `R`
  have hpt1 : ∀ R : ℝ, 0 < R → ∑' mw : ℤ × ℤ,
      ENNReal.ofReal (Real.exp (-(2 * π * (βL * (narVec R mw).1 + βR * (narVec R mw).2)))) =
        ENNReal.ofReal (∑' mw : ℤ × ℤ,
          Real.exp (-(2 * π * (βL * narTL R mw.1 mw.2 + βR * narTR R mw.1 mw.2)))) := by
    intro R hR
    change ∑' mw : ℤ × ℤ, ENNReal.ofReal (Real.exp (-(2 * π * (βL * narTL R mw.1 mw.2 +
      βR * narTR R mw.1 mw.2)))) = _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (narain_summable hR hL hRr)]
  have hpt2 : ∀ R : ℝ, 0 < R → ∑' mw : ℤ × ℤ,
      ENNReal.ofReal (Real.exp (-(2 * π * ((narVec R mw).1 / βL + (narVec R mw).2 / βR)))) =
        ENNReal.ofReal ((βL * βR) ^ (1 / 2 : ℝ)) * ENNReal.ofReal (∑' mw : ℤ × ℤ,
          Real.exp (-(2 * π * (βL * narTL R mw.1 mw.2 + βR * narTR R mw.1 mw.2)))) := by
    intro R hR
    change ∑' mw : ℤ × ℤ, ENNReal.ofReal (Real.exp (-(2 * π * (narTL R mw.1 mw.2 / βL +
      narTR R mw.1 mw.2 / βR)))) = _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
      (narain_summable_inv hR hL hRr), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have := narain_theta_inversion hR hL hRr
    rw [this, ← mul_assoc, hmul, one_mul]
  rw [lintegral_narainB a hm1, lintegral_narainB a hm2]
  have e2 : ∫⁻ R in Ioi (0 : ℝ), (∑' mw : ℤ × ℤ, ENNReal.ofReal (Real.exp
      (-(2 * π * ((narVec R mw).1 / βL + (narVec R mw).2 / βR))))) * ENNReal.ofReal (gSing R) =
      ENNReal.ofReal ((βL * βR) ^ (1 / 2 : ℝ)) * ∫⁻ R in Ioi (0 : ℝ), (∑' mw : ℤ × ℤ,
        ENNReal.ofReal (Real.exp (-(2 * π * (βL * (narVec R mw).1 + βR * (narVec R mw).2))))) *
          ENNReal.ofReal (gSing R) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun R hR => ?_)
    rw [hpt2 R hR, hpt1 R hR, mul_assoc]
  refine ⟨?_, ?_⟩
  · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hK : ∀ R : ℝ, 0 < R → (∑' mw : ℤ × ℤ,
        ENNReal.ofReal (Real.exp (-(2 * π * (βL * (narVec R mw).1 + βR * (narVec R mw).2))))) ≤
          ENNReal.ofReal (1 + (min βL βR)⁻¹) * thetaE R := by
      intro R hR
      rw [hpt1 R hR, thetaE_eq hR, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (narain_theta_le hR hL hRr)
    calc ∫⁻ R in Ioi (0 : ℝ), (∑' mw : ℤ × ℤ, ENNReal.ofReal (Real.exp
          (-(2 * π * (βL * (narVec R mw).1 + βR * (narVec R mw).2))))) * ENNReal.ofReal (gSing R)
        ≤ ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal (1 + (min βL βR)⁻¹) *
            (thetaE R * ENNReal.ofReal (gSing R)) := by
          refine setLIntegral_mono' measurableSet_Ioi (fun R hR => ?_)
          rw [← mul_assoc]
          exact mul_le_mul_left (hK R hR) _
      _ = ENNReal.ofReal (1 + (min βL βR)⁻¹) * CSingE := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top CSingE_lt_top
  · rw [e2]; exact mul_left_comm _ _ _

/-- **Joint crossing identity for the Narain measure, real temperatures** (`spinnotes:L2`(3), Narain
shortcut): for all `β_L, β_R > 0`, `X_{β_L, β_R}` is `B`-integrable and `∫ X_{β_L, β_R} dB = 0`,
where `X_{β_L, β_R}(t_L, t_R) = e^{-2π(β_L t_L + β_R t_R)} - (β_L β_R)^{-1/2} e^{-2π(t_L/β_L + t_R/β_R)}`
(`spinThermalX`). -/
theorem narain_crossing (a : ℝ) {βL βR : ℝ} (hL : 0 < βL) (hRr : 0 < βR) :
    Integrable (fun p : ℝ × ℝ => spinThermalX βL βR p.1 p.2) (narainB a) ∧
      ∫ p : ℝ × ℝ, spinThermalX βL βR p.1 p.2 ∂(narainB a) = 0 := by
  obtain ⟨hfin, hrel⟩ := lintegral_narainB_two_temp a hL hRr
  have hD : 0 < βL * βR := mul_pos hL hRr
  set f1 : ℝ × ℝ → ℝ := fun p => Real.exp (-(2 * π * (βL * p.1 + βR * p.2))) with hf1
  set f2 : ℝ × ℝ → ℝ := fun p => Real.exp (-(2 * π * (p.1 / βL + p.2 / βR))) with hf2
  have hm1 : Measurable f1 := by rw [hf1]; fun_prop
  have hm2 : Measurable f2 := by rw [hf2]; fun_prop
  have hX : (fun p : ℝ × ℝ => spinThermalX βL βR p.1 p.2) =
      fun p => f1 p - (βL * βR) ^ (-(1 / 2 : ℝ)) * f2 p := by
    funext p; simp only [spinThermalX, hf1, hf2, neg_mul]
  have hI1 : Integrable f1 (narainB a) :=
    ⟨hm1.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun p => (Real.exp_pos _).le))]
      exact hfin⟩
  have hfin2 : ∫⁻ p, ENNReal.ofReal (f2 p) ∂(narainB a) < ⊤ := by
    rw [hf2, hrel]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hI2 : Integrable f2 (narainB a) :=
    ⟨hm2.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun p => (Real.exp_pos _).le))]
      exact hfin2⟩
  have hint2 : ∫ p, f2 p ∂(narainB a) = (βL * βR) ^ (1 / 2 : ℝ) * ∫ p, f1 p ∂(narainB a) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun p => (Real.exp_pos _).le))
        hm2.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun p => (Real.exp_pos _).le))
        hm1.aestronglyMeasurable]
    rw [hrel, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [hX]
  refine ⟨hI1.sub (hI2.const_mul _), ?_⟩
  rw [integral_sub hI1 (hI2.const_mul _), integral_const_mul, hint2, ← mul_assoc,
    ← Real.rpow_add hD]
  norm_num

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.narain_theta_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.narain_theta_inversion

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.narain_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.narain_crossing

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.theta2_inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.theta2_inversion

end FormalResearch.ModularBootstrap.Spin.SpinZ
