module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZH13Integrals

/-!
# SPIN-Z: the real-variable cores of `isl:eq-H13` (Cases A and B)

Paper II, `spinning_integer_multipliers.tex`, `isl:H1`(2), proof of `isl:eq-H13`, Case A (`t_L >= 1`, from
`isl:eq-H8`).  After the substitution `Y = rho y` (`z = (v + i Y)/rho`) the norm of the Bromwich integrand is
bounded by

  `sqrt(a rho) s^{-1/2} min(2, 2 pi rho/s) exp(beta + phi(Y))`,  `s = sqrt(v^2 + Y^2)`, `beta = 4 pi a rho`,
  `phi(Y) = -beta ((1 - 2v) + v (Y + p)^2/(v^2 + Y^2)) + a Pr(Y)`

(`h13A`, `phiA`; `eq:H10`, `Pr(Y) = Re P(q(z))`).  The core estimate `coreA` is the real-variable part: if
`phi <= E` everywhere, `E >= -a W`, `Pr <= W` and `|Pr(Y)| <= W e^{-2 pi rho v/(v^2+Y^2)}` (the bounds
`|P(q)| <= W |q|`), then

  `int h13A e^{phi} dY <= C_A sqrt(a) (1 + u)^2 log(2 + a) e^E`,  `C_A = 896 W + 1536`,

for `a >= 1`, `v in [2/5, 1/2]`, `0 <= p <= u + 1/2`, every `rho > 0`.  The proof is the paper's split at
`rho = R_cut = 4 (1 + u)^2 (5 (W + 2) + 2 log(1 + a W))`: for `rho <= R_cut` the crude power-law integral
(`integral_min_rpow`); for `rho > R_cut` the outer region `|Y + p| >= 2 (1 + u)` has the extra factor
`e^{-a rho}` and the inner window the Gaussian `e^{-c (Y+p)^2}` (`P` is negligible there, and the trial point
`Y = -p` bounds `E` from below).  The paper's sharper `sqrt(log)` is not needed for `eq:H13`.

`coreB` is the analogous estimate for Case B (`t_L <= 1/2`, from `isl:eq-H9`): with the prefactor
`h13B = sqrt(a rho) s^{-1/2} min(2, 4 pi a rho s) min(2, 2 pi rho/s)`, `phi <= E` gives
`int h13B e^phi dY <= 254 a rho^2 e^E` (`= 127 t_L e^E`), by `integral_min_rpow` alone.

Class: proved.
-/

@[expose] public section

open MeasureTheory Set
open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- The prefactor `sqrt(a rho) s^{-1/2} min(2, 2 pi rho/s)` of Case A, `s = sqrt(v^2 + Y^2)`. -/
noncomputable def h13A (a ρ v Y : ℝ) : ℝ :=
  Real.sqrt (a * ρ) * Real.sqrt (v ^ 2 + Y ^ 2) ^ (-(1 / 2 : ℝ)) *
    min 2 (2 * π * ρ / Real.sqrt (v ^ 2 + Y ^ 2))

/-- The real exponent `phi(Y) = -beta((1 - 2v) + v (Y + p)^2/(v^2 + Y^2)) + a Pr(Y)`, `beta = 4 pi a rho`. -/
noncomputable def phiA (a ρ v p : ℝ) (Pr : ℝ → ℝ) (Y : ℝ) : ℝ :=
  -(4 * π * a * ρ) * ((1 - 2 * v) + v * (Y + p) ^ 2 / (v ^ 2 + Y ^ 2)) + a * Pr Y

lemma sqrt_vY_pos {v : ℝ} (hv : 0 < v) (Y : ℝ) : 0 < Real.sqrt (v ^ 2 + Y ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

lemma abs_le_sqrt_vY (v Y : ℝ) : |Y| ≤ Real.sqrt (v ^ 2 + Y ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v])

lemma h13A_nonneg {a ρ v : ℝ} (hρ : 0 ≤ ρ) (hv : 0 < v) (Y : ℝ) : 0 ≤ h13A a ρ v Y := by
  unfold h13A
  have := sqrt_vY_pos hv Y
  refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg this.le _)) (le_min (by norm_num) ?_)
  positivity

lemma continuous_h13A (a ρ v : ℝ) (hv : 0 < v) : Continuous (h13A a ρ v) := by
  unfold h13A
  have hs : Continuous fun Y : ℝ => Real.sqrt (v ^ 2 + Y ^ 2) := by fun_prop
  have hs0 : ∀ Y : ℝ, Real.sqrt (v ^ 2 + Y ^ 2) ≠ 0 := fun Y => (sqrt_vY_pos hv Y).ne'
  refine (continuous_const.mul (hs.rpow_const fun Y => Or.inl (hs0 Y))).mul
    (continuous_const.min (continuous_const.div hs hs0))

/-- Pointwise bound by the power-law envelope: `h13A <= sqrt(a rho) min(2|Y|^{-1/2}, 2 pi rho |Y|^{-3/2})`
for `Y != 0`. -/
lemma h13A_le_minRpow {a ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 < v) {Y : ℝ} (hY : Y ≠ 0) :
    h13A a ρ v Y ≤ Real.sqrt (a * ρ) * minRpow 2 (2 * π * ρ) Y := by
  unfold h13A minRpow
  set s := Real.sqrt (v ^ 2 + Y ^ 2) with hs
  have hspos : 0 < s := sqrt_vY_pos hv Y
  have hYs : |Y| ≤ s := abs_le_sqrt_vY v Y
  have hYpos : 0 < |Y| := abs_pos.mpr hY
  have hr1 : s ^ (-(1 / 2 : ℝ)) ≤ |Y| ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hYpos hYs (by norm_num)
  have hr3 : s ^ (-(3 / 2 : ℝ)) ≤ |Y| ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hYpos hYs (by norm_num)
  have hsplit : s ^ (-(1 / 2 : ℝ)) * (2 * π * ρ / s) = 2 * π * ρ * s ^ (-(3 / 2 : ℝ)) := by
    rw [show (-(3 / 2 : ℝ)) = -(1 / 2 : ℝ) + (-1) by norm_num, Real.rpow_add hspos,
      Real.rpow_neg_one]
    field_simp
  have hs12 : 0 ≤ s ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hspos.le _
  have hq : 0 ≤ 2 * π * ρ / s := by positivity
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine le_min ?_ ?_
  · calc s ^ (-(1 / 2 : ℝ)) * min 2 (2 * π * ρ / s) ≤ s ^ (-(1 / 2 : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hs12
      _ = 2 * s ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ 2 * |Y| ^ (-(1 / 2 : ℝ)) := by linarith
  · calc s ^ (-(1 / 2 : ℝ)) * min 2 (2 * π * ρ / s) ≤ s ^ (-(1 / 2 : ℝ)) * (2 * π * ρ / s) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hs12
      _ = 2 * π * ρ * s ^ (-(3 / 2 : ℝ)) := hsplit
      _ ≤ 2 * π * ρ * |Y| ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hr3 (by positivity)


/-- Outer region: `|Y + p| >= 2(1 + u)` gives `v (Y + p)^2/(v^2 + Y^2) >= 1/10`. -/
lemma outer_kappa {u v p Y : ℝ} (hu : 0 ≤ u) (hv1 : 2 / 5 ≤ v) (hv2 : v ≤ 1 / 2) (hp0 : 0 ≤ p)
    (hp1 : p ≤ u + 1 / 2) (hd : 2 * (1 + u) ≤ |Y + p|) :
    1 / 10 ≤ v * (Y + p) ^ 2 / (v ^ 2 + Y ^ 2) := by
  have hden : 0 < v ^ 2 + Y ^ 2 := by positivity
  have key : v ^ 2 + Y ^ 2 ≤ 4 * (Y + p) ^ 2 := by
    rcases le_abs'.mp hd with h | h
    · nlinarith [sq_nonneg (Y + p), sq_nonneg v]
    · nlinarith [sq_nonneg (Y + p), sq_nonneg v]
  rw [le_div_iff₀ hden]
  nlinarith [sq_nonneg (Y + p)]

/-- Inner window: `|Y + p| < 2(1 + u)` gives `v^2 + Y^2 <= 10 (1 + u)^2`. -/
lemma inner_den {u v p Y : ℝ} (hu : 0 ≤ u) (hv2 : v ≤ 1 / 2) (hv0 : 0 < v) (hp0 : 0 ≤ p)
    (hp1 : p ≤ u + 1 / 2) (hd : |Y + p| < 2 * (1 + u)) : v ^ 2 + Y ^ 2 ≤ 10 * (1 + u) ^ 2 := by
  have h1 : |Y| < 3 * (1 + u) := by
    have : |Y| ≤ |Y + p| + p := by
      calc |Y| = |(Y + p) - p| := by ring_nf
        _ ≤ |Y + p| + |p| := abs_sub _ _
        _ = |Y + p| + p := by rw [abs_of_nonneg hp0]
    linarith
  have h2 : Y ^ 2 ≤ 9 * (1 + u) ^ 2 := by
    have := sq_abs Y
    nlinarith [abs_nonneg Y]
  nlinarith

/-- Inner window: `a |Pr(Y)| <= 1` once `rho > R_cut`. -/
lemma inner_aPr {W a ρ u v p Y : ℝ} {Pr : ℝ → ℝ} (hW : 0 ≤ W) (ha : 1 ≤ a) (hρ : 0 < ρ) (hu : 0 ≤ u)
    (hv1 : 2 / 5 ≤ v) (hv2 : v ≤ 1 / 2) (hp0 : 0 ≤ p) (hp1 : p ≤ u + 1 / 2)
    (hPr2 : |Pr Y| ≤ W * Real.exp (-(2 * π * ρ * v / (v ^ 2 + Y ^ 2))))
    (hρR : 4 * (1 + u) ^ 2 * (5 * (W + 2) + 2 * Real.log (1 + a * W)) < ρ)
    (hd : |Y + p| < 2 * (1 + u)) : a * |Pr Y| ≤ 1 := by
  have hv0 : 0 < v := by linarith
  have hden : 0 < v ^ 2 + Y ^ 2 := by positivity
  have hD := inner_den hu hv2 hv0 hp0 hp1 hd
  have hu1 : 0 < (1 + u) ^ 2 := by positivity
  set T : ℝ := 5 * (W + 2) + 2 * Real.log (1 + a * W) with hT
  have hX : 0 < 1 + a * W := by positivity
  have hlog0 : 0 ≤ Real.log (1 + a * W) := Real.log_nonneg (by nlinarith)
  -- `2 pi rho v/(v^2 + Y^2) >= T`
  have hdec : T ≤ 2 * π * ρ * v / (v ^ 2 + Y ^ 2) := by
    have h1 : ρ / (4 * (1 + u) ^ 2) ≤ 2 * π * ρ * v / (v ^ 2 + Y ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hden]
      have hpi := Real.pi_gt_d2
      have hπv : (1256 / 1000 : ℝ) ≤ π * v := by nlinarith
      have hQ : 0 < ρ * (1 + u) ^ 2 := mul_pos hρ hu1
      have h3 : ρ * (v ^ 2 + Y ^ 2) ≤ ρ * (10 * (1 + u) ^ 2) :=
        mul_le_mul_of_nonneg_left hD hρ.le
      nlinarith [mul_le_mul_of_nonneg_right hπv hQ.le]
    have h2 : T ≤ ρ / (4 * (1 + u) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have h2X : Real.exp (2 * Real.log (1 + a * W)) = (1 + a * W) ^ 2 := by
    have := Real.exp_nat_mul (Real.log (1 + a * W)) 2
    simpa [Real.exp_log hX] using this
  have hexp : Real.exp (-(2 * π * ρ * v / (v ^ 2 + Y ^ 2))) ≤ (1 + a * W)⁻¹ ^ 2 := by
    calc Real.exp (-(2 * π * ρ * v / (v ^ 2 + Y ^ 2))) ≤ Real.exp (-T) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(5 * (W + 2))) * (1 + a * W)⁻¹ ^ 2 := by
          rw [hT, show -(5 * (W + 2) + 2 * Real.log (1 + a * W)) =
            -(5 * (W + 2)) + (-(2 * Real.log (1 + a * W))) by ring, Real.exp_add,
            Real.exp_neg (2 * Real.log (1 + a * W)), h2X, inv_pow]
      _ ≤ 1 * (1 + a * W)⁻¹ ^ 2 := by
          gcongr
          exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ = _ := one_mul _
  calc a * |Pr Y| ≤ a * (W * (1 + a * W)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left (hPr2.trans (mul_le_mul_of_nonneg_left hexp hW)) (by linarith)
    _ = (a * W) / (1 + a * W) ^ 2 := by rw [inv_pow]; ring
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a) hW]


lemma one_le_log_two_add {a : ℝ} (ha : 1 ≤ a) : 1 ≤ Real.log (2 + a) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- `x e^{-x} <= 1` for `x >= 0`. -/
lemma mul_exp_neg_le_one {x : ℝ} (_hx : 0 ≤ x) : x * Real.exp (-x) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
  linarith [Real.add_one_le_exp x]

/-- `R_cut <= (7W + 12)(1+u)^2 log(2+a) * 4`. -/
lemma rcut_le {W a u : ℝ} (hW : 0 ≤ W) (ha : 1 ≤ a) (hu : 0 ≤ u) :
    4 * (1 + u) ^ 2 * (5 * (W + 2) + 2 * Real.log (1 + a * W)) ≤
      4 * (7 * W + 12) * (1 + u) ^ 2 * Real.log (2 + a) := by
  have hL := one_le_log_two_add ha
  have hlog : Real.log (1 + a * W) ≤ W + Real.log (2 + a) := by
    have h1 : 1 + a * W ≤ (1 + W) * (2 + a) := by nlinarith
    calc Real.log (1 + a * W) ≤ Real.log ((1 + W) * (2 + a)) :=
          Real.log_le_log (by positivity) h1
      _ = Real.log (1 + W) + Real.log (2 + a) := Real.log_mul (by positivity) (by positivity)
      _ ≤ W + Real.log (2 + a) := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + W by positivity)
          linarith
  have hu1 : 0 ≤ (1 + u) ^ 2 := by positivity
  have : 5 * (W + 2) + 2 * Real.log (1 + a * W) ≤ (7 * W + 12) * Real.log (2 + a) := by
    nlinarith [mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 7 * W + 10)]
  nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * (1 + u) ^ 2)]

/-- Outer region: `phi <= E - a rho` once `rho >= 20 (W + 2)`, `|Y + p| >= 2(1 + u)`. -/
lemma phiA_out {W a ρ u v p E Y : ℝ} {Pr : ℝ → ℝ} (hW : 0 ≤ W) (ha : 1 ≤ a) (hρ : 0 < ρ)
    (hu : 0 ≤ u) (hv1 : 2 / 5 ≤ v) (hv2 : v ≤ 1 / 2) (hp0 : 0 ≤ p) (hp1 : p ≤ u + 1 / 2)
    (hPr1 : Pr Y ≤ W) (hE2 : -(a * W) ≤ E) (hρ20 : 20 * (W + 2) ≤ ρ)
    (hY : 2 * (1 + u) ≤ |Y + p|) : phiA a ρ v p Pr Y ≤ E - a * ρ := by
  have ha0 : 0 < a := by linarith
  have hβ : 0 < 4 * π * a * ρ := by positivity
  have hk := outer_kappa hu hv1 hv2 hp0 hp1 hY
  have hpi := Real.pi_gt_d2
  unfold phiA
  have h1 : 0 ≤ 4 * π * a * ρ * (1 - 2 * v) := by
    have : 0 ≤ 1 - 2 * v := by linarith
    positivity
  have h2 : 4 * π * a * ρ * (1 / 10) ≤ 4 * π * a * ρ * (v * (Y + p) ^ 2 / (v ^ 2 + Y ^ 2)) :=
    mul_le_mul_of_nonneg_left hk hβ.le
  have h3 := mul_le_mul_of_nonneg_left hPr1 ha0.le
  have h4 : 0 ≤ a * ρ * (π * 4 / 10 - 1) - 2 * a * W := by
    have : 0 ≤ ρ * (π * 4 / 10 - 1) - 2 * W := by nlinarith
    nlinarith [mul_nonneg ha0.le this]
  have key : ∀ κ : ℝ, -(4 * π * a * ρ) * ((1 - 2 * v) + κ) =
      -(4 * π * a * ρ * (1 - 2 * v)) - 4 * π * a * ρ * κ := fun κ => by ring
  rw [key]
  linarith

/-- Inner window: `phi <= E + 2 - c (Y + p)^2`, `c = 4 pi a rho/(25 (1 + u)^2)`, once `rho > R_cut`
(here `E >= phi(-p)` is the trial point). -/
lemma phiA_in {W a ρ u v p E Y : ℝ} {Pr : ℝ → ℝ} (hW : 0 ≤ W) (ha : 1 ≤ a) (hρ : 0 < ρ)
    (hu : 0 ≤ u) (hv1 : 2 / 5 ≤ v) (hv2 : v ≤ 1 / 2) (hp0 : 0 ≤ p) (hp1 : p ≤ u + 1 / 2)
    (hPr2Y : |Pr Y| ≤ W * Real.exp (-(2 * π * ρ * v / (v ^ 2 + Y ^ 2))))
    (hPr2p : |Pr (-p)| ≤ W * Real.exp (-(2 * π * ρ * v / (v ^ 2 + (-p) ^ 2))))
    (hE0 : phiA a ρ v p Pr (-p) ≤ E)
    (hR : 4 * (1 + u) ^ 2 * (5 * (W + 2) + 2 * Real.log (1 + a * W)) < ρ)
    (hY : |Y + p| < 2 * (1 + u)) :
    phiA a ρ v p Pr Y ≤ E + 2 - 4 * π * a * ρ / (25 * (1 + u) ^ 2) * (Y + p) ^ 2 := by
  have hv0 : 0 < v := by linarith
  have ha0 : 0 < a := by linarith
  have hβ : 0 < 4 * π * a * ρ := by positivity
  have h1 := inner_aPr hW ha hρ hu hv1 hv2 hp0 hp1 hPr2Y hR hY
  have h0 : |(-p) + p| < 2 * (1 + u) := by
    rw [neg_add_cancel, abs_zero]; positivity
  have h2 := inner_aPr hW ha hρ hu hv1 hv2 hp0 hp1 hPr2p hR h0
  have key : ∀ κ : ℝ, -(4 * π * a * ρ) * ((1 - 2 * v) + κ) =
      -(4 * π * a * ρ * (1 - 2 * v)) - 4 * π * a * ρ * κ := fun κ => by ring
  have e0 : v * (-p + p) ^ 2 / (v ^ 2 + (-p) ^ 2) = 0 := by simp
  unfold phiA at hE0 ⊢
  rw [e0, key] at hE0
  rw [key]
  have hD := inner_den hu hv2 hv0 hp0 hp1 hY
  have hden' : 0 < v ^ 2 + Y ^ 2 := by positivity
  have hκ : (Y + p) ^ 2 / (25 * (1 + u) ^ 2) ≤ v * (Y + p) ^ 2 / (v ^ 2 + Y ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) hden']
    nlinarith [sq_nonneg (Y + p), mul_nonneg (sq_nonneg (Y + p)) (by linarith : (0 : ℝ) ≤ v - 2 / 5)]
  have hcκ : 4 * π * a * ρ / (25 * (1 + u) ^ 2) * (Y + p) ^ 2 ≤
      4 * π * a * ρ * (v * (Y + p) ^ 2 / (v ^ 2 + Y ^ 2)) := by
    calc 4 * π * a * ρ / (25 * (1 + u) ^ 2) * (Y + p) ^ 2
        = 4 * π * a * ρ * ((Y + p) ^ 2 / (25 * (1 + u) ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hκ hβ.le
  have h3 : a * Pr Y ≤ 1 := (mul_le_mul_of_nonneg_left (le_abs_self (Pr Y)) ha0.le).trans h1
  have h4 : -1 ≤ a * Pr (-p) := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (Pr (-p))) ha0.le
    linarith
  linarith

/-- In the inner window `h13A <= 4 sqrt(a rho)`. -/
lemma h13A_le_four {a ρ v : ℝ} (hρ : 0 ≤ ρ) (hv : 2 / 5 ≤ v) (Y : ℝ) : h13A a ρ v Y ≤ 4 * Real.sqrt (a * ρ) := by
  have hv0 : 0 < v := by linarith
  have hs : Real.sqrt (v ^ 2 + Y ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
    have hsv : 1 / 4 ≤ Real.sqrt (v ^ 2 + Y ^ 2) := by
      have : v ≤ Real.sqrt (v ^ 2 + Y ^ 2) := by
        calc v = Real.sqrt (v ^ 2) := (Real.sqrt_sq hv0.le).symm
          _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Y])
      linarith
    calc Real.sqrt (v ^ 2 + Y ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hsv (by norm_num)
      _ = 2 := by
          rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
            show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          norm_num
  unfold h13A
  have h0 : 0 ≤ Real.sqrt (v ^ 2 + Y ^ 2) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (sqrt_vY_pos hv0 Y).le _
  have hm : min 2 (2 * π * ρ / Real.sqrt (v ^ 2 + Y ^ 2)) ≤ 2 := min_le_left _ _
  have hm0 : 0 ≤ min 2 (2 * π * ρ / Real.sqrt (v ^ 2 + Y ^ 2)) := by
    refine le_min (by norm_num) ?_
    have := sqrt_vY_pos hv0 Y
    positivity
  calc Real.sqrt (a * ρ) * Real.sqrt (v ^ 2 + Y ^ 2) ^ (-(1 / 2 : ℝ)) *
        min 2 (2 * π * ρ / Real.sqrt (v ^ 2 + Y ^ 2))
      ≤ Real.sqrt (a * ρ) * 2 * 2 := by gcongr
    _ = 4 * Real.sqrt (a * ρ) := by ring


/-- The Gaussian integral of the inner window: `int G = 10 e^2 (1 + u) e^E`. -/
lemma integral_gaussWindow {a ρ u p E : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hu : 0 ≤ u) :
    ∫ Y : ℝ, 4 * Real.exp 2 * Real.sqrt (a * ρ) * Real.exp E *
        Real.exp (-(4 * π * a * ρ / (25 * (1 + u) ^ 2)) * (Y + p) ^ 2) =
      10 * Real.exp 2 * (1 + u) * Real.exp E := by
  rw [integral_const_mul, integral_gauss_shift]
  have hsq : 0 < Real.sqrt (a * ρ) := Real.sqrt_pos.mpr (by positivity)
  have hπc : π / (4 * π * a * ρ / (25 * (1 + u) ^ 2)) =
      (5 * (1 + u) / (2 * Real.sqrt (a * ρ))) ^ 2 := by
    have hs2 : Real.sqrt (a * ρ) ^ 2 = a * ρ := Real.sq_sqrt (by positivity)
    rw [div_pow, mul_pow (2 : ℝ), hs2]
    field_simp
    ring
  rw [hπc, Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-- The outer-region envelope integral is `<= 32 e^E` after the factor `e^{-a rho}`. -/
lemma outer_envelope_le {a ρ E : ℝ} (ha : 1 ≤ a) (hρ : 0 < ρ) {I : ℝ}
    (hI : I ≤ 32 * Real.sqrt a * ρ) : I * Real.exp (E - a * ρ) ≤ 32 * Real.exp E := by
  have ha0 : 0 < a := by linarith
  have h0 := mul_exp_neg_le_one (x := a * ρ) (by positivity)
  have h2 : Real.sqrt a * ρ ≤ a * ρ := by
    have : Real.sqrt a ≤ a := by
      calc Real.sqrt a ≤ Real.sqrt a * Real.sqrt a := by
            have : 1 ≤ Real.sqrt a := by rw [Real.one_le_sqrt]; exact ha
            nlinarith
        _ = a := Real.mul_self_sqrt ha0.le
    exact mul_le_mul_of_nonneg_right this hρ.le
  have h3 : Real.sqrt a * ρ * Real.exp (-(a * ρ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans h0
  calc I * Real.exp (E - a * ρ) ≤ (32 * Real.sqrt a * ρ) * Real.exp (E - a * ρ) :=
        mul_le_mul_of_nonneg_right hI (Real.exp_pos _).le
    _ = 32 * Real.exp E * (Real.sqrt a * ρ * Real.exp (-(a * ρ))) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ 32 * Real.exp E * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 32 * Real.exp E := mul_one _

lemma continuous_phiA {a ρ v p : ℝ} (hv : 0 < v) {Pr : ℝ → ℝ} (hPc : Continuous Pr) :
    Continuous (phiA a ρ v p Pr) := by
  have hden : ∀ Y : ℝ, v ^ 2 + Y ^ 2 ≠ 0 := fun Y => by positivity
  unfold phiA
  exact (continuous_const.mul (continuous_const.add
    ((continuous_const.mul (by fun_prop)).div (by fun_prop) hden))).add
    (continuous_const.mul hPc)

/-- The real-variable core of Case A of `isl:eq-H13`. -/
theorem coreA {W : ℝ} (hW : 0 ≤ W) {a ρ u v p E : ℝ} (Pr : ℝ → ℝ) (ha : 1 ≤ a) (hρ : 0 < ρ)
    (hu : 0 ≤ u) (hv1 : 2 / 5 ≤ v) (hv2 : v ≤ 1 / 2) (hp0 : 0 ≤ p) (hp1 : p ≤ u + 1 / 2)
    (hPc : Continuous Pr) (hPr1 : ∀ Y, Pr Y ≤ W)
    (hPr2 : ∀ Y, |Pr Y| ≤ W * Real.exp (-(2 * π * ρ * v / (v ^ 2 + Y ^ 2))))
    (hE1 : ∀ Y, phiA a ρ v p Pr Y ≤ E) (hE2 : -(a * W) ≤ E) :
    Integrable (fun Y => h13A a ρ v Y * Real.exp (phiA a ρ v p Pr Y)) ∧
      ∫ Y, h13A a ρ v Y * Real.exp (phiA a ρ v p Pr Y) ≤
        (896 * W + 1536) * Real.sqrt a * (1 + u) ^ 2 * Real.log (2 + a) * Real.exp E := by
  have hv0 : 0 < v := by linarith
  have ha0 : 0 < a := by linarith
  have hL := one_le_log_two_add ha
  have hsa : 1 ≤ Real.sqrt a := by rw [Real.one_le_sqrt]; exact ha
  have hu1 : 1 ≤ (1 + u) ^ 2 := by nlinarith
  have hphic : Continuous (phiA a ρ v p Pr) := continuous_phiA hv0 hPc
  have hFc : Continuous fun Y => h13A a ρ v Y * Real.exp (phiA a ρ v p Pr Y) :=
    (continuous_h13A a ρ v hv0).mul (Real.continuous_exp.comp hphic)
  have hFnn : ∀ Y, 0 ≤ h13A a ρ v Y * Real.exp (phiA a ρ v p Pr Y) := fun Y =>
    mul_nonneg (h13A_nonneg hρ.le hv0 Y) (Real.exp_pos _).le
  -- the crude envelope
  obtain ⟨hMi, hMb⟩ := integral_min_rpow (α := 2) (β := 2 * π * ρ) two_pos (by positivity)
  have hM0i : Integrable fun Y => Real.sqrt (a * ρ) * minRpow 2 (2 * π * ρ) Y := hMi.const_mul _
  have hM0b : ∫ Y, Real.sqrt (a * ρ) * minRpow 2 (2 * π * ρ) Y ≤ 32 * Real.sqrt a * ρ := by
    rw [integral_const_mul]
    have h1 : Real.sqrt (a * ρ) * (8 * Real.sqrt (2 * (2 * π * ρ))) ≤ 32 * Real.sqrt a * ρ := by
      have hs := (Real.sqrt_mul (by positivity : 0 ≤ a * ρ) (2 * (2 * π * ρ))).symm
      have : Real.sqrt (a * ρ * (2 * (2 * π * ρ))) ≤ 4 * Real.sqrt a * ρ := by
        rw [Real.sqrt_le_left (by positivity)]
        have hpi := Real.pi_lt_d2
        nlinarith [Real.sq_sqrt ha0.le, mul_pos ha0 (mul_pos hρ hρ)]
      linarith
    calc Real.sqrt (a * ρ) * ∫ Y, minRpow 2 (2 * π * ρ) Y
        ≤ Real.sqrt (a * ρ) * (8 * Real.sqrt (2 * (2 * π * ρ))) :=
          mul_le_mul_of_nonneg_left hMb (Real.sqrt_nonneg _)
      _ ≤ _ := h1
  have hne : ∀ᵐ Y : ℝ ∂volume, Y ≠ 0 := by
    simpa using (Set.countable_singleton (0 : ℝ)).ae_notMem volume
  have hF_le : ∀ Y : ℝ, Y ≠ 0 → h13A a ρ v Y * Real.exp (phiA a ρ v p Pr Y) ≤
      Real.sqrt (a * ρ) * minRpow 2 (2 * π * ρ) Y * Real.exp E := fun Y hY =>
    mul_le_mul (h13A_le_minRpow hρ hv0 hY) (Real.exp_le_exp.mpr (hE1 Y)) (Real.exp_pos _).le
      (mul_nonneg (Real.sqrt_nonneg _) (minRpow_nonneg two_pos.le (by positivity) Y))
  have hFint : Integrable fun Y => h13A a ρ v Y * Real.exp (phiA a ρ v p Pr Y) :=
    Integrable.mono' (hM0i.mul_const (Real.exp E)) hFc.aestronglyMeasurable
      (by filter_upwards [hne] with Y hY
          rw [Real.norm_of_nonneg (hFnn Y)]
          exact hF_le Y hY)
  refine ⟨hFint, ?_⟩
  have hexpE := Real.exp_pos E
  by_cases hR : ρ ≤ 4 * (1 + u) ^ 2 * (5 * (W + 2) + 2 * Real.log (1 + a * W))
  · -- small `rho`: crude power-law integral
    calc ∫ Y, h13A a ρ v Y * Real.exp (phiA a ρ v p Pr Y)
        ≤ ∫ Y, Real.sqrt (a * ρ) * minRpow 2 (2 * π * ρ) Y * Real.exp E :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall hFnn) (hM0i.mul_const _)
            (by filter_upwards [hne] with Y hY using hF_le Y hY)
      _ = (∫ Y, Real.sqrt (a * ρ) * minRpow 2 (2 * π * ρ) Y) * Real.exp E := integral_mul_const _ _
      _ ≤ (32 * Real.sqrt a * ρ) * Real.exp E := mul_le_mul_of_nonneg_right hM0b hexpE.le
      _ ≤ (32 * Real.sqrt a * (4 * (7 * W + 12) * (1 + u) ^ 2 * Real.log (2 + a))) * Real.exp E := by
          gcongr
          exact hR.trans (rcut_le hW ha hu)
      _ = (896 * W + 1536) * Real.sqrt a * (1 + u) ^ 2 * Real.log (2 + a) * Real.exp E := by ring
  · -- large `rho`: outer decay and inner Gaussian
    rw [not_le] at hR
    have hρ20 : 20 * (W + 2) ≤ ρ := by
      have hlog0 : 0 ≤ Real.log (1 + a * W) := Real.log_nonneg (by nlinarith)
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (1 + u) ^ 2) hlog0]
    set c : ℝ := 4 * π * a * ρ / (25 * (1 + u) ^ 2) with hc
    have hcpos : 0 < c := by positivity
    have hE0 := hE1 (-p)
    set G : ℝ → ℝ := fun Y => 4 * Real.exp 2 * Real.sqrt (a * ρ) * Real.exp E *
      Real.exp (-c * (Y + p) ^ 2) with hG
    have hGi : Integrable G := by
      have := ((integrable_exp_neg_mul_sq hcpos).comp_add_right p).const_mul
        (4 * Real.exp 2 * Real.sqrt (a * ρ) * Real.exp E)
      exact this
    have hGnn : ∀ Y, 0 ≤ G Y := fun Y => by positivity
    have hpt : ∀ Y : ℝ, Y ≠ 0 → h13A a ρ v Y * Real.exp (phiA a ρ v p Pr Y) ≤
        Real.sqrt (a * ρ) * minRpow 2 (2 * π * ρ) Y * Real.exp (E - a * ρ) + G Y := by
      intro Y hY
      rcases le_or_gt (2 * (1 + u)) |Y + p| with h | h
      · have h1 : h13A a ρ v Y * Real.exp (phiA a ρ v p Pr Y) ≤
            Real.sqrt (a * ρ) * minRpow 2 (2 * π * ρ) Y * Real.exp (E - a * ρ) :=
          mul_le_mul (h13A_le_minRpow hρ hv0 hY)
            (Real.exp_le_exp.mpr (phiA_out hW ha hρ hu hv1 hv2 hp0 hp1 (hPr1 Y) hE2 hρ20 h))
            (Real.exp_pos _).le
            (mul_nonneg (Real.sqrt_nonneg _) (minRpow_nonneg two_pos.le (by positivity) Y))
        linarith [hGnn Y]
      · have hin := phiA_in hW ha hρ hu hv1 hv2 hp0 hp1 (hPr2 Y) (hPr2 (-p)) hE0 hR h
        have h1 : h13A a ρ v Y * Real.exp (phiA a ρ v p Pr Y) ≤
            4 * Real.sqrt (a * ρ) * Real.exp (E + 2 - c * (Y + p) ^ 2) :=
          mul_le_mul (h13A_le_four hρ.le hv1 Y) (Real.exp_le_exp.mpr hin) (Real.exp_pos _).le
            (by positivity)
        have h2 : 4 * Real.sqrt (a * ρ) * Real.exp (E + 2 - c * (Y + p) ^ 2) = G Y := by
          rw [hG]
          simp only
          rw [show E + 2 - c * (Y + p) ^ 2 = E + 2 + (-c * (Y + p) ^ 2) by ring, Real.exp_add,
            Real.exp_add]
          ring
        have h3 : 0 ≤ Real.sqrt (a * ρ) * minRpow 2 (2 * π * ρ) Y * Real.exp (E - a * ρ) :=
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (minRpow_nonneg two_pos.le (by positivity) Y))
            (Real.exp_pos _).le
        linarith
    have hup : Integrable fun Y => Real.sqrt (a * ρ) * minRpow 2 (2 * π * ρ) Y *
        Real.exp (E - a * ρ) + G Y := (hM0i.mul_const _).add hGi
    have hint1 : ∫ Y, h13A a ρ v Y * Real.exp (phiA a ρ v p Pr Y) ≤
        (∫ Y, Real.sqrt (a * ρ) * minRpow 2 (2 * π * ρ) Y) * Real.exp (E - a * ρ) + ∫ Y, G Y := by
      calc ∫ Y, h13A a ρ v Y * Real.exp (phiA a ρ v p Pr Y)
          ≤ ∫ Y, (Real.sqrt (a * ρ) * minRpow 2 (2 * π * ρ) Y * Real.exp (E - a * ρ) + G Y) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall hFnn) hup
              (by filter_upwards [hne] with Y hY using hpt Y hY)
        _ = _ := by rw [integral_add (hM0i.mul_const _) hGi, integral_mul_const]
    have hG1 : ∫ Y, G Y = 10 * Real.exp 2 * (1 + u) * Real.exp E :=
      integral_gaussWindow ha0 hρ hu
    have hG2 := outer_envelope_le (E := E) ha hρ hM0b
    have he2 : Real.exp 2 ≤ 74 / 10 := by
      have h := Real.exp_one_lt_d9
      have h1 := Real.exp_pos 1
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      nlinarith
    calc ∫ Y, h13A a ρ v Y * Real.exp (phiA a ρ v p Pr Y)
        ≤ 32 * Real.exp E + 10 * Real.exp 2 * (1 + u) * Real.exp E := by
          rw [← hG1]; linarith
      _ ≤ (32 + 74 * (1 + u)) * Real.exp E := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right he2 (by linarith : (0 : ℝ) ≤ 10 * (1 + u))) hexpE.le
          nlinarith
      _ ≤ (896 * W + 1536) * Real.sqrt a * (1 + u) ^ 2 * Real.log (2 + a) * Real.exp E := by
          gcongr
          have h1 : 1 ≤ Real.sqrt a * Real.log (2 + a) := by nlinarith
          have h2 : (32 + 74 * (1 + u)) ≤ 106 * (1 + u) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (1 + u), mul_nonneg hW (sq_nonneg (1 + u))]


/-! ### Case B (`t_L <= 1/2`, from `isl:eq-H9`) -/

/-- The prefactor of Case B: `sqrt(a rho) s^{-1/2} min(2, 4 pi a rho s) min(2, 2 pi rho/s)`; the factor
`min(2, 4 pi a rho s) = min(2, 2 pi t_L |z|)` bounds `|e^{2 pi t_L z} - 1| e^{-2 pi t_L Re z}`. -/
noncomputable def h13B (a ρ v Y : ℝ) : ℝ :=
  Real.sqrt (a * ρ) * Real.sqrt (v ^ 2 + Y ^ 2) ^ (-(1 / 2 : ℝ)) *
    min 2 (4 * π * a * ρ * Real.sqrt (v ^ 2 + Y ^ 2)) * min 2 (2 * π * ρ / Real.sqrt (v ^ 2 + Y ^ 2))

lemma h13B_nonneg {a ρ v : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hv : 0 < v) (Y : ℝ) : 0 ≤ h13B a ρ v Y := by
  unfold h13B
  have := sqrt_vY_pos hv Y
  refine mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg this.le _))
    (le_min (by norm_num) (by positivity))) (le_min (by norm_num) (by positivity))

lemma continuous_h13B (a ρ v : ℝ) (hv : 0 < v) : Continuous (h13B a ρ v) := by
  unfold h13B
  have hs : Continuous fun Y : ℝ => Real.sqrt (v ^ 2 + Y ^ 2) := by fun_prop
  have hs0 : ∀ Y : ℝ, Real.sqrt (v ^ 2 + Y ^ 2) ≠ 0 := fun Y => (sqrt_vY_pos hv Y).ne'
  exact (((continuous_const.mul (hs.rpow_const fun Y => Or.inl (hs0 Y))).mul
    (continuous_const.min (continuous_const.mul hs))).mul
    (continuous_const.min (continuous_const.div hs hs0)))

/-- Pointwise bound of Case B by the power-law envelope
`sqrt(a rho) min(8 pi^2 a rho^2 |Y|^{-1/2}, 4 pi rho |Y|^{-3/2})`. -/
lemma h13B_le_minRpow {a ρ v : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hv : 0 < v) {Y : ℝ} (hY : Y ≠ 0) :
    h13B a ρ v Y ≤ Real.sqrt (a * ρ) * minRpow (8 * π ^ 2 * a * ρ ^ 2) (4 * π * ρ) Y := by
  unfold h13B minRpow
  set s := Real.sqrt (v ^ 2 + Y ^ 2) with hs
  have hspos : 0 < s := sqrt_vY_pos hv Y
  have hYs : |Y| ≤ s := abs_le_sqrt_vY v Y
  have hYpos : 0 < |Y| := abs_pos.mpr hY
  have hr1 : s ^ (-(1 / 2 : ℝ)) ≤ |Y| ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hYpos hYs (by norm_num)
  have hr3 : s ^ (-(3 / 2 : ℝ)) ≤ |Y| ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hYpos hYs (by norm_num)
  have hs12 : 0 ≤ s ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hspos.le _
  have hm1 : 0 ≤ min 2 (4 * π * a * ρ * s) := le_min (by norm_num) (by positivity)
  have hm2 : 0 ≤ min 2 (2 * π * ρ / s) := le_min (by norm_num) (by positivity)
  have hsplit : s ^ (-(1 / 2 : ℝ)) * (2 * π * ρ / s) = 2 * π * ρ * s ^ (-(3 / 2 : ℝ)) := by
    rw [show (-(3 / 2 : ℝ)) = -(1 / 2 : ℝ) + (-1) by norm_num, Real.rpow_add hspos,
      Real.rpow_neg_one]
    field_simp
  have e1 : s ^ (-(1 / 2 : ℝ)) * ((4 * π * a * ρ * s) * (2 * π * ρ / s)) =
      8 * π ^ 2 * a * ρ ^ 2 * s ^ (-(1 / 2 : ℝ)) := by
    field_simp
    ring
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine le_min ?_ ?_
  · calc s ^ (-(1 / 2 : ℝ)) * (min 2 (4 * π * a * ρ * s) * min 2 (2 * π * ρ / s))
        ≤ s ^ (-(1 / 2 : ℝ)) * ((4 * π * a * ρ * s) * (2 * π * ρ / s)) := by
          gcongr
          · exact min_le_right _ _
          · exact min_le_right _ _
      _ = 8 * π ^ 2 * a * ρ ^ 2 * s ^ (-(1 / 2 : ℝ)) := e1
      _ ≤ 8 * π ^ 2 * a * ρ ^ 2 * |Y| ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hr1 (by positivity)
  · calc s ^ (-(1 / 2 : ℝ)) * (min 2 (4 * π * a * ρ * s) * min 2 (2 * π * ρ / s))
        ≤ s ^ (-(1 / 2 : ℝ)) * (2 * (2 * π * ρ / s)) := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
      _ = 4 * π * ρ * s ^ (-(3 / 2 : ℝ)) := by rw [← mul_assoc, mul_comm _ 2, mul_assoc, hsplit]; ring
      _ ≤ 4 * π * ρ * |Y| ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hr3 (by positivity)

/-- The real-variable core of Case B of `isl:eq-H13`: if `phi <= E` everywhere,
`int h13B e^phi dY <= 254 a rho^2 e^E` (`= 127 t_L e^E`, `t_L = 2 a rho^2`). -/
theorem coreB {a ρ v E : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hv : 0 < v) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hE : ∀ Y, φ Y ≤ E) :
    Integrable (fun Y => h13B a ρ v Y * Real.exp (φ Y)) ∧
      ∫ Y, h13B a ρ v Y * Real.exp (φ Y) ≤ 254 * a * ρ ^ 2 * Real.exp E := by
  have hFc : Continuous fun Y => h13B a ρ v Y * Real.exp (φ Y) :=
    (continuous_h13B a ρ v hv).mul (Real.continuous_exp.comp hφc)
  have hFnn : ∀ Y, 0 ≤ h13B a ρ v Y * Real.exp (φ Y) := fun Y =>
    mul_nonneg (h13B_nonneg ha.le hρ.le hv Y) (Real.exp_pos _).le
  obtain ⟨hMi, hMb⟩ := integral_min_rpow (α := 8 * π ^ 2 * a * ρ ^ 2) (β := 4 * π * ρ)
    (by positivity) (by positivity)
  have hM0i : Integrable fun Y => Real.sqrt (a * ρ) * minRpow (8 * π ^ 2 * a * ρ ^ 2) (4 * π * ρ) Y :=
    hMi.const_mul _
  have hM0b : ∫ Y, Real.sqrt (a * ρ) * minRpow (8 * π ^ 2 * a * ρ ^ 2) (4 * π * ρ) Y ≤
      254 * a * ρ ^ 2 := by
    rw [integral_const_mul]
    have hs := (Real.sqrt_mul (by positivity : 0 ≤ a * ρ)
      (8 * π ^ 2 * a * ρ ^ 2 * (4 * π * ρ))).symm
    have h1 : Real.sqrt (8 * π ^ 2 * a * ρ ^ 2 * (4 * π * ρ)) ≤ 317 / 10 * Real.sqrt (a * ρ ^ 3) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      have hpi := Real.pi_lt_d2
      have hp0 := Real.pi_pos
      have h3 : π ^ 3 ≤ 3.15 ^ 3 := pow_le_pow_left₀ hp0.le hpi.le 3
      nlinarith [mul_pos ha (pow_pos hρ 3)]
    have h2 : Real.sqrt (a * ρ) * Real.sqrt (a * ρ ^ 3) = a * ρ ^ 2 := by
      rw [← Real.sqrt_mul (by positivity), show a * ρ * (a * ρ ^ 3) = (a * ρ ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    calc Real.sqrt (a * ρ) * ∫ Y, minRpow (8 * π ^ 2 * a * ρ ^ 2) (4 * π * ρ) Y
        ≤ Real.sqrt (a * ρ) * (8 * Real.sqrt (8 * π ^ 2 * a * ρ ^ 2 * (4 * π * ρ))) :=
          mul_le_mul_of_nonneg_left hMb (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (a * ρ) * (8 * (317 / 10 * Real.sqrt (a * ρ ^ 3))) := by gcongr
      _ = 8 * 317 / 10 * (Real.sqrt (a * ρ) * Real.sqrt (a * ρ ^ 3)) := by ring
      _ = 8 * 317 / 10 * (a * ρ ^ 2) := by rw [h2]
      _ ≤ 254 * a * ρ ^ 2 := by nlinarith [mul_pos ha (pow_pos hρ 2)]
  have hne : ∀ᵐ Y : ℝ ∂volume, Y ≠ 0 := by
    simpa using (Set.countable_singleton (0 : ℝ)).ae_notMem volume
  have hF_le : ∀ Y : ℝ, Y ≠ 0 → h13B a ρ v Y * Real.exp (φ Y) ≤
      Real.sqrt (a * ρ) * minRpow (8 * π ^ 2 * a * ρ ^ 2) (4 * π * ρ) Y * Real.exp E := fun Y hY =>
    mul_le_mul (h13B_le_minRpow ha hρ hv hY) (Real.exp_le_exp.mpr (hE Y)) (Real.exp_pos _).le
      (mul_nonneg (Real.sqrt_nonneg _) (minRpow_nonneg (by positivity) (by positivity) Y))
  have hFint : Integrable fun Y => h13B a ρ v Y * Real.exp (φ Y) :=
    Integrable.mono' (hM0i.mul_const (Real.exp E)) hFc.aestronglyMeasurable
      (by filter_upwards [hne] with Y hY
          rw [Real.norm_of_nonneg (hFnn Y)]
          exact hF_le Y hY)
  refine ⟨hFint, ?_⟩
  calc ∫ Y, h13B a ρ v Y * Real.exp (φ Y)
      ≤ ∫ Y, Real.sqrt (a * ρ) * minRpow (8 * π ^ 2 * a * ρ ^ 2) (4 * π * ρ) Y * Real.exp E :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall hFnn) (hM0i.mul_const _)
          (by filter_upwards [hne] with Y hY using hF_le Y hY)
    _ = (∫ Y, Real.sqrt (a * ρ) * minRpow (8 * π ^ 2 * a * ρ ^ 2) (4 * π * ρ) Y) * Real.exp E :=
        integral_mul_const _ _
    _ ≤ (254 * a * ρ ^ 2) * Real.exp E :=
        mul_le_mul_of_nonneg_right hM0b (Real.exp_pos _).le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.coreA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.coreA

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.coreB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.coreB

end FormalResearch.ModularBootstrap.Spin.SpinZ
