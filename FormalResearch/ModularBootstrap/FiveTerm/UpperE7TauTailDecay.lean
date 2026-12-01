module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailSum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailCells
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceMomB
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Ray

/-!
# FIVE-U package E7, part 92: exponential decay of the tail kernel `realLogT` (step G2 of `TauTailReg`)

Write `q(z) = exp(-(π z))`.  The closed form `𝔥(z) = log tanh(π z/2) = log(1 - q) - log(1 + q)` gives, for `z ≥ δ > 0`
with `q₀ = exp(-(π δ)) < 1`:

* `|𝔥(z)| ≤ 2 q(z)/(1 - q₀)` (`abs_combH_le`); for `δ = 1/2`, `|𝔥(z)| ≤ 3 exp(-π z)` (`abs_combH_half`);
* `𝔥'(z) = 2π q/(1 - q²)`, so `0 ≤ 𝔥'(z) ≤ 2π q(z)/(1 - q₀²)` (`combHDeriv_le`); for `δ = 1/2`, `|𝔥'(z)| ≤ 4π exp(-π z)`.

For `0 < x`, `x + δ ≤ y` (the gap is a hypothesis: `tail_cells` only gives a separation `θ (y - ξ_*)` with a window-dependent `θ`):

* `realLogT_nonpos`: `realLogT x y ≤ 0`;
* `realLogT_abs_le`: `|realLogT x y| ≤ 4/(1 - q₀) · exp(-π(y - x))`, and `|realLogTx x y| ≤ 2π/(1 - q₀²) · exp(-π(y - x))`;
  both are at most a constant times `exp(-π(y - x)/2)` (a weaker form, the one written in the notes).
* `realLogT_integrable` (`IntegrableOn (2 M_c' realLogT x) (Ioi Y_c)`, and the same for `realLogTx`), with `|M_c'(y)| ≤ C c (1 + y)`
  from `UpperE1.ray_bounds` (for `Y_c ≥ ξ_* + r₀`) and `1 + y ≤ e^y`.
* `tail_cell_summable`: the cell integrals `∫_{cell(2N+1+m)} realLogT x (χ^sh t) dt` are summable, from the change of variables
  `chiSh_cov_Ioc` (the cells are nonpositive with partial sums bounded below by `∫_{Ioi Y_c} 2 M_c' realLogT x`).

Class: proved (all statements are unconditional on `ν_0`, with the named hypotheses `Y_c ≥ ξ_* + r₀`, `x + δ ≤ Y_c` made explicit).
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6

/-- `q(z) = exp(-(π z))`. -/
noncomputable def expDecayQ (z : ℝ) : ℝ := Real.exp (-(π * z))

lemma expDecayQ_pos (z : ℝ) : 0 < expDecayQ z := Real.exp_pos _

lemma expDecayQ_lt_one {z : ℝ} (hz : 0 < z) : expDecayQ z < 1 := by
  unfold expDecayQ
  rw [← Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  have := mul_pos Real.pi_pos hz
  linarith

lemma expDecayQ_anti {z δ : ℝ} (h : δ ≤ z) : expDecayQ z ≤ expDecayQ δ := by
  unfold expDecayQ
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left h Real.pi_pos.le
  linarith

/-- `tanh(π z/2) = (1 - q)/(1 + q)`. -/
lemma tanh_half_eq (z : ℝ) : Real.tanh (π * z / 2) = (1 - expDecayQ z) / (1 + expDecayQ z) := by
  set u : ℝ := π * z / 2 with hu
  have hq : expDecayQ z = Real.exp (-u) ^ 2 := by
    unfold expDecayQ
    rw [← Real.exp_nat_mul]
    congr 1
    rw [hu]; push_cast; ring
  have hE : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  rw [hq, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  set E := Real.exp u
  set t := Real.exp (-u)
  have ht : 0 < t := Real.exp_pos _
  have hE0 : 0 < E := Real.exp_pos _
  have h1 : (E + t) ≠ 0 := by positivity
  have h2 : (1 + t ^ 2) ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ (two_ne_zero), div_eq_div_iff h1 h2]
  linear_combination (2 * t) * hE

lemma combH_eq_log_sub {z : ℝ} (hz : 0 < z) :
    combH z = Real.log (1 - expDecayQ z) - Real.log (1 + expDecayQ z) := by
  have hq1 := expDecayQ_lt_one hz
  have hq0 := expDecayQ_pos z
  unfold combH
  rw [tanh_half_eq, Real.log_div (sub_pos.mpr hq1).ne' (by linarith : (0 : ℝ) < 1 + expDecayQ z).ne']

lemma combH_le_neg {z : ℝ} (hz : 0 < z) : combH z ≤ -expDecayQ z := by
  rw [combH_eq_log_sub hz]
  have h1 := Real.log_le_sub_one_of_pos (sub_pos.mpr (expDecayQ_lt_one hz))
  have h2 := Real.log_nonneg (by linarith [expDecayQ_pos z] : (1 : ℝ) ≤ 1 + expDecayQ z)
  linarith

/-- `|𝔥(z)| ≤ 2 q(z)/(1 - q(δ))` for `z ≥ δ > 0`. -/
lemma abs_combH_le {z δ : ℝ} (hδ : 0 < δ) (hz : δ ≤ z) :
    |combH z| ≤ 2 / (1 - expDecayQ δ) * expDecayQ z := by
  have hzpos : 0 < z := hδ.trans_le hz
  have hq0 : 0 < expDecayQ z := expDecayQ_pos z
  have hqq0 : expDecayQ z ≤ expDecayQ δ := expDecayQ_anti hz
  have hq0lt : expDecayQ δ < 1 := expDecayQ_lt_one hδ
  have hq1 : expDecayQ z < 1 := expDecayQ_lt_one hzpos
  have hs : 0 < 1 - expDecayQ δ := by linarith
  have hM : 1 ≤ 1 / (1 - expDecayQ δ) := by rw [le_div_iff₀ hs]; linarith
  have hinv : 1 / (1 - expDecayQ z) ≤ 1 / (1 - expDecayQ δ) :=
    one_div_le_one_div_of_le hs (by linarith)
  have hlog1 : 1 - (1 - expDecayQ z)⁻¹ ≤ Real.log (1 - expDecayQ z) :=
    Real.one_sub_inv_le_log_of_pos (sub_pos.mpr hq1)
  have hlog2 : Real.log (1 + expDecayQ z) ≤ expDecayQ z := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + expDecayQ z)
    linarith
  have hlog3 : 0 ≤ Real.log (1 + expDecayQ z) := Real.log_nonneg (by linarith)
  have hinv' : (1 - expDecayQ z)⁻¹ = 1 / (1 - expDecayQ z) := by rw [one_div]
  have hA : expDecayQ z * (1 / (1 - expDecayQ z)) ≤ expDecayQ z * (1 / (1 - expDecayQ δ)) :=
    mul_le_mul_of_nonneg_left hinv hq0.le
  have hB : expDecayQ z ≤ expDecayQ z * (1 / (1 - expDecayQ δ)) := by
    nlinarith
  have hC : 2 / (1 - expDecayQ δ) * expDecayQ z = 2 * (expDecayQ z * (1 / (1 - expDecayQ δ))) := by ring
  have hne : 1 - expDecayQ z ≠ 0 := (sub_pos.mpr hq1).ne'
  have hu : (1 / (1 - expDecayQ z)) * (1 - expDecayQ z) = 1 := one_div_mul_cancel hne
  have hid : 1 - 1 / (1 - expDecayQ z) = -(expDecayQ z * (1 / (1 - expDecayQ z))) := by
    linear_combination (-1 : ℝ) * hu
  rw [hinv'] at hlog1
  have hlog4 : Real.log (1 - expDecayQ z) ≤ -expDecayQ z := by
    have := Real.log_le_sub_one_of_pos (sub_pos.mpr hq1)
    linarith
  have hQ : 0 ≤ expDecayQ z * (1 / (1 - expDecayQ δ)) := by positivity
  rw [combH_eq_log_sub hzpos, hC]
  rw [abs_le]
  constructor <;> linarith

/-- `𝔥'(z) = 2π q/(1 - q²)`. -/
lemma combHDeriv_eq {z : ℝ} (hz : 0 < z) :
    combHDeriv z = 2 * π * expDecayQ z / (1 - expDecayQ z ^ 2) := by
  have hq0 : 0 < expDecayQ z := expDecayQ_pos z
  have hq1 : expDecayQ z < 1 := expDecayQ_lt_one hz
  have hE : Real.exp (π * z) * expDecayQ z = 1 := by
    unfold expDecayQ; rw [← Real.exp_add]; simp
  have hE' : Real.exp (π * z) * Real.exp (-(π * z)) = 1 := by rw [← Real.exp_add]; simp
  have hsh : Real.sinh (π * z) = (1 - expDecayQ z ^ 2) / (2 * expDecayQ z) := by
    rw [Real.sinh_eq]
    show (Real.exp (π * z) - Real.exp (-(π * z))) / 2 =
      (1 - Real.exp (-(π * z)) ^ 2) / (2 * Real.exp (-(π * z)))
    rw [div_eq_div_iff two_ne_zero (by positivity)]
    linear_combination (2 : ℝ) * hE'
  unfold combHDeriv
  rw [hsh]
  have hd : 1 - expDecayQ z ^ 2 ≠ 0 := by nlinarith
  field_simp

lemma combHDeriv_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ combHDeriv z := by
  unfold combHDeriv
  exact div_nonneg Real.pi_pos.le (Real.sinh_pos_iff.mpr (by positivity)).le

/-- `0 ≤ 𝔥'(z) ≤ 2π q(z)/(1 - q(δ)²)` for `z ≥ δ > 0`. -/
lemma combHDeriv_le {z δ : ℝ} (hδ : 0 < δ) (hz : δ ≤ z) :
    combHDeriv z ≤ 2 * π / (1 - expDecayQ δ ^ 2) * expDecayQ z := by
  have hzpos : 0 < z := hδ.trans_le hz
  have hq0 : 0 < expDecayQ z := expDecayQ_pos z
  have hqq0 : expDecayQ z ≤ expDecayQ δ := expDecayQ_anti hz
  have hq0lt : expDecayQ δ < 1 := expDecayQ_lt_one hδ
  have hs : 0 < 1 - expDecayQ δ ^ 2 := by nlinarith
  have hs' : 1 - expDecayQ δ ^ 2 ≤ 1 - expDecayQ z ^ 2 := by nlinarith
  rw [combHDeriv_eq hzpos]
  have h1 : 2 * π * expDecayQ z / (1 - expDecayQ z ^ 2) ≤ 2 * π * expDecayQ z / (1 - expDecayQ δ ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hs hs'
  calc 2 * π * expDecayQ z / (1 - expDecayQ z ^ 2) ≤ 2 * π * expDecayQ z / (1 - expDecayQ δ ^ 2) := h1
    _ = 2 * π / (1 - expDecayQ δ ^ 2) * expDecayQ z := by ring

/-- `exp(π/2) ≥ 3`, so `q(1/2) ≤ 1/3`. -/
lemma expDecayQ_half_le : expDecayQ (1 / 2) ≤ 1 / 3 := by
  have h4 : 1 + π / 4 ≤ Real.exp (π / 4) := by
    linarith [Real.add_one_le_exp (π / 4)]
  have hsq : Real.exp (π / 4) * Real.exp (π / 4) = Real.exp (π / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hpi := Real.pi_gt_three
  have h3 : 3 ≤ Real.exp (π * (1 / 2)) := by
    rw [show π * (1 / 2) = π / 2 by ring, ← hsq]
    nlinarith
  unfold expDecayQ
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h3

/-- **G2(1)**: `|𝔥(z)| ≤ 3 exp(-π z)` for `z ≥ 1/2`. -/
theorem abs_combH_half {z : ℝ} (hz : 1 / 2 ≤ z) : |combH z| ≤ 3 * Real.exp (-(π * z)) := by
  have h := abs_combH_le (δ := 1 / 2) (by norm_num) hz
  have hc : 2 / (1 - expDecayQ (1 / 2)) ≤ 3 := by
    rw [div_le_iff₀ (by linarith [expDecayQ_half_le])]
    linarith [expDecayQ_half_le]
  have hq : 0 ≤ expDecayQ z := (expDecayQ_pos z).le
  calc |combH z| ≤ 2 / (1 - expDecayQ (1 / 2)) * expDecayQ z := h
    _ ≤ 3 * expDecayQ z := mul_le_mul_of_nonneg_right hc hq
    _ = 3 * Real.exp (-(π * z)) := rfl

/-- **G2(1), first derivative**: `|𝔥'(z)| ≤ 4π exp(-π z)` for `z ≥ 1/2`. -/
theorem abs_combHDeriv_half {z : ℝ} (hz : 1 / 2 ≤ z) :
    |combHDeriv z| ≤ 4 * π * Real.exp (-(π * z)) := by
  have hzpos : 0 < z := by linarith
  rw [abs_of_nonneg (combHDeriv_nonneg hzpos)]
  have h := combHDeriv_le (δ := 1 / 2) (by norm_num) hz
  have hq0 : expDecayQ (1 / 2) ^ 2 ≤ 1 / 9 := by
    have := expDecayQ_pos (1 / 2)
    nlinarith [expDecayQ_half_le]
  have hc : 2 * π / (1 - expDecayQ (1 / 2) ^ 2) ≤ 4 * π := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hq : 0 ≤ expDecayQ z := (expDecayQ_pos z).le
  calc combHDeriv z ≤ 2 * π / (1 - expDecayQ (1 / 2) ^ 2) * expDecayQ z := h
    _ ≤ 4 * π * expDecayQ z := mul_le_mul_of_nonneg_right hc hq
    _ = 4 * π * Real.exp (-(π * z)) := rfl

/-! ### Decay of `realLogT` and `realLogTx` -/

/-- `realLogT x y = 𝔥(y - x) + 𝔥(x + y)` for `0 < x < y`. -/
lemma realLogT_formula {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    realLogT x y = combH (y - x) + combH (x + y) := by
  rw [realLogT_eq_combH hx.le (by linarith) (ne_of_gt hxy), abs_sub_comm, abs_of_pos (sub_pos.mpr hxy)]

/-- **G2(2)**: sign and exponential decay of `realLogT x y` and `∂_x realLogT x y` for `y ≥ x + δ`. -/
theorem realLogT_decay {x y δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hxy : x + δ ≤ y) :
    realLogT x y ≤ 0 ∧
      |realLogT x y| ≤ 4 / (1 - expDecayQ δ) * expDecayQ (y - x) ∧
      |realLogTx x y| ≤ 2 * π / (1 - expDecayQ δ ^ 2) * expDecayQ (y - x) := by
  have hyx : 0 < y - x := by linarith
  have hsum : 0 < x + y := by linarith
  have hlt : x < y := by linarith
  have hd1 : δ ≤ y - x := by linarith
  have hd2 : y - x ≤ x + y := by linarith
  have hq2 : expDecayQ (x + y) ≤ expDecayQ (y - x) := expDecayQ_anti hd2
  have hR := realLogT_formula hx hlt
  have hA := abs_combH_le hδ hd1
  have hB := abs_combH_le hδ (by linarith : δ ≤ x + y)
  have hN1 := combH_le_neg hyx
  have hN2 := combH_le_neg hsum
  have hq0 := expDecayQ_pos (y - x)
  have hq3 := expDecayQ_pos (x + y)
  have hC : 0 < 1 - expDecayQ δ := by linarith [expDecayQ_lt_one hδ]
  refine ⟨?_, ?_, ?_⟩
  · rw [hR]; linarith
  · rw [hR]
    have hk : 2 / (1 - expDecayQ δ) * expDecayQ (x + y) ≤ 2 / (1 - expDecayQ δ) * expDecayQ (y - x) :=
      mul_le_mul_of_nonneg_left hq2 (by positivity)
    have hk2 : 4 / (1 - expDecayQ δ) * expDecayQ (y - x) =
        2 / (1 - expDecayQ δ) * expDecayQ (y - x) + 2 / (1 - expDecayQ δ) * expDecayQ (y - x) := by ring
    calc |combH (y - x) + combH (x + y)| ≤ |combH (y - x)| + |combH (x + y)| := abs_add_le _ _
      _ ≤ 2 / (1 - expDecayQ δ) * expDecayQ (y - x) + 2 / (1 - expDecayQ δ) * expDecayQ (y - x) := by
          linarith
      _ = 4 / (1 - expDecayQ δ) * expDecayQ (y - x) := by ring
  · unfold realLogTx
    have ha := combHDeriv_le hδ (by linarith : δ ≤ x + y)
    have hb := combHDeriv_le hδ hd1
    have hn1 := combHDeriv_nonneg hsum
    have hn2 := combHDeriv_nonneg hyx
    have hDpos : 0 ≤ 2 * π / (1 - expDecayQ δ ^ 2) := by
      have : 0 < 1 - expDecayQ δ ^ 2 := by nlinarith [expDecayQ_lt_one hδ, expDecayQ_pos δ]
      exact div_nonneg (by positivity) this.le
    have hm : 2 * π / (1 - expDecayQ δ ^ 2) * expDecayQ (x + y) ≤
        2 * π / (1 - expDecayQ δ ^ 2) * expDecayQ (y - x) :=
      mul_le_mul_of_nonneg_left hq2 hDpos
    rw [abs_le]
    constructor <;> nlinarith

/-- `realLogT x y ≤ 0` for `y ≥ x + δ`. -/
theorem realLogT_nonpos {x y δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hxy : x + δ ≤ y) : realLogT x y ≤ 0 :=
  (realLogT_decay hx hδ hxy).1

/-- The `exp(-π(y-x)/2)` form of the decay (weaker than the one proved above). -/
theorem realLogT_decay_half {x y δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hxy : x + δ ≤ y) :
    |realLogT x y| + |realLogTx x y| ≤
      (4 / (1 - expDecayQ δ) + 2 * π / (1 - expDecayQ δ ^ 2)) *
        Real.exp (-(π * (y - x)) / 2) := by
  obtain ⟨-, h1, h2⟩ := realLogT_decay hx hδ hxy
  have hpow : Real.exp (-(π * (y - x))) ≤ Real.exp (-(π * (y - x)) / 2) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ π * (y - x) := mul_nonneg Real.pi_pos.le (by linarith)
    linarith
  have hC1 : 0 ≤ 4 / (1 - expDecayQ δ) := by
    have : 0 < 1 - expDecayQ δ := by linarith [expDecayQ_lt_one hδ]
    exact div_nonneg (by norm_num) this.le
  have hC2 : 0 ≤ 2 * π / (1 - expDecayQ δ ^ 2) := by
    have : 0 < 1 - expDecayQ δ ^ 2 := by nlinarith [expDecayQ_lt_one hδ, expDecayQ_pos δ]
    exact div_nonneg (by positivity) this.le
  have hq : expDecayQ (y - x) = Real.exp (-(π * (y - x))) := rfl
  rw [hq] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left hpow hC1, mul_le_mul_of_nonneg_left hpow hC2]

/-! ### Integrability on the tail `(Y_c, ∞)` (G2(3)) -/

lemma continuous_tanh_real : Continuous Real.tanh := by
  have h : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun t => (Real.cosh_pos t).ne')

lemma measurable_combH : Measurable combH := by
  unfold combH
  exact Real.measurable_log.comp
    ((continuous_tanh_real.measurable).comp ((measurable_const.mul measurable_id).div_const 2))

lemma measurable_combHDeriv : Measurable combHDeriv := by
  unfold combHDeriv
  exact measurable_const.div (Real.continuous_sinh.measurable.comp (measurable_const.mul measurable_id))

lemma realLogT_aesm {x Yc : ℝ} (hx : 0 < x) (hYx : x < Yc) :
    AEStronglyMeasurable (realLogT x) (volume.restrict (Ioi Yc)) := by
  have hmeas : Measurable (fun y : ℝ => combH (y - x) + combH (x + y)) :=
    (measurable_combH.comp (measurable_id.sub_const x)).add
      (measurable_combH.comp (measurable_const.add measurable_id))
  refine hmeas.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_)
  have hy' : x < y := hYx.trans (Set.mem_Ioi.mp hy)
  exact (realLogT_formula hx hy').symm

/-- An exponential-type bound `|f y| ≤ K (1+y) e^{-π(y-x)}` on `(Y_c, ∞)` gives integrability there. -/
lemma integrableOn_Ioi_of_exp_bound {f : ℝ → ℝ} {Yc x K : ℝ} (hK : 0 ≤ K)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi Yc)))
    (hb : ∀ y : ℝ, Yc < y → |f y| ≤ K * (1 + y) * Real.exp (-(π * (y - x)))) :
    IntegrableOn f (Ioi Yc) := by
  have hpi : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
  have hint : IntegrableOn (fun y : ℝ => (K * Real.exp (π * x)) * Real.exp (-(π - 1) * y)) (Ioi Yc) :=
    (exp_neg_integrableOn_Ioi Yc (by linarith : (0 : ℝ) < π - 1)).const_mul _
  refine hint.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' : Yc < y := Set.mem_Ioi.mp hy
  rw [Real.norm_eq_abs]
  have hexp : Real.exp y * Real.exp (-(π * (y - x))) = Real.exp (π * x) * Real.exp (-(π - 1) * y) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h2 : 0 ≤ Real.exp (-(π * (y - x))) := (Real.exp_pos _).le
  calc |f y| ≤ K * (1 + y) * Real.exp (-(π * (y - x))) := hb y hy'
    _ ≤ K * Real.exp y * Real.exp (-(π * (y - x))) := by
        have := mul_le_mul_of_nonneg_left h1 hK
        nlinarith [mul_le_mul_of_nonneg_right this h2]
    _ = (K * Real.exp (π * x)) * Real.exp (-(π - 1) * y) := by
        rw [show K * Real.exp y * Real.exp (-(π * (y - x))) =
          K * (Real.exp y * Real.exp (-(π * (y - x)))) by ring, hexp]
        ring

/-- **G2(3)**: integrability of `y ↦ 2 M_c'(y) realLogT x y` and `y ↦ 2 M_c'(y) ∂_x realLogT x y` on `(Y_c, ∞)`.
Hypotheses: `c ≥ c₁` (ray bounds `UpperE1.ray_bounds` for the fixed `r₀`), `ξ_* + r₀ ≤ Y_c` (so the ray bounds hold on the
whole tail), and the gap `x + δ ≤ Y_c`. -/
theorem realLogT_integrable (P : CutoffParams) {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x Yc δ : ℝ, 0 < x → 0 < δ →
      xiStar + r0 ≤ Yc → x + δ ≤ Yc →
      IntegrableOn (fun y => 2 * deriv (Mc P c) y * realLogT x y) (Ioi Yc) ∧
      IntegrableOn (fun y => 2 * deriv (Mc P c) y * realLogTx x y) (Ioi Yc) := by
  obtain ⟨C, hC, c1, hc1, hray⟩ := UpperE1.ray_bounds P hr0
  refine ⟨C, hC, c1, hc1, fun c hc x Yc δ hx hδ hYr hxY => ?_⟩
  have hcpos : 0 < c := by linarith
  have hC0 : 0 < C := by linarith
  have hYpos : x < Yc := by linarith
  have hQ : 0 < 1 - expDecayQ δ := by linarith [expDecayQ_lt_one hδ]
  have hQ2 : 0 < 1 - expDecayQ δ ^ 2 := by nlinarith [expDecayQ_lt_one hδ, expDecayQ_pos δ]
  -- the derivative of `Mc` on the tail
  have hd : ∀ y : ℝ, Yc < y → |deriv (Mc P c) y| ≤ C * (c * (1 + y)) := by
    intro y hy
    obtain ⟨h1, h2, -⟩ := hray c hc y (by linarith)
    have hpos : 0 ≤ c * (1 + y) := mul_nonneg hcpos.le (by linarith)
    have hlo : 0 ≤ C⁻¹ * (c * (1 + y)) := mul_nonneg (inv_nonneg.mpr hC0.le) hpos
    have hup : 0 ≤ C * (c * (1 + y)) := mul_nonneg hC0.le hpos
    rw [abs_le]; constructor <;> linarith
  have hmeasD : Measurable (fun y : ℝ => 2 * deriv (Mc P c) y) :=
    measurable_const.mul (measurable_deriv (Mc P c))
  have hpos1 : 0 ≤ C * c := by positivity
  refine ⟨?_, ?_⟩
  · -- the `realLogT` kernel
    refine integrableOn_Ioi_of_exp_bound (x := x) (K := 2 * C * c * (4 / (1 - expDecayQ δ)))
      (by positivity) (hmeasD.aestronglyMeasurable.mul (realLogT_aesm hx hYpos)) ?_
    intro y hy
    obtain ⟨-, hRb, -⟩ := realLogT_decay hx hδ (by linarith : x + δ ≤ y)
    have hup : 0 ≤ C * (c * (1 + y)) := mul_nonneg hC0.le (mul_nonneg hcpos.le (by linarith))
    have habs : |2 * deriv (Mc P c) y * realLogT x y| = 2 * |deriv (Mc P c) y| * |realLogT x y| := by
      rw [abs_mul, abs_mul]; norm_num
    rw [habs]
    calc 2 * |deriv (Mc P c) y| * |realLogT x y|
        ≤ 2 * (C * (c * (1 + y))) * (4 / (1 - expDecayQ δ) * expDecayQ (y - x)) :=
          mul_le_mul (by linarith [hd y hy]) hRb (abs_nonneg _) (by linarith)
      _ = 2 * C * c * (4 / (1 - expDecayQ δ)) * (1 + y) * Real.exp (-(π * (y - x))) := by
          show _ = _ * (1 + y) * expDecayQ (y - x)
          ring
  · -- the `x`-derivative kernel
    refine integrableOn_Ioi_of_exp_bound (x := x) (K := 2 * C * c * (2 * π / (1 - expDecayQ δ ^ 2)))
      (by positivity) (hmeasD.aestronglyMeasurable.mul ?_) ?_
    · have hmx : Measurable (fun y : ℝ => combHDeriv (x + y) - combHDeriv (y - x)) :=
        (measurable_combHDeriv.comp (measurable_const.add measurable_id)).sub
          (measurable_combHDeriv.comp (measurable_id.sub_const x))
      exact hmx.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun y _ => rfl)
    intro y hy
    obtain ⟨-, -, hRb⟩ := realLogT_decay hx hδ (by linarith : x + δ ≤ y)
    have hup : 0 ≤ C * (c * (1 + y)) := mul_nonneg hC0.le (mul_nonneg hcpos.le (by linarith))
    have habs : |2 * deriv (Mc P c) y * realLogTx x y| = 2 * |deriv (Mc P c) y| * |realLogTx x y| := by
      rw [abs_mul, abs_mul]; norm_num
    rw [habs]
    calc 2 * |deriv (Mc P c) y| * |realLogTx x y|
        ≤ 2 * (C * (c * (1 + y))) * (2 * π / (1 - expDecayQ δ ^ 2) * expDecayQ (y - x)) :=
          mul_le_mul (by linarith [hd y hy]) hRb (abs_nonneg _) (by linarith)
      _ = 2 * C * c * (2 * π / (1 - expDecayQ δ ^ 2)) * (1 + y) * Real.exp (-(π * (y - x))) := by
          show _ = _ * (1 + y) * expDecayQ (y - x)
          ring

/-! ### Summability of the cell integrals (G2(4)) -/

/-- `realLogT x` is continuous at every `z > x` (through the closed form). -/
lemma realLogT_continuousAt {x z : ℝ} (hx : 0 < x) (hz : x < z) : ContinuousAt (realLogT x) z := by
  have hz0 : 0 < z := hx.trans hz
  have hev : realLogT x =ᶠ[𝓝 z] fun w => combH (w - x) + combH (x + w) := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact realLogT_formula hx (Set.mem_Ioi.mp hw)
  have c1 : ContinuousAt (fun w => combH (w - x)) z := by
    have h := (hasDerivAt_combH (sub_pos.mpr hz)).continuousAt
    have hf : ContinuousAt (fun w : ℝ => w - x) z := by fun_prop
    exact ContinuousAt.comp (f := fun w : ℝ => w - x) (x := z) h hf
  have c2 : ContinuousAt (fun w => combH (x + w)) z := by
    have h := (hasDerivAt_combH (by linarith : 0 < x + z)).continuousAt
    have hf : ContinuousAt (fun w : ℝ => x + w) z := by fun_prop
    exact ContinuousAt.comp (f := fun w : ℝ => x + w) (x := z) h hf
  exact (c1.add c2).congr_of_eventuallyEq hev

/-- The kernel `y ↦ realLogT x (max y Y_c)`, continuous on all of `ℝ` (it is constant below `Y_c`). -/
noncomputable def gtail (x Yc y : ℝ) : ℝ := realLogT x (max y Yc)

lemma gtail_continuousAt {x Yc : ℝ} (hx : 0 < x) (hYx : x < Yc) (y : ℝ) : ContinuousAt (gtail x Yc) y :=
  ContinuousAt.comp (f := fun w : ℝ => max w Yc) (x := y)
    (realLogT_continuousAt hx (lt_of_lt_of_le hYx (le_max_right y Yc)))
    (by fun_prop : ContinuousAt (fun w : ℝ => max w Yc) y)

lemma gtail_eq {x Yc y : ℝ} (hy : Yc ≤ y) : gtail x Yc y = realLogT x y := by
  unfold gtail; rw [max_eq_left hy]

/-- `χ^sh` is continuous and strictly increasing on `[1, ∞)` (for `c` large). -/
lemma chiSh_facts (P : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    (∀ a : ℝ, 3 / 4 < a → ContinuousAt (chiSh P c) a) ∧ StrictMonoOn (chiSh P c) (Ici 1) := by
  obtain ⟨c1, hc1, hcal⟩ := UpperE2.chiSh_calculus P
  refine ⟨c1, hc1, fun c hc => ?_⟩
  obtain ⟨hD, hpos⟩ := hcal c hc
  refine ⟨fun a ha => (hD a ha).1.continuousAt, ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · intro a ha
    exact ((hD a (by linarith [Set.mem_Ici.mp ha])).1.continuousAt).continuousWithinAt
  · intro a ha
    rw [interior_Ici] at ha
    rw [(hD a (by linarith [Set.mem_Ioi.mp ha])).1.deriv]
    exact hpos a (le_of_lt (Set.mem_Ioi.mp ha))

/-- Interval integrability of a function continuous on `(3/4, ∞)`, on intervals in `[1, ∞)`. -/
lemma ii_of_cont {F : ℝ → ℝ} {u v : ℝ} (hF : ∀ a : ℝ, 3 / 4 < a → ContinuousAt F a) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    IntervalIntegrable F volume u v := by
  apply ContinuousOn.intervalIntegrable
  intro a ha
  apply ContinuousAt.continuousWithinAt
  apply hF
  rcases Set.mem_uIcc.mp ha with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

/-- **G2(4)**: summability of the cell integrals `∫_{cell(2N+1+m)} realLogT x (χ^sh t) dt` (`cell(k) = [k - 1/2, k + 1/2]`).
Hypotheses as in `realLogT_integrable` (`c ≥ c₁`, `ξ_* + r₀ ≤ Y_c`, the gap `x + δ ≤ Y_c`, `Y_c = χ^sh_{2N+1/2}`, `N ≥ 1`).
Proof: the change of variables `chiSh_cov_Ioc` turns the partial sums into `(1/2) ∫_{Y_c}^{χ^sh b} 2 M_c' realLogT x`,
which is bounded below by the (finite) tail integral because the integrand is nonpositive; the cells are nonpositive,
so the series of their negatives has bounded partial sums. -/
theorem tail_cell_summable (P : CutoffParams) {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ N : ℕ, 1 ≤ N → ∀ x δ : ℝ, 0 < x → 0 < δ →
      xiStar + r0 ≤ chiSh P c (2 * (N : ℝ) + 1 / 2) → x + δ ≤ chiSh P c (2 * (N : ℝ) + 1 / 2) →
      Summable (fun m : ℕ => ∫ t in (2 * (N : ℝ) + 1 + (m : ℝ) - 1 / 2)..(2 * (N : ℝ) + 1 + (m : ℝ) + 1 / 2),
        realLogT x (chiSh P c t)) := by
  obtain ⟨-, -, c1r, hc1r, hint⟩ := realLogT_integrable P hr0
  obtain ⟨c1f, hc1f, hfacts⟩ := chiSh_facts P
  obtain ⟨c1v, hc1v, hcov⟩ := chiSh_cov_Ioc P
  obtain ⟨Cr, hCr, c1ray, hc1ray, hray⟩ := UpperE1.ray_bounds P hr0
  refine ⟨max (max c1r c1f) (max c1v (max c1ray 1)), ?_, fun c hc N hN x δ hx hδ hYr hxY => ?_⟩
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcr, hcf⟩, hcv, hcray, hc1⟩ := hc
  have hcpos : 0 < c := by linarith
  have hCr0 : 0 < Cr := by linarith
  obtain ⟨hcont, hmono⟩ := hfacts c hcf
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨Yc, hYc⟩ : ∃ Yc, Yc = chiSh P c (2 * (N : ℝ) + 1 / 2) := ⟨_, rfl⟩
  rw [← hYc] at hYr hxY
  have ha0 : (1 : ℝ) ≤ 2 * (N : ℝ) + 1 / 2 := by linarith
  have hYc1 : chiSh P c 1 ≤ Yc := by
    rw [hYc]; exact hmono.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha0) ha0
  have hmonoT : ∀ t : ℝ, 2 * (N : ℝ) + 1 / 2 ≤ t → Yc ≤ chiSh P c t := fun t ht => by
    rw [hYc]; exact hmono.monotoneOn (Set.mem_Ici.mpr ha0) (Set.mem_Ici.mpr (ha0.trans ht)) ht
  have hYx : x < Yc := by linarith
  have hcontG : ContinuousOn (gtail x Yc) (Ioi xiStar) := fun y _ => (gtail_continuousAt hx hYx y).continuousWithinAt
  have hFint : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v →
      IntervalIntegrable (fun a => gtail x Yc (chiSh P c a)) volume u v :=
    fun u v hu hv => ii_of_cont (fun a ha => (gtail_continuousAt hx hYx _).comp (hcont a ha)) hu hv
  -- sign of the derivative of `Mc` on the tail
  have hsign : ∀ y : ℝ, Yc < y → 0 ≤ deriv (Mc P c) y := by
    intro y hy
    obtain ⟨h1, -, -⟩ := hray c hcray y (by linarith)
    have : 0 ≤ Cr⁻¹ * (c * (1 + y)) := mul_nonneg (inv_nonneg.mpr hCr0.le) (mul_nonneg hcpos.le (by linarith))
    linarith
  have hnonpos : ∀ y : ℝ, Yc < y → 2 * deriv (Mc P c) y * realLogT x y ≤ 0 := by
    intro y hy
    have hR := realLogT_nonpos hx hδ (by linarith : x + δ ≤ y)
    have hd := hsign y hy
    nlinarith
  obtain ⟨hIG, -⟩ := hint c hcr x Yc δ hx hδ hYr hxY
  -- (C) the tail integral lies below every partial `Y_c`-to-`b` integral
  have hClaimC : ∀ b : ℝ, Yc ≤ b → (∫ y in Ioi Yc, 2 * deriv (Mc P c) y * realLogT x y) ≤
      ∫ y in Yc..b, 2 * deriv (Mc P c) y * realLogT x y := by
    intro b hb
    rw [intervalIntegral.integral_of_le hb]
    have hmono' := setIntegral_mono_set (f := fun y => -(2 * deriv (Mc P c) y * realLogT x y)) hIG.neg
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => by
        show 0 ≤ -(2 * deriv (Mc P c) y * realLogT x y)
        have := hnonpos y hy
        linarith))
      (ae_of_all _ fun y => fun (hy : y ∈ Ioc Yc b) => (Set.mem_Ioi.mpr hy.1 : y ∈ Ioi Yc))
    simp only [integral_neg] at hmono'
    linarith
  -- (B) change of variables on `[a₀, b]`
  have hClaimB : ∀ b : ℝ, 2 * (N : ℝ) + 1 / 2 ≤ b →
      ∫ y in Yc..chiSh P c b, 2 * deriv (Mc P c) y * realLogT x y =
        2 * ∫ t in (2 * (N : ℝ) + 1 / 2)..b, gtail x Yc (chiSh P c t) := by
    intro b hb
    have hb1 : (1 : ℝ) ≤ b := by linarith
    have hbY := hmonoT b hb
    obtain ⟨hmb, hIb, heb⟩ := hcov c hcv b hb1 (gtail x Yc) hcontG
    obtain ⟨hma, hIa, hea⟩ := hcov c hcv (2 * (N : ℝ) + 1 / 2) ha0 (gtail x Yc) hcontG
    rw [← hYc] at hma hIa hea
    have hIint1 : IntervalIntegrable (fun y => 2 * deriv (Mc P c) y * gtail x Yc y) volume
        (chiSh P c 1) (chiSh P c b) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hmb).mpr hIb
    have hIint2 : IntervalIntegrable (fun y => 2 * deriv (Mc P c) y * gtail x Yc y) volume
        (chiSh P c 1) Yc :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hma).mpr hIa
    have hIint3 : IntervalIntegrable (fun y => 2 * deriv (Mc P c) y * gtail x Yc y) volume
        Yc (chiSh P c b) :=
      hIint1.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hYc1, hbY⟩)) Set.right_mem_uIcc)
    have hsplitG := intervalIntegral.integral_add_adjacent_intervals hIint2 hIint3
    have hLHS : ∫ y in (chiSh P c 1)..(chiSh P c b), 2 * deriv (Mc P c) y * gtail x Yc y =
        2 * ∫ a in (1 : ℝ)..b, gtail x Yc (chiSh P c a) := by
      rw [intervalIntegral.integral_of_le hmb]; exact heb
    have hA : ∫ y in (chiSh P c 1)..Yc, 2 * deriv (Mc P c) y * gtail x Yc y =
        2 * ∫ a in (1 : ℝ)..(2 * (N : ℝ) + 1 / 2), gtail x Yc (chiSh P c a) := by
      rw [intervalIntegral.integral_of_le hma]; exact hea
    have hsplitA := intervalIntegral.integral_add_adjacent_intervals
      (hFint 1 (2 * (N : ℝ) + 1 / 2) le_rfl ha0) (hFint (2 * (N : ℝ) + 1 / 2) b ha0 hb1)
    have hcongrG : ∫ y in Yc..chiSh P c b, 2 * deriv (Mc P c) y * gtail x Yc y =
        ∫ y in Yc..chiSh P c b, 2 * deriv (Mc P c) y * realLogT x y := by
      apply intervalIntegral.integral_congr
      intro y hy
      have hy' : Yc ≤ y := by
        rw [Set.uIcc_of_le hbY] at hy; exact hy.1
      show 2 * deriv (Mc P c) y * gtail x Yc y = 2 * deriv (Mc P c) y * realLogT x y
      rw [gtail_eq hy']
    rw [← hcongrG]
    linarith
  -- (partial sums) the cells
  have hJle : ∀ m : ℕ, ∫ t in (2 * (N : ℝ) + 1 / 2 + (m : ℝ))..(2 * (N : ℝ) + 1 / 2 + ((m + 1 : ℕ) : ℝ)),
      gtail x Yc (chiSh P c t) ≤ 0 := by
    intro m
    have hle : 2 * (N : ℝ) + 1 / 2 + (m : ℝ) ≤ 2 * (N : ℝ) + 1 / 2 + ((m + 1 : ℕ) : ℝ) := by
      push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have key := intervalIntegral.integral_nonneg (μ := volume) hle
      (f := fun t => -(gtail x Yc (chiSh P c t))) (fun t ht => by
        have hat : 2 * (N : ℝ) + 1 / 2 ≤ t := by linarith [ht.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        show 0 ≤ -(gtail x Yc (chiSh P c t))
        rw [gtail_eq (hmonoT t hat)]
        have := realLogT_nonpos hx hδ (by linarith [hmonoT t hat] : x + δ ≤ chiSh P c t)
        linarith)
    rw [intervalIntegral.integral_neg] at key
    linarith
  have hpartial : ∀ M : ℕ, ∑ m ∈ Finset.range M,
      (∫ t in (2 * (N : ℝ) + 1 / 2 + (m : ℝ))..(2 * (N : ℝ) + 1 / 2 + ((m + 1 : ℕ) : ℝ)),
        gtail x Yc (chiSh P c t)) =
      ∫ t in (2 * (N : ℝ) + 1 / 2)..(2 * (N : ℝ) + 1 / 2 + (M : ℝ)), gtail x Yc (chiSh P c t) := by
    intro M
    have := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t => gtail x Yc (chiSh P c t)) (a := fun m : ℕ => 2 * (N : ℝ) + 1 / 2 + (m : ℝ))
      (n := M) (μ := volume) (fun k _ => hFint _ _ (by
        have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
        (by have := (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)); linarith))
    simpa using this
  have hsumBound : ∀ M : ℕ, (∫ y in Ioi Yc, 2 * deriv (Mc P c) y * realLogT x y) ≤
      2 * ∫ t in (2 * (N : ℝ) + 1 / 2)..(2 * (N : ℝ) + 1 / 2 + (M : ℝ)), gtail x Yc (chiSh P c t) := by
    intro M
    have hb : 2 * (N : ℝ) + 1 / 2 ≤ 2 * (N : ℝ) + 1 / 2 + (M : ℝ) := by
      linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    have h1 := hClaimB _ hb
    have h2 := hClaimC (chiSh P c (2 * (N : ℝ) + 1 / 2 + (M : ℝ))) (hmonoT _ hb)
    linarith
  have hnegsum : Summable (fun m : ℕ =>
      -(∫ t in (2 * (N : ℝ) + 1 / 2 + (m : ℝ))..(2 * (N : ℝ) + 1 / 2 + ((m + 1 : ℕ) : ℝ)),
        gtail x Yc (chiSh P c t))) := by
    apply summable_of_sum_range_le (c := -((∫ y in Ioi Yc, 2 * deriv (Mc P c) y * realLogT x y) / 2))
    · intro m; linarith [hJle m]
    · intro M
      rw [Finset.sum_neg_distrib, hpartial M]
      linarith [hsumBound M]
  have hsumJ := hnegsum.neg
  simp only [neg_neg] at hsumJ
  refine hsumJ.congr (fun m => ?_)
  have e1 : 2 * (N : ℝ) + 1 + (m : ℝ) - 1 / 2 = 2 * (N : ℝ) + 1 / 2 + (m : ℝ) := by ring
  have e2 : 2 * (N : ℝ) + 1 + (m : ℝ) + 1 / 2 = 2 * (N : ℝ) + 1 / 2 + ((m + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [e1, e2]
  apply intervalIntegral.integral_congr
  intro t ht
  have hle : 2 * (N : ℝ) + 1 / 2 + (m : ℝ) ≤ 2 * (N : ℝ) + 1 / 2 + ((m + 1 : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [Set.uIcc_of_le hle] at ht
  have hat : 2 * (N : ℝ) + 1 / 2 ≤ t := by linarith [ht.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  show gtail x Yc (chiSh P c t) = realLogT x (chiSh P c t)
  rw [gtail_eq (hmonoT t hat)]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.abs_combH_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_combH_half

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.abs_combHDeriv_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_combHDeriv_half

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.realLogT_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realLogT_decay

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.realLogT_decay_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realLogT_decay_half

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.realLogT_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realLogT_nonpos

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.realLogT_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realLogT_integrable

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tail_cell_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tail_cell_summable

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.realLogT_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realLogT_continuousAt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.gtail_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gtail_continuousAt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.chiSh_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chiSh_facts

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
