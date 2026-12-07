module

public import FormalResearch.Special.AiryZeroThirdLimits
public import FormalResearch.Special.AiryAsymReal

/-!
# `Ai'(a_n)² ~ √|a_n|/π`, the zero spacing, and the ratio `1/(Ai'(a_n)² (a_{n-1}-a_{n+1})/2) → 1`

For the zeros `a_n = airyZero n` of `Ai`:

* `airyZero_deriv_sq_asymptotic`: `π Ai'(a_n)² / √|a_n| → 1` (from `airyAi_neg_asymptotic` and
  `airyAi'_neg_asymptotic` at `y = |a_n|`, where `Ai = 0` forces `cos(ξ - π/4) = O(y^{-3/2})`, so
  `sin² → 1`; `|a_n| → ∞` from `airyZero_abs_div_tendsto`);
* `airyZero_sqrt_gap_tendsto`: `√|a_{n+1}| (a_n - a_{n+2}) → 2π` (from `airyZero_abs_div_tendsto` and
  `airyZero_gap_tendsto`: `√K · 2L = (4/3)(3π/2) = 2π` for `K = (3π/2)^{2/3}`, `L = (2/3)K`);
* **`airyZero_ratio_tendsto`** (`sr:cor`, `R_n → 1`): `1/(Ai'(a_{m+1})² (a_m - a_{m+2})/2) → 1`, i.e.
  `1/(Ai'(a_n)² (|a_{n+1}| - |a_{n-1}|)/2) → 1`.

Class: proved.  No numerics enter.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.Special

/-- The error function of the pointwise bound, `B(w) = (4/5)w(2 + (4/5)w) + w²/16`. -/
noncomputable def airyDerivErr (w : ℝ) : ℝ := 4 / 5 * w * (2 + 4 / 5 * w) + w ^ 2 / 16

lemma airyDerivErr_continuous : Continuous airyDerivErr := by unfold airyDerivErr; fun_prop

lemma airyDerivErr_zero : airyDerivErr 0 = 0 := by unfold airyDerivErr; norm_num

/-- At a zero `-y` of `Ai` (`y > 0`): `|π Ai'(-y)²/√y - 1| ≤ B(y^{-3/2})`. -/
lemma airyDeriv_sq_pointwise {y : ℝ} (hy : 0 < y) (hz : airyAi (-y) = 0) :
    |π * airyAi' (-y) ^ 2 / √y - 1| ≤ airyDerivErr (y ^ (-(3 / 2 : ℝ))) := by
  have hP : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hP2 : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have hPlt : √π < 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le (by norm_num; exact Real.pi_lt_four)
  have ha : 0 < y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hy _
  have hw : 0 < y ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hy _
  set w : ℝ := y ^ (-(3 / 2 : ℝ)) with hwdef
  set a : ℝ := y ^ (1 / 4 : ℝ) with hadef
  set θ : ℝ := 2 / 3 * y ^ (3 / 2 : ℝ) - π / 4
  have hsa : a * a = √y := by
    rw [hadef, ← Real.rpow_add hy, Real.sqrt_eq_rpow]; norm_num
  have hr5 : y ^ (-(5 / 4 : ℝ)) = w * a := by
    rw [hwdef, hadef, ← Real.rpow_add hy]; norm_num
  have hr7 : y ^ (-(7 / 4 : ℝ)) = w * y ^ (-(1 / 4 : ℝ)) := by
    rw [hwdef, ← Real.rpow_add hy]; norm_num
  have hrm : 0 < y ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hy _
  have hma : a * y ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [hadef, ← Real.rpow_add hy]; norm_num
  -- the cosine
  have hAi := airyAi_neg_asymptotic hy
  rw [hz, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_pos (div_pos one_pos hP),
    abs_of_pos hrm, hr7] at hAi
  have hc : |Real.cos θ| ≤ w / 4 := by
    have h1 : 1 / √π * y ^ (-(1 / 4 : ℝ)) * |Real.cos θ| ≤
        1 / 8 * (w * y ^ (-(1 / 4 : ℝ))) := hAi
    have h2 : |Real.cos θ| / √π ≤ 1 / 8 * w := by
      have : y ^ (-(1 / 4 : ℝ)) * (|Real.cos θ| / √π) ≤ y ^ (-(1 / 4 : ℝ)) * (1 / 8 * w) := by
        calc _ = 1 / √π * y ^ (-(1 / 4 : ℝ)) * |Real.cos θ| := by ring
          _ ≤ _ := h1
          _ = _ := by ring
      exact le_of_mul_le_mul_left this hrm
    rw [div_le_iff₀ hP] at h2
    nlinarith only [h2, hPlt, hw, hP]
  have hc2 : Real.cos θ ^ 2 ≤ w ^ 2 / 16 := by
    rw [← sq_abs]
    nlinarith only [hc, abs_nonneg (Real.cos θ)]
  -- the derivative
  have hAi' := airyAi'_neg_asymptotic hy
  rw [hr5] at hAi'
  set A : ℝ := airyAi' (-y)
  set s : ℝ := Real.sin θ
  set q : ℝ := √π * A / a with hq
  have hqs : |q - s| ≤ 4 / 5 * w := by
    have e : q - s = √π / a * (A - 1 / √π * a * s) := by
      rw [hq]; field_simp
    rw [e, abs_mul, abs_of_pos (div_pos hP ha)]
    calc √π / a * |A - 1 / √π * a * s| ≤ √π / a * (2 / 5 * (w * a)) := by gcongr
      _ = 2 / 5 * √π * w := by field_simp
      _ ≤ 4 / 5 * w := by nlinarith only [hPlt, hw]
  have hs1 : |s| ≤ 1 := Real.abs_sin_le_one θ
  have hid : π * A ^ 2 / √y = q ^ 2 := by
    have : q ^ 2 = (√π * √π) * A ^ 2 / (a * a) := by rw [hq]; field_simp
    rw [this, hP2, hsa]
  rw [hid]
  have hsc : s ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have e : q ^ 2 - 1 = (q - s) * (q + s) - Real.cos θ ^ 2 := by nlinarith only [hsc]
  have hqs' : |q + s| ≤ 2 + 4 / 5 * w := by
    have : q + s = (q - s) + 2 * s := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith only [hqs, hs1]
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.cos θ))]
  unfold airyDerivErr
  have hm : |q - s| * |q + s| ≤ 4 / 5 * w * (2 + 4 / 5 * w) :=
    mul_le_mul hqs hqs' (abs_nonneg _) (by positivity)
  linarith only [hm, hc2]

/-- `-a_n → ∞`. -/
lemma airyZero_neg_tendsto : Tendsto (fun n : ℕ => -airyZero n) atTop atTop := by
  have h := airyZero_abs_div_tendsto
  have hK : 0 < (3 * π / 2) ^ (2 / 3 : ℝ) := by positivity
  have hn : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 := hn.const_mul_atTop (half_pos hK)
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [h.eventually (lt_mem_nhds (half_lt_self hK)), eventually_ge_atTop 1] with n hn1 hn0
  have hp : 0 < (n : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
  have := (lt_div_iff₀ hp).1 hn1
  linarith

/-- **`π Ai'(a_n)² / √|a_n| → 1`**, i.e. `Ai'(a_n)² ~ √|a_n|/π`. -/
theorem airyZero_deriv_sq_asymptotic :
    Tendsto (fun n : ℕ => π * airyAi' (airyZero n) ^ 2 / √(-airyZero n)) atTop (𝓝 1) := by
  have hw : Tendsto (fun n : ℕ => (-airyZero n) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp airyZero_neg_tendsto
  have hB : Tendsto (fun n : ℕ => airyDerivErr ((-airyZero n) ^ (-(3 / 2 : ℝ)))) atTop (𝓝 0) := by
    have := (airyDerivErr_continuous.tendsto 0).comp hw
    rwa [airyDerivErr_zero] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hB
  filter_upwards [airyZero_neg_tendsto.eventually_gt_atTop 0] with n hn
  have := airyDeriv_sq_pointwise hn (by rw [neg_neg]; exact airyAi_airyZero n)
  rw [neg_neg] at this
  simpa [Real.norm_eq_abs] using this


/-- `(n+1)^{1/3}(a_n - a_{n+2}) → 2L`, `L = (2/3)(3π/2)^{2/3}`. -/
lemma airyZero_two_gap_tendsto :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / 3 : ℝ) * (airyZero n - airyZero (n + 2))) atTop
      (𝓝 (2 * (2 / 3 * (3 * π / 2) ^ (2 / 3 : ℝ)))) := by
  set L : ℝ := 2 / 3 * (3 * π / 2) ^ (2 / 3 : ℝ)
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / 3 : ℝ) * (airyZero (n + 1) - airyZero (n + 1 + 1)))
      atTop (𝓝 L) := by
    have := (tendsto_add_atTop_iff_nat 1).2 airyZero_gap_tendsto
    simpa using this
  have hr : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ (1 / 3 : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have := ((h0.const_add 1).rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 3)))
    simpa using this
  have h0 : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ (1 / 3 : ℝ) *
      ((n : ℝ) ^ (1 / 3 : ℝ) * (airyZero n - airyZero (n + 1)))) atTop (𝓝 (1 * L)) :=
    hr.mul airyZero_gap_tendsto
  have h2 := h0.add h1
  rw [show 1 * L + L = 2 * L by ring] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (1 + 1 / (n : ℝ)) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = ((n : ℝ) + 1) ^ (1 / 3 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hn0.le]; congr 1; field_simp
  rw [← mul_assoc, e]
  rw [show airyZero (n + 1 + 1) = airyZero (n + 2) from rfl]
  ring

/-- **`√|a_{n+1}| (a_n - a_{n+2}) → 2π`**: the zero spacing `a_{n-1} - a_{n+1} ~ 2π/√|a_n|`. -/
theorem airyZero_sqrt_gap_tendsto :
    Tendsto (fun n : ℕ => √(-airyZero (n + 1)) * (airyZero n - airyZero (n + 2))) atTop (𝓝 (2 * π)) := by
  set x : ℝ := 3 * π / 2 with hx
  have hx0 : 0 < x := by positivity
  have hK := (tendsto_add_atTop_iff_nat 1).2 airyZero_abs_div_tendsto
  have hs : Tendsto (fun n : ℕ => √((-airyZero (n + 1)) / ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))) atTop
      (𝓝 (√(x ^ (2 / 3 : ℝ)))) := (Real.continuous_sqrt.tendsto _).comp hK
  have hp := hs.mul airyZero_two_gap_tendsto
  have hlim : √(x ^ (2 / 3 : ℝ)) * (2 * (2 / 3 * x ^ (2 / 3 : ℝ))) = 2 * π := by
    have hc : √(x ^ (2 / 3 : ℝ)) = x ^ (1 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; norm_num
    have h3 : x ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ) = x := by
      rw [← Real.rpow_add hx0]; norm_num
    rw [hc]
    nlinarith only [h3, hx]
  rw [hlim] at hp
  refine hp.congr fun n => ?_
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hq : 0 < ((n : ℝ) + 1) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hsq : √(((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) = ((n : ℝ) + 1) ^ (1 / 3 : ℝ) := by
    push_cast
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]; norm_num
  rw [Real.sqrt_div' _ (Real.rpow_nonneg (by positivity) _), hsq]
  field_simp

/-- **`R_n → 1`** (`sr:cor`): with `a_n = airyZero n` and `n = m + 1`,
`1/(Ai'(a_n)² (a_{n-1} - a_{n+1})/2) = 1/(Ai'(a_{m+1})² (a_m - a_{m+2})/2) → 1`. -/
theorem airyZero_ratio_tendsto :
    Tendsto (fun m : ℕ => 1 / (airyAi' (airyZero (m + 1)) ^ 2 * ((airyZero m - airyZero (m + 2)) / 2)))
      atTop (𝓝 1) := by
  have h1 := (tendsto_add_atTop_iff_nat 1).2 airyZero_deriv_sq_asymptotic
  have h2 := airyZero_sqrt_gap_tendsto.const_mul (1 / (2 * π))
  rw [show 1 / (2 * π) * (2 * π) = 1 by field_simp] at h2
  have h3 := (h1.mul h2).inv₀ (by norm_num)
  rw [mul_one, inv_one] at h3
  refine h3.congr fun m => ?_
  have hn : 0 < -airyZero (m + 1) := neg_pos.2 (airyZero_neg _)
  have hs : 0 < √(-airyZero (m + 1)) := Real.sqrt_pos.2 hn
  have hπ := Real.pi_pos
  rw [one_div]
  field_simp

end FormalResearch.Special

/-- info: 'FormalResearch.Special.airyZero_ratio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.Special.airyZero_ratio_tendsto

/-- info: 'FormalResearch.Special.airyZero_deriv_sq_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.Special.airyZero_deriv_sq_asymptotic

/-- info: 'FormalResearch.Special.airyZero_sqrt_gap_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.Special.airyZero_sqrt_gap_tendsto
