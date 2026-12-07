module

public import FormalResearch.ModularBootstrap.Constants

/-!
# Corollary `sr:cor`: the decimal `2ξ_*/(3β) = 0.118326`

The first decimal constant of `spectral_rigidity.tex`, Corollary `sr:cor`: `c_* = 2ξ_*/(3β) = 0.118326`
(six decimals, i.e. `|c_* - 0.118326| < 5·10⁻⁷`; the true value is `0.1183263451…`).

* `arsinh_one_bounds`: `0.88137358 < arsinh 1 < 0.88137359` (via `log(1+√2)` and the Taylor sum of `exp`
  with the explicit remainder `Real.exp_bound`);
* `betaTip_cube`: `β³ = (8√2/9) π` (from `kTip`, `KTip`);
* `betaTip_bounds`: `1.5806563 < β < 1.5806564`;
* **`cStar_decimal`**: `0.1183255 < c_* < 0.1183265`.

Class: proved (rational bounds, `norm_num`; no numerics beyond kernel-checked rational arithmetic).
Not formalised here: the decimals `0.20705` and `R_n = 0.9744, 0.9900, 0.9947, 0.9967`; they need enclosures of
`a_1, …, a_6` and `Ai'(a_2), …, Ai'(a_5)` to about `10⁻⁶`, which the corpus does not have.
-/

@[expose] public section

open Real
open scoped Real

namespace FormalResearch.ModularBootstrap

private lemma exp_enc (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.exp x - ∑ m ∈ Finset.range 12, x ^ m / (m.factorial : ℝ)| ≤ x ^ 12 * (13 / (479001600 * 12 : ℝ)) := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 12) (by norm_num)
  rw [abs_of_nonneg hx0] at h
  refine h.trans (le_of_eq ?_)
  simp only [Nat.succ_eq_add_one]
  norm_num [Nat.factorial]

/-- `0.88137358 < arsinh 1 < 0.88137359`. -/
lemma arsinh_one_bounds : (0.88137358 : ℝ) < Real.arsinh 1 ∧ Real.arsinh 1 < 0.88137359 := by
  have hs : √(1 + (1 : ℝ) ^ 2) = √2 := by norm_num
  have h2 : (1.4142135623 : ℝ) < √2 ∧ √2 < 1.4142135624 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < 1 + √2 := by positivity
  have e : Real.arsinh 1 = Real.log (1 + √2) := by
    rw [Real.arsinh, hs]
  rw [e]
  have el := exp_enc 0.88137358 (by norm_num) (by norm_num)
  have eh := exp_enc 0.88137359 (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at el eh
  constructor
  · rw [Real.lt_log_iff_exp_lt hpos]
    have := (abs_le.1 el).2
    norm_num at this ⊢
    linarith [h2.1]
  · rw [Real.log_lt_iff_lt_exp hpos]
    have := (abs_le.1 eh).1
    norm_num at this ⊢
    linarith [h2.2]

/-- `β³ = (8√2/9) π`. -/
lemma betaTip_cube : betaTip ^ 3 = 8 * √2 / 9 * π := by
  have hπ := Real.pi_pos
  have hsp : 0 < √π := Real.sqrt_pos.2 hπ
  have hsp2 : √π * √π = π := Real.mul_self_sqrt hπ.le
  set u : ℝ := (2 : ℝ) ^ (3 / 4 : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu2 : u * u = 2 * √2 := by
    have : u * u = (2 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [hu, ← Real.rpow_add (by norm_num)]; norm_num
    rw [this, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hm : 3 * KTip / 4 = 2 / 3 * √π * u := by
    unfold KTip kTip
    rw [← hu]
    field_simp
    nlinarith only [hsp2]
  have hm0 : 0 < 3 * KTip / 4 := by rw [hm]; positivity
  unfold betaTip
  rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
  norm_num
  rw [hm]
  nlinarith only [hsp2, hu2]

lemma betaTip_bounds : (1.5806563 : ℝ) < betaTip ∧ betaTip < 1.5806564 := by
  have hc := betaTip_cube
  have hb := betaTip_pos
  have h2 : (1.4142135623 : ℝ) < √2 ∧ √2 < 1.4142135624 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hlo : (1.4142135623 : ℝ) * 3.14159265358979323846 < √2 * π :=
    mul_lt_mul'' h2.1 hp1 (by norm_num) (by norm_num)
  have hhi : √2 * π < (1.4142135624 : ℝ) * 3.14159265358979323847 :=
    mul_lt_mul'' h2.2 hp2 (by positivity) (by positivity)
  constructor
  · by_contra h
    push Not at h
    have : betaTip ^ 3 ≤ (1.5806563 : ℝ) ^ 3 := pow_le_pow_left₀ hb.le h 3
    nlinarith only [this, hc, hlo]
  · by_contra h
    push Not at h
    have : (1.5806564 : ℝ) ^ 3 ≤ betaTip ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    nlinarith only [this, hc, hhi]

/-- **`c_* = 2ξ_*/(3β) = 0.118326`** to six decimals: `0.1183255 < c_* < 0.1183265`. -/
theorem cStar_decimal : (0.1183255 : ℝ) < cStar ∧ cStar < 0.1183265 := by
  obtain ⟨ha1, ha2⟩ := arsinh_one_bounds
  obtain ⟨hb1, hb2⟩ := betaTip_bounds
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hπ := Real.pi_pos
  have e : cStar = 2 * Real.arsinh 1 / (3 * π * betaTip) := by
    unfold cStar xiStar; field_simp
  rw [e]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith only [ha1, hb2, hp2, hπ, hb1]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith only [ha2, hb1, hp1, hπ, hb2]

end FormalResearch.ModularBootstrap

/-- info: 'FormalResearch.ModularBootstrap.cStar_decimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.cStar_decimal
