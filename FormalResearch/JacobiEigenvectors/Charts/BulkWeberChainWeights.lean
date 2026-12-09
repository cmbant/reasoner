module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCore
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordSoftModel
public import FormalResearch.JacobiEigenvectors.TheoremA.SoftWeights

/-!
# Paper J, charts (P1): the Weber weight `E_well` along the bulk chain is non-decreasing

Source: `charts.tex` `lem:cha-weber-env` (2) (`W_mono`) and `eq:cha-Ewell`; `thmA.tex` `eq:tha-matchF`.

On the forbidden collar `0 < x <= u_-` the weight is `E_well(-x/h, |Y(x)|/sqrt h) = exp(-F(x, |Y(x)|)/h)` with the model forbidden
action `F = Fmod` (`Charts/WeberCoordSoftModel.lean`), and by `eq:tha-matchF` `F(x, |Y(x)|) = int_x^{u_-} f` with a non-negative
integrand `f`; hence the weight is non-decreasing in `x`.  Past the turning point `u_-` the weight is `1`.

* `gWell_integral_eq_Fmod`, `Fmod_scale`, `ewell_forb_eq`: the scaling `exp(-F/h)` (exact identities).
* `ForbiddenAction`: the one extra hypothesis, non-negativity and integrability of the `eq:tha-matchF` integrand on `(0, u_-]`
  (discharged by the forbidden-sign geometry of `bulkAF_pos`, `Charts/WeberCoordBulkGlobal.lean`).
* `ewell_mono_chain`: the monotonicity, `CE = 1`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set intervalIntegral FormalResearch.JacobiEigenvectors.Setting

/-- `int_{2 sqrt n}^z sqrt(t^2/4 - n) dt = F(n, z)`, `n > 0`, `z >= 2 sqrt n`. -/
lemma gWell_integral_eq_Fmod {n z : ℝ} (hn : 0 < n) (hz : 2 * Real.sqrt n ≤ z) :
    ∫ t in (2 * Real.sqrt n)..z, gWell (-n) t = Fmod n z := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  have hab : 2 * Real.sqrt n ≤ z := hz
  have hlt : ∀ t, 2 * Real.sqrt n < t → 4 * n < t ^ 2 := fun t ht => by nlinarith
  have hcont : ContinuousOn (Ftilde n) (Icc (2 * Real.sqrt n) z) := by
    have hpos : ∀ t ∈ Icc (2 * Real.sqrt n) z, 0 < t + Real.sqrt (t ^ 2 - 4 * n) := fun t ht => by
      have := Real.sqrt_nonneg (t ^ 2 - 4 * n)
      have : 0 < t := by linarith [ht.1]
      linarith
    unfold Ftilde
    refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) continuousOn_const
    · fun_prop
    · exact continuousOn_const.mul (ContinuousOn.log (by fun_prop) (fun t ht => (hpos t ht).ne'))
  have hderiv : ∀ t ∈ Ioo (2 * Real.sqrt n) z, HasDerivAt (Ftilde n) (gWell (-n) t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h := hasDerivAt_Ftilde_z ht0 (hlt t ht.1)
    convert h using 1
    unfold gWell
    rw [abs_neg, abs_of_pos hn]
    have : t ^ 2 / 4 - n = (1 / 2) ^ 2 * (t ^ 2 - 4 * n) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
    ((gWell_cont (-n)).intervalIntegrable _ _)
  rw [this]
  have hd := Fmod_diag hn.le
  unfold Fmod at hd ⊢
  linarith

/-- Homogeneity of the model forbidden action: `F(h n, sqrt h z) = h F(n, z)`. -/
lemma Fmod_scale {h n z : ℝ} (hh : 0 < h) (hn : 0 < n) (hz : 2 * Real.sqrt n ≤ z) :
    Fmod (h * n) (Real.sqrt h * z) = h * Fmod n z := by
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hs2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hz0 : 0 < z := by linarith
  have hz2 : 4 * n ≤ z ^ 2 := by
    have : (2 * Real.sqrt n) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by positivity) hz 2
    have e : (2 * Real.sqrt n) ^ 2 = 4 * n := by rw [mul_pow, Real.sq_sqrt hn.le]; ring
    linarith
  set r := Real.sqrt (z ^ 2 - 4 * n) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hsr : Real.sqrt ((Real.sqrt h * z) ^ 2 - 4 * (h * n)) = Real.sqrt h * r := by
    have : (Real.sqrt h * z) ^ 2 - 4 * (h * n) = h * (z ^ 2 - 4 * n) := by rw [mul_pow, hs2]; ring
    rw [this, Real.sqrt_mul hh.le]
  have hzr : 0 < z + r := by linarith
  have hlog1 : Real.log (Real.sqrt h * z + Real.sqrt h * r) = Real.log h / 2 + Real.log (z + r) := by
    rw [← mul_add, Real.log_mul hs.ne' hzr.ne', Real.log_sqrt hh.le]
  have hlog2 : Real.log (h * n) = Real.log h + Real.log n := Real.log_mul hh.ne' hn.ne'
  unfold Fmod Ftilde
  rw [hsr, hlog1, hlog2]
  have e1 : Real.sqrt h * z / 4 * (Real.sqrt h * r) = h * (z / 4 * r) := by
    linear_combination (z * r / 4) * hs2
  rw [e1]
  ring

/-- Past `2 sqrt x`, the weight is `exp(-F(x,y)/h)`: `E_well(-x/h, y/sqrt h) = exp(-F(x, y)/h)` (`x, y > 0`, `4x <= y^2`). -/
lemma ewell_forb_eq {h x y : ℝ} (hh : 0 < h) (hx : 0 < x) (hy : 0 < y) (hxy : 4 * x ≤ y ^ 2) :
    Ewell (-(x / h)) (y / Real.sqrt h) = Real.exp (-(Fmod x y / h)) := by
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hn : 0 < x / h := by positivity
  have h4 : 4 * (x / h * h) ≤ y ^ 2 := by rw [div_mul_cancel₀ _ hh.ne']; exact hxy
  have h2 : 2 * Real.sqrt (x / h) ≤ y / Real.sqrt h := by
    have := BulkWeberCore.two_sqrt_le_abs hh hn.le (Y := y) h4
    rwa [abs_of_pos (by positivity)] at this
  rw [Ewell_eq_exp _ (by positivity), abs_neg, abs_of_pos hn, gWell_integral_eq_Fmod hn h2]
  congr 2
  have := Fmod_scale hh hn h2
  rw [mul_div_cancel₀ _ hh.ne', mul_div_cancel₀ _ hs.ne'] at this
  rw [this]
  field_simp

/-- **The one extra hypothesis of `W_mono`**: on the forbidden collar the `eq:tha-matchF` integrand is non-negative and interval integrable
`(u, u_-)` for `u > 0`.  It is the forbidden-sign geometry proved inside `bulkAF_pos` (`Charts/WeberCoordBulkGlobal.lean`: the argument of
`arccosh` is `>= 1` on `(0, u_-]`, and the integrand is continuous on `[u, u_-]`); it will be discharged from `HypOn`/`PrincipalReg` there. -/
def ForbiddenAction {Par : Type*} (F : SymbolFamily Par) (P : Set Par) (Jlo Jhi : ℝ) : Prop :=
  ∀ μ ∈ P, ∀ X ∈ Set.Icc Jlo Jhi,
    (∀ u ∈ Set.Ioc (0 : ℝ) (F.uMinus μ X), IntervalIntegrable (fun v : ℝ =>
      arccoshR (SignType.sign (X - F.B 0 μ 0) * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))) MeasureTheory.volume u (F.uMinus μ X)) ∧
    ∀ v ∈ Set.Ioc (0 : ℝ) (F.uMinus μ X),
      0 ≤ arccoshR (SignType.sign (X - F.B 0 μ 0) * (X - F.B 0 μ v) / (2 * Real.sqrt (E0 F.L (F.G 0 μ) v)))

/-- **`W_mono` (`lem:cha-weber-env` (2)) with `C_E = 1`**: along `0 < x <= y <= c + sigma` the weight
`E_well(-x/h, |Y(x)|/sqrt h)` is non-decreasing, from `turn_eq`, `Hz_lb`, `matchF` and `ForbiddenAction`. -/
lemma ewell_mono_chain {h um c σ : ℝ} {Yf Hz : ℝ → ℝ} {f : ℝ → ℝ} (hh : 0 < h)
    (hturn : ∀ u ∈ Icc (0 : ℝ) (c + σ), 4 * u - Yf u ^ 2 = (u - um) * Hz u)
    (hHz : ∀ u ∈ Icc (0 : ℝ) (c + σ), 0 < Hz u)
    (hmatch : ∀ u ∈ Icc (0 : ℝ) um,
      (∫ v in u..(Yf u ^ 2 / 4), arccoshR (|Yf u| / (2 * Real.sqrt v))) = ∫ v in u..um, f v)
    (hint : ∀ u ∈ Ioc (0 : ℝ) um, IntervalIntegrable f MeasureTheory.volume u um)
    (hnn : ∀ v ∈ Ioc (0 : ℝ) um, 0 ≤ f v)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ c + σ) :
    Ewell (-(x / h)) |Yf x / Real.sqrt h| ≤ Ewell (-(y / h)) |Yf y / Real.sqrt h| := by
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  rcases lt_or_ge um y with hum | hum
  · -- past the turning point: `|Y(y)| < 2 sqrt y`, weight `1`
    have hT := hturn y ⟨hy0.le, hy⟩
    have hH := hHz y ⟨hy0.le, hy⟩
    have hY2 : Yf y ^ 2 ≤ 4 * y := by nlinarith [mul_nonneg (sub_nonneg.mpr hum.le) hH.le]
    have hle : |Yf y / Real.sqrt h| ≤ 2 * Real.sqrt |-(y / h)| := by
      have hya : |-(y / h)| = y / h := by rw [abs_neg]; exact abs_of_pos (div_pos hy0 hh)
      rw [hya, abs_div, abs_of_pos hs, Real.sqrt_div hy0.le, ← mul_div_assoc, div_le_div_iff_of_pos_right hs]
      have : |Yf y| ≤ 2 * Real.sqrt y := by
        have e : 2 * Real.sqrt y = Real.sqrt (4 * y) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [e, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hY2
      exact this
    have : Ewell (-(y / h)) |Yf y / Real.sqrt h| = 1 := by
      simp only [Ewell, not_lt.mpr hle, ↓reduceIte]
    rw [this]
    exact Ewell_le_one _ (abs_nonneg _)
  · -- both nodes in the forbidden collar
    have hforb : ∀ u, 0 < u → u ≤ um → u ≤ c + σ →
        Ewell (-(u / h)) |Yf u / Real.sqrt h| = Real.exp (-((∫ v in u..um, f v) / h)) := by
      intro u hu0 hu hub
      have hT := hturn u ⟨hu0.le, hub⟩
      have hH := hHz u ⟨hu0.le, hub⟩
      have hY2 : 4 * u ≤ Yf u ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) hH.le]
      have hYpos : 0 < |Yf u| := by
        refine abs_pos.mpr (fun h0 => ?_)
        rw [h0] at hY2; nlinarith
      have h4 : 4 * u ≤ |Yf u| ^ 2 := by rwa [sq_abs]
      rw [abs_div, abs_of_pos hs, ewell_forb_eq hh hu0 hYpos h4]
      congr 2
      rw [← hmatch u ⟨hu0.le, hu⟩, ← sq_abs (Yf u)]
      rw [integral_arccoshR_eq_Fmod hu0.le hYpos h4]
    rw [hforb x hx (hxy.trans hum) (hxy.trans hy), hforb y hy0 hum hy]
    refine Real.exp_le_exp.mpr ?_
    have hsplit : (∫ v in x..um, f v) = (∫ v in x..y, f v) + ∫ v in y..um, f v :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hint x ⟨hx, hxy.trans hum⟩).mono_set (by
          rw [Set.uIcc_of_le hxy, Set.uIcc_of_le (hxy.trans hum)]; exact Icc_subset_Icc le_rfl hum))
        ((hint y ⟨hy0, hum⟩).mono_set (by
          rw [Set.uIcc_of_le hum]))).symm
    have hnn' : 0 ≤ ∫ v in x..y, f v :=
      intervalIntegral.integral_nonneg hxy (fun v hv => hnn v ⟨lt_of_lt_of_le hx hv.1, hv.2.trans hum⟩)
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by linarith) hh.le

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.ewell_mono_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ewell_mono_chain

end FormalResearch.JacobiEigenvectors.Charts
