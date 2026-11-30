module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Height
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidComb

/-!
# FIVE-U package E6: the log-derivative of the detuning `R_δ(x)` along the slit coordinate
(Lemma C12 (1), `cts:smooth-env` (3): `|∂_x log η_II| ≤ C`, needed for the weight of the hole sum and for
comparing `R_δ` at the two site curves `χ̃`, `χ^sh`)

With `v(x) = y(x)² = (cosh πx - √2)/(cosh πx + √2)` one has the closed form
`R_δ⁴ = 1024 v⁵ (1 + (1-δ)² v) / ((1+v)⁹ (δ² + (2-δ)² v))` (`Rdel_pow4`), hence
`∂_x log R_δ = (√2 π/2) Q_δ(v) σ(x)` with `σ = sinh(πx)/(sinh²(πx) - 1)` and
`Q_δ(v) = 5 + av/(1+av) - 9v/(1+v) - bv/(δ²+bv)` (`a = (1-δ)²`, `b = (2-δ)²`), `|Q_δ| ≤ 6` (`logRdel_deriv_bound`:
`|∂_x log R_δ| ≤ 3√2π σ ≤ 3√2π/(π√2 (x-ξ_*)) = 3/(x - ξ_*)`), and the second derivative
(`logRdel_deriv2_bound`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open OuterStrip UpperDesign

/-- `v(x) = y(x)²` as an explicit function of `x`. -/
noncomputable def vx (x : ℝ) : ℝ := (Real.cosh (π * x) - √2) / (Real.cosh (π * x) + √2)

/-- `σ(x) = sinh(πx)/(sinh²(πx) - 1)`. -/
noncomputable def sigX (x : ℝ) : ℝ := Real.sinh (π * x) / (Real.sinh (π * x) ^ 2 - 1)

/-- `Q_δ(v)`. -/
noncomputable def Qf (δ v : ℝ) : ℝ :=
  5 + (1 - δ) ^ 2 * v / (1 + (1 - δ) ^ 2 * v) - 9 * v / (1 + v) - (2 - δ) ^ 2 * v / (δ ^ 2 + (2 - δ) ^ 2 * v)

/-- `log R⁴` as a function of `v`. -/
noncomputable def gfun (δ v : ℝ) : ℝ :=
  Real.log 1024 + 5 * Real.log v + Real.log (1 + (1 - δ) ^ 2 * v) - 9 * Real.log (1 + v) -
    Real.log (δ ^ 2 + (2 - δ) ^ 2 * v)

lemma cosh_pos' (x : ℝ) : 0 < Real.cosh (π * x) + √2 :=
  add_pos (Real.cosh_pos _) (Real.sqrt_pos.mpr (by norm_num))

lemma hasDerivAt_vx (x : ℝ) :
    HasDerivAt vx (2 * √2 * π * Real.sinh (π * x) / (Real.cosh (π * x) + √2) ^ 2) x := by
  have hc : HasDerivAt (fun x : ℝ => Real.cosh (π * x)) (Real.sinh (π * x) * π) x := by
    have h1 : HasDerivAt (fun x : ℝ => π * x) π x := by simpa using (hasDerivAt_id x).const_mul π
    exact (Real.hasDerivAt_cosh (π * x)).comp x h1
  have h := (hc.sub_const √2).div (hc.add_const √2) (cosh_pos' x).ne'
  unfold vx
  refine h.congr_deriv ?_
  field_simp
  ring

lemma vx_pos {x : ℝ} (hx : xiStar < x) : 0 < vx x := by
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hc : √2 < Real.cosh (π * x) := by
    rw [← cosh_pi_xiStar, Real.cosh_lt_cosh]
    have hpi := Real.pi_pos
    rw [abs_of_pos (mul_pos hpi xiStar_pos), abs_of_pos (mul_pos hpi (xiStar_pos.trans hx))]
    exact mul_lt_mul_of_pos_left hx hpi
  unfold vx
  exact div_pos (by linarith) (by linarith)

lemma vx_lt_one (x : ℝ) : vx x < 1 := by
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  unfold vx
  rw [div_lt_one (cosh_pos' x)]
  linarith

lemma sinh_sq_sub_one_pos {x : ℝ} (hx : xiStar < x) : 0 < Real.sinh (π * x) ^ 2 - 1 := by
  have hv := vx_pos hx
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hcs : Real.cosh (π * x) ^ 2 = Real.sinh (π * x) ^ 2 + 1 := by
    linarith [Real.cosh_sq (π * x)]
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold vx at hv
  have hn : 0 < Real.cosh (π * x) - √2 := by
    by_contra h; push Not at h
    have := div_nonpos_of_nonpos_of_nonneg h (cosh_pos' x).le
    linarith
  nlinarith only [hn, cosh_pos' x, hcs, h2, mul_pos hn (cosh_pos' x)]


/-- The closed form of `R_δ⁴` (`detuneR_pow4_bounds` proof): `R⁴ = q⁴ · 4y²/(δ²+(2-δ)²y²) · (1+(1-δ)²y²)/(1+y²)`. -/
lemma detuneR_pow4_eq {y δ : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    detuneR δ y ^ 4 = qSlit y ^ 4 * (4 * y ^ 2 / (δ ^ 2 + (2 - δ) ^ 2 * y ^ 2)) *
      ((1 + (1 - δ) ^ 2 * y ^ 2) / (1 + y ^ 2)) := by
  unfold detuneR
  rw [div_pow, mul_pow, norm_mEps_arc_pow4 hy0 hδ0 hδ1, norm_mEps_slit_pow4 hy0 hy1 hδ0 hδ1]
  have hA : 0 < 1 + (1 - δ) ^ 2 * y ^ 2 := by positivity
  have hB : 0 < 1 + y ^ 2 := by positivity
  field_simp

lemma Rdel_pow4 {δ x : ℝ} (hx : xiStar < x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    Rdel δ x ^ 4 = 1024 * vx x ^ 5 * (1 + (1 - δ) ^ 2 * vx x) /
      ((1 + vx x) ^ 9 * (δ ^ 2 + (2 - δ) ^ 2 * vx x)) := by
  obtain ⟨hy0, hy1⟩ := UpperE1.yOfX_mem hx
  have hv : yOfX x ^ 2 = vx x := UpperE1.yOfX_sq_eq hx.le
  have hδ1' : δ < 1 := by linarith
  unfold Rdel
  rw [detuneR_pow4_eq hy0 hy1 hδ0 hδ1', hv]
  have hv0 := vx_pos hx
  unfold qSlit
  rw [hv]
  have h1 : 0 < 1 + vx x := by linarith
  have h2 : 0 < δ ^ 2 + (2 - δ) ^ 2 * vx x := by positivity
  field_simp
  ring

lemma log_Rdel {δ x : ℝ} (hx : xiStar < x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    Real.log (Rdel δ x) = gfun δ (vx x) / 4 := by
  have hR := (UpperE1.Rdel_facts hx hδ0 hδ1).1
  have hv0 := vx_pos hx
  have h4 : Real.log (Rdel δ x ^ 4) = 4 * Real.log (Rdel δ x) := by
    rw [Real.log_pow]; norm_num
  have h1 : 0 < 1 + vx x := by linarith
  have h2 : 0 < δ ^ 2 + (2 - δ) ^ 2 * vx x := by positivity
  have h3 : 0 < 1 + (1 - δ) ^ 2 * vx x := by positivity
  rw [Rdel_pow4 hx hδ0 hδ1] at h4
  unfold gfun
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) h3.ne',
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_mul (by positivity) h2.ne',
    Real.log_pow] at h4
  push_cast at h4
  linarith

lemma hasDerivAt_gfun {δ v : ℝ} (hδ0 : 0 < δ) (hv : 0 < v) :
    HasDerivAt (gfun δ) (5 / v + (1 - δ) ^ 2 / (1 + (1 - δ) ^ 2 * v) - 9 / (1 + v) -
      (2 - δ) ^ 2 / (δ ^ 2 + (2 - δ) ^ 2 * v)) v := by
  have h2 : 0 < δ ^ 2 + (2 - δ) ^ 2 * v := by positivity
  have h3 : 0 < 1 + (1 - δ) ^ 2 * v := by positivity
  have h1 : 0 < 1 + v := by linarith
  have hlin : ∀ (a b : ℝ), HasDerivAt (fun w : ℝ => a + b * w) b v := fun a b => by
    simpa using ((hasDerivAt_id v).const_mul b).const_add a
  have e1 := (Real.hasDerivAt_log hv.ne').const_mul 5
  have e2 := (hlin 1 ((1 - δ) ^ 2)).log h3.ne'
  have h1' : (1 : ℝ) + 1 * v ≠ 0 := by linarith
  have e3 := ((hlin 1 1).log h1').const_mul 9
  have e4 := (hlin (δ ^ 2) ((2 - δ) ^ 2)).log h2.ne'
  have := ((e1.add e2).sub e3).sub e4
  unfold gfun
  convert this.const_add (Real.log 1024) using 1
  · ext w; simp only [Pi.add_apply, Pi.sub_apply, one_mul]; ring
  · simp only [one_mul]; field_simp


/-- `S² - 1 = (C - √2)(C + √2)`. -/
lemma sinh_sq_sub_one_eq (x : ℝ) :
    Real.sinh (π * x) ^ 2 - 1 = (Real.cosh (π * x) - √2) * (Real.cosh (π * x) + √2) := by
  have hcs : Real.cosh (π * x) ^ 2 = Real.sinh (π * x) ^ 2 + 1 := by
    linarith [Real.cosh_sq (π * x)]
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith only [hcs, h2]

lemma vx_mul_sigX {x : ℝ} (hx : xiStar < x) :
    vx x * sigX x = Real.sinh (π * x) / (Real.cosh (π * x) + √2) ^ 2 := by
  have hm := sinh_sq_sub_one_pos hx
  have hC := cosh_pos' x
  unfold vx sigX
  rw [sinh_sq_sub_one_eq x] at hm ⊢
  have hn : Real.cosh (π * x) - √2 ≠ 0 := by
    intro h; rw [h] at hm; simp at hm
  field_simp

/-- The log-derivative of `R_δ` along `x`. -/
noncomputable def Dlog (δ x : ℝ) : ℝ := √2 * π / 2 * Qf δ (vx x) * sigX x

lemma hasDerivAt_logRdel {δ x : ℝ} (hx : xiStar < x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    HasDerivAt (fun t => Real.log (Rdel δ t)) (Dlog δ x) x := by
  have hv0 := vx_pos hx
  have hg := (hasDerivAt_gfun hδ0 hv0).comp x (hasDerivAt_vx x)
  have hg4 := hg.div_const 4
  have heq : (fun t => Real.log (Rdel δ t)) =ᶠ[nhds x] fun t => (gfun δ ∘ vx) t / 4 := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact log_Rdel ht hδ0 hδ1
  refine (hg4.congr_of_eventuallyEq heq).congr_deriv ?_
  have hms := vx_mul_sigX hx
  have h1 : 0 < 1 + vx x := by linarith
  have h2 : 0 < δ ^ 2 + (2 - δ) ^ 2 * vx x := by positivity
  have h3 : 0 < 1 + (1 - δ) ^ 2 * vx x := by positivity
  have hv' : 2 * √2 * π * Real.sinh (π * x) / (Real.cosh (π * x) + √2) ^ 2 = 2 * √2 * π * (vx x * sigX x) := by
    rw [hms]; ring
  unfold Dlog Qf
  rw [hv']
  field_simp
  ring

/-- `|Q_δ(v)| ≤ 6` for `0 < v` and `0 < δ ≤ 1/4`. -/
lemma abs_Qf_le {δ v : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hv : 0 < v) : |Qf δ v| ≤ 6 := by
  have hδ1' : δ < 1 := by linarith
  have ha : 0 < (1 - δ) ^ 2 := by nlinarith
  have hb : 0 < (2 - δ) ^ 2 := by nlinarith
  have t1 : 0 ≤ (1 - δ) ^ 2 * v / (1 + (1 - δ) ^ 2 * v) ∧ (1 - δ) ^ 2 * v / (1 + (1 - δ) ^ 2 * v) ≤ 1 := by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; linarith
  have t2 : 0 ≤ 9 * v / (1 + v) ∧ 9 * v / (1 + v) ≤ 9 := by
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  have t3 : 0 ≤ (2 - δ) ^ 2 * v / (δ ^ 2 + (2 - δ) ^ 2 * v) ∧
      (2 - δ) ^ 2 * v / (δ ^ 2 + (2 - δ) ^ 2 * v) ≤ 1 := by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; nlinarith [sq_nonneg δ]
  unfold Qf
  rw [abs_le]; constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]


/-- `sinh(πx) - 1 ≥ π√2 (x - ξ_*)` for `x ≥ ξ_*` (convexity of `sinh`, `sinh(πξ_*) = 1`, `cosh(πξ_*) = √2`). -/
lemma sinh_sub_one_ge {x : ℝ} (hx : xiStar ≤ x) :
    π * √2 * (x - xiStar) ≤ Real.sinh (π * x) - 1 := by
  have hpi := Real.pi_pos
  have ha : Real.sinh (π * xiStar) = 1 := sinh_pi_mul_xiStar
  have hc : Real.cosh (π * xiStar) = √2 := cosh_pi_xiStar
  have ht : 0 ≤ π * (x - xiStar) := mul_nonneg hpi.le (sub_nonneg.mpr hx)
  have hsum : π * x = π * xiStar + π * (x - xiStar) := by ring
  have h1 : Real.sinh (π * x) = Real.sinh (π * xiStar) * Real.cosh (π * (x - xiStar)) +
      Real.cosh (π * xiStar) * Real.sinh (π * (x - xiStar)) := by rw [hsum, Real.sinh_add]
  have h2 : 1 ≤ Real.cosh (π * (x - xiStar)) := Real.one_le_cosh _
  have h3 : π * (x - xiStar) ≤ Real.sinh (π * (x - xiStar)) := Real.self_le_sinh_iff.mpr ht
  rw [h1, ha, hc]
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith only [h2, h3, hs2]

lemma sigX_pos {x : ℝ} (hx : xiStar < x) : 0 < sigX x := by
  have hm := sinh_sq_sub_one_pos hx
  have hS : 0 < Real.sinh (π * x) := by
    have := sinh_sub_one_ge hx.le
    have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith [mul_pos (mul_pos Real.pi_pos hs2) (sub_pos.mpr hx)]
  unfold sigX; positivity

/-- `σ(x) ≤ 1/(π√2 (x - ξ_*))`. -/
lemma sigX_le {x : ℝ} (hx : xiStar < x) : sigX x ≤ 1 / (π * √2 * (x - xiStar)) := by
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hr : 0 < π * √2 * (x - xiStar) := by positivity
  have h := sinh_sub_one_ge hx.le
  have hS : 1 < Real.sinh (π * x) := by linarith
  unfold sigX
  rw [div_le_div_iff₀ (by nlinarith) hr]
  nlinarith only [h, hS, hr]

lemma abs_Dlog_le {δ x : ℝ} (hx : xiStar < x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    |Dlog δ x| ≤ 3 / (x - xiStar) := by
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hr : 0 < x - xiStar := sub_pos.mpr hx
  have hσ0 := sigX_pos hx
  have hσ := sigX_le hx
  have hQ := abs_Qf_le hδ0 hδ1 (vx_pos hx)
  unfold Dlog
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < √2 * π / 2), abs_of_pos hσ0]
  have h1 : √2 * π / 2 * |Qf δ (vx x)| * sigX x ≤ √2 * π / 2 * 6 * (1 / (π * √2 * (x - xiStar))) := by
    gcongr
  refine h1.trans (le_of_eq ?_)
  field_simp
  have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith [this]


/-- `Q_δ'(v)`. -/
noncomputable def Qd (δ v : ℝ) : ℝ :=
  (1 - δ) ^ 2 / (1 + (1 - δ) ^ 2 * v) ^ 2 - 9 / (1 + v) ^ 2 - (2 - δ) ^ 2 * δ ^ 2 / (δ ^ 2 + (2 - δ) ^ 2 * v) ^ 2

lemma hasDerivAt_Qf {δ v : ℝ} (hδ0 : 0 < δ) (hv : 0 < v) : HasDerivAt (Qf δ) (Qd δ v) v := by
  have h2 : 0 < δ ^ 2 + (2 - δ) ^ 2 * v := by positivity
  have h3 : 0 < 1 + (1 - δ) ^ 2 * v := by positivity
  have h1 : 0 < 1 + v := by linarith
  have hlin : ∀ (a b : ℝ), HasDerivAt (fun w : ℝ => a + b * w) b v := fun a b => by
    simpa using ((hasDerivAt_id v).const_mul b).const_add a
  have hmul : ∀ b : ℝ, HasDerivAt (fun w : ℝ => b * w) b v := fun b => by
    simpa using (hasDerivAt_id v).const_mul b
  have e2 := (hmul ((1 - δ) ^ 2)).div (hlin 1 ((1 - δ) ^ 2)) h3.ne'
  have h1' : (1 : ℝ) + 1 * v ≠ 0 := by linarith
  have e3 := ((hmul 9).div (hlin 1 1) h1')
  have e4 := (hmul ((2 - δ) ^ 2)).div (hlin (δ ^ 2) ((2 - δ) ^ 2)) h2.ne'
  have := ((e2.const_add 5).sub e3).sub e4
  unfold Qf Qd
  convert this using 1
  · ext w; simp only [one_mul, Pi.sub_apply, Pi.div_apply]
  · simp only [one_mul]
    field_simp
    ring


lemma hasDerivAt_sigX {x : ℝ} (hx : xiStar < x) :
    HasDerivAt sigX (-(π * Real.cosh (π * x) ^ 3 / (Real.sinh (π * x) ^ 2 - 1) ^ 2)) x := by
  have hm := sinh_sq_sub_one_pos hx
  have hS : HasDerivAt (fun x : ℝ => Real.sinh (π * x)) (Real.cosh (π * x) * π) x := by
    have h1 : HasDerivAt (fun x : ℝ => π * x) π x := by simpa using (hasDerivAt_id x).const_mul π
    exact (Real.hasDerivAt_sinh (π * x)).comp x h1
  have h := hS.div ((hS.pow 2).sub_const 1) hm.ne'
  unfold sigX
  refine h.congr_deriv ?_
  have hcs : Real.cosh (π * x) ^ 2 = Real.sinh (π * x) ^ 2 + 1 := by
    linarith [Real.cosh_sq (π * x)]
  have h3 : Real.cosh (π * x) ^ 3 = Real.cosh (π * x) * (Real.sinh (π * x) ^ 2 + 1) := by
    rw [← hcs]; ring
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  norm_num
  rw [h3]
  field_simp
  ring

/-- The second log-derivative expression (chain rule form). -/
noncomputable def Dlog2 (δ x : ℝ) : ℝ :=
  √2 * π / 2 * (Qd δ (vx x) * (2 * √2 * π * Real.sinh (π * x) / (Real.cosh (π * x) + √2) ^ 2) * sigX x +
    Qf δ (vx x) * (-(π * Real.cosh (π * x) ^ 3 / (Real.sinh (π * x) ^ 2 - 1) ^ 2)))

lemma hasDerivAt_Dlog {δ x : ℝ} (hx : xiStar < x) (hδ0 : 0 < δ) :
    HasDerivAt (Dlog δ) (Dlog2 δ x) x := by
  have hv0 := vx_pos hx
  have hQ := (hasDerivAt_Qf hδ0 hv0).comp x (hasDerivAt_vx x)
  have hσ := hasDerivAt_sigX hx
  have h := ((hQ.mul hσ).const_mul (√2 * π / 2))
  have heq : Dlog δ = fun t => √2 * π / 2 * ((Qf δ ∘ vx) t * sigX t) := by
    ext t; unfold Dlog; simp only [Function.comp]; ring
  rw [heq]
  refine h.congr_deriv ?_
  unfold Dlog2
  simp only [Function.comp]


/-- `|v Q_δ'(v)| ≤ 3`. -/
lemma abs_Qd_mul_le {δ v : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hv : 0 < v) : |Qd δ v * v| ≤ 3 := by
  have hδ1' : δ < 1 := by linarith
  have ha : 0 < (1 - δ) ^ 2 := by nlinarith
  have hb : 0 < (2 - δ) ^ 2 := by nlinarith
  have h1 : (1 - δ) ^ 2 * v / (1 + (1 - δ) ^ 2 * v) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 - (1 - δ) ^ 2 * v)]
  have h2 : 9 * v / (1 + v) ^ 2 ≤ 9 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 - v)]
  have h3 : (2 - δ) ^ 2 * δ ^ 2 * v / (δ ^ 2 + (2 - δ) ^ 2 * v) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (δ ^ 2 - (2 - δ) ^ 2 * v), sq_nonneg δ]
  have e : Qd δ v * v = (1 - δ) ^ 2 * v / (1 + (1 - δ) ^ 2 * v) ^ 2 - 9 * v / (1 + v) ^ 2 -
      (2 - δ) ^ 2 * δ ^ 2 * v / (δ ^ 2 + (2 - δ) ^ 2 * v) ^ 2 := by
    unfold Qd; ring
  rw [e]
  have p1 : 0 ≤ (1 - δ) ^ 2 * v / (1 + (1 - δ) ^ 2 * v) ^ 2 := by positivity
  have p2 : 0 ≤ 9 * v / (1 + v) ^ 2 := by positivity
  have p3 : 0 ≤ (2 - δ) ^ 2 * δ ^ 2 * v / (δ ^ 2 + (2 - δ) ^ 2 * v) ^ 2 := by positivity
  rw [abs_le]; constructor <;> linarith

lemma abs_Dlog2_le {δ x : ℝ} (hx : xiStar < x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    |Dlog2 δ x| ≤ 8 / (x - xiStar) ^ 2 + 10 / (x - xiStar) := by
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hss : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr : 0 < x - xiStar := sub_pos.mpr hx
  set r := x - xiStar with hrdef
  have hv0 := vx_pos hx
  have hσ0 := sigX_pos hx
  have hσ := sigX_le hx
  have hS1 := sinh_sub_one_ge hx.le
  set S := Real.sinh (π * x) with hSdef
  set C := Real.cosh (π * x) with hCdef
  have hcs : C ^ 2 = S ^ 2 + 1 := by linarith [Real.cosh_sq (π * x)]
  have hκ : 0 < π * √2 * r := by positivity
  have hSm1 : π * √2 * r ≤ S - 1 := hS1
  have hS0 : 1 < S := by linarith
  have hC0 : 0 < C := Real.cosh_pos _
  have hCS : C ≤ S + 1 := by nlinarith [sq_nonneg (C - S - 1)]
  have hm : 0 < S ^ 2 - 1 := sinh_sq_sub_one_pos hx
  -- bound pieces
  have hQf := abs_Qf_le hδ0 hδ1 hv0
  have hQd := abs_Qd_mul_le hδ0 hδ1 hv0
  have hvσ := vx_mul_sigX hx
  have hv' : 2 * √2 * π * S / (C + √2) ^ 2 = 2 * √2 * π * (vx x * sigX x) := by rw [hvσ]; ring
  have hσ2 : sigX x ^ 2 ≤ 1 / (2 * π ^ 2 * r ^ 2) := by
    have : sigX x ^ 2 ≤ (1 / (π * √2 * r)) ^ 2 := pow_le_pow_left₀ hσ0.le hσ 2
    refine this.trans (le_of_eq ?_)
    have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_pow, mul_pow, mul_pow, h22]; field_simp
  have hsig' : π * C ^ 3 / (S ^ 2 - 1) ^ 2 ≤ π * (1 / (π * √2 * r) + 1 / (π ^ 2 * r ^ 2)) := by
    have h1 : C ^ 3 / (S ^ 2 - 1) ^ 2 ≤ 1 / (S - 1) + 2 / (S - 1) ^ 2 := by
      have hS1' : 0 < S - 1 := by linarith
      rw [div_add_div _ _ hS1'.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have hC3 : C ^ 3 ≤ (S + 1) ^ 3 := pow_le_pow_left₀ hC0.le hCS 3
      have e1 : S ^ 2 - 1 = (S - 1) * (S + 1) := by ring
      rw [e1]
      have : C ^ 3 * (S - 1) ^ 2 ≤ (S + 1) ^ 3 * (S - 1) ^ 2 := by gcongr
      nlinarith only [this, hS1', hS0, mul_pos hS1' hS1', pow_pos hS1' 3, pow_pos (by linarith : (0:ℝ) < S + 1) 2]
    have h2 : 1 / (S - 1) ≤ 1 / (π * √2 * r) := one_div_le_one_div_of_le hκ hSm1
    have h3 : 2 / (S - 1) ^ 2 ≤ 1 / (π ^ 2 * r ^ 2) := by
      have : (π * √2 * r) ^ 2 ≤ (S - 1) ^ 2 := pow_le_pow_left₀ hκ.le hSm1 2
      have h4 : 1 / (S - 1) ^ 2 ≤ 1 / (π * √2 * r) ^ 2 := one_div_le_one_div_of_le (by positivity) this
      have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have e : 1 / (π * √2 * r) ^ 2 = 1 / (π ^ 2 * r ^ 2) / 2 := by
        rw [mul_pow, mul_pow, h22]; field_simp
      calc 2 / (S - 1) ^ 2 = 2 * (1 / (S - 1) ^ 2) := by ring
        _ ≤ 2 * (1 / (π ^ 2 * r ^ 2) / 2) := by rw [← e]; linarith
        _ = _ := by ring
    calc π * C ^ 3 / (S ^ 2 - 1) ^ 2 = π * (C ^ 3 / (S ^ 2 - 1) ^ 2) := by ring
      _ ≤ π * (1 / (S - 1) + 2 / (S - 1) ^ 2) := by gcongr
      _ ≤ _ := by gcongr
  unfold Dlog2
  rw [hv']
  have habs : |Qd δ (vx x) * (2 * √2 * π * (vx x * sigX x)) * sigX x| ≤ 6 * √2 * π * sigX x ^ 2 := by
    have e : Qd δ (vx x) * (2 * √2 * π * (vx x * sigX x)) * sigX x = (Qd δ (vx x) * vx x) * (2 * √2 * π * sigX x ^ 2) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * √2 * π * sigX x ^ 2)]
    have := mul_le_mul_of_nonneg_right hQd (by positivity : 0 ≤ 2 * √2 * π * sigX x ^ 2)
    calc _ ≤ 3 * (2 * √2 * π * sigX x ^ 2) := this
      _ = 6 * √2 * π * sigX x ^ 2 := by ring
  have habs2 : |Qf δ (vx x) * (-(π * C ^ 3 / (S ^ 2 - 1) ^ 2))| ≤ 6 * (π * (1 / (π * √2 * r) + 1 / (π ^ 2 * r ^ 2))) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ π * C ^ 3 / (S ^ 2 - 1) ^ 2)]
    exact mul_le_mul hQf hsig' (by positivity) (by norm_num)
  have hsum : |Qd δ (vx x) * (2 * √2 * π * (vx x * sigX x)) * sigX x +
      Qf δ (vx x) * (-(π * C ^ 3 / (S ^ 2 - 1) ^ 2))| ≤
      6 * √2 * π * sigX x ^ 2 + 6 * (π * (1 / (π * √2 * r) + 1 / (π ^ 2 * r ^ 2))) :=
    (abs_add_le _ _).trans (add_le_add habs habs2)
  rw [abs_mul, abs_of_pos (by positivity : 0 < √2 * π / 2)]
  have hfin : √2 * π / 2 * (6 * √2 * π * sigX x ^ 2 + 6 * (π * (1 / (π * √2 * r) + 1 / (π ^ 2 * r ^ 2)))) ≤
      8 / r ^ 2 + 10 / r := by
    have t1 : √2 * π / 2 * (6 * √2 * π * sigX x ^ 2) ≤ √2 * π / 2 * (6 * √2 * π * (1 / (2 * π ^ 2 * r ^ 2))) := by
      gcongr
    have t1' : √2 * π / 2 * (6 * √2 * π * (1 / (2 * π ^ 2 * r ^ 2))) = 3 / r ^ 2 := by
      have : √2 * π / 2 * (6 * √2 * π * (1 / (2 * π ^ 2 * r ^ 2))) = (√2 * √2) * (3 / (2 * r ^ 2)) := by
        field_simp
        ring
      rw [this, hss]; ring
    have t2 : √2 * π / 2 * (6 * (π * (1 / (π * √2 * r) + 1 / (π ^ 2 * r ^ 2)))) = 3 * π / r + 3 * √2 / r ^ 2 := by
      have := hs2.ne'
      field_simp
      ring
    have hπ : π ≤ 3.15 := Real.pi_lt_d2.le.trans (by norm_num)
    have hsq : √2 ≤ 1.5 := by nlinarith [hss, hs2]
    have e1 : 3 * π / r ≤ 10 / r := by
      apply div_le_div_of_nonneg_right _ hr.le; linarith
    have e2 : 3 * √2 / r ^ 2 ≤ 5 / r ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
    have e3 : (3 : ℝ) / r ^ 2 + 5 / r ^ 2 = 8 / r ^ 2 := by ring
    calc _ = √2 * π / 2 * (6 * √2 * π * sigX x ^ 2) +
          √2 * π / 2 * (6 * (π * (1 / (π * √2 * r) + 1 / (π ^ 2 * r ^ 2)))) := by ring
      _ ≤ 3 / r ^ 2 + (3 * π / r + 3 * √2 / r ^ 2) := by rw [← t1', ← t2]; linarith
      _ ≤ 8 / r ^ 2 + 10 / r := by linarith
  calc √2 * π / 2 * |Qd δ (vx x) * (2 * √2 * π * (vx x * sigX x)) * sigX x +
      Qf δ (vx x) * (-(π * C ^ 3 / (S ^ 2 - 1) ^ 2))| ≤ √2 * π / 2 *
        (6 * √2 * π * sigX x ^ 2 + 6 * (π * (1 / (π * √2 * r) + 1 / (π ^ 2 * r ^ 2)))) := by gcongr
    _ ≤ _ := hfin

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.hasDerivAt_logRdel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_logRdel

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.abs_Dlog_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_Dlog_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.hasDerivAt_Dlog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_Dlog

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.abs_Dlog2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abs_Dlog2_le

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
