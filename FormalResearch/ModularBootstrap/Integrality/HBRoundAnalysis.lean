module

public import FormalResearch.ModularBootstrap.Integrality.IntMainShell
public import FormalResearch.ModularBootstrap.Integrality.HBRoundMeasure

/-!
# Real-variable estimates for the wide-cell repair (`int:hb-integer`)

`integrality.tex`, Theorem INT-3HB (`int:hb-integer`), proof.  Measure-free inputs:

* `eventually_mul_pow_exp_le`: `A r^n e^{D r^j} ≤ e^{r^{j+1}}` for large `r`;
* `four_pi_sqrt_ge_hb`: the Cardy exponent `4π √((c/12) T) ≥ L c - D r` for `T ≥ ξ̄ c - E r`
  (`r = c^{1/3}`), the analogue of `four_pi_sqrt_ge` without the `A_opt` shift;
* `hb_tail_pointwise`: the `t`-dependent factor of the Hankel--Sonine tail against the Cardy core.

All statements are **proved**.
-/

@[expose] public section

open Real Filter Topology

namespace FormalResearch.ModularBootstrap.Integrality

open FormalResearch.ModularBootstrap

/-- Exponentials dominate polynomial prefactors: `A r^n e^{D r^j} ≤ e^{r^{j+1}}` for large `r`. -/
lemma eventually_mul_pow_exp_le (A D : ℝ) (n j : ℕ) (hj : 1 ≤ j) :
    ∀ᶠ r : ℝ in atTop, A * r ^ n * Real.exp (D * r ^ j) ≤ Real.exp (r ^ (j + 1)) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul |A|
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop (|D| + 1), eventually_ge_atTop (1 : ℝ)] with r hr hrD hr1
  have hr0 : 0 < r := by linarith
  have h2 : |A| * (r ^ n * Real.exp (-r)) ≤ 1 := hr
  have hjr : r ≤ r ^ j := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ j := pow_le_pow_right₀ hr1 hj
  have hpow : r ^ (j + 1) = r ^ j * r := pow_succ r j
  have h3 : r ≤ r ^ (j + 1) - D * r ^ j := by
    have : (|D| + 1) * r ^ j ≤ r * r ^ j := mul_le_mul_of_nonneg_right hrD (by positivity)
    have h4 : D * r ^ j ≤ |D| * r ^ j := mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)
    nlinarith
  have h5 : A * r ^ n ≤ Real.exp r := by
    have : |A| * r ^ n ≤ Real.exp r := by
      have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos r).le
      calc |A| * r ^ n = |A| * (r ^ n * Real.exp (-r)) * Real.exp r := by
            rw [mul_assoc, mul_assoc, ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp r := this
        _ = _ := one_mul _
    exact (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)).trans this
  calc A * r ^ n * Real.exp (D * r ^ j) ≤ Real.exp r * Real.exp (D * r ^ j) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = Real.exp (r + D * r ^ j) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (r ^ (j + 1)) := Real.exp_le_exp.2 (by linarith)

/-- **Cardy exponent at the Hermite--Biehler level**: `4π √((c/12) T) ≥ L(ξ_*) c - D c^{1/3}` whenever
`T ≥ ξ̄ c - E c^{1/3}` and `c^{1/3} ≥ r₀`. -/
theorem four_pi_sqrt_ge_hb {E : ℝ} (hE : 0 ≤ E) :
    ∃ D r₀ : ℝ, 0 ≤ D ∧ 1 ≤ r₀ ∧ ∀ {c T : ℝ}, 0 ≤ c → r₀ ≤ c ^ ((1 : ℝ) / 3) →
      xiBar * c - E * c ^ ((1 : ℝ) / 3) ≤ T →
        intL * c - D * c ^ ((1 : ℝ) / 3) ≤ 4 * π * √(c / 12 * T) := by
  have hξ := xiStar_pos
  have hpi := Real.pi_pos
  set d : ℝ := (E + 1) / (4 * xiStar) with hd
  have hd0 : 0 ≤ d := by positivity
  have hξd : xiStar * d = (E + 1) / 4 := by rw [hd]; field_simp
  refine ⟨4 * π * d, max 1 (12 * d ^ 2), by positivity, le_max_left _ _, fun {c T} hc hr hT => ?_⟩
  set r : ℝ := c ^ ((1 : ℝ) / 3) with hr_def
  have hr0 : 0 ≤ r := Real.rpow_nonneg hc _
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr12 : 12 * d ^ 2 ≤ r := (le_max_right _ _).trans hr
  have hc3 : c = r ^ 3 := by
    rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num
  have hxibar : xiBar = xiStar ^ 2 / 3 := rfl
  set q : ℝ := xiStar * r ^ 3 / 6 - d * r with hq
  have hq2 : q ^ 2 ≤ r ^ 3 * T / 12 := by
    have hTl : xiStar ^ 2 * r ^ 3 / 3 - E * r ≤ T := by
      rw [hc3, hxibar] at hT; linarith only [hT]
    have h1 : r ^ 3 * (xiStar ^ 2 * r ^ 3 / 3 - E * r) / 12 ≤ r ^ 3 * T / 12 := by
      have : 0 ≤ r ^ 3 := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hTl this]
    have hr2 : 12 * d ^ 2 ≤ r ^ 2 := by nlinarith only [hr12, hr1]
    have h2 : q ^ 2 = xiStar ^ 2 * r ^ 6 / 36 - (xiStar * d) * r ^ 4 / 3 + d ^ 2 * r ^ 2 := by
      rw [hq]; ring
    rw [hξd] at h2
    have h3 : d ^ 2 * r ^ 2 ≤ r ^ 4 / 12 := by
      have := mul_le_mul_of_nonneg_right hr2 (sq_nonneg r)
      nlinarith only [this]
    nlinarith only [h1, h2, h3]
  have hsq : q ≤ √(c / 12 * T) := by
    refine (le_abs_self q).trans (Real.abs_le_sqrt ?_)
    rw [hc3]; convert hq2 using 1; ring
  have h4 : 4 * π * q ≤ 4 * π * √(c / 12 * T) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hL : 4 * π * q = intL * c - 4 * π * d * r := by
    unfold intL
    rw [hq, hc3]
    ring
  linarith only [h4, hL]

/-- info: 'FormalResearch.ModularBootstrap.Integrality.four_pi_sqrt_ge_hb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_pi_sqrt_ge_hb

/-- `e^{-2πX} (2π e X / (q S))^q ≤ S^{-q}` (the weighted power bound). -/
lemma exp_mul_pow_le {S X : ℝ} (hS : 0 < S) (hX : 0 ≤ X) {q : ℕ} (hq : 0 < q) :
    Real.exp (-2 * π * X) * (2 * π * Real.exp 1 * X / ((q : ℝ) * S)) ^ q ≤ (1 / S) ^ q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set u : ℝ := 2 * π * X / q with hu
  have hu0 : 0 ≤ u := by positivity
  have heu : Real.exp 1 * u ≤ Real.exp u := by
    have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    calc Real.exp 1 * u ≤ Real.exp 1 * Real.exp (u - 1) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
      _ = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
  have heu_pow : (Real.exp 1 * u) ^ q ≤ Real.exp (2 * π * X) := by
    calc (Real.exp 1 * u) ^ q ≤ (Real.exp u) ^ q := pow_le_pow_left₀ (by positivity) heu q
      _ = Real.exp (q * u) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (2 * π * X) := by rw [hu]; field_simp
  have hfac : 2 * π * Real.exp 1 * X / ((q : ℝ) * S) = (Real.exp 1 * u) / S := by
    rw [hu]; field_simp
  rw [hfac, div_pow, one_div, inv_pow, ← one_div]
  have hcan : Real.exp (-2 * π * X) * Real.exp (2 * π * X) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-2 * π * X) * ((Real.exp 1 * u) ^ q / S ^ q)
      ≤ Real.exp (-2 * π * X) * (Real.exp (2 * π * X) / S ^ q) := by gcongr
    _ = (Real.exp (-2 * π * X) * Real.exp (2 * π * X)) * (1 / S ^ q) := by ring
    _ = 1 / S ^ q := by rw [hcan, one_mul]

/-- `(a t)^{1/4} e^{-4π √(a t)} = √x e^{-2π x} e^{-2π x}`, `x = √(a t)`. -/
lemma rpow_quarter_mul_exp (y : ℝ) (hy : 0 ≤ y) :
    y ^ (1 / 4 : ℝ) * Real.exp (-4 * π * Real.sqrt y) =
      (Real.sqrt (Real.sqrt y) * Real.exp (-2 * π * Real.sqrt y)) * Real.exp (-2 * π * Real.sqrt y) := by
  have h1 : Real.sqrt (Real.sqrt y) = y ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hy]; norm_num
  rw [h1, mul_assoc (y ^ (1 / 4 : ℝ)), ← Real.exp_add]
  congr 2; ring

lemma rpow_quarter_mul_exp_le_one (y : ℝ) (hy : 0 ≤ y) :
    y ^ (1 / 4 : ℝ) * Real.exp (-4 * π * Real.sqrt y) ≤ 1 := by
  rw [rpow_quarter_mul_exp y hy]
  have h1 := rpow_half_mul_exp_neg_le_one (Real.sqrt_nonneg y)
  have h1' : Real.sqrt (Real.sqrt y) * Real.exp (-2 * π * Real.sqrt y) ≤ 1 := h1
  have h2 : Real.exp (-2 * π * Real.sqrt y) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := Real.pi_pos
    have := Real.sqrt_nonneg y
    nlinarith
  calc _ ≤ 1 * 1 := mul_le_mul h1' h2 (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

/-- **The `t`-dependent factor of the direct tail term**: with `x = √(a t)`,
`min(1, z_t^m) (a t)^{1/4} e^{-4π x} ≤ ((q/m) h / √(a B₀))^q` for `q ≤ m`,
`z_t = 2π e h √t / (m √B₀)`. -/
lemma hb_tail_pointwise {a B0 h t : ℝ} {m q : ℕ} (ha : 0 < a) (hB0 : 0 < B0) (hh : 0 < h)
    (ht : 0 < t) (hq0 : 0 < q) (hqm : q ≤ m) :
    min 1 ((2 * π * Real.exp 1 * h * Real.sqrt t / ((m : ℝ) * Real.sqrt B0)) ^ m) *
        ((a * t) ^ (1 / 4 : ℝ) * Real.exp (-4 * π * Real.sqrt (a * t))) ≤
      ((q : ℝ) / m * (h / Real.sqrt (a * B0))) ^ q := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hq0.trans_le hqm
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  set x : ℝ := Real.sqrt (a * t) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  set z : ℝ := 2 * π * Real.exp 1 * h * Real.sqrt t / ((m : ℝ) * Real.sqrt B0) with hz
  have hz0 : 0 ≤ z := by positivity
  have hmin : min 1 (z ^ m) ≤ z ^ q := by
    rcases le_total z 1 with h1 | h1
    · exact (min_le_right _ _).trans (pow_le_pow_of_le_one hz0 h1 hqm)
    · exact (min_le_left _ _).trans (one_le_pow₀ h1)
  have hsqrt : Real.sqrt (a * B0) = Real.sqrt a * Real.sqrt B0 := Real.sqrt_mul ha.le _
  have hsqrt2 : x = Real.sqrt a * Real.sqrt t := Real.sqrt_mul ha.le _
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsB : 0 < Real.sqrt B0 := Real.sqrt_pos.2 hB0
  have hSpos : 0 < Real.sqrt (a * B0) / h := div_pos (Real.sqrt_pos.2 (by positivity)) hh
  have hzq : z = (q / m : ℝ) * (2 * π * Real.exp 1 * x / ((q : ℝ) * (Real.sqrt (a * B0) / h))) := by
    rw [hz, hsqrt2, hsqrt]; field_simp
  have hw := exp_mul_pow_le hSpos hx0 hq0
  have hS1 : (1 / (Real.sqrt (a * B0) / h)) ^ q = (h / Real.sqrt (a * B0)) ^ q := by
    congr 1; field_simp
  rw [hS1] at hw
  have hg := rpow_quarter_mul_exp (a * t) (by positivity)
  rw [← hx] at hg
  rw [hg]
  have hs1 : Real.sqrt x * Real.exp (-2 * π * x) ≤ 1 := rpow_half_mul_exp_neg_le_one hx0
  have hE0 : 0 ≤ Real.exp (-2 * π * x) := (Real.exp_pos _).le
  calc min 1 (z ^ m) * (Real.sqrt x * Real.exp (-2 * π * x) * Real.exp (-2 * π * x))
      ≤ z ^ q * (1 * Real.exp (-2 * π * x)) := by
        refine mul_le_mul hmin ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hs1 hE0
    _ = ((q / m : ℝ)) ^ q * (Real.exp (-2 * π * x) *
          (2 * π * Real.exp 1 * x / ((q : ℝ) * (Real.sqrt (a * B0) / h))) ^ q) := by
        rw [hzq, mul_pow, one_mul]; ring
    _ ≤ ((q / m : ℝ)) ^ q * (h / Real.sqrt (a * B0)) ^ q := by gcongr
    _ = _ := by rw [← mul_pow]

end FormalResearch.ModularBootstrap.Integrality
