module

public import FormalResearch.Special.AiryZeroTailCompare

/-!
# The primitive of `1/(t + s(ν))` for the Airy counting cell (phase-free)

With `W(ν) = √κ ν^{1/3}` (so `W² = s(ν) = κ ν^{2/3}` and `(√κ)³ = 3π/2`), the function

* `t > 0`: `P_t(ν) = (2/π)(W - √t arctan(W/√t))`,
* `t < 0`: `P_t(ν) = (2/π)(W + (v/2) log|(W - v)/(W + v)|)`, `v = √(-t)`,
* `t = 0`: `P_0(ν) = (2/π) W`

is the primitive of `1/(t + s(ν))` wherever `t + s(ν) > 0` (`hasDerivAt_airyPcl`), vanishes at `ν = 0`, and
`P_0(ν) - P_t(ν) → t₊^{1/2}` as `ν → ∞` (`airyPcl_diff_tendsto`).  All proved.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter Topology
open scoped Real

namespace FormalResearch.Special

/-- `W(ν) = √κ ν^{1/3}`. -/
noncomputable def airyW (ν : ℝ) : ℝ := √airyKap * ν ^ (1 / 3 : ℝ)

lemma sqrt_airyKap_cube : (√airyKap) ^ 3 = 3 * π / 2 := by
  have h0 : 0 ≤ 3 * π / 2 := by positivity
  have hk : airyKap = (3 * π / 2) ^ (2 / 3 : ℝ) := rfl
  have h1 : √airyKap = (3 * π / 2) ^ (1 / 3 : ℝ) := by
    rw [hk, Real.sqrt_eq_rpow, ← Real.rpow_mul h0]; norm_num
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num

lemma sqrt_airyKap_pos : 0 < √airyKap := Real.sqrt_pos.mpr airyKap_pos

lemma airyW_sq {ν : ℝ} (hν : 0 ≤ ν) : (airyW ν) ^ 2 = airyCell ν := by
  unfold airyW airyCell
  rw [mul_pow, Real.sq_sqrt airyKap_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hν]; norm_num

lemma airyW_pos {ν : ℝ} (hν : 0 < ν) : 0 < airyW ν := by
  unfold airyW; have := sqrt_airyKap_pos; positivity

lemma hasDerivAt_airyW {ν : ℝ} (hν : 0 < ν) :
    HasDerivAt airyW (√airyKap / 3 * ν ^ (-(2 / 3) : ℝ)) ν := by
  have h := (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hν.ne')).const_mul (√airyKap)
  refine h.congr_deriv ?_
  norm_num; ring

/-- Key identity `W² W' = π/2`. -/
lemma airyW_sq_mul_deriv {ν : ℝ} (hν : 0 < ν) :
    (airyW ν) ^ 2 * (√airyKap / 3 * ν ^ (-(2 / 3) : ℝ)) = π / 2 := by
  rw [airyW_sq hν.le]
  unfold airyCell
  have h1 : ν ^ (2 / 3 : ℝ) * ν ^ (-(2 / 3) : ℝ) = 1 := by
    rw [← Real.rpow_add hν]; norm_num
  have hc := sqrt_airyKap_cube
  have hk : airyKap = (√airyKap) ^ 2 := (Real.sq_sqrt airyKap_pos.le).symm
  generalize √airyKap = c at hc hk ⊢
  rw [hk]
  calc c ^ 2 * ν ^ (2 / 3 : ℝ) * (c / 3 * ν ^ (-(2 / 3) : ℝ))
      = c ^ 3 / 3 * (ν ^ (2 / 3 : ℝ) * ν ^ (-(2 / 3) : ℝ)) := by ring
    _ = π / 2 := by rw [h1, hc]; ring

/-- The primitive of `1/(t + s(ν))`. -/
noncomputable def airyPcl (t ν : ℝ) : ℝ :=
  if 0 < t then 2 / π * (airyW ν - √t * Real.arctan (airyW ν / √t))
  else if t < 0 then
    2 / π * (airyW ν + √(-t) / 2 * Real.log |(airyW ν - √(-t)) / (airyW ν + √(-t))|)
  else 2 / π * airyW ν

lemma airyPcl_zero (t : ℝ) : airyPcl t 0 = 0 := by
  have hW : airyW 0 = 0 := by unfold airyW; simp
  unfold airyPcl
  split_ifs with h1 h2
  · simp [hW]
  · have hv : 0 < √(-t) := Real.sqrt_pos.mpr (by linarith)
    simp [hW, abs_div, abs_neg]
  · simp [hW]

lemma hasDerivAt_airyPcl {t ν : ℝ} (hν : 0 < ν) (hts : 0 < t + airyCell ν) :
    HasDerivAt (airyPcl t) (1 / (t + airyCell ν)) ν := by
  have hW := hasDerivAt_airyW hν
  have hid := airyW_sq_mul_deriv hν
  have hWsq := airyW_sq hν.le
  have hWpos := airyW_pos hν
  have hπ := Real.pi_pos
  generalize hW'def : √airyKap / 3 * ν ^ (-(2 / 3) : ℝ) = W' at hW hid
  rw [← hWsq] at hts ⊢
  have hid' : W' * (airyW ν) ^ 2 = π / 2 := by rw [mul_comm]; exact hid
  unfold airyPcl
  split_ifs with h1 h2
  · -- t > 0
    have hst : 0 < √t := Real.sqrt_pos.mpr h1
    have hst2 : (√t) ^ 2 = t := Real.sq_sqrt h1.le
    have h := (hW.sub (((hW.div_const (√t)).arctan).const_mul (√t))).const_mul (2 / π)
    refine h.congr_deriv ?_
    have e1 : 1 + ((airyW ν) / √t) ^ 2 = (t + (airyW ν) ^ 2) / t := by rw [div_pow, hst2]; field_simp
    have e2 : √t * (1 / (1 + ((airyW ν) / √t) ^ 2) * (W' / √t)) = W' * t / (t + (airyW ν) ^ 2) := by
      rw [e1]; field_simp
    rw [e2]
    have e3 : W' - W' * t / (t + (airyW ν) ^ 2) = W' * (airyW ν) ^ 2 / (t + (airyW ν) ^ 2) := by field_simp; ring
    rw [e3, hid']
    field_simp
  · -- t < 0
    have hv : 0 < √(-t) := Real.sqrt_pos.mpr (by linarith)
    have hv2 : (√(-t)) ^ 2 = -t := Real.sq_sqrt (by linarith)
    have hwv : √(-t) < (airyW ν) := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hp : 0 < (airyW ν) + √(-t) := by linarith
    have hm : 0 < (airyW ν) - √(-t) := by linarith
    have hq : (((airyW ν) - √(-t)) / ((airyW ν) + √(-t))) ≠ 0 := (div_pos hm hp).ne'
    have hA := (hW.sub_const (√(-t))).div (hW.add_const (√(-t))) hp.ne'
    have hL := (Real.hasDerivAt_log hq).comp ν hA
    have h := (hW.add (hL.const_mul (√(-t) / 2))).const_mul (2 / π)
    simp only [Real.log_abs]
    refine h.congr_deriv ?_
    field_simp
    have : t = -(√(-t)) ^ 2 := by rw [hv2]; ring
    nlinarith [hid', hv2]
  · have : t = 0 := by linarith [not_lt.mp h1, not_lt.mp h2]
    subst this
    have h := hW.const_mul (2 / π)
    refine h.congr_deriv ?_
    field_simp
    nlinarith [hid']

lemma continuousAt_inv_cell {t ν : ℝ} (hν : 0 < ν) (hts : 0 < t + airyCell ν) :
    ContinuousAt (fun x => 1 / (t + airyCell x)) ν := (hasDerivAt_inv_cell hν hts).continuousAt

/-- `∫_a^{a+n} dν/(t + s(ν)) = P_t(a+n) - P_t(a)` (for `t + s(a) > 0`, `a > 0`). -/
lemma airy_integral_inv_cell {t a : ℝ} (ha : 0 < a) (hts : 0 < t + airyCell a) (n : ℕ) :
    ∫ ν in a..(a + n), 1 / (t + airyCell ν) = airyPcl t (a + n) - airyPcl t a := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hge : ∀ x ∈ uIcc a (a + n), 0 < x ∧ 0 < t + airyCell x := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact ⟨ha.trans_le hx.1, by linarith [airyCell_mono ha.le hx.1]⟩
  refine integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_airyPcl (hge x hx).1 (hge x hx).2) ?_
  apply ContinuousOn.intervalIntegrable
  intro x hx
  exact (continuousAt_inv_cell (hge x hx).1 (hge x hx).2).continuousWithinAt

lemma tendsto_airyW_nat : Tendsto (fun M : ℕ => airyW ((M : ℝ) + 1 / 4)) atTop atTop := by
  have h1 : Tendsto (fun M : ℕ => (M : ℝ) + 1 / 4) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp h1
  exact h2.const_mul_atTop sqrt_airyKap_pos

/-- `P_0(ν) - P_t(ν) → √t` (`√t = 0` for `t ≤ 0`). -/
theorem airyPcl_diff_tendsto (t : ℝ) :
    Tendsto (fun M : ℕ => airyPcl 0 ((M : ℝ) + 1 / 4) - airyPcl t ((M : ℝ) + 1 / 4)) atTop (𝓝 (√t)) := by
  have hW := tendsto_airyW_nat
  have hπ := Real.pi_pos
  by_cases h1 : 0 < t
  · have hst : 0 < √t := Real.sqrt_pos.mpr h1
    have e : ∀ M : ℕ, airyPcl 0 ((M : ℝ) + 1 / 4) - airyPcl t ((M : ℝ) + 1 / 4) =
        2 / π * √t * Real.arctan (airyW ((M : ℝ) + 1 / 4) / √t) := by
      intro M
      simp only [airyPcl, h1, ite_true, lt_irrefl, ite_false]
      ring
    simp only [e]
    have h2 : Tendsto (fun M : ℕ => airyW ((M : ℝ) + 1 / 4) / √t) atTop atTop :=
      hW.atTop_div_const hst
    have h3 := ((Real.tendsto_arctan_atTop).mono_right nhdsWithin_le_nhds).comp h2
    have h4 := h3.const_mul (2 / π * √t)
    have hlim : 2 / π * √t * (π / 2) = √t := by field_simp
    rw [hlim] at h4
    simpa [Function.comp] using h4
  · by_cases h2 : t < 0
    · have hv : 0 < √(-t) := Real.sqrt_pos.mpr (by linarith)
      have hs0 : √t = 0 := Real.sqrt_eq_zero'.mpr (not_lt.mp h1)
      rw [hs0]
      have hpos : ∀ M : ℕ, 0 < airyW ((M : ℝ) + 1 / 4) := fun M =>
        airyW_pos (by have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; linarith)
      have e : ∀ M : ℕ, airyPcl 0 ((M : ℝ) + 1 / 4) - airyPcl t ((M : ℝ) + 1 / 4) =
          -(2 / π * (√(-t) / 2)) * Real.log |1 - 2 * √(-t) / (airyW ((M : ℝ) + 1 / 4) + √(-t))| := by
        intro M
        have hp := hpos M
        have : (airyW ((M : ℝ) + 1 / 4) - √(-t)) / (airyW ((M : ℝ) + 1 / 4) + √(-t)) =
            1 - 2 * √(-t) / (airyW ((M : ℝ) + 1 / 4) + √(-t)) := by
          have hne : airyW ((M : ℝ) + 1 / 4) + √(-t) ≠ 0 := by linarith
          generalize airyW ((M : ℝ) + 1 / 4) = W at hp hne ⊢
          field_simp; ring
        simp only [airyPcl, h2, ite_true, lt_irrefl, ite_false, h1, this]
        ring
      simp only [e]
      have h3 : Tendsto (fun M : ℕ => 2 * √(-t) / (airyW ((M : ℝ) + 1 / 4) + √(-t))) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds (hW.atTop_add tendsto_const_nhds)
      have h4 : Tendsto (fun M : ℕ => 1 - 2 * √(-t) / (airyW ((M : ℝ) + 1 / 4) + √(-t))) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h3
      have h5 := ((continuous_abs.tendsto 1).comp h4)
      have h6 := ((Real.continuousAt_log (by simp : |(1 : ℝ)| ≠ 0)).tendsto).comp h5
      have h7 := h6.const_mul (-(2 / π * (√(-t) / 2)))
      simpa using h7
    · have : t = 0 := by linarith [not_lt.mp h1, not_lt.mp h2]
      subst this
      simp only [airyPcl, lt_irrefl, ite_false, sub_self, Real.sqrt_zero]
      exact tendsto_const_nhds

lemma continuous_airyW : Continuous airyW :=
  continuous_const.mul (Real.continuous_rpow_const (by norm_num))

/-- For `U > 0`: `0 ≤ P_U(a) ≤ a/U`. -/
lemma airyPcl_pos_bounds {U a : ℝ} (hU : 0 < U) (ha : 0 < a) :
    0 ≤ airyPcl U a ∧ airyPcl U a ≤ a / U := by
  have hcont : ContinuousOn (airyPcl U) (Icc 0 a) := by
    have : Continuous (airyPcl U) := by
      have hst : 0 < √U := Real.sqrt_pos.mpr hU
      unfold airyPcl
      simp only [hU, ite_true]
      exact (continuous_airyW.sub (continuous_const.mul
        (Real.continuous_arctan.comp (continuous_airyW.div_const _)))).const_mul _
    exact this.continuousOn
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (airyPcl U) (fun ν => 1 / (U + airyCell ν)) ha hcont
    (fun x hx => hasDerivAt_airyPcl hx.1 (by have := airyCell_nonneg hx.1.le; linarith))
  rw [airyPcl_zero, sub_zero, sub_zero] at hξe
  have hc := airyCell_nonneg hξ.1.le
  have hpos : 0 < U + airyCell ξ := by linarith
  have e : airyPcl U a = a / (U + airyCell ξ) := by
    field_simp at hξe ⊢; linarith
  rw [e]
  refine ⟨by positivity, ?_⟩
  exact div_le_div_of_nonneg_left ha.le hU (by linarith)

/-- info: 'FormalResearch.Special.hasDerivAt_airyPcl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_airyPcl

/-- info: 'FormalResearch.Special.airy_integral_inv_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airy_integral_inv_cell

/-- info: 'FormalResearch.Special.airyPcl_diff_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyPcl_diff_tendsto

/-- info: 'FormalResearch.Special.airyPcl_pos_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airyPcl_pos_bounds

end FormalResearch.Special
