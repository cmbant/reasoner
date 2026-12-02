module

public import Mathlib

/-! # A5 assembly: elementary size facts for the `c → ∞` bookkeeping

`log c / c`, `c^{-p}` and `c^p` eventually small / large; `1 ≤ log c` from `3 ≤ c`.  Class: proved. -/

@[expose] public section

open Filter
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPSizes

theorem one_le_log {c : ℝ} (hc : 3 ≤ c) : 1 ≤ Real.log c := by
  have h : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith only [this]
  have := Real.log_le_log (Real.exp_pos 1) (h.trans hc)
  rwa [Real.log_exp] at this

theorem log_div_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ c : ℝ in atTop, Real.log c / c ≤ ε := by
  have h := Real.isLittleO_log_id_atTop.def hε
  filter_upwards [h, eventually_gt_atTop 0] with c hc hc0
  rw [div_le_iff₀ hc0]
  have := (le_abs_self (Real.log c)).trans hc
  simpa [abs_of_pos hc0, mul_comm] using this

theorem log_le_rpow {r : ℝ} (hr : 0 < r) : ∀ᶠ c : ℝ in atTop, Real.log c ≤ c ^ r := by
  have h := (isLittleO_log_rpow_atTop hr).def one_pos
  filter_upwards [h, eventually_gt_atTop 0] with c hc hc0
  have := (le_abs_self (Real.log c)).trans hc
  simpa [abs_of_pos (Real.rpow_pos_of_pos hc0 r)] using this

theorem rpow_ge {a p M : ℝ} (ha : 0 < a) (hp : 0 < p) : ∀ᶠ c : ℝ in atTop, M ≤ a * c ^ p := by
  have h := (tendsto_rpow_atTop hp).const_mul_atTop ha
  exact h.eventually_ge_atTop M

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPSizes
