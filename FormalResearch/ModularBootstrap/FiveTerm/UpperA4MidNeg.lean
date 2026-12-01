module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg

/-!
# FIVE-U assembly A4, Mid cells: the negative side at `x` for unbounded `v`

From the `E4` identity `H = -ĥ e^{c'L} = C_pre c'^{1/3} I_half + C^up_sub c'^{-1/3} J_{3/2} + E_odd + Ẽ`, the one-sided `E4b` bound
on `ΔI` (the `Ai²` term is *retained*, with coefficient `κ_A C_pre c'^{1/3}/4`), the `E4b` bound on `J_{3/2}` and the `E4` bounds on
`B_1`, `Ẽ`: no bound on `v`.  The odd term `E_odd = 4π√(2π/(3x)) B_1 Ai(-v) Ai'(-v)` is absorbed by AM-GM against the `Ai²` term,
leaving `K c'^{-5/3} (1+v)^{1/2}` (`|Ai'(-v)| ≤ 5 (1+v)^{1/4}`).  What remains of the negative side is explicit:

`H ≥ (κ_A/4) C_pre c'^{1/3} Ai(-v)² - C_pre c'^{1/3} (M + e_I) + C^up_sub c'^{-1/3} (2^{2/3} v)^{1/2} e^{-2^{2/3} τ v} - (errors)`,

with `M = Mker v τ` (the leading `-C_pre c'^{1/3} M` cancels the `R(1-e^{-A})` of the height by the `E4` band clause) and
the `C_sub` term, which cancels `q_sub` of the height.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNeg

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped UpperA4Neg

/-- The explicit lower bound for `H`, `1 ≤ v` (no upper bound on `v`).  `S ≥ √(2π/(3x))`, `0 < c0 ≤ C_pre`. -/
theorem neg_mid_pt {Cs CB CE C4 c0 S : ℝ} (hC4 : 0 ≤ C4) (hc0 : 0 < c0) (hS : 0 ≤ S) :
    ∀ (c v τ x H Cpre Csub B1 Et : ℝ), 1 ≤ c → 1 ≤ v → 0 < τ → τ < 1 →
      Real.sqrt (2 * π / (3 * x)) ≤ S → c0 ≤ Cpre → |Csub| ≤ Cs → |B1| ≤ CB * c ^ (-(2 / 3) : ℝ) →
      |Et| ≤ CE * (c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
        c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) *
          Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0))) →
      DeltaI v τ - Mker v τ ≤ (1 / 2) * (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * airyAi (-v) ^ 2) +
        C4 * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2) : ℝ)) →
      |J32 v τ - (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))| ≤ C4 / v →
      H = Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ + Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ +
        4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0) + Et →
      1 / 4 * (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ)) * Cpre * c ^ (1 / 3 : ℝ) * airyAi (-v) ^ 2 -
          Cpre * c ^ (1 / 3 : ℝ) * (Mker v τ + C4 * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2) : ℝ))) +
          Csub * c ^ (-(1 / 3) : ℝ) * ((2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) -
          Cs * C4 * c ^ (-(1 / 3) : ℝ) / v -
          (4 * π * S * CB * c ^ (-(2 / 3) : ℝ)) ^ 2 * 25 * (1 + v) ^ (1 / 2 : ℝ) /
            (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * c0 * c ^ (1 / 3 : ℝ)) -
          CE * (c ^ (-(2 / 3) : ℝ) * (1 + v) ^ (-(1 / 2) : ℝ) + c⁻¹ +
            c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) ≤ H := by
  intro c v τ x H Cpre Csub B1 Et hc hv hτ0 hτ1 hSx hCpre hCs' hB hEt h3 h4 hid
  have hc0' : 0 < c := by linarith
  have hv0 : 0 < v := by linarith
  have ha : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0' _
  have hb : 0 < c ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hc0' _
  have hCp0 : 0 < Cpre := lt_of_lt_of_le hc0 hCpre
  have hcA : 0 < 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) := by positivity
  set kA : ℝ := 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) with hkA
  set e_I : ℝ := C4 * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2) : ℝ)) with he_I
  obtain ⟨hMk0, -⟩ := mker_bounds hv hτ0
  have hIh : Ihalf (-v) τ ≥ 1 / 2 * kA * airyAi (-v) ^ 2 - (Mker v τ + e_I) := by
    have hD : Ihalf (-v) τ = kA * airyAi (-v) ^ 2 - DeltaI v τ := by
      unfold DeltaI; ring
    rw [hD]; linarith only [h3]
  -- term 1
  have hT1 : Cpre * c ^ (1 / 3 : ℝ) * (1 / 2 * kA * airyAi (-v) ^ 2 - (Mker v τ + e_I)) ≤
      Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ :=
    mul_le_mul_of_nonneg_left hIh (by positivity)
  -- term 2
  have hJ : |Csub * c ^ (-(1 / 3) : ℝ) * (J32 v τ - (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) *
      Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)))| ≤ Cs * C4 * c ^ (-(1 / 3) : ℝ) / v := by
    rw [abs_mul, abs_mul, abs_of_pos hb]
    have h1 := mul_le_mul hCs' h4 (abs_nonneg _) ((abs_nonneg _).trans hCs')
    have h2 : |Csub| * (C4 / v) * c ^ (-(1 / 3) : ℝ) ≤ Cs * (C4 / v) * c ^ (-(1 / 3) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCs' (by positivity)) hb.le
    calc |Csub| * c ^ (-(1 / 3) : ℝ) * |J32 v τ - (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) *
          Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))|
        ≤ |Csub| * c ^ (-(1 / 3) : ℝ) * (C4 / v) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = |Csub| * (C4 / v) * c ^ (-(1 / 3) : ℝ) := by ring
      _ ≤ Cs * (C4 / v) * c ^ (-(1 / 3) : ℝ) := h2
      _ = Cs * C4 * c ^ (-(1 / 3) : ℝ) / v := by ring
  have hJl := neg_abs_le (Csub * c ^ (-(1 / 3) : ℝ) * (J32 v τ - (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) *
      Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))))
  have hT2 : Csub * c ^ (-(1 / 3) : ℝ) * ((2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) *
      Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))) - Cs * C4 * c ^ (-(1 / 3) : ℝ) / v ≤
      Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ := by
    nlinarith only [hJ, hJl]
  -- term 3: AM-GM
  set k : ℝ := 4 * π * Real.sqrt (2 * π / (3 * x)) * |B1| with hk
  have hk0 : 0 ≤ k := by positivity
  have hkS : k ≤ 4 * π * S * CB * c ^ (-(2 / 3) : ℝ) := by
    have h1 : Real.sqrt (2 * π / (3 * x)) * |B1| ≤ S * (CB * c ^ (-(2 / 3) : ℝ)) :=
      mul_le_mul hSx hB (abs_nonneg _) hS
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * π)
    rw [hk]; nlinarith only [this]
  have hE3 : |4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)| =
      k * (|airyAi (-v)| * |airyAi' (-v)|) := by
    simp only [hv, ite_true, mul_one]
    rw [hk, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * π),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  set a : ℝ := 1 / 4 * kA * Cpre * c ^ (1 / 3 : ℝ) with ha_def
  have ha0 : 0 < a := by positivity
  have hAi' : airyAi' (-v) ^ 2 ≤ 25 * (1 + v) ^ (1 / 2 : ℝ) := by
    have h2 := abs_airyAi'_le_of_nonpos (x := -v) (by linarith)
    rw [abs_neg, abs_of_nonneg hv0.le] at h2
    have hsq : ((1 + v) ^ (1 / 4 : ℝ)) ^ 2 = (1 + v) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have h3' : |airyAi' (-v)| ^ 2 ≤ (5 * (1 + v) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at h3'
    nlinarith only [h3', hsq]
  have hAM : k * (|airyAi (-v)| * |airyAi' (-v)|) ≤ a * airyAi (-v) ^ 2 + k ^ 2 * airyAi' (-v) ^ 2 / (4 * a) := by
    have h0 : 0 ≤ (2 * a * |airyAi (-v)| - k * |airyAi' (-v)|) ^ 2 := sq_nonneg _
    have e1 : |airyAi (-v)| ^ 2 = airyAi (-v) ^ 2 := sq_abs _
    have e2 : |airyAi' (-v)| ^ 2 = airyAi' (-v) ^ 2 := sq_abs _
    rw [← sub_nonneg]
    have : a * airyAi (-v) ^ 2 + k ^ 2 * airyAi' (-v) ^ 2 / (4 * a) - k * (|airyAi (-v)| * |airyAi' (-v)|) =
        (2 * a * |airyAi (-v)| - k * |airyAi' (-v)|) ^ 2 / (4 * a) := by
      rw [← e1, ← e2]; field_simp; ring
    rw [this]; positivity
  have hrem : k ^ 2 * airyAi' (-v) ^ 2 / (4 * a) ≤
      (4 * π * S * CB * c ^ (-(2 / 3) : ℝ)) ^ 2 * 25 * (1 + v) ^ (1 / 2 : ℝ) / (kA * c0 * c ^ (1 / 3 : ℝ)) := by
    have hk2 : k ^ 2 ≤ (4 * π * S * CB * c ^ (-(2 / 3) : ℝ)) ^ 2 := pow_le_pow_left₀ hk0 hkS 2
    have hq : kA * c0 * c ^ (1 / 3 : ℝ) ≤ 4 * a := by
      have : kA * c0 * c ^ (1 / 3 : ℝ) ≤ kA * Cpre * c ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCpre hcA.le) ha.le
      rw [ha_def]; nlinarith only [this]
    have hq0 : 0 < kA * c0 * c ^ (1 / 3 : ℝ) := by positivity
    have hnum : k ^ 2 * airyAi' (-v) ^ 2 ≤
        (4 * π * S * CB * c ^ (-(2 / 3) : ℝ)) ^ 2 * (25 * (1 + v) ^ (1 / 2 : ℝ)) :=
      mul_le_mul hk2 hAi' (sq_nonneg _) (sq_nonneg _)
    calc k ^ 2 * airyAi' (-v) ^ 2 / (4 * a)
        ≤ k ^ 2 * airyAi' (-v) ^ 2 / (kA * c0 * c ^ (1 / 3 : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hq0 hq
      _ ≤ (4 * π * S * CB * c ^ (-(2 / 3) : ℝ)) ^ 2 * (25 * (1 + v) ^ (1 / 2 : ℝ)) / (kA * c0 * c ^ (1 / 3 : ℝ)) :=
          div_le_div_of_nonneg_right hnum hq0.le
      _ = _ := by ring
  have hlow3 := neg_abs_le (4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0))
  rw [hE3] at hlow3
  -- term 4
  have hlow4 := neg_abs_le Et
  rw [max_eq_left hv0.le] at hEt
  have hid' := hid
  have key : 1 / 4 * kA * Cpre * c ^ (1 / 3 : ℝ) * airyAi (-v) ^ 2 =
      Cpre * c ^ (1 / 3 : ℝ) * (1 / 2 * kA * airyAi (-v) ^ 2) - a * airyAi (-v) ^ 2 := by
    rw [ha_def]; ring
  have e1 : Cpre * c ^ (1 / 3 : ℝ) * (1 / 2 * kA * airyAi (-v) ^ 2 - (Mker v τ + e_I)) =
      Cpre * c ^ (1 / 3 : ℝ) * (1 / 2 * kA * airyAi (-v) ^ 2) - Cpre * c ^ (1 / 3 : ℝ) * (Mker v τ + e_I) := by ring
  rw [hid']
  rw [e1] at hT1
  linarith only [hT1, hT2, hAM, hrem, hlow3, hlow4, hEt, key]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNeg.neg_mid_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms neg_mid_pt

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidNeg
