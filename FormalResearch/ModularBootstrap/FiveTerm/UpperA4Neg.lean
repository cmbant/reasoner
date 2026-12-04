module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.Special.AiryKernelOpSharp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Shell
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Amp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperB0Limit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipLink

/-!
# FIVE-U assembly A4, step (γ): the negative-side bound on bounded `v`

Pointwise algebra behind the cell-1 and low-cell comparisons of `c13_regionI` (3): from the `E4` identity
`-ĥ e^{c'L} = C_pre c'^{1/3} I_half + C^up_sub c'^{-1/3} J_{3/2} + E_odd + Ẽ`, the one-sided `E4b` bound on `ΔI`, the `E4b` bound on
`J_{3/2}`, the `E4` bounds on `|B_1|`, `Ẽ` and bounds on `C_pre`, `C^up_sub`, and the Airy envelopes `|Ai(-v)| ≤ 3`,
`|Ai'(-v)| ≤ 5 (1+v)^{1/4}`:
for `1 ≤ v ≤ V`, `0 < τ < 1`,
`-ĥ e^{c'L} ≥ -K (1+V) (c'^{1/3} τ + c'^{-1/3})`, with `K` depending only on the constants.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Ramped

/-- `|Ai(-v) Ai'(-v)| ≤ 15` for `v ≥ 0`. -/
lemma airy_prod_le {v : ℝ} (hv : 0 ≤ v) : |airyAi (-v) * airyAi' (-v)| ≤ 15 := by
  have h1 := abs_airyAi_le_of_nonpos (x := -v) (by linarith)
  have h2 := abs_airyAi'_le_of_nonpos (x := -v) (by linarith)
  rw [abs_neg, abs_of_nonneg hv] at h1 h2
  have hp : (1 + v) ^ (-(1 / 4) : ℝ) * (1 + v) ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have p1 : 0 ≤ (1 + v) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg (by linarith) _
  have p2 : 0 ≤ (1 + v) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [abs_mul]
  calc |airyAi (-v)| * |airyAi' (-v)| ≤ (3 * (1 + v) ^ (-(1 / 4) : ℝ)) * (5 * (1 + v) ^ (1 / 4 : ℝ)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 15 * ((1 + v) ^ (-(1 / 4) : ℝ) * (1 + v) ^ (1 / 4 : ℝ)) := by ring
    _ = 15 := by rw [hp]; ring

/-- `0 ≤ M(v, τ) ≤ κ_M τ v` for `v ≥ 1`, `τ > 0`, `κ_M = 2^{-1/3} √π 2^{2/3}`. -/
lemma mker_bounds {v τ : ℝ} (hv : 1 ≤ v) (hτ : 0 < τ) :
    0 ≤ Mker v τ ∧ Mker v τ ≤ 2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * 2 ^ (2 / 3 : ℝ) * τ * v := by
  have hv0 : 0 < v := by linarith
  have h2 : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2' : (0 : ℝ) < 2 ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hp : 0 < v ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hv0 _
  have hp1 : v ^ (-(1 / 2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hv (by norm_num)
  have hy : 0 < 2 ^ (2 / 3 : ℝ) * τ * v := by positivity
  have he1 : Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have he2 : 1 - 2 ^ (2 / 3 : ℝ) * τ * v ≤ Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) := by
    have := Real.add_one_le_exp (-(2 ^ (2 / 3 : ℝ) * τ * v)); linarith
  have hsq := Real.sqrt_pos.2 Real.pi_pos
  unfold Mker
  have hA : 0 < 2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ) := by positivity
  constructor
  · exact mul_nonneg hA.le (by linarith)
  · calc 2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ) * (1 - Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)))
        ≤ 2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ) * (2 ^ (2 / 3 : ℝ) * τ * v) :=
          mul_le_mul_of_nonneg_left (by linarith) hA.le
      _ ≤ 2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * 1 * (2 ^ (2 / 3 : ℝ) * τ * v) := by
          have : 2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * v ^ (-(1 / 2) : ℝ) ≤ 2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * 1 :=
            mul_le_mul_of_nonneg_left hp1 (by positivity)
          exact mul_le_mul_of_nonneg_right this hy.le
      _ = _ := by ring

/-- `|J_{3/2}(v, τ)| ≤ C_4 + 2^{2/3} v` from the `E4b` line `|J - √(2^{2/3}v) e^{-…}| ≤ C_4/v`. -/
lemma j32_le {v τ C4 : ℝ} (hv : 1 ≤ v) (hτ : 0 < τ) (hC4 : 0 ≤ C4)
    (h : |J32 v τ - (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))| ≤ C4 / v) :
    |J32 v τ| ≤ C4 + 2 ^ (2 / 3 : ℝ) * v := by
  have hv0 : 0 < v := by linarith
  have h2 : (1 : ℝ) ≤ 2 ^ (2 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hw : 1 ≤ 2 ^ (2 / 3 : ℝ) * v := by nlinarith only [h2, hv]
  have hs : (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) ≤ 2 ^ (2 / 3 : ℝ) * v := by
    calc (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) ≤ (2 ^ (2 / 3 : ℝ) * v) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hw (by norm_num)
      _ = _ := Real.rpow_one _
  have hs0 : 0 ≤ (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  have he : Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have : 0 < 2 ^ (2 / 3 : ℝ) * τ * v := by positivity
                              linarith)
  have he0 := Real.exp_pos (-(2 ^ (2 / 3 : ℝ) * τ * v))
  have hm : (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) ≤
      2 ^ (2 / 3 : ℝ) * v := by
    calc _ ≤ (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left he hs0
      _ ≤ _ := by linarith
  have hC : C4 / v ≤ C4 := div_le_self hC4 hv
  have := abs_sub_abs_le_abs_sub (J32 v τ)
    ((2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)))
  rw [abs_of_nonneg (mul_nonneg hs0 he0.le)] at this
  linarith only [this, h, hC, hm]

/-- The `c'`-power absorptions used for `Ẽ`: for `c ≥ 1`. -/
lemma rpow_absorb {c : ℝ} (hc : 1 ≤ c) :
    c ^ (-(2 / 3) : ℝ) ≤ c ^ (-(1 / 3) : ℝ) ∧ c⁻¹ ≤ c ^ (-(1 / 3) : ℝ) ∧
      c ^ (-(4 / 3) : ℝ) * Real.log c ≤ 3 * c ^ (-(1 / 3) : ℝ) := by
  have hc0 : 0 < c := by linarith
  have e1 : c ^ (-(2 / 3) : ℝ) ≤ c ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
  have e2 : c⁻¹ ≤ c ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
  refine ⟨e1, e2, ?_⟩
  have hl := UpperA4.log_le_three_rpow hc
  have hp : 0 < c ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hr : c ^ (-(4 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = c⁻¹ := by
    rw [← Real.rpow_add hc0, show (-(4 / 3) + 1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  calc c ^ (-(4 / 3) : ℝ) * Real.log c ≤ c ^ (-(4 / 3) : ℝ) * (3 * c ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hl hp.le
    _ = 3 * c⁻¹ := by rw [← hr]; ring
    _ ≤ 3 * c ^ (-(1 / 3) : ℝ) := by linarith only [e2]

/-- **The negative side on bounded `v`** (pointwise form of the `C_neg` bound of the TeX proof of C13 (3), cells `n ≤ n_0`).
All hypotheses are instances of the `E4`, `E4b` clauses (`τ = τ_reg`, `v = κσ̂(x)`, `H = -ĥ e^{c'L}`) and bounds on
`C_pre`, `C^up_sub`; `K` depends only on their constants. -/
theorem neg_bdd_pt {Cp Cs CB CE C4 : ℝ} (hCp : 0 ≤ Cp) (hCs : 0 ≤ Cs) (hCB : 0 ≤ CB) (hCE : 0 ≤ CE)
    (hC4 : 0 ≤ C4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c v V τ x H Cpre Csub B1 Et : ℝ), 1 ≤ c → 1 ≤ v → v ≤ V → 0 < τ → τ < 1 →
      xiStar ≤ x → 0 ≤ Cpre → Cpre ≤ Cp → |Csub| ≤ Cs → |B1| ≤ CB * c ^ (-(2 / 3) : ℝ) →
      |Et| ≤ CE * (c ^ (-(2 / 3) : ℝ) * (1 + max v 0) ^ (-(1 / 2) : ℝ) + c⁻¹ +
        c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + max v 0) ^ (1 / 2 : ℝ) *
          Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * max v 0))) →
      DeltaI v τ - Mker v τ ≤ (1 / 2) * (2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * airyAi (-v) ^ 2) +
        C4 * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2) : ℝ)) →
      |J32 v τ - (2 ^ (2 / 3 : ℝ) * v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v))| ≤ C4 / v →
      H = Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ + Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ +
        4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0) + Et →
      -(K * (1 + V)) * (c ^ (1 / 3 : ℝ) * τ + c ^ (-(1 / 3) : ℝ)) ≤ H := by
  have hξ := xiStar_pos
  have hpi := Real.pi_pos
  set kM : ℝ := 2 ^ (-(1 / 3) : ℝ) * Real.sqrt π * 2 ^ (2 / 3 : ℝ) with hkM
  have hkM0 : 0 ≤ kM := by positivity
  set S : ℝ := Real.sqrt (2 * π / (3 * xiStar)) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  refine ⟨Cp * (kM + 2 * C4) + Cs * (C4 + 2 ^ (2 / 3 : ℝ)) + 60 * π * S * CB + 5 * CE, by positivity,
    fun c v V τ x H Cpre Csub B1 Et hc hv hvV hτ0 hτ1 hx hC0 hCp' hCs' hB hEt h3 h4 hid => ?_⟩
  have hc0 : 0 < c := by linarith
  have hv0 : 0 < v := by linarith
  have hV1 : 1 ≤ V := hv.trans hvV
  have ha : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hb : 0 < c ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  obtain ⟨hMk0, hMk⟩ := mker_bounds hv hτ0
  obtain ⟨ab1, ab2, ab3⟩ := rpow_absorb hc
  have hcA : 0 < 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) := by positivity
  -- term 1
  have he4 : C4 * (τ * v ^ (-(5 / 2) : ℝ) + τ ^ 2 * v ^ (-(3 / 2 : ℝ))) ≤ C4 * (2 * τ) := by
    have p1 : v ^ (-(5 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv (by norm_num)
    have p2 : v ^ (-(3 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv (by norm_num)
    have q1 := Real.rpow_nonneg hv0.le (-(5 / 2) : ℝ)
    have q2 := Real.rpow_nonneg hv0.le (-(3 / 2) : ℝ)
    refine mul_le_mul_of_nonneg_left ?_ hC4
    nlinarith only [mul_le_mul_of_nonneg_left p1 hτ0.le, mul_le_mul_of_nonneg_left p2 (sq_nonneg τ), hτ0, hτ1]
  have hIh : Ihalf (-v) τ ≥ -(kM * τ * v + C4 * (2 * τ)) := by
    have hD : Ihalf (-v) τ = 2 ^ (2 / 3 : ℝ) * π ^ (3 / 2 : ℝ) * airyAi (-v) ^ 2 - DeltaI v τ := by
      unfold DeltaI; ring
    have := sq_nonneg (airyAi (-v))
    nlinarith only [hD, h3, he4, hMk, this, hcA, mul_nonneg hcA.le this]
  have hT1 : -(Cp * c ^ (1 / 3 : ℝ) * (kM * τ * v + C4 * (2 * τ))) ≤
      Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ := by
    have hpos : 0 ≤ kM * τ * v + C4 * (2 * τ) := by positivity
    have h1 : Cpre * c ^ (1 / 3 : ℝ) * (-(kM * τ * v + C4 * (2 * τ))) ≤ Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ :=
      mul_le_mul_of_nonneg_left hIh (by positivity)
    have h2 : Cpre * c ^ (1 / 3 : ℝ) * (kM * τ * v + C4 * (2 * τ)) ≤
        Cp * c ^ (1 / 3 : ℝ) * (kM * τ * v + C4 * (2 * τ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCp' ha.le) hpos
    linarith only [h1, h2]
  -- term 2
  have hJ := j32_le hv hτ0 hC4 h4
  have hT2 : |Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ| ≤ Cs * (C4 + 2 ^ (2 / 3 : ℝ) * v) * c ^ (-(1 / 3) : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos hb]
    have := mul_le_mul hCs' hJ (abs_nonneg _) hCs
    nlinarith only [this, hb]
  -- term 3
  have hT3 : |4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0)| ≤
      60 * π * S * CB * c ^ (-(1 / 3) : ℝ) := by
    simp only [hv, ite_true, mul_one]
    have hsx : Real.sqrt (2 * π / (3 * x)) ≤ S := by
      refine Real.sqrt_le_sqrt ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hap := airy_prod_le hv0.le
    have e : 4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) =
        (4 * π * Real.sqrt (2 * π / (3 * x)) * B1) * (airyAi (-v) * airyAi' (-v)) := by ring
    rw [e, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * π),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hB' : |B1| ≤ CB * c ^ (-(1 / 3) : ℝ) := hB.trans (mul_le_mul_of_nonneg_left ab1 hCB)
    have h1 : 4 * π * Real.sqrt (2 * π / (3 * x)) * |B1| ≤ 4 * π * S * (CB * c ^ (-(1 / 3) : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsx (by positivity)) hB' (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hap (abs_nonneg _) (by positivity)
    nlinarith only [h2, hb]
  -- term 4
  have hT4 : |Et| ≤ 5 * CE * (1 + V) * c ^ (-(1 / 3) : ℝ) := by
    refine hEt.trans ?_
    rw [max_eq_left hv0.le]
    have p1 : (1 + v) ^ (-(1 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have p2 : (1 + v) ^ (1 / 2 : ℝ) ≤ 1 + v := by
      calc (1 + v) ^ (1 / 2 : ℝ) ≤ (1 + v) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = 1 + v := Real.rpow_one _
    have p3 : Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have : 0 < 2 ^ (2 / 3 : ℝ) * τ * v := by positivity
                                linarith)
    have q1 := Real.rpow_nonneg hc0.le (-(2 / 3) : ℝ)
    have q2 : 0 ≤ (1 + v) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have q3 := Real.exp_pos (-(2 ^ (2 / 3 : ℝ) * τ * v))
    have hlog : 0 ≤ Real.log c := Real.log_nonneg hc
    have hc43 : 0 ≤ c ^ (-(4 / 3) : ℝ) * Real.log c := mul_nonneg (Real.rpow_nonneg hc0.le _) hlog
    have t1 : c ^ (-(2 / 3) : ℝ) * (1 + v) ^ (-(1 / 2) : ℝ) ≤ c ^ (-(1 / 3) : ℝ) :=
      (mul_le_of_le_one_right q1 p1).trans ab1
    have t3 : c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) ≤
        3 * c ^ (-(1 / 3) : ℝ) * (1 + V) := by
      have s1 : c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + v) ^ (1 / 2 : ℝ) ≤ 3 * c ^ (-(1 / 3) : ℝ) * (1 + V) :=
        mul_le_mul ab3 (p2.trans (by linarith)) q2 (by positivity)
      calc _ ≤ c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + v) ^ (1 / 2 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left p3 (by positivity)
        _ ≤ _ := by linarith
    have : c ^ (-(1 / 3) : ℝ) * 1 ≤ c ^ (-(1 / 3) : ℝ) * (1 + V) :=
      mul_le_mul_of_nonneg_left (by linarith) hb.le
    have hh : c ^ (-(2 / 3) : ℝ) * (1 + v) ^ (-(1 / 2) : ℝ) + c⁻¹ +
        c ^ (-(4 / 3) : ℝ) * Real.log c * (1 + v) ^ (1 / 2 : ℝ) * Real.exp (-(2 ^ (2 / 3 : ℝ) * τ * v)) ≤
        5 * (1 + V) * c ^ (-(1 / 3) : ℝ) := by nlinarith only [t1, ab2, t3, this]
    nlinarith only [mul_le_mul_of_nonneg_left hh hCE]
  -- assemble
  have hT1' : -(Cp * (kM + 2 * C4) * (1 + V) * (c ^ (1 / 3 : ℝ) * τ)) ≤
      Cpre * c ^ (1 / 3 : ℝ) * Ihalf (-v) τ := by
    refine le_trans ?_ hT1
    have : kM * τ * v + C4 * (2 * τ) ≤ (kM + 2 * C4) * (1 + V) * τ := by
      nlinarith only [mul_le_mul_of_nonneg_left hvV (mul_nonneg hkM0 hτ0.le), mul_nonneg hC4 hτ0.le,
        mul_nonneg hkM0 hτ0.le, mul_nonneg (mul_nonneg hC4 hτ0.le) (by linarith : (0 : ℝ) ≤ V)]
    have h5 := mul_le_mul_of_nonneg_left this (mul_nonneg hCp ha.le)
    nlinarith only [h5]
  have hT2' : Cs * (C4 + 2 ^ (2 / 3 : ℝ) * v) * c ^ (-(1 / 3) : ℝ) ≤
      Cs * (C4 + 2 ^ (2 / 3 : ℝ)) * (1 + V) * c ^ (-(1 / 3) : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hb.le
    have h2 : (0 : ℝ) ≤ 2 ^ (2 / 3 : ℝ) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hvV h2, mul_nonneg hC4 (by linarith : (0 : ℝ) ≤ V), h2, hCs,
      mul_nonneg hCs (mul_nonneg h2 (by linarith : (0 : ℝ) ≤ V)), mul_nonneg hCs (mul_nonneg hC4 (by linarith : (0 : ℝ) ≤ V)),
      mul_nonneg hCs hC4, mul_nonneg hCs h2]
  have hT3' : 60 * π * S * CB * c ^ (-(1 / 3) : ℝ) ≤ 60 * π * S * CB * (1 + V) * c ^ (-(1 / 3) : ℝ) := by
    have : 0 ≤ 60 * π * S * CB := by positivity
    nlinarith only [mul_nonneg this hb.le, mul_nonneg (mul_nonneg this hb.le) (by linarith : (0 : ℝ) ≤ V)]
  have hlow := neg_abs_le (Csub * c ^ (-(1 / 3) : ℝ) * J32 v τ)
  have hlow3 := neg_abs_le (4 * π * Real.sqrt (2 * π / (3 * x)) * B1 * airyAi (-v) * airyAi' (-v) * (if 1 ≤ v then 1 else 0))
  have hlow4 := neg_abs_le Et
  set A : ℝ := c ^ (1 / 3 : ℝ) * τ with hA
  set B : ℝ := c ^ (-(1 / 3) : ℝ) with hB'
  set W : ℝ := 1 + V with hW
  have hA0 : 0 ≤ A := by positivity
  have hW0 : 0 ≤ W := by linarith
  have k1 : 0 ≤ Cp * (kM + 2 * C4) := by positivity
  have k2 : 0 ≤ Cs * (C4 + 2 ^ (2 / 3 : ℝ)) := by positivity
  have k3 : 0 ≤ 60 * π * S * CB := by positivity
  have k4 : 0 ≤ 5 * CE := by positivity
  have key : -(Cp * (kM + 2 * C4) * W * A) - (Cs * (C4 + 2 ^ (2 / 3 : ℝ)) * W * B) -
      (60 * π * S * CB * W * B) - (5 * CE * W * B) ≤ H := by
    rw [hid]
    linarith only [hT1', hT2, hT2', hT3, hT3', hT4, hlow, hlow3, hlow4]
  have e : (Cp * (kM + 2 * C4) + Cs * (C4 + 2 ^ (2 / 3 : ℝ)) + 60 * π * S * CB + 5 * CE) * W * (A + B) =
      Cp * (kM + 2 * C4) * W * A + Cs * (C4 + 2 ^ (2 / 3 : ℝ)) * W * B + 60 * π * S * CB * W * B + 5 * CE * W * B +
      (Cs * (C4 + 2 ^ (2 / 3 : ℝ)) + 60 * π * S * CB + 5 * CE) * W * A +
      Cp * (kM + 2 * C4) * W * B := by ring
  have nn : 0 ≤ (Cs * (C4 + 2 ^ (2 / 3 : ℝ)) + 60 * π * S * CB + 5 * CE) * W * A +
      Cp * (kM + 2 * C4) * W * B :=
    add_nonneg (mul_nonneg (mul_nonneg (add_nonneg (add_nonneg k2 k3) k4) hW0) hA0)
      (mul_nonneg (mul_nonneg k1 hW0) hb.le)
  nlinarith only [key, e, nn]

/-- `a(ξ_*) = 0` (tip chart: `a = -K τ`, `τ(ξ_*) = 0`). -/
lemma aOfX_xiStar : aOfX xiStar = 0 := by
  obtain ⟨r, κ, a₁, hr, hκ, ha₁, H⟩ := upperTip_chart
  have h := (H xiStar (by simpa using hr)).2.2.2.2.2.2 le_rfl
  rw [h, langerTau_xiStar, mul_zero]

/-- **`C_pre` is bounded near the tip, for any `B` with `B 0 0 = L > 0`** (anchor at `ξ_*` and the mean value theorem): from
the `E4` data `C_pre ∈ C¹`, `|C_pre'| ≤ C` on `[ξ_*, x]` and the closeness clause at `x = ξ_*` (`a(ξ_*) = 0`, `B(0;0) = L`).
Generic in `B`: the Virasoro `cpre_upper` (`B0ev`) and the general `cpre_upperOf D` (`D.B0ev`) are instances. -/
theorem cpre_upper_gen (B : ℂ → ℂ → ℂ) (L : ℝ) (hL : 0 < L) (hB : B 0 0 = (L : ℂ)) :
    ∀ (Cpre : ℝ → ℝ) (C δ c x X : ℝ), ContDiff ℝ 1 Cpre → 0 ≤ C → 0 ≤ δ → δ ≤ 1 →
    1 ≤ c → xiStar ≤ x → x - xiStar ≤ X → (∀ y ∈ Icc xiStar x, |deriv Cpre y| ≤ C) →
    |Cpre xiStar - 2 * Real.sqrt (2 / (3 * xiStar)) * (B (-(aOfX xiStar : ℂ)) (aOfX xiStar : ℂ)).re| ≤
      C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * xiStar)) * |(B (-(aOfX xiStar : ℂ)) (aOfX xiStar : ℂ)).re|) →
    Cpre x ≤ (1 + 2 * C) * (2 * Real.sqrt (2 / (3 * xiStar)) * L) + C * X := by
  refine fun Cpre C δ c x X hCd hC hδ0 hδ1 hc hx hxX hd hcl => ?_
  have hξ := xiStar_pos
  rw [aOfX_xiStar] at hcl
  simp only [Complex.ofReal_zero, neg_zero, hB, Complex.ofReal_re] at hcl
  rw [abs_of_pos hL] at hcl
  set cs : ℝ := 2 * Real.sqrt (2 / (3 * xiStar)) with hcs
  have hcs0 : 0 ≤ cs := by positivity
  have hcinv : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  have h1 : Cpre xiStar ≤ (1 + 2 * C) * (cs * L) := by
    have := (abs_le.mp hcl).2
    have h2 : C * (δ + c⁻¹) * (cs * L) ≤ 2 * C * (cs * L) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hC, hδ1, hcinv]) (by positivity)
    nlinarith only [this, h2]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Cpre) (s := Icc xiStar x) (C := C)
    (fun y _ => (hCd.differentiable (by norm_num)) y) (fun y hy => by simpa using hd y hy) (convex_Icc _ _)
    (⟨le_rfl, hx⟩ : xiStar ∈ Icc xiStar x) (⟨hx, le_rfl⟩ : x ∈ Icc xiStar x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hx)] at hmvt
  have h3 := (abs_le.mp (by simpa [Real.norm_eq_abs] using hmvt : |Cpre x - Cpre xiStar| ≤ C * (x - xiStar))).2
  nlinarith only [h1, h3, mul_le_mul_of_nonneg_left hxX hC]

/-- **`C_pre` is bounded near the tip** (Virasoro `B0ev`): instance of `cpre_upper_gen`. -/
theorem cpre_upper : ∃ L : ℝ, 0 < L ∧ ∀ (Cpre : ℝ → ℝ) (C δ c x X : ℝ), ContDiff ℝ 1 Cpre → 0 ≤ C → 0 ≤ δ → δ ≤ 1 →
    1 ≤ c → xiStar ≤ x → x - xiStar ≤ X → (∀ y ∈ Icc xiStar x, |deriv Cpre y| ≤ C) →
    |Cpre xiStar - 2 * Real.sqrt (2 / (3 * xiStar)) * (B0ev (-(aOfX xiStar : ℂ)) (aOfX xiStar : ℂ)).re| ≤
      C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * xiStar)) * |(B0ev (-(aOfX xiStar : ℂ)) (aOfX xiStar : ℂ)).re|) →
    Cpre x ≤ (1 + 2 * C) * (2 * Real.sqrt (2 / (3 * xiStar)) * L) + C * X := by
  obtain ⟨L, hL, -, hB, -⟩ := B0_zero_zero_pos
  exact ⟨L, hL, cpre_upper_gen B0ev L hL hB⟩

/-- **`D.B0ev 0 0 = ampB0Of D 0 0`** over `D : UpperDatum` (the `hB0ev_eq` identification at `q = 0`, `a = 0`). -/
lemma B0ev_zero_zero_of (D : OuterStrip.UpperDatum) : D.B0ev 0 0 = ampB0Of D 0 0 := by
  obtain ⟨r, hr, h⟩ := D.hB0ev_eq
  have := h 0 (by simpa using hr) 0 (by rw [norm_zero]; exact pow_pos hr 2)
  simp only [Complex.ofReal_zero] at this
  rw [this]
  have h0 : ((0 : ℂ) ^ (2⁻¹ : ℂ)) = 0 := Complex.zero_cpow (by norm_num)
  unfold EvenOddSplit.evenPart EvenOddSplit.evenKernel ampB0Of
  simp only [h0, neg_zero]
  ring

/-- **`C_pre` is bounded near the tip over `D : UpperDatum`** (`D.B0ev`; `B_{0,ev}(0;0) = Re ampB0Of D 0 0 > 0`). -/
theorem cpre_upperOf (D : OuterStrip.UpperDatum) : ∃ L : ℝ, 0 < L ∧ ∀ (Cpre : ℝ → ℝ) (C δ c x X : ℝ), ContDiff ℝ 1 Cpre → 0 ≤ C → 0 ≤ δ → δ ≤ 1 →
    1 ≤ c → xiStar ≤ x → x - xiStar ≤ X → (∀ y ∈ Icc xiStar x, |deriv Cpre y| ≤ C) →
    |Cpre xiStar - 2 * Real.sqrt (2 / (3 * xiStar)) * (D.B0ev (-(aOfX xiStar : ℂ)) (aOfX xiStar : ℂ)).re| ≤
      C * (δ + c⁻¹) * (2 * Real.sqrt (2 / (3 * xiStar)) * |(D.B0ev (-(aOfX xiStar : ℂ)) (aOfX xiStar : ℂ)).re|) →
    Cpre x ≤ (1 + 2 * C) * (2 * Real.sqrt (2 / (3 * xiStar)) * L) + C * X := by
  obtain ⟨him, hre⟩ := ampB0Of_zero_zero_pos D
  have hB : D.B0ev 0 0 = (((ampB0Of D 0 0).re : ℝ) : ℂ) := by
    rw [B0ev_zero_zero_of D]; apply Complex.ext <;> simp [him]
  exact ⟨_, hre, cpre_upper_gen D.B0ev _ hre hB⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg.neg_bdd_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms neg_bdd_pt

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg.cpre_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cpre_upper

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg.cpre_upper_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cpre_upper_gen

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg.B0ev_zero_zero_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms B0ev_zero_zero_of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg.cpre_upperOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cpre_upperOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4Neg
