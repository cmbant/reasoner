module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZEqL16

/-!
# SPIN-Z Part L (L1b, part ii / completing `spinnotes:L3`): Part II elimination against `dB_eff` (`eq:L18`)

Paper III, `spinning_integer_liouville.tex`, Lemma `spinnotes:L3`(3), equation `eq:L18`
(statement lines 197–201, proof line 222).

For all `a ≥ 100`, every `Φ ∈ SpinTestClass a`, and any `Tcut ≥ (kappaStar - 0.01) * a`,
`T ≤ (kappaStar + 0.01) * a`:
`∫ x in narOmega ∩ {x | x.1 + x.2 < T}, ∑' (p, q, r), 1_{t' ≥ Tcut} |H^{(8, 6, 1)}_{Φ, |j'|}(b')| d(narainBeff a) ≤ C5 * a^6 * exp(-0.80 * a) * M[Φ]`,
where `(t_L', t_R') = (t_L + 6 p + r, t_R + 6 q + r)`, `t' = t_L' + t_R'`, `j' = t_L' - t_R'`, and
`b' = √(min(t_L', t_R') / (2 a))`.

Proof outline:
1. Elementary enclosures (`arsinh_one_gt_088`, `arsinh_one_lt_089`, `gammaK_lt_15_div_16`) give
   `1.955 * π * √(2 * (kappaStar - 0.01)) - (2 * π * (kappaStar + 0.01) + 2 * gammaK) > 0.80`
   (`eqL18_margin_gt`).
2. `thermal_le` (`SpinZNarainMeasure`) yields
   `narainBeff a {x | x.1 + x.2 < T} ≤ ofReal ((2 * CSing + 2) * exp(2 π T + 2 γ a))`
   (`narainBeff_lt_le`).
3. Splitting `2 * slitMass (1 / 100) > 1.959 = 1.955 + 0.004` in `abs_h8ShiftOp_6_1_le` +
   `spinZ_eqL21` gives both `Summable` and a uniform pointwise bound
   `≤ C_pt * a² * exp(-1.955 * π * √(2 * (kappaStar - 0.01)) * a) * M[Φ]` on `narOmega`.
4. Integrating over `narOmega ∩ {x | x.1 + x.2 < T}` against `narainBeff a` gives `IntegrableOn`
   and the sharp `a²` bound (`spinZ_eqL18_strong`), hence the paper's `C5 * a^6 * exp(-0.80 * a) * M[Φ]`
   (`spinZ_eqL18`, and `spinZ_eqL18_h8F` in explicit `h8F` form).
-/

@[expose] public section

open Real Complex Filter Topology Set MeasureTheory
open scoped Real ENNReal

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

open FormalResearch.ModularBootstrap

/-! ### Section 1: Elementary numerical enclosures (`arsinh 1`, `γ`, and the `0.80` margin) -/

/-- `0.88 < Real.arsinh 1`. -/
lemma arsinh_one_gt_088 : (0.88 : ℝ) < Real.arsinh 1 := by
  have hars : Real.arsinh 1 = Real.log (1 + Real.sqrt 2) := by
    unfold Real.arsinh; norm_num
  rw [hars, Real.lt_log_iff_exp_lt (by positivity)]
  have hsq : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hexp : Real.exp 0.88 < 2.414 := by
    have hbd := Real.exp_bound (x := (0.88 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    have hupper := (abs_sub_le_iff.mp hbd).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at hupper
    norm_num at hupper
    linarith
  linarith

/-- `Real.arsinh 1 < 0.89`. -/
lemma arsinh_one_lt_089 : Real.arsinh 1 < (0.89 : ℝ) := by
  have hars : Real.arsinh 1 = Real.log (1 + Real.sqrt 2) := by
    unfold Real.arsinh; norm_num
  rw [hars, Real.log_lt_iff_lt_exp (by positivity)]
  have hsq : Real.sqrt 2 < (1.415 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hexp : (2.415 : ℝ) < Real.exp 0.89 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (0.89 : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at hsum
    norm_num at hsum
    linarith
  linarith

/-- `gammaK = (1 / 8) * log 1728 < 15 / 16`. -/
lemma gammaK_lt_15_div_16 : gammaK < (15 : ℝ) / 16 := by
  unfold gammaK
  have h1 : (1728 : ℝ) ^ 2 < Real.exp 15 := by
    have he : (19 : ℝ) / 7 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : ((19 : ℝ) / 7) ^ 15 < Real.exp 1 ^ 15 := by gcongr
    have hexp15 : Real.exp 1 ^ 15 = Real.exp 15 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hexp15] at hpow
    have hnum : (1728 : ℝ) ^ 2 < ((19 : ℝ) / 7) ^ 15 := by norm_num
    exact hnum.trans hpow
  have hlog : Real.log ((1728 : ℝ) ^ 2) < 15 :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr h1
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- `0 < kappaStar - 0.01`. -/
lemma kappaStar_sub_pos : (0 : ℝ) < kappaStar - 0.01 := by
  unfold kappaStar xiStar
  have h1 : (0.88 : ℝ) < Real.arsinh 1 := arsinh_one_gt_088
  have hpi : π < 3.15 := Real.pi_lt_d2
  have h2 : (0.27 : ℝ) < Real.arsinh 1 / π := by
    rw [lt_div_iff₀ Real.pi_pos]; linarith
  nlinarith

/-- Core `eq:L18` exponent margin:
`1.955 * π * √(2 * (kappaStar - 0.01)) - (2 * π * (kappaStar + 0.01) + 2 * gammaK) > 0.80`. -/
lemma eqL18_margin_gt :
    (0.80 : ℝ) < 1.955 * π * Real.sqrt (2 * (kappaStar - 0.01)) -
      (2 * π * (kappaStar + 0.01) + 2 * gammaK) := by
  have hlo : (0.88 : ℝ) < Real.arsinh 1 := arsinh_one_gt_088
  have hhi : Real.arsinh 1 < (0.89 : ℝ) := arsinh_one_lt_089
  have hpi_lo : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpi_hi : π < (3.15 : ℝ) := Real.pi_lt_d2
  have hg : gammaK < (15 : ℝ) / 16 := gammaK_lt_15_div_16
  have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
  -- Cancel `π` inside `π * √(2 * (kappaStar - 0.01)) = √(8 * (arsinh 1)² - 0.02 * π²)`
  have hleft_eq : π * Real.sqrt (2 * (kappaStar - 0.01)) =
      Real.sqrt (8 * Real.arsinh 1 ^ 2 - 0.02 * π ^ 2) := by
    have hsq : π = Real.sqrt (π ^ 2) := (Real.sqrt_sq Real.pi_pos.le).symm
    conv_lhs => rw [hsq]
    rw [← Real.sqrt_mul (sq_nonneg π)]
    congr 1
    unfold kappaStar xiStar
    field_simp [hpi_ne]
    ring
  have hleft_gt : (2.448 : ℝ) < π * Real.sqrt (2 * (kappaStar - 0.01)) := by
    rw [hleft_eq, Real.lt_sqrt (by norm_num)]
    nlinarith
  have hright_eq : 2 * π * (kappaStar + 0.01) = 8 * Real.arsinh 1 ^ 2 / π + 0.02 * π := by
    unfold kappaStar xiStar
    field_simp [hpi_ne]
    ring
  have hright_lt : 2 * π * (kappaStar + 0.01) < 2.082 := by
    rw [hright_eq]
    have hfrac : 8 * Real.arsinh 1 ^ 2 / π < 2.0185 := by
      rw [div_lt_iff₀ Real.pi_pos]
      nlinarith
    linarith
  nlinarith

/-! ### Section 2: `narainBeff` measure of `{x | x.1 + x.2 < T}` -/

/-- Measure bound on `{x : ℝ × ℝ | x.1 + x.2 < T}` under `narainBeff a` (`spinnotes:L3`(3)):
`narainBeff a {x | x.1 + x.2 < T} ≤ ofReal ((2 * CSing + 2) * exp(2 * π * T + 2 * gammaK * a))`. -/
theorem narainBeff_lt_le {a : ℝ} (ha : 0 < a) (T : ℝ) :
    narainBeff a {x : ℝ × ℝ | x.1 + x.2 < T} ≤
      ENNReal.ofReal ((2 * CSing + 2) * Real.exp (2 * π * T + 2 * gammaK * a)) := by
  have hmeas : MeasurableSet {x : ℝ × ℝ | x.1 + x.2 < T} :=
    measurableSet_lt (measurable_fst.add measurable_snd) measurable_const
  have h1 : narainBeff a {x : ℝ × ℝ | x.1 + x.2 < T} ≤
      ENNReal.ofReal (Real.exp (2 * π * T)) * ∫⁻ p, thermF p ∂(narainBeff a) := by
    rw [← setLIntegral_one, ← lintegral_const_mul _ measurable_thermF]
    calc ∫⁻ p in {x : ℝ × ℝ | x.1 + x.2 < T}, (1 : ENNReal) ∂(narainBeff a)
        ≤ ∫⁻ p in {x : ℝ × ℝ | x.1 + x.2 < T},
            ENNReal.ofReal (Real.exp (2 * π * T)) * thermF p ∂(narainBeff a) := by
          refine setLIntegral_mono' hmeas fun p hp => ?_
          unfold thermF
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
          have hpT : p.1 + p.2 < T := hp
          nlinarith [Real.pi_pos]
      _ ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (2 * π * T)) * thermF p ∂(narainBeff a) :=
          setLIntegral_le_lintegral _ _
  have hth := thermal_le a
  have hC_nn : 0 ≤ CSing := ENNReal.toReal_nonneg
  have hlam_ge1 : (1 : ℝ) ≤ lamA a := by
    unfold lamA; exact Real.one_le_exp (by have := gammaK_pos; positivity)
  have hlin : 2 * CSing * lamA a + 2 ≤ (2 * CSing + 2) * lamA a := by nlinarith
  calc narainBeff a {x : ℝ × ℝ | x.1 + x.2 < T}
      ≤ ENNReal.ofReal (Real.exp (2 * π * T)) *
          ENNReal.ofReal (2 * CSing * lamA a + 2) :=
        h1.trans (mul_le_mul_right hth _)
    _ ≤ ENNReal.ofReal (Real.exp (2 * π * T)) *
          ENNReal.ofReal ((2 * CSing + 2) * lamA a) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hlin) _
    _ = ENNReal.ofReal ((2 * CSing + 2) * Real.exp (2 * π * T + 2 * gammaK * a)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        unfold lamA
        rw [Real.exp_add]
        ring

/-! ### Section 3: Pointwise triple-tail sum bound on `narOmega` -/

/-- Single term of the outward triple-telescoping tail sum at `x = (t_L, t_R)` with index
`n = (p, q, r) : ℕ × ℕ × ℕ` and energy cutoff `Tcut` (`spinnotes:L3`(3), `eq:L18`). -/
noncomputable def partIITailTerm (Φ : ℝ × ℝ → ℝ) (Tcut : ℝ) (x : ℝ × ℝ)
    (n : ℕ × ℕ × ℕ) : ℝ :=
  if Tcut ≤ (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)) then
    |h8ShiftOp 6 1 (spinEvalT Φ) (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))
      (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))|
  else 0

/-- Outward triple-telescoping tail sum at `x = (t_L, t_R)` (`spinnotes:L3`(3), `eq:L18`). -/
noncomputable def partIITailSum (Φ : ℝ × ℝ → ℝ) (Tcut : ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ × ℕ × ℕ, partIITailTerm Φ Tcut x n

/-- Identification of `partIITailTerm` with `‖h8F a Φ 6 1 |j'| (b' : ℂ)‖` on `narOmega`. -/
lemma partIITailTerm_eq_norm_h8F {a : ℝ} (ha : 0 < a) {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ)
    (Tcut : ℝ) {x : ℝ × ℝ} (hx : x ∈ narOmega) (n : ℕ × ℕ × ℕ) :
    let tL' := x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)
    let tR' := x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)
    let j' : ℕ := (Int.floor (tL' - tR')).natAbs
    let b' : ℝ := Real.sqrt (min tL' tR' / (2 * a))
    partIITailTerm Φ Tcut x n =
      if Tcut ≤ tL' + tR' then ‖h8F a Φ 6 1 j' (b' : ℂ)‖ else 0 := by
  intro tL' tR' j' b'
  unfold partIITailTerm
  split_ifs with hT
  · obtain ⟨k0, hk0⟩ := hx.2.2
    have hdiff_int : tL' - tR' = ((k0 + 6 * ((n.1 : ℤ) - (n.2.1 : ℤ)) : ℤ) : ℝ) := by
      dsimp [tL', tR']; push_cast; linarith
    have hfloor : Int.floor (tL' - tR') = k0 + 6 * ((n.1 : ℤ) - (n.2.1 : ℤ)) := by
      rw [hdiff_int, Int.floor_intCast]
    have htL'_nn : 0 ≤ tL' := by dsimp [tL']; linarith [hx.1, Nat.cast_nonneg (α := ℝ) n.1, Nat.cast_nonneg (α := ℝ) n.2.2]
    have htR'_nn : 0 ≤ tR' := by dsimp [tR']; linarith [hx.2.1, Nat.cast_nonneg (α := ℝ) n.2.1, Nat.cast_nonneg (α := ℝ) n.2.2]
    have htMin_nn : 0 ≤ min tL' tR' := le_min htL'_nn htR'_nn
    have hj'_eq : (j' : ℝ) = max tL' tR' - min tL' tR' := by
      dsimp [j']
      rw [hfloor, Nat.cast_natAbs]
      have hcast : |((k0 + 6 * ((n.1 : ℤ) - (n.2.1 : ℤ)) : ℤ) : ℝ)| = |tL' - tR'| := by
        rw [← hdiff_int]
      have hcast' : ((|k0 + 6 * ((n.1 : ℤ) - (n.2.1 : ℤ))| : ℤ) : ℝ) = |tL' - tR'| := by
        rw [Int.cast_abs, hcast]
      rw [hcast']
      rcases le_total tL' tR' with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    have h2ab2 : 2 * a * b' ^ 2 = min tL' tR' := by
      dsimp [b']; rw [Real.sq_sqrt (div_nonneg htMin_nn (by positivity))]; field_simp [ha.ne']
    have h2ab2j : 2 * a * b' ^ 2 + (j' : ℝ) = max tL' tR' := by rw [h2ab2, hj'_eq]; ring
    rw [h8F_eq_shift_real ha hΦ 6 1 j' b', Complex.norm_real, Real.norm_eq_abs]
    unfold h8Shift
    rw [h2ab2j, h2ab2]
    rcases le_total tL' tR' with h | h
    · rw [min_eq_left h, max_eq_right h, h8ShiftOp_swap hΦ 6 1 tL' tR']
    · rw [min_eq_right h, max_eq_left h]
  · rfl

/-- Summability and `tsum` bound for `n ↦ exp(-c * √n)` on `ℕ`. -/
lemma summable_exp_neg_mul_sqrt {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * Real.sqrt (n : ℝ))) ∧
    ∑' n : ℕ, Real.exp (-c * Real.sqrt (n : ℝ)) ≤ 1 + 48 / c ^ 4 := by
  have hsum : Summable (fun n : ℕ => Real.exp (-c * Real.sqrt (n : ℝ))) :=
    summable_of_sum_range_le (fun _ => (Real.exp_pos _).le)
      (fun K => sum_range_exp_neg_mul_sqrt_le hc K)
  refine ⟨hsum, ?_⟩
  exact hsum.tsum_le_of_sum_range_le (fun K => sum_range_exp_neg_mul_sqrt_le hc K)

/-- Triple-product summability and `tsum` bound for `(p, q, r) ↦ exp(-c (√p + √q + √r))`. -/
lemma summable_triple_exp_neg_mul_sqrt {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ × ℕ × ℕ =>
      Real.exp (-c * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ)))) ∧
    ∑' n : ℕ × ℕ × ℕ,
      Real.exp (-c * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ))) ≤
        (1 + 48 / c ^ 4) ^ 3 := by
  obtain ⟨hs1, hb1⟩ := summable_exp_neg_mul_sqrt hc
  have hs2 : Summable (fun p : ℕ × ℕ =>
      Real.exp (-c * Real.sqrt (p.1 : ℝ)) * Real.exp (-c * Real.sqrt (p.2 : ℝ))) :=
    hs1.mul_of_nonneg hs1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hs3 : Summable (fun n : ℕ × ℕ × ℕ =>
      Real.exp (-c * Real.sqrt (n.1 : ℝ)) *
        (Real.exp (-c * Real.sqrt (n.2.1 : ℝ)) * Real.exp (-c * Real.sqrt (n.2.2 : ℝ)))) :=
    hs1.mul_of_nonneg hs2 (fun _ => (Real.exp_pos _).le)
      (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have heq : (fun n : ℕ × ℕ × ℕ =>
      Real.exp (-c * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ)))) =
      fun n : ℕ × ℕ × ℕ =>
        Real.exp (-c * Real.sqrt (n.1 : ℝ)) *
          (Real.exp (-c * Real.sqrt (n.2.1 : ℝ)) * Real.exp (-c * Real.sqrt (n.2.2 : ℝ))) := by
    ext n
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [heq]
  refine ⟨hs3, ?_⟩
  have heval2 : ∑' p : ℕ × ℕ,
      Real.exp (-c * Real.sqrt (p.1 : ℝ)) * Real.exp (-c * Real.sqrt (p.2 : ℝ)) =
      (∑' n : ℕ, Real.exp (-c * Real.sqrt (n : ℝ))) *
        (∑' n : ℕ, Real.exp (-c * Real.sqrt (n : ℝ))) :=
    (tsum_mul_tsum_of_summable_norm hs1.norm hs1.norm).symm
  have heval3 : ∑' n : ℕ × ℕ × ℕ,
      Real.exp (-c * Real.sqrt (n.1 : ℝ)) *
        (Real.exp (-c * Real.sqrt (n.2.1 : ℝ)) * Real.exp (-c * Real.sqrt (n.2.2 : ℝ))) =
      (∑' n : ℕ, Real.exp (-c * Real.sqrt (n : ℝ))) *
        (∑' p : ℕ × ℕ,
          Real.exp (-c * Real.sqrt (p.1 : ℝ)) * Real.exp (-c * Real.sqrt (p.2 : ℝ))) :=
    (tsum_mul_tsum_of_summable_norm hs1.norm hs2.norm).symm
  rw [heval3, heval2]
  have hS_nn : 0 ≤ ∑' n : ℕ, Real.exp (-c * Real.sqrt (n : ℝ)) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  calc (∑' n : ℕ, Real.exp (-c * Real.sqrt (n : ℝ))) *
        ((∑' n : ℕ, Real.exp (-c * Real.sqrt (n : ℝ))) *
          (∑' n : ℕ, Real.exp (-c * Real.sqrt (n : ℝ))))
      = (∑' n : ℕ, Real.exp (-c * Real.sqrt (n : ℝ))) ^ 3 := by ring
    _ ≤ (1 + 48 / c ^ 4) ^ 3 := pow_le_pow_left₀ hS_nn hb1 3

/-- Elementary square-root inequality: `√p + √q + √r ≤ √(tL + 6 p + r) + √(tR + 6 q + r)`
whenever `tL, tR, p, q, r ≥ 0`. -/
lemma sqrt_triple_le_shift {tL tR p q r : ℝ} (htL : 0 ≤ tL) (htR : 0 ≤ tR)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    Real.sqrt p + Real.sqrt q + Real.sqrt r ≤
      Real.sqrt (tL + 6 * p + r) + Real.sqrt (tR + 6 * q + r) := by
  have h1 : Real.sqrt p + Real.sqrt r / 2 ≤ Real.sqrt (tL + 6 * p + r) := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    have hsq : (Real.sqrt p + Real.sqrt r / 2) ^ 2 = p + Real.sqrt p * Real.sqrt r + r / 4 := by
      rw [add_sq, div_pow, Real.sq_sqrt hp, Real.sq_sqrt hr]; ring
    have hcross : Real.sqrt p * Real.sqrt r ≤ (p + r) / 2 := by
      nlinarith [sq_nonneg (Real.sqrt p - Real.sqrt r), Real.sq_sqrt hp, Real.sq_sqrt hr]
    linarith
  have h2 : Real.sqrt q + Real.sqrt r / 2 ≤ Real.sqrt (tR + 6 * q + r) := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    have hsq : (Real.sqrt q + Real.sqrt r / 2) ^ 2 = q + Real.sqrt q * Real.sqrt r + r / 4 := by
      rw [add_sq, div_pow, Real.sq_sqrt hq, Real.sq_sqrt hr]; ring
    have hcross : Real.sqrt q * Real.sqrt r ≤ (q + r) / 2 := by
      nlinarith [sq_nonneg (Real.sqrt q - Real.sqrt r), Real.sq_sqrt hq, Real.sq_sqrt hr]
    linarith
  linarith

/-- Uniform pointwise `tsum` bound on `narOmega` for the Part II tail sum (`spinnotes:L3`(3)). -/
theorem partIITailSum_le_on_narOmega :
    ∃ Cpt : ℝ, 0 < Cpt ∧
      ∀ {a Tcut : ℝ}, 100 ≤ a → (kappaStar - 0.01) * a ≤ Tcut →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∀ {x : ℝ × ℝ}, x ∈ narOmega →
      Summable (partIITailTerm Φ Tcut x) ∧
      partIITailSum Φ Tcut x ≤
        Cpt * a ^ 2 * Real.exp (-1.955 * π * Real.sqrt (2 * (kappaStar - 0.01)) * a) *
          ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C21, hC21_pos, hL21⟩ := spinZ_eqL21
  obtain ⟨hs3, hS3⟩ := summable_triple_exp_neg_mul_sqrt (c := 0.08) (by norm_num)
  set S3 : ℝ := (1 + 48 / (0.08 : ℝ) ^ 4) ^ 3 with hS3_def
  have hS3_pos : 0 < S3 := by dsimp [S3]; positivity
  refine ⟨900 * C21 * S3, by positivity, fun {a Tcut} ha hTcut {Φ} hΦ {x} hx => ?_⟩
  have ha0 : 0 < a := by linarith
  set μM : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hμM_def
  have hμM_nn : 0 ≤ μM := integral_nonneg fun _ => abs_nonneg _
  set Kexp : ℝ := 36 * C21 * 25 * a ^ 2 *
      Real.exp (-1.955 * π * Real.sqrt (2 * (kappaStar - 0.01)) * a) * μM with hKexp_def
  have hKexp_nn : 0 ≤ Kexp := by dsimp [Kexp]; positivity
  -- Pointwise domination of each `(p, q, r)` term
  have hterm_le : ∀ n : ℕ × ℕ × ℕ,
      partIITailTerm Φ Tcut x n ≤
        Kexp * Real.exp (-0.08 * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ))) := by
    intro n
    unfold partIITailTerm
    split_ifs with hT
    · set tL' : ℝ := x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)
      set tR' : ℝ := x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)
      have htL' : 0 ≤ tL' := by
        dsimp [tL']; linarith [hx.1, Nat.cast_nonneg (α := ℝ) n.1, Nat.cast_nonneg (α := ℝ) n.2.2]
      have htR' : 0 ≤ tR' := by
        dsimp [tR']; linarith [hx.2.1, Nat.cast_nonneg (α := ℝ) n.2.1, Nat.cast_nonneg (α := ℝ) n.2.2]
      have hk' : ∃ k : ℤ, tL' - tR' = k := by
        obtain ⟨k0, hk0⟩ := hx.2.2
        refine ⟨k0 + 6 * ((n.1 : ℤ) - (n.2.1 : ℤ)), ?_⟩
        dsimp [tL', tR']; push_cast; linarith
      have h61 := abs_h8ShiftOp_6_1_le ha hC21_pos.le (hL21 ha) hΦ htL' htR' hk'
      -- Exponent decomposition
      set u : ℝ := Real.sqrt tL' + Real.sqrt tR'
      have hu_nn : 0 ≤ u := by dsimp [u]; positivity
      have hY_eq : π * Real.sqrt (2 * a * tL') + π * Real.sqrt (2 * a * tR') =
          π * Real.sqrt (2 * a) * u := by
        dsimp [u]
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a),
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a)]
        ring
      have hu_ge_Tcut : Real.sqrt ((kappaStar - 0.01) * a) ≤ u := by
        have hsum_ge : Real.sqrt (tL' + tR') ≤ u := by
          dsimp [u]
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [add_sq, Real.sq_sqrt htL', Real.sq_sqrt htR']
          nlinarith [Real.sqrt_nonneg tL', Real.sqrt_nonneg tR']
        exact (Real.sqrt_le_sqrt (hTcut.trans hT)).trans hsum_ge
      have hu_ge_n : Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ) ≤ u :=
        sqrt_triple_le_shift hx.1 hx.2.1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hpi2a_ge : (40 : ℝ) ≤ π * Real.sqrt (2 * a) := by
        have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
        have hsq14 : (14 : ℝ) ≤ Real.sqrt (2 * a) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
        nlinarith
      have hm_gt : (1.959 : ℝ) < 2 * slitMass (1 / 100) := two_mul_slitMass_gt
      have h2m_ge : 1.955 * π * Real.sqrt (2 * (kappaStar - 0.01)) * a + 0.08 * u +
          0.08 * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ)) ≤
          2 * slitMass (1 / 100) * (π * Real.sqrt (2 * a * tL') + π * Real.sqrt (2 * a * tR')) := by
        rw [hY_eq]
        have h1 : 1.955 * π * Real.sqrt (2 * (kappaStar - 0.01)) * a ≤
            1.955 * (π * Real.sqrt (2 * a) * u) := by
          have hκ_pos : 0 < kappaStar - 0.01 := kappaStar_sub_pos
          have hprod_eq : Real.sqrt (2 * (kappaStar - 0.01)) * a =
              Real.sqrt (2 * a) * Real.sqrt ((kappaStar - 0.01) * a) := by
            symm
            rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * a),
              show 2 * a * ((kappaStar - 0.01) * a) = (2 * (kappaStar - 0.01)) * a ^ 2 by ring,
              Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (kappaStar - 0.01)), Real.sqrt_sq ha0.le]
          rw [mul_assoc (1.955 * π), hprod_eq]
          have hmul : π * Real.sqrt (2 * a) * Real.sqrt ((kappaStar - 0.01) * a) ≤
              π * Real.sqrt (2 * a) * u :=
            mul_le_mul_of_nonneg_left hu_ge_Tcut (by positivity)
          nlinarith
        have h2 : 0.08 * u ≤ 0.002 * (π * Real.sqrt (2 * a) * u) := by nlinarith
        have h3 : 0.08 * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ)) ≤
            0.002 * (π * Real.sqrt (2 * a) * u) := by
          have h0 : 0.08 * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ)) ≤
              0.08 * u := by linarith
          linarith
        have h4 : (1.955 + 0.002 + 0.002) * (π * Real.sqrt (2 * a) * u) ≤
            2 * slitMass (1 / 100) * (π * Real.sqrt (2 * a) * u) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hpoly_abs : (1 + 2 * u) * Real.exp (-0.08 * u) ≤ 25 := by
        have h1 : 1 + 2 * u ≤ 25 * (1 + 0.08 * u) := by linarith
        have h2 : 1 + 0.08 * u ≤ Real.exp (0.08 * u) := by linarith [Real.add_one_le_exp (0.08 * u)]
        have h3 : (1 + 2 * u) * Real.exp (-0.08 * u) ≤ (25 * Real.exp (0.08 * u)) * Real.exp (-0.08 * u) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        rw [mul_assoc, ← Real.exp_add, show 0.08 * u + -0.08 * u = 0 by ring, Real.exp_zero,
          mul_one] at h3
        exact h3
      have hexp_split :
          Real.exp (-(2 * slitMass (1 / 100) * (π * Real.sqrt (2 * a * tL') + π * Real.sqrt (2 * a * tR')))) ≤
            Real.exp (-1.955 * π * Real.sqrt (2 * (kappaStar - 0.01)) * a) *
              Real.exp (-0.08 * u) *
              Real.exp (-0.08 * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      refine h61.trans ?_
      calc 36 * C21 * a ^ 2 * (1 + 2 * u) *
              Real.exp (-(2 * slitMass (1 / 100) * (π * Real.sqrt (2 * a * tL') + π * Real.sqrt (2 * a * tR')))) * μM
          ≤ 36 * C21 * a ^ 2 * (1 + 2 * u) *
              (Real.exp (-1.955 * π * Real.sqrt (2 * (kappaStar - 0.01)) * a) *
                Real.exp (-0.08 * u) *
                Real.exp (-0.08 * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ)))) * μM := by
            gcongr
        _ = 36 * C21 * a ^ 2 * ((1 + 2 * u) * Real.exp (-0.08 * u)) *
              Real.exp (-1.955 * π * Real.sqrt (2 * (kappaStar - 0.01)) * a) * μM *
              Real.exp (-0.08 * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ))) := by
            ring
        _ ≤ 36 * C21 * a ^ 2 * 25 *
              Real.exp (-1.955 * π * Real.sqrt (2 * (kappaStar - 0.01)) * a) * μM *
              Real.exp (-0.08 * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ))) := by
            gcongr
        _ = Kexp * Real.exp (-0.08 * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ))) := by
            dsimp [Kexp]; ring
    · exact mul_nonneg hKexp_nn (Real.exp_pos _).le
  have hterm_nn : ∀ n : ℕ × ℕ × ℕ, 0 ≤ partIITailTerm Φ Tcut x n := fun n => by
    unfold partIITailTerm; split_ifs <;> positivity
  have hdom_sum : Summable (fun n : ℕ × ℕ × ℕ =>
      Kexp * Real.exp (-0.08 * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ)))) :=
    hs3.mul_left Kexp
  have hSumm : Summable (partIITailTerm Φ Tcut x) :=
    Summable.of_nonneg_of_le hterm_nn hterm_le hdom_sum
  refine ⟨hSumm, ?_⟩
  unfold partIITailSum
  calc ∑' n : ℕ × ℕ × ℕ, partIITailTerm Φ Tcut x n
      ≤ ∑' n : ℕ × ℕ × ℕ,
          Kexp * Real.exp (-0.08 * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ))) :=
        hSumm.tsum_le_tsum hterm_le hdom_sum
    _ = Kexp * ∑' n : ℕ × ℕ × ℕ,
          Real.exp (-0.08 * (Real.sqrt (n.1 : ℝ) + Real.sqrt (n.2.1 : ℝ) + Real.sqrt (n.2.2 : ℝ))) :=
        tsum_mul_left
    _ ≤ Kexp * S3 := mul_le_mul_of_nonneg_left hS3 hKexp_nn
    _ = 900 * C21 * S3 * a ^ 2 *
          Real.exp (-1.955 * π * Real.sqrt (2 * (kappaStar - 0.01)) * a) * μM := by
        dsimp [Kexp]; ring

/-! ### Section 4: Integration against `narainBeff a` (`eq:L18`, `spinnotes:L3`(3)) -/

/-- Measurability of `partIITailSum Φ Tcut` for `Φ ∈ SpinTestClass a`. -/
lemma measurable_partIITailSum {a : ℝ} {Φ : ℝ × ℝ → ℝ} (hΦ : SpinTestClass a Φ) (Tcut : ℝ) :
    Measurable (partIITailSum Φ Tcut) := by
  have hcont_eval : Continuous (spinEvalT Φ) := continuous_spinEvalT hΦ
  have hterm_meas : ∀ n : ℕ × ℕ × ℕ, Measurable (fun x : ℝ × ℝ => partIITailTerm Φ Tcut x n) := by
    intro n
    unfold partIITailTerm
    have hset : MeasurableSet {x : ℝ × ℝ |
        Tcut ≤ (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)) + (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))} :=
      measurableSet_le measurable_const (by fun_prop)
    have hcont_op : Continuous (fun x : ℝ × ℝ =>
        |h8ShiftOp 6 1 (spinEvalT Φ) (x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ))
          (x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))|) := by
      unfold h8ShiftOp
      have hsub : ∀ cL cR : ℝ, Continuous (fun x : ℝ × ℝ => spinEvalT Φ (x.1 + cL, x.2 + cR)) :=
        fun cL cR => hcont_eval.comp ((continuous_fst.add continuous_const).prodMk
          (continuous_snd.add continuous_const))
      have h1 := hsub (6 * (n.1 : ℝ) + (n.2.2 : ℝ)) (6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))
      have h2 := hsub (6 * (n.1 : ℝ) + (n.2.2 : ℝ) + 6) (6 * (n.2.1 : ℝ) + (n.2.2 : ℝ))
      have h3 := hsub (6 * (n.1 : ℝ) + (n.2.2 : ℝ)) (6 * (n.2.1 : ℝ) + (n.2.2 : ℝ) + 6)
      have h4 := hsub (6 * (n.1 : ℝ) + (n.2.2 : ℝ) + 6) (6 * (n.2.1 : ℝ) + (n.2.2 : ℝ) + 6)
      have h5 := hsub (6 * (n.1 : ℝ) + (n.2.2 : ℝ) + 1) (6 * (n.2.1 : ℝ) + (n.2.2 : ℝ) + 1)
      have h6 := hsub (6 * (n.1 : ℝ) + (n.2.2 : ℝ) + 1 + 6) (6 * (n.2.1 : ℝ) + (n.2.2 : ℝ) + 1)
      have h7 := hsub (6 * (n.1 : ℝ) + (n.2.2 : ℝ) + 1) (6 * (n.2.1 : ℝ) + (n.2.2 : ℝ) + 1 + 6)
      have h8 := hsub (6 * (n.1 : ℝ) + (n.2.2 : ℝ) + 1 + 6) (6 * (n.2.1 : ℝ) + (n.2.2 : ℝ) + 1 + 6)
      simpa only [Pi.sub_apply, Pi.add_apply, add_assoc, Nat.cast_ofNat, Nat.cast_one] using
        ((((h1.sub h2).sub h3).add h4).sub (((h5.sub h6).sub h7).add h8)).abs
    exact Measurable.ite hset hcont_op.measurable measurable_const
  exact Measurable.tsum hterm_meas

/-- Sharp `a²` version of **`eq:L18`** (`spinnotes:L3`(3)):
for all `a ≥ 100`, `Tcut ≥ (kappaStar - 0.01) * a`, `T ≤ (kappaStar + 0.01) * a`, and
`Φ ∈ SpinTestClass a`:
1. `partIITailTerm Φ Tcut x` is summable for every `x ∈ narOmega`;
2. `partIITailSum Φ Tcut` is `narainBeff a`-integrable on `narOmega ∩ {x | x.1 + x.2 < T}`;
3. `∫ x in narOmega ∩ {x | x.1 + x.2 < T}, partIITailSum Φ Tcut x ∂(narainBeff a) ≤ C5 * a² * exp(-0.80 * a) * M[Φ]`. -/
theorem spinZ_eqL18_strong :
    ∃ C5 : ℝ, 0 < C5 ∧
      ∀ {a Tcut T : ℝ}, 100 ≤ a →
      (kappaStar - 0.01) * a ≤ Tcut → T ≤ (kappaStar + 0.01) * a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      (∀ x ∈ narOmega, Summable (partIITailTerm Φ Tcut x)) ∧
      IntegrableOn (partIITailSum Φ Tcut) (narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}) (narainBeff a) ∧
      ∫ x in narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}, partIITailSum Φ Tcut x ∂(narainBeff a) ≤
        C5 * a ^ 2 * Real.exp (-0.80 * a) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨Cpt, hCpt_pos, hpt⟩ := partIITailSum_le_on_narOmega
  have hC_nn : 0 ≤ CSing := ENNReal.toReal_nonneg
  refine ⟨Cpt * (2 * CSing + 2), by positivity, fun {a Tcut T} ha hTcut hT {Φ} hΦ => ?_⟩
  have ha0 : 0 < a := by linarith
  set μM : ℝ := ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) with hμM_def
  have hμM_nn : 0 ≤ μM := integral_nonneg fun _ => abs_nonneg _
  set S : Set (ℝ × ℝ) := narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T} with hS_def
  have hS_meas : MeasurableSet S :=
    measurableSet_narOmega.inter (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
  set M_pt : ℝ := Cpt * a ^ 2 * Real.exp (-1.955 * π * Real.sqrt (2 * (kappaStar - 0.01)) * a) * μM
  have hMpt_nn : 0 ≤ M_pt := by dsimp [M_pt]; positivity
  have hSumm_all : ∀ x ∈ narOmega, Summable (partIITailTerm Φ Tcut x) :=
    fun x hx => (hpt ha hTcut hΦ hx).1
  have hval_nn : ∀ x : ℝ × ℝ, 0 ≤ partIITailSum Φ Tcut x := fun x =>
    tsum_nonneg fun n => by unfold partIITailTerm; split_ifs <;> positivity
  have hval_le : ∀ x ∈ S, partIITailSum Φ Tcut x ≤ M_pt :=
    fun x hx => (hpt ha hTcut hΦ hx.1).2
  -- Measure of `S` under `narainBeff a`
  have hBeff_S : narainBeff a S ≤
      ENNReal.ofReal ((2 * CSing + 2) * Real.exp ((2 * π * (kappaStar + 0.01) + 2 * gammaK) * a)) := by
    have h1 : narainBeff a S ≤ narainBeff a {x : ℝ × ℝ | x.1 + x.2 < T} :=
      measure_mono Set.inter_subset_right
    have h2 := narainBeff_lt_le ha0 T
    have h3 : (2 * CSing + 2) * Real.exp (2 * π * T + 2 * gammaK * a) ≤
        (2 * CSing + 2) * Real.exp ((2 * π * (kappaStar + 0.01) + 2 * gammaK) * a) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [Real.pi_pos]
    exact (h1.trans h2).trans (ENNReal.ofReal_le_ofReal h3)
  have hS_fin : narainBeff a S < ⊤ := hBeff_S.trans_lt ENNReal.ofReal_lt_top
  -- Integrability on `S`
  have hInt : IntegrableOn (partIITailSum Φ Tcut) S (narainBeff a) := by
    refine (integrableOn_const (hs := hS_fin.ne) (C := M_pt)).mono'
      (measurable_partIITailSum hΦ Tcut).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    rw [Real.norm_of_nonneg (hval_nn x)]
    exact hval_le x hx
  refine ⟨hSumm_all, hInt, ?_⟩
  -- Integral bound
  have hle_const : ∫ x in S, partIITailSum Φ Tcut x ∂(narainBeff a) ≤
      M_pt * (narainBeff a S).toReal := by
    have hmono := setIntegral_mono_on hInt (integrableOn_const (hs := hS_fin.ne) (C := M_pt))
      hS_meas hval_le
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have htoReal : (narainBeff a S).toReal ≤
      (2 * CSing + 2) * Real.exp ((2 * π * (kappaStar + 0.01) + 2 * gammaK) * a) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBeff_S
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hmargin := eqL18_margin_gt
  have hexp_comb :
      Real.exp (-1.955 * π * Real.sqrt (2 * (kappaStar - 0.01)) * a) *
        Real.exp ((2 * π * (kappaStar + 0.01) + 2 * gammaK) * a) ≤
      Real.exp (-0.80 * a) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc ∫ x in S, partIITailSum Φ Tcut x ∂(narainBeff a)
      ≤ M_pt * (narainBeff a S).toReal := hle_const
    _ ≤ M_pt * ((2 * CSing + 2) * Real.exp ((2 * π * (kappaStar + 0.01) + 2 * gammaK) * a)) :=
        mul_le_mul_of_nonneg_left htoReal hMpt_nn
    _ = Cpt * (2 * CSing + 2) * a ^ 2 *
          (Real.exp (-1.955 * π * Real.sqrt (2 * (kappaStar - 0.01)) * a) *
            Real.exp ((2 * π * (kappaStar + 0.01) + 2 * gammaK) * a)) * μM := by
        dsimp [M_pt]; ring
    _ ≤ Cpt * (2 * CSing + 2) * a ^ 2 * Real.exp (-0.80 * a) * μM := by gcongr

/-- **`eq:L18` (`spinnotes:L3`(3), Part II elimination against `dB_eff`)**:
there exists an absolute constant `C5 > 0` such that for all `a ≥ 100`, all
`Tcut ≥ (kappaStar - 0.01) * a`, `T ≤ (kappaStar + 0.01) * a`, and every `Φ ∈ SpinTestClass a`:
1. the outward triple-telescoping tail sum `partIITailTerm Φ Tcut x` is summable for all `x ∈ narOmega`;
2. `partIITailSum Φ Tcut` is `narainBeff a`-integrable on `narOmega ∩ {x | x.1 + x.2 < T}`;
3. `∫ x in narOmega ∩ {x | x.1 + x.2 < T}, partIITailSum Φ Tcut x ∂(narainBeff a) ≤ C5 * a^6 * exp(-0.80 * a) * M[Φ]`. -/
theorem spinZ_eqL18 :
    ∃ C5 : ℝ, 0 < C5 ∧
      ∀ {a Tcut T : ℝ}, 100 ≤ a →
      (kappaStar - 0.01) * a ≤ Tcut → T ≤ (kappaStar + 0.01) * a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      (∀ x ∈ narOmega, Summable (partIITailTerm Φ Tcut x)) ∧
      IntegrableOn (partIITailSum Φ Tcut) (narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}) (narainBeff a) ∧
      ∫ x in narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}, partIITailSum Φ Tcut x ∂(narainBeff a) ≤
        C5 * a ^ 6 * Real.exp (-0.80 * a) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C5, hC5_pos, hstrong⟩ := spinZ_eqL18_strong
  refine ⟨C5, hC5_pos, fun {a Tcut T} ha hTcut hT {Φ} hΦ => ?_⟩
  obtain ⟨hSumm, hInt, hBnd⟩ := hstrong ha hTcut hT hΦ
  refine ⟨hSumm, hInt, hBnd.trans ?_⟩
  have ha26 : a ^ 2 ≤ a ^ 6 := by
    have ha1 : (1 : ℝ) ≤ a := by linarith
    have : a ^ 2 ≤ a ^ 2 * a ^ 4 := le_mul_of_one_le_right (sq_nonneg a) (one_le_pow₀ ha1)
    linarith [show a ^ 2 * a ^ 4 = a ^ 6 by ring]
  have hμ_nn : 0 ≤ ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) :=
    integral_nonneg fun _ => abs_nonneg _
  gcongr

/-- **`eq:L18` (`spinnotes:L3`(3)) in explicit `h8F` form**:
identifies the integrand on `narOmega` with
`∑' (p, q, r), if Tcut ≤ t' then ‖h8F a Φ 6 1 |j'| (b' : ℂ)‖ else 0`
where `t_L' = t_L + 6 p + r`, `t_R' = t_R + 6 q + r`, `t' = t_L' + t_R'`, `|j'| = |⌊t_L' - t_R'⌋|`,
and `b' = √(min(t_L', t_R') / (2 a))`. -/
theorem spinZ_eqL18_h8F :
    ∃ C5 : ℝ, 0 < C5 ∧
      ∀ {a Tcut T : ℝ}, 100 ≤ a →
      (kappaStar - 0.01) * a ≤ Tcut → T ≤ (kappaStar + 0.01) * a →
      ∀ {Φ : ℝ × ℝ → ℝ}, SpinTestClass a Φ →
      ∫ x in narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T},
        (∑' n : ℕ × ℕ × ℕ,
          let tL' := x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)
          let tR' := x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)
          if Tcut ≤ tL' + tR' then
            ‖h8F a Φ 6 1 (Int.floor (tL' - tR')).natAbs (Real.sqrt (min tL' tR' / (2 * a)) : ℂ)‖
          else 0) ∂(narainBeff a) ≤
        C5 * a ^ 6 * Real.exp (-0.80 * a) * ∫ p : ℝ × ℝ, |spinEvalT Φ p| ∂(muPlus a) := by
  obtain ⟨C5, hC5_pos, h18⟩ := spinZ_eqL18
  refine ⟨C5, hC5_pos, fun {a Tcut T} ha hTcut hT {Φ} hΦ => ?_⟩
  obtain ⟨_, _, hBnd⟩ := h18 ha hTcut hT hΦ
  have ha0 : 0 < a := by linarith
  have hS_meas : MeasurableSet (narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}) :=
    measurableSet_narOmega.inter (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
  have hcongr :
      ∫ x in narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T},
        (∑' n : ℕ × ℕ × ℕ,
          let tL' := x.1 + 6 * (n.1 : ℝ) + (n.2.2 : ℝ)
          let tR' := x.2 + 6 * (n.2.1 : ℝ) + (n.2.2 : ℝ)
          if Tcut ≤ tL' + tR' then
            ‖h8F a Φ 6 1 (Int.floor (tL' - tR')).natAbs (Real.sqrt (min tL' tR' / (2 * a)) : ℂ)‖
          else 0) ∂(narainBeff a) =
      ∫ x in narOmega ∩ {x : ℝ × ℝ | x.1 + x.2 < T}, partIITailSum Φ Tcut x ∂(narainBeff a) := by
    refine setIntegral_congr_fun hS_meas fun x hx => ?_
    unfold partIITailSum
    refine tsum_congr fun n => ?_
    exact (partIITailTerm_eq_norm_h8F ha0 hΦ Tcut hx.1 n).symm
  rw [hcongr]
  exact hBnd

/-! ### Verification checks -/

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.narainBeff_lt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.narainBeff_lt_le

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL18_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL18_strong

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL18

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL18_h8F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.spinZ_eqL18_h8F

end FormalResearch.ModularBootstrap.Spin.SpinZ
