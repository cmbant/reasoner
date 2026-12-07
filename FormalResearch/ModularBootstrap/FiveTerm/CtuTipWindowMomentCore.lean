module

public import FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowFrozen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# `ctu:tip-window` (4): the first moment against `dM`, abstract core

Let `M` be continuous on `[ξ, ξ + R]` with `M(ξ) = 0`, `M(ξ + R) = 3/4`, differentiable on `(ξ, ξ + R)` with integrable derivative `M'`, and
`|M(ξ + r) - (c k r^{3/2} + (3/2) k Ψ₀ r^{1/2})| ≤ A c r^{5/2} + B r^{3/2}` on `(0, R]`, where `c k L³ = 1` and `L²/4 ≤ R ≤ 4 L²`
(`L² = λ`).  Then, with `h = Ψ₀ k L`, `|∫_{(ξ, ξ+R]} (y - ξ) M'(y) dy - L² m(h)| ≤ (2500/k) (A L⁴ + B L²/c)` when `|h| ≤ 1/6`:
integration by parts reduces the moment to `(3/4) R - ∫_0^R M`, the integral of the comparison profile is explicit, and the cut
`R/L²` is a perturbation (`|t - s| ≤ 2 ε`) of the frozen root.  Class: proved.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Real
open FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowFrozen

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowMomentCore

/-- Integration by parts `∫_{(ξ,ξ+R]} (y - ξ) M' = (3/4) R - ∫_0^R M(ξ + r) dr`. -/
lemma moment_ibp {ξ R : ℝ} {M M' : ℝ → ℝ} (hR : 0 < R)
    (hcont : ContinuousOn M (Icc ξ (ξ + R)))
    (hder : ∀ y ∈ Ioo ξ (ξ + R), HasDerivAt M (M' y) y)
    (hint : IntegrableOn M' (Ioc ξ (ξ + R))) (h1 : M (ξ + R) = 3 / 4) :
    (∫ y in Ioc ξ (ξ + R), (y - ξ) * M' y) = 3 / 4 * R - ∫ r in (0 : ℝ)..R, M (ξ + r) := by
  have hle : ξ ≤ ξ + R := by linarith
  have hintIcc : IntegrableOn M' (Icc ξ (ξ + R)) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (ha := eNorm_ne_top)).mpr hint
  have hc2 : ContinuousOn (fun y => y - ξ) (Icc ξ (ξ + R)) := by fun_prop
  have hI1 : IntegrableOn (fun y => (y - ξ) * M' y) (Icc ξ (ξ + R)) :=
    hintIcc.continuousOn_mul hc2 isCompact_Icc |>.congr_fun (fun y _ => by ring) measurableSet_Icc
  have hI2 : IntegrableOn M (Icc ξ (ξ + R)) := hcont.integrableOn_Icc
  have hi1 : IntervalIntegrable (fun y => (y - ξ) * M' y) volume ξ (ξ + R) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hI1
  have hi2 : IntervalIntegrable M volume ξ (ξ + R) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hI2
  have hftc := integral_eq_sub_of_hasDeriv_right_of_le (f := fun y => (y - ξ) * M y)
    (f' := fun y => M y + (y - ξ) * M' y) hle ((continuousOn_id.sub continuousOn_const).mul hcont)
    (fun y hy => by
      have hd : HasDerivAt (fun y => (y - ξ) * M y) (M y + (y - ξ) * M' y) y := by
        have := ((hasDerivAt_id y).sub_const ξ).mul (hder y hy)
        exact this.congr_deriv (by simp)
      exact hd.hasDerivWithinAt) (hi2.add hi1)
  have hsh : ∫ r in (0 : ℝ)..R, M (ξ + r) = ∫ y in ξ..(ξ + R), M y := by
    have := integral_comp_add_left (a := 0) (b := R) M ξ
    simpa only [add_zero] using this
  rw [integral_add hi2 hi1, ← hsh, intervalIntegral.integral_of_le hle] at hftc
  have e1 : (ξ + R - ξ) * M (ξ + R) - (ξ - ξ) * M ξ = 3 / 4 * R := by
    rw [h1]; ring
  show _ = _
  rw [e1] at hftc
  linarith

/-- `cubic_mono` at `h = 0`. -/
lemma cubic_mono' {s s' : ℝ} (h0 : |(0 : ℝ)| ≤ 1 / 6) (hs : 1 / 2 ≤ s) (hss : s ≤ s') :
    (s' - s) / 2 ≤ s' ^ 3 - s ^ 3 := by
  have := cubic_mono h0 hs hss
  simpa using this

lemma bracket_bound {h t s : ℝ} (hh : |h| ≤ 1 / 6) (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 2) (hs1 : 1 / 2 ≤ s)
    (hs2 : s ≤ 2) :
    |(3 / 4 * t ^ 2 - 2 / 5 * t ^ 5 - h * t ^ 3) - (3 / 4 * s ^ 2 - 2 / 5 * s ^ 5 - h * s ^ 3)| ≤ 37 * |t - s| := by
  have hh' := abs_le.mp hh
  have e : (3 / 4 * t ^ 2 - 2 / 5 * t ^ 5 - h * t ^ 3) - (3 / 4 * s ^ 2 - 2 / 5 * s ^ 5 - h * s ^ 3) =
      (t - s) * (3 / 4 * (t + s) - 2 / 5 * (t ^ 4 + t ^ 3 * s + t ^ 2 * s ^ 2 + t * s ^ 3 + s ^ 4) -
        h * (t ^ 2 + t * s + s ^ 2)) := by ring
  rw [e, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have t0 : 0 ≤ t := by linarith
  have s0 : 0 ≤ s := by linarith
  have a2 : t ^ 2 ≤ 4 := by nlinarith
  have a3 : t ^ 3 ≤ 8 := by nlinarith
  have a4 : t ^ 4 ≤ 16 := by nlinarith
  have b2 : s ^ 2 ≤ 4 := by nlinarith
  have b3 : s ^ 3 ≤ 8 := by nlinarith
  have b4 : s ^ 4 ≤ 16 := by nlinarith
  have c1 : t ^ 3 * s ≤ 16 := by nlinarith
  have c2 : t ^ 2 * s ^ 2 ≤ 16 := by nlinarith
  have c3 : t * s ^ 3 ≤ 16 := by nlinarith
  have d1 : t * s ≤ 4 := by nlinarith
  have hP4 : t ^ 4 + t ^ 3 * s + t ^ 2 * s ^ 2 + t * s ^ 3 + s ^ 4 ≤ 80 := by linarith
  have hP4' : 0 ≤ t ^ 4 + t ^ 3 * s + t ^ 2 * s ^ 2 + t * s ^ 3 + s ^ 4 := by positivity
  have hP2 : t ^ 2 + t * s + s ^ 2 ≤ 12 := by linarith
  have hP2' : 0 ≤ t ^ 2 + t * s + s ^ 2 := by positivity
  have hhP : |h * (t ^ 2 + t * s + s ^ 2)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hP2']
    nlinarith [abs_nonneg h]
  have hlast := abs_le.mp hhP
  rw [abs_le]
  constructor <;> nlinarith [hlast.1, hlast.2]

/-- The comparison profile integrates explicitly. -/
lemma profile_integral (c k Ψ0 R : ℝ) :
    ∫ r in (0 : ℝ)..R, (c * k * r ^ (3 / 2 : ℝ) + 3 / 2 * k * Ψ0 * r ^ (1 / 2 : ℝ)) =
      2 / 5 * c * k * R ^ (5 / 2 : ℝ) + k * Ψ0 * R ^ (3 / 2 : ℝ) := by
  have i1 : IntervalIntegrable (fun r : ℝ => r ^ (3 / 2 : ℝ)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have i2 : IntervalIntegrable (fun r : ℝ => r ^ (1 / 2 : ℝ)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  rw [integral_add (i1.const_mul _) (i2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
  have e1 : (3 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
  have e2 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [e1, e2]
  ring

set_option maxHeartbeats 1000000 in
/-- **The first moment against `dM`, abstract core** (see the module docstring). -/
theorem moment_core {k c L R Ψ0 A B ξ : ℝ} {M M' : ℝ → ℝ}
    (hk : 0 < k) (hc : 0 < c) (hL : 0 < L) (hcl : c * k * L ^ 3 = 1)
    (hh : |Ψ0 * k * L| ≤ 1 / 6) (hR1 : L ^ 2 / 4 ≤ R) (hR2 : R ≤ 4 * L ^ 2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcont : ContinuousOn M (Icc ξ (ξ + R)))
    (hder : ∀ y ∈ Ioo ξ (ξ + R), HasDerivAt M (M' y) y)
    (hint : IntegrableOn M' (Ioc ξ (ξ + R))) (h1 : M (ξ + R) = 3 / 4)
    (hE : ∀ r ∈ Ioc 0 R, |M (ξ + r) - (c * k * r ^ (3 / 2 : ℝ) + 3 / 2 * k * Ψ0 * r ^ (1 / 2 : ℝ))| ≤
      A * c * r ^ (5 / 2 : ℝ) + B * r ^ (3 / 2 : ℝ)) :
    |(∫ y in Ioc ξ (ξ + R), (y - ξ) * M' y) - L ^ 2 * frozenMoment (Ψ0 * k * L)| ≤
      2500 / k * (A * L ^ 4 + B * L ^ 2 / c) := by
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = Ψ0 * k * L := ⟨_, rfl⟩
  rw [← hhdef] at hh ⊢
  have hR0 : 0 < R := by have := sq_pos_of_pos hL; linarith
  obtain ⟨v, hv0, hvR⟩ : ∃ v : ℝ, 0 < v ∧ R = v ^ 2 :=
    ⟨√R, Real.sqrt_pos.mpr hR0, (Real.sq_sqrt hR0.le).symm⟩
  obtain ⟨t, hvt⟩ : ∃ t : ℝ, v = L * t := ⟨v / L, by field_simp⟩
  have ht1 : 1 / 2 ≤ t := by
    have h1 : L / 2 ≤ v := by
      nlinarith [sq_nonneg (v - L / 2), sq_nonneg (v + L / 2)]
    nlinarith
  have ht2 : t ≤ 2 := by
    have h1 : v ≤ 2 * L := by
      nlinarith [sq_nonneg (v - 2 * L), sq_nonneg (v + 2 * L)]
    nlinarith
  have ht0 : 0 ≤ t := by linarith
  -- rpow evaluations at `R = v²`
  have r32 : R ^ (3 / 2 : ℝ) = v ^ 3 := by rw [hvR]; exact sq_rpow_three_half hv0.le
  have r12 : R ^ (1 / 2 : ℝ) = v := by rw [hvR]; exact sq_rpow_half hv0.le
  have r52 : R ^ (5 / 2 : ℝ) = v ^ 5 := by rw [hvR]; exact sq_rpow_five_half hv0.le
  -- scaling identities
  have hcv3 : c * k * v ^ 3 = t ^ 3 := by rw [hvt]; linear_combination t ^ 3 * hcl
  have hcv5 : c * v ^ 5 = L ^ 2 * t ^ 5 / k := by
    rw [eq_div_iff hk.ne', hvt]; linear_combination L ^ 2 * t ^ 5 * hcl
  have hv3 : v ^ 3 = t ^ 3 / (c * k) := by
    rw [eq_div_iff (by positivity), hvt]; linear_combination t ^ 3 * hcl
  -- the error level `ε`
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = A * c * v ^ 5 + B * v ^ 3 := ⟨_, rfl⟩
  have hε' : ε = A * (L ^ 2 * t ^ 5 / k) + B * (t ^ 3 / (c * k)) := by
    rw [hε, ← hcv5, ← hv3]; ring
  have hε0 : 0 ≤ ε := by rw [hε']; positivity
  have hεb : ε ≤ (32 * A * L ^ 2 + 8 * B / c) / k := by
    rw [hε']
    have t5 : t ^ 5 ≤ 32 := by nlinarith [pow_le_pow_left₀ ht0 ht2 5]
    have t3 : t ^ 3 ≤ 8 := by nlinarith [pow_le_pow_left₀ ht0 ht2 3]
    have e1 : A * (L ^ 2 * t ^ 5 / k) ≤ A * (L ^ 2 * 32 / k) := by
      gcongr
    have e2 : B * (t ^ 3 / (c * k)) ≤ B * (8 / (c * k)) := by gcongr
    calc _ ≤ A * (L ^ 2 * 32 / k) + B * (8 / (c * k)) := add_le_add e1 e2
      _ = (32 * A * L ^ 2 + 8 * B / c) / k := by field_simp
  -- integration by parts
  have hibp := moment_ibp hR0 hcont hder hint h1
  -- the profile
  have hprof := profile_integral c k Ψ0 R
  rw [r52, r32] at hprof
  have hMint : IntervalIntegrable (fun r => M (ξ + r)) volume 0 R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR0.le]
    refine hcont.comp (by fun_prop) (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hM0int : IntervalIntegrable (fun r : ℝ => c * k * r ^ (3 / 2 : ℝ) + 3 / 2 * k * Ψ0 * r ^ (1 / 2 : ℝ))
      volume 0 R := by
    have i1 : IntervalIntegrable (fun r : ℝ => r ^ (3 / 2 : ℝ)) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have i2 : IntervalIntegrable (fun r : ℝ => r ^ (1 / 2 : ℝ)) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact (i1.const_mul _).add (i2.const_mul _)
  have hcmp : |(∫ r in (0 : ℝ)..R, M (ξ + r)) -
      (2 / 5 * c * k * v ^ 5 + k * Ψ0 * v ^ 3)| ≤ ε * R := by
    rw [← hprof, ← integral_sub hMint hM0int]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R)
      (f := fun r => M (ξ + r) - (c * k * r ^ (3 / 2 : ℝ) + 3 / 2 * k * Ψ0 * r ^ (1 / 2 : ℝ))) (C := ε)
      (fun r hr => by
        rw [uIoc_of_le hR0.le] at hr
        have hr0 : 0 < r := hr.1
        have hrR : r ≤ R := hr.2
        rw [Real.norm_eq_abs]
        refine (hE r hr).trans ?_
        rw [hε, ← r32, ← r52]
        have a1 : r ^ (5 / 2 : ℝ) ≤ R ^ (5 / 2 : ℝ) := Real.rpow_le_rpow hr0.le hrR (by norm_num)
        have a2 : r ^ (3 / 2 : ℝ) ≤ R ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hr0.le hrR (by norm_num)
        have := mul_le_mul_of_nonneg_left a1 (mul_nonneg hA hc.le)
        have := mul_le_mul_of_nonneg_left a2 hB
        nlinarith [mul_le_mul_of_nonneg_left a1 (mul_nonneg hA hc.le), mul_le_mul_of_nonneg_left a2 hB])
    rwa [Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < R - 0), sub_zero] at this
  -- the main term
  have hmain : 3 / 4 * R - (2 / 5 * c * k * v ^ 5 + k * Ψ0 * v ^ 3) =
      L ^ 2 * frozenMom h (t ^ 2) := by
    rw [frozenMom_sq h ht0, hvR, hvt]
    have h5 : c * k * (L * t) ^ 5 = L ^ 2 * t ^ 5 := by linear_combination L ^ 2 * t ^ 5 * hcl
    have h3 : k * Ψ0 * (L * t) ^ 3 = L ^ 2 * h * t ^ 3 := by rw [hhdef]; ring
    have : 2 / 5 * c * k * (L * t) ^ 5 = 2 / 5 * (c * k * (L * t) ^ 5) := by ring
    rw [this, h5, h3]
    ring
  -- the root
  have hroot : |3 / 4 - (t ^ 3 + 3 / 2 * h * t)| ≤ ε := by
    have := hE R ⟨hR0, le_rfl⟩
    rw [h1, r32, r12, r52] at this
    have e1 : c * k * v ^ 3 + 3 / 2 * k * Ψ0 * v = t ^ 3 + 3 / 2 * h * t := by
      rw [hcv3, hhdef, hvt]; ring
    rw [e1, ← hε] at this
    exact this
  obtain ⟨s, hs1, hs2, hse, hcut⟩ := frozenCut_spec hh
  have hts : |t - s| ≤ 2 * ε := by
    have hr := abs_le.mp hroot
    rw [abs_le]
    constructor
    · by_contra hcon
      push Not at hcon
      have := cubic_mono hh ht1 (by linarith : t ≤ s)
      linarith
    · by_contra hcon
      push Not at hcon
      have := cubic_mono hh hs1 (by linarith : s ≤ t)
      linarith
  have hF := bracket_bound hh ht1 ht2 hs1 hs2
  have hm : frozenMoment h = 3 / 4 * s ^ 2 - 2 / 5 * s ^ 5 - h * s ^ 3 := by
    unfold frozenMoment; rw [hcut, frozenMom_sq h (by linarith)]
  have hFt : frozenMom h (t ^ 2) = 3 / 4 * t ^ 2 - 2 / 5 * t ^ 5 - h * t ^ 3 := frozenMom_sq h ht0
  rw [hibp, hm]
  have step1 : |(3 / 4 * R - ∫ r in (0 : ℝ)..R, M (ξ + r)) - L ^ 2 * (3 / 4 * t ^ 2 - 2 / 5 * t ^ 5 - h * t ^ 3)|
      ≤ ε * R := by
    have e : (3 / 4 * R - ∫ r in (0 : ℝ)..R, M (ξ + r)) - L ^ 2 * (3 / 4 * t ^ 2 - 2 / 5 * t ^ 5 - h * t ^ 3) =
        (2 / 5 * c * k * v ^ 5 + k * Ψ0 * v ^ 3) - ∫ r in (0 : ℝ)..R, M (ξ + r) := by
      rw [← hFt, ← hmain]; ring
    rw [e, abs_sub_comm]; exact hcmp
  have step2 : |L ^ 2 * (3 / 4 * t ^ 2 - 2 / 5 * t ^ 5 - h * t ^ 3) -
      L ^ 2 * (3 / 4 * s ^ 2 - 2 / 5 * s ^ 5 - h * s ^ 3)| ≤ 74 * ε * L ^ 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg L)]
    have : |(3 / 4 * t ^ 2 - 2 / 5 * t ^ 5 - h * t ^ 3) - (3 / 4 * s ^ 2 - 2 / 5 * s ^ 5 - h * s ^ 3)| ≤ 74 * ε := by
      linarith
    have hm := mul_le_mul_of_nonneg_right this (sq_nonneg L)
    linarith [mul_comm (L ^ 2) |(3 / 4 * t ^ 2 - 2 / 5 * t ^ 5 - h * t ^ 3) - (3 / 4 * s ^ 2 - 2 / 5 * s ^ 5 - h * s ^ 3)|]
  have step3 : ε * R ≤ ε * (4 * L ^ 2) := mul_le_mul_of_nonneg_left hR2 hε0
  have htri := abs_add_le ((3 / 4 * R - ∫ r in (0 : ℝ)..R, M (ξ + r)) - L ^ 2 * (3 / 4 * t ^ 2 - 2 / 5 * t ^ 5 - h * t ^ 3))
    (L ^ 2 * (3 / 4 * t ^ 2 - 2 / 5 * t ^ 5 - h * t ^ 3) - L ^ 2 * (3 / 4 * s ^ 2 - 2 / 5 * s ^ 5 - h * s ^ 3))
  have hsplit : (3 / 4 * R - ∫ r in (0 : ℝ)..R, M (ξ + r)) - L ^ 2 * (3 / 4 * s ^ 2 - 2 / 5 * s ^ 5 - h * s ^ 3) =
      ((3 / 4 * R - ∫ r in (0 : ℝ)..R, M (ξ + r)) - L ^ 2 * (3 / 4 * t ^ 2 - 2 / 5 * t ^ 5 - h * t ^ 3)) +
      (L ^ 2 * (3 / 4 * t ^ 2 - 2 / 5 * t ^ 5 - h * t ^ 3) -
        L ^ 2 * (3 / 4 * s ^ 2 - 2 / 5 * s ^ 5 - h * s ^ 3)) := by ring
  rw [hsplit]
  have hεL : 78 * ε * L ^ 2 ≤ 2500 / k * (A * L ^ 4 + B * L ^ 2 / c) := by
    have h1 := mul_le_mul_of_nonneg_left hεb (by positivity : (0 : ℝ) ≤ 78 * L ^ 2)
    have e : 78 * L ^ 2 * ((32 * A * L ^ 2 + 8 * B / c) / k) = (2496 * A * L ^ 4 + 624 * B * L ^ 2 / c) / k := by
      field_simp; ring
    have h2 : (2496 * A * L ^ 4 + 624 * B * L ^ 2 / c) / k ≤ 2500 / k * (A * L ^ 4 + B * L ^ 2 / c) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hk]
      have a1 : 0 ≤ A * L ^ 4 := by positivity
      have a2 : 0 ≤ B * L ^ 2 / c := by positivity
      have : 624 * B * L ^ 2 / c = 624 * (B * L ^ 2 / c) := by ring
      nlinarith [a1, a2]
    calc 78 * ε * L ^ 2 = 78 * L ^ 2 * ε := by ring
      _ ≤ 78 * L ^ 2 * ((32 * A * L ^ 2 + 8 * B / c) / k) := h1
      _ = _ := e
      _ ≤ _ := h2
  have e4 : ε * (4 * L ^ 2) = 4 * ε * L ^ 2 := by ring
  linarith [htri, step1, step2, step3, hεL, e4]

end FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowMomentCore
