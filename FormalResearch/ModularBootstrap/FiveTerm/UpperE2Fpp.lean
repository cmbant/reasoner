module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Cov
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2EM

/-!
# FIVE-U package E2, part 4: the integral of the Euler--Maclaurin remainder (abstract curve)

Abstract statement, for a curve `χ` with derivative chain `χ1, χ2` obeying the two regional size conditions of
`chiSh_sizes` (`a ≤ A_0`) and `ray_bounds` (`a ≥ A_0`): if `‖F''(a)‖ ≤ C_φ e^{-π|χ(a) - X|}(χ1(a)² + |χ2(a)|)` then
`∫_1^∞ ‖F''‖ ≤ C_φ (6K² + 2M) λ` (`integral_Fpp_le`).  Class: proved.
-/

@[expose] public section

open Complex Filter Set Topology MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE2

lemma integral_rpow_neg_two_thirds_le {A : ℝ} (hA : 1 ≤ A) :
    ∫ x in (1 : ℝ)..A, x ^ (-(2 / 3) : ℝ) ≤ 3 * A ^ (1 / 3 : ℝ) := by
  rw [integral_rpow (Or.inl (by norm_num))]
  have h1 : (-(2 / 3) : ℝ) + 1 = 1 / 3 := by norm_num
  rw [h1, Real.one_rpow]
  have : 0 ≤ A ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h2 : (A ^ (1 / 3 : ℝ) - 1) / (1 / 3) = 3 * A ^ (1 / 3 : ℝ) - 3 := by ring
  rw [h2]; linarith

lemma integral_rpow_neg_four_thirds_le {A : ℝ} (hA : 1 ≤ A) :
    ∫ x in (1 : ℝ)..A, x ^ (-(4 / 3) : ℝ) ≤ 3 := by
  rw [integral_rpow (Or.inr ⟨by norm_num, by
    rw [Set.mem_uIcc]; push Not; constructor <;> intro h <;> linarith⟩)]
  have h1 : (-(4 / 3) : ℝ) + 1 = -(1 / 3) := by norm_num
  rw [h1, Real.one_rpow]
  have : 0 ≤ A ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg (by linarith) _
  have h2 : (A ^ (-(1 / 3) : ℝ) - 1) / (-(1 / 3)) = 3 - 3 * A ^ (-(1 / 3) : ℝ) := by ring
  rw [h2]; linarith

lemma rpow_third_aux {a : ℝ} (ha : 0 < a) :
    a ^ (2 / 3 : ℝ) = (a ^ (1 / 3 : ℝ)) ^ 2 ∧ a = (a ^ (1 / 3 : ℝ)) ^ 3 ∧
      a ^ (-(2 / 3) : ℝ) = ((a ^ (1 / 3 : ℝ)) ^ 2)⁻¹ ∧ a ^ (-(4 / 3) : ℝ) = ((a ^ (1 / 3 : ℝ)) ^ 4)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  · rw [Real.rpow_neg ha.le, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  · rw [Real.rpow_neg ha.le, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num

/-- The change of variables inequality for an abstract increasing curve. -/
lemma integral_comp_curve_le {χ χ1 : ℝ → ℝ}
    (hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt χ (χ1 a) a)
    (hpos : ∀ a : ℝ, 1 ≤ a → 0 < χ1 a) (hmono : StrictMonoOn χ (Ici 1))
    {g : ℝ → ℝ} (hg0 : ∀ y, 0 ≤ g y) (hg : Integrable g) {a0 : ℝ} (ha0 : 1 ≤ a0) :
    IntegrableOn (fun a => g (χ a) * χ1 a) (Ioi a0) ∧
      ∫ a in Ioi a0, g (χ a) * χ1 a ≤ ∫ y, g y := by
  have hder : ∀ a ∈ Ioi a0, HasDerivWithinAt χ (χ1 a) (Ioi a0) a := fun a ha =>
    (hjet a (by have := ha.out; linarith)).hasDerivWithinAt
  have hinj : InjOn χ (Ioi a0) := hmono.injOn.mono (fun a ha => le_trans ha0 (le_of_lt ha))
  have hint : IntegrableOn g (χ '' Ioi a0) := hg.integrableOn
  have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hder hinj g).mp hint
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj g
  have heq : ∀ a ∈ Ioi a0, |χ1 a| • g (χ a) = g (χ a) * χ1 a := by
    intro a ha
    rw [abs_of_pos (hpos a (le_trans ha0 (le_of_lt ha))), smul_eq_mul, mul_comm]
  refine ⟨(h1.congr_fun heq measurableSet_Ioi), ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, ← h2]
  exact setIntegral_le_integral hg (Eventually.of_forall hg0)

/-- The integral of the Euler--Maclaurin remainder.  `Fn` stands for `‖F''‖`, `g = e^{-π|χ - X|} ≤ 1`. -/
theorem integral_Fpp_le {χ χ1 χ2 : ℝ → ℝ} {Fn g : ℝ → ℝ} {c lam A0 K M Cφ : ℝ}
    (hjet : ∀ a : ℝ, 3 / 4 < a → HasDerivAt χ (χ1 a) a)
    (hpos : ∀ a : ℝ, 1 ≤ a → 0 < χ1 a) (hmono : StrictMonoOn χ (Ici 1))
    (hFn : ContinuousOn Fn (Ici 1)) (hFn0 : ∀ a, 0 ≤ Fn a)
    (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) (hgi : Integrable g) (hgint : ∫ y, g y ≤ 1)
    (hdom : ∀ a : ℝ, 1 ≤ a → Fn a ≤ Cφ * (g (χ a) * (χ1 a ^ 2 + |χ2 a|)))
    (hCφ : 0 ≤ Cφ) (hK : 1 ≤ K) (hM : 0 ≤ M) (hc : 0 < c) (hlam : 0 < lam) (hA0 : 1 ≤ A0)
    (hr1 : ∀ a : ℝ, 1 ≤ a → a ≤ A0 → a * χ1 a ≤ K * (lam * a ^ (2 / 3 : ℝ)) ∧ |χ2 a| * a ≤ K * χ1 a)
    (hr2 : ∀ a : ℝ, A0 ≤ a → χ1 a ≤ M / c ∧ |χ2 a| ≤ M / c * χ1 a)
    (hlamA : lam * A0 ^ (1 / 3 : ℝ) ≤ 1) (hclam : 1 / c ≤ lam) :
    IntegrableOn Fn (Ioi 1) ∧ ∫ a in Ioi 1, Fn a ≤ Cφ * (6 * K ^ 2 + 2 * M) * lam := by
  -- region 1: explicit power bound
  set h1 : ℝ → ℝ := fun a => Cφ * K ^ 2 * (lam ^ 2 * a ^ (-(2 / 3) : ℝ) + lam * a ^ (-(4 / 3) : ℝ)) with hh1
  have hreg1 : ∀ a ∈ Ioc 1 A0, Fn a ≤ h1 a := by
    intro a ha
    have ha1 : 1 < a := ha.1
    have ha0 : 0 < a := by linarith
    obtain ⟨e1, e2, e3, e4⟩ := rpow_third_aux ha0
    set t := a ^ (1 / 3 : ℝ) with ht
    have ht0 : 0 < t := Real.rpow_pos_of_pos ha0 _
    obtain ⟨r1, r2⟩ := hr1 a ha1.le ha.2
    have hχ1 := hpos a ha1.le
    have e2' : t ^ 3 = a := e2.symm
    have r1' : t ^ 3 * χ1 a ≤ K * (lam * t ^ 2) := by rw [e2', ← e1]; exact r1
    have r2' : |χ2 a| * t ^ 3 ≤ K * χ1 a := by rw [e2']; exact r2
    -- χ1 ≤ K lam / t
    have c1 : χ1 a ≤ K * lam / t := by
      rw [le_div_iff₀ ht0]
      have : t ^ 2 * (χ1 a * t) ≤ t ^ 2 * (K * lam) := by nlinarith only [r1']
      exact le_of_mul_le_mul_left this (by positivity)
    have c2 : |χ2 a| ≤ K * (K * lam) / t ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : |χ2 a| * t ^ 3 ≤ K * χ1 a := r2'
      have h4 : K * χ1 a * t ≤ K * (K * lam) := by
        have := mul_le_mul_of_nonneg_left (show χ1 a * t ≤ K * lam by
          have := c1; rwa [le_div_iff₀ ht0] at this) (show 0 ≤ K by linarith)
        nlinarith only [this]
      nlinarith only [h3, h4, ht0]
    have c3 : χ1 a ^ 2 ≤ (K * lam / t) ^ 2 := pow_le_pow_left₀ hχ1.le c1 2
    have hd := hdom a ha1.le
    have hg := hg1 (χ a)
    have hgn := hg0 (χ a)
    have hsum : χ1 a ^ 2 + |χ2 a| ≤ (K * lam / t) ^ 2 + K * (K * lam) / t ^ 4 := add_le_add c3 c2
    have : Cφ * (g (χ a) * (χ1 a ^ 2 + |χ2 a|)) ≤ Cφ * (1 * ((K * lam / t) ^ 2 + K * (K * lam) / t ^ 4)) := by
      apply mul_le_mul_of_nonneg_left _ hCφ
      exact mul_le_mul hg hsum (by positivity) zero_le_one
    refine hd.trans (this.trans_eq ?_)
    simp only [hh1, e3, e4]
    field_simp
  have hI1 : IntervalIntegrable (fun x : ℝ => x ^ (-(2 / 3) : ℝ)) volume 1 A0 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hI2 : IntervalIntegrable (fun x : ℝ => x ^ (-(4 / 3) : ℝ)) volume 1 A0 :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr (by
      rw [Set.mem_uIcc]; push Not; constructor <;> intro h <;> linarith))
  have hint1 : ∫ a in Ioc 1 A0, h1 a ≤ 6 * Cφ * K ^ 2 * lam := by
    rw [← intervalIntegral.integral_of_le hA0]
    simp only [hh1]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hI1.const_mul _) (hI2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have b1 := integral_rpow_neg_two_thirds_le hA0
    have b2 := integral_rpow_neg_four_thirds_le hA0
    have hA3 : 0 ≤ A0 ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hCK : 0 ≤ Cφ * K ^ 2 := by positivity
    have h5 : lam ^ 2 * (3 * A0 ^ (1 / 3 : ℝ)) ≤ 3 * lam := by nlinarith only [hlamA, hlam]
    have h6 : lam ^ 2 * (∫ x in (1 : ℝ)..A0, x ^ (-(2 / 3) : ℝ)) + lam * (∫ x in (1 : ℝ)..A0, x ^ (-(4 / 3) : ℝ))
        ≤ 6 * lam := by
      have := mul_le_mul_of_nonneg_left b1 (sq_nonneg lam)
      have := mul_le_mul_of_nonneg_left b2 hlam.le
      nlinarith only [this, h5, b1, b2, hlam]
    calc Cφ * K ^ 2 * (lam ^ 2 * (∫ x in (1 : ℝ)..A0, x ^ (-(2 / 3) : ℝ)) + lam * (∫ x in (1 : ℝ)..A0, x ^ (-(4 / 3) : ℝ)))
        ≤ Cφ * K ^ 2 * (6 * lam) := mul_le_mul_of_nonneg_left h6 hCK
      _ = 6 * Cφ * K ^ 2 * lam := by ring
  -- region 2
  set h2 : ℝ → ℝ := fun a => 2 * M * Cφ / c * (g (χ a) * χ1 a) with hh2
  obtain ⟨hint2, hbd2⟩ := integral_comp_curve_le hjet hpos hmono hg0 hgi hA0
  have hreg2 : ∀ a ∈ Ioi A0, Fn a ≤ h2 a := by
    intro a ha
    have ha1 : 1 ≤ a := le_trans hA0 (le_of_lt ha)
    obtain ⟨q1, q2⟩ := hr2 a (le_of_lt ha)
    have hχ1 := hpos a ha1
    have hd := hdom a ha1
    have hsum : χ1 a ^ 2 + |χ2 a| ≤ 2 * M / c * χ1 a := by
      have : χ1 a ^ 2 ≤ M / c * χ1 a := by nlinarith only [q1, hχ1]
      have e : 2 * M / c * χ1 a = M / c * χ1 a + M / c * χ1 a := by ring
      rw [e]; linarith only [this, q2]
    refine hd.trans ?_
    simp only [hh2]
    have hgn := hg0 (χ a)
    calc Cφ * (g (χ a) * (χ1 a ^ 2 + |χ2 a|)) ≤ Cφ * (g (χ a) * (2 * M / c * χ1 a)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hgn) hCφ
      _ = 2 * M * Cφ / c * (g (χ a) * χ1 a) := by ring
  have hint2' : IntegrableOn h2 (Ioi A0) := by
    simp only [hh2]; exact hint2.const_mul _
  have hint2'' : ∫ a in Ioi A0, h2 a ≤ 2 * M * Cφ * lam := by
    simp only [hh2]
    rw [integral_const_mul]
    have hcoef : 0 ≤ 2 * M * Cφ / c := by positivity
    calc 2 * M * Cφ / c * ∫ a in Ioi A0, g (χ a) * χ1 a ≤ 2 * M * Cφ / c * 1 :=
          mul_le_mul_of_nonneg_left (hbd2.trans hgint) hcoef
      _ = 2 * M * Cφ * (1 / c) := by ring
      _ ≤ 2 * M * Cφ * lam := mul_le_mul_of_nonneg_left hclam (by positivity)
  -- integrability of Fn on both regions
  have hFn1 : IntegrableOn Fn (Ioc 1 A0) := by
    have : IntegrableOn Fn (Icc 1 A0) := (hFn.mono (fun x (hx : x ∈ Icc 1 A0) => (show x ∈ Ici 1 from hx.1))).integrableOn_Icc
    exact this.mono_set Ioc_subset_Icc_self
  have hFn2 : IntegrableOn Fn (Ioi A0) := by
    refine Integrable.mono' hint2' ?_ ?_
    · exact (hFn.mono (fun x hx => le_trans hA0 (le_of_lt hx))).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun a ha => ?_)
      rw [Real.norm_of_nonneg (hFn0 a)]
      exact hreg2 a ha
  have hunion : Ioc 1 A0 ∪ Ioi A0 = Ioi 1 := Set.Ioc_union_Ioi_eq_Ioi hA0
  refine ⟨by rw [← hunion]; exact hFn1.union hFn2, ?_⟩
  rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hFn1 hFn2]
  have i1 : ∫ a in Ioc 1 A0, Fn a ≤ ∫ a in Ioc 1 A0, h1 a := by
    refine setIntegral_mono_on hFn1 ?_ measurableSet_Ioc hreg1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hA0).mp
      (((hI1.const_mul (lam ^ 2)).add (hI2.const_mul lam)).const_mul (Cφ * K ^ 2))
  have i2 : ∫ a in Ioi A0, Fn a ≤ ∫ a in Ioi A0, h2 a := setIntegral_mono_on hFn2 hint2' measurableSet_Ioi hreg2
  calc _ ≤ 6 * Cφ * K ^ 2 * lam + 2 * M * Cφ * lam := by linarith only [i1, i2, hint1, hint2'']
    _ = Cφ * (6 * K ^ 2 + 2 * M) * lam := by ring

end FormalResearch.ModularBootstrap.FiveTerm.UpperE2
