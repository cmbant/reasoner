module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Tht
public import FormalResearch.Special.AirySiteCurve

/-!
# FIVE-U package E8, part 48: the Airy site curve is a `WeightOn` function (step C5.2d, step 3)

`airySite_wOn`: `∃ C, ∀ A, WOn A airySite C`.  `ScaleHyp airySite ..` only controls the *derivatives* of the site curve `s`
relative to `s' > 0`; the weight calculus needs `|s'| ≤ C s/a`, `|s''| ≤ C s/a²`, i.e. `s ≥ c a^{2/3}`.  This follows from `s' ≥ a^{-1/3}/8`
(`airySite1_lower`), monotonicity, `s(1) = |a_1|/κ > 0`, and `s' ≤ C a^{-1/3}` from `airySite_close`.  It is the factor `|a_k| = κ s(k)` in the exponent
`A = 2^{2/3} τ_reg κ s(a)` and in `Υ`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.Special

/-- `s' ≤ 2 a^{-1/3}`-type bound: `s'(a) ≤ C₁ a^{-1/3}` for `a ≥ 1`. -/
lemma airySite1_upper {t : ℝ} (ht : 1 ≤ t) : airySite1 t ≤ 60000 * t ^ (-(1 / 3) : ℝ) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hc := (airySite_close ht).2.1
  have hu : t ^ (-(7 / 3) : ℝ) ≤ t ^ (-(1 / 3) : ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have h1 : (t - 1 / 4) ^ (-(1 / 3) : ℝ) ≤ (t / 2) ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h2 : (t / 2) ^ (-(1 / 3) : ℝ) ≤ 2 * t ^ (-(1 / 3) : ℝ) := by
    rw [Real.div_rpow ht0.le (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 3) : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show (-1 : ℝ) ≤ -(1 / 3) by norm_num)
      simpa [Real.rpow_neg_one] using this
    have h4 : 0 < t ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos ht0 _
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h3, h4]
  have h5 := (abs_le.mp hc).2
  unfold airySitePhi1 at h5
  have h4 : 0 < t ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos ht0 _
  linarith only [h5, h1, h2, hu, h4]

/-- `s(t) ≥ c t^{2/3}` for `t ≥ 1`. -/
lemma airySite_lower : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → c * t ^ (2 / 3 : ℝ) ≤ airySite t := by
  have hs1 : 0 < airySite 1 := by
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, airySite_nodes le_rfl]
    have : 0 < |airyZero 1| := abs_pos.2 (airyZero_neg 1).ne
    unfold kappaComb
    positivity
  set g : ℝ → ℝ := fun t => airySite t - 3 / 16 * t ^ (2 / 3 : ℝ) with hg
  have hd : ∀ t : ℝ, 1 ≤ t → HasDerivAt g (airySite1 t - 1 / 8 * t ^ (-(1 / 3) : ℝ)) t := fun t ht => by
    have h1 := (airySite_scaleHyp.d0 t ht).sub ((Real.hasDerivAt_rpow_const (p := 2 / 3) (Or.inl (by linarith : t ≠ 0))).const_mul (3 / 16))
    refine h1.congr_deriv ?_
    norm_num
    ring
  have hdiff : ∀ x ∈ interior (Ici (1 : ℝ)), DifferentiableWithinAt ℝ g (interior (Ici 1)) x := fun x hx => by
    have hx' : (1 : ℝ) < x := by simpa using hx
    exact (hd x hx'.le).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn g (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      hdiff (fun x hx => ?_)
    have hx' : (1 : ℝ) < x := by simpa using hx
    rw [(hd x hx'.le).deriv]
    linarith only [airySite1_lower hx'.le]
  refine ⟨min (3 / 32) (airySite 1 / 2), lt_min (by norm_num) (by positivity), fun t ht => ?_⟩
  have h0 := hmono (show (1 : ℝ) ∈ Ici 1 from le_rfl) (show t ∈ Ici 1 from ht) ht
  simp only [hg, Real.one_rpow] at h0
  have hp : 1 ≤ t ^ (2 / 3 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have hq := min_le_left (3 / 32 : ℝ) (airySite 1 / 2)
  have hq2 := min_le_right (3 / 32 : ℝ) (airySite 1 / 2)
  have hq0 : 0 ≤ min (3 / 32 : ℝ) (airySite 1 / 2) := le_min (by norm_num) (by positivity)
  rcases le_total 2 (t ^ (2 / 3 : ℝ)) with h2 | h2
  · nlinarith only [h0, hp, hq, h2, hs1, mul_le_mul_of_nonneg_right hq (show 0 ≤ t ^ (2 / 3 : ℝ) by linarith)]
  · have : airySite 1 ≤ airySite t := by nlinarith only [h0, hp, hs1, h2]
    nlinarith only [this, hq2, h2, hp, hs1, mul_le_mul_of_nonneg_right hq2 (show 0 ≤ t ^ (2 / 3 : ℝ) by linarith)]

/-- **The Airy site curve is `WOn`.** -/
theorem airySite_wOn : ∃ C : ℝ, ∀ A : ℝ, WOn A airySite C := by
  obtain ⟨c, hc, hlow⟩ := airySite_lower
  have hSH := airySite_scaleHyp
  set C1 : ℝ := 60000 / c with hC1
  refine ⟨C1 + 400000 * C1, fun A => ⟨airySite1, airySite2, ?_⟩⟩
  have hC10 : 0 < C1 := by positivity
  have hrp : ∀ t : ℝ, 1 ≤ t → 0 < t ^ (-(1 / 3) : ℝ) := fun t ht => Real.rpow_pos_of_pos (by linarith) _
  have key1 : ∀ t : ℝ, 1 ≤ t → t ^ (-(1 / 3) : ℝ) * (c * t) ≤ airySite t := fun t ht => by
    have ht0 : 0 < t := by linarith
    have h2 : t ^ (2 / 3 : ℝ) = t ^ (-(1 / 3) : ℝ) * t := by
      rw [← Real.rpow_add_one ht0.ne']; norm_num
    have := hlow t ht
    rw [h2] at this
    linarith only [this]
  have hpos : ∀ t : ℝ, 1 ≤ t → 0 < airySite t := fun t ht =>
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)) (hlow t ht)
  have hb1 : ∀ t : ℝ, 1 ≤ t → airySite1 t ≤ C1 * airySite t / t := fun t ht => by
    have ht0 : 0 < t := by linarith
    have h1 := airySite1_upper ht
    have h2 := key1 t ht
    rw [le_div_iff₀ ht0, hC1, div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith only [h1, h2, hc, ht0, hrp t ht, mul_le_mul_of_nonneg_right h1 (mul_pos ht0 hc).le]
  refine ⟨le_of_lt (by positivity), fun a ha _ => hSH.d0 a ha, fun a ha _ => hSH.d1 a ha, fun a ha _ => hpos a ha,
    fun a ha _ => ?_, fun a ha _ => ?_⟩
  · have := hb1 a ha
    rw [abs_of_pos (hSH.pos a ha)]
    refine this.trans ?_
    gcongr
    · exact (hpos a ha).le
    · linarith only [hC10]
  · have ha0 : 0 < a := by linarith
    have h1 := hb1 a ha
    have h2 := hSH.b2 a ha
    have hs1 := hSH.pos a ha
    calc |airySite2 a| ≤ 400000 * airySite1 a / a := h2
      _ ≤ 400000 * (C1 * airySite a / a) / a := by gcongr
      _ = 400000 * C1 * airySite a / a ^ 2 := by field_simp
      _ ≤ (C1 + 400000 * C1) * airySite a / a ^ 2 := by
        gcongr
        · exact (hpos a ha).le
        · linarith only [hC10]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.airySite_wOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms airySite_wOn

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
