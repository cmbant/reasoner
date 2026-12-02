module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidModel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1SRange
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidWeight

/-! # A5 step (2): the comb weight as a function of the Airy index

The E10 weight `A` (holomorphic on `ball 0 R`, `‖A‖ ≤ Mw`) evaluated at `u(t) = -κ s_Ai(t)` gives a real function
`g(t) = Re A(-κ s_Ai t)` on `[1,N]` with `|g| ≤ Mw`, `|g'| ≤ Kg/t`, `|g''| ≤ Kg/t²`, where `Kg = 6·10^14 Mw` is
absolute, provided `κ s_Ai(t) ≤ R/2` on `[1,N]` (the radius condition).  Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowJets

open FormalResearch.Special UpperE8 UpperA5MidWeight UpperDesign OuterStrip FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.Upper.Comb

theorem window_weight_jets_site {A : ℂ → ℂ} {R Mw : ℝ} {N : ℝ} (hR : 0 < R) (hA : DifferentiableOn ℂ A (Metric.ball (0 : ℂ) R))
    (hC : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖A z‖ ≤ Mw)
    (hrad : ∀ t ∈ Icc 1 N, kappaComb * airySite t ≤ R / 2) :
    ∃ g g1 g2 : ℝ → ℝ, (∀ t ∈ Icc 1 N, g t = (A ((-(kappaComb * airySite t) : ℝ) : ℂ)).re) ∧
      (∀ t ∈ Icc 1 N, HasDerivAt g (g1 t) t) ∧ (∀ t ∈ Icc 1 N, HasDerivAt g1 (g2 t) t) ∧
      (∀ t ∈ Icc 1 N, |g t| ≤ Mw) ∧ (∀ t ∈ Icc 1 N, |g1 t| ≤ 12000000 * Mw / t) ∧
      ∀ t ∈ Icc 1 N, |g2 t| ≤ 600000000000000 * Mw / t ^ 2 := by
  have hk := kappaComb_pos
  have hH := airySite_scaleHyp
  have hM0 : 0 ≤ Mw := by
    have := hC 0 (by simpa using hR)
    exact (norm_nonneg _).trans this
  obtain ⟨g, g1, g2, hg, hd1, hd2, hb0, hb1, hb2⟩ := weight_jets (A := A) (R := R) (C := Mw) hR hA hC
    (u := fun t => -(kappaComb * airySite t)) (u1 := fun t => -(kappaComb * airySite1 t))
    (u2 := fun t => -(kappaComb * airySite2 t)) (S := Icc 1 N)
    (fun t ht => ((hH.d0 t ht.1).const_mul kappaComb).neg)
    (fun t ht => ((hH.d1 t ht.1).const_mul kappaComb).neg)
    (fun t ht => by
      rw [abs_neg, abs_of_nonneg (mul_nonneg hk.le (by linarith [UpperE1.airySite_gt ht.1]))]
      exact hrad t ht)
  refine ⟨g, g1, g2, hg, hd1, hd2, hb0, fun t ht => ?_, fun t ht => ?_⟩
  · have ht0 : 0 < t := by linarith [ht.1]
    have hs := hrad t ht
    have hs1 := hH.pos t ht.1
    have hup := UpperE8.airySite1_upper ht.1
    have hge := UpperE1.airySite_ge_rpow ht.1
    have e := UpperE1.mul_rpow_neg_third ht0
    have hp : 0 ≤ t ^ (-(1 / 3) : ℝ) := (Real.rpow_pos_of_pos ht0 _).le
    have h1 : t * airySite1 t ≤ 6000000 * airySite t := by
      have := mul_le_mul_of_nonneg_left hup ht0.le
      rw [← mul_assoc, mul_comm t 60000, mul_assoc, e] at this
      linarith
    have := hb1 t ht
    rw [abs_neg, abs_of_nonneg (mul_nonneg hk.le hs1.le)] at this
    rw [le_div_iff₀ ht0]
    have hs2 : kappaComb * airySite t ≤ R / 2 := hs
    calc |g1 t| * t ≤ (4 * Mw / R * (kappaComb * airySite1 t)) * t := by gcongr
      _ = 4 * Mw / R * (kappaComb * (t * airySite1 t)) := by ring
      _ ≤ 4 * Mw / R * (kappaComb * (6000000 * airySite t)) := by gcongr
      _ = 24000000 * Mw / R * (kappaComb * airySite t) := by ring
      _ ≤ 24000000 * Mw / R * (R / 2) := by gcongr
      _ = 12000000 * Mw := by field_simp; ring
  · have ht0 : 0 < t := by linarith [ht.1]
    have hs := hrad t ht
    have hs1 := hH.pos t ht.1
    have hup := UpperE8.airySite1_upper ht.1
    have hge := UpperE1.airySite_ge_rpow ht.1
    have e := UpperE1.mul_rpow_neg_third ht0
    have hp : 0 ≤ t ^ (-(1 / 3) : ℝ) := (Real.rpow_pos_of_pos ht0 _).le
    have h1 : t * airySite1 t ≤ 6000000 * airySite t := by
      have := mul_le_mul_of_nonneg_left hup ht0.le
      rw [← mul_assoc, mul_comm t 60000, mul_assoc, e] at this
      linarith
    have h2 : |airySite2 t| * t ≤ 400000 * airySite1 t := by
      have := hH.b2 t ht.1
      rw [le_div_iff₀ ht0] at this; exact this
    have hts := hb2 t ht
    have e1 : (-(kappaComb * airySite1 t)) ^ 2 = (kappaComb * airySite1 t) ^ 2 := neg_sq _
    have e2 : |-(kappaComb * airySite2 t)| = kappaComb * |airySite2 t| := by
      rw [abs_neg, abs_mul, abs_of_pos hk]
    rw [e1, e2] at hts
    rw [le_div_iff₀ (by positivity)]
    set σ := kappaComb * airySite t with hσ
    set X := kappaComb * (t * airySite1 t) with hX
    have hX0 : 0 ≤ X := by positivity
    have hXσ : X ≤ 6000000 * σ := by
      rw [hX, hσ]; nlinarith only [mul_le_mul_of_nonneg_left h1 hk.le]
    have hσ0 : 0 ≤ σ := by rw [hσ]; have := UpperE1.airySite_gt ht.1; positivity
    have hY : kappaComb * |airySite2 t| * t ^ 2 ≤ 400000 * X := by
      have : kappaComb * |airySite2 t| * t ^ 2 = kappaComb * (|airySite2 t| * t) * t := by ring
      rw [this, hX]
      calc kappaComb * (|airySite2 t| * t) * t ≤ kappaComb * (400000 * airySite1 t) * t := by gcongr
        _ = 400000 * (kappaComb * (t * airySite1 t)) := by ring
    have hq1 : (kappaComb * airySite1 t) ^ 2 * t ^ 2 = X ^ 2 := by rw [hX]; ring
    have hRR : 0 < R ^ 2 := by positivity
    calc |g2 t| * t ^ 2 ≤ (64 * Mw / R ^ 2 * (kappaComb * airySite1 t) ^ 2 +
          8 * Mw / R * (kappaComb * |airySite2 t|)) * t ^ 2 := by gcongr
      _ = 64 * Mw / R ^ 2 * X ^ 2 + 8 * Mw / R * (kappaComb * |airySite2 t| * t ^ 2) := by
        rw [← hq1]; ring
      _ ≤ 64 * Mw / R ^ 2 * (6000000 * σ) ^ 2 + 8 * Mw / R * (400000 * (6000000 * σ)) := by
        have a1 : 64 * Mw / R ^ 2 * X ^ 2 ≤ 64 * Mw / R ^ 2 * (6000000 * σ) ^ 2 := by gcongr
        have a2 : 8 * Mw / R * (kappaComb * |airySite2 t| * t ^ 2) ≤ 8 * Mw / R * (400000 * (6000000 * σ)) := by
          exact mul_le_mul_of_nonneg_left (hY.trans (by linarith only [hXσ])) (by positivity)
        linarith only [a1, a2]
      _ ≤ 64 * Mw / R ^ 2 * (6000000 * (R / 2)) ^ 2 + 8 * Mw / R * (400000 * (6000000 * (R / 2))) := by
        gcongr
      _ = 5760000000000000 / 10 * Mw + 9600000000000 * Mw := by field_simp; ring
      _ ≤ 600000000000000 * Mw := by nlinarith only [hM0]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowJets.window_weight_jets_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_weight_jets_site

theorem airySite_monotoneOn : MonotoneOn airySite (Ici 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
  · intro a ha
    exact (airySite_scaleHyp.d0 a ha).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ici] at ha
    exact (airySite_scaleHyp.d0 a (le_of_lt ha)).differentiableAt.differentiableWithinAt
  · intro a ha
    rw [interior_Ici] at ha
    rw [(airySite_scaleHyp.d0 a (le_of_lt ha)).deriv]
    exact (airySite_scaleHyp.pos a (le_of_lt ha)).le

/-- **The radius condition of the E10 chart**: for `ν₀` below an explicit cap (depending on `τ₀` only),
`κ s_Ai(t) ≤ (κ τ₀ / (2 λ)) / 2` for all `1 ≤ t ≤ N_split`. -/
theorem radius_cap (τ0 : ℝ) (hτ0 : 0 < τ0) : ∃ ν1 : ℝ, 0 < ν1 ∧ ∀ P : CutoffParams, P.ν0 ≤ ν1 →
    ∀ c : ℝ, 0 < c → 2 ≤ Nsplit P c → ∀ t : ℝ, 1 ≤ t → t ≤ (Nsplit P c : ℝ) →
      kappaComb * airySite t ≤ kappaComb * τ0 / (2 * lam c) / 2 := by
  obtain ⟨cs, Cs, hcs, hCs, hsite⟩ := UpperE1.airySite_two_sided
  have hk := kappaComb_pos
  have hkT := kTip_pos
  refine ⟨kTip * (τ0 / (4 * Cs)) ^ (3 / 2 : ℝ), by positivity, fun P hν c hc hN t ht htN => ?_⟩
  have hl : 0 < lam c := by unfold lam lambdaComb; positivity
  have hN1 : (1 : ℝ) ≤ (Nsplit P c : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nsplit P c)
  have h1 : airySite t ≤ airySite (Nsplit P c : ℝ) := airySite_monotoneOn ht hN1 htN |>.trans' le_rfl
  have h2 : airySite (Nsplit P c : ℝ) ≤ Cs * (Nsplit P c : ℝ) ^ (2 / 3 : ℝ) := (hsite _ hN).2
  have h3 := UpperE1.lam_mul_rpow_le P hc (k := Nsplit P c) le_rfl
  have h4 : (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ τ0 / (4 * Cs) := by
    have : P.ν0 / kTip ≤ (τ0 / (4 * Cs)) ^ (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hkT]; linarith only [hν]
    calc (P.ν0 / kTip) ^ (2 / 3 : ℝ) ≤ ((τ0 / (4 * Cs)) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by have := P.ν0_pos; positivity) this (by norm_num)
      _ = τ0 / (4 * Cs) := by rw [← Real.rpow_mul (by positivity)]; norm_num
  have h5 : lam c * airySite t ≤ τ0 / 4 := by
    calc lam c * airySite t ≤ lam c * (Cs * (Nsplit P c : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hl.le
      _ = Cs * (lam c * (Nsplit P c : ℝ) ^ (2 / 3 : ℝ)) := by ring
      _ ≤ Cs * (τ0 / (4 * Cs)) := mul_le_mul_of_nonneg_left (h3.trans h4) hCs.le
      _ = τ0 / 4 := by field_simp
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (by positivity)]
  nlinarith only [h5, hk, hl, mul_le_mul_of_nonneg_left h5 hk.le]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowJets.radius_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radius_cap

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowJets
