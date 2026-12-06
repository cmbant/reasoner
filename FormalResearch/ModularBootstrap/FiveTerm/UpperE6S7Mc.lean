module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6S7
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperBound
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1XSize

/-!
# FIVE-U package E6, step S7 (the index shift of the taper)

`mc_chiTilde`: for `a ≥ N_split`, `|M_c(χ̃_a) - (a - 1/4)| ≤ C/c`.  For `a > 2N` `χ̃_a = χ^sh_a` and `M_c(χ^sh_t) = t - 1/4`.
For `N ≤ a ≤ 2N`, `|χ̃_a - χ^sh_a| ≤ C_z λ (a^{-4/3} + c^{-2/3} a^{-2/3})` (`taper_zeroth`) while
`χ^sh(a ± δ)` differ from `χ^sh_a` by at least `δ λ a^{-1/3}/(4 K_0)` (`chiSh_sizes`), so for `δ = C_δ/c` the intermediate
value theorem gives `t ∈ [a - δ, a + δ]` with `χ^sh_t = χ̃_a`, i.e. `M_c(χ̃_a) = t - 1/4`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real
open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Ramped

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open UpperDesign UpperE1 UpperE2

theorem mc_chiTildeOf (D : OuterStrip.OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, (Nsplit P c : ℝ) ≤ a → |McOf D.toOuterStripDatum P c (chiTildeOf D P c a) - (a - 1 / 4)| ≤ C * c⁻¹ := by
  obtain ⟨K0, hK0, c1z, hc1z, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  obtain ⟨Cz, hCz, c1t, hc1t, htap⟩ := taperOf_zeroth D P hν
  obtain ⟨c1c, hc1c, hcal⟩ := chiShOf_calculus D.toOuterStripDatum P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  set θ : ℝ := (P.ν0 / 2) ^ (1 / 3 : ℝ) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by positivity) _
  set Cd : ℝ := 2 * K0 * Cz * (2 / P.ν0 + 1 / θ) with hCd
  have hCd0 : 0 ≤ Cd := by positivity
  refine ⟨Cd, max (max (max c1z c1t) (max c1c (20 / kTip))) (max (4 / P.ν0 + 1) (2 * Cd + 1)), hCd0, ?_,
    fun c hc a haN => ?_⟩
  · exact le_trans (by linarith [hc1z]) (le_trans (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _)))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcz, hct⟩, hcc, hc20⟩, hc4, hc2⟩ := hc
  have hc0 : 0 < c := by have : 0 ≤ 4 / P.ν0 := by positivity
                         linarith
  have hkc20 : 20 ≤ kTip * c := by rw [div_le_iff₀ hk] at hc20; linarith
  have hνc : 4 ≤ P.ν0 * c := by
    have h1 : 4 / P.ν0 ≤ c := by linarith
    rw [div_le_iff₀ hν0] at h1; linarith
  set N : ℕ := Nsplit P c with hNdef
  have hNr : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hNhalf : P.ν0 * c / 2 ≤ N := by
    have := Nat.lt_floor_add_one (P.ν0 * c)
    have h1 : P.ν0 * c < (N : ℝ) + 1 := this
    have h2 : (1 : ℝ) ≤ N := by
      have : 1 ≤ N := Nat.le_floor (by simpa using (by linarith : (1 : ℝ) ≤ P.ν0 * c))
      exact_mod_cast this
    linarith
  have ha2 : 2 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  by_cases h2N : a ≤ 2 * (N : ℝ)
  swap
  · have : chiTildeOf D P c a = chiShOf D.toOuterStripDatum P c a := by unfold chiTildeOf; rw [ite_eq_right h2N]
    rw [this, (chiShOf_spec D.toOuterStripDatum P hc0 ha1).2.1, sub_self, abs_zero]
    positivity
  -- the shift
  have hν10 : P.ν0 * c ≤ kTip * c / 10 := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    linarith
  have haup : a ≤ kTip * c / 5 := by linarith
  set δ : ℝ := Cd / c with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by rw [hδ, div_le_iff₀ hc0]; linarith
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; positivity
  set r : ℝ := a ^ (-(1 / 3) : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos ha0 _
  have e1 : a ^ (-(4 / 3) : ℝ) = a⁻¹ * r := by
    rw [hr, ← Real.rpow_neg_one, ← Real.rpow_add ha0]; norm_num
  have e2 : a ^ (-(2 / 3) : ℝ) = r ^ 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; norm_num
  have e3 : a ^ (1 / 3 : ℝ) ≥ θ * c ^ (1 / 3 : ℝ) := by
    calc θ * c ^ (1 / 3 : ℝ) = (P.ν0 / 2 * c) ^ (1 / 3 : ℝ) := by
          rw [Real.mul_rpow (by positivity) hc0.le]
      _ ≤ a ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hrinv : r = (a ^ (1 / 3 : ℝ))⁻¹ := by rw [hr, Real.rpow_neg ha0.le]
  have hc13 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc0 _
  have e4 : r ≤ (θ * c ^ (1 / 3 : ℝ))⁻¹ := by
    rw [hrinv]; exact inv_anti₀ (by positivity) e3
  have e5 : c ^ (-(2 / 3) : ℝ) * (θ * c ^ (1 / 3 : ℝ))⁻¹ = (θ * c)⁻¹ := by
    rw [mul_inv, ← Real.rpow_neg hc0.le, ← mul_assoc, mul_comm (c ^ (-(2 / 3) : ℝ)), mul_assoc,
      ← Real.rpow_add hc0, show (-(2 / 3) + -(1 / 3) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    ring
  have e6 : c ^ (-(2 / 3) : ℝ) * r ≤ (θ * c)⁻¹ := by
    rw [← e5]
    exact mul_le_mul_of_nonneg_left e4 (Real.rpow_nonneg hc0.le _)
  have e7 : a⁻¹ ≤ 2 / (P.ν0 * c) := by
    rw [inv_eq_one_div, div_le_div_iff₀ ha0 (by positivity)]
    linarith
  have hD := htap c hct a ha1 h2N
  rw [e1, e2] at hD
  set C0 : ℝ := lam c * r / (2 * K0) with hC0
  have hC00 : 0 < C0 := by positivity
  have hxj : ∀ t ∈ Icc (a - δ) (a + δ), C0 ≤ xj1Of D.toOuterStripDatum P c t ∧ HasDerivAt (chiShOf D.toOuterStripDatum P c) (xj1Of D.toOuterStripDatum P c t) t := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    have htk : t ≤ kTip / 4 * c := by nlinarith only [ht.2, haup, hkc20, hk, hc0, hδ1]
    obtain ⟨-, -, -, -, -, hxpos, h7, -⟩ := hsz c hcz t ht1 htk
    have hepsA : epsA c t = lam c * t ^ (2 / 3 : ℝ) := rfl
    rw [hepsA] at h7
    have h23 : t ^ (2 / 3 : ℝ) = t * t ^ (-(1 / 3) : ℝ) := by
      rw [show (2 / 3 : ℝ) = 1 + -(1 / 3) by norm_num, Real.rpow_add ht0, Real.rpow_one]
    have h2a : (2 * a) ^ (-(1 / 3) : ℝ) ≤ t ^ (-(1 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos ht0 (by linarith [ht.2]) (by norm_num)
    have h2b : (2 : ℝ) ^ (-(1 / 3) : ℝ) ≥ 1 / 2 := by
      have : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_neg_one] at this
      linarith
    have h2c : r / 2 ≤ t ^ (-(1 / 3) : ℝ) := by
      have : (2 * a) ^ (-(1 / 3) : ℝ) = 2 ^ (-(1 / 3) : ℝ) * r := Real.mul_rpow (by norm_num) ha0.le
      nlinarith only [h2a, this, h2b, hr0]
    refine ⟨?_, ((hcal c hcc).1 t (by linarith)).1⟩
    have h8 : t * (K0⁻¹ * (lam c * t ^ (-(1 / 3) : ℝ))) ≤ t * xj1Of D.toOuterStripDatum P c t := by
      calc t * (K0⁻¹ * (lam c * t ^ (-(1 / 3) : ℝ))) = K0⁻¹ * (lam c * (t * t ^ (-(1 / 3) : ℝ))) := by ring
        _ = K0⁻¹ * (lam c * t ^ (2 / 3 : ℝ)) := by rw [h23]
        _ ≤ _ := h7
    have h9 := le_of_mul_le_mul_left h8 ht0
    have h10 : C0 ≤ K0⁻¹ * (lam c * t ^ (-(1 / 3) : ℝ)) := by
      rw [hC0, show lam c * r / (2 * K0) = K0⁻¹ * (lam c * (r / 2)) by field_simp]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2c hlam0.le) (by positivity)
    linarith
  have hcontD : ContinuousOn (chiShOf D.toOuterStripDatum P c) (Icc (a - δ) (a + δ)) := fun t ht =>
    (hxj t ht).2.continuousAt.continuousWithinAt
  have hMVT := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (a - δ) (a + δ)) (f := chiShOf D.toOuterStripDatum P c) (C := C0)
    hcontD (fun t ht => ((hxj t (interior_subset ht)).2).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hxj t (interior_subset ht)).2.deriv]; exact (hxj t (interior_subset ht)).1)
  have hup := hMVT a ⟨by linarith, by linarith⟩ (a + δ) ⟨by linarith, le_rfl⟩ (by linarith)
  have hdn := hMVT (a - δ) ⟨le_rfl, by linarith⟩ a ⟨by linarith, by linarith⟩ (by linarith)
  have hDa : Cz * lam c * (r * a⁻¹ + c ^ (-(2 / 3) : ℝ) * r ^ 2) ≤ C0 * δ := by
    have h1 : a⁻¹ + c ^ (-(2 / 3) : ℝ) * r ≤ (2 / P.ν0 + 1 / θ) / c := by
      calc a⁻¹ + c ^ (-(2 / 3) : ℝ) * r ≤ 2 / (P.ν0 * c) + (θ * c)⁻¹ := add_le_add e7 e6
        _ = (2 / P.ν0 + 1 / θ) / c := by field_simp
    have h2 : Cz * lam c * (r * a⁻¹ + c ^ (-(2 / 3) : ℝ) * r ^ 2) =
        Cz * lam c * r * (a⁻¹ + c ^ (-(2 / 3) : ℝ) * r) := by ring
    rw [h2]
    have h3 : 0 ≤ Cz * lam c * r := by positivity
    calc Cz * lam c * r * (a⁻¹ + c ^ (-(2 / 3) : ℝ) * r) ≤ Cz * lam c * r * ((2 / P.ν0 + 1 / θ) / c) :=
          mul_le_mul_of_nonneg_left h1 h3
      _ = C0 * δ := by rw [hC0, hδ, hCd]; field_simp
  have hDabs := abs_le.1 hD
  have hmem : chiTildeOf D P c a ∈ Icc (chiShOf D.toOuterStripDatum P c (a - δ)) (chiShOf D.toOuterStripDatum P c (a + δ)) := by
    have e8 : r * a⁻¹ = a⁻¹ * r := mul_comm _ _
    constructor <;> nlinarith only [hDabs.1, hDabs.2, hup, hdn, hDa, e8]
  have hcontχ : ContinuousOn (chiShOf D.toOuterStripDatum P c) (Icc (a - δ) (a + δ)) := hcontD
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc (by linarith : a - δ ≤ a + δ) hcontχ hmem
  have ht1 : 1 ≤ t := by linarith [ht.1]
  rw [← hteq, (chiShOf_spec D.toOuterStripDatum P hc0 ht1).2.1]
  have : δ = Cd * c⁻¹ := by rw [hδ, div_eq_mul_inv]
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2]

theorem mc_chiTilde (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, (Nsplit P c : ℝ) ≤ a → |Mc P c (chiTilde P c a) - (a - 1 / 4)| ≤ C * c⁻¹ := by
  obtain ⟨C, c1, hC, hc1, h⟩ := mc_chiTildeOf OuterStrip.virasoroOuterTipDatum P hν
  refine ⟨C, c1, hC, hc1, fun c hc a ha => ?_⟩
  have hfun := chiTildeOf_virasoro_fun P (show 0 < c by linarith)
  have h1 := h c hc a ha
  rw [hfun] at h1
  exact h1

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.mc_chiTilde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mc_chiTilde

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
