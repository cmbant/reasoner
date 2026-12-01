module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Phi

/-!
# FIVE-U package E8, part 41: regularity of jointly smooth positive factors by compactness (step C5.2d)

`regX_of_C2`: if `G(x, δ)` is positive and `C²` near every point of `[x0, x0 + r] × D` (`D` compact), then there is one constant `C`
with `RegX x0 r (G(·, δ)) _ _ C` for every `δ ∈ D`.  The bounds `|∂_x G| ≤ B`, `|∂_x² G| ≤ B` and `G ≥ m > 0` come from continuity of
`fderiv G`, `fderiv (fderiv G)` and `G` on the compact set, and `C = B (r + r²)/m` (`ρ ≤ r`).  This handles every factor of the
middle-band height that is smooth through the tip (`x ↦ √(x/ξ_*)`, `1 - e^{-4πx}`, `u_δ(v)`, `1 - v`, `√(1+6v+v²)`) uniformly in `δ`.
Class: proved.
-/

@[expose] public section

open Set Filter Topology
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

lemma exists_C2_bounds {K : Set (ℝ × ℝ)} (hK : IsCompact K) {G : ℝ × ℝ → ℝ}
    (hG : ∀ p ∈ K, ContDiffAt ℝ 2 G p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K, ‖fderiv ℝ G p‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ G) p‖ ≤ B := by
  have h1 : ContinuousOn (fun p => ‖fderiv ℝ G p‖) K := fun p hp =>
    (((hG p hp).fderiv_right (m := 0) (by norm_num)).continuousAt.norm).continuousWithinAt
  have h2 : ContinuousOn (fun p => ‖fderiv ℝ (fderiv ℝ G) p‖) K := fun p hp =>
    ((((hG p hp).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt.norm).continuousWithinAt
  obtain ⟨B1, hB1⟩ := hK.bddAbove_image h1
  obtain ⟨B2, hB2⟩ := hK.bddAbove_image h2
  refine ⟨max B1 B2 ⊔ 0, le_sup_right, fun p hp => ⟨?_, ?_⟩⟩
  · exact (hB1 ⟨p, hp, rfl⟩).trans ((le_max_left _ _).trans le_sup_left)
  · exact (hB2 ⟨p, hp, rfl⟩).trans ((le_max_right _ _).trans le_sup_left)

/-- **Regularity from joint `C²` smoothness and positivity on a compact set.** -/
theorem regX_of_C2 {x0 r : ℝ} (hr : 0 < r) {D : Set ℝ} (hD : IsCompact D) (hDne : D.Nonempty) {G : ℝ × ℝ → ℝ}
    (hG : ∀ p ∈ Icc x0 (x0 + r) ×ˢ D, ContDiffAt ℝ 2 G p) (hpos : ∀ p ∈ Icc x0 (x0 + r) ×ˢ D, 0 < G p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ D, RegX x0 r (fun x => G (x, δ)) (fun x => fderiv ℝ G (x, δ) (1, 0))
      (fun x => fderiv ℝ (fderiv ℝ G) (x, δ) (1, 0) (1, 0)) C := by
  have hK : IsCompact (Icc x0 (x0 + r) ×ˢ D) := isCompact_Icc.prod hD
  obtain ⟨B, hB0, hB⟩ := exists_C2_bounds hK hG
  have hne : (Icc x0 (x0 + r) ×ˢ D).Nonempty := ⟨(x0, hDne.some), ⟨⟨le_rfl, by linarith⟩, hDne.some_mem⟩⟩
  obtain ⟨p0, hp0, hmin⟩ := hK.exists_isMinOn hne (fun p hp => (hG p hp).continuousAt.continuousWithinAt)
  have hm : 0 < G p0 := hpos p0 hp0
  have hmin' : ∀ p ∈ Icc x0 (x0 + r) ×ˢ D, G p0 ≤ G p := fun p hp => hmin hp
  refine ⟨B * (r + r ^ 2) / G p0, by positivity, fun δ hδ => ?_⟩
  have hmem : ∀ x : ℝ, x0 < x → x ≤ x0 + r → (x, δ) ∈ Icc x0 (x0 + r) ×ˢ D := fun x h1 h2 =>
    ⟨⟨h1.le, h2⟩, hδ⟩
  have hprod : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x, δ)) ((1 : ℝ), (0 : ℝ)) x := fun x =>
    (hasDerivAt_id x).prodMk (hasDerivAt_const x δ)
  have hn1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp
  refine ⟨by positivity, fun x h1 h2 => ?_, fun x h1 h2 => ?_, fun x h1 h2 => hpos _ (hmem x h1 h2), fun x h1 h2 => ?_,
    fun x h1 h2 => ?_⟩
  · have hd := ((hG _ (hmem x h1 h2)).differentiableAt (by norm_num)).hasFDerivAt
    exact hd.comp_hasDerivAt x (hprod x)
  · have hdd : DifferentiableAt ℝ (fderiv ℝ G) (x, δ) :=
      ((hG _ (hmem x h1 h2)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h3 := hdd.hasFDerivAt.comp_hasDerivAt x (hprod x)
    have h4 := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt x h3
    exact h4
  · have hb := (hB _ (hmem x h1 h2)).1
    have hρ : 0 < x - x0 := by linarith
    have hx1 : |fderiv ℝ G (x, δ) (1, 0)| ≤ B := by
      calc |fderiv ℝ G (x, δ) (1, 0)| = ‖fderiv ℝ G (x, δ) (1, 0)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ G (x, δ)‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ B := by rw [hn1, mul_one]; exact hb
    have hGm := hmin' _ (hmem x h1 h2)
    rw [le_div_iff₀ hρ]
    have hxr : x - x0 ≤ r := by linarith
    have : B * (x - x0) ≤ B * r := mul_le_mul_of_nonneg_left hxr hB0
    calc |fderiv ℝ G (x, δ) (1, 0)| * (x - x0) ≤ B * r := (mul_le_mul_of_nonneg_right hx1 hρ.le).trans this
      _ ≤ B * (r + r ^ 2) / G p0 * G (x, δ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        have : B * r * G p0 ≤ B * r * G (x, δ) := mul_le_mul_of_nonneg_left hGm (by positivity)
        nlinarith only [this, mul_nonneg (mul_nonneg hB0 (sq_nonneg r)) (hpos _ (hmem x h1 h2)).le]
  · have hb := (hB _ (hmem x h1 h2)).2
    have hρ : 0 < x - x0 := by linarith
    have hx2 : |fderiv ℝ (fderiv ℝ G) (x, δ) (1, 0) (1, 0)| ≤ B := by
      calc |fderiv ℝ (fderiv ℝ G) (x, δ) (1, 0) (1, 0)| = ‖fderiv ℝ (fderiv ℝ G) (x, δ) (1, 0) (1, 0)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fderiv ℝ G) (x, δ) (1, 0)‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ G) (x, δ)‖ * ‖((1 : ℝ), (0 : ℝ))‖) * ‖((1 : ℝ), (0 : ℝ))‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ B := by rw [hn1]; simpa using hb
    have hGm := hmin' _ (hmem x h1 h2)
    have hGp := hpos _ (hmem x h1 h2)
    rw [le_div_iff₀ (by positivity)]
    have hxr : (x - x0) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hρ.le (by linarith) 2
    calc |fderiv ℝ (fderiv ℝ G) (x, δ) (1, 0) (1, 0)| * (x - x0) ^ 2 ≤ B * r ^ 2 :=
          (mul_le_mul_of_nonneg_right hx2 (by positivity)).trans (mul_le_mul_of_nonneg_left hxr hB0)
      _ ≤ B * (r + r ^ 2) / G p0 * G (x, δ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        have : B * r ^ 2 * G p0 ≤ B * r ^ 2 * G (x, δ) := mul_le_mul_of_nonneg_left hGm (by positivity)
        nlinarith only [this, mul_nonneg (mul_nonneg hB0 hr.le) hGp.le]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.regX_of_C2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regX_of_C2

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
