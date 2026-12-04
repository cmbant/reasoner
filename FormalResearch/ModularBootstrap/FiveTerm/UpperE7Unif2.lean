module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7BodyEsm
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Unif

/-!
# FIVE-U package E7, part 74: uniform-radius versions of the radius feeders of `e7_assembly` and `e7_hb3`

Each `_unif` lemma here takes its window radius from the absolute lemmas of `UpperE7Unif` (`tauHat_lip_unif`,
`sigmaHat_window_unif`, ...) and quantifies it before `P`; only the thresholds `c_1` depend on `P`.  The proofs are the
original ones with the absolute facts moved before `intro P`.

* `tauHat_sub_ge_unif` (radius of `tauHat_sub_ge`);
* `tauHat_deriv_upper_unif` (radius of `tauHat_deriv_upper`);
* `sigmaHat_le_iff_unif` (radius of `sigmaHat_le_iff`).

Class: proved.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.Special FormalResearch.ModularBootstrap.Upper.Window FormalResearch.ModularBootstrap.Upper.Comb
  FormalResearch.ModularBootstrap.FiveTerm.UpperE8

/-- **Uniform `τ̂` increments.**  The radius is absolute; `c_1` depends on `P`. -/
theorem tauHat_sub_ge_unif : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2),
      |x - y| / 4 ≤ |tauHat P c x - tauHat P c y| := by
  obtain ⟨ρ, M, hρ, hρξ, hM, h⟩ := tauHat_lip_unif
  refine ⟨ρ, hρ, hρξ, fun P => ?_⟩
  obtain ⟨c1, hc1, h'⟩ := h P
  refine ⟨c1, hc1, fun c hc => ?_⟩
  have hmono : ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), x ≤ y →
      1 / 4 * (y - x) ≤ tauHat P c y - tauHat P c x := by
    intro x hx y hy hxy
    refine (convex_Icc (xiStar - ρ) (xiStar + 2)).mul_sub_le_image_sub_of_le_deriv (f := tauHat P c)
      (fun t ht => (h' c hc t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => ((h' c hc t (interior_subset ht)).1).differentiableWithinAt) (fun t ht => ?_) x hx y hy hxy
    exact (h' c hc t (interior_subset ht)).2.1
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · have := hmono x hx y hy hxy
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have := hmono y hy x hx hxy
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- **Uniform `τ̂' ≤ B` on the window.**  The radius is absolute; `c_1` and `B` depend on `P`. -/
theorem tauHat_deriv_upper_unif : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : CutoffParams, ∃ B c1 : ℝ, 0 < B ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc (xiStar - ρ) (xiStar + 2), DifferentiableAt ℝ (tauHat P c) t ∧
      1 / 4 ≤ deriv (tauHat P c) t ∧ deriv (tauHat P c) t ≤ B := by
  obtain ⟨ρ, M, hρ, hρξ, hM, h⟩ := tauHat_lip_unif
  refine ⟨ρ, hρ, hρξ, fun P => ?_⟩
  obtain ⟨c1, hc1, h'⟩ := h P
  obtain ⟨B, Kw, hB, hKw, c1j, hc1j, hj⟩ := tauHat_jet2 P
  have hxs := xiStar_pos
  refine ⟨B + M * (ρ + 1), max c1 (max c1j (Kw + 1)), by positivity,
    le_trans hc1 (le_max_left _ _), fun c hc t ht => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hcj : c1j ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcK : Kw + 1 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  obtain ⟨t1, t2, t3, hch, hb⟩ := hj c hcj
  have hc0 : 0 < c := by linarith
  have hx0 : xiStar + Kw / c < xiStar + 1 := by
    have : Kw / c < 1 := by rw [div_lt_one hc0]; linarith
    linarith
  obtain ⟨-, hb1, -⟩ := hb (xiStar + 1) hx0 le_rfl
  have hd0 : deriv (tauHat P c) (xiStar + 1) = t1 (xiStar + 1) :=
    (hch (xiStar + 1) (by linarith)).1.deriv
  have hx0m : xiStar + 1 ∈ Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  obtain ⟨hdiff, hlow, hlip⟩ := h' c hc1' t ht
  refine ⟨hdiff, hlow, ?_⟩
  have := hlip (xiStar + 1) hx0m
  have hts : |t - (xiStar + 1)| ≤ ρ + 1 := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have h3 : deriv (tauHat P c) t ≤ deriv (tauHat P c) (xiStar + 1) + M * |t - (xiStar + 1)| := by
    linarith [(abs_le.mp this).2]
  have h4 : M * |t - (xiStar + 1)| ≤ M * (ρ + 1) := by gcongr
  have h5 : t1 (xiStar + 1) ≤ B := (abs_le.mp hb1).2
  linarith

/-- **Uniform `σ̂` monotonicity criterion.**  The radius is absolute; `c_1` depends on `P`. -/
theorem sigmaHat_le_iff_unif : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2),
      (x ≤ y ↔ sigmaHat P c x ≤ sigmaHat P c y) := by
  obtain ⟨ρ, M, hρ, hρξ, hM, h⟩ := tauHat_lip_unif
  refine ⟨ρ, hρ, hρξ, fun P => ?_⟩
  obtain ⟨c1, hc1, h'⟩ := h P
  have hincr : ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), x ≤ y →
      1 / 4 * (y - x) ≤ tauHat P c y - tauHat P c x := by
    intro c hc x hx y hy hxy
    refine (convex_Icc (xiStar - ρ) (xiStar + 2)).mul_sub_le_image_sub_of_le_deriv (f := tauHat P c)
      (fun t ht => (h' c hc t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => ((h' c hc t (interior_subset ht)).1).differentiableWithinAt) (fun t ht => ?_) x hx y hy hxy
    exact (h' c hc t (interior_subset ht)).2.1
  refine ⟨max c1 1, le_max_right _ _, fun c hc x hx y hy => ?_⟩
  have hc' : c1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith [le_max_right c1 1]
  have hl := lam_pos7 hc0
  have hdiv : ∀ u v : ℝ, tauHat P c u ≤ tauHat P c v ↔ sigmaHat P c u ≤ sigmaHat P c v := fun u v => by
    unfold sigmaHat; exact (div_le_div_iff_of_pos_right hl).symm
  rw [← hdiv]
  constructor
  · intro hxy
    have := hincr c hc' x hx y hy hxy
    linarith
  · intro hle
    by_contra hlt
    push Not at hlt
    have := hincr c hc' y hy x hx hlt.le
    linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_sub_ge_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_sub_ge_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_deriv_upper_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_deriv_upper_unif

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_le_iff_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_le_iff_unif

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Uniform `τ̂` increments.**  The radius is absolute; `c_1` depends on `P`. -/
theorem tauHat_sub_ge_unifOf (D : OuterTipDatum) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2),
      |x - y| / 4 ≤ |tauHatOf D P c x - tauHatOf D P c y| := by
  obtain ⟨ρ, M, hρ, hρξ, hM, h⟩ := tauHat_lip_unifOf D
  refine ⟨ρ, hρ, hρξ, fun P => ?_⟩
  obtain ⟨c1, hc1, h'⟩ := h P
  refine ⟨c1, hc1, fun c hc => ?_⟩
  have hmono : ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), x ≤ y →
      1 / 4 * (y - x) ≤ tauHatOf D P c y - tauHatOf D P c x := by
    intro x hx y hy hxy
    refine (convex_Icc (xiStar - ρ) (xiStar + 2)).mul_sub_le_image_sub_of_le_deriv (f := tauHatOf D P c)
      (fun t ht => (h' c hc t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => ((h' c hc t (interior_subset ht)).1).differentiableWithinAt) (fun t ht => ?_) x hx y hy hxy
    exact (h' c hc t (interior_subset ht)).2.1
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · have := hmono x hx y hy hxy
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have := hmono y hy x hx hxy
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith


/-- **Uniform `τ̂' ≤ B` on the window.**  The radius is absolute; `c_1` and `B` depend on `P`. -/
theorem tauHat_deriv_upper_unifOf (D : OuterTipDatum) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : CutoffParams, ∃ B c1 : ℝ, 0 < B ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ t ∈ Icc (xiStar - ρ) (xiStar + 2), DifferentiableAt ℝ (tauHatOf D P c) t ∧
      1 / 4 ≤ deriv (tauHatOf D P c) t ∧ deriv (tauHatOf D P c) t ≤ B := by
  obtain ⟨ρ, M, hρ, hρξ, hM, h⟩ := tauHat_lip_unifOf D
  refine ⟨ρ, hρ, hρξ, fun P => ?_⟩
  obtain ⟨c1, hc1, h'⟩ := h P
  obtain ⟨B, Kw, hB, hKw, c1j, hc1j, hj⟩ := tauHatOf_jet2 D P
  have hxs := xiStar_pos
  refine ⟨B + M * (ρ + 1), max c1 (max c1j (Kw + 1)), by positivity,
    le_trans hc1 (le_max_left _ _), fun c hc t ht => ?_⟩
  have hc1' : c1 ≤ c := (le_max_left _ _).trans hc
  have hcj : c1j ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hcK : Kw + 1 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  obtain ⟨t1, t2, t3, hch, hb⟩ := hj c hcj
  have hc0 : 0 < c := by linarith
  have hx0 : xiStar + Kw / c < xiStar + 1 := by
    have : Kw / c < 1 := by rw [div_lt_one hc0]; linarith
    linarith
  obtain ⟨-, hb1, -⟩ := hb (xiStar + 1) hx0 le_rfl
  have hd0 : deriv (tauHatOf D P c) (xiStar + 1) = t1 (xiStar + 1) :=
    (hch (xiStar + 1) (by linarith)).1.deriv
  have hx0m : xiStar + 1 ∈ Icc (xiStar - ρ) (xiStar + 2) := ⟨by linarith, by linarith⟩
  obtain ⟨hdiff, hlow, hlip⟩ := h' c hc1' t ht
  refine ⟨hdiff, hlow, ?_⟩
  have := hlip (xiStar + 1) hx0m
  have hts : |t - (xiStar + 1)| ≤ ρ + 1 := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have h3 : deriv (tauHatOf D P c) t ≤ deriv (tauHatOf D P c) (xiStar + 1) + M * |t - (xiStar + 1)| := by
    linarith [(abs_le.mp this).2]
  have h4 : M * |t - (xiStar + 1)| ≤ M * (ρ + 1) := by gcongr
  have h5 : t1 (xiStar + 1) ≤ B := (abs_le.mp hb1).2
  linarith


/-- **Uniform `σ̂` monotonicity criterion.**  The radius is absolute; `c_1` depends on `P`. -/
theorem sigmaHat_le_iff_unifOf (D : OuterTipDatum) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < xiStar ∧ ∀ P : CutoffParams, ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2),
      (x ≤ y ↔ sigmaHatOf D P c x ≤ sigmaHatOf D P c y) := by
  obtain ⟨ρ, M, hρ, hρξ, hM, h⟩ := tauHat_lip_unifOf D
  refine ⟨ρ, hρ, hρξ, fun P => ?_⟩
  obtain ⟨c1, hc1, h'⟩ := h P
  have hincr : ∀ c : ℝ, c1 ≤ c → ∀ x ∈ Icc (xiStar - ρ) (xiStar + 2), ∀ y ∈ Icc (xiStar - ρ) (xiStar + 2), x ≤ y →
      1 / 4 * (y - x) ≤ tauHatOf D P c y - tauHatOf D P c x := by
    intro c hc x hx y hy hxy
    refine (convex_Icc (xiStar - ρ) (xiStar + 2)).mul_sub_le_image_sub_of_le_deriv (f := tauHatOf D P c)
      (fun t ht => (h' c hc t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => ((h' c hc t (interior_subset ht)).1).differentiableWithinAt) (fun t ht => ?_) x hx y hy hxy
    exact (h' c hc t (interior_subset ht)).2.1
  refine ⟨max c1 1, le_max_right _ _, fun c hc x hx y hy => ?_⟩
  have hc' : c1 ≤ c := (le_max_left _ _).trans hc
  have hc0 : 0 < c := by linarith [le_max_right c1 1]
  have hl := lam_pos7 hc0
  have hdiv : ∀ u v : ℝ, tauHatOf D P c u ≤ tauHatOf D P c v ↔ sigmaHatOf D P c u ≤ sigmaHatOf D P c v := fun u v => by
    unfold sigmaHatOf; exact (div_le_div_iff_of_pos_right hl).symm
  rw [← hdiv]
  constructor
  · intro hxy
    have := hincr c hc' x hx y hy hxy
    linarith
  · intro hle
    by_contra hlt
    push Not at hlt
    have := hincr c hc' y hy x hx hlt.le
    linarith


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_sub_ge_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_sub_ge_unifOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tauHat_deriv_upper_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tauHat_deriv_upper_unifOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.sigmaHat_le_iff_unifOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sigmaHat_le_iff_unifOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
