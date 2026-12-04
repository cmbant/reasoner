module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Slope
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4Cell

/-!
# FIVE-U assembly A4, Mid cells: the distance `|x - χ̃_n|` in terms of the node distance `|v - |a_n||`

`τ̂' ≥ 1/4` (`tauHat_deriv_quarter`) and `κ σ̂(χ̃_n) = |a_n|` (`E1`, `mid_point`, `2 ≤ n ≤ N_split`) give, for `x` in the window,
`|x - χ̃_n| ≤ (4 λ/κ) |κ σ̂(x) - |a_n||`: every `x`-regularity bound (Lipschitz in `x` of `R_δ`, `τ_reg(a(x))`, `C^up_sub`,
`C_pre`, `∂_y 𝒦(x, ξ_*)`) is therefore *linear in the node distance* `δv = |v - |a_n||`, which is what the `Ai²` gain absorbs.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidX

open UpperDesign FormalResearch.Special

/-- Two-point slope: for `y ≤ x` in `[ξ_* - r, ξ_* + 1]`, `κ (x - y)/(4λ) ≤ κ σ̂(x) - κ σ̂(y)`. -/
theorem sigma_two_point (P0 : CutoffParams) : ∃ r c1 : ℝ, 0 < r ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x y : ℝ,
    xiStar - r ≤ y → y ≤ x → x ≤ xiStar + 1 →
      kappaComb * (x - y) / (4 * lam c) ≤ kappaComb * sigmaHat P0 c x - kappaComb * sigmaHat P0 c y := by
  obtain ⟨r1, hr1, hr1ξ, c1a, hc1a, h⟩ := UpperE7.tauHat_deriv_quarter P0
  refine ⟨r1, c1a, hr1, hc1a, fun c hc x y hy hyx hx => ?_⟩
  have hc0 : 0 < c := by linarith [hc1a]
  have hl : 0 < lam c := UpperE7.lam_pos' hc0
  have hk := kappaComb_pos
  have hD : ∀ z ∈ Icc y x, ∃ q : ℝ, HasDerivAt (tauHat P0 c) q z ∧ 1 / 4 ≤ q := fun z hz =>
    h c hc z (by linarith [hz.1]) (by linarith [hz.2])
  have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc y x) (f := tauHat P0 c)
    (fun z hz => (hD z hz).choose_spec.1.continuousAt.continuousWithinAt)
    (fun z hz => by
      rw [interior_Icc] at hz
      exact (hD z (Ioo_subset_Icc_self hz)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (C := 1 / 4) (fun z hz => by
      rw [interior_Icc] at hz
      obtain ⟨q, hq, hq4⟩ := hD z (Ioo_subset_Icc_self hz)
      rw [hq.deriv]; exact hq4) y ⟨le_rfl, hyx⟩ x ⟨hyx, le_rfl⟩ hyx
  have e1 : kappaComb * sigmaHat P0 c x - kappaComb * sigmaHat P0 c y =
      kappaComb * (tauHat P0 c x - tauHat P0 c y) / lam c := by
    unfold sigmaHat; field_simp
  rw [e1]
  have : kappaComb * (1 / 4 * (x - y)) / lam c ≤ kappaComb * (tauHat P0 c x - tauHat P0 c y) / lam c :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmvt hk.le) hl.le
  calc kappaComb * (x - y) / (4 * lam c) = kappaComb * (1 / 4 * (x - y)) / lam c := by field_simp
    _ ≤ _ := this

/-- Two-point slope over the tip datum `D`: for `y ≤ x` in `[ξ_* - r, ξ_* + 1]`, `κ (x - y)/(4λ) ≤ κ σ̂(x) - κ σ̂(y)`. -/
theorem sigma_two_pointOf (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) : ∃ r c1 : ℝ, 0 < r ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ x y : ℝ,
    xiStar - r ≤ y → y ≤ x → x ≤ xiStar + 1 →
      kappaComb * (x - y) / (4 * lam c) ≤ kappaComb * UpperE1.sigmaHatOf D P0 c x - kappaComb * UpperE1.sigmaHatOf D P0 c y := by
  obtain ⟨r1, hr1, hr1ξ, c1a, hc1a, h⟩ := UpperE7.tauHatOf_deriv_quarter D P0
  refine ⟨r1, c1a, hr1, hc1a, fun c hc x y hy hyx hx => ?_⟩
  have hc0 : 0 < c := by linarith [hc1a]
  have hl : 0 < lam c := UpperE7.lam_pos' hc0
  have hk := kappaComb_pos
  have hD : ∀ z ∈ Icc y x, ∃ q : ℝ, HasDerivAt (UpperE1.tauHatOf D P0 c) q z ∧ 1 / 4 ≤ q := fun z hz =>
    h c hc z (by linarith [hz.1]) (by linarith [hz.2])
  have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc y x) (f := UpperE1.tauHatOf D P0 c)
    (fun z hz => (hD z hz).choose_spec.1.continuousAt.continuousWithinAt)
    (fun z hz => by
      rw [interior_Icc] at hz
      exact (hD z (Ioo_subset_Icc_self hz)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (C := 1 / 4) (fun z hz => by
      rw [interior_Icc] at hz
      obtain ⟨q, hq, hq4⟩ := hD z (Ioo_subset_Icc_self hz)
      rw [hq.deriv]; exact hq4) y ⟨le_rfl, hyx⟩ x ⟨hyx, le_rfl⟩ hyx
  have e1 : kappaComb * UpperE1.sigmaHatOf D P0 c x - kappaComb * UpperE1.sigmaHatOf D P0 c y =
      kappaComb * (UpperE1.tauHatOf D P0 c x - UpperE1.tauHatOf D P0 c y) / lam c := by
    unfold UpperE1.sigmaHatOf; field_simp
  rw [e1]
  have : kappaComb * (1 / 4 * (x - y)) / lam c ≤ kappaComb * (UpperE1.tauHatOf D P0 c x - UpperE1.tauHatOf D P0 c y) / lam c :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmvt hk.le) hl.le
  calc kappaComb * (x - y) / (4 * lam c) = kappaComb * (1 / 4 * (x - y)) / lam c := by field_simp
    _ ≤ _ := this


/-- **`|x - χ̃_n| ≤ … over the tip datum `D`** (`node_dist` with `χ̃^{(D)}`, `σ̂^{(D)}`). Its Virasoro
instance is `node_dist`.
`|x - χ̃_n| (4λ/κ) |κσ̂(x) - |a_n||`** for `2 ≤ n ≤ N_split`, `x, χ̃_n ∈ [ξ_*, ξ_* + 1]`. -/
theorem node_distOf (D : OuterStrip.OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ,
    2 ≤ n → n ≤ Nsplit P0 c → ∀ x : ℝ, xiStar ≤ x → x ≤ xiStar + 1 →
      xiStar ≤ UpperE1.chiTildeOf D P0 c (n : ℝ) → UpperE1.chiTildeOf D P0 c (n : ℝ) ≤ xiStar + 1 →
      |x - UpperE1.chiTildeOf D P0 c (n : ℝ)| ≤ 4 * lam c / kappaComb * abs (kappaComb * UpperE1.sigmaHatOf D P0 c x - |airyZero n|) := by
  obtain ⟨r, c1a, hr, hc1a, h2⟩ := sigma_two_pointOf D P0
  obtain ⟨c1m, hc1m, hm⟩ := UpperE1.mid_pointOf D P0 hν
  refine ⟨max c1a c1m, le_trans hc1a (le_max_left _ _), fun c hc n hn hnN x hx0 hx1 hy0 hy1 => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans hc
  have hcm : c1m ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [hc1a]
  have hl : 0 < lam c := UpperE7.lam_pos' hc0
  have hk := kappaComb_pos
  have hnode : kappaComb * UpperE1.sigmaHatOf D P0 c (UpperE1.chiTildeOf D P0 c (n : ℝ)) = |airyZero n| := by
    have ht := (hm c hcm n hn hnN).2.1
    unfold UpperE1.sigmaHatOf
    rw [ht, airySite_nodes (by omega)]
    field_simp
  set y := UpperE1.chiTildeOf D P0 c (n : ℝ) with hy
  rw [← hnode]
  rcases le_total y x with hyx | hxy
  · have := h2 c hca x y (by linarith) hyx hx1
    rw [abs_of_nonneg (sub_nonneg.2 hyx), abs_of_nonneg (by
      have : 0 ≤ kappaComb * (x - y) / (4 * lam c) := by positivity
      linarith)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    have e : kappaComb * (x - y) / (4 * lam c) * (4 * lam c) = kappaComb * (x - y) := by field_simp
    nlinarith only [this, e, hl]
  · have := h2 c hca y x (by linarith) hxy hy1
    rw [abs_of_nonpos (sub_nonpos.2 hxy), abs_of_nonpos (by
      have : 0 ≤ kappaComb * (y - x) / (4 * lam c) := by
        have : 0 ≤ y - x := by linarith
        positivity
      linarith)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    have e : kappaComb * (y - x) / (4 * lam c) * (4 * lam c) = kappaComb * (y - x) := by field_simp
    nlinarith only [this, e, hl]


/-- **`|x - χ̃_n| ≤ (4λ/κ) |κσ̂(x) - |a_n||`** for `2 ≤ n ≤ N_split`, `x, χ̃_n ∈ [ξ_*, ξ_* + 1]`. -/
theorem node_dist (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ n : ℕ,
    2 ≤ n → n ≤ Nsplit P0 c → ∀ x : ℝ, xiStar ≤ x → x ≤ xiStar + 1 →
      xiStar ≤ chiTilde P0 c (n : ℝ) → chiTilde P0 c (n : ℝ) ≤ xiStar + 1 →
      |x - chiTilde P0 c (n : ℝ)| ≤ 4 * lam c / kappaComb * abs (kappaComb * sigmaHat P0 c x - |airyZero n|) := by
  obtain ⟨c1, hc1, h⟩ := node_distOf OuterStrip.virasoroOuterTipDatum P0 hν
  refine ⟨c1, hc1, fun c hc n hn hnN x hx0 hx1 hy0 hy1 => ?_⟩
  have hc0 : 0 < c := by linarith
  have hn1 : (1 : ℝ) / 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hct := UpperE1.chiTildeOf_virasoro P0 c (n : ℝ) (UpperE1.chiSh_spec_half P0 hc0 hn1).1.le
  have hsg := UpperE1.sigmaHatOf_virasoro P0 c hx0
  have key := h c hc n hn hnN x hx0 hx1 (by rw [hct]; exact hy0) (by rw [hct]; exact hy1)
  rw [hct, hsg] at key
  exact key

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidX.node_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms node_dist

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidX
