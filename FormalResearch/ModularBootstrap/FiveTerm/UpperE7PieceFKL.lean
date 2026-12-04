module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceDefs
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Tip
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Quantile

/-!
# FIVE-U package E7, part 81: `F_K` as a linear functional of the kernel, and the count identity `L(1) = 0`

`pieceL P c d g` is the linear functional (in the test function `g : ℝ → ℝ`)
`L g = -∫_{(ξ_*, Y_c]} 2 M_c' g + 2 Σ_{j<2N-1} g(χ̃_{j+2}) + g(χ'_1) + (3/2) g(ξ_*) + (|a_1| λ/κ) g'(ξ_*)`,
`N = N_split`, `Y_c = χ^sh_{2N+1/2}`.  `pieceFK_eq_pieceL`: `F_K(x) = L(𝒦(x, ·))`.  `pieceL_one`: `L(1) = 0`
(the masses `2(M_c(Y_c) - M_c(ξ_*)) = 4N + 1/2` of the integral and `2(2N-1) + 1 + 3/2` of the sites agree), hence `L(g + a) = L(g)`
for integrable `g`.  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE2

/-- The linear functional `L = L_{c,d}` whose value on `g = 𝒦(x, ·)` is `F_K(x)`. -/
noncomputable def pieceL (P : UpperParams) (c d : ℝ) (g : ℝ → ℝ) : ℝ :=
  -(∫ y in Ioc xiStar (pieceYc P.toCutoffParams c), 2 * deriv (Mc P.toCutoffParams c) y * g y) +
    2 * ∑ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1), g (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) +
    g (chi1 P.toCutoffParams c d) + 3 / 2 * g xiStar + |airyZero 1| * lam c / kappaComb * deriv g xiStar

/-- `F_K(x) = L(𝒦(x,·))`. -/
theorem pieceFK_eq_pieceL (P : UpperParams) (c d x : ℝ) : pieceFK P c d x = pieceL P c d (langerK x) := by
  unfold pieceFK pieceL pieceThetaK tipE7
  ring

/-- `M_c(Y_c) = 2N + 1/4`. -/
theorem Mc_pieceYc (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    Mc P c (pieceYc P c) = 2 * (Nsplit P c : ℝ) + 1 / 4 := by
  have h := (chiSh_spec_half P (a := 2 * (Nsplit P c : ℝ) + 1 / 2) hc (by have := (Nat.cast_nonneg (Nsplit P c) : (0:ℝ) ≤ Nsplit P c); linarith)).2.1
  unfold pieceYc
  rw [h]; ring

/-- The `2 M_c'`-mass of `(ξ_*, Y_c]` is `4N + 1/2`. -/
theorem mass_pieceYc (P : CutoffParams) {c : ℝ} (hc : 1 < c) (hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c) :
    ∫ y in Ioc xiStar (pieceYc P c), 2 * deriv (Mc P c) y = 4 * (Nsplit P c : ℝ) + 1 / 2 := by
  have hc0 : 0 < c := by linarith
  have hlt : xiStar < pieceYc P c :=
    (chiSh_spec_half P (a := 2 * (Nsplit P c : ℝ) + 1 / 2) hc0 (by have := (Nat.cast_nonneg (Nsplit P c) : (0:ℝ) ≤ Nsplit P c); linarith)).1
  rw [integral_two_deriv_Mc P (c := c) rfl (delta_pos P hc) (delta_lt_quarter P hcK) hlt, Mc_pieceYc P hc0]
  ring

/-- **Count identity**: `L(1) = 0`, for `N_split ≥ 1`. -/
theorem pieceL_one (P : UpperParams) (d : ℝ) {c : ℝ} (hc : 1 < c) (hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c)
    (hN : 1 ≤ Nsplit P.toCutoffParams c) : pieceL P c d (fun _ => 1) = 0 := by
  unfold pieceL
  have hm := mass_pieceYc P.toCutoffParams hc hcK
  simp only [mul_one, deriv_const, mul_zero, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hm]
  have : ((2 * Nsplit P.toCutoffParams c - 1 : ℕ) : ℝ) = 2 * (Nsplit P.toCutoffParams c : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]
  ring

/-- `L` ignores additive constants (for `g` with `2 M_c' g` integrable on `(ξ_*, Y_c]`). -/
theorem pieceL_add_const (P : UpperParams) (d : ℝ) {c : ℝ} (hc : 1 < c) (hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c)
    (hN : 1 ≤ Nsplit P.toCutoffParams c) {g : ℝ → ℝ} (a : ℝ)
    (hg : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y * g y) (Ioc xiStar (pieceYc P.toCutoffParams c)))
    (hm : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y) (Ioc xiStar (pieceYc P.toCutoffParams c))) :
    pieceL P c d (fun y => g y + a) = pieceL P c d g := by
  have hm' := mass_pieceYc P.toCutoffParams hc hcK
  have hint : ∫ y in Ioc xiStar (pieceYc P.toCutoffParams c), 2 * deriv (Mc P.toCutoffParams c) y * (g y + a) =
      (∫ y in Ioc xiStar (pieceYc P.toCutoffParams c), 2 * deriv (Mc P.toCutoffParams c) y * g y) +
        a * (4 * (Nsplit P.toCutoffParams c : ℝ) + 1 / 2) := by
    rw [← hm', ← integral_const_mul, ← integral_add hg (hm.const_mul a)]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    ring
  have hder : deriv (fun y => g y + a) xiStar = deriv g xiStar := by
    simp
  have hK : ((2 * Nsplit P.toCutoffParams c - 1 : ℕ) : ℝ) = 2 * (Nsplit P.toCutoffParams c : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  unfold pieceL
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hint, hder, hK]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceFK_eq_pieceL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceFK_eq_pieceL

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_one

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_add_const

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The linear functional `L = L_{c,d}` whose value on `g = 𝒦(x, ·)` is `F_K(x)`. -/
noncomputable def pieceLOf (D : OuterTipDatum) (P : UpperParams) (c d : ℝ) (g : ℝ → ℝ) : ℝ :=
  -(∫ y in Ioc xiStar (pieceYcOf D P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y) +
    2 * ∑ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1), g (chiTildeOf D P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) +
    g (chi1Of D P.toCutoffParams c d) + 3 / 2 * g xiStar + |airyZero 1| * lam c / kappaComb * deriv g xiStar


/-- `F_K(x) = L(𝒦(x,·))`. -/
theorem pieceFK_eq_pieceLOf (D : OuterTipDatum) (P : UpperParams) (c d x : ℝ) : pieceFKOf D P c d x = pieceLOf D P c d (langerK x) := by
  unfold pieceFKOf pieceLOf pieceThetaKOf tipE7
  ring


/-- `M_c(Y_c) = 2N + 1/4`. -/
theorem Mc_pieceYcOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 0 < c) :
    McOf D.toOuterStripDatum P c (pieceYcOf D P c) = 2 * (Nsplit P c : ℝ) + 1 / 4 := by
  have h := (chiShOf_spec_half D.toOuterStripDatum P (a := 2 * (Nsplit P c : ℝ) + 1 / 2) hc (by have := (Nat.cast_nonneg (Nsplit P c) : (0:ℝ) ≤ Nsplit P c); linarith)).2.1
  unfold pieceYcOf
  rw [h]; ring


/-- The `2 M_c'`-mass of `(ξ_*, Y_c]` is `4N + 1/2`. -/
theorem mass_pieceYcOf (D : OuterTipDatum) (P : CutoffParams) {c : ℝ} (hc : 1 < c) (hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c) :
    ∫ y in Ioc xiStar (pieceYcOf D P c), 2 * deriv (McOf D.toOuterStripDatum P c) y = 4 * (Nsplit P c : ℝ) + 1 / 2 := by
  have hc0 : 0 < c := by linarith
  have hlt : xiStar < pieceYcOf D P c :=
    (chiShOf_spec_half D.toOuterStripDatum P (a := 2 * (Nsplit P c : ℝ) + 1 / 2) hc0 (by have := (Nat.cast_nonneg (Nsplit P c) : (0:ℝ) ≤ Nsplit P c); linarith)).1
  rw [integral_two_deriv_McOf D.toOuterStripDatum P (c := c) rfl (delta_pos P hc) (delta_lt_quarter P hcK) hlt, Mc_pieceYcOf D P hc0]
  ring


/-- **Count identity**: `L(1) = 0`, for `N_split ≥ 1`. -/
theorem pieceL_oneOf (D : OuterTipDatum) (P : UpperParams) (d : ℝ) {c : ℝ} (hc : 1 < c) (hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c)
    (hN : 1 ≤ Nsplit P.toCutoffParams c) : pieceLOf D P c d (fun _ => 1) = 0 := by
  unfold pieceLOf
  have hm := mass_pieceYcOf D P.toCutoffParams hc hcK
  simp only [mul_one, deriv_const, mul_zero, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hm]
  have : ((2 * Nsplit P.toCutoffParams c - 1 : ℕ) : ℝ) = 2 * (Nsplit P.toCutoffParams c : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]
  ring


/-- `L` ignores additive constants (for `g` with `2 M_c' g` integrable on `(ξ_*, Y_c]`). -/
theorem pieceL_add_constOf (D : OuterTipDatum) (P : UpperParams) (d : ℝ) {c : ℝ} (hc : 1 < c) (hcK : (16 * P.Kδ) ^ 2 + 1 ≤ c)
    (hN : 1 ≤ Nsplit P.toCutoffParams c) {g : ℝ → ℝ} (a : ℝ)
    (hg : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y) (Ioc xiStar (pieceYcOf D P.toCutoffParams c)))
    (hm : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y) (Ioc xiStar (pieceYcOf D P.toCutoffParams c))) :
    pieceLOf D P c d (fun y => g y + a) = pieceLOf D P c d g := by
  have hm' := mass_pieceYcOf D P.toCutoffParams hc hcK
  have hint : ∫ y in Ioc xiStar (pieceYcOf D P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * (g y + a) =
      (∫ y in Ioc xiStar (pieceYcOf D P.toCutoffParams c), 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y) +
        a * (4 * (Nsplit P.toCutoffParams c : ℝ) + 1 / 2) := by
    rw [← hm', ← integral_const_mul, ← integral_add hg (hm.const_mul a)]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    ring
  have hder : deriv (fun y => g y + a) xiStar = deriv g xiStar := by
    simp
  have hK : ((2 * Nsplit P.toCutoffParams c - 1 : ℕ) : ℝ) = 2 * (Nsplit P.toCutoffParams c : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  unfold pieceLOf
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hint, hder, hK]
  ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceFK_eq_pieceLOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceFK_eq_pieceLOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.Mc_pieceYcOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mc_pieceYcOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.mass_pieceYcOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mass_pieceYcOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_oneOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_oneOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_add_constOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_add_constOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
