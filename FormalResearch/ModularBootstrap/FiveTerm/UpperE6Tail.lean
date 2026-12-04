module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TailAmp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE5Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE2Final

/-!
# FIVE-U package E6, step 6: `E5TailOf D` from `E6Of D`, unconditional `E5Of D` and `A3`

`e5TailOf_of_e6Of : E6Of D → E5TailOf D`: the upper half of the two-sided clause of `E6Of D`,
`|u^{(D)} e^{c L}| ≤ combAmpOf D (1 + ε_tip) (2 + coshm1II + C')`, with `combAmpOf D ≤ A e^{-2πx}`
(`combAmpOf_decay`, `x ≥ x_split^{(D)} ≥ ξ_* + r_x`), gives `|u^{(D)}(x)| ≤ A' e^{-c L(x) - 2πx}`.
Combined with `UpperE5Final.e5Of_of_tail` / `membershipOf_of_tail` (which already discharge
`E1Of D` and `E5HatTailOf D` via `E3Of D`), this yields unconditional `E5Of D` and `A3`
(`TestClass (srcOf D) (c / 12) (upperTest ...)`) for every `D : UpperDatum`.
All Virasoro declarations keep their exact names and statements.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperDesign

open UpperE6 UpperE1
open FormalResearch.ModularBootstrap.Upper.Membership FormalResearch.ModularBootstrap.FiveTerm.UpperE5
  FormalResearch.ModularBootstrap.Mixtures

/-- **`E5TailOf D` from `E6Of D`** (`cts:regII-2side`, `cts:upper-design` (3), `ctu:upper-transfer`):
the real-axis Region-II decay `|u^{(D)}(x)| ≤ A e^{-c L(x) - 2πx}` for `x ≥ x_split^{(D)}` follows
from the two-sided asymptotic of `E6Of D` and `combAmpOf_decay D`. -/
theorem e5TailOf_of_e6Of (D : OuterStrip.UpperDatum) (h6 : UpperE6.E6Of D) : E5TailOf D := by
  obtain ⟨r0, hr0, h⟩ := h6
  have hk := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, hP0⟩ := h rs hrs hsr
  refine ⟨⟨min R.ν0max (kTip / 10), R.Kmin, R.CIlin, R.n0min⟩, lt_min hR (by positivity), fun P0 hok => ?_⟩
  obtain ⟨hok1, hok2⟩ := hok
  have hν : P0.ν0 ≤ kTip / 10 := hok1.trans (min_le_right _ _)
  have hokR : R.ok0 P0 := ⟨hok1.trans (min_le_left _ _), hok2⟩
  obtain ⟨C, hC, hP⟩ := hP0 P0 hokR
  refine ⟨C, hC, fun P hP' hokP Dd hDd => ?_⟩
  have hokP' : R.ok P := by
    obtain ⟨-, h2, h3⟩ := hokP
    exact ⟨by rw [hP']; exact hokR, h2, h3⟩
  obtain ⟨C', hC', hD'⟩ := hP P hP' hokP'
  obtain ⟨c0, hc0⟩ := hD' Dd hDd
  subst hP'
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_geOf D.toOuterTipDatum P.toCutoffParams hν
  obtain ⟨ce, hce1, hce⟩ := epsTip_le_one_far hrx
  have hKd := P.Kδ_pos
  have hCb1 := P.one_le_Cbuf
  refine ⟨max (max (max c0 c1x) (max ce 2)) ((16 * P.Kδ) ^ 2 + 1), fun c hc d hd => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hc0', hcx⟩, ⟨hcce, hc2⟩⟩, hcd⟩ := hc
  have hc1 : 1 < c := by linarith
  have hcpos : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ4 := delta_lt_quarter P.toCutoffParams hcd
  obtain ⟨A, hA0, hA⟩ := combAmpOf_decay D hrx hδ0 (by linarith)
  obtain ⟨-, htwo⟩ := hc0 c hc0' d hd
  have hT : c⁻¹ * Real.log c ≤ 1 := by
    have := Real.log_le_sub_one_of_pos hcpos
    rw [inv_mul_eq_div, div_le_one hcpos]; linarith
  have hT0 : 0 ≤ c⁻¹ * Real.log c := by
    have := Real.log_nonneg hc1.le; positivity
  set M : ℝ := 2 + √2 * (1 + P.Cbuf) + C' with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨2 * M * A, by positivity, fun x hx => ?_⟩
  have hxξ : xiStar + rx ≤ x := le_trans (hxs c hcx) hx
  have hxi : xiStar < x := by linarith
  have hca := OuterStrip.combAmpOf_pos D hδ0 (by linarith) hxi
  have hcad := hA x hxξ
  have heps0 := epsTip_nonneg (c := c) hxi hcpos
  have heps1 := hce c hcce x hxξ
  have hden : 0 < OuterStrip.combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x) := by positivity
  have h2 := htwo x hx
  obtain ⟨hcm0, hcm1⟩ := coshm1II_facts P hc1 hxi hδ0 hδ4.le
  obtain ⟨-, hR2, -⟩ := Rdel_facts hxi hδ0 hδ4.le
  have hcm : coshm1II P c x ≤ √2 * (1 + P.Cbuf) := by
    refine hcm1.trans ?_
    have h1 : 1 + P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ 1 + P.Cbuf := by
      rw [Real.rpow_neg_one]; nlinarith only [hT, hCb1, hT0]
    have h0 : 0 ≤ 1 + P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) := by
      rw [Real.rpow_neg_one]; positivity
    calc _ ≤ √2 * (1 + P.Cbuf * (c ^ (-1 : ℝ) * Real.log c)) := mul_le_mul_of_nonneg_right hR2 h0
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  set ratio : ℝ := OuterStrip.uProfOf D P c d x * Real.exp (c * Lfun x) /
    (OuterStrip.combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x)) with hratio
  have hrb : |ratio| ≤ M := by
    have h3 := abs_le.mp h2
    have hcos := Real.abs_cos_le_one (2 * π * McOf D.toOuterStripDatum P.toCutoffParams c x + π / 2)
    have hcc := abs_le.mp hcos
    have hCT : C' * c⁻¹ * Real.log c ≤ C' := by
      rw [mul_assoc]; nlinarith only [hT, hC']
    rw [abs_le]; constructor <;> nlinarith only [h3.1, h3.2, hcc.1, hcc.2, hcm0, hcm, hCT, hM]
  have hu : |OuterStrip.uProfOf D P c d x| * Real.exp (c * Lfun x) =
      |ratio| * (OuterStrip.combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x)) := by
    rw [hratio, abs_div, abs_of_pos hden, div_mul_cancel₀ _ hden.ne', abs_mul, abs_of_pos (Real.exp_pos _)]
  have hE : Real.exp (-(c * Lfun x) - 2 * π * x) = Real.exp (-(c * Lfun x)) * Real.exp (-(2 * π * x)) := by
    rw [← Real.exp_add]; ring_nf
  have hmain : |OuterStrip.uProfOf D P c d x| * Real.exp (c * Lfun x) ≤ 2 * M * (A * Real.exp (-(2 * π * x))) := by
    rw [hu]
    have h1 : OuterStrip.combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x) ≤
        A * Real.exp (-(2 * π * x)) * 2 :=
      mul_le_mul hcad (by linarith) (by linarith) (by positivity)
    calc |ratio| * (OuterStrip.combAmpOf D.toOuterStripDatum (delta P.toCutoffParams c) x * (1 + epsTip c x))
        ≤ M * (A * Real.exp (-(2 * π * x)) * 2) := mul_le_mul hrb h1 hden.le hM0
      _ = _ := by ring
  have hpos := Real.exp_pos (c * Lfun x)
  have hinv : Real.exp (-(c * Lfun x)) * Real.exp (c * Lfun x) = 1 := by rw [← Real.exp_add]; simp
  rw [hE]
  calc |OuterStrip.uProfOf D P c d x| = |OuterStrip.uProfOf D P c d x| * Real.exp (c * Lfun x) * Real.exp (-(c * Lfun x)) := by
        rw [mul_assoc, mul_comm (Real.exp (c * Lfun x)), hinv, mul_one]
    _ ≤ 2 * M * (A * Real.exp (-(2 * π * x))) * Real.exp (-(c * Lfun x)) :=
        mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le
    _ = _ := by ring

/-- **Unconditional `E5Of D` from `E6Of D`** (`cts:upper-design` (3), `ctu:upper-transfer`). -/
theorem e5Of_of_e6Of (D : OuterStrip.UpperDatum) (h6 : UpperE6.E6Of D) : OuterStrip.E5Of D :=
  e5Of_of_tail D (e5TailOf_of_e6Of D h6)

/-- **Unconditional `A3` membership over `D` from `E6Of D`** (`cts:upper-design` (3), `ctu:upper-transfer`). -/
theorem membershipOf_of_e6Of (D : OuterStrip.UpperDatum) (h6 : UpperE6.E6Of D) :
    UniformEst fun _ _ P c d =>
      TestClass (OuterStrip.srcOf D) (c / 12)
        (upperTest (OuterStrip.srcOf D) (OuterStrip.h0Of D P c d) c) :=
  membershipOf_of_tail D (e5TailOf_of_e6Of D h6)

/-- **Unconditional `E5Of D`** over any `D : UpperDatum`. -/
theorem e5Of_final (D : OuterStrip.UpperDatum) : OuterStrip.E5Of D :=
  e5Of_of_e6Of D (UpperE6.e6Of D)

/-- **Unconditional `A3` class membership** over any `D : UpperDatum`. -/
theorem membershipOf_final (D : OuterStrip.UpperDatum) :
    UniformEst fun _ _ P c d =>
      TestClass (OuterStrip.srcOf D) (c / 12)
        (upperTest (OuterStrip.srcOf D) (OuterStrip.h0Of D P c d) c) :=
  membershipOf_of_e6Of D (UpperE6.e6Of D)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.e5TailOf_of_e6Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e5TailOf_of_e6Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.e5Of_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e5Of_final

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.membershipOf_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms membershipOf_final

theorem e5tail_of_e6 (h6 : E6) : E5Tail := by
  obtain ⟨r0, hr0, h⟩ := h6
  have hk := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hsr => ?_⟩
  obtain ⟨R, hR, hP0⟩ := h rs hrs hsr
  refine ⟨⟨min R.ν0max (kTip / 10), R.Kmin, R.CIlin, R.n0min⟩, lt_min hR (by positivity), fun P0 hok => ?_⟩
  obtain ⟨hok1, hok2⟩ := hok
  have hν : P0.ν0 ≤ kTip / 10 := hok1.trans (min_le_right _ _)
  have hokR : R.ok0 P0 := ⟨hok1.trans (min_le_left _ _), hok2⟩
  obtain ⟨C, hC, hP⟩ := hP0 P0 hokR
  refine ⟨C, hC, fun P hP' hokP D hD => ?_⟩
  have hokP' : R.ok P := by
    obtain ⟨-, h2, h3⟩ := hokP
    exact ⟨by rw [hP']; exact hokR, h2, h3⟩
  obtain ⟨C', hC', hD'⟩ := hP P hP' hokP'
  obtain ⟨c0, hc0⟩ := hD' D hD
  subst hP'
  obtain ⟨rx, hrx, c1x, hc1x, hxs⟩ := xsplit_ge P.toCutoffParams hν
  obtain ⟨ce, hce1, hce⟩ := epsTip_le_one_far hrx
  have hKd := P.Kδ_pos
  have hCb1 := P.one_le_Cbuf
  refine ⟨max (max (max c0 c1x) (max ce 2)) ((16 * P.Kδ) ^ 2 + 1), fun c hc d hd => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hc0', hcx⟩, ⟨hcce, hc2⟩⟩, hcd⟩ := hc
  have hc1 : 1 < c := by linarith
  have hcpos : 0 < c := by linarith
  have hδ0 := delta_pos P.toCutoffParams hc1
  have hδ4 := delta_lt_quarter P.toCutoffParams hcd
  obtain ⟨A, hA0, hA⟩ := combAmp_decay hrx hδ0 (by linarith)
  obtain ⟨-, htwo⟩ := hc0 c hc0' d hd
  have hT : c⁻¹ * Real.log c ≤ 1 := by
    have := Real.log_le_sub_one_of_pos hcpos
    rw [inv_mul_eq_div, div_le_one hcpos]; linarith
  have hT0 : 0 ≤ c⁻¹ * Real.log c := by
    have := Real.log_nonneg hc1.le; positivity
  set M : ℝ := 2 + √2 * (1 + P.Cbuf) + C' with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨2 * M * A, by positivity, fun x hx => ?_⟩
  have hxξ : xiStar + rx ≤ x := le_trans (hxs c hcx) hx
  have hxi : xiStar < x := by linarith
  have hca := combAmp_pos (δ := delta P.toCutoffParams c) hxi
  have hcad := hA x hxξ
  have heps0 := epsTip_nonneg (c := c) hxi hcpos
  have heps1 := hce c hcce x hxξ
  have hden : 0 < combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x) := by positivity
  have h2 := htwo x hx
  obtain ⟨hcm0, hcm1⟩ := coshm1II_facts P hc1 hxi hδ0 hδ4.le
  obtain ⟨-, hR2, -⟩ := Rdel_facts hxi hδ0 hδ4.le
  have hcm : coshm1II P c x ≤ √2 * (1 + P.Cbuf) := by
    refine hcm1.trans ?_
    have h1 : 1 + P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) ≤ 1 + P.Cbuf := by
      rw [Real.rpow_neg_one]; nlinarith only [hT, hCb1, hT0]
    have h0 : 0 ≤ 1 + P.Cbuf * (c ^ (-1 : ℝ) * Real.log c) := by
      rw [Real.rpow_neg_one]; positivity
    calc _ ≤ √2 * (1 + P.Cbuf * (c ^ (-1 : ℝ) * Real.log c)) := mul_le_mul_of_nonneg_right hR2 h0
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  set ratio : ℝ := uProf P c d x * Real.exp (c * Lfun x) /
    (combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x)) with hratio
  have hrb : |ratio| ≤ M := by
    have h3 := abs_le.mp h2
    have hcos := Real.abs_cos_le_one (2 * π * Mc P.toCutoffParams c x + π / 2)
    have hcc := abs_le.mp hcos
    have hCT : C' * c⁻¹ * Real.log c ≤ C' := by
      rw [mul_assoc]; nlinarith only [hT, hC']
    rw [abs_le]; constructor <;> nlinarith only [h3.1, h3.2, hcc.1, hcc.2, hcm0, hcm, hCT, hM]
  have hu : |uProf P c d x| * Real.exp (c * Lfun x) = |ratio| * (combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x)) := by
    rw [hratio, abs_div, abs_of_pos hden, div_mul_cancel₀ _ hden.ne', abs_mul, abs_of_pos (Real.exp_pos _)]
  have hE : Real.exp (-(c * Lfun x) - 2 * π * x) = Real.exp (-(c * Lfun x)) * Real.exp (-(2 * π * x)) := by
    rw [← Real.exp_add]; ring_nf
  have hmain : |uProf P c d x| * Real.exp (c * Lfun x) ≤ 2 * M * (A * Real.exp (-(2 * π * x))) := by
    rw [hu]
    have h1 : combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x) ≤ A * Real.exp (-(2 * π * x)) * 2 :=
      mul_le_mul hcad (by linarith) (by linarith) (by positivity)
    calc |ratio| * (combAmp (delta P.toCutoffParams c) x * (1 + epsTip c x))
        ≤ M * (A * Real.exp (-(2 * π * x)) * 2) := mul_le_mul hrb h1 hden.le hM0
      _ = _ := by ring
  have hpos := Real.exp_pos (c * Lfun x)
  have hinv : Real.exp (-(c * Lfun x)) * Real.exp (c * Lfun x) = 1 := by rw [← Real.exp_add]; simp
  rw [hE]
  calc |uProf P c d x| = |uProf P c d x| * Real.exp (c * Lfun x) * Real.exp (-(c * Lfun x)) := by
        rw [mul_assoc, mul_comm (Real.exp (c * Lfun x)), hinv, mul_one]
    _ ≤ 2 * M * (A * Real.exp (-(2 * π * x))) * Real.exp (-(c * Lfun x)) :=
        mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le
    _ = _ := by ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.e5tail_of_e6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e5tail_of_e6

/-- **`e5`** from `E1`, `E2`, `E6`. -/
theorem e5_of_e6 (h1 : E1) (h2 : E2) (h6 : E6) : E5 := e5 h1 h2 (e5tail_of_e6 h6)

/-- **A3** from `E1`, `E2`, `E6`. -/
theorem membership_of_e6 (h1 : E1) (h2 : E2) (h6 : E6) :
    UniformEst fun _ _ P c d => TestClass srcVir (c / 12) (upperTest srcVir (h0Vir P c d) c) :=
  membership_of_tail h1 h2 (e5tail_of_e6 h6)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.e5_of_e6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e5_of_e6

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.membership_of_e6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms membership_of_e6

/-- **A3 (class membership of the comb)**, from the proved packages `E1`, `E2`, `E6`. -/
theorem membership_final :
    UniformEst fun _ _ P c d => TestClass srcVir (c / 12) (upperTest srcVir (h0Vir P c d) c) :=
  membership_of_e6 UpperE1.e1 UpperE2.e2 UpperE6.e6

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperDesign.membership_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms membership_final

end FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
