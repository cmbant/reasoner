module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA1
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE4Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Final

/-!
# FIVE-U assembly A1, final: `c12_regionII_vir` from the proved packages `e3_final` and `UpperE6.e6`

`c12_regionII_vir`: the shell form of the `c12_regionII` field of `UpperMainInputs` for the concrete comb `h0Vir P`
(`I.h0 = h0Vir P`, `I.xs = xsplit P.toCutoffParams`), with no hypotheses.  The field itself is its instance at the
`P` chosen by the assembly (`C_buf ≥ C_b`, then `C_I`, `n_0` by A4).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA1
open OuterStrip UpperDesign UpperE1

/-- **A1, unconditional over any `D : UpperDatum`** (Lemma C12 (2), `cts:regionII-floor`, `ctu:upper-transfer`):
`UpperE3.e3Of D` and `UpperE6.e6Of D` give Region-II positivity `g ≥ 0` on `x ≥ x_split^{(D)}` for every `P` in the
range with `C_buf ≥ C_b = 4(C_1 + C_2) + 1`. -/
theorem c12_regionIIOf (D : UpperDatum) :
    ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∃ Cb : ℝ, 1 ≤ Cb ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → Cb ≤ P.Cbuf →
        ∀ D_ : ℝ, 0 < D_ → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D_ * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ t : ℝ, c / 3 * xsplitOf D.toOuterTipDatum P0 c ^ 2 ≤ t →
              0 ≤ upperTest (srcOf D) (h0Of D P c d) c t :=
  a1_regionIIOf D (UpperE3.e3Of D) (UpperE6.e6Of D)

/-- **A1, unconditional (Virasoro):** re-derived as an instance of `c12_regionIIOf virasoroUpperDatum`
(Lemma C12 (2), `cts:regionII-floor`). -/
theorem c12_regionII_vir :
    ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∃ Cb : ℝ, 1 ≤ Cb ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → Cb ≤ P.Cbuf →
        ∀ D : ℝ, 0 < D → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ t : ℝ, c / 3 * xsplit P0 c ^ 2 ≤ t → 0 ≤ upperTest srcVir (h0Vir P c d) c t := by
  obtain ⟨R, hR, hP0⟩ := c12_regionIIOf virasoroUpperDatum
  have hkt := kTip_pos
  refine ⟨⟨min (kTip / 10) R.ν0max, R.Kmin, R.CIlin, R.n0min⟩, lt_min (by positivity) hR, fun P0 hP0' => ?_⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0'.1.trans (min_le_left _ _)
  have hR0 : R.ok0 P0 := ⟨hP0'.1.trans (min_le_right _ _), hP0'.2⟩
  obtain ⟨Cb, hCb, hP⟩ := hP0 P0 hR0
  obtain ⟨c1m, _, hm⟩ := mid_point P0 hν
  refine ⟨Cb, hCb, fun P hPP hok hCbuf D hD => ?_⟩
  subst hPP
  obtain ⟨cmin, hcmin⟩ := hP P rfl ⟨hR0, hok.2.1, hok.2.2⟩ hCbuf D hD
  refine ⟨max (max cmin c1m) 1, fun c hc d hd t ht => ?_⟩
  have hc_min : cmin ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_cm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hcpos : 0 < c := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hc)
  have hsh : ∀ j : ℕ, xiStar ≤ chiSh P.toCutoffParams c ((j + 2 : ℕ) : ℝ) := fun j =>
    (chiSh_spec_half P.toCutoffParams (a := ((j + 2 : ℕ) : ℝ)) hcpos
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).1.le
  have hct : ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P.toCutoffParams c →
      xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) := fun k hk2 hkN =>
    (hm c hc_cm k hk2 hkN).1.le
  have hxs := UpperE6.xsplitOf_virasoro_pos P.toCutoffParams hcpos
  have ht' : c / 3 * xsplitOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c ^ 2 ≤ t := by
    rwa [virasoroUpperDatum_toOuterTipDatum, hxs]
  have hres := hcmin c hc_min d hd t ht'
  rwa [srcOf_virasoro, h0Of_virasoro P c d hsh hct] at hres

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA1.c12_regionIIOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c12_regionIIOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA1.c12_regionII_vir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms c12_regionII_vir

end FormalResearch.ModularBootstrap.FiveTerm.UpperA1
