module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Ray3
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Height
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidPoint
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Xsplit
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Summable
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Sigma
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1Tau

/-!
# FIVE-U package E1: the assembly (Lemma C11 (1), `cts:upper-design`)

`e1_of_hyps : E1TaperDeriv → E1MiddleBand → E1` assembles `E1` from the proved pieces
(`quantile_clauses`, `first_site_slope`, `ray_bounds`, `ray_third`, `sigmaHat_spacing`, `sigmaHat_site_error`, `taper_zeroth`,
`chi_sum`, `chi1_spec`, `heights_low`, `heights_high`, `eps_of_eta`, `summable_chiTilde`) and two explicit hypotheses, which are
exactly the parts of `E1` not yet proved in Lean:

* `E1TaperDeriv`: the first, second and third derivative clauses of the taper `χ̃` (the `j = 1, 2, 3` versions of
  `taper_zeroth`);
* `E1MiddleBand`: the pair heights `n_0 < k ≤ N_split` (the `CsubUp` bound near the tip, an `E0`/`E4` input).

Class: proved under the two explicit hypotheses.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- **Taper derivative clauses** (`E1`, ninth conjunct, orders `1, 2, 3`) over `D : OuterTipDatum`. -/
def E1TaperDerivOf (D : OuterTipDatum) : Prop :=
  ∀ P0 : CutoffParams, P0.ν0 ≤ kTip / 10 → ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) →
      0 ≤ deriv (chiTildeOf D P0 c) a ∧
      |deriv (chiTildeOf D P0 c) a / deriv (chiShOf D.toOuterStripDatum P0 c) a - 1| ≤
          C * (a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ)) ∧
      |deriv (deriv (chiTildeOf D P0 c)) a| ≤ C * deriv (chiTildeOf D P0 c) a / a ∧
      |deriv (deriv (deriv (chiTildeOf D P0 c))) a| ≤ C * deriv (chiTildeOf D P0 c) a / a ^ 2

/-- **Taper derivative clauses** (`E1`, ninth conjunct, orders `1, 2, 3`), uniformly in `P_0` with `ν_0 ≤ k_tip/10`.
Class: open (hypothesis). -/
def E1TaperDeriv : Prop :=
  ∀ P0 : CutoffParams, P0.ν0 ≤ kTip / 10 → ∃ C : ℝ, 0 < C ∧ ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (Nsplit P0 c : ℝ) →
      0 ≤ deriv (chiTilde P0 c) a ∧
      |deriv (chiTilde P0 c) a / deriv (chiSh P0 c) a - 1| ≤
          C * (a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ)) ∧
      |deriv (deriv (chiTilde P0 c)) a| ≤ C * deriv (chiTilde P0 c) a / a ∧
      |deriv (deriv (deriv (chiTilde P0 c))) a| ≤ C * deriv (chiTilde P0 c) a / a ^ 2

/-- **Middle-band heights** (`E1`, twelfth and thirteenth conjuncts for `n_0 < k ≤ N_split`) over `D : UpperDatum`. -/
def E1MiddleBandOf (D : UpperDatum) : Prop :=
  ∃ νM : ℝ, 0 < νM ∧ ∃ KminM : ℝ → ℝ, ∃ CIlinM : ℝ, ∃ n0minM : ℕ,
    ∀ P0 : CutoffParams, P0.ν0 ≤ νM → KminM P0.ν0 ≤ P0.Kδ → ∃ C : ℝ, 1 ≤ C ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → 2 * P.Cbuf + CIlinM ≤ P.CI → n0minM ≤ P.n0 →
        ∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, P.n0 < k → k ≤ Nsplit P0 c →
          0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ etaOf D P c k ^ 2 ≤ C * lam c * (k : ℝ) ^ (2 / 3 : ℝ)

/-- **Middle-band heights** (`E1`, twelfth and thirteenth conjuncts for `n_0 < k ≤ N_split`): the parameter range, the
constant `C` (before `P`, depending on the cutoff parameters only) and the threshold `c_1` (after `P`).  Class: open
(hypothesis). -/
def E1MiddleBand : Prop :=
  ∃ νM : ℝ, 0 < νM ∧ ∃ KminM : ℝ → ℝ, ∃ CIlinM : ℝ, ∃ n0minM : ℕ,
    ∀ P0 : CutoffParams, P0.ν0 ≤ νM → KminM P0.ν0 ≤ P0.Kδ → ∃ C : ℝ, 1 ≤ C ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → 2 * P.Cbuf + CIlinM ≤ P.CI → n0minM ≤ P.n0 →
        ∃ c1 : ℝ, ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, P.n0 < k → k ≤ Nsplit P0 c →
          0 < coshm1 P c k ∧ eta P c k < 1 / 4 ∧ eta P c k ^ 2 ≤ C * lam c * (k : ℝ) ^ (2 / 3 : ℝ)

/-- **`E1` over `D : UpperDatum`** (`cts:upper-design`, `ctu:tip-window`): site geometry, taper derivatives,
heights, physical widths, and comb-product summability parametrised by `D`. -/
def E1Of (D : UpperDatum) : Prop := UniformEst fun _ C P c d =>
  let P0 := P.toCutoffParams
  let N := Nsplit P0 c
  (∀ a : ℝ, 1 ≤ a →
      McOf D.toOuterStripDatum P0 c (chiShOf D.toOuterStripDatum P0 c a) = a - 1 / 4 ∧
      0 < deriv (deriv (McOf D.toOuterStripDatum P0 c)) (chiShOf D.toOuterStripDatum P0 c a) ∧
      C⁻¹ ≤ deriv (McOf D.toOuterStripDatum P0 c) (chiShOf D.toOuterStripDatum P0 c a) /
          (c * rhoU (chiShOf D.toOuterStripDatum P0 c a)) ∧
      deriv (McOf D.toOuterStripDatum P0 c) (chiShOf D.toOuterStripDatum P0 c a) /
          (c * rhoU (chiShOf D.toOuterStripDatum P0 c a)) ≤ C ∧
      1 / (deriv (McOf D.toOuterStripDatum P0 c) (chiShOf D.toOuterStripDatum P0 c a) *
          (chiShOf D.toOuterStripDatum P0 c a - xiStar)) ≤ C / a ∧
      |deriv (deriv (McOf D.toOuterStripDatum P0 c)) (chiShOf D.toOuterStripDatum P0 c a)| /
          deriv (McOf D.toOuterStripDatum P0 c) (chiShOf D.toOuterStripDatum P0 c a) ^ 2 ≤ C / a) ∧
  1 / deriv (McOf D.toOuterStripDatum P0 c) (chiShOf D.toOuterStripDatum P0 c 1) ≤ C * lam c ∧
  (∀ x : ℝ, xsplitOf D.toOuterTipDatum P0 c ≤ x →
      C⁻¹ * (c * (1 + x)) ≤ deriv (McOf D.toOuterStripDatum P0 c) x ∧
      deriv (McOf D.toOuterStripDatum P0 c) x ≤ C * (c * (1 + x)) ∧
      |deriv (deriv (McOf D.toOuterStripDatum P0 c)) x| ≤ C * c ∧
      |deriv (deriv (deriv (McOf D.toOuterStripDatum P0 c))) x| ≤ C * c / (1 + x)) ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ 4 * N →
      C⁻¹ * (k : ℝ) ^ (-(1 / 3) : ℝ) ≤
          sigmaHatOf D.toOuterTipDatum P0 c (chiShOf D.toOuterStripDatum P0 c ((k : ℝ) + 1)) -
            sigmaHatOf D.toOuterTipDatum P0 c (chiShOf D.toOuterStripDatum P0 c (k : ℝ)) ∧
      sigmaHatOf D.toOuterTipDatum P0 c (chiShOf D.toOuterStripDatum P0 c ((k : ℝ) + 1)) -
            sigmaHatOf D.toOuterTipDatum P0 c (chiShOf D.toOuterStripDatum P0 c (k : ℝ)) ≤
          C * (k : ℝ) ^ (-(1 / 3) : ℝ) ∧
      |sigmaHatOf D.toOuterTipDatum P0 c (chiShOf D.toOuterStripDatum P0 c (k : ℝ)) - airySitePhi (k : ℝ)| ≤
          C * c ^ (-(2 / 3) : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ)) ∧
  (∀ a : ℝ, 1 ≤ a → a ≤ 2 * N →
      |chiTildeOf D.toOuterTipDatum P0 c a - chiShOf D.toOuterStripDatum P0 c a| ≤
          C * lam c * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) ∧
      |deriv (chiTildeOf D.toOuterTipDatum P0 c) a / deriv (chiShOf D.toOuterStripDatum P0 c) a - 1| ≤
          C * (a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ)) ∧
      |deriv (deriv (chiTildeOf D.toOuterTipDatum P0 c)) a| ≤ C * deriv (chiTildeOf D.toOuterTipDatum P0 c) a / a ∧
      |deriv (deriv (deriv (chiTildeOf D.toOuterTipDatum P0 c))) a| ≤
          C * deriv (chiTildeOf D.toOuterTipDatum P0 c) a / a ^ 2) ∧
  |chi1Of D.toOuterTipDatum P0 c d - chiShOf D.toOuterStripDatum P0 c 1| +
      ∑ k ∈ Finset.Icc 2 (2 * N), |chiTildeOf D.toOuterTipDatum P0 c (k : ℝ) - chiShOf D.toOuterStripDatum P0 c (k : ℝ)| ≤
      C * lam c ∧
  xiStar < chi1Of D.toOuterTipDatum P0 c d ∧
      tauHatOf D.toOuterTipDatum P0 c (chi1Of D.toOuterTipDatum P0 c d) = lam c * (|airyZero 1| + d) / kappaComb ∧
  (∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 ∧ 0 ≤ epsPrimeOf D P c k ∧
      epsPrimeOf D P c k ≤ 1 / 8 ∧ epsPrimeOf D P c k ≤ C * lam c) ∧
  (∀ k : ℕ, P.n0 < k → k ≤ 2 * N → etaOf D P c k ^ 2 ≤ C * lam c * (k : ℝ) ^ (2 / 3 : ℝ)) ∧
  (∀ k : ℕ, 2 ≤ k → k ≤ P.n0 → etaOf D P c k ^ 2 ≤ lam c) ∧
  Summable (fun j : ℕ => Real.exp (-(π * chiTildeOf D.toOuterTipDatum P0 c ((j + 2 : ℕ) : ℝ))))

/-- `|d| ≤ D c^{-4/3} log c` forces `|d| ≤ 1/100` for large `c`. -/
lemma d_small (D : ℝ) : ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ c : ℝ, c0 ≤ c → ∀ d : ℝ,
    |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c → |d| ≤ 1 / 100 := by
  refine ⟨max 1 (300 * |D| + 1), le_max_left _ _, fun c hc d hd => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hc3 : 300 * |D| + 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hl := Real.log_le_rpow_div hc0.le (by norm_num : (0 : ℝ) < 1 / 3)
  have hl0 : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hp : c ^ (-(4 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = c⁻¹ := by
    rw [← Real.rpow_add hc0, show (-(4 / 3) : ℝ) + 1 / 3 = -1 by norm_num, Real.rpow_neg_one]
  have hp0 : 0 ≤ c ^ (-(4 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
  have h1 : D * c ^ (-(4 / 3) : ℝ) * Real.log c ≤ |D| * (c ^ (-(4 / 3) : ℝ) * (c ^ (1 / 3 : ℝ) / (1 / 3))) := by
    calc D * c ^ (-(4 / 3) : ℝ) * Real.log c ≤ |D| * c ^ (-(4 / 3) : ℝ) * Real.log c :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self D) hp0) hl0
      _ = |D| * (c ^ (-(4 / 3) : ℝ) * Real.log c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hp0) (abs_nonneg D)
  have h2 : |D| * (c ^ (-(4 / 3) : ℝ) * (c ^ (1 / 3 : ℝ) / (1 / 3))) = 3 * |D| / c := by
    rw [← mul_div_assoc, hp]
    field_simp
  have h3 : 3 * |D| / c ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hc0 (by norm_num)]
    nlinarith only [hc3, abs_nonneg D]
  linarith only [hd, h1, h2, h3]


/-- **`E1`, assembled over `D : UpperDatum`** (Lemma C11 (1), `ctu:tip-window`): `E1Of D` follows from the
parametrised pieces together with `E1TaperDerivOf D.toOuterTipDatum` and `E1MiddleBandOf D`. -/
theorem e1_of_hypsOf (D : UpperDatum) (hT : E1TaperDerivOf D.toOuterTipDatum) (hM : E1MiddleBandOf D) : E1Of D := by
  obtain ⟨νM, hνM, KminM, CIlinM, n0minM, hM⟩ := hM
  have hk := kTip_pos
  refine ⟨1, one_pos, fun rs hrs hrs1 => ?_⟩
  refine ⟨⟨min (kTip / 10) νM, KminM, CIlinM, n0minM⟩, lt_min (by positivity) hνM, fun P0 hP0 => ?_⟩
  obtain ⟨hν1, hK1⟩ := hP0
  have hν : P0.ν0 ≤ kTip / 10 := hν1.trans (min_le_left _ _)
  have hν' : P0.ν0 ≤ νM := hν1.trans (min_le_right _ _)
  -- the P0-level pieces
  obtain ⟨c1q, hc1q, hq⟩ := quantile_clausesOf D.toOuterStripDatum P0
  obtain ⟨C6, hC6, c1f, hc1f, hf⟩ := first_site_slopeOf D.toOuterStripDatum P0
  obtain ⟨rx, hrx, c1x, hc1x, hx⟩ := xsplit_geOf D.toOuterTipDatum P0 hν
  obtain ⟨C7, hC7, c17, hc17, h7⟩ := ray_boundsOf D.toOuterStripDatum P0 hrx
  obtain ⟨C8, hC8, c18, hc18, h8⟩ := ray_thirdOf D.toOuterStripDatum P0 hrx
  obtain ⟨c1sp, hc1sp, hsp⟩ := sigmaHatOf_spacing D.toOuterTipDatum P0
  obtain ⟨Cse, hCse, c1se, hc1se, hse⟩ := sigmaHatOf_site_error D.toOuterTipDatum P0
  obtain ⟨Ct, hCt, c1t, hc1t, ht⟩ := taperOf_zeroth D.toOuterTipDatum P0 hν
  obtain ⟨Cd, hCd, c1d, hc1d, hd⟩ := hT P0 hν
  obtain ⟨Cs, hCs, c1cs, hc1cs, hcs⟩ := chi_sumOf D.toOuterTipDatum P0 hν
  obtain ⟨c1c, hc1c, hch⟩ := chi1Of_spec D.toOuterTipDatum P0
  obtain ⟨c1sm, hc1sm, hsm⟩ := summable_chiTildeOf D.toOuterTipDatum P0 hν
  obtain ⟨Kr, hKr, hHigh⟩ := heights_highOf D
  obtain ⟨CM, hCM, hMP⟩ := hM P0 hν' hK1
  refine ⟨16 + C6 + C7 + C8 + Cse + Ct + Cd + Cs + Kr + CM + 12 + 10, by linarith, ?_⟩
  set C : ℝ := 16 + C6 + C7 + C8 + Cse + Ct + Cd + Cs + Kr + CM + 12 + 10 with hCdef
  have hC16 : 16 ≤ C := by linarith
  have hC12 : 12 ≤ C := by linarith
  have hC10 : 10 ≤ C := by linarith
  have hC0 : 0 < C := by linarith
  intro P hP hok Db hDb
  subst hP
  obtain ⟨⟨-, -⟩, hCI, hn0⟩ := hok
  obtain ⟨c1M, hM'⟩ := hMP P rfl hCI hn0
  obtain ⟨c1lo, hc1lo, hlo⟩ := heights_lowOf D P
  obtain ⟨c1hi, hc1hi, hhi⟩ := hHigh P
  obtain ⟨c1e, hc1e, heps⟩ := eps_of_etaOf D P
  obtain ⟨c1D, hc1D, hdD⟩ := d_small Db
  refine ⟨c1q + c1f + c1x + c17 + c18 + c1sp + c1se + c1t + c1d + c1cs + c1c + c1sm + |c1M| + c1lo + c1hi + c1e + c1D,
    fun c hc d hdd => ?_⟩
  have hM0 := abs_nonneg c1M
  have hM1 := le_abs_self c1M
  have hcq : c1q ≤ c := by linarith
  have hcf : c1f ≤ c := by linarith
  have hcx : c1x ≤ c := by linarith
  have hc7 : c17 ≤ c := by linarith
  have hc8 : c18 ≤ c := by linarith
  have hcsp : c1sp ≤ c := by linarith
  have hcse : c1se ≤ c := by linarith
  have hct : c1t ≤ c := by linarith
  have hcd : c1d ≤ c := by linarith
  have hccs : c1cs ≤ c := by linarith
  have hcc : c1c ≤ c := by linarith
  have hcsm : c1sm ≤ c := by linarith
  have hcM : c1M ≤ c := by linarith
  have hclo : c1lo ≤ c := by linarith
  have hchi : c1hi ≤ c := by linarith
  have hce : c1e ≤ c := by linarith
  have hcD : c1D ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hlam0 : 0 ≤ lam c := by unfold lam lambdaComb; positivity
  have hd100 := hdD c hcD d hdd
  dsimp only
  have hKey : ∀ k : ℕ, 2 ≤ k → 0 < coshm1Of D P c k ∧ etaOf D P c k < 1 / 4 := by
    intro k hk2
    by_cases h1 : k ≤ P.n0
    · exact ⟨(hlo c hclo k hk2 h1).1, (hlo c hclo k hk2 h1).2.1⟩
    · by_cases h2 : k ≤ Nsplit P.toCutoffParams c
      · exact ⟨(hM' c hcM k (not_le.mp h1) h2).1, (hM' c hcM k (not_le.mp h1) h2).2.1⟩
      · exact ⟨(hhi c hchi k (not_le.mp h2)).1, (hhi c hchi k (not_le.mp h2)).2.1⟩
  have hBig : ∀ k : ℕ, P.n0 < k → etaOf D P c k ^ 2 ≤ C * lam c * (k : ℝ) ^ (2 / 3 : ℝ) := by
    intro k hk
    have hp : 0 ≤ (k : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg k) _
    by_cases h2 : k ≤ Nsplit P.toCutoffParams c
    · exact (hM' c hcM k hk h2).2.2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hlam0) hp)
    · exact (hhi c hchi k (not_le.mp h2)).2.2.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hlam0) hp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq c hcq a ha
    have ha0 : 0 < a := by linarith
    refine ⟨h1, h2, ?_, h4.trans hC16, ?_, ?_⟩
    · exact (inv_anti₀ (by norm_num) hC16).trans h3
    · exact h5.trans (div_le_div_of_nonneg_right hC16 ha0.le)
    · exact h6.trans (div_le_div_of_nonneg_right hC16 ha0.le)
  · exact (hf c hcf).trans (mul_le_mul_of_nonneg_right (by linarith) hlam0)
  · intro x hxs
    have hxr : xiStar + rx ≤ x := (hx c hcx).trans hxs
    obtain ⟨b1, b2, b3⟩ := h7 c hc7 x hxr
    obtain ⟨-, b4⟩ := h8 c hc8 x hxr
    have hx0 : 0 < 1 + x := by have := xiStar_pos; linarith
    have hcx0 : 0 ≤ c * (1 + x) := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (inv_anti₀ (lt_of_lt_of_le one_pos hC7) (by linarith : C7 ≤ C)) hcx0).trans b1
    · exact b2.trans (mul_le_mul_of_nonneg_right (by linarith) hcx0)
    · exact b3.trans (mul_le_mul_of_nonneg_right (by linarith) hc0.le)
    · exact b4.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hc0.le) hx0.le)
  · intro k hk1 hk4
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    obtain ⟨s1, s2⟩ := hsp c hcsp k hk1
    obtain ⟨-, s3⟩ := hse c hcse (k : ℝ) hk1'
    have hp0 : 0 ≤ (k : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg k) _
    have hp1 : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hc0.le _
    have hp2 : 0 ≤ (k : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg k) _
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hC12) hp0).trans s1
    · exact s2.trans (mul_le_mul_of_nonneg_right hC12 hp0)
    · exact s3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp1) hp2)
  · intro a ha ha2
    have ha0 : 0 < a := by linarith
    obtain ⟨d0, d1, d2, d3⟩ := hd c hcd a ha ha2
    have t0 := ht c hct a ha ha2
    have hS : 0 ≤ a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) := by positivity
    have hS' : 0 ≤ a ^ (-2 : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(4 / 3) : ℝ) := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact t0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hlam0) hS)
    · exact d1.trans (mul_le_mul_of_nonneg_right (by linarith) hS')
    · exact d2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) d0) ha0.le)
    · exact d3.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) d0) (by positivity))
  · exact (hcs c hccs d hd100).trans (mul_le_mul_of_nonneg_right (by linarith) hlam0)
  · exact (hch c hcc d hd100).1
  · exact (hch c hcc d hd100).2
  · intro k hk2
    have hk1 : 1 ≤ k := by omega
    obtain ⟨hk3, hk4⟩ := hKey k hk2
    obtain ⟨e1, e2, e3⟩ := heps c hce k hk1 hk4.le
    exact ⟨hk3, hk4, e1, e2, e3.trans (mul_le_mul_of_nonneg_right (by linarith) hlam0)⟩
  · intro k hk _
    exact hBig k hk
  · intro k hk2 hkn
    exact (hlo c hclo k hk2 hkn).2.2
  · exact hsm c hcsm

/-- Bridge: `E1Of virasoroUpperDatum` implies `E1` (with `P0.ν0 ≤ kTip / 10` enforced in the range). -/
theorem e1_of_virasoro (h : E1Of virasoroUpperDatum) : E1 := by
  obtain ⟨r0, hr0, hE⟩ := h
  have hkt := kTip_pos
  refine ⟨r0, hr0, fun rs hrs hrs0 => ?_⟩
  obtain ⟨R, hRν, hRP⟩ := hE rs hrs hrs0
  refine ⟨⟨min (kTip / 10) R.ν0max, R.Kmin, R.CIlin, R.n0min⟩, lt_min (by positivity) hRν, fun P0 hP0 => ?_⟩
  have hν : P0.ν0 ≤ kTip / 10 := hP0.1.trans (min_le_left _ _)
  have hP0' : R.ok0 P0 := ⟨hP0.1.trans (min_le_right _ _), hP0.2⟩
  obtain ⟨C, hC, hP⟩ := hRP P0 hP0'
  obtain ⟨c1m, hc1m, hm⟩ := mid_point P0 hν
  refine ⟨C, hC, fun P hPP hok Db hDb => ?_⟩
  subst hPP
  obtain ⟨c0, hc0⟩ := hP P rfl ⟨hP0', hok.2.1, hok.2.2⟩ Db hDb
  refine ⟨max (max c0 c1m) (max (2 / P.ν0 + 1) 1), fun c hc d hdd => ?_⟩
  have hc_c0 : c0 ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc
  have hc_cm : c1m ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have hc_ν : 2 / P.ν0 + 1 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc_1 : 1 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hcpos : 0 < c := by linarith
  have hN1 : (1 / 2 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by
    have h2ν : 2 / P.toCutoffParams.ν0 ≤ c := by
      have : 2 / P.toCutoffParams.ν0 + 1 ≤ c := hc_ν
      linarith
    have := (nsplit_ge P.toCutoffParams h2ν).1
    linarith
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hc0 c hc_c0 d hdd
  have hchiSh_eq : chiShOf virasoroOuterStripDatum P.toCutoffParams c = chiSh P.toCutoffParams c := rfl
  have hchi_eq : ∀ a : ℝ, (1 / 2 : ℝ) ≤ a →
      chiTildeOf virasoroOuterTipDatum P.toCutoffParams c a = chiTilde P.toCutoffParams c a := fun a ha =>
    chiTildeOf_virasoro P.toCutoffParams c a (chiSh_spec_half P.toCutoffParams hcpos ha).1.le
  have hxsp_eq : xsplitOf virasoroOuterTipDatum P.toCutoffParams c = xsplit P.toCutoffParams c :=
    xsplitOf_virasoro P.toCutoffParams c (chiSh_spec_half P.toCutoffParams hcpos hN1).1.le
  have hcoshm1_eq : ∀ k : ℕ, 2 ≤ k → coshm1Of virasoroUpperDatum P c k = coshm1 P c k := by
    intro k hk2
    by_cases h1 : k ≤ P.n0
    · exact coshm1Of_virasoro_low P c h1
    · by_cases h2 : k ≤ Nsplit P.toCutoffParams c
      · have hk1 : (1 / 2 : ℝ) ≤ (k : ℝ) := by
          have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
          linarith
        exact coshm1Of_virasoro_mid P c (chiSh_spec_half P.toCutoffParams hcpos hk1).1.le
          (hm c hc_cm k hk2 h2).1.le
      · exact coshm1Of_virasoro_high P c h1 h2
  have heta_eq : ∀ k : ℕ, 2 ≤ k → etaOf virasoroUpperDatum P c k = eta P c k := fun k hk2 => by
    unfold etaOf eta; rw [hcoshm1_eq k hk2]
  have heps_eq : ∀ k : ℕ, 2 ≤ k → epsPrimeOf virasoroUpperDatum P c k = epsPrime P c k := fun k hk2 => by
    unfold epsPrimeOf epsPrime; rw [heta_eq k hk2]; rfl
  refine ⟨c1, c2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact c3 x (by rwa [virasoroUpperDatum_toOuterTipDatum, hxsp_eq])
  · intro k hk1 hk4
    have hk1' : (1 / 2 : ℝ) ≤ (k : ℝ) := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    have hs1 := sigmaHatOf_virasoro P.toCutoffParams c (chiSh_spec_half P.toCutoffParams hcpos hk1').1.le
    have hs2 := sigmaHatOf_virasoro P.toCutoffParams c (chiSh_spec_half P.toCutoffParams hcpos (by linarith : (1 / 2 : ℝ) ≤ (k : ℝ) + 1)).1.le
    have hk' := c4 k hk1 hk4
    rw [virasoroUpperDatum_toOuterStripDatum, virasoroUpperDatum_toOuterTipDatum] at hk'
    simpa only [hchiSh_eq, hs1, hs2] using hk'
  · intro a ha ha2
    have hev : chiTildeOf virasoroOuterTipDatum P.toCutoffParams c =ᶠ[𝓝 a] chiTilde P.toCutoffParams c := by
      filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < a by linarith)] with y hy
      exact hchi_eq y hy.le
    have hd1 : deriv (chiTildeOf virasoroOuterTipDatum P.toCutoffParams c) a =
        deriv (chiTilde P.toCutoffParams c) a := hev.deriv_eq
    have hd2 : deriv (deriv (chiTildeOf virasoroOuterTipDatum P.toCutoffParams c)) a =
        deriv (deriv (chiTilde P.toCutoffParams c)) a := hev.deriv.deriv_eq
    have hd3 : deriv (deriv (deriv (chiTildeOf virasoroOuterTipDatum P.toCutoffParams c))) a =
        deriv (deriv (deriv (chiTilde P.toCutoffParams c))) a := hev.deriv.deriv.deriv_eq
    have ha' := c5 a ha ha2
    rw [virasoroUpperDatum_toOuterStripDatum, virasoroUpperDatum_toOuterTipDatum] at ha'
    simpa only [hchi_eq a (by linarith), hchiSh_eq, hd1, hd2, hd3] using ha'
  · rw [virasoroUpperDatum_toOuterStripDatum, virasoroUpperDatum_toOuterTipDatum,
      chi1Of_virasoro, hchiSh_eq] at c6
    have hsum : ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
        |chiTildeOf virasoroOuterTipDatum P.toCutoffParams c (k : ℝ) - chiSh P.toCutoffParams c (k : ℝ)| =
      ∑ k ∈ Finset.Icc 2 (2 * Nsplit P.toCutoffParams c),
        |chiTilde P.toCutoffParams c (k : ℝ) - chiSh P.toCutoffParams c (k : ℝ)| := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk2 : (1 / 2 : ℝ) ≤ (k : ℝ) := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        linarith
      rw [hchi_eq (k : ℝ) hk2]
    simpa only [hsum] using c6
  · rwa [virasoroUpperDatum_toOuterTipDatum, chi1Of_virasoro] at c7
  · rw [virasoroUpperDatum_toOuterTipDatum, chi1Of_virasoro] at c7 c8
    rwa [tauHatOf_virasoro P.toCutoffParams c c7.le] at c8
  · intro k hk2
    have h := c9 k hk2
    rwa [hcoshm1_eq k hk2, heta_eq k hk2, heps_eq k hk2] at h
  · intro k hk hk2N
    have hk2 : 2 ≤ k := by have := P.two_le_n0; omega
    have h := c10 k hk hk2N
    rwa [heta_eq k hk2] at h
  · intro k hk2 hkn
    have h := c11 k hk2 hkn
    rwa [heta_eq k hk2] at h
  · rw [virasoroUpperDatum_toOuterTipDatum] at c12
    refine c12.congr fun j => ?_
    have hj : (1 / 2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j + 2 by omega)
      linarith
    rw [hchi_eq _ hj]

/-- **`E1`, assembled** (Lemma C11 (1)): `E1` follows from the proved pieces and the two explicit hypotheses
`E1TaperDeriv` (taper derivative clauses) and `E1MiddleBand` (heights for `n_0 < k ≤ N_split`), re-derived
from `e1_of_hypsOf virasoroUpperDatum`.
Class: proved under explicit hypotheses. -/
theorem e1_of_hyps (hT : E1TaperDeriv) (hM : E1MiddleBand) : E1 := by
  refine e1_of_virasoro (e1_of_hypsOf virasoroUpperDatum ?_ ?_)
  · intro P0 hν
    obtain ⟨C, hC, c1, hc1, h⟩ := hT P0 hν
    refine ⟨C, hC, max c1 1, hc1.trans (le_max_left _ _), fun c hc a ha haN => ?_⟩
    have hcpos : 0 < c := by have := (le_max_right c1 1).trans hc; linarith
    have hev : chiTildeOf virasoroOuterTipDatum P0 c =ᶠ[𝓝 a] chiTilde P0 c := by
      filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < a by linarith)] with y hy
      exact chiTildeOf_virasoro P0 c y (chiSh_spec_half P0 hcpos hy.le).1.le
    rw [virasoroUpperDatum_toOuterTipDatum, hev.deriv_eq, hev.deriv.deriv_eq, hev.deriv.deriv.deriv_eq]
    exact h c ((le_max_left _ _).trans hc) a ha haN
  · obtain ⟨νM, hνM, KminM, CIlinM, n0minM, hM⟩ := hM
    have hkt := kTip_pos
    refine ⟨min νM (kTip / 10), lt_min hνM (by positivity), KminM, CIlinM, n0minM, fun P0 hν0 hK0 => ?_⟩
    obtain ⟨C, hC, hMP⟩ := hM P0 (hν0.trans (min_le_left _ _)) hK0
    obtain ⟨c1m, hc1m, hm⟩ := mid_point P0 (hν0.trans (min_le_right _ _))
    refine ⟨C, hC, fun P hPP hCI hn0 => ?_⟩
    subst hPP
    obtain ⟨c1, hc1⟩ := hMP P rfl hCI hn0
    refine ⟨max c1 (max c1m 1), fun c hc k hk hkN => ?_⟩
    have hcpos : 0 < c := by have := ((le_max_right c1m 1).trans (le_max_right c1 _)).trans hc; linarith
    have hk2 : 2 ≤ k := by have := P.two_le_n0; omega
    have hk1 : (1 / 2 : ℝ) ≤ (k : ℝ) := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have hsh := (chiSh_spec_half P.toCutoffParams hcpos hk1).1.le
    have hct := (hm c (((le_max_left c1m 1).trans (le_max_right c1 _)).trans hc) k hk2 hkN).1.le
    rw [coshm1Of_virasoro_mid P c hsh hct, etaOf_virasoro_mid P c hsh hct]
    exact hc1 c ((le_max_left _ _).trans hc) k hk hkN

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.e1_of_hypsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e1_of_hypsOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.e1_of_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms e1_of_hyps

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
