module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailCov
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailSum
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauTailKernel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceTau

/-!
# FIVE-U package E7, part 97: `pieceTauTail` as the series of the far-pair terms (`TauTailReg`)

`gterm P c m x = log Q_k(x) - 2 realLogT x χ_k + 2 cellRK (realLogT x) χ̃ k`, `k = 2N + 1 + m` (the pair detuning plus twice the midpoint
defect of the cell `k`).  `pieceTauTail_hasSum`: if `(gterm · x)` is summable, then `pieceTauTail P c d x = Σ_m gterm m x`
(`logPairTail_hasSum`, `tail_integral_eq`, `tail_integrable`).  Class: proved.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real Interval

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE2 FormalResearch.ModularBootstrap.Upper.Comb

/-- The `m`-th far-pair term (`k = 2N + 1 + m`). -/
noncomputable def gterm (P : UpperParams) (c : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  Real.log (pairQ P c (2 * Nsplit P.toCutoffParams c + 1 + m) x) -
      2 * realLogT x (chiTilde P.toCutoffParams c ((2 * Nsplit P.toCutoffParams c + 1 + m : ℕ) : ℝ)) +
    2 * cellRK (realLogT x) (chiTilde P.toCutoffParams c) ((2 * Nsplit P.toCutoffParams c + 1 + m : ℕ) : ℝ)

lemma chiTilde_of_gt (P : CutoffParams) (c : ℝ) {a : ℝ} (ha : 2 * (Nsplit P c : ℝ) < a) :
    chiTilde P c a = chiSh P c a := by
  unfold chiTilde
  rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr ha))]

theorem pieceTauTail_hasSum (P : UpperParams) {r : ℝ} (hr : 0 < r) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d x : ℝ,
    1 ≤ Nsplit P.toCutoffParams c → 0 < x →
    x < pieceYc P.toCutoffParams c → xiStar + r ≤ pieceYc P.toCutoffParams c →
    (∀ k : ℕ, 2 * Nsplit P.toCutoffParams c + 1 ≤ k → 0 < epsPrime P c k) →
    (∀ k : ℕ, 2 ≤ k → epsPrime P c k ≤ 1 / 8) →
    Summable (fun m : ℕ => gterm P c m x) →
    HasSum (fun m : ℕ => gterm P c m x) (pieceTauTail P c d x) := by
  obtain ⟨c1, hc1, hint⟩ := tail_integrable P.toCutoffParams hr
  obtain ⟨c2, hc2, heq⟩ := tail_integral_eq P.toCutoffParams
  refine ⟨max c1 c2, le_trans hc1 (le_max_left _ _), fun c hc d x hN hx hxY hYr h0 h8 hgs => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hcc2 : c2 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [le_trans (by norm_num : (0 : ℝ) ≤ 1) hc1]
  set N : ℕ := Nsplit P.toCutoffParams c with hNdef
  set a0 : ℝ := 2 * (N : ℝ) + 1 / 2 with ha0
  have ha01 : 1 ≤ a0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [ha0]; linarith
  have hYdef : pieceYc P.toCutoffParams c = chiSh P.toCutoffParams c a0 := rfl
  rw [hYdef] at hxY hYr
  -- the cell integrals
  set I : ℕ → ℝ := fun m => ∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiSh P.toCutoffParams c t) with hI
  have hQ : HasSum (fun m : ℕ => Real.log (pairQ P c (2 * N + 1 + m) x)) (Real.log (pairTail P c (2 * N - 1) x)) := by
    have this := logPairTail_hasSum P hc0 (2 * N - 1) (fun k hk => h0 k (by omega)) h8 x
    have e : ∀ j : ℕ, j + (2 * N - 1) + 2 = 2 * N + 1 + j := fun j => by omega
    simp only [e] at this
    exact this
  have hrel : ∀ m : ℕ, gterm P c m x = Real.log (pairQ P c (2 * N + 1 + m) x) - 2 * I m := by
    intro m
    have hk : (((2 * N + 1 + m : ℕ)) : ℝ) = 2 * (N : ℝ) + 1 + m := by push_cast; ring
    have hcell : ∫ t in ((((2 * N + 1 + m : ℕ)) : ℝ) - 1 / 2)..((((2 * N + 1 + m : ℕ)) : ℝ) + 1 / 2),
        realLogT x (chiTilde P.toCutoffParams c t) = I m := by
      have e1 : ((((2 * N + 1 + m : ℕ)) : ℝ) - 1 / 2) = a0 + m := by rw [hk, ha0]; ring
      have e2 : ((((2 * N + 1 + m : ℕ)) : ℝ) + 1 / 2) = a0 + m + 1 := by rw [hk, ha0]; ring
      rw [e1, e2]
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [uIcc_of_le (by linarith)] at ht
      have : 2 * (N : ℝ) < t := by
        have := ht.1; have hm : (0 : ℝ) ≤ m := m.cast_nonneg
        rw [ha0] at this; linarith
      simp only [chiTilde_of_gt P.toCutoffParams c this]
    unfold gterm cellRK
    rw [hcell]
    ring
  have hIsum : Summable I := by
    have := (hQ.summable.sub hgs).mul_left (1 / 2)
    refine this.congr (fun m => ?_)
    rw [hrel m]; ring
  have hcont : ContinuousOn (realLogT x) (Ici (chiSh P.toCutoffParams c a0)) := fun y hy =>
    (realLogT_continuousAt hx (by linarith [xiStar_pos, hy.out, hYr]) (ne_of_gt (lt_of_lt_of_le hxY hy.out))).continuousWithinAt
  have hint' := hint c hcc1 a0 ha01 x hx hxY hYr hIsum
  have heq' := heq c hcc2 a0 ha01 (realLogT x) hcont hint' hIsum
  have hv : pieceTauTail P c d x = Real.log (pairTail P c (2 * N - 1) x) - 2 * ∑' m, I m := by
    unfold pieceTauTail pieceYc
    rw [heq']
    ring
  rw [hv]
  have := hQ.sub (hIsum.hasSum.mul_left 2)
  have h2 : (fun m : ℕ => gterm P c m x) = fun m => Real.log (pairQ P c (2 * N + 1 + m) x) - 2 * I m := funext hrel
  rw [h2]
  exact this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceTauTail_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceTauTail_hasSum

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

lemma chiTilde_of_gtOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) {a : ℝ} (ha : 2 * (Nsplit P c : ℝ) < a) :
    chiTildeOf D P c a = chiShOf D.toOuterStripDatum P c a := by
  unfold chiTildeOf
  rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr ha))]




/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The `m`-th far-pair term (`k = 2N + 1 + m`). -/
noncomputable def gtermOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  Real.log (pairQOf D P c (2 * Nsplit P.toCutoffParams c + 1 + m) x) -
      2 * realLogT x (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((2 * Nsplit P.toCutoffParams c + 1 + m : ℕ) : ℝ)) +
    2 * cellRK (realLogT x) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c) ((2 * Nsplit P.toCutoffParams c + 1 + m : ℕ) : ℝ)


theorem pieceTauTail_hasSumOf (D : UpperDatum) (P : UpperParams) {r : ℝ} (hr : 0 < r) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d x : ℝ,
    1 ≤ Nsplit P.toCutoffParams c → 0 < x →
    x < pieceYcOf D.toOuterTipDatum P.toCutoffParams c → xiStar + r ≤ pieceYcOf D.toOuterTipDatum P.toCutoffParams c →
    (∀ k : ℕ, 2 * Nsplit P.toCutoffParams c + 1 ≤ k → 0 < epsPrimeOf D P c k) →
    (∀ k : ℕ, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8) →
    Summable (fun m : ℕ => gtermOf D P c m x) →
    HasSum (fun m : ℕ => gtermOf D P c m x) (pieceTauTailOf D P c d x) := by
  obtain ⟨c1, hc1, hint⟩ := tail_integrableOf D.toOuterTipDatum P.toCutoffParams hr
  obtain ⟨c2, hc2, heq⟩ := tail_integral_eqOf D.toOuterTipDatum P.toCutoffParams
  refine ⟨max c1 c2, le_trans hc1 (le_max_left _ _), fun c hc d x hN hx hxY hYr h0 h8 hgs => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hcc2 : c2 ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith [le_trans (by norm_num : (0 : ℝ) ≤ 1) hc1]
  set N : ℕ := Nsplit P.toCutoffParams c with hNdef
  set a0 : ℝ := 2 * (N : ℝ) + 1 / 2 with ha0
  have ha01 : 1 ≤ a0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [ha0]; linarith
  have hYdef : pieceYcOf D.toOuterTipDatum P.toCutoffParams c = chiShOf D.toOuterStripDatum P.toCutoffParams c a0 := rfl
  rw [hYdef] at hxY hYr
  -- the cell integrals
  set I : ℕ → ℝ := fun m => ∫ t in (a0 + m)..(a0 + m + 1), realLogT x (chiShOf D.toOuterStripDatum P.toCutoffParams c t) with hI
  have hQ : HasSum (fun m : ℕ => Real.log (pairQOf D P c (2 * N + 1 + m) x)) (Real.log (pairTailOf D P c (2 * N - 1) x)) := by
    have this := logPairTail_hasSumOf D P hc0 (2 * N - 1) (fun k hk => h0 k (by omega)) h8 x
    have e : ∀ j : ℕ, j + (2 * N - 1) + 2 = 2 * N + 1 + j := fun j => by omega
    simp only [e] at this
    exact this
  have hrel : ∀ m : ℕ, gtermOf D P c m x = Real.log (pairQOf D P c (2 * N + 1 + m) x) - 2 * I m := by
    intro m
    have hk : (((2 * N + 1 + m : ℕ)) : ℝ) = 2 * (N : ℝ) + 1 + m := by push_cast; ring
    have hcell : ∫ t in ((((2 * N + 1 + m : ℕ)) : ℝ) - 1 / 2)..((((2 * N + 1 + m : ℕ)) : ℝ) + 1 / 2),
        realLogT x (chiTildeOf D.toOuterTipDatum P.toCutoffParams c t) = I m := by
      have e1 : ((((2 * N + 1 + m : ℕ)) : ℝ) - 1 / 2) = a0 + m := by rw [hk, ha0]; ring
      have e2 : ((((2 * N + 1 + m : ℕ)) : ℝ) + 1 / 2) = a0 + m + 1 := by rw [hk, ha0]; ring
      rw [e1, e2]
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [uIcc_of_le (by linarith)] at ht
      have : 2 * (N : ℝ) < t := by
        have := ht.1; have hm : (0 : ℝ) ≤ m := m.cast_nonneg
        rw [ha0] at this; linarith
      simp only [chiTilde_of_gtOf D.toOuterTipDatum P.toCutoffParams c this]
    unfold gtermOf cellRK
    rw [hcell]
    ring
  have hIsum : Summable I := by
    have := (hQ.summable.sub hgs).mul_left (1 / 2)
    refine this.congr (fun m => ?_)
    rw [hrel m]; ring
  have hcont : ContinuousOn (realLogT x) (Ici (chiShOf D.toOuterStripDatum P.toCutoffParams c a0)) := fun y hy =>
    (realLogT_continuousAt hx (by linarith [xiStar_pos, hy.out, hYr]) (ne_of_gt (lt_of_lt_of_le hxY hy.out))).continuousWithinAt
  have hint' := hint c hcc1 a0 ha01 x hx hxY hYr hIsum
  have heq' := heq c hcc2 a0 ha01 (realLogT x) hcont hint' hIsum
  have hv : pieceTauTailOf D P c d x = Real.log (pairTailOf D P c (2 * N - 1) x) - 2 * ∑' m, I m := by
    unfold pieceTauTailOf pieceYcOf
    rw [heq']
    ring
  rw [hv]
  have := hQ.sub (hIsum.hasSum.mul_left 2)
  have h2 : (fun m : ℕ => gtermOf D P c m x) = fun m => Real.log (pairQOf D P c (2 * N + 1 + m) x) - 2 * I m := funext hrel
  rw [h2]
  exact this


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceTauTail_hasSumOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceTauTail_hasSumOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
