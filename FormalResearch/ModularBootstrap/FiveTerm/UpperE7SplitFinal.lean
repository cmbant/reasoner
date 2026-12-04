module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Split
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7SplitWin

/-!
# FIVE-U package E7, part 16: the exact log splitting of the window `E` (E7.5)

`ewin_split`: for `K` pairs split off and a non-node window point `x`,

`E(x) = ∑_{k=2}^{K+1} Ξ_k(x) + E_smK(x)`,

where `Ξ_k = log Q_k - log((σ̂ - σ̂_k)^2 + ε̂_k^2) - 2𝒦(x, χ̃_k)` (`XiPair`) compares the comb pair `k` with the window pair `k`
in the chart `σ̂`, and the remainder is the explicit `EsmK`: the continuum potential `-Θ`, the lobe/tip terms, `log T_red`,
the positive comb tail, the constants, the Hadamard `Ai²` part `-2 log Ai(u) + 2 log(u - a_1) + 2∑ log(u - a_k)`, `2∑𝒦(x, χ̃_k)`,
the positive window tail and the tip exponent.  The terms `log((σ̂ - σ̂_k)^2 + ε̂_k^2)` cancel exactly.  The bounds
(B1)-(B3) reduce to bounds on `∑ Ξ_k` (E7.7, E7.8) and on `EsmK` (E7.6).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.Special
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The chart site `σ̂_k = σ̂(χ̃_k)`. -/
noncomputable def sHat (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ :=
  sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (k : ℝ))

/-- The chart width `ε̂_k = σ̂'(χ̃_k) ε'_k`. -/
noncomputable def epsHat (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ :=
  deriv (sigmaHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) * epsPrime P c k

/-- The pair defect `Ξ_k(x) = log Q_k(x) - log((σ̂(x) - σ̂_k)^2 + ε̂_k^2) - 2𝒦(x, χ̃_k)`. -/
noncomputable def XiPair (P : UpperParams) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.log (pairQ P c k x) - Real.log ((sigmaHat P.toCutoffParams c x - sHat P c k) ^ 2 + epsHat P c k ^ 2) -
    2 * langerK x (chiTilde P.toCutoffParams c (k : ℝ))

/-- The smooth remainder of the splitting (everything but the pair defects). -/
noncomputable def EsmK (P : UpperParams) (c d : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  -thetaPot P.toCutoffParams c x + lobeTerm P.toCutoffParams c x + Real.log (Tred P.toCutoffParams c d x) +
    Real.log (pairTail P c K x) - Real.log ((2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ)) + 3 / 2 * Ks x -
    Real.log (4 * π * Real.sqrt kappaComb) - 2 * ((K : ℝ) + 1) * Real.log kappaComb -
    (2 * Real.log (airyAi (-(kappaComb * sigmaHat P.toCutoffParams c x))) -
      2 * Real.log (-(kappaComb * sigmaHat P.toCutoffParams c x) - airyZero 1) -
      ∑ j ∈ Finset.range K, 2 * Real.log (-(kappaComb * sigmaHat P.toCutoffParams c x) - airyZero (j + 2)) +
      Real.log (wTail P c K (-(kappaComb * sigmaHat P.toCutoffParams c x)))) +
    2 * ∑ j ∈ Finset.range K, langerK x (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) - tipE7 c x

/-- **E7.5: exact log splitting of `E`.** -/
theorem ewin_split (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (h0 : ∀ k, 2 ≤ k → 0 < epsPrime P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) (hδ0 : 0 < delta P.toCutoffParams c)
    (hδ1 : delta P.toCutoffParams c < 1 / 4) {x : ℝ} (hx : 0 < x) (K : ℕ)
    (hT : 0 < Tred P.toCutoffParams c d x)
    (hS : 0 < Sred P c d (-(kappaComb * sigmaHat P.toCutoffParams c x)))
    (hsite : ∀ k : ℕ, 2 ≤ k → k ≤ K + 1 → uSite P.toCutoffParams c k = -(kappaComb * sHat P c k))
    (hK2N : K + 1 ≤ 2 * Nsplit P.toCutoffParams c)
    (hz : ∀ n : ℕ, 1 ≤ n → -(kappaComb * sigmaHat P.toCutoffParams c x) ≠ airyZero n)
    (hu1 : -(kappaComb * sigmaHat P.toCutoffParams c x) ≠ airyZero 1 - d)
    (hpos : ∀ k : ℕ, 1 < k →
      0 < (-(kappaComb * sigmaHat P.toCutoffParams c x) - uSite P.toCutoffParams c k) ^ 2 + epsU P c k ^ 2)
    (hSid : wReal P c d (-(kappaComb * sigmaHat P.toCutoffParams c x)) =
      -(-(kappaComb * sigmaHat P.toCutoffParams c x) - (airyZero 1 - d)) *
        Sred P c d (-(kappaComb * sigmaHat P.toCutoffParams c x))) :
    Ewin P c d x = (∑ j ∈ Finset.range K, XiPair P c (j + 2) x) + EsmK P c d K x := by
  set u : ℝ := -(kappaComb * sigmaHat P.toCutoffParams c x) with hu
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hpot := ewin_potential P hc d h0 h8 hδ0 hδ1 hx hT hS
  have hlogr := log_pairProdR_split P hc h0 h8 K x
  obtain ⟨hSs, hwT⟩ := sred_split P c d K hz hu1 hpos hSid
  -- positivity of the pieces
  have hPairQ : ∀ j : ℕ, 0 < pairQ P c (j + 2) x := fun j =>
    pairQ_pos P (by omega) (h0 _ (by omega)) (h8 _ (by omega)) x
  have hepsU : ∀ j : ℕ, j < K → epsU P c (j + 2) = kappaComb * epsHat P c (j + 2) := by
    intro j hj
    unfold epsU epsHat
    have : 2 ≤ j + 2 ∧ j + 2 ≤ 2 * Nsplit P.toCutoffParams c := ⟨by omega, by omega⟩
    simp only [this, and_self, ↓reduceIte]
  have hident : ∀ j : ℕ, j < K → (u - uSite P.toCutoffParams c (j + 2)) ^ 2 + epsU P c (j + 2) ^ 2 =
      kappaComb ^ 2 * ((sigmaHat P.toCutoffParams c x - sHat P c (j + 2)) ^ 2 + epsHat P c (j + 2) ^ 2) := by
    intro j hj
    rw [hsite (j + 2) (by omega) (by omega), hepsU j hj, hu]; ring
  have hXj : ∀ j ∈ Finset.range K, 0 < (sigmaHat P.toCutoffParams c x - sHat P c (j + 2)) ^ 2 + epsHat P c (j + 2) ^ 2 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have h1 := hpos (j + 2) (by omega)
    rw [hident j hj'] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  have hwP : ∀ j ∈ Finset.range K, Real.log (wPair P c (j + 2) u) =
      2 * Real.log kappaComb +
        Real.log ((sigmaHat P.toCutoffParams c x - sHat P c (j + 2)) ^ 2 + epsHat P c (j + 2) ^ 2) -
          2 * Real.log (u - airyZero (j + 2)) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have hX := hXj j hj
    have hne : u - airyZero (j + 2) ≠ 0 := sub_ne_zero.mpr (hz (j + 2) (by omega))
    unfold wPair
    rw [hident j hj', Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hX.ne',
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hwPpos : ∀ j ∈ Finset.range K, 0 < wPair P c (j + 2) u := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have hX := hXj j hj
    have hne : u - airyZero (j + 2) ≠ 0 := sub_ne_zero.mpr (hz (j + 2) (by omega))
    unfold wPair
    rw [hident j hj']; positivity
  -- Ai u ≠ 0
  have hne1 : u - airyZero 1 ≠ 0 := sub_ne_zero.mpr (hz 1 le_rfl)
  have hAi : airyAi u ≠ 0 := by
    intro h
    rw [h] at hSs
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul] at hSs
    linarith
  have hlogS : Real.log (Sred P c d u) = 2 * Real.log (airyAi u) - 2 * Real.log (u - airyZero 1) +
      (∑ j ∈ Finset.range K, (2 * Real.log kappaComb +
        Real.log ((sigmaHat P.toCutoffParams c x - sHat P c (j + 2)) ^ 2 + epsHat P c (j + 2) ^ 2) -
          2 * Real.log (u - airyZero (j + 2)))) + Real.log (wTail P c K u) := by
    rw [hSs, Real.log_mul (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hAi) (pow_ne_zero 2 hne1))
      (Finset.prod_pos hwPpos).ne') hwT.ne', Real.log_mul (div_ne_zero (pow_ne_zero 2 hAi) (pow_ne_zero 2 hne1))
      (Finset.prod_pos hwPpos).ne', Real.log_div (pow_ne_zero 2 hAi) (pow_ne_zero 2 hne1), Real.log_pow, Real.log_pow,
      Real.log_prod fun j hj => (hwPpos j hj).ne']
    rw [Finset.sum_congr rfl hwP]
    push_cast; ring
  have hlogQ : ∑ j ∈ Finset.range K, Real.log (pairQ P c (j + 2) x) =
      ∑ j ∈ Finset.range K, (XiPair P c (j + 2) x +
        Real.log ((sigmaHat P.toCutoffParams c x - sHat P c (j + 2)) ^ 2 + epsHat P c (j + 2) ^ 2) +
          2 * langerK x (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ))) :=
    Finset.sum_congr rfl fun j _ => by unfold XiPair; ring
  rw [hpot, hlogr, hlogQ, hlogS]
  unfold EsmK
  simp only [← hu]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-! ### Over a datum (`FIVE-W` U9) -/

/-- The chart site `σ̂_k = σ̂^{(D)}(χ̃_k^{(D)})`. -/
noncomputable def sHatOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ :=
  sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))

/-- The chart width `ε̂_k = σ̂'(χ̃_k) ε'_k`. -/
noncomputable def epsHatOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ :=
  deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) * epsPrimeOf D P c k

/-- The pair defect `Ξ_k(x) = log Q_k(x) - log((σ̂(x) - σ̂_k)^2 + ε̂_k^2) - 2𝒦(x, χ̃_k)`. -/
noncomputable def XiPairOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.log (pairQOf D P c k x) - Real.log ((sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sHatOf D P c k) ^ 2 + epsHatOf D P c k ^ 2) -
    2 * langerK x (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))

/-- The smooth remainder of the splitting (everything but the pair defects). -/
noncomputable def EsmKOf (D : UpperDatum) (P : UpperParams) (c d : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  -thetaPotOf D.toOuterStripDatum P.toCutoffParams c x + lobeTermOf D.toOuterTipDatum P.toCutoffParams c x + Real.log (TredOf D.toOuterTipDatum P.toCutoffParams c d x) +
    Real.log (pairTailOf D P c K x) - Real.log ((2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ)) + 3 / 2 * Ks x -
    Real.log (4 * π * Real.sqrt kappaComb) - 2 * ((K : ℝ) + 1) * Real.log kappaComb -
    (2 * Real.log (airyAi (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x))) -
      2 * Real.log (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) - airyZero 1) -
      ∑ j ∈ Finset.range K, 2 * Real.log (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) - airyZero (j + 2)) +
      Real.log (wTailOf D P c K (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)))) +
    2 * ∑ j ∈ Finset.range K, langerK x (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) - tipE7 c x

/-- **E7.5: exact log splitting of `E`.** -/
theorem ewin_splitOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (h0 : ∀ k, 2 ≤ k → 0 < epsPrimeOf D P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8) (hδ0 : 0 < delta P.toCutoffParams c)
    (hδ1 : delta P.toCutoffParams c < 1 / 4) {x : ℝ} (hx : 0 < x) (K : ℕ)
    (hT : 0 < TredOf D.toOuterTipDatum P.toCutoffParams c d x)
    (hS : 0 < SredOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)))
    (hsite : ∀ k : ℕ, 2 ≤ k → k ≤ K + 1 → UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k = -(kappaComb * sHatOf D P c k))
    (hK2N : K + 1 ≤ 2 * Nsplit P.toCutoffParams c)
    (hz : ∀ n : ℕ, 1 ≤ n → -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ≠ airyZero n)
    (hu1 : -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ≠ airyZero 1 - d)
    (hpos : ∀ k : ℕ, 1 < k →
      0 < (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k) ^ 2 + UpperE8.epsUOf D P c k ^ 2)
    (hSid : wRealOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)) =
      -(-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) - (airyZero 1 - d)) *
        SredOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x))) :
    EwinOf D P c d x = (∑ j ∈ Finset.range K, XiPairOf D P c (j + 2) x) + EsmKOf D P c d K x := by
  set u : ℝ := -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) with hu
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hpot := ewin_potentialOf D P hc d h0 h8 hδ0 hδ1 hx hT hS
  have hlogr := log_pairProdROf_split D P hc h0 h8 K x
  obtain ⟨hSs, hwT⟩ := sred_splitOf D P c d K hz hu1 hpos hSid
  -- positivity of the pieces
  have hPairQ : ∀ j : ℕ, 0 < pairQOf D P c (j + 2) x := fun j =>
    pairQOf_pos D P (by omega) (h0 _ (by omega)) (h8 _ (by omega)) x
  have hepsU : ∀ j : ℕ, j < K → UpperE8.epsUOf D P c (j + 2) = kappaComb * epsHatOf D P c (j + 2) := by
    intro j hj
    unfold UpperE8.epsUOf epsHatOf
    have : 2 ≤ j + 2 ∧ j + 2 ≤ 2 * Nsplit P.toCutoffParams c := ⟨by omega, by omega⟩
    simp only [this, and_self, ↓reduceIte]
  have hident : ∀ j : ℕ, j < K → (u - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c (j + 2)) ^ 2 + UpperE8.epsUOf D P c (j + 2) ^ 2 =
      kappaComb ^ 2 * ((sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sHatOf D P c (j + 2)) ^ 2 + epsHatOf D P c (j + 2) ^ 2) := by
    intro j hj
    rw [hsite (j + 2) (by omega) (by omega), hepsU j hj, hu]; ring
  have hXj : ∀ j ∈ Finset.range K, 0 < (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sHatOf D P c (j + 2)) ^ 2 + epsHatOf D P c (j + 2) ^ 2 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have h1 := hpos (j + 2) (by omega)
    rw [hident j hj'] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  have hwP : ∀ j ∈ Finset.range K, Real.log (wPairOf D P c (j + 2) u) =
      2 * Real.log kappaComb +
        Real.log ((sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sHatOf D P c (j + 2)) ^ 2 + epsHatOf D P c (j + 2) ^ 2) -
          2 * Real.log (u - airyZero (j + 2)) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have hX := hXj j hj
    have hne : u - airyZero (j + 2) ≠ 0 := sub_ne_zero.mpr (hz (j + 2) (by omega))
    unfold wPairOf
    rw [hident j hj', Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hX.ne',
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hwPpos : ∀ j ∈ Finset.range K, 0 < wPairOf D P c (j + 2) u := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have hX := hXj j hj
    have hne : u - airyZero (j + 2) ≠ 0 := sub_ne_zero.mpr (hz (j + 2) (by omega))
    unfold wPairOf
    rw [hident j hj']; positivity
  -- Ai u ≠ 0
  have hne1 : u - airyZero 1 ≠ 0 := sub_ne_zero.mpr (hz 1 le_rfl)
  have hAi : airyAi u ≠ 0 := by
    intro h
    rw [h] at hSs
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul] at hSs
    linarith
  have hlogS : Real.log (SredOf D P c d u) = 2 * Real.log (airyAi u) - 2 * Real.log (u - airyZero 1) +
      (∑ j ∈ Finset.range K, (2 * Real.log kappaComb +
        Real.log ((sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sHatOf D P c (j + 2)) ^ 2 + epsHatOf D P c (j + 2) ^ 2) -
          2 * Real.log (u - airyZero (j + 2)))) + Real.log (wTailOf D P c K u) := by
    rw [hSs, Real.log_mul (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hAi) (pow_ne_zero 2 hne1))
      (Finset.prod_pos hwPpos).ne') hwT.ne', Real.log_mul (div_ne_zero (pow_ne_zero 2 hAi) (pow_ne_zero 2 hne1))
      (Finset.prod_pos hwPpos).ne', Real.log_div (pow_ne_zero 2 hAi) (pow_ne_zero 2 hne1), Real.log_pow, Real.log_pow,
      Real.log_prod fun j hj => (hwPpos j hj).ne']
    rw [Finset.sum_congr rfl hwP]
    push_cast; ring
  have hlogQ : ∑ j ∈ Finset.range K, Real.log (pairQOf D P c (j + 2) x) =
      ∑ j ∈ Finset.range K, (XiPairOf D P c (j + 2) x +
        Real.log ((sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sHatOf D P c (j + 2)) ^ 2 + epsHatOf D P c (j + 2) ^ 2) +
          2 * langerK x (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ))) :=
    Finset.sum_congr rfl fun j _ => by unfold XiPairOf; ring
  rw [hpot, hlogr, hlogQ, hlogS]
  unfold EsmKOf
  simp only [← hu]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.ewin_splitOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ewin_splitOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.ewin_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ewin_split

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
