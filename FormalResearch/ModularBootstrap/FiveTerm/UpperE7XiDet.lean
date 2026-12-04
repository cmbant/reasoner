module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7SplitFinal
public import FormalResearch.ModularBootstrap.Upper.Design.PerturbP

/-!
# FIVE-U package E7, part 17: the pair defect splits into a detuning part and a smooth part (E7.7a)

`XiPair` of `UpperE7SplitFinal` is *not* small pair by pair: its terms compare `log Q_k` with `log((σ̂-σ̂_k)^2 + ε̂_k^2)`
but subtract the `τ`-kernel `2𝒦`, so each carries `2 log λ - log(D̂²/D²)` with `D = τ(x) - τ(χ̃_k)`,
`D̂ = τ̂(x) - τ̂(χ̃_k)`.  The exact one-pair split (`xiPair_eq_det`) is

`XiPair_k = XiDet_k + GPair_k`, `XiDet_k = δ(χ̃_k, ε'_k, x) - log(1 + ε̃_k²/D̂²)`, `GPair_k = 2 log λ - log(D̂²/D²)`,

with `ε̃_k = λ ε̂_k = τ̂'(χ̃_k) ε'_k` and `δ` the detuning of Paper I (`deltaDetune`).  `GPair_k` is a smooth function of
`χ̃_k` (a ratio of divided differences of `τ̂` and `τ`): its sum belongs with the smooth part (E7.6, Euler-Maclaurin).
`XiDet_k` is the TeX's `δΞ_k`: it is concentrated at the site and carries the drift `T_k (τ̂''/τ̂')(x - χ̃_k)`.
`ewin_split_det`: `E = ∑ XiDet_k + EsmK2`, `EsmK2 = EsmK + ∑ GPair_k`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.Special
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1 FormalResearch.ModularBootstrap.Upper.Comb

lemma lam_pos7 {c : ℝ} (hc : 0 < c) : 0 < lam c := by
  unfold lam lambdaComb; have := kTip_pos; positivity

/-- The pair width in the `τ̂` variable, `ε̃_k = λ ε̂_k = τ̂'(χ̃_k) ε'_k`. -/
noncomputable def epsTil (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ := lam c * epsHat P c k

/-- The `τ̂`-divided difference `D̂_k(x) = τ̂(x) - τ̂(χ̃_k)`. -/
noncomputable def dHat (P : UpperParams) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  tauHat P.toCutoffParams c x - tauHat P.toCutoffParams c (chiTilde P.toCutoffParams c (k : ℝ))

/-- The Langer-chart difference `D_k(x) = τ(x) - τ(χ̃_k)`. -/
noncomputable def dLan (P : UpperParams) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  langerTau x - langerTau (chiTilde P.toCutoffParams c (k : ℝ))

/-- The detuning part of the pair defect: `δΞ_k = δ(χ̃_k, ε'_k, x) - log(1 + ε̃_k²/D̂²)`. -/
noncomputable def XiDet (P : UpperParams) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  deltaDetune (chiTilde P.toCutoffParams c (k : ℝ)) (epsPrime P c k) x -
    Real.log (1 + epsTil P c k ^ 2 / dHat P c k x ^ 2)

/-- The smooth part of the pair defect: `2 log λ - log(D̂²/D²)`. -/
noncomputable def GPair (P : UpperParams) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  2 * Real.log (lam c) - Real.log (dHat P c k x ^ 2 / dLan P c k x ^ 2)

/-- The `σ̂`-chart pair denominator is `(D̂² + ε̃²)/λ²`. -/
lemma sigma_pair_den (P : UpperParams) {c : ℝ} (hc : 0 < c) (k : ℕ) (x : ℝ) :
    (sigmaHat P.toCutoffParams c x - sHat P c k) ^ 2 + epsHat P c k ^ 2 =
      (dHat P c k x ^ 2 + epsTil P c k ^ 2) / lam c ^ 2 := by
  have hl : lam c ≠ 0 := (lam_pos7 hc).ne'
  unfold dHat epsTil sHat sigmaHat
  field_simp

/-- **One-pair exact split**: `XiPair = XiDet + GPair`. -/
theorem xiPair_eq_det (P : UpperParams) {c : ℝ} (hc : 0 < c) {k : ℕ} {x : ℝ} (hx : 0 < x)
    (hy : 0 < chiTilde P.toCutoffParams c (k : ℝ)) (hxy : x ≠ chiTilde P.toCutoffParams c (k : ℝ))
    (h0 : 0 ≤ epsPrime P c k) (h8 : epsPrime P c k ≤ 1 / 8) (hDh : dHat P c k x ≠ 0) :
    XiPair P c k x = XiDet P c k x + GPair P c k x := by
  have hl := lam_pos7 hc
  set y := chiTilde P.toCutoffParams c (k : ℝ) with hydef
  have hD : dLan P c k x ≠ 0 := by
    intro h
    unfold dLan at h
    exact hxy (langerTau_strictMonoOn.injOn (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy) (by linarith))
  have hq : Real.log (pairQ P c k x) = 2 * realLogT x y + deltaDetune y (epsPrime P c k) x :=
    Upper.Design.log_blaschkePairQ hy.le hx.le hxy h0 (h8.trans (by norm_num))
  have hR := realLogT_eq_log_add_langerK hx hy hxy.symm
  have hDh2 : 0 < dHat P c k x ^ 2 := by positivity
  have hD2 : 0 < dLan P c k x ^ 2 := by positivity
  have hden : Real.log ((sigmaHat P.toCutoffParams c x - sHat P c k) ^ 2 + epsHat P c k ^ 2) =
      Real.log (dHat P c k x ^ 2) + Real.log (1 + epsTil P c k ^ 2 / dHat P c k x ^ 2) -
        2 * Real.log (lam c) := by
    rw [sigma_pair_den P hc, Real.log_div (by positivity) (by positivity), Real.log_pow]
    have e : dHat P c k x ^ 2 + epsTil P c k ^ 2 =
        dHat P c k x ^ 2 * (1 + epsTil P c k ^ 2 / dHat P c k x ^ 2) := by field_simp
    rw [e, Real.log_mul hDh2.ne' (by positivity)]
    push_cast; ring
  have hlog2 : Real.log (dLan P c k x ^ 2) = 2 * Real.log |dLan P c k x| := by
    rw [← sq_abs, Real.log_pow]; push_cast; ring
  have hdiv : Real.log (dHat P c k x ^ 2 / dLan P c k x ^ 2) =
      Real.log (dHat P c k x ^ 2) - Real.log (dLan P c k x ^ 2) := Real.log_div hDh2.ne' hD2.ne'
  unfold XiPair XiDet GPair
  have hpq : pairQ P c k x = blaschkePairQ y (epsPrime P c k) x := rfl
  rw [hpq] at hq ⊢
  rw [hq, hden, hdiv, hlog2]
  have hR' : realLogT x y = Real.log |dLan P c k x| + langerK x y := hR
  rw [hR']
  ring

/-- **E7.5 (detuning form)**: `E = ∑_{k=2}^{K+1} XiDet_k + EsmK2`, `EsmK2 = EsmK + ∑ GPair_k`, at a non-node `x` of
the first `K` pairs. -/
theorem ewin_split_det (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (h0 : ∀ k, 2 ≤ k → 0 < epsPrime P c k)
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
        Sred P c d (-(kappaComb * sigmaHat P.toCutoffParams c x)))
    (hy : ∀ j < K, 0 < chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
    (hxy : ∀ j < K, x ≠ chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
    (hDh : ∀ j < K, dHat P c (j + 2) x ≠ 0) :
    Ewin P c d x = (∑ j ∈ Finset.range K, XiDet P c (j + 2) x) +
      (EsmK P c d K x + ∑ j ∈ Finset.range K, GPair P c (j + 2) x) := by
  rw [ewin_split P hc d h0 h8 hδ0 hδ1 hx K hT hS hsite hK2N hz hu1 hpos hSid]
  have : ∑ j ∈ Finset.range K, XiPair P c (j + 2) x =
      ∑ j ∈ Finset.range K, (XiDet P c (j + 2) x + GPair P c (j + 2) x) :=
    Finset.sum_congr rfl fun j hj => by
      have hj' := Finset.mem_range.1 hj
      exact xiPair_eq_det P hc hx (hy j hj') (hxy j hj') (h0 _ (by omega)).le (h8 _ (by omega)) (hDh j hj')
  rw [this, Finset.sum_add_distrib]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.ewin_split_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ewin_split_det

/-! ### Over a datum (`FIVE-W` U9) -/

/-- The pair width in the `τ̂` variable, `ε̃_k = λ ε̂_k = τ̂'(χ̃_k) ε'_k`. -/
noncomputable def epsTilOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ := lam c * epsHatOf D P c k


/-- The `τ̂`-divided difference `D̂_k(x) = τ̂(x) - τ̂(χ̃_k)`. -/
noncomputable def dHatOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  tauHatOf D.toOuterTipDatum P.toCutoffParams c x - tauHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))


/-- The Langer-chart difference `D_k(x) = τ(x) - τ(χ̃_k)`. -/
noncomputable def dLanOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  langerTau x - langerTau (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))


/-- The detuning part of the pair defect: `δΞ_k = δ(χ̃_k, ε'_k, x) - log(1 + ε̃_k²/D̂²)`. -/
noncomputable def XiDetOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  deltaDetune (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) (epsPrimeOf D P c k) x -
    Real.log (1 + epsTilOf D P c k ^ 2 / dHatOf D P c k x ^ 2)


/-- The smooth part of the pair defect: `2 log λ - log(D̂²/D²)`. -/
noncomputable def GPairOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  2 * Real.log (lam c) - Real.log (dHatOf D P c k x ^ 2 / dLanOf D P c k x ^ 2)


/-- The `σ̂`-chart pair denominator is `(D̂² + ε̃²)/λ²`. -/
lemma sigma_pair_denOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (k : ℕ) (x : ℝ) :
    (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sHatOf D P c k) ^ 2 + epsHatOf D P c k ^ 2 =
      (dHatOf D P c k x ^ 2 + epsTilOf D P c k ^ 2) / lam c ^ 2 := by
  have hl : lam c ≠ 0 := (lam_pos7 hc).ne'
  unfold dHatOf epsTilOf sHatOf sigmaHatOf
  field_simp


/-- **One-pair exact split**: `XiPair = XiDet + GPair`. -/
theorem xiPair_eq_detOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) {k : ℕ} {x : ℝ} (hx : 0 < x)
    (hy : 0 < chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) (hxy : x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))
    (h0 : 0 ≤ epsPrimeOf D P c k) (h8 : epsPrimeOf D P c k ≤ 1 / 8) (hDh : dHatOf D P c k x ≠ 0) :
    XiPairOf D P c k x = XiDetOf D P c k x + GPairOf D P c k x := by
  have hl := lam_pos7 hc
  set y := chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) with hydef
  have hD : dLanOf D P c k x ≠ 0 := by
    intro h
    unfold dLanOf at h
    exact hxy (langerTau_strictMonoOn.injOn (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy) (by linarith))
  have hq : Real.log (pairQOf D P c k x) = 2 * realLogT x y + deltaDetune y (epsPrimeOf D P c k) x :=
    Upper.Design.log_blaschkePairQ hy.le hx.le hxy h0 (h8.trans (by norm_num))
  have hR := realLogT_eq_log_add_langerK hx hy hxy.symm
  have hDh2 : 0 < dHatOf D P c k x ^ 2 := by positivity
  have hD2 : 0 < dLanOf D P c k x ^ 2 := by positivity
  have hden : Real.log ((sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sHatOf D P c k) ^ 2 + epsHatOf D P c k ^ 2) =
      Real.log (dHatOf D P c k x ^ 2) + Real.log (1 + epsTilOf D P c k ^ 2 / dHatOf D P c k x ^ 2) -
        2 * Real.log (lam c) := by
    rw [sigma_pair_denOf D P hc, Real.log_div (by positivity) (by positivity), Real.log_pow]
    have e : dHatOf D P c k x ^ 2 + epsTilOf D P c k ^ 2 =
        dHatOf D P c k x ^ 2 * (1 + epsTilOf D P c k ^ 2 / dHatOf D P c k x ^ 2) := by field_simp
    rw [e, Real.log_mul hDh2.ne' (by positivity)]
    push_cast; ring
  have hlog2 : Real.log (dLanOf D P c k x ^ 2) = 2 * Real.log |dLanOf D P c k x| := by
    rw [← sq_abs, Real.log_pow]; push_cast; ring
  have hdiv : Real.log (dHatOf D P c k x ^ 2 / dLanOf D P c k x ^ 2) =
      Real.log (dHatOf D P c k x ^ 2) - Real.log (dLanOf D P c k x ^ 2) := Real.log_div hDh2.ne' hD2.ne'
  unfold XiPairOf XiDetOf GPairOf
  have hpq : pairQOf D P c k x = blaschkePairQ y (epsPrimeOf D P c k) x := rfl
  rw [hpq] at hq ⊢
  rw [hq, hden, hdiv, hlog2]
  have hR' : realLogT x y = Real.log |dLanOf D P c k x| + langerK x y := hR
  rw [hR']
  ring


/-- **E7.5 (detuning form)**: `E = ∑_{k=2}^{K+1} XiDet_k + EsmK2`, `EsmK2 = EsmK + ∑ GPair_k`, at a non-node `x` of
the first `K` pairs. -/
theorem ewin_split_detOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (h0 : ∀ k, 2 ≤ k → 0 < epsPrimeOf D P c k)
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
        SredOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)))
    (hy : ∀ j < K, 0 < chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
    (hxy : ∀ j < K, x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
    (hDh : ∀ j < K, dHatOf D P c (j + 2) x ≠ 0) :
    EwinOf D P c d x = (∑ j ∈ Finset.range K, XiDetOf D P c (j + 2) x) +
      (EsmKOf D P c d K x + ∑ j ∈ Finset.range K, GPairOf D P c (j + 2) x) := by
  rw [ewin_splitOf D P hc d h0 h8 hδ0 hδ1 hx K hT hS hsite hK2N hz hu1 hpos hSid]
  have : ∑ j ∈ Finset.range K, XiPairOf D P c (j + 2) x =
      ∑ j ∈ Finset.range K, (XiDetOf D P c (j + 2) x + GPairOf D P c (j + 2) x) :=
    Finset.sum_congr rfl fun j hj => by
      have hj' := Finset.mem_range.1 hj
      exact xiPair_eq_detOf D P hc hx (hy j hj') (hxy j hj') (h0 _ (by omega)).le (h8 _ (by omega)) (hDh j hj')
  rw [this, Finset.sum_add_distrib]
  ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiPair_eq_detOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiPair_eq_detOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.ewin_split_detOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ewin_split_detOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
