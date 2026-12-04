module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiDrift
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7SplitFinal
public import FormalResearch.ModularBootstrap.FiveTerm.UpperPairGamma

/-!
# FIVE-U package E7, part 24: drift cancellation for the paired range, glue to `pair_drift_gamma` (E7.8b)

With `driftTerm_j(x) = (τ̂''/τ̂')(χ̃_j)(x - χ̃_j) T_j` (the first-order part of `XiDet_j`, `xiDet_drift_win`),
`driftRem_j = XiDet_j - driftTerm_j`, and `s_j = σ̂(χ̃_j)`, `w_j = ε̂_j²`, `γ_j = (τ̂''/τ̂')(χ̃_j)(x - χ̃_j)/(σ̂(x) - s_j)`:
`driftTerm_j = γ_j · w_j/((s_j - σ̂(x))² + w_j) · (σ̂(x) - s_j)`  (`driftTerm_eq`), which is the summand of
`UpperPairGamma.pair_drift_gamma` with `θ = 0`.  `xiDet_pair_sum`: for the pairs `n ± m`, `1 ≤ m ≤ M ≤ n/2`, in cell `n`
(`s(n - 1/2) ≤ σ̂(x) ≤ s(n + 1/2)`): `|∑_m (Ξ_{n+m} + Ξ_{n-m})(x)| ≤ C λ s'(n) W_b + ∑_m (|driftRem_{n+m}| + |driftRem_{n-m}|)`.
The analytic inputs (`ScaleHyp`/`WeightHyp` for the real-variable interpolation of `s_j, w_j`, and the `γ` bounds
`|γ_n| ≤ C₀λ`, `|γ_{n±m} - γ_n| ≤ C₀ λ m/n`) are hypotheses.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped

/-- First-order drift part of `XiDet_j`: `(τ̂''/τ̂')(χ̃_j)(x - χ̃_j) T_j`. -/
noncomputable def driftTerm (P : UpperParams) (c : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  deriv (deriv (tauHat P.toCutoffParams c)) (chiTilde P.toCutoffParams c (j : ℝ)) /
    deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (j : ℝ)) *
    (x - chiTilde P.toCutoffParams c (j : ℝ)) * nearT (epsTil P c j) (dHat P c j x)

/-- The remainder of the second-order expansion. -/
noncomputable def driftRem (P : UpperParams) (c : ℝ) (j : ℕ) (x : ℝ) : ℝ := XiDet P c j x - driftTerm P c j x

/-- Per-site identity: `driftTerm_j = γ_j · w_j/((s_j - σ̂ x)² + w_j) · (σ̂ x - s_j)`. -/
lemma driftTerm_eq (P : UpperParams) {c : ℝ} (hc : 0 < c) (j : ℕ) (x : ℝ) (hD : dHat P c j x ≠ 0) :
    driftTerm P c j x =
      deriv (deriv (tauHat P.toCutoffParams c)) (chiTilde P.toCutoffParams c (j : ℝ)) /
        deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (j : ℝ)) *
        (x - chiTilde P.toCutoffParams c (j : ℝ)) / (sigmaHat P.toCutoffParams c x -
          sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (j : ℝ))) *
      (epsHat P c j ^ 2 / ((sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (j : ℝ)) -
          sigmaHat P.toCutoffParams c x) ^ 2 + epsHat P c j ^ 2) *
        (sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (j : ℝ)))) := by
  have hl : lam c ≠ 0 := (lam_pos7 hc).ne'
  set X := sigmaHat P.toCutoffParams c x with hX
  set sj := sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (j : ℝ)) with hsj
  have hDe : dHat P c j x = lam c * (X - sj) := by
    unfold dHat; rw [hX, hsj]; unfold sigmaHat; field_simp
  have hXs : X - sj ≠ 0 := by
    intro h; apply hD; rw [hDe, h, mul_zero]
  have hT : nearT (epsTil P c j) (dHat P c j x) = epsHat P c j ^ 2 / ((sj - X) ^ 2 + epsHat P c j ^ 2) := by
    rw [hDe]
    unfold epsTil
    rw [nearT_scale hl]
    unfold nearT
    congr 1
    ring
  unfold driftTerm
  rw [hT]
  field_simp

/-- The `pair_drift_gamma` summand at a site equals `driftTerm`. -/
lemma pair_summand_eq (P : UpperParams) {c : ℝ} (hc : 0 < c) (j : ℕ) (x : ℝ) (s w γ : ℝ → ℝ) (a : ℝ)
    (haj : (j : ℝ) = a)
    (hs : s a = sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (j : ℝ))) (hw : w a = epsHat P c j ^ 2)
    (hD : dHat P c j x ≠ 0)
    (hγ : γ a = deriv (deriv (tauHat P.toCutoffParams c)) (chiTilde P.toCutoffParams c (j : ℝ)) /
          deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (j : ℝ)) *
          (x - chiTilde P.toCutoffParams c (j : ℝ)) / (sigmaHat P.toCutoffParams c x - s a)) :
    γ a * (w a / ((s a - sigmaHat P.toCutoffParams c x) ^ 2 + w a) *
        (sigmaHat P.toCutoffParams c x - s a)) = driftTerm P c j x := by
  subst haj
  rw [driftTerm_eq P hc j x hD, hγ, hw, hs]

/-- **Drift cancellation on the paired range (E7.8b skeleton).**  Real interpolations `s, w` of `s_j = σ̂(χ̃_j)`,
`w_j = ε̂_j²` with `ScaleHyp`/`WeightHyp`, and `γ` with the drift coefficients at the sites `n ± m`
(`γ_j = (τ̂''/τ̂')(χ̃_j)(x - χ̃_j)/(σ̂(x) - s_j)`), `|γ_n| ≤ C₀λ`, `|γ_{n±m} - γ_n| ≤ C₀λ m/n`, and `x` in cell `n`:
`|∑_{m=1}^M (Ξ_{n+m} + Ξ_{n-m})(x)| ≤ C λ s'(n) W_b + ∑_m (|driftRem_{n+m}| + |driftRem_{n-m}|)`. -/
theorem xiDet_pair_sum {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 1 ≤ c0) :
    ∃ C n1 : ℝ, 0 ≤ C ∧ ∀ (P : UpperParams) {c : ℝ}, 0 < c → ∀ (s s1 s2 s3 w w1 w2 γ : ℝ → ℝ),
      ScaleHyp s s1 s2 s3 C0 → WeightHyp w w1 w2 C0 → ∀ (n M : ℕ) (x Wb : ℝ), n1 ≤ (n : ℝ) → 1 ≤ M →
      2 * (M : ℝ) ≤ n → s ((n : ℝ) - 1 / 2) ≤ sigmaHat P.toCutoffParams c x →
      sigmaHat P.toCutoffParams c x ≤ s ((n : ℝ) + 1 / 2) → w n / (s1 n) ^ 2 ≤ Wb → Wb ≤ c0 →
      |γ n| ≤ C0 * lam c →
      (∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, ((j : ℝ) = n + m ∨ (j : ℝ) = n - m) →
        s j = sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (j : ℝ)) ∧ w j = epsHat P c j ^ 2 ∧
        dHat P c j x ≠ 0 ∧
        γ j = deriv (deriv (tauHat P.toCutoffParams c)) (chiTilde P.toCutoffParams c (j : ℝ)) /
          deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (j : ℝ)) *
          (x - chiTilde P.toCutoffParams c (j : ℝ)) / (sigmaHat P.toCutoffParams c x - s j)) →
      (∀ m ∈ Finset.Icc 1 M, |γ ((n : ℝ) + m) - γ n| ≤ C0 * lam c * m / n ∧
        |γ ((n : ℝ) - m) - γ n| ≤ C0 * lam c * m / n) →
      |∑ m ∈ Finset.Icc 1 M, (XiDet P c (n + m) x + XiDet P c (n - m) x)| ≤
        C * lam c * s1 n * Wb + ∑ m ∈ Finset.Icc 1 M, (|driftRem P c (n + m) x| + |driftRem P c (n - m) x|) := by
  obtain ⟨C, n1, hC, hG⟩ := pair_drift_gamma (C0 := C0) (c0 := c0) hC0 hc0
  refine ⟨C, n1, hC, ?_⟩
  intro P c hc s s1 s2 s3 w w1 w2 γ hs hw n M x Wb hn hM hMn hx1 hx2 hWb hWbc hγ0 hsite hγ
  have hl := (lam_pos7 hc).le
  have hmain := hG s s1 s2 s3 w w1 w2 (fun _ => 0) γ hs hw n M (sigmaHat P.toCutoffParams c x) Wb (lam c) hn hM hMn
    hx1 hx2 hWb hWbc hl hγ0 (fun m hm => ⟨by simp, by simp, (hγ m hm).1, (hγ m hm).2⟩)
  simp only [add_zero, mul_one, abs_zero, mul_zero, zero_div, Finset.sum_const_zero] at hmain
  have hS : ∀ m ∈ Finset.Icc 1 M,
      γ ((n : ℝ) + m) * (w ((n : ℝ) + m) / ((s ((n : ℝ) + m) - sigmaHat P.toCutoffParams c x) ^ 2 +
          w ((n : ℝ) + m)) * (sigmaHat P.toCutoffParams c x - s ((n : ℝ) + m))) +
        γ ((n : ℝ) - m) * (w ((n : ℝ) - m) / ((s ((n : ℝ) - m) - sigmaHat P.toCutoffParams c x) ^ 2 +
          w ((n : ℝ) - m)) * (sigmaHat P.toCutoffParams c x - s ((n : ℝ) - m))) =
      driftTerm P c (n + m) x + driftTerm P c (n - m) x := by
    intro m hm
    have hm1 := (Finset.mem_Icc.1 hm)
    have hmM : (m : ℝ) ≤ M := by exact_mod_cast hm1.2
    have hmn : m ≤ n := by
      have : (m : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have e1 : (((n + m : ℕ)) : ℝ) = (n : ℝ) + m := by push_cast; ring
    have e2 : (((n - m : ℕ)) : ℝ) = (n : ℝ) - m := by rw [Nat.cast_sub hmn]
    obtain ⟨a1, a2, a3, a4⟩ := hsite m hm (n + m) (Or.inl e1)
    obtain ⟨b1, b2, b3, b4⟩ := hsite m hm (n - m) (Or.inr e2)
    have c1 : s ((n : ℝ) + m) = sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (((n + m : ℕ)) : ℝ)) := by
      rw [← e1]; exact a1
    have c2 : w ((n : ℝ) + m) = epsHat P c (n + m) ^ 2 := by rw [← e1]; exact a2
    have c4 : γ ((n : ℝ) + m) = deriv (deriv (tauHat P.toCutoffParams c)) (chiTilde P.toCutoffParams c (((n + m : ℕ)) : ℝ)) /
          deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (((n + m : ℕ)) : ℝ)) *
          (x - chiTilde P.toCutoffParams c (((n + m : ℕ)) : ℝ)) / (sigmaHat P.toCutoffParams c x - s ((n : ℝ) + m)) := by
      rw [← e1]; exact a4
    have d1 : s ((n : ℝ) - m) = sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (((n - m : ℕ)) : ℝ)) := by
      rw [← e2]; exact b1
    have d2 : w ((n : ℝ) - m) = epsHat P c (n - m) ^ 2 := by rw [← e2]; exact b2
    have d4 : γ ((n : ℝ) - m) = deriv (deriv (tauHat P.toCutoffParams c)) (chiTilde P.toCutoffParams c (((n - m : ℕ)) : ℝ)) /
          deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (((n - m : ℕ)) : ℝ)) *
          (x - chiTilde P.toCutoffParams c (((n - m : ℕ)) : ℝ)) / (sigmaHat P.toCutoffParams c x - s ((n : ℝ) - m)) := by
      rw [← e2]; exact b4
    rw [pair_summand_eq P hc (n + m) x s w γ _ e1 c1 c2 a3 c4,
      pair_summand_eq P hc (n - m) x s w γ _ e2 d1 d2 b3 d4]
  rw [Finset.sum_congr rfl hS] at hmain
  have hsplit : ∑ m ∈ Finset.Icc 1 M, (XiDet P c (n + m) x + XiDet P c (n - m) x) =
      ∑ m ∈ Finset.Icc 1 M, (driftTerm P c (n + m) x + driftTerm P c (n - m) x) +
        ∑ m ∈ Finset.Icc 1 M, (driftRem P c (n + m) x + driftRem P c (n - m) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold driftRem; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h2 : |∑ m ∈ Finset.Icc 1 M, (driftRem P c (n + m) x + driftRem P c (n - m) x)| ≤
      ∑ m ∈ Finset.Icc 1 M, (|driftRem P c (n + m) x| + |driftRem P c (n - m) x|) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => abs_add_le _ _)
  linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_pair_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_pair_sum

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- First-order drift part of `XiDet_j`: `(τ̂''/τ̂')(χ̃_j)(x - χ̃_j) T_j`. -/
noncomputable def driftTermOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) /
    deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) *
    (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) * nearT (epsTilOf D P c j) (dHatOf D P c j x)


/-- The remainder of the second-order expansion. -/
noncomputable def driftRemOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (j : ℕ) (x : ℝ) : ℝ := XiDetOf D P c j x - driftTermOf D P c j x


/-- Per-site identity: `driftTerm_j = γ_j · w_j/((s_j - σ̂ x)² + w_j) · (σ̂ x - s_j)`. -/
lemma driftTerm_eqOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (j : ℕ) (x : ℝ) (hD : dHatOf D P c j x ≠ 0) :
    driftTermOf D P c j x =
      deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) /
        deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) *
        (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) / (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x -
          sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ))) *
      (epsHatOf D P c j ^ 2 / ((sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) -
          sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ^ 2 + epsHatOf D P c j ^ 2) *
        (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)))) := by
  have hl : lam c ≠ 0 := (lam_pos7 hc).ne'
  set X := sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x with hX
  set sj := sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) with hsj
  have hDe : dHatOf D P c j x = lam c * (X - sj) := by
    unfold dHatOf; rw [hX, hsj]; unfold sigmaHatOf; field_simp
  have hXs : X - sj ≠ 0 := by
    intro h; apply hD; rw [hDe, h, mul_zero]
  have hT : nearT (epsTilOf D P c j) (dHatOf D P c j x) = epsHatOf D P c j ^ 2 / ((sj - X) ^ 2 + epsHatOf D P c j ^ 2) := by
    rw [hDe]
    unfold epsTilOf
    rw [nearT_scale hl]
    unfold nearT
    congr 1
    ring
  unfold driftTermOf
  rw [hT]
  field_simp


/-- The `pair_drift_gamma` summand at a site equals `driftTerm`. -/
lemma pair_summand_eqOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (j : ℕ) (x : ℝ) (s w γ : ℝ → ℝ) (a : ℝ)
    (haj : (j : ℝ) = a)
    (hs : s a = sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ))) (hw : w a = epsHatOf D P c j ^ 2)
    (hD : dHatOf D P c j x ≠ 0)
    (hγ : γ a = deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) /
          deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) *
          (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) / (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - s a)) :
    γ a * (w a / ((s a - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ^ 2 + w a) *
        (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - s a)) = driftTermOf D P c j x := by
  subst haj
  rw [driftTerm_eqOf D P hc j x hD, hγ, hw, hs]


/-- **Drift cancellation on the paired range (E7.8b skeleton).**  Real interpolations `s, w` of `s_j = σ̂(χ̃_j)`,
`w_j = ε̂_j²` with `ScaleHyp`/`WeightHyp`, and `γ` with the drift coefficients at the sites `n ± m`
(`γ_j = (τ̂''/τ̂')(χ̃_j)(x - χ̃_j)/(σ̂(x) - s_j)`), `|γ_n| ≤ C₀λ`, `|γ_{n±m} - γ_n| ≤ C₀λ m/n`, and `x` in cell `n`:
`|∑_{m=1}^M (Ξ_{n+m} + Ξ_{n-m})(x)| ≤ C λ s'(n) W_b + ∑_m (|driftRem_{n+m}| + |driftRem_{n-m}|)`. -/
theorem xiDet_pair_sumOf (D : UpperDatum) {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 1 ≤ c0) :
    ∃ C n1 : ℝ, 0 ≤ C ∧ ∀ (P : UpperParams) {c : ℝ}, 0 < c → ∀ (s s1 s2 s3 w w1 w2 γ : ℝ → ℝ),
      ScaleHyp s s1 s2 s3 C0 → WeightHyp w w1 w2 C0 → ∀ (n M : ℕ) (x Wb : ℝ), n1 ≤ (n : ℝ) → 1 ≤ M →
      2 * (M : ℝ) ≤ n → s ((n : ℝ) - 1 / 2) ≤ sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x →
      sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x ≤ s ((n : ℝ) + 1 / 2) → w n / (s1 n) ^ 2 ≤ Wb → Wb ≤ c0 →
      |γ n| ≤ C0 * lam c →
      (∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, ((j : ℝ) = n + m ∨ (j : ℝ) = n - m) →
        s j = sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) ∧ w j = epsHatOf D P c j ^ 2 ∧
        dHatOf D P c j x ≠ 0 ∧
        γ j = deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) /
          deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) *
          (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) / (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - s j)) →
      (∀ m ∈ Finset.Icc 1 M, |γ ((n : ℝ) + m) - γ n| ≤ C0 * lam c * m / n ∧
        |γ ((n : ℝ) - m) - γ n| ≤ C0 * lam c * m / n) →
      |∑ m ∈ Finset.Icc 1 M, (XiDetOf D P c (n + m) x + XiDetOf D P c (n - m) x)| ≤
        C * lam c * s1 n * Wb + ∑ m ∈ Finset.Icc 1 M, (|driftRemOf D P c (n + m) x| + |driftRemOf D P c (n - m) x|) := by
  obtain ⟨C, n1, hC, hG⟩ := pair_drift_gamma (C0 := C0) (c0 := c0) hC0 hc0
  refine ⟨C, n1, hC, ?_⟩
  intro P c hc s s1 s2 s3 w w1 w2 γ hs hw n M x Wb hn hM hMn hx1 hx2 hWb hWbc hγ0 hsite hγ
  have hl := (lam_pos7 hc).le
  have hmain := hG s s1 s2 s3 w w1 w2 (fun _ => 0) γ hs hw n M (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) Wb (lam c) hn hM hMn
    hx1 hx2 hWb hWbc hl hγ0 (fun m hm => ⟨by simp, by simp, (hγ m hm).1, (hγ m hm).2⟩)
  simp only [add_zero, mul_one, abs_zero, mul_zero, zero_div, Finset.sum_const_zero] at hmain
  have hS : ∀ m ∈ Finset.Icc 1 M,
      γ ((n : ℝ) + m) * (w ((n : ℝ) + m) / ((s ((n : ℝ) + m) - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ^ 2 +
          w ((n : ℝ) + m)) * (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - s ((n : ℝ) + m))) +
        γ ((n : ℝ) - m) * (w ((n : ℝ) - m) / ((s ((n : ℝ) - m) - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ^ 2 +
          w ((n : ℝ) - m)) * (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - s ((n : ℝ) - m))) =
      driftTermOf D P c (n + m) x + driftTermOf D P c (n - m) x := by
    intro m hm
    have hm1 := (Finset.mem_Icc.1 hm)
    have hmM : (m : ℝ) ≤ M := by exact_mod_cast hm1.2
    have hmn : m ≤ n := by
      have : (m : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have e1 : (((n + m : ℕ)) : ℝ) = (n : ℝ) + m := by push_cast; ring
    have e2 : (((n - m : ℕ)) : ℝ) = (n : ℝ) - m := by rw [Nat.cast_sub hmn]
    obtain ⟨a1, a2, a3, a4⟩ := hsite m hm (n + m) (Or.inl e1)
    obtain ⟨b1, b2, b3, b4⟩ := hsite m hm (n - m) (Or.inr e2)
    have c1 : s ((n : ℝ) + m) = sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((n + m : ℕ)) : ℝ)) := by
      rw [← e1]; exact a1
    have c2 : w ((n : ℝ) + m) = epsHatOf D P c (n + m) ^ 2 := by rw [← e1]; exact a2
    have c4 : γ ((n : ℝ) + m) = deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((n + m : ℕ)) : ℝ)) /
          deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((n + m : ℕ)) : ℝ)) *
          (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((n + m : ℕ)) : ℝ)) / (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - s ((n : ℝ) + m)) := by
      rw [← e1]; exact a4
    have d1 : s ((n : ℝ) - m) = sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((n - m : ℕ)) : ℝ)) := by
      rw [← e2]; exact b1
    have d2 : w ((n : ℝ) - m) = epsHatOf D P c (n - m) ^ 2 := by rw [← e2]; exact b2
    have d4 : γ ((n : ℝ) - m) = deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((n - m : ℕ)) : ℝ)) /
          deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((n - m : ℕ)) : ℝ)) *
          (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((n - m : ℕ)) : ℝ)) / (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - s ((n : ℝ) - m)) := by
      rw [← e2]; exact b4
    rw [pair_summand_eqOf D P hc (n + m) x s w γ _ e1 c1 c2 a3 c4,
      pair_summand_eqOf D P hc (n - m) x s w γ _ e2 d1 d2 b3 d4]
  rw [Finset.sum_congr rfl hS] at hmain
  have hsplit : ∑ m ∈ Finset.Icc 1 M, (XiDetOf D P c (n + m) x + XiDetOf D P c (n - m) x) =
      ∑ m ∈ Finset.Icc 1 M, (driftTermOf D P c (n + m) x + driftTermOf D P c (n - m) x) +
        ∑ m ∈ Finset.Icc 1 M, (driftRemOf D P c (n + m) x + driftRemOf D P c (n - m) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold driftRemOf; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h2 : |∑ m ∈ Finset.Icc 1 M, (driftRemOf D P c (n + m) x + driftRemOf D P c (n - m) x)| ≤
      ∑ m ∈ Finset.Icc 1 M, (|driftRemOf D P c (n + m) x| + |driftRemOf D P c (n - m) x|) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => abs_add_le _ _)
  linarith


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_pair_sumOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_pair_sumOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
