module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PieceMomB

/-!
# FIVE-U package E7, part 85: `|L g| ≲ C^2-norm(g) / c` from the second-order Euler-Maclaurin bound (item (B), reduction)

`PieceL2Bound P` is the one remaining analytic statement of item (B) (the Euler-Maclaurin bound for the second-order remainder
`g₂ = g - g(ξ_*) - (g'(ξ_*)/τ̂'(ξ_*)) (τ̂ - τ̂(ξ_*))` of a `C²` function, see the TeX proof of `cts:shifted-langer`, smooth-kernel
Euler-Maclaurin with the tip term; Paper II, `E7_WORKING_NOTES.md`, run 21-24 blocks).  Everything else is proved:
`pieceYc_le` (`ξ_* < Y_c ≤ ξ_* + 1`) and `pieceL_bound`: under `PieceL2Bound P`, `|L g| ≤ C Cg / c` for every `g` that is `C²` near `[ξ_*, ξ_* + 1]`
with `|g'|, |g''| ≤ Cg` there, from `pieceL_taylor` and `pieceL_tau`.  Class: proved under the explicit hypothesis `PieceL2Bound P`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE2 FormalResearch.ModularBootstrap.Upper.Comb

/-- The open interval around `[ξ_*, ξ_* + 1]` on which kernels are assumed `C²`. -/
noncomputable def kerWin : Set ℝ := Ioo (xiStar / 2) (xiStar + 2)

/-- **Second-order Euler-Maclaurin bound (open analytic input of item (B)).**  For `c` large, `|d| ≤ c^{-1/3}`, and every `g` that is `C²` on `kerWin`
with `|g'|, |g''| ≤ Cg` on `[ξ_*, ξ_* + 1]`, the functional `L = pieceL` kills the first-order Taylor part in the chart `τ̂` up to `O(Cg / c)`:
`|L g₂| ≤ B Cg / c`, `g₂ = g - g(ξ_*) - (g'(ξ_*)/τ̂'(ξ_*)) (τ̂ - τ̂(ξ_*))`.  Proof route: midpoint rule on the cells `k = 2..2N`
(`em_cell_C1`, `β_k ≲ λ² k^{-2/3}`), `χ̃`-versus-`χ^sh` difference, tip piece on `(ξ_*, χ^sh_1]`. -/
def PieceL2Bound (P : UpperParams) : Prop :=
  ∃ B c1 : ℝ, 0 ≤ B ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
    ∀ (g : ℝ → ℝ) (Cg : ℝ), 0 ≤ Cg → ContDiffOn ℝ 2 g kerWin →
      (∀ y ∈ Icc xiStar (xiStar + 1), |deriv g y| ≤ Cg ∧ |deriv (deriv g) y| ≤ Cg) →
      |pieceL P c d (fun y => g y - g xiStar - deriv g xiStar / deriv (tauHat P.toCutoffParams c) xiStar *
        (tauHat P.toCutoffParams c y - tauHat P.toCutoffParams c xiStar))| ≤ B * Cg / c

lemma xiStar_mem_kerWin {y : ℝ} (h1 : xiStar ≤ y) (h2 : y ≤ xiStar + 1) : y ∈ kerWin := by
  have := xiStar_pos
  exact ⟨by linarith, by linarith⟩

/-- `ξ_* < Y_c ≤ ξ_* + 1` (for `ν_0 ≤ k_tip/10`, `c` large). -/
theorem pieceYc_le (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    xiStar < pieceYc P c ∧ pieceYc P c ≤ xiStar + 1 := by
  obtain ⟨K, hK, c1s, hc1s, hsz⟩ := chiSh_sizes P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨max c1s (max (20 / kTip) (2 / P.ν0)), le_trans hc1s (le_max_left _ _), fun c hc => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans hc
  have hc20 : 20 / kTip ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc1 : 1 ≤ c := le_trans hc1s hcs
  have hc0 : 0 < c := by linarith
  have hkc : 20 ≤ kTip * c := by rw [div_le_iff₀ hk] at hc20; linarith
  have hNr : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hν10 : P.ν0 * c ≤ kTip * c / 10 := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    linarith
  have hN0 : (0 : ℝ) ≤ (Nsplit P c : ℝ) := Nat.cast_nonneg _
  have hcν : 2 / P.ν0 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hNg := nsplit_ge_half P hcν
  have hN1 : (1 : ℝ) ≤ (Nsplit P c : ℝ) := by
    have h2 : 2 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcν; linarith
    linarith
  have ha1 : (1 : ℝ) ≤ 2 * (Nsplit P c : ℝ) + 1 / 2 := by linarith
  have ha2 : 2 * (Nsplit P c : ℝ) + 1 / 2 ≤ kTip / 4 * c := by nlinarith only [hNr, hν10, hkc, hk, hc0]
  have := hsz c hcs _ ha1 ha2
  exact ⟨this.1, by have := this.2.2.2.1; unfold pieceYc; linarith⟩

/-- **`|L g| ≲ Cg / c`** under `PieceL2Bound`. -/
theorem pieceL_bound (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (hL2 : PieceL2Bound P) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      ∀ (g : ℝ → ℝ) (Cg : ℝ), 0 ≤ Cg → ContDiffOn ℝ 2 g kerWin →
        (∀ y ∈ Icc xiStar (xiStar + 1), |deriv g y| ≤ Cg ∧ |deriv (deriv g) y| ≤ Cg) →
        |pieceL P c d g| ≤ C * Cg / c := by
  obtain ⟨B, c1b, hB, hc1b, hbd⟩ := hL2
  obtain ⟨Ct, c1t, hCt, hc1t, htau⟩ := pieceL_tau P hν
  obtain ⟨Md, c1d, hMd, hc1d, hder⟩ := tauHat_deriv_xiStar P.toCutoffParams
  obtain ⟨c1y, hc1y, hy⟩ := pieceYc_le P.toCutoffParams hν
  have hKd := P.Kδ_pos
  have hν0 := P.ν0_pos
  refine ⟨B + 2 * Ct, max (max (max c1b c1t) (max c1d c1y)) (max (2 * Md + 1) (max ((16 * P.Kδ) ^ 2 + 1) (2 / P.ν0))),
    by positivity, ?_, fun c hc d hd hd3 g Cg hCg hg2 hgb => ?_⟩
  · exact hc1b.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcb, hct⟩, hcd, hcy⟩, hcM, hc4, hcν⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  obtain ⟨hdiffτ, hdτ⟩ := hder c hcd
  obtain ⟨hm1, hm2, hLt⟩ := htau c hct d hd hd3
  obtain ⟨hY0, hY1⟩ := hy c hcy
  -- the chart slope
  have ht1 : |deriv (tauHat P.toCutoffParams c) xiStar - 1| ≤ 1 / 2 := by
    refine hdτ.trans ?_
    rw [div_le_iff₀ hc0]; linarith
  have ht2 : 1 / 2 ≤ deriv (tauHat P.toCutoffParams c) xiStar := by
    have := (abs_le.mp ht1).1; linarith
  have ht3 : deriv (tauHat P.toCutoffParams c) xiStar ≤ 3 / 2 := by
    have := (abs_le.mp ht1).2; linarith
  -- `g` near `ξ_*`
  have hgdiff : DifferentiableAt ℝ g xiStar :=
    ((hg2.differentiableOn (by norm_num)).differentiableAt
      (Ioo_mem_nhds (by have := xiStar_pos; linarith) (by linarith [xiStar_pos]) : kerWin ∈ 𝓝 xiStar))
  have hgcont : ContinuousOn g (Icc xiStar (xiStar + 1)) :=
    (hg2.continuousOn).mono (fun y hy => xiStar_mem_kerWin hy.1 hy.2)
  -- integrability of `2 M_c' g` on `(ξ_*, Y_c]`
  have hgint : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y * g y)
      (Ioc xiStar (pieceYc P.toCutoffParams c)) := by
    have hI : IntegrableOn (fun y => 2 * deriv (Mc P.toCutoffParams c) y) (Icc xiStar (pieceYc P.toCutoffParams c)) :=
      (integrableOn_Icc_iff_integrableOn_Ioc (ha := eNorm_ne_top)).mpr hm1
    have hgc : ContinuousOn g (Icc xiStar (pieceYc P.toCutoffParams c)) :=
      hgcont.mono (fun y hy => ⟨hy.1, hy.2.trans hY1⟩)
    exact (hI.mul_continuousOn hgc isCompact_Icc).mono_set Ioc_subset_Icc_self
  -- Taylor reduction
  have hN : 1 ≤ Nsplit P.toCutoffParams c := by
    have hNg := nsplit_ge_half P.toCutoffParams hcν
    have h2 : 2 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcν; linarith
    have : P.toCutoffParams.ν0 = P.ν0 := rfl
    rw [this] at hNg
    have : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by linarith
    exact_mod_cast this
  have htay := pieceL_taylor P d hc1' hc4 hN (g := g) (ψ := tauHat P.toCutoffParams c)
    (t := deriv (tauHat P.toCutoffParams c) xiStar) hdiffτ.hasDerivAt hgdiff hgint hm2 hm1
  have hg2b := hbd c hcb d hd hd3 g Cg hCg hg2 hgb
  have hg1 : |deriv g xiStar| ≤ Cg := (hgb xiStar ⟨le_rfl, by linarith⟩).1
  have hdiv : |deriv g xiStar / deriv (tauHat P.toCutoffParams c) xiStar| ≤ 2 * Cg := by
    rw [abs_div, abs_of_pos (by linarith : 0 < deriv (tauHat P.toCutoffParams c) xiStar), div_le_iff₀ (by linarith)]
    nlinarith only [hg1, ht2, hCg]
  rw [htay]
  have e1 : |deriv g xiStar / deriv (tauHat P.toCutoffParams c) xiStar *
      pieceL P c d (tauHat P.toCutoffParams c)| ≤ 2 * Cg * (Ct * c⁻¹) := by
    rw [abs_mul]
    exact mul_le_mul hdiv hLt (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ?_
  have e2 : B * Cg / c + 2 * Cg * (Ct * c⁻¹) = (B + 2 * Ct) * Cg / c := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  linarith only [hg2b, e1, e2]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceYc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceYc_le

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_bound

/-- **`|F_K| ≤ C / c`** on `[ξ_*/2, ξ_* + 1]`, under `PieceL2Bound` (the kernel `𝒦(x, ·)` has `|∂_y 𝒦|, |∂_y² 𝒦| ≤ C₀` there). -/
theorem pieceFK_bound (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (hL2 : PieceL2Bound P) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      ∀ x ∈ Icc (xiStar / 2) (xiStar + 1), |pieceFK P c d x| ≤ C / c := by
  obtain ⟨C, c1, hC, hc1, hb⟩ := pieceL_bound P hν hL2
  obtain ⟨C0, hC0, hK⟩ := langerK_deriv_bounds 1 one_pos
  have hxs := xiStar_pos
  refine ⟨C * C0, c1, by positivity, hc1, fun c hc d hd hd3 x hx => ?_⟩
  have hx0 : 0 < x := by linarith [hx.1]
  have hkd : ∀ y ∈ Icc xiStar (xiStar + 1), |deriv (langerK x) y| ≤ C0 ∧ |deriv (deriv (langerK x)) y| ≤ C0 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hK x hx y hy.1
    have hy1 : (1 : ℝ) ≤ 1 + y := by linarith [hy.1]
    constructor
    · refine h1.trans ?_
      rw [div_le_iff₀ (by linarith)]; nlinarith
    · refine h2.trans ?_
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (1 + y - 1), mul_nonneg hC0.le (sq_nonneg (1 + y))]
  have hcd : ContDiffOn ℝ 2 (langerK x) kerWin :=
    (contDiffOn_langerK 2 hx0).mono (fun y hy => by have := hy.1; show 0 < y; linarith)
  have := hb c hc d hd hd3 (langerK x) C0 hC0.le hcd hkd
  rw [pieceFK_eq_pieceL]
  have e : C * C0 / c = C * C0 / c := rfl
  exact this

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceFK_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceFK_bound

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Second-order Euler-Maclaurin bound (open analytic input of item (B)).**  For `c` large, `|d| ≤ c^{-1/3}`, and every `g` that is `C²` on `kerWin`
with `|g'|, |g''| ≤ Cg` on `[ξ_*, ξ_* + 1]`, the functional `L = pieceL` kills the first-order Taylor part in the chart `τ̂` up to `O(Cg / c)`:
`|L g₂| ≤ B Cg / c`, `g₂ = g - g(ξ_*) - (g'(ξ_*)/τ̂'(ξ_*)) (τ̂ - τ̂(ξ_*))`.  Proof route: midpoint rule on the cells `k = 2..2N`
(`em_cell_C1`, `β_k ≲ λ² k^{-2/3}`), `χ̃`-versus-`χ^sh` difference, tip piece on `(ξ_*, χ^sh_1]`. -/
def PieceL2BoundOf (D : OuterTipDatum) (P : UpperParams) : Prop :=
  ∃ B c1 : ℝ, 0 ≤ B ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
    ∀ (g : ℝ → ℝ) (Cg : ℝ), 0 ≤ Cg → ContDiffOn ℝ 2 g kerWin →
      (∀ y ∈ Icc xiStar (xiStar + 1), |deriv g y| ≤ Cg ∧ |deriv (deriv g) y| ≤ Cg) →
      |pieceLOf D P c d (fun y => g y - g xiStar - deriv g xiStar / deriv (tauHatOf D P.toCutoffParams c) xiStar *
        (tauHatOf D P.toCutoffParams c y - tauHatOf D P.toCutoffParams c xiStar))| ≤ B * Cg / c


/-- `ξ_* < Y_c ≤ ξ_* + 1` (for `ν_0 ≤ k_tip/10`, `c` large). -/
theorem pieceYc_leOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    xiStar < pieceYcOf D P c ∧ pieceYcOf D P c ≤ xiStar + 1 := by
  obtain ⟨K, hK, c1s, hc1s, hsz⟩ := chiShOf_sizes D.toOuterStripDatum P
  have hk := kTip_pos
  have hν0 := P.ν0_pos
  refine ⟨max c1s (max (20 / kTip) (2 / P.ν0)), le_trans hc1s (le_max_left _ _), fun c hc => ?_⟩
  have hcs : c1s ≤ c := (le_max_left _ _).trans hc
  have hc20 : 20 / kTip ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hc1 : 1 ≤ c := le_trans hc1s hcs
  have hc0 : 0 < c := by linarith
  have hkc : 20 ≤ kTip * c := by rw [div_le_iff₀ hk] at hc20; linarith
  have hNr : (Nsplit P c : ℝ) ≤ P.ν0 * c := Nat.floor_le (by positivity)
  have hν10 : P.ν0 * c ≤ kTip * c / 10 := by
    have := mul_le_mul_of_nonneg_right hν hc0.le
    linarith
  have hN0 : (0 : ℝ) ≤ (Nsplit P c : ℝ) := Nat.cast_nonneg _
  have hcν : 2 / P.ν0 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hNg := nsplit_ge_half P hcν
  have hN1 : (1 : ℝ) ≤ (Nsplit P c : ℝ) := by
    have h2 : 2 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcν; linarith
    linarith
  have ha1 : (1 : ℝ) ≤ 2 * (Nsplit P c : ℝ) + 1 / 2 := by linarith
  have ha2 : 2 * (Nsplit P c : ℝ) + 1 / 2 ≤ kTip / 4 * c := by nlinarith only [hNr, hν10, hkc, hk, hc0]
  have := hsz c hcs _ ha1 ha2
  exact ⟨this.1, by have := this.2.2.2.1; unfold pieceYcOf; linarith⟩


/-- **`|L g| ≲ Cg / c`** under `PieceL2Bound`. -/
theorem pieceL_boundOf (D : OuterTipDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (hL2 : PieceL2BoundOf D P) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      ∀ (g : ℝ → ℝ) (Cg : ℝ), 0 ≤ Cg → ContDiffOn ℝ 2 g kerWin →
        (∀ y ∈ Icc xiStar (xiStar + 1), |deriv g y| ≤ Cg ∧ |deriv (deriv g) y| ≤ Cg) →
        |pieceLOf D P c d g| ≤ C * Cg / c := by
  obtain ⟨B, c1b, hB, hc1b, hbd⟩ := hL2
  obtain ⟨Ct, c1t, hCt, hc1t, htau⟩ := pieceL_tauOf D P hν
  obtain ⟨Md, c1d, hMd, hc1d, hder⟩ := tauHat_deriv_xiStarOf D P.toCutoffParams
  obtain ⟨c1y, hc1y, hy⟩ := pieceYc_leOf D P.toCutoffParams hν
  have hKd := P.Kδ_pos
  have hν0 := P.ν0_pos
  refine ⟨B + 2 * Ct, max (max (max c1b c1t) (max c1d c1y)) (max (2 * Md + 1) (max ((16 * P.Kδ) ^ 2 + 1) (2 / P.ν0))),
    by positivity, ?_, fun c hc d hd hd3 g Cg hCg hg2 hgb => ?_⟩
  · exact hc1b.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨hcb, hct⟩, hcd, hcy⟩, hcM, hc4, hcν⟩ := hc
  have hc1' : 1 < c := by nlinarith [sq_nonneg (16 * P.Kδ)]
  have hc0 : 0 < c := by linarith
  obtain ⟨hdiffτ, hdτ⟩ := hder c hcd
  obtain ⟨hm1, hm2, hLt⟩ := htau c hct d hd hd3
  obtain ⟨hY0, hY1⟩ := hy c hcy
  -- the chart slope
  have ht1 : |deriv (tauHatOf D P.toCutoffParams c) xiStar - 1| ≤ 1 / 2 := by
    refine hdτ.trans ?_
    rw [div_le_iff₀ hc0]; linarith
  have ht2 : 1 / 2 ≤ deriv (tauHatOf D P.toCutoffParams c) xiStar := by
    have := (abs_le.mp ht1).1; linarith
  have ht3 : deriv (tauHatOf D P.toCutoffParams c) xiStar ≤ 3 / 2 := by
    have := (abs_le.mp ht1).2; linarith
  -- `g` near `ξ_*`
  have hgdiff : DifferentiableAt ℝ g xiStar :=
    ((hg2.differentiableOn (by norm_num)).differentiableAt
      (Ioo_mem_nhds (by have := xiStar_pos; linarith) (by linarith [xiStar_pos]) : kerWin ∈ 𝓝 xiStar))
  have hgcont : ContinuousOn g (Icc xiStar (xiStar + 1)) :=
    (hg2.continuousOn).mono (fun y hy => xiStar_mem_kerWin hy.1 hy.2)
  -- integrability of `2 M_c' g` on `(ξ_*, Y_c]`
  have hgint : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y * g y)
      (Ioc xiStar (pieceYcOf D P.toCutoffParams c)) := by
    have hI : IntegrableOn (fun y => 2 * deriv (McOf D.toOuterStripDatum P.toCutoffParams c) y) (Icc xiStar (pieceYcOf D P.toCutoffParams c)) :=
      (integrableOn_Icc_iff_integrableOn_Ioc (ha := eNorm_ne_top)).mpr hm1
    have hgc : ContinuousOn g (Icc xiStar (pieceYcOf D P.toCutoffParams c)) :=
      hgcont.mono (fun y hy => ⟨hy.1, hy.2.trans hY1⟩)
    exact (hI.mul_continuousOn hgc isCompact_Icc).mono_set Ioc_subset_Icc_self
  -- Taylor reduction
  have hN : 1 ≤ Nsplit P.toCutoffParams c := by
    have hNg := nsplit_ge_half P.toCutoffParams hcν
    have h2 : 2 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hcν; linarith
    have : P.toCutoffParams.ν0 = P.ν0 := rfl
    rw [this] at hNg
    have : (1 : ℝ) ≤ (Nsplit P.toCutoffParams c : ℝ) := by linarith
    exact_mod_cast this
  have htay := pieceL_taylorOf D P d hc1' hc4 hN (g := g) (ψ := tauHatOf D P.toCutoffParams c)
    (t := deriv (tauHatOf D P.toCutoffParams c) xiStar) hdiffτ.hasDerivAt hgdiff hgint hm2 hm1
  have hg2b := hbd c hcb d hd hd3 g Cg hCg hg2 hgb
  have hg1 : |deriv g xiStar| ≤ Cg := (hgb xiStar ⟨le_rfl, by linarith⟩).1
  have hdiv : |deriv g xiStar / deriv (tauHatOf D P.toCutoffParams c) xiStar| ≤ 2 * Cg := by
    rw [abs_div, abs_of_pos (by linarith : 0 < deriv (tauHatOf D P.toCutoffParams c) xiStar), div_le_iff₀ (by linarith)]
    nlinarith only [hg1, ht2, hCg]
  rw [htay]
  have e1 : |deriv g xiStar / deriv (tauHatOf D P.toCutoffParams c) xiStar *
      pieceLOf D P c d (tauHatOf D P.toCutoffParams c)| ≤ 2 * Cg * (Ct * c⁻¹) := by
    rw [abs_mul]
    exact mul_le_mul hdiv hLt (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ?_
  have e2 : B * Cg / c + 2 * Cg * (Ct * c⁻¹) = (B + 2 * Ct) * Cg / c := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  linarith only [hg2b, e1, e2]


/-- **`|F_K| ≤ C / c`** on `[ξ_*/2, ξ_* + 1]`, under `PieceL2Bound` (the kernel `𝒦(x, ·)` has `|∂_y 𝒦|, |∂_y² 𝒦| ≤ C₀` there). -/
theorem pieceFK_boundOf (D : OuterTipDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (hL2 : PieceL2BoundOf D P) :
    ∃ C c1 : ℝ, 0 ≤ C ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 → |d| ≤ c ^ (-(1 / 3) : ℝ) →
      ∀ x ∈ Icc (xiStar / 2) (xiStar + 1), |pieceFKOf D P c d x| ≤ C / c := by
  obtain ⟨C, c1, hC, hc1, hb⟩ := pieceL_boundOf D P hν hL2
  obtain ⟨C0, hC0, hK⟩ := langerK_deriv_bounds 1 one_pos
  have hxs := xiStar_pos
  refine ⟨C * C0, c1, by positivity, hc1, fun c hc d hd hd3 x hx => ?_⟩
  have hx0 : 0 < x := by linarith [hx.1]
  have hkd : ∀ y ∈ Icc xiStar (xiStar + 1), |deriv (langerK x) y| ≤ C0 ∧ |deriv (deriv (langerK x)) y| ≤ C0 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hK x hx y hy.1
    have hy1 : (1 : ℝ) ≤ 1 + y := by linarith [hy.1]
    constructor
    · refine h1.trans ?_
      rw [div_le_iff₀ (by linarith)]; nlinarith
    · refine h2.trans ?_
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (1 + y - 1), mul_nonneg hC0.le (sq_nonneg (1 + y))]
  have hcd : ContDiffOn ℝ 2 (langerK x) kerWin :=
    (contDiffOn_langerK 2 hx0).mono (fun y hy => by have := hy.1; show 0 < y; linarith)
  have := hb c hc d hd hd3 (langerK x) C0 hC0.le hcd hkd
  rw [pieceFK_eq_pieceLOf D]
  have e : C * C0 / c = C * C0 / c := rfl
  exact this


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceYc_leOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceYc_leOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceL_boundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceL_boundOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceFK_boundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceFK_boundOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
