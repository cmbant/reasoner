module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.ChartInputs

/-!
# Paper J, `lem:tha-global-count` in Lean, part 1: from labels to gaps (elementary pieces)

Source: Paper J `app_thmA.tex`, Lemma `lem:tha-global-count` ("Global spectral brackets"), last paragraph: "the matrix has exactly `N+1` simple eigenvalues, so these `N+1` disjoint brackets exhaust them
...; the upper Lipschitz bound on `S_0` gives the asserted distance in energy".  This file contains the elementary real-variable steps that turn the labelled quantisation of the eigenvalues
(`|phase(X_k) - pi h (k + 1/2)| <= C h^2`) and an upper Lipschitz bound of the phase into a lower bound of the gap `X_k - X_{k+1}`; the labels themselves and the assembly are in
`TheoremA/GlobalCountCores.lean`, the Lipschitz bound of the action in `TheoremA/GlobalCountLip.lean`.

## Proved here (axiom-pinned)

* `muS0_sub_le`: the slope of `mu_0` of a soft chart is at most `Cmu0` on `|alpha| <= delta_0` (field `mu0_slope`), hence `mu_0(b) - mu_0(a) <= Cmu0 (b - a)` for `a <= b`.
* `soft_pair_gap`: two eigenvalues `x_1 > x_2` of consecutive indices `k, k+1` in the window `|x - X_s^+| <= delta_0` of a soft chart, with the labelled soft rule of `PropThaW2` (3)
  (`mu_0 + sum_s h^{2s} mu_{2s} = (k + 1/2) h + O(h^2)`), satisfy `h - 2 (C_c + (q/2) C_mu) h^2 <= C_mu0 (x_1 - x_2)`.
* `bulk_pair_gap`: the same for a phase `S` with an upper Lipschitz constant `Lam` and labels `|S(x) - pi h (k + 1/2)| <= C h^2`.
* `pair_gap_abstract`: the three-region case analysis (upper soft window, bulk range, lower soft window, with the overlaps of the cover) for two eigenvalues at distance `< e`.

## Differences from the paper

The paper gets the labels from the sign change of the Casoratian on each bracket; here the labels are inputs of this file (soft: `PropThaW2` (3); bulk: see `GlobalCountCores.lean`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Set Finset FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts

variable {Par : Type*} [TopologicalSpace Par]

/-- **The slope of `mu_0` is at most `Cmu0` on the window** (`mu0_slope`, `mu0_deriv`): `mu_0(b) - mu_0(a) <= Cmu0 (b - a)` for `-delta_0 <= a <= b <= delta_0`. -/
theorem muS0_sub_le {Fz : SymbolFamily Par} {P : Set Par} {m q : ℕ} {U V : ℝ → ℝ → ℝ} {Lm : ℝ → ℝ}
    (C : SoftEdgeChart Fz P m q U V Lm) {p : Par} (hp : p ∈ P) {a b : ℝ} (ha : |a| ≤ C.δ0) (hb : |b| ≤ C.δ0) (hab : a ≤ b) :
    C.muS 0 p b - C.muS 0 p a ≤ C.Cmu0 * (b - a) := by
  have hdiff : Differentiable ℝ (C.muS 0 p) := ((C.mu0_deriv p hp).1).differentiable one_ne_zero
  have hD : Convex ℝ (Icc (-C.δ0) C.δ0) := convex_Icc _ _
  refine hD.image_sub_le_mul_sub_of_deriv_le (f := C.muS 0 p) hdiff.continuous.continuousOn hdiff.differentiableOn
    (fun x hx => ?_) a ⟨(abs_le.mp ha).1, (abs_le.mp ha).2⟩ b ⟨(abs_le.mp hb).1, (abs_le.mp hb).2⟩ hab
  rw [interior_Icc] at hx
  exact (C.mu0_slope p hp x (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)).2

/-- **Two consecutive soft eigenvalues are `>= c h` apart** (soft window of one chart): `x_2 < x_1` in `|x - X_s^+| <= delta_0` with the labelled rule
`mu_0(alpha) + sum_{s <= q/2} h^{2s} mu_{2s}(alpha) = (k + 1/2) h + O(h^2)` (`alpha = X_s^+ - x`) at `x_1` (index `k`) and `x_2` (index `k+1`) gives
`h - 2 (C_c + (q/2) C_mu) h^2 <= C_mu0 (x_1 - x_2)`. -/
theorem soft_pair_gap {Fz : SymbolFamily Par} {P : Set Par} {m q : ℕ} {U V : ℝ → ℝ → ℝ} {Lm : ℝ → ℝ}
    (C : SoftEdgeChart Fz P m q U V Lm) {p : Par} (hp : p ∈ P) {h Cc x1 x2 : ℝ} {k : ℕ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hx1 : |x1 - Fz.bandHi p| ≤ C.δ0) (hx2 : |x2 - Fz.bandHi p| ≤ C.δ0) (hlt : x2 < x1)
    (hl1 : |(C.muS 0 p (Fz.bandHi p - x1) + ∑ s ∈ Finset.Icc 1 (q / 2), h ^ (2 * s) * C.muS s p (Fz.bandHi p - x1)) - ((k : ℝ) + 1 / 2) * h|
      ≤ Cc * h ^ 2)
    (hl2 : |(C.muS 0 p (Fz.bandHi p - x2) + ∑ s ∈ Finset.Icc 1 (q / 2), h ^ (2 * s) * C.muS s p (Fz.bandHi p - x2)) - (((k + 1 : ℕ) : ℝ) + 1 / 2) * h|
      ≤ Cc * h ^ 2) :
    h - 2 * (Cc + ((q / 2 : ℕ) : ℝ) * C.Cmu) * h ^ 2 ≤ C.Cmu0 * (x1 - x2) := by
  have hα1 : |Fz.bandHi p - x1| ≤ C.δ0 := by rw [abs_sub_comm]; exact hx1
  have hα2 : |Fz.bandHi p - x2| ≤ C.δ0 := by rw [abs_sub_comm]; exact hx2
  have hmono := muS0_sub_le C hp hα1 hα2 (by linarith)
  have hsum : ∀ α : ℝ, |α| ≤ C.δ0 →
      |∑ s ∈ Finset.Icc 1 (q / 2), h ^ (2 * s) * C.muS s p α| ≤ ((q / 2 : ℕ) : ℝ) * C.Cmu * h ^ 2 := by
    intro α hα
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ s ∈ Finset.Icc 1 (q / 2), |h ^ (2 * s) * C.muS s p α| ≤ C.Cmu * h ^ 2 := by
      intro s hs
      have hs1 := (Finset.mem_Icc.mp hs).1
      have hs2 := (Finset.mem_Icc.mp hs).2
      rw [abs_mul, abs_of_pos (pow_pos hh0 _)]
      have hb := C.muS_bd s (Finset.mem_Icc.mpr ⟨by omega, hs2⟩) p hp α hα
      have hpw : h ^ (2 * s) ≤ h ^ 2 := pow_le_pow_of_le_one hh0.le hh1 (by omega)
      calc h ^ (2 * s) * |C.muS s p α| ≤ h ^ 2 * C.Cmu :=
            mul_le_mul hpw hb (abs_nonneg _) (by positivity)
        _ = C.Cmu * h ^ 2 := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]
    nlinarith only [le_refl (((q / 2 : ℕ) : ℝ) * (C.Cmu * h ^ 2))]
  have hs1 := hsum _ hα1
  have hs2 := hsum _ hα2
  have e1 := abs_le.mp hl1
  have e2 := abs_le.mp hl2
  have e3 := abs_le.mp hs1
  have e4 := abs_le.mp hs2
  have hcast : (((k + 1 : ℕ) : ℝ) + 1 / 2) = (k : ℝ) + 1 / 2 + 1 := by push_cast; ring
  rw [hcast] at e2
  have hexp : C.Cmu0 * ((Fz.bandHi p - x2) - (Fz.bandHi p - x1)) = C.Cmu0 * (x1 - x2) := by ring
  rw [hexp] at hmono
  nlinarith only [hmono, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

/-- **Two consecutive bulk eigenvalues are `>= c h` apart**: a phase `S` with `|S(x) - S(y)| <= Lam |x - y|` on `[a, b]` and labels `|S(x_k) - pi h (k + 1/2)| <= C h^2`
at `x_1` (index `k`) and `x_2` (index `k+1`) gives `pi h - 2 C h^2 <= Lam (x_1 - x_2)`. -/
theorem bulk_pair_gap {S : ℝ → ℝ} {Lam h Cl x1 x2 : ℝ} {k : ℕ}
    (hlip : S x2 - S x1 ≤ Lam * (x1 - x2))
    (hl1 : |S x1 - Real.pi * h * ((k : ℝ) + 1 / 2)| ≤ Cl * h ^ 2)
    (hl2 : |S x2 - Real.pi * h * (((k + 1 : ℕ) : ℝ) + 1 / 2)| ≤ Cl * h ^ 2) :
    Real.pi * h - 2 * Cl * h ^ 2 ≤ Lam * (x1 - x2) := by
  have e1 := abs_le.mp hl1
  have e2 := abs_le.mp hl2
  have hcast : (((k + 1 : ℕ) : ℝ) + 1 / 2) = (k : ℝ) + 1 / 2 + 1 := by push_cast; ring
  rw [hcast] at e2
  nlinarith only [hlip, e1.1, e1.2, e2.1, e2.2]

/-- **The three-region case analysis** (the cover by the upper soft window, the bulk range `[Jlo, Jhi]` and the lower soft window): `x > y` are two numbers, each in the bulk range,
or above `Jhi` within `delta_u` of `bhi`, or below `Jlo` within `delta_l` of `blo`; `e` is a margin of the cover (`Jhi - e >= bhi - delta_u`, `Jlo + e <= blo + delta_l`).  If a gap `>= c h` holds
whenever both numbers lie in one window, then `x - y >= c h` (given `c h <= e`): either `x - y >= e`, or both numbers lie in a common region. -/
theorem pair_gap_abstract {x y Jlo Jhi bhi blo du dl e c h : ℝ} (hxy : y < x) (hJ : Jlo ≤ Jhi)
    (hmu : bhi - du ≤ Jhi - e) (hml : Jlo + e ≤ blo + dl)
    (covx : (Jlo ≤ x ∧ x ≤ Jhi) ∨ (Jhi < x ∧ |x - bhi| ≤ du) ∨ (x < Jlo ∧ |x - blo| ≤ dl))
    (covy : (Jlo ≤ y ∧ y ≤ Jhi) ∨ (Jhi < y ∧ |y - bhi| ≤ du) ∨ (y < Jlo ∧ |y - blo| ≤ dl))
    (hup : |x - bhi| ≤ du → |y - bhi| ≤ du → c * h ≤ x - y)
    (hlo : |x - blo| ≤ dl → |y - blo| ≤ dl → c * h ≤ x - y)
    (hbulk : Jlo ≤ y → x ≤ Jhi → c * h ≤ x - y) (hce : c * h ≤ e) : c * h ≤ x - y := by
  by_cases hbig : e ≤ x - y
  · linarith
  replace hbig := not_le.mp hbig
  by_cases hA : Jhi < x
  · -- `x` above the bulk range: both in the upper window
    have hx : |x - bhi| ≤ du := by
      rcases covx with h1 | h1 | h1
      · linarith [h1.2]
      · exact h1.2
      · linarith [h1.1]
    refine hup hx ?_
    have hy1 : bhi - du ≤ y := by linarith
    have hy2 : y ≤ bhi + du := by linarith [(abs_le.mp hx).2]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · replace hA := not_lt.mp hA
    by_cases hC : x < Jlo
    · -- `x` below the bulk range: both in the lower window
      have hx : |x - blo| ≤ dl := by
        rcases covx with h1 | h1 | h1
        · linarith [h1.1]
        · linarith [h1.1]
        · exact h1.2
      refine hlo hx ?_
      rcases covy with h1 | h1 | h1
      · linarith [h1.1]
      · linarith [h1.1]
      · exact h1.2
    · replace hC := not_lt.mp hC
      by_cases hy : Jlo ≤ y
      · exact hbulk hy hA
      · replace hy := not_le.mp hy
        have hy' : |y - blo| ≤ dl := by
          rcases covy with h1 | h1 | h1
          · linarith [h1.1]
          · linarith [h1.1]
          · exact h1.2
        have hx2 : |x - blo| ≤ dl := by
          have := abs_le.mp hy'
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact hlo hx2 hy'

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.muS0_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.muS0_sub_le

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.soft_pair_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.soft_pair_gap

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulk_pair_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bulk_pair_gap

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.pair_gap_abstract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.pair_gap_abstract

end FormalResearch.JacobiEigenvectors.TheoremA

end
