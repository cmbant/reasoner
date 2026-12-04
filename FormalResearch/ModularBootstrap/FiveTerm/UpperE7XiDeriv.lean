module

public import Mathlib
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiDet
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7DeltaDeriv

/-!
# FIVE-U package E7, part 44: the `x`-derivative of `XiDet_k` away from its site

`logDetune_hasDerivAt`/`logDetune_deriv_bound`: for `D` differentiable at `y` with `D y ≠ 0`,
`∂_y log(1 + e²/D²) = -2 e² D'/(D (D² + e²))`, of size `≤ 2 e² |D'|/|D|³`.
`xiDet_hasDerivAt`/`xiDet_deriv_bound` (**a1 + a2**): for `0 ≤ x`, `0 ≤ χ̃_k`, `x ≠ χ̃_k`, `|ε'_k| ≤ 1/4`,
`D̂_k(x) ≠ 0` and `τ̂` differentiable at `x` with derivative `T`:
`|∂_x XiDet_k(x)| ≤ 12000 ε'_k² e^{-π|x-χ̃_k|} + 2 ε̃_k² |T|/|D̂_k(x)|³`.  Class: proved.
-/

@[expose] public section

open Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped

lemma logDetune_hasDerivAt {D : ℝ → ℝ} {D' y : ℝ} (e : ℝ) (hD : HasDerivAt D D' y) (h0 : D y ≠ 0) :
    HasDerivAt (fun t => Real.log (1 + e ^ 2 / D t ^ 2))
      (-2 * e ^ 2 * D' / (D y * (D y ^ 2 + e ^ 2))) y := by
  have hp : HasDerivAt (fun t => D t ^ 2) (2 * D y * D') y := by
    simpa [mul_comm, mul_assoc] using hD.fun_pow 2
  have hq := (hasDerivAt_const y (e ^ 2)).fun_div hp (pow_ne_zero 2 h0)
  have h1 := (hq.const_add 1)
  have hpos : 1 + e ^ 2 / D y ^ 2 ≠ 0 := by positivity
  refine (h1.log hpos).congr_deriv ?_
  have hD2 : D y ^ 2 + e ^ 2 ≠ 0 := by positivity
  field_simp
  ring

lemma logDetune_deriv_bound {D : ℝ → ℝ} {D' y : ℝ} (e : ℝ) (hD : HasDerivAt D D' y) (h0 : D y ≠ 0) :
    |deriv (fun t => Real.log (1 + e ^ 2 / D t ^ 2)) y| ≤ 2 * e ^ 2 * |D'| / |D y| ^ 3 := by
  rw [(logDetune_hasDerivAt e hD h0).deriv]
  have hp : 0 < |D y| := abs_pos.mpr h0
  have hD2 : 0 < D y ^ 2 := by positivity
  have hn : |-2 * e ^ 2 * D'| = 2 * e ^ 2 * |D'| := by
    rw [abs_mul, show |(-2 * e ^ 2)| = 2 * e ^ 2 by
      rw [abs_mul, abs_neg, abs_two, abs_of_nonneg (sq_nonneg e)]]
  have hd : |D y * (D y ^ 2 + e ^ 2)| = |D y| * (D y ^ 2 + e ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ D y ^ 2 + e ^ 2)]
  rw [abs_div, hn, hd]
  have hc : |D y| ^ 3 = |D y| * D y ^ 2 := by rw [pow_succ, sq_abs]; ring
  rw [hc]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [sq_nonneg e]

open FormalResearch.ModularBootstrap.Upper.Comb in
/-- `∂_x XiDet_k` away from the site (`x ≥ 0`, `χ̃_k ≥ 0`, `x ≠ χ̃_k`, `D̂_k(x) ≠ 0`). -/
lemma xiDet_hasDerivAt (P : UpperParams) (c : ℝ) (k : ℕ) {x T : ℝ} (hx : 0 ≤ x)
    (hχ : 0 ≤ chiTilde P.toCutoffParams c (k : ℝ))
    (hne : x ≠ chiTilde P.toCutoffParams c (k : ℝ)) (hε : |epsPrime P c k| ≤ 1 / 4)
    (hT : HasDerivAt (tauHat P.toCutoffParams c) T x) (h0 : dHat P c k x ≠ 0) :
    HasDerivAt (XiDet P c k)
      (π / 2 * (ddDetune (sin (π * epsPrime P c k / 2) ^ 2)
          (π * (x - chiTilde P.toCutoffParams c (k : ℝ)) / 2) +
        ddDetune (sin (π * epsPrime P c k / 2) ^ 2)
          (π * (x + chiTilde P.toCutoffParams c (k : ℝ)) / 2)) -
        -2 * epsTil P c k ^ 2 * T / (dHat P c k x * (dHat P c k x ^ 2 + epsTil P c k ^ 2))) x := by
  have h1 := deltaDetune_hasDerivAt hx hχ hne hε
  have hD : HasDerivAt (dHat P c k) T x := by
    unfold dHat; exact hT.sub_const _
  have h2 := logDetune_hasDerivAt (epsTil P c k) hD h0
  exact h1.sub h2

open FormalResearch.ModularBootstrap.Upper.Comb in
/-- **(a1 + a2)** `|∂_x XiDet_k(x)| ≤ 12000 ε'² (|x-χ̃_k|⁻³ + e^{-π|x-χ̃_k|}) + 2 ε̃² |T|/|D̂_k(x)|³`. -/
theorem xiDet_deriv_bound (P : UpperParams) (c : ℝ) (k : ℕ) {x T : ℝ} (hx : 0 ≤ x)
    (hχ : 0 ≤ chiTilde P.toCutoffParams c (k : ℝ))
    (hne : x ≠ chiTilde P.toCutoffParams c (k : ℝ)) (hε : |epsPrime P c k| ≤ 1 / 4)
    (hT : HasDerivAt (tauHat P.toCutoffParams c) T x) (h0 : dHat P c k x ≠ 0) :
    |deriv (XiDet P c k) x| ≤ 12000 * epsPrime P c k ^ 2 * (1 / |x - chiTilde P.toCutoffParams c (k : ℝ)| ^ 3 +
        exp (-(π * |x - chiTilde P.toCutoffParams c (k : ℝ)|))) +
      2 * epsTil P c k ^ 2 * |T| / |dHat P c k x| ^ 3 := by
  have hD : HasDerivAt (dHat P c k) T x := by
    unfold dHat; exact hT.sub_const _
  have h1 := deltaDetune_hasDerivAt hx hχ hne hε
  have h2 := logDetune_hasDerivAt (epsTil P c k) hD h0
  have hX : XiDet P c k = fun t => deltaDetune (chiTilde P.toCutoffParams c (k : ℝ)) (epsPrime P c k) t -
      Real.log (1 + epsTil P c k ^ 2 / dHat P c k t ^ 2) := rfl
  have hder : deriv (XiDet P c k) x = deriv (deltaDetune (chiTilde P.toCutoffParams c (k : ℝ)) (epsPrime P c k)) x -
      deriv (fun t => Real.log (1 + epsTil P c k ^ 2 / dHat P c k t ^ 2)) x := by
    rw [hX]; exact (h1.sub h2).deriv.trans (by rw [h1.deriv, h2.deriv])
  rw [hder]
  refine (abs_sub _ _).trans (add_le_add (deltaDetune_deriv_bound_gen hx hχ hne hε) ?_)
  exact logDetune_deriv_bound (epsTil P c k) hD h0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_deriv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_deriv_bound

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `∂_x XiDet_k` away from the site (`x ≥ 0`, `χ̃_k ≥ 0`, `x ≠ χ̃_k`, `D̂_k(x) ≠ 0`). -/
lemma xiDet_hasDerivAtOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) {x T : ℝ} (hx : 0 ≤ x)
    (hχ : 0 ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))
    (hne : x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) (hε : |epsPrimeOf D P c k| ≤ 1 / 4)
    (hT : HasDerivAt (tauHatOf D.toOuterTipDatum P.toCutoffParams c) T x) (h0 : dHatOf D P c k x ≠ 0) :
    HasDerivAt (XiDetOf D P c k)
      (π / 2 * (ddDetune (sin (π * epsPrimeOf D P c k / 2) ^ 2)
          (π * (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) / 2) +
        ddDetune (sin (π * epsPrimeOf D P c k / 2) ^ 2)
          (π * (x + chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) / 2)) -
        -2 * epsTilOf D P c k ^ 2 * T / (dHatOf D P c k x * (dHatOf D P c k x ^ 2 + epsTilOf D P c k ^ 2))) x := by
  have h1 := deltaDetune_hasDerivAt hx hχ hne hε
  have hD : HasDerivAt (dHatOf D P c k) T x := by
    unfold dHatOf; exact hT.sub_const _
  have h2 := logDetune_hasDerivAt (epsTilOf D P c k) hD h0
  exact h1.sub h2

open FormalResearch.ModularBootstrap.Upper.Comb in

/-- **(a1 + a2)** `|∂_x XiDet_k(x)| ≤ 12000 ε'² (|x-χ̃_k|⁻³ + e^{-π|x-χ̃_k|}) + 2 ε̃² |T|/|D̂_k(x)|³`. -/
theorem xiDet_deriv_boundOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) {x T : ℝ} (hx : 0 ≤ x)
    (hχ : 0 ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ))
    (hne : x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) (hε : |epsPrimeOf D P c k| ≤ 1 / 4)
    (hT : HasDerivAt (tauHatOf D.toOuterTipDatum P.toCutoffParams c) T x) (h0 : dHatOf D P c k x ≠ 0) :
    |deriv (XiDetOf D P c k) x| ≤ 12000 * epsPrimeOf D P c k ^ 2 * (1 / |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ^ 3 +
        exp (-(π * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|))) +
      2 * epsTilOf D P c k ^ 2 * |T| / |dHatOf D P c k x| ^ 3 := by
  have hD : HasDerivAt (dHatOf D P c k) T x := by
    unfold dHatOf; exact hT.sub_const _
  have h1 := deltaDetune_hasDerivAt hx hχ hne hε
  have h2 := logDetune_hasDerivAt (epsTilOf D P c k) hD h0
  have hX : XiDetOf D P c k = fun t => deltaDetune (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) (epsPrimeOf D P c k) t -
      Real.log (1 + epsTilOf D P c k ^ 2 / dHatOf D P c k t ^ 2) := rfl
  have hder : deriv (XiDetOf D P c k) x = deriv (deltaDetune (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) (epsPrimeOf D P c k)) x -
      deriv (fun t => Real.log (1 + epsTilOf D P c k ^ 2 / dHatOf D P c k t ^ 2)) x := by
    rw [hX]; exact (h1.sub h2).deriv.trans (by rw [h1.deriv, h2.deriv])
  rw [hder]
  refine (abs_sub _ _).trans (add_le_add (deltaDetune_deriv_bound_gen hx hχ hne hε) ?_)
  exact logDetune_deriv_bound (epsTilOf D P c k) hD h0


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_deriv_boundOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_deriv_boundOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
