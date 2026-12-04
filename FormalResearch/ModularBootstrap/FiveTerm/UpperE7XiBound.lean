module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiDet
public import FormalResearch.ModularBootstrap.Upper.Ramped.CombToAiryPair
public import FormalResearch.ModularBootstrap.Upper.Ramped.CombToAiryNearSum

/-!
# FIVE-U package E7, part 18: pointwise bounds for the pair detuning `XiDet` (E7.7b)

For the pair `k` with site `y = χ̃_k`, width `ε = ε'_k`, `m = τ̂'(y)`, `ε̃ = ε m`, `d = x - y`, `D̂ = τ̂(x) - τ̂(y)`
and `T = ε̃²/(D̂² + ε̃²)` (the TeX's `T_k(s)`):

* **far** (`|d| ≥ 1/10`, `xiDet_far`): `|XiDet| ≤ C ε² e^{-π|d|} + ε̃²/D̂²`;
* **near** (`|d| ≤ 1/10`, `xiDet_near`): `|XiDet| ≤ C_R ε² e^{-π|d|} + 2(3 L|d|/c_τ + 2ε² + |d|) T`,
  where `τ̂' ≥ c_τ` and `τ̂'` is `L`-Lipschitz on an interval containing `x, y`, and `L|d| ≤ c_τ/10`.

`C`, `C_R` are absolute (Paper I: `deltaDetune_le_of_dist_ge`, `detuneRem_bounds`, `near_log_bound`).
Both reduce `XiDet` to the first-order drift `T·|d|` (the TeX's `T_k (τ̂''/τ̂')(x - χ'_k)`) plus exponentially small terms.
Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.Upper.Comb

/-- `ε̃_k = τ̂'(χ̃_k) ε'_k`. -/
lemma epsTil_eq (P : UpperParams) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    epsTil P c k = deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (k : ℝ)) * epsPrime P c k := by
  have hl : lam c ≠ 0 := (lam_pos7 hc).ne'
  unfold epsTil epsHat sigmaHat
  rw [deriv_div_const]
  field_simp

/-- Linear approximation with a Lipschitz derivative. -/
lemma lin_approx {f g : ℝ → ℝ} {a b L : ℝ} (hL0 : 0 ≤ L) (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hL : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |g t - g s| ≤ L * |t - s|) {x y : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) : |f x - f y - g y * (x - y)| ≤ L * (x - y) ^ 2 := by
  have hsub : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
  have key := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => f t - g y * t) (f' := fun t => g t - g y) (C := L * |x - y|) (s := uIcc x y)
    (x := y) (y := x)
    (fun t ht => ((hf t (hsub ht)).sub ((hasDerivAt_id t).const_mul (g y))).congr_deriv (by simp) |>.hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      refine (hL t (hsub ht) y hy).trans (mul_le_mul_of_nonneg_left ?_ ?_)
      · rw [mem_uIcc] at ht
        rw [abs_le]
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;>
          linarith [le_abs_self (x - y), neg_abs_le (x - y)]
      · exact hL0)
    (right_mem_uIcc) (left_mem_uIcc)
  simp only [Real.norm_eq_abs] at key
  calc |f x - f y - g y * (x - y)| = |(f x - g y * x) - (f y - g y * y)| := by ring_nf
    _ ≤ L * |x - y| * |x - y| := key
    _ = L * (x - y) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]


/-- **Far pair**: `|XiDet| ≤ C ε² e^{-π|d|} + ε̃²/D̂²` for `|x - χ̃_k| ≥ 1/10`. -/
theorem xiDet_far : ∃ C : ℝ, 0 < C ∧ ∀ (P : UpperParams) {c : ℝ} {k : ℕ} {x : ℝ}, 0 < x →
    0 ≤ chiTilde P.toCutoffParams c (k : ℝ) → 1 / 10 ≤ |x - chiTilde P.toCutoffParams c (k : ℝ)| →
    0 ≤ epsPrime P c k → epsPrime P c k ≤ 1 / 8 →
    |XiDet P c k x| ≤ C * epsPrime P c k ^ 2 * Real.exp (-π * |x - chiTilde P.toCutoffParams c (k : ℝ)|) +
      epsTil P c k ^ 2 / dHat P c k x ^ 2 := by
  obtain ⟨C, hC, h⟩ := deltaDetune_le_of_dist_ge (d₀ := 1 / 10) (by norm_num)
  refine ⟨C, hC, fun P c k x hx hy hd h0 h8 => ?_⟩
  have hxy : x ≠ chiTilde P.toCutoffParams c (k : ℝ) := by
    intro e; rw [e, sub_self, abs_zero] at hd; norm_num at hd
  have hδ := h hy hx.le hd h0 h8
  obtain ⟨hδ0, -⟩ := deltaDetune_bounds_universal hy hx.le hxy h0 h8
  have hv : 0 ≤ epsTil P c k ^ 2 / dHat P c k x ^ 2 := by positivity
  have hl0 : 0 ≤ Real.log (1 + epsTil P c k ^ 2 / dHat P c k x ^ 2) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (1 + epsTil P c k ^ 2 / dHat P c k x ^ 2) ≤ epsTil P c k ^ 2 / dHat P c k x ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + epsTil P c k ^ 2 / dHat P c k x ^ 2 by linarith)
    linarith
  have hE : 0 ≤ C * epsPrime P c k ^ 2 * Real.exp (-π * |x - chiTilde P.toCutoffParams c (k : ℝ)|) := by positivity
  unfold XiDet
  rw [abs_le]
  constructor <;> linarith

/-- **Near pair**: `|XiDet| ≤ C_R ε² e^{-π|d|} + 2(3 L|d|/c_τ + 2ε² + |d|) T`, `T = ε̃²/(D̂² + ε̃²)`. -/
theorem xiDet_near : ∃ CR : ℝ, 0 < CR ∧ ∀ (P : UpperParams) {c : ℝ}, 0 < c → ∀ {k : ℕ} {x a b L cτ : ℝ},
    0 < cτ → 0 ≤ L → (∀ t ∈ Icc a b, DifferentiableAt ℝ (tauHat P.toCutoffParams c) t) →
    (∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |deriv (tauHat P.toCutoffParams c) t - deriv (tauHat P.toCutoffParams c) s| ≤
      L * |t - s|) →
    (∀ t ∈ Icc a b, cτ ≤ deriv (tauHat P.toCutoffParams c) t) → x ∈ Icc a b →
    chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc a b → xiStar / 2 ≤ x → xiStar ≤ chiTilde P.toCutoffParams c (k : ℝ) →
    x ≠ chiTilde P.toCutoffParams c (k : ℝ) → |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ 1 / 10 →
    L * |x - chiTilde P.toCutoffParams c (k : ℝ)| ≤ cτ / 10 → 0 < epsPrime P c k → epsPrime P c k ≤ 1 / 8 →
    |XiDet P c k x| ≤ CR * epsPrime P c k ^ 2 * Real.exp (-π * |x - chiTilde P.toCutoffParams c (k : ℝ)|) +
      2 * (3 * (L * |x - chiTilde P.toCutoffParams c (k : ℝ)| / cτ) + 2 * epsPrime P c k ^ 2 +
        |x - chiTilde P.toCutoffParams c (k : ℝ)|) * nearT (epsTil P c k) (dHat P c k x) := by
  obtain ⟨CR, hCR, hR⟩ := detuneRem_bounds
  refine ⟨CR, hCR, fun P c hc k x a b L cτ hcτ hL0 hdiff hLip hder hx hy hxs hys hxy hd hLd he0 he8 => ?_⟩
  set y := chiTilde P.toCutoffParams c (k : ℝ) with hydef
  set ε := epsPrime P c k with hε
  set m := deriv (tauHat P.toCutoffParams c) y with hm
  have hm0 : cτ ≤ m := hder y hy
  have hmpos : 0 < m := lt_of_lt_of_le hcτ hm0
  have hxpos : 0 < x := by linarith [xiStar_pos]
  have hypos : 0 < y := by linarith [xiStar_pos]
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hlin := lin_approx hL0 (fun t ht => (hdiff t ht).hasDerivAt) hLip hx hy
  set D := dHat P c k x with hDdef
  have hD : D = tauHat P.toCutoffParams c x - tauHat P.toCutoffParams c y := rfl
  set ϑ : ℝ := D / ((x - y) * m) - 1 with hϑdef
  have hDeq : D = (x - y) * m * (1 + ϑ) := by
    rw [hϑdef]; field_simp; ring
  have hϑ : |ϑ| ≤ L * |x - y| / cτ := by
    have e1 : ϑ = (D - m * (x - y)) / ((x - y) * m) := by rw [hϑdef]; field_simp
    rw [e1, abs_div, abs_mul, abs_of_pos hmpos, div_le_div_iff₀ (by positivity) hcτ]
    have : |D - m * (x - y)| ≤ L * (x - y) ^ 2 := by
      have := hlin
      rw [hD]; convert this using 2
    calc |D - m * (x - y)| * cτ ≤ L * (x - y) ^ 2 * cτ := by gcongr
      _ = L * |x - y| * (|x - y| * cτ) := by rw [← sq_abs]; ring
      _ ≤ L * |x - y| * (|x - y| * m) := by gcongr
  have hϑ1 : |ϑ| ≤ 1 / 10 := by
    refine hϑ.trans ?_
    rw [div_le_iff₀ hcτ]; linarith
  have hnl := near_log_bound (x := x) (y := y) (m := m) (ϑ := ϑ) (ε := ε) hmpos hxy hd he0 he8 hϑ1
  have hεt : epsTil P c k = ε * m := by rw [epsTil_eq P hc k]; ring
  have hA : epsTil P c k ^ 2 / D ^ 2 = (ε * m) ^ 2 / ((x - y) * m * (1 + ϑ)) ^ 2 := by
    rw [hεt, hDeq]
  have hT : nearT (epsTil P c k) D = nearT (ε * m) ((x - y) * m * (1 + ϑ)) := by rw [hεt, hDeq]
  have hdelta := deltaDetune_eq_add hypos.le hxpos.le hxy he0.le he8
  obtain ⟨hR0, hR1⟩ := hR hxs hys he0.le he8
  have hT0 := nearT_nonneg (epsTil P c k) D
  have hcoef : 2 * (3 * |ϑ| + 2 * ε ^ 2 + |x - y|) ≤
      2 * (3 * (L * |x - y| / cτ) + 2 * ε ^ 2 + |x - y|) := by linarith
  have hX : XiDet P c k x = (Real.log (1 + pairB y ε x) - Real.log (1 + epsTil P c k ^ 2 / D ^ 2)) +
      detuneRem y ε x := by
    unfold XiDet
    rw [← hDdef, hdelta]; ring
  rw [hX]
  calc _ ≤ |Real.log (1 + pairB y ε x) - Real.log (1 + epsTil P c k ^ 2 / D ^ 2)| + |detuneRem y ε x| :=
        abs_add_le _ _
    _ ≤ 2 * (3 * |ϑ| + 2 * ε ^ 2 + |x - y|) * nearT (epsTil P c k) D + CR * ε ^ 2 * Real.exp (-π * |x - y|) := by
        rw [hA, hT, abs_of_nonneg hR0]
        linarith [hnl, hR1]
    _ ≤ _ := by
        rw [add_comm]
        gcongr

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_near

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_far

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- `ε̃_k = τ̂'(χ̃_k) ε'_k`. -/
lemma epsTil_eqOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    epsTilOf D P c k = deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) * epsPrimeOf D P c k := by
  have hl : lam c ≠ 0 := (lam_pos7 hc).ne'
  unfold epsTilOf epsHatOf sigmaHatOf
  rw [deriv_div_const]
  field_simp


/-- **Far pair**: `|XiDet| ≤ C ε² e^{-π|d|} + ε̃²/D̂²` for `|x - χ̃_k| ≥ 1/10`. -/
theorem xiDet_farOf (D : UpperDatum) : ∃ C : ℝ, 0 < C ∧ ∀ (P : UpperParams) {c : ℝ} {k : ℕ} {x : ℝ}, 0 < x →
    0 ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) → 1 / 10 ≤ |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| →
    0 ≤ epsPrimeOf D P c k → epsPrimeOf D P c k ≤ 1 / 8 →
    |XiDetOf D P c k x| ≤ C * epsPrimeOf D P c k ^ 2 * Real.exp (-π * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|) +
      epsTilOf D P c k ^ 2 / dHatOf D P c k x ^ 2 := by
  obtain ⟨C, hC, h⟩ := deltaDetune_le_of_dist_ge (d₀ := 1 / 10) (by norm_num)
  refine ⟨C, hC, fun P c k x hx hy hd h0 h8 => ?_⟩
  have hxy : x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) := by
    intro e; rw [e, sub_self, abs_zero] at hd; norm_num at hd
  have hδ := h hy hx.le hd h0 h8
  obtain ⟨hδ0, -⟩ := deltaDetune_bounds_universal hy hx.le hxy h0 h8
  have hv : 0 ≤ epsTilOf D P c k ^ 2 / dHatOf D P c k x ^ 2 := by positivity
  have hl0 : 0 ≤ Real.log (1 + epsTilOf D P c k ^ 2 / dHatOf D P c k x ^ 2) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (1 + epsTilOf D P c k ^ 2 / dHatOf D P c k x ^ 2) ≤ epsTilOf D P c k ^ 2 / dHatOf D P c k x ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + epsTilOf D P c k ^ 2 / dHatOf D P c k x ^ 2 by linarith)
    linarith
  have hE : 0 ≤ C * epsPrimeOf D P c k ^ 2 * Real.exp (-π * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|) := by positivity
  unfold XiDetOf
  rw [abs_le]
  constructor <;> linarith


/-- **Near pair**: `|XiDet| ≤ C_R ε² e^{-π|d|} + 2(3 L|d|/c_τ + 2ε² + |d|) T`, `T = ε̃²/(D̂² + ε̃²)`. -/
theorem xiDet_nearOf (D : UpperDatum) : ∃ CR : ℝ, 0 < CR ∧ ∀ (P : UpperParams) {c : ℝ}, 0 < c → ∀ {k : ℕ} {x a b L cτ : ℝ},
    0 < cτ → 0 ≤ L → (∀ t ∈ Icc a b, DifferentiableAt ℝ (tauHatOf D.toOuterTipDatum P.toCutoffParams c) t) →
    (∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) t - deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) s| ≤
      L * |t - s|) →
    (∀ t ∈ Icc a b, cτ ≤ deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) t) → x ∈ Icc a b →
    chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc a b → xiStar / 2 ≤ x → xiStar ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) →
    x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) → |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ 1 / 10 →
    L * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| ≤ cτ / 10 → 0 < epsPrimeOf D P c k → epsPrimeOf D P c k ≤ 1 / 8 →
    |XiDetOf D P c k x| ≤ CR * epsPrimeOf D P c k ^ 2 * Real.exp (-π * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|) +
      2 * (3 * (L * |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)| / cτ) + 2 * epsPrimeOf D P c k ^ 2 +
        |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)|) * nearT (epsTilOf D P c k) (dHatOf D P c k x) := by
  obtain ⟨CR, hCR, hR⟩ := detuneRem_bounds
  refine ⟨CR, hCR, fun P c hc k x a b L cτ hcτ hL0 hdiff hLip hder hx hy hxs hys hxy hd hLd he0 he8 => ?_⟩
  set y := chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) with hydef
  set ε := epsPrimeOf D P c k with hε
  set m := deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) y with hm
  have hm0 : cτ ≤ m := hder y hy
  have hmpos : 0 < m := lt_of_lt_of_le hcτ hm0
  have hxpos : 0 < x := by linarith [xiStar_pos]
  have hypos : 0 < y := by linarith [xiStar_pos]
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hlin := lin_approx hL0 (fun t ht => (hdiff t ht).hasDerivAt) hLip hx hy
  set Dd := dHatOf D P c k x with hDdef
  have hD : Dd = tauHatOf D.toOuterTipDatum P.toCutoffParams c x - tauHatOf D.toOuterTipDatum P.toCutoffParams c y := rfl
  set ϑ : ℝ := Dd / ((x - y) * m) - 1 with hϑdef
  have hDeq : Dd = (x - y) * m * (1 + ϑ) := by
    rw [hϑdef]; field_simp; ring
  have hϑ : |ϑ| ≤ L * |x - y| / cτ := by
    have e1 : ϑ = (Dd - m * (x - y)) / ((x - y) * m) := by rw [hϑdef]; field_simp
    rw [e1, abs_div, abs_mul, abs_of_pos hmpos, div_le_div_iff₀ (by positivity) hcτ]
    have : |Dd - m * (x - y)| ≤ L * (x - y) ^ 2 := by
      have := hlin
      rw [hD]; convert this using 2
    calc |Dd - m * (x - y)| * cτ ≤ L * (x - y) ^ 2 * cτ := by gcongr
      _ = L * |x - y| * (|x - y| * cτ) := by rw [← sq_abs]; ring
      _ ≤ L * |x - y| * (|x - y| * m) := by gcongr
  have hϑ1 : |ϑ| ≤ 1 / 10 := by
    refine hϑ.trans ?_
    rw [div_le_iff₀ hcτ]; linarith
  have hnl := near_log_bound (x := x) (y := y) (m := m) (ϑ := ϑ) (ε := ε) hmpos hxy hd he0 he8 hϑ1
  have hεt : epsTilOf D P c k = ε * m := by rw [epsTil_eqOf D P hc k]; ring
  have hA : epsTilOf D P c k ^ 2 / Dd ^ 2 = (ε * m) ^ 2 / ((x - y) * m * (1 + ϑ)) ^ 2 := by
    rw [hεt, hDeq]
  have hT : nearT (epsTilOf D P c k) Dd = nearT (ε * m) ((x - y) * m * (1 + ϑ)) := by rw [hεt, hDeq]
  have hdelta := deltaDetune_eq_add hypos.le hxpos.le hxy he0.le he8
  obtain ⟨hR0, hR1⟩ := hR hxs hys he0.le he8
  have hT0 := nearT_nonneg (epsTilOf D P c k) Dd
  have hcoef : 2 * (3 * |ϑ| + 2 * ε ^ 2 + |x - y|) ≤
      2 * (3 * (L * |x - y| / cτ) + 2 * ε ^ 2 + |x - y|) := by linarith
  have hX : XiDetOf D P c k x = (Real.log (1 + pairB y ε x) - Real.log (1 + epsTilOf D P c k ^ 2 / Dd ^ 2)) +
      detuneRem y ε x := by
    unfold XiDetOf
    rw [← hDdef, hdelta]; ring
  rw [hX]
  calc _ ≤ |Real.log (1 + pairB y ε x) - Real.log (1 + epsTilOf D P c k ^ 2 / Dd ^ 2)| + |detuneRem y ε x| :=
        abs_add_le _ _
    _ ≤ 2 * (3 * |ϑ| + 2 * ε ^ 2 + |x - y|) * nearT (epsTilOf D P c k) Dd + CR * ε ^ 2 * Real.exp (-π * |x - y|) := by
        rw [hA, hT, abs_of_nonneg hR0]
        linarith [hnl, hR1]
    _ ≤ _ := by
        rw [add_comm]
        gcongr


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_farOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_farOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_nearOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_nearOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
