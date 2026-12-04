module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7PairGlue

/-!
# FIVE-U package E7, part 28: drift cancellation with inexact weights (E7.8b (c), paired range)

`xiDet_pair_sum_w`: as `xiDet_pair_sum`, but the weight function `w` (`WeightHyp`) matches the true widths `ε̂_j²` only up to
`|w(j) - ε̂_j²| ≤ J_m s'(n)²` for `j = n ± m` (E8's bridge across `N` and across `n_0`).  The mismatch costs
`C λ s'(n) ∑_m J_m / m` (`fpair_W_lip`, `ScaleHyp.dist_right/left`).  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped

lemma term_w_lip {u V W : ℝ} (hu : u ≠ 0) (hW : 0 ≤ W) (hV : 0 ≤ V) :
    |fpair u V - fpair u W| ≤ |V - W| / |u| := by
  rcases lt_or_gt_of_ne hu with h | h
  · have h1 := fpair_W_lip (u := -u) (neg_pos.2 h) hW hV
    have e1 := fpair_neg (-u) V
    have e2 := fpair_neg (-u) W
    rw [neg_neg] at e1 e2
    rw [e1, e2, abs_of_neg h]
    have : -fpair (-u) V - -fpair (-u) W = -(fpair (-u) V - fpair (-u) W) := by ring
    rw [this, abs_neg]; exact h1
  · rw [abs_of_pos h]; exact fpair_W_lip h hW hV

lemma term_eq_fpair (g s X W : ℝ) :
    g * (W / ((s - X) ^ 2 + W) * (X - s)) = g * fpair (X - s) W := by
  unfold fpair
  have : (s - X) ^ 2 = (X - s) ^ 2 := by ring
  rw [this]; ring

lemma site_term_eq (P : UpperParams) {c : ℝ} (hc : 0 < c) (j : ℕ) (x : ℝ) (s γ : ℝ → ℝ) (a : ℝ) (haj : (j : ℝ) = a)
    (hs : s a = sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (j : ℝ))) (hD : dHat P c j x ≠ 0)
    (hγ : γ a = deriv (deriv (tauHat P.toCutoffParams c)) (chiTilde P.toCutoffParams c (j : ℝ)) /
          deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (j : ℝ)) *
          (x - chiTilde P.toCutoffParams c (j : ℝ)) / (sigmaHat P.toCutoffParams c x - s a)) :
    γ a * (epsHat P c j ^ 2 / ((s a - sigmaHat P.toCutoffParams c x) ^ 2 + epsHat P c j ^ 2) *
        (sigmaHat P.toCutoffParams c x - s a)) = driftTerm P c j x := by
  subst haj
  rw [driftTerm_eq P hc j x hD, hγ, hs]

lemma side_err {g G s X V W B δ : ℝ} (hg : |g| ≤ G) (hV : 0 ≤ V) (hW : 0 ≤ W) (hδ : 0 < δ)
    (hu : δ ≤ |X - s|) (hB : |V - W| ≤ B) :
    |g * (V / ((s - X) ^ 2 + V) * (X - s)) - g * (W / ((s - X) ^ 2 + W) * (X - s))| ≤ G * B / δ := by
  rw [term_eq_fpair, term_eq_fpair, ← mul_sub, abs_mul]
  have hu0 : X - s ≠ 0 := fun h => by rw [h, abs_zero] at hu; linarith
  have h1 := term_w_lip hu0 hW hV
  have hG : 0 ≤ G := (abs_nonneg _).trans hg
  have hup : 0 < |X - s| := lt_of_lt_of_le hδ hu
  calc |g| * |fpair (X - s) V - fpair (X - s) W| ≤ G * (B / δ) := by
        refine mul_le_mul hg ?_ (abs_nonneg _) hG
        refine h1.trans ?_
        calc |V - W| / |X - s| ≤ B / |X - s| := div_le_div_of_nonneg_right hB hup.le
          _ ≤ B / δ := div_le_div_of_nonneg_left ((abs_nonneg _).trans hB) hδ hu
    _ = G * B / δ := by ring

lemma site_diff (P : UpperParams) {c : ℝ} (hc : 0 < c) (j : ℕ) (x : ℝ) (s γ w : ℝ → ℝ) (a : ℝ) (haj : (j : ℝ) = a)
    {G B δ : ℝ} (hs : s a = sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (j : ℝ))) (hD : dHat P c j x ≠ 0)
    (hγ : γ a = deriv (deriv (tauHat P.toCutoffParams c)) (chiTilde P.toCutoffParams c (j : ℝ)) /
          deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (j : ℝ)) *
          (x - chiTilde P.toCutoffParams c (j : ℝ)) / (sigmaHat P.toCutoffParams c x - s a))
    (hw0 : 0 ≤ w a) (hw : |w a - epsHat P c j ^ 2| ≤ B) (hg : |γ a| ≤ G) (hδ : 0 < δ)
    (hd : δ ≤ |sigmaHat P.toCutoffParams c x - s a|) :
    |driftTerm P c j x - γ a * (w a / ((s a - sigmaHat P.toCutoffParams c x) ^ 2 + w a) *
        (sigmaHat P.toCutoffParams c x - s a))| ≤ G * B / δ := by
  rw [← site_term_eq P hc j x s γ a haj hs hD hγ]
  exact side_err hg (sq_nonneg _) hw0 hδ hd (by rw [abs_sub_comm]; exact hw)

theorem xiDet_pair_sum_w {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 1 ≤ c0) :
    ∃ C n1 : ℝ, 0 ≤ C ∧ ∀ (P : UpperParams) {c : ℝ}, 0 < c → ∀ (s s1 s2 s3 w w1 w2 γ : ℝ → ℝ) (J : ℕ → ℝ),
      ScaleHyp s s1 s2 s3 C0 → WeightHyp w w1 w2 C0 → ∀ (n M : ℕ) (x Wb : ℝ), n1 ≤ (n : ℝ) → 1 ≤ M →
      2 * (M : ℝ) ≤ n → s ((n : ℝ) - 1 / 2) ≤ sigmaHat P.toCutoffParams c x →
      sigmaHat P.toCutoffParams c x ≤ s ((n : ℝ) + 1 / 2) → w n / (s1 n) ^ 2 ≤ Wb → Wb ≤ c0 →
      |γ n| ≤ C0 * lam c → (∀ m ∈ Finset.Icc 1 M, 0 ≤ J m) →
      (∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, ((j : ℝ) = n + m ∨ (j : ℝ) = n - m) →
        s j = sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (j : ℝ)) ∧
        dHat P c j x ≠ 0 ∧ |w j - epsHat P c j ^ 2| ≤ J m * s1 n ^ 2 ∧
        γ j = deriv (deriv (tauHat P.toCutoffParams c)) (chiTilde P.toCutoffParams c (j : ℝ)) /
          deriv (tauHat P.toCutoffParams c) (chiTilde P.toCutoffParams c (j : ℝ)) *
          (x - chiTilde P.toCutoffParams c (j : ℝ)) / (sigmaHat P.toCutoffParams c x - s j)) →
      (∀ m ∈ Finset.Icc 1 M, |γ ((n : ℝ) + m) - γ n| ≤ C0 * lam c * m / n ∧
        |γ ((n : ℝ) - m) - γ n| ≤ C0 * lam c * m / n) →
      |∑ m ∈ Finset.Icc 1 M, (XiDet P c (n + m) x + XiDet P c (n - m) x)| ≤
        C * lam c * s1 n * Wb + ∑ m ∈ Finset.Icc 1 M, (|driftRem P c (n + m) x| + |driftRem P c (n - m) x|) +
          C * lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, J m / m := by
  obtain ⟨C, n1, hC, hG⟩ := pair_drift_gamma (C0 := C0) (c0 := c0) hC0 hc0
  refine ⟨C + 8 * C0 * Real.exp C0, n1, by positivity, ?_⟩
  intro P c hc s s1 s2 s3 w w1 w2 γ J hs hw n M x Wb hn hM hMn hx1 hx2 hWb hWbc hγ0 hJ hsite hγ
  have hl := (lam_pos7 hc).le
  have hmain := hG s s1 s2 s3 w w1 w2 (fun _ => 0) γ hs hw n M (sigmaHat P.toCutoffParams c x) Wb (lam c) hn hM hMn
    hx1 hx2 hWb hWbc hl hγ0 (fun m hm => ⟨by simp, by simp, (hγ m hm).1, (hγ m hm).2⟩)
  simp only [add_zero, mul_one, abs_zero, mul_zero, zero_div, Finset.sum_const_zero] at hmain
  set X := sigmaHat P.toCutoffParams c x with hX
  have hn3 : (2 : ℝ) ≤ n := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hs1 : 0 < s1 n := hs.pos n (by linarith)
  have hE0 := Real.exp_pos C0
  have hEn : 0 < Real.exp (-C0) / 2 := by positivity
  -- per-`m` comparison
  have hper : ∀ m ∈ Finset.Icc 1 M,
      |(driftTerm P c (n + m) x + driftTerm P c (n - m) x) -
        (γ ((n : ℝ) + m) * (w ((n : ℝ) + m) / ((s ((n : ℝ) + m) - X) ^ 2 + w ((n : ℝ) + m)) *
            (X - s ((n : ℝ) + m))) +
          γ ((n : ℝ) - m) * (w ((n : ℝ) - m) / ((s ((n : ℝ) - m) - X) ^ 2 + w ((n : ℝ) - m)) *
            (X - s ((n : ℝ) - m))))| ≤
        8 * C0 * Real.exp C0 * lam c * s1 n * (J m / m) := by
    intro m hm
    have hm1 := Finset.mem_Icc.1 hm
    have hmM : (m : ℝ) ≤ M := by exact_mod_cast hm1.2
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1.1
    have hmn : m ≤ n := by
      have : (m : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hmn2 : (m : ℝ) ≤ n / 2 := by linarith
    have e1 : (((n + m : ℕ)) : ℝ) = (n : ℝ) + m := by push_cast; ring
    have e2 : (((n - m : ℕ)) : ℝ) = (n : ℝ) - m := by rw [Nat.cast_sub hmn]
    obtain ⟨a1, a3, a2, a4⟩ := hsite m hm (n + m) (Or.inl e1)
    obtain ⟨b1, b3, b2, b4⟩ := hsite m hm (n - m) (Or.inr e2)
    have s1r : s ((n : ℝ) + m) = sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (((n + m : ℕ)) : ℝ)) := by
      rw [← e1]; exact a1
    have s2r : s ((n : ℝ) - m) = sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (((n - m : ℕ)) : ℝ)) := by
      rw [← e2]; exact b1
    have dR := ScaleHyp.dist_right hs hn3 hm1' hmn2 hx2
    have dL := ScaleHyp.dist_left hs hn3 hm1' hmn2 hx1
    have δ0 : 0 < Real.exp (-C0) / 2 * m * s1 n := by positivity
    have wp1 := hw.pos ((n : ℝ) + m) (by linarith)
    have wp2 := hw.pos ((n : ℝ) - m) (by linarith)
    have hcm : C0 * lam c * m / n ≤ C0 * lam c := by
      rw [div_le_iff₀ hn0]
      nlinarith [mul_nonneg hC0 hl, mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ n by linarith) (mul_nonneg hC0 hl)]
    have g1 : |γ ((n : ℝ) + m)| ≤ 2 * (C0 * lam c) := by
      have h := (hγ m hm).1
      have := abs_add_le (γ n) (γ ((n : ℝ) + m) - γ n)
      rw [add_sub_cancel] at this
      linarith
    have g2 : |γ ((n : ℝ) - m)| ≤ 2 * (C0 * lam c) := by
      have h := (hγ m hm).2
      have := abs_add_le (γ n) (γ ((n : ℝ) - m) - γ n)
      rw [add_sub_cancel] at this
      linarith
    have r1 := site_diff P hc (n + m) x s γ w ((n : ℝ) + m) e1 (B := J m * s1 n ^ 2) s1r a3 (by rw [← e1]; exact a4) wp1.le
      (by rw [← e1]; exact a2) g1 δ0 (by rw [abs_of_neg (by linarith)]; linarith)
    have r2 := site_diff P hc (n - m) x s γ w ((n : ℝ) - m) e2 (B := J m * s1 n ^ 2) s2r b3 (by rw [← e2]; exact b4) wp2.le
      (by rw [← e2]; exact b2) g2 δ0 (by rw [abs_of_pos (by linarith)]; linarith)
    have hq : 2 * (C0 * lam c) * (J m * s1 n ^ 2) / (Real.exp (-C0) / 2 * m * s1 n) =
        4 * C0 * Real.exp C0 * lam c * s1 n * (J m / m) := by
      have : Real.exp (-C0) = (Real.exp C0)⁻¹ := Real.exp_neg C0
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      rw [this]; field_simp; ring
    rw [hq] at r1 r2
    calc _ = |(driftTerm P c (n + m) x - γ ((n : ℝ) + m) * (w ((n : ℝ) + m) / ((s ((n : ℝ) + m) - X) ^ 2 +
              w ((n : ℝ) + m)) * (X - s ((n : ℝ) + m)))) +
            (driftTerm P c (n - m) x - γ ((n : ℝ) - m) * (w ((n : ℝ) - m) / ((s ((n : ℝ) - m) - X) ^ 2 +
              w ((n : ℝ) - m)) * (X - s ((n : ℝ) - m))))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have hsum := Finset.abs_sum_le_sum_abs (fun m => (driftTerm P c (n + m) x + driftTerm P c (n - m) x) -
        (γ ((n : ℝ) + m) * (w ((n : ℝ) + m) / ((s ((n : ℝ) + m) - X) ^ 2 + w ((n : ℝ) + m)) * (X - s ((n : ℝ) + m))) +
          γ ((n : ℝ) - m) * (w ((n : ℝ) - m) / ((s ((n : ℝ) - m) - X) ^ 2 + w ((n : ℝ) - m)) * (X - s ((n : ℝ) - m))))) (Finset.Icc 1 M)
  rw [Finset.sum_sub_distrib] at hsum
  have hsum2 := hsum.trans (Finset.sum_le_sum hper)
  have e3 : ∑ m ∈ Finset.Icc 1 M, 8 * C0 * Real.exp C0 * lam c * s1 n * (J m / m) =
      8 * C0 * Real.exp C0 * lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, J m / m := by rw [Finset.mul_sum]
  rw [e3] at hsum2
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
  have h3 := abs_sub_abs_le_abs_sub (∑ m ∈ Finset.Icc 1 M, (driftTerm P c (n + m) x + driftTerm P c (n - m) x))
    (∑ m ∈ Finset.Icc 1 M, (γ ((n : ℝ) + m) * (w ((n : ℝ) + m) / ((s ((n : ℝ) + m) - X) ^ 2 + w ((n : ℝ) + m)) * (X - s ((n : ℝ) + m))) +
          γ ((n : ℝ) - m) * (w ((n : ℝ) - m) / ((s ((n : ℝ) - m) - X) ^ 2 + w ((n : ℝ) - m)) * (X - s ((n : ℝ) - m)))))
  have hJs : 0 ≤ ∑ m ∈ Finset.Icc 1 M, J m / m :=
    Finset.sum_nonneg fun m hm => div_nonneg (hJ m hm) (Nat.cast_nonneg m)
  have hls : 0 ≤ lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, J m / m := by positivity
  have hWb0 : 0 ≤ Wb := le_trans (div_nonneg (hw.pos n (by linarith)).le (by positivity)) hWb
  have hex : 0 ≤ 8 * C0 * Real.exp C0 * lam c * s1 n * Wb := by positivity
  have hC1 : 0 ≤ C * (lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, J m / m) := mul_nonneg hC hls
  nlinarith [h2, h3, hsum2, hmain, hls, hex, hC1]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_pair_sum_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_pair_sum_w

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

lemma site_term_eqOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (j : ℕ) (x : ℝ) (s γ : ℝ → ℝ) (a : ℝ) (haj : (j : ℝ) = a)
    (hs : s a = sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ))) (hD : dHatOf D P c j x ≠ 0)
    (hγ : γ a = deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) /
          deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) *
          (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) / (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - s a)) :
    γ a * (epsHatOf D P c j ^ 2 / ((s a - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ^ 2 + epsHatOf D P c j ^ 2) *
        (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - s a)) = driftTermOf D P c j x := by
  subst haj
  rw [driftTerm_eqOf D P hc j x hD, hγ, hs]


lemma site_diffOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (j : ℕ) (x : ℝ) (s γ w : ℝ → ℝ) (a : ℝ) (haj : (j : ℝ) = a)
    {G B δ : ℝ} (hs : s a = sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ))) (hD : dHatOf D P c j x ≠ 0)
    (hγ : γ a = deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) /
          deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) *
          (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) / (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - s a))
    (hw0 : 0 ≤ w a) (hw : |w a - epsHatOf D P c j ^ 2| ≤ B) (hg : |γ a| ≤ G) (hδ : 0 < δ)
    (hd : δ ≤ |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - s a|) :
    |driftTermOf D P c j x - γ a * (w a / ((s a - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ^ 2 + w a) *
        (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - s a))| ≤ G * B / δ := by
  rw [← site_term_eqOf D P hc j x s γ a haj hs hD hγ]
  exact side_err hg (sq_nonneg _) hw0 hδ hd (by rw [abs_sub_comm]; exact hw)


theorem xiDet_pair_sum_wOf (D : UpperDatum) {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 1 ≤ c0) :
    ∃ C n1 : ℝ, 0 ≤ C ∧ ∀ (P : UpperParams) {c : ℝ}, 0 < c → ∀ (s s1 s2 s3 w w1 w2 γ : ℝ → ℝ) (J : ℕ → ℝ),
      ScaleHyp s s1 s2 s3 C0 → WeightHyp w w1 w2 C0 → ∀ (n M : ℕ) (x Wb : ℝ), n1 ≤ (n : ℝ) → 1 ≤ M →
      2 * (M : ℝ) ≤ n → s ((n : ℝ) - 1 / 2) ≤ sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x →
      sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x ≤ s ((n : ℝ) + 1 / 2) → w n / (s1 n) ^ 2 ≤ Wb → Wb ≤ c0 →
      |γ n| ≤ C0 * lam c → (∀ m ∈ Finset.Icc 1 M, 0 ≤ J m) →
      (∀ m ∈ Finset.Icc 1 M, ∀ j : ℕ, ((j : ℝ) = n + m ∨ (j : ℝ) = n - m) →
        s j = sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) ∧
        dHatOf D P c j x ≠ 0 ∧ |w j - epsHatOf D P c j ^ 2| ≤ J m * s1 n ^ 2 ∧
        γ j = deriv (deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c)) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) /
          deriv (tauHatOf D.toOuterTipDatum P.toCutoffParams c) (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) *
          (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (j : ℝ)) / (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - s j)) →
      (∀ m ∈ Finset.Icc 1 M, |γ ((n : ℝ) + m) - γ n| ≤ C0 * lam c * m / n ∧
        |γ ((n : ℝ) - m) - γ n| ≤ C0 * lam c * m / n) →
      |∑ m ∈ Finset.Icc 1 M, (XiDetOf D P c (n + m) x + XiDetOf D P c (n - m) x)| ≤
        C * lam c * s1 n * Wb + ∑ m ∈ Finset.Icc 1 M, (|driftRemOf D P c (n + m) x| + |driftRemOf D P c (n - m) x|) +
          C * lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, J m / m := by
  obtain ⟨C, n1, hC, hG⟩ := pair_drift_gamma (C0 := C0) (c0 := c0) hC0 hc0
  refine ⟨C + 8 * C0 * Real.exp C0, n1, by positivity, ?_⟩
  intro P c hc s s1 s2 s3 w w1 w2 γ J hs hw n M x Wb hn hM hMn hx1 hx2 hWb hWbc hγ0 hJ hsite hγ
  have hl := (lam_pos7 hc).le
  have hmain := hG s s1 s2 s3 w w1 w2 (fun _ => 0) γ hs hw n M (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) Wb (lam c) hn hM hMn
    hx1 hx2 hWb hWbc hl hγ0 (fun m hm => ⟨by simp, by simp, (hγ m hm).1, (hγ m hm).2⟩)
  simp only [add_zero, mul_one, abs_zero, mul_zero, zero_div, Finset.sum_const_zero] at hmain
  set X := sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x with hX
  have hn3 : (2 : ℝ) ≤ n := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hs1 : 0 < s1 n := hs.pos n (by linarith)
  have hE0 := Real.exp_pos C0
  have hEn : 0 < Real.exp (-C0) / 2 := by positivity
  -- per-`m` comparison
  have hper : ∀ m ∈ Finset.Icc 1 M,
      |(driftTermOf D P c (n + m) x + driftTermOf D P c (n - m) x) -
        (γ ((n : ℝ) + m) * (w ((n : ℝ) + m) / ((s ((n : ℝ) + m) - X) ^ 2 + w ((n : ℝ) + m)) *
            (X - s ((n : ℝ) + m))) +
          γ ((n : ℝ) - m) * (w ((n : ℝ) - m) / ((s ((n : ℝ) - m) - X) ^ 2 + w ((n : ℝ) - m)) *
            (X - s ((n : ℝ) - m))))| ≤
        8 * C0 * Real.exp C0 * lam c * s1 n * (J m / m) := by
    intro m hm
    have hm1 := Finset.mem_Icc.1 hm
    have hmM : (m : ℝ) ≤ M := by exact_mod_cast hm1.2
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1.1
    have hmn : m ≤ n := by
      have : (m : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hmn2 : (m : ℝ) ≤ n / 2 := by linarith
    have e1 : (((n + m : ℕ)) : ℝ) = (n : ℝ) + m := by push_cast; ring
    have e2 : (((n - m : ℕ)) : ℝ) = (n : ℝ) - m := by rw [Nat.cast_sub hmn]
    obtain ⟨a1, a3, a2, a4⟩ := hsite m hm (n + m) (Or.inl e1)
    obtain ⟨b1, b3, b2, b4⟩ := hsite m hm (n - m) (Or.inr e2)
    have s1r : s ((n : ℝ) + m) = sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((n + m : ℕ)) : ℝ)) := by
      rw [← e1]; exact a1
    have s2r : s ((n : ℝ) - m) = sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((n - m : ℕ)) : ℝ)) := by
      rw [← e2]; exact b1
    have dR := ScaleHyp.dist_right hs hn3 hm1' hmn2 hx2
    have dL := ScaleHyp.dist_left hs hn3 hm1' hmn2 hx1
    have δ0 : 0 < Real.exp (-C0) / 2 * m * s1 n := by positivity
    have wp1 := hw.pos ((n : ℝ) + m) (by linarith)
    have wp2 := hw.pos ((n : ℝ) - m) (by linarith)
    have hcm : C0 * lam c * m / n ≤ C0 * lam c := by
      rw [div_le_iff₀ hn0]
      nlinarith [mul_nonneg hC0 hl, mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ n by linarith) (mul_nonneg hC0 hl)]
    have g1 : |γ ((n : ℝ) + m)| ≤ 2 * (C0 * lam c) := by
      have h := (hγ m hm).1
      have := abs_add_le (γ n) (γ ((n : ℝ) + m) - γ n)
      rw [add_sub_cancel] at this
      linarith
    have g2 : |γ ((n : ℝ) - m)| ≤ 2 * (C0 * lam c) := by
      have h := (hγ m hm).2
      have := abs_add_le (γ n) (γ ((n : ℝ) - m) - γ n)
      rw [add_sub_cancel] at this
      linarith
    have r1 := site_diffOf D P hc (n + m) x s γ w ((n : ℝ) + m) e1 (B := J m * s1 n ^ 2) s1r a3 (by rw [← e1]; exact a4) wp1.le
      (by rw [← e1]; exact a2) g1 δ0 (by rw [abs_of_neg (by linarith)]; linarith)
    have r2 := site_diffOf D P hc (n - m) x s γ w ((n : ℝ) - m) e2 (B := J m * s1 n ^ 2) s2r b3 (by rw [← e2]; exact b4) wp2.le
      (by rw [← e2]; exact b2) g2 δ0 (by rw [abs_of_pos (by linarith)]; linarith)
    have hq : 2 * (C0 * lam c) * (J m * s1 n ^ 2) / (Real.exp (-C0) / 2 * m * s1 n) =
        4 * C0 * Real.exp C0 * lam c * s1 n * (J m / m) := by
      have : Real.exp (-C0) = (Real.exp C0)⁻¹ := Real.exp_neg C0
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      rw [this]; field_simp; ring
    rw [hq] at r1 r2
    calc _ = |(driftTermOf D P c (n + m) x - γ ((n : ℝ) + m) * (w ((n : ℝ) + m) / ((s ((n : ℝ) + m) - X) ^ 2 +
              w ((n : ℝ) + m)) * (X - s ((n : ℝ) + m)))) +
            (driftTermOf D P c (n - m) x - γ ((n : ℝ) - m) * (w ((n : ℝ) - m) / ((s ((n : ℝ) - m) - X) ^ 2 +
              w ((n : ℝ) - m)) * (X - s ((n : ℝ) - m))))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have hsum := Finset.abs_sum_le_sum_abs (fun m => (driftTermOf D P c (n + m) x + driftTermOf D P c (n - m) x) -
        (γ ((n : ℝ) + m) * (w ((n : ℝ) + m) / ((s ((n : ℝ) + m) - X) ^ 2 + w ((n : ℝ) + m)) * (X - s ((n : ℝ) + m))) +
          γ ((n : ℝ) - m) * (w ((n : ℝ) - m) / ((s ((n : ℝ) - m) - X) ^ 2 + w ((n : ℝ) - m)) * (X - s ((n : ℝ) - m))))) (Finset.Icc 1 M)
  rw [Finset.sum_sub_distrib] at hsum
  have hsum2 := hsum.trans (Finset.sum_le_sum hper)
  have e3 : ∑ m ∈ Finset.Icc 1 M, 8 * C0 * Real.exp C0 * lam c * s1 n * (J m / m) =
      8 * C0 * Real.exp C0 * lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, J m / m := by rw [Finset.mul_sum]
  rw [e3] at hsum2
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
  have h3 := abs_sub_abs_le_abs_sub (∑ m ∈ Finset.Icc 1 M, (driftTermOf D P c (n + m) x + driftTermOf D P c (n - m) x))
    (∑ m ∈ Finset.Icc 1 M, (γ ((n : ℝ) + m) * (w ((n : ℝ) + m) / ((s ((n : ℝ) + m) - X) ^ 2 + w ((n : ℝ) + m)) * (X - s ((n : ℝ) + m))) +
          γ ((n : ℝ) - m) * (w ((n : ℝ) - m) / ((s ((n : ℝ) - m) - X) ^ 2 + w ((n : ℝ) - m)) * (X - s ((n : ℝ) - m)))))
  have hJs : 0 ≤ ∑ m ∈ Finset.Icc 1 M, J m / m :=
    Finset.sum_nonneg fun m hm => div_nonneg (hJ m hm) (Nat.cast_nonneg m)
  have hls : 0 ≤ lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, J m / m := by positivity
  have hWb0 : 0 ≤ Wb := le_trans (div_nonneg (hw.pos n (by linarith)).le (by positivity)) hWb
  have hex : 0 ≤ 8 * C0 * Real.exp C0 * lam c * s1 n * Wb := by positivity
  have hC1 : 0 ≤ C * (lam c * s1 n * ∑ m ∈ Finset.Icc 1 M, J m / m) := mul_nonneg hC hls
  nlinarith [h2, h3, hsum2, hmain, hls, hex, hC1]


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.xiDet_pair_sum_wOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xiDet_pair_sum_wOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
