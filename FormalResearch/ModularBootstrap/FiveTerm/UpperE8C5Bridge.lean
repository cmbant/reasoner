module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5BridgeD
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5BridgeCut

/-!
# FIVE-U package E8, part 85: the smooth bridge between two weights (route B2)

`bridge_weight`: let `wm`, `ws` be `WeightHyp` (constant `C₀`) with `ws(N) ≤ wm(N) ≤ 2 ws(N)` and `|wm(k) - ws(k)| ≤ E := L² ws(N)/N²`
at the integers `N/2 < k ≤ N`, where `1 ≤ L`, `4L < N`.  Then `w = wm - g (wm - ws)`, `g` the cutoff of `bridge_cut` (`0` on
`a ≤ N`, `1` on `a ≥ N + L`), is a `WeightHyp` (constant `bridgeC B C₀`, independent of `L`, `N`), equals `wm` for `a ≤ N` and satisfies
`|w - ws| ≤ bridgeK(C₀) · E` for `a ≥ N`.  The only analytic inputs are the second-derivative bound of `WeightHyp` and
`bridge_D_bounds`.  With `L = N √(E_true/W_0)` this is the smooth bridge `wm → ws` of width `~ √(N log c)`.  Class: proved.
-/

@[expose] public section

open Set

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm

noncomputable def bridgeC (B C0 : ℝ) : ℝ := C0 + 25 / 16 * Real.exp C0 * B * (7 + 102 * C0 * Real.exp C0)

noncomputable def bridgeK (C0 : ℝ) : ℝ := 3 + 30 * C0 * Real.exp C0

lemma wh_b2_le {C0 f f2 U a N : ℝ} (hC0 : 0 ≤ C0) (hf0 : 0 ≤ f) (hb : |f2| ≤ C0 * f / a ^ 2) (hfU : f ≤ U)
    (hN : 0 < N) (ha : N / 2 ≤ a) : |f2| ≤ 4 * C0 * U / N ^ 2 := by
  refine hb.trans ?_
  have hU : 0 ≤ U := hf0.trans hfU
  have ha2 : (N / 2) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
  calc C0 * f / a ^ 2 ≤ C0 * U / a ^ 2 := by gcongr
    _ ≤ C0 * U / (N / 2) ^ 2 := by gcongr
    _ = 4 * C0 * U / N ^ 2 := by field_simp; norm_num

theorem bridge_weight : ∃ B : ℝ, 0 < B ∧ ∀ (wm wm1 wm2 ws ws1 ws2 : ℝ → ℝ) (C0 L : ℝ) (N : ℕ),
    WeightHyp wm wm1 wm2 C0 → WeightHyp ws ws1 ws2 C0 → ws N ≤ wm N → wm N ≤ 2 * ws N → 1 ≤ L → 4 * L < N →
    (∀ k : ℕ, (N : ℝ) < 2 * k → k ≤ N → |wm k - ws k| ≤ L ^ 2 * ws N / (N : ℝ) ^ 2) →
    ∃ w w1 w2 : ℝ → ℝ, WeightHyp w w1 w2 (bridgeC B C0) ∧ (∀ a : ℝ, a ≤ N → w a = wm a) ∧
      ∀ a : ℝ, N ≤ a → |w a - ws a| ≤ bridgeK C0 * (L ^ 2 * ws N / (N : ℝ) ^ 2) := by
  obtain ⟨B, hB, hcut⟩ := bridge_cut
  refine ⟨B, hB, fun wm wm1 wm2 ws ws1 ws2 C0 L N hm hs hN1 hN2 hL1 hLN hint => ?_⟩
  have hC0 := hm.c0
  have hNr : (4 : ℝ) < N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hL0 : 0 < L := by linarith
  set W0 : ℝ := ws N with hW0def
  have hW0 : 0 < W0 := hs.pos _ (by linarith)
  set e0 : ℝ := Real.exp C0 with he0def
  have he0 : 1 ≤ e0 := Real.one_le_exp hC0
  have hee : e0 * Real.exp (-C0) = 1 := by rw [he0def, ← Real.exp_add]; simp
  have hei0 : 0 < Real.exp (-C0) := Real.exp_pos _
  -- ratio facts on `[N/2, 3N/2]`
  have hrat : ∀ a ∈ Icc ((N : ℝ) / 2) (3 * (N : ℝ) / 2), W0 ≤ e0 * wm a ∧ W0 ≤ e0 * ws a ∧
      wm a ≤ 2 * e0 * W0 ∧ ws a ≤ e0 * W0 ∧ 0 < wm a ∧ 0 < ws a := fun a ha => by
    have hξ : |a - N| ≤ (N : ℝ) / 2 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hN2' : (2 : ℝ) ≤ N := by linarith
    obtain ⟨m1, m2⟩ := ratio_bounds hm.c0 hm.d0 hm.pos hm.b1 hN2' hξ
    obtain ⟨s1, s2⟩ := ratio_bounds hs.c0 hs.d0 hs.pos hs.b1 hN2' hξ
    have a1 : 1 ≤ a := by linarith [ha.1]
    have wmN := hm.pos (N : ℝ) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, hm.pos a a1, hs.pos a a1⟩
    · have := mul_le_mul_of_nonneg_left m1 (by positivity : (0 : ℝ) ≤ e0)
      have e : e0 * (Real.exp (-C0) * wm N) = wm N := by rw [← mul_assoc, hee, one_mul]
      linarith only [this, e, hN1]
    · have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ e0)
      have e : e0 * (Real.exp (-C0) * ws N) = ws N := by rw [← mul_assoc, hee, one_mul]
      linarith only [this, e, hW0def]
    · nlinarith only [m2, hN2, hW0def, he0]
    · rw [← hW0def] at s2; exact s2
  -- the difference `D = wm - ws` and its second derivative bound
  set M : ℝ := 12 * C0 * e0 * W0 / (N : ℝ) ^ 2 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hD2 : ∀ a ∈ Icc ((N : ℝ) / 2) (3 * (N : ℝ) / 2), |wm2 a - ws2 a| ≤ M := fun a ha => by
    obtain ⟨-, -, u1, u2, p1, p2⟩ := hrat a ha
    have a1 : 1 ≤ a := by linarith [ha.1]
    have b1 := wh_b2_le hC0 p1.le (hm.b2 a a1) u1 hN0 ha.1
    have b2 := wh_b2_le hC0 p2.le (hs.b2 a a1) u2 hN0 ha.1
    refine (abs_sub _ _).trans ?_
    have : 4 * C0 * (2 * e0 * W0) / (N : ℝ) ^ 2 + 4 * C0 * (e0 * W0) / (N : ℝ) ^ 2 = M := by
      rw [hMdef]; field_simp; ring
    linarith only [b1, b2, this]
  set E : ℝ := L ^ 2 * W0 / (N : ℝ) ^ 2 with hEdef
  have hDint : ∀ k : ℕ, (N : ℝ) < 2 * k → k ≤ N → |(wm k - ws k)| ≤ E := hint
  have hmem : ∀ a ∈ Icc ((N : ℝ) / 2) (3 * (N : ℝ) / 2), 1 ≤ a := fun a ha => by linarith [ha.1]
  obtain ⟨r1, r2, r3⟩ := bridge_D_bounds (D := fun x => wm x - ws x) (D1 := fun x => wm1 x - ws1 x)
    (D2 := fun x => wm2 x - ws2 x) (N := N) (L := L) (M := M) (E := E)
    (fun a ha => (hm.d0 a (hmem a ha)).sub (hs.d0 a (hmem a ha)))
    (fun a ha => (hm.d1 a (hmem a ha)).sub (hs.d1 a (hmem a ha))) hD2 hM0 hDint hL1 hLN
  -- abbreviations
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = 12 * C0 * e0 := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hmdef]; positivity
  have hKm : bridgeK C0 = 3 + 5 / 2 * m := by
    simp only [bridgeK]; rw [← he0def, hmdef]; ring
  have hCm : bridgeC B C0 = C0 + e0 * (25 / 16 * B * (7 + 17 / 2 * m)) := by
    simp only [bridgeC]; rw [← he0def, hmdef]; ring
  have hMm : M = m * W0 / (N : ℝ) ^ 2 := by rw [hMdef, hmdef]
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = L * W0 / (N : ℝ) ^ 2 := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hPdef]; positivity
  have hEL : E / L = P := by rw [hEdef, hPdef]; field_simp
  have hML : M * L = m * P := by rw [hMm, hPdef]; ring
  have hML2 : M * L ^ 2 = m * E := by rw [hMm, hEdef]; ring
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  -- bounds on `D`, `D1` in the zone `[N, N + L]`
  have hDz : ∀ a : ℝ, N ≤ a → a ≤ N + L → |wm a - ws a| ≤ (3 + 5 / 2 * m) * E ∧
      |wm1 a - ws1 a| ≤ (2 + 3 * m) * P := fun a ha1 ha2 => by
    have hs0 : a - N ∈ Icc (0 : ℝ) L := ⟨by linarith, by linarith⟩
    have e : (N : ℝ) + (a - N) = a := by ring
    have h3 := r3 (a - N) hs0
    have h2 := r2 (a - N) hs0
    simp only [e] at h3 h2
    constructor
    · refine h3.trans (le_of_eq ?_)
      have : 5 / 2 * M * L ^ 2 = 5 / 2 * (m * E) := by rw [← hML2]; ring
      linarith only [this]
    · have h1 : |wm1 N - ws1 N| ≤ 2 * E / L + 2 * M * L := r1
      have e1 : 2 * E / L = 2 * P := by rw [mul_div_assoc, hEL]
      have hsM : M * (a - N) ≤ M * L := mul_le_mul_of_nonneg_left (by linarith) hM0
      have h4 := abs_sub_abs_le_abs_sub (wm1 a - ws1 a) (wm1 N - ws1 N)
      have : |wm1 a - ws1 a| - |wm1 N - ws1 N| ≤ M * L := by
        have := h2
        have h5 : |wm1 a - ws1 a - (wm1 N - ws1 N)| ≤ M * (a - N) := h2
        linarith only [h4, h5, hsM]
      have e2 : 2 * M * L = 2 * (m * P) := by rw [← hML]; ring
      linarith only [this, h1, e1, e2, hML]
  -- the cutoff
  obtain ⟨g, g1, g2, hg, hg1, hg01, hg0, hgL, hgz, hgb⟩ := hcut N L hL0
  set w : ℝ → ℝ := fun a => wm a - g a * (wm a - ws a) with hwdef
  set w1 : ℝ → ℝ := fun a => wm1 a - (g1 a * (wm a - ws a) + g a * (wm1 a - ws1 a)) with hw1def
  set w2 : ℝ → ℝ := fun a => wm2 a - ((g2 a * (wm a - ws a) + g1 a * (wm1 a - ws1 a)) +
    (g1 a * (wm1 a - ws1 a) + g a * (wm2 a - ws2 a))) with hw2def
  have hw_eq : ∀ a, w a = (1 - g a) * wm a + g a * ws a := fun a => by simp only [hwdef]; ring
  have hwlow : ∀ a : ℝ, N ≤ a → a ≤ N + L → W0 ≤ e0 * w a := fun a ha1 ha2 => by
    have hI : a ∈ Icc ((N : ℝ) / 2) (3 * (N : ℝ) / 2) := ⟨by linarith, by linarith⟩
    obtain ⟨l1, l2, -⟩ := hrat a hI
    obtain ⟨g0, g1'⟩ := hg01 a
    rw [hw_eq]
    nlinarith only [mul_le_mul_of_nonneg_left l1 (sub_nonneg.2 g1'), mul_le_mul_of_nonneg_left l2 g0]
  have hK0 : 0 ≤ (3 + 5 / 2 * m) * E := by positivity
  set c1 : ℝ := 25 / 16 * B * (7 + 17 / 2 * m) with hc1
  have hc10 : 0 ≤ c1 := by positivity
  -- the zone bound for the cutoff terms
  have hz1 : ∀ a : ℝ, N ≤ a → a ≤ N + L → |g1 a * (wm a - ws a)| * a ≤ c1 * W0 := fun a ha1 ha2 => by
    obtain ⟨hD, -⟩ := hDz a ha1 ha2
    have ha0 : 0 < a := by linarith
    have h1 : |g1 a * (wm a - ws a)| ≤ B / L * ((3 + 5 / 2 * m) * E) := by
      rw [abs_mul]; exact mul_le_mul (hgb a).1 hD (abs_nonneg _) (by positivity)
    have hLa : L * a ≤ 5 / 16 * (N : ℝ) ^ 2 := by nlinarith only [hLN, ha2, hL0, ha0]
    have e : B / L * ((3 + 5 / 2 * m) * E) * a = B * (3 + 5 / 2 * m) * W0 * (L * a) / (N : ℝ) ^ 2 := by
      rw [hEdef]; field_simp
    calc |g1 a * (wm a - ws a)| * a ≤ B / L * ((3 + 5 / 2 * m) * E) * a :=
          mul_le_mul_of_nonneg_right h1 ha0.le
      _ = B * (3 + 5 / 2 * m) * W0 * (L * a) / (N : ℝ) ^ 2 := e
      _ ≤ B * (3 + 5 / 2 * m) * W0 * (5 / 16 * (N : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
          gcongr
      _ = 5 / 16 * B * (3 + 5 / 2 * m) * W0 := by field_simp
      _ ≤ c1 * W0 := by
          rw [hc1]; nlinarith only [mul_nonneg hB.le hW0.le, mul_nonneg (mul_nonneg hB.le hW0.le) hm0]
  have hz2 : ∀ a : ℝ, N ≤ a → a ≤ N + L → (2 * (|g1 a| * |wm1 a - ws1 a|) + |g2 a| * |wm a - ws a|) * a ^ 2 ≤
      c1 * W0 := fun a ha1 ha2 => by
    obtain ⟨hD, hD1⟩ := hDz a ha1 ha2
    have ha0 : 0 < a := by linarith
    have h1 : |g1 a| * |wm1 a - ws1 a| ≤ B / L * ((2 + 3 * m) * P) :=
      mul_le_mul (hgb a).1 hD1 (abs_nonneg _) (by positivity)
    have h2 : |g2 a| * |wm a - ws a| ≤ B / L ^ 2 * ((3 + 5 / 2 * m) * E) :=
      mul_le_mul (hgb a).2 hD (abs_nonneg _) (by positivity)
    have haN : a ^ 2 ≤ 25 / 16 * (N : ℝ) ^ 2 := by nlinarith only [hLN, ha2, hL0, ha0]
    have e1 : B / L * ((2 + 3 * m) * P) = B * (2 + 3 * m) * W0 / (N : ℝ) ^ 2 := by
      rw [hPdef]; field_simp
    have e2 : B / L ^ 2 * ((3 + 5 / 2 * m) * E) = B * (3 + 5 / 2 * m) * W0 / (N : ℝ) ^ 2 := by
      rw [hEdef]; field_simp
    have hsum : 2 * (|g1 a| * |wm1 a - ws1 a|) + |g2 a| * |wm a - ws a| ≤
        (B * (2 * (2 + 3 * m) + (3 + 5 / 2 * m)) * W0) / (N : ℝ) ^ 2 := by
      have : (B * (2 * (2 + 3 * m) + (3 + 5 / 2 * m)) * W0) / (N : ℝ) ^ 2 =
          2 * (B * (2 + 3 * m) * W0 / (N : ℝ) ^ 2) + B * (3 + 5 / 2 * m) * W0 / (N : ℝ) ^ 2 := by ring
      rw [this, ← e1, ← e2]
      linarith only [h1, h2]
    have hN2p : 0 < (N : ℝ) ^ 2 := by positivity
    calc (2 * (|g1 a| * |wm1 a - ws1 a|) + |g2 a| * |wm a - ws a|) * a ^ 2
        ≤ (B * (2 * (2 + 3 * m) + (3 + 5 / 2 * m)) * W0) / (N : ℝ) ^ 2 * (25 / 16 * (N : ℝ) ^ 2) :=
          mul_le_mul hsum haN (by positivity) (by positivity)
      _ = 25 / 16 * B * (7 + 17 / 2 * m) * W0 := by field_simp; ring
      _ = c1 * W0 := by rw [hc1]
  have he0' : 0 < e0 := Real.exp_pos C0
  have hZ1 : ∀ a : ℝ, 1 ≤ a → |(1 - g a) * wm1 a + g a * ws1 a| ≤ C0 * w a / a := fun a ha => by
    obtain ⟨g0, g1'⟩ := hg01 a
    have h1 : 0 ≤ 1 - g a := sub_nonneg.2 g1'
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg g0, hw_eq]
    have := mul_le_mul_of_nonneg_left (hm.b1 a ha) h1
    have := mul_le_mul_of_nonneg_left (hs.b1 a ha) g0
    have e : C0 * ((1 - g a) * wm a + g a * ws a) / a = (1 - g a) * (C0 * wm a / a) + g a * (C0 * ws a / a) := by
      ring
    linarith only [this, ‹(1 - g a) * |wm1 a| ≤ (1 - g a) * (C0 * wm a / a)›, e]
  have hZ2 : ∀ a : ℝ, 1 ≤ a → |(1 - g a) * wm2 a + g a * ws2 a| ≤ C0 * w a / a ^ 2 := fun a ha => by
    obtain ⟨g0, g1'⟩ := hg01 a
    have h1 : 0 ≤ 1 - g a := sub_nonneg.2 g1'
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg g0, hw_eq]
    have := mul_le_mul_of_nonneg_left (hm.b2 a ha) h1
    have := mul_le_mul_of_nonneg_left (hs.b2 a ha) g0
    have e : C0 * ((1 - g a) * wm a + g a * ws a) / a ^ 2 =
        (1 - g a) * (C0 * wm a / a ^ 2) + g a * (C0 * ws a / a ^ 2) := by ring
    linarith only [this, ‹(1 - g a) * |wm2 a| ≤ (1 - g a) * (C0 * wm a / a ^ 2)›, e]
  have hnz : ∀ a : ℝ, ¬ (N ≤ a ∧ a ≤ N + L) → g1 a = 0 ∧ g2 a = 0 := fun a h => by
    apply hgz
    rcases not_and_or.mp h with h | h
    · exact Or.inl (not_le.mp h)
    · exact Or.inr (not_le.mp h)
  have hwpos : ∀ a : ℝ, 1 ≤ a → 0 < w a := fun a ha => by
    rw [hw_eq]
    obtain ⟨g0, g1'⟩ := hg01 a
    have p1 := hm.pos a ha
    have p2 := hs.pos a ha
    have h1 : 0 ≤ (1 - g a) * wm a := mul_nonneg (sub_nonneg.2 g1') p1.le
    rcases g0.eq_or_lt with h | h
    · rw [← h]; linarith only [p1]
    · have : 0 < g a * ws a := mul_pos h p2
      linarith only [h1, this]
  refine ⟨w, w1, w2, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun a ha => ?_, fun a ha => ?_⟩
  · rw [hCm]; have : 0 ≤ e0 * c1 := by positivity
    linarith only [hC0, this]
  · intro a ha
    exact (hm.d0 a ha).sub ((hg a).mul ((hm.d0 a ha).sub (hs.d0 a ha)))
  · intro a ha
    exact (hm.d1 a ha).sub ((((hg1 a).mul ((hm.d0 a ha).sub (hs.d0 a ha))).add
      ((hg a).mul ((hm.d1 a ha).sub (hs.d1 a ha)))))
  · exact hwpos
  · intro a ha
    have ha0 : 0 < a := by linarith
    have e : w1 a = ((1 - g a) * wm1 a + g a * ws1 a) - g1 a * (wm a - ws a) := by
      simp only [hw1def]; ring
    have hT : |g1 a * (wm a - ws a)| ≤ e0 * c1 * w a / a := by
      by_cases hzone : N ≤ a ∧ a ≤ N + L
      · rw [le_div_iff₀ ha0]
        have h1 := hz1 a hzone.1 hzone.2
        have h2 := mul_le_mul_of_nonneg_left (hwlow a hzone.1 hzone.2) hc10
        nlinarith only [h1, h2]
      · rw [(hnz a hzone).1, zero_mul, abs_zero]
        exact div_nonneg (mul_nonneg (mul_nonneg he0'.le hc10) (hwpos a ha).le) ha0.le
    rw [e, hCm]
    refine (abs_sub _ _).trans ?_
    have := hZ1 a ha
    have e2 : (C0 + e0 * c1) * w a / a = C0 * w a / a + e0 * c1 * w a / a := by ring
    linarith only [this, hT, e2]
  · intro a ha
    have ha0 : 0 < a := by linarith
    have e : w2 a = ((1 - g a) * wm2 a + g a * ws2 a) -
        (2 * (g1 a * (wm1 a - ws1 a)) + g2 a * (wm a - ws a)) := by
      simp only [hw2def]; ring
    have hT : |2 * (g1 a * (wm1 a - ws1 a)) + g2 a * (wm a - ws a)| ≤ e0 * c1 * w a / a ^ 2 := by
      by_cases hzone : N ≤ a ∧ a ≤ N + L
      · rw [le_div_iff₀ (by positivity)]
        have h1 := hz2 a hzone.1 hzone.2
        have h2 := mul_le_mul_of_nonneg_left (hwlow a hzone.1 hzone.2) hc10
        have h3 : |2 * (g1 a * (wm1 a - ws1 a)) + g2 a * (wm a - ws a)| ≤
            2 * (|g1 a| * |wm1 a - ws1 a|) + |g2 a| * |wm a - ws a| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_two]
        have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg a)
        nlinarith only [h1, h2, h4]
      · rw [(hnz a hzone).1, (hnz a hzone).2, zero_mul, zero_mul, mul_zero, zero_add, abs_zero]
        exact div_nonneg (mul_nonneg (mul_nonneg he0'.le hc10) (hwpos a ha).le) (by positivity)
    rw [e, hCm]
    refine (abs_sub _ _).trans ?_
    have := hZ2 a ha
    have e2 : (C0 + e0 * c1) * w a / a ^ 2 = C0 * w a / a ^ 2 + e0 * c1 * w a / a ^ 2 := by ring
    linarith only [this, hT, e2]
  · show wm a - g a * (wm a - ws a) = wm a
    rw [hg0 a ha]; ring
  · show |wm a - g a * (wm a - ws a) - ws a| ≤ bridgeK C0 * E
    rw [hKm]
    by_cases hz : a ≤ N + L
    · obtain ⟨hD, -⟩ := hDz a ha hz
      obtain ⟨g0, g1'⟩ := hg01 a
      have e : wm a - g a * (wm a - ws a) - ws a = (1 - g a) * (wm a - ws a) := by ring
      rw [e, abs_mul, abs_of_nonneg (sub_nonneg.2 g1')]
      calc (1 - g a) * |wm a - ws a| ≤ 1 * |wm a - ws a| :=
            mul_le_mul_of_nonneg_right (by linarith only [g0]) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hD
    · have : g a = 1 := hgL a (by linarith)
      rw [this]
      have e : wm a - 1 * (wm a - ws a) - ws a = 0 := by ring
      rw [e, abs_zero]
      exact hK0

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.bridge_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bridge_weight

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
