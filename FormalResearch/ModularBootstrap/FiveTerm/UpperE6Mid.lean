module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperPairTaylor
public import FormalResearch.ModularBootstrap.Upper.Holes.HoleComparison
public import FormalResearch.Asymptotics.MidpointRule

/-!
# FIVE-U package E6, step S3 (cell part): midpoint remainders of `f_x ∘ s` away from `x`
(Lemma C12 (1), `cts:regII-fl`)

For a site curve `s` (`ScaleHyp`) and the real-axis kernel `f_x(y) = log |T_y(x)|` (`realLogT x y`), the cell
remainder `f_x(s_k) - ∫_{k-1/2}^{k+1/2} f_x(s(a)) da` is bounded by `sup |g''|/12`, `g = f_x ∘ s`,
`g'' = f_x''(s) s'² + f_x'(s) s''` (`gSecond`).  For cells at offset `u = |a - n| ≥ 1` from the cell `n` of `x`
(`u ≤ n/2`) the pointwise bound is
`|g''| ≤ K (1/u² + 1/(u n) + s'(n)² + s'(n)/n)` (`gSecond_near`), and summing over the cells `j < |m| ≤ L` gives
`K'(1/j + (1 + log n)/n + n s'(n)² + s'(n))` (`mid_near`).  Class: proved.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Holes

/-- The second derivative `g'' = f_x''(s) s'² + f_x'(s) s''` of `g = f_x ∘ s`. -/
noncomputable def gSecond (x : ℝ) (s s1 s2 : ℝ → ℝ) (a : ℝ) : ℝ :=
  realLogTSecond x (s a) * s1 a ^ 2 + realLogTDeriv x (s a) * s2 a

lemma gcomp_hasDerivAt {s s1 s2 s3 : ℝ → ℝ} {C0 x a : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hx : 0 ≤ x)
    (ha : 1 ≤ a) (hs0 : 0 ≤ s a) (hne : s a ≠ x) :
    HasDerivAt (fun t => realLogT x (s t)) (realLogTDeriv x (s a) * s1 a) a ∧
      HasDerivAt (fun t => realLogTDeriv x (s t) * s1 t) (gSecond x s s1 s2 a) a := by
  obtain ⟨hd1, hd2⟩ := realLogT_hasDerivAt hx hs0 hne
  have hsd := hs.d0 a ha
  refine ⟨hd1.comp a hsd, ?_⟩
  have h2 : HasDerivAt (fun t => realLogTDeriv x (s t)) (realLogTSecond x (s a) * s1 a) a := hd2.comp a hsd
  exact (h2.mul (hs.d1 a ha)).congr_deriv (by unfold gSecond; ring)

/-- Cell remainder: if `s ≥ 0`, `s ≠ x` on the cell `[k-1/2, k+1/2] ⊆ [1, ∞)` and `|g''| ≤ B` there, then
`|f_x(s_k) - ∫_cell f_x ∘ s| ≤ B/12`. -/
lemma cell_remainder {s s1 s2 s3 : ℝ → ℝ} {C0 x k B : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hx : 0 ≤ x)
    (hk : 3 / 2 ≤ k) (hs0 : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), 0 ≤ s t)
    (hne : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), s t ≠ x)
    (hB : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), |gSecond x s s1 s2 t| ≤ B) :
    |realLogT x (s k) - ∫ t in (k - 1 / 2)..(k + 1 / 2), realLogT x (s t)| ≤ B / 12 := by
  have h1 : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), 1 ≤ t := fun t ht => by linarith [ht.1]
  exact FormalResearch.Asymptotics.midpoint_remainder (f := fun t => realLogT x (s t))
    (f1 := fun t => realLogTDeriv x (s t) * s1 t) (f2 := gSecond x s s1 s2)
    (fun t ht => (gcomp_hasDerivAt hs hx (h1 t ht) (hs0 t ht) (hne t ht)).1)
    (fun t ht => (gcomp_hasDerivAt hs hx (h1 t ht) (hs0 t ht) (hne t ht)).2) hB

/-- Algebra of the pointwise bound: from `d ≥ q u σ`, `σ_a ≤ E σ`, `|s''| ≤ C0 σ_a / a`, `a ≥ n/2`. -/
lemma gSecond_alg {C0 q E Cs ξ d u σ σa s2a a n fpp fp : ℝ} (hC0 : 0 ≤ C0) (hq : 0 < q) (hE : 0 < E)
    (hCs : 0 < Cs) (hξ : 0 < ξ) (hσ : 0 < σ) (hu : 1 ≤ u) (hn : 0 < n) (han : n / 2 ≤ a) (hdq : q * u * σ ≤ d)
    (hσa0 : 0 < σa) (hσa : σa ≤ E * σ) (hs2 : |s2a| ≤ C0 * σa / a)
    (hfpp : |fpp| ≤ Cs / d ^ 2 + Cs / ξ ^ 2) (hfp : |fp| ≤ 1 / d + π) :
    |fpp * σa ^ 2 + fp * s2a| ≤
      (Cs * E ^ 2 / q ^ 2) * (1 / u ^ 2) + (2 * C0 * E / q) * (1 / (u * n)) +
        (Cs * E ^ 2 / ξ ^ 2) * σ ^ 2 + (2 * π * C0 * E) * (σ / n) := by
  have hu0 : 0 < u := by linarith
  have hqus : 0 < q * u * σ := by positivity
  have hd : 0 < d := lt_of_lt_of_le hqus hdq
  have ha : 0 < a := by linarith
  have hπ := Real.pi_pos
  have hd2 : 1 / d ^ 2 ≤ 1 / (q * u * σ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hqus.le hdq 2)
  have hd1 : 1 / d ≤ 1 / (q * u * σ) := one_div_le_one_div_of_le hqus hdq
  have hsa2 : σa ^ 2 ≤ (E * σ) ^ 2 := pow_le_pow_left₀ hσa0.le hσa 2
  have h1 : |fpp * σa ^ 2| ≤ (Cs / (q * u * σ) ^ 2 + Cs / ξ ^ 2) * (E * σ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg σa)]
    have hf : |fpp| ≤ Cs / (q * u * σ) ^ 2 + Cs / ξ ^ 2 := by
      refine hfpp.trans ?_
      have : Cs / d ^ 2 ≤ Cs / (q * u * σ) ^ 2 := by
        rw [div_eq_mul_one_div Cs, div_eq_mul_one_div Cs]
        exact mul_le_mul_of_nonneg_left hd2 hCs.le
      linarith
    exact mul_le_mul hf hsa2 (sq_nonneg _) (by positivity)
  have h1' : (Cs / (q * u * σ) ^ 2 + Cs / ξ ^ 2) * (E * σ) ^ 2 =
      (Cs * E ^ 2 / q ^ 2) * (1 / u ^ 2) + (Cs * E ^ 2 / ξ ^ 2) * σ ^ 2 := by
    field_simp
  have hs2' : |s2a| ≤ 2 * C0 * E * σ / n := by
    refine hs2.trans ?_
    rw [div_le_div_iff₀ ha hn]
    have : C0 * σa ≤ C0 * (E * σ) := mul_le_mul_of_nonneg_left hσa hC0
    have h3 := mul_le_mul_of_nonneg_right this hn.le
    have h4 := mul_le_mul_of_nonneg_left (by linarith : n ≤ 2 * a) (mul_nonneg hC0 (mul_nonneg hE.le hσ.le))
    nlinarith only [h3, h4]
  have h2 : |fp * s2a| ≤ (1 / (q * u * σ) + π) * (2 * C0 * E * σ / n) := by
    rw [abs_mul]
    refine mul_le_mul ?_ hs2' (abs_nonneg _) (by positivity)
    linarith
  have h2' : (1 / (q * u * σ) + π) * (2 * C0 * E * σ / n) =
      (2 * C0 * E / q) * (1 / (u * n)) + (2 * π * C0 * E) * (σ / n) := by
    field_simp
  calc |fpp * σa ^ 2 + fp * s2a| ≤ |fpp * σa ^ 2| + |fp * s2a| := abs_add_le _ _
    _ ≤ _ := by linarith [h1, h2, h1', h2']

/-- `|f_x''(y)| ≤ C_s/|x-y|² + C_s/ξ_*²` for `x ≥ ξ_*`, `y ≥ 0`, `y ≠ x`. -/
lemma fpp_bound : ∃ Cs : ℝ, 0 < Cs ∧ ∀ {x y : ℝ}, xiStar ≤ x → 0 ≤ y → y ≠ x →
    |realLogTSecond x y| ≤ Cs / |x - y| ^ 2 + Cs / xiStar ^ 2 := by
  obtain ⟨C, hC, h1, _⟩ := combH_bounds
  refine ⟨C, hC, fun {x y} hx hy hxy => ?_⟩
  have hxi := xiStar_pos
  have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy.symm)
  have hs : 0 < x + y := by linarith
  have e1 := (h1 _ hd).2.2.2.2
  have e2 := (h1 _ hs).2.2.2.2
  have hxy2 : xiStar ≤ x + y := by linarith
  have e3 : C / (x + y) ^ 2 ≤ C / xiStar ^ 2 := by
    rw [div_eq_mul_one_div C, div_eq_mul_one_div C]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hxi.le hxy2 2)) hC.le
  unfold realLogTSecond
  refine (abs_add_le _ _).trans ?_
  linarith

lemma gSecond_pt {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ K : ℝ, 0 < K ∧ ∀ (s s1 s2 s3 : ℝ → ℝ) (x n u a d : ℝ),
    ScaleHyp s s1 s2 s3 C0 → xiStar ≤ x → 2 ≤ n → 1 ≤ u → u ≤ n / 2 → |a - n| = u → 1 ≤ a → n / 2 ≤ a →
    0 ≤ s a → s a ≠ x → d = |x - s a| → Real.exp (-C0) / 2 * u * s1 n ≤ d →
    |gSecond x s s1 s2 a| ≤ K * (1 / u ^ 2 + 1 / (u * n) + s1 n ^ 2 + s1 n / n) := by
  obtain ⟨Cs, hCs, hf⟩ := fpp_bound
  have hxi := xiStar_pos
  set E := Real.exp C0 with hE
  have hEp : 0 < E := Real.exp_pos _
  set q := Real.exp (-C0) / 2 with hq
  have hqp : 0 < q := by positivity
  refine ⟨Cs * E ^ 2 / q ^ 2 + 2 * C0 * E / q + Cs * E ^ 2 / xiStar ^ 2 + 2 * π * C0 * E, by positivity, ?_⟩
  intro s s1 s2 s3 x n u a d hs hx hn hu hun hau ha han hs0 hne hd hdq
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  have hσ : 0 < s1 n := hs.pos n hn1
  have hr := (hs.s1_ratio hn (ξ := a) (by rw [hau]; exact hun)).2
  have hσa : 0 < s1 a := hs.pos a ha
  have halg := gSecond_alg (C0 := C0) (q := q) (E := E) (Cs := Cs) (ξ := xiStar) (d := d) (u := u) (σ := s1 n)
    (σa := s1 a) (s2a := s2 a) (a := a) (n := n) (fpp := realLogTSecond x (s a))
    (fp := realLogTDeriv x (s a)) hC0 hqp hEp hCs hxi hσ hu hn0 han hdq hσa hr (by simpa using hs.b2 a ha)
    (by rw [hd]; exact hf hx hs0 hne) (by rw [hd]; exact abs_realLogTDeriv_le hx hs0 hne)
  unfold gSecond
  refine halg.trans ?_
  have p1 : 0 ≤ 1 / u ^ 2 := by positivity
  have p2 : 0 ≤ 1 / (u * n) := by positivity
  have p3 : 0 ≤ s1 n ^ 2 := by positivity
  have p4 : 0 ≤ s1 n / n := by positivity
  have c1 : 0 ≤ Cs * E ^ 2 / q ^ 2 := by positivity
  have c2 : 0 ≤ 2 * C0 * E / q := by positivity
  have c3 : 0 ≤ Cs * E ^ 2 / xiStar ^ 2 := by positivity
  have c4 : 0 ≤ 2 * π * C0 * E := by positivity
  have e4 : (2 * π * C0 * E) * (s1 n / n) = (2 * π * C0 * E) * (s1 n / n) := rfl
  nlinarith only [mul_nonneg c1 p1, mul_nonneg c2 p1, mul_nonneg c3 p1, mul_nonneg c4 p1,
    mul_nonneg c1 p2, mul_nonneg c2 p2, mul_nonneg c3 p2, mul_nonneg c4 p2,
    mul_nonneg c1 p3, mul_nonneg c2 p3, mul_nonneg c3 p3, mul_nonneg c4 p3,
    mul_nonneg c1 p4, mul_nonneg c2 p4, mul_nonneg c3 p4, mul_nonneg c4 p4, e4]

/-- The cell remainder `f_x(s_k) - ∫_{k-1/2}^{k+1/2} f_x ∘ s`. -/
noncomputable def cellR (x : ℝ) (s : ℝ → ℝ) (k : ℝ) : ℝ :=
  realLogT x (s k) - ∫ t in (k - 1 / 2)..(k + 1 / 2), realLogT x (s t)

lemma harm_le (L : ℕ) : ∑ m ∈ Finset.Icc 1 L, (1 / (m : ℝ)) ≤ 1 + Real.log L := by
  have := harmonic_le_one_add_log L
  rw [harmonic_eq_sum_Icc] at this
  have h2 : ((∑ i ∈ Finset.Icc 1 L, ((i : ℚ))⁻¹ : ℚ) : ℝ) = ∑ m ∈ Finset.Icc 1 L, (1 / (m : ℝ)) := by
    push_cast; simp
  rw [← h2]; exact_mod_cast this

lemma tail_sq (j : ℕ) (hj : 1 ≤ j) (L : ℕ) (hL : j ≤ L) :
    ∑ m ∈ Finset.Icc (j + 1) L, 1 / ((m : ℝ) ^ 2) ≤ 1 / (j : ℝ) - 1 / (L : ℝ) := by
  induction L, hL using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have : 1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hk0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- The per-cell bound for the cells at offset `m ≥ 2` (`j < m ≤ L`) on either side of the cell `n`. -/
lemma cell_near {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ K : ℝ, 0 < K ∧ ∀ (s s1 s2 s3 : ℝ → ℝ), ScaleHyp s s1 s2 s3 C0 →
    (∀ a, 1 ≤ a → 0 ≤ s a) → ∀ (x : ℝ), xiStar ≤ x → ∀ (n : ℝ) (m : ℕ), 2 ≤ n → 2 ≤ m →
      (m : ℝ) + 1 / 2 ≤ n / 2 → s (n - 1 / 2) ≤ x → x ≤ s (n + 1 / 2) →
      |cellR x s (n + m)| ≤ K * (4 / (m : ℝ) ^ 2 + 2 / (m * n) + s1 n ^ 2 + s1 n / n) / 12 ∧
      |cellR x s (n - m)| ≤ K * (4 / (m : ℝ) ^ 2 + 2 / (m * n) + s1 n ^ 2 + s1 n / n) / 12 := by
  obtain ⟨K, hK, hpt⟩ := gSecond_pt hC0
  refine ⟨K, hK, ?_⟩
  intro s s1 s2 s3 hs hs0 x hx n m hn hm hmn hx1 hx2
  have hx0 : 0 ≤ x := xiStar_pos.le.trans hx
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  have hσ : 0 < s1 n := hs.pos n hn1
  have hq : 0 < Real.exp (-C0) / 2 := by positivity
  -- pointwise bound at offset `u ∈ [m - 1/2, m + 1/2]`
  have hub : ∀ u : ℝ, m - 1 / 2 ≤ u → u ≤ m + 1 / 2 →
      K * (1 / u ^ 2 + 1 / (u * n) + s1 n ^ 2 + s1 n / n) ≤
        K * (4 / (m : ℝ) ^ 2 + 2 / (m * n) + s1 n ^ 2 + s1 n / n) := by
    intro u hu1 hu2
    have hu0 : (m : ℝ) / 2 ≤ u := by linarith
    have hu00 : 0 < u := by linarith
    have a1 : 1 / u ^ 2 ≤ 4 / (m : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hu0, hmR]
    have a2 : 1 / (u * n) ≤ 2 / (m * n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hu0, hn0]
    exact mul_le_mul_of_nonneg_left (by linarith) hK.le
  have key : ∀ (t u : ℝ), 1 ≤ u → u ≤ n / 2 → m - 1 / 2 ≤ u → u ≤ m + 1 / 2 → 1 ≤ t → n / 2 ≤ t →
      |t - n| = u → Real.exp (-C0) / 2 * u * s1 n ≤ |x - s t| →
      0 ≤ s t ∧ s t ≠ x ∧ |gSecond x s s1 s2 t| ≤
        K * (4 / (m : ℝ) ^ 2 + 2 / (m * n) + s1 n ^ 2 + s1 n / n) := by
    intro t u hu1 hu2 hmu1 hmu2 h1t hnt htu hd
    have hu00 : 0 < u := by linarith
    have hqu : 0 < Real.exp (-C0) / 2 * u * s1 n := by positivity
    have hne : s t ≠ x := by
      intro h
      rw [h, sub_self, abs_zero] at hd
      linarith
    exact ⟨hs0 t h1t, hne, (hpt s s1 s2 s3 x n u t _ hs hx hn hu1 hu2 htu h1t hnt (hs0 t h1t) hne rfl hd).trans
      (hub u hmu1 hmu2)⟩
  constructor
  · have hcell : ∀ t ∈ Icc ((n + m) - 1 / 2) ((n + m) + 1 / 2),
        0 ≤ s t ∧ s t ≠ x ∧ |gSecond x s s1 s2 t| ≤
          K * (4 / (m : ℝ) ^ 2 + 2 / (m * n) + s1 n ^ 2 + s1 n / n) := by
      intro t ht
      have hu1 : 1 ≤ t - n := by linarith [ht.1]
      have hu2 : t - n ≤ n / 2 := by linarith [ht.2]
      have hdr := hs.dist_right (n := n) (x := x) (m := t - n) hn hu1 hu2 hx2
      rw [show n + (t - n) = t by ring] at hdr
      have hpos : 0 < s t - x := lt_of_lt_of_le (by positivity) hdr
      refine key t (t - n) hu1 hu2 (by linarith [ht.1]) (by linarith [ht.2]) (by linarith) (by linarith)
        (abs_of_nonneg (by linarith)) ?_
      rw [abs_sub_comm, abs_of_pos hpos]; exact hdr
    exact (cell_remainder hs hx0 (by linarith) (fun t ht => (hcell t ht).1) (fun t ht => (hcell t ht).2.1)
      (fun t ht => (hcell t ht).2.2))
  · have hcell : ∀ t ∈ Icc ((n - m) - 1 / 2) ((n - m) + 1 / 2),
        0 ≤ s t ∧ s t ≠ x ∧ |gSecond x s s1 s2 t| ≤
          K * (4 / (m : ℝ) ^ 2 + 2 / (m * n) + s1 n ^ 2 + s1 n / n) := by
      intro t ht
      have hu1 : 1 ≤ n - t := by linarith [ht.2]
      have hu2 : n - t ≤ n / 2 := by linarith [ht.1]
      have hdl := hs.dist_left (n := n) (x := x) (m := n - t) hn hu1 hu2 hx1
      rw [show n - (n - t) = t by ring] at hdl
      have hpos : 0 < x - s t := lt_of_lt_of_le (by positivity) hdl
      refine key t (n - t) hu1 hu2 (by linarith [ht.2]) (by linarith [ht.1]) (by linarith) (by linarith)
        (by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)) ?_
      rw [abs_of_pos hpos]; exact hdl
    exact (cell_remainder hs hx0 (by linarith) (fun t ht => (hcell t ht).1) (fun t ht => (hcell t ht).2.1)
      (fun t ht => (hcell t ht).2.2))

/-- **S3, the cells `j < |m| ≤ L` around the cell `n` of `x`**: the sum of the cell remainders
`f_x(s_{n±m}) - ∫_{cell} f_x ∘ s` over `j < m ≤ L` (both sides) is at most
`K (1/j + (1 + log n)/n + n s'(n)² + s'(n))`; here `1 ≤ j`, `L + 1/2 ≤ n/2`, `K` depends only on `C0`. -/
theorem mid_near {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (s s1 s2 s3 : ℝ → ℝ), ScaleHyp s s1 s2 s3 C0 →
    (∀ a, 1 ≤ a → 0 ≤ s a) → ∀ (x : ℝ), xiStar ≤ x → ∀ (n j L : ℕ), 2 ≤ (n : ℝ) → 1 ≤ j → j ≤ L →
      (L : ℝ) + 1 / 2 ≤ n / 2 → s ((n : ℝ) - 1 / 2) ≤ x → x ≤ s ((n : ℝ) + 1 / 2) →
      |∑ m ∈ Finset.Icc (j + 1) L, (cellR x s ((n : ℝ) + m) + cellR x s ((n : ℝ) - m))| ≤
        K * (1 / (j : ℝ) + (1 + Real.log n) / n + n * s1 n ^ 2 + s1 n) := by
  obtain ⟨K, hK, hc⟩ := cell_near hC0
  refine ⟨K, hK.le, ?_⟩
  intro s s1 s2 s3 hs hs0 x hx n j L hn hj hjL hL hx1 hx2
  have hn0 : (0 : ℝ) < n := by linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hLn : (L : ℝ) ≤ n / 2 := by linarith
  have hσ : 0 ≤ s1 n := (hs.pos n (by linarith)).le
  set σ := s1 n with hσdef
  have hterm : ∀ m ∈ Finset.Icc (j + 1) L,
      |cellR x s ((n : ℝ) + m) + cellR x s ((n : ℝ) - m)| ≤
        K * (4 / (m : ℝ) ^ 2 + 2 / (m * n) + σ ^ 2 + σ / n) / 6 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hmR : (m : ℝ) ≤ L := by exact_mod_cast hm.2
    have hm2 : 2 ≤ m := by omega
    obtain ⟨h1, h2⟩ := hc s s1 s2 s3 hs hs0 x hx n m hn hm2 (by linarith) hx1 hx2
    calc _ ≤ |cellR x s ((n : ℝ) + m)| + |cellR x s ((n : ℝ) - m)| := abs_add_le _ _
      _ ≤ _ := by linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  have hm_pos : ∀ m ∈ Finset.Icc (j + 1) L, (0 : ℝ) < m := fun m hm => by
    have : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    exact_mod_cast this
  set S := Finset.Icc (j + 1) L with hS
  have e1 : ∑ m ∈ S, K * (4 / (m : ℝ) ^ 2 + 2 / (m * n) + σ ^ 2 + σ / n) / 6 =
      K / 6 * 4 * ∑ m ∈ S, 1 / ((m : ℝ) ^ 2) + K / 6 * (2 / n) * ∑ m ∈ S, 1 / (m : ℝ) +
        (S.card : ℝ) * (K / 6 * (σ ^ 2 + σ / n)) := by
    have : ∀ m ∈ S, K * (4 / (m : ℝ) ^ 2 + 2 / (m * n) + σ ^ 2 + σ / n) / 6 =
        K / 6 * 4 * (1 / ((m : ℝ) ^ 2)) + K / 6 * (2 / n) * (1 / (m : ℝ)) + K / 6 * (σ ^ 2 + σ / n) := by
      intro m hm
      have := (hm_pos m hm).ne'
      field_simp
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [e1]
  have hS1 : ∑ m ∈ S, 1 / ((m : ℝ) ^ 2) ≤ 1 / (j : ℝ) := by
    have := tail_sq j hj L hjL
    have hL0 : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
    linarith
  have hLge : (1 : ℝ) ≤ L := by exact_mod_cast hj.trans hjL
  have hLle : (L : ℝ) ≤ n := by linarith
  have hS2 : ∑ m ∈ S, 1 / (m : ℝ) ≤ 1 + Real.log n := by
    have h1 : ∑ m ∈ S, 1 / (m : ℝ) ≤ ∑ m ∈ Finset.Icc 1 L, 1 / (m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
        (fun m _ _ => by positivity)
    have h2 := harm_le L
    have h3 : Real.log L ≤ Real.log n := Real.log_le_log (by linarith) hLle
    linarith
  have hcard : (S.card : ℝ) ≤ n / 2 := by
    have : S.card ≤ L := by rw [hS, Nat.card_Icc]; omega
    have : (S.card : ℝ) ≤ L := by exact_mod_cast this
    linarith
  have hK6 : 0 ≤ K / 6 := by positivity
  have hs1 : 0 ≤ σ ^ 2 + σ / n := by positivity
  have t1 : K / 6 * 4 * ∑ m ∈ S, 1 / ((m : ℝ) ^ 2) ≤ K / 6 * 4 * (1 / (j : ℝ)) :=
    mul_le_mul_of_nonneg_left hS1 (by positivity)
  have t2 : K / 6 * (2 / n) * ∑ m ∈ S, 1 / (m : ℝ) ≤ K / 6 * (2 / n) * (1 + Real.log n) :=
    mul_le_mul_of_nonneg_left hS2 (by positivity)
  have t3 : (S.card : ℝ) * (K / 6 * (σ ^ 2 + σ / n)) ≤ n / 2 * (K / 6 * (σ ^ 2 + σ / n)) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have hnσ : n / 2 * (K / 6 * (σ ^ 2 + σ / n)) = K / 12 * (n * σ ^ 2 + σ) := by
    field_simp
    ring
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have q1 : 0 ≤ 1 / (j : ℝ) := by positivity
  have q2 : 0 ≤ (1 + Real.log n) / n := by positivity
  have q3 : 0 ≤ (n : ℝ) * σ ^ 2 + σ := by positivity
  have e2 : K / 6 * (2 / n) * (1 + Real.log n) = K / 3 * ((1 + Real.log n) / n) := by
    field_simp
    ring
  have hfin : K * (1 / (j : ℝ) + (1 + Real.log n) / n + n * σ ^ 2 + σ) =
      K * (1 / (j : ℝ)) + K * ((1 + Real.log n) / n) + K * (n * σ ^ 2 + σ) := by ring
  nlinarith only [t1, t2, t3, hnσ, e2, hfin, mul_nonneg hK.le q1, mul_nonneg hK.le q2, mul_nonneg hK.le q3]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.mid_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_near

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
