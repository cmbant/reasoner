module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6HFun
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Mid

/-!
# FIVE-U package E6, S3 inside the hole: the smooth part `h_x ∘ s` over the `2M+1` hole cells

For `x ≥ ξ_*` let `G` be the Lipschitz extension of `hfun x = f_x - log|x - ·|` (`hfun_ext`).  For a site curve `s`
(`ScaleHyp`, `s > 0`), `x` in the cell `n` and `M + 1/2 ≤ n/2`, `h_hole`: with `σ = s'(n)`,
`|G(s_n) + ∑_{m=1}^M (G(s_{n+m}) + G(s_{n-m})) - ∫_{n-M-1/2}^{n+M+1/2} G ∘ s| ≤ K (M σ² + M σ/n + σ)`.

The three central cells `|k - n| ≤ 1` (where `s` may hit `x`) use the Lipschitz bound `L e^{C_0} σ/2` each; the
outer cells (`s ≠ x`) use the Peano form `|h''| ≤ C` of `midpoint_remainder` with `|(G∘s)''| ≤ C σ² + C σ/n`.
Class: proved.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

open FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb

/-- The cell remainder of `G ∘ s`. -/
noncomputable def cellRG (G s : ℝ → ℝ) (k : ℝ) : ℝ := G (s k) - ∫ t in (k - 1 / 2)..(k + 1 / 2), G (s t)

lemma lipG_continuous {G : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hG : ∀ y1 y2, |G y1 - G y2| ≤ L * |y1 - y2|) :
    Continuous G := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun y1 y2 => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL]
  exact hG y1 y2

lemma s_contOn {s s1 s2 s3 : ℝ → ℝ} {C0 : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) : ContinuousOn s (Ici 1) :=
  fun a ha => (hs.d0 a ha).continuousAt.continuousWithinAt

lemma GS_intervalIntegrable {s s1 s2 s3 : ℝ → ℝ} {C0 : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) {G : ℝ → ℝ}
    (hG : Continuous G) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun t => G (s t)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine hG.comp_continuousOn ((s_contOn hs).mono ?_)
  intro t ht
  rw [uIcc_eq_union] at ht
  rcases ht with ht | ht
  · exact le_trans ha ht.1
  · exact le_trans hb ht.1

/-- Lipschitz bound of `s` on `[n - 3/2, n + 3/2]`: `|s u - s v| ≤ e^{C_0} s'(n) |u - v|`. -/
lemma s_lip_near {s s1 s2 s3 : ℝ → ℝ} {C0 n u v : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hn : 3 ≤ n)
    (hu : |u - n| ≤ n / 2) (hv : |v - n| ≤ n / 2) :
    |s u - s v| ≤ Real.exp C0 * s1 n * |u - v| := by
  have hn2 : 2 ≤ n := by linarith
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := s) (f' := s1)
    (s := Icc (n - n / 2) (n + n / 2)) (C := Real.exp C0 * s1 n)
    (fun a ha => (hs.d0 a (by linarith [ha.1])).hasDerivWithinAt)
    (fun a ha => by
      have h1 : 1 ≤ a := by linarith [ha.1]
      have h2 : |a - n| ≤ n / 2 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
      rw [Real.norm_eq_abs, abs_of_pos (hs.pos a h1)]
      exact (hs.s1_ratio hn2 h2).2)
    (convex_Icc _ _) (x := v) (y := u)
    ⟨by linarith [(abs_le.mp hv).1], by linarith [(abs_le.mp hv).2]⟩
    ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
  simpa using this

/-- Central cells: Lipschitz bound of the cell remainder. -/
lemma cellRG_lip {s s1 s2 s3 : ℝ → ℝ} {C0 n k L : ℝ} {G : ℝ → ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hn : 3 ≤ n)
    (hL : 0 ≤ L) (hG : ∀ y1 y2, |G y1 - G y2| ≤ L * |y1 - y2|) (hk : |k - n| ≤ 1) :
    |cellRG G s k| ≤ L * (Real.exp C0 * s1 n) / 2 := by
  have hGc := lipG_continuous hL hG
  have hk1 : 1 ≤ k - 1 / 2 := by linarith [(abs_le.mp hk).1]
  have hint := GS_intervalIntegrable hs hGc (a := k - 1 / 2) (b := k + 1 / 2) hk1 (by linarith)
  have hconst : ∫ t in (k - 1 / 2)..(k + 1 / 2), G (s k) = G (s k) := by
    rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
  unfold cellRG
  rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := k - 1 / 2) (b := k + 1 / 2)
    (f := fun t => G (s k) - G (s t)) (C := L * (Real.exp C0 * s1 n) / 2) (fun t ht => by
      rw [uIoc_of_le (by linarith)] at ht
      have htk : |t - k| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hkn := abs_le.mp hk
      have h1 := hG (s k) (s t)
      have h2 := s_lip_near hs hn (u := k) (v := t) (by rw [abs_le]; constructor <;> linarith)
        (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
      have hpos : 0 ≤ Real.exp C0 * s1 n := mul_nonneg (Real.exp_pos _).le (hs.pos n (by linarith)).le
      rw [Real.norm_eq_abs]
      calc |G (s k) - G (s t)| ≤ L * |s k - s t| := h1
        _ ≤ L * (Real.exp C0 * s1 n * |k - t|) := mul_le_mul_of_nonneg_left h2 hL
        _ ≤ L * (Real.exp C0 * s1 n * (1 / 2)) := by
            apply mul_le_mul_of_nonneg_left _ hL
            apply mul_le_mul_of_nonneg_left _ hpos
            rw [abs_sub_comm]; exact htk
        _ = L * (Real.exp C0 * s1 n) / 2 := by ring)
  rw [Real.norm_eq_abs] at this
  have e : |(k + 1 / 2) - (k - 1 / 2)| = 1 := by rw [show (k + 1 / 2) - (k - 1 / 2) = 1 by ring]; simp
  rw [e, mul_one] at this
  exact this

/-- Outer cells (`s ≠ x` on the cell): Peano bound. -/
lemma cellRG_outer (C0 : ℝ) (hC0 : 0 ≤ C0) : ∃ KA : ℝ, 0 ≤ KA ∧ ∀ {s s1 s2 s3 : ℝ → ℝ}, ScaleHyp s s1 s2 s3 C0 →
    (∀ a, 1 ≤ a → 0 < s a) → ∀ {x n k : ℝ} {G : ℝ → ℝ}, xiStar ≤ x → 3 ≤ n →
    (∀ y, 0 < y → y ≠ x → G y = hfun x y) → |k - n| + 1 / 2 ≤ n / 2 →
    (∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), s t ≠ x) →
    |cellRG G s k| ≤ KA * (s1 n ^ 2 + s1 n / n) := by
  obtain ⟨CH, C, hCH, hC, hb⟩ := dh_bounds
  have hxi := xiStar_pos
  set E := Real.exp C0 with hE
  have hEp : 0 < E := Real.exp_pos _
  refine ⟨((CH + C / xiStar ^ 2) * E ^ 2 + (π + 1 / xiStar) * (2 * C0 * E)) / 12, by positivity, ?_⟩
  intro s s1 s2 s3 hs hs0 x n k G hx hn hG hk hne
  have hx0 : 0 ≤ x := hxi.le.trans hx
  have hn2 : 2 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hσ : 0 < s1 n := hs.pos n (by linarith)
  set σ := s1 n with hσdef
  have hkn := abs_le.mp (show |k - n| ≤ n / 2 - 1 / 2 by linarith [abs_nonneg (k - n)])
  have hcell : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), n / 2 ≤ t ∧ |t - n| ≤ n / 2 := by
    intro t ht
    refine ⟨by linarith [ht.1, hkn.1], abs_le.mpr ⟨by linarith [ht.1, hkn.1], by linarith [ht.2, hkn.2]⟩⟩
  have hG1 : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2), HasDerivAt (fun t => G (s t)) (Dh x (s t) * s1 t) t := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith [(hcell t ht).1]
    have hp := hs0 t ht1
    have hh := (hfun_hasDerivAt hx0 hp.le (hne t ht)).1
    have hGe : G =ᶠ[nhds (s t)] hfun x := by
      filter_upwards [isOpen_Ioi.mem_nhds hp, isOpen_ne.mem_nhds (hne t ht)] with y hy1 hy2
      exact hG y hy1 hy2
    exact (hh.congr_of_eventuallyEq hGe).comp t (hs.d0 t ht1)
  have hG2 : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2),
      HasDerivAt (fun t => Dh x (s t) * s1 t) (D2h x (s t) * s1 t ^ 2 + Dh x (s t) * s2 t) t := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith [(hcell t ht).1]
    have hp := hs0 t ht1
    have hh := (hfun_hasDerivAt hx0 hp.le (hne t ht)).2
    have := (hh.comp t (hs.d0 t ht1)).mul (hs.d1 t ht1)
    refine this.congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have hbound : ∀ t ∈ Icc (k - 1 / 2) (k + 1 / 2),
      |D2h x (s t) * s1 t ^ 2 + Dh x (s t) * s2 t| ≤
        (CH + C / xiStar ^ 2) * (E * σ) ^ 2 + (π + 1 / xiStar) * (2 * C0 * (E * σ) / n) := by
    intro t ht
    obtain ⟨htn, htd⟩ := hcell t ht
    have ht1 : 1 ≤ t := by linarith
    have hp := hs0 t ht1
    obtain ⟨b1, b2⟩ := hb hx0 hp.le (hne t ht)
    have hxs : xiStar ≤ x + s t := by linarith
    have c1 : C / (x + s t) ^ 2 ≤ C / xiStar ^ 2 := by
      rw [div_eq_mul_one_div C, div_eq_mul_one_div C]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ hxi.le hxs 2)) hC.le
    have c2 : 1 / (x + s t) ≤ 1 / xiStar := one_div_le_one_div_of_le hxi hxs
    have hr := (hs.s1_ratio hn2 htd).2
    have hs1t : 0 < s1 t := hs.pos t ht1
    have hs2t : |s2 t| ≤ 2 * C0 * (E * σ) / n := by
      refine (hs.b2 t ht1).trans ?_
      rw [div_le_div_iff₀ (by linarith) hn0]
      have h3 : C0 * s1 t ≤ C0 * (E * σ) := mul_le_mul_of_nonneg_left hr hC0
      have h4 := mul_le_mul_of_nonneg_right h3 hn0.le
      have h5 := mul_le_mul_of_nonneg_left (by linarith : n ≤ 2 * t) (mul_nonneg hC0 (mul_nonneg hEp.le hσ.le))
      nlinarith only [h4, h5]
    have hs1sq : s1 t ^ 2 ≤ (E * σ) ^ 2 := pow_le_pow_left₀ hs1t.le hr 2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (s1 t))]
    have d1 : |D2h x (s t)| * s1 t ^ 2 ≤ (CH + C / xiStar ^ 2) * (E * σ) ^ 2 :=
      mul_le_mul (by linarith) hs1sq (sq_nonneg _) (by positivity)
    have d2 : |Dh x (s t)| * |s2 t| ≤ (π + 1 / xiStar) * (2 * C0 * (E * σ) / n) :=
      mul_le_mul (by linarith) hs2t (abs_nonneg _) (by positivity)
    linarith
  have hrem := FormalResearch.Asymptotics.midpoint_remainder (f := fun t => G (s t))
    (f1 := fun t => Dh x (s t) * s1 t) (f2 := fun t => D2h x (s t) * s1 t ^ 2 + Dh x (s t) * s2 t)
    hG1 hG2 hbound
  unfold cellRG
  refine hrem.trans ?_
  have e : ((CH + C / xiStar ^ 2) * E ^ 2 + (π + 1 / xiStar) * (2 * C0 * E)) / 12 * (σ ^ 2 + σ / n) -
      ((CH + C / xiStar ^ 2) * (E * σ) ^ 2 + (π + 1 / xiStar) * (2 * C0 * (E * σ) / n)) / 12 =
      ((CH + C / xiStar ^ 2) * E ^ 2 * (σ / n) + (π + 1 / xiStar) * (2 * C0 * E) * σ ^ 2) / 12 := by
    field_simp
    ring
  have : 0 ≤ ((CH + C / xiStar ^ 2) * E ^ 2 * (σ / n) + (π + 1 / xiStar) * (2 * C0 * E) * σ ^ 2) / 12 := by
    positivity
  linarith

/-- The hole sum of `G ∘ s` is the sum of the cell remainders. -/
lemma hole_identity {s s1 s2 s3 : ℝ → ℝ} {C0 n : ℝ} {G : ℝ → ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hGc : Continuous G)
    (hn : 3 ≤ n) : ∀ M : ℕ, (M : ℝ) + 1 / 2 ≤ n / 2 →
    G (s n) + ∑ m ∈ Finset.Icc 1 M, (G (s (n + m)) + G (s (n - m))) -
        ∫ t in (n - M - 1 / 2)..(n + M + 1 / 2), G (s t) =
      cellRG G s n + ∑ m ∈ Finset.Icc 1 M, (cellRG G s (n + m) + cellRG G s (n - m)) := by
  intro M
  induction M with
  | zero =>
    intro _
    simp [cellRG]
  | succ M ih =>
    intro hM
    have hM' : (M : ℝ) + 1 / 2 ≤ n / 2 := by push_cast at hM; linarith
    have hMr : (M : ℝ) + 1 + 1 / 2 ≤ n / 2 := by push_cast at hM; linarith
    have ih' := ih hM'
    have i1 : 1 ≤ n - M - 3 / 2 := by linarith
    have i2 : 1 ≤ n - M - 1 / 2 := by linarith
    have i3 : 1 ≤ n + M + 1 / 2 := by linarith
    have i4 : 1 ≤ n + M + 3 / 2 := by linarith
    have a1 := GS_intervalIntegrable hs hGc (a := n - M - 3 / 2) (b := n - M - 1 / 2) i1 i2
    have a2 := GS_intervalIntegrable hs hGc (a := n - M - 1 / 2) (b := n + M + 1 / 2) i2 i3
    have a3 := GS_intervalIntegrable hs hGc (a := n + M + 1 / 2) (b := n + M + 3 / 2) i3 i4
    have e1 := intervalIntegral.integral_add_adjacent_intervals a1 a2
    have e2 := intervalIntegral.integral_add_adjacent_intervals (a1.trans a2) a3
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    push_cast
    unfold cellRG at *
    simp only [show n - ((M : ℝ) + 1) - 1 / 2 = n - M - 3 / 2 by ring,
      show n + ((M : ℝ) + 1) + 1 / 2 = n + M + 3 / 2 by ring,
      show n + ((M : ℝ) + 1) - 1 / 2 = n + M + 1 / 2 by ring,
      show n - ((M : ℝ) + 1) + 1 / 2 = n - M - 1 / 2 by ring]
    linarith [ih', e1, e2]

/-- **The smooth part over the hole cells.**  For `x ≥ ξ_*` in the cell `n` (`3 ≤ n`, `M + 1/2 ≤ n/2`) there is a
Lipschitz `G`, equal to `hfun x = f_x - log|x - ·|` away from `x`, with
`|G(s_n) + ∑_{m=1}^M (G(s_{n+m}) + G(s_{n-m})) - ∫_{n-M-1/2}^{n+M+1/2} G ∘ s| ≤ K (M σ² + M σ/n + σ)`, `σ = s'(n)`. -/
theorem h_hole (C0 : ℝ) (hC0 : 0 ≤ C0) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {s s1 s2 s3 : ℝ → ℝ}, ScaleHyp s s1 s2 s3 C0 →
    (∀ a, 1 ≤ a → 0 < s a) → ∀ {x : ℝ}, xiStar ≤ x → ∀ n M : ℕ, 3 ≤ n → (M : ℝ) + 1 / 2 ≤ n / 2 →
    s ((n : ℝ) - 1 / 2) ≤ x → x ≤ s ((n : ℝ) + 1 / 2) →
    ∃ G : ℝ → ℝ, Continuous G ∧ (∀ y, 0 ≤ y → y ≠ x → G y = hfun x y) ∧
      IntervalIntegrable (fun t => G (s t)) volume ((n : ℝ) - M - 1 / 2) ((n : ℝ) + M + 1 / 2) ∧
      |G (s n) + ∑ m ∈ Finset.Icc 1 M, (G (s ((n : ℝ) + m)) + G (s ((n : ℝ) - m))) -
          ∫ t in ((n : ℝ) - M - 1 / 2)..((n : ℝ) + M + 1 / 2), G (s t)| ≤
        K * (M * s1 n ^ 2 + M * s1 n / n + s1 n) := by
  obtain ⟨KA, hKA, hout⟩ := cellRG_outer C0 hC0
  have hxi := xiStar_pos
  set E := Real.exp C0 with hE
  have hEp : 0 < E := Real.exp_pos _
  set L : ℝ := π + xiStar⁻¹ with hL
  have hL0 : 0 < L := by positivity
  refine ⟨2 * KA + 3 * L * E / 2, by positivity, ?_⟩
  intro s s1 s2 s3 hs hs0 x hx n M hn hM hx1 hx2
  obtain ⟨G, hGl, hGe⟩ := hfun_ext hx
  have hGl' : ∀ y1 y2, |G y1 - G y2| ≤ L * |y1 - y2| := hGl
  have hGc := lipG_continuous hL0.le hGl'
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hσ : 0 < s1 n := hs.pos n (by linarith)
  set σ := s1 n with hσdef
  have hx0 : 0 ≤ x := hxi.le.trans hx
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨G, hGc, hGe, GS_intervalIntegrable hs hGc (by linarith) (by linarith), ?_⟩
  rw [hole_identity hs hGc hnr M hM]
  set c : ℝ := L * (E * σ) / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  -- central cell
  have hR0 : |cellRG G s n| ≤ c :=
    cellRG_lip hs hnr hL0.le hGl' (by simp)
  -- the terms
  have hterm : ∀ m ∈ Finset.Icc 1 M, |cellRG G s ((n : ℝ) + m)| + |cellRG G s ((n : ℝ) - m)| ≤
      2 * (KA * (σ ^ 2 + σ / n)) + (if m = 1 then 2 * c else 0) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hmr : (m : ℝ) + 1 / 2 ≤ n / 2 := by
      have : (m : ℝ) ≤ M := by exact_mod_cast hm.2
      linarith
    have hKA0 : 0 ≤ KA * (σ ^ 2 + σ / n) := by positivity
    by_cases hm1 : m = 1
    · subst hm1
      simp only [if_true]
      have a1 := cellRG_lip (k := (n : ℝ) + (1 : ℕ)) hs hnr hL0.le hGl' (by simp)
      have a2 := cellRG_lip (k := (n : ℝ) - (1 : ℕ)) hs hnr hL0.le hGl' (by simp)
      linarith
    · have hm2 : 2 ≤ m := by omega
      have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      simp only [hm1, if_false, add_zero]
      have b1 := hout hs hs0 (x := x) (n := n) (k := (n : ℝ) + m) (G := G) hx hnr
        (fun y hy hne => hGe y hy.le hne) (by rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]; exact hmr)
        (fun t ht => by
          have h1 : (m : ℝ) - 1 / 2 ≤ t - n := by linarith [ht.1]
          have h2 : t - n ≤ n / 2 := by linarith [ht.2]
          have hdr := hs.dist_right (n := (n : ℝ)) (x := x) (m := t - n) (by linarith) (by linarith) h2 hx2
          rw [show (n : ℝ) + (t - n) = t by ring] at hdr
          have hp : 0 < Real.exp (-C0) / 2 * (t - n) * s1 n := by
            have : 0 < t - n := by linarith
            positivity
          have : 0 < s t - x := lt_of_lt_of_le hp hdr
          exact ne_of_gt (by linarith))
      have b2 := hout hs hs0 (x := x) (n := n) (k := (n : ℝ) - m) (G := G) hx hnr
        (fun y hy hne => hGe y hy.le hne) (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]; exact hmr)
        (fun t ht => by
          have h1 : (m : ℝ) - 1 / 2 ≤ n - t := by linarith [ht.2]
          have h2 : n - t ≤ n / 2 := by linarith [ht.1]
          have hdl := hs.dist_left (n := (n : ℝ)) (x := x) (m := n - t) (by linarith) (by linarith) h2 hx1
          rw [show (n : ℝ) - (n - t) = t by ring] at hdl
          have hp : 0 < Real.exp (-C0) / 2 * (n - t) * s1 n := by
            have : 0 < (n : ℝ) - t := by linarith
            positivity
          have : 0 < x - s t := lt_of_lt_of_le hp hdl
          exact ne_of_lt (by linarith))
      linarith
  have hsum : ∑ m ∈ Finset.Icc 1 M, (|cellRG G s ((n : ℝ) + m)| + |cellRG G s ((n : ℝ) - m)|) ≤
      M * (2 * (KA * (σ ^ 2 + σ / n))) + 2 * c := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have : ∑ m ∈ Finset.Icc 1 M, (if m = 1 then 2 * c else 0) ≤ 2 * c := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> linarith
    linarith
  calc |cellRG G s n + ∑ m ∈ Finset.Icc 1 M, (cellRG G s ((n : ℝ) + m) + cellRG G s ((n : ℝ) - m))|
      ≤ |cellRG G s n| + ∑ m ∈ Finset.Icc 1 M, |cellRG G s ((n : ℝ) + m) + cellRG G s ((n : ℝ) - m)| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ c + ∑ m ∈ Finset.Icc 1 M, (|cellRG G s ((n : ℝ) + m)| + |cellRG G s ((n : ℝ) - m)|) := by
        refine add_le_add hR0 (Finset.sum_le_sum fun m _ => abs_add_le _ _)
    _ ≤ c + (M * (2 * (KA * (σ ^ 2 + σ / n))) + 2 * c) := by linarith
    _ ≤ _ := by
        have e : (2 * KA + 3 * L * E / 2) * (M * σ ^ 2 + M * σ / n + σ) -
            (c + (M * (2 * (KA * (σ ^ 2 + σ / n))) + 2 * c)) =
            2 * KA * σ + 3 * L * E / 2 * (M * σ ^ 2 + M * σ / n) := by
          rw [hc]; field_simp; ring
        have : 0 ≤ 2 * KA * σ + 3 * L * E / 2 * (M * σ ^ 2 + M * σ / n) := by positivity
        linarith

lemma s_strictMono {s s1 s2 s3 : ℝ → ℝ} {C0 : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) : StrictMonoOn s (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) (s_contOn hs) ?_
  intro t ht
  rw [interior_Ici] at ht
  rw [(hs.d0 t (le_of_lt ht)).deriv]
  exact hs.pos t (le_of_lt ht)

/-- The extension `G` and `hfun x` have the same cell integrals (they differ at most at the single point `s t = x`). -/
lemma int_hfun_eq {s s1 s2 s3 : ℝ → ℝ} {C0 x : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hs0 : ∀ a, 1 ≤ a → 0 < s a)
    {G : ℝ → ℝ} (hGe : ∀ y, 0 ≤ y → y ≠ x → G y = hfun x y) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∫ t in a..b, hfun x (s t) = ∫ t in a..b, G (s t) := by
  have hnull : volume {t : ℝ | 1 ≤ t ∧ s t = x} = 0 := by
    refine Set.Subsingleton.measure_zero ?_ _
    intro t1 h1 t2 h2
    exact (s_strictMono hs).injOn (mem_Ici.mpr h1.1) (mem_Ici.mpr h2.1) (h1.2.trans h2.2.symm)
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro t ht
  simp only [mem_setOf_eq, not_imp, not_forall] at ht
  obtain ⟨hmem, hne⟩ := ht
  have h1 : 1 ≤ t := by
    rw [uIoc_eq_union] at hmem
    rcases hmem with h | h
    · exact le_trans ha h.1.le
    · exact le_trans hb h.1.le
  refine ⟨h1, ?_⟩
  by_contra hx
  exact hne (hGe _ (hs0 t h1).le hx).symm

lemma hfun_s_intervalIntegrable {s s1 s2 s3 : ℝ → ℝ} {C0 x : ℝ} (hs : ScaleHyp s s1 s2 s3 C0)
    (hs0 : ∀ a, 1 ≤ a → 0 < s a) {G : ℝ → ℝ} (hGc : Continuous G) (hGe : ∀ y, 0 ≤ y → y ≠ x → G y = hfun x y)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun t => hfun x (s t)) volume a b := by
  have hnull : volume {t : ℝ | 1 ≤ t ∧ s t = x} = 0 := by
    refine Set.Subsingleton.measure_zero ?_ _
    intro t1 h1 t2 h2
    exact (s_strictMono hs).injOn (mem_Ici.mpr h1.1) (mem_Ici.mpr h2.1) (h1.2.trans h2.2.symm)
  refine (GS_intervalIntegrable hs hGc (G := G) ha hb).congr_ae ?_
  refine (ae_restrict_iff' (measurableSet_uIoc (a := a) (b := b))).mpr ?_
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro t ht
  simp only [mem_setOf_eq, not_imp] at ht
  obtain ⟨hmem, hne⟩ := ht
  have h1 : 1 ≤ t := by
    rw [uIoc_eq_union] at hmem
    rcases hmem with h | h
    · exact le_trans ha h.1.le
    · exact le_trans hb h.1.le
  refine ⟨h1, ?_⟩
  by_contra hx
  exact hne (hGe _ (hs0 t h1).le hx)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.h_hole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_hole

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
