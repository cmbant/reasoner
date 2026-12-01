module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Lin
public import FormalResearch.ModularBootstrap.FiveTerm.UpperPairTaylor
public import FormalResearch.Asymptotics.MidpointRule

/-!
# FIVE-U package E6, step F4 (zero comb inside the hole): outer cells of `log(s-x)²` against the linear model
(Lemma C12 (1), `cts:regII-fl`)

For a site curve `s` (`ScaleHyp`), `x` in the cell `n`, `ς = (s_n - x)/s'_n`, put
`g(a) = log((s(a) - x)²)` and `g_lin(a) = log((s'_n (a - n + ς))²)`.  Their difference `φ = g - g_lin` has
`φ'' = 2 s''/D - 2 s'²/D² + 2/(a - n + ς)²`, `D = s(a) - x`, and for `3/2 ≤ |a - n| ≤ n/2`
`|φ''| ≤ K_1/(n |a - n|) + K_2/n²` (`phi2_pt`), because `s'(a)/D - 1/(a-n+ς) = O(1/n)`
(mean value theorem and the Lipschitz bound for `s'`).  Summing the midpoint remainders over the outer cells
`2 ≤ |m| ≤ M` gives `O((1 + log n)/n)` (`outer_sum`).  Class: proved.
-/

@[expose] public section

open Set MeasureTheory

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open scoped Real

/-- `φ'' = 2 s''/D - 2 s'²/D² + 2/(a - n + ς)²`. -/
noncomputable def phi2 (s s1 s2 : ℝ → ℝ) (x n ς a : ℝ) : ℝ :=
  2 * s2 a / (s a - x) - 2 * s1 a ^ 2 / (s a - x) ^ 2 + 2 / (a - n + ς) ^ 2

lemma lip_s1 {s s1 s2 s3 : ℝ → ℝ} {C0 n u v : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hn : 2 ≤ n)
    (hu : |u - n| ≤ n / 2) (hv : |v - n| ≤ n / 2) :
    |s1 u - s1 v| ≤ (2 * C0 * Real.exp C0 * s1 n / n) * |u - v| := by
  have hn0 : 0 < n := by linarith
  have hI : ∀ w ∈ Icc (n / 2) (3 * n / 2), 1 ≤ w ∧ |w - n| ≤ n / 2 := fun w hw =>
    ⟨by linarith [hw.1], abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
  have hu' : u ∈ Icc (n / 2) (3 * n / 2) := by
    have := abs_le.mp hu; exact ⟨by linarith, by linarith⟩
  have hv' : v ∈ Icc (n / 2) (3 * n / 2) := by
    have := abs_le.mp hv; exact ⟨by linarith, by linarith⟩
  have key := (convex_Icc (n / 2) (3 * n / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := s1) (f' := s2)
    (C := 2 * C0 * Real.exp C0 * s1 n / n) (fun w hw => (hs.d1 w (hI w hw).1).hasDerivWithinAt)
    (fun w hw => by
      rw [Real.norm_eq_abs]
      have h1 := hs.b2 w (hI w hw).1
      have h2 := (hs.s1_ratio hn (ξ := w) (hI w hw).2).2
      have hw0 : n / 2 ≤ w := hw.1
      have hp := hs.pos w (hI w hw).1
      have hp0 := hs.pos n (by linarith)
      refine h1.trans ?_
      rw [div_le_div_iff₀ (by linarith) hn0]
      have := mul_le_mul_of_nonneg_left h2 hs.c0
      have h3 := mul_le_mul_of_nonneg_right this hn0.le
      have h4 := mul_le_mul_of_nonneg_left (by linarith : n ≤ 2 * w)
        (mul_nonneg hs.c0 (mul_nonneg (Real.exp_pos C0).le hp0.le))
      nlinarith only [h3, h4]) hv' hu'
  simpa [Real.norm_eq_abs] using key

/-- Algebra of the `φ''` bound. -/
lemma phi2_alg {s2a s1a D τ ε n t Cε q σ C0 E : ℝ} (hn : 0 < n) (ht : 3 / 2 ≤ |t|) (hq : 0 < q) (hσ : 0 < σ)
    (hC0 : 0 ≤ C0) (hE : 0 < E) (hD : q * |t| * σ ≤ |D|) (hτ : |t| / 2 ≤ |τ|)
    (hs2 : |s2a| ≤ C0 * E * σ * 2 / n) (hε : |ε| ≤ Cε / n) (hCε : 0 ≤ Cε) (hrel : s1a / D = 1 / τ + ε) :
    |2 * s2a / D - 2 * s1a ^ 2 / D ^ 2 + 2 / τ ^ 2| ≤
      (4 * C0 * E / q + 8 * Cε) / (n * |t|) + (2 * Cε ^ 2) / n ^ 2 := by
  have ht0 : 0 < |t| := by linarith
  have hDp : 0 < |D| := lt_of_lt_of_le (by positivity) hD
  have hτp : 0 < |τ| := lt_of_lt_of_le (by positivity) hτ
  have hD0 : D ≠ 0 := abs_pos.mp hDp
  have hτ0 : τ ≠ 0 := abs_pos.mp hτp
  have e1 : 2 * s2a / D - 2 * s1a ^ 2 / D ^ 2 + 2 / τ ^ 2 = 2 * s2a / D - 4 * ε / τ - 2 * ε ^ 2 := by
    have : s1a ^ 2 / D ^ 2 = (s1a / D) ^ 2 := by rw [div_pow]
    have h2 : 2 * s1a ^ 2 / D ^ 2 = 2 * (s1a / D) ^ 2 := by rw [mul_div_assoc, this]
    rw [h2, hrel]
    field_simp
    ring
  rw [e1]
  have b1 : |2 * s2a / D| ≤ 4 * C0 * E / q / (n * |t|) := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |s2a| / |D| ≤ (2 * (C0 * E * σ * 2 / n)) / (q * |t| * σ) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hD
      _ = 4 * C0 * E / q / (n * |t|) := by field_simp; ring
  have b2 : |4 * ε / τ| ≤ 8 * Cε / (n * |t|) := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc 4 * |ε| / |τ| ≤ (4 * (Cε / n)) / (|t| / 2) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hτ
      _ = 8 * Cε / (n * |t|) := by field_simp; ring
  have b3 : |2 * ε ^ 2| ≤ 2 * Cε ^ 2 / n ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
    have : |ε| ^ 2 ≤ (Cε / n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hε 2
    calc 2 * |ε| ^ 2 ≤ 2 * (Cε / n) ^ 2 := by linarith
      _ = 2 * Cε ^ 2 / n ^ 2 := by field_simp
  have hsplit : (4 * C0 * E / q + 8 * Cε) / (n * |t|) = 4 * C0 * E / q / (n * |t|) + 8 * Cε / (n * |t|) := by
    rw [add_div]
  calc |2 * s2a / D - 4 * ε / τ - 2 * ε ^ 2| ≤ |2 * s2a / D| + |4 * ε / τ| + |2 * ε ^ 2| := by
        refine (abs_sub _ _).trans ?_
        have := abs_sub (2 * s2a / D) (4 * ε / τ)
        linarith
    _ ≤ _ := by rw [hsplit]; linarith

/-- `|s(a) - x| ≥ q |a - n| s'(n)` (`q = e^{-C0}/2`) for `x` in the cell `n` and `1 ≤ |a - n| ≤ n/2`. -/
lemma abs_D_ge {s s1 s2 s3 : ℝ → ℝ} {C0 n x a : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hn : 2 ≤ n)
    (hx1 : s (n - 1 / 2) ≤ x) (hx2 : x ≤ s (n + 1 / 2)) (h1 : 1 ≤ |a - n|) (h2 : |a - n| ≤ n / 2) :
    Real.exp (-C0) / 2 * |a - n| * s1 n ≤ |s a - x| := by
  rcases le_or_gt 0 (a - n) with h | h
  · rw [abs_of_nonneg h] at h1 h2 ⊢
    have := hs.dist_right (n := n) (x := x) (m := a - n) hn h1 h2 hx2
    rw [show n + (a - n) = a by ring] at this
    exact this.trans (le_abs_self _)
  · rw [abs_of_neg h] at h1 h2 ⊢
    have := hs.dist_left (n := n) (x := x) (m := -(a - n)) hn h1 h2 hx1
    rw [show n - -(a - n) = a by ring] at this
    refine this.trans ?_
    rw [abs_sub_comm]
    exact le_abs_self _

/-- **Pointwise bound for `φ''` on the outer cells**: `|φ''| ≤ K₁/(n |a - n|) + K₂/n²` for
`3/2 ≤ |a - n| ≤ n/2`, `x` in the cell `n ≥ 3C₀ + 2`. -/
theorem phi2_pt {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ K1 K2 : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧
    ∀ (s s1 s2 s3 : ℝ → ℝ) (x n a : ℝ), ScaleHyp s s1 s2 s3 C0 → 3 * C0 + 2 ≤ n → s (n - 1 / 2) ≤ x →
      x ≤ s (n + 1 / 2) → 3 / 2 ≤ |a - n| → |a - n| ≤ n / 2 →
      |phi2 s s1 s2 x n ((s n - x) / s1 n) a| ≤ K1 / (n * |a - n|) + K2 / n ^ 2 := by
  set q : ℝ := Real.exp (-C0) / 2 with hq
  set E : ℝ := Real.exp C0 with hE
  have hqp : 0 < q := by positivity
  have hEp : 0 < E := Real.exp_pos _
  set Cε : ℝ := 6 * C0 * E / q with hCε
  have hCε0 : 0 ≤ Cε := by positivity
  refine ⟨4 * C0 * E / q + 8 * Cε, 2 * Cε ^ 2, by positivity, by positivity, ?_⟩
  intro s s1 s2 s3 x n a hs hn hx1 hx2 ht1 ht2
  have hn2 : 2 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hσ : 0 < s1 n := hs.pos n (by linarith)
  set σ := s1 n with hσdef
  have hς := hs.varsigma_le hn hx1 hx2
  set ς := (s n - x) / σ with hςdef
  set t := a - n with htdef
  have ha1 : 1 ≤ a := by have := abs_le.mp ht2; linarith [this.1]
  have han : n / 2 ≤ a := by have := abs_le.mp ht2; linarith [this.1]
  have hD := abs_D_ge hs hn2 hx1 hx2 (by linarith) ht2
  rw [← htdef] at hD
  set D := s a - x with hDdef
  have hτ : |t| / 2 ≤ |t + ς| := by
    have := abs_sub_abs_le_abs_sub t (-ς)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  -- bounds on `s1 a`, `s2 a`
  have hr := (hs.s1_ratio hn2 (ξ := a) ht2).2
  have hs2 : |s2 a| ≤ C0 * E * σ * 2 / n := by
    refine (hs.b2 a ha1).trans ?_
    rw [div_le_div_iff₀ (by linarith) hn0]
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hs.c0) hn0.le
    have h4 := mul_le_mul_of_nonneg_left (by linarith : n ≤ 2 * a)
      (mul_nonneg hs.c0 (mul_nonneg hEp.le hσ.le))
    nlinarith only [h3, h4]
  -- mean value theorem
  obtain ⟨ξ, hξn, hξa, hmvt⟩ : ∃ ξ, |ξ - n| ≤ |t| ∧ |a - ξ| ≤ |t| ∧ s a - s n = s1 ξ * t := by
    rcases lt_trichotomy a n with h | h | h
    · obtain ⟨ξ, hξ, e⟩ := hs.mvt h ha1
      have ht' : |t| = n - a := by rw [htdef, abs_of_neg (show a - n < 0 by linarith)]; ring
      refine ⟨ξ, ?_, ?_, ?_⟩
      · rw [ht', abs_le]; constructor <;> linarith [hξ.1, hξ.2]
      · rw [ht', abs_le]; constructor <;> linarith [hξ.1, hξ.2]
      · rw [htdef]; linarith
    · exfalso
      have : (3 : ℝ) / 2 ≤ |a - n| := ht1
      rw [h, sub_self, abs_zero] at this
      linarith
    · obtain ⟨ξ, hξ, e⟩ := hs.mvt h (by linarith)
      have ht' : |t| = a - n := by rw [htdef, abs_of_pos (show 0 < a - n by linarith)]
      refine ⟨ξ, ?_, ?_, ?_⟩
      · rw [ht', abs_le]; constructor <;> linarith [hξ.1, hξ.2]
      · rw [ht', abs_le]; constructor <;> linarith [hξ.1, hξ.2]
      · rw [htdef]; linarith
  have hξn2 : |ξ - n| ≤ n / 2 := hξn.trans ht2
  -- the error `ε`
  set Lip : ℝ := 2 * C0 * E * σ / n with hLip
  have hLip0 : 0 ≤ Lip := by positivity
  have l1 : |s1 a - σ| ≤ Lip * |t| := by
    have := lip_s1 hs hn2 ht2 (v := n) (by rw [sub_self, abs_zero]; linarith)
    simpa [htdef] using this
  have l2 : |s1 a - s1 ξ| ≤ Lip * |t| :=
    (lip_s1 hs hn2 ht2 hξn2).trans (mul_le_mul_of_nonneg_left hξa hLip0)
  have hDexp : D = σ * ς + s1 ξ * t := by
    have : σ * ς = s n - x := by rw [hςdef]; field_simp
    rw [hDdef]; linarith
  have hnum : s1 a * (t + ς) - D = (s1 a - σ) * ς + (s1 a - s1 ξ) * t := by rw [hDexp]; ring
  have ht0 : 0 < |t| := by linarith
  have hnum_b : |s1 a * (t + ς) - D| ≤ 3 / 2 * Lip * |t| ^ 2 := by
    rw [hnum]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have c1 : |s1 a - σ| * |ς| ≤ Lip * |t| * (3 / 4) :=
      mul_le_mul l1 hς (abs_nonneg _) (by positivity)
    have c2 : |s1 a - s1 ξ| * |t| ≤ Lip * |t| * |t| := mul_le_mul_of_nonneg_right l2 ht0.le
    have c3 : Lip * |t| * (3 / 4) ≤ Lip * |t| ^ 2 / 2 := by
      have : 3 / 4 * |t| ≤ |t| ^ 2 / 2 := by nlinarith only [ht1]
      nlinarith only [mul_le_mul_of_nonneg_left this hLip0]
    nlinarith only [c1, c2, c3]
  have hDp : 0 < |D| := lt_of_lt_of_le (by positivity) hD
  have hτp : 0 < |t + ς| := lt_of_lt_of_le (by positivity) hτ
  have hD0 : D ≠ 0 := abs_pos.mp hDp
  have hτ0 : t + ς ≠ 0 := abs_pos.mp hτp
  have hεdef : s1 a / D - 1 / (t + ς) = (s1 a * (t + ς) - D) / (D * (t + ς)) := by
    field_simp
  have hε : |s1 a / D - 1 / (t + ς)| ≤ Cε / n := by
    rw [hεdef, abs_div, abs_mul]
    calc |s1 a * (t + ς) - D| / (|D| * |t + ς|) ≤ (3 / 2 * Lip * |t| ^ 2) / ((q * |t| * σ) * (|t| / 2)) :=
          div_le_div₀ (by positivity) hnum_b (by positivity) (mul_le_mul hD hτ (by positivity) (abs_nonneg _))
      _ = Cε / n := by rw [hLip, hCε]; field_simp; ring
  have halg := phi2_alg (s2a := s2 a) (s1a := s1 a) (D := D) (τ := t + ς) (ε := s1 a / D - 1 / (t + ς))
    (n := n) (t := t) (Cε := Cε) (q := q) (σ := σ) (C0 := C0) (E := E) hn0 ht1 hqp hσ hC0 hEp hD hτ hs2 hε hCε0
    (by ring)
  unfold phi2
  convert halg using 3

/-- `φ = g - g_lin = log((s(a) - x)²) - log((σ (a - n + ς))²)`. -/
noncomputable def phiF (s : ℝ → ℝ) (x n σ ς a : ℝ) : ℝ :=
  Real.log ((s a - x) ^ 2) - Real.log ((σ * (a - n + ς)) ^ 2)

/-- The cell remainder of `φ`. -/
noncomputable def cellPhi (s : ℝ → ℝ) (x n σ ς k : ℝ) : ℝ :=
  phiF s x n σ ς k - ∫ t in (k - 1 / 2)..(k + 1 / 2), phiF s x n σ ς t

lemma hasDerivAt_logsq {f : ℝ → ℝ} {f1 a : ℝ} (h : HasDerivAt f f1 a) (h0 : f a ≠ 0) :
    HasDerivAt (fun t => Real.log (f t ^ 2)) (2 * f1 / f a) a := by
  have h2 := (h.pow 2).log (pow_ne_zero 2 h0)
  refine h2.congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  norm_num
  ring

lemma hasDerivAt_two_div {f f1 f2 : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f (f1 a) a) (h1 : HasDerivAt f1 (f2 a) a)
    (h0 : f a ≠ 0) :
    HasDerivAt (fun t => 2 * f1 t / f t) (2 * f2 a / f a - 2 * f1 a ^ 2 / f a ^ 2) a := by
  have := (h1.const_mul 2).div h h0
  refine this.congr_deriv ?_
  field_simp

lemma phiF_deriv {s s1 s2 s3 : ℝ → ℝ} {C0 x n σ ς a : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (ha : 1 ≤ a)
    (hσ : σ ≠ 0) (hD : s a - x ≠ 0) (hτ : a - n + ς ≠ 0) :
    HasDerivAt (phiF s x n σ ς) (2 * s1 a / (s a - x) - 2 / (a - n + ς)) a ∧
      HasDerivAt (fun t => 2 * s1 t / (s t - x) - 2 / (t - n + ς)) (phi2 s s1 s2 x n ς a) a := by
  have hd : HasDerivAt (fun t => s t - x) (s1 a) a := (hs.d0 a ha).sub_const x
  have hl : HasDerivAt (fun t => σ * (t - n + ς)) σ a := by
    have := (((hasDerivAt_id a).sub_const n).add_const ς).const_mul σ
    simpa using this
  have hlne : σ * (a - n + ς) ≠ 0 := mul_ne_zero hσ hτ
  refine ⟨?_, ?_⟩
  · have h1 := hasDerivAt_logsq hd hD
    have h2 := hasDerivAt_logsq hl hlne
    refine (h1.sub h2).congr_deriv ?_
    field_simp
  · have h1 := hasDerivAt_two_div (f := fun t => s t - x) (f1 := s1) (f2 := s2) hd (hs.d1 a ha) hD
    have h2 : HasDerivAt (fun t => 2 / (t - n + ς)) (-(2 / (a - n + ς) ^ 2)) a := by
      have := (((hasDerivAt_id a).sub_const n).add_const ς).inv hτ
      have h3 := this.const_mul 2
      refine h3.congr_deriv ?_
      simp only [id]
      field_simp
    have h4 := h1.sub h2
    refine h4.congr_deriv ?_
    unfold phi2
    ring

/-- **One outer cell**: for `2 ≤ m`, `m + 1/2 ≤ n/2`, the cell remainder of `φ` at `n ± m` is at most
`(2 K₁/(n m) + K₂/n²)/12`. -/
theorem cell_phi {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ K1 K2 : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧
    ∀ (s s1 s2 s3 : ℝ → ℝ) (x n : ℝ) (m : ℕ), ScaleHyp s s1 s2 s3 C0 → 3 * C0 + 2 ≤ n → s (n - 1 / 2) ≤ x →
      x ≤ s (n + 1 / 2) → 2 ≤ m → (m : ℝ) + 1 / 2 ≤ n / 2 →
      |cellPhi s x n (s1 n) ((s n - x) / s1 n) (n + m)| ≤ (2 * K1 / (n * m) + K2 / n ^ 2) / 12 ∧
      |cellPhi s x n (s1 n) ((s n - x) / s1 n) (n - m)| ≤ (2 * K1 / (n * m) + K2 / n ^ 2) / 12 := by
  obtain ⟨K1, K2, hK1, hK2, hp⟩ := phi2_pt hC0
  refine ⟨K1, K2, hK1, hK2, ?_⟩
  intro s s1 s2 s3 x n m hs hn hx1 hx2 hm hmn
  have hn2 : 2 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hσ : 0 < s1 n := hs.pos n (by linarith)
  have hς := hs.varsigma_le hn hx1 hx2
  set σ := s1 n
  set ς := (s n - x) / σ
  have hq : 0 < Real.exp (-C0) / 2 := by positivity
  -- generic cell bound at a centre `k` with `|k - n| = m`
  have hcell : ∀ k : ℝ, |k - n| = m → |cellPhi s x n σ ς k| ≤ (2 * K1 / (n * m) + K2 / n ^ 2) / 12 := by
    intro k hk
    have hin : ∀ a ∈ Icc (k - 1 / 2) (k + 1 / 2), (m : ℝ) - 1 / 2 ≤ |a - n| ∧ |a - n| ≤ m + 1 / 2 := by
      intro a ha
      have h2 : |a - k| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [ha.1, ha.2]
      constructor
      · have := abs_sub_abs_le_abs_sub (k - n) (a - n)
        have h3 : |(k - n) - (a - n)| = |a - k| := by
          rw [show (k - n) - (a - n) = -(a - k) by ring, abs_neg]
        linarith
      · have := abs_add_le (k - n) (a - k)
        have h3 : (k - n) + (a - k) = a - n := by ring
        rw [h3] at this
        linarith
    have hne : ∀ a ∈ Icc (k - 1 / 2) (k + 1 / 2), 1 ≤ a ∧ s a - x ≠ 0 ∧ a - n + ς ≠ 0 := by
      intro a ha
      obtain ⟨h1, h2⟩ := hin a ha
      have ha1 : 1 ≤ a := by have := abs_le.mp (h2.trans (by linarith : (m : ℝ) + 1 / 2 ≤ n / 2)); linarith [this.1]
      have hat : 0 < |a - n| := by linarith
      have hD := abs_D_ge hs hn2 hx1 hx2 (by linarith) (h2.trans (by linarith : (m : ℝ) + 1 / 2 ≤ n / 2))
      have hDp : 0 < |s a - x| := lt_of_lt_of_le (by positivity) hD
      refine ⟨ha1, abs_pos.mp hDp, ?_⟩
      have hτ : |a - n| / 2 ≤ |a - n + ς| := by
        have := abs_sub_abs_le_abs_sub (a - n) (-ς)
        rw [abs_neg, sub_neg_eq_add] at this
        linarith
      have : 0 < |a - n + ς| := lt_of_lt_of_le (by positivity) hτ
      exact abs_pos.mp this
    have hB : ∀ a ∈ Icc (k - 1 / 2) (k + 1 / 2), |phi2 s s1 s2 x n ς a| ≤ 2 * K1 / (n * m) + K2 / n ^ 2 := by
      intro a ha
      obtain ⟨h1, h2⟩ := hin a ha
      have := hp s s1 s2 s3 x n a hs hn hx1 hx2 (by linarith) (h2.trans (by linarith))
      refine this.trans ?_
      have hat : 0 < |a - n| := by linarith
      have h3 : K1 / (n * |a - n|) ≤ 2 * K1 / (n * m) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [h1, hmR, hn0, hK1, mul_nonneg hK1 hn0.le]
      linarith
    exact FormalResearch.Asymptotics.midpoint_remainder (f := phiF s x n σ ς)
      (f1 := fun t => 2 * s1 t / (s t - x) - 2 / (t - n + ς)) (f2 := phi2 s s1 s2 x n ς) (c := k)
      (fun a ha => (phiF_deriv hs (hne a ha).1 hσ.ne' (hne a ha).2.1 (hne a ha).2.2).1)
      (fun a ha => (phiF_deriv hs (hne a ha).1 hσ.ne' (hne a ha).2.1 (hne a ha).2.2).2) hB
  exact ⟨hcell _ (by rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]),
    hcell _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)])⟩

lemma harm_le' (L : ℕ) : ∑ m ∈ Finset.Icc 1 L, (1 / (m : ℝ)) ≤ 1 + Real.log L := by
  have := harmonic_le_one_add_log L
  rw [harmonic_eq_sum_Icc] at this
  have h2 : ((∑ i ∈ Finset.Icc 1 L, ((i : ℚ))⁻¹ : ℚ) : ℝ) = ∑ m ∈ Finset.Icc 1 L, (1 / (m : ℝ)) := by
    push_cast; simp
  rw [← h2]; exact_mod_cast this

/-- **Outer cells `2 ≤ m ≤ M`**: the cell remainders of `φ = g - g_lin` sum to `O((1 + log n)/n)`. -/
theorem outer_sum {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (s s1 s2 s3 : ℝ → ℝ) (x : ℝ) (n M : ℕ), ScaleHyp s s1 s2 s3 C0 → 3 * C0 + 2 ≤ (n : ℝ) →
      s ((n : ℝ) - 1 / 2) ≤ x → x ≤ s ((n : ℝ) + 1 / 2) → 2 ≤ M → (M : ℝ) + 1 / 2 ≤ n / 2 →
      |∑ m ∈ Finset.Icc 2 M, (cellPhi s x n (s1 n) ((s n - x) / s1 n) ((n : ℝ) + m) +
          cellPhi s x n (s1 n) ((s n - x) / s1 n) ((n : ℝ) - m))| ≤ K * ((1 + Real.log n) / n) := by
  obtain ⟨K1, K2, hK1, hK2, hc⟩ := cell_phi hC0
  refine ⟨K1 / 3 + K2 / 12, by positivity, ?_⟩
  intro s s1 s2 s3 x n M hs hn hx1 hx2 hM hMn
  have hn0 : (0 : ℝ) < n := by linarith
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  set S := Finset.Icc 2 M with hS
  have hterm : ∀ m ∈ S, |cellPhi s x n (s1 n) ((s n - x) / s1 n) ((n : ℝ) + m) +
      cellPhi s x n (s1 n) ((s n - x) / s1 n) ((n : ℝ) - m)| ≤ (2 * K1 / (n * m) + K2 / n ^ 2) / 6 := by
    intro m hm
    rw [hS, Finset.mem_Icc] at hm
    have hmR : (m : ℝ) ≤ M := by exact_mod_cast hm.2
    obtain ⟨h1, h2⟩ := hc s s1 s2 s3 x n m hs hn hx1 hx2 hm.1 (by linarith)
    have hab := abs_add_le (cellPhi s x n (s1 n) ((s n - x) / s1 n) ((n : ℝ) + m))
      (cellPhi s x n (s1 n) ((s n - x) / s1 n) ((n : ℝ) - m))
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  have hm_pos : ∀ m ∈ S, (0 : ℝ) < m := fun m hm => by
    have : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    exact_mod_cast (by omega : 0 < m)
  have e1 : ∑ m ∈ S, (2 * K1 / (n * m) + K2 / n ^ 2) / 6 =
      K1 / 3 / n * ∑ m ∈ S, 1 / (m : ℝ) + (S.card : ℝ) * (K2 / n ^ 2 / 6) := by
    have : ∀ m ∈ S, (2 * K1 / (n * m) + K2 / n ^ 2) / 6 = K1 / 3 / n * (1 / (m : ℝ)) + K2 / n ^ 2 / 6 := by
      intro m hm
      have := (hm_pos m hm).ne'
      field_simp
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [e1]
  have hLe : (M : ℝ) ≤ n := by linarith
  have hS2 : ∑ m ∈ S, 1 / (m : ℝ) ≤ 1 + Real.log n := by
    have h1 : ∑ m ∈ S, 1 / (m : ℝ) ≤ ∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
        (fun m _ _ => by positivity)
    have h2 := harm_le' M
    have h3 : Real.log M ≤ Real.log n := Real.log_le_log (by linarith) hLe
    linarith
  have hcard : (S.card : ℝ) ≤ n / 2 := by
    have : S.card ≤ M := by rw [hS, Nat.card_Icc]; omega
    have : (S.card : ℝ) ≤ M := by exact_mod_cast this
    linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have t1 : K1 / 3 / n * ∑ m ∈ S, 1 / (m : ℝ) ≤ K1 / 3 / n * (1 + Real.log n) :=
    mul_le_mul_of_nonneg_left hS2 (by positivity)
  have t2 : (S.card : ℝ) * (K2 / n ^ 2 / 6) ≤ n / 2 * (K2 / n ^ 2 / 6) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have t3 : n / 2 * (K2 / n ^ 2 / 6) = K2 / 12 / n := by field_simp; ring
  have t4 : K2 / 12 / n ≤ K2 / 12 * ((1 + Real.log n) / n) := by
    rw [div_eq_mul_one_div (K2 / 12) n, mul_comm (K2 / 12) ((1 + Real.log n) / n)]
    have : 1 / (n : ℝ) ≤ (1 + Real.log n) / n := div_le_div_of_nonneg_right (by linarith) hn0.le
    nlinarith only [this, hK2]
  have t5 : K1 / 3 / n * (1 + Real.log n) = K1 / 3 * ((1 + Real.log n) / n) := by ring
  nlinarith only [t1, t2, t3, t4, t5]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.outer_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outer_sum


end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
