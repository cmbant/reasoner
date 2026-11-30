module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Euler
public import FormalResearch.ModularBootstrap.FiveTerm.UpperPairDrift

/-!
# FIVE-U package E6, step S4: the hole sum of the comb equals the Euler ratio
(Lemma C12 (1), `cts:regII-fl`, TeX lines 1017-1027)

`pair_drift` (`cts:tip-shared` (b1)) turns the sum over the `2M` sites around `x` of `log(1 + w_k/(s_k - x)²)` into the
equispaced sum `∑_{m=1}^{M} [log(1 + W/(m+ς)²) + log(1 + W/(m-ς)²)]`.  `euler_hole` evaluates that sum:

* `equi_sum_eq`: `∑_{m=1}^{M}[…] + log(1 + W/ς²) = log G_M(ς, √W) - log G_M(ς, 0)` for `ς ∉ ℤ`;
* `hole_ratio`: `|log G_M(ς,√W) - log G_M(ς,0) - log((cosh 2π√W - cos 2πς)/(1 - cos 2πς))| ≤ 16 (ς² + W)/M`
  when `(ς² + W)/M ≤ 1/4`;
* `hole_sum_asymp`: the composite with `pair_drift`.

So the hole sum is `log((cosh(2π√W) - cos(2πς))/(1 - cos(2πς)))` up to `16(ς²+W)/M` and the `pair_drift` error:
this is where `cosh(2πη_II) - cos(2πu')` of `cts:regII-2side` (the factor `1 - cos(2πς)` of the zeros is carried by the
continuum part) comes from.  Class: proved.
-/

@[expose] public section

open Filter Topology Finset
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6

lemma ne_int_of_cos {ς : ℝ} (h : Real.cos (2 * π * ς) ≠ 1) (m : ℤ) : ς ≠ m := by
  intro h0
  apply h
  rw [h0, show 2 * π * (m : ℝ) = (m : ℝ) * (2 * π) by ring]
  exact Real.cos_int_mul_two_pi m

lemma holeG_factors_pos {ς : ℝ} (h : Real.cos (2 * π * ς) ≠ 1) (M : ℕ) (s : ℝ) :
    0 < ς ^ 2 + s ^ 2 ∧ ∀ m ∈ range M, 0 < (((m : ℝ) + 1) - ς) ^ 2 + s ^ 2 ∧
      0 < (((m : ℝ) + 1) + ς) ^ 2 + s ^ 2 := by
  refine ⟨?_, fun m _ => ⟨?_, ?_⟩⟩
  · have : ς ≠ 0 := by simpa using ne_int_of_cos h 0
    positivity
  · have : ((m : ℝ) + 1) - ς ≠ 0 := by
      intro h0
      exact ne_int_of_cos h ((m : ℤ) + 1) (by push_cast; linarith)
    positivity
  · have : ((m : ℝ) + 1) + ς ≠ 0 := by
      intro h0
      exact ne_int_of_cos h (-((m : ℤ) + 1)) (by push_cast; linarith)
    positivity

lemma log_holeG {ς : ℝ} (h : Real.cos (2 * π * ς) ≠ 1) (M : ℕ) (s : ℝ) :
    Real.log (holeG M ς s) = Real.log (ς ^ 2 + s ^ 2) +
      ∑ m ∈ range M, (Real.log ((((m : ℝ) + 1) - ς) ^ 2 + s ^ 2) + Real.log ((((m : ℝ) + 1) + ς) ^ 2 + s ^ 2)) := by
  obtain ⟨h0, hm⟩ := holeG_factors_pos h M s
  unfold holeG
  rw [Real.log_mul h0.ne' (Finset.prod_ne_zero_iff.mpr fun m hm' =>
    (mul_pos (hm m hm').1 (hm m hm').2).ne'), Real.log_prod (fun m hm' => (mul_pos (hm m hm').1 (hm m hm').2).ne')]
  congr 1
  refine Finset.sum_congr rfl fun m hm' => ?_
  rw [Real.log_mul (hm m hm').1.ne' (hm m hm').2.ne']

/-- The equispaced hole sum is the log of the ratio `G_M(ς, √W)/G_M(ς, 0)`. -/
theorem equi_sum_eq {ς W : ℝ} (hW : 0 ≤ W) (h : Real.cos (2 * π * ς) ≠ 1) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (Real.log (1 + W / ((m : ℝ) + ς) ^ 2) + Real.log (1 + W / ((m : ℝ) - ς) ^ 2)) +
        Real.log (1 + W / ς ^ 2) =
      Real.log (holeG M ς (Real.sqrt W)) - Real.log (holeG M ς 0) := by
  have hs : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW
  rw [log_holeG h M, log_holeG h M]
  obtain ⟨h0, hm⟩ := holeG_factors_pos h M 0
  have hς : ς ≠ 0 := by simpa using ne_int_of_cos h 0
  have e0 : Real.log (1 + W / ς ^ 2) = Real.log (ς ^ 2 + Real.sqrt W ^ 2) - Real.log (ς ^ 2 + 0 ^ 2) := by
    rw [hs, ← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp; ring
  have hIcc : ∑ m ∈ Finset.Icc 1 M, (Real.log (1 + W / ((m : ℝ) + ς) ^ 2) + Real.log (1 + W / ((m : ℝ) - ς) ^ 2)) =
      ∑ m ∈ range M, (Real.log (1 + W / (((m : ℝ) + 1) + ς) ^ 2) + Real.log (1 + W / (((m : ℝ) + 1) - ς) ^ 2)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by simp) fun m _ => ?_
    push_cast; ring_nf
  rw [hIcc, e0]
  have key : ∀ m ∈ range M,
      Real.log (1 + W / (((m : ℝ) + 1) + ς) ^ 2) + Real.log (1 + W / (((m : ℝ) + 1) - ς) ^ 2) =
        (Real.log ((((m : ℝ) + 1) - ς) ^ 2 + Real.sqrt W ^ 2) + Real.log ((((m : ℝ) + 1) + ς) ^ 2 + Real.sqrt W ^ 2)) -
        (Real.log ((((m : ℝ) + 1) - ς) ^ 2 + 0 ^ 2) + Real.log ((((m : ℝ) + 1) + ς) ^ 2 + 0 ^ 2)) := by
    intro m hmm
    obtain ⟨p1, p2⟩ := hm m hmm
    rw [hs]
    have q1 : 0 < (((m : ℝ) + 1) - ς) ^ 2 + 0 ^ 2 := p1
    have q2 : 0 < (((m : ℝ) + 1) + ς) ^ 2 + 0 ^ 2 := p2
    have n1 : (((m : ℝ) + 1) - ς) ^ 2 + 0 ^ 2 = (((m : ℝ) + 1) - ς) ^ 2 := by ring
    have n2 : (((m : ℝ) + 1) + ς) ^ 2 + 0 ^ 2 = (((m : ℝ) + 1) + ς) ^ 2 := by ring
    rw [n1] at q1
    rw [n2] at q2
    rw [n1, n2]
    have u1 : 0 < (((m : ℝ) + 1) - ς) ^ 2 + W := by have := sq_nonneg (((m : ℝ) + 1) - ς); linarith
    have u2 : 0 < (((m : ℝ) + 1) + ς) ^ 2 + W := by have := sq_nonneg (((m : ℝ) + 1) + ς); linarith
    have a1 : Real.log (1 + W / (((m : ℝ) + 1) + ς) ^ 2) =
        Real.log ((((m : ℝ) + 1) + ς) ^ 2 + W) - Real.log ((((m : ℝ) + 1) + ς) ^ 2) := by
      rw [← Real.log_div u2.ne' q2.ne']; congr 1; rw [add_div, div_self q2.ne']
    have a2 : Real.log (1 + W / (((m : ℝ) + 1) - ς) ^ 2) =
        Real.log ((((m : ℝ) + 1) - ς) ^ 2 + W) - Real.log ((((m : ℝ) + 1) - ς) ^ 2) := by
      rw [← Real.log_div u1.ne' q1.ne']; congr 1; rw [add_div, div_self q1.ne']
    rw [a1, a2]; ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib]
  ring

lemma holeG_pos {ς : ℝ} (h : Real.cos (2 * π * ς) ≠ 1) (M : ℕ) (s : ℝ) : 0 < holeG M ς s := by
  obtain ⟨h0, hm⟩ := holeG_factors_pos h M s
  unfold holeG
  exact mul_pos h0 (Finset.prod_pos fun m hm' => mul_pos (hm m hm').1 (hm m hm').2)

/-- `e^u ≤ 1/(1-u)` and the resulting `E/(2-E) ≤ 1/(1-2u) ≤ 1+4u` for `0 ≤ u ≤ 1/4`. -/
lemma exp_ratio_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    Real.exp u < 2 ∧ Real.exp u / (2 - Real.exp u) ≤ 1 + 4 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by have := Real.add_one_le_exp (-u); linarith
  have hE : Real.exp u * (1 - u) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
    rw [← Real.exp_add] at this
    simpa using this
  have hE2 : Real.exp u ≤ 4 / 3 := by
    by_contra hc
    push Not at hc
    nlinarith only [hE, hc, hu1, hu0]
  refine ⟨by linarith, ?_⟩
  have h2E : 0 < 2 - Real.exp u := by linarith
  rw [div_le_iff₀ h2E]
  nlinarith only [hE, hu0, hu1, Real.exp_pos u]

/-- **The Euler ratio of the hole**: `G_M(ς, √W)/G_M(ς, 0)` is `(cosh 2π√W - cos 2πς)/(1 - cos 2πς)` up to the factor
`e^{±8(ς²+W)/M}` (so `|log G_s - log G_0 - log R| ≤ 8 (ς²+W)/M`). -/
theorem hole_ratio {ς W : ℝ} (hW : 0 ≤ W) (h : Real.cos (2 * π * ς) ≠ 1) (M : ℕ) (hM : 1 ≤ M)
    (hu : (ς ^ 2 + W) / M ≤ 1 / 4) :
    |Real.log (holeG M ς (Real.sqrt W)) - Real.log (holeG M ς 0) -
        Real.log ((Real.cosh (2 * π * Real.sqrt W) - Real.cos (2 * π * ς)) / (1 - Real.cos (2 * π * ς)))| ≤
      8 * ((ς ^ 2 + W) / M) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set u : ℝ := (ς ^ 2 + W) / M with hu_def
  have hu0 : 0 ≤ u := by positivity
  set u0 : ℝ := (ς ^ 2 + 0 ^ 2) / M with hu0_def
  have hu00 : 0 ≤ u0 := by positivity
  have hu0u : u0 ≤ u := by
    rw [hu0_def, hu_def]; exact div_le_div_of_nonneg_right (by nlinarith only [hW]) hMr.le
  obtain ⟨hEs, hrat⟩ := exp_ratio_le hu0 hu
  have hE0lt : Real.exp u0 < 2 := lt_of_le_of_lt (Real.exp_le_exp.mpr hu0u) hEs
  have hs : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW
  have ⟨a1, a2⟩ := euler_hole ς (Real.sqrt W) M hM (by rw [hs]; exact hEs)
  have ⟨b1, b2⟩ := euler_hole ς 0 M hM hE0lt
  rw [hs] at a1 a2
  set E := Real.exp u with hE
  set E0 := Real.exp u0 with hE0
  have hE1 : 1 ≤ E := Real.one_le_exp hu0
  have hE01 : 1 ≤ E0 := Real.one_le_exp hu00
  have hE0E : E0 ≤ E := Real.exp_le_exp.mpr hu0u
  have h2E : 0 < 2 - E := by linarith
  have h2E0 : 0 < 2 - E0 := by linarith
  have hD := holeD_pos M
  have hGs := holeG_pos h M (Real.sqrt W)
  have hG0 := holeG_pos h M 0
  have hcos1 : Real.cos (2 * π * ς) < 1 := lt_of_le_of_ne (Real.cos_le_one _) h
  have hA0 : 0 < (Real.cosh (2 * π * 0) - Real.cos (2 * π * ς)) / 2 := by
    rw [mul_zero, Real.cosh_zero]; linarith
  have hAs : 0 < (Real.cosh (2 * π * Real.sqrt W) - Real.cos (2 * π * ς)) / 2 := by
    have := Real.one_le_cosh (2 * π * Real.sqrt W); linarith
  set As := (Real.cosh (2 * π * Real.sqrt W) - Real.cos (2 * π * ς)) / 2 with hAsdef
  set A0 := (Real.cosh (2 * π * 0) - Real.cos (2 * π * ς)) / 2 with hA0def
  have hA0e : A0 = (1 - Real.cos (2 * π * ς)) / 2 := by rw [hA0def, mul_zero, Real.cosh_zero]
  set R := (Real.cosh (2 * π * Real.sqrt W) - Real.cos (2 * π * ς)) / (1 - Real.cos (2 * π * ς)) with hR
  have hRe : R = As / A0 := by
    rw [hR, hAsdef, hA0e]; field_simp
  have hR0 : 0 < R := by rw [hRe]; positivity
  set q : ℝ := (E / (2 - E)) ^ 2 with hq
  have hq0 : 0 < q := by positivity
  set Gs := holeG M ς (Real.sqrt W) with hGsdef
  set G0 := holeG M ς 0 with hG0def
  have hpi : 0 < π ^ 2 := by positivity
  set Xs := π ^ 2 * Gs / holeD M with hXs
  set X0 := π ^ 2 * G0 / holeD M with hX0
  have hXs0 : 0 < Xs := by positivity
  have hX00 : 0 < X0 := by positivity
  have hE2 : E0 ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by linarith) hE0E 2
  have upX : Xs ≤ R * q * X0 := by
    have hX0' : A0 / E ^ 2 ≤ X0 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [b1, hE2, hX00]
    calc Xs ≤ As / (2 - E) ^ 2 := a2
      _ = R * q * (A0 / E ^ 2) := by rw [hRe, hq]; field_simp
      _ ≤ R * q * X0 := mul_le_mul_of_nonneg_left hX0' (by positivity)
  have loX : R * X0 ≤ q * Xs := by
    have hX0' : X0 ≤ A0 / (2 - E) ^ 2 := by
      refine b2.trans ?_
      apply div_le_div_of_nonneg_left hA0.le (by positivity)
      exact pow_le_pow_left₀ h2E.le (by linarith) 2
    have hXs' : As / E ^ 2 ≤ Xs := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [a1, hXs0]
    calc R * X0 ≤ R * (A0 / (2 - E) ^ 2) := mul_le_mul_of_nonneg_left hX0' hR0.le
      _ = q * (As / E ^ 2) := by rw [hRe, hq]; field_simp
      _ ≤ q * Xs := mul_le_mul_of_nonneg_left hXs' hq0.le
  have hκ : 0 < π ^ 2 / holeD M := by positivity
  have hXs_eq : Xs = (π ^ 2 / holeD M) * Gs := by rw [hXs]; ring
  have hX0_eq : X0 = (π ^ 2 / holeD M) * G0 := by rw [hX0]; ring
  have upG : Gs ≤ R * q * G0 := by
    rw [hXs_eq, hX0_eq] at upX
    nlinarith only [upX, hκ]
  have loG : R * G0 ≤ q * Gs := by
    rw [hXs_eq, hX0_eq] at loX
    nlinarith only [loX, hκ]
  have hlq : Real.log q ≤ 8 * u := by
    have h1 : Real.log (E / (2 - E)) ≤ 4 * u := by
      have := Real.log_le_sub_one_of_pos (show 0 < E / (2 - E) by positivity)
      linarith
    rw [hq, Real.log_pow]; push_cast; linarith
  have hlq0 : 0 ≤ Real.log q := by
    apply Real.log_nonneg
    have : 1 ≤ E / (2 - E) := by rw [le_div_iff₀ h2E]; linarith
    rw [hq]; nlinarith only [this]
  have u1 := Real.log_le_log hGs upG
  have l1 := Real.log_le_log (mul_pos hR0 hG0) loG
  rw [Real.log_mul (mul_pos hR0 hq0).ne' hG0.ne', Real.log_mul hR0.ne' hq0.ne'] at u1
  rw [Real.log_mul hR0.ne' hG0.ne', Real.log_mul hq0.ne' hGs.ne'] at l1
  rw [abs_le]
  constructor <;> linarith

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.hole_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hole_ratio

/-- **The hole sum of the comb** (`cts:regII-2side`, hole step): for a scale `s` and weight `w` as in `pair_drift`
(`ScaleHyp`, `WeightHyp`), a point `x` in cell `n` and `1 ≤ M ≤ n/2`, with `ς = (s_n - x)/s'_n`, `W = w_n/s'_n²`,
`∑_{m=1}^{M}[log(1 + w_{n+m}(1+θ_{n+m})/(s_{n+m}-x)²) + log(1 + w_{n-m}(1+θ_{n-m})/(s_{n-m}-x)²)] + log(1 + W/ς²)`
equals `log((cosh(2π√W) - cos(2πς))/(1 - cos(2πς)))` up to the `pair_drift` error and `8(ς²+W)/M`
(for `ς ∉ ℤ` and `(ς² + W)/M ≤ 1/4`). -/
theorem hole_sum_asymp {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 1 ≤ c0) :
    ∃ C n1 : ℝ, 0 ≤ C ∧ ∀ (s s1 s2 s3 w w1 w2 θ : ℝ → ℝ), ScaleHyp s s1 s2 s3 C0 → WeightHyp w w1 w2 C0 →
      ∀ (n M : ℕ) (x Wb : ℝ), n1 ≤ (n : ℝ) → 1 ≤ M → 2 * (M : ℝ) ≤ n →
        s ((n : ℝ) - 1 / 2) ≤ x → x ≤ s ((n : ℝ) + 1 / 2) → w n / (s1 n) ^ 2 ≤ Wb → Wb ≤ c0 →
        (∀ m ∈ Finset.Icc 1 M, 0 ≤ 1 + θ ((n : ℝ) + m) ∧ 0 ≤ 1 + θ ((n : ℝ) - m)) →
        Real.cos (2 * π * ((s n - x) / s1 n)) ≠ 1 →
        (((s n - x) / s1 n) ^ 2 + w n / s1 n ^ 2) / M ≤ 1 / 4 →
        |∑ m ∈ Finset.Icc 1 M,
            (Real.log (1 + w ((n : ℝ) + m) * (1 + θ ((n : ℝ) + m)) / (s ((n : ℝ) + m) - x) ^ 2) +
              Real.log (1 + w ((n : ℝ) - m) * (1 + θ ((n : ℝ) - m)) / (s ((n : ℝ) - m) - x) ^ 2)) +
          Real.log (1 + (w n / s1 n ^ 2) / ((s n - x) / s1 n) ^ 2) -
          Real.log ((Real.cosh (2 * π * Real.sqrt (w n / s1 n ^ 2)) - Real.cos (2 * π * ((s n - x) / s1 n))) /
            (1 - Real.cos (2 * π * ((s n - x) / s1 n))))| ≤
          C * Wb / n + C * ∑ m ∈ Finset.Icc 1 M,
            (w ((n : ℝ) + m) * |θ ((n : ℝ) + m)| + w ((n : ℝ) - m) * |θ ((n : ℝ) - m)|) /
              (s1 n ^ 2 * (m : ℝ) ^ 2) +
          8 * ((((s n - x) / s1 n) ^ 2 + w n / s1 n ^ 2) / M) := by
  obtain ⟨C, n1, hC, hP⟩ := pair_drift hC0 hc0
  refine ⟨C, n1, hC, ?_⟩
  intro s s1 s2 s3 w w1 w2 θ hs hw n M x Wb hn hM hMn hx1 hx2 hWb hWbc hθ hcos hu
  have hn1 : (1 : ℝ) ≤ n := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hW : 0 ≤ w n / s1 n ^ 2 := div_nonneg (hw.pos n hn1).le (sq_nonneg _)
  have hpd := hP s s1 s2 s3 w w1 w2 θ hs hw n M x Wb hn hM hMn hx1 hx2 hWb hWbc hθ
  have heq := equi_sum_eq hW hcos M
  have hr := hole_ratio hW hcos M hM hu
  set ς := (s n - x) / s1 n with hς
  set W := w n / s1 n ^ 2 with hWdef
  set S1 := ∑ m ∈ Finset.Icc 1 M,
      (Real.log (1 + w ((n : ℝ) + m) * (1 + θ ((n : ℝ) + m)) / (s ((n : ℝ) + m) - x) ^ 2) +
        Real.log (1 + w ((n : ℝ) - m) * (1 + θ ((n : ℝ) - m)) / (s ((n : ℝ) - m) - x) ^ 2)) with hS1
  set S2 := ∑ m ∈ Finset.Icc 1 M, (Real.log (1 + W / ((m : ℝ) + ς) ^ 2) + Real.log (1 + W / ((m : ℝ) - ς) ^ 2)) with hS2
  have h1 : |S1 - S2| ≤ C * Wb / n + C * ∑ m ∈ Finset.Icc 1 M,
      (w ((n : ℝ) + m) * |θ ((n : ℝ) + m)| + w ((n : ℝ) - m) * |θ ((n : ℝ) - m)|) / (s1 n ^ 2 * (m : ℝ) ^ 2) := hpd
  rw [abs_le] at h1 hr ⊢
  constructor <;> linarith [h1.1, h1.2, hr.1, hr.2, heq]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.hole_sum_asymp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hole_sum_asymp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
