module

public import FormalResearch.ModularBootstrap.Integrality.MidpointGrid

/-!
# Fejér-type sums and the de la Vallée-Poussin kernel (tool for `int:cheb`)

`CFT/modular_bootstrap/paper/integrality.tex`, proof of Lemma INT-M (`int:cheb`), "Filtered right
inverse".  For `q ≥ 1` let `T_q(x) = ∑_{k<q} cos((k-(q-1)/2) x)` (so `T_q = sin(qx/2)/sin(x/2)`)
and `𝓕_q = T_q²/q` the Fejér kernel.  This file proves the algebra of these sums:

* `(∑ w_k cos(a_k x))²` and `(∑ w_k sin(a_k x))²` as double cosine sums (`sum_cos_sq`, `sum_sin_sq`),
  hence `∫_0^{2π} T_q² = 2π q`, `∫ T_q'² = 2π ∑ a_k²`, `∫ T_q''² = 2π ∑ a_k⁴`;
* the Fejér expansion `∑_{k,l<q} cos((k-l)x) = 2∑_{d<q}(q-d)cos(dx) - q`;
* the kernel `V_L = 2𝓕_{2L} - 𝓕_L` has the cosine expansion `V_L(x) = 2∑_{d<2L} χ_d cos(dx) - 1`
  with the filter `χ_d = min(1, (2L-d)/L)` (`vK_eq_fejer`).

**Proved.**
-/

@[expose] public section

open Real Finset

namespace FormalResearch.ModularBootstrap.Integrality

/-- The centred frequency `a_k = k - (q-1)/2`. -/
noncomputable def cfreq (q k : ℕ) : ℝ := (k : ℝ) - ((q : ℝ) - 1) / 2

lemma cfreq_sub (q k l : ℕ) : cfreq q k - cfreq q l = (k : ℝ) - l := by
  unfold cfreq; ring

lemma cfreq_add_reflect {q : ℕ} (k l : ℕ) (hl : l < q) :
    cfreq q k + cfreq q (q - 1 - l) = (k : ℝ) - l := by
  unfold cfreq
  have : ((q - 1 - l : ℕ) : ℝ) = (q : ℝ) - 1 - l := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [this]; ring

lemma cfreq_reflect {q : ℕ} (k : ℕ) (hk : k < q) : cfreq q (q - 1 - k) = - cfreq q k := by
  unfold cfreq
  have : ((q - 1 - k : ℕ) : ℝ) = (q : ℝ) - 1 - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [this]; ring

/-- Square of an even-weighted centred cosine sum. -/
lemma sum_cos_sq (q : ℕ) (w : ℕ → ℝ) (hw : ∀ k < q, w (q - 1 - k) = w k) (x : ℝ) :
    (∑ k ∈ range q, w k * cos (cfreq q k * x)) ^ 2 =
      ∑ k ∈ range q, ∑ l ∈ range q, w k * w l * cos (((k : ℝ) - l) * x) := by
  rw [sq, sum_mul_sum]
  have h1 : ∀ k l : ℕ, w k * cos (cfreq q k * x) * (w l * cos (cfreq q l * x)) =
      w k * w l * (cos (((k : ℝ) - l) * x) + cos ((cfreq q k + cfreq q l) * x)) / 2 := by
    intro k l
    have := two_mul_cos_mul_cos (cfreq q k * x) (cfreq q l * x)
    rw [← sub_mul, ← add_mul, cfreq_sub] at this
    rw [mul_div_assoc, ← this]; ring
  have hsplit : ∑ k ∈ range q, ∑ l ∈ range q, w k * cos (cfreq q k * x) * (w l * cos (cfreq q l * x)) =
      (∑ k ∈ range q, ∑ l ∈ range q, w k * w l * cos (((k : ℝ) - l) * x) +
        ∑ k ∈ range q, ∑ l ∈ range q, w k * w l * cos ((cfreq q k + cfreq q l) * x)) / 2 := by
    simp_rw [h1, mul_add, ← sum_add_distrib, ← sum_div]
  have hrefl : ∑ k ∈ range q, ∑ l ∈ range q, w k * w l * cos ((cfreq q k + cfreq q l) * x) =
      ∑ k ∈ range q, ∑ l ∈ range q, w k * w l * cos (((k : ℝ) - l) * x) := by
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_range_reflect (fun l => w k * w l * cos ((cfreq q k + cfreq q l) * x)) q]
    refine sum_congr rfl fun l hl => ?_
    have hl' := mem_range.1 hl
    rw [hw l hl', cfreq_add_reflect k l hl']
  rw [hsplit, hrefl]; ring

/-- Square of an odd-weighted centred sine sum. -/
lemma sum_sin_sq (q : ℕ) (w : ℕ → ℝ) (hw : ∀ k < q, w (q - 1 - k) = - w k) (x : ℝ) :
    (∑ k ∈ range q, w k * sin (cfreq q k * x)) ^ 2 =
      ∑ k ∈ range q, ∑ l ∈ range q, w k * w l * cos (((k : ℝ) - l) * x) := by
  rw [sq, sum_mul_sum]
  have h1 : ∀ k l : ℕ, w k * sin (cfreq q k * x) * (w l * sin (cfreq q l * x)) =
      w k * w l * (cos (((k : ℝ) - l) * x) - cos ((cfreq q k + cfreq q l) * x)) / 2 := by
    intro k l
    have := two_mul_sin_mul_sin (cfreq q k * x) (cfreq q l * x)
    rw [← sub_mul, ← add_mul, cfreq_sub] at this
    rw [mul_div_assoc, ← this]; ring
  have hsplit : ∑ k ∈ range q, ∑ l ∈ range q, w k * sin (cfreq q k * x) * (w l * sin (cfreq q l * x)) =
      (∑ k ∈ range q, ∑ l ∈ range q, w k * w l * cos (((k : ℝ) - l) * x) -
        ∑ k ∈ range q, ∑ l ∈ range q, w k * w l * cos ((cfreq q k + cfreq q l) * x)) / 2 := by
    simp_rw [h1, mul_sub, ← sum_sub_distrib, ← sum_div]
  have hrefl : ∑ k ∈ range q, ∑ l ∈ range q, w k * w l * cos ((cfreq q k + cfreq q l) * x) =
      -∑ k ∈ range q, ∑ l ∈ range q, w k * w l * cos (((k : ℝ) - l) * x) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_neg_distrib,
      ← sum_range_reflect (fun l => w k * w l * cos ((cfreq q k + cfreq q l) * x)) q]
    refine sum_congr rfl fun l hl => ?_
    have hl' := mem_range.1 hl
    rw [hw l hl', cfreq_add_reflect k l hl']; ring
  rw [hsplit, hrefl]; ring

/-- `∫_0^{2π} cos(zx) dx = 0` for a nonzero integer frequency. -/
lemma integral_cos_int_two_pi {z : ℤ} (hz : z ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * π), cos ((z : ℝ) * x) = 0 := by
  have hz' : (z : ℝ) ≠ 0 := by exact_mod_cast hz
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hz', integral_cos]
  have : (z : ℝ) * (2 * π) = ((2 * z : ℤ) : ℝ) * π := by push_cast; ring
  rw [mul_zero, this, sin_int_mul_pi]; simp

/-- `∫_0^{2π} ∑_{k,l} w_k w_l cos((k-l)x) dx = 2π ∑_k w_k²`. -/
lemma integral_double_cos (q : ℕ) (w : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), ∑ k ∈ range q, ∑ l ∈ range q, w k * w l * cos (((k : ℝ) - l) * x) =
      2 * π * ∑ k ∈ range q, w k ^ 2 := by
  have hint : ∀ k l : ℕ, IntervalIntegrable (fun x : ℝ => w k * w l * cos (((k : ℝ) - l) * x))
      MeasureTheory.volume 0 (2 * π) := fun k l =>
    (by fun_prop : Continuous fun x : ℝ => w k * w l * cos (((k : ℝ) - l) * x)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum]
  · rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [intervalIntegral.integral_finsetSum (fun l _ => hint k l)]
    have : ∀ l ∈ range q, ∫ x in (0 : ℝ)..(2 * π), w k * w l * cos (((k : ℝ) - l) * x) =
        if l = k then 2 * π * w k ^ 2 else 0 := by
      intro l _
      rw [intervalIntegral.integral_const_mul]
      by_cases hlk : l = k
      · subst hlk; simp; ring
      · have hz : (((k : ℤ) - l : ℤ)) ≠ 0 := by omega
        have := integral_cos_int_two_pi hz
        push_cast at this
        rw [this]; simp [hlk]
    rw [sum_congr rfl this]
    simp [hk]
  · intro k _
    exact (continuous_finsetSum _ fun l _ => by fun_prop).intervalIntegrable _ _

/-- The centred cosine sum `T_q(x) = ∑_{k<q} cos(a_k x)`. -/
noncomputable def tS (q : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range q, cos (cfreq q k * x)

/-- `T_q' = - tS1`: `tS1 q x = ∑ a_k sin(a_k x)`. -/
noncomputable def tS1 (q : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range q, cfreq q k * sin (cfreq q k * x)

/-- `T_q'' = - tS2`: `tS2 q x = ∑ a_k² cos(a_k x)`. -/
noncomputable def tS2 (q : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range q, cfreq q k ^ 2 * cos (cfreq q k * x)

lemma tS_sq (q : ℕ) (x : ℝ) :
    tS q x ^ 2 = ∑ k ∈ range q, ∑ l ∈ range q, cos (((k : ℝ) - l) * x) := by
  have := sum_cos_sq q (fun _ => 1) (fun _ _ => rfl) x
  simpa [tS] using this

lemma tS1_sq (q : ℕ) (x : ℝ) :
    tS1 q x ^ 2 = ∑ k ∈ range q, ∑ l ∈ range q,
      cfreq q k * cfreq q l * cos (((k : ℝ) - l) * x) := by
  have := sum_sin_sq q (fun k => cfreq q k) (fun k hk => cfreq_reflect k hk) x
  simpa [tS1] using this

lemma tS2_sq (q : ℕ) (x : ℝ) :
    tS2 q x ^ 2 = ∑ k ∈ range q, ∑ l ∈ range q,
      cfreq q k ^ 2 * cfreq q l ^ 2 * cos (((k : ℝ) - l) * x) := by
  have := sum_cos_sq q (fun k => cfreq q k ^ 2) (fun k hk => by rw [cfreq_reflect k hk]; ring) x
  simpa [tS2] using this

lemma integral_tS_sq (q : ℕ) : ∫ x in (0 : ℝ)..(2 * π), tS q x ^ 2 = 2 * π * q := by
  simp_rw [tS_sq]
  have := integral_double_cos q (fun _ => 1)
  simpa using this

lemma integral_tS1_sq (q : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), tS1 q x ^ 2 = 2 * π * ∑ k ∈ range q, cfreq q k ^ 2 := by
  simp_rw [tS1_sq]
  exact integral_double_cos q (fun k => cfreq q k)

lemma integral_tS2_sq (q : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), tS2 q x ^ 2 = 2 * π * ∑ k ∈ range q, cfreq q k ^ 4 := by
  simp_rw [tS2_sq]
  have := integral_double_cos q (fun k => cfreq q k ^ 2)
  simpa [← pow_mul] using this

/-- The sum of squares of the centred frequencies: `∑ a_k² = q(q²-1)/12`. -/
lemma sum_cfreq_sq (q : ℕ) : ∑ k ∈ range q, cfreq q k ^ 2 = q * ((q : ℝ) ^ 2 - 1) / 12 := by
  have hsq : ∀ n : ℕ, ∑ k ∈ range n, (k : ℝ) ^ 2 = (n - 1) * n * (2 * n - 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have hid : ∀ n : ℕ, ∑ k ∈ range n, (k : ℝ) = n * (n - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have : ∀ k : ℕ, cfreq q k ^ 2 = (k : ℝ) ^ 2 - ((q : ℝ) - 1) * k + ((q : ℝ) - 1) ^ 2 / 4 := by
    intro k; unfold cfreq; ring
  simp_rw [this]
  rw [sum_add_distrib, sum_sub_distrib, hsq, ← mul_sum, hid]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

lemma cfreq_sq_le {q : ℕ} {k : ℕ} (hk : k < q) : cfreq q k ^ 2 ≤ (q : ℝ) ^ 2 / 4 := by
  unfold cfreq
  have h1 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : (k : ℝ) + 1 ≤ q := by exact_mod_cast hk
  nlinarith only [h1, h2]

/-- The double cosine sum `∑_{k,l<q} cos((k-l)x) = q 𝓕_q(x)`. -/
noncomputable def fejerSum (q : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range q, ∑ l ∈ range q, cos (((k : ℝ) - l) * x)

lemma sum_cos_reflect_succ (q : ℕ) (x : ℝ) :
    ∑ k ∈ range q, cos (((q : ℝ) - k) * x) + 1 = ∑ d ∈ range (q + 1), cos ((d : ℝ) * x) := by
  rw [sum_range_succ' (fun d : ℕ => cos ((d : ℝ) * x)), ← sum_range_reflect
    (fun d : ℕ => cos (((d + 1 : ℕ) : ℝ) * x)) q]
  simp only [Nat.cast_zero, zero_mul, cos_zero]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  have : ((q - 1 - k + 1 : ℕ) : ℝ) = (q : ℝ) - k := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]

/-- Fejér expansion: `∑_{k,l<q} cos((k-l)x) = 2∑_{d<q}(q-d)cos(dx) - q`. -/
lemma fejerSum_eq (q : ℕ) (x : ℝ) :
    fejerSum q x = 2 * ∑ d ∈ range q, ((q : ℝ) - d) * cos ((d : ℝ) * x) - q := by
  induction q with
  | zero => simp [fejerSum]
  | succ q ih =>
    have e1 : fejerSum (q + 1) x = fejerSum q x + ∑ k ∈ range q, cos (((k : ℝ) - q) * x) +
        ∑ l ∈ range q, cos (((q : ℝ) - l) * x) + 1 := by
      unfold fejerSum
      rw [sum_range_succ]
      simp_rw [sum_range_succ]
      rw [sum_add_distrib]
      simp
      ring
    have e2 : ∑ k ∈ range q, cos (((k : ℝ) - q) * x) = ∑ k ∈ range q, cos (((q : ℝ) - k) * x) := by
      refine sum_congr rfl fun k _ => ?_
      rw [← cos_neg]; congr 1; ring
    have e3 := sum_cos_reflect_succ q x
    have e4 : ∑ d ∈ range (q + 1), ((q + 1 : ℕ) - (d : ℝ)) * cos ((d : ℝ) * x) =
        ∑ d ∈ range q, ((q : ℝ) - d) * cos ((d : ℝ) * x) + ∑ d ∈ range (q + 1), cos ((d : ℝ) * x) := by
      rw [sum_range_succ (fun d : ℕ => ((q + 1 : ℕ) - (d : ℝ)) * cos ((d : ℝ) * x)),
        sum_range_succ (fun d : ℕ => cos ((d : ℝ) * x))]
      have : ∀ d ∈ range q, ((q + 1 : ℕ) - (d : ℝ)) * cos ((d : ℝ) * x) =
          ((q : ℝ) - d) * cos ((d : ℝ) * x) + cos ((d : ℝ) * x) := by
        intro d _; push_cast; ring
      rw [sum_congr rfl this, sum_add_distrib]
      push_cast; ring
    rw [e1, e2, ih, e4]
    have : ∑ l ∈ range q, cos (((q : ℝ) - l) * x) = ∑ d ∈ range (q + 1), cos ((d : ℝ) * x) - 1 := by
      linarith
    rw [this]
    push_cast
    ring

/-- The filter `χ_d = min(1, (2L-d)/L)` of the de la Vallée-Poussin kernel. -/
noncomputable def chiF (L d : ℕ) : ℝ := min 1 ((2 * (L : ℝ) - d) / L)

/-- The de la Vallée-Poussin kernel `V_L = 2𝓕_{2L} - 𝓕_L` in its cosine expansion. -/
noncomputable def vK (L : ℕ) (x : ℝ) : ℝ :=
  2 * ∑ d ∈ range (2 * L), chiF L d * cos ((d : ℝ) * x) - 1

/-- `V_L = 2𝓕_{2L} - 𝓕_L = (T_{2L}² - T_L²)/L`. -/
lemma vK_eq_tS (L : ℕ) (hL : 1 ≤ L) (x : ℝ) :
    vK L x = (tS (2 * L) x ^ 2 - tS L x ^ 2) / L := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 := fejerSum_eq (2 * L) x
  have h2 := fejerSum_eq L x
  have e1 : tS (2 * L) x ^ 2 = fejerSum (2 * L) x := tS_sq _ _
  have e2 : tS L x ^ 2 = fejerSum L x := tS_sq _ _
  rw [e1, e2, h1, h2]
  have hext : ∑ d ∈ range L, ((L : ℝ) - d) * cos ((d : ℝ) * x) =
      ∑ d ∈ range (2 * L), if d < L then ((L : ℝ) - d) * cos ((d : ℝ) * x) else 0 := by
    rw [← sum_filter]
    congr 1
    ext d; simp only [mem_filter, mem_range]; omega
  have hchi : ∀ d ∈ range (2 * L), (L : ℝ) * (chiF L d * cos ((d : ℝ) * x)) =
      (((2 * L : ℕ) : ℝ) - d) * cos ((d : ℝ) * x) -
        (if d < L then ((L : ℝ) - d) * cos ((d : ℝ) * x) else 0) := by
    intro d _
    unfold chiF
    by_cases hd : d < L
    · have hdr : (d : ℝ) + 1 ≤ L := by exact_mod_cast hd
      have : min 1 ((2 * (L : ℝ) - d) / L) = 1 := by
        apply min_eq_left
        rw [le_div_iff₀ hLr]; linarith
      rw [this]; simp only [hd, ite_true]; push_cast; ring
    · have hdr : (L : ℝ) ≤ d := by exact_mod_cast not_lt.1 hd
      have : min 1 ((2 * (L : ℝ) - d) / L) = (2 * (L : ℝ) - d) / L := by
        apply min_eq_right
        rw [div_le_iff₀ hLr]; linarith
      rw [this]; simp only [hd, ite_false]; push_cast; field_simp; ring
  have hsum : (L : ℝ) * ∑ d ∈ range (2 * L), chiF L d * cos ((d : ℝ) * x) =
      ∑ d ∈ range (2 * L), (((2 * L : ℕ) : ℝ) - d) * cos ((d : ℝ) * x) -
        ∑ d ∈ range L, ((L : ℝ) - d) * cos ((d : ℝ) * x) := by
    rw [mul_sum, hext, ← sum_sub_distrib]
    exact sum_congr rfl hchi
  unfold vK
  rw [eq_div_iff hLr.ne']
  push_cast at hsum h1 h2 ⊢
  linarith only [hsum]

/-- First derivative of `vK`, in cosine/sine expansion. -/
noncomputable def vKd (L : ℕ) (x : ℝ) : ℝ :=
  -2 * ∑ d ∈ range (2 * L), chiF L d * d * sin ((d : ℝ) * x)

/-- Second derivative of `vK`, in expansion. -/
noncomputable def vKdd (L : ℕ) (x : ℝ) : ℝ :=
  -2 * ∑ d ∈ range (2 * L), chiF L d * d ^ 2 * cos ((d : ℝ) * x)

lemma hasDerivAt_cos_nat (d : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => cos ((d : ℝ) * y)) (-(d : ℝ) * sin ((d : ℝ) * x)) x := by
  have := ((hasDerivAt_id x).const_mul (d : ℝ)).cos
  simpa [mul_comm, mul_assoc, mul_left_comm] using this

lemma hasDerivAt_sin_nat (d : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => sin ((d : ℝ) * y)) ((d : ℝ) * cos ((d : ℝ) * x)) x := by
  have := ((hasDerivAt_id x).const_mul (d : ℝ)).sin
  simpa [mul_comm, mul_assoc, mul_left_comm] using this

lemma hasDerivAt_vK (L : ℕ) (x : ℝ) : HasDerivAt (vK L) (vKd L x) x := by
  unfold vK vKd
  have h := (HasDerivAt.fun_sum (u := range (2 * L))
    (A := fun d y => chiF L d * cos ((d : ℝ) * y))
    (A' := fun d => chiF L d * (-(d : ℝ) * sin ((d : ℝ) * x)))
    (fun d _ => (hasDerivAt_cos_nat d x).const_mul (chiF L d))).const_mul 2 |>.sub_const 1
  convert h using 1
  have : ∑ i ∈ range (2 * L), chiF L i * (-(i : ℝ) * sin ((i : ℝ) * x)) =
      -∑ d ∈ range (2 * L), chiF L d * d * sin ((d : ℝ) * x) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun d _ => by ring
  rw [this]; ring

lemma hasDerivAt_vKd (L : ℕ) (x : ℝ) : HasDerivAt (vKd L) (vKdd L x) x := by
  unfold vKd vKdd
  have h := (HasDerivAt.fun_sum (u := range (2 * L))
    (A := fun d y => chiF L d * d * sin ((d : ℝ) * y))
    (A' := fun d => chiF L d * d * ((d : ℝ) * cos ((d : ℝ) * x)))
    (fun d _ => (hasDerivAt_sin_nat d x).const_mul (chiF L d * d))).const_mul (-2)
  convert h using 1
  congr 1
  refine sum_congr rfl fun d _ => ?_
  ring

lemma hasDerivAt_tS (q : ℕ) (x : ℝ) : HasDerivAt (tS q) (-tS1 q x) x := by
  unfold tS tS1
  have h := HasDerivAt.fun_sum (u := range q) (A := fun k y => cos (cfreq q k * y))
    (A' := fun k => -cfreq q k * sin (cfreq q k * x))
    (fun k _ => by
      have := ((hasDerivAt_id x).const_mul (cfreq q k)).cos
      simpa [mul_comm, mul_assoc, mul_left_comm] using this)
  convert h using 1
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

lemma hasDerivAt_tS1 (q : ℕ) (x : ℝ) : HasDerivAt (tS1 q) (tS2 q x) x := by
  unfold tS1 tS2
  have h := HasDerivAt.fun_sum (u := range q) (A := fun k y => cfreq q k * sin (cfreq q k * y))
    (A' := fun k => cfreq q k * (cfreq q k * cos (cfreq q k * x)))
    (fun k _ => by
      have := (((hasDerivAt_id x).const_mul (cfreq q k)).sin).const_mul (cfreq q k)
      simpa [mul_comm, mul_assoc, mul_left_comm] using this)
  convert h using 1
  refine sum_congr rfl fun k _ => ?_
  ring

lemma continuous_tS (q : ℕ) : Continuous (tS q) := by unfold tS; fun_prop
lemma continuous_tS1 (q : ℕ) : Continuous (tS1 q) := by unfold tS1; fun_prop
lemma continuous_tS2 (q : ℕ) : Continuous (tS2 q) := by unfold tS2; fun_prop
lemma continuous_vK (L : ℕ) : Continuous (vK L) := by unfold vK; fun_prop
lemma continuous_vKd (L : ℕ) : Continuous (vKd L) := by unfold vKd; fun_prop
lemma continuous_vKdd (L : ℕ) : Continuous (vKdd L) := by unfold vKdd; fun_prop

/-- `V_L' = (-2 T_{2L} T_{2L}' ... )/L` in terms of the centred sums. -/
lemma vKd_eq_tS (L : ℕ) (hL : 1 ≤ L) (x : ℝ) :
    vKd L x = (-2 * tS (2 * L) x * tS1 (2 * L) x + 2 * tS L x * tS1 L x) / L := by
  have hf : vK L = fun y => (tS (2 * L) y ^ 2 - tS L y ^ 2) / L := funext (vK_eq_tS L hL)
  have h1 : HasDerivAt (vK L) ((-2 * tS (2 * L) x * tS1 (2 * L) x + 2 * tS L x * tS1 L x) / L) x := by
    rw [hf]
    have := (((hasDerivAt_tS (2 * L) x).pow 2).sub ((hasDerivAt_tS L x).pow 2)).div_const (L : ℝ)
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  exact (hasDerivAt_vK L x).unique h1

lemma vKdd_eq_tS (L : ℕ) (hL : 1 ≤ L) (x : ℝ) :
    vKdd L x = (2 * tS1 (2 * L) x ^ 2 - 2 * tS (2 * L) x * tS2 (2 * L) x -
      2 * tS1 L x ^ 2 + 2 * tS L x * tS2 L x) / L := by
  have hf : vKd L = fun y => (-2 * tS (2 * L) y * tS1 (2 * L) y + 2 * tS L y * tS1 L y) / L :=
    funext (vKd_eq_tS L hL)
  have hn := hasDerivAt_tS (2 * L) x
  have hn1 := hasDerivAt_tS1 (2 * L) x
  have hm := hasDerivAt_tS L x
  have hm1 := hasDerivAt_tS1 L x
  have h1 : HasDerivAt (vKd L) ((2 * tS1 (2 * L) x ^ 2 - 2 * tS (2 * L) x * tS2 (2 * L) x -
      2 * tS1 L x ^ 2 + 2 * tS L x * tS2 L x) / L) x := by
    rw [hf]
    have h2 : HasDerivAt (fun y => (-2 * tS (2 * L) y * tS1 (2 * L) y + 2 * tS L y * tS1 L y) / L)
        (((-2 * (-tS1 (2 * L) x)) * tS1 (2 * L) x + (-2 * tS (2 * L) x) * tS2 (2 * L) x +
          ((2 * (-tS1 L x)) * tS1 L x + (2 * tS L x) * tS2 L x)) / L) x :=
      ((((hn.const_mul (-2)).mul hn1).add ((hm.const_mul 2).mul hm1)).div_const (L : ℝ))
    refine h2.congr_deriv ?_
    ring
  exact (hasDerivAt_vKd L x).unique h1

lemma vK_periodic (L : ℕ) : Function.Periodic (vK L) (2 * π) := by
  intro x
  unfold vK
  have : ∀ d ∈ range (2 * L), chiF L d * cos ((d : ℝ) * (x + 2 * π)) = chiF L d * cos ((d : ℝ) * x) := by
    intro d _
    rw [mul_add, cos_add_nat_mul_two_pi]
  rw [sum_congr rfl this]

lemma vKd_periodic (L : ℕ) : Function.Periodic (vKd L) (2 * π) := by
  intro x
  unfold vKd
  refine congrArg _ (sum_congr rfl fun d _ => ?_)
  rw [mul_add, sin_add_nat_mul_two_pi]

lemma vKdd_periodic (L : ℕ) : Function.Periodic (vKdd L) (2 * π) := by
  intro x
  unfold vKdd
  refine congrArg _ (sum_congr rfl fun d _ => ?_)
  rw [mul_add, cos_add_nat_mul_two_pi]

/-! ### `L¹` norms over a period -/

lemma two_abs_mul_le (f g t : ℝ) (ht : 0 < t) : 2 * |f * g| ≤ t * f ^ 2 + (1 / t) * g ^ 2 := by
  have h := sq_nonneg (t * |f| - |g|)
  have e : |f * g| = |f| * |g| := abs_mul f g
  have h1 : |f| ^ 2 = f ^ 2 := sq_abs f
  have h2 : |g| ^ 2 = g ^ 2 := sq_abs g
  have key : t * (2 * |f * g|) ≤ t * (t * f ^ 2 + (1 / t) * g ^ 2) := by
    have : t * (t * f ^ 2 + (1 / t) * g ^ 2) = t ^ 2 * f ^ 2 + g ^ 2 := by field_simp
    rw [this, e]
    nlinarith only [h, h1, h2]
  exact le_of_mul_le_mul_left key ht

lemma integral_two_abs_mul_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {t : ℝ}
    (ht : 0 < t) :
    ∫ x in (0 : ℝ)..(2 * π), 2 * |f x * g x| ≤
      t * (∫ x in (0 : ℝ)..(2 * π), f x ^ 2) + (1 / t) * (∫ x in (0 : ℝ)..(2 * π), g x ^ 2) := by
  have h0 : (0 : ℝ) ≤ 2 * π := by positivity
  have hf2 : IntervalIntegrable (fun x => f x ^ 2) MeasureTheory.volume 0 (2 * π) :=
    (hf.pow 2).intervalIntegrable _ _
  have hg2 : IntervalIntegrable (fun x => g x ^ 2) MeasureTheory.volume 0 (2 * π) :=
    (hg.pow 2).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hf2.const_mul t) (hg2.const_mul (1 / t))]
  refine intervalIntegral.integral_mono_on h0
    ((by fun_prop : Continuous fun x => 2 * |f x * g x|).intervalIntegrable _ _)
    ((hf2.const_mul t).add (hg2.const_mul (1 / t))) fun x _ => ?_
  exact two_abs_mul_le (f x) (g x) t ht

lemma integral_tS_tS1 {q : ℕ} (hq : 1 ≤ q) :
    ∫ x in (0 : ℝ)..(2 * π), 2 * |tS q x * tS1 q x| ≤ 7 * π * (q : ℝ) ^ 2 / 6 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h := integral_two_abs_mul_le (continuous_tS q) (continuous_tS1 q)
    (by positivity : (0 : ℝ) < q / 4)
  rw [integral_tS_sq, integral_tS1_sq, sum_cfreq_sq] at h
  refine h.trans ?_
  have : (q : ℝ) / 4 * (2 * π * q) + 1 / ((q : ℝ) / 4) * (2 * π * (q * ((q : ℝ) ^ 2 - 1) / 12)) =
      7 * π * (q : ℝ) ^ 2 / 6 - 2 * π / 3 := by
    field_simp; ring
  rw [this]
  linarith [pi_pos]

lemma sum_cfreq_pow4_le (q : ℕ) :
    ∑ k ∈ range q, cfreq q k ^ 4 ≤ q * ((q : ℝ) ^ 2 / 4) ^ 2 := by
  have : ∀ k ∈ range q, cfreq q k ^ 4 ≤ ((q : ℝ) ^ 2 / 4) ^ 2 := by
    intro k hk
    have h := cfreq_sq_le (mem_range.1 hk)
    have h0 : 0 ≤ cfreq q k ^ 2 := sq_nonneg _
    calc cfreq q k ^ 4 = (cfreq q k ^ 2) ^ 2 := by ring
      _ ≤ ((q : ℝ) ^ 2 / 4) ^ 2 := pow_le_pow_left₀ h0 h 2
  calc ∑ k ∈ range q, cfreq q k ^ 4 ≤ ∑ k ∈ range q, ((q : ℝ) ^ 2 / 4) ^ 2 := sum_le_sum this
    _ = q * ((q : ℝ) ^ 2 / 4) ^ 2 := by simp

lemma integral_tS_dd {q : ℕ} (hq : 1 ≤ q) :
    ∫ x in (0 : ℝ)..(2 * π), (2 * tS1 q x ^ 2 + 2 * |tS q x * tS2 q x|) ≤
      4 * π * (q : ℝ) ^ 3 / 3 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : IntervalIntegrable (fun x => 2 * tS1 q x ^ 2) MeasureTheory.volume 0 (2 * π) :=
    ((continuous_tS1 q).pow 2 |>.const_mul 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => 2 * |tS q x * tS2 q x|) MeasureTheory.volume 0 (2 * π) :=
    (by have := continuous_tS q; have := continuous_tS2 q; fun_prop :
      Continuous fun x => 2 * |tS q x * tS2 q x|).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_tS1_sq, sum_cfreq_sq]
  have h := integral_two_abs_mul_le (continuous_tS q) (continuous_tS2 q)
    (by positivity : (0 : ℝ) < (q : ℝ) ^ 2 / 4)
  rw [integral_tS_sq, integral_tS2_sq] at h
  have h4 := sum_cfreq_pow4_le q
  have h5 : 1 / ((q : ℝ) ^ 2 / 4) * (2 * π * ∑ k ∈ range q, cfreq q k ^ 4) ≤
      1 / ((q : ℝ) ^ 2 / 4) * (2 * π * (q * ((q : ℝ) ^ 2 / 4) ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
  have e : (q : ℝ) ^ 2 / 4 * (2 * π * q) + 1 / ((q : ℝ) ^ 2 / 4) * (2 * π * (q * ((q : ℝ) ^ 2 / 4) ^ 2)) =
      π * (q : ℝ) ^ 3 := by field_simp; ring
  have e2 : 2 * (2 * π * (q * ((q : ℝ) ^ 2 - 1) / 12)) = π * q * ((q : ℝ) ^ 2 - 1) / 3 := by ring
  rw [e2]
  have : π * q * ((q : ℝ) ^ 2 - 1) / 3 ≤ π * (q : ℝ) ^ 3 / 3 := by
    have : 0 ≤ π * q := by positivity
    nlinarith only [this]
  nlinarith only [h, h5, e, this]

lemma integral_abs_vK {L : ℕ} (hL : 1 ≤ L) : ∫ x in (0 : ℝ)..(2 * π), |vK L x| ≤ 6 * π := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hpt : ∀ x : ℝ, |vK L x| ≤ (tS (2 * L) x ^ 2 + tS L x ^ 2) / L := by
    intro x
    rw [vK_eq_tS L hL, abs_div, abs_of_pos hLr]
    refine div_le_div_of_nonneg_right ?_ hLr.le
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg (tS (2 * L) x), sq_nonneg (tS L x)]
  have h0 : (0 : ℝ) ≤ 2 * π := by positivity
  have hi1 : IntervalIntegrable (fun x => tS (2 * L) x ^ 2) MeasureTheory.volume 0 (2 * π) :=
    ((continuous_tS _).pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => tS L x ^ 2) MeasureTheory.volume 0 (2 * π) :=
    ((continuous_tS _).pow 2).intervalIntegrable _ _
  calc ∫ x in (0 : ℝ)..(2 * π), |vK L x|
      ≤ ∫ x in (0 : ℝ)..(2 * π), (tS (2 * L) x ^ 2 + tS L x ^ 2) / L :=
        intervalIntegral.integral_mono_on h0 ((continuous_vK L).abs.intervalIntegrable _ _)
          ((hi1.add hi2).div_const _) fun x _ => hpt x
    _ = (2 * π * ((2 * L : ℕ) : ℝ) + 2 * π * L) / L := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2, integral_tS_sq,
          integral_tS_sq]
    _ = 6 * π := by push_cast; field_simp; ring

lemma integral_abs_vKd {L : ℕ} (hL : 1 ≤ L) :
    ∫ x in (0 : ℝ)..(2 * π), |vKd L x| ≤ 35 * π * L / 6 := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have h2L : 1 ≤ 2 * L := by omega
  have hpt : ∀ x : ℝ, |vKd L x| ≤
      (2 * |tS (2 * L) x * tS1 (2 * L) x| + 2 * |tS L x * tS1 L x|) / L := by
    intro x
    rw [vKd_eq_tS L hL, abs_div, abs_of_pos hLr]
    refine div_le_div_of_nonneg_right ?_ hLr.le
    calc |-2 * tS (2 * L) x * tS1 (2 * L) x + 2 * tS L x * tS1 L x|
        ≤ |-2 * tS (2 * L) x * tS1 (2 * L) x| + |2 * tS L x * tS1 L x| := abs_add_le _ _
      _ = 2 * |tS (2 * L) x * tS1 (2 * L) x| + 2 * |tS L x * tS1 L x| := by
        rw [show -2 * tS (2 * L) x * tS1 (2 * L) x = -(2 * (tS (2 * L) x * tS1 (2 * L) x)) by ring,
          show 2 * tS L x * tS1 L x = 2 * (tS L x * tS1 L x) by ring]
        simp only [abs_neg, abs_mul, abs_two]
  have h0 : (0 : ℝ) ≤ 2 * π := by positivity
  have c1 := continuous_tS (2 * L)
  have c2 := continuous_tS1 (2 * L)
  have c3 := continuous_tS L
  have c4 := continuous_tS1 L
  have hi1 : IntervalIntegrable (fun x => 2 * |tS (2 * L) x * tS1 (2 * L) x|) MeasureTheory.volume 0
      (2 * π) := (by fun_prop : Continuous fun x => 2 * |tS (2 * L) x * tS1 (2 * L) x|).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => 2 * |tS L x * tS1 L x|) MeasureTheory.volume 0
      (2 * π) := (by fun_prop : Continuous fun x => 2 * |tS L x * tS1 L x|).intervalIntegrable _ _
  have b1 := integral_tS_tS1 h2L
  have b2 := integral_tS_tS1 hL
  calc ∫ x in (0 : ℝ)..(2 * π), |vKd L x|
      ≤ ∫ x in (0 : ℝ)..(2 * π),
          (2 * |tS (2 * L) x * tS1 (2 * L) x| + 2 * |tS L x * tS1 L x|) / L :=
        intervalIntegral.integral_mono_on h0 ((continuous_vKd L).abs.intervalIntegrable _ _)
          ((hi1.add hi2).div_const _) fun x _ => hpt x
    _ = ((∫ x in (0 : ℝ)..(2 * π), 2 * |tS (2 * L) x * tS1 (2 * L) x|) +
          ∫ x in (0 : ℝ)..(2 * π), 2 * |tS L x * tS1 L x|) / L := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2]
    _ ≤ (7 * π * ((2 * L : ℕ) : ℝ) ^ 2 / 6 + 7 * π * (L : ℝ) ^ 2 / 6) / L :=
        div_le_div_of_nonneg_right (add_le_add b1 b2) hLr.le
    _ = 35 * π * L / 6 := by push_cast; field_simp; ring

lemma integral_abs_vKdd {L : ℕ} (hL : 1 ≤ L) :
    ∫ x in (0 : ℝ)..(2 * π), |vKdd L x| ≤ 12 * π * (L : ℝ) ^ 2 := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have h2L : 1 ≤ 2 * L := by omega
  have hpt : ∀ x : ℝ, |vKdd L x| ≤
      ((2 * tS1 (2 * L) x ^ 2 + 2 * |tS (2 * L) x * tS2 (2 * L) x|) +
        (2 * tS1 L x ^ 2 + 2 * |tS L x * tS2 L x|)) / L := by
    intro x
    rw [vKdd_eq_tS L hL, abs_div, abs_of_pos hLr]
    refine div_le_div_of_nonneg_right ?_ hLr.le
    have e1 : |2 * tS (2 * L) x * tS2 (2 * L) x| = 2 * |tS (2 * L) x * tS2 (2 * L) x| := by
      rw [mul_assoc, abs_mul, abs_two]
    have e2 : |2 * tS L x * tS2 L x| = 2 * |tS L x * tS2 L x| := by
      rw [mul_assoc, abs_mul, abs_two]
    have a1 := abs_le.1 (le_refl |2 * tS (2 * L) x * tS2 (2 * L) x|)
    have a2 := abs_le.1 (le_refl |2 * tS L x * tS2 L x|)
    have s1 : 0 ≤ 2 * tS1 (2 * L) x ^ 2 := by positivity
    have s2 : 0 ≤ 2 * tS1 L x ^ 2 := by positivity
    rw [abs_le]
    constructor <;> nlinarith only [a1, a2, e1, e2, s1, s2]
  have h0 : (0 : ℝ) ≤ 2 * π := by positivity
  have c1 := continuous_tS (2 * L)
  have c2 := continuous_tS1 (2 * L)
  have c3 := continuous_tS L
  have c4 := continuous_tS1 L
  have c5 := continuous_tS2 (2 * L)
  have c6 := continuous_tS2 L
  have hi1 : IntervalIntegrable (fun x => 2 * tS1 (2 * L) x ^ 2 + 2 * |tS (2 * L) x * tS2 (2 * L) x|)
      MeasureTheory.volume 0 (2 * π) :=
    (by fun_prop : Continuous fun x => 2 * tS1 (2 * L) x ^ 2 + 2 * |tS (2 * L) x * tS2 (2 * L) x|).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => 2 * tS1 L x ^ 2 + 2 * |tS L x * tS2 L x|)
      MeasureTheory.volume 0 (2 * π) :=
    (by fun_prop : Continuous fun x => 2 * tS1 L x ^ 2 + 2 * |tS L x * tS2 L x|).intervalIntegrable _ _
  have b1 := integral_tS_dd h2L
  have b2 := integral_tS_dd hL
  calc ∫ x in (0 : ℝ)..(2 * π), |vKdd L x|
      ≤ ∫ x in (0 : ℝ)..(2 * π),
          ((2 * tS1 (2 * L) x ^ 2 + 2 * |tS (2 * L) x * tS2 (2 * L) x|) +
            (2 * tS1 L x ^ 2 + 2 * |tS L x * tS2 L x|)) / L :=
        intervalIntegral.integral_mono_on h0 ((continuous_vKdd L).abs.intervalIntegrable _ _)
          ((hi1.add hi2).div_const _) fun x _ => hpt x
    _ = ((∫ x in (0 : ℝ)..(2 * π), (2 * tS1 (2 * L) x ^ 2 + 2 * |tS (2 * L) x * tS2 (2 * L) x|)) +
          ∫ x in (0 : ℝ)..(2 * π), (2 * tS1 L x ^ 2 + 2 * |tS L x * tS2 L x|)) / L := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2]
    _ ≤ (4 * π * ((2 * L : ℕ) : ℝ) ^ 3 / 3 + 4 * π * (L : ℝ) ^ 3 / 3) / L :=
        div_le_div_of_nonneg_right (add_le_add b1 b2) hLr.le
    _ = 12 * π * (L : ℝ) ^ 2 := by push_cast; field_simp; ring

end FormalResearch.ModularBootstrap.Integrality
