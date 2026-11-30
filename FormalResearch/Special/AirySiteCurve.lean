module

public import FormalResearch.Special.AirySiteMain
public import FormalResearch.Special.AirySiteBump
public import FormalResearch.ModularBootstrap.FiveTerm.UpperPairTaylor

/-!
# A `C³` site curve through the scaled Airy zeros (FIVE-U, package U-Ai)

Source: `CFT/modular_bootstrap/paper/constant_term_slit_strip.tex`, the Airy-phase interpolation `a(t)` of the tapered
sites (`cts:Mc-scales`, Lemma C11 (1)) and the derivative bounds on it used in C12 and C13 (2).  The TeX builds `a(t)`
from the inverse `θ_Ai^{-1}` of the Airy modulus-phase; **this file replaces that interpolation** by an explicit curve
built from the second-order zero expansion `airyZero_second_order`, which needs no modulus-phase theory.

**Main result `exists_airySiteCurve`.** There are `s, s₁, s₂, s₃ : ℝ → ℝ` and constants `C₀, C` with

* `ScaleHyp s s₁ s₂ s₃ C₀` (`UpperPairTaylor`): `s' = s₁ > 0`, `|s₂| ≤ C₀ s₁/a`, `|s₃| ≤ C₀ s₁/a²` on `[1, ∞)`
  (`s₂ = s''`, `s₃ = s'''` the derivatives, `s₃` a derivative of `s₂`);
* `s k = |a_k|/κ_comb` for every `k ≥ 1` (the exact scaled Airy zeros);
* for `t ≥ 1`, with the model site `Φ_t = ((3π/2)(t - 1/4))^{2/3}/κ_comb = (t - 1/4)^{2/3}`
  (`airySitePhi`, `airySitePhi_eq`):
  `|s - Φ| ≤ C t^{-4/3}`, `|s₁ - Φ'| ≤ C t^{-7/3}`, `|s₂ - Φ''| ≤ C t^{-10/3}`, `|s₃ - Φ'''| ≤ C t^{-10/3}`.

(The `t^{-13/3}` of a derivative-by-derivative gain does not hold for `j = 3`: the bump terms are `O(k^{-10/3})` in every
derivative; `t^{-10/3}` is what `ScaleHyp` needs.)

**Construction.** `s(t) = (t-1/4)^{2/3} + β (t-1/4)^{-4/3} + ∑_k e_k φ(t - k)` where the first two terms are
`T^{2/3}(1 + 5/(48 T²))/κ_comb`, `T = (3π/2)(t - 1/4) = 3π(4t-1)/8` (`airyZeroT`), `e_k = |a_k|/κ_comb` minus that value at
`k` (`airySiteE`, `O(k^{-10/3})`), and `φ = airyBump` is the explicit polynomial bump `(max(1-4x²,0))⁴`, supported in
`(-1/2, 1/2)`, `φ(0) = 1`, of class `C³` with derivatives bounded by `16, 224, 2688` (`AirySiteBump`).  At most one bump is
active at each `t`, so all bounds are termwise.  `s` is `C³` (not `C^∞`): `ScaleHyp` and the TeX use only three derivatives.

**No finite-head patch is needed.**  The explicit bump bounds make `s' ≥ t^{-1/3}/8 > 0` on all of `[1, ∞)`: for `k ≥ 2`
the explicit constant `2` of `airyZero_second_order` gives `|e_k| ≤ (2/27) k^{-10/3}`, and for `k = 1` the numerical location
`a_1 ∈ (-2.35, -2.33)` (`airyZero_one`) with `κ_comb ∈ (2.8, 2.84)` gives `|e_1| ≤ 1/50` (`airySite_e_one`).

Keep the true Airy slope `1/Ai'(a_k)²` distinct from `s'(k)`.  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.Special

open FormalResearch.ModularBootstrap.FiveTerm

/-! ### Bump sums -/

/-- `∑_k e_k f(t - k)`, a locally finite sum when `f` is supported in `(-1/2, 1/2)`. -/
noncomputable def airySiteSum (f : ℝ → ℝ) (t : ℝ) : ℝ := ∑' k : ℕ, airySiteE k * f (t - k)

lemma airySiteSum_eq_range {f : ℝ → ℝ} (hf : ∀ x, 1 / 2 ≤ |x| → f x = 0) (N : ℕ) {t : ℝ}
    (ht : t ≤ N + 1 / 2) :
    airySiteSum f t = ∑ k ∈ Finset.range (N + 1), airySiteE k * f (t - k) := by
  unfold airySiteSum
  refine tsum_eq_sum (fun k hk => ?_)
  have hk' : N + 1 ≤ k := by simpa using hk
  have hk'' : ((N : ℝ) + 1) ≤ k := by exact_mod_cast hk'
  rw [hf (t - k) (by linarith [neg_le_abs (t - k)]), mul_zero]

lemma hasDerivAt_airySiteSum {f f' : ℝ → ℝ} (hf : ∀ x, 1 / 2 ≤ |x| → f x = 0)
    (hf' : ∀ x, 1 / 2 ≤ |x| → f' x = 0) (hd : ∀ x, HasDerivAt f (f' x) x) (a : ℝ) :
    HasDerivAt (airySiteSum f) (airySiteSum f' a) a := by
  set N : ℕ := ⌈a⌉₊ + 1 with hN
  have haN : a < N := by
    have := Nat.le_ceil a
    have : ((⌈a⌉₊ : ℕ) : ℝ) + 1 = (N : ℝ) := by rw [hN]; push_cast; ring
    linarith
  have hsum : HasDerivAt (fun t => ∑ k ∈ Finset.range (N + 1), airySiteE k * f (t - k))
      (∑ k ∈ Finset.range (N + 1), airySiteE k * f' (a - k)) a := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    exact ((hd (a - k)).comp_sub_const a (k : ℝ)).const_mul (airySiteE k)
  have hev : airySiteSum f =ᶠ[nhds a] fun t => ∑ k ∈ Finset.range (N + 1), airySiteE k * f (t - k) := by
    filter_upwards [Iio_mem_nhds haN] with t ht
    exact airySiteSum_eq_range hf N (by have := Set.mem_Iio.mp ht; linarith)
  have := hsum.congr_of_eventuallyEq hev
  rw [airySiteSum_eq_range hf' N (by linarith)]
  exact this

/-- For `t ≥ 1` exactly one node `k` (the nearest integer) contributes. -/
lemma airySite_node {t : ℝ} (ht : 1 ≤ t) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 / 3 * t ≤ k ∧ (k : ℝ) ≤ 3 / 2 * t ∧ (k : ℝ) ≤ t + 1 / 2 ∧ t - 1 / 2 < k ∧
      ∀ f : ℝ → ℝ, (∀ x, 1 / 2 ≤ |x| → f x = 0) → airySiteSum f t = airySiteE k * f (t - k) := by
  have h0 : (0 : ℝ) ≤ t + 1 / 2 := by linarith
  set k := ⌊t + 1 / 2⌋₊ with hk
  have h1 : 1 ≤ k := Nat.le_floor (by push_cast; linarith)
  have h2 : (k : ℝ) ≤ t + 1 / 2 := Nat.floor_le h0
  have h3 : t + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
  refine ⟨k, h1, ?_, by linarith, h2, by linarith, fun f hf => ?_⟩
  · rcases le_total t (3 / 2) with h | h <;> linarith
  · unfold airySiteSum
    refine tsum_eq_single k (fun j hj => ?_)
    have : 1 / 2 ≤ |t - j| := by
      rcases Nat.lt_or_ge k j with h | h
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
        linarith [neg_le_abs (t - j)]
      · have h' : j < k := lt_of_le_of_ne h hj
        have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h'
        linarith [le_abs_self (t - j)]
    rw [hf _ this, mul_zero]

lemma airySiteSum_abs_le {f : ℝ → ℝ} {D t : ℝ} (hf : ∀ x, 1 / 2 ≤ |x| → f x = 0)
    (hD : ∀ x, |f x| ≤ D) (ht : 1 ≤ t) : |airySiteSum f t| ≤ 16 * D * t ^ (-(10 / 3) : ℝ) := by
  obtain ⟨k, hk1, hk2, -, -, -, hs⟩ := airySite_node ht
  rw [hs f hf, abs_mul]
  have he := (airySite_e_bounds hk1).1
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have ht0 : (0 : ℝ) < t := by linarith
  have hsc := rpow_neg_scale (p := 10 / 3) (a := 2 / 3) (x := (k : ℝ)) (y := t) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ht0 hk2
  have hp : 0 ≤ t ^ (-(10 / 3) : ℝ) := (Real.rpow_pos_of_pos ht0 _).le
  have hkp : 0 ≤ (k : ℝ) ^ (-(10 / 3) : ℝ) := (Real.rpow_pos_of_pos (by linarith [hk2]) _).le
  have : ((2 / 3 : ℝ)⁻¹) ^ 5 = 243 / 32 := by norm_num
  rw [this] at hsc
  calc |airySiteE k| * |f (t - k)| ≤ (2 * (k : ℝ) ^ (-(10 / 3) : ℝ)) * D :=
        mul_le_mul he (hD _) (abs_nonneg _) (by positivity)
    _ ≤ (2 * (243 / 32 * t ^ (-(10 / 3) : ℝ))) * D := by gcongr
    _ ≤ 16 * D * t ^ (-(10 / 3) : ℝ) := by nlinarith only [hp, hD0]

lemma neg_third_lower {x y ρ : ℝ} (hx : 0 < x) (hy : 0 < y) (hρ : 0 < ρ) (h : x ≤ ρ ^ 3 * y) :
    ρ⁻¹ * y ^ (-(1 / 3) : ℝ) ≤ x ^ (-(1 / 3) : ℝ) := by
  have h1 : (ρ ^ 3 * y) ^ (-(1 / 3) : ℝ) ≤ x ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hx h (by norm_num)
  rw [Real.mul_rpow (by positivity) hy.le] at h1
  have : (ρ ^ 3) ^ (-(1 / 3) : ℝ) = ρ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num; exact Real.rpow_neg_one ρ
  rwa [this] at h1

/-! ### The curve -/

/-- The site curve `s = main + ∑ e_k φ(· - k)` and its first three derivatives. -/
noncomputable def airySite (t : ℝ) : ℝ := airySiteMain t + airySiteSum airyBump t
noncomputable def airySite1 (t : ℝ) : ℝ := airySiteMain1 t + airySiteSum airyBump1 t
noncomputable def airySite2 (t : ℝ) : ℝ := airySiteMain2 t + airySiteSum airyBump2 t
noncomputable def airySite3 (t : ℝ) : ℝ := airySiteMain3 t + airySiteSum airyBump3 t

lemma airySite_nodes {k : ℕ} (hk : 1 ≤ k) : airySite k = |airyZero k| / kappaComb := by
  obtain ⟨j, hj1, hj2, hj3, hj4, hj5, hs⟩ := airySite_node (t := (k : ℝ)) (by exact_mod_cast hk)
  have hv : ∀ x, 1 / 2 ≤ |x| → airyBump x = 0 := fun x hx => (airyBump_of_abs_ge hx).1
  have hjk : j = k := by
    have h1 : j < k + 1 := by
      have : (j : ℝ) < (k : ℝ) + 1 := by linarith
      exact_mod_cast this
    have h2 : k ≤ j := by
      by_contra hc
      push Not at hc
      have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hc
      linarith
    omega
  subst hjk
  unfold airySite
  rw [hs airyBump hv]
  simp only [sub_self, airyBump_zero, mul_one, airySiteE]
  ring

/-- Lower bound `s' ≥ t^{-1/3}/8` on `[1, ∞)`. -/
lemma airySite1_lower {t : ℝ} (ht : 1 ≤ t) : 1 / 8 * t ^ (-(1 / 3) : ℝ) ≤ airySite1 t := by
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5, hs⟩ := airySite_node ht
  have hv : ∀ x, 1 / 2 ≤ |x| → airyBump1 x = 0 := fun x hx => (airyBump_of_abs_ge hx).2.1
  have ht0 : (0 : ℝ) < t := by linarith
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk0 : (0 : ℝ) < k := by linarith
  have hu0 : 0 < t - 1 / 4 := by linarith
  -- main term versus `k^{-1/3}`
  have hm := airySiteMain1_lower ht
  have hl1 : (5 / 4 : ℝ)⁻¹ * (k : ℝ) ^ (-(1 / 3) : ℝ) ≤ (t - 1 / 4) ^ (-(1 / 3) : ℝ) :=
    neg_third_lower hu0 hk0 (by norm_num) (by nlinarith only [hk5, hk1'])
  have hl2 : (5 / 4 : ℝ)⁻¹ * t ^ (-(1 / 3) : ℝ) ≤ (k : ℝ) ^ (-(1 / 3) : ℝ) :=
    neg_third_lower hk0 ht0 (by norm_num) (by nlinarith only [hk3, ht])
  -- the bump term
  have hb := (airyBump_bounds (t - k)).2.2.1
  have he := (airySite_e_bounds hk1).2
  have hkp : 0 < (k : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hk0 _
  have hg : |airySiteSum airyBump1 t| ≤ 16 / 50 * (k : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [hs airyBump1 hv, abs_mul]
    calc |airySiteE k| * |airyBump1 (t - k)| ≤ (1 / 50 * (k : ℝ) ^ (-(1 / 3) : ℝ)) * 16 :=
          mul_le_mul he hb (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hg' := (abs_le.mp hg).1
  unfold airySite1
  norm_num at hl1 hl2
  nlinarith only [hm, hl1, hl2, hg', hkp]

/-- `|s_j| ≤ C t^{-p}`-type bounds for the bump parts. -/
lemma airySiteSum_bounds {t : ℝ} (ht : 1 ≤ t) :
    |airySiteSum airyBump t| ≤ 16 * t ^ (-(10 / 3) : ℝ) ∧
    |airySiteSum airyBump1 t| ≤ 256 * t ^ (-(10 / 3) : ℝ) ∧
    |airySiteSum airyBump2 t| ≤ 3584 * t ^ (-(10 / 3) : ℝ) ∧
    |airySiteSum airyBump3 t| ≤ 43008 * t ^ (-(10 / 3) : ℝ) := by
  have hv0 : ∀ x, 1 / 2 ≤ |x| → airyBump x = 0 := fun x hx => (airyBump_of_abs_ge hx).1
  have hv1 : ∀ x, 1 / 2 ≤ |x| → airyBump1 x = 0 := fun x hx => (airyBump_of_abs_ge hx).2.1
  have hv2 : ∀ x, 1 / 2 ≤ |x| → airyBump2 x = 0 := fun x hx => (airyBump_of_abs_ge hx).2.2.1
  have hv3 : ∀ x, 1 / 2 ≤ |x| → airyBump3 x = 0 := fun x hx => (airyBump_of_abs_ge hx).2.2.2
  have a0 := airySiteSum_abs_le (D := 1) hv0 (fun x => by
    have := airyBump_bounds x; rw [abs_of_nonneg this.1]; exact this.2.1) ht
  have a1 := airySiteSum_abs_le (D := 16) hv1 (fun x => (airyBump_bounds x).2.2.1) ht
  have a2 := airySiteSum_abs_le (D := 224) hv2 (fun x => (airyBump_bounds x).2.2.2.1) ht
  have a3 := airySiteSum_abs_le (D := 2688) hv3 (fun x => (airyBump_bounds x).2.2.2.2) ht
  norm_num at a0 a1 a2 a3
  exact ⟨a0, a1, a2, a3⟩

/-! ### Assembly -/

lemma rpow_neg_mono {t p q : ℝ} (ht : 1 ≤ t) (h : q ≤ p) : t ^ (-p) ≤ t ^ (-q) :=
  Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg h)

lemma rpow_third_div_one {t : ℝ} (ht : 1 ≤ t) : t ^ (-(1 / 3) : ℝ) / t = t ^ (-(4 / 3) : ℝ) := by
  have ht0 : 0 < t := by linarith
  rw [div_eq_iff ht0.ne', ← Real.rpow_add_one ht0.ne']; norm_num

lemma rpow_third_div_sq {t : ℝ} (ht : 1 ≤ t) : t ^ (-(1 / 3) : ℝ) / t ^ 2 = t ^ (-(7 / 3) : ℝ) := by
  have ht0 : 0 < t := by linarith
  rw [div_eq_iff (by positivity), ← Real.rpow_natCast, ← Real.rpow_add ht0]; norm_num

lemma airySite_scaleHyp : ScaleHyp airySite airySite1 airySite2 airySite3 400000 := by
  have hv0 : ∀ x, 1 / 2 ≤ |x| → airyBump x = 0 := fun x hx => (airyBump_of_abs_ge hx).1
  have hv1 : ∀ x, 1 / 2 ≤ |x| → airyBump1 x = 0 := fun x hx => (airyBump_of_abs_ge hx).2.1
  have hv2 : ∀ x, 1 / 2 ≤ |x| → airyBump2 x = 0 := fun x hx => (airyBump_of_abs_ge hx).2.2.1
  have hv3 : ∀ x, 1 / 2 ≤ |x| → airyBump3 x = 0 := fun x hx => (airyBump_of_abs_ge hx).2.2.2
  refine ⟨by norm_num, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_,
    fun a ha => ?_⟩
  · exact (hasDerivAt_airySiteMain (by linarith)).add
      (hasDerivAt_airySiteSum hv0 hv1 hasDerivAt_airyBump a)
  · exact (hasDerivAt_airySiteMain1 (by linarith)).add
      (hasDerivAt_airySiteSum hv1 hv2 hasDerivAt_airyBump1 a)
  · exact (hasDerivAt_airySiteMain2 (by linarith)).add
      (hasDerivAt_airySiteSum hv2 hv3 hasDerivAt_airyBump2 a)
  · exact lt_of_lt_of_le (by have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < a) (-(1 / 3) : ℝ); positivity)
      (airySite1_lower ha)
  · have h1 := airySite1_lower ha
    have ha0 : (0 : ℝ) < a := by linarith
    obtain ⟨-, -, hs2, -⟩ := airySiteSum_bounds ha
    have hm := airySiteMain2_sub_Phi2 ha
    have hp := airySitePhi2_abs ha
    have m1 := rpow_neg_mono (t := a) (p := 10 / 3) (q := 4 / 3) ha (by norm_num)
    have hq : 0 ≤ a ^ (-(4 / 3) : ℝ) := (Real.rpow_pos_of_pos ha0 _).le
    have e := rpow_third_div_one ha
    have h2 : 50000 * a ^ (-(4 / 3) : ℝ) ≤ 400000 * airySite1 a / a := by
      rw [le_div_iff₀ ha0]
      have : 400000 * airySite1 a ≥ 400000 * (1 / 8 * a ^ (-(1 / 3) : ℝ)) := by linarith
      calc 50000 * a ^ (-(4 / 3) : ℝ) * a = 400000 * (1 / 8 * (a ^ (-(1 / 3) : ℝ) / a)) * a := by
            rw [e]; ring
        _ = 400000 * (1 / 8 * a ^ (-(1 / 3) : ℝ)) := by field_simp
        _ ≤ _ := this
    have : |airySite2 a| ≤ |airySiteMain2 a - airySitePhi2 a| + |airySitePhi2 a| +
        |airySiteSum airyBump2 a| := by
      unfold airySite2
      calc _ = |(airySiteMain2 a - airySitePhi2 a) + airySitePhi2 a + airySiteSum airyBump2 a| := by ring_nf
        _ ≤ _ := abs_add_three _ _ _
    nlinarith only [this, hm, hp, hs2, m1, hq, h2]
  · have h1 := airySite1_lower ha
    have ha0 : (0 : ℝ) < a := by linarith
    obtain ⟨-, -, -, hs3⟩ := airySiteSum_bounds ha
    have hm := airySiteMain3_sub_Phi3 ha
    have hp := airySitePhi3_abs ha
    have m1 := rpow_neg_mono (t := a) (p := 10 / 3) (q := 7 / 3) ha (by norm_num)
    have m2 := rpow_neg_mono (t := a) (p := 13 / 3) (q := 7 / 3) ha (by norm_num)
    have hq : 0 ≤ a ^ (-(7 / 3) : ℝ) := (Real.rpow_pos_of_pos ha0 _).le
    have e := rpow_third_div_sq ha
    have h2 : 50000 * a ^ (-(7 / 3) : ℝ) ≤ 400000 * airySite1 a / a ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : 400000 * airySite1 a ≥ 400000 * (1 / 8 * a ^ (-(1 / 3) : ℝ)) := by linarith
      calc 50000 * a ^ (-(7 / 3) : ℝ) * a ^ 2 = 400000 * (1 / 8 * (a ^ (-(1 / 3) : ℝ) / a ^ 2)) * a ^ 2 := by
            rw [e]; ring
        _ = 400000 * (1 / 8 * a ^ (-(1 / 3) : ℝ)) := by field_simp
        _ ≤ _ := this
    have : |airySite3 a| ≤ |airySiteMain3 a - airySitePhi3 a| + |airySitePhi3 a| +
        |airySiteSum airyBump3 a| := by
      unfold airySite3
      calc _ = |(airySiteMain3 a - airySitePhi3 a) + airySitePhi3 a + airySiteSum airyBump3 a| := by ring_nf
        _ ≤ _ := abs_add_three _ _ _
    nlinarith only [this, hm, hp, hs3, m1, m2, hq, h2]

lemma airySite_close {t : ℝ} (ht : 1 ≤ t) :
    |airySite t - airySitePhi t| ≤ 50000 * t ^ (-(4 / 3) : ℝ) ∧
    |airySite1 t - airySitePhi1 t| ≤ 50000 * t ^ (-(7 / 3) : ℝ) ∧
    |airySite2 t - airySitePhi2 t| ≤ 50000 * t ^ (-(10 / 3) : ℝ) ∧
    |airySite3 t - airySitePhi3 t| ≤ 50000 * t ^ (-(10 / 3) : ℝ) := by
  have ht0 : (0 : ℝ) < t := by linarith
  obtain ⟨s0, s1, s2, s3⟩ := airySiteSum_bounds ht
  have m0 := airySiteMain_sub_Phi ht
  have m1 := airySiteMain1_sub_Phi1 ht
  have m2 := airySiteMain2_sub_Phi2 ht
  have m3 := airySiteMain3_sub_Phi3 ht
  have r1 := rpow_neg_mono (t := t) (p := 10 / 3) (q := 4 / 3) ht (by norm_num)
  have r2 := rpow_neg_mono (t := t) (p := 10 / 3) (q := 7 / 3) ht (by norm_num)
  have r3 := rpow_neg_mono (t := t) (p := 13 / 3) (q := 10 / 3) ht (by norm_num)
  have p1 : 0 ≤ t ^ (-(10 / 3) : ℝ) := (Real.rpow_pos_of_pos ht0 _).le
  have p2 : 0 ≤ t ^ (-(4 / 3) : ℝ) := (Real.rpow_pos_of_pos ht0 _).le
  have p3 : 0 ≤ t ^ (-(7 / 3) : ℝ) := (Real.rpow_pos_of_pos ht0 _).le
  have ab : ∀ x y : ℝ, |x + y| ≤ |x| + |y| := abs_add_le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : airySite t - airySitePhi t = (airySiteMain t - airySitePhi t) + airySiteSum airyBump t := by
      unfold airySite; ring
    rw [this]; nlinarith only [ab (airySiteMain t - airySitePhi t) (airySiteSum airyBump t), m0, s0, r1, p1, p2]
  · have : airySite1 t - airySitePhi1 t = (airySiteMain1 t - airySitePhi1 t) + airySiteSum airyBump1 t := by
      unfold airySite1; ring
    rw [this]; nlinarith only [ab (airySiteMain1 t - airySitePhi1 t) (airySiteSum airyBump1 t), m1, s1, r2, p1, p3]
  · have : airySite2 t - airySitePhi2 t = (airySiteMain2 t - airySitePhi2 t) + airySiteSum airyBump2 t := by
      unfold airySite2; ring
    rw [this]; nlinarith only [ab (airySiteMain2 t - airySitePhi2 t) (airySiteSum airyBump2 t), m2, s2, p1]
  · have : airySite3 t - airySitePhi3 t = (airySiteMain3 t - airySitePhi3 t) + airySiteSum airyBump3 t := by
      unfold airySite3; ring
    rw [this]; nlinarith only [ab (airySiteMain3 t - airySitePhi3 t) (airySiteSum airyBump3 t), m3, s3, r3, p1]

/-- **Package U-Ai: a `C³` site curve through the scaled Airy zeros** (replaces the TeX's `θ_Ai^{-1}` interpolation
`a(t)`, `constant_term_slit_strip.tex`, `cts:Mc-scales` / C11 (1); derivative bounds for C12, C13 (2)).  There are
`s, s₁, s₂, s₃` and `C₀, C` with `ScaleHyp s s₁ s₂ s₃ C₀`, `s k = |a_k|/κ_comb` for all `k ≥ 1`, and for `t ≥ 1` the
model site `Φ_t = (t - 1/4)^{2/3} = ((3π/2)(t-1/4))^{2/3}/κ_comb` satisfies
`|s - Φ| ≤ C t^{-4/3}`, `|s₁ - Φ'| ≤ C t^{-7/3}`, `|s₂ - Φ''| ≤ C t^{-10/3}`, `|s₃ - Φ'''| ≤ C t^{-10/3}`
(`airySitePhi`, `airySitePhi1`, `airySitePhi2`, `airySitePhi3` are `Φ` and its derivatives:
`hasDerivAt_airySitePhi*`).  Proved, no hypotheses; only `ScaleHyp` and the listed estimates are used downstream. -/
theorem exists_airySiteCurve : ∃ (s s1 s2 s3 : ℝ → ℝ) (C0 C : ℝ),
    ScaleHyp s s1 s2 s3 C0 ∧ (∀ k : ℕ, 1 ≤ k → s k = |airyZero k| / kappaComb) ∧
    ∀ t : ℝ, 1 ≤ t →
      |s t - airySitePhi t| ≤ C * t ^ (-(4 / 3) : ℝ) ∧
      |s1 t - airySitePhi1 t| ≤ C * t ^ (-(7 / 3) : ℝ) ∧
      |s2 t - airySitePhi2 t| ≤ C * t ^ (-(10 / 3) : ℝ) ∧
      |s3 t - airySitePhi3 t| ≤ C * t ^ (-(10 / 3) : ℝ) :=
  ⟨airySite, airySite1, airySite2, airySite3, 400000, 50000, airySite_scaleHyp,
    fun _ hk => airySite_nodes hk, fun _ ht => airySite_close ht⟩

/-- info: 'FormalResearch.Special.exists_airySiteCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_airySiteCurve

end FormalResearch.Special
