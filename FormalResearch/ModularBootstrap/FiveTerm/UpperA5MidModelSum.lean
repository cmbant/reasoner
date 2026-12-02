module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidCore
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidGronwall
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5SiteError

/-! # A5 step (2): the midpoint sum of the model and the buffer sums

* `mid_model_abstract`: midpoint rule for `g · (mt · W)` from flat integer samples of `mt · W`.
* `sum_inv_le`: the harmonic bound `∑_{n_0 < n ≤ N} n⁻¹ ≤ 1 + log N`.
* `buf_sum_le`: `∑_{n_0 < k ≤ N} k^{-4/3} bufSize(k) ≤ K c^{-4/3} log c`.

Class: proved. -/

@[expose] public section

open Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidModelSum

open UpperE8 UpperE1 UpperA5MidCore UpperA5MidGronwall UpperA5SiteError

theorem mid_model_abstract {N k0 : ℕ} (hN : 2 ≤ N) {A K1 K2 Mg Kg Bi : ℝ} {mt W g g1 g2 : ℝ → ℝ}
    (hk0 : 1 ≤ k0) (hk0N : k0 ≤ N) (hNA : (N : ℝ) ≤ A) (hmt : WOn A mt K1) (hW : WOn A W K2)
    (hMg : 0 ≤ Mg) (hKg : 0 ≤ Kg) (hBi : 0 ≤ Bi)
    (hg : ∀ t ∈ Icc 1 (N : ℝ), HasDerivAt g (g1 t) t) (hg1 : ∀ t ∈ Icc 1 (N : ℝ), HasDerivAt g1 (g2 t) t)
    (hgb : ∀ t ∈ Icc 1 (N : ℝ), |g t| ≤ Mg) (hg1b : ∀ t ∈ Icc 1 (N : ℝ), |g1 t| ≤ Kg / t)
    (hg2b : ∀ t ∈ Icc 1 (N : ℝ), |g2 t| ≤ Kg / t ^ 2)
    (hint : ∀ k : ℕ, k0 ≤ k → k ≤ N → mt k * W k ≤ Bi) :
    |(∑ n ∈ Finset.Icc 2 N, g n * (mt n * W n)) - ∫ t in (1 : ℝ)..(N : ℝ), g t * (mt t * W t)| ≤
      3 * (max Mg (Kg + 2 * Kg * (K1 + K2 + 2 * K1 * K2) + Mg * (K1 + K2 + 2 * K1 * K2)) *
        ((2 * k0) ^ (K1 + K2 + 2 * K1 * K2) * Bi)) := by
  have hV := hmt.mul hW
  have hflat : ∀ t ∈ Icc 1 (N : ℝ), mt t * W t ≤ (2 * k0) ^ (K1 + K2 + 2 * K1 * K2) * Bi := fun t ht =>
    wOn_flat hV hk0 hk0N hNA hBi hint ht.1 ht.2
  exact mid_prod_core (V := fun a => mt a * W a) hN hV hNA hMg hKg hg hg1 hgb hg1b hg2b hflat

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidModelSum.mid_model_abstract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mid_model_abstract

lemma sum_inv_le (n0 N : ℕ) :
    ∑ n ∈ Finset.Ioc n0 N, (n : ℝ) ^ (-1 : ℝ) ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  refine le_trans ?_ h
  rw [← Finset.sum_subset (s₁ := (Finset.Ioc n0 N).filter (fun n => 1 ≤ n)) (s₂ := Finset.Ioc n0 N)
    (Finset.filter_subset _ _) (fun n hn hn' => by
      simp only [Finset.mem_filter, not_and] at hn'
      rw [Finset.mem_Ioc] at hn
      exact absurd (by omega) (hn' (Finset.mem_Ioc.mpr hn)))]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := (Finset.Ioc n0 N).filter (fun n => 1 ≤ n))
    (t := Finset.Icc 1 N) ?_ (fun n _ _ => by positivity))
  · refine le_of_eq (Finset.sum_congr rfl fun n _ => ?_)
    rw [Real.rpow_neg_one]
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    rw [Finset.mem_Icc]; omega

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidModelSum.sum_inv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_inv_le

lemma bufSize_mul_pw {c lamv k : ℝ} (_hc : 0 < c) (hk : 0 < k) :
    k ^ (-(4 / 3) : ℝ) * bufSize c lamv k =
      (c ^ (-(4 / 3) : ℝ) * Real.log c) * k ^ (-2 : ℝ) +
      ((c ^ (-(4 / 3) : ℝ) * Real.log c) * c ^ (-(1 / 3) : ℝ) + lamv * (c ^ (-1 : ℝ) * Real.log c) +
        c ^ (-(5 / 3) : ℝ)) * k ^ (-(2 / 3) : ℝ) +
      ((c ^ (-(4 / 3) : ℝ) * Real.log c) * lamv + c ^ (-2 : ℝ)) * k ^ (-(1 / 3) : ℝ) +
      c ^ (-(4 / 3) : ℝ) * k ^ (-1 : ℝ) := by
  have p1 : k ^ (-(4 / 3) : ℝ) * k ^ (-(2 / 3) : ℝ) = k ^ (-2 : ℝ) := by rw [← Real.rpow_add hk]; norm_num
  have p2 : k ^ (-(4 / 3) : ℝ) * k ^ (2 / 3 : ℝ) = k ^ (-(2 / 3) : ℝ) := by rw [← Real.rpow_add hk]; norm_num
  have p3 : k ^ (-(4 / 3) : ℝ) * k = k ^ (-(1 / 3) : ℝ) := by
    have := (Real.rpow_add hk (-(4 / 3) : ℝ) 1).symm
    rw [Real.rpow_one] at this
    rw [this]; norm_num
  have p4 : k ^ (-(4 / 3) : ℝ) * k ^ (1 / 3 : ℝ) = k ^ (-1 : ℝ) := by rw [← Real.rpow_add hk]; norm_num
  unfold bufSize
  linear_combination ((c ^ (-(4 / 3) : ℝ) * Real.log c) + (c ^ (-(4 / 3) : ℝ) * Real.log c) * 0) * p1 +
    ((c ^ (-(4 / 3) : ℝ) * Real.log c) * c ^ (-(1 / 3) : ℝ) + lamv * (c ^ (-1 : ℝ) * Real.log c) +
        c ^ (-(5 / 3) : ℝ)) * p2 +
    ((c ^ (-(4 / 3) : ℝ) * Real.log c) * lamv + c ^ (-2 : ℝ)) * p3 + c ^ (-(4 / 3) : ℝ) * p4


lemma buf_sum_le {c lamv kT ν : ℝ} {n0 N : ℕ} (hc : 1 < c) (hlog : 1 ≤ Real.log c) (hν : 0 ≤ ν)
    (hν1 : ν ≤ 1) (hkT : 0 ≤ kT) (hlam : lamv = kT * c ^ (-(2 / 3) : ℝ)) (hN : (N : ℝ) ≤ ν * c) :
    ∑ k ∈ Finset.Ioc n0 N, (k : ℝ) ^ (-(4 / 3) : ℝ) * bufSize c lamv k ≤
      (4 + 3 * ν ^ (1 / 3 : ℝ) * (2 + kT) + 3 / 2 * ν ^ (2 / 3 : ℝ) * (kT + 1)) *
        (c ^ (-(4 / 3) : ℝ) * Real.log c) := by
  have hc0 : 0 < c := by linarith
  set E : ℝ := c ^ (-(4 / 3) : ℝ) * Real.log c with hE
  have hlg : 0 ≤ Real.log c := by linarith
  have hc43 : 0 < c ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos hc0 _
  have hE0 : 0 ≤ E := by positivity
  have hcE : c ^ (-(4 / 3) : ℝ) ≤ E := by
    rw [hE]; nlinarith only [hc43, hlog]
  have hlamn : 0 ≤ lamv := by rw [hlam]; positivity
  set a23 : ℝ := E * c ^ (-(1 / 3) : ℝ) + lamv * (c ^ (-1 : ℝ) * Real.log c) + c ^ (-(5 / 3) : ℝ) with ha23
  set a13 : ℝ := E * lamv + c ^ (-2 : ℝ) with ha13
  have ha23n : 0 ≤ a23 := by rw [ha23]; positivity
  have ha13n : 0 ≤ a13 := by rw [ha13]; positivity
  have hsum : ∑ k ∈ Finset.Ioc n0 N, (k : ℝ) ^ (-(4 / 3) : ℝ) * bufSize c lamv k =
      E * ∑ k ∈ Finset.Ioc n0 N, (k : ℝ) ^ (-2 : ℝ) + a23 * ∑ k ∈ Finset.Ioc n0 N, (k : ℝ) ^ (-(2 / 3) : ℝ) +
        a13 * ∑ k ∈ Finset.Ioc n0 N, (k : ℝ) ^ (-(1 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) * ∑ k ∈ Finset.Ioc n0 N, (k : ℝ) ^ (-1 : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    exact bufSize_mul_pw hc0 hk0
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hN13 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ ν ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := by
    rw [← Real.mul_rpow hν hc0.le]; exact Real.rpow_le_rpow hNn hN (by norm_num)
  have hN23 : (N : ℝ) ^ (2 / 3 : ℝ) ≤ ν ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ) := by
    rw [← Real.mul_rpow hν hc0.le]; exact Real.rpow_le_rpow hNn hN (by norm_num)
  have hlogN : Real.log N ≤ Real.log c := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simpa using hlg
    · exact Real.log_le_log (by exact_mod_cast h) (hN.trans (by nlinarith only [hν1, hc0]))
  have s2 := UpperA5SiteError.sum_inv_sq_le n0 N
  have s23 := sum_two_thirds_le n0 N
  have s13 := sum_third_le n0 N
  have s1 := sum_inv_le n0 N
  have i1 : c ^ (-(1 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hc0]; norm_num
  have i2 : c ^ (-(2 / 3) : ℝ) * (c ^ (-1 : ℝ) * c ^ (1 / 3 : ℝ)) = c ^ (-(4 / 3) : ℝ) := by
    rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]; norm_num
  have i3 : c ^ (-(5 / 3) : ℝ) * c ^ (1 / 3 : ℝ) = c ^ (-(4 / 3) : ℝ) := by rw [← Real.rpow_add hc0]; norm_num
  have i5 : c ^ (-(2 / 3) : ℝ) * c ^ (2 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hc0]; norm_num
  have i6 : c ^ (-2 : ℝ) * c ^ (2 / 3 : ℝ) = c ^ (-(4 / 3) : ℝ) := by rw [← Real.rpow_add hc0]; norm_num
  have t23 : a23 * (3 * (N : ℝ) ^ (1 / 3 : ℝ)) ≤ 3 * ν ^ (1 / 3 : ℝ) * (2 + kT) * E := by
    have h1 : a23 * (3 * (N : ℝ) ^ (1 / 3 : ℝ)) ≤ a23 * (3 * (ν ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hN13]) ha23n
    have h2 : a23 * (3 * (ν ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ))) =
        3 * ν ^ (1 / 3 : ℝ) * (E * (c ^ (-(1 / 3) : ℝ) * c ^ (1 / 3 : ℝ)) +
          kT * Real.log c * (c ^ (-(2 / 3) : ℝ) * (c ^ (-1 : ℝ) * c ^ (1 / 3 : ℝ))) +
          c ^ (-(5 / 3) : ℝ) * c ^ (1 / 3 : ℝ)) := by
      rw [ha23, hlam]; ring
    rw [i1, i2, i3] at h2
    have hν3 : 0 ≤ ν ^ (1 / 3 : ℝ) := Real.rpow_nonneg hν _
    have h3 : 3 * ν ^ (1 / 3 : ℝ) * (E * 1 + kT * Real.log c * c ^ (-(4 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ)) ≤
        3 * ν ^ (1 / 3 : ℝ) * (2 + kT) * E := by
      have : E * 1 + kT * Real.log c * c ^ (-(4 / 3) : ℝ) + c ^ (-(4 / 3) : ℝ) ≤ (2 + kT) * E := by
        have e : kT * Real.log c * c ^ (-(4 / 3) : ℝ) = kT * E := by rw [hE]; ring
        rw [e]; nlinarith only [hcE, hE0]
      calc _ ≤ 3 * ν ^ (1 / 3 : ℝ) * ((2 + kT) * E) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    linarith only [h1, h2, h3]
  have t13 : a13 * (3 / 2 * (N : ℝ) ^ (2 / 3 : ℝ)) ≤ 3 / 2 * ν ^ (2 / 3 : ℝ) * (kT + 1) * E := by
    have h1 : a13 * (3 / 2 * (N : ℝ) ^ (2 / 3 : ℝ)) ≤ a13 * (3 / 2 * (ν ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hN23]) ha13n
    have h2 : a13 * (3 / 2 * (ν ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ))) =
        3 / 2 * ν ^ (2 / 3 : ℝ) * (E * kT * (c ^ (-(2 / 3) : ℝ) * c ^ (2 / 3 : ℝ)) +
          c ^ (-2 : ℝ) * c ^ (2 / 3 : ℝ)) := by
      rw [ha13, hlam]; ring
    rw [i5, i6] at h2
    have hν3 : 0 ≤ ν ^ (2 / 3 : ℝ) := Real.rpow_nonneg hν _
    have h3 : 3 / 2 * ν ^ (2 / 3 : ℝ) * (E * kT * 1 + c ^ (-(4 / 3) : ℝ)) ≤
        3 / 2 * ν ^ (2 / 3 : ℝ) * (kT + 1) * E := by
      have : E * kT * 1 + c ^ (-(4 / 3) : ℝ) ≤ (kT + 1) * E := by nlinarith only [hcE, hE0]
      calc _ ≤ 3 / 2 * ν ^ (2 / 3 : ℝ) * ((kT + 1) * E) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    linarith only [h1, h2, h3]
  have t1 : c ^ (-(4 / 3) : ℝ) * ∑ k ∈ Finset.Ioc n0 N, (k : ℝ) ^ (-1 : ℝ) ≤ 2 * E := by
    have h1 : c ^ (-(4 / 3) : ℝ) * ∑ k ∈ Finset.Ioc n0 N, (k : ℝ) ^ (-1 : ℝ) ≤ c ^ (-(4 / 3) : ℝ) * (1 + Real.log c) :=
      mul_le_mul_of_nonneg_left (s1.trans (by linarith only [hlogN])) hc43.le
    have : c ^ (-(4 / 3) : ℝ) * (1 + Real.log c) ≤ 2 * E := by
      rw [hE]; nlinarith only [hc43, hlog]
    linarith only [h1, this]
  have t2 : E * ∑ k ∈ Finset.Ioc n0 N, (k : ℝ) ^ (-2 : ℝ) ≤ 2 * E := by
    nlinarith only [s2, hE0]
  rw [hsum]
  have u23 := mul_le_mul_of_nonneg_left s23 ha23n
  have u13 := mul_le_mul_of_nonneg_left s13 ha13n
  nlinarith only [t1, t2, t23, t13, u23, u13]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidModelSum.buf_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buf_sum_le


/-- The discrete comparison of the model sum with the midpoint-model sum, from pointwise data. -/
theorem site_model_abstract {N n0 K0 : ℕ} (hK0 : n0 ≤ K0) (hn0 : 1 ≤ n0) {Mw Bflat Bm Cm : ℝ}
    {g mtf Wf : ℝ → ℝ} {m coshm bs : ℕ → ℝ} (hMw : 0 ≤ Mw) (hCm : 0 ≤ Cm) (hBf : 0 ≤ Bflat) (hBm : 0 ≤ Bm)
    (hg : ∀ k ∈ Finset.Icc 2 N, |g k| ≤ Mw)
    (hF : ∀ k ∈ Finset.Icc 2 N, 0 ≤ mtf k * Wf k ∧ mtf k * Wf k ≤ Bflat)
    (hB : ∀ k ∈ Finset.Ioc n0 N, 0 ≤ m k * coshm k ∧ m k * coshm k ≤ Bm)
    (hid : ∀ k ∈ Finset.Ioc K0 N, 0 ≤ Wf k ∧ Wf k ≤ coshm k ∧ 0 ≤ m k ∧ 0 ≤ mtf k ∧
      |m k - mtf k| ≤ Cm * (k : ℝ) ^ (-2 : ℝ) * mtf k ∧ mtf k ≤ 2 * m k ∧
      m k * (coshm k - Wf k) ≤ bs k) :
    |(∑ k ∈ Finset.Icc 2 N, g k * (mtf k * Wf k)) - ∑ k ∈ Finset.Ioc n0 N, g k * (m k * coshm k)| ≤
      (K0 + 1) * (Mw * Bflat) + (K0 + 1) * (Mw * Bm) + Mw * ∑ k ∈ Finset.Ioc K0 N, bs k +
        4 * Mw * Cm * Bm := by
  have hsub1 : Finset.Ioc K0 N ⊆ Finset.Icc 2 N := fun k hk => by
    rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Icc]; omega
  have hsub2 : Finset.Ioc K0 N ⊆ Finset.Ioc n0 N := fun k hk => by
    rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Ioc]; omega
  have e1 := Finset.sum_sdiff hsub1 (f := fun k : ℕ => g k * (mtf k * Wf k))
  have e2 := Finset.sum_sdiff hsub2 (f := fun k : ℕ => g k * (m k * coshm k))
  have c1 : ((Finset.Icc 2 N) \ (Finset.Ioc K0 N)).card ≤ K0 + 1 := by
    refine (Finset.card_le_card (t := Finset.range (K0 + 1)) fun k hk => ?_).trans (by simp)
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc] at hk
    rw [Finset.mem_range]; omega
  have c2 : ((Finset.Ioc n0 N) \ (Finset.Ioc K0 N)).card ≤ K0 + 1 := by
    refine (Finset.card_le_card (t := Finset.range (K0 + 1)) fun k hk => ?_).trans (by simp)
    rw [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_Ioc] at hk
    rw [Finset.mem_range]; omega
  have d1 : |∑ k ∈ (Finset.Icc 2 N) \ (Finset.Ioc K0 N), g k * (mtf k * Wf k)| ≤ (K0 + 1) * (Mw * Bflat) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Mw * Bflat) fun k hk => ?_).trans ?_
    · have hk' := (Finset.mem_sdiff.mp hk).1
      obtain ⟨h0, h1⟩ := hF k hk'
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul (hg k hk') h1 h0 hMw
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast c1) (mul_nonneg hMw hBf)
  have d2 : |∑ k ∈ (Finset.Ioc n0 N) \ (Finset.Ioc K0 N), g k * (m k * coshm k)| ≤ (K0 + 1) * (Mw * Bm) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Mw * Bm) fun k hk => ?_).trans ?_
    · have hk' := (Finset.mem_sdiff.mp hk).1
      have hk2 : k ∈ Finset.Icc 2 N := by
        rw [Finset.mem_Ioc] at hk'; rw [Finset.mem_Icc]; omega
      obtain ⟨h0, h1⟩ := hB k hk'
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul (hg k hk2) h1 h0 hMw
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast c2) (mul_nonneg hMw hBm)
  have hpt : ∀ k ∈ Finset.Ioc K0 N, |g k * (mtf k * Wf k) - g k * (m k * coshm k)| ≤
      Mw * bs k + 2 * Mw * Cm * Bm * (k : ℝ) ^ (-2 : ℝ) := by
    intro k hk
    obtain ⟨hW0, hWc, hm0, hmt0, hmm, hmt2, hbs⟩ := hid k hk
    have hk2 : k ∈ Finset.Icc 2 N := hsub1 hk
    have hkB := hB k (hsub2 hk)
    have hc0 : 0 ≤ coshm k := by
      by_contra h
      push Not at h
      have := hW0.trans hWc
      linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg k) _
    have hdiff : mtf k * Wf k - m k * coshm k = -(m k * (coshm k - Wf k)) - (m k - mtf k) * Wf k := by ring
    have hb1 : 0 ≤ m k * (coshm k - Wf k) := mul_nonneg hm0 (by linarith only [hWc])
    have hb2 : |(m k - mtf k) * Wf k| ≤ 2 * Cm * Bm * (k : ℝ) ^ (-2 : ℝ) := by
      rw [abs_mul, abs_of_nonneg hW0]
      calc |m k - mtf k| * Wf k ≤ Cm * (k : ℝ) ^ (-2 : ℝ) * mtf k * Wf k :=
            mul_le_mul_of_nonneg_right hmm hW0
        _ = Cm * (k : ℝ) ^ (-2 : ℝ) * (mtf k * Wf k) := by ring
        _ ≤ Cm * (k : ℝ) ^ (-2 : ℝ) * (2 * (m k * coshm k)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCm hk0)
            nlinarith only [mul_le_mul hmt2 hWc hW0 (by positivity : (0 : ℝ) ≤ 2 * m k)]
        _ ≤ Cm * (k : ℝ) ^ (-2 : ℝ) * (2 * Bm) :=
            mul_le_mul_of_nonneg_left (by linarith only [hkB.2]) (mul_nonneg hCm hk0)
        _ = 2 * Cm * Bm * (k : ℝ) ^ (-2 : ℝ) := by ring
    have : |mtf k * Wf k - m k * coshm k| ≤ bs k + 2 * Cm * Bm * (k : ℝ) ^ (-2 : ℝ) := by
      rw [hdiff]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_of_nonneg hb1]
      linarith only [hbs, hb2]
    calc |g k * (mtf k * Wf k) - g k * (m k * coshm k)| = |g k| * |mtf k * Wf k - m k * coshm k| := by
          rw [← mul_sub, abs_mul]
      _ ≤ Mw * (bs k + 2 * Cm * Bm * (k : ℝ) ^ (-2 : ℝ)) := mul_le_mul (hg k hk2) this (abs_nonneg _) hMw
      _ = _ := by ring
  have d3 : |∑ k ∈ Finset.Ioc K0 N, (g k * (mtf k * Wf k) - g k * (m k * coshm k))| ≤
      Mw * ∑ k ∈ Finset.Ioc K0 N, bs k + 4 * Mw * Cm * Bm := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have := UpperA5SiteError.sum_inv_sq_le K0 N
    have h0 : 0 ≤ 2 * Mw * Cm * Bm := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this h0]
  have hsplit : (∑ k ∈ Finset.Icc 2 N, g k * (mtf k * Wf k)) - ∑ k ∈ Finset.Ioc n0 N, g k * (m k * coshm k) =
      (∑ k ∈ (Finset.Icc 2 N) \ (Finset.Ioc K0 N), g k * (mtf k * Wf k)) -
        (∑ k ∈ (Finset.Ioc n0 N) \ (Finset.Ioc K0 N), g k * (m k * coshm k)) +
        ∑ k ∈ Finset.Ioc K0 N, (g k * (mtf k * Wf k) - g k * (m k * coshm k)) := by
    rw [Finset.sum_sub_distrib]; linarith only [e1, e2]
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add d1 d2)) d3).trans (le_of_eq ?_)
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidModelSum.site_model_abstract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_model_abstract

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5MidModelSum
