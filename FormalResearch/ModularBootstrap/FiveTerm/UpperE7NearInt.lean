module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7NearPt
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7NearCover
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Integrable
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Amp
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7CellPairRef
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TipArg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7XiDeriv

/-!
# FIVE-U package E7, part 69: the integral of the near-site term over the right part of the window (E7.9, `nearSite_int`)

The near-site term of the integral clause is `Nf = ∑_n 1_{Y_n} G_n` with `Y_n` the `σ̂`-preimage of the Airy cell of `a_n`
(`n = 1`: the start region below its right end) and `G_n = ∑_{m ∈ {n-1,n,n+1}} C_n · nearN(ε'_m, x - χ̃_m)`; it dominates `|XiDet_{n'}|`
for the `x`-cell index `n'` of `x` (`cell_relation`).  The integral is bounded cell by cell by `sup · vol(Y_n)`
(`indicator_integral_le`, `sum_cells_le`); `near_pt` gives `sup ≤ K(λ p² + λ√λ p + λ²)`, `p = n^{-1/3}`, and `vol(Y_n) ≤ 20 λ p/κ`
(bi-Lipschitz `σ̂`).  Summing, `∑_n ≲ λ²(1 + log N)` (`sum_inv_le_one_add_log`, `sum_rpow_neg_third_le`,
`sum_rpow_neg_two_thirds_le` with `λ N^{2/3} ≤ 1`).  Class: proved.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.Special


lemma vol_le_of_diam {Y : Set ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h : ∀ x ∈ Y, ∀ y ∈ Y, |x - y| ≤ ℓ) :
    volume Y ≤ ENNReal.ofReal ℓ := by
  refine (Real.volume_le_diam Y).trans ?_
  exact Metric.ediam_le_of_forall_dist_le fun x hx y hy => by rw [Real.dist_eq]; exact h x hx y hy

lemma indicator_integral_le {a b : ℝ} (hab : a ≤ b) {Y Z : Set ℝ} (hY : MeasurableSet Y) (hZ : Z.Finite)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a b)) {Q ℓ : ℝ} (hQ : 0 ≤ Q) (hℓ0 : 0 ≤ ℓ) (hℓ : volume Y ≤ ENNReal.ofReal ℓ)
    (hb : ∀ x ∈ Icc a b, x ∈ Y → x ∉ Z → F x ≤ Q) :
    IntervalIntegrable (Y.indicator F) volume a b ∧ ∫ x in a..b, Y.indicator F x ≤ Q * ℓ := by
  have hFi : IntegrableOn F (Icc a b) := hF.integrableOn_Icc
  have hint : IntervalIntegrable (Y.indicator F) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (hFi.indicator hY).mono_set Ioc_subset_Icc_self
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_of_le hab]
  have hYfin : volume (Y ∩ Ioc a b) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono inter_subset_right) ?_
    simp
  have hg : Integrable (Y.indicator (fun _ => Q)) (volume.restrict (Ioc a b)) := by
    rw [integrable_indicator_iff hY]
    refine integrableOn_const ?_ 
    rw [Measure.restrict_apply hY]; 
    exact hYfin.ne
  have hf : Integrable (Y.indicator F) (volume.restrict (Ioc a b)) := hint.1 |> fun h => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint; exact hint
  have hae : ∀ᵐ x ∂(volume.restrict (Ioc a b)), Y.indicator F x ≤ Y.indicator (fun _ => Q) x := by
    have hZae : ∀ᵐ x ∂(volume.restrict (Ioc a b)), x ∉ Z :=
      ae_restrict_of_ae (hZ.countable.ae_notMem volume)
    filter_upwards [hZae, ae_restrict_mem measurableSet_Ioc] with x hxZ hx
    by_cases hxY : x ∈ Y
    · rw [indicator_of_mem hxY, indicator_of_mem hxY]
      exact hb x (Ioc_subset_Icc_self hx) hxY hxZ
    · rw [indicator_of_notMem hxY, indicator_of_notMem hxY]
  refine (integral_mono_ae hf hg hae).trans ?_
  rw [integral_indicator_const _ hY]
  simp only [smul_eq_mul]
  rw [Measure.real, Measure.restrict_apply hY]
  have h1 : (volume (Y ∩ Ioc a b)).toReal ≤ ℓ := by
    have := measure_mono (μ := volume) (inter_subset_left : Y ∩ Ioc a b ⊆ Y)
    have h2 := this.trans hℓ
    calc _ ≤ (ENNReal.ofReal ℓ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
      _ = ℓ := ENNReal.toReal_ofReal hℓ0
  nlinarith [h1, hQ]

lemma sum_cells_le {a b : ℝ} (hab : a ≤ b) {Z : Set ℝ} (hZ : Z.Finite) (S : Finset ℕ) {Y : ℕ → Set ℝ}
    (hY : ∀ n ∈ S, MeasurableSet (Y n)) {H : ℕ → ℝ → ℝ} (hH : ∀ n ∈ S, ContinuousOn (H n) (Icc a b))
    {Q ℓ : ℕ → ℝ} (hQ : ∀ n ∈ S, 0 ≤ Q n) (hℓ0 : ∀ n ∈ S, 0 ≤ ℓ n) (hℓ : ∀ n ∈ S, volume (Y n) ≤ ENNReal.ofReal (ℓ n))
    (hb : ∀ n ∈ S, ∀ x ∈ Icc a b, x ∈ Y n → x ∉ Z → H n x ≤ Q n) :
    IntervalIntegrable (fun x => ∑ n ∈ S, (Y n).indicator (H n) x) volume a b ∧
      ∫ x in a..b, ∑ n ∈ S, (Y n).indicator (H n) x ≤ ∑ n ∈ S, Q n * ℓ n := by
  have h := fun n (hn : n ∈ S) => indicator_integral_le hab (hY n hn) hZ (hH n hn) (hQ n hn) (hℓ0 n hn) (hℓ n hn) (hb n hn)
  have hsum : IntervalIntegrable (fun x => ∑ n ∈ S, (Y n).indicator (H n) x) volume a b := by
    have := IntervalIntegrable.sum S fun n hn => (h n hn).1
    convert this using 1
    ext x; simp [Finset.sum_apply]
  refine ⟨hsum, ?_⟩
  have e2 : ∫ x in a..b, ∑ n ∈ S, (Y n).indicator (H n) x = ∑ n ∈ S, ∫ x in a..b, (Y n).indicator (H n) x := by
    exact intervalIntegral.integral_finsetSum fun n hn => (h n hn).1
  rw [e2]
  exact Finset.sum_le_sum fun n hn => (h n hn).2


lemma rpow_two_third_step (n : ℕ) :
    ((n : ℝ) + 1) ^ (-(1 / 3) : ℝ) ≤ 3 / 2 * (((n : ℝ) + 1) ^ (2 / 3 : ℝ) - (n : ℝ) ^ (2 / 3 : ℝ)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb := _root_.rpow_one_add_le_one_add_mul_self (s := -(1 / ((n : ℝ) + 1))) (p := 2 / 3)
    (by rw [neg_le_neg_iff]; exact (div_le_one hn1).mpr (by linarith)) (by norm_num) (by norm_num)
  have e1 : (1 : ℝ) + -(1 / ((n : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by field_simp; ring
  rw [e1, Real.div_rpow hn0 hn1.le] at hb
  have e2 : ((n : ℝ) + 1) ^ (-(1 / 3) : ℝ) = ((n : ℝ) + 1) ^ (2 / 3 : ℝ) / ((n : ℝ) + 1) := by
    rw [show (-(1 / 3) : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub hn1, Real.rpow_one]
  have hq : 0 < ((n : ℝ) + 1) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn1 _
  rw [div_le_iff₀ hq] at hb
  have h3 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * (1 + 2 / 3 * -(1 / ((n : ℝ) + 1))) := by
    rw [mul_comm]; exact hb
  have e3 : ((n : ℝ) + 1) ^ (2 / 3 : ℝ) * (1 + 2 / 3 * -(1 / ((n : ℝ) + 1))) =
      ((n : ℝ) + 1) ^ (2 / 3 : ℝ) - 2 / 3 * (((n : ℝ) + 1) ^ (2 / 3 : ℝ) / ((n : ℝ) + 1)) := by
    field_simp
    ring
  rw [e3] at h3
  rw [e2]
  linarith only [h3]

lemma sum_rpow_neg_third_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((k : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) ≤ 3 / 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have := rpow_two_third_step n
    push_cast
    linarith only [ih, this]

lemma sum_inv_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℕ) : ℝ) ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : Real.log ((n : ℝ) / ((n : ℝ) + 1)) ≤ (n : ℝ) / ((n : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hn0.ne' (by positivity)] at h1
    have e : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by field_simp; ring
    push_cast
    linarith only [ih, h1, e]

lemma rpow_third_sq (k : ℕ) : ((k : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 = (k : ℝ) ^ (-(2 / 3) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]; norm_num

lemma rpow_third_cube (k : ℕ) (hk : 1 ≤ k) : ((k : ℝ) ^ (-(1 / 3) : ℝ)) ^ 3 = 1 / (k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
  norm_num [Real.rpow_neg_one]

/-- The cell budget `∑_n Q_n ℓ_n ≲ λ² (1 + log N)`. -/
lemma sum_Q_le {Kp Ks κ L : ℝ} {N : ℕ} (hN : 2 ≤ N) (hKp : 0 ≤ Kp) (hKs : 0 ≤ Ks) (hκ : 0 < κ) (hL : 0 < L)
    (hLN : L * (N : ℝ) ^ (2 / 3 : ℝ) ≤ 1) :
    ∑ n ∈ Finset.Icc 1 N, (if n = 1 then Ks * L else 3 * Kp * (L * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + L * √L * (n : ℝ) ^ (-(1 / 3) : ℝ) + L ^ 2)) *
      (if n = 1 then 19 * L / κ else 20 * L * (n : ℝ) ^ (-(1 / 3) : ℝ) / κ) ≤
    (19 * Ks / κ + 60 * Kp / κ * 6) * L ^ 2 * (1 + Real.log N) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hL1 : L ≤ 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
    nlinarith
  have hsL : √L * (N : ℝ) ^ (1 / 3 : ℝ) ≤ 1 := by
    have h1 : (√L * (N : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = L * (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hL.le, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
    have h0 : 0 ≤ √L * (N : ℝ) ^ (1 / 3 : ℝ) := by positivity
    by_contra h; push Not at h
    nlinarith
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  set R : ℝ := L * √L with hR
  have hR0 : 0 ≤ R := by positivity
  -- terms n ≥ 2
  have hterm : ∀ n ∈ Finset.Icc 2 N,
      (if n = 1 then Ks * L else 3 * Kp * (L * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + L * √L * (n : ℝ) ^ (-(1 / 3) : ℝ) + L ^ 2)) *
      (if n = 1 then 19 * L / κ else 20 * L * (n : ℝ) ^ (-(1 / 3) : ℝ) / κ) ≤
      60 * Kp / κ * (L ^ 2 * (1 / (n : ℝ)) + L * R * (n : ℝ) ^ (-(2 / 3) : ℝ) + L ^ 3 * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by
    intro n hn
    have hn2 := (Finset.mem_Icc.1 hn).1
    have hn1 : n ≠ 1 := by omega
    rw [if_neg hn1, if_neg hn1]
    have h3 := rpow_third_cube n (by omega)
    have h2 := rpow_third_sq n
    set p : ℝ := (n : ℝ) ^ (-(1 / 3) : ℝ) with hp
    have e : 3 * Kp * (L * p ^ 2 + L * √L * p + L ^ 2) * (20 * L * p / κ) =
        60 * Kp / κ * (L ^ 2 * p ^ 3 + L * R * p ^ 2 + L ^ 3 * p) := by rw [hR]; field_simp; ring
    rw [e, h3, h2]
  have hsum2 : ∑ n ∈ Finset.Icc 2 N, (if n = 1 then Ks * L else 3 * Kp * (L * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + L * √L * (n : ℝ) ^ (-(1 / 3) : ℝ) + L ^ 2)) *
      (if n = 1 then 19 * L / κ else 20 * L * (n : ℝ) ^ (-(1 / 3) : ℝ) / κ) ≤
      ∑ n ∈ Finset.Icc 2 N, 60 * Kp / κ * (L ^ 2 * (1 / (n : ℝ)) + L * R * (n : ℝ) ^ (-(2 / 3) : ℝ) + L ^ 3 * (n : ℝ) ^ (-(1 / 3) : ℝ)) :=
    Finset.sum_le_sum hterm
  have hext : ∑ n ∈ Finset.Icc 2 N, 60 * Kp / κ * (L ^ 2 * (1 / (n : ℝ)) + L * R * (n : ℝ) ^ (-(2 / 3) : ℝ) + L ^ 3 * (n : ℝ) ^ (-(1 / 3) : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 N, 60 * Kp / κ * (L ^ 2 * (1 / (n : ℝ)) + L * R * (n : ℝ) ^ (-(2 / 3) : ℝ) + L ^ 3 * (n : ℝ) ^ (-(1 / 3) : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => ?_)
    · simp only [Finset.mem_Icc] at hn ⊢; omega
    · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have := Real.rpow_nonneg this (-(2 / 3) : ℝ)
      have := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 3) : ℝ)
      positivity
  have hS1 := sum_inv_le_one_add_log N hN1
  have hS2 := sum_rpow_neg_two_thirds_le N
  have hS3 := sum_rpow_neg_third_le N
  have hfull : ∑ n ∈ Finset.Icc 1 N, 60 * Kp / κ * (L ^ 2 * (1 / (n : ℝ)) + L * R * (n : ℝ) ^ (-(2 / 3) : ℝ) + L ^ 3 * (n : ℝ) ^ (-(1 / 3) : ℝ)) =
      60 * Kp / κ * (L ^ 2 * ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) + L * R * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(2 / 3) : ℝ) +
        L ^ 3 * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 / 3) : ℝ)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hLR : L * R * (3 * (N : ℝ) ^ (1 / 3 : ℝ)) ≤ 3 * L ^ 2 := by
    have : L * R * (3 * (N : ℝ) ^ (1 / 3 : ℝ)) = 3 * L ^ 2 * (√L * (N : ℝ) ^ (1 / 3 : ℝ)) := by rw [hR]; ring
    rw [this]
    nlinarith [sq_nonneg L, mul_le_mul_of_nonneg_left hsL (by positivity : (0:ℝ) ≤ 3 * L ^ 2)]
  have hL3 : L ^ 3 * (3 / 2 * (N : ℝ) ^ (2 / 3 : ℝ)) ≤ 3 / 2 * L ^ 2 := by
    have : L ^ 3 * (3 / 2 * (N : ℝ) ^ (2 / 3 : ℝ)) = 3 / 2 * L ^ 2 * (L * (N : ℝ) ^ (2 / 3 : ℝ)) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hLN (by positivity : (0:ℝ) ≤ 3 / 2 * L ^ 2)]
  have hK60 : 0 ≤ 60 * Kp / κ := by positivity
  have hmid : L ^ 2 * ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) + L * R * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(2 / 3) : ℝ) +
        L ^ 3 * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ 6 * L ^ 2 * (1 + Real.log N) := by
    have a1 := mul_le_mul_of_nonneg_left hS1 (sq_nonneg L)
    have a2 := mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ L * R)
    have a3 := mul_le_mul_of_nonneg_left hS3 (by positivity : (0 : ℝ) ≤ L ^ 3)
    nlinarith [mul_nonneg (sq_nonneg L) hlog]
  have hfin := mul_le_mul_of_nonneg_left hmid hK60
  have hone : (if (1 : ℕ) = 1 then Ks * L else 3 * Kp * (L * (((1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + L * √L * ((1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) + L ^ 2)) *
      (if (1 : ℕ) = 1 then 19 * L / κ else 20 * L * ((1 : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) / κ) = 19 * Ks / κ * L ^ 2 := by
    simp only [if_true]; field_simp
  rw [hone]
  have hK19 : 0 ≤ 19 * Ks / κ := by positivity
  nlinarith [mul_nonneg hK19 (mul_nonneg (sq_nonneg L) hlog), hfin, hsum2, hext, hfull, mul_nonneg hK19 (sq_nonneg L)]

theorem start_pt (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce Cn Cw : ℝ) (hCn : 0 ≤ Cn) (hCw : 0 ≤ Cw) :
    ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c → 2 ≤ Nsplit P.toCutoffParams c →
      ∀ x : ℝ, xiStar ≤ x → x ≤ xsplit P.toCutoffParams c →
      kappaComb * sigmaHat P.toCutoffParams c x ≤ (|airyZero 1| + |airyZero 2|) / 2 →
      x ≠ chiTilde P.toCutoffParams c ((2 : ℕ) : ℝ) → ∀ Wv : ℝ, 0 ≤ Wv → Wv ≤ Cw →
        Wv * (Cn * nearN (epsPrime P c 2) (x - chiTilde P.toCutoffParams c ((2 : ℕ) : ℝ))) *
          deriv (sigmaHat P.toCutoffParams c) x ≤ K * lam c := by
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := hν
  have hκ := kappaComb_pos
  obtain ⟨Bd, c1b, hBd1, hc1b, hbil⟩ := sigmaHat_bilip P.toCutoffParams hν'
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  obtain ⟨c1u, hc1u, hU⟩ := uSite_eq_chart P.toCutoffParams hν'
  have hBd0 : 0 < Bd := by linarith
  refine ⟨Cw * Cn * Bd * E * (1 + 5 * kappaComb * Bd / 4), max (max c1b c1s) (max c1u 1), by positivity,
    le_max_of_le_right (le_max_right _ _), ?_⟩
  intro c hc hH hN2 x hx1 hx2 hv hxm Wv hW0 hWC
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcb, hcs⟩, hcu, hc1⟩ := hc
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := lam_pos7 hc0
  obtain ⟨hL1, hdata⟩ := hsd c hcs hH.1 hH.2.1 hH.2.2
  set N := Nsplit P.toCutoffParams c with hN
  have hXs : xsplit P.toCutoffParams c ≤ xiStar + 1 := (hdata N (by omega) (by omega)).1.2
  have hxI : x ∈ Icc xiStar (xiStar + 1) := ⟨hx1, hx2.trans hXs⟩
  obtain ⟨hy, -, he0, he8, heE, -⟩ := hdata 2 le_rfl (by omega)
  have hs2 : kappaComb * sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c ((2 : ℕ) : ℝ)) = |airyZero 2| := by
    have h1 := hU c hcu 2 le_rfl (by omega)
    have h2 : uSite P.toCutoffParams c 2 = airyZero 2 := by unfold uSite; exact if_pos (by omega)
    rw [h2] at h1
    rw [abs_of_neg (airyZero_neg 2)]; linarith
  obtain ⟨hbl, hder⟩ := hbil c hcb
  have hdx : 0 ≤ deriv (sigmaHat P.toCutoffParams c) x ∧ deriv (sigmaHat P.toCutoffParams c) x * lam c ≤ Bd := by
    obtain ⟨h1, h2, h3⟩ := hder x hxI
    rw [h1.deriv]
    refine ⟨by
      have : 0 < 1 / (4 * lam c) := by positivity
      linarith, ?_⟩
    rw [div_mul_cancel₀ _ hl0.ne']
    exact (div_le_div_iff_of_pos_right hl0).1 h3
  set e := epsPrime P c 2 with he
  set t := |x - chiTilde P.toCutoffParams c ((2 : ℕ) : ℝ)| with ht
  have ht0 : 0 < t := abs_pos.2 (sub_ne_zero.2 hxm)
  have hΔ := (hbl x hxI _ hy).2
  -- κ |σ̂ x - σ̂ χ̃_2| ≥ 4/5
  have h1 := airyZero_one
  have h2 := airyZero_two
  have ha1 : |airyZero 1| = -airyZero 1 := abs_of_neg (airyZero_neg 1)
  have ha2 : |airyZero 2| = -airyZero 2 := abs_of_neg (airyZero_neg 2)
  have hgap : 4 / 5 ≤ kappaComb * |sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c ((2 : ℕ) : ℝ))| := by
    have : kappaComb * (sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c ((2 : ℕ) : ℝ)) - sigmaHat P.toCutoffParams c x) ≤
        kappaComb * |sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c ((2 : ℕ) : ℝ))| := by
      rw [← abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) hκ.le
    have e2 : kappaComb * (sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c ((2 : ℕ) : ℝ)) - sigmaHat P.toCutoffParams c x) =
        |airyZero 2| - kappaComb * sigmaHat P.toCutoffParams c x := by rw [mul_sub, hs2]
    rw [e2, ha2] at this
    rw [ha1, ha2] at hv
    norm_num at h1 h2
    have h11 := h1.1
    have h22 := h2.2
    generalize kappaComb * sigmaHat P.toCutoffParams c x = A at this hv
    generalize kappaComb * |sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c ((2 : ℕ) : ℝ))| = D at this ⊢
    generalize airyZero 1 = a1 at h11 hv
    generalize airyZero 2 = a2 at h22 hv this
    linarith
  have ht5 : 4 * lam c ≤ t * (5 * kappaComb * Bd) := by
    have h3 := mul_le_mul_of_nonneg_left hΔ hκ.le
    have e : kappaComb * (Bd / lam c * t) * lam c = kappaComb * Bd * t := by field_simp
    have h4 := mul_le_mul_of_nonneg_right (hgap.trans h3) hl0.le
    rw [e] at h4
    nlinarith only [h4]
  -- nearN bound
  have hN0 : 0 ≤ e ^ 2 + e ^ 2 / (t + e) := by positivity
  have hnear : (e ^ 2 + e ^ 2 / (t + e)) * lam c ≤ E * lam c ^ 4 + (5 * kappaComb * Bd * E / 4) * lam c ^ 3 := by
    have hts : 0 < t + e := by linarith
    have h1 : e ^ 2 / (t + e) ≤ e ^ 2 / t := div_le_div_of_nonneg_left (sq_nonneg e) ht0 (by linarith)
    have h2 : e ^ 2 / t ≤ (E * lam c ^ 3) / t := div_le_div_of_nonneg_right heE ht0.le
    have h3 : (E * lam c ^ 3) / t * lam c ≤ (5 * kappaComb * Bd * E / 4) * lam c ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ht0]
      have := mul_le_mul_of_nonneg_left ht5 (by positivity : 0 ≤ E * lam c ^ 3)
      nlinarith only [this]
    have h4 : (e ^ 2 + e ^ 2 / (t + e)) * lam c ≤ (E * lam c ^ 3 + (E * lam c ^ 3) / t) * lam c :=
      mul_le_mul_of_nonneg_right (add_le_add heE (h1.trans h2)) hl0.le
    nlinarith only [h4, h3]
  have hmain : (Wv * (Cn * (e ^ 2 + e ^ 2 / (t + e))) * deriv (sigmaHat P.toCutoffParams c) x) * lam c ^ 2 ≤
      Cw * Cn * ((E * lam c ^ 4 + (5 * kappaComb * Bd * E / 4) * lam c ^ 3) * Bd) := by
    have e1 : (Wv * (Cn * (e ^ 2 + e ^ 2 / (t + e))) * deriv (sigmaHat P.toCutoffParams c) x) * lam c ^ 2 =
        (Wv * Cn) * (((e ^ 2 + e ^ 2 / (t + e)) * lam c) * (deriv (sigmaHat P.toCutoffParams c) x * lam c)) := by ring
    rw [e1]
    have h1 : Wv * Cn ≤ Cw * Cn := mul_le_mul_of_nonneg_right hWC hCn
    have h2 := mul_le_mul hnear hdx.2 (by have := hdx.1; positivity) (by positivity)
    exact mul_le_mul h1 h2 (by have := hdx.1; positivity) (by positivity)
  have hL2 : 0 < lam c ^ 2 := by positivity
  have hfin : (Wv * (Cn * (e ^ 2 + e ^ 2 / (t + e))) * deriv (sigmaHat P.toCutoffParams c) x) * lam c ^ 2 ≤
      (Cw * Cn * Bd * E * (1 + 5 * kappaComb * Bd / 4) * lam c) * lam c ^ 2 := by
    refine hmain.trans ?_
    have hl1 : lam c ≤ 1 := hL1
    have hl4 : lam c ^ 4 ≤ lam c ^ 3 := by
      have : lam c ^ 4 = lam c ^ 3 * lam c := by ring
      nlinarith only [this, hl1, pow_pos hl0 3]
    have hcc : 0 ≤ Cw * Cn * Bd := by positivity
    have h5 : E * lam c ^ 4 + (5 * kappaComb * Bd * E / 4) * lam c ^ 3 ≤ E * (1 + 5 * kappaComb * Bd / 4) * lam c ^ 3 := by
      nlinarith only [mul_le_mul_of_nonneg_left hl4 hE]
    have h6 := mul_le_mul_of_nonneg_left h5 hcc
    have e2 : (Cw * Cn * Bd * E * (1 + 5 * kappaComb * Bd / 4) * lam c) * lam c ^ 2 =
        Cw * Cn * Bd * (E * (1 + 5 * kappaComb * Bd / 4) * lam c ^ 3) := by ring
    rw [e2]
    nlinarith only [h6, hBd0]
  exact le_of_mul_le_mul_right hfin hL2



lemma nearN_cont {e χ : ℝ} (he : 0 < e) : Continuous (fun x : ℝ => nearN e (x - χ)) := by
  unfold nearN
  refine continuous_const.add (continuous_const.div ((continuous_abs.comp (continuous_id.sub continuous_const)).add continuous_const) fun x => ?_)
  have : 0 ≤ |x - χ| := abs_nonneg _
  exact ne_of_gt (by linarith)

/-- The `v`-interval of the Airy cell of `a_n` (`n = 1`: everything below its right end). -/
def cellT (n : ℕ) : Set ℝ :=
  {v | (n = 1 ∨ (|airyZero (n - 1)| + |airyZero n|) / 2 ≤ v) ∧ v ≤ (|airyZero n| + |airyZero (n + 1)|) / 2}

/-- The `σ̂`-preimage of the Airy cell `n` in the window `[ξ_*, x_split]`. -/
noncomputable def cellSet (P : CutoffParams) (c : ℝ) (n : ℕ) : Set ℝ :=
  Icc xiStar (xsplit P c) ∩ (fun x => kappaComb * sigmaHat P c x) ⁻¹' cellT n

lemma cellT_closed (n : ℕ) : IsClosed (cellT n) := by
  by_cases h : n = 1
  · subst h
    have : cellT 1 = Iic ((|airyZero 1| + |airyZero (1 + 1)|) / 2) := by
      ext v; simp [cellT]
    rw [this]; exact isClosed_Iic
  · have : cellT n = Icc ((|airyZero (n - 1)| + |airyZero n|) / 2) ((|airyZero n| + |airyZero (n + 1)|) / 2) := by
      ext v; simp [cellT, h]
    rw [this]; exact isClosed_Icc

/-- The near-site density on the cell `n`: `C_n ∑_{m ∈ {n-1,n,n+1}} nearN(ε'_m, x - χ̃_m)`. -/
noncomputable def nearG (P : UpperParams) (c Cn : ℝ) (N n : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 2 N).filter (fun m => m = n ∨ m + 1 = n ∨ m = n + 1),
    Cn * nearN (epsPrime P c m) (x - chiTilde P.toCutoffParams c (m : ℝ))

/-- The near-site term of the integral clause. -/
noncomputable def nearNf (P : UpperParams) (c Cn : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (cellSet P.toCutoffParams c n).indicator (nearG P c Cn N n) x

set_option maxHeartbeats 1600000 in
theorem nearSite_int (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce Cs Cw : ℝ) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) :
    ∃ Cn K c1 : ℝ, 0 ≤ Cn ∧ 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHyps P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - uSite P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      ∀ d : ℝ, |d| ≤ 1 / 100 → (∀ s : ℝ, ‖Wtip P c d ((-(kappaComb * s) : ℝ) : ℂ)‖ ≤ Cw) →
      ∀ Z : Set ℝ, Z.Finite →
      (∀ x : ℝ, xiStar ≤ x → x ≤ xsplit P.toCutoffParams c → x ∉ Z →
        (∀ k : ℕ, 1 ≤ k → -(kappaComb * sigmaHat P.toCutoffParams c x) ≠ airyZero k) ∧
        ∀ m : ℕ, 2 ≤ m → m ≤ Nsplit P.toCutoffParams c → x ≠ chiTilde P.toCutoffParams c (m : ℝ)) →
      IntervalIntegrable (fun x => ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ *
          nearNf P c Cn (Nsplit P.toCutoffParams c) x * deriv (sigmaHat P.toCutoffParams c) x) volume xiStar
          (xsplit P.toCutoffParams c) ∧
      (∀ x : ℝ, xiStar ≤ x → x ≤ xsplit P.toCutoffParams c → x ∉ Z → ∀ n' : ℕ, 2 ≤ n' →
        n' ≤ Nsplit P.toCutoffParams c →
        (2 < n' → chiTilde P.toCutoffParams c ((n' : ℝ) - 1 / 2) ≤ x) →
        x ≤ chiTilde P.toCutoffParams c ((n' : ℝ) + 1 / 2) →
        |XiDet P c n' x| ≤ nearNf P c Cn (Nsplit P.toCutoffParams c) x) ∧
      ∫ x in xiStar..xsplit P.toCutoffParams c, ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ *
          nearNf P c Cn (Nsplit P.toCutoffParams c) x * deriv (sigmaHat P.toCutoffParams c) x ≤
        K * lam c ^ 2 * (1 + Real.log (Nsplit P.toCutoffParams c)) := by
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := hν
  have hκ := kappaComb_pos
  have hν0 := P.ν0_pos
  obtain ⟨ρe, Cn, c1e, hρe, hρeξ, hCn, hc1e, henv⟩ := xiDet_nearsite_env P hν (Ce := Ce)
  obtain ⟨Kp, c1p, hKp, hc1p, hpt⟩ := near_pt P hν Ce Cs Cn hCs hCn
  obtain ⟨Ks, c1st, hKs, hc1st, hst⟩ := start_pt P hν Ce Cn Cw hCn hCw
  obtain ⟨Bd, c1b, hBd1, hc1b, hbil⟩ := sigmaHat_bilip P.toCutoffParams hν'
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsd⟩ := xiDet_site_data P hν (Ce := Ce)
  obtain ⟨c1u, hc1u, hU⟩ := uSite_eq_chart P.toCutoffParams hν'
  obtain ⟨c1m, hc1m, hχm⟩ := UpperE8.chiTilde_mono P.toCutoffParams hν'
  obtain ⟨ρm, c1n, hρm, hρmξ, hc1n, hσle⟩ := sigmaHat_le_iff P.toCutoffParams
  obtain ⟨c1w, hc1w, hwc⟩ := UpperA4Cell.window_cell P.toCutoffParams hν'
  obtain ⟨c1x, hc1x, hxarg⟩ := airyArg_xiStar_le P.toCutoffParams
  obtain ⟨ρσ, c1σ, hρσ, hρσξ, hc1σ, hσc⟩ := sigmaHat_c1_window P.toCutoffParams
  obtain ⟨Bt, Kw, hBt, hKw, c1t, hc1t, htd⟩ := tilde_derivs P.toCutoffParams hν'
  refine ⟨Cn, 19 * Ks / kappaComb + 60 * Kp / kappaComb * 6, max (max (max (max c1e c1p) (max c1st c1b)) (max (max c1s c1u) (max c1m c1n)))
    (max (max (max c1w c1x) (max c1σ c1t)) (4 / P.ν0)), hCn, by positivity, ?_, ?_⟩
  · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left hc1e)))
  intro c hc hH hdisp d hd hWC Z hZfin hZ
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hce, hcp⟩, ⟨hcst, hcb⟩⟩, ⟨⟨hcs, hcu⟩, ⟨hcm, hcn⟩⟩⟩, ⟨⟨⟨hcw, hcx⟩, ⟨hcσ, hct⟩⟩, hc4⟩⟩ := hc
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := lam_pos7 hc0
  set L := lam c with hLdef
  set N := Nsplit P.toCutoffParams c with hN
  set X := xsplit P.toCutoffParams c with hXdef
  obtain ⟨hL1, hdata⟩ := hsd c hcs hH.1 hH.2.1 hH.2.2
  have hNge := nsplit_ge P.toCutoffParams (by
    rw [div_le_iff₀ hν0]; rw [div_le_iff₀ hν0] at hc4; linarith : 2 / P.toCutoffParams.ν0 ≤ c)
  have h2N : 2 ≤ N := by
    have h1 : (2 : ℝ) ≤ (N : ℝ) := by
      have h4 : 4 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc4; linarith
      have := hNge.2
      have e : P.toCutoffParams.ν0 = P.ν0 := rfl
      rw [e] at this
      linarith
    exact_mod_cast h1
  have hXs : X ≤ xiStar + 1 := (hdata N (by omega) (by omega)).1.2
  have hsite : ∀ k : ℕ, 2 ≤ k → k ≤ N → chiTilde P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 1) ∧
      kappaComb * sigmaHat P.toCutoffParams c (chiTilde P.toCutoffParams c (k : ℝ)) = |airyZero k| := by
    intro k hk hkN
    refine ⟨(hdata k hk (by omega)).1, ?_⟩
    have h1 := hU c hcu k hk (by omega)
    have h2 : uSite P.toCutoffParams c k = airyZero k := by unfold uSite; exact if_pos hkN
    rw [h2] at h1
    rw [abs_of_neg (airyZero_neg k)]; linarith
  obtain ⟨hchi_mono, -⟩ := hχm c hcm
  obtain ⟨t1, t2, t3, -, -, hchart⟩ := htd c hct
  have hχr : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (N : ℝ) → chiTilde P.toCutoffParams c a ∈ Icc xiStar (xiStar + 1) := by
    intro a ha1 ha2
    obtain ⟨h1, h2, -⟩ := hchart a ha1 ha2
    exact ⟨by have : 0 < Kw / c := div_pos (by linarith) hc0; linarith, h2⟩
  have hχmono : ∀ a b : ℝ, 1 ≤ a → a ≤ b → chiTilde P.toCutoffParams c a ≤ chiTilde P.toCutoffParams c b :=
    fun a b ha hab => hchi_mono (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab
  have hmem : ∀ y ∈ Icc xiStar (xiStar + 1), y ∈ Icc (xiStar - ρm) (xiStar + 2) := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hσmono : ∀ x ∈ Icc xiStar (xiStar + 1), ∀ y ∈ Icc xiStar (xiStar + 1), x ≤ y →
      sigmaHat P.toCutoffParams c x ≤ sigmaHat P.toCutoffParams c y :=
    fun x hx y hy hxy => (hσle c hcn x (hmem x hx) y (hmem y hy)).1 hxy
  obtain ⟨hbl, hder⟩ := hbil c hcb
  have hσcont : ContinuousOn (sigmaHat P.toCutoffParams c) (Icc xiStar (xiStar + 1)) :=
    fun t ht => (hder t ht).1.continuousAt.continuousWithinAt
  have hσ'cont : ContinuousOn (deriv (sigmaHat P.toCutoffParams c)) (Icc xiStar X) := by
    refine (hσc c hcσ).2.mono ?_
    intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hdsig : ∀ t ∈ Icc xiStar (xiStar + 1), 0 ≤ deriv (sigmaHat P.toCutoffParams c) t := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hder t ht
    rw [h1.deriv]
    have : 0 < 1 / (4 * lam c) := by positivity
    linarith
  have hLN : L * (N : ℝ) ^ (2 / 3 : ℝ) ≤ 1 := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    refine lam_rpow_le_one hc0 hN0 ?_
    have h1 : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (mul_nonneg hν0.le hc0.le)
    have h2 := mul_le_mul_of_nonneg_right hν hc0.le
    nlinarith
  -- positivity of ε'
  have hε : ∀ m : ℕ, 2 ≤ m → m ≤ N → 0 < epsPrime P c m := fun m hm hmN => (hdata m hm (by omega)).2.2.1
  have hxIcc : ∀ x, x ∈ Icc xiStar X → x ∈ Icc xiStar (xiStar + 1) := fun x hx => ⟨hx.1, hx.2.trans hXs⟩
  -- cover of the window by the cells
  have hcover : ∀ x ∈ Icc xiStar X, ∃ n ∈ Finset.Icc 1 N, x ∈ cellSet P.toCutoffParams c n := by
    intro x hx
    by_cases hv : kappaComb * sigmaHat P.toCutoffParams c x ≤ (|airyZero 1| + |airyZero 2|) / 2
    · exact ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, hx, Or.inl rfl, hv⟩
    · push Not at hv
      have hXI : X ∈ Icc xiStar (xiStar + 1) := ⟨(hx.1.trans hx.2), hXs⟩
      have hle : kappaComb * sigmaHat P.toCutoffParams c x ≤ kappaComb * sigmaHat P.toCutoffParams c X :=
        mul_le_mul_of_nonneg_left (hσmono x (hxIcc x hx) X hXI hx.2) hκ.le
      obtain ⟨n, hn2, hnN, hcell⟩ := hwc c hcw h2N _ hv.le hle
      exact ⟨n, Finset.mem_Icc.2 ⟨by omega, hnN⟩, hx, Or.inr hcell.1, hcell.2⟩
  have hnearG_nn : ∀ n x, 0 ≤ nearG P c Cn N n x := by
    intro n x
    unfold nearG
    refine Finset.sum_nonneg fun m hm => ?_
    have hm' := (Finset.mem_filter.1 hm).1
    have := hε m (Finset.mem_Icc.1 hm').1 (Finset.mem_Icc.1 hm').2
    exact mul_nonneg hCn (nearN_nonneg this.le _)
  have hdom : ∀ x : ℝ, xiStar ≤ x → x ≤ X → x ∉ Z → ∀ n' : ℕ, 2 ≤ n' → n' ≤ N →
      (2 < n' → chiTilde P.toCutoffParams c ((n' : ℝ) - 1 / 2) ≤ x) →
      x ≤ chiTilde P.toCutoffParams c ((n' : ℝ) + 1 / 2) → |XiDet P c n' x| ≤ nearNf P c Cn N x := by
    intro x hx1 hx2 hxZ n' hn'2 hn'N hl hr
    obtain ⟨n, hn, hxn⟩ := hcover x ⟨hx1, hx2⟩
    have hn1 := (Finset.mem_Icc.1 hn).1
    have hnN := (Finset.mem_Icc.1 hn).2
    have hxI : x ∈ Icc xiStar (xiStar + 1) := hxIcc x ⟨hx1, hx2⟩
    have hrel : n' = n ∨ n' + 1 = n ∨ n' = n + 1 := by
      refine cell_relation (N := N) (n := n) (n' := n') hn1 hnN hn'2 hn'N (v := kappaComb * sigmaHat P.toCutoffParams c x) ?_ ?_ ?_
      · intro h3
        have hs1 := hsite (n' - 1) (by omega) (by omega)
        have hcast : ((n' - 1 : ℕ) : ℝ) = (n' : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        have hn3 : (3 : ℝ) ≤ n' := by exact_mod_cast h3
        have hn'N' : (n' : ℝ) ≤ N := by exact_mod_cast hn'N
        have hle1 : chiTilde P.toCutoffParams c (((n' - 1 : ℕ)) : ℝ) ≤ chiTilde P.toCutoffParams c ((n' : ℝ) - 1 / 2) := by
          refine hχmono _ _ (by rw [hcast]; linarith) (by rw [hcast]; linarith)
        have hr1 : chiTilde P.toCutoffParams c ((n' : ℝ) - 1 / 2) ∈ Icc xiStar (xiStar + 1) :=
          hχr _ (by linarith) (by linarith)
        have h5 := hσmono _ hs1.1 _ hr1 hle1
        have h6 := hσmono _ hr1 _ hxI (hl (by omega))
        have h7 := mul_le_mul_of_nonneg_left (h5.trans h6) hκ.le
        rw [hs1.2] at h7
        exact h7
      · intro h3
        have hs1 := hsite (n' + 1) (by omega) h3
        have hn'N' : (n' : ℝ) + 1 ≤ N := by exact_mod_cast h3
        have hn2' : (2 : ℝ) ≤ n' := by exact_mod_cast hn'2
        have hcast : ((n' + 1 : ℕ) : ℝ) = (n' : ℝ) + 1 := by push_cast; ring
        have hle1 : chiTilde P.toCutoffParams c ((n' : ℝ) + 1 / 2) ≤ chiTilde P.toCutoffParams c (((n' + 1 : ℕ)) : ℝ) := by
          refine hχmono _ _ (by linarith) (by rw [hcast]; linarith)
        have hr1 : chiTilde P.toCutoffParams c ((n' : ℝ) + 1 / 2) ∈ Icc xiStar (xiStar + 1) :=
          hχr _ (by linarith) (by linarith)
        have h5 := hσmono _ hxI _ hr1 hr
        have h6 := hσmono _ hr1 _ hs1.1 hle1
        have h7 := mul_le_mul_of_nonneg_left (h5.trans h6) hκ.le
        rw [hs1.2] at h7
        exact h7
      · obtain ⟨-, ⟨hv1, hv2⟩⟩ := hxn
        exact ⟨fun h2 => hv1.resolve_left (by omega), hv2⟩
    have hmemf : n' ∈ (Finset.Icc 2 N).filter (fun m => m = n ∨ m + 1 = n ∨ m = n + 1) :=
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hn'2, hn'N⟩, hrel⟩
    have hxm := (hZ x hx1 hx2 hxZ).2 n' hn'2 hn'N
    have h1 := henv c hce hH n' hn'2 (by omega) x ⟨by linarith [hx1], by linarith [hxI.2]⟩ hxm
    have h2 : Cn * nearN (epsPrime P c n') (x - chiTilde P.toCutoffParams c (n' : ℝ)) ≤ nearG P c Cn N n x := by
      unfold nearG
      refine Finset.single_le_sum (f := fun m => Cn * nearN (epsPrime P c m) (x - chiTilde P.toCutoffParams c (m : ℝ)))
        (fun m hm => ?_) hmemf
      have hm' := (Finset.mem_filter.1 hm).1
      exact mul_nonneg hCn (nearN_nonneg (hε m (Finset.mem_Icc.1 hm').1 (Finset.mem_Icc.1 hm').2).le _)
    have h3 : nearG P c Cn N n x ≤ nearNf P c Cn N x := by
      unfold nearNf
      have := Finset.single_le_sum (f := fun n => (cellSet P.toCutoffParams c n).indicator (nearG P c Cn N n) x)
        (fun m _ => Set.indicator_nonneg (fun y _ => hnearG_nn m y) x) hn
      rwa [Set.indicator_of_mem hxn] at this
    exact h1.trans (h2.trans h3)
  have hxiX : xiStar ≤ X := (hsite N h2N le_rfl).1.1
  have hfc : ContinuousOn (fun x => kappaComb * sigmaHat P.toCutoffParams c x) (Icc xiStar X) :=
    continuousOn_const.mul (hσcont.mono fun y hy => hxIcc y hy)
  have hYmeas : ∀ n ∈ Finset.Icc 1 N, MeasurableSet (cellSet P.toCutoffParams c n) := fun n _ =>
    (hfc.preimage_isClosed_of_isClosed isClosed_Icc (cellT_closed n)).measurableSet
  have hWc : ContinuousOn (fun x => ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖) (Icc xiStar X) :=
    ((continuous_Wtip P c d).comp_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul (hσcont.mono fun y hy => hxIcc y hy)).neg))).norm
  have hGc : ∀ n ∈ Finset.Icc 1 N, ContinuousOn (nearG P c Cn N n) (Icc xiStar X) := by
    intro n hn
    unfold nearG
    refine continuousOn_finsetSum _ fun m hm => ?_
    have hm' := (Finset.mem_filter.1 hm).1
    exact (continuous_const.mul (nearN_cont (hε m (Finset.mem_Icc.1 hm').1 (Finset.mem_Icc.1 hm').2))).continuousOn
  have hHc : ∀ n ∈ Finset.Icc 1 N, ContinuousOn (fun x => ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ *
      nearG P c Cn N n x * deriv (sigmaHat P.toCutoffParams c) x) (Icc xiStar X) :=
    fun n hn => (hWc.mul (hGc n hn)).mul hσ'cont
  -- pointwise bounds on the cells
  have hb : ∀ n ∈ Finset.Icc 1 N, ∀ x ∈ Icc xiStar X, x ∈ cellSet P.toCutoffParams c n → x ∉ Z →
      ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ * nearG P c Cn N n x *
        deriv (sigmaHat P.toCutoffParams c) x ≤
      (if n = 1 then Ks * L else 3 * Kp * (L * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + L * √L * (n : ℝ) ^ (-(1 / 3) : ℝ) + L ^ 2)) := by
    intro n hn x hx hxY hxZ
    by_cases hn1 : n = 1
    · subst hn1
      have hfil : (Finset.Icc 2 N).filter (fun m => m = 1 ∨ m + 1 = 1 ∨ m = 1 + 1) = {2} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
      have hG1 : nearG P c Cn N 1 x = Cn * nearN (epsPrime P c 2) (x - chiTilde P.toCutoffParams c ((2 : ℕ) : ℝ)) := by
        unfold nearG; rw [hfil, Finset.sum_singleton]
      have hxm := (hZ x hx.1 hx.2 hxZ).2 2 le_rfl h2N
      have := hst c hcst hH h2N x hx.1 hx.2 hxY.2.2 hxm ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ (norm_nonneg _) (hWC _)
      simp only [if_true]
      rw [hG1]; exact this
    · have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.1 hn).1; omega
      have hnN := (Finset.mem_Icc.1 hn).2
      have hcell : AiryCell n (kappaComb * sigmaHat P.toCutoffParams c x) := by
        obtain ⟨-, h1, h2⟩ := hxY
        exact ⟨h1.resolve_left hn1, h2⟩
      have hne := (hZ x hx.1 hx.2 hxZ).1
      simp only [if_neg hn1]
      have hq : 0 ≤ Kp * (L * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + L * √L * (n : ℝ) ^ (-(1 / 3) : ℝ) + L ^ 2) := by
        have := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 3) : ℝ)
        positivity
      calc ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ * nearG P c Cn N n x *
            deriv (sigmaHat P.toCutoffParams c) x
          = ∑ m ∈ (Finset.Icc 2 N).filter (fun m => m = n ∨ m + 1 = n ∨ m = n + 1),
            ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ *
              (Cn * nearN (epsPrime P c m) (x - chiTilde P.toCutoffParams c (m : ℝ))) *
              deriv (sigmaHat P.toCutoffParams c) x := by
            unfold nearG; rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ ∑ m ∈ (Finset.Icc 2 N).filter (fun m => m = n ∨ m + 1 = n ∨ m = n + 1),
            Kp * (L * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + L * √L * (n : ℝ) ^ (-(1 / 3) : ℝ) + L ^ 2) := by
            refine Finset.sum_le_sum fun m hm => ?_
            obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
            exact hpt c hcp hH hdisp d hd n hn2 hnN x hx.1 hx.2 hcell hne m (Finset.mem_Icc.1 hm1).1
              (Finset.mem_Icc.1 hm1).2 hm2 ((hZ x hx.1 hx.2 hxZ).2 m (Finset.mem_Icc.1 hm1).1 (Finset.mem_Icc.1 hm1).2)
        _ ≤ 3 * (Kp * (L * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + L * √L * (n : ℝ) ^ (-(1 / 3) : ℝ) + L ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.Icc 2 N).filter (fun m => m = n ∨ m + 1 = n ∨ m = n + 1)).card ≤ 3 := by
              refine (Finset.card_le_card (t := ({n - 1, n, n + 1} : Finset ℕ)) ?_).trans Finset.card_le_three
              intro m hm
              obtain ⟨-, hm2⟩ := Finset.mem_filter.1 hm
              simp only [Finset.mem_insert, Finset.mem_singleton]
              omega
            have : (((Finset.Icc 2 N).filter (fun m => m = n ∨ m + 1 = n ∨ m = n + 1)).card : ℝ) ≤ 3 := by exact_mod_cast hcard
            exact mul_le_mul_of_nonneg_right this hq
        _ = _ := by ring
  -- volumes of the cells
  have hvol : ∀ n ∈ Finset.Icc 1 N, volume (cellSet P.toCutoffParams c n) ≤
      ENNReal.ofReal (if n = 1 then 19 * L / kappaComb else 20 * L * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb) := by
    intro n hn
    have hℓ0 : 0 ≤ (if n = 1 then 19 * L / kappaComb else 20 * L * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb) := by
      split_ifs
      · positivity
      · have := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 3) : ℝ)
        positivity
    refine vol_le_of_diam hℓ0 fun x hx y hy => ?_
    have hxI := hxIcc x hx.1
    have hyI := hxIcc y hy.1
    have h1 := (hbl x hxI y hyI).1
    by_cases hn1 : n = 1
    · subst hn1
      simp only [if_true]
      have hl := hxarg c hcx
      have hxl : -1 ≤ kappaComb * sigmaHat P.toCutoffParams c x := by
        have := mul_le_mul_of_nonneg_left (hσmono _ ⟨le_rfl, by linarith [xiStar_pos]⟩ _ hxI hx.1.1) hκ.le
        linarith [(abs_le.1 hl).1]
      have hyl : -1 ≤ kappaComb * sigmaHat P.toCutoffParams c y := by
        have := mul_le_mul_of_nonneg_left (hσmono _ ⟨le_rfl, by linarith [xiStar_pos]⟩ _ hyI hy.1.1) hκ.le
        linarith [(abs_le.1 hl).1]
      have hxh := hx.2.2
      have hyh := hy.2.2
      have h1' := airyZero_one
      have h2' := airyZero_two
      rw [abs_of_neg (airyZero_neg 1), abs_of_neg (airyZero_neg (1 + 1))] at hxh hyh
      have hΔ : kappaComb * |sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c y| ≤ 23 / 5 := by
        rw [show kappaComb * |sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c y| =
          |kappaComb * sigmaHat P.toCutoffParams c x - kappaComb * sigmaHat P.toCutoffParams c y| by
            rw [← mul_sub, abs_mul, abs_of_pos hκ]]
        rw [abs_le]
        norm_num at h1' h2' hxh hyh
        constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
      have hΔ' : |sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c y| ≤ 23 / 5 / kappaComb := by
        rw [le_div_iff₀ hκ]; linarith
      calc |x - y| ≤ 4 * L * |sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c y| := h1
        _ ≤ 4 * L * (23 / 5 / kappaComb) := mul_le_mul_of_nonneg_left hΔ' (by positivity)
        _ ≤ 19 * L / kappaComb := by
          rw [show 4 * L * (23 / 5 / kappaComb) = (92 / 5) * L / kappaComb by ring]
          exact div_le_div_of_nonneg_right (by nlinarith [hl0]) hκ.le
    · simp only [if_neg hn1]
      have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.1 hn).1; omega
      have hw := airy_cell_width hn2
      obtain ⟨-, hx1, hx2⟩ := hx
      obtain ⟨-, hy1, hy2⟩ := hy
      have hx1' := hx1.resolve_left hn1
      have hy1' := hy1.resolve_left hn1
      have hΔ : kappaComb * |sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c y| ≤ 5 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
        rw [show kappaComb * |sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c y| =
          |kappaComb * sigmaHat P.toCutoffParams c x - kappaComb * sigmaHat P.toCutoffParams c y| by
            rw [← mul_sub, abs_mul, abs_of_pos hκ]]
        rw [abs_le]
        constructor <;> linarith
      have hΔ' : |sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c y| ≤ 5 * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb := by
        rw [le_div_iff₀ hκ]; linarith
      calc |x - y| ≤ 4 * L * |sigmaHat P.toCutoffParams c x - sigmaHat P.toCutoffParams c y| := h1
        _ ≤ 4 * L * (5 * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb) := mul_le_mul_of_nonneg_left hΔ' (by positivity)
        _ = 20 * L * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb := by ring
  have hQnn : ∀ n ∈ Finset.Icc 1 N, 0 ≤ (if n = 1 then Ks * L else 3 * Kp * (L * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 +
      L * √L * (n : ℝ) ^ (-(1 / 3) : ℝ) + L ^ 2)) := by
    intro n _
    have := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 3) : ℝ)
    split_ifs <;> positivity
  have hℓnn : ∀ n ∈ Finset.Icc 1 N, 0 ≤ (if n = 1 then 19 * L / kappaComb else 20 * L * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb) := by
    intro n _
    have := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 3) : ℝ)
    split_ifs <;> positivity
  obtain ⟨hint, hsumle⟩ := sum_cells_le hxiX hZfin (Finset.Icc 1 N) (Y := fun n => cellSet P.toCutoffParams c n) hYmeas
    (H := fun n x => ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ * nearG P c Cn N n x *
      deriv (sigmaHat P.toCutoffParams c) x) hHc hQnn hℓnn hvol (fun n hn x hx hxY hxZ => hb n hn x hx hxY hxZ)
  have hfun : ∀ x, ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ * nearNf P c Cn N x *
      deriv (sigmaHat P.toCutoffParams c) x = ∑ n ∈ Finset.Icc 1 N, (cellSet P.toCutoffParams c n).indicator
        (fun x => ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ * nearG P c Cn N n x *
          deriv (sigmaHat P.toCutoffParams c) x) x := by
    intro x
    unfold nearNf
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hx : x ∈ cellSet P.toCutoffParams c n
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring
  have hfun' : (fun x => ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ * nearNf P c Cn N x *
      deriv (sigmaHat P.toCutoffParams c) x) = fun x => ∑ n ∈ Finset.Icc 1 N, (cellSet P.toCutoffParams c n).indicator
        (fun x => ‖Wtip P c d ((-(kappaComb * sigmaHat P.toCutoffParams c x) : ℝ) : ℂ)‖ * nearG P c Cn N n x *
          deriv (sigmaHat P.toCutoffParams c) x) x := funext hfun
  refine ⟨by rw [hfun']; exact hint, hdom, ?_⟩
  rw [hfun']
  refine hsumle.trans ?_
  exact sum_Q_le h2N hKp hKs hκ hl0 hLN

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.nearSite_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nearSite_int

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The `σ̂`-preimage of the Airy cell `n` in the window `[ξ_*, x_split]`. -/
noncomputable def cellSetOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) (n : ℕ) : Set ℝ :=
  Icc xiStar (xsplitOf D P c) ∩ (fun x => kappaComb * sigmaHatOf D P c x) ⁻¹' cellT n




/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- Window covering over `D : OuterTipDatum` (instance of the `UpperA4Cell.window_cell` argument with `σ̂^{(D)}`, `x_split^{(D)}`):
every `v` between the end of cell 1 and `κ σ̂^{(D)}(x_split^{(D)})` lies in an `AiryCell n`, `2 ≤ n ≤ N_split`. -/
theorem windowCellOf (D : OuterTipDatum) (P0 : CutoffParams) (hν : P0.ν0 ≤ kTip / 10) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → 2 ≤ Nsplit P0 c → ∀ v : ℝ,
      (|airyZero 1| + |airyZero 2|) / 2 ≤ v → v ≤ kappaComb * sigmaHatOf D P0 c (xsplitOf D P0 c) →
      ∃ n : ℕ, 2 ≤ n ∧ n ≤ Nsplit P0 c ∧ AiryCell n v := by
  obtain ⟨c1, hc1, h⟩ := mid_pointOf D P0 hν
  refine ⟨c1, hc1, fun c hc hN v hv1 hv2 => ?_⟩
  have ht := (h c hc (Nsplit P0 c) hN le_rfl).2.1
  have hc0 : 0 < c := by linarith only [hc1, hc]
  have hl : 0 < lam c := lam_pos' hc0
  have hk : 0 < kappaComb := kappaComb_pos
  have hs : kappaComb * sigmaHatOf D P0 c (xsplitOf D P0 c) = |airyZero (Nsplit P0 c)| := by
    unfold sigmaHatOf xsplitOf
    rw [ht, airySite_nodes (by omega)]
    field_simp
  rw [hs] at hv2
  refine UpperA4Cell.cell_exists hN hv1 (hv2.trans ?_)
  have : |airyZero (Nsplit P0 c)| ≤ |airyZero (Nsplit P0 c + 1)| := by
    rw [abs_of_neg (airyZero_neg _), abs_of_neg (airyZero_neg _)]
    have := airyZero_lt_of_lt (n := Nsplit P0 c) (m := Nsplit P0 c + 1) (by omega) (by omega)
    linarith only [this]
  linarith only [this]

theorem start_ptOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce Cn Cw : ℝ) (hCn : 0 ≤ Cn) (hCw : 0 ≤ Cw) :
    ∃ K c1 : ℝ, 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c → 2 ≤ Nsplit P.toCutoffParams c →
      ∀ x : ℝ, xiStar ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c →
      kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x ≤ (|airyZero 1| + |airyZero 2|) / 2 →
      x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((2 : ℕ) : ℝ) → ∀ Wv : ℝ, 0 ≤ Wv → Wv ≤ Cw →
        Wv * (Cn * nearN (epsPrimeOf D P c 2) (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((2 : ℕ) : ℝ))) *
          deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x ≤ K * lam c := by
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := hν
  have hκ := kappaComb_pos
  obtain ⟨Bd, c1b, hBd1, hc1b, hbil⟩ := sigmaHat_bilipOf D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  obtain ⟨c1u, hc1u, hU⟩ := uSiteOf_eq_chart D.toOuterTipDatum P.toCutoffParams hν'
  have hBd0 : 0 < Bd := by linarith
  refine ⟨Cw * Cn * Bd * E * (1 + 5 * kappaComb * Bd / 4), max (max c1b c1s) (max c1u 1), by positivity,
    le_max_of_le_right (le_max_right _ _), ?_⟩
  intro c hc hH hN2 x hx1 hx2 hv hxm Wv hW0 hWC
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcb, hcs⟩, hcu, hc1⟩ := hc
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := lam_pos7 hc0
  obtain ⟨hL1, hdata⟩ := hsd c hcs hH.1 hH.2.1 hH.2.2
  set N := Nsplit P.toCutoffParams c with hN
  have hXs : xsplitOf D.toOuterTipDatum P.toCutoffParams c ≤ xiStar + 1 := (hdata N (by omega) (by omega)).1.2
  have hxI : x ∈ Icc xiStar (xiStar + 1) := ⟨hx1, hx2.trans hXs⟩
  obtain ⟨hy, -, he0, he8, heE, -⟩ := hdata 2 le_rfl (by omega)
  have hs2 : kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((2 : ℕ) : ℝ)) = |airyZero 2| := by
    have h1 := hU c hcu 2 le_rfl (by omega)
    have h2 : UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c 2 = airyZero 2 := by unfold UpperE8.uSiteOf; exact if_pos (by omega)
    rw [h2] at h1
    rw [abs_of_neg (airyZero_neg 2)]; linarith
  obtain ⟨hbl, hder⟩ := hbil c hcb
  have hdx : 0 ≤ deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x ∧ deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x * lam c ≤ Bd := by
    obtain ⟨h1, h2, h3⟩ := hder x hxI
    rw [h1.deriv]
    refine ⟨by
      have : 0 < 1 / (4 * lam c) := by positivity
      linarith, ?_⟩
    rw [div_mul_cancel₀ _ hl0.ne']
    exact (div_le_div_iff_of_pos_right hl0).1 h3
  set e := epsPrimeOf D P c 2 with he
  set t := |x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((2 : ℕ) : ℝ)| with ht
  have ht0 : 0 < t := abs_pos.2 (sub_ne_zero.2 hxm)
  have hΔ := (hbl x hxI _ hy).2
  -- κ |σ̂ x - σ̂ χ̃_2| ≥ 4/5
  have h1 := airyZero_one
  have h2 := airyZero_two
  have ha1 : |airyZero 1| = -airyZero 1 := abs_of_neg (airyZero_neg 1)
  have ha2 : |airyZero 2| = -airyZero 2 := abs_of_neg (airyZero_neg 2)
  have hgap : 4 / 5 ≤ kappaComb * |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((2 : ℕ) : ℝ))| := by
    have : kappaComb * (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((2 : ℕ) : ℝ)) - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ≤
        kappaComb * |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((2 : ℕ) : ℝ))| := by
      rw [← abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) hκ.le
    have e2 : kappaComb * (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((2 : ℕ) : ℝ)) - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) =
        |airyZero 2| - kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x := by rw [mul_sub, hs2]
    rw [e2, ha2] at this
    rw [ha1, ha2] at hv
    norm_num at h1 h2
    have h11 := h1.1
    have h22 := h2.2
    generalize kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x = A at this hv
    generalize kappaComb * |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((2 : ℕ) : ℝ))| = Dd at this ⊢
    generalize airyZero 1 = a1 at h11 hv
    generalize airyZero 2 = a2 at h22 hv this
    linarith
  have ht5 : 4 * lam c ≤ t * (5 * kappaComb * Bd) := by
    have h3 := mul_le_mul_of_nonneg_left hΔ hκ.le
    have e : kappaComb * (Bd / lam c * t) * lam c = kappaComb * Bd * t := by field_simp
    have h4 := mul_le_mul_of_nonneg_right (hgap.trans h3) hl0.le
    rw [e] at h4
    nlinarith only [h4]
  -- nearN bound
  have hN0 : 0 ≤ e ^ 2 + e ^ 2 / (t + e) := by positivity
  have hnear : (e ^ 2 + e ^ 2 / (t + e)) * lam c ≤ E * lam c ^ 4 + (5 * kappaComb * Bd * E / 4) * lam c ^ 3 := by
    have hts : 0 < t + e := by linarith
    have h1 : e ^ 2 / (t + e) ≤ e ^ 2 / t := div_le_div_of_nonneg_left (sq_nonneg e) ht0 (by linarith)
    have h2 : e ^ 2 / t ≤ (E * lam c ^ 3) / t := div_le_div_of_nonneg_right heE ht0.le
    have h3 : (E * lam c ^ 3) / t * lam c ≤ (5 * kappaComb * Bd * E / 4) * lam c ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ht0]
      have := mul_le_mul_of_nonneg_left ht5 (by positivity : 0 ≤ E * lam c ^ 3)
      nlinarith only [this]
    have h4 : (e ^ 2 + e ^ 2 / (t + e)) * lam c ≤ (E * lam c ^ 3 + (E * lam c ^ 3) / t) * lam c :=
      mul_le_mul_of_nonneg_right (add_le_add heE (h1.trans h2)) hl0.le
    nlinarith only [h4, h3]
  have hmain : (Wv * (Cn * (e ^ 2 + e ^ 2 / (t + e))) * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) * lam c ^ 2 ≤
      Cw * Cn * ((E * lam c ^ 4 + (5 * kappaComb * Bd * E / 4) * lam c ^ 3) * Bd) := by
    have e1 : (Wv * (Cn * (e ^ 2 + e ^ 2 / (t + e))) * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) * lam c ^ 2 =
        (Wv * Cn) * (((e ^ 2 + e ^ 2 / (t + e)) * lam c) * (deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x * lam c)) := by ring
    rw [e1]
    have h1 : Wv * Cn ≤ Cw * Cn := mul_le_mul_of_nonneg_right hWC hCn
    have h2 := mul_le_mul hnear hdx.2 (by have := hdx.1; positivity) (by positivity)
    exact mul_le_mul h1 h2 (by have := hdx.1; positivity) (by positivity)
  have hL2 : 0 < lam c ^ 2 := by positivity
  have hfin : (Wv * (Cn * (e ^ 2 + e ^ 2 / (t + e))) * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) * lam c ^ 2 ≤
      (Cw * Cn * Bd * E * (1 + 5 * kappaComb * Bd / 4) * lam c) * lam c ^ 2 := by
    refine hmain.trans ?_
    have hl1 : lam c ≤ 1 := hL1
    have hl4 : lam c ^ 4 ≤ lam c ^ 3 := by
      have : lam c ^ 4 = lam c ^ 3 * lam c := by ring
      nlinarith only [this, hl1, pow_pos hl0 3]
    have hcc : 0 ≤ Cw * Cn * Bd := by positivity
    have h5 : E * lam c ^ 4 + (5 * kappaComb * Bd * E / 4) * lam c ^ 3 ≤ E * (1 + 5 * kappaComb * Bd / 4) * lam c ^ 3 := by
      nlinarith only [mul_le_mul_of_nonneg_left hl4 hE]
    have h6 := mul_le_mul_of_nonneg_left h5 hcc
    have e2 : (Cw * Cn * Bd * E * (1 + 5 * kappaComb * Bd / 4) * lam c) * lam c ^ 2 =
        Cw * Cn * Bd * (E * (1 + 5 * kappaComb * Bd / 4) * lam c ^ 3) := by ring
    rw [e2]
    nlinarith only [h6, hBd0]
  exact le_of_mul_le_mul_right hfin hL2




/-- The near-site density on the cell `n`: `C_n ∑_{m ∈ {n-1,n,n+1}} nearN(ε'_m, x - χ̃_m)`. -/
noncomputable def nearGOf (D : UpperDatum) (P : UpperParams) (c Cn : ℝ) (N n : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 2 N).filter (fun m => m = n ∨ m + 1 = n ∨ m = n + 1),
    Cn * nearN (epsPrimeOf D P c m) (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ))


/-- The near-site term of the integral clause. -/
noncomputable def nearNfOf (D : UpperDatum) (P : UpperParams) (c Cn : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (cellSetOf D.toOuterTipDatum P.toCutoffParams c n).indicator (nearGOf D P c Cn N n) x

set_option maxHeartbeats 1600000 in

theorem nearSite_intOf (D : UpperDatum) (P : UpperParams) (hν : P.ν0 ≤ kTip / 10) (Ce Cs Cw : ℝ) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) :
    ∃ Cn K c1 : ℝ, 0 ≤ Cn ∧ 0 ≤ K ∧ 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → HeightHypsOf D P Ce c →
      (∀ k : ℕ, 2 ≤ k → |airyZero k - UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k| ≤ Cs * lam c * (k : ℝ) ^ (-(2 / 3) : ℝ)) →
      ∀ d : ℝ, |d| ≤ 1 / 100 → (∀ s : ℝ, ‖UpperE8.WtipOf D P c d ((-(kappaComb * s) : ℝ) : ℂ)‖ ≤ Cw) →
      ∀ Z : Set ℝ, Z.Finite →
      (∀ x : ℝ, xiStar ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → x ∉ Z →
        (∀ k : ℕ, 1 ≤ k → -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ≠ airyZero k) ∧
        ∀ m : ℕ, 2 ≤ m → m ≤ Nsplit P.toCutoffParams c → x ≠ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ)) →
      IntervalIntegrable (fun x => ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ *
          nearNfOf D P c Cn (Nsplit P.toCutoffParams c) x * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) volume xiStar
          (xsplitOf D.toOuterTipDatum P.toCutoffParams c) ∧
      (∀ x : ℝ, xiStar ≤ x → x ≤ xsplitOf D.toOuterTipDatum P.toCutoffParams c → x ∉ Z → ∀ n' : ℕ, 2 ≤ n' →
        n' ≤ Nsplit P.toCutoffParams c →
        (2 < n' → chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n' : ℝ) - 1 / 2) ≤ x) →
        x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n' : ℝ) + 1 / 2) →
        |XiDetOf D P c n' x| ≤ nearNfOf D P c Cn (Nsplit P.toCutoffParams c) x) ∧
      ∫ x in xiStar..xsplitOf D.toOuterTipDatum P.toCutoffParams c, ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ *
          nearNfOf D P c Cn (Nsplit P.toCutoffParams c) x * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x ≤
        K * lam c ^ 2 * (1 + Real.log (Nsplit P.toCutoffParams c)) := by
  have hν' : P.toCutoffParams.ν0 ≤ kTip / 10 := hν
  have hκ := kappaComb_pos
  have hν0 := P.ν0_pos
  obtain ⟨ρe, Cn, c1e, hρe, hρeξ, hCn, hc1e, henv⟩ := xiDet_nearsite_envOf D P hν (Ce := Ce)
  obtain ⟨Kp, c1p, hKp, hc1p, hpt⟩ := near_ptOf D P hν Ce Cs Cn hCs hCn
  obtain ⟨Ks, c1st, hKs, hc1st, hst⟩ := start_ptOf D P hν Ce Cn Cw hCn hCw
  obtain ⟨Bd, c1b, hBd1, hc1b, hbil⟩ := sigmaHat_bilipOf D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨E, B, Lc, c1s, hE, hB, hLc, hc1s, hsd⟩ := xiDet_site_dataOf D P hν (Ce := Ce)
  obtain ⟨c1u, hc1u, hU⟩ := uSiteOf_eq_chart D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨c1m, hc1m, hχm⟩ := UpperE8.chiTildeOf_mono D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨ρm, c1n, hρm, hρmξ, hc1n, hσle⟩ := sigmaHat_le_iffOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨c1w, hc1w, hwc⟩ := windowCellOf D.toOuterTipDatum P.toCutoffParams hν'
  obtain ⟨c1x, hc1x, hxarg⟩ := airyArg_xiStar_leOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨ρσ, c1σ, hρσ, hρσξ, hc1σ, hσc⟩ := sigmaHat_c1_windowOf D.toOuterTipDatum P.toCutoffParams
  obtain ⟨Bt, Kw, hBt, hKw, c1t, hc1t, htd⟩ := tilde_derivsOf D.toOuterTipDatum P.toCutoffParams hν'
  refine ⟨Cn, 19 * Ks / kappaComb + 60 * Kp / kappaComb * 6, max (max (max (max c1e c1p) (max c1st c1b)) (max (max c1s c1u) (max c1m c1n)))
    (max (max (max c1w c1x) (max c1σ c1t)) (4 / P.ν0)), hCn, by positivity, ?_, ?_⟩
  · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left hc1e)))
  intro c hc hH hdisp d hd hWC Z hZfin hZ
  simp only [max_le_iff] at hc
  obtain ⟨⟨⟨⟨hce, hcp⟩, ⟨hcst, hcb⟩⟩, ⟨⟨hcs, hcu⟩, ⟨hcm, hcn⟩⟩⟩, ⟨⟨⟨hcw, hcx⟩, ⟨hcσ, hct⟩⟩, hc4⟩⟩ := hc
  have hc0 : 0 < c := by linarith
  have hl0 : 0 < lam c := lam_pos7 hc0
  set L := lam c with hLdef
  set N := Nsplit P.toCutoffParams c with hN
  set X := xsplitOf D.toOuterTipDatum P.toCutoffParams c with hXdef
  obtain ⟨hL1, hdata⟩ := hsd c hcs hH.1 hH.2.1 hH.2.2
  have hNge := nsplit_ge P.toCutoffParams (by
    rw [div_le_iff₀ hν0]; rw [div_le_iff₀ hν0] at hc4; linarith : 2 / P.toCutoffParams.ν0 ≤ c)
  have h2N : 2 ≤ N := by
    have h1 : (2 : ℝ) ≤ (N : ℝ) := by
      have h4 : 4 ≤ P.ν0 * c := by rw [div_le_iff₀ hν0] at hc4; linarith
      have := hNge.2
      have e : P.toCutoffParams.ν0 = P.ν0 := rfl
      rw [e] at this
      linarith
    exact_mod_cast h1
  have hXs : X ≤ xiStar + 1 := (hdata N (by omega) (by omega)).1.2
  have hsite : ∀ k : ℕ, 2 ≤ k → k ≤ N → chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ) ∈ Icc xiStar (xiStar + 1) ∧
      kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) = |airyZero k| := by
    intro k hk hkN
    refine ⟨(hdata k hk (by omega)).1, ?_⟩
    have h1 := hU c hcu k hk (by omega)
    have h2 : UpperE8.uSiteOf D.toOuterTipDatum P.toCutoffParams c k = airyZero k := by unfold UpperE8.uSiteOf; exact if_pos hkN
    rw [h2] at h1
    rw [abs_of_neg (airyZero_neg k)]; linarith
  obtain ⟨hchi_mono, -⟩ := hχm c hcm
  obtain ⟨t1, t2, t3, -, -, hchart⟩ := htd c hct
  have hχr : ∀ a : ℝ, 1 ≤ a → a ≤ 2 * (N : ℝ) → chiTildeOf D.toOuterTipDatum P.toCutoffParams c a ∈ Icc xiStar (xiStar + 1) := by
    intro a ha1 ha2
    obtain ⟨h1, h2, -⟩ := hchart a ha1 ha2
    exact ⟨by have : 0 < Kw / c := div_pos (by linarith) hc0; linarith, h2⟩
  have hχmono : ∀ a b : ℝ, 1 ≤ a → a ≤ b → chiTildeOf D.toOuterTipDatum P.toCutoffParams c a ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c b :=
    fun a b ha hab => hchi_mono (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab
  have hmem : ∀ y ∈ Icc xiStar (xiStar + 1), y ∈ Icc (xiStar - ρm) (xiStar + 2) := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hσmono : ∀ x ∈ Icc xiStar (xiStar + 1), ∀ y ∈ Icc xiStar (xiStar + 1), x ≤ y →
      sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x ≤ sigmaHatOf D.toOuterTipDatum P.toCutoffParams c y :=
    fun x hx y hy hxy => (hσle c hcn x (hmem x hx) y (hmem y hy)).1 hxy
  obtain ⟨hbl, hder⟩ := hbil c hcb
  have hσcont : ContinuousOn (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) (Icc xiStar (xiStar + 1)) :=
    fun t ht => (hder t ht).1.continuousAt.continuousWithinAt
  have hσ'cont : ContinuousOn (deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)) (Icc xiStar X) := by
    refine (hσc c hcσ).2.mono ?_
    intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hdsig : ∀ t ∈ Icc xiStar (xiStar + 1), 0 ≤ deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) t := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hder t ht
    rw [h1.deriv]
    have : 0 < 1 / (4 * lam c) := by positivity
    linarith
  have hLN : L * (N : ℝ) ^ (2 / 3 : ℝ) ≤ 1 := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    refine lam_rpow_le_one hc0 hN0 ?_
    have h1 : (N : ℝ) ≤ P.ν0 * c := Nat.floor_le (mul_nonneg hν0.le hc0.le)
    have h2 := mul_le_mul_of_nonneg_right hν hc0.le
    nlinarith
  -- positivity of ε'
  have hε : ∀ m : ℕ, 2 ≤ m → m ≤ N → 0 < epsPrimeOf D P c m := fun m hm hmN => (hdata m hm (by omega)).2.2.1
  have hxIcc : ∀ x, x ∈ Icc xiStar X → x ∈ Icc xiStar (xiStar + 1) := fun x hx => ⟨hx.1, hx.2.trans hXs⟩
  -- cover of the window by the cells
  have hcover : ∀ x ∈ Icc xiStar X, ∃ n ∈ Finset.Icc 1 N, x ∈ cellSetOf D.toOuterTipDatum P.toCutoffParams c n := by
    intro x hx
    by_cases hv : kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x ≤ (|airyZero 1| + |airyZero 2|) / 2
    · exact ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, hx, Or.inl rfl, hv⟩
    · push Not at hv
      have hXI : X ∈ Icc xiStar (xiStar + 1) := ⟨(hx.1.trans hx.2), hXs⟩
      have hle : kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x ≤ kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c X :=
        mul_le_mul_of_nonneg_left (hσmono x (hxIcc x hx) X hXI hx.2) hκ.le
      obtain ⟨n, hn2, hnN, hcell⟩ := hwc c hcw h2N _ hv.le hle
      exact ⟨n, Finset.mem_Icc.2 ⟨by omega, hnN⟩, hx, Or.inr hcell.1, hcell.2⟩
  have hnearG_nn : ∀ n x, 0 ≤ nearGOf D P c Cn N n x := by
    intro n x
    unfold nearGOf
    refine Finset.sum_nonneg fun m hm => ?_
    have hm' := (Finset.mem_filter.1 hm).1
    have := hε m (Finset.mem_Icc.1 hm').1 (Finset.mem_Icc.1 hm').2
    exact mul_nonneg hCn (nearN_nonneg this.le _)
  have hdom : ∀ x : ℝ, xiStar ≤ x → x ≤ X → x ∉ Z → ∀ n' : ℕ, 2 ≤ n' → n' ≤ N →
      (2 < n' → chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n' : ℝ) - 1 / 2) ≤ x) →
      x ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n' : ℝ) + 1 / 2) → |XiDetOf D P c n' x| ≤ nearNfOf D P c Cn N x := by
    intro x hx1 hx2 hxZ n' hn'2 hn'N hl hr
    obtain ⟨n, hn, hxn⟩ := hcover x ⟨hx1, hx2⟩
    have hn1 := (Finset.mem_Icc.1 hn).1
    have hnN := (Finset.mem_Icc.1 hn).2
    have hxI : x ∈ Icc xiStar (xiStar + 1) := hxIcc x ⟨hx1, hx2⟩
    have hrel : n' = n ∨ n' + 1 = n ∨ n' = n + 1 := by
      refine cell_relation (N := N) (n := n) (n' := n') hn1 hnN hn'2 hn'N (v := kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) ?_ ?_ ?_
      · intro h3
        have hs1 := hsite (n' - 1) (by omega) (by omega)
        have hcast : ((n' - 1 : ℕ) : ℝ) = (n' : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        have hn3 : (3 : ℝ) ≤ n' := by exact_mod_cast h3
        have hn'N' : (n' : ℝ) ≤ N := by exact_mod_cast hn'N
        have hle1 : chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((n' - 1 : ℕ)) : ℝ) ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n' : ℝ) - 1 / 2) := by
          refine hχmono _ _ (by rw [hcast]; linarith) (by rw [hcast]; linarith)
        have hr1 : chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n' : ℝ) - 1 / 2) ∈ Icc xiStar (xiStar + 1) :=
          hχr _ (by linarith) (by linarith)
        have h5 := hσmono _ hs1.1 _ hr1 hle1
        have h6 := hσmono _ hr1 _ hxI (hl (by omega))
        have h7 := mul_le_mul_of_nonneg_left (h5.trans h6) hκ.le
        rw [hs1.2] at h7
        exact h7
      · intro h3
        have hs1 := hsite (n' + 1) (by omega) h3
        have hn'N' : (n' : ℝ) + 1 ≤ N := by exact_mod_cast h3
        have hn2' : (2 : ℝ) ≤ n' := by exact_mod_cast hn'2
        have hcast : ((n' + 1 : ℕ) : ℝ) = (n' : ℝ) + 1 := by push_cast; ring
        have hle1 : chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n' : ℝ) + 1 / 2) ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((n' + 1 : ℕ)) : ℝ) := by
          refine hχmono _ _ (by linarith) (by rw [hcast]; linarith)
        have hr1 : chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((n' : ℝ) + 1 / 2) ∈ Icc xiStar (xiStar + 1) :=
          hχr _ (by linarith) (by linarith)
        have h5 := hσmono _ hxI _ hr1 hr
        have h6 := hσmono _ hr1 _ hs1.1 hle1
        have h7 := mul_le_mul_of_nonneg_left (h5.trans h6) hκ.le
        rw [hs1.2] at h7
        exact h7
      · obtain ⟨-, ⟨hv1, hv2⟩⟩ := hxn
        exact ⟨fun h2 => hv1.resolve_left (by omega), hv2⟩
    have hmemf : n' ∈ (Finset.Icc 2 N).filter (fun m => m = n ∨ m + 1 = n ∨ m = n + 1) :=
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hn'2, hn'N⟩, hrel⟩
    have hxm := (hZ x hx1 hx2 hxZ).2 n' hn'2 hn'N
    have h1 := henv c hce hH n' hn'2 (by omega) x ⟨by linarith [hx1], by linarith [hxI.2]⟩ hxm
    have h2 : Cn * nearN (epsPrimeOf D P c n') (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (n' : ℝ)) ≤ nearGOf D P c Cn N n x := by
      unfold nearGOf
      refine Finset.single_le_sum (f := fun m => Cn * nearN (epsPrimeOf D P c m) (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ)))
        (fun m hm => ?_) hmemf
      have hm' := (Finset.mem_filter.1 hm).1
      exact mul_nonneg hCn (nearN_nonneg (hε m (Finset.mem_Icc.1 hm').1 (Finset.mem_Icc.1 hm').2).le _)
    have h3 : nearGOf D P c Cn N n x ≤ nearNfOf D P c Cn N x := by
      unfold nearNfOf
      have := Finset.single_le_sum (f := fun n => (cellSetOf D.toOuterTipDatum P.toCutoffParams c n).indicator (nearGOf D P c Cn N n) x)
        (fun m _ => Set.indicator_nonneg (fun y _ => hnearG_nn m y) x) hn
      rwa [Set.indicator_of_mem hxn] at this
    exact h1.trans (h2.trans h3)
  have hxiX : xiStar ≤ X := (hsite N h2N le_rfl).1.1
  have hfc : ContinuousOn (fun x => kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) (Icc xiStar X) :=
    continuousOn_const.mul (hσcont.mono fun y hy => hxIcc y hy)
  have hYmeas : ∀ n ∈ Finset.Icc 1 N, MeasurableSet (cellSetOf D.toOuterTipDatum P.toCutoffParams c n) := fun n _ =>
    (hfc.preimage_isClosed_of_isClosed isClosed_Icc (cellT_closed n)).measurableSet
  have hWc : ContinuousOn (fun x => ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖) (Icc xiStar X) :=
    ((continuous_WtipOf D P c d).comp_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul (hσcont.mono fun y hy => hxIcc y hy)).neg))).norm
  have hGc : ∀ n ∈ Finset.Icc 1 N, ContinuousOn (nearGOf D P c Cn N n) (Icc xiStar X) := by
    intro n hn
    unfold nearGOf
    refine continuousOn_finsetSum _ fun m hm => ?_
    have hm' := (Finset.mem_filter.1 hm).1
    exact (continuous_const.mul (nearN_cont (hε m (Finset.mem_Icc.1 hm').1 (Finset.mem_Icc.1 hm').2))).continuousOn
  have hHc : ∀ n ∈ Finset.Icc 1 N, ContinuousOn (fun x => ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ *
      nearGOf D P c Cn N n x * deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) (Icc xiStar X) :=
    fun n hn => (hWc.mul (hGc n hn)).mul hσ'cont
  -- pointwise bounds on the cells
  have hb : ∀ n ∈ Finset.Icc 1 N, ∀ x ∈ Icc xiStar X, x ∈ cellSetOf D.toOuterTipDatum P.toCutoffParams c n → x ∉ Z →
      ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ * nearGOf D P c Cn N n x *
        deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x ≤
      (if n = 1 then Ks * L else 3 * Kp * (L * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + L * √L * (n : ℝ) ^ (-(1 / 3) : ℝ) + L ^ 2)) := by
    intro n hn x hx hxY hxZ
    by_cases hn1 : n = 1
    · subst hn1
      have hfil : (Finset.Icc 2 N).filter (fun m => m = 1 ∨ m + 1 = 1 ∨ m = 1 + 1) = {2} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
      have hG1 : nearGOf D P c Cn N 1 x = Cn * nearN (epsPrimeOf D P c 2) (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((2 : ℕ) : ℝ)) := by
        unfold nearGOf; rw [hfil, Finset.sum_singleton]
      have hxm := (hZ x hx.1 hx.2 hxZ).2 2 le_rfl h2N
      have := hst c hcst hH h2N x hx.1 hx.2 hxY.2.2 hxm ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ (norm_nonneg _) (hWC _)
      simp only [if_true]
      rw [hG1]; exact this
    · have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.1 hn).1; omega
      have hnN := (Finset.mem_Icc.1 hn).2
      have hcell : AiryCell n (kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) := by
        obtain ⟨-, h1, h2⟩ := hxY
        exact ⟨h1.resolve_left hn1, h2⟩
      have hne := (hZ x hx.1 hx.2 hxZ).1
      simp only [if_neg hn1]
      have hq : 0 ≤ Kp * (L * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + L * √L * (n : ℝ) ^ (-(1 / 3) : ℝ) + L ^ 2) := by
        have := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 3) : ℝ)
        positivity
      calc ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ * nearGOf D P c Cn N n x *
            deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x
          = ∑ m ∈ (Finset.Icc 2 N).filter (fun m => m = n ∨ m + 1 = n ∨ m = n + 1),
            ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ *
              (Cn * nearN (epsPrimeOf D P c m) (x - chiTildeOf D.toOuterTipDatum P.toCutoffParams c (m : ℝ))) *
              deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x := by
            unfold nearGOf; rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ ∑ m ∈ (Finset.Icc 2 N).filter (fun m => m = n ∨ m + 1 = n ∨ m = n + 1),
            Kp * (L * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + L * √L * (n : ℝ) ^ (-(1 / 3) : ℝ) + L ^ 2) := by
            refine Finset.sum_le_sum fun m hm => ?_
            obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
            exact hpt c hcp hH hdisp d hd n hn2 hnN x hx.1 hx.2 hcell hne m (Finset.mem_Icc.1 hm1).1
              (Finset.mem_Icc.1 hm1).2 hm2 ((hZ x hx.1 hx.2 hxZ).2 m (Finset.mem_Icc.1 hm1).1 (Finset.mem_Icc.1 hm1).2)
        _ ≤ 3 * (Kp * (L * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 + L * √L * (n : ℝ) ^ (-(1 / 3) : ℝ) + L ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.Icc 2 N).filter (fun m => m = n ∨ m + 1 = n ∨ m = n + 1)).card ≤ 3 := by
              refine (Finset.card_le_card (t := ({n - 1, n, n + 1} : Finset ℕ)) ?_).trans Finset.card_le_three
              intro m hm
              obtain ⟨-, hm2⟩ := Finset.mem_filter.1 hm
              simp only [Finset.mem_insert, Finset.mem_singleton]
              omega
            have : (((Finset.Icc 2 N).filter (fun m => m = n ∨ m + 1 = n ∨ m = n + 1)).card : ℝ) ≤ 3 := by exact_mod_cast hcard
            exact mul_le_mul_of_nonneg_right this hq
        _ = _ := by ring
  -- volumes of the cells
  have hvol : ∀ n ∈ Finset.Icc 1 N, volume (cellSetOf D.toOuterTipDatum P.toCutoffParams c n) ≤
      ENNReal.ofReal (if n = 1 then 19 * L / kappaComb else 20 * L * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb) := by
    intro n hn
    have hℓ0 : 0 ≤ (if n = 1 then 19 * L / kappaComb else 20 * L * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb) := by
      split_ifs
      · positivity
      · have := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 3) : ℝ)
        positivity
    refine vol_le_of_diam hℓ0 fun x hx y hy => ?_
    have hxI := hxIcc x hx.1
    have hyI := hxIcc y hy.1
    have h1 := (hbl x hxI y hyI).1
    by_cases hn1 : n = 1
    · subst hn1
      simp only [if_true]
      have hl := hxarg c hcx
      have hxl : -1 ≤ kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x := by
        have := mul_le_mul_of_nonneg_left (hσmono _ ⟨le_rfl, by linarith [xiStar_pos]⟩ _ hxI hx.1.1) hκ.le
        linarith [(abs_le.1 hl).1]
      have hyl : -1 ≤ kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c y := by
        have := mul_le_mul_of_nonneg_left (hσmono _ ⟨le_rfl, by linarith [xiStar_pos]⟩ _ hyI hy.1.1) hκ.le
        linarith [(abs_le.1 hl).1]
      have hxh := hx.2.2
      have hyh := hy.2.2
      have h1' := airyZero_one
      have h2' := airyZero_two
      rw [abs_of_neg (airyZero_neg 1), abs_of_neg (airyZero_neg (1 + 1))] at hxh hyh
      have hΔ : kappaComb * |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c y| ≤ 23 / 5 := by
        rw [show kappaComb * |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c y| =
          |kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c y| by
            rw [← mul_sub, abs_mul, abs_of_pos hκ]]
        rw [abs_le]
        norm_num at h1' h2' hxh hyh
        constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
      have hΔ' : |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c y| ≤ 23 / 5 / kappaComb := by
        rw [le_div_iff₀ hκ]; linarith
      calc |x - y| ≤ 4 * L * |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c y| := h1
        _ ≤ 4 * L * (23 / 5 / kappaComb) := mul_le_mul_of_nonneg_left hΔ' (by positivity)
        _ ≤ 19 * L / kappaComb := by
          rw [show 4 * L * (23 / 5 / kappaComb) = (92 / 5) * L / kappaComb by ring]
          exact div_le_div_of_nonneg_right (by nlinarith [hl0]) hκ.le
    · simp only [if_neg hn1]
      have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.1 hn).1; omega
      have hw := airy_cell_width hn2
      obtain ⟨-, hx1, hx2⟩ := hx
      obtain ⟨-, hy1, hy2⟩ := hy
      have hx1' := hx1.resolve_left hn1
      have hy1' := hy1.resolve_left hn1
      have hΔ : kappaComb * |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c y| ≤ 5 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
        rw [show kappaComb * |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c y| =
          |kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c y| by
            rw [← mul_sub, abs_mul, abs_of_pos hκ]]
        rw [abs_le]
        constructor <;> linarith
      have hΔ' : |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c y| ≤ 5 * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb := by
        rw [le_div_iff₀ hκ]; linarith
      calc |x - y| ≤ 4 * L * |sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x - sigmaHatOf D.toOuterTipDatum P.toCutoffParams c y| := h1
        _ ≤ 4 * L * (5 * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb) := mul_le_mul_of_nonneg_left hΔ' (by positivity)
        _ = 20 * L * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb := by ring
  have hQnn : ∀ n ∈ Finset.Icc 1 N, 0 ≤ (if n = 1 then Ks * L else 3 * Kp * (L * ((n : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 +
      L * √L * (n : ℝ) ^ (-(1 / 3) : ℝ) + L ^ 2)) := by
    intro n _
    have := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 3) : ℝ)
    split_ifs <;> positivity
  have hℓnn : ∀ n ∈ Finset.Icc 1 N, 0 ≤ (if n = 1 then 19 * L / kappaComb else 20 * L * (n : ℝ) ^ (-(1 / 3) : ℝ) / kappaComb) := by
    intro n _
    have := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 3) : ℝ)
    split_ifs <;> positivity
  obtain ⟨hint, hsumle⟩ := sum_cells_le hxiX hZfin (Finset.Icc 1 N) (Y := fun n => cellSetOf D.toOuterTipDatum P.toCutoffParams c n) hYmeas
    (H := fun n x => ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ * nearGOf D P c Cn N n x *
      deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) hHc hQnn hℓnn hvol (fun n hn x hx hxY hxZ => hb n hn x hx hxY hxZ)
  have hfun : ∀ x, ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ * nearNfOf D P c Cn N x *
      deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x = ∑ n ∈ Finset.Icc 1 N, (cellSetOf D.toOuterTipDatum P.toCutoffParams c n).indicator
        (fun x => ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ * nearGOf D P c Cn N n x *
          deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) x := by
    intro x
    unfold nearNfOf
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hx : x ∈ cellSetOf D.toOuterTipDatum P.toCutoffParams c n
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring
  have hfun' : (fun x => ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ * nearNfOf D P c Cn N x *
      deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) = fun x => ∑ n ∈ Finset.Icc 1 N, (cellSetOf D.toOuterTipDatum P.toCutoffParams c n).indicator
        (fun x => ‖UpperE8.WtipOf D P c d ((-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x) : ℝ) : ℂ)‖ * nearGOf D P c Cn N n x *
          deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c) x) x := funext hfun
  refine ⟨by rw [hfun']; exact hint, hdom, ?_⟩
  rw [hfun']
  refine hsumle.trans ?_
  exact sum_Q_le h2N hKp hKs hκ hl0 hLN


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.start_ptOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms start_ptOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.nearSite_intOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nearSite_intOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
