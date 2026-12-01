module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5T1Rel
public import FormalResearch.Special.AiryEnergyAsym
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidQsub

/-!
# FIVE-U package E8, part 48: the Airy slope `1/Ai'(a_n)²` against `κ s_Ai'(n)` (step C5.3, 1d)

`inv_close_alg`: real algebra.  With `κ = kk²`, `π = 2 kk³/3`, `s ≈ r²` (`|s - r²| ≤ 50000 r⁻⁴`), `s' ≈ 2/(3r)`
(`|s' - 2/(3r)| ≤ 50000 r⁻⁷`) and `|π E - y| ≤ 2 y⁻⁵`, `y² = κ s`, one has `|1/E - κ s'| ≤ 200000 r⁻⁶ κ s'` for `r ≥ 10`.
Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.Special

lemma inv_close_alg {kk r s s1 E y Ce : ℝ} (hkk : 1 ≤ kk) (hr : 10 ≤ r) (hCe : 0 ≤ Ce) (hrC : 16 * Ce ≤ r ^ 6) (hpi : π = 2 * kk ^ 3 / 3)
    (hs : |s - r ^ 2| ≤ 50000 / r ^ 4) (hs1 : |s1 - 2 / (3 * r)| ≤ 50000 / r ^ 7) (hy : 0 < y)
    (hy2 : y ^ 2 = kk ^ 2 * s) (hE : |π * E - y| ≤ Ce / y ^ 5) :
    |1 / E - kk ^ 2 * s1| ≤ (200000 + 40 * Ce) / r ^ 6 * (kk ^ 2 * s1) := by
  have hr0 : 0 < r := by linarith
  have hr6 : (10 : ℝ) ^ 6 ≤ r ^ 6 := pow_le_pow_left₀ (by norm_num) hr 6
  have hr6p : 0 < r ^ 6 := by positivity
  set u : ℝ := 50000 / r ^ 6 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 20 := by
    rw [hu, div_le_iff₀ hr6p]; nlinarith only [hr6]
  have hu2 : 75000 / r ^ 6 ≤ 3 / 40 := by
    rw [div_le_iff₀ hr6p]; nlinarith only [hr6]
  have hkk0 : 0 < kk := by linarith
  have hpi0 : 0 < π := Real.pi_pos
  -- s bounds
  have hsr : |s - r ^ 2| ≤ u * r ^ 2 := by
    refine hs.trans (le_of_eq ?_)
    rw [hu]; field_simp
  have hs_lo : r ^ 2 * (1 - u) ≤ s := by
    have := (abs_le.mp hsr).1; nlinarith only [this]
  have hs_hi : s ≤ r ^ 2 * (1 + u) := by
    have := (abs_le.mp hsr).2; nlinarith only [this]
  have hr2 : 0 < r ^ 2 := by positivity
  have hs0 : 0 < s := by nlinarith only [hs_lo, hu1, hr2]
  have hs_half : r ^ 2 / 2 ≤ s := by nlinarith only [hs_lo, hu1, hr2]
  -- y
  have hy6 : r ^ 6 / 8 ≤ y ^ 6 := by
    have h1 : y ^ 6 = (kk ^ 2 * s) ^ 3 := by rw [← hy2]; ring
    have h2 : s ^ 3 ≥ (r ^ 2 / 2) ^ 3 := pow_le_pow_left₀ (by positivity) hs_half 3
    have h3 : 1 ≤ kk ^ 2 := by nlinarith only [hkk]
    have h4 : s ≤ kk ^ 2 * s := by nlinarith only [h3, hs0]
    have h5 : s ^ 3 ≤ (kk ^ 2 * s) ^ 3 := pow_le_pow_left₀ hs0.le h4 3
    rw [h1]
    have : (r ^ 2 / 2) ^ 3 = r ^ 6 / 8 := by ring
    linarith only [h2, h5, this]
  have hy1 : 1 ≤ y := by
    by_contra h
    push Not at h
    have : y ^ 6 < 1 := pow_lt_one₀ hy.le h (by norm_num)
    nlinarith only [hy6, hr6, this]
  have hy5 : 0 < y ^ 5 := by positivity
  have hy6p : 0 < y ^ 6 := by positivity
  have hE5 : Ce / y ^ 5 ≤ y / 2 := by
    rw [div_le_iff₀ hy5]
    have : 2 * Ce ≤ y ^ 6 := by nlinarith only [hy6, hrC]
    nlinarith only [this]
  have hπE : y / 2 ≤ π * E := by
    have := (abs_le.mp (hE.trans hE5)).1; linarith only [this]
  have hE0 : 0 < E := by
    by_contra h
    push Not at h
    nlinarith only [hπE, hy, hpi0, h]
  -- T0
  set T0 : ℝ := 2 * kk ^ 2 / (3 * r) with hT0
  have hT00 : 0 < T0 := by positivity
  -- π / y close to T0
  have hpy : (π / y) ^ 2 = T0 ^ 2 * (r ^ 2 / s) := by
    rw [div_pow, hy2, hpi, hT0]; field_simp
  have hpy0 : 0 < π / y := by positivity
  have hpyT : |π / y - T0| ≤ 2 * u * T0 := by
    have e1 : (π / y) ^ 2 - T0 ^ 2 = T0 ^ 2 * ((r ^ 2 - s) / s) := by
      rw [hpy]; field_simp
    have e2 : |(r ^ 2 - s) / s| ≤ 2 * u := by
      rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
      have : |r ^ 2 - s| ≤ u * r ^ 2 := by rw [abs_sub_comm]; exact hsr
      nlinarith only [this, mul_le_mul_of_nonneg_left hs_half hu0]
    have e3 : |π / y - T0| * (π / y + T0) = |(π / y) ^ 2 - T0 ^ 2| := by
      have hp : 0 < π / y + T0 := by positivity
      calc |π / y - T0| * (π / y + T0) = |π / y - T0| * |π / y + T0| := by rw [abs_of_pos hp]
        _ = |(π / y - T0) * (π / y + T0)| := (abs_mul _ _).symm
        _ = |(π / y) ^ 2 - T0 ^ 2| := by congr 1; ring
    have e4 : |(π / y) ^ 2 - T0 ^ 2| ≤ T0 ^ 2 * (2 * u) := by
      rw [e1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ T0 ^ 2)]
      exact mul_le_mul_of_nonneg_left e2 (by positivity)
    have e5 : |π / y - T0| * T0 ≤ |π / y - T0| * (π / y + T0) :=
      mul_le_mul_of_nonneg_left (by linarith only [hpy0]) (abs_nonneg _)
    have : |π / y - T0| * T0 ≤ T0 * (2 * u) * T0 := by nlinarith only [e3, e4, e5, hT00]
    have := le_of_mul_le_mul_right (by nlinarith only [this] : |π / y - T0| * T0 ≤ (2 * u * T0) * T0) hT00
    exact this
  have hpy2 : π / y ≤ 2 * T0 := by
    have := (abs_le.mp hpyT).2; nlinarith only [this, hu1, hT00]
  -- 1/E close to pi / y
  have h1E : |1 / E - π / y| ≤ 32 * Ce / r ^ 6 * T0 := by
    have e : 1 / E - π / y = π * (y - π * E) / ((π * E) * y) := by
      field_simp
    have hnum : |π * (y - π * E)| ≤ π * (Ce / y ^ 5) := by
      rw [abs_mul, abs_of_pos hpi0, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hE hpi0.le
    have hden : y * y / 2 ≤ (π * E) * y := by nlinarith only [hπE, hy]
    have hden0 : 0 < (π * E) * y := by positivity
    rw [e, abs_div, abs_of_pos hden0, div_le_iff₀ hden0]
    have h2 : π * (Ce / y ^ 5) ≤ 32 * Ce / r ^ 6 * T0 * ((π * E) * y) := by
      have h3 : π * (Ce / y ^ 5) = (π / y) * (Ce / y ^ 6) * (y * y) := by field_simp
      have h4 : 32 * Ce / r ^ 6 * T0 * ((π * E) * y) ≥ 32 * Ce / r ^ 6 * T0 * (y * y / 2) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      have h5 : Ce / y ^ 6 ≤ 8 * Ce / r ^ 6 := by
        rw [div_le_div_iff₀ hy6p hr6p]; nlinarith only [hy6, hCe]
      have h7 : (π / y) * (Ce / y ^ 6) ≤ (2 * T0) * (8 * Ce / r ^ 6) :=
        mul_le_mul hpy2 h5 (by positivity) (by positivity)
      have h9 := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ y * y)
      have h10 : 32 * Ce / r ^ 6 * T0 * (y * y / 2) = (2 * T0) * (8 * Ce / r ^ 6) * (y * y) := by ring
      rw [h3]
      linarith only [h4, h9, h10]
    exact hnum.trans h2
  -- kk^2 s1 close to T0
  have hs1T : |kk ^ 2 * s1 - T0| ≤ 75000 / r ^ 6 * T0 := by
    have : kk ^ 2 * s1 - T0 = kk ^ 2 * (s1 - 2 / (3 * r)) := by rw [hT0]; ring
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < kk ^ 2)]
    have h2 : kk ^ 2 * (50000 / r ^ 7) = 75000 / r ^ 6 * T0 := by rw [hT0]; field_simp; ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left hs1 (by positivity)
  have hlow : 9 / 10 * T0 ≤ kk ^ 2 * s1 := by
    have := (abs_le.mp hs1T).1
    nlinarith only [this, hu2, hT00]
  -- combine
  have hfin : |1 / E - kk ^ 2 * s1| ≤ |1 / E - π / y| + |π / y - T0| + |kk ^ 2 * s1 - T0| := by
    have : 1 / E - kk ^ 2 * s1 = (1 / E - π / y) + (π / y - T0) - (kk ^ 2 * s1 - T0) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    exact add_le_add (abs_add_le _ _) le_rfl
  have hu' : 2 * u * T0 = 100000 / r ^ 6 * T0 := by rw [hu]; ring
  have hsum : |1 / E - kk ^ 2 * s1| ≤ (175000 + 32 * Ce) / r ^ 6 * T0 := by
    have : 32 * Ce / r ^ 6 * T0 + 100000 / r ^ 6 * T0 + 75000 / r ^ 6 * T0 = (175000 + 32 * Ce) / r ^ 6 * T0 := by ring
    linarith only [hfin, h1E, hpyT, hs1T, hu', this]
  calc |1 / E - kk ^ 2 * s1| ≤ (175000 + 32 * Ce) / r ^ 6 * T0 := hsum
    _ ≤ (200000 + 40 * Ce) / r ^ 6 * (kk ^ 2 * s1) := by
      have h0 : 0 ≤ 1 / r ^ 6 := by positivity
      have e1 : (175000 + 32 * Ce) / r ^ 6 * T0 = (175000 + 32 * Ce) * (1 / r ^ 6) * T0 := by ring
      have e2 : (200000 + 40 * Ce) / r ^ 6 * (kk ^ 2 * s1) =
          (200000 + 40 * Ce) * (1 / r ^ 6) * (kk ^ 2 * s1) := by ring
      rw [e1, e2]
      have : (175000 + 32 * Ce) * T0 ≤ (200000 + 40 * Ce) * (kk ^ 2 * s1) := by
        nlinarith only [hlow, hT00, hCe, mul_nonneg hCe hT00.le]
      nlinarith only [mul_le_mul_of_nonneg_left this h0]

lemma third_pow {q : ℝ} (hq : 0 < q) (m : ℕ) :
    ((q ^ (1 / 3 : ℝ)) ^ m) = q ^ ((m : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; congr 1; ring

lemma third_neg {q : ℝ} (hq : 0 < q) (m : ℕ) :
    q ^ (-((m : ℝ) / 3)) = 1 / (q ^ (1 / 3 : ℝ)) ^ m := by
  rw [third_pow hq, Real.rpow_neg hq.le, one_div]

/-- **Step (1d)**: `1/Ai'(a_n)² = κ s_Ai'(n) (1 + O(n⁻²))` for `n` large (absolute constants). -/
theorem inv_airyAi'_sq_close : ∃ Ca : ℝ, 0 ≤ Ca ∧ ∃ na : ℕ, ∀ n : ℕ, na ≤ n →
    |1 / airyAi' (airyZero n) ^ 2 - kappaComb * airySite1 n| ≤
      Ca * (n : ℝ) ^ (-2 : ℝ) * (kappaComb * airySite1 n) := by
  obtain ⟨Ce, hCe, hen⟩ := airy_energy_asymptotic
  refine ⟨4 * (200000 + 40 * Ce), by positivity, max 1001 ⌈16 * Ce⌉₊, fun n hn => ?_⟩
  have hn1000 : (1001 : ℝ) ≤ n := by
    have : 1001 ≤ n := (le_max_left _ _).trans hn
    exact_mod_cast this
  have hnCe : 16 * Ce ≤ n := by
    have : ⌈16 * Ce⌉₊ ≤ n := (le_max_right _ _).trans hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hn0 : (0 : ℝ) < n := by linarith
  set q : ℝ := (n : ℝ) - 1 / 4 with hq
  have hq0 : 0 < q := by linarith
  have hqn : q ≤ n := by linarith
  set r : ℝ := q ^ (1 / 3 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr3 : r ^ 3 = q := by
    have := third_pow hq0 3; rw [← hr] at this; rw [this]; norm_num
  have hr10 : 10 ≤ r := by
    by_contra h
    push Not at h
    have : r ^ 3 < 10 ^ 3 := pow_lt_pow_left₀ h hr0.le (by norm_num)
    linarith only [this, hr3, hq, hn1000]
  have hr6 : r ^ 6 = q ^ 2 := by rw [← hr3]; ring
  -- kk
  set kk : ℝ := (3 * π / 2) ^ (1 / 3 : ℝ) with hkk
  have h32 : 0 < 3 * π / 2 := by positivity
  have hkk3 : kk ^ 3 = 3 * π / 2 := by
    have := third_pow h32 3; rw [← hkk] at this; rw [this]; norm_num
  have hkk2 : kk ^ 2 = kappaComb := by
    have := third_pow h32 2; rw [← hkk] at this; rw [this]; unfold kappaComb; norm_num
  have hkk1 : 1 ≤ kk := by
    refine Real.one_le_rpow ?_ (by norm_num)
    have := Real.pi_gt_three; linarith
  have hpi : π = 2 * kk ^ 3 / 3 := by rw [hkk3]; ring
  -- site data
  have hn1 : (1 : ℝ) ≤ n := by linarith
  obtain ⟨c0, c1, -, -⟩ := airySite_close hn1
  have hs0 := (airySite_close hn1).1
  have hs1 := (airySite_close hn1).2.1
  have hΦ : airySitePhi n = r ^ 2 := by
    unfold airySitePhi; rw [← hq]; have := third_pow hq0 2; rw [← hr] at this; rw [this]; norm_num
  have hΦ1 : airySitePhi1 n = 2 / (3 * r) := by
    unfold airySitePhi1; rw [← hq]
    have := third_neg hq0 1
    rw [← hr] at this
    simp only [Nat.cast_one] at this
    rw [this]; field_simp
  have hm : ∀ m : ℕ, (n : ℝ) ^ (-((m : ℝ) / 3)) ≤ 1 / r ^ m := by
    intro m
    rw [← third_neg hq0 m] 
    exact Real.rpow_le_rpow_of_nonpos hq0 hqn (by have : (0 : ℝ) ≤ (m : ℝ) / 3 := by positivity
                                                  linarith)
  have h4 : (n : ℝ) ^ (-(4 / 3) : ℝ) ≤ 1 / r ^ 4 := by
    have := hm 4; push_cast at this; exact this
  have h7 : (n : ℝ) ^ (-(7 / 3) : ℝ) ≤ 1 / r ^ 7 := by
    have := hm 7; push_cast at this; exact this
  have hr4 : (10 : ℝ) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr10 4
  have hs0' : |airySite n - r ^ 2| ≤ 50000 / r ^ 4 := by
    rw [hΦ] at hs0
    refine hs0.trans ?_
    calc 50000 * (n : ℝ) ^ (-(4 / 3) : ℝ) ≤ 50000 * (1 / r ^ 4) := mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ = 50000 / r ^ 4 := by ring
  have hs1' : |airySite1 n - 2 / (3 * r)| ≤ 50000 / r ^ 7 := by
    rw [hΦ1] at hs1
    refine hs1.trans ?_
    calc 50000 * (n : ℝ) ^ (-(7 / 3) : ℝ) ≤ 50000 * (1 / r ^ 7) := mul_le_mul_of_nonneg_left h7 (by norm_num)
      _ = 50000 / r ^ 7 := by ring
  have hsge : 1 ≤ airySite n := by
    have h5 : 50000 / r ^ 4 ≤ 5 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hr4]
    have h6 : (100 : ℝ) ≤ r ^ 2 := by nlinarith only [hr10]
    have := (abs_le.mp (hs0'.trans h5)).1
    linarith only [this, h6]
  have hnat : 1 ≤ n := by have := (le_max_left _ _).trans hn; omega
  set v : ℝ := |airyZero n| with hv
  have hvs : v = kk ^ 2 * airySite n := by
    rw [hv, UpperE1.abs_airyZero_eq n hnat, hkk2]
  have hv1 : 1 ≤ v := by
    have h3 : 1 ≤ kk ^ 2 := by nlinarith only [hkk1]
    rw [hvs]; nlinarith only [h3, hsge]
  have hv0 : 0 < v := by linarith only [hv1]
  set y : ℝ := √v with hy
  have hy0 : 0 < y := Real.sqrt_pos.mpr hv0
  have hy2 : y ^ 2 = kk ^ 2 * airySite n := by rw [hy, Real.sq_sqrt hv0.le, hvs]
  have hy5 : v ^ (-(5 / 2) : ℝ) = 1 / y ^ 5 := by
    have : y ^ 5 = v ^ (5 / 2 : ℝ) := by
      rw [hy, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hv0.le]; norm_num
    rw [this, Real.rpow_neg hv0.le, one_div]
  have hE : |π * airyAi' (airyZero n) ^ 2 - y| ≤ Ce / y ^ 5 := by
    have h1 := hen v hv1
    have hneg : -v = airyZero n := by rw [hv, abs_of_neg (airyZero_neg n)]; ring
    rw [hneg, airyAi_airyZero] at h1
    simp only [abs_zero, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at h1
    rw [hy5] at h1
    calc _ ≤ _ := h1
      _ = Ce / y ^ 5 := by ring
  have hrC : 16 * Ce ≤ r ^ 6 := by
    rw [hr6]; nlinarith only [hnCe, hq, hn1000]
  have key := inv_close_alg hkk1 hr10 hCe.le hrC hpi hs0' hs1' hy0 hy2 hE
  rw [hkk2] at key
  have hn2 : (n : ℝ) ^ 2 ≤ 4 * r ^ 6 := by rw [hr6]; nlinarith only [hq, hn1000]
  have hr6p : 0 < r ^ 6 := by positivity
  have hrn : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := by
    rw [Real.rpow_neg hn0.le, one_div]; norm_cast
  have hcoef : (200000 + 40 * Ce) / r ^ 6 ≤ 4 * (200000 + 40 * Ce) * (n : ℝ) ^ (-2 : ℝ) := by
    rw [hrn, div_le_iff₀ hr6p]
    have : 0 ≤ 200000 + 40 * Ce := by positivity
    have e : 4 * (200000 + 40 * Ce) * (1 / (n : ℝ) ^ 2) * r ^ 6 =
        4 * (200000 + 40 * Ce) * (r ^ 6 / (n : ℝ) ^ 2) := by ring
    rw [e]
    have h1 : 1 / 4 ≤ r ^ 6 / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hn2]
    nlinarith only [h1, this]
  calc _ ≤ _ := key
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by
        have := airySite1_lower (t := (n : ℝ)) hn1
        have hq' : 0 < (n : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hn0 _
        have : 0 < airySite1 n := by linarith only [this, hq']
        exact mul_nonneg (by unfold kappaComb; positivity) this.le)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.inv_airyAi'_sq_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inv_airyAi'_sq_close

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
