module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Zero
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6CenInt

/-!
# FIVE-U package E6, step F4 (zero comb inside the hole): the central cells `|m| ≤ 1`
(Lemma C12 (1), `cts:regII-fl`)

The zero `a_*` of `D(a) = s(a) - x` lies in the cell `n` of `x`, and `D(a) = s'(ξ)(a - a_*)`, so
`log D² = log (a - a_*)² + 2 log σ + ρ` with `|ρ| ≤ 6 C₀/n` on `[n - 3/2, n + 3/2]` (`logD_factor`), and
`|(n - a_*) - ς| ≤ C₀ e^{C₀}/(2n)` (`b_sub_ς`).  These are the inputs for the central cells, where the
singularities of `g` and `g_lin` (at `a_*` and `n - ς`) sit; the integral of `φ` over the central cells is then
`O(1/n)` by the explicit primitive of `log |u|`.  Class: proved.
-/

@[expose] public section

open Set MeasureTheory

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open scoped Real

/-- The zero `a_*` of `s - x` in the cell `n`. -/
lemma exists_zero {s s1 s2 s3 : ℝ → ℝ} {C0 n x : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hn : 2 ≤ n)
    (hx1 : s (n - 1 / 2) ≤ x) (hx2 : x ≤ s (n + 1 / 2)) :
    ∃ a ∈ Icc (n - 1 / 2) (n + 1 / 2), s a = x := by
  have hc : ContinuousOn s (Icc (n - 1 / 2) (n + 1 / 2)) := fun a ha =>
    (hs.d0 a (by linarith [ha.1])).continuousAt.continuousWithinAt
  exact intermediate_value_Icc (by linarith) hc ⟨hx1, hx2⟩

/-- **Factorisation of `D = s - x` at its zero**: for `a` within `3/2` of `n`, `a ≠ a_*`,
`|log((s a - x)²) - log((a - a_*)²) - 2 log s'(n)| ≤ 6 C₀/n`. -/
lemma logD_factor {s s1 s2 s3 : ℝ → ℝ} {C0 n x a astar : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hn : 3 ≤ n)
    (hastar : |astar - n| ≤ 1 / 2) (hz : s astar = x) (ha : |a - n| ≤ 3 / 2) (hne : a ≠ astar) :
    |Real.log ((s a - x) ^ 2) - Real.log ((a - astar) ^ 2) - 2 * Real.log (s1 n)| ≤ 6 * C0 / n := by
  have hn0 : 0 < n := by linarith
  have ha1 : 1 ≤ astar := by have := abs_le.mp hastar; linarith [this.1]
  have haa : 1 ≤ a := by have := abs_le.mp ha; linarith [this.1]
  obtain ⟨ξ, hξ1, hξ2, hmvt⟩ : ∃ ξ, |ξ - n| ≤ 3 / 2 ∧ 0 < s1 ξ ∧ s a - x = s1 ξ * (a - astar) := by
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨ξ, hξ, e⟩ := hs.mvt h haa
      refine ⟨ξ, ?_, hs.pos ξ (by linarith [hξ.1]), ?_⟩
      · have h1 := abs_le.mp ha; have h2 := abs_le.mp hastar
        rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
      · rw [← hz]; linarith
    · obtain ⟨ξ, hξ, e⟩ := hs.mvt h ha1
      refine ⟨ξ, ?_, hs.pos ξ (by linarith [hξ.1]), ?_⟩
      · have h1 := abs_le.mp ha; have h2 := abs_le.mp hastar
        rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
      · rw [← hz]; linarith
  have hlr := log_ratio_bound hs.c0 hs.d1 hs.pos hs.b2 (by linarith : 2 ≤ n) (ξ := ξ) (by linarith)
  have hd0 : a - astar ≠ 0 := sub_ne_zero.mpr hne
  have hs1 := hs.pos ξ (by have := abs_le.mp hξ1; linarith [this.1])
  have e1 : Real.log ((s a - x) ^ 2) = 2 * Real.log (s1 ξ) + Real.log ((a - astar) ^ 2) := by
    rw [hmvt, mul_pow, Real.log_mul (pow_ne_zero 2 hs1.ne') (pow_ne_zero 2 hd0), Real.log_pow]; push_cast; ring
  rw [e1]
  have : 2 * C0 * |ξ - n| / n ≤ 3 * C0 / n := by
    rw [div_le_div_iff_of_pos_right hn0]
    nlinarith only [hξ1, hs.c0, mul_le_mul_of_nonneg_left hξ1 hs.c0]
  calc _ = |2 * (Real.log (s1 ξ) - Real.log (s1 n))| := by congr 1; ring
    _ = 2 * |Real.log (s1 ξ) - Real.log (s1 n)| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 6 * C0 / n := by
      have : 2 * |Real.log (s1 ξ) - Real.log (s1 n)| ≤ 2 * (3 * C0 / n) := by linarith
      calc _ ≤ _ := this
        _ = 6 * C0 / n := by ring

/-- `|(n - a_*) - ς| ≤ C₀ e^{C₀}/(2 n)`. -/
lemma b_sub_ς {s s1 s2 s3 : ℝ → ℝ} {C0 n x astar : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hn : 3 ≤ n)
    (hastar : |astar - n| ≤ 1 / 2) (hz : s astar = x) :
    |(n - astar) - (s n - x) / s1 n| ≤ C0 * Real.exp C0 / (2 * n) := by
  have hn0 : 0 < n := by linarith
  have hσ : 0 < s1 n := hs.pos n (by linarith)
  have hC0 := hs.c0
  have ha1 : 1 ≤ astar := by have := abs_le.mp hastar; linarith [this.1]
  rcases lt_trichotomy astar n with h | h | h
  · obtain ⟨ξ, hξ, e⟩ := hs.mvt h ha1
    have hξn : |ξ - n| ≤ 1 / 2 := by
      have := abs_le.mp hastar; rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
    have hl := lip_s1 hs (by linarith : 2 ≤ n) (u := ξ) (v := n) (by linarith) (by rw [sub_self, abs_zero]; linarith)
    have hb : 0 ≤ n - astar := by linarith
    have hςeq : (s n - x) / s1 n = (n - astar) * s1 ξ / s1 n := by rw [← hz, e]; ring
    rw [hςeq]
    have : (n - astar) - (n - astar) * s1 ξ / s1 n = (n - astar) * (s1 n - s1 ξ) / s1 n := by field_simp
    rw [this, abs_div, abs_mul, abs_of_pos hσ, abs_of_nonneg hb]
    rw [div_le_div_iff₀ hσ (by positivity)]
    have h1 : |s1 n - s1 ξ| ≤ (2 * C0 * Real.exp C0 * s1 n / n) * (1 / 2) := by
      rw [abs_sub_comm]; refine hl.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h2 : n - astar ≤ 1 / 2 := by have := abs_le.mp hastar; linarith [this.1]
    have h3 : (n - astar) * |s1 n - s1 ξ| ≤ (1 / 2) * ((2 * C0 * Real.exp C0 * s1 n / n) * (1 / 2)) :=
      mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
    calc _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by field_simp
  · have hsn : s n = x := by rw [← h]; exact hz
    rw [hsn, h, sub_self, sub_self, zero_div, sub_zero, abs_zero]
    exact div_nonneg (mul_nonneg hs.c0 (Real.exp_pos _).le) (by linarith)
  · obtain ⟨ξ, hξ, e⟩ := hs.mvt h (by linarith)
    have hξn : |ξ - n| ≤ 1 / 2 := by
      have := abs_le.mp hastar; rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
    have hl := lip_s1 hs (by linarith : 2 ≤ n) (u := ξ) (v := n) (by linarith) (by rw [sub_self, abs_zero]; linarith)
    have hb : astar - n ≥ 0 := by linarith
    have hςeq : (s n - x) / s1 n = (n - astar) * s1 ξ / s1 n := by rw [← hz]; field_simp; linarith
    rw [hςeq]
    have : (n - astar) - (n - astar) * s1 ξ / s1 n = (n - astar) * (s1 n - s1 ξ) / s1 n := by field_simp
    rw [this, abs_div, abs_mul, abs_of_pos hσ, abs_sub_comm n astar, abs_of_nonneg hb]
    rw [div_le_div_iff₀ hσ (by positivity)]
    have h1 : |s1 n - s1 ξ| ≤ (2 * C0 * Real.exp C0 * s1 n / n) * (1 / 2) := by
      rw [abs_sub_comm]; refine hl.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h2 : astar - n ≤ 1 / 2 := by have := abs_le.mp hastar; linarith [this.2]
    have h3 : (astar - n) * |s1 n - s1 ξ| ≤ (1 / 2) * ((2 * C0 * Real.exp C0 * s1 n / n) * (1 / 2)) :=
      mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
    calc _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by field_simp

lemma log_ratio_near_one {r : ℝ} (hr : |r - 1| ≤ 1 / 2) : |Real.log r| ≤ 2 * |r - 1| := by
  have h := abs_le.mp hr
  have hr0 : 0 < r := by linarith
  have l1 := Real.log_le_sub_one_of_pos hr0
  have l2 := Real.one_sub_inv_le_log_of_pos hr0
  have h3 : 1 - r⁻¹ = (r - 1) / r := by field_simp
  have h4 : -(2 * |r - 1|) ≤ (r - 1) / r := by
    rw [le_div_iff₀ hr0]
    rcases le_total 0 (r - 1) with h5 | h5
    · rw [abs_of_nonneg h5]; nlinarith
    · rw [abs_of_nonpos h5]; nlinarith
  rw [abs_le]
  constructor
  · linarith
  · have := le_abs_self (r - 1); linarith

/-- The value of `φ` at `n ± 1`: `|φ(n+m)| ≤ 16 δ + 6 C₀/n` for `m = ±1`, with `δ = C₀ e^{C₀}/(2n)`. -/
lemma phi_pm_one {s s1 s2 s3 : ℝ → ℝ} {C0 n x astar : ℝ} (hs : ScaleHyp s s1 s2 s3 C0) (hn : 3 ≤ n)
    (hastar : |astar - n| ≤ 1 / 2) (hz : s astar = x) (hς : |(s n - x) / s1 n| ≤ 3 / 4)
    (hδ : C0 * Real.exp C0 / (2 * n) ≤ 1 / 8) {m : ℝ} (hm : |m| = 1) :
    |phiF s x n (s1 n) ((s n - x) / s1 n) (n + m)| ≤ 16 * (C0 * Real.exp C0 / (2 * n)) + 6 * C0 / n := by
  have hn0 : 0 < n := by linarith
  have hσ : 0 < s1 n := hs.pos n (by linarith)
  set ς := (s n - x) / s1 n with hςdef
  set δ := C0 * Real.exp C0 / (2 * n) with hδdef
  have hb := b_sub_ς hs hn hastar hz
  rw [← hςdef, ← hδdef] at hb
  have hb' : |n - astar| ≤ 1 / 2 := by rw [abs_sub_comm]; exact hastar
  have hm1 := abs_le.mp (hm.le : |m| ≤ 1)
  have hmcase : m = 1 ∨ m = -1 := by
    rcases abs_cases m with ⟨h1, _⟩ | ⟨h1, _⟩
    · left; rw [h1] at hm; exact hm
    · right; rw [h1] at hm; linarith
  have hτ : 1 / 4 ≤ |m + ς| := by
    rcases hmcase with rfl | rfl
    · rw [abs_of_pos (by linarith [(abs_le.mp hς).1])]; linarith [(abs_le.mp hς).1]
    · rw [abs_of_neg (by linarith [(abs_le.mp hς).2]), neg_add]; linarith [(abs_le.mp hς).2]
  have hτ0 : m + ς ≠ 0 := by intro h; rw [h, abs_zero] at hτ; linarith
  have hane : n + m ≠ astar := by
    intro h
    have : |m| ≤ 1 / 2 := by
      have := abs_le.mp hastar; rw [abs_le]; constructor <;> linarith [this.1, this.2]
    linarith
  have hD := logD_factor hs hn hastar hz (a := n + m) (by rw [add_sub_cancel_left]; linarith) hane
  have hamn : (n + m) - astar = m + (n - astar) := by ring
  have hr : (n + m - astar) / (m + ς) = 1 + ((n - astar) - ς) / (m + ς) := by field_simp; ring
  have hr1 : |(n + m - astar) / (m + ς) - 1| ≤ 4 * δ := by
    rw [hr, add_sub_cancel_left, abs_div]
    calc |(n - astar) - ς| / |m + ς| ≤ δ / (1 / 4) :=
          div_le_div₀ (le_trans (abs_nonneg _) hb) hb (by norm_num) hτ
      _ = 4 * δ := by ring
  have hlr := log_ratio_near_one (r := (n + m - astar) / (m + ς)) (by linarith)
  have hne2 : n + m - astar ≠ 0 := sub_ne_zero.mpr hane
  have hphi : phiF s x n (s1 n) ς (n + m) =
      (Real.log ((s (n + m) - x) ^ 2) - Real.log ((n + m - astar) ^ 2) - 2 * Real.log (s1 n)) +
        2 * Real.log ((n + m - astar) / (m + ς)) := by
    unfold phiF
    rw [add_sub_cancel_left]
    have e1 : Real.log ((s1 n * (m + ς)) ^ 2) = 2 * Real.log (s1 n) + 2 * Real.log (m + ς) := by
      rw [mul_pow, Real.log_mul (pow_ne_zero 2 hσ.ne') (pow_ne_zero 2 hτ0), Real.log_pow, Real.log_pow]; push_cast; ring
    have e2 : Real.log ((n + m - astar) ^ 2) = 2 * Real.log (n + m - astar) := by rw [Real.log_pow]; push_cast; ring
    rw [e1, e2, Real.log_div hne2 hτ0]
    ring
  rw [hphi]
  have := abs_add_le (Real.log ((s (n + m) - x) ^ 2) - Real.log ((n + m - astar) ^ 2) - 2 * Real.log (s1 n))
    (2 * Real.log ((n + m - astar) / (m + ς)))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
  linarith

lemma aesm_log {u : ℝ → ℝ} {c d : ℝ} (hu : ContinuousOn u (Icc c d)) :
    AEStronglyMeasurable (fun a => Real.log (u a)) (volume.restrict (Ioc c d)) :=
  (Real.measurable_log.comp_aemeasurable
    ((hu.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc)).aestronglyMeasurable

/-- **The central cells `|m| ≤ 1`**: `φ` is integrable on `[n - 3/2, n + 3/2]` and
`|φ(n-1) + φ(n) + φ(n+1) - ∫ φ| ≤ K/n`, `K = (18 e^{C₀} + 30) C₀`. -/
theorem central_phi {C0 : ℝ} (hC0 : 0 ≤ C0) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (s s1 s2 s3 : ℝ → ℝ) (x n : ℝ), ScaleHyp s s1 s2 s3 C0 → 3 * C0 + 2 ≤ n → 4 * C0 * Real.exp C0 ≤ n →
      3 ≤ n → s (n - 1 / 2) ≤ x → x ≤ s (n + 1 / 2) →
      IntervalIntegrable (phiF s x n (s1 n) ((s n - x) / s1 n)) volume (n - 3 / 2) (n + 3 / 2) ∧
      |phiF s x n (s1 n) ((s n - x) / s1 n) (n - 1) + phiF s x n (s1 n) ((s n - x) / s1 n) n +
          phiF s x n (s1 n) ((s n - x) / s1 n) (n + 1) -
        ∫ a in (n - 3 / 2)..(n + 3 / 2), phiF s x n (s1 n) ((s n - x) / s1 n) a| ≤ K / n := by
  refine ⟨18 * C0 * Real.exp C0 + 30 * C0, by positivity, ?_⟩
  intro s s1 s2 s3 x n hs hn1 hn2 hn hx1 hx2
  have hn0 : 0 < n := by linarith
  have hE : 0 < Real.exp C0 := Real.exp_pos _
  have hσ : 0 < s1 n := hs.pos n (by linarith)
  obtain ⟨astar, hamem, hz⟩ := exists_zero hs (by linarith) hx1 hx2
  have hastar : |astar - n| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hamem.1], by linarith [hamem.2]⟩
  have hς := hs.varsigma_le hn1 hx1 hx2
  set σ := s1 n with hσdef
  set ς := (s n - x) / σ with hςdef
  set δ := C0 * Real.exp C0 / (2 * n) with hδdef
  have hδ : δ ≤ 1 / 8 := by
    rw [hδdef, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hn2]
  have hb := b_sub_ς hs hn hastar hz
  rw [← hςdef, ← hδdef] at hb
  have hbb : |n - astar| ≤ 3 / 4 := by rw [abs_sub_comm]; linarith
  -- the model function and the remainder
  set P : ℝ → ℝ := fun a => Real.log ((a - astar) ^ 2) - Real.log ((a - n + ς) ^ 2) with hPdef
  set ρ : ℝ → ℝ := fun a => phiF s x n σ ς a - P a with hρdef
  have hcont : ∀ f : ℝ → ℝ, (∀ a ∈ Icc (n - 3 / 2) (n + 3 / 2), ContinuousAt f a) →
      ContinuousOn f (Icc (n - 3 / 2) (n + 3 / 2)) := fun f hf a ha => (hf a ha).continuousWithinAt
  have hs_cont : ContinuousOn (fun a => (s a - x) ^ 2) (Icc (n - 3 / 2) (n + 3 / 2)) := by
    refine hcont _ (fun a ha => ?_)
    have := (hs.d0 a (by linarith [ha.1])).continuousAt
    fun_prop
  have hP_int : IntervalIntegrable P volume (n - 3 / 2) (n + 3 / 2) := by
    have h := (intervalIntegrable_Pu (n - astar) ς).comp_sub_right n
    have hfun : P = fun x => (fun u : ℝ => Real.log ((u + (n - astar)) ^ 2) - Real.log ((u + ς) ^ 2)) (x - n) := by
      funext a
      simp only [hPdef]
      rw [show a - n + (n - astar) = a - astar by ring]
    rw [hfun, show n - 3 / 2 = -(3 / 2) + n by ring, show n + 3 / 2 = 3 / 2 + n by ring]
    exact h
  have hrho_pt : ∀ a, a ∈ Ioc (n - 3 / 2) (n + 3 / 2) → a ≠ astar → a - n + ς ≠ 0 → ‖ρ a‖ ≤ 6 * C0 / n := by
    intro a ha hne hτ
    have h := logD_factor hs hn hastar hz (a := a) (abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩) hne
    have e1 : Real.log ((σ * (a - n + ς)) ^ 2) = 2 * Real.log σ + Real.log ((a - n + ς) ^ 2) := by
      rw [mul_pow, Real.log_mul (pow_ne_zero 2 hσ.ne') (pow_ne_zero 2 hτ), Real.log_pow]; push_cast; ring
    have : ρ a = Real.log ((s a - x) ^ 2) - Real.log ((a - astar) ^ 2) - 2 * Real.log σ := by
      simp only [hρdef, phiF, hPdef]; rw [e1]; ring
    rw [Real.norm_eq_abs, this]; exact h
  have hae : ∀ᵐ a ∂(volume : MeasureTheory.Measure ℝ), a ∈ Ioc (n - 3 / 2) (n + 3 / 2) → ‖ρ a‖ ≤ 6 * C0 / n := by
    have hcount : ({astar, n - ς} : Set ℝ).Countable := (Set.toFinite _).countable
    filter_upwards [hcount.ae_notMem volume] with a haS haI
    exact hrho_pt a haI (fun h => haS (by simp [h])) (fun h => haS (by simp; right; linarith))
  have hρ_int : IntervalIntegrable ρ volume (n - 3 / 2) (n + 3 / 2) := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => 6 * C0 / n) intervalIntegrable_const ?_ ?_
    · rw [Set.uIoc_of_le (by linarith)]
      have h1 : ContinuousOn (fun a => (σ * (a - n + ς)) ^ 2) (Icc (n - 3 / 2) (n + 3 / 2)) := by fun_prop
      have h2 : ContinuousOn (fun a => (a - astar) ^ 2) (Icc (n - 3 / 2) (n + 3 / 2)) := by fun_prop
      have h3 : ContinuousOn (fun a => (a - n + ς) ^ 2) (Icc (n - 3 / 2) (n + 3 / 2)) := by fun_prop
      exact ((aesm_log hs_cont).sub (aesm_log h1)).sub ((aesm_log h2).sub (aesm_log h3))
    · rw [Set.uIoc_of_le (by linarith)]
      exact (ae_restrict_iff' measurableSet_Ioc).mpr hae
  have hphi_eq : phiF s x n σ ς = fun a => P a + ρ a := by funext a; simp only [hρdef]; ring
  have hφ_int : IntervalIntegrable (phiF s x n σ ς) volume (n - 3 / 2) (n + 3 / 2) := by
    rw [hphi_eq]; exact hP_int.add hρ_int
  refine ⟨hφ_int, ?_⟩
  have hI : ∫ a in (n - 3 / 2)..(n + 3 / 2), phiF s x n σ ς a =
      (∫ a in (n - 3 / 2)..(n + 3 / 2), P a) + ∫ a in (n - 3 / 2)..(n + 3 / 2), ρ a := by
    rw [hphi_eq]; exact intervalIntegral.integral_add hP_int hρ_int
  have hPint : ∫ a in (n - 3 / 2)..(n + 3 / 2), P a = ∫ u in (-(3 / 2 : ℝ))..(3 / 2),
      (Real.log ((u + (n - astar)) ^ 2) - Real.log ((u + ς) ^ 2)) := by
    have hfun : P = fun x => (fun u : ℝ => Real.log ((u + (n - astar)) ^ 2) - Real.log ((u + ς) ^ 2)) (x - n) := by
      funext a; simp only [hPdef]; rw [show a - n + (n - astar) = a - astar by ring]
    rw [hfun, intervalIntegral.integral_comp_sub_right (fun u : ℝ => Real.log ((u + (n - astar)) ^ 2) -
      Real.log ((u + ς) ^ 2)) n]
    congr 1 <;> ring
  have hP4 : |∫ a in (n - 3 / 2)..(n + 3 / 2), P a| ≤ 4 * δ := by
    rw [hPint]
    exact (intP_bound (by linarith) hς).trans (by linarith)
  have hρ3 : |∫ a in (n - 3 / 2)..(n + 3 / 2), ρ a| ≤ 3 * (6 * C0 / n) := by
    have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := ρ) (g := fun _ => 6 * C0 / n)
      (by linarith : n - 3 / 2 ≤ n + 3 / 2) (by filter_upwards [hae] with a ha hI using ha hI) intervalIntegrable_const
    rw [Real.norm_eq_abs] at this
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    refine this.trans (le_of_eq ?_)
    ring
  -- the three sites
  have hphi0 : phiF s x n σ ς n = 0 := by
    unfold phiF
    have : σ * (n - n + ς) = s n - x := by rw [hςdef, sub_self, zero_add]; field_simp
    rw [this]; ring
  have hp1 := phi_pm_one hs hn hastar hz hς (by rw [← hδdef] at *; exact hδ) (m := 1) (by norm_num)
  have hp2 := phi_pm_one hs hn hastar hz hς (by rw [← hδdef] at *; exact hδ) (m := -1) (by norm_num)
  rw [← hςdef, ← hδdef, ← hσdef] at hp1 hp2
  rw [show n - 1 = n + (-1) by ring]
  rw [hI, hphi0, add_zero]
  have hsum : |phiF s x n σ ς (n + -1) + phiF s x n σ ς (n + 1) - ((∫ a in (n - 3 / 2)..(n + 3 / 2), P a) +
      ∫ a in (n - 3 / 2)..(n + 3 / 2), ρ a)| ≤ |phiF s x n σ ς (n + -1)| + |phiF s x n σ ς (n + 1)| +
      |∫ a in (n - 3 / 2)..(n + 3 / 2), P a| + |∫ a in (n - 3 / 2)..(n + 3 / 2), ρ a| := by
    have h1 := abs_sub (phiF s x n σ ς (n + -1) + phiF s x n σ ς (n + 1))
      ((∫ a in (n - 3 / 2)..(n + 3 / 2), P a) + ∫ a in (n - 3 / 2)..(n + 3 / 2), ρ a)
    have h2 := abs_add_le (phiF s x n σ ς (n + -1)) (phiF s x n σ ς (n + 1))
    have h4 := abs_add_le (∫ a in (n - 3 / 2)..(n + 3 / 2), P a) (∫ a in (n - 3 / 2)..(n + 3 / 2), ρ a)
    linarith
  refine hsum.trans ?_
  have hK : (18 * C0 * Real.exp C0 + 30 * C0) / n = 36 * δ + 30 * C0 / n := by
    rw [hδdef]; field_simp; ring
  rw [hK]
  have hp1' : |phiF s x n σ ς (n + 1)| ≤ 16 * δ + 6 * (C0 / n) := by
    have := hp1; rwa [mul_div_assoc] at this
  have hp2' : |phiF s x n σ ς (n + -1)| ≤ 16 * δ + 6 * (C0 / n) := by
    have := hp2; rwa [mul_div_assoc] at this
  have hρ3' : |∫ a in (n - 3 / 2)..(n + 3 / 2), ρ a| ≤ 18 * (C0 / n) := by
    refine hρ3.trans (le_of_eq ?_); ring
  have hK' : 36 * δ + 30 * C0 / n = 36 * δ + 30 * (C0 / n) := by rw [mul_div_assoc]
  rw [hK']
  linarith [hp1', hp2', hP4, hρ3', hsum]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE6.central_phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms central_phi

end FormalResearch.ModularBootstrap.FiveTerm.UpperE6
