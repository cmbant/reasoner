module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidShift
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Site
public import FormalResearch.ModularBootstrap.FiveTerm.UpperTipMatch
public import FormalResearch.Special.AirySiteCurve
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA4

/-!
# FIVE-U assembly A4: geometry of a Voronoi cell against the curve cell

The Voronoi cell of `a_n` (`AiryCell n`) and the curve cell `[κ s(n-1/2), κ s(n+1/2)]` of `airySite` differ by `≤ 2 K_0 σ/n` at
each end, `σ = κ s'(n)` (`site_dev`: Taylor of the taper at `n` with `|s''| ≤ C_0 s'/n`).  Consequences (`n ≥ 8 K_0`):
the Voronoi cell lies within `5σ/8` of `|a_n|` (so `|ς| ≤ 5/8`), the clamp `v'` of `v` to the curve cell is within `2K_0σ/n` of `v`,
and an overflowing `v` (`v ∉` curve cell) is at distance `≥ 3σ/8` from `|a_n|`, as is `v'`; every point within `5σ/8` of `|a_n|`
is at distance `≥ Δ_k/4` from `|a_k|`, `k ≠ n`.  `eul_shift`: the Euler factor changes by `≤ exp(4π τ)` under `|ς - ς'| ≤ τ`
when `1/4 ≤ |ς|, |ς'| ≤ 3/4`.  Class: proved.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGeom

open FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm

/-- The absolute constant of the cell geometry (`C_0 (1 + e^{C_0})`, `C_0 = 400000`). -/
noncomputable def K0g : ℝ := 400000 * (1 + Real.exp 400000)

lemma K0g_pos : 0 < K0g := by unfold K0g; positivity

lemma K0g_ge : 1 ≤ K0g := by
  unfold K0g
  have := Real.exp_pos 400000
  nlinarith only [this]

/-- Displacement of the taper curve at `n + m`, `|m| ≤ 1`: `|κ s(n+m) - |a_n| - m σ| ≤ K_0 σ/n`. -/
lemma site_dev {n : ℕ} (hn : 2 ≤ n) {m : ℝ} (hm : |m| ≤ 1) :
    |kappaComb * airySite ((n : ℝ) + m) - |airyZero n| - m * (kappaComb * airySite1 n)| ≤
      (kappaComb * airySite1 n) * K0g / n := by
  have hκ := kappaComb_pos
  have hs := airySite_scaleHyp
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn2]
  have ht := hs.taylor (n := (n : ℝ)) (m := m) hn2 (by linarith only [hm, hn2])
  have hb2 := hs.b2 (n : ℝ) (by linarith only [hn2])
  have hs1 := hs.pos (n : ℝ) (by linarith only [hn2])
  have hsn : airySite n = |airyZero n| / kappaComb := airySite_nodes (by omega)
  have e1 : kappaComb * airySite n = |airyZero n| := by rw [hsn]; field_simp
  have hm2 : m ^ 2 ≤ 1 := by
    have : |m| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg m) hm
    rwa [sq_abs] at this
  have hm3 : |m| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg m) hm
  set E := Real.exp 400000 with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by norm_num)
  set R := airySite ((n : ℝ) + m) - airySite n - m * airySite1 n - m ^ 2 / 2 * airySite2 n with hR
  have key : kappaComb * airySite ((n : ℝ) + m) - |airyZero n| - m * (kappaComb * airySite1 n) =
      kappaComb * (R + m ^ 2 / 2 * airySite2 n) := by
    rw [← e1, hR]; ring
  rw [key, abs_mul, abs_of_pos hκ]
  have hR1 : |R| ≤ 400000 * E * airySite1 n / n := by
    refine ht.trans ?_
    have h1 : 4 * 400000 * E * airySite1 n / (n : ℝ) ^ 2 * |m| ^ 3 / 6 ≤
        4 * 400000 * E * airySite1 n / (n : ℝ) ^ 2 / 6 := by
      have : 0 ≤ 4 * 400000 * E * airySite1 n / (n : ℝ) ^ 2 := by positivity
      rw [mul_div_assoc]
      calc 4 * 400000 * E * airySite1 n / (n : ℝ) ^ 2 * (|m| ^ 3 / 6) ≤
          4 * 400000 * E * airySite1 n / (n : ℝ) ^ 2 * (1 / 6) :=
            mul_le_mul_of_nonneg_left (by linarith only [hm3]) this
        _ = _ := by ring
    refine h1.trans ?_
    rw [div_div, div_le_div_iff₀ (by positivity) hn0]
    have h0 : 0 ≤ E * airySite1 n := by positivity
    have h6 : (0 : ℝ) ≤ 6 * (n : ℝ) ^ 2 - 4 * n := by nlinarith only [hn2]
    have := mul_nonneg (mul_nonneg h0 (by norm_num : (0 : ℝ) ≤ 400000)) h6
    nlinarith only [this]
  have hq : |m ^ 2 / 2 * airySite2 n| ≤ 400000 * airySite1 n / n / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ m ^ 2 / 2)]
    have : |airySite2 n| ≤ 400000 * airySite1 n / n := hb2
    calc m ^ 2 / 2 * |airySite2 n| ≤ 1 / 2 * (400000 * airySite1 n / n) :=
          mul_le_mul (by linarith only [hm2]) this (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hsum : |R + m ^ 2 / 2 * airySite2 n| ≤ airySite1 n * K0g / n := by
    refine (abs_add_le _ _).trans ?_
    have e : airySite1 n * K0g / n = airySite1 n * (400000 * (1 + E)) / n := by rw [K0g]
    rw [e]
    have h2 : 400000 * E * airySite1 n / n + 400000 * airySite1 n / n / 2 =
        airySite1 n * (400000 * (E + 1 / 2)) / n := by field_simp
    have h3 : airySite1 n * (400000 * (E + 1 / 2)) / n ≤ airySite1 n * (400000 * (1 + E)) / n := by
      apply div_le_div_of_nonneg_right _ hn0.le
      exact mul_le_mul_of_nonneg_left (by linarith only [hE1]) hs1.le
    linarith only [hR1, hq, h2, h3]
  calc kappaComb * |R + m ^ 2 / 2 * airySite2 n| ≤ kappaComb * (airySite1 n * K0g / n) :=
        mul_le_mul_of_nonneg_left hsum hκ.le
    _ = _ := by ring

lemma abs_airy_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : |airyZero i| < |airyZero j| := by
  have := airyZero_lt_of_lt hi hij
  rw [abs_of_neg (airyZero_neg i), abs_of_neg (airyZero_neg j)]; linarith only [this]

lemma sigma_pos (n : ℕ) (hn : 1 ≤ n) : 0 < kappaComb * airySite1 n :=
  mul_pos kappaComb_pos (airySite_scaleHyp.pos (n : ℝ) (by exact_mod_cast hn))

/-- The neighbouring zeros are at distance `σ ± K_0 σ/n`. -/
lemma vor_gap {n : ℕ} (hn : 2 ≤ n) :
    |(|airyZero (n + 1)| - |airyZero n|) - kappaComb * airySite1 n| ≤ (kappaComb * airySite1 n) * K0g / n ∧
    |(|airyZero n| - |airyZero (n - 1)|) - kappaComb * airySite1 n| ≤ (kappaComb * airySite1 n) * K0g / n := by
  have hκ := kappaComb_pos
  constructor
  · have h := site_dev hn (m := 1) (by norm_num)
    have e : airySite ((n : ℝ) + 1) = |airyZero (n + 1)| / kappaComb := by
      have := airySite_nodes (k := n + 1) (by omega)
      push_cast at this; exact this
    rw [e, mul_div_cancel₀ _ hκ.ne', one_mul] at h
    exact h
  · have h := site_dev hn (m := -1) (by norm_num)
    have e : airySite ((n : ℝ) + -1) = |airyZero (n - 1)| / kappaComb := by
      have := airySite_nodes (k := n - 1) (by omega)
      rw [Nat.cast_sub (by omega)] at this
      simpa [sub_eq_add_neg] using this
    rw [e, mul_div_cancel₀ _ hκ.ne'] at h
    have : |airyZero (n - 1)| - |airyZero n| - -1 * (kappaComb * airySite1 n) =
        -((|airyZero n| - |airyZero (n - 1)|) - kappaComb * airySite1 n) := by ring
    rw [this, abs_neg] at h
    exact h

/-- The Voronoi cell lies within `5σ/8` of `|a_n|`. -/
lemma cell_near {n : ℕ} (hn : 2 ≤ n) (hK : 4 * K0g ≤ n) {v : ℝ} (hc : UpperDesign.AiryCell n v) :
    abs (v - |airyZero n|) ≤ 5 / 8 * (kappaComb * airySite1 n) := by
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨g1, g2⟩ := vor_gap hn
  have hσ := sigma_pos n (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set σ := kappaComb * airySite1 n with hσd
  have hq : σ * K0g / n ≤ σ / 4 := by
    rw [div_le_div_iff₀ hn0 (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left hK hσ.le]
  rw [abs_le] at g1 g2 ⊢
  constructor <;> linarith only [g1.1, g1.2, g2.1, g2.2, h1, h2, hq]

/-- Position of the ends of the curve cell. -/
lemma curve_ends {n : ℕ} (hn : 2 ≤ n) :
    |kappaComb * airySite ((n : ℝ) + 1 / 2) - |airyZero n| - 1 / 2 * (kappaComb * airySite1 n)| ≤
        (kappaComb * airySite1 n) * K0g / n ∧
    |kappaComb * airySite ((n : ℝ) - 1 / 2) - |airyZero n| + 1 / 2 * (kappaComb * airySite1 n)| ≤
        (kappaComb * airySite1 n) * K0g / n := by
  constructor
  · exact site_dev hn (m := 1 / 2) (by rw [abs_of_pos (by norm_num)]; norm_num)
  · have h := site_dev hn (m := -(1 / 2)) (by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num)
    rw [← sub_eq_add_neg] at h
    have e : kappaComb * airySite ((n : ℝ) - 1 / 2) - |airyZero n| + 1 / 2 * (kappaComb * airySite1 n) =
        kappaComb * airySite ((n : ℝ) - 1 / 2) - |airyZero n| - -(1 / 2) * (kappaComb * airySite1 n) := by ring
    rw [e]; exact h

/-- The overflow geometry: if `v` of the Voronoi cell is outside the curve cell, its clamp `v'` is within `2 K_0 σ/n` and both
are at distance in `[3σ/8, 5σ/8]` from `|a_n|`. -/
lemma overflow_geom {n : ℕ} (hn : 2 ≤ n) (hK : 8 * K0g ≤ n) {v : ℝ} (hc : UpperDesign.AiryCell n v)
    (hov : ¬ (kappaComb * airySite ((n : ℝ) - 1 / 2) ≤ v ∧ v ≤ kappaComb * airySite ((n : ℝ) + 1 / 2))) :
    ∃ v' : ℝ, kappaComb * airySite ((n : ℝ) - 1 / 2) ≤ v' ∧ v' ≤ kappaComb * airySite ((n : ℝ) + 1 / 2) ∧
      |v - v'| ≤ 2 * (kappaComb * airySite1 n) * K0g / n ∧
      3 / 8 * (kappaComb * airySite1 n) ≤ abs (v - |airyZero n|) ∧
      3 / 8 * (kappaComb * airySite1 n) ≤ abs (v' - |airyZero n|) ∧
      abs (v' - |airyZero n|) ≤ 5 / 8 * (kappaComb * airySite1 n) := by
  obtain ⟨c1, c2⟩ := curve_ends hn
  obtain ⟨g1, g2⟩ := vor_gap hn
  obtain ⟨h1, h2⟩ := hc
  have hσ := sigma_pos n (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set σ := kappaComb * airySite1 n with hσd
  have hq : σ * K0g / n ≤ σ / 8 := by
    rw [div_le_div_iff₀ hn0 (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left hK hσ.le]
  have hq0 : 0 ≤ σ * K0g / n := by have := K0g_pos; positivity
  have e2 : 2 * σ * K0g / n = 2 * (σ * K0g / n) := by ring
  rw [abs_le] at c1 c2 g1 g2
  rw [not_and_or, not_le, not_le] at hov
  rcases hov with hlo | hhi
  · -- v below the curve cell
    refine ⟨kappaComb * airySite ((n : ℝ) - 1 / 2), le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · linarith only [c1.1, c2.2, hq, hq0, hσ]
    · rw [abs_le]; constructor <;> linarith only [e2, c2.1, c2.2, g2.1, g2.2, h1, hlo, hq0, hq]
    · rw [abs_of_neg (by linarith only [c2.1, c2.2, hlo, hq, hσ])]; linarith only [c2.1, c2.2, hlo, hq, hσ]
    · rw [abs_of_neg (by linarith only [c2.1, c2.2, hlo, hq, hσ])]; linarith only [c2.1, c2.2, hq, hσ]
    · rw [abs_of_neg (by linarith only [c2.1, c2.2, hlo, hq, hσ])]; linarith only [c2.1, c2.2, hq, hσ]
  · -- v above the curve cell
    refine ⟨kappaComb * airySite ((n : ℝ) + 1 / 2), by linarith only [c1.1, c2.2, hq, hq0, hσ], le_rfl, ?_, ?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith only [e2, c1.1, c1.2, g1.1, g1.2, h2, hhi, hq0, hq]
    · rw [abs_of_pos (by linarith only [c1.1, c1.2, hhi, hq, hσ])]; linarith only [c1.1, c1.2, hhi, hq, hσ]
    · rw [abs_of_pos (by linarith only [c1.1, c1.2, hhi, hq, hσ])]; linarith only [c1.1, c1.2, hq, hσ]
    · rw [abs_of_pos (by linarith only [c1.1, c1.2, hhi, hq, hσ])]; linarith only [c1.1, c1.2, hq, hσ]

/-- Every point within `5σ/8` of `|a_n|` is at distance `≥ Δ_k/4` from `|a_k|`, `k ≠ n`. -/
lemma far_dist {n : ℕ} (hn : 2 ≤ n) (hK : 8 * K0g ≤ n) {x : ℝ}
    (hx : abs (x - |airyZero n|) ≤ 5 / 8 * (kappaComb * airySite1 n)) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≠ n) :
    |airyZero k - airyZero n| ≤ 4 * abs (x - |airyZero k|) := by
  obtain ⟨g1, g2⟩ := vor_gap hn
  have hσ := sigma_pos n (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set σ := kappaComb * airySite1 n with hσd
  have hq : σ * K0g / n ≤ σ / 8 := by
    rw [div_le_div_iff₀ hn0 (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left hK hσ.le]
  rw [abs_le] at g1 g2 hx
  have eΔ : |airyZero k - airyZero n| = abs (|airyZero k| - |airyZero n|) := by
    rw [abs_of_neg (airyZero_neg k), abs_of_neg (airyZero_neg n)]
    rw [← abs_neg]; congr 1; ring
  have hΔ : 7 / 8 * σ ≤ abs (|airyZero k| - |airyZero n|) := by
    rcases lt_or_gt_of_ne hkn with hlt | hgt
    · have hm : |airyZero k| ≤ |airyZero (n - 1)| := by
        rcases (show k ≤ n - 1 by omega).eq_or_lt with h | h
        · rw [h]
        · exact (abs_airy_lt (by omega) h).le
      rw [abs_sub_comm, abs_of_nonneg (by linarith only [abs_airy_lt (by omega : 1 ≤ k) hlt])]
      linarith only [hm, g2.1, hq]
    · have hm : |airyZero (n + 1)| ≤ |airyZero k| := by
        rcases (show n + 1 ≤ k by omega).eq_or_lt with h | h
        · rw [h]
        · exact (abs_airy_lt (by omega) h).le
      rw [abs_of_nonneg (by linarith only [abs_airy_lt (by omega : 1 ≤ n) hgt])]
      linarith only [hm, g1.1, hq]
  rw [eΔ]
  have h3 : abs (|airyZero k| - |airyZero n|) ≤ abs (|airyZero k| - x) + abs (x - |airyZero n|) := by
    have := abs_add_le (|airyZero k| - x) (x - |airyZero n|)
    rwa [show |airyZero k| - x + (x - |airyZero n|) = |airyZero k| - |airyZero n| by ring] at this
  have h4 : abs (x - |airyZero k|) = abs (|airyZero k| - x) := abs_sub_comm _ _
  rw [h4]
  have hx' : abs (x - |airyZero n|) ≤ 5 / 8 * σ := abs_le.2 hx
  nlinarith only [h3, hΔ, hx', hσ]

/-- `sin² x - sin² y = sin(x+y) sin(x-y)`, so `|sin² x - sin² y| ≤ |x - y|`. -/
lemma abs_sin_sq_sub_le (x y : ℝ) : |Real.sin x ^ 2 - Real.sin y ^ 2| ≤ |x - y| := by
  have e : Real.sin x ^ 2 - Real.sin y ^ 2 = Real.sin (x + y) * Real.sin (x - y) := by
    rw [Real.sin_add, Real.sin_sub]
    have h1 := Real.sin_sq_add_cos_sq x
    have h2 := Real.sin_sq_add_cos_sq y
    nlinarith only [h1, h2]
  rw [e, abs_mul]
  calc |Real.sin (x + y)| * |Real.sin (x - y)| ≤ 1 * |x - y| :=
        mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs (abs_nonneg _) (by norm_num)
    _ = |x - y| := one_mul _

lemma sin_sq_ge_half {ς : ℝ} (h1 : 1 / 4 ≤ |ς|) (h2 : |ς| ≤ 3 / 4) : 1 / 2 ≤ Real.sin (π * ς) ^ 2 := by
  have hs : Real.sin (π * ς) ^ 2 = (1 - Real.cos (2 * (π * ς))) / 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  have hc : Real.cos (2 * (π * ς)) ≤ 0 := by
    have hpi := Real.pi_pos
    rw [← Real.cos_abs, show |2 * (π * ς)| = 2 * π * |ς| by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpi]; ring]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith only [h1, h2, hpi]
  rw [hs]; linarith only [hc]

/-- The Euler factor under a displacement of `ς` (`1/4 ≤ |ς|, |ς'| ≤ 3/4`). -/
lemma eul_shift {ς ς' τ S : ℝ} (hS : 0 ≤ S) (h1 : 1 / 4 ≤ |ς|) (h2 : |ς| ≤ 3 / 4) (h1' : 1 / 4 ≤ |ς'|)
    (h2' : |ς'| ≤ 3 / 4) (hτ : |ς - ς'| ≤ τ) :
    (Real.sin (π * ς) ^ 2 + S) / Real.sin (π * ς) ^ 2 ≤
      Real.exp (4 * π * τ) * ((Real.sin (π * ς') ^ 2 + S) / Real.sin (π * ς') ^ 2) := by
  have hpi := Real.pi_pos
  have ha := sin_sq_ge_half h1 h2
  have hb := sin_sq_ge_half h1' h2'
  set a := Real.sin (π * ς) ^ 2 with ha0
  set b := Real.sin (π * ς') ^ 2 with hb'
  have hab : |a - b| ≤ π * τ := by
    refine (abs_sin_sq_sub_le _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos hpi]
    exact mul_le_mul_of_nonneg_left hτ hpi.le
  have hab0 : 0 ≤ π * τ := (abs_nonneg _).trans hab
  have hdiff : a - b ≤ |a - b| := le_abs_self _
  have hdiff' : b - a ≤ |a - b| := by rw [abs_sub_comm]; exact le_abs_self _
  have hb2 : 0 < b := by linarith only [hb]
  have ha2 : 0 < a := by linarith only [ha]
  set d := π * τ with hd
  have hba : b ≤ (1 + 2 * d) * a := by
    have : d ≤ 2 * d * a := by nlinarith only [ha, hab0]
    nlinarith only [hdiff', hab, this]
  have hSa : S / a ≤ (1 + 2 * d) * (S / b) := by
    rw [div_le_iff₀ ha2]
    have h0 : 0 ≤ S / b := by positivity
    have : S / b * b ≤ S / b * ((1 + 2 * d) * a) := mul_le_mul_of_nonneg_left hba h0
    have e : S / b * b = S := by field_simp
    nlinarith only [this, e]
  have e1 : (a + S) / a = 1 + S / a := by field_simp
  have e2 : (b + S) / b = 1 + S / b := by field_simp
  have hex : 1 + 2 * d ≤ Real.exp (4 * π * τ) := by
    have h1 := Real.add_one_le_exp (2 * d)
    have h2 : Real.exp (2 * d) ≤ Real.exp (4 * π * τ) := Real.exp_le_exp.2 (by nlinarith only [hab0, hd])
    linarith only [h1, h2]
  rw [e1, e2]
  have hS0 : 0 ≤ S / b := by positivity
  have hd0 : 0 ≤ 2 * d := by linarith only [hab0]
  calc 1 + S / a ≤ 1 + (1 + 2 * d) * (S / b) := by linarith only [hSa]
    _ ≤ (1 + 2 * d) * (1 + S / b) := by nlinarith only [hS0, hd0]
    _ ≤ Real.exp (4 * π * τ) * (1 + S / b) := mul_le_mul_of_nonneg_right hex (by positivity)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGeom.overflow_geom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms overflow_geom

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGeom.far_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms far_dist

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGeom.eul_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eul_shift

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGeom.cell_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell_near

end FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidGeom
