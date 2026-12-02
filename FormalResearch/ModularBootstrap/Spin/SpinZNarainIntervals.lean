module

public import Mathlib

/-!
# SPIN-Z Part A: disjointness of the singular Narain intervals (`eq:L8`, `spinnotes:L2`(1))

The singular weight `g_sing` of `eq:L8` is supported (in its singular part) on the intervals
`(sqrt(2J) - r_J, sqrt(2J) + r_J)`, `J >= 1`, `r_J = 1/(4 sqrt(2J))`.  Proved:
* `narain_gap`: `sqrt(2J) + r_J <= sqrt(2(J+1)) - r_{J+1}` (the paper's ratio estimate
  `(s' - s)/(r_J + r_{J+1}) >= 8 sqrt 2/(3 + 2 sqrt 2) > 1` in the form `8 s s' >= (s + s')^2`);
* `narain_intervals_disjoint`: the intervals for `J < J'` are disjoint.
-/

@[expose] public section

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- Centre `sqrt(2J)` of the `J`-th singular Narain interval. -/
noncomputable def narC (J : ℕ) : ℝ := Real.sqrt (2 * J)

/-- Radius `r_J = 1/(4 sqrt(2J))`. -/
noncomputable def narR (J : ℕ) : ℝ := 1 / (4 * Real.sqrt (2 * J))

/-- The `J`-th open interval `(sqrt(2J) - r_J, sqrt(2J) + r_J)`. -/
noncomputable def narI (J : ℕ) : Set ℝ := Set.Ioo (narC J - narR J) (narC J + narR J)

lemma narC_pos {J : ℕ} (hJ : 1 ≤ J) : 0 < narC J := by
  unfold narC
  have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  exact Real.sqrt_pos.mpr (by linarith)

/-- Gap between consecutive intervals. -/
theorem narain_gap {J : ℕ} (hJ : 1 ≤ J) : narC J + narR J ≤ narC (J + 1) - narR (J + 1) := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  set s := narC J with hs
  set t := narC (J + 1) with ht
  have hs0 : 0 < s := narC_pos hJ
  have ht0 : 0 < t := narC_pos (by omega)
  have hs2 : s ^ 2 = 2 * J := Real.sq_sqrt (by positivity)
  have ht2 : t ^ 2 = 2 * J + 2 := by
    rw [ht, narC, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hst : s ≤ t := by nlinarith
  have hR : narR J = 1 / (4 * s) := rfl
  have hR' : narR (J + 1) = 1 / (4 * t) := rfl
  rw [hR, hR']
  -- key: 8 s t >= (s + t)^2
  have hkey : (s + t) ^ 2 ≤ 8 * s * t := by
    have hd : t ^ 2 ≤ 2 * s ^ 2 := by nlinarith
    nlinarith [sq_nonneg (t - s), mul_pos hs0 ht0]
  have hdiff : t - s = 2 / (s + t) := by
    rw [eq_div_iff (by linarith)]; nlinarith
  have : 1 / (4 * s) + 1 / (4 * t) ≤ t - s := by
    rw [hdiff]
    have hpos : 0 < s + t := by linarith
    rw [show 1 / (4 * s) + 1 / (4 * t) = (s + t) / (4 * s * t) by field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) hpos]
    nlinarith
  linarith

/-- The lower endpoint `sqrt(2K) - r_K` is nondecreasing for `K >= 1`. -/
lemma narain_lower_mono {K : ℕ} (hK : 1 ≤ K) :
    narC K - narR K ≤ narC (K + 1) - narR (K + 1) := by
  have hC : narC K ≤ narC (K + 1) := by
    unfold narC; exact Real.sqrt_le_sqrt (by push_cast; linarith)
  have hs0 := narC_pos hK
  have hR : narR (K + 1) ≤ narR K := by
    unfold narR narC at *
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have : Real.sqrt (2 * (K : ℝ)) ≤ Real.sqrt (2 * ((K + 1 : ℕ) : ℝ)) := hC
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

theorem narain_intervals_disjoint {J J' : ℕ} (hJ : 1 ≤ J) (h : J < J') :
    Disjoint (narI J) (narI J') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hlow : ∀ n : ℕ, narC (J + 1) - narR (J + 1) ≤ narC (J + 1 + n) - narR (J + 1 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := narain_lower_mono (K := J + 1 + n) (by omega)
      rw [show J + 1 + (n + 1) = J + 1 + n + 1 by ring]
      linarith
  obtain ⟨n, rfl⟩ : ∃ n, J' = J + 1 + n := ⟨J' - (J + 1), by omega⟩
  have h1 := narain_gap hJ
  have h2 := hlow n
  have hx1 := hx.2
  have hx2 := hx'.1
  linarith

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.narain_intervals_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.narain_intervals_disjoint

end FormalResearch.ModularBootstrap.Spin.SpinZ
