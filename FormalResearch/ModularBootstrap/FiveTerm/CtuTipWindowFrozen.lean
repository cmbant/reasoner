module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# `ctu:tip-window` (4): the frozen model `σ^{3/2} + (3/2) h σ^{1/2}` cut at count `3/4`

`frozenCount h σ = σ^{3/2} + (3/2) h σ^{1/2}`, `frozenCut h = b(h)` the positive root of `frozenCount h b = 3/4`
(unique for `|h| ≤ 1/6`, and it lies in `[1/4, 4]`), and the frozen first moment
`frozenMoment h = m(h) = (3/4) b(h) - (2/5) b(h)^{5/2} - h b(h)^{3/2}`.  In the variable `s = √σ` the count is the
cubic `s³ + (3/2) h s` (increasing with slope `≥ 1/2` on `s ≥ 1/2` for `|h| ≤ 1/6`).  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowFrozen

/-- The frozen count `σ^{3/2} + (3/2) h σ^{1/2}`. -/
noncomputable def frozenCount (h σ : ℝ) : ℝ := σ ^ (3 / 2 : ℝ) + 3 / 2 * h * σ ^ (1 / 2 : ℝ)

/-- The frozen first-moment integrand primitive `(3/4) σ - (2/5) σ^{5/2} - h σ^{3/2}`. -/
noncomputable def frozenMom (h σ : ℝ) : ℝ := 3 / 4 * σ - 2 / 5 * σ ^ (5 / 2 : ℝ) - h * σ ^ (3 / 2 : ℝ)

open Classical in
/-- `b(h)`: the root of `b^{3/2} + (3/2) h b^{1/2} = 3/4` (in the variable `s = √b ∈ [1/2, 2]`); `1` if there is none. -/
noncomputable def frozenCut (h : ℝ) : ℝ :=
  if H : ∃ s : ℝ, 1 / 2 ≤ s ∧ s ≤ 2 ∧ s ^ 3 + 3 / 2 * h * s = 3 / 4 then H.choose ^ 2 else 1

/-- `m(h) = (3/4) b(h) - (2/5) b(h)^{5/2} - h b(h)^{3/2}`. -/
noncomputable def frozenMoment (h : ℝ) : ℝ := frozenMom h (frozenCut h)

lemma sq_rpow_three_half {s : ℝ} (hs : 0 ≤ s) : (s ^ 2) ^ (3 / 2 : ℝ) = s ^ 3 := by
  rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs, show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

lemma sq_rpow_half {s : ℝ} (hs : 0 ≤ s) : (s ^ 2) ^ (1 / 2 : ℝ) = s := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs]

lemma sq_rpow_five_half {s : ℝ} (hs : 0 ≤ s) : (s ^ 2) ^ (5 / 2 : ℝ) = s ^ 5 := by
  rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs, show ((2 : ℕ) : ℝ) * (5 / 2) = ((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

lemma frozenCount_sq (h : ℝ) {s : ℝ} (hs : 0 ≤ s) : frozenCount h (s ^ 2) = s ^ 3 + 3 / 2 * h * s := by
  unfold frozenCount
  rw [sq_rpow_three_half hs, sq_rpow_half hs]

lemma frozenMom_sq (h : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    frozenMom h (s ^ 2) = 3 / 4 * s ^ 2 - 2 / 5 * s ^ 5 - h * s ^ 3 := by
  unfold frozenMom
  rw [sq_rpow_three_half hs, sq_rpow_five_half hs]

/-- The cubic count is increasing with slope `≥ 1/2` on `[1/2, ∞)` for `|h| ≤ 1/6`. -/
lemma cubic_mono {h s s' : ℝ} (hh : |h| ≤ 1 / 6) (hs : 1 / 2 ≤ s) (hss : s ≤ s') :
    (s' - s) / 2 ≤ (s' ^ 3 + 3 / 2 * h * s') - (s ^ 3 + 3 / 2 * h * s) := by
  have hh' := abs_le.mp hh
  have hs' : 1 / 2 ≤ s' := hs.trans hss
  have h1 : s' ^ 2 + s' * s + s ^ 2 ≥ 3 / 4 := by nlinarith
  have h2 : 3 / 2 * h ≥ -1 / 4 := by linarith
  have e : (s' ^ 3 + 3 / 2 * h * s') - (s ^ 3 + 3 / 2 * h * s) =
      (s' - s) * (s' ^ 2 + s' * s + s ^ 2 + 3 / 2 * h) := by ring
  rw [e]
  have : 1 / 2 ≤ s' ^ 2 + s' * s + s ^ 2 + 3 / 2 * h := by linarith
  nlinarith [sub_nonneg.mpr hss]

lemma exists_root {h : ℝ} (hh : |h| ≤ 1 / 6) : ∃ s : ℝ, 1 / 2 ≤ s ∧ s ≤ 2 ∧ s ^ 3 + 3 / 2 * h * s = 3 / 4 := by
  have hh' := abs_le.mp hh
  have hcont : ContinuousOn (fun s : ℝ => s ^ 3 + 3 / 2 * h * s) (Icc (1 / 2) 2) := by fun_prop
  have h1 : (fun s : ℝ => s ^ 3 + 3 / 2 * h * s) (1 / 2) ≤ 3 / 4 := by
    simp only; nlinarith
  have h2 : 3 / 4 ≤ (fun s : ℝ => s ^ 3 + 3 / 2 * h * s) 2 := by
    simp only; nlinarith
  obtain ⟨s, hs, hse⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 2) hcont ⟨h1, h2⟩
  exact ⟨s, hs.1, hs.2, hse⟩

lemma frozenCut_spec {h : ℝ} (hh : |h| ≤ 1 / 6) :
    ∃ s : ℝ, 1 / 2 ≤ s ∧ s ≤ 2 ∧ s ^ 3 + 3 / 2 * h * s = 3 / 4 ∧ frozenCut h = s ^ 2 := by
  have H := exists_root hh
  refine ⟨H.choose, H.choose_spec.1, H.choose_spec.2.1, H.choose_spec.2.2, ?_⟩
  unfold frozenCut
  split_ifs with H'
  · rfl
  · exact absurd H H'

lemma frozenCount_frozenCut {h : ℝ} (hh : |h| ≤ 1 / 6) : frozenCount h (frozenCut h) = 3 / 4 := by
  obtain ⟨s, hs1, -, hse, hcut⟩ := frozenCut_spec hh
  rw [hcut, frozenCount_sq h (by linarith)]
  exact hse

lemma frozenCut_mem {h : ℝ} (hh : |h| ≤ 1 / 6) : 1 / 4 ≤ frozenCut h ∧ frozenCut h ≤ 4 := by
  obtain ⟨s, hs1, hs2, -, hcut⟩ := frozenCut_spec hh
  rw [hcut]
  constructor <;> nlinarith

/-- Uniqueness: `b(h)` is the only positive root of `b^{3/2} + (3/2) h b^{1/2} = 3/4`. -/
lemma frozenCut_unique {h b : ℝ} (hh : |h| ≤ 1 / 6) (hb : 0 < b) (heq : frozenCount h b = 3 / 4) :
    b = frozenCut h := by
  obtain ⟨s, hs1, hs2, hse, hcut⟩ := frozenCut_spec hh
  have hh' := abs_le.mp hh
  set u := √b with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hbu : b = u ^ 2 := by rw [hu, Real.sq_sqrt hb.le]
  rw [hbu, frozenCount_sq h hu0] at heq
  have hu1 : 1 / 2 ≤ u := by
    by_contra hcon
    push Not at hcon
    nlinarith [sq_nonneg u]
  have hu2 : u ≤ 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith [sq_nonneg u]
  rw [hcut, hbu]
  have : u = s := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := cubic_mono hh hu1 hlt.le
      linarith
    · have := cubic_mono hh hs1 hgt.le
      linarith
  rw [this]

end FormalResearch.ModularBootstrap.FiveTerm.CtuTipWindowFrozen
