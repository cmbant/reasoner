module

public import Mathlib
public import FormalResearch.ModularBootstrap.Spin.SpinZNarainIntervals
public import FormalResearch.ModularBootstrap.Spin.SpinZEnclosures

/-!
# SPIN-Z Part A: the Narain weights `g`, `g_sing` (`eq:L8`) and `Lambda_a`

Paper III, `spinning_integer_liouville.tex`, `spinnotes:L2`: `gamma = (1/8) log 1728`
(`gammaK`, `SpinZEnclosures`), `Lambda_a = e^{2 gamma a}`, `g(R) = 3 sqrt 3 / (pi (R^3 + R^{-3}))` and
the singular weight
`g_sing(R) = g(R) + sum_{J >= 1} J^{-3} 1_{|R - sqrt(2J)| < r_J} |R - sqrt(2J)|^{-4/5}`.

Proved: `g > 0`, `g(R) >= (3 sqrt 3/(2 pi)) R^{-3}` for `R >= 1`; `gSing >= g`;
**`gSing_eq_of_mem`**: on the `J`-th interval `narI J` only the `J`-th singular term is present
(this is where `narain_intervals_disjoint` is used), so `g_sing(R) = g(R) + J^{-3}|R - sqrt(2J)|^{-4/5}`.
-/

@[expose] public section

open scoped Real

namespace FormalResearch.ModularBootstrap.Spin.SpinZ

/-- `Lambda_a = e^{2 gamma a}`. -/
noncomputable def lamA (a : ℝ) : ℝ := Real.exp (2 * gammaK * a)

lemma lamA_pos (a : ℝ) : 0 < lamA a := Real.exp_pos _

/-- `g(R) = 3 sqrt 3 / (pi (R^3 + R^{-3}))`. -/
noncomputable def gNar (R : ℝ) : ℝ := 3 * Real.sqrt 3 / (π * (R ^ 3 + (R ^ 3)⁻¹))

lemma gNar_pos {R : ℝ} (hR : 0 < R) : 0 < gNar R := by
  unfold gNar; positivity

/-- `g(R) >= (3 sqrt 3/(2 pi)) R^{-3}` for `R >= 1`. -/
lemma gNar_ge {R : ℝ} (hR : 1 ≤ R) : 3 * Real.sqrt 3 / (2 * π) * (R ^ 3)⁻¹ ≤ gNar R := by
  have h0 : 0 < R := by linarith
  have h3 : 1 ≤ R ^ 3 := one_le_pow₀ hR
  have hinv : (R ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h3
  have hsum : R ^ 3 + (R ^ 3)⁻¹ ≤ 2 * R ^ 3 := by linarith
  unfold gNar
  have hp : 0 < π := Real.pi_pos
  have hs : 0 < Real.sqrt 3 := by positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (R ^ 3)⁻¹ * (R ^ 3) = 1 := inv_mul_cancel₀ (by positivity)
  nlinarith [mul_pos hs hp, mul_le_mul_of_nonneg_left hsum (mul_pos hs hp).le,
    mul_nonneg (mul_pos hs hp).le (inv_nonneg.mpr (pow_pos h0 3).le)]

open scoped Classical in
/-- The `J`-th singular term `J^{-3} 1_{R in I_J} |R - sqrt(2J)|^{-4/5}`
(the `J = 0` term vanishes: `narI 0 = (0, 0)` is empty). -/
noncomputable def singTerm (J : ℕ) (R : ℝ) : ℝ :=
  if R ∈ narI J then ((J : ℝ) ^ 3)⁻¹ * |R - narC J| ^ (-(4 / 5 : ℝ)) else 0

lemma singTerm_nonneg (J : ℕ) (R : ℝ) : 0 ≤ singTerm J R := by
  unfold singTerm
  split_ifs
  · positivity
  · exact le_rfl

/-- The singular weight `g_sing` of `eq:L8`. -/
noncomputable def gSing (R : ℝ) : ℝ := gNar R + ∑' J : ℕ, singTerm J R

lemma gSing_ge_gNar (R : ℝ) : gNar R ≤ gSing R := by
  unfold gSing
  have : 0 ≤ ∑' J : ℕ, singTerm J R := tsum_nonneg (fun J => singTerm_nonneg J R)
  linarith

lemma narI_zero : narI 0 = ∅ := by
  simp [narI, narC, narR]

/-- A point lies in at most one of the intervals `narI J`, `J >= 1` (disjointness, `eq:L8`). -/
lemma narI_unique {J J' : ℕ} (hJ : 1 ≤ J) {R : ℝ} (h : R ∈ narI J) (h' : R ∈ narI J') :
    J' = J := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · rcases Nat.eq_zero_or_pos J' with h0 | hpos
    · subst h0; simp [narI_zero] at h'
    · exact Set.disjoint_left.mp (narain_intervals_disjoint hpos hlt) h' h
  · exact Set.disjoint_left.mp (narain_intervals_disjoint hJ hgt) h h'

/-- On `narI J` (`J >= 1`) only the `J`-th singular term survives:
`g_sing(R) = g(R) + J^{-3} |R - sqrt(2J)|^{-4/5}`. -/
theorem gSing_eq_of_mem {J : ℕ} (hJ : 1 ≤ J) {R : ℝ} (hR : R ∈ narI J) :
    gSing R = gNar R + ((J : ℝ) ^ 3)⁻¹ * |R - narC J| ^ (-(4 / 5 : ℝ)) := by
  unfold gSing
  have : ∑' J' : ℕ, singTerm J' R = singTerm J R := by
    refine tsum_eq_single J fun J' hJ' => ?_
    have h' : R ∉ narI J' := fun h' => hJ' (narI_unique hJ hR h')
    simp [singTerm, h']
  rw [this]
  simp [singTerm, hR]

/-- info: 'FormalResearch.ModularBootstrap.Spin.SpinZ.gSing_eq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.ModularBootstrap.Spin.SpinZ.gSing_eq_of_mem

end FormalResearch.ModularBootstrap.Spin.SpinZ
