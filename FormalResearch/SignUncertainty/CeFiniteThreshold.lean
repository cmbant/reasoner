module

public import FormalResearch.SignUncertainty.CeFiniteNonempty
public import FormalResearch.SignUncertainty.HankelSitesFeasible
public import FormalResearch.SignUncertainty.CtUpper
public import FormalResearch.SignUncertainty.CeNonzeroNeg

/-!
# `prop:ce-finite-attainment`: `T_c^CE` is finite and positive for every real `c > 1/2` (Paper I)

Source: `CFT/sign_uncertainty/paper/ce_radius.tex`, `prop:ce-finite-attainment`: "In particular `T_c^CE` is finite, positive ...
for every real `c > 1/2`".  Finiteness is the case `S = ∅` of `ceFeasible_sites_nonempty` (`CeFiniteNonempty.lean`).
Positivity is not argued through the paper's compactness estimate but through the negative projection: a feasible pair `(h, g)`
gives the `(-1)`-feasible eigenfunction `(g - h)/2` at the same threshold (`ceFeasible_negProj_feasible`; nonzero by
`ce_nonzero_neg`), so `T_c^{-1} ≤ T_c^CE`, and `0 < T_c^{-1}` is `hankelT_thresholds`.  This gives the finite
and positive threshold for every real `c > 1/2`; attainment of `T_c^CE` (compactness, Fatou and the buffer argument of the
proof) is `hankelTCE_attained` in `CeFiniteAttainment`.
-/

@[expose] public section

open Set

namespace FormalResearch.SignUncertainty

/-- **`prop:ce-finite-attainment`, finiteness and positivity of `T_c^CE`** (real `c > 1/2`): the feasible class of
`hankelTCE` is nonempty, `T_c^{-1} ≤ T_c^CE`, hence `0 < T_c^CE`.  Proved (unconditional); attainment is `hankelTCE_attained` (`CeFiniteAttainment`). -/
theorem hankelTCE_finite_pos {c : ℝ} (hc : 1 / 2 < c) :
    (∃ (T : ℝ) (h g : ℝ → ℝ), IsHankelCEFeasible c T h g) ∧ hankelT (-1) c ≤ hankelTCE c ∧
      0 < hankelTCE c := by
  obtain ⟨T₀, h₀, g₀, H₀, -, -⟩ := ceFeasible_sites_nonempty hc (S := (∅ : Set ℝ)) (δ := 1) (B := 0) one_pos
    (by simp)
  obtain ⟨hpos, -, -, hleast⟩ := hankelT_thresholds hc
  have hne : {T : ℝ | ∃ h g, IsHankelCEFeasible c T h g}.Nonempty := ⟨T₀, h₀, g₀, H₀⟩
  have hle : hankelT (-1) c ≤ hankelTCE c :=
    le_csInf hne fun T ⟨h, g, H⟩ =>
      hleast.2 ⟨_, ceFeasible_negProj_feasible hc H (ce_nonzero_neg hc H)⟩
  exact ⟨⟨T₀, h₀, g₀, H₀⟩, hle, lt_of_lt_of_le (by
    obtain ⟨hp1, hlt, -⟩ := hankelT_thresholds hc
    linarith) hle⟩

/-- info: 'FormalResearch.SignUncertainty.hankelTCE_finite_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hankelTCE_finite_pos

end FormalResearch.SignUncertainty
