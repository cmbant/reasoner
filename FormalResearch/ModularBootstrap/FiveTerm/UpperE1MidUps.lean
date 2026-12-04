module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1MidAlg
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5Skeleton

/-!
# FIVE-U package E1, the factor `Υ_k` in the middle band (Lemma C11 (1))

`Υ_k = (1 - |a_1|/|a_k|) exp((|a_1| λ/κ) ∂_y 𝒦(χ̃_k, ξ_*))` satisfies `0 < Υ_k ≤ exp(2|a_1|/κ)` for `2 ≤ k ≤ N_split`:
`1 - |a_1|/|a_k| ∈ (0,1)` and, by `tip_exponent_eq`, the exponent is `-ε_tip + |a_1| λ/(κ τ(χ̃_k)) ≤ 2 |a_1|/κ`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

lemma abs_airyZero_lt {k : ℕ} (hk : 2 ≤ k) : |airyZero 1| < |airyZero k| := by
  have h2 : airyZero k ≤ airyZero 2 := airyZero_anti (by norm_num) hk
  have h12 : airyZero 2 ≤ airyZero 1 := airyZero_anti (by norm_num) (by norm_num)
  have hne : airyZero 2 ≠ airyZero 1 := fun h =>
    absurd (airyZero_injOn (by simp : (2 : ℕ) ∈ Set.Ici 1) (by simp : (1 : ℕ) ∈ Set.Ici 1) h) (by norm_num)
  have h21 : airyZero 2 < airyZero 1 := lt_of_le_of_ne h12 hne
  have hk0 := airyZero_neg k
  have h10 := airyZero_neg 1
  rw [abs_of_neg hk0, abs_of_neg h10]
  linarith

/-- Bounds on `Υ_k` in the middle band (`2 ≤ k ≤ N_split`) over `D : OuterTipDatum`. -/
theorem upsilon_boundsOf (D : OuterTipDatum) : ∃ ΥM : ℝ, 0 < ΥM ∧ ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P c →
      0 < Upsilon c (chiTildeOf D P c k) k ∧ Upsilon c (chiTildeOf D P c k) k ≤ ΥM := by
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  refine ⟨Real.exp (2 * |airyZero 1| / kappaComb), Real.exp_pos _, fun P hν => ?_⟩
  obtain ⟨c1m, hc1m, hm⟩ := mid_pointOf D P hν
  refine ⟨c1m, hc1m, fun c hc k hk2 hkN => ?_⟩
  have hc0 : 0 < c := by linarith
  obtain ⟨hxi, -, -, -, -, hτ⟩ := hm c hc k hk2 hkN
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hs34 := airySite_ge hk1
  have hlam0 : 0 < lam c := by unfold lam lambdaComb; have := kTip_pos; positivity
  have hlt := abs_airyZero_lt hk2
  have ha1 : 0 < |airyZero 1| := abs_pos.mpr (airyZero_neg 1).ne
  have hak : 0 < |airyZero k| := lt_trans ha1 hlt
  have hf0 : 0 < 1 - |airyZero 1| / |airyZero k| := by
    rw [sub_pos, div_lt_one hak]; exact hlt
  have hf1 : 1 - |airyZero 1| / |airyZero k| ≤ 1 := by
    have : 0 ≤ |airyZero 1| / |airyZero k| := by positivity
    linarith
  unfold Upsilon
  refine ⟨mul_pos hf0 (Real.exp_pos _), ?_⟩
  have hE := UpperDesign.tip_exponent_eq hc0 hxi
  have heps := epsTip_nonneg hxi hc0
  have hτ0 : 0 < langerTau (chiTildeOf D P c k) := by
    have : 0 < lam c * airySite k := by positivity
    linarith
  have hbound : |airyZero 1| * lam c / (kappaComb * langerTau (chiTildeOf D P c k)) ≤ 2 * |airyZero 1| / kappaComb := by
    rw [div_le_div_iff₀ (by positivity) hκ]
    have h1 : lam c / 2 ≤ langerTau (chiTildeOf D P c k) := by nlinarith only [hτ, hs34, hlam0]
    have h2 : kappaComb * (lam c / 2) ≤ kappaComb * langerTau (chiTildeOf D P c k) :=
      mul_le_mul_of_nonneg_left h1 hκ.le
    nlinarith only [h2, ha1, hκ]
  have hexp : |airyZero 1| * lam c / kappaComb * deriv (fun y => langerK (chiTildeOf D P c k) y) xiStar ≤
      2 * |airyZero 1| / kappaComb := by linarith only [hE, heps, hbound]
  calc (1 - |airyZero 1| / |airyZero k|) * Real.exp (|airyZero 1| * lam c / kappaComb *
        deriv (fun y => langerK (chiTildeOf D P c k) y) xiStar)
      ≤ 1 * Real.exp (2 * |airyZero 1| / kappaComb) :=
        mul_le_mul hf1 (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by norm_num)
    _ = _ := one_mul _

/-- Bounds on `Υ_k` in the middle band, Virasoro instance of `upsilon_boundsOf`. -/
theorem upsilon_bounds : ∃ ΥM : ℝ, 0 < ΥM ∧ ∀ P : CutoffParams, P.ν0 ≤ kTip / 10 → ∃ c1 : ℝ, 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ k : ℕ, 2 ≤ k → k ≤ Nsplit P c →
      0 < Upsilon c (chiTilde P c k) k ∧ Upsilon c (chiTilde P c k) k ≤ ΥM := by
  obtain ⟨ΥM, hΥM, h⟩ := upsilon_boundsOf virasoroOuterTipDatum
  refine ⟨ΥM, hΥM, fun P hν => ?_⟩
  obtain ⟨c1, hc1, hP⟩ := h P hν
  refine ⟨c1, hc1, fun c hc k hk2 hkN => ?_⟩
  have hc0 : 0 < c := by linarith
  have hk1 : (1 / 2 : ℝ) ≤ (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have ev := chiTildeOf_virasoro P c (k : ℝ) (chiSh_spec_half P hc0 hk1).1.le
  rw [← ev]
  exact hP c hc k hk2 hkN

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.upsilon_boundsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upsilon_boundsOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
