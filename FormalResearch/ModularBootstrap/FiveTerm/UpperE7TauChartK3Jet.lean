module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7TauChartK2

/-!
# FIVE-U package E7, part 100 (K3 jet): uniform `C^4` bounds for `Ψ_δ ∘ langerTau` near the tip

Near the tip `ξ*`, `langerTau` is `C^4` on `Ioo (ξ* - 2ρ) (ξ* + 2ρ)` (it is `C^∞` on `(0, ∞)`
by `contDiffOn_langerTau`, and `ξ* > 0`), takes values in the Cauchy window `(-τ0/16, τ0/16)`
(`langerTau ξ* = 0` and continuity), and its derivatives of order `≤ 4` are bounded on the compact
`Icc (ξ* - ρ) (ξ* + ρ)`. The `δ`-uniform bound on `Ψ_δ ∘ langerTau` then follows from Mathlib's
Faà di Bruno estimate `norm_iteratedFDerivWithin_comp_le`: the derivatives of `Ψ_δ` of order `≤ 4`
on `(-τ0/16, τ0/16)` are bounded by `cauchyConst C τ0 n` (from `psiDelta_smooth`, since
`τ0/16 ≤ τ0/2^n` for `n ≤ 4`), uniformly in `δ ∈ (0, 1/4)`.

Headline: `tau_psi_jet_near_tip`. Its window `τ0` and Cauchy constant `C` come from `psiDelta_smooth`
(whose first component is `exists_psiDelta_window`).
Class: proved (no inputs beyond `psiDelta_smooth` and the Mathlib composition estimate).
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Real ContDiff

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.Upper.Ramped

/-- Local `C^4` regularity of `langerTau` at the tip, with values in the window `(-τ0/16, τ0/16)`. -/
theorem langerTau_tip_window (τ0 : ℝ) (hτ0 : 0 < τ0) :
    ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ < xiStar ∧
      ContDiffOn ℝ 4 langerTau (Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ)) ∧
      ∀ x ∈ Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ), langerTau x ∈ Ioo (-(τ0 / 16)) (τ0 / 16) := by
  have hpos : (0 : ℝ) < xiStar := xiStar_pos
  have h4 : ContDiffOn ℝ 4 langerTau (Ioi 0) := by simpa using contDiffOn_langerTau 4
  have hc : ContinuousAt langerTau xiStar :=
    h4.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hpos)
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hc (τ0 / 16) (by positivity)
  set ρ : ℝ := min (xiStar / 4) (ε / 4) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ1 : 2 * ρ < xiStar := by
    have := min_le_left (xiStar / 4) (ε / 4)
    linarith
  have hρ2 : 2 * ρ < ε := by
    have := min_le_right (xiStar / 4) (ε / 4)
    linarith
  have hmem : ∀ y ∈ Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ), dist y xiStar < ε := by
    intro y hy
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hval : ∀ y ∈ Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ),
      langerTau y ∈ Ioo (-(τ0 / 16)) (τ0 / 16) := by
    intro y hy
    have h := hball (hmem y hy)
    rw [langerTau_xiStar, Real.dist_eq, sub_zero, abs_lt] at h
    exact ⟨h.1, h.2⟩
  have hsub : Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ) ⊆ Ioi 0 := fun y hy =>
    mem_Ioi.2 (by linarith [hy.1])
  exact ⟨ρ, hρ, hρ1, (h4.mono hsub), hval⟩

/-- Uniform bound on the derivatives of `langerTau` of order `≤ 4` on `[ξ* - ρ, ξ* + ρ]`: the sum of
the moduli is continuous on the compact interval, hence bounded. -/
theorem langerTau_jet_bound {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ContDiffOn ℝ 4 langerTau (Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ))) :
    ∃ Mτ : ℝ, ∀ x ∈ Icc (xiStar - ρ) (xiStar + ρ), ∀ k ≤ 4, |iteratedDeriv k langerTau x| ≤ Mτ := by
  have hopen : IsOpen (Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ)) := isOpen_Ioo
  have hcont : ∀ k : ℕ, k ≤ 4 →
      ContinuousOn (iteratedDeriv k langerTau) (Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ)) := by
    intro k hk
    have h := hf.continuousOn_iteratedDerivWithin (m := k) (by exact_mod_cast hk) hopen.uniqueDiffOn
    exact h.congr (fun x hx => (iteratedDerivWithin_of_isOpen (n := k) hopen hx).symm)
  have hIcc : Icc (xiStar - ρ) (xiStar + ρ) ⊆ Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ) :=
    Icc_subset_Ioo (by linarith) (by linarith)
  have hsum : ContinuousOn (fun x => ∑ k ∈ Finset.range 5, ‖iteratedDeriv k langerTau x‖)
      (Icc (xiStar - ρ) (xiStar + ρ)) := by
    apply continuousOn_finsetSum
    intro k hk
    have hk4 : k ≤ 4 := by
      rw [Finset.mem_range] at hk
      omega
    exact ((hcont k hk4).mono hIcc).norm
  obtain ⟨Mτ, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsum
  refine ⟨Mτ, fun x hx k hk => ?_⟩
  have h1 : ‖∑ j ∈ Finset.range 5, ‖iteratedDeriv j langerTau x‖‖ ≤ Mτ := hM x hx
  have hkmem : k ∈ Finset.range 5 := Finset.mem_range.2 (by omega)
  have h2 : ‖iteratedDeriv k langerTau x‖ ≤ ∑ j ∈ Finset.range 5, ‖iteratedDeriv j langerTau x‖ :=
    Finset.single_le_sum (f := fun j => ‖iteratedDeriv j langerTau x‖) (fun j _ => norm_nonneg _)
      hkmem
  calc |iteratedDeriv k langerTau x| = ‖iteratedDeriv k langerTau x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑ j ∈ Finset.range 5, ‖iteratedDeriv j langerTau x‖ := h2
    _ ≤ ‖∑ j ∈ Finset.range 5, ‖iteratedDeriv j langerTau x‖‖ := Real.le_norm_self _
    _ ≤ Mτ := h1

/-- `2^n ≤ 16` for `n ≤ 4`. -/
private lemma two_pow_le_sixteen {i : ℕ} (hi : i ≤ 4) : (2 : ℝ) ^ i ≤ 16 :=
  calc (2 : ℝ) ^ i ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hi
    _ = 16 := by norm_num

/-- **Uniform `C^4` bound for `Ψ_δ ∘ langerTau` near the tip.** For `δ ∈ (0, 1/4)` and `x` in
`[ξ* - ρ, ξ* + ρ]`, the derivatives of order `≤ 4` of `Ψ_δ ∘ langerTau` are bounded by a constant
`MH` independent of `δ`. The bound comes from the Faà di Bruno estimate with the Cauchy bounds of
`Ψ_δ` on `(-τ0/16, τ0/16)` and the bound `Mτ` on the derivatives of `langerTau`. -/
theorem psi_comp_langerTau_jet (τ0 C : ℝ) (hτ0 : 0 < τ0) (hC : 0 < C)
    (hψ : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ContDiffOn ℝ ⊤ (psiDelta δ) (Ioo (-τ0) τ0) ∧
      ∀ n : ℕ, ∀ τ : ℝ, |τ| < τ0 / 2 ^ n → |iteratedDeriv n (psiDelta δ) τ| ≤ cauchyConst C τ0 n)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ContDiffOn ℝ 4 langerTau (Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ)))
    (hwin : ∀ x ∈ Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ), langerTau x ∈ Ioo (-(τ0 / 16)) (τ0 / 16))
    (Mτ : ℝ) (hMτ : ∀ x ∈ Icc (xiStar - ρ) (xiStar + ρ), ∀ k ≤ 4, |iteratedDeriv k langerTau x| ≤ Mτ) :
    ∃ MH : ℝ, ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ x ∈ Icc (xiStar - ρ) (xiStar + ρ), ∀ k ≤ 4,
      |iteratedDeriv k (psiDelta δ ∘ langerTau) x| ≤ MH := by
  have hopen : IsOpen (Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ)) := isOpen_Ioo
  have hTopen : IsOpen (Ioo (-(τ0 / 16)) (τ0 / 16)) := isOpen_Ioo
  have hCnn : ∀ i : ℕ, 0 ≤ cauchyConst C τ0 i := fun i => cauchyConst_nonneg hC.le hτ0 i
  set Csum : ℝ := ∑ i ∈ Finset.range 5, cauchyConst C τ0 i with hCsum
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg (fun i _ => hCnn i)
  have hCle : ∀ i : ℕ, i ≤ 4 → cauchyConst C τ0 i ≤ Csum := fun i hi =>
    Finset.single_le_sum (f := fun j => cauchyConst C τ0 j) (fun j _ => hCnn j)
      (Finset.mem_range.2 (by omega))
  set D : ℝ := max 1 Mτ with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDM : Mτ ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  refine ⟨∑ i ∈ Finset.range 5, (Nat.factorial i : ℝ) * Csum * D ^ i,
    fun δ hδ0 hδ1 x hx k hk => ?_⟩
  obtain ⟨hψs, hψb⟩ := hψ δ hδ0 hδ1
  -- uniform Cauchy bounds for the derivatives of `Ψ_δ` on the window `(-τ0/16, τ0/16)`
  have hψbound : ∀ i : ℕ, i ≤ 4 → ∀ y ∈ Ioo (-(τ0 / 16)) (τ0 / 16),
      ‖iteratedFDerivWithin ℝ i (psiDelta δ) (Ioo (-(τ0 / 16)) (τ0 / 16)) y‖ ≤ Csum := by
    intro i hi y hy
    have hyabs : |y| < τ0 / 2 ^ i :=
      lt_of_lt_of_le (abs_lt.2 hy)
        (div_le_div_of_nonneg_left hτ0.le (by positivity) (two_pow_le_sixteen hi))
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_of_isOpen (n := i) hTopen hy, Real.norm_eq_abs]
    exact (hψb i y hyabs).trans (hCle i hi)
  have hxs : x ∈ Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ) :=
    Icc_subset_Ioo (by linarith) (by linarith) hx
  have hfx : langerTau x ∈ Ioo (-(τ0 / 16)) (τ0 / 16) := hwin x hxs
  -- derivative bounds of the inner map `langerTau`, in the form `‖·‖ ≤ D^i`
  have hDbound : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ‖iteratedFDerivWithin ℝ i langerTau (Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ)) x‖ ≤ D ^ i := by
    intro i hi1 hik
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_of_isOpen (n := i) hopen hxs, Real.norm_eq_abs]
    exact (hMτ x hx i (by omega)).trans (hDM.trans (le_self_pow₀ hD1 (by omega)))
  have hg : ContDiffOn ℝ 4 (psiDelta δ) (Ioo (-(τ0 / 16)) (τ0 / 16)) :=
    (hψs.mono (Ioo_subset_Ioo (by linarith) (by linarith))).of_le le_top
  have hkN : (k : ℕ∞ω) ≤ 4 := by exact_mod_cast hk
  have hcomp := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := psiDelta δ) (f := langerTau)
    (n := k) (s := Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ)) (t := Ioo (-(τ0 / 16)) (τ0 / 16))
    (x := x) (N := 4) hg hf hkN hTopen.uniqueDiffOn hopen.uniqueDiffOn (fun y hy => hwin y hy)
    hxs (C := Csum) (D := D)
    (fun i hi => hψbound i (by omega) _ hfx) hDbound
  have hlhs : |iteratedDeriv k (psiDelta δ ∘ langerTau) x|
      = ‖iteratedFDerivWithin ℝ k (psiDelta δ ∘ langerTau)
          (Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ)) x‖ := by
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_of_isOpen (n := k) hopen hxs, Real.norm_eq_abs]
  rw [hlhs]
  refine hcomp.trans ?_
  exact Finset.single_le_sum (f := fun i : ℕ => (Nat.factorial i : ℝ) * Csum * D ^ i)
    (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCsum_nn) (pow_nonneg hD0 _))
    (Finset.mem_range.2 (by omega))

/-- **E7 jet headline.** There are a window `τ0 > 0` (from `psiDelta_smooth`), a radius `ρ > 0` with
`2ρ < ξ*`, such that: `langerTau` is `C^4` on `(ξ* - 2ρ, ξ* + 2ρ)` with values in `(-τ0/16, τ0/16)`
there; its derivatives of order `≤ 4` are bounded on `[ξ* - ρ, ξ* + ρ]`; and there is a constant `MH`,
independent of `δ ∈ (0, 1/4)`, bounding the derivatives of order `≤ 4` of `Ψ_δ ∘ langerTau` on
`[ξ* - ρ, ξ* + ρ]`. -/
theorem tau_psi_jet_near_tip :
    ∃ τ0 ρ MH : ℝ, 0 < τ0 ∧ 0 < ρ ∧ 2 * ρ < xiStar ∧
      ContDiffOn ℝ 4 langerTau (Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ)) ∧
      (∀ x ∈ Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ), langerTau x ∈ Ioo (-(τ0 / 16)) (τ0 / 16)) ∧
      (∃ Mτ : ℝ, ∀ x ∈ Icc (xiStar - ρ) (xiStar + ρ), ∀ k ≤ 4,
        |iteratedDeriv k langerTau x| ≤ Mτ) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ x ∈ Icc (xiStar - ρ) (xiStar + ρ), ∀ k ≤ 4,
        |iteratedDeriv k (psiDelta δ ∘ langerTau) x| ≤ MH := by
  obtain ⟨τ0, C, hτ0, hC, hall⟩ := psiDelta_smooth
  obtain ⟨ρ, hρ, hρ1, hf, hwin⟩ := langerTau_tip_window τ0 hτ0
  obtain ⟨Mτ, hMτ⟩ := langerTau_jet_bound hρ hf
  obtain ⟨MH, hMH⟩ := psi_comp_langerTau_jet τ0 C hτ0 hC hall hρ hf hwin Mτ hMτ
  exact ⟨τ0, ρ, MH, hτ0, hρ, hρ1, hf, hwin, ⟨Mτ, hMτ⟩, hMH⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.langerTau_tip_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms langerTau_tip_window

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.langerTau_jet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms langerTau_jet_bound

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.psi_comp_langerTau_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psi_comp_langerTau_jet

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tau_psi_jet_near_tip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tau_psi_jet_near_tip

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- **Uniform `C^4` bound for `Ψ_δ ∘ langerTau` near the tip.** For `δ ∈ (0, 1/4)` and `x` in
`[ξ* - ρ, ξ* + ρ]`, the derivatives of order `≤ 4` of `Ψ_δ ∘ langerTau` are bounded by a constant
`MH` independent of `δ`. The bound comes from the Faà di Bruno estimate with the Cauchy bounds of
`Ψ_δ` on `(-τ0/16, τ0/16)` and the bound `Mτ` on the derivatives of `langerTau`. -/
theorem psi_comp_langerTau_jetOf (D : OuterTipDatum) (τ0 C : ℝ) (hτ0 : 0 < τ0) (hC : 0 < C)
    (hψ : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ContDiffOn ℝ ⊤ (UpperE0.psiDeltaOf D δ) (Ioo (-τ0) τ0) ∧
      ∀ n : ℕ, ∀ τ : ℝ, |τ| < τ0 / 2 ^ n → |iteratedDeriv n (UpperE0.psiDeltaOf D δ) τ| ≤ cauchyConst C τ0 n)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ContDiffOn ℝ 4 langerTau (Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ)))
    (hwin : ∀ x ∈ Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ), langerTau x ∈ Ioo (-(τ0 / 16)) (τ0 / 16))
    (Mτ : ℝ) (hMτ : ∀ x ∈ Icc (xiStar - ρ) (xiStar + ρ), ∀ k ≤ 4, |iteratedDeriv k langerTau x| ≤ Mτ) :
    ∃ MH : ℝ, ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ x ∈ Icc (xiStar - ρ) (xiStar + ρ), ∀ k ≤ 4,
      |iteratedDeriv k (UpperE0.psiDeltaOf D δ ∘ langerTau) x| ≤ MH := by
  have hopen : IsOpen (Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ)) := isOpen_Ioo
  have hTopen : IsOpen (Ioo (-(τ0 / 16)) (τ0 / 16)) := isOpen_Ioo
  have hCnn : ∀ i : ℕ, 0 ≤ cauchyConst C τ0 i := fun i => cauchyConst_nonneg hC.le hτ0 i
  set Csum : ℝ := ∑ i ∈ Finset.range 5, cauchyConst C τ0 i with hCsum
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg (fun i _ => hCnn i)
  have hCle : ∀ i : ℕ, i ≤ 4 → cauchyConst C τ0 i ≤ Csum := fun i hi =>
    Finset.single_le_sum (f := fun j => cauchyConst C τ0 j) (fun j _ => hCnn j)
      (Finset.mem_range.2 (by omega))
  set Dd : ℝ := max 1 Mτ with hD
  have hD1 : 1 ≤ Dd := le_max_left _ _
  have hDM : Mτ ≤ Dd := le_max_right _ _
  have hD0 : 0 ≤ Dd := zero_le_one.trans hD1
  refine ⟨∑ i ∈ Finset.range 5, (Nat.factorial i : ℝ) * Csum * Dd ^ i,
    fun δ hδ0 hδ1 x hx k hk => ?_⟩
  obtain ⟨hψs, hψb⟩ := hψ δ hδ0 hδ1
  -- uniform Cauchy bounds for the derivatives of `Ψ_δ` on the window `(-τ0/16, τ0/16)`
  have hψbound : ∀ i : ℕ, i ≤ 4 → ∀ y ∈ Ioo (-(τ0 / 16)) (τ0 / 16),
      ‖iteratedFDerivWithin ℝ i (UpperE0.psiDeltaOf D δ) (Ioo (-(τ0 / 16)) (τ0 / 16)) y‖ ≤ Csum := by
    intro i hi y hy
    have hyabs : |y| < τ0 / 2 ^ i :=
      lt_of_lt_of_le (abs_lt.2 hy)
        (div_le_div_of_nonneg_left hτ0.le (by positivity) (two_pow_le_sixteen hi))
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_of_isOpen (n := i) hTopen hy, Real.norm_eq_abs]
    exact (hψb i y hyabs).trans (hCle i hi)
  have hxs : x ∈ Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ) :=
    Icc_subset_Ioo (by linarith) (by linarith) hx
  have hfx : langerTau x ∈ Ioo (-(τ0 / 16)) (τ0 / 16) := hwin x hxs
  -- derivative bounds of the inner map `langerTau`, in the form `‖·‖ ≤ D^i`
  have hDbound : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ‖iteratedFDerivWithin ℝ i langerTau (Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ)) x‖ ≤ Dd ^ i := by
    intro i hi1 hik
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_of_isOpen (n := i) hopen hxs, Real.norm_eq_abs]
    exact (hMτ x hx i (by omega)).trans (hDM.trans (le_self_pow₀ hD1 (by omega)))
  have hg : ContDiffOn ℝ 4 (UpperE0.psiDeltaOf D δ) (Ioo (-(τ0 / 16)) (τ0 / 16)) :=
    (hψs.mono (Ioo_subset_Ioo (by linarith) (by linarith))).of_le le_top
  have hkN : (k : ℕ∞ω) ≤ 4 := by exact_mod_cast hk
  have hcomp := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := UpperE0.psiDeltaOf D δ) (f := langerTau)
    (n := k) (s := Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ)) (t := Ioo (-(τ0 / 16)) (τ0 / 16))
    (x := x) (N := 4) hg hf hkN hTopen.uniqueDiffOn hopen.uniqueDiffOn (fun y hy => hwin y hy)
    hxs (C := Csum) (D := Dd)
    (fun i hi => hψbound i (by omega) _ hfx) hDbound
  have hlhs : |iteratedDeriv k (UpperE0.psiDeltaOf D δ ∘ langerTau) x|
      = ‖iteratedFDerivWithin ℝ k (UpperE0.psiDeltaOf D δ ∘ langerTau)
          (Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ)) x‖ := by
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_of_isOpen (n := k) hopen hxs, Real.norm_eq_abs]
  rw [hlhs]
  refine hcomp.trans ?_
  exact Finset.single_le_sum (f := fun i : ℕ => (Nat.factorial i : ℝ) * Csum * Dd ^ i)
    (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCsum_nn) (pow_nonneg hD0 _))
    (Finset.mem_range.2 (by omega))


/-- **E7 jet headline.** There are a window `τ0 > 0` (from `psiDelta_smooth`), a radius `ρ > 0` with
`2ρ < ξ*`, such that: `langerTau` is `C^4` on `(ξ* - 2ρ, ξ* + 2ρ)` with values in `(-τ0/16, τ0/16)`
there; its derivatives of order `≤ 4` are bounded on `[ξ* - ρ, ξ* + ρ]`; and there is a constant `MH`,
independent of `δ ∈ (0, 1/4)`, bounding the derivatives of order `≤ 4` of `Ψ_δ ∘ langerTau` on
`[ξ* - ρ, ξ* + ρ]`. -/
theorem tau_psi_jet_near_tipOf (D : OuterTipDatum) :
    ∃ τ0 ρ MH : ℝ, 0 < τ0 ∧ 0 < ρ ∧ 2 * ρ < xiStar ∧
      ContDiffOn ℝ 4 langerTau (Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ)) ∧
      (∀ x ∈ Ioo (xiStar - 2 * ρ) (xiStar + 2 * ρ), langerTau x ∈ Ioo (-(τ0 / 16)) (τ0 / 16)) ∧
      (∃ Mτ : ℝ, ∀ x ∈ Icc (xiStar - ρ) (xiStar + ρ), ∀ k ≤ 4,
        |iteratedDeriv k langerTau x| ≤ Mτ) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ x ∈ Icc (xiStar - ρ) (xiStar + ρ), ∀ k ≤ 4,
        |iteratedDeriv k (UpperE0.psiDeltaOf D δ ∘ langerTau) x| ≤ MH := by
  obtain ⟨τ0, C, hτ0, hC, hall⟩ := psiDeltaOf_smooth D
  obtain ⟨ρ, hρ, hρ1, hf, hwin⟩ := langerTau_tip_window τ0 hτ0
  obtain ⟨Mτ, hMτ⟩ := langerTau_jet_bound hρ hf
  obtain ⟨MH, hMH⟩ := psi_comp_langerTau_jetOf D τ0 C hτ0 hC hall hρ hf hwin Mτ hMτ
  exact ⟨τ0, ρ, MH, hτ0, hρ, hρ1, hf, hwin, ⟨Mτ, hMτ⟩, hMH⟩


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.psi_comp_langerTau_jetOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms psi_comp_langerTau_jetOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.tau_psi_jet_near_tipOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tau_psi_jet_near_tipOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
