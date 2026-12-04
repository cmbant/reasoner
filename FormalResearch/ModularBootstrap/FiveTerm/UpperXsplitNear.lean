module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
public import FormalResearch.ModularBootstrap.FiveTerm.OuterStripDatum

/-!
# `x_split` is close to the tip (C11 (2), `cts:regI-vdC`; used by `E4`)

`E1` does not state `x_split - ξ_*` small, but it contains the two facts that imply it: `M_c(χ^sh_N) = N - 1/4` and
`|χ̃_N - χ^sh_N| ≤ C λ (N^{-4/3} + c^{-2/3} N^{-2/3})` (`N = N_split`).  With `M_c = c N(x) + δφ_δ(x)/(2π)`, `|δφ_δ| ≤ C_0`
(`OuterS2` and `|arctan| ≤ π/2`), `N(ξ_* + r) ≥ r²/3` (`cumulN_ge_sq_div_three`) and `N ≤ ν_0 c`, one gets
`x_split < ξ_* + r` as soon as `ν_0 ≤ r²/24`, `c ≥ c_1(r, C)`.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm
open UpperDesign OuterStrip
open FormalResearch.ModularBootstrap.Upper.Comb

lemma tendsto_delta_zero (P : CutoffParams) : Tendsto (delta P) atTop (𝓝 0) := by
  have hlim : Tendsto (fun c : ℝ => Real.log c / c) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  convert hlim.const_mul P.Kδ using 1
  · ext c
    unfold delta
    rw [Real.rpow_neg_one, div_eq_mul_inv]
    ring
  · rw [mul_zero]

/-- The slit phase `D.dphi δ x` is bounded on `x > ξ_*`, uniformly in `δ` (`OuterS2Of D`,
`cts:smooth-env` (3), `ctu:piece4-decay`). -/
lemma dphiOf_abs_le (D : OuterStripDatum) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ δ x : ℝ, xiStar < x → |D.dphi δ x| ≤ C₀ := by
  obtain ⟨C, hC, h1, -, -, -, L, hL⟩ := outerS2Of D
  have hα := D.hDecayRateX_pos
  have hθ : ∀ x : ℝ, xiStar < x → |D.thetaOutX x| ≤ 3 * C := by
    intro x hx
    have hL1 : |L| ≤ 2 * C := by
      have h1' := h1 (xiStar + 1) (by linarith) (by linarith)
      have h2' := hL (xiStar + 1) (by linarith)
      have hexp : Real.exp (-(D.decayRateX * (xiStar + 1))) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := xiStar_pos; nlinarith)
      have hsq : (xiStar + 1 - xiStar) ^ ((1 : ℝ) / 2) = 1 := by simp
      rw [hsq] at h1'
      have : |L| ≤ |D.thetaOutX (xiStar + 1)| + |D.thetaOutX (xiStar + 1) - L| := by
        have := abs_sub_abs_le_abs_sub L (D.thetaOutX (xiStar + 1))
        rw [abs_sub_comm] at this
        linarith [abs_nonneg (D.thetaOutX (xiStar + 1))]
      nlinarith only [this, h1', h2', hexp, hC]
    by_cases hx1 : x ≤ xiStar + 1
    · have := h1 x hx hx1
      have hs : (x - xiStar) ^ ((1 : ℝ) / 2) ≤ 1 := by
        apply Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
      nlinarith only [this, hs, hC]
    · have h2' := hL x hx
      have hexp : Real.exp (-(D.decayRateX * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := xiStar_pos; nlinarith)
      have : |D.thetaOutX x| ≤ |L| + |D.thetaOutX x - L| := by
        have := abs_sub_abs_le_abs_sub (D.thetaOutX x) L
        linarith
      nlinarith only [this, h2', hexp, hC, hL1]
  refine ⟨3 * C + π, by positivity, fun δ x hx => ?_⟩
  unfold OuterStripDatum.dphi
  have habs : ∀ t : ℝ, |Real.arctan t| ≤ π / 2 := fun t =>
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩
  have ha1 := habs ((1 - δ) * yOfX x)
  have ha2 := habs (yOfX x)
  have := hθ x hx
  have hπ := Real.pi_pos
  calc |-D.thetaOutX x + 1 / 2 * (Real.arctan ((1 - δ) * yOfX x) - Real.arctan (yOfX x))|
      ≤ |-D.thetaOutX x| + |1 / 2 * (Real.arctan ((1 - δ) * yOfX x) - Real.arctan (yOfX x))| := abs_add_le _ _
    _ ≤ 3 * C + π := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := abs_sub (Real.arctan ((1 - δ) * yOfX x)) (Real.arctan (yOfX x))
      nlinarith only [this, ha1, ha2, ‹|D.thetaOutX x| ≤ 3 * C›, hπ]

/-- The slit phase `δφ_δ(x)` is bounded on `x > ξ_*`, uniformly in `δ` (`OuterS2`). -/
lemma dphi_abs_le : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ δ x : ℝ, xiStar < x → |dphi δ x| ≤ C₀ :=
  dphiOf_abs_le virasoroOuterStripDatum

/-- **`x_split` is within `r` of the tip** from the two clauses of `E1` that concern `χ^sh_N` and `χ̃_N`
(`M_c(χ^sh_N) = N - 1/4` and the taper bound), when `ν_0 ≤ r²/24`, `c` large.  Class: proved (input: `E1` clauses as
hypotheses). -/
theorem xsplit_lt_of_E1Of (D : OuterStripDatum) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (P0 : CutoffParams) (c r C xt x : ℝ), 0 < r → 0 ≤ C →
    P0.ν0 ≤ r ^ 2 / 24 → 1 ≤ c → 1 ≤ Nsplit P0 c → 2 * C * lam c ≤ r / 2 → 12 * C₀ / (π * r ^ 2) < c →
    c * cumulN x + D.dphi (delta P0 c) x / (2 * π) = (Nsplit P0 c : ℝ) - 1 / 4 →
    |xt - x| ≤
      C * lam c * ((Nsplit P0 c : ℝ) ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * (Nsplit P0 c : ℝ) ^ (-(2 / 3) : ℝ)) →
    xt < xiStar + r := by
  obtain ⟨C₀, hC₀, hd⟩ := dphiOf_abs_le D
  refine ⟨C₀, hC₀, fun P0 c r C xt x hr hC hν hc1 hN hlam hc hM hcl => ?_⟩
  set N : ℕ := Nsplit P0 c with hNdef
  have hpi := Real.pi_pos
  have hNle : (N : ℝ) ≤ P0.ν0 * c := Nat.floor_le (by have := P0.ν0_pos; positivity)
  have hxlt : x < xiStar + r / 2 := by
    by_contra hcon
    push Not at hcon
    have hxs : xiStar < x := by linarith
    have hcum : (r / 2) ^ 2 / 3 ≤ cumulN x := by
      have h1 := cumulN_ge_sq_div_three (r := r / 2) (by linarith)
      have h2 : cumulN (xiStar + r / 2) ≤ cumulN x :=
        cumulN_strictMonoOn.monotoneOn (by simp [Set.mem_Ici]; linarith) (by simp [Set.mem_Ici]; linarith) hcon
      linarith
    have hdp := hd (delta P0 c) x hxs
    have hMc : c * cumulN x + D.dphi (delta P0 c) x / (2 * π) = (N : ℝ) - 1 / 4 := hM
    have hdp2 : D.dphi (delta P0 c) x / (2 * π) ≥ -(C₀ / (2 * π)) := by
      have := (abs_le.mp hdp).1
      rw [ge_iff_le, ← neg_div]
      exact div_le_div_of_nonneg_right this (by positivity)
    have hkey : c * ((r / 2) ^ 2 / 3) ≤ P0.ν0 * c + C₀ / (2 * π) := by
      have := mul_le_mul_of_nonneg_left hcum (by linarith : 0 ≤ c)
      linarith only [this, hMc, hdp2, hNle]
    have hν2 : P0.ν0 * c ≤ r ^ 2 / 24 * c := mul_le_mul_of_nonneg_right hν (by linarith)
    have : c * (r ^ 2 / 24) ≤ C₀ / (2 * π) := by nlinarith only [hkey, hν2]
    have h3 : c ≤ 12 * C₀ / (π * r ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h4 : c * (r ^ 2 / 24) * (2 * π) ≤ C₀ := by
        rw [le_div_iff₀ (by positivity)] at this; linarith
      nlinarith only [h4]
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N : ℝ) ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have h2 : (N : ℝ) ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have h3 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by norm_num)
  have h3' : 0 ≤ c ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg (by linarith) _
  have hlam0 : 0 ≤ lam c := by unfold lam lambdaComb; exact Real.rpow_nonneg (by have := kTip_pos; positivity) _
  have hsum : (N : ℝ) ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * (N : ℝ) ^ (-(2 / 3) : ℝ) ≤ 2 := by
    have : c ^ (-(2 / 3) : ℝ) * (N : ℝ) ^ (-(2 / 3) : ℝ) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul h3 h2 (Real.rpow_nonneg (by linarith) _) (by norm_num)
        _ = 1 := by norm_num
    linarith
  have hCl : 0 ≤ C * lam c := mul_nonneg hC hlam0
  have hcl' : |xt - x| ≤ 2 * C * lam c := by
    calc _ ≤ C * lam c * ((N : ℝ) ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * (N : ℝ) ^ (-(2 / 3) : ℝ)) := hcl
      _ ≤ C * lam c * 2 := mul_le_mul_of_nonneg_left hsum hCl
      _ = 2 * C * lam c := by ring
  have := (abs_le.mp hcl').2
  linarith

/-- **`x_split` is within `r` of the tip** (Virasoro instance of `xsplit_lt_of_E1Of`). -/
theorem xsplit_lt_of_E1 : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (P0 : CutoffParams) (c r C : ℝ), 0 < r → 0 ≤ C →
    P0.ν0 ≤ r ^ 2 / 24 → 1 ≤ c → 1 ≤ Nsplit P0 c → 2 * C * lam c ≤ r / 2 → 12 * C₀ / (π * r ^ 2) < c →
    Mc P0 c (chiSh P0 c (Nsplit P0 c : ℝ)) = (Nsplit P0 c : ℝ) - 1 / 4 →
    |chiTilde P0 c (Nsplit P0 c : ℝ) - chiSh P0 c (Nsplit P0 c : ℝ)| ≤
      C * lam c * ((Nsplit P0 c : ℝ) ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * (Nsplit P0 c : ℝ) ^ (-(2 / 3) : ℝ)) →
    xsplit P0 c < xiStar + r := by
  obtain ⟨C₀, hC₀, h⟩ := xsplit_lt_of_E1Of virasoroOuterStripDatum
  exact ⟨C₀, hC₀, fun P0 c r C hr hC hν hc1 hN hlam hc hM hcl =>
    h P0 c r C _ _ hr hC hν hc1 hN hlam hc hM hcl⟩

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.xsplit_lt_of_E1Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xsplit_lt_of_E1Of

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.xsplit_lt_of_E1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xsplit_lt_of_E1

end FormalResearch.ModularBootstrap.FiveTerm
