module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE1TaperBound

/-!
# FIVE-U package E1, summability `∑ e^{-π χ̃_k} < ∞` (hypothesis of `comb_pairProd_hasProdLocallyUniformlyOn`)

`χ^sh_a ≥ χ_{a - M_0}` (the unshifted quantile, `c N(χ_{a'}) = a' - 1/4`) because `|δφ_δ|/(2π) ≤ M_0`, and the sites are tapered
by `|χ̃_a - χ^sh_a| ≤ 1` (`taper_zeroth`, `c` large), so `e^{-πχ̃_k} ≤ e^{π} e^{-π χ_{k - M_0}}`, summable by
`summable_exp_neg_pi_chiQuantile`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE1
open OuterStrip UpperDesign FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.Upper.Comb
open FormalResearch.ModularBootstrap.Upper.Ramped FormalResearch.Special

/-- `χ_{a'} ≤ χ^sh_a` when `1/4 ≤ a' ≤ a - M_0`, `M_0 = C_0/(2π)` (`|δφ_δ| ≤ C_0`). -/
lemma chiQuantile_le_chiShOf_shift (D : OuterStripDatum) (P : CutoffParams) : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ c : ℝ, 0 < c → ∀ a a' : ℝ, 1 ≤ a →
    1 / 4 ≤ a' → a' ≤ a - M0 → chiQuantile c a' ≤ chiShOf D P c a := by
  obtain ⟨C0, hC0, hd⟩ := dphiOf_abs_le_all D
  have hpi := Real.pi_pos
  refine ⟨C0 / (2 * π), by positivity, fun c hc a a' ha ha' hM => ?_⟩
  obtain ⟨hlt, hMc, -⟩ := chiShOf_spec D P hc ha
  obtain ⟨hz, hzN⟩ := chiQuantile_spec hc ha'
  set x := chiShOf D P c a with hx
  set z := chiQuantile c a' with hz'
  have h1 := hd (delta P c) x hlt.le
  have h2 : D.dphi (delta P c) x / (2 * π) ≤ C0 / (2 * π) :=
    div_le_div_of_nonneg_right (abs_le.mp h1).2 (by positivity)
  have hMc' : c * cumulN x + D.dphi (delta P c) x / (2 * π) = a - 1 / 4 := hMc
  by_contra hcon
  push Not at hcon
  have h3 : c * cumulN x < c * cumulN z := mul_lt_mul_of_pos_left (cumulN_strictMonoOn hlt.le hz hcon) hc
  linarith

/-- `χ_{a'} ≤ χ^sh_a` when `1/4 ≤ a' ≤ a - M_0`, Virasoro instance. -/
lemma chiQuantile_le_chiSh_shift (P : CutoffParams) : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ c : ℝ, 0 < c → ∀ a a' : ℝ, 1 ≤ a →
    1 / 4 ≤ a' → a' ≤ a - M0 → chiQuantile c a' ≤ chiSh P c a :=
  chiQuantile_le_chiShOf_shift virasoroOuterStripDatum P

/-- **`∑ e^{-π χ̃_k} < ∞`** (last clause of `E1`), for `ν_0 ≤ k_tip/10` and `c` large.  Class: proved. -/
theorem summable_chiTildeOf (D : OuterTipDatum) (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    Summable (fun j : ℕ => Real.exp (-(π * chiTildeOf D P c ((j + 2 : ℕ) : ℝ)))) := by
  obtain ⟨M0, hM0, hq⟩ := chiQuantile_le_chiShOf_shift D.toOuterStripDatum P
  obtain ⟨C, hC, c1, hc1, hT⟩ := taperOf_zeroth D P hν
  obtain ⟨cl, hcl, hL⟩ := lam_le_of_large (show 0 < 1 / (4 * C) by positivity)
  have hpi := Real.pi_pos
  refine ⟨max c1 cl, le_trans hc1 (le_max_left _ _), fun c hc => ?_⟩
  have hcc1 : c1 ≤ c := (le_max_left _ _).trans hc
  have hccl : cl ≤ c := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  have hlam := hL c hccl
  -- the taper moves a site by at most 1
  have htap : ∀ a : ℝ, 1 ≤ a → chiShOf D.toOuterStripDatum P c a - 1 ≤ chiTildeOf D P c a := by
    intro a ha
    by_cases haN : a ≤ 2 * (Nsplit P c : ℝ)
    · have h := hT c hcc1 a ha haN
      have ha0 : 0 < a := by linarith
      have h1 : a ^ (-(4 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
      have h2 : a ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
      have h3 : c ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have h4 : 0 ≤ c ^ (-(2 / 3) : ℝ) := (Real.rpow_pos_of_pos hc0 _).le
      have h5 : 0 ≤ a ^ (-(2 / 3) : ℝ) := (Real.rpow_pos_of_pos ha0 _).le
      have h6 : a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ) ≤ 2 := by
        have := mul_le_mul h3 h2 h5 (by norm_num)
        linarith
      have hlamC : lam c * C ≤ 1 / 4 := by
        have := hlam
        rw [le_div_iff₀ (by positivity)] at this
        nlinarith
      have hlam0 : 0 ≤ lam c := by have := kTip_pos; unfold lam lambdaComb; positivity
      have h7 : C * lam c * (a ^ (-(4 / 3) : ℝ) + c ^ (-(2 / 3) : ℝ) * a ^ (-(2 / 3) : ℝ)) ≤ 1 := by
        have h8 : 0 ≤ C * lam c := by positivity
        have := mul_le_mul_of_nonneg_left h6 h8
        nlinarith
      have := (abs_le.mp h).1
      linarith
    · unfold chiTildeOf; rw [ite_eq_right haN]; linarith
  -- comparison with the unshifted quantiles
  set m : ℕ := ⌈M0⌉₊ with hm
  have hmM : M0 ≤ (m : ℝ) := Nat.le_ceil M0
  rw [← summable_nat_add_iff m]
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    ((summable_exp_neg_pi_chiQuantile hc0 0).mul_left (Real.exp π))
  have ha : (1 : ℝ) ≤ ((n + m + 2 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ ((n + m + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n), (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    linarith
  have hq' := hq c hc0 ((n + m + 2 : ℕ) : ℝ) (((0 + 1 + n : ℕ) : ℝ)) ha
    (by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    (by push_cast; linarith)
  have ht := htap ((n + m + 2 : ℕ) : ℝ) ha
  have e : ((n + m + 2 : ℕ) : ℝ) = (((n + m) + 2 : ℕ) : ℝ) := rfl
  show Real.exp (-(π * chiTildeOf D P c (((n + m) + 2 : ℕ) : ℝ))) ≤ _
  have h1 : chiQuantile c (((0 + 1 + n : ℕ) : ℝ)) - 1 ≤ chiTildeOf D P c (((n + m) + 2 : ℕ) : ℝ) := by linarith
  calc Real.exp (-(π * chiTildeOf D P c (((n + m) + 2 : ℕ) : ℝ)))
      ≤ Real.exp (-(π * (chiQuantile c (((0 + 1 + n : ℕ) : ℝ)) - 1))) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = Real.exp π * Real.exp (-π * chiQuantile c (((0 + 1 + n : ℕ) : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring

/-- **`∑ e^{-π χ̃_k} < ∞`**, Virasoro instance of `summable_chiTildeOf`. -/
theorem summable_chiTilde (P : CutoffParams) (hν : P.ν0 ≤ kTip / 10) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    Summable (fun j : ℕ => Real.exp (-(π * chiTilde P c ((j + 2 : ℕ) : ℝ)))) := by
  obtain ⟨c1, hc1, h⟩ := summable_chiTildeOf virasoroOuterTipDatum P hν
  refine ⟨max c1 1, hc1.trans (le_max_left _ _), fun c hc => ?_⟩
  have hc0 : 0 < c := by have := (le_max_right c1 1).trans hc; linarith
  have := h c ((le_max_left _ _).trans hc)
  refine this.congr fun j => ?_
  rw [chiTildeOf_virasoro P c _ (chiSh_spec_half P hc0 (by push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])).1.le]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.summable_chiTildeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms summable_chiTildeOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE1.summable_chiTilde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms summable_chiTilde

end FormalResearch.ModularBootstrap.FiveTerm.UpperE1
