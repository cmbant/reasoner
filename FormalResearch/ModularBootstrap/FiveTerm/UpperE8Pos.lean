module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimates
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum
public import FormalResearch.ModularBootstrap.Upper.Window.AiryProdPositive

/-!
# FIVE-U package E8, part 1: the tail hypothesis and the sign of the node values `Π_n(0)`

* `wtip_tail_hyp`: for every `P, c` the tapered sites `uSite` and widths `epsU` satisfy Paper I's
  `AiryProdTailHypothesis 1` (the sites differ from the WKB sites `uWKB` only for the finitely many `k ≤ 2 N_split`, and
  `ε_k = 0` beyond).  The constant depends on `P, c`: it is used for qualitative statements only.
* `airyProdTailExcept_real_nonneg`: at a real point, the product omitting the index `n` is a real number `≥ 0`
  (the widths `ε_k = 0` for `k > 2 N_split` rule out the strict positivity of `airyProdTailExcept_real_pos`).
* `pi0_nonneg` (the clause `Π_n(0) ≥ 0` of `E8`, `cts:Wtip-vac`).

Class: proved.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real BigOperators

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Window
  FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.OuterStrip
  FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-! ### 0. General-datum tapered window objects (`cts:shifted-langer`, `ctu:tip-window`) -/

/-- The tapered Airy-window sites `u_k^{(D)}` over `D : OuterTipDatum`: `a_k` (`k ≤ N_split`),
`-κ σ̂^{(D)}(χ̃_k^{(D)})` (`N_split < k ≤ 2 N_split`), `u_k^W` (`k > 2 N_split`). -/
noncomputable def uSiteOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) (k : ℕ) : ℝ :=
  if k ≤ Nsplit P c then airyZero k
  else if k ≤ 2 * Nsplit P c then -(kappaComb * sigmaHatOf D P c (chiTildeOf D P c (k : ℝ)))
  else Upper.Window.uWKB k

/-- The widths `ε_{k,u}^{(D)} = κ_comb σ̂^{(D)}'(χ̃_k^{(D)}) ε'_k^{(D)}` (`2 ≤ k ≤ 2 N_split`),
`0` otherwise, over `D : UpperDatum`. -/
noncomputable def epsUOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) : ℝ :=
  if 2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c then
    kappaComb * (deriv (sigmaHatOf D.toOuterTipDatum P.toCutoffParams c)
      (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) * epsPrimeOf D P c k)
  else 0

/-- The tapered Airy product `W_D^{tip,(D)}(u; d)` over `D : UpperDatum` (`cts:Wtip-vac`). -/
noncomputable def WtipOf (D : UpperDatum) (P : UpperParams) (c d : ℝ) (u : ℂ) : ℂ :=
  Upper.Window.airyWindowProd 1 (airyZero 1 - d)
    (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c) u

/-- `Π_n^{(D)}(0) = Re W_D^{tip,(D)}(a_n; 0) / Ai'(a_n)²` over `D : UpperDatum`. -/
noncomputable def Pi0Of (D : UpperDatum) (P : UpperParams) (c : ℝ) (n : ℕ) : ℝ :=
  (WtipOf D P c 0 (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2

/-- Generic tail hypothesis for any site/width sequences equal to `(uWKB, 0)` beyond `N2`. -/
theorem wtip_tail_hyp_of_cutoff {u e : ℕ → ℝ} (N2 : ℕ)
    (hu : ∀ k : ℕ, ¬ k ≤ N2 → u k = uWKB k) (he : ∀ k : ℕ, ¬ k ≤ N2 → e k = 0) :
    AiryProdTailHypothesis 1 u e := by
  set A : ℕ → ℝ := fun k => |u k - uWKB k| * (k : ℝ) ^ (4 / 3 : ℝ) +
    |e k| * (k : ℝ) ^ (1 / 3 : ℝ) with hA
  have hA0 : ∀ k, 0 ≤ A k := fun k => by simp only [hA]; positivity
  set C : ℝ := 1 + ∑ k ∈ Finset.Icc 1 N2, A k with hC
  have hS0 : 0 ≤ ∑ k ∈ Finset.Icc 1 N2, A k := Finset.sum_nonneg fun k _ => hA0 k
  refine ⟨C, by linarith, fun k hk => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  by_cases hkN : k ≤ N2
  · have hAk : A k ≤ ∑ j ∈ Finset.Icc 1 N2, A j :=
      Finset.single_le_sum (f := A) (fun j _ => hA0 j) (Finset.mem_Icc.mpr ⟨by omega, hkN⟩)
    have h43 : (0 : ℝ) < (k : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hk0 _
    have h13 : (0 : ℝ) < (k : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hk0 _
    have e43 : (k : ℝ) ^ (4 / 3 : ℝ) * (k : ℝ) ^ (-(4 / 3) : ℝ) = 1 := by
      rw [← Real.rpow_add hk0]; norm_num
    have e13 : (k : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 3) : ℝ) = 1 := by
      rw [← Real.rpow_add hk0]; norm_num
    have n43 : 0 < (k : ℝ) ^ (-(4 / 3) : ℝ) := Real.rpow_pos_of_pos hk0 _
    have n13 : 0 < (k : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hk0 _
    have t1 : 0 ≤ |u k - uWKB k| * (k : ℝ) ^ (4 / 3 : ℝ) := by positivity
    have t2 : 0 ≤ |e k| * (k : ℝ) ^ (1 / 3 : ℝ) := by positivity
    constructor
    · have : |u k - uWKB k| = (|u k - uWKB k| * (k : ℝ) ^ (4 / 3 : ℝ)) * (k : ℝ) ^ (-(4 / 3) : ℝ) := by
        rw [mul_assoc, e43, mul_one]
      rw [this]
      have : |u k - uWKB k| * (k : ℝ) ^ (4 / 3 : ℝ) ≤ C := by
        simp only [hA] at hAk; linarith only [hAk, t2, hC]
      exact mul_le_mul_of_nonneg_right this n43.le
    · have : |e k| = (|e k| * (k : ℝ) ^ (1 / 3 : ℝ)) * (k : ℝ) ^ (-(1 / 3) : ℝ) := by
        rw [mul_assoc, e13, mul_one]
      rw [this]
      have : |e k| * (k : ℝ) ^ (1 / 3 : ℝ) ≤ C := by
        simp only [hA] at hAk; linarith only [hAk, t1, hC]
      exact mul_le_mul_of_nonneg_right this n13.le
  · rw [hu k hkN, he k hkN, sub_self, abs_zero]
    have hp : 0 ≤ (k : ℝ) ^ (-(4 / 3) : ℝ) := by positivity
    have hp' : 0 ≤ (k : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
    have hC0 : 0 ≤ C := by linarith
    exact ⟨mul_nonneg hC0 hp, mul_nonneg hC0 hp'⟩

/-- The tail hypothesis for the tapered window data over `D : UpperDatum`. -/
theorem wtip_tail_hypOf (D : UpperDatum) (P : UpperParams) (c : ℝ) :
    AiryProdTailHypothesis 1 (uSiteOf D.toOuterTipDatum P.toCutoffParams c) (epsUOf D P c) :=
  wtip_tail_hyp_of_cutoff (2 * Nsplit P.toCutoffParams c)
    (fun k hk => by
      have hk2 : ¬ k ≤ Nsplit P.toCutoffParams c := by omega
      simp only [uSiteOf, hk2, hk, ite_false])
    (fun k hk => by simp only [epsUOf, hk, and_false, ite_false])

/-- The tail hypothesis for the tapered window data (qualitative: the constant depends on `P, c`). -/
theorem wtip_tail_hyp (P : UpperParams) (c : ℝ) :
    AiryProdTailHypothesis 1 (uSite P.toCutoffParams c) (epsU P c) :=
  wtip_tail_hyp_of_cutoff (2 * Nsplit P.toCutoffParams c)
    (fun k hk => by
      have hk2 : ¬ k ≤ Nsplit P.toCutoffParams c := by omega
      simp only [uSite, hk2, hk, ite_false])
    (fun k hk => by simp only [epsU, hk, and_false, ite_false])

/-- A `HasProd` of nonnegative real numbers (viewed in `ℂ`) has a nonnegative real value. -/
lemma hasProd_real_nonneg {p : ℕ → ℝ} {a : ℂ} (hp : ∀ m, 0 ≤ p m)
    (h : HasProd (fun m => ((p m : ℝ) : ℂ)) a) : ∃ P : ℝ, 0 ≤ P ∧ a = (P : ℂ) := by
  have hcl : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const Complex.continuous_re)
  have hmem : a ∈ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
    refine hcl.mem_of_tendsto h (Eventually.of_forall fun s => ?_)
    have : ∏ b ∈ s, ((p b : ℝ) : ℂ) = ((∏ b ∈ s, p b : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Finset.prod_nonneg fun b _ => hp b⟩
  refine ⟨a.re, hmem.2, ?_⟩
  exact Complex.ext (by simp) (by simpa using hmem.1)

/-- A `HasProd` of window factors (with skipped indices) at a real point has a nonnegative real value (no hypothesis
on the widths). -/
lemma hasProd_skip_real_nonneg {f : ℕ} {uSite epsU : ℕ → ℝ} {u : ℝ} (skip : ℕ → Prop) [DecidablePred skip]
    {Pc : ℂ}
    (hP : HasProd (fun m : ℕ => if skip (f + 1 + m) then (1 : ℂ) else
      airyProdFactor uSite epsU (f + 1 + m) (u : ℂ)) Pc) :
    ∃ P : ℝ, 0 ≤ P ∧ Pc = (P : ℂ) := by
  set p : ℕ → ℝ := fun m => if skip (f + 1 + m) then (1 : ℝ) else
    ((u - uSite (f + 1 + m)) ^ 2 + epsU (f + 1 + m) ^ 2) / (u - airyZero (f + 1 + m)) ^ 2 with hpdef
  have hp : ∀ m, 0 ≤ p m := by
    intro m
    by_cases hs : skip (f + 1 + m)
    · simp only [hpdef, hs, ↓reduceIte, zero_le_one]
    · simp only [hpdef, hs, ↓reduceIte]; positivity
  refine hasProd_real_nonneg hp ?_
  have hfun : (fun m : ℕ => ((p m : ℝ) : ℂ)) = fun m : ℕ => if skip (f + 1 + m) then (1 : ℂ) else
      airyProdFactor uSite epsU (f + 1 + m) (u : ℂ) := by
    funext m
    by_cases hs : skip (f + 1 + m)
    · simp [hpdef, hs]
    · simp [hpdef, hs, airyProdFactor_ofReal]
  rw [hfun]
  exact hP

/-- At a real point avoiding the other Airy zeros, the tail omitting `n` is a real number `≥ 0`. -/
lemma airyProdTailExcept_real_nonneg {f n : ℕ} {uSite epsU : ℕ → ℝ}
    (hH : AiryProdTailHypothesis f uSite epsU) {u : ℝ}
    (hne : ∀ k : ℕ, f < k → k ≠ n → u ≠ airyZero k) :
    ∃ P : ℝ, 0 ≤ P ∧ airyProdTailExcept f n uSite epsU (u : ℂ) = (P : ℂ) := by
  have hne' : ∀ k : ℕ, f < k → k ≠ n → (u : ℂ) ≠ (airyZero k : ℂ) := fun k hk hkn h =>
    hne k hk hkn (Complex.ofReal_injective h)
  exact hasProd_skip_real_nonneg (fun k => k = n) (hasProd_airyProdTailExcept (n := n) hH hne')

/-- Generic nonnegativity of `Re W(a_n; 0) / Ai'(a_n)²` for any tail-admissible `(u, e)`. -/
lemma pi0_nonneg_of_tail {u e : ℕ → ℝ} (hH : AiryProdTailHypothesis 1 u e) {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ (airyWindowProd 1 (airyZero 1 - 0) u e (airyZero n : ℂ)).re / airyAi' (airyZero n) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨T, hT0, hT⟩ := airyProdTailExcept_real_nonneg (f := 1) (n := n) hH (u := airyZero n)
    (fun k hk hkn h => airyZero_ne_of_ne hn1 (by omega) (Ne.symm hkn) h)
  have hgt : airyWindowProd 1 (airyZero 1 - 0) u e (airyZero n : ℂ) =
      ((-(airyAi' (airyZero n)) ^ 2 * (airyZero n - (airyZero 1 - 0)) /
        ((airyZero n - airyZero 1) ^ 2) *
        (((airyZero n - u n) ^ 2 + e n ^ 2)) * T : ℝ) : ℂ) := by
    have := airyWindowProd_at_airyZero_gt 1 (airyZero 1 - 0) u e (n := n) (by omega)
    rw [this, hT, deriv_airyAiC_ofReal]
    simp only [Finset.Icc_self, Finset.prod_singleton]
    push_cast
    ring
  rw [hgt, Complex.ofReal_re]
  have hlt : airyZero n - airyZero 1 < 0 := by
    have := airyZero_lt_of_lt (n := 1) (m := n) le_rfl (by omega)
    linarith
  have hsq : 0 < (airyZero n - airyZero 1) ^ 2 := by nlinarith only [hlt]
  have hnum : 0 ≤ (-(airyAi' (airyZero n)) ^ 2) * (airyZero n - (airyZero 1 - 0)) := by
    have : (airyZero n - (airyZero 1 - 0)) < 0 := by linarith
    nlinarith only [sq_nonneg (airyAi' (airyZero n)), this]
  apply div_nonneg _ (sq_nonneg _)
  have h2 : 0 ≤ ((airyZero n - u n) ^ 2 + e n ^ 2) := by positivity
  have h3 : 0 ≤ (-(airyAi' (airyZero n)) ^ 2 * (airyZero n - (airyZero 1 - 0)) /
      ((airyZero n - airyZero 1) ^ 2)) := div_nonneg hnum hsq.le
  exact mul_nonneg (mul_nonneg h3 h2) hT0

/-- **`E8`, the clause `Π_n^{(D)}(0) ≥ 0`** (`cts:Wtip-vac`) over `D : UpperDatum`. Class: proved. -/
theorem pi0_nonnegOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ Pi0Of D P c n :=
  pi0_nonneg_of_tail (wtip_tail_hypOf D P c) hn

/-- **`E8`, the clause `Π_n(0) ≥ 0`** (`cts:Wtip-vac`): for every `n ≥ 2`, `Π_n(0) = W_D^tip(a_n; 0)/Ai'(a_n)^2 ≥ 0`
(here for all `P, c`).  Class: proved. -/
theorem pi0_nonneg (P : UpperParams) (c : ℝ) (n : ℕ) (hn : 2 ≤ n) : 0 ≤ Pi0 P c n :=
  pi0_nonneg_of_tail (wtip_tail_hyp P c) hn

/-! ### 1. Pointwise Virasoro bridge lemmas -/

lemma uSiteOf_virasoro (P : CutoffParams) (c : ℝ)
    (hsh : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P c → xiStar ≤ chiSh P c (k : ℝ))
    (hct : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P c → xiStar ≤ chiTilde P c (k : ℝ))
    (k : ℕ) :
    uSiteOf virasoroOuterTipDatum P c k = uSite P c k := by
  unfold uSiteOf uSite
  by_cases h1 : k ≤ Nsplit P c
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k ≤ 2 * Nsplit P c
    · simp only [h2, ↓reduceIte]
      have hk1 : 1 ≤ k := by omega
      rw [chiTildeOf_virasoro P c (k : ℝ) (hsh k hk1 h2), sigmaHatOf_virasoro P c (hct k hk1 h2)]
    · simp [h2]

lemma deriv_sigmaHatOf_virasoro (P : CutoffParams) (c : ℝ) {x : ℝ} (hx : xiStar < x) :
    deriv (sigmaHatOf virasoroOuterTipDatum P c) x = deriv (sigmaHat P c) x := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact sigmaHatOf_virasoro P c (le_of_lt hy)

lemma epsUOf_virasoro (P : UpperParams) (c : ℝ)
    (hsh : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → xiStar ≤ chiSh P.toCutoffParams c (k : ℝ))
    (hct : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → xiStar < chiTilde P.toCutoffParams c (k : ℝ))
    (k : ℕ) :
    epsUOf virasoroUpperDatum P c k = epsU P c k := by
  unfold epsUOf epsU
  by_cases hk : 2 ≤ k ∧ k ≤ 2 * Nsplit P.toCutoffParams c
  · simp only [hk, and_self, ↓reduceIte, virasoroUpperDatum_toOuterTipDatum]
    have hk1 : 1 ≤ k := by omega
    rw [chiTildeOf_virasoro P.toCutoffParams c (k : ℝ) (hsh k hk1 hk.2),
      deriv_sigmaHatOf_virasoro P.toCutoffParams c (hct k hk1 hk.2),
      epsPrimeOf_virasoro_mid P c (hsh k hk1 hk.2) (hct k hk1 hk.2).le]
  · simp [hk]

lemma WtipOf_virasoro (P : UpperParams) (c d : ℝ)
    (hsh : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → xiStar ≤ chiSh P.toCutoffParams c (k : ℝ))
    (hct : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → xiStar < chiTilde P.toCutoffParams c (k : ℝ)) :
    WtipOf virasoroUpperDatum P c d = Wtip P c d := by
  ext u
  unfold WtipOf Wtip
  have hu : uSiteOf virasoroUpperDatum.toOuterTipDatum P.toCutoffParams c = uSite P.toCutoffParams c :=
    funext fun k => uSiteOf_virasoro P.toCutoffParams c hsh (fun k hk1 hk2 => (hct k hk1 hk2).le) k
  have he : epsUOf virasoroUpperDatum P c = epsU P c :=
    funext fun k => epsUOf_virasoro P c hsh hct k
  rw [hu, he]

lemma Pi0Of_virasoro (P : UpperParams) (c : ℝ)
    (hsh : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → xiStar ≤ chiSh P.toCutoffParams c (k : ℝ))
    (hct : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Nsplit P.toCutoffParams c → xiStar < chiTilde P.toCutoffParams c (k : ℝ))
    (n : ℕ) :
    Pi0Of virasoroUpperDatum P c n = Pi0 P c n := by
  unfold Pi0Of Pi0
  rw [WtipOf_virasoro P c 0 hsh hct]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.pi0_nonnegOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi0_nonnegOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.pi0_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi0_nonneg

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
