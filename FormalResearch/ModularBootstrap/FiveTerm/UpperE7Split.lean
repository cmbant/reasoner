module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Window

/-!
# FIVE-U package E7, part 14: the window log-ratio in potential form (E7.5, step 1)

On the window the log-ratio `Ewin = log (numE7/denE7) - tipE7` of `e7_E_window` is rewritten *exactly* in terms of the
continuum potential `Θ = thetaPot`: the exact outer function `‖F_δ(ζ_D)‖` and `Re ℰ_δ` cancel (`EeExt_modulus_all`,
`thetaPot_unified`), leaving (`ewin_potential`)

`E = -Θ - c 2π k m^{3/2} + 3π k m^{1/2} Ψ_δ(τ) + log T_red + log r - log A + (3/2) K_s - log B - 2 log κ - log S_red(-κσ̂) - tip`,

`m = max(-τ, 0)`, `r` the real pair product.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap FormalResearch.ModularBootstrap.FiveTerm.UpperE1
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.Special

/-- The tip-layer potential terms of `F_even^exact` and `Θ`: `-c 2π k m^{3/2} + 3π k m^{1/2} Ψ_δ(τ)`, `m = (-τ)_+`. -/
noncomputable def lobeTerm (P : CutoffParams) (c x : ℝ) : ℝ :=
  -(c * (2 * π * kTip * (max (-(langerTau x)) 0) ^ (3 / 2 : ℝ))) +
    3 * π * kTip * (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ) * psiDelta (delta P c) (langerTau x)

/-- **E7.5 (step 1): `E` in potential form.**  At `x > 0` with `T_red(x) > 0`, `S_red(-κσ̂(x)) > 0`. -/
theorem ewin_potential (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (h0 : ∀ k, 2 ≤ k → 0 < epsPrime P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) (hδ0 : 0 < delta P.toCutoffParams c)
    (hδ1 : delta P.toCutoffParams c < 1 / 4) {x : ℝ} (hx : 0 < x)
    (hT : 0 < Tred P.toCutoffParams c d x) (hS : 0 < Sred P c d (-(kappaComb * sigmaHat P.toCutoffParams c x))) :
    Ewin P c d x =
      -thetaPot P.toCutoffParams c x + lobeTerm P.toCutoffParams c x + Real.log (Tred P.toCutoffParams c d x) +
        Real.log (pairProdR P c x) - Real.log ((2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ)) + 3 / 2 * Ks x -
        Real.log (4 * π * Real.sqrt kappaComb) - 2 * Real.log kappaComb -
        Real.log (Sred P c d (-(kappaComb * sigmaHat P.toCutoffParams c x))) - tipE7 c x := by
  have hlam : 0 < lam c := lam_pos' hc
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hApos : 0 < (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) := by positivity
  have hBpos : 0 < 4 * π * Real.sqrt kappaComb := by have := Real.sqrt_pos.2 hκ; positivity
  have hr := pairProdR_pos P hc h0 h8 x
  obtain ⟨hEpos, -⟩ := EeExt_real_pos hδ0 hδ1 x
  have hFn := fnorm_pos hδ0 hδ1 hx
  have hmod := EeExt_modulus_all hδ0 hδ1 hx
  have hnorm : ‖EeExt (delta P.toCutoffParams c) (x : ℂ)‖ = (EeExt (delta P.toCutoffParams c) (x : ℂ)).re := by
    obtain ⟨-, him⟩ := EeExt_real_pos hδ0 hδ1 x
    have : EeExt (delta P.toCutoffParams c) (x : ℂ) = (((EeExt (delta P.toCutoffParams c) (x : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    conv_lhs => rw [this]
    rw [Complex.norm_real, Real.norm_of_nonneg hEpos.le]
  rw [hnorm] at hmod
  set Ee := (EeExt (delta P.toCutoffParams c) (x : ℂ)).re with hEe
  set ReD := (DeltaPhi (delta P.toCutoffParams c) (x : ℂ)).re with hReD
  set Fn := ‖fDelta Gout (delta P.toCutoffParams c) (zetaD (x : ℂ))‖ with hFn'
  have hlogEe : Real.log Ee = Real.log Fn - ReD := by
    rw [← hmod, Real.log_mul hEpos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hth := thetaPot_unified P.toCutoffParams hc hδ0 hδ1 hx
  have hLf : Real.log (Fexact P.toCutoffParams c x) =
      Real.log Fn - 3 * π * kTip * (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ) * psiDelta (delta P.toCutoffParams c) (langerTau x) := by
    unfold Fexact
    rw [Real.log_mul hFn.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hFex : 0 < Fexact P.toCutoffParams c x := by unfold Fexact; positivity
  have hnum : 0 < numE7 P c d x := by
    unfold numE7; positivity
  have hden : 0 < denE7 P c d x := by
    unfold denE7; positivity
  have hlnum : Real.log (numE7 P c d x) = Real.log Ee + Real.log (Tred P.toCutoffParams c d x) +
      Real.log (pairProdR P c x) + c * Lfun x := by
    unfold numE7
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) hr.ne',
      Real.log_mul hEpos.ne' hT.ne', Real.log_exp]
  have hlden : Real.log (denE7 P c d x) = Real.log ((2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ)) - 3 / 2 * Ks x +
      Real.log (4 * π * Real.sqrt kappaComb) + 2 * Real.log kappaComb +
      Real.log (Sred P c d (-(kappaComb * sigmaHat P.toCutoffParams c x))) +
      Real.log (Fexact P.toCutoffParams c x) := by
    unfold denE7
    rw [Real.log_mul (by positivity) hFex.ne', Real.log_mul (by positivity) hS.ne',
      Real.log_mul (by positivity) hκ.ne', Real.log_mul (by positivity) hκ.ne',
      Real.log_mul (by positivity) hBpos.ne', Real.log_mul hApos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  unfold Ewin lobeTerm
  rw [Real.log_div hnum.ne' hden.ne', hlnum, hlden, hlogEe, hLf]
  have : c * Lfun x = -thetaPot P.toCutoffParams c x - c * (2 * π * kTip * (max (-(langerTau x)) 0) ^ (3 / 2 : ℝ)) +
      ReD := by rw [hth]; ring
  rw [this]
  ring

/-- The tip-layer potential terms over `D : OuterTipDatum` (`FIVE-W` U9). -/
noncomputable def lobeTermOf (D : OuterTipDatum) (P : CutoffParams) (c x : ℝ) : ℝ :=
  -(c * (2 * π * kTip * (max (-(langerTau x)) 0) ^ (3 / 2 : ℝ))) +
    3 * π * kTip * (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ) * UpperE0.psiDeltaOf D (delta P c) (langerTau x)

/-- **E7.5 (step 1): `E` in potential form over `D : UpperDatum`.**  At `x > 0` with `T_red(x) > 0`, `S_red(-κσ̂(x)) > 0`. -/
theorem ewin_potentialOf (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (h0 : ∀ k, 2 ≤ k → 0 < epsPrimeOf D P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8) (hδ0 : 0 < delta P.toCutoffParams c)
    (hδ1 : delta P.toCutoffParams c < 1 / 4) {x : ℝ} (hx : 0 < x)
    (hT : 0 < TredOf D.toOuterTipDatum P.toCutoffParams c d x) (hS : 0 < SredOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x))) :
    EwinOf D P c d x =
      -thetaPotOf D.toOuterStripDatum P.toCutoffParams c x + lobeTermOf D.toOuterTipDatum P.toCutoffParams c x + Real.log (TredOf D.toOuterTipDatum P.toCutoffParams c d x) +
        Real.log (pairProdROf D P c x) - Real.log ((2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ)) + 3 / 2 * Ks x -
        Real.log (4 * π * Real.sqrt kappaComb) - 2 * Real.log kappaComb -
        Real.log (SredOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x))) - tipE7 c x := by
  have hlam : 0 < lam c := lam_pos' hc
  have hκ : 0 < kappaComb := by unfold kappaComb; positivity
  have hApos : 0 < (2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ) := by positivity
  have hBpos : 0 < 4 * π * Real.sqrt kappaComb := by have := Real.sqrt_pos.2 hκ; positivity
  have hr := pairProdROf_pos D P hc h0 h8 x
  obtain ⟨hEpos, -⟩ := D.hEeExt_real hδ0 hδ1 x
  have hFn := fnorm_posOf D hδ0 hδ1 hx
  have hmod := EeExt_modulus_allOf D hδ0 hδ1 hx
  have hnorm : ‖D.EeExt (delta P.toCutoffParams c) (x : ℂ)‖ = (D.EeExt (delta P.toCutoffParams c) (x : ℂ)).re := by
    obtain ⟨-, him⟩ := D.hEeExt_real hδ0 hδ1 x
    have : D.EeExt (delta P.toCutoffParams c) (x : ℂ) = (((D.EeExt (delta P.toCutoffParams c) (x : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    conv_lhs => rw [this]
    rw [Complex.norm_real, Real.norm_of_nonneg hEpos.le]
  rw [hnorm] at hmod
  set Ee := (D.EeExt (delta P.toCutoffParams c) (x : ℂ)).re with hEe
  set ReD := (D.toOuterStripDatum.DeltaPhi (delta P.toCutoffParams c) (x : ℂ)).re with hReD
  set Fn := ‖fDelta D.Gout (delta P.toCutoffParams c) (zetaD (x : ℂ))‖ with hFn'
  have hlogEe : Real.log Ee = Real.log Fn - ReD := by
    rw [← hmod, Real.log_mul hEpos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hth := thetaPotOf_unified D.toOuterStripDatum P.toCutoffParams hc hδ0 hδ1 hx
  have hLf : Real.log (UpperE10.FexactOf D.toOuterTipDatum P.toCutoffParams c x) =
      Real.log Fn - 3 * π * kTip * (max (-(langerTau x)) 0) ^ (1 / 2 : ℝ) * UpperE0.psiDeltaOf D.toOuterTipDatum (delta P.toCutoffParams c) (langerTau x) := by
    unfold UpperE10.FexactOf
    rw [Real.log_mul hFn.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hFex : 0 < UpperE10.FexactOf D.toOuterTipDatum P.toCutoffParams c x := by unfold UpperE10.FexactOf; positivity
  have hnum : 0 < numE7Of D P c d x := by
    unfold numE7Of; positivity
  have hden : 0 < denE7Of D P c d x := by
    unfold denE7Of; positivity
  have hlnum : Real.log (numE7Of D P c d x) = Real.log Ee + Real.log (TredOf D.toOuterTipDatum P.toCutoffParams c d x) +
      Real.log (pairProdROf D P c x) + c * Lfun x := by
    unfold numE7Of
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) hr.ne',
      Real.log_mul hEpos.ne' hT.ne', Real.log_exp]
  have hlden : Real.log (denE7Of D P c d x) = Real.log ((2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ)) - 3 / 2 * Ks x +
      Real.log (4 * π * Real.sqrt kappaComb) + 2 * Real.log kappaComb +
      Real.log (SredOf D P c d (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x))) +
      Real.log (UpperE10.FexactOf D.toOuterTipDatum P.toCutoffParams c x) := by
    unfold denE7Of
    rw [Real.log_mul (by positivity) hFex.ne', Real.log_mul (by positivity) hS.ne',
      Real.log_mul (by positivity) hκ.ne', Real.log_mul (by positivity) hκ.ne',
      Real.log_mul (by positivity) hBpos.ne', Real.log_mul hApos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  unfold EwinOf lobeTermOf
  rw [Real.log_div hnum.ne' hden.ne', hlnum, hlden, hlogEe, hLf]
  have : c * Lfun x = -thetaPotOf D.toOuterStripDatum P.toCutoffParams c x - c * (2 * π * kTip * (max (-(langerTau x)) 0) ^ (3 / 2 : ℝ)) +
      ReD := by rw [hth]; ring
  rw [this]
  ring


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.ewin_potentialOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ewin_potentialOf

/-! ### The pair product splits as a finite product times a positive tail -/

open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Positivity FormalResearch.ModularBootstrap.Upper.Design
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6

lemma pairR_split (χ ε : ℕ → ℝ) (hχ : ∀ k, 0 ≤ χ k) (hε : ∀ k, |ε k| ≤ 1 / 8)
    (hsum : Summable fun k => Real.exp (-π * χ k)) (x : ℝ) (K : ℕ) :
    pairR χ ε x = (∏ j ∈ Finset.range K, blaschkePairQ (χ j) (ε j) x) *
      pairR (fun j => χ (j + K)) (fun j => ε (j + K)) x := by
  have hsum' : Summable fun j => Real.exp (-π * χ (j + K)) := (summable_nat_add_iff K).2 hsum
  have hmul : Multipliable (fun j => pairT (χ (j + K)) (ε (j + K)) (x : ℂ)) :=
    ((comb_pairProd_hasProdLocallyUniformlyOn (fun j => χ (j + K)) (fun j => ε (j + K))
      (fun j => hχ _) (fun j => hε _) hsum').hasProd
      (by simp : (x : ℂ) ∈ {b : ℂ | |b.im| < 7 / 8})).multipliable
  have h := hmul.prod_mul_tprod_nat_mul' (f := fun j => pairT (χ j) (ε j) (x : ℂ)) (k := K)
  obtain ⟨r', hr'0, hr', -⟩ := pairProd_real (fun j => χ (j + K)) (fun j => ε (j + K))
    (fun j => hχ _) (fun j => hε _) hsum' x
  unfold pairR
  rw [← h]
  rw [hr', Finset.prod_congr rfl (fun j _ => pairT_ofReal (χ j) (ε j) x), ← Complex.ofReal_prod,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  simp

/-- The comb's pair factor `Q_k(x) = |T_{χ̃_k + iε'_k}(x) T_{χ̃_k - iε'_k}(x)|`. -/
noncomputable def pairQ (P : UpperParams) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  blaschkePairQ (chiTilde P.toCutoffParams c (k : ℝ)) (epsPrime P c k) x

/-- The tail `∏_{k > K+1} Q_k` of the real pair product (`K` pairs `k = 2, …, K+1` split off). -/
noncomputable def pairTail (P : UpperParams) (c : ℝ) (K : ℕ) : ℝ → ℝ :=
  pairR (fun j => chiTilde P.toCutoffParams c (((j + K) + 2 : ℕ) : ℝ)) (fun j => epsPrime P c ((j + K) + 2))

lemma pairQ_pos (P : UpperParams) {c : ℝ} {k : ℕ} (_hk : 2 ≤ k) (h0 : 0 < epsPrime P c k)
    (h8 : epsPrime P c k ≤ 1 / 8) (x : ℝ) : 0 < pairQ P c k x :=
  Upper.Bump.blaschkePairQ_pos_of_eps h0 (h8.trans (by norm_num))

/-- **Exact splitting of the pair product**: `r = (∏_{k=2}^{K+1} Q_k) · tail_K`, with `tail_K > 0`. -/
theorem pairProdR_split (P : UpperParams) {c : ℝ} (hc : 0 < c) (h0 : ∀ k, 2 ≤ k → 0 < epsPrime P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) (K : ℕ) (x : ℝ) :
    pairProdR P c x = (∏ j ∈ Finset.range K, pairQ P c (j + 2) x) * pairTail P c K x ∧ 0 < pairTail P c K x := by
  have hχ : ∀ j : ℕ, 0 ≤ chiTilde P.toCutoffParams c (((j + 2 : ℕ)) : ℝ) := fun _ => chiTilde_nn ..
  have hsum : Summable fun j : ℕ => Real.exp (-π * chiTilde P.toCutoffParams c (((j + 2 : ℕ)) : ℝ)) := by
    simpa only [neg_mul] using summable_exp_neg_pi_chiTilde P.toCutoffParams hc
  have hb : ∀ j : ℕ, |epsPrime P c (j + 2)| ≤ 1 / 8 := fun j => by
    rw [abs_of_pos (h0 _ (by omega))]; exact h8 _ (by omega)
  refine ⟨pairR_split _ _ hχ hb hsum x K, ?_⟩
  exact pairR_pos _ _ (fun j => hχ _) (fun j => h0 _ (by omega)) (fun j => h8 _ (by omega))
    ((summable_nat_add_iff K).2 hsum) x

/-- Logarithmic form: `log r = ∑_{k=2}^{K+1} log Q_k + log tail_K`. -/
theorem log_pairProdR_split (P : UpperParams) {c : ℝ} (hc : 0 < c) (h0 : ∀ k, 2 ≤ k → 0 < epsPrime P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) (K : ℕ) (x : ℝ) :
    Real.log (pairProdR P c x) = (∑ j ∈ Finset.range K, Real.log (pairQ P c (j + 2) x)) +
      Real.log (pairTail P c K x) := by
  obtain ⟨h, hpos⟩ := pairProdR_split P hc h0 h8 K x
  rw [h, Real.log_mul (Finset.prod_pos fun j _ => pairQ_pos P (by omega) (h0 _ (by omega)) (h8 _ (by omega)) x).ne'
    hpos.ne', Real.log_prod fun j _ => (pairQ_pos P (by omega) (h0 _ (by omega)) (h8 _ (by omega)) x).ne']

/-- The comb's pair factor over `D : UpperDatum` (`FIVE-W` U9):  `Q_k(x) = |T_{χ̃_k + iε'_k}(x) T_{χ̃_k - iε'_k}(x)|`. -/
noncomputable def pairQOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  blaschkePairQ (chiTildeOf D.toOuterTipDatum P.toCutoffParams c (k : ℝ)) (epsPrimeOf D P c k) x

/-- The tail `∏_{k > K+1} Q_k` of the real pair product (`K` pairs `k = 2, …, K+1` split off). -/
noncomputable def pairTailOf (D : UpperDatum) (P : UpperParams) (c : ℝ) (K : ℕ) : ℝ → ℝ :=
  pairR (fun j => chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + K) + 2 : ℕ) : ℝ)) (fun j => epsPrimeOf D P c ((j + K) + 2))

lemma pairQOf_pos (D : UpperDatum) (P : UpperParams) {c : ℝ} {k : ℕ} (_hk : 2 ≤ k) (h0 : 0 < epsPrimeOf D P c k)
    (h8 : epsPrimeOf D P c k ≤ 1 / 8) (x : ℝ) : 0 < pairQOf D P c k x :=
  Upper.Bump.blaschkePairQ_pos_of_eps h0 (h8.trans (by norm_num))

/-- **Exact splitting of the pair product**: `r = (∏_{k=2}^{K+1} Q_k) · tail_K`, with `tail_K > 0`. -/
theorem pairProdROf_split (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (h0 : ∀ k, 2 ≤ k → 0 < epsPrimeOf D P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8) (K : ℕ) (x : ℝ) :
    pairProdROf D P c x = (∏ j ∈ Finset.range K, pairQOf D P c (j + 2) x) * pairTailOf D P c K x ∧ 0 < pairTailOf D P c K x := by
  have hχ : ∀ j : ℕ, 0 ≤ chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + 2 : ℕ)) : ℝ) := fun _ => UpperE6.chiTildeOf_nn ..
  have hsum : Summable fun j : ℕ => Real.exp (-π * chiTildeOf D.toOuterTipDatum P.toCutoffParams c (((j + 2 : ℕ)) : ℝ)) := by
    simpa only [neg_mul] using UpperE6.summable_exp_neg_pi_chiTildeOf_e6 D.toOuterTipDatum P.toCutoffParams hc
  have hb : ∀ j : ℕ, |epsPrimeOf D P c (j + 2)| ≤ 1 / 8 := fun j => by
    rw [abs_of_pos (h0 _ (by omega))]; exact h8 _ (by omega)
  refine ⟨pairR_split _ _ hχ hb hsum x K, ?_⟩
  exact pairR_pos _ _ (fun j => hχ _) (fun j => h0 _ (by omega)) (fun j => h8 _ (by omega))
    ((summable_nat_add_iff K).2 hsum) x

/-- Logarithmic form: `log r = ∑_{k=2}^{K+1} log Q_k + log tail_K`. -/
theorem log_pairProdROf_split (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (h0 : ∀ k, 2 ≤ k → 0 < epsPrimeOf D P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8) (K : ℕ) (x : ℝ) :
    Real.log (pairProdROf D P c x) = (∑ j ∈ Finset.range K, Real.log (pairQOf D P c (j + 2) x)) +
      Real.log (pairTailOf D P c K x) := by
  obtain ⟨h, hpos⟩ := pairProdROf_split D P hc h0 h8 K x
  rw [h, Real.log_mul (Finset.prod_pos fun j _ => pairQOf_pos D P (by omega) (h0 _ (by omega)) (h8 _ (by omega)) x).ne'
    hpos.ne', Real.log_prod fun j _ => (pairQOf_pos D P (by omega) (h0 _ (by omega)) (h8 _ (by omega)) x).ne']

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.log_pairProdROf_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_pairProdROf_split

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.log_pairProdR_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_pairProdR_split

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.ewin_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ewin_potential

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
