module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Sites
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Real
public import FormalResearch.ModularBootstrap.FiveTerm.UpperDatum

/-!
# FIVE-U package E7, part 3: the profile on the whole real window (including `x ≤ χ'_1`)

`UpperE6Real.uProf_eq` gives `u = Re ℰ_δ · B_D(x)` with `B_D(x) ≥ 0` only for `x > χ'_1` (Region II).  The window `[x_-, x_split]`
also contains `x ≤ χ'_1`, where the first Blaschke factor `T_{χ'_1}(x) = tanh(π(x-χ'_1)/2) tanh(π(x+χ'_1)/2)` is `≤ 0`.
`uProf_eq_all`: for **every** real `x`, `B_D(x) = t(x) r` with `t = tanh·tanh` the real first factor and `r ≥ 0` the real pair
product, and `u(x) = Re ℰ_δ(x) · t(x) · r`.  Class: proved.
-/

@[expose] public section

open Filter Topology Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.Upper.Comb FormalResearch.ModularBootstrap.Upper.Design
open FormalResearch.ModularBootstrap.Upper.Positivity FormalResearch.ModularBootstrap.FiveTerm.UpperDesign
open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE6
open FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The real first factor `t(x) = tanh(π(x-χ'_1)/2) tanh(π(x+χ'_1)/2)`. -/
noncomputable def firstFac (P0 : CutoffParams) (c d x : ℝ) : ℝ :=
  Real.tanh (π * (x - chi1 P0 c d) / 2) * Real.tanh (π * (x + chi1 P0 c d) / 2)

/-- **The profile on the whole real axis**: `B_D(x) = t(x) r`, `r ≥ 0` (the real pair product), and `u = Re ℰ_δ · t · r`. -/
theorem uProf_eq_all (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ) (h0 : ∀ k, 2 ≤ k → 0 ≤ epsPrime P c k)
    (h8 : ∀ k, 2 ≤ k → epsPrime P c k ≤ 1 / 8) (x : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ BD P c d (x : ℂ) = ((firstFac P.toCutoffParams c d x * r : ℝ) : ℂ) ∧
      uProf P c d x = (EeExt (delta P.toCutoffParams c) (x : ℂ)).re * (firstFac P.toCutoffParams c d x * r) := by
  have hb : ∀ k, |epsPrime P c (k + 2)| ≤ 1 / 8 := fun k => by
    rw [abs_of_nonneg (h0 _ (by omega))]; exact h8 _ (by omega)
  obtain ⟨r, hr0, hr, -⟩ := pairProd_real
    (fun j => chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) (fun j => epsPrime P c (j + 2))
    (fun _ => chiTilde_nn ..) hb
    (by simpa only [neg_mul] using summable_exp_neg_pi_chiTilde P.toCutoffParams hc) x
  have hT : blaschkeT (chi1 P.toCutoffParams c d : ℂ) (x : ℂ) = ((firstFac P.toCutoffParams c d x : ℝ) : ℂ) :=
    blaschkeT_ofReal_eq _ _
  have hBD : BD P c d (x : ℂ) = ((firstFac P.toCutoffParams c d x * r : ℝ) : ℂ) := by
    unfold BD; rw [hT, hr]; push_cast; ring
  refine ⟨r, hr0, hBD, ?_⟩
  unfold uProf h0Vir
  rw [hBD, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The real first factor `t(x) = tanh(π(x-χ'_1)/2) tanh(π(x+χ'_1)/2)` over `D : OuterTipDatum` (`χ'_1 = chi1Of D`). -/
noncomputable def firstFacOf (D : OuterTipDatum) (P0 : CutoffParams) (c d x : ℝ) : ℝ :=
  Real.tanh (π * (x - chi1Of D P0 c d) / 2) * Real.tanh (π * (x + chi1Of D P0 c d) / 2)

/-- **The profile on the whole real axis over `D : UpperDatum`** (`FIVE-W` U9; the Virasoro `uProf_eq_all`):
`B_D^{(D)}(x) = t(x) r`, `r ≥ 0` the real pair product, and `u^{(D)} = Re ℰ_δ^{(D)} · t · r`. -/
theorem uProfOf_eq_all (D : UpperDatum) (P : UpperParams) {c : ℝ} (hc : 0 < c) (d : ℝ)
    (h0 : ∀ k, 2 ≤ k → 0 ≤ epsPrimeOf D P c k) (h8 : ∀ k, 2 ≤ k → epsPrimeOf D P c k ≤ 1 / 8) (x : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ BDOf D P c d (x : ℂ) = ((firstFacOf D.toOuterTipDatum P.toCutoffParams c d x * r : ℝ) : ℂ) ∧
      uProfOf D P c d x = (D.EeExt (delta P.toCutoffParams c) (x : ℂ)).re *
        (firstFacOf D.toOuterTipDatum P.toCutoffParams c d x * r) := by
  have hb : ∀ k, |epsPrimeOf D P c (k + 2)| ≤ 1 / 8 := fun k => by
    rw [abs_of_nonneg (h0 _ (by omega))]; exact h8 _ (by omega)
  obtain ⟨r, hr0, hr, -⟩ := pairProd_real
    (fun j => chiTildeOf D.toOuterTipDatum P.toCutoffParams c ((j + 2 : ℕ) : ℝ))
    (fun j => epsPrimeOf D P c (j + 2))
    (fun _ => chiTildeOf_nn ..) hb
    (by simpa only [neg_mul] using summable_exp_neg_pi_chiTildeOf_e6 D.toOuterTipDatum P.toCutoffParams hc) x
  have hT : blaschkeT (chi1Of D.toOuterTipDatum P.toCutoffParams c d : ℂ) (x : ℂ) =
      ((firstFacOf D.toOuterTipDatum P.toCutoffParams c d x : ℝ) : ℂ) :=
    blaschkeT_ofReal_eq _ _
  have hBD : BDOf D P c d (x : ℂ) = ((firstFacOf D.toOuterTipDatum P.toCutoffParams c d x * r : ℝ) : ℂ) := by
    unfold BDOf; rw [hT, hr]; push_cast; ring
  refine ⟨r, hr0, hBD, ?_⟩
  unfold uProfOf h0Of
  rw [hBD, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.uProfOf_eq_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uProfOf_eq_all

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.uProf_eq_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uProf_eq_all

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
