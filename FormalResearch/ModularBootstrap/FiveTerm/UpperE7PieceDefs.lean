module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE7Pieces

/-!
# FIVE-U package E7, part 78: the concrete pieces `F_K`, `F_τ`, `F_tail` of `Esm2` and the identity `hsplit`

With `K = 2N-1` (`N = N_split`), `u = -κ σ̂(x)` and the cutoff `Y_c = χ^sh_{2N+1/2}` (`M_c(Y_c) = 2N + 1/4`):

* `pieceFK`   `= -Θ_K + 2 Σ_{k=2}^{2N} 𝒦(x, χ̃_k) + 𝒦(x, χ'_1) + (3/2) 𝒦(x, ξ_*) - tipE7`, with the smooth-kernel potential
  `Θ_K(x) = ∫_{ξ_*}^{Y_c} 2 M_c'(y) 𝒦(x, y) dy` (`pieceThetaK`); this is the Euler-Maclaurin piece carrying the tip cancellation;
* `pieceFTail` `= - log wTail_K(u)` (the Airy-window product tail);
* `pieceFTau`  the explicit remainder: `-(Θ - Θ_K) + lobeTerm + (log T_red - 𝒦(x, χ'_1)) + log pairTail_K - log A + (3/2) Ks - (3/2) 𝒦(x, ξ_*)
  - log B - 2 (K+1) log κ - (2 log Ai(u) - 2 log (u - a_1) - Σ 2 log(u - a_{j+2})) + Σ GPair`.

`pieceFTau` contains `-Θ_τ`-type terms (log|τ(x) - τ(y)| over the cut integral and the tail beyond `Y_c`), the lattice-versus-Airy comparison
(item 3 of `E7_WORKING_NOTES.md`), the site and pair tails, and, on the lobe side `x < ξ_*`, `lobeTerm` (which matches `-2 log Ai(u)`,
`u > 0`); so the identity `pieceSplit` holds for every `c d x` by unfolding, with the same (junk-valued) logarithms on both sides.
Class: proved (definitions and algebra).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE7

open FormalResearch.ModularBootstrap.FiveTerm.UpperDesign FormalResearch.ModularBootstrap.Upper.Ramped
  FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap
  FormalResearch.ModularBootstrap.FiveTerm.UpperE6 FormalResearch.Special FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The cutoff `Y_c = χ^sh_{2N+1/2}`, `M_c(Y_c) = 2N + 1/4`. -/
noncomputable def pieceYc (P : CutoffParams) (c : ℝ) : ℝ := chiSh P c (2 * (Nsplit P c : ℝ) + 1 / 2)

/-- The smooth-kernel potential `Θ_K(x) = ∫_{ξ_*}^{Y_c} 2 M_c'(y) 𝒦(x,y) dy`. -/
noncomputable def pieceThetaK (P : CutoffParams) (c x : ℝ) : ℝ :=
  ∫ y in Ioc xiStar (pieceYc P c), 2 * deriv (Mc P c) y * langerK x y

/-- The Euler-Maclaurin piece `F_K`. -/
noncomputable def pieceFK (P : UpperParams) (c d x : ℝ) : ℝ :=
  -pieceThetaK P.toCutoffParams c x +
    2 * ∑ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1), langerK x (chiTilde P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) +
    langerK x (chi1 P.toCutoffParams c d) + 3 / 2 * langerK x xiStar - tipE7 c x

/-- The window-product tail piece `F_tail = - log wTail_K(u)`, `u = -κ σ̂(x)`. -/
noncomputable def pieceFTail (P : UpperParams) (c _d x : ℝ) : ℝ :=
  -Real.log (wTail P c (2 * Nsplit P.toCutoffParams c - 1) (-(kappaComb * sigmaHat P.toCutoffParams c x)))

/-- The remainder piece `F_τ` (lattice-versus-Airy comparison, tails, lobe term). -/
noncomputable def pieceFTau (P : UpperParams) (c d x : ℝ) : ℝ :=
  let K := 2 * Nsplit P.toCutoffParams c - 1;
  let u := -(kappaComb * sigmaHat P.toCutoffParams c x);
  -(thetaPot P.toCutoffParams c x - pieceThetaK P.toCutoffParams c x) + lobeTerm P.toCutoffParams c x +
    (Real.log (Tred P.toCutoffParams c d x) - langerK x (chi1 P.toCutoffParams c d)) +
    Real.log (pairTail P c K x) - Real.log ((2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ)) +
    (3 / 2 * Ks x - 3 / 2 * langerK x xiStar) - Real.log (4 * π * Real.sqrt kappaComb) -
    2 * ((K : ℝ) + 1) * Real.log kappaComb -
    (2 * Real.log (airyAi u) - 2 * Real.log (u - airyZero 1) -
      ∑ j ∈ Finset.range K, 2 * Real.log (u - airyZero (j + 2))) +
    ∑ j ∈ Finset.range K, GPair P c (j + 2) x

/-- **`hsplit`**: `Esm2 = F_K + F_τ + F_tail`, for every `c d x` (pure algebra). -/
theorem pieceSplit (P : UpperParams) (c d x : ℝ) :
    Esm2 P c d x = pieceFK P c d x + pieceFTau P c d x + pieceFTail P c d x := by
  unfold Esm2 EsmK pieceFK pieceFTau pieceFTail
  simp only
  ring


/-- `Esm2Reg` from the three `PieceReg`s of the concrete pieces. -/
theorem esm2Reg_of_concrete {ρ₂ : ℝ} {P : UpperParams} {Ce Cs : ℝ} (h₁ : PieceReg ρ₂ P Ce Cs (pieceFK P))
    (h₂ : PieceReg ρ₂ P Ce Cs (pieceFTau P)) (h₃ : PieceReg ρ₂ P Ce Cs (pieceFTail P)) : Esm2Reg ρ₂ P Ce Cs :=
  esm2Reg_of_pieces _ _ _ (fun c d x _ => pieceSplit P c d x) h₁ h₂ h₃

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.esm2Reg_of_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms esm2Reg_of_concrete

/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The cutoff `Y_c = χ^sh_{2N+1/2}`, `M_c(Y_c) = 2N + 1/4`. -/
noncomputable def pieceYcOf (D : OuterTipDatum) (P : CutoffParams) (c : ℝ) : ℝ := chiShOf D.toOuterStripDatum P c (2 * (Nsplit P c : ℝ) + 1 / 2)


/-- The smooth-kernel potential `Θ_K(x) = ∫_{ξ_*}^{Y_c} 2 M_c'(y) 𝒦(x,y) dy`. -/
noncomputable def pieceThetaKOf (D : OuterTipDatum) (P : CutoffParams) (c x : ℝ) : ℝ :=
  ∫ y in Ioc xiStar (pieceYcOf D P c), 2 * deriv (McOf D.toOuterStripDatum P c) y * langerK x y


/-- The Euler-Maclaurin piece `F_K`. -/
noncomputable def pieceFKOf (D : OuterTipDatum) (P : UpperParams) (c d x : ℝ) : ℝ :=
  -pieceThetaKOf D P.toCutoffParams c x +
    2 * ∑ j ∈ Finset.range (2 * Nsplit P.toCutoffParams c - 1), langerK x (chiTildeOf D P.toCutoffParams c ((j + 2 : ℕ) : ℝ)) +
    langerK x (chi1Of D P.toCutoffParams c d) + 3 / 2 * langerK x xiStar - tipE7 c x




/-! ### Over a datum (`FIVE-W` U9) -/

open FormalResearch.ModularBootstrap.FiveTerm.OuterStrip FormalResearch.ModularBootstrap.FiveTerm.UpperE1

/-- The window-product tail piece `F_tail = - log wTail_K(u)`, `u = -κ σ̂(x)`. -/
noncomputable def pieceFTailOf (D : UpperDatum) (P : UpperParams) (c _d x : ℝ) : ℝ :=
  -Real.log (wTailOf D P c (2 * Nsplit P.toCutoffParams c - 1) (-(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x)))


/-- The remainder piece `F_τ` (lattice-versus-Airy comparison, tails, lobe term). -/
noncomputable def pieceFTauOf (D : UpperDatum) (P : UpperParams) (c d x : ℝ) : ℝ :=
  let K := 2 * Nsplit P.toCutoffParams c - 1;
  let u := -(kappaComb * sigmaHatOf D.toOuterTipDatum P.toCutoffParams c x);
  -(thetaPotOf D.toOuterStripDatum P.toCutoffParams c x - pieceThetaKOf D.toOuterTipDatum P.toCutoffParams c x) + lobeTermOf D.toOuterTipDatum P.toCutoffParams c x +
    (Real.log (TredOf D.toOuterTipDatum P.toCutoffParams c d x) - langerK x (chi1Of D.toOuterTipDatum P.toCutoffParams c d)) +
    Real.log (pairTailOf D P c K x) - Real.log ((2 * Real.sqrt 2 / (π * lam c)) ^ (3 / 2 : ℝ)) +
    (3 / 2 * Ks x - 3 / 2 * langerK x xiStar) - Real.log (4 * π * Real.sqrt kappaComb) -
    2 * ((K : ℝ) + 1) * Real.log kappaComb -
    (2 * Real.log (airyAi u) - 2 * Real.log (u - airyZero 1) -
      ∑ j ∈ Finset.range K, 2 * Real.log (u - airyZero (j + 2))) +
    ∑ j ∈ Finset.range K, GPairOf D P c (j + 2) x


/-- **`hsplit`**: `Esm2 = F_K + F_τ + F_tail`, for every `c d x` (pure algebra). -/
theorem pieceSplitOf (D : UpperDatum) (P : UpperParams) (c d x : ℝ) :
    Esm2Of D P c d x = pieceFKOf D.toOuterTipDatum P c d x + pieceFTauOf D P c d x + pieceFTailOf D P c d x := by
  unfold Esm2Of EsmKOf pieceFKOf pieceFTauOf pieceFTailOf
  simp only
  ring



/-- `Esm2Reg` from the three `PieceReg`s of the concrete pieces. -/
theorem esm2Reg_of_concreteOf (D : UpperDatum) {ρ₂ : ℝ} {P : UpperParams} {Ce Cs : ℝ} (h₁ : PieceRegOf D ρ₂ P Ce Cs (pieceFKOf D.toOuterTipDatum P))
    (h₂ : PieceRegOf D ρ₂ P Ce Cs (pieceFTauOf D P)) (h₃ : PieceRegOf D ρ₂ P Ce Cs (pieceFTailOf D P)) : Esm2RegOf D ρ₂ P Ce Cs :=
  esm2Reg_of_piecesOf D _ _ _ (fun c d x _ => pieceSplitOf D P c d x) h₁ h₂ h₃


/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.pieceSplitOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pieceSplitOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE7.esm2Reg_of_concreteOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms esm2Reg_of_concreteOf

end FormalResearch.ModularBootstrap.FiveTerm.UpperE7
