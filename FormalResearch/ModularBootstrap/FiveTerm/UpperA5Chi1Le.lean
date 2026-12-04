module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperA4MidMono
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowSiteModel
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6TipClose
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5WindowJets

/-! # A5 step (3.2b-0): `χ'_1 ≤ χ̃(T_1)` (`cts:upper-vac`, `ctu:upper-transfer`)

`chi1_le_of_sigmaOf D`: for `|d| ≤ 1/100`, `y > ξ_*` and `|a_1| + d ≤ κ σ̂^{(D)}(y)`,
`χ'^{(D)}_1(d) ≤ y` (two-point slope of `κ σ̂^{(D)}` at `y < χ'^{(D)}_1 ≤ ξ_* + 1` and
`κ σ̂^{(D)}(χ'^{(D)}_1) = |a_1| + d`). `chi1_le_chiTildeOf D T`: consequence for `y = χ̃^{(D)}(T)`,
`2 ≤ T ≤ N_split`, inside a `SiteModelOutOf D T` witness (feeds the `hchi` hypothesis of
`WindowHatSideOf`). The Virasoro declarations are re-derived from them. Class: proved. -/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperA5Chi1Le

open UpperDesign OuterStrip UpperE1 UpperE10 FormalResearch.Special
open UpperA5WindowSiteModel UpperA5WindowJets

/-- General-weight comparison `χ'^{(D)}_1(d) ≤ y` from `|a_1| + d ≤ κ σ̂^{(D)}(y)` over
`D : OuterTipDatum` (`cts:upper-vac`, `ctu:upper-transfer`). -/
theorem chi1_le_of_sigmaOf (D : OuterTipDatum) (P0 : CutoffParams) :
    ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
      ∀ y : ℝ, xiStar < y → |airyZero 1| + d ≤ kappaComb * sigmaHatOf D P0 c y →
        chi1Of D P0 c d ≤ y := by
  obtain ⟨r, c1a, hr, hc1a, h2⟩ := UpperA4MidX.sigma_two_pointOf D P0
  obtain ⟨c1s, hc1s, hs⟩ := UpperE1.chi1Of_spec D P0
  obtain ⟨c1i, hc1i, hinv⟩ := UpperE1.tauHatInvOf_spec D P0
  obtain ⟨c1l, hc1l, hlams⟩ := UpperE1.lam_le_of_large (ε := 1 / 2) (by norm_num)
  refine ⟨max (max c1a c1s) (max c1i c1l), le_trans hc1i ((le_max_left _ _).trans (le_max_right _ _)),
    fun c hc d hd y hy hσ => ?_⟩
  have hca : c1a ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have hcs : c1s ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have hci : c1i ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hcl : c1l ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans hc)
  have hc0 : 0 < c := by linarith only [hc1a, hca]
  obtain ⟨hξ1, hτ1⟩ := hs c hcs d hd
  have hkc := UpperA4.kappa_sigmaHatOf_chi1 D hc0 hτ1
  have hκ := kappaComb_pos
  have hl : 0 < lam c := UpperE7.lam_pos' hc0
  have hlam1 : lam c ≤ 1 / 2 := hlams c hcl
  obtain ⟨ha1, ha2⟩ := airyZero_one
  obtain ⟨hκ1, hκ2⟩ := kappaComb_bounds
  have habs : |airyZero 1| = -airyZero 1 := abs_of_neg (by linarith)
  have hd2 := abs_le.mp hd
  have hle : chi1Of D P0 c d ≤ xiStar + 1 := by
    have hlev1 : 3 / 4 ≤ (|airyZero 1| + d) / kappaComb := by
      rw [le_div_iff₀ kappaComb_pos, habs]; nlinarith
    have hlev2 : (|airyZero 1| + d) / kappaComb ≤ 1 := by
      rw [div_le_iff₀ kappaComb_pos, habs]; nlinarith
    obtain ⟨-, h, -⟩ := hinv c hci (lam c * (|airyZero 1| + d) / kappaComb)
      (by rw [mul_div_assoc]; nlinarith) (by rw [mul_div_assoc]; nlinarith)
    exact h
  by_contra hcon
  push Not at hcon
  have h3 := h2 c hca (chi1Of D P0 c d) y (by linarith only [hy, hr, xiStar_pos]) hcon.le hle
  have hp : 0 < kappaComb * (chi1Of D P0 c d - y) / (4 * lam c) :=
    div_pos (mul_pos hκ (by linarith only [hcon])) (by positivity)
  linarith only [h3, hp, hkc, hσ]

/-- Virasoro comparison `χ'_1(d) ≤ y` from `|a_1| + d ≤ κ σ̂(y)` (re-derived from
`chi1_le_of_sigmaOf`). -/
theorem chi1_le_of_sigma (P0 : CutoffParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ d : ℝ, |d| ≤ 1 / 100 →
    ∀ y : ℝ, xiStar < y → |airyZero 1| + d ≤ kappaComb * sigmaHat P0 c y → chi1 P0 c d ≤ y := by
  obtain ⟨c1, hc1, hOf⟩ := chi1_le_of_sigmaOf virasoroOuterTipDatum P0
  refine ⟨c1, hc1, fun c hc d hd y hy hσ => ?_⟩
  rw [← chi1Of_virasoro P0 c d]
  exact hOf c hc d hd y hy (by rwa [sigmaHatOf_virasoro P0 c hy.le])

private lemma airySite_ge_two_gt_a1 {d T : ℝ} (hd : |d| ≤ 1 / 100) (hT : 2 ≤ T) :
    |airyZero 1| + d ≤ kappaComb * airySite T := by
  have h2 : airySite 2 ≤ airySite T :=
    airySite_monotoneOn (show (2 : ℝ) ∈ Ici 1 by norm_num) (show T ∈ Ici 1 by simp only [mem_Ici]; linarith only [hT]) hT
  have hs2 : kappaComb * airySite 2 = |airyZero 2| := by
    have := airySite_nodes (k := 2) (by norm_num)
    have h2 : airySite 2 = |airyZero 2| / kappaComb := by simpa using this
    rw [h2]; have := kappaComb_pos.ne'; field_simp
  have h12' : |airyZero 1| + 1 < |airyZero 2| := by
    have h1 := airyZero_one.1
    have h2' := airyZero_two.2
    rw [abs_of_neg (airyZero_neg 1), abs_of_neg (airyZero_neg 2)]
    linarith
  have := (abs_le.mp hd).2
  nlinarith only [h2, hs2, h12', this, kappaComb_pos]

/-- General-weight comparison `χ'^{(D)}_1(d) ≤ χ̃^{(D)}(T)` inside a `SiteModelOutOf D T` witness
(`cts:upper-vac`, `ctu:upper-transfer`). Feeds the `hchi` hypothesis of `WindowHatSideOf`. -/
theorem chi1_le_chiTildeOf (D : UpperDatum) (T : TipThermalDatum D.toOuterTipDatum)
    (P : UpperParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c →
    ∀ {τ0 a0 rs C C' : ℝ} (d : ℝ), |d| ≤ 1 / 100 →
      ∀ T0 : ℝ, 2 ≤ T0 → T0 ≤ (Nsplit P.toCutoffParams c : ℝ) →
        SiteModelOutOf D T τ0 a0 rs C C' P c d →
        xiStar < chiTildeOf D.toOuterTipDatum P.toCutoffParams c T0 →
        chi1Of D.toOuterTipDatum P.toCutoffParams c d ≤
          chiTildeOf D.toOuterTipDatum P.toCutoffParams c T0 := by
  obtain ⟨c1, hc1, h⟩ := chi1_le_of_sigmaOf D.toOuterTipDatum P.toCutoffParams
  refine ⟨c1, hc1, fun c hc τ0 a0 rs C C' d hd T0 hT hTN hout hξ => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hch17, -⟩ := hout
  refine h c hc d hd _ hξ ?_
  rw [(hch17 T0 hT hTN).2.2.1]
  exact airySite_ge_two_gt_a1 hd hT

/-- Virasoro comparison `χ'_1(d) ≤ χ̃(T)` inside a `SiteModelOut` witness. -/
theorem chi1_le_chiTilde (P : UpperParams) : ∃ c1 : ℝ, 1 ≤ c1 ∧ ∀ c : ℝ, c1 ≤ c → ∀ {τ0 a0 rs C C' : ℝ} (d : ℝ), |d| ≤ 1 / 100 →
    ∀ T : ℝ, 2 ≤ T → T ≤ (Nsplit P.toCutoffParams c : ℝ) → SiteModelOut τ0 a0 rs C C' P c d →
    xiStar < chiTilde P.toCutoffParams c T → chi1 P.toCutoffParams c d ≤ chiTilde P.toCutoffParams c T := by
  obtain ⟨c1, hc1, h⟩ := chi1_le_of_sigma P.toCutoffParams
  refine ⟨c1, hc1, fun c hc τ0 a0 rs C C' d hd T hT hTN hout hξ => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hch17, -⟩ := hout
  refine h c hc d hd _ hξ ?_
  rw [(hch17 T hT hTN).2.2.1]
  exact airySite_ge_two_gt_a1 hd hT

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Chi1Le.chi1_le_of_sigmaOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chi1_le_of_sigmaOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Chi1Le.chi1_le_of_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chi1_le_of_sigma

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Chi1Le.chi1_le_chiTildeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chi1_le_chiTildeOf

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperA5Chi1Le.chi1_le_chiTilde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chi1_le_chiTilde

end FormalResearch.ModularBootstrap.FiveTerm.UpperA5Chi1Le
