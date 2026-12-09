module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.BulkWeberCorrectorEngine

/-!
# Paper J, Phase III P4: the model chain of the bulk block, uniformly in `(μ, X)`

Source: `thm:eng-corr`, `prop:cha-halfrow`, `lem:cha-L`.

`bulk_model_uniform` combines the three ingredients of P4 for the extended Weber chart on a bulk block (`PrincipalReg F K 5`):

1. the uniform smoothness data of the model symbols (`bulk_uniform_data`);
2. the *uniform* order-`3` expansions of the rows `(g₀, 0)` of the defect and of the Casoratian, with common constants
   (`model_family_facts`, from `weber_symbolExp_family` of P3);
3. the *pointwise* corrector theorem at `K = 0`, `m = 1` (`weber_K0_engine`, `localized_eng_corr`, `PInvOn_all`);

and concludes, by `uniform_of_paf_pointwise`, that the model defect is `O(h²)` and the model Casoratian `1 + O(h²)` with
constants independent of `(μ, X) ∈ K × [Jlo, Jhi]` and of `u`.  The comparison with the lattice symbols of the chain
(`E_K`) is `BulkWeberCorrector.lean`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Finset
open FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.TheoremA
open FormalResearch.JacobiEigenvectors.Engine

variable {Par : Type*} [TopologicalSpace Par]

/-- **The model chain of a bulk block is a uniform `O(h²)` defect with `F_cas = 1 + O(h²)`** (module docstring). -/
theorem bulk_model_uniform {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 5)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) :
    ∃ η Bg Bp cg C1 C2 δ : ℝ, 0 < η ∧ 4 * η ≤ σ ∧ 0 < δ ∧ 0 < cg ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc (-(2 * η)) (c + 2 * η),
        cg ≤ bulkG0 F μ X u ∧ bulkG0 F μ X u ≤ Bg) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 c, ∀ h : ℝ, |h| < δ → ∀ i j,
        |weberPiP (bulkWeberYExt F μ X) u h i j| ≤ Bp ∧ |weberPiM (bulkWeberYExt F μ X) u h i j| ≤ Bp) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ Icc 0 c, ∀ h : ℝ, |h| < δ → ∀ k : Fin 2,
        |defectRow (fun s _ => bulkP0Ext F μ s) (fun u _ => bulkQQ0 F μ X u) (fun u _ => bulkG0 F μ X u)
          (fun _ _ => 0) (weberPiP (bulkWeberYExt F μ X)) (weberPiM (bulkWeberYExt F μ X)) u h k| ≤ C1 * |h| ^ 2) ∧
      (∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ s ∈ Icc (-(η / 2)) (c + η / 2), ∀ h : ℝ, |h| < δ →
        |Fcas (fun s _ => bulkP0Ext F μ s) (fun u _ => bulkG0 F μ X u) (fun _ _ => 0)
          (weberPiM (bulkWeberYExt F μ X)) s h - 1| ≤ C2 * |h| ^ 2) := by
  obtain ⟨η, vlo, vhi, B, hη, hη4, hη32, hvlo, hB0, hV, hBY, hBP, hBG, hBQ⟩ :=
    bulk_uniform_data hK hhyp hreg hband hgeom hoverlap
  have hc : 0 < c := by linarith [hgeom.1, hgeom.2.1]
  have hσ : 0 < σ := hgeom.2.2.1
  set J : Set ℝ := Icc (-(2 * η)) (c + 2 * η) with hJ
  have hsubJ : ∀ u, u ∈ Icc (-(η / 2)) (c + η / 2) → u ∈ J := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hsubJ' : ∀ u, u ∈ Icc 0 c → u ∈ J := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  set S1 : Set ((Par × ℝ) × ℝ) := (K ×ˢ Icc Jlo Jhi) ×ˢ Icc 0 c with hS1
  set S2 : Set ((Par × ℝ) × ℝ) := (K ×ˢ Icc Jlo Jhi) ×ˢ Icc (-(η / 2)) (c + η / 2) with hS2
  -- common facts
  have hYcd : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, ∀ u ∈ J, ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (bulkWeberYExt F μ X) u :=
    fun μ hμ X hX u hu => bulkYExt_contDiffAt hK hhyp hreg hband hgeom hoverlap hμ hX
      (by linarith [hu.1, hη32]) (by linarith [hu.2, hη32])
  have hPcd : ∀ μ ∈ K, ∀ u ∈ J, ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) (bulkP0Ext F μ) u :=
    fun μ hμ u hu => bulkP0Ext_contDiffAt hhyp hreg hc hσ hgeom.2.2.2 hμ
      (by linarith [hu.1, hη32]) (by linarith [hu.2, hη32])
  -- the pointwise corrector theorem for each datum
  have hpt : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi,
      (∀ k : Fin 2, ∃ C δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc 0 c, ∀ h : ℝ, |h| < δ →
        |defectRow (fun s _ => bulkP0Ext F μ s) (fun u _ => bulkQQ0 F μ X u) (fun u _ => bulkG0 F μ X u)
          (fun _ _ => 0) (weberPiP (bulkWeberYExt F μ X)) (weberPiM (bulkWeberYExt F μ X)) u h k| ≤ C * |h| ^ 2) ∧
      (∃ C δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (-(η / 2)) (c + η / 2), ∀ h : ℝ, |h| < δ →
        |Fcas (fun s _ => bulkP0Ext F μ s) (fun u _ => bulkG0 F μ X u) (fun _ _ => 0)
          (weberPiM (bulkWeberYExt F μ X)) s h - 1| ≤ C * |h| ^ 2) := by
    intro μ hμ X hX
    exact weber_K0_engine (Y := bulkWeberYExt F μ X) (pp0 := bulkP0Ext F μ) hc hη
      (fun u hu => hYcd μ hμ X hX u hu)
      (fun u hu => (hPcd μ hμ u hu).of_le (by exact_mod_cast (by norm_num : 3 ≤ 4)))
      (fun u hu => by
        have := (hV μ hμ X hX u hu).1
        have h2 : (0 : ℝ) < vlo / 2 := by linarith
        exact lt_of_lt_of_le h2 this)
  -- the uniform expansions, on the two index sets
  have hL1 : -(2 * η) < (0 : ℝ) := by linarith
  have hR1 : c < c + 2 * η := by linarith
  obtain ⟨D1, F1b, F1c⟩ := model_family_facts (S := S1) (L := -(2 * η)) (R := c + 2 * η) (a' := 0) (b' := c)
    (B := B) hL1 hR1 hB0 (fun a => bulkWeberYExt F a.1.1 a.1.2) (fun a => bulkP0Ext F a.1.1)
    (fun a => bulkQQ0 F a.1.1 a.1.2) (fun a => bulkG0 F a.1.1 a.1.2) (fun a => a.2)
    (fun a ha => hBY a.1.1 ha.1.1 a.1.2 ha.1.2) (fun a ha => hBP a.1.1 ha.1.1 a.1.2 ha.1.2)
    (fun a ha => hBQ a.1.1 ha.1.1 a.1.2 ha.1.2 a.2 (hsubJ' a.2 ha.2))
    (fun a ha => hBG a.1.1 ha.1.1 a.1.2 ha.1.2) (fun a ha => ha.2)
  obtain ⟨-, D2, -⟩ := model_family_facts (S := S2) (L := -(2 * η)) (R := c + 2 * η) (a' := -(η / 2)) (b' := c + η / 2)
    (B := B) (by linarith) (by linarith) hB0 (fun a => bulkWeberYExt F a.1.1 a.1.2) (fun a => bulkP0Ext F a.1.1)
    (fun a => bulkQQ0 F a.1.1 a.1.2) (fun a => bulkG0 F a.1.1 a.1.2) (fun a => a.2)
    (fun a ha => hBY a.1.1 ha.1.1 a.1.2 ha.1.2) (fun a ha => hBP a.1.1 ha.1.1 a.1.2 ha.1.2)
    (fun a ha => hBQ a.1.1 ha.1.1 a.1.2 ha.1.2 a.2 (hsubJ a.2 ha.2))
    (fun a ha => hBG a.1.1 ha.1.1 a.1.2 ha.1.2) (fun a ha => ha.2)
  -- uniformisation
  have hU1 : ∀ k : Fin 2, ∃ C δ : ℝ, 0 < δ ∧ ∀ a ∈ S1, ∀ h : ℝ, |h| < δ →
      |defectRow (fun s _ => bulkP0Ext F a.1.1 s) (fun u _ => bulkQQ0 F a.1.1 a.1.2 u)
        (fun u _ => bulkG0 F a.1.1 a.1.2 u) (fun _ _ => 0) (weberPiP (bulkWeberYExt F a.1.1 a.1.2))
        (weberPiM (bulkWeberYExt F a.1.1 a.1.2)) a.2 h k| ≤ C * |h| ^ 2 := fun k =>
    uniform_of_paf_pointwise (D1 k) fun a ha => by
      obtain ⟨C, δ, hδ, H⟩ := (hpt a.1.1 ha.1.1 a.1.2 ha.1.2).1 k
      exact ⟨C, δ, hδ, fun h hh => H a.2 ha.2 h hh⟩
  have hU2 : ∃ C δ : ℝ, 0 < δ ∧ ∀ a ∈ S2, ∀ h : ℝ, |h| < δ →
      |Fcas (fun s _ => bulkP0Ext F a.1.1 s) (fun u _ => bulkG0 F a.1.1 a.1.2 u) (fun _ _ => 0)
        (weberPiM (bulkWeberYExt F a.1.1 a.1.2)) a.2 h - 1| ≤ C * |h| ^ 2 :=
    uniform_of_paf_pointwise (D2.sub (PAF.const 3 1)) fun a ha => by
      obtain ⟨C, δ, hδ, H⟩ := (hpt a.1.1 ha.1.1 a.1.2 ha.1.2).2
      exact ⟨C, δ, hδ, fun h hh => H a.2 ha.2 h hh⟩
  obtain ⟨C0, δ0, hδ0, H0⟩ := hU1 0
  obtain ⟨C1', δ1', hδ1', H1⟩ := hU1 1
  obtain ⟨C2, δ2, hδ2, H2⟩ := hU2
  obtain ⟨Bp, δp, hδp, Hp⟩ := F1c
  refine ⟨η, B, Bp, Real.sqrt (1 / (|vhi| + 1)), max C0 C1', C2, min (min δ0 δ1') (min δ2 δp), hη, hη4,
    lt_min (lt_min hδ0 hδ1') (lt_min hδ2 hδp), Real.sqrt_pos.mpr (by positivity), ?_, ?_, ?_, ?_⟩
  · intro μ hμ X hX u hu
    have hvb := hV μ hμ X hX u hu
    have hpos : 0 < bulkV0 F μ X u := by linarith [hvb.1]
    refine ⟨Real.sqrt_le_sqrt ?_, (le_abs_self _).trans ((hBG μ hμ X hX).bdd u hu)⟩
    exact one_div_le_one_div_of_le hpos (by linarith [hvb.2, le_abs_self vhi])
  · intro μ hμ X hX u hu h hh i j
    exact Hp ((μ, X), u) ⟨⟨hμ, hX⟩, hu⟩ h
      (lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_right _ _))) i j
  · intro μ hμ X hX u hu h hh k
    have hh0 : |h| < δ0 := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _))
    have hh1 : |h| < δ1' := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _))
    fin_cases k
    · exact (H0 ((μ, X), u) ⟨⟨hμ, hX⟩, hu⟩ h hh0).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (H1 ((μ, X), u) ⟨⟨hμ, hX⟩, hu⟩ h hh1).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro μ hμ X hX s hs h hh
    exact H2 ((μ, X), s) ⟨⟨hμ, hX⟩, hs⟩ h
      (lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_left _ _)))

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulk_model_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulk_model_uniform

end FormalResearch.JacobiEigenvectors.Charts
