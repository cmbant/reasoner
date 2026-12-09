module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberLangerIdentity
public import FormalResearch.JacobiEigenvectors.Charts.WeberCoordBulk

/-!
# Paper J, charts (Phase III, `P2b`): the Langer identity for the bulk Weber coordinate

Source: `charts.tex` `lem:cha-L` (`eq:cha-G4`), `prop:cha-halfrow` (a), `eq:tha-matchF`, `eq:tha-matchO`.

`bulkWeber_langer` (headline): for the matched coordinate `Y = bulkWeberY F μ X` of a bulk block (or any `C¹`
function agreeing with it on `[0, T]`, for instance its Hestenes extension to `u < 0`), the Langer condition
`eq:eng-langer` of `thm:eng-corr` holds on `[0, T]`, `c' ≤ T ≤ c + σ`:
`P₀(u) (Π₊(u,0)₁₁ + Π₋(u,0)₁₁) = X - B₀(u)`, `P₀ = √((L - u) G₀(u))`, for `Π_± = weberPiP/weberPiM Y`.

The proof differentiates `matchO` / `matchF` (`WeberLangerIdentity.lean`).  Regularity needed: `Y ∈ C¹` at each point of
`[0, T]` (`ContDiffAt ℝ 1`); `exists_bulk_weber_coord` provides `C³` on `[0, c + σ]` (one-sidedly at the ends), so any
`C¹` extension past `0` (and past `T` if `T = c + σ`) works.  `bulkWeber_langerData` is the instantiation of
`WeberLangerData` and the form to reuse.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA
open FormalResearch.JacobiEigenvectors.Engine

section BulkLanger

variable {Par : Type*} [TopologicalSpace Par]

/-- **The inputs of the Langer identity hold for the bulk Weber coordinate** (`prop:cha-halfrow` (a)): on `[0, T]`,
`c' ≤ T ≤ c + σ`, for any `Yb` agreeing with `bulkWeberY F μ X` there and `C¹` there, with `ε = bulkEps`. -/
theorem bulkWeber_langerData {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ T : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hT1 : c' ≤ T) (hT2 : T ≤ c + σ)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) {Yb : ℝ → ℝ}
    (hYb : ∀ u ∈ Icc 0 T, ContDiffAt ℝ 1 Yb u) (hEq : EqOn Yb (bulkWeberY F μ X) (Icc 0 T)) :
    WeberLangerData F.L (F.G 0 μ) (F.B 0 μ) X (F.uMinus μ X) T (bulkEps F μ X) Yb := by
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have ⟨g, hhypK⟩ := hhyp
  have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
  have hov := hoverlap μ hμ X hX
  obtain ⟨cH, CY, M_Y, hcH, -, hturn, hHz, -, hmO, -, -, -, -⟩ :=
    exists_bulk_weber_coord hK hhyp hreg hband hgeom hoverlap
  have hT0 : 0 < T := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hus_lt : F.uMinus μ X < T := by linarith [hp.2.1, hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hTL : T < F.L := by linarith [hgeom.2.2.2]
  have hTc : T ≤ c + σ := hT2
  refine
    { hT := hT0
      hus0 := hp.1
      hus := hus_lt
      hTL := hTL
      hG := (hreg.1.1 μ hμ).continuousOn
      hB := (hreg.2.1 μ hμ).continuousOn
      hGpos := fun v hv => lt_of_lt_of_le (hhypK μ hμ).gstar_pos ((hhypK μ hμ).G0_lb v hv)
      Tpos := fun u hu => hp.2.2.2.2.1 u ⟨hu.1, hu.2.trans hTc⟩
      Tneg := fun u hu => hp.2.2.2.1 u hu
      Tus := hp.2.2.1
      hε := ?_
      hεQ := ?_
      hY := hYb
      Ysq_osc := ?_
      Ysq_forb := ?_
      matchO := ?_
      matchF := ?_ }
  · intro hum
    exact bulkEps_eq_pos_or_neg (bulk_forb_sign hhyp hreg hband hgeom hoverlap hμ hX hum).1
  · intro hum v hv
    exact (bulk_forb_sign hhyp hreg hband hgeom hoverlap hμ hX hum).2.1 v hv
  · intro u hu
    have hu' : u ∈ Icc 0 (c + σ) := ⟨(lt_of_le_of_lt hp.1 hu.1).le, hu.2.trans hTc⟩
    have h1 := hturn μ hμ X hX u hu'
    have h2 := hHz μ hμ X hX u hu'
    rw [hEq ⟨(lt_of_le_of_lt hp.1 hu.1).le, hu.2⟩]
    have : 0 < (u - F.uMinus μ X) * bulkWeberHz F μ X u := mul_pos (sub_pos.mpr hu.1) (lt_of_lt_of_le hcH h2)
    linarith only [h1, this]
  · intro u hu
    have hu' : u ∈ Icc 0 (c + σ) := ⟨hu.1, by linarith [hu.2, hus_lt, hTc]⟩
    have h1 := hturn μ hμ X hX u hu'
    have h2 := hHz μ hμ X hX u hu'
    rw [hEq ⟨hu.1, by linarith [hu.2, hus_lt]⟩]
    have : (u - F.uMinus μ X) * bulkWeberHz F μ X u < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hu.2) (lt_of_lt_of_le hcH h2)
    linarith only [h1, this]
  · intro u hu
    rw [hEq ⟨(le_trans hp.1 hu.1), hu.2⟩]
    exact hmO μ hμ X hX u ⟨hu.1, hu.2.trans hTc⟩
  · intro u hu
    have hult : u < F.uMinus μ X := hu.2
    have hum : 0 < F.uMinus μ X := lt_trans hu.1 hu.2
    have hfs := bulk_forb_sign hhyp hreg hband hgeom hoverlap hμ hX hum
    have hε_sq : bulkEps F μ X ^ 2 = 1 := by
      rcases bulkEps_eq_pos_or_neg hfs.1 with h | h <;> norm_num [h]
    have hAF : 0 < bulkAF F μ X u := bulkAF_pos hhyp hreg hband hgeom hoverlap hμ hX hu.1.le hult
    have hYeq : bulkEps F μ X * bulkWeberY F μ X u = (existsUnique_Fmod_eq hu.1.le hAF).choose := by
      unfold bulkWeberY
      simp only [hult, hu.1.le, hAF, and_self, ↓reduceDIte]
      rw [← mul_assoc, ← sq, hε_sq, one_mul]
    have hspec := (existsUnique_Fmod_eq hu.1.le hAF).choose_spec.1
    rw [← hYeq] at hspec
    have huT : u ∈ Icc 0 T := ⟨hu.1.le, by linarith [hu.2, hus_lt]⟩
    rw [hEq huT]
    refine ⟨by have := hspec.1; have := Real.sqrt_nonneg u; linarith, ?_⟩
    rw [hspec.2]; rfl

/-- **`bulkWeber_langer` (`lem:cha-L`, `eq:eng-langer`): the Langer identity for the bulk Weber coordinate.**
Let `Y = bulkWeberY F μ X` be the matched Weber coordinate of a bulk block (`exists_bulk_weber_coord`), and let `Yb`
agree with it on `[0, T]`, `c' ≤ T ≤ c + σ`, and be `C¹` at every point of `[0, T]` (for example the `C⁴` Hestenes
extension of `Y` past `u = 0`).  Then for all `u ∈ [0, T]`
`P₀(u) · ((weberPiP Yb u 0) 0 0 + (weberPiM Yb u 0) 0 0) = X - B₀(u)`, `P₀(u) = √((L - u) G₀(u))`,
that is, the condition `langer : pp u 0 * (PiP u 0 0 0 + PiM u 0 0 0) = qq u 0` of `LocalCorrSetting` with
`pp u 0 = P₀(u)`, `qq u 0 = X - B₀(u)`. -/
theorem bulkWeber_langer {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ T : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hT1 : c' ≤ T) (hT2 : T ≤ c + σ)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) {Yb : ℝ → ℝ}
    (hYb : ∀ u ∈ Icc 0 T, ContDiffAt ℝ 1 Yb u) (hEq : EqOn Yb (bulkWeberY F μ X) (Icc 0 T)) :
    ∀ u ∈ Icc 0 T, Real.sqrt ((F.L - u) * F.G 0 μ u) * ((weberPiP Yb u 0) 0 0 + (weberPiM Yb u 0) 0 0) =
      X - F.B 0 μ u :=
  (bulkWeber_langerData hK hhyp hreg hband hgeom hoverlap hT1 hT2 hμ hX hYb hEq).langer

end BulkLanger

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulkWeber_langer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulkWeber_langer

end FormalResearch.JacobiEigenvectors.Charts
