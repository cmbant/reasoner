module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.Charts.WeberLangerBulk
public import FormalResearch.JacobiEigenvectors.Charts.WeberLangerSlope

/-!
# Paper J, charts (Phase III, `P2b`): `V₀` of the bulk Weber chart, its identity and uniform bounds

Source: `charts.tex` `lem:cha-L` (`eq:cha-V0`), `eq:cha-V0weber`, `prop:cha-halfrow` (a).

`V₀ = P₀ Π₋(u,0)₁₂ = P₀ (a - Z b/2)` (`V0fun`, `weberV0sym`).  On the bulk chart:

* `bulkWeber_V0_sq_mul`: `V₀² (4u - Y²) = T(u; X) = 4E₀ - Q₀²` on `[0, T]` (the Langer condition and `a² - q b² = 1`),
  so `V₀ = √(Δ₀/(4u - Y²))` away from the turning point (`bulkWeber_V0_eq_sqrt`, `eq:cha-V0weber`);
* `bulkWeber_V0` (headline): `0 < vlo ≤ V₀ ≤ vhi` on `[0, T]`, uniformly in `(μ, X) ∈ K × [Jlo, Jhi]`, in `T`, in the
  extension `Yb` and in `pp`; in particular `V₀ > 0` *at* the turning point (there `V₀ = P₀ (1 - Y Y'/2) = P₀ H_Z/4`);
* regularity: `V₀`, `M₀` and the Langer symbol are `C^k` when `Y ∈ C^{k+1}` (`WeberLangerZero.lean`), and
  `weber_g0_bsmoothOn` gives `BSmoothOn I 3` of `g₀ = √(c₀/V₀)` from `Y ∈ C⁴` (so `LocalCorrectors.g_reg 0` at `K = 0`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.Charts

open Set Filter Topology MeasureTheory
open FormalResearch.JacobiEigenvectors.Setting
open FormalResearch.JacobiEigenvectors.TheoremA
open FormalResearch.JacobiEigenvectors.Engine

/-! ### The turning point: `V₀(u_-) = P₀ (1 - Y Y'/2) ≥ P₀ c_H/4` -/

section Turn

variable {Yb Hz : ℝ → ℝ} {us T cH : ℝ}

/-- If `4u - Y² = (u - u_-) H_Z(u)` with `H_Z ≥ c_H` on `[0, T]`, `u_- < T`, and `Y` is differentiable at `u_-`, then
`Y(u_-)² = 4 u_-` and `4 - 2 Y Y'(u_-) ≥ c_H` (`H_Z(u_-)` is the derivative of `4u - Y²`). -/
lemma turn_slope_ge (hus0 : 0 ≤ us) (hus : us < T)
    (hg : ∀ u ∈ Icc 0 T, 4 * u - Yb u ^ 2 = (u - us) * Hz u) (hHz : ∀ u ∈ Icc 0 T, cH ≤ Hz u)
    (hd : DifferentiableAt ℝ Yb us) :
    Yb us ^ 2 = 4 * us ∧ cH ≤ 4 - 2 * Yb us * deriv Yb us := by
  have hus_mem : us ∈ Icc 0 T := ⟨hus0, hus.le⟩
  have h0 : 4 * us - Yb us ^ 2 = 0 := by rw [hg us hus_mem]; simp
  refine ⟨by linarith, ?_⟩
  have hder : HasDerivAt (fun u => 4 * u - Yb u ^ 2) (4 - 2 * Yb us * deriv Yb us) us := by
    have h1 := ((hasDerivAt_id us).const_mul 4).sub (hd.hasDerivAt.pow 2)
    refine h1.congr_deriv ?_
    simp
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hder).mono_left (nhdsGT_le_nhdsNE us)
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT hus] with u hu
  have hu' : u ∈ Icc 0 T := ⟨by linarith [hu.1], hu.2.le⟩
  have hne : u - us ≠ 0 := (sub_pos.mpr hu.1).ne'
  have hnum : 4 * u - Yb u ^ 2 - (4 * us - Yb us ^ 2) = (u - us) * Hz u := by rw [← hg u hu', h0]; ring
  show cH ≤ slope (fun u => 4 * u - Yb u ^ 2) us u
  rw [slope_def_field, hnum, mul_div_cancel_left₀ _ hne]
  exact hHz u hu'

/-- `V`-symbol at the turning point: `Z² = 4u` gives `q = 0`, `a = 1`, `b = Z'`, `V = 1 - Z Z'/2`. -/
lemma weberV0sym_turn {Z Z' u : ℝ} (hZ : Z ^ 2 = 4 * u) :
    weberV0sym Z Z' u = 1 - Z * Z' / 2 := by
  have hq : weberQ0 Z u = 0 := by unfold weberQ0; rw [hZ]; ring
  unfold weberV0sym weberA0 weberB0 weberFlowA weberFlowB
  rw [hq]
  simp [weberF1_zero, weberF2_zero]

end Turn

/-! ### The identity `V₀² (4u - Y²) = T` -/

/-- Pointwise: if `P₀ Λ = Q` (Langer) then `(P₀ V)² (4u - Z²) = 4u P₀² - Q²` (`-4Ω²V₀² = T`). -/
lemma V0_sq_mul_of_langer {Z Z' u P0 Q : ℝ} (hP : P0 * weberLanger0 Z Z' u = Q) :
    (P0 * weberV0sym Z Z' u) ^ 2 * (4 * u - Z ^ 2) = 4 * u * P0 ^ 2 - Q ^ 2 := by
  have h := weberLanger0_sq_add Z Z' u
  rw [← hP]
  linear_combination P0 ^ 2 * h

section Bulk

variable {Par : Type*} [TopologicalSpace Par]

/-- **`V₀² (4u - Y²) = T(u; X) = 4E₀ - Q₀²`** on `[0, T]` for the bulk Weber coordinate (`eq:cha-V0`,
`-4 Ω² V₀² = T`, in the form with no division). -/
theorem bulkWeber_V0_sq_mul {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ T : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hT1 : c' ≤ T) (hT2 : T ≤ c + σ)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) {Yb : ℝ → ℝ}
    (hYb : ∀ u ∈ Icc 0 T, ContDiffAt ℝ 1 Yb u) (hEq : EqOn Yb (bulkWeberY F μ X) (Icc 0 T))
    {pp : ℝ → ℝ → ℝ} (hpp : ∀ u ∈ Icc 0 T, pp u 0 = Real.sqrt ((F.L - u) * F.G 0 μ u)) :
    ∀ u ∈ Icc 0 T, V0fun pp (weberPiM Yb) u ^ 2 * (4 * u - Yb u ^ 2) = Tfun F.L (F.G 0 μ) (F.B 0 μ) X u := by
  intro u hu
  have D := bulkWeber_langerData hK hhyp hreg hband hgeom hoverlap hT1 hT2 hμ hX hYb hEq
  have hL := D.langer u hu
  rw [weberPiP_add_weberPiM_zero] at hL
  rw [V0fun_weber, hpp u hu]
  have h1 := V0_sq_mul_of_langer hL
  rw [h1]
  unfold Tfun E0
  rw [show Real.sqrt ((F.L - u) * F.G 0 μ u) ^ 2 = (F.L - u) * F.G 0 μ u from D.sq_P0 hu]
  ring

/-- `f₁, f₂` are bounded on bounded sets. -/
lemma exists_weberF_bound (W : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ Icc (-W) W, |weberF1 w| ≤ B ∧ |weberF2 w| ≤ B := by
  obtain ⟨C1, hC1⟩ := (isCompact_Icc (a := -W) (b := W)).exists_bound_of_continuousOn (f := weberF1)
    weberF1_continuous.continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := -W) (b := W)).exists_bound_of_continuousOn (f := weberF2)
    weberF2_continuous.continuousOn
  refine ⟨max |C1| |C2|, le_max_of_le_left (abs_nonneg _), fun w hw => ⟨?_, ?_⟩⟩
  · exact (by simpa using hC1 w hw : |weberF1 w| ≤ C1).trans ((le_abs_self _).trans (le_max_left _ _))
  · exact (by simpa using hC2 w hw : |weberF2 w| ≤ C2).trans ((le_abs_self _).trans (le_max_right _ _))

/-- `G₀` is bounded above on the block. -/
lemma exists_G0_le {F : SymbolFamily Par} {K : Set Par} (hK : IsCompact K) (hreg : PrincipalReg F K 4) :
    ∃ Gm : ℝ, ∀ μ ∈ K, ∀ v ∈ Icc 0 F.L, F.G 0 μ v ≤ Gm := by
  have hc : ContinuousOn (fun p : Par × ℝ => F.G 0 p.1 p.2) (K ×ˢ Icc 0 F.L) := by
    have := hreg.1.2 0 (by norm_num)
    simpa [iteratedDerivWithin_zero] using this
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨C, fun μ hμ v hv => (le_abs_self _).trans (by simpa using hC (μ, v) ⟨hμ, hv⟩)⟩

/-- **`bulkWeber_V0` (`eq:cha-V0weber`): uniform two-sided bounds for `V₀`.**  For a bulk block there are
`0 < vlo ≤ vhi` such that for every `T ∈ [c', c + σ]`, `(μ, X) ∈ K × [Jlo, Jhi]`, every `C¹` function `Yb` agreeing
with the matched coordinate `bulkWeberY F μ X` on `[0, T]`, and every `pp` with `pp u 0 = P₀(u) = √((L - u) G₀(u))`
on `[0, T]`: `vlo ≤ V₀(u) ≤ vhi` on `[0, T]`, where `V₀ = V0fun pp (weberPiM Yb)` is `P₀ Π₋(u,0)₁₂`.
In particular `V₀ > 0` everywhere, **including at the turning point** (there `V₀ = P₀(1 - Y Y'/2) ≥ P₀ c_H/4`:
`4 - 2 Y Y'(u_-)` is the limit of `H_Z`), and `g₀ = √(c₀/V₀)` is bounded above and below.
Proof of the lower bound: `V₀² (4u - Y²) = T` (`bulkWeber_V0_sq_mul`), `|T| ≥ d |u - u_-|` (`bulk_T_slope_lb`) and
`|4u - Y²| ≤ (4 + 2 C_Y M_Y)|u - u_-|` (mean value theorem), away from `u_-`; the sign by the intermediate value
theorem. -/
theorem bulkWeber_V0 {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X) :
    ∃ vlo vhi : ℝ, 0 < vlo ∧ vlo ≤ vhi ∧ ∀ {T : ℝ}, c' ≤ T → T ≤ c + σ → ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi,
      ∀ Yb : ℝ → ℝ, (∀ u ∈ Icc 0 T, ContDiffAt ℝ 1 Yb u) → EqOn Yb (bulkWeberY F μ X) (Icc 0 T) →
      ∀ pp : ℝ → ℝ → ℝ, (∀ u ∈ Icc 0 T, pp u 0 = Real.sqrt ((F.L - u) * F.G 0 μ u)) →
      ∀ u ∈ Icc 0 T, vlo ≤ V0fun pp (weberPiM Yb) u ∧ V0fun pp (weberPiM Yb) u ≤ vhi := by
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have ⟨g, hhypK⟩ := hhyp
  by_cases hne : ∃ μ ∈ K, ∃ X, X ∈ Icc Jlo Jhi
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun _ _ μ hμ X hX => absurd ⟨μ, hμ, X, hX⟩ hne⟩
  obtain ⟨μ0, hμ0, X0, hX0⟩ := hne
  have hctop : 0 < c + σ := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hLc : 0 < F.L - (c + σ) := by linarith [hgeom.2.2.2]
  obtain ⟨cH, CY, M_Y, hcH, hMY0, hturn, hHz, -, -, hYbd, -, hcd3, hbd⟩ :=
    exists_bulk_weber_coord hK ⟨g, hhypK⟩ hreg hband hgeom hoverlap
  obtain ⟨d, hd, hslope⟩ := bulk_T_slope_lb hK ⟨g, hhypK⟩ hreg hband hgeom hoverlap
  obtain ⟨Gm, hGm⟩ := exists_G0_le hK hreg
  have hg : 0 < g := (hhypK μ0 hμ0).gstar_pos
  have hCY0 : 0 ≤ CY := (abs_nonneg _).trans (hYbd μ0 hμ0 X0 hX0 0 ⟨le_rfl, hctop.le⟩)
  have hGm0 : g ≤ Gm := (hhypK μ0 hμ0).G0_lb 0 ⟨le_rfl, F.L_pos.le⟩ |>.trans (hGm μ0 hμ0 0 ⟨le_rfl, F.L_pos.le⟩)
  -- constants
  set Gp : ℝ := 4 + 2 * CY * M_Y with hGp
  have hGp0 : 0 < Gp := by positivity
  set pmin : ℝ := Real.sqrt ((F.L - (c + σ)) * g) with hpmin
  have hpmin0 : 0 < pmin := Real.sqrt_pos.mpr (mul_pos hLc hg)
  set pmax : ℝ := Real.sqrt (F.L * Gm) with hpmax
  set W : ℝ := (CY ^ 2 / 4 + (c + σ)) * M_Y ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  obtain ⟨B, hB0, hB⟩ := exists_weberF_bound W
  set vlo : ℝ := min (Real.sqrt (d / Gp)) (pmin * cH / 4) with hvlo
  have hvlo0 : 0 < vlo := lt_min (Real.sqrt_pos.mpr (div_pos hd hGp0)) (by positivity)
  set vhi : ℝ := max (pmax * (B + CY * (M_Y * B) / 2)) vlo with hvhi
  refine ⟨vlo, vhi, hvlo0, le_max_right _ _, ?_⟩
  intro T hT1 hT2 μ hμ X hX Yb hYb hEq pp hpp
  have hT0 : 0 < T := by linarith [hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
  have hov := hoverlap μ hμ X hX
  have hus_lt : F.uMinus μ X < T := by linarith [hp.2.1, hgeom.1, hgeom.2.1, hgeom.2.2.1]
  have hus_mem : F.uMinus μ X ∈ Icc 0 T := ⟨hp.1, hus_lt.le⟩
  have hsubT : Icc 0 T ⊆ Icc 0 (c + σ) := Icc_subset_Icc le_rfl hT2
  have hsubL : Icc 0 T ⊆ Icc 0 F.L := fun u hu => ⟨hu.1, by linarith [hu.2, hgeom.2.2.2]⟩
  have hdiff : ∀ u ∈ Icc 0 T, DifferentiableAt ℝ Yb u := fun u hu => (hYb u hu).differentiableAt (by norm_num)
  have hYle : ∀ u ∈ Icc 0 T, |Yb u| ≤ CY := fun u hu => by
    rw [hEq hu]; exact hYbd μ hμ X hX u (hsubT hu)
  -- derivative bound
  have hY'le : ∀ u ∈ Icc 0 T, |deriv Yb u| ≤ M_Y := by
    intro u hu
    have h1 : HasDerivWithinAt Yb (deriv Yb u) (Icc 0 T) u := (hdiff u hu).hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt (bulkWeberY F μ X) (deriv Yb u) (Icc 0 T) u := h1.congr hEq.symm (hEq hu).symm
    have h3 : HasDerivWithinAt (bulkWeberY F μ X) (derivWithin (bulkWeberY F μ X) (Icc 0 (c + σ)) u)
        (Icc 0 T) u :=
      ((((hcd3 μ hμ X hX).differentiableOn (by norm_num)) u (hsubT hu)).hasDerivWithinAt).mono hsubT
    have h4 := (uniqueDiffOn_Icc hT0 u hu).eq_deriv _ h2 h3
    rw [h4]
    have := hbd μ hμ X hX 1 (by simp) u (hsubT hu)
    rwa [iteratedDerivWithin_one] at this
  -- turning point factor
  have hgb : ∀ u ∈ Icc 0 T, 4 * u - Yb u ^ 2 = (u - F.uMinus μ X) * bulkWeberHz F μ X u := fun u hu => by
    rw [hEq hu]; exact hturn μ hμ X hX u (hsubT hu)
  have hHzl : ∀ u ∈ Icc 0 T, cH ≤ bulkWeberHz F μ X u := fun u hu => hHz μ hμ X hX u (hsubT hu)
  obtain ⟨hZ2, hslope_ge⟩ := turn_slope_ge hp.1 hus_lt hgb hHzl (hdiff _ hus_mem)
  -- `P₀` bounds
  have hP0pos : ∀ u ∈ Icc 0 T, 0 < Real.sqrt ((F.L - u) * F.G 0 μ u) := fun u hu =>
    Real.sqrt_pos.mpr (mul_pos (by linarith [hu.2, hgeom.2.2.2, hT2])
      (lt_of_lt_of_le hg ((hhypK μ hμ).G0_lb u (hsubL hu))))
  have hP0lo : ∀ u ∈ Icc 0 T, pmin ≤ Real.sqrt ((F.L - u) * F.G 0 μ u) := fun u hu => by
    refine Real.sqrt_le_sqrt (mul_le_mul (by linarith [hu.2, hT2]) ((hhypK μ hμ).G0_lb u (hsubL hu)) hg.le
      (by linarith [hu.2, hgeom.2.2.2, hT2]))
  have hP0hi : ∀ u ∈ Icc 0 T, Real.sqrt ((F.L - u) * F.G 0 μ u) ≤ pmax := fun u hu => by
    refine Real.sqrt_le_sqrt (mul_le_mul (by linarith [hu.1]) (hGm μ hμ u (hsubL hu)) (hg.le.trans ((hhypK μ hμ).G0_lb u (hsubL hu))) F.L_pos.le)
  -- the value of `V₀`
  set V : ℝ → ℝ := V0fun pp (weberPiM Yb) with hVdef
  have hV : ∀ u ∈ Icc 0 T, V u = Real.sqrt ((F.L - u) * F.G 0 μ u) * weberV0sym (Yb u) (deriv Yb u) u :=
    fun u hu => by rw [hVdef, V0fun_weber, hpp u hu]
  have hsq := bulkWeber_V0_sq_mul hK ⟨g, hhypK⟩ hreg hband hgeom hoverlap hT1 hT2 hμ hX hYb hEq hpp
  -- at the turning point
  have hVs_us : cH / 4 ≤ weberV0sym (Yb (F.uMinus μ X)) (deriv Yb (F.uMinus μ X)) (F.uMinus μ X) := by
    rw [weberV0sym_turn hZ2]; linarith
  have hVus : pmin * cH / 4 ≤ V (F.uMinus μ X) := by
    rw [hV _ hus_mem]
    calc pmin * cH / 4 = pmin * (cH / 4) := by ring
      _ ≤ _ := mul_le_mul (hP0lo _ hus_mem) hVs_us (by positivity) (hP0pos _ hus_mem).le
  have hVus0 : 0 < V (F.uMinus μ X) := lt_of_lt_of_le (by positivity) hVus
  -- `V₀ ≠ 0` away from the turn
  have hne0 : ∀ u ∈ Icc 0 T, V u ≠ 0 := by
    intro u hu h0
    rcases eq_or_ne u (F.uMinus μ X) with rfl | hne
    · exact hVus0.ne' h0
    · have hTne : Tfun F.L (F.G 0 μ) (F.B 0 μ) X u ≠ 0 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hp.2.2.2.1 u ⟨hu.1, hlt⟩).ne
        · exact (hp.2.2.2.2.1 u ⟨hgt, hu.2.trans hT2⟩).ne'
      apply hTne
      rw [← hsq u hu]; show V u ^ 2 * _ = _
      rw [h0]; ring
  -- continuity and sign
  have hVc : ContinuousOn V (Icc 0 T) := by
    have hP : ContinuousOn (fun u => Real.sqrt ((F.L - u) * F.G 0 μ u)) (Icc 0 T) :=
      ContinuousOn.sqrt ((continuousOn_const.sub continuousOn_id).mul ((hreg.1.1 μ hμ).continuousOn.mono hsubL))
    have hVs : ContinuousOn (fun u => weberV0sym (Yb u) (deriv Yb u) u) (Icc 0 T) := fun u hu =>
      (weberV0sym_contDiffAt (n := 0) (hYb u hu)).continuousAt.continuousWithinAt
    exact (hP.mul hVs).congr fun u hu => hV u hu
  have hpos : ∀ u ∈ Icc 0 T, 0 < V u := by
    intro u hu
    by_contra hle
    have hle := not_lt.mp hle
    have hsub : uIcc u (F.uMinus μ X) ⊆ Icc 0 T := uIcc_subset_Icc hu hus_mem
    have hivt := intermediate_value_uIcc (hVc.mono hsub)
    have h0 : (0 : ℝ) ∈ uIcc (V u) (V (F.uMinus μ X)) := mem_uIcc.mpr (Or.inl ⟨hle, hVus0.le⟩)
    obtain ⟨x, hx, hx0⟩ := hivt h0
    exact hne0 x (hsub hx) hx0
  -- mean value bound for `4u - Y²`
  have hgbd : ∀ u ∈ Icc 0 T, |4 * u - Yb u ^ 2| ≤ Gp * |u - F.uMinus μ X| := by
    intro u hu
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun v => 4 * v - Yb v ^ 2)
      (f' := fun v => 4 - 2 * Yb v * deriv Yb v) (s := Icc 0 T) (C := Gp) (x := F.uMinus μ X) (y := u)
      (fun v hv => by
        have h1 := (((hasDerivAt_id v).const_mul 4).sub ((hdiff v hv).hasDerivAt.pow 2)).hasDerivWithinAt
          (s := Icc 0 T)
        refine h1.congr_deriv ?_
        simp)
      (fun v hv => by
        rw [Real.norm_eq_abs]
        have h1 := hYle v hv
        have h2 := hY'le v hv
        calc |4 - 2 * Yb v * deriv Yb v| ≤ |4| + |2 * Yb v * deriv Yb v| := abs_sub _ _
          _ = 4 + 2 * (|Yb v| * |deriv Yb v|) := by rw [abs_mul, abs_mul]; norm_num; ring
          _ ≤ Gp := by rw [hGp]; nlinarith only [mul_le_mul h1 h2 (abs_nonneg _) hCY0])
      (convex_Icc 0 T) hus_mem hu
    have h0 : 4 * F.uMinus μ X - Yb (F.uMinus μ X) ^ 2 = 0 := by linarith
    simpa [h0, Real.norm_eq_abs] using hmv
  refine fun u hu => ⟨?_, ?_⟩
  · -- lower bound
    show vlo ≤ V u
    rcases eq_or_ne u (F.uMinus μ X) with rfl | hne
    · exact (min_le_right _ _).trans hVus
    · refine (min_le_left _ _).trans ?_
      have hVpos := hpos u hu
      have hdist : 0 < |u - F.uMinus μ X| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hT' := hslope μ hμ X hX u (hsubT hu)
      have hid := hsq u hu
      have h1 : V u ^ 2 * |4 * u - Yb u ^ 2| = |Tfun F.L (F.G 0 μ) (F.B 0 μ) X u| := by
        rw [← hid, abs_mul, abs_of_nonneg (sq_nonneg (V u))]
      have h2 : d * |u - F.uMinus μ X| ≤ V u ^ 2 * (Gp * |u - F.uMinus μ X|) := by
        calc d * |u - F.uMinus μ X| ≤ |Tfun F.L (F.G 0 μ) (F.B 0 μ) X u| := hT'
          _ = V u ^ 2 * |4 * u - Yb u ^ 2| := h1.symm
          _ ≤ V u ^ 2 * (Gp * |u - F.uMinus μ X|) := mul_le_mul_of_nonneg_left (hgbd u hu) (sq_nonneg _)
      have h3 : d / Gp ≤ V u ^ 2 := by
        rw [div_le_iff₀ hGp0]
        by_contra hlt
        have hlt' := mul_lt_mul_of_pos_right (not_le.mp hlt) hdist
        nlinarith only [h2, hlt']
      exact Real.sqrt_le_iff.mpr ⟨hVpos.le, h3⟩
  · -- upper bound
    show V u ≤ vhi
    refine le_trans ?_ (le_max_left _ _)
    rw [hV u hu]
    set Z := Yb u
    set Z' := deriv Yb u
    have hZ : |Z| ≤ CY := hYle u hu
    have hZ' : |Z'| ≤ M_Y := hY'le u hu
    have hq : |weberQ0 Z u| ≤ CY ^ 2 / 4 + (c + σ) := by
      unfold weberQ0
      have h1 : Z ^ 2 ≤ CY ^ 2 := by nlinarith only [hZ, abs_nonneg Z, sq_abs Z]
      have h2 : u ≤ c + σ := hu.2.trans hT2
      rw [abs_le]
      constructor <;> nlinarith only [h1, h2, hu.1, sq_nonneg Z, sq_nonneg CY]
    have hw : weberQ0 Z u * Z' ^ 2 ∈ Icc (-W) W := by
      have h1 : |weberQ0 Z u * Z' ^ 2| ≤ W := by
        rw [abs_mul, abs_pow, hW]
        exact mul_le_mul hq (pow_le_pow_left₀ (abs_nonneg _) hZ' 2) (by positivity) (by positivity)
      exact abs_le.mp h1 |> fun h => ⟨h.1, h.2⟩
    obtain ⟨hB1, hB2⟩ := hB _ hw
    have ha : |weberA0 Z Z' u| ≤ B := hB1
    have hb : |weberB0 Z Z' u| ≤ M_Y * B := by
      unfold weberB0 weberFlowB
      rw [abs_mul]
      exact mul_le_mul hZ' hB2 (abs_nonneg _) hMY0
    have hVs : |weberV0sym Z Z' u| ≤ B + CY * (M_Y * B) / 2 := by
      unfold weberV0sym
      calc |weberA0 Z Z' u - Z * weberB0 Z Z' u / 2| ≤ |weberA0 Z Z' u| + |Z * weberB0 Z Z' u / 2| := abs_sub _ _
        _ ≤ B + CY * (M_Y * B) / 2 := by
          rw [abs_div, abs_mul]
          have := mul_le_mul hZ hb (abs_nonneg _) hCY0
          norm_num
          linarith only [ha, this]
    calc Real.sqrt ((F.L - u) * F.G 0 μ u) * weberV0sym Z Z' u
        ≤ |Real.sqrt ((F.L - u) * F.G 0 μ u) * weberV0sym Z Z' u| := le_abs_self _
      _ = Real.sqrt ((F.L - u) * F.G 0 μ u) * |weberV0sym Z Z' u| := by
          rw [abs_mul, abs_of_pos (hP0pos u hu)]
      _ ≤ pmax * (B + CY * (M_Y * B) / 2) :=
          mul_le_mul (hP0hi u hu) hVs (abs_nonneg _) (Real.sqrt_nonneg _)

/-- **`V₀ = √(Δ₀/(4u - Y²))`** away from the turning point (`eq:cha-V0weber`), `Δ₀ = T = 4E₀ - Q₀²`. -/
theorem bulkWeber_V0_eq_sqrt {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ T : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    (hT1 : c' ≤ T) (hT2 : T ≤ c + σ)
    {μ : Par} (hμ : μ ∈ K) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) {Yb : ℝ → ℝ}
    (hYb : ∀ u ∈ Icc 0 T, ContDiffAt ℝ 1 Yb u) (hEq : EqOn Yb (bulkWeberY F μ X) (Icc 0 T))
    {pp : ℝ → ℝ → ℝ} (hpp : ∀ u ∈ Icc 0 T, pp u 0 = Real.sqrt ((F.L - u) * F.G 0 μ u)) :
    ∀ u ∈ Icc 0 T, u ≠ F.uMinus μ X → V0fun pp (weberPiM Yb) u =
      Real.sqrt (Tfun F.L (F.G 0 μ) (F.B 0 μ) X u / (4 * u - Yb u ^ 2)) := by
  intro u hu hne
  have hreg2 : PrincipalReg F K 2 := principalReg_four_to_two hreg
  have hp := bulk_uMinus_props hhyp hreg2 hband hgeom hoverlap hμ hX
  obtain ⟨vlo, vhi, hvlo, -, hb⟩ := bulkWeber_V0 hK hhyp hreg hband hgeom hoverlap
  have hVpos : 0 < V0fun pp (weberPiM Yb) u := lt_of_lt_of_le hvlo (hb hT1 hT2 μ hμ X hX Yb hYb hEq pp hpp u hu).1
  have hsq := bulkWeber_V0_sq_mul hK hhyp hreg hband hgeom hoverlap hT1 hT2 hμ hX hYb hEq hpp u hu
  have hTne : Tfun F.L (F.G 0 μ) (F.B 0 μ) X u ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hp.2.2.2.1 u ⟨hu.1, hlt⟩).ne
    · exact (hp.2.2.2.2.1 u ⟨hgt, hu.2.trans hT2⟩).ne'
  have hden : 4 * u - Yb u ^ 2 ≠ 0 := by
    intro h0; apply hTne; rw [← hsq, h0, mul_zero]
  have : Tfun F.L (F.G 0 μ) (F.B 0 μ) X u / (4 * u - Yb u ^ 2) = V0fun pp (weberPiM Yb) u ^ 2 := by
    rw [← hsq]; field_simp
  rw [this, Real.sqrt_sq hVpos.le]

/-- **Bounds for `g₀ = √(c₀/V₀)`** (`thm:eng-corr`, `LocalCorrectors.c0_sign`, `g0_pos`): for every `c₀ > 0` there are
`0 < m0 ≤ M0` with `c₀/V₀ > 0` and `m0 ≤ √(c₀/V₀) ≤ M0` on `[0, T]`, uniformly as in `bulkWeber_V0`. -/
theorem bulkWeber_g0_bounds {F : SymbolFamily Par} {K : Set Par} {Jlo Jhi c' c σ : ℝ}
    (hK : IsCompact K) (hhyp : HypOn F K) (hreg : PrincipalReg F K 4)
    (hband : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.bandLo μ < X ∧ X < F.bandHi μ)
    (hgeom : 0 < c' ∧ c' < c ∧ 0 < σ ∧ c + σ < F.L)
    (hoverlap : ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi, F.uMinus μ X + σ ≤ c' ∧ c + σ < F.uPlus μ X)
    {c0 : ℝ} (hc0 : 0 < c0) :
    ∃ m0 M0 : ℝ, 0 < m0 ∧ m0 ≤ M0 ∧ ∀ {T : ℝ}, c' ≤ T → T ≤ c + σ → ∀ μ ∈ K, ∀ X ∈ Icc Jlo Jhi,
      ∀ Yb : ℝ → ℝ, (∀ u ∈ Icc 0 T, ContDiffAt ℝ 1 Yb u) → EqOn Yb (bulkWeberY F μ X) (Icc 0 T) →
      ∀ pp : ℝ → ℝ → ℝ, (∀ u ∈ Icc 0 T, pp u 0 = Real.sqrt ((F.L - u) * F.G 0 μ u)) →
      ∀ u ∈ Icc 0 T, 0 < c0 / V0fun pp (weberPiM Yb) u ∧
        m0 ≤ Real.sqrt (c0 / V0fun pp (weberPiM Yb) u) ∧ Real.sqrt (c0 / V0fun pp (weberPiM Yb) u) ≤ M0 := by
  obtain ⟨vlo, vhi, hvlo, hvv, hb⟩ := bulkWeber_V0 hK hhyp hreg hband hgeom hoverlap
  have hvhi : 0 < vhi := lt_of_lt_of_le hvlo hvv
  refine ⟨Real.sqrt (c0 / vhi), Real.sqrt (c0 / vlo), Real.sqrt_pos.mpr (div_pos hc0 hvhi),
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hc0.le hvlo hvv), fun hT1 hT2 μ hμ X hX Yb hYb hEq pp hpp u hu => ?_⟩
  obtain ⟨h1, h2⟩ := hb hT1 hT2 μ hμ X hX Yb hYb hEq pp hpp u hu
  have hVpos : 0 < V0fun pp (weberPiM Yb) u := lt_of_lt_of_le hvlo h1
  refine ⟨div_pos hc0 hVpos, Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hc0.le hVpos h2),
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hc0.le hvlo h1)⟩

end Bulk

/-! ### Regularity: `BSmoothOn` of `V₀`, `M₀`, the Langer symbol and `g₀` -/

section Smooth

/-- `C^N` at every point of a compact set gives `BSmoothOn I N`. -/
lemma bsmoothOn_of_contDiffAt : ∀ {N : ℕ} {I : Set ℝ} {g : ℝ → ℝ}, IsCompact I →
    (∀ x ∈ I, ContDiffAt ℝ (N : WithTop ℕ∞) g x) → BSmoothOn I N g
  | 0, I, g, hI, h => by
      obtain ⟨C, hC⟩ := hI.exists_bound_of_continuousOn (f := g)
        (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      exact ⟨C, fun x hx => by simpa using hC x hx⟩
  | N + 1, I, g, hI, h => by
      have h0 : BSmoothOn I 0 g := bsmoothOn_of_contDiffAt hI
        (fun x hx => (h x hx).of_le (by exact_mod_cast Nat.zero_le (N + 1)))
      refine ⟨h0, fun x hx => ((h x hx).differentiableAt (by simp)), ?_⟩
      exact bsmoothOn_of_contDiffAt hI fun x hx =>
        (h x hx).derivWithin (m := (N : WithTop ℕ∞)) (by exact_mod_cast le_rfl)

variable {Y : ℝ → ℝ} {pp : ℝ → ℝ → ℝ} {I : Set ℝ}

/-- `LocalCorrSetting.M0_smooth` (`K = 0`): `BSmoothOn I 2 (M0fun pp (weberPiM Y))` from `Y ∈ C³`, `P₀ ∈ C²`. -/
theorem weber_M0_bsmoothOn (hI : IsCompact I) (hY : ∀ u ∈ I, ContDiffAt ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) Y u)
    (hP : ∀ u ∈ I, ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (fun v => pp v 0) u) :
    BSmoothOn I 2 (M0fun pp (weberPiM Y)) :=
  bsmoothOn_of_contDiffAt hI fun u hu => M0fun_contDiffAt (hY u hu) (hP u hu)

/-- `BSmoothOn I 3` of the model symbol `qq₀ = P₀ · (Π₊₁₁ + Π₋₁₁)(·, 0)` (the Langer-compatible `𝒬₀`), from `Y ∈ C⁴`,
`P₀ ∈ C³`; by `bulkWeber_langer` it equals `X - B₀` on `[0, T]`. -/
theorem weber_qq0_bsmoothOn (hI : IsCompact I) (hY : ∀ u ∈ I, ContDiffAt ℝ ((3 + 1 : ℕ) : WithTop ℕ∞) Y u)
    (hP : ∀ u ∈ I, ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (fun v => pp v 0) u) :
    BSmoothOn I 3 (fun u => pp u 0 * (weberPiP Y u 0 0 0 + weberPiM Y u 0 0 0)) := by
  refine bsmoothOn_of_contDiffAt hI fun u hu => ?_
  have : (fun u => pp u 0 * (weberPiP Y u 0 0 0 + weberPiM Y u 0 0 0)) =
      fun u => pp u 0 * weberLanger0 (Y u) (deriv Y u) u := funext fun v => by
    rw [weberPiP_add_weberPiM_zero]
  rw [this]
  exact (hP u hu).mul (weberLanger0_contDiffAt (hY u hu))

/-- **`BSmoothOn I 3` of `g₀ = √(c₀/V₀)`** (`LocalCorrectors.g_reg 0` for `K = 0`): from `Y ∈ C⁴`, `P₀ ∈ C³` and
`V₀ > 0` on the compact set `I`.  `V₀` and `g₀` lose exactly one derivative of `Y` (the entire functions `f₁, f₂`). -/
theorem weber_g0_bsmoothOn (hI : IsCompact I) (c0 : ℝ)
    (hY : ∀ u ∈ I, ContDiffAt ℝ ((3 + 1 : ℕ) : WithTop ℕ∞) Y u)
    (hP : ∀ u ∈ I, ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (fun v => pp v 0) u)
    (hV : ∀ u ∈ I, 0 < c0 / V0fun pp (weberPiM Y) u) :
    BSmoothOn I 3 (fun u => Real.sqrt (c0 / V0fun pp (weberPiM Y) u)) := by
  refine bsmoothOn_of_contDiffAt hI fun u hu => ?_
  have hV0 : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (V0fun pp (weberPiM Y)) u := V0fun_contDiffAt (hY u hu) (hP u hu)
  have hne : V0fun pp (weberPiM Y) u ≠ 0 := fun h0 => by
    have := hV u hu; rw [h0, div_zero] at this; exact lt_irrefl _ this
  have hdiv : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (fun v => c0 / V0fun pp (weberPiM Y) v) u :=
    contDiffAt_const.div hV0 hne
  exact hdiv.sqrt (hV u hu).ne'

end Smooth


/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulkWeber_V0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulkWeber_V0

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulkWeber_V0_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulkWeber_V0_sq_mul

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulkWeber_V0_eq_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulkWeber_V0_eq_sqrt

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.bulkWeber_g0_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bulkWeber_g0_bounds

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weber_M0_bsmoothOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weber_M0_bsmoothOn

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weber_qq0_bsmoothOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weber_qq0_bsmoothOn

/-- info: 'FormalResearch.JacobiEigenvectors.Charts.weber_g0_bsmoothOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weber_g0_bsmoothOn

end FormalResearch.JacobiEigenvectors.Charts
