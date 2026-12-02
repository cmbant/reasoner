module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperFinalA4
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA1Final
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA2
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Tail
public import FormalResearch.ModularBootstrap.FiveTerm.UpperEstimatesA5
public import FormalResearch.ModularBootstrap.FiveTerm.UpperA5FPFinal2

/-!
# FIVE-U final assembly, step 2: `UpperAssemblyGoalA5`

**Field map** (`UpperMainInputs srcVir Wslit Kedge Gout g1Vir gamma0`; `P` is the one common `UpperParams`):

| field | package | statement used |
|---|---|---|
| `Kδ = P.Kδ`, `h0 = h0Vir P`, `x1 = chi1 P_0`, `xs = xsplit P_0`, `Fc = FcVir` | construction | definitional |
| `c11_membership` | A3 | `UpperE6Tail.membership_final` (`UniformEst`) |
| `c11_first_site` (`Cτ := Cτ0`) | A2 | `UpperA2.c11_first_site_vir P_0` (constant depends on `P_0` only) |
| `c12_regionII` | A1 | `UpperA1.c12_regionII_vir` (`Cb ≤ P.Cbuf`) |
| `c13_regionI` (`C1`) | A4 | `UpperFinalA4.a4N` (`A4Concl` with `nmin ≤ n0s`; `P.n0 = n0s`, `Cb ≤ P.Cbuf`, `CIlow ≤ P.CI`) |
| `c14_vacuum` (`CV := C'`), `0 < Fc` | A5 | `UpperA5FPFinal2.c14_vacuum` (`UniformEstBuf`; `C'` chosen after `P`) |

**Common `P`** (`assembly_of_packages`).  Each package returns its own range `R_i` (`ν0max`, `Kmin`, `CIlin`, `n0min`) chosen
before `P_0`.  Fix `ν_0 := min(min ν0max_i, 1/2)` and `K_δ := max(1, max Kmin_i(ν_0))`; then `n_0^*`, `Cb_4`, `CIlow`, `C_1`
come from A4 with `nmin := max(n0min_i, 2)`, `Cb_1` from A1, `Cτ0` from A2; then `C_buf := max(1, Cb_1, Cb_4)`,
`C_I := max(1, CIlow, 2 C_buf + CIlin_i)` and `n_0 := n_0^*`; every `R_i.ok P` holds; then `C'` (the vacuum constant, which
may depend on `P`) from A5 and the `D`-thresholds from each package.  The only quantifier-order obstruction was that A4
fixed `n_0 = n_0^*` above its own `n0min` only (the `n0min` of A1/A3/A5 could exceed it); `A4ConclN` removes it.
Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperFinalAssembly

open UpperDesign FormalResearch.Special FormalResearch.ModularBootstrap.Mixtures

/-- The five package statements merge at one `P`. -/
theorem assembly_of_packages
    (hv : UniformEstBuf fun _ _ CV P c d => UpperA5Assemble.C14Vacuum CV P c d)
    (hm : UniformEst fun _ _ P c d => TestClass srcVir (c / 12) (upperTest srcVir (h0Vir P c d) c))
    (h1 : ∃ R : ParamRange, 0 < R.ν0max ∧ ∀ P0 : CutoffParams, R.ok0 P0 → ∃ Cb : ℝ, 1 ≤ Cb ∧
      ∀ P : UpperParams, P.toCutoffParams = P0 → R.ok P → Cb ≤ P.Cbuf →
        ∀ D : ℝ, 0 < D → ∃ cmin : ℝ, ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ,
          |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
            ∀ t : ℝ, c / 3 * xsplit P0 c ^ 2 ≤ t → 0 ≤ upperTest srcVir (h0Vir P c d) c t)
    (h2 : ∀ P : CutoffParams, ∃ Cτ0 : ℝ, 0 ≤ Cτ0 ∧ ∀ Cτ : ℝ, Cτ0 ≤ Cτ → ∀ D : ℝ, 0 < D → ∃ cmin : ℝ,
      ∀ c : ℝ, cmin ≤ c → ∀ d : ℝ, |d| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c →
        xiStar < chi1 P c d ∧
        |tauPhase (chi1 P c d) - ((|airyZero 1| + d) / betaTip * c ^ (-(2 / 3) : ℝ) -
            3 * (-g1Vir - (P.Kδ * c ^ (-1 : ℝ) * Real.log c) / 2) / (8 * √2) * c ^ (-1 : ℝ) -
            |airyZero 1| / betaTip * gamma0 * c ^ (-(5 / 3) : ℝ))| ≤ Cτ * c ^ (-2 : ℝ))
    (h4 : UpperFinalA4.A4ConclN) :
    UpperAssemblyConclusion := by
  obtain ⟨r0v, hr0v, Hv⟩ := hv
  obtain ⟨Rv, hRv, Hv'⟩ := Hv r0v hr0v le_rfl
  obtain ⟨r0m, hr0m, Hm⟩ := hm
  obtain ⟨Rm, hRm, Hm'⟩ := Hm r0m hr0m le_rfl
  obtain ⟨R1, hR1, H1⟩ := h1
  obtain ⟨R4, hR4, H4⟩ := h4
  -- the cutoffs
  set νmax : ℝ := min (min Rv.ν0max Rm.ν0max) (min R1.ν0max R4.ν0max) with hνmax
  have hνmax0 : 0 < νmax := lt_min (lt_min hRv hRm) (lt_min hR1 hR4)
  set ν0 : ℝ := min νmax (1 / 2) with hν0
  have hν0pos : 0 < ν0 := lt_min hνmax0 (by norm_num)
  have hν0lt : ν0 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set K0 : ℝ := max 1 (max (max (Rv.Kmin ν0) (Rm.Kmin ν0)) (max (R1.Kmin ν0) (R4.Kmin ν0))) with hK0
  have hK0pos : 0 < K0 := lt_of_lt_of_le one_pos (le_max_left _ _)
  let P0 : CutoffParams := ⟨ν0, K0, hν0pos, hν0lt, hK0pos⟩
  have hνle : ν0 ≤ νmax := min_le_left _ _
  have hKle : ∀ K : ℝ, K ≤ max (max (Rv.Kmin ν0) (Rm.Kmin ν0)) (max (R1.Kmin ν0) (R4.Kmin ν0)) → K ≤ K0 :=
    fun K hK => hK.trans (le_max_right _ _)
  have ok0v : Rv.ok0 P0 := ⟨hνle.trans ((min_le_left _ _).trans (min_le_left _ _)),
    hKle _ ((le_max_left _ _).trans (le_max_left _ _))⟩
  have ok0m : Rm.ok0 P0 := ⟨hνle.trans ((min_le_left _ _).trans (min_le_right _ _)),
    hKle _ ((le_max_right _ _).trans (le_max_left _ _))⟩
  have ok01 : R1.ok0 P0 := ⟨hνle.trans ((min_le_right _ _).trans (min_le_left _ _)),
    hKle _ ((le_max_left _ _).trans (le_max_right _ _))⟩
  have ok04 : R4.ok0 P0 := ⟨hνle.trans ((min_le_right _ _).trans (min_le_right _ _)),
    hKle _ ((le_max_right _ _).trans (le_max_right _ _))⟩
  -- data from the packages
  obtain ⟨Cv, hCv, Kv⟩ := Hv' P0 ok0v
  obtain ⟨Cm, hCm, Km⟩ := Hm' P0 ok0m
  obtain ⟨Cb1, hCb1, K1⟩ := H1 P0 ok01
  obtain ⟨Cτ0, hCτ0, K2⟩ := h2 P0
  obtain ⟨n0s, Cb4, CIlow, C1, hCb4, hC1, hnm, hn4, K4⟩ :=
    H4 P0 ok04 (max (max Rv.n0min Rm.n0min) (max R1.n0min 2))
  -- the buffers
  set Cbuf : ℝ := max 1 (max Cb1 Cb4) with hCbuf
  have hCbuf1 : 1 ≤ Cbuf := le_max_left _ _
  set CI : ℝ := max 1 (max CIlow (max (max (2 * Cbuf + Rv.CIlin) (2 * Cbuf + Rm.CIlin))
    (max (2 * Cbuf + R1.CIlin) (2 * Cbuf + R4.CIlin)))) with hCI
  have hCI1 : 1 ≤ CI := le_max_left _ _
  have hn0two : 2 ≤ n0s := ((le_max_right _ _).trans (le_max_right _ _)).trans hnm
  let P : UpperParams := ⟨P0, Cbuf, CI, n0s, hCbuf1, hCI1, hn0two⟩
  have hCIle : ∀ x : ℝ, x ≤ max (max (2 * Cbuf + Rv.CIlin) (2 * Cbuf + Rm.CIlin))
      (max (2 * Cbuf + R1.CIlin) (2 * Cbuf + R4.CIlin)) → x ≤ CI :=
    fun x hx => hx.trans ((le_max_right _ _).trans (le_max_right _ _))
  have okv : Rv.ok P := ⟨ok0v, hCIle _ ((le_max_left _ _).trans (le_max_left _ _)),
    ((le_max_left _ _).trans (le_max_left _ _)).trans hnm⟩
  have okm : Rm.ok P := ⟨ok0m, hCIle _ ((le_max_right _ _).trans (le_max_left _ _)),
    ((le_max_right _ _).trans (le_max_left _ _)).trans hnm⟩
  have ok1 : R1.ok P := ⟨ok01, hCIle _ ((le_max_left _ _).trans (le_max_right _ _)),
    ((le_max_left _ _).trans (le_max_right _ _)).trans hnm⟩
  have ok4 : R4.ok P := ⟨ok04, hCIle _ ((le_max_right _ _).trans (le_max_right _ _)), hn4⟩
  have hCb1P : Cb1 ≤ P.Cbuf := (le_max_left _ _).trans ((le_max_right _ _).trans (le_refl _))
  have hCb4P : Cb4 ≤ P.Cbuf := (le_max_right _ _).trans (le_max_right _ _)
  have hCIlowP : CIlow ≤ P.CI := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨CV, hCV0, KV⟩ := Kv P rfl okv
  refine ⟨P, ⟨P.Kδ, CV, C1, Cτ0, P.Kδ_pos, hCV0, hC1, hCτ0, h0Vir P, chi1 P0,
    fun c _ => xsplit P0 c, FcVir, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl⟩
  · intro D hD
    obtain ⟨c0, h⟩ := Km P rfl okm D hD
    exact ⟨c0, fun c hc d hd => h c hc d hd⟩
  · intro D hD
    exact K2 Cτ0 le_rfl D hD
  · intro D hD
    exact K1 P rfl ok1 hCb1P D hD
  · intro D hD
    exact K4 P rfl ok4 rfl hCb4P hCIlowP D hD
  · intro D hD
    obtain ⟨c0, h⟩ := KV D hD
    refine ⟨max c0 1, fun c hc => ?_⟩
    have hc0 : c0 ≤ c := (le_max_left _ _).trans hc
    have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
    have hlog : 0 ≤ Real.log c := Real.log_nonneg hc1
    have hd0 : |(0 : ℝ)| ≤ D * c ^ (-(4 / 3) : ℝ) * Real.log c := by
      rw [abs_zero]
      exact mul_nonneg (mul_nonneg hD.le (Real.rpow_nonneg (by linarith) _)) hlog
    refine ⟨(h c hc0 0 hd0).1, fun d hd => ?_⟩
    have h' := (h c hc0 d hd).2
    have e : CV * (c ^ (-(4 / 3) : ℝ) * Real.log c) = CV * c ^ (-(4 / 3) : ℝ) * Real.log c := by ring
    rw [e] at h'
    exact h'

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperFinalAssembly.assembly_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assembly_of_packages

/-- **The amended assembly goal** `UpperAssemblyGoalA5`: from the E-contracts (A5 uses `E1, E3, E4, E4b, E4bLobe, E4cAll, E5, E6, E7, E8,
E8vi, E9, E10, ETauReg, ECsubReg`; A1, A2, A3 are proved unconditionally; A4 uses `E7`). -/
theorem upperAssemblyGoalA5 : UpperDesign.UpperAssemblyGoalA5 :=
  fun _ _ h1 h3 h4 h4b h4bL _ h4cA h5 h6 h7 h8 h8vi h9 h10 hτ hcs =>
    assembly_of_packages
      (UpperA5FPFinal2.c14_vacuum h1 h3 h4 h4b h4bL h4cA h5 h6 h7 h8 h8vi h9 h10 hτ hcs)
      UpperDesign.membership_final UpperA1.c12_regionII_vir UpperA2.c11_first_site_vir (UpperFinalA4.a4N h7)

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperFinalAssembly.upperAssemblyGoalA5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperAssemblyGoalA5

end FormalResearch.ModularBootstrap.FiveTerm.UpperFinalAssembly
