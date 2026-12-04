module

public import FormalResearch.ModularBootstrap.FiveTerm.UpperE8C5Height
public import FormalResearch.ModularBootstrap.FiveTerm.UpperE6Weight

/-!
# FIVE-U package E8, part 63: the mid-band weight `V = (η · (χ^sh)')²` is a global `WeightHyp` function (step C5.2d)

`vMid_weightHyp`: for the cutoff parameters `P_0` (`ν_0` small) there are `a_0`, `C_0` and `c_1`, `C_0` depending on `P_0` only (not on `C_I`, `C_buf`, `n_0`),
such that for `c ≥ c_1` and every `P : UpperParams` over `P_0` there is a global `WeightHyp V V₁ V₂ C_0` function with
`V k = (η_k · (χ^sh)'(k))² = (eta P c k · xj1 P_0 c k)²` for every integer `max(n_0, 2a_0 - 1) < k ≤ N_split`.
Proof: `midH_coshm1` (`WOn (3N)`) → `LogRegOn` of its logarithm (`logRegOn_log`) → global `LogReg` equal on `[1, 3N/2] ⊇ [1, N]` (`logRegOn_extend`)
→ `arcosh` (`LogReg.arcosh`) → `+ log xj1` (`xj_bounds`) → `exp` (`exp_weight`), as in `UpperE6.weightHyp_wSharp`.  Class: proved.
-/

@[expose] public section

open Set
open scoped Real

namespace FormalResearch.ModularBootstrap.FiveTerm.UpperE8

open UpperDesign UpperE1 UpperE6

theorem vMidOf_weightHyp (D : OuterStrip.UpperDatum) :
    ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ νs → ∃ C0 c1 : ℝ, 0 ≤ C0 ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ V V1 V2 : ℝ → ℝ, WeightHyp V V1 V2 C0 ∧
      ∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → (k : ℝ) ≤ (Nsplit P0 c : ℝ) →
        V (k : ℝ) = (OuterStrip.etaOf D P c k * xj1Of D.toOuterStripDatum P0 c (k : ℝ)) ^ 2 := by
  obtain ⟨a0, ha0, νm, hνm, hm⟩ := midHOf_coshm1 D
  obtain ⟨Kx, hKx, hext⟩ := logRegOn_extend
  have hk := kTip_pos
  refine ⟨a0, ha0, min νm (kTip / 10), lt_min hνm (by positivity), fun P0 hν => ?_⟩
  have hν1 : P0.ν0 ≤ νm := hν.trans (min_le_left _ _)
  have hν10 : P0.ν0 ≤ kTip / 10 := hν.trans (min_le_right _ _)
  have hν0 := P0.ν0_pos
  obtain ⟨K, c1m, hK, hc1m, hcc⟩ := hm P0 hν1
  obtain ⟨Cj, c1b, hCj, hc1b, hb⟩ := xj_boundsOf D.toOuterStripDatum P0 hν10
  set Ku : ℝ := Kx * ((K + K ^ 2) + 1) with hKu
  set Ka : ℝ := Ku ^ 2 / 4 + Ku / 2 with hKa
  set Cl : ℝ := Cj + Cj ^ 2 with hCl
  set Ct : ℝ := |(2 : ℝ)| * (Ka + Cl) with hCt
  have hKu0 : 0 ≤ Ku := by positivity
  refine ⟨Ct + Ct ^ 2, max (max c1m c1b) (2 / P0.ν0), by positivity,
    le_trans hc1m ((le_max_left _ _).trans (le_max_left _ _)), fun c hc P hP => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcm, hcb⟩, hcN⟩ := hc
  obtain ⟨W, hW, hWk⟩ := hcc c hcm P hP
  obtain ⟨W1, W2, hW⟩ := hW
  have hN := (nsplit_ge P0 hcN).1
  have hlog := logRegOn_log (A := 3 * (Nsplit P0 c : ℝ)) hW.c0 hW.d0 hW.d1 hW.pos hW.b1 hW.b2
  obtain ⟨v, v1, v2, hv, hveq⟩ := hext (3 * (Nsplit P0 c : ℝ)) _ _ _ _ (by linarith only [hN]) hlog
  have hLx := logReg_log (f := xj1Of D.toOuterStripDatum P0 c) (f1 := xj2Of D.toOuterStripDatum P0 c)
    (f2 := xj3Of D.toOuterStripDatum P0 c) (C := Cj)
    (fun a ha => ((hb c hcb).1 a ha).1) (fun a ha => ((hb c hcb).1 a ha).2)
    (fun a ha => ((hb c hcb).2 a ha).1) (fun a ha => ((hb c hcb).2 a ha).2.1) (fun a ha => ((hb c hcb).2 a ha).2.2)
  have hLL := (((hv.arcosh).add hLx).const_mul 2).sub_const (2 * Real.log (2 * π))
  have hw := hLL.exp_weight
  refine ⟨_, _, _, hw, fun k hk1 hk2 hkN => ?_⟩
  have hkN3 : (k : ℝ) ≤ 3 * (Nsplit P0 c : ℝ) / 2 := by linarith only [hkN, hN]
  have hk1' : (1 : ℝ) ≤ k := by linarith only [ha0, hk2]
  have hWpos := hW.pos (k : ℝ) hk1' (by linarith only [hkN, hN])
  have hWeq := hWk k hk1 hk2 hkN
  have hvk : v (k : ℝ) = Real.log (W (k : ℝ)) := hveq (k : ℝ) hk1' hkN3
  have hexp : Real.exp (v (k : ℝ)) = OuterStrip.coshm1Of D P c k := by
    rw [hvk, Real.exp_log hWpos, hWeq]
  have hcpos : 0 < OuterStrip.coshm1Of D P c k := by rw [← hWeq]; exact hWpos
  have hX0 := ((hb c hcb).2 (k : ℝ) hk1').1
  have ht0 : 0 < Real.arcosh (1 + OuterStrip.coshm1Of D P c k) := by
    rw [← hexp]; exact arcosh_pos' _
  have hlg : arcoshLog (v (k : ℝ)) = Real.log (Real.arcosh (1 + OuterStrip.coshm1Of D P c k)) := by
    unfold arcoshLog; rw [hexp]
  have hetaeq : OuterStrip.etaOf D P c k = Real.arcosh (1 + OuterStrip.coshm1Of D P c k) / (2 * π) := by
    unfold OuterStrip.etaOf etaOfCoshm1; rw [max_eq_left hcpos.le]
  show Real.exp (2 * (arcoshLog (v (k : ℝ)) + Real.log (xj1Of D.toOuterStripDatum P0 c (k : ℝ))) - 2 * Real.log (2 * π)) = _
  have e : 2 * (arcoshLog (v (k : ℝ)) + Real.log (xj1Of D.toOuterStripDatum P0 c (k : ℝ))) - 2 * Real.log (2 * π) =
      Real.log ((Real.arcosh (1 + OuterStrip.coshm1Of D P c k) / (2 * π) * xj1Of D.toOuterStripDatum P0 c (k : ℝ)) ^ 2) := by
    rw [hlg, Real.log_pow, Real.log_mul (by positivity) hX0.ne', Real.log_div ht0.ne' (by positivity)]
    push_cast
    ring
  rw [e, Real.exp_log (by positivity), hetaeq]

theorem vMid_weightHyp : ∃ a0 : ℝ, 1 ≤ a0 ∧ ∃ νs : ℝ, 0 < νs ∧ ∀ P0 : CutoffParams, P0.ν0 ≤ νs → ∃ C0 c1 : ℝ, 0 ≤ C0 ∧ 1 ≤ c1 ∧
    ∀ c : ℝ, c1 ≤ c → ∀ P : UpperParams, P.toCutoffParams = P0 → ∃ V V1 V2 : ℝ → ℝ, WeightHyp V V1 V2 C0 ∧
      ∀ k : ℕ, P.n0 < k → 2 * a0 ≤ (k : ℝ) → (k : ℝ) ≤ (Nsplit P0 c : ℝ) →
        V (k : ℝ) = (eta P c k * xj1 P0 c (k : ℝ)) ^ 2 := by
  obtain ⟨a0, ha0, νm, hνm, hm⟩ := midH_coshm1
  obtain ⟨Kx, hKx, hext⟩ := logRegOn_extend
  have hk := kTip_pos
  refine ⟨a0, ha0, min νm (kTip / 10), lt_min hνm (by positivity), fun P0 hν => ?_⟩
  have hν1 : P0.ν0 ≤ νm := hν.trans (min_le_left _ _)
  have hν10 : P0.ν0 ≤ kTip / 10 := hν.trans (min_le_right _ _)
  have hν0 := P0.ν0_pos
  obtain ⟨K, c1m, hK, hc1m, hcc⟩ := hm P0 hν1
  obtain ⟨Cj, c1b, hCj, hc1b, hb⟩ := xj_bounds P0 hν10
  set Ku : ℝ := Kx * ((K + K ^ 2) + 1) with hKu
  set Ka : ℝ := Ku ^ 2 / 4 + Ku / 2 with hKa
  set Cl : ℝ := Cj + Cj ^ 2 with hCl
  set Ct : ℝ := |(2 : ℝ)| * (Ka + Cl) with hCt
  have hKu0 : 0 ≤ Ku := by positivity
  refine ⟨Ct + Ct ^ 2, max (max c1m c1b) (2 / P0.ν0), by positivity,
    le_trans hc1m ((le_max_left _ _).trans (le_max_left _ _)), fun c hc P hP => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨⟨hcm, hcb⟩, hcN⟩ := hc
  obtain ⟨W, hW, hWk⟩ := hcc c hcm P hP
  obtain ⟨W1, W2, hW⟩ := hW
  have hN := (nsplit_ge P0 hcN).1
  have hlog := logRegOn_log (A := 3 * (Nsplit P0 c : ℝ)) hW.c0 hW.d0 hW.d1 hW.pos hW.b1 hW.b2
  obtain ⟨v, v1, v2, hv, hveq⟩ := hext (3 * (Nsplit P0 c : ℝ)) _ _ _ _ (by linarith only [hN]) hlog
  have hLx := logReg_log (f := xj1 P0 c) (f1 := xj2 P0 c) (f2 := xj3 P0 c) (C := Cj)
    (fun a ha => ((hb c hcb).1 a ha).1) (fun a ha => ((hb c hcb).1 a ha).2)
    (fun a ha => ((hb c hcb).2 a ha).1) (fun a ha => ((hb c hcb).2 a ha).2.1) (fun a ha => ((hb c hcb).2 a ha).2.2)
  have hLL := (((hv.arcosh).add hLx).const_mul 2).sub_const (2 * Real.log (2 * π))
  have hw := hLL.exp_weight
  refine ⟨_, _, _, hw, fun k hk1 hk2 hkN => ?_⟩
  have hkN3 : (k : ℝ) ≤ 3 * (Nsplit P0 c : ℝ) / 2 := by linarith only [hkN, hN]
  have hk1' : (1 : ℝ) ≤ k := by linarith only [ha0, hk2]
  have hWpos := hW.pos (k : ℝ) hk1' (by linarith only [hkN, hN])
  have hWeq := hWk k hk1 hk2 hkN
  have hvk : v (k : ℝ) = Real.log (W (k : ℝ)) := hveq (k : ℝ) hk1' hkN3
  have hexp : Real.exp (v (k : ℝ)) = coshm1 P c k := by
    rw [hvk, Real.exp_log hWpos, hWeq]
  have hcpos : 0 < coshm1 P c k := by rw [← hWeq]; exact hWpos
  have hX0 := ((hb c hcb).2 (k : ℝ) hk1').1
  have ht0 : 0 < Real.arcosh (1 + coshm1 P c k) := by
    rw [← hexp]; exact arcosh_pos' _
  have hlg : arcoshLog (v (k : ℝ)) = Real.log (Real.arcosh (1 + coshm1 P c k)) := by
    unfold arcoshLog; rw [hexp]
  have hetaeq : eta P c k = Real.arcosh (1 + coshm1 P c k) / (2 * π) := by
    unfold eta etaOfCoshm1; rw [max_eq_left hcpos.le]
  show Real.exp (2 * (arcoshLog (v (k : ℝ)) + Real.log (xj1 P0 c (k : ℝ))) - 2 * Real.log (2 * π)) = _
  have e : 2 * (arcoshLog (v (k : ℝ)) + Real.log (xj1 P0 c (k : ℝ))) - 2 * Real.log (2 * π) =
      Real.log ((Real.arcosh (1 + coshm1 P c k) / (2 * π) * xj1 P0 c (k : ℝ)) ^ 2) := by
    rw [hlg, Real.log_pow, Real.log_mul (by positivity) hX0.ne', Real.log_div ht0.ne' (by positivity)]
    push_cast
    ring
  rw [e, Real.exp_log (by positivity), hetaeq]

/-- info: 'FormalResearch.ModularBootstrap.FiveTerm.UpperE8.vMid_weightHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vMid_weightHyp

end FormalResearch.ModularBootstrap.FiveTerm.UpperE8
