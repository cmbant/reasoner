module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkLabelsPhase
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkLabelsAmpReal
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkPhasesKappa

/-!
# Paper J, Phase III P5b: the exact edge solution with the explicit amplitude, and the row regularity of the amplitude (`lem:smo-bulkphase` (1), G7)

Source: Paper J `app_thmA.tex`, `lem:smo-bulkphase` (1) and (2); `prop:tha-W` (1).

## Proved here (axiom-pinned)

* `bulk_row_margin`: on the overlap `[c', c]`, `(Y / (2 sqrt u))^2 <= 1 - delta` with `delta = sigma c_H / (4 c) > 0` (from `turn_eq`, `Hz_lb`, `overlap_in_well`): the margin `t^2 <= 1 - delta` of the amplitude.
* `bulk_AA_lb`: `AA(u_k, h) >= c_g / 2` on the rows, for `h` small (`corr_lead`).
* `exact_phase_row_amp`: `exact_phase_row` with the explicit amplitude: the exact edge solution seeded by `psi-hat_0` is `ampRow (AA(u_n)) n (t_n) [cos(Theta_L(u_n)/h - pi/4) + O(h)]` on every overlap row.
* `chart_amp_step`: **`rho(u_{n+1}) = rho(u_n)(1 + O(h))`** for adjacent overlap rows, from the named hypothesis `BulkAmpReg` and `ampRow_step`.

## Named hypothesis

`BulkAmpReg C` (below): the amplitude function `AA(u, h)` of the comparison corrector row and the Weber coordinate `Y(u; X)` move by `O(h)` between adjacent overlap rows.  This is the row regularity of the chart
(`lem:cha-weber-coord`, `prop:cha-halfrow`: smooth coordinate, `A^{[m]} = g_0 + O(h^2)` with `g_0` smooth); the cores do not state it (`corr_lead` has `g_0` existential, `Y_bound` is a `C^0` bound).  Its `Y` half is derived from the chart fields (`bulk_Y_step`, `BulkLabelsYLip.lean`) and its `AA` half is the `AA` row-step clause of `TheoremB.BulkRowReg` (`BulkAmpReg.of_rowReg`, `BulkLabelsOfCore.lean`).  It is the only
place where the labels proof uses more than the fields of `BulkWeberCore`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Finset Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts FormalResearch.JacobiEigenvectors.Engine
open DLMF.Confluent FormalResearch.Special

section Chart

variable {Par : Type*} [TopologicalSpace Par] {G : SymbolFamily Par} {P : Set Par} {Jlo Jhi : ℝ} {m : ℕ}

/-- **The row regularity of the bulk chart (named hypothesis, `lem:smo-bulkphase` (1), note G7).**  For adjacent overlap rows `n, n+1` of every `(mu, X, N)`:
`|AA(u_{n+1}, h) - AA(u_n, h)| <= LA h` (the leading corrector `A^{[m]} = g_0 + O(h^2)` with `g_0` Lipschitz) and `|Y(u_{n+1}; X) - Y(u_n; X)| <= LY h` (the Weber coordinate is Lipschitz in `u`).
This is the input of `ampRow_step`; it is not a field of `BulkWeberCore`. -/
def BulkAmpReg (C : BulkWeberChart G P Jlo Jhi m pcU pcV) : Prop :=
  ∃ LA LY : ℝ, ∀ μ ∈ P, ∀ X ∈ Icc Jlo Jhi, ∀ N : ℕ, C.N0 ≤ N → ∀ n : ℤ, 0 ≤ n → n + 1 ≤ (C.chain μ X N).NR →
    C.c' ≤ uNode (G.step N) n →
      |(C.chain μ X N).AA 1 (uNode (G.step N) (n + 1)) (G.step N) - (C.chain μ X N).AA 1 (uNode (G.step N) n) (G.step N)| ≤ LA * G.step N ∧
      |C.Y μ X (uNode (G.step N) (n + 1)) - C.Y μ X (uNode (G.step N) n)| ≤ LY * G.step N

variable {U V : ℝ → ℝ → ℝ}

/-- The margin of the Weber coordinate on the overlap: `(Y / (2 sqrt u))^2 <= 1 - delta`, `delta = sigma c_H / (4 c)`. -/
lemma bulk_row_margin (C : BulkWeberChart G P Jlo Jhi m U V) {μ : Par} (hμ : μ ∈ P) {X : ℝ} (hX : X ∈ Icc Jlo Jhi) {u : ℝ}
    (hu1 : C.c' ≤ u) (hu2 : u ≤ C.c) :
    (C.Y μ X u / (2 * Real.sqrt u)) ^ 2 ≤ 1 - C.σ * C.cH / (4 * C.c) := by
  obtain ⟨hc'0, hc'c, hσ, hcL, hcH, -⟩ := C.consts_pos
  have hupos : 0 < u := lt_of_lt_of_le hc'0 hu1
  have hc0 : 0 < C.c := lt_trans hc'0 hc'c
  have hmem : u ∈ Icc 0 (C.c + C.σ) := ⟨hupos.le, by linarith⟩
  have h1 := C.turn_eq μ hμ X hX u hmem
  have h2 := C.Hz_lb μ hμ X hX u hmem
  have h3 := (C.overlap_in_well μ hμ X hX).1
  have h4 : C.σ ≤ u - G.uMinus μ X := by linarith
  have h5 : C.σ * C.cH ≤ (u - G.uMinus μ X) * C.Hz μ X u :=
    mul_le_mul h4 h2 hcH.le (by linarith)
  have hY2 : C.Y μ X u ^ 2 ≤ 4 * u - C.σ * C.cH := by linarith
  have hsq : (C.Y μ X u / (2 * Real.sqrt u)) ^ 2 = C.Y μ X u ^ 2 / (4 * u) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hupos.le]; ring
  rw [hsq]
  have h6 : C.Y μ X u ^ 2 / (4 * u) ≤ (4 * u - C.σ * C.cH) / (4 * u) :=
    div_le_div_of_nonneg_right hY2 (by positivity)
  have h7 : (4 * u - C.σ * C.cH) / (4 * u) = 1 - C.σ * C.cH / (4 * u) := by field_simp
  have h8 : C.σ * C.cH / (4 * C.c) ≤ C.σ * C.cH / (4 * u) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith

/-- `AA(u_k, h) >= c_g / 2` on the rows, for `h` small (`corr_lead`). -/
lemma bulk_AA_lb (C : BulkWeberChart G P Jlo Jhi m U V) :
    ∃ a0 h0 : ℝ, 0 < a0 ∧ 0 < h0 ∧ ∀ μ ∈ P, ∀ X ∈ Icc Jlo Jhi, ∀ N : ℕ, C.N0 ≤ N → G.step N ≤ h0 →
      ∀ k ∈ Finset.Icc (0 : ℤ) (C.chain μ X N).NR, a0 ≤ (C.chain μ X N).AA 1 (uNode (G.step N) k) (G.step N) := by
  obtain ⟨cg, Cg, hcg, g0, hcorr⟩ := C.corr_lead
  refine ⟨cg / 2, min 1 (cg / (2 * (|Cg| + 1))), by positivity, lt_min one_pos (by positivity), ?_⟩
  intro μ hμ X hX N hN hst k hk
  obtain ⟨h1, h2, -⟩ := hcorr μ hμ X hX N hN k hk
  have hs0 : 0 < G.step N := FormalResearch.JB.stepSize_pos G.L_pos N
  have hs1 : G.step N ≤ 1 := hst.trans (min_le_left _ _)
  have hs2 : G.step N ≤ cg / (2 * (|Cg| + 1)) := hst.trans (min_le_right _ _)
  have h3 : Cg * G.step N ^ 2 ≤ cg / 2 := by
    have a1 : Cg * G.step N ^ 2 ≤ |Cg| * G.step N := by
      have : G.step N ^ 2 ≤ G.step N := by nlinarith only [hs0, hs1]
      calc Cg * G.step N ^ 2 ≤ |Cg| * G.step N ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ ≤ |Cg| * G.step N := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have a2 : |Cg| * G.step N ≤ |Cg| * (cg / (2 * (|Cg| + 1))) := mul_le_mul_of_nonneg_left hs2 (abs_nonneg _)
    have a3 : |Cg| * (cg / (2 * (|Cg| + 1))) ≤ cg / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [abs_nonneg Cg, hcg]
    linarith
  have := (abs_le.mp h2).1
  linarith

/-- **The exact edge solution on the overlap, with the explicit amplitude** (`exact_phase_row` for `pcU`): the amplitude is `ampRow (AA(u_n)) n (Y(u_n) / (2 sqrt u_n))`. -/
theorem exact_phase_row_amp {Gz : SymbolFamily (Par × ℝ)} {Pz : Set (Par × ℝ)} (C : BulkWeberChart Gz Pz Jlo Jhi m pcU pcV) (hm : 1 ≤ m)
    {cPC CPC : ℝ} (PC : ParabolicCylinderFacts pcU pcV cPC CPC) :
    ∃ E h0 : ℝ, 0 ≤ E ∧ 0 < h0 ∧ ∀ p ∈ Pz, ∀ X ∈ Icc Jlo Jhi, ∀ N : ℕ, C.N0 ≤ N → Gz.step N ≤ h0 → ∀ ψ : ℤ → ℝ,
      JacSol Gz p N X (C.NRL p X N) ψ → ψ 0 = C.psiHatL p X N 0 →
      ∀ n : ℤ, 0 ≤ n → n ≤ (C.chain p X N).NR → C.c' ≤ uNode (Gz.step N) n →
      0 < ampRow ((C.chain p X N).AA 1 (uNode (Gz.step N) n) (Gz.step N)) n (C.Y p X (uNode (Gz.step N) n) / (2 * Real.sqrt (uNode (Gz.step N) n))) ∧
        |ψ n - ampRow ((C.chain p X N).AA 1 (uNode (Gz.step N) n) (Gz.step N)) n (C.Y p X (uNode (Gz.step N) n) / (2 * Real.sqrt (uNode (Gz.step N) n))) *
            Real.cos (thetaL Gz.L (Gz.G 0 p) (Gz.B 0 p) X (uNode (Gz.step N) n) / Gz.step N - Real.pi / 4)|
          ≤ E * Gz.step N * ampRow ((C.chain p X N).AA 1 (uNode (Gz.step N) n) (Gz.step N)) n
              (C.Y p X (uNode (Gz.step N) n) / (2 * Real.sqrt (uNode (Gz.step N) n))) := by
  obtain ⟨c1, C1, h0a, hc1, hC1, hh0a, hphase⟩ := bulk_phase_row_amp C PC
  obtain ⟨Cc, h0b, hh0b, hbound⟩ := bulkSolutionBound_of_one_le C hm
  obtain ⟨hc'pos, -, -, -, -, hcM, hcMCM, -, -, -⟩ := C.consts_pos
  have hCM0 : 0 ≤ C.CM := by linarith
  refine ⟨C1 + |Cc| * C.CM / c1, min (min h0a h0b) 1,
    add_nonneg hC1 (div_nonneg (mul_nonneg (abs_nonneg _) hCM0) hc1.le), lt_min (lt_min hh0a hh0b) one_pos, ?_⟩
  intro p hp X hX N hN hstep ψ hJ hseed n hn0 hnNR hov
  have hst : 0 < Gz.step N := FormalResearch.JB.stepSize_pos Gz.L_pos N
  have hha : Gz.step N ≤ h0a := hstep.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhb : Gz.step N ≤ h0b := hstep.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh1 : Gz.step N ≤ 1 := hstep.trans (min_le_right _ _)
  obtain ⟨hρ, hph⟩ := hphase p hp X hX N hN hha n hn0 hnNR hov
  generalize ampRow ((C.chain p X N).AA 1 (uNode (Gz.step N) n) (Gz.step N)) n
    (C.Y p X (uNode (Gz.step N) n) / (2 * Real.sqrt (uNode (Gz.step N) n))) = ρ at hρ hph ⊢
  have hq4 : 0 < Gz.step N ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hst _
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  refine ⟨hρpos, ?_⟩
  have hnm : n ∈ Finset.Icc (0 : ℤ) (C.NRL p X N) := Finset.mem_Icc.mpr ⟨hn0, hnNR⟩
  have h1 := hbound p hp X hX N hN hhb ψ hJ hseed n hnm
  obtain ⟨-, henv⟩ := chart_overlap_row C p hp X hX N hN n hn0 hnNR hov
  have hE0 : 0 ≤ C.envL p X N n := by
    unfold BulkWeberChart.envL
    exact mul_nonneg ((C.valid p hp X hX N hN).W_pos n hnm).le ((C.valid p hp X hX N hN).M_pos n hnm).le
  have hpm : Gz.step N ^ m ≤ Gz.step N := pow_le_of_le_one hst.le hh1 (by omega)
  have h2 : |ψ n - C.psiHatL p X N n| ≤ |Cc| * C.CM / c1 * Gz.step N * ρ := by
    refine h1.trans ?_
    have hCcm : Cc * Gz.step N ^ m * C.envL p X N n ≤ |Cc| * Gz.step N ^ m * (C.CM * Gz.step N ^ ((1 : ℝ) / 4)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hst.le _)) henv hE0
        (mul_nonneg (abs_nonneg _) (pow_nonneg hst.le _))
    refine hCcm.trans ?_
    have h3 : Gz.step N ^ ((1 : ℝ) / 4) ≤ ρ / c1 := by rw [le_div_iff₀ hc1]; linarith
    calc |Cc| * Gz.step N ^ m * (C.CM * Gz.step N ^ ((1 : ℝ) / 4))
        ≤ |Cc| * Gz.step N * (C.CM * (ρ / c1)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hpm (abs_nonneg _)) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left h3 hCM0
      _ = |Cc| * C.CM / c1 * Gz.step N * ρ := by ring
  calc |ψ n - ρ * Real.cos (thetaL Gz.L (Gz.G 0 p) (Gz.B 0 p) X (uNode (Gz.step N) n) / Gz.step N - Real.pi / 4)|
      = |(ψ n - C.psiHatL p X N n) + (C.psiHatL p X N n - ρ * Real.cos (thetaL Gz.L (Gz.G 0 p) (Gz.B 0 p) X (uNode (Gz.step N) n) / Gz.step N - Real.pi / 4))| := by ring_nf
    _ ≤ |ψ n - C.psiHatL p X N n| + |C.psiHatL p X N n - ρ * Real.cos (thetaL Gz.L (Gz.G 0 p) (Gz.B 0 p) X (uNode (Gz.step N) n) / Gz.step N - Real.pi / 4)| := abs_add_le _ _
    _ ≤ |Cc| * C.CM / c1 * Gz.step N * ρ + C1 * Gz.step N * ρ := add_le_add h2 hph
    _ = (C1 + |Cc| * C.CM / c1) * Gz.step N * ρ := by ring

/-- **`rho(u_{n+1}) = rho(u_n)(1 + O(h))` on adjacent overlap rows** (`lem:smo-bulkphase` (1), G7): from `BulkAmpReg`, `corr_lead`, the margin `bulk_row_margin` and `ampRow_step`. -/
theorem chart_amp_step (C : BulkWeberChart G P Jlo Jhi m pcU pcV) (hreg : BulkAmpReg C) :
    ∃ Cr h0 : ℝ, 0 ≤ Cr ∧ 0 < h0 ∧ ∀ μ ∈ P, ∀ X ∈ Icc Jlo Jhi, ∀ N : ℕ, C.N0 ≤ N → G.step N ≤ h0 →
      ∀ n : ℤ, 0 ≤ n → n + 1 ≤ (C.chain μ X N).NR → C.c' ≤ uNode (G.step N) n → uNode (G.step N) (n + 1) ≤ C.c →
      |ampRow ((C.chain μ X N).AA 1 (uNode (G.step N) (n + 1)) (G.step N)) (n + 1)
            (C.Y μ X (uNode (G.step N) (n + 1)) / (2 * Real.sqrt (uNode (G.step N) (n + 1))))
          - ampRow ((C.chain μ X N).AA 1 (uNode (G.step N) n) (G.step N)) n
            (C.Y μ X (uNode (G.step N) n) / (2 * Real.sqrt (uNode (G.step N) n)))|
        ≤ Cr * G.step N * ampRow ((C.chain μ X N).AA 1 (uNode (G.step N) n) (G.step N)) n
            (C.Y μ X (uNode (G.step N) n) / (2 * Real.sqrt (uNode (G.step N) n))) := by
  obtain ⟨LA, LY, hLreg⟩ := hreg
  obtain ⟨a0, h0a, ha0, hh0a, hAlb⟩ := bulk_AA_lb C
  obtain ⟨hc'0, hc'c, hσ, hcL, hcH, -⟩ := C.consts_pos
  have hc0 : 0 < C.c := lt_trans hc'0 hc'c
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = C.σ * C.cH / (4 * C.c) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  refine ⟨|LA| / (a0 * δ) + 1 / (C.c' * δ) + (|LY| * (2 + 2 * C.c) / (4 * C.c') + 1 / C.c') / (4 * δ ^ 2), h0a, by positivity, hh0a, ?_⟩
  intro μ hμ X hX N hN hst n hn0 hn1 hov hov2
  have hs0 : 0 < G.step N := FormalResearch.JB.stepSize_pos G.L_pos N
  obtain ⟨hAA, hYY⟩ := hLreg μ hμ X hX N hN n hn0 hn1 hov
  have hsucc : uNode (G.step N) (n + 1) = uNode (G.step N) n + G.step N := by
    unfold uNode; push_cast; ring
  have hmarg : (C.Y μ X (uNode (G.step N) n) / (2 * Real.sqrt (uNode (G.step N) n))) ^ 2 ≤ 1 - δ := by
    rw [hδ]; exact bulk_row_margin C hμ hX hov (by rw [hsucc] at hov2; linarith)
  have hmarg' : (C.Y μ X (uNode (G.step N) (n + 1)) / (2 * Real.sqrt (uNode (G.step N) n + G.step N))) ^ 2 ≤ 1 - δ := by
    rw [← hsucc, hδ]
    exact bulk_row_margin C hμ hX (by rw [hsucc]; linarith) hov2
  have hlb := hAlb μ hμ X hX N hN hst n (Finset.mem_Icc.mpr ⟨hn0, by omega⟩)
  have hstep := ampRow_step (A := (C.chain μ X N).AA 1 (uNode (G.step N) n) (G.step N))
    (A' := (C.chain μ X N).AA 1 (uNode (G.step N) (n + 1)) (G.step N))
    (Y := C.Y μ X (uNode (G.step N) n)) (Y' := C.Y μ X (uNode (G.step N) (n + 1)))
    (h := G.step N) (u := uNode (G.step N) n) (a0 := a0) (LA := |LA|) (LY := |LY|) (δ := δ) (c' := C.c') (Ub := C.c) (n := n)
    hn0 hs0 rfl hc'0 hov (by rw [← hsucc]; exact hov2) ha0 hlb
    (hAA.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hs0.le))
    (hYY.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hs0.le)) hδpos hmarg hmarg'
  rw [← hsucc] at hstep
  exact hstep

end Chart

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.exact_phase_row_amp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.exact_phase_row_amp

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.chart_amp_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.chart_amp_step

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulk_row_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bulk_row_margin

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulk_AA_lb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bulk_AA_lb

end FormalResearch.JacobiEigenvectors.TheoremA

end
