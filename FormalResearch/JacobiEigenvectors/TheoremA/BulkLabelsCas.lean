module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkLabelsRow
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkLabelsCasArith
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkWindows

/-!
# Paper J, Phase III P5b: the order-1 exact Casoratian of the bulk edge solutions from the chart cores (`lem:smo-bulkphase` (2))

Source: Paper J `app_thmA.tex`, `lem:smo-bulkphase` (2): "`C_n = a_n rho_L rho_R [sin theta sin(S_0/h - pi/2) + O(h)]`" (the Casoratian of the exact edge solutions, `prop:tha-W` (1)).

`BulkPhaseInputs.casoratian` (the frozen all-orders field) is replaced by this statement at order `1` with the *action* `S_0` in place of the all-orders phase `Sigma`: no `Sigma`, no `Sigma_reg`/`Sigma_bdd`.

## Proved here (axiom-pinned)

* `BulkCas1 F P K t0 Jlo Jhi CL CR` (a `Prop`): for `N >= N_1`, `h <= h_0`, positive bonds, every `X` of the block, every `(mu, t)`: `alpha beta > 0` (`alpha = psi-hat^L_0`, `beta = psi-hat^R_0`) and a `pre > 0` with
  `|alpha beta D(X) + pre sin(S_0(X)/h - pi/2)| <= K_c h pre`, `D = casD`.
* `bulk_cas1`: `BulkCas1` from the two chart cores: the exact phases of the two edge solutions on two adjacent overlap rows (`exact_phase_row_amp`), `Theta_L + Theta_R = S_0` (`thetaL_add_mirror`),
  the phase step `theta in [theta_1, pi - theta_1]` (`thetaL_incr`, `theta_margin`), the amplitude regularity (`chart_amp_step`, named hypothesis `BulkAmpReg` of both charts) and `cas_pair`.

## Differences from the paper

The paper writes `sin theta` with `theta(u_n)` the local phase step; here the step over the two rows `n, n+1` (`theta_b`) is used, which only needs `sin theta_b >= sin theta_1`.  Only one pair of rows is used:
the exact Casoratian `C(X) = -a b D(X)` of the two exact solutions is independent of the row (`green_cas_const`).
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Finset Set FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts FormalResearch.JacobiEigenvectors.Engine

section Cas

variable {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {K : Set Par} {t0 : ℝ} {Jlo Jhi : ℝ} {m : ℕ}

/-- **The order-1 exact Casoratian of the bulk edge solutions** (`lem:smo-bulkphase` (2) at order `1`; see the module docstring). -/
def BulkCas1 (F : SymbolFamily (Par × ℝ)) (P : Set (Par × ℝ)) (K : Set Par) (t0 Jlo Jhi : ℝ) {m : ℕ}
    (CL : BulkWeberChart F P Jlo Jhi m pcU pcV) (CR : BulkWeberChart (mirrorFamily F) P Jlo Jhi m pcU pcV) : Prop :=
  ∃ Kc h0 : ℝ, 0 < h0 ∧ ∃ N1 : ℕ, 1 ≤ N1 ∧ ∀ μ ∈ K, ∀ t ∈ Icc (-t0) t0, ∀ N : ℕ, N1 ≤ N → F.step N ≤ h0 →
    (∀ n : ℤ, 0 ≤ n → n < N → 0 < F.bondA (μ, t) N n) → ∀ X ∈ Icc Jlo Jhi,
      0 < CL.psiHatL (μ, t) X N 0 * CR.psiHatL (μ, t) X N 0 ∧
      ∃ pre : ℝ, 0 < pre ∧
        |CL.psiHatL (μ, t) X N 0 * CR.psiHatL (μ, t) X N 0 * casD F (μ, t) N X
          + pre * Real.sin (actionS0 F (μ, t) X / F.step N - Real.pi / 2)| ≤ Kc * F.step N * pre

variable {CL : BulkWeberChart F P Jlo Jhi m pcU pcV} {CR : BulkWeberChart (mirrorFamily F) P Jlo Jhi m pcU pcV}

/-- **`BulkCas1` from the chart cores** (`lem:smo-bulkphase` (2) at order `1`): see the module docstring.  The inputs are the two charts, the parabolic cylinder facts, the standing assumptions, the overlap coupling
and the row regularity `BulkAmpReg` of both charts. -/
theorem bulk_cas1 (hm : 1 ≤ m) {cPC CPC : ℝ} (PC : ParabolicCylinderFacts pcU pcV cPC CPC)
    (hP : ∀ μ ∈ K, ∀ t ∈ Icc (-t0) t0, (μ, t) ∈ P)
    (hcoup : CR.c = F.L - CL.c' ∧ CR.c' = F.L - CL.c) {Kd r : ℕ} (hr : StdAssump F P Kd r)
    (hL : BulkAmpReg CL) (hR : BulkAmpReg CR) : BulkCas1 F P K t0 Jlo Jhi CL CR := by
  classical
  obtain ⟨EL, h0L, hEL, hh0L, hLex⟩ := exact_phase_row_amp CL hm PC
  obtain ⟨ER, h0R, hER, hh0R, hRex⟩ := exact_phase_row_amp CR hm PC
  obtain ⟨CrL, h0cL, hCrL, hh0cL, hLamp⟩ := chart_amp_step CL hL
  obtain ⟨CrR, h0cR, hCrR, hh0cR, hRamp⟩ := chart_amp_step CR hR
  obtain ⟨ε, hε0, hε1, hmarg⟩ := CL.theta_margin
  obtain ⟨hc'L, hc'cL, hσL, hcσL, -, -, -, -, -, -⟩ := CL.consts_pos
  have hε1pos : 0 < Real.arccos (1 - ε) := Real.arccos_pos.mpr (by linarith)
  have hε1le : Real.arccos (1 - ε) ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (by linarith)
  have hsin1 : 0 < Real.sin (Real.arccos (1 - ε)) := Real.sin_pos_of_pos_of_lt_pi hε1pos (by linarith [Real.pi_pos])
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = max EL ER := ⟨_, rfl⟩
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr = max CrL CrR := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact le_trans hEL (le_max_left _ _)
  have hCr0 : 0 ≤ Cr := by rw [hCr]; exact le_trans hCrL (le_max_left _ _)
  have hELE : EL ≤ E := by rw [hE]; exact le_max_left _ _
  have hERE : ER ≤ E := by rw [hE]; exact le_max_right _ _
  have hCrLE : CrL ≤ Cr := by rw [hCr]; exact le_max_left _ _
  have hCrRE : CrR ≤ Cr := by rw [hCr]; exact le_max_right _ _
  refine ⟨casK E Cr / Real.sin (Real.arccos (1 - ε)),
    min (min (min h0L h0R) (min h0cL h0cR)) (min 1 (min ((CL.c - CL.c') / 6) CL.σ)),
    lt_min (lt_min (lt_min hh0L hh0R) (lt_min hh0cL hh0cR)) (lt_min one_pos (lt_min (by linarith) hσL)),
    max (max CL.N0 CR.N0) 1, le_max_right _ _, ?_⟩
  intro μ hμ t ht N hN hstep hpos X hX
  have hN1 : CL.N0 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : CR.N0 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNone : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hst : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  simp only [le_min_iff] at hstep
  obtain ⟨⟨⟨hhL, hhR⟩, hhcL, hhcR⟩, hh1, hhd, hhσ⟩ := hstep
  have hLs : F.step N * ((N : ℝ) + 1) = F.L := step_mul_succ F N
  have hp : (μ, t) ∈ P := hP μ hμ t ht
  obtain ⟨g, hyp, hG2, hB2⟩ := stdAssump_hyp_C2 hr hp
  have hα : 0 < CL.psiHatL (μ, t) X N 0 := by
    rw [show CL.psiHatL (μ, t) X N 0 = (CL.chain (μ, t) X N).phi (F.step N) 0 1 0 from
      psiHat_one_eq (CL.chain (μ, t) X N) (F.step N) 0]
    exact CL.seed_pos _ hp X hX N hN1
  have hβ : 0 < CR.psiHatL (μ, t) X N 0 := by
    rw [show CR.psiHatL (μ, t) X N 0 = (CR.chain (μ, t) X N).phi ((mirrorFamily F).step N) 0 1 0 from
      psiHat_one_eq (CR.chain (μ, t) X N) ((mirrorFamily F).step N) 0]
    exact CR.seed_pos _ hp X hX N hN2
  refine ⟨mul_pos hα hβ, ?_⟩
  set α0 := CL.psiHatL (μ, t) X N 0 with hα0
  set β0 := CR.psiHatL (μ, t) X N 0 with hβ0
  have hNRL := chain_NR_le_N CL (μ, t) hp X hX N hN1
  have hNRR := chain_NR_le_N CR (μ, t) hp X hX N hN2
  have hJL : JacSol F (μ, t) N X (CL.chain (μ, t) X N).NR (fun n => α0 * pZ F (μ, t) N X n) := by
    intro n hn0 hn1
    have h := Lop_pZ hpos hNone X n hn0 (by omega)
    rw [Lop_smul]
    exact mul_eq_zero_of_right _ h
  have hJR : JacSol (mirrorFamily F) (μ, t) N X (CR.chain (μ, t) X N).NR (fun i => β0 * qZ F (μ, t) N X ((N : ℤ) - i)) := by
    intro n hn0 hn1
    rw [show (fun i => β0 * qZ F (μ, t) N X ((N : ℤ) - i)) = fun i => β0 * (fun j => qZ F (μ, t) N X j) ((N : ℤ) - i) from rfl,
      Lop_smul, lop_mirror_part F (μ, t) N X (qZ F (μ, t) N X)
        (fun j hj1 hjN => Lop_qZ hpos hNone X j hj1 hjN) n hn0 (by omega), mul_zero]
  have hseedL : (fun n => α0 * pZ F (μ, t) N X n) 0 = CL.psiHatL (μ, t) X N 0 := by
    show α0 * pZ F (μ, t) N X 0 = α0
    rw [pZ_zero, mul_one]
  have hseedR : (fun i => β0 * qZ F (μ, t) N X ((N : ℤ) - i)) 0 = CR.psiHatL (μ, t) X N 0 := by
    show β0 * qZ F (μ, t) N X ((N : ℤ) - 0) = β0
    rw [sub_zero, qZ_N, mul_one]
  -- two consecutive overlap rows
  obtain ⟨S, hS, hScard⟩ := count_pairs (F.step N) F.L CL.c' CL.c N hst hLs hc'L hc'cL (by linarith)
  have h6 : 6 ≤ (CL.c - CL.c') / F.step N := by
    rw [le_div_iff₀ hst]; linarith
  have hSne : S.Nonempty := by
    apply Finset.card_pos.mp
    have : (0 : ℝ) < (S.card : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨n, hnS⟩ := hSne
  obtain ⟨hn0, hn1, hc1, hc2⟩ := hS n hnS
  have hsucc : uNode (F.step N) (n + 1) = uNode (F.step N) n + F.step N := by
    unfold uNode; push_cast; ring
  -- the shapes of the two chains
  have hLNR : ∀ r : ℤ, uNode (F.step N) r ≤ CL.c → r ≤ (CL.chain (μ, t) X N).NR := by
    intro r hrc
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨-, -, -, -, hlt⟩ := CL.shape (μ, t) hp X hX N hN1
    have := uNode_le_of_le hst.le (show (CL.chain (μ, t) X N).NR + 1 ≤ r by omega)
    linarith
  have hRNR : ∀ r : ℤ, uNode ((mirrorFamily F).step N) r ≤ CR.c → r ≤ (CR.chain (μ, t) X N).NR := by
    intro r hrc
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨-, -, -, -, hlt⟩ := CR.shape (μ, t) hp X hX N hN2
    have := uNode_le_of_le (h := (mirrorFamily F).step N) hst.le (show (CR.chain (μ, t) X N).NR + 1 ≤ r by omega)
    linarith
  have hum : ∀ r : ℤ, uNode ((mirrorFamily F).step N) ((N : ℤ) - r) = F.L - uNode (F.step N) r := by
    intro r
    show uNode (F.step N) ((N : ℤ) - r) = _
    unfold uNode; push_cast; linear_combination hLs
  -- the phase step
  have hmargin := hmarg (μ, t) hp X hX
  have hε1c : Real.cos (Real.arccos (1 - ε)) = 1 - ε := Real.cos_arccos (by linarith) (by linarith)
  have hcL : CL.c < F.L := by linarith
  have hinc := thetaL_incr (L := F.L) F.L_pos hyp hG2 hB2 X hc'L hcL hε1 hmargin hc1
    (show uNode (F.step N) n ≤ uNode (F.step N) (n + 1) by rw [hsucc]; linarith) hc2
  rw [hsucc] at hinc
  have hh' : uNode (F.step N) n + F.step N - uNode (F.step N) n = F.step N := by ring
  rw [hh'] at hinc
  obtain ⟨θb, hθb⟩ : ∃ θb : ℝ, θb = (thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X (uNode (F.step N) (n + 1)) -
      thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X (uNode (F.step N) n)) / F.step N := ⟨_, rfl⟩
  have hθ1 : Real.arccos (1 - ε) ≤ θb := by
    rw [hθb, le_div_iff₀ hst]; rw [hsucc]; linarith [hinc.1]
  have hθ2 : θb ≤ Real.pi - Real.arccos (1 - ε) := by
    rw [hθb, div_le_iff₀ hst]; rw [hsucc]; linarith [hinc.2]
  have hsinθ : Real.sin (Real.arccos (1 - ε)) ≤ Real.sin θb := sin_ge_sin_of_mem hε1pos hε1le hθ1 hθ2
  obtain ⟨αn, hαn⟩ : ∃ a : ℝ, a = thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X (uNode (F.step N) n) / F.step N - Real.pi / 4 := ⟨_, rfl⟩
  have hαn1 : thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X (uNode (F.step N) (n + 1)) / F.step N - Real.pi / 4 = αn + θb := by
    rw [hαn, hθb]; field_simp; ring
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ, Φ = actionS0 F (μ, t) X / F.step N - Real.pi / 2 := ⟨_, rfl⟩
  have hS0 : actionS0 F (μ, t) X = ∫ v in (0 : ℝ)..F.L, actInt F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X v := rfl
  -- the row data
  have rowfacts : ∀ r : ℤ, 0 ≤ r → r ≤ (N : ℤ) → CL.c' ≤ uNode (F.step N) r → uNode (F.step N) r ≤ CL.c →
      (0 < ampRow ((CL.chain (μ, t) X N).AA 1 (uNode (F.step N) r) (F.step N)) r
          (CL.Y (μ, t) X (uNode (F.step N) r) / (2 * Real.sqrt (uNode (F.step N) r)))) ∧
      (0 < ampRow ((CR.chain (μ, t) X N).AA 1 (uNode ((mirrorFamily F).step N) ((N : ℤ) - r)) ((mirrorFamily F).step N)) ((N : ℤ) - r)
          (CR.Y (μ, t) X (uNode ((mirrorFamily F).step N) ((N : ℤ) - r)) / (2 * Real.sqrt (uNode ((mirrorFamily F).step N) ((N : ℤ) - r))))) ∧
      |α0 * pZ F (μ, t) N X r - ampRow ((CL.chain (μ, t) X N).AA 1 (uNode (F.step N) r) (F.step N)) r
          (CL.Y (μ, t) X (uNode (F.step N) r) / (2 * Real.sqrt (uNode (F.step N) r))) *
          Real.cos (thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X (uNode (F.step N) r) / F.step N - Real.pi / 4)|
        ≤ E * F.step N * ampRow ((CL.chain (μ, t) X N).AA 1 (uNode (F.step N) r) (F.step N)) r
          (CL.Y (μ, t) X (uNode (F.step N) r) / (2 * Real.sqrt (uNode (F.step N) r))) ∧
      |β0 * qZ F (μ, t) N X r - ampRow ((CR.chain (μ, t) X N).AA 1 (uNode ((mirrorFamily F).step N) ((N : ℤ) - r)) ((mirrorFamily F).step N)) ((N : ℤ) - r)
          (CR.Y (μ, t) X (uNode ((mirrorFamily F).step N) ((N : ℤ) - r)) / (2 * Real.sqrt (uNode ((mirrorFamily F).step N) ((N : ℤ) - r)))) *
          Real.cos (Φ - (thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X (uNode (F.step N) r) / F.step N - Real.pi / 4))|
        ≤ E * F.step N * ampRow ((CR.chain (μ, t) X N).AA 1 (uNode ((mirrorFamily F).step N) ((N : ℤ) - r)) ((mirrorFamily F).step N)) ((N : ℤ) - r)
          (CR.Y (μ, t) X (uNode ((mirrorFamily F).step N) ((N : ℤ) - r)) / (2 * Real.sqrt (uNode ((mirrorFamily F).step N) ((N : ℤ) - r)))) := by
    intro r hr0 hrN hr1 hr2
    have hrNR := hLNR r hr2
    have hmov : CR.c' ≤ uNode ((mirrorFamily F).step N) ((N : ℤ) - r) := by
      rw [hum, hcoup.2]; linarith
    have hmov2 : uNode ((mirrorFamily F).step N) ((N : ℤ) - r) ≤ CR.c := by
      rw [hum, hcoup.1]; linarith
    have hmNR := hRNR _ hmov2
    obtain ⟨hρ, hL1⟩ := hLex (μ, t) hp X hX N hN1 hhL (fun n => α0 * pZ F (μ, t) N X n) hJL hseedL r hr0 hrNR hr1
    obtain ⟨hσ, hR1⟩ := hRex (μ, t) hp X hX N hN2 hhR (fun i => β0 * qZ F (μ, t) N X ((N : ℤ) - i)) hJR hseedR ((N : ℤ) - r) (by omega) hmNR hmov
    have e : (N : ℤ) - ((N : ℤ) - r) = r := by ring
    have hR1' : |β0 * qZ F (μ, t) N X r - ampRow ((CR.chain (μ, t) X N).AA 1 (uNode ((mirrorFamily F).step N) ((N : ℤ) - r)) ((mirrorFamily F).step N)) ((N : ℤ) - r)
          (CR.Y (μ, t) X (uNode ((mirrorFamily F).step N) ((N : ℤ) - r)) / (2 * Real.sqrt (uNode ((mirrorFamily F).step N) ((N : ℤ) - r)))) *
          Real.cos (thetaL F.L (fun s => F.G 0 (μ, t) (F.L - s)) (fun s => F.B 0 (μ, t) (F.L - s)) X (F.L - uNode (F.step N) r) / F.step N - Real.pi / 4)|
        ≤ ER * F.step N * ampRow ((CR.chain (μ, t) X N).AA 1 (uNode ((mirrorFamily F).step N) ((N : ℤ) - r)) ((mirrorFamily F).step N)) ((N : ℤ) - r)
          (CR.Y (μ, t) X (uNode ((mirrorFamily F).step N) ((N : ℤ) - r)) / (2 * Real.sqrt (uNode ((mirrorFamily F).step N) ((N : ℤ) - r)))) := by
      have h := hR1
      rw [e] at h
      have hth : thetaL (mirrorFamily F).L ((mirrorFamily F).G 0 (μ, t)) ((mirrorFamily F).B 0 (μ, t)) X
            (uNode ((mirrorFamily F).step N) ((N : ℤ) - r)) / (mirrorFamily F).step N
          = thetaL F.L (fun s => F.G 0 (μ, t) (F.L - s)) (fun s => F.B 0 (μ, t) (F.L - s)) X (F.L - uNode (F.step N) r) / F.step N := by
        rw [hum]; rfl
      rw [hth] at h
      exact h
    have hrL : uNode (F.step N) r ∈ Set.Icc 0 F.L := ⟨by linarith, by linarith⟩
    have hadd := thetaL_add_mirror F.L_pos hyp hG2 hB2 X hrL
    rw [← hS0] at hadd
    have hbΦ : thetaL F.L (fun s => F.G 0 (μ, t) (F.L - s)) (fun s => F.B 0 (μ, t) (F.L - s)) X (F.L - uNode (F.step N) r) / F.step N - Real.pi / 4
        = Φ - (thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X (uNode (F.step N) r) / F.step N - Real.pi / 4) := by
      rw [hΦ]
      have : thetaL F.L (fun s => F.G 0 (μ, t) (F.L - s)) (fun s => F.B 0 (μ, t) (F.L - s)) X (F.L - uNode (F.step N) r)
          = actionS0 F (μ, t) X - thetaL F.L (F.G 0 (μ, t)) (F.B 0 (μ, t)) X (uNode (F.step N) r) := by linarith
      rw [this]; field_simp; ring
    rw [hbΦ] at hR1'
    have wk : ∀ (x ρ c Ex : ℝ), 0 ≤ ρ → Ex ≤ E → |x - ρ * c| ≤ Ex * F.step N * ρ → |x - ρ * c| ≤ E * F.step N * ρ := by
      intro x ρ c Ex hρ hEx hx
      exact hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEx hst.le) hρ)
    exact ⟨hρ, hσ, wk _ _ _ _ hρ.le hELE hL1, wk _ _ _ _ hσ.le hERE hR1'⟩
  have hrowN := rowfacts n hn0 (by omega) hc1 (by rw [hsucc] at hc2; linarith)
  have hrowN1 := rowfacts (n + 1) (by omega) hn1 (by rw [hsucc]; linarith) hc2
  obtain ⟨hρ, hσ, hp1, hq1⟩ := hrowN
  obtain ⟨hρ', hσ', hp1', hq1'⟩ := hrowN1
  -- the amplitude regularity of the two charts
  have hLa := hLamp (μ, t) hp X hX N hN1 hhcL n hn0 (hLNR (n + 1) hc2) hc1 hc2
  have e1 : (N : ℤ) - (n + 1) + 1 = (N : ℤ) - n := by ring
  have hRa := hRamp (μ, t) hp X hX N hN2 hhcR ((N : ℤ) - (n + 1)) (by omega)
    (by rw [e1]; exact hRNR _ (by rw [hum, hcoup.1]; linarith))
    (by rw [hum, hcoup.2]; linarith) (by rw [e1, hum, hcoup.1]; linarith)
  rw [e1] at hRa
  rw [← hαn] at hp1 hq1
  rw [hαn1] at hp1' hq1'
  have hAn : 0 < F.bondA (μ, t) N n := hpos n hn0 (by omega)
  have hcas := green_cas_const (F.bondA (μ, t) N) (F.entryB (μ, t) N) X (N : ℤ) (pZ F (μ, t) N X) (qZ F (μ, t) N X)
    (fun i hi => Lop_pZ hpos hNone X i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2)
    (fun i hi => Lop_qZ hpos hNone X i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2)
  have hcn' : cas (F.bondA (μ, t) N) (pZ F (μ, t) N X) (qZ F (μ, t) N X) n = casD F (μ, t) N X := by
    rw [casD_eq_cas]
    exact hcas n (Finset.mem_Icc.2 ⟨hn0, by omega⟩)
  have hexp : F.bondA (μ, t) N n * (α0 * pZ F (μ, t) N X n * (β0 * qZ F (μ, t) N X (n + 1))
        - α0 * pZ F (μ, t) N X (n + 1) * (β0 * qZ F (μ, t) N X n))
      = -(α0 * β0 * casD F (μ, t) N X) := by
    rw [← hcn']
    unfold cas
    ring
  set ρ := ampRow ((CL.chain (μ, t) X N).AA 1 (uNode (F.step N) n) (F.step N)) n
    (CL.Y (μ, t) X (uNode (F.step N) n) / (2 * Real.sqrt (uNode (F.step N) n))) with hρdef
  set ρ' := ampRow ((CL.chain (μ, t) X N).AA 1 (uNode (F.step N) (n + 1)) (F.step N)) (n + 1)
    (CL.Y (μ, t) X (uNode (F.step N) (n + 1)) / (2 * Real.sqrt (uNode (F.step N) (n + 1)))) with hρ'def
  set σ := ampRow ((CR.chain (μ, t) X N).AA 1 (uNode ((mirrorFamily F).step N) ((N : ℤ) - n)) ((mirrorFamily F).step N)) ((N : ℤ) - n)
    (CR.Y (μ, t) X (uNode ((mirrorFamily F).step N) ((N : ℤ) - n)) / (2 * Real.sqrt (uNode ((mirrorFamily F).step N) ((N : ℤ) - n)))) with hσdef
  set σ' := ampRow ((CR.chain (μ, t) X N).AA 1 (uNode ((mirrorFamily F).step N) ((N : ℤ) - (n + 1))) ((mirrorFamily F).step N)) ((N : ℤ) - (n + 1))
    (CR.Y (μ, t) X (uNode ((mirrorFamily F).step N) ((N : ℤ) - (n + 1))) / (2 * Real.sqrt (uNode ((mirrorFamily F).step N) ((N : ℤ) - (n + 1))))) with hσ'def
  have hρr : |ρ' - ρ| ≤ Cr * F.step N * ρ :=
    hLa.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCrLE hst.le) hρ.le)
  have hσr : |σ - σ'| ≤ Cr * F.step N * σ' :=
    hRa.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCrRE hst.le) hσ'.le)
  have hcp := cas_pair (ρ := ρ) (ρ' := ρ') (σ := σ) (σ' := σ') (pn := α0 * pZ F (μ, t) N X n) (pn' := α0 * pZ F (μ, t) N X (n + 1))
    (qn := β0 * qZ F (μ, t) N X n) (qn' := β0 * qZ F (μ, t) N X (n + 1)) (a := αn) (θ := θb) (Φ := Φ) (h := F.step N) (E := E) (Cr := Cr)
    hρ hρ' hσ hσ' hp1 hp1' hq1 hq1' hρr hσr hst hh1 hE0 hCr0
  have hsinpos : 0 < Real.sin θb := lt_of_lt_of_le hsin1 hsinθ
  have hA2 : 0 < F.bondA (μ, t) N n * ρ * σ' * Real.sin θb := by positivity
  refine ⟨F.bondA (μ, t) N n * ρ * σ' * Real.sin θb, hA2, ?_⟩
  rw [← hΦ]
  have hkey : α0 * β0 * casD F (μ, t) N X + F.bondA (μ, t) N n * ρ * σ' * Real.sin θb * Real.sin Φ
      = -(F.bondA (μ, t) N n * ((α0 * pZ F (μ, t) N X n * (β0 * qZ F (μ, t) N X (n + 1))
          - α0 * pZ F (μ, t) N X (n + 1) * (β0 * qZ F (μ, t) N X n)) - ρ * σ' * (Real.sin Φ * Real.sin θb))) := by
    linear_combination hexp
  rw [hkey, abs_neg, abs_mul, abs_of_pos hAn]
  have hcp' : |(α0 * pZ F (μ, t) N X n * (β0 * qZ F (μ, t) N X (n + 1)) - α0 * pZ F (μ, t) N X (n + 1) * (β0 * qZ F (μ, t) N X n))
      - ρ * σ' * (Real.sin Φ * Real.sin θb)| ≤ casK E Cr * F.step N * (ρ * σ') := by
    have e2 : α0 * pZ F (μ, t) N X n * (β0 * qZ F (μ, t) N X (n + 1)) - α0 * pZ F (μ, t) N X (n + 1) * (β0 * qZ F (μ, t) N X n)
        = (α0 * pZ F (μ, t) N X n) * (β0 * qZ F (μ, t) N X (n + 1)) - (α0 * pZ F (μ, t) N X (n + 1)) * (β0 * qZ F (μ, t) N X n) := by ring
    rw [e2]; exact hcp
  have hK0 : 0 ≤ casK E Cr := casK_nonneg hE0 hCr0
  calc F.bondA (μ, t) N n * |_| ≤ F.bondA (μ, t) N n * (casK E Cr * F.step N * (ρ * σ')) := mul_le_mul_of_nonneg_left hcp' hAn.le
    _ ≤ casK E Cr / Real.sin (Real.arccos (1 - ε)) * F.step N * (F.bondA (μ, t) N n * ρ * σ' * Real.sin θb) := by
        have hq : 1 ≤ Real.sin θb / Real.sin (Real.arccos (1 - ε)) := by rw [le_div_iff₀ hsin1]; linarith
        have hbase : 0 ≤ F.bondA (μ, t) N n * (casK E Cr * F.step N * (ρ * σ')) := by positivity
        have e3 : casK E Cr / Real.sin (Real.arccos (1 - ε)) * F.step N * (F.bondA (μ, t) N n * ρ * σ' * Real.sin θb)
            = F.bondA (μ, t) N n * (casK E Cr * F.step N * (ρ * σ')) * (Real.sin θb / Real.sin (Real.arccos (1 - ε))) := by
          field_simp
        rw [e3]
        exact le_mul_of_one_le_right hbase hq

end Cas

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulk_cas1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bulk_cas1

end FormalResearch.JacobiEigenvectors.TheoremA

end
