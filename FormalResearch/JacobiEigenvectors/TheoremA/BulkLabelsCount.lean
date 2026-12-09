module

public import Mathlib
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkLabelsCas
public import FormalResearch.JacobiEigenvectors.TheoremA.BulkSlope
public import FormalResearch.JacobiEigenvectors.TheoremA.GlobalCountLip

/-!
# Paper J, Phase III P5b: the windows, the node signs and the count of a bulk block from the order-1 Casoratian (`lem:smo-bulkphase` (3))

Source: Paper J `app_thmA.tex`, `lem:smo-bulkphase` (3) and `lem:tha-count` (`propThaCount`); proof of `thm:smo-spec`, "Density".

The proofs of `bulk_zero_window`, `bulk_node_sign`, `bulk_count` (`TheoremA/BulkWindows.lean`) go through `bulk_exact_cas` (the frozen all-orders field `BulkPhaseInputs.casoratian`, the phase `Sigma`) and
`phase_sub_S0` (`Sigma_bdd`).  Here the same statements are proved from `BulkCas1` (`TheoremA/BulkLabelsCas.lean`), whose phase is `S_0` itself (so `Sigma - S_0 = 0`), and from
the continuity of `S_0` on the block (the Lipschitz bound `actionS0_lip_on`, supplied by the caller).

## Proved here (axiom-pinned)

* `bulk_zero_window_free`: every zero of `D = casD` in the block lies in a window `|S_0 - pi h (j + 1/2)| <= C h^2`.
* `bulk_node_sign_free`: at a node `S_0 = pi h k`, `(-1)^k D > 0`.
* `bulk_count_free`: `propThaCount` for the block (at most one zero per window, exactly one when the bracketing interval lies in `S_0(I)`): the statement of `bulk_count`.
* `bulk_slope_free`: the uniform slope `S_0(x) - S_0(y) >= c (y - x)` on the block, at **every** parameter of `P` (the proof of `bulk_slope`, from `theta_margin` and `action_decrease_on_overlap`, without `Sigma`), so the
  `t`-dependence loss `C1 t` of `block_slope_quant` is `0`.
-/

@[expose] public section

noncomputable section

namespace FormalResearch.JacobiEigenvectors.TheoremA

open Finset Set Filter Topology FormalResearch.JacobiEigenvectors.Setting FormalResearch.JacobiEigenvectors.Charts FormalResearch.JacobiEigenvectors.Engine

section Count

variable {Par : Type*} [TopologicalSpace Par] {F : SymbolFamily (Par × ℝ)} {P : Set (Par × ℝ)} {K : Set Par} {t0 : ℝ} {Jlo Jhi : ℝ}
  {CL : BulkWeberChart F P Jlo Jhi 1 pcU pcV} {CR : BulkWeberChart (mirrorFamily F) P Jlo Jhi 1 pcU pcV}

/-- **(3), first half, from `BulkCas1`**: every zero of `D = casD` in the block lies in a window. -/
theorem bulk_zero_window_free (hc : BulkCas1 F P K t0 Jlo Jhi CL CR) :
    ∃ C h0 : ℝ, 0 < C ∧ 0 < h0 ∧ ∃ N1 : ℕ, 1 ≤ N1 ∧ ∀ μ ∈ K, ∀ t ∈ Icc (-t0) t0, ∀ N : ℕ, N1 ≤ N → F.step N ≤ h0 →
      (∀ n : ℤ, 0 ≤ n → n < N → 0 < F.bondA (μ, t) N n) → ∀ X ∈ Icc Jlo Jhi, casD F (μ, t) N X = 0 →
        ∃ j : ℕ, |actionS0 F (μ, t) X - Real.pi * F.step N * ((j : ℝ) + 1 / 2)| ≤ C * F.step N ^ 2 := by
  obtain ⟨Kc, h0, hh0, N1, hN1, hmain⟩ := hc
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.pi / 2 * |Kc| + 1 := ⟨_, rfl⟩
  have hCpos : 0 < C := by rw [hC]; have := Real.pi_pos; positivity
  refine ⟨C, min h0 (Real.pi / (4 * C)), hCpos, lt_min hh0 (div_pos Real.pi_pos (by positivity)), N1, hN1, ?_⟩
  intro μ hμ t ht N hN hstep hpos X hX hD0
  have hst : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hh0' : F.step N ≤ h0 := hstep.trans (min_le_left _ _)
  have hhC : F.step N ≤ Real.pi / (4 * C) := hstep.trans (min_le_right _ _)
  obtain ⟨-, pre, hprepos, hcas⟩ := hmain μ hμ t ht N hN hh0' hpos X hX
  rw [hD0, mul_zero, zero_add, abs_mul, abs_of_pos hprepos] at hcas
  have hsin : |Real.sin (actionS0 F (μ, t) X / F.step N - Real.pi / 2)| ≤ Kc * F.step N := by
    have : pre * |Real.sin (actionS0 F (μ, t) X / F.step N - Real.pi / 2)| ≤ pre * (Kc * F.step N) := by
      nlinarith [hcas]
    exact le_of_mul_le_mul_left this hprepos
  have hsin' : |Real.sin (actionS0 F (μ, t) X / F.step N - Real.pi / 2)| ≤ |Kc| * F.step N :=
    hsin.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hst.le)
  obtain ⟨j, hj⟩ := exists_int_near _ _ hsin'
  have e : actionS0 F (μ, t) X - Real.pi * F.step N * ((j : ℝ) + 1 / 2)
      = F.step N * (actionS0 F (μ, t) X / F.step N - Real.pi / 2 - Real.pi * j) := by
    field_simp
    ring
  have hS0 : |actionS0 F (μ, t) X - Real.pi * F.step N * ((j : ℝ) + 1 / 2)| ≤ C * F.step N ^ 2 := by
    rw [e, abs_mul, abs_of_pos hst]
    calc F.step N * |actionS0 F (μ, t) X / F.step N - Real.pi / 2 - Real.pi * j|
        ≤ F.step N * (Real.pi / 2 * (|Kc| * F.step N)) := mul_le_mul_of_nonneg_left hj hst.le
      _ = Real.pi / 2 * |Kc| * F.step N ^ 2 := by ring
      _ ≤ C * F.step N ^ 2 := by rw [hC]; nlinarith [sq_nonneg (F.step N)]
  have hj0 : 0 ≤ j := by
    by_contra hneg
    rw [not_le] at hneg
    have hj1 : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
    have hS := actionS0_nonneg F (μ, t) X
    have h1 : Real.pi * F.step N / 2 ≤ |actionS0 F (μ, t) X - Real.pi * F.step N * ((j : ℝ) + 1 / 2)| := by
      rw [abs_of_nonneg (by nlinarith [mul_pos Real.pi_pos hst])]
      nlinarith [mul_pos Real.pi_pos hst]
    have h2 : C * F.step N ≤ Real.pi / 4 := by
      calc C * F.step N ≤ C * (Real.pi / (4 * C)) := mul_le_mul_of_nonneg_left hhC hCpos.le
        _ = Real.pi / 4 := by field_simp
    have h3 : C * F.step N ^ 2 ≤ Real.pi * F.step N / 4 := by nlinarith [h2, hst]
    nlinarith [h1, hS0, h3, mul_pos Real.pi_pos hst]
  refine ⟨j.toNat, ?_⟩
  have hjc : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj0
  rw [hjc]
  exact hS0

/-- **(3), (ii), from `BulkCas1`**: at a node `S_0(X) = pi h k` the sign of `D = casD` is `(-1)^k`. -/
theorem bulk_node_sign_free (hc : BulkCas1 F P K t0 Jlo Jhi CL CR) :
    ∃ h0 : ℝ, 0 < h0 ∧ ∃ N1 : ℕ, 1 ≤ N1 ∧ ∀ μ ∈ K, ∀ t ∈ Icc (-t0) t0, ∀ N : ℕ, N1 ≤ N → F.step N ≤ h0 →
      (∀ n : ℤ, 0 ≤ n → n < N → 0 < F.bondA (μ, t) N n) → ∀ X ∈ Icc Jlo Jhi, ∀ k : ℕ,
        actionS0 F (μ, t) X = Real.pi * F.step N * k → 0 < (-1 : ℝ) ^ k * casD F (μ, t) N X := by
  obtain ⟨Kc, h0, hh0, N1, hN1, hmain⟩ := hc
  refine ⟨min h0 (1 / (4 * (|Kc| + 1))), lt_min hh0 (by positivity), N1, hN1, ?_⟩
  intro μ hμ t ht N hN hstep hpos X hX k hk
  have hst : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hh0' : F.step N ≤ h0 := hstep.trans (min_le_left _ _)
  have hhK : F.step N ≤ 1 / (4 * (|Kc| + 1)) := hstep.trans (min_le_right _ _)
  obtain ⟨hab, pre, hprepos, hcas⟩ := hmain μ hμ t ht N hN hh0' hpos X hX
  have hphase : actionS0 F (μ, t) X / F.step N - Real.pi / 2 = Real.pi * k - Real.pi / 2 := by
    rw [hk]; field_simp
  have hsin : Real.sin (actionS0 F (μ, t) X / F.step N - Real.pi / 2) = -(-1 : ℝ) ^ k := by
    rw [hphase]
    have : Real.pi * k - Real.pi / 2 = (-(Real.pi / 2)) + k * Real.pi := by ring
    rw [this, Real.sin_add_nat_mul_pi, Real.sin_neg, Real.sin_pi_div_two]
    ring
  rw [hsin] at hcas
  have hKh : |Kc| * F.step N ≤ 1 / 4 := by
    have h2 : |Kc| * F.step N ≤ |Kc| * (1 / (4 * (|Kc| + 1))) := mul_le_mul_of_nonneg_left hhK (abs_nonneg _)
    have h3 : |Kc| * (1 / (4 * (|Kc| + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg Kc]
    linarith
  set Dv := casD F (μ, t) N X with hDv
  set ab := CL.psiHatL (μ, t) X N 0 * CR.psiHatL (μ, t) X N 0 with hab'
  have hE : |ab * Dv - pre * (-1 : ℝ) ^ k| ≤ Kc * F.step N * pre := by
    have : ab * Dv + pre * -(-1 : ℝ) ^ k = ab * Dv - pre * (-1 : ℝ) ^ k := by ring
    rw [← this]
    exact hcas
  have hsq : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have habs1 : |(-1 : ℝ) ^ k| = 1 := by simp
  have hE2 : |(-1 : ℝ) ^ k * (ab * Dv) - pre| ≤ Kc * F.step N * pre := by
    have e : (-1 : ℝ) ^ k * (ab * Dv) - pre = (-1 : ℝ) ^ k * (ab * Dv - pre * (-1 : ℝ) ^ k) := by
      have : (-1 : ℝ) ^ k * (pre * (-1 : ℝ) ^ k) = pre := by
        calc (-1 : ℝ) ^ k * (pre * (-1 : ℝ) ^ k) = ((-1 : ℝ) ^ k * (-1) ^ k) * pre := by ring
          _ = pre := by rw [hsq, one_mul]
      linear_combination this
    rw [e, abs_mul, habs1, one_mul]
    exact hE
  have hpos2 : 0 < (-1 : ℝ) ^ k * (ab * Dv) := by
    have h1 := (abs_le.mp hE2).1
    have h3 : |Kc| * F.step N * pre ≤ pre * (1 / 4) := by
      have := mul_le_mul_of_nonneg_right hKh hprepos.le
      linarith
    have h4 : Kc * F.step N * pre ≤ |Kc| * F.step N * pre :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hst.le) hprepos.le
    linarith [h1, h3, h4, hprepos]
  have : (-1 : ℝ) ^ k * (ab * Dv) = ab * ((-1 : ℝ) ^ k * Dv) := by ring
  rw [this] at hpos2
  exact (mul_pos_iff_of_pos_left hab).mp hpos2

/-- **(3), counting, from `BulkCas1`** (the statement of `bulk_count`): `propThaCount` for the block `I = [Jlo, Jhi]`, `Phi = S_0^{(t)}`, `eps = C h^2`.  `hcont` is the continuity of `S_0` on the block. -/
theorem bulk_count_free (hc : BulkCas1 F P K t0 Jlo Jhi CL CR) {cPC CPC : ℝ} (PC : ParabolicCylinderFacts pcU pcV cPC CPC)
    (hP : ∀ μ ∈ K, ∀ t ∈ Icc (-t0) t0, (μ, t) ∈ P)
    (hcont : ∀ μ ∈ K, ∀ t ∈ Icc (-t0) t0, ContinuousOn (fun X => actionS0 F (μ, t) X) (Icc Jlo Jhi))
    (hcoup : CR.c = F.L - CL.c' ∧ CR.c' = F.L - CL.c) {Kd r : ℕ} (hr : StdAssump F P Kd r) :
    ∃ C h0 : ℝ, 0 < C ∧ 0 < h0 ∧ ∃ N1 : ℕ, 1 ≤ N1 ∧ ∀ μ ∈ K, ∀ t ∈ Icc (-t0) t0, ∀ N : ℕ, N1 ≤ N → F.step N ≤ h0 →
      (∀ n : ℤ, 0 ≤ n → n < N → 0 < F.bondA (μ, t) N n) →
      (∀ X ∈ Icc Jlo Jhi, casD F (μ, t) N X = 0 →
        ∃ j : ℕ, |actionS0 F (μ, t) X - Real.pi * F.step N * ((j : ℝ) + 1 / 2)| ≤ C * F.step N ^ 2) ∧
      (∀ k : ℕ, ∀ X ∈ Icc Jlo Jhi, ∀ X' ∈ Icc Jlo Jhi, casD F (μ, t) N X = 0 → casD F (μ, t) N X' = 0 →
        |actionS0 F (μ, t) X - Real.pi * F.step N * ((k : ℝ) + 1 / 2)| ≤ C * F.step N ^ 2 →
        |actionS0 F (μ, t) X' - Real.pi * F.step N * ((k : ℝ) + 1 / 2)| ≤ C * F.step N ^ 2 → X = X') ∧
      (∀ k : ℕ, Icc (Real.pi * F.step N * k) (Real.pi * F.step N * (k + 1)) ⊆
          (fun X => actionS0 F (μ, t) X) '' Icc Jlo Jhi →
        ∃ X ∈ Icc Jlo Jhi, casD F (μ, t) N X = 0 ∧
          |actionS0 F (μ, t) X - Real.pi * F.step N * ((k : ℝ) + 1 / 2)| ≤ C * F.step N ^ 2) := by
  obtain ⟨C1, h1, hC1, hh1, N1, hN1, hwin⟩ := bulk_zero_window_free hc
  obtain ⟨h2, hh2, N2, hN2, hnode⟩ := bulk_node_sign_free hc
  obtain ⟨h3, hh3, N3, hN3, hkap⟩ := bulk_kappa_sign (M := 0) (CL := CL) (CR := CR) PC hcoup hr C1
  have hmono := bulk_actionS0_strictAnti CL hP hr
  refine ⟨C1, min (min (min h1 h2) h3) (Real.pi / (8 * C1)), hC1,
    lt_min (lt_min (lt_min hh1 hh2) hh3) (div_pos Real.pi_pos (by positivity)), max (max N1 N2) N3,
    le_trans hN1 ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro μ hμ t ht N hN hstep hpos
  have hN1' : N1 ≤ N := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hN
  have hN2' : N2 ≤ N := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hN
  have hN3' : N3 ≤ N := le_trans (le_max_right _ _) hN
  have hst : 0 < F.step N := FormalResearch.JB.stepSize_pos F.L_pos N
  have hs1 : F.step N ≤ h1 := hstep.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hs2 : F.step N ≤ h2 := hstep.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hs3k : F.step N ≤ h3 := hstep.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : F.step N ≤ Real.pi / (8 * C1) := hstep.trans (min_le_right _ _)
  have hN1one : 1 ≤ N := le_trans hN1 hN1'
  have hε1 : C1 * F.step N ^ 2 < Real.pi * F.step N / 4 := by
    have h2' : C1 * F.step N ≤ Real.pi / 8 := by
      calc C1 * F.step N ≤ C1 * (Real.pi / (8 * C1)) := mul_le_mul_of_nonneg_left hs3 hC1.le
        _ = Real.pi / 8 := by field_simp
    nlinarith [mul_pos Real.pi_pos hst]
  have hε0 : 0 < C1 * F.step N ^ 2 := by positivity
  have hp : (μ, t) ∈ P := hP μ hμ t ht
  have hcount := propThaCount F (μ, t) N hN1one hpos (Icc Jlo Jhi) (fun X => actionS0 F (μ, t) X) (C1 * F.step N ^ 2)
    Set.ordConnected_Icc (hcont μ hμ t ht) (Or.inr (hmono μ hμ t ht)) hε0 hε1
    (fun X hX hD => by
      obtain ⟨j, hj⟩ := hwin μ hμ t ht N hN1' hs1 hpos X hX hD
      exact ⟨j, hj⟩)
    ⟨1, Or.inl rfl, fun X hX k hk => by
      have := hnode μ hμ t ht N hN2' hs2 hpos X hX k hk
      rw [one_mul]
      exact sign_eq_of_pos_mul this⟩
  refine ⟨fun X hX hD => hwin μ hμ t ht N hN1' hs1 hpos X hX hD, hcount ⟨1, Or.inl rfl, fun X hX k _ hwk κ' hκ' => ?_⟩⟩
  rw [one_mul]
  exact hkap (μ, t) hp N hN3' hs3k hpos X hX k hwk κ' hκ'

/-- **The uniform slope of the action on a bulk block, at every parameter** (the proof of `bulk_slope` without `Sigma`): there is `c > 0` with `c (y - x) <= S_0(p; x) - S_0(p; y)` for `x <= y` in the block and
every `p in P`, from `theta_margin` and `action_decrease_on_overlap`. -/
theorem bulk_slope_free {Kd r : ℕ} (C : BulkWeberChart F P Jlo Jhi 1 pcU pcV) (hs : StdAssump F P Kd r) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ P, ∀ x ∈ Icc Jlo Jhi, ∀ y ∈ Icc Jlo Jhi, x ≤ y →
      c * (y - x) ≤ actionS0 F p x - actionS0 F p y := by
  obtain ⟨hPc, hEK, g, hg⟩ := hs
  obtain ⟨ε, hε0, hε1, hmarg⟩ := C.theta_margin
  obtain ⟨hc'0, hc'c, hσ, hcL, -⟩ := C.consts_pos
  have hbud := hEK.budget
  have hr2 : 2 ≤ r := le_trans (by unfold regBudget; omega) hbud
  have hG0 := hEK.reg 0 (Nat.zero_le _)
  simp only [mul_zero, Nat.sub_zero] at hG0
  obtain ⟨MG, hMG⟩ := jet_bound hPc hG0.1 (k := 0) (Nat.zero_le _)
  set S : ℝ := Real.sqrt (F.L ^ 2 * (|MG| + 1)) with hSdef
  have hL := F.L_pos
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  refine ⟨(C.c - C.c') / (2 * S), by have := sub_pos.mpr hc'c; positivity, ?_⟩
  intro p hp x hx y hy hxy
  have hyp := hg p hp
  have hG2 : ContDiffOn ℝ 2 (F.G 0 p) (Icc 0 F.L) := by
    refine (hG0.1.1 p hp).of_le ?_
    exact_mod_cast hr2
  have hB2 : ContDiffOn ℝ 2 (F.B 0 p) (Icc 0 F.L) := by
    refine (hG0.2.1 p hp).of_le ?_
    exact_mod_cast hr2
  have hSb : ∀ u ∈ Icc C.c' C.c, Real.sqrt (E0 F.L (F.G 0 p) u) ≤ S := by
    intro u hu
    have hu0 : 0 ≤ u := by linarith [hu.1]
    have huL : u ≤ F.L := by linarith [hu.2]
    have hG : |F.G 0 p u| ≤ MG := by
      simpa [iteratedDerivWithin_zero] using hMG p hp u ⟨hu0, huL⟩
    refine Real.sqrt_le_sqrt ?_
    unfold E0
    have h1 : u * (F.L - u) ≤ F.L ^ 2 := by nlinarith
    have h2 : 0 ≤ u * (F.L - u) := mul_nonneg hu0 (by linarith)
    calc u * (F.L - u) * F.G 0 p u ≤ u * (F.L - u) * |F.G 0 p u| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) h2
      _ ≤ F.L ^ 2 * (|MG| + 1) := by
          have : |F.G 0 p u| ≤ |MG| + 1 := by linarith [le_abs_self MG]
          exact mul_le_mul h1 this (abs_nonneg _) (by positivity)
  have hdec := action_decrease_on_overlap F.L_pos hyp hG2 hB2 hε0 hc'0 hc'c (by linarith) hS hSb hxy
    (fun v hv => hmarg p hp x hx v hv) (fun v hv => hmarg p hp y hy v hv)
  have e : (C.c - C.c') / (2 * S) * (y - x) = (C.c - C.c') * ((y - x) / (2 * S)) := by ring
  rw [e]
  have h1 : actionS0 F p y = ∫ u in (0 : ℝ)..F.L, actInt F.L (F.G 0 p) (F.B 0 p) y u := rfl
  have h2 : actionS0 F p x = ∫ u in (0 : ℝ)..F.L, actInt F.L (F.G 0 p) (F.B 0 p) x u := rfl
  rw [h1, h2]
  linarith

end Count

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulk_zero_window_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bulk_zero_window_free

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulk_node_sign_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bulk_node_sign_free

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulk_count_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bulk_count_free

/-- info: 'FormalResearch.JacobiEigenvectors.TheoremA.bulk_slope_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalResearch.JacobiEigenvectors.TheoremA.bulk_slope_free

end FormalResearch.JacobiEigenvectors.TheoremA

end
